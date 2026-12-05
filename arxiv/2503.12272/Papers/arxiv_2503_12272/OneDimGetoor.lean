module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michal Ryznar, "On the mean exit time from
   a ball for a symmetric stable process", arXiv:2503.12272, https://arxiv.org/abs/2503.12272v1.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2503_12272/README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import TauCeti.Analysis.SpecialFunctions.Beta.Basic

/-!
# One-Dimensional Fractional Laplacian of the Radial Ball Profile

Self-contained Lean 4 formalization of Getoor's one-dimensional principal-value fractional
Laplacian identity for the radial ball profile
$s_r(u) = c_\alpha (r^2 - |u|^2)_+^{\alpha / 2}$ on $(-r, r)$ for $\alpha \in (0, 2)$, together
with the exit-time normalization constants $\kappa_\alpha$ and $c_\alpha$.

## Main declarations

* `Papers.arxiv_2503_12272.stableExitKappa`,
  `Papers.arxiv_2503_12272.stableProfileConst`,
  `Papers.arxiv_2503_12272.stableExitKappa_pos`,
  `Papers.arxiv_2503_12272.stableProfileConst_pos`,
  `Papers.arxiv_2503_12272.two_mul_stableProfileConst_div_eq_stableExitKappa`,
  `Papers.arxiv_2503_12272.stableProfileConst_eq_inv_Gamma_mul_Gamma`
* `Papers.arxiv_2503_12272.oneDimBallProfile`,
  `Papers.arxiv_2503_12272.oneDimBallProfile_apply`
* `Papers.arxiv_2503_12272.integrableOn_oneDimBallProfile_sub_div`,
  `Papers.arxiv_2503_12272.tendsto_setIntegral_oneDimBallProfile_sub_div`,
  `Papers.arxiv_2503_12272.getoor_oneDimBallProfile_pv`,
  `Papers.arxiv_2503_12272.limUnder_setIntegral_oneDimBallProfile_sub_div`

## Source correspondence

* `main.tex` (`arXiv:2503.12272v1`):
  * Section 1 (`\label{main}`, $\kappa_\alpha$): `Papers.arxiv_2503_12272.stableExitKappa`.
  * Section 2, $c_\alpha$, $s_r$: `Papers.arxiv_2503_12272.stableProfileConst`,
    `Papers.arxiv_2503_12272.oneDimBallProfile`.
  * Section 2, `\eqref{Getoor}`: `Papers.arxiv_2503_12272.integrableOn_oneDimBallProfile_sub_div`,
    `Papers.arxiv_2503_12272.tendsto_setIntegral_oneDimBallProfile_sub_div`,
    `Papers.arxiv_2503_12272.getoor_oneDimBallProfile_pv`,
    `Papers.arxiv_2503_12272.limUnder_setIntegral_oneDimBallProfile_sub_div`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology

namespace Papers.arxiv_2503_12272

/-! ### Exit-time constants and one-dimensional radial ball profile -/

section ConstantsAndProfiles

/-- The mean exit-time constant
$\kappa_\alpha = \frac{1}{\Gamma(1 - \alpha / 2)\,\Gamma(1 + \alpha / 2)}$
associated with a symmetric $\alpha$-stable process exiting a ball. -/
noncomputable def stableExitKappa (α : ℝ) : ℝ :=
  1 / (Real.Gamma (1 - α / 2) * Real.Gamma (1 + α / 2))

theorem stableExitKappa_def (α : ℝ) :
    stableExitKappa α = 1 / (Real.Gamma (1 - α / 2) * Real.Gamma (1 + α / 2)) := rfl

/-- The normalization constant
$c_\alpha = \frac{\alpha}{2\,\Gamma(1 - \alpha / 2)\,\Gamma(1 + \alpha / 2)}$
of the radial ball profile. -/
noncomputable def stableProfileConst (α : ℝ) : ℝ :=
  α / (2 * Real.Gamma (1 - α / 2) * Real.Gamma (1 + α / 2))

theorem stableProfileConst_def (α : ℝ) :
    stableProfileConst α = α / (2 * Real.Gamma (1 - α / 2) * Real.Gamma (1 + α / 2)) := rfl

/-- For $\alpha \in (0, 2)$, the exit-time constant $\kappa_\alpha$ is strictly positive. -/
theorem stableExitKappa_pos {α : ℝ} (hα₀ : 0 < α) (hα₂ : α < 2) : 0 < stableExitKappa α := by
  rw [stableExitKappa_def]
  have h₁ := Real.Gamma_pos_of_pos (show 0 < 1 - α / 2 by linarith)
  have h₂ := Real.Gamma_pos_of_pos (show 0 < 1 + α / 2 by linarith); positivity

/-- For $\alpha \in (0, 2)$, the profile normalization constant $c_\alpha$ is strictly positive. -/
theorem stableProfileConst_pos {α : ℝ} (hα₀ : 0 < α) (hα₂ : α < 2) : 0 < stableProfileConst α := by
  rw [stableProfileConst_def]
  have h₁ := Real.Gamma_pos_of_pos (show 0 < 1 - α / 2 by linarith)
  have h₂ := Real.Gamma_pos_of_pos (show 0 < 1 + α / 2 by linarith); positivity

/-- For $\alpha > 0$, $2 c_\alpha / \alpha = \kappa_\alpha$. -/
theorem two_mul_stableProfileConst_div_eq_stableExitKappa {α : ℝ} (hα₀ : 0 < α) :
    2 * stableProfileConst α / α = stableExitKappa α := by
  rw [stableProfileConst_def, stableExitKappa_def]
  calc
    2 * (α / (2 * Real.Gamma (1 - α / 2) * Real.Gamma (1 + α / 2))) / α
        = (2 * α) / ((2 * α) * (Real.Gamma (1 - α / 2) * Real.Gamma (1 + α / 2))) := by
          rw [mul_div_assoc, div_div]; ring_nf
    _ = 1 / (Real.Gamma (1 - α / 2) * Real.Gamma (1 + α / 2)) := by
          simpa using mul_div_mul_left (1 : ℝ)
            (Real.Gamma (1 - α / 2) * Real.Gamma (1 + α / 2)) (mul_ne_zero two_ne_zero hα₀.ne')

/-- For $\alpha > 0$, $c_\alpha = \frac{1}{\Gamma(1 - \alpha / 2)\,\Gamma(\alpha / 2)}$. -/
theorem stableProfileConst_eq_inv_Gamma_mul_Gamma {α : ℝ} (hα₀ : 0 < α) :
    stableProfileConst α = 1 / (Real.Gamma (1 - α / 2) * Real.Gamma (α / 2)) := by
  rw [stableProfileConst_def, show 1 + α / 2 = α / 2 + 1 by ring,
    Real.Gamma_add_one (by positivity)]
  calc
    α / (2 * Real.Gamma (1 - α / 2) * (α / 2 * Real.Gamma (α / 2)))
        = (α * 1) / (α * (Real.Gamma (1 - α / 2) * Real.Gamma (α / 2))) := by congr 1 <;> ring
    _ = 1 / (Real.Gamma (1 - α / 2) * Real.Gamma (α / 2)) :=
          mul_div_mul_left 1 (Real.Gamma (1 - α / 2) * Real.Gamma (α / 2)) hα₀.ne'

/-- One-dimensional radial ball profile $s_r(u) = c_\alpha (r^2 - |u|^2)_+^{\alpha / 2}$. -/
noncomputable def oneDimBallProfile (α r u : ℝ) : ℝ :=
  stableProfileConst α * (max (r ^ 2 - |u| ^ 2) 0) ^ (α / 2)

theorem oneDimBallProfile_def (α r : ℝ) :
    oneDimBallProfile α r =
      fun u ↦ stableProfileConst α * (max (r ^ 2 - |u| ^ 2) 0) ^ (α / 2) := rfl

@[simp, grind =]
theorem oneDimBallProfile_apply (α r u : ℝ) :
    oneDimBallProfile α r u = stableProfileConst α * (max (r ^ 2 - u ^ 2) 0) ^ (α / 2) := by
  simp [oneDimBallProfile]

end ConstantsAndProfiles

/-! ### One-dimensional fractional Laplacian evaluation on $(-r, r)$ -/

section OneDimGetoorIdentity

private lemma measurableSet_abs_gt (ε : ℝ) : MeasurableSet {w : ℝ | ε < |w|} :=
  measurableSet_lt measurable_const measurable_norm

private lemma set_abs_gt_eq_union {ε : ℝ} (hε : 0 ≤ ε) :
    {w : ℝ | ε < |w|} = Iio (-ε) ∪ Ioi ε := by
  ext w; simp only [Set.mem_ofPred_eq, mem_union, mem_Iio, mem_Ioi]
  rcases lt_or_ge w 0 with hw | hw
  · rw [abs_of_neg hw]
    exact ⟨fun h ↦ Or.inl (by linarith), fun h ↦ by rcases h with h | h <;> linarith⟩
  · rw [abs_of_nonneg hw]
    exact ⟨Or.inr, fun h ↦ by rcases h with h | h <;> linarith⟩

private lemma integrableOn_Iio_neg_iff {g : ℝ → ℝ} {a : ℝ} :
    IntegrableOn g (Iio (-a)) volume ↔ IntegrableOn (fun w ↦ g (-w)) (Ioi a) volume := by
  let m : MeasurableEmbedding fun x : ℝ ↦ -x := (Homeomorph.neg ℝ).measurableEmbedding
  nth_rw 1 [← Measure.map_neg_eq_self (volume : Measure ℝ)]
  rw [m.integrableOn_map_iff]; simp [Function.comp_def, neg_preimage, neg_Iio]


private lemma integrableOn_abs_rpow_abs_gt {p ε : ℝ} (hp : p < -1) (hε : 0 < ε) :
    IntegrableOn (fun w : ℝ ↦ |w| ^ p) {w : ℝ | ε < |w|} volume := by
  have hpos : IntegrableOn (fun w : ℝ ↦ |w| ^ p) (Ioi ε) volume :=
    (integrableOn_Ioi_rpow_of_lt hp hε).congr_fun
      (fun _ hw ↦ by simp [abs_of_pos (hε.trans hw)]) measurableSet_Ioi
  rw [set_abs_gt_eq_union hε.le]
  exact (integrableOn_Iio_neg_iff.mpr (by simpa [abs_neg] using hpos)).union hpos

private lemma setIntegral_abs_gt_rpow {β ε : ℝ} (hβ : 0 < β) (hε : 0 < ε) :
    ∫ w in {w : ℝ | ε < |w|}, |w| ^ (-1 - 2 * β) = ε ^ (-2 * β) / β := by
  have hp : -1 - 2 * β < -1 := by linarith
  have hpos : IntegrableOn (fun w : ℝ ↦ |w| ^ (-1 - 2 * β)) (Ioi ε) volume :=
    (integrableOn_abs_rpow_abs_gt hp hε).mono_set fun _ hw ↦ by
      simp [Set.mem_ofPred_eq, abs_of_pos (hε.trans hw), mem_Ioi.mp hw]
  have hneg : IntegrableOn (fun w : ℝ ↦ |w| ^ (-1 - 2 * β)) (Iio (-ε)) volume :=
    integrableOn_Iio_neg_iff.mpr (by simpa [abs_neg] using hpos)
  have hneg_eq : ∫ w in Iio (-ε), |w| ^ (-1 - 2 * β) = ∫ w in Ioi ε, |w| ^ (-1 - 2 * β) := by
    rw [← integral_Iic_eq_integral_Iio, ← integral_comp_neg_Ioi]; simp [abs_neg]
  have hpos_val : ∫ w in Ioi ε, |w| ^ (-1 - 2 * β) = ε ^ (-2 * β) / (2 * β) :=
    (setIntegral_congr_fun measurableSet_Ioi fun _ hw ↦ by rw [abs_of_pos (hε.trans hw)]).trans
      ((integral_Ioi_rpow_of_lt hp hε).trans (by
        rw [show -1 - 2 * β + 1 = -(2 * β) by ring, neg_div_neg_eq,
          show -(2 * β) = -2 * β by ring]))
  have hdisj : Disjoint (Iio (-ε)) (Ioi ε) :=
    Set.disjoint_left.mpr fun _ h₁ h₂ ↦ by linarith [mem_Iio.mp h₁, mem_Ioi.mp h₂]
  rw [set_abs_gt_eq_union hε.le, setIntegral_union hdisj measurableSet_Ioi hneg hpos,
    hneg_eq, hpos_val]; ring

private lemma stableProfileConst_mul_beta {α : ℝ} (hα₀ : 0 < α) (hα₂ : α < 2) :
    stableProfileConst α * beta (1 - α / 2) (α / 2) = 1 := by
  rw [stableProfileConst_eq_inv_Gamma_mul_Gamma hα₀, ProbabilityTheory.beta,
    sub_add_cancel, Real.Gamma_one, div_one]
  exact one_div_mul_cancel (mul_ne_zero (Real.Gamma_pos_of_pos (by linarith)).ne'
    (Real.Gamma_pos_of_pos (by positivity)).ne')

private lemma oneDimBallProfile_nonneg {α r u : ℝ} (hα₀ : 0 < α) (hα₂ : α < 2) :
    0 ≤ oneDimBallProfile α r u :=
  mul_nonneg (stableProfileConst_pos hα₀ hα₂).le (Real.rpow_nonneg (le_max_right _ _) _)

private lemma oneDimBallProfile_le {α r u : ℝ} (hα₀ : 0 < α) (hα₂ : α < 2) (hr : 0 ≤ r) :
    oneDimBallProfile α r u ≤ stableProfileConst α * r ^ α := by
  rw [oneDimBallProfile_apply]
  exact mul_le_mul_of_nonneg_left
    ((Real.rpow_le_rpow (le_max_right _ _) (max_le (sub_le_self _ (sq_nonneg u)) (sq_nonneg r))
      (by positivity)).trans_eq (by rw [← Real.rpow_natCast r 2, ← Real.rpow_mul hr]; ring_nf))
    (stableProfileConst_pos hα₀ hα₂).le

/-- For $\alpha \in (0, 2)$, $r > 0$, $u \in \mathbb{R}$, and $\varepsilon > 0$, the truncated
difference-quotient kernel of $s_r$ is integrable on $\{|w| > \varepsilon\}$. -/
theorem integrableOn_oneDimBallProfile_sub_div {α r : ℝ} (hα₀ : 0 < α) (hα₂ : α < 2)
    (hr : 0 < r) (u : ℝ) {ε : ℝ} (hε : 0 < ε) :
    IntegrableOn
      (fun w : ℝ ↦ (oneDimBallProfile α r (u + w) - oneDimBallProfile α r u) / |w| ^ (1 + α))
      {w : ℝ | ε < |w|} volume := by
  let M : ℝ := 2 * (stableProfileConst α * r ^ α)
  have hcont_prof : Continuous (oneDimBallProfile α r) :=
    continuous_const.mul ((Real.continuous_rpow_const (by positivity)).comp
      ((continuous_const.sub (continuous_abs.pow 2)).max continuous_const))
  refine ((integrableOn_abs_rpow_abs_gt (by linarith : -(1 + α) < -1) hε).const_mul M).mono'
    ((((hcont_prof.comp (continuous_const.add continuous_id')).continuousOn.sub
      continuousOn_const).div
      (continuous_abs.continuousOn.rpow_const fun _ hw ↦ Or.inl (lt_trans hε hw).ne')
      fun _ hw ↦ (Real.rpow_pos_of_pos (lt_trans hε hw) _).ne').aestronglyMeasurable
      (measurableSet_abs_gt ε)) ?_
  filter_upwards [ae_restrict_mem (measurableSet_abs_gt ε)] with w hw
  have hw_pos : 0 < |w| := lt_trans hε hw
  have hbound : |oneDimBallProfile α r (u + w) - oneDimBallProfile α r u| ≤ M := by
    rw [abs_le]
    constructor <;> linarith [oneDimBallProfile_nonneg (r := r) (u := u + w) hα₀ hα₂,
      oneDimBallProfile_le (u := u + w) hα₀ hα₂ hr.le,
      oneDimBallProfile_nonneg (r := r) (u := u) hα₀ hα₂,
      oneDimBallProfile_le (u := u) hα₀ hα₂ hr.le]
  rw [Real.norm_eq_abs, abs_div, abs_of_pos (Real.rpow_pos_of_pos hw_pos _),
    Real.rpow_neg hw_pos.le, ← div_eq_mul_inv]
  exact div_le_div_of_nonneg_right hbound (Real.rpow_pos_of_pos hw_pos _).le

private lemma one_sub_one_sub_sq_rpow_bounds {β u : ℝ} (hβ₀ : 0 < β) (hβ₁ : β < 1)
    (hu : u ∈ Ioo (0 : ℝ) 1) : 0 ≤ 1 - (1 - u ^ 2) ^ β ∧ 1 - (1 - u ^ 2) ^ β ≤ u ^ 2 := by
  have h1u : 0 < 1 - u ^ 2 := by nlinarith [hu.1, hu.2]
  have h1u_le : 1 - u ^ 2 ≤ 1 := by nlinarith [hu.1]
  exact ⟨by have h := Real.rpow_le_rpow h1u.le h1u_le hβ₀.le; rw [Real.one_rpow] at h; linarith,
    by have h := Real.rpow_le_rpow_of_exponent_ge h1u h1u_le hβ₁.le
       rw [Real.rpow_one] at h; linarith⟩

private lemma image_sq_Ioo_zero_one : (fun u : ℝ ↦ u ^ 2) '' Ioo (0 : ℝ) 1 = Ioo (0 : ℝ) 1 := by
  ext t; simp only [mem_image, mem_Ioo]
  exact ⟨fun ⟨_, ⟨h0, h1⟩, ht⟩ ↦ ⟨ht ▸ sq_pos_of_pos h0, ht ▸ by nlinarith⟩, fun ⟨h0, h1⟩ ↦
    ⟨√t, ⟨Real.sqrt_pos.mpr h0, Real.sqrt_lt' one_pos |>.mpr (by simpa using h1)⟩,
      Real.sq_sqrt h0.le⟩⟩

private lemma injOn_sq_Ioo_zero_one : InjOn (fun u : ℝ ↦ u ^ 2) (Ioo (0 : ℝ) 1) :=
  (pow_left_strictMonoOn₀ two_ne_zero).injOn.mono fun _ hu ↦ hu.1.le

private lemma integral_zero_one_two_mul_comp_sq (g : ℝ → ℝ) :
    ∫ u in (0 : ℝ)..1, 2 * u * g (u ^ 2) = ∫ t in (0 : ℝ)..1, g t := by
  have h := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
    (fun u _ ↦ by simpa using (hasDerivAt_pow 2 u).hasDerivWithinAt) injOn_sq_Ioo_zero_one g
  rw [image_sq_Ioo_zero_one] at h
  rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one,
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo, h]
  exact setIntegral_congr_fun measurableSet_Ioo fun _ hu ↦ by
    rw [smul_eq_mul, abs_of_pos (by linarith [hu.1])]

private lemma intervalIntegrable_one_sub_sq_rpow_sub_one {β : ℝ} (hβ₀ : 0 < β) (hβ₁ : β < 1) :
    IntervalIntegrable (fun u : ℝ ↦ 2 * (((1 - u ^ 2) ^ β - 1) * u ^ (-1 - 2 * β)))
      volume 0 1 := by
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]
  refine (((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp
    (intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < 1 - 2 * β))).const_mul 2).mono'
    ((continuousOn_const.mul ((((continuousOn_const.sub (continuousOn_id.pow 2)).rpow_const
      fun _ _ ↦ Or.inr hβ₀.le).sub continuousOn_const).mul
      (continuousOn_id.rpow_const fun u (hu : u ∈ Ioo 0 1) ↦
        Or.inl hu.1.ne'))).aestronglyMeasurable measurableSet_Ioo) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
  obtain ⟨h0, hle⟩ := one_sub_one_sub_sq_rpow_bounds hβ₀ hβ₁ hu
  have hpow : u ^ 2 * u ^ (-1 - 2 * β) = u ^ (1 - 2 * β) := by
    rw [← Real.rpow_two, ← Real.rpow_add hu.1]; congr 1; ring
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos two_pos, abs_mul,
    abs_of_pos (Real.rpow_pos_of_pos hu.1 _),
    show |(1 - u ^ 2) ^ β - 1| = 1 - (1 - u ^ 2) ^ β by rw [abs_of_nonpos (by linarith)]; ring]
  exact (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hle (Real.rpow_nonneg hu.1.le _)) zero_le_two).trans_eq
    (by rw [hpow])

private lemma two_mul_integral_one_sub_sq_rpow_sub_one {β : ℝ} (hβ₀ : 0 < β) (hβ₁ : β < 1) :
    2 * (∫ u in (0 : ℝ)..1, ((1 - u ^ 2) ^ β - 1) * u ^ (-1 - 2 * β)) - 1 / β =
      -beta (1 - β) β := by
  let H : ℝ → ℝ := fun u ↦ -((1 - u ^ 2) ^ β - 1) * u ^ (-2 * β) / β
  let f₁ : ℝ → ℝ := fun u ↦ 2 * u ^ (1 - 2 * β) * (1 - u ^ 2) ^ (β - 1)
  let f₂ : ℝ → ℝ := fun u ↦ 2 * (((1 - u ^ 2) ^ β - 1) * u ^ (-1 - 2 * β))
  have hf₁_eq : EqOn f₁ (fun u ↦ 2 * u * ((u ^ 2) ^ ((1 - β) - 1) * (1 - u ^ 2) ^ (β - 1)))
      (Ioo 0 1) := fun u hu ↦ by
    have hp1 : (u ^ 2) ^ ((1 - β) - 1) = u ^ (-2 * β) := by
      rw [← Real.rpow_natCast u 2, ← Real.rpow_mul hu.1.le]; congr 1; push_cast; ring
    have hp2 : u * u ^ (-2 * β) = u ^ (1 - 2 * β) := by
      nth_rw 1 [← Real.rpow_one u]; rw [← Real.rpow_add hu.1]; congr 1; ring
    dsimp [f₁]; rw [hp1, ← hp2]; ring
  have hf₁_int : IntervalIntegrable f₁ volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]
    have hch := integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo
      (fun u _ ↦ by simpa using (hasDerivAt_pow 2 u).hasDerivWithinAt) injOn_sq_Ioo_zero_one
      (fun t : ℝ ↦ t ^ ((1 - β) - 1) * (1 - t) ^ (β - 1))
    rw [image_sq_Ioo_zero_one] at hch
    refine (hch.mp (TauCeti.integrableOn_rpow_mul_one_sub_rpow_iff.mpr
      ⟨by linarith, hβ₀⟩)).congr_fun (fun u hu ↦ ?_) measurableSet_Ioo
    dsimp only; rw [smul_eq_mul, abs_of_pos (by linarith [hu.1])]; exact (hf₁_eq hu).symm
  have hf₁_val : ∫ u in (0 : ℝ)..1, f₁ u = beta (1 - β) β := by
    calc
      ∫ u in (0 : ℝ)..1, f₁ u
          = ∫ u in (0 : ℝ)..1, 2 * u * ((u ^ 2) ^ ((1 - β) - 1) * (1 - u ^ 2) ^ (β - 1)) := by
            rw [intervalIntegral.integral_of_le zero_le_one,
              intervalIntegral.integral_of_le zero_le_one,
              integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
            exact setIntegral_congr_fun measurableSet_Ioo hf₁_eq
      _ = ∫ t in (0 : ℝ)..1, t ^ ((1 - β) - 1) * (1 - t) ^ (β - 1) :=
            integral_zero_one_two_mul_comp_sq (fun t ↦ t ^ ((1 - β) - 1) * (1 - t) ^ (β - 1))
      _ = beta (1 - β) β := TauCeti.integral_rpow_mul_one_sub_rpow (by linarith) hβ₀
  have hderiv : ∀ u ∈ Ioo (0 : ℝ) 1, HasDerivAt H (f₁ u + f₂ u) u := fun u hu ↦ by
    have h1u : 0 < 1 - u ^ 2 := by nlinarith [hu.1, hu.2]
    have hq : HasDerivAt (fun t : ℝ ↦ 1 - t ^ 2) (-2 * u) u := by
      simpa using (hasDerivAt_pow 2 u).const_sub (1 : ℝ)
    have hd1 := ((Real.hasDerivAt_rpow_const (p := β) (Or.inl h1u.ne')).comp u hq).sub_const 1
    have hd2 : HasDerivAt (fun t : ℝ ↦ t ^ (-2 * β)) ((-2 * β) * u ^ (-2 * β - 1)) u :=
      Real.hasDerivAt_rpow_const (Or.inl hu.1.ne')
    have hp1 : u * u ^ (-2 * β) = u ^ (1 - 2 * β) := by
      nth_rw 1 [← Real.rpow_one u]; rw [← Real.rpow_add hu.1]; congr 1; ring
    refine (((hd1.neg).mul hd2).div_const β).congr_deriv ?_
    rw [show -2 * β - 1 = -1 - 2 * β by ring]; simp only [f₁, f₂, Pi.neg_apply]
    calc
      (-(β * (1 - u ^ 2) ^ (β - 1) * (-2 * u)) * u ^ (-2 * β) +
          -((1 - u ^ 2) ^ β - 1) * (-2 * β * u ^ (-1 - 2 * β))) / β
          = (β * (2 * (u * u ^ (-2 * β)) * (1 - u ^ 2) ^ (β - 1) +
              2 * (((1 - u ^ 2) ^ β - 1) * u ^ (-1 - 2 * β)))) / β := by ring
      _ = _ := by rw [mul_div_cancel_left₀ _ hβ₀.ne', hp1]
  have hlim0 : Tendsto H (𝓝[>] 0) (𝓝 0) := by
    have hupper : Tendsto (fun u : ℝ ↦ u ^ (2 - 2 * β) / β) (𝓝[>] 0) (𝓝 0) := by
      have ht := ((Real.continuousAt_rpow_const 0 (2 - 2 * β) (Or.inr (by linarith))).div_const
        β).tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
      rwa [Real.zero_rpow (by linarith), zero_div] at ht
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
    · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with u hu
      have hu0 : 0 < u := hu.1; have h0 := (one_sub_one_sub_sq_rpow_bounds hβ₀ hβ₁ hu).1
      dsimp only [H]; rw [show -((1 - u ^ 2) ^ β - 1) = 1 - (1 - u ^ 2) ^ β by ring]; positivity
    · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with u hu
      have hu0 : 0 < u := hu.1; have hle := (one_sub_one_sub_sq_rpow_bounds hβ₀ hβ₁ hu).2
      have hpow : u ^ 2 * u ^ (-2 * β) = u ^ (2 - 2 * β) := by
        rw [← Real.rpow_two, ← Real.rpow_add hu0]; congr 1; ring
      dsimp only [H]; rw [show -((1 - u ^ 2) ^ β - 1) = 1 - (1 - u ^ 2) ^ β by ring]
      exact (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right hle (Real.rpow_nonneg hu0.le _)) hβ₀.le).trans_eq (by rw [hpow])
  have hlim1 : Tendsto H (𝓝[<] 1) (𝓝 (1 / β)) := by
    have hc : ContinuousAt H 1 :=
      (((((continuousAt_const.sub (continuousAt_id.pow 2)).rpow_const
        (Or.inr hβ₀.le)).sub continuousAt_const).neg.mul
        (Real.continuousAt_rpow_const 1 (-2 * β) (Or.inl one_ne_zero))).div_const β)
    have ht := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio (1 : ℝ)))
    rwa [show H 1 = 1 / β by simp [H, Real.zero_rpow hβ₀.ne']] at ht
  have hf₂_int := intervalIntegrable_one_sub_sq_rpow_sub_one hβ₀ hβ₁
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto zero_lt_one
    hderiv (hf₁_int.add hf₂_int) hlim0 hlim1
  rw [intervalIntegral.integral_add hf₁_int hf₂_int, hf₁_val, sub_zero] at hftc
  have hf₂_pull : ∫ u in (0 : ℝ)..1, f₂ u =
      2 * ∫ u in (0 : ℝ)..1, ((1 - u ^ 2) ^ β - 1) * u ^ (-1 - 2 * β) :=
    intervalIntegral.integral_const_mul 2 _
  linarith

private lemma integral_rational_beta_eq {β x : ℝ} (hβ₀ : 0 < β) (hβ₁ : β < 1)
    (hx₁ : -1 < x) (hx₂ : x < 1) :
    -beta (1 - β) β +
        (∫ u in (0 : ℝ)..1,
          2 * x ^ 2 * u ^ (1 - 2 * β) * (1 - u ^ 2) ^ β / (1 - x ^ 2 * u ^ 2)) =
      -(1 - x ^ 2) ^ β * beta (1 - β) β := by
  let c : ℝ := 1 - x ^ 2; have hc : 0 < c := by nlinarith
  let g₂ : ℝ → ℝ := fun t ↦ x ^ 2 * t ^ (-β) * (1 - t) ^ β / (1 - x ^ 2 * t)
  have hg₂_sq : (∫ u in (0 : ℝ)..1,
        2 * x ^ 2 * u ^ (1 - 2 * β) * (1 - u ^ 2) ^ β / (1 - x ^ 2 * u ^ 2)) =
      ∫ t in (0 : ℝ)..1, g₂ t := by
    calc
      _ = ∫ u in (0 : ℝ)..1, 2 * u * g₂ (u ^ 2) := by
        rw [intervalIntegral.integral_of_le zero_le_one,
          intervalIntegral.integral_of_le zero_le_one,
          integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
        refine setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
        have hp1 : (u ^ 2) ^ (-β) = u ^ (-2 * β) := by
          rw [← Real.rpow_natCast u 2, ← Real.rpow_mul hu.1.le]; congr 1; push_cast; ring
        have hp2 : u * u ^ (-2 * β) = u ^ (1 - 2 * β) := by
          nth_rw 1 [← Real.rpow_one u]; rw [← Real.rpow_add hu.1]; congr 1; ring
        dsimp [g₂]; rw [hp1, ← hp2]; ring
      _ = ∫ t in (0 : ℝ)..1, g₂ t := integral_zero_one_two_mul_comp_sq g₂
  have hbeta_int : IntegrableOn (fun t : ℝ ↦ t ^ (-β) * (1 - t) ^ (β - 1)) (Ioo 0 1) volume := by
    simpa [show (1 - β) - 1 = -β by ring] using
      TauCeti.integrableOn_rpow_mul_one_sub_rpow_iff (a := 1 - β) (b := β) |>.mpr ⟨by linarith, hβ₀⟩
  have hg₂_int : IntegrableOn g₂ (Ioo 0 1) volume := by
    have hcont : ContinuousOn (fun t : ℝ ↦ x ^ 2 * (1 - t) / (1 - x ^ 2 * t)) (uIcc 0 1) := by
      rw [uIcc_of_le zero_le_one]
      exact (continuousOn_const.mul (continuousOn_const.sub continuousOn_id)).div
        (continuousOn_const.sub (continuousOn_const.mul continuousOn_id)) fun _ ht ↦
          ne_of_gt (by linarith [mul_le_of_le_one_right (sq_nonneg x) ht.2])
    refine ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp
      (((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mpr
        hbeta_int).mul_continuousOn hcont)).congr_fun (fun t ht ↦ ?_) measurableSet_Ioo
    have h1t : 0 < 1 - t := sub_pos.mpr ht.2
    have hp : (1 - t) ^ (β - 1) * (1 - t) = (1 - t) ^ β := by
      rw [Real.rpow_sub_one h1t.ne', div_mul_cancel₀ _ h1t.ne']
    dsimp [g₂]; rw [← hp]; ring
  have hcomb : -beta (1 - β) β + (∫ t in (0 : ℝ)..1, g₂ t) =
      -c * ∫ t in Ioo (0 : ℝ) 1, t ^ (-β) * (1 - t) ^ (β - 1) / (1 - x ^ 2 * t) := by
    have hb_val : beta (1 - β) β = ∫ t in Ioo (0 : ℝ) 1, t ^ (-β) * (1 - t) ^ (β - 1) := by
      rw [← TauCeti.integral_rpow_mul_one_sub_rpow (a := 1 - β) (b := β) (by linarith) hβ₀,
        intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
      exact setIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ by rw [show (1 - β) - 1 = -β by ring]
    rw [hb_val, intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
      neg_add_eq_sub, ← integral_sub hg₂_int hbeta_int, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
    have h1t : 0 < 1 - t := sub_pos.mpr ht.2
    have hden : 1 - x ^ 2 * t ≠ 0 := ne_of_gt (by nlinarith [sq_nonneg x, ht.1, ht.2])
    have hp : (1 - t) ^ β = (1 - t) ^ (β - 1) * (1 - t) := by
      rw [Real.rpow_sub_one h1t.ne', div_mul_cancel₀ _ h1t.ne']
    simp only [g₂, c, hp]; field_simp; ring
  let ψ : ℝ → ℝ := fun s ↦ s / (c + x ^ 2 * s)
  have hD_pos : ∀ s ∈ Ioo (0 : ℝ) 1, 0 < c + x ^ 2 * s := fun _ hs ↦ by
    nlinarith [sq_nonneg x, hs.1]
  have hψ_deriv : ∀ s ∈ Ioo (0 : ℝ) 1,
      HasDerivWithinAt ψ (c / (c + x ^ 2 * s) ^ 2) (Ioo 0 1) s := fun s hs ↦
    (((hasDerivAt_id' s).div (((hasDerivAt_id' s).const_mul (x ^ 2)).const_add c)
      (hD_pos s hs).ne').congr_deriv (by ring)).hasDerivWithinAt
  have hψ_inj : InjOn ψ (Ioo 0 1) := fun s₁ hs₁ s₂ hs₂ heq ↦ by
    dsimp [ψ] at heq; rw [div_eq_div_iff (hD_pos s₁ hs₁).ne' (hD_pos s₂ hs₂).ne'] at heq; nlinarith
  have hψ_img : ψ '' Ioo (0 : ℝ) 1 = Ioo (0 : ℝ) 1 := by
    ext t; simp only [mem_image, mem_Ioo]
    refine ⟨fun ⟨s, ⟨hs0, hs1⟩, ht⟩ ↦ ht ▸ ⟨div_pos hs0 (hD_pos s ⟨hs0, hs1⟩),
      (div_lt_one (hD_pos s ⟨hs0, hs1⟩)).mpr (by dsimp [c]; nlinarith)⟩, fun ⟨ht0, ht1⟩ ↦ ?_⟩
    have hden : 0 < 1 - x ^ 2 * t := by nlinarith [sq_nonneg x]
    let s : ℝ := c * t / (1 - x ^ 2 * t)
    refine ⟨s, ⟨div_pos (mul_pos hc ht0) hden, (div_lt_one hden).mpr (by dsimp [c]; nlinarith)⟩, ?_⟩
    have hDs : c + x ^ 2 * s = c / (1 - x ^ 2 * t) := by
      have hden_ne := hden.ne'; dsimp [s, c]; field_simp; ring
    change s / (c + x ^ 2 * s) = t
    rw [hDs]; dsimp [s]; rw [div_div_div_cancel_right₀ hden.ne', mul_div_cancel_left₀ _ hc.ne']
  have hsub := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hψ_deriv hψ_inj
    (fun t : ℝ ↦ t ^ (-β) * (1 - t) ^ (β - 1) / (1 - x ^ 2 * t))
  rw [hψ_img] at hsub
  have hsub_val : (∫ t in Ioo (0 : ℝ) 1, t ^ (-β) * (1 - t) ^ (β - 1) / (1 - x ^ 2 * t)) =
      c ^ (β - 1) * beta (1 - β) β := by
    rw [hsub]
    calc
      (∫ s in Ioo (0 : ℝ) 1, |c / (c + x ^ 2 * s) ^ 2| •
          (ψ s ^ (-β) * (1 - ψ s) ^ (β - 1) / (1 - x ^ 2 * ψ s)))
          = ∫ s in Ioo (0 : ℝ) 1, c ^ (β - 1) * (s ^ ((1 - β) - 1) * (1 - s) ^ (β - 1)) := by
            refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
            set D : ℝ := c + x ^ 2 * s with hD_def
            have hD : 0 < D := hD_pos s hs; have h1s : 0 < 1 - s := sub_pos.mpr hs.2
            have h1ψ : 1 - ψ s = c * (1 - s) / D := by
              change 1 - s / D = _; rw [one_sub_div hD.ne']; congr 1; rw [hD_def]; dsimp [c]; ring
            have hdenψ : 1 - x ^ 2 * ψ s = c / D := by
              change 1 - x ^ 2 * (s / D) = _; rw [mul_div_assoc', one_sub_div hD.ne']; congr 1
              rw [hD_def]; ring
            rw [smul_eq_mul, abs_of_pos (by positivity), h1ψ, hdenψ, show ψ s = s / D from rfl,
              Real.div_rpow hs.1.le hD.le, Real.div_rpow (mul_nonneg hc.le h1s.le) hD.le,
              Real.mul_rpow hc.le h1s.le, show (1 - β) - 1 = -β by ring]
            have hDp : D ^ (-β) * D ^ (β - 1) = D⁻¹ := by
              rw [← Real.rpow_add hD, show -β + (β - 1) = -1 by ring, Real.rpow_neg_one]
            have hstep : (c / D ^ 2) * (s ^ (-β) / D ^ (-β) * (c ^ (β - 1) * (1 - s) ^ (β - 1) /
                D ^ (β - 1)) / (c / D)) =
                (c ^ (β - 1) * (s ^ (-β) * (1 - s) ^ (β - 1))) *
                  ((c / c) * (D / (D ^ 2 * (D ^ (-β) * D ^ (β - 1))))) := by
              simp only [div_eq_mul_inv, mul_inv, inv_inv]; ring
            rw [hstep, div_self hc.ne', hDp, pow_two D, mul_assoc D D D⁻¹,
              mul_inv_cancel₀ hD.ne', mul_one, div_self hD.ne', mul_one, mul_one]
      _ = c ^ (β - 1) * beta (1 - β) β := by
            rw [integral_const_mul, ← integral_Ioc_eq_integral_Ioo,
              ← intervalIntegral.integral_of_le zero_le_one,
              TauCeti.integral_rpow_mul_one_sub_rpow (by linarith) hβ₀]
  rw [hg₂_sq, hcomb, hsub_val]
  have hcp : c * c ^ (β - 1) = c ^ β := by
    nth_rw 1 [← Real.rpow_one c]; rw [← Real.rpow_add hc]; congr 1; ring
  linear_combination -beta (1 - β) β * hcp

private noncomputable def boundaryInt (β y η : ℝ) : ℝ :=
  ∫ u in η..(η / (1 - y * η)), u ^ (-1 - 2 * β) / (1 + y * u)

private lemma norm_boundaryInt_sub_le {β y : ℝ} (hβ₀ : 0 < β) (hy : |y| < 1) :
    ∃ C ≥ 0, ∀ η : ℝ, 0 < η → η ≤ 1 / 4 →
      |boundaryInt β y η - y * η ^ (1 - 2 * β)| ≤ C * η ^ (2 - 2 * β) := by
  let p : ℝ := -1 - 2 * β; let M : ℝ := |p| * (1 / 2 : ℝ) ^ (p - 1)
  refine ⟨2 * (4 * M + 4) + 2, by positivity, fun η hη₀ hη₄ ↦ ?_⟩
  have hy_abs : |y * η| < 1 / 4 := by rw [abs_mul, abs_of_pos hη₀]; nlinarith
  have h1y_lo : 3 / 4 < 1 - y * η := by linarith [(abs_lt.mp hy_abs).2]
  have h1y_pos : 0 < 1 - y * η := by linarith
  let b : ℝ := η / (1 - y * η)
  have hb_sub : b - η = y * η ^ 2 / (1 - y * η) := by
    dsimp [b]; rw [div_sub' h1y_pos.ne']; congr 1; ring
  have hb_len : |b - η| ≤ 2 * η ^ 2 := by
    rw [hb_sub, abs_div, abs_mul, abs_of_nonneg (sq_nonneg η), abs_of_pos h1y_pos,
      div_le_iff₀ h1y_pos]; nlinarith [hy.le, sq_nonneg η]
  have hb_lo : η / 2 ≤ b := (le_div_iff₀ h1y_pos).mpr (by nlinarith [abs_lt.mp hy_abs])
  have hb_hi : b ≤ 2 * η := (div_le_iff₀ h1y_pos).mpr (by nlinarith [abs_lt.mp hy_abs])
  have hp1 : η ^ 2 * η ^ p = η ^ (1 - 2 * β) := by
    rw [← Real.rpow_two, ← Real.rpow_add hη₀]; congr 1; dsimp [p]; ring
  have hp2 : η * η ^ (1 - 2 * β) = η ^ (2 - 2 * β) := by
    nth_rw 1 [← Real.rpow_one η]; rw [← Real.rpow_add hη₀]; congr 1; ring
  have hrem_le : |(b - η) * η ^ p - y * η ^ (1 - 2 * β)| ≤ 2 * η ^ (2 - 2 * β) := by
    have hrem_id : (b - η) * η ^ p - y * η ^ (1 - 2 * β) =
        (y ^ 2 / (1 - y * η)) * η ^ (2 - 2 * β) := by
      have hne := h1y_pos.ne'
      rw [hb_sub, show (y * η ^ 2 / (1 - y * η)) * η ^ p = (y / (1 - y * η)) * (η ^ 2 * η ^ p)
        by ring, hp1, ← hp2]; field_simp; ring
    rw [hrem_id, abs_mul, abs_div, abs_of_nonneg (sq_nonneg y), abs_of_pos h1y_pos,
      abs_of_pos (Real.rpow_pos_of_pos hη₀ _)]
    exact mul_le_mul_of_nonneg_right
      ((div_le_iff₀ h1y_pos).mpr (by nlinarith [abs_lt.mp hy])) (Real.rpow_pos_of_pos hη₀ _).le
  have hint_sub : boundaryInt β y η - (b - η) * η ^ p =
      ∫ u in η..b, (u ^ p / (1 + y * u) - η ^ p) := by
    rw [show (b - η) * η ^ p = ∫ _ in η..b, η ^ p by simp [smul_eq_mul], boundaryInt]
    refine (intervalIntegral.integral_sub (ContinuousOn.intervalIntegrable fun u hu ↦
      ContinuousAt.continuousWithinAt ?_) intervalIntegrable_const).symm
    have hu_pos : 0 < u := by linarith [le_trans (le_min (by linarith) hb_lo) hu.1]
    have hyu : |y * u| < 1 / 2 := by
      rw [abs_mul, abs_of_pos hu_pos]
      nlinarith [hy.le, le_trans hu.2 (max_le (by linarith) hb_hi)]
    exact (Real.continuousAt_rpow_const u p (Or.inl hu_pos.ne')).div
      (continuousAt_const.add (continuousAt_const.mul continuousAt_id))
      (by linarith [(abs_lt.mp hyu).1])
  have hint_le : |∫ u in η..b, (u ^ p / (1 + y * u) - η ^ p)| ≤
      2 * (4 * M + 4) * η ^ (2 - 2 * β) := by
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := η) (b := b) (C := (4 * M + 4) * η ^ (-2 * β))
      (f := fun u ↦ u ^ p / (1 + y * u) - η ^ p) fun u hu ↦ ?_
    · rw [Real.norm_eq_abs] at hnorm
      have hp_comb : η ^ (-2 * β) * η ^ 2 = η ^ (2 - 2 * β) := by
        rw [← Real.rpow_two, ← Real.rpow_add hη₀]; congr 1; ring
      exact (hnorm.trans (mul_le_mul_of_nonneg_left hb_len (by positivity))).trans_eq
        (by rw [← hp_comb]; ring)
    · have hu_Icc : u ∈ uIcc η b := uIoc_subset_uIcc hu
      have hu_lo : η / 2 ≤ u := le_trans (le_min (by linarith) hb_lo) hu_Icc.1
      have hu_hi : u ≤ 2 * η := le_trans hu_Icc.2 (max_le (by linarith) hb_hi)
      have hu_pos : 0 < u := by linarith
      have hu_sub : |u - η| ≤ 2 * η ^ 2 := by
        have h1 : min η b ≤ u := hu_Icc.1; have h2 : u ≤ max η b := hu_Icc.2
        refine (?_ : |u - η| ≤ |b - η|).trans hb_len
        rcases le_total η b with hηb | hbη
        · rw [min_eq_left hηb] at h1; rw [max_eq_right hηb] at h2
          rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith
        · rw [min_eq_right hbη] at h1; rw [max_eq_left hbη] at h2
          rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith
      have hyu : |y * u| ≤ 1 / 2 := by rw [abs_mul, abs_of_pos hu_pos]; nlinarith [hy.le]
      have hden_lo : 1 / 2 ≤ 1 + y * u := by linarith [(abs_le.mp hyu).1]
      have hden_pos : 0 < 1 + y * u := by linarith
      let t : ℝ := u / η
      have ht_mem : t ∈ Icc (1 / 2 : ℝ) 2 :=
        ⟨(le_div_iff₀ hη₀).mpr (by linarith), (div_le_iff₀ hη₀).mpr hu_hi⟩
      have hmvt : |t ^ p - 1| ≤ M * |t - 1| := by
        have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
          (f := fun s : ℝ ↦ s ^ p) (f' := fun s : ℝ ↦ p * s ^ (p - 1))
          (fun _ hs ↦ (Real.hasDerivAt_rpow_const (Or.inl (by linarith [hs.1]))).hasDerivWithinAt)
          (fun _ hs ↦ by
            rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos (by linarith [hs.1]) _)]
            exact mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_nonpos (by norm_num) hs.1 (by dsimp [p]; linarith))
              (abs_nonneg p))
          (convex_Icc _ _) (⟨by norm_num, by norm_num⟩ : (1 : ℝ) ∈ Icc (1 / 2) 2) ht_mem
        rwa [Real.norm_eq_abs, Real.norm_eq_abs, Real.one_rpow] at h
      have ht_sub : |t - 1| ≤ 2 * η := by
        rw [show t - 1 = (u - η) / η by dsimp [t]; field_simp [hη₀.ne'], abs_div, abs_of_pos hη₀,
          div_le_iff₀ hη₀]; nlinarith [hu_sub]
      have hp_eta : η * η ^ p = η ^ (-2 * β) := by
        nth_rw 1 [← Real.rpow_one η]; rw [← Real.rpow_add hη₀]; congr 1; dsimp [p]; ring
      have hup_sub : |u ^ p - η ^ p| ≤ 2 * M * η ^ (-2 * β) := by
        have hu_eq : u ^ p - η ^ p = η ^ p * (t ^ p - 1) := by
          nth_rw 1 [show u = η * t by dsimp [t]; field_simp [hη₀.ne']]
          rw [Real.mul_rpow hη₀.le (by linarith [ht_mem.1])]; ring
        rw [hu_eq, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hη₀ p)]
        exact (mul_le_mul_of_nonneg_left
          (hmvt.trans (mul_le_mul_of_nonneg_left ht_sub (by positivity)))
          (Real.rpow_pos_of_pos hη₀ p).le).trans_eq (by rw [← hp_eta]; ring)
      rw [Real.norm_eq_abs, show u ^ p / (1 + y * u) - η ^ p =
          (u ^ p - η ^ p) / (1 + y * u) - (y * u * η ^ p) / (1 + y * u) by
            have hne := hden_pos.ne'; field_simp; ring]
      have hterm1 : |(u ^ p - η ^ p) / (1 + y * u)| ≤ 4 * M * η ^ (-2 * β) := by
        rw [abs_div, abs_of_pos hden_pos, div_le_iff₀ hden_pos]
        nlinarith [hup_sub, hden_lo, show 0 ≤ M * η ^ (-2 * β) by positivity]
      have hterm2 : |(y * u * η ^ p) / (1 + y * u)| ≤ 4 * η ^ (-2 * β) := by
        rw [abs_div, abs_mul, abs_mul, abs_of_pos hu_pos, abs_of_pos (Real.rpow_pos_of_pos hη₀ p),
          abs_of_pos hden_pos, div_le_iff₀ hden_pos]
        calc
          |y| * u * η ^ p ≤ (2 * η) * η ^ p :=
            mul_le_mul_of_nonneg_right (by nlinarith [hy.le, hu_hi, abs_nonneg y])
              (Real.rpow_pos_of_pos hη₀ p).le
          _ = 2 * η ^ (-2 * β) := by rw [← hp_eta]; ring
          _ ≤ 4 * η ^ (-2 * β) * (1 + y * u) := by
                nlinarith [hden_lo, Real.rpow_pos_of_pos hη₀ (-2 * β)]
      exact (abs_sub _ _).trans ((add_le_add hterm1 hterm2).trans_eq (by ring))
  calc
    |boundaryInt β y η - y * η ^ (1 - 2 * β)|
        = |(boundaryInt β y η - (b - η) * η ^ p) + ((b - η) * η ^ p - y * η ^ (1 - 2 * β))| := by
          ring_nf
    _ ≤ |boundaryInt β y η - (b - η) * η ^ p| + |(b - η) * η ^ p - y * η ^ (1 - 2 * β)| :=
          abs_add_le _ _
    _ ≤ (2 * (4 * M + 4) + 2) * η ^ (2 - 2 * β) := by rw [hint_sub]; linarith [hint_le, hrem_le]

private lemma tendsto_boundaryInt_sum {β x : ℝ} (hβ₀ : 0 < β) (hβ₁ : β < 1) (hx : |x| < 1) :
    Tendsto (fun η : ℝ ↦ boundaryInt β x η + boundaryInt β (-x) η) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨C₁, _, hb₁⟩ := norm_boundaryInt_sub_le (β := β) hβ₀ hx
  obtain ⟨C₂, _, hb₂⟩ := norm_boundaryInt_sub_le (β := β) (y := -x) hβ₀ (by simpa using hx)
  have hrpow : Tendsto (fun η : ℝ ↦ (C₁ + C₂) * η ^ (2 - 2 * β)) (𝓝[>] 0) (𝓝 0) := by
    have hc : ContinuousAt (fun η : ℝ ↦ (C₁ + C₂) * η ^ (2 - 2 * β)) 0 :=
      continuousAt_const.mul (Real.continuousAt_rpow_const 0 (2 - 2 * β) (Or.inr (by linarith)))
    have ht := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    rwa [Real.zero_rpow (by linarith), mul_zero] at ht
  refine tendsto_zero_iff_norm_tendsto_zero.mpr
    (tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hrpow
      (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_)
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 4)] with η hη
  rw [Real.norm_eq_abs]
  calc
    |boundaryInt β x η + boundaryInt β (-x) η|
        = |(boundaryInt β x η - x * η ^ (1 - 2 * β)) +
            (boundaryInt β (-x) η - (-x) * η ^ (1 - 2 * β))| := by ring_nf
    _ ≤ |boundaryInt β x η - x * η ^ (1 - 2 * β)| +
          |boundaryInt β (-x) η - (-x) * η ^ (1 - 2 * β)| := abs_add_le _ _
    _ ≤ (C₁ + C₂) * η ^ (2 - 2 * β) := by linarith [hb₁ η hη.1 hη.2.le, hb₂ η hη.1 hη.2.le]

private noncomputable def moebius (x t : ℝ) : ℝ := (x + t) / (1 + x * t)

private lemma moebius_den_pos {x t : ℝ} (hx : |x| < 1) (ht : t ∈ Icc (-1 : ℝ) 1) :
    0 < 1 + x * t := by
  have habs : |x * t| < 1 := by
    rw [abs_mul]; nlinarith [abs_nonneg x, abs_nonneg t, abs_le.mpr ht]
  linarith [(abs_lt.mp habs).1]

private lemma hasDerivAt_moebius {x t : ℝ} (hx : |x| < 1) (ht : t ∈ Icc (-1 : ℝ) 1) :
    HasDerivAt (moebius x) ((1 - x ^ 2) / (1 + x * t) ^ 2) t :=
  (((hasDerivAt_id' t).const_add x).div (((hasDerivAt_id' t).const_mul x).const_add 1)
    (moebius_den_pos hx ht).ne').congr_deriv (by ring)

private lemma strictMonoOn_moebius {x : ℝ} (hx : |x| < 1) :
    StrictMonoOn (moebius x) (Icc (-1 : ℝ) 1) := by
  have hc : 0 < 1 - x ^ 2 := by rcases abs_lt.mp hx with ⟨_, _⟩; nlinarith
  refine strictMonoOn_of_deriv_pos (convex_Icc (-1) 1)
    (fun _ ht ↦ (hasDerivAt_moebius hx ht).continuousAt.continuousWithinAt) fun _ ht ↦ ?_
  rw [interior_Icc] at ht; rw [(hasDerivAt_moebius hx (Ioo_subset_Icc_self ht)).deriv]
  exact div_pos hc (sq_pos_of_pos (moebius_den_pos hx (Ioo_subset_Icc_self ht)))

private lemma moebius_one {x : ℝ} (hx : |x| < 1) : moebius x 1 = 1 := by
  have hne : 1 + x ≠ 0 := by linarith [(abs_lt.mp hx).1]
  dsimp [moebius]; rw [mul_one, add_comm x 1, div_self hne]

private lemma moebius_neg_one {x : ℝ} (hx : |x| < 1) : moebius x (-1) = -1 := by
  have hne : 1 - x ≠ 0 := by linarith [(abs_lt.mp hx).2]
  dsimp [moebius]
  rw [mul_neg_one, ← sub_eq_add_neg, ← sub_eq_add_neg, show x - 1 = -(1 - x) by ring,
    neg_div, div_self hne]

private lemma image_moebius_Ioo {x a b : ℝ} (hx : |x| < 1) (ha : -1 ≤ a) (hab : a < b)
    (hb : b ≤ 1) : moebius x '' Ioo a b = Ioo (moebius x a) (moebius x b) := by
  have hmono := strictMonoOn_moebius hx
  have ha_mem : a ∈ Icc (-1 : ℝ) 1 := ⟨ha, hab.le.trans hb⟩
  have hb_mem : b ∈ Icc (-1 : ℝ) 1 := ⟨ha.trans hab.le, hb⟩
  rcases abs_lt.mp hx with ⟨hx₁, hx₂⟩
  ext y; simp only [mem_image, mem_Ioo]
  refine ⟨fun ⟨_, ⟨hta, htb⟩, hy⟩ ↦ hy ▸ ⟨hmono ha_mem ⟨ha.trans hta.le, htb.le.trans hb⟩ hta,
    hmono ⟨ha.trans hta.le, htb.le.trans hb⟩ hb_mem htb⟩, fun ⟨hya, hyb⟩ ↦ ?_⟩
  have hy_Ioo : y ∈ Ioo (-1 : ℝ) 1 :=
    ⟨lt_of_le_of_lt (moebius_neg_one hx ▸ hmono.monotoneOn ⟨le_rfl, by norm_num⟩ ha_mem ha) hya,
     lt_of_lt_of_le hyb (moebius_one hx ▸ hmono.monotoneOn hb_mem ⟨by norm_num, le_rfl⟩ hb)⟩
  have hden_y : 0 < 1 - x * y := by
    have h := moebius_den_pos (x := -x) (by simpa using hx) (Ioo_subset_Icc_self hy_Ioo)
    rwa [neg_mul, ← sub_eq_add_neg] at h
  let t : ℝ := moebius (-x) y
  have ht_sq : 1 - t ^ 2 = (1 - x ^ 2) * (1 - y ^ 2) / (1 - x * y) ^ 2 := by
    have hne := hden_y.ne'; dsimp [t, moebius]; simp only [neg_mul, ← sub_eq_add_neg]
    field_simp; ring
  have ht_abs : |t| < 1 := by
    have hpos : 0 < 1 - t ^ 2 := ht_sq ▸ div_pos (mul_pos (by nlinarith)
      (by nlinarith [hy_Ioo.1, hy_Ioo.2])) (sq_pos_of_pos hden_y)
    exact abs_lt.mpr ⟨by nlinarith, by nlinarith⟩
  have ht_mem : t ∈ Icc (-1 : ℝ) 1 := Ioo_subset_Icc_self (abs_lt.mp ht_abs)
  have hφt : moebius x t = y := by
    have hden_y_ne := hden_y.ne'; have hc_ne : 1 - x ^ 2 ≠ 0 := by nlinarith
    have hnum : x + t = y * (1 - x ^ 2) / (1 - x * y) := by
      dsimp [t, moebius]; simp only [neg_mul, ← sub_eq_add_neg]; field_simp; ring
    have hden_eq : 1 + x * t = (1 - x ^ 2) / (1 - x * y) := by
      dsimp [t, moebius]; simp only [neg_mul, ← sub_eq_add_neg]; field_simp; ring
    change (x + t) / (1 + x * t) = y
    rw [hnum, hden_eq, mul_div_assoc, mul_div_cancel_right₀ _ (div_ne_zero hc_ne hden_y_ne)]
  refine ⟨t, ⟨?_, ?_⟩, hφt⟩
  · by_contra! hle; exact (not_le_of_gt hya) (hφt ▸ hmono.monotoneOn ht_mem ha_mem hle)
  · by_contra! hge; exact (not_le_of_gt hyb) (hφt ▸ hmono.monotoneOn hb_mem ht_mem hge)

private lemma moebius_pullback_unnorm {β x ε : ℝ} (hβ₀ : 0 < β) (hx : |x| < 1)
    (hε₀ : 0 < ε) (hε₁ : ε < 1 - |x|) :
    let η := ε / (1 - x ^ 2)
    (∫ z in {z : ℝ | ε < |z|},
        ((max (1 - (x + z) ^ 2) 0) ^ β - (1 - x ^ 2) ^ β) / |z| ^ (1 + 2 * β)) =
      (1 - x ^ 2) ^ (-β) *
        ((∫ u in (η / (1 - x * η))..1, (1 - u ^ 2) ^ β / (u ^ (1 + 2 * β) * (1 + x * u))) +
          (∫ u in (η / (1 + x * η))..1, (1 - u ^ 2) ^ β / (u ^ (1 + 2 * β) * (1 - x * u))) -
          η ^ (-2 * β) / β) := by
  intro η; rcases abs_lt.mp hx with ⟨hx₁, hx₂⟩
  have hc : 0 < 1 - x ^ 2 := by nlinarith
  have hη₀ : 0 < η := div_pos hε₀ hc
  let g : ℝ → ℝ := fun y ↦ (max (1 - y ^ 2) 0) ^ β
  have hg_cont : Continuous g := (Real.continuous_rpow_const hβ₀.le).comp
    ((continuous_const.sub (continuous_id'.pow 2)).max continuous_const)
  have hint_pow := integrableOn_abs_rpow_abs_gt (by linarith : -(1 + 2 * β) < -1) hε₀
  have hint_g : IntegrableOn (fun z : ℝ ↦ g (x + z) / |z| ^ (1 + 2 * β))
      {z : ℝ | ε < |z|} volume := by
    refine hint_pow.mono' (((hg_cont.comp (continuous_const.add continuous_id')).continuousOn.div
      (continuous_abs.continuousOn.rpow_const fun _ hz ↦ Or.inl (hε₀.trans hz).ne')
      fun _ hz ↦ (Real.rpow_pos_of_pos (hε₀.trans hz) _).ne').aestronglyMeasurable
      (measurableSet_abs_gt ε)) ?_
    filter_upwards [ae_restrict_mem (measurableSet_abs_gt ε)] with z hz
    have hz_pos : 0 < |z| := hε₀.trans hz
    have hgle : |g (x + z)| ≤ 1 := by
      rw [abs_of_nonneg (Real.rpow_nonneg (le_max_right _ _) _)]
      exact (Real.rpow_le_rpow (le_max_right _ _)
        (max_le (sub_le_self 1 (sq_nonneg _)) zero_le_one) hβ₀.le).trans (by simp)
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (Real.rpow_pos_of_pos hz_pos _),
      Real.rpow_neg hz_pos.le, ← one_div]
    exact div_le_div_of_nonneg_right hgle (Real.rpow_pos_of_pos hz_pos _).le
  have hint_c : IntegrableOn (fun z : ℝ ↦ (1 - x ^ 2) ^ β / |z| ^ (1 + 2 * β))
      {z : ℝ | ε < |z|} volume :=
    IntegrableOn.congr_fun (hint_pow.const_mul ((1 - x ^ 2) ^ β))
      (fun _ hz ↦ by rw [Real.rpow_neg (hε₀.trans hz).le, div_eq_mul_inv]) (measurableSet_abs_gt ε)
  have hsplit_main :
      (∫ z in {z : ℝ | ε < |z|}, (g (x + z) - (1 - x ^ 2) ^ β) / |z| ^ (1 + 2 * β)) =
        (∫ z in {z : ℝ | ε < |z|}, g (x + z) / |z| ^ (1 + 2 * β)) -
          (1 - x ^ 2) ^ (-β) * (η ^ (-2 * β) / β) := by
    rw [setIntegral_congr_fun (measurableSet_abs_gt ε) (fun _ _ ↦ sub_div _ _ _),
      integral_sub hint_g hint_c]; congr 1
    have hc_int : (∫ z in {z : ℝ | ε < |z|}, (1 - x ^ 2) ^ β / |z| ^ (1 + 2 * β)) =
        (1 - x ^ 2) ^ β * ∫ z in {z : ℝ | ε < |z|}, |z| ^ (-1 - 2 * β) := by
      rw [← integral_const_mul]
      exact setIntegral_congr_fun (measurableSet_abs_gt ε) fun _ hz ↦ by
        rw [show -1 - 2 * β = -(1 + 2 * β) by ring, Real.rpow_neg (hε₀.trans hz).le, div_eq_mul_inv]
    rw [hc_int, setIntegral_abs_gt_rpow hβ₀ hε₀,
      show ε = (1 - x ^ 2) * η by dsimp [η]; field_simp [hc.ne'],
      Real.mul_rpow hc.le hη₀.le, ← mul_div_assoc, ← mul_assoc, ← Real.rpow_add hc,
      show β + -2 * β = -β by ring, mul_div_assoc]
  have hx_lo : -1 < x - ε := by linarith [neg_le_abs x]
  have hx_hi : x + ε < 1 := by linarith [le_abs_self x]
  let U : Set ℝ := Ioo (-1) (x - ε) ∪ Ioo (x + ε) 1
  have hshift : (∫ z in {z : ℝ | ε < |z|}, g (x + z) / |z| ^ (1 + 2 * β)) =
      ∫ y in U, (1 - y ^ 2) ^ β / |y - x| ^ (1 + 2 * β) := by
    rw [← integral_indicator (measurableSet_abs_gt ε),
      ← integral_indicator (measurableSet_Ioo.union measurableSet_Ioo)]
    refine (integral_congr_ae (Eventually.of_forall fun z ↦ ?_)).trans
      (integral_add_left_eq_self (μ := volume) x
        (f := fun y : ℝ ↦ U.indicator (fun y ↦ (1 - y ^ 2) ^ β / |y - x| ^ (1 + 2 * β)) y))
    by_cases hz : ε < |z|
    · by_cases hy : -1 < x + z ∧ x + z < 1
      · have hU_mem : x + z ∈ U := by
          rcases lt_or_ge z 0 with hzn | hzp
          · rw [abs_of_neg hzn] at hz; exact Or.inl ⟨hy.1, by linarith⟩
          · rw [abs_of_nonneg hzp] at hz; exact Or.inr ⟨by linarith, hy.2⟩
        simp [Set.mem_ofPred_eq, hz, hU_mem, g, max_eq_left (show 0 ≤ 1 - (x + z) ^ 2 by nlinarith)]
      · have hU_not : x + z ∉ U := by
          rintro (h1 | h2)
          · exact hy ⟨h1.1, by linarith [h1.2]⟩
          · exact hy ⟨by linarith [h2.1], h2.2⟩
        have h1y : 1 - (x + z) ^ 2 ≤ 0 := by by_contra! hpos; exact hy ⟨by nlinarith, by nlinarith⟩
        simp [Set.mem_ofPred_eq, hz, hU_not, g, max_eq_right h1y, Real.zero_rpow hβ₀.ne']
    · have hU_not : x + z ∉ U := by
        rintro (h1 | h2)
        · exact hz (by rw [abs_of_neg (by linarith [h1.2])]; linarith [h1.2])
        · exact hz (by rw [abs_of_pos (by linarith [h2.1])]; linarith [h2.1])
      simp [Set.mem_ofPred_eq, hz, hU_not]
  have hint_U1 : IntegrableOn (fun y : ℝ ↦ (1 - y ^ 2) ^ β / |y - x| ^ (1 + 2 * β))
      (Ioo (-1) (x - ε)) volume :=
    (ContinuousOn.integrableOn_compact isCompact_Icc <|
      ((continuousOn_const.sub (continuousOn_id.pow 2)).rpow_const fun _ _ ↦ Or.inr hβ₀.le).div
        ((continuousOn_id.sub continuousOn_const).norm.rpow_const fun _
          (hy : _ ∈ Icc (-1) (x - ε)) ↦
            Or.inl (norm_ne_zero_iff.mpr (ne_of_lt (by dsimp; linarith [hy.2]))))
        fun _ hy ↦ (Real.rpow_pos_of_pos
          (abs_pos.mpr (ne_of_lt (by dsimp; linarith [hy.2]))) _).ne').mono_set Ioo_subset_Icc_self
  have hint_U2 : IntegrableOn (fun y : ℝ ↦ (1 - y ^ 2) ^ β / |y - x| ^ (1 + 2 * β))
      (Ioo (x + ε) 1) volume :=
    (ContinuousOn.integrableOn_compact isCompact_Icc <|
      ((continuousOn_const.sub (continuousOn_id.pow 2)).rpow_const fun _ _ ↦ Or.inr hβ₀.le).div
        ((continuousOn_id.sub continuousOn_const).norm.rpow_const fun _ (hy : _ ∈ Icc (x + ε) 1) ↦
          Or.inl (norm_ne_zero_iff.mpr (ne_of_gt (by dsimp; linarith [hy.1]))))
        fun _ hy ↦ (Real.rpow_pos_of_pos
          (abs_pos.mpr (ne_of_gt (by dsimp; linarith [hy.1]))) _).ne').mono_set Ioo_subset_Icc_self
  let bp : ℝ := η / (1 - x * η); let bm : ℝ := η / (1 + x * η)
  have hη_mul : (1 - x ^ 2) * η = ε := mul_div_cancel₀ ε hc.ne'
  have h1x_minus : 0 < 1 - x * η := by
    have : (1 - x ^ 2) * (1 - x * η) = 1 - x * (x + ε) := by linear_combination -x * hη_mul
    have hpos := moebius_den_pos (x := -x) (t := x + ε) (by simpa using hx)
      ⟨by linarith, by linarith⟩
    nlinarith
  have h1x_plus : 0 < 1 + x * η := by
    have : (1 - x ^ 2) * (1 + x * η) = 1 - x * (x - ε) := by linear_combination x * hη_mul
    have hpos := moebius_den_pos (x := -x) (t := x - ε) (by simpa using hx)
      ⟨by linarith, by linarith⟩
    nlinarith
  have hbp_pos : 0 < bp := div_pos hη₀ h1x_minus
  have hbp_lt1 : bp < 1 := (div_lt_one h1x_minus).mpr (by
    have : (1 - x ^ 2) * (1 - x * η - η) = (1 + x) * (1 - (x + ε)) := by
      linear_combination -(x + 1) * hη_mul
    nlinarith)
  have hbm_pos : 0 < bm := div_pos hη₀ h1x_plus
  have hbm_lt1 : bm < 1 := (div_lt_one h1x_plus).mpr (by
    have : (1 - x ^ 2) * (1 + x * η - η) = (1 - x) * (1 + (x - ε)) := by
      linear_combination (x - 1) * hη_mul
    nlinarith)
  have hmoeb_integrand : ∀ t ∈ Ioo (-1 : ℝ) 1, t ≠ 0 →
      |(1 - x ^ 2) / (1 + x * t) ^ 2| •
        ((1 - (moebius x t) ^ 2) ^ β / |moebius x t - x| ^ (1 + 2 * β)) =
        (1 - x ^ 2) ^ (-β) * ((1 - t ^ 2) ^ β / (|t| ^ (1 + 2 * β) * (1 + x * t))) := by
    intro t ht ht0
    have hden : 0 < 1 + x * t := moebius_den_pos hx (Ioo_subset_Icc_self ht)
    have h1t : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
    have ht_abs : 0 < |t| := abs_pos.mpr ht0
    have h1φ : 1 - (moebius x t) ^ 2 = (1 - x ^ 2) * (1 - t ^ 2) / (1 + x * t) ^ 2 := by
      have hne := hden.ne'; dsimp [moebius]; field_simp; ring
    have hdiffφ : moebius x t - x = t * (1 - x ^ 2) / (1 + x * t) := by
      have hne := hden.ne'; dsimp [moebius]; field_simp; ring
    rw [smul_eq_mul, abs_of_pos (div_pos hc (sq_pos_of_pos hden)), h1φ, hdiffφ,
      abs_div, abs_mul, abs_of_pos hc, abs_of_pos hden,
      Real.div_rpow (mul_nonneg hc.le h1t.le) (sq_nonneg _), Real.mul_rpow hc.le h1t.le,
      Real.div_rpow (mul_nonneg ht_abs.le hc.le) hden.le, Real.mul_rpow ht_abs.le hc.le]
    set C : ℝ := 1 - x ^ 2; set E : ℝ := 1 + x * t
    have hE2β : (E ^ 2) ^ β = E ^ (2 * β) := by
      rw [← Real.rpow_natCast E 2, ← Real.rpow_mul hden.le]; congr 1
    have hC_pow : C * C ^ β / C ^ (1 + 2 * β) = C ^ (-β) := by
      nth_rw 1 [← Real.rpow_one C]; rw [← Real.rpow_add hc, ← Real.rpow_sub hc]; congr 1; ring
    have hE_pow : E ^ (1 + 2 * β) / (E ^ 2 * E ^ (2 * β)) = E⁻¹ := by
      rw [← Real.rpow_natCast E 2, ← Real.rpow_add hden, ← Real.rpow_sub hden,
        show 1 + 2 * β - ((2 : ℕ) + 2 * β) = -1 by push_cast; ring, Real.rpow_neg_one]
    have hrearr : (C / E ^ 2) * ((C ^ β * (1 - t ^ 2) ^ β / E ^ (2 * β)) /
        (|t| ^ (1 + 2 * β) * C ^ (1 + 2 * β) / E ^ (1 + 2 * β))) =
        (C * C ^ β / C ^ (1 + 2 * β)) *
          ((E ^ (1 + 2 * β) / (E ^ 2 * E ^ (2 * β))) *
            ((1 - t ^ 2) ^ β / |t| ^ (1 + 2 * β))) := by
      simp only [div_eq_mul_inv, mul_inv, inv_inv]; ring
    rw [hE2β, hrearr, hC_pow, hE_pow]; simp only [div_eq_mul_inv, mul_inv]; ring
  have himg_pos : moebius x '' Ioo bp 1 = Ioo (x + ε) 1 := by
    rw [image_moebius_Ioo hx (by linarith) hbp_lt1 le_rfl, moebius_one hx]
    have hnum : x + bp = (x + ε) * (1 + x * bp) := mul_right_cancel₀ h1x_minus.ne' <| by
      linear_combination (1 - x ^ 2 - x * ε) * div_mul_cancel₀ η h1x_minus.ne' + hη_mul
    congr 1; change (x + bp) / (1 + x * bp) = x + ε
    rw [hnum, mul_div_cancel_right₀ _ (moebius_den_pos hx ⟨by linarith, hbp_lt1.le⟩).ne']
  have himg_neg : moebius x '' Ioo (-1) (-bm) = Ioo (-1) (x - ε) := by
    rw [image_moebius_Ioo hx le_rfl (by linarith) (by linarith), moebius_neg_one hx]
    have hnum : x + -bm = (x - ε) * (1 + x * -bm) := mul_right_cancel₀ h1x_plus.ne' <| by
      linear_combination -(1 - x ^ 2 + x * ε) * div_mul_cancel₀ η h1x_plus.ne' - hη_mul
    congr 1; change (x + -bm) / (1 + x * -bm) = x - ε
    rw [hnum, mul_div_cancel_right₀ _ (moebius_den_pos hx ⟨by linarith, by linarith⟩).ne']
  have hpull_pos :
      (∫ y in Ioo (x + ε) 1, (1 - y ^ 2) ^ β / |y - x| ^ (1 + 2 * β)) =
        (1 - x ^ 2) ^ (-β) *
          ∫ u in bp..1, (1 - u ^ 2) ^ β / (u ^ (1 + 2 * β) * (1 + x * u)) := by
    have hsub_pos : Ioo bp 1 ⊆ Icc (-1 : ℝ) 1 := fun _ ht ↦ ⟨by linarith [ht.1], ht.2.le⟩
    rw [← himg_pos, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
      (fun _ ht ↦ (hasDerivAt_moebius hx (hsub_pos ht)).hasDerivWithinAt)
      ((strictMonoOn_moebius hx).injOn.mono hsub_pos)]
    rw [setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ by
        have hu0 : 0 < u := lt_trans hbp_pos hu.1
        rw [hmoeb_integrand u ⟨by linarith, hu.2⟩ hu0.ne', abs_of_pos hu0],
      integral_const_mul, intervalIntegral.integral_of_le hbp_lt1.le, integral_Ioc_eq_integral_Ioo]
  have hpull_neg :
      (∫ y in Ioo (-1) (x - ε), (1 - y ^ 2) ^ β / |y - x| ^ (1 + 2 * β)) =
        (1 - x ^ 2) ^ (-β) *
          ∫ u in bm..1, (1 - u ^ 2) ^ β / (u ^ (1 + 2 * β) * (1 - x * u)) := by
    have hsub_neg : Ioo (-1 : ℝ) (-bm) ⊆ Icc (-1 : ℝ) 1 := fun _ ht ↦ ⟨ht.1.le, by linarith [ht.2]⟩
    rw [← himg_neg, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
      (fun _ ht ↦ (hasDerivAt_moebius hx (hsub_neg ht)).hasDerivWithinAt)
      ((strictMonoOn_moebius hx).injOn.mono hsub_neg)]
    rw [setIntegral_congr_fun measurableSet_Ioo fun t ht ↦
        hmoeb_integrand t ⟨ht.1, lt_trans ht.2 (by linarith)⟩
          (lt_trans ht.2 (neg_lt_zero.mpr hbm_pos)).ne,
      integral_const_mul, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (by linarith : (-1 : ℝ) ≤ -bm)]
    congr 1
    rw [← intervalIntegral.integral_comp_neg
      (f := fun t ↦ (1 - t ^ 2) ^ β / (|t| ^ (1 + 2 * β) * (1 + x * t))) (a := bm) (b := 1)]
    refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun u hu ↦ ?_)
    rw [uIoc_of_le hbm_lt1.le] at hu
    simp only [neg_sq, abs_neg, abs_of_pos (lt_trans hbm_pos hu.1), mul_neg, ← sub_eq_add_neg]
  rw [hsplit_main, hshift, setIntegral_union
    (Set.disjoint_left.mpr fun _ h₁ h₂ ↦ by linarith [h₁.2, h₂.1])
    measurableSet_Ioo hint_U1 hint_U2, hpull_neg, hpull_pos]; ring

private lemma tendsto_unnorm_getoor {β x : ℝ} (hβ₀ : 0 < β) (hβ₁ : β < 1) (hx : |x| < 1) :
    Tendsto (fun ε : ℝ ↦
      ∫ z in {z : ℝ | ε < |z|},
        ((max (1 - (x + z) ^ 2) 0) ^ β - (1 - x ^ 2) ^ β) / |z| ^ (1 + 2 * β))
      (𝓝[>] 0) (𝓝 (-beta (1 - β) β)) := by
  rcases abs_lt.mp hx with ⟨hx₁, hx₂⟩
  have hc : 0 < 1 - x ^ 2 := by nlinarith
  let F_sub : ℝ → ℝ → ℝ := fun s u ↦ ((1 - u ^ 2) ^ β - 1) / (u ^ (1 + 2 * β) * (1 + s * u))
  have hF_int : ∀ s : ℝ, |s| < 1 → IntervalIntegrable (F_sub s) volume 0 1 := by
    intro s hs; rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]
    refine (((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp
      (intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < 1 - 2 * β))).const_mul
      (1 - |s|)⁻¹).mono' (((((continuousOn_const.sub (continuousOn_id.pow 2)).rpow_const
        fun _ _ ↦ Or.inr hβ₀.le).sub continuousOn_const).div
        ((continuousOn_id.rpow_const fun u (hu : u ∈ Ioo 0 1) ↦ Or.inl hu.1.ne').mul
          (continuousOn_const.add (continuousOn_const.mul continuousOn_id)))
        fun u hu ↦ mul_ne_zero (Real.rpow_pos_of_pos hu.1 _).ne'
          (moebius_den_pos hs (Ioo_subset_Icc_self ⟨by linarith [hu.1], hu.2⟩)).ne'
        ).aestronglyMeasurable measurableSet_Ioo) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    obtain ⟨h0, hle⟩ := one_sub_one_sub_sq_rpow_bounds hβ₀ hβ₁ hu
    have hden_s : 1 - |s| ≤ 1 + s * u := by
      have h1 : |s * u| ≤ |s| := by
        rw [abs_mul, abs_of_pos hu.1]; exact mul_le_of_le_one_right (abs_nonneg s) hu.2.le
      linarith [(abs_le.mp h1).1]
    have hden_pos : 0 < 1 - |s| := sub_pos.mpr hs
    have hpow : u ^ 2 / u ^ (1 + 2 * β) = u ^ (1 - 2 * β) := by
      rw [← Real.rpow_two, ← Real.rpow_sub hu.1]; congr 1; ring
    rw [Real.norm_eq_abs]; dsimp only [F_sub]
    rw [abs_div, show |(1 - u ^ 2) ^ β - 1| = 1 - (1 - u ^ 2) ^ β by
      rw [abs_of_nonpos (by linarith)]; ring,
      abs_mul, abs_of_pos (Real.rpow_pos_of_pos hu.1 _), abs_of_pos (by linarith)]
    exact (div_le_div₀ (sq_nonneg u) hle (mul_pos (Real.rpow_pos_of_pos hu.1 _) hden_pos)
      (mul_le_mul_of_nonneg_left hden_s (Real.rpow_pos_of_pos hu.1 _).le)).trans_eq (by
        rw [← hpow]; have hne1 := (Real.rpow_pos_of_pos hu.1 (1 + 2 * β)).ne'
        have hne2 := hden_pos.ne'; field_simp)
  have hF_prim_tendsto : ∀ s : ℝ, |s| < 1 →
      Tendsto (fun η : ℝ ↦ ∫ u in (η / (1 - s * η))..1, F_sub s u)
        (𝓝[>] 0) (𝓝 (∫ u in (0 : ℝ)..1, F_sub s u)) := by
    intro s hs
    have hprim := intervalIntegral.continuousOn_primitive_interval_left
      (by rw [uIcc_of_le zero_le_one]
          exact (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mp (hF_int s hs))
    rw [uIcc_of_le zero_le_one] at hprim
    have hc0 : ContinuousAt (fun η : ℝ ↦ η / (1 - s * η)) 0 :=
      continuousAt_id.div (continuousAt_const.sub (continuousAt_const.mul continuousAt_id))
        (by simp)
    refine (hprim 0 ⟨le_rfl, zero_le_one⟩).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (by simpa using hc0.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))) ?_)
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < (1 - |s|) / 2 by positivity)] with η hη
    have hsη : |s * η| < 1 / 2 := by
      rw [abs_mul, abs_of_pos hη.1]; nlinarith [abs_nonneg s, hs, hη.2]
    have hd : 0 < 1 - s * η := by linarith [(abs_lt.mp hsη).2]
    exact ⟨(div_pos hη.1 hd).le, (div_le_one hd).mpr
      (by nlinarith [mul_le_mul_of_nonneg_right (le_abs_self s) hη.1.le, abs_nonneg s, hs, hη.2])⟩
  let G_rat : ℝ → ℝ := fun u ↦ 2 * x ^ 2 * u ^ (1 - 2 * β) / (1 - x ^ 2 * u ^ 2)
  have hG_int : IntervalIntegrable G_rat volume 0 1 := by
    have hcont : ContinuousOn (fun u : ℝ ↦ 2 * x ^ 2 / (1 - x ^ 2 * u ^ 2)) (uIcc 0 1) := by
      rw [uIcc_of_le zero_le_one]
      refine continuousOn_const.div
        (continuousOn_const.sub (continuousOn_const.mul (continuousOn_id.pow 2))) fun u hu ↦ ?_
      have hu2 : u ^ 2 ≤ 1 := by nlinarith [hu.1, hu.2]
      exact ne_of_gt (by linarith [mul_le_of_le_one_right (sq_nonneg x) hu2])
    exact ((intervalIntegral.intervalIntegrable_rpow'
      (by linarith : -1 < 1 - 2 * β)).mul_continuousOn hcont).congr fun _ _ ↦ by dsimp [G_rat]; ring
  have hG_tendsto : Tendsto (fun η : ℝ ↦ ∫ u in η..1, G_rat u)
      (𝓝[>] 0) (𝓝 (∫ u in (0 : ℝ)..1, G_rat u)) := by
    have hprim := intervalIntegral.continuousOn_primitive_interval_left
      (by rw [uIcc_of_le zero_le_one]
          exact (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mp hG_int)
    rw [uIcc_of_le zero_le_one] at hprim
    exact (hprim 0 ⟨le_rfl, zero_le_one⟩).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within id
        (continuous_id.tendsto 0 |>.mono_left nhdsWithin_le_nhds)
        (by filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with _ hη using ⟨hη.1.le, hη.2.le⟩))
  let J : ℝ → ℝ := fun η ↦
    (∫ u in (η / (1 - x * η))..1, (1 - u ^ 2) ^ β / (u ^ (1 + 2 * β) * (1 + x * u))) +
      (∫ u in (η / (1 + x * η))..1, (1 - u ^ 2) ^ β / (u ^ (1 + 2 * β) * (1 - x * u))) -
      η ^ (-2 * β) / β
  have hJ_decomp : ∀ᶠ η in 𝓝[>] (0 : ℝ),
      J η = (∫ u in (η / (1 - x * η))..1, F_sub x u) +
        (∫ u in (η / (1 + x * η))..1, F_sub (-x) u) - 1 / β +
        (∫ u in η..1, G_rat u) - (boundaryInt β x η + boundaryInt β (-x) η) := by
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < min (1 / 4) ((1 - |x|) / 2) by positivity)]
      with η hη_mem
    rcases hη_mem with ⟨hη₀, hη_hi⟩
    have hη₄ : η < 1 / 4 := lt_of_lt_of_le hη_hi (min_le_left _ _)
    have hη_x : η < (1 - |x|) / 2 := lt_of_lt_of_le hη_hi (min_le_right _ _)
    have hxη_abs : |x * η| < 1 / 4 := by rw [abs_mul, abs_of_pos hη₀]; nlinarith [hx]
    have hd_minus : 0 < 1 - x * η := by linarith [(abs_lt.mp hxη_abs).2]
    have hd_plus : 0 < 1 + x * η := by linarith [(abs_lt.mp hxη_abs).1]
    let bp : ℝ := η / (1 - x * η); let bm : ℝ := η / (1 + x * η)
    have hbp_pos : 0 < bp := div_pos hη₀ hd_minus; have hbm_pos : 0 < bm := div_pos hη₀ hd_plus
    have hbp_lt1 : bp < 1 := (div_lt_one hd_minus).mpr
      (by nlinarith [mul_le_mul_of_nonneg_right (le_abs_self x) hη₀.le, abs_nonneg x])
    have hbm_lt1 : bm < 1 := (div_lt_one hd_plus).mpr
      (by nlinarith [mul_le_mul_of_nonneg_right (neg_le_abs x) hη₀.le, abs_nonneg x])
    have hcont_one : ∀ s : ℝ, |s| < 1 → ∀ a : ℝ, 0 < a → a ≤ 1 → ∀ b : ℝ, 0 < b → b ≤ 1 →
        IntervalIntegrable (fun u : ℝ ↦ u ^ (-1 - 2 * β) / (1 + s * u)) volume a b :=
      fun s hs a ha ha1 b hb hb1 ↦ ContinuousOn.intervalIntegrable fun u hu ↦
        ContinuousAt.continuousWithinAt <| (Real.continuousAt_rpow_const u (-1 - 2 * β)
          (Or.inl (lt_of_lt_of_le (lt_min ha hb) hu.1).ne')).div
          (continuousAt_const.add (continuousAt_const.mul continuousAt_id))
          (moebius_den_pos hs ⟨by linarith [lt_of_lt_of_le (lt_min ha hb) hu.1],
            hu.2.trans (max_le ha1 hb1)⟩).ne'
    have hsplit_s : ∀ s : ℝ, |s| < 1 → ∀ b : ℝ, 0 < b → b < 1 → b = η / (1 - s * η) →
        (∫ u in b..1, (1 - u ^ 2) ^ β / (u ^ (1 + 2 * β) * (1 + s * u))) =
          (∫ u in b..1, F_sub s u) +
            (∫ u in η..1, u ^ (-1 - 2 * β) / (1 + s * u)) - boundaryInt β s η := by
      intro s hs b hb0 hb1 hb_eq
      have hF_b := (hF_int s hs).mono_set (uIcc_subset_uIcc
        (by rw [uIcc_of_le zero_le_one]; exact ⟨hb0.le, hb1.le⟩)
        (by rw [uIcc_of_le zero_le_one]; exact ⟨zero_le_one, le_rfl⟩))
      have hone_b1 := hcont_one s hs b hb0 hb1.le 1 zero_lt_one le_rfl
      have heq_int : (∫ u in b..1, (1 - u ^ 2) ^ β / (u ^ (1 + 2 * β) * (1 + s * u))) =
          (∫ u in b..1, F_sub s u) + ∫ u in b..1, u ^ (-1 - 2 * β) / (1 + s * u) := by
        rw [← intervalIntegral.integral_add hF_b hone_b1]
        refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun u hu ↦ ?_)
        rw [uIoc_of_le hb1.le] at hu
        have hu0 : 0 < u := lt_trans hb0 hu.1
        have hne1 := (Real.rpow_pos_of_pos hu0 (1 + 2 * β)).ne'
        have hne2 := (moebius_den_pos hs ⟨by linarith, hu.2⟩).ne'
        dsimp [F_sub]; rw [show -1 - 2 * β = -(1 + 2 * β) by ring, Real.rpow_neg hu0.le]
        field_simp; ring
      have hadj := intervalIntegral.integral_add_adjacent_intervals
        (hcont_one s hs η hη₀ (by linarith) b hb0 hb1.le) hone_b1
      have hbi : boundaryInt β s η = ∫ u in η..b, u ^ (-1 - 2 * β) / (1 + s * u) := by
        rw [boundaryInt, hb_eq]
      linarith
    have hsplit_pos := hsplit_s x hx bp hbp_pos hbp_lt1 rfl
    have hsplit_neg :
        (∫ u in bm..1, (1 - u ^ 2) ^ β / (u ^ (1 + 2 * β) * (1 - x * u))) =
          (∫ u in bm..1, F_sub (-x) u) +
            (∫ u in η..1, u ^ (-1 - 2 * β) / (1 - x * u)) - boundaryInt β (-x) η := by
      simpa [neg_mul, ← sub_eq_add_neg] using
        hsplit_s (-x) (by simpa using hx) bm hbm_pos hbm_lt1 (by simp [bm, neg_mul])
    have hη_comb :
        (∫ u in η..1, u ^ (-1 - 2 * β) / (1 + x * u)) +
          (∫ u in η..1, u ^ (-1 - 2 * β) / (1 - x * u)) - η ^ (-2 * β) / β =
          -1 / β + ∫ u in η..1, G_rat u := by
      have hone_p := hcont_one x hx η hη₀ (by linarith) 1 zero_lt_one le_rfl
      have hone_m : IntervalIntegrable (fun u : ℝ ↦ u ^ (-1 - 2 * β) / (1 - x * u)) volume η 1 := by
        simpa [neg_mul, ← sub_eq_add_neg] using
          hcont_one (-x) (by simpa using hx) η hη₀ (by linarith) 1 zero_lt_one le_rfl
      have h2pow_int : IntervalIntegrable (fun u : ℝ ↦ 2 * u ^ (-1 - 2 * β)) volume η 1 :=
        ContinuousOn.intervalIntegrable fun u hu ↦ ContinuousAt.continuousWithinAt <| by
          rw [uIcc_of_le (by linarith : η ≤ 1)] at hu
          exact continuousAt_const.mul
            (Real.continuousAt_rpow_const u _ (Or.inl (lt_of_lt_of_le hη₀ hu.1).ne'))
      have hG_η := hG_int.mono_set (uIcc_subset_uIcc
        (by rw [uIcc_of_le zero_le_one]; exact ⟨hη₀.le, by linarith⟩)
        (by rw [uIcc_of_le zero_le_one]; exact ⟨zero_le_one, le_rfl⟩))
      have hsum_eq :
          (∫ u in η..1, u ^ (-1 - 2 * β) / (1 + x * u)) +
            (∫ u in η..1, u ^ (-1 - 2 * β) / (1 - x * u)) =
            (∫ u in η..1, 2 * u ^ (-1 - 2 * β)) + ∫ u in η..1, G_rat u := by
        rw [← intervalIntegral.integral_add hone_p hone_m,
          ← intervalIntegral.integral_add h2pow_int hG_η]
        refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun u hu ↦ ?_)
        rw [uIoc_of_le (by linarith : η ≤ 1)] at hu
        have hu0 : 0 < u := lt_trans hη₀ hu.1
        have hd1 := (moebius_den_pos hx ⟨by linarith, hu.2⟩).ne'
        have hd2 : 1 - x * u ≠ 0 := by
          have h := (moebius_den_pos (x := -x) (by simpa using hx) ⟨by linarith, hu.2⟩).ne'
          rwa [neg_mul, ← sub_eq_add_neg] at h
        have hd3 : 1 - x ^ 2 * u ^ 2 ≠ 0 :=
          (show 1 - x ^ 2 * u ^ 2 = (1 + x * u) * (1 - x * u) by ring) ▸ mul_ne_zero hd1 hd2
        have hp : u ^ (1 - 2 * β) = u ^ (-1 - 2 * β) * u ^ 2 := by
          rw [← Real.rpow_two, ← Real.rpow_add hu0]; congr 1; ring
        dsimp [G_rat]; rw [hp]; field_simp; ring
      have h2pow_val : (∫ u in η..1, 2 * u ^ (-1 - 2 * β)) = η ^ (-2 * β) / β - 1 / β := by
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
          (f := fun u : ℝ ↦ -u ^ (-2 * β) / β) (f' := fun u : ℝ ↦ 2 * u ^ (-1 - 2 * β))
          (fun _ hu ↦ by
            rw [uIcc_of_le (by linarith : η ≤ 1)] at hu
            refine (((Real.hasDerivAt_rpow_const (p := -2 * β)
              (Or.inl (lt_of_lt_of_le hη₀ hu.1).ne')).neg).div_const β).congr_deriv ?_
            have hb_ne := hβ₀.ne'; rw [show -2 * β - 1 = -1 - 2 * β by ring]; field_simp) h2pow_int
        rw [hftc, Real.one_rpow]; ring
      rw [hsum_eq, h2pow_val]; ring
    change ((∫ u in bp..1, (1 - u ^ 2) ^ β / (u ^ (1 + 2 * β) * (1 + x * u))) +
      (∫ u in bm..1, (1 - u ^ 2) ^ β / (u ^ (1 + 2 * β) * (1 - x * u))) - η ^ (-2 * β) / β) =
      (∫ u in bp..1, F_sub x u) + (∫ u in bm..1, F_sub (-x) u) - 1 / β +
      (∫ u in η..1, G_rat u) - (boundaryInt β x η + boundaryInt β (-x) η)
    rw [hsplit_pos, hsplit_neg]; linear_combination hη_comb
  have hJ_lim_val :
      (∫ u in (0 : ℝ)..1, F_sub x u) + (∫ u in (0 : ℝ)..1, F_sub (-x) u) - 1 / β +
        (∫ u in (0 : ℝ)..1, G_rat u) = -(1 - x ^ 2) ^ β * beta (1 - β) β := by
    have hrem_int : IntervalIntegrable
        (fun u : ℝ ↦ 2 * x ^ 2 * u ^ (1 - 2 * β) * (1 - u ^ 2) ^ β / (1 - x ^ 2 * u ^ 2))
        volume 0 1 := by
      have hcont : ContinuousOn
          (fun u : ℝ ↦ 2 * x ^ 2 * (1 - u ^ 2) ^ β / (1 - x ^ 2 * u ^ 2)) (uIcc 0 1) := by
        rw [uIcc_of_le zero_le_one]
        refine (continuousOn_const.mul ((continuousOn_const.sub (continuousOn_id.pow 2)).rpow_const
          fun _ _ ↦ Or.inr hβ₀.le)).div
          (continuousOn_const.sub (continuousOn_const.mul (continuousOn_id.pow 2))) fun u hu ↦ ?_
        have hu2 : u ^ 2 ≤ 1 := by nlinarith [hu.1, hu.2]
        exact ne_of_gt (by linarith [mul_le_of_le_one_right (sq_nonneg x) hu2])
      exact ((intervalIntegral.intervalIntegrable_rpow'
        (by linarith : -1 < 1 - 2 * β)).mul_continuousOn hcont).congr fun _ _ ↦ by ring
    have halg :
        (∫ u in (0 : ℝ)..1, F_sub x u) + (∫ u in (0 : ℝ)..1, F_sub (-x) u) +
          (∫ u in (0 : ℝ)..1, G_rat u) =
          2 * (∫ u in (0 : ℝ)..1, ((1 - u ^ 2) ^ β - 1) * u ^ (-1 - 2 * β)) +
            ∫ u in (0 : ℝ)..1,
              2 * x ^ 2 * u ^ (1 - 2 * β) * (1 - u ^ 2) ^ β / (1 - x ^ 2 * u ^ 2) := by
      rw [← intervalIntegral.integral_add (hF_int x hx) (hF_int (-x) (by simpa using hx)),
        ← intervalIntegral.integral_add
          ((hF_int x hx).add (hF_int (-x) (by simpa using hx))) hG_int,
        ← intervalIntegral.integral_const_mul 2,
        ← intervalIntegral.integral_add
          (intervalIntegrable_one_sub_sq_rpow_sub_one hβ₀ hβ₁) hrem_int]
      refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun u hu ↦ ?_)
      rw [uIoc_of_le zero_le_one] at hu
      have hd1 := (moebius_den_pos hx ⟨by linarith [hu.1], hu.2⟩).ne'
      have hd2 : 1 - x * u ≠ 0 := by
        have h := (moebius_den_pos (x := -x) (by simpa using hx) ⟨by linarith [hu.1], hu.2⟩).ne'
        rwa [neg_mul, ← sub_eq_add_neg] at h
      have hd3 : 1 - x ^ 2 * u ^ 2 ≠ 0 :=
        (show 1 - x ^ 2 * u ^ 2 = (1 + x * u) * (1 - x * u) by ring) ▸ mul_ne_zero hd1 hd2
      have hp1 : u ^ (-1 - 2 * β) = (u ^ (1 + 2 * β))⁻¹ := by
        rw [show -1 - 2 * β = -(1 + 2 * β) by ring, Real.rpow_neg hu.1.le]
      have hp2 : u ^ (1 - 2 * β) = (u ^ (1 + 2 * β))⁻¹ * u ^ 2 := by
        rw [← hp1, ← Real.rpow_two, ← Real.rpow_add hu.1]; congr 1; ring
      have hfrac : (1 + x * u)⁻¹ + (1 - x * u)⁻¹ = 2 * (1 - x ^ 2 * u ^ 2)⁻¹ := by
        apply mul_right_cancel₀ hd3
        rw [mul_assoc, inv_mul_cancel₀ hd3, mul_one, add_mul,
          show 1 - x ^ 2 * u ^ 2 = (1 + x * u) * (1 - x * u) by ring,
          inv_mul_cancel_left₀ hd1, mul_comm (1 + x * u), inv_mul_cancel_left₀ hd2]; ring
      have hrat : (1 - x ^ 2 * u ^ 2)⁻¹ = 1 + x ^ 2 * u ^ 2 * (1 - x ^ 2 * u ^ 2)⁻¹ := by
        linear_combination mul_inv_cancel₀ hd3
      dsimp [F_sub, G_rat]; rw [hp1, hp2, neg_mul, ← sub_eq_add_neg]
      simp only [div_eq_mul_inv, mul_inv]
      linear_combination ((1 - u ^ 2) ^ β - 1) * (u ^ (1 + 2 * β))⁻¹ * hfrac +
        2 * ((1 - u ^ 2) ^ β - 1) * (u ^ (1 + 2 * β))⁻¹ * hrat
    linarith [two_mul_integral_one_sub_sq_rpow_sub_one hβ₀ hβ₁,
      integral_rational_beta_eq hβ₀ hβ₁ hx₁ hx₂]
  have hJ_tendsto : Tendsto J (𝓝[>] 0) (𝓝 (-(1 - x ^ 2) ^ β * beta (1 - β) β)) := by
    have hraw := (((hF_prim_tendsto x hx).add
      (by simpa [neg_mul, ← sub_eq_add_neg] using hF_prim_tendsto (-x) (by simpa using hx))).sub
      (tendsto_const_nhds (x := 1 / β)) |>.add hG_tendsto).sub (tendsto_boundaryInt_sum hβ₀ hβ₁ hx)
    rw [sub_zero, hJ_lim_val] at hraw
    exact hraw.congr' (hJ_decomp.mono fun _ h ↦ h.symm)
  have hcomp := (hJ_tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
    (by simpa using ((continuous_id'.div_const (1 - x ^ 2)).tendsto 0 |>.mono_left
      (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))))
    (by filter_upwards [self_mem_nhdsWithin] with _ hε using div_pos hε hc))).const_mul
    ((1 - x ^ 2) ^ (-β))
  have hcancel : (1 - x ^ 2) ^ (-β) * (-(1 - x ^ 2) ^ β * beta (1 - β) β) = -beta (1 - β) β := by
    linear_combination -beta (1 - β) β *
      (by rw [← Real.rpow_add hc, neg_add_cancel, Real.rpow_zero] :
        (1 - x ^ 2) ^ (-β) * (1 - x ^ 2) ^ β = 1)
  rw [hcancel] at hcomp
  exact hcomp.congr' (by filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr hx)] with _ hε using
    (moebius_pullback_unnorm hβ₀ hx hε.1 hε.2).symm)

/-- One-dimensional principal-value convergence for $s_r$: for $\alpha \in (0, 2)$, $r > 0$,
and $u \in (-r, r)$, $\lim_{\varepsilon \to 0^+} \int_{|w| > \varepsilon}
\frac{s_r(u + w) - s_r(u)}{|w|^{1 + \alpha}}\,dw = -1$. -/
theorem tendsto_setIntegral_oneDimBallProfile_sub_div {α r u : ℝ}
    (hα₀ : 0 < α) (hα₂ : α < 2) (hr : 0 < r) (hu₁ : -r < u) (hu₂ : u < r) :
    Tendsto
      (fun ε : ℝ ↦
        ∫ w in {w : ℝ | ε < |w|},
          (oneDimBallProfile α r (u + w) - oneDimBallProfile α r u) / |w| ^ (1 + α))
      (𝓝[>] 0) (𝓝 (-1)) := by
  let β : ℝ := α / 2; have hβ₀ : 0 < β := by positivity
  have hβ₁ : β < 1 := by dsimp [β]; linarith
  let x : ℝ := u / r
  have hx : |x| < 1 := by rw [abs_div, abs_of_pos hr, div_lt_one hr]; exact abs_lt.mpr ⟨hu₁, hu₂⟩
  have hscale : ∀ ε > 0,
      (∫ w in {w : ℝ | ε < |w|},
          (oneDimBallProfile α r (u + w) - oneDimBallProfile α r u) / |w| ^ (1 + α)) =
        stableProfileConst α *
          ∫ z in {z : ℝ | ε / r < |z|},
            ((max (1 - (x + z) ^ 2) 0) ^ β - (1 - x ^ 2) ^ β) / |z| ^ (1 + 2 * β) := by
    intro ε hε
    let s_z : Set ℝ := {z : ℝ | ε / r < |z|}; let s_w : Set ℝ := {w : ℝ | ε < |w|}
    let k_z : ℝ → ℝ := fun z ↦
      ((max (1 - (x + z) ^ 2) 0) ^ β - (1 - x ^ 2) ^ β) / |z| ^ (1 + 2 * β)
    let k_w : ℝ → ℝ := fun w ↦
      (oneDimBallProfile α r (u + w) - oneDimBallProfile α r u) / |w| ^ (1 + α)
    have hcomp := Measure.integral_comp_mul_left (fun w ↦ s_w.indicator k_w w) r
    rw [abs_inv, abs_of_pos hr, smul_eq_mul, integral_indicator (measurableSet_abs_gt ε)] at hcomp
    have hscale_int : (∫ w in s_w, k_w w) = r * ∫ z : ℝ, s_w.indicator k_w (r * z) := by
      have : r * (r⁻¹ * ∫ w in s_w, k_w w) = ∫ w in s_w, k_w w := mul_inv_cancel_left₀ hr.ne' _
      rw [← this, ← hcomp]
    rw [show (∫ w in {w : ℝ | ε < |w|},
        (oneDimBallProfile α r (u + w) - oneDimBallProfile α r u) / |w| ^ (1 + α)) =
      ∫ w in s_w, k_w w from rfl, hscale_int, ← integral_const_mul,
      ← integral_indicator (measurableSet_abs_gt (ε / r)), ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
    change r * s_w.indicator k_w (r * z) = stableProfileConst α * s_z.indicator k_z z
    by_cases hz : ε / r < |z|
    · have hw : ε < |r * z| := by rw [abs_mul, abs_of_pos hr]; exact (div_lt_iff₀' hr).mp hz
      have hz0 : 0 < |z| := lt_trans (div_pos hε hr) hz
      have hprof : ∀ t : ℝ, oneDimBallProfile α r (r * t) =
          stableProfileConst α * r ^ (2 * β) * (max (1 - t ^ 2) 0) ^ β := fun t ↦ by
        rw [oneDimBallProfile_apply, show r ^ 2 - (r * t) ^ 2 = r ^ 2 * (1 - t ^ 2) by ring,
          show (0 : ℝ) = r ^ 2 * 0 by ring, ← mul_max_of_nonneg _ _ (sq_nonneg r),
          Real.mul_rpow (sq_nonneg r) (le_max_right _ _),
          ← Real.rpow_natCast r 2, ← Real.rpow_mul hr.le]; dsimp [β]; ring_nf
      have hu_eq : u = r * x := by dsimp [x]; field_simp [hr.ne']
      have hx2 : 0 ≤ 1 - x ^ 2 := by rcases abs_lt.mp hx with ⟨_, _⟩; nlinarith
      have hpow_r : r ^ (1 + 2 * β) = r * r ^ (2 * β) := by
        nth_rw 2 [← Real.rpow_one r]; rw [← Real.rpow_add hr]
      rw [indicator_of_mem (show r * z ∈ s_w from hw), indicator_of_mem (show z ∈ s_z from hz)]
      dsimp [k_w, k_z]
      rw [show u + r * z = r * (x + z) by rw [hu_eq]; ring, hprof (x + z), hu_eq, hprof x,
        max_eq_left hx2, abs_mul, abs_of_pos hr, show 1 + α = 1 + 2 * β by dsimp [β]; ring,
        Real.mul_rpow hr.le hz0.le, hpow_r]
      have hr_ne := hr.ne'; have hr2b := (Real.rpow_pos_of_pos hr (2 * β)).ne'
      have hz_ne := (Real.rpow_pos_of_pos hz0 (1 + 2 * β)).ne'; field_simp
    · have hw : ¬ (ε < |r * z|) := by
        rw [abs_mul, abs_of_pos hr]; exact mt (div_lt_iff₀' hr).mpr hz
      rw [indicator_of_notMem (show r * z ∉ s_w from hw),
        indicator_of_notMem (show z ∉ s_z from hz), mul_zero, mul_zero]
  have hlim := ((tendsto_unnorm_getoor hβ₀ hβ₁ hx).comp
    (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (by simpa using ((continuous_id'.div_const r).tendsto 0 |>.mono_left
        (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))))
      (by filter_upwards [self_mem_nhdsWithin] with _ hε using div_pos hε hr))).const_mul
    (stableProfileConst α)
  have hval : stableProfileConst α * (-beta (1 - β) β) = -1 := by
    dsimp [β]; linear_combination -(stableProfileConst_mul_beta hα₀ hα₂)
  rw [hval] at hlim
  exact hlim.congr' (by filter_upwards [self_mem_nhdsWithin] with ε hε using (hscale ε hε).symm)

/-- Combined integrability and principal-value evaluation for $s_r$ on $(-r, r)$. -/
theorem getoor_oneDimBallProfile_pv {α r u : ℝ}
    (hα₀ : 0 < α) (hα₂ : α < 2) (hr : 0 < r) (hu₁ : -r < u) (hu₂ : u < r) :
    (∀ ε > 0, IntegrableOn
      (fun w : ℝ ↦ (oneDimBallProfile α r (u + w) - oneDimBallProfile α r u) / |w| ^ (1 + α))
      {w : ℝ | ε < |w|} volume) ∧
      Tendsto
        (fun ε : ℝ ↦
          ∫ w in {w : ℝ | ε < |w|},
            (oneDimBallProfile α r (u + w) - oneDimBallProfile α r u) / |w| ^ (1 + α))
        (𝓝[>] 0) (𝓝 (-1)) :=
  ⟨fun _ hε ↦ integrableOn_oneDimBallProfile_sub_div hα₀ hα₂ hr u hε,
    tendsto_setIntegral_oneDimBallProfile_sub_div hα₀ hα₂ hr hu₁ hu₂⟩

/-- Evaluation of the principal-value `limUnder` integral for $s_r$ on $(-r, r)$. -/
theorem limUnder_setIntegral_oneDimBallProfile_sub_div {α r u : ℝ}
    (hα₀ : 0 < α) (hα₂ : α < 2) (hr : 0 < r) (hu₁ : -r < u) (hu₂ : u < r) :
    limUnder (𝓝[>] (0 : ℝ))
      (fun ε : ℝ ↦
        ∫ w in {w : ℝ | ε < |w|},
          (oneDimBallProfile α r (u + w) - oneDimBallProfile α r u) / |w| ^ (1 + α)) = -1 :=
  (tendsto_setIntegral_oneDimBallProfile_sub_div hα₀ hα₂ hr hu₁ hu₂).limUnder_eq

end OneDimGetoorIdentity

end Papers.arxiv_2503_12272
