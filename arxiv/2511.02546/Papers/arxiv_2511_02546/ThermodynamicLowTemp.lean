module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. H. Naghizadeh Ardabili, Omid Yahyayi
   Monem, Morteza Nattagh Najafi, Hosein Mohammadzadeh, "Haldane-Inspired Generalized
   Statistics", arXiv:2511.02546 (v1), https://arxiv.org/abs/2511.02546v1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_02546.ThermodynamicHighTemp

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.MeasureTheory.Integral.RpowLaplace

/-!
# Low-Temperature Asymptotic Curvature Scaling for $\alpha$-Statistics

Formalizes the low-temperature ($z = e^L \to +\infty$, $\gamma = -L \to -\infty$) asymptotic
scaling of thermodynamic scalar curvature for $0 < \alpha \le 1$ and $D/\sigma > 0$ in Section 6 of
M. H. Naghizadeh Ardabili, Omid Yahyayi Monem, M. Nattagh Najafi, and H. Mohammadzadeh,
*Haldane-Inspired Generalized Statistics* (`arXiv:2511.02546v1`, `BPT.tex:413-448`).

## Main declarations

* `secondDerivMomentIntegral_eq_neg_mul_negDerivMomentIntegral`: integration by parts identity
  $K_p(\gamma) = -p\, J_{p-1}(\gamma)$ for $p > 0$.
* `alphaNegDerivMoment`, `alphaNegDerivVariance`, `alphaNegDerivVariance_pos`: moments and
  strictly positive variance $\sigma_\alpha^2 > 0$ of $-n'(\alpha, \cdot)$.
* `tendsto_curvature_neg_large_L`, `tendsto_rpow_mul_curvature_neg_large_L_atBot`,
  `curvature_neg_neg_gamma`: exact low-temperature scaling
  $L^{D/\sigma - 1} R(\alpha, 1, e^L) \to -\Gamma(D/\sigma) / \sigma_\alpha^2 < 0$.
-/

public section

namespace Papers.arxiv_2511_02546

open MeasureTheory Filter Set Topology
open scoped ContDiff

/-- For any $p > 0$ and $\gamma$ in `inPhiDomain alpha`, integration by parts gives
`secondDerivMomentIntegral alpha p gamma = -p * negDerivMomentIntegral alpha (p - 1) gamma`. -/
theorem secondDerivMomentIntegral_eq_neg_mul_negDerivMomentIntegral {alpha p gamma : ℝ}
    (hp : 0 < p) (hgamma : inPhiDomain alpha gamma) :
    secondDerivMomentIntegral alpha p gamma =
      -p * negDerivMomentIntegral alpha (p - 1) gamma := by
  let u : ℝ → ℝ := fun E ↦ E ^ p
  let u' : ℝ → ℝ := fun E ↦ p * E ^ (p - 1)
  let v : ℝ → ℝ := fun E ↦ -deriv (nOfPhi alpha) (E + gamma)
  let v' : ℝ → ℝ := fun E ↦ -iteratedDeriv 2 (nOfPhi alpha) (E + gamma)
  have hu : ∀ E ∈ Ioi (0 : ℝ), HasDerivAt u (u' E) E := fun E hE ↦
    Real.hasDerivAt_rpow_const (Or.inl (mem_Ioi.mp hE).ne')
  have hv : ∀ E ∈ Ioi (0 : ℝ), HasDerivAt v (v' E) E := fun E hE ↦ by
    have hdom : inPhiDomain alpha (E + gamma) := hgamma.mono (by linarith [mem_Ioi.mp hE])
    have hd : DifferentiableAt ℝ (deriv (nOfPhi alpha)) (E + gamma) := by
      simpa [iteratedDeriv_one] using
        ((contDiffOn_iteratedDeriv_nOfPhi alpha 1).differentiableOn (by simp)).differentiableAt
          ((isOpen_inPhiDomain alpha).mem_nhds hdom)
    have hcomp : HasDerivAt (fun x : ℝ ↦ deriv (nOfPhi alpha) (x + gamma))
        (deriv (deriv (nOfPhi alpha)) (E + gamma)) E := by
      simpa only [Function.comp_def, id_eq, mul_one] using
        hd.hasDerivAt.comp E ((hasDerivAt_id E).add_const gamma)
    rw [show v' E = -deriv (deriv (nOfPhi alpha)) (E + gamma) by
      dsimp [v']; rw [iteratedDeriv_succ, iteratedDeriv_one]]
    exact hcomp.neg
  have huv' : IntegrableOn (u * v') (Ioi 0) :=
    IntegrableOn.congr_fun (integrableOn_secondDerivMomentIntegral (by linarith : -1 < p) hgamma)
      (fun E _ ↦ by dsimp [u, v']; ring) measurableSet_Ioi
  have hu'v : IntegrableOn (u' * v) (Ioi 0) :=
    IntegrableOn.congr_fun
      ((integrableOn_negDerivMomentIntegral (by linarith : -1 < p - 1) hgamma).const_mul p)
      (fun E _ ↦ by dsimp [u', v]; ring) measurableSet_Ioi
  have hzero : Tendsto (u * v) (𝓝[>] 0) (𝓝 0) := by
    have hu0 : Tendsto u (𝓝[>] 0) (𝓝 0) :=
      ((Real.continuousAt_rpow_const 0 p (Or.inr hp.le)).tendsto).mono_left nhdsWithin_le_nhds
      |>.trans_eq (by simp [Real.zero_rpow hp.ne'])
    have hc : ContinuousAt (deriv (nOfPhi alpha)) gamma := by
      simpa [iteratedDeriv_one] using
        (contDiffOn_iteratedDeriv_nOfPhi alpha 1).continuousOn.continuousAt
          ((isOpen_inPhiDomain alpha).mem_nhds hgamma)
    have hc0 : ContinuousAt (fun E ↦ deriv (nOfPhi alpha) (E + gamma)) 0 := by
      simpa [Function.comp_def, Pi.add_apply] using
        hc.comp_of_eq (continuousAt_id.add continuousAt_const) (by simp)
    exact (hu0.mul (hc0.neg.tendsto.mono_left nhdsWithin_le_nhds)).trans_eq
      (congrArg 𝓝 (zero_mul _))
  have hinf : Tendsto (u * v) atTop (𝓝 0) := by
    obtain ⟨C, _, hC_bd⟩ := norm_iteratedDeriv_nOfPhi_le hgamma 1
    have hbd : ∀ᶠ E in atTop,
        ‖(u * v) E‖ ≤ (C * Real.exp (-gamma)) * (E ^ p * Real.exp (-E)) := by
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with E hE
      have h1 : ‖deriv (nOfPhi alpha) (E + gamma)‖ ≤ C * Real.exp (-(E + gamma)) := by
        simpa [iteratedDeriv_one] using hC_bd (E + gamma) (by linarith)
      have h1' :
          |(-deriv (nOfPhi alpha) (E + gamma))| ≤ C * Real.exp (-gamma) * Real.exp (-E) := by
        simpa [Real.norm_eq_abs, abs_neg, show -(E + gamma) = -gamma + -E by ring,
          Real.exp_add, mul_assoc] using h1
      rw [Pi.mul_apply, Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg hE p)]
      exact (mul_le_mul_of_nonneg_left h1' (Real.rpow_nonneg hE p)).trans_eq (by ring)
    exact squeeze_zero_norm' hbd
      (by simpa [mul_zero] using (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero p 1
        zero_lt_one).const_mul (C * Real.exp (-gamma)))
  have hibp := integral_Ioi_mul_deriv_eq_deriv_mul hu hv huv' hu'v hzero hinf
  rw [secondDerivMomentIntegral_def, negDerivMomentIntegral_def,
    setIntegral_congr_fun measurableSet_Ioi fun E _ ↦ (by dsimp [u, v']; ring :
      -iteratedDeriv 2 (nOfPhi alpha) (E + gamma) * E ^ p = u E * v' E),
    hibp, setIntegral_congr_fun measurableSet_Ioi (f := fun E ↦ u' E * v E)
      (g := fun E ↦ p * (-deriv (nOfPhi alpha) (E + gamma) * E ^ (p - 1)))
      fun E _ ↦ by dsimp [u', v]; ring, integral_const_mul]
  ring

private theorem negDeriv_nOfPhi_exp_bounds {alpha : ℝ} (ha0 : 0 < alpha) (ha1 : alpha ≤ 1) :
    ∃ C_neg C_pos : ℝ, 0 < C_neg ∧ 0 < C_pos ∧
      (∀ y : ℝ, -deriv (nOfPhi alpha) y ≤ C_neg * Real.exp (y / alpha)) ∧
      (∀ y : ℝ, 0 ≤ y → -deriv (nOfPhi alpha) y ≤ C_pos * Real.exp (-y)) := by
  have hy₀ : inPhiDomain alpha 0 := Or.inl ⟨ha0, ha1⟩
  obtain ⟨C_pos, hCp_pos, hCp_bd⟩ := norm_iteratedDeriv_nOfPhi_le hy₀ 1
  let C_neg : ℝ := max 2 (1 / alpha)
  have hCn_pos : 0 < C_neg := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  refine ⟨C_neg, C_pos, hCn_pos, hCp_pos, fun y ↦ ?_, fun y hy ↦ ?_⟩
  · have hy_dom : inPhiDomain alpha y := Or.inl ⟨ha0, ha1⟩
    let u : ℝ := nOfPhi alpha y
    have hu_pos : 0 < u := nOfPhi_pos hy_dom
    have hu_lt : u < 1 := nOfPhi_lt_one ha0.ne' hy_dom
    have hden_pos : 0 < 1 + (2 * alpha - 1) * u := nOfPhi_pole_pos ha0.ne' hy_dom
    have hd : -deriv (nOfPhi alpha) y = u * (1 + u) * (1 - u) / (1 + (2 * alpha - 1) * u) := by
      rw [(hasDerivAt_nOfPhi hy_dom).deriv, nDerivRhs_def,
        ite_eq_right_iff.mpr fun h ↦ (ha0.ne' h).elim]
      dsimp [u]; ring
    have hfrac : u * (1 + u) / (1 + (2 * alpha - 1) * u) ≤ C_neg := by
      rw [div_le_iff₀ hden_pos]
      rcases le_or_gt (1 / 2 : ℝ) alpha with ha12 | ha12
      · have h1 : 1 ≤ 1 + (2 * alpha - 1) * u := by nlinarith
        calc u * (1 + u) ≤ 2 * 1 := by nlinarith
          _ ≤ 2 * (1 + (2 * alpha - 1) * u) := by linarith
          _ ≤ C_neg * (1 + (2 * alpha - 1) * u) :=
              mul_le_mul_of_nonneg_right (le_max_left _ _) hden_pos.le
      · have h2au : 2 * alpha * u ≤ 1 + (2 * alpha - 1) * u := by nlinarith
        calc u * (1 + u) ≤ 2 * u := by nlinarith
          _ = (1 / alpha) * (2 * alpha * u) := by field_simp [ha0.ne']
          _ ≤ (1 / alpha) * (1 + (2 * alpha - 1) * u) :=
              mul_le_mul_of_nonneg_left h2au (by positivity)
          _ ≤ C_neg * (1 + (2 * alpha - 1) * u) :=
              mul_le_mul_of_nonneg_right (le_max_right _ _) hden_pos.le
    rw [hd, mul_div_right_comm]
    exact (mul_le_mul_of_nonneg_right hfrac (by linarith : 0 ≤ 1 - u)).trans
      (mul_le_mul_of_nonneg_left (one_sub_nOfPhi_le_exp ha0 ha1) hCn_pos.le)
  · have h := hCp_bd y hy
    rw [iteratedDeriv_one, Real.norm_eq_abs] at h
    exact (neg_le_abs _).trans h

private theorem continuous_negDeriv_nOfPhi {alpha : ℝ} (ha0 : 0 < alpha) (ha1 : alpha ≤ 1) :
    Continuous (fun y : ℝ ↦ -deriv (nOfPhi alpha) y) := by
  refine continuous_iff_continuousAt.mpr fun y ↦ ?_
  simpa [iteratedDeriv_one] using
    (contDiffOn_iteratedDeriv_nOfPhi alpha 1).continuousOn.neg.continuousAt
      ((isOpen_inPhiDomain alpha).mem_nhds (Or.inl ⟨ha0, ha1⟩ : inPhiDomain alpha y))

private theorem integrable_rpow_mul_negDeriv_nOfPhi {alpha q : ℝ} (ha0 : 0 < alpha)
    (ha1 : alpha ≤ 1) (hq : 0 ≤ q) :
    Integrable (fun x : ℝ ↦ |x| ^ q * (-deriv (nOfPhi alpha) x)) := by
  obtain ⟨C_neg, C_pos, hCn_pos, hCp_pos, hbd_neg, hbd_pos⟩ := negDeriv_nOfPhi_exp_bounds ha0 ha1
  have hmeas : AEStronglyMeasurable (fun x : ℝ ↦ |x| ^ q * (-deriv (nOfPhi alpha) x)) volume :=
    ((continuous_abs.rpow_const fun _ ↦ Or.inr hq).mul
      (continuous_negDeriv_nOfPhi ha0 ha1)).aestronglyMeasurable
  have hi_pos : IntegrableOn (fun x : ℝ ↦ |x| ^ q * (-deriv (nOfPhi alpha) x)) (Ioi 0) := by
    refine ((TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi (by linarith : 0 < q + 1)
      zero_lt_one).const_mul C_pos).mono' hmeas.restrict
      (ae_restrict_of_forall_mem measurableSet_Ioi fun x hx ↦ ?_)
    have hx_pos : 0 < x := mem_Ioi.mp hx
    have hw_pos : 0 < -deriv (nOfPhi alpha) x := negDeriv_nOfPhi_pos (Or.inl ⟨ha0, ha1⟩)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.rpow_nonneg (abs_nonneg x) q) hw_pos.le),
      abs_of_pos hx_pos]
    exact (mul_le_mul_of_nonneg_left (hbd_pos x hx_pos.le) (Real.rpow_nonneg hx_pos.le q)).trans_eq
      (by rw [add_sub_cancel_right, one_mul]; ring)
  have hi_neg : IntegrableOn (fun x : ℝ ↦ |x| ^ q * (-deriv (nOfPhi alpha) x)) (Iic 0) := by
    have hi_ioi : IntegrableOn (fun t : ℝ ↦ |-t| ^ q * (-deriv (nOfPhi alpha) (-t))) (Ioi 0) := by
      refine ((TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi (by linarith : 0 < q + 1)
        (div_pos zero_lt_one ha0)).const_mul C_neg).mono'
        (((continuous_abs.comp continuous_neg).rpow_const fun _ ↦ Or.inr hq).mul
          ((continuous_negDeriv_nOfPhi ha0 ha1).comp continuous_neg)).aestronglyMeasurable.restrict
        (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦ ?_)
      have ht_pos : 0 < t := mem_Ioi.mp ht
      have hw_pos : 0 < -deriv (nOfPhi alpha) (-t) := negDeriv_nOfPhi_pos (Or.inl ⟨ha0, ha1⟩)
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.rpow_nonneg (abs_nonneg _) q)
        hw_pos.le), abs_neg, abs_of_pos ht_pos]
      exact (mul_le_mul_of_nonneg_left (hbd_neg (-t)) (Real.rpow_nonneg ht_pos.le q)).trans_eq
        (by rw [add_sub_cancel_right, neg_div, div_mul_eq_mul_div, one_mul]; ring)
    have hi_iio : IntegrableOn (fun x : ℝ ↦ |x| ^ q * (-deriv (nOfPhi alpha) x)) (Iio 0) := by
      rw [← (Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
        (Homeomorph.neg ℝ).measurableEmbedding]
      simpa [Function.comp_def, show (Neg.neg ⁻¹' Iio (0 : ℝ)) = Ioi 0 by ext t; simp] using hi_ioi
    rw [show Iic (0 : ℝ) = Iio 0 ∪ {0} by ext x; simp [le_iff_lt_or_eq]]
    exact hi_iio.union (integrableOn_singleton (hx := by simp))
  rw [← integrableOn_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ))]
  exact hi_neg.union hi_pos

private theorem integrable_pow_mul_negDeriv_nOfPhi {alpha : ℝ} (ha0 : 0 < alpha) (ha1 : alpha ≤ 1)
    (k : ℕ) : Integrable (fun x : ℝ ↦ x ^ k * (-deriv (nOfPhi alpha) x)) := by
  refine (integrable_rpow_mul_negDeriv_nOfPhi ha0 ha1 (Nat.cast_nonneg k)).mono'
    (((continuous_pow k).mul (continuous_negDeriv_nOfPhi ha0 ha1)).aestronglyMeasurable)
    (Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_pow, Real.rpow_natCast,
    abs_of_pos (negDeriv_nOfPhi_pos (Or.inl ⟨ha0, ha1⟩))]

/-- The $k$-th moment $\int_{-\infty}^\infty x^k (-n'(\alpha, x))\,dx$ of the statistical
distribution derivative for $0 < \alpha \le 1$. -/
@[expose] noncomputable def alphaNegDerivMoment (alpha : ℝ) (k : ℕ) : ℝ :=
  ∫ x : ℝ, x ^ k * (-deriv (nOfPhi alpha) x)

theorem alphaNegDerivMoment_def (alpha : ℝ) (k : ℕ) :
    alphaNegDerivMoment alpha k = ∫ x : ℝ, x ^ k * (-deriv (nOfPhi alpha) x) := rfl

/-- The variance $\sigma_\alpha^2 = m_2(\alpha) - m_1(\alpha)^2$ of the probability density
$-n'(\alpha, \cdot)$ for $0 < \alpha \le 1$. -/
@[expose] noncomputable def alphaNegDerivVariance (alpha : ℝ) : ℝ :=
  alphaNegDerivMoment alpha 2 - (alphaNegDerivMoment alpha 1) ^ 2

theorem alphaNegDerivVariance_def (alpha : ℝ) :
    alphaNegDerivVariance alpha =
      alphaNegDerivMoment alpha 2 - (alphaNegDerivMoment alpha 1) ^ 2 := rfl

/-- The zeroth moment $\int_{-\infty}^\infty (-n'(\alpha, x))\,dx$ equals $1$ for all
$0 < \alpha \le 1$. -/
theorem alphaNegDerivMoment_zero_eq_one {alpha : ℝ} (ha0 : 0 < alpha) (ha1 : alpha ≤ 1) :
    alphaNegDerivMoment alpha 0 = 1 := by
  rw [alphaNegDerivMoment_def]
  simp only [pow_zero, one_mul]
  have hi : Integrable (fun x : ℝ ↦ -deriv (nOfPhi alpha) x) := by
    simpa using integrable_pow_mul_negDeriv_nOfPhi ha0 ha1 0
  have ht_int := intervalIntegral_tendsto_integral hi tendsto_neg_atTop_atBot tendsto_id
  have heq : ∀ R : ℝ, ∫ x in (-R)..R, -deriv (nOfPhi alpha) x =
      nOfPhi alpha (-R) - nOfPhi alpha R := fun R ↦ by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := -nOfPhi alpha)
      (f' := fun x ↦ -deriv (nOfPhi alpha) x) (a := -R) (b := R)
      (fun x _ ↦ by
        have hd := (hasDerivAt_nOfPhi (Or.inl ⟨ha0, ha1⟩ : inPhiDomain alpha x)).neg
        simpa only [← (hasDerivAt_nOfPhi (Or.inl ⟨ha0, ha1⟩)).deriv] using hd)
      hi.intervalIntegrable
    rw [hftc]; dsimp; ring
  have ht_int' : Tendsto (fun R : ℝ ↦ nOfPhi alpha (-R) - nOfPhi alpha R) atTop
      (𝓝 (∫ x : ℝ, -deriv (nOfPhi alpha) x)) :=
    ht_int.congr fun R ↦ heq R
  have ht_neg : Tendsto (fun R : ℝ ↦ nOfPhi alpha (-R)) atTop (𝓝 1) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun R ↦ norm_nonneg _) (fun R ↦ ?_)
      (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.atBot_div_const ha0))
    have hlt : nOfPhi alpha (-R) < 1 := nOfPhi_lt_one ha0.ne' (Or.inl ⟨ha0, ha1⟩)
    rw [Real.norm_eq_abs, abs_of_neg (by linarith), neg_sub]
    exact one_sub_nOfPhi_le_exp ha0 ha1
  have ht_pos : Tendsto (fun R : ℝ ↦ nOfPhi alpha R) atTop (𝓝 0) := by
    obtain ⟨C, _, hC_bd⟩ := nOfPhi_le_exp_neg (Or.inl ⟨ha0, ha1⟩ : inPhiDomain alpha 0)
    refine squeeze_zero' (Eventually.of_forall fun R ↦ (nOfPhi_pos (Or.inl ⟨ha0, ha1⟩)).le)
      (eventually_ge_atTop (0 : ℝ) |>.mono fun R hR ↦ hC_bd R hR)
      (by simpa using (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).const_mul C)
  exact tendsto_nhds_unique ht_int' (by simpa using ht_neg.sub ht_pos)

/-- The variance $\sigma_\alpha^2$ of $-n'(\alpha, \cdot)$ is strictly positive for all
$0 < \alpha \le 1$. -/
theorem alphaNegDerivVariance_pos {alpha : ℝ} (ha0 : 0 < alpha) (ha1 : alpha ≤ 1) :
    0 < alphaNegDerivVariance alpha := by
  let m₁ : ℝ := alphaNegDerivMoment alpha 1
  have h0 : Integrable (fun x : ℝ ↦ -deriv (nOfPhi alpha) x) := by
    simpa using integrable_pow_mul_negDeriv_nOfPhi ha0 ha1 0
  have h1 : Integrable (fun x : ℝ ↦ x * (-deriv (nOfPhi alpha) x)) := by
    simpa using integrable_pow_mul_negDeriv_nOfPhi ha0 ha1 1
  have h2 : Integrable (fun x : ℝ ↦ x ^ 2 * (-deriv (nOfPhi alpha) x)) :=
    integrable_pow_mul_negDeriv_nOfPhi ha0 ha1 2
  have heq : (fun x : ℝ ↦ (x - m₁) ^ 2 * (-deriv (nOfPhi alpha) x)) =
      fun x : ℝ ↦ x ^ 2 * (-deriv (nOfPhi alpha) x) +
        ((-2 * m₁) * (x * (-deriv (nOfPhi alpha) x)) + m₁ ^ 2 * (-deriv (nOfPhi alpha) x)) := by
    ext x; ring
  have hsq : Integrable (fun x : ℝ ↦ (x - m₁) ^ 2 * (-deriv (nOfPhi alpha) x)) := by
    rw [heq]; exact h2.add ((h1.const_mul _).add (h0.const_mul _))
  have hval : ∫ x : ℝ, (x - m₁) ^ 2 * (-deriv (nOfPhi alpha) x) = alphaNegDerivVariance alpha := by
    have hadd1 := integral_add h2 ((h1.const_mul (-2 * m₁)).add (h0.const_mul (m₁ ^ 2)))
    have hadd2 := integral_add (h1.const_mul (-2 * m₁)) (h0.const_mul (m₁ ^ 2))
    simp only [Pi.add_apply] at hadd1 hadd2
    rw [heq, hadd1, hadd2, integral_const_mul, integral_const_mul,
      alphaNegDerivVariance_def, alphaNegDerivMoment_def, alphaNegDerivMoment_def,
      show ∫ x : ℝ, (-deriv (nOfPhi alpha) x) = alphaNegDerivMoment alpha 0 by
        rw [alphaNegDerivMoment_def]; simp, alphaNegDerivMoment_zero_eq_one ha0 ha1]
    simp only [pow_one]
    dsimp [m₁]; rw [alphaNegDerivMoment_def]; simp only [pow_one]; ring
  rw [← hval]
  have hpos_int : 0 < ∫ x in (m₁ + 1)..(m₁ + 2), (x - m₁) ^ 2 * (-deriv (nOfPhi alpha) x) :=
    intervalIntegral.integral_pos (by linarith)
      (((continuous_id.sub continuous_const).pow 2).mul
        (continuous_negDeriv_nOfPhi ha0 ha1)).continuousOn
      (fun x _ ↦ mul_nonneg (sq_nonneg _) (negDeriv_nOfPhi_pos (Or.inl ⟨ha0, ha1⟩)).le)
      ⟨m₁ + 3 / 2, ⟨by linarith, by linarith⟩,
        mul_pos (by norm_num) (negDeriv_nOfPhi_pos (Or.inl ⟨ha0, ha1⟩))⟩
  rw [intervalIntegral.integral_of_le (by linarith)] at hpos_int
  exact hpos_int.trans_le (setIntegral_le_integral hsq
    (Eventually.of_forall fun x ↦ mul_nonneg (sq_nonneg _)
      (negDeriv_nOfPhi_pos (Or.inl ⟨ha0, ha1⟩)).le))

private theorem secondDeriv_nOfPhi_exp_bound {alpha : ℝ} (ha0 : 0 < alpha) (ha1 : alpha ≤ 1) :
    ∃ C2 > 0, ∀ y : ℝ, |iteratedDeriv 2 (nOfPhi alpha) y| ≤ C2 * Real.exp (y / alpha) := by
  obtain ⟨C_neg, _, hCn_pos, _, hbd_neg, _⟩ := negDeriv_nOfPhi_exp_bounds ha0 ha1
  let m : ℝ := min 1 (2 * alpha)
  have hm_pos : 0 < m := lt_min zero_lt_one (by linarith)
  let C_rat : ℝ := 6 / m ^ 2
  have hCrat_pos : 0 < C_rat := div_pos (by norm_num) (sq_pos_of_pos hm_pos)
  refine ⟨C_rat * C_neg, mul_pos hCrat_pos hCn_pos, fun y ↦ ?_⟩
  have hy_dom : inPhiDomain alpha y := Or.inl ⟨ha0, ha1⟩
  let u : ℝ := nOfPhi alpha y
  have hu_pos : 0 < u := nOfPhi_pos hy_dom
  have hu_lt : u < 1 := nOfPhi_lt_one ha0.ne' hy_dom
  have hm_le : m ≤ 1 + (2 * alpha - 1) * u := by
    rcases le_or_gt (1 / 2 : ℝ) alpha with ha12 | ha12
    · exact (min_le_left _ _).trans (by nlinarith)
    · exact (min_le_right _ _).trans (by nlinarith)
  have hden_pos : 0 < 1 + (2 * alpha - 1) * u := lt_of_lt_of_le hm_pos hm_le
  have hderiv_eq : deriv (nOfPhi alpha) = fun t : ℝ ↦ nDerivRhs alpha (nOfPhi alpha t) :=
    funext fun t ↦ (hasDerivAt_nOfPhi (Or.inl ⟨ha0, ha1⟩ : inPhiDomain alpha t)).deriv
  have hd_rhs : HasDerivAt (nDerivRhs alpha)
      ((-1 + 3 * u ^ 2 + 2 * (2 * alpha - 1) * u ^ 3) / (1 + (2 * alpha - 1) * u) ^ 2) u := by
    have hfun : nDerivRhs alpha =
        fun t : ℝ ↦ -t * (1 - t ^ 2) / (1 + (2 * alpha - 1) * t) := by
      ext t; rw [nDerivRhs_def, ite_eq_right_iff.mpr fun h ↦ (ha0.ne' h).elim]
    rw [hfun]
    have hd1 : HasDerivAt (fun t : ℝ ↦ -t * (1 - t ^ 2)) (-1 + 3 * u ^ 2) u := by
      have hsub : HasDerivAt (fun t : ℝ ↦ 1 - t ^ 2) (-2 * u) u :=
        (((hasDerivAt_id u).pow 2).const_sub 1).congr_deriv (by dsimp; ring)
      refine (((hasDerivAt_id u).neg).mul hsub).congr_deriv ?_; dsimp; ring
    have hd2 : HasDerivAt (fun t : ℝ ↦ 1 + (2 * alpha - 1) * t) (2 * alpha - 1) u :=
      (((hasDerivAt_id u).const_mul (2 * alpha - 1)).const_add 1).congr_deriv (by ring)
    refine (hd1.div hd2 hden_pos.ne').congr_deriv ?_
    field_simp [hden_pos.ne']; ring
  have hcomp := hd_rhs.comp y (hasDerivAt_nOfPhi hy_dom)
  have h2 : iteratedDeriv 2 (nOfPhi alpha) y =
      -((-1 + 3 * u ^ 2 + 2 * (2 * alpha - 1) * u ^ 3) / (1 + (2 * alpha - 1) * u) ^ 2) *
        (-deriv (nOfPhi alpha) y) := by
    conv_lhs => rw [iteratedDeriv_succ, iteratedDeriv_one, hderiv_eq]
    change deriv (nDerivRhs alpha ∘ nOfPhi alpha) y = _
    rw [hcomp.deriv, (hasDerivAt_nOfPhi hy_dom).deriv]
    ring
  have hnum_bd : |-1 + 3 * u ^ 2 + 2 * (2 * alpha - 1) * u ^ 3| ≤ 6 := by
    have hu2 : u ^ 2 ≤ 1 := by nlinarith
    have hu3 : 0 ≤ u ^ 3 ∧ u ^ 3 ≤ 1 := ⟨pow_nonneg hu_pos.le 3, by nlinarith⟩
    have h2au3 : |2 * (2 * alpha - 1) * u ^ 3| ≤ 2 := by
      have h2a : |2 * alpha - 1| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_nonneg hu3.1]
      nlinarith
    calc |-1 + 3 * u ^ 2 + 2 * (2 * alpha - 1) * u ^ 3|
        ≤ |-1 + 3 * u ^ 2| + |2 * (2 * alpha - 1) * u ^ 3| := abs_add_le _ _
      _ ≤ (|-1| + |3 * u ^ 2|) + 2 := add_le_add (abs_add_le _ _) h2au3
      _ = 1 + 3 * u ^ 2 + 2 := by
          rw [abs_neg, abs_one, abs_of_nonneg (by positivity)]
      _ ≤ 6 := by linarith
  have hden_sq : m ^ 2 ≤ (1 + (2 * alpha - 1) * u) ^ 2 := by
    nlinarith [hm_pos.le, hm_le]
  have hrat_bd :
      |(-1 + 3 * u ^ 2 + 2 * (2 * alpha - 1) * u ^ 3) / (1 + (2 * alpha - 1) * u) ^ 2| ≤
        C_rat := by
    rw [abs_div, abs_of_pos (sq_pos_of_pos hden_pos)]
    exact (div_le_div_of_nonneg_right hnum_bd (sq_nonneg _)).trans
      (div_le_div_of_nonneg_left (by norm_num) (sq_pos_of_pos hm_pos) hden_sq)
  have hw_pos : 0 < -deriv (nOfPhi alpha) y := negDeriv_nOfPhi_pos hy_dom
  rw [h2, abs_mul, abs_neg, abs_of_pos hw_pos]
  calc |(-1 + 3 * u ^ 2 + 2 * (2 * alpha - 1) * u ^ 3) / (1 + (2 * alpha - 1) * u) ^ 2| *
        (-deriv (nOfPhi alpha) y)
      ≤ C_rat * (C_neg * Real.exp (y / alpha)) :=
        mul_le_mul hrat_bd (hbd_neg y) hw_pos.le hCrat_pos.le
    _ = C_rat * C_neg * Real.exp (y / alpha) := by ring

private noncomputable def tailScaledMoment (alpha s : ℝ) (k : ℕ) (L : ℝ) : ℝ :=
  ∫ x in Ioi (-L / 2), (-deriv (nOfPhi alpha) x) * (1 + x / L) ^ (s - 2) * x ^ k

private theorem one_add_div_rpow_le {s x L : ℝ} (hL : 1 ≤ L) (hx : -L / 2 < x) :
    (1 + x / L) ^ (s - 2) ≤ max 1 ((1 / 2 : ℝ) ^ (s - 2)) + 2 ^ |s - 2| * (1 + |x| ^ |s - 2|) := by
  have h12 : (1 / 2 : ℝ) < 1 + x / L := by
    have : -(1 / 2 : ℝ) < x / L := by rw [lt_div_iff₀ (by linarith)]; linarith
    linarith
  have hpos : 0 < 1 + x / L := by linarith
  rcases le_or_gt x 0 with hx0 | hx0
  · have hle1 : 1 + x / L ≤ 1 := by
      have : x / L ≤ 0 := div_nonpos_of_nonpos_of_nonneg hx0 (by linarith)
      linarith
    have hr : (1 + x / L) ^ (s - 2) ≤ max 1 ((1 / 2 : ℝ) ^ (s - 2)) := by
      rcases le_or_gt 0 (s - 2) with hs2 | hs2
      · exact (Real.rpow_le_one hpos.le hle1 hs2).trans (le_max_left _ _)
      · exact (Real.rpow_le_rpow_of_nonpos (by norm_num) h12.le hs2.le).trans (le_max_right _ _)
    have hnn : 0 ≤ 2 ^ |s - 2| * (1 + |x| ^ |s - 2|) := by positivity
    linarith
  · have hge1 : 1 ≤ 1 + x / L := by linarith [div_nonneg hx0.le (by linarith : 0 ≤ L)]
    have hle_x : 1 + x / L ≤ 1 + |x| := by
      rw [abs_of_pos hx0]; linarith [div_le_self hx0.le hL]
    have hr : (1 + x / L) ^ (s - 2) ≤ max 1 ((1 + |x|) ^ |s - 2|) := by
      rcases le_or_gt 0 (s - 2) with hs2 | hs2
      · rw [abs_of_nonneg hs2]
        exact (Real.rpow_le_rpow hpos.le hle_x hs2).trans (le_max_right _ _)
      · exact (Real.rpow_le_one_of_one_le_of_nonpos hge1 hs2.le).trans (le_max_left _ _)
    have hmax_p : (max (1 : ℝ) |x|) ^ |s - 2| ≤ 1 + |x| ^ |s - 2| := by
      rcases le_total 1 |x| with h | h
      · rw [max_eq_right h]; linarith
      · rw [max_eq_left h, Real.one_rpow]; linarith [Real.rpow_nonneg (abs_nonneg x) |s - 2|]
    have hadd_p : (1 + |x|) ^ |s - 2| ≤ 2 ^ |s - 2| * (1 + |x| ^ |s - 2|) := by
      have hmax : 1 + |x| ≤ 2 * max 1 |x| := by
        linarith [le_max_left (1 : ℝ) |x|, le_max_right (1 : ℝ) |x|]
      calc (1 + |x|) ^ |s - 2| ≤ (2 * max 1 |x|) ^ |s - 2| :=
            Real.rpow_le_rpow (by positivity) hmax (abs_nonneg _)
        _ = 2 ^ |s - 2| * (max 1 |x|) ^ |s - 2| := Real.mul_rpow (by norm_num) (by positivity)
        _ ≤ 2 ^ |s - 2| * (1 + |x| ^ |s - 2|) := mul_le_mul_of_nonneg_left hmax_p (by positivity)
    have h1 : (1 : ℝ) ≤ 2 ^ |s - 2| * (1 + |x| ^ |s - 2|) := by
      have h21 : (1 : ℝ) ≤ 2 ^ |s - 2| := Real.one_le_rpow (by norm_num) (abs_nonneg _)
      have h31 : (1 : ℝ) ≤ 1 + |x| ^ |s - 2| := by
        linarith [Real.rpow_nonneg (abs_nonneg x) |s - 2|]
      nlinarith
    have hnn : 0 ≤ max (1 : ℝ) ((1 / 2 : ℝ) ^ (s - 2)) := by positivity
    linarith [hr.trans (max_le h1 hadd_p)]

private noncomputable def tailMomentBound (alpha s : ℝ) (k : ℕ) (x : ℝ) : ℝ :=
  (max 1 ((1 / 2 : ℝ) ^ (s - 2)) + 2 ^ |s - 2|) *
    (|x| ^ (k : ℝ) * (-deriv (nOfPhi alpha) x)) +
    2 ^ |s - 2| * (|x| ^ ((k : ℝ) + |s - 2|) * (-deriv (nOfPhi alpha) x))

private theorem tailMomentBound_nonneg {alpha : ℝ} (ha0 : 0 < alpha) (ha1 : alpha ≤ 1)
    (s : ℝ) (k : ℕ) (x : ℝ) : 0 ≤ tailMomentBound alpha s k x := by
  have hw_pos : 0 < -deriv (nOfPhi alpha) x := negDeriv_nOfPhi_pos (Or.inl ⟨ha0, ha1⟩)
  dsimp [tailMomentBound]
  positivity

private theorem integrable_tailMomentBound {alpha : ℝ} (ha0 : 0 < alpha) (ha1 : alpha ≤ 1)
    (s : ℝ) (k : ℕ) : Integrable (tailMomentBound alpha s k) :=
  ((integrable_rpow_mul_negDeriv_nOfPhi ha0 ha1 (Nat.cast_nonneg k)).const_mul _).add
    ((integrable_rpow_mul_negDeriv_nOfPhi ha0 ha1
      (by positivity : 0 ≤ (k : ℝ) + |s - 2|)).const_mul _)

private theorem norm_tailIntegrand_le_tailMomentBound {alpha s L x : ℝ} (ha0 : 0 < alpha)
    (ha1 : alpha ≤ 1) (k : ℕ) (hL : 1 ≤ L) (hx : -L / 2 < x) :
    ‖(-deriv (nOfPhi alpha) x) * (1 + x / L) ^ (s - 2) * x ^ k‖ ≤
      tailMomentBound alpha s k x := by
  let w : ℝ := -deriv (nOfPhi alpha) x
  have hw_pos : 0 < w := negDeriv_nOfPhi_pos (Or.inl ⟨ha0, ha1⟩)
  have h12 : 0 < 1 + x / L := by
    have : -(1 / 2 : ℝ) < x / L := by rw [lt_div_iff₀ (by linarith)]; linarith
    linarith
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos hw_pos,
    abs_of_nonneg (Real.rpow_nonneg h12.le _), abs_pow, ← Real.rpow_natCast |x| k]
  have hr := one_add_div_rpow_le (s := s) hL hx
  have hrpow_add : |x| ^ |s - 2| * |x| ^ (k : ℝ) = |x| ^ ((k : ℝ) + |s - 2|) := by
    rcases eq_or_lt_of_le (abs_nonneg x) with hx0 | hx0
    · rw [← hx0]; rcases eq_or_lt_of_le (Nat.cast_nonneg (α := ℝ) k) with hk0 | hk0
      · by_cases hs2 : |s - 2| = 0 <;> simp [← hk0, hs2]
      · simp [Real.zero_rpow hk0.ne',
          Real.zero_rpow (by linarith [abs_nonneg (s - 2)] : (k : ℝ) + |s - 2| ≠ 0)]
    · rw [add_comm, Real.rpow_add hx0]
  calc w * (1 + x / L) ^ (s - 2) * |x| ^ (k : ℝ)
        ≤ w * (max 1 ((1 / 2 : ℝ) ^ (s - 2)) + 2 ^ |s - 2| * (1 + |x| ^ |s - 2|)) *
            |x| ^ (k : ℝ) := by gcongr
    _ = (max 1 ((1 / 2 : ℝ) ^ (s - 2)) + 2 ^ |s - 2|) * (|x| ^ (k : ℝ) * w) +
          2 ^ |s - 2| * ((|x| ^ |s - 2| * |x| ^ (k : ℝ)) * w) := by ring
    _ = tailMomentBound alpha s k x := by dsimp [tailMomentBound, w]; rw [hrpow_add]

private theorem integrableOn_tailScaledMoment {alpha s L : ℝ} (ha0 : 0 < alpha) (ha1 : alpha ≤ 1)
    (k : ℕ) (hL : 1 ≤ L) :
    IntegrableOn (fun x : ℝ ↦ (-deriv (nOfPhi alpha) x) * (1 + x / L) ^ (s - 2) * x ^ k)
      (Ioi (-L / 2)) := by
  have hcont : ContinuousOn
      (fun x : ℝ ↦ (-deriv (nOfPhi alpha) x) * (1 + x / L) ^ (s - 2) * x ^ k)
      (Ioi (-L / 2)) := by
    refine ((continuous_negDeriv_nOfPhi ha0 ha1).continuousOn.mul ?_).mul
      (continuous_pow k).continuousOn
    refine ContinuousOn.rpow_const
      (continuous_const.add (continuous_id.div_const L)).continuousOn fun x hx ↦ Or.inl ?_
    have : -(1 / 2 : ℝ) < x / L := by rw [lt_div_iff₀ (by linarith)]; linarith [mem_Ioi.mp hx]
    linarith
  exact (integrable_tailMomentBound ha0 ha1 s k).integrableOn.mono'
    (hcont.aestronglyMeasurable measurableSet_Ioi)
    (ae_restrict_of_forall_mem measurableSet_Ioi fun x hx ↦
      norm_tailIntegrand_le_tailMomentBound ha0 ha1 k hL (mem_Ioi.mp hx))

private theorem tendsto_tailScaledMoment {alpha : ℝ} (s : ℝ) (ha0 : 0 < alpha) (ha1 : alpha ≤ 1)
    (k : ℕ) :
    Tendsto (tailScaledMoment alpha s k) atTop (𝓝 (alphaNegDerivMoment alpha k)) := by
  let w : ℝ → ℝ := fun x ↦ -deriv (nOfPhi alpha) x
  let f : ℝ → ℝ → ℝ := fun L x ↦ w x * (1 + x / L) ^ (s - 2) * x ^ k
  rw [show tailScaledMoment alpha s k =
      fun L : ℝ ↦ ∫ x : ℝ, (Ioi (-L / 2)).indicator (f L) x by
    ext L; rw [tailScaledMoment, integral_indicator measurableSet_Ioi], alphaNegDerivMoment_def]
  refine tendsto_integral_filter_of_dominated_convergence (tailMomentBound alpha s k) ?_ ?_
    (integrable_tailMomentBound ha0 ha1 s k) ?_
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with L hL
    exact ((integrable_indicator_iff measurableSet_Ioi).mpr
      (integrableOn_tailScaledMoment ha0 ha1 k hL)).1
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with L hL
    refine Eventually.of_forall fun x ↦ ?_
    by_cases hx : x ∈ Ioi (-L / 2)
    · rw [indicator_of_mem hx]
      exact norm_tailIntegrand_le_tailMomentBound ha0 ha1 k hL (mem_Ioi.mp hx)
    · rw [indicator_of_notMem hx, norm_zero]
      exact tailMomentBound_nonneg ha0 ha1 s k x
  · refine Eventually.of_forall fun x ↦ ?_
    have h1_arg : Tendsto (fun L : ℝ ↦ 1 + x / L) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
        ((tendsto_const_nhds (x := x)).div_atTop tendsto_id)
    have h1_lim : Tendsto (fun L : ℝ ↦ (1 + x / L) ^ (s - 2)) atTop (𝓝 1) := by
      simpa using h1_arg.rpow_const (Or.inl one_ne_zero)
    have hev_mem : ∀ᶠ L in atTop, x ∈ Ioi (-L / 2) :=
      eventually_ge_atTop (-2 * x + 1) |>.mono fun L hL ↦ by rw [mem_Ioi]; linarith
    have h_f_lim : Tendsto (fun L : ℝ ↦ f L x) atTop (𝓝 (x ^ k * w x)) := by
      simpa [f, mul_comm, mul_assoc] using
        ((tendsto_const_nhds (x := w x)).mul h1_lim).mul (tendsto_const_nhds (x := x ^ k))
    exact h_f_lim.congr' (hev_mem.mono fun L hL ↦ (indicator_of_mem hL _).symm)

private theorem integrableOn_rpow_Ioc_zero_half {p L : ℝ} (hp : -1 < p) (hL : 0 < L) :
    IntegrableOn (fun E : ℝ ↦ E ^ p) (Ioc 0 (L / 2)) ∧
      ∫ E in Ioc (0 : ℝ) (L / 2), E ^ p = (L / 2) ^ (p + 1) / (p + 1) := by
  have hi : IntervalIntegrable (fun E : ℝ ↦ E ^ p) volume 0 (L / 2) :=
    intervalIntegral.intervalIntegrable_rpow' hp
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)] at hi
  refine ⟨hi, ?_⟩
  rw [← intervalIntegral.integral_of_le (by linarith), integral_rpow (Or.inl hp),
    Real.zero_rpow (by linarith), sub_zero]

private theorem tendsto_rpow_mul_Ioc_zero_half_of_exp_bound {g : ℝ → ℝ} {alpha p m C : ℝ}
    (ha0 : 0 < alpha) (hC : 0 < C) (hp : -1 < p)
    (hbd : ∀ y : ℝ, |g y| ≤ C * Real.exp (y / alpha))
    (hint : ∀ {L : ℝ}, 0 < L → IntegrableOn (fun E : ℝ ↦ g (E - L) * E ^ p) (Ioc 0 (L / 2))) :
    Tendsto (fun L : ℝ ↦ L ^ m * ∫ E in Ioc (0 : ℝ) (L / 2), g (E - L) * E ^ p) atTop (𝓝 0) := by
  let K : ℝ := C / ((p + 1) * 2 ^ (p + 1))
  have hK : 0 < K := div_pos hC (mul_pos (by linarith) (Real.rpow_pos_of_pos (by norm_num) _))
  have hnorm_bd : ∀ᶠ L in atTop,
      ‖L ^ m * ∫ E in Ioc (0 : ℝ) (L / 2), g (E - L) * E ^ p‖ ≤
        K * (L ^ (m + p + 1) * Real.exp (-(1 / (2 * alpha)) * L)) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
    obtain ⟨hi_pow, hval_pow⟩ := integrableOn_rpow_Ioc_zero_half hp hL
    have hi_g : IntegrableOn (fun E : ℝ ↦ g (E - L) * E ^ p) (Ioc 0 (L / 2)) := hint hL
    have hpt : ∀ E ∈ Ioc (0 : ℝ) (L / 2),
        ‖g (E - L) * E ^ p‖ ≤ (C * Real.exp (-(1 / (2 * alpha)) * L)) * E ^ p := by
      intro E hE
      have hE_pos : 0 < E := (mem_Ioc.mp hE).1
      have hE_le : E ≤ L / 2 := (mem_Ioc.mp hE).2
      have hexp : Real.exp ((E - L) / alpha) ≤ Real.exp (-(1 / (2 * alpha)) * L) :=
        Real.exp_le_exp.mpr (by
          rw [show -(1 / (2 * alpha)) * L = (-L / 2) / alpha by ring]
          exact div_le_div_of_nonneg_right (by linarith) ha0.le)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg hE_pos.le p)]
      exact mul_le_mul_of_nonneg_right
        ((hbd (E - L)).trans (mul_le_mul_of_nonneg_left hexp hC.le))
        (Real.rpow_nonneg hE_pos.le p)
    have hmono := (norm_integral_le_integral_norm _).trans
      (integral_mono_ae hi_g.norm (hi_pow.const_mul _)
        (ae_restrict_of_forall_mem measurableSet_Ioc hpt))
    rw [integral_const_mul, hval_pow] at hmono
    have hpow_m : L ^ m * L ^ (p + 1) = L ^ (m + p + 1) := by
      rw [← Real.rpow_add hL, add_assoc]
    have hK_eq :
        L ^ m * (C * Real.exp (-(1 / (2 * alpha)) * L) * ((L / 2) ^ (p + 1) / (p + 1))) =
          K * (L ^ (m + p + 1) * Real.exp (-(1 / (2 * alpha)) * L)) := by
      dsimp [K]
      rw [Real.div_rpow hL.le (by norm_num : (0 : ℝ) ≤ 2), ← hpow_m]
      have hp1_ne : p + 1 ≠ 0 := by linarith
      have h2_ne : (2 : ℝ) ^ (p + 1) ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) _).ne'
      field_simp [hp1_ne, h2_ne]
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hL m)]
    exact (mul_le_mul_of_nonneg_left hmono (Real.rpow_pos_of_pos hL m).le).trans_eq hK_eq
  exact squeeze_zero_norm' hnorm_bd
    (by simpa [mul_zero] using (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero
      (m + p + 1) (1 / (2 * alpha)) (by positivity)).const_mul K)

private noncomputable def negDerivLeftRem (alpha s p L : ℝ) : ℝ :=
  L ^ (2 - s) * ∫ E in Ioc (0 : ℝ) (L / 2), (-deriv (nOfPhi alpha) (E - L)) * E ^ p

private theorem tendsto_pow_mul_negDerivLeftRem {alpha s p : ℝ} (ha0 : 0 < alpha)
    (ha1 : alpha ≤ 1) (hp : -1 < p) (m : ℕ) :
    Tendsto (fun L : ℝ ↦ L ^ m * negDerivLeftRem alpha s p L) atTop (𝓝 0) := by
  obtain ⟨C_neg, _, hCn_pos, _, hbd_neg, _⟩ := negDeriv_nOfPhi_exp_bounds ha0 ha1
  have hlim := tendsto_rpow_mul_Ioc_zero_half_of_exp_bound
    (g := fun y ↦ -deriv (nOfPhi alpha) y) (m := (m : ℝ) + 2 - s) (p := p) ha0 hCn_pos hp
    (fun y ↦ by
      rw [abs_of_pos (negDeriv_nOfPhi_pos (Or.inl ⟨ha0, ha1⟩))]
      exact hbd_neg y)
    (fun {L} _ ↦ by
      have hdom : inPhiDomain alpha (-L) := Or.inl ⟨ha0, ha1⟩
      simpa [sub_eq_add_neg] using
        (integrableOn_negDerivMomentIntegral hp hdom).mono_set
          (Ioc_subset_Ioi_self : Ioc (0 : ℝ) (L / 2) ⊆ Ioi 0))
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
  dsimp [negDerivLeftRem]
  rw [← mul_assoc, ← Real.rpow_natCast L m, ← Real.rpow_add hL, add_sub_assoc]

private noncomputable def effectiveMoment (alpha s : ℝ) (k : ℕ) (L : ℝ) : ℝ :=
  match k with
  | 0 => tailScaledMoment alpha s 0 L
  | 1 => tailScaledMoment alpha s 1 L + negDerivLeftRem alpha s (s - 1) L
  | 2 => tailScaledMoment alpha s 2 L + negDerivLeftRem alpha s s L -
      2 * L * negDerivLeftRem alpha s (s - 1) L
  | 3 => tailScaledMoment alpha s 3 L + negDerivLeftRem alpha s (s + 1) L -
      3 * L * negDerivLeftRem alpha s s L + 3 * L ^ 2 * negDerivLeftRem alpha s (s - 1) L
  | _ => tailScaledMoment alpha s k L

private theorem effectiveMoment_zero (alpha s L : ℝ) :
    effectiveMoment alpha s 0 L = tailScaledMoment alpha s 0 L := rfl

private theorem effectiveMoment_one (alpha s L : ℝ) :
    effectiveMoment alpha s 1 L =
      tailScaledMoment alpha s 1 L + negDerivLeftRem alpha s (s - 1) L := rfl

private theorem effectiveMoment_two (alpha s L : ℝ) :
    effectiveMoment alpha s 2 L =
      tailScaledMoment alpha s 2 L + negDerivLeftRem alpha s s L -
        2 * L * negDerivLeftRem alpha s (s - 1) L := rfl

private theorem effectiveMoment_three (alpha s L : ℝ) :
    effectiveMoment alpha s 3 L =
      tailScaledMoment alpha s 3 L + negDerivLeftRem alpha s (s + 1) L -
        3 * L * negDerivLeftRem alpha s s L +
        3 * L ^ 2 * negDerivLeftRem alpha s (s - 1) L := rfl

private theorem tendsto_effectiveMoment {alpha s : ℝ} (hs : 0 < s) (ha0 : 0 < alpha)
    (ha1 : alpha ≤ 1) (k : ℕ) :
    Tendsto (effectiveMoment alpha s k) atTop (𝓝 (alphaNegDerivMoment alpha k)) := by
  have ht := tendsto_tailScaledMoment s ha0 ha1 k
  rcases k with _ | _ | _ | _ | k
  · exact ht
  · rw [show effectiveMoment alpha s 1 =
        fun L ↦ tailScaledMoment alpha s 1 L + negDerivLeftRem alpha s (s - 1) L from
      funext (effectiveMoment_one alpha s)]
    have h1 := tendsto_pow_mul_negDerivLeftRem (s := s) ha0 ha1 (by linarith : -1 < s - 1) 0
    simpa using ht.add h1
  · rw [show effectiveMoment alpha s 2 =
        fun L ↦ tailScaledMoment alpha s 2 L + negDerivLeftRem alpha s s L -
          2 * L * negDerivLeftRem alpha s (s - 1) L from
      funext (effectiveMoment_two alpha s)]
    have h1 := tendsto_pow_mul_negDerivLeftRem (s := s) ha0 ha1 (by linarith : -1 < s) 0
    have h2 := tendsto_pow_mul_negDerivLeftRem (s := s) ha0 ha1 (by linarith : -1 < s - 1) 1
    simpa [mul_assoc] using (ht.add h1).sub (h2.const_mul 2)
  · rw [show effectiveMoment alpha s 3 =
        fun L ↦ tailScaledMoment alpha s 3 L + negDerivLeftRem alpha s (s + 1) L -
          3 * L * negDerivLeftRem alpha s s L + 3 * L ^ 2 * negDerivLeftRem alpha s (s - 1) L from
      funext (effectiveMoment_three alpha s)]
    have h1 := tendsto_pow_mul_negDerivLeftRem (s := s) ha0 ha1 (by linarith : -1 < s + 1) 0
    have h2 := tendsto_pow_mul_negDerivLeftRem (s := s) ha0 ha1 (by linarith : -1 < s) 1
    have h3 := tendsto_pow_mul_negDerivLeftRem (s := s) ha0 ha1 (by linarith : -1 < s - 1) 2
    simpa [mul_assoc] using ((ht.add h1).sub (h2.const_mul 3)).add (h3.const_mul 3)
  · exact ht

private theorem tail_basis_integral_eq {alpha s : ℝ} (k : ℕ) {L : ℝ} (hL : 0 < L) :
    ∫ E in Ioi (L / 2), (-deriv (nOfPhi alpha) (E - L)) * E ^ (s - 2) * (E - L) ^ k =
      L ^ (s - 2) * tailScaledMoment alpha s k L := by
  have hcongr : ∀ E ∈ Ioi (L / 2),
      (-deriv (nOfPhi alpha) (E - L)) * E ^ (s - 2) * (E - L) ^ k =
        L ^ (s - 2) * ((-deriv (nOfPhi alpha) (E - L)) * (1 + (E - L) / L) ^ (s - 2) *
          (E - L) ^ k) := fun E hE ↦ by
    have hE_pos : 0 < E := by linarith [mem_Ioi.mp hE]
    rw [show 1 + (E - L) / L = E / L by field_simp [hL.ne']; ring,
      show E ^ (s - 2) = L ^ (s - 2) * (E / L) ^ (s - 2) by
        conv_lhs => rw [show E = L * (E / L) by field_simp [hL.ne'],
          Real.mul_rpow hL.le (div_nonneg hE_pos.le hL.le)]]
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul, tailScaledMoment]
  rw [← (measurePreserving_sub_right (volume : Measure ℝ) L).setIntegral_preimage_emb
    (Homeomorph.subRight L).measurableEmbedding
    (fun x : ℝ ↦ (-deriv (nOfPhi alpha) x) * (1 + x / L) ^ (s - 2) * x ^ k) (Ioi (-L / 2)),
    show (fun E : ℝ ↦ E - L) ⁻¹' Ioi (-L / 2) = Ioi (L / 2) by
      ext E; simp only [mem_preimage, mem_Ioi]; exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩]

private theorem negDerivMomentIntegral_tail_split {alpha s : ℝ} (hs : 0 < s) (ha0 : 0 < alpha)
    (ha1 : alpha ≤ 1) {L : ℝ} (hL : 1 ≤ L) :
    let v0 := effectiveMoment alpha s 0 L
    let v1 := effectiveMoment alpha s 1 L
    let v2 := effectiveMoment alpha s 2 L
    let v3 := effectiveMoment alpha s 3 L
    let Ls2 := L ^ (s - 2)
    negDerivMomentIntegral alpha (s - 1) (-L) = Ls2 * (L * v0 + v1) ∧
      negDerivMomentIntegral alpha s (-L) = Ls2 * (L ^ 2 * v0 + 2 * L * v1 + v2) ∧
      negDerivMomentIntegral alpha (s + 1) (-L) =
        Ls2 * (L ^ 3 * v0 + 3 * L ^ 2 * v1 + 3 * L * v2 + v3) := by
  have hL_pos : 0 < L := by linarith
  have hint_tail : ∀ k : ℕ, IntegrableOn
      (fun E : ℝ ↦ (-deriv (nOfPhi alpha) (E - L)) * E ^ (s - 2) * (E - L) ^ k) (Ioi (L / 2)) :=
    fun k ↦ by
      have hi := integrableOn_tailScaledMoment (s := s) ha0 ha1 k hL
      rw [← (measurePreserving_sub_right (volume : Measure ℝ) L).integrableOn_comp_preimage
        (Homeomorph.subRight L).measurableEmbedding,
        show (fun E : ℝ ↦ E - L) ⁻¹' Ioi (-L / 2) = Ioi (L / 2) by
          ext E; simp only [mem_preimage, mem_Ioi]
          exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩] at hi
      exact IntegrableOn.congr_fun (hi.const_mul (L ^ (s - 2))) (fun E hE ↦ by
        have hE_pos : 0 < E := by linarith [mem_Ioi.mp hE]
        dsimp
        rw [show 1 + (E - L) / L = E / L by field_simp [hL_pos.ne']; ring,
          show E ^ (s - 2) = L ^ (s - 2) * (E / L) ^ (s - 2) by
            conv_lhs => rw [show E = L * (E / L) by field_simp [hL_pos.ne'],
              Real.mul_rpow hL_pos.le (div_nonneg hE_pos.le hL_pos.le)]]
        ring) measurableSet_Ioi
  have hsplit : ∀ p : ℝ, -1 < p →
      negDerivMomentIntegral alpha p (-L) =
        L ^ (s - 2) * negDerivLeftRem alpha s p L +
          ∫ E in Ioi (L / 2), (-deriv (nOfPhi alpha) (E - L)) * E ^ p := fun p hp ↦ by
    have hi_full : IntegrableOn (fun E : ℝ ↦ (-deriv (nOfPhi alpha) (E - L)) * E ^ p) (Ioi 0) := by
      simpa [sub_eq_add_neg] using
        integrableOn_negDerivMomentIntegral hp (Or.inl ⟨ha0, ha1⟩ : inPhiDomain alpha (-L))
    have hi_l := hi_full.mono_set (Ioc_subset_Ioi_self : Ioc (0 : ℝ) (L / 2) ⊆ Ioi 0)
    have hi_r := hi_full.mono_set (Ioi_subset_Ioi (by linarith : (0 : ℝ) ≤ L / 2))
    rw [negDerivMomentIntegral_def,
      show (fun E : ℝ ↦ (-deriv (nOfPhi alpha) (E + -L)) * E ^ p) =
        fun E : ℝ ↦ (-deriv (nOfPhi alpha) (E - L)) * E ^ p by
        ext E; rw [sub_eq_add_neg],
      ← Set.Ioc_union_Ioi_eq_Ioi (by linarith : (0 : ℝ) ≤ L / 2),
      setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi hi_l hi_r, negDerivLeftRem,
      ← mul_assoc, ← Real.rpow_add hL_pos, show s - 2 + (2 - s) = 0 by ring, Real.rpow_zero,
      one_mul]
  have h0 := tail_basis_integral_eq (alpha := alpha) (s := s) 0 hL_pos
  have h1 := tail_basis_integral_eq (alpha := alpha) (s := s) 1 hL_pos
  have h2 := tail_basis_integral_eq (alpha := alpha) (s := s) 2 hL_pos
  have h3 := tail_basis_integral_eq (alpha := alpha) (s := s) 3 hL_pos
  refine ⟨?_, ?_, ?_⟩
  · rw [hsplit (s - 1) (by linarith)]
    have hadd := integral_add ((hint_tail 0).const_mul L) (hint_tail 1)
    simp only [integral_const_mul] at hadd
    rw [show ∫ E in Ioi (L / 2), (-deriv (nOfPhi alpha) (E - L)) * E ^ (s - 1) =
        ∫ E in Ioi (L / 2), (L * ((-deriv (nOfPhi alpha) (E - L)) * E ^ (s - 2) * (E - L) ^ 0) +
          (-deriv (nOfPhi alpha) (E - L)) * E ^ (s - 2) * (E - L) ^ 1) from
        setIntegral_congr_fun measurableSet_Ioi fun E hE ↦ by
          have hE_pos : 0 < E := by linarith [mem_Ioi.mp hE]
          rw [show E ^ (s - 1) = E ^ (s - 2) * E by
            rw [show s - 1 = (s - 2) + 1 by ring, Real.rpow_add hE_pos, Real.rpow_one]]
          ring,
      hadd, h0, h1]
    rw [effectiveMoment_zero, effectiveMoment_one]; ring
  · rw [hsplit s (by linarith)]
    have hadd := integral_add (((hint_tail 0).const_mul (L ^ 2)).add
      ((hint_tail 1).const_mul (2 * L))) (hint_tail 2)
    have hadd0 := integral_add ((hint_tail 0).const_mul (L ^ 2)) ((hint_tail 1).const_mul (2 * L))
    simp only [Pi.add_apply, integral_const_mul] at hadd hadd0
    rw [hadd0] at hadd
    rw [show ∫ E in Ioi (L / 2), (-deriv (nOfPhi alpha) (E - L)) * E ^ s =
        ∫ E in Ioi (L / 2),
          (L ^ 2 * ((-deriv (nOfPhi alpha) (E - L)) * E ^ (s - 2) * (E - L) ^ 0) +
          2 * L * ((-deriv (nOfPhi alpha) (E - L)) * E ^ (s - 2) * (E - L) ^ 1) +
          (-deriv (nOfPhi alpha) (E - L)) * E ^ (s - 2) * (E - L) ^ 2) from
        setIntegral_congr_fun measurableSet_Ioi fun E hE ↦ by
          have hE_pos : 0 < E := by linarith [mem_Ioi.mp hE]
          rw [show E ^ s = E ^ (s - 2) * E ^ 2 by
            conv_lhs => rw [show s = (s - 2) + 2 by ring, Real.rpow_add hE_pos, Real.rpow_two]]
          ring,
      hadd, h0, h1, h2]
    rw [effectiveMoment_zero, effectiveMoment_one, effectiveMoment_two]; ring
  · rw [hsplit (s + 1) (by linarith)]
    have hadd := integral_add ((((hint_tail 0).const_mul (L ^ 3)).add
      ((hint_tail 1).const_mul (3 * L ^ 2))).add ((hint_tail 2).const_mul (3 * L))) (hint_tail 3)
    have hadd1 := integral_add (((hint_tail 0).const_mul (L ^ 3)).add
      ((hint_tail 1).const_mul (3 * L ^ 2))) ((hint_tail 2).const_mul (3 * L))
    have hadd0 := integral_add ((hint_tail 0).const_mul (L ^ 3))
      ((hint_tail 1).const_mul (3 * L ^ 2))
    simp only [Pi.add_apply, integral_const_mul] at hadd hadd1 hadd0
    rw [hadd0] at hadd1; rw [hadd1] at hadd
    rw [show ∫ E in Ioi (L / 2), (-deriv (nOfPhi alpha) (E - L)) * E ^ (s + 1) =
        ∫ E in Ioi (L / 2),
          (L ^ 3 * ((-deriv (nOfPhi alpha) (E - L)) * E ^ (s - 2) * (E - L) ^ 0) +
          3 * L ^ 2 * ((-deriv (nOfPhi alpha) (E - L)) * E ^ (s - 2) * (E - L) ^ 1) +
          3 * L * ((-deriv (nOfPhi alpha) (E - L)) * E ^ (s - 2) * (E - L) ^ 2) +
          (-deriv (nOfPhi alpha) (E - L)) * E ^ (s - 2) * (E - L) ^ 3) from
        setIntegral_congr_fun measurableSet_Ioi fun E hE ↦ by
          have hE_pos : 0 < E := by linarith [mem_Ioi.mp hE]
          rw [show E ^ (s + 1) = E ^ (s - 2) * E ^ 3 by
            rw [show s + 1 = (s - 2) + 3 by ring, Real.rpow_add hE_pos]; norm_cast]
          ring,
      hadd, h0, h1, h2, h3]
    rw [effectiveMoment_zero, effectiveMoment_one, effectiveMoment_two, effectiveMoment_three]
    ring

private noncomputable def secondDerivTailRem (alpha s L : ℝ) : ℝ :=
  L ^ (2 - s) *
    (∫ E in Ioc (0 : ℝ) (L / 2), (-iteratedDeriv 2 (nOfPhi alpha) (E - L)) * E ^ (s - 1)) -
  L * (1 / 2 : ℝ) ^ (s - 1) * (-deriv (nOfPhi alpha) (-L / 2))

private theorem secondDerivMomentIntegral_tail_eq {alpha s : ℝ} (hs : 0 < s) (ha0 : 0 < alpha)
    (ha1 : alpha ≤ 1) {L : ℝ} (hL : 1 ≤ L) :
    ∫ E in Ioi (L / 2), (-iteratedDeriv 2 (nOfPhi alpha) (E - L)) * E ^ (s - 1) =
      L ^ (s - 2) * (-(s - 1) * tailScaledMoment alpha s 0 L -
        L * (1 / 2 : ℝ) ^ (s - 1) * (-deriv (nOfPhi alpha) (-L / 2))) := by
  have hL_pos : 0 < L := by linarith
  let u : ℝ → ℝ := fun x ↦ (1 + x / L) ^ (s - 1)
  let u' : ℝ → ℝ := fun x ↦ ((s - 1) / L) * (1 + x / L) ^ (s - 2)
  let v : ℝ → ℝ := fun x ↦ -deriv (nOfPhi alpha) x
  let v' : ℝ → ℝ := fun x ↦ -iteratedDeriv 2 (nOfPhi alpha) x
  have hu : ∀ x ∈ Ioi (-L / 2), HasDerivAt u (u' x) x := fun x hx ↦ by
    have h12 : (1 / 2 : ℝ) < 1 + x / L := by
      have : -(1 / 2 : ℝ) < x / L := by rw [lt_div_iff₀ hL_pos]; linarith [mem_Ioi.mp hx]
      linarith
    have harg : HasDerivAt (fun t : ℝ ↦ 1 + t / L) (1 / L) x :=
      (((hasDerivAt_id x).div_const L).const_add 1).congr_deriv (by ring)
    refine (harg.rpow_const (Or.inl (by linarith))).congr_deriv ?_
    dsimp [u']; rw [show s - 1 - 1 = s - 2 by ring]; ring
  have hv : ∀ x ∈ Ioi (-L / 2), HasDerivAt v (v' x) x := fun x _ ↦ by
    have hdom : inPhiDomain alpha x := Or.inl ⟨ha0, ha1⟩
    have hd : DifferentiableAt ℝ (deriv (nOfPhi alpha)) x := by
      simpa [iteratedDeriv_one] using
        ((contDiffOn_iteratedDeriv_nOfPhi alpha 1).differentiableOn (by simp)).differentiableAt
          ((isOpen_inPhiDomain alpha).mem_nhds hdom)
    rw [show v' x = -deriv (deriv (nOfPhi alpha)) x by
      dsimp [v']; rw [iteratedDeriv_succ, iteratedDeriv_one]]
    exact hd.hasDerivAt.neg
  have huv' : IntegrableOn (u * v') (Ioi (-L / 2)) := by
    have hi_full : IntegrableOn
        (fun E : ℝ ↦ (-iteratedDeriv 2 (nOfPhi alpha) (E - L)) * E ^ (s - 1)) (Ioi 0) := by
      simpa [sub_eq_add_neg] using
        integrableOn_secondDerivMomentIntegral (by linarith : -1 < s - 1) (Or.inl ⟨ha0, ha1⟩)
    have hi_tail : IntegrableOn
        (fun E : ℝ ↦ L ^ (1 - s) * ((-iteratedDeriv 2 (nOfPhi alpha) (E - L)) * E ^ (s - 1)))
        (Ioi (L / 2)) :=
      (hi_full.mono_set (Ioi_subset_Ioi (by linarith : (0 : ℝ) ≤ L / 2))).const_mul _
    have hcongr_e : IntegrableOn (fun E : ℝ ↦ (u * v') (E - L)) (Ioi (L / 2)) :=
      hi_tail.congr_fun (fun E hE ↦ by
        have hE_pos : 0 < E := by linarith [mem_Ioi.mp hE]
        have hpow : L ^ (1 - s) * E ^ (s - 1) = (1 + (E - L) / L) ^ (s - 1) := by
          rw [show 1 + (E - L) / L = E / L by field_simp [hL_pos.ne']; ring,
            Real.div_rpow hE_pos.le hL_pos.le, show 1 - s = -(s - 1) by ring,
            Real.rpow_neg hL_pos.le]
          ring
        dsimp [u, v']; rw [← hpow]; ring) measurableSet_Ioi
    rw [show Ioi (L / 2) = (fun E : ℝ ↦ E - L) ⁻¹' Ioi (-L / 2) by
      ext E; simp only [mem_preimage, mem_Ioi]; exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩]
      at hcongr_e
    exact ((measurePreserving_sub_right (volume : Measure ℝ) L).integrableOn_comp_preimage
      (Homeomorph.subRight L).measurableEmbedding).mp hcongr_e
  have hu'v : IntegrableOn (u' * v) (Ioi (-L / 2)) :=
    IntegrableOn.congr_fun
      ((integrableOn_tailScaledMoment (s := s) ha0 ha1 0 hL).const_mul ((s - 1) / L))
      (fun x _ ↦ by dsimp [u', v]; rw [pow_zero, mul_one]; ring) measurableSet_Ioi
  have hzero : Tendsto (u * v) (𝓝[>] (-L / 2))
      (𝓝 ((1 / 2 : ℝ) ^ (s - 1) * (-deriv (nOfPhi alpha) (-L / 2)))) := by
    have h12 : 1 + (-L / 2) / L = 1 / 2 := by field_simp [hL_pos.ne']; ring
    have hu_c : ContinuousAt u (-L / 2) :=
      ((continuousAt_const.add (continuousAt_id.div_const L)).rpow_const
        (Or.inl (by dsimp; rw [h12]; norm_num)))
    have hv_c : ContinuousAt v (-L / 2) := (continuous_negDeriv_nOfPhi ha0 ha1).continuousAt
    refine ((hu_c.mul hv_c).tendsto.mono_left nhdsWithin_le_nhds).trans_eq ?_
    dsimp [u, v]; rw [h12]
  have hinf : Tendsto (u * v) atTop (𝓝 0) := by
    obtain ⟨_, C_pos, _, hCp_pos, _, hbd_pos⟩ := negDeriv_nOfPhi_exp_bounds ha0 ha1
    let q : ℝ := max 0 (s - 1)
    have hbd : ∀ᶠ x in atTop, ‖(u * v) x‖ ≤ (2 ^ q * C_pos) * (x ^ q * Real.exp (-1 * x)) := by
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
      have hx_pos : 0 < x := by linarith
      have h1_ge : 1 ≤ 1 + x / L := by linarith [div_nonneg hx_pos.le hL_pos.le]
      have h1_le : 1 + x / L ≤ 2 * x := by linarith [div_le_self hx_pos.le hL]
      have hu_le : (1 + x / L) ^ (s - 1) ≤ 2 ^ q * x ^ q := by
        calc (1 + x / L) ^ (s - 1) ≤ (1 + x / L) ^ q :=
              Real.rpow_le_rpow_of_exponent_le h1_ge (le_max_right _ _)
          _ ≤ (2 * x) ^ q := Real.rpow_le_rpow (by linarith) h1_le (le_max_left _ _)
          _ = 2 ^ q * x ^ q := Real.mul_rpow (by norm_num) hx_pos.le
      have hw_pos : 0 < -deriv (nOfPhi alpha) x := negDeriv_nOfPhi_pos (Or.inl ⟨ha0, ha1⟩)
      rw [Pi.mul_apply, Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (Real.rpow_nonneg (by linarith) _), abs_of_pos hw_pos]
      exact (mul_le_mul hu_le (hbd_pos x (by linarith)) hw_pos.le (by positivity)).trans_eq
        (by rw [neg_one_mul]; ring)
    exact squeeze_zero_norm' hbd
      (by simpa [mul_zero] using (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero q 1
        zero_lt_one).const_mul (2 ^ q * C_pos))
  have hibp := integral_Ioi_mul_deriv_eq_deriv_mul hu hv huv' hu'v hzero hinf
  have hcongr_e : ∀ E ∈ Ioi (L / 2),
      (-iteratedDeriv 2 (nOfPhi alpha) (E - L)) * E ^ (s - 1) =
        L ^ (s - 1) * (u (E - L) * v' (E - L)) := fun E hE ↦ by
    have hE_pos : 0 < E := by linarith [mem_Ioi.mp hE]
    dsimp [u, v']
    rw [show 1 + (E - L) / L = E / L by field_simp [hL_pos.ne']; ring,
      show E ^ (s - 1) = L ^ (s - 1) * (E / L) ^ (s - 1) by
        conv_lhs => rw [show E = L * (E / L) by field_simp [hL_pos.ne'],
          Real.mul_rpow hL_pos.le (div_nonneg hE_pos.le hL_pos.le)]]
    ring
  have hchange : ∫ E in Ioi (L / 2), u (E - L) * v' (E - L) = ∫ x in Ioi (-L / 2), u x * v' x := by
    rw [← (measurePreserving_sub_right (volume : Measure ℝ) L).setIntegral_preimage_emb
      (Homeomorph.subRight L).measurableEmbedding (fun x ↦ u x * v' x) (Ioi (-L / 2)),
      show (fun E : ℝ ↦ E - L) ⁻¹' Ioi (-L / 2) = Ioi (L / 2) by
        ext E; simp only [mem_preimage, mem_Ioi]; exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩]
  have hu'v_eq : ∫ x in Ioi (-L / 2), u' x * v x =
      ((s - 1) / L) * tailScaledMoment alpha s 0 L := by
    rw [tailScaledMoment, ← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ by
      dsimp [u', v]; rw [pow_zero, mul_one]; ring
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr_e, integral_const_mul, hchange, hibp,
    hu'v_eq, show L ^ (s - 1) = L * L ^ (s - 2) by
      conv_lhs => rw [show s - 1 = 1 + (s - 2) by ring, Real.rpow_add hL_pos, Real.rpow_one]]
  field_simp [hL_pos.ne']; ring

private theorem secondDerivMomentIntegral_tail_split {alpha s : ℝ} (hs : 0 < s) (ha0 : 0 < alpha)
    (ha1 : alpha ≤ 1) {L : ℝ} (hL : 1 ≤ L) :
    secondDerivMomentIntegral alpha (s - 1) (-L) =
      L ^ (s - 2) * (-(s - 1) * effectiveMoment alpha s 0 L + secondDerivTailRem alpha s L) := by
  have hL_pos : 0 < L := by linarith
  have hi_full : IntegrableOn
      (fun E : ℝ ↦ (-iteratedDeriv 2 (nOfPhi alpha) (E - L)) * E ^ (s - 1)) (Ioi 0) := by
    simpa [sub_eq_add_neg] using
      integrableOn_secondDerivMomentIntegral (by linarith : -1 < s - 1) (Or.inl ⟨ha0, ha1⟩)
  have hi_l := hi_full.mono_set (Ioc_subset_Ioi_self : Ioc (0 : ℝ) (L / 2) ⊆ Ioi 0)
  have hi_r := hi_full.mono_set (Ioi_subset_Ioi (by linarith : (0 : ℝ) ≤ L / 2))
  rw [secondDerivMomentIntegral_def,
    show (fun E : ℝ ↦ (-iteratedDeriv 2 (nOfPhi alpha) (E + -L)) * E ^ (s - 1)) =
      fun E : ℝ ↦ (-iteratedDeriv 2 (nOfPhi alpha) (E - L)) * E ^ (s - 1) by
      ext E; rw [show E + -L = E - L by ring],
    ← Set.Ioc_union_Ioi_eq_Ioi (by linarith : (0 : ℝ) ≤ L / 2),
    setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi hi_l hi_r,
    secondDerivMomentIntegral_tail_eq hs ha0 ha1 hL]
  have hpow : L ^ (s - 2) * L ^ (2 - s) = 1 := by
    rw [← Real.rpow_add hL_pos, show s - 2 + (2 - s) = 0 by ring, Real.rpow_zero]
  rw [effectiveMoment_zero]; dsimp only [secondDerivTailRem]
  calc (∫ E in Ioc (0 : ℝ) (L / 2), (-iteratedDeriv 2 (nOfPhi alpha) (E - L)) * E ^ (s - 1)) +
        L ^ (s - 2) * (-(s - 1) * tailScaledMoment alpha s 0 L -
          L * (1 / 2 : ℝ) ^ (s - 1) * (-deriv (nOfPhi alpha) (-L / 2)))
      = (L ^ (s - 2) * L ^ (2 - s)) *
          (∫ E in Ioc (0 : ℝ) (L / 2), (-iteratedDeriv 2 (nOfPhi alpha) (E - L)) * E ^ (s - 1)) +
        L ^ (s - 2) * (-(s - 1) * tailScaledMoment alpha s 0 L -
          L * (1 / 2 : ℝ) ^ (s - 1) * (-deriv (nOfPhi alpha) (-L / 2))) := by
          rw [hpow, one_mul]
    _ = _ := by ring

private theorem tendsto_sq_mul_secondDerivTailRem {alpha s : ℝ} (hs : 0 < s) (ha0 : 0 < alpha)
    (ha1 : alpha ≤ 1) :
    Tendsto (fun L : ℝ ↦ L ^ 2 * secondDerivTailRem alpha s L) atTop (𝓝 0) := by
  obtain ⟨C_neg, _, hCn_pos, _, hbd_neg, _⟩ := negDeriv_nOfPhi_exp_bounds ha0 ha1
  obtain ⟨C2, hC2_pos, hbd2⟩ := secondDeriv_nOfPhi_exp_bound ha0 ha1
  have h1_lim : Tendsto (fun L : ℝ ↦ L ^ (4 - s) *
      ∫ E in Ioc (0 : ℝ) (L / 2), (-iteratedDeriv 2 (nOfPhi alpha) (E - L)) * E ^ (s - 1))
      atTop (𝓝 0) :=
    tendsto_rpow_mul_Ioc_zero_half_of_exp_bound
      (g := fun y ↦ -iteratedDeriv 2 (nOfPhi alpha) y) (m := 4 - s) (p := s - 1)
      ha0 hC2_pos (by linarith) (fun y ↦ by simpa [abs_neg] using hbd2 y)
      (fun {L} _ ↦ by
        have hdom : inPhiDomain alpha (-L) := Or.inl ⟨ha0, ha1⟩
        simpa [sub_eq_add_neg] using
          (integrableOn_secondDerivMomentIntegral (by linarith : -1 < s - 1) hdom).mono_set
            (Ioc_subset_Ioi_self : Ioc (0 : ℝ) (L / 2) ⊆ Ioi 0))
  have h1 : Tendsto (fun L : ℝ ↦ L ^ 2 * (L ^ (2 - s) *
      ∫ E in Ioc (0 : ℝ) (L / 2), (-iteratedDeriv 2 (nOfPhi alpha) (E - L)) * E ^ (s - 1)))
      atTop (𝓝 0) := by
    refine h1_lim.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
    rw [← mul_assoc, ← Real.rpow_two L, ← Real.rpow_add hL, show (2 : ℝ) + (2 - s) = 4 - s by ring]
  have h2_nd : Tendsto (fun L : ℝ ↦ L ^ 3 * (-deriv (nOfPhi alpha) (-L / 2))) atTop (𝓝 0) := by
    have ht0 :=
      (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (3 : ℝ) (1 / (2 * alpha))
        (by positivity)).const_mul C_neg
    rw [mul_zero] at ht0
    refine squeeze_zero_norm' ?_ ht0
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
    have hw_pos : 0 < -deriv (nOfPhi alpha) (-L / 2) := negDeriv_nOfPhi_pos (Or.inl ⟨ha0, ha1⟩)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (pow_pos hL 3), abs_of_pos hw_pos,
      show (L : ℝ) ^ (3 : ℝ) = L ^ (3 : ℕ) by norm_cast]
    exact (mul_le_mul_of_nonneg_left (hbd_neg (-L / 2)) (pow_nonneg hL.le 3)).trans_eq
      (by rw [show -L / 2 / alpha = -(1 / (2 * alpha)) * L by ring]; ring)
  have h2 : Tendsto (fun L : ℝ ↦
      L ^ 2 * (L * (1 / 2 : ℝ) ^ (s - 1) * (-deriv (nOfPhi alpha) (-L / 2)))) atTop (𝓝 0) := by
    simpa [mul_zero] using (h2_nd.const_mul ((1 / 2 : ℝ) ^ (s - 1))).congr (fun L ↦ by ring)
  have hsub := h1.sub h2
  rw [sub_zero] at hsub
  exact hsub.congr (fun L ↦ by dsimp [secondDerivTailRem]; ring)

private theorem jm_centered_scale (s G L Ls2 v0 v1 v2 v3 dK : ℝ) (hL : 0 < L)
    (hLs1 : L ^ (s - 1) = L * Ls2) (hG : G ≠ 0) :
    let J1 := Ls2 * (L * v0 + v1)
    let J2 := Ls2 * (L ^ 2 * v0 + 2 * L * v1 + v2)
    let J3 := Ls2 * (L ^ 3 * v0 + 3 * L ^ 2 * v1 + 3 * L * v2 + v3)
    let g11 := J3 / G
    let g12 := J2 / G
    let g22 := J1 / G
    let g111 := -(s + 2) * J3 / G
    let g112 := -(s + 1) * J2 / G
    let g122 := -s * J1 / G
    let g222 := Ls2 * (-(s - 1) * v0 + dK) / G
    let A2 := (v0 * v2 - v1 ^ 2) + L⁻¹ * (v0 * v3 - v1 * v2) + L⁻¹ ^ 2 * (v1 * v3 - v2 ^ 2)
    let numP := -2 * G * v0 * (v0 * v2 - v1 ^ 2) +
      L⁻¹ * (G * (-(s + 1) * v0 ^ 2 * v3 + 3 * (s - 1) * v0 * v1 * v2 + (4 - 2 * s) * v1 ^ 3)) +
      L⁻¹ ^ 2 * (G * (-2 * (s + 1) * v0 * v1 * v3 + (4 * s - 2) * v0 * v2 ^ 2 +
        (4 - 2 * s) * v1 ^ 2 * v2)) +
      L⁻¹ ^ 3 * (G * ((s - 1) * v0 * v2 * v3 - 2 * s * v1 ^ 2 * v3 + (s + 1) * v1 * v2 ^ 2)) -
      G * (L ^ 2 * dK) * (v0 + 3 * L⁻¹ * v1 + 3 * L⁻¹ ^ 2 * v2 + L⁻¹ ^ 3 * v3) *
        (v0 + 2 * L⁻¹ * v1 + L⁻¹ ^ 2 * v2)
    L ^ (s - 1) * (-((g11 * (g112 * g222 - g122 * g122) - g12 * (g111 * g222 - g122 * g112) +
      g22 * (g111 * g122 - g112 * g112))) / (2 * (g11 * g22 - g12 ^ 2) ^ 2)) =
      numP / (2 * A2 ^ 2) := by
  intro J1 J2 J3 g11 g12 g22 g111 g112 g122 g222 A2 numP
  have hLs2 : Ls2 ≠ 0 := by
    intro h; rw [h, mul_zero] at hLs1
    exact (Real.rpow_pos_of_pos hL (s - 1)).ne' hLs1
  have hA2_eq : g11 * g22 - g12 ^ 2 = (Ls2 ^ 2 * L ^ 2 / G ^ 2) * A2 := by
    dsimp [g11, g12, g22, J1, J2, J3, A2]
    field_simp [hG, hL.ne']; ring
  have hnum_eq : L ^ (s - 1) * -((g11 * (g112 * g222 - g122 * g122) -
      g12 * (g111 * g222 - g122 * g112) + g22 * (g111 * g122 - g112 * g112))) =
      (Ls2 ^ 4 * L ^ 4 / G ^ 4) * numP := by
    rw [hLs1]
    dsimp [g11, g12, g22, g111, g112, g122, g222, J1, J2, J3, numP]
    field_simp [hG, hL.ne']; ring
  have hden_eq : 2 * (g11 * g22 - g12 ^ 2) ^ 2 = (Ls2 ^ 4 * L ^ 4 / G ^ 4) * (2 * A2 ^ 2) := by
    rw [hA2_eq]; ring
  rw [mul_div_assoc', hnum_eq, hden_eq, mul_div_mul_left _ _
    (div_ne_zero (mul_ne_zero (pow_ne_zero 4 hLs2) (pow_ne_zero 4 hL.ne')) (pow_ne_zero 4 hG))]

/-- Low-temperature ($z = e^L \to +\infty$, $\gamma = -L \to -\infty$) thermodynamic curvature
scaling for any $0 < \alpha \le 1$ and $s = D / \sigma > 0$:
$$L^{D/\sigma - 1} R(\alpha, 1, e^L) \longrightarrow -\frac{\Gamma(D/\sigma)}{\sigma_\alpha^2} <
0.$$
Due to exact leading cancellation of the $L^{2s}, L^{2s-1}$ terms in $\det_2$ and $L^{3s-1},
L^{3s-2}$ terms in $\det_3$, $L^{D/\sigma - 1} R$ is the true finite limit scaling (`BPT.tex:413`).
-/
theorem tendsto_curvature_neg_large_L {D sigma alpha : ℝ} (ha0 : 0 < alpha) (ha1 : alpha ≤ 1)
    (hDs : 0 < D / sigma) :
    Tendsto (fun L : ℝ ↦ L ^ (D / sigma - 1) *
        alphaThermodynamicCurvature D sigma alpha 1 (Real.exp L) (wOfPhi alpha (-L))) atTop
      (𝓝 (-(Real.Gamma (D / sigma) / alphaNegDerivVariance alpha))) := by
  set s : ℝ := D / sigma
  have hs_pos : 0 < s := hDs
  have hG_pos : 0 < Real.Gamma s := Real.Gamma_pos_of_pos hs_pos
  have hv0 := tendsto_effectiveMoment hs_pos ha0 ha1 0
  have hv1 := tendsto_effectiveMoment hs_pos ha0 ha1 1
  have hv2 := tendsto_effectiveMoment hs_pos ha0 ha1 2
  have hv3 := tendsto_effectiveMoment hs_pos ha0 ha1 3
  have hdK := tendsto_sq_mul_secondDerivTailRem hs_pos ha0 ha1
  have hm0 := alphaNegDerivMoment_zero_eq_one ha0 ha1
  have hvar_pos := alphaNegDerivVariance_pos ha0 ha1
  have hL_inv : Tendsto (fun L : ℝ ↦ L⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  let A2 : ℝ → ℝ := fun L ↦
    (effectiveMoment alpha s 0 L * effectiveMoment alpha s 2 L -
      effectiveMoment alpha s 1 L ^ 2) +
    L⁻¹ * (effectiveMoment alpha s 0 L * effectiveMoment alpha s 3 L -
      effectiveMoment alpha s 1 L * effectiveMoment alpha s 2 L) +
    L⁻¹ ^ 2 * (effectiveMoment alpha s 1 L * effectiveMoment alpha s 3 L -
      effectiveMoment alpha s 2 L ^ 2)
  let numP : ℝ → ℝ := fun L ↦
    -2 * Real.Gamma s * effectiveMoment alpha s 0 L *
      (effectiveMoment alpha s 0 L * effectiveMoment alpha s 2 L -
        effectiveMoment alpha s 1 L ^ 2) +
    L⁻¹ * (Real.Gamma s * (-(s + 1) * effectiveMoment alpha s 0 L ^ 2 *
        effectiveMoment alpha s 3 L +
      3 * (s - 1) * effectiveMoment alpha s 0 L * effectiveMoment alpha s 1 L *
        effectiveMoment alpha s 2 L +
      (4 - 2 * s) * effectiveMoment alpha s 1 L ^ 3)) +
    L⁻¹ ^ 2 * (Real.Gamma s * (-2 * (s + 1) * effectiveMoment alpha s 0 L *
        effectiveMoment alpha s 1 L * effectiveMoment alpha s 3 L +
      (4 * s - 2) * effectiveMoment alpha s 0 L * effectiveMoment alpha s 2 L ^ 2 +
      (4 - 2 * s) * effectiveMoment alpha s 1 L ^ 2 * effectiveMoment alpha s 2 L)) +
    L⁻¹ ^ 3 * (Real.Gamma s * ((s - 1) * effectiveMoment alpha s 0 L *
        effectiveMoment alpha s 2 L * effectiveMoment alpha s 3 L -
      2 * s * effectiveMoment alpha s 1 L ^ 2 * effectiveMoment alpha s 3 L +
      (s + 1) * effectiveMoment alpha s 1 L * effectiveMoment alpha s 2 L ^ 2)) -
    Real.Gamma s * (L ^ 2 * secondDerivTailRem alpha s L) *
      (effectiveMoment alpha s 0 L + 3 * L⁻¹ * effectiveMoment alpha s 1 L +
        3 * L⁻¹ ^ 2 * effectiveMoment alpha s 2 L + L⁻¹ ^ 3 * effectiveMoment alpha s 3 L) *
      (effectiveMoment alpha s 0 L + 2 * L⁻¹ * effectiveMoment alpha s 1 L +
        L⁻¹ ^ 2 * effectiveMoment alpha s 2 L)
  have hev : (fun L : ℝ ↦ L ^ (s - 1) *
        alphaThermodynamicCurvature D sigma alpha 1 (Real.exp L) (wOfPhi alpha (-L))) =ᶠ[atTop]
      fun L : ℝ ↦ numP L / (2 * A2 L ^ 2) := by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with L hL
    have hL_pos : 0 < L := by linarith
    have hdom : inPhiDomain alpha (-L) := Or.inl ⟨ha0, ha1⟩
    rw [show Real.exp L = Real.exp (-(-L)) by rw [neg_neg], alphaThermodynamicCurvature_def,
      RiemannianGeometry.janyszekMrugalaFormula_def, metricBB_eq_momentIntegral hdom,
      metricBG_eq_momentIntegral hdom, metricGG_eq_negDerivMomentIntegral hdom,
      metricBBB_eq_momentIntegral hdom, metricBBG_eq_momentIntegral hdom,
      metricBGG_eq_negDerivMomentIntegral hdom, metricGGG_eq_secondDerivMomentIntegral hdom]
    simp only [Real.one_rpow, mul_one]
    have hM_s : (s + 1) * momentIntegral alpha s (-L) = negDerivMomentIntegral alpha (s + 1) (-L) :=
      by simpa only [add_sub_cancel_right] using
        (negDerivMomentIntegral_eq_mul_momentIntegral (by linarith : 0 < s + 1) hdom).symm
    have hM_sm1 : s * momentIntegral alpha (s - 1) (-L) = negDerivMomentIntegral alpha s (-L) :=
      (negDerivMomentIntegral_eq_mul_momentIntegral hs_pos hdom).symm
    obtain ⟨hj1, hj2, hj3⟩ := negDerivMomentIntegral_tail_split hs_pos ha0 ha1 hL
    have hk_sm1 := secondDerivMomentIntegral_tail_split hs_pos ha0 ha1 hL
    rw [show (s + 1) / Real.Gamma s * momentIntegral alpha s (-L) =
        negDerivMomentIntegral alpha (s + 1) (-L) / Real.Gamma s by rw [← hM_s]; ring,
      show s / Real.Gamma s * momentIntegral alpha (s - 1) (-L) =
        negDerivMomentIntegral alpha s (-L) / Real.Gamma s by rw [← hM_sm1]; ring,
      show (Real.Gamma s)⁻¹ * negDerivMomentIntegral alpha (s - 1) (-L) =
        negDerivMomentIntegral alpha (s - 1) (-L) / Real.Gamma s by ring,
      show -(s + 1) * (s + 2) / Real.Gamma s * momentIntegral alpha s (-L) =
        -(s + 2) * negDerivMomentIntegral alpha (s + 1) (-L) / Real.Gamma s by
        rw [← hM_s]; ring,
      show -s * (s + 1) / Real.Gamma s * momentIntegral alpha (s - 1) (-L) =
        -(s + 1) * negDerivMomentIntegral alpha s (-L) / Real.Gamma s by rw [← hM_sm1]; ring,
      show -s / Real.Gamma s * negDerivMomentIntegral alpha (s - 1) (-L) =
        -s * negDerivMomentIntegral alpha (s - 1) (-L) / Real.Gamma s by ring,
      show (Real.Gamma s)⁻¹ * secondDerivMomentIntegral alpha (s - 1) (-L) =
        secondDerivMomentIntegral alpha (s - 1) (-L) / Real.Gamma s by ring,
      hj1, hj2, hj3, hk_sm1]
    exact jm_centered_scale s (Real.Gamma s) L (L ^ (s - 2)) _ _ _ _ _ hL_pos
      (by rw [show s - 1 = 1 + (s - 2) by ring, Real.rpow_add hL_pos, Real.rpow_one])
      hG_pos.ne'
  refine Tendsto.congr' hev.symm ?_
  have t_A2 : Tendsto A2 atTop (𝓝 (alphaNegDerivVariance alpha)) := by
    have h1 : Tendsto (fun L ↦ effectiveMoment alpha s 0 L * effectiveMoment alpha s 2 L -
        effectiveMoment alpha s 1 L ^ 2) atTop (𝓝 (alphaNegDerivVariance alpha)) := by
      simpa [alphaNegDerivVariance_def, hm0] using (hv0.mul hv2).sub (hv1.pow 2)
    have h2 : Tendsto (fun L ↦ L⁻¹ * (effectiveMoment alpha s 0 L *
        effectiveMoment alpha s 3 L -
        effectiveMoment alpha s 1 L * effectiveMoment alpha s 2 L)) atTop (𝓝 0) := by
      simpa using hL_inv.mul ((hv0.mul hv3).sub (hv1.mul hv2))
    have h3 : Tendsto (fun L ↦ L⁻¹ ^ 2 * (effectiveMoment alpha s 1 L *
        effectiveMoment alpha s 3 L - effectiveMoment alpha s 2 L ^ 2)) atTop (𝓝 0) := by
      simpa using (hL_inv.pow 2).mul ((hv1.mul hv3).sub (hv2.pow 2))
    simpa [A2] using (h1.add h2).add h3
  have t_numP : Tendsto numP atTop (𝓝 (-2 * Real.Gamma s * alphaNegDerivVariance alpha)) := by
    have h0 : Tendsto (fun L ↦ -2 * Real.Gamma s * effectiveMoment alpha s 0 L *
        (effectiveMoment alpha s 0 L * effectiveMoment alpha s 2 L -
          effectiveMoment alpha s 1 L ^ 2)) atTop
        (𝓝 (-2 * Real.Gamma s * alphaNegDerivVariance alpha)) := by
      simpa [alphaNegDerivVariance_def, hm0] using
        ((tendsto_const_nhds.mul hv0).mul ((hv0.mul hv2).sub (hv1.pow 2)))
    have h1 : Tendsto (fun L ↦ L⁻¹ * (Real.Gamma s *
        (-(s + 1) * effectiveMoment alpha s 0 L ^ 2 * effectiveMoment alpha s 3 L +
        3 * (s - 1) * effectiveMoment alpha s 0 L * effectiveMoment alpha s 1 L *
          effectiveMoment alpha s 2 L +
        (4 - 2 * s) * effectiveMoment alpha s 1 L ^ 3))) atTop (𝓝 0) := by
      simpa using hL_inv.mul ((tendsto_const_nhds (x := Real.Gamma s)).mul
        ((((((tendsto_const_nhds (x := -(s + 1))).mul (hv0.pow 2)).mul hv3).add
          ((((tendsto_const_nhds (x := 3 * (s - 1))).mul hv0).mul hv1).mul hv2))).add
          ((tendsto_const_nhds (x := 4 - 2 * s)).mul (hv1.pow 3))))
    have h2 : Tendsto (fun L ↦ L⁻¹ ^ 2 * (Real.Gamma s *
        (-2 * (s + 1) * effectiveMoment alpha s 0 L * effectiveMoment alpha s 1 L *
          effectiveMoment alpha s 3 L +
        (4 * s - 2) * effectiveMoment alpha s 0 L * effectiveMoment alpha s 2 L ^ 2 +
        (4 - 2 * s) * effectiveMoment alpha s 1 L ^ 2 * effectiveMoment alpha s 2 L)))
        atTop (𝓝 0) := by
      simpa using (hL_inv.pow 2).mul ((tendsto_const_nhds (x := Real.Gamma s)).mul
        ((((((tendsto_const_nhds (x := -2 * (s + 1))).mul hv0).mul hv1).mul hv3).add
          (((tendsto_const_nhds (x := 4 * s - 2)).mul hv0).mul (hv2.pow 2))).add
          (((tendsto_const_nhds (x := 4 - 2 * s)).mul (hv1.pow 2)).mul hv2)))
    have h3 : Tendsto (fun L ↦ L⁻¹ ^ 3 * (Real.Gamma s *
        ((s - 1) * effectiveMoment alpha s 0 L * effectiveMoment alpha s 2 L *
          effectiveMoment alpha s 3 L -
        2 * s * effectiveMoment alpha s 1 L ^ 2 * effectiveMoment alpha s 3 L +
        (s + 1) * effectiveMoment alpha s 1 L * effectiveMoment alpha s 2 L ^ 2)))
        atTop (𝓝 0) := by
      simpa using (hL_inv.pow 3).mul ((tendsto_const_nhds (x := Real.Gamma s)).mul
        ((((((tendsto_const_nhds (x := s - 1)).mul hv0).mul hv2).mul hv3).sub
          (((tendsto_const_nhds (x := 2 * s)).mul (hv1.pow 2)).mul hv3)).add
          (((tendsto_const_nhds (x := s + 1)).mul hv1).mul (hv2.pow 2))))
    have h4 : Tendsto (fun L ↦ Real.Gamma s * (L ^ 2 * secondDerivTailRem alpha s L) *
        (effectiveMoment alpha s 0 L + 3 * L⁻¹ * effectiveMoment alpha s 1 L +
          3 * L⁻¹ ^ 2 * effectiveMoment alpha s 2 L + L⁻¹ ^ 3 * effectiveMoment alpha s 3 L) *
        (effectiveMoment alpha s 0 L + 2 * L⁻¹ * effectiveMoment alpha s 1 L +
          L⁻¹ ^ 2 * effectiveMoment alpha s 2 L)) atTop (𝓝 0) := by
      have hp3 := (((hv0.add ((hL_inv.const_mul 3).mul hv1)).add
        (((hL_inv.pow 2).const_mul 3).mul hv2)).add ((hL_inv.pow 3).mul hv3))
      have hp2 := (hv0.add ((hL_inv.const_mul 2).mul hv1)).add ((hL_inv.pow 2).mul hv2)
      simpa using ((((tendsto_const_nhds (x := Real.Gamma s)).mul hdK).mul hp3).mul hp2)
    simpa [numP] using (((h0.add h1).add h2).add h3).sub h4
  have hden_ne : 2 * alphaNegDerivVariance alpha ^ 2 ≠ 0 := by positivity
  refine (t_numP.div ((t_A2.pow 2).const_mul 2) hden_ne).trans_eq ?_
  field_simp [hvar_pos.ne']

/-- Multiplication by $L$ shows that $L^{D/\sigma} R(\alpha, 1, e^L)$ diverges to $-\infty$ as
$L \to +\infty$ for $0 < \alpha \le 1$ and $D/\sigma > 0$. -/
theorem tendsto_rpow_mul_curvature_neg_large_L_atBot {D sigma alpha : ℝ} (ha0 : 0 < alpha)
    (ha1 : alpha ≤ 1) (hDs : 0 < D / sigma) :
    Tendsto (fun L : ℝ ↦ L ^ (D / sigma) *
        alphaThermodynamicCurvature D sigma alpha 1 (Real.exp L) (wOfPhi alpha (-L))) atTop
      atBot := by
  have hlim := tendsto_curvature_neg_large_L (D := D) (sigma := sigma) ha0 ha1 hDs
  have hneg : -(Real.Gamma (D / sigma) / alphaNegDerivVariance alpha) < 0 :=
    neg_neg_iff_pos.mpr (div_pos (Real.Gamma_pos_of_pos hDs)
      (alphaNegDerivVariance_pos ha0 ha1))
  refine (tendsto_id.atTop_mul_neg hneg hlim).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
  dsimp only [id]
  rw [← mul_assoc, show L * L ^ (D / sigma - 1) = L ^ (D / sigma) by
    conv_rhs => rw [show D / sigma = 1 + (D / sigma - 1) by ring, Real.rpow_add hL, Real.rpow_one]]

/-- For any $0 < \alpha \le 1$ and $D/\sigma > 0$, the thermodynamic curvature is strictly negative
at sufficiently low temperature ($\gamma < 0$ with $-\gamma$ large, i.e., large fugacity
$z = e^{-\gamma} > 1$) (`BPT.tex:413`). -/
theorem curvature_neg_neg_gamma {D sigma alpha : ℝ} (ha0 : 0 < alpha) (ha1 : alpha ≤ 1)
    (hDs : 0 < D / sigma) :
    ∃ γ < 0, inPhiDomain alpha γ ∧
      alphaThermodynamicCurvature D sigma alpha 1 (Real.exp (-γ)) (wOfPhi alpha γ) < 0 := by
  have hlim := tendsto_curvature_neg_large_L (D := D) (sigma := sigma) ha0 ha1 hDs
  have hneg : -(Real.Gamma (D / sigma) / alphaNegDerivVariance alpha) < 0 :=
    neg_neg_iff_pos.mpr (div_pos (Real.Gamma_pos_of_pos hDs)
      (alphaNegDerivVariance_pos ha0 ha1))
  obtain ⟨M, hM⟩ := eventually_atTop.mp (hlim.eventually (gt_mem_nhds hneg))
  let L : ℝ := max M 1
  have hL_pos : 0 < L := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hmul : L ^ (D / sigma - 1) *
      alphaThermodynamicCurvature D sigma alpha 1 (Real.exp L) (wOfPhi alpha (-L)) < 0 :=
    hM L (le_max_left _ _)
  have hR : alphaThermodynamicCurvature D sigma alpha 1 (Real.exp L) (wOfPhi alpha (-L)) < 0 :=
    neg_of_mul_neg_right hmul (Real.rpow_pos_of_pos hL_pos _).le
  refine ⟨-L, by linarith, Or.inl ⟨ha0, ha1⟩, ?_⟩
  simpa using hR

end Papers.arxiv_2511_02546
