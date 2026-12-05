module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mario Ayala, Nicolas Dirr, Grigorios A.
   Pavliotis, Johannes Zimmer, "Reversibility, covariance and coarse-graining for Langevin
   dynamics: On the choice of multiplicative noise", arXiv:2511.03347 (v1),
   https://arxiv.org/abs/2511.03347. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Diffusion.Generator
public import Papers.arxiv_2511_03347.Stationarity

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# One-Dimensional $\lambda$-Langevin Reversibility

This module formalizes the motivating one-dimensional Langevin characterization from
Section 1.1 of Ayala, Dirr, Pavliotis, and Zimmer (`arXiv:2511.03347v1`) under standard Lean
axioms:

1. **One-dimensional $\lambda$-Langevin generator**: `langevin1DGenerator` and its
   identification with `ProbabilityTheory.diffusionGenerator`.
2. **Exact integration-by-parts reversibility theorem**: on $C_c^\infty(\mathbb{R})$ with respect
   to the flat Gibbs measure $Z_V^{-1} e^{-V(x)}\,dx$, reversibility holds if and only if
   $(\lambda - 1)\,\sigma'(x) = 0$ everywhere (`isReversibleFor_langevin1DGenerator_iff`).
3. **Klimontovich uniqueness in 1D**: Klimontovich noise ($\lambda = 1$) is reversible for every
   positive $C^2$ volatility (`isReversibleFor_langevin1DGenerator_klimontovich`), whereas any
   $\lambda \neq 1$ (including Itô $\lambda = 0$ and Stratonovich $\lambda = 1/2$) is reversible if
   and only if $\sigma$ is constant (`isReversibleFor_langevin1DGenerator_iff_const_of_ne_one`).

## Main declarations

* `Papers.arxiv_2511_03347.langevin1DGenerator`
* `Papers.arxiv_2511_03347.langevin1DGenerator_eq_diffusionGenerator`
* `Papers.arxiv_2511_03347.isReversibleFor_langevin1DGenerator_iff`
* `Papers.arxiv_2511_03347.isReversibleFor_langevin1DGenerator_klimontovich`
* `Papers.arxiv_2511_03347.isReversibleFor_langevin1DGenerator_iff_const_of_ne_one`

## Source correspondence

Corresponds to `main.tex`, Section 1.1
(`\label{eq:1d_rev_gen_intro}`, `main.tex:100-133`):
`langevin1DGenerator`, `langevin1DGenerator_eq_diffusionGenerator`,
`isReversibleFor_langevin1DGenerator_iff`, `isReversibleFor_langevin1DGenerator_klimontovich`,
`isReversibleFor_langevin1DGenerator_iff_const_of_ne_one`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2511_03347

open MeasureTheory Filter Topology Set ProbabilityTheory
open scoped ContDiff

/-- One-dimensional $\lambda$-Langevin differential generator
$(\mathcal{L}_\lambda f)(x) := \bigl(-\sigma(x)^2 V'(x) + 2\lambda\,\sigma(x)\sigma'(x)\bigr)f'(x)
+ \sigma(x)^2 f''(x)$. -/
noncomputable def langevin1DGenerator (lam : ℝ) (V σ f : ℝ → ℝ) (x : ℝ) : ℝ :=
  (-σ x ^ 2 * deriv V x + 2 * lam * σ x * deriv σ x) * deriv f x + σ x ^ 2 * deriv (deriv f) x

/-- Definitional function equality for `langevin1DGenerator`. -/
theorem langevin1DGenerator_def (lam : ℝ) (V σ f : ℝ → ℝ) :
    langevin1DGenerator lam V σ f = fun x ↦
      (-σ x ^ 2 * deriv V x + 2 * lam * σ x * deriv σ x) * deriv f x +
        σ x ^ 2 * deriv (deriv f) x := by rfl

/-- Pointwise evaluation of `langevin1DGenerator`. -/
@[simp, grind =] theorem langevin1DGenerator_apply (lam : ℝ) (V σ f : ℝ → ℝ) (x : ℝ) :
    langevin1DGenerator lam V σ f x =
      (-σ x ^ 2 * deriv V x + 2 * lam * σ x * deriv σ x) * deriv f x +
        σ x ^ 2 * deriv (deriv f) x := by rfl

/-- Representation of `langevin1DGenerator` via `ProbabilityTheory.diffusionGenerator` with
variance $2\sigma(x)^2$. -/
theorem langevin1DGenerator_eq_diffusionGenerator (lam : ℝ) (V σ f : ℝ → ℝ) :
    langevin1DGenerator lam V σ f =
      diffusionGenerator (fun x ↦ -σ x ^ 2 * deriv V x + 2 * lam * σ x * deriv σ x)
        (fun x ↦ 2 * σ x ^ 2) f := by
  ext x; simp [langevin1DGenerator_apply, diffusionGenerator_apply]

/-- `langevin1DGenerator` annihilates constant observables. -/
@[simp] theorem langevin1DGenerator_const (lam : ℝ) (V σ : ℝ → ℝ) (c : ℝ) :
    langevin1DGenerator lam V σ (fun _ ↦ c) = 0 := by
  rw [langevin1DGenerator_eq_diffusionGenerator, diffusionGenerator_const]

private lemma hasCompactSupport_deriv_real {f : ℝ → ℝ} (hsupp : HasCompactSupport f) :
    HasCompactSupport (deriv f) := by
  refine HasCompactSupport.of_support_subset_isCompact hsupp fun x hx ↦ ?_
  by_contra hnot
  have hzero : f =ᶠ[𝓝 x] 0 := eventuallyEq_iff_exists_mem.mpr
    ⟨(tsupport f)ᶜ, (isClosed_tsupport f).isOpen_compl.mem_nhds hnot,
      fun _ hy ↦ image_eq_zero_of_notMem_tsupport hy⟩
  exact hx (by rw [hzero.deriv_eq]; simp)

private lemma contDiff_two_deriv_of_smooth {g : ℝ → ℝ} (hg : ContDiff ℝ (⊤ : ℕ∞) g) :
    ContDiff ℝ 2 (deriv g) :=
  (hg.of_le (by decide : (2 + 1 : ℕ∞ω) ≤ (⊤ : ℕ∞))).deriv'

private lemma contDiff_one_deriv2_of_smooth {g : ℝ → ℝ} (hg : ContDiff ℝ (⊤ : ℕ∞) g) :
    ContDiff ℝ 1 (deriv (deriv g)) :=
  ((contDiff_two_deriv_of_smooth hg).of_le (by decide : (1 + 1 : ℕ∞ω) ≤ 2)).deriv'

private lemma eq_zero_of_forall_bump_sq_integral_eq_zero {K : ℝ → ℝ} (hK : Continuous K)
    (hzero : ∀ ψ : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ →
      ∫ x, K x * ψ x ^ 2 = 0) (x₀ : ℝ) : K x₀ = 0 := by
  suffices hpos_case : ∀ {F : ℝ → ℝ}, Continuous F →
      (∀ ψ : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ → ∫ x, F x * ψ x ^ 2 = 0) →
      ¬ 0 < F x₀ by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · refine hpos_case (F := fun x ↦ -K x) hK.neg (fun ψ h1 h2 ↦ ?_) (neg_pos.mpr hlt)
      have heq : (fun x ↦ -K x * ψ x ^ 2) = fun x ↦ -(K x * ψ x ^ 2) := funext fun _ ↦ by ring
      rw [heq, integral_neg, hzero ψ h1 h2, neg_zero]
    · exact hpos_case hK hzero hgt
  intro F hF hF0 hFx₀
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp (isOpen_lt continuous_const hF) x₀ hFx₀
  let b : ContDiffBump x₀ := ⟨r / 4, r / 2, by linarith, by linarith⟩
  have hnonneg : ∀ x, 0 ≤ F x * ((b x) * (b x)) := fun x ↦ by
    by_cases hx : x ∈ Metric.closedBall x₀ (r / 2)
    · exact mul_nonneg (hball (Metric.closedBall_subset_ball (by linarith) hx)).le
        (mul_self_nonneg _)
    · rw [← b.tsupport_eq] at hx; simp [image_eq_zero_of_notMem_tsupport hx]
  have hb_supp2 : HasCompactSupport (fun x ↦ b x * b x) := b.hasCompactSupport.mul_left
  have hpos : 0 < ∫ x, F x * (b x * b x) := by
    refine integral_pos_of_integrable_nonneg_ne_zero (hF.mul (b.continuous.mul b.continuous))
      ((hF.mul (b.continuous.mul b.continuous)).integrable_of_hasCompactSupport hb_supp2.mul_left)
      hnonneg (x := x₀) ?_
    have hr4 : 0 ≤ r / 4 := by positivity
    have hb1 : b x₀ = 1 := b.one_of_mem_closedBall (Metric.mem_closedBall_self hr4)
    rw [hb1]; linarith
  have hb0 := hF0 b b.contDiff b.hasCompactSupport
  simp_rw [sq] at hb0
  linarith

/-- Exact integration-by-parts characterization of 1D Langevin reversibility with respect to the
flat Gibbs measure $Z_V^{-1} e^{-V(x)}\,dx$ on $C_c^\infty(\mathbb{R})$: reversibility holds if
and only if $(\lambda - 1)\,\sigma'(x) = 0$ for all $x \in \mathbb{R}$. -/
theorem isReversibleFor_langevin1DGenerator_iff {lam Z_V : ℝ} {V σ : ℝ → ℝ}
    (hZ : 0 < Z_V) (hV : ContDiff ℝ 2 V) (hσ : ContDiff ℝ 2 σ) (hσ_pos : ∀ x, 0 < σ x) :
    IsReversibleFor (langevin1DGenerator lam V σ)
        {f : ℝ → ℝ | ContDiff ℝ (⊤ : ℕ∞) f ∧ HasCompactSupport f}
        (volume.withDensity (fun x ↦ ENNReal.ofReal (Z_V⁻¹ * Real.exp (-V x)))) ↔
      ∀ x : ℝ, (lam - 1) * deriv σ x = 0 := by
  rw [isReversibleFor_iff]
  let w : ℝ → ℝ := fun x ↦ Z_V⁻¹ * Real.exp (-V x)
  have hw_pos : ∀ x, 0 < w x := fun _ ↦ mul_pos (inv_pos.mpr hZ) (Real.exp_pos _)
  have hw_c2 : ContDiff ℝ 2 w := contDiff_const.mul (Real.contDiff_exp.comp hV.neg)
  have hw_meas : Measurable (fun x ↦ ENNReal.ofReal (w x)) :=
    ENNReal.measurable_ofReal.comp hw_c2.continuous.measurable
  have hlt_top : ∀ᵐ x ∂(volume : Measure ℝ), ENNReal.ofReal (w x) < (⊤ : ENNReal) :=
    Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top
  have hderiv_w : ∀ x, HasDerivAt w (-deriv V x * w x) x := fun x ↦ by
    have hdexp := Real.hasDerivAt_exp (-V x) |>.comp x
      (hV.differentiable two_ne_zero x).hasDerivAt.neg
    simpa [w, mul_comm, mul_left_comm, mul_assoc] using hdexp.const_mul Z_V⁻¹
  have hL_cont_supp : ∀ {μ : ℝ} (g : ℝ → ℝ), ContDiff ℝ (⊤ : ℕ∞) g → HasCompactSupport g →
      Continuous (langevin1DGenerator μ V σ g) ∧
        HasCompactSupport (langevin1DGenerator μ V σ g) := fun g hgd hgs ↦ by
    have hsupp1 := hasCompactSupport_deriv_real hgs
    refine ⟨?_, by simp only [langevin1DGenerator_def]; exact
      hsupp1.mul_left.add (hasCompactSupport_deriv_real hsupp1).mul_left⟩
    simp only [langevin1DGenerator_def]
    exact ((((hσ.continuous.pow 2).neg.mul (hV.continuous_deriv (by decide))).add
      ((continuous_const.mul hσ.continuous).mul (hσ.continuous_deriv (by decide)))).mul
      (contDiff_two_deriv_of_smooth hgd).continuous).add
      ((hσ.continuous.pow 2).mul (contDiff_one_deriv2_of_smooth hgd).continuous)
  have hasym : ∀ (f g : ℝ → ℝ),
      ContDiff ℝ (⊤ : ℕ∞) f → HasCompactSupport f →
      ContDiff ℝ (⊤ : ℕ∞) g → HasCompactSupport g →
      (∫ x, f x * langevin1DGenerator lam V σ g x
          ∂volume.withDensity (fun x ↦ ENNReal.ofReal (w x))) -
        (∫ x, g x * langevin1DGenerator lam V σ f x
          ∂volume.withDensity (fun x ↦ ENNReal.ofReal (w x))) =
        ∫ x, 2 * (lam - 1) * w x * σ x * deriv σ x *
          (f x * deriv g x - g x * deriv f x) := by
    intro f g hfd hfs hgd hgs
    have hibp : ∀ (u v : ℝ → ℝ), ContDiff ℝ (⊤ : ℕ∞) u → HasCompactSupport u →
        ContDiff ℝ (⊤ : ℕ∞) v → HasCompactSupport v →
        ∫ x, u x * langevin1DGenerator lam V σ v x
            ∂volume.withDensity (fun x ↦ ENNReal.ofReal (w x)) =
          -(∫ x, w x * σ x ^ 2 * deriv u x * deriv v x) +
            ∫ x, 2 * (lam - 1) * w x * σ x * deriv σ x * u x * deriv v x := by
      intro u v hud hus hvd hvs
      rw [integral_withDensity_eq_integral_toReal_smul hw_meas hlt_top]
      have hdv_supp := hasCompactSupport_deriv_real hvs
      have hdv_c2 := contDiff_two_deriv_of_smooth hvd
      have hdu_c2 := contDiff_two_deriv_of_smooth hud
      have hH_deriv : ∀ x, HasDerivAt (fun y ↦ u y * (w y * σ y ^ 2 * deriv v y))
          (w x * σ x ^ 2 * deriv u x * deriv v x + u x * w x * langevin1DGenerator 1 V σ v x)
          x := fun x ↦ by
        have hdσ2 : HasDerivAt (fun y ↦ σ y ^ 2) (2 * σ x * deriv σ x) x := by
          simpa [two_mul, pow_one, mul_assoc] using
            (hσ.differentiable two_ne_zero x).hasDerivAt.fun_pow 2
        convert (hud.differentiable (by decide) x).hasDerivAt.fun_mul
          (((hderiv_w x).fun_mul hdσ2).fun_mul
            (hdv_c2.differentiable two_ne_zero x).hasDerivAt) using 1
        simp only [langevin1DGenerator_apply]; ring
      have hH_int : Integrable (fun y ↦ u y * (w y * σ y ^ 2 * deriv v y)) volume :=
        (hud.continuous.mul ((hw_c2.continuous.mul (hσ.continuous.pow 2)).mul
          hdv_c2.continuous)).integrable_of_hasCompactSupport (hus.mul_right)
      have hdir_int : Integrable (fun x ↦ w x * σ x ^ 2 * deriv u x * deriv v x) volume :=
        (((hw_c2.continuous.mul (hσ.continuous.pow 2)).mul hdu_c2.continuous).mul
          hdv_c2.continuous).integrable_of_hasCompactSupport (hdv_supp.mul_left)
      have hL1_int : Integrable (fun x ↦ u x * w x * langevin1DGenerator 1 V σ v x) volume :=
        ((hud.continuous.mul hw_c2.continuous).mul
          (hL_cont_supp v hvd hvs).1).integrable_of_hasCompactSupport (hus.mul_right.mul_right)
      have hzero := integral_eq_zero_of_hasDerivAt_of_integrable hH_deriv (hdir_int.add hL1_int)
        hH_int
      rw [integral_add hdir_int hL1_int] at hzero
      have hexcess_int : Integrable
          (fun x ↦ 2 * (lam - 1) * w x * σ x * deriv σ x * u x * deriv v x) volume :=
        (((((continuous_const.mul hw_c2.continuous).mul hσ.continuous).mul
          (hσ.continuous_deriv (by decide))).mul hud.continuous).mul
          hdv_c2.continuous).integrable_of_hasCompactSupport (hdv_supp.mul_left)
      have hsplit : (fun x ↦ (ENNReal.ofReal (w x)).toReal •
          (u x * langevin1DGenerator lam V σ v x)) =
          fun x ↦ u x * w x * langevin1DGenerator 1 V σ v x +
            2 * (lam - 1) * w x * σ x * deriv σ x * u x * deriv v x := funext fun x ↦ by
        rw [ENNReal.toReal_ofReal (hw_pos x).le, smul_eq_mul, langevin1DGenerator_apply,
          langevin1DGenerator_apply]; ring
      rw [hsplit, integral_add hL1_int hexcess_int]; linarith
    rw [hibp f g hfd hfs hgd hgs, hibp g f hgd hgs hfd hfs]
    have hsym_dir : (∫ x, w x * σ x ^ 2 * deriv f x * deriv g x) =
        ∫ x, w x * σ x ^ 2 * deriv g x * deriv f x :=
      integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by ring)
    have hint : ∀ (u v : ℝ → ℝ), ContDiff ℝ (⊤ : ℕ∞) u → ContDiff ℝ (⊤ : ℕ∞) v →
        HasCompactSupport v →
        Integrable (fun x ↦ 2 * (lam - 1) * w x * σ x * deriv σ x * u x * deriv v x) volume :=
      fun u v hud hvd hvs ↦
        (((((continuous_const.mul hw_c2.continuous).mul hσ.continuous).mul
          (hσ.continuous_deriv (by decide))).mul hud.continuous).mul
          (contDiff_two_deriv_of_smooth hvd).continuous).integrable_of_hasCompactSupport
          ((hasCompactSupport_deriv_real hvs).mul_left)
    have hsub_eq : (∫ x, 2 * (lam - 1) * w x * σ x * deriv σ x * f x * deriv g x) -
        (∫ x, 2 * (lam - 1) * w x * σ x * deriv σ x * g x * deriv f x) =
        ∫ x, 2 * (lam - 1) * w x * σ x * deriv σ x * (f x * deriv g x - g x * deriv f x) := by
      rw [← integral_sub (hint f g hfd hgd hgs) (hint g f hgd hfd hfs)]
      exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by ring)
    linarith
  constructor
  · intro hrev x₀
    let K : ℝ → ℝ := fun x ↦ 2 * (lam - 1) * w x * σ x * deriv σ x
    have hK_cont : Continuous K :=
      (((continuous_const.mul hw_c2.continuous).mul hσ.continuous).mul
        (hσ.continuous_deriv (by decide)))
    have hK0 : K x₀ = 0 := by
      refine eq_zero_of_forall_bump_sq_integral_eq_zero (K := K) hK_cont (fun ψ hψd hψs ↦ ?_) x₀
      let f : ℝ → ℝ := fun x ↦ x * ψ x
      have hf_mem : ContDiff ℝ (⊤ : ℕ∞) f ∧ HasCompactSupport f :=
        ⟨contDiff_id.mul hψd, hψs.mul_left⟩
      have hdiff_zero := sub_eq_zero.mpr (hrev.2 f hf_mem ψ ⟨hψd, hψs⟩)
      rw [hasym f ψ hf_mem.1 hf_mem.2 hψd hψs] at hdiff_zero
      have hdf : ∀ x, deriv f x = ψ x + x * deriv ψ x := fun x ↦ by
        have hd : HasDerivAt f (1 * ψ x + x * deriv ψ x) x :=
          (hasDerivAt_id x).fun_mul (hψd.differentiable (by decide) x).hasDerivAt
        simpa [one_mul] using hd.deriv
      have hcongr : (fun x ↦ 2 * (lam - 1) * w x * σ x * deriv σ x *
          (f x * deriv ψ x - ψ x * deriv f x)) = fun x ↦ -(K x * ψ x ^ 2) := funext fun x ↦ by
        rw [hdf x]; simp only [f, K]; ring
      rw [hcongr, integral_neg] at hdiff_zero; linarith
    by_contra hne
    have hnz : 2 * ((lam - 1) * deriv σ x₀) * w x₀ * σ x₀ ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hne) (hw_pos x₀).ne') (hσ_pos x₀).ne'
    exact hnz (by simp only [K] at hK0; linarith)
  · intro hcond
    refine ⟨fun f ⟨hfd, hfs⟩ g ⟨hgd, hgs⟩ ↦ ?_, fun f ⟨hfd, hfs⟩ g ⟨hgd, hgs⟩ ↦ ?_⟩
    · rw [integrable_withDensity_iff hw_meas hlt_top]
      have hcongr : (fun x ↦ f x * langevin1DGenerator lam V σ g x *
          (ENNReal.ofReal (w x)).toReal) =
          fun x ↦ f x * langevin1DGenerator lam V σ g x * w x :=
        funext fun x ↦ by rw [ENNReal.toReal_ofReal (hw_pos x).le]
      rw [hcongr]
      exact ((hfd.continuous.mul (hL_cont_supp g hgd hgs).1).mul
        hw_c2.continuous).integrable_of_hasCompactSupport (hfs.mul_right.mul_right)
    · refine sub_eq_zero.mp ?_
      rw [hasym f g hfd hfs hgd hgs]
      have hzero_fn : (fun x ↦ 2 * (lam - 1) * w x * σ x * deriv σ x *
          (f x * deriv g x - g x * deriv f x)) = 0 := funext fun x ↦ by
        calc 2 * (lam - 1) * w x * σ x * deriv σ x * (f x * deriv g x - g x * deriv f x)
            = 2 * ((lam - 1) * deriv σ x) * w x * σ x * (f x * deriv g x - g x * deriv f x) := by
              ring
          _ = 0 := by rw [hcond x]; ring
      simp [hzero_fn]

/-- Under the Klimontovich noise convention ($\lambda = 1$), the one-dimensional Langevin
generator is reversible on $C_c^\infty(\mathbb{R})$ with respect to the flat Gibbs measure for
every positive $C^2$ volatility $\sigma$. -/
theorem isReversibleFor_langevin1DGenerator_klimontovich {Z_V : ℝ} {V σ : ℝ → ℝ}
    (hZ : 0 < Z_V) (hV : ContDiff ℝ 2 V) (hσ : ContDiff ℝ 2 σ) (hσ_pos : ∀ x, 0 < σ x) :
    IsReversibleFor (langevin1DGenerator 1 V σ)
      {f : ℝ → ℝ | ContDiff ℝ (⊤ : ℕ∞) f ∧ HasCompactSupport f}
      (volume.withDensity (fun x ↦ ENNReal.ofReal (Z_V⁻¹ * Real.exp (-V x)))) :=
  (isReversibleFor_langevin1DGenerator_iff hZ hV hσ hσ_pos).mpr fun _ ↦ by ring

/-- For any non-Klimontovich noise interpretation $\lambda \neq 1$ (in particular Itô $\lambda = 0$
and Stratonovich $\lambda = 1/2$), the one-dimensional Langevin generator is reversible on
$C_c^\infty(\mathbb{R})$ with respect to the flat Gibbs measure if and only if $\sigma$ is
constant. -/
theorem isReversibleFor_langevin1DGenerator_iff_const_of_ne_one {lam Z_V : ℝ}
    (hlam : lam ≠ 1) {V σ : ℝ → ℝ}
    (hZ : 0 < Z_V) (hV : ContDiff ℝ 2 V) (hσ : ContDiff ℝ 2 σ) (hσ_pos : ∀ x, 0 < σ x) :
    IsReversibleFor (langevin1DGenerator lam V σ)
        {f : ℝ → ℝ | ContDiff ℝ (⊤ : ℕ∞) f ∧ HasCompactSupport f}
        (volume.withDensity (fun x ↦ ENNReal.ofReal (Z_V⁻¹ * Real.exp (-V x)))) ↔
      ∀ x y : ℝ, σ x = σ y := by
  rw [isReversibleFor_langevin1DGenerator_iff hZ hV hσ hσ_pos]
  have hne : lam - 1 ≠ 0 := sub_ne_zero.mpr hlam
  refine ⟨fun h x y ↦ is_const_of_deriv_eq_zero (hσ.differentiable two_ne_zero)
    (fun z ↦ (mul_eq_zero.mp (h z)).resolve_left hne) x y, fun hconst x ↦ ?_⟩
  rw [show σ = fun _ ↦ σ 0 from funext fun y ↦ hconst y 0, deriv_const, mul_zero]

end Papers.arxiv_2511_03347
end
