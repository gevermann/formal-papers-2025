module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ganesh Vishnu Avhad, Ananya Lahiri,
   Sudheesh K. Kattumannil, "On testing the class of symmetry using entropy characterization and
   empirical likelihood approach", arXiv:2505.08565, https://arxiv.org/abs/2505.08565. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2505.08565/README.md.
-/

public import PaperLib.Probability.Copula.Measure
public import Papers.arxiv_2505_08565.EntropyCharacterization
public import TauCeti.Probability.Distributions.Uniform.Basic

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Counterexamples for the Symmetry Characterization

Explicit counterexamples and universal refutations for Theorem 1 (`\label{theorem1}`) and
Eq. (12) (`\label{char}`) of Avhad, Lahiri, and Kattumannil (`arXiv:2505.08565`), proved under
standard Lean axioms.

## Main declarations

- `counterexample_theorem1_nonaffine_antitone`: refutes $(i) \implies (ii)$ of Theorem 1 for
  $\phi(x) = e^{-x}$ on $\mathrm{Uniform}(-1, 1)$ with $w \equiv 1$.
- `counterexample_char_converse`: refutes the converse of Eq. (12) via an absolutely continuous,
  finite-mean asymmetric distribution on $[0.01, 1.01]$ with $\Delta_1 = \Delta_2 = 1 / 24$.
- `counterexample_theorem1_converse`: refutes $(ii) \implies (i)$ of Theorem 1 under all
  hypotheses ($w > 0$, strictly antitone $\phi(x) = -x$, $\mathcal{GCRE} = \mathcal{GCE} = -1/24$).
- `theorem1_standing_hypotheses_nonvacuous`: non-vacuity witness for Theorem 1 on
  $\mathrm{Uniform}(-1, 1)$ with $w \equiv 1$ and $\phi(x) = -x$.
- `theorem1_not_iff`, `char_not_iff`: universal-negation refutations of Theorem 1 and
  Eq. (12) under all standing and local hypotheses (see `Papers/arxiv-2505.08565/README.md`,
  `## Refuted Key Results`).
-/

public section

namespace Papers.arxiv_2505_08565

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

/-! ### 1. Counterexample to Theorem 1 $(i) \implies (ii)$ for Non-Affine $\phi$ -/

private lemma hasDerivAt_pow_real (n : ℕ) (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ t ^ n) ((n : ℝ) * x ^ (n - 1)) x :=
  hasDerivAt_pow n x

private lemma hasDerivAt_exp_neg (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Real.exp (-t)) (-Real.exp (-x)) x := by
  refine ((Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_id x).fun_neg).congr_deriv ?_; simp

private lemma uniformMeasure_absolutelyContinuous (a b : ℝ) :
    TauCeti.Probability.uniformMeasure a b ≪ volume := by
  rw [TauCeti.Probability.uniformMeasure_eq_withDensity]
  exact withDensity_absolutelyContinuous _ _

private lemma nullSingletonClass_uniformMeasure (a b : ℝ) :
    NullSingletonClass (TauCeti.Probability.uniformMeasure a b) := by
  refine ⟨fun x ↦ ?_⟩
  rw [TauCeti.Probability.uniformMeasure_apply]
  exact mul_eq_zero_of_right _ (measure_mono_null inter_subset_left Real.volume_singleton)

private lemma isSymmetricAbout_uniformMeasure_neg_one_one :
    IsSymmetricAbout (TauCeti.Probability.uniformMeasure (-1) 1) 0 := by
  have h11 : (-1 : ℝ) < 1 := by norm_num
  have hprob := TauCeti.Probability.isProbabilityMeasure_uniformMeasure h11
  have hna := nullSingletonClass_uniformMeasure (-1) 1
  have hmeas : Measurable (fun x : ℝ ↦ 2 * (0 : ℝ) - x) := measurable_const.sub measurable_id
  have hprob_map : IsProbabilityMeasure
      ((TauCeti.Probability.uniformMeasure (-1) 1).map (fun x : ℝ ↦ 2 * (0 : ℝ) - x)) :=
    (Measure.isProbabilityMeasure_map_iff hmeas.aemeasurable).mpr hprob
  rw [isSymmetricAbout_iff, ← Measure.cdf_eq_iff]; ext x
  have hpre : (fun z : ℝ ↦ 2 * (0 : ℝ) - z) ⁻¹' Iic x = Ici (-x) := by
    ext z; simp only [mem_preimage, mem_Iic, mem_Ici]; constructor <;> intro <;> linarith
  have hcdf_map : cdf ((TauCeti.Probability.uniformMeasure (-1) 1).map
      (fun z : ℝ ↦ 2 * (0 : ℝ) - z)) x =
      survivalFun (TauCeti.Probability.uniformMeasure (-1) 1) (-x) := by
    rw [cdf_eq_real, measureReal_def, Measure.map_apply hmeas measurableSet_Iic, hpre,
      ← measureReal_def, ← measureReal_congr Ioi_ae_eq_Ici, survivalFun_eq_measureReal_Ioi]
  rw [hcdf_map, survivalFun_def, TauCeti.Probability.cdf_uniformMeasure h11 x,
    TauCeti.Probability.cdf_uniformMeasure h11 (-x)]
  split_ifs <;> linarith

private lemma uniform_neg_one_one_condUpper_exp {u : ℝ} (hu : u ∈ Ioo (-1 : ℝ) 1) :
    condUpperDiff (TauCeti.Probability.uniformMeasure (-1) 1) (fun x ↦ Real.exp (-x)) u =
      (u * Real.exp (-u) - Real.exp (-1)) / (1 - u) := by
  have h11 : (-1 : ℝ) < 1 := by norm_num
  have hprob := TauCeti.Probability.isProbabilityMeasure_uniformMeasure h11
  have hset : Ioc (-1 : ℝ) 1 ∩ Ici u = Icc u 1 := by
    ext x; simp only [mem_inter_iff, mem_Ioc, mem_Ici, mem_Icc]
    exact ⟨fun ⟨⟨_, h1⟩, h2⟩ ↦ ⟨h2, h1⟩, fun ⟨h1, h2⟩ ↦ ⟨⟨hu.1.trans_le h1, h2⟩, h1⟩⟩
  rw [condUpperDiff_def, survivalFun_def, TauCeti.Probability.cdf_uniformMeasure h11 u,
    ite_eq_right_iff.mpr fun h ↦ by linarith [hu.1],
    ite_eq_right_iff.mpr fun h ↦ by linarith [hu.2],
    ← integral_indicator measurableSet_Ici, TauCeti.Probability.integral_uniformMeasure h11.le,
    smul_eq_mul, intervalIntegral.integral_of_le h11.le, setIntegral_indicator measurableSet_Ici,
    hset, setIntegral_congr_set Ioc_ae_eq_Icc.symm, ← intervalIntegral.integral_of_le hu.2.le,
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun x : ℝ ↦ -Real.exp (-x) - x * Real.exp (-u))
      (f' := fun x : ℝ ↦ Real.exp (-x) - Real.exp (-u))
      (fun x _ ↦ (((hasDerivAt_exp_neg x).fun_neg).fun_sub
        ((hasDerivAt_id x).mul_const (Real.exp (-u)))).congr_deriv (by simp))
      (((Real.continuous_exp.comp continuous_neg).sub continuous_const).intervalIntegrable u 1)]
  have h1u : 1 - u ≠ 0 := by linarith [hu.2]
  have hsurv : 1 - (u - -1) / (1 - -1) = (1 - u) / 2 := by ring
  rw [hsurv]; field_simp [h1u]; ring

private lemma uniform_neg_one_one_condLower_exp {u : ℝ} (hu : u ∈ Ioo (-1 : ℝ) 1) :
    condLowerDiff (TauCeti.Probability.uniformMeasure (-1) 1) (fun x ↦ Real.exp (-x)) (-u) =
      ((2 - u) * Real.exp u - Real.exp 1) / (1 - u) := by
  have h11 : (-1 : ℝ) < 1 := by norm_num
  have hprob := TauCeti.Probability.isProbabilityMeasure_uniformMeasure h11
  have hset : Ioc (-1 : ℝ) 1 ∩ Iic (-u) = Ioc (-1) (-u) := by
    ext x; simp only [mem_inter_iff, mem_Ioc, mem_Iic]
    exact ⟨fun ⟨⟨h1, _⟩, h2⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨⟨h1, by linarith [hu.1]⟩, h2⟩⟩
  rw [condLowerDiff_def, TauCeti.Probability.cdf_uniformMeasure h11 (-u),
    ite_eq_right_iff.mpr fun h ↦ by linarith [hu.2],
    ite_eq_right_iff.mpr fun h ↦ by linarith [hu.1],
    ← integral_indicator measurableSet_Iic, TauCeti.Probability.integral_uniformMeasure h11.le,
    smul_eq_mul, intervalIntegral.integral_of_le h11.le, setIntegral_indicator measurableSet_Iic,
    hset, (by simp only [neg_neg] :
      (fun x : ℝ ↦ Real.exp (-(-u)) - Real.exp (-x)) = fun x ↦ Real.exp u - Real.exp (-x)),
    ← intervalIntegral.integral_of_le (by linarith [hu.2]),
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun x : ℝ ↦ x * Real.exp u + Real.exp (-x))
      (f' := fun x : ℝ ↦ Real.exp u - Real.exp (-x))
      (fun x _ ↦ (((hasDerivAt_id x).mul_const (Real.exp u)).fun_add
        (hasDerivAt_exp_neg x)).congr_deriv (by rw [one_mul, ← sub_eq_add_neg]))
      ((continuous_const.sub (Real.continuous_exp.comp continuous_neg)).intervalIntegrable
        (-1) (-u))]
  simp only [neg_neg]
  have h1u : 1 - u ≠ 0 := by linarith [hu.2]
  have hcdf : (-u - -1) / (1 - -1) = (1 - u) / 2 := by ring
  rw [hcdf]; field_simp [h1u]; ring

private lemma cosh_ge_one_add_sq_half (x : ℝ) :
    1 + x ^ 2 / 2 ≤ (Real.exp x + Real.exp (-x)) / 2 := by
  let g₁ : ℝ → ℝ := fun t ↦ (Real.exp t - Real.exp (-t)) / 2 - t
  let g : ℝ → ℝ := fun t ↦ (Real.exp t + Real.exp (-t)) / 2 - (1 + t ^ 2 / 2)
  have hg₁_deriv : ∀ t : ℝ, HasDerivAt g₁ ((Real.exp t + Real.exp (-t)) / 2 - 1) t := fun t ↦
    ((((Real.hasDerivAt_exp t).fun_sub (hasDerivAt_exp_neg t)).div_const 2).fun_sub
      (hasDerivAt_id t)).congr_deriv (by ring)
  have hg₁_mono : Monotone g₁ := monotone_of_deriv_nonneg
    (fun t ↦ (hg₁_deriv t).differentiableAt) fun t ↦ by
      rw [(hg₁_deriv t).deriv]
      have hsq : 0 ≤ (Real.exp t - 1) ^ 2 / (2 * Real.exp t) := by positivity
      have heq : (Real.exp t + Real.exp (-t)) / 2 - 1 =
        (Real.exp t - 1) ^ 2 / (2 * Real.exp t) := by
        rw [Real.exp_neg t]; field_simp [(Real.exp_pos t).ne']; ring
      linarith
  have hg_deriv : ∀ t : ℝ, HasDerivAt g (g₁ t) t := fun t ↦
    ((((Real.hasDerivAt_exp t).fun_add (hasDerivAt_exp_neg t)).div_const 2).fun_sub
      ((hasDerivAt_const t 1).fun_add ((hasDerivAt_pow_real 2 t).div_const 2))).congr_deriv
      (by dsimp only [g₁]; simp; ring)
  have hg_nonneg : ∀ t : ℝ, 0 ≤ t → 0 ≤ g t := fun t ht ↦
    (by simp [g] : g 0 = 0) ▸ monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun s _ ↦ (hg_deriv s).continuousAt.continuousWithinAt)
      (fun s _ ↦ (hg_deriv s).differentiableAt.differentiableWithinAt)
      (fun s hs ↦ by
        rw [interior_Ici] at hs; rw [(hg_deriv s).deriv]
        exact (by simp [g₁] : g₁ 0 = 0) ▸ hg₁_mono (mem_Ioi.mp hs).le)
      (le_refl 0) ht ht
  rcases le_total 0 x with hx | hx
  · have hgx := hg_nonneg x hx; dsimp only [g] at hgx; linarith
  · have hgx := hg_nonneg (-x) (neg_nonneg.mpr hx)
    dsimp only [g] at hgx; rw [neg_neg, neg_sq] at hgx; linarith

private lemma uniform_exp_diff_lower_bound {u : ℝ} (hu : u ∈ Ioo (-1 : ℝ) 1) :
    2 * (1 + (1 + u + u ^ 2) / 6) - (Real.exp u + Real.exp (-u)) ≤
      condUpperDiff (TauCeti.Probability.uniformMeasure (-1) 1) (fun x ↦ Real.exp (-x)) u -
        condLowerDiff (TauCeti.Probability.uniformMeasure (-1) 1)
          (fun x ↦ Real.exp (-x)) (-u) := by
  rw [uniform_neg_one_one_condUpper_exp hu, uniform_neg_one_one_condLower_exp hu]
  have h1u : 0 < 1 - u := by linarith [hu.2]
  have hrew : (u * Real.exp (-u) - Real.exp (-1)) / (1 - u) -
      ((2 - u) * Real.exp u - Real.exp 1) / (1 - u) =
      ((Real.exp 1 - Real.exp u) + (Real.exp (-u) - Real.exp (-1))) / (1 - u) -
        (Real.exp u + Real.exp (-u)) := by field_simp [h1u.ne']; ring
  have hint_exp := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun x : ℝ ↦ Real.exp x - Real.exp (-x)) (f' := fun x : ℝ ↦ Real.exp x + Real.exp (-x))
    (fun x _ ↦ ((Real.hasDerivAt_exp x).fun_sub (hasDerivAt_exp_neg x)).congr_deriv (by ring))
    ((by fun_prop : Continuous fun x : ℝ ↦ Real.exp x + Real.exp (-x)).intervalIntegrable u 1)
  have hint_poly := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun x : ℝ ↦ 2 * x + x ^ 3 / 3) (f' := fun x : ℝ ↦ 2 * (1 + x ^ 2 / 2))
    (fun x _ ↦ (((hasDerivAt_id x).const_mul 2).fun_add
      ((hasDerivAt_pow_real 3 x).div_const 3)).congr_deriv (by norm_num; ring))
    ((by fun_prop : Continuous fun x : ℝ ↦ 2 * (1 + x ^ 2 / 2)).intervalIntegrable u 1)
  have hmono := intervalIntegral.integral_mono_on (μ := volume) hu.2.le
    ((by fun_prop : Continuous fun x : ℝ ↦ 2 * (1 + x ^ 2 / 2)).intervalIntegrable u 1)
    ((by fun_prop : Continuous fun x : ℝ ↦ Real.exp x + Real.exp (-x)).intervalIntegrable u 1)
    fun x _ ↦ by linarith [cosh_ge_one_add_sq_half x]
  rw [hint_poly, hint_exp] at hmono
  have hdiv := div_le_div_of_nonneg_right hmono h1u.le
  have hpoly_eq : (2 * 1 + 1 ^ 3 / 3 - (2 * u + u ^ 3 / 3)) / (1 - u) =
      2 * (1 + (1 + u + u ^ 2) / 6) := by field_simp [h1u.ne']; ring
  have hexp_eq : (Real.exp 1 - Real.exp (-1) - (Real.exp u - Real.exp (-u))) / (1 - u) =
      ((Real.exp 1 - Real.exp u) + (Real.exp (-u) - Real.exp (-1))) / (1 - u) := by ring
  rw [hpoly_eq, hexp_eq] at hdiv; rw [hrew]; linarith

private lemma integrableOn_uniform_condUpperDiff {φ : ℝ → ℝ}
    (haesm : AEStronglyMeasurable
      (condUpperDiff (TauCeti.Probability.uniformMeasure (-1) 1) φ) (volume.restrict (Ioo (-1) 1)))
    (C : ℝ) (hC : ∀ x ∈ Ioc (-1 : ℝ) 1, ∀ u ∈ Ioo (-1 : ℝ) 1, |φ x - φ u| ≤ C) :
    IntegrableOn (condUpperDiff (TauCeti.Probability.uniformMeasure (-1) 1) φ) (Ioo (-1) 1) := by
  have h11 : (-1 : ℝ) < 1 := by norm_num
  let μ := TauCeti.Probability.uniformMeasure (-1) 1
  have hprob := TauCeti.Probability.isProbabilityMeasure_uniformMeasure h11
  have hna : NullSingletonClass μ := nullSingletonClass_uniformMeasure (-1) 1
  refine IntegrableOn.of_bound measure_Ioo_lt_top haesm C
    ((ae_restrict_iff' measurableSet_Ioo).mpr (Eventually.of_forall fun u hu ↦ ?_))
  rw [condUpperDiff_def, Real.norm_eq_abs, abs_mul]
  have hsurv_pos : 0 < survivalFun μ u := by
    dsimp only [μ]; rw [survivalFun_def, TauCeti.Probability.cdf_uniformMeasure h11 u,
      ite_eq_right_iff.mpr fun h ↦ by linarith [hu.1],
      ite_eq_right_iff.mpr fun h ↦ by linarith [hu.2]]; linarith [hu.2]
  have hb : ‖∫ x in Ici u, (φ x - φ u) ∂μ‖ ≤ C * μ.real (Ici u) := by
    refine norm_setIntegral_le_of_norm_le_const_ae (measure_lt_top μ _) ?_
    filter_upwards [ae_restrict_of_ae
      (TauCeti.Probability.ae_mem_Ioc_uniformMeasure (a := -1) (b := 1))] with x hx
    rw [Real.norm_eq_abs]; exact hC x hx u hu
  rw [Real.norm_eq_abs, ← measureReal_congr Ioi_ae_eq_Ici,
    ← survivalFun_eq_measureReal_Ioi] at hb
  rw [abs_of_pos (inv_pos.mpr hsurv_pos)]
  calc (survivalFun μ u)⁻¹ * |∫ x in Ici u, (φ x - φ u) ∂μ|
        ≤ (survivalFun μ u)⁻¹ * (C * survivalFun μ u) := by gcongr
    _ = C := by field_simp [hsurv_pos.ne']

private lemma integrableOn_uniform_cond_exp :
    IntegrableOn (condUpperDiff (TauCeti.Probability.uniformMeasure (-1) 1)
      (fun x ↦ Real.exp (-x))) (Ioo (-1) 1) ∧
    IntegrableOn (fun u : ℝ ↦ condLowerDiff (TauCeti.Probability.uniformMeasure (-1) 1)
      (fun x ↦ Real.exp (-x)) (-u)) (Ioo (-1) 1) := by
  have h11 : (-1 : ℝ) < 1 := by norm_num
  let μ := TauCeti.Probability.uniformMeasure (-1) 1
  have hprob := TauCeti.Probability.isProbabilityMeasure_uniformMeasure h11
  have hna := nullSingletonClass_uniformMeasure (-1) 1
  have hcu : ContinuousOn (fun u : ℝ ↦ (u * Real.exp (-u) - Real.exp (-1)) / (1 - u))
      (Ioo (-1) 1) := ContinuousOn.div (by fun_prop)
    (continuous_const.sub continuous_id).continuousOn fun _ hu ↦ by linarith [hu.2]
  have hcl : ContinuousOn (fun u : ℝ ↦ ((2 - u) * Real.exp u - Real.exp 1) / (1 - u))
      (Ioo (-1) 1) := ContinuousOn.div (by fun_prop)
    (continuous_const.sub continuous_id).continuousOn fun _ hu ↦ by linarith [hu.2]
  refine ⟨integrableOn_uniform_condUpperDiff
      ((hcu.aestronglyMeasurable measurableSet_Ioo).congr ((ae_restrict_iff' measurableSet_Ioo).mpr
        (Eventually.of_forall fun _ hu ↦ (uniform_neg_one_one_condUpper_exp hu).symm)))
      (2 * Real.exp 1) (fun x hx u hu ↦ by
        have h1 : Real.exp (-x) ≤ Real.exp 1 := Real.exp_le_exp.mpr (by linarith [hx.1])
        have h2 : Real.exp (-u) ≤ Real.exp 1 := Real.exp_le_exp.mpr (by linarith [hu.1])
        exact abs_le.mpr ⟨by linarith [Real.exp_pos (-x)], by linarith [Real.exp_pos (-u)]⟩),
    IntegrableOn.of_bound measure_Ioo_lt_top
      ((hcl.aestronglyMeasurable measurableSet_Ioo).congr ((ae_restrict_iff' measurableSet_Ioo).mpr
        (Eventually.of_forall fun _ hu ↦ (uniform_neg_one_one_condLower_exp hu).symm)))
      (2 * Real.exp 1) ((ae_restrict_iff' measurableSet_Ioo).mpr
        (Eventually.of_forall fun u hu ↦ ?_))⟩
  rw [condLowerDiff_def, Real.norm_eq_abs, abs_mul]
  have hcdf_pos : 0 < cdf μ (-u) := by
    dsimp only [μ]; rw [TauCeti.Probability.cdf_uniformMeasure h11 (-u),
      ite_eq_right_iff.mpr fun h ↦ by linarith [hu.2],
      ite_eq_right_iff.mpr fun h ↦ by linarith [hu.1]]; linarith [hu.2]
  have hb : ‖∫ x in Iic (-u), (Real.exp (-(-u)) - Real.exp (-x)) ∂μ‖ ≤
      (2 * Real.exp 1) * μ.real (Iic (-u)) := by
    refine norm_setIntegral_le_of_norm_le_const_ae (measure_lt_top μ _) ?_
    filter_upwards [ae_restrict_of_ae
      (TauCeti.Probability.ae_mem_Ioc_uniformMeasure (a := -1) (b := 1))] with x hx
    have h1 : Real.exp (-(-u)) ≤ Real.exp 1 := Real.exp_le_exp.mpr (by linarith [hu.2])
    have h2 : Real.exp (-x) ≤ Real.exp 1 := Real.exp_le_exp.mpr (by linarith [hx.1])
    rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith [Real.exp_pos (-(-u)),
      Real.exp_pos (-x)]
  rw [Real.norm_eq_abs, ← cdf_eq_real] at hb
  rw [abs_of_pos (inv_pos.mpr hcdf_pos)]
  calc (cdf μ (-u))⁻¹ * |∫ x in Iic (-u), (Real.exp (-(-u)) - Real.exp (-x)) ∂μ|
        ≤ (cdf μ (-u))⁻¹ * ((2 * Real.exp 1) * cdf μ (-u)) := by gcongr
    _ = 2 * Real.exp 1 := by field_simp [hcdf_pos.ne']

/-- Counterexample to Theorem 1 (`\label{theorem1}`, lines 84–86) for non-affine antitone $\phi$:
on $X \sim \mathrm{Uniform}(-1, 1)$ with $w \equiv 1$ and $\phi(x) = e^{-x}$ (strictly antitone,
hence satisfying $\phi(x) \ge \phi(u)$ for $x < u$ and $\phi(x) \le \phi(u)$ for $x > u$),
all standing and integrability hypotheses hold while $\mathcal{GCRE}(X) \ne \mathcal{GCE}(X)$. -/
theorem counterexample_theorem1_nonaffine_antitone :
    let μ := TauCeti.Probability.uniformMeasure (-1) 1
    let w : ℝ → ℝ := fun _ ↦ 1
    let φ : ℝ → ℝ := fun x ↦ Real.exp (-x)
    IsProbabilityMeasure μ ∧ μ ≪ volume ∧ NullSingletonClass μ ∧ Integrable id μ ∧
      IsSymmetricMeasure μ ∧ (∀ u : ℝ, 0 < w u) ∧ StrictAnti φ ∧
      Integrable (fun u ↦ w u * condUpperDiff μ φ u) μ ∧
      Integrable (fun u ↦ w u * condLowerDiff μ φ u) μ ∧
      genCumulResidualEntropy μ w φ ≠ genCumulEntropy μ w φ := by
  intro μ w φ
  have h11 : (-1 : ℝ) < 1 := by norm_num
  have hint_id : Integrable id μ := TauCeti.Probability.integrable_uniformMeasure
    (continuousOn_id.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
  obtain ⟨hint_u_ioo, hint_l_ioo⟩ := integrableOn_uniform_cond_exp
  have hint_u : Integrable (fun u ↦ w u * condUpperDiff μ φ u) μ := by
    simpa [w] using TauCeti.Probability.integrable_uniformMeasure
      (hint_u_ioo.congr_set_ae Ioo_ae_eq_Ioc.symm)
  have hint_l : Integrable (fun u ↦ w u * condLowerDiff μ φ u) μ := by
    have hpre : (fun x : ℝ ↦ -x) ⁻¹' Ioo (-1 : ℝ) 1 = Ioo (-1) 1 := by
      ext x; simp only [mem_preimage, mem_Ioo]; constructor <;> intro <;> constructor <;> linarith
    have hmp : MeasurePreserving (fun x : ℝ ↦ -x)
        (volume.restrict (Ioo (-1 : ℝ) 1)) (volume.restrict (Ioo (-1 : ℝ) 1)) := by
      convert (Measure.measurePreserving_neg (volume : Measure ℝ)).restrict_preimage
        measurableSet_Ioo; exact hpre.symm
    simpa [w] using TauCeti.Probability.integrable_uniformMeasure
      (IntegrableOn.congr_set_ae
        ((hmp.integrable_comp_emb (MeasurableEquiv.neg ℝ).measurableEmbedding).mp hint_l_ioo)
        Ioo_ae_eq_Ioc.symm)
  refine ⟨TauCeti.Probability.isProbabilityMeasure_uniformMeasure h11,
    uniformMeasure_absolutelyContinuous (-1) 1, nullSingletonClass_uniformMeasure (-1) 1,
    hint_id, isSymmetricMeasure_iff.mpr ⟨0, isSymmetricAbout_uniformMeasure_neg_one_one⟩,
    fun _ ↦ zero_lt_one, fun _ _ hxy ↦ Real.exp_lt_exp.mpr (neg_lt_neg hxy),
    hint_u, hint_l, ?_⟩
  let lb : ℝ → ℝ := fun u ↦ 2 * (1 + (1 + u + u ^ 2) / 6) - (Real.exp u + Real.exp (-u))
  have hlb_cont : Continuous lb :=
    (by fun_prop : Continuous fun u : ℝ ↦ 2 * (1 + (1 + u + u ^ 2) / 6)).sub
      (Real.continuous_exp.add (Real.continuous_exp.comp continuous_neg))
  have hlb_val := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun u : ℝ ↦ 2 * u + u / 3 + u ^ 2 / 6 + u ^ 3 / 9 - (Real.exp u - Real.exp (-u)))
    (f' := lb) (fun u _ ↦ by
      have h1 := hasDerivAt_id u
      have hp := (((h1.const_mul 2).fun_add (h1.div_const 3)).fun_add
        ((hasDerivAt_pow_real 2 u).div_const 6)).fun_add ((hasDerivAt_pow_real 3 u).div_const 9)
      refine (hp.fun_sub ((Real.hasDerivAt_exp u).fun_sub (hasDerivAt_exp_neg u))).congr_deriv ?_
      dsimp only [lb]; norm_num; ring) (hlb_cont.intervalIntegrable (-1) 1)
  have hlb_pos : 0 < 44 / 9 - 2 * (Real.exp 1 - Real.exp (-1)) := by
    have hexp1 : Real.exp 1 < 11 / 4 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have hexp_neg1 : 4 / 11 < Real.exp (-1) := by
      rw [Real.exp_neg, ← one_div]; simpa using one_div_lt_one_div_of_lt (Real.exp_pos 1) hexp1
    linarith
  have hmono : ∫ u in (-1 : ℝ)..1, lb u ≤
      ∫ u in (-1 : ℝ)..1, (condUpperDiff μ φ u - condLowerDiff μ φ (-u)) := by
    rw [intervalIntegral.integral_of_le h11.le, intervalIntegral.integral_of_le h11.le,
      ← setIntegral_congr_set Ioo_ae_eq_Ioc, ← setIntegral_congr_set Ioo_ae_eq_Ioc]
    exact setIntegral_mono_on (hlb_cont.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
      (hint_u_ioo.sub hint_l_ioo) measurableSet_Ioo fun u hu ↦ uniform_exp_diff_lower_bound hu
  have hpos_int : 0 < ∫ u in (-1 : ℝ)..1, (condUpperDiff μ φ u - condLowerDiff μ φ (-u)) := by
    have hlb_eq : ∫ u in (-1 : ℝ)..1, lb u = 44 / 9 - 2 * (Real.exp 1 - Real.exp (-1)) := by
      rw [hlb_val]; simp only [neg_neg]; ring
    linarith
  rw [genCumulResidualEntropy_def, genCumulEntropy_def]; dsimp only [w]; simp_rw [one_mul]
  rw [TauCeti.Probability.integral_uniformMeasure h11.le,
    TauCeti.Probability.integral_uniformMeasure h11.le, smul_eq_mul, smul_eq_mul,
    ← (by simp : ∫ u in (-1 : ℝ)..1, condLowerDiff μ φ (-u) =
      ∫ u in (-1 : ℝ)..1, condLowerDiff μ φ u)]
  intro heq
  have heq' : ∫ u in (-1 : ℝ)..1, condUpperDiff μ φ u =
      ∫ u in (-1 : ℝ)..1, condLowerDiff μ φ (-u) :=
    mul_left_cancel₀ (by norm_num : (1 - (-1 : ℝ))⁻¹ ≠ 0) heq
  rw [intervalIntegral.integral_sub
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le h11.le).mpr hint_u_ioo)
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le h11.le).mpr hint_l_ioo),
    heq', sub_self] at hpos_int
  exact lt_irrefl 0 hpos_int

/-! ### 2. Counterexamples to the Converses of Eq. (12) and Theorem 1 -/

private noncomputable def counterexampleQuantile (u : ℝ) : ℝ :=
  u + (1 / 100 : ℝ) * (70 * u ^ 4 - 140 * u ^ 3 + 90 * u ^ 2 - 20 * u + 1)

private noncomputable def counterexampleFQ (t : ℝ) : ℝ :=
  t ^ 2 / 2 + (1 / 100 : ℝ) * (14 * t ^ 5 - 35 * t ^ 4 + 30 * t ^ 3 - 10 * t ^ 2 + t)

private lemma continuous_counterexampleQuantile : Continuous counterexampleQuantile := by
  unfold counterexampleQuantile; fun_prop

private lemma continuous_counterexampleFQ : Continuous counterexampleFQ := by
  unfold counterexampleFQ; fun_prop

private lemma measurable_counterexampleQuantile : Measurable counterexampleQuantile :=
  continuous_counterexampleQuantile.measurable

private lemma hasDerivAt_counterexampleFQ (t : ℝ) :
    HasDerivAt counterexampleFQ (counterexampleQuantile t) t := by
  unfold counterexampleFQ counterexampleQuantile
  have hpoly := (((((hasDerivAt_pow_real 5 t).const_mul 14).fun_sub
    ((hasDerivAt_pow_real 4 t).const_mul 35)).fun_add
    ((hasDerivAt_pow_real 3 t).const_mul 30)).fun_sub
    ((hasDerivAt_pow_real 2 t).const_mul 10)).fun_add (hasDerivAt_id t)
  refine (((hasDerivAt_pow_real 2 t).div_const 2).fun_add
    (hpoly.const_mul (1 / 100 : ℝ))).congr_deriv ?_; norm_num; ring

private noncomputable def counterexampleQDeriv (u : ℝ) : ℝ :=
  1 + (1 / 100 : ℝ) * (280 * u ^ 3 - 420 * u ^ 2 + 180 * u - 20)

private lemma hasDerivAt_counterexampleQuantile (u : ℝ) :
    HasDerivAt counterexampleQuantile (counterexampleQDeriv u) u := by
  unfold counterexampleQuantile
  have hpoly := ((((hasDerivAt_pow_real 4 u).const_mul 70).fun_sub
    ((hasDerivAt_pow_real 3 u).const_mul 140)).fun_add
    ((hasDerivAt_pow_real 2 u).const_mul 90)).fun_sub ((hasDerivAt_id u).const_mul 20)
  refine ((hasDerivAt_id u).fun_add
    ((hpoly.add_const 1).const_mul (1 / 100 : ℝ))).congr_deriv ?_
  simp only [counterexampleQDeriv]; norm_num; ring

private lemma four_fifths_le_counterexampleQDeriv {u : ℝ} (hu : 0 ≤ u) :
    (4 / 5 : ℝ) ≤ counterexampleQDeriv u := by
  have h1 : 0 ≤ (14 / 5 : ℝ) * (u * (u - 3 / 4) ^ 2) + (9 / 40 : ℝ) * u := by positivity
  have h2 : counterexampleQDeriv u =
      4 / 5 + ((14 / 5 : ℝ) * (u * (u - 3 / 4) ^ 2) + (9 / 40 : ℝ) * u) := by
    simp only [counterexampleQDeriv]; ring
  linarith

private lemma hasDerivAt_mul_pow (c : ℝ) (n : ℕ) (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ c * t ^ n) (c * ((n : ℝ) * x ^ (n - 1))) x :=
  (hasDerivAt_pow n x).const_mul c

private lemma hasDerivAt_pow_div (n : ℕ) (c x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ t ^ n / c) ((n : ℝ) * x ^ (n - 1) / c) x :=
  (hasDerivAt_pow n x).div_const c

private lemma strictMonoOn_counterexampleQuantile :
    StrictMonoOn counterexampleQuantile (Icc 0 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc 0 1)
    continuous_counterexampleQuantile.continuousOn fun u hu ↦ ?_
  rw [interior_Icc] at hu; rw [(hasDerivAt_counterexampleQuantile u).deriv]
  linarith [four_fifths_le_counterexampleQDeriv hu.1.le]

private lemma counterexampleQuantile_map_absolutelyContinuous :
    ProbabilityTheory.unitUniformMeasure.map counterexampleQuantile ≪ volume := by
  let ν := ProbabilityTheory.unitUniformMeasure.map counterexampleQuantile
  have hQ_meas := measurable_counterexampleQuantile
  have hprob : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff hQ_meas.aemeasurable).mpr inferInstance
  have hmvt : ∀ {s t : ℝ}, 0 ≤ s → s ≤ t →
      t - s ≤ (5 / 4 : ℝ) * (counterexampleQuantile t - counterexampleQuantile s) := by
    intro s t hs hst; rcases eq_or_lt_of_le hst with rfl | hlt
    · simp
    · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope counterexampleQuantile
        counterexampleQDeriv hlt continuous_counterexampleQuantile.continuousOn
        fun u _ ↦ hasDerivAt_counterexampleQuantile u
      have hc_ge : (4 / 5 : ℝ) ≤ (counterexampleQuantile t - counterexampleQuantile s) / (t - s) :=
        hslope ▸ four_fifths_le_counterexampleQDeriv (hs.trans hc.1.le)
      rw [le_div_iff₀ (sub_pos.mpr hlt)] at hc_ge; linarith
  have hcdf_lip : ∀ {x y : ℝ}, x ≤ y → cdf ν y - cdf ν x ≤ (5 / 4 : ℝ) * (y - x) := by
    intro x y hxy; let S : Set ℝ := counterexampleQuantile ⁻¹' Ioc x y ∩ Icc 0 1
    have hS_vol : volume S ≤ ENNReal.ofReal ((5 / 4 : ℝ) * (y - x)) := by
      rcases Set.eq_empty_or_nonempty S with hS_emp | hS_ne
      · simp [hS_emp]
      · have hdiff : sSup S - sInf S ≤ (5 / 4 : ℝ) * (y - x) := by
          have h1 : ∀ a ∈ S, sSup S - (5 / 4 : ℝ) * (y - x) ≤ a := fun a ha ↦
            sub_le_iff_le_add'.mpr (csSup_le hS_ne fun b hb ↦ by
              rcases le_total a b with hab | _
              · have hmv := hmvt ha.2.1 hab; linarith [ha.1.1, ha.1.2, hb.1.1, hb.1.2]
              · linarith [mul_nonneg (by norm_num : (0 : ℝ) ≤ 5 / 4) (sub_nonneg.mpr hxy)])
          linarith [le_csInf hS_ne h1]
        calc volume S ≤ volume (Icc (sInf S) (sSup S)) :=
              measure_mono fun t ht ↦ ⟨csInf_le ⟨0, fun _ h ↦ h.2.1⟩ ht,
                le_csSup ⟨1, fun _ h ↦ h.2.2⟩ ht⟩
          _ ≤ ENNReal.ofReal ((5 / 4 : ℝ) * (y - x)) := by
              rw [Real.volume_Icc]; exact ENNReal.ofReal_le_ofReal hdiff
    have hmeas_eq : volume S = ENNReal.ofReal (cdf ν y - cdf ν x) := by
      rw [← StieltjesFunction.measure_Ioc (cdf ν) x y, measure_cdf ν]
      dsimp only [ν]; rw [Measure.map_apply hQ_meas measurableSet_Ioc,
        ProbabilityTheory.unitUniformMeasure_def,
          Measure.restrict_apply (hQ_meas measurableSet_Ioc)]
    rw [hmeas_eq] at hS_vol; exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hS_vol
  let c : ℝ≥0 := ⟨5 / 4, by norm_num⟩
  let g_st : StieltjesFunction ℝ :=
    { toFun := fun x ↦ (5 / 4 : ℝ) * x - cdf ν x
      mono' := fun x y hxy ↦ by linarith [hcdf_lip hxy]
      right_continuous' := fun x ↦
        (continuous_const.mul continuous_id).continuousWithinAt.sub ((cdf ν).right_continuous x) }
  have hsum : cdf ν + g_st = c • StieltjesFunction.id := by
    ext x; change cdf ν x + ((5 / 4 : ℝ) * x - cdf ν x) = (5 / 4 : ℝ) * x; ring
  have hle : ν ≤ (c : ℝ≥0∞) • (volume : Measure ℝ) := by
    rw [Measure.coe_nnreal_smul, ← measure_cdf ν, Real.volume_eq_stieltjes_id,
      ← StieltjesFunction.measure_smul, ← hsum, StieltjesFunction.measure_add]
    exact Measure.le_iff.mpr fun s _ ↦ by rw [add_apply]; exact le_self_add
  exact Measure.absolutelyContinuous_of_le_smul hle

private lemma cdf_map_counterexampleQuantile {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    cdf (ProbabilityTheory.unitUniformMeasure.map counterexampleQuantile)
      (counterexampleQuantile u) = u := by
  have hmeas := measurable_counterexampleQuantile
  have hpre : counterexampleQuantile ⁻¹' Iic (counterexampleQuantile u) ∩ Icc 0 1 = Icc 0 u := by
    ext s; simp only [mem_inter_iff, mem_preimage, mem_Iic, mem_Icc]
    exact ⟨fun ⟨hQs, hs0, hs1⟩ ↦
        ⟨hs0, (strictMonoOn_counterexampleQuantile.le_iff_le ⟨hs0, hs1⟩ hu).mp hQs⟩,
      fun ⟨hs0, hsu⟩ ↦
        ⟨(strictMonoOn_counterexampleQuantile.le_iff_le ⟨hs0, hsu.trans hu.2⟩ hu).mpr hsu,
          hs0, hsu.trans hu.2⟩⟩
  rw [cdf_eq_real, measureReal_def, Measure.map_apply hmeas measurableSet_Iic,
    ProbabilityTheory.unitUniformMeasure_def, Measure.restrict_apply (hmeas measurableSet_Iic),
    hpre, Real.volume_Icc, sub_zero, ENNReal.toReal_ofReal hu.1]

private lemma setIntegral_map_counterexampleQuantile {s : Set ℝ} (hs : MeasurableSet s)
    {f : ℝ → ℝ} (hf : StronglyMeasurable f) :
    ∫ x in s, f x ∂(ProbabilityTheory.unitUniformMeasure.map counterexampleQuantile) =
      ∫ t in Ioc (0 : ℝ) 1 ∩ counterexampleQuantile ⁻¹' s, f (counterexampleQuantile t) := by
  rw [← integral_indicator hs,
    integral_map_of_stronglyMeasurable measurable_counterexampleQuantile (hf.indicator hs),
    ProbabilityTheory.integral_unitUniformMeasure, intervalIntegral.integral_of_le zero_le_one]
  exact setIntegral_indicator (measurable_counterexampleQuantile hs)

private lemma counterexample_char_converse_props :
    let ν := ProbabilityTheory.unitUniformMeasure.map counterexampleQuantile
    IsProbabilityMeasure ν ∧ NullSingletonClass ν ∧ Integrable id ν ∧
      ¬ IsSymmetricMeasure ν ∧ departureDelta1 ν = 1 / 24 ∧ departureDelta2 ν = 1 / 24 := by
  let ν := ProbabilityTheory.unitUniformMeasure.map counterexampleQuantile
  have hQ_meas := measurable_counterexampleQuantile
  have hQ_cont := continuous_counterexampleQuantile
  have hprob : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff hQ_meas.aemeasurable).mpr inferInstance
  have hnoatom : NullSingletonClass ν := ⟨fun y ↦ by
    rw [Measure.map_apply hQ_meas (measurableSet_singleton y),
      ProbabilityTheory.unitUniformMeasure_def,
      Measure.restrict_apply (hQ_meas (measurableSet_singleton y))]
    have hsub : (counterexampleQuantile ⁻¹' {y} ∩ Icc 0 1).Subsingleton := fun a ha b hb ↦
      strictMonoOn_counterexampleQuantile.injOn ha.2 hb.2 (ha.1.trans hb.1.symm)
    exact hsub.measure_zero volume⟩
  have hint_id : Integrable id ν :=
    (integrable_map_measure aestronglyMeasurable_id hQ_meas.aemeasurable).mpr
      (by rw [ProbabilityTheory.unitUniformMeasure_def]; exact hQ_cont.integrableOn_Icc)
  have hnot_sym : ¬ IsSymmetricMeasure ν := by
    rw [isSymmetricMeasure_iff]; rintro ⟨u₀, hsym₀⟩
    have hhalf : cdf ν u₀ = 1 / 2 := cdf_center_eq_half hsym₀
    have hu₀_eq : u₀ = counterexampleQuantile (1 / 2) := by
      rcases lt_trichotomy u₀ (counterexampleQuantile (1 / 2)) with hlt | rfl | hgt
      · exfalso; by_cases hu0 : u₀ < counterexampleQuantile 0
        · have hemp : counterexampleQuantile ⁻¹' Iic u₀ ∩ Icc 0 1 = ∅ :=
            eq_empty_of_forall_notMem fun s ⟨hQs, hs⟩ ↦ by
              have h1 : counterexampleQuantile s ≤ u₀ := hQs
              linarith [strictMonoOn_counterexampleQuantile.monotoneOn
                ⟨le_rfl, zero_le_one⟩ hs hs.1]
          dsimp only [ν] at hhalf
          rw [cdf_eq_real, measureReal_def, Measure.map_apply hQ_meas measurableSet_Iic,
            ProbabilityTheory.unitUniformMeasure_def,
            Measure.restrict_apply (hQ_meas measurableSet_Iic), hemp] at hhalf
          simp at hhalf
        · push Not at hu0
          obtain ⟨s, hs, rfl⟩ := intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1 / 2)
            hQ_cont.continuousOn ⟨hu0, hlt.le⟩
          have hs_lt : s < 1 / 2 := lt_of_le_of_ne hs.2 fun h ↦ by subst h; exact lt_irrefl _ hlt
          rw [cdf_map_counterexampleQuantile ⟨hs.1, hs.2.trans (by norm_num)⟩] at hhalf; linarith
      · rfl
      · exfalso; by_cases hu1 : counterexampleQuantile 1 < u₀
        · have hfull : counterexampleQuantile ⁻¹' Iic u₀ ∩ Icc 0 1 = Icc 0 1 :=
            inter_eq_right.mpr fun s hs ↦ le_trans
              (strictMonoOn_counterexampleQuantile.monotoneOn hs ⟨zero_le_one, le_rfl⟩ hs.2)
              hu1.le
          dsimp only [ν] at hhalf
          rw [cdf_eq_real, measureReal_def, Measure.map_apply hQ_meas measurableSet_Iic,
            ProbabilityTheory.unitUniformMeasure_def,
            Measure.restrict_apply (hQ_meas measurableSet_Iic), hfull, Real.volume_Icc, sub_zero,
            ENNReal.toReal_ofReal zero_le_one] at hhalf
          linarith
        · push Not at hu1
          obtain ⟨s, hs, rfl⟩ := intermediate_value_Icc (by norm_num : (1 / 2 : ℝ) ≤ 1)
            hQ_cont.continuousOn ⟨hgt.le, hu1⟩
          have hs_gt : 1 / 2 < s := lt_of_le_of_ne hs.1 fun h ↦ by subst h; exact lt_irrefl _ hgt
          rw [cdf_map_counterexampleQuantile
            ⟨(by norm_num : (0 : ℝ) ≤ 1 / 2).trans hs.1, hs.2⟩] at hhalf; linarith
    let x := counterexampleQuantile (1 / 2) - counterexampleQuantile (1 / 4)
    have hsym_x := cdf_add_eq_survivalFun_sub hsym₀ x
    have hcdf_sub : cdf ν (u₀ - x) = 1 / 4 := by
      rw [(by dsimp only [x]; rw [hu₀_eq]; ring : u₀ - x = counterexampleQuantile (1 / 4))]
      exact cdf_map_counterexampleQuantile (by norm_num)
    have hcdf_add : 19 / 25 ≤ cdf ν (u₀ + x) :=
      (cdf_map_counterexampleQuantile (by norm_num : (19 / 25 : ℝ) ∈ Icc 0 1)).symm.trans_le
        (monotone_cdf ν (by dsimp only [x]; rw [hu₀_eq]; norm_num [counterexampleQuantile]))
    rw [survivalFun_def] at hsym_x; linarith
  have hFQ0 : counterexampleFQ 0 = 0 := by norm_num [counterexampleFQ]
  have hFQ1 : counterexampleFQ 1 = 1 / 2 := by norm_num [counterexampleFQ]
  have hdelta1 : departureDelta1 ν = 1 / 24 := by
    rw [departureDelta1_def, genCumulResidualEntropy_def]; simp_rw [departureDelta1_integrand_eq ν]
    have hsm1 : StronglyMeasurable
        (fun u : ℝ ↦ cdf ν u * ∫ x in Ici u, (x - u) ∂ν) :=
      ((monotone_cdf ν).measurable.mul
        (measurable_setIntegral_Ici_sub ν hint_id)).stronglyMeasurable
    rw [integral_map_of_stronglyMeasurable hQ_meas hsm1,
      ProbabilityTheory.integral_unitUniformMeasure, intervalIntegral.integral_of_le zero_le_one,
      ← setIntegral_congr_set Ioo_ae_eq_Ioc]
    have hcongr : EqOn
        (fun t : ℝ ↦ cdf ν (counterexampleQuantile t) *
          ∫ x in Ici (counterexampleQuantile t), (x - counterexampleQuantile t) ∂ν)
        (fun t : ℝ ↦ t * ((1 / 2 - counterexampleFQ t) - (1 - t) * counterexampleQuantile t))
        (Ioo 0 1) := by
      intro t ht; dsimp only; have ht_cc : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2.le⟩
      rw [cdf_map_counterexampleQuantile ht_cc]; congr 1
      rw [setIntegral_map_counterexampleQuantile measurableSet_Ici
        (by fun_prop : Continuous fun x : ℝ ↦ x - counterexampleQuantile t).stronglyMeasurable]
      have hset : Ioc 0 1 ∩ counterexampleQuantile ⁻¹' Ici (counterexampleQuantile t) =
        Icc t 1 := by
        ext s; simp only [mem_inter_iff, mem_Ioc, mem_preimage, mem_Ici, mem_Icc]
        exact ⟨fun ⟨⟨hs0, hs1⟩, hQs⟩ ↦
          ⟨(strictMonoOn_counterexampleQuantile.le_iff_le ht_cc ⟨hs0.le, hs1⟩).mp hQs, hs1⟩,
          fun ⟨hts, hs1⟩ ↦ ⟨⟨ht.1.trans_le hts, hs1⟩, (strictMonoOn_counterexampleQuantile.le_iff_le
            ht_cc ⟨(ht.1.trans_le hts).le, hs1⟩).mpr hts⟩⟩
      rw [hset, setIntegral_congr_set Ioc_ae_eq_Icc.symm, ← intervalIntegral.integral_of_le ht.2.le,
        intervalIntegral.integral_eq_sub_of_hasDerivAt
          (f := fun s : ℝ ↦ counterexampleFQ s - s * counterexampleQuantile t)
          (f' := fun s : ℝ ↦ counterexampleQuantile s - counterexampleQuantile t)
          (fun s _ ↦ ((hasDerivAt_counterexampleFQ s).fun_sub
            ((hasDerivAt_id s).mul_const (counterexampleQuantile t))).congr_deriv (by simp))
          ((hQ_cont.sub continuous_const).intervalIntegrable t 1), hFQ1]; ring
    rw [setIntegral_congr_fun measurableSet_Ioo hcongr, setIntegral_congr_set Ioo_ae_eq_Ioc,
      ← intervalIntegral.integral_of_le zero_le_one]
    let G₁ : ℝ → ℝ := fun t ↦ (t ^ 2 / 4 - t ^ 3 / 3 + t ^ 4 / 8) + (1 / 100 : ℝ) *
      (8 * t ^ 7 - (175 / 6) * t ^ 6 + 40 * t ^ 5 - 25 * t ^ 4 + (20 / 3) * t ^ 3 - t ^ 2 / 2)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := G₁)
      (f' := fun t : ℝ ↦ t * ((1 / 2 - counterexampleFQ t) - (1 - t) * counterexampleQuantile t))
      (fun t _ ↦ by
        have hd_a := ((hasDerivAt_pow_div 2 4 t).fun_sub (hasDerivAt_pow_div 3 3 t)).fun_add
          (hasDerivAt_pow_div 4 8 t)
        have hd_b := (((((hasDerivAt_mul_pow 8 7 t).fun_sub
          (hasDerivAt_mul_pow (175 / 6) 6 t)).fun_add (hasDerivAt_mul_pow 40 5 t)).fun_sub
          (hasDerivAt_mul_pow 25 4 t)).fun_add (hasDerivAt_mul_pow (20 / 3) 3 t)).fun_sub
          (hasDerivAt_pow_div 2 2 t)
        refine (hd_a.fun_add (hd_b.const_mul (1 / 100 : ℝ))).congr_deriv ?_
        dsimp only [counterexampleFQ, counterexampleQuantile]; norm_num; ring)
      ((continuous_id.mul ((continuous_const.sub continuous_counterexampleFQ).sub
        ((continuous_const.sub continuous_id).mul
          continuous_counterexampleQuantile))).intervalIntegrable 0 1)]
    norm_num [G₁]
  have hdelta2 : departureDelta2 ν = 1 / 24 := by
    rw [departureDelta2_def, genCumulEntropy_def]; simp_rw [departureDelta2_integrand_eq ν]
    have hsm2 : StronglyMeasurable
        (fun u : ℝ ↦ survivalFun ν u * ∫ x in Iic u, (u - x) ∂ν) :=
      ((measurable_survivalFun ν).mul
        (measurable_setIntegral_Iic_sub ν hint_id)).stronglyMeasurable
    rw [integral_map_of_stronglyMeasurable hQ_meas hsm2,
      ProbabilityTheory.integral_unitUniformMeasure, intervalIntegral.integral_of_le zero_le_one,
      ← setIntegral_congr_set Ioo_ae_eq_Ioc]
    have hcongr : EqOn
        (fun t : ℝ ↦ survivalFun ν (counterexampleQuantile t) *
          ∫ x in Iic (counterexampleQuantile t), (counterexampleQuantile t - x) ∂ν)
        (fun t : ℝ ↦ (1 - t) * (t * counterexampleQuantile t - counterexampleFQ t)) (Ioo 0 1) := by
      intro t ht; dsimp only; have ht_cc : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2.le⟩
      rw [survivalFun_def, cdf_map_counterexampleQuantile ht_cc]; congr 1
      rw [setIntegral_map_counterexampleQuantile measurableSet_Iic
        (by fun_prop : Continuous fun x : ℝ ↦ counterexampleQuantile t - x).stronglyMeasurable]
      have hset : Ioc 0 1 ∩ counterexampleQuantile ⁻¹' Iic (counterexampleQuantile t) =
        Ioc 0 t := by
        ext s; simp only [mem_inter_iff, mem_Ioc, mem_preimage, mem_Iic]
        exact ⟨fun ⟨⟨hs0, hs1⟩, hQs⟩ ↦
          ⟨hs0, (strictMonoOn_counterexampleQuantile.le_iff_le ⟨hs0.le, hs1⟩ ht_cc).mp hQs⟩,
          fun ⟨hs0, hst⟩ ↦ ⟨⟨hs0, hst.trans ht.2.le⟩, (strictMonoOn_counterexampleQuantile.le_iff_le
            ⟨hs0.le, hst.trans ht.2.le⟩ ht_cc).mpr hst⟩⟩
      rw [hset, ← intervalIntegral.integral_of_le ht.1.le,
        intervalIntegral.integral_eq_sub_of_hasDerivAt
          (f := fun s : ℝ ↦ s * counterexampleQuantile t - counterexampleFQ s)
          (f' := fun s : ℝ ↦ counterexampleQuantile t - counterexampleQuantile s)
          (fun s _ ↦ (((hasDerivAt_id s).mul_const (counterexampleQuantile t)).fun_sub
            (hasDerivAt_counterexampleFQ s)).congr_deriv (by simp))
          ((continuous_const.sub hQ_cont).intervalIntegrable 0 t), hFQ0]; ring
    rw [setIntegral_congr_fun measurableSet_Ioo hcongr, setIntegral_congr_set Ioo_ae_eq_Ioc,
      ← intervalIntegral.integral_of_le zero_le_one]
    let G₂ : ℝ → ℝ := fun t ↦ (t ^ 3 / 6 - t ^ 4 / 8) + (1 / 100 : ℝ) *
      (-8 * t ^ 7 + (161 / 6) * t ^ 6 - 33 * t ^ 5 + (35 / 2) * t ^ 4 - (10 / 3) * t ^ 3)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := G₂)
      (f' := fun t : ℝ ↦ (1 - t) * (t * counterexampleQuantile t - counterexampleFQ t))
      (fun t _ ↦ by
        have hd_a := (hasDerivAt_pow_div 3 6 t).fun_sub (hasDerivAt_pow_div 4 8 t)
        have hd_b := ((((hasDerivAt_mul_pow (-8) 7 t).fun_add
          (hasDerivAt_mul_pow (161 / 6) 6 t)).fun_sub (hasDerivAt_mul_pow 33 5 t)).fun_add
          (hasDerivAt_mul_pow (35 / 2) 4 t)).fun_sub (hasDerivAt_mul_pow (10 / 3) 3 t)
        refine (hd_a.fun_add (hd_b.const_mul (1 / 100 : ℝ))).congr_deriv ?_
        dsimp only [counterexampleFQ, counterexampleQuantile]; norm_num; ring)
      (((continuous_const.sub continuous_id).mul
        ((continuous_id.mul continuous_counterexampleQuantile).sub
          continuous_counterexampleFQ)).intervalIntegrable 0 1)]
    norm_num [G₂]
  exact ⟨hprob, hnoatom, hint_id, hnot_sym, hdelta1, hdelta2⟩

/-- Counterexample to the converse of Eq. (`\label{char}`, line 198): the pushforward of
$\mathrm{Uniform}(0, 1)$ by $Q(u) = u + \frac{1}{100}(70 u^4 - 140 u^3 + 90 u^2 - 20 u + 1)$
is an absolutely continuous, atomless, finite-mean, asymmetric distribution with
$\Delta_1 = \Delta_2$ and $\Delta = 0$. -/
theorem counterexample_char_converse :
    let Q : ℝ → ℝ := fun u ↦
      u + (1 / 100 : ℝ) * (70 * u ^ 4 - 140 * u ^ 3 + 90 * u ^ 2 - 20 * u + 1)
    let μ := ProbabilityTheory.unitUniformMeasure.map Q
    IsProbabilityMeasure μ ∧ μ ≪ volume ∧ NullSingletonClass μ ∧ Integrable id μ ∧
      ¬ IsSymmetricMeasure μ ∧ departureDelta1 μ = departureDelta2 μ ∧ departureDelta μ = 0 := by
  intro Q μ
  have hQ : Q = counterexampleQuantile := rfl
  dsimp only [μ]; rw [hQ]
  obtain ⟨hprob, hnoatom, hint_id, hnot_sym, hd1, hd2⟩ := counterexample_char_converse_props
  exact ⟨hprob, counterexampleQuantile_map_absolutelyContinuous, hnoatom, hint_id, hnot_sym,
    hd1.trans hd2.symm, by rw [departureDelta_def, hd1, hd2, sub_self]⟩

/-- Counterexample to $(ii) \implies (i)$ of Theorem 1 (`\label{theorem1}`, lines 84–86):
on $\nu = Q_* \mathrm{Uniform}(0, 1)$, $w(u) = \bar{F}(u) F(u)$ on $(1 / 100, 101 / 100)$
(and $1$ outside) and $\phi(x) = -x$ satisfy every hypothesis of Theorem 1 with
$\mathcal{GCRE}(\nu) = \mathcal{GCE}(\nu) = -1 / 24$, yet $\nu$ is not symmetric. -/
theorem counterexample_theorem1_converse :
    let Q : ℝ → ℝ := fun u ↦
      u + (1 / 100 : ℝ) * (70 * u ^ 4 - 140 * u ^ 3 + 90 * u ^ 2 - 20 * u + 1)
    let ν := ProbabilityTheory.unitUniformMeasure.map Q
    let w : ℝ → ℝ := fun u ↦
      if u ∈ Ioo (1 / 100 : ℝ) (101 / 100) then survivalFun ν u * cdf ν u else 1
    let φ : ℝ → ℝ := fun x ↦ -x
    IsProbabilityMeasure ν ∧ ν ≪ volume ∧ NullSingletonClass ν ∧ Integrable id ν ∧
      (∀ u : ℝ, 0 < w u) ∧ StrictAnti φ ∧
      Integrable (fun u ↦ w u * condUpperDiff ν φ u) ν ∧
      Integrable (fun u ↦ w u * condLowerDiff ν φ u) ν ∧
      genCumulResidualEntropy ν w φ = genCumulEntropy ν w φ ∧ ¬ IsSymmetricMeasure ν := by
  intro Q ν w φ
  have hν_eq : ν = ProbabilityTheory.unitUniformMeasure.map counterexampleQuantile := rfl
  obtain ⟨hprob, hnoatom, hint_id, hnot_sym, hd1, hd2⟩ := counterexample_char_converse_props
  have hQ0 : counterexampleQuantile 0 = 1 / 100 := by norm_num [counterexampleQuantile]
  have hQ1 : counterexampleQuantile 1 = 101 / 100 := by norm_num [counterexampleQuantile]
  have hw_pos : ∀ u : ℝ, 0 < w u := by
    intro u; dsimp only [w]; split_ifs with hu
    · have hu_mem : u ∈ Icc (counterexampleQuantile 0) (counterexampleQuantile 1) :=
        ⟨by linarith [hu.1], by linarith [hu.2]⟩
      obtain ⟨s, hs, hQs⟩ := intermediate_value_Icc (zero_le_one : (0 : ℝ) ≤ 1)
        continuous_counterexampleQuantile.continuousOn hu_mem
      have hs0 : 0 < s := lt_of_le_of_ne hs.1 fun h ↦ hu.1.ne (by rw [← hQs, ← h, hQ0])
      have hs1 : s < 1 := lt_of_le_of_ne hs.2 fun h ↦ hu.2.ne' (by rw [← hQs, h, hQ1])
      have hcdf_u : cdf ν u = s := by rw [hν_eq, ← hQs]; exact cdf_map_counterexampleQuantile hs
      rw [survivalFun_def, hcdf_u]; exact mul_pos (sub_pos.mpr hs1) hs0
    · exact zero_lt_one
  have hae_mem : ∀ᵐ u ∂ν, u ∈ Ioo (1 / 100 : ℝ) (101 / 100) := by
    rw [hν_eq, ae_map_iff (p := fun u : ℝ ↦ u ∈ Ioo (1 / 100 : ℝ) (101 / 100))
      measurable_counterexampleQuantile.aemeasurable measurableSet_Ioo]
    filter_upwards [ProbabilityTheory.ae_mem_Ioo_unitUniformMeasure] with t ht
    exact ⟨hQ0 ▸ strictMonoOn_counterexampleQuantile ⟨le_rfl, zero_le_one⟩ ⟨ht.1.le, ht.2.le⟩ ht.1,
      hQ1 ▸ strictMonoOn_counterexampleQuantile ⟨ht.1.le, ht.2.le⟩ ⟨zero_le_one, le_rfl⟩ ht.2⟩
  have hae_u : (fun u ↦ w u * condUpperDiff ν φ u) =ᵐ[ν]
      fun u ↦ -((survivalFun ν u * cdf ν u) * condUpperDiff ν id u) := by
    filter_upwards [hae_mem] with u hu; dsimp only [w]
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd hu h), condUpperDiff_def, condUpperDiff_def,
      (by ext x; dsimp only [φ]; ring : (fun x : ℝ ↦ φ x - φ u) = fun x ↦ -(x - u)),
      integral_neg]; simp only [id_eq]; ring
  have hae_l : (fun u ↦ w u * condLowerDiff ν φ u) =ᵐ[ν]
      fun u ↦ -((survivalFun ν u * cdf ν u) * condLowerDiff ν id u) := by
    filter_upwards [hae_mem] with u hu; dsimp only [w]
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd hu h), condLowerDiff_def, condLowerDiff_def,
      (by ext x; dsimp only [φ]; ring : (fun x : ℝ ↦ φ u - φ x) = fun x ↦ -(u - x)),
      integral_neg]; simp only [id_eq]; ring
  refine ⟨hprob, hν_eq ▸ counterexampleQuantile_map_absolutelyContinuous, hnoatom, hint_id,
    hw_pos, fun _ _ hxy ↦ neg_lt_neg hxy,
    ((integrable_departureDelta1_integrand (μ := ν) hint_id).neg).congr hae_u.symm,
    ((integrable_departureDelta2_integrand (μ := ν) hint_id).neg).congr hae_l.symm,
    ?_, hnot_sym⟩
  rw [genCumulResidualEntropy_def, integral_congr_ae hae_u, integral_neg,
    ← genCumulResidualEntropy_def, ← departureDelta1_def, genCumulEntropy_def,
    integral_congr_ae hae_l, integral_neg, ← genCumulEntropy_def, ← departureDelta2_def,
    hν_eq, hd1, hd2]

/-! ### 3. Standing-Hypothesis Non-Vacuity and Universal Disproofs -/

/-- Non-vacuity witness showing all standing and local hypotheses of Theorem 1
(`\label{theorem1}`) are jointly satisfiable on $\mathrm{Uniform}(-1, 1)$ with $w \equiv 1$
and $\phi(x) = -x$. -/
theorem theorem1_standing_hypotheses_nonvacuous :
    ∃ (μ : Measure ℝ) (w φ : ℝ → ℝ),
      IsProbabilityMeasure μ ∧ μ ≪ volume ∧ NullSingletonClass μ ∧ Integrable id μ ∧
      (∀ u : ℝ, 0 < w u) ∧ StrictAnti φ ∧
      Integrable (fun u ↦ w u * condUpperDiff μ φ u) μ ∧
      Integrable (fun u ↦ w u * condLowerDiff μ φ u) μ ∧
      IsSymmetricMeasure μ ∧ genCumulResidualEntropy μ w φ = genCumulEntropy μ w φ := by
  have h11 : (-1 : ℝ) < 1 := by norm_num
  let μ := TauCeti.Probability.uniformMeasure (-1) 1
  let w : ℝ → ℝ := fun _ ↦ 1
  let φ : ℝ → ℝ := fun x ↦ -x
  have hprob := TauCeti.Probability.isProbabilityMeasure_uniformMeasure h11
  have hna := nullSingletonClass_uniformMeasure (-1) 1
  have hint_id : Integrable id μ := TauCeti.Probability.integrable_uniformMeasure
    (continuousOn_id.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
  have hcu_meas : Measurable (condUpperDiff μ φ) := by
    have heq : condUpperDiff μ φ =
        fun u : ℝ ↦ -((survivalFun μ u)⁻¹ * ∫ x in Ici u, (x - u) ∂μ) := by
      ext u; rw [condUpperDiff_def,
        (by ext x; dsimp only [φ]; ring : (fun x : ℝ ↦ φ x - φ u) = fun x ↦ -(x - u)),
        integral_neg, mul_neg]
    rw [heq]
    exact ((measurable_survivalFun μ).inv.mul (measurable_setIntegral_Ici_sub μ hint_id)).neg
  have hint_u : Integrable (fun u ↦ w u * condUpperDiff μ φ u) μ := by
    have hioo : IntegrableOn (condUpperDiff μ φ) (Ioo (-1) 1) :=
      integrableOn_uniform_condUpperDiff hcu_meas.stronglyMeasurable.aestronglyMeasurable
        (2 : ℝ) fun x hx u hu ↦ abs_le.mpr ⟨by dsimp only [φ]; linarith [hx.2, hu.1],
          by dsimp only [φ]; linarith [hx.1, hu.2]⟩
    simpa [w] using TauCeti.Probability.integrable_uniformMeasure
      (hioo.congr_set_ae Ioo_ae_eq_Ioc.symm)
  have hφ_aff : φ = fun x : ℝ ↦ (-1 : ℝ) * x + 0 := by ext x; dsimp only [φ]; ring
  have hint_l : Integrable (fun u ↦ w u * condLowerDiff μ φ u) μ := by
    have hmp : MeasurePreserving (fun x : ℝ ↦ 2 * (0 : ℝ) - x) μ μ :=
      ⟨measurable_const.sub measurable_id,
        isSymmetricAbout_iff.mp isSymmetricAbout_uniformMeasure_neg_one_one⟩
    refine (hmp.integrable_comp_of_integrable hint_u).congr (Eventually.of_forall fun u ↦ ?_)
    dsimp only [Function.comp_apply, w, μ]
    rw [condUpperDiff_eq_condLowerDiff_reflect
      isSymmetricAbout_uniformMeasure_neg_one_one hφ_aff]; ring_nf
  exact ⟨μ, w, φ, hprob, uniformMeasure_absolutelyContinuous (-1) 1, hna, hint_id,
    fun _ ↦ zero_lt_one, fun _ _ hxy ↦ neg_lt_neg hxy, hint_u, hint_l,
    isSymmetricMeasure_iff.mpr ⟨0, isSymmetricAbout_uniformMeasure_neg_one_one⟩,
    genCumulResidualEntropy_eq_genCumulEntropy_of_isSymmetricAbout
      isSymmetricAbout_uniformMeasure_neg_one_one (fun _ ↦ rfl) hφ_aff hint_u⟩

/-- Universal refutation of Theorem 1 (`\label{theorem1}`, lines 84–87) under all standing and
local hypotheses. -/
theorem theorem1_not_iff :
    ¬ (∀ (μ : Measure ℝ) (w φ : ℝ → ℝ),
      IsProbabilityMeasure μ → μ ≪ volume → NullSingletonClass μ → Integrable id μ →
      (∀ u : ℝ, 0 < w u) → (∀ x u : ℝ, (x < u → φ u ≤ φ x) ∧ (u < x → φ x ≤ φ u)) →
      Integrable (fun u ↦ w u * condUpperDiff μ φ u) μ →
      Integrable (fun u ↦ w u * condLowerDiff μ φ u) μ →
      (IsSymmetricMeasure μ ↔ genCumulResidualEntropy μ w φ = genCumulEntropy μ w φ)) := by
  intro h
  obtain ⟨hprob, hac, hna, hint_id, hsym, hw, hanti, hint_u, hint_l, hne⟩ :=
    counterexample_theorem1_nonaffine_antitone
  exact hne ((h _ _ _ hprob hac hna hint_id hw
    (fun x u ↦ ⟨fun hxu ↦ (hanti hxu).le, fun hux ↦ (hanti hux).le⟩)
    hint_u hint_l).mp hsym)

/-- Universal refutation of Eq. (`\label{char}`, lines 197–200) under all standing
hypotheses. -/
theorem char_not_iff :
    ¬ (∀ μ : Measure ℝ, IsProbabilityMeasure μ → μ ≪ volume → NullSingletonClass μ →
      Integrable id μ → (IsSymmetricMeasure μ ↔ departureDelta1 μ = departureDelta2 μ)) := by
  intro h
  obtain ⟨hprob, hac, hna, hint_id, hnot_sym, heq, _⟩ := counterexample_char_converse
  exact hnot_sym ((h _ hprob hac hna hint_id).mpr heq)

end Papers.arxiv_2505_08565
