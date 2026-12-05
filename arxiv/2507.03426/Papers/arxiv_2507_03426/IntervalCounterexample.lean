module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simon Puchert, Marcel Schmidt, "Nonlinear
   resistance forms", arXiv:2507.03426v1, https://arxiv.org/abs/2507.03426. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
public import Papers.arxiv_2507_03426.ConvexAnalysis
public import Papers.arxiv_2507_03426.Defs
public import Papers.arxiv_2507_03426.LowerSemicontinuity

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.Topology.Algebra.IsUniformGroup.Basic
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Total-Variation Form Counterexample on $[-1, 1]$

Formalization of the non-reflexive total-variation modular functional on $[-1, 1]$ from
*Nonlinear resistance forms* by Simon Puchert and Marcel Schmidt (`arXiv:2507.03426v1`), proved
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2507_03426.clampUnitInterval`,
  `Papers.arxiv_2507_03426.totalVariationForm`: the $1$-homogeneous total-variation functional on
  $[-1, 1] \to \mathbb{R}$ with effective domain $AC([-1, 1])$.
* `Papers.arxiv_2507_03426.elementaryResistance_totalVariationForm_le_one`,
  `Papers.arxiv_2507_03426.luxemburgKernelSubmodule_totalVariationForm_eq_const`: finiteness of
  elementary resistance $R \le 1$ and constant-function Luxemburg kernel.
* `Papers.arxiv_2507_03426.completeSpace_formDomainModule_totalVariationForm`,
  `Papers.arxiv_2507_03426.completeSpace_luxemburgQuotient_totalVariationForm`: completeness of
  $(AC([-1, 1]), \mathcal{E} + |\delta_0|)$ and its Luxemburg quotient Banach space.
* `Papers.arxiv_2507_03426.tentSeq`,
  `Papers.arxiv_2507_03426.not_lowerSemicontinuous_totalVariationForm`,
  `Papers.arxiv_2507_03426.example3_13_failure_of_equivalence`: failure of lower semicontinuity
  despite completeness, finite elementary resistance, constant kernel, and radial left-continuity.

## Source correspondence

Read against `25_nonlinear_resistance_forms_2.tex`
(`arXiv:2507.03426v1`), Section 3.2 (`\label{example:failure of equivalence}`, lines 1235--1262).
-/

public section

noncomputable section

namespace Papers.arxiv_2507_03426

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal Uniformity

/-! ### 1. Clamping to $[-1, 1]$ and the Total-Variation Functional -/

section TotalVariationDef

private lemma neg_one_le_one : (-1 : ℝ) ≤ 1 := by norm_num

/-- Canonical constant-extension clamp of $f : [-1, 1] \to \mathbb{R}$ to $\mathbb{R}$,
defined via `Set.projIcc (-1) 1`. -/
def clampUnitInterval (f : Set.Icc (-1 : ℝ) 1 → ℝ) (t : ℝ) : ℝ :=
  f (Set.projIcc (-1 : ℝ) 1 neg_one_le_one t)

theorem clampUnitInterval_def :
    clampUnitInterval = fun f t ↦ f (Set.projIcc (-1 : ℝ) 1 (by norm_num) t) := by rfl

@[grind =]
theorem clampUnitInterval_apply (f : Set.Icc (-1 : ℝ) 1 → ℝ) (t : ℝ) :
    clampUnitInterval f t = f (Set.projIcc (-1 : ℝ) 1 (by norm_num) t) := by rfl

@[simp, grind =]
theorem clampUnitInterval_of_mem (f : Set.Icc (-1 : ℝ) 1 → ℝ) {t : ℝ}
    (ht : t ∈ Set.Icc (-1 : ℝ) 1) : clampUnitInterval f t = f ⟨t, ht⟩ := by
  simp [clampUnitInterval_apply, Set.projIcc_of_mem _ ht]

@[simp]
theorem clampUnitInterval_of_le_neg_one (f : Set.Icc (-1 : ℝ) 1 → ℝ) {t : ℝ} (ht : t ≤ -1) :
    clampUnitInterval f t = f ⟨-1, by norm_num⟩ := by
  simp [clampUnitInterval_apply, Set.projIcc_of_le_left _ ht]

@[simp]
theorem clampUnitInterval_of_one_le (f : Set.Icc (-1 : ℝ) 1 → ℝ) {t : ℝ} (ht : 1 ≤ t) :
    clampUnitInterval f t = f ⟨1, by norm_num⟩ := by
  simp [clampUnitInterval_apply, Set.projIcc_of_right_le _ ht]

@[simp] theorem clampUnitInterval_zero : clampUnitInterval 0 = 0 := by ext; rfl
@[simp] theorem clampUnitInterval_neg (f : Set.Icc (-1 : ℝ) 1 → ℝ) :
    clampUnitInterval (-f) = -clampUnitInterval f := by ext; rfl
@[simp] theorem clampUnitInterval_add (f g : Set.Icc (-1 : ℝ) 1 → ℝ) :
    clampUnitInterval (f + g) = clampUnitInterval f + clampUnitInterval g := by ext; rfl
@[simp] theorem clampUnitInterval_sub (f g : Set.Icc (-1 : ℝ) 1 → ℝ) :
    clampUnitInterval (f - g) = clampUnitInterval f - clampUnitInterval g := by ext; rfl
@[simp] theorem clampUnitInterval_smul (c : ℝ) (f : Set.Icc (-1 : ℝ) 1 → ℝ) :
    clampUnitInterval (c • f) = c • clampUnitInterval f := by ext; rfl
@[simp] theorem clampUnitInterval_const (c : ℝ) :
    clampUnitInterval (Function.const (Set.Icc (-1 : ℝ) 1) c) = Function.const ℝ c := by ext; rfl

private lemma uIcc_neg_one_one : uIcc (-1 : ℝ) 1 = Icc (-1 : ℝ) 1 := uIcc_of_le neg_one_le_one
private lemma ac_smul (c : ℝ) {F : ℝ → ℝ} (hF : AbsolutelyContinuousOnInterval F (-1) 1) :
    AbsolutelyContinuousOnInterval (c • F) (-1) 1 := by convert hF.const_mul c
private lemma ac_add {F G : ℝ → ℝ} (hF : AbsolutelyContinuousOnInterval F (-1) 1)
    (hG : AbsolutelyContinuousOnInterval G (-1) 1) :
    AbsolutelyContinuousOnInterval (F + G) (-1) 1 := by convert hF.add hG
private lemma ac_sub {F G : ℝ → ℝ} (hF : AbsolutelyContinuousOnInterval F (-1) 1)
    (hG : AbsolutelyContinuousOnInterval G (-1) 1) :
    AbsolutelyContinuousOnInterval (F - G) (-1) 1 := by convert hF.sub hG
private lemma ac_neg {F : ℝ → ℝ} (hF : AbsolutelyContinuousOnInterval F (-1) 1) :
    AbsolutelyContinuousOnInterval (-F) (-1) 1 := by convert hF.neg

private lemma deriv_clampUnitInterval_ae_eq {f : Set.Icc (-1 : ℝ) 1 → ℝ} {g : ℝ → ℝ}
    (hfg : Set.EqOn (clampUnitInterval f) g (Icc (-1 : ℝ) 1)) :
    deriv (clampUnitInterval f) =ᵐ[volume.restrict (Ioc (-1 : ℝ) 1)] deriv g := by
  rw [← MeasureTheory.restrict_Ioo_eq_restrict_Ioc, Filter.EventuallyEq,
    MeasureTheory.ae_restrict_iff' measurableSet_Ioo]
  exact Eventually.of_forall fun t ht ↦
    ((hfg.mono Set.Ioo_subset_Icc_self).eventuallyEq_of_mem (isOpen_Ioo.mem_nhds ht)).deriv_eq

/-- The total-variation modular functional $\mathcal{E}(f) = \int_{-1}^1 |f'(t)|\,dt$ if
$f \in AC([-1, 1])$, and $\infty$ otherwise. -/
def totalVariationForm (f : Set.Icc (-1 : ℝ) 1 → ℝ) : ℝ≥0∞ := by
  classical
  exact if AbsolutelyContinuousOnInterval (clampUnitInterval f) (-1) 1 then
    ENNReal.ofReal (∫ t in (-1 : ℝ)..1, |deriv (clampUnitInterval f) t|) else ⊤

theorem totalVariationForm_def :
    totalVariationForm = fun f ↦ by
      classical exact if AbsolutelyContinuousOnInterval (clampUnitInterval f) (-1) 1 then
        ENNReal.ofReal (∫ t in (-1 : ℝ)..1, |deriv (clampUnitInterval f) t|) else ⊤ := by rfl

theorem totalVariationForm_of_ac {f : Set.Icc (-1 : ℝ) 1 → ℝ}
    (hf : AbsolutelyContinuousOnInterval (clampUnitInterval f) (-1) 1) :
    totalVariationForm f =
      ENNReal.ofReal (∫ t in (-1 : ℝ)..1, |deriv (clampUnitInterval f) t|) := by
  classical exact ite_eq_left_iff.mpr fun h ↦ absurd hf h

theorem totalVariationForm_of_not_ac {f : Set.Icc (-1 : ℝ) 1 → ℝ}
    (hf : ¬ AbsolutelyContinuousOnInterval (clampUnitInterval f) (-1) 1) :
    totalVariationForm f = ⊤ := by classical exact ite_eq_right_iff.mpr fun h ↦ absurd h hf

@[grind =]
theorem mem_modularDomain_totalVariationForm_iff (f : Set.Icc (-1 : ℝ) 1 → ℝ) :
    f ∈ Convex.modularDomain totalVariationForm ↔
      AbsolutelyContinuousOnInterval (clampUnitInterval f) (-1) 1 := by
  rw [Convex.mem_modularDomain_iff]
  by_cases hf : AbsolutelyContinuousOnInterval (clampUnitInterval f) (-1) 1
  · simp [totalVariationForm_of_ac hf, hf]
  · simp [totalVariationForm_of_not_ac hf, hf]

end TotalVariationDef

/-! ### 2. Grounded Convexity, Symmetry, $1$-Homogeneity, and Luxemburg Norm -/

section ConvexityAndHomogeneity

private lemma ac_const (c : ℝ) :
    AbsolutelyContinuousOnInterval (Function.const ℝ c) (-1) 1 :=
  (LipschitzWith.const c).lipschitzOnWith.absolutelyContinuousOnInterval

private lemma totalVariationForm_zero : totalVariationForm 0 = 0 := by
  rw [totalVariationForm_of_ac (by simpa [clampUnitInterval_zero] using ac_const 0),
    clampUnitInterval_zero]; simp

private lemma ae_deriv_add_smul {F G : ℝ → ℝ}
    (hF : AbsolutelyContinuousOnInterval F (-1) 1)
    (hG : AbsolutelyContinuousOnInterval G (-1) 1) (a b : ℝ) :
    ∀ᵐ t ∂volume.restrict (Ioc (-1 : ℝ) 1),
      deriv (a • F + b • G) t = a * deriv F t + b * deriv G t := by
  rw [MeasureTheory.ae_restrict_iff' measurableSet_Ioc]
  filter_upwards [hF.ae_differentiableAt, hG.ae_differentiableAt] with t htF htG htIoc
  exact (((htF (uIcc_neg_one_one.symm ▸ Ioc_subset_Icc_self htIoc)).hasDerivAt.const_smul a).add
    ((htG (uIcc_neg_one_one.symm ▸ Ioc_subset_Icc_self htIoc)).hasDerivAt.const_smul b)).deriv

/-- The total-variation functional `totalVariationForm` is grounded and convex. -/
theorem isGroundedConvex_totalVariationForm : Convex.IsGroundedConvex totalVariationForm := by
  rw [Convex.isGroundedConvex_iff]; refine ⟨totalVariationForm_zero, fun f g a b ha hb hab ↦ ?_⟩
  rcases eq_or_lt_of_le ha with rfl | ha_pos; · simp [show b = 1 by linarith]
  rcases eq_or_lt_of_le hb with rfl | hb_pos; · simp [show a = 1 by linarith]
  by_cases hf : AbsolutelyContinuousOnInterval (clampUnitInterval f) (-1) 1
  · by_cases hg : AbsolutelyContinuousOnInterval (clampUnitInterval g) (-1) 1
    · have hfg : AbsolutelyContinuousOnInterval (clampUnitInterval (a • f + b • g)) (-1) 1 := by
        rw [clampUnitInterval_add, clampUnitInterval_smul, clampUnitInterval_smul]
        exact ac_add (ac_smul a hf) (ac_smul b hg)
      have hnF : 0 ≤ ∫ t in (-1 : ℝ)..1, |deriv (clampUnitInterval f) t| :=
        intervalIntegral.integral_nonneg neg_one_le_one fun _ _ ↦ abs_nonneg _
      have hnG : 0 ≤ ∫ t in (-1 : ℝ)..1, |deriv (clampUnitInterval g) t| :=
        intervalIntegral.integral_nonneg neg_one_le_one fun _ _ ↦ abs_nonneg _
      rw [totalVariationForm_of_ac hfg, totalVariationForm_of_ac hf, totalVariationForm_of_ac hg,
        ← ENNReal.ofReal_mul ha, ← ENNReal.ofReal_mul hb,
        ← ENNReal.ofReal_add (mul_nonneg ha hnF) (mul_nonneg hb hnG)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hiF := hf.intervalIntegrable_deriv.abs; have hiG := hg.intervalIntegrable_deriv.abs
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_add (hiF.const_mul a) (hiG.const_mul b),
        intervalIntegral.integral_of_le neg_one_le_one,
        intervalIntegral.integral_of_le neg_one_le_one]
      refine MeasureTheory.integral_mono_ae
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le neg_one_le_one).mp
          hfg.intervalIntegrable_deriv.abs)
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le neg_one_le_one).mp
          ((hiF.const_mul a).add (hiG.const_mul b))) ?_
      filter_upwards [ae_deriv_add_smul hf hg a b] with t ht
      rw [clampUnitInterval_add, clampUnitInterval_smul, clampUnitInterval_smul, ht]
      exact (abs_add_le _ _).trans_eq
        (by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb])
    · rw [totalVariationForm_of_not_ac hg, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hb_pos).ne',
        add_top]; exact le_top
  · rw [totalVariationForm_of_not_ac hf, ENNReal.mul_top (ENNReal.ofReal_pos.mpr ha_pos).ne',
      top_add]; exact le_top

/-- Symmetry (evenness) of `totalVariationForm`. -/
theorem totalVariationForm_even (f : Set.Icc (-1 : ℝ) 1 → ℝ) :
    totalVariationForm (-f) = totalVariationForm f := by
  by_cases hf : AbsolutelyContinuousOnInterval (clampUnitInterval f) (-1) 1
  · rw [totalVariationForm_of_ac (by rw [clampUnitInterval_neg]; exact ac_neg hf),
      totalVariationForm_of_ac hf]; congr 1
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    change |deriv (-clampUnitInterval f) t| = |deriv (clampUnitInterval f) t|
    rw [deriv.neg, abs_neg]
  · rw [totalVariationForm_of_not_ac fun h ↦
        hf (by have h' := ac_neg h; simpa [clampUnitInterval_neg, neg_neg] using h'),
      totalVariationForm_of_not_ac hf]

/-- Positive $1$-homogeneity of `totalVariationForm`. -/
theorem isPosHomogeneous_totalVariationForm : Convex.IsPosHomogeneous 1 totalVariationForm := by
  rw [Convex.isPosHomogeneous_iff]; intro f c hc
  rcases eq_or_lt_of_le hc with rfl | hc_pos; · simp [totalVariationForm_zero]
  rw [Real.rpow_one]
  by_cases hf : AbsolutelyContinuousOnInterval (clampUnitInterval f) (-1) 1
  · rw [totalVariationForm_of_ac (by rw [clampUnitInterval_smul]; exact ac_smul c hf),
      totalVariationForm_of_ac hf, ← ENNReal.ofReal_mul hc]; congr 1
    rw [← intervalIntegral.integral_const_mul]; refine intervalIntegral.integral_congr fun t _ ↦ ?_
    rw [clampUnitInterval_smul, deriv_const_smul_field, smul_eq_mul, abs_mul, abs_of_nonneg hc]
  · have hcf : ¬ AbsolutelyContinuousOnInterval (clampUnitInterval (c • f)) (-1) 1 := fun h ↦
      hf (by have h1 := ac_smul c⁻¹ h; rw [clampUnitInterval_smul, smul_smul,
        inv_mul_cancel₀ hc_pos.ne', one_smul] at h1; exact h1)
    rw [totalVariationForm_of_not_ac hcf, totalVariationForm_of_not_ac hf,
      ENNReal.mul_top (ENNReal.ofReal_pos.mpr hc_pos).ne']

/-- By $1$-homogeneity, the Luxemburg functional of `totalVariationForm` equals
`totalVariationForm`. -/
theorem luxemburgFunctional_totalVariationForm_eq :
    Convex.luxemburgFunctional totalVariationForm = totalVariationForm :=
  funext fun f ↦ by
    rw [luxemburgFunctional_eq_rpow zero_lt_one isPosHomogeneous_totalVariationForm f,
      div_one, ENNReal.rpow_one]

/-- The modular cone $M(\mathcal{E})$ equals the effective domain $D(\mathcal{E}) = AC([-1, 1])$. -/
theorem modularCone_totalVariationForm_eq_modularDomain :
    Convex.modularCone totalVariationForm = Convex.modularDomain totalVariationForm :=
  modularCone_eq_modularDomain_of_isPosHomogeneous isGroundedConvex_totalVariationForm
    isPosHomogeneous_totalVariationForm

end ConvexityAndHomogeneity

/-! ### 3. Elementary Resistance, Constant Kernel, and Sup-Norm Bound -/

section ResistanceAndKernel

/-- Fundamental-theorem bound: $|f(t) - f(s)| \le \mathcal{E}(f)$ for every $f \in AC([-1, 1])$. -/
theorem abs_sub_le_totalVariationForm {f : Set.Icc (-1 : ℝ) 1 → ℝ}
    (hf : f ∈ Convex.modularDomain totalVariationForm) (s t : Set.Icc (-1 : ℝ) 1) :
    |f t - f s| ≤ (totalVariationForm f).toReal := by
  have hac := (mem_modularDomain_totalVariationForm_iff f).mp hf
  rw [totalVariationForm_of_ac hac, ENNReal.toReal_ofReal
    (intervalIntegral.integral_nonneg neg_one_le_one fun _ _ ↦ abs_nonneg _)]
  wlog hst : s.1 ≤ t.1 generalizing s t
  · rw [abs_sub_comm]; exact this t s (le_of_not_ge hst)
  have hsub : uIcc s.1 t.1 ⊆ uIcc (-1 : ℝ) 1 := by
    rw [uIcc_neg_one_one]; exact uIcc_subset_Icc s.2 t.2
  have hftc := (hac.mono hsub).integral_deriv_eq_sub
  rw [clampUnitInterval_of_mem f t.2, clampUnitInterval_of_mem f s.2] at hftc
  rw [← hftc]; exact (intervalIntegral.abs_integral_le_integral_abs hst).trans
    (intervalIntegral.integral_mono_interval s.2.1 hst t.2.2
      (Eventually.of_forall fun _ ↦ abs_nonneg _) hac.intervalIntegrable_deriv.abs)

/-- Every pair of points in $[-1, 1]$ has elementary resistance $R(t, s) \le 1$. -/
theorem elementaryResistance_totalVariationForm_le_one (t s : Set.Icc (-1 : ℝ) 1) :
    elementaryResistance totalVariationForm t s ≤ 1 := by
  rw [elementaryResistance_apply]; refine iSup₂_le fun f hf ↦ ?_
  have hfdom : f ∈ Convex.modularDomain totalVariationForm :=
    (Convex.mem_modularDomain_iff totalVariationForm f).mpr (hf.trans_lt ENNReal.one_lt_top)
  exact (ENNReal.ofReal_le_ofReal (((le_abs_self _).trans
    (abs_sub_le_totalVariationForm hfdom s t)).trans
      ((ENNReal.toReal_mono ENNReal.one_ne_top hf).trans_eq ENNReal.toReal_one))).trans_eq
        ENNReal.ofReal_one

/-- Every pair of points in $[-1, 1]$ has finite elementary resistance $R(t, s) < \infty$. -/
theorem elementaryResistance_totalVariationForm_lt_top (t s : Set.Icc (-1 : ℝ) 1) :
    elementaryResistance totalVariationForm t s < ⊤ :=
  (elementaryResistance_totalVariationForm_le_one t s).trans_lt ENNReal.one_lt_top

/-- The kernel of the Luxemburg seminorm equals $\mathbb{R} \cdot \mathbf{1}$. -/
theorem luxemburgKernelSubmodule_totalVariationForm_eq_const :
    luxemburgKernelSubmodule isGroundedConvex_totalVariationForm totalVariationForm_even =
      constSubmodule (Set.Icc (-1 : ℝ) 1) := by
  ext f; rw [mem_luxemburgKernelSubmodule_iff, luxemburgFunctional_totalVariationForm_eq,
    mem_constSubmodule_iff]
  refine ⟨fun hf0 ↦ ⟨f ⟨0, by norm_num⟩, funext fun t ↦ ?_⟩, ?_⟩
  · have h0 := abs_sub_le_totalVariationForm (by
      rw [Convex.mem_modularDomain_iff, hf0]; exact ENNReal.zero_lt_top) ⟨0, by norm_num⟩ t
    rw [hf0, ENNReal.toReal_zero] at h0; exact sub_eq_zero.mp (abs_nonpos_iff.mp h0)
  · rintro ⟨c, rfl⟩
    rw [totalVariationForm_of_ac (by rw [clampUnitInterval_const]; exact ac_const c),
      clampUnitInterval_const, show Function.const ℝ c = fun _ ↦ c from rfl]; simp

/-- Uniform bound $\|f\|_\infty \le \mathcal{E}(f) + |f(0)|$ for all $f \in AC([-1, 1])$. -/
theorem sup_norm_le_totalVariationForm_add_abs_zero {f : Set.Icc (-1 : ℝ) 1 → ℝ}
    (hf : f ∈ Convex.modularDomain totalVariationForm) (t : Set.Icc (-1 : ℝ) 1) :
    |f t| ≤ (totalVariationForm f).toReal + |f ⟨0, by norm_num⟩| := by
  simpa [sub_add_cancel] using (abs_add_le (f t - f ⟨0, by norm_num⟩) (f ⟨0, by norm_num⟩)).trans
    (add_le_add (abs_sub_le_totalVariationForm hf ⟨0, by norm_num⟩ t) le_rfl)

end ResistanceAndKernel

/-! ### 4. Completeness of Form Domain, Quotient, and Left-Continuity -/

section CompletenessAndLeftContinuity

private lemma formDomain_nhds_zero_eq_comap :
    𝓝 (0 : FormDomainModule isGroundedConvex_totalVariationForm totalVariationForm_even) =
      Filter.comap (fun x : FormDomainModule isGroundedConvex_totalVariationForm
        totalVariationForm_even ↦ ‖formDomainToLuxemburgCLM _ _ x‖ +
          |formDomainToAmbientCLM _ _ x ⟨0, by norm_num⟩|) (𝓝 (0 : ℝ)) := by
  let p₀ : FormDomainModule isGroundedConvex_totalVariationForm totalVariationForm_even → ℝ :=
    fun x ↦ ‖formDomainToLuxemburgCLM _ _ x‖ + |formDomainToAmbientCLM _ _ x ⟨0, by norm_num⟩|
  change 𝓝 0 = Filter.comap p₀ (𝓝 0)
  have hp₀_cont : Continuous p₀ := (formDomainToLuxemburgCLM _ _).continuous.norm.add
    ((continuous_apply (⟨0, by norm_num⟩ : Set.Icc (-1 : ℝ) 1)).comp
      (formDomainToAmbientCLM _ _).continuous).abs
  refine le_antisymm (by
    rw [← tendsto_iff_comap, ← (by
      dsimp only [p₀]; rw [map_zero, map_zero, norm_zero, Pi.zero_apply, abs_zero, add_zero] :
      p₀ 0 = 0)]
    exact hp₀_cont.continuousAt.tendsto) ?_
  rw [← tendsto_id', tendsto_formDomainModule_iff]
  refine ⟨tendsto_pi_nhds.mpr fun t ↦ tendsto_zero_iff_norm_tendsto_zero.mpr
    (squeeze_zero (fun _ ↦ norm_nonneg _) (fun x ↦ ?_) tendsto_comap), ?_⟩
  · change ‖(x : Set.Icc (-1 : ℝ) 1 → ℝ) t‖ ≤ p₀ x
    rw [Real.norm_eq_abs]
    refine (sup_norm_le_totalVariationForm_add_abs_zero (by
      rw [← modularCone_totalVariationForm_eq_modularDomain]
      exact coe_formDomainModule_mem _ _ x) t).trans_eq ?_
    dsimp only [p₀]; rw [norm_formDomainToLuxemburgCLM,
      luxemburgFunctional_totalVariationForm_eq, formDomainToAmbientCLM_apply]
  · rw [map_zero]
    exact tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun x ↦ le_add_of_nonneg_right (abs_nonneg _)) tendsto_comap)

private lemma ae_deriv_sub_of_ac {F G : ℝ → ℝ}
    (hF : AbsolutelyContinuousOnInterval F (-1) 1)
    (hG : AbsolutelyContinuousOnInterval G (-1) 1) :
    deriv (F - G) =ᵐ[volume.restrict (Ioc (-1 : ℝ) 1)] deriv F - deriv G := by
  rw [Filter.EventuallyEq, MeasureTheory.ae_restrict_iff' measurableSet_Ioc]
  filter_upwards [hF.ae_differentiableAt, hG.ae_differentiableAt] with t htF htG htIoc
  exact deriv_sub (htF (uIcc_neg_one_one.symm ▸ Ioc_subset_Icc_self htIoc))
    (htG (uIcc_neg_one_one.symm ▸ Ioc_subset_Icc_self htIoc))

private lemma dist_toLp_deriv_eq {f₁ f₂ : Set.Icc (-1 : ℝ) 1 → ℝ}
    (h₁ : AbsolutelyContinuousOnInterval (clampUnitInterval f₁) (-1) 1)
    (h₂ : AbsolutelyContinuousOnInterval (clampUnitInterval f₂) (-1) 1)
    (hm₁ : MemLp (deriv (clampUnitInterval f₁)) 1 (volume.restrict (Ioc (-1 : ℝ) 1)))
    (hm₂ : MemLp (deriv (clampUnitInterval f₂)) 1 (volume.restrict (Ioc (-1 : ℝ) 1))) :
    dist (hm₁.toLp (deriv (clampUnitInterval f₁))) (hm₂.toLp (deriv (clampUnitInterval f₂))) =
      (totalVariationForm (f₁ - f₂)).toReal := by
  have h12 : AbsolutelyContinuousOnInterval (clampUnitInterval (f₁ - f₂)) (-1) 1 := by
    rw [clampUnitInterval_sub]; exact ac_sub h₁ h₂
  have hae : (⇑(hm₁.toLp (deriv (clampUnitInterval f₁)) -
      hm₂.toLp (deriv (clampUnitInterval f₂)))) =ᵐ[volume.restrict (Ioc (-1 : ℝ) 1)]
      deriv (clampUnitInterval (f₁ - f₂)) :=
    (Lp.coeFn_sub _ _).trans ((hm₁.coeFn_toLp.sub hm₂.coeFn_toLp).trans
      (by simpa [clampUnitInterval_sub] using (ae_deriv_sub_of_ac h₁ h₂).symm))
  rw [dist_eq_norm, Lp.norm_def, eLpNorm_congr_ae hae, eLpNorm_one_eq_lintegral_eNorm
    h12.integrableOn_deriv_Ioc.aestronglyMeasurable,
    ← MeasureTheory.ofReal_integral_norm_eq_lintegral_eNorm h12.integrableOn_deriv_Ioc,
    totalVariationForm_of_ac h12, ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ norm_nonneg _),
    ENNReal.toReal_ofReal (intervalIntegral.integral_nonneg neg_one_le_one fun _ _ ↦ abs_nonneg _),
    intervalIntegral.integral_of_le neg_one_le_one]; rfl

private lemma abs_integral_sub_le_Ioc {h : ℝ → ℝ}
    (hh : IntervalIntegrable h volume (-1) 1) {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) :
    |∫ v in (0 : ℝ)..t, h v| ≤ ∫ v in Ioc (-1 : ℝ) 1, |h v| := by
  rw [← intervalIntegral.integral_of_le neg_one_le_one]
  rcases le_or_gt 0 t with ht0 | ht0
  · exact (intervalIntegral.abs_integral_le_integral_abs ht0).trans
      (intervalIntegral.integral_mono_interval (by norm_num) ht0 ht.2
        (Eventually.of_forall fun _ ↦ abs_nonneg _) hh.abs)
  · rw [intervalIntegral.integral_symm, abs_neg]
    exact (intervalIntegral.abs_integral_le_integral_abs ht0.le).trans
      (intervalIntegral.integral_mono_interval ht.1 ht0.le (by norm_num)
        (Eventually.of_forall fun _ ↦ abs_nonneg _) hh.abs)

/-- Completeness of $(AC([-1, 1]), \mathcal{E} + |\delta_0|)$ as `FormDomainModule`. -/
theorem completeSpace_formDomainModule_totalVariationForm :
    CompleteSpace
      (FormDomainModule isGroundedConvex_totalVariationForm totalVariationForm_even) := by
  let E := FormDomainModule isGroundedConvex_totalVariationForm totalVariationForm_even
  have hcg : (𝓤 E).IsCountablyGenerated := by
    have : (𝓝 (0 : E)).IsCountablyGenerated := by
      rw [formDomain_nhds_zero_eq_comap]; exact Filter.comap.isCountablyGenerated _ _
    exact IsUniformAddGroup.uniformity_countably_generated
  refine UniformSpace.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  let μ : Measure ℝ := volume.restrict (Ioc (-1 : ℝ) 1)
  let f : ℕ → Set.Icc (-1 : ℝ) 1 → ℝ := fun n ↦ (u n : Set.Icc (-1 : ℝ) 1 → ℝ)
  have hfac (n : ℕ) : AbsolutelyContinuousOnInterval (clampUnitInterval (f n)) (-1) 1 := by
    rw [← mem_modularDomain_totalVariationForm_iff,
      ← modularCone_totalVariationForm_eq_modularDomain]
    exact coe_formDomainModule_mem _ _ (u n)
  have hm (n : ℕ) : MemLp (deriv (clampUnitInterval (f n))) 1 μ :=
    memLp_one_iff_integrable.mpr (hfac n).integrableOn_deriv_Ioc
  let G : ℕ → Lp ℝ 1 μ := fun n ↦ (hm n).toLp (deriv (clampUnitInterval (f n)))
  have hu_pair := (cauchy_formDomainModule_iff _ _ (Filter.map u atTop)).mp hu
  have hG_cauchy : CauchySeq G := Metric.cauchySeq_iff.mpr fun ε hε ↦ by
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp
      (show CauchySeq (fun n ↦ formDomainToLuxemburgCLM _ _ (u n)) by
        simpa [CauchySeq, Filter.map_map, Function.comp_def] using hu_pair.2) ε hε
    refine ⟨N, fun m hmN n hnN ↦ ?_⟩
    rw [dist_toLp_deriv_eq (hfac m) (hfac n) (hm m) (hm n),
      ← luxemburgFunctional_totalVariationForm_eq]
    have hd := hN m hmN n hnN; rwa [dist_eq_norm, ← map_sub, norm_formDomainToLuxemburgCLM] at hd
  obtain ⟨G_lim, hG_lim⟩ := CompleteSpace.complete hG_cauchy
  let g : ℝ → ℝ := G_lim
  have hg_int_Ioc : Integrable g μ := memLp_one_iff_integrable.mp (Lp.memLp G_lim)
  have hg_int : IntervalIntegrable g volume (-1) 1 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le neg_one_le_one).mpr hg_int_Ioc
  have htend_int : Tendsto (fun n ↦ ∫ t in Ioc (-1 : ℝ) 1,
      |deriv (clampUnitInterval (f n)) t - g t|) atTop (𝓝 0) := by
    have hdist (n : ℕ) : dist (G n) G_lim =
        ∫ t in Ioc (-1 : ℝ) 1, |deriv (clampUnitInterval (f n)) t - g t| := by
      rw [dist_eq_norm, Lp.norm_def, eLpNorm_congr_ae ((Lp.coeFn_sub (G n) G_lim).trans
        ((hm n).coeFn_toLp.sub EventuallyEq.rfl)), eLpNorm_one_eq_lintegral_eNorm
        ((hfac n).integrableOn_deriv_Ioc.sub hg_int_Ioc).aestronglyMeasurable,
        ← MeasureTheory.ofReal_integral_norm_eq_lintegral_eNorm
          ((hfac n).integrableOn_deriv_Ioc.sub hg_int_Ioc),
        ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ norm_nonneg _)]; rfl
    simpa [hdist] using tendsto_iff_dist_tendsto_zero.mp hG_lim
  have hf0_cauchy : CauchySeq (fun n ↦ f n ⟨0, by norm_num⟩) := by
    have hV : @Cauchy (Set.Icc (-1 : ℝ) 1 → ℝ)
        (IsTopologicalAddGroup.rightUniformSpace (Set.Icc (-1 : ℝ) 1 → ℝ))
        (Filter.map f atTop) := by simpa [Filter.map_map, Function.comp_def, f] using hu_pair.1
    exact (show Cauchy (Filter.map f atTop) from by
      convert hV; exact IsUniformAddGroup.rightUniformSpace_eq.symm).map
        (Pi.uniformContinuous_proj _ ⟨0, by norm_num⟩)
  obtain ⟨c₀, hc₀⟩ := CompleteSpace.complete hf0_cauchy
  let F_lim : ℝ → ℝ := fun t ↦ c₀ + ∫ v in (0 : ℝ)..t, g v
  let f_lim : Set.Icc (-1 : ℝ) 1 → ℝ := fun t ↦ F_lim t.1
  have hf_lim_ac : AbsolutelyContinuousOnInterval (clampUnitInterval f_lim) (-1) 1 :=
    (ac_add (ac_const c₀) (hg_int.absolutelyContinuousOnInterval_intervalIntegral' (c := 0)
      (by rw [uIcc_neg_one_one]; norm_num))).congr
      (by rw [uIcc_neg_one_one]; exact fun t ht ↦ by simp [f_lim, ht]; rfl)
  let u_lim : E := toFormDomainModule _ _ ⟨f_lim, by
    rw [Convex.IsGroundedConvex.mem_modularConeSubmodule,
      modularCone_totalVariationForm_eq_modularDomain, mem_modularDomain_totalVariationForm_iff]
    exact hf_lim_ac⟩
  have hae_deriv_lim : deriv (clampUnitInterval f_lim) =ᵐ[μ] g := by
    refine (deriv_clampUnitInterval_ae_eq (g := F_lim) fun t ht ↦ by simp [f_lim, ht]).trans ?_
    rw [Filter.EventuallyEq, MeasureTheory.ae_restrict_iff' measurableSet_Ioc]
    filter_upwards [hg_int.ae_hasDerivAt_integral] with t ht htIoc
    simpa [F_lim] using ((ht (uIcc_neg_one_one.symm ▸ Ioc_subset_Icc_self htIoc) 0
      (by norm_num)).const_add c₀).deriv
  refine ⟨u_lim, (tendsto_formDomainModule_iff _ _).mpr ⟨tendsto_pi_nhds.mpr fun t ↦ ?_, ?_⟩⟩
  · change Tendsto (fun n ↦ f n t) atTop (𝓝 ((u_lim : Set.Icc (-1 : ℝ) 1 → ℝ) t))
    rw [coe_toFormDomainModule]
    refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun n ↦ ?_) (by simpa using (tendsto_iff_norm_sub_tendsto_zero.mp hc₀).add htend_int))
    have hsub : uIcc (0 : ℝ) t.1 ⊆ uIcc (-1 : ℝ) 1 :=
      uIcc_neg_one_one.symm ▸ uIcc_subset_Icc (by norm_num) t.2
    have hftc := ((hfac n).mono hsub).integral_deriv_eq_sub
    rw [clampUnitInterval_of_mem _ t.2, clampUnitInterval_of_mem _ (by norm_num)] at hftc
    have heq : f n t - f_lim t = (f n ⟨0, by norm_num⟩ - c₀) +
        ∫ v in (0 : ℝ)..t.1, (deriv (clampUnitInterval (f n)) v - g v) := by
      have hfn0 : f n t = f n ⟨0, by norm_num⟩ + ∫ v in (0 : ℝ)..t.1,
          deriv (clampUnitInterval (f n)) v := by change f n ⟨t.1, t.2⟩ = _; linarith
      rw [hfn0, show f_lim t = c₀ + ∫ v in (0 : ℝ)..t.1, g v from rfl,
        intervalIntegral.integral_sub ((hfac n).intervalIntegrable_deriv.mono_set hsub)
          (hg_int.mono_set hsub)]; ring
    rw [Real.norm_eq_abs, heq]; refine (abs_add_le _ _).trans ?_; gcongr
    exact abs_integral_sub_le_Ioc ((hfac n).intervalIntegrable_deriv.sub hg_int) t.2
  · refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
    filter_upwards [(Metric.tendsto_nhds.mp htend_int) ε hε] with n hn
    have hdiff : AbsolutelyContinuousOnInterval (clampUnitInterval (f n - f_lim)) (-1) 1 := by
      rw [clampUnitInterval_sub]; exact ac_sub (hfac n) hf_lim_ac
    have hae :
        deriv (clampUnitInterval (f n - f_lim)) =ᵐ[μ] deriv (clampUnitInterval (f n)) - g := by
      rw [clampUnitInterval_sub]
      exact (ae_deriv_sub_of_ac (hfac n) hf_lim_ac).trans (EventuallyEq.rfl.sub hae_deriv_lim)
    have heq : ((u_lim - u n : E) : Set.Icc (-1 : ℝ) 1 → ℝ) = -(f n - f_lim) := by
      ext t; change (u_lim : Set.Icc (-1 : ℝ) 1 → ℝ) t - f n t = -(f n t - f_lim t)
      rw [coe_toFormDomainModule]; ring
    rw [dist_comm, dist_eq_norm, ← map_sub, norm_formDomainToLuxemburgCLM,
      luxemburgFunctional_totalVariationForm_eq, heq, totalVariationForm_even,
      totalVariationForm_of_ac hdiff, ENNReal.toReal_ofReal (intervalIntegral.integral_nonneg
        neg_one_le_one fun _ _ ↦ abs_nonneg _), intervalIntegral.integral_of_le neg_one_le_one,
      MeasureTheory.integral_congr_ae (hae.mono fun _ h ↦ congrArg abs h)]
    simpa [Real.dist_eq, abs_of_nonneg (integral_nonneg fun _ ↦ abs_nonneg _)] using hn

/-- Completeness of the Luxemburg quotient space $(AC([-1, 1]) / \mathbb{R}\mathbf{1},
\mathcal{E})$. -/
theorem completeSpace_luxemburgQuotient_totalVariationForm :
    CompleteSpace
      (LuxemburgQuotient isGroundedConvex_totalVariationForm totalVariationForm_even) := by
  let M := Convex.IsGroundedConvex.modularConeSubmodule
    isGroundedConvex_totalVariationForm totalVariationForm_even
  let E := FormDomainModule isGroundedConvex_totalVariationForm totalVariationForm_even
  refine UniformSpace.complete_of_cauchySeq_tendsto fun w hw ↦ ?_
  choose y hy using fun n ↦
    surjective_mkLuxemburgQuotient isGroundedConvex_totalVariationForm totalVariationForm_even (w n)
  let z : ℕ → M := fun n ↦ y n - ⟨Function.const _ ((y n).1 ⟨0, by norm_num⟩), by
    rw [Convex.IsGroundedConvex.mem_modularConeSubmodule,
      modularCone_totalVariationForm_eq_modularDomain, mem_modularDomain_totalVariationForm_iff,
      clampUnitInterval_const]; exact ac_const _⟩
  have hz_mk (n : ℕ) :
      mkLuxemburgQuotient isGroundedConvex_totalVariationForm totalVariationForm_even (z n) =
        w n := by
    dsimp only [z]; rw [map_sub, sub_eq_self.mpr (by
      rw [mkLuxemburgQuotient_eq_zero_iff,
        ← mem_luxemburgKernelSubmodule_iff isGroundedConvex_totalVariationForm
          totalVariationForm_even,
        luxemburgKernelSubmodule_totalVariationForm_eq_const, mem_constSubmodule_iff]
      exact ⟨_, rfl⟩), hy n]
  have hz0 (n : ℕ) : (z n).1 ⟨0, by norm_num⟩ = 0 := sub_self _
  let u : ℕ → E := fun n ↦ toFormDomainModule _ _ (z n)
  have hu_mod (k : ℕ) : (u k).toModular = z k := by
    rw [← toModular_symm_toFormDomainModule]; exact (toFormDomainModule _ _).symm_apply_apply _
  have hu_cauchy : CauchySeq u := by
    rw [CauchySeq]; refine (cauchy_formDomainModule_iff _ _ _).mpr ⟨?_, ?_⟩
    · have : Nonempty (Set.Icc (-1 : ℝ) 1) := ⟨⟨0, by norm_num⟩⟩
      have hV : Cauchy (Filter.map (fun n ↦ (u n : Set.Icc (-1 : ℝ) 1 → ℝ)) atTop) := by
        rw [cauchy_pi_iff]; intro t; refine Metric.cauchySeq_iff.mpr fun ε hε ↦ ?_
        obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hw ε hε; refine ⟨N, fun m hm n hn ↦ ?_⟩
        have hsub := abs_sub_le_totalVariationForm (by
          rw [← modularCone_totalVariationForm_eq_modularDomain,
            ← Convex.IsGroundedConvex.mem_modularConeSubmodule _ _]
          exact (z m - z n).2) ⟨0, by norm_num⟩ t
        have hnorm : dist (w m) (w n) = (totalVariationForm (z m - z n).1).toReal := by
          rw [dist_eq_norm, ← hz_mk m, ← hz_mk n, ← map_sub, norm_mkLuxemburgQuotient _ _,
            luxemburgFunctional_totalVariationForm_eq]
        dsimp only [Function.eval]
        rw [Real.dist_eq, coe_toFormDomainModule, coe_toFormDomainModule,
          show (z m).1 t - (z n).1 t = (z m - z n).1 t - (z m - z n).1 ⟨0, by norm_num⟩ by
            simp [hz0 m, hz0 n]]
        exact (hsub.trans hnorm.symm.le).trans_lt (hN m hm n hn)
      convert hV; · exact IsUniformAddGroup.rightUniformSpace_eq
      · rw [Filter.map_map]
        exact Filter.map_congr (Eventually.of_forall fun k ↦ formDomainToAmbientCLM_apply _ _ _)
    · simpa [CauchySeq, Filter.map_map, Function.comp_def] using
        (Metric.cauchySeq_iff.mpr fun ε hε ↦ by
          obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hw ε hε; refine ⟨N, fun m hm n hn ↦ ?_⟩
          rw [dist_eq_norm, ← map_sub, ← norm_formDomainToQuotientCLM, map_sub,
            formDomainToQuotientCLM_apply, hu_mod m, hz_mk m, formDomainToQuotientCLM_apply,
            hu_mod n, hz_mk n, ← dist_eq_norm]; exact hN m hm n hn :
          CauchySeq (fun n ↦ formDomainToLuxemburgCLM
            isGroundedConvex_totalVariationForm totalVariationForm_even (u n)))
  obtain ⟨u_lim, hu_lim⟩ := completeSpace_formDomainModule_totalVariationForm.complete hu_cauchy
  refine ⟨formDomainToQuotientCLM _ _ u_lim,
    (((formDomainToQuotientCLM _ _).continuous.tendsto u_lim).comp hu_lim).congr fun n ↦
      by change formDomainToQuotientCLM _ _ (u n) = w n
         rw [formDomainToQuotientCLM_apply, hu_mod n, hz_mk n]⟩

/-- By positive $1$-homogeneity, `totalVariationForm` is radially left-continuous. -/
theorem isLeftContinuous_totalVariationForm : Convex.IsLeftContinuous totalVariationForm := by
  rw [Convex.isLeftContinuous_iff]; intro f
  refine Tendsto.congr' (Eventually.mono (Ioo_mem_nhdsLT zero_lt_one) fun r hr ↦
    ((isPosHomogeneous_totalVariationForm.smul f hr.1.le).trans (by rw [Real.rpow_one])).symm) ?_
  rcases eq_or_ne (totalVariationForm f) ⊤ with htop | hfin
  · rw [htop]; exact tendsto_nhds_of_eventually_eq (Eventually.mono (Ioo_mem_nhdsLT zero_lt_one)
      fun r hr ↦ ENNReal.mul_top (ENNReal.ofReal_pos.mpr hr.1).ne')
  · simpa using (ENNReal.Tendsto.mul_const (ENNReal.continuous_ofReal.tendsto 1)
      (Or.inr hfin)).mono_left nhdsWithin_le_nhds

end CompletenessAndLeftContinuity

/-! ### 5. Tent Sequence and Failure of Lower Semicontinuity -/

section FailureOfLSC

/-- Tent-like sequence $f_n(t) = \mathbf{1}_{[1/n, 1]}(t) + n t \mathbf{1}_{[0, 1/n)}(t)$ on
$[-1, 1]$ (set to $0$ for $n = 0$). -/
def tentSeq (n : ℕ) (t : Set.Icc (-1 : ℝ) 1) : ℝ :=
  if n = 0 then 0 else if 1 / (n : ℝ) ≤ t.1 then 1
  else if 0 ≤ t.1 then (n : ℝ) * t.1 else 0

theorem tentSeq_def (n : ℕ) :
    tentSeq n = fun t ↦ if n = 0 then 0 else if 1 / (n : ℝ) ≤ t.1 then 1
      else if 0 ≤ t.1 then (n : ℝ) * t.1 else 0 := by rfl

/-- Indicator function $\mathbf{1}_{(0, 1]}$ on $[-1, 1]$. -/
def indicatorIocZeroOne (t : Set.Icc (-1 : ℝ) 1) : ℝ := if 0 < t.1 then 1 else 0

theorem indicatorIocZeroOne_def :
    indicatorIocZeroOne = fun t : Set.Icc (-1 : ℝ) 1 ↦ if 0 < t.1 then 1 else 0 := by rfl

@[simp, grind =]
theorem indicatorIocZeroOne_apply (t : Set.Icc (-1 : ℝ) 1) :
    indicatorIocZeroOne t = if 0 < t.1 then 1 else 0 := by rfl

private lemma clampUnitInterval_tentSeq_eq {n : ℕ} (hn : 1 ≤ n) (t : ℝ) :
    clampUnitInterval (tentSeq n) t = max 0 (min 1 ((n : ℝ) * t)) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have h1le : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hne : n ≠ 0 := Nat.one_le_iff_ne_zero.mp hn
  have h1n : (1 : ℝ) / n ≤ 1 := div_le_one_of_le₀ h1le hn_pos.le
  rcases le_or_gt t (-1) with ht_le | ht_gt
  · have hnt : (n : ℝ) * t ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hn_pos.le (by linarith)
    rw [clampUnitInterval_of_le_neg_one _ ht_le, tentSeq, ite_eq_right_iff.mpr fun h ↦ absurd h hne,
      ite_eq_right_iff.mpr fun h ↦ absurd h (by linarith [show (0 : ℝ) < 1 / n by positivity]),
      ite_eq_right_iff.mpr fun (h : (0 : ℝ) ≤ -1) ↦ absurd h (by norm_num),
      min_eq_right (hnt.trans zero_le_one), max_eq_left hnt]
  · rcases le_or_gt 1 t with ht_ge | ht_lt
    · have hnt1 : 1 ≤ (n : ℝ) * t := one_mul (1 : ℝ) ▸ mul_le_mul h1le ht_ge zero_le_one hn_pos.le
      rw [clampUnitInterval_of_one_le _ ht_ge, tentSeq, ite_eq_right_iff.mpr fun h ↦ absurd h hne,
        ite_eq_left_iff.mpr fun h ↦ absurd h1n h, min_eq_left hnt1, max_eq_right zero_le_one]
    · rw [clampUnitInterval_of_mem _ ⟨ht_gt.le, ht_lt.le⟩, tentSeq,
        ite_eq_right_iff.mpr fun h ↦ absurd h hne]
      split_ifs with h1 h2
      · rw [min_eq_left ((div_le_iff₀' hn_pos).mp h1), max_eq_right zero_le_one]
      · rw [min_eq_right ((lt_div_iff₀' hn_pos).mp (not_le.mp h1)).le,
          max_eq_right (mul_nonneg hn_pos.le h2)]
      · have hnt0 : (n : ℝ) * t ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hn_pos.le (not_le.mp h2).le
        rw [min_eq_right (hnt0.trans zero_le_one), max_eq_left hnt0]

/-- Each `tentSeq n` ($n \ge 1$) is absolutely continuous on $[-1, 1]$. -/
theorem tentSeq_ac {n : ℕ} (hn : 1 ≤ n) :
    AbsolutelyContinuousOnInterval (clampUnitInterval (tentSeq n)) (-1) 1 := by
  let F : ℝ → ℝ := clampUnitInterval (tentSeq n)
  let F' : ℝ → ℝ := fun t ↦ if 0 ≤ t ∧ t < 1 / (n : ℝ) then (n : ℝ) else 0
  have hcont : ContinuousOn F (uIcc (-1) 1) := by
    rw [show F = fun t ↦ max 0 (min 1 ((n : ℝ) * t)) from funext (clampUnitInterval_tentSeq_eq hn)]
    exact (continuous_const.max (continuous_const.min
      (continuous_const.mul continuous_id))).continuousOn
  have hderiv : ∀ t ∈ Ioo (min (-1 : ℝ) 1) (max (-1 : ℝ) 1) \ {(0 : ℝ), 1 / (n : ℝ)},
      HasDerivAt F (F' t) t := by
    intro t ⟨_, hts⟩
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    rcases lt_or_gt_of_ne (fun h ↦ hts (by simp [h]) : t ≠ 0) with hlt0 | hgt0
    · simp only [F', not_and_of_not_left _ (not_le_of_gt hlt0), ↓reduceIte]
      exact (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq
        (Eventually.mono (Iio_mem_nhds hlt0) fun x hx ↦ by
          have hx0 : (n : ℝ) * x ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hn_pos.le hx.le
          simp [F, clampUnitInterval_tentSeq_eq hn, min_eq_right (hx0.trans zero_le_one), hx0])
    · rcases lt_or_gt_of_ne (fun h ↦ hts (by simp [h]) : t ≠ 1 / (n : ℝ)) with hlt1 | hgt1
      · simp only [F', hgt0.le, hlt1, and_self, ↓reduceIte]
        have hd : HasDerivAt (fun x : ℝ ↦ (n : ℝ) * x) (n : ℝ) t := by
          simpa using (hasDerivAt_id t).const_mul (n : ℝ)
        exact hd.congr_of_eventuallyEq (Eventually.mono (Ioo_mem_nhds hgt0 hlt1) fun x hx ↦ by
          simp [F, clampUnitInterval_tentSeq_eq hn,
            min_eq_right ((lt_div_iff₀' hn_pos).mp hx.2).le, mul_nonneg hn_pos.le hx.1.le])
      · simp only [F', not_and.mpr fun _ ↦ not_lt_of_ge hgt1.le, ↓reduceIte]
        exact (hasDerivAt_const t (1 : ℝ)).congr_of_eventuallyEq
          (Eventually.mono (Ioi_mem_nhds hgt1) fun x hx ↦ by
            simp [F, clampUnitInterval_tentSeq_eq hn, min_eq_left ((div_le_iff₀' hn_pos).mp hx.le)])
  exact hcont.absolutelyContinuousOnInterval_of_hasDerivAt_off_countable
    ((Set.finite_singleton _).insert _).countable hderiv (by
      rw [show F' = Set.indicator (Set.Ico (0 : ℝ) (1 / (n : ℝ))) (fun _ ↦ (n : ℝ)) from by
        ext t; simp [F', Set.indicator_apply, Set.mem_Ico]]
      exact (intervalIntegrable_iff_integrableOn_Ioc_of_le neg_one_le_one).mpr
        ((integrableOn_const (hs := measure_Ioc_lt_top.ne)).indicator measurableSet_Ico))

/-- Each tent function satisfies $\mathcal{E}(f_n) \le 1$ for $n \ge 1$. -/
theorem totalVariationForm_tentSeq_le_one {n : ℕ} (hn : 1 ≤ n) :
    totalVariationForm (tentSeq n) ≤ 1 := by
  rw [totalVariationForm_of_ac (tentSeq_ac hn)]
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hmono : Monotone (clampUnitInterval (tentSeq n)) := fun a b hab ↦ by
    simp only [clampUnitInterval_tentSeq_eq hn]
    exact max_le_max le_rfl (min_le_min le_rfl (mul_le_mul_of_nonneg_left hab hn_pos.le))
  have habs : (fun t ↦ |deriv (clampUnitInterval (tentSeq n)) t|) =
      deriv (clampUnitInterval (tentSeq n)) := by ext t; exact abs_of_nonneg hmono.deriv_nonneg
  have h1 : (1 : ℝ) ≤ (n : ℝ) * 1 := by simpa using (by exact_mod_cast hn : (1 : ℝ) ≤ n)
  have h0 : (n : ℝ) * (-1 : ℝ) ≤ 0 := by linarith
  rw [habs, (tentSeq_ac hn).integral_deriv_eq_sub, clampUnitInterval_tentSeq_eq hn,
    clampUnitInterval_tentSeq_eq hn, min_eq_left h1, max_eq_right zero_le_one,
    min_eq_right (h0.trans zero_le_one), max_eq_left h0, sub_zero, ENNReal.ofReal_one]

/-- Pointwise convergence of the tent sequence $f_n$ to $\mathbf{1}_{(0, 1]}$ in
$[-1, 1] \to \mathbb{R}$. -/
theorem tendsto_tentSeq_indicator : Tendsto tentSeq atTop (𝓝 indicatorIocZeroOne) := by
  refine tendsto_pi_nhds.mpr fun t ↦ ?_; rw [indicatorIocZeroOne_apply]
  rcases le_or_gt t.1 0 with ht0 | ht0
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h ht0.not_gt]
    refine tendsto_nhds_of_eventually_eq (Eventually.mono (eventually_ge_atTop 1) fun n hn ↦ ?_)
    have hne : n ≠ 0 := Nat.one_le_iff_ne_zero.mp hn
    have : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    rw [tentSeq, ite_eq_right_iff.mpr fun h ↦ absurd h hne,
      ite_eq_right_iff.mpr fun h ↦ absurd h (by linarith [show (0 : ℝ) < 1 / n by positivity])]
    split_ifs with h2; · rw [le_antisymm ht0 h2, mul_zero]
    · rfl
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd ht0 h]
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt ht0
    refine tendsto_nhds_of_eventually_eq
      (Eventually.mono (eventually_ge_atTop (N + 1)) fun n hn ↦ ?_)
    have hne : n ≠ 0 := Nat.one_le_iff_ne_zero.mp (by omega)
    have hle : 1 / (n : ℝ) ≤ t.1 :=
      (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hn)).trans hN.le
    rw [tentSeq, ite_eq_right_iff.mpr fun h ↦ absurd h hne,
      ite_eq_left_iff.mpr fun h ↦ absurd hle h]

/-- The indicator function $\mathbf{1}_{(0, 1]}$ is not absolutely continuous on $[-1, 1]$. -/
theorem not_ac_indicator_Ioc_zero_one :
    ¬ AbsolutelyContinuousOnInterval (clampUnitInterval indicatorIocZeroOne) (-1) 1 := by
  intro hac; have hcont := hac.continuousOn; rw [uIcc_neg_one_one] at hcont
  let x : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1)
  have hx_mem (k : ℕ) : x k ∈ Icc (-1 : ℝ) 1 :=
    ⟨by linarith [show (0 : ℝ) < x k by positivity],
     div_le_one_of_le₀ (by linarith) (by positivity)⟩
  have h1 : Tendsto (fun k ↦ clampUnitInterval indicatorIocZeroOne (x k)) atTop (𝓝 1) :=
    tendsto_nhds_of_eventually_eq (Eventually.of_forall fun k ↦ by
      simp [clampUnitInterval_of_mem _ (hx_mem k), show (0 : ℝ) < x k by positivity])
  have h0 : Tendsto (fun k ↦ clampUnitInterval indicatorIocZeroOne (x k)) atTop (𝓝 0) :=
    (show clampUnitInterval indicatorIocZeroOne 0 = 0 by
      rw [clampUnitInterval_of_mem _ (by norm_num), indicatorIocZeroOne_apply]; norm_num) ▸
      (hcont 0 (by norm_num)).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          tendsto_one_div_add_atTop_nhds_zero_nat (Eventually.of_forall hx_mem))
  exact one_ne_zero (tendsto_nhds_unique h1 h0)

/-- The indicator function $\mathbf{1}_{(0, 1]}$ has $\mathcal{E}(\mathbf{1}_{(0, 1]}) = \infty$. -/
theorem totalVariationForm_indicator_eq_top : totalVariationForm indicatorIocZeroOne = ⊤ :=
  totalVariationForm_of_not_ac not_ac_indicator_Ioc_zero_one

/-- `totalVariationForm` is not sequentially lower semicontinuous with respect to pointwise
convergence on $[-1, 1] \to \mathbb{R}$. -/
theorem not_seqLowerSemicontinuous_totalVariationForm :
    ¬ SeqLowerSemicontinuous totalVariationForm := fun hseq ↦ by
  have hle := (seqLowerSemicontinuous_iff totalVariationForm).mp hseq tentSeq indicatorIocZeroOne
    tendsto_tentSeq_indicator
  have hlim : liminf (fun n ↦ totalVariationForm (tentSeq n)) atTop ≤ 1 :=
    Filter.liminf_le_of_frequently_le (Eventually.frequently
      (eventually_atTop.mpr ⟨1, fun n hn ↦ totalVariationForm_tentSeq_le_one hn⟩))
  exact absurd (top_le_iff.mp
    (by simpa [totalVariationForm_indicator_eq_top] using hle.trans hlim)) ENNReal.one_ne_top

/-- `totalVariationForm` is not lower semicontinuous with respect to pointwise convergence on
$[-1, 1] \to \mathbb{R}$. -/
theorem not_lowerSemicontinuous_totalVariationForm : ¬ LowerSemicontinuous totalVariationForm :=
  fun hlsc ↦ not_seqLowerSemicontinuous_totalVariationForm
    (Papers.arxiv_2507_03426.LowerSemicontinuous.seqLowerSemicontinuous hlsc)

/-- Failure of the non-reflexive converse equivalence: `totalVariationForm` is grounded convex,
symmetric, positively $1$-homogeneous (with Luxemburg functional equal to itself), satisfies
$R(t, s) \le 1 < \infty$ and $\ker \|\cdot\|_L = \mathbb{R} \cdot \mathbf{1}$, has complete
form topology and complete Luxemburg quotient Banach space, and is radially left-continuous, yet
is neither lower semicontinuous nor sequentially lower semicontinuous. -/
theorem example3_13_failure_of_equivalence :
    Convex.IsGroundedConvex totalVariationForm ∧
      (∀ f, totalVariationForm (-f) = totalVariationForm f) ∧
      Convex.IsPosHomogeneous 1 totalVariationForm ∧
      Convex.luxemburgFunctional totalVariationForm = totalVariationForm ∧
      (∀ t s : Set.Icc (-1 : ℝ) 1, elementaryResistance totalVariationForm t s ≤ 1) ∧
      luxemburgKernelSubmodule isGroundedConvex_totalVariationForm totalVariationForm_even =
        constSubmodule (Set.Icc (-1 : ℝ) 1) ∧
      CompleteSpace (FormDomainModule isGroundedConvex_totalVariationForm totalVariationForm_even) ∧
      CompleteSpace
        (LuxemburgQuotient isGroundedConvex_totalVariationForm totalVariationForm_even) ∧
      Convex.IsLeftContinuous totalVariationForm ∧
      ¬ LowerSemicontinuous totalVariationForm ∧
      ¬ SeqLowerSemicontinuous totalVariationForm :=
  ⟨isGroundedConvex_totalVariationForm, totalVariationForm_even,
   isPosHomogeneous_totalVariationForm, luxemburgFunctional_totalVariationForm_eq,
   elementaryResistance_totalVariationForm_le_one,
   luxemburgKernelSubmodule_totalVariationForm_eq_const,
   completeSpace_formDomainModule_totalVariationForm,
   completeSpace_luxemburgQuotient_totalVariationForm, isLeftContinuous_totalVariationForm,
   not_lowerSemicontinuous_totalVariationForm, not_seqLowerSemicontinuous_totalVariationForm⟩

end FailureOfLSC

end Papers.arxiv_2507_03426
