module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fred J. Hickernell, Nathan Kirk, Aleksei G.
   Sorokin, "Quasi-Monte Carlo Methods: What, Why, and How?", arXiv:2502.03644,
   https://arxiv.org/abs/2502.03644. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.Discrepancy.Centered
public import Papers.arxiv_2502_03644.Discrepancy

import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Pi
import TauCeti.LinearAlgebra.Matrix.PosSemidef

/-!
# Centered Discrepancy, Coordinate Weights, Filtered Kernels, and Source Discrepancies

Formalization of Sections 5.2 ("The Centered Discrepancy"), 5.3 ("Coordinate weights"), and the
weighted centered kernel specialization of Section 5.4 ("Discrepancies for Lattices and Digital
Nets") of Fred J. Hickernell, Nathan Kirk, and Aleksei G. Sorokin, *Quasi-Monte Carlo Methods:
What, Why, and How?* (`arXiv:2502.03644`), proved under standard Lean axioms.

## Main declarations

* `centeredKernel1D`, `weightedCenteredKernel`, `centeredKernel`: one-dimensional and
  $d$-dimensional weighted and unweighted centered reproducing kernels, symmetry, reflection
  invariance about $1 / 2$, and continuity.
* `isStrictlyPosDefKernel_centeredKernel1D`, `isStrictlyPosDefKernel_weightedCenteredKernel`,
  `isStrictlyPosDefKernel_weightedCenteredKernel_unitCube`, `isStrictlyPosDefKernel_centeredKernel`,
  `posSemidef_centeredKernel1D`, `posSemidef_weightedCenteredKernel`,
  `integrable_kolmogorovFeature_weightedCenteredKernel`, `weightedCenteredOneH`,
  `abs_rkhsCubatureError_weightedCenteredKernel_le`: strict positive definiteness, positive
  semidefiniteness for arbitrary weights, canonical RKHS constant function, and concrete
  intended-domain worst-case cubature error bound.
* `centeredSobolevInner1D`, `centeredKernel1D_deriv`, `hasDerivAt_centeredKernel1D`,
  `centeredSobolevInner1D_reproducing`, `weightedCenteredSobolevInner`,
  `weightedCenteredVariation`, `weightedCenteredVariation_eq_sInf_shift`, `tensorMixedDeriv`,
  `weightedCenteredSobolevInner_reproducing_prod`: anchored Sobolev inner products, variation, and
  reproducing property.
* `integral_centeredKernel1D_left`, `integral_integral_centeredKernel1D`,
  `integral_centeredKernel1D_diag`, `integral_weightedCenteredKernel_left`,
  `integral_integral_weightedCenteredKernel`, `integral_weightedCenteredKernel_diag`,
  `kernelNullDiscrepancy_weightedCenteredKernel`, `kernelNullDiscrepancy_centeredKernel`,
  `kernelDiscrepancySq_weightedCenteredKernel`, `kernelDiscrepancySq_centeredKernel`,
  `kernelDiscrepancySq_centeredKernel_eq_l2CenteredDiscrepancySq`,
  `integral_kernelDiscrepancySq_weightedCenteredKernel_iid`,
  `integral_kernelDiscrepancySq_centeredKernel_iid`: closed-form integrals, squared discrepancies,
  exact bridge to `NumberTheory.Discrepancy.l2CenteredDiscrepancySq`, and i.i.d. expectations.
* `filteredKernel_centeredKernel1D`, `filteredKernel_weightedCenteredKernel`,
  `integral_filteredKernel_weightedCenteredKernel`,
  `integral_kernelDiscrepancySq_shiftedLattice_weightedCenteredKernel`: shift-filtered weighted
  centered kernel and $\mathcal{O}(dn)$ randomly shifted lattice mean-squared discrepancy.
* `erratum_ctrdisc_exponent_counterexample`, `erratum_wtctr_inner_weight_counterexample`,
  `erratum_wtctrvariation_empty_subset_counterexample`,
  `erratum_wtctrdisc_outer_power_counterexample`: compiling counterexamples for typographical
  discrepancies in `arXiv:2502.03644`.

## Source correspondence

`HickernellMCQMC2024_QMCTutorialarxiv.tex` (`arXiv:2502.03644`):
* Section 5.2 (`\eqref{eq:ctrkernel}`, anchored Sobolev inner product, 1D reproducing property,
  strict positive definiteness, `\eqref{eq:ctrdisc}`): `centeredKernel1D`, `centeredKernel`,
  `isStrictlyPosDefKernel_centeredKernel`, `centeredSobolevInner1D_reproducing`,
  `kernelDiscrepancySq_centeredKernel`,
  `kernelDiscrepancySq_centeredKernel_eq_l2CenteredDiscrepancySq`.
* Section 5.3 (`\label{sec:coordwts}`, `\eqref{eq:wtctrkernel}`, `\eqref{eq:wtctrvariation}`,
  `\eqref{eq:wt-ctrdisc}`, `\eqref{eq:discIID}`): `weightedCenteredKernel`,
  `kernelNullDiscrepancy_weightedCenteredKernel`, `weightedCenteredSobolevInner`,
  `weightedCenteredVariation`, `weightedCenteredSobolevInner_reproducing_prod`,
  `kernelDiscrepancySq_weightedCenteredKernel`,
  `integral_kernelDiscrepancySq_weightedCenteredKernel_iid`.
* Section 5.4 (`\label{sec:latticenetdis}`, lines 760–767): `filteredKernel_weightedCenteredKernel`,
  `integral_filteredKernel_weightedCenteredKernel`,
  `integral_kernelDiscrepancySq_shiftedLattice_weightedCenteredKernel`.

## Formalization Notes

See `README.md#formalization-notes` for details on the typographical formulas in equations
`\eqref{eq:ctrdisc}`, `\eqref{eq:wtctrvariation}`, `\eqref{eq:wt-ctrdisc}`, and line 694 of
`arXiv:2502.03644`, witnessed by `erratum_ctrdisc_exponent_counterexample`,
`erratum_wtctr_inner_weight_counterexample`,
`erratum_wtctrvariation_empty_subset_counterexample`, and
`erratum_wtctrdisc_outer_power_counterexample`.
-/

public section

open MeasureTheory ProbabilityTheory Set Function PaperLib
open scoped BigOperators InnerProductSpace Topology Kronecker Matrix

namespace Papers.arxiv_2502_03644

/-! ### 1. Weighted and Unweighted Centered Reproducing Kernels -/

/-- One-dimensional coordinate-weighted centered reproducing kernel
$k_\gamma(t, x) = 1 + \frac{\gamma^2}{2}\bigl(|t - 1/2| + |x - 1/2| - |t - x|\bigr)$. -/
noncomputable def centeredKernel1D (γ t x : ℝ) : ℝ :=
  1 + (γ ^ 2 / 2) * (|t - 1 / 2| + |x - 1 / 2| - |t - x|)

theorem centeredKernel1D_def (γ : ℝ) :
    centeredKernel1D γ = fun t x ↦ 1 + (γ ^ 2 / 2) * (|t - 1 / 2| + |x - 1 / 2| - |t - x|) := by
  rfl

@[simp, grind =] theorem centeredKernel1D_apply (γ t x : ℝ) :
    centeredKernel1D γ t x = 1 + (γ ^ 2 / 2) * (|t - 1 / 2| + |x - 1 / 2| - |t - x|) := by rfl

/-- Symmetry $k_\gamma(t, x) = k_\gamma(x, t)$ of `centeredKernel1D`. -/
theorem centeredKernel1D_symm (γ t x : ℝ) :
    centeredKernel1D γ t x = centeredKernel1D γ x t := by
  simp only [centeredKernel1D_apply, abs_sub_comm t x]; ring

/-- Reflection symmetry $k_\gamma(1 - t, 1 - x) = k_\gamma(t, x)$ about $1 / 2$. -/
theorem centeredKernel1D_one_sub (γ t x : ℝ) :
    centeredKernel1D γ (1 - t) (1 - x) = centeredKernel1D γ t x := by
  have ht : |1 - t - 1 / 2| = |t - 1 / 2| := by
    rw [show 1 - t - 1 / 2 = -(t - 1 / 2) by ring, abs_neg]
  have hx : |1 - x - 1 / 2| = |x - 1 / 2| := by
    rw [show 1 - x - 1 / 2 = -(x - 1 / 2) by ring, abs_neg]
  have htx : |(1 - t) - (1 - x)| = |t - x| := by
    rw [show (1 - t) - (1 - x) = -(t - x) by ring, abs_neg]
  simp only [centeredKernel1D_apply, ht, hx, htx]

theorem centeredKernel1D_half_left (γ x : ℝ) :
    centeredKernel1D γ (1 / 2) x = 1 := by
  rw [centeredKernel1D_apply, sub_self, abs_zero, zero_add, abs_sub_comm (1 / 2 : ℝ) x, sub_self,
    mul_zero, add_zero]

theorem centeredKernel1D_half_right (γ t : ℝ) :
    centeredKernel1D γ t (1 / 2) = 1 := by
  rw [centeredKernel1D_apply, sub_self, abs_zero, add_zero, sub_self, mul_zero, add_zero]

theorem centeredKernel1D_diag (γ x : ℝ) :
    centeredKernel1D γ x x = 1 + γ ^ 2 * |x - 1 / 2| := by
  simp only [centeredKernel1D_apply, sub_self, abs_zero, sub_zero]; ring

theorem centeredKernel1D_zero_weight (t x : ℝ) :
    centeredKernel1D 0 t x = 1 := by
  simp [centeredKernel1D_apply]

/-- Joint continuity of `centeredKernel1D γ` on $\mathbb{R} \times \mathbb{R}$. -/
theorem continuous_centeredKernel1D (γ : ℝ) :
    Continuous fun p : ℝ × ℝ ↦ centeredKernel1D γ p.1 p.2 := by
  simp only [centeredKernel1D_apply]; fun_prop

/-- $d$-dimensional coordinate-weighted centered reproducing kernel
$K_{\boldsymbol{\gamma}}(\boldsymbol{t}, \boldsymbol{x}) = \prod_{\ell=1}^d k_{\gamma_\ell}(t_\ell,
x_\ell)$. -/
noncomputable def weightedCenteredKernel {d : ℕ} (γ : Fin d → ℝ) (t x : Fin d → ℝ) : ℝ :=
  ∏ ℓ : Fin d, centeredKernel1D (γ ℓ) (t ℓ) (x ℓ)

theorem weightedCenteredKernel_def {d : ℕ} (γ : Fin d → ℝ) :
    weightedCenteredKernel γ = fun t x ↦ ∏ ℓ : Fin d, centeredKernel1D (γ ℓ) (t ℓ) (x ℓ) := by rfl

@[simp, grind =] theorem weightedCenteredKernel_apply {d : ℕ} (γ : Fin d → ℝ) (t x : Fin d → ℝ) :
    weightedCenteredKernel γ t x = ∏ ℓ : Fin d, centeredKernel1D (γ ℓ) (t ℓ) (x ℓ) := by rfl

/-- Symmetry of `weightedCenteredKernel`. -/
theorem weightedCenteredKernel_symm {d : ℕ} (γ : Fin d → ℝ) (t x : Fin d → ℝ) :
    weightedCenteredKernel γ t x = weightedCenteredKernel γ x t :=
  Finset.prod_congr rfl fun ℓ _ ↦ centeredKernel1D_symm (γ ℓ) (t ℓ) (x ℓ)

/-- Reflection invariance of `weightedCenteredKernel` across the midpoint $1 / 2$ in coordinate
$\ell$. -/
theorem weightedCenteredKernel_reflect_coord {d : ℕ} (γ : Fin d → ℝ) (t x : Fin d → ℝ)
    (ℓ : Fin d) :
    weightedCenteredKernel γ (Function.update t ℓ (1 - t ℓ)) (Function.update x ℓ (1 - x ℓ)) =
      weightedCenteredKernel γ t x := by
  rw [weightedCenteredKernel_apply, weightedCenteredKernel_apply]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  by_cases hj : j = ℓ
  · subst hj; rw [Function.update_self, Function.update_self, centeredKernel1D_one_sub]
  · rw [Function.update_of_ne hj, Function.update_of_ne hj]

theorem weightedCenteredKernel_half_left {d : ℕ} (γ : Fin d → ℝ)
    (x : Fin d → ℝ) : weightedCenteredKernel γ (fun _ ↦ 1 / 2) x = 1 := by
  rw [weightedCenteredKernel_apply]
  exact Finset.prod_eq_one fun ℓ _ ↦ centeredKernel1D_half_left (γ ℓ) (x ℓ)

theorem weightedCenteredKernel_half_right {d : ℕ} (γ : Fin d → ℝ)
    (t : Fin d → ℝ) : weightedCenteredKernel γ t (fun _ ↦ 1 / 2) = 1 := by
  rw [weightedCenteredKernel_apply]
  exact Finset.prod_eq_one fun ℓ _ ↦ centeredKernel1D_half_right (γ ℓ) (t ℓ)

/-- Joint continuity of `weightedCenteredKernel γ` on $\mathbb{R}^d \times \mathbb{R}^d$. -/
theorem continuous_weightedCenteredKernel {d : ℕ} (γ : Fin d → ℝ) :
    Continuous (Function.uncurry (weightedCenteredKernel γ)) := by
  rw [show Function.uncurry (weightedCenteredKernel γ) =
      fun p : (Fin d → ℝ) × (Fin d → ℝ) ↦ ∏ ℓ : Fin d, centeredKernel1D (γ ℓ) (p.1 ℓ) (p.2 ℓ)
      from funext fun _ ↦ rfl]
  refine continuous_finsetProd _ fun ℓ _ ↦ ?_
  simpa only [centeredKernel1D_apply] using (by fun_prop :
    Continuous fun p : (Fin d → ℝ) × (Fin d → ℝ) ↦
      1 + (γ ℓ ^ 2 / 2) * (|p.1 ℓ - 1 / 2| + |p.2 ℓ - 1 / 2| - |p.1 ℓ - p.2 ℓ|))

/-- Continuity of `Function.uncurry (weightedCenteredKernel γ)` on $[0, 1]^d \times [0, 1]^d$. -/
theorem continuousOn_uncurry_weightedCenteredKernel {d : ℕ} (γ : Fin d → ℝ) :
    ContinuousOn (Function.uncurry (weightedCenteredKernel γ))
      (Set.Icc (0 : Fin d → ℝ) 1 ×ˢ Set.Icc (0 : Fin d → ℝ) 1) :=
  (continuous_weightedCenteredKernel γ).continuousOn

/-- Unweighted $d$-dimensional centered reproducing kernel, obtained from
`weightedCenteredKernel` at unit weights $\gamma_\ell = 1$. -/
noncomputable def centeredKernel (d : ℕ) (t x : Fin d → ℝ) : ℝ :=
  weightedCenteredKernel (fun _ ↦ 1) t x

theorem centeredKernel_def (d : ℕ) :
    centeredKernel d = weightedCenteredKernel (fun _ : Fin d ↦ 1) := by rfl

@[simp, grind =] theorem centeredKernel_apply (d : ℕ) (t x : Fin d → ℝ) :
    centeredKernel d t x =
      ∏ ℓ : Fin d, (1 + (1 / 2 : ℝ) * (|t ℓ - 1 / 2| + |x ℓ - 1 / 2| - |t ℓ - x ℓ|)) := by
  simp [centeredKernel_def]

theorem centeredKernel_symm (d : ℕ) (t x : Fin d → ℝ) :
    centeredKernel d t x = centeredKernel d x t :=
  weightedCenteredKernel_symm _ t x

theorem centeredKernel_reflect_coord (d : ℕ) (t x : Fin d → ℝ) (ℓ : Fin d) :
    centeredKernel d (Function.update t ℓ (1 - t ℓ)) (Function.update x ℓ (1 - x ℓ)) =
      centeredKernel d t x :=
  weightedCenteredKernel_reflect_coord _ t x ℓ

theorem continuous_centeredKernel (d : ℕ) : Continuous (Function.uncurry (centeredKernel d)) :=
  continuous_weightedCenteredKernel _

theorem continuousOn_uncurry_centeredKernel (d : ℕ) :
    ContinuousOn (Function.uncurry (centeredKernel d))
      (Set.Icc (0 : Fin d → ℝ) 1 ×ˢ Set.Icc (0 : Fin d → ℝ) 1) :=
  (continuous_centeredKernel d).continuousOn

/-! ### 2. Strict Positive Definiteness, Positive Semidefiniteness, and RKHS Instantiation -/

private noncomputable def centerIco (t : ℝ) : Set ℝ :=
  if 1 / 2 ≤ t then Set.Ico (1 / 2) t else Set.Ico t (1 / 2)

private lemma measurableSet_centerIco (t : ℝ) : MeasurableSet (centerIco t) := by
  rw [centerIco]; split_ifs <;> exact measurableSet_Ico

private lemma volume_centerIco_lt_top (t : ℝ) : volume (centerIco t) < ⊤ := by
  rw [centerIco]; split_ifs <;> exact measure_Ico_lt_top

private lemma integrable_indicator_centerIco_inter (s t : ℝ) :
    Integrable ((centerIco s ∩ centerIco t).indicator (fun _ : ℝ ↦ (1 : ℝ))) volume := by
  have hlt : volume (centerIco s ∩ centerIco t) < ⊤ :=
    (measure_mono Set.inter_subset_left).trans_lt (volume_centerIco_lt_top s)
  exact (integrableOn_const (hs := hlt.ne)).integrable_indicator
    ((measurableSet_centerIco s).inter (measurableSet_centerIco t))

private lemma measureReal_centerIco_inter_of_le {t x : ℝ} (hle : t ≤ x) :
    volume.real (centerIco t ∩ centerIco x) =
      (1 / 2 : ℝ) * (|t - 1 / 2| + |x - 1 / 2| - |t - x|) := by
  rw [measureReal_def, abs_of_nonpos (sub_nonpos.mpr hle)]
  by_cases ht : 1 / 2 ≤ t
  · have hx : 1 / 2 ≤ x := ht.trans hle
    rw [centerIco, centerIco, ite_eq_left ht, ite_eq_left hx, Set.Ico_inter_Ico, max_self,
      min_eq_left hle, Real.volume_Ico, ENNReal.toReal_ofReal (by linarith),
      abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; ring
  · by_cases hx : 1 / 2 ≤ x
    · have hdisj : centerIco t ∩ centerIco x = ∅ := by
        rw [centerIco, centerIco, ite_eq_right ht, ite_eq_left hx]
        ext u; simp only [Set.mem_inter_iff, Set.mem_Ico, Set.mem_empty_iff_false, iff_false]
        rintro ⟨⟨_, hu1⟩, ⟨hu2, _⟩⟩; linarith
      rw [hdisj, measure_empty, ENNReal.toReal_zero, abs_of_neg (by linarith),
        abs_of_nonneg (by linarith)]; ring
    · rw [centerIco, centerIco, ite_eq_right ht, ite_eq_right hx, Set.Ico_inter_Ico,
        max_eq_right hle, min_self, Real.volume_Ico, ENNReal.toReal_ofReal (by linarith),
        abs_of_neg (by linarith), abs_of_neg (by linarith)]; ring

private lemma integral_indicator_centerIco_mul (t x : ℝ) :
    ∫ u : ℝ, (centerIco t).indicator (fun _ ↦ (1 : ℝ)) u *
      (centerIco x).indicator (fun _ ↦ (1 : ℝ)) u =
      (1 / 2 : ℝ) * (|t - 1 / 2| + |x - 1 / 2| - |t - x|) := by
  have hind : (fun u : ℝ ↦ (centerIco t).indicator (fun _ ↦ (1 : ℝ)) u *
      (centerIco x).indicator (fun _ ↦ (1 : ℝ)) u) =
      (centerIco t ∩ centerIco x).indicator (fun _ ↦ (1 : ℝ)) := by
    ext u
    by_cases ht : u ∈ centerIco t <;> by_cases hx : u ∈ centerIco x <;> simp [ht, hx]
  rw [hind, integral_indicator_const (1 : ℝ) ((measurableSet_centerIco t).inter
    (measurableSet_centerIco x)), smul_eq_mul, mul_one]
  rcases le_total t x with hle | hle
  · exact measureReal_centerIco_inter_of_le hle
  · rw [Set.inter_comm, measureReal_centerIco_inter_of_le hle, abs_sub_comm x t]; ring

private lemma centeredKernel1D_quadForm {n : ℕ} (γ : ℝ) (x : Fin n → ℝ) (c : Fin n → ℝ) :
    (∑ i : Fin n, ∑ j : Fin n, c i * centeredKernel1D γ (x i) (x j) * c j) =
      (∑ i : Fin n, c i) ^ 2 + γ ^ 2 * ∫ u : ℝ,
        (∑ i : Fin n, c i * (centerIco (x i)).indicator (fun _ ↦ (1 : ℝ)) u) ^ 2 := by
  let g : ℝ → ℝ := fun u ↦ ∑ i : Fin n, c i * (centerIco (x i)).indicator (fun _ ↦ (1 : ℝ)) u
  have hg_i : ∀ i j : Fin n, Integrable (fun u : ℝ ↦
      c i * c j * ((centerIco (x i)).indicator (fun _ ↦ (1 : ℝ)) u *
        (centerIco (x j)).indicator (fun _ ↦ (1 : ℝ)) u)) volume := fun i j ↦ by
    have heq : (fun u : ℝ ↦ c i * c j * ((centerIco (x i)).indicator (fun _ ↦ (1 : ℝ)) u *
        (centerIco (x j)).indicator (fun _ ↦ (1 : ℝ)) u)) =
        fun u ↦ (c i * c j) *
          (centerIco (x i) ∩ centerIco (x j)).indicator (fun _ ↦ (1 : ℝ)) u := by
      ext u; by_cases hi : u ∈ centerIco (x i) <;> by_cases hj : u ∈ centerIco (x j) <;>
        simp [hi, hj]
    rw [heq]; exact (integrable_indicator_centerIco_inter (x i) (x j)).const_mul _
  have hsq : (fun u : ℝ ↦ g u ^ 2) = fun u ↦ ∑ i : Fin n, ∑ j : Fin n,
      c i * c j * ((centerIco (x i)).indicator (fun _ ↦ (1 : ℝ)) u *
        (centerIco (x j)).indicator (fun _ ↦ (1 : ℝ)) u) := by
    ext u; dsimp only [g]; rw [sq, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ (Finset.mul_sum _ _ _).trans
      (Finset.sum_congr rfl fun j _ ↦ by ring)
  rw [hsq, integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hg_i i j]
  have hint_sum : (∑ i : Fin n, ∫ u : ℝ, ∑ j : Fin n, c i * c j *
      ((centerIco (x i)).indicator (fun _ ↦ (1 : ℝ)) u *
        (centerIco (x j)).indicator (fun _ ↦ (1 : ℝ)) u)) =
      ∑ i : Fin n, ∑ j : Fin n, c i * c j *
        ((1 / 2 : ℝ) * (|x i - 1 / 2| + |x j - 1 / 2| - |x i - x j|)) :=
    Finset.sum_congr rfl fun i _ ↦ (integral_finsetSum _ fun j _ ↦ hg_i i j).trans
      (Finset.sum_congr rfl fun j _ ↦ by
        rw [integral_const_mul, integral_indicator_centerIco_mul])
  rw [hint_sum, sq (∑ i : Fin n, c i), Finset.sum_mul]
  simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
    rw [centeredKernel1D_apply]; ring

/-- For any $\gamma \neq 0$, `centeredKernel1D γ` is symmetric and strictly positive definite on
all of $\mathbb{R}$. -/
theorem isStrictlyPosDefKernel_centeredKernel1D {γ : ℝ} (hγ : γ ≠ 0) :
    IsStrictlyPosDefKernel Set.univ (centeredKernel1D γ) := by
  rw [isStrictlyPosDefKernel_iff]
  refine ⟨fun t _ x _ ↦ centeredKernel1D_symm γ t x, fun n x _ hx_inj c hc ↦ ?_⟩
  let g : ℝ → ℝ := fun u ↦ ∑ i : Fin n, c i * (centerIco (x i)).indicator (fun _ ↦ (1 : ℝ)) u
  have hquad := centeredKernel1D_quadForm γ x c
  have hg_sq_int : Integrable (fun u ↦ g u ^ 2) volume := by
    have hsq : (fun u : ℝ ↦ g u ^ 2) = fun u ↦ ∑ i : Fin n, ∑ j : Fin n,
        (c i * c j) * (centerIco (x i) ∩ centerIco (x j)).indicator (fun _ ↦ (1 : ℝ)) u := by
      ext u; dsimp only [g]; rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ (Finset.mul_sum _ _ _).trans
        (Finset.sum_congr rfl fun j _ ↦ ?_)
      by_cases hi : u ∈ centerIco (x i) <;> by_cases hj : u ∈ centerIco (x j) <;>
        simp [hi, hj]
    rw [hsq]
    exact integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦
      (integrable_indicator_centerIco_inter (x i) (x j)).const_mul _
  have hint_nn : 0 ≤ ∫ u : ℝ, g u ^ 2 := integral_nonneg fun _ ↦ sq_nonneg _
  have hnonneg : 0 ≤ (∑ i : Fin n, c i) ^ 2 + γ ^ 2 * ∫ u : ℝ, g u ^ 2 :=
    add_nonneg (sq_nonneg _) (mul_nonneg (sq_nonneg γ) hint_nn)
  rw [hquad]
  refine lt_of_le_of_ne hnonneg fun hzero ↦ hc ?_
  have hsum0 : ∑ i : Fin n, c i = 0 :=
    sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (∑ i, c i), sq_nonneg γ, hint_nn])
  have hint0 : ∫ u : ℝ, g u ^ 2 = 0 := by
    nlinarith [sq_pos_of_ne_zero hγ, sq_nonneg (∑ i, c i), hint_nn]
  have hsupp_meas : volume (Function.support fun u ↦ g u ^ 2) = 0 := by
    by_contra hpos
    exact (lt_irrefl (0 : ℝ)) (hint0 ▸ (integral_pos_iff_support_of_nonneg
      (fun _ ↦ sq_nonneg _) hg_sq_int).mpr (pos_iff_ne_zero.mpr hpos))
  have hconst_zero : ∀ (a b v : ℝ), a < b → (∀ u ∈ Set.Ioo a b, g u = v) → v = 0 := by
    intro a b v hab hv
    by_contra hv0
    have hsub : Set.Ioo a b ⊆ Function.support (fun u ↦ g u ^ 2) := fun u hu ↦ by
      rw [Function.mem_support, hv u hu]; exact pow_ne_zero 2 hv0
    have hm : volume (Set.Ioo a b) = 0 := measure_mono_null hsub hsupp_meas
    rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero] at hm; linarith
  have hci_ne_half : ∀ i : Fin n, x i ≠ 1 / 2 → c i = 0 := fun i hxi ↦ by
    let S : Finset ℝ := insert (1 / 2 : ℝ) ((Finset.univ.erase i).image x)
    have hxi_notMem : x i ∉ S := by
      simp only [S, Finset.mem_insert, Finset.mem_image, Finset.mem_erase, Finset.mem_univ,
        and_true, not_or, not_exists, not_and]
      exact ⟨hxi, fun j hj hxj ↦ hj (hx_inj hxj)⟩
    obtain ⟨δ, hδ_pos, hδ⟩ : ∃ δ > 0, ∀ s ∈ S, |x i - s| ≥ δ := by
      rcases S.eq_empty_or_nonempty with hSe | hSne
      · exact ⟨1, zero_lt_one, fun _ hs ↦ (Finset.notMem_empty _ (hSe ▸ hs)).elim⟩
      · refine ⟨S.inf' hSne fun s ↦ |x i - s|, (Finset.lt_inf'_iff hSne).mpr fun s hs ↦
          abs_pos.mpr (sub_ne_zero.mpr fun heq ↦ hxi_notMem (heq ▸ hs)),
          fun s hs ↦ Finset.inf'_le _ hs⟩
    have hother_const : ∀ j : Fin n, j ≠ i → ∀ u ∈ Set.Ioo (x i - δ) (x i + δ),
        (centerIco (x j)).indicator (fun _ ↦ (1 : ℝ)) u =
          (centerIco (x j)).indicator (fun _ ↦ (1 : ℝ)) (x i - δ / 2) := by
      intro j hji u hu
      have h1 := hδ (x j) (Finset.mem_insert_of_mem
        (Finset.mem_image.mpr ⟨j, Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩, rfl⟩))
      have h2 := hδ (1 / 2) (Finset.mem_insert_self _ _)
      have h_side_xj : x j ≤ x i - δ ∨ x i + δ ≤ x j := by
        rcases le_or_gt (x i - x j) 0 with h | h
        · right; rw [abs_of_nonpos h] at h1; linarith
        · left; rw [abs_of_pos h] at h1; linarith
      have h_side_half : (1 / 2 : ℝ) ≤ x i - δ ∨ x i + δ ≤ 1 / 2 := by
        rcases le_or_gt (x i - 1 / 2) 0 with h | h
        · right; rw [abs_of_nonpos h] at h2; linarith
        · left; rw [abs_of_pos h] at h2; linarith
      let u₀ := x i - δ / 2
      have hu₀ : u₀ ∈ Set.Ioo (x i - δ) (x i + δ) :=
        ⟨by dsimp [u₀]; linarith, by dsimp [u₀]; linarith⟩
      have hiff : u ∈ centerIco (x j) ↔ u₀ ∈ centerIco (x j) := by
        rw [centerIco]; split_ifs with hh
        · simp only [Set.mem_Ico]
          rcases h_side_half with hhL | hhR <;> rcases h_side_xj with hxjL | hxjR <;>
            constructor <;> rintro ⟨ha, hb⟩ <;>
              exact ⟨by linarith [hu.1, hu.2, hu₀.1, hu₀.2],
                by linarith [hu.1, hu.2, hu₀.1, hu₀.2]⟩
        · simp only [Set.mem_Ico]
          rcases h_side_half with hhL | hhR <;> rcases h_side_xj with hxjL | hxjR <;>
            constructor <;> rintro ⟨ha, hb⟩ <;>
              exact ⟨by linarith [hu.1, hu.2, hu₀.1, hu₀.2],
                by linarith [hu.1, hu.2, hu₀.1, hu₀.2]⟩
      by_cases hm : u₀ ∈ centerIco (x j)
      · rw [Set.indicator_of_mem (hiff.mpr hm), Set.indicator_of_mem hm]
      · rw [Set.indicator_of_notMem (mt hiff.mp hm), Set.indicator_of_notMem hm]
    let C_rest : ℝ := ∑ j ∈ Finset.univ.erase i,
      c j * (centerIco (x j)).indicator (fun _ ↦ (1 : ℝ)) (x i - δ / 2)
    have hg_split : ∀ u ∈ Set.Ioo (x i - δ) (x i + δ),
        g u = c i * (centerIco (x i)).indicator (fun _ ↦ (1 : ℝ)) u + C_rest := fun u hu ↦ by
      dsimp only [g, C_rest]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      congr 1
      exact Finset.sum_congr rfl fun j hj ↦ by
        rw [hother_const j (Finset.mem_erase.mp hj).1 u hu]
    have hhalf_sep := hδ (1 / 2) (Finset.mem_insert_self _ _)
    rcases lt_or_gt_of_ne hxi with hlt | hgt
    · have hxi_δ : x i + δ ≤ 1 / 2 := by
        rw [abs_of_neg (by linarith)] at hhalf_sep; linarith
      have hL : C_rest = 0 := hconst_zero (x i - δ) (x i) C_rest (by linarith) fun u hu ↦ by
        rw [hg_split u ⟨hu.1, by linarith [hu.2]⟩, centerIco, ite_eq_right (by linarith),
          Set.indicator_of_notMem (fun h ↦ by linarith [h.1, hu.2]), mul_zero, zero_add]
      have hR : c i + C_rest = 0 :=
        hconst_zero (x i) (x i + δ) (c i + C_rest) (by linarith) fun u hu ↦ by
          rw [hg_split u ⟨by linarith [hu.1], hu.2⟩, centerIco, ite_eq_right (by linarith),
            Set.indicator_of_mem (show u ∈ Set.Ico (x i) (1 / 2) from
              ⟨hu.1.le, by linarith [hu.2]⟩), mul_one]
      linarith
    · have hxi_δ : 1 / 2 ≤ x i - δ := by
        rw [abs_of_pos (by linarith)] at hhalf_sep; linarith
      have hL : c i + C_rest = 0 :=
        hconst_zero (x i - δ) (x i) (c i + C_rest) (by linarith) fun u hu ↦ by
          rw [hg_split u ⟨hu.1, by linarith [hu.2]⟩, centerIco, ite_eq_left (by linarith),
            Set.indicator_of_mem (show u ∈ Set.Ico (1 / 2) (x i) from
              ⟨by linarith [hu.1], hu.2⟩), mul_one]
      have hR : C_rest = 0 := hconst_zero (x i) (x i + δ) C_rest (by linarith) fun u hu ↦ by
        rw [hg_split u ⟨by linarith [hu.1], hu.2⟩, centerIco, ite_eq_left (by linarith),
          Set.indicator_of_notMem (fun h ↦ by linarith [h.2, hu.1]), mul_zero, zero_add]
      linarith
  ext i
  by_cases hxi : x i = 1 / 2
  · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at hsum0
    have herase : ∑ j ∈ Finset.univ.erase i, c j = 0 :=
      Finset.sum_eq_zero fun j hj ↦ hci_ne_half j fun hxj ↦
        (Finset.mem_erase.mp hj).1 (hx_inj (hxj.trans hxi.symm))
    rw [Pi.zero_apply]; linarith
  · exact hci_ne_half i hxi

private lemma isStrictlyPosDefKernel_prod {α β : Type*} {K₁ : α → α → ℝ} {K₂ : β → β → ℝ}
    (h₁ : IsStrictlyPosDefKernel Set.univ K₁) (h₂ : IsStrictlyPosDefKernel Set.univ K₂) :
    IsStrictlyPosDefKernel Set.univ (fun p q : α × β ↦ K₁ p.1 q.1 * K₂ p.2 q.2) := by
  classical
  rw [isStrictlyPosDefKernel_iff] at h₁ h₂ ⊢
  refine ⟨fun p _ q _ ↦ by rw [h₁.1 p.1 trivial q.1 trivial, h₂.1 p.2 trivial q.2 trivial],
    fun n z _ hz_inj c hc ↦ ?_⟩
  let S₁ : Finset α := Finset.univ.image (fun i : Fin n ↦ (z i).1)
  let S₂ : Finset β := Finset.univ.image (fun i : Fin n ↦ (z i).2)
  let e₁ : Fin S₁.card ≃ S₁ := S₁.equivFin.symm
  let e₂ : Fin S₂.card ≃ S₂ := S₂.equivFin.symm
  let A : Matrix S₁ S₁ ℝ := fun a a' ↦ K₁ a.1 a'.1
  let B : Matrix S₂ S₂ ℝ := fun b b' ↦ K₂ b.1 b'.1
  have hA : A.PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨by ext a a'; exact h₁.1 a'.1 trivial a.1 trivial, fun u hu ↦ ?_⟩
    have hpos := h₁.2 S₁.card (fun r ↦ (e₁ r).1) (fun _ ↦ trivial)
      (fun _ _ h ↦ e₁.injective (Subtype.ext h)) (fun r ↦ u (e₁ r)) fun h0 ↦ hu <| by
        ext a; simpa using congrFun h0 (e₁.symm a)
    refine hpos.trans_eq ?_
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_trivial, Finset.mul_sum, A]
    exact Fintype.sum_equiv e₁ _ _ fun r ↦ Fintype.sum_equiv e₁ _ _ fun s ↦ by ring
  have hB : B.PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨by ext b b'; exact h₂.1 b'.1 trivial b.1 trivial, fun v hv ↦ ?_⟩
    have hpos := h₂.2 S₂.card (fun r ↦ (e₂ r).1) (fun _ ↦ trivial)
      (fun _ _ h ↦ e₂.injective (Subtype.ext h)) (fun r ↦ v (e₂ r)) fun h0 ↦ hv <| by
        ext b; simpa using congrFun h0 (e₂.symm b)
    refine hpos.trans_eq ?_
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_trivial, Finset.mul_sum, B]
    exact Fintype.sum_equiv e₂ _ _ fun r ↦ Fintype.sum_equiv e₂ _ _ fun s ↦ by ring
  let emb : Fin n → S₁ × S₂ := fun i ↦
    (⟨(z i).1, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩,
     ⟨(z i).2, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩)
  have hemb_inj : Function.Injective emb := fun i j hij ↦ by
    apply hz_inj; ext
    · exact congrArg (fun p : S₁ × S₂ ↦ p.1.1) hij
    · exact congrArg (fun p : S₁ × S₂ ↦ p.2.1) hij
  have hsub : ((A ⊗ₖ B).submatrix emb emb).PosDef := (hA.kronecker hB).submatrix hemb_inj
  refine (hsub.dotProduct_mulVec_pos hc).trans_eq ?_
  simp only [dotProduct, Matrix.mulVec, Matrix.submatrix_apply, Pi.star_apply, star_trivial,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  change c i * (Matrix.kroneckerMap (· * ·) A B (emb i) (emb j) * c j) = _
  rw [Matrix.kroneckerMap_apply]; dsimp only [A, B, emb]; ring

/-- When every coordinate weight $\gamma_\ell$ is nonzero, `weightedCenteredKernel γ` is symmetric
and strictly positive definite on all of $\mathbb{R}^d$. -/
theorem isStrictlyPosDefKernel_weightedCenteredKernel {d : ℕ} {γ : Fin d → ℝ}
    (hγ : ∀ ℓ, γ ℓ ≠ 0) :
    IsStrictlyPosDefKernel Set.univ (weightedCenteredKernel γ) := by
  induction d with
  | zero =>
    rw [isStrictlyPosDefKernel_iff]
    refine ⟨fun t _ x _ ↦ weightedCenteredKernel_symm γ t x, fun n x _ hx_inj c hc ↦ ?_⟩
    rcases n with _ | _ | n
    · exact (hc (Subsingleton.elim c 0)).elim
    · have hc0 : c 0 ≠ 0 := fun h0 ↦ hc <| by ext i; fin_cases i; exact h0
      rw [Fin.sum_univ_one, Fin.sum_univ_one, weightedCenteredKernel_apply]
      simp only [Finset.univ_eq_empty, Finset.prod_empty, mul_one]
      exact mul_self_pos.mpr hc0
    · exfalso
      exact Fin.zero_ne_one (hx_inj (Subsingleton.elim (x 0) (x 1)))
  | succ d ih =>
    have hprod := isStrictlyPosDefKernel_prod
      (isStrictlyPosDefKernel_centeredKernel1D (hγ 0))
      (ih (γ := fun j : Fin d ↦ γ j.succ) (fun j ↦ hγ j.succ))
    rw [isStrictlyPosDefKernel_iff] at hprod ⊢
    refine ⟨fun t _ x _ ↦ weightedCenteredKernel_symm γ t x, fun n x _ hx_inj c hc ↦ ?_⟩
    let φ : (Fin (d + 1) → ℝ) → ℝ × (Fin d → ℝ) := fun u ↦ (u 0, fun j ↦ u j.succ)
    have hφ_inj : Function.Injective φ := fun u v huv ↦ by
      ext j; cases j using Fin.cases with
      | zero => exact congrArg Prod.fst huv
      | succ k => exact congrFun (congrArg Prod.snd huv) k
    refine (hprod.2 n (φ ∘ x) (fun _ ↦ trivial) (hφ_inj.comp hx_inj) c hc).trans_eq ?_
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp only [Function.comp_apply, φ]
    rw [weightedCenteredKernel_apply (fun j : Fin d ↦ γ j.succ),
      weightedCenteredKernel_apply γ, Fin.prod_univ_succ]

/-- Strict positive definiteness of `weightedCenteredKernel γ` restricted to the unit cube
$[0, 1)^d$ when all weights $\gamma_\ell$ are nonzero. -/
theorem isStrictlyPosDefKernel_weightedCenteredKernel_unitCube {d : ℕ} {γ : Fin d → ℝ}
    (hγ : ∀ ℓ, γ ℓ ≠ 0) :
    IsStrictlyPosDefKernel (MeasureTheory.unitCube d) (weightedCenteredKernel γ) := by
  have huniv := (isStrictlyPosDefKernel_iff.mp (isStrictlyPosDefKernel_weightedCenteredKernel hγ)).2
  exact isStrictlyPosDefKernel_iff.mpr ⟨fun t _ x _ ↦ weightedCenteredKernel_symm γ t x,
    fun n x _ hx_inj c hc ↦ huniv n x (fun _ ↦ trivial) hx_inj c hc⟩

/-- Unweighted `centeredKernel d` is strictly positive definite on all of $\mathbb{R}^d$. -/
theorem isStrictlyPosDefKernel_centeredKernel (d : ℕ) :
    IsStrictlyPosDefKernel Set.univ (centeredKernel d) :=
  isStrictlyPosDefKernel_weightedCenteredKernel fun _ ↦ one_ne_zero

/-- Unweighted `centeredKernel d` is strictly positive definite on $[0, 1)^d$. -/
theorem isStrictlyPosDefKernel_centeredKernel_unitCube (d : ℕ) :
    IsStrictlyPosDefKernel (MeasureTheory.unitCube d) (centeredKernel d) :=
  isStrictlyPosDefKernel_weightedCenteredKernel_unitCube fun _ ↦ one_ne_zero

/-- `centeredKernel1D γ` is positive semidefinite for every $\gamma \in \mathbb{R}$ (including
$\gamma = 0$). -/
theorem posSemidef_centeredKernel1D (γ : ℝ) : Matrix.PosSemidef (centeredKernel1D γ) := by
  by_cases hγ : γ = 0
  · subst hγ
    have heq : centeredKernel1D 0 = fun _ _ : ℝ ↦ (1 : ℝ) := by
      ext t x; exact centeredKernel1D_zero_weight t x
    rw [heq]; exact TauCeti.posSemidef_const_one
  · exact (isStrictlyPosDefKernel_centeredKernel1D hγ).posSemidef_univ

/-- `weightedCenteredKernel γ` is positive semidefinite for every weight vector
$\boldsymbol{\gamma} \in \mathbb{R}^d$ (even when some coordinate weights vanish). -/
theorem posSemidef_weightedCenteredKernel {d : ℕ} (γ : Fin d → ℝ) :
    Matrix.PosSemidef (weightedCenteredKernel γ) :=
  TauCeti.posSemidef_schur_finset_prod fun ℓ _ ↦
    (posSemidef_centeredKernel1D (γ ℓ)).submatrix (fun x : Fin d → ℝ ↦ x ℓ)

/-- `centeredKernel d` is positive semidefinite for every dimension $d \in \mathbb{N}$. -/
theorem posSemidef_centeredKernel (d : ℕ) : Matrix.PosSemidef (centeredKernel d) :=
  posSemidef_weightedCenteredKernel _

/-- Bochner integrability of the Kolmogorov feature map of `weightedCenteredKernel γ` under
`uniformCubeMeasure d`. -/
theorem integrable_kolmogorovFeature_weightedCenteredKernel {d : ℕ} (γ : Fin d → ℝ) :
    Integrable (posSemidef_weightedCenteredKernel γ).kolmogorovFeature (uniformCubeMeasure d) :=
  integrable_kolmogorovFeature_uniformCubeMeasure (posSemidef_weightedCenteredKernel γ)
    (continuousOn_uncurry_weightedCenteredKernel γ)

/-- Canonical constant-$1$ element $\mathbf{1}_{\mathcal{H}} = K_{\boldsymbol{\gamma}}(\cdot,
(1/2, \ldots, 1/2))$ in the Moore–Aronszajn RKHS of `weightedCenteredKernel γ`. -/
noncomputable def weightedCenteredOneH {d : ℕ} (γ : Fin d → ℝ) :
    (posSemidef_weightedCenteredKernel γ).KolmogorovSpace :=
  (posSemidef_weightedCenteredKernel γ).kolmogorovFeature (fun _ ↦ 1 / 2)

theorem weightedCenteredOneH_def {d : ℕ} (γ : Fin d → ℝ) :
    weightedCenteredOneH γ =
      (posSemidef_weightedCenteredKernel γ).kolmogorovFeature (fun _ ↦ 1 / 2) := by rfl

/-- Pointwise evaluation of `weightedCenteredOneH γ` equals $1$ everywhere on $\mathbb{R}^d$. -/
theorem weightedCenteredOneH_apply {d : ℕ} (γ : Fin d → ℝ) (x : Fin d → ℝ) :
    let : RKHS ℝ (posSemidef_weightedCenteredKernel γ).KolmogorovSpace (Fin d → ℝ) ℝ :=
      (posSemidef_weightedCenteredKernel γ).rkhs
    (weightedCenteredOneH γ) x = 1 := by
  intro
  rw [weightedCenteredOneH_def, Matrix.PosSemidef.rkhs_apply,
    Matrix.PosSemidef.inner_kolmogorovFeature, weightedCenteredKernel_half_right]

/-- The RKHS norm of `weightedCenteredOneH γ` is $1$. -/
@[simp, grind =] theorem norm_weightedCenteredOneH {d : ℕ} (γ : Fin d → ℝ) :
    ‖weightedCenteredOneH γ‖ = 1 := by
  have hsq : ‖weightedCenteredOneH γ‖ ^ 2 = 1 := by
    rw [weightedCenteredOneH_def, Matrix.PosSemidef.norm_kolmogorovFeature_sq, RCLike.re_to_real,
      weightedCenteredKernel_half_left]
  nlinarith [norm_nonneg (weightedCenteredOneH γ)]

/-- Inner product of `weightedCenteredOneH γ` with the uniform-cube kernel mean embedding equals
$1$. -/
@[simp, grind =] theorem inner_weightedCenteredOneH_kernelMeanEmbedding {d : ℕ} (γ : Fin d → ℝ) :
    ⟪weightedCenteredOneH γ,
      (posSemidef_weightedCenteredKernel γ).kernelMeanEmbedding (uniformCubeMeasure d)⟫_ℝ = 1 := by
  rw [weightedCenteredOneH_def,
    (posSemidef_weightedCenteredKernel γ).inner_kolmogorovFeature_kernelMeanEmbedding
      (integrable_kolmogorovFeature_weightedCenteredKernel γ)]
  simp_rw [weightedCenteredKernel_half_left]
  rw [integral_const, probReal_univ, one_smul]

/-- Concrete intended-domain worst-case RKHS cubature error bound for `weightedCenteredKernel γ`
on $[0, 1]^d$: for $n \ge 1$ and every $f$ in the Moore–Aronszajn RKHS of
$K_{\boldsymbol{\gamma}}$, the cubature error $|\int_{[0, 1]^d} f(\boldsymbol{x})\,
\mathrm{d}\boldsymbol{x} - \hat{\mu}_n(f)|$ is bounded by the centered kernel discrepancy times
the RKHS variation. -/
theorem abs_rkhsCubatureError_weightedCenteredKernel_le {d n : ℕ} (hn : 1 ≤ n) (γ : Fin d → ℝ)
    (P : Fin n → Fin d → ℝ) (f : (posSemidef_weightedCenteredKernel γ).KolmogorovSpace) :
    let hk := posSemidef_weightedCenteredKernel γ
    let : RKHS ℝ hk.KolmogorovSpace (Fin d → ℝ) ℝ := hk.rkhs
    |(∫ x, f x ∂uniformCubeMeasure d) - (n : ℝ)⁻¹ * ∑ i : Fin n, f (P i)| ≤
      √(kernelDiscrepancySq (weightedCenteredKernel γ) n P) *
        rkhsVariation (weightedCenteredOneH γ) f := by
  intro hk _
  have hbd := abs_rkhsCubatureError_le_discrepancy_mul_variation hn
    (weightedCenteredOneH_apply γ) (inner_weightedCenteredOneH_kernelMeanEmbedding γ) P f
  have hdisc : rkhsDiscrepancy (hk.kernelMeanEmbedding (uniformCubeMeasure d)) P =
      √(kernelDiscrepancySq (weightedCenteredKernel γ) n P) := by
    rw [← rkhsDiscrepancy_sq_eq_kernelDiscrepancySq hk
      (integrable_kolmogorovFeature_weightedCenteredKernel γ) P,
      Real.sqrt_sq (rkhsDiscrepancy_nonneg _ _)]
  rw [hdisc, inner_kernelMeanEmbedding_eq_integral hk
    (integrable_kolmogorovFeature_weightedCenteredKernel γ) f] at hbd
  exact hbd

/-! ### 3. Anchored Sobolev RKHS Inner Product, Reproducing Property, and Variation -/

/-- One-dimensional coordinate-weighted anchored Sobolev inner product
$\langle f, g \rangle_{\mathcal{H}_{k_\gamma}} = f(1/2) g(1/2) + \gamma^{-2} \int_0^1 f'(t) g'(t)\,
\mathrm{d}t$. -/
noncomputable def centeredSobolevInner1D (γ : ℝ) (f g f' g' : ℝ → ℝ) : ℝ :=
  f (1 / 2) * g (1 / 2) + (γ ^ 2)⁻¹ * ∫ t in (0 : ℝ)..1, f' t * g' t

theorem centeredSobolevInner1D_def (γ : ℝ) (f g f' g' : ℝ → ℝ) :
    centeredSobolevInner1D γ f g f' g' =
      f (1 / 2) * g (1 / 2) + (γ ^ 2)⁻¹ * ∫ t in (0 : ℝ)..1, f' t * g' t := by rfl

/-- Piecewise-constant $t$-derivative $\partial_t k_\gamma(t, x)$ of `centeredKernel1D γ t x`:
$-\gamma^2$ on $(x, 1/2)$ when $x \le 1/2$, $+\gamma^2$ on $(1/2, x)$ when $1/2 < x$, and $0$
elsewhere. -/
noncomputable def centeredKernel1D_deriv (γ x t : ℝ) : ℝ :=
  if x ≤ 1 / 2 then (if t ∈ Set.Ioo x (1 / 2) then -(γ ^ 2) else 0)
  else (if t ∈ Set.Ioo (1 / 2) x then γ ^ 2 else 0)

theorem centeredKernel1D_deriv_def (γ x t : ℝ) :
    centeredKernel1D_deriv γ x t =
      if x ≤ 1 / 2 then (if t ∈ Set.Ioo x (1 / 2) then -(γ ^ 2) else 0)
      else (if t ∈ Set.Ioo (1 / 2) x then γ ^ 2 else 0) := by rfl

private lemma hasDerivAt_abs_sub_const {c t : ℝ} (ht : t ≠ c) :
    HasDerivAt (fun s : ℝ ↦ |s - c|) (if t < c then -1 else 1) t := by
  rcases lt_or_gt_of_ne ht with hlt | hgt
  · rw [ite_eq_left hlt]
    refine (((hasDerivAt_id t).sub_const c).neg).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds hlt] with s hs
    exact abs_of_neg (sub_neg.mpr hs)
  · rw [ite_eq_right (not_lt.mpr hgt.le)]
    refine ((hasDerivAt_id t).sub_const c).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hgt] with s hs
    exact abs_of_pos (sub_pos.mpr hs)

/-- Explicit derivative `HasDerivAt` of $t \mapsto k_\gamma(t, x)$ at $t \notin \{x, 1/2\}$. -/
theorem hasDerivAt_centeredKernel1D (γ x : ℝ) {t : ℝ} (htx : t ≠ x) (hth : t ≠ 1 / 2) :
    HasDerivAt (fun s ↦ centeredKernel1D γ s x) (centeredKernel1D_deriv γ x t) t := by
  have hd_comb : HasDerivAt (fun s : ℝ ↦ centeredKernel1D γ s x)
      (0 + (γ ^ 2 / 2) * (((if t < 1 / 2 then -1 else 1) + 0) - (if t < x then -1 else 1))) t := by
    simp only [centeredKernel1D_apply]
    exact (hasDerivAt_const t (1 : ℝ)).add
      ((((hasDerivAt_abs_sub_const hth).add (hasDerivAt_const t |x - 1 / 2|)).sub
        (hasDerivAt_abs_sub_const htx)).const_mul (γ ^ 2 / 2))
  refine hd_comb.congr_deriv ?_
  rw [centeredKernel1D_deriv_def]
  rcases le_or_gt x (1 / 2) with hx | hx
  · rw [ite_eq_left hx]
    rcases lt_or_gt_of_ne htx with htx' | htx' <;> rcases lt_or_gt_of_ne hth with hth' | hth'
    · rw [ite_eq_left hth', ite_eq_left htx', ite_eq_right (fun h : t ∈ Set.Ioo x (1 / 2) ↦
        by linarith [h.1])]; ring
    · linarith
    · rw [ite_eq_left hth', ite_eq_right (not_lt.mpr htx'.le),
        ite_eq_left (show t ∈ Set.Ioo x (1 / 2) from ⟨htx', hth'⟩)]; ring
    · rw [ite_eq_right (not_lt.mpr hth'.le), ite_eq_right (not_lt.mpr htx'.le),
        ite_eq_right (fun h : t ∈ Set.Ioo x (1 / 2) ↦ by linarith [h.2])]; ring
  · rw [ite_eq_right (not_le.mpr hx)]
    rcases lt_or_gt_of_ne htx with htx' | htx' <;> rcases lt_or_gt_of_ne hth with hth' | hth'
    · rw [ite_eq_left hth', ite_eq_left htx', ite_eq_right (fun h : t ∈ Set.Ioo (1 / 2) x ↦
        by linarith [h.1])]; ring
    · rw [ite_eq_right (not_lt.mpr hth'.le), ite_eq_left htx',
        ite_eq_left (show t ∈ Set.Ioo (1 / 2) x from ⟨hth', htx'⟩)]; ring
    · linarith
    · rw [ite_eq_right (not_lt.mpr hth'.le), ite_eq_right (not_lt.mpr htx'.le),
        ite_eq_right (fun h : t ∈ Set.Ioo (1 / 2) x ↦ by linarith [h.2])]; ring

private lemma centeredKernel1D_deriv_mul_eq {γ x : ℝ} (f' : ℝ → ℝ) :
    (fun t ↦ centeredKernel1D_deriv γ x t * f' t) =
      if x ≤ 1 / 2 then (Set.Ioo x (1 / 2)).indicator (fun t ↦ -(γ ^ 2) * f' t)
      else (Set.Ioo (1 / 2) x).indicator (fun t ↦ γ ^ 2 * f' t) := by
  ext t; rw [centeredKernel1D_deriv_def]
  by_cases hx : x ≤ 1 / 2
  · rw [ite_eq_left hx, ite_eq_left hx]
    by_cases ht : t ∈ Set.Ioo x (1 / 2)
    · rw [ite_eq_left ht, Set.indicator_of_mem ht]
    · rw [ite_eq_right ht, Set.indicator_of_notMem ht, zero_mul]
  · rw [ite_eq_right hx, ite_eq_right hx]
    by_cases ht : t ∈ Set.Ioo (1 / 2) x
    · rw [ite_eq_left ht, Set.indicator_of_mem ht]
    · rw [ite_eq_right ht, Set.indicator_of_notMem ht, zero_mul]

/-- **One-dimensional reproducing property**: for arbitrary $\gamma \neq 0$ and all $x \in [0, 1]$,
$\langle k_\gamma(\cdot, x), f \rangle_{\mathcal{H}_{k_\gamma}} = f(x)$ for both $0 \le x \le 1/2$
and $1/2 \le x \le 1$. -/
theorem centeredSobolevInner1D_reproducing {γ x : ℝ} (hγ : γ ≠ 0) (hx : x ∈ Set.Icc (0 : ℝ) 1)
    {f f' : ℝ → ℝ} (hf : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt f (f' t) t)
    (hf' : IntervalIntegrable f' volume 0 1) :
    centeredSobolevInner1D γ (fun t ↦ centeredKernel1D γ t x) f
      (centeredKernel1D_deriv γ x) f' = f x := by
  have hγ2 : γ ^ 2 ≠ 0 := pow_ne_zero 2 hγ
  rw [centeredSobolevInner1D_def, centeredKernel1D_half_left, one_mul,
    centeredKernel1D_deriv_mul_eq f']
  have hf'_on : IntegrableOn f' (Set.Ioc (0 : ℝ) 1) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp hf'
  rw [intervalIntegral.integral_of_le zero_le_one]
  rcases le_or_gt x (1 / 2) with hxh | hxh
  · rw [ite_eq_left hxh]
    have hsub_Ioc : Set.Ioc x (1 / 2) ⊆ Set.Ioc (0 : ℝ) 1 :=
      Set.Ioc_subset_Ioc hx.1 (by norm_num)
    have hftc : ∫ t in x..(1 / 2 : ℝ), f' t = f (1 / 2) - f x := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t ht ↦ hf t ?_)
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le hxh).mpr (hf'_on.mono_set hsub_Ioc))
      rw [Set.uIcc_of_le hxh] at ht
      exact ⟨hx.1.trans ht.1, ht.2.trans (by norm_num)⟩
    have hinter : Set.Ioc (0 : ℝ) 1 ∩ Set.Ioo x (1 / 2) = Set.Ioo x (1 / 2) :=
      Set.inter_eq_right.mpr fun t ht ↦ ⟨hx.1.trans_lt ht.1, ht.2.le.trans (by norm_num)⟩
    rw [setIntegral_indicator measurableSet_Ioo, hinter, setIntegral_congr_set Ioo_ae_eq_Ioc,
      integral_const_mul, ← intervalIntegral.integral_of_le hxh, hftc]
    field_simp [hγ2]; ring
  · rw [ite_eq_right (not_le.mpr hxh)]
    have hsub_Ioc : Set.Ioc (1 / 2) x ⊆ Set.Ioc (0 : ℝ) 1 :=
      Set.Ioc_subset_Ioc (by norm_num) hx.2
    have hftc : ∫ t in (1 / 2 : ℝ)..x, f' t = f x - f (1 / 2) := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t ht ↦ hf t ?_)
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le hxh.le).mpr (hf'_on.mono_set hsub_Ioc))
      rw [Set.uIcc_of_le hxh.le] at ht
      exact ⟨(by norm_num : (0 : ℝ) ≤ 1 / 2).trans ht.1, ht.2.trans hx.2⟩
    have hinter : Set.Ioc (0 : ℝ) 1 ∩ Set.Ioo (1 / 2) x = Set.Ioo (1 / 2) x :=
      Set.inter_eq_right.mpr fun t ht ↦
        ⟨(by norm_num : (0 : ℝ) < 1 / 2).trans ht.1, ht.2.le.trans hx.2⟩
    rw [setIntegral_indicator measurableSet_Ioo, hinter, setIntegral_congr_set Ioo_ae_eq_Ioc,
      integral_const_mul, ← intervalIntegral.integral_of_le hxh.le, hftc]
    field_simp [hγ2]; ring

/-- Unweighted ($\gamma = 1$) specialization of the one-dimensional centered Sobolev reproducing
property. -/
theorem centeredSobolevInner1D_one_reproducing {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1)
    {f f' : ℝ → ℝ} (hf : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt f (f' t) t)
    (hf' : IntervalIntegrable f' volume 0 1) :
    centeredSobolevInner1D 1 (fun t ↦ centeredKernel1D 1 t x) f
      (centeredKernel1D_deriv 1 x) f' = f x :=
  centeredSobolevInner1D_reproducing one_ne_zero hx hf hf'

/-- $d$-dimensional coordinate-weighted anchored Sobolev inner product:
$\langle f, g \rangle_{\mathcal{H}_{K_{\boldsymbol{\gamma}}}} = \sum_{u \subseteq \{1, \ldots, d\}}
\bigl(\prod_{\ell \in u} \gamma_\ell^{-2}\bigr) \langle D^u f, D^u g \rangle_{L^2([0, 1]^d)}$. -/
noncomputable def weightedCenteredSobolevInner {d : ℕ} (γ : Fin d → ℝ)
    (Df Dg : Finset (Fin d) → (Fin d → ℝ) → ℝ) : ℝ :=
  ∑ u : Finset (Fin d),
    (∏ ℓ ∈ u, (γ ℓ ^ 2)⁻¹) * ∫ x, Df u x * Dg u x ∂uniformCubeMeasure d

theorem weightedCenteredSobolevInner_def {d : ℕ} (γ : Fin d → ℝ)
    (Df Dg : Finset (Fin d) → (Fin d → ℝ) → ℝ) :
    weightedCenteredSobolevInner γ Df Dg =
      ∑ u : Finset (Fin d),
        (∏ ℓ ∈ u, (γ ℓ ^ 2)⁻¹) * ∫ x, Df u x * Dg u x ∂uniformCubeMeasure d := by rfl

/-- $d$-dimensional coordinate-weighted anchored Sobolev variation, summing strictly over nonempty
coordinate subsets $\emptyset \neq u \subseteq \{1, \ldots, d\}$. -/
noncomputable def weightedCenteredVariation {d : ℕ} (γ : Fin d → ℝ)
    (Df : Finset (Fin d) → (Fin d → ℝ) → ℝ) : ℝ :=
  √(∑ u ∈ (Finset.univ : Finset (Finset (Fin d))).erase ∅,
    (∏ ℓ ∈ u, (γ ℓ ^ 2)⁻¹) * ∫ x, (Df u x) ^ 2 ∂uniformCubeMeasure d)

theorem weightedCenteredVariation_def {d : ℕ} (γ : Fin d → ℝ)
    (Df : Finset (Fin d) → (Fin d → ℝ) → ℝ) :
    weightedCenteredVariation γ Df =
      √(∑ u ∈ (Finset.univ : Finset (Finset (Fin d))).erase ∅,
        (∏ ℓ ∈ u, (γ ℓ ^ 2)⁻¹) * ∫ x, (Df u x) ^ 2 ∂uniformCubeMeasure d) := by rfl

/-- Minimizing the anchored Sobolev norm of $f - c$ over $c \in \mathbb{R}$ (shifting the constant
empty-subset component $D^\emptyset f \equiv f_0$ by $c$) recovers
`weightedCenteredVariation γ Df`. -/
theorem weightedCenteredVariation_eq_sInf_shift {d : ℕ} (γ : Fin d → ℝ)
    (Df : Finset (Fin d) → (Fin d → ℝ) → ℝ) {f₀ : ℝ} (hf₀ : ∀ x, Df ∅ x = f₀) :
    sInf ((fun c : ℝ ↦
      let shift : Finset (Fin d) → (Fin d → ℝ) → ℝ :=
        fun u x ↦ if u = ∅ then Df ∅ x - c else Df u x
      √(weightedCenteredSobolevInner γ shift shift)) '' Set.univ) =
      weightedCenteredVariation γ Df := by
  let S : ℝ := ∑ u ∈ (Finset.univ : Finset (Finset (Fin d))).erase ∅,
    (∏ ℓ ∈ u, (γ ℓ ^ 2)⁻¹) * ∫ x, (Df u x) ^ 2 ∂uniformCubeMeasure d
  have heval : ∀ c : ℝ,
      (let shift : Finset (Fin d) → (Fin d → ℝ) → ℝ :=
        fun u x ↦ if u = ∅ then Df ∅ x - c else Df u x
      weightedCenteredSobolevInner γ shift shift) = (f₀ - c) ^ 2 + S := fun c ↦ by
    dsimp only
    rw [weightedCenteredSobolevInner_def,
      ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (∅ : Finset (Fin d)))]
    have h0 : (∏ ℓ ∈ (∅ : Finset (Fin d)), (γ ℓ ^ 2)⁻¹) *
        (∫ x, (if (∅ : Finset (Fin d)) = ∅ then Df ∅ x - c else Df ∅ x) *
          (if (∅ : Finset (Fin d)) = ∅ then Df ∅ x - c else Df ∅ x) ∂uniformCubeMeasure d) =
        (f₀ - c) ^ 2 := by
      simp only [Finset.prod_empty, ↓reduceIte, hf₀, one_mul, ← sq, integral_const, probReal_univ,
        one_smul]
    have hrest : (∑ u ∈ (Finset.univ : Finset (Finset (Fin d))).erase ∅,
        (∏ ℓ ∈ u, (γ ℓ ^ 2)⁻¹) * ∫ x, (if u = ∅ then Df ∅ x - c else Df u x) *
          (if u = ∅ then Df ∅ x - c else Df u x) ∂uniformCubeMeasure d) = S := by
      refine Finset.sum_congr rfl fun u hu ↦ ?_
      have hne : u ≠ ∅ := (Finset.mem_erase.mp hu).1
      simp only [hne, ↓reduceIte, ← sq]
    rw [h0, hrest]
  rw [weightedCenteredVariation_def]
  refine le_antisymm ?_ ?_
  · refine csInf_le ⟨0, fun _ ⟨_, _, hr⟩ ↦ hr ▸ Real.sqrt_nonneg _⟩ ⟨f₀, trivial, ?_⟩
    dsimp only; rw [heval f₀, sub_self, zero_pow (by decide : 2 ≠ 0), zero_add]
  · refine le_csInf ⟨_, f₀, trivial, rfl⟩ ?_
    rintro _ ⟨c, -, rfl⟩
    dsimp only; rw [heval c]
    exact Real.sqrt_le_sqrt (by linarith [sq_nonneg (f₀ - c)])

/-- Anchored mixed partial derivative $D^u f(\boldsymbol{x}) = \bigl(\prod_{\ell \notin u}
f_\ell(1/2)\bigr) \bigl(\prod_{\ell \in u} f'_\ell(x_\ell)\bigr)$ of a tensor-product function
$f(\boldsymbol{x}) = \prod_{\ell=1}^d f_\ell(x_\ell)$. -/
noncomputable def tensorMixedDeriv {d : ℕ} (f f' : Fin d → ℝ → ℝ)
    (u : Finset (Fin d)) (x : Fin d → ℝ) : ℝ :=
  (∏ ℓ ∈ uᶜ, f ℓ (1 / 2)) * ∏ ℓ ∈ u, f' ℓ (x ℓ)

theorem tensorMixedDeriv_def {d : ℕ} (f f' : Fin d → ℝ → ℝ)
    (u : Finset (Fin d)) (x : Fin d → ℝ) :
    tensorMixedDeriv f f' u x = (∏ ℓ ∈ uᶜ, f ℓ (1 / 2)) * ∏ ℓ ∈ u, f' ℓ (x ℓ) := by rfl

/-- **$d$-dimensional tensor-product reproducing property**: for every coordinate-weighted centered
kernel $K_{\boldsymbol{\gamma}}$ with $\gamma_\ell \neq 0$ and every tensor-product function
$f(\boldsymbol{x}) = \prod_{\ell=1}^d f_\ell(x_\ell)$ with differentiable factors on $[0, 1]$,
the weighted anchored Sobolev inner product reproduces $f(\boldsymbol{x})$ for all
$\boldsymbol{x} \in [0, 1]^d$. -/
theorem weightedCenteredSobolevInner_reproducing_prod {d : ℕ} {γ x : Fin d → ℝ}
    (hγ : ∀ ℓ, γ ℓ ≠ 0) (hx : ∀ ℓ, x ℓ ∈ Set.Icc (0 : ℝ) 1) {f f' : Fin d → ℝ → ℝ}
    (hf : ∀ ℓ, ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt (f ℓ) (f' ℓ t) t)
    (hf' : ∀ ℓ, IntervalIntegrable (f' ℓ) volume 0 1) :
    weightedCenteredSobolevInner γ
      (tensorMixedDeriv (fun ℓ t ↦ centeredKernel1D (γ ℓ) t (x ℓ))
        (fun ℓ t ↦ centeredKernel1D_deriv (γ ℓ) (x ℓ) t))
      (tensorMixedDeriv f f') = ∏ ℓ : Fin d, f ℓ (x ℓ) := by
  have h1d : ∀ ℓ : Fin d, f ℓ (x ℓ) = f ℓ (1 / 2) +
      (γ ℓ ^ 2)⁻¹ * ∫ t in Set.Icc (0 : ℝ) 1, centeredKernel1D_deriv (γ ℓ) (x ℓ) t * f' ℓ t := by
    intro ℓ
    have hrep := (centeredSobolevInner1D_reproducing (hγ ℓ) (hx ℓ) (hf ℓ) (hf' ℓ)).symm
    rw [centeredSobolevInner1D_def, centeredKernel1D_half_left, one_mul,
      intervalIntegral.integral_of_le zero_le_one,
      setIntegral_congr_set Ioc_ae_eq_Icc] at hrep
    exact hrep
  conv_rhs => enter [2, ℓ]; rw [h1d ℓ]
  rw [show (∏ ℓ : Fin d, (f ℓ (1 / 2) + (γ ℓ ^ 2)⁻¹ *
        ∫ t in Set.Icc (0 : ℝ) 1, centeredKernel1D_deriv (γ ℓ) (x ℓ) t * f' ℓ t)) =
      ∏ ℓ : Fin d, ((γ ℓ ^ 2)⁻¹ *
        (∫ t in Set.Icc (0 : ℝ) 1, centeredKernel1D_deriv (γ ℓ) (x ℓ) t * f' ℓ t) + f ℓ (1 / 2))
      from Finset.prod_congr rfl fun _ _ ↦ add_comm _ _,
    Fintype.prod_add, weightedCenteredSobolevInner_def]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  have hint_prod : (∫ t : Fin d → ℝ,
      tensorMixedDeriv (fun ℓ s ↦ centeredKernel1D (γ ℓ) s (x ℓ))
        (fun ℓ s ↦ centeredKernel1D_deriv (γ ℓ) (x ℓ) s) u t *
        tensorMixedDeriv f f' u t ∂uniformCubeMeasure d) =
      (∏ ℓ ∈ uᶜ, f ℓ (1 / 2)) *
        ∏ ℓ ∈ u, ∫ s in Set.Icc (0 : ℝ) 1, centeredKernel1D_deriv (γ ℓ) (x ℓ) s * f' ℓ s := by
    let g : Fin d → ℝ → ℝ := fun ℓ s ↦
      if ℓ ∈ u then centeredKernel1D_deriv (γ ℓ) (x ℓ) s * f' ℓ s else f ℓ (1 / 2)
    have hpt : ∀ t : Fin d → ℝ,
        tensorMixedDeriv (fun ℓ s ↦ centeredKernel1D (γ ℓ) s (x ℓ))
          (fun ℓ s ↦ centeredKernel1D_deriv (γ ℓ) (x ℓ) s) u t *
          tensorMixedDeriv f f' u t = ∏ ℓ : Fin d, g ℓ (t ℓ) := fun t ↦ by
      rw [tensorMixedDeriv_def, tensorMixedDeriv_def]
      have hk1 : ∏ ℓ ∈ uᶜ, centeredKernel1D (γ ℓ) (1 / 2) (x ℓ) = 1 :=
        Finset.prod_eq_one fun ℓ _ ↦ centeredKernel1D_half_left (γ ℓ) (x ℓ)
      rw [hk1, one_mul, mul_left_comm, ← Finset.prod_mul_distrib]
      have hsplit := (Finset.prod_compl_mul_prod u fun ℓ ↦ g ℓ (t ℓ)).symm
      rw [hsplit]
      congr 1
      · exact Finset.prod_congr rfl fun ℓ hℓ ↦ by simp [g, Finset.mem_compl.mp hℓ]
      · exact Finset.prod_congr rfl fun ℓ hℓ ↦ by simp [g, hℓ]
    simp_rw [hpt]
    rw [uniformCubeMeasure_def, integral_fintype_prod_eq_prod g]
    rw [← Finset.prod_compl_mul_prod u fun ℓ ↦ ∫ s in Set.Icc (0 : ℝ) 1, g ℓ s]
    congr 1
    · refine Finset.prod_congr rfl fun ℓ hℓ ↦ ?_
      have hnot : ℓ ∉ u := Finset.mem_compl.mp hℓ
      simp only [g, hnot, ↓reduceIte, setIntegral_const, smul_eq_mul, measureReal_def,
        Real.volume_Icc]
      norm_num
    · exact Finset.prod_congr rfl fun ℓ hℓ ↦ by simp only [g, hℓ, ↓reduceIte]
  rw [hint_prod, ← mul_assoc, mul_right_comm _ (∏ ℓ ∈ uᶜ, f ℓ (1 / 2)), Finset.prod_mul_distrib]

/-! ### 4. Explicit Integrals, Squared Discrepancies, and Bridge to `l2CenteredDiscrepancySq` -/

private lemma intervalIntegral_quad1D (c₂ c₁ c₀ a b : ℝ) :
    ∫ t in a..b, (c₂ * t ^ 2 + c₁ * t + c₀) =
      c₂ * (b ^ 3 - a ^ 3) / 3 + c₁ * (b ^ 2 - a ^ 2) / 2 + c₀ * (b - a) := by
  rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) a b)
      (Continuous.intervalIntegrable (by fun_prop) a b),
    intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) a b)
      (Continuous.intervalIntegrable (by fun_prop) a b),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_pow, integral_id, intervalIntegral.integral_const, smul_eq_mul]; ring

private lemma intervalIntegral_eq_quad {f : ℝ → ℝ} {a b c₂ c₁ c₀ : ℝ}
    (h : ∀ t ∈ Set.uIcc a b, f t = c₂ * t ^ 2 + c₁ * t + c₀) :
    ∫ t in a..b, f t =
      c₂ * (b ^ 3 - a ^ 3) / 3 + c₁ * (b ^ 2 - a ^ 2) / 2 + c₀ * (b - a) := by
  rw [intervalIntegral.integral_congr h, intervalIntegral_quad1D]

private lemma setIntegral_Icc_zero_one_eq_interval (f : ℝ → ℝ) :
    ∫ t in Set.Icc (0 : ℝ) 1, f t = ∫ t in (0 : ℝ)..1, f t := by
  rw [setIntegral_congr_set Ioc_ae_eq_Icc.symm, ← intervalIntegral.integral_of_le zero_le_one]

/-- One-dimensional marginal integral of `centeredKernel1D γ` over $[0, 1]$ for $x \in [0, 1]$. -/
theorem integral_centeredKernel1D_left {γ x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    ∫ t in Set.Icc (0 : ℝ) 1, centeredKernel1D γ t x =
      1 + (γ ^ 2 / 2) * (|x - 1 / 2| - |x - 1 / 2| ^ 2) := by
  have hcont : Continuous fun t : ℝ ↦ centeredKernel1D γ t x :=
    (continuous_centeredKernel1D γ).comp (continuous_id.prodMk continuous_const)
  rw [setIntegral_Icc_zero_one_eq_interval]
  rcases le_or_gt x (1 / 2) with hxh | hxh
  · rw [← intervalIntegral.integral_add_adjacent_intervals
        (hcont.intervalIntegrable 0 x) (hcont.intervalIntegrable x 1),
      ← intervalIntegral.integral_add_adjacent_intervals
        (hcont.intervalIntegrable x (1 / 2)) (hcont.intervalIntegrable (1 / 2) 1),
      intervalIntegral_eq_quad (c₂ := 0) (c₁ := 0) (c₀ := 1 + γ ^ 2 / 2 - γ ^ 2 * x) fun t ht ↦ by
        rw [Set.uIcc_of_le hx.1] at ht; simp only [centeredKernel1D_apply]
        rw [abs_of_nonpos (by linarith [ht.2]), abs_of_nonpos (by linarith),
          abs_of_nonpos (by linarith [ht.2])]; ring,
      intervalIntegral_eq_quad (c₂ := 0) (c₁ := -(γ ^ 2)) (c₀ := 1 + γ ^ 2 / 2) fun t ht ↦ by
        rw [Set.uIcc_of_le hxh] at ht; simp only [centeredKernel1D_apply]
        rw [abs_of_nonpos (by linarith [ht.2]), abs_of_nonpos (by linarith),
          abs_of_nonneg (by linarith [ht.1])]; ring,
      intervalIntegral_eq_quad (c₂ := 0) (c₁ := 0) (c₀ := 1) fun t ht ↦ by
        rw [Set.uIcc_of_le (by norm_num)] at ht; simp only [centeredKernel1D_apply]
        rw [abs_of_nonneg (by linarith [ht.1]), abs_of_nonpos (by linarith),
          abs_of_nonneg (by linarith [ht.1])]; ring,
      abs_of_nonpos (by linarith)]; ring
  · rw [← intervalIntegral.integral_add_adjacent_intervals
        (hcont.intervalIntegrable 0 (1 / 2)) (hcont.intervalIntegrable (1 / 2) 1),
      ← intervalIntegral.integral_add_adjacent_intervals
        (hcont.intervalIntegrable (1 / 2) x) (hcont.intervalIntegrable x 1),
      intervalIntegral_eq_quad (c₂ := 0) (c₁ := 0) (c₀ := 1) fun t ht ↦ by
        rw [Set.uIcc_of_le (by norm_num)] at ht; simp only [centeredKernel1D_apply]
        rw [abs_of_nonpos (by linarith [ht.2]), abs_of_nonneg (by linarith),
          abs_of_nonpos (by linarith [ht.2])]; ring,
      intervalIntegral_eq_quad (c₂ := 0) (c₁ := γ ^ 2) (c₀ := 1 - γ ^ 2 / 2) fun t ht ↦ by
        rw [Set.uIcc_of_le hxh.le] at ht; simp only [centeredKernel1D_apply]
        rw [abs_of_nonneg (by linarith [ht.1]), abs_of_nonneg (by linarith),
          abs_of_nonpos (by linarith [ht.2])]; ring,
      intervalIntegral_eq_quad (c₂ := 0) (c₁ := 0) (c₀ := 1 + γ ^ 2 * (x - 1 / 2)) fun t ht ↦ by
        rw [Set.uIcc_of_le hx.2] at ht; simp only [centeredKernel1D_apply]
        rw [abs_of_nonneg (by linarith [ht.1]), abs_of_nonneg (by linarith),
          abs_of_nonneg (by linarith [ht.1])]; ring,
      abs_of_nonneg (by linarith)]; ring

/-- Double integral $\int_0^1 \int_0^1 k_\gamma(t, x)\,\mathrm{d}x\,\mathrm{d}t = 1 +
\gamma^2 / 12$. -/
theorem integral_integral_centeredKernel1D (γ : ℝ) :
    ∫ t in Set.Icc (0 : ℝ) 1, ∫ x in Set.Icc (0 : ℝ) 1, centeredKernel1D γ t x =
      1 + γ ^ 2 / 12 := by
  have hinner : Set.EqOn (fun t : ℝ ↦ ∫ x in Set.Icc (0 : ℝ) 1, centeredKernel1D γ t x)
      (fun t : ℝ ↦ 1 + (γ ^ 2 / 2) * (|t - 1 / 2| - |t - 1 / 2| ^ 2)) (Set.Icc 0 1) :=
    fun t ht ↦ by simp_rw [centeredKernel1D_symm γ t]; exact integral_centeredKernel1D_left ht
  rw [setIntegral_congr_fun measurableSet_Icc hinner, setIntegral_Icc_zero_one_eq_interval]
  have hcont : Continuous fun t : ℝ ↦ 1 + (γ ^ 2 / 2) * (|t - 1 / 2| - |t - 1 / 2| ^ 2) := by
    fun_prop
  rw [← intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable 0 (1 / 2)) (hcont.intervalIntegrable (1 / 2) 1),
    intervalIntegral_eq_quad (c₂ := -(γ ^ 2 / 2)) (c₁ := 0) (c₀ := 1 + γ ^ 2 / 8) fun t ht ↦ by
      rw [Set.uIcc_of_le (by norm_num)] at ht; rw [abs_of_nonpos (by linarith [ht.2])]; ring,
    intervalIntegral_eq_quad (c₂ := -(γ ^ 2 / 2)) (c₁ := γ ^ 2)
      (c₀ := 1 - 3 * γ ^ 2 / 8) fun t ht ↦ by
      rw [Set.uIcc_of_le (by norm_num)] at ht; rw [abs_of_nonneg (by linarith [ht.1])]; ring]; ring

/-- Diagonal integral $\int_0^1 k_\gamma(x, x)\,\mathrm{d}x = 1 + \gamma^2 / 4$. -/
theorem integral_centeredKernel1D_diag (γ : ℝ) :
    ∫ x in Set.Icc (0 : ℝ) 1, centeredKernel1D γ x x = 1 + γ ^ 2 / 4 := by
  simp_rw [centeredKernel1D_diag]
  rw [setIntegral_Icc_zero_one_eq_interval]
  have hcont : Continuous fun x : ℝ ↦ 1 + γ ^ 2 * |x - 1 / 2| := by fun_prop
  rw [← intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable 0 (1 / 2)) (hcont.intervalIntegrable (1 / 2) 1),
    intervalIntegral_eq_quad (c₂ := 0) (c₁ := -(γ ^ 2)) (c₀ := 1 + γ ^ 2 / 2) fun x hx ↦ by
      rw [Set.uIcc_of_le (by norm_num)] at hx; rw [abs_of_nonpos (by linarith [hx.2])]; ring,
    intervalIntegral_eq_quad (c₂ := 0) (c₁ := γ ^ 2) (c₀ := 1 - γ ^ 2 / 2) fun x hx ↦ by
      rw [Set.uIcc_of_le (by norm_num)] at hx; rw [abs_of_nonneg (by linarith [hx.1])]; ring]; ring

/-- $d$-dimensional marginal integral of `weightedCenteredKernel γ` under `uniformCubeMeasure d`
for $\boldsymbol{x} \in [0, 1]^d$. -/
theorem integral_weightedCenteredKernel_left {d : ℕ} (γ : Fin d → ℝ) {x : Fin d → ℝ}
    (hx : x ∈ Set.Icc (0 : Fin d → ℝ) 1) :
    ∫ t, weightedCenteredKernel γ t x ∂uniformCubeMeasure d =
      ∏ ℓ : Fin d, (1 + (γ ℓ ^ 2 / 2) * (|x ℓ - 1 / 2| - |x ℓ - 1 / 2| ^ 2)) := by
  simp_rw [weightedCenteredKernel_apply]
  rw [uniformCubeMeasure_def,
    integral_fintype_prod_eq_prod (fun ℓ t ↦ centeredKernel1D (γ ℓ) t (x ℓ))]
  exact Finset.prod_congr rfl fun ℓ _ ↦ integral_centeredKernel1D_left ⟨hx.1 ℓ, hx.2 ℓ⟩

/-- $d$-dimensional double integral of `weightedCenteredKernel γ` under `uniformCubeMeasure d`. -/
theorem integral_integral_weightedCenteredKernel {d : ℕ} (γ : Fin d → ℝ) :
    ∫ t, ∫ x, weightedCenteredKernel γ t x ∂uniformCubeMeasure d ∂uniformCubeMeasure d =
      ∏ ℓ : Fin d, (1 + γ ℓ ^ 2 / 12) := by
  have hinner : ∀ᵐ t ∂uniformCubeMeasure d,
      (∫ x, weightedCenteredKernel γ t x ∂uniformCubeMeasure d) =
        ∏ ℓ : Fin d, (1 + (γ ℓ ^ 2 / 2) * (|t ℓ - 1 / 2| - |t ℓ - 1 / 2| ^ 2)) := by
    filter_upwards [ae_mem_Icc_uniformCubeMeasure d] with t ht
    simp_rw [weightedCenteredKernel_symm γ t]
    exact integral_weightedCenteredKernel_left γ ht
  rw [integral_congr_ae hinner, uniformCubeMeasure_def,
    integral_fintype_prod_eq_prod
      (fun ℓ t ↦ 1 + (γ ℓ ^ 2 / 2) * (|t - 1 / 2| - |t - 1 / 2| ^ 2))]
  refine Finset.prod_congr rfl fun ℓ _ ↦ ?_
  rw [← integral_integral_centeredKernel1D (γ ℓ)]
  refine setIntegral_congr_fun measurableSet_Icc fun t ht ↦ ?_
  simp_rw [centeredKernel1D_symm (γ ℓ) t]
  exact (integral_centeredKernel1D_left ht).symm

/-- $d$-dimensional diagonal integral of `weightedCenteredKernel γ` under `uniformCubeMeasure d`. -/
theorem integral_weightedCenteredKernel_diag {d : ℕ} (γ : Fin d → ℝ) :
    ∫ x, weightedCenteredKernel γ x x ∂uniformCubeMeasure d =
      ∏ ℓ : Fin d, (1 + γ ℓ ^ 2 / 4) := by
  simp_rw [weightedCenteredKernel_apply]
  rw [uniformCubeMeasure_def,
    integral_fintype_prod_eq_prod (fun ℓ t ↦ centeredKernel1D (γ ℓ) t t)]
  exact Finset.prod_congr rfl fun ℓ _ ↦ integral_centeredKernel1D_diag (γ ℓ)

/-- Unweighted double integral $\int_{[0, 1]^d \times [0, 1]^d} K(\boldsymbol{t},
\boldsymbol{x})\,\mathrm{d}\boldsymbol{x}\,\mathrm{d}\boldsymbol{t} = (13/12)^d$. -/
theorem integral_integral_centeredKernel (d : ℕ) :
    ∫ t, ∫ x, centeredKernel d t x ∂uniformCubeMeasure d ∂uniformCubeMeasure d =
      (13 / 12 : ℝ) ^ d := by
  rw [centeredKernel_def, integral_integral_weightedCenteredKernel]
  simp only [one_pow, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  norm_num

/-- Unweighted diagonal integral $\int_{[0, 1]^d} K(\boldsymbol{x}, \boldsymbol{x})\,
\mathrm{d}\boldsymbol{x} = (5/4)^d$. -/
theorem integral_centeredKernel_diag (d : ℕ) :
    ∫ x, centeredKernel d x x ∂uniformCubeMeasure d = (5 / 4 : ℝ) ^ d := by
  rw [centeredKernel_def, integral_weightedCenteredKernel_diag]
  simp only [one_pow, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  norm_num

/-- Null-set discrepancy $\mathrm{discrepancy}(\emptyset, K_{\boldsymbol{\gamma}}) =
\sqrt{\prod_{\ell=1}^d (1 + \gamma_\ell^2 / 12)}$. -/
theorem kernelNullDiscrepancy_weightedCenteredKernel {d : ℕ} (γ : Fin d → ℝ) :
    kernelNullDiscrepancy (weightedCenteredKernel γ) = √(∏ ℓ : Fin d, (1 + γ ℓ ^ 2 / 12)) := by
  rw [kernelNullDiscrepancy_def, integral_integral_weightedCenteredKernel]

/-- Unweighted null-set discrepancy $\mathrm{discrepancy}(\emptyset, K) = \sqrt{(13/12)^d}$. -/
theorem kernelNullDiscrepancy_centeredKernel (d : ℕ) :
    kernelNullDiscrepancy (centeredKernel d) = √((13 / 12 : ℝ) ^ d) := by
  rw [kernelNullDiscrepancy_def, integral_integral_centeredKernel]

/-- Closed-form squared coordinate-weighted centered discrepancy for any $n$-node configuration
$P : \mathrm{Fin}\,n \to [0, 1]^d$. -/
theorem kernelDiscrepancySq_weightedCenteredKernel {d n : ℕ} (γ : Fin d → ℝ)
    {P : Fin n → Fin d → ℝ} (hP : ∀ i, P i ∈ Set.Icc (0 : Fin d → ℝ) 1) :
    kernelDiscrepancySq (weightedCenteredKernel γ) n P =
      (∏ ℓ : Fin d, (1 + γ ℓ ^ 2 / 12)) -
        (2 / (n : ℝ)) * ∑ i : Fin n, ∏ ℓ : Fin d,
          (1 + (γ ℓ ^ 2 / 2) * (|P i ℓ - 1 / 2| - |P i ℓ - 1 / 2| ^ 2)) +
        (1 / (n : ℝ) ^ 2) * ∑ i : Fin n, ∑ j : Fin n, weightedCenteredKernel γ (P i) (P j) := by
  rw [kernelDiscrepancySq_def, integral_integral_weightedCenteredKernel]
  congr 2; congr 1
  exact Finset.sum_congr rfl fun i _ ↦ integral_weightedCenteredKernel_left γ (hP i)

/-- Closed-form squared unweighted centered discrepancy for any $n$-node configuration
$P : \mathrm{Fin}\,n \to [0, 1]^d$. -/
theorem kernelDiscrepancySq_centeredKernel {d n : ℕ} {P : Fin n → Fin d → ℝ}
    (hP : ∀ i, P i ∈ Set.Icc (0 : Fin d → ℝ) 1) :
    kernelDiscrepancySq (centeredKernel d) n P =
      (13 / 12 : ℝ) ^ d -
        (2 / (n : ℝ)) * ∑ i : Fin n, ∏ ℓ : Fin d,
          (1 + (1 / 2 : ℝ) * (|P i ℓ - 1 / 2| - |P i ℓ - 1 / 2| ^ 2)) +
        (1 / (n : ℝ) ^ 2) * ∑ i : Fin n, ∑ j : Fin n, centeredKernel d (P i) (P j) := by
  rw [centeredKernel_def, kernelDiscrepancySq_weightedCenteredKernel _ hP]
  have h1 : (∏ _ℓ : Fin d, (1 + (1 : ℝ) ^ 2 / 12)) = (13 / 12 : ℝ) ^ d := by
    simp only [one_pow, Finset.prod_const, Finset.card_univ, Fintype.card_fin]; norm_num
  have h2 : (1 : ℝ) ^ 2 / 2 = 1 / 2 := by norm_num
  rw [h1]; simp_rw [h2]

/-- **Exact bridge to `NumberTheory.Discrepancy.l2CenteredDiscrepancySq`**: for $n \ge 1$ and any
configuration $P : \mathrm{Fin}\,n \to [0, 1)^d$, the RKHS squared centered kernel discrepancy
equals Hickernell's geometric unnormalized centered $L_2$ discrepancy divided by $n^2$. -/
theorem kernelDiscrepancySq_centeredKernel_eq_l2CenteredDiscrepancySq {d n : ℕ} (hn : 1 ≤ n)
    {P : Fin n → Fin d → ℝ} (hP : ∀ i, P i ∈ MeasureTheory.unitCube d) :
    kernelDiscrepancySq (centeredKernel d) n P =
      NumberTheory.Discrepancy.l2CenteredDiscrepancySq P / (n : ℝ) ^ 2 := by
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have hP_Icc : ∀ i, P i ∈ Set.Icc (0 : Fin d → ℝ) 1 := fun i ↦
    ⟨fun ℓ ↦ (MeasureTheory.mem_unitCube.mp (hP i) ℓ).1,
     fun ℓ ↦ (MeasureTheory.mem_unitCube.mp (hP i) ℓ).2.le⟩
  rw [kernelDiscrepancySq_centeredKernel hP_Icc,
    NumberTheory.Discrepancy.l2CenteredDiscrepancySq_eq_hickernell hP]
  have hterm1 : ∀ i : Fin n,
      (∏ ℓ : Fin d, (1 + (1 / 2 : ℝ) * (|P i ℓ - 1 / 2| - |P i ℓ - 1 / 2| ^ 2))) =
        ∏ ℓ : Fin d, (1 + 1 / 2 * |P i ℓ - 1 / 2| - 1 / 2 * |P i ℓ - 1 / 2| ^ 2) :=
    fun i ↦ Finset.prod_congr rfl fun _ _ ↦ by ring
  have hterm2 : ∀ i j : Fin n, centeredKernel d (P i) (P j) =
      ∏ ℓ : Fin d,
        (1 + 1 / 2 * |P i ℓ - 1 / 2| + 1 / 2 * |P j ℓ - 1 / 2| - 1 / 2 * |P i ℓ - P j ℓ|) :=
    fun i j ↦ by
      rw [centeredKernel_apply]
      exact Finset.prod_congr rfl fun _ _ ↦ by ring
  simp_rw [hterm1, hterm2]
  field_simp [hn0]

/-- Expected squared coordinate-weighted centered discrepancy for $n \ge 1$ i.i.d. uniform nodes on
$[0, 1]^d$. -/
theorem integral_kernelDiscrepancySq_weightedCenteredKernel_iid {d n : ℕ} (hn : 1 ≤ n)
    (γ : Fin d → ℝ) :
    ∫ ω, kernelDiscrepancySq (weightedCenteredKernel γ) n (fun i : Fin n ↦ ω i.val)
        ∂uniformCubeSeqMeasure d =
      (n : ℝ)⁻¹ * ((∏ ℓ : Fin d, (1 + γ ℓ ^ 2 / 4)) - ∏ ℓ : Fin d, (1 + γ ℓ ^ 2 / 12)) := by
  rw [integral_kernelDiscrepancySq_uniformCubeSeqMeasure hn
    (continuousOn_uncurry_weightedCenteredKernel γ),
    integral_weightedCenteredKernel_diag, integral_integral_weightedCenteredKernel]

/-- Expected squared unweighted centered discrepancy for $n \ge 1$ i.i.d. uniform nodes on
$[0, 1]^d$: $n^{-1}\bigl((5/4)^d - (13/12)^d\bigr)$. -/
theorem integral_kernelDiscrepancySq_centeredKernel_iid {d n : ℕ} (hn : 1 ≤ n) :
    ∫ ω, kernelDiscrepancySq (centeredKernel d) n (fun i : Fin n ↦ ω i.val)
        ∂uniformCubeSeqMeasure d =
      (n : ℝ)⁻¹ * ((5 / 4 : ℝ) ^ d - (13 / 12 : ℝ) ^ d) := by
  rw [integral_kernelDiscrepancySq_uniformCubeSeqMeasure hn
    (continuousOn_uncurry_centeredKernel d),
    integral_centeredKernel_diag, integral_integral_centeredKernel]

/-! ### 5. Filtered Weighted Centered Kernel and Shifted Lattices -/

private lemma fract_add_eq_self_of_lt {x t : ℝ} (hx : 0 ≤ x) (ht : 0 ≤ t) (hsum : x + t < 1) :
    Int.fract (x + t) = x + t :=
  Int.fract_eq_self.mpr ⟨by linarith, hsum⟩

private lemma fract_add_eq_sub_one_of_ge {x t : ℝ} (hx : x < 1) (ht : t < 1) (hsum : 1 ≤ x + t) :
    Int.fract (x + t) = x + t - 1 := by
  have hf : ⌊x + t⌋ = 1 := Int.floor_eq_iff.mpr ⟨by norm_num; linarith, by norm_num; linarith⟩
  rw [Int.fract, hf]; simp

private lemma intervalIntegral_eq_quad_Ioo {a b c₂ c₁ c₀ : ℝ} {f : ℝ → ℝ} (hab : a ≤ b)
    (h : ∀ t ∈ Set.Ioo a b, f t = c₂ * t ^ 2 + c₁ * t + c₀) :
    ∫ t in a..b, f t =
      c₂ * (b ^ 3 - a ^ 3) / 3 + c₁ * (b ^ 2 - a ^ 2) / 2 + c₀ * (b - a) := by
  rw [intervalIntegral.integral_of_le hab, ← setIntegral_congr_set Ioo_ae_eq_Ioc,
    setIntegral_congr_fun measurableSet_Ioo h, setIntegral_congr_set Ioo_ae_eq_Ioc,
    ← intervalIntegral.integral_of_le hab, intervalIntegral_quad1D]

/-- One-dimensional shift-filtered centered kernel integral on $[0, 1)$: for $x \in [0, 1)$,
$\int_0^1 k_\gamma(\{x + t\}, t)\,\mathrm{d}t = 1 + \gamma^2\bigl(1/4 - x(1 - x)\bigr)$. -/
theorem filteredKernel_centeredKernel1D {γ x : ℝ} (hx : x ∈ Set.Ico (0 : ℝ) 1) :
    ∫ t in Set.Icc (0 : ℝ) 1, centeredKernel1D γ (Int.fract (x + t)) t =
      1 + γ ^ 2 * (1 / 4 - x * (1 - x)) := by
  let g : ℝ → ℝ := fun t ↦ centeredKernel1D γ (Int.fract (x + t)) t
  have hg_meas : Measurable g :=
    (continuous_centeredKernel1D γ).measurable.comp
      (((measurable_const.add measurable_id).fract).prodMk measurable_id)
  have hg_int : ∀ a b : ℝ, IntervalIntegrable g volume a b := fun a b ↦ by
    refine (IntegrableOn.of_bound measure_Icc_lt_top hg_meas.aestronglyMeasurable
      (1 + |γ ^ 2 / 2| * (2 * (|a| + |b|) + 2)) ?_).intervalIntegrable
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    simp only [g, centeredKernel1D_apply]
    have hfr0 := Int.fract_nonneg (x + t)
    have hfr1 := (Int.fract_lt_one (x + t)).le
    have hmin : -(|a| + |b|) ≤ min a b :=
      le_min (by linarith [neg_abs_le a, abs_nonneg b]) (by linarith [neg_abs_le b, abs_nonneg a])
    have hmax : max a b ≤ |a| + |b| :=
      max_le (by linarith [le_abs_self a, abs_nonneg b]) (by linarith [le_abs_self b, abs_nonneg a])
    have ht_le : |t| ≤ |a| + |b| :=
      abs_le.mpr ⟨by linarith [ht.1, hmin], by linarith [ht.2, hmax]⟩
    have hb1 : |Int.fract (x + t) - 1 / 2| ≤ 1 / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
    have hb2 : |t - 1 / 2| ≤ |t| + 1 / 2 := (abs_sub _ _).trans (by norm_num)
    have hb3 : |Int.fract (x + t) - t| ≤ 1 + |t| :=
      (abs_sub _ _).trans (by rw [abs_of_nonneg hfr0]; linarith)
    have hsum_nn : 0 ≤ |Int.fract (x + t) - 1 / 2| + |t - 1 / 2| :=
      add_nonneg (abs_nonneg _) (abs_nonneg _)
    have hcomb : |(|Int.fract (x + t) - 1 / 2| + |t - 1 / 2| - |Int.fract (x + t) - t|)| ≤
        2 * (|a| + |b|) + 2 :=
      (abs_sub _ _).trans (by rw [abs_of_nonneg hsum_nn, abs_abs]; linarith)
    rw [Real.norm_eq_abs]
    refine (abs_add_le _ _).trans ?_
    rw [abs_one, abs_mul]
    exact add_le_add (le_refl _) (mul_le_mul_of_nonneg_left hcomb (abs_nonneg _))
  rw [setIntegral_Icc_zero_one_eq_interval]
  change ∫ t in (0 : ℝ)..1, g t = _
  rcases le_or_gt x (1 / 2) with hxh | hxh
  · rw [← intervalIntegral.integral_add_adjacent_intervals (hg_int 0 (1 / 2 - x))
        (hg_int (1 / 2 - x) 1),
      ← intervalIntegral.integral_add_adjacent_intervals (hg_int (1 / 2 - x) (1 / 2))
        (hg_int (1 / 2) 1),
      ← intervalIntegral.integral_add_adjacent_intervals (hg_int (1 / 2) (1 - x))
        (hg_int (1 - x) 1),
      intervalIntegral_eq_quad_Ioo (c₂ := 0) (c₁ := -(γ ^ 2))
        (c₀ := 1 + (γ ^ 2 / 2) * (1 - 2 * x)) (by linarith) fun t ht ↦ by
        simp only [g, centeredKernel1D_apply]
        rw [fract_add_eq_self_of_lt hx.1 ht.1.le (by linarith [ht.2]),
          abs_of_nonpos (by linarith [ht.2]), abs_of_nonpos (by linarith [ht.2, hx.1]),
          show x + t - t = x by ring, abs_of_nonneg hx.1]; ring,
      intervalIntegral_eq_quad_Ioo (c₂ := 0) (c₁ := 0) (c₀ := 1) (by linarith [hx.1]) fun t ht ↦ by
        simp only [g, centeredKernel1D_apply]
        rw [fract_add_eq_self_of_lt hx.1 (by linarith [ht.1]) (by linarith [ht.2]),
          abs_of_nonneg (by linarith [ht.1]), abs_of_nonpos (by linarith [ht.2]),
          show x + t - t = x by ring, abs_of_nonneg hx.1]; ring,
      intervalIntegral_eq_quad_Ioo (c₂ := 0) (c₁ := γ ^ 2) (c₀ := 1 - γ ^ 2 / 2) (by linarith)
        fun t ht ↦ by
        simp only [g, centeredKernel1D_apply]
        rw [fract_add_eq_self_of_lt hx.1 (by linarith [ht.1]) (by linarith [ht.2]),
          abs_of_nonneg (by linarith [ht.1, hx.1]), abs_of_nonneg (by linarith [ht.1]),
          show x + t - t = x by ring, abs_of_nonneg hx.1]; ring,
      intervalIntegral_eq_quad_Ioo (c₂ := 0) (c₁ := 0) (c₀ := 1) (by linarith [hx.1]) fun t ht ↦ by
        simp only [g, centeredKernel1D_apply]
        rw [fract_add_eq_sub_one_of_ge hx.2 ht.2 (by linarith [ht.1]),
          abs_of_nonpos (by linarith [ht.2]), abs_of_nonneg (by linarith [ht.1]),
          show x + t - 1 - t = x - 1 by ring, abs_of_neg (by linarith [hx.2])]; ring]; ring
  · rw [← intervalIntegral.integral_add_adjacent_intervals (hg_int 0 (1 - x))
        (hg_int (1 - x) 1),
      ← intervalIntegral.integral_add_adjacent_intervals (hg_int (1 - x) (1 / 2))
        (hg_int (1 / 2) 1),
      ← intervalIntegral.integral_add_adjacent_intervals (hg_int (1 / 2) (3 / 2 - x))
        (hg_int (3 / 2 - x) 1),
      intervalIntegral_eq_quad_Ioo (c₂ := 0) (c₁ := 0) (c₀ := 1) (by linarith [hx.2]) fun t ht ↦ by
        simp only [g, centeredKernel1D_apply]
        rw [fract_add_eq_self_of_lt hx.1 ht.1.le (by linarith [ht.2]),
          abs_of_nonneg (by linarith [ht.1]), abs_of_nonpos (by linarith [ht.2]),
          show x + t - t = x by ring, abs_of_nonneg (by linarith)]; ring,
      intervalIntegral_eq_quad_Ioo (c₂ := 0) (c₁ := -(γ ^ 2)) (c₀ := 1 + γ ^ 2 / 2) (by linarith)
        fun t ht ↦ by
        simp only [g, centeredKernel1D_apply]
        rw [fract_add_eq_sub_one_of_ge hx.2 (by linarith [ht.2]) (by linarith [ht.1]),
          abs_of_nonpos (by linarith [ht.2, hx.2]), abs_of_nonpos (by linarith [ht.2]),
          show x + t - 1 - t = x - 1 by ring, abs_of_neg (by linarith [hx.2])]; ring,
      intervalIntegral_eq_quad_Ioo (c₂ := 0) (c₁ := 0) (c₀ := 1) (by linarith [hx.2]) fun t ht ↦ by
        simp only [g, centeredKernel1D_apply]
        rw [fract_add_eq_sub_one_of_ge hx.2 (by linarith [ht.2]) (by linarith [ht.1]),
          abs_of_nonpos (by linarith [ht.2]), abs_of_nonneg (by linarith [ht.1]),
          show x + t - 1 - t = x - 1 by ring, abs_of_neg (by linarith [hx.2])]; ring,
      intervalIntegral_eq_quad_Ioo (c₂ := 0) (c₁ := γ ^ 2)
        (c₀ := 1 + (γ ^ 2 / 2) * (2 * x - 3)) (by linarith) fun t ht ↦ by
        simp only [g, centeredKernel1D_apply]
        rw [fract_add_eq_sub_one_of_ge hx.2 ht.2 (by linarith [ht.1]),
          abs_of_nonneg (by linarith [ht.1]), abs_of_nonneg (by linarith [ht.1, hx.2]),
          show x + t - 1 - t = x - 1 by ring, abs_of_neg (by linarith [hx.2])]; ring]; ring

/-- Closed-form shift-filtered coordinate-weighted centered kernel on $[0, 1)^d$:
$\widetilde{K}_{\boldsymbol{\gamma}}(\boldsymbol{x}) = \prod_{\ell=1}^d \bigl(1 +
\gamma_\ell^2 (1/4 - x_\ell (1 - x_\ell))\bigr)$. -/
theorem filteredKernel_weightedCenteredKernel {d : ℕ} (γ : Fin d → ℝ) {x : Fin d → ℝ}
    (hx : x ∈ MeasureTheory.unitCube d) :
    filteredKernel (weightedCenteredKernel γ) x =
      ∏ ℓ : Fin d, (1 + γ ℓ ^ 2 * (1 / 4 - x ℓ * (1 - x ℓ))) := by
  rw [filteredKernel_apply]
  simp_rw [weightedCenteredKernel_apply, modOneAdd_apply]
  rw [uniformCubeMeasure_def,
    integral_fintype_prod_eq_prod (fun ℓ t ↦ centeredKernel1D (γ ℓ) (Int.fract (x ℓ + t)) t)]
  exact Finset.prod_congr rfl fun ℓ _ ↦
    filteredKernel_centeredKernel1D (MeasureTheory.mem_unitCube.mp hx ℓ)

/-- Integral of the shift-filtered coordinate-weighted centered kernel over $[0, 1]^d$:
$\int_{[0, 1]^d} \widetilde{K}_{\boldsymbol{\gamma}}(\boldsymbol{x})\,
\mathrm{d}\boldsymbol{x} = \prod_{\ell=1}^d (1 + \gamma_\ell^2 / 12)$. -/
theorem integral_filteredKernel_weightedCenteredKernel {d : ℕ} (γ : Fin d → ℝ) :
    ∫ x, filteredKernel (weightedCenteredKernel γ) x ∂uniformCubeMeasure d =
      ∏ ℓ : Fin d, (1 + γ ℓ ^ 2 / 12) := by
  rw [integral_filteredKernel_eq (continuousOn_uncurry_weightedCenteredKernel γ),
    integral_integral_weightedCenteredKernel]

/-- Explicit $\mathcal{O}(dn)$ single-sum formula for the mean squared coordinate-weighted centered
discrepancy of a randomly shifted rank-$1$ lattice. -/
theorem integral_kernelDiscrepancySq_shiftedLattice_weightedCenteredKernel {d n : ℕ} (hn : 1 ≤ n)
    (h : Fin d → ℤ) (γ : Fin d → ℝ) :
    ∫ Δ, kernelDiscrepancySq (weightedCenteredKernel γ) n
        (fun i : Fin n ↦ modOneAdd (latticeNode n h i.val) Δ) ∂uniformCubeMeasure d =
      (1 / (n : ℝ)) * (∑ i : Fin n, ∏ ℓ : Fin d,
        (1 + γ ℓ ^ 2 * (1 / 4 - latticeNode n h i.val ℓ * (1 - latticeNode n h i.val ℓ)))) -
        ∏ ℓ : Fin d, (1 + γ ℓ ^ 2 / 12) := by
  rw [integral_kernelDiscrepancySq_shiftedLattice hn h
      (continuousOn_uncurry_weightedCenteredKernel γ),
    integral_filteredKernel_weightedCenteredKernel]
  congr 2
  exact Finset.sum_congr rfl fun i _ ↦
    filteredKernel_weightedCenteredKernel γ (latticeNode_mem_unitCube n h i.val)

/-! ### 6. Counterexamples to Typographical Formula Variants -/

/-- Counterexample showing that replacing $|x_{i\ell} - 1/2|^2$ by $|x_{i\ell} - 1/2|^d$ in the
unweighted centered discrepancy cross term fails at $d = 3, n = 1, P_0 = (0, 0, 0) \in [0, 1)^3$
(even with `$+$` before $n^{-2}\sum_{i,j}$), and that omitting the `$+$` sign (yielding
standard-precedence juxtaposition $A - B \cdot C$) fails at $d = 2, n = 1, P_0 = (0, 0) \in
[0, 1)^2$ where the exponent $d = 2$ agrees with the true formula. -/
theorem erratum_ctrdisc_exponent_counterexample :
    (let P₃ : Fin 1 → Fin 3 → ℝ := fun _ _ ↦ 0
     (13 / 12 : ℝ) ^ 3 -
         (2 / (1 : ℝ)) * ∑ i : Fin 1, ∏ ℓ : Fin 3,
           (1 + (1 / 2 : ℝ) * (|P₃ i ℓ - 1 / 2| - |P₃ i ℓ - 1 / 2| ^ 3)) +
         (1 / (1 : ℝ) ^ 2) * ∑ i : Fin 1, ∑ j : Fin 1, centeredKernel 3 (P₃ i) (P₃ j) ≠
       kernelDiscrepancySq (centeredKernel 3) 1 P₃) ∧
    (let P₂ : Fin 1 → Fin 2 → ℝ := fun _ _ ↦ 0
     (13 / 12 : ℝ) ^ 2 -
         ((2 / (1 : ℝ)) * ∑ i : Fin 1, ∏ ℓ : Fin 2,
           (1 + (1 / 2 : ℝ) * (|P₂ i ℓ - 1 / 2| - |P₂ i ℓ - 1 / 2| ^ 2))) *
         ((1 / (1 : ℝ) ^ 2) * ∑ i : Fin 1, ∑ j : Fin 1, centeredKernel 2 (P₂ i) (P₂ j)) ≠
       kernelDiscrepancySq (centeredKernel 2) 1 P₂) := by
  constructor
  · dsimp only
    rw [kernelDiscrepancySq_centeredKernel (fun _ ↦ ⟨fun _ ↦ le_refl 0, fun _ ↦ zero_le_one⟩)]
    simp only [Fin.sum_univ_one, Fin.prod_univ_three, centeredKernel_apply]
    norm_num
  · dsimp only
    rw [kernelDiscrepancySq_centeredKernel (fun _ ↦ ⟨fun _ ↦ le_refl 0, fun _ ↦ zero_le_one⟩)]
    simp only [Fin.sum_univ_one, Fin.prod_univ_two, centeredKernel_apply]
    norm_num

/-- Counterexample showing that using the non-reciprocal weight $\gamma^2$ in the $1$-dimensional
weighted anchored Sobolev inner product fails the reproducing property: for $d = 1, \gamma = 2,
x = 0 \in [0, 1]$, and $f(t) = t$, the weight $\gamma^2$ yields $-15 / 2 \neq 0 = f(0)$, whereas
the reciprocal weight $(\gamma^2)^{-1}$ reproduces $f(0) = 0$. -/
theorem erratum_wtctr_inner_weight_counterexample :
    centeredKernel1D 2 (1 / 2) 0 * ((1 / 2 : ℝ)) +
        (2 : ℝ) ^ 2 * (∫ t in (0 : ℝ)..1, centeredKernel1D_deriv 2 0 t * 1) = -15 / 2 ∧
      (-15 / 2 : ℝ) ≠ 0 ∧
      centeredSobolevInner1D 2 (fun t ↦ centeredKernel1D 2 t 0) id
        (centeredKernel1D_deriv 2 0) (fun _ ↦ 1) = 0 := by
  refine ⟨?_, by norm_num, ?_⟩
  · have heq : (fun t : ℝ ↦ centeredKernel1D_deriv 2 0 t * 1) =
        (Set.Ioo (0 : ℝ) (1 / 2)).indicator (fun _ ↦ (-4 : ℝ)) := by
      ext t; rw [centeredKernel1D_deriv_def, ite_eq_left (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      by_cases ht : t ∈ Set.Ioo (0 : ℝ) (1 / 2)
      · rw [ite_eq_left ht, Set.indicator_of_mem ht]; norm_num
      · rw [ite_eq_right ht, Set.indicator_of_notMem ht]; norm_num
    rw [centeredKernel1D_half_left, heq, intervalIntegral.integral_of_le zero_le_one,
      setIntegral_indicator measurableSet_Ioo,
      Set.inter_eq_right.mpr (fun t ht ↦ by
        rw [Set.mem_Ioo] at ht
        exact show t ∈ Set.Ioc (0 : ℝ) 1 from ⟨ht.1, ht.2.le.trans (by norm_num)⟩),
      setIntegral_const, smul_eq_mul, measureReal_def, Real.volume_Ioo]
    norm_num
  · exact centeredSobolevInner1D_reproducing (by norm_num) ⟨le_refl 0, zero_le_one⟩
      (fun t _ ↦ hasDerivAt_id t) intervalIntegrable_const

/-- Counterexample showing that including the empty subset $u = \emptyset$ in the weighted
centered variation sum assigns nonzero variation to constants: for $d = 1, \gamma = (1)$, and
$f \equiv 1$ (`Df ∅ = 1`, `Df {0} = 0`), the full sum gives $1 \neq 0$, whereas
`weightedCenteredVariation` (excluding $\emptyset$) gives $0$, matching
`rkhsVariation (weightedCenteredOneH γ) (weightedCenteredOneH γ) = 0`. -/
theorem erratum_wtctrvariation_empty_subset_counterexample :
    let γ : Fin 1 → ℝ := fun _ ↦ 1
    let Df : Finset (Fin 1) → (Fin 1 → ℝ) → ℝ := fun u _ ↦ if u = ∅ then 1 else 0
    √(∑ u : Finset (Fin 1),
        (∏ ℓ ∈ u, (γ ℓ ^ 2)⁻¹) * ∫ x, (Df u x) ^ 2 ∂uniformCubeMeasure 1) = 1 ∧
      weightedCenteredVariation γ Df = 0 ∧
      rkhsVariation (weightedCenteredOneH γ) (weightedCenteredOneH γ) = 0 := by
  intro γ Df
  refine ⟨?_, ?_, ?_⟩
  · rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (∅ : Finset (Fin 1)))]
    have hrest : (∑ u ∈ (Finset.univ : Finset (Finset (Fin 1))).erase ∅,
        (∏ ℓ ∈ u, (γ ℓ ^ 2)⁻¹) * ∫ x, (Df u x) ^ 2 ∂uniformCubeMeasure 1) = 0 := by
      refine Finset.sum_eq_zero fun u hu ↦ ?_
      have hne : u ≠ ∅ := (Finset.mem_erase.mp hu).1
      simp [Df, hne]
    rw [hrest, add_zero]
    simp [Df, probReal_univ]
  · rw [weightedCenteredVariation_def]
    have hrest : (∑ u ∈ (Finset.univ : Finset (Finset (Fin 1))).erase ∅,
        (∏ ℓ ∈ u, (γ ℓ ^ 2)⁻¹) * ∫ x, (Df u x) ^ 2 ∂uniformCubeMeasure 1) = 0 := by
      refine Finset.sum_eq_zero fun u hu ↦ ?_
      have hne : u ≠ ∅ := (Finset.mem_erase.mp hu).1
      simp [Df, hne]
    rw [hrest, Real.sqrt_zero]
  · simpa using rkhsVariation_smul_oneH (weightedCenteredOneH γ) 1

/-- Counterexample showing that an extra outer power $d$ inside the leading product
$\prod_{\ell=1}^d (1 + \gamma_\ell^2 / 12)^d$ disagrees with the squared weighted centered
discrepancy: at $d = 2, \gamma = (1, 1), n = 1, P_0 = (1/2, 1/2) \in [0, 1)^2$, it evaluates to
$(13/12)^4 - 1$, strictly unequal to
`kernelDiscrepancySq (weightedCenteredKernel γ) 1 P = (13/12)^2 - 1`. -/
theorem erratum_wtctrdisc_outer_power_counterexample :
    let γ : Fin 2 → ℝ := fun _ ↦ 1
    let P : Fin 1 → Fin 2 → ℝ := fun _ _ ↦ 1 / 2
    (∏ ℓ : Fin 2, (1 + γ ℓ ^ 2 / 12) ^ 2) -
        (2 / (1 : ℝ)) * ∑ i : Fin 1, ∏ ℓ : Fin 2,
          (1 + (γ ℓ ^ 2 / 2) * (|P i ℓ - 1 / 2| - |P i ℓ - 1 / 2| ^ 2)) +
        (1 / (1 : ℝ) ^ 2) * ∑ i : Fin 1, ∑ j : Fin 1, weightedCenteredKernel γ (P i) (P j) ≠
      kernelDiscrepancySq (weightedCenteredKernel γ) 1 P := by
  intro γ P
  rw [kernelDiscrepancySq_weightedCenteredKernel γ
    (fun _ ↦ ⟨fun _ ↦ by dsimp [P]; norm_num, fun _ ↦ by dsimp [P]; norm_num⟩)]
  simp only [γ, P, Fin.sum_univ_one, Fin.prod_univ_two, weightedCenteredKernel_half_left]
  norm_num

end Papers.arxiv_2502_03644

