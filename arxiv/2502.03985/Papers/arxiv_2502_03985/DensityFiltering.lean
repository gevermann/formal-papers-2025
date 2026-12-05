module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonas Tucek, Miloslav Capek, Lukas Jelinek,
   "Density-Based Topology Optimization for Characteristic Modes Manipulation",
   arXiv:2502.03985v1, https://arxiv.org/abs/2502.03985v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2502_03985/README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Data.Matrix.Basic

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Density and Smooth Heaviside Projection Filtering

This module formalizes the spatial conic density filter, the smooth hyperbolic-tangent Heaviside
projection filter used in the `β`-continuation scheme, their composition into the physical filtered
density, postprocessing hard thresholding to binary `{0, 1}` designs, and the multivariable
sensitivity pullback chain rule for density-based topology optimization of characteristic modes in
Jonas Tucek, Miloslav Capek, and Lukas Jelinek, *Density-Based Topology Optimization for
Characteristic Modes Manipulation* (`arXiv:2502.03985v1`).

## Main declarations

* `Papers.arxiv_2502_03985.IsDesignBox`, `Papers.arxiv_2502_03985.isDesignBox_zero`,
  `Papers.arxiv_2502_03985.isDesignBox_one`,
  `Papers.arxiv_2502_03985.isDesignBox_const_half`,
  `Papers.arxiv_2502_03985.convex_isDesignBox`: unit design box `0 ≤ ρ_t ≤ 1`, boundary and
  uniform `1 / 2` inhabitants, and convexity of `{ρ | IsDesignBox ρ}`.
* `Papers.arxiv_2502_03985.conicFilterWeight`,
  `Papers.arxiv_2502_03985.rowSum_conicFilterWeight_pos`:
  spatial conic filter weights `max 0 (Rmin - dist (centers i) (centers j))` and strict positivity
  of every row sum for `0 < Rmin`.
* `Papers.arxiv_2502_03985.densityFilter`, `Papers.arxiv_2502_03985.densityFilter_const`,
  `Papers.arxiv_2502_03985.densityFilter_add`, `Papers.arxiv_2502_03985.densityFilter_smul`,
  `Papers.arxiv_2502_03985.isDesignBox_densityFilter`,
  `Papers.arxiv_2502_03985.hasDerivAt_densityFilter_coord`: row-normalized linear density filter,
  constant preservation, linearity, design-box invariance, and coordinate partial derivative.
* `Papers.arxiv_2502_03985.heavisideScalar`,
  `Papers.arxiv_2502_03985.heavisideScalarDeriv`,
  `Papers.arxiv_2502_03985.heavisideDenom_pos`,
  `Papers.arxiv_2502_03985.heavisideScalar_zero`,
  `Papers.arxiv_2502_03985.heavisideScalar_one`,
  `Papers.arxiv_2502_03985.heavisideScalar_half`,
  `Papers.arxiv_2502_03985.strictMono_heavisideScalar`,
  `Papers.arxiv_2502_03985.heavisideScalar_mem_Icc`,
  `Papers.arxiv_2502_03985.hasDerivAt_heavisideScalar`,
  `Papers.arxiv_2502_03985.heavisideScalarDeriv_pos`:
  smooth Heaviside projection scalar, boundary and midpoint values, strict monotonicity, `[0, 1]`
  invariance, and exact positive derivative.
* `Papers.arxiv_2502_03985.heavisideFilter`, `Papers.arxiv_2502_03985.filteredDensity`,
  `Papers.arxiv_2502_03985.isDesignBox_heavisideFilter`,
  `Papers.arxiv_2502_03985.isDesignBox_filteredDensity`,
  `Papers.arxiv_2502_03985.isDesignBox_filteredDensity_conic`,
  `Papers.arxiv_2502_03985.filteredDensity_const_half`: coordinatewise projection filter and
  composed physical filtered density preserving the design box and uniform `1 / 2` initialization.
* `Papers.arxiv_2502_03985.hardThreshold`,
  `Papers.arxiv_2502_03985.isDesignBox_hardThreshold`,
  `Papers.arxiv_2502_03985.tendsto_heavisideScalar_atTop_of_lt`,
  `Papers.arxiv_2502_03985.tendsto_heavisideScalar_atTop_of_gt`,
  `Papers.arxiv_2502_03985.tendsto_heavisideScalar_atTop_self`,
  `Papers.arxiv_2502_03985.tendsto_heavisideFilter_atTop_hardThreshold`: postprocessing binary
  hard thresholding and the `β → +∞` continuation limit connecting `heavisideFilter` to
  `hardThreshold`.
* `Papers.arxiv_2502_03985.hasDerivAt_filteredDensity_coord`,
  `Papers.arxiv_2502_03985.hasDerivAt_comp_filteredDensity_coord`: coordinate sensitivity of the
  physical filtered density and Fréchet pullback chain rule for composite objectives and
  constraints.

## Source correspondence

* `main.tex`, Section III (`\label{sec:Manipulation}`, lines
  634–656): design
  box `0 ≤ ρ_t ≤ 1`, density filter `\mathcal{D}`, smooth Heaviside projection filter
  `\mathcal{H}` (`\cite{wang2011projection}`, `\cite{tucek2023TopOptMoM_minQ}`), physical filtered
  density `\bar{\tilde{\rho}}_t = \mathcal{H}(\mathcal{D}(\rho_t))`, and filtered sensitivity
  pullback.
* `main.tex`, Section IV (`\label{sec:flowchart}`, lines 676–680):
  `β`-continuation scheme and postprocessing hard thresholding to `{0, 1}^{T × 1}`.
* `main.tex`, Section V (`\label{sec:examples}`, line 687): uniform
  initial density `ρ_t = 0.5` and spatial conic filter radius `R_min`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2502_03985

/-! ### Elementary `Real.tanh` helpers -/

private lemma tanh_eq_one_sub_two_div (x : ℝ) :
    Real.tanh x = 1 - 2 / (Real.exp (2 * x) + 1) := by
  have hexp : 0 < Real.exp x := Real.exp_pos x
  have hsum1 : Real.exp x + Real.exp (-x) ≠ 0 :=
    (add_pos hexp (Real.exp_pos (-x))).ne'
  have hsum2 : Real.exp (2 * x) + 1 ≠ 0 := by positivity
  rw [Real.tanh_eq, two_mul, Real.exp_add, Real.exp_neg]
  field_simp [hexp.ne', hsum1, hsum2]
  ring

private lemma strictMono_tanh : StrictMono Real.tanh := by
  intro x y hxy
  rw [tanh_eq_one_sub_two_div x, tanh_eq_one_sub_two_div y]
  have hx_pos : 0 < Real.exp (2 * x) + 1 := by positivity
  have hlt : Real.exp (2 * x) + 1 < Real.exp (2 * y) + 1 := by
    linarith [Real.exp_lt_exp.mpr (by linarith : 2 * x < 2 * y)]
  have hdiv : 2 / (Real.exp (2 * y) + 1) < 2 / (Real.exp (2 * x) + 1) :=
    div_lt_div_of_pos_left two_pos hx_pos hlt
  linarith

private lemma hasDerivAt_tanh (x : ℝ) :
    HasDerivAt Real.tanh (1 - Real.tanh x ^ 2) x := by
  have hcosh : Real.cosh x ≠ 0 := (Real.cosh_pos x).ne'
  have hquot :
      HasDerivAt (fun y ↦ Real.sinh y / Real.cosh y)
        ((Real.cosh x * Real.cosh x - Real.sinh x * Real.sinh x) / Real.cosh x ^ 2) x :=
    (Real.hasDerivAt_sinh x).div (Real.hasDerivAt_cosh x) hcosh
  have hfn : (fun y ↦ Real.sinh y / Real.cosh y) = Real.tanh :=
    funext fun y ↦ (Real.tanh_eq_sinh_div_cosh y).symm
  have hval :
      (Real.cosh x * Real.cosh x - Real.sinh x * Real.sinh x) / Real.cosh x ^ 2 =
        1 - Real.tanh x ^ 2 := by
    rw [Real.tanh_eq_sinh_div_cosh x]
    field_simp [hcosh]
  rwa [hfn, hval] at hquot

private lemma tendsto_tanh_atTop :
    Filter.Tendsto Real.tanh Filter.atTop (nhds 1) := by
  have hfn : Real.tanh = fun x ↦ 1 - 2 * (Real.exp (2 * x) + 1)⁻¹ := by
    ext x
    rw [tanh_eq_one_sub_two_div, div_eq_mul_inv]
  rw [hfn]
  have h2x : Filter.Tendsto (fun x : ℝ ↦ 2 * x) Filter.atTop Filter.atTop :=
    Filter.Tendsto.const_mul_atTop two_pos Filter.tendsto_id
  have hexp : Filter.Tendsto (fun x : ℝ ↦ Real.exp (2 * x) + 1) Filter.atTop Filter.atTop :=
    Filter.Tendsto.atTop_add (Real.tendsto_exp_atTop.comp h2x) tendsto_const_nhds
  have hinv : Filter.Tendsto (fun x : ℝ ↦ (Real.exp (2 * x) + 1)⁻¹) Filter.atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp hexp
  simpa using tendsto_const_nhds.sub (tendsto_const_nhds.mul hinv)

private lemma tendsto_tanh_atBot :
    Filter.Tendsto Real.tanh Filter.atBot (nhds (-1)) := by
  have hfn : Real.tanh = fun x ↦ -Real.tanh (-x) := by
    ext x
    rw [Real.tanh_neg, neg_neg]
  rw [hfn]
  exact (tendsto_tanh_atTop.comp Filter.tendsto_neg_atBot_atTop).neg

/-! ### Unit design box -/

section DesignBox

variable {t : Type*}

/-- Predicate stating that every coordinate of a design density vector `ρ : t → ℝ` belongs to the
unit interval `[0, 1]`. -/
def IsDesignBox (ρ : t → ℝ) : Prop :=
  ∀ i, ρ i ∈ Set.Icc (0 : ℝ) 1

/-- Unfolding characterization of `IsDesignBox` in terms of `Set.Icc 0 1`. -/
theorem isDesignBox_def (ρ : t → ℝ) :
    IsDesignBox ρ ↔ ∀ i, ρ i ∈ Set.Icc (0 : ℝ) 1 := by
  rfl

@[simp, grind =]
theorem isDesignBox_iff {ρ : t → ℝ} :
    IsDesignBox ρ ↔ ∀ i, 0 ≤ ρ i ∧ ρ i ≤ 1 := by
  simp [IsDesignBox]

/-- Every coordinate of a vector satisfying `IsDesignBox` belongs to `Set.Icc 0 1`. -/
theorem IsDesignBox.mem_Icc {ρ : t → ℝ} (hρ : IsDesignBox ρ) (i : t) :
    ρ i ∈ Set.Icc (0 : ℝ) 1 :=
  hρ i

/-- Every coordinate of a vector satisfying `IsDesignBox` is nonnegative. -/
theorem IsDesignBox.nonneg {ρ : t → ℝ} (hρ : IsDesignBox ρ) (i : t) :
    0 ≤ ρ i :=
  (hρ i).1

/-- Every coordinate of a vector satisfying `IsDesignBox` is at most `1`. -/
theorem IsDesignBox.le_one {ρ : t → ℝ} (hρ : IsDesignBox ρ) (i : t) :
    ρ i ≤ 1 :=
  (hρ i).2

/-- The identically zero vacuum design `0 : t → ℝ` lies in the unit design box. -/
theorem isDesignBox_zero : IsDesignBox (0 : t → ℝ) := by
  exact fun _ ↦ ⟨le_rfl, zero_le_one⟩

/-- The identically unit conductor design `1 : t → ℝ` lies in the unit design box. -/
theorem isDesignBox_one : IsDesignBox (1 : t → ℝ) := by
  exact fun _ ↦ ⟨zero_le_one, le_rfl⟩

/-- Any constant design vector with value `c ∈ [0, 1]` lies in the unit design box. -/
theorem isDesignBox_const_of_mem_Icc {c : ℝ} (hc : c ∈ Set.Icc (0 : ℝ) 1) :
    IsDesignBox (fun _ : t ↦ c) := by
  exact fun _ ↦ hc

/-- The uniform midpoint design `fun _ ↦ 1 / 2` lies in the unit design box. -/
theorem isDesignBox_const_half : IsDesignBox (fun _ : t ↦ (1 / 2 : ℝ)) :=
  fun _ ↦ ⟨by norm_num, by norm_num⟩

/-- The unit design box `{ρ : t → ℝ | IsDesignBox ρ}` is convex over `ℝ`. -/
theorem convex_isDesignBox : Convex ℝ {ρ : t → ℝ | IsDesignBox ρ} := by
  have hset : {ρ : t → ℝ | IsDesignBox ρ} = Set.Icc (0 : t → ℝ) 1 := by
    ext ρ
    simp [IsDesignBox, Pi.le_def, forall_and]
  rw [hset]
  exact convex_Icc 0 1

end DesignBox

/-! ### Spatial conic filter weights and row-normalized density filter -/

section ConicWeights

variable {t E : Type*} [PseudoMetricSpace E]

/-- Spatial conic filter weight between mesh elements `i` and `j` with centroids `centers : t → E`
and filter radius `Rmin`, defined as `max 0 (Rmin - dist (centers i) (centers j))`. -/
noncomputable def conicFilterWeight (Rmin : ℝ) (centers : t → E) (i j : t) : ℝ :=
  max 0 (Rmin - dist (centers i) (centers j))

/-- Unfolding equation for `conicFilterWeight`. -/
theorem conicFilterWeight_def (Rmin : ℝ) (centers : t → E) (i j : t) :
    conicFilterWeight Rmin centers i j = max 0 (Rmin - dist (centers i) (centers j)) := by
  rfl

/-- Spatial conic filter weights are everywhere nonnegative. -/
theorem conicFilterWeight_nonneg (Rmin : ℝ) (centers : t → E) (i j : t) :
    0 ≤ conicFilterWeight Rmin centers i j := by
  exact le_max_left 0 _

/-- Spatial conic filter weights are symmetric in the element indices `i` and `j`. -/
theorem conicFilterWeight_symm (Rmin : ℝ) (centers : t → E) (i j : t) :
    conicFilterWeight Rmin centers i j = conicFilterWeight Rmin centers j i := by
  rw [conicFilterWeight_def, conicFilterWeight_def, dist_comm]

/-- For nonnegative radius `0 ≤ Rmin`, the diagonal conic filter weight equals `Rmin`. -/
theorem conicFilterWeight_self {Rmin : ℝ} (hR : 0 ≤ Rmin) (centers : t → E) (i : t) :
    conicFilterWeight Rmin centers i i = Rmin := by
  rw [conicFilterWeight_def, dist_self, sub_zero, max_eq_right hR]

/-- For positive radius `0 < Rmin`, the diagonal conic filter weight is strictly positive. -/
theorem conicFilterWeight_self_pos {Rmin : ℝ} (hR : 0 < Rmin) (centers : t → E) (i : t) :
    0 < conicFilterWeight Rmin centers i i := by
  rwa [conicFilterWeight_self hR.le]

/-- Pairs of elements separated by at least `Rmin` have zero conic filter weight. -/
theorem conicFilterWeight_eq_zero_of_le_dist {Rmin : ℝ} {centers : t → E} {i j : t}
    (h : Rmin ≤ dist (centers i) (centers j)) :
    conicFilterWeight Rmin centers i j = 0 := by
  exact max_eq_left (sub_nonpos.mpr h)

/-- On any finite index set `t`, every row sum of `conicFilterWeight` is strictly positive whenever
`0 < Rmin`. -/
theorem rowSum_conicFilterWeight_pos [Fintype t] {Rmin : ℝ} (hR : 0 < Rmin)
    (centers : t → E) (i : t) :
    0 < ∑ j, conicFilterWeight Rmin centers i j :=
  Finset.sum_pos' (fun j _ ↦ conicFilterWeight_nonneg Rmin centers i j)
    ⟨i, Finset.mem_univ i, conicFilterWeight_self_pos hR centers i⟩

end ConicWeights

section DensityFilter

variable {t : Type*} [Fintype t]

/-- Row-normalized linear density filter mapping a design vector `ρ : t → ℝ` to the weighted local
average `(∑ j, W i j * ρ j) / ∑ j, W i j` at each element `i`. -/
noncomputable def densityFilter (W : Matrix t t ℝ) (ρ : t → ℝ) (i : t) : ℝ :=
  (∑ j, W i j * ρ j) / ∑ j, W i j

/-- Function-level unfolding equation for `densityFilter`. -/
theorem densityFilter_def (W : Matrix t t ℝ) (ρ : t → ℝ) :
    densityFilter W ρ = fun i ↦ (∑ j, W i j * ρ j) / ∑ j, W i j := by
  rfl

@[simp, grind =]
theorem densityFilter_apply (W : Matrix t t ℝ) (ρ : t → ℝ) (i : t) :
    densityFilter W ρ i = (∑ j, W i j * ρ j) / ∑ j, W i j := by
  rfl

/-- Under strictly positive row sums, `densityFilter` preserves every constant field `fun _ ↦ c`. -/
@[simp]
theorem densityFilter_const {W : Matrix t t ℝ} (hW : ∀ i, 0 < ∑ j, W i j) (c : ℝ) :
    densityFilter W (fun _ ↦ c) = fun _ ↦ c := by
  ext i
  rw [densityFilter_apply, ← Finset.sum_mul, mul_div_cancel_left₀ c (hW i).ne']

/-- The row-normalized density filter maps the zero vector to the zero vector. -/
@[simp]
theorem densityFilter_zero (W : Matrix t t ℝ) :
    densityFilter W 0 = 0 := by
  ext i
  simp [densityFilter_apply]

/-- Under strictly positive row sums, `densityFilter` preserves the unit vector `1 : t → ℝ`. -/
theorem densityFilter_one {W : Matrix t t ℝ} (hW : ∀ i, 0 < ∑ j, W i j) :
    densityFilter W 1 = 1 :=
  densityFilter_const hW 1

/-- Additivity of `densityFilter` in the design vector `ρ`. -/
theorem densityFilter_add (W : Matrix t t ℝ) (ρ₁ ρ₂ : t → ℝ) :
    densityFilter W (ρ₁ + ρ₂) = densityFilter W ρ₁ + densityFilter W ρ₂ := by
  ext i
  simp only [densityFilter_apply, Pi.add_apply, mul_add, Finset.sum_add_distrib, add_div]

/-- Scalar homogeneity of `densityFilter` in the design vector `ρ`. -/
theorem densityFilter_smul (W : Matrix t t ℝ) (c : ℝ) (ρ : t → ℝ) :
    densityFilter W (c • ρ) = c • densityFilter W ρ := by
  ext i
  simp only [densityFilter_apply, Pi.smul_apply, smul_eq_mul]
  have hmul : ∑ j, W i j * (c * ρ j) = c * ∑ j, W i j * ρ j := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [hmul, mul_div_assoc]

/-- For nonnegative weights with strictly positive row sums, `densityFilter` maps the unit design
box `[0, 1]^t` into itself. -/
theorem isDesignBox_densityFilter {W : Matrix t t ℝ} (hW_nonneg : ∀ i j, 0 ≤ W i j)
    (hW_pos : ∀ i, 0 < ∑ j, W i j) {ρ : t → ℝ} (hρ : IsDesignBox ρ) :
    IsDesignBox (densityFilter W ρ) := by
  intro i
  rw [densityFilter_apply, Set.mem_Icc]
  refine ⟨div_nonneg ?_ (hW_pos i).le, (div_le_one (hW_pos i)).mpr ?_⟩
  · exact Finset.sum_nonneg fun j _ ↦ mul_nonneg (hW_nonneg i j) (hρ.nonneg j)
  · calc
      ∑ j, W i j * ρ j ≤ ∑ j, W i j * 1 :=
        Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hρ.le_one j) (hW_nonneg i j)
      _ = ∑ j, W i j := by simp

/-- Exact partial derivative of the `i`-th filtered coordinate `densityFilter W ρ i` with respect
to the `k`-th design variable `ρ k`. -/
theorem hasDerivAt_densityFilter_coord [DecidableEq t] (W : Matrix t t ℝ) (ρ : t → ℝ) (k i : t) :
    HasDerivAt (fun s ↦ densityFilter W (Function.update ρ k s) i)
      (W i k / ∑ j, W i j) (ρ k) := by
  have hfn :
      (fun s ↦ densityFilter W (Function.update ρ k s) i) =
        fun s ↦ (W i k * s + ∑ j ∈ Finset.univ.erase k, W i j * ρ j) / ∑ j, W i j := by
    ext s
    rw [densityFilter_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ k),
      Function.update_self]
    congr 2
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  rw [hfn]
  have hlin :
      HasDerivAt (fun s : ℝ ↦ W i k * s + ∑ j ∈ Finset.univ.erase k, W i j * ρ j)
        (W i k) (ρ k) := by
    simpa using ((hasDerivAt_id (ρ k)).const_mul (W i k)).add_const
      (∑ j ∈ Finset.univ.erase k, W i j * ρ j)
  exact hlin.div_const (∑ j, W i j)

end DensityFilter

/-! ### Smooth Heaviside projection filter, physical density, and hard thresholding -/

/-- Scalar smooth Heaviside projection with sharpness `β` and threshold `η`, mapping `x` to
`(tanh (β * η) + tanh (β * (x - η))) / (tanh (β * η) + tanh (β * (1 - η)))`. -/
noncomputable def heavisideScalar (β η x : ℝ) : ℝ :=
  (Real.tanh (β * η) + Real.tanh (β * (x - η))) /
    (Real.tanh (β * η) + Real.tanh (β * (1 - η)))

/-- Unfolding equation for `heavisideScalar`. -/
theorem heavisideScalar_def (β η x : ℝ) :
    heavisideScalar β η x =
      (Real.tanh (β * η) + Real.tanh (β * (x - η))) /
        (Real.tanh (β * η) + Real.tanh (β * (1 - η))) := by
  rfl

/-- Derivative expression `(β * (1 - tanh (β * (x - η)) ^ 2)) / (tanh (β * η) + tanh (β * (1 - η)))`
of `heavisideScalar β η` with respect to `x`. -/
noncomputable def heavisideScalarDeriv (β η x : ℝ) : ℝ :=
  (β * (1 - Real.tanh (β * (x - η)) ^ 2)) /
    (Real.tanh (β * η) + Real.tanh (β * (1 - η)))

/-- Unfolding equation for `heavisideScalarDeriv`. -/
theorem heavisideScalarDeriv_def (β η x : ℝ) :
    heavisideScalarDeriv β η x =
      (β * (1 - Real.tanh (β * (x - η)) ^ 2)) /
        (Real.tanh (β * η) + Real.tanh (β * (1 - η))) := by
  rfl

/-- Coordinatewise smooth Heaviside projection filter on density vectors `ρ : t → ℝ`. -/
noncomputable def heavisideFilter {t : Type*} (β η : ℝ) (ρ : t → ℝ) (i : t) : ℝ :=
  heavisideScalar β η (ρ i)

/-- Function-level unfolding equation for `heavisideFilter`. -/
theorem heavisideFilter_def {t : Type*} (β η : ℝ) (ρ : t → ℝ) :
    heavisideFilter β η ρ = fun i ↦ heavisideScalar β η (ρ i) := by
  rfl

@[simp, grind =]
theorem heavisideFilter_apply {t : Type*} (β η : ℝ) (ρ : t → ℝ) (i : t) :
    heavisideFilter β η ρ i = heavisideScalar β η (ρ i) := by
  rfl

/-- Projected and filtered physical density `heavisideFilter β η (densityFilter W ρ)` obtained by
composing the row-normalized linear density filter with the smooth Heaviside projection filter. -/
noncomputable def filteredDensity {t : Type*} [Fintype t] (W : Matrix t t ℝ) (β η : ℝ)
    (ρ : t → ℝ) : t → ℝ :=
  heavisideFilter β η (densityFilter W ρ)

/-- Function-level unfolding equation for `filteredDensity`. -/
theorem filteredDensity_def {t : Type*} [Fintype t] (W : Matrix t t ℝ) (β η : ℝ) (ρ : t → ℝ) :
    filteredDensity W β η ρ = heavisideFilter β η (densityFilter W ρ) := by
  rfl

@[simp, grind =]
theorem filteredDensity_apply {t : Type*} [Fintype t] (W : Matrix t t ℝ) (β η : ℝ)
    (ρ : t → ℝ) (i : t) :
    filteredDensity W β η ρ i = heavisideScalar β η (densityFilter W ρ i) := by
  rfl

/-- Postprocessing binary hard-thresholding operator mapping coordinates `ρ i ≥ η` to `1` and
coordinates `ρ i < η` to `0`. -/
noncomputable def hardThreshold {t : Type*} (η : ℝ) (ρ : t → ℝ) (i : t) : ℝ :=
  if η ≤ ρ i then 1 else 0

/-- Unfolding equation for `hardThreshold`. -/
theorem hardThreshold_def {t : Type*} (η : ℝ) (ρ : t → ℝ) (i : t) :
    hardThreshold η ρ i = if η ≤ ρ i then 1 else 0 := by
  rfl

/-- At any coordinate satisfying `η ≤ ρ i`, `hardThreshold` evaluates to `1`. -/
theorem hardThreshold_eq_one_of_le {t : Type*} {η : ℝ} {ρ : t → ℝ} {i : t} (h : η ≤ ρ i) :
    hardThreshold η ρ i = 1 := by
  simp [hardThreshold, h]

/-- At any coordinate satisfying `ρ i < η`, `hardThreshold` evaluates to `0`. -/
theorem hardThreshold_eq_zero_of_lt {t : Type*} {η : ℝ} {ρ : t → ℝ} {i : t} (h : ρ i < η) :
    hardThreshold η ρ i = 0 := by
  simp [hardThreshold, h.not_ge]

/-- Every coordinate of `hardThreshold η ρ` takes values strictly in `{0, 1}`. -/
theorem hardThreshold_eq_zero_or_one {t : Type*} (η : ℝ) (ρ : t → ℝ) (i : t) :
    hardThreshold η ρ i = 0 ∨ hardThreshold η ρ i = 1 := by
  by_cases h : η ≤ ρ i
  · exact Or.inr (hardThreshold_eq_one_of_le h)
  · exact Or.inl (hardThreshold_eq_zero_of_lt (lt_of_not_ge h))

/-- Binary designs produced by `hardThreshold` always lie in the unit design box `[0, 1]^t`. -/
theorem isDesignBox_hardThreshold {t : Type*} (η : ℝ) (ρ : t → ℝ) :
    IsDesignBox (hardThreshold η ρ) := by
  intro i
  rcases hardThreshold_eq_zero_or_one η ρ i with h0 | h1
  · rw [h0]
    exact ⟨le_rfl, zero_le_one⟩
  · rw [h1]
    exact ⟨zero_le_one, le_rfl⟩

/-- For positive sharpness `0 < β` and interior threshold `η ∈ (0, 1)`, the normalization
denominator `tanh (β * η) + tanh (β * (1 - η))` of `heavisideScalar` is strictly positive. -/
theorem heavisideDenom_pos {β η : ℝ} (hβ : 0 < β) (hη : η ∈ Set.Ioo (0 : ℝ) 1) :
    0 < Real.tanh (β * η) + Real.tanh (β * (1 - η)) := by
  have h1 : 0 < Real.tanh (β * η) := by
    rw [← Real.tanh_zero]
    exact strictMono_tanh (mul_pos hβ hη.1)
  have h2 : 0 < Real.tanh (β * (1 - η)) := by
    rw [← Real.tanh_zero]
    exact strictMono_tanh (mul_pos hβ (sub_pos.mpr hη.2))
  exact add_pos h1 h2

/-- For `0 < β` and `η ∈ (0, 1)`, the smooth Heaviside projection fixes the left endpoint `0`. -/
theorem heavisideScalar_zero {β η : ℝ} (hβ : 0 < β) (hη : η ∈ Set.Ioo (0 : ℝ) 1) :
    heavisideScalar β η 0 = 0 := by
  rw [heavisideScalar_def, div_eq_iff (heavisideDenom_pos hβ hη).ne']
  simp [mul_neg]

/-- For `0 < β` and `η ∈ (0, 1)`, the smooth Heaviside projection fixes the right endpoint `1`. -/
theorem heavisideScalar_one {β η : ℝ} (hβ : 0 < β) (hη : η ∈ Set.Ioo (0 : ℝ) 1) :
    heavisideScalar β η 1 = 1 := by
  rw [heavisideScalar_def]
  exact div_self (heavisideDenom_pos hβ hη).ne'

/-- At symmetric threshold `η = 1 / 2` and positive sharpness `0 < β`, `heavisideScalar` fixes the
midpoint `1 / 2`. -/
theorem heavisideScalar_half {β : ℝ} (hβ : 0 < β) :
    heavisideScalar β (1 / 2) (1 / 2) = 1 / 2 := by
  have ht : Real.tanh (β * (1 / 2)) ≠ 0 := by
    refine (?_ : 0 < Real.tanh (β * (1 / 2))).ne'
    rw [← Real.tanh_zero]
    exact strictMono_tanh (by positivity)
  rw [heavisideScalar_def]
  have hsub1 : (1 / 2 : ℝ) - 1 / 2 = 0 := sub_self (1 / 2)
  have hsub2 : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  rw [hsub1, hsub2, mul_zero, Real.tanh_zero, add_zero, ← two_mul,
    div_mul_eq_div_div_swap, div_self ht]

/-- For `0 < β` and `η ∈ (0, 1)`, `heavisideScalar β η` is strictly increasing on `ℝ`. -/
theorem strictMono_heavisideScalar {β η : ℝ} (hβ : 0 < β) (hη : η ∈ Set.Ioo (0 : ℝ) 1) :
    StrictMono (heavisideScalar β η) := by
  intro x y hxy
  rw [heavisideScalar_def, heavisideScalar_def]
  refine div_lt_div_of_pos_right ?_ (heavisideDenom_pos hβ hη)
  have hmul : β * (x - η) < β * (y - η) :=
    mul_lt_mul_of_pos_left (sub_lt_sub_right hxy η) hβ
  linarith [strictMono_tanh hmul]

/-- For `0 < β` and `η ∈ (0, 1)`, `heavisideScalar β η` maps `[0, 1]` into `[0, 1]`. -/
theorem heavisideScalar_mem_Icc {β η x : ℝ} (hβ : 0 < β) (hη : η ∈ Set.Ioo (0 : ℝ) 1)
    (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    heavisideScalar β η x ∈ Set.Icc (0 : ℝ) 1 := by
  have hmono := (strictMono_heavisideScalar hβ hη).monotone
  refine ⟨?_, ?_⟩
  · rw [← heavisideScalar_zero hβ hη]
    exact hmono hx.1
  · rw [← heavisideScalar_one hβ hη]
    exact hmono hx.2

/-- For `0 < β` and `η ∈ (0, 1)`, `heavisideFilter β η` preserves the unit design box. -/
theorem isDesignBox_heavisideFilter {t : Type*} {β η : ℝ} (hβ : 0 < β)
    (hη : η ∈ Set.Ioo (0 : ℝ) 1) {ρ : t → ℝ} (hρ : IsDesignBox ρ) :
    IsDesignBox (heavisideFilter β η ρ) := by
  exact fun i ↦ heavisideScalar_mem_Icc hβ hη (hρ.mem_Icc i)

/-- Under nonnegative weights with strictly positive row sums, `0 < β`, and `η ∈ (0, 1)`, the
composed physical density `filteredDensity W β η` preserves the unit design box. -/
theorem isDesignBox_filteredDensity {t : Type*} [Fintype t] {W : Matrix t t ℝ}
    (hW_nonneg : ∀ i j, 0 ≤ W i j) (hW_pos : ∀ i, 0 < ∑ j, W i j)
    {β η : ℝ} (hβ : 0 < β) (hη : η ∈ Set.Ioo (0 : ℝ) 1)
    {ρ : t → ℝ} (hρ : IsDesignBox ρ) :
    IsDesignBox (filteredDensity W β η ρ) := by
  exact isDesignBox_heavisideFilter hβ hη (isDesignBox_densityFilter hW_nonneg hW_pos hρ)

/-- With conic filter weights of positive radius `0 < Rmin`, positive sharpness `0 < β`, and
threshold `η ∈ (0, 1)`, `filteredDensity` maps the unit design box into itself. -/
theorem isDesignBox_filteredDensity_conic {t E : Type*} [Fintype t] [PseudoMetricSpace E]
    {Rmin : ℝ} (hR : 0 < Rmin) (centers : t → E)
    {β η : ℝ} (hβ : 0 < β) (hη : η ∈ Set.Ioo (0 : ℝ) 1)
    {ρ : t → ℝ} (hρ : IsDesignBox ρ) :
    IsDesignBox (filteredDensity (Matrix.of (conicFilterWeight Rmin centers)) β η ρ) := by
  exact isDesignBox_filteredDensity
    (fun i j ↦ conicFilterWeight_nonneg Rmin centers i j)
    (fun i ↦ rowSum_conicFilterWeight_pos hR centers i)
    hβ hη hρ

/-- Under strictly positive row sums, positive sharpness `0 < β`, and midpoint threshold
`η = 1 / 2`, `filteredDensity` preserves the uniform initial density `fun _ ↦ 1 / 2`. -/
theorem filteredDensity_const_half {t : Type*} [Fintype t] {W : Matrix t t ℝ}
    (hW : ∀ i, 0 < ∑ j, W i j) {β : ℝ} (hβ : 0 < β) :
    filteredDensity W β (1 / 2) (fun _ ↦ (1 / 2 : ℝ)) = fun _ ↦ (1 / 2 : ℝ) := by
  ext i
  rw [filteredDensity_apply, densityFilter_const hW (1 / 2), heavisideScalar_half hβ]

/-- Exact derivative of `heavisideScalar β η` at any `x : ℝ`. -/
theorem hasDerivAt_heavisideScalar (β η x : ℝ) :
    HasDerivAt (heavisideScalar β η) (heavisideScalarDeriv β η x) x := by
  have hinner : HasDerivAt (fun y : ℝ ↦ β * (y - η)) β x := by
    simpa using ((hasDerivAt_id x).sub_const η).const_mul β
  have htanh := (hasDerivAt_tanh (β * (x - η))).comp x hinner
  have hnum :
      HasDerivAt (fun y : ℝ ↦ Real.tanh (β * η) + Real.tanh (β * (y - η)))
        (β * (1 - Real.tanh (β * (x - η)) ^ 2)) x := by
    simpa only [Function.comp_apply, mul_comm] using htanh.const_add (Real.tanh (β * η))
  exact hnum.div_const (Real.tanh (β * η) + Real.tanh (β * (1 - η)))

/-- For `0 < β` and `η ∈ (0, 1)`, the derivative `heavisideScalarDeriv β η x` is strictly positive
everywhere. -/
theorem heavisideScalarDeriv_pos {β η : ℝ} (hβ : 0 < β) (hη : η ∈ Set.Ioo (0 : ℝ) 1) (x : ℝ) :
    0 < heavisideScalarDeriv β η x := by
  exact div_pos (mul_pos hβ (sub_pos.mpr (Real.tanh_sq_lt_one (β * (x - η)))))
    (heavisideDenom_pos hβ hη)

/-! ### `β → +∞` continuation limit -/

private lemma tendsto_heavisideDenom_atTop {η : ℝ} (hη : η ∈ Set.Ioo (0 : ℝ) 1) :
    Filter.Tendsto (fun β : ℝ ↦ Real.tanh (β * η) + Real.tanh (β * (1 - η)))
      Filter.atTop (nhds 2) := by
  have h1 : Filter.Tendsto (fun β : ℝ ↦ Real.tanh (β * η)) Filter.atTop (nhds 1) :=
    tendsto_tanh_atTop.comp (Filter.Tendsto.atTop_mul_const hη.1 Filter.tendsto_id)
  have h2 : Filter.Tendsto (fun β : ℝ ↦ Real.tanh (β * (1 - η))) Filter.atTop (nhds 1) :=
    tendsto_tanh_atTop.comp
      (Filter.Tendsto.atTop_mul_const (sub_pos.mpr hη.2) Filter.tendsto_id)
  simpa [one_add_one_eq_two] using h1.add h2

/-- Below the threshold (`x < η` with `η ∈ (0, 1)`), `heavisideScalar β η x` converges to `0` as
`β → +∞`. -/
theorem tendsto_heavisideScalar_atTop_of_lt {η x : ℝ} (hη : η ∈ Set.Ioo (0 : ℝ) 1)
    (hx : x < η) :
    Filter.Tendsto (fun β ↦ heavisideScalar β η x) Filter.atTop (nhds 0) := by
  have h1 : Filter.Tendsto (fun β : ℝ ↦ Real.tanh (β * η)) Filter.atTop (nhds 1) :=
    tendsto_tanh_atTop.comp (Filter.Tendsto.atTop_mul_const hη.1 Filter.tendsto_id)
  have hbot : Filter.Tendsto (fun β : ℝ ↦ β * (x - η)) Filter.atTop Filter.atBot := by
    have hpos : Filter.Tendsto (fun β : ℝ ↦ β * (η - x)) Filter.atTop Filter.atTop :=
      Filter.Tendsto.atTop_mul_const (sub_pos.mpr hx) Filter.tendsto_id
    have hfn : (fun β : ℝ ↦ β * (x - η)) = fun β : ℝ ↦ -(β * (η - x)) := by
      ext β
      ring
    rw [hfn]
    exact Filter.tendsto_neg_atTop_atBot.comp hpos
  have h2 : Filter.Tendsto (fun β : ℝ ↦ Real.tanh (β * (x - η))) Filter.atTop (nhds (-1)) :=
    tendsto_tanh_atBot.comp hbot
  have hnum :
      Filter.Tendsto (fun β : ℝ ↦ Real.tanh (β * η) + Real.tanh (β * (x - η)))
        Filter.atTop (nhds 0) := by
    simpa using h1.add h2
  have hdiv := hnum.div (tendsto_heavisideDenom_atTop hη) two_ne_zero
  rwa [zero_div] at hdiv

/-- Above the threshold (`η < x` with `η ∈ (0, 1)`), `heavisideScalar β η x` converges to `1` as
`β → +∞`. -/
theorem tendsto_heavisideScalar_atTop_of_gt {η x : ℝ} (hη : η ∈ Set.Ioo (0 : ℝ) 1)
    (hx : η < x) :
    Filter.Tendsto (fun β ↦ heavisideScalar β η x) Filter.atTop (nhds 1) := by
  have h1 : Filter.Tendsto (fun β : ℝ ↦ Real.tanh (β * η)) Filter.atTop (nhds 1) :=
    tendsto_tanh_atTop.comp (Filter.Tendsto.atTop_mul_const hη.1 Filter.tendsto_id)
  have h2 : Filter.Tendsto (fun β : ℝ ↦ Real.tanh (β * (x - η))) Filter.atTop (nhds 1) :=
    tendsto_tanh_atTop.comp
      (Filter.Tendsto.atTop_mul_const (sub_pos.mpr hx) Filter.tendsto_id)
  have hnum :
      Filter.Tendsto (fun β : ℝ ↦ Real.tanh (β * η) + Real.tanh (β * (x - η)))
        Filter.atTop (nhds 2) := by
    simpa [one_add_one_eq_two] using h1.add h2
  have hdiv := hnum.div (tendsto_heavisideDenom_atTop hη) two_ne_zero
  rwa [div_self (two_ne_zero (α := ℝ))] at hdiv

/-- At the exact threshold `x = η` (`η ∈ (0, 1)`), `heavisideScalar β η η` converges to `1 / 2` as
`β → +∞`, showing that `ρ i ≠ η` is sharp for convergence to `hardThreshold`. -/
theorem tendsto_heavisideScalar_atTop_self {η : ℝ} (hη : η ∈ Set.Ioo (0 : ℝ) 1) :
    Filter.Tendsto (fun β ↦ heavisideScalar β η η) Filter.atTop (nhds (1 / 2)) := by
  have h1 : Filter.Tendsto (fun β : ℝ ↦ Real.tanh (β * η)) Filter.atTop (nhds 1) :=
    tendsto_tanh_atTop.comp (Filter.Tendsto.atTop_mul_const hη.1 Filter.tendsto_id)
  have hfn :
      (fun β : ℝ ↦ heavisideScalar β η η) =
        fun β : ℝ ↦ Real.tanh (β * η) / (Real.tanh (β * η) + Real.tanh (β * (1 - η))) := by
    ext β
    simp [heavisideScalar_def]
  rw [hfn]
  exact h1.div (tendsto_heavisideDenom_atTop hη) two_ne_zero

/-- At every non-threshold coordinate `ρ i ≠ η` with `η ∈ (0, 1)`, the `β → +∞` continuation limit
of `heavisideFilter β η ρ i` equals the binary postprocessing value `hardThreshold η ρ i`. -/
theorem tendsto_heavisideFilter_atTop_hardThreshold {t : Type*} {η : ℝ}
    (hη : η ∈ Set.Ioo (0 : ℝ) 1) (ρ : t → ℝ) {i : t} (hi : ρ i ≠ η) :
    Filter.Tendsto (fun β ↦ heavisideFilter β η ρ i) Filter.atTop
      (nhds (hardThreshold η ρ i)) := by
  rcases lt_or_gt_of_ne hi with hlt | hgt
  · rw [hardThreshold_eq_zero_of_lt hlt]
    exact tendsto_heavisideScalar_atTop_of_lt hη hlt
  · rw [hardThreshold_eq_one_of_le hgt.le]
    exact tendsto_heavisideScalar_atTop_of_gt hη hgt

/-! ### Filtered sensitivity pullback chain rule -/

section SensitivityChainRule

variable {t : Type*} [Fintype t] [DecidableEq t]

/-- Partial derivative of the `j`-th physical filtered density coordinate
`filteredDensity W β η ρ j` with respect to the `k`-th raw design variable `ρ k`. -/
theorem hasDerivAt_filteredDensity_coord (W : Matrix t t ℝ) (β η : ℝ) (ρ : t → ℝ) (k j : t) :
    HasDerivAt (fun s ↦ filteredDensity W β η (Function.update ρ k s) j)
      (heavisideScalarDeriv β η (densityFilter W ρ j) * (W j k / ∑ m, W j m)) (ρ k) := by
  have hcomp :=
    (hasDerivAt_heavisideScalar β η (densityFilter W (Function.update ρ k (ρ k)) j)).comp
      (ρ k) (hasDerivAt_densityFilter_coord W ρ k j)
  rwa [Function.update_eq_self k ρ] at hcomp

/-- Multivariable sensitivity pullback chain rule: if `g : (t → ℝ) → ℝ` has Fréchet derivative
`dg` at `filteredDensity W β η ρ`, then the derivative of `g ∘ filteredDensity W β η` along the
`k`-th design coordinate `ρ k` equals
`∑ j, dg (Pi.single j 1) * heavisideScalarDeriv β η (densityFilter W ρ j) * (W j k / ∑ m, W j m)`.
-/
theorem hasDerivAt_comp_filteredDensity_coord (W : Matrix t t ℝ) (β η : ℝ) (ρ : t → ℝ)
    {g : (t → ℝ) → ℝ} {dg : (t → ℝ) →L[ℝ] ℝ}
    (hg : HasFDerivAt g dg (filteredDensity W β η ρ)) (k : t) :
    HasDerivAt (fun s ↦ g (filteredDensity W β η (Function.update ρ k s)))
      (∑ j, dg (Pi.single j 1) * heavisideScalarDeriv β η (densityFilter W ρ j) *
        (W j k / ∑ m, W j m)) (ρ k) := by
  let v : t → ℝ := fun j ↦
    heavisideScalarDeriv β η (densityFilter W ρ j) * (W j k / ∑ m, W j m)
  have hΦ : HasDerivAt (fun s ↦ filteredDensity W β η (Function.update ρ k s)) v (ρ k) :=
    hasDerivAt_pi.mpr fun j ↦ hasDerivAt_filteredDensity_coord W β η ρ k j
  have hg' : HasFDerivAt g dg (filteredDensity W β η (Function.update ρ k (ρ k))) := by
    rwa [Function.update_eq_self k ρ]
  have hcomp : HasDerivAt (fun s ↦ g (filteredDensity W β η (Function.update ρ k s)))
      (dg v) (ρ k) :=
    hg'.comp_hasDerivAt (ρ k) hΦ
  have hv : v = ∑ j, v j • Pi.single j (1 : ℝ) := by
    ext j
    simp [Pi.single_apply]
  have hdg :
      dg v = ∑ j, dg (Pi.single j 1) * heavisideScalarDeriv β η (densityFilter W ρ j) *
        (W j k / ∑ m, W j m) := by
    conv_lhs => rw [hv]
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_smul, smul_eq_mul]
    dsimp [v]
    ring
  rwa [hdg] at hcomp

end SensitivityChainRule

end Papers.arxiv_2502_03985

end
