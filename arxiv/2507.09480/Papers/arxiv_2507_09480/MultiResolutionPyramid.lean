module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guoyou Wang, Yihua Tan, Shiqi Liu,
   "Discrete Differential Principle for Continuous Smooth Function Representation",
   arXiv:2507.09480 (v1), https://arxiv.org/abs/2507.09480. Public domain dedication under CC0
   1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2507.09480/README.md.
-/

public import Papers.arxiv_2507_09480.VandermondeInverse
public import Mathlib.Algebra.Module.LinearMap.Defs
public import Mathlib.Data.Finsupp.Defs
public import Mathlib.Topology.Algebra.InfiniteSum.DiscreteConvolution

import Mathlib.Algebra.Group.Finsupp
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Data.Finsupp.Single
import Mathlib.Tactic

/-!
# Multi-Resolution Difference-Pyramid Encoding and Discrete Differential Operator

This module formalizes the multi-resolution difference-pyramid encoding method from Section 2 of
Wang, Tan, and Liu, *Discrete Differential Principle for Continuous Smooth Function Representation*
(`arXiv:2507.09480v1`).

All results are proved under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2507.09480».discreteConv`,
  `Papers.«arxiv-2507.09480».discreteConv_eq_addRingConvolution`,
  `Papers.«arxiv-2507.09480».meanKernel3`, and
  `Papers.«arxiv-2507.09480».gaussianKernel3`: discrete convolution $F * \sigma$ on
  $\mathbb{Z} \to \mathbb{R}$ against a finitely supported filter kernel
  $\sigma : \mathbb{Z} \to_0 \mathbb{R}$, its bridge to Mathlib's
  `DiscreteConvolution.addRingConvolution`, linearity, the 3-tap symmetric mean filter
  $\frac{1}{3}(F(n+1) + F(n) + F(n-1))$, and the normalized 3-tap discrete Gaussian filter.
* `Papers.«arxiv-2507.09480».downsample2`, `Papers.«arxiv-2507.09480».linearUpsample2`, and
  `Papers.«arxiv-2507.09480».linearUpsample2LM`: $2\times$ downsampling $s(2n)$, $2\times$ linear
  upsampling, and its bundled $\mathbb{R}$-linear map.
* `Papers.«arxiv-2507.09480».filteredPyramid` and `Papers.«arxiv-2507.09480».filteredPyramidFin`:
  iterated filtered pyramid $G_1 = \mathrm{downsample}_2(F * \sigma)$,
  $G_{k+1} = \mathrm{downsample}_2(G_k * \sigma)$.
* `Papers.«arxiv-2507.09480».differencePyramid`,
  `Papers.«arxiv-2507.09480».reconstructPyramid`,
  `Papers.«arxiv-2507.09480».reconstructPyramid_differencePyramid`,
  `Papers.«arxiv-2507.09480».sum_iter_linear_differencePyramid`,
  `Papers.«arxiv-2507.09480».sum_linearUpsample2_differencePyramid_filteredPyramid`, and
  `Papers.«arxiv-2507.09480».sum_differencePyramid_id`: general difference pyramid over any
  additive commutative group, exact bottom-up reconstruction for arbitrary (possibly nonlinear)
  upsampling maps, closed-form iterated linear reconstruction, and specializations to $2\times$
  linear upsampling and the identity map.
* `Papers.«arxiv-2507.09480».differencePyramid_source_last_level_counterexample`: concrete
  counterexample showing that the source formula's omitted penultimate level ($D_m = G_m$ instead
  of $D_m = G_{m-1} - U(G_m), D_{m+1} = G_m$) fails exact reconstruction at $m = 2$.
* `Papers.«arxiv-2507.09480».levelEstimatedTaylorCoeff`,
  `Papers.«arxiv-2507.09480».multiResEstimatedTaylorCoeff`,
  `Papers.«arxiv-2507.09480».multiResEstimatedDeriv`,
  `Papers.«arxiv-2507.09480».multiResEstimatedFuncRepr`,
  `Papers.«arxiv-2507.09480».multiResEstimatedTaylorCoeff_const_grid`,
  `Papers.«arxiv-2507.09480».multiResEstimatedTaylorCoeff_differencePyramid_id`,
  `Papers.«arxiv-2507.09480».multiResEstimatedTaylorCoeff_linear_differencePyramid`,
  `Papers.«arxiv-2507.09480».multiResEstimatedTaylorCoeff_addMonoidHom_filteredPyramid`, and
  `Papers.«arxiv-2507.09480».multiRes_pyramid_nonvacuity_witness`: multi-resolution Taylor
  coefficient, derivative, and local function estimators, exact recovery identities (including
  discrete-to-continuous recovery via additive signal lifting), and a concrete $f(x) = x^2$
  non-vacuity witness.

## Source correspondence

* Section 2, `The differential operator for function representation`, lines 346–392 and Equation (8)
  (`\label{eqn:estimate of aid}`, `sn-article.tex`): filtered pyramid $G_1, \dots, G_m$,
  difference pyramid $D_1, \dots, D_{m+1}$, levelwise Vandermonde Taylor coefficient estimation
  $a^e_{D_i} = W_{N, D_i}^{-1} D_i(x^{(i)})$, and aggregated multi-resolution estimator
  $a^e = \sum_i a^e_{D_i}$.
-/

@[expose] public section

namespace Papers.arxiv_2507_09480

open scoped BigOperators Matrix

/-! ### Discrete Convolution, 2x Downsampling, 2x Linear Upsampling, and Filtered Pyramid -/

/-- Discrete convolution $(F * \sigma)(n) = \sum_{j \in \mathrm{supp}(\sigma)}
F(n - j)\,\sigma(j)$ of a discrete signal $F : \mathbb{Z} \to \mathbb{R}$ with a finitely
supported filter kernel $\sigma : \mathbb{Z} \to_0 \mathbb{R}$. -/
def discreteConv (F : ℤ → ℝ) (σ : ℤ →₀ ℝ) (n : ℤ) : ℝ :=
  ∑ j ∈ σ.support, F (n - j) * σ j

theorem discreteConv_def (F : ℤ → ℝ) (σ : ℤ →₀ ℝ) :
    discreteConv F σ = fun n ↦ ∑ j ∈ σ.support, F (n - j) * σ j := rfl

@[simp, grind =]
theorem discreteConv_apply (F : ℤ → ℝ) (σ : ℤ →₀ ℝ) (n : ℤ) :
    discreteConv F σ n = ∑ j ∈ σ.support, F (n - j) * σ j := rfl

theorem discreteConv_zero (σ : ℤ →₀ ℝ) :
    discreteConv 0 σ = 0 := by
  ext n
  simp [discreteConv_apply]

theorem discreteConv_add (F₁ F₂ : ℤ → ℝ) (σ : ℤ →₀ ℝ) :
    discreteConv (F₁ + F₂) σ = discreteConv F₁ σ + discreteConv F₂ σ := by
  ext n
  simp only [discreteConv_apply, Pi.add_apply, add_mul, Finset.sum_add_distrib]

theorem discreteConv_smul (c : ℝ) (F : ℤ → ℝ) (σ : ℤ →₀ ℝ) :
    discreteConv (c • F) σ = c • discreteConv F σ := by
  ext n
  simp only [discreteConv_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

theorem discreteConv_sub (F₁ F₂ : ℤ → ℝ) (σ : ℤ →₀ ℝ) :
    discreteConv (F₁ - F₂) σ = discreteConv F₁ σ - discreteConv F₂ σ := by
  ext n
  simp only [discreteConv_apply, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]

/-- Discrete convolution with a finitely supported kernel agrees with Mathlib's additive-index
discrete ring convolution `DiscreteConvolution.addRingConvolution`. -/
theorem discreteConv_eq_addRingConvolution (F : ℤ → ℝ) (σ : ℤ →₀ ℝ) (n : ℤ) :
    discreteConv F σ n = DiscreteConvolution.addRingConvolution F σ n := by
  let e : ℤ ≃ DiscreteConvolution.addFiber n :=
    { toFun := fun j ↦ ⟨(n - j, j), by simp [DiscreteConvolution.mem_addFiber]⟩
      invFun := fun ab ↦ ab.1.2
      left_inv := fun _ ↦ rfl
      right_inv := fun ab ↦ by
        rcases ab with ⟨⟨a, b⟩, hab⟩
        have h : a + b = n := by simpa [DiscreteConvolution.mem_addFiber] using hab
        ext <;> simp [← h] }
  rw [DiscreteConvolution.addRingConvolution_apply, ← e.tsum_eq]
  change discreteConv F σ n = ∑' j : ℤ, F (n - j) * σ j
  rw [tsum_eq_sum]
  · rfl
  · intro j hj
    rw [Finsupp.notMem_support_iff.mp hj, mul_zero]

/-- The 3-tap symmetric mean filter kernel supported on $\{-1, 0, 1\}$ with uniform weights
$1/3$. -/
noncomputable def meanKernel3 : ℤ →₀ ℝ :=
  Finsupp.single (-1) (1 / 3) + Finsupp.single 0 (1 / 3) + Finsupp.single 1 (1 / 3)

theorem meanKernel3_def :
    meanKernel3 =
      Finsupp.single (-1) (1 / 3) + Finsupp.single 0 (1 / 3) + Finsupp.single 1 (1 / 3) := rfl

@[simp, grind =]
theorem meanKernel3_apply (j : ℤ) :
    meanKernel3 j = if j = -1 ∨ j = 0 ∨ j = 1 then (1 / 3 : ℝ) else 0 := by
  rw [meanKernel3_def]
  simp only [Finsupp.add_apply, Finsupp.single_apply]
  split_ifs with h1 h2 h3 <;> try omega
  all_goals norm_num

theorem meanKernel3_support :
    meanKernel3.support = {-1, 0, 1} := by
  ext j
  simp only [Finsupp.mem_support_iff, meanKernel3_apply, Finset.mem_insert,
    Finset.mem_singleton]
  split_ifs with h
  · simp [h]
  · simpa using h

/-- Discrete convolution with the 3-tap mean filter computes the centered three-point average
$(F(n + 1) + F(n) + F(n - 1)) / 3$. -/
theorem discreteConv_meanKernel3 (F : ℤ → ℝ) (n : ℤ) :
    discreteConv F meanKernel3 n = (F (n + 1) + F n + F (n - 1)) / 3 := by
  rw [discreteConv_apply, meanKernel3_support]
  rw [Finset.sum_insert (by decide : (-1 : ℤ) ∉ ({0, 1} : Finset ℤ))]
  rw [Finset.sum_insert (by decide : (0 : ℤ) ∉ ({1} : Finset ℤ))]
  rw [Finset.sum_singleton]
  simp only [meanKernel3_apply, true_or, or_true, ↓reduceIte]
  have hsub : n - (-1 : ℤ) = n + 1 := by ring
  have hsub0 : n - (0 : ℤ) = n := by ring
  rw [hsub, hsub0]
  ring

/-- The normalized 3-tap symmetric discrete Gaussian filter kernel supported on $\{-1, 0, 1\}$
with parameter $s \in \mathbb{R}$, assigning weights
$w = e^{-1/(2s^2)} / (1 + 2 e^{-1/(2s^2)})$ at $\pm 1$ and
$1 / (1 + 2 e^{-1/(2s^2)})$ at $0$. -/
noncomputable def gaussianKernel3 (s : ℝ) : ℤ →₀ ℝ :=
  let e := Real.exp (-1 / (2 * s ^ 2))
  let Z := 1 + 2 * e
  Finsupp.single (-1) (e / Z) + Finsupp.single 0 (1 / Z) + Finsupp.single 1 (e / Z)

theorem gaussianKernel3_def (s : ℝ) :
    gaussianKernel3 s =
      let e := Real.exp (-1 / (2 * s ^ 2))
      let Z := 1 + 2 * e
      Finsupp.single (-1) (e / Z) + Finsupp.single 0 (1 / Z) + Finsupp.single 1 (e / Z) :=
  rfl

@[simp, grind =]
theorem gaussianKernel3_apply (s : ℝ) (j : ℤ) :
    gaussianKernel3 s j =
      let e := Real.exp (-1 / (2 * s ^ 2))
      let Z := 1 + 2 * e
      if j = -1 ∨ j = 1 then e / Z else if j = 0 then 1 / Z else 0 := by
  rw [gaussianKernel3_def]
  dsimp only
  simp only [Finsupp.add_apply, Finsupp.single_apply]
  split_ifs with h1 h2 h3 <;> try omega
  all_goals ring

theorem gaussianKernel3_support (s : ℝ) :
    (gaussianKernel3 s).support = {-1, 0, 1} := by
  ext j
  have he : 0 < Real.exp (-1 / (2 * s ^ 2)) := Real.exp_pos _
  have hZ : 1 + 2 * Real.exp (-1 / (2 * s ^ 2)) ≠ 0 := by linarith
  have hw1 : Real.exp (-1 / (2 * s ^ 2)) / (1 + 2 * Real.exp (-1 / (2 * s ^ 2))) ≠ 0 :=
    div_ne_zero he.ne' hZ
  simp only [Finsupp.mem_support_iff, gaussianKernel3_apply, Finset.mem_insert,
    Finset.mem_singleton]
  split_ifs with h1 h2
  · simp only [hw1, ne_eq, not_false_eq_true, true_iff]
    rcases h1 with rfl | rfl <;> simp
  · simp [hZ, h2]
  · simp [h1, h2]

/-- The 3-tap discrete Gaussian filter weights sum to $1$. -/
theorem gaussianKernel3_sum (s : ℝ) :
    ∑ j ∈ (gaussianKernel3 s).support, gaussianKernel3 s j = 1 := by
  have he : 0 < Real.exp (-1 / (2 * s ^ 2)) := Real.exp_pos _
  have hZ : 1 + 2 * Real.exp (-1 / (2 * s ^ 2)) ≠ 0 := by linarith
  rw [gaussianKernel3_support]
  rw [Finset.sum_insert (by decide : (-1 : ℤ) ∉ ({0, 1} : Finset ℤ))]
  rw [Finset.sum_insert (by decide : (0 : ℤ) ∉ ({1} : Finset ℤ))]
  rw [Finset.sum_singleton]
  simp only [gaussianKernel3_apply, true_or, or_true, ↓reduceIte,
    show ¬((0 : ℤ) = -1 ∨ (0 : ℤ) = 1) by decide]
  field_simp [hZ]
  ring

/-- Discrete convolution with the normalized 3-tap Gaussian filter computes the weighted
three-point average $(e F(n + 1) + F(n) + e F(n - 1)) / (1 + 2e)$ where
$e = \exp(-1/(2s^2))$. -/
theorem discreteConv_gaussianKernel3 (F : ℤ → ℝ) (s : ℝ) (n : ℤ) :
    discreteConv F (gaussianKernel3 s) n =
      let e := Real.exp (-1 / (2 * s ^ 2))
      let Z := 1 + 2 * e
      (e * F (n + 1) + F n + e * F (n - 1)) / Z := by
  rw [discreteConv_apply, gaussianKernel3_support]
  rw [Finset.sum_insert (by decide : (-1 : ℤ) ∉ ({0, 1} : Finset ℤ))]
  rw [Finset.sum_insert (by decide : (0 : ℤ) ∉ ({1} : Finset ℤ))]
  rw [Finset.sum_singleton]
  simp only [gaussianKernel3_apply, true_or, or_true, ↓reduceIte,
    show ¬((0 : ℤ) = -1 ∨ (0 : ℤ) = 1) by decide]
  have hsub : n - (-1 : ℤ) = n + 1 := by ring
  have hsub0 : n - (0 : ℤ) = n := by ring
  rw [hsub, hsub0]
  ring

/-- The $2\times$ downsampling operator on discrete signals $\mathbb{Z} \to \mathbb{R}$, keeping
even-indexed samples $(s \mapsto (n \mapsto s(2n)))$. -/
def downsample2 (s : ℤ → ℝ) (n : ℤ) : ℝ :=
  s (2 * n)

theorem downsample2_def (s : ℤ → ℝ) :
    downsample2 s = fun n ↦ s (2 * n) := rfl

@[simp, grind =]
theorem downsample2_apply (s : ℤ → ℝ) (n : ℤ) :
    downsample2 s n = s (2 * n) := rfl

theorem downsample2_zero :
    downsample2 0 = 0 := by
  ext n
  simp

theorem downsample2_add (s₁ s₂ : ℤ → ℝ) :
    downsample2 (s₁ + s₂) = downsample2 s₁ + downsample2 s₂ := by
  ext n
  simp

theorem downsample2_smul (c : ℝ) (s : ℤ → ℝ) :
    downsample2 (c • s) = c • downsample2 s := by
  ext n
  simp

theorem downsample2_sub (s₁ s₂ : ℤ → ℝ) :
    downsample2 (s₁ - s₂) = downsample2 s₁ - downsample2 s₂ := by
  ext n
  simp

/-- The $2\times$ linear upsampling operator on discrete signals $\mathbb{Z} \to \mathbb{R}$:
even indices copy $g(n/2)$ while odd indices linearly interpolate between adjacent coarse
samples. -/
noncomputable def linearUpsample2 (g : ℤ → ℝ) (n : ℤ) : ℝ :=
  if Even n then g (n / 2) else (g (n / 2) + g (n / 2 + 1)) / 2

theorem linearUpsample2_def (g : ℤ → ℝ) :
    linearUpsample2 g =
      fun n ↦ if Even n then g (n / 2) else (g (n / 2) + g (n / 2 + 1)) / 2 := rfl

@[simp, grind =]
theorem linearUpsample2_even (g : ℤ → ℝ) (n : ℤ) :
    linearUpsample2 g (2 * n) = g n := by
  have hev : Even (2 * n) := even_two_mul n
  have hdiv : (2 * n) / 2 = n := by omega
  simp only [linearUpsample2, hev, ↓reduceIte, hdiv]

@[simp, grind =]
theorem linearUpsample2_odd (g : ℤ → ℝ) (n : ℤ) :
    linearUpsample2 g (2 * n + 1) = (g n + g (n + 1)) / 2 := by
  have hodd : ¬ Even (2 * n + 1) := by
    rintro ⟨k, hk⟩
    omega
  have hdiv : (2 * n + 1) / 2 = n := by omega
  simp only [linearUpsample2, hodd, ↓reduceIte, hdiv]

theorem linearUpsample2_zero :
    linearUpsample2 0 = 0 := by
  ext n
  rcases Int.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have h2 : k + k = 2 * k := by ring
    rw [h2, linearUpsample2_even]
    rfl
  · simp

theorem linearUpsample2_add (g₁ g₂ : ℤ → ℝ) :
    linearUpsample2 (g₁ + g₂) = linearUpsample2 g₁ + linearUpsample2 g₂ := by
  ext n
  rcases Int.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have h2 : k + k = 2 * k := by ring
    rw [h2]
    simp
  · simp only [Pi.add_apply, linearUpsample2_odd]
    ring

theorem linearUpsample2_smul (c : ℝ) (g : ℤ → ℝ) :
    linearUpsample2 (c • g) = c • linearUpsample2 g := by
  ext n
  rcases Int.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have h2 : k + k = 2 * k := by ring
    rw [h2]
    simp
  · simp only [Pi.smul_apply, smul_eq_mul, linearUpsample2_odd]
    ring

theorem linearUpsample2_sub (g₁ g₂ : ℤ → ℝ) :
    linearUpsample2 (g₁ - g₂) = linearUpsample2 g₁ - linearUpsample2 g₂ := by
  ext n
  rcases Int.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have h2 : k + k = 2 * k := by ring
    rw [h2]
    simp
  · simp only [Pi.sub_apply, linearUpsample2_odd]
    ring

/-- The $2\times$ linear upsampling operator bundled as an $\mathbb{R}$-linear map on
$\mathbb{Z} \to \mathbb{R}$. -/
noncomputable def linearUpsample2LM : (ℤ → ℝ) →ₗ[ℝ] (ℤ → ℝ) where
  toFun := linearUpsample2
  map_add' := linearUpsample2_add
  map_smul' := linearUpsample2_smul

@[simp, grind =]
theorem linearUpsample2LM_apply (g : ℤ → ℝ) :
    linearUpsample2LM g = linearUpsample2 g := rfl

/-- The iterated filtered pyramid $G_0 = F$, $G_{k+1} = \mathrm{downsample}_2(G_k * \sigma)$
generated by discrete convolution with $\sigma$ followed by $2\times$ downsampling. -/
def filteredPyramid (F : ℤ → ℝ) (σ : ℤ →₀ ℝ) : ℕ → (ℤ → ℝ)
  | 0 => F
  | k + 1 => downsample2 (discreteConv (filteredPyramid F σ k) σ)

@[simp, grind =]
theorem filteredPyramid_zero (F : ℤ → ℝ) (σ : ℤ →₀ ℝ) :
    filteredPyramid F σ 0 = F := rfl

@[simp, grind =]
theorem filteredPyramid_succ (F : ℤ → ℝ) (σ : ℤ →₀ ℝ) (k : ℕ) :
    filteredPyramid F σ (k + 1) = downsample2 (discreteConv (filteredPyramid F σ k) σ) := rfl

/-- The finite $(m + 1)$-level filtered pyramid $(G_1, \dots, G_{m+1})$ indexed by
$\mathrm{Fin}\,(m + 1)$. -/
def filteredPyramidFin (F : ℤ → ℝ) (σ : ℤ →₀ ℝ) (m : ℕ) : Fin (m + 1) → ℤ → ℝ :=
  fun k ↦ filteredPyramid F σ (k.1 + 1)

theorem filteredPyramidFin_def (F : ℤ → ℝ) (σ : ℤ →₀ ℝ) (m : ℕ) :
    filteredPyramidFin F σ m = fun k ↦ filteredPyramid F σ (k.1 + 1) := rfl

theorem filteredPyramidFin_apply (F : ℤ → ℝ) (σ : ℤ →₀ ℝ) (m : ℕ) (k : Fin (m + 1)) :
    filteredPyramidFin F σ m k = filteredPyramid F σ (k.1 + 1) := rfl

/-! ### Difference Pyramid and Exact Reconstruction -/

/-- The $(m + 2)$-level difference pyramid constructed over an additive commutative group $V$
from an original signal $F : V$, an upsampling operator $U : V \to V$, and a filtered pyramid
$G : \mathrm{Fin}\,(m + 1) \to V$:
* finest level $0$: $D_0 = F - U(G_0)$,
* intermediate levels $k + 1$ ($0 \le k < m$): $D_{k+1} = G_k - U(G_{k+1})$,
* coarsest level $m + 1$: $D_{m+1} = G_m$. -/
def differencePyramid {V : Type*} [AddCommGroup V] (F : V) (U : V → V) {m : ℕ}
    (G : Fin (m + 1) → V) : Fin (m + 2) → V :=
  Fin.cases (F - U (G 0))
    (Fin.lastCases (G (Fin.last m)) (fun k : Fin m ↦ G k.castSucc - U (G k.succ)))

theorem differencePyramid_def {V : Type*} [AddCommGroup V] (F : V) (U : V → V) {m : ℕ}
    (G : Fin (m + 1) → V) :
    differencePyramid F U G =
      Fin.cases (F - U (G 0))
        (Fin.lastCases (G (Fin.last m)) (fun k : Fin m ↦ G k.castSucc - U (G k.succ))) := rfl

@[simp, grind =]
theorem differencePyramid_zero {V : Type*} [AddCommGroup V] (F : V) (U : V → V) {m : ℕ}
    (G : Fin (m + 1) → V) :
    differencePyramid F U G 0 = F - U (G 0) :=
  Fin.cases_zero

@[simp, grind =]
theorem differencePyramid_succ_castSucc {V : Type*} [AddCommGroup V] (F : V) (U : V → V)
    {m : ℕ} (G : Fin (m + 1) → V) (k : Fin m) :
    differencePyramid F U G k.castSucc.succ = G k.castSucc - U (G k.succ) := by
  simp [differencePyramid]

@[simp, grind =]
theorem differencePyramid_last {V : Type*} [AddCommGroup V] (F : V) (U : V → V) {m : ℕ}
    (G : Fin (m + 1) → V) :
    differencePyramid F U G (Fin.last (m + 1)) = G (Fin.last m) := by
  rw [differencePyramid, ← Fin.succ_last m, Fin.cases_succ, Fin.lastCases_last]

/-- Bottom-up recursive reconstruction of a difference pyramid $D : \mathrm{Fin}\,(m + 1) \to V$
under an arbitrary (possibly nonlinear) upsampling operator $U : V \to V$. -/
def reconstructPyramid {V : Type*} [AddCommGroup V] (U : V → V) :
    ∀ {m : ℕ}, (Fin (m + 1) → V) → V
  | 0, D => D 0
  | _ + 1, D => D 0 + U (reconstructPyramid U (fun k ↦ D k.succ))

@[simp, grind =]
theorem reconstructPyramid_zero {V : Type*} [AddCommGroup V] (U : V → V)
    (D : Fin 1 → V) :
    reconstructPyramid U D = D 0 := rfl

@[simp, grind =]
theorem reconstructPyramid_succ {V : Type*} [AddCommGroup V] (U : V → V) {m : ℕ}
    (D : Fin (m + 2) → V) :
    reconstructPyramid U D = D 0 + U (reconstructPyramid U (fun k ↦ D k.succ)) := rfl

private theorem reconstructPyramid_tail {V : Type*} [AddCommGroup V] (U : V → V) :
    ∀ {m : ℕ} (G : Fin (m + 1) → V),
      reconstructPyramid U
        (Fin.lastCases (G (Fin.last m)) (fun k : Fin m ↦ G k.castSucc - U (G k.succ))) =
        G 0
  | 0, G => by
      rw [reconstructPyramid_zero, ← Fin.last_zero]
      exact Fin.lastCases_last
  | m + 1, G => by
      rw [reconstructPyramid_succ]
      let D' : Fin (m + 2) → V :=
        Fin.lastCases (G (Fin.last (m + 1)))
          (fun k : Fin (m + 1) ↦ G k.castSucc - U (G k.succ))
      have h0 : D' 0 = G 0 - U (G 1) := by
        change D' (0 : Fin (m + 1)).castSucc = G 0 - U (G 1)
        dsimp only [D']
        rw [Fin.lastCases_castSucc]
        rfl
      have htail : (fun k : Fin (m + 1) ↦ D' k.succ) =
          Fin.lastCases ((fun k : Fin (m + 1) ↦ G k.succ) (Fin.last m))
            (fun k : Fin m ↦
              (fun k : Fin (m + 1) ↦ G k.succ) k.castSucc -
                U ((fun k : Fin (m + 1) ↦ G k.succ) k.succ)) := by
        ext k
        refine Fin.lastCases ?_ ?_ k
        · dsimp only [D']
          rw [Fin.succ_last m, Fin.lastCases_last, Fin.lastCases_last]
        · intro j
          dsimp only [D']
          rw [Fin.succ_castSucc, Fin.lastCases_castSucc, Fin.lastCases_castSucc]
          rfl
      change D' 0 + U (reconstructPyramid U (fun k : Fin (m + 1) ↦ D' k.succ)) = G 0
      rw [h0, htail, reconstructPyramid_tail U (fun k : Fin (m + 1) ↦ G k.succ)]
      exact sub_add_cancel (G 0) (U (G 1))

/-- Exact bottom-up reconstruction for the difference pyramid under any (possibly nonlinear)
upsampling map $U : V \to V$. -/
theorem reconstructPyramid_differencePyramid {V : Type*} [AddCommGroup V]
    (F : V) (U : V → V) {m : ℕ} (G : Fin (m + 1) → V) :
    reconstructPyramid U (differencePyramid F U G) = F := by
  rw [reconstructPyramid_succ, differencePyramid_zero]
  have htail : (fun k : Fin (m + 1) ↦ differencePyramid F U G k.succ) =
      Fin.lastCases (G (Fin.last m)) (fun k : Fin m ↦ G k.castSucc - U (G k.succ)) := by
    ext k
    simp [differencePyramid]
  rw [htail, reconstructPyramid_tail U G]
  exact sub_add_cancel F (U (G 0))

/-- When the upsampling operator $U : V \to_{\mathbb{R}} V$ is linear, bottom-up recursive
reconstruction equals the closed-form sum of iterated upsamplings
$\sum_{k=0}^m U^k(D_k)$. -/
theorem reconstructPyramid_eq_sum_iter_linear {V : Type*} [AddCommGroup V] [Module ℝ V]
    (U : V →ₗ[ℝ] V) : ∀ {m : ℕ} (D : Fin (m + 1) → V),
      reconstructPyramid U D = ∑ k : Fin (m + 1), U^[k.1] (D k)
  | 0, D => by
      simp
  | m + 1, D => by
      rw [reconstructPyramid_succ, reconstructPyramid_eq_sum_iter_linear U (fun k ↦ D k.succ),
        map_sum]
      symm
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, Function.iterate_zero, id_eq, Fin.val_succ]
      congr 1
      refine Finset.sum_congr rfl fun (k : Fin (m + 1)) _ ↦
        Function.iterate_succ_apply' U k.1 (D k.succ)

/-- Exact closed-form reconstruction of $F$ from its difference pyramid under any linear
upsampling operator $U : V \to_{\mathbb{R}} V$:
$\sum_{k=0}^{m+1} U^k(D_k) = F$. -/
theorem sum_iter_linear_differencePyramid {V : Type*} [AddCommGroup V] [Module ℝ V]
    (F : V) (U : V →ₗ[ℝ] V) {m : ℕ} (G : Fin (m + 1) → V) :
    (∑ k : Fin (m + 2), U^[k.1] (differencePyramid F U G k)) = F := by
  rw [← reconstructPyramid_eq_sum_iter_linear U (differencePyramid F U G)]
  exact reconstructPyramid_differencePyramid F U G

/-- Exact multi-resolution reconstruction of a discrete signal $F : \mathbb{Z} \to \mathbb{R}$
from its filtered pyramid $G_1, \dots, G_{m+1}$ under iterated $2\times$ linear upsampling. -/
theorem sum_linearUpsample2_differencePyramid_filteredPyramid (F : ℤ → ℝ) (σ : ℤ →₀ ℝ)
    (m : ℕ) :
    (∑ k : Fin (m + 2),
      linearUpsample2^[k.1]
        (differencePyramid F linearUpsample2 (filteredPyramidFin F σ m) k)) = F := by
  have hlin : ∀ (n : ℕ) (x : ℤ → ℝ),
      linearUpsample2^[n] x = linearUpsample2LM^[n] x := by
    intro n x
    induction n generalizing x with
    | zero => rfl
    | succ n ih => simp only [Function.iterate_succ_apply, linearUpsample2LM_apply, ih]
  simp_rw [hlin]
  exact sum_iter_linear_differencePyramid F linearUpsample2LM (filteredPyramidFin F σ m)

/-- Telescoping reconstruction identity for the difference pyramid when the upsampling operator is
the identity on continuous-domain signals: $\sum_{k=0}^{m+1} D_k(t) = F(t)$. -/
@[simp]
theorem sum_differencePyramid_id (F : ℝ → ℝ) {m : ℕ} (G : Fin (m + 1) → ℝ → ℝ) (t : ℝ) :
    (∑ k : Fin (m + 2), differencePyramid F id G k t) = F t := by
  have h := congr_fun (sum_iter_linear_differencePyramid F (LinearMap.id : (ℝ → ℝ) →ₗ[ℝ] ℝ → ℝ) G)
    t
  simpa [Finset.sum_apply] using h

/-- Counterexample demonstrating that the source's omitted-level difference pyramid formula
($D_1 = F - U(G_1)$, $D_m = G_m$ for $m = 2$, skipping $G_1 - U(G_2)$) fails exact
reconstruction at $n = 0$ on $F(n) = n^2$ with the 3-tap mean filter. -/
theorem differencePyramid_source_last_level_counterexample :
    let F : ℤ → ℝ := fun n ↦ (n : ℝ) ^ 2
    let σ : ℤ →₀ ℝ := meanKernel3
    let G₁ : ℤ → ℝ := filteredPyramid F σ 1
    let G₂ : ℤ → ℝ := filteredPyramid F σ 2
    let D₁ : ℤ → ℝ := F - linearUpsample2 G₁
    let D₂ : ℤ → ℝ := G₂
    (D₁ + linearUpsample2 D₂) 0 ≠ F 0 := by
  intro F σ G₁ G₂ D₁ D₂
  have hG₁ : ∀ n : ℤ, G₁ n = 4 * (n : ℝ) ^ 2 + 2 / 3 := by
    intro n
    simp only [G₁, filteredPyramid_succ, filteredPyramid_zero, downsample2_apply,
      discreteConv_meanKernel3, σ, F]
    push_cast
    ring
  have hG₂0 : G₂ 0 = 10 / 3 := by
    dsimp only [G₂]
    rw [filteredPyramid_succ, downsample2_apply, discreteConv_meanKernel3]
    change (G₁ (2 * 0 + 1) + G₁ (2 * 0) + G₁ (2 * 0 - 1)) / 3 = 10 / 3
    rw [hG₁, hG₁, hG₁]
    push_cast
    norm_num
  have hU₁ : linearUpsample2 G₁ 0 = 2 / 3 := by
    have h0 : (0 : ℤ) = 2 * 0 := by norm_num
    rw [h0, linearUpsample2_even, hG₁ 0]
    norm_num
  have hU₂ : linearUpsample2 D₂ 0 = 10 / 3 := by
    have h0 : (0 : ℤ) = 2 * 0 := by norm_num
    rw [h0, linearUpsample2_even]
    exact hG₂0
  have hL : (D₁ + linearUpsample2 D₂) 0 = 8 / 3 := by
    simp only [D₁, Pi.add_apply, Pi.sub_apply]
    rw [hU₁, hU₂]
    have hF0 : F 0 = 0 := by simp [F]
    rw [hF0]
    norm_num
  have hR : F 0 = 0 := by simp [F]
  rw [hL, hR]
  norm_num

/-! ### Multi-Resolution Discrete Differential Operator -/

/-- The estimated Taylor coefficient vector $a^e_{D_k} = W_{N, D_k}^{-1} D_k(x^{(k)})$ at level
$k$ of a multi-resolution difference pyramid $D_0, \dots, D_{m-1}$. -/
noncomputable def levelEstimatedTaylorCoeff {m N : ℕ} (D : Fin m → ℝ → ℝ) (x₀ : ℝ)
    (x : Fin m → Fin (N + 1) → ℝ) (k : Fin m) : Fin (N + 1) → ℝ :=
  estimatedTaylorCoeff (D k) x₀ (x k)

theorem levelEstimatedTaylorCoeff_def {m N : ℕ} (D : Fin m → ℝ → ℝ) (x₀ : ℝ)
    (x : Fin m → Fin (N + 1) → ℝ) (k : Fin m) :
    levelEstimatedTaylorCoeff D x₀ x k = estimatedTaylorCoeff (D k) x₀ (x k) := rfl

@[simp, grind =]
theorem levelEstimatedTaylorCoeff_apply {m N : ℕ} (D : Fin m → ℝ → ℝ) (x₀ : ℝ)
    (x : Fin m → Fin (N + 1) → ℝ) (k : Fin m) (i : Fin (N + 1)) :
    levelEstimatedTaylorCoeff D x₀ x k i = estimatedTaylorCoeff (D k) x₀ (x k) i := rfl

/-- The multi-resolution estimated Taylor coefficient vector
$a^e = \sum_{k=0}^{m-1} a^e_{D_k}$ obtained by summing the levelwise Taylor coefficient estimates
across all $m$ pyramid levels. -/
noncomputable def multiResEstimatedTaylorCoeff {m N : ℕ} (D : Fin m → ℝ → ℝ) (x₀ : ℝ)
    (x : Fin m → Fin (N + 1) → ℝ) : Fin (N + 1) → ℝ :=
  ∑ k : Fin m, levelEstimatedTaylorCoeff D x₀ x k

theorem multiResEstimatedTaylorCoeff_def {m N : ℕ} (D : Fin m → ℝ → ℝ) (x₀ : ℝ)
    (x : Fin m → Fin (N + 1) → ℝ) :
    multiResEstimatedTaylorCoeff D x₀ x = ∑ k : Fin m, levelEstimatedTaylorCoeff D x₀ x k := rfl

@[simp, grind =]
theorem multiResEstimatedTaylorCoeff_apply {m N : ℕ} (D : Fin m → ℝ → ℝ) (x₀ : ℝ)
    (x : Fin m → Fin (N + 1) → ℝ) (i : Fin (N + 1)) :
    multiResEstimatedTaylorCoeff D x₀ x i =
      ∑ k : Fin m, estimatedTaylorCoeff (D k) x₀ (x k) i := by
  simp [multiResEstimatedTaylorCoeff]

/-- The multi-resolution estimated $i$-th derivative ${f^{(i)}(x_0)}^e = i! \, a^e_i$ built from
the multi-resolution Taylor coefficients. -/
noncomputable def multiResEstimatedDeriv {m N : ℕ} (D : Fin m → ℝ → ℝ) (x₀ : ℝ)
    (x : Fin m → Fin (N + 1) → ℝ) (i : Fin (N + 1)) : ℝ :=
  (i.1.factorial : ℝ) * multiResEstimatedTaylorCoeff D x₀ x i

theorem multiResEstimatedDeriv_def {m N : ℕ} (D : Fin m → ℝ → ℝ) (x₀ : ℝ)
    (x : Fin m → Fin (N + 1) → ℝ) (i : Fin (N + 1)) :
    multiResEstimatedDeriv D x₀ x i =
      (i.1.factorial : ℝ) * multiResEstimatedTaylorCoeff D x₀ x i := rfl

/-- The multi-resolution derivative estimate equals the sum of the levelwise derivative
estimates across pyramid levels. -/
theorem multiResEstimatedDeriv_eq_sum {m N : ℕ} (D : Fin m → ℝ → ℝ) (x₀ : ℝ)
    (x : Fin m → Fin (N + 1) → ℝ) (i : Fin (N + 1)) :
    multiResEstimatedDeriv D x₀ x i =
      ∑ k : Fin m, estimatedDeriv (D k) x₀ (x k) i := by
  rw [multiResEstimatedDeriv, multiResEstimatedTaylorCoeff_apply, Finset.mul_sum]
  rfl

/-- The multi-resolution local function representation
$f_N^e(y) = (1, y - x_0, \dots, (y - x_0)^N) \cdot a^e$. -/
noncomputable def multiResEstimatedFuncRepr {m N : ℕ} (D : Fin m → ℝ → ℝ) (x₀ : ℝ)
    (x : Fin m → Fin (N + 1) → ℝ) (y : ℝ) : ℝ :=
  monomialVec N (y - x₀) ⬝ᵥ multiResEstimatedTaylorCoeff D x₀ x

theorem multiResEstimatedFuncRepr_def {m N : ℕ} (D : Fin m → ℝ → ℝ) (x₀ : ℝ)
    (x : Fin m → Fin (N + 1) → ℝ) (y : ℝ) :
    multiResEstimatedFuncRepr D x₀ x y =
      monomialVec N (y - x₀) ⬝ᵥ multiResEstimatedTaylorCoeff D x₀ x := rfl

theorem multiResEstimatedFuncRepr_eq_sum_coeff {m N : ℕ} (D : Fin m → ℝ → ℝ) (x₀ : ℝ)
    (x : Fin m → Fin (N + 1) → ℝ) (y : ℝ) :
    multiResEstimatedFuncRepr D x₀ x y =
      ∑ i : Fin (N + 1), multiResEstimatedTaylorCoeff D x₀ x i * (y - x₀) ^ i.1 := by
  simp only [multiResEstimatedFuncRepr, dotProduct, monomialVec_apply, mul_comm]

/-- The multi-resolution function representation equals the sum of the levelwise function
representations across pyramid levels. -/
theorem multiResEstimatedFuncRepr_eq_sum_level {m N : ℕ} (D : Fin m → ℝ → ℝ) (x₀ : ℝ)
    (x : Fin m → Fin (N + 1) → ℝ) (y : ℝ) :
    multiResEstimatedFuncRepr D x₀ x y =
      ∑ k : Fin m, estimatedFuncRepr (D k) x₀ (x k) y := by
  simp only [multiResEstimatedFuncRepr, estimatedFuncRepr_def, dotProduct,
    multiResEstimatedTaylorCoeff_apply, Finset.mul_sum]
  exact Finset.sum_comm

/-- When all pyramid levels are sampled on a common stencil $x$, the multi-resolution Taylor
coefficient estimator coincides with the single-stencil Taylor coefficient estimator of the sum
$\sum_{k=0}^{m-1} D_k$. -/
theorem multiResEstimatedTaylorCoeff_const_grid {m N : ℕ} (D : Fin m → ℝ → ℝ) (x₀ : ℝ)
    (x : Fin (N + 1) → ℝ) :
    multiResEstimatedTaylorCoeff D x₀ (fun _ ↦ x) =
      estimatedTaylorCoeff (fun t ↦ ∑ k : Fin m, D k t) x₀ x := by
  ext i
  simp only [multiResEstimatedTaylorCoeff_apply, estimatedTaylorCoeff_def, Matrix.mulVec,
    dotProduct, Function.comp_apply, Finset.mul_sum]
  exact Finset.sum_comm

/-- Linearity of the multi-resolution derivative estimator on a shared sampling stencil. -/
theorem multiResEstimatedDeriv_const_grid {m N : ℕ} (D : Fin m → ℝ → ℝ) (x₀ : ℝ)
    (x : Fin (N + 1) → ℝ) (i : Fin (N + 1)) :
    multiResEstimatedDeriv D x₀ (fun _ ↦ x) i =
      estimatedDeriv (fun t ↦ ∑ k : Fin m, D k t) x₀ x i := by
  rw [multiResEstimatedDeriv, multiResEstimatedTaylorCoeff_const_grid, estimatedDeriv_def]

/-- Linearity of the multi-resolution function representation on a shared sampling stencil. -/
theorem multiResEstimatedFuncRepr_const_grid {m N : ℕ} (D : Fin m → ℝ → ℝ) (x₀ : ℝ)
    (x : Fin (N + 1) → ℝ) (y : ℝ) :
    multiResEstimatedFuncRepr D x₀ (fun _ ↦ x) y =
      estimatedFuncRepr (fun t ↦ ∑ k : Fin m, D k t) x₀ x y := by
  rw [multiResEstimatedFuncRepr, multiResEstimatedTaylorCoeff_const_grid, estimatedFuncRepr_def]

/-- Exact multi-resolution reconstruction on a common stencil when $U = \mathrm{id}$: summing the
levelwise estimated Taylor coefficients across the difference pyramid recovers the estimated Taylor
coefficients of the original signal $F$. -/
theorem multiResEstimatedTaylorCoeff_differencePyramid_id (F : ℝ → ℝ) {m N : ℕ}
    (G : Fin (m + 1) → ℝ → ℝ) (x₀ : ℝ) (x : Fin (N + 1) → ℝ) :
    multiResEstimatedTaylorCoeff (differencePyramid F id G) x₀ (fun _ ↦ x) =
      estimatedTaylorCoeff F x₀ x := by
  rw [multiResEstimatedTaylorCoeff_const_grid]
  congr 1
  ext t
  exact sum_differencePyramid_id F G t

/-- Exact multi-resolution reconstruction on a common stencil for any continuous-domain linear
upsampling operator $U : (\mathbb{R} \to \mathbb{R}) \to_{\mathbb{R}} (\mathbb{R} \to
\mathbb{R})$: applying the estimator to the lifted pyramid levels $U^k(D_k)$ recovers the
estimated Taylor coefficients of $F$. -/
theorem multiResEstimatedTaylorCoeff_linear_differencePyramid (F : ℝ → ℝ)
    (U : (ℝ → ℝ) →ₗ[ℝ] (ℝ → ℝ)) {m N : ℕ} (G : Fin (m + 1) → ℝ → ℝ) (x₀ : ℝ)
    (x : Fin (N + 1) → ℝ) :
    multiResEstimatedTaylorCoeff (fun k ↦ U^[k.1] (differencePyramid F U G k)) x₀
        (fun _ ↦ x) =
      estimatedTaylorCoeff F x₀ x := by
  rw [multiResEstimatedTaylorCoeff_const_grid]
  congr 1
  ext t
  have h := congr_fun (sum_iter_linear_differencePyramid F U G) t
  simpa [Finset.sum_apply] using h

/-- For any additive signal lifting operator $L : (\mathbb{Z} \to \mathbb{R}) \to_+
(\mathbb{R} \to \mathbb{R})$ (such as piecewise-linear interpolation), evaluating the
multi-resolution Taylor coefficient estimator on the lifted $2\times$-upsampled difference
pyramid levels at a shared stencil $x$ recovers the single-stencil Taylor coefficient
estimator of the lifted original signal $L(F)$ identically. -/
theorem multiResEstimatedTaylorCoeff_addMonoidHom_filteredPyramid
    (L : (ℤ → ℝ) →+ (ℝ → ℝ)) (F : ℤ → ℝ) (σ : ℤ →₀ ℝ) {m N : ℕ}
    (x₀ : ℝ) (x : Fin (N + 1) → ℝ) :
    multiResEstimatedTaylorCoeff
        (fun k ↦ L (linearUpsample2^[k.1]
          (differencePyramid F linearUpsample2 (filteredPyramidFin F σ m) k)))
        x₀ (fun _ ↦ x) =
      estimatedTaylorCoeff (L F) x₀ x := by
  rw [multiResEstimatedTaylorCoeff_const_grid]
  congr 1
  ext t
  have hsum :
      (∑ k : Fin (m + 2),
        L (linearUpsample2^[k.1]
          (differencePyramid F linearUpsample2 (filteredPyramidFin F σ m) k))) =
        L (∑ k : Fin (m + 2),
          linearUpsample2^[k.1]
            (differencePyramid F linearUpsample2 (filteredPyramidFin F σ m) k)) :=
    (map_sum L _ _).symm
  rw [sum_linearUpsample2_differencePyramid_filteredPyramid] at hsum
  simpa [Finset.sum_apply] using congr_fun hsum t

/-- Concrete non-vacuity witness instantiating the discrete filtered pyramid, discrete difference
pyramid reconstruction under `linearUpsample2`, and multi-resolution derivative estimation on
$f(t) = t^2$ with $N = 2$ and symmetric equidistant grid `equidistantNodes 0 1 2`, recovering
$f''(0) = 2$ exactly. -/
theorem multiRes_pyramid_nonvacuity_witness :
    let f : ℝ → ℝ := fun t ↦ t ^ 2
    let F : ℤ → ℝ := fun n ↦ f (n : ℝ)
    let σ : ℤ →₀ ℝ := meanKernel3
    let G_d : Fin 2 → ℤ → ℝ := filteredPyramidFin F σ 1
    let D_d : Fin 3 → ℤ → ℝ := differencePyramid F linearUpsample2 G_d
    let G_c : Fin 2 → ℝ → ℝ := ![fun t ↦ 4 * t ^ 2 + 2 / 3, fun t ↦ 16 * t ^ 2 + 10 / 3]
    let x : Fin 3 → ℝ := equidistantNodes 0 1 2
    (∑ k : Fin 3, linearUpsample2^[k.1] (D_d k)) = F ∧
      multiResEstimatedTaylorCoeff (differencePyramid f id G_c) 0 (fun _ ↦ x) =
        estimatedTaylorCoeff f 0 x ∧
      multiResEstimatedDeriv (differencePyramid f id G_c) 0 (fun _ ↦ x) 2 = 2 ∧
      iteratedDeriv 2 f 0 = 2 := by
  intro f F σ G_d D_d G_c x
  have hrec : (∑ k : Fin 3, linearUpsample2^[k.1] (D_d k)) = F :=
    sum_linearUpsample2_differencePyramid_filteredPyramid F σ 1
  have hmres : multiResEstimatedTaylorCoeff (differencePyramid f id G_c) 0 (fun _ ↦ x) =
      estimatedTaylorCoeff f 0 x :=
    multiResEstimatedTaylorCoeff_differencePyramid_id f G_c 0 x
  have hest : estimatedTaylorCoeff f 0 x = ![0, 0, 1] := by
    have hxinj : Function.Injective x := injective_equidistantNodes 0 (by norm_num) 2
    have hdet : IsUnit (vandermondeMatrix 0 x).det :=
      isUnit_iff_ne_zero.mpr (det_vandermondeMatrix_ne_zero 0 hxinj)
    have hmul : vandermondeMatrix 0 x *ᵥ ![0, 0, 1] = f ∘ x := by
      ext j
      simp only [Matrix.mulVec, dotProduct, vandermondeMatrix_apply, Function.comp_apply, f]
      fin_cases j <;> simp [Fin.sum_univ_three]
    rw [estimatedTaylorCoeff_def, ← hmul, Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]
  have hderiv : multiResEstimatedDeriv (differencePyramid f id G_c) 0 (fun _ ↦ x) 2 = 2 := by
    rw [multiResEstimatedDeriv_def, hmres, hest]
    norm_num [Nat.factorial]
  have hid : iteratedDeriv 2 f 0 = 2 := by
    have hd1 : deriv f = fun t : ℝ ↦ 2 * t := by
      ext t
      have hmul2 : (fun s : ℝ ↦ s * s) = f := by
        ext s
        simp [f, sq]
      have hd : HasDerivAt f (1 * t + t * 1) t :=
        hmul2 ▸ (hasDerivAt_id t).mul (hasDerivAt_id t)
      rw [hd.deriv]
      ring
    have hd2 : deriv (fun t : ℝ ↦ 2 * t) = fun _ : ℝ ↦ (2 : ℝ) := by
      ext t
      have hd : HasDerivAt (fun s : ℝ ↦ 2 * s) (2 * 1) t :=
        (hasDerivAt_id t).const_mul 2
      simp [hd.deriv]
    rw [iteratedDeriv_succ', iteratedDeriv_succ', iteratedDeriv_zero, hd1, hd2]
  exact ⟨hrec, hmres, hderiv, hid⟩

end Papers.arxiv_2507_09480
