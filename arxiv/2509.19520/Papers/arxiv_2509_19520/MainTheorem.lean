module

public import PaperLib.LinearAlgebra.Matrix.Metzler
public import Mathlib.LinearAlgebra.Matrix.IsDiag
public import Papers.arxiv_2509_19520.Defs

import Mathlib.Basic.Real.Sign
import Papers.arxiv_2509_19520.TestFunctions

/-!
# Necessary Conditions for Nonnegativity Preservation in Cubed-Laplacian Parabolic Systems

This module formalizes the evolutionary $L^2$ inner-product differentiation argument, boundary-face
localization, spatial $\varepsilon$-scaling, and main necessary-condition theorem for preserving
componentwise nonnegativity of solutions to the constant-coefficient parabolic system with the
cubed Laplacian on $\mathbb{R}^d$ (`arXiv:2509.19520v1`):
$$
  \frac{\partial u}{\partial t}
    = A \Delta^3 u + \sum_{i=1}^d \Gamma^i \frac{\partial u}{\partial x_i} - F(u),
  \qquad x \in \mathbb{R}^d,\; t \in [0, \infty).
$$

Assuming $d \ge 1$, $F \in C^1(\mathbb{R}^N, \mathbb{R}^N)$, and $A$ is Metzler ($a_{k,j} \ge 0$ for
$k \ne j$), if the system preserves nonnegativity of solutions starting from nonnegative initial
profiles, then:
1. the cubed-Laplacian diffusion matrix $A$ is diagonal;
2. every convection matrix $\Gamma^i$ ($1 \le i \le d$) is diagonal; and
3. the reaction map $F$ is quasi-nonpositive (`Papers.«arxiv-2509.19520».IsQuasiNonpos F`), i.e.,
   $F_k(s_1, \dots, s_{k-1}, 0, s_{k+1}, \dots, s_N) \le 0$ whenever $s_l \ge 0$ for all $l \ne k$.

Both $L^2(\mathbb{R}^d, \mathbb{R}^N)$ strong evolutionary
(`Papers.«arxiv-2509.19520».IsL2CubedLaplacianSolution`) and
pointwise classical (`Papers.«arxiv-2509.19520».IsClassicalCubedLaplacianSolution`) solutions are
covered across smooth
compactly supported, sixth-order Sobolev $C^6 \cap H^6$, and $C^6 \cap L^2$ initial-data classes.

## Main declarations

* `Papers.«arxiv-2509.19520».tendsto_inner_div_of_hasDerivWithinAt_zero`: right-hand
  difference-quotient limit at $t = 0$
  for the $L^2(\mathbb{R}^d, \mathbb{R}^N)$ inner product along a ray-differentiable trajectory.
* `Papers.«arxiv-2509.19520».inner_rhs_nonneg_of_isL2CubedLaplacianSolution_orthogonal`:
  initial-time integral pairing
  nonnegativity $\int_{\mathbb{R}^d} \sum_j (\mathrm{RHS}\, u_0)_j v_j \ge 0$ against nonnegative
  $L^2$ test vectors $v$ orthogonal to $u_0$.
* `Papers.«arxiv-2509.19520».boundaryFaceProfile`,
  `Papers.«arxiv-2509.19520».boundaryFaceProfile_def`,
  `Papers.«arxiv-2509.19520».boundaryFaceProfile_apply`,
  `Papers.«arxiv-2509.19520».boundaryFaceProfile_apply_self`,
  `Papers.«arxiv-2509.19520».boundaryFaceProfile_apply_ne`,
  `Papers.«arxiv-2509.19520».contDiff_boundaryFaceProfile`,
  `Papers.«arxiv-2509.19520».hasCompactSupport_boundaryFaceProfile`,
  `Papers.«arxiv-2509.19520».nonneg_boundaryFaceProfile`: boundary-face initial profile vanishing in
  the $k$-th component.
* `Papers.«arxiv-2509.19520».singleComponentTest`,
  `Papers.«arxiv-2509.19520».singleComponentTest_def`,
  `Papers.«arxiv-2509.19520».singleComponentTest_apply`,
  `Papers.«arxiv-2509.19520».integral_sum_mul_boundaryFaceProfile_singleComponentTest_eq_zero`:
  single-coordinate test
  vector field supported in component $k$ and its orthogonality to
  `Papers.«arxiv-2509.19520».boundaryFaceProfile`.
* `Papers.«arxiv-2509.19520».offDiagBoundaryExpr`,
  `Papers.«arxiv-2509.19520».offDiagBoundaryExpr_def`,
  `Papers.«arxiv-2509.19520».offDiagBoundaryExpr_apply`,
  `Papers.«arxiv-2509.19520».cubedLaplacianRHS_boundaryFaceProfile_eq`,
  `Papers.«arxiv-2509.19520».continuous_offDiagBoundaryExpr`: off-diagonal
  diffusion-convection-reaction expression on the $k$-th boundary face of the nonnegative orthant.
* `Papers.«arxiv-2509.19520».ae_nonneg_offDiagBoundaryExpr_of_l2`,
  `Papers.«arxiv-2509.19520».nonneg_offDiagBoundaryExpr_of_l2`,
  `Papers.«arxiv-2509.19520».ae_nonneg_offDiagBoundaryExpr_of_classical`,
  `Papers.«arxiv-2509.19520».nonneg_offDiagBoundaryExpr_of_classical`:
  almost-everywhere and pointwise nonnegativity of `Papers.«arxiv-2509.19520».offDiagBoundaryExpr`
  from nonnegativity-
  preserving $L^2$ or classical trajectories.
* `Papers.«arxiv-2509.19520».offDiagBoundaryExpr_comp_inv_smul_apply_smul`,
  `Papers.«arxiv-2509.19520».ae_nonneg_scaled_offDiagBoundaryExpr`,
  `Papers.«arxiv-2509.19520».nonneg_scaled_offDiagBoundaryExpr`,
  `Papers.«arxiv-2509.19520».ae_nonneg_convectionBoundaryExpr`: spatial
  $\varepsilon$-dilation inequality and its diagonal-diffusion reduction.
* `Papers.«arxiv-2509.19520».isDiag_and_isQuasiNonpos_of_forall_offDiagBoundaryExpr_ae_nonneg`: core
  asymptotic scaling
  and bump-localization deduction yielding `A.IsDiag`, `∀ i, (Γ i).IsDiag`, and `IsQuasiNonpos F`.
* `Papers.«arxiv-2509.19520».nonnegativity_preservation_necessary_l2`,
  `Papers.«arxiv-2509.19520».nonnegativity_preservation_necessary_of_contDiff_memLp_l2`,
  `Papers.«arxiv-2509.19520».nonnegativity_preservation_necessary_classical`,
  `Papers.«arxiv-2509.19520».nonnegativity_preservation_necessary_of_contDiff_memLp_classical`:
  necessary conditions for
  nonnegativity preservation across $L^2$-strong and classical evolutionary solution classes.

## Source correspondence

* `uv` (`bioc.tex`, lines 325–337) —
  `Papers.«arxiv-2509.19520».tendsto_inner_div_of_hasDerivWithinAt_zero`,
  `Papers.«arxiv-2509.19520».inner_rhs_nonneg_of_isL2CubedLaplacianSolution_orthogonal`.
* `u0vj` (`bioc.tex`, lines 338–365) — `Papers.«arxiv-2509.19520».boundaryFaceProfile`,
  `Papers.«arxiv-2509.19520».singleComponentTest`,
  `Papers.«arxiv-2509.19520».integral_sum_mul_boundaryFaceProfile_singleComponentTest_eq_zero`.
* `sc0` (`bioc.tex`, lines 366–388) — `Papers.«arxiv-2509.19520».offDiagBoundaryExpr`,
  `Papers.«arxiv-2509.19520».cubedLaplacianRHS_boundaryFaceProfile_eq`,
  `Papers.«arxiv-2509.19520».ae_nonneg_offDiagBoundaryExpr_of_l2`,
  `Papers.«arxiv-2509.19520».ae_nonneg_offDiagBoundaryExpr_of_classical`.
* `sc` (`bioc.tex`, lines 389–401) —
  `Papers.«arxiv-2509.19520».offDiagBoundaryExpr_comp_inv_smul_apply_smul`,
  `Papers.«arxiv-2509.19520».ae_nonneg_scaled_offDiagBoundaryExpr`,
  `Papers.«arxiv-2509.19520».nonneg_scaled_offDiagBoundaryExpr`.
* `akl`, `sc1`, `fc`, and main necessary-condition theorem (`bioc.tex`, lines 248–266, 402–452) —
  `Papers.«arxiv-2509.19520».ae_nonneg_convectionBoundaryExpr`,
  `Papers.«arxiv-2509.19520».isDiag_and_isQuasiNonpos_of_forall_offDiagBoundaryExpr_ae_nonneg`,
  `Papers.«arxiv-2509.19520».nonnegativity_preservation_necessary_l2`,
  `Papers.«arxiv-2509.19520».nonnegativity_preservation_necessary_of_contDiff_memLp_l2`,
  `Papers.«arxiv-2509.19520».nonnegativity_preservation_necessary_classical`,
  `Papers.«arxiv-2509.19520».nonnegativity_preservation_necessary_of_contDiff_memLp_classical`.
-/

public section

namespace Papers.arxiv_2509_19520

open Filter InnerProductSpace MeasureTheory
open scoped ContDiff RealInnerProductSpace Topology

/-!
## 1. Initial-Time $L^2$ Inner-Product Limit and Orthogonal Test Profiles
-/

section OrthogonalPairing

/-- If an $L^2(\mathbb{R}^d, \mathbb{R}^N)$ curve `U` has right-hand derivative `W₀` along
`[0, ∞)` at `0`, then for every fixed `v ∈ L^2(\mathbb{R}^d, \mathbb{R}^N)` the difference quotient
`(⟪U t, v⟫ - ⟪U 0, v⟫) / t` converges to `⟪W₀, v⟫` as `t → 0⁺`. -/
theorem tendsto_inner_div_of_hasDerivWithinAt_zero {d N : ℕ}
    {U : ℝ → Lp (EuclideanSpace ℝ (Fin N)) 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))}
    {W₀ : Lp (EuclideanSpace ℝ (Fin N)) 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))}
    (v : Lp (EuclideanSpace ℝ (Fin N)) 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (hU : HasDerivWithinAt U W₀ (Set.Ici (0 : ℝ)) 0) :
    Tendsto (fun t : ℝ ↦ (inner ℝ (U t) v - inner ℝ (U 0) v) / t)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (inner ℝ W₀ v)) := by
  let ℓ : Lp (EuclideanSpace ℝ (Fin N)) 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) →L[ℝ] ℝ :=
    innerSL ℝ v
  have hcomp : HasDerivWithinAt (ℓ ∘ U) (ℓ W₀) (Set.Ici (0 : ℝ)) 0 :=
    ℓ.hasFDerivAt.comp_hasDerivWithinAt (0 : ℝ) hU
  have hsl : Tendsto (slope (ℓ ∘ U) 0) (𝓝[Set.Ici (0 : ℝ) \ {0}] 0) (𝓝 (ℓ W₀)) :=
    hasDerivWithinAt_iff_tendsto_slope.mp hcomp
  have hsdiff : Set.Ici (0 : ℝ) \ {0} = Set.Ioi (0 : ℝ) := by
    ext t
    simp [lt_iff_le_and_ne, eq_comm]
  rw [hsdiff] at hsl
  have hW₀ : ℓ W₀ = inner ℝ W₀ v := by
    simp [ℓ, real_inner_comm]
  rw [hW₀] at hsl
  refine hsl.congr fun t ↦ ?_
  simp only [slope, vsub_eq_sub, sub_zero, Function.comp_apply, ℓ, innerSL_apply_apply,
    real_inner_comm v, smul_eq_mul, inv_mul_eq_div]

/-- For an $L^2(\mathbb{R}^d, \mathbb{R}^N)$ solution `u` with initial datum `u₀` that remains
almost-everywhere componentwise nonnegative for `t ≥ 0`, every componentwise nonnegative
`v ∈ L^2(\mathbb{R}^d, \mathbb{R}^N)` satisfying `∫ x, ∑ j, u₀ x j * v x j = 0` satisfies
`0 ≤ ∫ x, ∑ j, cubedLaplacianRHS A Γ F u₀ x j * v x j`. -/
theorem inner_rhs_nonneg_of_isL2CubedLaplacianSolution_orthogonal {d N : ℕ}
    {A : Matrix (Fin N) (Fin N) ℝ}
    {Γ : Fin d → Matrix (Fin N) (Fin N) ℝ}
    {F : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {u₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin N)}
    {u : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin N)}
    {v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin N)}
    (hu : IsL2CubedLaplacianSolution A Γ F u₀ u)
    (hu_nonneg : ∀ t ∈ Set.Ici (0 : ℝ), ∀ᵐ x ∂volume, ∀ j : Fin N, 0 ≤ u t x j)
    (hv_lp : MemLp v 2 volume)
    (hv_nonneg : ∀ x j, 0 ≤ v x j)
    (horth : ∫ x, ∑ j : Fin N, u₀ x j * v x j = 0) :
    0 ≤ ∫ x, ∑ j : Fin N, cubedLaplacianRHS A Γ F u₀ x j * v x j := by
  obtain ⟨U, W, hU, hW, hderiv⟩ := hu.exists_lp_deriv
  let V : Lp (EuclideanSpace ℝ (Fin N)) 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
    hv_lp.toLp v
  have hV : (V : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin N)) =ᵐ[volume] v :=
    hv_lp.coeFn_toLp
  have hU0 : (U 0 : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin N)) =ᵐ[volume] u₀ :=
    hu.init_eq ▸ hU 0 (le_rfl : (0 : ℝ) ∈ Set.Ici (0 : ℝ))
  have hW0 : (W 0 : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin N)) =ᵐ[volume]
      cubedLaplacianRHS A Γ F u₀ :=
    hu.init_eq ▸ hW 0 (le_rfl : (0 : ℝ) ∈ Set.Ici (0 : ℝ))
  have hU0V : inner ℝ (U 0) V = 0 := by
    rw [L2.inner_def]
    have hcongr : (fun x ↦ inner ℝ (U 0 x) (V x)) =ᵐ[volume]
        fun x ↦ ∑ j : Fin N, u₀ x j * v x j := by
      filter_upwards [hU0, hV] with x hUx hVx
      rw [hUx, hVx, PiLp.inner_apply]
      exact Finset.sum_congr rfl fun j _ ↦ by simp [mul_comm]
    rw [integral_congr_ae hcongr]
    exact horth
  have hlim :=
    tendsto_inner_div_of_hasDerivWithinAt_zero V (hderiv 0 (le_rfl : (0 : ℝ) ∈ Set.Ici (0 : ℝ)))
  have hquot_nonneg : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 ≤ (inner ℝ (U t) V - inner ℝ (U 0) V) / t := by
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    have hUt_nn : ∀ᵐ x ∂volume, ∀ j : Fin N, 0 ≤ U t x j := by
      filter_upwards [hU t ht.le, hu_nonneg t ht.le] with x hUx hux j
      rw [hUx]
      exact hux j
    have hV_nn : ∀ᵐ x ∂volume, ∀ j : Fin N, 0 ≤ V x j := by
      filter_upwards [hV] with x hVx j
      rw [hVx]
      exact hv_nonneg x j
    have hinner_nn : 0 ≤ inner ℝ (U t) V := inner_lp_euclidean_nonneg hUt_nn hV_nn
    rw [hU0V, sub_zero]
    exact div_nonneg hinner_nn ht.le
  have hW0V_nn : 0 ≤ inner ℝ (W 0) V := ge_of_tendsto hlim hquot_nonneg
  have hW0V_eq : inner ℝ (W 0) V =
      ∫ x, ∑ j : Fin N, cubedLaplacianRHS A Γ F u₀ x j * v x j := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hW0, hV] with x hWx hVx
    rw [hWx, hVx, PiLp.inner_apply]
    exact Finset.sum_congr rfl fun j _ ↦ by simp [mul_comm]
  rwa [← hW0V_eq]

/-- Boundary-face initial profile `(uTilde 1 x, …, uTilde (k-1) x, 0, uTilde (k+1) x, …)`
vanishing identically in the `k`-th coordinate. -/
def boundaryFaceProfile {d N : ℕ} (k : Fin N)
    (uTilde : Fin N → EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin N) :=
  WithLp.toLp 2 fun j ↦ if j = k then 0 else uTilde j x

/-- Definitional expansion of `Papers.«arxiv-2509.19520».boundaryFaceProfile`. -/
theorem boundaryFaceProfile_def {d N : ℕ} (k : Fin N)
    (uTilde : Fin N → EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    boundaryFaceProfile k uTilde x = WithLp.toLp 2 fun j ↦ if j = k then 0 else uTilde j x := by
  rfl

/-- Coordinatewise evaluation of `Papers.«arxiv-2509.19520».boundaryFaceProfile`. -/
@[simp, grind =]
theorem boundaryFaceProfile_apply {d N : ℕ} (k : Fin N)
    (uTilde : Fin N → EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (j : Fin N) :
    boundaryFaceProfile k uTilde x j = if j = k then 0 else uTilde j x := by
  rfl

/-- The `k`-th coordinate of `Papers.«arxiv-2509.19520».boundaryFaceProfile k uTilde x` vanishes. -/
theorem boundaryFaceProfile_apply_self {d N : ℕ} (k : Fin N)
    (uTilde : Fin N → EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    boundaryFaceProfile k uTilde x k = 0 := by
  simp

/-- Off the `k`-th coordinate, `Papers.«arxiv-2509.19520».boundaryFaceProfile k uTilde x j` equals
`uTilde j x`. -/
theorem boundaryFaceProfile_apply_ne {d N : ℕ} (k : Fin N)
    (uTilde : Fin N → EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) {j : Fin N} (hjk : j ≠ k) :
    boundaryFaceProfile k uTilde x j = uTilde j x := by
  simp [hjk]

/-- Basis expansion of `Papers.«arxiv-2509.19520».boundaryFaceProfile` over coordinates `j ≠ k`. -/
private lemma boundaryFaceProfile_eq_sum_erase {d N : ℕ} (k : Fin N)
    (uTilde : Fin N → EuclideanSpace ℝ (Fin d) → ℝ) :
    boundaryFaceProfile k uTilde =
      fun x ↦ ∑ j ∈ Finset.univ.erase k, uTilde j x • EuclideanSpace.single j (1 : ℝ) := by
  funext x
  ext l
  rw [boundaryFaceProfile_apply, WithLp.ofLp_sum, Finset.sum_apply]
  by_cases hlk : l = k
  · subst hlk
    simp only [↓reduceIte]
    symm
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hjk : j ≠ l := Finset.ne_of_mem_erase hj
    simp [hjk.symm]
  · simp only [hlk, ↓reduceIte]
    have hl_mem : l ∈ Finset.univ.erase k := Finset.mem_erase.mpr ⟨hlk, Finset.mem_univ l⟩
    rw [Finset.sum_eq_single l]
    · simp
    · intro j _ hjl
      simp [hjl.symm]
    · intro hl_not
      exact (hl_not hl_mem).elim

/-- If every component `uTilde j` is `C^n`, then `Papers.«arxiv-2509.19520».boundaryFaceProfile k
uTilde` is `C^n`. -/
theorem contDiff_boundaryFaceProfile {d N : ℕ} {n : WithTop ℕ∞} (k : Fin N)
    {uTilde : Fin N → EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : ∀ j : Fin N, ContDiff ℝ n (uTilde j)) :
    ContDiff ℝ n (boundaryFaceProfile k uTilde) := by
  rw [boundaryFaceProfile_eq_sum_erase]
  exact ContDiff.sum fun j _ ↦ (hu j).smul contDiff_const

/-- Local `ContDiffAt` regularity of `Papers.«arxiv-2509.19520».boundaryFaceProfile`. -/
private lemma contDiffAt_boundaryFaceProfile {d N : ℕ} {n : WithTop ℕ∞} (k : Fin N)
    {uTilde : Fin N → EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hu : ∀ j : Fin N, ContDiffAt ℝ n (uTilde j) x) :
    ContDiffAt ℝ n (boundaryFaceProfile k uTilde) x := by
  rw [boundaryFaceProfile_eq_sum_erase]
  exact ContDiffAt.sum fun j _ ↦ (hu j).smul contDiffAt_const

/-- If every component `uTilde j` has compact support, then
`Papers.«arxiv-2509.19520».boundaryFaceProfile k uTilde`
has compact support. -/
theorem hasCompactSupport_boundaryFaceProfile {d N : ℕ} (k : Fin N)
    {uTilde : Fin N → EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : ∀ j : Fin N, HasCompactSupport (uTilde j)) :
    HasCompactSupport (boundaryFaceProfile k uTilde) := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_iUnion fun j ↦ hu j) ?_
  intro x hx
  by_contra hnot
  simp only [Set.mem_iUnion, not_exists] at hnot
  apply hx
  ext j
  by_cases hjk : j = k
  · simp [hjk]
  · simp [hjk, image_eq_zero_of_notMem_tsupport (hnot j)]

/-- Componentwise nonnegativity of `uTilde` transfers to
`Papers.«arxiv-2509.19520».boundaryFaceProfile k uTilde`. -/
theorem nonneg_boundaryFaceProfile {d N : ℕ} (k : Fin N)
    {uTilde : Fin N → EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : ∀ (j : Fin N) (x : EuclideanSpace ℝ (Fin d)), 0 ≤ uTilde j x)
    (x : EuclideanSpace ℝ (Fin d)) (j : Fin N) :
    0 ≤ boundaryFaceProfile k uTilde x j := by
  by_cases hjk : j = k
  · simp [hjk]
  · simpa [hjk] using hu j x

/-- Single-component test vector field `v_j(x) = vTilde(x) δ_{j,k}` supported in coordinate `k`. -/
noncomputable def singleComponentTest {d N : ℕ} (k : Fin N)
    (vTilde : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin N) :=
  EuclideanSpace.single k (vTilde x)

/-- Definitional expansion of `Papers.«arxiv-2509.19520».singleComponentTest`. -/
theorem singleComponentTest_def {d N : ℕ} (k : Fin N)
    (vTilde : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    singleComponentTest k vTilde x = EuclideanSpace.single k (vTilde x) := by
  rfl

/-- Coordinatewise evaluation of `Papers.«arxiv-2509.19520».singleComponentTest`. -/
@[simp, grind =]
theorem singleComponentTest_apply {d N : ℕ} (k : Fin N)
    (vTilde : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (j : Fin N) :
    singleComponentTest k vTilde x j = if j = k then vTilde x else 0 := by
  rw [singleComponentTest_def, PiLp.single_apply]

/-- Scalar-multiple representation of `Papers.«arxiv-2509.19520».singleComponentTest`. -/
private lemma singleComponentTest_eq_smul {d N : ℕ} (k : Fin N)
    (vTilde : EuclideanSpace ℝ (Fin d) → ℝ) :
    singleComponentTest k vTilde = fun x ↦ vTilde x • EuclideanSpace.single k (1 : ℝ) := by
  funext x
  ext j
  by_cases hjk : j = k
  · subst hjk
    simp
  · simp [hjk]

/-- Smooth compactly supported scalar test functions induce `L²` single-component vector test
fields. -/
private lemma memLp_two_singleComponentTest {d N : ℕ} (k : Fin N)
    {vTilde : EuclideanSpace ℝ (Fin d) → ℝ}
    (hv : ContDiff ℝ ∞ vTilde) (hvc : HasCompactSupport vTilde) :
    MemLp (singleComponentTest k vTilde) 2 volume := by
  rw [singleComponentTest_eq_smul]
  exact (hv.continuous.smul continuous_const).memLp_of_hasCompactSupport hvc.smul_right

/-- Pointwise orthogonality of `Papers.«arxiv-2509.19520».boundaryFaceProfile k uTilde` and
`Papers.«arxiv-2509.19520».singleComponentTest k vTilde` gives vanishing spatial pairing integral.
-/
theorem integral_sum_mul_boundaryFaceProfile_singleComponentTest_eq_zero {d N : ℕ} (k : Fin N)
    (uTilde : Fin N → EuclideanSpace ℝ (Fin d) → ℝ)
    (vTilde : EuclideanSpace ℝ (Fin d) → ℝ) :
    ∫ x, ∑ j : Fin N, boundaryFaceProfile k uTilde x j * singleComponentTest k vTilde x j = 0 := by
  have hzero : (fun x ↦
      ∑ j : Fin N, boundaryFaceProfile k uTilde x j * singleComponentTest k vTilde x j) = 0 := by
    funext x
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    by_cases hjk : j = k
    · simp [hjk]
    · simp [hjk]
  rw [hzero]
  exact integral_zero _ _

end OrthogonalPairing

/-!
## 2. Boundary-Face Operator Inequality and Spatial $\varepsilon$-Scaling
-/

section BoundaryFaceInequality

/-- Off-diagonal diffusion-convection-reaction expression on the $k$-th boundary face:
$$
  \sum_{j \ne k} a_{k,j} \Delta^3 \tilde u_j(x)
  + \sum_{i=1}^d \sum_{j \ne k} \gamma^i_{k,j} \frac{\partial \tilde u_j}{\partial x_i}(x)
  - F_k(\tilde u_1(x), \dots, 0, \dots, \tilde u_N(x)).
$$ -/
noncomputable def offDiagBoundaryExpr {d N : ℕ}
    (A : Matrix (Fin N) (Fin N) ℝ) (Γ : Fin d → Matrix (Fin N) (Fin N) ℝ)
    (F : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)) (k : Fin N)
    (uTilde : Fin N → EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ j ∈ Finset.univ.erase k, A k j * InnerProductSpace.iteratedLaplacian 3 (uTilde j) x +
    ∑ i : Fin d, ∑ j ∈ Finset.univ.erase k, Γ i k j * TauCeti.coordinateDeriv [i] (uTilde j) x -
    F (boundaryFaceProfile k uTilde x) k

/-- Definitional expansion of `Papers.«arxiv-2509.19520».offDiagBoundaryExpr`. -/
theorem offDiagBoundaryExpr_def {d N : ℕ}
    (A : Matrix (Fin N) (Fin N) ℝ) (Γ : Fin d → Matrix (Fin N) (Fin N) ℝ)
    (F : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)) (k : Fin N)
    (uTilde : Fin N → EuclideanSpace ℝ (Fin d) → ℝ) :
    offDiagBoundaryExpr A Γ F k uTilde = fun x ↦
      ∑ j ∈ Finset.univ.erase k, A k j * InnerProductSpace.iteratedLaplacian 3 (uTilde j) x +
        ∑ i : Fin d, ∑ j ∈ Finset.univ.erase k,
          Γ i k j * TauCeti.coordinateDeriv [i] (uTilde j) x -
        F (boundaryFaceProfile k uTilde x) k := by
  rfl

/-- Pointwise evaluation formula for `Papers.«arxiv-2509.19520».offDiagBoundaryExpr`. -/
@[simp, grind =]
theorem offDiagBoundaryExpr_apply {d N : ℕ}
    (A : Matrix (Fin N) (Fin N) ℝ) (Γ : Fin d → Matrix (Fin N) (Fin N) ℝ)
    (F : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)) (k : Fin N)
    (uTilde : Fin N → EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    offDiagBoundaryExpr A Γ F k uTilde x =
      ∑ j ∈ Finset.univ.erase k, A k j * InnerProductSpace.iteratedLaplacian 3 (uTilde j) x +
        ∑ i : Fin d, ∑ j ∈ Finset.univ.erase k,
          Γ i k j * TauCeti.coordinateDeriv [i] (uTilde j) x -
        F (boundaryFaceProfile k uTilde x) k := by
  rfl

/-- At any point `x` where each component `uTilde j` is `C^6`, the `k`-th coordinate of
`cubedLaplacianRHS A Γ F (boundaryFaceProfile k uTilde) x` coincides with
`offDiagBoundaryExpr A Γ F k uTilde x`. -/
theorem cubedLaplacianRHS_boundaryFaceProfile_eq {d N : ℕ}
    (A : Matrix (Fin N) (Fin N) ℝ) (Γ : Fin d → Matrix (Fin N) (Fin N) ℝ)
    (F : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)) (k : Fin N)
    {uTilde : Fin N → EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hu : ∀ j : Fin N, ContDiffAt ℝ 6 (uTilde j) x) :
    (cubedLaplacianRHS A Γ F (boundaryFaceProfile k uTilde) x) k =
      offDiagBoundaryExpr A Γ F k uTilde x := by
  have hbf6 : ContDiffAt ℝ 6 (boundaryFaceProfile k uTilde) x :=
    contDiffAt_boundaryFaceProfile k hu
  rw [cubedLaplacianRHS_coord_apply A Γ F hbf6 k, offDiagBoundaryExpr_apply]
  have h_zero_coord : (fun y ↦ boundaryFaceProfile k uTilde y k) =
      (0 : EuclideanSpace ℝ (Fin d) → ℝ) :=
    funext fun y ↦ boundaryFaceProfile_apply_self k uTilde y
  congr 1
  congr 1
  · rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k), h_zero_coord,
      iteratedLaplacian_zero_fun 3, Pi.zero_apply, mul_zero, zero_add]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hne : (fun y ↦ boundaryFaceProfile k uTilde y j) = uTilde j :=
      funext fun y ↦ boundaryFaceProfile_apply_ne k uTilde y (Finset.ne_of_mem_erase hj)
    rw [hne]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k), h_zero_coord,
      TauCeti.coordinateDeriv_zero [i], Pi.zero_apply, mul_zero, zero_add]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hne : (fun y ↦ boundaryFaceProfile k uTilde y j) = uTilde j :=
      funext fun y ↦ boundaryFaceProfile_apply_ne k uTilde y (Finset.ne_of_mem_erase hj)
    rw [hne]

/-- Continuity of `Papers.«arxiv-2509.19520».offDiagBoundaryExpr` when each `uTilde j` is `C^6` and
`F` is continuous. -/
theorem continuous_offDiagBoundaryExpr {d N : ℕ}
    (A : Matrix (Fin N) (Fin N) ℝ) (Γ : Fin d → Matrix (Fin N) (Fin N) ℝ)
    {F : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)} (k : Fin N)
    {uTilde : Fin N → EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : ∀ j : Fin N, ContDiff ℝ 6 (uTilde j)) (hF : Continuous F) :
    Continuous (offDiagBoundaryExpr A Γ F k uTilde) := by
  have heq : offDiagBoundaryExpr A Γ F k uTilde =
      fun x ↦ (cubedLaplacianRHS A Γ F (boundaryFaceProfile k uTilde) x) k :=
    funext fun x ↦ (cubedLaplacianRHS_boundaryFaceProfile_eq A Γ F k
      fun j ↦ (hu j).contDiffAt).symm
  rw [heq]
  exact (EuclideanSpace.proj (𝕜 := ℝ) k).continuous.comp
    (continuous_cubedLaplacianRHS A Γ (contDiff_boundaryFaceProfile k hu) hF)

/-- Pointwise nonnegativity of `Papers.«arxiv-2509.19520».offDiagBoundaryExpr` whenever `F` is
`C^1`, `uTilde` has
smooth components, and `boundaryFaceProfile k uTilde` admits an almost-everywhere nonnegative
$L^2(\mathbb{R}^d, \mathbb{R}^N)$ solution on `[0, ∞)`. -/
theorem nonneg_offDiagBoundaryExpr_of_l2 {d N : ℕ}
    {A : Matrix (Fin N) (Fin N) ℝ} {Γ : Fin d → Matrix (Fin N) (Fin N) ℝ}
    {F : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (hF : ContDiff ℝ 1 F) (k : Fin N) {uTilde : Fin N → EuclideanSpace ℝ (Fin d) → ℝ}
    (hu_smooth : ∀ j : Fin N, ContDiff ℝ ∞ (uTilde j))
    (hsol : ∃ u, IsL2CubedLaplacianSolution A Γ F (boundaryFaceProfile k uTilde) u ∧
      ∀ t ∈ Set.Ici (0 : ℝ), ∀ᵐ x ∂volume, ∀ j : Fin N, 0 ≤ u t x j) :
    ∀ x, 0 ≤ offDiagBoundaryExpr A Γ F k uTilde x := by
  obtain ⟨u, hu, hu_nonneg⟩ := hsol
  have hg_cont : Continuous (offDiagBoundaryExpr A Γ F k uTilde) :=
    continuous_offDiagBoundaryExpr A Γ k (fun j ↦ contDiff_infty.mp (hu_smooth j) 6) hF.continuous
  refine nonneg_of_forall_integral_mul_bump_nonneg hg_cont fun vTilde hv_smooth hv_cpt hv_nn ↦ ?_
  let v := singleComponentTest k vTilde
  have hv_lp : MemLp v 2 volume := memLp_two_singleComponentTest k hv_smooth hv_cpt
  have hv_vec_nn : ∀ x j, 0 ≤ v x j := fun x j ↦ by
    by_cases hjk : j = k
    · simpa [v, hjk] using hv_nn x
    · simp [v, hjk]
  have horth := integral_sum_mul_boundaryFaceProfile_singleComponentTest_eq_zero k uTilde vTilde
  have hpair :=
    inner_rhs_nonneg_of_isL2CubedLaplacianSolution_orthogonal hu hu_nonneg hv_lp hv_vec_nn horth
  have hsum_eq : (fun x ↦
      ∑ j : Fin N, cubedLaplacianRHS A Γ F (boundaryFaceProfile k uTilde) x j * v x j) =
      fun x ↦ offDiagBoundaryExpr A Γ F k uTilde x * vTilde x := by
    funext x
    rw [Finset.sum_eq_single k]
    · simp only [v, singleComponentTest_apply, ↓reduceIte]
      rw [cubedLaplacianRHS_boundaryFaceProfile_eq A Γ F k
        fun j ↦ (contDiff_infty.mp (hu_smooth j) 6).contDiffAt]
    · intro j _ hjk
      simp [v, hjk]
    · intro hk_not
      exact (hk_not (Finset.mem_univ k)).elim
  rwa [hsum_eq] at hpair

/-- Almost-everywhere nonnegativity of `Papers.«arxiv-2509.19520».offDiagBoundaryExpr` from
existence of an almost-
everywhere nonnegative $L^2(\mathbb{R}^d, \mathbb{R}^N)$ solution starting at
`boundaryFaceProfile k uTilde`. -/
theorem ae_nonneg_offDiagBoundaryExpr_of_l2 {d N : ℕ}
    {A : Matrix (Fin N) (Fin N) ℝ}
    {Γ : Fin d → Matrix (Fin N) (Fin N) ℝ}
    {F : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (hF : ContDiff ℝ 1 F)
    (k : Fin N)
    {uTilde : Fin N → EuclideanSpace ℝ (Fin d) → ℝ}
    (hu_smooth : ∀ j : Fin N, ContDiff ℝ ∞ (uTilde j))
    (hsol : ∃ u, IsL2CubedLaplacianSolution A Γ F (boundaryFaceProfile k uTilde) u ∧
      ∀ t ∈ Set.Ici (0 : ℝ), ∀ᵐ x ∂volume, ∀ j : Fin N, 0 ≤ u t x j) :
    0 ≤ᵐ[volume] offDiagBoundaryExpr A Γ F k uTilde :=
  Eventually.of_forall (nonneg_offDiagBoundaryExpr_of_l2 hF k hu_smooth hsol)

/-- Pointwise nonnegativity of `Papers.«arxiv-2509.19520».offDiagBoundaryExpr` from existence of a
pointwise-nonnegative
classical solution starting at `boundaryFaceProfile k uTilde`. -/
theorem nonneg_offDiagBoundaryExpr_of_classical {d N : ℕ}
    {A : Matrix (Fin N) (Fin N) ℝ}
    {Γ : Fin d → Matrix (Fin N) (Fin N) ℝ}
    {F : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (k : Fin N)
    {uTilde : Fin N → EuclideanSpace ℝ (Fin d) → ℝ}
    (hu_smooth : ∀ j : Fin N, ContDiff ℝ ∞ (uTilde j))
    (hsol : ∃ u, IsClassicalCubedLaplacianSolution A Γ F (boundaryFaceProfile k uTilde) u ∧
      ∀ t ∈ Set.Ici (0 : ℝ), ∀ x j, 0 ≤ u t x j) :
    ∀ x, 0 ≤ offDiagBoundaryExpr A Γ F k uTilde x := by
  obtain ⟨u, hu, hu_nonneg⟩ := hsol
  intro x
  let pk : EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) k
  have hd_vec := hu.hasDerivWithinAt (le_rfl : (0 : ℝ) ∈ Set.Ici (0 : ℝ)) x
  have hd_coord : HasDerivWithinAt (fun s ↦ u s x k)
      ((cubedLaplacianRHS A Γ F (u 0) x) k) (Set.Ici (0 : ℝ)) 0 :=
    pk.hasFDerivAt.comp_hasDerivWithinAt (0 : ℝ) hd_vec
  rw [hu.init_eq, cubedLaplacianRHS_boundaryFaceProfile_eq A Γ F k
    fun j ↦ (contDiff_infty.mp (hu_smooth j) 6).contDiffAt] at hd_coord
  have hsl : Tendsto (slope (fun s ↦ u s x k) 0) (𝓝[Set.Ici (0 : ℝ) \ {0}] 0)
      (𝓝 (offDiagBoundaryExpr A Γ F k uTilde x)) :=
    hasDerivWithinAt_iff_tendsto_slope.mp hd_coord
  have hsdiff : Set.Ici (0 : ℝ) \ {0} = Set.Ioi (0 : ℝ) := by
    ext t
    simp [lt_iff_le_and_ne, eq_comm]
  rw [hsdiff] at hsl
  have hu0k : u 0 x k = 0 := by
    rw [hu.init_eq]
    exact boundaryFaceProfile_apply_self k uTilde x
  refine ge_of_tendsto hsl ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  simp only [slope, vsub_eq_sub, sub_zero, hu0k, smul_eq_mul]
  exact mul_nonneg (inv_nonneg.mpr ht.le) (hu_nonneg t ht.le x k)

/-- Almost-everywhere nonnegativity of `Papers.«arxiv-2509.19520».offDiagBoundaryExpr` from
existence of a pointwise-
nonnegative classical solution starting at `boundaryFaceProfile k uTilde`. -/
theorem ae_nonneg_offDiagBoundaryExpr_of_classical {d N : ℕ}
    {A : Matrix (Fin N) (Fin N) ℝ}
    {Γ : Fin d → Matrix (Fin N) (Fin N) ℝ}
    {F : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (k : Fin N)
    {uTilde : Fin N → EuclideanSpace ℝ (Fin d) → ℝ}
    (hu_smooth : ∀ j : Fin N, ContDiff ℝ ∞ (uTilde j))
    (hsol : ∃ u, IsClassicalCubedLaplacianSolution A Γ F (boundaryFaceProfile k uTilde) u ∧
      ∀ t ∈ Set.Ici (0 : ℝ), ∀ x j, 0 ≤ u t x j) :
    0 ≤ᵐ[volume] offDiagBoundaryExpr A Γ F k uTilde :=
  Eventually.of_forall (nonneg_offDiagBoundaryExpr_of_classical k hu_smooth hsol)

/-- Rescaled-point identity for `Papers.«arxiv-2509.19520».offDiagBoundaryExpr` under spatial
dilation
`z ↦ uTilde j (ε⁻¹ • z)` evaluated at `x = ε • y` ($\varepsilon \ne 0$). -/
theorem offDiagBoundaryExpr_comp_inv_smul_apply_smul {d N : ℕ}
    (A : Matrix (Fin N) (Fin N) ℝ)
    (Γ : Fin d → Matrix (Fin N) (Fin N) ℝ)
    (F : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (k : Fin N)
    {ε : ℝ} (hε : ε ≠ 0)
    {uTilde : Fin N → EuclideanSpace ℝ (Fin d) → ℝ}
    {y : EuclideanSpace ℝ (Fin d)}
    (hu : ∀ j : Fin N, DifferentiableAt ℝ (uTilde j) y) :
    offDiagBoundaryExpr A Γ F k (fun j z ↦ uTilde j (ε⁻¹ • z)) (ε • y) =
      ∑ j ∈ Finset.univ.erase k, (A k j / ε ^ 6) *
          InnerProductSpace.iteratedLaplacian 3 (uTilde j) y +
        ∑ i : Fin d, ∑ j ∈ Finset.univ.erase k, (Γ i k j / ε) *
          TauCeti.coordinateDeriv [i] (uTilde j) y -
        F (boundaryFaceProfile k uTilde y) k := by
  have hy : ε⁻¹ • (ε • y) = y := inv_smul_smul₀ hε y
  have hbf : boundaryFaceProfile k (fun j z ↦ uTilde j (ε⁻¹ • z)) (ε • y) =
      boundaryFaceProfile k uTilde y := by
    ext l
    simp [hy]
  rw [offDiagBoundaryExpr_apply, hbf]
  congr 1
  congr 1
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hlap := congrFun (iteratedLaplacian_comp_smul_right 3 ε⁻¹ (uTilde j)) (ε • y)
    rw [hlap, hy, show 2 * 3 = 6 by norm_num, smul_eq_mul, inv_pow, div_eq_mul_inv]
    ring
  · refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    have huj : DifferentiableAt ℝ (uTilde j) (ε⁻¹ • (ε • y)) := hy.symm ▸ hu j
    rw [coordinateDeriv_singleton_comp_smul ε⁻¹ huj i, hy, smul_eq_mul, div_eq_mul_inv]
    ring

/-- Pointwise $\varepsilon$-rescaled boundary-face inequality: for `0 < ε`, replacing `uTilde j` by
`z ↦ uTilde j (ε⁻¹ • z)` yields nonnegativity of the $\varepsilon$-rescaled operator expression at
every `y ∈ ℝ^d`. -/
theorem nonneg_scaled_offDiagBoundaryExpr {d N : ℕ}
    {A : Matrix (Fin N) (Fin N) ℝ}
    {Γ : Fin d → Matrix (Fin N) (Fin N) ℝ}
    {F : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (hF : ContDiff ℝ 1 F)
    (k : Fin N)
    {ε : ℝ} (hε : 0 < ε)
    {uTilde : Fin N → EuclideanSpace ℝ (Fin d) → ℝ}
    (hu_smooth : ∀ j : Fin N, ContDiff ℝ ∞ (uTilde j))
    (hu_cpt : ∀ j : Fin N, HasCompactSupport (uTilde j))
    (hu_nonneg : ∀ (j : Fin N) (x : EuclideanSpace ℝ (Fin d)), 0 ≤ uTilde j x)
    (h_sc0 : ∀ (u' : Fin N → EuclideanSpace ℝ (Fin d) → ℝ),
      (∀ j, ContDiff ℝ ∞ (u' j)) → (∀ j, HasCompactSupport (u' j)) → (∀ j x, 0 ≤ u' j x) →
      0 ≤ᵐ[volume] offDiagBoundaryExpr A Γ F k u') :
    ∀ y : EuclideanSpace ℝ (Fin d),
      0 ≤ ∑ j ∈ Finset.univ.erase k, (A k j / ε ^ 6) *
            InnerProductSpace.iteratedLaplacian 3 (uTilde j) y +
          ∑ i : Fin d, ∑ j ∈ Finset.univ.erase k, (Γ i k j / ε) *
            TauCeti.coordinateDeriv [i] (uTilde j) y -
          F (boundaryFaceProfile k uTilde y) k := by
  let uScaled : Fin N → EuclideanSpace ℝ (Fin d) → ℝ := fun j z ↦ uTilde j (ε⁻¹ • z)
  have huS_smooth : ∀ j, ContDiff ℝ ∞ (uScaled j) := fun j ↦
    (hu_smooth j).comp (contDiff_id.const_smul ε⁻¹)
  have huS_cpt : ∀ j, HasCompactSupport (uScaled j) := fun j ↦
    (hu_cpt j).comp_smul (inv_ne_zero hε.ne')
  have huS_nn : ∀ j z, 0 ≤ uScaled j z := fun j z ↦ hu_nonneg j (ε⁻¹ • z)
  have h_ae := h_sc0 uScaled huS_smooth huS_cpt huS_nn
  have h_cont : Continuous (offDiagBoundaryExpr A Γ F k uScaled) :=
    continuous_offDiagBoundaryExpr A Γ k
      (fun j ↦ contDiff_infty.mp (huS_smooth j) 6) hF.continuous
  have h_pt := nonneg_of_ae_nonneg_of_continuous h_cont h_ae
  intro y
  have heq := offDiagBoundaryExpr_comp_inv_smul_apply_smul A Γ F k hε.ne'
    (y := y) fun j ↦ (hu_smooth j).differentiable (by simp) y
  exact heq ▸ h_pt (ε • y)

/-- Almost-everywhere $\varepsilon$-rescaled boundary-face inequality for `0 < ε`. -/
theorem ae_nonneg_scaled_offDiagBoundaryExpr {d N : ℕ}
    {A : Matrix (Fin N) (Fin N) ℝ}
    {Γ : Fin d → Matrix (Fin N) (Fin N) ℝ}
    {F : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (hF : ContDiff ℝ 1 F)
    (k : Fin N)
    {ε : ℝ} (hε : 0 < ε)
    {uTilde : Fin N → EuclideanSpace ℝ (Fin d) → ℝ}
    (hu_smooth : ∀ j : Fin N, ContDiff ℝ ∞ (uTilde j))
    (hu_cpt : ∀ j : Fin N, HasCompactSupport (uTilde j))
    (hu_nonneg : ∀ (j : Fin N) (x : EuclideanSpace ℝ (Fin d)), 0 ≤ uTilde j x)
    (h_sc0 : ∀ (u' : Fin N → EuclideanSpace ℝ (Fin d) → ℝ),
      (∀ j, ContDiff ℝ ∞ (u' j)) → (∀ j, HasCompactSupport (u' j)) → (∀ j x, 0 ≤ u' j x) →
      0 ≤ᵐ[volume] offDiagBoundaryExpr A Γ F k u') :
    0 ≤ᵐ[volume] fun y : EuclideanSpace ℝ (Fin d) ↦
      ∑ j ∈ Finset.univ.erase k, (A k j / ε ^ 6) *
          InnerProductSpace.iteratedLaplacian 3 (uTilde j) y +
        ∑ i : Fin d, ∑ j ∈ Finset.univ.erase k, (Γ i k j / ε) *
          TauCeti.coordinateDeriv [i] (uTilde j) y -
        F (boundaryFaceProfile k uTilde y) k :=
  Eventually.of_forall
    (nonneg_scaled_offDiagBoundaryExpr hF k hε hu_smooth hu_cpt hu_nonneg h_sc0)

/-- Once `A` is known to be diagonal, the $\varepsilon$-rescaled boundary-face inequality reduces
to almost-everywhere nonnegativity of the convective-reaction expression. -/
theorem ae_nonneg_convectionBoundaryExpr {d N : ℕ}
    {A : Matrix (Fin N) (Fin N) ℝ}
    {Γ : Fin d → Matrix (Fin N) (Fin N) ℝ}
    {F : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (hA_diag : A.IsDiag)
    (hF : ContDiff ℝ 1 F)
    (k : Fin N)
    {ε : ℝ} (hε : 0 < ε)
    {uTilde : Fin N → EuclideanSpace ℝ (Fin d) → ℝ}
    (hu_smooth : ∀ j : Fin N, ContDiff ℝ ∞ (uTilde j))
    (hu_cpt : ∀ j : Fin N, HasCompactSupport (uTilde j))
    (hu_nonneg : ∀ (j : Fin N) (x : EuclideanSpace ℝ (Fin d)), 0 ≤ uTilde j x)
    (h_sc0 : ∀ (u' : Fin N → EuclideanSpace ℝ (Fin d) → ℝ),
      (∀ j, ContDiff ℝ ∞ (u' j)) → (∀ j, HasCompactSupport (u' j)) → (∀ j x, 0 ≤ u' j x) →
      0 ≤ᵐ[volume] offDiagBoundaryExpr A Γ F k u') :
    0 ≤ᵐ[volume] fun y : EuclideanSpace ℝ (Fin d) ↦
      ∑ i : Fin d, ∑ j ∈ Finset.univ.erase k, (Γ i k j / ε) *
          TauCeti.coordinateDeriv [i] (uTilde j) y -
        F (boundaryFaceProfile k uTilde y) k := by
  filter_upwards [ae_nonneg_scaled_offDiagBoundaryExpr hF k hε hu_smooth hu_cpt hu_nonneg h_sc0]
    with y hy
  have hA0 : (∑ j ∈ Finset.univ.erase k, (A k j / ε ^ 6) *
      InnerProductSpace.iteratedLaplacian 3 (uTilde j) y) = 0 := by
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hkj : k ≠ j := (Finset.ne_of_mem_erase hj).symm
    simp [hA_diag hkj]
  rwa [hA0, zero_add] at hy

end BoundaryFaceInequality

/-!
## 3. Core Asymptotic Scaling Deduction and Main Necessary-Condition Theorems
-/

section MainTheorem

/-- Helper identity `r * Real.sign r = |r|` for all real numbers `r`. -/
private lemma mul_sign_eq_abs (r : ℝ) : r * Real.sign r = |r| := by
  obtain hn | rfl | hp := lt_trichotomy r 0
  · rw [Real.sign_of_neg hn, abs_of_neg hn]
    ring
  · simp
  · rw [Real.sign_of_pos hp, abs_of_pos hp, mul_one]

/-- Step 1 of the asymptotic deduction: the Metzler cubed-Laplacian matrix `A` is diagonal. -/
private lemma isDiag_diffusion_of_forall_offDiagBoundaryExpr_ae_nonneg {d N : ℕ} [NeZero d]
    {A : Matrix (Fin N) (Fin N) ℝ} {Γ : Fin d → Matrix (Fin N) (Fin N) ℝ}
    {F : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (hF : ContDiff ℝ 1 F) (hA : A.IsMetzler)
    (h_sc0 : ∀ (k : Fin N) (uTilde : Fin N → EuclideanSpace ℝ (Fin d) → ℝ),
      (∀ j, ContDiff ℝ ∞ (uTilde j)) → (∀ j, HasCompactSupport (uTilde j)) →
      (∀ j x, 0 ≤ uTilde j x) → 0 ≤ᵐ[volume] offDiagBoundaryExpr A Γ F k uTilde) :
    A.IsDiag := by
  intro k j₀ hkj₀
  obtain ⟨φ, hφ_smooth, hφ_cpt, hφ_nn, _, _, hφ_lap3⟩ := exists_cubedLaplacian_exp_bump d
  let uTilde : Fin N → EuclideanSpace ℝ (Fin d) → ℝ := fun _ ↦ φ
  let α : ℝ := ∑ j ∈ Finset.univ.erase k, A k j * iteratedLaplacian 3 (uTilde j) 0
  let β : ℝ := ∑ i : Fin d, ∑ j ∈ Finset.univ.erase k,
    Γ i k j * TauCeti.coordinateDeriv [i] (uTilde j) 0
  let γ : ℝ := F (boundaryFaceProfile k uTilde 0) k
  have hpoly_nn : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 ≤ α + ε ^ 5 * β - ε ^ 6 * γ := by
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    have hsc := nonneg_scaled_offDiagBoundaryExpr hF k hε
      (uTilde := uTilde) (fun _ ↦ hφ_smooth) (fun _ ↦ hφ_cpt) (fun _ ↦ hφ_nn) (h_sc0 k) 0
    have hmul := mul_nonneg (pow_pos hε 6).le hsc
    have hε_ne : ε ≠ 0 := hε.ne'
    have hrew : ε ^ 6 * (∑ j ∈ Finset.univ.erase k,
          (A k j / ε ^ 6) * iteratedLaplacian 3 (uTilde j) 0 +
        ∑ i : Fin d, ∑ j ∈ Finset.univ.erase k,
          (Γ i k j / ε) * TauCeti.coordinateDeriv [i] (uTilde j) 0 - γ) =
        α + ε ^ 5 * β - ε ^ 6 * γ := by
      simp only [α, β, mul_sub, mul_add, Finset.mul_sum]
      congr 1
      congr 1
      · refine Finset.sum_congr rfl fun j _ ↦ ?_
        field_simp [hε_ne]
      · refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        field_simp [hε_ne]
    rwa [hrew] at hmul
  have hcont_poly : Continuous (fun ε : ℝ ↦ α + ε ^ 5 * β - ε ^ 6 * γ) := by fun_prop
  have hlim_poly : Tendsto (fun ε : ℝ ↦ α + ε ^ 5 * β - ε ^ 6 * γ) (𝓝[>] 0) (𝓝 α) := by
    simpa using (hcont_poly.tendsto 0).mono_left nhdsWithin_le_nhds
  have hα_nn : 0 ≤ α := ge_of_tendsto hlim_poly hpoly_nn
  have hα_eq : α = -((d : ℝ) ^ 3) * ∑ j ∈ Finset.univ.erase k, A k j := by
    simp only [α, uTilde, hφ_lap3, ← Finset.sum_mul]
    ring
  rw [hα_eq] at hα_nn
  have hd3_pos : 0 < (d : ℝ) ^ 3 := pow_pos (Nat.cast_pos.mpr (NeZero.pos d)) 3
  have hsum_nonpos : ∑ j ∈ Finset.univ.erase k, A k j ≤ 0 := by nlinarith
  have hsum_zero : ∑ j ∈ Finset.univ.erase k, A k j = 0 :=
    le_antisymm hsum_nonpos
      (Finset.sum_nonneg fun j hj ↦ hA.offDiag (Finset.ne_of_mem_erase hj).symm)
  have hall_zero := (Finset.sum_eq_zero_iff_of_nonneg
    fun j hj ↦ hA.offDiag (Finset.ne_of_mem_erase hj).symm).mp hsum_zero
  exact hall_zero j₀ (Finset.mem_erase.mpr ⟨hkj₀.symm, Finset.mem_univ j₀⟩)

/-- Step 2 of the asymptotic deduction: once `A` is diagonal, every convection matrix `Γ i₀` is
diagonal. -/
private lemma isDiag_convection_of_forall_offDiagBoundaryExpr_ae_nonneg {d N : ℕ}
    {A : Matrix (Fin N) (Fin N) ℝ} {Γ : Fin d → Matrix (Fin N) (Fin N) ℝ}
    {F : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (hA_diag : A.IsDiag) (hF : ContDiff ℝ 1 F)
    (h_sc0 : ∀ (k : Fin N) (uTilde : Fin N → EuclideanSpace ℝ (Fin d) → ℝ),
      (∀ j, ContDiff ℝ ∞ (uTilde j)) → (∀ j, HasCompactSupport (uTilde j)) →
      (∀ j x, 0 ≤ uTilde j x) → 0 ≤ᵐ[volume] offDiagBoundaryExpr A Γ F k uTilde)
    (i₀ : Fin d) :
    (Γ i₀).IsDiag := by
  intro k j₀ hkj₀
  obtain ⟨ψ, hψ_smooth, hψ_cpt, hψ_nn, _, hψ_deriv⟩ :=
    exists_convection_exp_bump d i₀ (Real.sign (Γ i₀ k j₀))
  obtain ⟨χ, hχ_smooth, hχ_cpt, hχ_nn, _, hχ_deriv, _⟩ := exists_plateau_bump d
  let uTilde : Fin N → EuclideanSpace ℝ (Fin d) → ℝ := fun j ↦ if j = j₀ then ψ else χ
  have hu_smooth : ∀ j, ContDiff ℝ ∞ (uTilde j) := fun j ↦ by
    by_cases hj : j = j₀ <;> simp [uTilde, hj, hψ_smooth, hχ_smooth]
  have hu_cpt : ∀ j, HasCompactSupport (uTilde j) := fun j ↦ by
    by_cases hj : j = j₀ <;> simp [uTilde, hj, hψ_cpt, hχ_cpt]
  have hu_nn : ∀ j x, 0 ≤ uTilde j x := fun j x ↦ by
    by_cases hj : j = j₀ <;> simp [uTilde, hj, hψ_nn x, hχ_nn x]
  let β : ℝ := ∑ i : Fin d, ∑ j ∈ Finset.univ.erase k,
    Γ i k j * TauCeti.coordinateDeriv [i] (uTilde j) 0
  let γ : ℝ := F (boundaryFaceProfile k uTilde 0) k
  have hlin_nn : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 ≤ β - ε * γ := by
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    have hsc0 := nonneg_scaled_offDiagBoundaryExpr hF k hε hu_smooth hu_cpt hu_nn (h_sc0 k) 0
    have hA0 : (∑ j ∈ Finset.univ.erase k, (A k j / ε ^ 6) *
        iteratedLaplacian 3 (uTilde j) 0) = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      simp [hA_diag (Finset.ne_of_mem_erase hj).symm]
    rw [hA0, zero_add] at hsc0
    have hmul := mul_nonneg hε.le hsc0
    have hε_ne : ε ≠ 0 := hε.ne'
    have hrew : ε * (∑ i : Fin d, ∑ j ∈ Finset.univ.erase k,
          (Γ i k j / ε) * TauCeti.coordinateDeriv [i] (uTilde j) 0 - γ) =
        β - ε * γ := by
      simp only [β, mul_sub, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      field_simp [hε_ne]
    rwa [hrew] at hmul
  have hcont_lin : Continuous (fun ε : ℝ ↦ β - ε * γ) := by fun_prop
  have hlim_lin : Tendsto (fun ε : ℝ ↦ β - ε * γ) (𝓝[>] 0) (𝓝 β) := by
    simpa using (hcont_lin.tendsto 0).mono_left nhdsWithin_le_nhds
  have hβ_nn : 0 ≤ β := ge_of_tendsto hlim_lin hlin_nn
  have hj₀_mem : j₀ ∈ Finset.univ.erase k :=
    Finset.mem_erase.mpr ⟨hkj₀.symm, Finset.mem_univ j₀⟩
  have hβ_eq : β = -|Γ i₀ k j₀| := by
    simp only [β]
    rw [Finset.sum_eq_single i₀]
    · rw [Finset.sum_eq_single j₀]
      · simp only [uTilde, ↓reduceIte, hψ_deriv i₀, mul_neg, mul_sign_eq_abs]
      · intro j _ hjj₀
        simp [uTilde, hjj₀, hχ_deriv i₀]
      · intro hj₀_not
        exact (hj₀_not hj₀_mem).elim
    · intro i _ hii₀
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      by_cases hjj₀ : j = j₀
      · simp [uTilde, hjj₀, hψ_deriv i, hii₀]
      · simp [uTilde, hjj₀, hχ_deriv i]
    · intro hi₀_not
      exact (hi₀_not (Finset.mem_univ i₀)).elim
  rw [hβ_eq] at hβ_nn
  exact abs_nonpos_iff.mp (neg_nonneg.mp hβ_nn)

/-- Step 3 of the asymptotic deduction: once `A` and all `Γ i` are diagonal, `F` is
quasi-nonpositive. -/
private lemma isQuasiNonpos_of_isDiag_of_forall_offDiagBoundaryExpr_ae_nonneg {d N : ℕ}
    {A : Matrix (Fin N) (Fin N) ℝ} {Γ : Fin d → Matrix (Fin N) (Fin N) ℝ}
    {F : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (hA_diag : A.IsDiag) (hΓ_diag : ∀ i : Fin d, (Γ i).IsDiag) (hF : ContDiff ℝ 1 F)
    (h_sc0 : ∀ (k : Fin N) (uTilde : Fin N → EuclideanSpace ℝ (Fin d) → ℝ),
      (∀ j, ContDiff ℝ ∞ (uTilde j)) → (∀ j, HasCompactSupport (uTilde j)) →
      (∀ j x, 0 ≤ uTilde j x) → 0 ≤ᵐ[volume] offDiagBoundaryExpr A Γ F k uTilde) :
    IsQuasiNonpos F := by
  rw [isQuasiNonpos_iff]
  intro k s hs hsk
  obtain ⟨χ, hχ_smooth, hχ_cpt, hχ_nn, hχ0, _, _⟩ := exists_plateau_bump d
  let uTilde : Fin N → EuclideanSpace ℝ (Fin d) → ℝ := fun j x ↦ s j * χ x
  have hu_smooth : ∀ j, ContDiff ℝ ∞ (uTilde j) := fun _ ↦ contDiff_const.mul hχ_smooth
  have hu_cpt : ∀ j, HasCompactSupport (uTilde j) := fun _ ↦ hχ_cpt.mul_left
  have hu_nn : ∀ j x, 0 ≤ uTilde j x := fun j x ↦ by
    by_cases hjk : j = k
    · simp [uTilde, hjk, hsk]
    · exact mul_nonneg (hs j hjk) (hχ_nn x)
  have h_ae := h_sc0 k uTilde hu_smooth hu_cpt hu_nn
  have h_cont := continuous_offDiagBoundaryExpr A Γ k
    (fun j ↦ contDiff_infty.mp (hu_smooth j) 6) hF.continuous
  have h0 := nonneg_of_ae_nonneg_of_continuous h_cont h_ae 0
  rw [offDiagBoundaryExpr_apply] at h0
  have hA0 : (∑ j ∈ Finset.univ.erase k, A k j * iteratedLaplacian 3 (uTilde j) 0) = 0 := by
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    simp [hA_diag (Finset.ne_of_mem_erase hj).symm]
  have hΓ0 : (∑ i : Fin d, ∑ j ∈ Finset.univ.erase k,
      Γ i k j * TauCeti.coordinateDeriv [i] (uTilde j) 0) = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j hj ↦ ?_
    simp [hΓ_diag i (Finset.ne_of_mem_erase hj).symm]
  have hbf0 : boundaryFaceProfile k uTilde 0 = s := by
    ext j
    by_cases hjk : j = k
    · subst hjk
      simpa using hsk.symm
    · simp [uTilde, hjk, hχ0]
  rw [hA0, hΓ0, hbf0] at h0
  linarith

/-- Core asymptotic scaling and bump-localization engine: if $d \ne 0$, $F \in C^1$, $A$ is
Metzler, and `0 ≤ᵐ[volume] offDiagBoundaryExpr A Γ F k uTilde` holds for every coordinate `k` and
every smooth compactly supported nonnegative family `uTilde`, then `A` is diagonal, every `Γ i` is
diagonal, and `F` is quasi-nonpositive. -/
theorem isDiag_and_isQuasiNonpos_of_forall_offDiagBoundaryExpr_ae_nonneg {d N : ℕ} [NeZero d]
    {A : Matrix (Fin N) (Fin N) ℝ}
    {Γ : Fin d → Matrix (Fin N) (Fin N) ℝ}
    {F : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (hF : ContDiff ℝ 1 F)
    (hA : A.IsMetzler)
    (h_sc0 : ∀ (k : Fin N) (uTilde : Fin N → EuclideanSpace ℝ (Fin d) → ℝ),
      (∀ j, ContDiff ℝ ∞ (uTilde j)) →
      (∀ j, HasCompactSupport (uTilde j)) →
      (∀ j x, 0 ≤ uTilde j x) →
      0 ≤ᵐ[volume] offDiagBoundaryExpr A Γ F k uTilde) :
    A.IsDiag ∧ (∀ i : Fin d, (Γ i).IsDiag) ∧ IsQuasiNonpos F := by
  have hA_diag := isDiag_diffusion_of_forall_offDiagBoundaryExpr_ae_nonneg hF hA h_sc0
  have hΓ_diag := isDiag_convection_of_forall_offDiagBoundaryExpr_ae_nonneg hA_diag hF h_sc0
  exact ⟨hA_diag, hΓ_diag,
    isQuasiNonpos_of_isDiag_of_forall_offDiagBoundaryExpr_ae_nonneg hA_diag hΓ_diag hF h_sc0⟩

/-- **Necessary condition for nonnegativity preservation ($L^2$ solutions, $C_c^\infty$ initial
data).** In dimension $d \ne 0$, let $F \in C^1(\mathbb{R}^N, \mathbb{R}^N)$ and let $A$ be Metzler.
If every smooth compactly supported componentwise nonnegative initial profile $u_0$ admits an $L^2$
cubed-Laplacian solution remaining almost-everywhere componentwise nonnegative on $[0, \infty)$,
then $A$ and all $\Gamma^i$ are diagonal and $F$ is quasi-nonpositive. -/
theorem nonnegativity_preservation_necessary_l2 {d N : ℕ} [NeZero d]
    {A : Matrix (Fin N) (Fin N) ℝ} {Γ : Fin d → Matrix (Fin N) (Fin N) ℝ}
    {F : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (hF : ContDiff ℝ 1 F) (hA : A.IsMetzler)
    (h_pres : ∀ u₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin N),
      ContDiff ℝ ∞ u₀ → HasCompactSupport u₀ → (∀ x k, 0 ≤ u₀ x k) →
      ∃ u, IsL2CubedLaplacianSolution A Γ F u₀ u ∧
        ∀ t ∈ Set.Ici (0 : ℝ), ∀ᵐ x ∂volume, ∀ k : Fin N, 0 ≤ u t x k) :
    A.IsDiag ∧ (∀ i : Fin d, (Γ i).IsDiag) ∧ IsQuasiNonpos F :=
  isDiag_and_isQuasiNonpos_of_forall_offDiagBoundaryExpr_ae_nonneg hF hA
    fun k _ hu_smooth hu_cpt hu_nn ↦
      ae_nonneg_offDiagBoundaryExpr_of_l2 hF k hu_smooth
        (h_pres _ (contDiff_boundaryFaceProfile k hu_smooth)
          (hasCompactSupport_boundaryFaceProfile k hu_cpt)
          (nonneg_boundaryFaceProfile k hu_nn))

/-- Compact support is preserved under iterated coordinate differentiation. -/
private lemma hasCompactSupport_coordinateDeriv_of_hasCompactSupport {d : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u₀ : EuclideanSpace ℝ (Fin d) → E} (hsupp : HasCompactSupport u₀) (l : List (Fin d)) :
    HasCompactSupport (TauCeti.coordinateDeriv l u₀) := by
  refine HasCompactSupport.of_support_subset_isCompact hsupp fun x hx ↦ ?_
  by_contra hnot
  have hev : u₀ =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp hnot
  exact hx (by simpa using (hev.coordinateDeriv l).eq_of_nhds)

/-- **Necessary condition for nonnegativity preservation ($L^2$ solutions, $C^6 \cap H^6$ initial
data).** Specialization of `Papers.«arxiv-2509.19520».nonnegativity_preservation_necessary_l2` when
nonnegativity
preservation is assumed for componentwise nonnegative $C^6$ initial profiles whose coordinate
partial derivatives of order at most $6$ belong to $L^2(\mathbb{R}^d, \mathbb{R}^N)$. -/
theorem nonnegativity_preservation_necessary_of_contDiff_memLp_l2 {d N : ℕ} [NeZero d]
    {A : Matrix (Fin N) (Fin N) ℝ} {Γ : Fin d → Matrix (Fin N) (Fin N) ℝ}
    {F : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (hF : ContDiff ℝ 1 F) (hA : A.IsMetzler)
    (h_pres : ∀ u₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin N),
      ContDiff ℝ 6 u₀ →
      (∀ l : List (Fin d), l.length ≤ 6 → MemLp (TauCeti.coordinateDeriv l u₀) 2 volume) →
      (∀ x k, 0 ≤ u₀ x k) →
      ∃ u, IsL2CubedLaplacianSolution A Γ F u₀ u ∧
        ∀ t ∈ Set.Ici (0 : ℝ), ∀ᵐ x ∂volume, ∀ k : Fin N, 0 ≤ u t x k) :
    A.IsDiag ∧ (∀ i : Fin d, (Γ i).IsDiag) ∧ IsQuasiNonpos F :=
  nonnegativity_preservation_necessary_l2 hF hA fun u₀ hu₀ hsupp hnn ↦
    h_pres u₀ (contDiff_infty.mp hu₀ 6)
      (fun l _ ↦ (hu₀.coordinateDeriv l).continuous.memLp_of_hasCompactSupport
        (hasCompactSupport_coordinateDeriv_of_hasCompactSupport hsupp l)) hnn

/-- **Necessary condition for nonnegativity preservation (classical solutions, $C_c^\infty$ initial
data).** In dimension $d \ne 0$, let $F \in C^1(\mathbb{R}^N, \mathbb{R}^N)$ and let $A$ be Metzler.
If every smooth compactly supported componentwise nonnegative initial profile $u_0$ admits a
pointwise-nonnegative classical cubed-Laplacian solution on $[0, \infty)$, then $A$ and all
$\Gamma^i$ are diagonal and $F$ is quasi-nonpositive. -/
theorem nonnegativity_preservation_necessary_classical {d N : ℕ} [NeZero d]
    {A : Matrix (Fin N) (Fin N) ℝ} {Γ : Fin d → Matrix (Fin N) (Fin N) ℝ}
    {F : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (hF : ContDiff ℝ 1 F) (hA : A.IsMetzler)
    (h_pres : ∀ u₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin N),
      ContDiff ℝ ∞ u₀ → HasCompactSupport u₀ → (∀ x k, 0 ≤ u₀ x k) →
      ∃ u, IsClassicalCubedLaplacianSolution A Γ F u₀ u ∧
        ∀ t ∈ Set.Ici (0 : ℝ), ∀ x k, 0 ≤ u t x k) :
    A.IsDiag ∧ (∀ i : Fin d, (Γ i).IsDiag) ∧ IsQuasiNonpos F :=
  isDiag_and_isQuasiNonpos_of_forall_offDiagBoundaryExpr_ae_nonneg hF hA
    fun k _ hu_smooth hu_cpt hu_nn ↦
      ae_nonneg_offDiagBoundaryExpr_of_classical k hu_smooth
        (h_pres _ (contDiff_boundaryFaceProfile k hu_smooth)
          (hasCompactSupport_boundaryFaceProfile k hu_cpt)
          (nonneg_boundaryFaceProfile k hu_nn))

/-- **Necessary condition for nonnegativity preservation (classical solutions, $C^6 \cap L^2$
initial data).** Specialization of
`Papers.«arxiv-2509.19520».nonnegativity_preservation_necessary_classical` when
classical nonnegativity preservation is assumed for componentwise nonnegative $C^6$ initial
profiles in $L^2(\mathbb{R}^d, \mathbb{R}^N)$. -/
theorem nonnegativity_preservation_necessary_of_contDiff_memLp_classical {d N : ℕ} [NeZero d]
    {A : Matrix (Fin N) (Fin N) ℝ} {Γ : Fin d → Matrix (Fin N) (Fin N) ℝ}
    {F : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (hF : ContDiff ℝ 1 F) (hA : A.IsMetzler)
    (h_pres : ∀ u₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin N),
      ContDiff ℝ 6 u₀ → MemLp u₀ 2 volume → (∀ x k, 0 ≤ u₀ x k) →
      ∃ u, IsClassicalCubedLaplacianSolution A Γ F u₀ u ∧
        ∀ t ∈ Set.Ici (0 : ℝ), ∀ x k, 0 ≤ u t x k) :
    A.IsDiag ∧ (∀ i : Fin d, (Γ i).IsDiag) ∧ IsQuasiNonpos F :=
  nonnegativity_preservation_necessary_classical hF hA fun u₀ hu₀ hsupp hnn ↦
    h_pres u₀ (contDiff_infty.mp hu₀ 6)
      (hu₀.continuous.memLp_of_hasCompactSupport hsupp) hnn

end MainTheorem

end Papers.arxiv_2509_19520
