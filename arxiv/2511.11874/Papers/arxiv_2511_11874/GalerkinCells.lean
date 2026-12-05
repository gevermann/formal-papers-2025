module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammed Al-Kobaisi, Dmitry Ammosov,
   Yalchin Efendiev, Wing Tat Leung, Buzheng Shan, "Dynamic nonlinear multicontinuum
   homogenization of systems with intrinsically evolving microstructure", arXiv:2511.11874,
   https://arxiv.org/abs/2511.11874. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_11874.Continua
public import Mathlib.Analysis.Distribution.TestFunction
public import Mathlib.Topology.Sets.Opens
public import TauCeti.Analysis.Calculus.Gradient
public import TauCeti.Analysis.Sobolev.WeakDeriv.Divergence

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Galerkin Oversampled Cell Problems and Macroscopic Pressure Equations

This module formalizes under standard Lean axioms the Galerkin multicontinuum homogenization
construction of `arXiv:2511.11874`:

1. **Continuum and geometric centroids**: `continuumCentroid` ($\tilde{x}_{m,j}$) and
   `cellCentroid`, their exact defining zero-moment characterizations and uniqueness, and exact
   midpoint formulas on 2D `planarRect` boxes.
2. **Full and simplified Galerkin multicontinuum expansions**:
   `galerkinPressureExpansionFull`, `galerkinPressureExpansionSimpl`, and `galerkinTestExpansion`,
   together with exact reduction identities.
3. **Oversampled RVE cell problems and variational properties**: solution predicates for average,
   gradient, concentration-coupled, and anisotropic/multiplier cell problems
   (`IsGalerkinAvgCellSolutionOn`, `IsGalerkinGradCellSolutionOn`,
   `IsGalerkinConcCoupledCellSolutionOn`, `IsGalerkinConcGradCellSolutionOn`,
   `IsAnisotropicGradCellSolutionOn`, `IsAvgMultiplierCellSolutionOn`), multiplier rescaling
   equivalence, constrained Dirichlet-energy orthogonality, Pythagorean decompositions, energy
   optimality, multiplier symmetry/positivity, partition-of-unity sum constraints, and Neumann
   multiplier zero-sum laws.
4. **Fine-scale variational pressure formulation and RVE quadrature**: derivation of the weak
   variational Darcy formulation from `IsPrimalDarcyFlowOn` via `TauCeti.HasWeakFDerivOn`, and
   exact coarse-block RVE partition sum identities.

## Main declarations

* `Papers.arxiv_2511_11874.continuumCentroid`, `Papers.arxiv_2511_11874.cellCentroid`,
  `Papers.arxiv_2511_11874.setIntegral_planarRect_sep`,
  `Papers.arxiv_2511_11874.cellCentroid_planarRect_zero`,
  `Papers.arxiv_2511_11874.cellCentroid_planarRect_one`.
* `Papers.arxiv_2511_11874.galerkinPressureExpansionFull`,
  `Papers.arxiv_2511_11874.galerkinPressureExpansionSimpl`,
  `Papers.arxiv_2511_11874.galerkinTestExpansion`.
* `Papers.arxiv_2511_11874.IsGalerkinAvgCellSolutionOn`,
  `Papers.arxiv_2511_11874.IsGalerkinGradCellSolutionOn`,
  `Papers.arxiv_2511_11874.IsGalerkinConcCoupledCellSolutionOn`,
  `Papers.arxiv_2511_11874.IsGalerkinConcGradCellSolutionOn`,
  `Papers.arxiv_2511_11874.IsAnisotropicGradCellSolutionOn`,
  `Papers.arxiv_2511_11874.IsAvgMultiplierCellSolutionOn`,
  `Papers.arxiv_2511_11874.isGalerkinAvgCellSolutionOn_dirichlet_pythagorean`,
  `Papers.arxiv_2511_11874.isGalerkinGradCellSolutionOn_dirichlet_pythagorean`,
  `Papers.arxiv_2511_11874.sum_beta_eq_integral_inner_of_isGalerkinAvgCellSolutionOn`,
  `Papers.arxiv_2511_11874.sum_beta_eq_zero_of_isGalerkinAvgCellSolutionOn`,
  `Papers.arxiv_2511_11874.sum_betaGrad_eq_zero_of_isGalerkinGradCellSolutionOn`.
* `Papers.arxiv_2511_11874.isPrimalDarcyFlowOn_weak_variational`,
  `Papers.arxiv_2511_11874.sum_rve_ratio_mul_integral_eq_integral`.

## Source correspondence

* `paper6.tex`, lines 293, 1089:
  `continuumCentroid`, `cellCentroid`, zero-moment characterizations, and `planarRect` midpoints.
* `paper6.tex`, lines 179–185, 279–283, 352–357, and 377:
  `galerkinPressureExpansionFull`, `galerkinPressureExpansionSimpl`, `galerkinTestExpansion`.
* `paper6.tex`, lines 289–295,
  299–305, 309–320, and 1083–1098:
  cell problem predicates and variational energy/orthogonality/symmetry/zero-sum theorems.
* `paper6.tex`, lines 361–375:
  `isPrimalDarcyFlowOn_weak_variational`, `sum_rve_ratio_mul_integral_eq_integral`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2511_11874

open Function InnerProductSpace MeasureTheory Set TopologicalSpace
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace Topology

/-! ### Continuum and geometric centroids -/

section Centroids

variable {d N : ℕ}

/-- Continuum-weighted coordinate centroid
$\tilde{x}_{m,j} = (\int_{R_\omega} x_m \psi_j(c(x))\,dx) / (\int_{R_\omega} \psi_j(c(x))\,dx)$. -/
def continuumCentroid (I : Fin N → Set ℝ) (R_ω : Set (EuclideanSpace ℝ (Fin d)))
    (c : EuclideanSpace ℝ (Fin d) → ℝ) (j : Fin N) (m : Fin d) : ℝ :=
  (∫ x in R_ω, x m * continuumIndicator I j (c x)) / continuumVolume I R_ω c j

/-- Pointwise evaluation formula for `continuumCentroid`. -/
@[simp, grind =]
theorem continuumCentroid_apply (I : Fin N → Set ℝ) (R_ω : Set (EuclideanSpace ℝ (Fin d)))
    (c : EuclideanSpace ℝ (Fin d) → ℝ) (j : Fin N) (m : Fin d) :
    continuumCentroid I R_ω c j m =
      (∫ x in R_ω, x m * continuumIndicator I j (c x)) / continuumVolume I R_ω c j := rfl

/-- Definitional alias for `continuumCentroid_apply`. -/
alias continuumCentroid_def := continuumCentroid_apply

/-- Geometric coordinate centroid $|K|^{-1} \int_K x_m\,dx$ of a set $K \subseteq \mathbb{R}^d$. -/
def cellCentroid (K : Set (EuclideanSpace ℝ (Fin d))) (m : Fin d) : ℝ :=
  (∫ x in K, x m) / volume.real K

/-- Pointwise evaluation formula for `cellCentroid`. -/
@[simp, grind =]
theorem cellCentroid_apply (K : Set (EuclideanSpace ℝ (Fin d))) (m : Fin d) :
    cellCentroid K m = (∫ x in K, x m) / volume.real K := rfl

/-- Definitional alias for `cellCentroid_apply`. -/
alias cellCentroid_def := cellCentroid_apply

/-- First-moment equation with arbitrary shift $\tilde{x}$ on continuum $j$ inside $R_\omega$. -/
private lemma integral_sub_mul_continuumIndicator_eq {I : Fin N → Set ℝ}
    {R_ω : Set (EuclideanSpace ℝ (Fin d))} {c : EuclideanSpace ℝ (Fin d) → ℝ}
    {j : Fin N} {m : Fin d}
    (hx_int : IntegrableOn (fun x ↦ x m * continuumIndicator I j (c x)) R_ω)
    (h1_int : IntegrableOn (fun x ↦ continuumIndicator I j (c x)) R_ω) (x_tilde : ℝ) :
    (∫ x in R_ω, (x m - x_tilde) * continuumIndicator I j (c x)) =
      (∫ x in R_ω, x m * continuumIndicator I j (c x)) -
        x_tilde * continuumVolume I R_ω c j := by
  have hfun : (fun x : EuclideanSpace ℝ (Fin d) ↦
      (x m - x_tilde) * continuumIndicator I j (c x)) =
      fun x ↦ x m * continuumIndicator I j (c x) -
        x_tilde * continuumIndicator I j (c x) := by
    ext x; ring
  rw [hfun, MeasureTheory.integral_sub hx_int (h1_int.const_mul x_tilde),
    MeasureTheory.integral_const_mul, continuumVolume_def]

/-- **Defining zero-moment identity for `continuumCentroid`.** When continuum $j$ has positive
volume in $R_\omega$ and both $x_m \psi_j(c)$ and $\psi_j(c)$ are integrable on $R_\omega$,
$\int_{R_\omega} (x_m - \tilde{x}_{m,j}) \psi_j(c(x))\,dx = 0$. -/
theorem integral_sub_continuumCentroid_mul_indicator_eq_zero {I : Fin N → Set ℝ}
    {R_ω : Set (EuclideanSpace ℝ (Fin d))} {c : EuclideanSpace ℝ (Fin d) → ℝ}
    {j : Fin N} {m : Fin d}
    (hvol : 0 < continuumVolume I R_ω c j)
    (hx_int : IntegrableOn (fun x ↦ x m * continuumIndicator I j (c x)) R_ω)
    (h1_int : IntegrableOn (fun x ↦ continuumIndicator I j (c x)) R_ω) :
    ∫ x in R_ω, (x m - continuumCentroid I R_ω c j m) * continuumIndicator I j (c x) = 0 := by
  rw [integral_sub_mul_continuumIndicator_eq hx_int h1_int, continuumCentroid_def,
    div_mul_cancel₀ _ hvol.ne', sub_self]

/-- **Uniqueness of `continuumCentroid`.** Under positive continuum volume and integrability, a real
number $\tilde{x}$ annihilates $\int_{R_\omega} (x_m - \tilde{x}) \psi_j(c(x))\,dx$ if and only
if $\tilde{x} = \mathrm{continuumCentroid}\;I\;R_\omega\;c\;j\;m$. -/
theorem integral_sub_mul_indicator_eq_zero_iff {I : Fin N → Set ℝ}
    {R_ω : Set (EuclideanSpace ℝ (Fin d))} {c : EuclideanSpace ℝ (Fin d) → ℝ}
    {j : Fin N} {m : Fin d}
    (hvol : 0 < continuumVolume I R_ω c j)
    (hx_int : IntegrableOn (fun x ↦ x m * continuumIndicator I j (c x)) R_ω)
    (h1_int : IntegrableOn (fun x ↦ continuumIndicator I j (c x)) R_ω) (x_tilde : ℝ) :
    (∫ x in R_ω, (x m - x_tilde) * continuumIndicator I j (c x)) = 0 ↔
      x_tilde = continuumCentroid I R_ω c j m := by
  rw [integral_sub_mul_continuumIndicator_eq hx_int h1_int, sub_eq_zero,
    continuumCentroid_def, eq_div_iff hvol.ne', eq_comm]

/-- **Defining zero-moment identity for `cellCentroid`.** When $0 < |K| < \infty$ and
$x \mapsto x_m$ is integrable on $K$, $\int_K (x_m - \bar{x}_m)\,dx = 0$. -/
theorem integral_sub_cellCentroid_eq_zero {K : Set (EuclideanSpace ℝ (Fin d))} {m : Fin d}
    (hvol_pos : 0 < volume.real K)
    (hx_int : IntegrableOn (fun x : EuclideanSpace ℝ (Fin d) ↦ x m) K) :
    ∫ x in K, (x m - cellCentroid K m) = 0 := by
  have hK_ne : volume K ≠ ⊤ := fun htop ↦ by
    have : volume.real K = 0 := by simp [Measure.real, htop]
    linarith
  have h1_int : IntegrableOn (fun _ : EuclideanSpace ℝ (Fin d) ↦ (1 : ℝ)) K :=
    integrableOn_const hK_ne
  have hsub_eq : (fun x : EuclideanSpace ℝ (Fin d) ↦ x m - cellCentroid K m) =
      fun x ↦ x m - cellCentroid K m • (1 : ℝ) := by
    ext; simp
  have h1_mul : IntegrableOn (fun _ : EuclideanSpace ℝ (Fin d) ↦ cellCentroid K m • (1 : ℝ)) K :=
    h1_int.smul (cellCentroid K m)
  rw [hsub_eq, MeasureTheory.integral_sub hx_int h1_mul]
  simp only [smul_eq_mul, mul_one, MeasureTheory.setIntegral_const, smul_eq_mul]
  rw [mul_comm (volume.real K), cellCentroid_def, div_mul_cancel₀ _ hvol_pos.ne', sub_self]

/-- **Uniqueness of `cellCentroid`.** When $0 < |K| < \infty$ and $x \mapsto x_m$ is integrable on
$K$, $\int_K (x_m - \tilde{x})\,dx = 0$ if and only if $\tilde{x} = \mathrm{cellCentroid}\;K\;m$. -/
theorem integral_sub_cellCentroid_eq_zero_iff {K : Set (EuclideanSpace ℝ (Fin d))} {m : Fin d}
    (hvol_pos : 0 < volume.real K)
    (hx_int : IntegrableOn (fun x : EuclideanSpace ℝ (Fin d) ↦ x m) K) (x_tilde : ℝ) :
    (∫ x in K, (x m - x_tilde)) = 0 ↔ x_tilde = cellCentroid K m := by
  have hK_ne : volume K ≠ ⊤ := fun htop ↦ by
    have : volume.real K = 0 := by simp [Measure.real, htop]
    linarith
  have h1_int : IntegrableOn (fun _ : EuclideanSpace ℝ (Fin d) ↦ (1 : ℝ)) K :=
    integrableOn_const hK_ne
  have hsub_eq : (fun x : EuclideanSpace ℝ (Fin d) ↦ x m - x_tilde) =
      fun x ↦ x m - x_tilde • (1 : ℝ) := by
    ext; simp
  have h1_mul : IntegrableOn (fun _ : EuclideanSpace ℝ (Fin d) ↦ x_tilde • (1 : ℝ)) K :=
    h1_int.smul x_tilde
  rw [hsub_eq, MeasureTheory.integral_sub hx_int h1_mul]
  simp only [smul_eq_mul, mul_one, MeasureTheory.setIntegral_const]
  rw [sub_eq_zero, cellCentroid_def, eq_div_iff hvol_pos.ne', eq_comm, mul_comm]

/-- Separable coordinate-function integral factorization over `planarRect a₀ b₀ a₁ b₁`. -/
theorem setIntegral_planarRect_sep {a₀ b₀ a₁ b₁ : ℝ} (h₀ : a₀ ≤ b₀) (h₁ : a₁ ≤ b₁)
    (f₀ f₁ : ℝ → ℝ) :
    (∫ x in planarRect a₀ b₀ a₁ b₁, f₀ (x 0) * f₁ (x 1)) =
      (∫ t in a₀..b₀, f₀ t) * (∫ s in a₁..b₁, f₁ s) := by
  let e : (Fin 2 → ℝ) ≃ᵐ ℝ × ℝ := MeasurableEquiv.finTwoArrow
  have hpres : MeasurePreserving (fun x : EuclideanSpace ℝ (Fin 2) ↦ e (WithLp.ofLp x))
      volume volume :=
    (volume_preserving_finTwoArrow ℝ).comp (PiLp.volume_preserving_ofLp (Fin 2))
  have hemb : MeasurableEmbedding (fun x : EuclideanSpace ℝ (Fin 2) ↦ e (WithLp.ofLp x)) :=
    e.measurableEmbedding.comp (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.measurableEmbedding
  have hpre : planarRect a₀ b₀ a₁ b₁ =
      (fun x : EuclideanSpace ℝ (Fin 2) ↦ e (WithLp.ofLp x)) ⁻¹'
        (Set.Icc a₀ b₀ ×ˢ Set.Icc a₁ b₁) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_prod, Set.mem_Icc, e, MeasurableEquiv.finTwoArrow_apply,
      planarRect_def, Set.mem_ofPred_eq]
  have hfun : (fun x : EuclideanSpace ℝ (Fin 2) ↦ f₀ (x 0) * f₁ (x 1)) =
      fun x ↦ (fun z : ℝ × ℝ ↦ f₀ z.1 * f₁ z.2) (e (WithLp.ofLp x)) := rfl
  rw [hpre, hfun, hpres.setIntegral_preimage_emb hemb (fun z : ℝ × ℝ ↦ f₀ z.1 * f₁ z.2)
    (Set.Icc a₀ b₀ ×ˢ Set.Icc a₁ b₁), Measure.volume_eq_prod,
    MeasureTheory.setIntegral_prod_mul f₀ f₁ (Set.Icc a₀ b₀) (Set.Icc a₁ b₁),
    integral_Icc_eq_integral_Ioc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le h₀, ← intervalIntegral.integral_of_le h₁]

/-- Exact $0$-th coordinate integral $\int_{[a_0, b_0] \times [a_1, b_1]} x_0\,dx =
\frac{1}{2}(b_0^2 - a_0^2)(b_1 - a_1)$. -/
theorem setIntegral_coord_zero_planarRect {a₀ b₀ a₁ b₁ : ℝ} (h₀ : a₀ ≤ b₀) (h₁ : a₁ ≤ b₁) :
    (∫ x in planarRect a₀ b₀ a₁ b₁, x 0) = ((b₀ ^ 2 - a₀ ^ 2) / 2) * (b₁ - a₁) := by
  have hmul : (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) =
      fun x ↦ (fun t : ℝ ↦ t) (x 0) * (fun _ : ℝ ↦ (1 : ℝ)) (x 1) := by
    ext x; simp
  have hint_id : (∫ t in a₀..b₀, t) = (b₀ ^ 2 - a₀ ^ 2) / 2 := by
    have hd : ∀ t ∈ Set.uIcc a₀ b₀, HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2) t t := fun t _ ↦ by
      simpa using ((hasDerivAt_pow 2 t).div_const 2).congr_deriv (by ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (continuous_id.intervalIntegrable _ _)]
    ring
  rw [hmul, setIntegral_planarRect_sep h₀ h₁ (fun t ↦ t) (fun _ ↦ 1), hint_id,
    intervalIntegral.integral_const, smul_eq_mul, mul_one]

/-- Exact $1$-st coordinate integral $\int_{[a_0, b_0] \times [a_1, b_1]} x_1\,dx =
(b_0 - a_0) \cdot \frac{1}{2}(b_1^2 - a_1^2)$. -/
theorem setIntegral_coord_one_planarRect {a₀ b₀ a₁ b₁ : ℝ} (h₀ : a₀ ≤ b₀) (h₁ : a₁ ≤ b₁) :
    (∫ x in planarRect a₀ b₀ a₁ b₁, x 1) = (b₀ - a₀) * ((b₁ ^ 2 - a₁ ^ 2) / 2) := by
  have hmul : (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) =
      fun x ↦ (fun _ : ℝ ↦ (1 : ℝ)) (x 0) * (fun s : ℝ ↦ s) (x 1) := by
    ext x; simp
  have hint_id : (∫ s in a₁..b₁, s) = (b₁ ^ 2 - a₁ ^ 2) / 2 := by
    have hd : ∀ t ∈ Set.uIcc a₁ b₁, HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2) t t := fun t _ ↦ by
      simpa using ((hasDerivAt_pow 2 t).div_const 2).congr_deriv (by ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (continuous_id.intervalIntegrable _ _)]
    ring
  rw [hmul, setIntegral_planarRect_sep h₀ h₁ (fun _ ↦ 1) (fun s ↦ s),
    intervalIntegral.integral_const, hint_id, smul_eq_mul, mul_one]

/-- **Exact $x_0$-centroid of a planar rectangle.** For $a_0 < b_0$ and $a_1 < b_1$,
$\mathrm{cellCentroid}\;([a_0, b_0] \times [a_1, b_1])\;0 = (a_0 + b_0) / 2$. -/
theorem cellCentroid_planarRect_zero {a₀ b₀ a₁ b₁ : ℝ} (h₀ : a₀ < b₀) (h₁ : a₁ < b₁) :
    cellCentroid (planarRect a₀ b₀ a₁ b₁) 0 = (a₀ + b₀) / 2 := by
  rw [cellCentroid_def, setIntegral_coord_zero_planarRect h₀.le h₁.le,
    volume_real_planarRect h₀.le h₁.le]
  have hb₀ : b₀ - a₀ ≠ 0 := sub_ne_zero.mpr h₀.ne'
  have hb₁ : b₁ - a₁ ≠ 0 := sub_ne_zero.mpr h₁.ne'
  field_simp [hb₀, hb₁]
  ring

/-- **Exact $x_1$-centroid of a planar rectangle.** For $a_0 < b_0$ and $a_1 < b_1$,
$\mathrm{cellCentroid}\;([a_0, b_0] \times [a_1, b_1])\;1 = (a_1 + b_1) / 2$. -/
theorem cellCentroid_planarRect_one {a₀ b₀ a₁ b₁ : ℝ} (h₀ : a₀ < b₀) (h₁ : a₁ < b₁) :
    cellCentroid (planarRect a₀ b₀ a₁ b₁) 1 = (a₁ + b₁) / 2 := by
  rw [cellCentroid_def, setIntegral_coord_one_planarRect h₀.le h₁.le,
    volume_real_planarRect h₀.le h₁.le]
  have hb₀ : b₀ - a₀ ≠ 0 := sub_ne_zero.mpr h₀.ne'
  have hb₁ : b₁ - a₁ ≠ 0 := sub_ne_zero.mpr h₁.ne'
  field_simp [hb₀, hb₁]
  ring

end Centroids

/-! ### Full and simplified Galerkin multicontinuum pressure expansions -/

section GalerkinExpansions

variable {d N_p N_c : ℕ}

/-- Full Galerkin multicontinuum pressure expansion
$\sum_i \phi_i^p P_i + \sum_{i,m} \phi_i^{p,m} \partial_{x_m} P_i +
\sum_i \phi_i^{pc} C_i + \sum_{i,m} \phi_i^{pc,m} \partial_{x_m} C_i$. -/
def galerkinPressureExpansionFull
    (φP : Fin N_p → EuclideanSpace ℝ (Fin d) → ℝ)
    (φPGrad : Fin N_p → Fin d → EuclideanSpace ℝ (Fin d) → ℝ)
    (φPC : Fin N_c → EuclideanSpace ℝ (Fin d) → ℝ)
    (φPCGrad : Fin N_c → Fin d → EuclideanSpace ℝ (Fin d) → ℝ)
    (P : Fin N_p → EuclideanSpace ℝ (Fin d) → ℝ)
    (C : Fin N_c → EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ i, φP i x * P i x +
    ∑ i, ∑ m, φPGrad i m x * TauCeti.PDE.coordPartial (P i) m x +
    ∑ i, φPC i x * C i x +
    ∑ i, ∑ m, φPCGrad i m x * TauCeti.PDE.coordPartial (C i) m x

/-- Pointwise evaluation formula for `galerkinPressureExpansionFull`. -/
@[simp, grind =]
theorem galerkinPressureExpansionFull_apply
    (φP : Fin N_p → EuclideanSpace ℝ (Fin d) → ℝ)
    (φPGrad : Fin N_p → Fin d → EuclideanSpace ℝ (Fin d) → ℝ)
    (φPC : Fin N_c → EuclideanSpace ℝ (Fin d) → ℝ)
    (φPCGrad : Fin N_c → Fin d → EuclideanSpace ℝ (Fin d) → ℝ)
    (P : Fin N_p → EuclideanSpace ℝ (Fin d) → ℝ)
    (C : Fin N_c → EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    galerkinPressureExpansionFull φP φPGrad φPC φPCGrad P C x =
      ∑ i, φP i x * P i x +
        ∑ i, ∑ m, φPGrad i m x * TauCeti.PDE.coordPartial (P i) m x +
        ∑ i, φPC i x * C i x +
        ∑ i, ∑ m, φPCGrad i m x * TauCeti.PDE.coordPartial (C i) m x := rfl

/-- Definitional alias for `galerkinPressureExpansionFull_apply`. -/
alias galerkinPressureExpansionFull_def := galerkinPressureExpansionFull_apply

/-- Simplified Galerkin multicontinuum pressure expansion neglecting concentration gradients:
$\sum_i \phi_i^p P_i + \sum_{i,m} \phi_i^{p,m} \partial_{x_m} P_i + \sum_i \phi_i^{pc} C_i$. -/
def galerkinPressureExpansionSimpl
    (φP : Fin N_p → EuclideanSpace ℝ (Fin d) → ℝ)
    (φPGrad : Fin N_p → Fin d → EuclideanSpace ℝ (Fin d) → ℝ)
    (φPC : Fin N_c → EuclideanSpace ℝ (Fin d) → ℝ)
    (P : Fin N_p → EuclideanSpace ℝ (Fin d) → ℝ)
    (C : Fin N_c → EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ i, φP i x * P i x +
    ∑ i, ∑ m, φPGrad i m x * TauCeti.PDE.coordPartial (P i) m x +
    ∑ i, φPC i x * C i x

/-- Pointwise evaluation formula for `galerkinPressureExpansionSimpl`. -/
@[simp, grind =]
theorem galerkinPressureExpansionSimpl_apply
    (φP : Fin N_p → EuclideanSpace ℝ (Fin d) → ℝ)
    (φPGrad : Fin N_p → Fin d → EuclideanSpace ℝ (Fin d) → ℝ)
    (φPC : Fin N_c → EuclideanSpace ℝ (Fin d) → ℝ)
    (P : Fin N_p → EuclideanSpace ℝ (Fin d) → ℝ)
    (C : Fin N_c → EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    galerkinPressureExpansionSimpl φP φPGrad φPC P C x =
      ∑ i, φP i x * P i x +
        ∑ i, ∑ m, φPGrad i m x * TauCeti.PDE.coordPartial (P i) m x +
        ∑ i, φPC i x * C i x := rfl

/-- Definitional alias for `galerkinPressureExpansionSimpl_apply`. -/
alias galerkinPressureExpansionSimpl_def := galerkinPressureExpansionSimpl_apply

/-- Galerkin pressure test-function expansion
$q = \sum_j \phi_j^p Q_j + \sum_{j,n} \phi_j^{p,n} \partial_{x_n} Q_j$. -/
def galerkinTestExpansion
    (φP : Fin N_p → EuclideanSpace ℝ (Fin d) → ℝ)
    (φPGrad : Fin N_p → Fin d → EuclideanSpace ℝ (Fin d) → ℝ)
    (Q : Fin N_p → EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ j, φP j x * Q j x + ∑ j, ∑ n, φPGrad j n x * TauCeti.PDE.coordPartial (Q j) n x

/-- Pointwise evaluation formula for `galerkinTestExpansion`. -/
@[simp, grind =]
theorem galerkinTestExpansion_apply
    (φP : Fin N_p → EuclideanSpace ℝ (Fin d) → ℝ)
    (φPGrad : Fin N_p → Fin d → EuclideanSpace ℝ (Fin d) → ℝ)
    (Q : Fin N_p → EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    galerkinTestExpansion φP φPGrad Q x =
      ∑ j, φP j x * Q j x +
        ∑ j, ∑ n, φPGrad j n x * TauCeti.PDE.coordPartial (Q j) n x := rfl

/-- Definitional alias for `galerkinTestExpansion_apply`. -/
alias galerkinTestExpansion_def := galerkinTestExpansion_apply

/-- Exact identity between `galerkinTestExpansion` and `multicontinuumExpansion`. -/
theorem galerkinTestExpansion_eq_multicontinuumExpansion
    (φP : Fin N_p → EuclideanSpace ℝ (Fin d) → ℝ)
    (φPGrad : Fin N_p → Fin d → EuclideanSpace ℝ (Fin d) → ℝ)
    (Q : Fin N_p → EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    galerkinTestExpansion φP φPGrad Q x = multicontinuumExpansion φP φPGrad Q x := by
  rw [galerkinTestExpansion_def, multicontinuumExpansion_def]

/-- Setting $\phi^{pc,m} = 0$ reduces `galerkinPressureExpansionFull` to
`galerkinPressureExpansionSimpl`. -/
theorem galerkinPressureExpansionFull_zero_concGrad
    (φP : Fin N_p → EuclideanSpace ℝ (Fin d) → ℝ)
    (φPGrad : Fin N_p → Fin d → EuclideanSpace ℝ (Fin d) → ℝ)
    (φPC : Fin N_c → EuclideanSpace ℝ (Fin d) → ℝ)
    (P : Fin N_p → EuclideanSpace ℝ (Fin d) → ℝ)
    (C : Fin N_c → EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    galerkinPressureExpansionFull φP φPGrad φPC 0 P C x =
      galerkinPressureExpansionSimpl φP φPGrad φPC P C x := by
  simp

/-- Setting $C = 0$ reduces `galerkinPressureExpansionSimpl` to `multicontinuumExpansion`. -/
theorem galerkinPressureExpansionSimpl_zero_conc
    (φP : Fin N_p → EuclideanSpace ℝ (Fin d) → ℝ)
    (φPGrad : Fin N_p → Fin d → EuclideanSpace ℝ (Fin d) → ℝ)
    (φPC : Fin N_c → EuclideanSpace ℝ (Fin d) → ℝ)
    (P : Fin N_p → EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    galerkinPressureExpansionSimpl φP φPGrad φPC P 0 x =
      multicontinuumExpansion φP φPGrad P x := by
  simp

/-- Setting $C = 0$ reduces `galerkinPressureExpansionSimpl` to `galerkinTestExpansion`. -/
theorem galerkinPressureExpansionSimpl_zero_conc_eq_test
    (φP : Fin N_p → EuclideanSpace ℝ (Fin d) → ℝ)
    (φPGrad : Fin N_p → Fin d → EuclideanSpace ℝ (Fin d) → ℝ)
    (φPC : Fin N_c → EuclideanSpace ℝ (Fin d) → ℝ)
    (P : Fin N_p → EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    galerkinPressureExpansionSimpl φP φPGrad φPC P 0 x =
      galerkinTestExpansion φP φPGrad P x := by
  simp

/-- Setting $C = 0$ and $\phi^{pc,m} = 0$ reduces `galerkinPressureExpansionFull` to
`multicontinuumExpansion`. -/
theorem galerkinPressureExpansionFull_zero_conc
    (φP : Fin N_p → EuclideanSpace ℝ (Fin d) → ℝ)
    (φPGrad : Fin N_p → Fin d → EuclideanSpace ℝ (Fin d) → ℝ)
    (φPC : Fin N_c → EuclideanSpace ℝ (Fin d) → ℝ)
    (φPCGrad : Fin N_c → Fin d → EuclideanSpace ℝ (Fin d) → ℝ)
    (P : Fin N_p → EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    galerkinPressureExpansionFull φP φPGrad φPC φPCGrad P 0 x =
      multicontinuumExpansion φP φPGrad P x := by
  have hzero : ∀ m : Fin d,
      TauCeti.PDE.coordPartial (fun _ : EuclideanSpace ℝ (Fin d) ↦ (0 : ℝ)) m x = 0 :=
    fun _ ↦ TauCeti.PDE.coordPartial_const 0 _ x
  simp

end GalerkinExpansions

/-! ### Oversampled RVE cell problems and variational properties -/

section OversampledCellProblems

variable {d L N : ℕ}

/-- Oversampled RVE average-basis cell problem for $\phi_i^p$ on $R_\omega^+ = \bigcup_l R_\omega^l$
with Lagrange multipliers $\beta_{ij}^l$:
$\int_{R_\omega^+} \lambda \langle \nabla \phi_i^p, \nabla q \rangle -
\sum_{j,l} \frac{\beta_{ij}^l}{\int_{R_\omega^l} \psi_j^l} \int_{R_\omega^l} \psi_j^l q = 0$
for all $q \in V_{\mathrm{test}}$, subject to $\int_{R_\omega^l} \phi_i^p \psi_j^l =
\delta_{ij} \int_{R_\omega^l} \psi_j^l$. -/
def IsGalerkinAvgCellSolutionOn (I : Fin N → Set ℝ)
    (R_layer : Fin L → Set (EuclideanSpace ℝ (Fin d)))
    (R_plus : Set (EuclideanSpace ℝ (Fin d)))
    (c : EuclideanSpace ℝ (Fin d) → ℝ)
    (lam : EuclideanSpace ℝ (Fin d) → ℝ)
    (V_test : Set (EuclideanSpace ℝ (Fin d) → ℝ))
    (φP : EuclideanSpace ℝ (Fin d) → ℝ)
    (β : Fin N → Fin L → ℝ) (i : Fin N) : Prop :=
  (∀ q ∈ V_test,
    (∫ x in R_plus, lam x * ⟪gradient φP x, gradient q x⟫_ℝ) -
      ∑ j : Fin N, ∑ l : Fin L,
        (β j l / continuumVolume I (R_layer l) c j) *
          (∫ x in R_layer l, continuumIndicator I j (c x) * q x) = 0) ∧
    ∀ j l, (∫ x in R_layer l, φP x * continuumIndicator I j (c x)) =
      (if i = j then 1 else 0) * continuumVolume I (R_layer l) c j

/-- Definitional formula for `IsGalerkinAvgCellSolutionOn`. -/
theorem isGalerkinAvgCellSolutionOn_def (I : Fin N → Set ℝ)
    (R_layer : Fin L → Set (EuclideanSpace ℝ (Fin d)))
    (R_plus : Set (EuclideanSpace ℝ (Fin d)))
    (c lam : EuclideanSpace ℝ (Fin d) → ℝ)
    (V_test : Set (EuclideanSpace ℝ (Fin d) → ℝ))
    (φP : EuclideanSpace ℝ (Fin d) → ℝ) (β : Fin N → Fin L → ℝ) (i : Fin N) :
    IsGalerkinAvgCellSolutionOn I R_layer R_plus c lam V_test φP β i =
      ((∀ q ∈ V_test,
        (∫ x in R_plus, lam x * ⟪gradient φP x, gradient q x⟫_ℝ) -
          ∑ j : Fin N, ∑ l : Fin L,
            (β j l / continuumVolume I (R_layer l) c j) *
              (∫ x in R_layer l, continuumIndicator I j (c x) * q x) = 0) ∧
        ∀ j l, (∫ x in R_layer l, φP x * continuumIndicator I j (c x)) =
          (if i = j then 1 else 0) * continuumVolume I (R_layer l) c j) := rfl

/-- Unfolding characterization of `IsGalerkinAvgCellSolutionOn`. -/
@[simp, grind =]
theorem isGalerkinAvgCellSolutionOn_iff {I : Fin N → Set ℝ}
    {R_layer : Fin L → Set (EuclideanSpace ℝ (Fin d))}
    {R_plus : Set (EuclideanSpace ℝ (Fin d))}
    {c lam : EuclideanSpace ℝ (Fin d) → ℝ}
    {V_test : Set (EuclideanSpace ℝ (Fin d) → ℝ)}
    {φP : EuclideanSpace ℝ (Fin d) → ℝ} {β : Fin N → Fin L → ℝ} {i : Fin N} :
    IsGalerkinAvgCellSolutionOn I R_layer R_plus c lam V_test φP β i ↔
      (∀ q ∈ V_test,
        (∫ x in R_plus, lam x * ⟪gradient φP x, gradient q x⟫_ℝ) -
          ∑ j : Fin N, ∑ l : Fin L,
            (β j l / continuumVolume I (R_layer l) c j) *
              (∫ x in R_layer l, continuumIndicator I j (c x) * q x) = 0) ∧
        ∀ j l, (∫ x in R_layer l, φP x * continuumIndicator I j (c x)) =
          (if i = j then 1 else 0) * continuumVolume I (R_layer l) c j := Iff.rfl

/-- Oversampled RVE gradient-basis cell problem for $\phi_i^{p,m}$ on
$R_\omega^+ = \bigcup_l R_\omega^l$ with Lagrange multipliers $\beta_{ij}^{ml}$ and reference
continuum centroids $\tilde{x}_{mj}$:
$\int_{R_\omega^+} \lambda \langle \nabla \phi_i^{p,m}, \nabla q \rangle -
\sum_{j,l} \frac{\beta_{ij}^{ml}}{\int_{R_\omega^l} \psi_j^l} \int_{R_\omega^l} \psi_j^l q = 0$
for all $q \in V_{\mathrm{test}}$, subject to $\int_{R_\omega^l} \phi_i^{p,m} \psi_j^l =
\delta_{ij} \int_{R_\omega^l} (x_m - \tilde{x}_{mj}) \psi_j^l$ and the central RVE moment
condition $\int_{R_\omega^{l_0}} (x_m - \tilde{x}_{mj}) \psi_j^{l_0} = 0$. -/
def IsGalerkinGradCellSolutionOn (I : Fin N → Set ℝ)
    (R_layer : Fin L → Set (EuclideanSpace ℝ (Fin d)))
    (R_plus : Set (EuclideanSpace ℝ (Fin d)))
    (l₀ : Fin L) (c lam : EuclideanSpace ℝ (Fin d) → ℝ)
    (V_test : Set (EuclideanSpace ℝ (Fin d) → ℝ))
    (φPGrad : EuclideanSpace ℝ (Fin d) → ℝ)
    (βGrad : Fin N → Fin L → ℝ) (x_tilde : Fin N → ℝ) (i : Fin N) (m : Fin d) : Prop :=
  (∀ q ∈ V_test,
    (∫ x in R_plus, lam x * ⟪gradient φPGrad x, gradient q x⟫_ℝ) -
      ∑ j : Fin N, ∑ l : Fin L,
        (βGrad j l / continuumVolume I (R_layer l) c j) *
          (∫ x in R_layer l, continuumIndicator I j (c x) * q x) = 0) ∧
    (∀ j l, (∫ x in R_layer l, φPGrad x * continuumIndicator I j (c x)) =
      (if i = j then 1 else 0) *
        ∫ x in R_layer l, (x m - x_tilde j) * continuumIndicator I j (c x)) ∧
    ∀ j, (∫ x in R_layer l₀, (x m - x_tilde j) * continuumIndicator I j (c x)) = 0

/-- Definitional formula for `IsGalerkinGradCellSolutionOn`. -/
theorem isGalerkinGradCellSolutionOn_def (I : Fin N → Set ℝ)
    (R_layer : Fin L → Set (EuclideanSpace ℝ (Fin d)))
    (R_plus : Set (EuclideanSpace ℝ (Fin d)))
    (l₀ : Fin L) (c lam : EuclideanSpace ℝ (Fin d) → ℝ)
    (V_test : Set (EuclideanSpace ℝ (Fin d) → ℝ))
    (φPGrad : EuclideanSpace ℝ (Fin d) → ℝ)
    (βGrad : Fin N → Fin L → ℝ) (x_tilde : Fin N → ℝ) (i : Fin N) (m : Fin d) :
    IsGalerkinGradCellSolutionOn I R_layer R_plus l₀ c lam V_test φPGrad βGrad x_tilde i m =
      ((∀ q ∈ V_test,
        (∫ x in R_plus, lam x * ⟪gradient φPGrad x, gradient q x⟫_ℝ) -
          ∑ j : Fin N, ∑ l : Fin L,
            (βGrad j l / continuumVolume I (R_layer l) c j) *
              (∫ x in R_layer l, continuumIndicator I j (c x) * q x) = 0) ∧
        (∀ j l, (∫ x in R_layer l, φPGrad x * continuumIndicator I j (c x)) =
          (if i = j then 1 else 0) *
            ∫ x in R_layer l, (x m - x_tilde j) * continuumIndicator I j (c x)) ∧
        ∀ j, (∫ x in R_layer l₀, (x m - x_tilde j) * continuumIndicator I j (c x)) = 0) := rfl

/-- Unfolding characterization of `IsGalerkinGradCellSolutionOn`. -/
@[simp, grind =]
theorem isGalerkinGradCellSolutionOn_iff {I : Fin N → Set ℝ}
    {R_layer : Fin L → Set (EuclideanSpace ℝ (Fin d))}
    {R_plus : Set (EuclideanSpace ℝ (Fin d))}
    {l₀ : Fin L} {c lam : EuclideanSpace ℝ (Fin d) → ℝ}
    {V_test : Set (EuclideanSpace ℝ (Fin d) → ℝ)}
    {φPGrad : EuclideanSpace ℝ (Fin d) → ℝ}
    {βGrad : Fin N → Fin L → ℝ} {x_tilde : Fin N → ℝ} {i : Fin N} {m : Fin d} :
    IsGalerkinGradCellSolutionOn I R_layer R_plus l₀ c lam V_test φPGrad βGrad x_tilde i m ↔
      (∀ q ∈ V_test,
        (∫ x in R_plus, lam x * ⟪gradient φPGrad x, gradient q x⟫_ℝ) -
          ∑ j : Fin N, ∑ l : Fin L,
            (βGrad j l / continuumVolume I (R_layer l) c j) *
              (∫ x in R_layer l, continuumIndicator I j (c x) * q x) = 0) ∧
        (∀ j l, (∫ x in R_layer l, φPGrad x * continuumIndicator I j (c x)) =
          (if i = j then 1 else 0) *
            ∫ x in R_layer l, (x m - x_tilde j) * continuumIndicator I j (c x)) ∧
        ∀ j, (∫ x in R_layer l₀, (x m - x_tilde j) * continuumIndicator I j (c x)) = 0 := Iff.rfl

/-- Weak $H^1_{\mathrm{loc}}$ coupled oversampled RVE cell problem for $(\phi_i^{pc}, \phi_i^c)$
driven by buoyancy (`paper6.tex`, eq. `\eqref{eq:constraint2}`): weak elliptic divergence-free law
$\int_{\mathrm{int}(R_\omega^+)} \langle \lambda(c, x)(\nabla \phi_i^{pc} - \phi_i^c e_1),
\nabla q \rangle = 0$ for all $q \in \mathcal{D}(\mathrm{int}(R_\omega^+), \mathbb{R})$ with
`HasWeakFDerivOn` for $\phi_i^{pc}$ and a.e. differentiability across discontinuous continua,
weakly constrained transport
$\int_{R_\omega^+} \phi_i^c \langle v, \nabla \xi \rangle -
\sum_{j,l} \frac{\beta_{ij}^l}{\int_{R_\omega^l} \psi_j^l} \int_{R_\omega^l} \xi \psi_j^l = 0$
for all $\xi \in \Xi_{\mathrm{test}}$, and average constraint
$\int_{R_\omega^l} \phi_i^c \psi_j^l = \delta_{ij} \int_{R_\omega^l} \psi_j^l$. -/
def IsGalerkinConcCoupledCellSolutionOn [NeZero d] (I : Fin N → Set ℝ)
    (R_layer : Fin L → Set (EuclideanSpace ℝ (Fin d)))
    (R_plus : Set (EuclideanSpace ℝ (Fin d)))
    (c : EuclideanSpace ℝ (Fin d) → ℝ)
    (mob : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (Xi_test : Set (EuclideanSpace ℝ (Fin d) → ℝ))
    (φPC φC : EuclideanSpace ℝ (Fin d) → ℝ)
    (β : Fin N → Fin L → ℝ) (i : Fin N) : Prop :=
  (TauCeti.HasWeakFDerivOn volume ⟨interior R_plus, isOpen_interior⟩ φPC (fderiv ℝ φPC) ∧
    (∀ᵐ x ∂volume, x ∈ R_plus → DifferentiableAt ℝ φPC x) ∧
    LocallyIntegrableOn
      (fun y ↦ mob (c y) y • (gradient φPC y - φC y • gravityUnitVec d))
      (interior R_plus) volume ∧
    ∀ q : 𝓓(⟨interior R_plus, isOpen_interior⟩, ℝ),
      ∫ x in interior R_plus,
        ⟪mob (c x) x • (gradient φPC x - φC x • gravityUnitVec d),
          gradient (q : EuclideanSpace ℝ (Fin d) → ℝ) x⟫_ℝ = 0) ∧
    (∀ ξ ∈ Xi_test,
      (∫ x in R_plus, φC x * ⟪v x, gradient ξ x⟫_ℝ) -
        ∑ j : Fin N, ∑ l : Fin L,
          (β j l / continuumVolume I (R_layer l) c j) *
            (∫ x in R_layer l, ξ x * continuumIndicator I j (c x)) = 0) ∧
    ∀ j l, (∫ x in R_layer l, φC x * continuumIndicator I j (c x)) =
      (if i = j then 1 else 0) * continuumVolume I (R_layer l) c j

/-- Definitional formula for `IsGalerkinConcCoupledCellSolutionOn`. -/
theorem isGalerkinConcCoupledCellSolutionOn_def [NeZero d] (I : Fin N → Set ℝ)
    (R_layer : Fin L → Set (EuclideanSpace ℝ (Fin d)))
    (R_plus : Set (EuclideanSpace ℝ (Fin d)))
    (c : EuclideanSpace ℝ (Fin d) → ℝ)
    (mob : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (Xi_test : Set (EuclideanSpace ℝ (Fin d) → ℝ))
    (φPC φC : EuclideanSpace ℝ (Fin d) → ℝ) (β : Fin N → Fin L → ℝ) (i : Fin N) :
    IsGalerkinConcCoupledCellSolutionOn I R_layer R_plus c mob v Xi_test φPC φC β i =
      ((TauCeti.HasWeakFDerivOn volume ⟨interior R_plus, isOpen_interior⟩ φPC (fderiv ℝ φPC) ∧
        (∀ᵐ x ∂volume, x ∈ R_plus → DifferentiableAt ℝ φPC x) ∧
        LocallyIntegrableOn
          (fun y ↦ mob (c y) y • (gradient φPC y - φC y • gravityUnitVec d))
          (interior R_plus) volume ∧
        ∀ q : 𝓓(⟨interior R_plus, isOpen_interior⟩, ℝ),
          ∫ x in interior R_plus,
            ⟪mob (c x) x • (gradient φPC x - φC x • gravityUnitVec d),
              gradient (q : EuclideanSpace ℝ (Fin d) → ℝ) x⟫_ℝ = 0) ∧
        (∀ ξ ∈ Xi_test,
          (∫ x in R_plus, φC x * ⟪v x, gradient ξ x⟫_ℝ) -
            ∑ j : Fin N, ∑ l : Fin L,
              (β j l / continuumVolume I (R_layer l) c j) *
                (∫ x in R_layer l, ξ x * continuumIndicator I j (c x)) = 0) ∧
        ∀ j l, (∫ x in R_layer l, φC x * continuumIndicator I j (c x)) =
          (if i = j then 1 else 0) * continuumVolume I (R_layer l) c j) := rfl

/-- Unfolding characterization of `IsGalerkinConcCoupledCellSolutionOn`. -/
@[simp, grind =]
theorem isGalerkinConcCoupledCellSolutionOn_iff [NeZero d] {I : Fin N → Set ℝ}
    {R_layer : Fin L → Set (EuclideanSpace ℝ (Fin d))}
    {R_plus : Set (EuclideanSpace ℝ (Fin d))}
    {c : EuclideanSpace ℝ (Fin d) → ℝ}
    {mob : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {Xi_test : Set (EuclideanSpace ℝ (Fin d) → ℝ)}
    {φPC φC : EuclideanSpace ℝ (Fin d) → ℝ} {β : Fin N → Fin L → ℝ} {i : Fin N} :
    IsGalerkinConcCoupledCellSolutionOn I R_layer R_plus c mob v Xi_test φPC φC β i ↔
      (TauCeti.HasWeakFDerivOn volume ⟨interior R_plus, isOpen_interior⟩ φPC (fderiv ℝ φPC) ∧
        (∀ᵐ x ∂volume, x ∈ R_plus → DifferentiableAt ℝ φPC x) ∧
        LocallyIntegrableOn
          (fun y ↦ mob (c y) y • (gradient φPC y - φC y • gravityUnitVec d))
          (interior R_plus) volume ∧
        ∀ q : 𝓓(⟨interior R_plus, isOpen_interior⟩, ℝ),
          ∫ x in interior R_plus,
            ⟪mob (c x) x • (gradient φPC x - φC x • gravityUnitVec d),
              gradient (q : EuclideanSpace ℝ (Fin d) → ℝ) x⟫_ℝ = 0) ∧
        (∀ ξ ∈ Xi_test,
          (∫ x in R_plus, φC x * ⟪v x, gradient ξ x⟫_ℝ) -
            ∑ j : Fin N, ∑ l : Fin L,
              (β j l / continuumVolume I (R_layer l) c j) *
                (∫ x in R_layer l, ξ x * continuumIndicator I j (c x)) = 0) ∧
        ∀ j l, (∫ x in R_layer l, φC x * continuumIndicator I j (c x)) =
          (if i = j then 1 else 0) * continuumVolume I (R_layer l) c j := Iff.rfl

/-- Weak $H^1_{\mathrm{loc}}$ coupled oversampled RVE gradient cell problem for
$(\phi_i^{pc,m}, \phi_i^{c,m})$ (`paper6.tex`, lines 317–320) with first-moment constraints
$\int_{R_\omega^l} \phi_i^{c,m} \psi_j^l =
\delta_{ij} \int_{R_\omega^l} (x_m - \tilde{x}_m) \psi_j^l$. -/
def IsGalerkinConcGradCellSolutionOn [NeZero d] (I : Fin N → Set ℝ)
    (R_layer : Fin L → Set (EuclideanSpace ℝ (Fin d)))
    (R_plus : Set (EuclideanSpace ℝ (Fin d)))
    (c : EuclideanSpace ℝ (Fin d) → ℝ)
    (mob : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (Xi_test : Set (EuclideanSpace ℝ (Fin d) → ℝ))
    (φPCGrad φCGrad : EuclideanSpace ℝ (Fin d) → ℝ)
    (βGrad : Fin N → Fin L → ℝ) (x_tilde_m : ℝ) (i : Fin N) (m : Fin d) : Prop :=
  (TauCeti.HasWeakFDerivOn volume ⟨interior R_plus, isOpen_interior⟩ φPCGrad (fderiv ℝ φPCGrad) ∧
    (∀ᵐ x ∂volume, x ∈ R_plus → DifferentiableAt ℝ φPCGrad x) ∧
    LocallyIntegrableOn
      (fun y ↦ mob (c y) y • (gradient φPCGrad y - φCGrad y • gravityUnitVec d))
      (interior R_plus) volume ∧
    ∀ q : 𝓓(⟨interior R_plus, isOpen_interior⟩, ℝ),
      ∫ x in interior R_plus,
        ⟪mob (c x) x • (gradient φPCGrad x - φCGrad x • gravityUnitVec d),
          gradient (q : EuclideanSpace ℝ (Fin d) → ℝ) x⟫_ℝ = 0) ∧
    (∀ ξ ∈ Xi_test,
      (∫ x in R_plus, φCGrad x * ⟪v x, gradient ξ x⟫_ℝ) -
        ∑ j : Fin N, ∑ l : Fin L,
          (βGrad j l / continuumVolume I (R_layer l) c j) *
            (∫ x in R_layer l, ξ x * continuumIndicator I j (c x)) = 0) ∧
    ∀ j l, (∫ x in R_layer l, φCGrad x * continuumIndicator I j (c x)) =
      (if i = j then 1 else 0) *
        ∫ x in R_layer l, (x m - x_tilde_m) * continuumIndicator I j (c x)

/-- Definitional formula for `IsGalerkinConcGradCellSolutionOn`. -/
theorem isGalerkinConcGradCellSolutionOn_def [NeZero d] (I : Fin N → Set ℝ)
    (R_layer : Fin L → Set (EuclideanSpace ℝ (Fin d)))
    (R_plus : Set (EuclideanSpace ℝ (Fin d)))
    (c : EuclideanSpace ℝ (Fin d) → ℝ)
    (mob : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (Xi_test : Set (EuclideanSpace ℝ (Fin d) → ℝ))
    (φPCGrad φCGrad : EuclideanSpace ℝ (Fin d) → ℝ)
    (βGrad : Fin N → Fin L → ℝ) (x_tilde_m : ℝ) (i : Fin N) (m : Fin d) :
    IsGalerkinConcGradCellSolutionOn I R_layer R_plus c mob v Xi_test φPCGrad φCGrad βGrad
        x_tilde_m i m =
      ((TauCeti.HasWeakFDerivOn volume ⟨interior R_plus, isOpen_interior⟩
          φPCGrad (fderiv ℝ φPCGrad) ∧
        (∀ᵐ x ∂volume, x ∈ R_plus → DifferentiableAt ℝ φPCGrad x) ∧
        LocallyIntegrableOn
          (fun y ↦ mob (c y) y • (gradient φPCGrad y - φCGrad y • gravityUnitVec d))
          (interior R_plus) volume ∧
        ∀ q : 𝓓(⟨interior R_plus, isOpen_interior⟩, ℝ),
          ∫ x in interior R_plus,
            ⟪mob (c x) x • (gradient φPCGrad x - φCGrad x • gravityUnitVec d),
              gradient (q : EuclideanSpace ℝ (Fin d) → ℝ) x⟫_ℝ = 0) ∧
        (∀ ξ ∈ Xi_test,
          (∫ x in R_plus, φCGrad x * ⟪v x, gradient ξ x⟫_ℝ) -
            ∑ j : Fin N, ∑ l : Fin L,
              (βGrad j l / continuumVolume I (R_layer l) c j) *
                (∫ x in R_layer l, ξ x * continuumIndicator I j (c x)) = 0) ∧
        ∀ j l, (∫ x in R_layer l, φCGrad x * continuumIndicator I j (c x)) =
          (if i = j then 1 else 0) *
            ∫ x in R_layer l, (x m - x_tilde_m) * continuumIndicator I j (c x)) := rfl

/-- Unfolding characterization of `IsGalerkinConcGradCellSolutionOn`. -/
@[simp, grind =]
theorem isGalerkinConcGradCellSolutionOn_iff [NeZero d] {I : Fin N → Set ℝ}
    {R_layer : Fin L → Set (EuclideanSpace ℝ (Fin d))}
    {R_plus : Set (EuclideanSpace ℝ (Fin d))}
    {c : EuclideanSpace ℝ (Fin d) → ℝ}
    {mob : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {Xi_test : Set (EuclideanSpace ℝ (Fin d) → ℝ)}
    {φPCGrad φCGrad : EuclideanSpace ℝ (Fin d) → ℝ}
    {βGrad : Fin N → Fin L → ℝ} {x_tilde_m : ℝ} {i : Fin N} {m : Fin d} :
    IsGalerkinConcGradCellSolutionOn I R_layer R_plus c mob v Xi_test φPCGrad φCGrad βGrad
        x_tilde_m i m ↔
      (TauCeti.HasWeakFDerivOn volume ⟨interior R_plus, isOpen_interior⟩
          φPCGrad (fderiv ℝ φPCGrad) ∧
        (∀ᵐ x ∂volume, x ∈ R_plus → DifferentiableAt ℝ φPCGrad x) ∧
        LocallyIntegrableOn
          (fun y ↦ mob (c y) y • (gradient φPCGrad y - φCGrad y • gravityUnitVec d))
          (interior R_plus) volume ∧
        ∀ q : 𝓓(⟨interior R_plus, isOpen_interior⟩, ℝ),
          ∫ x in interior R_plus,
            ⟪mob (c x) x • (gradient φPCGrad x - φCGrad x • gravityUnitVec d),
              gradient (q : EuclideanSpace ℝ (Fin d) → ℝ) x⟫_ℝ = 0) ∧
        (∀ ξ ∈ Xi_test,
          (∫ x in R_plus, φCGrad x * ⟪v x, gradient ξ x⟫_ℝ) -
            ∑ j : Fin N, ∑ l : Fin L,
              (βGrad j l / continuumVolume I (R_layer l) c j) *
                (∫ x in R_layer l, ξ x * continuumIndicator I j (c x)) = 0) ∧
        ∀ j l, (∫ x in R_layer l, φCGrad x * continuumIndicator I j (c x)) =
          (if i = j then 1 else 0) *
            ∫ x in R_layer l, (x m - x_tilde_m) * continuumIndicator I j (c x) := Iff.rfl

/-- Unscaled-multiplier anisotropic gradient cell problem on oversampled block $K^+$ along
coordinate $x_0$:
$\int_{K^+} \lambda(c) \langle \nabla \bar{\phi}_i^p, \nabla q \rangle -
\sum_{j,l} \bar{\Gamma}_{ij}^{p,l} \int_{K_l} \psi_j(c) q = 0$ for $q \in V_{\mathrm{test}}$,
with $\int_{K_l} \bar{\phi}_i^p \psi_j(c) = \delta_{ij} \int_{K_l} (x_0 - \tilde{x}_0) \psi_j(c)$
and $\int_{K_{l_0}} (x_0 - \tilde{x}_0) = 0$. -/
def IsAnisotropicGradCellSolutionOn [NeZero d] (I : Fin N → Set ℝ)
    (K_layer : Fin L → Set (EuclideanSpace ℝ (Fin d)))
    (K_plus : Set (EuclideanSpace ℝ (Fin d)))
    (l₀ : Fin L) (c lam : EuclideanSpace ℝ (Fin d) → ℝ)
    (V_test : Set (EuclideanSpace ℝ (Fin d) → ℝ))
    (φBar : EuclideanSpace ℝ (Fin d) → ℝ)
    (ΓBar : Fin N → Fin L → ℝ) (x_tilde_0 : ℝ) (i : Fin N) : Prop :=
  (∀ q ∈ V_test,
    (∫ x in K_plus, lam x * ⟪gradient φBar x, gradient q x⟫_ℝ) -
      ∑ j : Fin N, ∑ l : Fin L,
        ΓBar j l * (∫ x in K_layer l, continuumIndicator I j (c x) * q x) = 0) ∧
    (∀ j l, (∫ x in K_layer l, φBar x * continuumIndicator I j (c x)) =
      (if i = j then 1 else 0) *
        ∫ x in K_layer l, (x 0 - x_tilde_0) * continuumIndicator I j (c x)) ∧
    (∫ x in K_layer l₀, (x 0 - x_tilde_0)) = 0

/-- Definitional formula for `IsAnisotropicGradCellSolutionOn`. -/
theorem isAnisotropicGradCellSolutionOn_def [NeZero d] (I : Fin N → Set ℝ)
    (K_layer : Fin L → Set (EuclideanSpace ℝ (Fin d)))
    (K_plus : Set (EuclideanSpace ℝ (Fin d)))
    (l₀ : Fin L) (c lam : EuclideanSpace ℝ (Fin d) → ℝ)
    (V_test : Set (EuclideanSpace ℝ (Fin d) → ℝ))
    (φBar : EuclideanSpace ℝ (Fin d) → ℝ)
    (ΓBar : Fin N → Fin L → ℝ) (x_tilde_0 : ℝ) (i : Fin N) :
    IsAnisotropicGradCellSolutionOn I K_layer K_plus l₀ c lam V_test φBar ΓBar x_tilde_0 i =
      ((∀ q ∈ V_test,
        (∫ x in K_plus, lam x * ⟪gradient φBar x, gradient q x⟫_ℝ) -
          ∑ j : Fin N, ∑ l : Fin L,
            ΓBar j l * (∫ x in K_layer l, continuumIndicator I j (c x) * q x) = 0) ∧
        (∀ j l, (∫ x in K_layer l, φBar x * continuumIndicator I j (c x)) =
          (if i = j then 1 else 0) *
            ∫ x in K_layer l, (x 0 - x_tilde_0) * continuumIndicator I j (c x)) ∧
        (∫ x in K_layer l₀, (x 0 - x_tilde_0)) = 0) := rfl

/-- Unfolding characterization of `IsAnisotropicGradCellSolutionOn`. -/
@[simp, grind =]
theorem isAnisotropicGradCellSolutionOn_iff [NeZero d] {I : Fin N → Set ℝ}
    {K_layer : Fin L → Set (EuclideanSpace ℝ (Fin d))}
    {K_plus : Set (EuclideanSpace ℝ (Fin d))}
    {l₀ : Fin L} {c lam : EuclideanSpace ℝ (Fin d) → ℝ}
    {V_test : Set (EuclideanSpace ℝ (Fin d) → ℝ)}
    {φBar : EuclideanSpace ℝ (Fin d) → ℝ}
    {ΓBar : Fin N → Fin L → ℝ} {x_tilde_0 : ℝ} {i : Fin N} :
    IsAnisotropicGradCellSolutionOn I K_layer K_plus l₀ c lam V_test φBar ΓBar x_tilde_0 i ↔
      (∀ q ∈ V_test,
        (∫ x in K_plus, lam x * ⟪gradient φBar x, gradient q x⟫_ℝ) -
          ∑ j : Fin N, ∑ l : Fin L,
            ΓBar j l * (∫ x in K_layer l, continuumIndicator I j (c x) * q x) = 0) ∧
        (∀ j l, (∫ x in K_layer l, φBar x * continuumIndicator I j (c x)) =
          (if i = j then 1 else 0) *
            ∫ x in K_layer l, (x 0 - x_tilde_0) * continuumIndicator I j (c x)) ∧
        (∫ x in K_layer l₀, (x 0 - x_tilde_0)) = 0 := Iff.rfl

/-- Unscaled-multiplier average cell problem on oversampled block $K^+$:
$\int_{K^+} \lambda(c) \langle \nabla \phi_i^p, \nabla q \rangle -
\sum_{j,l} \Gamma_{ij}^{p,l} \int_{K_l} \psi_j(c) q = 0$ for all $q \in V_{\mathrm{test}}$,
subject to $\int_{K_l} \phi_i^p \psi_j(c) = \delta_{ij} \int_{K_l} \psi_j(c)$. -/
def IsAvgMultiplierCellSolutionOn (I : Fin N → Set ℝ)
    (K_layer : Fin L → Set (EuclideanSpace ℝ (Fin d)))
    (K_plus : Set (EuclideanSpace ℝ (Fin d)))
    (c lam : EuclideanSpace ℝ (Fin d) → ℝ)
    (V_test : Set (EuclideanSpace ℝ (Fin d) → ℝ))
    (φP : EuclideanSpace ℝ (Fin d) → ℝ)
    (Γ : Fin N → Fin L → ℝ) (i : Fin N) : Prop :=
  (∀ q ∈ V_test,
    (∫ x in K_plus, lam x * ⟪gradient φP x, gradient q x⟫_ℝ) -
      ∑ j : Fin N, ∑ l : Fin L,
        Γ j l * (∫ x in K_layer l, continuumIndicator I j (c x) * q x) = 0) ∧
    ∀ j l, (∫ x in K_layer l, φP x * continuumIndicator I j (c x)) =
      (if i = j then 1 else 0) * continuumVolume I (K_layer l) c j

/-- Definitional formula for `IsAvgMultiplierCellSolutionOn`. -/
theorem isAvgMultiplierCellSolutionOn_def (I : Fin N → Set ℝ)
    (K_layer : Fin L → Set (EuclideanSpace ℝ (Fin d)))
    (K_plus : Set (EuclideanSpace ℝ (Fin d)))
    (c lam : EuclideanSpace ℝ (Fin d) → ℝ)
    (V_test : Set (EuclideanSpace ℝ (Fin d) → ℝ))
    (φP : EuclideanSpace ℝ (Fin d) → ℝ) (Γ : Fin N → Fin L → ℝ) (i : Fin N) :
    IsAvgMultiplierCellSolutionOn I K_layer K_plus c lam V_test φP Γ i =
      ((∀ q ∈ V_test,
        (∫ x in K_plus, lam x * ⟪gradient φP x, gradient q x⟫_ℝ) -
          ∑ j : Fin N, ∑ l : Fin L,
            Γ j l * (∫ x in K_layer l, continuumIndicator I j (c x) * q x) = 0) ∧
        ∀ j l, (∫ x in K_layer l, φP x * continuumIndicator I j (c x)) =
          (if i = j then 1 else 0) * continuumVolume I (K_layer l) c j) := rfl

/-- Unfolding characterization of `IsAvgMultiplierCellSolutionOn`. -/
@[simp, grind =]
theorem isAvgMultiplierCellSolutionOn_iff {I : Fin N → Set ℝ}
    {K_layer : Fin L → Set (EuclideanSpace ℝ (Fin d))}
    {K_plus : Set (EuclideanSpace ℝ (Fin d))}
    {c lam : EuclideanSpace ℝ (Fin d) → ℝ}
    {V_test : Set (EuclideanSpace ℝ (Fin d) → ℝ)}
    {φP : EuclideanSpace ℝ (Fin d) → ℝ} {Γ : Fin N → Fin L → ℝ} {i : Fin N} :
    IsAvgMultiplierCellSolutionOn I K_layer K_plus c lam V_test φP Γ i ↔
      (∀ q ∈ V_test,
        (∫ x in K_plus, lam x * ⟪gradient φP x, gradient q x⟫_ℝ) -
          ∑ j : Fin N, ∑ l : Fin L,
            Γ j l * (∫ x in K_layer l, continuumIndicator I j (c x) * q x) = 0) ∧
        ∀ j l, (∫ x in K_layer l, φP x * continuumIndicator I j (c x)) =
          (if i = j then 1 else 0) * continuumVolume I (K_layer l) c j := Iff.rfl

/-- **Multiplier rescaling equivalence.** When every layer continuum volume
$\int_{R_\omega^l} \psi_j(c)$ is positive, `IsGalerkinAvgCellSolutionOn` with multipliers
$\beta_{ij}^l$ is equivalent to `IsAvgMultiplierCellSolutionOn` with
$\Gamma_{ij}^{p,l} = \beta_{ij}^l / \mathrm{continuumVolume}\;I\;(R\_layer\;l)\;c\;j$. -/
theorem isGalerkinAvgCellSolutionOn_iff_isAvgMultiplierCellSolutionOn {I : Fin N → Set ℝ}
    {R_layer : Fin L → Set (EuclideanSpace ℝ (Fin d))}
    {R_plus : Set (EuclideanSpace ℝ (Fin d))}
    {c lam : EuclideanSpace ℝ (Fin d) → ℝ}
    {V_test : Set (EuclideanSpace ℝ (Fin d) → ℝ)}
    {φP : EuclideanSpace ℝ (Fin d) → ℝ} {β : Fin N → Fin L → ℝ} {i : Fin N} :
    IsGalerkinAvgCellSolutionOn I R_layer R_plus c lam V_test φP β i ↔
      IsAvgMultiplierCellSolutionOn I R_layer R_plus c lam V_test φP
        (fun j l ↦ β j l / continuumVolume I (R_layer l) c j) i := by
  rw [isGalerkinAvgCellSolutionOn_iff, isAvgMultiplierCellSolutionOn_iff]

/-- Inverse rescaling from `IsAvgMultiplierCellSolutionOn` to `IsGalerkinAvgCellSolutionOn`
via $\beta_{ij}^l = \Gamma_{ij}^{p,l} \cdot \mathrm{continuumVolume}\;I\;(R\_layer\;l)\;c\;j$
when all layer continuum volumes are positive. -/
theorem isAvgMultiplierCellSolutionOn_iff_isGalerkinAvgCellSolutionOn {I : Fin N → Set ℝ}
    {R_layer : Fin L → Set (EuclideanSpace ℝ (Fin d))}
    {R_plus : Set (EuclideanSpace ℝ (Fin d))}
    {c lam : EuclideanSpace ℝ (Fin d) → ℝ}
    {V_test : Set (EuclideanSpace ℝ (Fin d) → ℝ)}
    {φP : EuclideanSpace ℝ (Fin d) → ℝ} {Γ : Fin N → Fin L → ℝ} {i : Fin N}
    (hvol : ∀ j l, continuumVolume I (R_layer l) c j ≠ 0) :
    IsAvgMultiplierCellSolutionOn I R_layer R_plus c lam V_test φP Γ i ↔
      IsGalerkinAvgCellSolutionOn I R_layer R_plus c lam V_test φP
        (fun j l ↦ Γ j l * continuumVolume I (R_layer l) c j) i := by
  rw [isAvgMultiplierCellSolutionOn_iff, isGalerkinAvgCellSolutionOn_iff]
  refine and_congr_left fun _ ↦ forall₂_congr fun q _ ↦ ?_
  have heq : (∑ j : Fin N, ∑ l : Fin L,
        Γ j l * ∫ x in R_layer l, continuumIndicator I j (c x) * q x) =
      ∑ j : Fin N, ∑ l : Fin L,
        (Γ j l * continuumVolume I (R_layer l) c j / continuumVolume I (R_layer l) c j) *
          ∫ x in R_layer l, continuumIndicator I j (c x) * q x := by
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
    rw [mul_div_cancel_right₀ _ (hvol j l)]
  rw [heq]

/-- Private orthogonality helper for constrained elliptic cell problems. -/
private lemma integral_weighted_inner_gradient_eq_zero_of_cell {I : Fin N → Set ℝ}
    {R_layer : Fin L → Set (EuclideanSpace ℝ (Fin d))}
    {R_plus : Set (EuclideanSpace ℝ (Fin d))}
    {c lam φ w : EuclideanSpace ℝ (Fin d) → ℝ}
    {mult : Fin N → Fin L → ℝ}
    (hvar : (∫ x in R_plus, lam x * ⟪gradient φ x, gradient (w - φ) x⟫_ℝ) -
      ∑ j : Fin N, ∑ l : Fin L,
        (mult j l / continuumVolume I (R_layer l) c j) *
          (∫ x in R_layer l, continuumIndicator I j (c x) * (w - φ) x) = 0)
    (hcon : ∀ j l, (∫ x in R_layer l, w x * continuumIndicator I j (c x)) =
      ∫ x in R_layer l, φ x * continuumIndicator I j (c x))
    (hw_int : ∀ j l, IntegrableOn (fun x ↦ w x * continuumIndicator I j (c x)) (R_layer l))
    (hφ_int : ∀ j l, IntegrableOn (fun x ↦ φ x * continuumIndicator I j (c x)) (R_layer l)) :
    ∫ x in R_plus, lam x * ⟪gradient φ x, gradient (w - φ) x⟫_ℝ = 0 := by
  have hzero : ∀ j l, ∫ x in R_layer l, continuumIndicator I j (c x) * (w - φ) x = 0 := by
    intro j l
    have hfun : (fun x ↦ continuumIndicator I j (c x) * (w - φ) x) =
        fun x ↦ w x * continuumIndicator I j (c x) - φ x * continuumIndicator I j (c x) := by
      ext x; simp only [Pi.sub_apply]; ring
    rw [hfun, MeasureTheory.integral_sub (hw_int j l) (hφ_int j l), hcon j l, sub_self]
  simp_rw [hzero, mul_zero, Finset.sum_const_zero, sub_zero] at hvar
  exact hvar

/-- Private Pythagorean decomposition helper for weighted Dirichlet energy on `R_plus`. -/
private lemma integral_weighted_norm_sq_pythagorean
    {R_plus : Set (EuclideanSpace ℝ (Fin d))}
    {lam φ w : EuclideanSpace ℝ (Fin d) → ℝ}
    (hdiff_w : ∀ x ∈ R_plus, DifferentiableAt ℝ w x)
    (hdiff_φ : ∀ x ∈ R_plus, DifferentiableAt ℝ φ x)
    (hR_meas : MeasurableSet R_plus)
    (hφ_sq : IntegrableOn (fun x ↦ lam x * ‖gradient φ x‖ ^ 2) R_plus)
    (hdiff_sq : IntegrableOn (fun x ↦ lam x * ‖gradient (w - φ) x‖ ^ 2) R_plus)
    (hmix : IntegrableOn (fun x ↦ lam x * ⟪gradient φ x, gradient (w - φ) x⟫_ℝ) R_plus)
    (horth : ∫ x in R_plus, lam x * ⟪gradient φ x, gradient (w - φ) x⟫_ℝ = 0) :
    (∫ x in R_plus, lam x * ‖gradient w x‖ ^ 2) =
      (∫ x in R_plus, lam x * ‖gradient φ x‖ ^ 2) +
        ∫ x in R_plus, lam x * ‖gradient (w - φ) x‖ ^ 2 := by
  have h1 : IntegrableOn (fun x ↦ lam x * ‖gradient φ x‖ ^ 2 +
      2 * (lam x * ⟪gradient φ x, gradient (w - φ) x⟫_ℝ)) R_plus :=
    hφ_sq.add (hmix.const_mul 2)
  have hcongr : (∫ x in R_plus, lam x * ‖gradient w x‖ ^ 2) =
      ∫ x in R_plus, (lam x * ‖gradient φ x‖ ^ 2 +
        2 * (lam x * ⟪gradient φ x, gradient (w - φ) x⟫_ℝ)) +
        lam x * ‖gradient (w - φ) x‖ ^ 2 := by
    refine MeasureTheory.setIntegral_congr_fun hR_meas fun x hx ↦ ?_
    have hgrad_w : gradient w x = gradient φ x + gradient (w - φ) x := by
      have hsum : φ + (w - φ) = w := by ext y; simp
      have hsub := ((hdiff_w x hx).sub (hdiff_φ x hx))
      have hadd := TauCeti.gradient_add (hdiff_φ x hx) hsub
      rwa [hsum] at hadd
    rw [hgrad_w, norm_add_sq_real]
    ring
  rw [hcongr, MeasureTheory.integral_add h1 hdiff_sq,
    MeasureTheory.integral_add hφ_sq (hmix.const_mul 2),
    MeasureTheory.integral_const_mul, horth, mul_zero, add_zero]

/-- **Constrained Dirichlet-energy orthogonality for `IsGalerkinAvgCellSolutionOn`.** If
$\phi_i^p$ solves the average cell problem, $w$ satisfies the same continuum constraints on every
layer $R_\omega^l$, and $w - \phi_i^p \in V_{\mathrm{test}}$, then
$\int_{R_\omega^+} \lambda \langle \nabla \phi_i^p, \nabla(w - \phi_i^p) \rangle = 0$. -/
theorem isGalerkinAvgCellSolutionOn_dirichlet_orthogonality {I : Fin N → Set ℝ}
    {R_layer : Fin L → Set (EuclideanSpace ℝ (Fin d))}
    {R_plus : Set (EuclideanSpace ℝ (Fin d))}
    {c lam : EuclideanSpace ℝ (Fin d) → ℝ}
    {V_test : Set (EuclideanSpace ℝ (Fin d) → ℝ)}
    {φP w : EuclideanSpace ℝ (Fin d) → ℝ} {β : Fin N → Fin L → ℝ} {i : Fin N}
    (hsol : IsGalerkinAvgCellSolutionOn I R_layer R_plus c lam V_test φP β i)
    (hw_test : w - φP ∈ V_test)
    (hw_con : ∀ j l, (∫ x in R_layer l, w x * continuumIndicator I j (c x)) =
      (if i = j then 1 else 0) * continuumVolume I (R_layer l) c j)
    (hw_int : ∀ j l, IntegrableOn (fun x ↦ w x * continuumIndicator I j (c x)) (R_layer l))
    (hφ_int : ∀ j l, IntegrableOn (fun x ↦ φP x * continuumIndicator I j (c x)) (R_layer l)) :
    ∫ x in R_plus, lam x * ⟪gradient φP x, gradient (w - φP) x⟫_ℝ = 0 :=
  integral_weighted_inner_gradient_eq_zero_of_cell (hsol.1 (w - φP) hw_test)
    (fun j l ↦ by rw [hw_con j l, hsol.2 j l]) hw_int hφ_int

/-- **Constrained Dirichlet-energy Pythagorean identity and optimality for
`IsGalerkinAvgCellSolutionOn`.** For any admissible competitor $w$ satisfying the same layer
average constraints with $w - \phi_i^p \in V_{\mathrm{test}}$ and $\lambda \ge 0$ on $R_\omega^+$,
the energy splits orthogonally and $\phi_i^p$ minimizes weighted Dirichlet energy. -/
theorem isGalerkinAvgCellSolutionOn_dirichlet_pythagorean {I : Fin N → Set ℝ}
    {R_layer : Fin L → Set (EuclideanSpace ℝ (Fin d))}
    {R_plus : Set (EuclideanSpace ℝ (Fin d))}
    (hR_meas : MeasurableSet R_plus)
    {c lam : EuclideanSpace ℝ (Fin d) → ℝ} (hlam : ∀ x ∈ R_plus, 0 ≤ lam x)
    {V_test : Set (EuclideanSpace ℝ (Fin d) → ℝ)}
    {φP w : EuclideanSpace ℝ (Fin d) → ℝ} {β : Fin N → Fin L → ℝ} {i : Fin N}
    (hsol : IsGalerkinAvgCellSolutionOn I R_layer R_plus c lam V_test φP β i)
    (hw_test : w - φP ∈ V_test)
    (hw_con : ∀ j l, (∫ x in R_layer l, w x * continuumIndicator I j (c x)) =
      (if i = j then 1 else 0) * continuumVolume I (R_layer l) c j)
    (hw_int : ∀ j l, IntegrableOn (fun x ↦ w x * continuumIndicator I j (c x)) (R_layer l))
    (hφ_int : ∀ j l, IntegrableOn (fun x ↦ φP x * continuumIndicator I j (c x)) (R_layer l))
    (hdiff_w : ∀ x ∈ R_plus, DifferentiableAt ℝ w x)
    (hdiff_φ : ∀ x ∈ R_plus, DifferentiableAt ℝ φP x)
    (hφ_sq : IntegrableOn (fun x ↦ lam x * ‖gradient φP x‖ ^ 2) R_plus)
    (hdiff_sq : IntegrableOn (fun x ↦ lam x * ‖gradient (w - φP) x‖ ^ 2) R_plus)
    (hmix : IntegrableOn (fun x ↦ lam x * ⟪gradient φP x, gradient (w - φP) x⟫_ℝ) R_plus) :
    (∫ x in R_plus, lam x * ‖gradient w x‖ ^ 2) =
      (∫ x in R_plus, lam x * ‖gradient φP x‖ ^ 2) +
        (∫ x in R_plus, lam x * ‖gradient (w - φP) x‖ ^ 2) ∧
    (∫ x in R_plus, lam x * ‖gradient φP x‖ ^ 2) ≤
      ∫ x in R_plus, lam x * ‖gradient w x‖ ^ 2 := by
  have horth := isGalerkinAvgCellSolutionOn_dirichlet_orthogonality
    hsol hw_test hw_con hw_int hφ_int
  have hpyth := integral_weighted_norm_sq_pythagorean
    hdiff_w hdiff_φ hR_meas hφ_sq hdiff_sq hmix horth
  have hnonneg : 0 ≤ ∫ x in R_plus, lam x * ‖gradient (w - φP) x‖ ^ 2 :=
    MeasureTheory.setIntegral_nonneg hR_meas fun x hx ↦
      mul_nonneg (hlam x hx) (sq_nonneg _)
  exact ⟨hpyth, by linarith⟩

/-- **Constrained Dirichlet-energy orthogonality for `IsGalerkinGradCellSolutionOn`.** If
$\phi_i^{p,m}$ solves the gradient cell problem, $w$ satisfies the same gradient constraints on
every layer $R_\omega^l$, and $w - \phi_i^{p,m} \in V_{\mathrm{test}}$, then
$\int_{R_\omega^+} \lambda \langle \nabla \phi_i^{p,m}, \nabla(w - \phi_i^{p,m}) \rangle = 0$. -/
theorem isGalerkinGradCellSolutionOn_dirichlet_orthogonality {I : Fin N → Set ℝ}
    {R_layer : Fin L → Set (EuclideanSpace ℝ (Fin d))}
    {R_plus : Set (EuclideanSpace ℝ (Fin d))}
    {l₀ : Fin L} {c lam : EuclideanSpace ℝ (Fin d) → ℝ}
    {V_test : Set (EuclideanSpace ℝ (Fin d) → ℝ)}
    {φPGrad w : EuclideanSpace ℝ (Fin d) → ℝ}
    {βGrad : Fin N → Fin L → ℝ} {x_tilde : Fin N → ℝ} {i : Fin N} {m : Fin d}
    (hsol : IsGalerkinGradCellSolutionOn I R_layer R_plus l₀ c lam V_test φPGrad βGrad x_tilde i m)
    (hw_test : w - φPGrad ∈ V_test)
    (hw_con : ∀ j l, (∫ x in R_layer l, w x * continuumIndicator I j (c x)) =
      (if i = j then 1 else 0) *
        ∫ x in R_layer l, (x m - x_tilde j) * continuumIndicator I j (c x))
    (hw_int : ∀ j l, IntegrableOn (fun x ↦ w x * continuumIndicator I j (c x)) (R_layer l))
    (hφ_int : ∀ j l, IntegrableOn (fun x ↦ φPGrad x * continuumIndicator I j (c x)) (R_layer l)) :
    ∫ x in R_plus, lam x * ⟪gradient φPGrad x, gradient (w - φPGrad) x⟫_ℝ = 0 :=
  integral_weighted_inner_gradient_eq_zero_of_cell (hsol.1 (w - φPGrad) hw_test)
    (fun j l ↦ by rw [hw_con j l, hsol.2.1 j l]) hw_int hφ_int

/-- **Constrained Dirichlet-energy Pythagorean identity and optimality for
`IsGalerkinGradCellSolutionOn`.** For any admissible competitor $w$ satisfying the same layer
gradient constraints with $w - \phi_i^{p,m} \in V_{\mathrm{test}}$ and $\lambda \ge 0$ on
$R_\omega^+$, the energy splits orthogonally and $\phi_i^{p,m}$ minimizes weighted Dirichlet
energy. -/
theorem isGalerkinGradCellSolutionOn_dirichlet_pythagorean {I : Fin N → Set ℝ}
    {R_layer : Fin L → Set (EuclideanSpace ℝ (Fin d))}
    {R_plus : Set (EuclideanSpace ℝ (Fin d))}
    (hR_meas : MeasurableSet R_plus)
    {l₀ : Fin L} {c lam : EuclideanSpace ℝ (Fin d) → ℝ} (hlam : ∀ x ∈ R_plus, 0 ≤ lam x)
    {V_test : Set (EuclideanSpace ℝ (Fin d) → ℝ)}
    {φPGrad w : EuclideanSpace ℝ (Fin d) → ℝ}
    {βGrad : Fin N → Fin L → ℝ} {x_tilde : Fin N → ℝ} {i : Fin N} {m : Fin d}
    (hsol : IsGalerkinGradCellSolutionOn I R_layer R_plus l₀ c lam V_test φPGrad βGrad x_tilde i m)
    (hw_test : w - φPGrad ∈ V_test)
    (hw_con : ∀ j l, (∫ x in R_layer l, w x * continuumIndicator I j (c x)) =
      (if i = j then 1 else 0) *
        ∫ x in R_layer l, (x m - x_tilde j) * continuumIndicator I j (c x))
    (hw_int : ∀ j l, IntegrableOn (fun x ↦ w x * continuumIndicator I j (c x)) (R_layer l))
    (hφ_int : ∀ j l, IntegrableOn (fun x ↦ φPGrad x * continuumIndicator I j (c x)) (R_layer l))
    (hdiff_w : ∀ x ∈ R_plus, DifferentiableAt ℝ w x)
    (hdiff_φ : ∀ x ∈ R_plus, DifferentiableAt ℝ φPGrad x)
    (hφ_sq : IntegrableOn (fun x ↦ lam x * ‖gradient φPGrad x‖ ^ 2) R_plus)
    (hdiff_sq : IntegrableOn (fun x ↦ lam x * ‖gradient (w - φPGrad) x‖ ^ 2) R_plus)
    (hmix : IntegrableOn (fun x ↦ lam x * ⟪gradient φPGrad x, gradient (w - φPGrad) x⟫_ℝ) R_plus) :
    (∫ x in R_plus, lam x * ‖gradient w x‖ ^ 2) =
      (∫ x in R_plus, lam x * ‖gradient φPGrad x‖ ^ 2) +
        (∫ x in R_plus, lam x * ‖gradient (w - φPGrad) x‖ ^ 2) ∧
    (∫ x in R_plus, lam x * ‖gradient φPGrad x‖ ^ 2) ≤
      ∫ x in R_plus, lam x * ‖gradient w x‖ ^ 2 := by
  have horth := isGalerkinGradCellSolutionOn_dirichlet_orthogonality
    hsol hw_test hw_con hw_int hφ_int
  have hpyth := integral_weighted_norm_sq_pythagorean
    hdiff_w hdiff_φ hR_meas hφ_sq hdiff_sq hmix horth
  have hnonneg : 0 ≤ ∫ x in R_plus, lam x * ‖gradient (w - φPGrad) x‖ ^ 2 :=
    MeasureTheory.setIntegral_nonneg hR_meas fun x hx ↦
      mul_nonneg (hlam x hx) (sq_nonneg _)
  exact ⟨hpyth, by linarith⟩

/-- **Multiplier–energy identity for `IsGalerkinAvgCellSolutionOn`.** When $(\phi_i^p)_i$ solve
`IsGalerkinAvgCellSolutionOn` with $\phi_k^p \in V_{\mathrm{test}}$ and positive layer continuum
volumes, $\int_{R_\omega^+} \lambda \langle \nabla \phi_i^p, \nabla \phi_k^p \rangle =
\sum_l \beta_{ik}^l$. -/
theorem sum_beta_eq_integral_inner_of_isGalerkinAvgCellSolutionOn {I : Fin N → Set ℝ}
    {R_layer : Fin L → Set (EuclideanSpace ℝ (Fin d))}
    {R_plus : Set (EuclideanSpace ℝ (Fin d))}
    {c lam : EuclideanSpace ℝ (Fin d) → ℝ}
    {V_test : Set (EuclideanSpace ℝ (Fin d) → ℝ)}
    {φP : Fin N → EuclideanSpace ℝ (Fin d) → ℝ}
    {β : Fin N → Fin N → Fin L → ℝ}
    (hsol : ∀ i, IsGalerkinAvgCellSolutionOn I R_layer R_plus c lam V_test (φP i) (β i) i)
    (hvol : ∀ j l, continuumVolume I (R_layer l) c j ≠ 0)
    {i k : Fin N} (hk : φP k ∈ V_test) :
    (∑ l : Fin L, β i k l) = ∫ x in R_plus, lam x * ⟪gradient (φP i) x, gradient (φP k) x⟫_ℝ := by
  have htest := (hsol i).1 (φP k) hk
  have hcon : ∀ j l, (∫ x in R_layer l, continuumIndicator I j (c x) * φP k x) =
      (if k = j then 1 else 0) * continuumVolume I (R_layer l) c j := fun j l ↦ by
    have hmul : (fun x ↦ continuumIndicator I j (c x) * φP k x) =
        fun x ↦ φP k x * continuumIndicator I j (c x) := by
      ext x; ring
    rw [hmul]
    exact (hsol k).2 j l
  simp_rw [hcon] at htest
  have hcollapse : (∑ j : Fin N, ∑ l : Fin L,
      (β i j l / continuumVolume I (R_layer l) c j) *
        ((if k = j then 1 else 0) * continuumVolume I (R_layer l) c j)) =
      ∑ l : Fin L, β i k l := by
    rw [Finset.sum_eq_single k]
    · simp only [↓reduceIte, one_mul]
      exact Finset.sum_congr rfl fun l _ ↦ div_mul_cancel₀ _ (hvol k l)
    · intro j _ hjk
      simp [hjk.symm]
    · intro hk_mem; exact absurd (Finset.mem_univ k) hk_mem
  rw [hcollapse, sub_eq_zero] at htest
  exact htest.symm

/-- **Symmetry and diagonal nonnegativity of layer-summed multipliers.** Under the hypotheses of
`sum_beta_eq_integral_inner_of_isGalerkinAvgCellSolutionOn`, $\sum_l \beta_{ik}^l =
\sum_l \beta_{ki}^l$, and $\sum_l \beta_{ii}^l \ge 0$ when $\lambda \ge 0$ on $R_\omega^+$. -/
theorem sum_beta_symm_and_nonneg {I : Fin N → Set ℝ}
    {R_layer : Fin L → Set (EuclideanSpace ℝ (Fin d))}
    {R_plus : Set (EuclideanSpace ℝ (Fin d))}
    (hR_meas : MeasurableSet R_plus)
    {c lam : EuclideanSpace ℝ (Fin d) → ℝ} (hlam : ∀ x ∈ R_plus, 0 ≤ lam x)
    {V_test : Set (EuclideanSpace ℝ (Fin d) → ℝ)}
    {φP : Fin N → EuclideanSpace ℝ (Fin d) → ℝ}
    {β : Fin N → Fin N → Fin L → ℝ}
    (hsol : ∀ i, IsGalerkinAvgCellSolutionOn I R_layer R_plus c lam V_test (φP i) (β i) i)
    (hvol : ∀ j l, continuumVolume I (R_layer l) c j ≠ 0)
    (hmem : ∀ k, φP k ∈ V_test) :
    (∀ i k, (∑ l : Fin L, β i k l) = ∑ l : Fin L, β k i l) ∧
    (∀ i, 0 ≤ ∑ l : Fin L, β i i l) := by
  refine ⟨fun i k ↦ ?_, fun i ↦ ?_⟩
  · rw [sum_beta_eq_integral_inner_of_isGalerkinAvgCellSolutionOn hsol hvol (hmem k),
      sum_beta_eq_integral_inner_of_isGalerkinAvgCellSolutionOn hsol hvol (hmem i)]
    refine MeasureTheory.setIntegral_congr_fun hR_meas fun x _ ↦ ?_
    rw [real_inner_comm]
  · rw [sum_beta_eq_integral_inner_of_isGalerkinAvgCellSolutionOn hsol hvol (hmem i)]
    exact MeasureTheory.setIntegral_nonneg hR_meas fun x hx ↦
      mul_nonneg (hlam x hx) (real_inner_self_nonneg)

/-- **Partition-of-unity constraint sum.** If each $\phi_i^p$ satisfies the average continuum
constraints on layer $R_\omega^l$ and is integrable against $\psi_j^l(c)$, then
$\int_{R_\omega^l} (\sum_i \phi_i^p) \psi_j^l(c) = \int_{R_\omega^l} \psi_j^l(c)$. -/
theorem integral_sum_phi_mul_indicator {I : Fin N → Set ℝ}
    {R_layer : Fin L → Set (EuclideanSpace ℝ (Fin d))}
    {c : EuclideanSpace ℝ (Fin d) → ℝ}
    {φP : Fin N → EuclideanSpace ℝ (Fin d) → ℝ}
    (hcon : ∀ i j l, (∫ x in R_layer l, φP i x * continuumIndicator I j (c x)) =
      (if i = j then 1 else 0) * continuumVolume I (R_layer l) c j)
    (hint : ∀ i j l, IntegrableOn (fun x ↦ φP i x * continuumIndicator I j (c x)) (R_layer l))
    (j : Fin N) (l : Fin L) :
    (∫ x in R_layer l, (∑ i : Fin N, φP i x) * continuumIndicator I j (c x)) =
      continuumVolume I (R_layer l) c j := by
  have hfun : (fun x ↦ (∑ i : Fin N, φP i x) * continuumIndicator I j (c x)) =
      fun x ↦ ∑ i : Fin N, φP i x * continuumIndicator I j (c x) := by
    ext x; rw [Finset.sum_mul]
  rw [hfun, MeasureTheory.integral_finsetSum Finset.univ fun i _ ↦ hint i j l]
  simp_rw [hcon, ← Finset.sum_mul]
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ hij; simp [hij]
  · intro hj; exact absurd (Finset.mem_univ j) hj

/-- **Neumann multiplier zero-sum for average basis.** When $1 \in V_{\mathrm{test}}$ and all
layer continuum volumes are nonzero, the multipliers $\beta_{ij}^l$ of `IsGalerkinAvgCellSolutionOn`
satisfy $\sum_{j,l} \beta_{ij}^l = 0$. -/
theorem sum_beta_eq_zero_of_isGalerkinAvgCellSolutionOn {I : Fin N → Set ℝ}
    {R_layer : Fin L → Set (EuclideanSpace ℝ (Fin d))}
    {R_plus : Set (EuclideanSpace ℝ (Fin d))}
    {c lam : EuclideanSpace ℝ (Fin d) → ℝ}
    {V_test : Set (EuclideanSpace ℝ (Fin d) → ℝ)}
    {φP : EuclideanSpace ℝ (Fin d) → ℝ} {β : Fin N → Fin L → ℝ} {i : Fin N}
    (hsol : IsGalerkinAvgCellSolutionOn I R_layer R_plus c lam V_test φP β i)
    (hone : (fun _ : EuclideanSpace ℝ (Fin d) ↦ (1 : ℝ)) ∈ V_test)
    (hvol : ∀ j l, continuumVolume I (R_layer l) c j ≠ 0) :
    ∑ j : Fin N, ∑ l : Fin L, β j l = 0 := by
  have htest := hsol.1 (fun _ ↦ 1) hone
  have hgrad : ∀ x, gradient (fun _ : EuclideanSpace ℝ (Fin d) ↦ (1 : ℝ)) x = 0 := fun _ ↦
    gradient_fun_const _ _
  simp_rw [hgrad, inner_zero_right, mul_zero, MeasureTheory.integral_zero, zero_sub, neg_eq_zero,
    mul_one, ← continuumVolume_def] at htest
  have hcancel : (∑ j : Fin N, ∑ l : Fin L,
      (β j l / continuumVolume I (R_layer l) c j) * continuumVolume I (R_layer l) c j) =
      ∑ j : Fin N, ∑ l : Fin L, β j l :=
    Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun l _ ↦ div_mul_cancel₀ _ (hvol j l)
  rwa [hcancel] at htest

/-- **Neumann multiplier zero-sum for gradient basis.** When $1 \in V_{\mathrm{test}}$ and all
layer continuum volumes are nonzero, the multipliers $\beta_{ij}^{ml}$ of
`IsGalerkinGradCellSolutionOn` satisfy $\sum_{j,l} \beta_{ij}^{ml} = 0$. -/
theorem sum_betaGrad_eq_zero_of_isGalerkinGradCellSolutionOn {I : Fin N → Set ℝ}
    {R_layer : Fin L → Set (EuclideanSpace ℝ (Fin d))}
    {R_plus : Set (EuclideanSpace ℝ (Fin d))}
    {l₀ : Fin L} {c lam : EuclideanSpace ℝ (Fin d) → ℝ}
    {V_test : Set (EuclideanSpace ℝ (Fin d) → ℝ)}
    {φPGrad : EuclideanSpace ℝ (Fin d) → ℝ}
    {βGrad : Fin N → Fin L → ℝ} {x_tilde : Fin N → ℝ} {i : Fin N} {m : Fin d}
    (hsol : IsGalerkinGradCellSolutionOn I R_layer R_plus l₀ c lam V_test φPGrad βGrad x_tilde i m)
    (hone : (fun _ : EuclideanSpace ℝ (Fin d) ↦ (1 : ℝ)) ∈ V_test)
    (hvol : ∀ j l, continuumVolume I (R_layer l) c j ≠ 0) :
    ∑ j : Fin N, ∑ l : Fin L, βGrad j l = 0 := by
  have htest := hsol.1 (fun _ ↦ 1) hone
  have hgrad : ∀ x, gradient (fun _ : EuclideanSpace ℝ (Fin d) ↦ (1 : ℝ)) x = 0 := fun _ ↦
    gradient_fun_const _ _
  simp_rw [hgrad, inner_zero_right, mul_zero, MeasureTheory.integral_zero, zero_sub, neg_eq_zero,
    mul_one, ← continuumVolume_def] at htest
  have hcancel : (∑ j : Fin N, ∑ l : Fin L,
      (βGrad j l / continuumVolume I (R_layer l) c j) * continuumVolume I (R_layer l) c j) =
      ∑ j : Fin N, ∑ l : Fin L, βGrad j l :=
    Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun l _ ↦ div_mul_cancel₀ _ (hvol j l)
  rwa [hcancel] at htest

end OversampledCellProblems

/-! ### Fine-scale variational pressure formulation and RVE quadrature -/

section VariationalAndQuadrature

variable {d B : ℕ}

/-- **Fine-scale variational pressure formulation.** If `IsPrimalDarcyFlowOn mob f c p Ω` holds on
an open set $\Omega \subseteq \mathbb{R}^d$ and the Darcy flux
$F(x) = \lambda(c(x), x)(\nabla p(x) - c(x) e_1)$ is $C^1$ on $\Omega$, then for every test
function $q \in \mathcal{D}(\Omega, \mathbb{R})$ (with $\lambda(c, \cdot)\langle \nabla p,
\nabla q \rangle$ and $\lambda(c, \cdot) c \langle e_1, \nabla q \rangle$ integrable on $\Omega$),
$\int_\Omega \lambda(c, x)\langle \nabla p(x), \nabla q(x) \rangle -
\int_\Omega \lambda(c, x) c(x) \langle e_1, \nabla q(x) \rangle = \int_\Omega f(x) q(x)$. -/
theorem isPrimalDarcyFlowOn_weak_variational [NeZero d]
    {mob : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {f c p : EuclideanSpace ℝ (Fin d) → ℝ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hpde : IsPrimalDarcyFlowOn mob f c p (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hflux : ContDiffOn ℝ 1
      (fun x ↦ mob (c x) x • (gradient p x - c x • gravityUnitVec d))
      (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (q : 𝓓(Ω, ℝ))
    (hint₁ : IntegrableOn
      (fun x ↦ mob (c x) x * ⟪gradient p x, gradient (q : EuclideanSpace ℝ (Fin d) → ℝ) x⟫_ℝ)
      (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hint₂ : IntegrableOn
      (fun x ↦ mob (c x) x * c x *
        ⟪gravityUnitVec d, gradient (q : EuclideanSpace ℝ (Fin d) → ℝ) x⟫_ℝ)
      (Ω : Set (EuclideanSpace ℝ (Fin d)))) :
    (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
      mob (c x) x * ⟪gradient p x, gradient (q : EuclideanSpace ℝ (Fin d) → ℝ) x⟫_ℝ) -
    (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
      mob (c x) x * c x *
        ⟪gravityUnitVec d, gradient (q : EuclideanSpace ℝ (Fin d) → ℝ) x⟫_ℝ) =
    ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), f x * (q : EuclideanSpace ℝ (Fin d) → ℝ) x := by
  let F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun x ↦ mob (c x) x • (gradient p x - c x • gravityUnitVec d)
  have hpde_neg : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin d))),
      -TauCeti.PDE.pointwiseDiv F x = f x := fun x hx ↦
    ((isPrimalDarcyFlowOn_iff_neg_pointwiseDiv.mp hpde) x hx).2.2
  have hF_loc : LocallyIntegrableOn (fderiv ℝ F) (Ω : Set (EuclideanSpace ℝ (Fin d))) volume :=
    (hflux.continuousOn_fderiv_of_isOpen Ω.isOpen le_rfl).locallyIntegrableOn Ω.isOpen.measurableSet
  have hF_diff : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin d))), DifferentiableAt ℝ F x :=
    fun x hx ↦ (hflux.differentiableOn one_ne_zero).differentiableAt (Ω.isOpen.mem_nhds hx)
  have hweak : TauCeti.HasWeakFDerivOn volume Ω F (fderiv ℝ F) :=
    TauCeti.hasWeakFDerivOn_of_differentiableOn hF_loc hF_diff
  have hibp := hweak.integral_inner_gradient_eq_neg_integral_smul_trace q
  have hlhs : ∫ x, ⟪gradient (q : EuclideanSpace ℝ (Fin d) → ℝ) x, F x⟫_ℝ =
      (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
        mob (c x) x * ⟪gradient p x, gradient (q : EuclideanSpace ℝ (Fin d) → ℝ) x⟫_ℝ) -
      (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
        mob (c x) x * c x *
          ⟪gravityUnitVec d, gradient (q : EuclideanSpace ℝ (Fin d) → ℝ) x⟫_ℝ) := by
    have hset_eq : (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
        ⟪gradient (q : EuclideanSpace ℝ (Fin d) → ℝ) x, F x⟫_ℝ) =
        ∫ x, ⟪gradient (q : EuclideanSpace ℝ (Fin d) → ℝ) x, F x⟫_ℝ := by
      refine MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ ?_
      rw [TauCeti.gradient_of_notMem_tsupport fun hm ↦ hx (q.tsupport_subset hm), inner_zero_left]
    rw [← hset_eq]
    have hsub_eq : (fun x ↦ ⟪gradient (q : EuclideanSpace ℝ (Fin d) → ℝ) x, F x⟫_ℝ) =
        fun x ↦ mob (c x) x * ⟪gradient p x, gradient (q : EuclideanSpace ℝ (Fin d) → ℝ) x⟫_ℝ -
          mob (c x) x * c x *
            ⟪gravityUnitVec d, gradient (q : EuclideanSpace ℝ (Fin d) → ℝ) x⟫_ℝ := by
      ext x
      simp only [F, inner_smul_right, inner_sub_right]
      rw [real_inner_comm (gradient (q : EuclideanSpace ℝ (Fin d) → ℝ) x) (gradient p x),
        real_inner_comm (gradient (q : EuclideanSpace ℝ (Fin d) → ℝ) x) (gravityUnitVec d)]
      ring
    rw [hsub_eq, MeasureTheory.integral_sub hint₁ hint₂]
  have hrhs : -∫ x, (q : EuclideanSpace ℝ (Fin d) → ℝ) x •
      LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d)) (fderiv ℝ F x :
        EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) =
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
        f x * (q : EuclideanSpace ℝ (Fin d) → ℝ) x := by
    rw [← TauCeti.setIntegral_smul_eq_integral_smul q, ← MeasureTheory.integral_neg]
    refine MeasureTheory.setIntegral_congr_fun Ω.isOpen.measurableSet fun x hx ↦ ?_
    rw [smul_eq_mul, ← mul_neg, ← TauCeti.PDE.pointwiseDiv_apply, hpde_neg x hx, mul_comm]
  rw [← hlhs, hibp, hrhs]

/-- **RVE coarse-block partition sum identity.** If pairwise disjoint measurable coarse blocks
$(\omega_b)_{b : \mathrm{Fin}\;B}$ cover $\Omega$ and each RVE $R_b = \omega_b$ has nonzero real
Lebesgue volume, then $\sum_b \frac{|\omega_b|}{|R_b|} \int_{R_b} g = \int_\Omega g$. -/
theorem sum_rve_ratio_mul_integral_eq_integral {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {ω_blk R : Fin B → Set (EuclideanSpace ℝ (Fin d))} {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hcov : (⋃ b : Fin B, ω_blk b) = Ω)
    (hmeas : ∀ b, MeasurableSet (ω_blk b))
    (hdisj : Pairwise (Disjoint on ω_blk))
    (hrve : ∀ b, R b = ω_blk b)
    (hvol : ∀ b, volume.real (R b) ≠ 0)
    (hint : ∀ b, IntegrableOn g (ω_blk b)) :
    (∑ b : Fin B, (volume.real (ω_blk b) / volume.real (R b)) * ∫ x in R b, g x) =
      ∫ x in Ω, g x := by
  have hterm : ∀ b : Fin B,
      (volume.real (ω_blk b) / volume.real (R b)) * ∫ x in R b, g x =
        ∫ x in ω_blk b, g x := fun b ↦ by
    have hvb : volume.real (ω_blk b) ≠ 0 := by simpa [hrve b] using hvol b
    rw [hrve b, div_self hvb, one_mul]
  simp_rw [hterm]
  rw [← MeasureTheory.integral_iUnion_fintype hmeas hdisj hint, hcov]

end VariationalAndQuadrature

/-! ### Effective Galerkin properties and macroscopic pressure PDE derivation -/


end Papers.arxiv_2511_11874
