module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shuli Chen, Maarten V. de Hoop, Youjun
   Deng, Ching-Lung Lin, Gen Nakamura, "Clustered Eigenvalue Problem for Glassy State Relaxation
   and Its Inverse Problem", arXiv:2509.16714, https://arxiv.org/abs/2509.16714v1, DOI:
   https://doi.org/10.1137/25m1767315. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Splits
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.RingTheory.Polynomial.Vieta

/-!
# Extended Burgers Model Viscoacoustic Operator and Reduced Spectral Problem

This module formalizes the relaxation kernels, Volterra memory calculus, spatial Sturm--Liouville
boundary value problem, augmented first-order partial differential operator, characteristic and
limit polynomials, and reduced block-matrix eigenvalue equivalence for the one-dimensional
viscoacoustic wave equation associated with the extended Burgers model (EBM) on $(0, \pi / 2)$
(`arXiv:2509.16714v1`, `Loreti_problem_submitted_version.tex`).

## Main declarations

* `stretchedRelaxation`: stretched-exponential relaxation function
  $G(t) = \exp(-(t / \tau)^\beta)$.
* `pronySeries`, `pronyZeroModulus`: finite Prony-series relaxation kernel
  $\sum_{i=1}^N s_i e^{-r_i t}$ and zero-time relaxation modulus $h = \sum_{i=1}^N b_i / r_i$.
* `pronyMemoryIntegral`: exponential Volterra memory integral
  $I(r)(t) = \int_0^t e^{-r(t - \tau)} g(\tau)\,d\tau$, with Volterra integration by parts
  (`prony_volterra_ibp`, `prony_volterra_ibp_eq_motion1`), equations-of-motion equivalence
  (`ebm_motion1_eq_motion2`, `ebm_pde_motion1_iff_motion2`), memory ODE
  (`hasDerivAt_pronyMemoryIntegral`), and quasi-static equivalence
  (`ebm_quasistatic_system_iff`).
* `ebmModeFreq`, `ebmSpatialEigenvalue`, `ebmSpatialMode`,
  `IsEbmSpatialEigenpair`: odd spatial mode frequencies $2k - 1$, spatial Laplacian
  eigenvalues $-(2k - 1)^2$, spatial sine modes $\sin((2k - 1)x)$, and the mixed
  Dirichlet--Neumann boundary value eigenpair predicate on $(0, \pi / 2)$.
* `ebmAugmentedOp`, `ebmModeEigenvector`, `ebmSpatialEigenfunction`: the
  $(N + 2)$-component augmented spatial differential operator $A_{N+2}$ and its explicit
  mode-indexed complex eigenvectors and spatial eigenfunctions.
* `pronyLinearProd`, `pronyEraseProd`, `ebmLimitPoly`,
  `ebmCharPoly`: the monic linear-factor product $\prod_{j=1}^N (X + r_j)$, single-factor
  erasure products $\prod_{j \neq i} (X + r_j)$, the $k \to \infty$ limit polynomial $P_N$, and the
  mode-$k$ characteristic polynomial $P_N^k$.
* `ebmReducedMatrix`, `charpoly_ebmReducedMatrix`,
  `charpoly_ebmReducedMatrix_eq_C_mul_ebmCharPoly`,
  `ebmReducedMatrix_mulVec_ebmModeEigenvector`,
  `exists_eigenvector_ebmReducedMatrix_iff`,
  `ebmAugmentedOp_ebmSpatialEigenfunction`,
  `contDiff_ebmSpatialEigenfunction`,
  `exists_quasistatic_mode_iff_aeval_ebmLimitPoly_eq_zero`: the $(N + 2) \times (N + 2)$ reduced
  real matrix $A_{N+2}^k$, its exact characteristic polynomial via the Schur complement, smoothness
  of spatial eigenfunctions, the equivalence between roots of $P_N^k$, complex eigenvectors of
  $A_{N+2}^k$, and boundary-compliant spatial eigenfunctions of $A_{N+2}$, and the quasi-static
  eigenmode characterization via $P_N$.

## Source correspondence

* Stretched exponential and Prony series (`\eqref{s_ exp_func}`, `\eqref{Prony}`,
  `\eqref{r's order}`): `stretchedRelaxation`, `pronySeries`, `pronyZeroModulus`,
  `stretchedRelaxation_strictAntiOn`, `pronySeries_strictAnti`.
* Viscoacoustic Volterra integration by parts, memory ODE, and quasi-static reduction
  (`\eqref{IBP}`, `\eqref{motion1}`, `\eqref{motion2}`, `\eqref{n1.3}`, `\eqref{n1.4}`,
  `\eqref{2.12}`, `\eqref{2.13}`): `pronyMemoryIntegral`, `prony_volterra_ibp`,
  `prony_volterra_ibp_eq_motion1`, `ebm_motion1_eq_motion2`, `ebm_pde_motion1_iff_motion2`,
  `hasDerivAt_pronyMemoryIntegral`, `ebm_quasistatic_system_iff`,
  `exists_quasistatic_mode_iff_aeval_ebmLimitPoly_eq_zero`.
* Spatial boundary value problem and mode decomposition (`\eqref{domain of A}`, `\eqref{n2.2}`,
  `\eqref{n2.3}`, `\eqref{n2.4}`, `\eqref{n1.5}`--`\eqref{n1.7}`): `ebmModeFreq`,
  `ebmSpatialEigenvalue`, `ebmSpatialMode`, `IsEbmSpatialEigenpair`,
  `isEbmSpatialEigenpair_ebmSpatialMode`, `ebmAugmentedOp`, `ebmModeEigenvector`,
  `ebmSpatialEigenfunction`, `contDiff_ebmSpatialEigenfunction`.
* Characteristic and limit polynomials (`\eqref{n3.1}`--`\eqref{n3.3}`, `\eqref{char_poly}`,
  `\eqref{n4.1}`, `\eqref{n4.8}`, `\eqref{n5.1}`, `\eqref{i7.3}`): `pronyLinearProd`,
  `pronyEraseProd`, `ebmLimitPoly`, `ebmCharPoly`,
  `ebmCharPoly_eq_ebmLimitPoly_add`, `eval_ebmLimitPoly_neg_rate`,
  `eval_ebmCharPoly_neg_rate`, `coeff_ebmLimitPoly_pred`,
  `coeff_ebmCharPoly_add_one`.
* Reduced matrix characteristic polynomial and spectral equivalence (`\eqref{new1.7}`,
  `\eqref{n1.8}`--`\eqref{n1.10}`, `\eqref{n3.1}`, `\eqref{n3.2}`): `ebmReducedMatrix`,
  `charpoly_ebmReducedMatrix`, `charpoly_ebmReducedMatrix_eq_C_mul_ebmCharPoly`,
  `ebmReducedMatrix_mulVec_ebmModeEigenvector`,
  `exists_eigenvector_ebmReducedMatrix_iff`,
  `ebmAugmentedOp_ebmSpatialEigenfunction`.

## Formalization Notes

* Display equation `\eqref{n1.5}` (line 185 of `Loreti_problem_submitted_version.tex`) contains a
  typographical sign $+ \sum_{i=1}^N b_i w_i$ in the $v'$-component, whereas `\eqref{motion2}`,
  `\eqref{n1.3}`, `\eqref{n1.8}`, `\eqref{n3.1}`, `\eqref{2.12}`, and `\eqref{2.13}` consistently
  use $v' = D \xi u - \sum_{i=1}^N b_i w_i$. Both `ebmAugmentedOp` and
  `ebmReducedMatrix` formalize the consistent sign $- \sum_{i=1}^N b_i w_i$.
-/

public section

namespace Papers.arxiv_2509_16714

section
open Real
/-! ### Stretched-exponential and Prony-series relaxation kernels -/

/-- The stretched-exponential relaxation function $G(t) = \exp(-(t / \tau)^\beta)$. -/
noncomputable def stretchedRelaxation (τ β t : ℝ) : ℝ := Real.exp (-((t / τ) ^ β))

theorem stretchedRelaxation_def (τ β t : ℝ) :
    stretchedRelaxation τ β t = Real.exp (-((t / τ) ^ β)) := by rfl

/-- At $t = 0$, the stretched-exponential relaxation function equals $1$ whenever $\beta > 0$. -/
@[simp, grind =]
theorem stretchedRelaxation_zero (τ : ℝ) {β : ℝ} (hβ : 0 < β) :
    stretchedRelaxation τ β 0 = 1 := by
  rw [stretchedRelaxation_def, zero_div, Real.zero_rpow hβ.ne', neg_zero, Real.exp_zero]

/-- The stretched-exponential relaxation function is strictly positive everywhere. -/
theorem stretchedRelaxation_pos (τ β t : ℝ) : 0 < stretchedRelaxation τ β t := Real.exp_pos _

/-- For $\tau > 0$ and $\beta > 0$, `stretchedRelaxation τ β` is strictly decreasing on
$[0, \infty)$. -/
theorem stretchedRelaxation_strictAntiOn {τ β : ℝ} (hτ : 0 < τ) (hβ : 0 < β) :
    StrictAntiOn (stretchedRelaxation τ β) (Set.Ici 0) := fun _ ht₁ _ _ ht ↦ by
  rw [stretchedRelaxation_def, stretchedRelaxation_def]
  exact Real.exp_lt_exp.mpr (neg_lt_neg (Real.rpow_lt_rpow
    (div_nonneg ht₁ hτ.le) (div_lt_div_of_pos_right ht hτ) hβ))

/-- The $N$-term Prony-series relaxation kernel $G(t) = \sum_{i=1}^N s_i \exp(-r_i t)$. -/
noncomputable def pronySeries {N : ℕ} (s r : Fin N → ℝ) (t : ℝ) : ℝ :=
  ∑ i, s i * Real.exp (-(r i * t))

theorem pronySeries_def {N : ℕ} (s r : Fin N → ℝ) (t : ℝ) :
    pronySeries s r t = ∑ i, s i * Real.exp (-(r i * t)) := by rfl

@[simp, grind =]
theorem pronySeries_zero {N : ℕ} (s r : Fin N → ℝ) : pronySeries s r 0 = ∑ i, s i := by
  simp [pronySeries_def]

private lemma hasDerivAt_mul_id (c x : ℝ) : HasDerivAt (fun y : ℝ ↦ c * y) c x := by
  have h := (hasDerivAt_id' x).fun_const_smul c
  rw [smul_eq_mul, mul_one] at h
  exact h

/-- Differentiating a Prony series with weights $s_i$ and rates $r_i$ yields the negative Prony
series with weights $s_i r_i$. -/
theorem hasDerivAt_pronySeries {N : ℕ} (s r : Fin N → ℝ) (t : ℝ) :
    HasDerivAt (pronySeries s r) (-pronySeries (fun i ↦ s i * r i) r t) t := by
  rw [pronySeries_def, ← Finset.sum_neg_distrib]
  refine HasDerivAt.fun_sum fun i _ ↦ ?_
  have h := ((hasDerivAt_mul_id (r i) t).fun_neg).exp.fun_const_smul (s i)
  rw [smul_eq_mul] at h
  convert h using 1; ring

/-- A nonempty Prony series with strictly positive weights is strictly positive everywhere. -/
theorem pronySeries_pos {N : ℕ} (hN : 1 ≤ N) {s : Fin N → ℝ} (hs : ∀ i, 0 < s i)
    (r : Fin N → ℝ) (t : ℝ) : 0 < pronySeries s r t := by
  rw [pronySeries_def]
  exact Finset.sum_pos (fun i _ ↦ mul_pos (hs i) (Real.exp_pos _))
    ⟨⟨0, by omega⟩, Finset.mem_univ _⟩

/-- A nonempty Prony series with strictly positive weights and rates is strictly decreasing. -/
theorem pronySeries_strictAnti {N : ℕ} (hN : 1 ≤ N) {s r : Fin N → ℝ}
    (hs : ∀ i, 0 < s i) (hr : ∀ i, 0 < r i) : StrictAnti (pronySeries s r) := fun _ _ ht ↦ by
  rw [pronySeries_def, pronySeries_def]
  exact Finset.sum_lt_sum_of_nonempty ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ fun i _ ↦
    mul_lt_mul_of_pos_left
      (Real.exp_lt_exp.mpr (neg_lt_neg (mul_lt_mul_of_pos_left ht (hr i)))) (hs i)

/-- The zero-time Prony relaxation modulus $h = \sum_{i=1}^N b_i / r_i$. -/
noncomputable def pronyZeroModulus {N : ℕ} (r b : Fin N → ℝ) : ℝ := ∑ i, b i / r i

theorem pronyZeroModulus_def {N : ℕ} (r b : Fin N → ℝ) : pronyZeroModulus r b = ∑ i, b i / r i := by
  rfl

/-- Evaluating `pronySeries` with weights $b_i / r_i$ at $t = 0$ gives `pronyZeroModulus r b`. -/
theorem pronySeries_div_zero_eq_pronyZeroModulus {N : ℕ} (r b : Fin N → ℝ) :
    pronySeries (fun i ↦ b i / r i) r 0 = pronyZeroModulus r b := by
  rw [pronySeries_zero, pronyZeroModulus_def]

/-- For $N \ge 1$, $r_i > 0$, and $b_i > 0$, `pronyZeroModulus r b` is strictly positive. -/
theorem pronyZeroModulus_pos {N : ℕ} (hN : 1 ≤ N) {r b : Fin N → ℝ}
    (hr : ∀ i, 0 < r i) (hb : ∀ i, 0 < b i) : 0 < pronyZeroModulus r b := by
  rw [pronyZeroModulus_def]
  exact Finset.sum_pos (fun i _ ↦ div_pos (hb i) (hr i)) ⟨⟨0, by omega⟩, Finset.mem_univ _⟩

/-! ### Volterra memory integral, integration by parts, and quasi-static equivalence -/

/-- The exponential Volterra memory integral
$I(r)(t) = \int_0^t \exp(-r (t - \tau)) g(\tau)\,d\tau$. -/
noncomputable def pronyMemoryIntegral (r : ℝ) (g : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ τ in (0 : ℝ)..t, Real.exp (-(r * (t - τ))) * g τ

theorem pronyMemoryIntegral_def (r : ℝ) (g : ℝ → ℝ) (t : ℝ) :
    pronyMemoryIntegral r g t = ∫ τ in (0 : ℝ)..t, Real.exp (-(r * (t - τ))) * g τ := by rfl

@[simp, grind =]
theorem pronyMemoryIntegral_zero (r : ℝ) (g : ℝ → ℝ) : pronyMemoryIntegral r g 0 = 0 := by
  simp [pronyMemoryIntegral_def]

/-- Volterra integration by parts for a Prony-series convolution against $g'$ when $g(0) = 0$. -/
theorem prony_volterra_ibp {N : ℕ} (s r : Fin N → ℝ) {g g' : ℝ → ℝ} {t : ℝ} (hg0 : g 0 = 0)
    (hg : ∀ τ ∈ Set.uIcc 0 t, HasDerivAt g (g' τ) τ) (hg' : ContinuousOn g' (Set.uIcc 0 t)) :
    ∫ τ in (0 : ℝ)..t, pronySeries s r (t - τ) * g' τ =
      pronySeries s r 0 * g t - ∑ i, (s i * r i) * pronyMemoryIntegral (r i) g t := by
  let u : ℝ → ℝ := fun τ ↦ pronySeries s r (t - τ)
  let u' : ℝ → ℝ := fun τ ↦ pronySeries (fun i ↦ s i * r i) r (t - τ)
  have hu : ∀ τ ∈ Set.uIcc 0 t, HasDerivAt u (u' τ) τ := fun τ _ ↦ by
    have hs := (hasDerivAt_const τ t).fun_sub (hasDerivAt_id' τ)
    rw [zero_sub] at hs
    have hcomp := (hasDerivAt_pronySeries s r (t - τ)).scomp τ hs
    rw [Function.comp_def, smul_eq_mul] at hcomp
    convert hcomp using 1; ring
  have hu'_cont : Continuous u' := by unfold u' pronySeries; fun_prop
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hg
    (hu'_cont.intervalIntegrable 0 t) hg'.intervalIntegrable
  change ∫ τ in (0 : ℝ)..t, u τ * g' τ = _
  rw [hibp, show u t = pronySeries s r 0 by simp [u], hg0, mul_zero, sub_zero]
  congr 1
  have hfun : (fun τ ↦ u' τ * g τ) =
      fun τ ↦ ∑ i, (s i * r i) * (Real.exp (-(r i * (t - τ))) * g τ) := by
    ext τ; simp only [u', pronySeries_def, Finset.sum_mul, mul_assoc]
  rw [hfun, intervalIntegral.integral_finsetSum]
  · exact Finset.sum_congr rfl fun i _ ↦ by
      rw [intervalIntegral.integral_const_mul, pronyMemoryIntegral_def]
  · intro i _
    have hci : Continuous fun τ ↦ Real.exp (-(r i * (t - τ))) := by fun_prop
    exact ((hci.continuousOn.mul (fun τ hτ ↦ (hg τ hτ).continuousAt.continuousWithinAt)).const_mul
      (s i * r i)).intervalIntegrable

/-- Integration by parts bridging the rate-convolved Volterra integral directly to the
$G(0) g(t) + \int_0^t G'(t - \tau) g(\tau)\,d\tau$ relaxation form. -/
theorem prony_volterra_ibp_eq_motion1 {N : ℕ} (s r : Fin N → ℝ) {g g' : ℝ → ℝ} {t : ℝ}
    (hg0 : g 0 = 0) (hg : ∀ τ ∈ Set.uIcc 0 t, HasDerivAt g (g' τ) τ)
    (hg' : ContinuousOn g' (Set.uIcc 0 t)) :
    ∫ τ in (0 : ℝ)..t, pronySeries s r (t - τ) * g' τ =
      pronySeries s r 0 * g t +
        ∫ τ in (0 : ℝ)..t, deriv (pronySeries s r) (t - τ) * g τ := by
  rw [prony_volterra_ibp s r hg0 hg hg', sub_eq_add_neg]
  congr 1
  have hfun : (fun τ ↦ deriv (pronySeries s r) (t - τ) * g τ) =
      fun τ ↦ -(∑ i, (s i * r i) * (Real.exp (-(r i * (t - τ))) * g τ)) := by
    ext τ
    rw [(hasDerivAt_pronySeries s r (t - τ)).deriv, pronySeries_def, neg_mul, Finset.sum_mul]
    congr 1
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hfun, intervalIntegral.integral_neg, intervalIntegral.integral_finsetSum]
  · congr 1
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [intervalIntegral.integral_const_mul, pronyMemoryIntegral_def]
  · intro i _
    have hci : Continuous fun τ ↦ Real.exp (-(r i * (t - τ))) := by fun_prop
    exact ((hci.continuousOn.mul (fun τ hτ ↦ (hg τ hτ).continuousAt.continuousWithinAt)).const_mul
      (s i * r i)).intervalIntegrable

/-- Equivalence between the integrated-by-parts relaxation form and the extended Burgers memory
form when $r_i \neq 0$ and $g(0) = 0$. -/
theorem ebm_motion1_eq_motion2 (D : ℝ) {N : ℕ} {r : Fin N → ℝ} (b : Fin N → ℝ)
    (hr : ∀ i, r i ≠ 0) {g g' : ℝ → ℝ} {t : ℝ} (hg0 : g 0 = 0)
    (hg : ∀ τ ∈ Set.uIcc 0 t, HasDerivAt g (g' τ) τ) (hg' : ContinuousOn g' (Set.uIcc 0 t)) :
    (D - pronyZeroModulus r b) * g t +
        ∫ τ in (0 : ℝ)..t, pronySeries (fun i ↦ b i / r i) r (t - τ) * g' τ =
      D * g t - ∑ i, b i * pronyMemoryIntegral (r i) g t := by
  rw [prony_volterra_ibp (fun i ↦ b i / r i) r hg0 hg hg',
    pronySeries_div_zero_eq_pronyZeroModulus]
  have hsum : (∑ i, (b i / r i * r i) * pronyMemoryIntegral (r i) g t) =
      ∑ i, b i * pronyMemoryIntegral (r i) g t :=
    Finset.sum_congr rfl fun i _ ↦ by rw [div_mul_cancel₀ (b i) (hr i)]
  rw [hsum]; ring

/-- Spacetime equivalence at $(t, x)$ between the rate-convolved viscoacoustic wave equation and
the extended Burgers equation of motion under $u(0, \cdot) = 0$. -/
theorem ebm_pde_motion1_iff_motion2 (D : ℝ) {N : ℕ} {r : Fin N → ℝ} (b : Fin N → ℝ)
    (hr : ∀ i, r i ≠ 0) {u : ℝ → ℝ → ℝ} (hu0 : ∀ y, u 0 y = 0) {x t : ℝ} {uxx' : ℝ → ℝ}
    (huxx : ∀ τ ∈ Set.uIcc 0 t, HasDerivAt (fun s ↦ deriv (deriv (u s)) x) (uxx' τ) τ)
    (huxx' : ContinuousOn uxx' (Set.uIcc 0 t)) :
    deriv (deriv (fun τ ↦ u τ x)) t =
        (D - pronyZeroModulus r b) * deriv (deriv (u t)) x +
          ∫ τ in (0 : ℝ)..t, pronySeries (fun i ↦ b i / r i) r (t - τ) * uxx' τ ↔
      deriv (deriv (fun τ ↦ u τ x)) t =
        D * deriv (deriv (u t)) x -
          ∑ i, b i * pronyMemoryIntegral (r i) (fun τ ↦ deriv (deriv (u τ)) x) t := by
  have hg0 : deriv (deriv (u 0)) x = 0 := by simp [funext hu0]
  rw [ebm_motion1_eq_motion2 D b hr hg0 huxx huxx']

/-- For continuous forcing $g$, `pronyMemoryIntegral r g` satisfies $I'(t) = g(t) - r I(t)$. -/
theorem hasDerivAt_pronyMemoryIntegral (r : ℝ) {g : ℝ → ℝ} (hg : Continuous g) (t : ℝ) :
    HasDerivAt (pronyMemoryIntegral r g) (g t - r * pronyMemoryIntegral r g t) t := by
  have hfactor : pronyMemoryIntegral r g =
      fun s ↦ Real.exp (-(r * s)) * ∫ τ in (0 : ℝ)..s, Real.exp (r * τ) * g τ := by
    ext s
    rw [pronyMemoryIntegral_def, ← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun τ _ ↦ by
      rw [show -(r * (s - τ)) = -(r * s) + r * τ by ring, Real.exp_add, mul_assoc]
  have hexp : HasDerivAt (fun s ↦ Real.exp (-(r * s))) (Real.exp (-(r * t)) * (-r)) t :=
    ((hasDerivAt_mul_id r t).fun_neg).exp
  have hint_cont : Continuous fun τ ↦ Real.exp (r * τ) * g τ := by fun_prop
  have hint := (hint_cont.integral_hasStrictDerivAt 0 t).hasDerivAt
  rw [hfactor]
  convert hexp.mul hint using 1
  have hexp_cancel : Real.exp (-(r * t)) * (Real.exp (r * t) * g t) = g t := by
    rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
  rw [hexp_cancel]; ring

/-- Unique solution characterization for the scalar memory ODE $w' = g - r w$ with $w(0) = 0$. -/
theorem eq_pronyMemoryIntegral_of_hasDerivAt (r : ℝ) {g w : ℝ → ℝ} (hg : Continuous g)
    (hw0 : w 0 = 0) (hw : ∀ t, HasDerivAt w (g t - r * w t) t) (t : ℝ) :
    w t = pronyMemoryIntegral r g t := by
  let φ : ℝ → ℝ := fun s ↦ Real.exp (r * s) * (w s - pronyMemoryIntegral r g s)
  have hφ : ∀ s, HasDerivAt φ 0 s := fun s ↦ by
    convert (hasDerivAt_mul_id r s).exp.mul
      ((hw s).fun_sub (hasDerivAt_pronyMemoryIntegral r hg s)) using 1
    ring
  have hconst : φ t = φ 0 :=
    is_const_of_deriv_eq_zero (fun s ↦ (hφ s).differentiableAt) (fun s ↦ (hφ s).deriv) t 0
  have hmul0 : Real.exp (r * t) * (w t - pronyMemoryIntegral r g t) = 0 := by
    simpa only [φ, hw0, pronyMemoryIntegral_zero, sub_self, mul_zero] using hconst
  exact sub_eq_zero.mp ((mul_eq_zero.mp hmul0).resolve_left (Real.exp_ne_zero _))

/-- Equivalence between the coupled first-order memory system and the Volterra quasi-static
equation when $g$ is continuous and $w_i(0) = 0$ for every $i$. -/
theorem ebm_quasistatic_system_iff (D : ℝ) {N : ℕ} (r b : Fin N → ℝ)
    {g : ℝ → ℝ} (hg : Continuous g) {w : Fin N → ℝ → ℝ} (hw0 : ∀ i, w i 0 = 0) :
    ((∀ t, -D * g t + ∑ i, b i * w i t = 0) ∧
        (∀ i t, HasDerivAt (w i) (g t - r i * w i t) t)) ↔
      ((∀ i t, w i t = pronyMemoryIntegral (r i) g t) ∧
        (∀ t, -D * g t + ∑ i, b i * pronyMemoryIntegral (r i) g t = 0)) := by
  refine ⟨fun ⟨halg, hode⟩ ↦ ?_, fun ⟨hw_eq, halg⟩ ↦ ?_⟩
  · have hw_eq : ∀ i t, w i t = pronyMemoryIntegral (r i) g t :=
      fun i t ↦ eq_pronyMemoryIntegral_of_hasDerivAt (r i) hg (hw0 i) (hode i) t
    exact ⟨hw_eq, fun t ↦ by simpa only [hw_eq _ t] using halg t⟩
  · refine ⟨fun t ↦ by simpa only [hw_eq _ t] using halg t, fun i t ↦ ?_⟩
    rw [funext (hw_eq i)]
    exact hasDerivAt_pronyMemoryIntegral (r i) hg t

/-! ### Spatial Sturm--Liouville boundary value problem and mode frequencies -/

/-- The $k$-th spatial mode frequency $\omega_k = 2k - 1$ for $(0, \pi / 2)$ with mixed
Dirichlet--Neumann boundary conditions. -/
def ebmModeFreq (k : ℕ) : ℝ := 2 * (k : ℝ) - 1

theorem ebmModeFreq_def (k : ℕ) : ebmModeFreq k = 2 * (k : ℝ) - 1 := by rfl

/-- For $k \ge 1$, the mode frequency $\omega_k = 2k - 1$ satisfies $1 \le \omega_k$. -/
theorem ebmModeFreq_ge_one {k : ℕ} (hk : 1 ≤ k) : 1 ≤ ebmModeFreq k := by
  have hk' : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk
  rw [ebmModeFreq_def]; linarith

/-- For $k \ge 1$, the mode frequency $\omega_k = 2k - 1$ is strictly positive. -/
theorem ebmModeFreq_pos {k : ℕ} (hk : 1 ≤ k) : 0 < ebmModeFreq k :=
  lt_of_lt_of_le zero_lt_one (ebmModeFreq_ge_one hk)

/-- For $k \ge 1$, the mode frequency $\omega_k = 2k - 1$ is nonzero. -/
theorem ebmModeFreq_ne_zero {k : ℕ} (hk : 1 ≤ k) : ebmModeFreq k ≠ 0 := (ebmModeFreq_pos hk).ne'

/-- The sequence $k \mapsto 2k - 1$ is strictly increasing on $\mathbb{N}$. -/
theorem ebmModeFreq_strictMono : StrictMono ebmModeFreq := fun _ _ hk ↦ by
  have hk' : (_ : ℝ) < (_ : ℝ) := Nat.cast_lt.mpr hk
  rw [ebmModeFreq_def, ebmModeFreq_def]; linarith

/-- The squared mode frequency $k \mapsto (2k - 1)^2$ is strictly increasing for $k \ge 1$. -/
theorem ebmModeFreq_sq_strictMonoOn :
    StrictMonoOn (fun k : ℕ ↦ (ebmModeFreq k) ^ 2) (Set.Ici 1) := fun _ hk₁ _ _ hk ↦
  pow_lt_pow_left₀ (ebmModeFreq_strictMono hk) (ebmModeFreq_pos hk₁).le two_ne_zero

/-- Equality of squared mode frequencies $(2k_1 - 1)^2 = (2k_2 - 1)^2$ for $k_1, k_2 \ge 1$
implies $k_1 = k_2$. -/
theorem ebmModeFreq_sq_injOn {k₁ k₂ : ℕ} (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂)
    (h : (ebmModeFreq k₁) ^ 2 = (ebmModeFreq k₂) ^ 2) : k₁ = k₂ :=
  ebmModeFreq_sq_strictMonoOn.injOn hk₁ hk₂ h

/-- The $k$-th spatial eigenvalue $\eta_k = -(2k - 1)^2$ of $\partial_x^2$ on $(0, \pi / 2)$. -/
def ebmSpatialEigenvalue (k : ℕ) : ℝ := -(ebmModeFreq k) ^ 2

theorem ebmSpatialEigenvalue_def (k : ℕ) : ebmSpatialEigenvalue k = -(ebmModeFreq k) ^ 2 := by rfl

/-- For $k \ge 1$, the spatial eigenvalue $\eta_k = -(2k - 1)^2$ is strictly negative. -/
theorem ebmSpatialEigenvalue_neg {k : ℕ} (hk : 1 ≤ k) : ebmSpatialEigenvalue k < 0 := by
  rw [ebmSpatialEigenvalue_def]; exact neg_lt_zero.mpr (sq_pos_of_pos (ebmModeFreq_pos hk))

/-- The $k$-th spatial eigenmode $u_k(x) = \sin((2k - 1) x)$ on $[0, \pi / 2]$. -/
noncomputable def ebmSpatialMode (k : ℕ) (x : ℝ) : ℝ := Real.sin (ebmModeFreq k * x)

theorem ebmSpatialMode_def (k : ℕ) (x : ℝ) : ebmSpatialMode k x = Real.sin (ebmModeFreq k * x) := by
  rfl

@[simp, grind =]
theorem ebmSpatialMode_zero (k : ℕ) : ebmSpatialMode k 0 = 0 := by simp [ebmSpatialMode_def]

/-- Pointwise `HasDerivAt` formula for `ebmSpatialMode k`. -/
theorem hasDerivAt_ebmSpatialMode (k : ℕ) (x : ℝ) :
    HasDerivAt (ebmSpatialMode k) (ebmModeFreq k * Real.cos (ebmModeFreq k * x)) x := by
  have h := (Real.hasDerivAt_sin (ebmModeFreq k * x)).scomp x (hasDerivAt_mul_id (ebmModeFreq k) x)
  rw [Function.comp_def, smul_eq_mul] at h
  exact h

/-- First spatial derivative of `ebmSpatialMode k`. -/
theorem deriv_ebmSpatialMode (k : ℕ) (x : ℝ) :
    deriv (ebmSpatialMode k) x = ebmModeFreq k * Real.cos (ebmModeFreq k * x) :=
  (hasDerivAt_ebmSpatialMode k x).deriv

/-- Pointwise `HasDerivAt` formula for `deriv (ebmSpatialMode k)`. -/
theorem hasDerivAt_deriv_ebmSpatialMode (k : ℕ) (x : ℝ) :
    HasDerivAt (deriv (ebmSpatialMode k)) (ebmSpatialEigenvalue k * ebmSpatialMode k x) x := by
  rw [funext (deriv_ebmSpatialMode k)]
  have hcos := (Real.hasDerivAt_cos (ebmModeFreq k * x)).scomp x
    (hasDerivAt_mul_id (ebmModeFreq k) x)
  rw [Function.comp_def, smul_eq_mul] at hcos
  have hd2 := hcos.fun_const_smul (ebmModeFreq k)
  rw [smul_eq_mul] at hd2
  convert hd2 using 1
  rw [ebmSpatialEigenvalue_def, ebmSpatialMode_def]; ring

/-- Second spatial derivative identity $\partial_x^2 u_k = \eta_k u_k$. -/
theorem deriv2_ebmSpatialMode (k : ℕ) (x : ℝ) :
    deriv (deriv (ebmSpatialMode k)) x = ebmSpatialEigenvalue k * ebmSpatialMode k x :=
  (hasDerivAt_deriv_ebmSpatialMode k x).deriv

/-- Predicate asserting that $(\eta, u)$ is a $C^2$ nontrivial eigenpair of
$\partial_x^2 u = \eta u$ on $(0, \pi / 2)$ with $u(0) = 0$ and $u'(\pi / 2) = 0$. -/
def IsEbmSpatialEigenpair (η : ℝ) (u : ℝ → ℝ) : Prop :=
  ContDiff ℝ 2 u ∧ (∀ x ∈ Set.Ioo 0 (Real.pi / 2), deriv (deriv u) x - η * u x = 0) ∧
    u 0 = 0 ∧ deriv u (Real.pi / 2) = 0 ∧ ∃ x ∈ Set.Ioo 0 (Real.pi / 2), u x ≠ 0

theorem isEbmSpatialEigenpair_def (η : ℝ) (u : ℝ → ℝ) :
    IsEbmSpatialEigenpair η u ↔
      ContDiff ℝ 2 u ∧ (∀ x ∈ Set.Ioo 0 (Real.pi / 2), deriv (deriv u) x - η * u x = 0) ∧
        u 0 = 0 ∧ deriv u (Real.pi / 2) = 0 ∧ ∃ x ∈ Set.Ioo 0 (Real.pi / 2), u x ≠ 0 := by rfl

@[simp, grind =]
theorem isEbmSpatialEigenpair_iff (η : ℝ) (u : ℝ → ℝ) :
    IsEbmSpatialEigenpair η u ↔
      ContDiff ℝ 2 u ∧ (∀ x ∈ Set.Ioo 0 (Real.pi / 2), deriv (deriv u) x - η * u x = 0) ∧
        u 0 = 0 ∧ deriv u (Real.pi / 2) = 0 ∧ ∃ x ∈ Set.Ioo 0 (Real.pi / 2), u x ≠ 0 := by rfl

/-- At $x = \pi / 2$, the first derivative of `ebmSpatialMode k` vanishes for every $k \ge 1$. -/
theorem deriv_ebmSpatialMode_pi_div_two {k : ℕ} (hk : 1 ≤ k) :
    deriv (ebmSpatialMode k) (Real.pi / 2) = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [deriv_ebmSpatialMode, show ebmModeFreq (m + 1) * (Real.pi / 2) =
    (m : ℝ) * Real.pi + Real.pi / 2 by rw [ebmModeFreq_def]; push_cast; ring,
    Real.cos_add_pi_div_two, Real.sin_nat_mul_pi, neg_zero, mul_zero]

/-- For every $k \ge 1$, `ebmSpatialMode k` does not vanish identically on $(0, \pi / 2)$. -/
theorem exists_ebmSpatialMode_ne_zero {k : ℕ} (hk : 1 ≤ k) :
    ∃ x ∈ Set.Ioo 0 (Real.pi / 2), ebmSpatialMode k x ≠ 0 := by
  have hge := ebmModeFreq_ge_one hk
  have hne := ebmModeFreq_ne_zero hk
  refine ⟨Real.pi / (4 * ebmModeFreq k),
    ⟨div_pos Real.pi_pos (by linarith), div_lt_div_of_pos_left Real.pi_pos two_pos (by linarith)⟩,
    ?_⟩
  rw [ebmSpatialMode_def,
    show ebmModeFreq k * (Real.pi / (4 * ebmModeFreq k)) = Real.pi / 4 by field_simp]
  exact (Real.sin_pos_of_pos_of_lt_pi (div_pos Real.pi_pos (by norm_num))
    (div_lt_self Real.pi_pos (by norm_num))).ne'

/-- Positive witness: for every $k \ge 1$, `(ebmSpatialEigenvalue k, ebmSpatialMode k)` is a valid
spatial eigenpair on $(0, \pi / 2)$. -/
theorem isEbmSpatialEigenpair_ebmSpatialMode {k : ℕ} (hk : 1 ≤ k) :
    IsEbmSpatialEigenpair (ebmSpatialEigenvalue k) (ebmSpatialMode k) :=
  ⟨by unfold ebmSpatialMode; fun_prop, fun x _ ↦ by rw [deriv2_ebmSpatialMode, sub_self],
    ebmSpatialMode_zero k, deriv_ebmSpatialMode_pi_div_two hk, exists_ebmSpatialMode_ne_zero hk⟩

/-- Negative witness: `id` fails the Neumann condition at $\pi / 2$ for $\eta = 0$. -/
theorem not_isEbmSpatialEigenpair_id : ¬ IsEbmSpatialEigenpair 0 id := fun h ↦ by
  have hd := h.2.2.2.1; simp at hd

/-- Negative witness: the zero function is never an eigenpair for any $\eta \in \mathbb{R}$. -/
theorem not_isEbmSpatialEigenpair_zero (η : ℝ) : ¬ IsEbmSpatialEigenpair η 0 := fun h ↦ by
  obtain ⟨_, _, hx⟩ := h.2.2.2.2; exact hx rfl

/-! ### Augmented first-order PDE operator and mode eigenfunctions -/

/-- The $(N + 2)$-component augmented spatial differential operator $A_{N+2}$ acting on complex
spatial profiles $U : (\mathrm{Fin}\,2 \oplus \mathrm{Fin}\,N) \to \mathbb{R} \to \mathbb{C}$, with
components $(v, D \partial_x^2 u - \sum_i b_i w_i, \partial_x^2 u - r_i w_i)$. -/
noncomputable def ebmAugmentedOp (D : ℝ) {N : ℕ} (r b : Fin N → ℝ)
    (U : (Fin 2 ⊕ Fin N) → ℝ → ℂ) (idx : Fin 2 ⊕ Fin N) (x : ℝ) : ℂ :=
  match idx with
  | Sum.inl i =>
    if i = 0 then U (Sum.inl 1) x
    else (D : ℂ) * deriv (deriv (U (Sum.inl 0))) x - ∑ j, (b j : ℂ) * U (Sum.inr j) x
  | Sum.inr i => deriv (deriv (U (Sum.inl 0))) x - (r i : ℂ) * U (Sum.inr i) x

theorem ebmAugmentedOp_def (D : ℝ) {N : ℕ} (r b : Fin N → ℝ)
    (U : (Fin 2 ⊕ Fin N) → ℝ → ℂ) (idx : Fin 2 ⊕ Fin N) (x : ℝ) :
    ebmAugmentedOp D r b U idx x =
      match idx with
      | Sum.inl i =>
        if i = 0 then U (Sum.inl 1) x
        else (D : ℂ) * deriv (deriv (U (Sum.inl 0))) x - ∑ j, (b j : ℂ) * U (Sum.inr j) x
      | Sum.inr i => deriv (deriv (U (Sum.inl 0))) x - (r i : ℂ) * U (Sum.inr i) x := by rfl

@[simp, grind =]
theorem ebmAugmentedOp_inl_zero (D : ℝ) {N : ℕ} (r b : Fin N → ℝ)
    (U : (Fin 2 ⊕ Fin N) → ℝ → ℂ) (x : ℝ) :
    ebmAugmentedOp D r b U (Sum.inl 0) x = U (Sum.inl 1) x := by rfl

@[simp, grind =]
theorem ebmAugmentedOp_inl_one (D : ℝ) {N : ℕ} (r b : Fin N → ℝ)
    (U : (Fin 2 ⊕ Fin N) → ℝ → ℂ) (x : ℝ) :
    ebmAugmentedOp D r b U (Sum.inl 1) x =
      (D : ℂ) * deriv (deriv (U (Sum.inl 0))) x - ∑ j, (b j : ℂ) * U (Sum.inr j) x := by
  simp [ebmAugmentedOp_def]

@[simp, grind =]
theorem ebmAugmentedOp_inr (D : ℝ) {N : ℕ} (r b : Fin N → ℝ)
    (U : (Fin 2 ⊕ Fin N) → ℝ → ℂ) (i : Fin N) (x : ℝ) :
    ebmAugmentedOp D r b U (Sum.inr i) x =
      deriv (deriv (U (Sum.inl 0))) x - (r i : ℂ) * U (Sum.inr i) x := by rfl

/-- Mode-$k$ coefficient vector $(1, z, -(z + r_i)^{-1} (2k - 1)^2)$ in $\mathbb{C}^{2 + N}$. -/
noncomputable def ebmModeEigenvector {N : ℕ} (r : Fin N → ℝ) (k : ℕ) (z : ℂ)
    (idx : Fin 2 ⊕ Fin N) : ℂ :=
  match idx with
  | Sum.inl i => if i = 0 then 1 else z
  | Sum.inr i => -(z + (r i : ℂ))⁻¹ * (ebmModeFreq k : ℂ) ^ 2

theorem ebmModeEigenvector_def {N : ℕ} (r : Fin N → ℝ) (k : ℕ) (z : ℂ) (idx : Fin 2 ⊕ Fin N) :
    ebmModeEigenvector r k z idx =
      match idx with
      | Sum.inl i => if i = 0 then 1 else z
      | Sum.inr i => -(z + (r i : ℂ))⁻¹ * (ebmModeFreq k : ℂ) ^ 2 := by rfl

@[simp, grind =]
theorem ebmModeEigenvector_inl_zero {N : ℕ} (r : Fin N → ℝ) (k : ℕ) (z : ℂ) :
    ebmModeEigenvector r k z (Sum.inl 0) = 1 := by rfl

@[simp, grind =]
theorem ebmModeEigenvector_inl_one {N : ℕ} (r : Fin N → ℝ) (k : ℕ) (z : ℂ) :
    ebmModeEigenvector r k z (Sum.inl 1) = z := by simp [ebmModeEigenvector_def]

@[simp, grind =]
theorem ebmModeEigenvector_inr {N : ℕ} (r : Fin N → ℝ) (k : ℕ) (z : ℂ) (i : Fin N) :
    ebmModeEigenvector r k z (Sum.inr i) = -(z + (r i : ℂ))⁻¹ * (ebmModeFreq k : ℂ) ^ 2 := by rfl

/-- `ebmModeEigenvector r k z` is always nonzero since its first component equals $1$. -/
theorem ebmModeEigenvector_ne_zero {N : ℕ} (r : Fin N → ℝ) (k : ℕ) (z : ℂ) :
    ebmModeEigenvector r k z ≠ 0 := fun h ↦ by
  have h0 := congr_fun h (Sum.inl 0); simp at h0

/-- Mode-$k$ complex spatial profile $U^k(x) = v^k \sin((2k - 1) x)$ for $z \in \mathbb{C}$. -/
noncomputable def ebmSpatialEigenfunction {N : ℕ} (r : Fin N → ℝ) (k : ℕ) (z : ℂ)
    (idx : Fin 2 ⊕ Fin N) (x : ℝ) : ℂ :=
  ebmModeEigenvector r k z idx * (ebmSpatialMode k x : ℂ)

theorem ebmSpatialEigenfunction_def {N : ℕ} (r : Fin N → ℝ) (k : ℕ) (z : ℂ)
    (idx : Fin 2 ⊕ Fin N) (x : ℝ) :
    ebmSpatialEigenfunction r k z idx x =
      ebmModeEigenvector r k z idx * (ebmSpatialMode k x : ℂ) := by rfl

@[simp, grind =]
theorem ebmSpatialEigenfunction_inl_zero {N : ℕ} (r : Fin N → ℝ) (k : ℕ) (z : ℂ) (x : ℝ) :
    ebmSpatialEigenfunction r k z (Sum.inl 0) x = (ebmSpatialMode k x : ℂ) := by
  simp [ebmSpatialEigenfunction_def]

@[simp, grind =]
theorem ebmSpatialEigenfunction_inl_one {N : ℕ} (r : Fin N → ℝ) (k : ℕ) (z : ℂ) (x : ℝ) :
    ebmSpatialEigenfunction r k z (Sum.inl 1) x = z * (ebmSpatialMode k x : ℂ) := by
  simp [ebmSpatialEigenfunction_def]

@[simp, grind =]
theorem ebmSpatialEigenfunction_inr {N : ℕ} (r : Fin N → ℝ) (k : ℕ) (z : ℂ) (i : Fin N) (x : ℝ) :
    ebmSpatialEigenfunction r k z (Sum.inr i) x =
      -(z + (r i : ℂ))⁻¹ * (ebmModeFreq k : ℂ) ^ 2 * (ebmSpatialMode k x : ℂ) := by
  simp [ebmSpatialEigenfunction_def]

end
section
open Polynomial
/-! ### Prony linear products, limit polynomial $P_N$, and characteristic polynomial $P_N^k$ -/

/-- The monic degree-$N$ polynomial $\prod_{j=1}^N (X + r_j)$ over $\mathbb{R}$. -/
noncomputable def pronyLinearProd {N : ℕ} (r : Fin N → ℝ) : ℝ[X] := ∏ j, (X + C (r j))

theorem pronyLinearProd_def {N : ℕ} (r : Fin N → ℝ) : pronyLinearProd r = ∏ j, (X + C (r j)) := by
  rfl

/-- `pronyLinearProd r` is monic. -/
theorem monic_pronyLinearProd {N : ℕ} (r : Fin N → ℝ) : (pronyLinearProd r).Monic :=
  monic_prod_of_monic _ _ fun j _ ↦ monic_X_add_C (r j)

@[simp, grind =]
theorem natDegree_pronyLinearProd {N : ℕ} (r : Fin N → ℝ) : (pronyLinearProd r).natDegree = N := by
  rw [pronyLinearProd_def, natDegree_prod_of_monic _ _ fun j _ ↦ monic_X_add_C (r j)]; simp

@[simp, grind =]
theorem eval_pronyLinearProd {N : ℕ} (r : Fin N → ℝ) (x : ℝ) :
    (pronyLinearProd r).eval x = ∏ j, (x + r j) := by simp [pronyLinearProd_def, eval_prod]

@[simp, grind =]
theorem aeval_pronyLinearProd {A : Type*} [CommSemiring A] [Algebra ℝ A]
    {N : ℕ} (r : Fin N → ℝ) (z : A) :
    aeval z (pronyLinearProd r) = ∏ j, (z + algebraMap ℝ A (r j)) := by
  simp [pronyLinearProd_def, map_prod]

/-- Evaluating `pronyLinearProd r` at $-r_i$ gives $0$. -/
theorem eval_pronyLinearProd_neg_rate {N : ℕ} (r : Fin N → ℝ) (i : Fin N) :
    (pronyLinearProd r).eval (-r i) = 0 := by
  rw [eval_pronyLinearProd]; exact Finset.prod_eq_zero (Finset.mem_univ i) (neg_add_cancel (r i))

/-- `pronyLinearProd r` splits completely into linear factors over $\mathbb{R}$. -/
theorem splits_pronyLinearProd {N : ℕ} (r : Fin N → ℝ) : (pronyLinearProd r).Splits :=
  Splits.prod fun j _ ↦ Splits.X_add_C (r j)

/-- The root multiset of `pronyLinearProd r` consists of $-r_j$ for $j \in \mathrm{Fin}\,N$. -/
theorem roots_pronyLinearProd {N : ℕ} (r : Fin N → ℝ) :
    (pronyLinearProd r).roots = Finset.univ.val.map fun j ↦ -r j := by
  have hrew : pronyLinearProd r = ∏ j : Fin N, (X - C (-r j)) := by
    rw [pronyLinearProd_def]; exact Finset.prod_congr rfl fun j _ ↦ by simp [sub_neg_eq_add]
  rw [hrew, roots_prod _ _ (hrew ▸ (monic_pronyLinearProd r).ne_zero)]
  simp_rw [roots_X_sub_C]; exact Multiset.bind_singleton _ _

/-- For $N \ge 1$, the degree-$(N - 1)$ coefficient of `pronyLinearProd r` is $\sum_j r_j$. -/
theorem coeff_pronyLinearProd_pred {N : ℕ} (hN : 1 ≤ N) (r : Fin N → ℝ) :
    (pronyLinearProd r).coeff (N - 1) = ∑ j, r j := by
  have hle : N - 1 ≤ (Finset.univ : Finset (Fin N)).card := by simp
  rw [pronyLinearProd_def, Finset.prod_X_add_C_coeff Finset.univ r hle,
    show (Finset.univ : Finset (Fin N)).card - (N - 1) = 1 by simp; omega,
    Finset.powersetCard_one, Finset.sum_map]
  simp

/-- The monic degree-$(N - 1)$ polynomial $\prod_{j \neq i} (X + r_j)$. -/
noncomputable def pronyEraseProd {N : ℕ} (r : Fin N → ℝ) (i : Fin N) : ℝ[X] :=
  ∏ j ∈ Finset.univ.erase i, (X + C (r j))

theorem pronyEraseProd_def {N : ℕ} (r : Fin N → ℝ) (i : Fin N) :
    pronyEraseProd r i = ∏ j ∈ Finset.univ.erase i, (X + C (r j)) := by rfl

/-- `pronyEraseProd r i` is monic. -/
theorem monic_pronyEraseProd {N : ℕ} (r : Fin N → ℝ) (i : Fin N) : (pronyEraseProd r i).Monic :=
  monic_prod_of_monic _ _ fun j _ ↦ monic_X_add_C (r j)

@[simp, grind =]
theorem natDegree_pronyEraseProd {N : ℕ} (r : Fin N → ℝ) (i : Fin N) :
    (pronyEraseProd r i).natDegree = N - 1 := by
  rw [pronyEraseProd_def, natDegree_prod_of_monic _ _ fun j _ ↦ monic_X_add_C (r j)]
  simp [Finset.card_erase_of_mem (Finset.mem_univ i)]

@[simp, grind =]
theorem eval_pronyEraseProd {N : ℕ} (r : Fin N → ℝ) (i : Fin N) (x : ℝ) :
    (pronyEraseProd r i).eval x = ∏ j ∈ Finset.univ.erase i, (x + r j) := by
  simp [pronyEraseProd_def, eval_prod]

@[simp, grind =]
theorem aeval_pronyEraseProd {A : Type*} [CommSemiring A] [Algebra ℝ A]
    {N : ℕ} (r : Fin N → ℝ) (i : Fin N) (z : A) :
    aeval z (pronyEraseProd r i) = ∏ j ∈ Finset.univ.erase i, (z + algebraMap ℝ A (r j)) := by
  simp [pronyEraseProd_def, map_prod]

/-- Multiplying `pronyEraseProd r i` by $(X + r_i)$ recovers `pronyLinearProd r`. -/
theorem mul_pronyEraseProd {N : ℕ} (r : Fin N → ℝ) (i : Fin N) :
    (X + C (r i)) * pronyEraseProd r i = pronyLinearProd r :=
  Finset.mul_prod_erase Finset.univ (fun j ↦ X + C (r j)) (Finset.mem_univ i)

/-- Evaluating `pronyEraseProd r k` at $-r_i$ for $i \neq k$ yields $0$. -/
theorem eval_pronyEraseProd_neg_rate_of_ne {N : ℕ} (r : Fin N → ℝ) {i k : Fin N} (hik : i ≠ k) :
    (pronyEraseProd r k).eval (-r i) = 0 := by
  rw [eval_pronyEraseProd]
  exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hik, Finset.mem_univ i⟩) (neg_add_cancel (r i))

/-- The $k \to \infty$ limit polynomial
$P_N(\lambda) = D \prod_{j=1}^N (\lambda + r_j) - \sum_{i=1}^N b_i \prod_{j \neq i} (\lambda + r_j)$
over $\mathbb{R}$. -/
noncomputable def ebmLimitPoly (D : ℝ) {N : ℕ} (r b : Fin N → ℝ) : ℝ[X] :=
  C D * pronyLinearProd r - ∑ i, C (b i) * pronyEraseProd r i

theorem ebmLimitPoly_def (D : ℝ) {N : ℕ} (r b : Fin N → ℝ) :
    ebmLimitPoly D r b = C D * pronyLinearProd r - ∑ i, C (b i) * pronyEraseProd r i := by rfl

@[simp, grind =]
theorem eval_ebmLimitPoly (D : ℝ) {N : ℕ} (r b : Fin N → ℝ) (x : ℝ) :
    (ebmLimitPoly D r b).eval x =
      D * (∏ j, (x + r j)) - ∑ i, b i * ∏ j ∈ Finset.univ.erase i, (x + r j) := by
  simp [ebmLimitPoly_def, eval_finsetSum]

@[simp, grind =]
theorem aeval_ebmLimitPoly {A : Type*} [CommRing A] [Algebra ℝ A]
    (D : ℝ) {N : ℕ} (r b : Fin N → ℝ) (z : A) :
    aeval z (ebmLimitPoly D r b) =
      algebraMap ℝ A D * (∏ j, (z + algebraMap ℝ A (r j))) -
        ∑ i, algebraMap ℝ A (b i) * ∏ j ∈ Finset.univ.erase i, (z + algebraMap ℝ A (r j)) := by
  simp [ebmLimitPoly_def, map_sum]

private lemma degree_sum_erase_lt {N : ℕ} (hN : 0 < N) (r b : Fin N → ℝ) :
    (∑ i, C (b i) * pronyEraseProd r i).degree < (N : WithBot ℕ) := by
  refine (degree_sum_le Finset.univ fun i ↦ C (b i) * pronyEraseProd r i).trans_lt
    ((Finset.sup_lt_iff (WithBot.bot_lt_coe N)).mpr fun i _ ↦ ?_)
  refine (degree_mul_le (C (b i)) (pronyEraseProd r i)).trans_lt
    ((add_le_add degree_C_le
      (le_of_eq (degree_eq_natDegree (monic_pronyEraseProd r i).ne_zero))).trans_lt ?_)
  rw [zero_add, natDegree_pronyEraseProd]
  exact Nat.cast_lt.mpr (Nat.sub_lt hN zero_lt_one)

/-- The degree of `ebmLimitPoly D r b` is always bounded above by $N$. -/
theorem degree_ebmLimitPoly_le (D : ℝ) {N : ℕ} (r b : Fin N → ℝ) :
    (ebmLimitPoly D r b).degree ≤ (N : WithBot ℕ) := by
  rw [ebmLimitPoly_def]
  refine (degree_sub_le _ _).trans (max_le ?_ ?_)
  · refine (degree_mul_le (C D) (pronyLinearProd r)).trans
      ((add_le_add degree_C_le
        (le_of_eq (degree_eq_natDegree (monic_pronyLinearProd r).ne_zero))).trans ?_)
    rw [zero_add, natDegree_pronyLinearProd]
  · rcases Nat.eq_zero_or_pos N with rfl | hN
    · simp
    · exact (degree_sum_erase_lt hN r b).le

/-- When $D \neq 0$, `ebmLimitPoly D r b` has leading coefficient $D$. -/
theorem leadingCoeff_ebmLimitPoly {D : ℝ} (hD : D ≠ 0) {N : ℕ} (r b : Fin N → ℝ) :
    (ebmLimitPoly D r b).leadingCoeff = D := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [ebmLimitPoly_def, pronyLinearProd_def]
  · rw [ebmLimitPoly_def]
    have hdeg_main : (C D * pronyLinearProd r).degree = (N : WithBot ℕ) := by
      rw [degree_C_mul hD, degree_eq_natDegree (monic_pronyLinearProd r).ne_zero,
        natDegree_pronyLinearProd]
    rw [leadingCoeff_sub_of_degree_lt (hdeg_main ▸ degree_sum_erase_lt hN r b), leadingCoeff_mul,
      leadingCoeff_C, (monic_pronyLinearProd r).leadingCoeff, mul_one]

/-- When $D \neq 0$, `ebmLimitPoly D r b` has exact degree $N$. -/
theorem natDegree_ebmLimitPoly {D : ℝ} (hD : D ≠ 0) {N : ℕ} (r b : Fin N → ℝ) :
    (ebmLimitPoly D r b).natDegree = N := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [ebmLimitPoly_def, pronyLinearProd_def]
  · rw [ebmLimitPoly_def, sub_eq_add_neg]
    have hdeg_main : (C D * pronyLinearProd r).degree = (N : WithBot ℕ) := by
      rw [degree_C_mul hD, degree_eq_natDegree (monic_pronyLinearProd r).ne_zero,
        natDegree_pronyLinearProd]
    have hlt : (-(∑ i, C (b i) * pronyEraseProd r i)).degree < (C D * pronyLinearProd r).degree :=
      by rw [degree_neg, hdeg_main]; exact degree_sum_erase_lt hN r b
    exact natDegree_eq_of_degree_eq_some ((degree_add_eq_left_of_degree_lt hlt).trans hdeg_main)

/-- When $D \neq 0$, `ebmLimitPoly D r b` is nonzero. -/
theorem ebmLimitPoly_ne_zero {D : ℝ} (hD : D ≠ 0) {N : ℕ} (r b : Fin N → ℝ) :
    ebmLimitPoly D r b ≠ 0 := by
  rw [← leadingCoeff_ne_zero, leadingCoeff_ebmLimitPoly hD]; exact hD

/-- Value of the limit polynomial $P_N$ at the negative rate $-r_i$. -/
theorem eval_ebmLimitPoly_neg_rate (D : ℝ) {N : ℕ} (r b : Fin N → ℝ) (i : Fin N) :
    (ebmLimitPoly D r b).eval (-r i) = -b i * ∏ j ∈ Finset.univ.erase i, (-r i + r j) := by
  have h1 := eval_pronyLinearProd_neg_rate r i
  rw [eval_pronyLinearProd] at h1
  rw [eval_ebmLimitPoly, h1, mul_zero, zero_sub,
    Finset.sum_eq_single i (fun k _ hki ↦ ?_) (fun hi ↦ absurd (Finset.mem_univ i) hi), neg_mul]
  have h2 := eval_pronyEraseProd_neg_rate_of_ne r hki.symm
  rw [eval_pronyEraseProd] at h2; rw [h2, mul_zero]

/-- If $r$ is injective and $b_i \neq 0$, $-r_i$ is not a complex root of `ebmLimitPoly D r b`. -/
theorem aeval_ebmLimitPoly_neg_rate_ne_zero (D : ℝ) {N : ℕ} {r b : Fin N → ℝ}
    (hr : Function.Injective r) {i : Fin N} (hbi : b i ≠ 0) :
    aeval (-(r i : ℂ)) (ebmLimitPoly D r b) ≠ 0 := by
  rw [show (-(r i : ℂ)) = algebraMap ℝ ℂ (-r i) by simp,
    aeval_algebraMap_apply_eq_algebraMap_eval, Complex.coe_algebraMap]
  refine Complex.ofReal_ne_zero.mpr ?_
  rw [eval_ebmLimitPoly_neg_rate]
  refine mul_ne_zero (neg_ne_zero.mpr hbi) (Finset.prod_ne_zero_iff.mpr fun j hj hsum ↦ ?_)
  exact (Finset.mem_erase.mp hj).1 (hr (by linarith))

/-- For $N \ge 1$, the degree-$(N - 1)$ coefficient of `ebmLimitPoly D r b` equals
$D \sum_j r_j - \sum_i b_i$. -/
theorem coeff_ebmLimitPoly_pred (D : ℝ) {N : ℕ} (hN : 1 ≤ N) (r b : Fin N → ℝ) :
    (ebmLimitPoly D r b).coeff (N - 1) = D * (∑ j, r j) - ∑ i, b i := by
  rw [ebmLimitPoly_def, coeff_sub, coeff_C_mul, coeff_pronyLinearProd_pred hN, finsetSum_coeff]
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [coeff_C_mul, ← natDegree_pronyEraseProd r i, ← leadingCoeff,
      (monic_pronyEraseProd r i).leadingCoeff, mul_one]

/-- The mode-$k$ characteristic polynomial
$P_N^k(\lambda) = (D + (2k - 1)^{-2} \lambda^2) \prod_{j=1}^N (\lambda + r_j)
- \sum_{i=1}^N b_i \prod_{j \neq i} (\lambda + r_j)$. -/
noncomputable def ebmCharPoly (D : ℝ) {N : ℕ} (r b : Fin N → ℝ) (k : ℕ) : ℝ[X] :=
  (C D + C ((ebmModeFreq k) ^ 2)⁻¹ * X ^ 2) * pronyLinearProd r -
    ∑ i, C (b i) * pronyEraseProd r i

theorem ebmCharPoly_def (D : ℝ) {N : ℕ} (r b : Fin N → ℝ) (k : ℕ) :
    ebmCharPoly D r b k =
      (C D + C ((ebmModeFreq k) ^ 2)⁻¹ * X ^ 2) * pronyLinearProd r -
        ∑ i, C (b i) * pronyEraseProd r i := by rfl

@[simp, grind =]
theorem eval_ebmCharPoly (D : ℝ) {N : ℕ} (r b : Fin N → ℝ) (k : ℕ) (x : ℝ) :
    (ebmCharPoly D r b k).eval x =
      (D + ((ebmModeFreq k) ^ 2)⁻¹ * x ^ 2) * (∏ j, (x + r j)) -
        ∑ i, b i * ∏ j ∈ Finset.univ.erase i, (x + r j) := by
  simp [ebmCharPoly_def, eval_finsetSum]

@[simp, grind =]
theorem aeval_ebmCharPoly {A : Type*} [CommRing A] [Algebra ℝ A]
    (D : ℝ) {N : ℕ} (r b : Fin N → ℝ) (k : ℕ) (z : A) :
    aeval z (ebmCharPoly D r b k) =
      (algebraMap ℝ A D + algebraMap ℝ A ((ebmModeFreq k) ^ 2)⁻¹ * z ^ 2) *
          (∏ j, (z + algebraMap ℝ A (r j))) -
        ∑ i, algebraMap ℝ A (b i) * ∏ j ∈ Finset.univ.erase i, (z + algebraMap ℝ A (r j)) := by
  simp [ebmCharPoly_def, map_sum]

/-- Perturbation decomposition
$P_N^k(\lambda) = P_N(\lambda) + (2k - 1)^{-2} \lambda^2 \prod_j (\lambda + r_j)$. -/
theorem ebmCharPoly_eq_ebmLimitPoly_add (D : ℝ) {N : ℕ} (r b : Fin N → ℝ) (k : ℕ) :
    ebmCharPoly D r b k =
      ebmLimitPoly D r b + C ((ebmModeFreq k) ^ 2)⁻¹ * (X ^ 2 * pronyLinearProd r) := by
  rw [ebmCharPoly_def, ebmLimitPoly_def]; ring

private lemma degree_perturbation_ebmCharPoly {N : ℕ} (r : Fin N → ℝ) {k : ℕ} (hk : 1 ≤ k) :
    (C ((ebmModeFreq k) ^ 2)⁻¹ * (X ^ 2 * pronyLinearProd r)).degree =
      ((N + 2 : ℕ) : WithBot ℕ) := by
  have hc : ((ebmModeFreq k) ^ 2)⁻¹ ≠ 0 :=
    inv_ne_zero (pow_ne_zero 2 (ebmModeFreq_ne_zero hk))
  have hmon : (X ^ 2 * pronyLinearProd r).Monic := (monic_X_pow 2).mul (monic_pronyLinearProd r)
  rw [degree_C_mul hc, degree_eq_natDegree hmon.ne_zero,
    (monic_X_pow 2).natDegree_mul (monic_pronyLinearProd r), natDegree_X_pow,
    natDegree_pronyLinearProd, add_comm]

/-- For $k \ge 1$, the leading coefficient of `ebmCharPoly D r b k` is $(2k - 1)^{-2}$. -/
theorem leadingCoeff_ebmCharPoly (D : ℝ) {N : ℕ} (r b : Fin N → ℝ) {k : ℕ} (hk : 1 ≤ k) :
    (ebmCharPoly D r b k).leadingCoeff = ((ebmModeFreq k) ^ 2)⁻¹ := by
  rw [ebmCharPoly_eq_ebmLimitPoly_add]
  have hlt : (ebmLimitPoly D r b).degree <
      (C ((ebmModeFreq k) ^ 2)⁻¹ * (X ^ 2 * pronyLinearProd r)).degree := by
    rw [degree_perturbation_ebmCharPoly r hk]
    exact (degree_ebmLimitPoly_le D r b).trans_lt (Nat.cast_lt.mpr (by omega))
  rw [leadingCoeff_add_of_degree_lt hlt, leadingCoeff_mul, leadingCoeff_C,
    ((monic_X_pow 2).mul (monic_pronyLinearProd r)).leadingCoeff, mul_one]

/-- For $k \ge 1$, `ebmCharPoly D r b k` has exact degree $N + 2$. -/
theorem natDegree_ebmCharPoly (D : ℝ) {N : ℕ} (r b : Fin N → ℝ) {k : ℕ} (hk : 1 ≤ k) :
    (ebmCharPoly D r b k).natDegree = N + 2 := by
  rw [ebmCharPoly_eq_ebmLimitPoly_add]
  have hdeg := degree_perturbation_ebmCharPoly r hk
  have hlt : (ebmLimitPoly D r b).degree <
      (C ((ebmModeFreq k) ^ 2)⁻¹ * (X ^ 2 * pronyLinearProd r)).degree :=
    hdeg.symm ▸ (degree_ebmLimitPoly_le D r b).trans_lt (Nat.cast_lt.mpr (by omega))
  exact natDegree_eq_of_degree_eq_some ((degree_add_eq_right_of_degree_lt hlt).trans hdeg)

/-- For $k \ge 1$, `ebmCharPoly D r b k` is nonzero. -/
theorem ebmCharPoly_ne_zero (D : ℝ) {N : ℕ} (r b : Fin N → ℝ) {k : ℕ} (hk : 1 ≤ k) :
    ebmCharPoly D r b k ≠ 0 := by
  rw [← leadingCoeff_ne_zero, leadingCoeff_ebmCharPoly D r b hk]
  exact inv_ne_zero (pow_ne_zero 2 (ebmModeFreq_ne_zero hk))

/-- Value of the characteristic polynomial $P_N^k$ at the negative rate $-r_i$. -/
theorem eval_ebmCharPoly_neg_rate (D : ℝ) {N : ℕ} (r b : Fin N → ℝ) (k : ℕ) (i : Fin N) :
    (ebmCharPoly D r b k).eval (-r i) = -b i * ∏ j ∈ Finset.univ.erase i, (-r i + r j) := by
  rw [ebmCharPoly_eq_ebmLimitPoly_add, eval_add, eval_mul, eval_C, eval_mul,
    eval_pronyLinearProd_neg_rate, mul_zero, mul_zero, add_zero, eval_ebmLimitPoly_neg_rate]

/-- If $r$ is injective and $b_i \neq 0$, $-r_i$ is not a complex root of `ebmCharPoly D r b k`. -/
theorem aeval_ebmCharPoly_neg_rate_ne_zero (D : ℝ) {N : ℕ} {r b : Fin N → ℝ}
    (hr : Function.Injective r) (k : ℕ) {i : Fin N} (hbi : b i ≠ 0) :
    aeval (-(r i : ℂ)) (ebmCharPoly D r b k) ≠ 0 := by
  rw [show (-(r i : ℂ)) = algebraMap ℝ ℂ (-r i) by simp,
    aeval_algebraMap_apply_eq_algebraMap_eval, Complex.coe_algebraMap]
  refine Complex.ofReal_ne_zero.mpr ?_
  rw [eval_ebmCharPoly_neg_rate]
  refine mul_ne_zero (neg_ne_zero.mpr hbi) (Finset.prod_ne_zero_iff.mpr fun j hj hsum ↦ ?_)
  exact (Finset.mem_erase.mp hj).1 (hr (by linarith))

/-- The degree-$(N + 1)$ coefficient of `ebmCharPoly D r b k` equals $(2k - 1)^{-2} \sum_j r_j$. -/
theorem coeff_ebmCharPoly_add_one (D : ℝ) {N : ℕ} (r b : Fin N → ℝ) (k : ℕ) :
    (ebmCharPoly D r b k).coeff (N + 1) = ((ebmModeFreq k) ^ 2)⁻¹ * ∑ j, r j := by
  have hlim0 : (ebmLimitPoly D r b).coeff (N + 1) = 0 :=
    coeff_eq_zero_of_degree_lt
      ((degree_ebmLimitPoly_le D r b).trans_lt (Nat.cast_lt.mpr (by omega)))
  rw [ebmCharPoly_eq_ebmLimitPoly_add, coeff_add, hlim0, zero_add, coeff_C_mul]
  congr 1
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [pronyLinearProd_def]
  · rw [show N + 1 = (N - 1) + 2 by omega, mul_comm (X ^ 2), coeff_mul_X_pow,
      coeff_pronyLinearProd_pred hN]

end
section
open Matrix
/-! ### Reduced $(N + 2) \times (N + 2)$ spectral matrix and characteristic polynomial -/

private lemma fin_two_eq_zero_or_one (i : Fin 2) : i = 0 ∨ i = 1 := by
  by_cases hi : i = 0
  · exact Or.inl hi
  · exact Or.inr (by ext; omega)

/-- The reduced $(N + 2) \times (N + 2)$ real matrix $A_{N+2}^k$ obtained by replacing
$\partial_x^2$ with $-(2k - 1)^2$ in the augmented EBM operator $A_{N+2}$. -/
noncomputable def ebmReducedMatrix (D : ℝ) {N : ℕ} (r b : Fin N → ℝ) (k : ℕ) :
    Matrix (Fin 2 ⊕ Fin N) (Fin 2 ⊕ Fin N) ℝ :=
  Matrix.fromBlocks
    (Matrix.of fun i j : Fin 2 ↦
      if i = 0 ∧ j = 1 then 1 else if i = 1 ∧ j = 0 then -D * (ebmModeFreq k) ^ 2 else 0)
    (Matrix.of fun (i : Fin 2) (j : Fin N) ↦ if i = 1 then -b j else 0)
    (Matrix.of fun (_ : Fin N) (j : Fin 2) ↦ if j = 0 then -(ebmModeFreq k) ^ 2 else 0)
    (Matrix.diagonal fun i : Fin N ↦ -r i)

theorem ebmReducedMatrix_def (D : ℝ) {N : ℕ} (r b : Fin N → ℝ) (k : ℕ) :
    ebmReducedMatrix D r b k =
      Matrix.fromBlocks
        (Matrix.of fun i j : Fin 2 ↦
          if i = 0 ∧ j = 1 then 1 else if i = 1 ∧ j = 0 then -D * (ebmModeFreq k) ^ 2 else 0)
        (Matrix.of fun (i : Fin 2) (j : Fin N) ↦ if i = 1 then -b j else 0)
        (Matrix.of fun (_ : Fin N) (j : Fin 2) ↦ if j = 0 then -(ebmModeFreq k) ^ 2 else 0)
        (Matrix.diagonal fun i : Fin N ↦ -r i) := by rfl

@[simp, grind =]
theorem ebmReducedMatrix_inl_zero_inl_zero (D : ℝ) {N : ℕ} (r b : Fin N → ℝ) (k : ℕ) :
    ebmReducedMatrix D r b k (Sum.inl 0) (Sum.inl 0) = 0 := by simp [ebmReducedMatrix_def]

@[simp, grind =]
theorem ebmReducedMatrix_inl_zero_inl_one (D : ℝ) {N : ℕ} (r b : Fin N → ℝ) (k : ℕ) :
    ebmReducedMatrix D r b k (Sum.inl 0) (Sum.inl 1) = 1 := by simp [ebmReducedMatrix_def]

@[simp, grind =]
theorem ebmReducedMatrix_inl_one_inl_zero (D : ℝ) {N : ℕ} (r b : Fin N → ℝ) (k : ℕ) :
    ebmReducedMatrix D r b k (Sum.inl 1) (Sum.inl 0) = -D * (ebmModeFreq k) ^ 2 := by
  simp [ebmReducedMatrix_def]

@[simp, grind =]
theorem ebmReducedMatrix_inl_one_inl_one (D : ℝ) {N : ℕ} (r b : Fin N → ℝ) (k : ℕ) :
    ebmReducedMatrix D r b k (Sum.inl 1) (Sum.inl 1) = 0 := by simp [ebmReducedMatrix_def]

@[simp, grind =]
theorem ebmReducedMatrix_inl_zero_inr (D : ℝ) {N : ℕ} (r b : Fin N → ℝ) (k : ℕ) (j : Fin N) :
    ebmReducedMatrix D r b k (Sum.inl 0) (Sum.inr j) = 0 := by simp [ebmReducedMatrix_def]

@[simp, grind =]
theorem ebmReducedMatrix_inl_one_inr (D : ℝ) {N : ℕ} (r b : Fin N → ℝ) (k : ℕ) (j : Fin N) :
    ebmReducedMatrix D r b k (Sum.inl 1) (Sum.inr j) = -b j := by simp [ebmReducedMatrix_def]

@[simp, grind =]
theorem ebmReducedMatrix_inr_inl_zero (D : ℝ) {N : ℕ} (r b : Fin N → ℝ) (k : ℕ) (i : Fin N) :
    ebmReducedMatrix D r b k (Sum.inr i) (Sum.inl 0) = -(ebmModeFreq k) ^ 2 := by
  simp [ebmReducedMatrix_def]

@[simp, grind =]
theorem ebmReducedMatrix_inr_inl_one (D : ℝ) {N : ℕ} (r b : Fin N → ℝ) (k : ℕ) (i : Fin N) :
    ebmReducedMatrix D r b k (Sum.inr i) (Sum.inl 1) = 0 := by simp [ebmReducedMatrix_def]

@[simp, grind =]
theorem ebmReducedMatrix_inr_inr (D : ℝ) {N : ℕ} (r b : Fin N → ℝ) (k : ℕ) (i j : Fin N) :
    ebmReducedMatrix D r b k (Sum.inr i) (Sum.inr j) = Matrix.diagonal (fun l ↦ -r l) i j := by rfl

/-- Exact characteristic polynomial of the reduced $(N + 2) \times (N + 2)$ matrix $A_{N+2}^k$. -/
theorem charpoly_ebmReducedMatrix (D : ℝ) {N : ℕ} (r b : Fin N → ℝ) (k : ℕ) :
    (ebmReducedMatrix D r b k).charpoly =
      (Polynomial.X ^ 2 + Polynomial.C (D * (ebmModeFreq k) ^ 2)) *
          pronyLinearProd r -
        Polynomial.C ((ebmModeFreq k) ^ 2) *
          ∑ i, Polynomial.C (b i) * pronyEraseProd r i := by
  refine Polynomial.eq_of_infinite_eval_eq _ _
    ((Set.Ioi_infinite (∑ i : Fin N, |r i|)).mono fun x hx ↦ ?_)
  simp only [Set.mem_Ioi] at hx
  have hpos : ∀ i : Fin N, x + r i ≠ 0 := fun i ↦ by
    have hi := Finset.single_le_sum (fun j _ ↦ abs_nonneg (r j)) (Finset.mem_univ i)
    linarith [neg_le_abs (r i)]
  let ω2 : ℝ := (ebmModeFreq k) ^ 2
  let M₁₁ : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j : Fin 2 ↦ if i = j then x else if i = 0 ∧ j = 1 then -1 else D * ω2
  let M₁₂ : Matrix (Fin 2) (Fin N) ℝ := Matrix.of fun i j ↦ if i = 1 then b j else 0
  let M₂₁ : Matrix (Fin N) (Fin 2) ℝ := Matrix.of fun _ j ↦ if j = 0 then ω2 else 0
  let M₂₂ : Matrix (Fin N) (Fin N) ℝ := Matrix.diagonal fun i ↦ x + r i
  let M₂₂_inv : Matrix (Fin N) (Fin N) ℝ := Matrix.diagonal fun i ↦ (x + r i)⁻¹
  have hblock : Matrix.scalar (Fin 2 ⊕ Fin N) x - ebmReducedMatrix D r b k =
      Matrix.fromBlocks M₁₁ M₁₂ M₂₁ M₂₂ := by
    ext (i | i) (j | j)
    · rcases fin_two_eq_zero_or_one i with rfl | rfl <;>
        rcases fin_two_eq_zero_or_one j with rfl | rfl <;>
        simp [M₁₁, ω2, ebmReducedMatrix_def]
    · rcases fin_two_eq_zero_or_one i with rfl | rfl <;> simp [M₁₂, ebmReducedMatrix_def]
    · rcases fin_two_eq_zero_or_one j with rfl | rfl <;> simp [M₂₁, ω2, ebmReducedMatrix_def]
    · by_cases hij : i = j <;> simp [M₂₂, ebmReducedMatrix_def, hij]
  have hinv_l : M₂₂_inv * M₂₂ = 1 := by
    ext i j; by_cases hij : i = j
    · subst hij; simp [M₂₂, M₂₂_inv, inv_mul_cancel₀ (hpos i)]
    · simp [M₂₂, M₂₂_inv, hij]
  have hinv_r : M₂₂ * M₂₂_inv = 1 := by
    ext i j; by_cases hij : i = j
    · subst hij; simp [M₂₂, M₂₂_inv, mul_inv_cancel₀ (hpos i)]
    · simp [M₂₂, M₂₂_inv, hij]
  let instInv : Invertible M₂₂ := ⟨M₂₂_inv, hinv_l, hinv_r⟩
  have hdet := @Matrix.det_fromBlocks₂₂ (Fin 2) (Fin N) ℝ _ _ _ _ _ M₁₁ M₁₂ M₂₁ M₂₂ instInv
  change (ebmReducedMatrix D r b k).charpoly.eval x = _
  rw [Matrix.eval_charpoly, hblock, hdet, (Matrix.det_diagonal : M₂₂.det = ∏ j, (x + r j))]
  have hschur : (M₁₁ - M₁₂ * instInv.invOf * M₂₁).det =
      (x ^ 2 + D * ω2) - ω2 * ∑ i : Fin N, b i * (x + r i)⁻¹ := by
    rw [Matrix.det_fin_two]
    have h00 : (M₁₁ - M₁₂ * M₂₂_inv * M₂₁) 0 0 = x := by
      simp [M₁₁, M₁₂, M₂₂_inv, M₂₁, Matrix.mul_apply]
    have h01 : (M₁₁ - M₁₂ * M₂₂_inv * M₂₁) 0 1 = -1 := by
      simp [M₁₁, M₁₂, M₂₂_inv, M₂₁, Matrix.mul_apply]
    have h11 : (M₁₁ - M₁₂ * M₂₂_inv * M₂₁) 1 1 = x := by
      simp [M₁₁, M₁₂, M₂₂_inv, M₂₁, Matrix.mul_apply]
    have h10 : (M₁₁ - M₁₂ * M₂₂_inv * M₂₁) 1 0 = D * ω2 - ∑ i, b i * (x + r i)⁻¹ * ω2 := by
      simp [M₁₁, M₁₂, M₂₂_inv, M₂₁, Matrix.mul_apply, Matrix.diagonal_apply]
    change (M₁₁ - M₁₂ * M₂₂_inv * M₂₁) 0 0 * (M₁₁ - M₁₂ * M₂₂_inv * M₂₁) 1 1 -
        (M₁₁ - M₁₂ * M₂₂_inv * M₂₁) 0 1 * (M₁₁ - M₁₂ * M₂₂_inv * M₂₁) 1 0 = _
    rw [h00, h11, h01, h10, ← Finset.sum_mul]; ring
  rw [hschur]
  simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_finsetSum,
    eval_pronyLinearProd, eval_pronyEraseProd]
  rw [mul_sub, mul_comm (∏ j, (x + r j))]
  congr 1; rw [mul_left_comm (∏ j, (x + r j)) ω2]; congr 1; rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [(Finset.mul_prod_erase Finset.univ (fun j ↦ x + r j) (Finset.mem_univ i)).symm]
  calc
    (x + r i) * (∏ j ∈ Finset.univ.erase i, (x + r j)) * (b i * (x + r i)⁻¹) =
        b i * (((x + r i)⁻¹ * (x + r i)) * ∏ j ∈ Finset.univ.erase i, (x + r j)) := by ring
    _ = b i * ∏ j ∈ Finset.univ.erase i, (x + r j) := by rw [inv_mul_cancel₀ (hpos i), one_mul]

/-- For $k \ge 1$, the characteristic polynomial of $A_{N+2}^k$ equals $(2k - 1)^2 P_N^k$. -/
theorem charpoly_ebmReducedMatrix_eq_C_mul_ebmCharPoly (D : ℝ) {N : ℕ} (r b : Fin N → ℝ)
    {k : ℕ} (hk : 1 ≤ k) :
    (ebmReducedMatrix D r b k).charpoly =
      Polynomial.C ((ebmModeFreq k) ^ 2) * ebmCharPoly D r b k := by
  have hω : (ebmModeFreq k) ^ 2 ≠ 0 := pow_ne_zero 2 (ebmModeFreq_ne_zero hk)
  have hC : Polynomial.C ((ebmModeFreq k) ^ 2) *
      Polynomial.C ((ebmModeFreq k) ^ 2)⁻¹ = 1 := by
    rw [← Polynomial.C_mul, mul_inv_cancel₀ hω, Polynomial.C_1]
  rw [charpoly_ebmReducedMatrix, ebmCharPoly_def]
  calc
    (Polynomial.X ^ 2 + Polynomial.C (D * (ebmModeFreq k) ^ 2)) *
        pronyLinearProd r -
      Polynomial.C ((ebmModeFreq k) ^ 2) *
        ∑ i, Polynomial.C (b i) * pronyEraseProd r i =
      (Polynomial.C ((ebmModeFreq k) ^ 2) * Polynomial.C D +
        (Polynomial.C ((ebmModeFreq k) ^ 2) *
          Polynomial.C ((ebmModeFreq k) ^ 2)⁻¹) * Polynomial.X ^ 2) *
        pronyLinearProd r -
      Polynomial.C ((ebmModeFreq k) ^ 2) *
        ∑ i, Polynomial.C (b i) * pronyEraseProd r i := by
      rw [hC, one_mul, ← Polynomial.C_mul, mul_comm ((ebmModeFreq k) ^ 2) D, add_comm]
    _ = Polynomial.C ((ebmModeFreq k) ^ 2) *
        ((Polynomial.C D + Polynomial.C ((ebmModeFreq k) ^ 2)⁻¹ * Polynomial.X ^ 2) *
          pronyLinearProd r -
        ∑ i, Polynomial.C (b i) * pronyEraseProd r i) := by ring

/-! ### Eigenvalue, eigenvector, and spatial PDE eigenfunction equivalence -/

/-- Action of the complexified reduced matrix $A_{N+2}^k$ on `ebmModeEigenvector r k z` at
index `Sum.inl 0`. -/
theorem ebmReducedMatrix_mulVec_ebmModeEigenvector_inl_zero (D : ℝ) {N : ℕ} (r b : Fin N → ℝ)
    (k : ℕ) (z : ℂ) :
    ((ebmReducedMatrix D r b k).map (algebraMap ℝ ℂ)).mulVec
        (ebmModeEigenvector r k z) (Sum.inl 0) = z := by
  simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two]

/-- Action of the complexified reduced matrix $A_{N+2}^k$ on `ebmModeEigenvector r k z` at
index `Sum.inl 1`. -/
theorem ebmReducedMatrix_mulVec_ebmModeEigenvector_inl_one (D : ℝ) {N : ℕ} (r b : Fin N → ℝ)
    (k : ℕ) (z : ℂ) :
    ((ebmReducedMatrix D r b k).map (algebraMap ℝ ℂ)).mulVec
        (ebmModeEigenvector r k z) (Sum.inl 1) =
      -(D : ℂ) * (ebmModeFreq k : ℂ) ^ 2 +
        ∑ j, (b j : ℂ) * ((z + (r j : ℂ))⁻¹ * (ebmModeFreq k : ℂ) ^ 2) := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two, Matrix.map_apply,
    Complex.coe_algebraMap, ebmReducedMatrix_inl_one_inl_zero, ebmReducedMatrix_inl_one_inl_one,
    ebmReducedMatrix_inl_one_inr, ebmModeEigenvector_inl_zero,
    ebmModeEigenvector_inl_one, ebmModeEigenvector_inr]
  push_cast; rw [zero_mul, add_zero]
  congr 1; · ring
  · exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- Action of the complexified reduced matrix $A_{N+2}^k$ on `ebmModeEigenvector r k z` at
index `Sum.inr i`. -/
theorem ebmReducedMatrix_mulVec_ebmModeEigenvector_inr (D : ℝ) {N : ℕ} (r b : Fin N → ℝ)
    (k : ℕ) (z : ℂ) (i : Fin N) :
    ((ebmReducedMatrix D r b k).map (algebraMap ℝ ℂ)).mulVec
        (ebmModeEigenvector r k z) (Sum.inr i) =
      -(ebmModeFreq k : ℂ) ^ 2 +
        (r i : ℂ) * ((z + (r i : ℂ))⁻¹ * (ebmModeFreq k : ℂ) ^ 2) := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two, Matrix.map_apply,
    Complex.coe_algebraMap, ebmReducedMatrix_inr_inl_zero, ebmReducedMatrix_inr_inl_one,
    ebmReducedMatrix_inr_inr, ebmModeEigenvector_inl_zero, ebmModeEigenvector_inl_one,
    ebmModeEigenvector_inr]
  rw [Finset.sum_eq_single i (fun j _ hji ↦ by rw [Matrix.diagonal_apply_ne' _ hji]; simp)
    (fun hi ↦ absurd (Finset.mem_univ i) hi), Matrix.diagonal_apply_eq]
  push_cast; ring

/-- For $k \ge 1$ and $z \neq -r_i$ for all $i$, `ebmModeEigenvector r k z` is a
$z$-eigenvector of $A_{N+2}^k$ if and only if $P_N^k(z) = 0$. -/
theorem ebmReducedMatrix_mulVec_ebmModeEigenvector (D : ℝ) {N : ℕ} (r b : Fin N → ℝ)
    {k : ℕ} (hk : 1 ≤ k) {z : ℂ} (hz : ∀ i, z + (r i : ℂ) ≠ 0) :
    ((ebmReducedMatrix D r b k).map (algebraMap ℝ ℂ)).mulVec
        (ebmModeEigenvector r k z) =
      z • ebmModeEigenvector r k z ↔
    Polynomial.aeval z (ebmCharPoly D r b k) = 0 := by
  have hω : ((ebmModeFreq k : ℂ) ^ 2) ≠ 0 :=
    pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr (ebmModeFreq_ne_zero hk))
  have hprod_ne : (∏ j : Fin N, (z + (r j : ℂ))) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ ↦ hz j
  have hinr_eq : ∀ i : Fin N,
      ((ebmReducedMatrix D r b k).map (algebraMap ℝ ℂ)).mulVec
          (ebmModeEigenvector r k z) (Sum.inr i) =
        z * ebmModeEigenvector r k z (Sum.inr i) := fun i ↦ by
    rw [ebmReducedMatrix_mulVec_ebmModeEigenvector_inr, ebmModeEigenvector_inr]
    calc
      -(ebmModeFreq k : ℂ) ^ 2 +
          (r i : ℂ) * ((z + (r i : ℂ))⁻¹ * (ebmModeFreq k : ℂ) ^ 2) =
        -((z + (r i : ℂ)) * (z + (r i : ℂ))⁻¹) * (ebmModeFreq k : ℂ) ^ 2 +
          (r i : ℂ) * ((z + (r i : ℂ))⁻¹ * (ebmModeFreq k : ℂ) ^ 2) := by
        rw [mul_inv_cancel₀ (hz i), neg_one_mul]
      _ = z * (-(z + (r i : ℂ))⁻¹ * (ebmModeFreq k : ℂ) ^ 2) := by ring
  have haeval_eq : Polynomial.aeval z (ebmCharPoly D r b k) =
      (((ebmModeFreq k : ℂ) ^ 2)⁻¹ * ∏ j : Fin N, (z + (r j : ℂ))) *
        (z * ebmModeEigenvector r k z (Sum.inl 1) -
          ((ebmReducedMatrix D r b k).map (algebraMap ℝ ℂ)).mulVec
            (ebmModeEigenvector r k z) (Sum.inl 1)) := by
    rw [aeval_ebmCharPoly, ebmModeEigenvector_inl_one,
      ebmReducedMatrix_mulVec_ebmModeEigenvector_inl_one]
    simp only [Complex.coe_algebraMap]; push_cast
    have hω_inv : ((ebmModeFreq k : ℂ) ^ 2)⁻¹ * (ebmModeFreq k : ℂ) ^ 2 = 1 :=
      inv_mul_cancel₀ hω
    have hsum_eq : (∑ i : Fin N, (b i : ℂ) * ∏ j ∈ Finset.univ.erase i, (z + (r j : ℂ))) =
        (((ebmModeFreq k : ℂ) ^ 2)⁻¹ * ∏ j : Fin N, (z + (r j : ℂ))) *
          ∑ i : Fin N, (b i : ℂ) * ((z + (r i : ℂ))⁻¹ * (ebmModeFreq k : ℂ) ^ 2) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [(Finset.mul_prod_erase Finset.univ (fun j ↦ z + (r j : ℂ)) (Finset.mem_univ i)).symm]
      calc
        (b i : ℂ) * ∏ j ∈ Finset.univ.erase i, (z + (r j : ℂ)) =
            (b i : ℂ) * (((ebmModeFreq k : ℂ) ^ 2)⁻¹ * (ebmModeFreq k : ℂ) ^ 2 *
              (((z + (r i : ℂ))⁻¹ * (z + (r i : ℂ))) *
                ∏ j ∈ Finset.univ.erase i, (z + (r j : ℂ)))) := by
          rw [hω_inv, inv_mul_cancel₀ (hz i), one_mul, one_mul]
        _ = ((ebmModeFreq k : ℂ) ^ 2)⁻¹ *
              ((z + (r i : ℂ)) * ∏ j ∈ Finset.univ.erase i, (z + (r j : ℂ))) *
              ((b i : ℂ) * ((z + (r i : ℂ))⁻¹ * (ebmModeFreq k : ℂ) ^ 2)) := by ring
    have hmain : ((D : ℂ) + ((ebmModeFreq k : ℂ) ^ 2)⁻¹ * z ^ 2) *
        (∏ j : Fin N, (z + (r j : ℂ))) =
        (((ebmModeFreq k : ℂ) ^ 2)⁻¹ * ∏ j : Fin N, (z + (r j : ℂ))) *
          (z * z + (D : ℂ) * (ebmModeFreq k : ℂ) ^ 2) := by
      calc
        ((D : ℂ) + ((ebmModeFreq k : ℂ) ^ 2)⁻¹ * z ^ 2) * (∏ j : Fin N, (z + (r j : ℂ))) =
          ((D : ℂ) * (((ebmModeFreq k : ℂ) ^ 2)⁻¹ * (ebmModeFreq k : ℂ) ^ 2) +
              ((ebmModeFreq k : ℂ) ^ 2)⁻¹ * z ^ 2) *
            (∏ j : Fin N, (z + (r j : ℂ))) := by rw [hω_inv, mul_one]
        _ = (((ebmModeFreq k : ℂ) ^ 2)⁻¹ * ∏ j : Fin N, (z + (r j : ℂ))) *
              (z * z + (D : ℂ) * (ebmModeFreq k : ℂ) ^ 2) := by ring
    rw [hsum_eq, hmain]; ring
  have hfac_ne := mul_ne_zero (inv_ne_zero hω) hprod_ne
  refine ⟨fun heig ↦ ?_, fun hroot ↦ ?_⟩
  · have h1 : ((ebmReducedMatrix D r b k).map (algebraMap ℝ ℂ)).mulVec
        (ebmModeEigenvector r k z) (Sum.inl 1) =
        z * ebmModeEigenvector r k z (Sum.inl 1) := by
      simpa [Pi.smul_apply] using congr_fun heig (Sum.inl 1)
    rw [haeval_eq, h1, sub_self, mul_zero]
  · rw [haeval_eq, mul_eq_zero] at hroot
    ext (p | i)
    · rcases fin_two_eq_zero_or_one p with rfl | rfl
      · rw [ebmReducedMatrix_mulVec_ebmModeEigenvector_inl_zero]; simp
      · exact (sub_eq_zero.mp (hroot.resolve_left hfac_ne)).symm
    · exact hinr_eq i

/-- Under $k \ge 1$, distinct rates $r_j$, and nonzero couplings $b_i \neq 0$, a complex number $z$
is an eigenvalue of the reduced matrix $A_{N+2}^k$ if and only if $z$ is a root of $P_N^k$. -/
theorem exists_eigenvector_ebmReducedMatrix_iff (D : ℝ) {N : ℕ} {r b : Fin N → ℝ}
    {k : ℕ} (hk : 1 ≤ k) (hr : Function.Injective r) (hb : ∀ i, b i ≠ 0) (z : ℂ) :
    (∃ v : (Fin 2 ⊕ Fin N) → ℂ, v ≠ 0 ∧
        ((ebmReducedMatrix D r b k).map (algebraMap ℝ ℂ)).mulVec v = z • v) ↔
      Polynomial.aeval z (ebmCharPoly D r b k) = 0 := by
  refine ⟨fun ⟨v, hv_ne, hv⟩ ↦ ?_, fun hroot ↦ ?_⟩
  · have h0 : v (Sum.inl 1) = z * v (Sum.inl 0) := by
      simpa [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two] using
        congr_fun hv (Sum.inl 0)
    have hinr : ∀ i : Fin N,
        (z + (r i : ℂ)) * v (Sum.inr i) = -(ebmModeFreq k : ℂ) ^ 2 * v (Sum.inl 0) :=
      fun i ↦ by
        have h := congr_fun hv (Sum.inr i)
        simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two,
          Matrix.map_apply, Complex.coe_algebraMap, ebmReducedMatrix_inr_inl_zero,
          ebmReducedMatrix_inr_inl_one, ebmReducedMatrix_inr_inr, Pi.smul_apply, smul_eq_mul] at h
        rw [Finset.sum_eq_single i (fun j _ hji ↦ by rw [Matrix.diagonal_apply_ne' _ hji]; simp)
          (fun hi ↦ absurd (Finset.mem_univ i) hi), Matrix.diagonal_apply_eq] at h
        push_cast at h; linear_combination -h
    have h1 : -(D : ℂ) * (ebmModeFreq k : ℂ) ^ 2 * v (Sum.inl 0) -
        ∑ j : Fin N, (b j : ℂ) * v (Sum.inr j) = z * v (Sum.inl 1) := by
      have h := congr_fun hv (Sum.inl 1)
      simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two,
        Matrix.map_apply, Complex.coe_algebraMap, ebmReducedMatrix_inl_one_inl_zero,
        ebmReducedMatrix_inl_one_inl_one, ebmReducedMatrix_inl_one_inr, Pi.smul_apply,
        smul_eq_mul, Complex.ofReal_neg, neg_mul, Finset.sum_neg_distrib] at h
      push_cast at h; linear_combination h
    have hv0_ne : v (Sum.inl 0) ≠ 0 := fun hv0 ↦ hv_ne <| by
      have hv1 : v (Sum.inl 1) = 0 := by rw [h0, hv0, mul_zero]
      have hvw : ∀ i : Fin N, v (Sum.inr i) = 0 := fun i₀ ↦ by
        by_contra hvi₀
        have hi₀ := hinr i₀; rw [hv0, mul_zero] at hi₀
        have hzi₀ : z + (r i₀ : ℂ) = 0 := (mul_eq_zero.mp hi₀).resolve_right hvi₀
        have hvj0 : ∀ j : Fin N, j ≠ i₀ → v (Sum.inr j) = 0 := fun j hji₀ ↦ by
          have hj := hinr j; rw [hv0, mul_zero] at hj
          refine (mul_eq_zero.mp hj).resolve_left fun hzj ↦ hji₀ (hr ?_)
          exact Complex.ofReal_inj.mp (sub_eq_zero.mp (by linear_combination hzj - hzi₀))
        have hsum1 := h1
        rw [hv0, hv1, mul_zero, mul_zero, zero_sub,
          Finset.sum_eq_single i₀ (fun j _ hji₀ ↦ by rw [hvj0 j hji₀, mul_zero])
            (fun hi₀ ↦ absurd (Finset.mem_univ i₀) hi₀), neg_eq_zero] at hsum1
        exact hvi₀ ((mul_eq_zero.mp hsum1).resolve_left (Complex.ofReal_ne_zero.mpr (hb i₀)))
      ext (p | i)
      · rcases fin_two_eq_zero_or_one p with rfl | rfl
        · exact hv0
        · exact hv1
      · exact hvw i
    have hω : (ebmModeFreq k : ℂ) ^ 2 ≠ 0 :=
      pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr (ebmModeFreq_ne_zero hk))
    have hz_ne : ∀ i : Fin N, z + (r i : ℂ) ≠ 0 := fun i hzi ↦ by
      have hi := hinr i; rw [hzi, zero_mul] at hi
      exact mul_ne_zero (neg_ne_zero.mpr hω) hv0_ne hi.symm
    have hv_scale : v = v (Sum.inl 0) • ebmModeEigenvector r k z := by
      ext (p | i)
      · rcases fin_two_eq_zero_or_one p with rfl | rfl
        · simp
        · simp [h0, mul_comm]
      · simp only [Pi.smul_apply, smul_eq_mul, ebmModeEigenvector_inr]
        refine mul_left_cancel₀ (hz_ne i) ?_
        calc
          (z + (r i : ℂ)) * v (Sum.inr i) =
              -(ebmModeFreq k : ℂ) ^ 2 * v (Sum.inl 0) := hinr i
          _ = v (Sum.inl 0) * (-((z + (r i : ℂ)) * (z + (r i : ℂ))⁻¹) *
                (ebmModeFreq k : ℂ) ^ 2) := by rw [mul_inv_cancel₀ (hz_ne i)]; ring
          _ = (z + (r i : ℂ)) *
                (v (Sum.inl 0) * (-(z + (r i : ℂ))⁻¹ * (ebmModeFreq k : ℂ) ^ 2)) := by ring
    rw [← ebmReducedMatrix_mulVec_ebmModeEigenvector D r b hk hz_ne]
    rw [hv_scale, Matrix.mulVec_smul, smul_comm z (v (Sum.inl 0))] at hv
    ext idx; exact mul_left_cancel₀ hv0_ne (congr_fun hv idx)
  · have hz : ∀ i : Fin N, z + (r i : ℂ) ≠ 0 := fun i hzi ↦ by
      rw [eq_neg_of_add_eq_zero_left hzi] at hroot
      exact aeval_ebmCharPoly_neg_rate_ne_zero D hr k (hb i) hroot
    exact ⟨ebmModeEigenvector r k z, ebmModeEigenvector_ne_zero r k z,
      (ebmReducedMatrix_mulVec_ebmModeEigenvector D r b hk hz).mpr hroot⟩

/-- Pointwise separation-of-variables identity factoring the action of `ebmAugmentedOp` on
`ebmSpatialEigenfunction r k z` through multiplication by `ebmReducedMatrix D r b k`. -/
theorem ebmAugmentedOp_ebmSpatialEigenfunction_eq_mulVec (D : ℝ) {N : ℕ} (r b : Fin N → ℝ)
    (k : ℕ) (z : ℂ) (idx : Fin 2 ⊕ Fin N) (x : ℝ) :
    ebmAugmentedOp D r b (ebmSpatialEigenfunction r k z) idx x =
      (((ebmReducedMatrix D r b k).map (algebraMap ℝ ℂ)).mulVec
          (ebmModeEigenvector r k z) idx) * (ebmSpatialMode k x : ℂ) := by
  have hu0 : ebmSpatialEigenfunction r k z (Sum.inl 0) =
      fun y ↦ (ebmSpatialMode k y : ℂ) :=
    funext (ebmSpatialEigenfunction_inl_zero r k z)
  have hd1 : deriv (fun y : ℝ ↦ (ebmSpatialMode k y : ℂ)) =
      fun y ↦ ((deriv (ebmSpatialMode k) y : ℝ) : ℂ) :=
    funext fun y ↦ (hasDerivAt_ebmSpatialMode k y).ofReal_comp.deriv.trans
      (by rw [deriv_ebmSpatialMode])
  have hd2 : deriv (deriv (ebmSpatialEigenfunction r k z (Sum.inl 0))) x =
      -(ebmModeFreq k : ℂ) ^ 2 * (ebmSpatialMode k x : ℂ) := by
    rw [hu0, hd1]
    exact (hasDerivAt_deriv_ebmSpatialMode k x).ofReal_comp.deriv.trans
      (by rw [ebmSpatialEigenvalue_def]; push_cast; ring)
  rcases idx with p | i
  · rcases fin_two_eq_zero_or_one p with rfl | rfl
    · rw [ebmReducedMatrix_mulVec_ebmModeEigenvector_inl_zero]; simp
    · rw [ebmAugmentedOp_inl_one, hd2, ebmReducedMatrix_mulVec_ebmModeEigenvector_inl_one,
        add_mul, Finset.sum_mul, sub_eq_add_neg, ← Finset.sum_neg_distrib]
      congr 1; · ring
      · refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [ebmSpatialEigenfunction_inr]; ring
  · rw [ebmAugmentedOp_inr, hd2, ebmSpatialEigenfunction_inr,
      ebmReducedMatrix_mulVec_ebmModeEigenvector_inr]
    ring

/-- Every complex root $z$ of $P_N^k$ (for $k \ge 1$, distinct rates $r_j$, and nonzero $b_i$)
generates an explicit nontrivial spatial eigenfunction `ebmSpatialEigenfunction r k z` of the
augmented PDE operator `ebmAugmentedOp D r b` satisfying the mixed Dirichlet--Neumann boundary
conditions on $(0, \pi / 2)$. -/
theorem ebmAugmentedOp_ebmSpatialEigenfunction (D : ℝ) {N : ℕ} {r b : Fin N → ℝ}
    {k : ℕ} (hk : 1 ≤ k) (hr : Function.Injective r) (hb : ∀ i, b i ≠ 0)
    {z : ℂ} (hz : Polynomial.aeval z (ebmCharPoly D r b k) = 0) :
    (∀ idx x,
      ebmAugmentedOp D r b (ebmSpatialEigenfunction r k z) idx x =
        z * ebmSpatialEigenfunction r k z idx x) ∧
      ebmSpatialEigenfunction r k z (Sum.inl 0) 0 = 0 ∧
      deriv (ebmSpatialEigenfunction r k z (Sum.inl 0)) (Real.pi / 2) = 0 ∧
      ∃ x ∈ Set.Ioo 0 (Real.pi / 2),
        ebmSpatialEigenfunction r k z (Sum.inl 0) x ≠ 0 := by
  have hz_ne : ∀ i : Fin N, z + (r i : ℂ) ≠ 0 := fun i hzi ↦ by
    rw [eq_neg_of_add_eq_zero_left hzi] at hz
    exact aeval_ebmCharPoly_neg_rate_ne_zero D hr k (hb i) hz
  have heig := (ebmReducedMatrix_mulVec_ebmModeEigenvector D r b hk hz_ne).mpr hz
  have hu0 : ebmSpatialEigenfunction r k z (Sum.inl 0) =
      fun y ↦ (ebmSpatialMode k y : ℂ) :=
    funext (ebmSpatialEigenfunction_inl_zero r k z)
  refine ⟨fun idx x ↦ ?_, by simp, ?_, ?_⟩
  · rw [ebmAugmentedOp_ebmSpatialEigenfunction_eq_mulVec, heig, Pi.smul_apply, smul_eq_mul,
      mul_assoc, ← ebmSpatialEigenfunction_def]
  · rw [hu0, (hasDerivAt_ebmSpatialMode k (Real.pi / 2)).ofReal_comp.deriv,
      ← deriv_ebmSpatialMode, deriv_ebmSpatialMode_pi_div_two hk, Complex.ofReal_zero]
  · obtain ⟨x, hx_mem, hx_ne⟩ := exists_ebmSpatialMode_ne_zero hk
    exact ⟨x, hx_mem, by simpa using Complex.ofReal_ne_zero.mpr hx_ne⟩

/-- Every component of `ebmSpatialEigenfunction r k z` is smooth on $\mathbb{R}$ (hence belongs
to $H^2(\Omega) \times H^1(\Omega) \times L^2(\Omega)^N$ on $\Omega = (0, \pi / 2)$). -/
theorem contDiff_ebmSpatialEigenfunction {N : ℕ} (r : Fin N → ℝ) (k : ℕ) (z : ℂ)
    (idx : Fin 2 ⊕ Fin N) :
    ContDiff ℝ (⊤ : WithTop ℕ∞) (ebmSpatialEigenfunction r k z idx) := by
  have hfun : ebmSpatialEigenfunction r k z idx =
      fun x ↦ ebmModeEigenvector r k z idx * Complex.ofRealCLM (Real.sin (ebmModeFreq k * x)) := by
    ext x; rfl
  rw [hfun]
  exact contDiff_const.mul
    (Complex.ofRealCLM.contDiff.comp (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)))

/-- Characteristic-polynomial equivalence for the quasi-static system at spatial mode $k \ge 1$
($\xi = -(2k - 1)^2$): under injective rates $r$ and nonzero couplings $b_i \neq 0$, a complex
number $z$ admits a nontrivial eigenmode $(u, w) \in \mathbb{C} \times \mathbb{C}^N$ solving
$D (2k - 1)^2 u + \sum_i b_i w_i = 0$ and $z w_i = -(2k - 1)^2 u - r_i w_i$ if and only if
$P_N(z) = 0$. -/
theorem exists_quasistatic_mode_iff_aeval_ebmLimitPoly_eq_zero (D : ℝ) {N : ℕ}
    {r b : Fin N → ℝ} {k : ℕ} (hk : 1 ≤ k) (hr : Function.Injective r) (hb : ∀ i, b i ≠ 0)
    (z : ℂ) :
    (∃ (u : ℂ) (w : Fin N → ℂ), (u ≠ 0 ∨ w ≠ 0) ∧
        (D : ℂ) * (ebmModeFreq k : ℂ) ^ 2 * u + ∑ i, (b i : ℂ) * w i = 0 ∧
        ∀ i, z * w i = -(ebmModeFreq k : ℂ) ^ 2 * u - (r i : ℂ) * w i) ↔
      Polynomial.aeval z (ebmLimitPoly D r b) = 0 := by
  have hω : (ebmModeFreq k : ℂ) ^ 2 ≠ 0 :=
    pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr (ebmModeFreq_ne_zero hk))
  have hclear : ∀ (hz : ∀ i : Fin N, z + (r i : ℂ) ≠ 0) (u : ℂ),
      (∏ j : Fin N, (z + (r j : ℂ))) *
          ((D : ℂ) * (ebmModeFreq k : ℂ) ^ 2 * u +
            ∑ i, (b i : ℂ) * (-(z + (r i : ℂ))⁻¹ * (ebmModeFreq k : ℂ) ^ 2 * u)) =
        ((ebmModeFreq k : ℂ) ^ 2 * u) * Polynomial.aeval z (ebmLimitPoly D r b) := fun hz u ↦ by
    rw [aeval_ebmLimitPoly]
    simp only [Complex.coe_algebraMap]
    rw [mul_add, Finset.mul_sum, mul_sub]
    have hsum : (∑ i : Fin N, (∏ j : Fin N, (z + (r j : ℂ))) *
          ((b i : ℂ) * (-(z + (r i : ℂ))⁻¹ * (ebmModeFreq k : ℂ) ^ 2 * u))) =
        -((ebmModeFreq k : ℂ) ^ 2 * u) *
          ∑ i : Fin N, (b i : ℂ) * ∏ j ∈ Finset.univ.erase i, (z + (r j : ℂ)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [(Finset.mul_prod_erase Finset.univ (fun j ↦ z + (r j : ℂ)) (Finset.mem_univ i)).symm]
      calc
        (z + (r i : ℂ)) * (∏ j ∈ Finset.univ.erase i, (z + (r j : ℂ))) *
            ((b i : ℂ) * (-(z + (r i : ℂ))⁻¹ * (ebmModeFreq k : ℂ) ^ 2 * u)) =
          -((ebmModeFreq k : ℂ) ^ 2 * u) *
            ((b i : ℂ) * (((z + (r i : ℂ)) * (z + (r i : ℂ))⁻¹) *
              ∏ j ∈ Finset.univ.erase i, (z + (r j : ℂ)))) := by ring
        _ = -((ebmModeFreq k : ℂ) ^ 2 * u) *
              ((b i : ℂ) * ∏ j ∈ Finset.univ.erase i, (z + (r j : ℂ))) := by
          rw [mul_inv_cancel₀ (hz i), one_mul]
    rw [hsum]; ring
  refine ⟨fun ⟨u, w, hne, halg, hode⟩ ↦ ?_, fun hroot ↦ ?_⟩
  · have hw : ∀ i : Fin N, (z + (r i : ℂ)) * w i = -(ebmModeFreq k : ℂ) ^ 2 * u := fun i ↦ by
      linear_combination hode i
    have hu_ne : u ≠ 0 := fun hu ↦ by
      have hw0 : w = 0 := funext fun i₀ ↦ by
        by_contra hwi₀
        have hi₀ := hw i₀; rw [hu, mul_zero] at hi₀
        have hzi₀ : z + (r i₀ : ℂ) = 0 := (mul_eq_zero.mp hi₀).resolve_right hwi₀
        have hwj0 : ∀ j : Fin N, j ≠ i₀ → w j = 0 := fun j hji₀ ↦ by
          have hj := hw j; rw [hu, mul_zero] at hj
          refine (mul_eq_zero.mp hj).resolve_left fun hzj ↦ hji₀ (hr ?_)
          exact Complex.ofReal_inj.mp (sub_eq_zero.mp (by linear_combination hzj - hzi₀))
        have hsum := halg
        rw [hu, mul_zero, zero_add,
          Finset.sum_eq_single i₀ (fun j _ hji₀ ↦ by rw [hwj0 j hji₀, mul_zero])
            (fun hi₀ ↦ absurd (Finset.mem_univ i₀) hi₀)] at hsum
        exact hwi₀ ((mul_eq_zero.mp hsum).resolve_left (Complex.ofReal_ne_zero.mpr (hb i₀)))
      rcases hne with hu_ne' | hw_ne'
      · exact hu_ne' hu
      · exact hw_ne' hw0
    have hz_ne : ∀ i : Fin N, z + (r i : ℂ) ≠ 0 := fun i hzi ↦ by
      have hi := hw i; rw [hzi, zero_mul] at hi
      exact mul_ne_zero (neg_ne_zero.mpr hω) hu_ne hi.symm
    have hw_eq : ∀ i : Fin N, w i = -(z + (r i : ℂ))⁻¹ * (ebmModeFreq k : ℂ) ^ 2 * u := fun i ↦
      mul_left_cancel₀ (hz_ne i) <| by
        calc
          (z + (r i : ℂ)) * w i = -(ebmModeFreq k : ℂ) ^ 2 * u := hw i
          _ = -((z + (r i : ℂ)) * (z + (r i : ℂ))⁻¹) * (ebmModeFreq k : ℂ) ^ 2 * u := by
            rw [mul_inv_cancel₀ (hz_ne i)]; ring
          _ = (z + (r i : ℂ)) * (-(z + (r i : ℂ))⁻¹ * (ebmModeFreq k : ℂ) ^ 2 * u) := by ring
    have hprod_eq := hclear hz_ne u
    have hhalg : (D : ℂ) * (ebmModeFreq k : ℂ) ^ 2 * u +
        ∑ i, (b i : ℂ) * (-(z + (r i : ℂ))⁻¹ * (ebmModeFreq k : ℂ) ^ 2 * u) = 0 := by
      simpa only [← hw_eq] using halg
    rw [hhalg, mul_zero] at hprod_eq
    exact (mul_eq_zero.mp hprod_eq.symm).resolve_left (mul_ne_zero hω hu_ne)
  · have hz_ne : ∀ i : Fin N, z + (r i : ℂ) ≠ 0 := fun i hzi ↦ by
      rw [eq_neg_of_add_eq_zero_left hzi] at hroot
      exact aeval_ebmLimitPoly_neg_rate_ne_zero D hr (hb i) hroot
    refine ⟨1, fun i ↦ -(z + (r i : ℂ))⁻¹ * (ebmModeFreq k : ℂ) ^ 2, Or.inl one_ne_zero, ?_, ?_⟩
    · have hprod_ne : (∏ j : Fin N, (z + (r j : ℂ))) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun j _ ↦ hz_ne j
      refine mul_left_cancel₀ hprod_ne ?_
      rw [mul_zero]
      have h1 := hclear hz_ne 1
      simpa only [mul_one, hroot, mul_zero] using h1
    · intro i
      calc
        z * (-(z + (r i : ℂ))⁻¹ * (ebmModeFreq k : ℂ) ^ 2) =
            -((z + (r i : ℂ)) * (z + (r i : ℂ))⁻¹) * (ebmModeFreq k : ℂ) ^ 2 -
              (r i : ℂ) * (-(z + (r i : ℂ))⁻¹ * (ebmModeFreq k : ℂ) ^ 2) := by ring
        _ = -(ebmModeFreq k : ℂ) ^ 2 * 1 -
              (r i : ℂ) * (-(z + (r i : ℂ))⁻¹ * (ebmModeFreq k : ℂ) ^ 2) := by
          rw [mul_inv_cancel₀ (hz_ne i)]; ring

end
end Papers.arxiv_2509_16714

end
