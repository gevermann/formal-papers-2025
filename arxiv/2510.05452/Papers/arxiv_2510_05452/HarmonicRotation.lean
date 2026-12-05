module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin Plumridge, Cory Hauck, Steffen
   Schotthofer, "Data-Driven Filtering of the Spherical Harmonics Method", arXiv:2510.05452,
   https://arxiv.org/abs/2510.05452. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_05452.Defs

import PaperLib.Analysis.Approximation.LegendreProjection
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.RingTheory.MvPolynomial.Harmonic.Orthogonal

/-!
# Filter Operator Properties and Spherical Harmonic Orthogonal Representations

This module formalizes the spectral filter properties and scattering moment bounds of Section 2,
together with the orthogonal representation theory of real spherical harmonics and induced moment
rotation operators of Section 3.3 of Benjamin Plumridge, Cory Hauck, and Steffen Schotthofer,
*Data-Driven Filtering of the Spherical Harmonics Method* (`arXiv:2510.05452v1`), proved under
standard Lean axioms:

* Verification that `expFilter α` ($f(s) = \exp(-s^\alpha)$) is a spectral filter function of
  order $\alpha$ for every $\alpha \ge 1$ (`isFilterFunctionOfOrder_expFilter`), specialization to
  $\alpha = 4$ with $f^{(4)}(0) = -24$, vanishing of $\mathbf{F}_{(0,0),(0,0)}$, non-negativity
  of all diagonal entries of $\mathbf{F}$ for positive filter functions
  (`filterMatrix_diag_nonneg_of_pos`), conservation of particle concentration under the filter
  operator, and strict eigenvalue bounds $|g_\ell| < 1$ ($\ell \ge 1$) for normalized non-negative
  scattering kernels.
* Construction of the degree-$\ell$ orthogonal representation blocks `harmonicRotBlock`
  ($\mathbf{Z}_O^\ell$) and block-diagonal matrix `harmonicRotMatrix` ($\mathbf{Z}_O$), proving
  $\mathbf{r}_\ell(\bm{\Omega}) = \mathbf{Z}_O^\ell \mathbf{r}_\ell(O\bm{\Omega})$, orthogonality,
  uniqueness, functoriality, representative-independence of $\mathcal{W}_O$
  (`momentVec_rotPhaseSpace_eq_momentRotOp`), and
  $(\mathcal{W}_O \mathbf{v})(\bm{x}) = \mathbf{Z}_O \mathbf{v}(O\bm{x})$ (`\label{lem_rot_u}`).

## Main declarations

* `Papers.«arxiv-2510.05452».isFilterFunctionOfOrder_expFilter`,
  `Papers.«arxiv-2510.05452».isFilterFunctionOfOrder_expFilter_four`,
  `Papers.«arxiv-2510.05452».filterMatrix_zero_zero`,
  `Papers.«arxiv-2510.05452».filterMatrix_diag_nonneg_of_pos`,
  `Papers.«arxiv-2510.05452».particleConcentration_pnExpansion_smul_filterMatrix`,
  `Papers.«arxiv-2510.05452».scatteringEigenvalue_lt_one`
* `Papers.«arxiv-2510.05452».harmonicRotBlock`, `Papers.«arxiv-2510.05452».harmonicRotMatrix`,
  `Papers.«arxiv-2510.05452».harmonicVecDeg_eq_harmonicRotBlock_mulVec`,
  `Papers.«arxiv-2510.05452».harmonicRotBlock_mem_orthogonalGroup`,
  `Papers.«arxiv-2510.05452».lemma_rot_u_exists`,
  `Papers.«arxiv-2510.05452».momentVec_rotPhaseSpace`,
  `Papers.«arxiv-2510.05452».momentVec_rotPhaseSpace_eq_momentRotOp`,
  `Papers.«arxiv-2510.05452».momentRotOp_eq_harmonicRotMatrix_mulVec`

## Source correspondence

* `NN_FPN.tex` (`arXiv:2510.05452v1`), Section 2.1–2.3
  (`\label{eq:eigen-Q}`, `\label{eq:FPN}`) and Section 3.3 (`\label{def_rotation}`,
  `\label{eq:W_O}`, `\label{lem_rot_u}`, `\label{eq:Z_O}`, `\label{eq:rot_operator}`).

-/

public section

noncomputable section

namespace Papers.arxiv_2510_05452

open MeasureTheory Metric Set Real
open scoped Matrix RealInnerProductSpace Topology Polynomial

/-! ### Section 2.3: Exponential filter properties, conservation, and scattering bounds -/

/-- Smoothness of the exponential spectral filter $f(s) = \exp(-s^\alpha)$ on $\mathbb{R}$. -/
theorem contDiff_expFilter (α : ℕ) {n : WithTop ℕ∞} : ContDiff ℝ n (expFilter α) := by
  have hfun : expFilter α = fun s : ℝ ↦ Real.exp (-(s ^ α)) := by ext s; exact expFilter_apply α s
  rw [hfun]
  exact Real.contDiff_exp.comp ((contDiff_id.pow α).neg)

private lemma expFilter_iteratedDeriv_poly {α : ℕ} (hα : 1 ≤ α) :
    ∀ k : ℕ, 1 ≤ k → k ≤ α →
      ∃ (c : ℝ) (P : ℝ[X]),
        c * ((α - k).factorial : ℝ) = -(α.factorial : ℝ) ∧
        iteratedDeriv k (expFilter α) =
          fun s : ℝ ↦ (c * s ^ (α - k) + s ^ (α - k + 1) * P.eval s) * Real.exp (-(s ^ α)) := by
  intro k hk1 hkα
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  induction j with
  | zero =>
      refine ⟨-(α : ℝ), 0, ?_, ?_⟩
      · cases α with
        | zero => omega
        | succ m => simp only [Nat.add_sub_cancel, Nat.factorial_succ]; push_cast; ring
      · ext s
        rw [zero_add, iteratedDeriv_succ, iteratedDeriv_zero]
        have hfun : expFilter α = fun t : ℝ ↦ Real.exp (-(t ^ α)) := by
          ext t; exact expFilter_apply α t
        rw [hfun, (((hasDerivAt_pow α s).fun_neg).exp).deriv]
        simp only [Polynomial.eval_zero, mul_zero, add_zero]
        ring
  | succ j ih =>
      obtain ⟨c, P, hc, hderiv⟩ := ih (by omega) (by omega)
      set m := α - (j + 1)
      have hm1 : 1 ≤ m := by omega
      have hmsub : m - 1 = α - (j + 1 + 1) := by omega
      obtain ⟨r, hr⟩ : ∃ r, m = r + 1 := ⟨m - 1, by omega⟩
      set P' : ℝ[X] :=
        Polynomial.C ((m + 1 : ℕ) : ℝ) * P + Polynomial.X * P.derivative -
          Polynomial.C (α : ℝ) * Polynomial.X ^ (α - 1) * (Polynomial.C c + Polynomial.X * P)
      refine ⟨c * (m : ℝ), P', ?_, ?_⟩
      · rw [← hmsub]
        have hmfac : (m : ℝ) * ((m - 1).factorial : ℝ) = (m.factorial : ℝ) := by
          rw [hr]
          simp only [Nat.add_sub_cancel, Nat.factorial_succ]
          push_cast
          ring
        calc c * (m : ℝ) * ((m - 1).factorial : ℝ)
            = c * ((m : ℝ) * ((m - 1).factorial : ℝ)) := by ring
          _ = c * (m.factorial : ℝ) := by rw [hmfac]
          _ = -(α.factorial : ℝ) := hc
      · ext s
        rw [iteratedDeriv_succ, hderiv]
        have hd1 : HasDerivAt (fun t : ℝ ↦ c * t ^ m) (c * ((m : ℝ) * s ^ (m - 1))) s :=
          (hasDerivAt_pow m s).const_mul c
        have hd2 : HasDerivAt (fun t : ℝ ↦ t ^ (m + 1) * P.eval t)
            (((m + 1 : ℕ) : ℝ) * s ^ m * P.eval s + s ^ (m + 1) * P.derivative.eval s) s := by
          simpa [Nat.add_sub_cancel] using (hasDerivAt_pow (m + 1) s).fun_mul (P.hasDerivAt s)
        have hdexp := ((hasDerivAt_pow α s).fun_neg).exp
        have htot := (hd1.fun_add hd2).fun_mul hdexp
        rw [htot.deriv, ← hmsub, Nat.sub_add_cancel hm1]
        simp only [P', Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul,
          Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X]
        rw [pow_succ s m]
        ring

/-- Vanishing of lower-order derivatives $(e^{-s^\alpha})^{(\ell)}(0) = 0$ for
$1 \le \ell \le \alpha - 1$. -/
theorem iteratedDerivWithin_expFilter_zero_of_lt {α ℓ : ℕ} (hα : 1 ≤ α)
    (hℓ1 : 1 ≤ ℓ) (hℓα : ℓ ≤ α - 1) :
    iteratedDerivWithin ℓ (expFilter α) (Set.Icc 0 1) 0 = 0 := by
  rw [iteratedDerivWithin_eq_iteratedDeriv uniqueDiffOn_Icc_zero_one
    (contDiff_expFilter α (n := ℓ)).contDiffAt ⟨le_rfl, zero_le_one⟩]
  obtain ⟨c, P, _, hEq⟩ := expFilter_iteratedDeriv_poly hα ℓ hℓ1 (by omega)
  rw [hEq]
  simp [zero_pow (show α - ℓ ≠ 0 by omega), zero_pow (show α - ℓ + 1 ≠ 0 by omega)]

/-- Exact $\alpha$-th derivative $(e^{-s^\alpha})^{(\alpha)}(0) = -\alpha!$ on $[0, 1]$ for
$\alpha \ge 1$. -/
theorem iteratedDerivWithin_expFilter_self_zero {α : ℕ} (hα : 1 ≤ α) :
    iteratedDerivWithin α (expFilter α) (Set.Icc 0 1) 0 = -(α.factorial : ℝ) := by
  rw [iteratedDerivWithin_eq_iteratedDeriv uniqueDiffOn_Icc_zero_one
    (contDiff_expFilter α (n := α)).contDiffAt ⟨le_rfl, zero_le_one⟩]
  obtain ⟨c, P, hc, hEq⟩ := expFilter_iteratedDeriv_poly hα α hα le_rfl
  simp only [Nat.sub_self, Nat.factorial_zero, Nat.cast_one, mul_one] at hc
  rw [hEq, hc]
  simp [zero_pow (show α ≠ 0 by omega)]

/-- For every $\alpha \ge 1$, the exponential filter $f(s) = \exp(-s^\alpha)$ is a spectral filter
function of order $\alpha$ on $[0, 1]$ (`NN_FPN.tex` Section 2.3, Eqs. (11)–(12)). -/
theorem isFilterFunctionOfOrder_expFilter {α : ℕ} (hα : 1 ≤ α) :
    IsFilterFunctionOfOrder α (expFilter α) := by
  rw [isFilterFunctionOfOrder_iff]
  refine ⟨hα, (contDiff_expFilter α).contDiffOn,
    fun s _ ↦ by rw [expFilter_apply]; exact (Real.exp_pos _).le,
    fun s₁ hs₁ s₂ _ hs₁₂ ↦ by
      rw [expFilter_apply, expFilter_apply, Real.exp_le_exp, neg_le_neg_iff]
      exact pow_le_pow_left₀ hs₁.1 hs₁₂ α,
    by rw [expFilter_apply, zero_pow (by omega), neg_zero, Real.exp_zero],
    fun ℓ hℓ1 hℓα ↦ iteratedDerivWithin_expFilter_zero_of_lt hα hℓ1 hℓα, ?_⟩
  rw [iteratedDerivWithin_expFilter_self_zero hα]
  exact neg_ne_zero.mpr (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero α))

/-- Fourth derivative at $0$ of the fourth-order exponential filter $\exp(-s^4)$ equals $-24$. -/
theorem iteratedDerivWithin_four_expFilter_four_zero :
    iteratedDerivWithin 4 (expFilter 4) (Set.Icc 0 1) 0 = -24 := by
  rw [iteratedDerivWithin_expFilter_self_zero (by omega)]
  norm_num [Nat.factorial]

/-- The fourth-order exponential filter $f(s) = \exp(-s^4)$ used in `NN_FPN.tex` Eq. (12) is a
spectral filter function of order $4$. -/
theorem isFilterFunctionOfOrder_expFilter_four : IsFilterFunctionOfOrder 4 (expFilter 4) :=
  isFilterFunctionOfOrder_expFilter (by omega)

/-- For any filter function $f$ of order $\alpha$, $\mathbf{F}_{(0,0),(0,0)} = 0$
(`NN_FPN.tex` Section 2.3, line 314). -/
theorem filterMatrix_zero_zero {α : ℕ} {f : ℝ → ℝ} (hf : IsFilterFunctionOfOrder α f) (N : ℕ) :
    filterMatrix N f (harmonicIndexZero N) (harmonicIndexZero N) = 0 := by
  obtain ⟨_, _, _, _, hf0, _, _⟩ := (isFilterFunctionOfOrder_iff α f).mp hf
  simp [filterMatrix_apply, hf0]

/-- The filter matrix annihilates the $(0, 0)$ moment: $(\mathbf{F}\mathbf{u})_0^0 = 0$. -/
theorem filterMatrix_mulVec_harmonicIndexZero {α : ℕ} {f : ℝ → ℝ}
    (hf : IsFilterFunctionOfOrder α f) (N : ℕ) (u : HarmonicIndex N → ℝ) :
    (filterMatrix N f *ᵥ u) (harmonicIndexZero N) = 0 := by
  simp only [Matrix.mulVec, dotProduct]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  by_cases hj : harmonicIndexZero N = j
  · subst hj; rw [filterMatrix_zero_zero hf N, zero_mul]
  · simp [filterMatrix_apply, hj]

/-- Scaling the filtered vector by $\sigma_f$ leaves the $(0, 0)$ moment zero
(`NN_FPN.tex` line 314). -/
theorem smul_filterMatrix_mulVec_harmonicIndexZero {α : ℕ} {f : ℝ → ℝ}
    (hf : IsFilterFunctionOfOrder α f) (N : ℕ) (σ_f : ℝ) (u : HarmonicIndex N → ℝ) :
    (σ_f • (filterMatrix N f *ᵥ u)) (harmonicIndexZero N) = 0 := by
  rw [Pi.smul_apply, filterMatrix_mulVec_harmonicIndexZero hf N u, smul_zero]

/-- Conservation of total particle concentration under the $FP_N$ filter term:
$\langle \mathbf{r}^\top (\sigma_f \mathbf{F} \mathbf{u}) \rangle = 0$ (`NN_FPN.tex` line 314). -/
theorem particleConcentration_pnExpansion_smul_filterMatrix {α : ℕ} {f : ℝ → ℝ}
    (hf : IsFilterFunctionOfOrder α f) (N : ℕ) (σ_f : ℝ) (u : HarmonicIndex N → ℝ) :
    particleConcentration (pnExpansion N (σ_f • (filterMatrix N f *ᵥ u))) = 0 := by
  rw [particleConcentration_pnExpansion, smul_filterMatrix_mulVec_harmonicIndexZero hf N σ_f u,
    mul_zero]

/-- Explicit entries of $\mathbf{F}$ for $f(s) = \exp(-s^\alpha)$:
$\mathbf{F}_{(\ell,m),(\ell,m)} = (\ell / (N + 1))^\alpha$. -/
theorem filterMatrix_expFilter_apply (N α : ℕ) (i j : HarmonicIndex N) :
    filterMatrix N (expFilter α) i j =
      if i = j then ((i.1.1 : ℝ) / ((N : ℝ) + 1)) ^ α else 0 := by
  rw [filterMatrix_apply]
  split_ifs with hij
  · rw [expFilter_apply, Real.log_exp, neg_neg]
  · rfl

/-- For any filter function $f$ of order $\alpha$ that is strictly positive on $[0, 1]$, every
diagonal entry $\mathbf{F}_{(\ell,m),(\ell,m)} = -\log(f(\ell / (N + 1)))$ is non-negative
(`NN_FPN.tex` Section 2.3, Eq. (14)). -/
theorem filterMatrix_diag_nonneg_of_pos {α : ℕ} {f : ℝ → ℝ}
    (hf : IsFilterFunctionOfOrder α f) (hpos : ∀ s ∈ Set.Icc (0 : ℝ) 1, 0 < f s)
    (N : ℕ) (idx : HarmonicIndex N) :
    0 ≤ filterMatrix N f idx idx := by
  obtain ⟨_, _, _, hanti, hf0, _, _⟩ := (isFilterFunctionOfOrder_iff α f).mp hf
  set s : ℝ := (idx.1.1 : ℝ) / ((N : ℝ) + 1)
  have hs_nonneg : 0 ≤ s := div_nonneg (Nat.cast_nonneg _) (by positivity)
  have hs_le_one : s ≤ 1 :=
    (div_le_one (by positivity)).mpr (by exact_mod_cast idx.1.isLt.le)
  have hs : s ∈ Set.Icc (0 : ℝ) 1 := ⟨hs_nonneg, hs_le_one⟩
  have hfs_pos : 0 < f s := hpos s hs
  have hfs_le_one : f s ≤ 1 := by
    rw [← hf0]
    exact hanti ⟨le_rfl, zero_le_one⟩ hs hs_nonneg
  simp only [filterMatrix_apply, ↓reduceIte, neg_nonneg]
  exact Real.log_nonpos hfs_pos.le hfs_le_one

private lemma intervalIntegrable_poly_mul {g : ℝ → ℝ}
    (hg : IntervalIntegrable g volume (-1) 1) (P : ℝ[X]) :
    IntervalIntegrable (fun η : ℝ ↦ P.eval η * g η) volume (-1) 1 := by
  have hle : (-1 : ℝ) ≤ 1 := by norm_num
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hle] at hg ⊢
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    P.continuous.continuousOn
  refine hg.bdd_mul (c := C) P.continuous.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with η hη
  exact hC η (Set.Ioc_subset_Icc_self hη)

private lemma two_pi_mul_integral_normalized {g : ℝ → ℝ} (hg : IsNormalizedScatteringKernel g) :
    2 * π * (∫ η in (-1 : ℝ)..1, g η) = 1 := by
  have h0 := scatteringEigenvalue_zero_of_normalized hg
  rw [scatteringEigenvalue_def] at h0
  simpa [Polynomial.legendre_zero] using h0

/-- For any normalized non-negative scattering kernel $g$, every Legendre scattering moment
satisfies $|g_\ell| \le 1$ (`NN_FPN.tex` Section 2.2, line 227). -/
theorem abs_scatteringEigenvalue_le_one {g : ℝ → ℝ} (hg : IsNormalizedScatteringKernel g)
    (hnonneg : ∀ η ∈ Set.Icc (-1 : ℝ) 1, 0 ≤ g η) (ℓ : ℕ) :
    |scatteringEigenvalue g ℓ| ≤ 1 := by
  obtain ⟨hint, _⟩ := (isNormalizedScatteringKernel_iff g).mp hg
  have hnorm := two_pi_mul_integral_normalized hg
  have hP := intervalIntegrable_poly_mul hint (Polynomial.legendre ℓ)
  have hle : (-1 : ℝ) ≤ 1 := by norm_num
  rw [scatteringEigenvalue_def, abs_le]
  constructor
  · have hmono : (∫ η in (-1 : ℝ)..1, -g η) ≤
        ∫ η in (-1 : ℝ)..1, (Polynomial.legendre ℓ).eval η * g η :=
      intervalIntegral.integral_mono_on hle hint.neg hP fun η hη ↦ by
        nlinarith [(abs_le.mp (Polynomial.abs_legendre_eval_le_one ℓ hη)).1, hnonneg η hη]
    rw [intervalIntegral.integral_neg] at hmono
    nlinarith [Real.pi_pos, hmono, hnorm]
  · have hmono : (∫ η in (-1 : ℝ)..1, (Polynomial.legendre ℓ).eval η * g η) ≤
        ∫ η in (-1 : ℝ)..1, g η :=
      intervalIntegral.integral_mono_on hle hP hint fun η hη ↦ by
        nlinarith [(abs_le.mp (Polynomial.abs_legendre_eval_le_one ℓ hη)).2, hnonneg η hη]
    nlinarith [Real.pi_pos, hmono, hnorm]

/-- For any normalized non-negative scattering kernel $g$ and every harmonic degree $\ell \ge 1$,
$|g_\ell| < 1$ strictly (`NN_FPN.tex` Section 2.2, line 227). -/
theorem abs_scatteringEigenvalue_lt_one {g : ℝ → ℝ} (hg : IsNormalizedScatteringKernel g)
    (hnonneg : ∀ η ∈ Set.Icc (-1 : ℝ) 1, 0 ≤ g η) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    |scatteringEigenvalue g ℓ| < 1 := by
  obtain ⟨hint, _⟩ := (isNormalizedScatteringKernel_iff g).mp hg
  have hnorm := two_pi_mul_integral_normalized hg
  have hpos_int : ∀ Q : ℝ[X], Q ≠ 0 → (∀ η ∈ Set.Icc (-1 : ℝ) 1, 0 ≤ Q.eval η) →
      0 < ∫ η in (-1 : ℝ)..1, Q.eval η * g η := by
    intro Q hQ hQnn
    have hQi := intervalIntegrable_poly_mul hint Q
    have hnn_ae : 0 ≤ᵐ[volume.restrict (Set.uIoc (-1 : ℝ) 1)] fun η ↦ Q.eval η * g η := by
      rw [Set.uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with η hη
      exact mul_nonneg (hQnn η (Set.Ioc_subset_Icc_self hη))
        (hnonneg η (Set.Ioc_subset_Icc_self hη))
    rw [intervalIntegral.integral_pos_iff_support_of_nonneg_ae' hnn_ae hQi]
    refine ⟨by norm_num, ?_⟩
    by_contra hzero
    have hmeas0 : volume (Function.support (fun η ↦ Q.eval η * g η) ∩ Set.Ioc (-1 : ℝ) 1) = 0 :=
      nonpos_iff_eq_zero.mp (not_lt.mp hzero)
    have hroots_zero : volume {η : ℝ | Q.eval η = 0} = 0 :=
      measure_mono_null (fun η hη ↦ Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hQ).mpr hη))
        (Q.roots.toFinset.finite_toSet.measure_zero volume)
    have hg_sub : Function.support g ∩ Set.Ioc (-1 : ℝ) 1 ⊆
        (Function.support (fun η ↦ Q.eval η * g η) ∩ Set.Ioc (-1 : ℝ) 1) ∪
          {η : ℝ | Q.eval η = 0} := fun η ⟨hgnz, hIoc⟩ ↦
      if hQ0 : Q.eval η = 0 then Or.inr hQ0 else Or.inl ⟨mul_ne_zero hQ0 hgnz, hIoc⟩
    have hg_zero : volume (Function.support g ∩ Set.Ioc (-1 : ℝ) 1) = 0 :=
      measure_mono_null hg_sub (measure_union_null hmeas0 hroots_zero)
    have hgnn_ae : 0 ≤ᵐ[volume.restrict (Set.uIoc (-1 : ℝ) 1)] g := by
      rw [Set.uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with η hη
      exact hnonneg η (Set.Ioc_subset_Icc_self hη)
    have hg_pos : 0 < ∫ η in (-1 : ℝ)..1, g η :=
      pos_of_mul_pos_right (by linarith : 0 < 2 * π * ∫ η in (-1 : ℝ)..1, g η) (by positivity)
    exact (((intervalIntegral.integral_pos_iff_support_of_nonneg_ae' hgnn_ae hint).mp
      hg_pos).2).ne' hg_zero
  have hP1 : (1 : ℝ[X]) - Polynomial.legendre ℓ ≠ 0 := fun hEq ↦ by
    have hd := congrArg Polynomial.natDegree (sub_eq_zero.mp hEq).symm
    rw [Polynomial.natDegree_legendre, Polynomial.natDegree_one] at hd; omega
  have hP2 : (1 : ℝ[X]) + Polynomial.legendre ℓ ≠ 0 := fun hEq ↦ by
    have hd := congrArg Polynomial.natDegree (eq_neg_of_add_eq_zero_right hEq)
    rw [Polynomial.natDegree_legendre, Polynomial.natDegree_neg, Polynomial.natDegree_one] at hd
    omega
  have hpos1 := hpos_int (1 - Polynomial.legendre ℓ) hP1 fun η hη ↦ by
    simp only [Polynomial.eval_sub, Polynomial.eval_one]
    linarith [(abs_le.mp (Polynomial.abs_legendre_eval_le_one ℓ hη)).2]
  have hpos2 := hpos_int (1 + Polynomial.legendre ℓ) hP2 fun η hη ↦ by
    simp only [Polynomial.eval_add, Polynomial.eval_one]
    linarith [(abs_le.mp (Polynomial.abs_legendre_eval_le_one ℓ hη)).1]
  have hLi := intervalIntegrable_poly_mul hint (Polynomial.legendre ℓ)
  have hs1 : (∫ η in (-1 : ℝ)..1, ((1 : ℝ[X]) - Polynomial.legendre ℓ).eval η * g η) =
      (∫ η in (-1 : ℝ)..1, g η) - ∫ η in (-1 : ℝ)..1, (Polynomial.legendre ℓ).eval η * g η := by
    rw [show (fun η : ℝ ↦ ((1 : ℝ[X]) - Polynomial.legendre ℓ).eval η * g η) =
      fun η ↦ g η - (Polynomial.legendre ℓ).eval η * g η by ext η; simp [sub_mul],
      intervalIntegral.integral_sub hint hLi]
  have hs2 : (∫ η in (-1 : ℝ)..1, ((1 : ℝ[X]) + Polynomial.legendre ℓ).eval η * g η) =
      (∫ η in (-1 : ℝ)..1, g η) + ∫ η in (-1 : ℝ)..1, (Polynomial.legendre ℓ).eval η * g η := by
    rw [show (fun η : ℝ ↦ ((1 : ℝ[X]) + Polynomial.legendre ℓ).eval η * g η) =
      fun η ↦ g η + (Polynomial.legendre ℓ).eval η * g η by ext η; simp [add_mul],
      intervalIntegral.integral_add hint hLi]
  rw [hs1] at hpos1; rw [hs2] at hpos2; rw [scatteringEigenvalue_def, abs_lt]
  constructor <;> nlinarith [Real.pi_pos, hpos1, hpos2, hnorm]

/-- Strict upper bound $g_\ell < 1$ for $\ell \ge 1$ for any normalized non-negative scattering
kernel (`NN_FPN.tex` line 227). -/
theorem scatteringEigenvalue_lt_one {g : ℝ → ℝ} (hg : IsNormalizedScatteringKernel g)
    (hnonneg : ∀ η ∈ Set.Icc (-1 : ℝ) 1, 0 ≤ g η) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    scatteringEigenvalue g ℓ < 1 :=
  (abs_lt.mp (abs_scatteringEigenvalue_lt_one hg hnonneg hℓ)).2

/-! ### Section 3.3: Canonical orthogonal matrices $\mathbf{Z}_O^\ell$ and $\mathbf{Z}_O$ -/

/-- Canonical $(2\ell + 1) \times (2\ell + 1)$ orthogonal representation block $\mathbf{Z}_O^\ell$
with entries $(\mathbf{Z}_O^\ell)_{m, m'} = \langle r_\ell^m(\cdot)\, r_\ell^{m'}(O\cdot) \rangle$
(`\label{lem_rot_u}`, `\label{eq:Z_O}`). -/
def harmonicRotBlock (ℓ : ℕ) (O : Matrix.orthogonalGroup (Fin 3) ℝ) :
    Matrix (HarmonicOrder ℓ) (HarmonicOrder ℓ) ℝ :=
  Matrix.of fun m m' ↦
    angularIntegral (fun ω ↦ harmonicVecDeg ℓ ω m * harmonicVecDeg ℓ (orthSphere O ω) m')

lemma harmonicRotBlock_def (ℓ : ℕ) (O : Matrix.orthogonalGroup (Fin 3) ℝ) :
    harmonicRotBlock ℓ O = Matrix.of fun m m' ↦
      angularIntegral (fun ω ↦ harmonicVecDeg ℓ ω m * harmonicVecDeg ℓ (orthSphere O ω) m') := by
  rfl

@[simp, grind =]
theorem harmonicRotBlock_apply (ℓ : ℕ) (O : Matrix.orthogonalGroup (Fin 3) ℝ)
    (m m' : HarmonicOrder ℓ) :
    harmonicRotBlock ℓ O m m' =
      angularIntegral (fun ω ↦ harmonicVecDeg ℓ ω m * harmonicVecDeg ℓ (orthSphere O ω) m') := by
  rfl

/-- Block-diagonal $(N + 1)^2 \times (N + 1)^2$ orthogonal representation matrix
$\mathbf{Z}_O = \mathrm{diag}(\mathbf{Z}_O^0, \dots, \mathbf{Z}_O^N)$ (`\label{lem_rot_u}`). -/
def harmonicRotMatrix (N : ℕ) (O : Matrix.orthogonalGroup (Fin 3) ℝ) :
    Matrix (HarmonicIndex N) (HarmonicIndex N) ℝ :=
  Matrix.blockDiagonal' fun ℓ : Fin (N + 1) ↦ harmonicRotBlock ℓ.1 O

lemma harmonicRotMatrix_def (N : ℕ) (O : Matrix.orthogonalGroup (Fin 3) ℝ) :
    harmonicRotMatrix N O =
      Matrix.blockDiagonal' fun ℓ : Fin (N + 1) ↦ harmonicRotBlock ℓ.1 O := by rfl

@[simp, grind =]
theorem harmonicRotMatrix_apply_same (N : ℕ) (O : Matrix.orthogonalGroup (Fin 3) ℝ)
    (ℓ : Fin (N + 1)) (m m' : HarmonicOrder ℓ.1) :
    harmonicRotMatrix N O ⟨ℓ, m⟩ ⟨ℓ, m'⟩ = harmonicRotBlock ℓ.1 O m m' := by
  simp [harmonicRotMatrix_def]

theorem harmonicRotMatrix_apply_of_ne (N : ℕ) (O : Matrix.orthogonalGroup (Fin 3) ℝ)
    {i j : HarmonicIndex N} (h : i.1 ≠ j.1) :
    harmonicRotMatrix N O i j = 0 := by
  rcases i with ⟨iℓ, im⟩
  rcases j with ⟨jℓ, jm⟩
  dsimp only at h
  rw [harmonicRotMatrix_def]
  exact Matrix.blockDiagonal'_apply_ne (fun ℓ : Fin (N + 1) ↦ harmonicRotBlock ℓ.1 O) im jm h

private lemma comp_orthSphere_mem_sphericalHarmonicSubmodule (ℓ : ℕ)
    (Q : Matrix.orthogonalGroup (Fin 3) ℝ) {f : C(Sphere2, ℝ)}
    (hf : f ∈ MvPolynomial.sphericalHarmonicSubmodule (Fin 3) ℓ) :
    f.comp (orthSphereHomeomorph Q : C(Sphere2, Sphere2)) ∈
      MvPolynomial.sphericalHarmonicSubmodule (Fin 3) ℓ := by
  rcases MvPolynomial.mem_sphericalHarmonicSubmodule_iff.mp hf with ⟨p, hp, rfl⟩
  have hQQ : Q.1 * Q.1ᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin 3) ℝ).mp Q.2
  refine MvPolynomial.mem_sphericalHarmonicSubmodule_iff.mpr
    ⟨MvPolynomial.linearSubst Q.1 p, MvPolynomial.linearSubst_mem_harmonicSubmodule hQQ hp, ?_⟩
  ext ω
  simp only [ContinuousMap.comp_apply, MvPolynomial.sphereEval_apply, ContinuousMap.coe_mk,
    orthSphereHomeomorph_apply]
  have hcoord : Q.1 *ᵥ ω.1.ofLp = (orthSphere Q ω : Space3).ofLp := by
    ext i; rw [coe_orthSphere]; exact (orthAct_coord Q ω.1 i).symm
  exact (MvPolynomial.eval_linearSubst Q.1 ω.1.ofLp p).trans
    (congrArg (MvPolynomial.eval · p) hcoord)

private lemma integral_harmonicVecDeg_mul (ℓ : ℕ) (m₁ m₂ : HarmonicOrder ℓ) :
    (∫ ω : Sphere2, harmonicVecDeg ℓ ω m₁ * harmonicVecDeg ℓ ω m₂ ∂sphereSurfaceMeasure) =
      if m₁ = m₂ then 1 else 0 := by
  have hm₁ : |m₁.1| ≤ (ℓ : ℤ) := abs_le.mpr (Finset.mem_Icc.mp m₁.2)
  have hm₂ : |m₂.1| ≤ (ℓ : ℤ) := abs_le.mpr (Finset.mem_Icc.mp m₂.2)
  simp_rw [harmonicVecDeg_apply]
  rw [integral_realSphereHarmonic_mul hm₁ hm₂]
  by_cases h : m₁ = m₂
  · subst h; simp
  · have hne : (ℓ, m₁.1) ≠ (ℓ, m₂.1) := fun hp ↦ h (Subtype.ext (Prod.ext_iff.mp hp).2)
    simp [h, hne]

private lemma integrable_sum_finset_sphere {ι E : Type*} [NormedAddCommGroup E]
    (s : Finset ι) {f : ι → Sphere2 → E}
    (hf : ∀ i ∈ s, Integrable (f i) sphereSurfaceMeasure) :
    Integrable (fun ω : Sphere2 ↦ ∑ i ∈ s, f i ω) sphereSurfaceMeasure := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [show (fun ω : Sphere2 ↦ ∑ i ∈ insert a s, f i ω) =
        fun ω ↦ f a ω + ∑ i ∈ s, f i ω by ext ω; exact Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_sum_univ_sphere {ι E : Type*} [Fintype ι] [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : ι → Sphere2 → E}
    (hf : ∀ i : ι, Integrable (f i) sphereSurfaceMeasure) :
    (∫ ω : Sphere2, ∑ i : ι, f i ω ∂sphereSurfaceMeasure) =
      ∑ i : ι, ∫ ω : Sphere2, f i ω ∂sphereSurfaceMeasure := by
  classical
  have hgen : ∀ s : Finset ι, (∀ i ∈ s, Integrable (f i) sphereSurfaceMeasure) →
      (∫ ω : Sphere2, ∑ i ∈ s, f i ω ∂sphereSurfaceMeasure) =
        ∑ i ∈ s, ∫ ω : Sphere2, f i ω ∂sphereSurfaceMeasure := by
    intro s hs
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
        have hs' : ∀ i ∈ s, Integrable (f i) sphereSurfaceMeasure :=
          fun i hi ↦ hs i (Finset.mem_insert_of_mem hi)
        rw [show (fun ω : Sphere2 ↦ ∑ i ∈ insert a s, f i ω) =
          fun ω ↦ f a ω + ∑ i ∈ s, f i ω by ext ω; exact Finset.sum_insert ha,
          integral_add (hs a (Finset.mem_insert_self a s)) (integrable_sum_finset_sphere s hs'),
          ih hs', Finset.sum_insert ha]
  exact hgen Finset.univ fun i _ ↦ hf i

/-- Degree-$\ell$ spherical-harmonic rotation identity
$\mathbf{r}_\ell(\bm{\Omega}) = \mathbf{Z}_O^\ell \mathbf{r}_\ell(O\bm{\Omega})$
(`\label{lem_rot_u}`, `\label{eq:Z_O}`). -/
theorem harmonicVecDeg_eq_harmonicRotBlock_mulVec (ℓ : ℕ)
    (O : Matrix.orthogonalGroup (Fin 3) ℝ) (ω : Sphere2) :
    harmonicVecDeg ℓ ω = harmonicRotBlock ℓ O *ᵥ harmonicVecDeg ℓ (orthSphere O ω) := by
  ext m
  let h : C(Sphere2, ℝ) :=
    (realSphereHarmonic ℓ m.1).comp (orthSphereHomeomorph O⁻¹ : C(Sphere2, Sphere2))
  have hh : h ∈ MvPolynomial.sphericalHarmonicSubmodule (Fin 3) ℓ :=
    comp_orthSphere_mem_sphericalHarmonicSubmodule ℓ O⁻¹
      (realSphereHarmonic_mem_sphericalHarmonicSubmodule ℓ m.1)
  let c : HarmonicOrder ℓ → ℝ := (realSphereHarmonicBasis ℓ).repr ⟨h, hh⟩
  have hexp (η : Sphere2) : h η = ∑ m' : HarmonicOrder ℓ, c m' * harmonicVecDeg ℓ η m' := by
    have hsum := congrArg (fun Y : MvPolynomial.sphericalHarmonicSubmodule (Fin 3) ℓ ↦
      (Y : C(Sphere2, ℝ)) η) ((realSphereHarmonicBasis ℓ).sum_repr ⟨h, hh⟩)
    simp only [Submodule.coe_sum, ContinuousMap.sum_apply, Submodule.coe_smul_of_tower,
      ContinuousMap.smul_apply, coe_realSphereHarmonicBasis_apply, smul_eq_mul] at hsum
    simp_rw [harmonicVecDeg_apply]
    exact hsum.symm
  have hc_eq (m₀ : HarmonicOrder ℓ) : c m₀ = harmonicRotBlock ℓ O m m₀ := by
    have hint1 : (∫ η : Sphere2, h η * harmonicVecDeg ℓ η m₀ ∂sphereSurfaceMeasure) = c m₀ := by
      simp_rw [hexp, Finset.sum_mul, mul_assoc]
      rw [integral_sum_univ_sphere fun m' ↦ by
        have hcont : Continuous (fun η : Sphere2 ↦
            c m' * (harmonicVecDeg ℓ η m' * harmonicVecDeg ℓ η m₀)) := by
          simp only [harmonicVecDeg_apply]; fun_prop
        exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)]
      have hterm (m' : HarmonicOrder ℓ) :
          (∫ η : Sphere2, c m' * (harmonicVecDeg ℓ η m' * harmonicVecDeg ℓ η m₀)
              ∂sphereSurfaceMeasure) = if m' = m₀ then c m₀ else 0 := by
        rw [integral_const_mul, integral_harmonicVecDeg_mul]
        split_ifs with hm' <;> [subst hm'; skip] <;> ring
      simp_rw [hterm]; simp
    have hint2 : (∫ η : Sphere2, h η * harmonicVecDeg ℓ η m₀ ∂sphereSurfaceMeasure) =
        harmonicRotBlock ℓ O m m₀ := by
      rw [← integral_orthSphere_eq O (fun η ↦ h η * harmonicVecDeg ℓ η m₀),
        harmonicRotBlock_apply, angularIntegral_apply]
      refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
      simp only [h, ContinuousMap.comp_apply, ContinuousMap.coe_mk, orthSphereHomeomorph_apply,
        orthSphere_inv_apply, harmonicVecDeg_apply]
    linarith
  have heval := hexp (orthSphere O ω)
  have hlhs : h (orthSphere O ω) = harmonicVecDeg ℓ ω m := by
    simp only [h, ContinuousMap.comp_apply, ContinuousMap.coe_mk, orthSphereHomeomorph_apply,
      orthSphere_inv_apply, harmonicVecDeg_apply]
  rw [hlhs] at heval
  rw [heval]
  simp only [Matrix.mulVec, dotProduct, hc_eq]

/-- Uniqueness of $\mathbf{Z}_O^\ell$: any matrix $M$ satisfying
$\mathbf{r}_\ell(\bm{\Omega}) = M \mathbf{r}_\ell(O\bm{\Omega})$ on $\mathbb{S}^2$ equals
`harmonicRotBlock ℓ O`. -/
theorem eq_harmonicRotBlock_of_forall_harmonicVecDeg_eq (ℓ : ℕ)
    (O : Matrix.orthogonalGroup (Fin 3) ℝ)
    {M : Matrix (HarmonicOrder ℓ) (HarmonicOrder ℓ) ℝ}
    (hM : ∀ ω : Sphere2, harmonicVecDeg ℓ ω = M *ᵥ harmonicVecDeg ℓ (orthSphere O ω)) :
    M = harmonicRotBlock ℓ O := by
  ext m m₀
  rw [harmonicRotBlock_apply, angularIntegral_apply]
  have hsub (ω : Sphere2) : harmonicVecDeg ℓ ω m * harmonicVecDeg ℓ (orthSphere O ω) m₀ =
      ∑ m' : HarmonicOrder ℓ, M m m' *
        (harmonicVecDeg ℓ (orthSphere O ω) m' * harmonicVecDeg ℓ (orthSphere O ω) m₀) := by
    rw [congrFun (hM ω) m]; simp only [Matrix.mulVec, dotProduct, Finset.sum_mul, mul_assoc]
  simp_rw [hsub]
  rw [integral_sum_univ_sphere fun m' ↦ by
    have hcont : Continuous (fun ω : Sphere2 ↦ M m m' *
        (harmonicVecDeg ℓ (orthSphere O ω) m' * harmonicVecDeg ℓ (orthSphere O ω) m₀)) := by
      have hcO := continuous_orthSphere O; simp only [harmonicVecDeg_apply]; fun_prop
    exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)]
  have hterm (m' : HarmonicOrder ℓ) :
      (∫ ω : Sphere2, M m m' * (harmonicVecDeg ℓ (orthSphere O ω) m' *
          harmonicVecDeg ℓ (orthSphere O ω) m₀) ∂sphereSurfaceMeasure) =
        if m' = m₀ then M m m₀ else 0 := by
    rw [integral_const_mul,
      integral_orthSphere_eq O (fun η ↦ harmonicVecDeg ℓ η m' * harmonicVecDeg ℓ η m₀),
      integral_harmonicVecDeg_mul]
    split_ifs with hm' <;> [subst hm'; skip] <;> ring
  simp_rw [hterm]; simp

@[simp, grind =]
theorem harmonicRotBlock_one (ℓ : ℕ) : harmonicRotBlock ℓ 1 = 1 :=
  (eq_harmonicRotBlock_of_forall_harmonicVecDeg_eq ℓ 1 fun ω ↦ by simp).symm

/-- Contravariant multiplication law
$\mathbf{Z}_{O_1 O_2}^\ell = \mathbf{Z}_{O_2}^\ell \mathbf{Z}_{O_1}^\ell$. -/
theorem harmonicRotBlock_mul (ℓ : ℕ) (O₁ O₂ : Matrix.orthogonalGroup (Fin 3) ℝ) :
    harmonicRotBlock ℓ (O₁ * O₂) = harmonicRotBlock ℓ O₂ * harmonicRotBlock ℓ O₁ := by
  symm
  refine eq_harmonicRotBlock_of_forall_harmonicVecDeg_eq ℓ (O₁ * O₂) fun ω ↦ ?_
  rw [← Matrix.mulVec_mulVec, orthSphere_mul,
    ← harmonicVecDeg_eq_harmonicRotBlock_mulVec ℓ O₁ (orthSphere O₂ ω),
    ← harmonicVecDeg_eq_harmonicRotBlock_mulVec ℓ O₂ ω]

/-- Transpose-inverse symmetry $(\mathbf{Z}_O^\ell)^\top = \mathbf{Z}_{O^{-1}}^\ell$. -/
theorem harmonicRotBlock_transpose (ℓ : ℕ) (O : Matrix.orthogonalGroup (Fin 3) ℝ) :
    (harmonicRotBlock ℓ O)ᵀ = harmonicRotBlock ℓ O⁻¹ := by
  ext m m'
  rw [Matrix.transpose_apply, harmonicRotBlock_apply, harmonicRotBlock_apply,
    angularIntegral_apply, angularIntegral_apply,
    ← integral_orthSphere_eq O⁻¹
      (fun ω ↦ harmonicVecDeg ℓ ω m' * harmonicVecDeg ℓ (orthSphere O ω) m)]
  simp only [orthSphere_apply_inv, mul_comm]

theorem harmonicRotBlock_mul_transpose_self (ℓ : ℕ) (O : Matrix.orthogonalGroup (Fin 3) ℝ) :
    harmonicRotBlock ℓ O * (harmonicRotBlock ℓ O)ᵀ = 1 := by
  rw [harmonicRotBlock_transpose, ← harmonicRotBlock_mul, inv_mul_cancel, harmonicRotBlock_one]

theorem harmonicRotBlock_transpose_mul_self (ℓ : ℕ) (O : Matrix.orthogonalGroup (Fin 3) ℝ) :
    (harmonicRotBlock ℓ O)ᵀ * harmonicRotBlock ℓ O = 1 := by
  rw [harmonicRotBlock_transpose, ← harmonicRotBlock_mul, mul_inv_cancel, harmonicRotBlock_one]

/-- Orthogonality $\mathbf{Z}_O^\ell \in \mathrm{O}(2\ell + 1)$ (`\label{lem_rot_u}`). -/
theorem harmonicRotBlock_mem_orthogonalGroup (ℓ : ℕ) (O : Matrix.orthogonalGroup (Fin 3) ℝ) :
    harmonicRotBlock ℓ O ∈ Matrix.orthogonalGroup (HarmonicOrder ℓ) ℝ :=
  (Matrix.mem_orthogonalGroup_iff (HarmonicOrder ℓ) ℝ).mpr
    (harmonicRotBlock_mul_transpose_self ℓ O)

/-- Matrix inverse identity $\mathbf{Z}_{O^{-1}}^\ell = (\mathbf{Z}_O^\ell)^{-1}$. -/
theorem harmonicRotBlock_inv (ℓ : ℕ) (O : Matrix.orthogonalGroup (Fin 3) ℝ) :
    harmonicRotBlock ℓ O⁻¹ = (harmonicRotBlock ℓ O)⁻¹ :=
  (Matrix.inv_eq_right_inv (by
    rw [← harmonicRotBlock_transpose]; exact harmonicRotBlock_mul_transpose_self ℓ O)).symm

/-- Existential and uniqueness form of `\label{lem_rot_u}` for each degree $\ell$. -/
theorem lemma_rot_u_exists (ℓ : ℕ) (O : Matrix.orthogonalGroup (Fin 3) ℝ) :
    ∃! Z : Matrix (HarmonicOrder ℓ) (HarmonicOrder ℓ) ℝ,
      Z ∈ Matrix.orthogonalGroup (HarmonicOrder ℓ) ℝ ∧
        ∀ ω : Sphere2, harmonicVecDeg ℓ ω = Z *ᵥ harmonicVecDeg ℓ (orthSphere O ω) :=
  ⟨harmonicRotBlock ℓ O,
    ⟨harmonicRotBlock_mem_orthogonalGroup ℓ O, harmonicVecDeg_eq_harmonicRotBlock_mulVec ℓ O⟩,
    fun _ ⟨_, hZ⟩ ↦ eq_harmonicRotBlock_of_forall_harmonicVecDeg_eq ℓ O hZ⟩

/-- Blockwise evaluation of `harmonicRotMatrix N O *ᵥ u` at index $\langle \ell, m \rangle$. -/
theorem harmonicRotMatrix_mulVec_apply (N : ℕ) (O : Matrix.orthogonalGroup (Fin 3) ℝ)
    (u : HarmonicIndex N → ℝ) (ℓ : Fin (N + 1)) (m : HarmonicOrder ℓ.1) :
    (harmonicRotMatrix N O *ᵥ u) ⟨ℓ, m⟩ =
      (harmonicRotBlock ℓ.1 O *ᵥ fun m' ↦ u ⟨ℓ, m'⟩) m := by
  simp only [Matrix.mulVec, dotProduct]
  rw [Fintype.sum_sigma, Finset.sum_eq_single ℓ]
  · simp [harmonicRotMatrix_apply_same]
  · intro ℓ' _ hne
    exact Finset.sum_eq_zero fun m' _ ↦ by
      rw [harmonicRotMatrix_apply_of_ne N O (by simpa using hne.symm), zero_mul]
  · intro h; exact absurd (Finset.mem_univ ℓ) h

/-- Full degree-$\le N$ spherical-harmonic rotation identity
$\mathbf{r}(\bm{\Omega}) = \mathbf{Z}_O \mathbf{r}(O\bm{\Omega})$ (`\label{lem_rot_u}`). -/
theorem harmonicVec_eq_harmonicRotMatrix_mulVec (N : ℕ)
    (O : Matrix.orthogonalGroup (Fin 3) ℝ) (ω : Sphere2) :
    harmonicVec N ω = harmonicRotMatrix N O *ᵥ harmonicVec N (orthSphere O ω) := by
  ext ⟨ℓ, m⟩
  rw [harmonicRotMatrix_mulVec_apply, harmonicVec_apply, ← harmonicVecDeg_apply]
  have hfun : (fun m' : HarmonicOrder ℓ.1 ↦ harmonicVec N (orthSphere O ω) ⟨ℓ, m'⟩) =
      harmonicVecDeg ℓ.1 (orthSphere O ω) := by
    ext m'; rw [harmonicVec_apply, harmonicVecDeg_apply]
  rw [hfun]
  exact congrFun (harmonicVecDeg_eq_harmonicRotBlock_mulVec ℓ.1 O ω) m

@[simp, grind =]
theorem harmonicRotMatrix_one (N : ℕ) : harmonicRotMatrix N 1 = 1 := by
  rw [harmonicRotMatrix_def]
  simp_rw [harmonicRotBlock_one]
  exact Matrix.blockDiagonal'_one

/-- Contravariant group law $\mathbf{Z}_{O_1 O_2} = \mathbf{Z}_{O_2} \mathbf{Z}_{O_1}$. -/
theorem harmonicRotMatrix_mul (N : ℕ) (O₁ O₂ : Matrix.orthogonalGroup (Fin 3) ℝ) :
    harmonicRotMatrix N (O₁ * O₂) = harmonicRotMatrix N O₂ * harmonicRotMatrix N O₁ := by
  rw [harmonicRotMatrix_def, harmonicRotMatrix_def, harmonicRotMatrix_def,
    ← Matrix.blockDiagonal'_mul]
  congr 1
  ext ℓ i j
  exact congrFun (congrFun (harmonicRotBlock_mul ℓ.1 O₁ O₂) i) j

/-- Transpose-inverse symmetry $\mathbf{Z}_O^\top = \mathbf{Z}_{O^{-1}}$. -/
theorem harmonicRotMatrix_transpose (N : ℕ) (O : Matrix.orthogonalGroup (Fin 3) ℝ) :
    (harmonicRotMatrix N O)ᵀ = harmonicRotMatrix N O⁻¹ := by
  ext ⟨iℓ, im⟩ ⟨jℓ, jm⟩
  by_cases h : iℓ = jℓ
  · subst h
    simp only [Matrix.transpose_apply, harmonicRotMatrix_apply_same]
    exact congrFun (congrFun (harmonicRotBlock_transpose iℓ.1 O) im) jm
  · rw [Matrix.transpose_apply,
      harmonicRotMatrix_apply_of_ne N O (show jℓ ≠ iℓ from Ne.symm h),
      harmonicRotMatrix_apply_of_ne N O⁻¹ h]

theorem harmonicRotMatrix_mul_transpose_self (N : ℕ) (O : Matrix.orthogonalGroup (Fin 3) ℝ) :
    harmonicRotMatrix N O * (harmonicRotMatrix N O)ᵀ = 1 := by
  rw [harmonicRotMatrix_transpose, ← harmonicRotMatrix_mul, inv_mul_cancel, harmonicRotMatrix_one]

theorem harmonicRotMatrix_transpose_mul_self (N : ℕ) (O : Matrix.orthogonalGroup (Fin 3) ℝ) :
    (harmonicRotMatrix N O)ᵀ * harmonicRotMatrix N O = 1 := by
  rw [harmonicRotMatrix_transpose, ← harmonicRotMatrix_mul, mul_inv_cancel, harmonicRotMatrix_one]

/-- Orthogonality $\mathbf{Z}_O \in \mathrm{O}((N + 1)^2)$ (`\label{lem_rot_u}`). -/
theorem harmonicRotMatrix_mem_orthogonalGroup (N : ℕ) (O : Matrix.orthogonalGroup (Fin 3) ℝ) :
    harmonicRotMatrix N O ∈ Matrix.orthogonalGroup (HarmonicIndex N) ℝ :=
  (Matrix.mem_orthogonalGroup_iff (HarmonicIndex N) ℝ).mpr
    (harmonicRotMatrix_mul_transpose_self N O)

/-- Matrix inverse identity $\mathbf{Z}_{O^{-1}} = \mathbf{Z}_O^{-1}$. -/
theorem harmonicRotMatrix_inv (N : ℕ) (O : Matrix.orthogonalGroup (Fin 3) ℝ) :
    harmonicRotMatrix N O⁻¹ = (harmonicRotMatrix N O)⁻¹ :=
  (Matrix.inv_eq_right_inv (by
    rw [← harmonicRotMatrix_transpose]; exact harmonicRotMatrix_mul_transpose_self N O)).symm

private lemma integrable_harmonicVec_mul {φ : Sphere2 → ℝ}
    (hφ : Integrable φ sphereSurfaceMeasure) (N : ℕ) (j : HarmonicIndex N) :
    Integrable (fun η : Sphere2 ↦ harmonicVec N η j * φ η) sphereSurfaceMeasure := by
  have hc : Continuous (fun η : Sphere2 ↦ harmonicVec N η j) := by
    simp only [harmonicVec_apply]; fun_prop
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
  exact hφ.bdd_mul hc.aestronglyMeasurable (ae_of_all _ fun η ↦ hC η (Set.mem_univ η))

/-- General kinetic phase-space moment rotation formula
$\langle \mathbf{r}\, (\mathcal{R}_O f)(\bm{x}, \cdot) \rangle =
\mathbf{Z}_O \langle \mathbf{r}\, f(O\bm{x}, \cdot) \rangle$ (`\label{eq:rot_operator}`). -/
theorem momentVec_rotPhaseSpace (N : ℕ) (O : Matrix.orthogonalGroup (Fin 3) ℝ)
    (f : Space3 → Sphere2 → ℝ) (x : Space3)
    (hf : Integrable (f (orthAct O x)) sphereSurfaceMeasure) :
    momentVec N (rotPhaseSpace O f x) =
      harmonicRotMatrix N O *ᵥ momentVec N (f (orthAct O x)) := by
  ext idx
  rw [momentVec_apply, angularIntegral_apply]
  have hsub (ω : Sphere2) : harmonicVec N ω idx * rotPhaseSpace O f x ω =
      ∑ j : HarmonicIndex N, harmonicRotMatrix N O idx j *
        (harmonicVec N (orthSphere O ω) j * f (orthAct O x) (orthSphere O ω)) := by
    rw [congrFun (harmonicVec_eq_harmonicRotMatrix_mulVec N O ω) idx, rotPhaseSpace_apply]
    simp only [Matrix.mulVec, dotProduct, Finset.sum_mul, mul_assoc]
  simp_rw [hsub]
  rw [integral_sum_univ_sphere fun j ↦
    ((integrable_orthSphere_iff O
      (fun η ↦ harmonicVec N η j * f (orthAct O x) η)).mpr
        (integrable_harmonicVec_mul hf N j)).const_mul _]
  simp only [Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [integral_const_mul,
    integral_orthSphere_eq O (fun η ↦ harmonicVec N η j * f (orthAct O x) η),
    ← angularIntegral_apply, ← momentVec_apply]

/-- Moment rotation operator representation
$(\mathcal{W}_O \mathbf{v})(\bm{x}) = \mathbf{Z}_O \mathbf{v}(O\bm{x})$
(`\label{lem_rot_u}`, `\label{eq:rot_operator}`). -/
theorem momentRotOp_eq_harmonicRotMatrix_mulVec (N : ℕ) (O : Matrix.orthogonalGroup (Fin 3) ℝ)
    (v : Space3 → (HarmonicIndex N → ℝ)) (x : Space3) :
    momentRotOp N O v x = harmonicRotMatrix N O *ᵥ v (orthAct O x) := by
  rw [momentRotOp_def]
  have hint : Integrable (pnExpansion N (v (orthAct O x))) sphereSurfaceMeasure := by
    have hc : Continuous (pnExpansion N (v (orthAct O x))) := by
      have hfun : pnExpansion N (v (orthAct O x)) = fun ω ↦
          ∑ idx : HarmonicIndex N,
            v (orthAct O x) idx * realSphereHarmonic idx.1.1 idx.2.1 ω := by
        ext ω; simp [pnExpansion_apply, harmonicVec_apply]
      rw [hfun]; fun_prop
    exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [momentVec_rotPhaseSpace N O (fun y ω ↦ pnExpansion N (v y) ω) x hint,
    momentVec_pnExpansion]

/-- Representative-independence of $\mathcal{W}_O$ (`\label{eq:W_O}`): for any phase-space field
$f : \mathbb{R}^3 \times \mathbb{S}^2 \to \mathbb{R}$ and moment field $\mathbf{v}$ satisfying
$\langle \mathbf{r}\, f(O\bm{x}, \cdot) \rangle = \mathbf{v}(O\bm{x})$, the rotated moments
$\langle \mathbf{r}\, (\mathcal{R}_O f)(\bm{x}, \cdot) \rangle$ equal
$(\mathcal{W}_O \mathbf{v})(\bm{x})$ independently of higher-degree angular modes of $f$. -/
theorem momentVec_rotPhaseSpace_eq_momentRotOp (N : ℕ)
    (O : Matrix.orthogonalGroup (Fin 3) ℝ) (f : Space3 → Sphere2 → ℝ)
    (v : Space3 → (HarmonicIndex N → ℝ)) (x : Space3)
    (hf : Integrable (f (orthAct O x)) sphereSurfaceMeasure)
    (hv : momentVec N (f (orthAct O x)) = v (orthAct O x)) :
    momentVec N (rotPhaseSpace O f x) = momentRotOp N O v x := by
  rw [momentVec_rotPhaseSpace N O f x hf, hv, ← momentRotOp_eq_harmonicRotMatrix_mulVec]

/-- Time-dependent moment rotation operator representation
$(\mathcal{W}_O \mathbf{u})(\bm{x}, t) = \mathbf{Z}_O \mathbf{u}(O\bm{x}, t)$. -/
theorem momentRotOpTime_eq_harmonicRotMatrix_mulVec (N : ℕ) (O : Matrix.orthogonalGroup (Fin 3) ℝ)
    (u : Space3 → ℝ → (HarmonicIndex N → ℝ)) (x : Space3) (t : ℝ) :
    momentRotOpTime N O u x t = harmonicRotMatrix N O *ᵥ u (orthAct O x) t := by
  rw [momentRotOpTime_apply, momentRotOp_eq_harmonicRotMatrix_mulVec]

@[simp, grind =]
theorem momentRotOp_one (N : ℕ) (v : Space3 → (HarmonicIndex N → ℝ)) :
    momentRotOp N 1 v = v := by
  ext x idx
  rw [momentRotOp_eq_harmonicRotMatrix_mulVec, harmonicRotMatrix_one, orthAct_one,
    Matrix.one_mulVec]

theorem momentRotOp_mul (N : ℕ) (O₁ O₂ : Matrix.orthogonalGroup (Fin 3) ℝ)
    (v : Space3 → (HarmonicIndex N → ℝ)) :
    momentRotOp N (O₁ * O₂) v = momentRotOp N O₂ (momentRotOp N O₁ v) := by
  ext x idx
  rw [momentRotOp_eq_harmonicRotMatrix_mulVec, momentRotOp_eq_harmonicRotMatrix_mulVec,
    momentRotOp_eq_harmonicRotMatrix_mulVec, harmonicRotMatrix_mul, orthAct_mul,
    Matrix.mulVec_mulVec]

@[simp, grind =]
theorem momentRotOp_inv_comp (N : ℕ) (O : Matrix.orthogonalGroup (Fin 3) ℝ)
    (v : Space3 → (HarmonicIndex N → ℝ)) :
    momentRotOp N O⁻¹ (momentRotOp N O v) = v := by
  rw [← momentRotOp_mul, mul_inv_cancel, momentRotOp_one]

@[simp, grind =]
theorem momentRotOp_comp_inv (N : ℕ) (O : Matrix.orthogonalGroup (Fin 3) ℝ)
    (v : Space3 → (HarmonicIndex N → ℝ)) :
    momentRotOp N O (momentRotOp N O⁻¹ v) = v := by
  rw [← momentRotOp_mul, inv_mul_cancel, momentRotOp_one]

@[simp, grind =]
theorem momentRotOpTime_inv_comp (N : ℕ) (O : Matrix.orthogonalGroup (Fin 3) ℝ)
    (u : Space3 → ℝ → (HarmonicIndex N → ℝ)) :
    momentRotOpTime N O⁻¹ (momentRotOpTime N O u) = u := by
  ext x t idx
  have hfun : (fun y ↦ momentRotOpTime N O u y t) = momentRotOp N O (fun y ↦ u y t) :=
    funext fun y ↦ momentRotOpTime_apply N O u y t
  rw [momentRotOpTime_apply, hfun, momentRotOp_inv_comp]

end Papers.arxiv_2510_05452
