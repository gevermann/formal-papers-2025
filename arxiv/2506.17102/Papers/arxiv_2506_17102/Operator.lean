module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Makin, "On a necessary condition
   of convergence of spectral expansions corresponding to the Dirac operators",
   arXiv:2506.17102, https://arxiv.org/abs/2506.17102v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
public import Mathlib.MeasureTheory.Function.L2Space

import PaperLib.Analysis.ODE.Caratheodory
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Maximal Dirac Operator, Formal Adjoint, and Generalized Root Functions on $(0, \pi)$

This module formalizes Section 1 and the operator-theoretic setup of Section 2 of Alexander Makin,
*"On a necessary condition of convergence of spectral expansions corresponding to the Dirac
operators"* (`arXiv:2506.17102v1`):

* The Hilbert space $\mathbb{H} = L_2(0, \pi) \oplus L_2(0, \pi)$ (`DiracHilbert`) with inner
  product $\langle \mathbf{f}, \mathbf{g} \rangle = \int_0^\pi (f_1 \bar{g}_1 + f_2 \bar{g}_2)\,dx$
  (`diracInner`), linear in the first argument and conjugate-linear in the second, and the
  conjugate-swap involution $\mathbf{y} \mapsto (\overline{y_2}, \overline{y_1})$
  (`conjSwapHilbert`).
* The Sobolev space $W_1^1[0, \pi]$ (`MemW11`), canonical continuous representatives (`acRep`),
  endpoint traces (`traceZero`, `tracePi`), and the $W_1^1[0, \pi]$ norm (`w11Norm`).
* The $2 \times 2$ Dirac system (1), $B \mathbf{y}' + V \mathbf{y} = \lambda \mathbf{y}$ with
  $B = \mathrm{diag}(-i, i)$ and $V = \begin{pmatrix} 0 & P \\ Q & 0 \end{pmatrix}$
  (`IsDiracACSolution`), and the formally adjoint system ($1^*$),
  $B \mathbf{z}' + V^* \mathbf{z} = \bar{\lambda} \mathbf{z}$ (`IsAdjointDiracACSolution`), with
  Volterra integral equivalence, Wronskian constancy, fundamental-solution spanning, and
  conjugate-swap symmetry.
* The maximal unbounded Dirac operator $\mathbb{L}$ (`diracMaximalOp`), its formal adjoint
  $\mathbb{L}^*$ (`diracFormalAdjointOp`), and Lagrange's identity (`dirac_lagrange_identity`).
* Generalized eigenfunctions (`IsEigenfunction`), associated functions (`IsAssociatedFunction`), and
  root functions (`IsRootFunction`), with Jordan-chain linear independence and eigenvalue uniqueness
  for associated root functions.

## Main declarations

* `diracMeasure`, `L2Dirac`, `DiracHilbert`, `diracInner`: Lebesgue measure on $(0, \pi)$,
  $L_2(0, \pi)$, $\mathbb{H}$, and sesquilinear inner product.
* `ofContinuousOn1`, `ofContinuousOn`, `conjSwapL2`, `conjSwapHilbert`: continuous-function
  embeddings and conjugate-swap involution.
* `w11Norm`, `MemW11`, `acRep`, `traceZero`, `tracePi`: $W_1^1[0, \pi]$ norm, membership, canonical
  continuous representative, and endpoint traces.
* `diracDiffExpr`, `IsDiracACSolution`, `IsAdjointDiracACSolution`,
  `isDiracACSolution_iff_integral`, `IsDiracACSolution.wronskian_eq_const`,
  `IsDiracACSolution.exists_linear_comb_of_wronskian_ne_zero`: Dirac differential system and
  Wronskian spanning.
* `InDiracDomain`, `diracDomainSubmodule`, `diracMaximalOp`, `diracFormalAdjointOp`,
  `dirac_lagrange_identity`: maximal Dirac operator, formal adjoint, and Lagrange's identity.
* `IsDiracSolution`, `IsAdjointDiracSolution`, `IsEigenfunction`,
  `IsAssociatedFunctionOfOrder`, `IsAssociatedFunction`, `IsRootFunction`,
  `jordanChain_coeffs_eq_zero`, `IsAssociatedFunction.not_isEigenfunction`,
  `IsRootFunction.exists_isAssociatedFunction_iff`: operator solutions, root functions, and
  Jordan-chain structure theorems.

## Source correspondence

* `Makin_arXiv-25.tex`, Section 1 (lines 112–149): Dirac system
  `(1)`, Hilbert space $\mathbb{H} = L_2(0, \pi) \oplus L_2(0, \pi)$ and inner product, maximal
  operator $\mathbb{L}$ on $D(\mathbb{L}) \subset W_1^1[0, \pi] \oplus W_1^1[0, \pi]$, and
  generalized eigenfunctions, associated functions, and root functions.
* `Makin_arXiv-25.tex`, Section 2 (lines 159–178): formally adjoint
  operator $\mathbb{L}^* = B \mathbf{y}' + V^* \mathbf{y}$ and adjoint Dirac system `(1^*)`.

## Formalization Notes

None.
-/

@[expose] public noncomputable section

open Filter Function MeasureTheory Set
open scoped ComplexConjugate ENNReal InnerProductSpace NNReal Topology

namespace Papers.arxiv_2506_17102

/-! ### Measure and $L^1 / L^2$ spaces on $(0, \pi)$ -/

/-- Lebesgue measure restricted to the open interval $(0, \pi)$. -/
abbrev diracMeasure : Measure ℝ := volume.restrict (Ioo 0 Real.pi)

/-- Equality of `diracMeasure` with Lebesgue measure restricted to $[0, \pi]$. -/
theorem diracMeasure_eq_restrict_Icc : diracMeasure = volume.restrict (Icc 0 Real.pi) :=
  Measure.restrict_congr_set Ioo_ae_eq_Icc

/-- Equality of `diracMeasure` with Lebesgue measure restricted to $(0, \pi]$. -/
theorem diracMeasure_eq_restrict_Ioc : diracMeasure = volume.restrict (Ioc 0 Real.pi) :=
  Measure.restrict_congr_set Ioo_ae_eq_Ioc

private instance instIsFiniteMeasureDiracMeasure : IsFiniteMeasure diracMeasure :=
  ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩

private lemma integrableOn_Ioo_iff_Icc {E : Type*} [NormedAddCommGroup E] {f : ℝ → E} :
    IntegrableOn f (Ioo 0 Real.pi) ↔ IntegrableOn f (Icc 0 Real.pi) := by
  simp only [IntegrableOn, diracMeasure_eq_restrict_Icc]

private lemma integrableOn_Ioo_iff_intervalIntegrable {E : Type*} [NormedAddCommGroup E]
    {f : ℝ → E} : IntegrableOn f (Ioo 0 Real.pi) ↔ IntervalIntegrable f volume 0 Real.pi := by
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le Real.pi_pos.le, integrableOn_Ioo_iff_Icc]

private lemma ae_mem_Icc_diracMeasure : ∀ᵐ x ∂diracMeasure, x ∈ Icc 0 Real.pi :=
  (ae_restrict_mem measurableSet_Ioo).mono fun _ hx ↦ Ioo_subset_Icc_self hx

/-- Converting a Bochner integral over `diracMeasure` into an interval integral over $0..\pi$. -/
theorem integral_diracMeasure_eq_intervalIntegral {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (f : ℝ → E) : ∫ x, f x ∂diracMeasure = ∫ x in (0 : ℝ)..Real.pi, f x := by
  rw [intervalIntegral.integral_of_le Real.pi_pos.le, diracMeasure_eq_restrict_Ioc]

/-- Continuous functions on $[0, \pi]$ agreeing a.e. on $(0, \pi)$ agree on all of $[0, \pi]$. -/
theorem eqOn_Icc_of_ae_diracMeasure {E : Type*} [TopologicalSpace E] [T2Space E] {u v : ℝ → E}
    (hu : ContinuousOn u (Icc 0 Real.pi)) (hv : ContinuousOn v (Icc 0 Real.pi))
    (hae : u =ᵐ[diracMeasure] v) : EqOn u v (Icc 0 Real.pi) :=
  Measure.eqOn_Icc_of_ae_eq Real.pi_pos.ne (μ := volume) (diracMeasure_eq_restrict_Icc ▸ hae) hu hv

/-- Scalar component space $L_2(0, \pi)$ of complex-valued square-integrable functions. -/
abbrev L2Dirac : Type := Lp ℂ 2 diracMeasure

/-- The Hilbert space $\mathbb{H} = L_2(0, \pi) \oplus L_2(0, \pi)$ of two-component vector
functions $\mathbf{y} = \mathrm{col}(y_1, y_2)$ on $(0, \pi)$. -/
abbrev DiracHilbert : Type := PiLp 2 (fun _ : Fin 2 ↦ L2Dirac)

/-- The sesquilinear inner product $\langle \mathbf{f}, \mathbf{g} \rangle =
\int_0^\pi (f_1(x)\overline{g_1(x)} + f_2(x)\overline{g_2(x)})\,dx$ on $\mathbb{H}$, linear in the
first argument and conjugate-linear in the second. -/
def diracInner (f g : DiracHilbert) : ℂ := ⟪g, f⟫_ℂ

theorem diracInner_def (f g : DiracHilbert) : diracInner f g = ⟪g, f⟫_ℂ := rfl

@[simp] theorem diracInner_zero_left (g : DiracHilbert) : diracInner 0 g = 0 := inner_zero_right g
@[simp] theorem diracInner_zero_right (f : DiracHilbert) : diracInner f 0 = 0 := inner_zero_left f
@[simp] theorem diracInner_add_left (f₁ f₂ g : DiracHilbert) :
    diracInner (f₁ + f₂) g = diracInner f₁ g + diracInner f₂ g := inner_add_right g f₁ f₂
@[simp] theorem diracInner_add_right (f g₁ g₂ : DiracHilbert) :
    diracInner f (g₁ + g₂) = diracInner f g₁ + diracInner f g₂ := inner_add_left g₁ g₂ f
@[simp] theorem diracInner_sub_left (f₁ f₂ g : DiracHilbert) :
    diracInner (f₁ - f₂) g = diracInner f₁ g - diracInner f₂ g := inner_sub_right g f₁ f₂
@[simp] theorem diracInner_sub_right (f g₁ g₂ : DiracHilbert) :
    diracInner f (g₁ - g₂) = diracInner f g₁ - diracInner f g₂ := inner_sub_left g₁ g₂ f
@[simp] theorem diracInner_neg_left (f g : DiracHilbert) :
    diracInner (-f) g = -diracInner f g := inner_neg_right g f
@[simp] theorem diracInner_neg_right (f g : DiracHilbert) :
    diracInner f (-g) = -diracInner f g := inner_neg_left g f
@[simp] theorem diracInner_smul_left (c : ℂ) (f g : DiracHilbert) :
    diracInner (c • f) g = c * diracInner f g := inner_smul_right g f c
@[simp] theorem diracInner_smul_right (c : ℂ) (f g : DiracHilbert) :
    diracInner f (c • g) = star c * diracInner f g := inner_smul_left g f c
@[simp] theorem star_diracInner (f g : DiracHilbert) :
    star (diracInner f g) = diracInner g f := inner_conj_symm f g

/-- Linearity of `diracInner` over finite sums in the first argument. -/
theorem diracInner_sum_left {ι : Type*} (s : Finset ι) (f : ι → DiracHilbert) (g : DiracHilbert) :
    diracInner (∑ i ∈ s, f i) g = ∑ i ∈ s, diracInner (f i) g := inner_sum s f g

/-- The inner product of a vector in `DiracHilbert` with itself equals its squared norm in `ℂ`. -/
theorem diracInner_self_eq_norm_sq (f : DiracHilbert) :
    diracInner f f = (‖f‖ : ℂ) ^ 2 := inner_self_eq_norm_sq_to_K f

/-- Cauchy–Schwarz inequality for `diracInner`. -/
theorem norm_diracInner_le (f g : DiracHilbert) : ‖diracInner f g‖ ≤ ‖f‖ * ‖g‖ := by
  rw [diracInner, mul_comm]; exact norm_inner_le_norm g f

/-- Continuity of `diracInner` in its first argument. -/
theorem continuous_diracInner_left (g : DiracHilbert) : Continuous (fun f ↦ diracInner f g) :=
  continuous_const.inner continuous_id

/-- Continuity of `diracInner` in its second argument. -/
theorem continuous_diracInner_right (f : DiracHilbert) : Continuous (fun g ↦ diracInner f g) :=
  continuous_id.inner continuous_const

private lemma intervalIntegrable_diracInner_integrand (f g : DiracHilbert) :
    IntervalIntegrable
      (fun x ↦ (f.ofLp 0 : ℝ → ℂ) x * star ((g.ofLp 0 : ℝ → ℂ) x) +
        (f.ofLp 1 : ℝ → ℂ) x * star ((g.ofLp 1 : ℝ → ℂ) x)) volume 0 Real.pi := by
  have h (i : Fin 2) : IntegrableOn (fun x ↦ (f.ofLp i : ℝ → ℂ) x * star ((g.ofLp i : ℝ → ℂ) x))
      (Ioo 0 Real.pi) :=
    (L2.integrable_inner (𝕜 := ℂ) (g.ofLp i) (f.ofLp i)).congr
      (Eventually.of_forall fun _ ↦ by simp)
  exact (integrableOn_Ioo_iff_intervalIntegrable.mp (h 0)).add
    (integrableOn_Ioo_iff_intervalIntegrable.mp (h 1))

/-- Explicit integral formula for `diracInner` on $\mathbb{H} = L_2(0, \pi) \oplus L_2(0, \pi)$. -/
theorem diracInner_eq_integral (f g : DiracHilbert) :
    diracInner f g = ∫ x in (0 : ℝ)..Real.pi,
      ((f.ofLp 0 : ℝ → ℂ) x * star ((g.ofLp 0 : ℝ → ℂ) x) +
        (f.ofLp 1 : ℝ → ℂ) x * star ((g.ofLp 1 : ℝ → ℂ) x)) := by
  rw [diracInner, PiLp.inner_apply, Fin.sum_univ_two, L2.inner_def, L2.inner_def,
    ← integral_add (L2.integrable_inner (𝕜 := ℂ) (g.ofLp 0) (f.ofLp 0))
      (L2.integrable_inner (𝕜 := ℂ) (g.ofLp 1) (f.ofLp 1)),
    integral_diracMeasure_eq_intervalIntegral]
  exact intervalIntegral.integral_congr_ae (Eventually.of_forall fun _ _ ↦ by simp)

/-- Decomposition of the squared norm on `DiracHilbert` into its two $L_2(0, \pi)$ components. -/
theorem norm_sq_eq_add_norm_sq (f : DiracHilbert) : ‖f‖ ^ 2 = ‖f.ofLp 0‖ ^ 2 + ‖f.ofLp 1‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]

/-- Integral representation of the squared $L_2(0, \pi)$ component norm. -/
theorem norm_sq_l2Dirac_eq_integral (f : L2Dirac) :
    ‖f‖ ^ 2 = ∫ x in (0 : ℝ)..Real.pi, ‖(f : ℝ → ℂ) x‖ ^ 2 := by
  have hre := (RCLike.ext_iff.mp (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) f)).1
  rw [L2.inner_def, integral_diracMeasure_eq_intervalIntegral] at hre
  have hint : IntervalIntegrable (fun x ↦ ⟪(f : ℝ → ℂ) x, (f : ℝ → ℂ) x⟫_ℂ) volume 0 Real.pi :=
    integrableOn_Ioo_iff_intervalIntegrable.mp (L2.integrable_inner (𝕜 := ℂ) f f)
  have hre_int : RCLike.re (∫ x in (0 : ℝ)..Real.pi, ⟪(f : ℝ → ℂ) x, (f : ℝ → ℂ) x⟫_ℂ) =
      ∫ x in (0 : ℝ)..Real.pi, RCLike.re ⟪(f : ℝ → ℂ) x, (f : ℝ → ℂ) x⟫_ℂ :=
    ((RCLike.reCLM (K := ℂ)).intervalIntegral_comp_comm hint).symm
  rw [hre_int] at hre
  simpa [inner_self_eq_norm_sq, ← Complex.ofReal_pow] using hre.symm

/-- Each component norm is bounded by the `DiracHilbert` norm. -/
theorem norm_ofLp_le (f : DiracHilbert) (i : Fin 2) : ‖f.ofLp i‖ ≤ ‖f‖ := by
  have hsq : ‖f.ofLp i‖ ^ 2 ≤ ‖f‖ ^ 2 := by
    rw [norm_sq_eq_add_norm_sq]
    fin_cases i <;> dsimp <;> nlinarith [sq_nonneg ‖f.ofLp 0‖, sq_nonneg ‖f.ofLp 1‖]
  nlinarith [norm_nonneg (f.ofLp i), norm_nonneg f]

/-- Triangle bound `‖f‖ ≤ ‖f₀‖ + ‖f₁‖` on `DiracHilbert`. -/
theorem norm_le_add_norm_ofLp (f : DiracHilbert) : ‖f‖ ≤ ‖f.ofLp 0‖ + ‖f.ofLp 1‖ := by
  have hsq : ‖f‖ ^ 2 ≤ (‖f.ofLp 0‖ + ‖f.ofLp 1‖) ^ 2 := by
    rw [norm_sq_eq_add_norm_sq]; nlinarith [norm_nonneg (f.ofLp 0), norm_nonneg (f.ofLp 1)]
  nlinarith [norm_nonneg f, norm_nonneg (f.ofLp 0), norm_nonneg (f.ofLp 1)]

/-- Cauchy–Schwarz lower bound `(‖f₀‖ + ‖f₁‖) / √2 ≤ ‖f‖` on `DiracHilbert`. -/
theorem add_norm_ofLp_div_sqrt_two_le (f : DiracHilbert) :
    (‖f.ofLp 0‖ + ‖f.ofLp 1‖) / Real.sqrt 2 ≤ ‖f‖ := by
  rw [div_le_iff₀ (Real.sqrt_pos.mpr two_pos)]
  have hsq : (‖f.ofLp 0‖ + ‖f.ofLp 1‖) ^ 2 ≤ (‖f‖ * Real.sqrt 2) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt two_pos.le, norm_sq_eq_add_norm_sq]
    nlinarith [sq_nonneg (‖f.ofLp 0‖ - ‖f.ofLp 1‖)]
  have hnn : 0 ≤ ‖f‖ * Real.sqrt 2 := mul_nonneg (norm_nonneg f) (Real.sqrt_nonneg 2)
  nlinarith [norm_nonneg (f.ofLp 0), norm_nonneg (f.ofLp 1)]

/-! ### Embedding continuous functions on $[0, \pi]$ and conjugate-swap involution -/

/-- Every function continuous on $[0, \pi]$ belongs to `MemLp · 2 diracMeasure`. -/
theorem memLp_two_of_continuousOn {u : ℝ → ℂ} (hu : ContinuousOn u (Icc 0 Real.pi)) :
    MemLp u 2 diracMeasure := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hu
  refine MemLp.of_bound ?_ C (ae_mem_Icc_diracMeasure.mono hC)
  rw [diracMeasure_eq_restrict_Icc]; exact hu.aestronglyMeasurable measurableSet_Icc

/-- Embedding a continuous scalar function on $[0, \pi]$ into $L_2(0, \pi)$. -/
def ofContinuousOn1 (u : ℝ → ℂ) (hu : ContinuousOn u (Icc 0 Real.pi)) : L2Dirac :=
  (memLp_two_of_continuousOn hu).toLp u
theorem ofContinuousOn1_def (u : ℝ → ℂ) (hu : ContinuousOn u (Icc 0 Real.pi)) :
    ofContinuousOn1 u hu = (memLp_two_of_continuousOn hu).toLp u := rfl

/-- Embedding a pair of continuous functions on $[0, \pi]$ into $\mathbb{H}$. -/
def ofContinuousOn (u : Fin 2 → ℝ → ℂ) (hu : ∀ i, ContinuousOn (u i) (Icc 0 Real.pi)) :
    DiracHilbert := WithLp.toLp 2 (fun i ↦ ofContinuousOn1 (u i) (hu i))
theorem ofContinuousOn_def (u : Fin 2 → ℝ → ℂ) (hu : ∀ i, ContinuousOn (u i) (Icc 0 Real.pi)) :
    ofContinuousOn u hu = WithLp.toLp 2 (fun i ↦ ofContinuousOn1 (u i) (hu i)) := rfl

/-- Almost-everywhere agreement of `ofContinuousOn1 u hu` with `u` on $(0, \pi)$. -/
theorem coeFn_ofContinuousOn1 (u : ℝ → ℂ) (hu : ContinuousOn u (Icc 0 Real.pi)) :
    (ofContinuousOn1 u hu : ℝ → ℂ) =ᵐ[diracMeasure] u := (memLp_two_of_continuousOn hu).coeFn_toLp

/-- Almost-everywhere agreement of the $i$-th component of `ofContinuousOn u hu` with `u i`. -/
theorem coeFn_ofContinuousOn (u : Fin 2 → ℝ → ℂ)
    (hu : ∀ i, ContinuousOn (u i) (Icc 0 Real.pi)) (i : Fin 2) :
    ((ofContinuousOn u hu).ofLp i : ℝ → ℂ) =ᵐ[diracMeasure] u i :=
  coeFn_ofContinuousOn1 (u i) (hu i)

@[simp] theorem ofContinuousOn_ofLp (u : Fin 2 → ℝ → ℂ)
    (hu : ∀ i, ContinuousOn (u i) (Icc 0 Real.pi)) (i : Fin 2) :
    (ofContinuousOn u hu).ofLp i = ofContinuousOn1 (u i) (hu i) := rfl

/-- Additivity of `ofContinuousOn` on pairs of continuous functions on $[0, \pi]$. -/
theorem ofContinuousOn_add {u v : Fin 2 → ℝ → ℂ} (hu : ∀ i, ContinuousOn (u i) (Icc 0 Real.pi))
    (hv : ∀ i, ContinuousOn (v i) (Icc 0 Real.pi)) :
    ofContinuousOn (fun i x ↦ u i x + v i x) (fun i ↦ (hu i).add (hv i)) =
      ofContinuousOn u hu + ofContinuousOn v hv := by
  ext i : 1
  exact MemLp.toLp_add (memLp_two_of_continuousOn (hu i)) (memLp_two_of_continuousOn (hv i))

/-- Scalar-multiplication compatibility of `ofContinuousOn`. -/
theorem ofContinuousOn_smul (c : ℂ) {u : Fin 2 → ℝ → ℂ}
    (hu : ∀ i, ContinuousOn (u i) (Icc 0 Real.pi)) :
    ofContinuousOn (fun i x ↦ c * u i x) (fun i ↦ continuousOn_const.mul (hu i)) =
      c • ofContinuousOn u hu := by
  ext i : 1; exact MemLp.toLp_const_smul c (memLp_two_of_continuousOn (hu i))

/-- Congruence of `ofContinuousOn` for functions agreeing everywhere on $[0, \pi]$. -/
theorem ofContinuousOn_congr {u v : Fin 2 → ℝ → ℂ} (hu : ∀ i, ContinuousOn (u i) (Icc 0 Real.pi))
    (hv : ∀ i, ContinuousOn (v i) (Icc 0 Real.pi)) (h : ∀ i, EqOn (u i) (v i) (Icc 0 Real.pi)) :
    ofContinuousOn u hu = ofContinuousOn v hv := by
  ext i : 1
  exact MemLp.toLp_congr (memLp_two_of_continuousOn (hu i)) (memLp_two_of_continuousOn (hv i))
    (ae_mem_Icc_diracMeasure.mono fun x hx ↦ h i hx)

/-- Characterization of when `ofContinuousOn u hu` vanishes in `DiracHilbert`. -/
theorem ofContinuousOn_eq_zero_iff {u : Fin 2 → ℝ → ℂ}
    (hu : ∀ i, ContinuousOn (u i) (Icc 0 Real.pi)) :
    ofContinuousOn u hu = 0 ↔ ∀ i, ∀ x ∈ Icc 0 Real.pi, u i x = 0 := by
  constructor
  · intro h0 i x hx
    have hi : ofContinuousOn1 (u i) (hu i) = 0 := by
      simpa using congrArg (fun w : DiracHilbert ↦ w.ofLp i) h0
    have hae : u i =ᵐ[diracMeasure] (0 : ℝ → ℂ) :=
      (coeFn_ofContinuousOn1 (u i) (hu i)).symm.trans (hi ▸ Lp.coeFn_zero ℂ 2 diracMeasure)
    exact eqOn_Icc_of_ae_diracMeasure (hu i) continuousOn_const hae hx
  · intro h0
    have hzero : ofContinuousOn (fun _ _ ↦ 0) (fun _ ↦ continuousOn_const) = 0 := by
      ext i : 1
      exact Lp.ext_iff.mpr ((coeFn_ofContinuousOn1 (fun _ ↦ 0) continuousOn_const).trans
        (Lp.coeFn_zero ℂ 2 diracMeasure).symm)
    rw [← hzero]
    exact ofContinuousOn_congr hu (fun _ ↦ continuousOn_const) fun i x hx ↦ h0 i x hx

/-- Squared $L_2(0, \pi)$ norm of `ofContinuousOn1 u hu` as an interval integral. -/
theorem norm_ofContinuousOn1_sq (u : ℝ → ℂ) (hu : ContinuousOn u (Icc 0 Real.pi)) :
    ‖ofContinuousOn1 u hu‖ ^ 2 = ∫ x in (0 : ℝ)..Real.pi, ‖u x‖ ^ 2 := by
  rw [norm_sq_l2Dirac_eq_integral, ← integral_diracMeasure_eq_intervalIntegral,
    ← integral_diracMeasure_eq_intervalIntegral]
  exact integral_congr_ae ((coeFn_ofContinuousOn1 u hu).mono fun _ hx ↦ by simp [hx])

/-- Squared `DiracHilbert` norm of `ofContinuousOn u hu` as a sum of interval integrals. -/
theorem norm_ofContinuousOn_sq (u : Fin 2 → ℝ → ℂ) (hu : ∀ i, ContinuousOn (u i) (Icc 0 Real.pi)) :
    ‖ofContinuousOn u hu‖ ^ 2 =
      (∫ x in (0 : ℝ)..Real.pi, ‖u 0 x‖ ^ 2) + ∫ x in (0 : ℝ)..Real.pi, ‖u 1 x‖ ^ 2 := by
  rw [norm_sq_eq_add_norm_sq, ofContinuousOn_ofLp, ofContinuousOn_ofLp,
    norm_ofContinuousOn1_sq, norm_ofContinuousOn1_sq]

/-- Inner product `diracInner` of two `ofContinuousOn` vectors as an interval integral. -/
theorem diracInner_ofContinuousOn (u v : Fin 2 → ℝ → ℂ)
    (hu : ∀ i, ContinuousOn (u i) (Icc 0 Real.pi))
    (hv : ∀ i, ContinuousOn (v i) (Icc 0 Real.pi)) :
    diracInner (ofContinuousOn u hu) (ofContinuousOn v hv) =
      ∫ x in (0 : ℝ)..Real.pi, (u 0 x * star (v 0 x) + u 1 x * star (v 1 x)) := by
  rw [diracInner_eq_integral, ← integral_diracMeasure_eq_intervalIntegral,
    ← integral_diracMeasure_eq_intervalIntegral]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_ofContinuousOn u hu 0, coeFn_ofContinuousOn u hu 1,
    coeFn_ofContinuousOn v hv 0, coeFn_ofContinuousOn v hv 1] with x hu0 hu1 hv0 hv1
  rw [hu0, hu1, hv0, hv1]

/-- Pointwise complex conjugation on $L_2(0, \pi)$. -/
def conjSwapL2 (f : L2Dirac) : L2Dirac := star f
theorem conjSwapL2_def (f : L2Dirac) : conjSwapL2 f = star f := rfl

/-- Almost-everywhere evaluation of `conjSwapL2` as pointwise complex conjugation. -/
theorem coeFn_conjSwapL2 (f : L2Dirac) :
    (conjSwapL2 f : ℝ → ℂ) =ᵐ[diracMeasure] fun x ↦ star ((f : ℝ → ℂ) x) := Lp.coeFn_star f

@[simp] theorem conjSwapL2_conjSwapL2 (f : L2Dirac) : conjSwapL2 (conjSwapL2 f) = f := star_star f

@[simp] theorem norm_conjSwapL2 (f : L2Dirac) : ‖conjSwapL2 f‖ = ‖f‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_l2Dirac_eq_integral,
    norm_sq_l2Dirac_eq_integral, ← integral_diracMeasure_eq_intervalIntegral,
    ← integral_diracMeasure_eq_intervalIntegral]
  exact integral_congr_ae ((coeFn_conjSwapL2 f).mono fun _ hx ↦ by simp [hx])

/-- Conjugate-swap involution $\mathbf{y} \mapsto (\overline{y_2}, \overline{y_1})$ on
$\mathbb{H} = L_2(0, \pi) \oplus L_2(0, \pi)$. -/
def conjSwapHilbert (y : DiracHilbert) : DiracHilbert :=
  WithLp.toLp 2 (fun i ↦ conjSwapL2 (y.ofLp (1 - i)))
theorem conjSwapHilbert_def (y : DiracHilbert) :
    conjSwapHilbert y = WithLp.toLp 2 (fun i ↦ conjSwapL2 (y.ofLp (1 - i))) := rfl
@[simp] theorem conjSwapHilbert_ofLp (y : DiracHilbert) (i : Fin 2) :
    (conjSwapHilbert y).ofLp i = conjSwapL2 (y.ofLp (1 - i)) := rfl
@[simp] theorem conjSwapHilbert_conjSwapHilbert (y : DiracHilbert) :
    conjSwapHilbert (conjSwapHilbert y) = y := by
  ext i : 1; have hi : 1 - (1 - i) = i := by fin_cases i <;> rfl
  simp [hi]
@[simp] theorem norm_conjSwapHilbert (y : DiracHilbert) : ‖conjSwapHilbert y‖ = ‖y‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_eq_add_norm_sq, norm_sq_eq_add_norm_sq]
  simp [add_comm]
@[simp] theorem diracInner_conjSwapHilbert (f g : DiracHilbert) :
    diracInner (conjSwapHilbert f) (conjSwapHilbert g) = star (diracInner f g) := by
  rw [star_diracInner, diracInner_eq_integral, diracInner_eq_integral,
    ← integral_diracMeasure_eq_intervalIntegral, ← integral_diracMeasure_eq_intervalIntegral]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_conjSwapL2 (f.ofLp 1), coeFn_conjSwapL2 (f.ofLp 0),
    coeFn_conjSwapL2 (g.ofLp 1), coeFn_conjSwapL2 (g.ofLp 0)] with x hf1 hf0 hg1 hg0
  have h10 : (1 : Fin 2) - 0 = 1 := rfl
  have h11 : (1 : Fin 2) - 1 = 0 := rfl
  simp only [conjSwapHilbert_ofLp, h10, h11, hf1, hf0, hg1, hg0, star_star]; ring

/-- Compatibility of `conjSwapHilbert` with the continuous-function embedding `ofContinuousOn`. -/
theorem conjSwapHilbert_ofContinuousOn {u : Fin 2 → ℝ → ℂ}
    (hu : ∀ i, ContinuousOn (u i) (Icc 0 Real.pi)) :
    conjSwapHilbert (ofContinuousOn u hu) = ofContinuousOn (fun i x ↦ star (u (1 - i) x))
      (fun i ↦ continuous_star.comp_continuousOn (hu (1 - i))) := by
  ext i : 1
  refine Lp.ext_iff.mpr ((coeFn_conjSwapL2 _).trans ?_)
  refine (EventuallyEq.fun_comp (coeFn_ofContinuousOn1 (u (1 - i)) (hu (1 - i))) star).trans ?_
  exact (coeFn_ofContinuousOn1 (fun x ↦ star (u (1 - i) x))
    (continuous_star.comp_continuousOn (hu (1 - i)))).symm

/-! ### Sobolev space $W_1^1[0, \pi]$, canonical AC representative, and endpoint traces -/

/-- The $W_1^1[0, \pi]$ norm $\int_0^\pi |u(x)|\,dx + \int_0^\pi |u'(x)|\,dx$ on $[0, \pi]$. -/
def w11Norm (u : ℝ → ℂ) : ℝ :=
  (∫ x in (0 : ℝ)..Real.pi, ‖u x‖) + ∫ x in (0 : ℝ)..Real.pi, ‖deriv u x‖
theorem w11Norm_def (u : ℝ → ℂ) :
    w11Norm u = (∫ x in (0 : ℝ)..Real.pi, ‖u x‖) + ∫ x in (0 : ℝ)..Real.pi, ‖deriv u x‖ := rfl

/-- Membership of an $L_2(0, \pi)$ class in the Sobolev space $W_1^1[0, \pi]$, defined by the
existence of an absolutely continuous representative on $[0, \pi]$. -/
def MemW11 (f : L2Dirac) : Prop :=
  ∃ u : ℝ → ℂ, AbsolutelyContinuousOnInterval u 0 Real.pi ∧ (f : ℝ → ℂ) =ᵐ[diracMeasure] u
theorem memW11_iff (f : L2Dirac) : MemW11 f ↔
    ∃ u : ℝ → ℂ, AbsolutelyContinuousOnInterval u 0 Real.pi ∧ (f : ℝ → ℂ) =ᵐ[diracMeasure] u :=
  Iff.rfl

private lemma continuousOn_Icc_of_ac {u : ℝ → ℂ}
    (hu : AbsolutelyContinuousOnInterval u 0 Real.pi) : ContinuousOn u (Icc 0 Real.pi) := by
  simpa [uIcc_of_le Real.pi_pos.le] using hu.continuousOn

private lemma ae_hasDerivAt_diracMeasure {u : ℝ → ℂ}
    (hu : AbsolutelyContinuousOnInterval u 0 Real.pi) :
    ∀ᵐ x ∂diracMeasure, HasDerivAt u (deriv u x) x := by
  filter_upwards [ae_restrict_of_ae hu.boundedVariationOn.ae_differentiableAt_of_mem_uIcc,
    ae_mem_Icc_diracMeasure] with x hdiff hx
  exact (hdiff (by rwa [uIcc_of_le Real.pi_pos.le])).hasDerivAt

private lemma lipschitzWith_star : LipschitzWith 1 (star : ℂ → ℂ) :=
  LipschitzWith.of_dist_le_mul fun x y ↦ by simp [dist_eq_norm, ← map_sub]

/-- Every function absolutely continuous on $[0, \pi]$ embeds into $W_1^1[0, \pi]$. -/
theorem memW11_ofContinuousOn1 {u : ℝ → ℂ} (hu : AbsolutelyContinuousOnInterval u 0 Real.pi) :
    MemW11 (ofContinuousOn1 u (uIcc_of_le Real.pi_pos.le ▸ hu.continuousOn)) :=
  ⟨u, hu, coeFn_ofContinuousOn1 u _⟩

/-- The zero element of $L_2(0, \pi)$ belongs to $W_1^1[0, \pi]$. -/
theorem MemW11.zero : MemW11 0 :=
  ⟨0, ((LipschitzWith.const (0 : ℂ)).lipschitzOnWith).absolutelyContinuousOnInterval,
    Lp.coeFn_zero ℂ 2 diracMeasure⟩

/-- Closure of $W_1^1[0, \pi]$ under addition. -/
theorem MemW11.add {f g : L2Dirac} (hf : MemW11 f) (hg : MemW11 g) : MemW11 (f + g) := by
  obtain ⟨u, hu_ac, hu_ae⟩ := hf; obtain ⟨v, hv_ac, hv_ae⟩ := hg
  exact ⟨u + v, hu_ac.add hv_ac, (Lp.coeFn_add f g).trans (hu_ae.add hv_ae)⟩

/-- Closure of $W_1^1[0, \pi]$ under complex scalar multiplication. -/
theorem MemW11.smul (c : ℂ) {f : L2Dirac} (hf : MemW11 f) : MemW11 (c • f) := by
  obtain ⟨u, hu_ac, hu_ae⟩ := hf
  exact ⟨c • u, hu_ac.const_smul c, (Lp.coeFn_smul c f).trans (hu_ae.const_smul c)⟩

/-- Canonical globally continuous representative of $f \in W_1^1[0, \pi]$, obtained by extending
its unique continuous representative on $[0, \pi]$ constantly outside $[0, \pi]$. -/
def acRep {f : L2Dirac} (hf : MemW11 f) : ℝ → ℂ :=
  IccExtend Real.pi_pos.le ((Icc 0 Real.pi).domRestrict (Classical.choose hf))
theorem acRep_def {f : L2Dirac} (hf : MemW11 f) :
    acRep hf = IccExtend Real.pi_pos.le ((Icc 0 Real.pi).domRestrict (Classical.choose hf)) := rfl

/-- Global continuity of the canonical representative `acRep hf`. -/
theorem continuous_acRep {f : L2Dirac} (hf : MemW11 f) : Continuous (acRep hf) :=
  Continuous.Icc_extend' (continuousOn_iff_continuous_domRestrict.mp
    (continuousOn_Icc_of_ac (Classical.choose_spec hf).1))

/-- Absolute continuity of `acRep hf` on $[0, \pi]$. -/
theorem acRep_absolutelyContinuousOnInterval {f : L2Dirac} (hf : MemW11 f) :
    AbsolutelyContinuousOnInterval (acRep hf) 0 Real.pi := by
  refine (Classical.choose_spec hf).1.congr fun x hx ↦ ?_
  rw [uIcc_of_le Real.pi_pos.le] at hx
  exact (IccExtend_of_mem Real.pi_pos.le
    ((Icc 0 Real.pi).domRestrict (Classical.choose hf)) hx).symm

/-- Almost-everywhere agreement of $f \in W_1^1[0, \pi]$ with `acRep hf` on $(0, \pi)$. -/
theorem coeFn_ae_eq_acRep {f : L2Dirac} (hf : MemW11 f) :
    (f : ℝ → ℂ) =ᵐ[diracMeasure] acRep hf :=
  (Classical.choose_spec hf).2.trans <| ae_mem_Icc_diracMeasure.mono fun _ hx ↦
    (IccExtend_of_mem Real.pi_pos.le ((Icc 0 Real.pi).domRestrict (Classical.choose hf)) hx).symm

/-- Any continuous representative on $[0, \pi]$ of $f$ agrees with `acRep hf` on $[0, \pi]$. -/
theorem acRep_eq_of_continuousOn {f : L2Dirac} (hf : MemW11 f) {u : ℝ → ℂ}
    (hu : ContinuousOn u (Icc 0 Real.pi)) (hae : (f : ℝ → ℂ) =ᵐ[diracMeasure] u) :
    EqOn (acRep hf) u (Icc 0 Real.pi) :=
  eqOn_Icc_of_ae_diracMeasure (continuous_acRep hf).continuousOn hu
    ((coeFn_ae_eq_acRep hf).symm.trans hae)

/-- Agreement of `deriv (acRep hf)` with `deriv u` on $(0, \pi)$ for any continuous representative
`u` on $[0, \pi]$. -/
theorem deriv_acRep_eq_on_Ioo {f : L2Dirac} (hf : MemW11 f) {u : ℝ → ℂ}
    (hu : ContinuousOn u (Icc 0 Real.pi)) (hae : (f : ℝ → ℂ) =ᵐ[diracMeasure] u) :
    EqOn (deriv (acRep hf)) (deriv u) (Ioo 0 Real.pi) := fun _ hx ↦
  Filter.EventuallyEq.deriv_eq <| Filter.mem_of_superset (Ioo_mem_nhds hx.1 hx.2) fun _ hy ↦
    acRep_eq_of_continuousOn hf hu hae (Ioo_subset_Icc_self hy)

/-- Interval integrability of `deriv (acRep hf)` on $0..\pi$. -/
theorem intervalIntegrable_deriv_acRep {f : L2Dirac} (hf : MemW11 f) :
    IntervalIntegrable (deriv (acRep hf)) volume 0 Real.pi :=
  (acRep_absolutelyContinuousOnInterval hf).intervalIntegrable_deriv_of_finiteDimensional

/-- Left endpoint trace $f(0)$ for $f \in W_1^1[0, \pi]$. -/
def traceZero {f : L2Dirac} (hf : MemW11 f) : ℂ := acRep hf 0
theorem traceZero_def {f : L2Dirac} (hf : MemW11 f) : traceZero hf = acRep hf 0 := rfl

/-- Right endpoint trace $f(\pi)$ for $f \in W_1^1[0, \pi]$. -/
def tracePi {f : L2Dirac} (hf : MemW11 f) : ℂ := acRep hf Real.pi
theorem tracePi_def {f : L2Dirac} (hf : MemW11 f) : tracePi hf = acRep hf Real.pi := rfl

/-- Evaluation of `traceZero hf` via any continuous representative on $[0, \pi]$. -/
theorem traceZero_eq_of_continuousOn {f : L2Dirac} (hf : MemW11 f) {u : ℝ → ℂ}
    (hu : ContinuousOn u (Icc 0 Real.pi)) (hae : (f : ℝ → ℂ) =ᵐ[diracMeasure] u) :
    traceZero hf = u 0 :=
  acRep_eq_of_continuousOn hf hu hae (left_mem_Icc.mpr Real.pi_pos.le)

/-- Evaluation of `tracePi hf` via any continuous representative on $[0, \pi]$. -/
theorem tracePi_eq_of_continuousOn {f : L2Dirac} (hf : MemW11 f) {u : ℝ → ℂ}
    (hu : ContinuousOn u (Icc 0 Real.pi)) (hae : (f : ℝ → ℂ) =ᵐ[diracMeasure] u) :
    tracePi hf = u Real.pi :=
  acRep_eq_of_continuousOn hf hu hae (right_mem_Icc.mpr Real.pi_pos.le)

/-! ### Dirac differential system and formal adjoint -/

/-- Scalar components of the formal Dirac differential expression $B \mathbf{u}' + V \mathbf{u}$. -/
def diracDiffExpr (P Q : ℝ → ℂ) (u : Fin 2 → ℝ → ℂ) : Fin 2 → ℝ → ℂ
  | 0, x => -Complex.I * deriv (u 0) x + P x * u 1 x
  | 1, x => Complex.I * deriv (u 1) x + Q x * u 0 x
@[simp] theorem diracDiffExpr_zero (P Q : ℝ → ℂ) (u : Fin 2 → ℝ → ℂ) (x : ℝ) :
    diracDiffExpr P Q u 0 x = -Complex.I * deriv (u 0) x + P x * u 1 x := rfl
@[simp] theorem diracDiffExpr_one (P Q : ℝ → ℂ) (u : Fin 2 → ℝ → ℂ) (x : ℝ) :
    diracDiffExpr P Q u 1 x = Complex.I * deriv (u 1) x + Q x * u 0 x := rfl

private lemma diracDiffExpr_add_ae {P Q : ℝ → ℂ} {u₁ u₂ : Fin 2 → ℝ → ℂ}
    (hu₁ : ∀ i, AbsolutelyContinuousOnInterval (u₁ i) 0 Real.pi)
    (hu₂ : ∀ i, AbsolutelyContinuousOnInterval (u₂ i) 0 Real.pi) (i : Fin 2) :
    (fun x ↦ diracDiffExpr P Q u₁ i x + diracDiffExpr P Q u₂ i x) =ᵐ[diracMeasure]
      diracDiffExpr P Q (fun j x ↦ u₁ j x + u₂ j x) i := by
  filter_upwards [ae_hasDerivAt_diracMeasure (hu₁ 0), ae_hasDerivAt_diracMeasure (hu₁ 1),
    ae_hasDerivAt_diracMeasure (hu₂ 0), ae_hasDerivAt_diracMeasure (hu₂ 1)] with
    x hd10 hd11 hd20 hd21
  fin_cases i
  · simp only [Fin.zero_eta, diracDiffExpr_zero, (hd10.fun_add hd20).deriv]; ring
  · simp only [Fin.mk_one, diracDiffExpr_one, (hd11.fun_add hd21).deriv]; ring

private lemma diracDiffExpr_smul_ae {P Q : ℝ → ℂ} (c : ℂ) {u : Fin 2 → ℝ → ℂ}
    (hu : ∀ i, AbsolutelyContinuousOnInterval (u i) 0 Real.pi) (i : Fin 2) :
    (fun x ↦ c * diracDiffExpr P Q u i x) =ᵐ[diracMeasure]
      diracDiffExpr P Q (fun j x ↦ c * u j x) i := by
  filter_upwards [ae_hasDerivAt_diracMeasure (hu 0), ae_hasDerivAt_diracMeasure (hu 1)] with
    x hd0 hd1
  fin_cases i
  · simp only [Fin.zero_eta, diracDiffExpr_zero, (hd0.const_mul c).deriv]; ring
  · simp only [Fin.mk_one, diracDiffExpr_one, (hd1.const_mul c).deriv]; ring

/-- An absolutely continuous vector function $\mathbf{u} = (u_1, u_2)$ on $[0, \pi]$ solving the
$2 \times 2$ Dirac system $B \mathbf{u}' + V \mathbf{u} = \lambda \mathbf{u}$ a.e. on $(0, \pi)$. -/
def IsDiracACSolution (P Q : ℝ → ℂ) (lam : ℂ) (u : Fin 2 → ℝ → ℂ) : Prop :=
  (∀ i, AbsolutelyContinuousOnInterval (u i) 0 Real.pi) ∧
    (∀ᵐ x ∂diracMeasure, -Complex.I * deriv (u 0) x + P x * u 1 x = lam * u 0 x ∧
      Complex.I * deriv (u 1) x + Q x * u 0 x = lam * u 1 x)
theorem isDiracACSolution_iff (P Q : ℝ → ℂ) (lam : ℂ) (u : Fin 2 → ℝ → ℂ) :
    IsDiracACSolution P Q lam u ↔ (∀ i, AbsolutelyContinuousOnInterval (u i) 0 Real.pi) ∧
      (∀ᵐ x ∂diracMeasure, -Complex.I * deriv (u 0) x + P x * u 1 x = lam * u 0 x ∧
        Complex.I * deriv (u 1) x + Q x * u 0 x = lam * u 1 x) := Iff.rfl

/-- An absolutely continuous vector function $\mathbf{v} = (v_1, v_2)$ on $[0, \pi]$ solving the
formally adjoint Dirac system $B \mathbf{v}' + V^* \mathbf{v} = \bar{\lambda} \mathbf{v}$ a.e. -/
abbrev IsAdjointDiracACSolution (P Q : ℝ → ℂ) (lam : ℂ) (v : Fin 2 → ℝ → ℂ) : Prop :=
  IsDiracACSolution (star ∘ Q) (star ∘ P) (star lam) v

private lemma mul_neg_I_eq {a b : ℂ} : -Complex.I * a = b ↔ a = Complex.I * b := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h]; ring_nf; simp⟩
  calc a = Complex.I * (-Complex.I * a) := by ring_nf; simp
    _ = Complex.I * b := by rw [h]

private lemma mul_I_eq {a b : ℂ} : Complex.I * a = b ↔ a = -Complex.I * b := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h]; ring_nf; simp⟩
  calc a = -Complex.I * (Complex.I * a) := by ring_nf; simp
    _ = -Complex.I * b := by rw [h]

private lemma integrableOn_mul_continuousOn_Icc {p w : ℝ → ℂ}
    (hp : IntegrableOn p (Icc 0 Real.pi)) (hw : ContinuousOn w (Icc 0 Real.pi)) :
    IntegrableOn (fun s ↦ p s * w s) (Icc 0 Real.pi) := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hw
  refine (hp.norm.mul_const (max M 0)).mono'
    (hp.aestronglyMeasurable.mul (hw.aestronglyMeasurable measurableSet_Icc)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
  rw [norm_mul]; exact mul_le_mul_of_nonneg_left ((hM s hs).trans (le_max_left M 0)) (norm_nonneg _)

/-- Equivalence between `IsDiracACSolution` and the Volterra–Carathéodory integral form of the
Dirac system on $[0, \pi]$ for $P, Q \in L_1(0, \pi)$. -/
theorem isDiracACSolution_iff_integral {P Q : ℝ → ℂ}
    (hP : IntegrableOn P (Ioo 0 Real.pi)) (hQ : IntegrableOn Q (Ioo 0 Real.pi))
    (lam : ℂ) (u : Fin 2 → ℝ → ℂ) :
    IsDiracACSolution P Q lam u ↔ (∀ i, ContinuousOn (u i) (Icc 0 Real.pi)) ∧
      (∀ x ∈ Icc 0 Real.pi,
        u 0 x = u 0 0 + ∫ s in (0 : ℝ)..x, (Complex.I * lam * u 0 s - Complex.I * P s * u 1 s)) ∧
      (∀ x ∈ Icc 0 Real.pi, u 1 x =
        u 1 0 + ∫ s in (0 : ℝ)..x, (-Complex.I * lam * u 1 s + Complex.I * Q s * u 0 s)) := by
  have hP_Icc : IntegrableOn P (Icc 0 Real.pi) := integrableOn_Ioo_iff_Icc.mp hP
  have hQ_Icc : IntegrableOn Q (Icc 0 Real.pi) := integrableOn_Ioo_iff_Icc.mp hQ
  let rhs0 : ℝ → ℂ := fun s ↦ Complex.I * lam * u 0 s - Complex.I * P s * u 1 s
  let rhs1 : ℝ → ℂ := fun s ↦ -Complex.I * lam * u 1 s + Complex.I * Q s * u 0 s
  have hrhs_int : (∀ i, ContinuousOn (u i) (Icc 0 Real.pi)) →
      IntegrableOn rhs0 (Icc 0 Real.pi) ∧ IntegrableOn rhs1 (Icc 0 Real.pi) := fun huc ↦
    ⟨((huc 0).const_mul (Complex.I * lam)).integrableOn_Icc.sub
        (integrableOn_mul_continuousOn_Icc (hP_Icc.const_mul Complex.I) (huc 1)),
      ((huc 1).const_mul (-Complex.I * lam)).integrableOn_Icc.add
        (integrableOn_mul_continuousOn_Icc (hQ_Icc.const_mul Complex.I) (huc 0))⟩
  constructor
  · rintro ⟨hu_ac, hae⟩
    have huc : ∀ i, ContinuousOn (u i) (Icc 0 Real.pi) := fun i ↦ continuousOn_Icc_of_ac (hu_ac i)
    obtain ⟨hrhs0, hrhs1⟩ := hrhs_int huc
    have hd0 : ∀ᵐ x ∂volume.restrict (Icc 0 Real.pi), HasDerivAt (u 0) (rhs0 x) x := by
      rw [← diracMeasure_eq_restrict_Icc]
      filter_upwards [hae, ae_hasDerivAt_diracMeasure (hu_ac 0)] with x hx hdx
      exact (show deriv (u 0) x = rhs0 x by
        rw [mul_neg_I_eq.mp (eq_sub_of_add_eq hx.1)]; dsimp [rhs0]; ring) ▸ hdx
    have hd1 : ∀ᵐ x ∂volume.restrict (Icc 0 Real.pi), HasDerivAt (u 1) (rhs1 x) x := by
      rw [← diracMeasure_eq_restrict_Icc]
      filter_upwards [hae, ae_hasDerivAt_diracMeasure (hu_ac 1)] with x hx hdx
      exact (show deriv (u 1) x = rhs1 x by
        rw [mul_I_eq.mp (eq_sub_of_add_eq hx.2)]; dsimp [rhs1]; ring) ▸ hdx
    exact ⟨huc,
      (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
        Real.pi_pos.le hrhs0).mp ⟨hu_ac 0, hd0⟩,
      (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
        Real.pi_pos.le hrhs1).mp ⟨hu_ac 1, hd1⟩⟩
  · rintro ⟨huc, hint0, hint1⟩
    obtain ⟨hrhs0, hrhs1⟩ := hrhs_int huc
    obtain ⟨hac0, hd0⟩ :=
      (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
        Real.pi_pos.le hrhs0).mpr hint0
    obtain ⟨hac1, hd1⟩ :=
      (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
        Real.pi_pos.le hrhs1).mpr hint1
    refine ⟨fun i ↦ by fin_cases i; exacts [hac0, hac1], ?_⟩
    rw [diracMeasure_eq_restrict_Icc]
    filter_upwards [hd0, hd1] with x hx0 hx1
    rw [hx0.deriv, hx1.deriv]; dsimp [rhs0, rhs1]; constructor <;> (ring_nf; simp)

/-- Any linear combination of two absolutely continuous solutions of the Dirac system is again an
absolutely continuous solution at the same spectral parameter. -/
theorem IsDiracACSolution.linear_comb {P Q : ℝ → ℂ} {lam : ℂ} {u v : Fin 2 → ℝ → ℂ}
    (c₁ c₂ : ℂ) (hu : IsDiracACSolution P Q lam u) (hv : IsDiracACSolution P Q lam v) :
    IsDiracACSolution P Q lam (fun i x ↦ c₁ * u i x + c₂ * v i x) := by
  refine ⟨fun i ↦ ((hu.1 i).const_smul c₁).add ((hv.1 i).const_smul c₂), ?_⟩
  filter_upwards [hu.2, hv.2, ae_hasDerivAt_diracMeasure (hu.1 0),
    ae_hasDerivAt_diracMeasure (hu.1 1), ae_hasDerivAt_diracMeasure (hv.1 0),
    ae_hasDerivAt_diracMeasure (hv.1 1)] with x ⟨hu0, hu1⟩ ⟨hv0, hv1⟩ hdu0 hdu1 hdv0 hdv1
  rw [((hdu0.const_mul c₁).fun_add (hdv0.const_mul c₂)).deriv,
    ((hdu1.const_mul c₁).fun_add (hdv1.const_mul c₂)).deriv]
  exact ⟨by linear_combination c₁ * hu0 + c₂ * hv0, by linear_combination c₁ * hu1 + c₂ * hv1⟩

/-- Constancy of the Wronskian $W(\mathbf{u}, \mathbf{v})(x) = u_1(x)v_2(x) - u_2(x)v_1(x)$ on
$[0, \pi]$ for any two absolutely continuous solutions of the Dirac system at $\lambda$. -/
theorem IsDiracACSolution.wronskian_eq_const {P Q : ℝ → ℂ} {lam : ℂ} {u v : Fin 2 → ℝ → ℂ}
    (hu : IsDiracACSolution P Q lam u) (hv : IsDiracACSolution P Q lam v) :
    ∀ x ∈ Icc 0 Real.pi, u 0 x * v 1 x - u 1 x * v 0 x = u 0 0 * v 1 0 - u 1 0 * v 0 0 := by
  let W : ℝ → ℂ := fun x ↦ u 0 x * v 1 x - u 1 x * v 0 x
  have hW_ac : AbsolutelyContinuousOnInterval W 0 Real.pi :=
    ((hu.1 0).smul (hv.1 1)).sub ((hu.1 1).smul (hv.1 0))
  have hW_deriv : ∀ᵐ x, x ∈ uIcc 0 Real.pi → HasDerivAt W 0 x := by
    rw [← ae_restrict_iff' measurableSet_uIcc, uIcc_of_le Real.pi_pos.le,
      ← diracMeasure_eq_restrict_Icc]
    filter_upwards [hu.2, hv.2, ae_hasDerivAt_diracMeasure (hu.1 0),
      ae_hasDerivAt_diracMeasure (hu.1 1), ae_hasDerivAt_diracMeasure (hv.1 0),
      ae_hasDerivAt_diracMeasure (hv.1 1)] with x ⟨hu0, hu1⟩ ⟨hv0, hv1⟩ hdu0 hdu1 hdv0 hdv1
    refine ((hdu0.mul hdv1).sub (hdu1.mul hdv0)).congr_deriv ?_
    rw [mul_neg_I_eq.mp (eq_sub_of_add_eq hu0), mul_I_eq.mp (eq_sub_of_add_eq hu1),
      mul_neg_I_eq.mp (eq_sub_of_add_eq hv0), mul_I_eq.mp (eq_sub_of_add_eq hv1)]; ring
  obtain ⟨C, hC⟩ := hW_ac.const_of_ae_hasDerivAt_zero hW_deriv
  intro x hx
  exact (hC x (by rwa [uIcc_of_le Real.pi_pos.le])).trans (hC 0 left_mem_uIcc).symm

/-- **Fundamental-solution spanning.** If $\mathbf{u}^{[1]}, \mathbf{u}^{[2]}$ are two absolutely
continuous solutions of the Dirac system with nonvanishing Wronskian at $x_0 \in [0, \pi]$, then
every absolutely continuous solution $\mathbf{y}$ at the same spectral parameter is a linear
combination $\mathbf{y} = C_1 \mathbf{u}^{[1]} + C_2 \mathbf{u}^{[2]}$ on $[0, \pi]$. -/
theorem IsDiracACSolution.exists_linear_comb_of_wronskian_ne_zero
    {P Q : ℝ → ℂ} {lam : ℂ} {u₁ u₂ y : Fin 2 → ℝ → ℂ}
    (hu₁ : IsDiracACSolution P Q lam u₁) (hu₂ : IsDiracACSolution P Q lam u₂)
    (hy : IsDiracACSolution P Q lam y) {x₀ : ℝ} (hx₀ : x₀ ∈ Icc 0 Real.pi)
    (hW : u₁ 0 x₀ * u₂ 1 x₀ - u₁ 1 x₀ * u₂ 0 x₀ ≠ 0) :
    ∃ c₁ c₂ : ℂ, ∀ i, ∀ x ∈ Icc 0 Real.pi, y i x = c₁ * u₁ i x + c₂ * u₂ i x := by
  let D : ℂ := u₁ 0 x₀ * u₂ 1 x₀ - u₁ 1 x₀ * u₂ 0 x₀
  have hD_const : ∀ x ∈ Icc 0 Real.pi, u₁ 0 x * u₂ 1 x - u₁ 1 x * u₂ 0 x = D := fun x hx ↦
    (hu₁.wronskian_eq_const hu₂ x hx).trans (hu₁.wronskian_eq_const hu₂ x₀ hx₀).symm
  let c₁ : ℂ := (y 0 x₀ * u₂ 1 x₀ - y 1 x₀ * u₂ 0 x₀) / D
  let c₂ : ℂ := (u₁ 0 x₀ * y 1 x₀ - u₁ 1 x₀ * y 0 x₀) / D
  refine ⟨c₁, c₂, ?_⟩
  let w : Fin 2 → ℝ → ℂ := fun i x ↦ y i x - (c₁ * u₁ i x + c₂ * u₂ i x)
  have hw : IsDiracACSolution P Q lam w := by
    simpa [w, sub_eq_add_neg] using hy.linear_comb 1 (-1) (hu₁.linear_comb c₁ c₂ hu₂)
  have hwx₀_0 : w 0 x₀ = 0 := by
    dsimp [w, c₁, c₂]
    rw [sub_eq_zero, div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, eq_div_iff hW]; ring
  have hwx₀_1 : w 1 x₀ = 0 := by
    dsimp [w, c₁, c₂]
    rw [sub_eq_zero, div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, eq_div_iff hW]; ring
  intro i x hx
  have hw1 : w 0 x * u₁ 1 x - w 1 x * u₁ 0 x = 0 := by
    rw [hw.wronskian_eq_const hu₁ x hx, ← hw.wronskian_eq_const hu₁ x₀ hx₀, hwx₀_0, hwx₀_1]; ring
  have hw2 : w 0 x * u₂ 1 x - w 1 x * u₂ 0 x = 0 := by
    rw [hw.wronskian_eq_const hu₂ x hx, ← hw.wronskian_eq_const hu₂ x₀ hx₀, hwx₀_0, hwx₀_1]; ring
  have hDx := hD_const x hx
  fin_cases i
  · have h0 : w 0 x * D = 0 := by rw [← hDx]; linear_combination u₁ 0 x * hw2 - u₂ 0 x * hw1
    exact sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_right hW)
  · have h1 : w 1 x * D = 0 := by rw [← hDx]; linear_combination u₁ 1 x * hw2 - u₂ 1 x * hw1
    exact sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_right hW)

/-- Conjugation-swap symmetry for absolutely continuous solutions of the Dirac system: if
$\mathbf{w}$ solves the Dirac system for $(\bar{Q}, \bar{P}, \bar{\lambda})$, then
$(x \mapsto \overline{w_2(x)}, x \mapsto \overline{w_1(x)})$ solves the Dirac system for
$(P, Q, \lambda)$. -/
theorem isDiracACSolution_conjSwap {P Q : ℝ → ℂ} {lam : ℂ} {w : Fin 2 → ℝ → ℂ}
    (hw : IsDiracACSolution (star ∘ Q) (star ∘ P) (star lam) w) :
    IsDiracACSolution P Q lam (fun i x ↦ star (w (1 - i) x)) := by
  refine ⟨fun i ↦ lipschitzWith_star.comp_absolutelyContinuousOnInterval (hw.1 (1 - i)), ?_⟩
  filter_upwards [hw.2] with x ⟨hw0, hw1⟩
  change -Complex.I * deriv (fun t ↦ star (w 1 t)) x + P x * star (w 0 x) = lam * star (w 1 x) ∧
    Complex.I * deriv (fun t ↦ star (w 0 t)) x + Q x * star (w 1 x) = lam * star (w 0 x)
  rw [deriv.star, deriv.star]
  have h1 := congrArg star hw1
  have h0 := congrArg star hw0
  simp only [Function.comp_apply, star_add, star_mul', star_neg, Complex.star_def,
    Complex.conj_I, RingHomCompTriple.comp_apply, RingHom.id_apply] at h1 h0
  simp only [Complex.star_def]
  exact ⟨by linear_combination h1, by linear_combination h0⟩

/-! ### Maximal unbounded Dirac operator, formal adjoint, and Lagrange's identity -/

/-- Domain membership predicate for the maximal Dirac operator $\mathbb{L}$ in $\mathbb{H}$:
$\mathbf{y} \in W_1^1[0, \pi] \oplus W_1^1[0, \pi]$ and $\mathbb{L}\mathbf{y} = B \mathbf{y}' +
V \mathbf{y}$ defines an element of $\mathbb{H} = L_2(0, \pi) \oplus L_2(0, \pi)$. -/
def InDiracDomain (P Q : ℝ → ℂ) (y : DiracHilbert) : Prop :=
  ∃ (u : Fin 2 → ℝ → ℂ) (g : DiracHilbert),
    (∀ i, AbsolutelyContinuousOnInterval (u i) 0 Real.pi) ∧
    (∀ i, (y.ofLp i : ℝ → ℂ) =ᵐ[diracMeasure] u i) ∧
    (∀ i, (g.ofLp i : ℝ → ℂ) =ᵐ[diracMeasure] diracDiffExpr P Q u i)
theorem inDiracDomain_iff (P Q : ℝ → ℂ) (y : DiracHilbert) :
    InDiracDomain P Q y ↔ ∃ (u : Fin 2 → ℝ → ℂ) (g : DiracHilbert),
      (∀ i, AbsolutelyContinuousOnInterval (u i) 0 Real.pi) ∧
      (∀ i, (y.ofLp i : ℝ → ℂ) =ᵐ[diracMeasure] u i) ∧
      (∀ i, (g.ofLp i : ℝ → ℂ) =ᵐ[diracMeasure] diracDiffExpr P Q u i) := Iff.rfl

private abbrev IsDiracDomainWitness (P Q : ℝ → ℂ) (y : DiracHilbert) (u : Fin 2 → ℝ → ℂ)
    (g : DiracHilbert) : Prop :=
  (∀ i, AbsolutelyContinuousOnInterval (u i) 0 Real.pi) ∧
    (∀ i, (y.ofLp i : ℝ → ℂ) =ᵐ[diracMeasure] u i) ∧
    (∀ i, (g.ofLp i : ℝ → ℂ) =ᵐ[diracMeasure] diracDiffExpr P Q u i)

private lemma inDiracDomain_output_unique {P Q : ℝ → ℂ} {y g₁ g₂ : DiracHilbert}
    {u₁ u₂ : Fin 2 → ℝ → ℂ} (hw₁ : IsDiracDomainWitness P Q y u₁ g₁)
    (hw₂ : IsDiracDomainWitness P Q y u₂ g₂) : g₁ = g₂ := by
  have heq : ∀ i, EqOn (u₁ i) (u₂ i) (Icc 0 Real.pi) := fun i ↦
    eqOn_Icc_of_ae_diracMeasure (continuousOn_Icc_of_ac (hw₁.1 i))
      (continuousOn_Icc_of_ac (hw₂.1 i)) ((hw₁.2.1 i).symm.trans (hw₂.2.1 i))
  have hderiv : ∀ i, ∀ x ∈ Ioo 0 Real.pi, deriv (u₁ i) x = deriv (u₂ i) x := fun i x hx ↦
    Filter.EventuallyEq.deriv_eq <| Filter.mem_of_superset (Ioo_mem_nhds hx.1 hx.2) fun _ ht ↦
      heq i (Ioo_subset_Icc_self ht)
  ext i : 1
  refine Lp.ext_iff.mpr ((hw₁.2.2 i).trans (EventuallyEq.trans ?_ (hw₂.2.2 i).symm))
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  fin_cases i <;> simp [hderiv _ x hx, heq _ (Ioo_subset_Icc_self hx)]

private lemma inDiracDomain_add_witness {P Q : ℝ → ℂ} {y₁ y₂ g₁ g₂ : DiracHilbert}
    {u₁ u₂ : Fin 2 → ℝ → ℂ} (hw₁ : IsDiracDomainWitness P Q y₁ u₁ g₁)
    (hw₂ : IsDiracDomainWitness P Q y₂ u₂ g₂) :
    IsDiracDomainWitness P Q (y₁ + y₂) (fun i x ↦ u₁ i x + u₂ i x) (g₁ + g₂) :=
  ⟨fun i ↦ (hw₁.1 i).add (hw₂.1 i),
    fun i ↦ (Lp.coeFn_add (y₁.ofLp i) (y₂.ofLp i)).trans ((hw₁.2.1 i).add (hw₂.2.1 i)),
    fun i ↦ (Lp.coeFn_add (g₁.ofLp i) (g₂.ofLp i)).trans
      (((hw₁.2.2 i).add (hw₂.2.2 i)).trans (diracDiffExpr_add_ae hw₁.1 hw₂.1 i))⟩

private lemma inDiracDomain_smul_witness {P Q : ℝ → ℂ} (c : ℂ) {y g : DiracHilbert}
    {u : Fin 2 → ℝ → ℂ} (hw : IsDiracDomainWitness P Q y u g) :
    IsDiracDomainWitness P Q (c • y) (fun i x ↦ c * u i x) (c • g) :=
  ⟨fun i ↦ (hw.1 i).const_smul c,
    fun i ↦ (Lp.coeFn_smul c (y.ofLp i)).trans ((hw.2.1 i).const_smul c),
    fun i ↦ (Lp.coeFn_smul c (g.ofLp i)).trans
      (((hw.2.2 i).const_smul c).trans (diracDiffExpr_smul_ae c hw.1 i))⟩

/-- The domain submodule $D(\mathbb{L}) \le \mathbb{H}$ of the maximal Dirac operator. -/
def diracDomainSubmodule (P Q : ℝ → ℂ) : Submodule ℂ DiracHilbert where
  carrier := {y | InDiracDomain P Q y}
  zero_mem' := by
    refine ⟨fun _ _ ↦ 0, 0,
      fun _ ↦ ((LipschitzWith.const (0 : ℂ)).lipschitzOnWith).absolutelyContinuousOnInterval,
      fun _ ↦ Lp.coeFn_zero ℂ 2 diracMeasure, fun i ↦ ?_⟩
    refine (Lp.coeFn_zero ℂ 2 diracMeasure).trans (Eventually.of_forall fun _ ↦ ?_)
    fin_cases i <;> simp
  add_mem' := by rintro _ _ ⟨_, _, hw₁⟩ ⟨_, _, hw₂⟩; exact ⟨_, _, inDiracDomain_add_witness hw₁ hw₂⟩
  smul_mem' := by rintro c _ ⟨_, _, hw⟩; exact ⟨_, _, inDiracDomain_smul_witness c hw⟩
theorem mem_diracDomainSubmodule_iff (P Q : ℝ → ℂ) (y : DiracHilbert) :
    y ∈ diracDomainSubmodule P Q ↔ InDiracDomain P Q y := Iff.rfl

private lemma diracMaximalApply_eq {P Q : ℝ → ℂ} (y : diracDomainSubmodule P Q)
    {u : Fin 2 → ℝ → ℂ} {g : DiracHilbert} (hw : IsDiracDomainWitness P Q y.1 u g) :
    Classical.choose (Classical.choose_spec y.2) = g := by
  exact inDiracDomain_output_unique (Classical.choose_spec (Classical.choose_spec y.2)) hw

/-- The maximal unbounded Dirac operator $\mathbb{L}\mathbf{y} = B \mathbf{y}' + V \mathbf{y}$ in
$\mathbb{H} = L_2(0, \pi) \oplus L_2(0, \pi)$ with domain
$D(\mathbb{L}) = \{\mathbf{y} \in W_1^1[0, \pi] \oplus W_1^1[0, \pi] : \mathbb{L}\mathbf{y} \in
\mathbb{H}\}$. -/
def diracMaximalOp (P Q : ℝ → ℂ) : DiracHilbert →ₗ.[ℂ] DiracHilbert where
  domain := diracDomainSubmodule P Q
  toFun :=
    { toFun := fun y ↦ Classical.choose (Classical.choose_spec y.2)
      map_add' := fun y₁ y₂ ↦ by
        obtain ⟨u₁, g₁, hw₁⟩ := y₁.2; obtain ⟨u₂, g₂, hw₂⟩ := y₂.2
        rw [diracMaximalApply_eq y₁ hw₁, diracMaximalApply_eq y₂ hw₂]
        exact diracMaximalApply_eq (y₁ + y₂) (inDiracDomain_add_witness hw₁ hw₂)
      map_smul' := fun c y ↦ by
        obtain ⟨u, g, hw⟩ := y.2
        have hw' := inDiracDomain_smul_witness c hw
        dsimp only [Pi.smul_apply, smul_eq_mul] at hw' ⊢
        rw [RingHom.id_apply, diracMaximalApply_eq y hw]
        exact diracMaximalApply_eq (c • y) hw' }

/-- The formally adjoint maximal Dirac operator $\mathbb{L}^*\mathbf{z} = B \mathbf{z}' +
V^* \mathbf{z}$ in $\mathbb{H}$, where $V^* = \begin{pmatrix} 0 & \bar{Q} \\ \bar{P} & 0
\end{pmatrix}$. -/
abbrev diracFormalAdjointOp (P Q : ℝ → ℂ) : DiracHilbert →ₗ.[ℂ] DiracHilbert :=
  diracMaximalOp (star ∘ Q) (star ∘ P)
theorem diracMaximalOp_domain (P Q : ℝ → ℂ) :
    (diracMaximalOp P Q).domain = diracDomainSubmodule P Q := rfl
theorem mem_diracMaximalOp_domain_iff (P Q : ℝ → ℂ) (y : DiracHilbert) :
    y ∈ (diracMaximalOp P Q).domain ↔ InDiracDomain P Q y := Iff.rfl

/-- Characterization of `diracMaximalOp P Q ⟨y, hy_mem⟩` via an AC representative `u`. -/
theorem diracMaximalOp_apply_eq {P Q : ℝ → ℂ} {y g : DiracHilbert}
    (hy_mem : y ∈ (diracMaximalOp P Q).domain) {u : Fin 2 → ℝ → ℂ}
    (hu : ∀ i, AbsolutelyContinuousOnInterval (u i) 0 Real.pi)
    (hy : ∀ i, (y.ofLp i : ℝ → ℂ) =ᵐ[diracMeasure] u i)
    (hg : ∀ i, (g.ofLp i : ℝ → ℂ) =ᵐ[diracMeasure] diracDiffExpr P Q u i) :
    diracMaximalOp P Q ⟨y, hy_mem⟩ = g := by
  exact diracMaximalApply_eq ⟨y, hy_mem⟩ ⟨hu, hy, hg⟩

/-- Every vector in the domain of `diracMaximalOp P Q` has both components in $W_1^1[0, \pi]$. -/
theorem memW11_of_mem_diracMaximalOp_domain {P Q : ℝ → ℂ} {y : DiracHilbert}
    (hy : y ∈ (diracMaximalOp P Q).domain) (i : Fin 2) : MemW11 (y.ofLp i) := by
  obtain ⟨u, _, hu, hyu, _⟩ := hy; exact ⟨u i, hu i, hyu i⟩

/-- **Lagrange's identity for the Dirac operator on $[0, \pi]$.**
For any $\mathbf{y} \in D(\mathbb{L})$ and $\mathbf{z} \in D(\mathbb{L}^*)$,
$\langle \mathbb{L}\mathbf{y}, \mathbf{z} \rangle - \langle \mathbf{y}, \mathbb{L}^*\mathbf{z}
\rangle = \bigl[-i y_1(x)\overline{z_1(x)} + i y_2(x)\overline{z_2(x)}\bigr]_0^\pi$. -/
theorem dirac_lagrange_identity {P Q : ℝ → ℂ} {y z : DiracHilbert}
    (hy : y ∈ (diracMaximalOp P Q).domain) (hz : z ∈ (diracFormalAdjointOp P Q).domain) :
    let hy0 := memW11_of_mem_diracMaximalOp_domain hy 0
    let hy1 := memW11_of_mem_diracMaximalOp_domain hy 1
    let hz0 := memW11_of_mem_diracMaximalOp_domain hz 0
    let hz1 := memW11_of_mem_diracMaximalOp_domain hz 1
    diracInner (diracMaximalOp P Q ⟨y, hy⟩) z -
      diracInner y (diracFormalAdjointOp P Q ⟨z, hz⟩) =
      (-Complex.I * tracePi hy0 * star (tracePi hz0) +
        Complex.I * tracePi hy1 * star (tracePi hz1)) -
      (-Complex.I * traceZero hy0 * star (traceZero hz0) +
        Complex.I * traceZero hy1 * star (traceZero hz1)) := by
  dsimp only
  obtain ⟨u, g, hu, hyu, hgu⟩ := (mem_diracMaximalOp_domain_iff P Q y).mp hy
  obtain ⟨v, h, hv, hzv, hhv⟩ := (mem_diracMaximalOp_domain_iff (star ∘ Q) (star ∘ P) z).mp hz
  rw [diracMaximalOp_apply_eq hy hu hyu hgu, diracMaximalOp_apply_eq hz hv hzv hhv,
    tracePi_eq_of_continuousOn _ (continuousOn_Icc_of_ac (hu 0)) (hyu 0),
    tracePi_eq_of_continuousOn _ (continuousOn_Icc_of_ac (hu 1)) (hyu 1),
    tracePi_eq_of_continuousOn _ (continuousOn_Icc_of_ac (hv 0)) (hzv 0),
    tracePi_eq_of_continuousOn _ (continuousOn_Icc_of_ac (hv 1)) (hzv 1),
    traceZero_eq_of_continuousOn _ (continuousOn_Icc_of_ac (hu 0)) (hyu 0),
    traceZero_eq_of_continuousOn _ (continuousOn_Icc_of_ac (hu 1)) (hyu 1),
    traceZero_eq_of_continuousOn _ (continuousOn_Icc_of_ac (hv 0)) (hzv 0),
    traceZero_eq_of_continuousOn _ (continuousOn_Icc_of_ac (hv 1)) (hzv 1),
    diracInner_eq_integral, diracInner_eq_integral,
    ← intervalIntegral.integral_sub (intervalIntegrable_diracInner_integrand g z)
      (intervalIntegrable_diracInner_integrand y h),
    ← integral_diracMeasure_eq_intervalIntegral]
  let Bnd : ℝ → ℂ := fun x ↦ -Complex.I * u 0 x * star (v 0 x) + Complex.I * u 1 x * star (v 1 x)
  have hBnd_ac : AbsolutelyContinuousOnInterval Bnd 0 Real.pi :=
    (((hu 0).const_smul (-Complex.I)).smul
      (lipschitzWith_star.comp_absolutelyContinuousOnInterval (hv 0))).add
      (((hu 1).const_smul Complex.I).smul
        (lipschitzWith_star.comp_absolutelyContinuousOnInterval (hv 1)))
  let Bnd' : ℝ → ℂ := fun x ↦
    -Complex.I * (deriv (u 0) x * star (v 0 x) + u 0 x * star (deriv (v 0) x)) +
      Complex.I * (deriv (u 1) x * star (v 1 x) + u 1 x * star (deriv (v 1) x))
  have hBnd_deriv : ∀ᵐ x, x ∈ uIoc 0 Real.pi → HasDerivAt Bnd (Bnd' x) x := by
    filter_upwards [(hu 0).boundedVariationOn.ae_differentiableAt_of_mem_uIcc,
      (hu 1).boundedVariationOn.ae_differentiableAt_of_mem_uIcc,
      (hv 0).boundedVariationOn.ae_differentiableAt_of_mem_uIcc,
      (hv 1).boundedVariationOn.ae_differentiableAt_of_mem_uIcc] with
      x hdu0 hdu1 hdv0 hdv1 hx_uIoc
    have hx_u : x ∈ uIcc 0 Real.pi := uIoc_subset_uIcc hx_uIoc
    refine ((((hdu0 hx_u).hasDerivAt.const_mul (-Complex.I)).mul (hdv0 hx_u).hasDerivAt.star).add
      (((hdu1 hx_u).hasDerivAt.const_mul Complex.I).mul (hdv1 hx_u).hasDerivAt.star)).congr_deriv ?_
    dsimp [Bnd']; ring
  have hftc := hBnd_ac.integral_eq_sub_of_ae_hasDerivAt hBnd_deriv
  rw [← integral_diracMeasure_eq_intervalIntegral] at hftc
  refine (integral_congr_ae ?_).trans hftc
  filter_upwards [hyu 0, hyu 1, hgu 0, hgu 1, hzv 0, hzv 1, hhv 0, hhv 1] with
    x hy0x hy1x hg0x hg1x hz0x hz1x hh0x hh1x
  rw [hy0x, hy1x, hg0x, hg1x, hz0x, hz1x, hh0x, hh1x]
  simp only [diracDiffExpr_zero, diracDiffExpr_one, Function.comp_apply,
    star_add, star_mul', star_neg, Complex.star_def, Complex.conj_I,
    RingHomCompTriple.comp_apply, RingHom.id_apply, Bnd']
  ring

/-! ### Solutions in $\mathbb{H}$, eigenfunctions, associated functions, and root functions -/

/-- A vector $\mathbf{y} \in \mathbb{H}$ is an $L_2$-domain solution of the Dirac system at
$\lambda$ if $\mathbf{y} \in D(\mathbb{L})$ and $\mathbb{L}\mathbf{y} = \lambda \mathbf{y}$. -/
def IsDiracSolution (P Q : ℝ → ℂ) (lam : ℂ) (y : DiracHilbert) : Prop :=
  ∃ hy : y ∈ (diracMaximalOp P Q).domain, diracMaximalOp P Q ⟨y, hy⟩ = lam • y
theorem isDiracSolution_iff (P Q : ℝ → ℂ) (lam : ℂ) (y : DiracHilbert) :
    IsDiracSolution P Q lam y ↔
      ∃ hy : y ∈ (diracMaximalOp P Q).domain, diracMaximalOp P Q ⟨y, hy⟩ = lam • y := Iff.rfl

/-- An $L_2$-domain solution of the formally adjoint Dirac system
$\mathbb{L}^*\mathbf{z} = \bar{\lambda}\mathbf{z}$ in $\mathbb{H}$. -/
abbrev IsAdjointDiracSolution (P Q : ℝ → ℂ) (lam : ℂ) (z : DiracHilbert) : Prop :=
  IsDiracSolution (star ∘ Q) (star ∘ P) (star lam) z

/-- Exact correspondence between operator solutions $\mathbb{L}\mathbf{y} = \lambda\mathbf{y}$ in
$\mathbb{H}$ and absolutely continuous solutions `IsDiracACSolution P Q lam u` on $[0, \pi]$. -/
theorem isDiracSolution_iff_exists_ac (P Q : ℝ → ℂ) (lam : ℂ) (y : DiracHilbert) :
    IsDiracSolution P Q lam y ↔ ∃ u : Fin 2 → ℝ → ℂ,
      ∃ huc : ∀ i, ContinuousOn (u i) (Icc 0 Real.pi),
        IsDiracACSolution P Q lam u ∧ y = ofContinuousOn u huc := by
  constructor
  · rintro ⟨hy_dom, hLy⟩
    obtain ⟨u, g, hu, hyu, hgu⟩ := (mem_diracMaximalOp_domain_iff P Q y).mp hy_dom
    rw [diracMaximalOp_apply_eq hy_dom hu hyu hgu] at hLy; subst hLy
    have huc : ∀ i, ContinuousOn (u i) (Icc 0 Real.pi) := fun i ↦ continuousOn_Icc_of_ac (hu i)
    refine ⟨u, huc, ⟨hu, ?_⟩, ?_⟩
    · filter_upwards [hyu 0, hyu 1, hgu 0, hgu 1,
        Lp.coeFn_smul lam (y.ofLp 0), Lp.coeFn_smul lam (y.ofLp 1)] with x hy0 hy1 hg0 hg1 hs0 hs1
      exact ⟨by simpa [diracDiffExpr_zero, hy0, hs0] using hg0.symm,
        by simpa [diracDiffExpr_one, hy1, hs1] using hg1.symm⟩
    · ext i : 1; exact Lp.ext_iff.mpr ((hyu i).trans (coeFn_ofContinuousOn1 (u i) (huc i)).symm)
  · rintro ⟨u, huc, ⟨hu, hae⟩, rfl⟩
    let y := ofContinuousOn u huc
    have hyu : ∀ i, (y.ofLp i : ℝ → ℂ) =ᵐ[diracMeasure] u i := coeFn_ofContinuousOn u huc
    have hgu : ∀ i, ((lam • y).ofLp i : ℝ → ℂ) =ᵐ[diracMeasure] diracDiffExpr P Q u i := fun i ↦ by
      refine (Lp.coeFn_smul lam (y.ofLp i)).trans ?_
      filter_upwards [hyu i, hae] with x hyx hx
      fin_cases i <;> dsimp at hyx ⊢
      · rw [hyx, ← hx.1]
      · rw [hyx, ← hx.2]
    have hdom : y ∈ (diracMaximalOp P Q).domain := ⟨u, lam • y, hu, hyu, hgu⟩
    exact ⟨hdom, diracMaximalOp_apply_eq hdom hu hyu hgu⟩

/-- Applying `conjSwapHilbert` maps any $L_2$-domain solution of the Dirac system for
$(P, Q, \lambda)$ to an $L_2$-domain solution for $(\bar{Q}, \bar{P}, \bar{\lambda})$. -/
theorem IsDiracSolution.conjSwapHilbert {P Q : ℝ → ℂ} {lam : ℂ} {y : DiracHilbert}
    (hy : IsDiracSolution P Q lam y) :
    IsDiracSolution (star ∘ Q) (star ∘ P) (star lam) (conjSwapHilbert y) := by
  obtain ⟨u, huc, hu_ac, rfl⟩ := (isDiracSolution_iff_exists_ac P Q lam y).mp hy
  have hP : star ∘ (star ∘ P) = P := funext fun x ↦ star_star (P x)
  have hQ : star ∘ (star ∘ Q) = Q := funext fun x ↦ star_star (Q x)
  have hu_ac' : IsDiracACSolution (star ∘ (star ∘ P)) (star ∘ (star ∘ Q)) (star (star lam)) u := by
    rwa [hP, hQ, star_star]
  exact (isDiracSolution_iff_exists_ac _ _ _ _).mpr
    ⟨fun i x ↦ star (u (1 - i) x), fun i ↦ continuous_star.comp_continuousOn (huc (1 - i)),
      isDiracACSolution_conjSwap hu_ac', conjSwapHilbert_ofContinuousOn huc⟩

/-- Applying `conjSwapHilbert` maps any $L_2$-domain solution of the formally adjoint Dirac system
back to an $L_2$-domain solution of the original Dirac system at $\lambda$. -/
theorem IsAdjointDiracSolution.conjSwapHilbert_isDiracSolution
    {P Q : ℝ → ℂ} {lam : ℂ} {z : DiracHilbert} (hz : IsAdjointDiracSolution P Q lam z) :
    IsDiracSolution P Q lam (conjSwapHilbert z) := by
  have h := IsDiracSolution.conjSwapHilbert hz
  have hP : star ∘ (star ∘ P) = P := funext fun x ↦ star_star (P x)
  have hQ : star ∘ (star ∘ Q) = Q := funext fun x ↦ star_star (Q x)
  rwa [hP, hQ, star_star] at h

/-- An eigenfunction of the maximal Dirac operator $\mathbb{L}$ corresponding to eigenvalue
$\lambda \in \mathbb{C}$: a nonzero vector $\mathbf{y} \in D(\mathbb{L})$ satisfying
$\mathbb{L}\mathbf{y} = \lambda \mathbf{y}$. -/
def IsEigenfunction (P Q : ℝ → ℂ) (lam : ℂ) (y : DiracHilbert) : Prop :=
  y ≠ 0 ∧ IsDiracSolution P Q lam y
theorem isEigenfunction_iff (P Q : ℝ → ℂ) (lam : ℂ) (y : DiracHilbert) :
    IsEigenfunction P Q lam y ↔ y ≠ 0 ∧ IsDiracSolution P Q lam y := Iff.rfl

/-- Every eigenfunction is nonzero. -/
theorem IsEigenfunction.ne_zero {P Q : ℝ → ℂ} {lam : ℂ} {y : DiracHilbert}
    (h : IsEigenfunction P Q lam y) : y ≠ 0 := h.1

/-- Every eigenfunction is an $L_2$-domain solution of the Dirac system. -/
theorem IsEigenfunction.isDiracSolution {P Q : ℝ → ℂ} {lam : ℂ} {y : DiracHilbert}
    (h : IsEigenfunction P Q lam y) : IsDiracSolution P Q lam y := h.2

/-- An associated function of order $l \ge 1$ of the maximal Dirac operator $\mathbb{L}$
corresponding to eigenvalue $\lambda \in \mathbb{C}$: the $l$-th vector $\mathbf{y}^{(l)}$ of a
Jordan chain $\mathbf{y}^{(0)}, \dots, \mathbf{y}^{(l)} \in D(\mathbb{L})$ starting at an
eigenfunction $\mathbf{y}^{(0)}$ for $\lambda$ with
$\mathbb{L}\mathbf{y}^{(j+1)} = \lambda \mathbf{y}^{(j+1)} + \mathbf{y}^{(j)}$ for $0 \le j < l$. -/
def IsAssociatedFunctionOfOrder (P Q : ℝ → ℂ) (lam : ℂ) (l : ℕ) (y : DiracHilbert) : Prop :=
  1 ≤ l ∧ ∃ chain : ℕ → DiracHilbert, chain l = y ∧ IsEigenfunction P Q lam (chain 0) ∧
    ∀ j < l, ∃ hj : chain (j + 1) ∈ (diracMaximalOp P Q).domain,
      diracMaximalOp P Q ⟨chain (j + 1), hj⟩ = lam • chain (j + 1) + chain j
theorem isAssociatedFunctionOfOrder_iff (P Q : ℝ → ℂ) (lam : ℂ) (l : ℕ) (y : DiracHilbert) :
    IsAssociatedFunctionOfOrder P Q lam l y ↔
      1 ≤ l ∧ ∃ chain : ℕ → DiracHilbert, chain l = y ∧ IsEigenfunction P Q lam (chain 0) ∧
        ∀ j < l, ∃ hj : chain (j + 1) ∈ (diracMaximalOp P Q).domain,
          diracMaximalOp P Q ⟨chain (j + 1), hj⟩ = lam • chain (j + 1) + chain j := Iff.rfl

/-- An associated function (of some order $l \ge 1$) of $\mathbb{L}$ for eigenvalue $\lambda$. -/
def IsAssociatedFunction (P Q : ℝ → ℂ) (lam : ℂ) (y : DiracHilbert) : Prop :=
  ∃ l, IsAssociatedFunctionOfOrder P Q lam l y
theorem isAssociatedFunction_iff (P Q : ℝ → ℂ) (lam : ℂ) (y : DiracHilbert) :
    IsAssociatedFunction P Q lam y ↔ ∃ l, IsAssociatedFunctionOfOrder P Q lam l y := Iff.rfl

/-- A generalized root function of $\mathbb{L}$ corresponding to eigenvalue $\lambda$: either an
eigenfunction or an associated function of some positive order. -/
def IsRootFunction (P Q : ℝ → ℂ) (lam : ℂ) (y : DiracHilbert) : Prop :=
  IsEigenfunction P Q lam y ∨ IsAssociatedFunction P Q lam y
theorem isRootFunction_iff (P Q : ℝ → ℂ) (lam : ℂ) (y : DiracHilbert) :
    IsRootFunction P Q lam y ↔ IsEigenfunction P Q lam y ∨ IsAssociatedFunction P Q lam y := Iff.rfl

/-- Adjoint eigenfunction of $\mathbb{L}^*$ corresponding to eigenvalue $\bar{\lambda}$. -/
abbrev IsAdjointEigenfunction (P Q : ℝ → ℂ) (lam : ℂ) (z : DiracHilbert) : Prop :=
  IsEigenfunction (star ∘ Q) (star ∘ P) (star lam) z
/-- Adjoint associated function of $\mathbb{L}^*$ corresponding to eigenvalue $\bar{\lambda}$. -/
abbrev IsAdjointAssociatedFunction (P Q : ℝ → ℂ) (lam : ℂ) (z : DiracHilbert) : Prop :=
  IsAssociatedFunction (star ∘ Q) (star ∘ P) (star lam) z
/-- Adjoint root function of $\mathbb{L}^*$ corresponding to eigenvalue $\bar{\lambda}$. -/
abbrev IsAdjointRootFunction (P Q : ℝ → ℂ) (lam : ℂ) (z : DiracHilbert) : Prop :=
  IsRootFunction (star ∘ Q) (star ∘ P) (star lam) z

/-- Linear independence of any Jordan chain $\mathbf{y}^{(0)}, \dots, \mathbf{y}^{(m)}$ starting at
an eigenfunction $\mathbf{y}^{(0)} \ne 0$: if $\sum_{j=0}^m c_j \mathbf{y}^{(j)} = 0$, then every
coefficient $c_j = 0$. -/
theorem jordanChain_coeffs_eq_zero {P Q : ℝ → ℂ} {lam : ℂ} {chain : ℕ → DiracHilbert}
    (h0 : IsEigenfunction P Q lam (chain 0)) :
    ∀ (m : ℕ),
      (∀ j < m, ∃ hj : chain (j + 1) ∈ (diracMaximalOp P Q).domain,
        diracMaximalOp P Q ⟨chain (j + 1), hj⟩ = lam • chain (j + 1) + chain j) →
      ∀ (c : ℕ → ℂ), (∑ j ∈ Finset.range (m + 1), c j • chain j) = 0 → ∀ j ≤ m, c j = 0 := by
  intro m
  induction m with
  | zero =>
    intro _ c hsum j hj; obtain rfl : j = 0 := Nat.le_zero.mp hj
    rw [Finset.sum_range_one] at hsum; exact (smul_eq_zero.mp hsum).resolve_right h0.ne_zero
  | succ m ih =>
    intro hstep c hsum
    let A := diracMaximalOp P Q
    obtain ⟨hdom0, hA0⟩ := h0.2
    have hdom_all : ∀ k ≤ m + 1, chain k ∈ A.domain := fun k hk ↦ by
      cases k with
      | zero => exact hdom0
      | succ k => exact (hstep k (Nat.lt_of_succ_le hk)).choose
    let sub : Fin (m + 2) → A.domain := fun j ↦ ⟨chain j, hdom_all j (Nat.le_of_lt_succ j.2)⟩
    have hsum_fin : ∑ j : Fin (m + 2), c j • chain j = 0 := by
      simpa only [Fin.sum_univ_eq_sum_range (fun j ↦ c j • chain j) (m + 2)] using hsum
    have hsub_sum : ∑ j : Fin (m + 2), c j • sub j = 0 :=
      Subtype.ext (by simpa [sub, Submodule.coe_sum] using hsum_fin)
    have hshift0 : ∑ k ∈ Finset.range (m + 1), c (k + 1) • chain k = 0 := by
      have hmap := congrArg A.toFun hsub_sum
      rw [map_zero, map_sum] at hmap
      have hdiff : ∑ j : Fin (m + 2), (c j • A (sub j) - lam • (c j • chain j)) = 0 := by
        rw [Finset.sum_sub_distrib, ← Finset.smul_sum, hsum_fin, smul_zero, sub_zero, ← hmap]
        exact Finset.sum_congr rfl fun j _ ↦ (LinearMap.map_smul A.toFun (c j) (sub j)).symm
      rw [Fin.sum_univ_succ] at hdiff
      have h0_term : c (0 : Fin (m + 2)) • A (sub 0) -
          lam • (c (0 : Fin (m + 2)) • chain (0 : Fin (m + 2))) = 0 := by
        have heq0 : A (sub 0) = A ⟨chain 0, hdom0⟩ := rfl
        rw [Fin.val_zero, heq0, hA0, smul_comm lam (c 0) (chain 0), sub_self]
      rw [h0_term, zero_add] at hdiff
      rw [← Fin.sum_univ_eq_sum_range, ← hdiff]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      obtain ⟨hdk, hAk⟩ := hstep k k.2
      have heqk : A (sub k.succ) = A ⟨chain (k + 1), hdk⟩ := rfl
      rw [Fin.val_succ, heqk, hAk, smul_add, smul_comm (c (k + 1)) lam (chain (k + 1)),
        add_sub_cancel_left]
    have hc_succ : ∀ k ≤ m, c (k + 1) = 0 :=
      ih (fun j hj ↦ hstep j (Nat.lt_succ_of_lt hj)) (fun k ↦ c (k + 1)) hshift0
    have hc0 : c 0 = 0 := by
      rw [Finset.sum_range_succ'] at hsum
      have hrest : (∑ k ∈ Finset.range (m + 1), c (k + 1) • chain (k + 1)) = 0 :=
        Finset.sum_eq_zero fun k hk ↦ by
          rw [hc_succ k (Nat.le_of_lt_succ (Finset.mem_range.mp hk)), zero_smul]
      rw [hrest, zero_add] at hsum; exact (smul_eq_zero.mp hsum).resolve_right h0.ne_zero
    intro j hj
    cases j with
    | zero => exact hc0
    | succ k => exact hc_succ k (Nat.le_of_succ_le_succ hj)

/-- Every associated function is nonzero. -/
theorem IsAssociatedFunction.ne_zero {P Q : ℝ → ℂ} {lam : ℂ} {y : DiracHilbert}
    (hy : IsAssociatedFunction P Q lam y) : y ≠ 0 := by
  obtain ⟨l, _, chain, rfl, h0, hstep⟩ := hy; intro hzero
  let c : ℕ → ℂ := fun j ↦ if j = l then 1 else 0
  have hsum : (∑ j ∈ Finset.range (l + 1), c j • chain j) = 0 :=
    Finset.sum_eq_zero fun j _ ↦ by by_cases hjl : j = l <;> simp [c, hjl, hzero]
  have hc1 := jordanChain_coeffs_eq_zero h0 l hstep c hsum l le_rfl
  simp [c] at hc1

/-- Every generalized root function is nonzero. -/
theorem IsRootFunction.ne_zero {P Q : ℝ → ℂ} {lam : ℂ} {y : DiracHilbert}
    (hy : IsRootFunction P Q lam y) : y ≠ 0 :=
  hy.elim IsEigenfunction.ne_zero IsAssociatedFunction.ne_zero

/-- No associated function of $\mathbb{L}$ (of order $l \ge 1$) can be an eigenfunction of
$\mathbb{L}$ for any spectral parameter $\mu \in \mathbb{C}$. -/
theorem IsAssociatedFunction.not_isEigenfunction {P Q : ℝ → ℂ} {lam : ℂ} {y : DiracHilbert}
    (hy : IsAssociatedFunction P Q lam y) (mu : ℂ) : ¬ IsEigenfunction P Q mu y := by
  obtain ⟨l, hl1, chain, rfl, h0, hstep⟩ := hy
  rintro ⟨_, hdom_mu, hA_mu⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hl1
  obtain ⟨hdom_step, hA_step⟩ := hstep k (Nat.lt_succ_self k)
  have hrel : (1 : ℂ) • chain k + (lam - mu) • chain (k + 1) = 0 := by
    rw [one_smul, sub_smul, add_sub_assoc', add_comm (chain k), ← hA_step, hA_mu, sub_self]
  let c : ℕ → ℂ := fun j ↦ if j = k then 1 else if j = k + 1 then lam - mu else 0
  have hsum : (∑ j ∈ Finset.range (k + 2), c j • chain j) = 0 := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    have hpre : (∑ x ∈ Finset.range k, c x • chain x) = 0 :=
      Finset.sum_eq_zero fun x hx ↦ by
        have hxk : x < k := Finset.mem_range.mp hx
        have hx1 : x ≠ k := hxk.ne
        have hx2 : x ≠ k + 1 := by omega
        simp [c, hx1, hx2]
    rw [hpre, zero_add]; simpa [c] using hrel
  have hc_zero := jordanChain_coeffs_eq_zero h0 (k + 1) hstep c hsum k (Nat.le_succ k)
  simp [c] at hc_zero

/-- Any root function of $\mathbb{L}$ that is not an associated function is an eigenfunction of
$\mathbb{L}$. -/
theorem IsRootFunction.isEigenfunction_of_not_isAssociatedFunction
    {P Q : ℝ → ℂ} {lam : ℂ} {y : DiracHilbert}
    (hroot : IsRootFunction P Q lam y) (hnot : ¬ IsAssociatedFunction P Q lam y) :
    IsEigenfunction P Q lam y :=
  hroot.resolve_right hnot

/-- If $\mathbf{y}$ is a generalized root function of $\mathbb{L}$ corresponding to $\lambda$, then
$\mathbf{y}$ is an associated function for some spectral parameter $\mu$ if and only if $\mathbf{y}$
is an associated function for $\lambda$. -/
theorem IsRootFunction.exists_isAssociatedFunction_iff
    {P Q : ℝ → ℂ} {lam : ℂ} {y : DiracHilbert} (hroot : IsRootFunction P Q lam y) :
    (∃ mu, IsAssociatedFunction P Q mu y) ↔ IsAssociatedFunction P Q lam y :=
  ⟨fun ⟨_, hmu⟩ ↦ hroot.resolve_left (hmu.not_isEigenfunction lam), fun h ↦ ⟨lam, h⟩⟩

end Papers.arxiv_2506_17102
