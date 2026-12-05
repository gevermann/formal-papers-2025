module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladislav Byankin, Aleksandr Tynda, Denis
   Sidorov, Aliona Dreglea, "Numerical solution of locally loaded Volterra integral equations",
   arXiv:2503.21452, https://arxiv.org/abs/2503.21452. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.IntegralEquation.Volterra.Resolvent
public import Mathlib.Analysis.Normed.Operator.Mul
public import Mathlib.Topology.ContinuousMap.Compact

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Topology.Order.ProjIcc

/-!
# Locally Loaded Volterra Integral Operators, Resolvent Kernels, and Load Reduction

This module formalizes the operator formulation and Volterra resolvent reduction for linear
locally loaded Volterra integral equations of the second kind under standard Lean axioms,
corresponding to Section 1 and the first part of Section 2 of Byankin, Tynda, Sidorov, and Dreglea
(`arXiv:2503.21452`):

* **Continuous-map restriction and extension helpers** (`restrictIcc`, `restrictIcc_def`,
  `restrictIcc_apply`, `iccExtend_restrictIcc`, `abs_iccExtend_le_norm`, `norm_restrictIcc_le`):
  conversions between functions continuous on $[t_0, T]$ and elements of the Banach space
  $C([t_0, T], \mathbb{R})$ together with supremum-norm bounds.
* **Locally loaded Volterra operator and equations** (`loadedVolterraFun`, `loadedVolterraCLM`,
  `IsLVIESolution`, `IsPlusLVIESolution`): the locally loaded operator
  $(Vx)(t) = a_0(t) x(t) + \sum_j a_j(t) x(t_j) - \lambda \int_{t_0}^t K(t, s) x(s)\,ds$ bundled as
  a continuous linear endomorphism of $C([t_0, T], \mathbb{R})$ with an explicit operator-norm
  bound, solution predicates for both sign conventions, and equivalence under division by a
  nonvanishing leading coefficient $a_0$.
* **Scalar iterated kernels and parametric resolvent series** (`iteratedKernel`,
  `resolventPartialSum`, `resolventKernel`): recursive scalar iterated kernels $K_{n + 1}(t, s)$,
  uniform convergence of the partial sums $\sum_{n = 0}^{N - 1} \lambda^{n + 1} K_{n + 1}(t, s)$ on
  $[t_0, T]^2$ and jointly on $[t_0, T]^2 \times [-R, R]$, joint continuity in $(t, s, \lambda)$,
  causal exponential estimates on $[t_0, t]$, and the exact closed-form evaluation for constant
  kernels.
* **Resolvent transform and reduction to a finite-rank loaded equation** (`resolventTransform`,
  `sub_lam_integral_eq_iff_resolventTransform`, `isLVIESolution_one_iff_resolventTransform`,
  `isPlusLVIESolution_one_iff_resolventTransform_neg`): the resolvent action
  $(\mathcal{R}_\lambda g)(t) = g(t) + \int_{t_0}^t R(t, s, \lambda) g(s)\,ds$, classical Volterra
  inversion on $C([t_0, T], \mathbb{R})$, and the exact equivalence between the normalized locally
  loaded Volterra integral equation and the purely algebraic-load equation
  $x(t) + \sum_j b_j(t, \lambda) x(t_j) = F(t, \lambda)$.

## Main declarations

* `Papers.arxiv_2503_21452.restrictIcc`, `Papers.arxiv_2503_21452.iccExtend_restrictIcc`,
  `Papers.arxiv_2503_21452.continuous_iccExtend`,
  `Papers.arxiv_2503_21452.continuousOn_iccExtend`,
  `Papers.arxiv_2503_21452.abs_apply_le_norm`, `Papers.arxiv_2503_21452.abs_iccExtend_le_norm`,
  `Papers.arxiv_2503_21452.norm_le_iff_forall_Icc`,
  `Papers.arxiv_2503_21452.norm_restrictIcc_le`.
* `Papers.arxiv_2503_21452.loadedVolterraFun`,
  `Papers.arxiv_2503_21452.continuousOn_loadedVolterraFun`,
  `Papers.arxiv_2503_21452.loadedVolterraCLM`,
  `Papers.arxiv_2503_21452.norm_loadedVolterraCLM_le`.
* `Papers.arxiv_2503_21452.IsLVIESolution`, `Papers.arxiv_2503_21452.IsPlusLVIESolution`,
  `Papers.arxiv_2503_21452.isPlusLVIESolution_iff_isLVIESolution_neg`,
  `Papers.arxiv_2503_21452.isLVIESolution_iff_loadedVolterraCLM_eq`,
  `Papers.arxiv_2503_21452.continuousOn_div_a0`,
  `Papers.arxiv_2503_21452.continuousOn_kernel_div_a0`,
  `Papers.arxiv_2503_21452.isLVIESolution_iff_div_a0`.
* `Papers.arxiv_2503_21452.iteratedKernel`, `Papers.arxiv_2503_21452.resolventPartialSum`,
  `Papers.arxiv_2503_21452.resolventKernel`,
  `Papers.arxiv_2503_21452.tendstoUniformlyOn_resolventPartialSum`,
  `Papers.arxiv_2503_21452.continuousOn_resolventKernel`,
  `Papers.arxiv_2503_21452.continuousOn_resolventKernel_triple`,
  `Papers.arxiv_2503_21452.continuous_resolventKernel_lam`,
  `Papers.arxiv_2503_21452.continuous_integral_resolventKernel_mul`,
  `Papers.arxiv_2503_21452.abs_resolventKernel_le_exp`,
  `Papers.arxiv_2503_21452.abs_integral_resolventKernel_le`,
  `Papers.arxiv_2503_21452.abs_integral_resolventKernel_mul_le`,
  `Papers.arxiv_2503_21452.resolventKernel_const`.
* `Papers.arxiv_2503_21452.resolventTransform`,
  `Papers.arxiv_2503_21452.continuousOn_resolventTransform`,
  `Papers.arxiv_2503_21452.continuous_resolventTransform_lam`,
  `Papers.arxiv_2503_21452.sub_lam_integral_eq_iff_resolventTransform`,
  `Papers.arxiv_2503_21452.isLVIESolution_one_iff_resolventTransform`,
  `Papers.arxiv_2503_21452.isPlusLVIESolution_one_iff_resolventTransform_neg`.

## Source correspondence

* Section 1 (`\label{eqv1:1}` and operator `V` in `template.tex`):
  `loadedVolterraFun`, `loadedVolterraCLM`, `IsLVIESolution`,
  `isLVIESolution_iff_loadedVolterraCLM_eq`.
* Section 2 (`\label{eqv2:1}`, nonvanishing-`a₀` normalization, and
  `\label{eqv2:3}` in `template.tex`):
  `IsPlusLVIESolution`, `isPlusLVIESolution_iff_isLVIESolution_neg`, `isLVIESolution_iff_div_a0`,
  `iteratedKernel`, `resolventPartialSum`, `resolventKernel`,
  `tendstoUniformlyOn_resolventPartialSum`, `continuousOn_resolventKernel`, `resolventTransform`,
  `isLVIESolution_one_iff_resolventTransform`,
  `isPlusLVIESolution_one_iff_resolventTransform_neg`.

## Formalization Notes

* Section 2 passes from equation `(1)` (`- λ ∫ K x`) to equation `(2)` (`+ λ ∫ K x`) and then
  writes the positive-sign resolvent series `R(t, s, λ) = ∑_{n ≥ 1} λ^n K_n(t, s)` in `(3)` when
  reducing `(2)` to `(4)`. With `+ λ ∫ K x` in `(2)`, the exact reduction requires `R(t, s, -λ)`,
  whereas `R(t, s, λ)` reduces `(1)`. Both `IsLVIESolution` (for `(1)`) and `IsPlusLVIESolution`
  (for `(2)`) are formalized together with their exact sign relation
  `isPlusLVIESolution_iff_isLVIESolution_neg` and respective reduction theorems.
-/

@[expose] public section

open Set Filter MeasureTheory intervalIntegral
open scoped Nat Topology Interval

namespace Papers.arxiv_2503_21452

/-! ### 1. Restriction, Clamped Extension, and Norm Helpers on `C(Set.Icc t₀ T, ℝ)` -/

/-- Restrict a real-valued function `g : ℝ → ℝ` that is continuous on `[t₀, T]` to an element of
the Banach space `C(Set.Icc t₀ T, ℝ)`. -/
def restrictIcc {t₀ T : ℝ} {g : ℝ → ℝ} (hg : ContinuousOn g (Icc t₀ T)) : C(Icc t₀ T, ℝ) :=
  ⟨(Icc t₀ T).domRestrict g, by exact hg.domRestrict⟩

/-- Definitional constructor characterization of `restrictIcc`. -/
theorem restrictIcc_def {t₀ T : ℝ} {g : ℝ → ℝ} (hg : ContinuousOn g (Icc t₀ T)) :
    restrictIcc hg = ⟨(Icc t₀ T).domRestrict g, by exact hg.domRestrict⟩ := rfl

@[simp, grind =]
theorem restrictIcc_apply {t₀ T : ℝ} {g : ℝ → ℝ} (hg : ContinuousOn g (Icc t₀ T))
    (t : Icc t₀ T) :
    restrictIcc hg t = g t.1 := rfl

@[simp, grind =]
theorem iccExtend_restrictIcc {t₀ T : ℝ} (ht₀T : t₀ ≤ T) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Icc t₀ T)) {s : ℝ} (hs : s ∈ Icc t₀ T) :
    IccExtend ht₀T (restrictIcc hg) s = g s := by
  rw [IccExtend_of_mem ht₀T _ hs, restrictIcc_apply]

/-- Continuity of the clamped extension `Set.IccExtend ht₀T x` on `ℝ` for any
`x : C(Set.Icc t₀ T, ℝ)`. -/
theorem continuous_iccExtend {t₀ T : ℝ} (ht₀T : t₀ ≤ T) (x : C(Icc t₀ T, ℝ)) :
    Continuous (IccExtend ht₀T x) :=
  x.continuous.Icc_extend'

/-- Continuity of `Set.IccExtend ht₀T x` restricted to `[t₀, T]`. -/
theorem continuousOn_iccExtend {t₀ T : ℝ} (ht₀T : t₀ ≤ T) (x : C(Icc t₀ T, ℝ)) :
    ContinuousOn (IccExtend ht₀T x) (Icc t₀ T) :=
  (continuous_iccExtend ht₀T x).continuousOn

@[simp, grind =]
theorem restrictIcc_iccExtend {t₀ T : ℝ} (ht₀T : t₀ ≤ T) (x : C(Icc t₀ T, ℝ)) :
    restrictIcc (continuousOn_iccExtend ht₀T x) = x := by
  ext t; simp [restrictIcc_apply, IccExtend_val]

/-- Pointwise evaluation bound for `x : C(Set.Icc t₀ T, ℝ)`. -/
theorem abs_apply_le_norm {t₀ T : ℝ} (x : C(Icc t₀ T, ℝ)) (t : Icc t₀ T) :
    |x t| ≤ ‖x‖ :=
  x.norm_coe_le_norm t

/-- Pointwise bound for the clamped extension `Set.IccExtend ht₀T x` at every `s : ℝ`. -/
theorem abs_iccExtend_le_norm {t₀ T : ℝ} (ht₀T : t₀ ≤ T) (x : C(Icc t₀ T, ℝ)) (s : ℝ) :
    |IccExtend ht₀T x s| ≤ ‖x‖ := by
  rw [IccExtend_apply]; exact x.norm_coe_le_norm _

/-- Supremum-norm characterization on `C(Set.Icc t₀ T, ℝ)` when `t₀ ≤ T`: `‖x‖ ≤ C` holds if and
only if `|x ⟨t, ht⟩| ≤ C` for every `t ∈ [t₀, T]`. -/
theorem norm_le_iff_forall_Icc {t₀ T : ℝ} (ht₀T : t₀ ≤ T) (x : C(Icc t₀ T, ℝ)) {C : ℝ} :
    ‖x‖ ≤ C ↔ ∀ t (ht : t ∈ Icc t₀ T), |x ⟨t, ht⟩| ≤ C := by
  have : Nonempty (Icc t₀ T) := ⟨⟨t₀, left_mem_Icc.2 ht₀T⟩⟩
  rw [ContinuousMap.norm_le_of_nonempty]
  exact ⟨fun h t ht ↦ h ⟨t, ht⟩, fun h ⟨t, ht⟩ ↦ h t ht⟩

/-- Supremum-norm bound for `restrictIcc hg` from a nonnegative pointwise bound on `[t₀, T]`. -/
theorem norm_restrictIcc_le {t₀ T C : ℝ} {g : ℝ → ℝ} (hg : ContinuousOn g (Icc t₀ T))
    (hC0 : 0 ≤ C) (hC : ∀ t ∈ Icc t₀ T, |g t| ≤ C) :
    ‖restrictIcc hg‖ ≤ C :=
  (ContinuousMap.norm_le _ hC0).2 fun t ↦ hC t.1 t.2

/-! ### 2. Locally Loaded Volterra Operator and Equations -/

/-- Unbundled locally loaded Volterra operator acting on `x : C(Set.Icc t₀ T, ℝ)` at `t : ℝ`:
`a₀(t) x̃(t) + ∑ j, a_j(t) x̃(t_j) - λ ∫ s in t₀..t, K(t, s) x̃(s) ds`, where
`x̃ = Set.IccExtend ht₀T x`. -/
noncomputable def loadedVolterraFun {t₀ T : ℝ} (ht₀T : t₀ ≤ T) {k : ℕ} (tNodes : Fin k → ℝ)
    (a₀ : ℝ → ℝ) (a : Fin k → ℝ → ℝ) (K : ℝ → ℝ → ℝ) (lam : ℝ)
    (x : C(Icc t₀ T, ℝ)) (t : ℝ) : ℝ :=
  a₀ t * IccExtend ht₀T x t + (∑ j, a j t * IccExtend ht₀T x (tNodes j)) -
    lam * ∫ s in t₀..t, K t s * IccExtend ht₀T x s

/-- Function-level definitional equation for `loadedVolterraFun`. -/
theorem loadedVolterraFun_def {t₀ T : ℝ} (ht₀T : t₀ ≤ T) {k : ℕ} (tNodes : Fin k → ℝ)
    (a₀ : ℝ → ℝ) (a : Fin k → ℝ → ℝ) (K : ℝ → ℝ → ℝ) (lam : ℝ) (x : C(Icc t₀ T, ℝ)) :
    loadedVolterraFun ht₀T tNodes a₀ a K lam x = fun t ↦
      a₀ t * IccExtend ht₀T x t + (∑ j, a j t * IccExtend ht₀T x (tNodes j)) -
        lam * ∫ s in t₀..t, K t s * IccExtend ht₀T x s := rfl

@[grind =]
theorem loadedVolterraFun_apply {t₀ T : ℝ} (ht₀T : t₀ ≤ T) {k : ℕ} (tNodes : Fin k → ℝ)
    (a₀ : ℝ → ℝ) (a : Fin k → ℝ → ℝ) (K : ℝ → ℝ → ℝ) (lam : ℝ)
    (x : C(Icc t₀ T, ℝ)) (t : ℝ) :
    loadedVolterraFun ht₀T tNodes a₀ a K lam x t =
      a₀ t * IccExtend ht₀T x t + (∑ j, a j t * IccExtend ht₀T x (tNodes j)) -
        lam * ∫ s in t₀..t, K t s * IccExtend ht₀T x s := rfl

private noncomputable def scalarKernelCLM (K : ℝ → ℝ → ℝ) : ℝ → ℝ → ℝ →L[ℝ] ℝ :=
  fun u v ↦ ContinuousLinearMap.lsmul ℝ ℝ (K u v)

private lemma continuousOn_scalarKernelCLM {a b : ℝ} {K : ℝ → ℝ → ℝ}
    (hK : ContinuousOn K.uncurry (Icc a b ×ˢ Icc a b)) :
    ContinuousOn (scalarKernelCLM K).uncurry (Icc a b ×ˢ Icc a b) :=
  (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ).continuous.comp_continuousOn hK

private lemma norm_scalarKernelCLM (K : ℝ → ℝ → ℝ) (u v : ℝ) :
    ‖scalarKernelCLM K u v‖ = |K u v| := by
  simp [scalarKernelCLM, Real.norm_eq_abs]

private lemma volterraOp_scalarKernelCLM_apply (K : ℝ → ℝ → ℝ) (a : ℝ) (u : ℝ → ℝ) (t : ℝ) :
    MeasureTheory.volterraOp (scalarKernelCLM K) a u t = ∫ s in a..t, K t s * u s := by
  rw [MeasureTheory.volterraOp_apply]; rfl

@[simp, grind =]
theorem loadedVolterraFun_zero {t₀ T : ℝ} (ht₀T : t₀ ≤ T) {k : ℕ} (tNodes : Fin k → ℝ)
    (a₀ : ℝ → ℝ) (a : Fin k → ℝ → ℝ) (K : ℝ → ℝ → ℝ) (lam : ℝ) (t : ℝ) :
    loadedVolterraFun ht₀T tNodes a₀ a K lam 0 t = 0 := by
  simp [loadedVolterraFun, IccExtend_apply]

/-- Scalar-multiplication linearity of `loadedVolterraFun`. -/
theorem loadedVolterraFun_smul {t₀ T : ℝ} (ht₀T : t₀ ≤ T) {k : ℕ} (tNodes : Fin k → ℝ)
    (a₀ : ℝ → ℝ) (a : Fin k → ℝ → ℝ) (K : ℝ → ℝ → ℝ) (lam c : ℝ)
    (x : C(Icc t₀ T, ℝ)) (t : ℝ) :
    loadedVolterraFun ht₀T tNodes a₀ a K lam (c • x) t =
      c * loadedVolterraFun ht₀T tNodes a₀ a K lam x t := by
  have hext : IccExtend ht₀T (c • x) = fun s ↦ c * IccExtend ht₀T x s := by
    ext s; simp [IccExtend_apply]
  have hint : (∫ s in t₀..t, K t s * (c * IccExtend ht₀T x s)) =
      c * ∫ s in t₀..t, K t s * IccExtend ht₀T x s := by
    have hrew : (fun s ↦ K t s * (c * IccExtend ht₀T x s)) =
        fun s ↦ c * (K t s * IccExtend ht₀T x s) := by ext s; ring
    rw [hrew, intervalIntegral.integral_const_mul]
  have hsum : (∑ j, a j t * (c * IccExtend ht₀T x (tNodes j))) =
      c * ∑ j, a j t * IccExtend ht₀T x (tNodes j) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  simp only [loadedVolterraFun_apply, hext, hint, hsum]; ring

/-- Additivity of `loadedVolterraFun` on `[t₀, T]` when `K` is jointly continuous on
`[t₀, T] × [t₀, T]`. -/
theorem loadedVolterraFun_add {t₀ T : ℝ} (ht₀T : t₀ ≤ T) {k : ℕ} (tNodes : Fin k → ℝ)
    (a₀ : ℝ → ℝ) (a : Fin k → ℝ → ℝ) {K : ℝ → ℝ → ℝ}
    (hK : ContinuousOn K.uncurry (Icc t₀ T ×ˢ Icc t₀ T)) (lam : ℝ)
    (x y : C(Icc t₀ T, ℝ)) {t : ℝ} (ht : t ∈ Icc t₀ T) :
    loadedVolterraFun ht₀T tNodes a₀ a K lam (x + y) t =
      loadedVolterraFun ht₀T tNodes a₀ a K lam x t +
        loadedVolterraFun ht₀T tNodes a₀ a K lam y t := by
  have hext : IccExtend ht₀T (x + y) = IccExtend ht₀T x + IccExtend ht₀T y := by
    ext s; simp [IccExtend_apply]
  have hint : (∫ s in t₀..t, K t s * IccExtend ht₀T (x + y) s) =
      (∫ s in t₀..t, K t s * IccExtend ht₀T x s) +
        ∫ s in t₀..t, K t s * IccExtend ht₀T y s := by
    rw [hext, ← volterraOp_scalarKernelCLM_apply, ← volterraOp_scalarKernelCLM_apply,
      ← volterraOp_scalarKernelCLM_apply]
    exact MeasureTheory.volterraOp_add ht₀T (continuousOn_scalarKernelCLM hK)
      (continuousOn_iccExtend ht₀T x) (continuousOn_iccExtend ht₀T y) ht
  simp only [loadedVolterraFun_apply, hint]
  have hpt : ∀ s, IccExtend ht₀T (x + y) s = IccExtend ht₀T x s + IccExtend ht₀T y s :=
    fun s ↦ by simp [IccExtend_apply]
  simp only [hpt, mul_add, Finset.sum_add_distrib]; ring

/-- Subtraction compatibility of `loadedVolterraFun` on `[t₀, T]` for continuous `K`. -/
theorem loadedVolterraFun_sub {t₀ T : ℝ} (ht₀T : t₀ ≤ T) {k : ℕ} (tNodes : Fin k → ℝ)
    (a₀ : ℝ → ℝ) (a : Fin k → ℝ → ℝ) {K : ℝ → ℝ → ℝ}
    (hK : ContinuousOn K.uncurry (Icc t₀ T ×ˢ Icc t₀ T)) (lam : ℝ)
    (x y : C(Icc t₀ T, ℝ)) {t : ℝ} (ht : t ∈ Icc t₀ T) :
    loadedVolterraFun ht₀T tNodes a₀ a K lam (x - y) t =
      loadedVolterraFun ht₀T tNodes a₀ a K lam x t -
        loadedVolterraFun ht₀T tNodes a₀ a K lam y t := by
  rw [sub_eq_add_neg, loadedVolterraFun_add ht₀T tNodes a₀ a hK lam x (-y) ht]
  have hneg : (-y : C(Icc t₀ T, ℝ)) = (-1 : ℝ) • y := by ext s; simp
  rw [hneg, loadedVolterraFun_smul]; ring

/-- Continuity of `loadedVolterraFun` on `[t₀, T]` when `a₀`, each `a j`, and `K` are continuous on
`[t₀, T]` (respectively `[t₀, T] × [t₀, T]`). -/
theorem continuousOn_loadedVolterraFun {t₀ T : ℝ} (ht₀T : t₀ ≤ T) {k : ℕ} (tNodes : Fin k → ℝ)
    {a₀ : ℝ → ℝ} (ha₀ : ContinuousOn a₀ (Icc t₀ T))
    {a : Fin k → ℝ → ℝ} (ha : ∀ j, ContinuousOn (a j) (Icc t₀ T))
    {K : ℝ → ℝ → ℝ} (hK : ContinuousOn K.uncurry (Icc t₀ T ×ˢ Icc t₀ T))
    (lam : ℝ) (x : C(Icc t₀ T, ℝ)) :
    ContinuousOn (loadedVolterraFun ht₀T tNodes a₀ a K lam x) (Icc t₀ T) := by
  have hx : ContinuousOn (IccExtend ht₀T x) (Icc t₀ T) := continuousOn_iccExtend ht₀T x
  have h2 : ContinuousOn (fun t ↦ ∑ j, a j t * IccExtend ht₀T x (tNodes j)) (Icc t₀ T) :=
    continuousOn_finsetSum _ fun j _ ↦ (ha j).mul continuousOn_const
  have h3 : ContinuousOn (fun t ↦ ∫ s in t₀..t, K t s * IccExtend ht₀T x s) (Icc t₀ T) :=
    (MeasureTheory.continuousOn_volterraOp ht₀T (continuousOn_scalarKernelCLM hK) hx).congr
      fun t _ ↦ (volterraOp_scalarKernelCLM_apply K t₀ _ t).symm
  exact ((ha₀.mul hx).add h2).sub (continuousOn_const.mul h3)

/-- Pointwise operator-norm bound for `loadedVolterraFun`: if `|a₀| ≤ A₀`, `|a j| ≤ A j`, and
`|K| ≤ M` on `[t₀, T]`, then `|(Vx)(t)| ≤ (A₀ + ∑ j, A j + |λ| * M * (T - t₀)) * ‖x‖` for every
`t ∈ [t₀, T]`. -/
theorem abs_loadedVolterraFun_le {t₀ T : ℝ} (ht₀T : t₀ ≤ T) {k : ℕ} (tNodes : Fin k → ℝ)
    {a₀ : ℝ → ℝ} {A₀ : ℝ} (ha₀ : ∀ t ∈ Icc t₀ T, |a₀ t| ≤ A₀)
    {a : Fin k → ℝ → ℝ} {A : Fin k → ℝ} (ha : ∀ j, ∀ t ∈ Icc t₀ T, |a j t| ≤ A j)
    {K : ℝ → ℝ → ℝ} {M : ℝ} (hKM : ∀ t ∈ Icc t₀ T, ∀ s ∈ Icc t₀ T, |K t s| ≤ M)
    (lam : ℝ) (x : C(Icc t₀ T, ℝ)) {t : ℝ} (ht : t ∈ Icc t₀ T) :
    |loadedVolterraFun ht₀T tNodes a₀ a K lam x t| ≤
      (A₀ + (∑ j, A j) + |lam| * M * (T - t₀)) * ‖x‖ := by
  have ht₀_mem : t₀ ∈ Icc t₀ T := left_mem_Icc.2 ht₀T
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hKM t₀ ht₀_mem t₀ ht₀_mem)
  have hsub : uIcc t₀ t ⊆ Icc t₀ T := uIcc_of_le ht.1 ▸ Icc_subset_Icc_right ht.2
  have hint_le : |∫ s in t₀..t, K t s * IccExtend ht₀T x s| ≤ M * (T - t₀) * ‖x‖ := by
    have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (C := M * ‖x‖) fun s hs ↦ by
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (hKM t ht s (hsub (uIoc_subset_uIcc hs)))
        (abs_iccExtend_le_norm ht₀T x s) (abs_nonneg _) hM0
    rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 ht.1)] at h1
    calc |∫ s in t₀..t, K t s * IccExtend ht₀T x s|
        ≤ M * ‖x‖ * (t - t₀) := h1
      _ ≤ M * ‖x‖ * (T - t₀) :=
          mul_le_mul_of_nonneg_left (sub_le_sub_right ht.2 t₀) (mul_nonneg hM0 (norm_nonneg x))
      _ = M * (T - t₀) * ‖x‖ := by ring
  have hterm0 : |a₀ t * IccExtend ht₀T x t| ≤ A₀ * ‖x‖ := by
    rw [abs_mul]
    exact mul_le_mul (ha₀ t ht) (abs_iccExtend_le_norm ht₀T x t) (abs_nonneg _)
      ((abs_nonneg _).trans (ha₀ t ht))
  have hterms : |∑ j, a j t * IccExtend ht₀T x (tNodes j)| ≤ (∑ j, A j) * ‖x‖ := by
    rw [Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
    rw [abs_mul]
    exact mul_le_mul (ha j t ht) (abs_iccExtend_le_norm ht₀T x (tNodes j)) (abs_nonneg _)
      ((abs_nonneg _).trans (ha j t ht))
  have htermK : |lam * ∫ s in t₀..t, K t s * IccExtend ht₀T x s| ≤
      |lam| * M * (T - t₀) * ‖x‖ := by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left hint_le (abs_nonneg lam)).trans_eq (by ring)
  rw [loadedVolterraFun_apply]
  calc |a₀ t * IccExtend ht₀T x t + (∑ j, a j t * IccExtend ht₀T x (tNodes j)) -
          lam * ∫ s in t₀..t, K t s * IccExtend ht₀T x s|
      ≤ |a₀ t * IccExtend ht₀T x t| + |∑ j, a j t * IccExtend ht₀T x (tNodes j)| +
          |lam * ∫ s in t₀..t, K t s * IccExtend ht₀T x s| :=
        (abs_sub _ _).trans (add_le_add_left (abs_add_le _ _) _)
    _ ≤ A₀ * ‖x‖ + (∑ j, A j) * ‖x‖ + |lam| * M * (T - t₀) * ‖x‖ :=
        add_le_add (add_le_add hterm0 hterms) htermK
    _ = (A₀ + (∑ j, A j) + |lam| * M * (T - t₀)) * ‖x‖ := by ring

/-- The locally loaded Volterra operator bundled as a continuous linear endomorphism
`C(Set.Icc t₀ T, ℝ) →L[ℝ] C(Set.Icc t₀ T, ℝ)`. -/
noncomputable def loadedVolterraCLM {t₀ T : ℝ} (ht₀T : t₀ ≤ T) {k : ℕ} (tNodes : Fin k → ℝ)
    {a₀ : ℝ → ℝ} (ha₀ : ContinuousOn a₀ (Icc t₀ T))
    {a : Fin k → ℝ → ℝ} (ha : ∀ j, ContinuousOn (a j) (Icc t₀ T))
    {K : ℝ → ℝ → ℝ} (hK : ContinuousOn K.uncurry (Icc t₀ T ×ˢ Icc t₀ T))
    (lam : ℝ) : C(Icc t₀ T, ℝ) →L[ℝ] C(Icc t₀ T, ℝ) :=
  let ha₀_cm := restrictIcc ha₀
  let ha_cm := fun j ↦ restrictIcc (ha j)
  let hK_cm : C(Icc t₀ T × Icc t₀ T, ℝ) :=
    ⟨fun p ↦ K p.1.1 p.2.1,
      hK.comp_continuous (continuous_subtype_val.prodMap continuous_subtype_val)
        fun p ↦ ⟨p.1.2, p.2.2⟩⟩
  LinearMap.mkContinuous
    { toFun := fun x ↦ restrictIcc (continuousOn_loadedVolterraFun ht₀T tNodes ha₀ ha hK lam x)
      map_add' := fun x y ↦ by
        ext t; simpa [restrictIcc_apply] using loadedVolterraFun_add ht₀T tNodes a₀ a hK lam x y t.2
      map_smul' := fun c x ↦ by
        ext t
        simpa [restrictIcc_apply] using loadedVolterraFun_smul ht₀T tNodes a₀ a K lam c x t.1 }
    (‖ha₀_cm‖ + (∑ j, ‖ha_cm j‖) + |lam| * ‖hK_cm‖ * (T - t₀))
    fun x ↦ by
      have hC0 : 0 ≤ (‖ha₀_cm‖ + (∑ j, ‖ha_cm j‖) + |lam| * ‖hK_cm‖ * (T - t₀)) * ‖x‖ := by
        have hdt : 0 ≤ T - t₀ := sub_nonneg.2 ht₀T
        positivity
      refine (ContinuousMap.norm_le _ hC0).2 fun t ↦ ?_
      change |restrictIcc (continuousOn_loadedVolterraFun ht₀T tNodes ha₀ ha hK lam x) t| ≤ _
      rw [restrictIcc_apply]
      exact abs_loadedVolterraFun_le ht₀T tNodes
        (fun s hs ↦ ha₀_cm.norm_coe_le_norm ⟨s, hs⟩)
        (fun j s hs ↦ (ha_cm j).norm_coe_le_norm ⟨s, hs⟩)
        (fun u hu v hv ↦ hK_cm.norm_coe_le_norm (⟨u, hu⟩, ⟨v, hv⟩)) lam x t.2

@[simp, grind =]
theorem loadedVolterraCLM_apply {t₀ T : ℝ} (ht₀T : t₀ ≤ T) {k : ℕ} (tNodes : Fin k → ℝ)
    {a₀ : ℝ → ℝ} (ha₀ : ContinuousOn a₀ (Icc t₀ T))
    {a : Fin k → ℝ → ℝ} (ha : ∀ j, ContinuousOn (a j) (Icc t₀ T))
    {K : ℝ → ℝ → ℝ} (hK : ContinuousOn K.uncurry (Icc t₀ T ×ˢ Icc t₀ T))
    (lam : ℝ) (x : C(Icc t₀ T, ℝ)) (t : Icc t₀ T) :
    loadedVolterraCLM ht₀T tNodes ha₀ ha hK lam x t =
      loadedVolterraFun ht₀T tNodes a₀ a K lam x t.1 := rfl

/-- Explicit operator-norm bound on `loadedVolterraCLM` via `ContinuousMap.norm_le`: if
`|a₀| ≤ A₀`, `|a j| ≤ A j`, and `|K| ≤ M` on `[t₀, T]`, then
`‖loadedVolterraCLM ...‖ ≤ A₀ + (∑ j, A j) + |lam| * M * (T - t₀)`. -/
theorem norm_loadedVolterraCLM_le {t₀ T : ℝ} (ht₀T : t₀ ≤ T) {k : ℕ} (tNodes : Fin k → ℝ)
    {a₀ : ℝ → ℝ} (ha₀ : ContinuousOn a₀ (Icc t₀ T)) {A₀ : ℝ}
    (hA₀ : ∀ t ∈ Icc t₀ T, |a₀ t| ≤ A₀)
    {a : Fin k → ℝ → ℝ} (ha : ∀ j, ContinuousOn (a j) (Icc t₀ T)) {A : Fin k → ℝ}
    (hA : ∀ j, ∀ t ∈ Icc t₀ T, |a j t| ≤ A j)
    {K : ℝ → ℝ → ℝ} (hK : ContinuousOn K.uncurry (Icc t₀ T ×ˢ Icc t₀ T)) {M : ℝ}
    (hKM : ∀ t ∈ Icc t₀ T, ∀ s ∈ Icc t₀ T, |K t s| ≤ M) (lam : ℝ) :
    ‖loadedVolterraCLM ht₀T tNodes ha₀ ha hK lam‖ ≤
      A₀ + (∑ j, A j) + |lam| * M * (T - t₀) := by
  have ht₀_mem : t₀ ∈ Icc t₀ T := left_mem_Icc.2 ht₀T
  have hA₀0 : 0 ≤ A₀ := (abs_nonneg _).trans (hA₀ t₀ ht₀_mem)
  have hsum0 : 0 ≤ ∑ j, A j := Finset.sum_nonneg fun j _ ↦ (abs_nonneg _).trans (hA j t₀ ht₀_mem)
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hKM t₀ ht₀_mem t₀ ht₀_mem)
  have hdt : 0 ≤ T - t₀ := sub_nonneg.2 ht₀T
  have hB0 : 0 ≤ A₀ + (∑ j, A j) + |lam| * M * (T - t₀) := by positivity
  refine ContinuousLinearMap.opNorm_le_bound _ hB0 fun x ↦ ?_
  refine (ContinuousMap.norm_le _ (mul_nonneg hB0 (norm_nonneg x))).2 fun t ↦ ?_
  rw [Real.norm_eq_abs, loadedVolterraCLM_apply]
  exact abs_loadedVolterraFun_le ht₀T tNodes hA₀ hA hKM lam x t.2

/-- Predicate expressing that `x : C(Set.Icc t₀ T, ℝ)` solves the locally loaded Volterra integral
equation `a₀(t) x(t) + ∑ j, a_j(t) x̃(t_j) = λ ∫ s in t₀..t, K(t, s) x̃(s) ds + f(t)` on `[t₀, T]`.
-/
def IsLVIESolution {t₀ T : ℝ} (ht₀T : t₀ ≤ T) {k : ℕ} (tNodes : Fin k → ℝ)
    (a₀ : ℝ → ℝ) (a : Fin k → ℝ → ℝ) (K : ℝ → ℝ → ℝ) (f : ℝ → ℝ) (lam : ℝ)
    (x : C(Icc t₀ T, ℝ)) : Prop :=
  ∀ t : Icc t₀ T,
    a₀ t.1 * x t + (∑ j, a j t.1 * IccExtend ht₀T x (tNodes j)) =
      lam * (∫ s in t₀..t.1, K t.1 s * IccExtend ht₀T x s) + f t.1

@[simp, grind =]
theorem isLVIESolution_iff {t₀ T : ℝ} {ht₀T : t₀ ≤ T} {k : ℕ} {tNodes : Fin k → ℝ}
    {a₀ : ℝ → ℝ} {a : Fin k → ℝ → ℝ} {K : ℝ → ℝ → ℝ} {f : ℝ → ℝ} {lam : ℝ}
    {x : C(Icc t₀ T, ℝ)} :
    IsLVIESolution ht₀T tNodes a₀ a K f lam x ↔
      ∀ t : Icc t₀ T,
        a₀ t.1 * x t + (∑ j, a j t.1 * IccExtend ht₀T x (tNodes j)) =
          lam * (∫ s in t₀..t.1, K t.1 s * IccExtend ht₀T x s) + f t.1 := Iff.rfl

/-- When all load points `tNodes j` lie in `[t₀, T]`, `IsLVIESolution` evaluates `x` directly at
the subtype points `⟨tNodes j, htNodes j⟩`. -/
theorem isLVIESolution_iff_of_mem_Icc {t₀ T : ℝ} {ht₀T : t₀ ≤ T} {k : ℕ} {tNodes : Fin k → ℝ}
    (htNodes : ∀ j, tNodes j ∈ Icc t₀ T)
    {a₀ : ℝ → ℝ} {a : Fin k → ℝ → ℝ} {K : ℝ → ℝ → ℝ} {f : ℝ → ℝ} {lam : ℝ}
    {x : C(Icc t₀ T, ℝ)} :
    IsLVIESolution ht₀T tNodes a₀ a K f lam x ↔
      ∀ t : Icc t₀ T,
        a₀ t.1 * x t + (∑ j, a j t.1 * x ⟨tNodes j, htNodes j⟩) =
          lam * (∫ s in t₀..t.1, K t.1 s * IccExtend ht₀T x s) + f t.1 := by
  rw [isLVIESolution_iff]
  refine forall_congr' fun t ↦ ?_
  have hsum : (∑ j, a j t.1 * IccExtend ht₀T x (tNodes j)) =
      ∑ j, a j t.1 * x ⟨tNodes j, htNodes j⟩ :=
    Finset.sum_congr rfl fun j _ ↦ by rw [IccExtend_of_mem ht₀T x (htNodes j)]
  rw [hsum]

/-- Operator-form characterization `Vx = f` in `C(Set.Icc t₀ T, ℝ)` of `IsLVIESolution`. -/
theorem isLVIESolution_iff_loadedVolterraCLM_eq {t₀ T : ℝ} (ht₀T : t₀ ≤ T) {k : ℕ}
    (tNodes : Fin k → ℝ)
    {a₀ : ℝ → ℝ} (ha₀ : ContinuousOn a₀ (Icc t₀ T))
    {a : Fin k → ℝ → ℝ} (ha : ∀ j, ContinuousOn (a j) (Icc t₀ T))
    {K : ℝ → ℝ → ℝ} (hK : ContinuousOn K.uncurry (Icc t₀ T ×ˢ Icc t₀ T))
    {f : ℝ → ℝ} (hf : ContinuousOn f (Icc t₀ T))
    (lam : ℝ) (x : C(Icc t₀ T, ℝ)) :
    IsLVIESolution ht₀T tNodes a₀ a K f lam x ↔
      loadedVolterraCLM ht₀T tNodes ha₀ ha hK lam x = restrictIcc hf := by
  rw [isLVIESolution_iff, ContinuousMap.ext_iff]
  refine forall_congr' fun t ↦ ?_
  rw [loadedVolterraCLM_apply, restrictIcc_apply, loadedVolterraFun_apply, IccExtend_val]
  constructor <;> intro h <;> linarith

/-- Predicate expressing that `x : C(Set.Icc t₀ T, ℝ)` solves the `+ λ` loaded Volterra integral
equation `a₀(t) x(t) + ∑ j, a_j(t) x̃(t_j) + λ ∫ s in t₀..t, K(t, s) x̃(s) ds = f(t)` on `[t₀, T]`.
-/
def IsPlusLVIESolution {t₀ T : ℝ} (ht₀T : t₀ ≤ T) {k : ℕ} (tNodes : Fin k → ℝ)
    (a₀ : ℝ → ℝ) (a : Fin k → ℝ → ℝ) (K : ℝ → ℝ → ℝ) (f : ℝ → ℝ) (lam : ℝ)
    (x : C(Icc t₀ T, ℝ)) : Prop :=
  ∀ t : Icc t₀ T,
    a₀ t.1 * x t + (∑ j, a j t.1 * IccExtend ht₀T x (tNodes j)) +
      lam * (∫ s in t₀..t.1, K t.1 s * IccExtend ht₀T x s) = f t.1

@[simp, grind =]
theorem isPlusLVIESolution_iff {t₀ T : ℝ} {ht₀T : t₀ ≤ T} {k : ℕ} {tNodes : Fin k → ℝ}
    {a₀ : ℝ → ℝ} {a : Fin k → ℝ → ℝ} {K : ℝ → ℝ → ℝ} {f : ℝ → ℝ} {lam : ℝ}
    {x : C(Icc t₀ T, ℝ)} :
    IsPlusLVIESolution ht₀T tNodes a₀ a K f lam x ↔
      ∀ t : Icc t₀ T,
        a₀ t.1 * x t + (∑ j, a j t.1 * IccExtend ht₀T x (tNodes j)) +
          lam * (∫ s in t₀..t.1, K t.1 s * IccExtend ht₀T x s) = f t.1 := Iff.rfl

/-- Exact sign bridge between `IsPlusLVIESolution` at `λ` and `IsLVIESolution` at `-λ`. -/
@[grind =]
theorem isPlusLVIESolution_iff_isLVIESolution_neg {t₀ T : ℝ} {ht₀T : t₀ ≤ T} {k : ℕ}
    {tNodes : Fin k → ℝ} {a₀ : ℝ → ℝ} {a : Fin k → ℝ → ℝ} {K : ℝ → ℝ → ℝ} {f : ℝ → ℝ}
    {lam : ℝ} {x : C(Icc t₀ T, ℝ)} :
    IsPlusLVIESolution ht₀T tNodes a₀ a K f lam x ↔
      IsLVIESolution ht₀T tNodes a₀ a K f (-lam) x := by
  rw [isPlusLVIESolution_iff, isLVIESolution_iff]
  exact forall_congr' fun _ ↦ ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Continuity preservation when dividing a function continuous on `[t₀, T]` by a nonvanishing
leading coefficient `a₀`. -/
theorem continuousOn_div_a0 {t₀ T : ℝ} {g a₀ : ℝ → ℝ}
    (hg : ContinuousOn g (Icc t₀ T)) (ha₀ : ContinuousOn a₀ (Icc t₀ T))
    (ha₀_ne : ∀ t ∈ Icc t₀ T, a₀ t ≠ 0) :
    ContinuousOn (fun t ↦ g t / a₀ t) (Icc t₀ T) :=
  hg.div ha₀ ha₀_ne

/-- Joint continuity preservation when dividing a kernel `K(t, s)` continuous on
`[t₀, T] × [t₀, T]` by a nonvanishing leading coefficient `a₀(t)`. -/
theorem continuousOn_kernel_div_a0 {t₀ T : ℝ} {K : ℝ → ℝ → ℝ} {a₀ : ℝ → ℝ}
    (hK : ContinuousOn K.uncurry (Icc t₀ T ×ˢ Icc t₀ T))
    (ha₀ : ContinuousOn a₀ (Icc t₀ T)) (ha₀_ne : ∀ t ∈ Icc t₀ T, a₀ t ≠ 0) :
    ContinuousOn (fun t s ↦ K t s / a₀ t).uncurry (Icc t₀ T ×ˢ Icc t₀ T) :=
  hK.div (ha₀.comp continuous_fst.continuousOn fun _ hp ↦ hp.1) fun _ hp ↦ ha₀_ne _ hp.1

/-- Nonvanishing-`a₀` normalization equivalence: when `a₀(t) ≠ 0` throughout `[t₀, T]`, dividing
through by `a₀(t)` yields an equivalent normalized LVIE with leading coefficient `1`, load
coefficients `a_j(t) / a₀(t)`, kernel `K(t, s) / a₀(t)`, and forcing `f(t) / a₀(t)`. -/
theorem isLVIESolution_iff_div_a0 {t₀ T : ℝ} (ht₀T : t₀ ≤ T) {k : ℕ} (tNodes : Fin k → ℝ)
    {a₀ : ℝ → ℝ} (ha₀_ne : ∀ t ∈ Icc t₀ T, a₀ t ≠ 0)
    (a : Fin k → ℝ → ℝ) (K : ℝ → ℝ → ℝ) (f : ℝ → ℝ) (lam : ℝ) (x : C(Icc t₀ T, ℝ)) :
    IsLVIESolution ht₀T tNodes a₀ a K f lam x ↔
      IsLVIESolution ht₀T tNodes (fun _ ↦ 1) (fun j t ↦ a j t / a₀ t)
        (fun t s ↦ K t s / a₀ t) (fun t ↦ f t / a₀ t) lam x := by
  simp only [isLVIESolution_iff, one_mul]
  refine forall_congr' fun t ↦ ?_
  have hne : a₀ t.1 ≠ 0 := ha₀_ne t.1 t.2
  have hint : (∫ s in t₀..t.1, K t.1 s / a₀ t.1 * IccExtend ht₀T x s) =
      (∫ s in t₀..t.1, K t.1 s * IccExtend ht₀T x s) / a₀ t.1 := by
    have hrew : (fun s ↦ K t.1 s / a₀ t.1 * IccExtend ht₀T x s) =
        fun s ↦ (a₀ t.1)⁻¹ * (K t.1 s * IccExtend ht₀T x s) := by
      ext s; rw [div_eq_mul_inv]; ring
    rw [hrew, intervalIntegral.integral_const_mul, div_eq_inv_mul]
  have hsum : (∑ j, a j t.1 / a₀ t.1 * IccExtend ht₀T x (tNodes j)) =
      (∑ j, a j t.1 * IccExtend ht₀T x (tNodes j)) / a₀ t.1 := by
    rw [Finset.sum_div]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hint, hsum]
  constructor
  · intro h
    have hdiv : (a₀ t.1 * x t + ∑ j, a j t.1 * IccExtend ht₀T x (tNodes j)) / a₀ t.1 =
        (lam * (∫ s in t₀..t.1, K t.1 s * IccExtend ht₀T x s) + f t.1) / a₀ t.1 :=
      congrArg (· / a₀ t.1) h
    rwa [add_div, mul_div_cancel_left₀ _ hne, add_div, mul_div_assoc] at hdiv
  · intro h
    have hmul : a₀ t.1 * (x t + (∑ j, a j t.1 * IccExtend ht₀T x (tNodes j)) / a₀ t.1) =
        a₀ t.1 * (lam * ((∫ s in t₀..t.1, K t.1 s * IccExtend ht₀T x s) / a₀ t.1) +
          f t.1 / a₀ t.1) :=
      congrArg (a₀ t.1 * ·) h
    field_simp [hne] at hmul; linarith

/-! ### 3. Iterated Kernels, Resolvent Series, Uniform Convergence & Causal Bounds -/

/-- Scalar iterated Volterra kernels `iteratedKernel K n`, indexed so that `iteratedKernel K 0 = K`
(representing $K_1$) and
`iteratedKernel K (n + 1) t s = ∫ z in s..t, K t z * iteratedKernel K n z s` (representing
$K_{n + 2}$). -/
noncomputable def iteratedKernel (K : ℝ → ℝ → ℝ) : ℕ → ℝ → ℝ → ℝ
  | 0 => K
  | n + 1 => fun t s ↦ ∫ z in s..t, K t z * iteratedKernel K n z s

/-- Recursive definitional characterization of `iteratedKernel`. -/
theorem iteratedKernel_def (K : ℝ → ℝ → ℝ) (n : ℕ) :
    iteratedKernel K n = Nat.rec K (fun _ ih t s ↦ ∫ z in s..t, K t z * ih z s) n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [iteratedKernel, ih]

@[simp, grind =]
theorem iteratedKernel_zero (K : ℝ → ℝ → ℝ) : iteratedKernel K 0 = K := rfl

/-- One-step recursion formula for `iteratedKernel`. -/
@[grind =]
theorem iteratedKernel_succ (K : ℝ → ℝ → ℝ) (n : ℕ) (t s : ℝ) :
    iteratedKernel K (n + 1) t s = ∫ z in s..t, K t z * iteratedKernel K n z s := rfl

@[simp, grind =]
theorem iteratedKernel_same_succ (K : ℝ → ℝ → ℝ) (n : ℕ) (t : ℝ) :
    iteratedKernel K (n + 1) t t = 0 := by simp [iteratedKernel_succ]

private lemma toSpanSingletonLIE_eq_lsmul (c : ℝ) :
    ContinuousLinearMap.toSpanSingletonLIE ℝ ℝ c =
      (ContinuousLinearMap.lsmul ℝ ℝ c : ℝ →L[ℝ] ℝ) := by
  apply ContinuousLinearMap.ext; intro x
  simp [ContinuousLinearMap.toSpanSingleton_apply, ContinuousLinearMap.lsmul_apply, mul_comm]

/-- Bridge from the operator-valued `MeasureTheory.iteratedVolterraKernel` on `ℝ →L[ℝ] ℝ` to the
scalar `iteratedKernel`. -/
theorem iteratedVolterraKernel_lsmul_eq (K : ℝ → ℝ → ℝ) (n : ℕ) (t s : ℝ) :
    MeasureTheory.iteratedVolterraKernel
        (fun u v ↦ (ContinuousLinearMap.lsmul ℝ ℝ (K u v) : ℝ →L[ℝ] ℝ)) n t s =
      (ContinuousLinearMap.lsmul ℝ ℝ (iteratedKernel K n t s) : ℝ →L[ℝ] ℝ) := by
  let e : ℝ ≃ₗᵢ[ℝ] (ℝ →L[ℝ] ℝ) := ContinuousLinearMap.toSpanSingletonLIE ℝ ℝ
  induction n generalizing t s with
  | zero => simp [MeasureTheory.iteratedVolterraKernel_zero]
  | succ n ih =>
    rw [MeasureTheory.iteratedVolterraKernel_succ, iteratedKernel_succ,
      ← toSpanSingletonLIE_eq_lsmul]
    have hcongr :
        (∫ τ in s..t,
          (ContinuousLinearMap.lsmul ℝ ℝ (K t τ) : ℝ →L[ℝ] ℝ) ∘L
            MeasureTheory.iteratedVolterraKernel
              (fun u v ↦ (ContinuousLinearMap.lsmul ℝ ℝ (K u v) : ℝ →L[ℝ] ℝ)) n τ s) =
        ∫ τ in s..t, e.toLinearIsometry (K t τ * iteratedKernel K n τ s) := by
      refine intervalIntegral.integral_congr fun τ _ ↦ ?_
      rw [ih τ s, LinearIsometryEquiv.coe_toLinearIsometry, toSpanSingletonLIE_eq_lsmul]
      apply ContinuousLinearMap.ext; intro x; simp [ContinuousLinearMap.lsmul_apply]; ring
    rw [hcongr, e.toLinearIsometry.intervalIntegral_comp_comm]; rfl

/-- Scalar evaluation bridge: `iteratedKernel K n t s` equals
`MeasureTheory.iteratedVolterraKernel (fun u v ↦ lsmul ℝ ℝ (K u v)) n t s 1`. -/
theorem iteratedKernel_eq_iteratedVolterraKernel (K : ℝ → ℝ → ℝ) (n : ℕ) (t s : ℝ) :
    iteratedKernel K n t s =
      MeasureTheory.iteratedVolterraKernel
        (fun u v ↦ (ContinuousLinearMap.lsmul ℝ ℝ (K u v) : ℝ →L[ℝ] ℝ)) n t s 1 := by
  rw [iteratedVolterraKernel_lsmul_eq, ContinuousLinearMap.lsmul_apply, smul_eq_mul, mul_one]

/-- Scaling law for `iteratedKernel` under scalar multiplication of the kernel `K` by `lam`:
`iteratedKernel (fun u v ↦ lam * K u v) n t s = lam ^ (n + 1) * iteratedKernel K n t s`. -/
theorem iteratedKernel_const_mul (K : ℝ → ℝ → ℝ) (lam : ℝ) (n : ℕ) (t s : ℝ) :
    iteratedKernel (fun u v ↦ lam * K u v) n t s = lam ^ (n + 1) * iteratedKernel K n t s := by
  induction n generalizing t s with
  | zero => simp
  | succ n ih =>
    rw [iteratedKernel_succ, iteratedKernel_succ]
    have hcongr :
        (∫ z in s..t, (lam * K t z) * iteratedKernel (fun u v ↦ lam * K u v) n z s) =
          ∫ z in s..t, lam ^ (n + 2) * (K t z * iteratedKernel K n z s) :=
      intervalIntegral.integral_congr fun z _ ↦ by rw [ih z s]; ring
    rw [hcongr, intervalIntegral.integral_const_mul]

/-- Joint continuity of `iteratedKernel K n` on `[a, b] × [a, b]` when `K` is jointly continuous
on `[a, b] × [a, b]`. -/
theorem continuousOn_iteratedKernel {a b : ℝ} (hab : a ≤ b) {K : ℝ → ℝ → ℝ}
    (hK : ContinuousOn K.uncurry (Icc a b ×ˢ Icc a b)) (n : ℕ) :
    ContinuousOn (iteratedKernel K n).uncurry (Icc a b ×ˢ Icc a b) :=
  ((ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).continuous.comp_continuousOn
    (MeasureTheory.continuousOn_iteratedVolterraKernel hab (continuousOn_scalarKernelCLM hK) n)
    ).congr fun p _ ↦ iteratedKernel_eq_iteratedVolterraKernel K n p.1 p.2

/-- Simplex factorial bound on `iteratedKernel K n`: if `|K u v| ≤ M` on `[a, b] × [a, b]`, then
`|iteratedKernel K n t s| ≤ M ^ (n + 1) * |t - s| ^ n / n!` for all `t, s ∈ [a, b]`. -/
theorem abs_iteratedKernel_le {a b M : ℝ} (hab : a ≤ b) {K : ℝ → ℝ → ℝ}
    (hKM : ∀ u ∈ Icc a b, ∀ v ∈ Icc a b, |K u v| ≤ M)
    (n : ℕ) {t s : ℝ} (ht : t ∈ Icc a b) (hs : s ∈ Icc a b) :
    |iteratedKernel K n t s| ≤ M ^ (n + 1) * |t - s| ^ n / n ! := by
  have hKM' : ∀ u ∈ Icc a b, ∀ v ∈ Icc a b, ‖scalarKernelCLM K u v‖ ≤ M :=
    fun u hu v hv ↦ (norm_scalarKernelCLM K u v).trans_le (hKM u hu v hv)
  have hbound := MeasureTheory.norm_iteratedVolterraKernel_le hab hKM' n ht hs
  change ‖MeasureTheory.iteratedVolterraKernel
      (fun u v ↦ (ContinuousLinearMap.lsmul ℝ ℝ (K u v) : ℝ →L[ℝ] ℝ)) n t s‖ ≤ _ at hbound
  rwa [iteratedVolterraKernel_lsmul_eq, ContinuousLinearMap.opNorm_lsmul_apply,
    Real.norm_eq_abs] at hbound

/-- Partial sum `∑ n ∈ Finset.range N, lam ^ (n + 1) * iteratedKernel K n t s` of the Volterra
resolvent series. -/
noncomputable def resolventPartialSum (K : ℝ → ℝ → ℝ) (N : ℕ) (t s lam : ℝ) : ℝ :=
  ∑ n ∈ Finset.range N, lam ^ (n + 1) * iteratedKernel K n t s

/-- Definitional equation for `resolventPartialSum`. -/
theorem resolventPartialSum_def (K : ℝ → ℝ → ℝ) (N : ℕ) :
    resolventPartialSum K N =
      fun t s lam ↦ ∑ n ∈ Finset.range N, lam ^ (n + 1) * iteratedKernel K n t s := rfl

@[simp, grind =]
theorem resolventPartialSum_apply (K : ℝ → ℝ → ℝ) (N : ℕ) (t s lam : ℝ) :
    resolventPartialSum K N t s lam =
      ∑ n ∈ Finset.range N, lam ^ (n + 1) * iteratedKernel K n t s := rfl

/-- The Volterra resolvent kernel `R(t, s, λ) = ∑' n : ℕ, λ ^ (n + 1) * iteratedKernel K n t s`. -/
noncomputable def resolventKernel (K : ℝ → ℝ → ℝ) (t s lam : ℝ) : ℝ :=
  ∑' n : ℕ, lam ^ (n + 1) * iteratedKernel K n t s

/-- Function-level definitional equation for `resolventKernel`. -/
theorem resolventKernel_def (K : ℝ → ℝ → ℝ) :
    resolventKernel K = fun t s lam ↦ ∑' n : ℕ, lam ^ (n + 1) * iteratedKernel K n t s := rfl

/-- Pointwise evaluation equation for `resolventKernel`. -/
theorem resolventKernel_apply (K : ℝ → ℝ → ℝ) (t s lam : ℝ) :
    resolventKernel K t s lam = ∑' n : ℕ, lam ^ (n + 1) * iteratedKernel K n t s := rfl

@[simp, grind =]
theorem resolventKernel_zero_lam (K : ℝ → ℝ → ℝ) (t s : ℝ) :
    resolventKernel K t s 0 = 0 := by simp [resolventKernel_apply]

/-- Operator-level bridge: `volterraResolventKernel` of `lsmul ℝ ℝ (lam * K u v)` equals
`lsmul ℝ ℝ (resolventKernel K t s lam)`. -/
theorem volterraResolventKernel_lsmul_eq (K : ℝ → ℝ → ℝ) (t s lam : ℝ) :
    MeasureTheory.volterraResolventKernel
        (fun u v ↦ (ContinuousLinearMap.lsmul ℝ ℝ (lam * K u v) : ℝ →L[ℝ] ℝ)) t s =
      (ContinuousLinearMap.lsmul ℝ ℝ (resolventKernel K t s lam) : ℝ →L[ℝ] ℝ) := by
  rw [MeasureTheory.volterraResolventKernel_apply, resolventKernel_apply,
    ← toSpanSingletonLIE_eq_lsmul]
  simp_rw [iteratedVolterraKernel_lsmul_eq, iteratedKernel_const_mul, ← toSpanSingletonLIE_eq_lsmul]
  exact (ContinuousLinearMap.toSpanSingletonLIE ℝ ℝ).toContinuousLinearEquiv.map_tsum.symm

/-- Bridge between `resolventKernel K t s lam` and
`MeasureTheory.volterraResolventKernel (fun u v ↦ lsmul ℝ ℝ (lam * K u v)) t s 1`. -/
theorem resolventKernel_eq_volterraResolventKernel (K : ℝ → ℝ → ℝ) (t s lam : ℝ) :
    resolventKernel K t s lam =
      MeasureTheory.volterraResolventKernel
        (fun u v ↦ (ContinuousLinearMap.lsmul ℝ ℝ (lam * K u v) : ℝ →L[ℝ] ℝ)) t s 1 := by
  rw [volterraResolventKernel_lsmul_eq, ContinuousLinearMap.lsmul_apply, smul_eq_mul, mul_one]

/-- Uniform convergence of `resolventPartialSum K N p.1 p.2 lam` to `resolventKernel K p.1 p.2 lam`
on `[t₀, T] × [t₀, T]`. -/
theorem tendstoUniformlyOn_resolventPartialSum {t₀ T : ℝ} (ht₀T : t₀ ≤ T) {K : ℝ → ℝ → ℝ}
    (hK : ContinuousOn K.uncurry (Icc t₀ T ×ˢ Icc t₀ T)) (lam : ℝ) :
    TendstoUniformlyOn
      (fun N (p : ℝ × ℝ) ↦ resolventPartialSum K N p.1 p.2 lam)
      (fun p : ℝ × ℝ ↦ resolventKernel K p.1 p.2 lam)
      atTop (Icc t₀ T ×ˢ Icc t₀ T) := by
  have hKlam : ContinuousOn (scalarKernelCLM (fun u v ↦ lam * K u v)).uncurry
      (Icc t₀ T ×ˢ Icc t₀ T) :=
    continuousOn_scalarKernelCLM (continuousOn_const.mul hK)
  have heval := (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).uniformContinuous.comp_tendstoUniformlyOn
    (MeasureTheory.tendstoUniformlyOn_iteratedVolterraKernel ht₀T hKlam)
  refine (heval.congr (Eventually.of_forall fun N p _ ↦ ?_)).congr_right fun p _ ↦ ?_
  · change (∑ n ∈ Finset.range N, MeasureTheory.iteratedVolterraKernel
        (fun u v ↦ (ContinuousLinearMap.lsmul ℝ ℝ (lam * K u v) : ℝ →L[ℝ] ℝ)) n p.1 p.2) 1 =
      resolventPartialSum K N p.1 p.2 lam
    rw [sum_apply, resolventPartialSum_apply]
    exact Finset.sum_congr rfl fun n _ ↦ by
      rw [← iteratedKernel_eq_iteratedVolterraKernel, iteratedKernel_const_mul]
  · exact (resolventKernel_eq_volterraResolventKernel K p.1 p.2 lam).symm

/-- Joint continuity of `(t, s) ↦ resolventKernel K t s lam` on `[t₀, T] × [t₀, T]`. -/
theorem continuousOn_resolventKernel {t₀ T : ℝ} (ht₀T : t₀ ≤ T) {K : ℝ → ℝ → ℝ}
    (hK : ContinuousOn K.uncurry (Icc t₀ T ×ˢ Icc t₀ T)) (lam : ℝ) :
    ContinuousOn (fun p : ℝ × ℝ ↦ resolventKernel K p.1 p.2 lam) (Icc t₀ T ×ˢ Icc t₀ T) :=
  (tendstoUniformlyOn_resolventPartialSum ht₀T hK lam).continuousOn
    (Frequently.of_forall fun _ ↦ continuousOn_finsetSum _ fun n _ ↦
      continuousOn_const.mul (continuousOn_iteratedKernel ht₀T hK n))

/-- Uniform convergence of the resolvent partial sums jointly in `((t, s), lam)` on
`([t₀, T] × [t₀, T]) × [-R, R]` for any `0 ≤ R`. -/
theorem tendstoUniformlyOn_resolventPartialSum_triple {t₀ T R : ℝ} (ht₀T : t₀ ≤ T) (hR : 0 ≤ R)
    {K : ℝ → ℝ → ℝ} (hK : ContinuousOn K.uncurry (Icc t₀ T ×ˢ Icc t₀ T)) :
    TendstoUniformlyOn
      (fun N (q : (ℝ × ℝ) × ℝ) ↦ resolventPartialSum K N q.1.1 q.1.2 q.2)
      (fun q : (ℝ × ℝ) × ℝ ↦ resolventKernel K q.1.1 q.1.2 q.2)
      atTop ((Icc t₀ T ×ˢ Icc t₀ T) ×ˢ Icc (-R) R) := by
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hK
  have ht₀_mem : t₀ ∈ Icc t₀ T := left_mem_Icc.2 ht₀T
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM (t₀, t₀) ⟨ht₀_mem, ht₀_mem⟩)
  have hKM : ∀ u ∈ Icc t₀ T, ∀ v ∈ Icc t₀ T, |K u v| ≤ M :=
    fun u hu v hv ↦ by simpa [Real.norm_eq_abs] using hM (u, v) ⟨hu, hv⟩
  refine tendstoUniformlyOn_tsum_nat
    ((Real.summable_pow_div_factorial (R * M * (T - t₀))).mul_left (R * M)) fun n q hq ↦ ?_
  have hlam : |q.2| ≤ R := abs_le.2 hq.2
  have habs : |q.1.1 - q.1.2| ≤ T - t₀ :=
    abs_sub_le_iff.2 ⟨by linarith [hq.1.1.1, hq.1.1.2, hq.1.2.1, hq.1.2.2],
      by linarith [hq.1.1.1, hq.1.1.2, hq.1.2.1, hq.1.2.2]⟩
  rw [Real.norm_eq_abs, abs_mul, abs_pow]
  calc |q.2| ^ (n + 1) * |iteratedKernel K n q.1.1 q.1.2|
      ≤ R ^ (n + 1) * (M ^ (n + 1) * |q.1.1 - q.1.2| ^ n / n !) :=
        mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hlam _)
          (abs_iteratedKernel_le ht₀T hKM n hq.1.1 hq.1.2) (abs_nonneg _) (pow_nonneg hR _)
    _ ≤ R ^ (n + 1) * (M ^ (n + 1) * (T - t₀) ^ n / n !) := by gcongr
    _ = R * M * ((R * M * (T - t₀)) ^ n / (n ! : ℝ)) := by
        rw [mul_pow, mul_pow, pow_succ', pow_succ']; ring

/-- Joint continuity of `((t, s), lam) ↦ resolventKernel K t s lam` on
`([t₀, T] × [t₀, T]) × [-R, R]` for any `0 ≤ R`. -/
theorem continuousOn_resolventKernel_triple {t₀ T R : ℝ} (ht₀T : t₀ ≤ T) (hR : 0 ≤ R)
    {K : ℝ → ℝ → ℝ} (hK : ContinuousOn K.uncurry (Icc t₀ T ×ˢ Icc t₀ T)) :
    ContinuousOn (fun q : (ℝ × ℝ) × ℝ ↦ resolventKernel K q.1.1 q.1.2 q.2)
      ((Icc t₀ T ×ˢ Icc t₀ T) ×ˢ Icc (-R) R) := by
  refine (tendstoUniformlyOn_resolventPartialSum_triple ht₀T hR hK).continuousOn
    (Frequently.of_forall fun N ↦ continuousOn_finsetSum _ fun n _ ↦ ?_)
  exact (continuous_snd.pow (n + 1)).continuousOn.mul
    ((continuousOn_iteratedKernel ht₀T hK n).comp continuous_fst.continuousOn fun _ hq ↦ hq.1)

/-- Global continuity of `lam ↦ resolventKernel K t s lam` on `ℝ` for fixed `t, s ∈ [t₀, T]`. -/
theorem continuous_resolventKernel_lam {t₀ T : ℝ} {K : ℝ → ℝ → ℝ}
    (hK : ContinuousOn K.uncurry (Icc t₀ T ×ˢ Icc t₀ T))
    {t s : ℝ} (ht : t ∈ Icc t₀ T) (hs : s ∈ Icc t₀ T) :
    Continuous fun lam ↦ resolventKernel K t s lam := by
  have ht₀T : t₀ ≤ T := ht.1.trans ht.2
  rw [continuous_iff_continuousAt]
  intro lam₀
  set R := |lam₀| + 1
  have hmap : Continuous (fun lam : ℝ ↦ ((t, s), lam)) := continuous_const.prodMk continuous_id
  have hcont : ContinuousOn (fun lam : ℝ ↦ resolventKernel K t s lam) (Icc (-R) R) :=
    (continuousOn_resolventKernel_triple ht₀T (by positivity) hK).comp hmap.continuousOn
      fun _ hlam ↦ ⟨⟨ht, hs⟩, hlam⟩
  exact hcont.continuousAt
    (Icc_mem_nhds (by linarith [neg_abs_le lam₀]) (by linarith [le_abs_self lam₀]))

/-- Parametric continuity in `lam : ℝ` of the resolvent integral
`∫ s in t₀..t, resolventKernel K t s lam * g s` for `t ∈ [t₀, T]` and `g` continuous on
`[t₀, T]`. -/
theorem continuous_integral_resolventKernel_mul {t₀ T : ℝ} {K : ℝ → ℝ → ℝ}
    (hK : ContinuousOn K.uncurry (Icc t₀ T ×ˢ Icc t₀ T))
    {g : ℝ → ℝ} (hg : ContinuousOn g (Icc t₀ T))
    {t : ℝ} (ht : t ∈ Icc t₀ T) :
    Continuous fun lam ↦ ∫ s in t₀..t, resolventKernel K t s lam * g s := by
  have ht₀T : t₀ ≤ T := ht.1.trans ht.2
  rw [continuous_iff_continuousAt]
  intro lam₀
  set R := |lam₀| + 1
  have hR : 0 ≤ R := by positivity
  let projT := Set.projIcc t₀ T ht₀T
  let projL := Set.projIcc (-R) R (by linarith)
  let G : ℝ → ℝ → ℝ := fun lam s ↦ resolventKernel K t (projT s) (projL lam) * g (projT s)
  have hR_cont : Continuous (fun p : ℝ × ℝ ↦ resolventKernel K t (projT p.2) (projL p.1)) :=
    (continuousOn_resolventKernel_triple ht₀T hR hK).comp_continuous
      (by fun_prop : Continuous fun p : ℝ × ℝ ↦ ((t, (projT p.2 : ℝ)), (projL p.1 : ℝ)))
      fun p ↦ ⟨⟨ht, (projT p.2).2⟩, (projL p.1).2⟩
  have hg_cont : Continuous (fun p : ℝ × ℝ ↦ g (projT p.2)) :=
    hg.comp_continuous (by fun_prop : Continuous fun p : ℝ × ℝ ↦ (projT p.2 : ℝ))
      fun p ↦ (projT p.2).2
  have hInt : Continuous fun lam : ℝ ↦ ∫ s in t₀..t, G lam s :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      (hR_cont.mul hg_cont) continuous_const
  have hmem : Icc (-R) R ∈ 𝓝 lam₀ :=
    Icc_mem_nhds (by linarith [neg_abs_le lam₀]) (by linarith [le_abs_self lam₀])
  have hsub : uIcc t₀ t ⊆ Icc t₀ T := uIcc_of_le ht.1 ▸ Icc_subset_Icc_right ht.2
  refine (hInt.continuousAt (x := lam₀)).congr_of_eventuallyEq ?_
  filter_upwards [hmem] with lam hlam
  exact intervalIntegral.integral_congr fun s hs ↦ by
    simp [G, projT, projL, Set.projIcc_of_mem ht₀T (hsub hs),
      Set.projIcc_of_mem (by linarith : -R ≤ R) hlam]

/-- **Causal exponential bound on the scalar resolvent kernel.** If `t₀ ≤ t`, `K` is continuous on
`[t₀, t] × [t₀, t]`, and `|K u v| ≤ M` on `[t₀, t] × [t₀, t]`, then for every `s ∈ [t₀, t]` and
`lam : ℝ`, `|resolventKernel K t s lam| ≤ |lam| * M * Real.exp (|lam| * M * (t - s))`. -/
theorem abs_resolventKernel_le_exp {t₀ t M : ℝ} (ht₀t : t₀ ≤ t) {K : ℝ → ℝ → ℝ}
    (hK : ContinuousOn K.uncurry (Icc t₀ t ×ˢ Icc t₀ t))
    (hKM : ∀ u ∈ Icc t₀ t, ∀ v ∈ Icc t₀ t, |K u v| ≤ M)
    {s : ℝ} (hs : s ∈ Icc t₀ t) (lam : ℝ) :
    |resolventKernel K t s lam| ≤ |lam| * M * Real.exp (|lam| * M * (t - s)) := by
  have hKlam : ContinuousOn (scalarKernelCLM (fun u v ↦ lam * K u v)).uncurry
      (Icc t₀ t ×ˢ Icc t₀ t) :=
    continuousOn_scalarKernelCLM (continuousOn_const.mul hK)
  have hKMlam : ∀ u ∈ Icc t₀ t, ∀ v ∈ Icc t₀ t,
      ‖scalarKernelCLM (fun u v ↦ lam * K u v) u v‖ ≤ |lam| * M := fun u hu v hv ↦ by
    rw [norm_scalarKernelCLM, abs_mul]
    exact mul_le_mul_of_nonneg_left (hKM u hu v hv) (abs_nonneg lam)
  have hbound := MeasureTheory.norm_volterraResolventKernel_le ht₀t hKlam hKMlam
    (right_mem_Icc.2 ht₀t) hs
  change ‖MeasureTheory.volterraResolventKernel
      (fun u v ↦ (ContinuousLinearMap.lsmul ℝ ℝ (lam * K u v) : ℝ →L[ℝ] ℝ)) t s‖ ≤ _ at hbound
  rwa [volterraResolventKernel_lsmul_eq, ContinuousLinearMap.opNorm_lsmul_apply,
    Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 hs.2)] at hbound

/-- **Causal exponential bound on the integrated resolvent kernel.** Under the hypotheses of
`abs_resolventKernel_le_exp`, for any `g : ℝ → ℝ` with `|g s| ≤ C` on `[t₀, t]`,
`|∫ s in t₀..t, resolventKernel K t s lam * g s| ≤ C * (exp(|λ| M (t - t₀)) - 1)`. -/
theorem abs_integral_resolventKernel_mul_le {t₀ t M C : ℝ} (ht₀t : t₀ ≤ t)
    {K : ℝ → ℝ → ℝ} (hK : ContinuousOn K.uncurry (Icc t₀ t ×ˢ Icc t₀ t))
    (hKM : ∀ u ∈ Icc t₀ t, ∀ v ∈ Icc t₀ t, |K u v| ≤ M)
    {g : ℝ → ℝ} (hgC : ∀ s ∈ Icc t₀ t, |g s| ≤ C) (lam : ℝ) :
    |∫ s in t₀..t, resolventKernel K t s lam * g s| ≤
      C * (Real.exp (|lam| * M * (t - t₀)) - 1) := by
  have ht₀_mem : t₀ ∈ Icc t₀ t := left_mem_Icc.2 ht₀t
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hKM t₀ ht₀_mem t₀ ht₀_mem)
  set α := |lam| * M
  have hα0 : 0 ≤ α := mul_nonneg (abs_nonneg lam) hM0
  have hint_maj : IntervalIntegrable (fun s ↦ C * (α * Real.exp (α * (t - s)))) volume t₀ t :=
    (by fun_prop : Continuous fun s ↦ C * (α * Real.exp (α * (t - s)))).intervalIntegrable _ _
  have hpt : ∀ s ∈ Icc t₀ t,
      ‖resolventKernel K t s lam * g s‖ ≤ C * (α * Real.exp (α * (t - s))) := fun s hs ↦ by
    rw [Real.norm_eq_abs, abs_mul, mul_comm C]
    exact mul_le_mul (abs_resolventKernel_le_exp ht₀t hK hKM hs lam) (hgC s hs)
      (abs_nonneg _) (mul_nonneg hα0 (Real.exp_nonneg _))
  have h1 : |∫ s in t₀..t, resolventKernel K t s lam * g s| ≤
      ∫ s in t₀..t, C * (α * Real.exp (α * (t - s))) := by
    simpa only [Real.norm_eq_abs] using intervalIntegral.norm_integral_le_of_norm_le ht₀t
      (Eventually.of_forall fun s hs ↦ hpt s ⟨hs.1.le, hs.2⟩) hint_maj
  have hderiv : ∀ s : ℝ,
      HasDerivAt (fun x : ℝ ↦ -Real.exp (α * (t - x))) (α * Real.exp (α * (t - s))) s := by
    intro s
    have hd : HasDerivAt (fun x : ℝ ↦ α * (t - x)) (-α) s := by
      have hd1 := ((hasDerivAt_const s t).sub (hasDerivAt_id s)).const_mul α
      rwa [show α * (0 - 1) = -α by ring] at hd1
    have hexp := hd.exp.neg
    rwa [show -(Real.exp (α * (t - s)) * (-α)) = α * Real.exp (α * (t - s)) by ring] at hexp
  have heval : (∫ s in t₀..t, α * Real.exp (α * (t - s))) = Real.exp (α * (t - t₀)) - 1 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hderiv s)
      ((by fun_prop : Continuous fun s ↦ α * Real.exp (α * (t - s))).intervalIntegrable _ _)]
    simp [sub_eq_add_neg, add_comm]
  rwa [intervalIntegral.integral_const_mul, heval] at h1

/-- Causal exponential bound for `|∫ s in t₀..t, resolventKernel K t s lam|`. -/
theorem abs_integral_resolventKernel_le {t₀ t M : ℝ} (ht₀t : t₀ ≤ t)
    {K : ℝ → ℝ → ℝ} (hK : ContinuousOn K.uncurry (Icc t₀ t ×ˢ Icc t₀ t))
    (hKM : ∀ u ∈ Icc t₀ t, ∀ v ∈ Icc t₀ t, |K u v| ≤ M) (lam : ℝ) :
    |∫ s in t₀..t, resolventKernel K t s lam| ≤ Real.exp (|lam| * M * (t - t₀)) - 1 := by
  simpa using abs_integral_resolventKernel_mul_le (C := 1) ht₀t hK hKM
    (g := fun _ ↦ 1) (fun _ _ ↦ by simp) lam

/-- Closed-form evaluation of `iteratedKernel` for a constant scalar kernel `K = fun _ _ ↦ c`. -/
theorem iteratedKernel_const (c : ℝ) (n : ℕ) (t s : ℝ) :
    iteratedKernel (fun _ _ ↦ c) n t s = c ^ (n + 1) * (t - s) ^ n / (n ! : ℝ) := by
  rw [iteratedKernel_eq_iteratedVolterraKernel]
  have hker : (fun _ _ : ℝ ↦ (ContinuousLinearMap.lsmul ℝ ℝ c : ℝ →L[ℝ] ℝ)) =
      (fun _ _ : ℝ ↦ c • ContinuousLinearMap.id ℝ ℝ) := by
    funext _ _; apply ContinuousLinearMap.ext; intro x; simp [ContinuousLinearMap.lsmul_apply]
  rw [hker, MeasureTheory.iteratedVolterraKernel_const_smul_id]; simp

/-- Closed-form evaluation of `resolventKernel` for a constant scalar kernel `K = fun _ _ ↦ c`:
`resolventKernel (fun _ _ ↦ c) t s lam = lam * c * Real.exp (lam * c * (t - s))`. -/
@[simp]
theorem resolventKernel_const (c t s lam : ℝ) :
    resolventKernel (fun _ _ ↦ c) t s lam = lam * c * Real.exp (lam * c * (t - s)) := by
  rw [resolventKernel_eq_volterraResolventKernel]
  have hker : (fun _ _ : ℝ ↦ (ContinuousLinearMap.lsmul ℝ ℝ (lam * c) : ℝ →L[ℝ] ℝ)) =
      (fun _ _ : ℝ ↦ (lam * c) • ContinuousLinearMap.id ℝ ℝ) := by
    funext _ _; apply ContinuousLinearMap.ext; intro x; simp [ContinuousLinearMap.lsmul_apply]
  rw [hker, MeasureTheory.volterraResolventKernel_const_smul_id]; simp

/-! ### 4. Resolvent Transform, Classical Volterra Inversion & Load Reduction -/

/-- The Volterra resolvent transform
`resolventTransform t₀ K g t lam = g t + ∫ s in t₀..t, resolventKernel K t s lam * g s`,
representing both the transformed forcing `F(t, λ)` (for `g = f`) and the transformed load
coefficients `b_j(t, λ)` (for `g = a_j`). -/
noncomputable def resolventTransform (t₀ : ℝ) (K : ℝ → ℝ → ℝ) (g : ℝ → ℝ) (t lam : ℝ) : ℝ :=
  g t + ∫ s in t₀..t, resolventKernel K t s lam * g s

/-- Function-level definitional equation for `resolventTransform`. -/
theorem resolventTransform_def (t₀ : ℝ) (K : ℝ → ℝ → ℝ) (g : ℝ → ℝ) :
    resolventTransform t₀ K g =
      fun t lam ↦ g t + ∫ s in t₀..t, resolventKernel K t s lam * g s := rfl

@[grind =]
theorem resolventTransform_apply (t₀ : ℝ) (K : ℝ → ℝ → ℝ) (g : ℝ → ℝ) (t lam : ℝ) :
    resolventTransform t₀ K g t lam =
      g t + ∫ s in t₀..t, resolventKernel K t s lam * g s := rfl

@[simp, grind =]
theorem resolventTransform_zero_lam (t₀ : ℝ) (K : ℝ → ℝ → ℝ) (g : ℝ → ℝ) (t : ℝ) :
    resolventTransform t₀ K g t 0 = g t := by simp [resolventTransform_apply]

@[simp, grind =]
theorem resolventTransform_same (t₀ : ℝ) (K : ℝ → ℝ → ℝ) (g : ℝ → ℝ) (lam : ℝ) :
    resolventTransform t₀ K g t₀ lam = g t₀ := by simp [resolventTransform_apply]

@[simp, grind =]
theorem resolventTransform_zero_fun (t₀ : ℝ) (K : ℝ → ℝ → ℝ) (t lam : ℝ) :
    resolventTransform t₀ K 0 t lam = 0 := by simp [resolventTransform_apply]

/-- Scalar-multiplication linearity of `resolventTransform` in `g`. -/
theorem resolventTransform_const_mul (t₀ : ℝ) (K : ℝ → ℝ → ℝ) (c : ℝ) (g : ℝ → ℝ)
    (t lam : ℝ) :
    resolventTransform t₀ K (fun s ↦ c * g s) t lam = c * resolventTransform t₀ K g t lam := by
  simp only [resolventTransform_apply]
  have hrew : (fun s ↦ resolventKernel K t s lam * (c * g s)) =
      fun s ↦ c * (resolventKernel K t s lam * g s) := by ext s; ring
  rw [hrew, intervalIntegral.integral_const_mul]; ring

/-- Bridge between `resolventTransform t₀ K g t lam` and `MeasureTheory.volterraNeumannSolution` on
`[t₀, T]`. -/
theorem resolventTransform_eq_volterraNeumannSolution {t₀ T : ℝ} (ht₀T : t₀ ≤ T)
    {K : ℝ → ℝ → ℝ} (hK : ContinuousOn K.uncurry (Icc t₀ T ×ˢ Icc t₀ T))
    {g : ℝ → ℝ} (hg : ContinuousOn g (Icc t₀ T))
    {t : ℝ} (ht : t ∈ Icc t₀ T) (lam : ℝ) :
    resolventTransform t₀ K g t lam =
      MeasureTheory.volterraNeumannSolution
        (fun u v ↦ (ContinuousLinearMap.lsmul ℝ ℝ (lam * K u v) : ℝ →L[ℝ] ℝ)) t₀ g t := by
  have hKlam : ContinuousOn
      (fun u v ↦ (ContinuousLinearMap.lsmul ℝ ℝ (lam * K u v) : ℝ →L[ℝ] ℝ)).uncurry
      (Icc t₀ T ×ˢ Icc t₀ T) :=
    continuousOn_scalarKernelCLM (continuousOn_const.mul hK)
  rw [MeasureTheory.volterraNeumannSolution_eq_add_integral_volterraResolventKernel
    ht₀T hKlam hg ht, resolventTransform_apply]
  congr 1
  exact intervalIntegral.integral_congr fun s _ ↦ by
    rw [volterraResolventKernel_lsmul_eq, ContinuousLinearMap.lsmul_apply, smul_eq_mul]

/-- Additivity of `resolventTransform` in `g` on `[t₀, T]` when `K`, `g₁`, and `g₂` are continuous.
-/
theorem resolventTransform_add {t₀ T : ℝ} (ht₀T : t₀ ≤ T)
    {K : ℝ → ℝ → ℝ} (hK : ContinuousOn K.uncurry (Icc t₀ T ×ˢ Icc t₀ T))
    {g₁ g₂ : ℝ → ℝ} (hg₁ : ContinuousOn g₁ (Icc t₀ T)) (hg₂ : ContinuousOn g₂ (Icc t₀ T))
    {t : ℝ} (ht : t ∈ Icc t₀ T) (lam : ℝ) :
    resolventTransform t₀ K (fun s ↦ g₁ s + g₂ s) t lam =
      resolventTransform t₀ K g₁ t lam + resolventTransform t₀ K g₂ t lam := by
  have hsub : uIcc t₀ t ⊆ Icc t₀ T := uIcc_of_le ht.1 ▸ Icc_subset_Icc_right ht.2
  have hRt : ContinuousOn (fun s ↦ resolventKernel K t s lam) (Icc t₀ T) :=
    (continuousOn_resolventKernel ht₀T hK lam).comp
      (continuousOn_const.prodMk continuousOn_id) fun s hs ↦ ⟨ht, hs⟩
  have hint₁ : IntervalIntegrable (fun s ↦ resolventKernel K t s lam * g₁ s) volume t₀ t :=
    ((hRt.mul hg₁).mono hsub).intervalIntegrable
  have hint₂ : IntervalIntegrable (fun s ↦ resolventKernel K t s lam * g₂ s) volume t₀ t :=
    ((hRt.mul hg₂).mono hsub).intervalIntegrable
  simp only [resolventTransform_apply, mul_add]
  rw [intervalIntegral.integral_add hint₁ hint₂]; ring

/-- Subtraction compatibility of `resolventTransform` in `g` on `[t₀, T]`. -/
theorem resolventTransform_sub {t₀ T : ℝ} (ht₀T : t₀ ≤ T)
    {K : ℝ → ℝ → ℝ} (hK : ContinuousOn K.uncurry (Icc t₀ T ×ˢ Icc t₀ T))
    {g₁ g₂ : ℝ → ℝ} (hg₁ : ContinuousOn g₁ (Icc t₀ T)) (hg₂ : ContinuousOn g₂ (Icc t₀ T))
    {t : ℝ} (ht : t ∈ Icc t₀ T) (lam : ℝ) :
    resolventTransform t₀ K (fun s ↦ g₁ s - g₂ s) t lam =
      resolventTransform t₀ K g₁ t lam - resolventTransform t₀ K g₂ t lam := by
  have hrew : (fun s ↦ g₁ s - g₂ s) = fun s ↦ g₁ s + (-1 : ℝ) * g₂ s := by ext s; ring
  have hg₂' : ContinuousOn (fun s ↦ (-1 : ℝ) * g₂ s) (Icc t₀ T) := continuousOn_const.mul hg₂
  rw [hrew, resolventTransform_add ht₀T hK hg₁ hg₂' ht lam, resolventTransform_const_mul]; ring

/-- Finite-sum linearity of `resolventTransform` on `[t₀, T]`. -/
theorem resolventTransform_sum {t₀ T : ℝ} (ht₀T : t₀ ≤ T) {ι : Type*} (S : Finset ι)
    {K : ℝ → ℝ → ℝ} (hK : ContinuousOn K.uncurry (Icc t₀ T ×ˢ Icc t₀ T))
    {g : ι → ℝ → ℝ} (hg : ∀ i ∈ S, ContinuousOn (g i) (Icc t₀ T))
    (c : ι → ℝ) {t : ℝ} (ht : t ∈ Icc t₀ T) (lam : ℝ) :
    resolventTransform t₀ K (fun s ↦ ∑ i ∈ S, g i s * c i) t lam =
      ∑ i ∈ S, resolventTransform t₀ K (g i) t lam * c i := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [resolventTransform_apply]
  | insert i₀ S hi₀ ih =>
    have hg₀ : ContinuousOn (fun s ↦ g i₀ s * c i₀) (Icc t₀ T) :=
      (hg i₀ (Finset.mem_insert_self i₀ S)).mul continuousOn_const
    have hgS : ContinuousOn (fun s ↦ ∑ i ∈ S, g i s * c i) (Icc t₀ T) :=
      continuousOn_finsetSum S fun i hi ↦
        (hg i (Finset.mem_insert_of_mem hi)).mul continuousOn_const
    have hfn : (fun s ↦ ∑ i ∈ insert i₀ S, g i s * c i) =
        fun s ↦ g i₀ s * c i₀ + ∑ i ∈ S, g i s * c i := by ext s; exact Finset.sum_insert hi₀
    have hmul : (fun s ↦ g i₀ s * c i₀) = fun s ↦ c i₀ * g i₀ s := by ext s; ring
    rw [hfn, resolventTransform_add ht₀T hK hg₀ hgS ht lam, hmul, resolventTransform_const_mul,
      ih (fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)), Finset.sum_insert hi₀]; ring

/-- Continuity of `t ↦ resolventTransform t₀ K g t lam` on `[t₀, T]`. -/
theorem continuousOn_resolventTransform {t₀ T : ℝ} (ht₀T : t₀ ≤ T)
    {K : ℝ → ℝ → ℝ} (hK : ContinuousOn K.uncurry (Icc t₀ T ×ˢ Icc t₀ T))
    {g : ℝ → ℝ} (hg : ContinuousOn g (Icc t₀ T)) (lam : ℝ) :
    ContinuousOn (fun t ↦ resolventTransform t₀ K g t lam) (Icc t₀ T) := by
  have hKlam : ContinuousOn
      (fun u v ↦ (ContinuousLinearMap.lsmul ℝ ℝ (lam * K u v) : ℝ →L[ℝ] ℝ)).uncurry
      (Icc t₀ T ×ˢ Icc t₀ T) :=
    continuousOn_scalarKernelCLM (continuousOn_const.mul hK)
  exact (MeasureTheory.continuousOn_volterraNeumannSolution ht₀T hKlam hg).congr fun t ht ↦
    resolventTransform_eq_volterraNeumannSolution ht₀T hK hg ht lam

/-- Continuity of `lam ↦ resolventTransform t₀ K g t lam` on `ℝ` for fixed `t ∈ [t₀, T]`. -/
theorem continuous_resolventTransform_lam {t₀ T : ℝ}
    {K : ℝ → ℝ → ℝ} (hK : ContinuousOn K.uncurry (Icc t₀ T ×ˢ Icc t₀ T))
    {g : ℝ → ℝ} (hg : ContinuousOn g (Icc t₀ T)) {t : ℝ} (ht : t ∈ Icc t₀ T) :
    Continuous fun lam ↦ resolventTransform t₀ K g t lam :=
  continuous_const.add (continuous_integral_resolventKernel_mul hK hg ht)

/-- **Classical Volterra inversion equivalence on `C(Set.Icc t₀ T, ℝ)`.** For `K` continuous on
`[t₀, T] × [t₀, T]` and `g` continuous on `[t₀, T]`, a continuous function `u : C(Set.Icc t₀ T, ℝ)`
satisfies `u(t) - λ ∫_{t₀}^t K(t, s) u(s) ds = g(t)` for every `t ∈ [t₀, T]` if and only if
`u(t) = resolventTransform t₀ K g t lam` for every `t ∈ [t₀, T]`. -/
theorem sub_lam_integral_eq_iff_resolventTransform {t₀ T : ℝ} (ht₀T : t₀ ≤ T)
    {K : ℝ → ℝ → ℝ} (hK : ContinuousOn K.uncurry (Icc t₀ T ×ˢ Icc t₀ T))
    {g : ℝ → ℝ} (hg : ContinuousOn g (Icc t₀ T)) (lam : ℝ) (u : C(Icc t₀ T, ℝ)) :
    (∀ t : Icc t₀ T, u t - lam * (∫ s in t₀..t.1, K t.1 s * IccExtend ht₀T u s) = g t.1) ↔
      (∀ t : Icc t₀ T, u t = resolventTransform t₀ K g t.1 lam) := by
  have hKlam : ContinuousOn (scalarKernelCLM (fun u v ↦ lam * K u v)).uncurry
      (Icc t₀ T ×ˢ Icc t₀ T) :=
    continuousOn_scalarKernelCLM (continuousOn_const.mul hK)
  have hpull : ∀ r : ℝ, (∫ τ in t₀..r, lam * K r τ * IccExtend ht₀T u τ) =
      lam * ∫ τ in t₀..r, K r τ * IccExtend ht₀T u τ := fun r ↦ by
    simp_rw [mul_assoc]; exact intervalIntegral.integral_const_mul lam _
  have hsol_iff :
      (∀ t : Icc t₀ T, u t - lam * (∫ s in t₀..t.1, K t.1 s * IccExtend ht₀T u s) = g t.1) ↔
        MeasureTheory.IsVolterraSecondKindSolutionOn
          (scalarKernelCLM (fun u v ↦ lam * K u v)) t₀ T g (IccExtend ht₀T u) := by
    rw [MeasureTheory.isVolterraSecondKindSolutionOn_iff]
    refine ⟨fun h ↦ ⟨continuousOn_iccExtend ht₀T u, fun s hs ↦ ?_⟩, fun ⟨_, h⟩ t ↦ ?_⟩
    · rw [IccExtend_of_mem ht₀T u hs, volterraOp_scalarKernelCLM_apply, hpull]; exact h ⟨s, hs⟩
    · have hs := h t.1 t.2
      rwa [IccExtend_val, volterraOp_scalarKernelCLM_apply, hpull] at hs
  rw [hsol_iff]
  constructor
  · intro hsol t
    have heq := hsol.eq_volterraNeumannSolution ht₀T hKlam hg t.2
    rw [IccExtend_val] at heq
    rw [heq, resolventTransform_eq_volterraNeumannSolution ht₀T hK hg t.2 lam]; rfl
  · intro hrep
    have hneu := MeasureTheory.isVolterraSecondKindSolutionOn_volterraNeumannSolution ht₀T hKlam hg
    rw [MeasureTheory.isVolterraSecondKindSolutionOn_iff] at hneu ⊢
    refine ⟨continuousOn_iccExtend ht₀T u, fun s hs ↦ ?_⟩
    have heq_on : EqOn (IccExtend ht₀T u)
        (MeasureTheory.volterraNeumannSolution
          (scalarKernelCLM (fun u v ↦ lam * K u v)) t₀ g) (Icc t₀ T) := fun τ hτ ↦ by
      rw [IccExtend_of_mem ht₀T u hτ, hrep ⟨τ, hτ⟩,
        resolventTransform_eq_volterraNeumannSolution ht₀T hK hg hτ lam]; rfl
    rw [heq_on hs, MeasureTheory.volterraOp_congr_Icc ht₀T heq_on hs]; exact hneu.2 s hs

/-- **Resolvent reduction equivalence for normalized locally loaded Volterra equations.** For
leading coefficient `a₀ ≡ 1` and continuous `a j`, `K`, and `f`, `x` solves `IsLVIESolution` if and
only if `x(t) + ∑ j, b_j(t, λ) x̃(t_j) = F(t, λ)` holds for all `t ∈ [t₀, T]`, where
`b_j = resolventTransform t₀ K (a j)` and `F = resolventTransform t₀ K f`. -/
theorem isLVIESolution_one_iff_resolventTransform {t₀ T : ℝ} (ht₀T : t₀ ≤ T) {k : ℕ}
    (tNodes : Fin k → ℝ)
    {a : Fin k → ℝ → ℝ} (ha : ∀ j, ContinuousOn (a j) (Icc t₀ T))
    {K : ℝ → ℝ → ℝ} (hK : ContinuousOn K.uncurry (Icc t₀ T ×ˢ Icc t₀ T))
    {f : ℝ → ℝ} (hf : ContinuousOn f (Icc t₀ T))
    (lam : ℝ) (x : C(Icc t₀ T, ℝ)) :
    IsLVIESolution ht₀T tNodes (fun _ ↦ 1) a K f lam x ↔
      ∀ t : Icc t₀ T,
        x t + (∑ j, resolventTransform t₀ K (a j) t.1 lam * IccExtend ht₀T x (tNodes j)) =
          resolventTransform t₀ K f t.1 lam := by
  let g : ℝ → ℝ := fun s ↦ f s - ∑ j, a j s * IccExtend ht₀T x (tNodes j)
  have hsum_cont : ContinuousOn (fun s ↦ ∑ j, a j s * IccExtend ht₀T x (tNodes j)) (Icc t₀ T) :=
    continuousOn_finsetSum _ fun j _ ↦ (ha j).mul continuousOn_const
  have hg : ContinuousOn g (Icc t₀ T) := hf.sub hsum_cont
  have hrearr :
      IsLVIESolution ht₀T tNodes (fun _ ↦ 1) a K f lam x ↔
        ∀ t : Icc t₀ T, x t - lam * (∫ s in t₀..t.1, K t.1 s * IccExtend ht₀T x s) = g t.1 := by
    rw [isLVIESolution_iff]
    refine forall_congr' fun t ↦ ?_
    simp only [one_mul, g]; constructor <;> intro h <;> linarith
  rw [hrearr, sub_lam_integral_eq_iff_resolventTransform ht₀T hK hg lam x]
  refine forall_congr' fun t ↦ ?_
  have hg_tr : resolventTransform t₀ K g t.1 lam =
      resolventTransform t₀ K f t.1 lam -
        ∑ j, resolventTransform t₀ K (a j) t.1 lam * IccExtend ht₀T x (tNodes j) := by
    dsimp only [g]
    rw [resolventTransform_sub ht₀T hK hf hsum_cont t.2 lam,
      resolventTransform_sum ht₀T Finset.univ hK (fun j _ ↦ ha j)
        (fun j ↦ IccExtend ht₀T x (tNodes j)) t.2 lam]
  rw [hg_tr]; constructor <;> intro h <;> linarith

/-- **Resolvent reduction equivalence for `IsPlusLVIESolution`.** With `+ λ ∫ K x`, the exact
reduction to a purely algebraic-load equation evaluates `resolventTransform` at `-lam`. -/
theorem isPlusLVIESolution_one_iff_resolventTransform_neg {t₀ T : ℝ} (ht₀T : t₀ ≤ T) {k : ℕ}
    (tNodes : Fin k → ℝ)
    {a : Fin k → ℝ → ℝ} (ha : ∀ j, ContinuousOn (a j) (Icc t₀ T))
    {K : ℝ → ℝ → ℝ} (hK : ContinuousOn K.uncurry (Icc t₀ T ×ˢ Icc t₀ T))
    {f : ℝ → ℝ} (hf : ContinuousOn f (Icc t₀ T))
    (lam : ℝ) (x : C(Icc t₀ T, ℝ)) :
    IsPlusLVIESolution ht₀T tNodes (fun _ ↦ 1) a K f lam x ↔
      ∀ t : Icc t₀ T,
        x t + (∑ j, resolventTransform t₀ K (a j) t.1 (-lam) * IccExtend ht₀T x (tNodes j)) =
          resolventTransform t₀ K f t.1 (-lam) := by
  rw [isPlusLVIESolution_iff_isLVIESolution_neg,
    isLVIESolution_one_iff_resolventTransform ht₀T tNodes ha hK hf (-lam) x]

end Papers.arxiv_2503_21452
