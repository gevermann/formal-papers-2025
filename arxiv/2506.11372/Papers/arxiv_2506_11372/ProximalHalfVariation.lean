module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Long Li, Liang Ding,
   "$\ell_{1}^{2}-\eta\ell_{2}^{2}$ regularization for sparse recovery", arXiv:2506.11372,
   https://arxiv.org/abs/2506.11372. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.ProximalGradient
public import PaperLib.Optimization.FirstOrder.Smoothness
public import PaperLib.Analysis.Variational.MoreauDecomposition
public import Papers.arxiv_2506_11372.Defs

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Semicontinuity.Basic

/-!
# Proximal Gradient Method and Half-Variation Operator

Formalization of Section 4 of Long Li and Liang Ding,
"$\ell_{1}^{2}-\eta\ell_{2}^{2}$ regularization for sparse recovery" (`arXiv:2506.11372`).

## Main declarations

* `IsCompositeStationary`, `ProxGradCondition`: stationarity condition
  $-\nabla f(x) \in \partial g(x)$ and standing assumptions (Condition 4.1).
* `proxGrad_compositeObj_antitone`, `proxGrad_strict_decrease_iff_not_stationary`,
  `proxGrad_tendsto_gradMapping_zero`, `proxGrad_limitPoint_stationary_of_bddBelow`,
  `proxGrad_limitPoint_stationary`: convergence of the constant-stepsize proximal gradient method.
* `phiPersp`, `variational_l1Sq_fin`, `variational_l1Sq_l2`: variational perspective
  representation of $\|\cdot\|_{\ell_1}^2$ on $\mathbb{R}^n$ and $\ell_2(\mathbb{N}, \mathbb{R})$.
* `softExcessSum`, `psiFun`, `existsUnique_root_psiFun`, `hvMu`, `hvLambda`, `hvThreshold`,
  `halfVariation`: the half-variation operator $\mathbb{H}_\alpha : \ell_2 \to \ell_2$
  and its soft-thresholding, sparsity, and $\ell_1$-norm API.
* `isProper_erealL1Sq`, `lowerSemicontinuous_erealL1Sq`, `convex_epigraph_erealL1Sq`,
  `proximalMap_erealL1Sq_eq_halfVariation`, `proximalMap_erealAlphaL1Sq_eq_halfVariation`,
  `isMinOn_halfVariation`: closed-form proximal operator of $\|\cdot\|_{\ell_1}^2$ and
  $\alpha \|\cdot\|_{\ell_1}^2$ on $\ell_2(\mathbb{N}, \mathbb{R})$.
* `hasFDerivAt_smoothObj`, `hasLipschitzGrad_smoothObj_exact`, `hasLipschitzGrad_smoothObj`:
  Lipschitz gradient bound for `smoothObj A y β`.
* `isMinOn_halfVariation_subproblem`, `proxGradStep_tikhonov_eq_halfVariation`,
  `hvStep`, `hvIter`, `hvStepLiteral`, `hvIterLiteral`, `hvIter_limitPoint_stationary`,
  `hvIterLiteral_one_limitPoint_stationary`: half-variation algorithm and convergence.

## Formalization Notes

In Eq. `\eqref{equ4.8}` and Algorithm `\label{alg2}`, the proximal step for
$g(x) = \alpha\|x\|_{\ell_1}^2$ with stepsize $t_k = 1 / L_k$ requires
$\mathrm{prox}_{t_k g} = \mathbb{H}_{\alpha / L_k}$ rather than $\mathbb{H}_\alpha$ (which
agrees when $L_k = 1$), and Theorem `\label{the4.9}` requires constant $L_k = \overline{L} > L/2$.
Both `hvIter` and `hvIterLiteral` are formalized; see `README.md#formalization-notes`.
-/

public section

noncomputable section

open scoped ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2506_11372

/-! ### Part A: Nonconvex proximal gradient method (Condition 4.1, Algorithm 1, Theorem 4.2) -/

section ProximalGradientMethod

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

/-- Composite stationarity $-\nabla f(x) \in \partial g(x)$ for $\min_x \{f(x) + g(x)\}$. -/
def IsCompositeStationary (gradF : X → X) (g : X → EReal) (x : X) : Prop :=
  -gradF x ∈ TauCeti.subdifferential (innerₗ X) g x

/-- Definitional expansion of `IsCompositeStationary`. -/
theorem isCompositeStationary_def (gradF : X → X) (g : X → EReal) (x : X) :
    IsCompositeStationary gradF g x =
      (-gradF x ∈ TauCeti.subdifferential (innerₗ X) g x) := by rfl

@[simp]
theorem isCompositeStationary_iff {gradF : X → X} {g : X → EReal} {x : X} :
    IsCompositeStationary gradF g x ↔
      -gradF x ∈ TauCeti.subdifferential (innerₗ X) g x := by rfl

/-- Standing regularity and optimality assumptions for nonconvex composite minimization
$\min_{x \in X} \{f(x) + g(x)\}$. -/
def ProxGradCondition (L : ℝ) (f : X → ℝ) (gradF : X → X) (g : X → EReal) : Prop :=
  TauCeti.IsProper g ∧ LowerSemicontinuous g ∧ Convex ℝ {p : X × ℝ | g p.1 ≤ p.2} ∧
    TauCeti.HasLipschitzGrad L f gradF ∧
    ∃ xOpt : X, ∀ z : X, TauCeti.erealCompositeObj f g xOpt ≤ TauCeti.erealCompositeObj f g z

/-- Definitional expansion of `ProxGradCondition`. -/
theorem proxGradCondition_def (L : ℝ) (f : X → ℝ) (gradF : X → X) (g : X → EReal) :
    ProxGradCondition L f gradF g =
      (TauCeti.IsProper g ∧ LowerSemicontinuous g ∧ Convex ℝ {p : X × ℝ | g p.1 ≤ p.2} ∧
        TauCeti.HasLipschitzGrad L f gradF ∧
        ∃ xOpt : X, ∀ z : X,
          TauCeti.erealCompositeObj f g xOpt ≤ TauCeti.erealCompositeObj f g z) := by rfl

@[simp]
theorem proxGradCondition_iff {L : ℝ} {f : X → ℝ} {gradF : X → X} {g : X → EReal} :
    ProxGradCondition L f gradF g ↔
      TauCeti.IsProper g ∧ LowerSemicontinuous g ∧ Convex ℝ {p : X × ℝ | g p.1 ≤ p.2} ∧
        TauCeti.HasLipschitzGrad L f gradF ∧
        ∃ xOpt : X, ∀ z : X,
          TauCeti.erealCompositeObj f g xOpt ≤ TauCeti.erealCompositeObj f g z := by rfl

private theorem apply_proxGradIter_ne_top_all [CompleteSpace X] (gradF : X → X) {g : X → EReal}
    {γ : ℝ≥0} (hg : TauCeti.IsProper g) (hlsc : LowerSemicontinuous g)
    (hconv : Convex ℝ {p : X × ℝ | g p.1 ≤ p.2}) (hγ : 0 < γ)
    {x₀ : X} (hx₀ : g x₀ ≠ ⊤) (k : ℕ) :
    g (TauCeti.proxGradIter gradF g γ x₀ k) ≠ ⊤ := by
  cases k with
  | zero => simpa [TauCeti.proxGradIter_zero] using hx₀
  | succ m =>
    exact TauCeti.apply_proxGradIter_ne_top gradF hg hlsc hconv hγ x₀ (Nat.succ_le_succ m.zero_le)

theorem proxGradStep_eq_self_iff_isCompositeStationary [CompleteSpace X] {gradF : X → X}
    {g : X → EReal} {γ : ℝ≥0} (hg : TauCeti.IsProper g) (hlsc : LowerSemicontinuous g)
    (hconv : Convex ℝ {p : X × ℝ | g p.1 ≤ p.2}) (hγ : 0 < γ) (x : X) :
    TauCeti.proxGradStep gradF g γ x = x ↔ IsCompositeStationary gradF g x := by
  rw [isCompositeStationary_iff]
  exact TauCeti.proxGradStep_eq_self_iff_neg_mem_subdifferential gradF hg hlsc hconv hγ x

/-- Vanishing of the gradient mapping characterizes composite stationary points. -/
theorem gradMapping_eq_zero_iff_isCompositeStationary [CompleteSpace X] {gradF : X → X}
    {g : X → EReal} {γ : ℝ≥0} (hg : TauCeti.IsProper g) (hlsc : LowerSemicontinuous g)
    (hconv : Convex ℝ {p : X × ℝ | g p.1 ≤ p.2}) (hγ : 0 < γ) (x : X) :
    TauCeti.gradMapping gradF g γ x = 0 ↔ IsCompositeStationary gradF g x := by
  rw [← TauCeti.proxGradStep_eq_self_iff_gradMapping_eq_zero gradF g hγ x]
  exact proxGradStep_eq_self_iff_isCompositeStationary hg hlsc hconv hγ x

/-- Objective monotonicity along constant-stepsize proximal gradient iterates ($\gamma L < 2$). -/
theorem proxGrad_compositeObj_antitone [CompleteSpace X] {L : ℝ} {f : X → ℝ} {gradF : X → X}
    {g : X → EReal} {γ : ℝ≥0} (hg : TauCeti.IsProper g) (hlsc : LowerSemicontinuous g)
    (hconv : Convex ℝ {p : X × ℝ | g p.1 ≤ p.2}) (hsmooth : TauCeti.HasLipschitzGrad L f gradF)
    (hγ : 0 < γ) (hγL : (γ : ℝ) * L < 2) {x₀ : X} (hx₀ : g x₀ ≠ ⊤) (k : ℕ) :
    TauCeti.compositeObj f g (TauCeti.proxGradIter gradF g γ x₀ (k + 1)) ≤
      TauCeti.compositeObj f g (TauCeti.proxGradIter gradF g γ x₀ k) := by
  have hxk := apply_proxGradIter_ne_top_all gradF hg hlsc hconv hγ hx₀ k
  have hdesc := TauCeti.compositeObj_proxGradStep_le hg hlsc hconv hγ
    hsmooth.apply_le_add_inner_add_div_norm_sq hxk
  rw [← TauCeti.proxGradIter_succ] at hdesc
  have hc : 0 ≤ (γ : ℝ) * (1 - (γ : ℝ) * L / 2) :=
    mul_nonneg (NNReal.coe_nonneg γ) (by linarith)
  linarith [mul_nonneg hc (sq_nonneg ‖TauCeti.gradMapping gradF g γ
    (TauCeti.proxGradIter gradF g γ x₀ k)‖)]

/-- Strict objective decrease occurs at step $k$ iff the iterate is not stationary. -/
theorem proxGrad_strict_decrease_iff_not_stationary [CompleteSpace X] {L : ℝ} {f : X → ℝ}
    {gradF : X → X} {g : X → EReal} {γ : ℝ≥0} (hg : TauCeti.IsProper g)
    (hlsc : LowerSemicontinuous g) (hconv : Convex ℝ {p : X × ℝ | g p.1 ≤ p.2})
    (hsmooth : TauCeti.HasLipschitzGrad L f gradF) (hγ : 0 < γ) (hγL : (γ : ℝ) * L < 2)
    {x₀ : X} (hx₀ : g x₀ ≠ ⊤) (k : ℕ) :
    TauCeti.compositeObj f g (TauCeti.proxGradIter gradF g γ x₀ (k + 1)) <
        TauCeti.compositeObj f g (TauCeti.proxGradIter gradF g γ x₀ k) ↔
      ¬ IsCompositeStationary gradF g (TauCeti.proxGradIter gradF g γ x₀ k) := by
  set xk := TauCeti.proxGradIter gradF g γ x₀ k
  constructor
  · intro hlt hstat
    have hfix : TauCeti.proxGradStep gradF g γ xk = xk :=
      (proxGradStep_eq_self_iff_isCompositeStationary hg hlsc hconv hγ xk).mpr hstat
    rw [TauCeti.proxGradIter_succ, hfix] at hlt; exact lt_irrefl _ hlt
  · intro hnot
    have hxk := apply_proxGradIter_ne_top_all gradF hg hlsc hconv hγ hx₀ k
    have hdesc := TauCeti.compositeObj_proxGradStep_le hg hlsc hconv hγ
      hsmooth.apply_le_add_inner_add_div_norm_sq hxk
    rw [← TauCeti.proxGradIter_succ] at hdesc
    have hgm_ne : TauCeti.gradMapping gradF g γ xk ≠ 0 := fun h0 ↦
      hnot ((gradMapping_eq_zero_iff_isCompositeStationary hg hlsc hconv hγ xk).mp h0)
    have hpos_c : 0 < (γ : ℝ) * (1 - (γ : ℝ) * L / 2) :=
      mul_pos (NNReal.coe_pos.mpr hγ) (by linarith)
    linarith [mul_pos hpos_c (sq_pos_of_pos (norm_pos_iff.mpr hgm_ne))]

/-- When the composite objective is bounded below on $\mathrm{dom}(g)$, the gradient-mapping norm
converges to zero along proximal gradient iterates with $\gamma L < 2$. -/
theorem proxGrad_tendsto_gradMapping_zero [CompleteSpace X] {L : ℝ} {f : X → ℝ} {gradF : X → X}
    {g : X → EReal} {γ : ℝ≥0} (hg : TauCeti.IsProper g) (hlsc : LowerSemicontinuous g)
    (hconv : Convex ℝ {p : X × ℝ | g p.1 ≤ p.2}) (hsmooth : TauCeti.HasLipschitzGrad L f gradF)
    (hγ : 0 < γ) (hγL : (γ : ℝ) * L < 2) {x₀ : X} (hx₀ : g x₀ ≠ ⊤)
    (hbdd : ∃ B : ℝ, ∀ z : X, g z ≠ ⊤ → B ≤ TauCeti.compositeObj f g z) :
    Filter.Tendsto
      (fun k ↦ ‖TauCeti.gradMapping gradF g γ (TauCeti.proxGradIter gradF g γ x₀ k)‖)
      Filter.atTop (nhds 0) := by
  obtain ⟨B, hB⟩ := hbdd
  let c : ℝ := (γ : ℝ) * (1 - (γ : ℝ) * L / 2)
  have hc : 0 < c := mul_pos (NNReal.coe_pos.mpr hγ) (by linarith)
  let seq : ℕ → ℝ := fun k ↦
    c * ‖TauCeti.gradMapping gradF g γ (TauCeti.proxGradIter gradF g γ x₀ k)‖ ^ 2
  have hstep : ∀ k : ℕ,
      seq k ≤ TauCeti.compositeObj f g (TauCeti.proxGradIter gradF g γ x₀ k) -
        TauCeti.compositeObj f g (TauCeti.proxGradIter gradF g γ x₀ (k + 1)) := by
    intro k
    have hxk := apply_proxGradIter_ne_top_all gradF hg hlsc hconv hγ hx₀ k
    have hdesc := TauCeti.compositeObj_proxGradStep_le hg hlsc hconv hγ
      hsmooth.apply_le_add_inner_add_div_norm_sq hxk
    rw [← TauCeti.proxGradIter_succ] at hdesc
    exact le_sub_iff_add_le.mpr (by simpa only [seq, c] using add_le_of_le_sub_left hdesc)
  have hsum_le : ∀ N : ℕ, ∑ k ∈ Finset.range N, seq k ≤
      TauCeti.compositeObj f g x₀ - B := by
    intro N
    have htel : ∑ k ∈ Finset.range N,
        (TauCeti.compositeObj f g (TauCeti.proxGradIter gradF g γ x₀ k) -
          TauCeti.compositeObj f g (TauCeti.proxGradIter gradF g γ x₀ (k + 1))) =
        TauCeti.compositeObj f g x₀ -
          TauCeti.compositeObj f g (TauCeti.proxGradIter gradF g γ x₀ N) := by
      induction N with
      | zero => simp [TauCeti.proxGradIter_zero]
      | succ n ih => rw [Finset.sum_range_succ, ih]; ring
    have hleN : ∑ k ∈ Finset.range N, seq k ≤ ∑ k ∈ Finset.range N,
        (TauCeti.compositeObj f g (TauCeti.proxGradIter gradF g γ x₀ k) -
          TauCeti.compositeObj f g (TauCeti.proxGradIter gradF g γ x₀ (k + 1))) :=
      Finset.sum_le_sum fun k _ ↦ hstep k
    rw [htel] at hleN
    linarith [hB _ (apply_proxGradIter_ne_top_all gradF hg hlsc hconv hγ hx₀ N)]
  have hsummable : Summable seq :=
    summable_of_sum_range_le (fun k ↦ mul_nonneg hc.le (sq_nonneg _)) hsum_le
  have hsq_zero : Filter.Tendsto
      (fun k ↦ ‖TauCeti.gradMapping gradF g γ (TauCeti.proxGradIter gradF g γ x₀ k)‖ ^ 2)
      Filter.atTop (nhds 0) := by
    have h1 := hsummable.tendsto_atTop_zero.const_mul c⁻¹
    simp only [mul_zero] at h1
    refine h1.congr fun k ↦ ?_
    change c⁻¹ * (c * _) = _; rw [inv_mul_cancel_left₀ hc.ne']
  have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq_zero
  rw [Real.sqrt_zero] at hsqrt
  exact hsqrt.congr fun k ↦ Real.sqrt_sq (norm_nonneg _)

/-- Every strong limit point of constant-stepsize proximal gradient iterates is stationary
whenever the composite objective is bounded below on $\mathrm{dom}(g)$. -/
theorem proxGrad_limitPoint_stationary_of_bddBelow [CompleteSpace X] {L : ℝ} {f : X → ℝ}
    {gradF : X → X} {g : X → EReal} {γ : ℝ≥0} (hg : TauCeti.IsProper g)
    (hlsc : LowerSemicontinuous g) (hconv : Convex ℝ {p : X × ℝ | g p.1 ≤ p.2})
    (hsmooth : TauCeti.HasLipschitzGrad L f gradF) (hγ : 0 < γ) (hγL : (γ : ℝ) * L < 2)
    {x₀ xStar : X} (hx₀ : g x₀ ≠ ⊤)
    (hbdd : ∃ B : ℝ, ∀ z : X, g z ≠ ⊤ → B ≤ TauCeti.compositeObj f g z)
    (hlim : ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Filter.Tendsto (fun j ↦ TauCeti.proxGradIter gradF g γ x₀ (φ j))
        Filter.atTop (nhds xStar)) :
    IsCompositeStationary gradF g xStar := by
  obtain ⟨φ, hφ_mono, hφ_tend⟩ := hlim
  have hnorm_zero := proxGrad_tendsto_gradMapping_zero hg hlsc hconv hsmooth hγ hγL hx₀ hbdd
  have hgm_zero : Filter.Tendsto
      (fun j ↦ TauCeti.gradMapping gradF g γ (TauCeti.proxGradIter gradF g γ x₀ (φ j)))
      Filter.atTop (nhds 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr (hnorm_zero.comp hφ_mono.tendsto_atTop)
  have hcont_gm : Continuous (TauCeti.gradMapping gradF g γ) := by
    have hfun : TauCeti.gradMapping gradF g γ =
        fun x ↦ (γ : ℝ)⁻¹ • (x - TauCeti.proximalMap g γ (x - (γ : ℝ) • gradF x)) := by
      ext x; rw [TauCeti.gradMapping_of_pos gradF g hγ x, TauCeti.proxGradStep_def]
    rw [hfun]
    have hprox : Continuous (TauCeti.proximalMap g γ) :=
      (TauCeti.lipschitzWith_proximalMap hg hconv hlsc hγ).continuous
    have harg : Continuous (fun x : X ↦ x - (γ : ℝ) • gradF x) :=
      continuous_id.sub (hsmooth.continuous_grad.const_smul (γ : ℝ))
    exact (continuous_id.sub (hprox.comp harg)).const_smul (γ : ℝ)⁻¹
  have hgm_star : Filter.Tendsto
      (fun j ↦ TauCeti.gradMapping gradF g γ (TauCeti.proxGradIter gradF g γ x₀ (φ j)))
      Filter.atTop (nhds (TauCeti.gradMapping gradF g γ xStar)) :=
    (hcont_gm.tendsto xStar).comp hφ_tend
  have hzero : TauCeti.gradMapping gradF g γ xStar = 0 := tendsto_nhds_unique hgm_star hgm_zero
  exact (gradMapping_eq_zero_iff_isCompositeStationary hg hlsc hconv hγ xStar).mp hzero

/-- Convergence of the constant-stepsize proximal gradient method under `ProxGradCondition`:
all strong limit points are stationary points. -/
theorem proxGrad_limitPoint_stationary [CompleteSpace X] {L : ℝ} {f : X → ℝ} {gradF : X → X}
    {g : X → EReal} {γ : ℝ≥0} (hcond : ProxGradCondition L f gradF g) (hγ : 0 < γ)
    (hγL : (γ : ℝ) * L < 2) {x₀ xStar : X} (hx₀ : g x₀ ≠ ⊤)
    (hlim : ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Filter.Tendsto (fun j ↦ TauCeti.proxGradIter gradF g γ x₀ (φ j))
        Filter.atTop (nhds xStar)) :
    IsCompositeStationary gradF g xStar := by
  rcases (proxGradCondition_iff.mp hcond) with ⟨hg, hlsc, hconv, hsmooth, xOpt, hOpt⟩
  have hxOpt_ne_top : g xOpt ≠ ⊤ := by
    obtain ⟨x₁, hx₁⟩ := hg.exists_ne_top
    have h1 : TauCeti.erealCompositeObj f g x₁ ≠ ⊤ := by
      rw [ne_eq, TauCeti.erealCompositeObj_eq_top_iff]; exact hx₁
    have hopt_ne_top : TauCeti.erealCompositeObj f g xOpt ≠ ⊤ :=
      ne_top_of_le_ne_top h1 (hOpt x₁)
    rwa [ne_eq, TauCeti.erealCompositeObj_eq_top_iff] at hopt_ne_top
  refine proxGrad_limitPoint_stationary_of_bddBelow hg hlsc hconv hsmooth hγ hγL hx₀ ?_ hlim
  refine ⟨TauCeti.compositeObj f g xOpt, fun z hz ↦ ?_⟩
  have hle := hOpt z
  rw [TauCeti.erealCompositeObj_eq_coe_compositeObj (hg.ne_bot xOpt) hxOpt_ne_top,
    TauCeti.erealCompositeObj_eq_coe_compositeObj (hg.ne_bot z) hz,
    EReal.coe_le_coe_iff] at hle
  exact hle

end ProximalGradientMethod

/-! ### Part B: Variational representation of $\|\cdot\|_{\ell_1}^2$ and half-variation
$\mathbb{H}_\alpha$ (Eq. 4.4, Lemma 4.3, Lemma 4.4, Definition 4.5) -/

section VariationalPerspective

/-- Perspective function $\varphi(s, t) = s^2 / t$ for $t > 0$, $0$ for $s = t = 0$, and $\infty$
otherwise. -/
def phiPersp (s t : ℝ) : EReal :=
  if 0 < t then ((s ^ 2 / t : ℝ) : EReal) else if s = 0 ∧ t = 0 then 0 else ⊤

/-- Definitional expansion of `phiPersp`. -/
theorem phiPersp_def (s t : ℝ) :
    phiPersp s t =
      if 0 < t then ((s ^ 2 / t : ℝ) : EReal) else if s = 0 ∧ t = 0 then 0 else ⊤ := by rfl

theorem phiPersp_of_pos (s : ℝ) {t : ℝ} (ht : 0 < t) :
    phiPersp s t = ((s ^ 2 / t : ℝ) : EReal) := by
  rw [phiPersp_def, ite_eq_left_iff.mpr fun h ↦ absurd ht h]

@[simp]
theorem phiPersp_zero_zero : phiPersp 0 0 = 0 := by rw [phiPersp_def]; simp

theorem phiPersp_of_ne_zero_zero {s : ℝ} (hs : s ≠ 0) : phiPersp s 0 = ⊤ := by
  rw [phiPersp_def]; simp [hs]

theorem phiPersp_of_neg (s : ℝ) {t : ℝ} (ht : t < 0) : phiPersp s t = ⊤ := by
  rw [phiPersp_def, ite_eq_right_iff.mpr fun h ↦ absurd (lt_trans ht h) (lt_irrefl _),
    ite_eq_right_iff.mpr fun h ↦ absurd h.2 ht.ne]

theorem phiPersp_nonneg (s t : ℝ) : 0 ≤ phiPersp s t := by
  rw [phiPersp_def]
  split_ifs with ht
  · exact EReal.coe_nonneg.mpr (div_nonneg (sq_nonneg s) ht.le)
  · exact le_rfl
  · exact le_top

theorem phiPersp_ne_bot (s t : ℝ) : phiPersp s t ≠ ⊥ :=
  ne_of_gt (lt_of_lt_of_le EReal.bot_lt_zero (phiPersp_nonneg s t))

private theorem ereal_finset_sum_coe {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    (∑ i ∈ s, (f i : EReal)) = ((∑ i ∈ s, f i : ℝ) : EReal) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, ih, EReal.coe_add]

private theorem ereal_finset_sum_ne_bot {ι : Type*} (s : Finset ι) (f : ι → EReal)
    (hbot : ∀ i ∈ s, f i ≠ ⊥) : ∑ i ∈ s, f i ≠ ⊥ := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, ne_eq, EReal.add_eq_bot_iff]; push Not
    exact ⟨hbot a (Finset.mem_insert_self a s),
      ih fun i hi ↦ hbot i (Finset.mem_insert_of_mem hi)⟩

private theorem ereal_finset_sum_eq_top_of_mem {ι : Type*} (s : Finset ι)
    (f : ι → EReal) (hbot : ∀ i ∈ s, f i ≠ ⊥) {i₀ : ι} (hi₀ : i₀ ∈ s) (htop : f i₀ = ⊤) :
    ∑ i ∈ s, f i = ⊤ := by
  classical
  rw [← Finset.add_sum_erase s f hi₀, htop]
  exact EReal.top_add_of_ne_bot
    (ereal_finset_sum_ne_bot _ f fun i hi ↦ hbot i (Finset.mem_of_mem_erase hi))

private theorem sq_sum_abs_le_sum_div_mul_sum {ι : Type*} (s : Finset ι) (x lam : ι → ℝ)
    (hlam0 : ∀ i ∈ s, 0 ≤ lam i) (hpos : ∀ i ∈ s, x i ≠ 0 → 0 < lam i) :
    (∑ i ∈ s, |x i|) ^ 2 ≤ (∑ i ∈ s, (x i) ^ 2 / lam i) * (∑ i ∈ s, lam i) := by
  classical
  let u : ι → ℝ := fun i ↦ if lam i = 0 then 0 else |x i| / Real.sqrt (lam i)
  let v : ι → ℝ := fun i ↦ Real.sqrt (lam i)
  have huv : ∑ i ∈ s, |x i| = ∑ i ∈ s, u i * v i := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    dsimp only [u, v]
    split_ifs with h0
    · have hxi : x i = 0 := by by_contra hne; exact (hpos i hi hne).ne' h0
      simp [hxi]
    · have hlt : 0 < lam i := lt_of_le_of_ne (hlam0 i hi) (Ne.symm h0)
      rw [div_mul_cancel₀ _ (Real.sqrt_pos.mpr hlt).ne']
  have hu2 : ∑ i ∈ s, (u i) ^ 2 = ∑ i ∈ s, (x i) ^ 2 / lam i := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    dsimp only [u]; split_ifs with h0
    · simp [h0]
    · rw [div_pow, sq_abs, Real.sq_sqrt (hlam0 i hi)]
  have hv2 : ∑ i ∈ s, (v i) ^ 2 = ∑ i ∈ s, lam i :=
    Finset.sum_congr rfl fun i hi ↦ Real.sq_sqrt (hlam0 i hi)
  rw [huv, ← hu2, ← hv2]; exact Finset.sum_mul_sq_le_sq_mul_sq s u v

/-- Variational representation of $\|\cdot\|_{\ell_1}^2$ on `EuclideanSpace ℝ (Fin n)`. -/
theorem variational_l1Sq_fin {n : ℕ} (hn : 0 < n) (x : EuclideanSpace ℝ (Fin n)) :
    (∀ lam : Fin n → ℝ, (∀ i, 0 ≤ lam i) → (∑ i, lam i = 1) →
      (((∑ i : Fin n, |x i|) ^ 2 : ℝ) : EReal) ≤ ∑ i : Fin n, phiPersp (x i) (lam i)) ∧
    let lamBar : Fin n → ℝ := fun i ↦
      if x = 0 then (1 / (n : ℝ)) else |x i| / ∑ j : Fin n, |x j|
    (∀ i, 0 ≤ lamBar i) ∧ (∑ i, lamBar i = 1) ∧
      ∑ i : Fin n, phiPersp (x i) (lamBar i) = (((∑ i : Fin n, |x i|) ^ 2 : ℝ) : EReal) := by
  classical
  constructor
  · intro lam hlam0 hlam1
    by_cases hpos : ∀ i : Fin n, x i ≠ 0 → 0 < lam i
    · have hphi : ∀ i : Fin n, phiPersp (x i) (lam i) = (((x i) ^ 2 / lam i : ℝ) : EReal) := by
        intro i; rcases eq_or_lt_of_le (hlam0 i) with h0 | hlt
        · have hxi : x i = 0 := by by_contra hne; exact (hpos i hne).ne' h0.symm
          rw [← h0, hxi, phiPersp_zero_zero]; simp
        · exact phiPersp_of_pos (x i) hlt
      simp_rw [hphi]
      rw [ereal_finset_sum_coe, EReal.coe_le_coe_iff]
      have hcs := sq_sum_abs_le_sum_div_mul_sum Finset.univ (fun i ↦ x i) lam
        (fun i _ ↦ hlam0 i) (fun i _ ↦ hpos i)
      rwa [hlam1, mul_one] at hcs
    · push Not at hpos; obtain ⟨i₀, hxi₀, hle0⟩ := hpos
      have h0 : lam i₀ = 0 := le_antisymm hle0 (hlam0 i₀)
      have htop : ∑ i : Fin n, phiPersp (x i) (lam i) = ⊤ :=
        ereal_finset_sum_eq_top_of_mem Finset.univ _
          (fun i _ ↦ phiPersp_ne_bot _ _) (Finset.mem_univ i₀)
          (by rw [h0, phiPersp_of_ne_zero_zero hxi₀])
      rw [htop]; exact le_top
  · dsimp only
    by_cases hx : x = 0
    · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      refine ⟨fun i ↦ ?_, ?_, ?_⟩
      · simp [hx, inv_nonneg.mpr hn_pos.le]
      · simp [hx, Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hn_pos.ne']
      · have hterm : ∀ i : Fin n,
            phiPersp (x i) (if x = 0 then 1 / (n : ℝ) else |x i| / ∑ j : Fin n, |x j|) = 0 := by
          intro i
          rw [ite_eq_left_iff.mpr fun h ↦ absurd hx h, phiPersp_of_pos _ (one_div_pos.mpr hn_pos)]
          simp [hx]
        simp_rw [hterm, Finset.sum_const_zero]; simp [hx]
    · have hS_pos : 0 < ∑ j : Fin n, |x j| := by
        have hex : ∃ j : Fin n, x j ≠ 0 := by
          by_contra hall; push Not at hall; exact hx (by ext j; exact hall j)
        obtain ⟨j₀, hj₀⟩ := hex
        exact lt_of_lt_of_le (abs_pos.mpr hj₀)
          (Finset.single_le_sum (fun j _ ↦ abs_nonneg (x j)) (Finset.mem_univ j₀))
      refine ⟨fun i ↦ ?_, ?_, ?_⟩
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hx]; exact div_nonneg (abs_nonneg _) hS_pos.le
      · simp_rw [ite_eq_right_iff.mpr fun h ↦ absurd h hx]
        rw [← Finset.sum_div, div_self hS_pos.ne']
      · set S := ∑ j : Fin n, |x j|
        have hterm : ∀ i : Fin n,
            phiPersp (x i) (if x = 0 then 1 / (n : ℝ) else |x i| / S) =
              (((|x i| * S : ℝ) : EReal)) := by
          intro i; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hx]
          by_cases hxi : x i = 0
          · simp [hxi]
          · have hlt : 0 < |x i| / S := div_pos (abs_pos.mpr hxi) hS_pos
            rw [phiPersp_of_pos _ hlt]; congr 1
            have habs_ne : |x i| ≠ 0 := abs_ne_zero.mpr hxi
            rw [← sq_abs (x i)]; field_simp [habs_ne, hS_pos.ne']
        simp_rw [hterm]; rw [ereal_finset_sum_coe, ← Finset.sum_mul, sq]

private def l1LamBar (x : lp (fun _ : ℕ ↦ ℝ) 2) (i : ℕ) : ℝ :=
  @ite ℝ (x = 0) (Classical.propDecidable _) ((2⁻¹ : ℝ) ^ (i + 1)) (|x i| / (l1Norm x).toReal)

private theorem l1LamBar_of_eq_zero {x : lp (fun _ : ℕ ↦ ℝ) 2} (hx : x = 0) (i : ℕ) :
    l1LamBar x i = (2⁻¹ : ℝ) ^ (i + 1) := by
  dsimp only [l1LamBar]
  rw [@ite_eq_left_of_eq_true _ _ (Classical.propDecidable _) _ _ (eq_true hx)]

private theorem l1LamBar_of_ne_zero {x : lp (fun _ : ℕ ↦ ℝ) 2} (hx : x ≠ 0) (i : ℕ) :
    l1LamBar x i = |x i| / (l1Norm x).toReal := by
  dsimp only [l1LamBar]
  rw [@ite_eq_right_of_eq_false _ _ (Classical.propDecidable _) _ _ (eq_false hx)]

/-- Infinite-dimensional variational representation of $\|\cdot\|_{\ell_1}^2$ on
$\ell_2(\mathbb{N}, \mathbb{R})$. -/
theorem variational_l1Sq_l2 {x : lp (fun _ : ℕ ↦ ℝ) 2} (hx : l1Norm x ≠ ⊤) :
    (∀ lam : ℕ → ℝ, (∀ i, 0 ≤ lam i) → Summable lam → (∑' i, lam i = 1) →
      (∀ i, x i ≠ 0 → 0 < lam i) → Summable (fun i ↦ (x i) ^ 2 / lam i) →
      (l1Norm x).toReal ^ 2 ≤ ∑' i : ℕ, (x i) ^ 2 / lam i) ∧
    let lamBar : ℕ → ℝ := fun i ↦
      @ite ℝ (x = 0) (Classical.propDecidable _) ((2⁻¹ : ℝ) ^ (i + 1))
        (|x i| / (l1Norm x).toReal)
    (∀ i, 0 ≤ lamBar i) ∧ Summable lamBar ∧ (∑' i, lamBar i = 1) ∧
      (∀ i, x i ≠ 0 → 0 < lamBar i) ∧
      Summable (fun i ↦ (x i) ^ 2 / lamBar i) ∧
      (∑' i : ℕ, (x i) ^ 2 / lamBar i = (l1Norm x).toReal ^ 2) := by
  classical
  constructor
  · intro lam hlam0 hlam_sum hlam1 hpos hdiv_sum
    have hx_sum : Summable fun i : ℕ ↦ |x i| := (l1Norm_ne_top_iff_summable x).mp hx
    set M := ∑' i : ℕ, (x i) ^ 2 / lam i
    have hM_nonneg : 0 ≤ M := tsum_nonneg fun i ↦ div_nonneg (sq_nonneg _) (hlam0 i)
    have hfin : ∀ s : Finset ℕ, ∑ i ∈ s, |x i| ≤ Real.sqrt M := by
      intro s
      have hcs := sq_sum_abs_le_sum_div_mul_sum s (fun i ↦ x i) lam
        (fun i _ ↦ hlam0 i) (fun i _ ↦ hpos i)
      have h1 : ∑ i ∈ s, (x i) ^ 2 / lam i ≤ M :=
        hdiv_sum.sum_le_tsum s fun i _ ↦ div_nonneg (sq_nonneg _) (hlam0 i)
      have h2 : ∑ i ∈ s, lam i ≤ 1 := by
        rw [← hlam1]; exact hlam_sum.sum_le_tsum s fun i _ ↦ hlam0 i
      have hsq : (∑ i ∈ s, |x i|) ^ 2 ≤ M :=
        hcs.trans ((mul_le_mul h1 h2 (Finset.sum_nonneg fun i _ ↦ hlam0 i) hM_nonneg).trans
          (mul_one M).le)
      rw [← Real.sqrt_sq (Finset.sum_nonneg fun i _ ↦ abs_nonneg _)]
      exact Real.sqrt_le_sqrt hsq
    have htsum_le : ∑' i : ℕ, |x i| ≤ Real.sqrt M := hx_sum.tsum_le_of_sum_le hfin
    rw [← toReal_l1Norm_eq_tsum] at htsum_le
    calc (l1Norm x).toReal ^ 2 ≤ (Real.sqrt M) ^ 2 :=
        pow_le_pow_left₀ ENNReal.toReal_nonneg htsum_le 2
      _ = M := Real.sq_sqrt hM_nonneg
  · dsimp only
    change (∀ i, 0 ≤ l1LamBar x i) ∧ Summable (l1LamBar x) ∧ (∑' i, l1LamBar x i = 1) ∧
      (∀ i, x i ≠ 0 → 0 < l1LamBar x i) ∧
      Summable (fun i ↦ (x i) ^ 2 / l1LamBar x i) ∧
      (∑' i : ℕ, (x i) ^ 2 / l1LamBar x i = (l1Norm x).toReal ^ 2)
    by_cases hx0 : x = 0
    · have hgeom : HasSum (fun i : ℕ ↦ (2⁻¹ : ℝ) ^ (i + 1)) 1 := by
        have h := (hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 2⁻¹)
          (by norm_num : (2⁻¹ : ℝ) < 1)).mul_left (2⁻¹ : ℝ)
        rw [show (2⁻¹ : ℝ) * (1 - 2⁻¹)⁻¹ = 1 by norm_num] at h
        exact h.congr_fun fun i ↦ by rw [pow_succ']
      have hlam_eq : l1LamBar x = fun i ↦ (2⁻¹ : ℝ) ^ (i + 1) := by
        ext i; exact l1LamBar_of_eq_zero hx0 i
      refine ⟨fun i ↦ ?_, ?_, ?_, fun i hi ↦ ?_, ?_, ?_⟩
      · rw [l1LamBar_of_eq_zero hx0 i]; positivity
      · rw [hlam_eq]; exact hgeom.summable
      · rw [hlam_eq]; exact hgeom.tsum_eq
      · exfalso; simp [hx0] at hi
      · simp [hx0, summable_zero]
      · simp [hx0]
    · have hx_sum : Summable fun i : ℕ ↦ |x i| := (l1Norm_ne_top_iff_summable x).mp hx
      set S := (l1Norm x).toReal
      have hS_pos : 0 < S :=
        ENNReal.toReal_pos (by rwa [ne_eq, l1Norm_eq_zero_iff]) hx
      have htsum_abs : ∑' i : ℕ, |x i| = S := (toReal_l1Norm_eq_tsum x).symm
      have hlam_eq : l1LamBar x = fun i ↦ |x i| / S := by
        ext i; exact l1LamBar_of_ne_zero hx0 i
      have hdiv_eq : (fun i : ℕ ↦ (x i) ^ 2 / l1LamBar x i) = fun i ↦ |x i| * S := by
        ext i; rw [l1LamBar_of_ne_zero hx0 i]
        by_cases hxi : x i = 0
        · simp [hxi]
        · have habs_ne : |x i| ≠ 0 := abs_ne_zero.mpr hxi
          rw [← sq_abs (x i)]; change |x i| ^ 2 / (|x i| / S) = _; field_simp [habs_ne, hS_pos.ne']
      refine ⟨fun i ↦ ?_, ?_, ?_, fun i hi ↦ ?_, ?_, ?_⟩
      · rw [l1LamBar_of_ne_zero hx0 i]; exact div_nonneg (abs_nonneg _) hS_pos.le
      · rw [hlam_eq]; exact hx_sum.div_const S
      · rw [hlam_eq, tsum_div_const, htsum_abs, div_self hS_pos.ne']
      · rw [l1LamBar_of_ne_zero hx0 i]; exact div_pos (abs_pos.mpr hi) hS_pos
      · rw [hdiv_eq]; exact hx_sum.mul_right S
      · rw [hdiv_eq, tsum_mul_right, htsum_abs, sq]

end VariationalPerspective

/-! ### Half-variation operator $\mathbb{H}_\alpha$ on $\ell_2(\mathbb{N}, \mathbb{R})$ -/

section HalfVariation

/-- Excess sum $\sum_{i \in \mathbb{N}} \max(|x_i| - \tau, 0)$. -/
def softExcessSum (x : lp (fun _ : ℕ ↦ ℝ) 2) (τ : ℝ) : ℝ :=
  ∑' i : ℕ, max (|x i| - τ) 0

theorem softExcessSum_def (x : lp (fun _ : ℕ ↦ ℝ) 2) (τ : ℝ) :
    softExcessSum x τ = ∑' i : ℕ, max (|x i| - τ) 0 := by rfl

/-- Root-finding function $\psi(\mu) = \sum_{i \in \mathbb{N}} [\sqrt{\alpha}|x_i| / \sqrt{\mu}
- 2\alpha]_+ - 1$. -/
def psiFun (α : ℝ) (x : lp (fun _ : ℕ ↦ ℝ) 2) (μ : ℝ) : ℝ :=
  (∑' i : ℕ, max (Real.sqrt α * |x i| / Real.sqrt μ - 2 * α) 0) - 1

theorem psiFun_def (α : ℝ) (x : lp (fun _ : ℕ ↦ ℝ) 2) (μ : ℝ) :
    psiFun α x μ = (∑' i : ℕ, max (Real.sqrt α * |x i| / Real.sqrt μ - 2 * α) 0) - 1 := by rfl

private theorem eventually_abs_le (x : lp (fun _ : ℕ ↦ ℝ) 2) {τ : ℝ} (hτ : 0 < τ) :
    ∃ N : ℕ, ∀ i ≥ N, |x i| ≤ τ := by
  have hsq := (summable_sq x).tendsto_atTop_zero
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hsq (Iio_mem_nhds (sq_pos_of_pos hτ)))
  refine ⟨N, fun i hi ↦ ?_⟩
  have hlt : |x i| ^ 2 < τ ^ 2 := by simpa [sq_abs] using hN i hi
  nlinarith [abs_nonneg (x i)]

private theorem finite_setOf_lt_abs (x : lp (fun _ : ℕ ↦ ℝ) 2) {τ : ℝ} (hτ : 0 < τ) :
    {i : ℕ | τ < |x i|}.Finite := by
  obtain ⟨N, hN⟩ := eventually_abs_le x hτ
  refine (Finset.finite_toSet (Finset.range N)).subset fun i hi ↦ ?_
  rw [Finset.mem_coe, Finset.mem_range]
  by_contra hge
  exact not_lt_of_ge (hN i (not_lt.mp hge)) hi

private theorem softExcessSum_eq_sum_range (x : lp (fun _ : ℕ ↦ ℝ) 2) {τ₀ : ℝ} (hτ₀ : 0 < τ₀) :
    ∃ N : ℕ, ∀ τ, τ₀ ≤ τ → softExcessSum x τ = ∑ i ∈ Finset.range N, max (|x i| - τ) 0 := by
  obtain ⟨N, hN⟩ := eventually_abs_le x hτ₀
  refine ⟨N, fun τ hτ ↦ ?_⟩
  rw [softExcessSum_def]
  refine tsum_eq_sum fun i hi ↦ ?_
  have hge : N ≤ i := not_lt.mp (by simpa [Finset.mem_range] using hi)
  exact max_eq_right (sub_nonpos.mpr ((hN i hge).trans hτ))

private theorem continuousOn_softExcessSum (x : lp (fun _ : ℕ ↦ ℝ) 2) :
    ContinuousOn (softExcessSum x) (Set.Ioi 0) := by
  intro τ hτ
  have hτ_pos : 0 < τ := hτ
  obtain ⟨N, hN⟩ := softExcessSum_eq_sum_range x (half_pos hτ_pos)
  have hcont_sum : Continuous (fun t : ℝ ↦ ∑ i ∈ Finset.range N, max (|x i| - t) 0) :=
    continuous_finsetSum (Finset.range N) fun i _ ↦
      (continuous_const.sub continuous_id).max continuous_const
  refine (hcont_sum.continuousAt.continuousWithinAt).congr_of_eventuallyEq ?_
    (hN τ (by linarith : τ / 2 ≤ τ))
  have hmem : Set.Ioi (τ / 2) ∈ nhdsWithin τ (Set.Ioi 0) :=
    nhdsWithin_le_nhds (Ioi_mem_nhds (by linarith : τ / 2 < τ))
  filter_upwards [hmem] with t ht
  exact hN t (le_of_lt ht)

private theorem softExcessSum_antitoneOn (x : lp (fun _ : ℕ ↦ ℝ) 2) :
    AntitoneOn (softExcessSum x) (Set.Ioi 0) := by
  intro τ₁ hτ₁ τ₂ _ hle
  obtain ⟨N, hN⟩ := softExcessSum_eq_sum_range x hτ₁
  rw [hN τ₁ le_rfl, hN τ₂ hle]
  exact Finset.sum_le_sum fun i _ ↦ max_le_max_right 0 (by linarith)

private theorem le_softExcessSum (x : lp (fun _ : ℕ ↦ ℝ) 2) {τ : ℝ} (hτ : 0 < τ) (i : ℕ) :
    max (|x i| - τ) 0 ≤ softExcessSum x τ := by
  obtain ⟨N, hN⟩ := eventually_abs_le x hτ
  have hN' : softExcessSum x τ = ∑ j ∈ Finset.range (max N (i + 1)), max (|x j| - τ) 0 := by
    rw [softExcessSum_def]
    refine tsum_eq_sum fun j hj ↦ ?_
    have hge : N ≤ j :=
      (le_max_left N (i + 1)).trans (not_lt.mp (by simpa [Finset.mem_range] using hj))
    exact max_eq_right (sub_nonpos.mpr (hN j hge))
  rw [hN']
  exact Finset.single_le_sum (fun j _ ↦ le_max_right (|x j| - τ) 0)
    (Finset.mem_range.mpr (lt_of_lt_of_le (Nat.lt_succ_self i) (le_max_right N (i + 1))))

private theorem exists_max_abs {x : lp (fun _ : ℕ ↦ ℝ) 2} (hx : x ≠ 0) :
    ∃ i₀ : ℕ, 0 < |x i₀| ∧ ∀ j : ℕ, |x j| ≤ |x i₀| := by
  have hex : ∃ j₀ : ℕ, x j₀ ≠ 0 := by
    by_contra h; push Not at h; exact hx (by ext j; exact h j)
  obtain ⟨j₀, hj₀⟩ := hex
  have hj₀_pos : 0 < |x j₀| := abs_pos.mpr hj₀
  obtain ⟨N, hN⟩ := eventually_abs_le x hj₀_pos
  set s := Finset.range (max N (j₀ + 1))
  have hj₀_mem : j₀ ∈ s :=
    Finset.mem_range.mpr (lt_of_lt_of_le (Nat.lt_succ_self j₀) (le_max_right N (j₀ + 1)))
  obtain ⟨i₀, hi₀, hmax⟩ := s.exists_max_image (fun j ↦ |x j|) ⟨j₀, hj₀_mem⟩
  refine ⟨i₀, lt_of_lt_of_le hj₀_pos (hmax j₀ hj₀_mem), fun j ↦ ?_⟩
  by_cases hj : j ∈ s
  · exact hmax j hj
  · exact (hN j ((le_max_left N (j₀ + 1)).trans (not_lt.mp (by simpa [s] using hj)))).trans
      (hmax j₀ hj₀_mem)

private theorem excess_arg_identity {α μ r : ℝ} (hα : 0 < α) (hμ : 0 < μ) :
    (2 * α / (2 * Real.sqrt (α * μ))) * (r - 2 * Real.sqrt (α * μ)) =
      Real.sqrt α * r / Real.sqrt μ - 2 * α := by
  have hsqα : Real.sqrt α * Real.sqrt α = α := Real.mul_self_sqrt hα.le
  have hτ_eq : 2 * Real.sqrt (α * μ) = 2 * Real.sqrt α * Real.sqrt μ := by
    rw [Real.sqrt_mul hα.le, mul_assoc]
  have hsqrtα_ne : Real.sqrt α ≠ 0 := (Real.sqrt_pos.mpr hα).ne'
  have hsqrtμ_ne : Real.sqrt μ ≠ 0 := (Real.sqrt_pos.mpr hμ).ne'
  rw [hτ_eq]
  field_simp [hsqrtα_ne, hsqrtμ_ne]
  calc α * (r - 2 * √α * √μ) = (√α * √α) * r - 2 * α * (√α * √μ) := by rw [hsqα]; ring
    _ = √α * (√α * r - 2 * α * √μ) := by ring

private theorem psiFun_eq_excess {α : ℝ} (hα : 0 < α) (x : lp (fun _ : ℕ ↦ ℝ) 2)
    {μ : ℝ} (hμ : 0 < μ) :
    psiFun α x μ =
      (2 * α / (2 * Real.sqrt (α * μ))) * softExcessSum x (2 * Real.sqrt (α * μ)) - 1 := by
  set τ := 2 * Real.sqrt (α * μ)
  have hτ : 0 < τ := mul_pos two_pos (Real.sqrt_pos.mpr (mul_pos hα hμ))
  have hc : 0 ≤ 2 * α / τ := div_nonneg (by positivity) hτ.le
  rw [psiFun_def, softExcessSum_def, ← tsum_mul_left]
  congr 1
  refine tsum_congr fun i ↦ ?_
  rw [mul_max_of_nonneg _ _ hc, mul_zero, excess_arg_identity hα hμ]

private theorem existsUnique_hvThreshold {α : ℝ} (hα : 0 < α) {x : lp (fun _ : ℕ ↦ ℝ) 2}
    (hx : x ≠ 0) : ∃! τ : ℝ, 0 < τ ∧ 2 * α * softExcessSum x τ = τ := by
  obtain ⟨i₀, hi₀_pos, hi₀_max⟩ := exists_max_abs hx
  set M := |x i₀|
  set g : ℝ → ℝ := fun τ ↦ (2 * α / τ) * softExcessSum x τ
  set τ₁ := α * M / (1 + 2 * α)
  have hτ₁_pos : 0 < τ₁ := by positivity
  have hτ₁_le_M : τ₁ ≤ M := by
    dsimp only [τ₁]; rw [div_le_iff₀ (by positivity : (0 : ℝ) < 1 + 2 * α)]; nlinarith
  have hg_cont : ContinuousOn g (Set.Icc τ₁ M) := by
    have hsub : Set.Icc τ₁ M ⊆ Set.Ioi 0 := fun t ht ↦ lt_of_lt_of_le hτ₁_pos ht.1
    refine ContinuousOn.mul ?_ ((continuousOn_softExcessSum x).mono hsub)
    exact continuousOn_const.div continuousOn_id fun t ht ↦ (hsub ht).ne'
  have hg_M : g M = 0 := by
    dsimp only [g]
    have hzero : softExcessSum x M = 0 := by
      rw [softExcessSum_def]
      exact tsum_eq_sum (s := ∅) fun j _ ↦ max_eq_right (sub_nonpos.mpr (hi₀_max j))
    rw [hzero, mul_zero]
  have hg_τ₁ : 1 ≤ g τ₁ := by
    have hge : M - τ₁ ≤ softExcessSum x τ₁ :=
      (le_max_left _ 0).trans (le_softExcessSum x hτ₁_pos i₀)
    have hcalc : (2 * α / τ₁) * (M - τ₁) = 2 * (1 + α) := by
      dsimp only [τ₁]
      have hden : 1 + 2 * α ≠ 0 := by positivity
      field_simp [hα.ne', hi₀_pos.ne', hden]; ring
    have hmul : (2 * α / τ₁) * (M - τ₁) ≤ g τ₁ :=
      mul_le_mul_of_nonneg_left hge (div_nonneg (by positivity) hτ₁_pos.le)
    linarith
  obtain ⟨τStar, hτStar_mem, hg_eq⟩ :=
    intermediate_value_Icc' hτ₁_le_M hg_cont ⟨by linarith, hg_τ₁⟩
  have hτStar_pos : 0 < τStar := lt_of_lt_of_le hτ₁_pos hτStar_mem.1
  have hspec : 2 * α * softExcessSum x τStar = τStar := by
    dsimp only [g] at hg_eq
    have h1 := congr_arg (· * τStar) hg_eq
    field_simp [hτStar_pos.ne'] at h1; linarith
  refine ⟨τStar, ⟨hτStar_pos, hspec⟩, fun τ ⟨hτ_pos, hτ_eq⟩ ↦ ?_⟩
  by_contra hne
  have hlt_absurd : ∀ a b : ℝ, 0 < a → a < b →
      2 * α * softExcessSum x a = a → 2 * α * softExcessSum x b = b → False := by
    intro a b ha hab ha_eq hb_eq
    have hSb_le_Sa : softExcessSum x b ≤ softExcessSum x a :=
      softExcessSum_antitoneOn x ha (lt_trans ha hab) hab.le
    nlinarith [lt_trans ha hab]
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact hlt_absurd τ τStar hτ_pos hlt hτ_eq hspec
  · exact hlt_absurd τStar τ hτStar_pos hgt hspec hτ_eq

/-- For $\alpha > 0$ and $x \neq 0$, there exists a unique positive root $\mu^* > 0$ of
$\psi(\mu) = 0$. -/
theorem existsUnique_root_psiFun {α : ℝ} (hα : 0 < α) {x : lp (fun _ : ℕ ↦ ℝ) 2} (hx : x ≠ 0) :
    ∃! μ : ℝ, 0 < μ ∧ psiFun α x μ = 0 := by
  obtain ⟨τStar, ⟨hτ_pos, hτ_eq⟩, hτ_uniq⟩ := existsUnique_hvThreshold hα hx
  set μStar := τStar ^ 2 / (4 * α)
  have hμ_pos : 0 < μStar := by positivity
  have hback : 2 * Real.sqrt (α * μStar) = τStar := by
    have hprod : α * μStar = (τStar / 2) ^ 2 := by
      dsimp only [μStar]; field_simp [hα.ne']; ring
    rw [hprod, Real.sqrt_sq (by linarith)]; ring
  refine ⟨μStar, ⟨hμ_pos, ?_⟩, fun μ ⟨hμ, hpsi⟩ ↦ ?_⟩
  · rw [psiFun_eq_excess hα x hμ_pos, hback, div_mul_eq_mul_div, hτ_eq, div_self hτ_pos.ne',
      sub_self]
  · set τ := 2 * Real.sqrt (α * μ)
    have hτ' : 0 < τ := mul_pos two_pos (Real.sqrt_pos.mpr (mul_pos hα hμ))
    rw [psiFun_eq_excess hα x hμ] at hpsi
    have hτ'_eq : 2 * α * softExcessSum x τ = τ := by
      have h1 : (2 * α / τ) * softExcessSum x τ = 1 := sub_eq_zero.mp hpsi
      have h2 := congr_arg (· * τ) h1
      field_simp [hτ'.ne'] at h2; linarith
    have hτ_eq_star : τ = τStar := hτ_uniq τ ⟨hτ', hτ'_eq⟩
    have hsq : τ ^ 2 = 4 * α * μ := by
      dsimp only [τ]; rw [mul_pow, Real.sq_sqrt (mul_pos hα hμ).le]; ring
    dsimp only [μStar]; rw [← hτ_eq_star, hsq]; field_simp [hα.ne']

/-- Unique positive root $\mu^* > 0$ of $\psi(\mu) = 0$ when $\alpha > 0$ and $x \neq 0$. -/
def hvMu (α : ℝ) (x : lp (fun _ : ℕ ↦ ℝ) 2) : ℝ :=
  @dite ℝ (0 < α ∧ x ≠ 0) (Classical.propDecidable _)
    (fun h ↦ (existsUnique_root_psiFun h.1 h.2).exists.choose) (fun _ ↦ 0)

theorem hvMu_def (α : ℝ) (x : lp (fun _ : ℕ ↦ ℝ) 2) :
    hvMu α x = @dite ℝ (0 < α ∧ x ≠ 0) (Classical.propDecidable _)
      (fun h ↦ (existsUnique_root_psiFun h.1 h.2).exists.choose) (fun _ ↦ 0) := by rfl

/-- Optimal multipliers $\lambda_i = [\sqrt{\alpha}|x_i| / \sqrt{\mu^*} - 2\alpha]_+$. -/
def hvLambda (α : ℝ) (x : lp (fun _ : ℕ ↦ ℝ) 2) (i : ℕ) : ℝ :=
  max (Real.sqrt α * |x i| / Real.sqrt (hvMu α x) - 2 * α) 0

theorem hvLambda_def (α : ℝ) (x : lp (fun _ : ℕ ↦ ℝ) 2) (i : ℕ) :
    hvLambda α x i = max (Real.sqrt α * |x i| / Real.sqrt (hvMu α x) - 2 * α) 0 := by rfl

/-- Soft-threshold level $\tau = 2\sqrt{\alpha \mu^*}$ associated with $\mathbb{H}_\alpha(x)$. -/
def hvThreshold (α : ℝ) (x : lp (fun _ : ℕ ↦ ℝ) 2) : ℝ :=
  2 * Real.sqrt (α * hvMu α x)

theorem hvThreshold_def (α : ℝ) (x : lp (fun _ : ℕ ↦ ℝ) 2) :
    hvThreshold α x = 2 * Real.sqrt (α * hvMu α x) := by rfl

theorem hvMu_spec {α : ℝ} (hα : 0 < α) {x : lp (fun _ : ℕ ↦ ℝ) 2} (hx : x ≠ 0) :
    0 < hvMu α x ∧ psiFun α x (hvMu α x) = 0 := by
  have hpos : hvMu α x = (existsUnique_root_psiFun hα hx).exists.choose := by
    rw [hvMu_def]
    exact @dite_eq_left_of_eq_true _ _ (Classical.propDecidable _) _ _ (eq_true ⟨hα, hx⟩)
  rw [hpos]
  exact (existsUnique_root_psiFun hα hx).exists.choose_spec

theorem hvMu_unique {α : ℝ} (hα : 0 < α) {x : lp (fun _ : ℕ ↦ ℝ) 2} (hx : x ≠ 0)
    {μ : ℝ} (hμ : 0 < μ) (hpsi : psiFun α x μ = 0) : μ = hvMu α x :=
  (existsUnique_root_psiFun hα hx).unique ⟨hμ, hpsi⟩ (hvMu_spec hα hx)

theorem hvThreshold_pos {α : ℝ} (hα : 0 < α) {x : lp (fun _ : ℕ ↦ ℝ) 2} (hx : x ≠ 0) :
    0 < hvThreshold α x := by
  rw [hvThreshold_def]
  exact mul_pos two_pos (Real.sqrt_pos.mpr (mul_pos hα (hvMu_spec hα hx).1))

theorem hvThreshold_spec {α : ℝ} (hα : 0 < α) {x : lp (fun _ : ℕ ↦ ℝ) 2} (hx : x ≠ 0) :
    2 * α * softExcessSum x (hvThreshold α x) = hvThreshold α x := by
  have ⟨hμ, hpsi⟩ := hvMu_spec hα hx
  rw [psiFun_eq_excess hα x hμ, ← hvThreshold_def] at hpsi
  have hτ := hvThreshold_pos hα hx
  have h1 : (2 * α / hvThreshold α x) * softExcessSum x (hvThreshold α x) = 1 :=
    sub_eq_zero.mp hpsi
  have h2 := congr_arg (· * hvThreshold α x) h1
  field_simp [hτ.ne'] at h2; linarith

/-- Uniqueness characterization of the half-variation threshold $\tau = 2\sqrt{\alpha \mu^*}$. -/
theorem hvThreshold_unique {α : ℝ} (hα : 0 < α) {x : lp (fun _ : ℕ ↦ ℝ) 2} (hx : x ≠ 0)
    {τ : ℝ} : (0 < τ ∧ 2 * α * softExcessSum x τ = τ) ↔ τ = hvThreshold α x := by
  constructor
  · intro h; exact (existsUnique_hvThreshold hα hx).unique h
      ⟨hvThreshold_pos hα hx, hvThreshold_spec hα hx⟩
  · rintro rfl; exact ⟨hvThreshold_pos hα hx, hvThreshold_spec hα hx⟩

theorem exists_hvThreshold_lt_abs {α : ℝ} (hα : 0 < α) {x : lp (fun _ : ℕ ↦ ℝ) 2} (hx : x ≠ 0) :
    ∃ j : ℕ, hvThreshold α x < |x j| := by
  by_contra h; push Not at h
  have hzero : softExcessSum x (hvThreshold α x) = 0 := by
    rw [softExcessSum_def]
    exact tsum_eq_sum (s := ∅) fun j _ ↦ max_eq_right (sub_nonpos.mpr (h j))
  have hspec := hvThreshold_spec hα hx
  rw [hzero, mul_zero] at hspec
  exact (hvThreshold_pos hα hx).ne hspec

theorem hvLambda_eq_mul_max {α : ℝ} (hα : 0 < α) {x : lp (fun _ : ℕ ↦ ℝ) 2} (hx : x ≠ 0)
    (i : ℕ) :
    hvLambda α x i =
      (2 * α / hvThreshold α x) * max (|x i| - hvThreshold α x) 0 := by
  have hμ := (hvMu_spec hα hx).1
  have hτ := hvThreshold_pos hα hx
  rw [hvLambda_def, mul_max_of_nonneg _ _ (div_nonneg (by positivity) hτ.le), mul_zero,
    hvThreshold_def, excess_arg_identity hα hμ]

private def halfVariationCoord (α : ℝ) (x : lp (fun _ : ℕ ↦ ℝ) 2) (i : ℕ) : ℝ :=
  @ite ℝ (0 < α ∧ x ≠ 0) (Classical.propDecidable _)
    ((hvLambda α x i / (hvLambda α x i + 2 * α)) * x i) 0

private theorem halfVariationCoord_of_pos {α : ℝ} (hα : 0 < α) {x : lp (fun _ : ℕ ↦ ℝ) 2}
    (hx : x ≠ 0) (i : ℕ) :
    halfVariationCoord α x i = (hvLambda α x i / (hvLambda α x i + 2 * α)) * x i := by
  dsimp only [halfVariationCoord]
  rw [@ite_eq_left_of_eq_true _ _ (Classical.propDecidable _) _ _ (eq_true ⟨hα, hx⟩)]

private theorem halfVariationCoord_of_neg {α : ℝ} {x : lp (fun _ : ℕ ↦ ℝ) 2}
    (h : ¬ (0 < α ∧ x ≠ 0)) (i : ℕ) : halfVariationCoord α x i = 0 := by
  dsimp only [halfVariationCoord]
  rw [@ite_eq_right_of_eq_false _ _ (Classical.propDecidable _) _ _ (eq_false h)]

private theorem halfVariation_memℓp (α : ℝ) (x : lp (fun _ : ℕ ↦ ℝ) 2) :
    Memℓp (fun i : ℕ ↦
      @ite ℝ (0 < α ∧ x ≠ 0) (Classical.propDecidable _)
        ((hvLambda α x i / (hvLambda α x i + 2 * α)) * x i) 0) 2 := by
  change Memℓp (halfVariationCoord α x) 2
  rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
  by_cases h : 0 < α ∧ x ≠ 0
  · obtain ⟨N, hN⟩ := eventually_abs_le x (hvThreshold_pos h.1 h.2)
    refine summable_of_ne_finset_zero (s := Finset.range N) fun i hi ↦ ?_
    have hge : N ≤ i := not_lt.mp (by simpa [Finset.mem_range] using hi)
    have hlam0 : hvLambda α x i = 0 := by
      rw [hvLambda_eq_mul_max h.1 h.2 i, max_eq_right (sub_nonpos.mpr (hN i hge)), mul_zero]
    rw [halfVariationCoord_of_pos h.1 h.2 i, hlam0]; simp
  · have hzero : (fun i : ℕ ↦ ‖halfVariationCoord α x i‖ ^ (2 : ℝ≥0∞).toReal) = fun _ ↦ 0 := by
      ext i; rw [halfVariationCoord_of_neg h i]; simp
    rw [hzero]; exact summable_zero

/-- The half-variation operator $\mathbb{H}_\alpha : \ell_2(\mathbb{N}, \mathbb{R}) \to
\ell_2(\mathbb{N}, \mathbb{R})$. -/
def halfVariation (α : ℝ) (x : lp (fun _ : ℕ ↦ ℝ) 2) : lp (fun _ : ℕ ↦ ℝ) 2 :=
  ⟨fun i ↦ @ite ℝ (0 < α ∧ x ≠ 0) (Classical.propDecidable _)
      ((hvLambda α x i / (hvLambda α x i + 2 * α)) * x i) 0,
    halfVariation_memℓp α x⟩

theorem halfVariation_apply_def (α : ℝ) (x : lp (fun _ : ℕ ↦ ℝ) 2) (i : ℕ) :
    halfVariation α x i = @ite ℝ (0 < α ∧ x ≠ 0) (Classical.propDecidable _)
      ((hvLambda α x i / (hvLambda α x i + 2 * α)) * x i) 0 := by rfl

@[simp]
theorem halfVariation_zero (α : ℝ) : halfVariation α 0 = 0 := by
  ext i
  rw [halfVariation_apply_def]
  change halfVariationCoord α 0 i = _
  rw [halfVariationCoord_of_neg (by simp)]; rfl

theorem halfVariation_apply_of_ne_zero {α : ℝ} (hα : 0 < α) {x : lp (fun _ : ℕ ↦ ℝ) 2}
    (hx : x ≠ 0) (i : ℕ) :
    halfVariation α x i = (hvLambda α x i / (hvLambda α x i + 2 * α)) * x i := by
  rw [halfVariation_apply_def]
  exact halfVariationCoord_of_pos hα hx i

theorem halfVariation_apply_eq_zero_of_abs_le {α : ℝ} (hα : 0 < α) {x : lp (fun _ : ℕ ↦ ℝ) 2}
    (hx : x ≠ 0) {i : ℕ} (hi : |x i| ≤ hvThreshold α x) :
    halfVariation α x i = 0 := by
  rw [halfVariation_apply_of_ne_zero hα hx i, hvLambda_eq_mul_max hα hx i,
    max_eq_right (sub_nonpos.mpr hi), mul_zero, zero_div, zero_mul]

theorem halfVariation_apply_of_lt_abs {α : ℝ} (hα : 0 < α) {x : lp (fun _ : ℕ ↦ ℝ) 2}
    (hx : x ≠ 0) {i : ℕ} (hi : hvThreshold α x < |x i|) :
    halfVariation α x i = ((|x i| - hvThreshold α x) / |x i|) * x i := by
  rw [halfVariation_apply_of_ne_zero hα hx i, hvLambda_eq_mul_max hα hx i,
    max_eq_left (sub_nonneg.mpr hi.le)]
  set τ := hvThreshold α x
  have hτ : 0 < τ := hvThreshold_pos hα hx
  have hxi : 0 < |x i| := lt_trans hτ hi
  congr 1; field_simp [hα.ne', hτ.ne', hxi.ne']; ring

/-- Soft-thresholding representation of the half-variation operator $\mathbb{H}_\alpha(x)$. -/
theorem halfVariation_eq_softThreshold {α : ℝ} (hα : 0 < α) {x : lp (fun _ : ℕ ↦ ℝ) 2}
    (hx : x ≠ 0) (i : ℕ) :
    halfVariation α x i =
      if |x i| ≤ hvThreshold α x then 0
      else ((|x i| - hvThreshold α x) / |x i|) * x i := by
  split_ifs with hle
  · exact halfVariation_apply_eq_zero_of_abs_le hα hx hle
  · exact halfVariation_apply_of_lt_abs hα hx (not_le.mp hle)

theorem abs_halfVariation_apply {α : ℝ} (hα : 0 < α) {x : lp (fun _ : ℕ ↦ ℝ) 2}
    (hx : x ≠ 0) (i : ℕ) :
    |halfVariation α x i| = max (|x i| - hvThreshold α x) 0 := by
  rw [halfVariation_eq_softThreshold hα hx i]
  split_ifs with hle
  · rw [abs_zero, max_eq_right (sub_nonpos.mpr hle)]
  · have hlt : hvThreshold α x < |x i| := not_le.mp hle
    have hxi : 0 < |x i| := lt_trans (hvThreshold_pos hα hx) hlt
    rw [abs_mul, abs_div, abs_of_nonneg (sub_nonneg.mpr hlt.le), abs_abs,
      div_mul_cancel₀ _ hxi.ne', max_eq_left (sub_nonneg.mpr hlt.le)]

/-- Every output of the half-variation operator is finitely supported (sparse). -/
theorem isSparse_halfVariation (α : ℝ) (x : lp (fun _ : ℕ ↦ ℝ) 2) :
    IsSparse (halfVariation α x) := by
  classical
  rw [isSparse_iff]
  by_cases h : 0 < α ∧ x ≠ 0
  · refine (finite_setOf_lt_abs x (hvThreshold_pos h.1 h.2)).subset fun i hi ↦ ?_
    rw [mem_supportSet_iff] at hi
    by_contra hle
    exact hi (halfVariation_apply_eq_zero_of_abs_le h.1 h.2 (not_lt.mp hle))
  · have h0 : halfVariation α x = 0 := by
      ext i; rw [halfVariation_apply_def]; exact halfVariationCoord_of_neg h i
    rw [h0, supportSet_zero]; exact Set.finite_empty

theorem toReal_l1Norm_halfVariation {α : ℝ} (hα : 0 < α) {x : lp (fun _ : ℕ ↦ ℝ) 2}
    (hx : x ≠ 0) :
    (l1Norm (halfVariation α x)).toReal = softExcessSum x (hvThreshold α x) := by
  rw [toReal_l1Norm_eq_tsum, softExcessSum_def]
  exact tsum_congr fun i ↦ abs_halfVariation_apply hα hx i

theorem two_mul_l1Norm_halfVariation {α : ℝ} (hα : 0 < α) {x : lp (fun _ : ℕ ↦ ℝ) 2}
    (hx : x ≠ 0) :
    2 * α * (l1Norm (halfVariation α x)).toReal = hvThreshold α x := by
  rw [toReal_l1Norm_halfVariation hα hx, hvThreshold_spec hα hx]

end HalfVariation

/-! ### Convexity, lower semicontinuity, and proximal map of $\|\cdot\|_{\ell_1}^2$ -/

section ProximalL1Sq

/-- `erealL1Sq` is proper on $\ell_2(\mathbb{N}, \mathbb{R})$. -/
theorem isProper_erealL1Sq : TauCeti.IsProper erealL1Sq :=
  TauCeti.isProper_iff.mpr ⟨erealL1Sq_ne_bot, ⟨0, by simp⟩⟩

/-- `erealAlphaL1Sq α` is proper on $\ell_2(\mathbb{N}, \mathbb{R})$. -/
theorem isProper_erealAlphaL1Sq (α : ℝ) : TauCeti.IsProper (erealAlphaL1Sq α) :=
  TauCeti.isProper_iff.mpr ⟨erealAlphaL1Sq_ne_bot α, ⟨0, by simp⟩⟩

/-- The extended $\ell_1$-norm is lower semicontinuous on $\ell_2(\mathbb{N}, \mathbb{R})$. -/
theorem lowerSemicontinuous_l1Norm : LowerSemicontinuous l1Norm := by
  have hsup : l1Norm = fun x ↦ ⨆ s : Finset ℕ, ∑ i ∈ s, ‖x i‖ₑ := by
    ext x; rw [l1Norm_def, tsum_eq_iSup_sum]
  rw [hsup]
  refine lowerSemicontinuous_iSup fun s ↦ (continuous_finsetSum s fun i _ ↦ ?_).lowerSemicontinuous
  refine continuous_eNorm.comp (LipschitzWith.continuous (K := 1) fun x y ↦ ?_)
  rw [ENNReal.coe_one, one_mul, eDist_eq_eNorm_sub, eDist_eq_eNorm_sub,
    ← ofReal_norm, ← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal (by simpa using lp.norm_apply_le_norm (by norm_num) (x - y) i)

/-- `erealAlphaL1Sq α` is lower semicontinuous on $\ell_2(\mathbb{N}, \mathbb{R})$. -/
theorem lowerSemicontinuous_erealAlphaL1Sq (α : ℝ) :
    LowerSemicontinuous (erealAlphaL1Sq α) := by
  rw [lowerSemicontinuous_iff_isClosed_preimage]
  intro y
  change IsClosed {x | erealAlphaL1Sq α x ≤ y}
  induction y with
  | bot =>
    have hempty : {x | erealAlphaL1Sq α x ≤ ⊥} = ∅ := by
      ext x; simp [erealAlphaL1Sq_ne_bot α x]
    rw [hempty]; exact isClosed_empty
  | top => simp
  | coe r =>
    by_cases hr : r < 0
    · have hempty : {x | erealAlphaL1Sq α x ≤ (r : EReal)} = ∅ := by
        ext x; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
        exact lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr hr)
          (by rw [erealAlphaL1Sq_def]; exact EReal.coe_ennreal_nonneg _)
      rw [hempty]; exact isClosed_empty
    · push Not at hr
      by_cases hα : α ≤ 0
      · have huniv : {x | erealAlphaL1Sq α x ≤ (r : EReal)} = Set.univ := by
          ext x; simp [erealAlphaL1Sq_def, ENNReal.ofReal_eq_zero.mpr hα, hr]
        rw [huniv]; exact isClosed_univ
      · push Not at hα
        have heq : {x | erealAlphaL1Sq α x ≤ (r : EReal)} =
            {x | l1Norm x ≤ ENNReal.ofReal (Real.sqrt (r / α))} := by
          ext x; simp only [Set.mem_ofPred_eq, erealAlphaL1Sq_def]
          have hr_coe : (r : EReal) = ((ENNReal.ofReal r : ℝ≥0∞) : EReal) := by
            rw [EReal.coe_ennreal_ofReal, max_eq_left hr]
          rw [hr_coe, EReal.coe_ennreal_le_coe_ennreal_iff]
          constructor
          · intro hle
            have hne_top : l1Norm x ≠ ⊤ := by
              intro htop
              rw [htop, ENNReal.top_pow two_ne_zero,
                ENNReal.mul_top (ENNReal.ofReal_pos.mpr hα).ne'] at hle
              exact ENNReal.ofReal_ne_top (top_le_iff.mp hle)
            have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
            rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hα.le, ENNReal.toReal_pow,
              ENNReal.toReal_ofReal hr] at hreal
            have hle_sqrt : (l1Norm x).toReal ≤ Real.sqrt (r / α) := by
              rw [← Real.sqrt_sq ENNReal.toReal_nonneg]
              exact Real.sqrt_le_sqrt ((le_div_iff₀' hα).mpr hreal)
            rw [← ENNReal.ofReal_toReal hne_top]; exact ENNReal.ofReal_le_ofReal hle_sqrt
          · intro hle
            have hne_top : l1Norm x ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle
            have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
            rw [ENNReal.toReal_ofReal (Real.sqrt_nonneg _)] at hreal
            have hsq : α * (l1Norm x).toReal ^ 2 ≤ r := by
              have h1 := pow_le_pow_left₀ ENNReal.toReal_nonneg hreal 2
              rw [Real.sq_sqrt (div_nonneg hr hα.le)] at h1; exact (le_div_iff₀' hα).mp h1
            have hlhs : ENNReal.ofReal α * (l1Norm x) ^ 2 =
                ENNReal.ofReal (α * (l1Norm x).toReal ^ 2) := by
              rw [ENNReal.ofReal_mul hα.le, ENNReal.ofReal_pow ENNReal.toReal_nonneg,
                ENNReal.ofReal_toReal hne_top]
            rw [hlhs]; exact ENNReal.ofReal_le_ofReal hsq
        rw [heq]; exact lowerSemicontinuous_l1Norm.isClosed_preimage _

/-- `erealL1Sq` is lower semicontinuous on $\ell_2(\mathbb{N}, \mathbb{R})$. -/
theorem lowerSemicontinuous_erealL1Sq : LowerSemicontinuous erealL1Sq := by
  have heq : erealL1Sq = erealAlphaL1Sq 1 := by
    ext x; rw [erealL1Sq_def, erealAlphaL1Sq_def, ENNReal.ofReal_one, one_mul]
  rw [heq]; exact lowerSemicontinuous_erealAlphaL1Sq 1

/-- The epigraph of `erealAlphaL1Sq α` is convex. -/
theorem convex_epigraph_erealAlphaL1Sq (α : ℝ) :
    Convex ℝ {p : lp (fun _ : ℕ ↦ ℝ) 2 × ℝ | erealAlphaL1Sq α p.1 ≤ p.2} := by
  intro p hp q hq a b ha hb hab
  simp only [Set.mem_ofPred_eq, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
    smul_eq_mul] at hp hq ⊢
  by_cases hα : α ≤ 0
  · have hzero : ∀ z, erealAlphaL1Sq α z = 0 := fun z ↦ by
      rw [erealAlphaL1Sq_def, ENNReal.ofReal_eq_zero.mpr hα, zero_mul]; rfl
    rw [hzero] at hp hq ⊢; rw [EReal.coe_nonneg]
    have hp0 : (0 : EReal) ≤ p.2 := hp; have hq0 : (0 : EReal) ≤ q.2 := hq
    rw [EReal.coe_nonneg] at hp0 hq0; nlinarith
  · push Not at hα
    have hp_ne_top : l1Norm p.1 ≠ ⊤ :=
      (erealAlphaL1Sq_ne_top_iff hα p.1).mp (ne_top_of_le_ne_top (EReal.coe_ne_top p.2) hp)
    have hq_ne_top : l1Norm q.1 ≠ ⊤ :=
      (erealAlphaL1Sq_ne_top_iff hα q.1).mp (ne_top_of_le_ne_top (EReal.coe_ne_top q.2) hq)
    have hp_real : α * (l1Norm p.1).toReal ^ 2 ≤ p.2 := by
      have h1 := EReal.toReal_le_toReal hp (erealAlphaL1Sq_ne_bot α p.1) (EReal.coe_ne_top p.2)
      rwa [toReal_erealAlphaL1Sq hα.le, EReal.toReal_coe] at h1
    have hq_real : α * (l1Norm q.1).toReal ^ 2 ≤ q.2 := by
      have h1 := EReal.toReal_le_toReal hq (erealAlphaL1Sq_ne_bot α q.1) (EReal.coe_ne_top q.2)
      rwa [toReal_erealAlphaL1Sq hα.le, EReal.toReal_coe] at h1
    set u := a • p.1 + b • q.1
    have hu_le : l1Norm u ≤ ENNReal.ofReal a * l1Norm p.1 + ENNReal.ofReal b * l1Norm q.1 := by
      calc l1Norm u ≤ l1Norm (a • p.1) + l1Norm (b • q.1) := l1Norm_add_le _ _
        _ = ‖a‖ₑ * l1Norm p.1 + ‖b‖ₑ * l1Norm q.1 := by rw [l1Norm_smul, l1Norm_smul]
        _ = ENNReal.ofReal a * l1Norm p.1 + ENNReal.ofReal b * l1Norm q.1 := by
          rw [← ofReal_norm, ← ofReal_norm, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
    have hrhs_ne_top : ENNReal.ofReal a * l1Norm p.1 + ENNReal.ofReal b * l1Norm q.1 ≠ ⊤ :=
      ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top hp_ne_top,
        ENNReal.mul_ne_top ENNReal.ofReal_ne_top hq_ne_top⟩
    have hu_ne_top : l1Norm u ≠ ⊤ := ne_top_of_le_ne_top hrhs_ne_top hu_le
    have hu_real : (l1Norm u).toReal ≤ a * (l1Norm p.1).toReal + b * (l1Norm q.1).toReal := by
      have h1 := ENNReal.toReal_mono hrhs_ne_top hu_le
      rwa [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hp_ne_top)
          (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hq_ne_top),
        ENNReal.toReal_mul, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal ha, ENNReal.toReal_ofReal hb] at h1
    have hconv_sq : (l1Norm u).toReal ^ 2 ≤
        a * (l1Norm p.1).toReal ^ 2 + b * (l1Norm q.1).toReal ^ 2 :=
      (pow_le_pow_left₀ ENNReal.toReal_nonneg hu_real 2).trans (by
        nlinarith [mul_nonneg (mul_nonneg ha hb)
          (sq_nonneg ((l1Norm p.1).toReal - (l1Norm q.1).toReal))])
    have hval : erealAlphaL1Sq α u = ((α * (l1Norm u).toReal ^ 2 : ℝ) : EReal) := by
      rw [← toReal_erealAlphaL1Sq hα.le,
        EReal.coe_toReal ((erealAlphaL1Sq_ne_top_iff hα u).mpr hu_ne_top)
          (erealAlphaL1Sq_ne_bot α u)]
    rw [hval, EReal.coe_le_coe_iff]; nlinarith

/-- The epigraph of `erealL1Sq` is convex. -/
theorem convex_epigraph_erealL1Sq :
    Convex ℝ {p : lp (fun _ : ℕ ↦ ℝ) 2 × ℝ | erealL1Sq p.1 ≤ p.2} := by
  have heq : erealL1Sq = erealAlphaL1Sq 1 := by
    ext x; rw [erealL1Sq_def, erealAlphaL1Sq_def, ENNReal.ofReal_one, one_mul]
  rw [heq]; exact convex_epigraph_erealAlphaL1Sq 1

/-- Core variational inequality characterizing `halfVariation α x`. -/
theorem inner_sub_halfVariation_le {α : ℝ} (hα : 0 < α) (x : lp (fun _ : ℕ ↦ ℝ) 2)
    {z : lp (fun _ : ℕ ↦ ℝ) 2} (hz : l1Norm z ≠ ⊤) :
    ⟪z - halfVariation α x, x - halfVariation α x⟫ ≤
      α * (l1Norm z).toReal ^ 2 - α * (l1Norm (halfVariation α x)).toReal ^ 2 := by
  by_cases hx : x = 0
  · subst hx
    simp only [halfVariation_zero, sub_zero, inner_zero_right, l1Norm_zero, ENNReal.toReal_zero,
      ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero]
    exact mul_nonneg hα.le (sq_nonneg _)
  · set u := halfVariation α x; set τ := hvThreshold α x
    have hτ : 0 < τ := hvThreshold_pos hα hx
    have hdiff_abs : ∀ i : ℕ, |x i - u i| ≤ τ := by
      intro i
      by_cases hle : |x i| ≤ τ
      · rw [halfVariation_apply_eq_zero_of_abs_le hα hx hle, sub_zero]; exact hle
      · have hlt : τ < |x i| := not_le.mp hle
        have hxi : 0 < |x i| := lt_trans hτ hlt
        rw [halfVariation_apply_of_lt_abs hα hx hlt,
          show x i - (|x i| - τ) / |x i| * x i = (τ / |x i|) * x i by
            field_simp [hxi.ne']; ring,
          abs_mul, abs_div, abs_of_pos hτ, abs_abs, div_mul_cancel₀ _ hxi.ne']
    have hz_inner : ⟪z, x - u⟫ ≤ τ * (l1Norm z).toReal := by
      have hhas := lp.hasSum_inner (𝕜 := ℝ) z (x - u)
      have hsum_z : Summable fun i : ℕ ↦ τ * |z i| :=
        ((l1Norm_ne_top_iff_summable z).mp hz).mul_left τ
      have hle_i : ∀ i : ℕ, ⟪z i, (x - u) i⟫ ≤ τ * |z i| := fun i ↦ by
        simp only [RCLike.inner_apply, conj_trivial, lp.coeFn_sub, Pi.sub_apply]
        calc (x i - u i) * z i ≤ |(x i - u i) * z i| := le_abs_self _
          _ = |x i - u i| * |z i| := abs_mul _ _
          _ ≤ τ * |z i| := mul_le_mul_of_nonneg_right (hdiff_abs i) (abs_nonneg _)
      rw [← hhas.tsum_eq, toReal_l1Norm_eq_tsum, ← tsum_mul_left]
      exact hhas.summable.tsum_le_tsum hle_i hsum_z
    have hu_inner : ⟪u, x - u⟫ = τ * (l1Norm u).toReal := by
      have hhas := lp.hasSum_inner (𝕜 := ℝ) u (x - u)
      have heq_i : ∀ i : ℕ, ⟪u i, (x - u) i⟫ = τ * |u i| := fun i ↦ by
        simp only [RCLike.inner_apply, conj_trivial, lp.coeFn_sub, Pi.sub_apply]
        by_cases hle : |x i| ≤ τ
        · rw [halfVariation_apply_eq_zero_of_abs_le hα hx hle]; simp
        · have hlt : τ < |x i| := not_le.mp hle
          have hxi : 0 < |x i| := lt_trans hτ hlt
          rw [abs_halfVariation_apply hα hx i, max_eq_left (sub_nonneg.mpr hlt.le),
            halfVariation_apply_of_lt_abs hα hx hlt]
          have hsq : (x i) ^ 2 = |x i| ^ 2 := (sq_abs (x i)).symm
          field_simp [hxi.ne']
          rw [show x i ^ 2 * (|x i| - τ) = |x i| ^ 2 * (|x i| - τ) by rw [hsq]]; ring
      rw [← hhas.tsum_eq, toReal_l1Norm_eq_tsum, ← tsum_mul_left]; exact tsum_congr heq_i
    have hinner : ⟪z - u, x - u⟫ ≤ τ * ((l1Norm z).toReal - (l1Norm u).toReal) := by
      rw [inner_sub_left]; linarith
    have hτ_eq : τ = 2 * α * (l1Norm u).toReal := (two_mul_l1Norm_halfVariation hα hx).symm
    rw [hτ_eq] at hinner
    nlinarith [mul_nonneg hα.le (sq_nonneg ((l1Norm z).toReal - (l1Norm u).toReal))]

/-- Closed-form proximal operator of $\|\cdot\|_{\ell_1}^2$:
$\mathrm{prox}_{\alpha \|\cdot\|_{\ell_1}^2}(x) = \mathbb{H}_\alpha(x)$. -/
theorem proximalMap_erealL1Sq_eq_halfVariation {α : ℝ≥0} (hα : 0 < α)
    (x : lp (fun _ : ℕ ↦ ℝ) 2) :
    TauCeti.proximalMap erealL1Sq α x = halfVariation (α : ℝ) x := by
  set u := halfVariation (α : ℝ) x
  have hα' : (0 : ℝ) < α := NNReal.coe_pos.mpr hα
  symm
  rw [TauCeti.eq_proximalMap_iff_mem_moreauYosidaResolvent isProper_erealL1Sq
      convex_epigraph_erealL1Sq lowerSemicontinuous_erealL1Sq hα,
    TauCeti.mem_moreauYosidaResolvent_iff_mem_subdifferential isProper_erealL1Sq
      convex_epigraph_erealL1Sq hα,
    TauCeti.mem_subdifferential_iff_forall_toReal_add_le _ erealL1Sq_ne_bot
      ((erealL1Sq_ne_top_iff u).mpr (isSparse_halfVariation (α : ℝ) x).l1Norm_ne_top)]
  intro z hz
  have hineq := inner_sub_halfVariation_le hα' x ((erealL1Sq_ne_top_iff z).mp hz)
  rw [toReal_erealL1Sq, toReal_erealL1Sq, innerₗ_apply_apply, real_inner_smul_right]
  have hdiv := mul_le_mul_of_nonneg_left hineq (inv_nonneg.mpr hα'.le)
  have h1 : (α : ℝ)⁻¹ * ((α : ℝ) * (l1Norm z).toReal ^ 2 - (α : ℝ) * (l1Norm u).toReal ^ 2) =
      (l1Norm z).toReal ^ 2 - (l1Norm u).toReal ^ 2 := by field_simp [hα'.ne']
  linarith

/-- Closed-form proximal operator of $\alpha \|\cdot\|_{\ell_1}^2$ at stepsize $t > 0$:
$\mathrm{prox}_{t (\alpha \|\cdot\|_{\ell_1}^2)}(x) = \mathbb{H}_{t \alpha}(x)$. -/
theorem proximalMap_erealAlphaL1Sq_eq_halfVariation {α : ℝ} (hα : 0 < α) {t : ℝ≥0} (ht : 0 < t)
    (x : lp (fun _ : ℕ ↦ ℝ) 2) :
    TauCeti.proximalMap (erealAlphaL1Sq α) t x = halfVariation ((t : ℝ) * α) x := by
  have ht' : (0 : ℝ) < t := NNReal.coe_pos.mpr ht
  set u := halfVariation ((t : ℝ) * α) x
  symm
  rw [TauCeti.eq_proximalMap_iff_mem_moreauYosidaResolvent (isProper_erealAlphaL1Sq α)
      (convex_epigraph_erealAlphaL1Sq α) (lowerSemicontinuous_erealAlphaL1Sq α) ht,
    TauCeti.mem_moreauYosidaResolvent_iff_mem_subdifferential (isProper_erealAlphaL1Sq α)
      (convex_epigraph_erealAlphaL1Sq α) ht,
    TauCeti.mem_subdifferential_iff_forall_toReal_add_le _ (erealAlphaL1Sq_ne_bot α)
      ((erealAlphaL1Sq_ne_top_iff hα u).mpr
        (isSparse_halfVariation ((t : ℝ) * α) x).l1Norm_ne_top)]
  intro z hz
  have hineq :=
    inner_sub_halfVariation_le (mul_pos ht' hα) x ((erealAlphaL1Sq_ne_top_iff hα z).mp hz)
  rw [toReal_erealAlphaL1Sq hα.le, toReal_erealAlphaL1Sq hα.le, innerₗ_apply_apply,
    real_inner_smul_right]
  have hdiv := mul_le_mul_of_nonneg_left hineq (inv_nonneg.mpr ht'.le)
  have h1 : (t : ℝ)⁻¹ * ((t : ℝ) * α * (l1Norm z).toReal ^ 2 -
      (t : ℝ) * α * (l1Norm u).toReal ^ 2) =
      α * (l1Norm z).toReal ^ 2 - α * (l1Norm u).toReal ^ 2 := by field_simp [ht'.ne']
  linarith

/-- Direct minimization characterization and uniqueness of `halfVariation α x`. -/
theorem isMinOn_halfVariation {α : ℝ} (hα : 0 < α) (x : lp (fun _ : ℕ ↦ ℝ) 2) :
    (∀ z : lp (fun _ : ℕ ↦ ℝ) 2,
      (((1 / 2 : ℝ) * ‖halfVariation α x - x‖ ^ 2 : ℝ) : EReal) +
          erealAlphaL1Sq α (halfVariation α x) ≤
        (((1 / 2 : ℝ) * ‖z - x‖ ^ 2 : ℝ) : EReal) + erealAlphaL1Sq α z) ∧
    ∀ v : lp (fun _ : ℕ ↦ ℝ) 2,
      (∀ z : lp (fun _ : ℕ ↦ ℝ) 2,
        (((1 / 2 : ℝ) * ‖v - x‖ ^ 2 : ℝ) : EReal) + erealAlphaL1Sq α v ≤
          (((1 / 2 : ℝ) * ‖z - x‖ ^ 2 : ℝ) : EReal) + erealAlphaL1Sq α z) →
      v = halfVariation α x := by
  set u := halfVariation α x
  have hu_ne_top : l1Norm u ≠ ⊤ := (isSparse_halfVariation α x).l1Norm_ne_top
  have hstrong : ∀ z : lp (fun _ : ℕ ↦ ℝ) 2, l1Norm z ≠ ⊤ →
      (1 / 2 : ℝ) * ‖u - x‖ ^ 2 + α * (l1Norm u).toReal ^ 2 + (1 / 2 : ℝ) * ‖z - u‖ ^ 2 ≤
        (1 / 2 : ℝ) * ‖z - x‖ ^ 2 + α * (l1Norm z).toReal ^ 2 := by
    intro z hz
    have hinner := inner_sub_halfVariation_le hα x hz
    have hpyth : ‖z - x‖ ^ 2 = ‖z - u‖ ^ 2 + ‖x - u‖ ^ 2 - 2 * ⟪z - u, x - u⟫ := by
      have hsub : z - x = (z - u) - (x - u) := by abel
      rw [hsub, norm_sub_sq_real]; ring
    rw [norm_sub_rev x u] at hpyth
    linarith
  have hcoe : ∀ z : lp (fun _ : ℕ ↦ ℝ) 2, l1Norm z ≠ ⊤ →
      erealAlphaL1Sq α z = ((α * (l1Norm z).toReal ^ 2 : ℝ) : EReal) := fun z hz ↦ by
    rw [← toReal_erealAlphaL1Sq hα.le,
      EReal.coe_toReal ((erealAlphaL1Sq_ne_top_iff hα z).mpr hz) (erealAlphaL1Sq_ne_bot α z)]
  refine ⟨fun z ↦ ?_, fun v hv ↦ ?_⟩
  · by_cases hz : l1Norm z = ⊤
    · have htop : erealAlphaL1Sq α z = ⊤ :=
        not_ne_iff.mp (mt (erealAlphaL1Sq_ne_top_iff hα z).mp (not_not.mpr hz))
      rw [htop, EReal.add_top_of_ne_bot (EReal.coe_ne_bot _)]; exact le_top
    · rw [hcoe u hu_ne_top, hcoe z hz, ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff]
      linarith [hstrong z hz, sq_nonneg ‖z - u‖]
  · have hv_le := hv u
    have hv_ne_top : l1Norm v ≠ ⊤ := by
      have hu_fin : (((1 / 2 : ℝ) * ‖u - x‖ ^ 2 : ℝ) : EReal) + erealAlphaL1Sq α u ≠ ⊤ :=
        EReal.add_ne_top (EReal.coe_ne_top _) ((erealAlphaL1Sq_ne_top_iff hα u).mpr hu_ne_top)
      have hv_fin : (((1 / 2 : ℝ) * ‖v - x‖ ^ 2 : ℝ) : EReal) + erealAlphaL1Sq α v ≠ ⊤ :=
        ne_top_of_le_ne_top hu_fin hv_le
      by_contra htop
      have htop' : erealAlphaL1Sq α v = ⊤ :=
        not_ne_iff.mp (mt (erealAlphaL1Sq_ne_top_iff hα v).mp (not_not.mpr htop))
      rw [htop', EReal.add_top_of_ne_bot (EReal.coe_ne_bot _)] at hv_fin
      exact hv_fin rfl
    rw [hcoe u hu_ne_top, hcoe v hv_ne_top, ← EReal.coe_add, ← EReal.coe_add,
      EReal.coe_le_coe_iff] at hv_le
    have hnorm0 : ‖v - u‖ ^ 2 ≤ 0 := by linarith [hstrong v hv_ne_top]
    have hnorm_eq : ‖v - u‖ = 0 := by nlinarith [norm_nonneg (v - u)]
    exact sub_eq_zero.mp (norm_eq_zero.mp hnorm_eq)

end ProximalL1Sq

/-! ### Part C: Smoothness of $f$, half-variation proximal step, and Algorithm 2 convergence -/

section SmoothnessAndAlgorithm2

section GeneralHilbertSmoothness

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

/-- Fréchet derivative of $f(x) = \frac{1}{2}\|Ax - y\|_Y^2 - \beta \|x\|_X^2$:
$\nabla f(x) = A^*(Ax - y) - 2\beta x$. -/
theorem hasFDerivAt_smoothObj (A : X →L[ℝ] Y) (y : Y) (β : ℝ) (x : X) :
    HasFDerivAt (smoothObj A y β) (innerSL ℝ (smoothGrad A y β x)) x := by
  have h1 : HasFDerivAt (fun z : X ↦ (1 / 2 : ℝ) * ‖A z - y‖ ^ 2)
      ((1 / 2 : ℝ) • (2 • (innerSL ℝ (A x - y)).comp A)) x := by
    have hsubA : HasFDerivAt (fun z : X ↦ A z - y) A x := by
      convert A.hasFDerivAt.sub (hasFDerivAt_const y x) using 1; simp
    exact (hsubA.norm_sq).const_mul (1 / 2 : ℝ)
  have h2 : HasFDerivAt (fun z : X ↦ β * ‖z‖ ^ 2)
      (β • (2 • (innerSL ℝ x).comp (ContinuousLinearMap.id ℝ X))) x :=
    ((hasFDerivAt_id x).norm_sq).const_mul β
  have hsub := h1.sub h2
  have hfun : (fun z : X ↦ (1 / 2 : ℝ) * ‖A z - y‖ ^ 2) - (fun z : X ↦ β * ‖z‖ ^ 2) =
      smoothObj A y β := by ext z; rw [Pi.sub_apply, smoothObj_def]
  rw [hfun] at hsub
  convert hsub using 1
  ext h
  simp only [sub_apply, smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
    innerSL_apply_apply, smoothGrad_def, smul_eq_mul, inner_sub_left, real_inner_smul_left,
    ContinuousLinearMap.adjoint_inner_left]
  ring

/-- Sharp Lipschitz gradient bound for `smoothObj A y β` with constant $\|A^* A - 2\beta I\|$. -/
theorem hasLipschitzGrad_smoothObj_exact (A : X →L[ℝ] Y) (y : Y) (β : ℝ) :
    TauCeti.HasLipschitzGrad
      ‖A.adjoint.comp A - (2 * β) • ContinuousLinearMap.id ℝ X‖
      (smoothObj A y β) (smoothGrad A y β) := by
  rw [TauCeti.hasLipschitzGrad_iff]
  refine ⟨norm_nonneg _, hasFDerivAt_smoothObj A y β, fun x z ↦ ?_⟩
  have hdiff : smoothGrad A y β x - smoothGrad A y β z =
      (A.adjoint.comp A - (2 * β) • ContinuousLinearMap.id ℝ X) (x - z) := by
    simp only [smoothGrad_def, sub_apply, ContinuousLinearMap.comp_apply, smul_apply,
      ContinuousLinearMap.id_apply, map_sub]
    abel
  rw [hdiff]
  exact ContinuousLinearMap.le_opNorm _ (x - z)

/-- Lipschitz gradient bound for `smoothObj A y β` with constant $\|A^* A\| + 2|\beta|$. -/
theorem hasLipschitzGrad_smoothObj (A : X →L[ℝ] Y) (y : Y) (β : ℝ) :
    TauCeti.HasLipschitzGrad (‖A.adjoint.comp A‖ + 2 * |β|)
      (smoothObj A y β) (smoothGrad A y β) := by
  refine (hasLipschitzGrad_smoothObj_exact A y β).mono ?_
  calc ‖A.adjoint.comp A - (2 * β) • ContinuousLinearMap.id ℝ X‖
      ≤ ‖A.adjoint.comp A‖ + ‖(2 * β) • ContinuousLinearMap.id ℝ X‖ := norm_sub_le _ _
    _ = ‖A.adjoint.comp A‖ + |2 * β| * ‖ContinuousLinearMap.id ℝ X‖ := by
      rw [norm_smul, Real.norm_eq_abs]
    _ ≤ ‖A.adjoint.comp A‖ + |2 * β| * 1 := by gcongr; exact ContinuousLinearMap.norm_id_le
    _ = ‖A.adjoint.comp A‖ + 2 * |β| := by rw [mul_one, abs_mul, abs_of_pos two_pos]

end GeneralHilbertSmoothness

section HalfVariationAlgorithm

variable {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

/-- Minimization of the half-variation subproblem with fixed parameter $\alpha > 0$. -/
theorem isMinOn_halfVariation_subproblem (A : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] Y) (y : Y)
    {α : ℝ} (hα : 0 < α) (β Lk : ℝ) (xk : lp (fun _ : ℕ ↦ ℝ) 2) :
    let u := xk + (2 * β / Lk) • xk - (1 / Lk) • A.adjoint (A xk - y)
    (∀ z : lp (fun _ : ℕ ↦ ℝ) 2,
      (((1 / 2 : ℝ) * ‖halfVariation α u - u‖ ^ 2 : ℝ) : EReal) +
          erealAlphaL1Sq α (halfVariation α u) ≤
        (((1 / 2 : ℝ) * ‖z - u‖ ^ 2 : ℝ) : EReal) + erealAlphaL1Sq α z) ∧
    ∀ v : lp (fun _ : ℕ ↦ ℝ) 2,
      (∀ z : lp (fun _ : ℕ ↦ ℝ) 2,
        (((1 / 2 : ℝ) * ‖v - u‖ ^ 2 : ℝ) : EReal) + erealAlphaL1Sq α v ≤
          (((1 / 2 : ℝ) * ‖z - u‖ ^ 2 : ℝ) : EReal) + erealAlphaL1Sq α z) →
      v = halfVariation α u :=
  isMinOn_halfVariation hα (xk + (2 * β / Lk) • xk - (1 / Lk) • A.adjoint (A xk - y))

/-- Exact proximal-gradient step for the split Tikhonov objective with stepsize
$t_k = 1 / L_k$. -/
theorem proxGradStep_tikhonov_eq_halfVariation (A : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] Y) (y : Y)
    {α : ℝ} (hα : 0 < α) (β : ℝ) {Lk : ℝ} (hLk : 0 < Lk) (xk : lp (fun _ : ℕ ↦ ℝ) 2) :
    TauCeti.proxGradStep (smoothGrad A y β) (erealAlphaL1Sq α)
        (⟨Lk⁻¹, inv_nonneg.mpr hLk.le⟩ : ℝ≥0) xk =
      halfVariation (α / Lk)
        (xk + (2 * β / Lk) • xk - (1 / Lk) • A.adjoint (A xk - y)) := by
  let γ : ℝ≥0 := ⟨Lk⁻¹, inv_nonneg.mpr hLk.le⟩
  have hγ : 0 < γ := NNReal.coe_pos.mp (inv_pos.mpr hLk)
  change TauCeti.proxGradStep (smoothGrad A y β) (erealAlphaL1Sq α) γ xk = _
  rw [TauCeti.proxGradStep_def, proximalMap_erealAlphaL1Sq_eq_halfVariation hα hγ]
  have hparam : (γ : ℝ) * α = α / Lk := by change Lk⁻¹ * α = α / Lk; rw [inv_mul_eq_div]
  have harg : xk - (γ : ℝ) • smoothGrad A y β xk =
      xk + (2 * β / Lk) • xk - (1 / Lk) • A.adjoint (A xk - y) := by
    rw [smoothGrad_def]
    change xk - Lk⁻¹ • (A.adjoint (A xk - y) - (2 * β) • xk) = _
    rw [smul_sub, smul_smul, one_div, show Lk⁻¹ * (2 * β) = 2 * β / Lk by ring]; abel
  rw [hparam, harg]

/-- One step of the repaired HV-$(\ell_1^2 - \eta\ell_2^2)$ algorithm using
$\mathbb{H}_{\alpha / \overline{L}}$. -/
def hvStep (A : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] Y) (y : Y) (α β Lbar : ℝ)
    (x : lp (fun _ : ℕ ↦ ℝ) 2) : lp (fun _ : ℕ ↦ ℝ) 2 :=
  halfVariation (α / Lbar) (x + (2 * β / Lbar) • x - (1 / Lbar) • A.adjoint (A x - y))

theorem hvStep_def (A : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] Y) (y : Y) (α β Lbar : ℝ)
    (x : lp (fun _ : ℕ ↦ ℝ) 2) :
    hvStep A y α β Lbar x =
      halfVariation (α / Lbar)
        (x + (2 * β / Lbar) • x - (1 / Lbar) • A.adjoint (A x - y)) := by rfl

/-- Iterates of the repaired HV-$(\ell_1^2 - \eta\ell_2^2)$ algorithm. -/
def hvIter (A : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] Y) (y : Y) (α β Lbar : ℝ)
    (x₀ : lp (fun _ : ℕ ↦ ℝ) 2) (k : ℕ) : lp (fun _ : ℕ ↦ ℝ) 2 :=
  (hvStep A y α β Lbar)^[k] x₀

theorem hvIter_def (A : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] Y) (y : Y) (α β Lbar : ℝ)
    (x₀ : lp (fun _ : ℕ ↦ ℝ) 2) (k : ℕ) :
    hvIter A y α β Lbar x₀ k = (hvStep A y α β Lbar)^[k] x₀ := by rfl

@[simp]
theorem hvIter_zero (A : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] Y) (y : Y) (α β Lbar : ℝ)
    (x₀ : lp (fun _ : ℕ ↦ ℝ) 2) : hvIter A y α β Lbar x₀ 0 = x₀ := by
  rw [hvIter_def, Function.iterate_zero_apply]

theorem hvIter_succ (A : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] Y) (y : Y) (α β Lbar : ℝ)
    (x₀ : lp (fun _ : ℕ ↦ ℝ) 2) (k : ℕ) :
    hvIter A y α β Lbar x₀ (k + 1) = hvStep A y α β Lbar (hvIter A y α β Lbar x₀ k) := by
  rw [hvIter_def, hvIter_def, Function.iterate_succ_apply']

/-- One step of the literal unscaled update using $\mathbb{H}_\alpha$. -/
def hvStepLiteral (A : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] Y) (y : Y) (α β Lbar : ℝ)
    (x : lp (fun _ : ℕ ↦ ℝ) 2) : lp (fun _ : ℕ ↦ ℝ) 2 :=
  halfVariation α (x + (2 * β / Lbar) • x - (1 / Lbar) • A.adjoint (A x - y))

theorem hvStepLiteral_def (A : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] Y) (y : Y) (α β Lbar : ℝ)
    (x : lp (fun _ : ℕ ↦ ℝ) 2) :
    hvStepLiteral A y α β Lbar x =
      halfVariation α (x + (2 * β / Lbar) • x - (1 / Lbar) • A.adjoint (A x - y)) := by rfl

/-- Iterates of the literal unscaled update. -/
def hvIterLiteral (A : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] Y) (y : Y) (α β Lbar : ℝ)
    (x₀ : lp (fun _ : ℕ ↦ ℝ) 2) (k : ℕ) : lp (fun _ : ℕ ↦ ℝ) 2 :=
  (hvStepLiteral A y α β Lbar)^[k] x₀

theorem hvIterLiteral_def (A : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] Y) (y : Y) (α β Lbar : ℝ)
    (x₀ : lp (fun _ : ℕ ↦ ℝ) 2) (k : ℕ) :
    hvIterLiteral A y α β Lbar x₀ k = (hvStepLiteral A y α β Lbar)^[k] x₀ := by rfl

@[simp]
theorem hvIterLiteral_zero (A : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] Y) (y : Y) (α β Lbar : ℝ)
    (x₀ : lp (fun _ : ℕ ↦ ℝ) 2) : hvIterLiteral A y α β Lbar x₀ 0 = x₀ := by
  rw [hvIterLiteral_def, Function.iterate_zero_apply]

theorem hvIterLiteral_succ (A : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] Y) (y : Y) (α β Lbar : ℝ)
    (x₀ : lp (fun _ : ℕ ↦ ℝ) 2) (k : ℕ) :
    hvIterLiteral A y α β Lbar x₀ (k + 1) =
      hvStepLiteral A y α β Lbar (hvIterLiteral A y α β Lbar x₀ k) := by
  rw [hvIterLiteral_def, hvIterLiteral_def, Function.iterate_succ_apply']

theorem hvStepLiteral_one_eq_hvStep (A : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] Y) (y : Y) (α β : ℝ)
    (x : lp (fun _ : ℕ ↦ ℝ) 2) : hvStepLiteral A y α β 1 x = hvStep A y α β 1 x := by
  rw [hvStepLiteral_def, hvStep_def]; simp only [div_one]

theorem hvIterLiteral_one_eq_hvIter (A : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] Y) (y : Y) (α β : ℝ)
    (x₀ : lp (fun _ : ℕ ↦ ℝ) 2) (k : ℕ) :
    hvIterLiteral A y α β 1 x₀ k = hvIter A y α β 1 x₀ k := by
  rw [hvIterLiteral_def, hvIter_def,
    show hvStepLiteral A y α β 1 = hvStep A y α β 1 from
      funext (hvStepLiteral_one_eq_hvStep A y α β)]

private theorem hvIter_eq_proxGradIter (A : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] Y) (y : Y)
    {α : ℝ} (hα : 0 < α) (β : ℝ) {Lbar : ℝ} (hLbar : 0 < Lbar)
    (x₀ : lp (fun _ : ℕ ↦ ℝ) 2) (k : ℕ) :
    hvIter A y α β Lbar x₀ k =
      TauCeti.proxGradIter (smoothGrad A y β) (erealAlphaL1Sq α)
        (⟨Lbar⁻¹, inv_nonneg.mpr hLbar.le⟩ : ℝ≥0) x₀ k := by
  let γ : ℝ≥0 := ⟨Lbar⁻¹, inv_nonneg.mpr hLbar.le⟩
  change hvIter A y α β Lbar x₀ k =
    TauCeti.proxGradIter (smoothGrad A y β) (erealAlphaL1Sq α) γ x₀ k
  rw [hvIter_def, TauCeti.proxGradIter_eq_iterate]
  have hstep : hvStep A y α β Lbar =
      TauCeti.proxGradStep (smoothGrad A y β) (erealAlphaL1Sq α) γ := by
    ext x i; rw [proxGradStep_tikhonov_eq_halfVariation A y hα β hLbar x, hvStep_def]
  rw [hstep]

/-- Convergence of the repaired HV-$(\ell_1^2 - \eta\ell_2^2)$ algorithm for
$0 \le \beta \le \alpha$, $\alpha > 0$, and $\overline{L} > (\|A^*A\| + 2|\beta|) / 2$:
the composite objective is non-increasing and every strong limit point is stationary. -/
theorem hvIter_limitPoint_stationary (A : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] Y) (y : Y)
    {α β Lbar : ℝ} (hβ : 0 ≤ β) (hβα : β ≤ α) (hα : 0 < α)
    (hLbar : (‖A.adjoint.comp A‖ + 2 * |β|) / 2 < Lbar) (hLbar_pos : 0 < Lbar)
    {x₀ : lp (fun _ : ℕ ↦ ℝ) 2} (hx₀ : l1Norm x₀ ≠ ⊤) :
    (∀ k : ℕ,
      smoothObj A y β (hvIter A y α β Lbar x₀ (k + 1)) +
          α * (l1Norm (hvIter A y α β Lbar x₀ (k + 1))).toReal ^ 2 ≤
        smoothObj A y β (hvIter A y α β Lbar x₀ k) +
          α * (l1Norm (hvIter A y α β Lbar x₀ k)).toReal ^ 2) ∧
    ∀ xStar : lp (fun _ : ℕ ↦ ℝ) 2,
      (∃ φ : ℕ → ℕ, StrictMono φ ∧
        Filter.Tendsto (fun j ↦ hvIter A y α β Lbar x₀ (φ j)) Filter.atTop (nhds xStar)) →
      IsCompositeStationary (smoothGrad A y β) (erealAlphaL1Sq α) xStar := by
  let γ : ℝ≥0 := ⟨Lbar⁻¹, inv_nonneg.mpr hLbar_pos.le⟩
  have hγ : 0 < γ := NNReal.coe_pos.mp (inv_pos.mpr hLbar_pos)
  have hγL : (γ : ℝ) * (‖A.adjoint.comp A‖ + 2 * |β|) < 2 := by
    change Lbar⁻¹ * (‖A.adjoint.comp A‖ + 2 * |β|) < 2
    rw [inv_mul_eq_div, div_lt_iff₀ hLbar_pos]; linarith
  have hx₀' : erealAlphaL1Sq α x₀ ≠ ⊤ := (erealAlphaL1Sq_ne_top_iff hα x₀).mpr hx₀
  have hsmooth := hasLipschitzGrad_smoothObj A y β
  have hbdd : ∃ B : ℝ, ∀ z : lp (fun _ : ℕ ↦ ℝ) 2,
      erealAlphaL1Sq α z ≠ ⊤ →
      B ≤ TauCeti.compositeObj (smoothObj A y β) (erealAlphaL1Sq α) z := by
    refine ⟨0, fun z hz ↦ ?_⟩
    have hz1 : l1Norm z ≠ ⊤ := (erealAlphaL1Sq_ne_top_iff hα z).mp hz
    rw [TauCeti.compositeObj_def, smoothObj_def, toReal_erealAlphaL1Sq hα.le]
    have hnorm : ‖z‖ ^ 2 ≤ (l1Norm z).toReal ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg z) (norm_le_toReal_l1Norm hz1) 2
    nlinarith [sq_nonneg ‖A z - y‖, sq_nonneg (l1Norm z).toReal]
  constructor
  · intro k
    have hanti := proxGrad_compositeObj_antitone (isProper_erealAlphaL1Sq α)
      (lowerSemicontinuous_erealAlphaL1Sq α) (convex_epigraph_erealAlphaL1Sq α)
      hsmooth hγ hγL hx₀' k
    simp only [TauCeti.compositeObj_def, toReal_erealAlphaL1Sq hα.le] at hanti
    rwa [hvIter_eq_proxGradIter A y hα β hLbar_pos x₀ (k + 1),
      hvIter_eq_proxGradIter A y hα β hLbar_pos x₀ k]
  · intro xStar ⟨φ, hφ_mono, hφ_tend⟩
    refine proxGrad_limitPoint_stationary_of_bddBelow (isProper_erealAlphaL1Sq α)
      (lowerSemicontinuous_erealAlphaL1Sq α) (convex_epigraph_erealAlphaL1Sq α)
      hsmooth hγ hγL hx₀' hbdd ⟨φ, hφ_mono, ?_⟩
    exact hφ_tend.congr fun j ↦ hvIter_eq_proxGradIter A y hα β hLbar_pos x₀ (φ j)

/-- When $\overline{L} = 1$ and $\|A^*A\| + 2|\beta| < 2$, the unscaled half-variation iteration
`hvIterLiteral` coincides with `hvIter`, decreases the objective monotonically, and every strong
limit point is stationary. -/
theorem hvIterLiteral_one_limitPoint_stationary (A : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] Y) (y : Y)
    {α β : ℝ} (hβ : 0 ≤ β) (hβα : β ≤ α) (hα : 0 < α)
    (hL : ‖A.adjoint.comp A‖ + 2 * |β| < 2)
    {x₀ : lp (fun _ : ℕ ↦ ℝ) 2} (hx₀ : l1Norm x₀ ≠ ⊤) :
    (∀ k : ℕ,
      smoothObj A y β (hvIterLiteral A y α β 1 x₀ (k + 1)) +
          α * (l1Norm (hvIterLiteral A y α β 1 x₀ (k + 1))).toReal ^ 2 ≤
        smoothObj A y β (hvIterLiteral A y α β 1 x₀ k) +
          α * (l1Norm (hvIterLiteral A y α β 1 x₀ k)).toReal ^ 2) ∧
    ∀ xStar : lp (fun _ : ℕ ↦ ℝ) 2,
      (∃ φ : ℕ → ℕ, StrictMono φ ∧
        Filter.Tendsto (fun j ↦ hvIterLiteral A y α β 1 x₀ (φ j)) Filter.atTop (nhds xStar)) →
      IsCompositeStationary (smoothGrad A y β) (erealAlphaL1Sq α) xStar := by
  have hmain := hvIter_limitPoint_stationary A y hβ hβα hα (by linarith) one_pos hx₀
  simp_rw [hvIterLiteral_one_eq_hvIter]
  exact hmain

end HalfVariationAlgorithm

end SmoothnessAndAlgorithm2

end Papers.arxiv_2506_11372
