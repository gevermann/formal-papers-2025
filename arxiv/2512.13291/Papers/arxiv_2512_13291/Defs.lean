module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergio Junquera, "A non-local quenching
   system with coupled and uncoupled singular absorption terms", arXiv:2512.13291,
   https://arxiv.org/abs/2512.13291. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.IntegralOperator.CompactKernel
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.OpenPos

/-!
# Foundations for the Non-Local Quenching System: Domains, Kernels, and Diffusion Operator

Core definitions and operator-theoretic API for the non-local reaction-diffusion quenching system
with coupled and uncoupled singular absorption terms on a bounded connected open domain
$\Omega \subset \mathbb{R}^N$:
$$
u_t(x, t) = \int_\Omega J(x - y) u(y, t)\,dy + \int_{\mathbb{R}^N \setminus \Omega} J(x - y)\,dy
  - u(x, t) - \lambda v^{-p} u^{-\alpha}(x, t),
$$
$$
v_t(x, t) = \int_\Omega J(x - y) v(y, t)\,dy + \int_{\mathbb{R}^N \setminus \Omega} J(x - y)\,dy
  - v(x, t) - \mu u^{-q} v^{-\beta}(x, t).
$$

## Main declarations

* `Papers.arxiv_2512_13291.IsNonlocalDomain`: open, bounded, nonempty, preconnected domains in
  `EuclideanSpace ℝ (Fin N)` with `0 < N`, together with compactness and connectedness of the
  closure, finite positive measure, and nonempty frontier.
* `Papers.arxiv_2512_13291.IsNonlocalKernel`: nonnegative $C^1$ radially decreasing
  unit-mass kernels $J : \mathbb{R}^N \to \mathbb{R}$, with strict positivity near $0$.
* `Papers.arxiv_2512_13291.IsPosParams`: positive coupling and absorption parameters
  $\lambda, \mu, p, q, \alpha, \beta > 0$.
* `Papers.arxiv_2512_13291.shiftedTimeInterval`, `Papers.arxiv_2512_13291.timeInterval`:
  half-open intervals $[\tau_0, \tau)$ and $[0, T)$ supporting finite and infinite horizons.
* `Papers.arxiv_2512_13291.domainMeasure`, `Papers.arxiv_2512_13291.kernelOp`: restricted
  Lebesgue measure on `closure Ω` and compact linear integral operator on `C(closure Ω, ℝ)`,
  with monotonicity and strict sub-Markovianity (`exists_kernelOp_one_lt_one`).
* `Papers.arxiv_2512_13291.complementIntegral`, `Papers.arxiv_2512_13291.nonlocalDiff`:
  non-local diffusion operator with Dirichlet exterior value $1$, plus the linearization identity
  around the constant function $1$.

## Source correspondence

* `quenching_system_with_extra_terms_251021.tex` (arXiv:2512.13291):
  Section 1 (domain, kernel, parameter assumptions, and non-local diffusion operator).

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2512_13291

/-! ### Section 1: Domains, Kernels, and Parameters -/

section DomainKernelParams

/-- A domain $\Omega \subset \mathbb{R}^N$ ($N > 0$) admissible for the non-local quenching
system: positive ambient dimension, open, bounded, nonempty, and preconnected. -/
def IsNonlocalDomain {N : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin N))) : Prop :=
  0 < N ∧ IsOpen Ω ∧ Bornology.IsBounded Ω ∧ Ω.Nonempty ∧ IsPreconnected Ω

/-- Definitional expansion of `IsNonlocalDomain`. -/
theorem isNonlocalDomain_def {N : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin N))) :
    IsNonlocalDomain Ω =
      (0 < N ∧ IsOpen Ω ∧ Bornology.IsBounded Ω ∧ Ω.Nonempty ∧ IsPreconnected Ω) := by rfl

/-- Characterization of `IsNonlocalDomain`. -/
@[simp, grind =]
theorem isNonlocalDomain_iff {N : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin N))) :
    IsNonlocalDomain Ω ↔
      0 < N ∧ IsOpen Ω ∧ Bornology.IsBounded Ω ∧ Ω.Nonempty ∧ IsPreconnected Ω := Iff.rfl

/-- Positive ambient dimension of an admissible domain. -/
theorem IsNonlocalDomain.dim_pos {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsNonlocalDomain Ω) : 0 < N := hΩ.1

/-- Openness of an admissible domain. -/
theorem IsNonlocalDomain.isOpen {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsNonlocalDomain Ω) : IsOpen Ω := hΩ.2.1

/-- Boundedness of an admissible domain. -/
theorem IsNonlocalDomain.isBounded {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsNonlocalDomain Ω) : Bornology.IsBounded Ω := hΩ.2.2.1

/-- Nonemptiness of an admissible domain. -/
theorem IsNonlocalDomain.nonempty {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsNonlocalDomain Ω) : Ω.Nonempty := hΩ.2.2.2.1

/-- Preconnectedness of an admissible domain. -/
theorem IsNonlocalDomain.isPreconnected {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsNonlocalDomain Ω) : IsPreconnected Ω := hΩ.2.2.2.2

/-- Measurability of an admissible domain. -/
theorem IsNonlocalDomain.measurableSet {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsNonlocalDomain Ω) : MeasurableSet Ω := hΩ.isOpen.measurableSet

theorem IsNonlocalDomain.isCompact_closure {N : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : IsNonlocalDomain Ω) :
    IsCompact (closure Ω) :=
  Metric.isCompact_of_isClosed_isBounded isClosed_closure hΩ.isBounded.closure

theorem IsNonlocalDomain.compactSpace_closure {N : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : IsNonlocalDomain Ω) :
    CompactSpace (closure Ω) :=
  isCompact_iff_compactSpace.mp hΩ.isCompact_closure

theorem IsNonlocalDomain.nonempty_closure {N : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : IsNonlocalDomain Ω) :
    (closure Ω).Nonempty :=
  hΩ.nonempty.closure

theorem IsNonlocalDomain.isConnected_closure {N : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : IsNonlocalDomain Ω) :
    IsConnected (closure Ω) :=
  ⟨hΩ.nonempty_closure, hΩ.isPreconnected.closure⟩

theorem IsNonlocalDomain.measure_lt_top {N : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : IsNonlocalDomain Ω) :
    volume Ω < ⊤ :=
  hΩ.isBounded.measure_lt_top

theorem IsNonlocalDomain.measure_pos {N : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : IsNonlocalDomain Ω) :
    0 < volume Ω :=
  hΩ.isOpen.measure_pos volume hΩ.nonempty

theorem IsNonlocalDomain.frontier_nonempty {N : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : IsNonlocalDomain Ω) :
    (frontier Ω).Nonempty := by
  by_contra hne
  rw [Set.not_nonempty_iff_eq_empty] at hne
  have hcl : closure Ω ⊆ Ω := by
    have hfront : closure Ω \ interior Ω = ∅ := hne
    rw [hΩ.isOpen.interior_eq, Set.sdiff_eq_empty] at hfront
    exact hfront
  have hclosed : IsClosed Ω := closure_subset_iff_isClosed.mp hcl
  have hclopen : IsClopen Ω := ⟨hclosed, hΩ.isOpen⟩
  rcases isClopen_iff.mp hclopen with rfl | h_univ
  · exact Set.not_nonempty_empty hΩ.nonempty
  · obtain ⟨R, hR⟩ := hΩ.isBounded.subset_ball (0 : EuclideanSpace ℝ (Fin N))
    let e0 : EuclideanSpace ℝ (Fin N) := EuclideanSpace.single ⟨0, hΩ.dim_pos⟩ (1 : ℝ)
    have he0 : ‖e0‖ = 1 := by
      rw [PiLp.norm_single, norm_one]
    let x : EuclideanSpace ℝ (Fin N) := (max R 0 + 1) • e0
    have hx_mem : x ∈ Ω := h_univ ▸ Set.mem_univ x
    have hx_ball := hR hx_mem
    rw [Metric.mem_ball, dist_zero_right, norm_smul, he0, mul_one,
      Real.norm_of_nonneg (by positivity)] at hx_ball
    linarith [le_max_left R 0]

/-- An admissible non-local diffusion kernel $J : \mathbb{R}^N \to \mathbb{R}$: nonnegative,
$C^1$, radially decreasing (hence radially symmetric), integrable, and of total integral $1$. -/
def IsNonlocalKernel {N : ℕ} (J : EuclideanSpace ℝ (Fin N) → ℝ) : Prop :=
  (∀ x, 0 ≤ J x) ∧
  ContDiff ℝ 1 J ∧
  (∀ x y, ‖x‖ ≤ ‖y‖ → J y ≤ J x) ∧
  Integrable J volume ∧
  (∫ s, J s = 1)

/-- Definitional expansion of `IsNonlocalKernel`. -/
theorem isNonlocalKernel_def {N : ℕ} (J : EuclideanSpace ℝ (Fin N) → ℝ) :
    IsNonlocalKernel J =
      ((∀ x, 0 ≤ J x) ∧
       ContDiff ℝ 1 J ∧
       (∀ x y, ‖x‖ ≤ ‖y‖ → J y ≤ J x) ∧
       Integrable J volume ∧
       (∫ s, J s = 1)) := by rfl

/-- Characterization of `IsNonlocalKernel`. -/
@[simp, grind =]
theorem isNonlocalKernel_iff {N : ℕ} (J : EuclideanSpace ℝ (Fin N) → ℝ) :
    IsNonlocalKernel J ↔
      (∀ x, 0 ≤ J x) ∧
      ContDiff ℝ 1 J ∧
      (∀ x y, ‖x‖ ≤ ‖y‖ → J y ≤ J x) ∧
      Integrable J volume ∧
      (∫ s, J s = 1) := Iff.rfl

theorem IsNonlocalKernel.nonneg {N : ℕ} {J : EuclideanSpace ℝ (Fin N) → ℝ}
    (hJ : IsNonlocalKernel J) (x : EuclideanSpace ℝ (Fin N)) : 0 ≤ J x := hJ.1 x

theorem IsNonlocalKernel.contDiff {N : ℕ} {J : EuclideanSpace ℝ (Fin N) → ℝ}
    (hJ : IsNonlocalKernel J) : ContDiff ℝ 1 J := hJ.2.1

theorem IsNonlocalKernel.antitone_norm {N : ℕ} {J : EuclideanSpace ℝ (Fin N) → ℝ}
    (hJ : IsNonlocalKernel J) {x y : EuclideanSpace ℝ (Fin N)} (h : ‖x‖ ≤ ‖y‖) :
    J y ≤ J x := hJ.2.2.1 x y h

theorem IsNonlocalKernel.radial {N : ℕ} {J : EuclideanSpace ℝ (Fin N) → ℝ}
    (hJ : IsNonlocalKernel J) {x y : EuclideanSpace ℝ (Fin N)} (h : ‖x‖ = ‖y‖) :
    J x = J y :=
  le_antisymm (hJ.antitone_norm h.ge) (hJ.antitone_norm h.le)

theorem IsNonlocalKernel.integrable {N : ℕ} {J : EuclideanSpace ℝ (Fin N) → ℝ}
    (hJ : IsNonlocalKernel J) : Integrable J volume := hJ.2.2.2.1

theorem IsNonlocalKernel.integral_eq_one {N : ℕ} {J : EuclideanSpace ℝ (Fin N) → ℝ}
    (hJ : IsNonlocalKernel J) : ∫ s, J s = 1 := hJ.2.2.2.2

theorem IsNonlocalKernel.continuous {N : ℕ} {J : EuclideanSpace ℝ (Fin N) → ℝ}
    (hJ : IsNonlocalKernel J) : Continuous J := hJ.contDiff.continuous

theorem IsNonlocalKernel.integrable_sub_left {N : ℕ} {J : EuclideanSpace ℝ (Fin N) → ℝ}
    (hJ : IsNonlocalKernel J) (x : EuclideanSpace ℝ (Fin N)) :
    Integrable (fun y ↦ J (x - y)) volume := by
  have heq : (fun y ↦ J (x - y)) = fun y ↦ J (y - x) :=
    funext fun y ↦ hJ.radial (norm_sub_rev x y)
  rw [heq]
  exact hJ.integrable.comp_sub_right x

theorem IsNonlocalKernel.integral_sub_left {N : ℕ} {J : EuclideanSpace ℝ (Fin N) → ℝ}
    (hJ : IsNonlocalKernel J) (x : EuclideanSpace ℝ (Fin N)) :
    ∫ y, J (x - y) = 1 := by
  have heq : (fun y ↦ J (x - y)) = fun y ↦ J (y - x) :=
    funext fun y ↦ hJ.radial (norm_sub_rev x y)
  rw [heq, integral_sub_right_eq_self J x, hJ.integral_eq_one]

theorem IsNonlocalKernel.pos_zero {N : ℕ} {J : EuclideanSpace ℝ (Fin N) → ℝ}
    (hJ : IsNonlocalKernel J) : 0 < J 0 := by
  by_contra hle
  push Not at hle
  have hzero : ∀ x, J x = 0 := fun x ↦
    le_antisymm ((hJ.antitone_norm (by simp)).trans hle) (hJ.nonneg x)
  have hint : ∫ s, J s = 0 := by simp [hzero]
  linarith [hJ.integral_eq_one]

theorem IsNonlocalKernel.exists_ball_pos {N : ℕ} {J : EuclideanSpace ℝ (Fin N) → ℝ}
    (hJ : IsNonlocalKernel J) : ∃ δ > 0, ∀ x ∈ Metric.ball 0 δ, 0 < J x := by
  have hopen : IsOpen {x | 0 < J x} := isOpen_lt continuous_const hJ.continuous
  obtain ⟨δ, hδ, hsub⟩ := Metric.isOpen_iff.mp hopen 0 hJ.pos_zero
  exact ⟨δ, hδ, fun x hx ↦ hsub hx⟩

/-- Positive reaction/coupling exponents and coefficients
$\lambda, \mu, p, q, \alpha, \beta > 0$. -/
def IsPosParams (lam mu p q alpha beta : ℝ) : Prop :=
  0 < lam ∧ 0 < mu ∧ 0 < p ∧ 0 < q ∧ 0 < alpha ∧ 0 < beta

/-- Definitional expansion of `IsPosParams`. -/
theorem isPosParams_def (lam mu p q alpha beta : ℝ) :
    IsPosParams lam mu p q alpha beta =
      (0 < lam ∧ 0 < mu ∧ 0 < p ∧ 0 < q ∧ 0 < alpha ∧ 0 < beta) := by rfl

/-- Characterization of `IsPosParams`. -/
@[simp, grind =]
theorem isPosParams_iff (lam mu p q alpha beta : ℝ) :
    IsPosParams lam mu p q alpha beta ↔
      0 < lam ∧ 0 < mu ∧ 0 < p ∧ 0 < q ∧ 0 < alpha ∧ 0 < beta := Iff.rfl

theorem IsPosParams.lam_pos {lam mu p q alpha beta : ℝ}
    (h : IsPosParams lam mu p q alpha beta) : 0 < lam := h.1

theorem IsPosParams.mu_pos {lam mu p q alpha beta : ℝ}
    (h : IsPosParams lam mu p q alpha beta) : 0 < mu := h.2.1

theorem IsPosParams.p_pos {lam mu p q alpha beta : ℝ}
    (h : IsPosParams lam mu p q alpha beta) : 0 < p := h.2.2.1

theorem IsPosParams.q_pos {lam mu p q alpha beta : ℝ}
    (h : IsPosParams lam mu p q alpha beta) : 0 < q := h.2.2.2.1

theorem IsPosParams.alpha_pos {lam mu p q alpha beta : ℝ}
    (h : IsPosParams lam mu p q alpha beta) : 0 < alpha := h.2.2.2.2.1

theorem IsPosParams.beta_pos {lam mu p q alpha beta : ℝ}
    (h : IsPosParams lam mu p q alpha beta) : 0 < beta := h.2.2.2.2.2

end DomainKernelParams

/-! ### Section 2: Time Intervals -/

section TimeIntervals

/-- Half-open time interval $[\tau_0, \tau)$ for $\tau_0 \in \mathbb{R}$ and
$\tau \in (-\infty, \infty]$. -/
def shiftedTimeInterval (τ₀ : ℝ) (τ : WithTop ℝ) : Set ℝ :=
  {t : ℝ | τ₀ ≤ t ∧ (t : WithTop ℝ) < τ}

/-- Definitional formula for `shiftedTimeInterval`. -/
theorem shiftedTimeInterval_def (τ₀ : ℝ) (τ : WithTop ℝ) :
    shiftedTimeInterval τ₀ τ = {t : ℝ | τ₀ ≤ t ∧ (t : WithTop ℝ) < τ} := by rfl

theorem mem_shiftedTimeInterval_iff {τ₀ : ℝ} {τ : WithTop ℝ} {t : ℝ} :
    t ∈ shiftedTimeInterval τ₀ τ ↔ τ₀ ≤ t ∧ (t : WithTop ℝ) < τ := Iff.rfl

@[simp, grind =]
theorem shiftedTimeInterval_coe (τ₀ τ₁ : ℝ) :
    shiftedTimeInterval τ₀ (τ₁ : WithTop ℝ) = Set.Ico τ₀ τ₁ := by
  ext t
  simp [mem_shiftedTimeInterval_iff, Set.mem_Ico]

@[simp, grind =]
theorem shiftedTimeInterval_top (τ₀ : ℝ) :
    shiftedTimeInterval τ₀ (⊤ : WithTop ℝ) = Set.Ici τ₀ := by
  ext t
  simp [mem_shiftedTimeInterval_iff, WithTop.coe_lt_top]

theorem left_mem_shiftedTimeInterval {τ₀ : ℝ} {τ : WithTop ℝ} (hτ : (τ₀ : WithTop ℝ) < τ) :
    τ₀ ∈ shiftedTimeInterval τ₀ τ :=
  ⟨le_rfl, hτ⟩

theorem uniqueDiffOn_shiftedTimeInterval {τ₀ : ℝ} {τ : WithTop ℝ}
    (hτ : (τ₀ : WithTop ℝ) < τ) : UniqueDiffOn ℝ (shiftedTimeInterval τ₀ τ) := by
  cases τ with
  | top => simpa using uniqueDiffOn_Ici τ₀
  | coe τ₁ =>
    have hlt : τ₀ < τ₁ := WithTop.coe_lt_coe.mp hτ
    simpa using uniqueDiffOn_Ico τ₀ τ₁

theorem shiftedTimeInterval_mono {τ₀ : ℝ} {τ₁ τ₂ : WithTop ℝ} (h : τ₁ ≤ τ₂) :
    shiftedTimeInterval τ₀ τ₁ ⊆ shiftedTimeInterval τ₀ τ₂ :=
  fun _ ht ↦ ⟨ht.1, lt_of_lt_of_le ht.2 h⟩

/-- Existence time interval $[0, T)$ for $T \in (0, \infty]$. -/
def timeInterval (T : WithTop ℝ) : Set ℝ :=
  {t : ℝ | 0 ≤ t ∧ (t : WithTop ℝ) < T}

/-- Definitional formula for `timeInterval`. -/
theorem timeInterval_def (T : WithTop ℝ) :
    timeInterval T = {t : ℝ | 0 ≤ t ∧ (t : WithTop ℝ) < T} := by rfl

theorem timeInterval_eq_shiftedTimeInterval (T : WithTop ℝ) :
    timeInterval T = shiftedTimeInterval 0 T := by rfl

theorem mem_timeInterval_iff {T : WithTop ℝ} {t : ℝ} :
    t ∈ timeInterval T ↔ 0 ≤ t ∧ (t : WithTop ℝ) < T := Iff.rfl

@[simp, grind =]
theorem timeInterval_coe (T : ℝ) :
    timeInterval (T : WithTop ℝ) = Set.Ico 0 T := by
  ext t
  simp [mem_timeInterval_iff, Set.mem_Ico]

@[simp, grind =]
theorem timeInterval_top :
    timeInterval (⊤ : WithTop ℝ) = Set.Ici 0 := by
  ext t
  simp [mem_timeInterval_iff, WithTop.coe_lt_top]

theorem zero_mem_timeInterval {T : WithTop ℝ} (hT : 0 < T) : (0 : ℝ) ∈ timeInterval T :=
  ⟨le_rfl, hT⟩

theorem timeInterval_nonempty {T : WithTop ℝ} (hT : 0 < T) : (timeInterval T).Nonempty :=
  ⟨0, zero_mem_timeInterval hT⟩

theorem uniqueDiffOn_timeInterval {T : WithTop ℝ} (hT : 0 < T) :
    UniqueDiffOn ℝ (timeInterval T) :=
  uniqueDiffOn_shiftedTimeInterval hT

theorem shiftedTimeInterval_subset_timeInterval {τ₀ : ℝ} {τ T : WithTop ℝ}
    (hτ₀ : 0 ≤ τ₀) (hτT : τ ≤ T) :
    shiftedTimeInterval τ₀ τ ⊆ timeInterval T :=
  fun _ ht ↦ ⟨hτ₀.trans ht.1, lt_of_lt_of_le ht.2 hτT⟩

end TimeIntervals

/-! ### Section 3: Domain Measure, Compact Kernel Operator, and Non-local Diffusion -/

section NonlocalOperator

/-- Extension by zero of a function `f : closure Ω → ℝ` to all of `EuclideanSpace ℝ (Fin N)`. -/
def extendZero {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))} (f : closure Ω → ℝ) :
    EuclideanSpace ℝ (Fin N) → ℝ :=
  Function.extend Subtype.val f 0

theorem extendZero_def {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))} (f : closure Ω → ℝ) :
    extendZero f = Function.extend Subtype.val f 0 := by rfl

@[simp, grind =]
theorem extendZero_coe {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))} (f : closure Ω → ℝ)
    (y : closure Ω) : extendZero f y.1 = f y :=
  Subtype.val_injective.extend_apply f 0 y

theorem extendZero_of_mem {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))} (f : closure Ω → ℝ)
    {y : EuclideanSpace ℝ (Fin N)} (hy : y ∈ closure Ω) :
    extendZero f y = f ⟨y, hy⟩ :=
  extendZero_coe f ⟨y, hy⟩

/-- Lebesgue measure restricted to $\Omega$ and pulled back to the subtype `closure Ω`. -/
def domainMeasure {N : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin N))) : Measure (closure Ω) :=
  Measure.comap Subtype.val (volume.restrict Ω)

/-- Definitional formula for `domainMeasure`. -/
theorem domainMeasure_def {N : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin N))) :
    domainMeasure Ω = Measure.comap Subtype.val (volume.restrict Ω) := by rfl

theorem isFiniteMeasure_domainMeasure {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    (hΩ : Bornology.IsBounded Ω) : IsFiniteMeasure (domainMeasure Ω) := by
  have : Fact (volume Ω < ⊤) := ⟨hΩ.measure_lt_top⟩
  dsimp [domainMeasure]
  infer_instance

theorem integral_domainMeasure {N : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin N)))
    (f : closure Ω → ℝ) :
    ∫ y : closure Ω, f y ∂(domainMeasure Ω) = ∫ y in Ω, extendZero f y := by
  have hfg : f = fun y : closure Ω ↦ extendZero f y.1 := funext fun y ↦ (extendZero_coe f y).symm
  conv_lhs => rw [hfg]
  rw [domainMeasure, integral_subtype_comap isClosed_closure.measurableSet (extendZero f),
    Measure.restrict_restrict isClosed_closure.measurableSet,
    Set.inter_eq_right.mpr subset_closure]

theorem integral_domainMeasure_coe {N : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin N)))
    (g : EuclideanSpace ℝ (Fin N) → ℝ) :
    ∫ y : closure Ω, g y.1 ∂(domainMeasure Ω) = ∫ y in Ω, g y := by
  rw [domainMeasure, integral_subtype_comap isClosed_closure.measurableSet g,
    Measure.restrict_restrict isClosed_closure.measurableSet,
    Set.inter_eq_right.mpr subset_closure]

/-- Continuous-function kernel `(x, y) ↦ J (x.1 - y.1)` on `closure Ω × closure Ω`. -/
def kernelContinuousMap {N : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin N)))
    (J : EuclideanSpace ℝ (Fin N) → ℝ) (hJ_cont : Continuous J) :
    C(closure Ω × closure Ω, ℝ) :=
  ⟨fun p ↦ J (p.1.1 - p.2.1),
    hJ_cont.comp ((continuous_subtype_val.comp continuous_fst).sub
      (continuous_subtype_val.comp continuous_snd))⟩

/-- The compact linear integral operator
$(K_J u)(x) = \int_\Omega J(x - y) u(y)\,dy$ on $C(\overline{\Omega}, \mathbb{R})$. -/
def kernelOp {N : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin N)))
    (hΩ_bdd : Bornology.IsBounded Ω) (J : EuclideanSpace ℝ (Fin N) → ℝ)
    (hJ_cont : Continuous J) :
    C(closure Ω, ℝ) →L[ℝ] C(closure Ω, ℝ) :=
  let : CompactSpace (closure Ω) :=
    isCompact_iff_compactSpace.mp
      (Metric.isCompact_of_isClosed_isBounded isClosed_closure hΩ_bdd.closure)
  let : IsFiniteMeasure (domainMeasure Ω) := isFiniteMeasure_domainMeasure hΩ_bdd
  l1ContinuousKernelCLM (domainMeasure Ω) (fun x y ↦ J (x.1 - y.1))
    (IsL1ContinuousKernel.continuous (domainMeasure Ω) (kernelContinuousMap Ω J hJ_cont))

theorem kernelOp_def {N : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin N)))
    (hΩ_bdd : Bornology.IsBounded Ω) (J : EuclideanSpace ℝ (Fin N) → ℝ)
    (hJ_cont : Continuous J) (u : C(closure Ω, ℝ)) (x : closure Ω) :
    kernelOp Ω hΩ_bdd J hJ_cont u x =
      ∫ y : closure Ω, J (x.1 - y.1) * u y ∂(domainMeasure Ω) := by
  let : CompactSpace (closure Ω) :=
    isCompact_iff_compactSpace.mp
      (Metric.isCompact_of_isClosed_isBounded isClosed_closure hΩ_bdd.closure)
  let : IsFiniteMeasure (domainMeasure Ω) := isFiniteMeasure_domainMeasure hΩ_bdd
  rfl

@[simp, grind =]
theorem kernelOp_apply {N : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin N)))
    (hΩ_bdd : Bornology.IsBounded Ω) (J : EuclideanSpace ℝ (Fin N) → ℝ)
    (hJ_cont : Continuous J) (u : C(closure Ω, ℝ)) (x : closure Ω) :
    kernelOp Ω hΩ_bdd J hJ_cont u x =
      ∫ y in Ω, J (x.1 - y) * extendZero u y := by
  rw [kernelOp_def, integral_domainMeasure]
  congr 1 with y
  by_cases hy : y ∈ closure Ω
  · rw [extendZero_of_mem _ hy, extendZero_of_mem u hy]
  · have hnot : ¬∃ z : closure Ω, z.1 = y := by
      rintro ⟨z, rfl⟩
      exact hy z.2
    simp [extendZero, Function.extend_apply' _ _ _ hnot]

theorem kernelOp_apply_const {N : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin N)))
    (hΩ_bdd : Bornology.IsBounded Ω) (J : EuclideanSpace ℝ (Fin N) → ℝ)
    (hJ_cont : Continuous J) (c : ℝ) (x : closure Ω) :
    kernelOp Ω hΩ_bdd J hJ_cont (ContinuousMap.const _ c) x =
      c * ∫ y in Ω, J (x.1 - y) := by
  rw [kernelOp_def]
  have hmul : (fun y : closure Ω ↦ J (x.1 - y.1) * (ContinuousMap.const (closure Ω) c) y) =
      fun y : closure Ω ↦ c * J (x.1 - y.1) :=
    funext fun y ↦ mul_comm _ c
  rw [hmul, integral_const_mul]
  exact congrArg (c * ·) (integral_domainMeasure_coe Ω (fun y ↦ J (x.1 - y)))

theorem kernelOp_apply_one {N : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin N)))
    (hΩ_bdd : Bornology.IsBounded Ω) (J : EuclideanSpace ℝ (Fin N) → ℝ)
    (hJ_cont : Continuous J) (x : closure Ω) :
    kernelOp Ω hΩ_bdd J hJ_cont 1 x = ∫ y in Ω, J (x.1 - y) := by
  have hone : (1 : C(closure Ω, ℝ)) = ContinuousMap.const _ 1 := rfl
  rw [hone, kernelOp_apply_const, one_mul]

theorem isCompactOperator_kernelOp {N : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin N)))
    (hΩ_bdd : Bornology.IsBounded Ω) (J : EuclideanSpace ℝ (Fin N) → ℝ)
    (hJ_cont : Continuous J) :
    IsCompactOperator (kernelOp Ω hΩ_bdd J hJ_cont) := by
  let : CompactSpace (closure Ω) :=
    isCompact_iff_compactSpace.mp
      (Metric.isCompact_of_isClosed_isBounded isClosed_closure hΩ_bdd.closure)
  let : IsFiniteMeasure (domainMeasure Ω) := isFiniteMeasure_domainMeasure hΩ_bdd
  exact isCompactOperator_l1ContinuousKernelCLM (domainMeasure Ω) (fun x y ↦ J (x.1 - y.1))
    (IsL1ContinuousKernel.continuous (domainMeasure Ω) (kernelContinuousMap Ω J hJ_cont))

theorem kernelOp_nonneg {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    (hΩ_bdd : Bornology.IsBounded Ω) {J : EuclideanSpace ℝ (Fin N) → ℝ}
    (hJ_cont : Continuous J) (hJ_nonneg : ∀ x, 0 ≤ J x)
    {u : C(closure Ω, ℝ)} (hu : ∀ x, 0 ≤ u x) (x : closure Ω) :
    0 ≤ kernelOp Ω hΩ_bdd J hJ_cont u x := by
  rw [kernelOp_def]
  exact integral_nonneg fun y ↦ mul_nonneg (hJ_nonneg _) (hu y)

theorem kernelOp_mono {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    (hΩ_bdd : Bornology.IsBounded Ω) {J : EuclideanSpace ℝ (Fin N) → ℝ}
    (hJ_cont : Continuous J) (hJ_nonneg : ∀ x, 0 ≤ J x)
    {u v : C(closure Ω, ℝ)} (huv : ∀ x, u x ≤ v x) (x : closure Ω) :
    kernelOp Ω hΩ_bdd J hJ_cont u x ≤ kernelOp Ω hΩ_bdd J hJ_cont v x := by
  let : CompactSpace (closure Ω) :=
    isCompact_iff_compactSpace.mp
      (Metric.isCompact_of_isClosed_isBounded isClosed_closure hΩ_bdd.closure)
  let : IsFiniteMeasure (domainMeasure Ω) := isFiniteMeasure_domainMeasure hΩ_bdd
  rw [kernelOp_def, kernelOp_def]
  refine integral_mono ?_ ?_ fun y ↦ mul_le_mul_of_nonneg_left (huv y) (hJ_nonneg _)
  · exact (IsL1ContinuousKernel.continuous (domainMeasure Ω)
      (kernelContinuousMap Ω J hJ_cont)).integrable_mul u x
  · exact (IsL1ContinuousKernel.continuous (domainMeasure Ω)
      (kernelContinuousMap Ω J hJ_cont)).integrable_mul v x

theorem kernelOp_le_const {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    (hΩ_bdd : Bornology.IsBounded Ω)
    {J : EuclideanSpace ℝ (Fin N) → ℝ} (hJ : IsNonlocalKernel J)
    {u : C(closure Ω, ℝ)} {M : ℝ} (hM : ∀ x, u x ≤ M) (x : closure Ω) :
    kernelOp Ω hΩ_bdd J hJ.continuous u x ≤ max M 0 := by
  let : CompactSpace (closure Ω) :=
    isCompact_iff_compactSpace.mp
      (Metric.isCompact_of_isClosed_isBounded isClosed_closure hΩ_bdd.closure)
  let : IsFiniteMeasure (domainMeasure Ω) := isFiniteMeasure_domainMeasure hΩ_bdd
  have h1 : kernelOp Ω hΩ_bdd J hJ.continuous u x ≤
      kernelOp Ω hΩ_bdd J hJ.continuous (ContinuousMap.const _ (max M 0)) x := by
    rw [kernelOp_def, kernelOp_def]
    refine integral_mono ?_ ?_ fun y ↦ mul_le_mul_of_nonneg_left ((hM y).trans (le_max_left _ _))
      (hJ.nonneg _)
    · exact (IsL1ContinuousKernel.continuous (domainMeasure Ω)
        (kernelContinuousMap Ω J hJ.continuous)).integrable_mul u x
    · exact (IsL1ContinuousKernel.continuous (domainMeasure Ω)
        (kernelContinuousMap Ω J hJ.continuous)).integrable_mul _ x
  rw [kernelOp_apply_const] at h1
  have hint_le : ∫ y in Ω, J (x.1 - y) ≤ 1 := by
    calc ∫ y in Ω, J (x.1 - y)
        ≤ ∫ y, J (x.1 - y) :=
          setIntegral_le_integral (hJ.integrable_sub_left x.1) (.of_forall fun _ ↦ hJ.nonneg _)
      _ = 1 := hJ.integral_sub_left x.1
  exact h1.trans (mul_le_of_le_one_right (le_max_right _ _) hint_le)

theorem kernelOp_le_one {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    (hΩ_bdd : Bornology.IsBounded Ω)
    {J : EuclideanSpace ℝ (Fin N) → ℝ} (hJ : IsNonlocalKernel J)
    {u : C(closure Ω, ℝ)} (hu : ∀ x, u x ≤ 1) (x : closure Ω) :
    kernelOp Ω hΩ_bdd J hJ.continuous u x ≤ 1 := by
  simpa using kernelOp_le_const hΩ_bdd hJ hu x

/-- Strict sub-Markovianity of `kernelOp`: at a maximum-norm point of `closure Ω`,
`(kernelOp 1) x₀ < 1`. -/
theorem exists_kernelOp_one_lt_one {N : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : IsNonlocalDomain Ω)
    {J : EuclideanSpace ℝ (Fin N) → ℝ} (hJ : IsNonlocalKernel J) :
    ∃ x₀ : closure Ω, kernelOp Ω hΩ.isBounded J hJ.continuous 1 x₀ < 1 := by
  obtain ⟨x₀, hx₀_mem, hx₀_max⟩ := hΩ.isCompact_closure.exists_isMaxOn hΩ.nonempty_closure
    continuous_norm.continuousOn
  have hx₀_pos : 0 < ‖x₀‖ := by
    by_contra hle
    have hx₀_zero : x₀ = 0 := norm_le_zero_iff.mp (not_lt.mp hle)
    obtain ⟨a, ha⟩ := hΩ.nonempty
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hΩ.isOpen a ha
    let e0 : EuclideanSpace ℝ (Fin N) := EuclideanSpace.single ⟨0, hΩ.dim_pos⟩ (1 : ℝ)
    have he0 : ‖e0‖ = 1 := by rw [PiLp.norm_single, norm_one]
    let y : EuclideanSpace ℝ (Fin N) := if a = 0 then (r / 2) • e0 else a
    have hy_mem : y ∈ Ω := by
      dsimp only [y]
      split_ifs with ha0
      · apply hball
        rw [Metric.mem_ball, dist_eq_norm, ha0, sub_zero, norm_smul, he0, mul_one,
          Real.norm_of_nonneg (by positivity)]
        linarith
      · exact ha
    have hy_pos : 0 < ‖y‖ := by
      dsimp only [y]
      split_ifs with ha0
      · rw [norm_smul, he0, mul_one, Real.norm_of_nonneg (by positivity)]
        positivity
      · exact norm_pos_iff.mpr ha0
    have hy_le : ‖y‖ ≤ ‖x₀‖ := hx₀_max (subset_closure hy_mem)
    rw [hx₀_zero, norm_zero] at hy_le
    linarith
  obtain ⟨δ, hδ, hJ_pos⟩ := hJ.exists_ball_pos
  let c : EuclideanSpace ℝ (Fin N) := (1 + δ / (2 * ‖x₀‖)) • x₀
  let r : ℝ := δ / 4
  have hr_pos : 0 < r := by positivity
  have hc_norm : ‖c‖ = ‖x₀‖ + δ / 2 := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), add_mul, one_mul]
    have hx0_ne : ‖x₀‖ ≠ 0 := hx₀_pos.ne'
    field_simp
  have hball_disj : Disjoint (Metric.ball c r) Ω := by
    rw [Set.disjoint_left]
    intro y hy_ball hy_mem
    have hy_le : ‖y‖ ≤ ‖x₀‖ := hx₀_max (subset_closure hy_mem)
    have hcy : ‖c - y‖ < r := by
      rw [norm_sub_rev]
      simpa [Metric.mem_ball, dist_eq_norm] using hy_ball
    have htri : ‖c‖ ≤ ‖c - y‖ + ‖y‖ := by
      simpa [sub_add_cancel] using norm_add_le (c - y) y
    have hr_eq : r = δ / 4 := rfl
    linarith
  have hball_sub_compl : Metric.ball c r ⊆ Ωᶜ := hball_disj.subset_compl_right
  have hball_near : ∀ y ∈ Metric.ball c r, ‖x₀ - y‖ < δ := by
    intro y hy_ball
    have hcy : ‖c - y‖ < r := by
      rw [norm_sub_rev]
      simpa [Metric.mem_ball, dist_eq_norm] using hy_ball
    have hxc : ‖x₀ - c‖ = δ / 2 := by
      have hsub : x₀ - c = (-(δ / (2 * ‖x₀‖))) • x₀ := by
        simp [c, add_smul, sub_eq_add_neg]
      have hnonpos : -(δ / (2 * ‖x₀‖)) ≤ 0 := by
        have hpos : 0 ≤ δ / (2 * ‖x₀‖) := by positivity
        linarith
      rw [hsub, norm_smul, Real.norm_of_nonpos hnonpos, neg_neg]
      have hx0_ne : ‖x₀‖ ≠ 0 := hx₀_pos.ne'
      field_simp
    have htri : ‖x₀ - y‖ ≤ ‖x₀ - c‖ + ‖c - y‖ := by
      simpa [sub_add_sub_cancel] using norm_add_le (x₀ - c) (c - y)
    have hr_eq : r = δ / 4 := rfl
    linarith
  have hcomp_pos : 0 < ∫ y in Ωᶜ, J (x₀ - y) := by
    have hball_int : 0 < ∫ y in Metric.ball c r, J (x₀ - y) := by
      have hpos_on : ∀ y ∈ Metric.ball c r, 0 < J (x₀ - y) := fun y hy ↦
        hJ_pos _ (by simpa [Metric.mem_ball, dist_zero_right] using hball_near y hy)
      exact (setIntegral_pos_iff_support_of_nonneg_ae (.of_forall fun _ ↦ hJ.nonneg _)
        ((hJ.integrable_sub_left x₀).integrableOn)).mpr <| by
          have hsub : Metric.ball c r ⊆ Function.support (fun y ↦ J (x₀ - y)) := fun y hy ↦
            (hpos_on y hy).ne'
          exact (Metric.measure_ball_pos volume c hr_pos).trans_le
            (measure_mono (Set.subset_inter hsub Set.Subset.rfl))
    refine hball_int.trans_le ?_
    exact setIntegral_mono_set ((hJ.integrable_sub_left x₀).integrableOn)
      (.of_forall fun _ ↦ hJ.nonneg _) (Eventually.of_forall hball_sub_compl)
  have hsplit : (∫ y in Ω, J (x₀ - y)) + ∫ y in Ωᶜ, J (x₀ - y) = 1 := by
    rw [integral_add_compl hΩ.measurableSet (hJ.integrable_sub_left x₀),
      hJ.integral_sub_left x₀]
  refine ⟨⟨x₀, hx₀_mem⟩, ?_⟩
  rw [kernelOp_apply_one]
  linarith

/-- Complement integral $\int_{\mathbb{R}^N \setminus \Omega} J(x - y)\,dy$. -/
def complementIntegral {N : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin N)))
    (J : EuclideanSpace ℝ (Fin N) → ℝ) (x : EuclideanSpace ℝ (Fin N)) : ℝ :=
  ∫ y in Ωᶜ, J (x - y)

theorem complementIntegral_def {N : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin N)))
    (J : EuclideanSpace ℝ (Fin N) → ℝ) (x : EuclideanSpace ℝ (Fin N)) :
    complementIntegral Ω J x = ∫ y in Ωᶜ, J (x - y) := by rfl

theorem complementIntegral_nonneg {N : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin N)))
    {J : EuclideanSpace ℝ (Fin N) → ℝ} (hJ_nonneg : ∀ y, 0 ≤ J y)
    (x : EuclideanSpace ℝ (Fin N)) : 0 ≤ complementIntegral Ω J x :=
  integral_nonneg fun _ ↦ hJ_nonneg _

theorem integral_domain_add_complementIntegral {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    (hΩ_meas : MeasurableSet Ω) {J : EuclideanSpace ℝ (Fin N) → ℝ} (hJ : IsNonlocalKernel J)
    (x : EuclideanSpace ℝ (Fin N)) :
    (∫ y in Ω, J (x - y)) + complementIntegral Ω J x = 1 := by
  rw [complementIntegral_def, integral_add_compl hΩ_meas (hJ.integrable_sub_left x),
    hJ.integral_sub_left x]

theorem complementIntegral_le_one {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    (hΩ_meas : MeasurableSet Ω) {J : EuclideanSpace ℝ (Fin N) → ℝ} (hJ : IsNonlocalKernel J)
    (x : EuclideanSpace ℝ (Fin N)) :
    complementIntegral Ω J x ≤ 1 := by
  have h := integral_domain_add_complementIntegral hΩ_meas hJ x
  have hdom : 0 ≤ ∫ y in Ω, J (x - y) := integral_nonneg fun _ ↦ hJ.nonneg _
  linarith

/-- Non-local diffusion operator with exterior Dirichlet data $1$:
$(\mathcal{L}_\Omega u)(x) = \int_\Omega J(x - y) u(y)\,dy +
\int_{\mathbb{R}^N \setminus \Omega} J(x - y)\,dy - u(x)$. -/
def nonlocalDiff {N : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin N)))
    (J : EuclideanSpace ℝ (Fin N) → ℝ) (u : C(closure Ω, ℝ)) (x : closure Ω) : ℝ :=
  (∫ y in Ω, J (x.1 - y) * extendZero u y) + complementIntegral Ω J x.1 - u x

theorem nonlocalDiff_def {N : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin N)))
    (J : EuclideanSpace ℝ (Fin N) → ℝ) (u : C(closure Ω, ℝ)) (x : closure Ω) :
    nonlocalDiff Ω J u x =
      (∫ y in Ω, J (x.1 - y) * extendZero u y) + complementIntegral Ω J x.1 - u x := by rfl

@[grind =]
theorem nonlocalDiff_const_one {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    (hΩ_meas : MeasurableSet Ω) {J : EuclideanSpace ℝ (Fin N) → ℝ} (hJ : IsNonlocalKernel J)
    (x : closure Ω) :
    nonlocalDiff Ω J 1 x = 0 := by
  rw [nonlocalDiff_def]
  have h1 : (∫ y in Ω, J (x.1 - y) * extendZero (1 : C(closure Ω, ℝ)) y) =
      ∫ y in Ω, J (x.1 - y) := by
    refine setIntegral_congr_fun hΩ_meas fun y hy ↦ ?_
    rw [extendZero_of_mem _ (subset_closure hy), ContinuousMap.one_apply, mul_one]
  rw [h1, ContinuousMap.one_apply, integral_domain_add_complementIntegral hΩ_meas hJ x.1, sub_self]

theorem nonlocalDiff_eq_kernelOp_sub {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    (hΩ_bdd : Bornology.IsBounded Ω) (hΩ_meas : MeasurableSet Ω)
    {J : EuclideanSpace ℝ (Fin N) → ℝ} (hJ : IsNonlocalKernel J)
    (u : C(closure Ω, ℝ)) (x : closure Ω) :
    nonlocalDiff Ω J u x =
      kernelOp Ω hΩ_bdd J hJ.continuous (u - 1) x - (u - 1) x := by
  rw [nonlocalDiff_def, map_sub, ContinuousMap.sub_apply, kernelOp_apply_one,
    kernelOp_apply Ω hΩ_bdd J hJ.continuous u x,
    ContinuousMap.sub_apply, ContinuousMap.one_apply]
  have hcompl : complementIntegral Ω J x.1 = 1 - ∫ y in Ω, J (x.1 - y) := by
    linarith [integral_domain_add_complementIntegral hΩ_meas hJ x.1]
  rw [hcompl]
  ring

theorem continuous_complementIntegral {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    (hΩ_bdd : Bornology.IsBounded Ω) (hΩ_meas : MeasurableSet Ω)
    {J : EuclideanSpace ℝ (Fin N) → ℝ} (hJ : IsNonlocalKernel J) :
    Continuous (fun x : closure Ω ↦ complementIntegral Ω J x.1) := by
  have heq : (fun x : closure Ω ↦ complementIntegral Ω J x.1) =
      fun x : closure Ω ↦ 1 - kernelOp Ω hΩ_bdd J hJ.continuous 1 x := by
    ext x
    rw [kernelOp_apply_one]
    linarith [integral_domain_add_complementIntegral hΩ_meas hJ x.1]
  rw [heq]
  exact continuous_const.sub (kernelOp Ω hΩ_bdd J hJ.continuous 1).continuous

theorem continuous_nonlocalDiff {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    (hΩ_bdd : Bornology.IsBounded Ω) (hΩ_meas : MeasurableSet Ω)
    {J : EuclideanSpace ℝ (Fin N) → ℝ} (hJ : IsNonlocalKernel J)
    (u : C(closure Ω, ℝ)) :
    Continuous (nonlocalDiff Ω J u) := by
  have heq : nonlocalDiff Ω J u =
      fun x : closure Ω ↦ kernelOp Ω hΩ_bdd J hJ.continuous (u - 1) x - (u - 1) x :=
    funext (nonlocalDiff_eq_kernelOp_sub hΩ_bdd hΩ_meas hJ u)
  rw [heq]
  exact (kernelOp Ω hΩ_bdd J hJ.continuous (u - 1)).continuous.sub (u - 1).continuous

theorem nonlocalDiff_const_le_zero {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    (hΩ_bdd : Bornology.IsBounded Ω) (hΩ_meas : MeasurableSet Ω)
    {J : EuclideanSpace ℝ (Fin N) → ℝ} (hJ : IsNonlocalKernel J)
    {M : ℝ} (hM : 1 ≤ M) (x : closure Ω) :
    nonlocalDiff Ω J (ContinuousMap.const _ M) x ≤ 0 := by
  rw [nonlocalDiff_eq_kernelOp_sub hΩ_bdd hΩ_meas hJ]
  have hsub : ContinuousMap.const (closure Ω) M - 1 = ContinuousMap.const _ (M - 1) := by
    ext y; simp
  rw [hsub, kernelOp_apply_const]
  have hint : ∫ y in Ω, J (x.1 - y) ≤ 1 := by
    calc ∫ y in Ω, J (x.1 - y)
        ≤ ∫ y, J (x.1 - y) :=
          setIntegral_le_integral (hJ.integrable_sub_left x.1) (.of_forall fun _ ↦ hJ.nonneg _)
      _ = 1 := hJ.integral_sub_left x.1
  have hM0 : 0 ≤ M - 1 := sub_nonneg.mpr hM
  simp only [ContinuousMap.const_apply]
  nlinarith

theorem nonlocalDiff_le_one_sub {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    (hΩ_bdd : Bornology.IsBounded Ω) (hΩ_meas : MeasurableSet Ω)
    {J : EuclideanSpace ℝ (Fin N) → ℝ} (hJ : IsNonlocalKernel J)
    {u : C(closure Ω, ℝ)} (hu : ∀ y, u y ≤ 1) (x : closure Ω) :
    nonlocalDiff Ω J u x ≤ 1 - u x := by
  rw [nonlocalDiff_eq_kernelOp_sub hΩ_bdd hΩ_meas hJ]
  have hle : kernelOp Ω hΩ_bdd J hJ.continuous (u - 1) x ≤ 0 := by
    have := kernelOp_le_const hΩ_bdd hJ (u := u - 1) (M := 0)
      (fun y ↦ sub_nonpos.mpr (hu y)) x
    simpa using this
  simp only [ContinuousMap.sub_apply, ContinuousMap.one_apply] at hle ⊢
  linarith

end NonlocalOperator

end Papers.arxiv_2512_13291

