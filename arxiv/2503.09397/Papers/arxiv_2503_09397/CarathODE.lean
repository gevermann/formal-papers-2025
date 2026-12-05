module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergey Simonov, "Smoothness of solutions to
   the initial-boundary value problem for the telegraph equation on the half-line with a locally
   summable potential", arXiv:2503.09397, https://arxiv.org/abs/2503.09397. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Topology.ContinuousMap.Compact
public import Papers.arxiv_2503_09397.Defs

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.MeasureTheory.Measure.OpenPos
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Second-Order Linear Carathéodory ODEs with Locally Summable Potential

Carathéodory theory for the vector-valued second-order linear differential equation
$-y'' + q(x) y = f(x)$ on compact intervals $[a, b] \subset [0, \infty)$ and on the half-line
$[0, \infty)$, where $q \in L_{1,\mathrm{loc}}([0,\infty); \mathbb{M}^n_{\mathbb{C}})$ is a
locally summable matrix potential:

* Integral (Carathéodory) solution predicates `IsCarathODESolOn` and `IsCarathODESolHalfLine`,
  their linear structure, interval restriction, classical $W^2_1$ derivative characterization, and
  almost-everywhere differentiability.
* Existence and uniqueness of initial-value problems on compact intervals (`exists_carathODESolOn`,
  `isCarathODESolOn_unique`) and on the half-line (`existsUnique_carathODESolHalfLine`,
  `isCarathODESolHalfLine_unique`) via uniformly convergent Picard iteration weighted by the
  $L^1$ potential norm.
* Finite-dimensionality of the homogeneous solution space `HomogSolSubmodule` and its canonical
  linear equivalence `homogSolEquiv` with $\mathbb{C}^n \times \mathbb{C}^n$, yielding
  $\dim_{\mathbb{C}} = 2n$.
* The Lagrange/Green identity (`lagrange_identity_Icc`) for almost-everywhere Hermitian potentials
  and integration-by-parts energy identities (`energy_ibp_Icc`, `energy_identity_Icc`).
* Solvability with zero endpoint Cauchy data (`exists_carathODESolOn_zero_ends_iff`) and
  boundary-value surjectivity with right- or left-endpoint vanishing
  (`exists_carathODESolOn_right_zero_of_hermitian`,
  `exists_carathODESolOn_left_zero_of_hermitian`).

## Main declarations

* `Papers.arxiv_2503_09397.IsCarathODESolOn`,
  `Papers.arxiv_2503_09397.IsCarathODESolHalfLine`.
* `Papers.arxiv_2503_09397.isCarathODESolOn_unique`,
  `Papers.arxiv_2503_09397.exists_carathODESolOn`,
  `Papers.arxiv_2503_09397.isCarathODESolHalfLine_unique`,
  `Papers.arxiv_2503_09397.existsUnique_carathODESolHalfLine`.
* `Papers.arxiv_2503_09397.HomogSolSubmodule`,
  `Papers.arxiv_2503_09397.homogSolEquiv`,
  `Papers.arxiv_2503_09397.finrank_homogSolSubmodule`.
* `Papers.arxiv_2503_09397.lagrange_identity_Icc`,
  `Papers.arxiv_2503_09397.lagrange_identity_Icc_of_isHermitianPotential`,
  `Papers.arxiv_2503_09397.energy_ibp_Icc`,
  `Papers.arxiv_2503_09397.energy_identity_Icc`,
  `Papers.arxiv_2503_09397.energy_identity_Icc_re`.
* `Papers.arxiv_2503_09397.exists_carathODESolOn_zero_ends_iff`,
  `Papers.arxiv_2503_09397.exists_carathODESolOn_right_zero_of_hermitian`,
  `Papers.arxiv_2503_09397.exists_carathODESolOn_left_zero_of_hermitian`.

## Source correspondence

* `main.tex` (`arXiv:2503.09397`):
  Section 2, supporting the minimal and maximal matrix Schrödinger
  operators $L_{\mathrm{min}}, L_0, L_{\mathrm{max}}$ and the kernel $\mathcal{K} = \ker L_0^*$.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2503_09397

open Filter MeasureTheory Set intervalIntegral
open scoped InnerProductSpace Interval Topology

/-! ### 1. Carathéodory Solutions and Basic Regularity -/

private lemma integrableOn_qCLM_apply {n : ℕ} {q : ℝ → Mat n} {y : ℝ → Vec n} {a b : ℝ}
    (hq : IntegrableOn (qCLM q) (Icc a b) volume) (hy : ContinuousOn y (Icc a b)) :
    IntegrableOn (fun s ↦ qCLM q s (y s)) (Icc a b) volume := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hy
  have hmeas : AEStronglyMeasurable (fun s ↦ qCLM q s (y s)) (volume.restrict (Icc a b)) :=
    (isBoundedBilinearMap_apply.continuous).comp_aestronglyMeasurable
      (hq.aestronglyMeasurable.prodMk (hy.aestronglyMeasurable measurableSet_Icc))
  refine (hq.norm.mul_const (max M 0)).mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
  exact (ContinuousLinearMap.le_opNorm _ _).trans
    (mul_le_mul_of_nonneg_left ((hM s hs).trans (le_max_left M 0)) (norm_nonneg _))

private lemma intervalIntegrable_qCLM_apply {n : ℕ} {q : ℝ → Mat n} {y : ℝ → Vec n} {a b : ℝ}
    (hq : IsLocallySummablePotential q) (ha : 0 ≤ a) (hab : a ≤ b)
    (hy : ContinuousOn y (Icc a b)) :
    IntervalIntegrable (fun s ↦ qCLM q s (y s)) volume a b :=
  (intervalIntegrable_iff_integrableOn_Icc_of_le hab).2
    (integrableOn_qCLM_apply (hq.integrableOn_Icc ha hab) hy)

private lemma intervalIntegrable_rhs {n : ℕ} {q : ℝ → Mat n} {f y : ℝ → Vec n} {a b : ℝ}
    (hq : IsLocallySummablePotential q) (ha : 0 ≤ a) (hab : a ≤ b)
    (hy : ContinuousOn y (Icc a b)) (hf : IntegrableOn f (Icc a b) volume) :
    IntervalIntegrable (fun s ↦ qCLM q s (y s) - f s) volume a b :=
  (intervalIntegrable_qCLM_apply hq ha hab hy).sub
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hab).2 hf)

private lemma hasDerivAt_of_ftc {n : ℕ} {u u' : ℝ → Vec n} {a b x : ℝ}
    (hab : a ≤ b) (hu' : ContinuousOn u' (Icc a b))
    (hftc : ∀ t ∈ Icc a b, u t - u a = ∫ s in a..t, u' s) (hx : x ∈ Ioo a b) :
    HasDerivAt u (u' x) x := by
  have hint : IntervalIntegrable u' volume a x :=
    (hu'.intervalIntegrable_of_Icc hab).mono_set
      (uIcc_subset_uIcc left_mem_uIcc (uIcc_of_le hab ▸ Ioo_subset_Icc_self hx))
  have hsm : StronglyMeasurableAtFilter u' (𝓝 x) volume :=
    (hu'.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo x hx
  have hderiv : HasDerivAt (fun t ↦ u a + ∫ s in a..t, u' s) (u' x) x :=
    (intervalIntegral.integral_hasDerivAt_right hint hsm
      (hu'.continuousAt (Icc_mem_nhds hx.1 hx.2))).const_add (u a)
  refine hderiv.congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds hx.1 hx.2] with t ht
  exact eq_add_of_sub_eq' (hftc t (Ioo_subset_Icc_self ht))

private lemma ae_hasDerivAt_of_ftc {n : ℕ} {u u' : ℝ → Vec n} {a b : ℝ}
    (hab : a ≤ b) (hu' : IntervalIntegrable u' volume a b)
    (hftc : ∀ t ∈ Icc a b, u t - u a = ∫ s in a..t, u' s) :
    ∀ᵐ x ∂volume.restrict (Ioo a b), HasDerivAt u (u' x) x := by
  rw [ae_restrict_iff' measurableSet_Ioo]
  filter_upwards [hu'.ae_hasDerivAt_integral] with x hx hmem
  have hderiv : HasDerivAt (fun t ↦ u a + ∫ s in a..t, u' s) (u' x) x :=
    (hx (uIcc_of_le hab ▸ Ioo_subset_Icc_self hmem) a left_mem_uIcc).const_add (u a)
  refine hderiv.congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds hmem.1 hmem.2] with t ht
  exact eq_add_of_sub_eq' (hftc t (Ioo_subset_Icc_self ht))

/-- A Carathéodory solution `(y, y')` of the second-order linear ODE `-y'' + q y = f` on `[a, b]`:
both `y` and `y'` are continuous on `[a, b]` and satisfy the exact integral equations
`y(x) - y(a) = ∫_a^x y'(s) ds` and `y'(x) - y'(a) = ∫_a^x (q(s) y(s) - f(s)) ds`. -/
def IsCarathODESolOn {n : ℕ} (q : ℝ → Mat n) (f : ℝ → Vec n) (a b : ℝ)
    (y y' : ℝ → Vec n) : Prop :=
  a ≤ b ∧
  ContinuousOn y (Icc a b) ∧
  ContinuousOn y' (Icc a b) ∧
  (∀ x ∈ Icc a b, y x - y a = ∫ s in a..x, y' s) ∧
  (∀ x ∈ Icc a b, y' x - y' a = ∫ s in a..x, (qCLM q s (y s) - f s))

theorem isCarathODESolOn_def {n : ℕ} (q : ℝ → Mat n) (f : ℝ → Vec n) (a b : ℝ)
    (y y' : ℝ → Vec n) :
    IsCarathODESolOn q f a b y y' =
      (a ≤ b ∧
        ContinuousOn y (Icc a b) ∧
        ContinuousOn y' (Icc a b) ∧
        (∀ x ∈ Icc a b, y x - y a = ∫ s in a..x, y' s) ∧
        (∀ x ∈ Icc a b, y' x - y' a = ∫ s in a..x, (qCLM q s (y s) - f s))) := rfl

@[simp, grind =]
theorem isCarathODESolOn_iff {n : ℕ} (q : ℝ → Mat n) (f : ℝ → Vec n) (a b : ℝ)
    (y y' : ℝ → Vec n) :
    IsCarathODESolOn q f a b y y' ↔
      a ≤ b ∧
      ContinuousOn y (Icc a b) ∧
      ContinuousOn y' (Icc a b) ∧
      (∀ x ∈ Icc a b, y x - y a = ∫ s in a..x, y' s) ∧
      (∀ x ∈ Icc a b, y' x - y' a = ∫ s in a..x, (qCLM q s (y s) - f s)) := Iff.rfl

/-- Congruence for `IsCarathODESolOn` under agreement on `[a, b]`. -/
theorem IsCarathODESolOn.congr {n : ℕ} {q : ℝ → Mat n} {f₁ f₂ y₁ y₂ y₁' y₂' : ℝ → Vec n}
    {a b : ℝ} (h : IsCarathODESolOn q f₁ a b y₁ y₁')
    (hf : EqOn f₁ f₂ (Icc a b)) (hy : EqOn y₁ y₂ (Icc a b)) (hy' : EqOn y₁' y₂' (Icc a b)) :
    IsCarathODESolOn q f₂ a b y₂ y₂' := by
  rcases h with ⟨hab, hcy, hcy', hiy, hiy'⟩
  have ha : a ∈ Icc a b := left_mem_Icc.2 hab
  refine ⟨hab, hcy.congr hy.symm, hcy'.congr hy'.symm, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · rw [← hy hx, ← hy ha, hiy x hx]
    exact intervalIntegral.integral_congr (hy'.mono (uIcc_subset_Icc ha hx))
  · rw [← hy' hx, ← hy' ha, hiy' x hx]
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [hy (uIcc_subset_Icc ha hx hs), hf (uIcc_subset_Icc ha hx hs)]

/-- The zero pair `(0, 0)` solves the homogeneous Carathéodory ODE on any `[a, b]` with `a ≤ b`. -/
theorem isCarathODESolOn_zero {n : ℕ} {q : ℝ → Mat n} {a b : ℝ} (hab : a ≤ b) :
    IsCarathODESolOn q 0 a b 0 0 :=
  ⟨hab, continuousOn_const, continuousOn_const, fun _ _ ↦ by simp, fun _ _ ↦ by simp⟩

/-- Scalar multiplication of a Carathéodory solution by a complex scalar. -/
theorem IsCarathODESolOn.smul {n : ℕ} {q : ℝ → Mat n} {f y y' : ℝ → Vec n} {a b : ℝ}
    (h : IsCarathODESolOn q f a b y y') (c : ℂ) :
    IsCarathODESolOn q (c • f) a b (c • y) (c • y') := by
  rcases h with ⟨hab, hcy, hcy', hiy, hiy'⟩
  refine ⟨hab, hcy.const_smul c, hcy'.const_smul c, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · simp only [Pi.smul_apply, ← smul_sub, hiy x hx, intervalIntegral.integral_smul]
  · simp only [Pi.smul_apply, map_smul, ← smul_sub, hiy' x hx, intervalIntegral.integral_smul]

/-- Negation of a Carathéodory solution. -/
theorem IsCarathODESolOn.neg {n : ℕ} {q : ℝ → Mat n} {f y y' : ℝ → Vec n} {a b : ℝ}
    (h : IsCarathODESolOn q f a b y y') :
    IsCarathODESolOn q (-f) a b (-y) (-y') := by
  simpa using h.smul (-1 : ℂ)

/-- Addition of two Carathéodory solutions on `[a, b]`. -/
theorem IsCarathODESolOn.add {n : ℕ} {q : ℝ → Mat n} {f₁ f₂ y₁ y₂ y₁' y₂' : ℝ → Vec n} {a b : ℝ}
    (h₁ : IsCarathODESolOn q f₁ a b y₁ y₁') (h₂ : IsCarathODESolOn q f₂ a b y₂ y₂')
    (hq : IsLocallySummablePotential q) (ha : 0 ≤ a)
    (hf₁ : IntegrableOn f₁ (Icc a b) volume) (hf₂ : IntegrableOn f₂ (Icc a b) volume) :
    IsCarathODESolOn q (f₁ + f₂) a b (y₁ + y₂) (y₁' + y₂') := by
  rcases h₁ with ⟨hab, hcy₁, hcy₁', hiy₁, hiy₁'⟩
  rcases h₂ with ⟨_, hcy₂, hcy₂', hiy₂, hiy₂'⟩
  have hrhs₁ := intervalIntegrable_rhs hq ha hab hcy₁ hf₁
  have hrhs₂ := intervalIntegrable_rhs hq ha hab hcy₂ hf₂
  refine ⟨hab, hcy₁.add hcy₂, hcy₁'.add hcy₂', fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · have hsub : uIcc a x ⊆ uIcc a b := uIcc_subset_uIcc left_mem_uIcc (uIcc_of_le hab ▸ hx)
    simp only [Pi.add_apply, add_sub_add_comm, hiy₁ x hx, hiy₂ x hx,
      intervalIntegral.integral_add ((hcy₁'.intervalIntegrable_of_Icc hab).mono_set hsub)
        ((hcy₂'.intervalIntegrable_of_Icc hab).mono_set hsub)]
  · have hsub : uIcc a x ⊆ uIcc a b := uIcc_subset_uIcc left_mem_uIcc (uIcc_of_le hab ▸ hx)
    have hEq : (fun s ↦ qCLM q s (y₁ s + y₂ s) - (f₁ s + f₂ s)) =
        fun s ↦ (qCLM q s (y₁ s) - f₁ s) + (qCLM q s (y₂ s) - f₂ s) := by
      ext s; rw [map_add, sub_add_sub_comm]
    simp only [Pi.add_apply, hEq]
    rw [intervalIntegral.integral_add (hrhs₁.mono_set hsub) (hrhs₂.mono_set hsub),
      ← hiy₁' x hx, ← hiy₂' x hx, add_sub_add_comm]

/-- Subtraction of two Carathéodory solutions on `[a, b]`. -/
theorem IsCarathODESolOn.sub {n : ℕ} {q : ℝ → Mat n} {f₁ f₂ y₁ y₂ y₁' y₂' : ℝ → Vec n} {a b : ℝ}
    (h₁ : IsCarathODESolOn q f₁ a b y₁ y₁') (h₂ : IsCarathODESolOn q f₂ a b y₂ y₂')
    (hq : IsLocallySummablePotential q) (ha : 0 ≤ a)
    (hf₁ : IntegrableOn f₁ (Icc a b) volume) (hf₂ : IntegrableOn f₂ (Icc a b) volume) :
    IsCarathODESolOn q (f₁ - f₂) a b (y₁ - y₂) (y₁' - y₂') := by
  simpa only [sub_eq_add_neg] using h₁.add h₂.neg hq ha hf₁ hf₂.neg

/-- Difference of values of `y` between any two points of `[a, b]` as an interval integral. -/
theorem IsCarathODESolOn.integral_eq_sub_y {n : ℕ} {q : ℝ → Mat n} {f y y' : ℝ → Vec n}
    {a b x₀ x : ℝ} (h : IsCarathODESolOn q f a b y y')
    (hx₀ : x₀ ∈ Icc a b) (hx : x ∈ Icc a b) :
    y x - y x₀ = ∫ s in x₀..x, y' s := by
  rcases h with ⟨hab, _, hcy', hiy, _⟩
  have hint : IntervalIntegrable y' volume a b := hcy'.intervalIntegrable_of_Icc hab
  calc y x - y x₀ = (y x - y a) - (y x₀ - y a) := by abel
    _ = (∫ s in a..x, y' s) - ∫ s in a..x₀, y' s := by rw [hiy x hx, hiy x₀ hx₀]
    _ = ∫ s in x₀..x, y' s := intervalIntegral.integral_interval_sub_left
        (hint.mono_set (uIcc_subset_uIcc left_mem_uIcc (uIcc_of_le hab ▸ hx)))
        (hint.mono_set (uIcc_subset_uIcc left_mem_uIcc (uIcc_of_le hab ▸ hx₀)))

/-- Difference of values of `y'` between any two points of `[a, b]` as an interval integral. -/
theorem IsCarathODESolOn.integral_eq_sub_y' {n : ℕ} {q : ℝ → Mat n} {f y y' : ℝ → Vec n}
    {a b x₀ x : ℝ} (h : IsCarathODESolOn q f a b y y')
    (hq : IsLocallySummablePotential q) (ha : 0 ≤ a) (hf : IntegrableOn f (Icc a b) volume)
    (hx₀ : x₀ ∈ Icc a b) (hx : x ∈ Icc a b) :
    y' x - y' x₀ = ∫ s in x₀..x, (qCLM q s (y s) - f s) := by
  rcases h with ⟨hab, hcy, _, _, hiy'⟩
  have hint := intervalIntegrable_rhs hq ha hab hcy hf
  calc y' x - y' x₀ = (y' x - y' a) - (y' x₀ - y' a) := by abel
    _ = (∫ s in a..x, (qCLM q s (y s) - f s)) - ∫ s in a..x₀, (qCLM q s (y s) - f s) := by
        rw [hiy' x hx, hiy' x₀ hx₀]
    _ = ∫ s in x₀..x, (qCLM q s (y s) - f s) := intervalIntegral.integral_interval_sub_left
        (hint.mono_set (uIcc_subset_uIcc left_mem_uIcc (uIcc_of_le hab ▸ hx)))
        (hint.mono_set (uIcc_subset_uIcc left_mem_uIcc (uIcc_of_le hab ▸ hx₀)))

/-- Restriction of a Carathéodory solution on `[a, b]` to any subinterval `[c, d] ⊆ [a, b]`. -/
theorem IsCarathODESolOn.mono {n : ℕ} {q : ℝ → Mat n} {f y y' : ℝ → Vec n} {a b c d : ℝ}
    (h : IsCarathODESolOn q f a b y y') (hq : IsLocallySummablePotential q) (ha : 0 ≤ a)
    (hf : IntegrableOn f (Icc a b) volume) (hac : a ≤ c) (hcd : c ≤ d) (hdb : d ≤ b) :
    IsCarathODESolOn q f c d y y' := by
  have hsub : Icc c d ⊆ Icc a b := Icc_subset_Icc hac hdb
  have hc : c ∈ Icc a b := hsub (left_mem_Icc.2 hcd)
  exact ⟨hcd, h.2.1.mono hsub, h.2.2.1.mono hsub,
    fun x hx ↦ h.integral_eq_sub_y hc (hsub hx),
    fun x hx ↦ h.integral_eq_sub_y' hq ha hf hc (hsub hx)⟩

/-- A Carathéodory solution with `f ∈ L¹(a, b)` satisfies `HasClassicalW21DerivsOn` with second
derivative `q y - f`. -/
theorem IsCarathODESolOn.hasClassicalW21DerivsOn {n : ℕ} {q : ℝ → Mat n} {f y y' : ℝ → Vec n}
    {a b : ℝ} (h : IsCarathODESolOn q f a b y y') (hq : IsLocallySummablePotential q)
    (ha : 0 ≤ a) (hf : IntegrableOn f (Ioo a b) volume) :
    HasClassicalW21DerivsOn a b y y' (fun x ↦ qCLM q x (y x) - f x) := by
  rcases h with ⟨hab, hcy, hcy', hiy, hiy'⟩
  have hqIoo : IntegrableOn (fun x ↦ qCLM q x (y x)) (Ioo a b) volume :=
    (integrableOn_qCLM_apply (hq.integrableOn_Icc ha hab) hcy).mono_set Ioo_subset_Icc_self
  exact ⟨hab, hcy, hcy', hqIoo.sub hf, hiy, hiy'⟩

/-- A Carathéodory solution with `f ∈ L¹(a, b)` belongs to $W^2_1([a, b]; \mathbb{C}^n)$. -/
theorem IsCarathODESolOn.isInW21On {n : ℕ} {q : ℝ → Mat n} {f y y' : ℝ → Vec n} {a b : ℝ}
    (h : IsCarathODESolOn q f a b y y') (hq : IsLocallySummablePotential q)
    (ha : 0 ≤ a) (hf : IntegrableOn f (Ioo a b) volume) :
    IsInW21On a b y :=
  (h.hasClassicalW21DerivsOn hq ha hf).isInW21On

/-- Classical differentiability of `y` at every interior point of `(a, b)`. -/
theorem IsCarathODESolOn.hasDerivAt_y {n : ℕ} {q : ℝ → Mat n} {f y y' : ℝ → Vec n} {a b x : ℝ}
    (h : IsCarathODESolOn q f a b y y') (hx : x ∈ Ioo a b) :
    HasDerivAt y (y' x) x :=
  hasDerivAt_of_ftc h.1 h.2.2.1 h.2.2.2.1 hx

/-- Almost-everywhere differentiability of `y'` on `(a, b)` with derivative `q(x) y(x) - f(x)`. -/
theorem IsCarathODESolOn.ae_hasDerivAt_y' {n : ℕ} {q : ℝ → Mat n} {f y y' : ℝ → Vec n} {a b : ℝ}
    (h : IsCarathODESolOn q f a b y y') (hq : IsLocallySummablePotential q)
    (ha : 0 ≤ a) (hf : IntegrableOn f (Ioo a b) volume) :
    ∀ᵐ x ∂volume.restrict (Ioo a b), HasDerivAt y' (qCLM q x (y x) - f x) x :=
  ae_hasDerivAt_of_ftc h.1
    (intervalIntegrable_rhs hq ha h.1 h.2.1 (hf.congr_set_ae Ioo_ae_eq_Icc.symm)) h.2.2.2.2

/-- A Carathéodory solution `(y, y')` of `-y'' + q y = f` on the half-line `[0, ∞)`, meaning it
solves the ODE on every compact interval `[0, b]` with `b ≥ 0`. -/
def IsCarathODESolHalfLine {n : ℕ} (q : ℝ → Mat n) (f y y' : ℝ → Vec n) : Prop :=
  ∀ b ≥ 0, IsCarathODESolOn q f 0 b y y'

theorem isCarathODESolHalfLine_def {n : ℕ} (q : ℝ → Mat n) (f y y' : ℝ → Vec n) :
    IsCarathODESolHalfLine q f y y' = (∀ b ≥ 0, IsCarathODESolOn q f 0 b y y') := rfl

@[simp, grind =]
theorem isCarathODESolHalfLine_iff {n : ℕ} (q : ℝ → Mat n) (f y y' : ℝ → Vec n) :
    IsCarathODESolHalfLine q f y y' ↔ ∀ b ≥ 0, IsCarathODESolOn q f 0 b y y' := Iff.rfl

/-! ### 2. Picard Iteration, Existence, and Uniqueness -/

/-- Exact iterated integral identity for a nonnegative `L¹` weight `w`: with
`G(t) = |∫_{x₀}^t w(s) ds|`, integrating `w(s) * G(s)^k / k!` over `Ι x₀ x` produces
`G(x)^(k+1) / (k+1)!`, handling both `x ≥ x₀` and `x ≤ x₀`. -/
private lemma setIntegral_uIoc_mul_pow_div_factorial {w : ℝ → ℝ} {a b x₀ x : ℝ}
    (hw0 : ∀ s, 0 ≤ w s) (hw : IntervalIntegrable w volume a b)
    (hx₀ : x₀ ∈ Icc a b) (hx : x ∈ Icc a b) (k : ℕ) :
    ∫ s in Ι x₀ x, w s * (|∫ t in x₀..s, w t| ^ k / (k.factorial : ℝ)) =
      |∫ t in x₀..x, w t| ^ (k + 1) / ((k + 1).factorial : ℝ) := by
  let W : ℝ → ℝ := fun s ↦ ∫ t in x₀..s, w t
  let φ : ℝ → ℝ := fun r ↦ r ^ (k + 1) / ((k + 1).factorial : ℝ)
  have hφ_cd : ContDiff ℝ 1 φ := (contDiff_id.pow (k + 1)).div_const ((k + 1).factorial : ℝ)
  have hφ_deriv : ∀ r : ℝ, HasDerivAt φ (r ^ k / (k.factorial : ℝ)) r := by
    intro r
    have hpow := (hasDerivAt_pow (k + 1) r).div_const ((k + 1).factorial : ℝ)
    have hcoef : ((k : ℝ) + 1) * r ^ k / ((k + 1).factorial : ℝ) = r ^ k / (k.factorial : ℝ) := by
      rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      have hne : (k : ℝ) + 1 ≠ 0 := by positivity
      field_simp [hne]
    simpa [φ, hcoef] using hpow
  have hab : a ≤ b := hx₀.1.trans hx₀.2
  have hw' : IntervalIntegrable w volume x₀ x :=
    hw.mono_set (uIcc_subset_uIcc (uIcc_of_le hab ▸ hx₀) (uIcc_of_le hab ▸ hx))
  have hW_ac : AbsolutelyContinuousOnInterval W x₀ x :=
    hw'.absolutelyContinuousOnInterval_intervalIntegral' left_mem_uIcc
  rcases le_total x₀ x with hle | hle
  · have hEq : EqOn (fun s ↦ w s * (|W s| ^ k / (k.factorial : ℝ)))
        (fun s ↦ (W s ^ k / (k.factorial : ℝ)) * w s) (Ioc x₀ x) := by
      intro s hs
      dsimp only
      rw [abs_of_nonneg (intervalIntegral.integral_nonneg hs.1.le (fun t _ ↦ hw0 t)), mul_comm]
    rw [uIoc_of_le hle, setIntegral_congr_fun measurableSet_Ioc hEq,
      ← intervalIntegral.integral_of_le hle]
    have hder : ∀ᵐ s, s ∈ uIoc x₀ x →
        HasDerivAt (φ ∘ W) ((W s ^ k / (k.factorial : ℝ)) * w s) s := by
      filter_upwards [hw'.ae_hasDerivAt_integral] with s hs hmem
      exact (hφ_deriv (W s)).comp s (hs (uIoc_subset_uIcc hmem) x₀ left_mem_uIcc)
    have hftc := (hW_ac.comp_of_contDiffAt
      (fun _ _ ↦ hφ_cd.contDiffAt)).integral_eq_sub_of_ae_hasDerivAt hder
    have hW0 : W x₀ = 0 := intervalIntegral.integral_same
    have hnnx : 0 ≤ W x := intervalIntegral.integral_nonneg hle (fun t _ ↦ hw0 t)
    rw [hftc, show (∫ t in x₀..x, w t) = W x from rfl, abs_of_nonneg hnnx]
    simp [φ, hW0]
  · let Wn : ℝ → ℝ := fun s ↦ -W s
    have hEq : EqOn (fun s ↦ w s * (|W s| ^ k / (k.factorial : ℝ)))
        (fun s ↦ -((Wn s ^ k / (k.factorial : ℝ)) * (-w s))) (Ioc x x₀) := by
      intro s hs
      have hnp : W s ≤ 0 := by
        rw [show W s = -∫ t in s..x₀, w t from intervalIntegral.integral_symm _ _]
        exact neg_nonpos.2 (intervalIntegral.integral_nonneg hs.2 (fun t _ ↦ hw0 t))
      dsimp only
      rw [abs_of_nonpos hnp]
      simp only [Wn]; ring
    rw [uIoc_comm, uIoc_of_le hle, setIntegral_congr_fun measurableSet_Ioc hEq,
      ← intervalIntegral.integral_of_le hle, intervalIntegral.integral_neg]
    have hder : ∀ᵐ s, s ∈ uIoc x x₀ →
        HasDerivAt (φ ∘ Wn) ((Wn s ^ k / (k.factorial : ℝ)) * (-w s)) s := by
      filter_upwards [hw'.symm.ae_hasDerivAt_integral] with s hs hmem
      exact (hφ_deriv (Wn s)).comp s (hs (uIoc_subset_uIcc hmem) x₀ right_mem_uIcc).neg
    have hftc := (hW_ac.symm.neg.comp_of_contDiffAt
      (fun _ _ ↦ hφ_cd.contDiffAt)).integral_eq_sub_of_ae_hasDerivAt hder
    have hW0 : Wn x₀ = 0 := by simp [Wn, W]
    have hnpx : W x ≤ 0 := by
      rw [show W x = -∫ t in x..x₀, w t from intervalIntegral.integral_symm _ _]
      exact neg_nonpos.2 (intervalIntegral.integral_nonneg hle (fun t _ ↦ hw0 t))
    rw [hftc, show (∫ t in x₀..x, w t) = W x from rfl, abs_of_nonpos hnpx]
    simp [φ, Wn, hW0]

private def extendIcc {E : Type*} [TopologicalSpace E] {a b : ℝ} (hab : a ≤ b)
    (u : C(Icc a b, E)) (x : ℝ) : E :=
  u (projIcc a b hab x)

private lemma continuous_extendIcc {E : Type*} [TopologicalSpace E] {a b : ℝ} (hab : a ≤ b)
    (u : C(Icc a b, E)) : Continuous (extendIcc hab u) :=
  u.continuous.comp continuous_projIcc

private lemma extendIcc_of_mem {E : Type*} [TopologicalSpace E] {a b : ℝ} (hab : a ≤ b)
    (u : C(Icc a b, E)) {x : ℝ} (hx : x ∈ Icc a b) : extendIcc hab u x = u ⟨x, hx⟩ := by
  simp [extendIcc, projIcc_of_mem hab hx]

private def picardOp {n : ℕ} {q : ℝ → Mat n} {f : ℝ → Vec n} {a b x₀ : ℝ}
    (hq : IsLocallySummablePotential q) (ha : 0 ≤ a) (hab : a ≤ b) (hx₀ : x₀ ∈ Icc a b)
    (hf : IntegrableOn f (Icc a b) volume) (c₀ c₁ : Vec n)
    (u : C(Icc a b, Vec n × Vec n)) : C(Icc a b, Vec n × Vec n) :=
  ⟨fun x ↦
      (c₀ + ∫ s in x₀..x.1, (extendIcc hab u s).2,
        c₁ + ∫ s in x₀..x.1, (qCLM q s (extendIcc hab u s).1 - f s)), by
    have hcu := continuous_extendIcc hab u
    have h1 := intervalIntegral.continuousOn_primitive_interval' (μ := volume)
      ((continuous_snd.comp hcu).intervalIntegrable a b) (by rwa [uIcc_of_le hab])
    have h2 := intervalIntegral.continuousOn_primitive_interval' (μ := volume)
      (intervalIntegrable_rhs hq ha hab (continuous_fst.comp hcu).continuousOn hf)
      (by rwa [uIcc_of_le hab])
    rw [uIcc_of_le hab] at h1 h2
    exact continuousOn_iff_continuous_domRestrict.1
      ((continuousOn_const.add h1).prodMk (continuousOn_const.add h2))⟩

private lemma norm_picardOp_sub_le {n : ℕ} {q : ℝ → Mat n} {f : ℝ → Vec n} {a b x₀ : ℝ}
    (hq : IsLocallySummablePotential q) (ha : 0 ≤ a) (hab : a ≤ b) (hx₀ : x₀ ∈ Icc a b)
    (hf : IntegrableOn f (Icc a b) volume) (c₀ c₁ : Vec n)
    (u₁ u₂ : C(Icc a b, Vec n × Vec n)) (x : Icc a b) :
    ‖picardOp hq ha hab hx₀ hf c₀ c₁ u₁ x - picardOp hq ha hab hx₀ hf c₀ c₁ u₂ x‖ ≤
      ∫ s in Ι x₀ x.1, (1 + ‖qCLM q s‖) * ‖extendIcc hab u₁ s - extendIcc hab u₂ s‖ := by
  have hsubIcc : uIcc x₀ x.1 ⊆ Icc a b := uIcc_subset_Icc hx₀ x.2
  have hsub : uIcc x₀ x.1 ⊆ uIcc a b := by rwa [uIcc_of_le hab]
  have hsubIoc : Ι x₀ x.1 ⊆ Icc a b := uIoc_subset_uIcc.trans hsubIcc
  have hcu₁ := continuous_extendIcc hab u₁
  have hcu₂ := continuous_extendIcc hab u₂
  have hw_int : IntegrableOn (fun s ↦ 1 + ‖qCLM q s‖) (Ι x₀ x.1) volume :=
    ((integrableOn_const (hs := measure_Icc_lt_top.ne)).add
      (hq.integrableOn_Icc ha hab).norm).mono_set hsubIoc
  have hdom_int : IntegrableOn
      (fun s ↦ (1 + ‖qCLM q s‖) * ‖extendIcc hab u₁ s - extendIcc hab u₂ s‖)
      (Ι x₀ x.1) volume := by
    refine (hw_int.mul_const ‖u₁ - u₂‖).mono'
      (hw_int.aestronglyMeasurable.mul (hcu₁.sub hcu₂).norm.aestronglyMeasurable) ?_
    filter_upwards with s
    rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (norm_nonneg _))]
    exact mul_le_mul_of_nonneg_left ((u₁ - u₂).norm_coe_le_norm _) (by positivity)
  have h1 : ‖(picardOp hq ha hab hx₀ hf c₀ c₁ u₁ x -
      picardOp hq ha hab hx₀ hf c₀ c₁ u₂ x).1‖ ≤
      ∫ s in Ι x₀ x.1, (1 + ‖qCLM q s‖) * ‖extendIcc hab u₁ s - extendIcc hab u₂ s‖ := by
    have hi₁ : IntervalIntegrable (fun s ↦ (extendIcc hab u₁ s).2) volume x₀ x.1 :=
      (continuous_snd.comp hcu₁).intervalIntegrable (μ := volume) x₀ x.1
    have hi₂ : IntervalIntegrable (fun s ↦ (extendIcc hab u₂ s).2) volume x₀ x.1 :=
      (continuous_snd.comp hcu₂).intervalIntegrable (μ := volume) x₀ x.1
    have hEq : (picardOp hq ha hab hx₀ hf c₀ c₁ u₁ x -
        picardOp hq ha hab hx₀ hf c₀ c₁ u₂ x).1 =
        ∫ s in x₀..x.1, ((extendIcc hab u₁ s).2 - (extendIcc hab u₂ s).2) := by
      change (c₀ + ∫ s in x₀..x.1, (extendIcc hab u₁ s).2) -
          (c₀ + ∫ s in x₀..x.1, (extendIcc hab u₂ s).2) = _
      rw [add_sub_add_left_eq_sub, ← intervalIntegral.integral_sub hi₁ hi₂]
    rw [hEq]
    refine intervalIntegral.norm_integral_le_integral_norm_uIoc.trans
      (setIntegral_mono_on (hi₁.sub hi₂).norm.def' hdom_int measurableSet_uIoc fun s _ ↦ ?_)
    have hle : ‖(extendIcc hab u₁ s).2 - (extendIcc hab u₂ s).2‖ ≤
        ‖extendIcc hab u₁ s - extendIcc hab u₂ s‖ := le_max_right _ _
    nlinarith [norm_nonneg (qCLM q s), norm_nonneg (extendIcc hab u₁ s - extendIcc hab u₂ s)]
  have h2 : ‖(picardOp hq ha hab hx₀ hf c₀ c₁ u₁ x -
      picardOp hq ha hab hx₀ hf c₀ c₁ u₂ x).2‖ ≤
      ∫ s in Ι x₀ x.1, (1 + ‖qCLM q s‖) * ‖extendIcc hab u₁ s - extendIcc hab u₂ s‖ := by
    have hi₁ : IntervalIntegrable (fun s ↦ qCLM q s (extendIcc hab u₁ s).1 - f s) volume x₀ x.1 :=
      (intervalIntegrable_rhs hq ha hab (continuous_fst.comp hcu₁).continuousOn hf).mono_set hsub
    have hi₂ : IntervalIntegrable (fun s ↦ qCLM q s (extendIcc hab u₂ s).1 - f s) volume x₀ x.1 :=
      (intervalIntegrable_rhs hq ha hab (continuous_fst.comp hcu₂).continuousOn hf).mono_set hsub
    have hEq : (picardOp hq ha hab hx₀ hf c₀ c₁ u₁ x -
        picardOp hq ha hab hx₀ hf c₀ c₁ u₂ x).2 =
        ∫ s in x₀..x.1, qCLM q s ((extendIcc hab u₁ s).1 - (extendIcc hab u₂ s).1) := by
      change (c₁ + ∫ s in x₀..x.1, (qCLM q s (extendIcc hab u₁ s).1 - f s)) -
          (c₁ + ∫ s in x₀..x.1, (qCLM q s (extendIcc hab u₂ s).1 - f s)) = _
      rw [add_sub_add_left_eq_sub, ← intervalIntegral.integral_sub hi₁ hi₂]
      exact intervalIntegral.integral_congr fun s _ ↦ by
        rw [map_sub]; abel
    have hqdiff := (intervalIntegrable_qCLM_apply hq ha hab
      (continuous_fst.comp (hcu₁.sub hcu₂)).continuousOn).mono_set hsub
    rw [hEq]
    refine intervalIntegral.norm_integral_le_integral_norm_uIoc.trans
      (setIntegral_mono_on hqdiff.norm.def' hdom_int measurableSet_uIoc fun s _ ↦ ?_)
    have hle : ‖qCLM q s ((extendIcc hab u₁ s).1 - (extendIcc hab u₂ s).1)‖ ≤
        ‖qCLM q s‖ * ‖extendIcc hab u₁ s - extendIcc hab u₂ s‖ :=
      (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_left (le_max_left _ _) (norm_nonneg _))
    nlinarith [norm_nonneg (extendIcc hab u₁ s - extendIcc hab u₂ s)]
  rw [Prod.norm_def]
  exact max_le h1 h2

private lemma norm_iterate_picardOp_sub_le {n : ℕ} {q : ℝ → Mat n} {f : ℝ → Vec n} {a b x₀ : ℝ}
    (hq : IsLocallySummablePotential q) (ha : 0 ≤ a) (hab : a ≤ b) (hx₀ : x₀ ∈ Icc a b)
    (hf : IntegrableOn f (Icc a b) volume) (c₀ c₁ : Vec n)
    (u₁ u₂ : C(Icc a b, Vec n × Vec n)) (k : ℕ) (x : Icc a b) :
    ‖(picardOp hq ha hab hx₀ hf c₀ c₁)^[k] u₁ x - (picardOp hq ha hab hx₀ hf c₀ c₁)^[k] u₂ x‖ ≤
      ‖u₁ - u₂‖ * (|∫ t in x₀..x.1, (1 + ‖qCLM q t‖)| ^ k / (k.factorial : ℝ)) := by
  let T := picardOp hq ha hab hx₀ hf c₀ c₁
  let w : ℝ → ℝ := fun s ↦ 1 + ‖qCLM q s‖
  have hw0 : ∀ s, 0 ≤ w s := fun s ↦ by positivity
  have hw : IntervalIntegrable w volume a b :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab).2
      ((integrableOn_const (hs := measure_Icc_lt_top.ne)).add (hq.integrableOn_Icc ha hab).norm)
  induction k generalizing x with
  | zero => simpa [T] using (u₁ - u₂).norm_coe_le_norm x
  | succ k ih =>
    simp only [Function.iterate_succ_apply']
    have hsub : Ι x₀ x.1 ⊆ Icc a b := uIoc_subset_uIcc.trans (uIcc_subset_Icc hx₀ x.2)
    have hwIoc : IntegrableOn w (Ι x₀ x.1) volume :=
      ((intervalIntegrable_iff_integrableOn_Icc_of_le hab).1 hw).mono_set hsub
    have hGcont : ContinuousOn (fun s ↦ |∫ t in x₀..s, w t|) (Icc a b) := by
      have h := intervalIntegral.continuousOn_primitive_interval' hw (uIcc_of_le hab ▸ hx₀)
      rw [uIcc_of_le hab] at h; exact h.abs
    have hdom_rhs : IntegrableOn
        (fun s ↦ ‖u₁ - u₂‖ * (w s * (|∫ t in x₀..s, w t| ^ k / (k.factorial : ℝ))))
        (Ι x₀ x.1) volume := by
      obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
        ((hGcont.pow k).div_const (k.factorial : ℝ))
      refine ((hwIoc.mul_const (max C 0)).const_mul ‖u₁ - u₂‖).mono'
        ((hwIoc.aestronglyMeasurable.mul
          (((hGcont.pow k).div_const _).mono hsub |>.aestronglyMeasurable
            measurableSet_uIoc)).const_mul _) ?_
      filter_upwards [ae_restrict_mem measurableSet_uIoc] with s hs
      have hGnn : 0 ≤ |∫ t in x₀..s, w t| ^ k / (k.factorial : ℝ) :=
        div_nonneg (pow_nonneg (abs_nonneg _) _) (Nat.cast_nonneg _)
      have hCs : ‖|∫ t in x₀..s, w t| ^ k / (k.factorial : ℝ)‖ ≤ max C 0 :=
        (hC s (hsub hs)).trans (le_max_left C 0)
      rw [Real.norm_of_nonneg hGnn] at hCs
      rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (mul_nonneg (hw0 s) hGnn))]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hCs (hw0 s)) (norm_nonneg _)
    have hdom_lhs : IntegrableOn
        (fun s ↦ w s * ‖extendIcc hab (T^[k] u₁) s - extendIcc hab (T^[k] u₂) s‖)
        (Ι x₀ x.1) volume := by
      refine (hwIoc.mul_const ‖T^[k] u₁ - T^[k] u₂‖).mono'
        (hwIoc.aestronglyMeasurable.mul
          ((continuous_extendIcc hab _).sub (continuous_extendIcc hab _)).norm.aestronglyMeasurable)
        ?_
      filter_upwards with s
      rw [Real.norm_of_nonneg (mul_nonneg (hw0 s) (norm_nonneg _))]
      exact mul_le_mul_of_nonneg_left ((T^[k] u₁ - T^[k] u₂).norm_coe_le_norm _) (hw0 s)
    calc ‖T (T^[k] u₁) x - T (T^[k] u₂) x‖
        ≤ ∫ s in Ι x₀ x.1, w s * ‖extendIcc hab (T^[k] u₁) s - extendIcc hab (T^[k] u₂) s‖ :=
          norm_picardOp_sub_le hq ha hab hx₀ hf c₀ c₁ (T^[k] u₁) (T^[k] u₂) x
      _ ≤ ∫ s in Ι x₀ x.1, ‖u₁ - u₂‖ * (w s * (|∫ t in x₀..s, w t| ^ k / (k.factorial : ℝ))) := by
          refine setIntegral_mono_on hdom_lhs hdom_rhs measurableSet_uIoc fun s hs ↦ ?_
          have hs' : s ∈ Icc a b := hsub hs
          rw [extendIcc_of_mem hab _ hs', extendIcc_of_mem hab _ hs']
          calc w s * ‖(T^[k] u₁) ⟨s, hs'⟩ - (T^[k] u₂) ⟨s, hs'⟩‖
              ≤ w s * (‖u₁ - u₂‖ * (|∫ t in x₀..s, w t| ^ k / (k.factorial : ℝ))) :=
                mul_le_mul_of_nonneg_left (ih ⟨s, hs'⟩) (hw0 s)
            _ = ‖u₁ - u₂‖ * (w s * (|∫ t in x₀..s, w t| ^ k / (k.factorial : ℝ))) := by ring
      _ = ‖u₁ - u₂‖ * ∫ s in Ι x₀ x.1, w s * (|∫ t in x₀..s, w t| ^ k / (k.factorial : ℝ)) :=
          integral_const_mul _ _
      _ = ‖u₁ - u₂‖ * (|∫ t in x₀..x.1, w t| ^ (k + 1) / ((k + 1).factorial : ℝ)) := by
          rw [setIntegral_uIoc_mul_pow_div_factorial hw0 hw hx₀ x.2 k]

private lemma picardOp_fix_of_sol {n : ℕ} {q : ℝ → Mat n} {f y y' : ℝ → Vec n} {a b x₀ : ℝ}
    (hq : IsLocallySummablePotential q) (ha : 0 ≤ a) (hf : IntegrableOn f (Icc a b) volume)
    (hx₀ : x₀ ∈ Icc a b) (h : IsCarathODESolOn q f a b y y') :
    picardOp hq ha h.1 hx₀ hf (y x₀) (y' x₀)
      ⟨fun x ↦ (y x.1, y' x.1),
        continuousOn_iff_continuous_domRestrict.1 (h.2.1.prodMk h.2.2.1)⟩ =
      ⟨fun x ↦ (y x.1, y' x.1),
        continuousOn_iff_continuous_domRestrict.1 (h.2.1.prodMk h.2.2.1)⟩ := by
  let u : C(Icc a b, Vec n × Vec n) :=
    ⟨fun x ↦ (y x.1, y' x.1), continuousOn_iff_continuous_domRestrict.1 (h.2.1.prodMk h.2.2.1)⟩
  ext1 x
  refine Prod.ext ?_ ?_
  · change y x₀ + ∫ s in x₀..x.1, (extendIcc h.1 u s).2 = y x.1
    have hEq : ∫ s in x₀..x.1, (extendIcc h.1 u s).2 = ∫ s in x₀..x.1, y' s :=
      intervalIntegral.integral_congr fun s hs ↦ by
        rw [extendIcc_of_mem h.1 u (uIcc_subset_Icc hx₀ x.2 hs)]; rfl
    rw [hEq, ← h.integral_eq_sub_y hx₀ x.2]; abel
  · change y' x₀ + ∫ s in x₀..x.1, (qCLM q s (extendIcc h.1 u s).1 - f s) = y' x.1
    have hEq : ∫ s in x₀..x.1, (qCLM q s (extendIcc h.1 u s).1 - f s) =
        ∫ s in x₀..x.1, (qCLM q s (y s) - f s) :=
      intervalIntegral.integral_congr fun s hs ↦ by
        rw [extendIcc_of_mem h.1 u (uIcc_subset_Icc hx₀ x.2 hs)]; rfl
    rw [hEq, ← h.integral_eq_sub_y' hq ha hf hx₀ x.2]; abel

/-- Uniqueness for the initial-value problem of `-y'' + q y = f` on `[a, b]` with prescribed
Cauchy data at any point `x₀ ∈ [a, b]`. -/
theorem isCarathODESolOn_unique {n : ℕ} {q : ℝ → Mat n} {f y₁ y₁' y₂ y₂' : ℝ → Vec n}
    {a b x₀ : ℝ} (hq : IsLocallySummablePotential q) (ha : 0 ≤ a)
    (hf : IntegrableOn f (Icc a b) volume) (hx₀ : x₀ ∈ Icc a b)
    (h₁ : IsCarathODESolOn q f a b y₁ y₁') (h₂ : IsCarathODESolOn q f a b y₂ y₂')
    (hy0 : y₁ x₀ = y₂ x₀) (hy'0 : y₁' x₀ = y₂' x₀) :
    ∀ x ∈ Icc a b, y₁ x = y₂ x ∧ y₁' x = y₂' x := by
  let u₁ : C(Icc a b, Vec n × Vec n) :=
    ⟨fun x ↦ (y₁ x.1, y₁' x.1),
      continuousOn_iff_continuous_domRestrict.1 (h₁.2.1.prodMk h₁.2.2.1)⟩
  let u₂ : C(Icc a b, Vec n × Vec n) :=
    ⟨fun x ↦ (y₂ x.1, y₂' x.1),
      continuousOn_iff_continuous_domRestrict.1 (h₂.2.1.prodMk h₂.2.2.1)⟩
  let T := picardOp hq ha h₁.1 hx₀ hf (y₁ x₀) (y₁' x₀)
  have hfix₁ : T u₁ = u₁ := picardOp_fix_of_sol hq ha hf hx₀ h₁
  have hfix₂ : T u₂ = u₂ := by
    simpa only [T, hy0, hy'0] using picardOp_fix_of_sol hq ha hf hx₀ h₂
  intro x hx
  have hL : ∀ k : ℕ, ‖u₁ ⟨x, hx⟩ - u₂ ⟨x, hx⟩‖ ≤
      ‖u₁ - u₂‖ * (|∫ t in x₀..x, (1 + ‖qCLM q t‖)| ^ k / (k.factorial : ℝ)) := fun k ↦ by
    simpa [T, Function.iterate_fixed hfix₁, Function.iterate_fixed hfix₂] using
      norm_iterate_picardOp_sub_le hq ha h₁.1 hx₀ hf (y₁ x₀) (y₁' x₀) u₁ u₂ k ⟨x, hx⟩
  have hzero : u₁ ⟨x, hx⟩ = u₂ ⟨x, hx⟩ := sub_eq_zero.1 <| norm_le_zero_iff.1 <|
    le_of_tendsto_of_tendsto' tendsto_const_nhds
      (((Real.summable_pow_div_factorial _).mul_left ‖u₁ - u₂‖).tendsto_atTop_zero) hL
  exact ⟨congrArg Prod.fst hzero, congrArg Prod.snd hzero⟩

/-- Existence of a Carathéodory solution to the initial-value problem `-y'' + q y = f` on `[a, b]`
with prescribed Cauchy data `(c₀, c₁)` at any point `x₀ ∈ [a, b]`. -/
theorem exists_carathODESolOn {n : ℕ} {q : ℝ → Mat n} {f : ℝ → Vec n} {a b x₀ : ℝ}
    (hq : IsLocallySummablePotential q) (ha : 0 ≤ a) (hab : a ≤ b) (hx₀ : x₀ ∈ Icc a b)
    (hf : IntegrableOn f (Icc a b) volume) (c₀ c₁ : Vec n) :
    ∃ y y' : ℝ → Vec n, IsCarathODESolOn q f a b y y' ∧ y x₀ = c₀ ∧ y' x₀ = c₁ := by
  let T := picardOp hq ha hab hx₀ hf c₀ c₁
  let u₀ : C(Icc a b, Vec n × Vec n) := ContinuousMap.const _ (c₀, c₁)
  let L : ℝ := ∫ t in a..b, (1 + ‖qCLM q t‖)
  have hL0 : 0 ≤ L := intervalIntegral.integral_nonneg hab (fun _ _ ↦ by positivity)
  have hw : IntervalIntegrable (fun t ↦ 1 + ‖qCLM q t‖) volume a b :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab).2
      ((integrableOn_const (hs := measure_Icc_lt_top.ne)).add (hq.integrableOn_Icc ha hab).norm)
  have hG_le : ∀ x : Icc a b, |∫ t in x₀..x.1, (1 + ‖qCLM q t‖)| ≤ L := fun x ↦ by
    have hsub : Ι x₀ x.1 ⊆ Icc a b := uIoc_subset_uIcc.trans (uIcc_subset_Icc hx₀ x.2)
    calc |∫ t in x₀..x.1, (1 + ‖qCLM q t‖)|
        = ‖∫ t in x₀..x.1, (1 + ‖qCLM q t‖)‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∫ t in Ι x₀ x.1, ‖1 + ‖qCLM q t‖‖ := intervalIntegral.norm_integral_le_integral_norm_uIoc
      _ = ∫ t in Ι x₀ x.1, (1 + ‖qCLM q t‖) :=
          setIntegral_congr_fun measurableSet_uIoc fun t _ ↦ Real.norm_of_nonneg (by positivity)
      _ ≤ ∫ t in Icc a b, (1 + ‖qCLM q t‖) :=
          setIntegral_mono_set ((intervalIntegrable_iff_integrableOn_Icc_of_le hab).1 hw)
            (Eventually.of_forall fun _ ↦ by positivity) hsub.eventuallySubset
      _ = L := by rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab]
  have hstep_norm : ∀ k : ℕ, ‖T^[k + 1] u₀ - T^[k] u₀‖ ≤
      ‖T u₀ - u₀‖ * (L ^ k / (k.factorial : ℝ)) := fun k ↦ by
    rw [ContinuousMap.norm_le _ (by positivity)]
    intro x
    have h := norm_iterate_picardOp_sub_le hq ha hab hx₀ hf c₀ c₁ (T u₀) u₀ k x
    rw [← Function.iterate_succ_apply T k u₀] at h
    exact h.trans (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (hG_le x) k) (by positivity))
      (norm_nonneg _))
  have hsum : Summable (fun k : ℕ ↦ T^[k + 1] u₀ - T^[k] u₀) :=
    (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hstep_norm
      ((Real.summable_pow_div_factorial L).mul_left ‖T u₀ - u₀‖)).of_norm
  let u : C(Icc a b, Vec n × Vec n) := u₀ + ∑' k, (T^[k + 1] u₀ - T^[k] u₀)
  have htend : Tendsto (fun N ↦ T^[N] u₀) atTop (𝓝 u) :=
    ((hsum.hasSum.tendsto_sum_nat).const_add u₀).congr fun N ↦ by
      rw [Finset.sum_range_sub (fun k ↦ T^[k] u₀) N]
      simp [Function.iterate_zero]
  have hT_cont : Continuous T := Metric.continuous_iff.2 fun v ε hε ↦
    ⟨ε / (L + 1), div_pos hε (by linarith), fun w hw ↦ by
      rw [dist_eq_norm] at hw ⊢
      have hbd : ‖T w - T v‖ ≤ ‖w - v‖ * L := by
        rw [ContinuousMap.norm_le _ (mul_nonneg (norm_nonneg _) hL0)]
        intro x
        have h1 := norm_iterate_picardOp_sub_le hq ha hab hx₀ hf c₀ c₁ w v 1 x
        simp only [Function.iterate_one, pow_one, Nat.factorial_one, Nat.cast_one, div_one] at h1
        exact h1.trans (mul_le_mul_of_nonneg_left (hG_le x) (norm_nonneg _))
      calc ‖T w - T v‖ ≤ ‖w - v‖ * L := hbd
        _ ≤ ‖w - v‖ * (L + 1) := mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _)
        _ < ε / (L + 1) * (L + 1) := by gcongr
        _ = ε := div_mul_cancel₀ ε (by linarith)⟩
  have hfix : T u = u := tendsto_nhds_unique ((hT_cont.tendsto u).comp htend) (by
    simpa only [Function.comp_def, ← Function.iterate_succ_apply' T] using
      htend.comp (tendsto_add_atTop_nat 1))
  let y : ℝ → Vec n := fun x ↦ (extendIcc hab u x).1
  let y' : ℝ → Vec n := fun x ↦ (extendIcc hab u x).2
  have hy_eq : ∀ x ∈ Icc a b, y x = c₀ + ∫ s in x₀..x, y' s := fun x hx ↦ by
    have h1 := (congrArg (fun v : C(Icc a b, Vec n × Vec n) ↦ (v ⟨x, hx⟩).1) hfix).symm
    change (u ⟨x, hx⟩).1 = c₀ + ∫ s in x₀..x, y' s at h1
    simpa [y, extendIcc_of_mem hab u hx] using h1
  have hy'_eq : ∀ x ∈ Icc a b, y' x = c₁ + ∫ s in x₀..x, (qCLM q s (y s) - f s) := fun x hx ↦ by
    have h2 := (congrArg (fun v : C(Icc a b, Vec n × Vec n) ↦ (v ⟨x, hx⟩).2) hfix).symm
    change (u ⟨x, hx⟩).2 = c₁ + ∫ s in x₀..x, (qCLM q s (y s) - f s) at h2
    simpa [y', extendIcc_of_mem hab u hx] using h2
  have hcy : ContinuousOn y (Icc a b) :=
    (continuous_fst.comp (continuous_extendIcc hab u)).continuousOn
  have hcy' : ContinuousOn y' (Icc a b) :=
    (continuous_snd.comp (continuous_extendIcc hab u)).continuousOn
  have hint_y' : IntervalIntegrable y' volume a b := hcy'.intervalIntegrable_of_Icc hab
  have hint_rhs := intervalIntegrable_rhs hq ha hab hcy hf
  refine ⟨y, y', ⟨hab, hcy, hcy', fun x hx ↦ ?_, fun x hx ↦ ?_⟩,
    by simpa using hy_eq x₀ hx₀, by simpa using hy'_eq x₀ hx₀⟩
  · rw [hy_eq x hx, hy_eq a (left_mem_Icc.2 hab), add_sub_add_left_eq_sub,
      intervalIntegral.integral_interval_sub_left
        (hint_y'.mono_set (uIcc_subset_uIcc (uIcc_of_le hab ▸ hx₀) (uIcc_of_le hab ▸ hx)))
        (hint_y'.mono_set (uIcc_subset_uIcc (uIcc_of_le hab ▸ hx₀) left_mem_uIcc))]
  · rw [hy'_eq x hx, hy'_eq a (left_mem_Icc.2 hab), add_sub_add_left_eq_sub,
      intervalIntegral.integral_interval_sub_left
        (hint_rhs.mono_set (uIcc_subset_uIcc (uIcc_of_le hab ▸ hx₀) (uIcc_of_le hab ▸ hx)))
        (hint_rhs.mono_set (uIcc_subset_uIcc (uIcc_of_le hab ▸ hx₀) left_mem_uIcc))]

/-- Uniqueness of Carathéodory solutions on the half-line `[0, ∞)` with prescribed Cauchy data at
any `x₀ ≥ 0`. -/
theorem isCarathODESolHalfLine_unique {n : ℕ} {q : ℝ → Mat n} {f y₁ y₁' y₂ y₂' : ℝ → Vec n}
    {x₀ : ℝ} (hq : IsLocallySummablePotential q) (hf : LocallyIntegrableOn f (Ici 0) volume)
    (hx₀ : 0 ≤ x₀) (h₁ : IsCarathODESolHalfLine q f y₁ y₁')
    (h₂ : IsCarathODESolHalfLine q f y₂ y₂') (hy0 : y₁ x₀ = y₂ x₀) (hy'0 : y₁' x₀ = y₂' x₀) :
    ∀ x ≥ 0, y₁ x = y₂ x ∧ y₁' x = y₂' x := fun x hx ↦ by
  let b : ℝ := max x₀ x
  exact isCarathODESolOn_unique hq le_rfl
    (hf.integrableOn_compact_subset (fun _ ht ↦ ht.1) isCompact_Icc)
    ⟨hx₀, le_max_left x₀ x⟩ (h₁ b (le_max_of_le_left hx₀)) (h₂ b (le_max_of_le_left hx₀))
    hy0 hy'0 x ⟨hx, le_max_right x₀ x⟩

/-- Global existence and uniqueness of a Carathéodory solution on `[0, ∞)` with prescribed Cauchy
data `(c₀, c₁)` at `x = 0`. -/
theorem existsUnique_carathODESolHalfLine {n : ℕ} {q : ℝ → Mat n} {f : ℝ → Vec n}
    (hq : IsLocallySummablePotential q) (hf : LocallyIntegrableOn f (Ici 0) volume)
    (c₀ c₁ : Vec n) :
    ∃ y y' : ℝ → Vec n,
      IsCarathODESolHalfLine q f y y' ∧ y 0 = c₀ ∧ y' 0 = c₁ ∧
      ∀ z z' : ℝ → Vec n, IsCarathODESolHalfLine q f z z' → z 0 = c₀ → z' 0 = c₁ →
        ∀ x ≥ 0, z x = y x ∧ z' x = y' x := by
  have hfN : ∀ N : ℕ, IntegrableOn f (Icc 0 (N : ℝ)) volume := fun N ↦
    hf.integrableOn_compact_subset (fun _ ht ↦ ht.1) isCompact_Icc
  have hsol : ∀ N : ℕ, ∃ p : (ℝ → Vec n) × (ℝ → Vec n),
      IsCarathODESolOn q f 0 (N : ℝ) p.1 p.2 ∧ p.1 0 = c₀ ∧ p.2 0 = c₁ := fun N ↦ by
    obtain ⟨y, y', h, hy0, hy'0⟩ :=
      exists_carathODESolOn hq le_rfl (Nat.cast_nonneg N) (left_mem_Icc.2 (Nat.cast_nonneg N))
        (hfN N) c₀ c₁
    exact ⟨(y, y'), h, hy0, hy'0⟩
  choose sol hsol_spec using hsol
  have hcompat : ∀ M N : ℕ, M ≤ N → ∀ x ∈ Icc (0 : ℝ) (M : ℝ),
      (sol M).1 x = (sol N).1 x ∧ (sol M).2 x = (sol N).2 x := fun M N hMN x hx ↦
    isCarathODESolOn_unique hq le_rfl (hfN M) (left_mem_Icc.2 (Nat.cast_nonneg M))
      (hsol_spec M).1 ((hsol_spec N).1.mono hq le_rfl (hfN N) le_rfl (Nat.cast_nonneg M)
        (Nat.cast_le.2 hMN))
      ((hsol_spec M).2.1.trans (hsol_spec N).2.1.symm)
      ((hsol_spec M).2.2.trans (hsol_spec N).2.2.symm) x hx
  let y : ℝ → Vec n := fun x ↦ (sol (Nat.ceil x)).1 x
  let y' : ℝ → Vec n := fun x ↦ (sol (Nat.ceil x)).2 x
  have hhalf : IsCarathODESolHalfLine q f y y' := fun b hb ↦ by
    let N : ℕ := Nat.ceil b
    have hbN : b ≤ (N : ℝ) := Nat.le_ceil b
    exact ((hsol_spec N).1.mono hq le_rfl (hfN N) le_rfl hb hbN).congr (fun _ _ ↦ rfl)
      (fun x hx ↦ (hcompat (Nat.ceil x) N (Nat.ceil_le.2 (hx.2.trans hbN)) x
        ⟨hx.1, Nat.le_ceil x⟩).1.symm)
      (fun x hx ↦ (hcompat (Nat.ceil x) N (Nat.ceil_le.2 (hx.2.trans hbN)) x
        ⟨hx.1, Nat.le_ceil x⟩).2.symm)
  have hy0 : y 0 = c₀ := by simpa [y] using (hsol_spec 0).2.1
  have hy'0 : y' 0 = c₁ := by simpa [y'] using (hsol_spec 0).2.2
  exact ⟨y, y', hhalf, hy0, hy'0, fun z z' hz hz0 hz'0 ↦
    isCarathODESolHalfLine_unique hq hf le_rfl hz hhalf (hz0.trans hy0.symm) (hz'0.trans hy'0.symm)⟩

/-! ### 3. Homogeneous Solution Space and Dimension `2 * n` -/

/-- The complex vector space of homogeneous Carathéodory solutions `(y, y')` on `[a, b]`,
realized as a submodule of `C(Icc a b, Vec n × Vec n)`. -/
def HomogSolSubmodule {n : ℕ} {q : ℝ → Mat n} {a b : ℝ}
    (hq : IsLocallySummablePotential q) (ha : 0 ≤ a) (hab : a ≤ b) :
    Submodule ℂ C(Icc a b, Vec n × Vec n) where
  carrier := {u | ∃ y y' : ℝ → Vec n,
    IsCarathODESolOn q 0 a b y y' ∧ ∀ x : Icc a b, u x = (y x.1, y' x.1)}
  zero_mem' := ⟨0, 0, isCarathODESolOn_zero hab, fun _ ↦ rfl⟩
  add_mem' := by
    rintro u₁ u₂ ⟨y₁, y₁', h₁, hu₁⟩ ⟨y₂, y₂', h₂, hu₂⟩
    exact ⟨y₁ + y₂, y₁' + y₂', by simpa using h₁.add h₂ hq ha integrableOn_zero integrableOn_zero,
      fun x ↦ by simp [hu₁ x, hu₂ x]⟩
  smul_mem' := by
    rintro c u ⟨y, y', h, hu⟩
    exact ⟨c • y, c • y', by simpa using h.smul c, fun x ↦ by simp [hu x]⟩

@[simp]
theorem mem_homogSolSubmodule_iff {n : ℕ} {q : ℝ → Mat n} {a b : ℝ}
    (hq : IsLocallySummablePotential q) (ha : 0 ≤ a) (hab : a ≤ b)
    (u : C(Icc a b, Vec n × Vec n)) :
    u ∈ HomogSolSubmodule hq ha hab ↔
      ∃ y y' : ℝ → Vec n, IsCarathODESolOn q 0 a b y y' ∧ ∀ x : Icc a b, u x = (y x.1, y' x.1) :=
  Iff.rfl

/-- Canonical linear equivalence between the homogeneous Carathéodory solution space on `[a, b]`
and the Cauchy-data space `Vec n × Vec n` via evaluation at any `x₀ ∈ [a, b]`. -/
def homogSolEquiv {n : ℕ} {q : ℝ → Mat n} {a b x₀ : ℝ}
    (hq : IsLocallySummablePotential q) (ha : 0 ≤ a) (hab : a ≤ b) (hx₀ : x₀ ∈ Icc a b) :
    HomogSolSubmodule hq ha hab ≃ₗ[ℂ] Vec n × Vec n :=
  LinearEquiv.ofBijective
    ({ toFun := fun u ↦ u.1 ⟨x₀, hx₀⟩
       map_add' := fun _ _ ↦ rfl
       map_smul' := fun _ _ ↦ rfl } : HomogSolSubmodule hq ha hab →ₗ[ℂ] Vec n × Vec n)
    ⟨fun u₁ u₂ hEq ↦ by
      obtain ⟨y₁, y₁', h₁, hu₁⟩ := u₁.2
      obtain ⟨y₂, y₂', h₂, hu₂⟩ := u₂.2
      have h0 : (y₁ x₀, y₁' x₀) = (y₂ x₀, y₂' x₀) := by
        simpa [hu₁ ⟨x₀, hx₀⟩, hu₂ ⟨x₀, hx₀⟩] using hEq
      have huniq := isCarathODESolOn_unique hq ha integrableOn_zero hx₀ h₁ h₂
        (congrArg Prod.fst h0) (congrArg Prod.snd h0)
      apply Subtype.ext; ext1 x; rw [hu₁ x, hu₂ x]
      exact Prod.ext (huniq x.1 x.2).1 (huniq x.1 x.2).2,
    fun ⟨c₀, c₁⟩ ↦ by
      obtain ⟨y, y', hsol, hy0, hy'0⟩ :=
        exists_carathODESolOn hq ha hab hx₀ integrableOn_zero c₀ c₁
      refine ⟨⟨⟨fun x ↦ (y x.1, y' x.1),
        continuousOn_iff_continuous_domRestrict.1 (hsol.2.1.prodMk hsol.2.2.1)⟩,
        ⟨y, y', hsol, fun _ ↦ rfl⟩⟩, Prod.ext hy0 hy'0⟩⟩

@[simp]
theorem homogSolEquiv_apply {n : ℕ} {q : ℝ → Mat n} {a b x₀ : ℝ}
    (hq : IsLocallySummablePotential q) (ha : 0 ≤ a) (hab : a ≤ b) (hx₀ : x₀ ∈ Icc a b)
    (u : HomogSolSubmodule hq ha hab) :
    homogSolEquiv hq ha hab hx₀ u = u.1 ⟨x₀, hx₀⟩ := rfl

/-- The homogeneous solution space on `[a, b]` is finite-dimensional over `ℂ`. -/
theorem finiteDimensional_homogSolSubmodule {n : ℕ} {q : ℝ → Mat n} {a b : ℝ}
    (hq : IsLocallySummablePotential q) (ha : 0 ≤ a) (hab : a ≤ b) :
    FiniteDimensional ℂ (HomogSolSubmodule hq ha hab) :=
  (homogSolEquiv hq ha hab (left_mem_Icc.2 hab)).symm.finiteDimensional

/-- The homogeneous solution space of `-y'' + q y = 0` on `[a, b]` has complex dimension `2 * n`. -/
theorem finrank_homogSolSubmodule {n : ℕ} {q : ℝ → Mat n} {a b : ℝ}
    (hq : IsLocallySummablePotential q) (ha : 0 ≤ a) (hab : a ≤ b) :
    Module.finrank ℂ (HomogSolSubmodule hq ha hab) = 2 * n := by
  rw [(homogSolEquiv hq ha hab (left_mem_Icc.2 hab)).finrank_eq,
    Module.finrank_prod, finrank_euclideanSpace_fin]
  omega

/-! ### 4. Lagrange Identity and Energy Integration by Parts -/

private lemma absolutelyContinuousOnInterval_of_ftc {n : ℕ} {u u' : ℝ → Vec n} {a b : ℝ}
    (hab : a ≤ b) (hu' : IntervalIntegrable u' volume a b)
    (hftc : ∀ x ∈ Icc a b, u x - u a = ∫ s in a..x, u' s) :
    AbsolutelyContinuousOnInterval u a b := by
  have hI := hu'.absolutelyContinuousOnInterval_intervalIntegral' left_mem_uIcc
  have hc : AbsolutelyContinuousOnInterval (fun _ : ℝ ↦ u a) a b :=
    (LipschitzWith.const (u a)).lipschitzOnWith.absolutelyContinuousOnInterval
  refine (hc.add hI).congr fun t ht ↦ ?_
  rw [uIcc_of_le hab] at ht
  exact (eq_add_of_sub_eq' (hftc t ht)).symm

private lemma integral_inner_deriv_add_deriv_inner {n : ℕ} {u u' v v' : ℝ → Vec n} {a b : ℝ}
    (hu : AbsolutelyContinuousOnInterval u a b) (hv : AbsolutelyContinuousOnInterval v a b)
    (hu' : ∀ᵐ x, x ∈ uIoc a b → HasDerivAt u (u' x) x)
    (hv' : ∀ᵐ x, x ∈ uIoc a b → HasDerivAt v (v' x) x) :
    IntervalIntegrable (fun x ↦ ⟪u' x, v x⟫_ℂ + ⟪u x, v' x⟫_ℂ) volume a b ∧
      ∫ x in a..b, (⟪u' x, v x⟫_ℂ + ⟪u x, v' x⟫_ℂ) = ⟪u b, v b⟫_ℂ - ⟪u a, v a⟫_ℂ := by
  have hinner_ac : AbsolutelyContinuousOnInterval (fun x ↦ ⟪u x, v x⟫_ℂ) a b :=
    (hu.prodMk hv).comp_of_contDiffAt (φ := fun p : Vec n × Vec n ↦ ⟪p.1, p.2⟫_ℂ)
      (fun _ _ ↦ contDiffAt_inner)
  have hder : ∀ᵐ x, x ∈ uIoc a b →
      HasDerivAt (fun t ↦ ⟪u t, v t⟫_ℂ) (⟪u' x, v x⟫_ℂ + ⟪u x, v' x⟫_ℂ) x := by
    filter_upwards [hu', hv'] with x hux hvx hmem
    simpa only [add_comm] using (hux hmem).inner ℂ (hvx hmem)
  exact ⟨hinner_ac.intervalIntegrable_of_ae_hasDerivAt hder,
    hinner_ac.integral_eq_sub_of_ae_hasDerivAt hder⟩

private lemma intervalIntegrable_inner_continuousOn_integrableOn {n : ℕ} {u v : ℝ → Vec n}
    {a b : ℝ} (hab : a ≤ b) (hu : ContinuousOn u (Icc a b))
    (hv : IntegrableOn v (Icc a b) volume) :
    IntervalIntegrable (fun x ↦ ⟪u x, v x⟫_ℂ) volume a b := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hu
  refine (intervalIntegrable_iff_integrableOn_Icc_of_le hab).2 <|
    (hv.norm.const_mul (max M 0)).mono'
      (continuous_inner.comp_aestronglyMeasurable
        ((hu.aestronglyMeasurable measurableSet_Icc).prodMk hv.aestronglyMeasurable)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
  exact (norm_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_right ((hM x hx).trans (le_max_left M 0)) (norm_nonneg _))

/-- **Lagrange (Green) identity** on `[a, b]` for two Carathéodory solutions `-y'' + q y = f` and
`-z'' + q z = g` with an almost-everywhere Hermitian matrix potential `q`. -/
theorem lagrange_identity_Icc {n : ℕ} {q : ℝ → Mat n} {f g y y' z z' : ℝ → Vec n} {a b : ℝ}
    (hq : IsLocallySummablePotential q) (ha : 0 ≤ a)
    (hherm : ∀ᵐ x ∂volume.restrict (Ioo a b), (q x).IsHermitian)
    (hf : IntegrableOn f (Icc a b) volume) (hg : IntegrableOn g (Icc a b) volume)
    (hy : IsCarathODESolOn q f a b y y') (hz : IsCarathODESolOn q g a b z z') :
    ∫ x in a..b, (⟪y x, g x⟫_ℂ - ⟪f x, z x⟫_ℂ) =
      (⟪y' b, z b⟫_ℂ - ⟪y b, z' b⟫_ℂ) - (⟪y' a, z a⟫_ℂ - ⟪y a, z' a⟫_ℂ) := by
  have hab : a ≤ b := hy.1
  have hy_ac := absolutelyContinuousOnInterval_of_ftc hab
    (hy.2.2.1.intervalIntegrable_of_Icc hab) hy.2.2.2.1
  have hy'_ac := absolutelyContinuousOnInterval_of_ftc hab
    (intervalIntegrable_rhs hq ha hab hy.2.1 hf) hy.2.2.2.2
  have hz_ac := absolutelyContinuousOnInterval_of_ftc hab
    (hz.2.2.1.intervalIntegrable_of_Icc hab) hz.2.2.2.1
  have hz'_ac := absolutelyContinuousOnInterval_of_ftc hab
    (intervalIntegrable_rhs hq ha hab hz.2.1 hg) hz.2.2.2.2
  have hne_b : ∀ᵐ x : ℝ, x ≠ b := by simp [ae_iff, measure_singleton]
  have hy_d : ∀ᵐ x, x ∈ uIoc a b → HasDerivAt y (y' x) x := by
    filter_upwards [hne_b] with x hxb hx
    rw [uIoc_of_le hab] at hx; exact hy.hasDerivAt_y ⟨hx.1, lt_of_le_of_ne hx.2 hxb⟩
  have hz_d : ∀ᵐ x, x ∈ uIoc a b → HasDerivAt z (z' x) x := by
    filter_upwards [hne_b] with x hxb hx
    rw [uIoc_of_le hab] at hx; exact hz.hasDerivAt_y ⟨hx.1, lt_of_le_of_ne hx.2 hxb⟩
  have hy'_d : ∀ᵐ x, x ∈ uIoc a b → HasDerivAt y' (qCLM q x (y x) - f x) x := by
    filter_upwards [(ae_restrict_iff' measurableSet_Ioo).1
      (hy.ae_hasDerivAt_y' hq ha (hf.mono_set Ioo_subset_Icc_self)), hne_b] with x hx hxb hmem
    rw [uIoc_of_le hab] at hmem; exact hx ⟨hmem.1, lt_of_le_of_ne hmem.2 hxb⟩
  have hz'_d : ∀ᵐ x, x ∈ uIoc a b → HasDerivAt z' (qCLM q x (z x) - g x) x := by
    filter_upwards [(ae_restrict_iff' measurableSet_Ioo).1
      (hz.ae_hasDerivAt_y' hq ha (hg.mono_set Ioo_subset_Icc_self)), hne_b] with x hx hxb hmem
    rw [uIoc_of_le hab] at hmem; exact hx ⟨hmem.1, lt_of_le_of_ne hmem.2 hxb⟩
  obtain ⟨hInt1, hI1⟩ := integral_inner_deriv_add_deriv_inner hy'_ac hz_ac hy'_d hz_d
  obtain ⟨hInt2, hI2⟩ := integral_inner_deriv_add_deriv_inner hy_ac hz'_ac hy_d hz'_d
  have hsub_int : ∫ x in a..b,
      ((⟪qCLM q x (y x) - f x, z x⟫_ℂ + ⟪y' x, z' x⟫_ℂ) -
        (⟪y' x, z' x⟫_ℂ + ⟪y x, qCLM q x (z x) - g x⟫_ℂ)) =
      (⟪y' b, z b⟫_ℂ - ⟪y b, z' b⟫_ℂ) - (⟪y' a, z a⟫_ℂ - ⟪y a, z' a⟫_ℂ) := by
    rw [intervalIntegral.integral_sub hInt1 hInt2, hI1, hI2]; ring
  rw [← hsub_int]
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [(ae_restrict_iff' measurableSet_Ioo).1 hherm, hne_b] with x hx hxb hmem
  rw [uIoc_of_le hab] at hmem
  have hsym : ⟪qCLM q x (y x), z x⟫_ℂ = ⟪y x, qCLM q x (z x)⟫_ℂ :=
    (Matrix.isSymmetric_toEuclideanLin_iff.2 (hx ⟨hmem.1, lt_of_le_of_ne hmem.2 hxb⟩)) (y x) (z x)
  rw [inner_sub_left, inner_sub_right, hsym]; ring

/-- Corollary of `lagrange_identity_Icc` for a half-line Hermitian potential `q`. -/
theorem lagrange_identity_Icc_of_isHermitianPotential {n : ℕ} {q : ℝ → Mat n}
    {f g y y' z z' : ℝ → Vec n} {a b : ℝ} (hq : IsLocallySummablePotential q) (ha : 0 ≤ a)
    (hherm : IsHermitianPotential q)
    (hf : IntegrableOn f (Icc a b) volume) (hg : IntegrableOn g (Icc a b) volume)
    (hy : IsCarathODESolOn q f a b y y') (hz : IsCarathODESolOn q g a b z z') :
    ∫ x in a..b, (⟪y x, g x⟫_ℂ - ⟪f x, z x⟫_ℂ) =
      (⟪y' b, z b⟫_ℂ - ⟪y b, z' b⟫_ℂ) - (⟪y' a, z a⟫_ℂ - ⟪y a, z' a⟫_ℂ) :=
  lagrange_identity_Icc hq ha
    (ae_restrict_of_ae_restrict_of_subset (fun _ hx ↦ ha.trans_lt hx.1) hherm) hf hg hy hz

/-- Integration by parts for any `y` with classical $W^2_1([a, b]; \mathbb{C}^n)$ derivatives
`(y', y'')`. -/
theorem energy_ibp_Icc {n : ℕ} {y y' y'' : ℝ → Vec n} {a b : ℝ}
    (hy : HasClassicalW21DerivsOn a b y y' y'') :
    ∫ x in a..b, ⟪y x, -y'' x⟫_ℂ =
      ⟪y a, y' a⟫_ℂ - ⟪y b, y' b⟫_ℂ + ∫ x in a..b, ((‖y' x‖ ^ 2 : ℝ) : ℂ) := by
  rcases hy with ⟨hab, hcy, hcy', hiy'', hftc, hftc'⟩
  have hint_y'' : IntervalIntegrable y'' volume a b :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hab).2 hiy''
  have hy_ac := absolutelyContinuousOnInterval_of_ftc hab (hcy'.intervalIntegrable_of_Icc hab) hftc
  have hy'_ac := absolutelyContinuousOnInterval_of_ftc hab hint_y'' hftc'
  have hne_b : ∀ᵐ x : ℝ, x ≠ b := by simp [ae_iff, measure_singleton]
  have hy_d : ∀ᵐ x, x ∈ uIoc a b → HasDerivAt y (y' x) x := by
    filter_upwards [hne_b] with x hxb hx
    rw [uIoc_of_le hab] at hx
    exact hasDerivAt_of_ftc hab hcy' hftc ⟨hx.1, lt_of_le_of_ne hx.2 hxb⟩
  have hy'_d : ∀ᵐ x, x ∈ uIoc a b → HasDerivAt y' (y'' x) x := by
    filter_upwards [(ae_restrict_iff' measurableSet_Ioo).1
      (ae_hasDerivAt_of_ftc hab hint_y'' hftc'), hne_b] with x hx hxb hmem
    rw [uIoc_of_le hab] at hmem; exact hx ⟨hmem.1, lt_of_le_of_ne hmem.2 hxb⟩
  have hI := (integral_inner_deriv_add_deriv_inner hy_ac hy'_ac hy_d hy'_d).2
  have hInt1 : IntervalIntegrable (fun x ↦ ⟪y' x, y' x⟫_ℂ) volume a b :=
    (hcy'.inner hcy').intervalIntegrable_of_Icc hab
  have hInt2 := intervalIntegrable_inner_continuousOn_integrableOn hab hcy
    (hiy''.congr_set_ae Ioo_ae_eq_Icc.symm)
  rw [intervalIntegral.integral_add hInt1 hInt2] at hI
  have hneg : ∫ x in a..b, ⟪y x, -y'' x⟫_ℂ = -∫ x in a..b, ⟪y x, y'' x⟫_ℂ := by
    simp only [inner_neg_right, intervalIntegral.integral_neg]
  have hnorm : ∫ x in a..b, ⟪y' x, y' x⟫_ℂ = ∫ x in a..b, ((‖y' x‖ ^ 2 : ℝ) : ℂ) :=
    intervalIntegral.integral_congr fun x _ ↦ by rw [inner_self_eq_norm_sq_to_K]; simp
  rw [hneg, ← hnorm]; linear_combination -hI

/-- Schrödinger quadratic-form energy identity on `[a, b]` for functions vanishing at both
endpoints. -/
theorem energy_identity_Icc {n : ℕ} {q : ℝ → Mat n} {y y' y'' : ℝ → Vec n} {a b : ℝ}
    (hq : IsLocallySummablePotential q) (ha : 0 ≤ a)
    (hy : HasClassicalW21DerivsOn a b y y' y'') (hya : y a = 0) (hyb : y b = 0) :
    ∫ x in a..b, ⟪y x, -y'' x + qCLM q x (y x)⟫_ℂ =
      ∫ x in a..b, (((‖y' x‖ ^ 2 : ℝ) : ℂ) + ⟪y x, qCLM q x (y x)⟫_ℂ) := by
  have hab : a ≤ b := hy.1
  have hInt_neg := intervalIntegrable_inner_continuousOn_integrableOn hab hy.2.1
    (hy.2.2.2.1.congr_set_ae Ioo_ae_eq_Icc.symm).neg
  have hInt_q := intervalIntegrable_inner_continuousOn_integrableOn hab hy.2.1
    (integrableOn_qCLM_apply (hq.integrableOn_Icc ha hab) hy.2.1)
  have hInt_norm : IntervalIntegrable (fun x ↦ ((‖y' x‖ ^ 2 : ℝ) : ℂ)) volume a b :=
    (Complex.continuous_ofReal.comp_continuousOn
      (hy.2.2.1.norm.pow 2)).intervalIntegrable_of_Icc hab
  have hibp := energy_ibp_Icc hy
  rw [hya, hyb, inner_zero_left, inner_zero_left, sub_self, zero_add] at hibp
  calc ∫ x in a..b, ⟪y x, -y'' x + qCLM q x (y x)⟫_ℂ
      = ∫ x in a..b, (⟪y x, -y'' x⟫_ℂ + ⟪y x, qCLM q x (y x)⟫_ℂ) :=
        intervalIntegral.integral_congr fun x _ ↦ inner_add_right _ _ _
    _ = (∫ x in a..b, ⟪y x, -y'' x⟫_ℂ) + ∫ x in a..b, ⟪y x, qCLM q x (y x)⟫_ℂ :=
        intervalIntegral.integral_add hInt_neg hInt_q
    _ = (∫ x in a..b, ((‖y' x‖ ^ 2 : ℝ) : ℂ)) + ∫ x in a..b, ⟪y x, qCLM q x (y x)⟫_ℂ := by
        rw [hibp]
    _ = ∫ x in a..b, (((‖y' x‖ ^ 2 : ℝ) : ℂ) + ⟪y x, qCLM q x (y x)⟫_ℂ) :=
        (intervalIntegral.integral_add hInt_norm hInt_q).symm

/-- Real-part form of the Schrödinger energy identity on `[a, b]` for functions vanishing at both
endpoints. -/
theorem energy_identity_Icc_re {n : ℕ} {q : ℝ → Mat n} {y y' y'' : ℝ → Vec n} {a b : ℝ}
    (hq : IsLocallySummablePotential q) (ha : 0 ≤ a)
    (hy : HasClassicalW21DerivsOn a b y y' y'') (hya : y a = 0) (hyb : y b = 0) :
    (∫ x in a..b, ⟪y x, -y'' x + qCLM q x (y x)⟫_ℂ).re =
      ∫ x in a..b, (‖y' x‖ ^ 2 + (⟪y x, qCLM q x (y x)⟫_ℂ).re) := by
  rw [energy_identity_Icc hq ha hy hya hyb]
  have hInt_norm : IntervalIntegrable (fun x ↦ ((‖y' x‖ ^ 2 : ℝ) : ℂ)) volume a b :=
    (Complex.continuous_ofReal.comp_continuousOn (hy.2.2.1.norm.pow 2)).intervalIntegrable_of_Icc
      hy.1
  have hInt_q := intervalIntegrable_inner_continuousOn_integrableOn hy.1 hy.2.1
    (integrableOn_qCLM_apply (hq.integrableOn_Icc ha hy.1) hy.2.1)
  have hre := Complex.reCLM.intervalIntegral_comp_comm (hInt_norm.add hInt_q)
  simpa [← Complex.ofReal_pow] using hre.symm

/-! ### 5. Zero-Endpoint Solvability and Boundary-Value Surjectivity -/

/-- Fredholm solvability characterization on `[a, b]` for an almost-everywhere Hermitian potential:
`-y'' + q y = f` admits a solution with zero Cauchy data at both endpoints `a` and `b` if and only
if `f` is orthogonal to every homogeneous solution on `[a, b]`. -/
theorem exists_carathODESolOn_zero_ends_iff {n : ℕ} {q : ℝ → Mat n} {f : ℝ → Vec n} {a b : ℝ}
    (hq : IsLocallySummablePotential q) (ha : 0 ≤ a) (hab : a ≤ b)
    (hherm : ∀ᵐ x ∂volume.restrict (Ioo a b), (q x).IsHermitian)
    (hf : IntegrableOn f (Icc a b) volume) :
    (∃ y y' : ℝ → Vec n, IsCarathODESolOn q f a b y y' ∧
        y a = 0 ∧ y' a = 0 ∧ y b = 0 ∧ y' b = 0) ↔
      ∀ k k' : ℝ → Vec n, IsCarathODESolOn q 0 a b k k' →
        ∫ x in a..b, ⟪k x, f x⟫_ℂ = 0 := by
  constructor
  · rintro ⟨y, y', hy, hya, hy'a, hyb, hy'b⟩ k k' hk
    simpa [hya, hy'a, hyb, hy'b] using lagrange_identity_Icc hq ha hherm integrableOn_zero hf hk hy
  · intro horth
    obtain ⟨y, y', hy, hya, hy'a⟩ :=
      exists_carathODESolOn hq ha hab (left_mem_Icc.2 hab) hf 0 0
    have hpair : ∀ d₀ d₁ : Vec n, ⟪d₁, y b⟫_ℂ - ⟪d₀, y' b⟫_ℂ = 0 := fun d₀ d₁ ↦ by
      obtain ⟨k, k', hk, hkb, hk'b⟩ :=
        exists_carathODESolOn hq ha hab (right_mem_Icc.2 hab) integrableOn_zero d₀ d₁
      have hL := lagrange_identity_Icc hq ha hherm integrableOn_zero hf hk hy
      have hz := horth k k' hk
      simp only [inner_zero_left, sub_zero, hz, hya, hy'a, inner_zero_right, hkb, hk'b] at hL
      exact hL.symm
    have hyb : y b = 0 := by
      simpa only [inner_zero_left, sub_zero, inner_self_eq_zero] using hpair 0 (y b)
    have hy'b : y' b = 0 := by
      simpa only [inner_zero_left, zero_sub, neg_eq_zero, inner_self_eq_zero] using hpair (y' b) 0
    exact ⟨y, y', hy, hya, hy'a, hyb, hy'b⟩

private lemma memLp_two_Ioo_of_continuousOn_Icc {n : ℕ} {f : ℝ → Vec n} {a b : ℝ}
    (hf : ContinuousOn f (Icc a b)) : MemLp f 2 (volume.restrict (Ioo a b)) := by
  have : IsFiniteMeasure (volume.restrict (Ioo a b)) := ⟨by simp⟩
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  refine MemLp.of_bound ((hf.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo) M ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  exact hM x (Ioo_subset_Icc_self hx)

private lemma eq_zero_of_homog_integral_norm_sq_eq_zero {n : ℕ} {q : ℝ → Mat n} {a b : ℝ}
    (hq : IsLocallySummablePotential q) (ha : 0 ≤ a) (hab : a < b)
    (u : HomogSolSubmodule hq ha hab.le)
    (hint : ∫ x in a..b, ⟪(extendIcc hab.le u.1 x).1, (extendIcc hab.le u.1 x).1⟫_ℂ = 0) :
    u = 0 := by
  obtain ⟨k, k', hk, huk⟩ := u.2
  have hint_k : ∫ x in a..b, ‖k x‖ ^ 2 = 0 := by
    have h1 : ∫ x in a..b, ((‖k x‖ ^ 2 : ℝ) : ℂ) = 0 := by
      rw [← hint]
      refine intervalIntegral.integral_congr fun x hx ↦ ?_
      rw [uIcc_of_le hab.le] at hx
      rw [extendIcc_of_mem hab.le u.1 hx, huk ⟨x, hx⟩, inner_self_eq_norm_sq_to_K]; simp
    have h2 : IntervalIntegrable (fun x ↦ ((‖k x‖ ^ 2 : ℝ) : ℂ)) volume a b :=
      (Complex.continuous_ofReal.comp_continuousOn (hk.2.1.norm.pow 2)).intervalIntegrable_of_Icc
        hab.le
    have hre : ∫ x in a..b, ‖k x‖ ^ 2 = (∫ x in a..b, ((‖k x‖ ^ 2 : ℝ) : ℂ)).re := by
      simpa [← Complex.ofReal_pow] using Complex.reCLM.intervalIntegral_comp_comm h2
    rw [hre, h1, Complex.zero_re]
  have hae : (fun x ↦ ‖k x‖ ^ 2) =ᵐ[volume.restrict (Icc a b)] 0 := by
    rw [Measure.restrict_congr_set Ioc_ae_eq_Icc.symm]
    exact (intervalIntegral.integral_eq_zero_iff_of_le_of_nonneg_ae hab.le
      (Eventually.of_forall fun _ ↦ sq_nonneg _)
      ((hk.2.1.norm.pow 2).intervalIntegrable_of_Icc hab.le)).1 hint_k
  have hk0 : ∀ x ∈ Icc a b, k x = 0 := fun x hx ↦ by
    have h := Measure.eqOn_Icc_of_ae_eq (μ := volume) hab.ne hae
      (hk.2.1.norm.pow 2) continuousOn_const hx
    simpa [Pi.zero_apply] using h
  have hk'0_Ioo : ∀ x ∈ Ioo a b, k' x = 0 := fun x hx ↦
    (hk.hasDerivAt_y hx).unique ((hasDerivAt_const x (0 : Vec n)).congr_of_eventuallyEq
      (by filter_upwards [Ioo_mem_nhds hx.1 hx.2] with t ht; exact hk0 t (Ioo_subset_Icc_self ht)))
  have hk'0_ae : k' =ᵐ[volume.restrict (Icc a b)] 0 := by
    rw [Measure.restrict_congr_set Ioo_ae_eq_Icc.symm]
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    exact hk'0_Ioo x hx
  have hk'0 : ∀ x ∈ Icc a b, k' x = 0 := fun x hx ↦
    Measure.eqOn_Icc_of_ae_eq (μ := volume) hab.ne hk'0_ae hk.2.2.1 continuousOn_const hx
  apply Subtype.ext; ext1 x; rw [huk x]
  exact Prod.ext (hk0 x.1 x.2) (hk'0 x.1 x.2)

private lemma exists_carathODESolOn_endpoint_zero {n : ℕ} {q : ℝ → Mat n} {a b x₀ x₁ : ℝ}
    (hq : IsLocallySummablePotential q) (ha : 0 ≤ a) (hab : a < b)
    (hherm : ∀ᵐ x ∂volume.restrict (Ioo a b), (q x).IsHermitian)
    (hend : (x₀ = b ∧ x₁ = a) ∨ (x₀ = a ∧ x₁ = b)) (c₀ c₁ : Vec n) :
    ∃ f y y' : ℝ → Vec n,
      ContinuousOn f (Icc a b) ∧ MemLp f 2 (volume.restrict (Ioo a b)) ∧
      IsCarathODESolOn q f a b y y' ∧ y x₁ = c₀ ∧ y' x₁ = c₁ ∧ y x₀ = 0 ∧ y' x₀ = 0 := by
  have hx₀ : x₀ ∈ Icc a b := by
    rcases hend with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact right_mem_Icc.2 hab.le
    · exact left_mem_Icc.2 hab.le
  have hx₁ : x₁ ∈ Icc a b := by
    rcases hend with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact left_mem_Icc.2 hab.le
    · exact right_mem_Icc.2 hab.le
  let K := HomogSolSubmodule hq ha hab.le
  let fOf : K → (ℝ → Vec n) := fun u x ↦ (extendIcc hab.le u.1 x).1
  have hfOf_cont : ∀ u : K, Continuous (fOf u) :=
    fun u ↦ continuous_fst.comp (continuous_extendIcc hab.le u.1)
  have hsol : ∀ u : K, ∃ p : (ℝ → Vec n) × (ℝ → Vec n),
      IsCarathODESolOn q (fOf u) a b p.1 p.2 ∧ p.1 x₀ = 0 ∧ p.2 x₀ = 0 := fun u ↦ by
    obtain ⟨y, y', h, hy0, hy'0⟩ := exists_carathODESolOn hq ha hab.le hx₀
      (hfOf_cont u).continuousOn.integrableOn_Icc 0 0
    exact ⟨(y, y'), h, hy0, hy'0⟩
  choose sol hsol_spec using hsol
  let Φ : K →ₗ[ℂ] Vec n × Vec n :=
    { toFun := fun u ↦ ((sol u).1 x₁, (sol u).2 x₁)
      map_add' := fun u₁ u₂ ↦ by
        have hadd : IsCarathODESolOn q (fOf (u₁ + u₂)) a b
            ((sol u₁).1 + (sol u₂).1) ((sol u₁).2 + (sol u₂).2) :=
          (hsol_spec u₁).1.add (hsol_spec u₂).1 hq ha
            (hfOf_cont u₁).continuousOn.integrableOn_Icc
            (hfOf_cont u₂).continuousOn.integrableOn_Icc
        have huniq := isCarathODESolOn_unique hq ha
          (hfOf_cont (u₁ + u₂)).continuousOn.integrableOn_Icc hx₀ (hsol_spec (u₁ + u₂)).1 hadd
          (by simp [(hsol_spec (u₁ + u₂)).2.1, (hsol_spec u₁).2.1, (hsol_spec u₂).2.1])
          (by simp [(hsol_spec (u₁ + u₂)).2.2, (hsol_spec u₁).2.2, (hsol_spec u₂).2.2]) x₁ hx₁
        exact Prod.ext huniq.1 huniq.2
      map_smul' := fun c u ↦ by
        have huniq := isCarathODESolOn_unique hq ha
          (hfOf_cont (c • u)).continuousOn.integrableOn_Icc hx₀ (hsol_spec (c • u)).1
          ((hsol_spec u).1.smul c)
          (by simp [(hsol_spec (c • u)).2.1, (hsol_spec u).2.1])
          (by simp [(hsol_spec (c • u)).2.2, (hsol_spec u).2.2]) x₁ hx₁
        exact Prod.ext huniq.1 huniq.2 }
  have : FiniteDimensional ℂ K := finiteDimensional_homogSolSubmodule hq ha hab.le
  have hdim : Module.finrank ℂ K = Module.finrank ℂ (Vec n × Vec n) := by
    rw [finrank_homogSolSubmodule hq ha hab.le, Module.finrank_prod, finrank_euclideanSpace_fin]
    omega
  have hinj : Function.Injective Φ := by
    rw [injective_iff_map_eq_zero]
    intro u hu
    obtain ⟨k, k', hk, huk⟩ := u.2
    have hL := lagrange_identity_Icc hq ha hherm integrableOn_zero
      (hfOf_cont u).continuousOn.integrableOn_Icc hk (hsol_spec u).1
    have hzero : ∫ x in a..b, ⟪k x, fOf u x⟫_ℂ = 0 := by
      have hz1 : (sol u).1 x₁ = 0 := congrArg Prod.fst hu
      have hz1' : (sol u).2 x₁ = 0 := congrArg Prod.snd hu
      have hz0 : (sol u).1 x₀ = 0 := (hsol_spec u).2.1
      have hz0' : (sol u).2 x₀ = 0 := (hsol_spec u).2.2
      rcases hend with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simpa [hz0, hz0', hz1, hz1'] using hL
    have hint : ∫ x in a..b, ⟪(extendIcc hab.le u.1 x).1, (extendIcc hab.le u.1 x).1⟫_ℂ = 0 := by
      rw [← hzero]
      refine intervalIntegral.integral_congr fun x hx ↦ ?_
      rw [uIcc_of_le hab.le] at hx
      change ⟪(extendIcc hab.le u.1 x).1, fOf u x⟫_ℂ = ⟪k x, fOf u x⟫_ℂ
      rw [extendIcc_of_mem hab.le u.1 hx, huk ⟨x, hx⟩]
    exact eq_zero_of_homog_integral_norm_sq_eq_zero hq ha hab u hint
  obtain ⟨u, hu⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).1 hinj (c₀, c₁)
  exact ⟨fOf u, (sol u).1, (sol u).2, (hfOf_cont u).continuousOn,
    memLp_two_Ioo_of_continuousOn_Icc (hfOf_cont u).continuousOn, (hsol_spec u).1,
    congrArg Prod.fst hu, congrArg Prod.snd hu, (hsol_spec u).2.1, (hsol_spec u).2.2⟩

/-- Boundary-value surjectivity on `[a, b]` (`0 ≤ a < b`) with zero Cauchy data at the right
endpoint `b`: for any prescribed left Cauchy data `(c₀, c₁)` and a.e. Hermitian potential `q`,
there exist a continuous `f` (hence in $L^2(a, b)$) and a Carathéodory solution `(y, y')` of
`-y'' + q y = f` satisfying `y(a) = c₀, y'(a) = c₁, y(b) = 0, y'(b) = 0`. -/
theorem exists_carathODESolOn_right_zero_of_hermitian {n : ℕ} {q : ℝ → Mat n} {a b : ℝ}
    (hq : IsLocallySummablePotential q) (ha : 0 ≤ a) (hab : a < b)
    (hherm : ∀ᵐ x ∂volume.restrict (Ioo a b), (q x).IsHermitian) (c₀ c₁ : Vec n) :
    ∃ f y y' : ℝ → Vec n,
      ContinuousOn f (Icc a b) ∧ MemLp f 2 (volume.restrict (Ioo a b)) ∧
      IsCarathODESolOn q f a b y y' ∧ y a = c₀ ∧ y' a = c₁ ∧ y b = 0 ∧ y' b = 0 :=
  exists_carathODESolOn_endpoint_zero hq ha hab hherm (Or.inl ⟨rfl, rfl⟩) c₀ c₁

/-- Boundary-value surjectivity on `[a, b]` (`0 ≤ a < b`) with zero Cauchy data at the left
endpoint `a`: for any prescribed right Cauchy data `(c₀, c₁)` and a.e. Hermitian potential `q`,
there exist a continuous `f` (hence in $L^2(a, b)$) and a Carathéodory solution `(y, y')` of
`-y'' + q y = f` satisfying `y(a) = 0, y'(a) = 0, y(b) = c₀, y'(b) = c₁`. -/
theorem exists_carathODESolOn_left_zero_of_hermitian {n : ℕ} {q : ℝ → Mat n} {a b : ℝ}
    (hq : IsLocallySummablePotential q) (ha : 0 ≤ a) (hab : a < b)
    (hherm : ∀ᵐ x ∂volume.restrict (Ioo a b), (q x).IsHermitian) (c₀ c₁ : Vec n) :
    ∃ f y y' : ℝ → Vec n,
      ContinuousOn f (Icc a b) ∧ MemLp f 2 (volume.restrict (Ioo a b)) ∧
      IsCarathODESolOn q f a b y y' ∧ y a = 0 ∧ y' a = 0 ∧ y b = c₀ ∧ y' b = c₁ := by
  obtain ⟨f, y, y', hf, hlp, hsol, hyb, hy'b, hya, hy'a⟩ :=
    exists_carathODESolOn_endpoint_zero hq ha hab hherm (Or.inr ⟨rfl, rfl⟩) c₀ c₁
  exact ⟨f, y, y', hf, hlp, hsol, hya, hy'a, hyb, hy'b⟩

end Papers.arxiv_2503_09397
