module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nico Tauchnitz, "Optimal control problems
   with free right end point", arXiv:2503.07134, https://arxiv.org/abs/2503.07134. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2503.07134/README.md.
-/

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Analysis.Calculus.ContDiff.PiecewiseC1On
public import Papers.arxiv_2503_07134.PiecewiseSpaces

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Order.Interval.Finite
import Papers.arxiv_2503_07134.LinearHalfLineODE

/-!
# Standard Free-Right-Endpoint Optimal Control: Setup, Adjoint, and Needle Controls

This module formalizes the core setup, adjoint equation, elementary needle control, and
shadow-price identity from Chapter 1 (`1-0-Standardaufgabe.tex`, `1-1-PMP.tex:1-69`,
`1-2-Beweis.tex:1-126`, `1-3-Interpretation.tex:1-48`, and `1-7-Kapitalismusspiel.tex:12-48`) of
Nico Tauchnitz's monograph *Optimal control problems with free right end point*
(`arXiv:2503.07134v1`) under standard Lean axioms. Needle-variation sensitivity, the Pontryagin
Maximum Principle, and differential games live in `Papers.«arxiv-2503.07134».StandardProblem`.

## Main declarations

* `clmAdjoint`, `standardPontryagin`, `hasGradientAt_standardPontryagin`,
  `gradient_standardPontryagin`, `intervalIntegral_inner_pwDeriv_eq_sub`: adjoint, Pontryagin
  function, state gradient, and piecewise-`C¹` integration by parts.
* `StandardControlProblem`, `StandardControlProblem.objective`,
  `StandardControlProblem.IsAdmissible`, `StandardControlProblem.IsStrongLocalMin`,
  `StandardControlProblem.IsGlobalMin`, `StandardControlProblem.IsLipRegular`,
  `StandardControlProblem.IsPiecewiseLipRegular`, `isPiecewiseLipRegular_of_fixed_opponent`:
  standard problem data, optimality notions, and strip regularity.
* `existsUnique_adjoint_piecewise`, `existsUnique_adjoint`, `needleControl`,
  `shadow_price_opportunity_cost`: adjoint existence and uniqueness, elementary needle controls,
  and the Section 1.3 shadow-price / opportunity-cost identity.

## Source correspondence

* `1-0-Standardaufgabe.tex`, `1-1-PMP.tex`: `StandardControlProblem`, `standardPontryagin`.
* `1-2-Beweis.tex`: `existsUnique_adjoint`, `needleControl`.
* `1-3-Interpretation.tex` (`Interpretation1`): `shadow_price_opportunity_cost`.
* `1-7-Kapitalismusspiel.tex` (`12-48`): `StandardControlProblem.IsPiecewiseLipRegular`,
  `isPiecewiseLipRegular_of_fixed_opponent`, `existsUnique_adjoint_piecewise`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2503_07134

open Filter MeasureTheory Metric Set Topology
open scoped InnerProductSpace

/-! ### Riesz Operator Adjoint, Pontryagin Function, and Piecewise-`C¹` Integration by Parts -/

section AdjointAndPontryagin

/-- Continuous linear operator sending `T : E →L[ℝ] E` on a real Hilbert space `E` to its
Hilbert-space adjoint `T† : E →L[ℝ] E`. -/
noncomputable def clmAdjoint {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] : (E →L[ℝ] E) →L[ℝ] (E →L[ℝ] E) where
  toFun := ContinuousLinearMap.adjoint
  map_add' := map_add ContinuousLinearMap.adjoint
  map_smul' r T := by simp
  cont := ContinuousLinearMap.adjoint.continuous

/-- Definitional unfolding of `clmAdjoint`. -/
lemma clmAdjoint_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (T : E →L[ℝ] E) : clmAdjoint T = ContinuousLinearMap.adjoint T := by rfl

/-- Defining inner-product identity `⟪clmAdjoint T p, y⟫_ℝ = ⟪p, T y⟫_ℝ` on the left. -/
@[simp] lemma inner_clmAdjoint_left {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (T : E →L[ℝ] E) (p y : E) : ⟪clmAdjoint T p, y⟫_ℝ = ⟪p, T y⟫_ℝ :=
  ContinuousLinearMap.adjoint_inner_left T y p

/-- Defining inner-product identity `⟪y, clmAdjoint T p⟫_ℝ = ⟪T y, p⟫_ℝ` on the right. -/
@[simp] lemma inner_clmAdjoint_right {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (T : E →L[ℝ] E) (y p : E) : ⟪y, clmAdjoint T p⟫_ℝ = ⟪T y, p⟫_ℝ :=
  ContinuousLinearMap.adjoint_inner_right T y p

/-- The Hilbert-space adjoint preserves the operator norm. -/
@[simp] lemma norm_clmAdjoint {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (T : E →L[ℝ] E) : ‖clmAdjoint T‖ = ‖T‖ :=
  (ContinuousLinearMap.adjoint : (E →L[ℝ] E) ≃ₗᵢ[ℝ] (E →L[ℝ] E)).norm_map T

/-- Standard Pontryagin function `H^S(t, x, u, p) = ⟪p, φ(t, x, u)⟫_ℝ - f(t, x, u)`. -/
def standardPontryagin {E X : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (φ : ℝ → E → X → E) (f : ℝ → E → X → ℝ) (t : ℝ) (x : E) (u : X) (p : E) : ℝ :=
  ⟪p, φ t x u⟫_ℝ - f t x u

/-- Unapplied definitional unfolding of `standardPontryagin`. -/
lemma standardPontryagin_def {E X : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (φ : ℝ → E → X → E) (f : ℝ → E → X → ℝ) :
    standardPontryagin φ f = fun t x u p ↦ ⟪p, φ t x u⟫_ℝ - f t x u := by rfl

/-- Evaluation formula for `standardPontryagin`. -/
@[simp, grind =] lemma standardPontryagin_apply {E X : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (φ : ℝ → E → X → E) (f : ℝ → E → X → ℝ) (t : ℝ) (x : E) (u : X)
    (p : E) : standardPontryagin φ f t x u p = ⟪p, φ t x u⟫_ℝ - f t x u := by rfl

/-- State-gradient of `y ↦ standardPontryagin φ f t y u p` from Fréchet derivatives `φx` and
`fx`. -/
theorem hasGradientAt_standardPontryagin {E X : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {φ : ℝ → E → X → E} {f : ℝ → E → X → ℝ}
    {φx : E →L[ℝ] E} {fx : E →L[ℝ] ℝ} {t : ℝ} {x : E} {u : X} (p : E)
    (hφ : HasFDerivAt (fun y ↦ φ t y u) φx x) (hf : HasFDerivAt (fun y ↦ f t y u) fx x) :
    HasGradientAt (fun y ↦ standardPontryagin φ f t y u p)
      (clmAdjoint φx p - (InnerProductSpace.toDual ℝ E).symm fx) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have h1 : HasFDerivAt (fun y ↦ ⟪p, φ t y u⟫_ℝ) ((InnerProductSpace.toDual ℝ E p).comp φx) x :=
    (show (fun y ↦ ⟪p, φ t y u⟫_ℝ) = (InnerProductSpace.toDual ℝ E p) ∘ (fun y ↦ φ t y u) from
      funext fun y ↦ (InnerProductSpace.toDual_apply_apply).symm) ▸
      (InnerProductSpace.toDual ℝ E p).hasFDerivAt.comp x hφ
  have hdual : (InnerProductSpace.toDual ℝ E p).comp φx - fx = InnerProductSpace.toDual ℝ E
      (clmAdjoint φx p - (InnerProductSpace.toDual ℝ E).symm fx) := by
    ext v; simp [InnerProductSpace.toDual_apply_apply]
  exact hdual ▸ HasFDerivAt.sub h1 hf

/-- State-gradient formula for `standardPontryagin` at a differentiable state `x`. -/
theorem gradient_standardPontryagin {E X : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {φ : ℝ → E → X → E} {f : ℝ → E → X → ℝ} {t : ℝ} {x : E} {u : X} (p : E)
    (hφ : DifferentiableAt ℝ (fun y ↦ φ t y u) x) (hf : DifferentiableAt ℝ (fun y ↦ f t y u) x) :
    gradient (fun y ↦ standardPontryagin φ f t y u p) x =
      clmAdjoint (fderiv ℝ (fun y ↦ φ t y u) x) p - gradient (fun y ↦ f t y u) x :=
  (hasGradientAt_standardPontryagin p hφ.hasFDerivAt hf.hasFDerivAt).gradient

/-- Subtraction linearity of `pwDeriv` on `[a, b]` (`a < b`) for piecewise-`C¹` curves in a
Banach space. -/
theorem pwDeriv_sub_of_isPiecewiseC1On {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {f g : ℝ → E} {a b t : ℝ} (hab : a < b)
    (hf : TauCeti.IsPiecewiseC1On f a b) (hg : TauCeti.IsPiecewiseC1On g a b) (ht : t ∈ Icc a b) :
    pwDeriv (fun s ↦ f s - g s) b t = pwDeriv f b t - pwDeriv g b t := by
  obtain ⟨_, hf_R, hf_L, _⟩ := (tauCeti_isPiecewiseC1On_iff_pwDeriv hab.le).mp hf
  obtain ⟨_, hg_R, hg_L, _⟩ := (tauCeti_isPiecewiseC1On_iff_pwDeriv hab.le).mp hg
  rcases ht.2.eq_or_lt with rfl | hlt
  · rw [pwDeriv_of_ge le_rfl, pwDeriv_of_ge le_rfl, pwDeriv_of_ge le_rfl]
    exact ((hf_L hab).hasDerivWithinAt.sub (hg_L hab).hasDerivWithinAt).derivWithin
      (uniqueDiffWithinAt_Iic t)
  · rw [pwDeriv_of_lt hlt, pwDeriv_of_lt hlt, pwDeriv_of_lt hlt]
    exact ((hf_R t ⟨ht.1, hlt⟩).hasDerivWithinAt.sub
      (hg_R t ⟨ht.1, hlt⟩).hasDerivWithinAt).derivWithin (uniqueDiffWithinAt_Ici t)

private lemma intervalIntegral_deriv_eq_sub_pc1 {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {g : ℝ → E} {a b u v : ℝ}
    (hg : TauCeti.IsPiecewiseC1On g a b) (hab : a ≤ b) (hu : u ∈ Icc a b) (hv : v ∈ Icc a b) :
    ∫ s in u..v, deriv g s = g v - g u := by
  wlog huv : u ≤ v generalizing u v
  · rw [intervalIntegral.integral_symm, this hv hu (le_of_not_ge huv), neg_sub]
  obtain ⟨pg, _, hgC1⟩ := hg.exists_breakpoints
  rw [uIcc_of_le hab] at hgC1
  refine TauCeti.Icc_induction_of_disjoint_Ioo (p := pg) (s := Icc a b)
    (Q := fun c d ↦ ∫ s in c..d, deriv g s = g d - g c) (fun c d hcd hsub hdisj ↦ ?_)
    (fun c m d hcm hmd hsub h1 h2 ↦ ?_) huv (Icc_subset_Icc hu.1 hv.2)
  · have hC1_cd := hgC1 c d hsub hdisj
    have hdiff : ∀ s ∈ uIoo c d, DifferentiableAt ℝ g s := fun s hs ↦ by
      rw [uIoo_of_le hcd] at hs
      exact (hC1_cd.differentiableOn one_ne_zero).differentiableAt (Icc_mem_nhds hs.1 hs.2)
    have hint := hg.intervalIntegrable_deriv.mono_set (uIcc_subset_uIcc
      (uIcc_of_le hab ▸ hsub (left_mem_Icc.mpr hcd))
      (uIcc_of_le hab ▸ hsub (right_mem_Icc.mpr hcd)))
    exact intervalIntegral.integral_deriv_eq_sub_uIoo (uIcc_of_le hcd ▸ hC1_cd.continuousOn)
      hdiff hint
  · have hint1 := hg.intervalIntegrable_deriv.mono_set (uIcc_subset_uIcc
      (uIcc_of_le hab ▸ hsub (left_mem_Icc.mpr (hcm.trans hmd)))
      (uIcc_of_le hab ▸ hsub ⟨hcm, hmd⟩))
    have hint2 := hg.intervalIntegrable_deriv.mono_set (uIcc_subset_uIcc
      (uIcc_of_le hab ▸ hsub ⟨hcm, hmd⟩)
      (uIcc_of_le hab ▸ hsub (right_mem_Icc.mpr (hcm.trans hmd))))
    rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2, h1, h2]; abel

/-- Subinterval piecewise-`C¹` integration by parts for real inner products: if `p` and `y` are
piecewise `C¹` on `[a, b]` (`a ≤ b`) and `u, v ∈ [a, b]`, then
`∫ t in u..v, (⟪pwDeriv p b t, y t⟫_ℝ + ⟪p t, pwDeriv y b t⟫_ℝ) = ⟪p v, y v⟫_ℝ - ⟪p u, y u⟫_ℝ`. -/
theorem intervalIntegral_inner_pwDeriv_eq_sub_of_mem {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {p y : ℝ → E} {a b u v : ℝ}
    (hp : TauCeti.IsPiecewiseC1On p a b) (hy : TauCeti.IsPiecewiseC1On y a b)
    (hab : a ≤ b) (hu : u ∈ Icc a b) (hv : v ∈ Icc a b) :
    ∫ t in u..v, (⟪pwDeriv p b t, y t⟫_ℝ + ⟪p t, pwDeriv y b t⟫_ℝ) =
      ⟪p v, y v⟫_ℝ - ⟪p u, y u⟫_ℝ := by
  classical
  let g : ℝ → ℝ := fun t ↦ ⟪p t, y t⟫_ℝ
  obtain ⟨pp, hpp, hpC1⟩ := hp.exists_breakpoints
  obtain ⟨py, hpy, hyC1⟩ := hy.exists_breakpoints
  have hg_pc1 : TauCeti.IsPiecewiseC1On g a b := by
    refine TauCeti.IsPiecewiseC1On.of_breakpoints (hp.continuousOn.inner hy.continuousOn)
      (pp ∪ py) (fun x hx ↦ (Finset.mem_union.mp hx).elim (hpp ·) (hpy ·)) fun c d hcd hdisj ↦ ?_
    rw [Finset.coe_union, disjoint_union_left] at hdisj
    exact (hpC1 c d hcd hdisj.1).inner ℝ (hyC1 c d hcd hdisj.2)
  rw [← intervalIntegral_deriv_eq_sub_pc1 hg_pc1 hab hu hv]
  obtain ⟨Fp, _, hFp⟩ := exists_finset_pwDeriv_eq_deriv hp hab
  obtain ⟨Fy, _, hFy⟩ := exists_finset_pwDeriv_eq_deriv hy hab
  refine intervalIntegral.integral_congr_ae ?_
  have hae : ∀ᵐ s ∂volume, s ∉ (((Fp ∪ Fy : Finset ℝ) : Set ℝ) ∪ {a, b}) :=
    compl_mem_ae_iff.mpr (by simpa using
      ((Fp ∪ Fy).finite_toSet.union (Set.toFinite {a, b})).measure_zero volume)
  filter_upwards [hae] with s hs_not hs_mem
  have hs_Icc : s ∈ Icc a b :=
    (uIcc_of_le hab ▸ uIcc_subset_uIcc (uIcc_of_le hab ▸ hu) (uIcc_of_le hab ▸ hv))
      (uIoc_subset_uIcc hs_mem)
  have hs_Ioo : s ∈ Ioo a b := ⟨hs_Icc.1.lt_of_ne' (fun h ↦ hs_not (Or.inr (Or.inl h))),
    hs_Icc.2.lt_of_ne (fun h ↦ hs_not (Or.inr (Or.inr h)))⟩
  have hsFp : s ∉ (Fp : Set ℝ) :=
    fun h ↦ hs_not (Or.inl (Finset.mem_coe.mpr (Finset.mem_union_left _ h)))
  have hsFy : s ∉ (Fy : Set ℝ) :=
    fun h ↦ hs_not (Or.inl (Finset.mem_coe.mpr (Finset.mem_union_right _ h)))
  obtain ⟨hdp, heqp⟩ := hFp s ⟨hs_Ioo, hsFp⟩
  obtain ⟨hdy, heqy⟩ := hFy s ⟨hs_Ioo, hsFy⟩
  rw [heqp, heqy, add_comm]; exact ((hdp.hasDerivAt.inner ℝ hdy.hasDerivAt).deriv).symm

/-- Piecewise-`C¹` integration by parts on `[c, d]` (`c ≤ d`):
`∫ t in c..d, (⟪pwDeriv p d t, y t⟫_ℝ + ⟪p t, pwDeriv y d t⟫_ℝ) = ⟪p d, y d⟫_ℝ - ⟪p c, y c⟫_ℝ`. -/
theorem intervalIntegral_inner_pwDeriv_eq_sub {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {p y : ℝ → E} {c d : ℝ}
    (hp : TauCeti.IsPiecewiseC1On p c d) (hy : TauCeti.IsPiecewiseC1On y c d) (hcd : c ≤ d) :
    ∫ t in c..d, (⟪pwDeriv p d t, y t⟫_ℝ + ⟪p t, pwDeriv y d t⟫_ℝ) =
      ⟪p d, y d⟫_ℝ - ⟪p c, y c⟫_ℝ :=
  intervalIntegral_inner_pwDeriv_eq_sub_of_mem hp hy hcd
    (left_mem_Icc.mpr hcd) (right_mem_Icc.mpr hcd)

end AdjointAndPontryagin

/-! ### Standard Control Problem Setup and Piecewise-Lipschitz Regularity -/

section ProblemSetup

/-- Data of a standard finite-horizon optimal control problem with free right endpoint and
terminal scrap/salvage functional `S`. -/
structure StandardControlProblem (E X : Type*) where
  /-- Initial time `t₀`. -/ t₀ : ℝ
  /-- Terminal time `t₁`. -/ t₁ : ℝ
  /-- Prescribed initial state `x(t₀) = x₀`. -/ x₀ : E
  /-- Control constraint set `U ⊆ X`. -/ U : Set X
  /-- Running cost integrand `f(t, x, u)`. -/ f : ℝ → E → X → ℝ
  /-- State dynamics right-hand side `φ(t, x, u)`. -/ φ : ℝ → E → X → E
  /-- Terminal scrap/salvage functional `S(x(t₁))`. -/ S : E → ℝ

/-- Objective functional `J(x, u) = ∫_{t₀}^{t₁} f(t, x(t), u(t)) dt + S(x(t₁))`. -/
noncomputable def StandardControlProblem.objective {E X : Type*} (P : StandardControlProblem E X)
    (x : ℝ → E) (u : ℝ → X) : ℝ :=
  (∫ t in P.t₀..P.t₁, P.f t (x t) (u t)) + P.S (x P.t₁)

/-- Unapplied definitional unfolding of `StandardControlProblem.objective`. -/
lemma StandardControlProblem.objective_def {E X : Type*} (P : StandardControlProblem E X) :
    P.objective = fun x u ↦ (∫ t in P.t₀..P.t₁, P.f t (x t) (u t)) + P.S (x P.t₁) := by rfl

/-- Evaluation formula for `StandardControlProblem.objective`. -/
@[simp, grind =] lemma StandardControlProblem.objective_apply {E X : Type*}
    (P : StandardControlProblem E X) (x : ℝ → E) (u : ℝ → X) :
    P.objective x u = (∫ t in P.t₀..P.t₁, P.f t (x t) (u t)) + P.S (x P.t₁) := by rfl

/-- Admissibility class of state-control pairs `(x, u)`: `t₀ < t₁`, `x ∈ PC₁([t₀, t₁], E)`,
`u ∈ PC([t₀, t₁], U)`, `x(t₀) = x₀`, and `pwDeriv x t₁ t = φ(t, x(t), u(t))` on `[t₀, t₁]`. -/
def StandardControlProblem.IsAdmissible {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace X] (P : StandardControlProblem E X) (x : ℝ → E) (u : ℝ → X) : Prop :=
  P.t₀ < P.t₁ ∧ TauCeti.IsPiecewiseC1On x P.t₀ P.t₁ ∧ IsPiecewiseContinuousOn u P.t₀ P.t₁ ∧
  MapsTo u (Icc P.t₀ P.t₁) P.U ∧ x P.t₀ = P.x₀ ∧
  ∀ t ∈ Icc P.t₀ P.t₁, pwDeriv x P.t₁ t = P.φ t (x t) (u t)

/-- Equivalence characterization of `StandardControlProblem.IsAdmissible`. -/
@[simp, grind =] lemma StandardControlProblem.isAdmissible_iff {E X : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace X]
    (P : StandardControlProblem E X) (x : ℝ → E) (u : ℝ → X) :
    P.IsAdmissible x u ↔
      P.t₀ < P.t₁ ∧ TauCeti.IsPiecewiseC1On x P.t₀ P.t₁ ∧ IsPiecewiseContinuousOn u P.t₀ P.t₁ ∧
      MapsTo u (Icc P.t₀ P.t₁) P.U ∧ x P.t₀ = P.x₀ ∧
      ∀ t ∈ Icc P.t₀ P.t₁, pwDeriv x P.t₁ t = P.φ t (x t) (u t) := by rfl

/-- Equivalence between the pointwise `pwDeriv` state ODE and the Volterra integral equation on
`[t₀, t₁]` whenever `t ↦ P.φ t (x t) (u t)` is piecewise continuous. -/
theorem StandardControlProblem.pwDeriv_eq_iff_integral_eq {E X : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (P : StandardControlProblem E X) {x : ℝ → E} {u : ℝ → X}
    (ht : P.t₀ < P.t₁) (hx : TauCeti.IsPiecewiseC1On x P.t₀ P.t₁) (hx₀ : x P.t₀ = P.x₀)
    (hφ : IsPiecewiseContinuousOn (fun t ↦ P.φ t (x t) (u t)) P.t₀ P.t₁) :
    (∀ t ∈ Icc P.t₀ P.t₁, pwDeriv x P.t₁ t = P.φ t (x t) (u t)) ↔
      (∀ t ∈ Icc P.t₀ P.t₁, x t = P.x₀ + ∫ s in P.t₀..t, P.φ s (x s) (u s)) := by
  constructor
  · intro hode t ht_mem
    obtain ⟨F, _, hF⟩ := exists_finset_pwDeriv_eq_deriv hx ht.le
    have hcongr : ∫ s in P.t₀..t, P.φ s (x s) (u s) = ∫ s in P.t₀..t, deriv x s := by
      refine intervalIntegral.integral_congr_ae ?_
      have hae : ∀ᵐ s ∂volume, s ∉ ((F : Set ℝ) ∪ {P.t₀, P.t₁}) :=
        compl_mem_ae_iff.mpr (by simpa using
          (F.finite_toSet.union (Set.toFinite {P.t₀, P.t₁})).measure_zero volume)
      filter_upwards [hae] with s hs_not hs_mem
      have hs_Icc : s ∈ Icc P.t₀ P.t₁ :=
        uIcc_subset_Icc (left_mem_Icc.mpr ht.le) ht_mem (uIoc_subset_uIcc hs_mem)
      rw [← hode s hs_Icc, (hF s ⟨⟨hs_Icc.1.lt_of_ne' (fun h ↦ hs_not (Or.inr (Or.inl h))),
        hs_Icc.2.lt_of_ne (fun h ↦ hs_not (Or.inr (Or.inr h)))⟩,
        fun h ↦ hs_not (Or.inl h)⟩).2]
    rw [hcongr, intervalIntegral_deriv_eq_sub_pc1 hx ht.le (left_mem_Icc.mpr ht.le) ht_mem, hx₀]
    abel
  · intro hint t ht_mem
    rw [pwDeriv_congr ht (fun s hs ↦ hint s hs) ht_mem]
    have hshift : pwDeriv (fun v ↦ P.x₀ + ∫ s in P.t₀..v, P.φ s (x s) (u s)) P.t₁ t =
        pwDeriv (fun v ↦ ∫ s in P.t₀..v, P.φ s (x s) (u s)) P.t₁ t := by
      rcases ht_mem.2.eq_or_lt with rfl | htb
      · rw [pwDeriv_of_ge le_rfl, pwDeriv_of_ge le_rfl, derivWithin_const_add P.x₀]
      · rw [pwDeriv_of_lt htb, pwDeriv_of_lt htb, derivWithin_const_add P.x₀]
    rw [hshift, pwDeriv_intervalIntegral_eq_of_mem_Icc hφ ht ht_mem]

/-- Constructing admissibility from the integral equation when `t ↦ P.φ t (x t) (u t)` is
piecewise continuous on `[t₀, t₁]`. -/
theorem StandardControlProblem.isAdmissible_of_integral_eq {E X : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] [TopologicalSpace X] (P : StandardControlProblem E X)
    {x : ℝ → E} {u : ℝ → X} (ht : P.t₀ < P.t₁) (hu : IsPiecewiseContinuousOn u P.t₀ P.t₁)
    (hu_mem : MapsTo u (Icc P.t₀ P.t₁) P.U)
    (hφ : IsPiecewiseContinuousOn (fun t ↦ P.φ t (x t) (u t)) P.t₀ P.t₁)
    (hint : ∀ t ∈ Icc P.t₀ P.t₁, x t = P.x₀ + ∫ s in P.t₀..t, P.φ s (x s) (u s)) :
    P.IsAdmissible x u := by
  have hx_pc1 : TauCeti.IsPiecewiseC1On x P.t₀ P.t₁ :=
    ((TauCeti.IsPiecewiseC1On.of_contDiffOn contDiffOn_const).add
      (intervalIntegral_isPiecewiseContinuousOn_isPiecewiseC1On hφ ht.le)).congr
      (uIcc_of_le ht.le ▸ fun t ht' ↦ hint t ht')
  have hx₀ : x P.t₀ = P.x₀ := by simpa using hint P.t₀ (left_mem_Icc.mpr ht.le)
  exact ⟨ht, hx_pc1, hu, hu_mem, hx₀, (P.pwDeriv_eq_iff_integral_eq ht hx_pc1 hx₀ hφ).mpr hint⟩

/-- Strong local minimum: `(x_*, u_*)` is admissible and minimizes `P.objective` among all
admissible `(x, u)` with `sup_{t ∈ [t₀, t₁]} ‖x t - x_* t‖ < ε`. -/
def StandardControlProblem.IsStrongLocalMin {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace X] (P : StandardControlProblem E X) (x_star : ℝ → E) (u_star : ℝ → X) :
    Prop :=
  P.IsAdmissible x_star u_star ∧ ∃ ε > 0, ∀ x u, P.IsAdmissible x u →
    (∀ t ∈ Icc P.t₀ P.t₁, ‖x t - x_star t‖ < ε) → P.objective x_star u_star ≤ P.objective x u

/-- Equivalence characterization of `StandardControlProblem.IsStrongLocalMin`. -/
@[simp, grind =] lemma StandardControlProblem.isStrongLocalMin_iff {E X : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace X]
    (P : StandardControlProblem E X) (x_star : ℝ → E) (u_star : ℝ → X) :
    P.IsStrongLocalMin x_star u_star ↔ P.IsAdmissible x_star u_star ∧ ∃ ε > 0, ∀ x u,
      P.IsAdmissible x u → (∀ t ∈ Icc P.t₀ P.t₁, ‖x t - x_star t‖ < ε) →
      P.objective x_star u_star ≤ P.objective x u := by rfl

/-- Global minimum over all admissible control processes `(x, u)`. -/
def StandardControlProblem.IsGlobalMin {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace X] (P : StandardControlProblem E X) (x_star : ℝ → E) (u_star : ℝ → X) :
    Prop :=
  P.IsAdmissible x_star u_star ∧ ∀ x u, P.IsAdmissible x u →
    P.objective x_star u_star ≤ P.objective x u

/-- Equivalence characterization of `StandardControlProblem.IsGlobalMin`. -/
@[simp, grind =] lemma StandardControlProblem.isGlobalMin_iff {E X : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace X]
    (P : StandardControlProblem E X) (x_star : ℝ → E) (u_star : ℝ → X) :
    P.IsGlobalMin x_star u_star ↔ P.IsAdmissible x_star u_star ∧
      ∀ x u, P.IsAdmissible x u → P.objective x_star u_star ≤ P.objective x u := by rfl

/-- Every global minimum is a strong local minimum. -/
theorem StandardControlProblem.IsGlobalMin.isStrongLocalMin {E X : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace X] {P : StandardControlProblem E X}
    {x_star : ℝ → E} {u_star : ℝ → X} (h : P.IsGlobalMin x_star u_star) :
    P.IsStrongLocalMin x_star u_star := ⟨h.1, 1, zero_lt_one, fun x u hadm _ ↦ h.2 x u hadm⟩

/-- Neighborhood-strip regularity around `x_*` with explicit strip radius `γ > 0`, including `C¹`
regularity of `S` at `x_*(t₁)`. -/
def StandardControlProblem.IsLipRegularWith {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace X] (P : StandardControlProblem E X) (x_star : ℝ → E) (γ : ℝ) : Prop :=
  0 < γ ∧
  ContinuousOn (fun q : ℝ × E × X ↦ P.f q.1 q.2.1 q.2.2)
    {q | q.1 ∈ Icc P.t₀ P.t₁ ∧ ‖q.2.1 - x_star q.1‖ < γ} ∧
  ContinuousOn (fun q : ℝ × E × X ↦ P.φ q.1 q.2.1 q.2.2)
    {q | q.1 ∈ Icc P.t₀ P.t₁ ∧ ‖q.2.1 - x_star q.1‖ < γ} ∧
  (∀ t ∈ Icc P.t₀ P.t₁, ∀ x : E, ‖x - x_star t‖ < γ → ∀ u : X,
    DifferentiableAt ℝ (fun y ↦ P.f t y u) x ∧ DifferentiableAt ℝ (fun y ↦ P.φ t y u) x) ∧
  ContinuousOn (fun q : ℝ × E × X ↦ fderiv ℝ (fun y ↦ P.f q.1 y q.2.2) q.2.1)
    {q | q.1 ∈ Icc P.t₀ P.t₁ ∧ ‖q.2.1 - x_star q.1‖ < γ} ∧
  ContinuousOn (fun q : ℝ × E × X ↦ fderiv ℝ (fun y ↦ P.φ q.1 y q.2.2) q.2.1)
    {q | q.1 ∈ Icc P.t₀ P.t₁ ∧ ‖q.2.1 - x_star q.1‖ < γ} ∧
  ContDiffAt ℝ 1 P.S (x_star P.t₁)

/-- Equivalence characterization of `StandardControlProblem.IsLipRegularWith`. -/
@[simp, grind =] lemma StandardControlProblem.isLipRegularWith_iff {E X : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace X]
    (P : StandardControlProblem E X) (x_star : ℝ → E) (γ : ℝ) :
    P.IsLipRegularWith x_star γ ↔
      0 < γ ∧
      ContinuousOn (fun q : ℝ × E × X ↦ P.f q.1 q.2.1 q.2.2)
        {q | q.1 ∈ Icc P.t₀ P.t₁ ∧ ‖q.2.1 - x_star q.1‖ < γ} ∧
      ContinuousOn (fun q : ℝ × E × X ↦ P.φ q.1 q.2.1 q.2.2)
        {q | q.1 ∈ Icc P.t₀ P.t₁ ∧ ‖q.2.1 - x_star q.1‖ < γ} ∧
      (∀ t ∈ Icc P.t₀ P.t₁, ∀ x : E, ‖x - x_star t‖ < γ → ∀ u : X,
        DifferentiableAt ℝ (fun y ↦ P.f t y u) x ∧ DifferentiableAt ℝ (fun y ↦ P.φ t y u) x) ∧
      ContinuousOn (fun q : ℝ × E × X ↦ fderiv ℝ (fun y ↦ P.f q.1 y q.2.2) q.2.1)
        {q | q.1 ∈ Icc P.t₀ P.t₁ ∧ ‖q.2.1 - x_star q.1‖ < γ} ∧
      ContinuousOn (fun q : ℝ × E × X ↦ fderiv ℝ (fun y ↦ P.φ q.1 y q.2.2) q.2.1)
        {q | q.1 ∈ Icc P.t₀ P.t₁ ∧ ‖q.2.1 - x_star q.1‖ < γ} ∧
      ContDiffAt ℝ 1 P.S (x_star P.t₁) := by rfl

/-- Neighborhood-strip regularity around `x_*`: existence of `γ > 0` satisfying
`IsLipRegularWith`. -/
def StandardControlProblem.IsLipRegular {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace X] (P : StandardControlProblem E X) (x_star : ℝ → E) : Prop :=
  ∃ γ : ℝ, P.IsLipRegularWith x_star γ

/-- Equivalence characterization of `StandardControlProblem.IsLipRegular`. -/
@[simp, grind =] lemma StandardControlProblem.isLipRegular_iff {E X : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace X]
    (P : StandardControlProblem E X) (x_star : ℝ → E) :
    P.IsLipRegular x_star ↔ ∃ γ : ℝ, P.IsLipRegularWith x_star γ := by rfl

/-- Piecewise-in-`t` neighborhood-strip regularity with explicit radius `γ > 0`: `f` and `φ` agree
along a finite partition `t₀ = s₀ < s₁ < ... < s_{N+1} = t₁` with continuous `C¹`-in-`x`
extensions `f_p i`, `φ_p i` on each closed subinterval strip `[sᵢ, sᵢ₊₁]`. -/
def StandardControlProblem.IsPiecewiseLipRegularWith {E X : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace X] (P : StandardControlProblem E X)
    (x_star : ℝ → E) (γ : ℝ) : Prop :=
  0 < γ ∧ ContDiffAt ℝ 1 P.S (x_star P.t₁) ∧
  ∃ (N : ℕ) (s : Fin (N + 2) → ℝ)
    (f_p : Fin (N + 1) → ℝ → E → X → ℝ) (φ_p : Fin (N + 1) → ℝ → E → X → E),
    StrictMono s ∧ s 0 = P.t₀ ∧ s (Fin.last (N + 1)) = P.t₁ ∧
    (∀ i : Fin (N + 1),
      ContinuousOn (fun q : ℝ × E × X ↦ f_p i q.1 q.2.1 q.2.2)
        {q | q.1 ∈ Icc (s i.castSucc) (s i.succ) ∧ ‖q.2.1 - x_star q.1‖ < γ} ∧
      ContinuousOn (fun q : ℝ × E × X ↦ φ_p i q.1 q.2.1 q.2.2)
        {q | q.1 ∈ Icc (s i.castSucc) (s i.succ) ∧ ‖q.2.1 - x_star q.1‖ < γ} ∧
      (∀ t ∈ Icc (s i.castSucc) (s i.succ), ∀ x : E, ‖x - x_star t‖ < γ → ∀ u : X,
        DifferentiableAt ℝ (fun y ↦ f_p i t y u) x ∧
        DifferentiableAt ℝ (fun y ↦ φ_p i t y u) x) ∧
      ContinuousOn (fun q : ℝ × E × X ↦ fderiv ℝ (fun y ↦ f_p i q.1 y q.2.2) q.2.1)
        {q | q.1 ∈ Icc (s i.castSucc) (s i.succ) ∧ ‖q.2.1 - x_star q.1‖ < γ} ∧
      ContinuousOn (fun q : ℝ × E × X ↦ fderiv ℝ (fun y ↦ φ_p i q.1 y q.2.2) q.2.1)
        {q | q.1 ∈ Icc (s i.castSucc) (s i.succ) ∧ ‖q.2.1 - x_star q.1‖ < γ}) ∧
    (∀ i : Fin (N + 1), ∀ t ∈ Ico (s i.castSucc) (s i.succ), ∀ x : E,
      ‖x - x_star t‖ < γ → ∀ u : X, f_p i t x u = P.f t x u ∧ φ_p i t x u = P.φ t x u) ∧
    (∀ x : E, ‖x - x_star P.t₁‖ < γ → ∀ u : X,
      f_p (Fin.last N) P.t₁ x u = P.f P.t₁ x u ∧ φ_p (Fin.last N) P.t₁ x u = P.φ P.t₁ x u)

/-- Equivalence characterization of `StandardControlProblem.IsPiecewiseLipRegularWith`. -/
@[simp, grind =] lemma StandardControlProblem.isPiecewiseLipRegularWith_iff {E X : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace X]
    (P : StandardControlProblem E X) (x_star : ℝ → E) (γ : ℝ) :
    P.IsPiecewiseLipRegularWith x_star γ ↔
      0 < γ ∧ ContDiffAt ℝ 1 P.S (x_star P.t₁) ∧
      ∃ (N : ℕ) (s : Fin (N + 2) → ℝ)
        (f_p : Fin (N + 1) → ℝ → E → X → ℝ) (φ_p : Fin (N + 1) → ℝ → E → X → E),
        StrictMono s ∧ s 0 = P.t₀ ∧ s (Fin.last (N + 1)) = P.t₁ ∧
        (∀ i : Fin (N + 1),
          ContinuousOn (fun q : ℝ × E × X ↦ f_p i q.1 q.2.1 q.2.2)
            {q | q.1 ∈ Icc (s i.castSucc) (s i.succ) ∧ ‖q.2.1 - x_star q.1‖ < γ} ∧
          ContinuousOn (fun q : ℝ × E × X ↦ φ_p i q.1 q.2.1 q.2.2)
            {q | q.1 ∈ Icc (s i.castSucc) (s i.succ) ∧ ‖q.2.1 - x_star q.1‖ < γ} ∧
          (∀ t ∈ Icc (s i.castSucc) (s i.succ), ∀ x : E, ‖x - x_star t‖ < γ → ∀ u : X,
            DifferentiableAt ℝ (fun y ↦ f_p i t y u) x ∧
            DifferentiableAt ℝ (fun y ↦ φ_p i t y u) x) ∧
          ContinuousOn (fun q : ℝ × E × X ↦ fderiv ℝ (fun y ↦ f_p i q.1 y q.2.2) q.2.1)
            {q | q.1 ∈ Icc (s i.castSucc) (s i.succ) ∧ ‖q.2.1 - x_star q.1‖ < γ} ∧
          ContinuousOn (fun q : ℝ × E × X ↦ fderiv ℝ (fun y ↦ φ_p i q.1 y q.2.2) q.2.1)
            {q | q.1 ∈ Icc (s i.castSucc) (s i.succ) ∧ ‖q.2.1 - x_star q.1‖ < γ}) ∧
        (∀ i : Fin (N + 1), ∀ t ∈ Ico (s i.castSucc) (s i.succ), ∀ x : E,
          ‖x - x_star t‖ < γ → ∀ u : X, f_p i t x u = P.f t x u ∧ φ_p i t x u = P.φ t x u) ∧
        (∀ x : E, ‖x - x_star P.t₁‖ < γ → ∀ u : X,
          f_p (Fin.last N) P.t₁ x u = P.f P.t₁ x u ∧ φ_p (Fin.last N) P.t₁ x u = P.φ P.t₁ x u) := by
  rfl

/-- Piecewise-in-`t` neighborhood-strip regularity around `x_*`. -/
def StandardControlProblem.IsPiecewiseLipRegular {E X : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace X] (P : StandardControlProblem E X)
    (x_star : ℝ → E) : Prop :=
  ∃ γ : ℝ, P.IsPiecewiseLipRegularWith x_star γ

/-- Equivalence characterization of `StandardControlProblem.IsPiecewiseLipRegular`. -/
@[simp, grind =] lemma StandardControlProblem.isPiecewiseLipRegular_iff {E X : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace X]
    (P : StandardControlProblem E X) (x_star : ℝ → E) :
    P.IsPiecewiseLipRegular x_star ↔ ∃ γ : ℝ, P.IsPiecewiseLipRegularWith x_star γ := by rfl

/-- `IsLipRegularWith` implies `IsPiecewiseLipRegularWith` with a single-interval partition
`![t₀, t₁]` whenever `t₀ < t₁`. -/
theorem StandardControlProblem.IsLipRegularWith.isPiecewiseLipRegularWith {E X : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace X] {P : StandardControlProblem E X}
    {x_star : ℝ → E} {γ : ℝ} (h : P.IsLipRegularWith x_star γ) (ht : P.t₀ < P.t₁) :
    P.IsPiecewiseLipRegularWith x_star γ := by
  obtain ⟨hγ, hf, hφ, hdiff, hfx, hφx, hS⟩ := h
  let s : Fin 2 → ℝ := fun k ↦ if k = 0 then P.t₀ else P.t₁
  have hs_mono : StrictMono s := fun a b hab ↦ by
    fin_cases a <;> fin_cases b <;> first | contradiction | exact ht
  refine ⟨hγ, hS, 0, s, fun _ ↦ P.f, fun _ ↦ P.φ, hs_mono, rfl, rfl, fun i ↦ ?_,
    fun _ _ _ _ _ _ ↦ ⟨rfl, rfl⟩, fun _ _ _ ↦ ⟨rfl, rfl⟩⟩
  fin_cases i; exact ⟨hf, hφ, hdiff, hfx, hφx⟩

/-- `IsLipRegular` implies `IsPiecewiseLipRegular` whenever `t₀ < t₁`. -/
theorem StandardControlProblem.IsLipRegular.isPiecewiseLipRegular {E X : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace X] {P : StandardControlProblem E X}
    {x_star : ℝ → E} (h : P.IsLipRegular x_star) (ht : P.t₀ < P.t₁) :
    P.IsPiecewiseLipRegular x_star :=
  let ⟨γ, hγ⟩ := h; ⟨γ, hγ.isPiecewiseLipRegularWith ht⟩

/-- Fixing a piecewise-continuous opponent control `g : ℝ → Y` in jointly regular functions
`f₀(t, x, u, y)` and `φ₀(t, x, u, y)` yields a `StandardControlProblem` satisfying
`IsPiecewiseLipRegularWith`. -/
theorem isPiecewiseLipRegular_of_fixed_opponent {E X Y : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace X] [TopologicalSpace Y] {t₀ t₁ γ : ℝ} {x₀ : E} {U : Set X}
    {S : E → ℝ} {x_star : ℝ → E} {g : ℝ → Y} {f₀ : ℝ → E → X → Y → ℝ} {φ₀ : ℝ → E → X → Y → E}
    (ht : t₀ < t₁) (hγ : 0 < γ) (hS : ContDiffAt ℝ 1 S (x_star t₁))
    (hg : IsPiecewiseContinuousOn g t₀ t₁)
    (hf₀ : ContinuousOn (fun q : ℝ × E × X × Y ↦ f₀ q.1 q.2.1 q.2.2.1 q.2.2.2)
      {q | q.1 ∈ Icc t₀ t₁ ∧ ‖q.2.1 - x_star q.1‖ < γ})
    (hφ₀ : ContinuousOn (fun q : ℝ × E × X × Y ↦ φ₀ q.1 q.2.1 q.2.2.1 q.2.2.2)
      {q | q.1 ∈ Icc t₀ t₁ ∧ ‖q.2.1 - x_star q.1‖ < γ})
    (hdiff : ∀ t ∈ Icc t₀ t₁, ∀ x : E, ‖x - x_star t‖ < γ → ∀ u : X, ∀ y : Y,
      DifferentiableAt ℝ (fun z ↦ f₀ t z u y) x ∧ DifferentiableAt ℝ (fun z ↦ φ₀ t z u y) x)
    (hfx₀ : ContinuousOn
      (fun q : ℝ × E × X × Y ↦ fderiv ℝ (fun z ↦ f₀ q.1 z q.2.2.1 q.2.2.2) q.2.1)
      {q | q.1 ∈ Icc t₀ t₁ ∧ ‖q.2.1 - x_star q.1‖ < γ})
    (hφx₀ : ContinuousOn
      (fun q : ℝ × E × X × Y ↦ fderiv ℝ (fun z ↦ φ₀ q.1 z q.2.2.1 q.2.2.2) q.2.1)
      {q | q.1 ∈ Icc t₀ t₁ ∧ ‖q.2.1 - x_star q.1‖ < γ}) :
    (StandardControlProblem.mk t₀ t₁ x₀ U (fun t x u ↦ f₀ t x u (g t))
      (fun t x u ↦ φ₀ t x u (g t)) S).IsPiecewiseLipRegularWith x_star γ := by
  obtain ⟨N, s, g_p, hs_mono, hs0, hslast, hg_cont, hg_eq, hgb⟩ :=
    hg.exists_continuousExtension_pieces ht
  have hsub : ∀ i : Fin (N + 1), Icc (s i.castSucc) (s i.succ) ⊆ Icc t₀ t₁ := fun i t ht' ↦
    ⟨hs0 ▸ (hs_mono.monotone (Fin.zero_le _) |>.trans ht'.1),
      ht'.2.trans (hslast ▸ hs_mono.monotone (Fin.le_last _))⟩
  refine ⟨hγ, hS, N, s, (fun i t x u ↦ f₀ t x u (g_p i t)),
    (fun i t x u ↦ φ₀ t x u (g_p i t)), hs_mono, hs0, hslast, fun i ↦ ?_,
    fun i t ht' x _ u ↦ by simp [hg_eq i ht'], fun x _ u ↦ by simp [hgb]⟩
  let D_i : Set (ℝ × E × X) :=
    {q | q.1 ∈ Icc (s i.castSucc) (s i.succ) ∧ ‖q.2.1 - x_star q.1‖ < γ}
  have hmap : ContinuousOn (fun q : ℝ × E × X ↦ (q.1, q.2.1, q.2.2, g_p i q.1)) D_i :=
    continuous_fst.continuousOn.prodMk (continuous_snd.fst.continuousOn.prodMk
      (continuous_snd.snd.continuousOn.prodMk
        ((hg_cont i).comp continuous_fst.continuousOn fun _ hq ↦ hq.1)))
  have hmaps : MapsTo (fun q : ℝ × E × X ↦ (q.1, q.2.1, q.2.2, g_p i q.1)) D_i
      {r : ℝ × E × X × Y | r.1 ∈ Icc t₀ t₁ ∧ ‖r.2.1 - x_star r.1‖ < γ} :=
    fun _ hq ↦ ⟨hsub i hq.1, hq.2⟩
  exact ⟨hf₀.comp hmap hmaps, hφ₀.comp hmap hmaps,
    fun t ht' x hx u ↦ hdiff t (hsub i ht') x hx u (g_p i t),
    hfx₀.comp hmap hmaps, hφx₀.comp hmap hmaps⟩

/-! ### Internal Lifting Helpers for `IsPiecewiseLipRegularWith` -/

/-- Pointwise product of two piecewise-continuous functions on `[a, b]`. -/
theorem IsPiecewiseContinuousOn.prodMk {Y₁ Y₂ : Type*} [TopologicalSpace Y₁]
    [TopologicalSpace Y₂] {f₁ : ℝ → Y₁} {f₂ : ℝ → Y₂} {a b : ℝ}
    (h₁ : IsPiecewiseContinuousOn f₁ a b) (h₂ : IsPiecewiseContinuousOn f₂ a b) :
    IsPiecewiseContinuousOn (fun t ↦ (f₁ t, f₂ t)) a b := by
  classical
  obtain ⟨S₁, hS₁, hc₁, hj₁⟩ := h₁; obtain ⟨S₂, hS₂, hc₂, hj₂⟩ := h₂
  refine ⟨S₁ ∪ S₂, fun r hr ↦ (Finset.mem_union.mp hr).elim (hS₁ ·) (hS₂ ·), fun t ht ↦
    (hc₁ t ⟨ht.1, fun h ↦ ht.2 (Finset.mem_coe.mpr (Finset.mem_union_left _ h))⟩).prodMk
      (hc₂ t ⟨ht.1, fun h ↦ ht.2 (Finset.mem_coe.mpr (Finset.mem_union_right _ h))⟩),
    fun r hr ↦ ?_⟩
  have hr_oo : r ∈ Ioo a b := (Finset.mem_union.mp hr).elim (hS₁ ·) (hS₂ ·)
  have h1 : ContinuousWithinAt f₁ (Ici r) r ∧ ∃ l₁, Tendsto f₁ (𝓝[<] r) (𝓝 l₁) :=
    if hr₁ : r ∈ S₁ then hj₁ r hr₁ else
      let hc := (hc₁ r ⟨Ioo_subset_Icc_self hr_oo, hr₁⟩).continuousAt
        (Icc_mem_nhds hr_oo.1 hr_oo.2)
      ⟨hc.continuousWithinAt, f₁ r, hc.tendsto.mono_left nhdsWithin_le_nhds⟩
  have h2 : ContinuousWithinAt f₂ (Ici r) r ∧ ∃ l₂, Tendsto f₂ (𝓝[<] r) (𝓝 l₂) :=
    if hr₂ : r ∈ S₂ then hj₂ r hr₂ else
      let hc := (hc₂ r ⟨Ioo_subset_Icc_self hr_oo, hr₂⟩).continuousAt
        (Icc_mem_nhds hr_oo.1 hr_oo.2)
      ⟨hc.continuousWithinAt, f₂ r, hc.tendsto.mono_left nhdsWithin_le_nhds⟩
  exact ⟨h1.1.prodMk h2.1, (h1.2.choose, h2.2.choose),
    h1.2.choose_spec.prodMk_nhds h2.2.choose_spec⟩

private noncomputable def pieceIdx : ∀ {N : ℕ}, (Fin (N + 2) → ℝ) → ℝ → Fin (N + 1)
  | 0, _, _ => 0
  | _ + 1, s, t => if t < s 1 then 0 else (pieceIdx (fun j ↦ s j.succ) t).succ

private lemma pieceIdx_mem {N : ℕ} {s : Fin (N + 2) → ℝ} (hs : StrictMono s) {t : ℝ}
    (ht : t ∈ Icc (s 0) (s (Fin.last (N + 1)))) :
    t ∈ Ico (s (pieceIdx s t).castSucc) (s (pieceIdx s t).succ) ∨
      (pieceIdx s t = Fin.last N ∧ t = s (Fin.last (N + 1))) := by
  induction N with
  | zero =>
    rcases ht.2.eq_or_lt with h | h
    · exact Or.inr ⟨rfl, h⟩
    · exact Or.inl ⟨ht.1, h⟩
  | succ M ih =>
    by_cases hlt : t < s 1
    · simp only [pieceIdx, ite_eq_left_iff.mpr fun h ↦ (h hlt).elim]; exact Or.inl ⟨ht.1, hlt⟩
    · simp only [pieceIdx, ite_eq_right_iff.mpr fun h ↦ (hlt h).elim]
      rcases ih (fun a b hab ↦ hs (Fin.succ_lt_succ_iff.mpr hab))
        ⟨le_of_not_gt hlt, by simpa [Fin.succ_last] using ht.2⟩ with h1 | ⟨h2, h3⟩
      · exact Or.inl h1
      · exact Or.inr ⟨by rw [h2]; rfl, by simpa [Fin.succ_last] using h3⟩

private lemma isPiecewiseContinuousOn_pieceIdx {N : ℕ} {s : Fin (N + 2) → ℝ} {a b : ℝ}
    (hs : StrictMono s) (hs0 : s 0 = a) (hslast : s (Fin.last (N + 1)) = b) :
    IsPiecewiseContinuousOn (pieceIdx s) a b := by
  induction N generalizing a b with
  | zero => exact isPiecewiseContinuousOn_of_continuousOn continuousOn_const
  | succ M ih =>
    have h1 : s 1 ∈ Ioo a b :=
      ⟨hs0 ▸ hs (Fin.lt_def.mpr (by simp)), hslast ▸ hs (Fin.lt_def.mpr (by simp))⟩
    exact (IsPiecewiseContinuousOn.piecewise_lt_split
      (isPiecewiseContinuousOn_of_continuousOn (f := fun _ ↦ (0 : Fin (M + 2))) continuousOn_const)
      ((ih (fun x y hxy ↦ hs (Fin.succ_lt_succ_iff.mpr hxy)) rfl
        (by simpa [Fin.succ_last] using hslast)).comp_continuous
        (continuous_of_discreteTopology (f := Fin.succ))) h1).congr fun _ _ ↦ rfl

/-- Composition of a function `G` continuous on a `γ`-tube around `x_*` with a continuous curve
`x` inside the tube and a piecewise-continuous function `w` on `[a, b]`. -/
theorem isPiecewiseContinuousOn_comp_strip {E W Z : Type*} [NormedAddCommGroup E]
    [TopologicalSpace W] [TopologicalSpace Z] {G : ℝ × E × W → Z} {x x_star : ℝ → E}
    {w : ℝ → W} {a b γ : ℝ} (_hab : a ≤ b)
    (hG : ContinuousOn G {q | q.1 ∈ Icc a b ∧ ‖q.2.1 - x_star q.1‖ < γ})
    (hx : ContinuousOn x (Icc a b)) (hx_mem : ∀ t ∈ Icc a b, ‖x t - x_star t‖ < γ)
    (hw : IsPiecewiseContinuousOn w a b) :
    IsPiecewiseContinuousOn (fun t ↦ G (t, x t, w t)) a b := by
  obtain ⟨S, hS, hw_cont, hw_jump⟩ := hw
  refine ⟨S, hS, fun t ht ↦ ContinuousWithinAt.comp (g := G) (f := fun u ↦ (u, x u, w u))
    (hG _ ⟨ht.1, hx_mem t ht.1⟩)
    (continuousWithinAt_id.prodMk ((hx t ht.1).prodMk (hw_cont t ht)))
    (fun u hu ↦ ⟨hu, hx_mem u hu⟩), fun r hr ↦ ?_⟩
  have hr_oo : r ∈ Ioo a b := hS hr
  have hr_cc : r ∈ Icc a b := Ioo_subset_Icc_self hr_oo
  obtain ⟨hw_R, l, hw_L⟩ := hw_jump r hr
  have hx_at : ContinuousAt x r := (hx r hr_cc).continuousAt (Icc_mem_nhds hr_oo.1 hr_oo.2)
  have hR : ContinuousWithinAt (fun t ↦ G (t, x t, w t)) (Ici r) r :=
    (hG _ ⟨hr_cc, hx_mem r hr_cc⟩).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (continuousWithinAt_id.prodMk (hx_at.continuousWithinAt.prodMk hw_R)) (by
          filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hr_oo.2), self_mem_nhdsWithin]
            with u hu1 hu2
          exact ⟨⟨hr_oo.1.le.trans hu2, hu1.le⟩, hx_mem u ⟨hr_oo.1.le.trans hu2, hu1.le⟩⟩))
  refine ⟨hR, G (r, x r, l), (hG _ ⟨hr_cc, hx_mem r hr_cc⟩).tendsto.comp
    (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      ((tendsto_id.mono_left nhdsWithin_le_nhds).prodMk_nhds
        ((hx_at.tendsto.mono_left nhdsWithin_le_nhds).prodMk_nhds hw_L)) ?_)⟩
  filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hr_oo.1), self_mem_nhdsWithin] with u hu1 hu2
  exact ⟨⟨hu1.le, hu2.le.trans hr_oo.2.le⟩, hx_mem u ⟨hu1.le, hu2.le.trans hr_oo.2.le⟩⟩

private lemma continuousOn_discrete_prod {E X Z : Type*} [NormedAddCommGroup E]
    [TopologicalSpace X] [TopologicalSpace Z] {N : ℕ}
    {G : Fin (N + 1) → ℝ → E → X → Z} {x_star : ℝ → E} {a b γ : ℝ}
    (hG : ∀ i : Fin (N + 1), ContinuousOn (fun q : ℝ × E × X ↦ G i q.1 q.2.1 q.2.2)
      {q | q.1 ∈ Icc a b ∧ ‖q.2.1 - x_star q.1‖ < γ}) :
    ContinuousOn (fun q : ℝ × E × (Fin (N + 1) × X) ↦ G q.2.2.1 q.1 q.2.1 q.2.2.2)
      {q | q.1 ∈ Icc a b ∧ ‖q.2.1 - x_star q.1‖ < γ} := fun q₀ hq₀ ↦ by
  let i₀ := q₀.2.2.1
  have hslice : ContinuousWithinAt
      (fun q : ℝ × E × (Fin (N + 1) × X) ↦ G i₀ q.1 q.2.1 q.2.2.2)
      {q | q.1 ∈ Icc a b ∧ ‖q.2.1 - x_star q.1‖ < γ} q₀ :=
    ContinuousWithinAt.comp (g := fun p : ℝ × E × X ↦ G i₀ p.1 p.2.1 p.2.2)
      (f := fun q : ℝ × E × (Fin (N + 1) × X) ↦ (q.1, q.2.1, q.2.2.2)) (hG i₀ _ hq₀)
      (continuous_fst.continuousWithinAt.prodMk
        (continuous_snd.fst.continuousWithinAt.prodMk continuous_snd.snd.snd.continuousWithinAt))
      fun _ hq ↦ hq
  refine hslice.congr_of_eventuallyEq ?_ rfl
  filter_upwards [nhdsWithin_le_nhds
    (((isOpen_discrete ({i₀} : Set (Fin (N + 1)))).preimage continuous_snd.snd.fst).mem_nhds rfl)]
    with q hq
  rw [show q.2.2.1 = i₀ from hq]

/-- Lifts piecewise-Lipschitz strip data (`IsPiecewiseLipRegularWith`) to globally continuous
piecewise-indexed functions `f_g`, `φ_g`, `fx_g`, `φx_g` on the `γ`-tube around `x_*`, together
with a piecewise-continuous piece selector `idx`. -/
lemma exists_lifted_piecewiseLip {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace X] {P : StandardControlProblem E X} {x_star : ℝ → E} {γ : ℝ}
    (_ht : P.t₀ < P.t₁) (hx_star : ContinuousOn x_star (Icc P.t₀ P.t₁))
    (hreg : P.IsPiecewiseLipRegularWith x_star γ) :
    ∃ (N : ℕ) (idx : ℝ → Fin (N + 1))
      (f_g : ℝ → E → Fin (N + 1) × X → ℝ) (φ_g : ℝ → E → Fin (N + 1) × X → E)
      (fx_g : ℝ → E → Fin (N + 1) × X → (E →L[ℝ] ℝ))
      (φx_g : ℝ → E → Fin (N + 1) × X → (E →L[ℝ] E)),
      IsPiecewiseContinuousOn idx P.t₀ P.t₁ ∧
      ContinuousOn (fun q : ℝ × E × (Fin (N + 1) × X) ↦ f_g q.1 q.2.1 q.2.2)
        {q | q.1 ∈ Icc P.t₀ P.t₁ ∧ ‖q.2.1 - x_star q.1‖ < γ} ∧
      ContinuousOn (fun q : ℝ × E × (Fin (N + 1) × X) ↦ φ_g q.1 q.2.1 q.2.2)
        {q | q.1 ∈ Icc P.t₀ P.t₁ ∧ ‖q.2.1 - x_star q.1‖ < γ} ∧
      ContinuousOn (fun q : ℝ × E × (Fin (N + 1) × X) ↦ fx_g q.1 q.2.1 q.2.2)
        {q | q.1 ∈ Icc P.t₀ P.t₁ ∧ ‖q.2.1 - x_star q.1‖ < γ} ∧
      ContinuousOn (fun q : ℝ × E × (Fin (N + 1) × X) ↦ φx_g q.1 q.2.1 q.2.2)
        {q | q.1 ∈ Icc P.t₀ P.t₁ ∧ ‖q.2.1 - x_star q.1‖ < γ} ∧
      (∀ t ∈ Icc P.t₀ P.t₁, ∀ x : E, ‖x - x_star t‖ < γ → ∀ w : Fin (N + 1) × X,
        HasFDerivAt (fun y ↦ f_g t y w) (fx_g t x w) x ∧
        HasFDerivAt (fun y ↦ φ_g t y w) (φx_g t x w) x) ∧
      (∀ t ∈ Icc P.t₀ P.t₁, ∀ x : E, ‖x - x_star t‖ < γ → ∀ u : X,
        f_g t x (idx t, u) = P.f t x u ∧ φ_g t x (idx t, u) = P.φ t x u ∧
        DifferentiableAt ℝ (fun y ↦ P.f t y u) x ∧ DifferentiableAt ℝ (fun y ↦ P.φ t y u) x ∧
        fx_g t x (idx t, u) = fderiv ℝ (fun y ↦ P.f t y u) x ∧
        φx_g t x (idx t, u) = fderiv ℝ (fun y ↦ P.φ t y u) x) := by
  obtain ⟨hγ, _, N, s, f_p, φ_p, hs_mono, hs0, hslast, hpieces, h_Ico, h_last⟩ := hreg
  let idx := pieceIdx s
  let clamp : Fin (N + 1) → ℝ → ℝ := fun i t ↦ max (s i.castSucc) (min (s i.succ) t)
  let shift : Fin (N + 1) → ℝ → E → E := fun i t x ↦ x - x_star t + x_star (clamp i t)
  have hclamp_mem (i : Fin (N + 1)) (t : ℝ) : clamp i t ∈ Icc (s i.castSucc) (s i.succ) :=
    ⟨le_max_left _ _, max_le (hs_mono Fin.castSucc_lt_succ).le (min_le_left _ _)⟩
  have hclamp_sub (i : Fin (N + 1)) (t : ℝ) : clamp i t ∈ Icc P.t₀ P.t₁ :=
    ⟨hs0 ▸ (hs_mono.monotone (Fin.zero_le _) |>.trans (hclamp_mem i t).1),
      (hclamp_mem i t).2.trans (hslast ▸ hs_mono.monotone (Fin.le_last _))⟩
  have hclamp_eq (i : Fin (N + 1)) {t : ℝ} (ht' : t ∈ Icc (s i.castSucc) (s i.succ)) :
      clamp i t = t := by simp [clamp, min_eq_right ht'.2, max_eq_right ht'.1]
  have hshift_sub (i) (t) (x) : shift i t x - x_star (clamp i t) = x - x_star t := by
    dsimp [shift]; abel
  have hshift_eq (i) {t} (ht' : t ∈ Icc (s i.castSucc) (s i.succ)) (x : E) : shift i t x = x := by
    dsimp [shift]; rw [hclamp_eq i ht']; abel
  let D_x : Set (ℝ × E × X) := {q | q.1 ∈ Icc P.t₀ P.t₁ ∧ ‖q.2.1 - x_star q.1‖ < γ}
  have hmap_i (i : Fin (N + 1)) :
      ContinuousOn (fun q : ℝ × E × X ↦ (clamp i q.1, shift i q.1 q.2.1, q.2.2)) D_x := by
    have hc : Continuous (clamp i) := continuous_const.max (continuous_const.min continuous_id)
    exact (hc.comp continuous_fst).continuousOn.prodMk
      (((continuous_snd.fst.continuousOn.sub
          (hx_star.comp (continuous_fst.continuousOn (s := D_x)) fun _ hq ↦ hq.1)).add
        (hx_star.comp ((hc.comp continuous_fst).continuousOn (s := D_x))
          fun q _ ↦ hclamp_sub i q.1)).prodMk continuous_snd.snd.continuousOn)
  have hmaps_i (i : Fin (N + 1)) :
      MapsTo (fun q : ℝ × E × X ↦ (clamp i q.1, shift i q.1 q.2.1, q.2.2)) D_x
        {q | q.1 ∈ Icc (s i.castSucc) (s i.succ) ∧ ‖q.2.1 - x_star q.1‖ < γ} :=
    fun _ hq ↦ ⟨hclamp_mem i _, by rw [hshift_sub]; exact hq.2⟩
  let f_g : ℝ → E → Fin (N + 1) × X → ℝ := fun t x w ↦ f_p w.1 (clamp w.1 t) (shift w.1 t x) w.2
  let φ_g : ℝ → E → Fin (N + 1) × X → E := fun t x w ↦ φ_p w.1 (clamp w.1 t) (shift w.1 t x) w.2
  let fx_g : ℝ → E → Fin (N + 1) × X → (E →L[ℝ] ℝ) :=
    fun t x w ↦ fderiv ℝ (fun y ↦ f_p w.1 (clamp w.1 t) y w.2) (shift w.1 t x)
  let φx_g : ℝ → E → Fin (N + 1) × X → (E →L[ℝ] E) :=
    fun t x w ↦ fderiv ℝ (fun y ↦ φ_p w.1 (clamp w.1 t) y w.2) (shift w.1 t x)
  have hderiv_g (t) (_ : t ∈ Icc P.t₀ P.t₁) (x : E) (hx : ‖x - x_star t‖ < γ)
      (w : Fin (N + 1) × X) :
      HasFDerivAt (fun y ↦ f_g t y w) (fx_g t x w) x ∧
      HasFDerivAt (fun y ↦ φ_g t y w) (φx_g t x w) x := by
    have hsh : HasFDerivAt (shift w.1 t) (ContinuousLinearMap.id ℝ E) x := by
      simpa [shift, sub_add_eq_add_sub, add_sub_assoc] using
        (hasFDerivAt_id x).add_const (-x_star t + x_star (clamp w.1 t))
    obtain ⟨hdf, hdφ⟩ :=
      (hpieces w.1).2.2.1 (clamp w.1 t) (hclamp_mem w.1 t) _ (by rwa [hshift_sub]) w.2
    exact ⟨by change HasFDerivAt ((fun y ↦ f_p w.1 (clamp w.1 t) y w.2) ∘ shift w.1 t) _ x
              simpa only [fx_g, ContinuousLinearMap.comp_id] using hdf.hasFDerivAt.comp x hsh,
      by change HasFDerivAt ((fun y ↦ φ_p w.1 (clamp w.1 t) y w.2) ∘ shift w.1 t) _ x
         simpa only [φx_g, ContinuousLinearMap.comp_id] using hdφ.hasFDerivAt.comp x hsh⟩
  have hag (t) (ht_mem : t ∈ Icc P.t₀ P.t₁) (x : E) (hx : ‖x - x_star t‖ < γ) (u : X) :
      f_g t x (idx t, u) = P.f t x u ∧ φ_g t x (idx t, u) = P.φ t x u := by
    dsimp only [f_g, φ_g, idx]
    rcases pieceIdx_mem hs_mono ⟨hs0.symm ▸ ht_mem.1, hslast.symm ▸ ht_mem.2⟩ with hi | ⟨heq, htb⟩
    · rw [hclamp_eq _ (Ico_subset_Icc_self hi), hshift_eq _ (Ico_subset_Icc_self hi)]
      exact h_Ico _ t hi x hx u
    · rw [heq, htb, hslast]
      have hm : P.t₁ ∈ Icc (s (Fin.last N).castSucc) (s (Fin.last N).succ) := by
        simpa [Fin.succ_last, hslast] using
          (right_mem_Icc.mpr (hs_mono (Fin.castSucc_lt_succ (i := Fin.last N))).le)
      have hx' : ‖x - x_star P.t₁‖ < γ := by simpa [htb, hslast] using hx
      rw [hclamp_eq _ hm, hshift_eq _ hm]
      exact h_last x hx' u
  refine ⟨N, idx, f_g, φ_g, fx_g, φx_g, isPiecewiseContinuousOn_pieceIdx hs_mono hs0 hslast,
    continuousOn_discrete_prod (G := fun i t x u ↦ f_p i (clamp i t) (shift i t x) u) (fun i ↦
      (hpieces i).1.comp (hmap_i i) (hmaps_i i)),
    continuousOn_discrete_prod (G := fun i t x u ↦ φ_p i (clamp i t) (shift i t x) u) (fun i ↦
      (hpieces i).2.1.comp (hmap_i i) (hmaps_i i)),
    continuousOn_discrete_prod (G := fun i t x u ↦ fx_g t x (i, u)) (fun i ↦
      (hpieces i).2.2.2.1.comp (hmap_i i) (hmaps_i i)),
    continuousOn_discrete_prod (G := fun i t x u ↦ φx_g t x (i, u)) (fun i ↦
      (hpieces i).2.2.2.2.comp (hmap_i i) (hmaps_i i)),
    hderiv_g, fun t ht_mem x hx u ↦ ?_⟩
  obtain ⟨hf_eq, hφ_eq⟩ := hag t ht_mem x hx u
  obtain ⟨hf_fd, hφ_fd⟩ := hderiv_g t ht_mem x hx (idx t, u)
  have hball : Metric.ball (x_star t) γ ∈ 𝓝 x :=
    Metric.isOpen_ball.mem_nhds (Metric.mem_ball.mpr (by rwa [dist_eq_norm]))
  have hf_fd' : HasFDerivAt (fun y ↦ P.f t y u) (fx_g t x (idx t, u)) x :=
    hf_fd.congr_of_eventuallyEq (by filter_upwards [hball] with y hy; exact
      (hag t ht_mem y (by simpa [Metric.mem_ball, dist_eq_norm] using hy) u).1.symm)
  have hφ_fd' : HasFDerivAt (fun y ↦ P.φ t y u) (φx_g t x (idx t, u)) x :=
    hφ_fd.congr_of_eventuallyEq (by filter_upwards [hball] with y hy; exact
      (hag t ht_mem y (by simpa [Metric.mem_ball, dist_eq_norm] using hy) u).2.symm)
  exact ⟨hf_eq, hφ_eq, hf_fd'.differentiableAt, hφ_fd'.differentiableAt,
    hf_fd'.fderiv.symm, hφ_fd'.fderiv.symm⟩

/-- Under `IsPiecewiseLipRegularWith`, composing `f`, `φ`, and their state Fréchet derivatives
with a continuous curve `x` inside the `γ`-tube around `x_*` and a piecewise-continuous control `u`
produces piecewise-continuous functions on `[P.t₀, P.t₁]`. -/
lemma piecewiseLip_comp_pc {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace X] {P : StandardControlProblem E X} {x x_star : ℝ → E} {u : ℝ → X} {γ : ℝ}
    (ht : P.t₀ < P.t₁) (hx_star : ContinuousOn x_star (Icc P.t₀ P.t₁))
    (hreg : P.IsPiecewiseLipRegularWith x_star γ)
    (hx : ContinuousOn x (Icc P.t₀ P.t₁)) (hx_mem : ∀ t ∈ Icc P.t₀ P.t₁, ‖x t - x_star t‖ < γ)
    (hu : IsPiecewiseContinuousOn u P.t₀ P.t₁) :
    IsPiecewiseContinuousOn (fun t ↦ P.f t (x t) (u t)) P.t₀ P.t₁ ∧
    IsPiecewiseContinuousOn (fun t ↦ P.φ t (x t) (u t)) P.t₀ P.t₁ ∧
    IsPiecewiseContinuousOn (fun t ↦ fderiv ℝ (fun y ↦ P.f t y (u t)) (x t)) P.t₀ P.t₁ ∧
    IsPiecewiseContinuousOn (fun t ↦ fderiv ℝ (fun y ↦ P.φ t y (u t)) (x t)) P.t₀ P.t₁ := by
  obtain ⟨N, idx, f_g, φ_g, fx_g, φx_g, hidx, hfg, hφg, hfxg, hφxg, _, hag⟩ :=
    exists_lifted_piecewiseLip ht hx_star hreg
  have hw := hidx.prodMk hu
  exact ⟨(isPiecewiseContinuousOn_comp_strip ht.le hfg hx hx_mem hw).congr
      (fun t ht' ↦ (hag t ht' (x t) (hx_mem t ht') (u t)).1.symm),
    (isPiecewiseContinuousOn_comp_strip ht.le hφg hx hx_mem hw).congr
      (fun t ht' ↦ (hag t ht' (x t) (hx_mem t ht') (u t)).2.1.symm),
    (isPiecewiseContinuousOn_comp_strip ht.le hfxg hx hx_mem hw).congr
      (fun t ht' ↦ (hag t ht' (x t) (hx_mem t ht') (u t)).2.2.2.2.1.symm),
    (isPiecewiseContinuousOn_comp_strip ht.le hφxg hx hx_mem hw).congr
      (fun t ht' ↦ (hag t ht' (x t) (hx_mem t ht') (u t)).2.2.2.2.2.symm)⟩

end ProblemSetup

/-! ### Adjoint Equation, Needle Controls, and Shadow-Price Identity -/

section AdjointAndNeedleSetup

/-- Existence and uniqueness of the piecewise-`C¹` adjoint trajectory `p` under piecewise-in-`t`
strip regularity `IsPiecewiseLipRegular`. -/
theorem existsUnique_adjoint_piecewise {E X : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [TopologicalSpace X]
    {P : StandardControlProblem E X} {x_star : ℝ → E} {u_star : ℝ → X}
    (hadm : P.IsAdmissible x_star u_star) (hreg : P.IsPiecewiseLipRegular x_star) :
    ∃ p : ℝ → E,
      TauCeti.IsPiecewiseC1On p P.t₀ P.t₁ ∧
      p P.t₁ = -gradient P.S (x_star P.t₁) ∧
      (∀ t ∈ Icc P.t₀ P.t₁, pwDeriv p P.t₁ t =
        -gradient (fun y ↦ standardPontryagin P.φ P.f t y (u_star t) (p t)) (x_star t)) ∧
      (∃ F : Finset ℝ, (F : Set ℝ) ⊆ Ioo P.t₀ P.t₁ ∧ ∀ t ∈ Ioo P.t₀ P.t₁ \ (F : Set ℝ),
        HasDerivAt p (-gradient (fun y ↦ standardPontryagin P.φ P.f t y (u_star t) (p t))
          (x_star t)) t) ∧
      (∀ q : ℝ → E, TauCeti.IsPiecewiseC1On q P.t₀ P.t₁ →
        q P.t₁ = -gradient P.S (x_star P.t₁) →
        (∃ F : Finset ℝ, ∀ t ∈ Ioo P.t₀ P.t₁ \ (F : Set ℝ),
          HasDerivAt q (-gradient (fun y ↦ standardPontryagin P.φ P.f t y (u_star t) (q t))
            (x_star t)) t) →
        EqOn q p (Icc P.t₀ P.t₁)) := by
  obtain ⟨ht, hx_pc1, hu_pc, _, _, _⟩ := hadm
  obtain ⟨γ, hreg_γ⟩ := hreg
  have hγ : 0 < γ := hreg_γ.1
  have hx_cont : ContinuousOn x_star (Icc P.t₀ P.t₁) := uIcc_of_le ht.le ▸ hx_pc1.continuousOn
  obtain ⟨_, _, hfx_pc, hφx_pc⟩ :=
    piecewiseLip_comp_pc ht hx_cont hreg_γ hx_cont (fun _ _ ↦ by simp [hγ]) hu_pc
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hag⟩ := exists_lifted_piecewiseLip ht hx_cont hreg_γ
  let A : ℝ → E →L[ℝ] E := fun t ↦ -clmAdjoint (fderiv ℝ (fun y ↦ P.φ t y (u_star t)) (x_star t))
  let a : ℝ → E := fun t ↦ gradient (fun y ↦ P.f t y (u_star t)) (x_star t)
  have ha_eq (t) (ht_m : t ∈ Icc P.t₀ P.t₁) : a t = (InnerProductSpace.toDual ℝ E).symm
      (fderiv ℝ (fun y ↦ P.f t y (u_star t)) (x_star t)) := by
    have hdf := (hag t ht_m (x_star t) (by simp [hγ]) (u_star t)).2.2.1
    exact (InnerProductSpace.toDual ℝ E).eq_symm_apply.mpr
      ((hasGradientAt_iff_hasFDerivAt.mp hdf.hasGradientAt).unique hdf.hasFDerivAt)
  have hrhs (t) (ht_m : t ∈ Icc P.t₀ P.t₁) (q : E) :
      (-(⇑clmAdjoint ∘ fun t ↦ fderiv ℝ (fun y ↦ P.φ t y (u_star t)) (x_star t)) t) q + a t =
        -gradient (fun y ↦ standardPontryagin P.φ P.f t y (u_star t) q) (x_star t) := by
    have hd := hag t ht_m (x_star t) (by simp [hγ]) (u_star t)
    rw [gradient_standardPontryagin q hd.2.2.2.1 hd.2.2.1]
    dsimp only [a]; simp only [Function.comp_apply, neg_apply]
    abel
  obtain ⟨p, hp_pc1, hp_end, hp_pw, ⟨F, hF_sub, hF_hd⟩, hp_uniq⟩ :=
    existsUnique_isPiecewiseC1On_linearODE ht (hφx_pc.comp_continuous clmAdjoint.continuous).neg
      ((hfx_pc.comp_continuous (InnerProductSpace.toDual ℝ E).symm.continuous).congr ha_eq)
      (-gradient P.S (x_star P.t₁)) (right_mem_Icc.mpr ht.le)
  refine ⟨p, hp_pc1, hp_end,
    fun t ht_m ↦ by have h := hp_pw t ht_m; rwa [hrhs t ht_m (p t)] at h,
    ⟨F, hF_sub, fun t ht_m ↦ by
      have h := hF_hd t ht_m; rwa [hrhs t (Ioo_subset_Icc_self ht_m.1) (p t)] at h⟩,
    fun q hq_pc1 hq_end ⟨Fq, hFq⟩ ↦ hp_uniq q hq_pc1 hq_end
      ⟨Fq, fun t ht_m ↦ by
        have h := hFq t ht_m; rwa [← hrhs t (Ioo_subset_Icc_self ht_m.1) (q t)] at h⟩⟩

/-- Existence and uniqueness of the piecewise-`C¹` adjoint trajectory `p` under `IsLipRegular`. -/
theorem existsUnique_adjoint {E X : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [TopologicalSpace X]
    {P : StandardControlProblem E X} {x_star : ℝ → E} {u_star : ℝ → X}
    (hadm : P.IsAdmissible x_star u_star) (hreg : P.IsLipRegular x_star) :
    ∃ p : ℝ → E,
      TauCeti.IsPiecewiseC1On p P.t₀ P.t₁ ∧
      p P.t₁ = -gradient P.S (x_star P.t₁) ∧
      (∀ t ∈ Icc P.t₀ P.t₁, pwDeriv p P.t₁ t =
        -gradient (fun y ↦ standardPontryagin P.φ P.f t y (u_star t) (p t)) (x_star t)) ∧
      (∃ F : Finset ℝ, (F : Set ℝ) ⊆ Ioo P.t₀ P.t₁ ∧ ∀ t ∈ Ioo P.t₀ P.t₁ \ (F : Set ℝ),
        HasDerivAt p (-gradient (fun y ↦ standardPontryagin P.φ P.f t y (u_star t) (p t))
          (x_star t)) t) ∧
      (∀ q : ℝ → E, TauCeti.IsPiecewiseC1On q P.t₀ P.t₁ →
        q P.t₁ = -gradient P.S (x_star P.t₁) →
        (∃ F : Finset ℝ, ∀ t ∈ Ioo P.t₀ P.t₁ \ (F : Set ℝ),
          HasDerivAt q (-gradient (fun y ↦ standardPontryagin P.φ P.f t y (u_star t) (q t))
            (x_star t)) t) →
        EqOn q p (Icc P.t₀ P.t₁)) :=
  existsUnique_adjoint_piecewise hadm (hreg.isPiecewiseLipRegular hadm.1)

/-- Elementary needle variation control `u_λ(t)` equal to `v` on `[τ - λ, τ)` and `u_*(t)`
outside `[τ - λ, τ)`. -/
noncomputable def needleControl {X : Type*} (u_star : ℝ → X) (τ : ℝ) (v : X) (lam t : ℝ) : X :=
  if t ∈ Ico (τ - lam) τ then v else u_star t

/-- Definitional unfolding of `needleControl`. -/
lemma needleControl_def {X : Type*} (u_star : ℝ → X) (τ : ℝ) (v : X) (lam : ℝ) :
    needleControl u_star τ v lam = fun t ↦ if t ∈ Ico (τ - lam) τ then v else u_star t := by rfl

/-- Evaluation of `needleControl` inside `[τ - λ, τ)`. -/
@[simp, grind =] lemma needleControl_of_mem {X : Type*} (u_star : ℝ → X) (τ : ℝ) (v : X)
    (lam t : ℝ) (ht : t ∈ Ico (τ - lam) τ) : needleControl u_star τ v lam t = v :=
  ite_eq_left_iff.mpr fun h ↦ (h ht).elim

/-- Evaluation of `needleControl` outside `[τ - λ, τ)`. -/
@[simp, grind =] lemma needleControl_of_notMem {X : Type*} (u_star : ℝ → X) (τ : ℝ) (v : X)
    (lam t : ℝ) (ht : t ∉ Ico (τ - lam) τ) : needleControl u_star τ v lam t = u_star t :=
  ite_eq_right_iff.mpr fun h ↦ (ht h).elim

/-- Piecewise continuity of `needleControl u_* τ v λ` on `[a, b]` when `a < τ - λ < τ < b`. -/
theorem isPiecewiseContinuousOn_needleControl {X : Type*} [TopologicalSpace X]
    {u_star : ℝ → X} {a b τ lam : ℝ} (v : X) (hu : IsPiecewiseContinuousOn u_star a b)
    (hlam : 0 < lam) (hlo : a < τ - lam) (hhi : τ < b) :
    IsPiecewiseContinuousOn (needleControl u_star τ v lam) a b := by
  have h1 := hu.piecewise_lt (isPiecewiseContinuousOn_of_continuousOn
    (f := fun _ ↦ v) continuousOn_const) ⟨hlo, by linarith⟩
  refine (h1.piecewise_lt hu ⟨by linarith, hhi⟩).congr fun t _ ↦ ?_
  by_cases hlt1 : t < τ - lam
  · simp [needleControl, mem_Ico, hlt1, show t < τ by linarith, not_le.mpr hlt1]
  · by_cases hlt2 : t < τ
    · simp [needleControl, mem_Ico, hlt1, hlt2, le_of_not_gt hlt1]
    · simp [needleControl, mem_Ico, hlt2]

/-- `needleControl` maps `[a, b]` into `U` whenever `u_*` maps `[a, b]` into `U` and `v ∈ U`. -/
theorem mapsTo_needleControl {X : Type*} {u_star : ℝ → X} {U : Set X} {a b : ℝ} (τ : ℝ)
    {v : X} (lam : ℝ) (hu : MapsTo u_star (Icc a b) U) (hv : v ∈ U) :
    MapsTo (needleControl u_star τ v lam) (Icc a b) U := fun t ht ↦ by
  dsimp only [needleControl]; split_ifs; exacts [hv, hu ht]

/-- **Shadow-price / opportunity-cost identity**: for any piecewise-`C¹` adjoint solution `p` and
any piecewise-`C¹` solution `y` of the linearized state equation on `[τ, t₁]`,
`⟪p τ, y τ⟫_ℝ = -⟪∇S(x_*(t₁)), y(t₁)⟫_ℝ - ∫_τ^{t₁} ⟪∇_x f(t, x_*(t), u_*(t)), y(t)⟫_ℝ dt`. -/
theorem shadow_price_opportunity_cost {E X : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [TopologicalSpace X]
    {P : StandardControlProblem E X} {x_star p y : ℝ → E} {u_star : ℝ → X} {τ : ℝ}
    (hadm : P.IsAdmissible x_star u_star) (hreg : P.IsPiecewiseLipRegular x_star)
    (hτ : τ ∈ Icc P.t₀ P.t₁) (hp : TauCeti.IsPiecewiseC1On p P.t₀ P.t₁)
    (hp_end : p P.t₁ = -gradient P.S (x_star P.t₁))
    (hp_ode : ∀ t ∈ Icc P.t₀ P.t₁, pwDeriv p P.t₁ t =
      -gradient (fun z ↦ standardPontryagin P.φ P.f t z (u_star t) (p t)) (x_star t))
    (hy : TauCeti.IsPiecewiseC1On y τ P.t₁)
    (hy_ode : ∀ t ∈ Icc τ P.t₁,
      pwDeriv y P.t₁ t = fderiv ℝ (fun z ↦ P.φ t z (u_star t)) (x_star t) (y t)) :
    ⟪p τ, y τ⟫_ℝ = -⟪gradient P.S (x_star P.t₁), y P.t₁⟫_ℝ -
      ∫ t in τ..P.t₁, ⟪gradient (fun z ↦ P.f t z (u_star t)) (x_star t), y t⟫_ℝ := by
  obtain ⟨ht, hx_pc1, _, _, _, _⟩ := hadm
  obtain ⟨γ, hreg_γ⟩ := hreg
  have hx_cont : ContinuousOn x_star (Icc P.t₀ P.t₁) := uIcc_of_le ht.le ▸ hx_pc1.continuousOn
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hag⟩ := exists_lifted_piecewiseLip ht hx_cont hreg_γ
  have hp_sub : TauCeti.IsPiecewiseC1On p τ P.t₁ :=
    hp.mono (by rw [uIcc_of_le hτ.2, uIcc_of_le ht.le]; exact Icc_subset_Icc_left hτ.1)
  have hibp := intervalIntegral_inner_pwDeriv_eq_sub hp_sub hy hτ.2
  have hcongr : ∫ t in τ..P.t₁, (⟪pwDeriv p P.t₁ t, y t⟫_ℝ + ⟪p t, pwDeriv y P.t₁ t⟫_ℝ) =
      ∫ t in τ..P.t₁, ⟪gradient (fun z ↦ P.f t z (u_star t)) (x_star t), y t⟫_ℝ := by
    refine intervalIntegral.integral_congr fun t ht_u ↦ ?_
    have ht_sub : t ∈ Icc τ P.t₁ := by rwa [uIcc_of_le hτ.2] at ht_u
    have ht_all : t ∈ Icc P.t₀ P.t₁ := ⟨hτ.1.trans ht_sub.1, ht_sub.2⟩
    have hd := hag t ht_all (x_star t) (by simp [hreg_γ.1]) (u_star t)
    rw [hp_ode t ht_all, hy_ode t ht_sub, gradient_standardPontryagin (p t) hd.2.2.2.1 hd.2.2.1,
      neg_sub, inner_sub_left, inner_clmAdjoint_left]; ring
  rw [hcongr, hp_end, inner_neg_left] at hibp; linarith

end AdjointAndNeedleSetup

end Papers.arxiv_2503_07134
