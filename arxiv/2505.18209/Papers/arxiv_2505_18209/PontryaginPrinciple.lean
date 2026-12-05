module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Isabella Kemajou-Brown, Romario Gildas Foko
   Tiomela, Olawale Nasiru Lawal, Samson Adekola Alagbe, Serges Love Teutu Talla, "Optimal
   Control of Covid-19 Interventions in Public Health Management", arXiv:2505.18209,
   https://arxiv.org/abs/2505.18209v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Control.BoxControl
public import PaperLib.Optimization.Control.MaximumPrinciple.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Papers.arxiv_2505_18209.ControlSystems

import PaperLib.Analysis.ODE.Caratheodory
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.ContDiff.ClosedInterval
import TauCeti.Analysis.Normed.Module.Ball.Retraction

/-!
# Lagrange Functionals and Repaired Non-Autonomous Bolza Pontryagin Maximum Principle

Formalizes Lagrange and Bolza objective functionals, piecewise-`C¹` / piecewise-continuous Bolza
admissibility (`IsBolzaPCAdmissible`), and repaired non-autonomous `C¹` formulations of the
Pontryagin Maximum Principle for minimization and maximization from the preliminaries of
Kemajou-Brown et al. (`arXiv:2505.18209v1`), proved under standard Lean axioms.

## Main declarations

- `lagrangeFunctional`, `lagrangeFunctional_def`, `lagrangeFunctional_apply`,
  `bolzaCost_eq_lagrangeFunctional_add`, `pontryaginHamiltonian_euclid_eq`.
- `fderiv_pontryaginHamiltonian_eq_zero_of_isMinOn`,
  `fderiv_pontryaginHamiltonian_eq_zero_of_isMaxOn`: interior stationarity of the Hamiltonian.
- `IsBolzaPCAdmissible`, `isBolzaPCAdmissible_def`, `isBolzaPCAdmissible_iff`.
- `repaired_pmp_bolza_min`, `repaired_pmp_bolza_max`: non-autonomous `C¹` Bolza PMP in
  `pc1Space` / `pcSpace` without global state-boundedness assumptions.
- `witness_box_interior_vs_boundary_stationarity`, `witness_repaired_pmp_bolza_min`.

## Source correspondence

- `Optimal_Control_Max.tex` (`\label{prelim}`, lines 166–224):
  Bolza Problem (`IsBolzaPCAdmissible`, lines 167–173), PMP Proposition and Remark
  (`repaired_pmp_bolza_min`, `repaired_pmp_bolza_max`, lines 175–214), and Lagrange Function
  (`lagrangeFunctional`, lines 218–224).

## Formalization Notes

- Section 2 states unconstrained `∂H/∂u = 0` for `u ∈ PC([a, b]; Ω)` without requiring
  `u*(t) ∈ interior Ω`. We construct the `PC¹([a, b])` backward adjoint `α` and prove pointwise
  Hamiltonian minimization/maximization over arbitrary `Ω` outside a finite breakpoint set,
  deducing `∂H/∂u = 0` whenever `u*(t) ∈ interior Ω`.
-/

public section

open Filter Function MeasureTheory Set
open scoped ContDiff NNReal Topology

namespace Papers.arxiv_2505_18209

section HamiltonianAndAdmissibility

/-- Lagrange objective functional `∫ t in a..b, L t (x t) (u t)` over `[a, b]`. -/
noncomputable def lagrangeFunctional {E U : Type*} (L : ℝ → E → U → ℝ) (a b : ℝ)
    (x : ℝ → E) (u : ℝ → U) : ℝ := ∫ t in a..b, L t (x t) (u t)

/-- Definitional unfolding of `lagrangeFunctional`. -/
lemma lagrangeFunctional_def {E U : Type*} (L : ℝ → E → U → ℝ) (a b : ℝ) (x : ℝ → E)
    (u : ℝ → U) : lagrangeFunctional L a b x u = ∫ t in a..b, L t (x t) (u t) := by rfl

/-- Pointwise evaluation of `lagrangeFunctional`. -/
@[simp, grind =] lemma lagrangeFunctional_apply {E U : Type*} (L : ℝ → E → U → ℝ) (a b : ℝ)
    (x : ℝ → E) (u : ℝ → U) : lagrangeFunctional L a b x u = ∫ t in a..b, L t (x t) (u t) := by rfl

/-- Relationship between `Dynamics.bolzaCost` and `lagrangeFunctional`. -/
theorem bolzaCost_eq_lagrangeFunctional_add {E U : Type*} (L : ℝ → E → U → ℝ) (φ : E → ℝ)
    (a b : ℝ) (x : ℝ → E) (u : ℝ → U) :
    Dynamics.bolzaCost L φ a b x u = lagrangeFunctional L a b x u + φ (x b) := by
  simp [Dynamics.bolzaCost_apply]

/-- Coordinate formula for `Dynamics.pontryaginHamiltonian` in `EuclideanSpace ℝ (Fin n)`. -/
theorem pontryaginHamiltonian_euclid_eq {n : ℕ} {U : Type*}
    (f : ℝ → EuclideanSpace ℝ (Fin n) → U → EuclideanSpace ℝ (Fin n))
    (g : ℝ → EuclideanSpace ℝ (Fin n) → U → ℝ) (t : ℝ) (x α : EuclideanSpace ℝ (Fin n)) (u : U) :
    Dynamics.pontryaginHamiltonian f g t x α u = g t x u + ∑ i : Fin n, α i * f t x u i := by
  simp only [Dynamics.pontryaginHamiltonian_apply, PiLp.inner_apply, RCLike.inner_apply,
    conj_trivial, mul_comm]

/-- Interior first-order stationarity (minimization): if `u₀ ∈ interior Ω` minimizes
`v ↦ pontryaginHamiltonian f g t x α v` over `Ω`, then `∂H/∂u = 0` at `u₀`. -/
theorem fderiv_pontryaginHamiltonian_eq_zero_of_isMinOn {E U : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [NormedAddCommGroup U] [NormedSpace ℝ U]
    {f : ℝ → E → U → E} {g : ℝ → E → U → ℝ} {t : ℝ} {x α : E} {Ω : Set U} {u₀ : U}
    (hu₀ : u₀ ∈ interior Ω)
    (hmin : IsMinOn (fun v ↦ Dynamics.pontryaginHamiltonian f g t x α v) Ω u₀)
    (hdiff : DifferentiableAt ℝ (fun v ↦ Dynamics.pontryaginHamiltonian f g t x α v) u₀) :
    fderiv ℝ (fun v ↦ Dynamics.pontryaginHamiltonian f g t x α v) u₀ = 0 :=
  ((hmin.isLocalMin (mem_interior_iff_mem_nhds.mp hu₀)).hasFDerivAt_eq_zero hdiff.hasFDerivAt)

/-- Interior first-order stationarity (maximization): if `u₀ ∈ interior Ω` maximizes
`v ↦ pontryaginHamiltonian f g t x α v` over `Ω`, then `∂H/∂u = 0` at `u₀`. -/
theorem fderiv_pontryaginHamiltonian_eq_zero_of_isMaxOn {E U : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [NormedAddCommGroup U] [NormedSpace ℝ U]
    {f : ℝ → E → U → E} {g : ℝ → E → U → ℝ} {t : ℝ} {x α : E} {Ω : Set U} {u₀ : U}
    (hu₀ : u₀ ∈ interior Ω)
    (hmax : IsMaxOn (fun v ↦ Dynamics.pontryaginHamiltonian f g t x α v) Ω u₀)
    (hdiff : DifferentiableAt ℝ (fun v ↦ Dynamics.pontryaginHamiltonian f g t x α v) u₀) :
    fderiv ℝ (fun v ↦ Dynamics.pontryaginHamiltonian f g t x α v) u₀ = 0 :=
  ((hmax.isLocalMax (mem_interior_iff_mem_nhds.mp hu₀)).hasFDerivAt_eq_zero hdiff.hasFDerivAt)

/-- Admissibility of a state-control pair `(x, u)` for the non-autonomous Bolza problem on `[a, b]`:
`x ∈ PC¹([a, b]; E)`, `u ∈ PC([a, b]; U)` with values in `Ω`, `x a = x₀`, and `x` satisfies the
integral state equation `x t = x₀ + ∫ s in a..t, f s (x s) (u s)` on `[a, b]`. -/
def IsBolzaPCAdmissible {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace U] (f : ℝ → E → U → E) (Ω : Set U) (a b : ℝ) (x₀ : E)
    (x : ℝ → E) (u : ℝ → U) : Prop :=
  x ∈ pc1Space E a b ∧ u ∈ pcSpace U a b ∧ (∀ t ∈ Icc a b, u t ∈ Ω) ∧
    x a = x₀ ∧ ∀ t ∈ Icc a b, x t = x₀ + ∫ s in a..t, f s (x s) (u s)

/-- Definitional unfolding of `IsBolzaPCAdmissible`. -/
lemma isBolzaPCAdmissible_def {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace U] (f : ℝ → E → U → E) (Ω : Set U) (a b : ℝ) (x₀ : E)
    (x : ℝ → E) (u : ℝ → U) :
    IsBolzaPCAdmissible f Ω a b x₀ x u = (x ∈ pc1Space E a b ∧ u ∈ pcSpace U a b ∧
      (∀ t ∈ Icc a b, u t ∈ Ω) ∧ x a = x₀ ∧
      ∀ t ∈ Icc a b, x t = x₀ + ∫ s in a..t, f s (x s) (u s)) := by rfl

/-- Unfolding equivalence for `IsBolzaPCAdmissible`. -/
@[simp, grind =] lemma isBolzaPCAdmissible_iff {E U : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace U] {f : ℝ → E → U → E} {Ω : Set U} {a b : ℝ} {x₀ : E}
    {x : ℝ → E} {u : ℝ → U} :
    IsBolzaPCAdmissible f Ω a b x₀ x u ↔ x ∈ pc1Space E a b ∧ u ∈ pcSpace U a b ∧
      (∀ t ∈ Icc a b, u t ∈ Ω) ∧ x a = x₀ ∧
      ∀ t ∈ Icc a b, x t = x₀ + ∫ s in a..t, f s (x s) (u s) := by rfl

end HamiltonianAndAdmissibility
section PrivateHelpers

private lemma exists_nonneg_bound_of_continuousOn {X Y : Type*} [TopologicalSpace X]
    [SeminormedAddCommGroup Y] {s : Set X} (hs : IsCompact s) {f : X → Y} (hf : ContinuousOn f s) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x ∈ s, ‖f x‖ ≤ M :=
  let ⟨M₀, hM₀⟩ := hs.exists_bound_of_continuousOn hf
  ⟨max M₀ 0, le_max_right _ _, fun x hx ↦ (hM₀ x hx).trans (le_max_left _ _)⟩

private lemma ii_mono_Icc {W : Type*} [NormedAddCommGroup W] {g : ℝ → W} {a b c d : ℝ}
    (h : IntervalIntegrable g volume a b) (hac : a ≤ c) (hcd : c ≤ d) (hdb : d ≤ b) :
    IntervalIntegrable g volume c d :=
  let hab := hac.trans (hcd.trans hdb)
  h.mono_set (uIcc_subset_uIcc (by rw [uIcc_of_le hab]; exact ⟨hac, hcd.trans hdb⟩)
    (by rw [uIcc_of_le hab]; exact ⟨hac.trans hcd, hdb⟩))

private lemma integral_split_three {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {g : ℝ → W} {a c d b : ℝ} (h : IntervalIntegrable g volume a b)
    (hac : a ≤ c) (hcd : c ≤ d) (hdb : d ≤ b) :
    (∫ s in a..b, g s) = (∫ s in a..c, g s) + (∫ s in c..d, g s) + (∫ s in d..b, g s) := by
  rw [← intervalIntegral.integral_add_adjacent_intervals
      (ii_mono_Icc h le_rfl hac (hcd.trans hdb)) (ii_mono_Icc h hac (hcd.trans hdb) le_rfl),
    ← intervalIntegral.integral_add_adjacent_intervals
      (ii_mono_Icc h hac hcd hdb) (ii_mono_Icc h (hac.trans hcd) hdb le_rfl), add_assoc]

private lemma hasFDerivAt_state_of_contDiff {E U V : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {F : ℝ → E → U → V} (hF : ContDiff ℝ 1 (fun q : ℝ × E × U ↦ F q.1 q.2.1 q.2.2))
    (t : ℝ) (x : E) (u : U) :
    HasFDerivAt (fun y ↦ F t y u)
      ((fderiv ℝ (fun q : ℝ × E × U ↦ F q.1 q.2.1 q.2.2) (t, x, u)).comp
        ((ContinuousLinearMap.inr ℝ ℝ (E × U)).comp (ContinuousLinearMap.inl ℝ E U))) x := by
  have hemb : HasFDerivAt (fun y : E ↦ (t, y, u))
      ((ContinuousLinearMap.inr ℝ ℝ (E × U)).comp (ContinuousLinearMap.inl ℝ E U)) x :=
    ((hasFDerivAt_const (𝕜 := ℝ) t x).prodMk
      ((hasFDerivAt_id (𝕜 := ℝ) x).prodMk (hasFDerivAt_const (𝕜 := ℝ) u x))).congr_fderiv
      (by ext <;> simp)
  exact (hF.differentiable one_ne_zero (t, x, u)).hasFDerivAt.comp x hemb

private lemma continuous_fderiv_state {E U V : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {F : ℝ → E → U → V} (hF : ContDiff ℝ 1 (fun q : ℝ × E × U ↦ F q.1 q.2.1 q.2.2)) :
    Continuous (fun q : ℝ × E × U ↦ fderiv ℝ (fun y ↦ F q.1 y q.2.2) q.2.1) := by
  have heq : (fun q : ℝ × E × U ↦ fderiv ℝ (fun y ↦ F q.1 y q.2.2) q.2.1) =
      fun q ↦ (fderiv ℝ (fun p : ℝ × E × U ↦ F p.1 p.2.1 p.2.2) q).comp
        ((ContinuousLinearMap.inr ℝ ℝ (E × U)).comp (ContinuousLinearMap.inl ℝ E U)) := by
    ext ⟨t, x, u⟩ : 1; exact (hasFDerivAt_state_of_contDiff hF t x u).fderiv
  rw [heq]; exact (hF.continuous_fderiv one_ne_zero).clm_comp continuous_const

private lemma continuous_gradient_state {E U : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [NormedAddCommGroup U] [NormedSpace ℝ U]
    {g : ℝ → E → U → ℝ} (hg : ContDiff ℝ 1 (fun q : ℝ × E × U ↦ g q.1 q.2.1 q.2.2)) :
    Continuous (fun q : ℝ × E × U ↦ gradient (fun y ↦ g q.1 y q.2.2) q.2.1) :=
  (InnerProductSpace.toDual ℝ E).symm.continuous.comp (continuous_fderiv_state hg)

private lemma differentiableAt_control_of_contDiff {E U V : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {F : ℝ → E → U → V} (hF : ContDiff ℝ 1 (fun q : ℝ × E × U ↦ F q.1 q.2.1 q.2.2))
    (t : ℝ) (x : E) (u : U) : DifferentiableAt ℝ (fun v ↦ F t x v) u := by
  have hemb : HasFDerivAt (fun v : U ↦ (t, x, v))
      ((ContinuousLinearMap.inr ℝ ℝ (E × U)).comp (ContinuousLinearMap.inr ℝ E U)) u :=
    ((hasFDerivAt_const (𝕜 := ℝ) t u).prodMk
      ((hasFDerivAt_const (𝕜 := ℝ) x u).prodMk (hasFDerivAt_id (𝕜 := ℝ) u))).congr_fderiv
      (by ext <;> simp)
  exact ((hF.differentiable one_ne_zero (t, x, u)).hasFDerivAt.comp u hemb).differentiableAt

private def HasPCBreakpoints {W : Type*} [TopologicalSpace W] (h : ℝ → W) (a b : ℝ)
    (p : Finset ℝ) : Prop :=
  (↑p : Set ℝ) ⊆ Ioo a b ∧ ∀ c d : ℝ, Icc c d ⊆ Icc a b → Disjoint (↑p : Set ℝ) (Ioo c d) →
    ∃ g : ℝ → W, ContinuousOn g (Icc c d) ∧ EqOn h g (Ioo c d)

private lemma exists_hasPCBreakpoints_of_mem_pcSpace {W : Type*} [TopologicalSpace W]
    {a b : ℝ} (hab : a < b) {h : ℝ → W} (hh : h ∈ pcSpace W a b) :
    ∃ p : Finset ℝ, HasPCBreakpoints h a b p := by
  rw [mem_pcSpace_iff, isPiecewiseContinuousOn_iff] at hh; obtain ⟨p, hp_sub, hpiece⟩ := hh
  rw [min_eq_left hab.le, max_eq_right hab.le] at hp_sub
  exact ⟨p, hp_sub, fun c d hcd hdisj ↦ hpiece c d (uIcc_of_le hab.le ▸ hcd) hdisj⟩

private lemma HasPCBreakpoints.isPiecewiseContinuousOn {W : Type*} [TopologicalSpace W]
    {a b : ℝ} (hab : a ≤ b) {h : ℝ → W} {p : Finset ℝ} (hp : HasPCBreakpoints h a b p) :
    IsPiecewiseContinuousOn h a b :=
  isPiecewiseContinuousOn_iff.mpr ⟨p, by rw [min_eq_left hab, max_eq_right hab]; exact hp.1,
    fun c d hcd hdisj ↦ hp.2 c d (uIcc_of_le hab ▸ hcd) hdisj⟩

private lemma HasPCBreakpoints.comp_continuous {X U W : Type*}
    [TopologicalSpace X] [TopologicalSpace U] [TopologicalSpace W] {a b : ℝ} {x : ℝ → X} {u : ℝ → U}
    {p : Finset ℝ} (Φ : ℝ → X → U → W) (hΦ : Continuous (fun q : ℝ × X × U ↦ Φ q.1 q.2.1 q.2.2))
    (hx : ContinuousOn x (Icc a b)) (hu : HasPCBreakpoints u a b p) :
    HasPCBreakpoints (fun t ↦ Φ t (x t) (u t)) a b p := ⟨hu.1, fun c d hcd hdisj ↦ by
  obtain ⟨g_u, hg_cont, hg_eq⟩ := hu.2 c d hcd hdisj
  exact ⟨fun t ↦ Φ t (x t) (g_u t),
    hΦ.comp_continuousOn (continuousOn_id.prodMk ((hx.mono hcd).prodMk hg_cont)),
    fun t ht ↦ by dsimp only; rw [hg_eq ht]⟩⟩

private lemma HasPCBreakpoints.ii_comp {X U W : Type*}
    [TopologicalSpace X] [TopologicalSpace U] [NormedAddCommGroup W] {a b : ℝ} (hab : a ≤ b)
    {x : ℝ → X} {u : ℝ → U} {p : Finset ℝ} (Φ : ℝ → X → U → W)
    (hΦ : Continuous (fun q : ℝ × X × U ↦ Φ q.1 q.2.1 q.2.2))
    (hx : ContinuousOn x (Icc a b)) (hu : HasPCBreakpoints u a b p) :
    IntervalIntegrable (fun t ↦ Φ t (x t) (u t)) volume a b :=
  ((hu.comp_continuous Φ hΦ hx).isPiecewiseContinuousOn hab).intervalIntegrable

private lemma HasPCBreakpoints.continuousAt {W : Type*} [TopologicalSpace W]
    {a b t : ℝ} {h : ℝ → W} {p : Finset ℝ} (hp : HasPCBreakpoints h a b p)
    (ht : t ∈ Ioo a b \ (↑p : Set ℝ)) : ContinuousAt h t := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp (isOpen_Ioo.sdiff p.finite_toSet.isClosed) t ht
  let δ : ℝ := ε / 2
  have hδ : 0 < δ := half_pos hε
  have hδ_lt : δ < ε := half_lt_self hε
  have hsub : Icc (t - δ) (t + δ) ⊆ Ioo a b \ (↑p : Set ℝ) := fun s hs ↦ hball (by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]; exact ⟨by linarith [hs.1], by linarith [hs.2]⟩)
  obtain ⟨g, hg_cont, hg_eq⟩ := hp.2 (t - δ) (t + δ) (fun s hs ↦ Ioo_subset_Icc_self (hsub hs).1)
    (Set.disjoint_left.mpr fun s hsp hsIoo ↦ (hsub (Ioo_subset_Icc_self hsIoo)).2 hsp)
  have ht_Ioo : t ∈ Ioo (t - δ) (t + δ) := ⟨by linarith, by linarith⟩
  exact (hg_cont.continuousAt (Icc_mem_nhds ht_Ioo.1 ht_Ioo.2)).congr
    (Filter.eventuallyEq_of_mem (Ioo_mem_nhds ht_Ioo.1 ht_Ioo.2) fun s hs ↦ (hg_eq hs).symm)

private lemma HasPCBreakpoints.mem_pc1Space_and_hasDerivAt {W : Type*}
    [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W] {a b : ℝ} (hab : a < b)
    {ψ γ : ℝ → W} {p : Finset ℝ} {c₀ : W} (hp : HasPCBreakpoints ψ a b p)
    (hγ : ∀ t ∈ Icc a b, γ t = c₀ + ∫ s in a..t, ψ s) :
    γ ∈ pc1Space W a b ∧ ∀ t ∈ Ioo a b \ (↑p : Set ℝ), HasDerivAt γ (ψ t) t := by
  have hψ_ii := (hp.isPiecewiseContinuousOn hab.le).intervalIntegrable
  have hγ_cont : ContinuousOn γ (Icc a b) :=
    (continuousOn_const.add ((intervalIntegral.continuousOn_primitive_interval' hψ_ii
      left_mem_uIcc).mono (by rw [uIcc_of_le hab.le]))).congr fun t ht ↦ hγ t ht
  have hψ_contOn := continuousOn_of_forall_continuousAt fun s hs ↦ hp.continuousAt hs
  have hderiv : ∀ t ∈ Ioo a b \ (↑p : Set ℝ), HasDerivAt γ (ψ t) t := fun t ht ↦
    ((intervalIntegral.integral_hasDerivAt_right (ii_mono_Icc hψ_ii le_rfl ht.1.1.le ht.1.2.le)
      (hψ_contOn.stronglyMeasurableAtFilter (isOpen_Ioo.sdiff p.finite_toSet.isClosed) t ht)
      (hp.continuousAt ht)).const_add c₀).congr_of_eventuallyEq
      (Filter.eventually_of_mem (Icc_mem_nhds ht.1.1 ht.1.2) fun s hs ↦ hγ s hs)
  rw [mem_pc1Space_iff]
  refine ⟨TauCeti.IsPiecewiseC1On.of_breakpoints (by rw [uIcc_of_le hab.le]; exact hγ_cont) p
    (by rw [min_eq_left hab.le, max_eq_right hab.le]; exact hp.1) fun c d hcd hdisj ↦ ?_, hderiv⟩
  rw [uIcc_of_le hab.le] at hcd
  rcases le_or_gt d c with hdc | hcd_lt
  · rcases eq_or_lt_of_le hdc with rfl | hlt
    · intro t ht; rw [Set.Icc_self, mem_singleton_iff] at ht; subst ht
      rw [Set.Icc_self]; exact contDiffWithinAt_singleton
    · exact fun _ ht ↦ (not_le_of_gt hlt (ht.1.trans ht.2)).elim
  · obtain ⟨g, hg_cont, hg_eq⟩ := hp.2 c d hcd hdisj
    refine TauCeti.contDiffOn_Icc_of_continuous_jet
      (J := fun j ↦ match j with | 0 => γ | _ => g) (eqOn_refl _ _)
      (fun j _ ↦ by cases j; exacts [hγ_cont.mono hcd, hg_cont]) fun j hj t ht ↦ ?_
    have hj0 : j = 0 := Nat.lt_one_iff.mp hj; subst hj0; change HasDerivAt γ (g t) t
    rw [← hg_eq ht]
    exact hderiv t ⟨⟨(hcd ⟨le_rfl, hcd_lt.le⟩).1.trans_lt ht.1,
      ht.2.trans_le (hcd ⟨hcd_lt.le, le_rfl⟩).2⟩, fun htp ↦ Set.disjoint_left.mp hdisj htp ht⟩

private lemma HasPCBreakpoints.needle {W : Type*} [TopologicalSpace W]
    {a b τ ε : ℝ} {u_bar : ℝ → W} {p_u : Finset ℝ} (v : W)
    (hu : HasPCBreakpoints u_bar a b p_u) (hε : 0 < ε) (hτ_sub : Icc (τ - ε) τ ⊆ Ioo a b) :
    HasPCBreakpoints (fun t ↦ if t ∈ Ioc (τ - ε) τ then v else u_bar t) a b
      (insert (τ - ε) (insert τ p_u)) := by
  classical
  refine ⟨by rw [Finset.coe_insert, Finset.coe_insert]
             exact insert_subset (hτ_sub ⟨le_rfl, by linarith⟩)
               (insert_subset (hτ_sub ⟨by linarith, le_rfl⟩) hu.1), fun c d hcd hdisj ↦ ?_⟩
  rcases le_or_gt d c with hdc | _
  · exact ⟨fun _ ↦ v, continuousOn_const, fun _ ht ↦ (not_le_of_gt (ht.1.trans ht.2) hdc).elim⟩
  · have hnot_l : τ - ε ∉ Ioo c d := fun hm ↦
      Set.disjoint_left.mp hdisj (Finset.mem_coe.mpr (Finset.mem_insert_self _ _)) hm
    have hnot_r : τ ∉ Ioo c d := fun hm ↦ Set.disjoint_left.mp hdisj
      (Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))) hm
    obtain ⟨g_u, hg_cont, hg_eq⟩ := hu.2 c d hcd
      (hdisj.mono_left (by rw [Finset.coe_insert, Finset.coe_insert]; intro s hs; simp [hs]))
    rcases le_or_gt d (τ - ε) with hd_le | hd_gt
    · exact ⟨g_u, hg_cont, fun t ht ↦ by dsimp only; rw [ite_eq_right_iff.mpr fun hm ↦
        (not_le_of_gt hm.1 (ht.2.le.trans hd_le)).elim, hg_eq ht]⟩
    · rcases le_or_gt τ c with hc_ge | hc_lt
      · exact ⟨g_u, hg_cont, fun t ht ↦ by dsimp only; rw [ite_eq_right_iff.mpr fun hm ↦
          (not_le_of_gt ht.1 (hm.2.trans hc_ge)).elim, hg_eq ht]⟩
      · have hc_ge' : τ - ε ≤ c := by by_contra hc; push Not at hc; exact hnot_l ⟨hc, hd_gt⟩
        have hd_le' : d ≤ τ := by by_contra hd; push Not at hd; exact hnot_r ⟨hc_lt, hd⟩
        exact ⟨fun _ ↦ v, continuousOn_const, fun t ht ↦
          ite_eq_left_iff.mpr fun hm ↦ (hm ⟨hc_ge'.trans_lt ht.1, ht.2.le.trans hd_le'⟩).elim⟩

private lemma isCaratheodoryLipschitzOn_retracted {E U : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup U] [NormedSpace ℝ U]
    {a b R_tube R_u M_K L_K : ℝ} (hab : a ≤ b) (hR_tube : 0 ≤ R_tube) (hLK_nn : 0 ≤ L_K)
    {f : ℝ → E → U → E} (hf : ContDiff ℝ 1 (fun q : ℝ × E × U ↦ f q.1 q.2.1 q.2.2))
    (hMK : ∀ t ∈ Icc a b, ∀ x ∈ Metric.closedBall (0 : E) R_tube,
      ∀ w ∈ Metric.closedBall (0 : U) R_u, ‖f t x w‖ ≤ M_K)
    (hLK : ∀ t ∈ Icc a b, ∀ x ∈ Metric.closedBall (0 : E) R_tube,
      ∀ w ∈ Metric.closedBall (0 : U) R_u, ‖fderiv ℝ (fun y ↦ f t y w) x‖ ≤ L_K)
    {u : ℝ → U} (hu_pc : IsPiecewiseContinuousOn u a b)
    (hu_bd : ∀ t ∈ Icc a b, u t ∈ Metric.closedBall (0 : U) R_u) :
    ODE.IsCaratheodoryLipschitzOn
      (fun t x ↦ f t (TauCeti.radialRetraction R_tube x) (u t)) a b (fun _ ↦ 2 * L_K) := by
  have hu_meas := hu_pc.aestronglyMeasurable hab
  have hmeas : ∀ x : E, AEStronglyMeasurable
      (fun t ↦ f t (TauCeti.radialRetraction R_tube x) (u t)) (volume.restrict (Icc a b)) :=
    fun x ↦ (hf.continuous.comp (continuous_fst.prodMk
      (continuous_const.prodMk continuous_snd))).comp_aestronglyMeasurable
      (aestronglyMeasurable_id.prodMk hu_meas)
  have hf0_int : IntegrableOn
      (fun t ↦ f t (TauCeti.radialRetraction R_tube (0 : E)) (u t)) (Icc a b) := by
    refine (integrableOn_const (C := max M_K 0) (hs := measure_Icc_lt_top.ne)).mono' (hmeas 0) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    rw [TauCeti.radialRetraction_of_norm_le (by rwa [norm_zero])]
    exact (hMK t ht 0 (Metric.mem_closedBall_self hR_tube) (u t) (hu_bd t ht)).trans
      (le_max_left _ _)
  refine ⟨hab, integrableOn_const (hs := measure_Icc_lt_top.ne),
    Eventually.of_forall fun _ ↦ by positivity, hmeas, hf0_int, ?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht x y
  let L_nn : ℝ≥0 := ⟨L_K, hLK_nn⟩
  have hlip_ball : LipschitzOnWith L_nn (fun z ↦ f t z (u t)) (Metric.closedBall 0 R_tube) :=
    Convex.lipschitzOnWith_of_nnNorm_fderiv_le
      (fun z _ ↦ (hasFDerivAt_state_of_contDiff hf t z (u t)).differentiableAt)
      (fun z hz ↦ NNReal.coe_le_coe.mp (hLK t ht z hz (u t) (hu_bd t ht)))
      (convex_closedBall 0 R_tube)
  have hd := (hlip_ball.comp_radialRetraction hR_tube).dist_le_mul x y
  rw [dist_eq_norm, dist_eq_norm] at hd
  have hcoe : ((L_nn * 2 : ℝ≥0) : ℝ) = 2 * L_K := by change L_K * 2 = 2 * L_K; ring
  rwa [Function.comp_apply, Function.comp_apply, hcoe] at hd

private lemma exists_needle_admissible_traj {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [NormedAddCommGroup U] [NormedSpace ℝ U]
    {Ω : Set U} {a b R_x R_u M_K L_K : ℝ} (hab : a < b)
    (hRx_nn : 0 ≤ R_x) (hMK_nn : 0 ≤ M_K) (hLK_nn : 0 ≤ L_K)
    {x₀ : E} {f : ℝ → E → U → E} (hf : ContDiff ℝ 1 (fun q : ℝ × E × U ↦ f q.1 q.2.1 q.2.2))
    {x_bar : ℝ → E} {u_bar : ℝ → U} {p_u : Finset ℝ}
    (hadm : IsBolzaPCAdmissible f Ω a b x₀ x_bar u_bar) (hu_bp : HasPCBreakpoints u_bar a b p_u)
    (hx_bd : ∀ t ∈ Icc a b, ‖x_bar t‖ ≤ R_x)
    (hu_bd : ∀ t ∈ Icc a b, u_bar t ∈ Metric.closedBall (0 : U) R_u)
    (hMK : ∀ t ∈ Icc a b, ∀ x ∈ Metric.closedBall (0 : E) (R_x + 1),
      ∀ w ∈ Metric.closedBall (0 : U) R_u, ‖f t x w‖ ≤ M_K)
    (hLK : ∀ t ∈ Icc a b, ∀ x ∈ Metric.closedBall (0 : E) (R_x + 1),
      ∀ w ∈ Metric.closedBall (0 : U) R_u, ‖fderiv ℝ (fun y ↦ f t y w) x‖ ≤ L_K)
    {v : U} (hv_Ω : v ∈ Ω) (hv_bd : v ∈ Metric.closedBall (0 : U) R_u)
    {τ ε : ℝ} (hε : 0 < ε) (hτ_sub : Icc (τ - ε) τ ⊆ Ioo a b)
    (hε_small : 2 * M_K * Real.exp (2 * L_K * (b - a)) * ε ≤ 1) :
    let u_ε : ℝ → U := fun t ↦ if t ∈ Ioc (τ - ε) τ then v else u_bar t
    ∃ x_ε : ℝ → E,
      IsBolzaPCAdmissible f Ω a b x₀ x_ε u_ε ∧ (∀ t ∈ Icc a (τ - ε), x_ε t = x_bar t) ∧
      (∀ t ∈ Icc a b, ‖x_ε t - x_bar t‖ ≤ 2 * M_K * Real.exp (2 * L_K * (b - a)) * ε) ∧
      (∀ t ∈ Icc a b, x_ε t ∈ Metric.closedBall (0 : E) (R_x + 1)) ∧
      (∀ t ∈ Ioo a b \ (↑(insert (τ - ε) (insert τ p_u)) : Set ℝ),
        HasDerivAt x_ε (f t (x_ε t) (u_ε t)) t) := by
  intro u_ε
  let R_tube : ℝ := R_x + 1
  have hR_tube : 0 ≤ R_tube := by dsimp only [R_tube]; positivity
  obtain ⟨hx_bar_pc1, _, hu_bar_Ω, hx_bar_a, hx_bar_sol⟩ := isBolzaPCAdmissible_iff.mp hadm
  have hx_bar_cont := mem_contSpace_iff.mp (pc1Space_subset_contSpace hab.le hx_bar_pc1)
  have hu_ε_bp := hu_bp.needle v hε hτ_sub
  have hu_ε_bd : ∀ t ∈ Icc a b, u_ε t ∈ Metric.closedBall (0 : U) R_u := fun t ht ↦ by
    dsimp only [u_ε]; split_ifs; exacts [hv_bd, hu_bd t ht]
  have hf_ε := isCaratheodoryLipschitzOn_retracted hab.le hR_tube hLK_nn hf hMK hLK
    (hu_ε_bp.isPiecewiseContinuousOn hab.le) hu_ε_bd
  have hf_bar := isCaratheodoryLipschitzOn_retracted hab.le hR_tube hLK_nn hf hMK hLK
    (hu_bp.isPiecewiseContinuousOn hab.le) hu_bd
  let x_ε : ℝ → E := hf_ε.forwardSol x₀
  have hx_ε_cont : ContinuousOn x_ε (Icc a b) := hf_ε.continuousOn_forwardSol x₀
  have hx_ε_a : x_ε a = x₀ := hf_ε.forwardSol_initial x₀
  have hx_bar_sol_ret : ∀ t ∈ Icc a b, x_bar t = x_bar a +
      ∫ s in a..t, f s (TauCeti.radialRetraction R_tube (x_bar s)) (u_bar s) := fun t ht ↦ by
    rw [hx_bar_a, hx_bar_sol t ht]
    refine congrArg (x₀ + ·) (intervalIntegral.integral_congr_ae ?_)
    filter_upwards with s hs; rw [uIoc_of_le ht.1] at hs
    rw [TauCeti.radialRetraction_of_norm_le
      ((hx_bd s ⟨hs.1.le, hs.2.trans ht.2⟩).trans (by dsimp [R_tube]; linarith))]
  let d : ℝ → ℝ := fun s ↦ ‖f s (TauCeti.radialRetraction R_tube (x_bar s)) (u_ε s) -
    f s (TauCeti.radialRetraction R_tube (x_bar s)) (u_bar s)‖
  have hd_ii : IntervalIntegrable d volume a b := (intervalIntegrable_iff_integrableOn_Icc_of_le
    hab.le).mpr (((hf_ε.integrableOn_comp hx_bar_cont).sub (hf_bar.integrableOn_comp
      hx_bar_cont)).norm)
  have hgr : ∀ t ∈ Icc a b, ‖x_ε t - x_bar t‖ ≤
      (‖x_ε a - x_bar a‖ + ∫ s in a..t, d s) * Real.exp (∫ _ in a..t, 2 * L_K) :=
    ODE.norm_sub_le_of_eq_add_intervalIntegral
      (f₂ := fun s y ↦ f s (TauCeti.radialRetraction R_tube y) (u_bar s))
      hf_ε hx_ε_cont hx_bar_cont (hf_bar.integrableOn_comp hx_bar_cont)
      (fun t ht ↦ by rw [hx_ε_a]; exact hf_ε.forwardSol_eq_add_intervalIntegral x₀ t ht)
      hx_bar_sol_ret
  have hτ_l : τ - ε ∈ Ioo a b := hτ_sub ⟨le_rfl, by linarith⟩
  have hτ_r : τ ∈ Ioo a b := hτ_sub ⟨by linarith, le_rfl⟩
  have hd_zero : ∀ {c₁ c₂ : ℝ}, c₁ ≤ c₂ → (∀ s ∈ Ioc c₁ c₂, s ∉ Ioc (τ - ε) τ) →
      (∫ s in c₁..c₂, d s) = 0 := fun hc hnot ↦
    (intervalIntegral.integral_congr_ae (Eventually.of_forall fun s hs ↦ by
      dsimp only [d, u_ε]
      rw [ite_eq_right_iff.mpr fun hm ↦ (hnot s (uIoc_of_le hc ▸ hs) hm).elim,
        sub_self, norm_zero])).trans intervalIntegral.integral_zero
  have heq_left : ∀ t ∈ Icc a (τ - ε), x_ε t = x_bar t := fun t ht ↦ by
    have hbnd := hgr t ⟨ht.1, ht.2.trans hτ_l.2.le⟩
    rw [hx_ε_a, hx_bar_a, sub_self, norm_zero, zero_add,
      hd_zero ht.1 fun s hs hm ↦ not_le_of_gt hm.1 (hs.2.trans ht.2), zero_mul] at hbnd
    exact sub_eq_zero.mp (norm_le_zero_iff.mp hbnd)
  have hd_ab_le : (∫ s in a..b, d s) ≤ 2 * M_K * ε := by
    rw [integral_split_three hd_ii hτ_l.1.le (by linarith) hτ_r.2.le,
      hd_zero hτ_l.1.le fun s hs hm ↦ not_le_of_gt hm.1 hs.2,
      hd_zero hτ_r.2.le fun s hs hm ↦ not_lt_of_ge hm.2 hs.1]
    have hle : (∫ s in (τ - ε)..τ, d s) ≤ ∫ _ in (τ - ε)..τ, (2 * M_K) :=
      intervalIntegral.integral_mono_on (by linarith : τ - ε ≤ τ)
        (ii_mono_Icc hd_ii hτ_l.1.le (by linarith) hτ_r.2.le) intervalIntegrable_const fun s hs ↦ by
          have hs_ab : s ∈ Icc a b := Ioo_subset_Icc_self (hτ_sub hs)
          have hxb_mem := TauCeti.radialRetraction_mem_closedBall hR_tube (x_bar s)
          exact (norm_sub_le _ _).trans (by
            linarith [hMK s hs_ab _ hxb_mem (u_ε s) (hu_ε_bd s hs_ab),
              hMK s hs_ab _ hxb_mem (u_bar s) (hu_bd s hs_ab)])
    rw [intervalIntegral.integral_const, smul_eq_mul] at hle; linarith
  have hnorm_bd : ∀ t ∈ Icc a b,
      ‖x_ε t - x_bar t‖ ≤ 2 * M_K * Real.exp (2 * L_K * (b - a)) * ε := fun t ht ↦ by
    have hbnd := hgr t ht; rw [hx_ε_a, hx_bar_a, sub_self, norm_zero, zero_add] at hbnd
    have hint_le := intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2
      (Eventually.of_forall fun _ ↦ norm_nonneg _) hd_ii
    have hexp_le : Real.exp (∫ _ in a..t, 2 * L_K) ≤ Real.exp (2 * L_K * (b - a)) := by
      rw [intervalIntegral.integral_const, smul_eq_mul]
      exact Real.exp_le_exp.mpr (by nlinarith [ht.2])
    exact hbnd.trans ((mul_le_mul (hint_le.trans hd_ab_le) hexp_le (Real.exp_nonneg _)
      (by positivity)).trans_eq (by ring))
  have hx_ε_ball : ∀ t ∈ Icc a b, x_ε t ∈ Metric.closedBall (0 : E) R_tube := fun t ht ↦ by
    rw [Metric.mem_closedBall, dist_zero_right, (by abel : x_ε t = x_bar t + (x_ε t - x_bar t))]
    exact (norm_add_le _ _).trans (add_le_add (hx_bd t ht) ((hnorm_bd t ht).trans hε_small))
  have hx_ε_sol : ∀ t ∈ Icc a b, x_ε t = x₀ + ∫ s in a..t, f s (x_ε s) (u_ε s) := fun t ht ↦
    (hf_ε.forwardSol_eq_add_intervalIntegral x₀ t ht).trans
      (congrArg (x₀ + ·) (intervalIntegral.integral_congr_ae (Eventually.of_forall fun s hs ↦ by
        rw [uIoc_of_le ht.1] at hs
        rw [TauCeti.radialRetraction_of_norm_le
          (mem_closedBall_zero_iff.mp (hx_ε_ball s ⟨hs.1.le, hs.2.trans ht.2⟩))])))
  have hpc1_deriv :=
    (hu_ε_bp.comp_continuous f hf.continuous hx_ε_cont).mem_pc1Space_and_hasDerivAt hab hx_ε_sol
  exact ⟨x_ε, isBolzaPCAdmissible_iff.mpr ⟨hpc1_deriv.1,
    mem_pcSpace_iff.mpr (hu_ε_bp.isPiecewiseContinuousOn hab.le),
    fun t ht ↦ by dsimp only [u_ε]; split_ifs; exacts [hv_Ω, hu_bar_Ω t ht],
    hx_ε_a, hx_ε_sol⟩, heq_left, hnorm_bd, hx_ε_ball, hpc1_deriv.2⟩

private lemma tendsto_inv_mul_integral_sub_left {h : ℝ → ℝ} {τ : ℝ} (hcont : ContinuousAt h τ)
    (hii : ∀ᶠ ε in 𝓝[>] (0 : ℝ), IntervalIntegrable h volume (τ - ε) τ) :
    Tendsto (fun ε : ℝ ↦ ε⁻¹ * ∫ s in (τ - ε)..τ, h s) (𝓝[>] (0 : ℝ)) (𝓝 (h τ)) := by
  rw [Metric.tendsto_nhds]; intro η hη
  obtain ⟨δ, hδ, hclose⟩ := Metric.continuousAt_iff.mp hcont (η / 2) (half_pos hη)
  filter_upwards [Ioo_mem_nhdsGT hδ, hii] with ε ⟨hε_pos, hε_lt⟩ h_int
  have hsub_eq : ε⁻¹ * (∫ s in (τ - ε)..τ, h s) - h τ = ε⁻¹ * ∫ s in (τ - ε)..τ, (h s - h τ) := by
    rw [intervalIntegral.integral_sub h_int intervalIntegrable_const,
      intervalIntegral.integral_const, smul_eq_mul, sub_sub_cancel, mul_sub,
      inv_mul_cancel_left₀ hε_pos.ne']
  rw [Real.dist_eq, hsub_eq, abs_mul, abs_of_pos (inv_pos.mpr hε_pos), ← Real.norm_eq_abs]
  have hbnd : ‖∫ s in (τ - ε)..τ, (h s - h τ)‖ ≤ ∫ _ in (τ - ε)..τ, (η / 2) :=
    intervalIntegral.norm_integral_le_of_norm_le (by linarith : τ - ε ≤ τ)
      (Eventually.of_forall fun s hs ↦ by
        rw [Real.norm_eq_abs, ← Real.dist_eq]
        exact (hclose (by
          rw [Real.dist_eq, abs_lt]; exact ⟨by linarith [hs.1], by linarith [hs.2]⟩)).le)
      intervalIntegrable_const
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_sub_cancel] at hbnd
  exact ((mul_le_mul_of_nonneg_left hbnd (inv_nonneg.mpr hε_pos.le)).trans_eq
    (inv_mul_cancel_left₀ hε_pos.ne' _)).trans_lt (half_lt_self hη)

private lemma tendsto_inv_mul_fderiv_rem {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {φ : G → ℝ} {D : G →L[ℝ] ℝ} {q₀ : G} {q : ℝ → G} {C : ℝ} (hφ : HasFDerivAt φ D q₀)
    (hbd : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ‖q ε - q₀‖ ≤ C * ε) :
    Tendsto (fun ε : ℝ ↦ ε⁻¹ * (φ (q ε) - φ q₀ - D (q ε - q₀))) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hbigO : (fun ε : ℝ ↦ q ε - q₀) =O[𝓝[>] (0 : ℝ)] (fun ε : ℝ ↦ ε) := Asymptotics.isBigO_iff.mpr
    ⟨C, by filter_upwards [self_mem_nhdsWithin, hbd] with ε hε hq; rwa [Real.norm_of_nonneg hε.le]⟩
  have hqt : Tendsto q (𝓝[>] (0 : ℝ)) (𝓝 q₀) := tendsto_iff_norm_sub_tendsto_zero.mpr
    (squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) hbd
      (by simpa only [id_eq, mul_zero] using (tendsto_nhdsWithin_of_tendsto_nhds
        (s := Ioi (0 : ℝ)) (tendsto_id (x := 𝓝 (0 : ℝ)))).const_mul C))
  refine ((hφ.isLittleO.comp_tendsto hqt).trans_isBigO hbigO).tendsto_div_nhds_zero.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε _; dsimp only [Function.comp_apply]; ring

private lemma norm_sub_left_le_of_mem_segment {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {x₁ x₂ z : E} (hz : z ∈ segment ℝ x₁ x₂) : ‖z - x₁‖ ≤ ‖x₂ - x₁‖ := by
  rcases hz with ⟨c₁, c₂, _, hc₂, hsum, rfl⟩
  have hsub : c₁ • x₁ + c₂ • x₂ - x₁ = c₂ • (x₂ - x₁) := by
    calc c₁ • x₁ + c₂ • x₂ - x₁ = c₁ • x₁ + c₂ • x₂ - (c₁ + c₂) • x₁ := by rw [hsum, one_smul]
      _ = c₂ • (x₂ - x₁) := by rw [add_smul, smul_sub]; abel
  rw [hsub, norm_smul, Real.norm_of_nonneg hc₂]
  exact mul_le_of_le_one_left (norm_nonneg _) (by linarith)

private lemma hasFDerivAt_pontryaginHamiltonian_state {E U : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [NormedAddCommGroup U] [NormedSpace ℝ U]
    {f : ℝ → E → U → E} (hf : ContDiff ℝ 1 (fun q : ℝ × E × U ↦ f q.1 q.2.1 q.2.2))
    {g : ℝ → E → U → ℝ} (hg : ContDiff ℝ 1 (fun q : ℝ × E × U ↦ g q.1 q.2.1 q.2.2))
    (t : ℝ) (z p : E) (u : U) :
    HasFDerivAt (fun y ↦ Dynamics.pontryaginHamiltonian f g t y p u)
      (fderiv ℝ (fun y ↦ g t y u) z + (innerSL ℝ p).comp (fderiv ℝ (fun y ↦ f t y u) z)) z :=
  (hasFDerivAt_state_of_contDiff hg t z u).differentiableAt.hasFDerivAt.add
    ((innerSL ℝ p).hasFDerivAt.comp z
      (hasFDerivAt_state_of_contDiff hf t z u).differentiableAt.hasFDerivAt)

private lemma norm_hamiltonian_linearization_rem_le {E U : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    {f : ℝ → E → U → E} (hf : ContDiff ℝ 1 (fun q : ℝ × E × U ↦ f q.1 q.2.1 q.2.2))
    {g : ℝ → E → U → ℝ} (hg : ContDiff ℝ 1 (fun q : ℝ × E × U ↦ g q.1 q.2.1 q.2.2))
    {t η : ℝ} {x₁ x₂ p : E} {u : U}
    (hseg : ∀ z ∈ segment ℝ x₁ x₂,
      ‖fderiv ℝ (fun y ↦ g t y u) z - fderiv ℝ (fun y ↦ g t y u) x₁‖ +
        ‖p‖ * ‖fderiv ℝ (fun y ↦ f t y u) z - fderiv ℝ (fun y ↦ f t y u) x₁‖ ≤ η) :
    |Dynamics.pontryaginHamiltonian f g t x₂ p u - Dynamics.pontryaginHamiltonian f g t x₁ p u -
      inner ℝ ((fderiv ℝ (fun y ↦ f t y u) x₁).adjoint p +
        gradient (fun y ↦ g t y u) x₁) (x₂ - x₁)| ≤ η * ‖x₂ - x₁‖ := by
  let D : E → E →L[ℝ] ℝ := fun z ↦
    fderiv ℝ (fun y ↦ g t y u) z + (innerSL ℝ p).comp (fderiv ℝ (fun y ↦ f t y u) z)
  have hD_apply : D x₁ (x₂ - x₁) = inner ℝ ((fderiv ℝ (fun y ↦ f t y u) x₁).adjoint p +
      gradient (fun y ↦ g t y u) x₁) (x₂ - x₁) := by
    dsimp only [D]
    rw [add_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
      (hasFDerivAt_state_of_contDiff hg t x₁ u).differentiableAt.hasGradientAt.hasFDerivAt.fderiv,
      InnerProductSpace.toDual_apply_apply, ← ContinuousLinearMap.adjoint_inner_left,
      inner_add_left, add_comm]
  rw [← Real.norm_eq_abs, ← hD_apply]
  refine Convex.norm_image_sub_le_of_norm_fderiv_le'
    (fun z _ ↦ (hasFDerivAt_pontryaginHamiltonian_state hf hg t z p u).differentiableAt)
    (fun z hz ↦ ?_) (convex_segment x₁ x₂) (left_mem_segment ℝ x₁ x₂) (right_mem_segment ℝ x₁ x₂)
  rw [(hasFDerivAt_pontryaginHamiltonian_state hf hg t z p u).fderiv]
  have hsub : fderiv ℝ (fun y ↦ g t y u) z + (innerSL ℝ p).comp (fderiv ℝ (fun y ↦ f t y u) z) -
      D x₁ = (fderiv ℝ (fun y ↦ g t y u) z - fderiv ℝ (fun y ↦ g t y u) x₁) +
        (innerSL ℝ p).comp (fderiv ℝ (fun y ↦ f t y u) z - fderiv ℝ (fun y ↦ f t y u) x₁) := by
    ext w; simp only [D, add_apply, sub_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
      inner_sub_right]; ring
  rw [hsub]; refine (norm_add_le _ _).trans ((add_le_add le_rfl ?_).trans (hseg z hz))
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_; rw [innerSL_apply_norm]

private lemma abs_hamiltonian_sub_le_of_mem_closedBall {E U : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [NormedAddCommGroup U] [NormedSpace ℝ U]
    {f : ℝ → E → U → E} (hf : ContDiff ℝ 1 (fun q : ℝ × E × U ↦ f q.1 q.2.1 q.2.2))
    {g : ℝ → E → U → ℝ} (hg : ContDiff ℝ 1 (fun q : ℝ × E × U ↦ g q.1 q.2.1 q.2.2))
    {t R L_K L_gK : ℝ} {x₁ x₂ p : E} {u : U}
    (hx₁ : x₁ ∈ Metric.closedBall (0 : E) R) (hx₂ : x₂ ∈ Metric.closedBall (0 : E) R)
    (hf_bd : ∀ z ∈ Metric.closedBall (0 : E) R, ‖fderiv ℝ (fun y ↦ f t y u) z‖ ≤ L_K)
    (hg_bd : ∀ z ∈ Metric.closedBall (0 : E) R, ‖fderiv ℝ (fun y ↦ g t y u) z‖ ≤ L_gK) :
    |Dynamics.pontryaginHamiltonian f g t x₂ p u -
      Dynamics.pontryaginHamiltonian f g t x₁ p u| ≤ (L_gK + ‖p‖ * L_K) * ‖x₂ - x₁‖ := by
  rw [← Real.norm_eq_abs]
  refine Convex.norm_image_sub_le_of_norm_fderiv_le
    (fun z _ ↦ (hasFDerivAt_pontryaginHamiltonian_state hf hg t z p u).differentiableAt)
    (fun z hz ↦ ?_) (convex_closedBall 0 R) hx₁ hx₂
  rw [(hasFDerivAt_pontryaginHamiltonian_state hf hg t z p u).fderiv]
  exact (norm_add_le _ _).trans (add_le_add (hg_bd z hz)
    ((ContinuousLinearMap.opNorm_comp_le _ _).trans (by
      rw [innerSL_apply_norm]; exact mul_le_mul_of_nonneg_left (hf_bd z hz) (norm_nonneg p))))

end PrivateHelpers
section RepairedBolzaPMP

/-- Non-autonomous `C¹` Bolza Pontryagin Maximum Principle (minimization) in `PC¹([a, b]; E)` and
`PC([a, b]; U)`: for `C¹` dynamics `f`, `C¹` running cost `g`, `C¹` terminal payoff `φ`, and a
globally optimal admissible pair `(x_bar, u_bar)` on `[a, b]` (`a < b`) with control values in an
arbitrary set `Ω ⊆ U`, there exist a piecewise-`C¹` backward adjoint `α ∈ PC¹([a, b]; E)` and a
finite breakpoint set `F ⊆ (a, b)` such that `α b = gradient φ (x_bar b)`, `α` satisfies the
backward adjoint integral equation on `[a, b]`, and at every `t ∈ (a, b) \ F` the state equation,
adjoint differential equation, pointwise Hamiltonian minimization over `Ω`, and interior
stationarity `∂H/∂u = 0` (when `u_bar t ∈ interior Ω`) all hold. -/
theorem repaired_pmp_bolza_min {E U : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup U] [NormedSpace ℝ U] [FiniteDimensional ℝ U]
    {Ω : Set U} {a b : ℝ} (hab : a < b) {x₀ : E}
    {f : ℝ → E → U → E} (hf : ContDiff ℝ 1 (fun q : ℝ × E × U ↦ f q.1 q.2.1 q.2.2))
    {g : ℝ → E → U → ℝ} (hg : ContDiff ℝ 1 (fun q : ℝ × E × U ↦ g q.1 q.2.1 q.2.2))
    {φ : E → ℝ} (hφ : ContDiff ℝ 1 φ)
    {x_bar : ℝ → E} {u_bar : ℝ → U} (hadm : IsBolzaPCAdmissible f Ω a b x₀ x_bar u_bar)
    (h_opt : ∀ x u, IsBolzaPCAdmissible f Ω a b x₀ x u →
      Dynamics.bolzaCost g φ a b x_bar u_bar ≤ Dynamics.bolzaCost g φ a b x u) :
    ∃ (α : ℝ → E) (F : Finset ℝ),
      α ∈ pc1Space E a b ∧ (↑F : Set ℝ) ⊆ Ioo a b ∧ α b = gradient φ (x_bar b) ∧
      (∀ t ∈ Icc a b, α t = α b + ∫ s in t..b,
        ((fderiv ℝ (fun y ↦ f s y (u_bar s)) (x_bar s)).adjoint (α s) +
          gradient (fun y ↦ g s y (u_bar s)) (x_bar s))) ∧
      (∀ t ∈ Ioo a b \ (↑F : Set ℝ),
        HasDerivAt x_bar (f t (x_bar t) (u_bar t)) t ∧
        HasDerivAt α (-((fderiv ℝ (fun y ↦ f t y (u_bar t)) (x_bar t)).adjoint (α t) +
          gradient (fun y ↦ g t y (u_bar t)) (x_bar t))) t ∧
        IsMinOn (fun v ↦ Dynamics.pontryaginHamiltonian f g t (x_bar t) (α t) v) Ω (u_bar t) ∧
        (u_bar t ∈ interior Ω →
          fderiv ℝ (fun v ↦ Dynamics.pontryaginHamiltonian f g t (x_bar t) (α t) v)
            (u_bar t) = 0)) := by
  classical
  obtain ⟨hx_bar_pc1, hu_bar_pc, _, hx_bar_a, hx_bar_sol⟩ := isBolzaPCAdmissible_iff.mp hadm
  have hx_bar_cont := mem_contSpace_iff.mp (pc1Space_subset_contSpace hab.le hx_bar_pc1)
  obtain ⟨p_u, hu_bp⟩ := exists_hasPCBreakpoints_of_mem_pcSpace hab hu_bar_pc
  have hx_bar_deriv := ((hu_bp.comp_continuous f hf.continuous
    hx_bar_cont).mem_pc1Space_and_hasDerivAt hab hx_bar_sol).2
  let A : ℝ → E →L[ℝ] E := fun s ↦ fderiv ℝ (fun y ↦ f s y (u_bar s)) (x_bar s)
  let g_x : ℝ → E := fun s ↦ gradient (fun y ↦ g s y (u_bar s)) (x_bar s)
  have hA_bp := hu_bp.comp_continuous (fun s x w ↦ fderiv ℝ (fun y ↦ f s y w) x)
    (continuous_fderiv_state hf) hx_bar_cont
  obtain ⟨α, hα_ac, hα_b, hα_sol_raw, _, _⟩ := ODE.existsUnique_backwardAdjointSol hab.le
    ((hA_bp.isPiecewiseContinuousOn hab.le).aestronglyMeasurable hab.le)
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hab.le).mp
      (hu_bp.ii_comp hab.le (fun s x w ↦ ‖fderiv ℝ (fun y ↦ f s y w) x‖)
        (continuous_norm.comp (continuous_fderiv_state hf)) hx_bar_cont))
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hab.le).mp
      (hu_bp.ii_comp hab.le (fun s x w ↦ gradient (fun y ↦ g s y w) x)
        (continuous_gradient_state hg) hx_bar_cont)) (gradient φ (x_bar b))
  have hα_sol : ∀ t ∈ Icc a b, α t = α b + ∫ s in t..b, ((A s).adjoint (α s) + g_x s) :=
    fun t ht ↦ by rw [hα_b]; exact hα_sol_raw t ht
  have hα_cont : ContinuousOn α (Icc a b) := hα_ac.continuousOn.mono (by rw [uIcc_of_le hab.le])
  let ψ_α : ℝ → E := fun s ↦ (A s).adjoint (α s) + g_x s
  let Φ_adj : ℝ → E × E → U → E := fun s xp w ↦
    (fderiv ℝ (fun y ↦ f s y w) xp.1).adjoint xp.2 + gradient (fun y ↦ g s y w) xp.1
  have hpr_xwu : Continuous (fun q : ℝ × (E × E) × U ↦ (q.1, q.2.1.1, q.2.2)) :=
    continuous_fst.prodMk ((continuous_fst.comp (continuous_fst.comp continuous_snd)).prodMk
      (continuous_snd.comp continuous_snd))
  have hΦ_adj_cont : Continuous (fun q : ℝ × (E × E) × U ↦ Φ_adj q.1 q.2.1 q.2.2) :=
    (((ContinuousLinearMap.adjoint.continuous.comp
      ((continuous_fderiv_state hf).comp hpr_xwu)).clm_apply
      (continuous_snd.comp (continuous_fst.comp continuous_snd))).add
      ((continuous_gradient_state hg).comp hpr_xwu))
  have hψ_ii := hu_bp.ii_comp hab.le Φ_adj hΦ_adj_cont (hx_bar_cont.prodMk hα_cont)
  have hα_fwd : ∀ t ∈ Icc a b, α t = (α b + ∫ s in a..b, ψ_α s) + ∫ s in a..t, -ψ_α s :=
    fun t ht ↦ by
      rw [hα_sol t ht, ← intervalIntegral.integral_add_adjacent_intervals
        (ii_mono_Icc hψ_ii le_rfl ht.1 ht.2) (ii_mono_Icc hψ_ii ht.1 ht.2 le_rfl),
        intervalIntegral.integral_neg]; abel
  obtain ⟨hα_pc1, hα_deriv⟩ := (hu_bp.comp_continuous (fun s xp w ↦ -Φ_adj s xp w)
    hΦ_adj_cont.neg (hx_bar_cont.prodMk hα_cont)).mem_pc1Space_and_hasDerivAt hab hα_fwd
  refine ⟨α, p_u, hα_pc1, hu_bp.1, hα_b, hα_sol, fun τ hτ ↦ ?_⟩
  have hmin_τ : IsMinOn (fun v ↦ Dynamics.pontryaginHamiltonian f g τ (x_bar τ) (α τ) v) Ω
      (u_bar τ) := fun v hv_Ω ↦ by
    obtain ⟨R_x, hRx_nn, hx_bd⟩ := exists_nonneg_bound_of_continuousOn isCompact_Icc hx_bar_cont
    let R_tube : ℝ := R_x + 1
    obtain ⟨M_α, hMα_nn, hα_bd⟩ := exists_nonneg_bound_of_continuousOn isCompact_Icc hα_cont
    obtain ⟨M_u_raw, hM_u_raw⟩ :=
      (hu_bp.isPiecewiseContinuousOn hab.le).isBounded_image.subset_closedBall (0 : U)
    let R_u : ℝ := max (max M_u_raw ‖v‖) 0
    have hu_bd : ∀ t ∈ Icc a b, u_bar t ∈ Metric.closedBall (0 : U) R_u := fun t ht ↦
      mem_closedBall_zero_iff.mpr ((mem_closedBall_zero_iff.mp
        (hM_u_raw ⟨t, uIcc_of_le hab.le ▸ ht, rfl⟩)).trans
          ((le_max_left _ _).trans (le_max_left _ _)))
    have hv_bd : v ∈ Metric.closedBall (0 : U) R_u :=
      mem_closedBall_zero_iff.mpr ((le_max_right M_u_raw ‖v‖).trans (le_max_left _ _))
    let K := Icc a b ×ˢ (Metric.closedBall (0 : E) R_tube ×ˢ Metric.closedBall (0 : U) R_u)
    have hK_comp : IsCompact K :=
      isCompact_Icc.prod ((isCompact_closedBall 0 R_tube).prod (isCompact_closedBall 0 R_u))
    obtain ⟨M_K, hMK_nn, hMK⟩ :=
      exists_nonneg_bound_of_continuousOn hK_comp hf.continuous.continuousOn
    obtain ⟨L_K, hLK_nn, hLK⟩ :=
      exists_nonneg_bound_of_continuousOn hK_comp (continuous_fderiv_state hf).continuousOn
    obtain ⟨L_gK, _, hLgK⟩ :=
      exists_nonneg_bound_of_continuousOn hK_comp (continuous_fderiv_state hg).continuousOn
    let C₁ : ℝ := 2 * M_K * Real.exp (2 * L_K * (b - a))
    have hC₁_nn : 0 ≤ C₁ := by dsimp only [C₁]; positivity
    let δ_τ : ℝ := min (τ - a) (b - τ) / 2
    let ε_max : ℝ := min δ_τ (1 / (C₁ + 1))
    have hε_max_pos : 0 < ε_max :=
      lt_min (half_pos (lt_min (sub_pos.mpr hτ.1.1) (sub_pos.mpr hτ.1.2))) (by positivity)
    have hτ_sub_of_mem : ∀ {ε : ℝ}, ε ∈ Ioo 0 ε_max → Icc (τ - ε) τ ⊆ Ioo a b := fun hε _ hs ↦ by
      have h1 : δ_τ ≤ (τ - a) / 2 := div_le_div_of_nonneg_right (min_le_left _ _) zero_le_two
      exact ⟨by linarith [hs.1, hτ.1.1, hε.2.trans_le (min_le_left _ _)], hs.2.trans_lt hτ.1.2⟩
    have hC₁_small_of_mem : ∀ {ε : ℝ}, ε ∈ Ioo 0 ε_max → C₁ * ε ≤ 1 := fun hε ↦ by
      nlinarith [hε.1, (lt_div_iff₀' (by positivity)).mp (hε.2.trans_le (min_le_right _ _))]
    let u_fam : ℝ → ℝ → U := fun ε t ↦ if t ∈ Ioc (τ - ε) τ then v else u_bar t
    have hex_fam := fun (ε : ℝ) (hε : ε ∈ Ioo 0 ε_max) ↦
      exists_needle_admissible_traj hab hRx_nn hMK_nn hLK_nn hf hadm hu_bp hx_bd hu_bd
        (fun t ht x hx w hw ↦ hMK (t, x, w) ⟨ht, hx, hw⟩)
        (fun t ht x hx w hw ↦ hLK (t, x, w) ⟨ht, hx, hw⟩)
        hv_Ω hv_bd hε.1 (hτ_sub_of_mem hε) (hC₁_small_of_mem hε)
    let x_fam : ℝ → ℝ → E := fun ε ↦ if hε : ε ∈ Ioo 0 ε_max then (hex_fam ε hε).choose else x_bar
    have hxf_eq : ∀ {ε : ℝ} (hε : ε ∈ Ioo 0 ε_max), x_fam ε = (hex_fam ε hε).choose :=
      fun hε ↦ by dsimp only [x_fam]; split_ifs; rfl
    let I_fam : ℝ → ℝ → ℝ := fun ε t ↦
      Dynamics.pontryaginHamiltonian f g t (x_fam ε t) (α t) (u_fam ε t) -
        Dynamics.pontryaginHamiltonian f g t (x_bar t) (α t) (u_bar t) -
        inner ℝ (ψ_α t) (x_fam ε t - x_bar t)
    let R_term : ℝ → ℝ := fun ε ↦
      φ (x_fam ε b) - φ (x_bar b) - inner ℝ (gradient φ (x_bar b)) (x_fam ε b - x_bar b)
    have hvar_nonneg : ∀ ε ∈ Ioo 0 ε_max,
        0 ≤ (∫ t in (τ - ε)..τ, I_fam ε t) + (∫ t in τ..b, I_fam ε t) + R_term ε ∧
          IntervalIntegrable (I_fam ε) volume a b := fun ε hε ↦ by
      obtain ⟨hadm_ε, heq_l, _, _, hdx_ε⟩ := hxf_eq hε ▸ (hex_fam ε hε).choose_spec
      have hx_ε_cont := mem_contSpace_iff.mp
        (pc1Space_subset_contSpace hab.le (isBolzaPCAdmissible_iff.mp hadm_ε).1)
      have hu_ε_bp := hu_bp.needle v hε.1 (hτ_sub_of_mem hε)
      have hf_ε_ii := hu_ε_bp.ii_comp hab.le f hf.continuous hx_ε_cont
      have hf_bar_ii := hu_bp.ii_comp hab.le f hf.continuous hx_bar_cont
      have hg_ε_ii := hu_ε_bp.ii_comp hab.le g hg.continuous hx_ε_cont
      have hg_bar_ii := hu_bp.ii_comp hab.le g hg.continuous hx_bar_cont
      have hibp := intervalIntegral.integral_inner_add_eq_sub_of_hasDerivAt_off_finset
        (x := fun t ↦ x_fam ε t - x_bar t) (F := insert (τ - ε) (insert τ p_u)) hab.le
        (hx_ε_cont.sub hx_bar_cont) hα_cont (hf_ε_ii.sub hf_bar_ii) hψ_ii.neg
        (fun t ht ↦ (hdx_ε t ht).sub (hx_bar_deriv t ⟨ht.1, fun hm ↦ ht.2
          (Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm)))⟩))
        (fun t ht ↦ hα_deriv t ⟨ht.1, fun hm ↦ ht.2
          (Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm)))⟩)
      rw [(isBolzaPCAdmissible_iff.mp hadm_ε).2.2.2.1, hx_bar_a, sub_self, inner_zero_right,
        sub_zero, hα_b] at hibp
      have hibp_ii := intervalIntegral.intervalIntegrable_inner_add_of_continuousOn
        (x := fun t ↦ x_fam ε t - x_bar t) hab.le (hx_ε_cont.sub hx_bar_cont) hα_cont
        (hf_ε_ii.sub hf_bar_ii) hψ_ii.neg
      have hI_eq : I_fam ε = fun t ↦ (g t (x_fam ε t) (u_fam ε t) - g t (x_bar t) (u_bar t)) +
          (inner ℝ (α t) (f t (x_fam ε t) (u_fam ε t) - f t (x_bar t) (u_bar t)) +
            inner ℝ (-ψ_α t) (x_fam ε t - x_bar t)) := by
        ext t; simp only [I_fam, Dynamics.pontryaginHamiltonian_apply, inner_sub_right,
          inner_neg_left]; ring
      have hI_ii : IntervalIntegrable (I_fam ε) volume a b :=
        hI_eq ▸ (hg_ε_ii.sub hg_bar_ii).add hibp_ii
      have hint_sum : (∫ t in a..b, I_fam ε t) =
          (∫ t in a..b, g t (x_fam ε t) (u_fam ε t)) - (∫ t in a..b, g t (x_bar t) (u_bar t)) +
            inner ℝ (gradient φ (x_bar b)) (x_fam ε b - x_bar b) :=
        (intervalIntegral.integral_congr fun t _ ↦ congrFun hI_eq t).trans
          ((intervalIntegral.integral_add (hg_ε_ii.sub hg_bar_ii) hibp_ii).trans
            (congrArg₂ (· + ·) (intervalIntegral.integral_sub hg_ε_ii hg_bar_ii) hibp))
      have hopt_ε := h_opt (x_fam ε) (u_fam ε) hadm_ε
      simp only [Dynamics.bolzaCost_apply] at hopt_ε
      have hτ_l : τ - ε ∈ Ioo a b := hτ_sub_of_mem hε ⟨le_rfl, by linarith [hε.1]⟩
      have hsp := integral_split_three hI_ii hτ_l.1.le (by linarith [hε.1]) hτ.1.2.le
      have hz_left : (∫ t in a..(τ - ε), I_fam ε t) = 0 :=
        (intervalIntegral.integral_congr_ae (Eventually.of_forall fun t ht ↦ by
          rw [uIoc_of_le hτ_l.1.le] at ht; dsimp only [I_fam, u_fam]
          rw [heq_l t ⟨ht.1.le, ht.2⟩, ite_eq_right_iff.mpr fun hm ↦
            (not_le_of_gt hm.1 ht.2).elim]; simp)).trans intervalIntegral.integral_zero
      exact ⟨by dsimp only [R_term]; linarith, hI_ii⟩
    let Φ_H : ℝ → E × E → U → ℝ := fun t xp w ↦
      Dynamics.pontryaginHamiltonian f g t xp.1 xp.2 v -
        Dynamics.pontryaginHamiltonian f g t xp.1 xp.2 w
    let ΔH : ℝ → ℝ := fun t ↦ Φ_H t (x_bar t, α t) (u_bar t)
    have hp1 : Continuous (fun q : ℝ × (E × E) × U ↦ (q.1, q.2.1.1, v)) :=
      continuous_fst.prodMk ((continuous_fst.comp (continuous_fst.comp continuous_snd)).prodMk
        continuous_const)
    have hα_pr : Continuous (fun q : ℝ × (E × E) × U ↦ q.2.1.2) :=
      continuous_snd.comp (continuous_fst.comp continuous_snd)
    have hΔH_bp := hu_bp.comp_continuous Φ_H
      (((hg.continuous.comp hp1).add (hα_pr.inner (hf.continuous.comp hp1))).sub
        ((hg.continuous.comp hpr_xwu).add (hα_pr.inner (hf.continuous.comp hpr_xwu))))
      (hx_bar_cont.prodMk hα_cont)
    have hΔH_ii := (hΔH_bp.isPiecewiseContinuousOn hab.le).intervalIntegrable
    have hlim_term : Tendsto (fun ε ↦ ε⁻¹ * R_term ε) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
      tendsto_inv_mul_fderiv_rem (q := fun ε ↦ x_fam ε b) (C := C₁)
        (hφ.differentiable one_ne_zero (x_bar b)).hasGradientAt.hasFDerivAt
        (Filter.eventually_of_mem (Ioo_mem_nhdsGT hε_max_pos) fun ε hε ↦ by
          rw [hxf_eq hε]; exact (hex_fam ε hε).choose_spec.2.2.1 b (right_mem_Icc.mpr hab.le))
    have hlim_mid : Tendsto (fun ε ↦ ε⁻¹ * ∫ t in (τ - ε)..τ, I_fam ε t)
        (𝓝[>] (0 : ℝ)) (𝓝 (ΔH τ)) := by
      have hmain : Tendsto (fun ε ↦ ε⁻¹ * ∫ t in (τ - ε)..τ, ΔH t) (𝓝[>] (0 : ℝ)) (𝓝 (ΔH τ)) :=
        tendsto_inv_mul_integral_sub_left (hΔH_bp.continuousAt hτ)
          (Filter.eventually_of_mem (Ioo_mem_nhdsGT hε_max_pos) fun ε hε ↦ ii_mono_Icc hΔH_ii
            (hτ_sub_of_mem hε ⟨le_rfl, by linarith [hε.1]⟩).1.le (by linarith [hε.1]) hτ.1.2.le)
      let L_H : ℝ := L_gK + M_α * L_K
      have hrem_zero : Tendsto (fun ε ↦ ε⁻¹ * ∫ t in (τ - ε)..τ, (I_fam ε t - ΔH t))
          (𝓝[>] (0 : ℝ)) (𝓝 0) := by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
          (by simpa only [id_eq, mul_zero] using (tendsto_nhdsWithin_of_tendsto_nhds
            (s := Ioi (0 : ℝ)) (tendsto_id (x := 𝓝 (0 : ℝ)))).const_mul (2 * L_H * C₁))
        filter_upwards [Ioo_mem_nhdsGT hε_max_pos] with ε hε
        have hx_spec := hxf_eq hε ▸ (hex_fam ε hε).choose_spec
        have hbnd_pt : ∀ t ∈ Ioc (τ - ε) τ, |I_fam ε t - ΔH t| ≤ 2 * L_H * C₁ * ε := fun t ht ↦ by
          have ht_ab : t ∈ Icc a b :=
            Ioo_subset_Icc_self (hτ_sub_of_mem hε (Ioc_subset_Icc_self ht))
          have huf_eq : u_fam ε t = v := ite_eq_left_iff.mpr fun hm ↦ (hm ht).elim
          have hx_norm : ‖x_fam ε t - x_bar t‖ ≤ C₁ * ε := hx_spec.2.2.1 t ht_ab
          have hbar_ball : x_bar t ∈ Metric.closedBall (0 : E) R_tube :=
            mem_closedBall_zero_iff.mpr ((hx_bd t ht_ab).trans (by dsimp [R_tube]; linarith))
          have hH_diff : |Dynamics.pontryaginHamiltonian f g t (x_fam ε t) (α t) v -
              Dynamics.pontryaginHamiltonian f g t (x_bar t) (α t) v| ≤ L_H * (C₁ * ε) :=
            (abs_hamiltonian_sub_le_of_mem_closedBall hf hg hbar_ball (hx_spec.2.2.2.1 t ht_ab)
              (fun z hz ↦ hLK (t, z, v) ⟨ht_ab, hz, hv_bd⟩)
              (fun z hz ↦ hLgK (t, z, v) ⟨ht_ab, hz, hv_bd⟩)).trans
              (mul_le_mul (add_le_add le_rfl (mul_le_mul_of_nonneg_right (hα_bd t ht_ab) hLK_nn))
                hx_norm (norm_nonneg _) (by dsimp [L_H]; positivity))
          have hψ_norm : ‖ψ_α t‖ ≤ L_H := by
            dsimp only [ψ_α, A, g_x, L_H]
            have h1 : ‖(fderiv ℝ (fun y ↦ f t y (u_bar t)) (x_bar t)).adjoint (α t)‖ ≤ M_α * L_K :=
              ((fderiv ℝ (fun y ↦ f t y (u_bar t)) (x_bar t)).adjoint.le_opNorm (α t)).trans
                (by rw [LinearIsometryEquiv.norm_map, mul_comm]; exact mul_le_mul (hα_bd t ht_ab)
                      (hLK (t, x_bar t, u_bar t) ⟨ht_ab, hbar_ball, hu_bd t ht_ab⟩)
                      (norm_nonneg _) hMα_nn)
            have h2 : ‖gradient (fun y ↦ g t y (u_bar t)) (x_bar t)‖ ≤ L_gK := by
              change ‖(InnerProductSpace.toDual ℝ E).symm _‖ ≤ L_gK
              rw [LinearIsometryEquiv.norm_map]
              exact hLgK (t, x_bar t, u_bar t) ⟨ht_ab, hbar_ball, hu_bd t ht_ab⟩
            exact (norm_add_le _ _).trans (by linarith)
          have hin_bd : |inner ℝ (ψ_α t) (x_fam ε t - x_bar t)| ≤ L_H * (C₁ * ε) :=
            (abs_real_inner_le_norm _ _).trans
              (mul_le_mul hψ_norm hx_norm (norm_nonneg _) (by dsimp [L_H]; positivity))
          rw [(by dsimp only [I_fam, ΔH, Φ_H]; rw [huf_eq]; ring : I_fam ε t - ΔH t =
            (Dynamics.pontryaginHamiltonian f g t (x_fam ε t) (α t) v -
              Dynamics.pontryaginHamiltonian f g t (x_bar t) (α t) v) -
              inner ℝ (ψ_α t) (x_fam ε t - x_bar t))]
          exact (abs_sub _ _).trans (by linarith)
        have hint_bd : ‖∫ t in (τ - ε)..τ, (I_fam ε t - ΔH t)‖ ≤
            ∫ _ in (τ - ε)..τ, (2 * L_H * C₁ * ε) :=
          intervalIntegral.norm_integral_le_of_norm_le (by linarith [hε.1] : τ - ε ≤ τ)
            (Eventually.of_forall fun t ht ↦ by rw [Real.norm_eq_abs]; exact hbnd_pt t ht)
            intervalIntegrable_const
        rw [intervalIntegral.integral_const, smul_eq_mul, sub_sub_cancel] at hint_bd
        rw [norm_mul, Real.norm_of_nonneg (inv_nonneg.mpr hε.1.le)]
        exact (mul_le_mul_of_nonneg_left hint_bd (inv_nonneg.mpr hε.1.le)).trans_eq
          (by field_simp [hε.1.ne'])
      refine (add_zero (ΔH τ)) ▸ (hmain.add hrem_zero).congr' ?_
      filter_upwards [Ioo_mem_nhdsGT hε_max_pos] with ε hε
      have hhl : a ≤ τ - ε := (hτ_sub_of_mem hε ⟨le_rfl, by linarith [hε.1]⟩).1.le
      have hI_sub := ii_mono_Icc (hvar_nonneg ε hε).2 hhl (by linarith [hε.1]) hτ.1.2.le
      have hΔ_sub := ii_mono_Icc hΔH_ii hhl (by linarith [hε.1]) hτ.1.2.le
      rw [← mul_add, ← intervalIntegral.integral_add hΔ_sub (hI_sub.sub hΔ_sub)]
      congr 1; exact intervalIntegral.integral_congr fun t _ ↦ by ring
    have hlim_right : Tendsto (fun ε ↦ ε⁻¹ * ∫ t in τ..b, I_fam ε t) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have huc_f :=
        hK_comp.uniformContinuousOn_of_continuous (continuous_fderiv_state hf).continuousOn
      have huc_g :=
        hK_comp.uniformContinuousOn_of_continuous (continuous_fderiv_state hg).continuousOn
      rw [Metric.tendsto_nhds]; intro η_goal hη_goal
      have hba_pos : 0 < b - a := sub_pos.mpr hab
      let η : ℝ := η_goal / (2 * (b - a) * (C₁ + 1))
      have hη_pos : 0 < η := by dsimp only [η]; positivity
      obtain ⟨δ_g, _, hδ_g⟩ := Metric.uniformContinuousOn_iff.mp huc_g (η / 2) (half_pos hη_pos)
      obtain ⟨δ_f, _, hδ_f⟩ :=
        Metric.uniformContinuousOn_iff.mp huc_f ((η / 2) / (M_α + 1)) (by positivity)
      filter_upwards [Ioo_mem_nhdsGT (lt_min hε_max_pos (by positivity) :
        0 < min ε_max (min δ_g δ_f / (C₁ + 1)))] with ε ⟨hε_pos, hε_lt⟩
      have hε_mem : ε ∈ Ioo 0 ε_max := ⟨hε_pos, hε_lt.trans_le (min_le_left _ _)⟩
      have hε_δ : (C₁ + 1) * ε < min δ_g δ_f :=
        (lt_div_iff₀' (by positivity)).mp (hε_lt.trans_le (min_le_right _ _))
      have hx_spec := hxf_eq hε_mem ▸ (hex_fam ε hε_mem).choose_spec
      have hbnd_right : ∀ t ∈ Ioc τ b, |I_fam ε t| ≤ η * (C₁ * ε) := fun t ht ↦ by
        have ht_ab : t ∈ Icc a b := ⟨hτ.1.1.le.trans ht.1.le, ht.2⟩
        have huf_eq : u_fam ε t = u_bar t :=
          ite_eq_right_iff.mpr fun hm ↦ (not_lt_of_ge hm.2 ht.1).elim
        have hx_norm : ‖x_fam ε t - x_bar t‖ ≤ C₁ * ε := hx_spec.2.2.1 t ht_ab
        have hbar_ball : x_bar t ∈ Metric.closedBall (0 : E) R_tube :=
          mem_closedBall_zero_iff.mpr ((hx_bd t ht_ab).trans (by dsimp [R_tube]; linarith))
        rw [(by dsimp only [I_fam, ψ_α, A, g_x]; rw [huf_eq] : I_fam ε t =
          Dynamics.pontryaginHamiltonian f g t (x_fam ε t) (α t) (u_bar t) -
            Dynamics.pontryaginHamiltonian f g t (x_bar t) (α t) (u_bar t) -
            inner ℝ ((fderiv ℝ (fun y ↦ f t y (u_bar t)) (x_bar t)).adjoint (α t) +
              gradient (fun y ↦ g t y (u_bar t)) (x_bar t)) (x_fam ε t - x_bar t))]
        refine (norm_hamiltonian_linearization_rem_le hf hg fun z hz ↦ ?_).trans
          (mul_le_mul_of_nonneg_left hx_norm hη_pos.le)
        have hz_ball := (convex_closedBall 0 R_tube).segment_subset hbar_ball
          (hx_spec.2.2.2.1 t ht_ab) hz
        have hz_dist : dist (t, z, u_bar t) (t, x_bar t, u_bar t) < min δ_g δ_f := by
          rw [(by simp [dist_eq_norm] : dist (t, z, u_bar t) (t, x_bar t, u_bar t) = ‖z - x_bar t‖)]
          exact ((norm_sub_left_le_of_mem_segment hz).trans hx_norm).trans_lt
            (by nlinarith [hε_pos, hε_δ])
        have hg_lt := hδ_g (t, z, u_bar t) ⟨ht_ab, hz_ball, hu_bd t ht_ab⟩ (t, x_bar t, u_bar t)
          ⟨ht_ab, hbar_ball, hu_bd t ht_ab⟩ (hz_dist.trans_le (min_le_left _ _))
        have hf_lt := hδ_f (t, z, u_bar t) ⟨ht_ab, hz_ball, hu_bd t ht_ab⟩ (t, x_bar t, u_bar t)
          ⟨ht_ab, hbar_ball, hu_bd t ht_ab⟩ (hz_dist.trans_le (min_le_right _ _))
        rw [dist_eq_norm] at hg_lt hf_lt
        have hprod : ‖α t‖ * ‖fderiv ℝ (fun y ↦ f t y (u_bar t)) z -
            fderiv ℝ (fun y ↦ f t y (u_bar t)) (x_bar t)‖ ≤ η / 2 :=
          (mul_le_mul (hα_bd t ht_ab) hf_lt.le (norm_nonneg _) hMα_nn).trans
            ((mul_le_mul_of_nonneg_right (by linarith : M_α ≤ M_α + 1) (by positivity)).trans_eq
              (mul_div_cancel₀ _ (by positivity)))
        linarith
      have hint_bd : ‖∫ t in τ..b, I_fam ε t‖ ≤ ∫ _ in τ..b, (η * (C₁ * ε)) :=
        intervalIntegral.norm_integral_le_of_norm_le hτ.1.2.le
          (Eventually.of_forall fun t ht ↦ by rw [Real.norm_eq_abs]; exact hbnd_right t ht)
          intervalIntegrable_const
      rw [intervalIntegral.integral_const, smul_eq_mul] at hint_bd
      rw [Real.dist_eq, sub_zero, abs_mul, abs_of_pos (inv_pos.mpr hε_pos), ← Real.norm_eq_abs]
      have h1 : ε⁻¹ * ‖∫ t in τ..b, I_fam ε t‖ ≤ (b - τ) * C₁ * η :=
        (mul_le_mul_of_nonneg_left hint_bd (inv_nonneg.mpr hε_pos.le)).trans_eq
          (by field_simp [hε_pos.ne'])
      have h2 : (b - τ) * C₁ * η ≤ η_goal / 2 :=
        (mul_le_mul_of_nonneg_right (mul_le_mul (by linarith [hτ.1.1] : b - τ ≤ b - a)
          (by linarith : C₁ ≤ C₁ + 1) hC₁_nn (by positivity)) hη_pos.le).trans_eq
          (by dsimp only [η]; field_simp [hba_pos.ne', (by positivity : C₁ + 1 ≠ 0)])
      exact (h1.trans h2).trans_lt (half_lt_self hη_goal)
    have hlim_all : Tendsto (fun ε ↦ ε⁻¹ * ((∫ t in (τ - ε)..τ, I_fam ε t) +
        (∫ t in τ..b, I_fam ε t) + R_term ε)) (𝓝[>] (0 : ℝ)) (𝓝 (ΔH τ)) := by
      simpa only [add_zero, mul_add] using (hlim_mid.add hlim_right).add hlim_term
    have hge : 0 ≤ ΔH τ := ge_of_tendsto hlim_all
      (Filter.eventually_of_mem (Ioo_mem_nhdsGT hε_max_pos) fun ε hε ↦
        mul_nonneg (inv_nonneg.mpr hε.1.le) (hvar_nonneg ε hε).1)
    dsimp only [ΔH, Φ_H] at hge
    change Dynamics.pontryaginHamiltonian f g τ (x_bar τ) (α τ) (u_bar τ) ≤
      Dynamics.pontryaginHamiltonian f g τ (x_bar τ) (α τ) v; linarith
  refine ⟨hx_bar_deriv τ hτ, hα_deriv τ hτ, hmin_τ, fun hu_int ↦
    fderiv_pontryaginHamiltonian_eq_zero_of_isMinOn hu_int hmin_τ ?_⟩
  change DifferentiableAt ℝ (fun v ↦ g τ (x_bar τ) v + inner ℝ (α τ) (f τ (x_bar τ) v)) (u_bar τ)
  exact (differentiableAt_control_of_contDiff hg τ (x_bar τ) (u_bar τ)).add
    (((innerSL ℝ (α τ)).differentiableAt).comp (u_bar τ)
      (differentiableAt_control_of_contDiff hf τ (x_bar τ) (u_bar τ)))

/-- Non-autonomous `C¹` Bolza Pontryagin Maximum Principle (maximization) in `PC¹([a, b]; E)` and
`PC([a, b]; U)`: dual to `repaired_pmp_bolza_min` for maximizing `Dynamics.bolzaCost` while
retaining `α b = gradient φ (x_bar b)` and `α' = -∇_x H` outside the finite breakpoint set `F`. -/
theorem repaired_pmp_bolza_max {E U : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup U] [NormedSpace ℝ U] [FiniteDimensional ℝ U]
    {Ω : Set U} {a b : ℝ} (hab : a < b) {x₀ : E}
    {f : ℝ → E → U → E} (hf : ContDiff ℝ 1 (fun q : ℝ × E × U ↦ f q.1 q.2.1 q.2.2))
    {g : ℝ → E → U → ℝ} (hg : ContDiff ℝ 1 (fun q : ℝ × E × U ↦ g q.1 q.2.1 q.2.2))
    {φ : E → ℝ} (hφ : ContDiff ℝ 1 φ)
    {x_bar : ℝ → E} {u_bar : ℝ → U} (hadm : IsBolzaPCAdmissible f Ω a b x₀ x_bar u_bar)
    (h_opt : ∀ x u, IsBolzaPCAdmissible f Ω a b x₀ x u →
      Dynamics.bolzaCost g φ a b x u ≤ Dynamics.bolzaCost g φ a b x_bar u_bar) :
    ∃ (α : ℝ → E) (F : Finset ℝ),
      α ∈ pc1Space E a b ∧ (↑F : Set ℝ) ⊆ Ioo a b ∧ α b = gradient φ (x_bar b) ∧
      (∀ t ∈ Icc a b, α t = α b + ∫ s in t..b,
        ((fderiv ℝ (fun y ↦ f s y (u_bar s)) (x_bar s)).adjoint (α s) +
          gradient (fun y ↦ g s y (u_bar s)) (x_bar s))) ∧
      (∀ t ∈ Ioo a b \ (↑F : Set ℝ),
        HasDerivAt x_bar (f t (x_bar t) (u_bar t)) t ∧
        HasDerivAt α (-((fderiv ℝ (fun y ↦ f t y (u_bar t)) (x_bar t)).adjoint (α t) +
          gradient (fun y ↦ g t y (u_bar t)) (x_bar t))) t ∧
        IsMaxOn (fun v ↦ Dynamics.pontryaginHamiltonian f g t (x_bar t) (α t) v) Ω (u_bar t) ∧
        (u_bar t ∈ interior Ω →
          fderiv ℝ (fun v ↦ Dynamics.pontryaginHamiltonian f g t (x_bar t) (α t) v)
            (u_bar t) = 0)) := by
  have hopt_neg : ∀ x u, IsBolzaPCAdmissible f Ω a b x₀ x u →
      Dynamics.bolzaCost (fun t y v ↦ -g t y v) (-φ) a b x_bar u_bar ≤
        Dynamics.bolzaCost (fun t y v ↦ -g t y v) (-φ) a b x u := fun x u hx ↦ by
    have hle := h_opt x u hx
    simp only [Dynamics.bolzaCost_apply, Pi.neg_apply, intervalIntegral.integral_neg] at hle ⊢
    linarith
  obtain ⟨α₀, F, hα₀_pc1, hF_sub, hα₀_b, hα₀_sol, hF_props⟩ :=
    repaired_pmp_bolza_min hab hf hg.neg hφ.neg hadm hopt_neg
  let α : ℝ → E := fun t ↦ -α₀ t
  have hα_pc1 : α ∈ pc1Space E a b := by
    rw [mem_pc1Space_iff] at hα₀_pc1 ⊢
    simpa only [α, neg_one_smul] using hα₀_pc1.const_smul (-1 : ℝ)
  have hgrad_g : ∀ s x u, gradient (fun y ↦ -g s y u) x = -gradient (fun y ↦ g s y u) x :=
    fun s x u ↦ by
      have hfd : fderiv ℝ (fun y ↦ -g s y u) x = -fderiv ℝ (fun y ↦ g s y u) x :=
        (hasFDerivAt_state_of_contDiff hg s x u).differentiableAt.hasFDerivAt.neg.fderiv
      change (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ (fun y ↦ -g s y u) x) = _
      rw [hfd, map_neg]; rfl
  have hα_b : α b = gradient φ (x_bar b) := by
    have hfd : fderiv ℝ (fun y ↦ -φ y) (x_bar b) = -fderiv ℝ φ (x_bar b) :=
      (hφ.differentiable one_ne_zero (x_bar b)).hasFDerivAt.neg.fderiv
    change -α₀ b = _; rw [hα₀_b]
    change -(InnerProductSpace.toDual ℝ E).symm (fderiv ℝ (fun y ↦ -φ y) (x_bar b)) = _
    rw [hfd, map_neg, neg_neg]; rfl
  refine ⟨α, F, hα_pc1, hF_sub, hα_b, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · change -α₀ t = -α₀ b + _; rw [hα₀_sol t ht, neg_add, ← intervalIntegral.integral_neg]; congr 1
    refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun s _ ↦ ?_)
    rw [hgrad_g s (x_bar s) (u_bar s)]; simp only [α, map_neg, neg_add_rev, neg_neg]; abel
  · obtain ⟨hdx, hdα₀, hmin₀, hint₀⟩ := hF_props t ht
    have hdα : HasDerivAt α (-((fderiv ℝ (fun y ↦ f t y (u_bar t)) (x_bar t)).adjoint (α t) +
        gradient (fun y ↦ g t y (u_bar t)) (x_bar t))) t := by
      have h1 : HasDerivAt (fun s ↦ -α₀ s) _ t := hdα₀.neg
      rw [hgrad_g t (x_bar t) (u_bar t)] at h1
      simpa only [α, map_neg, neg_add_rev, neg_neg, add_comm] using h1
    have hmax : IsMaxOn (fun v ↦ Dynamics.pontryaginHamiltonian f g t (x_bar t) (α t) v) Ω
        (u_bar t) := fun v hv ↦ by
      have hle : Dynamics.pontryaginHamiltonian f (fun t y v ↦ -g t y v) t (x_bar t) (α₀ t)
          (u_bar t) ≤ Dynamics.pontryaginHamiltonian f (fun t y v ↦ -g t y v) t (x_bar t)
          (α₀ t) v := hmin₀ hv
      change Dynamics.pontryaginHamiltonian f g t (x_bar t) (α t) v ≤
        Dynamics.pontryaginHamiltonian f g t (x_bar t) (α t) (u_bar t)
      simp only [Dynamics.pontryaginHamiltonian_apply, α, inner_neg_left] at hle ⊢; linarith
    refine ⟨hdx, hdα, hmax, fun hu_int ↦ ?_⟩
    have hneg_H : (fun v ↦ Dynamics.pontryaginHamiltonian f g t (x_bar t) (α t) v) =
        -(fun v ↦ Dynamics.pontryaginHamiltonian f (fun s y w ↦ -g s y w)
          t (x_bar t) (α₀ t) v) := by
      ext v; simp only [Pi.neg_apply, Dynamics.pontryaginHamiltonian_apply, α, inner_neg_left]; ring
    rw [hneg_H, fderiv_neg, hint₀ hu_int, neg_zero]

/-- Boundary-saturation sharpness witness via `Dynamics.quadControlMinimizer`: interior
controls satisfy zero derivative, whereas active boundary controls have nonzero derivative. -/
theorem witness_box_interior_vs_boundary_stationarity {B a c : ℝ} (hB : 0 < B) :
    let uStar := Dynamics.quadControlMinimizer zero_le_one B a
    (uStar ∈ Ioo 0 1 ↔ 0 < a ∧ a < 2 * B) ∧
      (a < 0 → uStar = 0 ∧ deriv (Dynamics.quadControlObjective B a c) uStar = -a ∧ -a ≠ 0) := by
  intro uStar
  refine ⟨(by simpa only [mul_zero, mul_one] using
      Dynamics.quadControlMinimizer_mem_Ioo_iff zero_le_one hB), fun ha ↦ ?_⟩
  have hu0 : uStar = 0 := Dynamics.quadControlMinimizer_eq_left_of_le zero_le_one hB (by linarith)
  exact ⟨hu0,
    by rw [hu0, (Dynamics.hasDerivAt_quadControlObjective B a c 0).deriv]; ring, by linarith⟩

/-- Genuine state-dependent non-vacuity witness for `repaired_pmp_bolza_min` on `[0, 1]` with
`Ω = [0, 1]`, `f(t, x, u) = -x + u` (`x(0) = 0`), `g(t, x, u) = x + (u - 3 / 2)² / 2`, and
`φ(x) = x`: `(x_bar, u_bar)` with `u_bar ≡ 1 / 2` and `x_bar(t) = (1 - exp(-t)) / 2` is globally
Bolza-optimal, and `repaired_pmp_bolza_min` produces `α ≡ 1` and `∂H/∂u = 0` outside `F`. -/
theorem witness_repaired_pmp_bolza_min :
    let Ω : Set ℝ := Icc (0 : ℝ) 1
    let f : ℝ → ℝ → ℝ → ℝ := fun _ x u ↦ -x + u
    let g : ℝ → ℝ → ℝ → ℝ := fun _ x u ↦ x + (u - 3 / 2) ^ 2 / 2
    let φ : ℝ → ℝ := fun x ↦ x
    let u_bar : ℝ → ℝ := fun _ ↦ 1 / 2
    let x_bar : ℝ → ℝ := fun t ↦ (1 - Real.exp (-t)) / 2
    IsBolzaPCAdmissible f Ω 0 1 0 x_bar u_bar ∧
      (∀ x u, IsBolzaPCAdmissible f Ω 0 1 0 x u →
        Dynamics.bolzaCost g φ 0 1 x_bar u_bar ≤ Dynamics.bolzaCost g φ 0 1 x u) ∧
      ∃ (α : ℝ → ℝ) (F : Finset ℝ),
        α ∈ pc1Space ℝ 0 1 ∧ (↑F : Set ℝ) ⊆ Ioo (0 : ℝ) 1 ∧ (∀ t ∈ Icc (0 : ℝ) 1, α t = 1) ∧
        ∀ t ∈ Ioo (0 : ℝ) 1 \ (↑F : Set ℝ),
          IsMinOn (fun v ↦ Dynamics.pontryaginHamiltonian f g t (x_bar t) (α t) v) Ω (1 / 2) ∧
          fderiv ℝ (fun v ↦ Dynamics.pontryaginHamiltonian f g t (x_bar t) (α t) v)
            (1 / 2) = 0 := by
  intro Ω f g φ u_bar x_bar
  have hf : ContDiff ℝ 1 (fun q : ℝ × ℝ × ℝ ↦ f q.1 q.2.1 q.2.2) :=
    (contDiff_fst.comp contDiff_snd).neg.add (contDiff_snd.comp contDiff_snd)
  have hg : ContDiff ℝ 1 (fun q : ℝ × ℝ × ℝ ↦ g q.1 q.2.1 q.2.2) :=
    (contDiff_fst.comp contDiff_snd).add
      ((((contDiff_snd.comp contDiff_snd).sub contDiff_const).pow 2).div_const 2)
  have hx_bar_cd : ContDiff ℝ 1 x_bar :=
    (contDiff_const.sub (Real.contDiff_exp.comp contDiff_id.neg)).div_const 2
  have hx_bar_deriv : ∀ s : ℝ, HasDerivAt x_bar (-x_bar s + u_bar s) s := fun s ↦
    ((((hasDerivAt_const s (1 : ℝ)).sub ((hasDerivAt_id s).neg.exp)).div_const 2).congr_deriv
      (by simp only [x_bar, u_bar, Pi.neg_apply, id_eq]; ring))
  have hadm_bar : IsBolzaPCAdmissible f Ω 0 1 0 x_bar u_bar := by
    refine isBolzaPCAdmissible_iff.mpr
      ⟨c1Space_subset_pc1Space zero_le_one (mem_c1Space_iff.mpr hx_bar_cd.contDiffOn),
        contSpace_subset_pcSpace zero_le_one (mem_contSpace_iff.mpr continuousOn_const),
        fun _ _ ↦ ⟨by norm_num [u_bar], by norm_num [u_bar]⟩, by simp [x_bar], fun t _ ↦ ?_⟩
    have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hx_bar_deriv s)
      ((hx_bar_cd.continuous.neg.add continuous_const).intervalIntegrable 0 t)
    dsimp only [f]; rw [hint]; simp [x_bar]
  have hcost_eq : ∀ x u : ℝ → ℝ, IsBolzaPCAdmissible f Ω 0 1 0 x u →
      Dynamics.bolzaCost g φ 0 1 x u = ∫ s in (0 : ℝ)..1, ((u s - 1 / 2) ^ 2 / 2 + 1) ∧
        IntervalIntegrable (fun s ↦ (u s - 1 / 2) ^ 2 / 2 + 1) volume 0 1 := fun x u hadm ↦ by
    obtain ⟨hx_pc1, hu_pc, _, _, hx_sol⟩ := isBolzaPCAdmissible_iff.mp hadm
    have hx_ii : IntervalIntegrable x volume 0 1 :=
      (mem_contSpace_iff.mp (pc1Space_subset_contSpace zero_le_one
        hx_pc1)).intervalIntegrable_of_Icc zero_le_one
    have hu_ii : IntervalIntegrable u volume 0 1 := (mem_pcSpace_iff.mp hu_pc).intervalIntegrable
    obtain ⟨_, hu_bp⟩ := exists_hasPCBreakpoints_of_mem_pcSpace zero_lt_one hu_pc
    have hquad_ii := hu_bp.ii_comp zero_le_one (fun _ (_ : ℝ) w ↦ (w - 3 / 2) ^ 2 / 2)
      ((((continuous_snd.comp continuous_snd).sub continuous_const).pow 2).div_const 2)
      (continuousOn_const (c := (0 : ℝ)))
    have hx1 : x 1 = -(∫ s in (0 : ℝ)..1, x s) + ∫ s in (0 : ℝ)..1, u s :=
      (hx_sol 1 (right_mem_Icc.mpr zero_le_one)).trans ((zero_add _).trans
        ((intervalIntegral.integral_add hx_ii.neg hu_ii).trans
          (congrArg (· + _) intervalIntegral.integral_neg)))
    refine ⟨?_, (hu_ii.add hquad_ii).congr_ae (Eventually.of_forall fun _ ↦ by ring)⟩
    simp only [Dynamics.bolzaCost_apply, g, φ]
    rw [intervalIntegral.integral_add hx_ii hquad_ii, hx1,
      (by rw [intervalIntegral.integral_add hu_ii hquad_ii]; ring :
        ((∫ s in (0 : ℝ)..1, x s) + ∫ s in (0 : ℝ)..1, (u s - 3 / 2) ^ 2 / 2) +
          (-(∫ s in (0 : ℝ)..1, x s) + ∫ s in (0 : ℝ)..1, u s) =
          ∫ s in (0 : ℝ)..1, (u s + (u s - 3 / 2) ^ 2 / 2))]
    exact intervalIntegral.integral_congr fun _ _ ↦ by ring
  have hopt : ∀ x u, IsBolzaPCAdmissible f Ω 0 1 0 x u →
      Dynamics.bolzaCost g φ 0 1 x_bar u_bar ≤ Dynamics.bolzaCost g φ 0 1 x u := fun x u hadm ↦ by
    rw [(hcost_eq x_bar u_bar hadm_bar).1, (hcost_eq x u hadm).1]; dsimp only [u_bar]
    exact intervalIntegral.integral_mono_on zero_le_one intervalIntegrable_const
      (hcost_eq x u hadm).2 fun s _ ↦ by nlinarith [sq_nonneg (u s - 1 / 2)]
  obtain ⟨α, F, hα_pc1, hF_sub, hα_1, hα_sol, hF_props⟩ :=
    repaired_pmp_bolza_min zero_lt_one hf hg contDiff_id hadm_bar hopt
  have hα_1_val : α 1 = 1 := by rw [hα_1, gradient_eq_deriv']; exact (hasDerivAt_id (x_bar 1)).deriv
  have hfd_f : ∀ s x : ℝ, fderiv ℝ (fun y ↦ f s y (u_bar s)) x = -ContinuousLinearMap.id ℝ ℝ :=
    fun s x ↦ ((hasFDerivAt_id x).neg.add (hasFDerivAt_const (u_bar s) x)).congr_fderiv
      (by ext; simp) |>.fderiv
  have hgrad_g : ∀ s x : ℝ, gradient (fun y ↦ g s y (u_bar s)) x = 1 := fun s x ↦ by
    rw [gradient_eq_deriv']
    exact ((hasDerivAt_id x).add (hasDerivAt_const x ((u_bar s - 3 / 2) ^ 2 / 2))).congr_deriv
      (add_zero 1) |>.deriv
  have hα_const : ∀ t ∈ Icc (0 : ℝ) 1, α t = 1 := fun t ht ↦ by
    let q : ℝ → ℝ := fun s ↦ α s - 1
    refine sub_eq_zero.mp (ODE.eqOn_zero_of_backwardAdjoint_terminal_zero
      (A := fun _ ↦ -ContinuousLinearMap.id ℝ ℝ) zero_le_one aestronglyMeasurable_const
      (integrableOn_const (hs := measure_Icc_lt_top.ne))
      ((mem_contSpace_iff.mp (pc1Space_subset_contSpace zero_le_one hα_pc1)).sub continuousOn_const)
      (fun r hr ↦ by
        have h1 := hα_sol r hr
        have heq_int : (∫ s in r..(1 : ℝ), ((fderiv ℝ (fun y ↦ f s y (u_bar s))
            (x_bar s)).adjoint (α s) + gradient (fun y ↦ g s y (u_bar s)) (x_bar s))) =
            ∫ s in r..(1 : ℝ), (-ContinuousLinearMap.id ℝ ℝ).adjoint (q s) :=
          intervalIntegral.integral_congr fun s _ ↦ by
            rw [hfd_f s (x_bar s), hgrad_g s (x_bar s), map_neg, ContinuousLinearMap.adjoint_id]
            simp only [q, neg_apply, ContinuousLinearMap.id_apply]; ring
        change α r - 1 = α 1 - 1 + ∫ s in r..1, (-ContinuousLinearMap.id ℝ ℝ).adjoint (q s)
        linarith) (by change α 1 - 1 = 0; rw [hα_1_val, sub_self]) t ht)
  refine ⟨hadm_bar, hopt, α, F, hα_pc1, hF_sub, hα_const, fun t ht ↦ ?_⟩
  obtain ⟨_, _, hmin, hint⟩ := hF_props t ht
  exact ⟨hmin, hint (by rw [interior_Icc]; exact ⟨by norm_num [u_bar], by norm_num [u_bar]⟩)⟩
end RepairedBolzaPMP
end Papers.arxiv_2505_18209
