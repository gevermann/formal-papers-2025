module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paul Alexander Bilokon, "Computation as a
   Game", arXiv:2511.00058, https://arxiv.org/abs/2511.00058. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_2511_00058.Defs
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Basic

import CslibFrontier.Computability.Complexity.Reduction
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# Computation as a Mean-Field Game (`arXiv:2511.00058`, §3)

This module formalizes Section 3 (`main.tex:109-195`) of Paul Alexander Bilokon,
*"Computation as a Game"* (`arXiv:2511.00058`), under standard Lean axioms:

* **§3.1 (`main.tex:112-124`)**: Finite-population empirical distributions
  `μ_t = (1 / N) ∑_{i=1}^N δ_{x_i(t)}` on `MeasureTheory.Measure D` (`IsProbabilityMeasure` for
  `N ≥ 1`) and expected cumulative agent cost `J_i[x_i, μ]`.
* **§3.2 (`main.tex:125-151`, Definition 3.1)**: Coupled Hamilton–Jacobi–Bellman (HJB, in the
  Fleming–Soner viscosity formulation accommodating the nonsmooth terminal cone
  `φ(T, x) = d(x, y*)`) and weak Fokker–Planck continuity equations
  `∂_t μ_t + ∂_x (μ_t v(t, μ_t, x)) = 0`, bundled as `IsMeanFieldEquilibrium`, together with an
  explicit non-stationary transport equilibrium (`transportControlSystem_isMeanFieldEquilibrium`)
  proved to converge linearly in `1`-Wasserstein distance (`TauCeti.wassersteinEDist 1`).
* **§3.3 (`main.tex:152-170`, Definition 3.2)**: Mean-field energy functional
  `meanFieldEnergy c μ = ∫_D c(x, μ) dμ(x)` and relaxation-time complexity classes
  `MeanFieldTimeClass`, `MeanFieldP`, and `MeanFieldNP`, proved equal to `Cslib.Complexity.P` and
  `Cslib.Complexity.NP`.
* **§3.4 (`main.tex:171-186`, Theorem 3.3)**: Wasserstein equilibrium reformulation of `P = NP`
  (`meanField_P_eq_NP_iff_wasserstein`) via `TauCeti.wassersteinEDist 1` and polynomially
  vanishing error schedules `IsPolyVanishingSchedule`.
-/

public section

namespace Papers.arxiv_2511_00058

open scoped ENNReal

section CollectiveComputation

/-- Empirical probability measure `μ_t = (1 / N) ∑_{i=1}^N δ_{x_i(t)}` of `N` computational
agents evolving in domain `D` (`main.tex:123`). -/
noncomputable def empiricalMeasure {D : Type*} [MeasurableSpace D] {N : ℕ}
    (x : Fin N → ℝ → D) (t : ℝ) : MeasureTheory.Measure D :=
  (N : ℝ≥0∞)⁻¹ • ∑ i : Fin N, MeasureTheory.Measure.dirac (x i t)

private theorem finset_sum_dirac_univ {D : Type*} [MeasurableSpace D] {ι : Type*}
    (s : Finset ι) (f : ι → D) :
    (∑ i ∈ s, MeasureTheory.Measure.dirac (f i)) Set.univ = s.card := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, add_apply,
      MeasureTheory.Measure.dirac_apply_of_mem (Set.mem_univ _), ih,
      Finset.card_insert_of_notMem ha, Nat.cast_add, Nat.cast_one, add_comm]

/-- For any positive population size `N ≥ 1`, `empiricalMeasure x t` is a probability measure. -/
theorem isProbabilityMeasure_empiricalMeasure {D : Type*} [MeasurableSpace D]
    {N : ℕ} [NeZero N] (x : Fin N → ℝ → D) (t : ℝ) :
    MeasureTheory.IsProbabilityMeasure (empiricalMeasure x t) where
  measure_univ := by
    rw [empiricalMeasure, smul_apply, finset_sum_dirac_univ, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul]
    exact ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr (NeZero.ne N)) (ENNReal.natCast_ne_top N)

/-- Expected cumulative penalty `J_i[x_i, μ] = 𝔼[∫_0^T (c(x_i(t), μ_t) + d(x_i(t), y*)) dt]`
of agent trajectory `X : Ω → ℝ → D` (`main.tex:120-122`). -/
noncomputable def agentExpectedCost {Ω D : Type*} [MeasurableSpace Ω] [MeasurableSpace D]
    [PseudoMetricSpace D] (ℙ : MeasureTheory.Measure Ω) (T : ℝ) (yStar : D)
    (c : D → MeasureTheory.Measure D → ℝ) (X : Ω → ℝ → D)
    (μ : ℝ → MeasureTheory.Measure D) : ℝ :=
  ∫ ω, (∫ t in Set.Icc 0 T, (c (X ω t) (μ t) + dist (X ω t) yStar)) ∂ℙ

end CollectiveComputation

section MeanFieldEquilibrium

/-- Data of a 1D mean-field computational control system on horizon `[0, T]` (`T > 0`) with true
value `target = y* ∈ ℝ`, action cost `c(a, μ_t)`, and drift `F(a, μ_t)` (`main.tex:127-138`). -/
@[ext]
structure MeanFieldControlSystem where
  /-- Terminal horizon `T > 0`. -/
  horizon : ℝ
  /-- Positivity of the horizon `0 < T`. -/
  horizon_pos : 0 < horizon
  /-- True target value `y* ∈ ℝ`. -/
  target : ℝ
  /-- Instantaneous action cost `c(a, μ)`. -/
  cost : ℝ → MeasureTheory.Measure ℝ → ℝ
  /-- Controlled state velocity `F(a, μ)`. -/
  drift : ℝ → MeasureTheory.Measure ℝ → ℝ

instance : Inhabited MeanFieldControlSystem :=
  ⟨⟨1, zero_lt_one, 0, fun a _ ↦ a ^ 2, fun _ _ ↦ 0⟩⟩

/-- Pointwise HJB objective `c(a, ν) + d(a, y*) + p · F(a, ν)` minimized over actions `a ∈ ℝ`
(`main.tex:134-135`). -/
def MeanFieldControlSystem.hjbObjective (sys : MeanFieldControlSystem)
    (ν : MeasureTheory.Measure ℝ) (p a : ℝ) : ℝ :=
  sys.cost a ν + dist a sys.target + p * sys.drift a ν

/-- Attained Hamiltonian minimum predicate guarding against unbounded-below infima: `hVal` is the
least value of `a ↦ sys.hjbObjective ν p a` on `ℝ`. -/
def MeanFieldControlSystem.HasHamiltonianMin (sys : MeanFieldControlSystem)
    (ν : MeasureTheory.Measure ℝ) (p hVal : ℝ) : Prop :=
  IsLeast (Set.range (sys.hjbObjective ν p)) hVal

/-- Fleming–Soner viscosity solution of the terminal-value HJB equation
`-∂_t φ(t, x) = min_a [c(a, μ_t) + d(a, y*) + ∂_x φ(t, x) · F(a, μ_t)]` on `(0, T) × ℝ` with
terminal boundary condition `φ(T, x) = d(x, y*)` (`main.tex:133-137`). -/
def MeanFieldControlSystem.SolvesViscosityHJB (sys : MeanFieldControlSystem)
    (φ : ℝ → ℝ → ℝ) (μ : ℝ → MeasureTheory.Measure ℝ) : Prop :=
  (∀ x : ℝ, φ sys.horizon x = dist x sys.target) ∧
  (∀ t₀ ∈ Set.Ioo 0 sys.horizon, ∀ (x₀ : ℝ) (ψ : ℝ × ℝ → ℝ) (f' : ℝ × ℝ →L[ℝ] ℝ),
    HasFDerivAt ψ f' (t₀, x₀) →
    (∀ᶠ p : ℝ × ℝ in nhds (t₀, x₀), φ p.1 p.2 - ψ p ≤ φ t₀ x₀ - ψ (t₀, x₀)) →
    ∃ hVal : ℝ, sys.HasHamiltonianMin (μ t₀) (f' (0, 1)) hVal ∧ -f' (1, 0) ≤ hVal) ∧
  (∀ t₀ ∈ Set.Ioo 0 sys.horizon, ∀ (x₀ : ℝ) (ψ : ℝ × ℝ → ℝ) (f' : ℝ × ℝ →L[ℝ] ℝ),
    HasFDerivAt ψ f' (t₀, x₀) →
    (∀ᶠ p : ℝ × ℝ in nhds (t₀, x₀), φ t₀ x₀ - ψ (t₀, x₀) ≤ φ p.1 p.2 - ψ p) →
    ∃ hVal : ℝ, sys.HasHamiltonianMin (μ t₀) (f' (0, 1)) hVal ∧ hVal ≤ -f' (1, 0))

/-- Weak (distributional) solution of the first-order Fokker–Planck continuity equation
`∂_t μ_t + ∂_x (μ_t v(t, μ_t, x)) = 0` on `[0, T]` against differentiable test functions
`ψ : ℝ → ℝ` (`main.tex:129`). -/
def SolvesWeakFokkerPlanck (T : ℝ)
    (v : ℝ → MeasureTheory.Measure ℝ → ℝ → ℝ)
    (μ : ℝ → MeasureTheory.Measure ℝ) : Prop :=
  (∀ t ∈ Set.Icc 0 T, MeasureTheory.IsProbabilityMeasure (μ t)) ∧
  (∀ ψ : ℝ → ℝ, Differentiable ℝ ψ → ∀ t ∈ Set.Ioo 0 T,
    HasDerivAt (fun s ↦ ∫ x, ψ x ∂(μ s))
      (∫ x, deriv ψ x * v t (μ t) x ∂(μ t)) t)

/-- **Definition 3.1 (`Mean-Field Computational Equilibrium`, `main.tex:140-146`)**: a pair
`(φ, μ)` together with an optimal feedback control `aStar : ℝ → ℝ → ℝ` is a mean-field
computational equilibrium of `sys` if `φ` solves the HJB equation for `μ`, `aStar` attains the
pointwise Hamiltonian minimum, and `μ` solves the Fokker–Planck continuity equation driven by
the induced optimal velocity field `(t, ν, x) ↦ sys.drift (aStar t x) ν`. -/
def MeanFieldControlSystem.IsMeanFieldEquilibrium (sys : MeanFieldControlSystem)
    (φ : ℝ → ℝ → ℝ) (μ : ℝ → MeasureTheory.Measure ℝ) (aStar : ℝ → ℝ → ℝ) : Prop :=
  sys.SolvesViscosityHJB φ μ ∧
  (∀ t ∈ Set.Icc 0 sys.horizon, ∀ (x p : ℝ),
    sys.hjbObjective (μ t) p (aStar t x) ∈ lowerBounds (Set.range (sys.hjbObjective (μ t) p))) ∧
  SolvesWeakFokkerPlanck sys.horizon (fun t ν x ↦ sys.drift (aStar t x) ν) μ

/-- Canonical transport mean-field control system driving population mass from `0` to `y*` over
horizon `T > 0` at constant velocity `y* / T` with quadratic action penalty `(a - y*)²`. -/
noncomputable def transportControlSystem (T : ℝ) (hT : 0 < T) (yStar : ℝ) :
    MeanFieldControlSystem where
  horizon := T
  horizon_pos := hT
  target := yStar
  cost a _ := (a - yStar) ^ 2
  drift _ _ := yStar / T

@[simp]
theorem transportControlSystem_horizon (T : ℝ) (hT : 0 < T) (yStar : ℝ) :
    (transportControlSystem T hT yStar).horizon = T := by
  rfl

/-- Value function `φ(t, x) = |x - (y* / T) t|` for `transportControlSystem T hT yStar`. -/
noncomputable def transportValueFun (T yStar t x : ℝ) : ℝ :=
  |x - yStar / T * t|

/-- Moving Dirac population flow `μ_t = δ_{(y* / T) t}` for `transportControlSystem`. -/
noncomputable def transportMeasureFlow (T yStar t : ℝ) : MeasureTheory.Measure ℝ :=
  MeasureTheory.Measure.dirac (yStar / T * t)

/-- Explicit self-consistent mean-field computational equilibrium on any horizon `T > 0` and
target `y* ∈ ℝ`: `(transportValueFun T yStar, transportMeasureFlow T yStar)` solves both the
viscosity HJB equation and the weak Fokker–Planck continuity equation under optimal feedback
`a*(t, x) = y*`. -/
theorem transportControlSystem_isMeanFieldEquilibrium (T : ℝ) (hT : 0 < T) (yStar : ℝ) :
    (transportControlSystem T hT yStar).IsMeanFieldEquilibrium
      (transportValueFun T yStar) (transportMeasureFlow T yStar) (fun _ _ ↦ yStar) := by
  let v₀ : ℝ := yStar / T
  have hmin : ∀ (ν : MeasureTheory.Measure ℝ) (p : ℝ),
      (transportControlSystem T hT yStar).HasHamiltonianMin ν p (p * v₀) := by
    intro ν p
    refine ⟨⟨yStar, ?_⟩, ?_⟩
    · simp [transportControlSystem, MeanFieldControlSystem.hjbObjective, v₀]
    · rintro _ ⟨a, rfl⟩
      simp only [transportControlSystem, MeanFieldControlSystem.hjbObjective, v₀]
      have hsq : 0 ≤ (a - yStar) ^ 2 := sq_nonneg (a - yStar)
      have hdist : 0 ≤ dist a yStar := dist_nonneg
      linarith
  have hray_deriv : ∀ (t₀ x₀ : ℝ) (ψ : ℝ × ℝ → ℝ) (f' : ℝ × ℝ →L[ℝ] ℝ),
      HasFDerivAt ψ f' (t₀, x₀) →
      HasDerivAt (fun s : ℝ ↦ ψ (t₀ + s, x₀ + v₀ * s)) (f' (1, 0) + v₀ * f' (0, 1)) 0 := by
    intro t₀ x₀ ψ f' hψ
    have hγ₁ : HasDerivAt (fun s : ℝ ↦ t₀ + s) 1 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_add t₀
    have hγ₂ : HasDerivAt (fun s : ℝ ↦ x₀ + v₀ * s) v₀ 0 := by
      have hmul : HasDerivAt (fun s : ℝ ↦ v₀ * s) (v₀ * 1) 0 :=
        (hasDerivAt_id (0 : ℝ)).const_mul v₀
      rw [mul_one] at hmul
      exact hmul.const_add x₀
    have hγ_fderiv := hγ₁.hasFDerivAt.prodMk hγ₂.hasFDerivAt
    have hpt : (t₀ + (0 : ℝ), x₀ + v₀ * (0 : ℝ)) = (t₀, x₀) := by simp
    have hcomp := (hpt ▸ hψ).comp (0 : ℝ) hγ_fderiv
    have hval : (f'.comp ((ContinuousLinearMap.toSpanSingleton ℝ (1 : ℝ)).prod
        (ContinuousLinearMap.toSpanSingleton ℝ v₀))) 1 = f' (1, 0) + v₀ * f' (0, 1) := by
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
        ContinuousLinearMap.toSpanSingleton_apply, one_smul]
      have hdecomp : ((1 : ℝ), v₀) = (1, 0) + v₀ • ((0 : ℝ), (1 : ℝ)) := by
        ext <;> simp
      rw [hdecomp, map_add, map_smul, smul_eq_mul]
    rw [← hval]
    exact hcomp.hasDerivAt
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · intro x
    simp only [transportControlSystem, transportValueFun, Real.dist_eq]
    rw [div_mul_cancel₀ yStar (ne_of_gt hT)]
  · intro t₀ _ x₀ ψ f' hψ hmax
    refine ⟨f' (0, 1) * v₀, hmin _ _, ?_⟩
    have hγ_cont : ContinuousAt (fun s : ℝ ↦ (t₀ + s, x₀ + v₀ * s)) 0 := by
      fun_prop
    have hγ0 : (t₀ + (0 : ℝ), x₀ + v₀ * (0 : ℝ)) = (t₀, x₀) := by simp
    have hev : ∀ᶠ s : ℝ in nhds 0, ψ (t₀, x₀) ≤ ψ (t₀ + s, x₀ + v₀ * s) := by
      filter_upwards [hγ_cont.tendsto (hγ0 ▸ hmax)] with s hs
      have hs0 : transportValueFun T yStar (t₀ + s) (x₀ + v₀ * s) - ψ (t₀ + s, x₀ + v₀ * s) ≤
          transportValueFun T yStar t₀ x₀ - ψ (t₀ + 0, x₀ + v₀ * 0) := hs
      simp only [add_zero, mul_zero] at hs0
      have hconst : transportValueFun T yStar (t₀ + s) (x₀ + v₀ * s) =
          transportValueFun T yStar t₀ x₀ := by
        simp only [transportValueFun, v₀]
        congr 1
        ring
      rw [hconst] at hs0
      linarith
    have hloc_min : IsLocalMin (fun s : ℝ ↦ ψ (t₀ + s, x₀ + v₀ * s)) 0 := by
      simpa [IsLocalMin, IsMinFilter] using hev
    have hzero : f' (1, 0) + v₀ * f' (0, 1) = 0 :=
      hloc_min.hasDerivAt_eq_zero (hray_deriv t₀ x₀ ψ f' hψ)
    linarith
  · intro t₀ _ x₀ ψ f' hψ hmin_loc
    refine ⟨f' (0, 1) * v₀, hmin _ _, ?_⟩
    have hγ_cont : ContinuousAt (fun s : ℝ ↦ (t₀ + s, x₀ + v₀ * s)) 0 := by
      fun_prop
    have hγ0 : (t₀ + (0 : ℝ), x₀ + v₀ * (0 : ℝ)) = (t₀, x₀) := by simp
    have hev : ∀ᶠ s : ℝ in nhds 0, ψ (t₀ + s, x₀ + v₀ * s) ≤ ψ (t₀, x₀) := by
      filter_upwards [hγ_cont.tendsto (hγ0 ▸ hmin_loc)] with s hs
      have hs0 : transportValueFun T yStar t₀ x₀ - ψ (t₀ + 0, x₀ + v₀ * 0) ≤
          transportValueFun T yStar (t₀ + s) (x₀ + v₀ * s) - ψ (t₀ + s, x₀ + v₀ * s) := hs
      simp only [add_zero, mul_zero] at hs0
      have hconst : transportValueFun T yStar (t₀ + s) (x₀ + v₀ * s) =
          transportValueFun T yStar t₀ x₀ := by
        simp only [transportValueFun, v₀]
        congr 1
        ring
      rw [hconst] at hs0
      linarith
    have hloc_max : IsLocalMax (fun s : ℝ ↦ ψ (t₀ + s, x₀ + v₀ * s)) 0 := by
      simpa [IsLocalMax, IsMaxFilter] using hev
    have hzero : f' (1, 0) + v₀ * f' (0, 1) = 0 :=
      hloc_max.hasDerivAt_eq_zero (hray_deriv t₀ x₀ ψ f' hψ)
    linarith
  · intro t _ x p
    rintro _ ⟨a, rfl⟩
    simp only [transportControlSystem, MeanFieldControlSystem.hjbObjective, dist_self]
    have hsq : 0 ≤ (a - yStar) ^ 2 := sq_nonneg (a - yStar)
    have hdist : 0 ≤ dist a yStar := dist_nonneg
    linarith
  · refine ⟨fun t _ ↦ MeasureTheory.Measure.dirac.isProbabilityMeasure, ?_⟩
    intro ψ hψ t _
    simp only [transportMeasureFlow, transportControlSystem, MeasureTheory.integral_dirac]
    have hlin : HasDerivAt (fun s : ℝ ↦ v₀ * s) v₀ t := by
      simpa using (hasDerivAt_id t).const_mul v₀
    exact (hψ.differentiableAt.hasDerivAt).comp t hlin

/-- Exact `1`-Wasserstein formula for `transportMeasureFlow T yStar t` relative to `δ_{y*}`. -/
theorem transportMeasureFlow_wasserstein_one (T yStar t : ℝ) :
    TauCeti.wassersteinEDist 1 (transportMeasureFlow T yStar t)
      (MeasureTheory.Measure.dirac yStar) = ENNReal.ofReal |yStar / T * t - yStar| := by
  rw [transportMeasureFlow, TauCeti.wassersteinEDist_dirac_dirac one_ne_zero, edist_dist,
    Real.dist_eq]

/-- At terminal horizon `t = T > 0`, `transportMeasureFlow T yStar T` equals `δ_{y*}`. -/
theorem transportMeasureFlow_terminal (T : ℝ) (hT : 0 < T) (yStar : ℝ) :
    transportMeasureFlow T yStar T = MeasureTheory.Measure.dirac yStar := by
  unfold transportMeasureFlow
  rw [div_mul_cancel₀ yStar (ne_of_gt hT)]

end MeanFieldEquilibrium

section EnergyAndComplexity

/-- Mean-field energy landscape functional `ℰ[μ] = ∫_D c(x, μ) dμ(x)` (`main.tex:156`). -/
noncomputable def meanFieldEnergy {D : Type*} [MeasurableSpace D]
    (c : D → MeasureTheory.Measure D → ℝ) (μ : MeasureTheory.Measure D) : ℝ :=
  ∫ x, c x μ ∂μ

/-- Along `transportMeasureFlow T yStar`, the initial energy at `t = 0` equals `y*²` and decays
to `0` at `t = T`. -/
theorem transportMeasureFlow_energy_decay (T : ℝ) (hT : 0 < T) (yStar : ℝ) :
    meanFieldEnergy (transportControlSystem T hT yStar).cost
        (transportMeasureFlow T yStar 0) = yStar ^ 2 ∧
      meanFieldEnergy (transportControlSystem T hT yStar).cost
        (transportMeasureFlow T yStar T) = 0 := by
  constructor
  · simp [meanFieldEnergy, transportMeasureFlow, transportControlSystem]
  · rw [transportMeasureFlow_terminal T hT yStar]
    simp [meanFieldEnergy, transportControlSystem]

/-- **Definition 3.2 (`MeanFieldTimeClass`, $\mathcal{E}_T$, `main.tex:162-165`)**: decision
problems admitting a family of mean-field computational equilibria driven by an `O(T(n))`
deterministic strategy with relaxation horizon `τ(a) ≤ T(|enc(a)|) + 1` and vanishing terminal
`1`-Wasserstein error to `δ_{truthReal L a}`. -/
def MeanFieldTimeClass {α : Type} (enc : α ↪ List Bool) (T : ℕ → ℕ) : Set (Set α) :=
  {L : Set α | ∃ (s : α → Bool) (S : α → ℕ) (τ : α → ℕ)
      (sys : α → MeanFieldControlSystem) (φ : α → ℝ → ℝ → ℝ)
      (μ : α → ℝ → MeasureTheory.Measure ℝ) (aStar : α → ℝ → ℝ → ℝ) (ε : ℕ → ℝ),
    Turing.MultiTapeTM.ComputableInO s enc Turing.MultiTapeTM.encBool
      (fun a ↦ T (enc a).length) S ∧
    (∀ a : α, 1 ≤ τ a ∧ τ a ≤ T (enc a).length + 1 ∧ (sys a).horizon = (τ a : ℝ)) ∧
    (∀ a : α, (sys a).IsMeanFieldEquilibrium (φ a) (μ a) (aStar a) ∧
      μ a (sys a).horizon = MeasureTheory.Measure.dirac (boolToReal (s a))) ∧
    IsVanishingSchedule ε ∧
    ∀ a : α, TauCeti.wassersteinEDist 1 (μ a (sys a).horizon)
      (MeasureTheory.Measure.dirac (truthReal L a)) ≤ ENNReal.ofReal (ε (enc a).length)}

/-- **Definition 3.2 (`MeanFieldP`, `main.tex:166`)**: deterministic polynomial-relaxation
mean-field complexity class `⋃_k ℰ_{n^k}`. -/
def MeanFieldP {α : Type} (enc : α ↪ List Bool) : Set (Set α) :=
  ⋃ k : ℕ, MeanFieldTimeClass enc (fun n ↦ n ^ k)

/-- **Definition 3.2 (`MeanFieldNP`, `main.tex:167`)**: existential witness-flow polynomial
mean-field complexity class. -/
def MeanFieldNP {α : Type} (enc : α ↪ List Bool) : Set (Set α) :=
  {L : Set α | ∃ (p : Polynomial ℕ) (V : α × List Bool → Bool) (B : Set α)
      (k : ℕ) (τ : α → ℕ) (sys : α → MeanFieldControlSystem) (φ : α → ℝ → ℝ → ℝ)
      (μ : α → ℝ → MeasureTheory.Measure ℝ) (aStar : α → ℝ → ℝ → ℝ) (ε : ℕ → ℝ),
    Turing.MultiTapeTM.ComputableInPolyTime V
      (Turing.MultiTapeTM.encPair enc Turing.MultiTapeTM.encBits)
      Turing.MultiTapeTM.encBool ∧
    Cslib.Complexity.IsVerifier enc p V B ∧
    (∀ a : α, 1 ≤ τ a ∧ τ a ≤ (enc a).length ^ k + 1 ∧ (sys a).horizon = (τ a : ℝ)) ∧
    (∀ a : α, (sys a).IsMeanFieldEquilibrium (φ a) (μ a) (aStar a) ∧
      μ a (sys a).horizon = MeasureTheory.Measure.dirac (truthReal B a)) ∧
    IsVanishingSchedule ε ∧
    ∀ a : α, TauCeti.wassersteinEDist 1 (μ a (sys a).horizon)
      (MeasureTheory.Measure.dirac (truthReal L a)) ≤ ENNReal.ofReal (ε (enc a).length)}

/-- `MeanFieldP enc` coincides with `Cslib.Complexity.P enc`. -/
theorem meanFieldP_eq_P {α : Type} (enc : α ↪ List Bool) :
    MeanFieldP enc = Cslib.Complexity.P enc := by
  ext L
  constructor
  · intro hL
    rw [MeanFieldP, Set.mem_iUnion] at hL
    rcases hL with ⟨k, s, S, τ, sys, φ, μ, aStar, ε, hs, _, heq_sys, hε, hwass⟩
    have hs_dtime : {a : α | s a = true} ∈ Cslib.Complexity.DTIME enc (fun n ↦ n ^ k) :=
      Cslib.Complexity.setOf_mem_DTIME_of_computableInO hs (fun _ ↦ le_rfl)
    have hs_P : {a : α | s a = true} ∈ Cslib.Complexity.P enc :=
      Cslib.Complexity.mem_P_iff_exists_mem_DTIME.mpr ⟨k, hs_dtime⟩
    obtain ⟨N₀, hN₀⟩ := hε.exists_lt_one
    refine mem_P_of_eventually_length hs_P (N₀ := N₀) fun a ha ↦ ?_
    have hw := hwass a
    rw [(heq_sys a).2, TauCeti.wassersteinEDist_dirac_dirac one_ne_zero, edist_dist] at hw
    have hdist_le : dist (boolToReal (s a)) (truthReal L a) ≤ max (ε (enc a).length) 0 := by
      rw [← ENNReal.ofReal_le_ofReal_iff (le_max_right _ _), ENNReal.ofReal_max]
      exact hw.trans (le_max_left _ _)
    have hlt : dist (boolToReal (s a)) (boolToReal (Turing.MultiTapeTM.indicator L a)) < 1 := by
      rw [← truthReal_eq]
      exact lt_of_le_of_lt hdist_le (max_lt (hN₀ (enc a).length ha) zero_lt_one)
    have heq : s a = Turing.MultiTapeTM.indicator L a :=
      eq_of_dist_boolToReal_lt_one hlt
    simp only [Set.mem_ofPred_eq, heq, indicator_eq_true_iff]
  · intro hL
    obtain ⟨k, hk⟩ := Cslib.Complexity.mem_P_iff_exists_mem_DTIME.mp hL
    have hind := Cslib.Complexity.computableInO_indicator_of_mem_DTIME hk
    rw [MeanFieldP, Set.mem_iUnion]
    let τ : α → ℕ := fun a ↦ (enc a).length ^ k + 1
    have hτ_pos : ∀ a : α, (0 : ℝ) < (τ a : ℝ) := fun a ↦ by positivity
    refine ⟨k, Turing.MultiTapeTM.indicator L, fun a ↦ (enc a).length ^ k, τ,
      fun a ↦ transportControlSystem (τ a) (hτ_pos a) (truthReal L a),
      fun a ↦ transportValueFun (τ a) (truthReal L a),
      fun a ↦ transportMeasureFlow (τ a) (truthReal L a),
      fun a _ _ ↦ truthReal L a, fun _ ↦ 0, hind, ?_, ?_, isVanishingSchedule_zero, ?_⟩
    · intro a
      exact ⟨Nat.succ_pos _, le_rfl, rfl⟩
    · intro a
      refine ⟨transportControlSystem_isMeanFieldEquilibrium (τ a) (hτ_pos a) (truthReal L a), ?_⟩
      rw [transportControlSystem_horizon, ← truthReal_eq]
      exact transportMeasureFlow_terminal (τ a) (hτ_pos a) (truthReal L a)
    · intro a
      dsimp only
      rw [transportControlSystem_horizon,
        transportMeasureFlow_terminal (τ a) (hτ_pos a) (truthReal L a),
        TauCeti.wassersteinEDist_dirac_dirac one_ne_zero, edist_self, ENNReal.ofReal_zero]

/-- `MeanFieldNP enc` coincides with `Cslib.Complexity.NP enc`. -/
theorem meanFieldNP_eq_NP {α : Type} (enc : α ↪ List Bool) :
    MeanFieldNP enc = Cslib.Complexity.NP enc := by
  ext L
  constructor
  · rintro ⟨p, V, B, k, τ, sys, φ, μ, aStar, ε, hV_poly, hVer, _, heq_sys, hε, hwass⟩
    have hB_NP : B ∈ Cslib.Complexity.NP enc :=
      Cslib.Complexity.mem_NP.mpr ⟨p, V, hV_poly, hVer⟩
    obtain ⟨N₀, hN₀⟩ := hε.exists_lt_one
    refine mem_NP_of_eventually_length hB_NP (N₀ := N₀) fun a ha ↦ ?_
    have hw := hwass a
    rw [(heq_sys a).2, TauCeti.wassersteinEDist_dirac_dirac one_ne_zero, edist_dist] at hw
    have hdist_le : dist (truthReal B a) (truthReal L a) ≤ max (ε (enc a).length) 0 := by
      rw [← ENNReal.ofReal_le_ofReal_iff (le_max_right _ _), ENNReal.ofReal_max]
      exact hw.trans (le_max_left _ _)
    have hlt : dist (boolToReal (Turing.MultiTapeTM.indicator B a))
        (boolToReal (Turing.MultiTapeTM.indicator L a)) < 1 := by
      rw [← truthReal_eq, ← truthReal_eq]
      exact lt_of_le_of_lt hdist_le (max_lt (hN₀ (enc a).length ha) zero_lt_one)
    have heq : Turing.MultiTapeTM.indicator B a = Turing.MultiTapeTM.indicator L a :=
      eq_of_dist_boolToReal_lt_one hlt
    rw [← indicator_eq_true_iff (L := L), ← indicator_eq_true_iff (L := B)]
    exact Iff.of_eq (congrArg (· = true) heq.symm)
  · intro hL
    obtain ⟨p, V, hV_poly, hVer⟩ := Cslib.Complexity.mem_NP.mp hL
    refine ⟨p, V, L, 0, fun _ ↦ 1,
      fun a ↦ transportControlSystem 1 zero_lt_one (truthReal L a),
      fun a ↦ transportValueFun 1 (truthReal L a),
      fun a ↦ transportMeasureFlow 1 (truthReal L a),
      fun a _ _ ↦ truthReal L a, fun _ ↦ 0, hV_poly, hVer, ?_, ?_, isVanishingSchedule_zero, ?_⟩
    · intro a
      exact ⟨le_rfl, by simp, by simp⟩
    · intro a
      refine ⟨transportControlSystem_isMeanFieldEquilibrium 1 zero_lt_one (truthReal L a), ?_⟩
      rw [transportControlSystem_horizon]
      exact transportMeasureFlow_terminal 1 zero_lt_one (truthReal L a)
    · intro a
      dsimp only
      rw [transportControlSystem_horizon,
        transportMeasureFlow_terminal 1 zero_lt_one (truthReal L a),
        TauCeti.wassersteinEDist_dirac_dirac one_ne_zero, edist_self, ENNReal.ofReal_zero]

end EnergyAndComplexity

section WassersteinReformulation

/-- Deterministic polynomial-time mean-field equilibrium family `ℰ_P` (`main.tex:176`). -/
structure DetMeanFieldFamily {α : Type} (enc : α ↪ List Bool) where
  /-- Underlying deterministic polynomial-time strategy `s : α → Bool`. -/
  strategy : α → Bool
  /-- Polynomial-time computability witness for `strategy`. -/
  polyTime : Turing.MultiTapeTM.ComputableInPolyTime strategy enc Turing.MultiTapeTM.encBool
  /-- Per-instance control system. -/
  sys : α → MeanFieldControlSystem
  /-- Per-instance HJB value function. -/
  valueFun : α → ℝ → ℝ → ℝ
  /-- Per-instance Fokker–Planck measure flow. -/
  flow : α → ℝ → MeasureTheory.Measure ℝ
  /-- Per-instance optimal feedback control. -/
  control : α → ℝ → ℝ → ℝ
  /-- Self-consistent mean-field equilibrium proof on every instance. -/
  isEquilibrium : ∀ a : α, (sys a).IsMeanFieldEquilibrium (valueFun a) (flow a) (control a)
  /-- Terminal distribution equals `δ_{boolToReal (strategy a)}`. -/
  terminal_eq : ∀ a : α,
    flow a (sys a).horizon = MeasureTheory.Measure.dirac (boolToReal (strategy a))

/-- Terminal equilibrium measure `ℰ_P(a) ∈ 𝒫(ℝ)` of a deterministic mean-field family. -/
noncomputable def DetMeanFieldFamily.eqMeasure {α : Type} {enc : α ↪ List Bool}
    (E : DetMeanFieldFamily enc) (a : α) : MeasureTheory.Measure ℝ :=
  E.flow a (E.sys a).horizon

@[simp]
theorem DetMeanFieldFamily.eqMeasure_eq {α : Type} {enc : α ↪ List Bool}
    (E : DetMeanFieldFamily enc) (a : α) :
    E.eqMeasure a = MeasureTheory.Measure.dirac (boolToReal (E.strategy a)) :=
  E.terminal_eq a

/-- Existential witness-verified polynomial-time mean-field equilibrium family `ℰ_{NP}`
(`main.tex:176`). -/
structure ExistMeanFieldFamily {α : Type} (enc : α ↪ List Bool) where
  /-- Verified `NP` language. -/
  lang : Set α
  /-- Polynomial witness length bound. -/
  poly : Polynomial ℕ
  /-- Polynomial-time verifier `V`. -/
  verifier : α × List Bool → Bool
  /-- Polynomial-time computability of `verifier`. -/
  verifier_polyTime : Turing.MultiTapeTM.ComputableInPolyTime verifier
    (Turing.MultiTapeTM.encPair enc Turing.MultiTapeTM.encBits) Turing.MultiTapeTM.encBool
  /-- Verification correctness for `lang`. -/
  isVerifier : Cslib.Complexity.IsVerifier enc poly verifier lang
  /-- Per-instance control system. -/
  sys : α → MeanFieldControlSystem
  /-- Per-instance HJB value function. -/
  valueFun : α → ℝ → ℝ → ℝ
  /-- Per-instance Fokker–Planck measure flow. -/
  flow : α → ℝ → MeasureTheory.Measure ℝ
  /-- Per-instance optimal feedback control. -/
  control : α → ℝ → ℝ → ℝ
  /-- Self-consistent mean-field equilibrium proof on every instance. -/
  isEquilibrium : ∀ a : α, (sys a).IsMeanFieldEquilibrium (valueFun a) (flow a) (control a)
  /-- Terminal distribution equals `δ_{truthReal lang a}`. -/
  terminal_eq : ∀ a : α,
    flow a (sys a).horizon = MeasureTheory.Measure.dirac (truthReal lang a)

/-- Terminal equilibrium measure `ℰ_{NP}(a) ∈ 𝒫(ℝ)` of an existential mean-field family. -/
noncomputable def ExistMeanFieldFamily.eqMeasure {α : Type} {enc : α ↪ List Bool}
    (E : ExistMeanFieldFamily enc) (a : α) : MeasureTheory.Measure ℝ :=
  E.flow a (E.sys a).horizon

@[simp]
theorem ExistMeanFieldFamily.eqMeasure_eq {α : Type} {enc : α ↪ List Bool}
    (E : ExistMeanFieldFamily enc) (a : α) :
    E.eqMeasure a = MeasureTheory.Measure.dirac (truthReal E.lang a) :=
  E.terminal_eq a

/-- Canonical deterministic mean-field equilibrium family associated to a polynomial-time
strategy `s : α → Bool`. -/
noncomputable def detMeanFieldFamilyOfStrategy {α : Type} {enc : α ↪ List Bool}
    (s : α → Bool)
    (hs : Turing.MultiTapeTM.ComputableInPolyTime s enc Turing.MultiTapeTM.encBool) :
    DetMeanFieldFamily enc where
  strategy := s
  polyTime := hs
  sys a := transportControlSystem 1 zero_lt_one (boolToReal (s a))
  valueFun a := transportValueFun 1 (boolToReal (s a))
  flow a := transportMeasureFlow 1 (boolToReal (s a))
  control a _ _ := boolToReal (s a)
  isEquilibrium a :=
    transportControlSystem_isMeanFieldEquilibrium 1 zero_lt_one (boolToReal (s a))
  terminal_eq a := transportMeasureFlow_terminal 1 zero_lt_one (boolToReal (s a))

@[simp]
theorem detMeanFieldFamilyOfStrategy_strategy {α : Type} {enc : α ↪ List Bool}
    (s : α → Bool)
    (hs : Turing.MultiTapeTM.ComputableInPolyTime s enc Turing.MultiTapeTM.encBool) :
    (detMeanFieldFamilyOfStrategy s hs).strategy = s := by
  rfl

/-- Canonical existential mean-field equilibrium family associated to `L ∈ Cslib.Complexity.NP enc`
with verifier `(p, V)`. -/
noncomputable def existMeanFieldFamilyOfVerifier {α : Type} {enc : α ↪ List Bool}
    (L : Set α) (p : Polynomial ℕ) (V : α × List Bool → Bool)
    (hV : Turing.MultiTapeTM.ComputableInPolyTime V
      (Turing.MultiTapeTM.encPair enc Turing.MultiTapeTM.encBits) Turing.MultiTapeTM.encBool)
    (hVer : Cslib.Complexity.IsVerifier enc p V L) :
    ExistMeanFieldFamily enc where
  lang := L
  poly := p
  verifier := V
  verifier_polyTime := hV
  isVerifier := hVer
  sys a := transportControlSystem 1 zero_lt_one (truthReal L a)
  valueFun a := transportValueFun 1 (truthReal L a)
  flow a := transportMeasureFlow 1 (truthReal L a)
  control a _ _ := truthReal L a
  isEquilibrium a :=
    transportControlSystem_isMeanFieldEquilibrium 1 zero_lt_one (truthReal L a)
  terminal_eq a := transportMeasureFlow_terminal 1 zero_lt_one (truthReal L a)

@[simp]
theorem existMeanFieldFamilyOfVerifier_lang {α : Type} {enc : α ↪ List Bool}
    (L : Set α) (p : Polynomial ℕ) (V : α × List Bool → Bool)
    (hV : Turing.MultiTapeTM.ComputableInPolyTime V
      (Turing.MultiTapeTM.encPair enc Turing.MultiTapeTM.encBits) Turing.MultiTapeTM.encBool)
    (hVer : Cslib.Complexity.IsVerifier enc p V L) :
    (existMeanFieldFamilyOfVerifier L p V hV hVer).lang = L := by
  rfl

/-- **Theorem 3.3 (`Equilibrium Reformulation of P = NP`, `main.tex:175-183`)**:
`Cslib.Complexity.P enc = Cslib.Complexity.NP enc` holds if and only if every existential
mean-field equilibrium family `ℰ_{NP}` can be approximated in `1`-Wasserstein distance
(`TauCeti.wassersteinEDist 1`) by a deterministic polynomial-time mean-field equilibrium family
`ℰ_P` within a polynomially vanishing error schedule `ε(n) → 0`. -/
theorem meanField_P_eq_NP_iff_wasserstein {α : Type} (enc : α ↪ List Bool) :
    Cslib.Complexity.P enc = Cslib.Complexity.NP enc ↔
      ∀ E_NP : ExistMeanFieldFamily enc,
        ∃ (E_P : DetMeanFieldFamily enc) (ε : ℕ → ℝ),
          IsPolyVanishingSchedule ε ∧
          ∀ a : α, TauCeti.wassersteinEDist 1 (E_P.eqMeasure a) (E_NP.eqMeasure a) ≤
            ENNReal.ofReal (ε (enc a).length) := by
  constructor
  · intro heq E_NP
    have hL_NP : E_NP.lang ∈ Cslib.Complexity.NP enc :=
      Cslib.Complexity.mem_NP.mpr ⟨E_NP.poly, E_NP.verifier, E_NP.verifier_polyTime,
        E_NP.isVerifier⟩
    rw [← heq] at hL_NP
    obtain ⟨s, hs_poly, hs_iff⟩ := Cslib.Complexity.mem_P.mp hL_NP
    refine ⟨detMeanFieldFamilyOfStrategy s hs_poly, fun _ ↦ 0, isPolyVanishingSchedule_zero,
      fun a ↦ ?_⟩
    have hs_eq : s a = Turing.MultiTapeTM.indicator E_NP.lang a := by
      have h1 := hs_iff a
      have h2 := indicator_eq_true_iff (L := E_NP.lang) (a := a)
      cases hs : s a <;> cases hi : Turing.MultiTapeTM.indicator E_NP.lang a <;> simp_all
    rw [DetMeanFieldFamily.eqMeasure_eq, ExistMeanFieldFamily.eqMeasure_eq,
      detMeanFieldFamilyOfStrategy_strategy, hs_eq, ← truthReal_eq,
      TauCeti.wassersteinEDist_dirac_dirac one_ne_zero, edist_self, ENNReal.ofReal_zero]
  · intro happrox
    apply Set.Subset.antisymm Cslib.Complexity.P_subset_NP
    intro L hL_NP
    obtain ⟨p, V, hV_poly, hVer⟩ := Cslib.Complexity.mem_NP.mp hL_NP
    let E_NP := existMeanFieldFamilyOfVerifier L p V hV_poly hVer
    obtain ⟨E_P, ε, hε_poly, hwass⟩ := happrox E_NP
    obtain ⟨N₀, hN₀⟩ := hε_poly.isVanishingSchedule.exists_lt_one
    have hs_P : {a : α | E_P.strategy a = true} ∈ Cslib.Complexity.P enc :=
      Cslib.Complexity.mem_P.mpr ⟨E_P.strategy, E_P.polyTime, fun _ ↦ Iff.rfl⟩
    refine mem_P_of_eventually_length hs_P (N₀ := N₀) fun a ha ↦ ?_
    have hw := hwass a
    rw [DetMeanFieldFamily.eqMeasure_eq, ExistMeanFieldFamily.eqMeasure_eq,
      existMeanFieldFamilyOfVerifier_lang, TauCeti.wassersteinEDist_dirac_dirac one_ne_zero,
      edist_dist] at hw
    have hdist_le : dist (boolToReal (E_P.strategy a)) (truthReal L a) ≤
        max (ε (enc a).length) 0 := by
      rw [← ENNReal.ofReal_le_ofReal_iff (le_max_right _ _), ENNReal.ofReal_max]
      exact hw.trans (le_max_left _ _)
    have hlt : dist (boolToReal (E_P.strategy a))
        (boolToReal (Turing.MultiTapeTM.indicator L a)) < 1 := by
      rw [← truthReal_eq]
      exact lt_of_le_of_lt hdist_le (max_lt (hN₀ (enc a).length ha) zero_lt_one)
    have heq : E_P.strategy a = Turing.MultiTapeTM.indicator L a :=
      eq_of_dist_boolToReal_lt_one hlt
    simp only [Set.mem_ofPred_eq, heq, indicator_eq_true_iff]

/-- Non-vacuity witness for Section 3: non-stationary `IsMeanFieldEquilibrium` on `[0, 1]`
transporting `δ_0` to `δ_1` with strictly positive initial energy `1 > 0`, vanishing terminal
`1`-Wasserstein error, and membership of `nonEmptyBitsLanguage` in `MeanFieldP encBits`. -/
theorem nonvacuity_section3_transport_and_complexity :
    (transportControlSystem 1 zero_lt_one 1).IsMeanFieldEquilibrium
      (transportValueFun 1 1) (transportMeasureFlow 1 1) (fun _ _ ↦ 1) ∧
    TauCeti.wassersteinEDist 1 (transportMeasureFlow 1 1 0)
      (MeasureTheory.Measure.dirac 1) = 1 ∧
    TauCeti.wassersteinEDist 1 (transportMeasureFlow 1 1 1)
      (MeasureTheory.Measure.dirac 1) = 0 ∧
    nonEmptyBitsLanguage ∈ MeanFieldP Turing.MultiTapeTM.encBits := by
  refine ⟨transportControlSystem_isMeanFieldEquilibrium 1 zero_lt_one 1, ?_, ?_, ?_⟩
  · rw [transportMeasureFlow_wasserstein_one 1 1 0]
    norm_num
  · rw [transportMeasureFlow_terminal 1 zero_lt_one 1,
      TauCeti.wassersteinEDist_dirac_dirac one_ne_zero, edist_self]
  · rw [meanFieldP_eq_P]
    exact nonEmptyBitsLanguage_mem_P

end WassersteinReformulation

end Papers.arxiv_2511_00058
