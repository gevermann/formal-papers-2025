module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antonio Baeza, Pep Mulet, David Zorío,
   "High Order Weighted Extrapolation for Boundary Conditions for Finite Difference Methods on
   Complex Domains with Cartesian Meshes", arXiv:2501.17106 (arXiv:2501.17106v1),
   https://arxiv.org/abs/2501.17106, DOI: https://doi.org/10.1007/s10915-016-0188-7. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.Analysis.PDE.ConservationLaw
public import PaperLib.NumericalAnalysis.FiniteVolume.WeakConservation
public import PaperLib.NumericalAnalysis.TimeIntegration.RungeKutta

import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# 2D Conservation Law Systems, Scalar Advection, Carpenter RK3 Stages, and Burgers

Formalization of the general 2D conservation law formulation (Section 2) and the scalar 1D/2D
linear advection, Carpenter RK3-TVD boundary stages, and 1D inviscid Burgers benchmark equations
(Sections 5.1.1, 5.1.2, and 5.2.1 of `arXiv:2501.17106v1`, Baeza–Mulet–Zorío) under standard Lean
axioms, reusing `NumericalAnalysis.FiniteVolume.IsWeakConservationSolution`,
`NumericalAnalysis.shuOsherStages`, and `TauCeti.PDE.burgersFlux`.

## Main declarations

- **Section 2 conservation laws**: `IsClassicalConservation2D`,
  `isWeakConservationSolution_of_isClassicalConservation2D`
- **Section 5.1.1 1D advection & Carpenter RK3 stages**: `advection1DSol`, `advection1DSol_weak`,
  `advection1DResolution`, `advection1DStepSize`, `advection1DReducedCFL`, `rk3BoundaryStages`,
  `rk3BoundaryStages_recombination`, `shuOsherStages_linear_eq_rk3BoundaryStages`,
  `shuOsherStages_three_linear_eq_taylor`, `shuOsherRK3_linear_abs_stability`
- **Section 5.1.2 1D Burgers**: `burgers1DInitial`, `burgers1D_charJacobian_pos`,
  `burgers1D_charMap_strictMono`, `burgers1D_characteristic_pde`,
  `burgers1D_rankineHugoniot`, `burgers1D_strictLaxShock_iff`
- **Section 5.2.1 2D advection**: `advection2DSol`, `squareDomain2D`, `isOpen_squareDomain2D`,
  `isBounded_squareDomain2D`, `advection2DSol_pde`, `advection2DSol_classical_on`,
  `advection2DSol_classical`, `advection2DSol_weak`, `isAdvection2DInflow`,
  `squareDomain2D_inflow_partition`, `advection2DSol_along_char`,
  `advection2D_char_mem_of_inflow`, `advection2D_char_notMem_of_outflow`, `complexDomain2D`,
  `complexDomain2D_subset_squareDomain2D`, `origin_mem_complexDomain2D`, `isOpen_complexDomain2D`,
  `isBounded_complexDomain2D`, `advection2DSol_classical_complexDomain`,
  `complexDomain2D_inflow_partition`

## Source correspondence

- `weights_open.tex` (`arXiv:2501.17106v1`):
  Section 2, Section 5.1.1,
  Section 5.1.2, and Section 5.2.1.

## Formalization Notes

None.
-/

public section

open MeasureTheory PaperLib.NumericalAnalysis Set Filter Topology

namespace Papers.arxiv_2501_17106

/-! ### 1. Classical 2D Conservation Law Systems and Weak-Solution Bridge -/

section Conservation2D

/-- Classical solution predicate for $\partial_t u + \partial_x f(u) + \partial_y g(u) = 0$ on
`(0, ∞) × Ω`: `u` is jointly differentiable on `Set.Ioi 0 ×ˢ Ω`, the composed flux slices are
differentiable along coordinate lines, and `∂_t u_i + ∂_x (f(u)_i) + ∂_y (g(u)_i) = 0` holds for
every `i : Fin m`. -/
def IsClassicalConservation2D {m : ℕ} (Ω : Set (Fin 2 → ℝ))
    (f g : (Fin m → ℝ) → (Fin m → ℝ)) (u : ℝ → (Fin 2 → ℝ) → (Fin m → ℝ)) : Prop :=
  ∀ t ∈ Set.Ioi (0 : ℝ), ∀ p ∈ Ω,
    DifferentiableAt ℝ (Function.uncurry u) (t, p) ∧
    ∀ i : Fin m,
      DifferentiableAt ℝ (fun ξ ↦ f (u t (Function.update p 0 ξ)) i) (p 0) ∧
      DifferentiableAt ℝ (fun η ↦ g (u t (Function.update p 1 η)) i) (p 1) ∧
      deriv (fun s ↦ u s p i) t +
        deriv (fun ξ ↦ f (u t (Function.update p 0 ξ)) i) (p 0) +
        deriv (fun η ↦ g (u t (Function.update p 1 η)) i) (p 1) = 0

theorem isClassicalConservation2D_def {m : ℕ} (Ω : Set (Fin 2 → ℝ))
    (f g : (Fin m → ℝ) → (Fin m → ℝ)) (u : ℝ → (Fin 2 → ℝ) → (Fin m → ℝ)) :
    IsClassicalConservation2D Ω f g u =
      (∀ t ∈ Set.Ioi (0 : ℝ), ∀ p ∈ Ω,
        DifferentiableAt ℝ (Function.uncurry u) (t, p) ∧
        ∀ i : Fin m,
          DifferentiableAt ℝ (fun ξ ↦ f (u t (Function.update p 0 ξ)) i) (p 0) ∧
          DifferentiableAt ℝ (fun η ↦ g (u t (Function.update p 1 η)) i) (p 1) ∧
          deriv (fun s ↦ u s p i) t +
            deriv (fun ξ ↦ f (u t (Function.update p 0 ξ)) i) (p 0) +
            deriv (fun η ↦ g (u t (Function.update p 1 η)) i) (p 1) = 0) := by
  rfl

@[simp, grind =]
theorem isClassicalConservation2D_iff {m : ℕ} {Ω : Set (Fin 2 → ℝ)}
    {f g : (Fin m → ℝ) → (Fin m → ℝ)} {u : ℝ → (Fin 2 → ℝ) → (Fin m → ℝ)} :
    IsClassicalConservation2D Ω f g u ↔
      ∀ t ∈ Set.Ioi (0 : ℝ), ∀ p ∈ Ω,
        DifferentiableAt ℝ (Function.uncurry u) (t, p) ∧
        ∀ i : Fin m,
          DifferentiableAt ℝ (fun ξ ↦ f (u t (Function.update p 0 ξ)) i) (p 0) ∧
          DifferentiableAt ℝ (fun η ↦ g (u t (Function.update p 1 η)) i) (p 1) ∧
          deriv (fun s ↦ u s p i) t +
            deriv (fun ξ ↦ f (u t (Function.update p 0 ξ)) i) (p 0) +
            deriv (fun η ↦ g (u t (Function.update p 1 η)) i) (p 1) = 0 := by
  rfl

/-- Constant states are classical solutions of any 2D conservation law on any domain `Ω`. -/
theorem isClassicalConservation2D_const {m : ℕ} (Ω : Set (Fin 2 → ℝ))
    (f g : (Fin m → ℝ) → (Fin m → ℝ)) (c : Fin m → ℝ) :
    IsClassicalConservation2D Ω f g (fun _ _ ↦ c) := fun _ _ _ _ ↦
  ⟨differentiableAt_const c, fun _ ↦ by simp⟩

/-- Non-tautology witness: `u(t, p, 0) = t` is not a classical conservation solution under zero
fluxes on `ℝ²`. -/
theorem not_isClassicalConservation2D_time_linear :
    ¬ IsClassicalConservation2D Set.univ (fun _ : Fin 1 → ℝ ↦ 0)
      (fun _ : Fin 1 → ℝ ↦ 0) (fun t _ _ ↦ t) := fun hsol ↦ by
  have h1 := ((hsol 1 zero_lt_one 0 (Set.mem_univ 0)).2 0).2.2
  simp at h1

private lemma hasDerivAt_update_coord {d : ℕ} (p : Fin d → ℝ) (i : Fin d) :
    HasDerivAt (fun r : ℝ ↦ Function.update p i r) (Pi.single i 1) (p i) := by
  rw [hasDerivAt_pi]; intro j
  by_cases hj : j = i
  · subst hj; simpa [Function.update_self, Pi.single_eq_same] using hasDerivAt_id' (p j)
  · simpa [Function.update_of_ne hj, Pi.single_eq_of_ne hj] using hasDerivAt_const (p i) (p j)

private lemma hasDerivAt_scalar_flux_slice {F : ℝ → ℝ} {u : ℝ → (Fin 2 → ℝ) → ℝ}
    (hF : ContDiff ℝ 1 F) (hu : ContDiff ℝ 1 (Function.uncurry u))
    (t : ℝ) (p : Fin 2 → ℝ) (i : Fin 2) :
    HasDerivAt (fun r ↦ F (u t (Function.update p i r)))
      (deriv F (u t p) * fderiv ℝ (Function.uncurry u) (t, p) (0, Pi.single i 1)) (p i) := by
  have hu_p : HasFDerivAt (Function.uncurry u) (fderiv ℝ (Function.uncurry u) (t, p))
      (t, Function.update p i (p i)) := by
    simpa [Function.update_eq_self] using (hu.differentiable one_ne_zero (t, p)).hasFDerivAt
  have hu_r : HasDerivAt (fun r ↦ u t (Function.update p i r))
      (fderiv ℝ (Function.uncurry u) (t, p) (0, Pi.single i 1)) (p i) := by
    change HasDerivAt (Function.uncurry u ∘ fun x ↦ (t, Function.update p i x)) _ (p i)
    exact hu_p.comp_hasDerivAt (p i)
      ((hasDerivAt_const (p i) t).prodMk (hasDerivAt_update_coord p i))
  have hF' : HasDerivAt F (deriv F (u t p)) (u t (Function.update p i (p i))) := by
    simpa [Function.update_eq_self] using (hF.differentiable one_ne_zero (u t p)).hasDerivAt
  exact hF'.comp (p i) hu_r

/-- Classical-to-weak soundness for 2D scalar conservation laws: if `f, g : ℝ → ℝ` are $C^1$,
`u` is globally $C^1$ with initial datum `u 0 = u₀`, and `u` satisfies `IsClassicalConservation2D`
on `(0, ∞) × ℝ²`, then `u` satisfies `NumericalAnalysis.FiniteVolume.IsWeakConservationSolution`. -/
theorem isWeakConservationSolution_of_isClassicalConservation2D
    {f g : ℝ → ℝ} (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g)
    {u₀ : (Fin 2 → ℝ) → ℝ} {u : ℝ → (Fin 2 → ℝ) → ℝ}
    (hu : ContDiff ℝ 1 (Function.uncurry u)) (hu₀ : u 0 = u₀)
    (hsol : IsClassicalConservation2D Set.univ
      (fun v _ ↦ f (v 0)) (fun v _ ↦ g (v 0)) (fun t p (_ : Fin 1) ↦ u t p)) :
    FiniteVolume.IsWeakConservationSolution
      (fun v i ↦ if i = 0 then f v else g v) u₀ u := by
  subst hu₀
  let F : ℝ → Fin 2 → ℝ := fun v i ↦ if i = 0 then f v else g v
  have hF : ContDiff ℝ 1 F := by
    rw [contDiff_pi]; intro i; fin_cases i
    · simpa [F] using hf
    · simpa [F] using hg
  refine FiniteVolume.isWeakConservationSolution_of_classical hF hu fun t ht p ↦ ?_
  let G : ℝ → ℝ := fun s ↦
    deriv (fun r ↦ u r p) s +
      ∑ i : Fin 2, deriv (fun r ↦ F (u s (Function.update p i r)) i) (p i)
  change G t = 0
  have hGt_eq : ∀ s : ℝ, G s =
      fderiv ℝ (Function.uncurry u) (s, p) (1, 0) +
        deriv f (u s p) * fderiv ℝ (Function.uncurry u) (s, p) (0, Pi.single 0 1) +
        deriv g (u s p) * fderiv ℝ (Function.uncurry u) (s, p) (0, Pi.single 1 1) := fun s ↦ by
    have hdt : HasDerivAt (fun r ↦ u r p) (fderiv ℝ (Function.uncurry u) (s, p) (1, 0)) s := by
      change HasDerivAt (Function.uncurry u ∘ fun x ↦ (x, p)) _ s
      exact ((hu.differentiable one_ne_zero (s, p)).hasFDerivAt).comp_hasDerivAt s
        ((hasDerivAt_id' s).prodMk (hasDerivAt_const s p))
    have hdx := hasDerivAt_scalar_flux_slice hf hu s p 0
    have hdy := hasDerivAt_scalar_flux_slice hg hu s p 1
    have hsum : ∑ i : Fin 2, deriv (fun r ↦ F (u s (Function.update p i r)) i) (p i) =
        deriv f (u s p) * fderiv ℝ (Function.uncurry u) (s, p) (0, Pi.single 0 1) +
          deriv g (u s p) * fderiv ℝ (Function.uncurry u) (s, p) (0, Pi.single 1 1) := by
      rw [Fin.sum_univ_two]; simp [F, hdx.deriv, hdy.deriv]
    dsimp only [G]
    rw [hdt.deriv, hsum]; ring
  have hG_cont : Continuous G := by
    rw [show G = fun s ↦ fderiv ℝ (Function.uncurry u) (s, p) (1, 0) +
        deriv f (u s p) * fderiv ℝ (Function.uncurry u) (s, p) (0, Pi.single 0 1) +
        deriv g (u s p) * fderiv ℝ (Function.uncurry u) (s, p) (0, Pi.single 1 1) from
      funext hGt_eq]
    have hfd_cont : ∀ v : ℝ × (Fin 2 → ℝ),
        Continuous (fun s : ℝ ↦ fderiv ℝ (Function.uncurry u) (s, p) v) := fun v ↦
      ((hu.continuous_fderiv one_ne_zero).comp (continuous_id.prodMk continuous_const)).clm_apply
        continuous_const
    have hu_t_cont : Continuous (fun s : ℝ ↦ u s p) :=
      hu.continuous.comp (continuous_id.prodMk continuous_const)
    exact ((hfd_cont (1, 0)).add ((hf.continuous_deriv le_rfl).comp hu_t_cont |>.mul
      (hfd_cont (0, Pi.single 0 1)))).add
      ((hg.continuous_deriv le_rfl).comp hu_t_cont |>.mul (hfd_cont (0, Pi.single 1 1)))
  have hG_pos : ∀ s ∈ Set.Ioi (0 : ℝ), G s = 0 := fun s hs ↦ by
    have hpde := ((hsol s hs p (Set.mem_univ p)).2 0).2.2
    have hsum : ∑ i : Fin 2, deriv (fun r ↦ F (u s (Function.update p i r)) i) (p i) =
        deriv (fun ξ ↦ f (u s (Function.update p 0 ξ))) (p 0) +
          deriv (fun η ↦ g (u s (Function.update p 1 η))) (p 1) := by
      rw [Fin.sum_univ_two]; simp [F]
    dsimp only [G]
    linarith [hpde, hsum]
  have ht_cl : t ∈ closure (Set.Ioi (0 : ℝ)) := by simpa [closure_Ioi] using ht
  exact (isClosed_singleton (x := (0 : ℝ))).preimage hG_cont |>.closure_subset_iff.mpr hG_pos ht_cl

end Conservation2D

/-! ### 2. 1D Linear Advection Benchmark and Carpenter RK3 Boundary Stages -/

section Advection1D

/-- Exact $\mathcal{C}^\infty$ solution $u(x, t) = 0.25 + 0.5\sin(\pi(x - t))$ for 1D advection. -/
noncomputable def advection1DSol (x t : ℝ) : ℝ :=
  1 / 4 + (1 / 2) * Real.sin (Real.pi * (x - t))

theorem advection1DSol_def (x t : ℝ) :
    advection1DSol x t = 1 / 4 + (1 / 2) * Real.sin (Real.pi * (x - t)) := by rfl

@[simp, grind =] theorem advection1DSol_ic (x : ℝ) :
    advection1DSol x 0 = 1 / 4 + (1 / 2) * Real.sin (Real.pi * x) := by
  simp [advection1DSol_def]

@[simp, grind =] theorem advection1DSol_inflow_bc (t : ℝ) :
    advection1DSol (-1) t = 1 / 4 - (1 / 2) * Real.sin (Real.pi * (1 + t)) := by
  rw [advection1DSol_def, show Real.pi * (-1 - t) = -(Real.pi * (1 + t)) by ring, Real.sin_neg]
  ring

private lemma hasDerivAt_advection_sin (a b x₀ : ℝ) :
    HasDerivAt (fun r ↦ (1 : ℝ) / 4 + (1 / 2) * Real.sin (a * r + b))
      ((a / 2) * Real.cos (a * x₀ + b)) x₀ := by
  have hlin : HasDerivAt (fun r : ℝ ↦ a * r + b) a x₀ := by
    simpa using ((hasDerivAt_id' x₀).const_mul a).add_const b
  exact (((Real.hasDerivAt_sin (a * x₀ + b)).comp x₀ hlin).const_mul
    (1 / 2 : ℝ)).const_add (1 / 4) |>.congr_deriv (by ring)

/-- Time derivative of `advection1DSol`. -/
theorem hasDerivAt_advection1DSol_time (x t : ℝ) :
    HasDerivAt (fun s ↦ advection1DSol x s) (-(Real.pi / 2) * Real.cos (Real.pi * (x - t))) t := by
  refine ((hasDerivAt_advection_sin (-Real.pi) (Real.pi * x) t).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun s ↦ ?_)).congr_deriv ?_
  · simp only [advection1DSol_def]; ring_nf
  · rw [show -Real.pi * t + Real.pi * x = Real.pi * (x - t) by ring]; ring

/-- Spatial derivative of `advection1DSol`. -/
theorem hasDerivAt_advection1DSol_space (x t : ℝ) :
    HasDerivAt (fun ξ ↦ advection1DSol ξ t) ((Real.pi / 2) * Real.cos (Real.pi * (x - t))) x := by
  refine ((hasDerivAt_advection_sin Real.pi (-(Real.pi * t)) x).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun ξ ↦ ?_)).congr_deriv ?_
  · simp only [advection1DSol_def]; ring_nf
  · rw [show Real.pi * x + -(Real.pi * t) = Real.pi * (x - t) by ring]

/-- `advection1DSol` satisfies the 1D linear advection PDE $u_t + u_x = 0$ everywhere. -/
theorem advection1DSol_pde (x t : ℝ) :
    deriv (fun s ↦ advection1DSol x s) t + deriv (fun ξ ↦ advection1DSol ξ t) x = 0 := by
  rw [(hasDerivAt_advection1DSol_time x t).deriv, (hasDerivAt_advection1DSol_space x t).deriv]
  ring

private lemma contDiff_advection1D :
    ContDiff ℝ 1 (fun q : ℝ × (Fin 2 → ℝ) ↦
      (1 / 4 : ℝ) + (1 / 2) * Real.sin (Real.pi * (q.2 0 - q.1))) :=
  contDiff_const.add (contDiff_const.mul (Real.contDiff_sin.comp
    (contDiff_const.mul (((contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) (0 : Fin 2)).comp
      contDiff_snd).sub contDiff_fst))))

/-- Lifted 2D classical conservation solution property for `advection1DSol`. -/
theorem advection1DSol_classical :
    IsClassicalConservation2D Set.univ (fun v _ ↦ v 0) (fun _ _ ↦ 0)
      (fun t p (_ : Fin 1) ↦ advection1DSol (p 0) t) := by
  intro t _ p _
  have hu : ContDiff ℝ 1 (fun q : ℝ × (Fin 2 → ℝ) ↦ fun _ : Fin 1 ↦
      (1 / 4 : ℝ) + (1 / 2) * Real.sin (Real.pi * (q.2 0 - q.1))) :=
    contDiff_pi.mpr fun _ ↦ contDiff_advection1D
  have hx : HasDerivAt (fun ξ ↦ advection1DSol (Function.update p 0 ξ 0) t)
      ((Real.pi / 2) * Real.cos (Real.pi * (p 0 - t))) (p 0) :=
    (hasDerivAt_advection1DSol_space (p 0) t).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun ξ ↦ by simp)
  refine ⟨hu.differentiable one_ne_zero (t, p), fun _ ↦
    ⟨hx.differentiableAt, differentiableAt_const 0, ?_⟩⟩
  have hfn : (fun ξ ↦ advection1DSol (Function.update p 0 ξ 0) t) =
      fun ξ ↦ advection1DSol ξ t := by ext ξ; simp
  simp only [deriv_const', add_zero, hfn]
  exact advection1DSol_pde (p 0) t

/-- Weak-solution certification for `advection1DSol` via
`isWeakConservationSolution_of_isClassicalConservation2D`. -/
theorem advection1DSol_weak :
    FiniteVolume.IsWeakConservationSolution (fun (v : ℝ) (i : Fin 2) ↦ if i = 0 then v else 0)
      (fun p ↦ 1 / 4 + (1 / 2) * Real.sin (Real.pi * p 0))
      (fun t p ↦ advection1DSol (p 0) t) :=
  isWeakConservationSolution_of_isClassicalConservation2D contDiff_id contDiff_const
    contDiff_advection1D (funext fun p ↦ advection1DSol_ic (p 0)) advection1DSol_classical

/-- Mesh point count $n = 20 \cdot 2^j$ for the 1D linear advection convergence test. -/
def advection1DResolution (j : ℕ) : ℕ := 20 * 2 ^ j
/-- Time step $\Delta t = (2 / n)^{5 / 3}$ for the 1D linear advection convergence test. -/
noncomputable def advection1DStepSize (j : ℕ) : ℝ :=
  (2 / (advection1DResolution j : ℝ)) ^ ((5 : ℝ) / 3)
/-- Effective Courant number $(2 / (20 \cdot 2^j))^{2 / 3}$ for the 1D linear advection test. -/
noncomputable def advection1DReducedCFL (j : ℕ) : ℝ :=
  (2 / ((20 : ℝ) * 2 ^ j)) ^ ((2 : ℝ) / 3)

theorem advection1DResolution_def (j : ℕ) : advection1DResolution j = 20 * 2 ^ j := by rfl
theorem advection1DStepSize_def (j : ℕ) :
    advection1DStepSize j = (2 / (advection1DResolution j : ℝ)) ^ ((5 : ℝ) / 3) := by rfl
theorem advection1DReducedCFL_def (j : ℕ) :
    advection1DReducedCFL j = (2 / ((20 : ℝ) * 2 ^ j)) ^ ((2 : ℝ) / 3) := by rfl

/-- With grid spacing $h_x = 2 / n$, $\Delta t / h_x$ equals `advection1DReducedCFL j`. -/
theorem advection1DStepSize_div_hx (j : ℕ) :
    advection1DStepSize j / (2 / (advection1DResolution j : ℝ)) = advection1DReducedCFL j := by
  have hx : 0 < (2 : ℝ) / ((20 : ℝ) * 2 ^ j) := by positivity
  rw [advection1DStepSize_def, advection1DReducedCFL_def, advection1DResolution_def]
  push_cast
  calc
    (2 / ((20 : ℝ) * 2 ^ j)) ^ ((5 : ℝ) / 3) / (2 / ((20 : ℝ) * 2 ^ j))
        = (2 / ((20 : ℝ) * 2 ^ j)) ^ ((5 : ℝ) / 3) / (2 / ((20 : ℝ) * 2 ^ j)) ^ (1 : ℝ) := by
          rw [Real.rpow_one]
    _ = (2 / ((20 : ℝ) * 2 ^ j)) ^ ((5 : ℝ) / 3 - 1) := (Real.rpow_sub hx _ _).symm
    _ = (2 / ((20 : ℝ) * 2 ^ j)) ^ ((2 : ℝ) / 3) := by norm_num

@[simp, grind =]
theorem advection1DReducedCFL_one : advection1DReducedCFL 1 = 1 / (20 : ℝ) ^ ((2 : ℝ) / 3) := by
  rw [advection1DReducedCFL_def, show (2 : ℝ) / ((20 : ℝ) * 2 ^ 1) = (20 : ℝ)⁻¹ by norm_num,
    Real.inv_rpow (by norm_num), one_div]

/-- Courant number bound `advection1DReducedCFL j ≤ 1 / 20^{2/3}` for all `j ≥ 1`. -/
theorem advection1DReducedCFL_le {j : ℕ} (hj : 1 ≤ j) :
    advection1DReducedCFL j ≤ 1 / (20 : ℝ) ^ ((2 : ℝ) / 3) := by
  rw [← advection1DReducedCFL_one, advection1DReducedCFL_def, advection1DReducedCFL_def]
  refine Real.rpow_le_rpow (by positivity)
    (div_le_div_of_nonneg_left (by norm_num) (by positivity) ?_) (by norm_num)
  have hpow : (2 : ℝ) ^ 1 ≤ (2 : ℝ) ^ j := by exact_mod_cast Nat.pow_le_pow_right (by norm_num) hj
  linarith

/-- Carpenter's three-stage RK3-TVD boundary values for `g : ℝ → ℝ` at `(t, Δt)`:
`[g t, g t + Δt * g'(t), g t + (Δt / 2) * g'(t) + (Δt² / 4) * g''(t)]`. -/
noncomputable def rk3BoundaryStages (g : ℝ → ℝ) (t Δt : ℝ) : Fin 3 → ℝ :=
  fun i ↦ match i.1 with
  | 0 => g t | 1 => g t + Δt * deriv g t
  | _ => g t + (Δt / 2) * deriv g t + (Δt ^ 2 / 4) * deriv^[2] g t

theorem rk3BoundaryStages_def (g : ℝ → ℝ) (t Δt : ℝ) :
    rk3BoundaryStages g t Δt = fun i ↦ match i.1 with
      | 0 => g t | 1 => g t + Δt * deriv g t
      | _ => g t + (Δt / 2) * deriv g t + (Δt ^ 2 / 4) * deriv^[2] g t := by rfl

@[simp, grind =] theorem rk3BoundaryStages_zero (g : ℝ → ℝ) (t Δt : ℝ) :
    rk3BoundaryStages g t Δt 0 = g t := by rfl
@[simp, grind =] theorem rk3BoundaryStages_one (g : ℝ → ℝ) (t Δt : ℝ) :
    rk3BoundaryStages g t Δt 1 = g t + Δt * deriv g t := by rfl
@[simp, grind =] theorem rk3BoundaryStages_two (g : ℝ → ℝ) (t Δt : ℝ) :
    rk3BoundaryStages g t Δt 2 =
      g t + (Δt / 2) * deriv g t + (Δt ^ 2 / 4) * deriv^[2] g t := by rfl

/-- Exact algebraic 3rd-order Taylor recombination identity for Carpenter's RK3-TVD boundary
stages, recovering the exact 3rd-order Taylor polynomial coefficients `(1, 1, 1 / 2, 1 / 6)`. -/
theorem rk3BoundaryStages_recombination (g : ℝ → ℝ) (t Δt : ℝ) :
    (1 / 3 : ℝ) * rk3BoundaryStages g t Δt 0 +
      (2 / 3 : ℝ) * (rk3BoundaryStages g t Δt 2 +
        Δt * (deriv g t + (Δt / 2) * deriv^[2] g t + (Δt ^ 2 / 4) * deriv^[3] g t)) =
      g t + Δt * deriv g t + (Δt ^ 2 / 2) * deriv^[2] g t + (Δt ^ 3 / 6) * deriv^[3] g t := by
  simp only [rk3BoundaryStages_zero, rk3BoundaryStages_two]; ring

private lemma shuOsherRK3_stages_explicit {V : Type*} [AddCommGroup V] [Module ℝ V]
    (L : V → V) (Δt : ℝ) (u : V) :
    shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta L Δt u 0 = u ∧
    shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta L Δt u 1 = u + Δt • L u ∧
    shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta L Δt u 2 =
      (3 / 4 : ℝ) • u + (1 / 4 : ℝ) • (u + Δt • L u) + (Δt / 4 : ℝ) • L (u + Δt • L u) ∧
    shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta L Δt u 3 =
      (1 / 3 : ℝ) • u +
        (2 / 3 : ℝ) • shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta L Δt u 2 +
        (2 / 3 * Δt : ℝ) • L (shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta L Δt u 2) := by
  have hst := ButcherTableau.isStageSolution_iff_forall.mp
    (shuOsherRK3Tableau_isStageSolution L Δt u)
  have h0 : shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta L Δt u 0 = u :=
    shuOsherStages_zero _ _ L Δt u
  have h1 : shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta L Δt u 1 = u + Δt • L u := by
    have hs1 := (hst 1).symm
    rw [Fin.sum_univ_three] at hs1
    simpa [shuOsherRK3Tableau_matrix_of_le (le_refl (1 : Fin 3)),
      shuOsherRK3Tableau_matrix_of_le (show (1 : Fin 3) ≤ 2 by decide)] using hs1
  have h2 : shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta L Δt u 2 =
      (3 / 4 : ℝ) • u + (1 / 4 : ℝ) • (u + Δt • L u) + (Δt / 4 : ℝ) • L (u + Δt • L u) := by
    have hs2 := (hst 2).symm
    rw [Fin.sum_univ_three] at hs2
    simp only [Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two,
      shuOsherRK3Tableau_matrix_two_zero, shuOsherRK3Tableau_matrix_two_one,
      shuOsherRK3Tableau_matrix_of_le (le_refl (2 : Fin 3)), zero_smul, add_zero, h0, h1] at hs2
    rw [hs2]; module
  have h3 : shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta L Δt u 3 =
      (1 / 3 : ℝ) • u +
        (2 / 3 : ℝ) • shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta L Δt u 2 +
        (2 / 3 * Δt : ℝ) • L (shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta L Δt u 2) := by
    have hs3 := shuOsherStages_three_eq_stageOut L Δt u
    rw [ButcherTableau.stageOut_def] at hs3
    dsimp only at hs3
    rw [Fin.sum_univ_three] at hs3
    simp only [Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two,
      shuOsherRK3Tableau_weights_zero, shuOsherRK3Tableau_weights_one,
      shuOsherRK3Tableau_weights_two, h0, h1] at hs3
    rw [hs3, h2]; module
  exact ⟨h0, h1, h2, h3⟩

private lemma iter_deriv_linear_ode {g : ℝ → ℝ} {lam : ℝ}
    (hg : ∀ s, HasDerivAt g (lam * g s) s) :
    (∀ s, deriv g s = lam * g s) ∧
    (∀ s, deriv^[2] g s = lam ^ 2 * g s) ∧
    (∀ s, deriv^[3] g s = lam ^ 3 * g s) := by
  have hd1 : ∀ s, deriv g s = lam * g s := fun s ↦ (hg s).deriv
  have hd2 : ∀ s, deriv^[2] g s = lam ^ 2 * g s := fun s ↦ by
    rw [Function.iterate_succ_apply', Function.iterate_one, funext hd1]
    rw [((hg s).const_mul lam).deriv]; ring
  have hd3 : ∀ s, deriv^[3] g s = lam ^ 3 * g s := fun s ↦ by
    rw [Function.iterate_succ_apply', funext hd2]
    rw [((hg s).const_mul (lam ^ 2)).deriv]; ring
  exact ⟨hd1, hd2, hd3⟩

/-- For any solution `g` of `g' = lam * g`, the first three stages of `shuOsherStages` agree with
`rk3BoundaryStages`. -/
theorem shuOsherStages_linear_eq_rk3BoundaryStages {lam : ℝ} {g : ℝ → ℝ}
    (hg : ∀ s, HasDerivAt g (lam * g s) s) (t Δt : ℝ) (i : Fin 3) :
    shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta (fun v ↦ lam * v) Δt (g t) i =
      rk3BoundaryStages g t Δt i := by
  obtain ⟨h0, h1, h2, _⟩ := shuOsherRK3_stages_explicit (fun v ↦ lam * v) Δt (g t)
  obtain ⟨hd1, hd2, _⟩ := iter_deriv_linear_ode hg
  rcases i with ⟨_ | _ | _ | k, hk⟩
  · exact h0
  · change shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta (fun v ↦ lam * v) Δt (g t) 1 =
      rk3BoundaryStages g t Δt 1
    rw [h1, rk3BoundaryStages_one, hd1 t, smul_eq_mul]
  · change shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta (fun v ↦ lam * v) Δt (g t) 2 =
      rk3BoundaryStages g t Δt 2
    rw [h2, rk3BoundaryStages_two, hd1 t, hd2 t]; simp only [smul_eq_mul]; ring
  · omega

/-- For any solution `g` of `g' = lam * g`, stage 3 of `shuOsherStages` equals the 3rd-order
Taylor expansion of `g` at `t + Δt`. -/
theorem shuOsherStages_three_linear_eq_taylor {lam : ℝ} {g : ℝ → ℝ}
    (hg : ∀ s, HasDerivAt g (lam * g s) s) (t Δt : ℝ) :
    shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta (fun v ↦ lam * v) Δt (g t) 3 =
      g t + Δt * deriv g t + (Δt ^ 2 / 2) * deriv^[2] g t + (Δt ^ 3 / 6) * deriv^[3] g t := by
  obtain ⟨_, _, h2, h3⟩ := shuOsherRK3_stages_explicit (fun v ↦ lam * v) Δt (g t)
  obtain ⟨hd1, hd2, hd3⟩ := iter_deriv_linear_ode hg
  rw [h3, h2, hd1 t, hd2 t, hd3 t]
  simp only [smul_eq_mul]; ring

/-- Strong stability of `shuOsherStages` on linear dissipative ODEs `v' = lam * v` (`lam < 0`)
via `shuOsherRK3_strong_stability`. -/
theorem shuOsherRK3_linear_abs_stability {lam Δt : ℝ} (hlam : lam < 0)
    (hΔt0 : 0 ≤ Δt) (hΔt_le : Δt ≤ -(2 / lam)) (u₀ : ℝ) :
    ∀ i ≤ 3,
      |shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta (fun v ↦ lam * v) Δt u₀ i| ≤ |u₀| := by
  have hconv : ConvexOn ℝ Set.univ (abs : ℝ → ℝ) :=
    ⟨convex_univ, fun x _ y _ a b ha hb _ ↦ by
      simpa [smul_eq_mul] using (abs_add_le (a * x) (b * y)).trans
        (by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb])⟩
  refine (shuOsherRK3_strong_stability (J := abs) (L := fun v ↦ lam * v) (τ_FE := -(2 / lam))
    u₀ hconv (fun τ hτ u ↦ ?_) hΔt0 hΔt_le).1
  rw [forwardEulerStep_apply, smul_eq_mul, show u + τ * (lam * u) = (1 + τ * lam) * u by ring,
    abs_mul]
  have hle : |1 + τ * lam| ≤ 1 := by
    rw [abs_le]
    have h1 : τ * lam ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hτ.1 hlam.le
    have h2 : -2 ≤ τ * lam := by
      have hmul := mul_le_mul_of_nonpos_right hτ.2 hlam.le
      rwa [neg_mul, div_mul_cancel₀ _ hlam.ne] at hmul
    constructor <;> linarith
  exact mul_le_of_le_one_left (abs_nonneg u) hle

end Advection1D

/-! ### 3. 1D Inviscid Burgers Equation -/

section Burgers1D

/-- Smooth periodic initial condition $u_0(x) = 0.25 + 0.5\sin(\pi x)$ for the 1D Burgers test. -/
noncomputable def burgers1DInitial (x : ℝ) : ℝ := 1 / 4 + (1 / 2) * Real.sin (Real.pi * x)

theorem burgers1DInitial_def (x : ℝ) :
    burgers1DInitial x = 1 / 4 + (1 / 2) * Real.sin (Real.pi * x) := by rfl

/-- Derivative of `burgers1DInitial`. -/
theorem hasDerivAt_burgers1DInitial (ξ : ℝ) :
    HasDerivAt burgers1DInitial ((Real.pi / 2) * Real.cos (Real.pi * ξ)) ξ := by
  have heq : (fun r ↦ (1 : ℝ) / 4 + (1 / 2) * Real.sin (Real.pi * r + 0)) = burgers1DInitial :=
    funext fun r ↦ by simp [burgers1DInitial_def]
  rw [← heq]
  exact (hasDerivAt_advection_sin Real.pi 0 ξ).congr_deriv (by simp)

@[simp, grind =] theorem deriv_burgers1DInitial (ξ : ℝ) :
    deriv burgers1DInitial ξ = (Real.pi / 2) * Real.cos (Real.pi * ξ) :=
  (hasDerivAt_burgers1DInitial ξ).deriv

/-- Characteristic Jacobian positivity: for $|t| < 2 / \pi$, $1 + t\,u_0'(\xi) > 0$ everywhere. -/
theorem burgers1D_charJacobian_pos {t : ℝ} (ht : |t| < 2 / Real.pi) (ξ : ℝ) :
    0 < 1 + t * deriv burgers1DInitial ξ := by
  rw [deriv_burgers1DInitial]
  have hcos : |Real.cos (Real.pi * ξ)| ≤ 1 := Real.abs_cos_le_one _
  have hpi : 0 < Real.pi / 2 := half_pos Real.pi_pos
  have habs : |t * ((Real.pi / 2) * Real.cos (Real.pi * ξ))| < 1 := by
    rw [abs_mul, abs_mul, abs_of_pos hpi]
    calc
      |t| * ((Real.pi / 2) * |Real.cos (Real.pi * ξ)|)
          ≤ |t| * ((Real.pi / 2) * 1) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcos hpi.le) (abs_nonneg t)
      _ = |t| * (Real.pi / 2) := by ring
      _ < (2 / Real.pi) * (Real.pi / 2) := mul_lt_mul_of_pos_right ht hpi
      _ = 1 := by field_simp [Real.pi_pos.ne']
  linarith [(abs_lt.mp habs).1]

/-- At the smooth convergence test time $t = 0.3 < 2 / \pi$, $1 + 0.3\,u_0'(\xi) > 0$ everywhere.
-/
theorem burgers1D_charJacobian_pos_testTime (ξ : ℝ) :
    0 < 1 + (3 / 10 : ℝ) * deriv burgers1DInitial ξ := by
  refine burgers1D_charJacobian_pos ?_ ξ
  rw [abs_of_pos (by norm_num)]
  have h1 : (2 : ℝ) / 4 < 2 / Real.pi :=
    div_lt_div_of_pos_left (by norm_num) Real.pi_pos Real.pi_lt_four
  linarith

/-- For $|t| < 2 / \pi$, the characteristic map $\xi \mapsto \xi + t\,u_0(\xi)$ is strictly
increasing on $\mathbb{R}$. -/
theorem burgers1D_charMap_strictMono {t : ℝ} (ht : |t| < 2 / Real.pi) :
    StrictMono (fun ξ ↦ ξ + t * burgers1DInitial ξ) := by
  refine strictMono_of_deriv_pos fun ξ ↦ ?_
  have hd : HasDerivAt (fun r ↦ r + t * burgers1DInitial r)
      (1 + t * ((Real.pi / 2) * Real.cos (Real.pi * ξ))) ξ :=
    (hasDerivAt_id' ξ).add ((hasDerivAt_burgers1DInitial ξ).const_mul t)
  rw [hd.deriv, ← deriv_burgers1DInitial]
  exact burgers1D_charJacobian_pos ht ξ

/-- Characteristic PDE identity for 1D Burgers using canonical `TauCeti.PDE.burgersFlux`: if `u`
solves `u s y = u₀ (y - s * u s y)` on an open neighborhood `U` of `(t, x)` with
`1 + t * u₀' ≠ 0`, then $u_t + (u^2 / 2)_x = 0$ at `(t, x)`. -/
theorem burgers1D_characteristic_pde {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    {u : ℝ → ℝ → ℝ} {u₀ : ℝ → ℝ} {t x ut ux u₀' : ℝ}
    (htx : (t, x) ∈ U) (hut : HasDerivAt (fun s ↦ u s x) ut t)
    (hux : HasDerivAt (fun y ↦ u t y) ux x) (hu₀ : HasDerivAt u₀ u₀' (x - t * u t x))
    (hjac : 1 + t * u₀' ≠ 0) (hchar : ∀ s y, (s, y) ∈ U → u s y = u₀ (y - s * u s y)) :
    deriv (fun s ↦ u s x) t + deriv (fun y ↦ TauCeti.PDE.burgersFlux (u t y)) x = 0 := by
  have hchar_t : ∀ᶠ s in 𝓝 t, u s x = u₀ (x - s * u s x) :=
    ((continuous_id.prodMk continuous_const).continuousAt.eventually
      (hU.mem_nhds htx)).mono fun s hs ↦ hchar s x hs
  have hchar_x : ∀ᶠ y in 𝓝 x, u t y = u₀ (y - t * u t y) :=
    ((continuous_const.prodMk continuous_id).continuousAt.eventually
      (hU.mem_nhds htx)).mono fun y hy ↦ hchar t y hy
  have hdt_rhs : HasDerivAt (fun s ↦ u₀ (x - s * u s x)) (u₀' * -(1 * u t x + t * ut)) t :=
    hu₀.comp t (((hasDerivAt_id' t).mul hut).const_sub x)
  have hdx_rhs : HasDerivAt (fun y ↦ u₀ (y - t * u t y)) (u₀' * (1 - t * ux)) x :=
    hu₀.comp x ((hasDerivAt_id' x).sub (hux.const_mul t))
  have hut_eq : ut = u₀' * -(1 * u t x + t * ut) :=
    hut.unique (hdt_rhs.congr_of_eventuallyEq hchar_t)
  have hux_eq : ux = u₀' * (1 - t * ux) := hux.unique (hdx_rhs.congr_of_eventuallyEq hchar_x)
  have hbf : HasDerivAt TauCeti.PDE.burgersFlux (u t x) (u t x) := by
    have hdiff := TauCeti.PDE.differentiable_burgersFlux (u t x)
    simpa [TauCeti.PDE.deriv_burgersFlux] using hdiff.hasDerivAt
  have hflux : HasDerivAt (fun y ↦ TauCeti.PDE.burgersFlux (u t y)) (u t x * ux) x :=
    hbf.comp x hux
  rw [hut.deriv, hflux.deriv]
  have hprod : (1 + t * u₀') * (ut + u t x * ux) = 0 := by
    linear_combination hut_eq + u t x * hux_eq
  exact (mul_eq_zero.mp hprod).resolve_left hjac

/-- Rankine–Hugoniot shock speed for Burgers via `TauCeti.PDE.rankineHugoniotSpeed`. -/
theorem burgers1D_rankineHugoniot {uL uR : ℝ} (hne : uL ≠ uR) :
    TauCeti.PDE.rankineHugoniotSpeed TauCeti.PDE.burgersFlux uL uR = (uL + uR) / 2 :=
  TauCeti.PDE.rankineHugoniotSpeed_burgersFlux hne

/-- Strict Lax shock criterion for Burgers via `TauCeti.PDE.IsStrictLaxShock`. -/
theorem burgers1D_strictLaxShock_iff {uL uR : ℝ} :
    TauCeti.PDE.IsStrictLaxShock TauCeti.PDE.burgersFlux uL uR ↔ uR < uL :=
  TauCeti.PDE.isStrictLaxShock_burgersFlux_iff

end Burgers1D

/-! ### 4. 2D Linear Advection Benchmark -/

section Advection2D

/-- Exact $\mathcal{C}^\infty$ solution $u(x, y, t) = 0.25 + 0.5\sin(\pi(x + y - 2t))$ for 2D
linear advection. -/
noncomputable def advection2DSol (x y t : ℝ) : ℝ :=
  1 / 4 + (1 / 2) * Real.sin (Real.pi * (x + y - 2 * t))

/-- Open unit square $(-1, 1)^2 \subseteq \mathbb{R}^2$ for the 2D linear advection benchmark. -/
def squareDomain2D : Set (Fin 2 → ℝ) :=
  {p | p 0 ∈ Set.Ioo (-1) 1 ∧ p 1 ∈ Set.Ioo (-1) 1}

theorem advection2DSol_def (x y t : ℝ) :
    advection2DSol x y t = 1 / 4 + (1 / 2) * Real.sin (Real.pi * (x + y - 2 * t)) := by rfl
theorem squareDomain2D_def :
    squareDomain2D = {p : Fin 2 → ℝ | p 0 ∈ Set.Ioo (-1) 1 ∧ p 1 ∈ Set.Ioo (-1) 1} := by rfl

@[simp, grind =] theorem mem_squareDomain2D_iff {p : Fin 2 → ℝ} :
    p ∈ squareDomain2D ↔ p 0 ∈ Set.Ioo (-1) 1 ∧ p 1 ∈ Set.Ioo (-1) 1 := by rfl

@[simp, grind =] theorem advection2DSol_ic (x y : ℝ) :
    advection2DSol x y 0 = 1 / 4 + (1 / 2) * Real.sin (Real.pi * (x + y)) := by
  simp [advection2DSol_def]

/-- `squareDomain2D` is open in `Fin 2 → ℝ`. -/
theorem isOpen_squareDomain2D : IsOpen squareDomain2D :=
  (isOpen_Ioo.preimage (continuous_apply 0)).inter (isOpen_Ioo.preimage (continuous_apply 1))

/-- `squareDomain2D` is bounded in `Fin 2 → ℝ`. -/
theorem isBounded_squareDomain2D : Bornology.IsBounded squareDomain2D := by
  rw [Metric.isBounded_iff_subset_closedBall (0 : Fin 2 → ℝ)]
  refine ⟨1, fun p hp ↦ ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
  intro i; rw [Real.norm_eq_abs, abs_le]; fin_cases i
  · exact ⟨hp.1.1.le, hp.1.2.le⟩
  · exact ⟨hp.2.1.le, hp.2.2.le⟩

/-- `advection2DSol` satisfies the 2D linear advection PDE $u_t + u_x + u_y = 0$ everywhere. -/
theorem advection2DSol_pde (x y t : ℝ) :
    deriv (fun s ↦ advection2DSol x y s) t +
      deriv (fun ξ ↦ advection2DSol ξ y t) x +
      deriv (fun η ↦ advection2DSol x η t) y = 0 := by
  have ht : HasDerivAt (fun s ↦ advection2DSol x y s)
      ((-2 * Real.pi / 2) * Real.cos (-2 * Real.pi * t + Real.pi * (x + y))) t :=
    (hasDerivAt_advection_sin (-2 * Real.pi) (Real.pi * (x + y)) t).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s ↦ by simp only [advection2DSol_def]; ring_nf)
  have hx : HasDerivAt (fun ξ ↦ advection2DSol ξ y t)
      ((Real.pi / 2) * Real.cos (Real.pi * x + Real.pi * (y - 2 * t))) x :=
    (hasDerivAt_advection_sin Real.pi (Real.pi * (y - 2 * t)) x).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun ξ ↦ by simp only [advection2DSol_def]; ring_nf)
  have hy : HasDerivAt (fun η ↦ advection2DSol x η t)
      ((Real.pi / 2) * Real.cos (Real.pi * y + Real.pi * (x - 2 * t))) y :=
    (hasDerivAt_advection_sin Real.pi (Real.pi * (x - 2 * t)) y).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun η ↦ by simp only [advection2DSol_def]; ring_nf)
  rw [ht.deriv, hx.deriv, hy.deriv]
  rw [show -2 * Real.pi * t + Real.pi * (x + y) = Real.pi * (x + y - 2 * t) by ring,
    show Real.pi * x + Real.pi * (y - 2 * t) = Real.pi * (x + y - 2 * t) by ring,
    show Real.pi * y + Real.pi * (x - 2 * t) = Real.pi * (x + y - 2 * t) by ring]
  ring

private lemma contDiff_advection2D :
    ContDiff ℝ 1 (fun q : ℝ × (Fin 2 → ℝ) ↦
      (1 / 4 : ℝ) + (1 / 2) * Real.sin (Real.pi * (q.2 0 + q.2 1 - 2 * q.1))) :=
  contDiff_const.add (contDiff_const.mul (Real.contDiff_sin.comp
    (contDiff_const.mul
      ((((contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) (0 : Fin 2)).comp contDiff_snd).add
        ((contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) (1 : Fin 2)).comp contDiff_snd)).sub
        (contDiff_const.mul contDiff_fst)))))

/-- `advection2DSol` is a classical conservation solution on any spatial domain `Ω ⊆ ℝ²`
(covering both `squareDomain2D` and arbitrary complex domains). -/
theorem advection2DSol_classical_on (Ω : Set (Fin 2 → ℝ)) :
    IsClassicalConservation2D Ω (fun v _ ↦ v 0) (fun v _ ↦ v 0)
      (fun t p (_ : Fin 1) ↦ advection2DSol (p 0) (p 1) t) := by
  intro t _ p _
  have hu : ContDiff ℝ 1 (fun q : ℝ × (Fin 2 → ℝ) ↦ fun _ : Fin 1 ↦
      (1 / 4 : ℝ) + (1 / 2) * Real.sin (Real.pi * (q.2 0 + q.2 1 - 2 * q.1))) :=
    contDiff_pi.mpr fun _ ↦ contDiff_advection2D
  have hx : HasDerivAt
      (fun ξ ↦ advection2DSol (Function.update p 0 ξ 0) (Function.update p 0 ξ 1) t)
      ((Real.pi / 2) * Real.cos (Real.pi * (p 0) + Real.pi * (p 1 - 2 * t))) (p 0) :=
    (hasDerivAt_advection_sin Real.pi (Real.pi * (p 1 - 2 * t)) (p 0)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun ξ ↦ by
        simp only [advection2DSol_def, Function.update_self, Function.update_of_ne one_ne_zero]
        ring_nf)
  have hy : HasDerivAt
      (fun η ↦ advection2DSol (Function.update p 1 η 0) (Function.update p 1 η 1) t)
      ((Real.pi / 2) * Real.cos (Real.pi * (p 1) + Real.pi * (p 0 - 2 * t))) (p 1) :=
    (hasDerivAt_advection_sin Real.pi (Real.pi * (p 0 - 2 * t)) (p 1)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun η ↦ by
        simp only [advection2DSol_def, Function.update_self, Function.update_of_ne zero_ne_one]
        ring_nf)
  refine ⟨hu.differentiable one_ne_zero (t, p), fun _ ↦
    ⟨hx.differentiableAt, hy.differentiableAt, ?_⟩⟩
  have h1 : (fun ξ ↦ advection2DSol (Function.update p 0 ξ 0) (Function.update p 0 ξ 1) t) =
      fun ξ ↦ advection2DSol ξ (p 1) t := by ext ξ; simp
  have h2 : (fun η ↦ advection2DSol (Function.update p 1 η 0) (Function.update p 1 η 1) t) =
      fun η ↦ advection2DSol (p 0) η t := by ext η; simp
  rw [h1, h2]
  exact advection2DSol_pde (p 0) (p 1) t

/-- `advection2DSol` is a classical conservation solution on `squareDomain2D`. -/
theorem advection2DSol_classical :
    IsClassicalConservation2D squareDomain2D (fun v _ ↦ v 0) (fun v _ ↦ v 0)
      (fun t p (_ : Fin 1) ↦ advection2DSol (p 0) (p 1) t) :=
  advection2DSol_classical_on squareDomain2D

/-- Weak-solution certification for `advection2DSol` via
`isWeakConservationSolution_of_isClassicalConservation2D`. -/
theorem advection2DSol_weak :
    FiniteVolume.IsWeakConservationSolution (fun (v : ℝ) (_ : Fin 2) ↦ v)
      (fun p ↦ 1 / 4 + (1 / 2) * Real.sin (Real.pi * (p 0 + p 1)))
      (fun t p ↦ advection2DSol (p 0) (p 1) t) := by
  have hic : (fun p : Fin 2 → ℝ ↦ advection2DSol (p 0) (p 1) 0) =
      fun p ↦ 1 / 4 + (1 / 2) * Real.sin (Real.pi * (p 0 + p 1)) :=
    funext fun p ↦ advection2DSol_ic (p 0) (p 1)
  have hflux : (fun (v : ℝ) (i : Fin 2) ↦ if i = 0 then v else v) = fun v _ ↦ v := by
    ext v i; split_ifs <;> rfl
  rw [← hflux]
  exact isWeakConservationSolution_of_isClassicalConservation2D contDiff_id contDiff_id
    contDiff_advection2D hic (advection2DSol_classical_on Set.univ)

/-- Inflow boundary normal predicate for 2D linear advection $u_t + u_x + u_y = 0$ with velocity
$(1, 1)$: an inward normal $\nu = (\nu_0, \nu_1)$ is inflow when $\nu_0 + \nu_1 > 0$. -/
def isAdvection2DInflow (ν : Fin 2 → ℝ) : Prop := 0 < ν 0 + ν 1

theorem isAdvection2DInflow_def (ν : Fin 2 → ℝ) : isAdvection2DInflow ν = (0 < ν 0 + ν 1) := by rfl
@[simp, grind =] theorem isAdvection2DInflow_iff {ν : Fin 2 → ℝ} :
    isAdvection2DInflow ν ↔ 0 < ν 0 + ν 1 := by rfl

/-- On $(-1, 1)^2$, the left $(1, 0)$ and bottom $(0, 1)$ inward normals satisfy
`isAdvection2DInflow`, whereas the right $(-1, 0)$ and top $(0, -1)$ inward normals are outflow. -/
theorem squareDomain2D_inflow_partition :
    isAdvection2DInflow ![1, 0] ∧ isAdvection2DInflow ![0, 1] ∧
      ¬ isAdvection2DInflow ![-1, 0] ∧ ¬ isAdvection2DInflow ![0, -1] := by
  norm_num [isAdvection2DInflow_iff]

/-- `advection2DSol` is constant along forward characteristics $(x_0 + s, y_0 + s, t_0 + s)$. -/
theorem advection2DSol_along_char (x₀ y₀ t₀ s : ℝ) :
    advection2DSol (x₀ + s) (y₀ + s) (t₀ + s) = advection2DSol x₀ y₀ t₀ := by
  simp only [advection2DSol_def]
  rw [show (x₀ + s) + (y₀ + s) - 2 * (t₀ + s) = x₀ + y₀ - 2 * t₀ by ring]

private lemma exists_Ioo_char_pos_of_hasFDerivAt {P : (Fin 2 → ℝ) → Prop}
    {f : (Fin 2 → ℝ) → ℝ} {p₀ : Fin 2 → ℝ} {L : (Fin 2 → ℝ) →L[ℝ] ℝ}
    (hP : ∀ᶠ p in 𝓝 p₀, 0 < f p → P p) (hf₀ : f p₀ = 0) (hf' : HasFDerivAt f L p₀)
    (hL : 0 < L (Pi.single 0 1) + L (Pi.single 1 1)) :
    ∃ δ > 0, ∀ s ∈ Set.Ioo 0 δ, P (fun i ↦ p₀ i + s) := by
  have h1 : (fun _ : Fin 2 ↦ (1 : ℝ)) = Pi.single 0 1 + Pi.single 1 1 := by
    ext i; fin_cases i <;> simp
  have hL' : 0 < L (fun _ ↦ 1) := by rwa [h1, map_add]
  have hγ0 : (fun i : Fin 2 ↦ p₀ i + (0 : ℝ)) = p₀ := funext fun i ↦ add_zero (p₀ i)
  have hγ' : HasDerivAt (fun s : ℝ ↦ fun i : Fin 2 ↦ p₀ i + s) (fun _ ↦ 1) 0 := by
    rw [hasDerivAt_pi]; intro i; simpa using (hasDerivAt_id' (0 : ℝ)).const_add (p₀ i)
  have ht : Tendsto (fun s : ℝ ↦ fun i : Fin 2 ↦ p₀ i + s) (𝓝[>] 0)
      (𝓝 (fun i : Fin 2 ↦ p₀ i + 0)) := hγ'.continuousAt.continuousWithinAt
  have hγ_tends : Tendsto (fun s : ℝ ↦ fun i : Fin 2 ↦ p₀ i + s) (𝓝[>] 0) (𝓝 p₀) := by
    rwa [hγ0] at ht
  have hgf : HasDerivAt (f ∘ fun s : ℝ ↦ fun i : Fin 2 ↦ p₀ i + s) (L (fun _ ↦ 1)) 0 :=
    (hγ0.symm ▸ hf').comp_hasDerivAt 0 hγ'
  have hev : ∀ᶠ s in 𝓝[>] (0 : ℝ), P (fun i ↦ p₀ i + s) := by
    filter_upwards [hγ_tends.eventually hP, self_mem_nhdsWithin,
      hgf.tendsto_slope_zero_right.eventually (isOpen_Ioi.mem_nhds hL')] with s hp hs hslope
    have hs' : (0 : ℝ) < s := hs
    have hmul : 0 < s * (s⁻¹ * f (fun i ↦ p₀ i + s)) :=
      mul_pos hs' (by simpa [Function.comp_apply, zero_add, hγ0, hf₀, smul_eq_mul] using hslope)
    exact hp (by rwa [mul_inv_cancel_left₀ hs'.ne'] at hmul)
  rcases mem_nhdsGT_iff_exists_Ioo_subset.mp hev with ⟨δ, hδ, hsub⟩
  exact ⟨δ, hδ, fun s hs ↦ hsub hs⟩

/-- Characteristic domain entry at inflow boundary points: if `f` is a local defining function for
`Ω` at `p₀` (`f p₀ = 0`, `p ∈ Ω ↔ 0 < f p` near `p₀`, `HasFDerivAt f L p₀`) with inward gradient
satisfying `isAdvection2DInflow`, then `s ↦ (fun i ↦ p₀ i + s)` enters `Ω` for `s ∈ (0, δ)`. -/
theorem advection2D_char_mem_of_inflow {Ω : Set (Fin 2 → ℝ)} {f : (Fin 2 → ℝ) → ℝ}
    {p₀ : Fin 2 → ℝ} {L : (Fin 2 → ℝ) →L[ℝ] ℝ}
    (hΩ : ∀ᶠ p in 𝓝 p₀, p ∈ Ω ↔ 0 < f p) (hf₀ : f p₀ = 0) (hf' : HasFDerivAt f L p₀)
    (hin : isAdvection2DInflow (fun i ↦ L (Pi.single i 1))) :
    ∃ δ > 0, ∀ s ∈ Set.Ioo 0 δ, (fun i ↦ p₀ i + s) ∈ Ω :=
  exists_Ioo_char_pos_of_hasFDerivAt (hΩ.mono fun _ h ↦ h.mpr) hf₀ hf' hin

/-- Characteristic domain exit at strict outflow boundary points: when the inward gradient has
`L (Pi.single 0 1) + L (Pi.single 1 1) < 0`, `s ↦ (fun i ↦ p₀ i + s)` exits `Ω` on `(0, δ)`. -/
theorem advection2D_char_notMem_of_outflow {Ω : Set (Fin 2 → ℝ)} {f : (Fin 2 → ℝ) → ℝ}
    {p₀ : Fin 2 → ℝ} {L : (Fin 2 → ℝ) →L[ℝ] ℝ}
    (hΩ : ∀ᶠ p in 𝓝 p₀, p ∈ Ω ↔ 0 < f p) (hf₀ : f p₀ = 0) (hf' : HasFDerivAt f L p₀)
    (hout : L (Pi.single 0 1) + L (Pi.single 1 1) < 0) :
    ∃ δ > 0, ∀ s ∈ Set.Ioo 0 δ, (fun i ↦ p₀ i + s) ∉ Ω :=
  exists_Ioo_char_pos_of_hasFDerivAt (f := fun p ↦ -f p) (L := -L)
    (hΩ.mono fun _ h hneg hm ↦ (not_lt_of_gt (neg_pos.mp hneg)) (h.mp hm))
    (by simp [hf₀]) hf'.neg (by simp only [neg_apply]; linarith)

/-- Complex 2D domain $\Omega \subseteq (-1, 1)^2$ from Section 5.2.1 (`fig:cd` in `CDOK.pdf`),
obtained from $(-1, 1)^2$ by cutting the top-left and bottom-right bevels $2x - y = \pm 5/2$
and rounding the first and third quadrants to $x^2 + y^2 < 1$. -/
def complexDomain2D : Set (Fin 2 → ℝ) :=
  {p | p 0 ∈ Set.Ioo (-1) 1 ∧ p 1 ∈ Set.Ioo (-1) 1 ∧ -5 / 2 < 2 * p 0 - p 1 ∧
    2 * p 0 - p 1 < 5 / 2 ∧ (p 0 < 0 ∨ p 1 < 0 ∨ p 0 ^ 2 + p 1 ^ 2 < 1) ∧
    (0 < p 0 ∨ 0 < p 1 ∨ p 0 ^ 2 + p 1 ^ 2 < 1)}

theorem complexDomain2D_def :
    complexDomain2D = {p : Fin 2 → ℝ | p 0 ∈ Set.Ioo (-1) 1 ∧ p 1 ∈ Set.Ioo (-1) 1 ∧
      -5 / 2 < 2 * p 0 - p 1 ∧ 2 * p 0 - p 1 < 5 / 2 ∧
      (p 0 < 0 ∨ p 1 < 0 ∨ p 0 ^ 2 + p 1 ^ 2 < 1) ∧
      (0 < p 0 ∨ 0 < p 1 ∨ p 0 ^ 2 + p 1 ^ 2 < 1)} := by
  rfl

@[simp, grind =] theorem mem_complexDomain2D_iff {p : Fin 2 → ℝ} :
    p ∈ complexDomain2D ↔ p 0 ∈ Set.Ioo (-1) 1 ∧ p 1 ∈ Set.Ioo (-1) 1 ∧
      -5 / 2 < 2 * p 0 - p 1 ∧ 2 * p 0 - p 1 < 5 / 2 ∧
      (p 0 < 0 ∨ p 1 < 0 ∨ p 0 ^ 2 + p 1 ^ 2 < 1) ∧
      (0 < p 0 ∨ 0 < p 1 ∨ p 0 ^ 2 + p 1 ^ 2 < 1) := by
  rfl

/-- `complexDomain2D` is a subset of `squareDomain2D`. -/
theorem complexDomain2D_subset_squareDomain2D : complexDomain2D ⊆ squareDomain2D :=
  fun _ hp ↦ ⟨hp.1, hp.2.1⟩

/-- The origin `(0, 0)` belongs to `complexDomain2D`, witnessing non-emptiness. -/
theorem origin_mem_complexDomain2D : (0 : Fin 2 → ℝ) ∈ complexDomain2D := by
  simp only [mem_complexDomain2D_iff, Pi.zero_apply, Set.mem_Ioo]
  norm_num

private lemma continuous_bevel2D : Continuous (fun p : Fin 2 → ℝ ↦ 2 * p 0 - p 1) :=
  (continuous_const.mul (continuous_apply 0)).sub (continuous_apply 1)

private lemma isOpen_normSq_lt_one2D :
    IsOpen {p : Fin 2 → ℝ | p 0 ^ 2 + p 1 ^ 2 < 1} :=
  isOpen_lt (((continuous_apply 0).pow 2).add ((continuous_apply 1).pow 2)) continuous_const

/-- `complexDomain2D` is open in `Fin 2 → ℝ`. -/
theorem isOpen_complexDomain2D : IsOpen complexDomain2D := by
  have h1 : IsOpen {p : Fin 2 → ℝ | p 0 ∈ Set.Ioo (-1) 1} :=
    isOpen_Ioo.preimage (continuous_apply 0)
  have h2 : IsOpen {p : Fin 2 → ℝ | p 1 ∈ Set.Ioo (-1) 1} :=
    isOpen_Ioo.preimage (continuous_apply 1)
  have h3 : IsOpen {p : Fin 2 → ℝ | -5 / 2 < 2 * p 0 - p 1} :=
    isOpen_lt continuous_const continuous_bevel2D
  have h4 : IsOpen {p : Fin 2 → ℝ | 2 * p 0 - p 1 < 5 / 2} :=
    isOpen_lt continuous_bevel2D continuous_const
  have h5 : IsOpen {p : Fin 2 → ℝ | p 0 < 0 ∨ p 1 < 0 ∨ p 0 ^ 2 + p 1 ^ 2 < 1} :=
    (isOpen_lt (continuous_apply 0) continuous_const).union
      ((isOpen_lt (continuous_apply 1) continuous_const).union isOpen_normSq_lt_one2D)
  have h6 : IsOpen {p : Fin 2 → ℝ | 0 < p 0 ∨ 0 < p 1 ∨ p 0 ^ 2 + p 1 ^ 2 < 1} :=
    (isOpen_lt continuous_const (continuous_apply 0)).union
      ((isOpen_lt continuous_const (continuous_apply 1)).union isOpen_normSq_lt_one2D)
  have h_eq : complexDomain2D =
      {p | p 0 ∈ Set.Ioo (-1) 1} ∩ ({p | p 1 ∈ Set.Ioo (-1) 1} ∩
        ({p | -5 / 2 < 2 * p 0 - p 1} ∩ ({p | 2 * p 0 - p 1 < 5 / 2} ∩
          ({p | p 0 < 0 ∨ p 1 < 0 ∨ p 0 ^ 2 + p 1 ^ 2 < 1} ∩
            {p | 0 < p 0 ∨ 0 < p 1 ∨ p 0 ^ 2 + p 1 ^ 2 < 1})))) := by
    ext p; simp [mem_complexDomain2D_iff, and_assoc]
  rw [h_eq]
  exact h1.inter (h2.inter (h3.inter (h4.inter (h5.inter h6))))

/-- `complexDomain2D` is bounded in `Fin 2 → ℝ`. -/
theorem isBounded_complexDomain2D : Bornology.IsBounded complexDomain2D :=
  isBounded_squareDomain2D.subset complexDomain2D_subset_squareDomain2D

/-- `advection2DSol` is a classical conservation solution on `complexDomain2D`. -/
theorem advection2DSol_classical_complexDomain :
    IsClassicalConservation2D complexDomain2D (fun v _ ↦ v 0) (fun v _ ↦ v 0)
      (fun t p (_ : Fin 1) ↦ advection2DSol (p 0) (p 1) t) :=
  advection2DSol_classical_on complexDomain2D

private lemma ev_lt_x (x y c : ℝ) (h : x < c) :
    ∀ᶠ p in 𝓝 ![x, y], p 0 < c :=
  (isOpen_lt (continuous_apply 0) continuous_const).mem_nhds (by simpa using h)

private lemma ev_gt_x (x y c : ℝ) (h : c < x) :
    ∀ᶠ p in 𝓝 ![x, y], c < p 0 :=
  (isOpen_lt continuous_const (continuous_apply 0)).mem_nhds (by simpa using h)

private lemma ev_lt_y (x y c : ℝ) (h : y < c) :
    ∀ᶠ p in 𝓝 ![x, y], p 1 < c :=
  (isOpen_lt (continuous_apply 1) continuous_const).mem_nhds (by simpa using h)

private lemma ev_gt_y (x y c : ℝ) (h : c < y) :
    ∀ᶠ p in 𝓝 ![x, y], c < p 1 :=
  (isOpen_lt continuous_const (continuous_apply 1)).mem_nhds (by simpa using h)

private lemma ev_bevel_gt (x y : ℝ) (h : -5 / 2 < 2 * x - y) :
    ∀ᶠ p in 𝓝 ![x, y], -5 / 2 < 2 * p 0 - p 1 :=
  (isOpen_lt continuous_const continuous_bevel2D).mem_nhds (by simpa using h)

private lemma ev_bevel_lt (x y : ℝ) (h : 2 * x - y < 5 / 2) :
    ∀ᶠ p in 𝓝 ![x, y], 2 * p 0 - p 1 < 5 / 2 :=
  (isOpen_lt continuous_bevel2D continuous_const).mem_nhds (by simpa using h)

private noncomputable def lin2D (a b : ℝ) : (Fin 2 → ℝ) →L[ℝ] ℝ :=
  a • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0 +
    b • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1

private lemma lin2D_apply (a b : ℝ) (v : Fin 2 → ℝ) :
    lin2D a b v = a * v 0 + b * v 1 := by
  simp [lin2D]

private lemma lin2D_single_eq (a b : ℝ) :
    (fun i ↦ lin2D a b (Pi.single i 1)) = ![a, b] := by
  ext i; fin_cases i <;> simp [lin2D_apply]

private lemma isAdvection2DInflow_lin2D_iff (a b : ℝ) :
    isAdvection2DInflow (fun i ↦ lin2D a b (Pi.single i 1)) ↔ 0 < a + b := by
  rw [lin2D_single_eq, isAdvection2DInflow_iff]
  simp

private lemma lin2D_sum_single (a b : ℝ) :
    lin2D a b (Pi.single 0 1) + lin2D a b (Pi.single 1 1) = a + b := by
  simp [lin2D_apply]

private lemma hasFDerivAt_coord2D (i : Fin 2) (p₀ : Fin 2 → ℝ) :
    HasFDerivAt (fun p : Fin 2 → ℝ ↦ p i)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) i) p₀ :=
  hasFDerivAt_apply i p₀

private lemma hasFDerivAt_linear2D {f : (Fin 2 → ℝ) → ℝ} (a b c : ℝ) (p₀ : Fin 2 → ℝ)
    (hf : ∀ p, f p = a * p 0 + b * p 1 + c) :
    HasFDerivAt f (lin2D a b) p₀ :=
  ((((hasFDerivAt_coord2D 0 p₀).const_mul a).add
    ((hasFDerivAt_coord2D 1 p₀).const_mul b)).add_const c).congr_of_eventuallyEq
    (Filter.Eventually.of_forall hf)

private lemma hasFDerivAt_unitDisk2D (x y : ℝ) :
    HasFDerivAt (fun p : Fin 2 → ℝ ↦ 1 - (p 0 ^ 2 + p 1 ^ 2))
      (lin2D (-2 * x) (-2 * y)) ![x, y] := by
  have h := (((hasFDerivAt_coord2D 0 ![x, y]).pow 2).add
    ((hasFDerivAt_coord2D 1 ![x, y]).pow 2)).const_sub 1
  rw [show -((2 • (![x, y] : Fin 2 → ℝ) 0 ^ (2 - 1)) •
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0 +
      (2 • (![x, y] : Fin 2 → ℝ) 1 ^ (2 - 1)) •
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1) =
      lin2D (-2 * x) (-2 * y) by
    ext v; simp [lin2D_apply]; ring] at h
  exact h

private lemma arc_bounds2D {x y : ℝ} (hxy : x ^ 2 + y ^ 2 = 1) (hx : x ≠ 0) (hy : y ≠ 0) :
    -1 < x ∧ x < 1 ∧ -1 < y ∧ y < 1 ∧ -5 / 2 < 2 * x - y ∧ 2 * x - y < 5 / 2 := by
  have hsq : ∀ {u M : ℝ}, 0 < M → u ^ 2 < M ^ 2 → -M < u ∧ u < M := fun {u M} _ hu ↦
    ⟨by by_contra h; nlinarith, by by_contra h; nlinarith⟩
  have hx2 : x ^ 2 < 1 ^ 2 := by nlinarith [sq_pos_of_ne_zero hy]
  have hy2 : y ^ 2 < 1 ^ 2 := by nlinarith [sq_pos_of_ne_zero hx]
  have hb2 : (2 * x - y) ^ 2 < (5 / 2) ^ 2 := by
    have hcs : (2 * x - y) ^ 2 + (x + 2 * y) ^ 2 = 5 * (x ^ 2 + y ^ 2) := by ring
    nlinarith [sq_nonneg (x + 2 * y)]
  obtain ⟨hx1, hx2'⟩ := hsq one_pos hx2
  obtain ⟨hy1, hy2'⟩ := hsq one_pos hy2
  obtain ⟨hb1, hb2'⟩ := hsq (by norm_num) hb2
  exact ⟨hx1, hx2', hy1, hy2', by linarith, hb2'⟩

/-- Boundary inflow/outflow partition and characteristic entry/exit on all 8 interior boundary
segments and arcs of `complexDomain2D` (`fig:cd` in `CDOK.pdf`) for advection velocity `(1, 1)`:
left vertical, top-left bevel, bottom horizontal, and bottom-left circular arc are inflow, while
top horizontal, top-right circular arc, right vertical, and bottom-right bevel are outflow. -/
theorem complexDomain2D_inflow_partition :
    (∀ y ∈ Set.Ioo (0 : ℝ) (1 / 2),
      isAdvection2DInflow ![1, 0] ∧
      ∃ δ > 0, ∀ s ∈ Set.Ioo 0 δ,
        (fun i ↦ (![(-1 : ℝ), y] : Fin 2 → ℝ) i + s) ∈ complexDomain2D) ∧
    (∀ x ∈ Set.Ioo (-1 : ℝ) (-3 / 4),
      isAdvection2DInflow ![2, -1] ∧
      ∃ δ > 0, ∀ s ∈ Set.Ioo 0 δ,
        (fun i ↦ (![x, 2 * x + 5 / 2] : Fin 2 → ℝ) i + s) ∈ complexDomain2D) ∧
    (∀ x ∈ Set.Ioo (0 : ℝ) (3 / 4),
      isAdvection2DInflow ![0, 1] ∧
      ∃ δ > 0, ∀ s ∈ Set.Ioo 0 δ,
        (fun i ↦ (![x, (-1 : ℝ)] : Fin 2 → ℝ) i + s) ∈ complexDomain2D) ∧
    (∀ x y : ℝ, x < 0 → y < 0 → x ^ 2 + y ^ 2 = 1 →
      isAdvection2DInflow ![-2 * x, -2 * y] ∧
      ∃ δ > 0, ∀ s ∈ Set.Ioo 0 δ,
        (fun i ↦ (![x, y] : Fin 2 → ℝ) i + s) ∈ complexDomain2D) ∧
    (∀ x ∈ Set.Ioo (-3 / 4 : ℝ) 0,
      ¬ isAdvection2DInflow ![0, -1] ∧
      ∃ δ > 0, ∀ s ∈ Set.Ioo 0 δ,
        (fun i ↦ (![x, (1 : ℝ)] : Fin 2 → ℝ) i + s) ∉ complexDomain2D) ∧
    (∀ x y : ℝ, 0 < x → 0 < y → x ^ 2 + y ^ 2 = 1 →
      ¬ isAdvection2DInflow ![-2 * x, -2 * y] ∧
      ∃ δ > 0, ∀ s ∈ Set.Ioo 0 δ,
        (fun i ↦ (![x, y] : Fin 2 → ℝ) i + s) ∉ complexDomain2D) ∧
    (∀ y ∈ Set.Ioo (-1 / 2 : ℝ) 0,
      ¬ isAdvection2DInflow ![-1, 0] ∧
      ∃ δ > 0, ∀ s ∈ Set.Ioo 0 δ,
        (fun i ↦ (![(1 : ℝ), y] : Fin 2 → ℝ) i + s) ∉ complexDomain2D) ∧
    (∀ x ∈ Set.Ioo (3 / 4 : ℝ) 1,
      ¬ isAdvection2DInflow ![-2, 1] ∧
      ∃ δ > 0, ∀ s ∈ Set.Ioo 0 δ,
        (fun i ↦ (![x, 2 * x - 5 / 2] : Fin 2 → ℝ) i + s) ∉ complexDomain2D) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro y hy
    refine ⟨by norm_num [isAdvection2DInflow_iff], ?_⟩
    let p₀ : Fin 2 → ℝ := ![(-1 : ℝ), y]
    let f : (Fin 2 → ℝ) → ℝ := fun p ↦ p 0 + 1
    let L : (Fin 2 → ℝ) →L[ℝ] ℝ := lin2D 1 0
    have hΩ : ∀ᶠ p in 𝓝 p₀, p ∈ complexDomain2D ↔ 0 < f p := by
      filter_upwards [ev_lt_x (-1) y 0 (by norm_num),
        ev_gt_y (-1) y 0 hy.1,
        ev_lt_y (-1) y 1 (by linarith [hy.2]),
        ev_bevel_gt (-1) y (by linarith [hy.2]),
        ev_bevel_lt (-1) y (by linarith [hy.1])] with p hp0 hp1p hp1u hbl hbu
      simp only [mem_complexDomain2D_iff, Set.mem_Ioo, f]
      exact ⟨fun h ↦ by linarith [h.1.1], fun h ↦
        ⟨⟨by linarith, by linarith⟩, ⟨by linarith, hp1u⟩, hbl, hbu,
          Or.inl hp0, Or.inr (Or.inl hp1p)⟩⟩
    exact advection2D_char_mem_of_inflow (L := L) hΩ (by simp [f])
      (hasFDerivAt_linear2D 1 0 1 p₀ fun _ ↦ by ring)
      ((isAdvection2DInflow_lin2D_iff 1 0).mpr (by norm_num))
  · intro x hx
    refine ⟨by norm_num [isAdvection2DInflow_iff], ?_⟩
    let p₀ : Fin 2 → ℝ := ![x, 2 * x + 5 / 2]
    let f : (Fin 2 → ℝ) → ℝ := fun p ↦ 2 * p 0 - p 1 + 5 / 2
    let L : (Fin 2 → ℝ) →L[ℝ] ℝ := lin2D 2 (-1)
    have hΩ : ∀ᶠ p in 𝓝 p₀, p ∈ complexDomain2D ↔ 0 < f p := by
      filter_upwards [ev_gt_x x (2 * x + 5 / 2) (-1) hx.1,
        ev_lt_x x (2 * x + 5 / 2) 0 (by linarith [hx.2]),
        ev_gt_y x (2 * x + 5 / 2) 0 (by linarith [hx.1]),
        ev_lt_y x (2 * x + 5 / 2) 1 (by linarith [hx.2]),
        ev_bevel_lt x (2 * x + 5 / 2) (by linarith)] with p hp0l hp0n hp1p hp1u hbu
      simp only [mem_complexDomain2D_iff, Set.mem_Ioo, f]
      exact ⟨fun h ↦ by linarith [h.2.2.1], fun h ↦
        ⟨⟨hp0l, by linarith⟩, ⟨by linarith, hp1u⟩, by linarith, hbu,
          Or.inl hp0n, Or.inr (Or.inl hp1p)⟩⟩
    exact advection2D_char_mem_of_inflow (L := L) hΩ (by simp [f])
      (hasFDerivAt_linear2D 2 (-1) (5 / 2) p₀ fun _ ↦ by ring)
      ((isAdvection2DInflow_lin2D_iff 2 (-1)).mpr (by norm_num))
  · intro x hx
    refine ⟨by norm_num [isAdvection2DInflow_iff], ?_⟩
    let p₀ : Fin 2 → ℝ := ![x, (-1 : ℝ)]
    let f : (Fin 2 → ℝ) → ℝ := fun p ↦ p 1 + 1
    let L : (Fin 2 → ℝ) →L[ℝ] ℝ := lin2D 0 1
    have hΩ : ∀ᶠ p in 𝓝 p₀, p ∈ complexDomain2D ↔ 0 < f p := by
      filter_upwards [ev_gt_x x (-1) 0 hx.1,
        ev_lt_x x (-1) 1 (by linarith [hx.2]),
        ev_lt_y x (-1) 0 (by norm_num),
        ev_bevel_gt x (-1) (by linarith [hx.1]),
        ev_bevel_lt x (-1) (by linarith [hx.2])] with p hp0p hp0u hp1n hbl hbu
      simp only [mem_complexDomain2D_iff, Set.mem_Ioo, f]
      exact ⟨fun h ↦ by linarith [h.2.1.1], fun h ↦
        ⟨⟨by linarith, hp0u⟩, ⟨by linarith, by linarith⟩, hbl, hbu,
          Or.inr (Or.inl hp1n), Or.inl hp0p⟩⟩
    exact advection2D_char_mem_of_inflow (L := L) hΩ (by simp [f])
      (hasFDerivAt_linear2D 0 1 1 p₀ fun _ ↦ by ring)
      ((isAdvection2DInflow_lin2D_iff 0 1).mpr (by norm_num))
  · intro x y hx hy hxy
    refine ⟨by simp only [isAdvection2DInflow_iff, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one]; linarith, ?_⟩
    obtain ⟨hxl, _, hyl, _, hbl0, hbu0⟩ := arc_bounds2D hxy hx.ne hy.ne
    let p₀ : Fin 2 → ℝ := ![x, y]
    let f : (Fin 2 → ℝ) → ℝ := fun p ↦ 1 - (p 0 ^ 2 + p 1 ^ 2)
    let L : (Fin 2 → ℝ) →L[ℝ] ℝ := lin2D (-2 * x) (-2 * y)
    have hΩ : ∀ᶠ p in 𝓝 p₀, p ∈ complexDomain2D ↔ 0 < f p := by
      filter_upwards [ev_gt_x x y (-1) hxl, ev_lt_x x y 0 hx,
        ev_gt_y x y (-1) hyl, ev_lt_y x y 0 hy,
        ev_bevel_gt x y hbl0, ev_bevel_lt x y hbu0] with p hp0l hp0n hp1l hp1n hbl hbu
      simp only [mem_complexDomain2D_iff, Set.mem_Ioo, f]
      refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
      · rcases h.2.2.2.2.2 with h0 | h1 | hdisk
        · exact absurd h0 (not_lt_of_gt hp0n)
        · exact absurd h1 (not_lt_of_gt hp1n)
        · linarith
      · exact ⟨⟨hp0l, by linarith⟩, ⟨hp1l, by linarith⟩, hbl, hbu,
          Or.inl hp0n, Or.inr (Or.inr (by linarith))⟩
    exact advection2D_char_mem_of_inflow (L := L) hΩ
      (by simp only [f, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]; linarith)
      (hasFDerivAt_unitDisk2D x y)
      ((isAdvection2DInflow_lin2D_iff (-2 * x) (-2 * y)).mpr (by linarith))
  · intro x hx
    refine ⟨by norm_num [isAdvection2DInflow_iff], ?_⟩
    let p₀ : Fin 2 → ℝ := ![x, (1 : ℝ)]
    let f : (Fin 2 → ℝ) → ℝ := fun p ↦ 1 - p 1
    let L : (Fin 2 → ℝ) →L[ℝ] ℝ := lin2D 0 (-1)
    have hΩ : ∀ᶠ p in 𝓝 p₀, p ∈ complexDomain2D ↔ 0 < f p := by
      filter_upwards [ev_gt_x x 1 (-1) (by linarith [hx.1]),
        ev_lt_x x 1 0 hx.2,
        ev_gt_y x 1 0 (by norm_num),
        ev_bevel_gt x 1 (by linarith [hx.1]),
        ev_bevel_lt x 1 (by linarith [hx.2])] with p hp0l hp0n hp1p hbl hbu
      simp only [mem_complexDomain2D_iff, Set.mem_Ioo, f]
      exact ⟨fun h ↦ by linarith [h.2.1.2], fun h ↦
        ⟨⟨hp0l, by linarith⟩, ⟨by linarith, by linarith⟩, hbl, hbu,
          Or.inl hp0n, Or.inr (Or.inl hp1p)⟩⟩
    exact advection2D_char_notMem_of_outflow (L := L) hΩ (by simp [f])
      (hasFDerivAt_linear2D 0 (-1) 1 p₀ fun _ ↦ by ring)
      (by rw [lin2D_sum_single]; norm_num)
  · intro x y hx hy hxy
    refine ⟨by simp only [isAdvection2DInflow_iff, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one]; linarith, ?_⟩
    obtain ⟨_, hxu, _, hyu, hbl0, hbu0⟩ := arc_bounds2D hxy hx.ne' hy.ne'
    let p₀ : Fin 2 → ℝ := ![x, y]
    let f : (Fin 2 → ℝ) → ℝ := fun p ↦ 1 - (p 0 ^ 2 + p 1 ^ 2)
    let L : (Fin 2 → ℝ) →L[ℝ] ℝ := lin2D (-2 * x) (-2 * y)
    have hΩ : ∀ᶠ p in 𝓝 p₀, p ∈ complexDomain2D ↔ 0 < f p := by
      filter_upwards [ev_gt_x x y 0 hx, ev_lt_x x y 1 hxu,
        ev_gt_y x y 0 hy, ev_lt_y x y 1 hyu,
        ev_bevel_gt x y hbl0, ev_bevel_lt x y hbu0] with p hp0p hp0u hp1p hp1u hbl hbu
      simp only [mem_complexDomain2D_iff, Set.mem_Ioo, f]
      refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
      · rcases h.2.2.2.2.1 with h0 | h1 | hdisk
        · exact absurd h0 (not_lt_of_gt hp0p)
        · exact absurd h1 (not_lt_of_gt hp1p)
        · linarith
      · exact ⟨⟨by linarith, hp0u⟩, ⟨by linarith, hp1u⟩, hbl, hbu,
          Or.inr (Or.inr (by linarith)), Or.inl hp0p⟩
    exact advection2D_char_notMem_of_outflow (L := L) hΩ
      (by simp only [f, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]; linarith)
      (hasFDerivAt_unitDisk2D x y)
      (by rw [lin2D_sum_single]; linarith)
  · intro y hy
    refine ⟨by norm_num [isAdvection2DInflow_iff], ?_⟩
    let p₀ : Fin 2 → ℝ := ![(1 : ℝ), y]
    let f : (Fin 2 → ℝ) → ℝ := fun p ↦ 1 - p 0
    let L : (Fin 2 → ℝ) →L[ℝ] ℝ := lin2D (-1) 0
    have hΩ : ∀ᶠ p in 𝓝 p₀, p ∈ complexDomain2D ↔ 0 < f p := by
      filter_upwards [ev_gt_x 1 y 0 (by norm_num),
        ev_gt_y 1 y (-1) (by linarith [hy.1]),
        ev_lt_y 1 y 0 hy.2,
        ev_bevel_gt 1 y (by linarith [hy.2]),
        ev_bevel_lt 1 y (by linarith [hy.1])] with p hp0p hp1l hp1n hbl hbu
      simp only [mem_complexDomain2D_iff, Set.mem_Ioo, f]
      exact ⟨fun h ↦ by linarith [h.1.2], fun h ↦
        ⟨⟨by linarith, by linarith⟩, ⟨hp1l, by linarith⟩, hbl, hbu,
          Or.inr (Or.inl hp1n), Or.inl hp0p⟩⟩
    exact advection2D_char_notMem_of_outflow (L := L) hΩ (by simp [f])
      (hasFDerivAt_linear2D (-1) 0 1 p₀ fun _ ↦ by ring)
      (by rw [lin2D_sum_single]; norm_num)
  · intro x hx
    refine ⟨by norm_num [isAdvection2DInflow_iff], ?_⟩
    let p₀ : Fin 2 → ℝ := ![x, 2 * x - 5 / 2]
    let f : (Fin 2 → ℝ) → ℝ := fun p ↦ 5 / 2 - (2 * p 0 - p 1)
    let L : (Fin 2 → ℝ) →L[ℝ] ℝ := lin2D (-2) 1
    have hΩ : ∀ᶠ p in 𝓝 p₀, p ∈ complexDomain2D ↔ 0 < f p := by
      filter_upwards [ev_gt_x x (2 * x - 5 / 2) 0 (by linarith [hx.1]),
        ev_lt_x x (2 * x - 5 / 2) 1 hx.2,
        ev_gt_y x (2 * x - 5 / 2) (-1) (by linarith [hx.1]),
        ev_lt_y x (2 * x - 5 / 2) 0 (by linarith [hx.2]),
        ev_bevel_gt x (2 * x - 5 / 2) (by linarith)] with p hp0p hp0u hp1l hp1n hbl
      simp only [mem_complexDomain2D_iff, Set.mem_Ioo, f]
      exact ⟨fun h ↦ by linarith [h.2.2.2.1], fun h ↦
        ⟨⟨by linarith, hp0u⟩, ⟨hp1l, by linarith⟩, hbl, by linarith,
          Or.inr (Or.inl hp1n), Or.inl hp0p⟩⟩
    exact advection2D_char_notMem_of_outflow (L := L) hΩ (by simp [f])
      (hasFDerivAt_linear2D (-2) 1 (5 / 2) p₀ fun _ ↦ by ring)
      (by rw [lin2D_sum_single]; norm_num)

end Advection2D

end Papers.arxiv_2501_17106
