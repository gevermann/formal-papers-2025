module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ignace Bossuyt, Giovanni Samaey, Stefan
   Vandewalle, 'Convergence of the micro-macro Parareal Method for a Linear Scale-Separated
   Ornstein-Uhlenbeck SDE: extended version', arXiv:2501.19210,
   https://arxiv.org/abs/2501.19210. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2501_19210.OrnsteinUhlenbeck

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Normed.Algebra.Exponential
import TauCeti.Analysis.Normed.Operator.Exponential
import TauCeti.Analysis.ODE.Inhomogeneous

/-!
# Inhomogeneous Multiscale Covariance Trajectories, Steady-State Shifts, and Model Error Bounds

This module formalizes under standard Lean axioms the inhomogeneous covariance and reduced
slow-variance trajectories, step forcing vectors, steady-state shift formulas, standing-assumption
counterexamples on the full interval `(0, 1)`, repaired small-`ε` inhomogeneity bounds, uniform
transient model error on `(0, 1)`, and full inhomogeneous slow-variance approximation bounds for
the linear scale-separated Ornstein–Uhlenbeck SDE, following Bossuyt, Samaey, and Vandewalle
(`arXiv:2501.19210v1`).

## Main declarations

* `Papers.«arxiv-2501.19210».lemma_homogeneous_covariance_slow_bound`:
  uniform `[0, T]` slow-component supremum bound for the homogeneous covariance ODE.
* `Papers.«arxiv-2501.19210».ouInhomCovSol`, `Papers.«arxiv-2501.19210».ouFineCovForcing`,
  `Papers.«arxiv-2501.19210».hasDerivAt_ouInhomCovSol`,
  `Papers.«arxiv-2501.19210».eq_ouInhomCovSol_of_hasDerivAt`,
  `Papers.«arxiv-2501.19210».ouInhomCovSol_add`,
  `Papers.«arxiv-2501.19210».ouCovMatrix_ouInhomCovSol_eq_ouCovariance`,
  `Papers.«arxiv-2501.19210».ouFineCovForcing_eq_sub_one_inv`,
  `Papers.«arxiv-2501.19210».ouInhomCovSol_eq_add_sub_one_inv`,
  `Papers.«arxiv-2501.19210».ouInhomCovSol_eq_shifted_hom`:
  exact variation-of-constants solution and step forcing for the inhomogeneous 3-component
  covariance ODE, uniqueness, semigroup flow, Lyapunov bridge to `Matrix.ouCovariance`, and
  steady-state shift decompositions.
* `Papers.«arxiv-2501.19210».ouInhomReducedCovSol`,
  `Papers.«arxiv-2501.19210».ouCoarseCovForcing`,
  `Papers.«arxiv-2501.19210».hasDerivAt_ouInhomReducedCovSol`,
  `Papers.«arxiv-2501.19210».eq_ouInhomReducedCovSol_of_hasDerivAt`,
  `Papers.«arxiv-2501.19210».ouInhomReducedCovSol_add`,
  `Papers.«arxiv-2501.19210».ouCoarseCovForcing_eq`,
  `Papers.«arxiv-2501.19210».ouInhomReducedCovSol_eq`:
  exact variation-of-constants solution, step forcing, uniqueness, semigroup flow, and algebraic
  steady-state shift formulas for the reduced slow-variance ODE.
* `Papers.«arxiv-2501.19210».errata_inhomogeneity_assumptions`,
  `Papers.«arxiv-2501.19210».errata_lemma10_unbounded_on_Ioo`,
  `Papers.«arxiv-2501.19210».errata_cor1_unbounded_on_Ioo`,
  `Papers.«arxiv-2501.19210».errata_lemma11_unbounded_on_Ioo`:
  concrete parameters `(α, β, γ, ζ, σ, μMin) = (1, 1, -1/4, -1, 1, 1/5)` satisfying
  `HasOUCovarianceAssumptions` on `(0, 1)` on which `B_Σ(ε)⁻¹ b_Σ` diverges as `ε → 1⁻`.
* `Papers.«arxiv-2501.19210».restrictClassical_ouBSigmaInvCLM_ouForcingSigma`,
  `Papers.«arxiv-2501.19210».fastProjClassical_ouBSigmaInvCLM_ouForcingSigma`,
  `Papers.«arxiv-2501.19210».lemma_norm_inhomogeneity`,
  `Papers.«arxiv-2501.19210».lemma_norm_inhomogeneity_uniform`,
  `Papers.«arxiv-2501.19210».lemma_distance_from_initial_condition`,
  `Papers.«arxiv-2501.19210».lemma_steady_state_slow_variance_error`,
  `Papers.«arxiv-2501.19210».lemma_transient_model_error`:
  exact steady-state formulas, small-`ε` and uniform-`|λ_{Σ,ε}|` inhomogeneity bounds, steady-state
  slow-variance `O(ε)` error, and uniform `(0, 1)` transient model error.
* `Papers.«arxiv-2501.19210».lemma_nonhomogeneous_error`,
  `Papers.«arxiv-2501.19210».lemma_nonhomogeneous_error_of_hasDerivAt`,
  `Papers.«arxiv-2501.19210».exists_postBL_fastProj_ouInhomCovSol_bound`:
  uniform `O(ε)` slow-variance approximation error on `[0, T]` and post-boundary-layer `[t_BL, T]`
  fast-component boundedness for the inhomogeneous covariance trajectory.

## Source correspondence

* `the_rest.tex`, lines 809–836 (`\label{equation_properties_homogenised_system}`,
  `\label{lemma_my_2013_eq_2_14}`): `lemma_homogeneous_covariance_slow_bound`.
* `the_rest.tex`, lines 921–992 (`\label{section_properties_nonhomog_covariance}`,
  `\label{lemma_nonhomogeneous_error}`, `\label{theorem_1_non_homogeneous}`):
  `ouInhomCovSol`, `ouFineCovForcing`, `ouInhomReducedCovSol`, `ouCoarseCovForcing`,
  `lemma_nonhomogeneous_error`, `lemma_nonhomogeneous_error_of_hasDerivAt`,
  `exists_postBL_fastProj_ouInhomCovSol_bound`.
* `appendices.tex`, lines 109–428 (`\label{lemma_norm_inhomogeneity}`,
  `\label{lemma_distance_from_initial_condition}`, `\label{easy_corrolary}`, `\label{yow_eq}`,
  `\label{lemma_how_far_do_nonhomog_steady_states_lie_apart}`):
  `restrictClassical_ouBSigmaInvCLM_ouForcingSigma`, `lemma_norm_inhomogeneity`,
  `lemma_norm_inhomogeneity_uniform`, `lemma_distance_from_initial_condition`,
  `lemma_steady_state_slow_variance_error`, `lemma_transient_model_error`.
-/

public section

noncomputable section

open Filter MeasureTheory NormedSpace Set
open scoped InnerProductSpace Matrix Topology

namespace Papers.arxiv_2501_19210

/-! ### Part 1: Homogeneous Multiscale Covariance Slow-Component Bound -/

section HomogeneousSlowBound

/-- **Homogeneous covariance slow-component supremum bound**: under `0 < μMin`, uniform spectral
margin `HasSpectralMargin (ouASigma α β γ ζ ε) μMin` on `(0, 1)`, and horizon `0 < T`, there exist
`ε₀ ∈ (0, 1)` and `C > 0` independent of `ε` and `s₀` such that for all `ε ∈ (0, ε₀)` and every
initial covariance state `s₀ : MicroState 2`, the slow component along `[0, T]` satisfies
`sSup ((fun t ↦ |restrictClassical (sHom t)|) '' Set.Icc 0 T) ≤ C * (|sx₀| + ε * ‖sy₀‖)`. -/
theorem lemma_homogeneous_covariance_slow_bound {α β γ ζ μMin T : ℝ} (hμ : 0 < μMin)
    (hA : ∀ ε ∈ Set.Ioo (0 : ℝ) 1, HasSpectralMargin (ouASigma α β γ ζ ε) μMin) (hT : 0 < T) :
    ∃ ε₀ ∈ Set.Ioo (0 : ℝ) 1, ∃ C : ℝ, 0 < C ∧
      ∀ ε ∈ Set.Ioo 0 ε₀, ∀ s₀ : MicroState 2,
        let sx₀ := restrictClassical s₀
        let sy₀ := fastProjClassical s₀
        let sHom := multiscaleSol (2 * α) (ouPSigma β) (ouQSigma γ) (ouASigma α β γ ζ ε) ε s₀
        let sSlow := (fun t ↦ |restrictClassical (sHom t)|) '' Set.Icc 0 T
        sSlow.Nonempty ∧ BddAbove sSlow ∧ sSup sSlow ≤ C * (|sx₀| + ε * ‖sy₀‖) := by
  obtain ⟨C_A, hCA_pos, hExp, hInv⟩ := lemma_property_matrix_A_Sigma hμ hA
  obtain ⟨ε₀, hε₀_mem, C, hC_pos, hUni⟩ := exists_uniform_multiscale_bounds (2 * α)
    (ouPSigma β) (ouQSigma γ) (ouASigma α β γ ζ) hμ hT hCA_pos
    (fun ε hε ↦ (hA ε hε).isUnit) hExp hInv
  refine ⟨ε₀, hε₀_mem, C, hC_pos, fun ε hε s₀ ↦ ?_⟩
  intro sx₀ sy₀ sHom sSlow
  obtain ⟨_, hu⟩ := hUni ε hε
  obtain ⟨_, hb2, _, _⟩ := hu s₀
  have hne : sSlow.Nonempty := (Set.nonempty_Icc.mpr hT.le).image _
  refine ⟨hne, ⟨_, by rintro _ ⟨t, ht, rfl⟩; exact hb2 t ht⟩,
    csSup_le hne (by rintro _ ⟨t, ht, rfl⟩; exact hb2 t ht)⟩

end HomogeneousSlowBound

/-! ### Part 2: Exact Inhomogeneous Covariance and Reduced Variance Trajectories -/

section InhomogeneousTrajectories

/-- Exact variation-of-constants trajectory of the inhomogeneous 3-component covariance ODE
`S'(t) = ouBSigmaCLM α β γ ζ ε (S(t)) + ouForcingSigma σ ε` from initial state `S₀`. -/
def ouInhomCovSol (α β γ ζ σ ε : ℝ) (S₀ : MicroState 2) (t : ℝ) : MicroState 2 :=
  multiscaleSol (2 * α) (ouPSigma β) (ouQSigma γ) (ouASigma α β γ ζ ε) ε S₀ t +
    ∫ r in (0 : ℝ)..t, NormedSpace.exp (r • ouBSigmaCLM α β γ ζ ε) (ouForcingSigma σ ε)

/-- Definitional unfolding of `ouInhomCovSol`. -/
theorem ouInhomCovSol_def (α β γ ζ σ ε : ℝ) (S₀ : MicroState 2) (t : ℝ) :
    ouInhomCovSol α β γ ζ σ ε S₀ t =
      multiscaleSol (2 * α) (ouPSigma β) (ouQSigma γ) (ouASigma α β γ ζ ε) ε S₀ t +
        ∫ r in (0 : ℝ)..t,
          NormedSpace.exp (r • ouBSigmaCLM α β γ ζ ε) (ouForcingSigma σ ε) := by rfl

/-- Exact fine step forcing vector `∫ r in 0..Δt, exp (r • B_Σ(ε)) b_Σ` of the inhomogeneous
covariance ODE over step size `Δt`. -/
def ouFineCovForcing (α β γ ζ σ ε Δt : ℝ) : MicroState 2 :=
  ∫ r in (0 : ℝ)..Δt, NormedSpace.exp (r • ouBSigmaCLM α β γ ζ ε) (ouForcingSigma σ ε)

/-- Definitional unfolding of `ouFineCovForcing`. -/
theorem ouFineCovForcing_def (α β γ ζ σ ε Δt : ℝ) :
    ouFineCovForcing α β γ ζ σ ε Δt =
      ∫ r in (0 : ℝ)..Δt,
        NormedSpace.exp (r • ouBSigmaCLM α β γ ζ ε) (ouForcingSigma σ ε) := by rfl

/-- Decomposition of `ouInhomCovSol` into homogeneous propagation plus `ouFineCovForcing`. -/
theorem ouInhomCovSol_eq_multiscaleSol_add_ouFineCovForcing (α β γ ζ σ ε : ℝ)
    (S₀ : MicroState 2) (t : ℝ) :
    ouInhomCovSol α β γ ζ σ ε S₀ t =
      multiscaleSol (2 * α) (ouPSigma β) (ouQSigma γ) (ouASigma α β γ ζ ε) ε S₀ t +
        ouFineCovForcing α β γ ζ σ ε t := by rfl

/-- At `Δt = 0`, `ouFineCovForcing` vanishes. -/
@[simp, grind =] theorem ouFineCovForcing_zero (α β γ ζ σ ε : ℝ) :
    ouFineCovForcing α β γ ζ σ ε 0 = 0 := by
  rw [ouFineCovForcing_def, intervalIntegral.integral_same]

/-- At `t = 0`, `ouInhomCovSol` evaluates to the initial state `S₀`. -/
@[simp, grind =] theorem ouInhomCovSol_zero (α β γ ζ σ ε : ℝ) (S₀ : MicroState 2) :
    ouInhomCovSol α β γ ζ σ ε S₀ 0 = S₀ := by
  rw [ouInhomCovSol_def, multiscaleSol_zero, intervalIntegral.integral_same, add_zero]

private lemma continuous_exp_smul_apply {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] (B : X →L[ℝ] X) (v : X) :
    Continuous (fun r : ℝ ↦ NormedSpace.exp (r • B) v) :=
  (differentiable_exp_smul_const ℝ B).continuous.clm_apply continuous_const

private lemma hasDerivAt_integral_exp_smul {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] (B : X →L[ℝ] X) (v : X) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ ∫ r in (0 : ℝ)..s, NormedSpace.exp (r • B) v)
      (NormedSpace.exp (t • B) v) t := by
  have hc := continuous_exp_smul_apply B v
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 t)
    hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt

private lemma clm_apply_integral_exp_smul {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] (B : X →L[ℝ] X) (v : X) (t : ℝ) :
    B (∫ r in (0 : ℝ)..t, NormedSpace.exp (r • B) v) = NormedSpace.exp (t • B) v - v := by
  let D : ℝ → X := fun s ↦
    B (∫ r in (0 : ℝ)..s, NormedSpace.exp (r • B) v) - (NormedSpace.exp (s • B) v - v)
  have hcomm : ∀ s : ℝ, B (NormedSpace.exp (s • B) v) = NormedSpace.exp (s • B) (B v) :=
    fun s ↦ congrArg (fun C : X →L[ℝ] X ↦ C v) (((Commute.refl B).smul_right s).exp_right.eq)
  have hD_deriv : ∀ s : ℝ, HasDerivAt D 0 s := fun s ↦ by
    have h1 := B.hasFDerivAt.comp_hasDerivAt s (hasDerivAt_integral_exp_smul B v s)
    have h2 : HasDerivAt (fun r : ℝ ↦ NormedSpace.exp (r • B) v - v)
        (NormedSpace.exp (s • B) (B v)) s := by
      simpa [mul_apply_eq_comp] using
        ((hasDerivAt_exp_smul_const B s).clm_apply (hasDerivAt_const s v)).sub_const v
    refine (h1.sub h2).congr_deriv ?_
    change B (NormedSpace.exp (s • B) v) - NormedSpace.exp (s • B) (B v) = 0
    rw [hcomm s, sub_self]
  have hconst := is_const_of_deriv_eq_zero (fun s ↦ (hD_deriv s).differentiableAt)
    (fun s ↦ (hD_deriv s).deriv) t 0
  have hD0 : D 0 = 0 := by simp [D]
  exact sub_eq_zero.mp (hconst.trans hD0)

/-- Time derivative of `ouFineCovForcing`. -/
theorem hasDerivAt_ouFineCovForcing (α β γ ζ σ ε t : ℝ) :
    HasDerivAt (ouFineCovForcing α β γ ζ σ ε)
      (NormedSpace.exp (t • ouBSigmaCLM α β γ ζ ε) (ouForcingSigma σ ε)) t :=
  hasDerivAt_integral_exp_smul (ouBSigmaCLM α β γ ζ ε) (ouForcingSigma σ ε) t

/-- **Time derivative of `ouInhomCovSol`**: for all parameter values and all `t : ℝ`,
`ouInhomCovSol α β γ ζ σ ε S₀` solves `S'(t) = ouBSigmaCLM α β γ ζ ε (S(t)) + ouForcingSigma σ ε`.
-/
theorem hasDerivAt_ouInhomCovSol (α β γ ζ σ ε : ℝ) (S₀ : MicroState 2) (t : ℝ) :
    HasDerivAt (ouInhomCovSol α β γ ζ σ ε S₀)
      (ouBSigmaCLM α β γ ζ ε (ouInhomCovSol α β γ ζ σ ε S₀ t) + ouForcingSigma σ ε) t := by
  have h1 := (hasDerivAt_multiscaleSol (2 * α) (ouPSigma β) (ouQSigma γ)
    (ouASigma α β γ ζ ε) ε S₀ t).congr_deriv (by rw [← ouBSigmaCLM_def])
  have h2 := hasDerivAt_integral_exp_smul (ouBSigmaCLM α β γ ζ ε) (ouForcingSigma σ ε) t
  refine (h1.add h2).congr_deriv ?_
  rw [ouInhomCovSol_def, map_add, clm_apply_integral_exp_smul]
  abel

/-- **Global ODE uniqueness for `ouInhomCovSol`**: any curve `S : ℝ → MicroState 2` with `S 0 = S₀`
and `S'(t) = ouBSigmaCLM α β γ ζ ε (S t) + ouForcingSigma σ ε` on `ℝ` equals `ouInhomCovSol`. -/
theorem eq_ouInhomCovSol_of_hasDerivAt {α β γ ζ σ ε : ℝ} {S₀ : MicroState 2}
    {S : ℝ → MicroState 2} (hS₀ : S 0 = S₀)
    (hS : ∀ t, HasDerivAt S (ouBSigmaCLM α β γ ζ ε (S t) + ouForcingSigma σ ε) t) :
    S = ouInhomCovSol α β γ ζ σ ε S₀ := by
  obtain ⟨u, _, huniq⟩ := (ouBSigmaCLM α β γ ζ ε).existsUnique_hasDerivAt_add
    (f := fun _ ↦ ouForcingSigma σ ε) continuous_const S₀ 0
  have h1 : S = u := huniq S ⟨hS₀, hS⟩
  have h2 : ouInhomCovSol α β γ ζ σ ε S₀ = u := huniq _
    ⟨ouInhomCovSol_zero α β γ ζ σ ε S₀, hasDerivAt_ouInhomCovSol α β γ ζ σ ε S₀⟩
  exact h1.trans h2.symm

/-- **Semigroup/autonomous flow identity for `ouInhomCovSol`**: advancing over time `s + t` agrees
with advancing over `s` followed by `t`. -/
theorem ouInhomCovSol_add (α β γ ζ σ ε : ℝ) (S₀ : MicroState 2) (s t : ℝ) :
    ouInhomCovSol α β γ ζ σ ε S₀ (s + t) =
      ouInhomCovSol α β γ ζ σ ε (ouInhomCovSol α β γ ζ σ ε S₀ s) t := by
  let f : ℝ → MicroState 2 := fun r ↦ ouInhomCovSol α β γ ζ σ ε S₀ (s + r)
  have hf0 : f 0 = ouInhomCovSol α β γ ζ σ ε S₀ s := by
    change ouInhomCovSol α β γ ζ σ ε S₀ (s + 0) = _; rw [add_zero]
  have hfd : ∀ r : ℝ, HasDerivAt f (ouBSigmaCLM α β γ ζ ε (f r) + ouForcingSigma σ ε) r :=
    fun r ↦ by
      have hshift : HasDerivAt (fun u : ℝ ↦ s + u) 1 r := by
        simpa using (hasDerivAt_id r).const_add s
      exact ((hasDerivAt_ouInhomCovSol α β γ ζ σ ε S₀ (s + r)).scomp r hshift).congr_deriv
        (by simp [f])
  exact congrFun (eq_ouInhomCovSol_of_hasDerivAt hf0 hfd) t

/-- **Bridge from `ouInhomCovSol` to `Matrix.ouCovariance`**: for `0 < ε`, embedding
`ouInhomCovSol α β γ ζ σ ε S₀ t` as a `2 × 2` symmetric covariance matrix yields
`Matrix.ouCovariance (ouDriftMatrix α β γ ζ ε) (ouDiffusionMatrix σ ε) (ouCovMatrix S₀) t`. -/
theorem ouCovMatrix_ouInhomCovSol_eq_ouCovariance {ε : ℝ} (hε : 0 < ε) (α β γ ζ σ : ℝ)
    (S₀ : MicroState 2) (t : ℝ) :
    ouCovMatrix (ouInhomCovSol α β γ ζ σ ε S₀ t) =
      Matrix.ouCovariance (ouDriftMatrix α β γ ζ ε) (ouDiffusionMatrix σ ε)
        (ouCovMatrix S₀) t :=
  ouCovMatrix_eq_ouCovariance_of_hasDerivAt hε α β γ ζ σ
    (ouInhomCovSol_zero α β γ ζ σ ε S₀) (hasDerivAt_ouInhomCovSol α β γ ζ σ ε S₀) t

/-- **Algebraic steady-state formula for `ouFineCovForcing`**: when `ε ≠ 0`, `ouASigma` is
invertible, and `ouLambdaSigmaEps ≠ 0`, the step forcing integral equals
`(exp (t • B_Σ(ε)) - 1) (B_Σ(ε)⁻¹ b_Σ)`. -/
theorem ouFineCovForcing_eq_sub_one_inv {α β γ ζ ε : ℝ} (hε : ε ≠ 0)
    (hA : IsUnit (ouASigma α β γ ζ ε)) (hlam : ouLambdaSigmaEps α β γ ζ ε ≠ 0) (σ t : ℝ) :
    ouFineCovForcing α β γ ζ σ ε t =
      (NormedSpace.exp (t • ouBSigmaCLM α β γ ζ ε) - 1)
        (ouBSigmaInvCLM α β γ ζ ε (ouForcingSigma σ ε)) := by
  let x := ouBSigmaInvCLM α β γ ζ ε (ouForcingSigma σ ε)
  have hBx : ouBSigmaCLM α β γ ζ ε x = ouForcingSigma σ ε :=
    (lemma_inverse_B_Sigma hε hA hlam).2.2.2.2.1 (ouForcingSigma σ ε)
  have hduh := ContinuousLinearMap.exp_smul_apply_sub_eq_intervalIntegral
    (ouBSigmaCLM α β γ ζ ε) t x
  rw [hBx, ← ouFineCovForcing_def] at hduh
  rw [sub_apply, one_apply_eq_self]
  exact hduh.symm

/-- **Steady-state inhomogeneous decomposition of `ouInhomCovSol`**: when `B_Σ(ε)` is invertible,
`ouInhomCovSol` splits into the homogeneous solution plus `(exp (t • B_Σ(ε)) - 1) (B_Σ(ε)⁻¹ b_Σ)`.
-/
theorem ouInhomCovSol_eq_add_sub_one_inv {α β γ ζ ε : ℝ} (hε : ε ≠ 0)
    (hA : IsUnit (ouASigma α β γ ζ ε)) (hlam : ouLambdaSigmaEps α β γ ζ ε ≠ 0)
    (σ : ℝ) (S₀ : MicroState 2) (t : ℝ) :
    ouInhomCovSol α β γ ζ σ ε S₀ t =
      multiscaleSol (2 * α) (ouPSigma β) (ouQSigma γ) (ouASigma α β γ ζ ε) ε S₀ t +
        (NormedSpace.exp (t • ouBSigmaCLM α β γ ζ ε) - 1)
          (ouBSigmaInvCLM α β γ ζ ε (ouForcingSigma σ ε)) := by
  rw [ouInhomCovSol_eq_multiscaleSol_add_ouFineCovForcing,
    ouFineCovForcing_eq_sub_one_inv hε hA hlam]

/-- **Shifted homogeneous representation of `ouInhomCovSol`**: when `B_Σ(ε)` is invertible,
`ouInhomCovSol` equals the homogeneous flow started from `S₀ + B_Σ(ε)⁻¹ b_Σ` shifted by
`-B_Σ(ε)⁻¹ b_Σ`. -/
theorem ouInhomCovSol_eq_shifted_hom {α β γ ζ ε : ℝ} (hε : ε ≠ 0)
    (hA : IsUnit (ouASigma α β γ ζ ε)) (hlam : ouLambdaSigmaEps α β γ ζ ε ≠ 0)
    (σ : ℝ) (S₀ : MicroState 2) (t : ℝ) :
    ouInhomCovSol α β γ ζ σ ε S₀ t =
      multiscaleSol (2 * α) (ouPSigma β) (ouQSigma γ) (ouASigma α β γ ζ ε) ε
        (S₀ + ouBSigmaInvCLM α β γ ζ ε (ouForcingSigma σ ε)) t -
        ouBSigmaInvCLM α β γ ζ ε (ouForcingSigma σ ε) := by
  rw [ouInhomCovSol_eq_add_sub_one_inv hε hA hlam, multiscaleSol_add_init,
    sub_apply, one_apply_eq_self,
    multiscaleSol_def (2 * α) (ouPSigma β) (ouQSigma γ) (ouASigma α β γ ζ ε) ε
      (ouBSigmaInvCLM α β γ ζ ε (ouForcingSigma σ ε)), ← ouBSigmaCLM_def]
  abel

/-- Exact variation-of-constants trajectory of the reduced scalar slow-variance ODE
`S_X'(t) = ouLambdaSigma α β γ ζ * S_X(t) + σ ^ 2` from initial value `sx₀`. -/
def ouInhomReducedCovSol (α β γ ζ σ sx₀ t : ℝ) : ℝ :=
  reducedSol (ouLambdaSigma α β γ ζ) sx₀ t +
    ∫ r in (0 : ℝ)..t, Real.exp (ouLambdaSigma α β γ ζ * r) * σ ^ 2

/-- Definitional unfolding of `ouInhomReducedCovSol`. -/
theorem ouInhomReducedCovSol_def (α β γ ζ σ sx₀ t : ℝ) :
    ouInhomReducedCovSol α β γ ζ σ sx₀ t =
      reducedSol (ouLambdaSigma α β γ ζ) sx₀ t +
        ∫ r in (0 : ℝ)..t, Real.exp (ouLambdaSigma α β γ ζ * r) * σ ^ 2 := by rfl

/-- Exact coarse step forcing scalar `∫ r in 0..Δt, exp (λ_Σ * r) * σ ^ 2` of the reduced
slow-variance ODE over step size `Δt`. -/
def ouCoarseCovForcing (α β γ ζ σ Δt : ℝ) : ℝ :=
  ∫ r in (0 : ℝ)..Δt, Real.exp (ouLambdaSigma α β γ ζ * r) * σ ^ 2

/-- Definitional unfolding of `ouCoarseCovForcing`. -/
theorem ouCoarseCovForcing_def (α β γ ζ σ Δt : ℝ) :
    ouCoarseCovForcing α β γ ζ σ Δt =
      ∫ r in (0 : ℝ)..Δt, Real.exp (ouLambdaSigma α β γ ζ * r) * σ ^ 2 := by rfl

/-- Decomposition of `ouInhomReducedCovSol` into homogeneous propagation plus
`ouCoarseCovForcing`. -/
theorem ouInhomReducedCovSol_eq_reducedSol_add_ouCoarseCovForcing (α β γ ζ σ sx₀ t : ℝ) :
    ouInhomReducedCovSol α β γ ζ σ sx₀ t =
      reducedSol (ouLambdaSigma α β γ ζ) sx₀ t + ouCoarseCovForcing α β γ ζ σ t := by rfl

/-- At `Δt = 0`, `ouCoarseCovForcing` vanishes. -/
@[simp, grind =] theorem ouCoarseCovForcing_zero (α β γ ζ σ : ℝ) :
    ouCoarseCovForcing α β γ ζ σ 0 = 0 := by
  rw [ouCoarseCovForcing_def, intervalIntegral.integral_same]

/-- At `t = 0`, `ouInhomReducedCovSol` evaluates to `sx₀`. -/
@[simp, grind =] theorem ouInhomReducedCovSol_zero (α β γ ζ σ sx₀ : ℝ) :
    ouInhomReducedCovSol α β γ ζ σ sx₀ 0 = sx₀ := by
  rw [ouInhomReducedCovSol_def, reducedSol_zero, intervalIntegral.integral_same, add_zero]

private lemma mul_integral_exp_mul_sq (Λ σ t : ℝ) :
    Λ * (∫ r in (0 : ℝ)..t, Real.exp (Λ * r) * σ ^ 2) =
      Real.exp (Λ * t) * σ ^ 2 - σ ^ 2 := by
  let G : ℝ → ℝ := fun r ↦ Real.exp (Λ * r) * σ ^ 2
  have hGd : ∀ r ∈ uIcc (0 : ℝ) t, HasDerivAt G (Λ * (Real.exp (Λ * r) * σ ^ 2)) r :=
    fun r _ ↦ by
      have hl : HasDerivAt (fun u : ℝ ↦ Λ * u) Λ r := by simpa using (hasDerivAt_id r).const_mul Λ
      exact (hl.exp.mul_const (σ ^ 2)).congr_deriv (by ring)
  have hGc : Continuous (fun r : ℝ ↦ Λ * (Real.exp (Λ * r) * σ ^ 2)) := by fun_prop
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hGd (hGc.intervalIntegrable 0 t)
  rw [intervalIntegral.integral_const_mul] at hftc
  simpa [G] using hftc

/-- **Time derivative of `ouInhomReducedCovSol`**: for all parameter values and all `t : ℝ`,
`ouInhomReducedCovSol α β γ ζ σ sx₀` solves `S_X'(t) = ouLambdaSigma α β γ ζ * S_X(t) + σ ^ 2`. -/
theorem hasDerivAt_ouInhomReducedCovSol (α β γ ζ σ sx₀ t : ℝ) :
    HasDerivAt (ouInhomReducedCovSol α β γ ζ σ sx₀)
      (ouLambdaSigma α β γ ζ * ouInhomReducedCovSol α β γ ζ σ sx₀ t + σ ^ 2) t := by
  let Λ := ouLambdaSigma α β γ ζ
  have hc : Continuous (fun r : ℝ ↦ Real.exp (Λ * r) * σ ^ 2) := by fun_prop
  have h1 := hasDerivAt_reducedSol Λ sx₀ t
  have h2 := intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 t)
    hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  refine (h1.add h2).congr_deriv ?_
  rw [ouInhomReducedCovSol_def, mul_add, mul_integral_exp_mul_sq]
  ring

/-- **Global ODE uniqueness for `ouInhomReducedCovSol`**: any differentiable curve `X : ℝ → ℝ` with
`X 0 = sx₀` and `X'(t) = ouLambdaSigma α β γ ζ * X(t) + σ ^ 2` on `ℝ` equals
`ouInhomReducedCovSol`. -/
theorem eq_ouInhomReducedCovSol_of_hasDerivAt {α β γ ζ σ sx₀ : ℝ} {X : ℝ → ℝ}
    (hX₀ : X 0 = sx₀)
    (hX : ∀ t, HasDerivAt X (ouLambdaSigma α β γ ζ * X t + σ ^ 2) t) :
    X = ouInhomReducedCovSol α β γ ζ σ sx₀ := by
  let D : ℝ → ℝ := fun t ↦ X t - ouInhomReducedCovSol α β γ ζ σ sx₀ t
  have hD0 : D 0 = 0 := by simp [D, hX₀]
  have hDd : ∀ t, HasDerivAt D (ouLambdaSigma α β γ ζ * D t) t := fun t ↦
    ((hX t).sub (hasDerivAt_ouInhomReducedCovSol α β γ ζ σ sx₀ t)).congr_deriv (by dsimp [D]; ring)
  have hDeq := eq_reducedSol_of_hasDerivAt hD0 hDd
  funext t
  have ht := congrFun hDeq t
  rw [reducedSol_zero_init] at ht
  exact sub_eq_zero.mp ht

/-- **Semigroup/autonomous flow identity for `ouInhomReducedCovSol`**. -/
theorem ouInhomReducedCovSol_add (α β γ ζ σ sx₀ s t : ℝ) :
    ouInhomReducedCovSol α β γ ζ σ sx₀ (s + t) =
      ouInhomReducedCovSol α β γ ζ σ (ouInhomReducedCovSol α β γ ζ σ sx₀ s) t := by
  let f : ℝ → ℝ := fun r ↦ ouInhomReducedCovSol α β γ ζ σ sx₀ (s + r)
  have hf0 : f 0 = ouInhomReducedCovSol α β γ ζ σ sx₀ s := by
    change ouInhomReducedCovSol α β γ ζ σ sx₀ (s + 0) = _; rw [add_zero]
  have hfd : ∀ r : ℝ, HasDerivAt f (ouLambdaSigma α β γ ζ * f r + σ ^ 2) r := fun r ↦ by
    have hshift : HasDerivAt (fun u : ℝ ↦ s + u) 1 r := by
      simpa using (hasDerivAt_id r).const_add s
    exact ((hasDerivAt_ouInhomReducedCovSol α β γ ζ σ sx₀ (s + r)).scomp r hshift).congr_deriv
      (by simp [f])
  exact congrFun (eq_ouInhomReducedCovSol_of_hasDerivAt hf0 hfd) t

/-- **Closed-form formula for `ouCoarseCovForcing`** when `ouLambdaSigma α β γ ζ ≠ 0`. -/
theorem ouCoarseCovForcing_eq {α β γ ζ : ℝ} (hlam : ouLambdaSigma α β γ ζ ≠ 0) (σ Δt : ℝ) :
    ouCoarseCovForcing α β γ ζ σ Δt =
      (Real.exp (ouLambdaSigma α β γ ζ * Δt) - 1) * (σ ^ 2 / ouLambdaSigma α β γ ζ) := by
  have hmul := mul_integral_exp_mul_sq (ouLambdaSigma α β γ ζ) σ Δt
  rw [← ouCoarseCovForcing_def] at hmul
  apply mul_left_cancel₀ hlam
  rw [hmul]
  field_simp [hlam]

/-- **Closed-form steady-state decomposition of `ouInhomReducedCovSol`** when
`ouLambdaSigma α β γ ζ ≠ 0`. -/
theorem ouInhomReducedCovSol_eq {α β γ ζ : ℝ} (hlam : ouLambdaSigma α β γ ζ ≠ 0)
    (σ sx₀ t : ℝ) :
    ouInhomReducedCovSol α β γ ζ σ sx₀ t =
      reducedSol (ouLambdaSigma α β γ ζ) sx₀ t +
        (Real.exp (ouLambdaSigma α β γ ζ * t) - 1) * (σ ^ 2 / ouLambdaSigma α β γ ζ) := by
  rw [ouInhomReducedCovSol_eq_reducedSol_add_ouCoarseCovForcing, ouCoarseCovForcing_eq hlam]

/-- **Shifted homogeneous representation of `ouInhomReducedCovSol`** when
`ouLambdaSigma α β γ ζ ≠ 0`. -/
theorem ouInhomReducedCovSol_eq_shifted_hom {α β γ ζ : ℝ} (hlam : ouLambdaSigma α β γ ζ ≠ 0)
    (σ sx₀ t : ℝ) :
    ouInhomReducedCovSol α β γ ζ σ sx₀ t =
      reducedSol (ouLambdaSigma α β γ ζ) (sx₀ + σ ^ 2 / ouLambdaSigma α β γ ζ) t -
        σ ^ 2 / ouLambdaSigma α β γ ζ := by
  rw [ouInhomReducedCovSol_eq hlam, reducedSol_add_init,
    reducedSol_def (ouLambdaSigma α β γ ζ) (σ ^ 2 / ouLambdaSigma α β γ ζ)]
  ring

end InhomogeneousTrajectories

/-! ### Part 3: Exact Steady-State Formulas and Standing-Assumption Counterexamples on `(0, 1)` -/

section SteadyStateAndErrata

/-- **Exact slow-component formula for `ouBSigmaInvCLM ... (ouForcingSigma σ ε)`**: when `ε ≠ 0`
and `(ε * α + ζ) * ζ - γ * β * ε ≠ 0`,
`restrictClassical (B_Σ(ε)⁻¹ b_Σ) = σ² / λ_{Σ,ε} + (2 β² σ² ε) / (λ_{Σ,ε} det A_Σ(ε))`. -/
theorem restrictClassical_ouBSigmaInvCLM_ouForcingSigma {α β γ ζ σ ε : ℝ} (hε : ε ≠ 0)
    (hdet : (ε * α + ζ) * ζ - γ * β * ε ≠ 0) :
    restrictClassical (ouBSigmaInvCLM α β γ ζ ε (ouForcingSigma σ ε)) =
      σ ^ 2 / ouLambdaSigmaEps α β γ ζ ε +
        (2 * β ^ 2 * σ ^ 2 * ε) /
          (ouLambdaSigmaEps α β γ ζ ε * (ouASigma α β γ ζ ε).det) := by
  have hd_ne : (ouASigma α β γ ζ ε).det ≠ 0 := by
    rw [det_ouASigma]; exact mul_ne_zero two_ne_zero hdet
  rw [ouForcingSigma_def, ouBSigmaInvCLM_mkMicroState, restrictClassical_smul,
    restrictClassical_mkMicroState, ouASigma_inv_eq hdet, PiLp.inner_apply, Fin.sum_univ_two]
  simp only [ouPSigma_apply_zero, ouPSigma_apply_one, RCLike.inner_apply, conj_trivial,
    mul_zero, add_zero, zero_add, Matrix.toEuclideanCLM_apply_apply, Fin.sum_univ_two,
    Matrix.smul_apply, smul_eq_mul, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  have h1 : ε * ((ouASigma α β γ ζ ε).det⁻¹ * (β * ε) * (σ ^ 2 / ε) * (2 * β)) =
      (2 * β ^ 2 * σ ^ 2 * ε) / (ouASigma α β γ ζ ε).det := by
    field_simp [hε, hd_ne]
  rw [h1, mul_add, inv_mul_eq_div, div_eq_mul_inv (2 * β ^ 2 * σ ^ 2 * ε),
    ← mul_assoc, mul_comm (ouLambdaSigmaEps α β γ ζ ε)⁻¹, mul_assoc, ← mul_inv,
    ← div_eq_mul_inv]

/-- **Exact fast-projection formula for `ouBSigmaInvCLM ... (ouForcingSigma σ ε)`**: for `ε ≠ 0`,
`fastProjClassical (B_Σ(ε)⁻¹ b_Σ)` factors out `σ ^ 2 / ouLambdaSigmaEps α β γ ζ ε` against an
expression depending only on `(ouASigma α β γ ζ ε)⁻¹`, `ouPSigma β`, `ouQSigma γ`, and
`ouLambdaSigmaEps α β γ ζ ε`. -/
theorem fastProjClassical_ouBSigmaInvCLM_ouForcingSigma {α β γ ζ σ ε : ℝ} (hε : ε ≠ 0) :
    let Ainv := Matrix.toEuclideanCLM (𝕜 := ℝ) (ouASigma α β γ ζ ε)⁻¹
    let e₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
    fastProjClassical (ouBSigmaInvCLM α β γ ζ ε (ouForcingSigma σ ε)) =
      (σ ^ 2 / ouLambdaSigmaEps α β γ ζ ε) •
        (Ainv (ouQSigma γ) - ouLambdaSigmaEps α β γ ζ ε • Ainv e₁ +
          inner ℝ (ouPSigma β) (Ainv e₁) • Ainv (ouQSigma γ)) := by
  intro Ainv e₁
  have hsy : (WithLp.toLp 2 ![0, σ ^ 2 / ε] : EuclideanSpace ℝ (Fin 2)) = (σ ^ 2 / ε) • e₁ := by
    ext i; fin_cases i <;> simp [e₁]
  have hAinv_sy : Ainv (WithLp.toLp 2 ![0, σ ^ 2 / ε]) = (σ ^ 2 / ε) • Ainv e₁ := by
    rw [hsy, map_smul]
  rw [ouForcingSigma_def, ouBSigmaInvCLM_mkMicroState, fastProjClassical_smul,
    fastProjClassical_mkMicroState]
  change (ouLambdaSigmaEps α β γ ζ ε)⁻¹ •
      (σ ^ 2 • Ainv (ouQSigma γ) -
        (ε * ouLambdaSigmaEps α β γ ζ ε) • Ainv (WithLp.toLp 2 ![0, σ ^ 2 / ε]) +
        (ε * inner ℝ (ouPSigma β) (Ainv (WithLp.toLp 2 ![0, σ ^ 2 / ε]))) •
          Ainv (ouQSigma γ)) = _
  rw [hAinv_sy, inner_smul_right]
  ext i
  simp only [PiLp.smul_apply, PiLp.add_apply, PiLp.sub_apply, smul_eq_mul, div_eq_mul_inv]
  field_simp [hε]

private lemma errata_ouLambdaSigmaEps_eq {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1) :
    ouLambdaSigmaEps 1 1 (-1 / 4) (-1) ε = ((3 / 2) * (1 - ε)) / (1 - (3 / 4) * ε) := by
  have hden : (ε * 1 + (-1)) * (-1) - (-1 / 4) * 1 * ε = 1 - (3 / 4) * ε := by ring
  have hden_pos : 0 < 1 - (3 / 4) * ε := by linarith [hε.2]
  have hden_ne : (ε * 1 + (-1)) * (-1) - (-1 / 4) * 1 * ε ≠ 0 := by linarith
  rw [ouLambdaSigmaEps_eq hden_ne, hden, eq_div_iff hden_pos.ne']
  have hsub : (2 * (1 : ℝ) - 2 * 1 * (-1 / 4) * (-1) / (1 - 3 / 4 * ε)) * (1 - 3 / 4 * ε) =
      2 * (1 - 3 / 4 * ε) - (2 * 1 * (-1 / 4) * (-1) / (1 - 3 / 4 * ε)) * (1 - 3 / 4 * ε) := by
    ring
  rw [hsub, div_mul_cancel₀ _ hden_pos.ne']
  ring

/-- **Standing-assumption satisfaction for the `(1, 1, -1/4, -1, 1/5)` counterexample**:
`ouASigma 1 1 (-1/4) (-1) ε` has uniform spectral margin `1 / 5` on `(0, 1)`,
`ouLambdaSigma = 3 / 2 ≠ 0`, and `ouLambdaSigmaEps = ((3/2) * (1 - ε)) / (1 - (3/4) * ε) > 0` on
`(0, 1)`. -/
theorem errata_inhomogeneity_assumptions :
    HasOUCovarianceAssumptions 1 1 (-1 / 4) (-1) (1 / 5) := by
  have hμ : (0 : ℝ) < 1 / 5 := by norm_num
  have hmargin : ∀ ε ∈ Set.Ioo (0 : ℝ) 1,
      HasSpectralMargin (ouASigma 1 1 (-1 / 4) (-1) ε) (1 / 5) := fun ε hε ↦ by
    rw [hasSpectralMargin_fin_two_iff hμ]
    simp only [Matrix.trace_fin_two, Matrix.det_fin_two, Matrix.sub_apply, Matrix.smul_apply,
      ouASigma_apply_zero_zero, ouASigma_apply_zero_one, ouASigma_apply_one_zero,
      ouASigma_apply_one_one, Matrix.one_apply_eq,
      Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
      Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0), smul_eq_mul, mul_one, mul_zero, sub_zero]
    exact ⟨by linarith [hε.2], by linarith [hε.2]⟩
  have hlam0 : ouLambdaSigma 1 1 (-1 / 4) (-1) ≠ 0 := by
    rw [ouLambdaSigma_def]; norm_num
  refine ⟨hmargin, hlam0, fun ε hε ↦ ?_⟩
  rw [errata_ouLambdaSigmaEps_eq hε]
  exact (div_pos (by linarith [hε.2]) (by linarith [hε.2])).ne'

private lemma errata_fastProj_zero_eq {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1) :
    fastProjClassical (ouBSigmaInvCLM 1 1 (-1 / 4) (-1) ε (ouForcingSigma 1 ε)) 0 =
      -(1 + (1 / 4) * ε) / (6 * (1 - (3 / 4) * ε) * (1 - ε)) -
        ε / (2 * (1 - (3 / 4) * ε)) := by
  have hε_ne : ε ≠ 0 := hε.1.ne'
  have hd_pos : 0 < 1 - (3 / 4) * ε := by linarith [hε.2]
  have h1_pos : 0 < 1 - ε := by linarith [hε.2]
  have hdet : (ε * 1 + (-1)) * (-1) - (-1 / 4) * 1 * ε ≠ 0 := by linarith
  have hdet_val : (ouASigma 1 1 (-1 / 4) (-1) ε).det = 2 * (1 - (3 / 4) * ε) := by
    rw [det_ouASigma]; ring
  rw [fastProjClassical_ouBSigmaInvCLM_ouForcingSigma hε_ne]
  simp only [PiLp.smul_apply, PiLp.add_apply, PiLp.sub_apply, smul_eq_mul,
    ouASigma_inv_eq hdet, hdet_val, PiLp.inner_apply, Fin.sum_univ_two,
    ouPSigma_apply_zero, ouPSigma_apply_one, ouQSigma_apply_zero, ouQSigma_apply_one,
    RCLike.inner_apply, conj_trivial, Matrix.toEuclideanCLM_apply_apply,
    Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    errata_ouLambdaSigmaEps_eq hε]
  field_simp [hd_pos.ne', h1_pos.ne']
  ring

/-- **Counterexample to uniform `(0, 1)` boundedness of `fastProjClassical (B_Σ(ε)⁻¹ b_Σ)`**: under
the standing-assumption parameters `(1, 1, -1/4, -1, 1, 1/5)`,
`‖fastProjClassical (ouBSigmaInvCLM 1 1 (-1/4) (-1) ε (ouForcingSigma 1 ε))‖` diverges as
`ε → 1⁻` and is unbounded on `Set.Ioo 0 1`. -/
theorem errata_lemma10_unbounded_on_Ioo :
    ¬ ∃ C : ℝ, ∀ ε ∈ Set.Ioo (0 : ℝ) 1,
      ‖fastProjClassical (ouBSigmaInvCLM 1 1 (-1 / 4) (-1) ε (ouForcingSigma 1 ε))‖ ≤ C := by
  rintro ⟨C, hC⟩
  let M : ℝ := max C 1 + 1
  have hM_gt_C : C < M := by dsimp [M]; linarith [le_max_left C 1]
  have hM_ge_two : 2 ≤ M := by dsimp [M]; linarith [le_max_right C 1]
  let ε : ℝ := max (1 / 2) (1 - 1 / (6 * M))
  have h6M_pos : 0 < 6 * M := by linarith
  have hfrac_pos : 0 < 1 / (6 * M) := div_pos one_pos h6M_pos
  have hε_mem : ε ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨lt_of_lt_of_le (by norm_num) (le_max_left _ _),
      max_lt (by norm_num) (by linarith)⟩
  have h1_sub_le : 1 - ε ≤ 1 / (6 * M) := by
    have hge : 1 - 1 / (6 * M) ≤ ε := le_max_right _ _
    linarith
  have h1_pos : 0 < 1 - ε := by linarith [hε_mem.2]
  have hd_pos : 0 < 1 - (3 / 4) * ε := by linarith [hε_mem.2]
  have hd_le_one : 1 - (3 / 4) * ε ≤ 1 := by linarith [hε_mem.1]
  let v := fastProjClassical (ouBSigmaInvCLM 1 1 (-1 / 4) (-1) ε (ouForcingSigma 1 ε))
  have hcoord_le_norm : |v 0| ≤ ‖v‖ := by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v (0 : Fin 2)
  have hv0_eq := errata_fastProj_zero_eq hε_mem
  have hterm1 : M ≤ (1 + (1 / 4) * ε) / (6 * (1 - (3 / 4) * ε) * (1 - ε)) := by
    have hden_pos : 0 < 6 * (1 - (3 / 4) * ε) * (1 - ε) := by positivity
    rw [le_div_iff₀ hden_pos]
    have h1 : 6 * (1 - (3 / 4) * ε) * (1 - ε) ≤ 6 * 1 * (1 / (6 * M)) :=
      mul_le_mul (by linarith) h1_sub_le h1_pos.le (by positivity)
    have h2 : M * (6 * (1 - (3 / 4) * ε) * (1 - ε)) ≤ M * (6 * 1 * (1 / (6 * M))) :=
      mul_le_mul_of_nonneg_left h1 (by linarith)
    have h3 : M * (6 * 1 * (1 / (6 * M))) = 1 := by field_simp [h6M_pos.ne']
    linarith [hε_mem.1]
  have hterm2 : 0 ≤ ε / (2 * (1 - (3 / 4) * ε)) :=
    div_nonneg hε_mem.1.le (by linarith)
  have habs_ge : M ≤ |v 0| := by
    have hv0_neg : v 0 ≤ -M := by
      change fastProjClassical _ 0 ≤ -M
      rw [hv0_eq, neg_div]
      linarith
    have habs : -v 0 ≤ |v 0| := neg_le_abs (v 0)
    linarith
  have hv_le_C : ‖v‖ ≤ C := hC ε hε_mem
  linarith

/-- **Counterexample to uniform `(0, 1)` shifted initial-distance bound**: under the standing
assumptions `(1, 1, -1/4, -1, 1, 1/5)`, there is no `ε`-independent `C` bounding
`‖fastProjClassical (S₀ - B_Σ(ε)⁻¹ b_Σ)‖ ≤ ‖fastProjClassical S₀‖ + C` over all `ε ∈ (0, 1)`. -/
theorem errata_cor1_unbounded_on_Ioo :
    ¬ ∃ C : ℝ, ∀ ε ∈ Set.Ioo (0 : ℝ) 1, ∀ S₀ : MicroState 2,
      ‖fastProjClassical (S₀ - ouBSigmaInvCLM 1 1 (-1 / 4) (-1) ε (ouForcingSigma 1 ε))‖ ≤
        ‖fastProjClassical S₀‖ + C := by
  rintro ⟨C, hC⟩
  refine errata_lemma10_unbounded_on_Ioo ⟨C, fun ε hε ↦ ?_⟩
  simpa using hC ε hε 0

/-- **Counterexample to the stray second quantifier `∀ ε ∈ (0, 1)` in the steady-state slow
variance error**: under `(1, 1, -1/4, -1, 1, 1/5)`,
`|1 ^ 2 / ouLambdaSigma - restrictClassical (B_Σ(ε)⁻¹ b_Σ)| = (5 * ε) / (6 * (1 - ε))`, so no `C`
satisfies `≤ C * ε` on all of `Set.Ioo 0 1`. -/
theorem errata_lemma11_unbounded_on_Ioo :
    ¬ ∃ C : ℝ, ∀ ε ∈ Set.Ioo (0 : ℝ) 1,
      |1 ^ 2 / ouLambdaSigma 1 1 (-1 / 4) (-1) -
        restrictClassical (ouBSigmaInvCLM 1 1 (-1 / 4) (-1) ε (ouForcingSigma 1 ε))| ≤
        C * ε := by
  rintro ⟨C, hC⟩
  let M : ℝ := max C 1 + 1
  have hM_gt_C : C < M := by dsimp [M]; linarith [le_max_left C 1]
  have hM_ge_two : 2 ≤ M := by dsimp [M]; linarith [le_max_right C 1]
  let ε : ℝ := max (1 / 2) (1 - 5 / (6 * M))
  have h6M_pos : 0 < 6 * M := by linarith
  have hfrac_pos : 0 < 5 / (6 * M) := div_pos (by norm_num) h6M_pos
  have hfrac_lt_one : 5 / (6 * M) < 1 := (div_lt_one h6M_pos).mpr (by linarith)
  have hε_mem : ε ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨lt_of_lt_of_le (by norm_num) (le_max_left _ _),
      max_lt (by norm_num) (by linarith)⟩
  have h1_pos : 0 < 1 - ε := by linarith [hε_mem.2]
  have hd_pos : 0 < 1 - (3 / 4) * ε := by linarith [hε_mem.2]
  have hd4_ne : 4 - 3 * ε ≠ 0 := by linarith [hε_mem.2]
  have hdet : (ε * 1 + (-1)) * (-1) - (-1 / 4) * 1 * ε ≠ 0 := by linarith
  have hdet_val : (ouASigma 1 1 (-1 / 4) (-1) ε).det = 2 * (1 - (3 / 4) * ε) := by
    rw [det_ouASigma]; ring
  have hlam0 : ouLambdaSigma 1 1 (-1 / 4) (-1) = 3 / 2 := by
    rw [ouLambdaSigma_def]; norm_num
  have hdiff : 1 ^ 2 / ouLambdaSigma 1 1 (-1 / 4) (-1) -
      restrictClassical (ouBSigmaInvCLM 1 1 (-1 / 4) (-1) ε (ouForcingSigma 1 ε)) =
      -((5 * ε) / (6 * (1 - ε))) := by
    rw [restrictClassical_ouBSigmaInvCLM_ouForcingSigma hε_mem.1.ne' hdet,
      errata_ouLambdaSigmaEps_eq hε_mem, hdet_val, hlam0]
    field_simp [hd_pos.ne', h1_pos.ne', hd4_ne]
    ring
  have hpos_val : 0 < (5 * ε) / (6 * (1 - ε)) :=
    div_pos (by linarith [hε_mem.1]) (by positivity)
  have habs_eq : |1 ^ 2 / ouLambdaSigma 1 1 (-1 / 4) (-1) -
      restrictClassical (ouBSigmaInvCLM 1 1 (-1 / 4) (-1) ε (ouForcingSigma 1 ε))| =
      (5 / (6 * (1 - ε))) * ε := by
    rw [hdiff, abs_neg, abs_of_pos hpos_val]
    ring
  have h1_sub_le : 1 - ε ≤ 5 / (6 * M) := by
    have hge : 1 - 5 / (6 * M) ≤ ε := le_max_right _ _
    linarith
  have hM_le : M ≤ 5 / (6 * (1 - ε)) := by
    rw [le_div_iff₀ (by positivity)]
    have h1 : M * (6 * (1 - ε)) ≤ M * (6 * (5 / (6 * M))) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    have h2 : M * (6 * (5 / (6 * M))) = 5 := by field_simp [h6M_pos.ne']
    linarith
  have hbd := hC ε hε_mem
  rw [habs_eq] at hbd
  have hle_C : 5 / (6 * (1 - ε)) ≤ C := le_of_mul_le_mul_right hbd hε_mem.1
  linarith

end SteadyStateAndErrata

/-! ### Part 4: Repaired Small-`ε` Inhomogeneity Bounds and Uniform Transient Model Error -/

section RepairedInhomogeneityBounds

private lemma exists_eps_ouLambdaSigmaEps_lower_bound {α β γ ζ μMin : ℝ} (hμ : 0 < μMin)
    (hAssump : HasOUCovarianceAssumptions α β γ ζ μMin) :
    ∃ ε₀ ∈ Set.Ioo (0 : ℝ) 1, ∀ ε ∈ Set.Ioo 0 ε₀,
      |ouLambdaSigma α β γ ζ| / 2 ≤ |ouLambdaSigmaEps α β γ ζ ε| := by
  have hAss := hasOUCovarianceAssumptions_iff.mp hAssump
  have ⟨_, _, hζ_ne⟩ := zeta_le_neg_of_hasSpectralMargin_ouASigma hμ hAss.1
  have hlam_pos : 0 < |ouLambdaSigma α β γ ζ| / 2 :=
    half_pos (abs_pos.mpr hAss.2.1)
  have htend := Metric.tendsto_nhds.mp (tendsto_ouLambdaSigmaEps_nhds_zero hζ_ne α β γ)
    (|ouLambdaSigma α β γ ζ| / 2) hlam_pos
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp htend
  let ε₀ : ℝ := min δ (1 / 2)
  refine ⟨ε₀, ⟨lt_min hδ_pos (by norm_num), (min_le_right _ _).trans_lt (by norm_num)⟩,
    fun ε hε ↦ ?_⟩
  have hdist : dist ε 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hε.1]
    exact hε.2.trans_le (min_le_left _ _)
  have hclose := hδ hdist
  rw [Real.dist_eq] at hclose
  have htri := abs_sub_abs_le_abs_sub (ouLambdaSigma α β γ ζ) (ouLambdaSigmaEps α β γ ζ ε)
  rw [abs_sub_comm] at hclose
  linarith

private lemma norm_fastProj_ouBSigmaInv_le_of_lower {α β γ ζ μMin C_A lamMin : ℝ}
    (hμ : 0 < μMin) (hCA : 0 < C_A) (hLamMin : 0 < lamMin)
    (hInv : ∀ ε ∈ Set.Ioo (0 : ℝ) 1,
      ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (ouASigma α β γ ζ ε)⁻¹‖ ≤ C_A / μMin)
    {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1)
    (hLam : lamMin ≤ |ouLambdaSigmaEps α β γ ζ ε|) (σ : ℝ) :
    ‖fastProjClassical (ouBSigmaInvCLM α β γ ζ ε (ouForcingSigma σ ε))‖ ≤
      (σ ^ 2 / lamMin) * ((C_A / μMin) * ‖ouQSigma γ‖ +
        (|2 * α| + ‖ouPSigma β‖ * ((C_A / μMin) * ‖ouQSigma γ‖)) * (C_A / μMin) +
        ‖ouPSigma β‖ * (C_A / μMin) ^ 2 * ‖ouQSigma γ‖) := by
  let Ainv := Matrix.toEuclideanCLM (𝕜 := ℝ) (ouASigma α β γ ζ ε)⁻¹
  let e₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
  have he1_norm : ‖e₁‖ = 1 := by
    have hsq : ‖e₁‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [e₁]
    exact (sq_eq_one_iff.mp hsq).resolve_right (by linarith [norm_nonneg e₁])
  have hAinv_le : ‖Ainv‖ ≤ C_A / μMin := hInv ε hε
  have hCAμ_nn : 0 ≤ C_A / μMin := div_nonneg hCA.le hμ.le
  have hAq_le : ‖Ainv (ouQSigma γ)‖ ≤ (C_A / μMin) * ‖ouQSigma γ‖ :=
    (ContinuousLinearMap.le_opNorm Ainv (ouQSigma γ)).trans
      (mul_le_mul_of_nonneg_right hAinv_le (norm_nonneg _))
  have hAe1_le : ‖Ainv e₁‖ ≤ C_A / μMin := by
    simpa [he1_norm] using (ContinuousLinearMap.le_opNorm Ainv e₁).trans
      (mul_le_mul_of_nonneg_right hAinv_le (norm_nonneg _))
  have hlam_upper : |ouLambdaSigmaEps α β γ ζ ε| ≤
      |2 * α| + ‖ouPSigma β‖ * ((C_A / μMin) * ‖ouQSigma γ‖) := by
    rw [ouLambdaSigmaEps_def, reducedLambda_def]
    exact (abs_add_le (2 * α) _).trans (add_le_add_right
      ((abs_real_inner_le_norm (ouPSigma β) (Ainv (ouQSigma γ))).trans
        (mul_le_mul_of_nonneg_left hAq_le (norm_nonneg _))) _)
  have hpAe1_le : |inner ℝ (ouPSigma β) (Ainv e₁)| ≤ ‖ouPSigma β‖ * (C_A / μMin) :=
    (abs_real_inner_le_norm (ouPSigma β) (Ainv e₁)).trans
      (mul_le_mul_of_nonneg_left hAe1_le (norm_nonneg _))
  rw [fastProjClassical_ouBSigmaInvCLM_ouForcingSigma hε.1.ne', norm_smul, Real.norm_eq_abs,
    abs_div, abs_of_nonneg (sq_nonneg σ)]
  have hcoef_le : σ ^ 2 / |ouLambdaSigmaEps α β γ ζ ε| ≤ σ ^ 2 / lamMin :=
    div_le_div_of_nonneg_left (sq_nonneg σ) hLamMin hLam
  have hvec_le : ‖Ainv (ouQSigma γ) - ouLambdaSigmaEps α β γ ζ ε • Ainv e₁ +
      inner ℝ (ouPSigma β) (Ainv e₁) • Ainv (ouQSigma γ)‖ ≤
      (C_A / μMin) * ‖ouQSigma γ‖ +
        (|2 * α| + ‖ouPSigma β‖ * ((C_A / μMin) * ‖ouQSigma γ‖)) * (C_A / μMin) +
        ‖ouPSigma β‖ * (C_A / μMin) ^ 2 * ‖ouQSigma γ‖ := by
    have ht12 := norm_sub_le (Ainv (ouQSigma γ)) (ouLambdaSigmaEps α β γ ζ ε • Ainv e₁)
    have ht123 := (norm_add_le
      (Ainv (ouQSigma γ) - ouLambdaSigmaEps α β γ ζ ε • Ainv e₁)
      (inner ℝ (ouPSigma β) (Ainv e₁) • Ainv (ouQSigma γ))).trans (add_le_add_left ht12 _)
    have hm2 : ‖ouLambdaSigmaEps α β γ ζ ε • Ainv e₁‖ ≤
        (|2 * α| + ‖ouPSigma β‖ * ((C_A / μMin) * ‖ouQSigma γ‖)) * (C_A / μMin) := by
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul hlam_upper hAe1_le (norm_nonneg _) (by positivity)
    have hm3 : ‖inner ℝ (ouPSigma β) (Ainv e₁) • Ainv (ouQSigma γ)‖ ≤
        ‖ouPSigma β‖ * (C_A / μMin) ^ 2 * ‖ouQSigma γ‖ := by
      rw [norm_smul, Real.norm_eq_abs]
      exact (mul_le_mul hpAe1_le hAq_le (norm_nonneg _) (by positivity)).trans_eq (by ring)
    exact ht123.trans (add_le_add (add_le_add hAq_le hm2) hm3)
  exact mul_le_mul hcoef_le hvec_le (norm_nonneg _) (div_nonneg (sq_nonneg σ) hLamMin.le)

/-- **Uniform `(0, 1)` fast-inhomogeneity bound under a uniform lower bound on `|λ_{Σ,ε}|`**:
when `HasOUCovarianceAssumptions α β γ ζ μMin` is strengthened with `0 < lamMin` and
`lamMin ≤ |ouLambdaSigmaEps α β γ ζ ε|` on `(0, 1)`, `‖fastProjClassical (B_Σ(ε)⁻¹ b_Σ)‖` is
uniformly bounded across all `ε ∈ Set.Ioo 0 1`. -/
theorem lemma_norm_inhomogeneity_uniform {α β γ ζ μMin lamMin : ℝ} (hμ : 0 < μMin)
    (hAssump : HasOUCovarianceAssumptions α β γ ζ μMin) (hLamMin : 0 < lamMin)
    (hLam : ∀ ε ∈ Set.Ioo (0 : ℝ) 1, lamMin ≤ |ouLambdaSigmaEps α β γ ζ ε|) (σ : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ ε ∈ Set.Ioo (0 : ℝ) 1,
      ‖fastProjClassical (ouBSigmaInvCLM α β γ ζ ε (ouForcingSigma σ ε))‖ ≤ C := by
  have hAss := hasOUCovarianceAssumptions_iff.mp hAssump
  obtain ⟨C_A, hCA_pos, _, hInv⟩ := lemma_property_matrix_A_Sigma hμ hAss.1
  let K : ℝ := (σ ^ 2 / lamMin) * ((C_A / μMin) * ‖ouQSigma γ‖ +
    (|2 * α| + ‖ouPSigma β‖ * ((C_A / μMin) * ‖ouQSigma γ‖)) * (C_A / μMin) +
    ‖ouPSigma β‖ * (C_A / μMin) ^ 2 * ‖ouQSigma γ‖)
  have hK_nn : 0 ≤ K := by dsimp [K]; positivity
  refine ⟨K + 1, by linarith, fun ε hε ↦ ?_⟩
  exact (norm_fastProj_ouBSigmaInv_le_of_lower hμ hCA_pos hLamMin hInv hε (hLam ε hε) σ).trans
    (by linarith)

/-- **Small-`ε` fast-inhomogeneity bound**: under `0 < μMin` and
`HasOUCovarianceAssumptions α β γ ζ μMin`, there exists `ε₀ ∈ (0, 1)` independent of `σ` such that
for every `σ : ℝ`, there exists `C > 0` with `‖fastProjClassical (B_Σ(ε)⁻¹ b_Σ)‖ ≤ C` for all
`ε ∈ (0, ε₀)`. -/
theorem lemma_norm_inhomogeneity {α β γ ζ μMin : ℝ} (hμ : 0 < μMin)
    (hAssump : HasOUCovarianceAssumptions α β γ ζ μMin) :
    ∃ ε₀ ∈ Set.Ioo (0 : ℝ) 1, ∀ σ : ℝ, ∃ C : ℝ, 0 < C ∧
      ∀ ε ∈ Set.Ioo 0 ε₀,
        ‖fastProjClassical (ouBSigmaInvCLM α β γ ζ ε (ouForcingSigma σ ε))‖ ≤ C := by
  have hAss := hasOUCovarianceAssumptions_iff.mp hAssump
  obtain ⟨ε₀, hε₀_mem, hLam_low⟩ := exists_eps_ouLambdaSigmaEps_lower_bound hμ hAssump
  obtain ⟨C_A, hCA_pos, _, hInv⟩ := lemma_property_matrix_A_Sigma hμ hAss.1
  let lamMin : ℝ := |ouLambdaSigma α β γ ζ| / 2
  have hLamMin_pos : 0 < lamMin := half_pos (abs_pos.mpr hAss.2.1)
  refine ⟨ε₀, hε₀_mem, fun σ ↦ ?_⟩
  let K : ℝ := (σ ^ 2 / lamMin) * ((C_A / μMin) * ‖ouQSigma γ‖ +
    (|2 * α| + ‖ouPSigma β‖ * ((C_A / μMin) * ‖ouQSigma γ‖)) * (C_A / μMin) +
    ‖ouPSigma β‖ * (C_A / μMin) ^ 2 * ‖ouQSigma γ‖)
  have hK_nn : 0 ≤ K := by dsimp [K]; positivity
  refine ⟨K + 1, by linarith, fun ε hε ↦ ?_⟩
  have hε_Ioo : ε ∈ Set.Ioo (0 : ℝ) 1 := ⟨hε.1, hε.2.trans hε₀_mem.2⟩
  exact (norm_fastProj_ouBSigmaInv_le_of_lower hμ hCA_pos hLamMin_pos hInv hε_Ioo
    (hLam_low ε hε) σ).trans (by linarith)

/-- **Small-`ε` distance between steady state and initial condition in the fast subspace**: under
`0 < μMin` and `HasOUCovarianceAssumptions α β γ ζ μMin`, there exists `ε₀ ∈ (0, 1)` independent of
`σ` and `S₀` such that for every `σ : ℝ`, some `C > 0` bounds both
`‖fastProjClassical (S₀ - B_Σ(ε)⁻¹ b_Σ)‖` and `‖fastProjClassical (S₀ + B_Σ(ε)⁻¹ b_Σ)‖` by
`‖fastProjClassical S₀‖ + C` for all `ε ∈ (0, ε₀)`. -/
theorem lemma_distance_from_initial_condition {α β γ ζ μMin : ℝ} (hμ : 0 < μMin)
    (hAssump : HasOUCovarianceAssumptions α β γ ζ μMin) :
    ∃ ε₀ ∈ Set.Ioo (0 : ℝ) 1, ∀ σ : ℝ, ∃ C : ℝ, 0 < C ∧
      ∀ ε ∈ Set.Ioo 0 ε₀, ∀ S₀ : MicroState 2,
        ‖fastProjClassical (S₀ - ouBSigmaInvCLM α β γ ζ ε (ouForcingSigma σ ε))‖ ≤
          ‖fastProjClassical S₀‖ + C ∧
        ‖fastProjClassical (S₀ + ouBSigmaInvCLM α β γ ζ ε (ouForcingSigma σ ε))‖ ≤
          ‖fastProjClassical S₀‖ + C := by
  obtain ⟨ε₀, hε₀_mem, h10⟩ := lemma_norm_inhomogeneity hμ hAssump
  refine ⟨ε₀, hε₀_mem, fun σ ↦ ?_⟩
  obtain ⟨C, hC_pos, hC⟩ := h10 σ
  refine ⟨C, hC_pos, fun ε hε S₀ ↦ ⟨?_, ?_⟩⟩
  · rw [fastProjClassical_sub]
    exact (norm_sub_le _ _).trans (add_le_add_right (hC ε hε) _)
  · rw [fastProjClassical_add]
    exact (norm_add_le _ _).trans (add_le_add_right (hC ε hε) _)

/-- **Steady-state slow-variance `O(ε)` error**: under `0 < μMin` and
`HasOUCovarianceAssumptions α β γ ζ μMin`, there exists `ε₀ ∈ (0, 1)` independent of `σ` such that
for every `σ : ℝ`, there exists `C > 0` with
`|σ ^ 2 / ouLambdaSigma α β γ ζ - restrictClassical (B_Σ(ε)⁻¹ b_Σ)| ≤ C * ε` for all
`ε ∈ (0, ε₀)`. -/
theorem lemma_steady_state_slow_variance_error {α β γ ζ μMin : ℝ} (hμ : 0 < μMin)
    (hAssump : HasOUCovarianceAssumptions α β γ ζ μMin) :
    ∃ ε₀ ∈ Set.Ioo (0 : ℝ) 1, ∀ σ : ℝ, ∃ C : ℝ, 0 < C ∧
      ∀ ε ∈ Set.Ioo 0 ε₀,
        |σ ^ 2 / ouLambdaSigma α β γ ζ -
          restrictClassical (ouBSigmaInvCLM α β γ ζ ε (ouForcingSigma σ ε))| ≤ C * ε := by
  have hAss := hasOUCovarianceAssumptions_iff.mp hAssump
  have ⟨_, _, hζ_ne⟩ := zeta_le_neg_of_hasSpectralMargin_ouASigma hμ hAss.1
  have hA_Icc := hasSpectralMargin_ouASigma_Icc_of_Ioo hμ hAss.1
  obtain ⟨ε₀, hε₀_mem, hLam_low⟩ := exists_eps_ouLambdaSigmaEps_lower_bound hμ hAssump
  let den : ℝ → ℝ := fun ε ↦ (ε * α + ζ) * ζ - γ * β * ε
  have hden_cont : Continuous den := by dsimp [den]; fun_prop
  have hden_ne : ∀ ε ∈ Set.Icc (0 : ℝ) 1, den ε ≠ 0 := fun ε hε ↦ by
    have hd : (ouASigma α β γ ζ ε).det ≠ 0 := (hA_Icc ε hε).det_ne_zero
    rw [det_ouASigma] at hd; exact (mul_ne_zero_iff.mp hd).2
  obtain ⟨M_den, hM_den⟩ :=
    isCompact_Icc.exists_bound_of_continuousOn (hden_cont.continuousOn.inv₀ hden_ne)
  let M₀ : ℝ := max M_den 0
  have hM₀_nn : 0 ≤ M₀ := le_max_right _ _
  let C_lam : ℝ := |2 * β * γ / ζ| * |α * ζ - γ * β| * M₀
  have hClam_nn : 0 ≤ C_lam := by dsimp [C_lam]; positivity
  let lam := ouLambdaSigma α β γ ζ
  have hlam_ne : lam ≠ 0 := hAss.2.1
  have hlam_abs_pos : 0 < |lam| := abs_pos.mpr hlam_ne
  refine ⟨ε₀, hε₀_mem, fun σ ↦ ?_⟩
  let C : ℝ := (2 * σ ^ 2 * C_lam) / |lam| ^ 2 + (2 * β ^ 2 * σ ^ 2 * M₀) / |lam| + 1
  have hC1_nn : 0 ≤ (2 * σ ^ 2 * C_lam) / |lam| ^ 2 :=
    div_nonneg (mul_nonneg (mul_nonneg zero_le_two (sq_nonneg σ)) hClam_nn) (sq_nonneg |lam|)
  have hC2_nn : 0 ≤ (2 * β ^ 2 * σ ^ 2 * M₀) / |lam| :=
    div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two (sq_nonneg β)) (sq_nonneg σ))
      hM₀_nn) hlam_abs_pos.le
  have hC_pos : 0 < C := by dsimp [C]; linarith
  refine ⟨C, hC_pos, fun ε hε ↦ ?_⟩
  have hε_Ioo : ε ∈ Set.Ioo (0 : ℝ) 1 := ⟨hε.1, hε.2.trans hε₀_mem.2⟩
  have hε_Icc : ε ∈ Set.Icc (0 : ℝ) 1 := ⟨hε.1.le, hε_Ioo.2.le⟩
  have hden_ε : den ε ≠ 0 := hden_ne ε hε_Icc
  have hinv_den_le : |(den ε)⁻¹| ≤ M₀ := by
    simpa only [Real.norm_eq_abs, Pi.inv_apply] using
      (hM_den ε hε_Icc).trans (le_max_left M_den 0)
  have hlam_diff : |lam - ouLambdaSigmaEps α β γ ζ ε| ≤ C_lam * ε := by
    dsimp only [lam]
    rw [ouLambdaSigma_sub_ouLambdaSigmaEps hζ_ne hden_ε]
    have hden_eq : (α * ζ - γ * β) * ε + ζ ^ 2 = den ε := by dsimp [den]; ring
    rw [hden_eq, div_eq_mul_inv, abs_mul, abs_mul, abs_neg, abs_mul, abs_of_pos hε.1]
    exact (mul_le_mul_of_nonneg_left hinv_den_le
      (mul_nonneg (abs_nonneg _) (mul_nonneg (abs_nonneg _) hε.1.le))).trans_eq
      (by dsimp [C_lam]; ring)
  have hlam_eps_low : |lam| / 2 ≤ |ouLambdaSigmaEps α β γ ζ ε| := hLam_low ε hε
  have hlam_eps_pos : 0 < |ouLambdaSigmaEps α β γ ζ ε| :=
    lt_of_lt_of_le (half_pos hlam_abs_pos) hlam_eps_low
  have hlam_eps_ne : ouLambdaSigmaEps α β γ ζ ε ≠ 0 := abs_pos.mp hlam_eps_pos
  rw [restrictClassical_ouBSigmaInvCLM_ouForcingSigma hε.1.ne' hden_ε]
  have hsplit : σ ^ 2 / lam -
      (σ ^ 2 / ouLambdaSigmaEps α β γ ζ ε +
        (2 * β ^ 2 * σ ^ 2 * ε) / (ouLambdaSigmaEps α β γ ζ ε * (ouASigma α β γ ζ ε).det)) =
      (σ ^ 2 / lam - σ ^ 2 / ouLambdaSigmaEps α β γ ζ ε) -
        (2 * β ^ 2 * σ ^ 2 * ε) / (ouLambdaSigmaEps α β γ ζ ε * (ouASigma α β γ ζ ε).det) := by
    ring
  rw [hsplit]
  have hpart1 : |σ ^ 2 / lam - σ ^ 2 / ouLambdaSigmaEps α β γ ζ ε| ≤
      ((2 * σ ^ 2 * C_lam) / |lam| ^ 2) * ε := by
    have halg : σ ^ 2 / lam - σ ^ 2 / ouLambdaSigmaEps α β γ ζ ε =
        -(σ ^ 2 * (lam - ouLambdaSigmaEps α β γ ζ ε)) / (lam * ouLambdaSigmaEps α β γ ζ ε) := by
      field_simp [hlam_ne, hlam_eps_ne]; ring
    rw [halg, abs_div, abs_neg, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg σ)]
    have hden_lb : |lam| ^ 2 / 2 ≤ |lam| * |ouLambdaSigmaEps α β γ ζ ε| := by
      have h1 := mul_le_mul_of_nonneg_left hlam_eps_low hlam_abs_pos.le
      linarith [sq |lam|]
    have hnum_ub : σ ^ 2 * |lam - ouLambdaSigmaEps α β γ ζ ε| ≤ σ ^ 2 * (C_lam * ε) :=
      mul_le_mul_of_nonneg_left hlam_diff (sq_nonneg σ)
    have hnum_nn : 0 ≤ σ ^ 2 * (C_lam * ε) :=
      mul_nonneg (sq_nonneg σ) (mul_nonneg hClam_nn hε.1.le)
    calc
      (σ ^ 2 * |lam - ouLambdaSigmaEps α β γ ζ ε|) / (|lam| * |ouLambdaSigmaEps α β γ ζ ε|)
        ≤ (σ ^ 2 * (C_lam * ε)) / (|lam| ^ 2 / 2) :=
          div_le_div₀ hnum_nn hnum_ub (by positivity) hden_lb
      _ = ((2 * σ ^ 2 * C_lam) / |lam| ^ 2) * ε := by field_simp [hlam_abs_pos.ne']
  have hpart2 : |(2 * β ^ 2 * σ ^ 2 * ε) /
      (ouLambdaSigmaEps α β γ ζ ε * (ouASigma α β γ ζ ε).det)| ≤
      ((2 * β ^ 2 * σ ^ 2 * M₀) / |lam|) * ε := by
    have hdet_eq : (ouASigma α β γ ζ ε).det = 2 * den ε := det_ouASigma α β γ ζ ε
    rw [hdet_eq]
    have hsimp : (2 * β ^ 2 * σ ^ 2 * ε) / (ouLambdaSigmaEps α β γ ζ ε * (2 * den ε)) =
        (β ^ 2 * σ ^ 2 * (den ε)⁻¹ / ouLambdaSigmaEps α β γ ζ ε) * ε := by
      field_simp [hlam_eps_ne, hden_ε]
    rw [hsimp, abs_mul, abs_div, abs_mul, abs_of_nonneg (mul_nonneg (sq_nonneg β) (sq_nonneg σ)),
      abs_of_pos hε.1]
    have hc1 : β ^ 2 * σ ^ 2 * |(den ε)⁻¹| / |ouLambdaSigmaEps α β γ ζ ε| ≤
        (β ^ 2 * σ ^ 2 * M₀) / (|lam| / 2) := by gcongr
    exact (mul_le_mul_of_nonneg_right hc1 hε.1.le).trans_eq (by field_simp [hlam_abs_pos.ne'])
  have htri_main := abs_sub (σ ^ 2 / lam - σ ^ 2 / ouLambdaSigmaEps α β γ ζ ε)
    ((2 * β ^ 2 * σ ^ 2 * ε) / (ouLambdaSigmaEps α β γ ζ ε * (ouASigma α β γ ζ ε).det))
  calc
    |(σ ^ 2 / lam - σ ^ 2 / ouLambdaSigmaEps α β γ ζ ε) -
        (2 * β ^ 2 * σ ^ 2 * ε) / (ouLambdaSigmaEps α β γ ζ ε * (ouASigma α β γ ζ ε).det)|
      ≤ ((2 * σ ^ 2 * C_lam) / |lam| ^ 2) * ε + ((2 * β ^ 2 * σ ^ 2 * M₀) / |lam|) * ε :=
        htri_main.trans (add_le_add hpart1 hpart2)
    _ ≤ C * ε := by
        have hsum_eq : ((2 * σ ^ 2 * C_lam) / |lam| ^ 2) * ε +
            ((2 * β ^ 2 * σ ^ 2 * M₀) / |lam|) * ε = (C - 1) * ε := by
          dsimp [C]; ring
        rw [hsum_eq]
        exact mul_le_mul_of_nonneg_right (by linarith) hε.1.le

private lemma norm_ouFineCovForcing_le_on_Icc {α β γ ζ σ ε₀ T : ℝ}
    (hε₀ : 0 < ε₀) (hT : 0 < T) :
    ∃ M_high : ℝ, 0 ≤ M_high ∧
      ∀ ε ∈ Set.Icc ε₀ 1, ∀ t ∈ Set.Icc (0 : ℝ) T,
        ‖ouFineCovForcing α β γ ζ σ ε t‖ ≤ M_high := by
  have hA_cont : Continuous (fun ε : ℝ ↦
      Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) (ouASigma α β γ ζ ε)) := by
    refine Matrix.continuous_toEuclideanCLM.comp (continuous_pi fun i ↦ continuous_pi fun j ↦ ?_)
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, ouASigma_apply_zero_zero, ouASigma_apply_zero_one,
        ouASigma_apply_one_zero, ouASigma_apply_one_one] <;> fun_prop
  obtain ⟨M_A, hM_A⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Set.Icc (0 : ℝ) 1) hA_cont.norm.continuousOn
  let M_A0 : ℝ := max M_A 0
  have hMA0_nn : 0 ≤ M_A0 := le_max_right _ _
  let M_B : ℝ := |2 * α| + ‖ouPSigma β‖ + ε₀⁻¹ * (‖ouQSigma γ‖ + M_A0)
  have hMB_nn : 0 ≤ M_B := by dsimp [M_B]; positivity
  let M_b : ℝ := σ ^ 2 + σ ^ 2 / ε₀
  have hMb_nn : 0 ≤ M_b := by dsimp [M_b]; positivity
  refine ⟨T * Real.exp (T * M_B) * M_b, by positivity, fun ε hε t ht ↦ ?_⟩
  have hε_pos : 0 < ε := lt_of_lt_of_le hε₀ hε.1
  have hε_Icc01 : ε ∈ Set.Icc (0 : ℝ) 1 := ⟨hε_pos.le, hε.2⟩
  have hMA_ε : ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) (ouASigma α β γ ζ ε)‖ ≤ M_A0 := by
    simpa only [Real.norm_eq_abs, abs_norm] using (hM_A ε hε_Icc01).trans (le_max_left M_A 0)
  have hB_norm : ‖ouBSigmaCLM α β γ ζ ε‖ ≤ M_B := by
    refine ContinuousLinearMap.opNorm_le_bound _ hMB_nn fun v ↦ ?_
    have h1 := le_abs_add_norm_fastProjClassical (ouBSigmaCLM α β γ ζ ε v)
    rw [ouBSigmaCLM_def, restrictClassical_multiscaleCLM, fastProjClassical_multiscaleCLM] at h1
    have hslow : |2 * α * restrictClassical v + inner ℝ (ouPSigma β) (fastProjClassical v)| ≤
        (|2 * α| + ‖ouPSigma β‖) * ‖v‖ := by
      calc
        |2 * α * restrictClassical v + inner ℝ (ouPSigma β) (fastProjClassical v)|
          ≤ |2 * α| * |restrictClassical v| + |inner ℝ (ouPSigma β) (fastProjClassical v)| := by
            rw [← abs_mul]; exact abs_add_le _ _
        _ ≤ |2 * α| * ‖v‖ + ‖ouPSigma β‖ * ‖v‖ :=
            add_le_add (mul_le_mul_of_nonneg_left (abs_restrictClassical_le_norm v) (abs_nonneg _))
              ((abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
                (norm_fastProjClassical_le_norm v) (norm_nonneg _)))
        _ = (|2 * α| + ‖ouPSigma β‖) * ‖v‖ := by ring
    have hfast : ‖ε⁻¹ • (restrictClassical v • ouQSigma γ -
        Matrix.toEuclideanCLM (𝕜 := ℝ) (ouASigma α β γ ζ ε) (fastProjClassical v))‖ ≤
        ε₀⁻¹ * (‖ouQSigma γ‖ + M_A0) * ‖v‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hε_pos]
      have hinv_le : ε⁻¹ ≤ ε₀⁻¹ := inv_anti₀ hε₀ hε.1
      have hsub := norm_sub_le (restrictClassical v • ouQSigma γ)
        (Matrix.toEuclideanCLM (𝕜 := ℝ) (ouASigma α β γ ζ ε) (fastProjClassical v))
      have hq : ‖restrictClassical v • ouQSigma γ‖ ≤ ‖ouQSigma γ‖ * ‖v‖ := by
        rw [norm_smul, Real.norm_eq_abs, mul_comm]
        exact mul_le_mul_of_nonneg_left (abs_restrictClassical_le_norm v) (norm_nonneg _)
      have hAv : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (ouASigma α β γ ζ ε) (fastProjClassical v)‖ ≤
          M_A0 * ‖v‖ :=
        (ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul hMA_ε (norm_fastProjClassical_le_norm v) (norm_nonneg _) hMA0_nn)
      have hsum_v : ‖restrictClassical v • ouQSigma γ -
          Matrix.toEuclideanCLM (𝕜 := ℝ) (ouASigma α β γ ζ ε) (fastProjClassical v)‖ ≤
          (‖ouQSigma γ‖ + M_A0) * ‖v‖ :=
        hsub.trans ((add_le_add hq hAv).trans_eq (by ring))
      exact (mul_le_mul hinv_le hsum_v (norm_nonneg _) (inv_nonneg.mpr hε₀.le)).trans_eq (by ring)
    exact (h1.trans (add_le_add hslow hfast)).trans_eq (by dsimp [M_B]; ring)
  have hb_norm : ‖ouForcingSigma σ ε‖ ≤ M_b := by
    rw [ouForcingSigma_def]
    have hfy : ‖(WithLp.toLp 2 ![0, σ ^ 2 / ε] : EuclideanSpace ℝ (Fin 2))‖ ≤ σ ^ 2 / ε₀ := by
      have hsq : ‖(WithLp.toLp 2 ![0, σ ^ 2 / ε] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 =
          (σ ^ 2 / ε) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp [Real.norm_eq_abs, sq_abs, abs_of_pos hε_pos]
      have heq : ‖(WithLp.toLp 2 ![0, σ ^ 2 / ε] : EuclideanSpace ℝ (Fin 2))‖ = σ ^ 2 / ε :=
        (sq_eq_sq₀ (norm_nonneg _) (div_nonneg (sq_nonneg σ) hε_pos.le)).mp hsq
      rw [heq]
      exact div_le_div_of_nonneg_left (sq_nonneg σ) hε₀ hε.1
    exact (norm_mkMicroState_le _ _).trans
      ((add_le_add (by rw [abs_of_nonneg (sq_nonneg σ)]) hfy).trans_eq (rfl))
  let +nondep : NormedAlgebra ℚ (MicroState 2 →L[ℝ] MicroState 2) := .restrictScalars ℚ ℝ _
  have hpt : ∀ r ∈ Set.Ioc (0 : ℝ) t,
      ‖NormedSpace.exp (r • ouBSigmaCLM α β γ ζ ε) (ouForcingSigma σ ε)‖ ≤
        Real.exp (T * M_B) * M_b := fun r hr ↦ by
    have hexp_le : ‖NormedSpace.exp (r • ouBSigmaCLM α β γ ζ ε)‖ ≤ Real.exp (T * M_B) := by
      refine (TauCeti.norm_exp_le_exp_norm ContinuousLinearMap.norm_id_le _).trans
        (Real.exp_le_exp.mpr ?_)
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr.1]
      exact mul_le_mul (hr.2.trans ht.2) hB_norm (norm_nonneg _) hT.le
    exact (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul hexp_le hb_norm (norm_nonneg _) (Real.exp_pos _).le)
  rw [ouFineCovForcing_def]
  calc
    ‖∫ r in (0 : ℝ)..t, NormedSpace.exp (r • ouBSigmaCLM α β γ ζ ε) (ouForcingSigma σ ε)‖
      ≤ ∫ _r in (0 : ℝ)..t, Real.exp (T * M_B) * M_b :=
        intervalIntegral.norm_integral_le_of_norm_le ht.1 (Eventually.of_forall hpt)
          intervalIntegrable_const
    _ = t * (Real.exp (T * M_B) * M_b) := by
        rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero]
    _ ≤ T * Real.exp (T * M_B) * M_b :=
        (mul_le_mul_of_nonneg_right ht.2 (by positivity)).trans_eq (by ring)

/-- **Uniform `(0, 1)` transient model error of the slow-variable variance**: under `0 < μMin`,
`HasOUCovarianceAssumptions α β γ ζ μMin`, and `0 < T`, for every `σ : ℝ` there exists `C > 0`
such that for **all** `ε ∈ Set.Ioo 0 1`, the supremum over `[0, T]` of the transient slow-variance
difference is bounded by `C * ε`. -/
theorem lemma_transient_model_error {α β γ ζ μMin T : ℝ} (hμ : 0 < μMin)
    (hAssump : HasOUCovarianceAssumptions α β γ ζ μMin) (hT : 0 < T) (σ : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ ε ∈ Set.Ioo (0 : ℝ) 1,
      let sTrans := (fun t ↦
        |(Real.exp (ouLambdaSigma α β γ ζ * t) - 1) * (σ ^ 2 / ouLambdaSigma α β γ ζ) -
          restrictClassical ((NormedSpace.exp (t • ouBSigmaCLM α β γ ζ ε) - 1)
            (ouBSigmaInvCLM α β γ ζ ε (ouForcingSigma σ ε)))|) '' Set.Icc 0 T
      sTrans.Nonempty ∧ BddAbove sTrans ∧ sSup sTrans ≤ C * ε := by
  have hAss := hasOUCovarianceAssumptions_iff.mp hAssump
  obtain ⟨C_A, hCA_pos, _, hInv⟩ := lemma_property_matrix_A_Sigma hμ hAss.1
  obtain ⟨ε₁, hε₁_mem, C_hom, hChom_pos, hHom⟩ :=
    lemma_homogeneous_covariance_bounds hμ hAss.1 hT
  obtain ⟨ε₂, hε₂_mem, C_slow, hCslow_pos, hSlow⟩ :=
    lemma_homogeneous_covariance_slow_bound hμ hAss.1 hT
  obtain ⟨ε₃, hε₃_mem, h10⟩ := lemma_norm_inhomogeneity hμ hAssump
  obtain ⟨C_fast, hCfast_pos, hFast⟩ := h10 σ
  obtain ⟨ε₄, hε₄_mem, h11⟩ := lemma_steady_state_slow_variance_error hμ hAssump
  obtain ⟨C_ss, hCss_pos, hSs⟩ := h11 σ
  let ε₀ : ℝ := min (min ε₁ ε₂) (min ε₃ ε₄)
  have hε₀_pos : 0 < ε₀ :=
    lt_min (lt_min hε₁_mem.1 hε₂_mem.1) (lt_min hε₃_mem.1 hε₄_mem.1)
  obtain ⟨M_high, hMhigh_nn, hHighBd⟩ :=
    norm_ouFineCovForcing_le_on_Icc (α := α) (β := β) (γ := γ) (ζ := ζ) (σ := σ) hε₀_pos hT
  let s_lim : ℝ := σ ^ 2 / ouLambdaSigma α β γ ζ
  let M_red : ℝ := (Real.exp (|ouLambdaSigma α β γ ζ| * T) + 1) * |s_lim|
  have hMred_nn : 0 ≤ M_red := by dsimp [M_red]; positivity
  let C_low : ℝ := C_hom * (|s_lim| + C_fast + |s_lim| * ((C_A / μMin) * ‖ouQSigma γ‖)) +
    C_slow * C_ss + C_ss
  have hClow_pos : 0 < C_low := by dsimp [C_low]; positivity
  let C : ℝ := max C_low ((M_red + M_high) / ε₀) + 1
  have hC_pos : 0 < C := lt_of_lt_of_le hClow_pos
    ((le_max_left _ _).trans (lt_add_one _).le)
  refine ⟨C, hC_pos, fun ε hε ↦ ?_⟩
  intro sTrans
  have hne : sTrans.Nonempty := (Set.nonempty_Icc.mpr hT.le).image _
  have hpt : ∀ t ∈ Set.Icc (0 : ℝ) T,
      |(Real.exp (ouLambdaSigma α β γ ζ * t) - 1) * s_lim -
        restrictClassical ((NormedSpace.exp (t • ouBSigmaCLM α β γ ζ ε) - 1)
          (ouBSigmaInvCLM α β γ ζ ε (ouForcingSigma σ ε)))| ≤ C * ε := fun t ht ↦ by
    by_cases hlow : ε < ε₀
    · have hε1 : ε ∈ Set.Ioo 0 ε₁ :=
        ⟨hε.1, hlow.trans_le ((min_le_left _ _).trans (min_le_left _ _))⟩
      have hε2 : ε ∈ Set.Ioo 0 ε₂ :=
        ⟨hε.1, hlow.trans_le ((min_le_left _ _).trans (min_le_right _ _))⟩
      have hε3 : ε ∈ Set.Ioo 0 ε₃ :=
        ⟨hε.1, hlow.trans_le ((min_le_right _ _).trans (min_le_left _ _))⟩
      have hε4 : ε ∈ Set.Ioo 0 ε₄ :=
        ⟨hε.1, hlow.trans_le ((min_le_right _ _).trans (min_le_right _ _))⟩
      let w : MicroState 2 := ouBSigmaInvCLM α β γ ζ ε (ouForcingSigma σ ε)
      let q : MicroState 2 := mkMicroState s_lim (fastProjClassical w)
      let v : MicroState 2 := mkMicroState (restrictClassical w - s_lim) 0
      have hqv : q + v = w := by
        dsimp [q, v]; rw [← mkMicroState_add, add_sub_cancel, add_zero, mkMicroState_eta]
      have hexp_w : restrictClassical ((NormedSpace.exp (t • ouBSigmaCLM α β γ ζ ε) - 1) w) =
          restrictClassical (multiscaleSol (2 * α) (ouPSigma β) (ouQSigma γ)
            (ouASigma α β γ ζ ε) ε q t) +
          restrictClassical (multiscaleSol (2 * α) (ouPSigma β) (ouQSigma γ)
            (ouASigma α β γ ζ ε) ε v t) -
          restrictClassical w := by
        rw [sub_apply, one_apply_eq_self, ouBSigmaCLM_def,
          ← multiscaleSol_def, ← hqv, multiscaleSol_add_init, restrictClassical_sub,
          restrictClassical_add]
      have hred_eq : (Real.exp (ouLambdaSigma α β γ ζ * t) - 1) * s_lim =
          reducedSol (ouLambdaSigma α β γ ζ) s_lim t - s_lim := by
        rw [reducedSol_def]; ring
      rw [hexp_w, hred_eq]
      have halg : (reducedSol (ouLambdaSigma α β γ ζ) s_lim t - s_lim) -
          (restrictClassical (multiscaleSol (2 * α) (ouPSigma β) (ouQSigma γ)
            (ouASigma α β γ ζ ε) ε q t) +
          restrictClassical (multiscaleSol (2 * α) (ouPSigma β) (ouQSigma γ)
            (ouASigma α β γ ζ ε) ε v t) - restrictClassical w) =
          -(restrictClassical (multiscaleSol (2 * α) (ouPSigma β) (ouQSigma γ)
              (ouASigma α β γ ζ ε) ε q t) -
            reducedSol (ouLambdaSigma α β γ ζ) s_lim t) -
            restrictClassical (multiscaleSol (2 * α) (ouPSigma β) (ouQSigma γ)
              (ouASigma α β γ ζ ε) ε v t) -
            (s_lim - restrictClassical w) := by ring
      rw [halg]
      have htri1 : |-(restrictClassical (multiscaleSol (2 * α) (ouPSigma β) (ouQSigma γ)
            (ouASigma α β γ ζ ε) ε q t) -
            reducedSol (ouLambdaSigma α β γ ζ) s_lim t) -
          restrictClassical (multiscaleSol (2 * α) (ouPSigma β) (ouQSigma γ)
            (ouASigma α β γ ζ ε) ε v t) -
          (s_lim - restrictClassical w)| ≤
          |restrictClassical (multiscaleSol (2 * α) (ouPSigma β) (ouQSigma γ)
              (ouASigma α β γ ζ ε) ε q t) -
            reducedSol (ouLambdaSigma α β γ ζ) s_lim t| +
          |restrictClassical (multiscaleSol (2 * α) (ouPSigma β) (ouQSigma γ)
            (ouASigma α β γ ζ ε) ε v t)| +
          |s_lim - restrictClassical w| := by
        have ha := abs_sub
          (-(restrictClassical (multiscaleSol (2 * α) (ouPSigma β) (ouQSigma γ)
              (ouASigma α β γ ζ ε) ε q t) -
            reducedSol (ouLambdaSigma α β γ ζ) s_lim t) -
            restrictClassical (multiscaleSol (2 * α) (ouPSigma β) (ouQSigma γ)
              (ouASigma α β γ ζ ε) ε v t))
          (s_lim - restrictClassical w)
        have hb := abs_sub
          (-(restrictClassical (multiscaleSol (2 * α) (ouPSigma β) (ouQSigma γ)
              (ouASigma α β γ ζ ε) ε q t) -
            reducedSol (ouLambdaSigma α β γ ζ) s_lim t))
          (restrictClassical (multiscaleSol (2 * α) (ouPSigma β) (ouQSigma γ)
            (ouASigma α β γ ζ ε) ε v t))
        rw [abs_neg] at hb
        linarith
      obtain ⟨_, _, hq_bounds⟩ := hHom ε hε1
      obtain ⟨_, hq_bdd, _, _, _, _, hq_sup, _, _⟩ := hq_bounds q
      have hq_t : |restrictClassical (multiscaleSol (2 * α) (ouPSigma β) (ouQSigma γ)
            (ouASigma α β γ ζ ε) ε q t) -
          reducedSol (ouLambdaSigma α β γ ζ) s_lim t| ≤
          C_hom * ε * (|s_lim| + C_fast + |s_lim| * ((C_A / μMin) * ‖ouQSigma γ‖)) := by
        have hmem_sDiff := le_csSup hq_bdd ⟨t, ht, rfl⟩
        have h1 := hmem_sDiff.trans hq_sup
        simp only [q, restrictClassical_mkMicroState, fastProjClassical_mkMicroState] at h1
        let qss := Matrix.toEuclideanCLM (𝕜 := ℝ) (ouASigma α β γ ζ ε)⁻¹ (ouQSigma γ)
        have hqss : ‖s_lim • qss‖ ≤ |s_lim| * ((C_A / μMin) * ‖ouQSigma γ‖) := by
          rw [norm_smul, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_left ((ContinuousLinearMap.le_opNorm _ _).trans
            (mul_le_mul_of_nonneg_right (hInv ε hε) (norm_nonneg _))) (abs_nonneg _)
        have hres_le : ‖fastProjClassical w - s_lim • qss‖ ≤
            C_fast + |s_lim| * ((C_A / μMin) * ‖ouQSigma γ‖) :=
          (norm_sub_le _ _).trans (add_le_add (hFast ε hε3) hqss)
        have hsum_le : |s_lim| + ‖fastProjClassical w - s_lim • qss‖ ≤
            |s_lim| + C_fast + |s_lim| * ((C_A / μMin) * ‖ouQSigma γ‖) := by linarith
        exact h1.trans (mul_le_mul_of_nonneg_left hsum_le (mul_nonneg hChom_pos.le hε.1.le))
      obtain ⟨_, hv_bdd, hv_sup⟩ := hSlow ε hε2 v
      have hv_t : |restrictClassical (multiscaleSol (2 * α) (ouPSigma β) (ouQSigma γ)
          (ouASigma α β γ ζ ε) ε v t)| ≤ C_slow * C_ss * ε := by
        have h1 := (le_csSup hv_bdd ⟨t, ht, rfl⟩).trans hv_sup
        simp only [v, restrictClassical_mkMicroState, fastProjClassical_mkMicroState,
          norm_zero, mul_zero, add_zero, abs_sub_comm] at h1
        exact h1.trans ((mul_le_mul_of_nonneg_left (hSs ε hε4) hCslow_pos.le).trans_eq (by ring))
      have hw_t : |s_lim - restrictClassical w| ≤ C_ss * ε := hSs ε hε4
      have hsum_low : |-(restrictClassical (multiscaleSol (2 * α) (ouPSigma β) (ouQSigma γ)
            (ouASigma α β γ ζ ε) ε q t) -
            reducedSol (ouLambdaSigma α β γ ζ) s_lim t) -
          restrictClassical (multiscaleSol (2 * α) (ouPSigma β) (ouQSigma γ)
            (ouASigma α β γ ζ ε) ε v t) -
          (s_lim - restrictClassical w)| ≤ C_low * ε := by
        refine (htri1.trans (add_le_add (add_le_add hq_t hv_t) hw_t)).trans_eq ?_
        dsimp [C_low]; ring
      have hClow_le : C_low ≤ C := (le_max_left _ _).trans (lt_add_one _).le
      exact hsum_low.trans (mul_le_mul_of_nonneg_right hClow_le hε.1.le)
    · have hge : ε₀ ≤ ε := not_lt.mp hlow
      have hε_Icc : ε ∈ Set.Icc ε₀ 1 := ⟨hge, hε.2.le⟩
      have hforc_eq := ouFineCovForcing_eq_sub_one_inv hε.1.ne'
        (hAss.1 ε hε).isUnit (hAss.2.2 ε hε) σ t
      rw [← hforc_eq]
      have hred_bd : |(Real.exp (ouLambdaSigma α β γ ζ * t) - 1) * s_lim| ≤ M_red := by
        rw [abs_mul]
        have hexp_le : Real.exp (ouLambdaSigma α β γ ζ * t) ≤
            Real.exp (|ouLambdaSigma α β γ ζ| * T) :=
          Real.exp_le_exp.mpr ((mul_le_mul_of_nonneg_right (le_abs_self _) ht.1).trans
            (mul_le_mul_of_nonneg_left ht.2 (abs_nonneg _)))
        have hsub_le : |Real.exp (ouLambdaSigma α β γ ζ * t) - 1| ≤
            Real.exp (|ouLambdaSigma α β γ ζ| * T) + 1 := by
          have h := abs_sub (Real.exp (ouLambdaSigma α β γ ζ * t)) 1
          rw [abs_of_pos (Real.exp_pos _), abs_one] at h
          linarith
        exact mul_le_mul_of_nonneg_right hsub_le (abs_nonneg _)
      have hfine_bd : |restrictClassical (ouFineCovForcing α β γ ζ σ ε t)| ≤ M_high :=
        (abs_restrictClassical_le_norm _).trans (hHighBd ε hε_Icc t ht)
      have htot : |(Real.exp (ouLambdaSigma α β γ ζ * t) - 1) * s_lim -
          restrictClassical (ouFineCovForcing α β γ ζ σ ε t)| ≤ M_red + M_high :=
        (abs_sub _ _).trans (add_le_add hred_bd hfine_bd)
      have hhigh_le : M_red + M_high ≤ ((M_red + M_high) / ε₀) * ε := by
        have h1 := mul_le_mul_of_nonneg_left hge
          (div_nonneg (add_nonneg hMred_nn hMhigh_nn) hε₀_pos.le)
        have h2 : ((M_red + M_high) / ε₀) * ε₀ = M_red + M_high := div_mul_cancel₀ _ hε₀_pos.ne'
        exact h2.symm.trans_le h1
      have hChigh_le : (M_red + M_high) / ε₀ ≤ C :=
        (le_max_right _ _).trans (lt_add_one _).le
      exact (htot.trans hhigh_le).trans (mul_le_mul_of_nonneg_right hChigh_le hε.1.le)
  exact ⟨hne, ⟨_, by rintro _ ⟨t, ht, rfl⟩; exact hpt t ht⟩,
    csSup_le hne (by rintro _ ⟨t, ht, rfl⟩; exact hpt t ht)⟩

end RepairedInhomogeneityBounds

/-! ### Part 5: Inhomogeneous Slow-Variance Error and Post-Boundary-Layer Fast Bound -/

section NonhomogeneousErrorAndPostBL

/-- **Inhomogeneous multiscale covariance slow-variance `O(ε)` approximation error**: under
`0 < μMin`, `HasOUCovarianceAssumptions α β γ ζ μMin`, and horizon `0 < T`, there exists
`ε₀ ∈ (0, 1)` depending **only** on `α, β, γ, ζ, μMin, T` (independent of `σ` and `S₀`) such that
for every `σ : ℝ` and initial state `S₀ : MicroState 2`, there exists `C > 0` bounding the
supremum slow-variance error over `[0, T]` by `C * ε` for all `ε ∈ (0, ε₀)`. -/
theorem lemma_nonhomogeneous_error {α β γ ζ μMin T : ℝ} (hμ : 0 < μMin)
    (hAssump : HasOUCovarianceAssumptions α β γ ζ μMin) (hT : 0 < T) :
    ∃ ε₀ ∈ Set.Ioo (0 : ℝ) 1, ∀ (σ : ℝ) (S₀ : MicroState 2), ∃ C : ℝ, 0 < C ∧
      ∀ ε ∈ Set.Ioo 0 ε₀,
        let sErr := (fun t ↦
          |restrictClassical (ouInhomCovSol α β γ ζ σ ε S₀ t) -
            ouInhomReducedCovSol α β γ ζ σ (restrictClassical S₀) t|) '' Set.Icc 0 T
        sErr.Nonempty ∧ BddAbove sErr ∧ sSup sErr ≤ C * ε := by
  have hAss := hasOUCovarianceAssumptions_iff.mp hAssump
  obtain ⟨C_A, hCA_pos, _, hInv⟩ := lemma_property_matrix_A_Sigma hμ hAss.1
  obtain ⟨ε₀, hε₀_mem, C_hom, hChom_pos, hHom⟩ :=
    lemma_homogeneous_covariance_bounds hμ hAss.1 hT
  refine ⟨ε₀, hε₀_mem, fun σ S₀ ↦ ?_⟩
  obtain ⟨C_trans, hCtrans_pos, hTrans⟩ := lemma_transient_model_error hμ hAssump hT σ
  let sx₀ := restrictClassical S₀
  let sy₀ := fastProjClassical S₀
  let C : ℝ :=
    C_hom * (|sx₀| + ‖sy₀‖ + |sx₀| * ((C_A / μMin) * ‖ouQSigma γ‖)) + C_trans
  have hC_pos : 0 < C := by dsimp [C]; positivity
  refine ⟨C, hC_pos, fun ε hε ↦ ?_⟩
  intro sErr
  have hε_Ioo : ε ∈ Set.Ioo (0 : ℝ) 1 := ⟨hε.1, hε.2.trans hε₀_mem.2⟩
  obtain ⟨_, _, hHom_S₀⟩ := hHom ε hε
  obtain ⟨_, hDiff_bdd, _, _, _, _, hDiff_sup, _, _⟩ := hHom_S₀ S₀
  obtain ⟨_, hTrans_bdd, hTrans_sup⟩ := hTrans ε hε_Ioo
  have hne : sErr.Nonempty := (Set.nonempty_Icc.mpr hT.le).image _
  have hpt : ∀ t ∈ Set.Icc (0 : ℝ) T,
      |restrictClassical (ouInhomCovSol α β γ ζ σ ε S₀ t) -
        ouInhomReducedCovSol α β γ ζ σ sx₀ t| ≤ C * ε := fun t ht ↦ by
    rw [ouInhomCovSol_eq_add_sub_one_inv hε.1.ne' (hAss.1 ε hε_Ioo).isUnit (hAss.2.2 ε hε_Ioo),
      restrictClassical_add, ouInhomReducedCovSol_eq hAss.2.1]
    let d1 := restrictClassical
        (multiscaleSol (2 * α) (ouPSigma β) (ouQSigma γ) (ouASigma α β γ ζ ε) ε S₀ t) -
      reducedSol (ouLambdaSigma α β γ ζ) sx₀ t
    let d2 := (Real.exp (ouLambdaSigma α β γ ζ * t) - 1) * (σ ^ 2 / ouLambdaSigma α β γ ζ) -
      restrictClassical ((NormedSpace.exp (t • ouBSigmaCLM α β γ ζ ε) - 1)
        (ouBSigmaInvCLM α β γ ζ ε (ouForcingSigma σ ε)))
    have halg : restrictClassical
          (multiscaleSol (2 * α) (ouPSigma β) (ouQSigma γ) (ouASigma α β γ ζ ε) ε S₀ t) +
        restrictClassical ((NormedSpace.exp (t • ouBSigmaCLM α β γ ζ ε) - 1)
          (ouBSigmaInvCLM α β γ ζ ε (ouForcingSigma σ ε))) -
        (reducedSol (ouLambdaSigma α β γ ζ) sx₀ t +
          (Real.exp (ouLambdaSigma α β γ ζ * t) - 1) * (σ ^ 2 / ouLambdaSigma α β γ ζ)) =
        d1 - d2 := by dsimp [d1, d2]; ring
    rw [halg]
    have hd1 : |d1| ≤ C_hom * (|sx₀| + ‖sy₀‖ + |sx₀| * ((C_A / μMin) * ‖ouQSigma γ‖)) * ε := by
      have h1 := (le_csSup hDiff_bdd ⟨t, ht, rfl⟩).trans hDiff_sup
      let qss := Matrix.toEuclideanCLM (𝕜 := ℝ) (ouASigma α β γ ζ ε)⁻¹ (ouQSigma γ)
      have hqss : ‖sx₀ • qss‖ ≤ |sx₀| * ((C_A / μMin) * ‖ouQSigma γ‖) := by
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left ((ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul_of_nonneg_right (hInv ε hε_Ioo) (norm_nonneg _))) (abs_nonneg _)
      have hres : ‖sy₀ - sx₀ • qss‖ ≤ ‖sy₀‖ + |sx₀| * ((C_A / μMin) * ‖ouQSigma γ‖) :=
        (norm_sub_le _ _).trans (add_le_add_right hqss _)
      have hsum_le : |sx₀| + ‖sy₀ - sx₀ • qss‖ ≤
          |sx₀| + ‖sy₀‖ + |sx₀| * ((C_A / μMin) * ‖ouQSigma γ‖) := by linarith
      exact (h1.trans (mul_le_mul_of_nonneg_left hsum_le
        (mul_nonneg hChom_pos.le hε.1.le))).trans_eq (by ring)
    have hd2 : |d2| ≤ C_trans * ε := (le_csSup hTrans_bdd ⟨t, ht, rfl⟩).trans hTrans_sup
    exact ((abs_sub d1 d2).trans (add_le_add hd1 hd2)).trans_eq (by dsimp [C]; ring)
  exact ⟨hne, ⟨_, by rintro _ ⟨t, ht, rfl⟩; exact hpt t ht⟩,
    csSup_le hne (by rintro _ ⟨t, ht, rfl⟩; exact hpt t ht)⟩

/-- **ODE-trajectory corollary of `lemma_nonhomogeneous_error`**: any differentiable trajectories
`S_traj : ℝ → MicroState 2` and `SX_traj : ℝ → ℝ` solving the inhomogeneous covariance ODE and
reduced slow-variance ODE with matching slow initial value satisfy the uniform `O(ε)` slow-variance
error bound on `[0, T]`. -/
theorem lemma_nonhomogeneous_error_of_hasDerivAt {α β γ ζ μMin T : ℝ} (hμ : 0 < μMin)
    (hAssump : HasOUCovarianceAssumptions α β γ ζ μMin) (hT : 0 < T) :
    ∃ ε₀ ∈ Set.Ioo (0 : ℝ) 1, ∀ (σ : ℝ) (S₀ : MicroState 2), ∃ C : ℝ, 0 < C ∧
      ∀ ε ∈ Set.Ioo 0 ε₀,
        ∀ (S_traj : ℝ → MicroState 2) (SX_traj : ℝ → ℝ),
          S_traj 0 = S₀ →
          SX_traj 0 = restrictClassical S₀ →
          (∀ t, HasDerivAt S_traj (ouBSigmaCLM α β γ ζ ε (S_traj t) + ouForcingSigma σ ε) t) →
          (∀ t, HasDerivAt SX_traj (ouLambdaSigma α β γ ζ * SX_traj t + σ ^ 2) t) →
          let sErr := (fun t ↦ |restrictClassical (S_traj t) - SX_traj t|) '' Set.Icc 0 T
          sErr.Nonempty ∧ BddAbove sErr ∧ sSup sErr ≤ C * ε := by
  obtain ⟨ε₀, hε₀_mem, hErr⟩ := lemma_nonhomogeneous_error hμ hAssump hT
  refine ⟨ε₀, hε₀_mem, fun σ S₀ ↦ ?_⟩
  obtain ⟨C, hC_pos, hC⟩ := hErr σ S₀
  refine ⟨C, hC_pos, fun ε hε S_traj SX_traj hS0 hSX0 hSd hSXd ↦ ?_⟩
  rw [eq_ouInhomCovSol_of_hasDerivAt hS0 hSd, eq_ouInhomReducedCovSol_of_hasDerivAt hSX0 hSXd]
  exact hC ε hε

/-- **Uniform post-boundary-layer fast-projection bound for `ouInhomCovSol`**: under `0 < μMin`,
`HasOUCovarianceAssumptions α β γ ζ μMin`, and `0 < T`, there exists `ε₀ ∈ (0, 1)` depending only
on `α, β, γ, ζ, μMin, T` such that for every `σ : ℝ` and `S₀ : MicroState 2`, there exists `C > 0`
with `‖fastProjClassical (ouInhomCovSol α β γ ζ σ ε S₀ t)‖ ≤ C` for all `ε ∈ (0, ε₀)` and all
`t ∈ Set.Icc (boundaryLayerTime μMin ε) T`. -/
theorem exists_postBL_fastProj_ouInhomCovSol_bound {α β γ ζ μMin T : ℝ} (hμ : 0 < μMin)
    (hAssump : HasOUCovarianceAssumptions α β γ ζ μMin) (hT : 0 < T) :
    ∃ ε₀ ∈ Set.Ioo (0 : ℝ) 1, ∀ (σ : ℝ) (S₀ : MicroState 2), ∃ C : ℝ, 0 < C ∧
      ∀ ε ∈ Set.Ioo 0 ε₀, ∀ t ∈ Set.Icc (boundaryLayerTime μMin ε) T,
        ‖fastProjClassical (ouInhomCovSol α β γ ζ σ ε S₀ t)‖ ≤ C := by
  have hAss := hasOUCovarianceAssumptions_iff.mp hAssump
  obtain ⟨ε₁, hε₁_mem, C_hom, hChom_pos, hHom⟩ :=
    lemma_homogeneous_covariance_bounds hμ hAss.1 hT
  obtain ⟨ε₂, hε₂_mem, h10⟩ := lemma_norm_inhomogeneity hμ hAssump
  obtain ⟨ε₃, hε₃_mem, hDist⟩ := lemma_distance_from_initial_condition hμ hAssump
  obtain ⟨ε₄, hε₄_mem, h11⟩ := lemma_steady_state_slow_variance_error hμ hAssump
  let ε₀ : ℝ := min (min ε₁ ε₂) (min ε₃ ε₄)
  have hε₀_mem : ε₀ ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨lt_min (lt_min hε₁_mem.1 hε₂_mem.1) (lt_min hε₃_mem.1 hε₄_mem.1),
      ((min_le_left _ _).trans (min_le_left _ _)).trans_lt hε₁_mem.2⟩
  refine ⟨ε₀, hε₀_mem, fun σ S₀ ↦ ?_⟩
  obtain ⟨C_fast, hCfast_pos, hFastBd⟩ := h10 σ
  obtain ⟨C_dist, hCdist_pos, hDistBd⟩ := hDist σ
  obtain ⟨C_ss, hCss_pos, hSsBd⟩ := h11 σ
  let s_lim : ℝ := σ ^ 2 / ouLambdaSigma α β γ ζ
  let C : ℝ := C_hom * (|restrictClassical S₀| + |s_lim| + C_ss +
    ‖fastProjClassical S₀‖ + C_dist) + C_fast
  have hC_pos : 0 < C := by
    dsimp [C]
    exact add_pos_of_nonneg_of_pos (mul_nonneg hChom_pos.le
      (add_nonneg (add_nonneg (add_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _)) hCss_pos.le)
        (norm_nonneg _)) hCdist_pos.le)) hCfast_pos
  refine ⟨C, hC_pos, fun ε hε t ht ↦ ?_⟩
  have hε_Ioo : ε ∈ Set.Ioo (0 : ℝ) 1 := ⟨hε.1, hε.2.trans hε₀_mem.2⟩
  have hε1 : ε ∈ Set.Ioo 0 ε₁ :=
    ⟨hε.1, hε.2.trans_le ((min_le_left _ _).trans (min_le_left _ _))⟩
  have hε2 : ε ∈ Set.Ioo 0 ε₂ :=
    ⟨hε.1, hε.2.trans_le ((min_le_left _ _).trans (min_le_right _ _))⟩
  have hε3 : ε ∈ Set.Ioo 0 ε₃ :=
    ⟨hε.1, hε.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))⟩
  have hε4 : ε ∈ Set.Ioo 0 ε₄ :=
    ⟨hε.1, hε.2.trans_le ((min_le_right _ _).trans (min_le_right _ _))⟩
  let w := ouBSigmaInvCLM α β γ ζ ε (ouForcingSigma σ ε)
  rw [ouInhomCovSol_eq_shifted_hom hε.1.ne' (hAss.1 ε hε_Ioo).isUnit (hAss.2.2 ε hε_Ioo),
    fastProjClassical_sub]
  obtain ⟨_, _, hHom_shifted⟩ := hHom ε hε1
  obtain ⟨_, _, _, hFast_bdd, _, _, _, hFast_sup, _⟩ := hHom_shifted (S₀ + w)
  have hhom_t : ‖fastProjClassical
      (multiscaleSol (2 * α) (ouPSigma β) (ouQSigma γ) (ouASigma α β γ ζ ε) ε (S₀ + w) t)‖ ≤
      C_hom * (|restrictClassical (S₀ + w)| + ε * ‖fastProjClassical (S₀ + w)‖) :=
    (le_csSup hFast_bdd ⟨t, ht, rfl⟩).trans hFast_sup
  have hslow_bd : |restrictClassical (S₀ + w)| ≤ |restrictClassical S₀| + |s_lim| + C_ss := by
    rw [restrictClassical_add]
    have hsplit : restrictClassical S₀ + restrictClassical w =
        restrictClassical S₀ + s_lim - (s_lim - restrictClassical w) := by ring
    rw [hsplit]
    have h1 := (abs_sub (restrictClassical S₀ + s_lim) (s_lim - restrictClassical w)).trans
      (add_le_add (abs_add_le _ _) (hSsBd ε hε4))
    have h2 : C_ss * ε ≤ C_ss := by
      simpa using mul_le_mul_of_nonneg_left hε_Ioo.2.le hCss_pos.le
    linarith
  have hfast_init_bd : ε * ‖fastProjClassical (S₀ + w)‖ ≤ ‖fastProjClassical S₀‖ + C_dist := by
    have h1 : ε * ‖fastProjClassical (S₀ + w)‖ ≤ 1 * ‖fastProjClassical (S₀ + w)‖ :=
      mul_le_mul_of_nonneg_right hε_Ioo.2.le (norm_nonneg _)
    rw [one_mul] at h1
    exact h1.trans (hDistBd ε hε3 S₀).2
  have hw_bd : ‖fastProjClassical w‖ ≤ C_fast := hFastBd ε hε2
  calc
    ‖fastProjClassical
        (multiscaleSol (2 * α) (ouPSigma β) (ouQSigma γ) (ouASigma α β γ ζ ε) ε (S₀ + w) t) -
        fastProjClassical w‖
      ≤ ‖fastProjClassical
          (multiscaleSol (2 * α) (ouPSigma β) (ouQSigma γ) (ouASigma α β γ ζ ε) ε (S₀ + w) t)‖ +
          ‖fastProjClassical w‖ := norm_sub_le _ _
    _ ≤ C_hom * (|restrictClassical S₀| + |s_lim| + C_ss +
          (‖fastProjClassical S₀‖ + C_dist)) + C_fast :=
        add_le_add (hhom_t.trans (mul_le_mul_of_nonneg_left
          (add_le_add hslow_bd hfast_init_bd) hChom_pos.le)) hw_bd
    _ = C := by dsimp [C]; ring

end NonhomogeneousErrorAndPostBL

end Papers.arxiv_2501_19210

end
