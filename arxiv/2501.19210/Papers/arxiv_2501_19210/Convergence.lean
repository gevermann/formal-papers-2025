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

public import Papers.arxiv_2501_19210.InhomogeneousCovariance
public import Papers.arxiv_2501_19210.MultiscaleParareal

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Micro-Macro Parareal Convergence for the Multiscale Ornstein–Uhlenbeck SDE Moment System

This module formalizes under standard Lean axioms the micro-macro Parareal convergence theory
for the linear scale-separated Ornstein–Uhlenbeck (OU) SDE moment equations and the analytical
parameter verification for the numerical benchmark configuration, following Bossuyt, Samaey, and
Vandewalle (`arXiv:2501.19210v1`):

1. **First-Moment (`(m_x, m_y)`) Micro-Macro Parareal Propagators and Convergence**:
   Exact fine and coarse step propagators `ouMeanFineProp` and `ouMeanCoarseProp`, grid rollout
   identities, $O(\epsilon^{\lceil (k+1)/2 \rceil})$ / $O(\epsilon^{\lfloor (k+1)/2 \rfloor})$
   convergence under initial-condition lifting (`lemma_ou_mean_parareal_convergence`), and
   $O(\epsilon^{1 + \lceil k/2 \rceil})$ / $O(\epsilon^{1 + \lfloor k/2 \rfloor})$ convergence
   under conditional-equilibrium lifting (`lemma_ou_mean_parareal_convergence_equilibrium`).
2. **Inhomogeneous Covariance (`(\Sigma_x, \Sigma_{xy}, \Sigma_y)`) Parareal Convergence**:
   Exact affine fine and coarse covariance propagators `ouCovFineProp` and `ouCovCoarseProp`,
   grid rollout identities (`exactMicro_ouCovFineProp`, `pararealMacro_ouCovCoarseProp_zero`), and
   the main inhomogeneous covariance convergence result `lemma_convergence_mMParareal_variance`
   with $\epsilon_0 \in (0, 1)$ depending solely on $(\alpha, \beta, \gamma, \zeta, \mu_{\min}, T)$.
3. **Full 5D SDE Moment Micro-Macro Parareal Decoupling and Convergence**:
   Joint 5D/2D propagators `ouMomentFineProp` and `ouMomentCoarseProp`, exact decoupling across
   all Parareal iterations and grid steps (`pararealMacro_ouMoment_eq`,
   `pararealMicro_ouMoment_eq`, `exactMicro_ouMomentFineProp`, `pararealMacroError_ouMoment_eq`,
   `pararealMicroError_ouMoment_eq`), boundary-layer monotonicity `boundaryLayerTime_anti_left`,
   and joint 5D moment Parareal convergence (`theorem_ou_moment_parareal_convergence`).
4. **Benchmark Parameter Verification and Unconditional Joint Non-Vacuity**:
   Concrete coupled non-diagonal test configuration (`testAlpha`, `testBeta`, `testGamma`,
   `testZeta`, `testSigma`, `testT`, `testN`, `testInitMoment`), analytical verification of uniform
   spectral margin $9/10$ on $[0, 1]$, invertibility of $A_\Sigma(\epsilon)$ and
   $B_\Sigma(\epsilon)$, effective reduced rates (`testParams_rates`), and unconditional
   simultaneous Parareal convergence (`section6_benchmark_parareal_convergence`).

## Main declarations

* `Papers.«arxiv-2501.19210».ouMeanFineProp`, `Papers.«arxiv-2501.19210».ouMeanCoarseProp`,
  `Papers.«arxiv-2501.19210».exactMicro_ouMeanFineProp`,
  `Papers.«arxiv-2501.19210».pararealMacro_ouMeanCoarseProp_zero`,
  `Papers.«arxiv-2501.19210».lemma_ou_mean_parareal_convergence`,
  `Papers.«arxiv-2501.19210».lemma_ou_mean_parareal_convergence_equilibrium`.
* `Papers.«arxiv-2501.19210».ouCovFineProp`, `Papers.«arxiv-2501.19210».ouCovCoarseProp`,
  `Papers.«arxiv-2501.19210».exactMicro_ouCovFineProp`,
  `Papers.«arxiv-2501.19210».pararealMacro_ouCovCoarseProp_zero`,
  `Papers.«arxiv-2501.19210».lemma_convergence_mMParareal_variance`.
* `Papers.«arxiv-2501.19210».ouMomentFineProp`, `Papers.«arxiv-2501.19210».ouMomentCoarseProp`,
  `Papers.«arxiv-2501.19210».exactMicro_ouMomentFineProp`,
  `Papers.«arxiv-2501.19210».pararealMacro_ouMoment_eq`,
  `Papers.«arxiv-2501.19210».pararealMicro_ouMoment_eq`,
  `Papers.«arxiv-2501.19210».pararealMacroError_ouMoment_eq`,
  `Papers.«arxiv-2501.19210».pararealMicroError_ouMoment_eq`,
  `Papers.«arxiv-2501.19210».theorem_ou_moment_parareal_convergence`.
* `Papers.«arxiv-2501.19210».testAlpha`, `Papers.«arxiv-2501.19210».testBeta`,
  `Papers.«arxiv-2501.19210».testGamma`, `Papers.«arxiv-2501.19210».testZeta`,
  `Papers.«arxiv-2501.19210».testSigma`, `Papers.«arxiv-2501.19210».testT`,
  `Papers.«arxiv-2501.19210».testN`, `Papers.«arxiv-2501.19210».testInitMoment`,
  `Papers.«arxiv-2501.19210».testParams_hasSpectralMargin_Icc`,
  `Papers.«arxiv-2501.19210».testParams_hasOUCovarianceAssumptions`,
  `Papers.«arxiv-2501.19210».testParams_isUnit_ouBSigmaBlock`,
  `Papers.«arxiv-2501.19210».testParams_rates`,
  `Papers.«arxiv-2501.19210».section6_benchmark_parareal_convergence`.

## Source correspondence

* `the_rest.tex`, lines 604–656 (`\label{subsection_Parareal_for_OU}`,
  `\label{coupling_operators_SDE_problem}`): `ouMomentFineProp`, `ouMomentCoarseProp`,
  `pararealMacro_ouMoment_eq`, `pararealMicro_ouMoment_eq`, `pararealMacroError_ouMoment_eq`,
  `pararealMicroError_ouMoment_eq`, `theorem_ou_moment_parareal_convergence`.
* `the_rest.tex`, lines 716–723 (`\label{section_micro_macro_Parareal_for_OU}`):
  `ouMeanFineProp`, `ouMeanCoarseProp`, `lemma_ou_mean_parareal_convergence`,
  `lemma_ou_mean_parareal_convergence_equilibrium`.
* `the_rest.tex`, lines 995–1046 (Section 5.3, Lemma 9,
  `\label{theorem_convergence_mMParareal_variance}`): `ouCovFineProp`, `ouCovCoarseProp`,
  `exactMicro_ouCovFineProp`, `pararealMacro_ouCovCoarseProp_zero`,
  `lemma_convergence_mMParareal_variance`.
* `the_rest.tex`, lines 1048–1106 (Section 6, `\label{section_numerical_experiments}`,
  `\label{all_test_parameters}`): `testAlpha`, `testBeta`, `testGamma`, `testZeta`, `testSigma`,
  `testT`, `testN`, `testInitMoment`, `testParams_hasSpectralMargin_Icc`,
  `testParams_hasOUCovarianceAssumptions`, `testParams_isUnit_ouBSigmaBlock`, `testParams_rates`,
  `section6_benchmark_parareal_convergence`.
-/

public section

noncomputable section

namespace Papers.arxiv_2501_19210

/-! ### Part 1: First-Moment Micro-Macro Parareal Propagators and Convergence -/

section FirstMomentConvergence

/-- Exact step-indexed fine propagator advancing the full two-component OU mean ODE on
`MicroState 1` over a coarse time step `Δt`. -/
def ouMeanFineProp (α β γ ζ ε Δt : ℝ) : ℕ → MicroState 1 → MicroState 1 :=
  affineProp (fineLinearMap α (ouMeanP β) (ouMeanQ γ) (ouMeanA ζ) ε Δt) 0

/-- Definitional unfolding of `ouMeanFineProp`. -/
theorem ouMeanFineProp_def (α β γ ζ ε Δt : ℝ) :
    ouMeanFineProp α β γ ζ ε Δt =
      affineProp (fineLinearMap α (ouMeanP β) (ouMeanQ γ) (ouMeanA ζ) ε Δt) 0 := by rfl

/-- Evaluation of `ouMeanFineProp` agrees with `multiscaleSol` at time `Δt`. -/
@[simp, grind =]
theorem ouMeanFineProp_apply (α β γ ζ ε Δt : ℝ) (n : ℕ) (m : MicroState 1) :
    ouMeanFineProp α β γ ζ ε Δt n m =
      multiscaleSol α (ouMeanP β) (ouMeanQ γ) (ouMeanA ζ) ε m Δt := by
  rw [ouMeanFineProp_def, affineProp_zero_forcing, fineLinearMap_apply]

/-- Exact step-indexed coarse propagator advancing the averaged scalar slow-mean ODE
`M_X' = (α - β * γ / ζ) * M_X` over a coarse time step `Δt`. -/
def ouMeanCoarseProp (α β γ ζ Δt : ℝ) : ℕ → ℝ → ℝ :=
  affineProp (coarseLinearMap (ouReducedMeanRate α β γ ζ) Δt) 0

/-- Definitional unfolding of `ouMeanCoarseProp`. -/
theorem ouMeanCoarseProp_def (α β γ ζ Δt : ℝ) :
    ouMeanCoarseProp α β γ ζ Δt =
      affineProp (coarseLinearMap (ouReducedMeanRate α β γ ζ) Δt) 0 := by rfl

/-- Evaluation of `ouMeanCoarseProp` agrees with `reducedSol` at rate `ouReducedMeanRate` and time
`Δt`. -/
@[simp, grind =]
theorem ouMeanCoarseProp_apply (α β γ ζ Δt : ℝ) (n : ℕ) (MX : ℝ) :
    ouMeanCoarseProp α β γ ζ Δt n MX = reducedSol (ouReducedMeanRate α β γ ζ) MX Δt := by
  rw [ouMeanCoarseProp_def, affineProp_zero_forcing, coarseLinearMap_apply, ← reducedSol_def]

/-- Sequential fine rollout of `ouMeanFineProp` from `m₀` evaluates at step `n` to the exact
multiscale mean solution at grid time `n * Δt`. -/
theorem exactMicro_ouMeanFineProp (α β γ ζ ε Δt : ℝ) (m₀ : MicroState 1) (n : ℕ) :
    exactMicro (ouMeanFineProp α β γ ζ ε Δt) m₀ n =
      multiscaleSol α (ouMeanP β) (ouMeanQ γ) (ouMeanA ζ) ε m₀ ((n : ℝ) * Δt) := by
  rw [ouMeanFineProp_def]
  exact exactMicro_fineLinearMap_zero α (ouMeanP β) (ouMeanQ γ) (ouMeanA ζ) ε Δt m₀ n

/-- Zeroth-iteration macro rollout of `ouMeanCoarseProp` evaluates at step `n` to the exact reduced
slow-mean trajectory at grid time `n * Δt`. -/
theorem pararealMacro_ouMeanCoarseProp_zero {U : Type*} (α β γ ζ Δt : ℝ) (F : ℕ → U → U)
    (R : U → ℝ) (L : ℝ → U) (matchOp : ℝ → U → U) (mx₀ : ℝ) (m₀ : U) (n : ℕ) :
    pararealMacro (ouMeanCoarseProp α β γ ζ Δt) F R L matchOp mx₀ m₀ 0 n =
      reducedSol (ouReducedMeanRate α β γ ζ) mx₀ ((n : ℝ) * Δt) := by
  rw [ouMeanCoarseProp_def]
  exact pararealMacro_coarseLinearMap_zero_zero (ouReducedMeanRate α β γ ζ) Δt F R L matchOp
    mx₀ m₀ n

/-- **Convergence of micro-macro Parareal for the OU first moment under initial-condition lifting.**
When the fast OU variable is dissipative (`ζ < 0`) on `[0, T]` (`0 < T`), there exists
`ε₀ ∈ (0, 1)` depending only on `(α, β, γ, ζ, T)` such that for every coarse grid `N > 0`
(`Δt = T / N`), initial mean state `m₀ : MicroState 1` (`mx₀ = restrictClassical m₀`,
`my₀ = fastProjClassical m₀`), and iteration `k`, there exists `C_k > 0` independent of `ε`
bounding the macro error by `C_k * ε ^ ⌈(k + 1) / 2⌉₊` and the micro error by
`C_k * ε ^ ⌊(k + 1) / 2⌋₊` whenever `ε ∈ (0, ε₀)` and `boundaryLayerTime (-ζ) ε < Δt`. -/
theorem lemma_ou_mean_parareal_convergence (α β γ : ℝ) {ζ T : ℝ} (hζ : ζ < 0) (hT : 0 < T) :
    ∃ ε₀ ∈ Set.Ioo (0 : ℝ) 1,
      ∀ (N : ℕ), 0 < N →
        let Δt := T / (N : ℝ)
        ∀ (m₀ : MicroState 1),
          let mx₀ := restrictClassical m₀
          let my₀ := fastProjClassical m₀
          ∀ (k : ℕ),
            ∃ C_k : ℝ, 0 < C_k ∧
              ∀ ε ∈ Set.Ioo 0 ε₀, boundaryLayerTime (-ζ) ε < Δt →
                Finset.univ.sup' Finset.univ_nonempty
                    (fun i : Fin (N + 1) ↦
                      |pararealMacroError (ouMeanCoarseProp α β γ ζ Δt)
                        (ouMeanFineProp α β γ ζ ε Δt) (restrictClassicalCLM 1).toLinearMap
                        (initLift my₀) matchingClassical mx₀ m₀ k i.1|) ≤
                  C_k * ε ^ ⌈((k : ℝ) + 1) / 2⌉₊ ∧
                Finset.univ.sup' Finset.univ_nonempty
                    (fun i : Fin (N + 1) ↦
                      ‖pararealMicroError (ouMeanCoarseProp α β γ ζ Δt)
                        (ouMeanFineProp α β γ ζ ε Δt) (restrictClassicalCLM 1).toLinearMap
                        (initLift my₀) matchingClassical mx₀ m₀ k i.1‖) ≤
                  C_k * ε ^ ⌊((k : ℝ) + 1) / 2⌋₊ := by
  have hA : HasSpectralMargin (ouMeanA ζ) (-ζ) := hasSpectralMargin_ouMeanA_neg_iff.mpr hζ
  have hΛ : reducedLambda α (ouMeanP β) (ouMeanQ γ) (ouMeanA ζ) = ouReducedMeanRate α β γ ζ :=
    reducedLambda_ouMean hζ.ne α β γ
  obtain ⟨ε₀, hε₀_mem, hConv⟩ :=
    lemma_no_lifting α (ouMeanP β) (ouMeanQ γ) (ouMeanA ζ) hA hT
  refine ⟨ε₀, hε₀_mem, fun N hN m₀ k ↦ ?_⟩
  obtain ⟨C_k, hCk_pos, hCk⟩ := hConv N hN m₀ k
  refine ⟨C_k, hCk_pos, fun ε hε hBL ↦ ?_⟩
  rw [ouMeanCoarseProp_def, ouMeanFineProp_def, ← hΛ]
  exact hCk ε hε hBL

/-- **Convergence of micro-macro Parareal for the OU first moment under conditional-equilibrium
lifting.** Under fast dissipation `ζ < 0` and horizon `0 < T`, replacing initial-condition lifting
by conditional-equilibrium lifting `equilibriumLift (ouMeanA ζ) (ouMeanQ γ)` improves the macro and
micro error rates to `O(ε ^ (1 + ⌈k / 2⌉₊))` and `O(ε ^ (1 + ⌊k / 2⌋₊))`. -/
theorem lemma_ou_mean_parareal_convergence_equilibrium (α β γ : ℝ) {ζ T : ℝ}
    (hζ : ζ < 0) (hT : 0 < T) :
    ∃ ε₀ ∈ Set.Ioo (0 : ℝ) 1,
      ∀ (N : ℕ), 0 < N →
        let Δt := T / (N : ℝ)
        ∀ (m₀ : MicroState 1),
          let mx₀ := restrictClassical m₀
          ∀ (k : ℕ),
            ∃ C_k : ℝ, 0 < C_k ∧
              ∀ ε ∈ Set.Ioo 0 ε₀, boundaryLayerTime (-ζ) ε < Δt →
                Finset.univ.sup' Finset.univ_nonempty
                    (fun i : Fin (N + 1) ↦
                      |pararealMacroError (ouMeanCoarseProp α β γ ζ Δt)
                        (ouMeanFineProp α β γ ζ ε Δt) (restrictClassicalCLM 1).toLinearMap
                        (equilibriumLift (ouMeanA ζ) (ouMeanQ γ))
                        matchingClassical mx₀ m₀ k i.1|) ≤
                  C_k * ε ^ (1 + ⌈(k : ℝ) / 2⌉₊) ∧
                Finset.univ.sup' Finset.univ_nonempty
                    (fun i : Fin (N + 1) ↦
                      ‖pararealMicroError (ouMeanCoarseProp α β γ ζ Δt)
                        (ouMeanFineProp α β γ ζ ε Δt) (restrictClassicalCLM 1).toLinearMap
                        (equilibriumLift (ouMeanA ζ) (ouMeanQ γ))
                        matchingClassical mx₀ m₀ k i.1‖) ≤
                  C_k * ε ^ (1 + ⌊(k : ℝ) / 2⌋₊) := by
  have hA : HasSpectralMargin (ouMeanA ζ) (-ζ) := hasSpectralMargin_ouMeanA_neg_iff.mpr hζ
  have hΛ : reducedLambda α (ouMeanP β) (ouMeanQ γ) (ouMeanA ζ) = ouReducedMeanRate α β γ ζ :=
    reducedLambda_ouMean hζ.ne α β γ
  obtain ⟨ε₀, hε₀_mem, hConv⟩ :=
    lemma_micro_macro_convergence α (ouMeanP β) (ouMeanQ γ) (ouMeanA ζ) hA hT
  refine ⟨ε₀, hε₀_mem, fun N hN m₀ k ↦ ?_⟩
  obtain ⟨C_k, hCk_pos, hCk⟩ := hConv N hN m₀ k
  refine ⟨C_k, hCk_pos, fun ε hε hBL ↦ ?_⟩
  rw [ouMeanCoarseProp_def, ouMeanFineProp_def, ← hΛ]
  exact hCk ε hε hBL

end FirstMomentConvergence

/-! ### Part 2: Inhomogeneous Covariance Micro-Macro Parareal Propagators and Convergence -/

section InhomogeneousCovarianceConvergence

/-- Exact step-indexed affine fine propagator advancing the inhomogeneous 3-component OU covariance
ODE on `MicroState 2` over a coarse time step `Δt`. -/
def ouCovFineProp (α β γ ζ σ ε Δt : ℝ) : ℕ → MicroState 2 → MicroState 2 :=
  affineProp
    (fineLinearMap (2 * α) (ouPSigma β) (ouQSigma γ) (ouASigma α β γ ζ ε) ε Δt)
    (fun _ ↦ ouFineCovForcing α β γ ζ σ ε Δt)

/-- Definitional unfolding of `ouCovFineProp`. -/
theorem ouCovFineProp_def (α β γ ζ σ ε Δt : ℝ) :
    ouCovFineProp α β γ ζ σ ε Δt =
      affineProp
        (fineLinearMap (2 * α) (ouPSigma β) (ouQSigma γ) (ouASigma α β γ ζ ε) ε Δt)
        (fun _ ↦ ouFineCovForcing α β γ ζ σ ε Δt) := by rfl

/-- Evaluation of `ouCovFineProp` agrees with the exact inhomogeneous covariance trajectory
`ouInhomCovSol` over step `Δt`. -/
@[simp, grind =]
theorem ouCovFineProp_apply (α β γ ζ σ ε Δt : ℝ) (n : ℕ) (S : MicroState 2) :
    ouCovFineProp α β γ ζ σ ε Δt n S = ouInhomCovSol α β γ ζ σ ε S Δt := by
  rw [ouCovFineProp_def, affineProp_apply, fineLinearMap_apply,
    ← ouInhomCovSol_eq_multiscaleSol_add_ouFineCovForcing]

/-- Exact step-indexed affine coarse propagator advancing the inhomogeneous reduced slow-variance
ODE `S_X' = λ_Σ * S_X + σ ^ 2` over a coarse time step `Δt`. -/
def ouCovCoarseProp (α β γ ζ σ Δt : ℝ) : ℕ → ℝ → ℝ :=
  affineProp (coarseLinearMap (ouLambdaSigma α β γ ζ) Δt)
    (fun _ ↦ ouCoarseCovForcing α β γ ζ σ Δt)

/-- Definitional unfolding of `ouCovCoarseProp`. -/
theorem ouCovCoarseProp_def (α β γ ζ σ Δt : ℝ) :
    ouCovCoarseProp α β γ ζ σ Δt =
      affineProp (coarseLinearMap (ouLambdaSigma α β γ ζ) Δt)
        (fun _ ↦ ouCoarseCovForcing α β γ ζ σ Δt) := by rfl

/-- Evaluation of `ouCovCoarseProp` agrees with the exact inhomogeneous reduced slow-variance
trajectory `ouInhomReducedCovSol` over step `Δt`. -/
@[simp, grind =]
theorem ouCovCoarseProp_apply (α β γ ζ σ Δt : ℝ) (n : ℕ) (SX : ℝ) :
    ouCovCoarseProp α β γ ζ σ Δt n SX = ouInhomReducedCovSol α β γ ζ σ SX Δt := by
  rw [ouCovCoarseProp_def, affineProp_apply, coarseLinearMap_apply, ← reducedSol_def,
    ← ouInhomReducedCovSol_eq_reducedSol_add_ouCoarseCovForcing]

/-- Sequential fine rollout of `ouCovFineProp` from `S₀` evaluates at step `n` to
`ouInhomCovSol α β γ ζ σ ε S₀ (n * Δt)`. -/
theorem exactMicro_ouCovFineProp (α β γ ζ σ ε Δt : ℝ) (S₀ : MicroState 2) (n : ℕ) :
    exactMicro (ouCovFineProp α β γ ζ σ ε Δt) S₀ n =
      ouInhomCovSol α β γ ζ σ ε S₀ ((n : ℝ) * Δt) := by
  induction n with
  | zero => simp
  | succ m ih =>
      rw [exactMicro_succ, ouCovFineProp_apply, ih, ← ouInhomCovSol_add]
      congr 1; push_cast; ring

/-- Zeroth-iteration macro rollout of `ouCovCoarseProp` from `sx₀` evaluates at step `n` to
`ouInhomReducedCovSol α β γ ζ σ sx₀ (n * Δt)`. -/
theorem pararealMacro_ouCovCoarseProp_zero {U : Type*} (α β γ ζ σ Δt : ℝ) (F : ℕ → U → U)
    (R : U → ℝ) (L : ℝ → U) (matchOp : ℝ → U → U) (sx₀ : ℝ) (S₀ : U) (n : ℕ) :
    pararealMacro (ouCovCoarseProp α β γ ζ σ Δt) F R L matchOp sx₀ S₀ 0 n =
      ouInhomReducedCovSol α β γ ζ σ sx₀ ((n : ℝ) * Δt) := by
  induction n with
  | zero => simp
  | succ m ih =>
      rw [pararealMacro_zero_succ, ouCovCoarseProp_apply, ih, ← ouInhomReducedCovSol_add]
      congr 1; push_cast; ring

/-- Helper: coarse grid step `Δt = T / N` and positive grid times `n * Δt` (`1 ≤ n ≤ N`) belong to
`[0, T]` and `[boundaryLayerTime μMin ε, T]` whenever `boundaryLayerTime μMin ε < T / N`. -/
private theorem covGridTime_mem_intervals {μMin T ε : ℝ} {N : ℕ} (hT : 0 < T) (hN : 0 < N)
    (hBL : boundaryLayerTime μMin ε < T / (N : ℝ)) :
    let Δt := T / (N : ℝ)
    Δt ∈ Set.Icc 0 T ∧ Δt ∈ Set.Icc (boundaryLayerTime μMin ε) T ∧
      ∀ {n : ℕ}, 1 ≤ n → n ≤ N →
        (n : ℝ) * Δt ∈ Set.Icc 0 T ∧ (n : ℝ) * Δt ∈ Set.Icc (boundaryLayerTime μMin ε) T := by
  dsimp only
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hN_one : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hΔt_pos : 0 < T / (N : ℝ) := div_pos hT hN_pos
  have hΔt_le_T : T / (N : ℝ) ≤ T := div_le_self hT.le hN_one
  refine ⟨⟨hΔt_pos.le, hΔt_le_T⟩, ⟨hBL.le, hΔt_le_T⟩, fun {n} hn1 hnN ↦ ?_⟩
  have hn_one : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
  have hn_le_N : (n : ℝ) ≤ (N : ℝ) := by exact_mod_cast hnN
  have hΔt_le_tn : T / (N : ℝ) ≤ (n : ℝ) * (T / (N : ℝ)) := by
    simpa using mul_le_mul_of_nonneg_right hn_one hΔt_pos.le
  have htn_le_T : (n : ℝ) * (T / (N : ℝ)) ≤ T :=
    (mul_le_mul_of_nonneg_right hn_le_N hΔt_pos.le).trans_eq (mul_div_cancel₀ T hN_pos.ne')
  exact ⟨⟨hΔt_pos.le.trans hΔt_le_tn, htn_le_T⟩, ⟨hBL.le.trans hΔt_le_tn, htn_le_T⟩⟩

/-- Helper: converts the homogeneous covariance slow-model bound at `Δt` into the full-norm
homogeneous single-step operator bound with `ε`-independent constant
`C_hom * (1 + (C_A / μMin) * ‖ouQSigma γ‖)`. -/
private theorem covFineLinearMap_model_error_le {α β γ ζ μMin ε Δt C_hom C_A : ℝ}
    (hμ : 0 < μMin) (hChom : 0 < C_hom) (hCA : 0 < C_A) (hε_pos : 0 < ε)
    (hInv : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (ouASigma α β γ ζ ε)⁻¹‖ ≤ C_A / μMin)
    (w : MicroState 2)
    (hDiff : |restrictClassical (multiscaleSol (2 * α) (ouPSigma β) (ouQSigma γ)
          (ouASigma α β γ ζ ε) ε w Δt) -
        reducedSol (ouLambdaSigma α β γ ζ) (restrictClassical w) Δt| ≤
      C_hom * ε * (|restrictClassical w| +
        ‖fastProjClassical w - restrictClassical w •
          Matrix.toEuclideanCLM (𝕜 := ℝ) (ouASigma α β γ ζ ε)⁻¹ (ouQSigma γ)‖)) :
    |restrictClassical
        (fineLinearMap (2 * α) (ouPSigma β) (ouQSigma γ) (ouASigma α β γ ζ ε) ε Δt w) -
      Real.exp (ouLambdaSigma α β γ ζ * Δt) * restrictClassical w| ≤
      (C_hom * (1 + (C_A / μMin) * ‖ouQSigma γ‖)) * ε * (|restrictClassical w| + ‖w‖) := by
  set qss := Matrix.toEuclideanCLM (𝕜 := ℝ) (ouASigma α β γ ζ ε)⁻¹ (ouQSigma γ)
  rw [fineLinearMap_apply, ← reducedSol_def]
  have hqss_le : ‖qss‖ ≤ (C_A / μMin) * ‖ouQSigma γ‖ :=
    (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right hInv (norm_nonneg _))
  have htri : ‖fastProjClassical w - restrictClassical w • qss‖ ≤
      ‖w‖ + |restrictClassical w| * ((C_A / μMin) * ‖ouQSigma γ‖) := by
    calc
      ‖fastProjClassical w - restrictClassical w • qss‖
        ≤ ‖fastProjClassical w‖ + ‖restrictClassical w • qss‖ := norm_sub_le _ _
      _ ≤ ‖w‖ + |restrictClassical w| * ‖qss‖ := by
          rw [norm_smul, Real.norm_eq_abs]
          exact add_le_add_left (norm_fastProjClassical_le_norm w) _
      _ ≤ ‖w‖ + |restrictClassical w| * ((C_A / μMin) * ‖ouQSigma γ‖) :=
          add_le_add_right (mul_le_mul_of_nonneg_left hqss_le (abs_nonneg _)) _
  have hres : |restrictClassical w| + ‖fastProjClassical w - restrictClassical w • qss‖ ≤
      (1 + (C_A / μMin) * ‖ouQSigma γ‖) * (|restrictClassical w| + ‖w‖) := by
    have hnn : 0 ≤ ((C_A / μMin) * ‖ouQSigma γ‖) * ‖w‖ := by positivity
    linarith
  calc
    |restrictClassical (multiscaleSol (2 * α) (ouPSigma β) (ouQSigma γ)
          (ouASigma α β γ ζ ε) ε w Δt) -
        reducedSol (ouLambdaSigma α β γ ζ) (restrictClassical w) Δt|
      ≤ C_hom * ε * ((1 + (C_A / μMin) * ‖ouQSigma γ‖) * (|restrictClassical w| + ‖w‖)) :=
        hDiff.trans (mul_le_mul_of_nonneg_left hres (mul_nonneg hChom.le hε_pos.le))
    _ = (C_hom * (1 + (C_A / μMin) * ‖ouQSigma γ‖)) * ε * (|restrictClassical w| + ‖w‖) := by
        ring

/-- **Convergence of micro-macro Parareal for the inhomogeneous OU covariance system.**
Under `0 < μMin`, `HasOUCovarianceAssumptions α β γ ζ μMin`, and horizon `0 < T`, there exists
`ε₀ ∈ (0, 1)` depending **only** on `(α, β, γ, ζ, μMin, T)` such that for every coarse grid `N > 0`
(`Δt = T / N`), diffusion amplitude `σ : ℝ`, initial covariance state `S₀ : MicroState 2`
(`sx₀ = restrictClassical S₀`, `sy₀ = fastProjClassical S₀`), and Parareal iteration `k`, there
exists `C_k > 0` independent of `ε` such that whenever `ε ∈ (0, ε₀)` and
`boundaryLayerTime μMin ε < Δt`, the macro slow-variance error over `0 ≤ n ≤ N` is bounded by
`C_k * ε ^ ⌈(k + 1) / 2⌉₊` and the full micro covariance error is bounded by
`C_k * ε ^ ⌊(k + 1) / 2⌋₊`. -/
theorem lemma_convergence_mMParareal_variance {α β γ ζ μMin T : ℝ} (hμ : 0 < μMin)
    (hAssump : HasOUCovarianceAssumptions α β γ ζ μMin) (hT : 0 < T) :
    ∃ ε₀ ∈ Set.Ioo (0 : ℝ) 1,
      ∀ (N : ℕ), 0 < N →
        let Δt := T / (N : ℝ)
        ∀ (σ : ℝ) (S₀ : MicroState 2),
          let sx₀ := restrictClassical S₀
          let sy₀ := fastProjClassical S₀
          ∀ (k : ℕ),
            ∃ C_k : ℝ, 0 < C_k ∧
              ∀ ε ∈ Set.Ioo 0 ε₀, boundaryLayerTime μMin ε < Δt →
                Finset.univ.sup' Finset.univ_nonempty
                    (fun i : Fin (N + 1) ↦
                      |pararealMacroError (ouCovCoarseProp α β γ ζ σ Δt)
                        (ouCovFineProp α β γ ζ σ ε Δt) (restrictClassicalCLM 2).toLinearMap
                        (initLift sy₀) matchingClassical sx₀ S₀ k i.1|) ≤
                  C_k * ε ^ ⌈((k : ℝ) + 1) / 2⌉₊ ∧
                Finset.univ.sup' Finset.univ_nonempty
                    (fun i : Fin (N + 1) ↦
                      ‖pararealMicroError (ouCovCoarseProp α β γ ζ σ Δt)
                        (ouCovFineProp α β γ ζ σ ε Δt) (restrictClassicalCLM 2).toLinearMap
                        (initLift sy₀) matchingClassical sx₀ S₀ k i.1‖) ≤
                  C_k * ε ^ ⌊((k : ℝ) + 1) / 2⌋₊ := by
  have hAss := hasOUCovarianceAssumptions_iff.mp hAssump
  obtain ⟨C_A, hCA_pos, _, hInv⟩ := lemma_property_matrix_A_Sigma hμ hAss.1
  obtain ⟨ε₁, hε₁_mem, C_hom, hChom_pos, hHom⟩ :=
    lemma_homogeneous_covariance_bounds hμ hAss.1 hT
  obtain ⟨ε₂, hε₂_mem, hNonhom⟩ := lemma_nonhomogeneous_error hμ hAssump hT
  obtain ⟨ε₃, hε₃_mem, hPostBL⟩ := exists_postBL_fastProj_ouInhomCovSol_bound hμ hAssump hT
  let ε₀ : ℝ := min ε₁ (min ε₂ ε₃)
  have hε₀_mem : ε₀ ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨lt_min hε₁_mem.1 (lt_min hε₂_mem.1 hε₃_mem.1),
      (min_le_left _ _).trans_lt hε₁_mem.2⟩
  refine ⟨ε₀, hε₀_mem, fun N hN σ S₀ k ↦ ?_⟩
  set Δt := T / (N : ℝ)
  set sx₀ := restrictClassical S₀
  set sy₀ := fastProjClassical S₀
  set Λ := ouLambdaSigma α β γ ζ
  obtain ⟨C_nh, hCnh_pos, hNhBd⟩ := hNonhom σ S₀
  obtain ⟨C_bl, hCbl_pos, hBlBd⟩ := hPostBL σ S₀
  let C₀ : ℝ := C_nh + ‖sy₀‖ + C_bl
  let C₁ : ℝ := C_hom * (1 + (C_A / μMin) * ‖ouQSigma γ‖)
  have hC₀_pos : 0 < C₀ := by positivity
  have hC₁_pos : 0 < C₁ := by positivity
  refine ⟨pararealInitConst C₀ C₁ (max C_hom 1) N (Real.exp (Λ * Δt)) k,
    pararealInitConst_pos hC₀_pos hC₁_pos (lt_of_lt_of_le hChom_pos (le_max_left C_hom 1)) N _ k,
    fun ε hε hBL ↦ ?_⟩
  have hε_pos : 0 < ε := hε.1
  have hε_lt_one : ε < 1 := hε.2.trans hε₀_mem.2
  have hε_Ioo : ε ∈ Set.Ioo (0 : ℝ) 1 := ⟨hε_pos, hε_lt_one⟩
  have hε₁ : ε ∈ Set.Ioo 0 ε₁ := ⟨hε_pos, hε.2.trans_le (min_le_left _ _)⟩
  have hε₂ : ε ∈ Set.Ioo 0 ε₂ :=
    ⟨hε_pos, hε.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))⟩
  have hε₃ : ε ∈ Set.Ioo 0 ε₃ :=
    ⟨hε_pos, hε.2.trans_le ((min_le_right _ _).trans (min_le_right _ _))⟩
  obtain ⟨hΔt_Icc, hΔt_BL, htn_mem⟩ := covGridTime_mem_intervals hT hN hBL
  obtain ⟨_, hNh_bdd, hNh_sup⟩ := hNhBd ε hε₂
  have hNh_pt : ∀ t ∈ Set.Icc (0 : ℝ) T,
      |ouInhomReducedCovSol α β γ ζ σ sx₀ t -
        restrictClassical (ouInhomCovSol α β γ ζ σ ε S₀ t)| ≤ C_nh * ε := fun t ht ↦ by
    rw [abs_sub_comm]
    exact (le_csSup hNh_bdd ⟨t, ht, rfl⟩).trans hNh_sup
  have hCnh_le : C_nh ≤ C₀ := by
    have hnn : 0 ≤ ‖sy₀‖ + C_bl := by positivity
    change C_nh ≤ C_nh + ‖sy₀‖ + C_bl
    linarith
  have hE0 : ∀ n ≤ N,
      |pararealMacroError (ouCovCoarseProp α β γ ζ σ Δt) (ouCovFineProp α β γ ζ σ ε Δt)
        (restrictClassicalCLM 2).toLinearMap (initLift sy₀) matchingClassical sx₀ S₀ 0 n| ≤
        C₀ * ε := fun n hnN ↦ by
    cases n with
    | zero =>
        rw [pararealMacroError_zero_right _ _ _ _ _ _ _ (by simp [sx₀]), abs_zero]
        positivity
    | succ m =>
        have hm1 : 1 ≤ m + 1 := Nat.le_add_left 1 m
        rw [pararealMacroError_def, pararealMacro_ouCovCoarseProp_zero, exactMicro_ouCovFineProp,
          restrictClassicalCLM_toLinearMap_apply]
        exact (hNh_pt _ (htn_mem hm1 hnN).1).trans (mul_le_mul_of_nonneg_right hCnh_le hε_pos.le)
  have he0 : ∀ n ≤ N,
      ‖pararealMicroError (ouCovCoarseProp α β γ ζ σ Δt) (ouCovFineProp α β γ ζ σ ε Δt)
        (restrictClassicalCLM 2).toLinearMap (initLift sy₀) matchingClassical sx₀ S₀ 0 n‖ ≤
        C₀ := fun n hnN ↦ by
    cases n with
    | zero =>
        rw [pararealMicroError_zero_right, norm_zero]
        exact hC₀_pos.le
    | succ m =>
        have hm1 : 1 ≤ m + 1 := Nat.le_add_left 1 m
        let tn := ((m + 1 : ℕ) : ℝ) * Δt
        let S_tn := ouInhomCovSol α β γ ζ σ ε S₀ tn
        let SX_tn := ouInhomReducedCovSol α β γ ζ σ sx₀ tn
        have hdecomp : pararealMicroError (ouCovCoarseProp α β γ ζ σ Δt)
            (ouCovFineProp α β γ ζ σ ε Δt) (restrictClassicalCLM 2).toLinearMap (initLift sy₀)
            matchingClassical sx₀ S₀ 0 (m + 1) =
            mkMicroState (SX_tn - restrictClassical S_tn) (sy₀ - fastProjClassical S_tn) := by
          apply microState_ext
          · rw [pararealMicroError_def, restrictClassical_sub, pararealMicro_zero_succ,
              pararealMacro_ouCovCoarseProp_zero, exactMicro_ouCovFineProp,
              restrictClassical_initLift, restrictClassical_mkMicroState]
          · rw [pararealMicroError_def, fastProjClassical_sub, pararealMicro_zero_succ,
              pararealMacro_ouCovCoarseProp_zero, exactMicro_ouCovFineProp,
              fastProjClassical_initLift, fastProjClassical_mkMicroState]
        rw [hdecomp]
        have hmk := norm_mkMicroState_le (SX_tn - restrictClassical S_tn)
          (sy₀ - fastProjClassical S_tn)
        have hE_bd : |SX_tn - restrictClassical S_tn| ≤ C_nh := by
          refine (hNh_pt tn (htn_mem hm1 hnN).1).trans ?_
          simpa using mul_le_mul_of_nonneg_left hε_lt_one.le hCnh_pos.le
        have hF_bd : ‖sy₀ - fastProjClassical S_tn‖ ≤ ‖sy₀‖ + C_bl :=
          (norm_sub_le _ _).trans (add_le_add_right (hBlBd ε hε₃ tn (htn_mem hm1 hnN).2) _)
        refine hmk.trans ?_
        change |SX_tn - restrictClassical S_tn| + ‖sy₀ - fastProjClassical S_tn‖ ≤
          C_nh + ‖sy₀‖ + C_bl
        linarith
  obtain ⟨_, _, hHom_w⟩ := hHom ε hε₁
  have hModel : ∀ w : MicroState 2,
      |restrictClassical
          (fineLinearMap (2 * α) (ouPSigma β) (ouQSigma γ) (ouASigma α β γ ζ ε) ε Δt w) -
        Real.exp (Λ * Δt) * restrictClassical w| ≤
        C₁ * ε * (|restrictClassical w| + ‖w‖) := fun w ↦ by
    obtain ⟨_, hDiff_bdd, _, _, _, _, hDiff_sup, _, _⟩ := hHom_w w
    exact covFineLinearMap_model_error_le hμ hChom_pos hCA_pos hε_pos (hInv ε hε_Ioo) w
      ((le_csSup hDiff_bdd ⟨Δt, hΔt_Icc, rfl⟩).trans hDiff_sup)
  have hFast : ∀ w : MicroState 2,
      ‖fastProjClassical
        (fineLinearMap (2 * α) (ouPSigma β) (ouQSigma γ) (ouASigma α β γ ζ ε) ε Δt w)‖ ≤
        C_hom * (|restrictClassical w| + ε * ‖fastProjClassical w‖) := fun w ↦ by
    obtain ⟨_, _, _, hFast_bdd, _, _, _, hFast_sup, _⟩ := hHom_w w
    rw [fineLinearMap_apply]
    exact (le_csSup hFast_bdd ⟨Δt, hΔt_BL, rfl⟩).trans hFast_sup
  rw [ouCovCoarseProp_def] at hE0 he0 ⊢
  rw [ouCovFineProp_def] at hE0 he0 ⊢
  exact affine_multiscale_parareal_initLift_sup Λ Δt N
    (fun _ ↦ ouCoarseCovForcing α β γ ζ σ Δt)
    (fineLinearMap (2 * α) (ouPSigma β) (ouQSigma γ) (ouASigma α β γ ζ ε) ε Δt)
    (fun _ ↦ ouFineCovForcing α β γ ζ σ ε Δt)
    (initLift sy₀) sx₀ S₀ hC₀_pos hC₁_pos hChom_pos hε_Ioo rfl
    (restrictClassical_initLift sy₀) hE0 he0 hModel hFast k

end InhomogeneousCovarianceConvergence

/-! ### Part 3: Full 5D SDE Moment Micro-Macro Parareal Decoupling and Convergence -/

section FullMomentSystemDecouplingAndConvergence

/-- Joint 5D step-indexed fine propagator advancing `(m_x, m_y, Σ_x, Σ_{xy}, Σ_y)` on
`MomentMicroState` via `ouMeanFineProp` and `ouCovFineProp`. -/
def ouMomentFineProp (α β γ ζ σ ε Δt : ℝ) (n : ℕ) (u : MomentMicroState) : MomentMicroState :=
  mkMomentMicroState
    (ouMeanFineProp α β γ ζ ε Δt n (momentToMean u))
    (ouCovFineProp α β γ ζ σ ε Δt n (momentToCov u))

/-- Definitional unfolding of `ouMomentFineProp`. -/
theorem ouMomentFineProp_def (α β γ ζ σ ε Δt : ℝ) (n : ℕ) (u : MomentMicroState) :
    ouMomentFineProp α β γ ζ σ ε Δt n u =
      mkMomentMicroState
        (ouMeanFineProp α β γ ζ ε Δt n (momentToMean u))
        (ouCovFineProp α β γ ζ σ ε Δt n (momentToCov u)) := by rfl

/-- Mean-component projection of `ouMomentFineProp`. -/
@[simp, grind =]
theorem momentToMean_ouMomentFineProp (α β γ ζ σ ε Δt : ℝ) (n : ℕ) (u : MomentMicroState) :
    momentToMean (ouMomentFineProp α β γ ζ σ ε Δt n u) =
      ouMeanFineProp α β γ ζ ε Δt n (momentToMean u) := by
  rw [ouMomentFineProp_def, momentToMean_mkMomentMicroState]

/-- Covariance-component projection of `ouMomentFineProp`. -/
@[simp, grind =]
theorem momentToCov_ouMomentFineProp (α β γ ζ σ ε Δt : ℝ) (n : ℕ) (u : MomentMicroState) :
    momentToCov (ouMomentFineProp α β γ ζ σ ε Δt n u) =
      ouCovFineProp α β γ ζ σ ε Δt n (momentToCov u) := by
  rw [ouMomentFineProp_def, momentToCov_mkMomentMicroState]

/-- Coordinate `0` (slow mean `m_x`) of `ouMomentFineProp`. -/
@[simp, grind =]
theorem ouMomentFineProp_apply_zero (α β γ ζ σ ε Δt : ℝ) (n : ℕ) (u : MomentMicroState) :
    ouMomentFineProp α β γ ζ σ ε Δt n u 0 =
      restrictClassical (ouMeanFineProp α β γ ζ ε Δt n (momentToMean u)) := by
  rw [ouMomentFineProp_def, mkMomentMicroState_def]; rfl

/-- Coordinate `1` (fast mean `m_y`) of `ouMomentFineProp`. -/
@[simp, grind =]
theorem ouMomentFineProp_apply_one (α β γ ζ σ ε Δt : ℝ) (n : ℕ) (u : MomentMicroState) :
    ouMomentFineProp α β γ ζ σ ε Δt n u 1 =
      fastProjClassical (ouMeanFineProp α β γ ζ ε Δt n (momentToMean u)) 0 := by
  rw [ouMomentFineProp_def, mkMomentMicroState_def]; rfl

/-- Coordinate `2` (slow variance `Σ_x`) of `ouMomentFineProp`. -/
@[simp, grind =]
theorem ouMomentFineProp_apply_two (α β γ ζ σ ε Δt : ℝ) (n : ℕ) (u : MomentMicroState) :
    ouMomentFineProp α β γ ζ σ ε Δt n u 2 =
      restrictClassical (ouCovFineProp α β γ ζ σ ε Δt n (momentToCov u)) := by
  rw [ouMomentFineProp_def, mkMomentMicroState_def]; rfl

/-- Coordinate `3` (cross-covariance `Σ_{xy}`) of `ouMomentFineProp`. -/
@[simp, grind =]
theorem ouMomentFineProp_apply_three (α β γ ζ σ ε Δt : ℝ) (n : ℕ) (u : MomentMicroState) :
    ouMomentFineProp α β γ ζ σ ε Δt n u 3 =
      fastProjClassical (ouCovFineProp α β γ ζ σ ε Δt n (momentToCov u)) 0 := by
  rw [ouMomentFineProp_def, mkMomentMicroState_def]; rfl

/-- Coordinate `4` (fast variance `Σ_y`) of `ouMomentFineProp`. -/
@[simp, grind =]
theorem ouMomentFineProp_apply_four (α β γ ζ σ ε Δt : ℝ) (n : ℕ) (u : MomentMicroState) :
    ouMomentFineProp α β γ ζ σ ε Δt n u 4 =
      fastProjClassical (ouCovFineProp α β γ ζ σ ε Δt n (momentToCov u)) 1 := by
  rw [ouMomentFineProp_def, mkMomentMicroState_def]; rfl

/-- Joint 2D step-indexed coarse propagator advancing `(M_X, S_X)` on `MomentMacroState` via
`ouMeanCoarseProp` and `ouCovCoarseProp`. -/
def ouMomentCoarseProp (α β γ ζ σ Δt : ℝ) (n : ℕ) (U : MomentMacroState) : MomentMacroState :=
  WithLp.toLp 2 ![ouMeanCoarseProp α β γ ζ Δt n (U 0), ouCovCoarseProp α β γ ζ σ Δt n (U 1)]

/-- Definitional unfolding of `ouMomentCoarseProp`. -/
theorem ouMomentCoarseProp_def (α β γ ζ σ Δt : ℝ) (n : ℕ) (U : MomentMacroState) :
    ouMomentCoarseProp α β γ ζ σ Δt n U =
      WithLp.toLp 2
        ![ouMeanCoarseProp α β γ ζ Δt n (U 0), ouCovCoarseProp α β γ ζ σ Δt n (U 1)] := by rfl

/-- Coordinate `0` (coarse slow mean) of `ouMomentCoarseProp`. -/
@[simp, grind =]
theorem ouMomentCoarseProp_apply_zero (α β γ ζ σ Δt : ℝ) (n : ℕ) (U : MomentMacroState) :
    ouMomentCoarseProp α β γ ζ σ Δt n U 0 = ouMeanCoarseProp α β γ ζ Δt n (U 0) := by
  rw [ouMomentCoarseProp_def]; rfl

/-- Coordinate `1` (coarse slow variance) of `ouMomentCoarseProp`. -/
@[simp, grind =]
theorem ouMomentCoarseProp_apply_one (α β γ ζ σ Δt : ℝ) (n : ℕ) (U : MomentMacroState) :
    ouMomentCoarseProp α β γ ζ σ Δt n U 1 = ouCovCoarseProp α β γ ζ σ Δt n (U 1) := by
  rw [ouMomentCoarseProp_def]; rfl

private lemma momentToMean_ouSdeLifting (u₀ : MomentMicroState) (U : MomentMacroState) :
    momentToMean (ouSdeLifting u₀ U) =
      initLift (fastProjClassical (momentToMean u₀)) (U 0) := by
  refine microState_ext ?_ (by ext i; fin_cases i; simp)
  simp

private lemma momentToCov_ouSdeLifting (u₀ : MomentMicroState) (U : MomentMacroState) :
    momentToCov (ouSdeLifting u₀ U) =
      initLift (fastProjClassical (momentToCov u₀)) (U 1) := by
  refine microState_ext ?_ (by ext i; fin_cases i <;> simp)
  simp

private lemma momentToMean_ouSdeMatching (U : MomentMacroState) (u : MomentMicroState) :
    momentToMean (ouSdeMatching U u) = matchingClassical (U 0) (momentToMean u) := by
  refine microState_ext ?_ (by ext i; fin_cases i; simp)
  simp

private lemma momentToCov_ouSdeMatching (U : MomentMacroState) (u : MomentMicroState) :
    momentToCov (ouSdeMatching U u) = matchingClassical (U 1) (momentToCov u) := by
  refine microState_ext ?_ (by ext i; fin_cases i <;> simp)
  simp

private lemma mkMomentMicroState_sub (m₁ m₂ : MicroState 1) (s₁ s₂ : MicroState 2) :
    mkMomentMicroState (m₁ - m₂) (s₁ - s₂) =
      mkMomentMicroState m₁ s₁ - mkMomentMicroState m₂ s₂ := by
  ext i
  fin_cases i <;>
    simp [mkMomentMicroState_def]

/-- Exact sequential rollout decoupling: advancing `ouMomentFineProp` over `n` steps decouples
into `ouMeanFineProp` on `momentToMean u₀` and `ouCovFineProp` on `momentToCov u₀`. -/
theorem exactMicro_ouMomentFineProp (α β γ ζ σ ε Δt : ℝ) (u₀ : MomentMicroState) (n : ℕ) :
    exactMicro (ouMomentFineProp α β γ ζ σ ε Δt) u₀ n =
      mkMomentMicroState
        (exactMicro (ouMeanFineProp α β γ ζ ε Δt) (momentToMean u₀) n)
        (exactMicro (ouCovFineProp α β γ ζ σ ε Δt) (momentToCov u₀) n) := by
  induction n with
  | zero => rw [exactMicro_zero, exactMicro_zero, exactMicro_zero, mkMomentMicroState_eta]
  | succ m ih =>
      rw [exactMicro_succ, exactMicro_succ, exactMicro_succ, ih, ouMomentFineProp_def,
        momentToMean_mkMomentMicroState, momentToCov_mkMomentMicroState]

/-- Unified state decoupling for the 5D SDE moment micro-macro Parareal recursion across all
iterations `k` and grid steps `n`. -/
private theorem pararealState_ouMoment_eq (α β γ ζ σ ε Δt : ℝ) (U₀ : MomentMacroState)
    (u₀ : MomentMicroState) (k n : ℕ) :
    pararealState (ouMomentCoarseProp α β γ ζ σ Δt) (ouMomentFineProp α β γ ζ σ ε Δt)
        ouSdeRestrict.toLinearMap (ouSdeLifting u₀) ouSdeMatching U₀ u₀ k n =
      (WithLp.toLp 2
          ![pararealMacro (ouMeanCoarseProp α β γ ζ Δt) (ouMeanFineProp α β γ ζ ε Δt)
              (restrictClassicalCLM 1).toLinearMap
              (initLift (fastProjClassical (momentToMean u₀)))
              matchingClassical (U₀ 0) (momentToMean u₀) k n,
            pararealMacro (ouCovCoarseProp α β γ ζ σ Δt) (ouCovFineProp α β γ ζ σ ε Δt)
              (restrictClassicalCLM 2).toLinearMap
              (initLift (fastProjClassical (momentToCov u₀)))
              matchingClassical (U₀ 1) (momentToCov u₀) k n],
        mkMomentMicroState
          (pararealMicro (ouMeanCoarseProp α β γ ζ Δt) (ouMeanFineProp α β γ ζ ε Δt)
            (restrictClassicalCLM 1).toLinearMap
            (initLift (fastProjClassical (momentToMean u₀)))
            matchingClassical (U₀ 0) (momentToMean u₀) k n)
          (pararealMicro (ouCovCoarseProp α β γ ζ σ Δt) (ouCovFineProp α β γ ζ σ ε Δt)
            (restrictClassicalCLM 2).toLinearMap
            (initLift (fastProjClassical (momentToCov u₀)))
            matchingClassical (U₀ 1) (momentToCov u₀) k n)) := by
  set M_it := pararealMacro (ouMeanCoarseProp α β γ ζ Δt) (ouMeanFineProp α β γ ζ ε Δt)
    (restrictClassicalCLM 1).toLinearMap (initLift (fastProjClassical (momentToMean u₀)))
    matchingClassical (U₀ 0) (momentToMean u₀)
  set SX_it := pararealMacro (ouCovCoarseProp α β γ ζ σ Δt) (ouCovFineProp α β γ ζ σ ε Δt)
    (restrictClassicalCLM 2).toLinearMap (initLift (fastProjClassical (momentToCov u₀)))
    matchingClassical (U₀ 1) (momentToCov u₀)
  set m_it := pararealMicro (ouMeanCoarseProp α β γ ζ Δt) (ouMeanFineProp α β γ ζ ε Δt)
    (restrictClassicalCLM 1).toLinearMap (initLift (fastProjClassical (momentToMean u₀)))
    matchingClassical (U₀ 0) (momentToMean u₀)
  set S_it := pararealMicro (ouCovCoarseProp α β γ ζ σ Δt) (ouCovFineProp α β γ ζ σ ε Δt)
    (restrictClassicalCLM 2).toLinearMap (initLift (fastProjClassical (momentToCov u₀)))
    matchingClassical (U₀ 1) (momentToCov u₀)
  induction k generalizing n with
  | zero =>
      induction n with
      | zero =>
          dsimp only [M_it, SX_it, m_it, S_it]
          rw [pararealState_zero_right, pararealMacro_zero_right, pararealMacro_zero_right,
            pararealMicro_zero_right, pararealMicro_zero_right, mkMomentMicroState_eta]
          refine Prod.ext ?_ rfl
          ext i; fin_cases i <;> rfl
      | succ m ihm =>
          rw [pararealState_zero_succ, ihm]
          have hC : ouMomentCoarseProp α β γ ζ σ Δt m
              (WithLp.toLp 2 ![M_it 0 m, SX_it 0 m]) =
              WithLp.toLp 2 ![M_it 0 (m + 1), SX_it 0 (m + 1)] := by
            ext i; fin_cases i <;> simp [ouMomentCoarseProp_def, M_it, SX_it]
          rw [hC]
          refine Prod.ext rfl ?_
          rw [← mkMomentMicroState_eta (ouSdeLifting u₀ _), momentToMean_ouSdeLifting,
            momentToCov_ouSdeLifting]
          dsimp only [m_it, S_it]
          rw [pararealMicro_zero_succ, pararealMicro_zero_succ]
          rfl
  | succ k ihk =>
      induction n with
      | zero =>
          dsimp only [M_it, SX_it, m_it, S_it]
          rw [pararealState_zero_right, pararealMacro_zero_right, pararealMacro_zero_right,
            pararealMicro_zero_right, pararealMicro_zero_right, mkMomentMicroState_eta]
          refine Prod.ext ?_ rfl
          ext i; fin_cases i <;> rfl
      | succ m ihm =>
          rw [pararealState_succ_succ, ihk m, ihm]
          dsimp only
          have hfine : ouMomentFineProp α β γ ζ σ ε Δt m
              (mkMomentMicroState (m_it k m) (S_it k m)) =
              mkMomentMicroState (ouMeanFineProp α β γ ζ ε Δt m (m_it k m))
                (ouCovFineProp α β γ ζ σ ε Δt m (S_it k m)) := by
            rw [ouMomentFineProp_def, momentToMean_mkMomentMicroState,
              momentToCov_mkMomentMicroState]
          have hXnext : ouMomentCoarseProp α β γ ζ σ Δt m
                (WithLp.toLp 2 ![M_it (k + 1) m, SX_it (k + 1) m]) +
                ouSdeRestrict.toLinearMap
                  (ouMomentFineProp α β γ ζ σ ε Δt m (mkMomentMicroState (m_it k m) (S_it k m))) -
                ouMomentCoarseProp α β γ ζ σ Δt m (WithLp.toLp 2 ![M_it k m, SX_it k m]) =
              WithLp.toLp 2 ![M_it (k + 1) (m + 1), SX_it (k + 1) (m + 1)] := by
            rw [hfine]
            ext i; fin_cases i <;>
              simp [ouMomentCoarseProp_def, mkMomentMicroState_def, M_it, SX_it, m_it, S_it]
          rw [hXnext, hfine]
          refine Prod.ext rfl ?_
          rw [← mkMomentMicroState_eta (ouSdeMatching _ _), momentToMean_ouSdeMatching,
            momentToCov_ouSdeMatching, momentToMean_mkMomentMicroState,
            momentToCov_mkMomentMicroState]
          dsimp only [m_it, S_it]
          rw [pararealMicro_succ_succ, pararealMicro_succ_succ]
          rfl

/-- **Exact macro decoupling of 5D SDE moment micro-macro Parareal**: at every iteration `k` and
grid step `n`, the 2D macro iterate `(M_{X,n}^k, S_{X,n}^k)` splits into the independent mean and
covariance Parareal macro iterates. -/
theorem pararealMacro_ouMoment_eq (α β γ ζ σ ε Δt : ℝ) (U₀ : MomentMacroState)
    (u₀ : MomentMicroState) (k n : ℕ) :
    pararealMacro (ouMomentCoarseProp α β γ ζ σ Δt) (ouMomentFineProp α β γ ζ σ ε Δt)
        ouSdeRestrict.toLinearMap (ouSdeLifting u₀) ouSdeMatching U₀ u₀ k n =
      WithLp.toLp 2
        ![pararealMacro (ouMeanCoarseProp α β γ ζ Δt) (ouMeanFineProp α β γ ζ ε Δt)
            (restrictClassicalCLM 1).toLinearMap
            (initLift (fastProjClassical (momentToMean u₀)))
            matchingClassical (U₀ 0) (momentToMean u₀) k n,
          pararealMacro (ouCovCoarseProp α β γ ζ σ Δt) (ouCovFineProp α β γ ζ σ ε Δt)
            (restrictClassicalCLM 2).toLinearMap
            (initLift (fastProjClassical (momentToCov u₀)))
            matchingClassical (U₀ 1) (momentToCov u₀) k n] := by
  rw [pararealMacro_def, pararealState_ouMoment_eq]

/-- **Exact micro decoupling of 5D SDE moment micro-macro Parareal**: at every iteration `k` and
grid step `n`, the 5D micro iterate `(m_{x,n}^k, m_{y,n}^k, Σ_{x,n}^k, Σ_{xy,n}^k, Σ_{y,n}^k)`
splits via `mkMomentMicroState` into the independent mean and covariance Parareal micro iterates.
-/
theorem pararealMicro_ouMoment_eq (α β γ ζ σ ε Δt : ℝ) (U₀ : MomentMacroState)
    (u₀ : MomentMicroState) (k n : ℕ) :
    pararealMicro (ouMomentCoarseProp α β γ ζ σ Δt) (ouMomentFineProp α β γ ζ σ ε Δt)
        ouSdeRestrict.toLinearMap (ouSdeLifting u₀) ouSdeMatching U₀ u₀ k n =
      mkMomentMicroState
        (pararealMicro (ouMeanCoarseProp α β γ ζ Δt) (ouMeanFineProp α β γ ζ ε Δt)
          (restrictClassicalCLM 1).toLinearMap
          (initLift (fastProjClassical (momentToMean u₀)))
          matchingClassical (U₀ 0) (momentToMean u₀) k n)
        (pararealMicro (ouCovCoarseProp α β γ ζ σ Δt) (ouCovFineProp α β γ ζ σ ε Δt)
          (restrictClassicalCLM 2).toLinearMap
          (initLift (fastProjClassical (momentToCov u₀)))
          matchingClassical (U₀ 1) (momentToCov u₀) k n) := by
  rw [pararealMicro_def, pararealState_ouMoment_eq]

/-- **Exact macro error decoupling for the 5D SDE moment Parareal system** across all iterations
`k` and grid steps `n`. -/
theorem pararealMacroError_ouMoment_eq (α β γ ζ σ ε Δt : ℝ) (U₀ : MomentMacroState)
    (u₀ : MomentMicroState) (k n : ℕ) :
    pararealMacroError (ouMomentCoarseProp α β γ ζ σ Δt) (ouMomentFineProp α β γ ζ σ ε Δt)
        ouSdeRestrict.toLinearMap (ouSdeLifting u₀) ouSdeMatching U₀ u₀ k n =
      WithLp.toLp 2
        ![pararealMacroError (ouMeanCoarseProp α β γ ζ Δt) (ouMeanFineProp α β γ ζ ε Δt)
            (restrictClassicalCLM 1).toLinearMap
            (initLift (fastProjClassical (momentToMean u₀)))
            matchingClassical (U₀ 0) (momentToMean u₀) k n,
          pararealMacroError (ouCovCoarseProp α β γ ζ σ Δt) (ouCovFineProp α β γ ζ σ ε Δt)
            (restrictClassicalCLM 2).toLinearMap
            (initLift (fastProjClassical (momentToCov u₀)))
            matchingClassical (U₀ 1) (momentToCov u₀) k n] := by
  rw [pararealMacroError_def, pararealMacro_ouMoment_eq, exactMicro_ouMomentFineProp,
    pararealMacroError_def, pararealMacroError_def]
  ext i; fin_cases i <;>
    simp [mkMomentMicroState_def]

/-- **Exact micro error decoupling for the 5D SDE moment Parareal system** across all iterations
`k` and grid steps `n`. -/
theorem pararealMicroError_ouMoment_eq (α β γ ζ σ ε Δt : ℝ) (U₀ : MomentMacroState)
    (u₀ : MomentMicroState) (k n : ℕ) :
    pararealMicroError (ouMomentCoarseProp α β γ ζ σ Δt) (ouMomentFineProp α β γ ζ σ ε Δt)
        ouSdeRestrict.toLinearMap (ouSdeLifting u₀) ouSdeMatching U₀ u₀ k n =
      mkMomentMicroState
        (pararealMicroError (ouMeanCoarseProp α β γ ζ Δt) (ouMeanFineProp α β γ ζ ε Δt)
          (restrictClassicalCLM 1).toLinearMap
          (initLift (fastProjClassical (momentToMean u₀)))
          matchingClassical (U₀ 0) (momentToMean u₀) k n)
        (pararealMicroError (ouCovCoarseProp α β γ ζ σ Δt) (ouCovFineProp α β γ ζ σ ε Δt)
          (restrictClassicalCLM 2).toLinearMap
          (initLift (fastProjClassical (momentToCov u₀)))
          matchingClassical (U₀ 1) (momentToCov u₀) k n) := by
  rw [pararealMicroError_def, pararealMicro_ouMoment_eq, exactMicro_ouMomentFineProp,
    ← mkMomentMicroState_sub, pararealMicroError_def, pararealMicroError_def]

/-- Monotonicity of `boundaryLayerTime` in the spectral margin: for `0 < μ₁ ≤ μ₂` and
`ε ∈ (0, 1)`, a larger fast decay rate yields a shorter boundary-layer time
`boundaryLayerTime μ₂ ε ≤ boundaryLayerTime μ₁ ε`. -/
theorem boundaryLayerTime_anti_left {μ₁ μ₂ ε : ℝ} (hμ₁ : 0 < μ₁) (hle : μ₁ ≤ μ₂)
    (hε : ε ∈ Set.Ioo (0 : ℝ) 1) :
    boundaryLayerTime μ₂ ε ≤ boundaryLayerTime μ₁ ε := by
  rw [boundaryLayerTime_def, boundaryLayerTime_def]
  have hlog : 0 ≤ Real.log (1 / ε) := (Real.log_pos ((one_lt_div hε.1).mpr hε.2)).le
  exact mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_left (by linarith [hε.1]) hμ₁ hle) hlog

private lemma norm_toLp_two_le_add_abs (a b : ℝ) :
    ‖(WithLp.toLp 2 ![a, b] : MomentMacroState)‖ ≤ |a| + |b| := by
  have hsq : ‖(WithLp.toLp 2 ![a, b] : MomentMacroState)‖ ^ 2 ≤ (|a| + |b|) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs]
    have hnn : 0 ≤ 2 * |a| * |b| := by positivity
    linarith
  exact le_of_sq_le_sq hsq (by positivity)

private lemma norm_mkMomentMicroState_le (m : MicroState 1) (s : MicroState 2) :
    ‖mkMomentMicroState m s‖ ≤ ‖m‖ + ‖s‖ := by
  have hsq : ‖mkMomentMicroState m s‖ ^ 2 ≤ (‖m‖ + ‖s‖) ^ 2 := by
    rw [norm_mkMomentMicroState_sq]
    have hnn : 0 ≤ 2 * ‖m‖ * ‖s‖ := by positivity
    linarith
  exact le_of_sq_le_sq hsq (by positivity)

/-- **Convergence of micro-macro Parareal for the full 5D OU SDE moment system.**
Under `0 < μMin`, `HasOUCovarianceAssumptions α β γ ζ μMin`, and horizon `0 < T`, there exists
`ε₀ ∈ (0, 1)` depending only on `(α, β, γ, ζ, μMin, T)` such that for every coarse grid `N > 0`
(`Δt = T / N`), diffusion amplitude `σ : ℝ`, initial 5D moment state `u₀ : MomentMicroState`
(`U₀ = ouSdeRestrict u₀`), and iteration `k`, there exists `C_k > 0` independent of `ε` such that
whenever `ε ∈ (0, ε₀)` and `boundaryLayerTime μMin ε < Δt`, the Euclidean norm of the 2D macro
error `(E_{m_x,n}^k, E_{Σ_x,n}^k)` is bounded by `C_k * ε ^ ⌈(k + 1) / 2⌉₊` and the Euclidean norm
of the 5D micro error is bounded by `C_k * ε ^ ⌊(k + 1) / 2⌋₊` across `0 ≤ n ≤ N`. -/
theorem theorem_ou_moment_parareal_convergence {α β γ ζ μMin T : ℝ} (hμ : 0 < μMin)
    (hAssump : HasOUCovarianceAssumptions α β γ ζ μMin) (hT : 0 < T) :
    ∃ ε₀ ∈ Set.Ioo (0 : ℝ) 1,
      ∀ (N : ℕ), 0 < N →
        let Δt := T / (N : ℝ)
        ∀ (σ : ℝ) (u₀ : MomentMicroState),
          let U₀ := ouSdeRestrict u₀
          ∀ (k : ℕ),
            ∃ C_k : ℝ, 0 < C_k ∧
              ∀ ε ∈ Set.Ioo 0 ε₀, boundaryLayerTime μMin ε < Δt →
                Finset.univ.sup' Finset.univ_nonempty
                    (fun i : Fin (N + 1) ↦
                      ‖pararealMacroError (ouMomentCoarseProp α β γ ζ σ Δt)
                        (ouMomentFineProp α β γ ζ σ ε Δt) ouSdeRestrict.toLinearMap
                        (ouSdeLifting u₀) ouSdeMatching U₀ u₀ k i.1‖) ≤
                  C_k * ε ^ ⌈((k : ℝ) + 1) / 2⌉₊ ∧
                Finset.univ.sup' Finset.univ_nonempty
                    (fun i : Fin (N + 1) ↦
                      ‖pararealMicroError (ouMomentCoarseProp α β γ ζ σ Δt)
                        (ouMomentFineProp α β γ ζ σ ε Δt) ouSdeRestrict.toLinearMap
                        (ouSdeLifting u₀) ouSdeMatching U₀ u₀ k i.1‖) ≤
                  C_k * ε ^ ⌊((k : ℝ) + 1) / 2⌋₊ := by
  have hAss := hasOUCovarianceAssumptions_iff.mp hAssump
  obtain ⟨hζ_le, hζ_neg, _⟩ := zeta_le_neg_of_hasSpectralMargin_ouASigma hμ hAss.1
  obtain ⟨ε₁, hε₁_mem, hMean⟩ := lemma_ou_mean_parareal_convergence α β γ hζ_neg hT
  obtain ⟨ε₂, hε₂_mem, hCov⟩ := lemma_convergence_mMParareal_variance hμ hAssump hT
  refine ⟨min ε₁ ε₂, ⟨lt_min hε₁_mem.1 hε₂_mem.1, (min_le_left _ _).trans_lt hε₁_mem.2⟩,
    fun N hN σ u₀ k ↦ ?_⟩
  set Δt := T / (N : ℝ)
  set U₀ := ouSdeRestrict u₀
  set m₀ := momentToMean u₀
  set S₀ := momentToCov u₀
  obtain ⟨C_m, hCm_pos, hCm⟩ := hMean N hN m₀ k
  obtain ⟨C_c, hCc_pos, hCc⟩ := hCov N hN σ S₀ k
  refine ⟨C_m + C_c, add_pos hCm_pos hCc_pos, fun ε hε hBL ↦ ?_⟩
  have hε₁ : ε ∈ Set.Ioo 0 ε₁ := ⟨hε.1, hε.2.trans_le (min_le_left _ _)⟩
  have hε₂ : ε ∈ Set.Ioo 0 ε₂ := ⟨hε.1, hε.2.trans_le (min_le_right _ _)⟩
  have hε_Ioo : ε ∈ Set.Ioo (0 : ℝ) 1 := ⟨hε.1, hε₁.2.trans hε₁_mem.2⟩
  have hBL_mean : boundaryLayerTime (-ζ) ε < Δt :=
    (boundaryLayerTime_anti_left hμ (by linarith) hε_Ioo).trans_lt hBL
  obtain ⟨hEm_sup, hem_sup⟩ := hCm ε hε₁ hBL_mean
  obtain ⟨hEc_sup, hec_sup⟩ := hCc ε hε₂ hBL
  have hU₀_0 : U₀ 0 = restrictClassical m₀ := by
    rw [ouSdeRestrict_apply_zero, restrictClassical_momentToMean]
  have hU₀_1 : U₀ 1 = restrictClassical S₀ := by
    rw [ouSdeRestrict_apply_one, restrictClassical_momentToCov]
  refine ⟨Finset.sup'_le _ _ fun i hi ↦ ?_, Finset.sup'_le _ _ fun i hi ↦ ?_⟩
  · rw [pararealMacroError_ouMoment_eq, hU₀_0, hU₀_1]
    have h1 := (Finset.le_sup'
      (f := fun j : Fin (N + 1) ↦
        |pararealMacroError (ouMeanCoarseProp α β γ ζ Δt) (ouMeanFineProp α β γ ζ ε Δt)
          (restrictClassicalCLM 1).toLinearMap (initLift (fastProjClassical m₀))
          matchingClassical (restrictClassical m₀) m₀ k j.1|) hi).trans hEm_sup
    have h2 := (Finset.le_sup'
      (f := fun j : Fin (N + 1) ↦
        |pararealMacroError (ouCovCoarseProp α β γ ζ σ Δt) (ouCovFineProp α β γ ζ σ ε Δt)
          (restrictClassicalCLM 2).toLinearMap (initLift (fastProjClassical S₀))
          matchingClassical (restrictClassical S₀) S₀ k j.1|) hi).trans hEc_sup
    exact (norm_toLp_two_le_add_abs _ _).trans ((add_le_add h1 h2).trans_eq (by ring))
  · rw [pararealMicroError_ouMoment_eq, hU₀_0, hU₀_1]
    have h1 := (Finset.le_sup'
      (f := fun j : Fin (N + 1) ↦
        ‖pararealMicroError (ouMeanCoarseProp α β γ ζ Δt) (ouMeanFineProp α β γ ζ ε Δt)
          (restrictClassicalCLM 1).toLinearMap (initLift (fastProjClassical m₀))
          matchingClassical (restrictClassical m₀) m₀ k j.1‖) hi).trans hem_sup
    have h2 := (Finset.le_sup'
      (f := fun j : Fin (N + 1) ↦
        ‖pararealMicroError (ouCovCoarseProp α β γ ζ σ Δt) (ouCovFineProp α β γ ζ σ ε Δt)
          (restrictClassicalCLM 2).toLinearMap (initLift (fastProjClassical S₀))
          matchingClassical (restrictClassical S₀) S₀ k j.1‖) hi).trans hec_sup
    exact (norm_mkMomentMicroState_le _ _).trans ((add_le_add h1 h2).trans_eq (by ring))

end FullMomentSystemDecouplingAndConvergence

/-! ### Part 4: Benchmark Parameter Verification and Unconditional Joint Non-Vacuity -/

section NumericalBenchmarkVerification

/-- Slow drift coefficient `α = -1` of the numerical benchmark configuration. -/
def testAlpha : ℝ := -1
/-- Definitional unfolding of `testAlpha`. -/
theorem testAlpha_def : testAlpha = -1 := by rfl

/-- Fast-to-slow drift coupling `β = -1` of the numerical benchmark configuration. -/
def testBeta : ℝ := -1
/-- Definitional unfolding of `testBeta`. -/
theorem testBeta_def : testBeta = -1 := by rfl

/-- Slow-to-fast drift coupling `γ = 1 / 10` of the numerical benchmark configuration. -/
def testGamma : ℝ := 1 / 10
/-- Definitional unfolding of `testGamma`. -/
theorem testGamma_def : testGamma = 1 / 10 := by rfl

/-- Fast dissipation coefficient `ζ = -1` of the numerical benchmark configuration. -/
def testZeta : ℝ := -1
/-- Definitional unfolding of `testZeta`. -/
theorem testZeta_def : testZeta = -1 := by rfl

/-- Diffusion amplitude `σ = 1 / 2` of the numerical benchmark configuration. -/
def testSigma : ℝ := 1 / 2
/-- Definitional unfolding of `testSigma`. -/
theorem testSigma_def : testSigma = 1 / 2 := by rfl

/-- Terminal time horizon `T = 10` of the numerical benchmark configuration. -/
def testT : ℝ := 10
/-- Definitional unfolding of `testT`. -/
theorem testT_def : testT = 10 := by rfl

/-- Number of coarse time intervals `N = 10` of the numerical benchmark configuration. -/
def testN : ℕ := 10
/-- Definitional unfolding of `testN`. -/
theorem testN_def : testN = 10 := by rfl

/-- Initial 5D moment state `(100, 100, 0, 0, 0)` of the numerical benchmark configuration. -/
def testInitMoment : MomentMicroState := WithLp.toLp 2 ![100, 100, 0, 0, 0]
/-- Definitional unfolding of `testInitMoment`. -/
theorem testInitMoment_def : testInitMoment = WithLp.toLp 2 ![100, 100, 0, 0, 0] := by rfl

/-- Analytical spectral-margin and invertibility verification on the closed interval `[0, 1]` for
the benchmark covariance submatrix `ouASigma testAlpha testBeta testGamma testZeta ε`. -/
theorem testParams_hasSpectralMargin_Icc :
    (∀ ε ∈ Set.Icc (0 : ℝ) 1,
      HasSpectralMargin (ouASigma testAlpha testBeta testGamma testZeta ε) (9 / 10)) ∧
    (∀ ε ∈ Set.Icc (0 : ℝ) 1,
      IsUnit (ouASigma testAlpha testBeta testGamma testZeta ε)) := by
  have hmargin : ∀ ε ∈ Set.Icc (0 : ℝ) 1,
      HasSpectralMargin (ouASigma testAlpha testBeta testGamma testZeta ε) (9 / 10) :=
    fun ε hε ↦ by
      have hμ : (0 : ℝ) < 9 / 10 := by norm_num
      rw [hasSpectralMargin_fin_two_iff hμ, testAlpha_def, testBeta_def, testGamma_def,
        testZeta_def]
      simp only [Matrix.trace_fin_two, Matrix.det_fin_two, Matrix.sub_apply, Matrix.smul_apply,
        ouASigma_apply_zero_zero, ouASigma_apply_zero_one, ouASigma_apply_one_zero,
        ouASigma_apply_one_one, Matrix.one_apply_eq,
        Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
        Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0), smul_eq_mul, mul_one, mul_zero,
        sub_zero]
      exact ⟨by linarith [hε.1], by linarith [hε.1]⟩
  exact ⟨hmargin, fun ε hε ↦ (hmargin ε hε).isUnit⟩

/-- Standing covariance parameter assumptions `HasOUCovarianceAssumptions` hold on `(0, 1)` for the
benchmark parameters with spectral margin `9 / 10`. -/
theorem testParams_hasOUCovarianceAssumptions :
    HasOUCovarianceAssumptions testAlpha testBeta testGamma testZeta (9 / 10) := by
  rw [hasOUCovarianceAssumptions_iff]
  refine ⟨fun ε hε ↦ testParams_hasSpectralMargin_Icc.1 ε ⟨hε.1.le, hε.2.le⟩, ?_, fun ε hε ↦ ?_⟩
  · rw [ouLambdaSigma_def, testAlpha_def, testBeta_def, testGamma_def, testZeta_def]
    norm_num
  · rw [testAlpha_def, testBeta_def, testGamma_def, testZeta_def]
    have hden : (ε * (-1) + (-1)) * (-1) - (1 / 10) * (-1) * ε > 0 := by linarith [hε.1]
    rw [ouLambdaSigmaEps_eq hden.ne']
    have hfrac : 0 < (2 * (-1) * (1 / 10 : ℝ) * (-1)) /
        ((ε * (-1) + (-1)) * (-1) - (1 / 10) * (-1) * ε) := div_pos (by norm_num) hden
    linarith

/-- Full `3 × 3` covariance generator block matrix `ouBSigmaBlock` is invertible (`IsUnit`) for
every `ε ∈ (0, 1)` on the benchmark parameters. -/
theorem testParams_isUnit_ouBSigmaBlock :
    ∀ ε ∈ Set.Ioo (0 : ℝ) 1,
      IsUnit (ouBSigmaBlock testAlpha testBeta testGamma testZeta ε) := fun ε hε ↦ by
  have hAss := hasOUCovarianceAssumptions_iff.mp testParams_hasOUCovarianceAssumptions
  exact (lemma_inverse_B_Sigma hε.1.ne' (hAss.1 ε hε).isUnit (hAss.2.2 ε hε)).2.2.1

/-- Effective reduced mean rate `-11 / 10` and reduced slow-variance rate `-11 / 5` on the
benchmark parameters. -/
theorem testParams_rates :
    ouReducedMeanRate testAlpha testBeta testGamma testZeta = -11 / 10 ∧
      ouLambdaSigma testAlpha testBeta testGamma testZeta = -11 / 5 := by
  rw [ouReducedMeanRate_def, ouLambdaSigma_def, testAlpha_def, testBeta_def, testGamma_def,
    testZeta_def]
  norm_num

/-- **Unconditional joint benchmark Parareal convergence.**
For the coupled inhomogeneous benchmark configuration `(testAlpha, testBeta, testGamma, testZeta,
testSigma, testT, testN, testInitMoment)`, there exists a nonempty open scale-separation regime
`(0, ε_bench) ⊆ (0, 1)` on which `0 < boundaryLayerTime (9 / 10) ε < testT / testN`, both
`ouASigma` and `ouBSigmaBlock` are invertible, and for every Parareal iteration `k` there exists
`C_k > 0` independent of `ε` simultaneously bounding the mean, inhomogeneous covariance, and joint
5D SDE moment macro errors by `C_k * ε ^ ⌈(k + 1) / 2⌉₊` and micro errors by
`C_k * ε ^ ⌊(k + 1) / 2⌋₊` uniformly over all coarse grid points `0 ≤ n ≤ testN`. -/
theorem section6_benchmark_parareal_convergence :
    let Δt := testT / (testN : ℝ)
    let m₀ := momentToMean testInitMoment
    let mx₀ := restrictClassical m₀
    let my₀ := fastProjClassical m₀
    let S₀ := momentToCov testInitMoment
    let sx₀ := restrictClassical S₀
    let sy₀ := fastProjClassical S₀
    let U₀ := ouSdeRestrict testInitMoment
    ∃ ε_bench ∈ Set.Ioo (0 : ℝ) 1,
      (∀ ε ∈ Set.Ioo 0 ε_bench,
        0 < boundaryLayerTime (9 / 10) ε ∧
        boundaryLayerTime (9 / 10) ε < Δt ∧
        IsUnit (ouASigma testAlpha testBeta testGamma testZeta ε) ∧
        IsUnit (ouBSigmaBlock testAlpha testBeta testGamma testZeta ε)) ∧
      ∀ k : ℕ, ∃ C_k : ℝ, 0 < C_k ∧
        ∀ ε ∈ Set.Ioo 0 ε_bench,
          Finset.univ.sup' Finset.univ_nonempty
              (fun i : Fin (testN + 1) ↦
                |pararealMacroError (ouMeanCoarseProp testAlpha testBeta testGamma testZeta Δt)
                  (ouMeanFineProp testAlpha testBeta testGamma testZeta ε Δt)
                  (restrictClassicalCLM 1).toLinearMap (initLift my₀)
                  matchingClassical mx₀ m₀ k i.1|) ≤
            C_k * ε ^ ⌈((k : ℝ) + 1) / 2⌉₊ ∧
          Finset.univ.sup' Finset.univ_nonempty
              (fun i : Fin (testN + 1) ↦
                ‖pararealMicroError (ouMeanCoarseProp testAlpha testBeta testGamma testZeta Δt)
                  (ouMeanFineProp testAlpha testBeta testGamma testZeta ε Δt)
                  (restrictClassicalCLM 1).toLinearMap (initLift my₀)
                  matchingClassical mx₀ m₀ k i.1‖) ≤
            C_k * ε ^ ⌊((k : ℝ) + 1) / 2⌋₊ ∧
          Finset.univ.sup' Finset.univ_nonempty
              (fun i : Fin (testN + 1) ↦
                |pararealMacroError
                  (ouCovCoarseProp testAlpha testBeta testGamma testZeta testSigma Δt)
                  (ouCovFineProp testAlpha testBeta testGamma testZeta testSigma ε Δt)
                  (restrictClassicalCLM 2).toLinearMap (initLift sy₀)
                  matchingClassical sx₀ S₀ k i.1|) ≤
            C_k * ε ^ ⌈((k : ℝ) + 1) / 2⌉₊ ∧
          Finset.univ.sup' Finset.univ_nonempty
              (fun i : Fin (testN + 1) ↦
                ‖pararealMicroError
                  (ouCovCoarseProp testAlpha testBeta testGamma testZeta testSigma Δt)
                  (ouCovFineProp testAlpha testBeta testGamma testZeta testSigma ε Δt)
                  (restrictClassicalCLM 2).toLinearMap (initLift sy₀)
                  matchingClassical sx₀ S₀ k i.1‖) ≤
            C_k * ε ^ ⌊((k : ℝ) + 1) / 2⌋₊ ∧
          Finset.univ.sup' Finset.univ_nonempty
              (fun i : Fin (testN + 1) ↦
                ‖pararealMacroError
                  (ouMomentCoarseProp testAlpha testBeta testGamma testZeta testSigma Δt)
                  (ouMomentFineProp testAlpha testBeta testGamma testZeta testSigma ε Δt)
                  ouSdeRestrict.toLinearMap (ouSdeLifting testInitMoment)
                  ouSdeMatching U₀ testInitMoment k i.1‖) ≤
            C_k * ε ^ ⌈((k : ℝ) + 1) / 2⌉₊ ∧
          Finset.univ.sup' Finset.univ_nonempty
              (fun i : Fin (testN + 1) ↦
                ‖pararealMicroError
                  (ouMomentCoarseProp testAlpha testBeta testGamma testZeta testSigma Δt)
                  (ouMomentFineProp testAlpha testBeta testGamma testZeta testSigma ε Δt)
                  ouSdeRestrict.toLinearMap (ouSdeLifting testInitMoment)
                  ouSdeMatching U₀ testInitMoment k i.1‖) ≤
            C_k * ε ^ ⌊((k : ℝ) + 1) / 2⌋₊ := by
  dsimp only
  have hμ : (0 : ℝ) < 9 / 10 := by norm_num
  have hζ : testZeta < 0 := by rw [testZeta_def]; norm_num
  have hT : 0 < testT := by rw [testT_def]; norm_num
  have hN : 0 < testN := by rw [testN_def]; decide
  have hζ_margin : (9 / 10 : ℝ) ≤ -testZeta := by rw [testZeta_def]; norm_num
  obtain ⟨ε₁, hε₁_mem, hMean⟩ :=
    lemma_ou_mean_parareal_convergence testAlpha testBeta testGamma hζ hT
  obtain ⟨ε₂, hε₂_mem, hCov⟩ :=
    lemma_convergence_mMParareal_variance hμ testParams_hasOUCovarianceAssumptions hT
  obtain ⟨ε₃, hε₃_mem, hMom⟩ :=
    theorem_ou_moment_parareal_convergence hμ testParams_hasOUCovarianceAssumptions hT
  let ε_cap : ℝ := min ε₁ (min ε₂ ε₃)
  have hεcap_pos : 0 < ε_cap := lt_min hε₁_mem.1 (lt_min hε₂_mem.1 hε₃_mem.1)
  have hεcap_lt_one : ε_cap < 1 := (min_le_left _ _).trans_lt hε₁_mem.2
  obtain ⟨ε_bench, hεb_pos, hεb_le, hεb_bl⟩ :=
    exists_interval_boundaryLayerTime_lt_div hμ hT hεcap_pos hN
  have hεb_lt_one : ε_bench < 1 := hεb_le.trans_lt hεcap_lt_one
  refine ⟨ε_bench, ⟨hεb_pos, hεb_lt_one⟩, fun ε hε ↦ ?_, fun k ↦ ?_⟩
  · have hε_Ioo : ε ∈ Set.Ioo (0 : ℝ) 1 := ⟨hε.1, hε.2.trans hεb_lt_one⟩
    obtain ⟨hbl_pos, hbl_lt⟩ := hεb_bl ε hε
    exact ⟨hbl_pos, hbl_lt,
      testParams_hasSpectralMargin_Icc.2 ε ⟨hε_Ioo.1.le, hε_Ioo.2.le⟩,
      testParams_isUnit_ouBSigmaBlock ε hε_Ioo⟩
  · set m₀ := momentToMean testInitMoment
    set S₀ := momentToCov testInitMoment
    obtain ⟨C₁, hC₁_pos, hC₁⟩ := hMean testN hN m₀ k
    obtain ⟨C₂, hC₂_pos, hC₂⟩ := hCov testN hN testSigma S₀ k
    obtain ⟨C₃, hC₃_pos, hC₃⟩ := hMom testN hN testSigma testInitMoment k
    let C_k : ℝ := max C₁ (max C₂ C₃)
    have hCk_pos : 0 < C_k := lt_of_lt_of_le hC₁_pos (le_max_left _ _)
    have hC₁_le : C₁ ≤ C_k := le_max_left _ _
    have hC₂_le : C₂ ≤ C_k := (le_max_left _ _).trans (le_max_right _ _)
    have hC₃_le : C₃ ≤ C_k := (le_max_right _ _).trans (le_max_right _ _)
    refine ⟨C_k, hCk_pos, fun ε hε ↦ ?_⟩
    have hε_cap : ε < ε_cap := hε.2.trans_le hεb_le
    have hε₁ : ε ∈ Set.Ioo 0 ε₁ := ⟨hε.1, hε_cap.trans_le (min_le_left _ _)⟩
    have hε₂ : ε ∈ Set.Ioo 0 ε₂ :=
      ⟨hε.1, hε_cap.trans_le ((min_le_right _ _).trans (min_le_left _ _))⟩
    have hε₃ : ε ∈ Set.Ioo 0 ε₃ :=
      ⟨hε.1, hε_cap.trans_le ((min_le_right _ _).trans (min_le_right _ _))⟩
    have hε_Ioo : ε ∈ Set.Ioo (0 : ℝ) 1 := ⟨hε.1, hε.2.trans hεb_lt_one⟩
    have hbl_lt : boundaryLayerTime (9 / 10) ε < testT / (testN : ℝ) := (hεb_bl ε hε).2
    have hbl_mean : boundaryLayerTime (-testZeta) ε < testT / (testN : ℝ) :=
      (boundaryLayerTime_anti_left hμ hζ_margin hε_Ioo).trans_lt hbl_lt
    obtain ⟨hb1, hb2⟩ := hC₁ ε hε₁ hbl_mean
    obtain ⟨hb3, hb4⟩ := hC₂ ε hε₂ hbl_lt
    obtain ⟨hb5, hb6⟩ := hC₃ ε hε₃ hbl_lt
    have hpow1 : 0 ≤ ε ^ ⌈((k : ℝ) + 1) / 2⌉₊ := pow_nonneg hε.1.le _
    have hpow2 : 0 ≤ ε ^ ⌊((k : ℝ) + 1) / 2⌋₊ := pow_nonneg hε.1.le _
    exact ⟨hb1.trans (mul_le_mul_of_nonneg_right hC₁_le hpow1),
      hb2.trans (mul_le_mul_of_nonneg_right hC₁_le hpow2),
      hb3.trans (mul_le_mul_of_nonneg_right hC₂_le hpow1),
      hb4.trans (mul_le_mul_of_nonneg_right hC₂_le hpow2),
      hb5.trans (mul_le_mul_of_nonneg_right hC₃_le hpow1),
      hb6.trans (mul_le_mul_of_nonneg_right hC₃_le hpow2)⟩

end NumericalBenchmarkVerification

end Papers.arxiv_2501_19210

end
