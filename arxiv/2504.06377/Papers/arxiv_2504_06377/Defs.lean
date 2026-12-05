module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yashee Sinha, Priya B. Jain, Antonio Mihara,
   Rene O. Medrano-T, Ján Mináč, Lyle E. Muller, Roberto C. Budzinski, "Geometric perspective of
   linear stability in finite networks of nonlinear oscillators", arXiv:2504.06377,
   https://arxiv.org/abs/2504.06377. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import PaperLib.Dynamics.PhaseReduction.PeriodicAverage
public import PaperLib.LinearAlgebra.Matrix.CirculantFourier
public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
public import Mathlib.Combinatorics.SimpleGraph.Circulant

import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Finite Kuramoto Oscillator Networks, $q$-States, Complex Operator Step, and $k$-Ring Graphs

Core dynamical, spectral, and graph-theoretic models of Sinha et al., *Geometric perspective of
linear stability in finite networks of nonlinear oscillators* (`arXiv:2504.06377v1`):

1. **ODE systems**: `kuramotoRHS`, `sakaguchiKuramotoRHS`, `IsKuramotoSolution`,
   `IsSakaguchiKuramotoSolution`, `IsDelayedKuramotoSolution`, and phase-shift invariance.
2. **$q$-states and rotating waves**: `qState`, `rotatingQState`, `qStateComplex`,
   `qStateFrequency`, `kuramotoRHS_qState_eq_zero`, `isKuramotoSolution_const_qState`,
   `isSakaguchiKuramotoSolution_rotatingQState`, `qStateComplex_eq_smul_circulantPosEigvec`,
   `qStateComplex_eq_smul_circulantEigvec_neg`, and `uniform_rotation_delay_eq_phaseLag`.
3. **Similarity measurement $\mathcal{S}^{(q)}$**: `kuramotoSimilarity`, bounds in $[0, 1]$,
   `kuramotoSimilarity_zero_eq_kuramotoOrderParam`, `kuramotoSimilarity_qState_self`, and
   `kuramotoSimilarity_qState_eq_zero_of_not_dvd`.
4. **Complex-valued operator framework**: `phaseModNormalize`, `kuramotoAggMatrix`,
   `kuramotoAggGen`, `cvOperatorStep`, `kuramotoAggMatrix_rowCirculant`,
   `kuramotoAggMatrix_rowCirculant_mulVec_qStateComplex`, `cvOperatorStep_qStateComplex`, and
   `hasDerivAt_inv_mul_exp_kuramotoAggMatrix`.
5. **Cyclic ring distance and $k$-ring graphs**: `ringDist`, `kRingGraph`, `kRingVec`,
   `ringDist_eq_min_abs`, `adjMatrix_kRingGraph_eq_rowCirculant`, and
   `kRingGraph_eq_top_of_half_le`.

## Main declarations

* `Papers.«arxiv-2504.06377».kuramotoRHS`, `Papers.«arxiv-2504.06377».sakaguchiKuramotoRHS`,
  `Papers.«arxiv-2504.06377».IsKuramotoSolution`,
  `Papers.«arxiv-2504.06377».IsSakaguchiKuramotoSolution`,
  `Papers.«arxiv-2504.06377».IsDelayedKuramotoSolution`.
* `Papers.«arxiv-2504.06377».qState`, `Papers.«arxiv-2504.06377».rotatingQState`,
  `Papers.«arxiv-2504.06377».qStateComplex`, `Papers.«arxiv-2504.06377».qStateFrequency`,
  `Papers.«arxiv-2504.06377».kuramotoRHS_qState_eq_zero`,
  `Papers.«arxiv-2504.06377».isSakaguchiKuramotoSolution_rotatingQState`,
  `Papers.«arxiv-2504.06377».uniform_rotation_delay_eq_phaseLag`.
* `Papers.«arxiv-2504.06377».kuramotoSimilarity`,
  `Papers.«arxiv-2504.06377».kuramotoSimilarity_qState_self`,
  `Papers.«arxiv-2504.06377».kuramotoSimilarity_qState_eq_zero_of_not_dvd`.
* `Papers.«arxiv-2504.06377».phaseModNormalize`, `Papers.«arxiv-2504.06377».kuramotoAggMatrix`,
  `Papers.«arxiv-2504.06377».kuramotoAggGen`, `Papers.«arxiv-2504.06377».cvOperatorStep`,
  `Papers.«arxiv-2504.06377».cvOperatorStep_qStateComplex`,
  `Papers.«arxiv-2504.06377».hasDerivAt_inv_mul_exp_kuramotoAggMatrix`.
* `Papers.«arxiv-2504.06377».ringDist`, `Papers.«arxiv-2504.06377».kRingGraph`,
  `Papers.«arxiv-2504.06377».kRingVec`, `Papers.«arxiv-2504.06377».ringDist_eq_min_abs`,
  `Papers.«arxiv-2504.06377».adjMatrix_kRingGraph_eq_rowCirculant`,
  `Papers.«arxiv-2504.06377».kRingGraph_eq_top_of_half_le`.

## Source correspondence

Corresponds to `arxiv.tex` (`arXiv:2504.06377v1`):
`\label{eq:main_kuramoto}`, `\label{eq:kuramoto_phase_lag}`, `\label{eq:kuramoto_delays}`
(Sections 1–2); `\label{eq:similarity}` (Section 3); `\label{eq:cv_approach}` and
`\label{sec:stability_delays_appendix}` (Section 4); $k$-ring geometry, lines 109, 149–167, 191,
211 (Section 5).

## Formalization notes

* Display `\label{eq:kuramoto_delays}` in `arXiv:2504.06377v1` writes
  $\theta_j(t) = \omega + \sum_{k=0}^{N-1} A_{jk} \sin(\theta_k(t - \tau_{jk}) - \theta_j(t))$,
  omitting the time-derivative dot on $\dot{\theta}_j(t)$ and coupling prefactor $\epsilon$
  (cf. $\epsilon = 1$ in Fig. `fig:waves_speed` and explicit $\epsilon$ in $K_{jk}$); formalized as
  an ODE with explicit `ε : ℝ` in `Papers.«arxiv-2504.06377».IsDelayedKuramotoSolution`.
* Under non-zero phase-lags $\bm{\phi}$, circulant $q$-states evolve as uniform rotating waves
  with frequency `Papers.«arxiv-2504.06377».qStateFrequency`, reducing to static equilibria when
  $\bm{\psi} = 0$ and $a_{-r} = a_r$.
-/

@[expose] public section

namespace Papers.arxiv_2504_06377

open scoped BigOperators Matrix

/-! ### Section 1: Kuramoto, Sakaguchi–Kuramoto, and Delayed Kuramoto ODE Systems -/

/-- Right-hand side of the finite $N$-oscillator Kuramoto ODE
$\dot{\theta}_j = \varepsilon \sum_{k=0}^{N-1} A_{jk} \sin(\theta_k - \theta_j)$. -/
noncomputable def kuramotoRHS (N : ℕ) (ε : ℝ) (A : Matrix (Fin N) (Fin N) ℝ)
    (θ : Fin N → ℝ) (j : Fin N) : ℝ := ε * ∑ k : Fin N, A j k * Real.sin (θ k - θ j)
theorem kuramotoRHS_def (N : ℕ) (ε : ℝ) (A : Matrix (Fin N) (Fin N) ℝ) :
    kuramotoRHS N ε A = fun θ j ↦ ε * ∑ k : Fin N, A j k * Real.sin (θ k - θ j) := rfl
@[grind =] theorem kuramotoRHS_apply (N : ℕ) (ε : ℝ) (A : Matrix (Fin N) (Fin N) ℝ)
    (θ : Fin N → ℝ) (j : Fin N) :
    kuramotoRHS N ε A θ j = ε * ∑ k : Fin N, A j k * Real.sin (θ k - θ j) := rfl

/-- Right-hand side of the finite $N$-oscillator Sakaguchi–Kuramoto ODE
$\dot{\theta}_j = \varepsilon \sum_{k=0}^{N-1} A_{jk} \sin(\theta_k - \theta_j - \phi_{jk})$. -/
noncomputable def sakaguchiKuramotoRHS (N : ℕ) (ε : ℝ) (A ϕ : Matrix (Fin N) (Fin N) ℝ)
    (θ : Fin N → ℝ) (j : Fin N) : ℝ := ε * ∑ k : Fin N, A j k * Real.sin (θ k - θ j - ϕ j k)
theorem sakaguchiKuramotoRHS_def (N : ℕ) (ε : ℝ) (A ϕ : Matrix (Fin N) (Fin N) ℝ) :
    sakaguchiKuramotoRHS N ε A ϕ =
      fun θ j ↦ ε * ∑ k : Fin N, A j k * Real.sin (θ k - θ j - ϕ j k) := rfl
@[grind =] theorem sakaguchiKuramotoRHS_apply (N : ℕ) (ε : ℝ) (A ϕ : Matrix (Fin N) (Fin N) ℝ)
    (θ : Fin N → ℝ) (j : Fin N) :
    sakaguchiKuramotoRHS N ε A ϕ θ j = ε * ∑ k : Fin N, A j k * Real.sin (θ k - θ j - ϕ j k) := rfl

/-- With zero phase-lag matrix $\phi = 0$, `sakaguchiKuramotoRHS` reduces to `kuramotoRHS`. -/
@[simp, grind =] theorem sakaguchiKuramotoRHS_zero_lag (N : ℕ) (ε : ℝ)
    (A : Matrix (Fin N) (Fin N) ℝ) : sakaguchiKuramotoRHS N ε A 0 = kuramotoRHS N ε A := by
  ext θ j; simp only [sakaguchiKuramotoRHS_apply, kuramotoRHS_apply, Matrix.zero_apply, sub_zero]
@[simp, grind =] theorem kuramotoRHS_zero_coupling (N : ℕ) (A : Matrix (Fin N) (Fin N) ℝ) :
    kuramotoRHS N 0 A = 0 := by ext θ j; simp only [kuramotoRHS_apply, zero_mul, Pi.zero_apply]
@[simp, grind =] theorem sakaguchiKuramotoRHS_zero_coupling (N : ℕ)
    (A ϕ : Matrix (Fin N) (Fin N) ℝ) : sakaguchiKuramotoRHS N 0 A ϕ = 0 := by
  ext θ j; simp only [sakaguchiKuramotoRHS_apply, zero_mul, Pi.zero_apply]
@[simp] theorem kuramotoRHS_const (N : ℕ) (ε : ℝ) (A : Matrix (Fin N) (Fin N) ℝ) (c : ℝ) :
    kuramotoRHS N ε A (fun _ ↦ c) = 0 := by
  ext j; simp only [kuramotoRHS_apply, sub_self, Real.sin_zero, mul_zero, Finset.sum_const_zero,
    Pi.zero_apply]

/-- Phase-shift invariance of `sakaguchiKuramotoRHS` under $\theta_j \mapsto \theta_j + c$. -/
@[simp] theorem sakaguchiKuramotoRHS_add_const (N : ℕ) (ε : ℝ) (A ϕ : Matrix (Fin N) (Fin N) ℝ)
    (θ : Fin N → ℝ) (c : ℝ) :
    sakaguchiKuramotoRHS N ε A ϕ (fun j ↦ θ j + c) = sakaguchiKuramotoRHS N ε A ϕ θ := by
  ext j; simp only [sakaguchiKuramotoRHS_apply, add_sub_add_right_eq_sub]
@[simp] theorem sakaguchiKuramotoRHS_const_add (N : ℕ) (ε : ℝ) (A ϕ : Matrix (Fin N) (Fin N) ℝ)
    (θ : Fin N → ℝ) (c : ℝ) :
    sakaguchiKuramotoRHS N ε A ϕ (fun j ↦ c + θ j) = sakaguchiKuramotoRHS N ε A ϕ θ := by
  simpa only [add_comm c] using sakaguchiKuramotoRHS_add_const N ε A ϕ θ c

/-- Uniform phase-shift invariance of `kuramotoRHS` under $\theta_j \mapsto \theta_j + c$. -/
@[simp] theorem kuramotoRHS_add_const (N : ℕ) (ε : ℝ) (A : Matrix (Fin N) (Fin N) ℝ)
    (θ : Fin N → ℝ) (c : ℝ) : kuramotoRHS N ε A (fun j ↦ θ j + c) = kuramotoRHS N ε A θ := by
  rw [← sakaguchiKuramotoRHS_zero_lag, sakaguchiKuramotoRHS_add_const]
@[simp] theorem kuramotoRHS_const_add (N : ℕ) (ε : ℝ) (A : Matrix (Fin N) (Fin N) ℝ)
    (θ : Fin N → ℝ) (c : ℝ) : kuramotoRHS N ε A (fun j ↦ c + θ j) = kuramotoRHS N ε A θ := by
  simpa only [add_comm c] using kuramotoRHS_add_const N ε A θ c

/-- Global classical solution predicate for the finite Kuramoto ODE. -/
def IsKuramotoSolution (N : ℕ) (ε : ℝ) (A : Matrix (Fin N) (Fin N) ℝ) (θ : ℝ → Fin N → ℝ) : Prop :=
  ∀ t : ℝ, ∀ j : Fin N, HasDerivAt (fun s ↦ θ s j) (kuramotoRHS N ε A (θ t) j) t
theorem isKuramotoSolution_def (N : ℕ) (ε : ℝ) (A : Matrix (Fin N) (Fin N) ℝ)
    (θ : ℝ → Fin N → ℝ) : IsKuramotoSolution N ε A θ =
      (∀ t : ℝ, ∀ j : Fin N, HasDerivAt (fun s ↦ θ s j) (kuramotoRHS N ε A (θ t) j) t) := rfl
@[grind =] theorem isKuramotoSolution_iff {N : ℕ} {ε : ℝ} {A : Matrix (Fin N) (Fin N) ℝ}
    {θ : ℝ → Fin N → ℝ} : IsKuramotoSolution N ε A θ ↔
      ∀ t : ℝ, ∀ j : Fin N, HasDerivAt (fun s ↦ θ s j) (kuramotoRHS N ε A (θ t) j) t := Iff.rfl

/-- Global classical solution predicate for the Sakaguchi–Kuramoto ODE with phase-lag $\phi$. -/
def IsSakaguchiKuramotoSolution (N : ℕ) (ε : ℝ) (A ϕ : Matrix (Fin N) (Fin N) ℝ)
    (θ : ℝ → Fin N → ℝ) : Prop :=
  ∀ t : ℝ, ∀ j : Fin N, HasDerivAt (fun s ↦ θ s j) (sakaguchiKuramotoRHS N ε A ϕ (θ t) j) t
theorem isSakaguchiKuramotoSolution_def (N : ℕ) (ε : ℝ) (A ϕ : Matrix (Fin N) (Fin N) ℝ)
    (θ : ℝ → Fin N → ℝ) : IsSakaguchiKuramotoSolution N ε A ϕ θ =
      (∀ t : ℝ, ∀ j : Fin N,
        HasDerivAt (fun s ↦ θ s j) (sakaguchiKuramotoRHS N ε A ϕ (θ t) j) t) := rfl
@[grind =] theorem isSakaguchiKuramotoSolution_iff {N : ℕ} {ε : ℝ}
    {A ϕ : Matrix (Fin N) (Fin N) ℝ} {θ : ℝ → Fin N → ℝ} : IsSakaguchiKuramotoSolution N ε A ϕ θ ↔
      ∀ t : ℝ, ∀ j : Fin N,
        HasDerivAt (fun s ↦ θ s j) (sakaguchiKuramotoRHS N ε A ϕ (θ t) j) t := Iff.rfl
@[simp, grind =] theorem isSakaguchiKuramotoSolution_zero_lag (N : ℕ) (ε : ℝ)
    (A : Matrix (Fin N) (Fin N) ℝ) (θ : ℝ → Fin N → ℝ) :
    IsSakaguchiKuramotoSolution N ε A 0 θ ↔ IsKuramotoSolution N ε A θ := by
  simp only [isSakaguchiKuramotoSolution_iff, isKuramotoSolution_iff,
    sakaguchiKuramotoRHS_zero_lag]

/-- Global classical solution predicate for the delayed Kuramoto system with natural frequency
$\omega$, coupling $\varepsilon$, adjacency matrix $A$, and delay matrix $\tau$. -/
def IsDelayedKuramotoSolution (N : ℕ) (ω ε : ℝ) (A τ : Matrix (Fin N) (Fin N) ℝ)
    (θ : ℝ → Fin N → ℝ) : Prop :=
  ∀ t : ℝ, ∀ j : Fin N,
    HasDerivAt (fun s ↦ θ s j) (ω + ε * ∑ k : Fin N, A j k * Real.sin (θ (t - τ j k) k - θ t j)) t
theorem isDelayedKuramotoSolution_def (N : ℕ) (ω ε : ℝ) (A τ : Matrix (Fin N) (Fin N) ℝ)
    (θ : ℝ → Fin N → ℝ) : IsDelayedKuramotoSolution N ω ε A τ θ =
      (∀ t : ℝ, ∀ j : Fin N, HasDerivAt (fun s ↦ θ s j)
        (ω + ε * ∑ k : Fin N, A j k * Real.sin (θ (t - τ j k) k - θ t j)) t) := rfl
@[grind =] theorem isDelayedKuramotoSolution_iff {N : ℕ} {ω ε : ℝ}
    {A τ : Matrix (Fin N) (Fin N) ℝ} {θ : ℝ → Fin N → ℝ} :
    IsDelayedKuramotoSolution N ω ε A τ θ ↔ ∀ t : ℝ, ∀ j : Fin N,
      HasDerivAt (fun s ↦ θ s j)
        (ω + ε * ∑ k : Fin N, A j k * Real.sin (θ (t - τ j k) k - θ t j)) t := Iff.rfl
@[simp, grind =] theorem isDelayedKuramotoSolution_zero_freq_zero_delay (N : ℕ) (ε : ℝ)
    (A : Matrix (Fin N) (Fin N) ℝ) (θ : ℝ → Fin N → ℝ) :
    IsDelayedKuramotoSolution N 0 ε A 0 θ ↔ IsKuramotoSolution N ε A θ := by
  simp only [isDelayedKuramotoSolution_iff, isKuramotoSolution_iff, kuramotoRHS_apply,
    Matrix.zero_apply, sub_zero, zero_add]

/-! ### Section 2: $q$-States and Rotating-Wave Solutions -/

/-- The $q$-twisted phase configuration ($q$-state) $\theta^{(q)}_j = 2\pi q j / N$ on $N$
oscillators for integer spatial winding number $q \in \mathbb{Z}$. -/
noncomputable def qState (N : ℕ) (q : ℤ) (j : Fin N) : ℝ :=
  2 * Real.pi * (q : ℝ) * (j : ℝ) / (N : ℝ)
theorem qState_def (N : ℕ) (q : ℤ) :
    qState N q = fun j : Fin N ↦ 2 * Real.pi * (q : ℝ) * (j : ℝ) / (N : ℝ) := rfl
@[grind =] theorem qState_apply (N : ℕ) (q : ℤ) (j : Fin N) :
    qState N q j = 2 * Real.pi * (q : ℝ) * (j : ℝ) / (N : ℝ) := rfl
@[simp, grind =] theorem qState_zero_mode (N : ℕ) : qState N 0 = 0 := by
  ext j; simp only [qState_apply, Int.cast_zero, mul_zero, zero_mul, zero_div, Pi.zero_apply]
@[simp, grind =] theorem qState_at_zero (N : ℕ) [NeZero N] (q : ℤ) : qState N q 0 = 0 := by
  simp only [qState_apply, Fin.val_zero, Nat.cast_zero, mul_zero, zero_div]
@[simp, grind =] theorem qState_neg (N : ℕ) (q : ℤ) : qState N (-q) = -qState N q := by
  ext j; simp only [qState_apply, Int.cast_neg, Pi.neg_apply]; ring
theorem qState_sub_mode (N : ℕ) (p q : ℤ) (j : Fin N) :
    qState N (p - q) j = qState N p j - qState N q j := by
  simp only [qState_apply, Int.cast_sub]; ring

/-- Uniformly rotating $q$-state trajectory $\theta_j(t) = \Omega t + \theta^{(q)}_j$ with
collective angular frequency $\Omega \in \mathbb{R}$. -/
noncomputable def rotatingQState (N : ℕ) (q : ℤ) (Ω t : ℝ) (j : Fin N) : ℝ :=
  Ω * t + qState N q j
theorem rotatingQState_def (N : ℕ) (q : ℤ) (Ω t : ℝ) :
    rotatingQState N q Ω t = fun j : Fin N ↦ Ω * t + qState N q j := rfl
@[grind =] theorem rotatingQState_apply (N : ℕ) (q : ℤ) (Ω t : ℝ) (j : Fin N) :
    rotatingQState N q Ω t j = Ω * t + qState N q j := rfl
@[simp, grind =] theorem rotatingQState_zero_time (N : ℕ) (q : ℤ) (Ω : ℝ) :
    rotatingQState N q Ω 0 = qState N q := by
  ext j; simp only [rotatingQState_apply, mul_zero, zero_add]
@[simp, grind =] theorem rotatingQState_zero_freq (N : ℕ) (q : ℤ) (t : ℝ) :
    rotatingQState N q 0 t = qState N q := by
  ext j; simp only [rotatingQState_apply, zero_mul, zero_add]

/-- Complex unit-phasor embedding $x^{(q)}_j = \exp(\mathrm{i}\,\theta^{(q)}_j)$ of `qState N q`. -/
noncomputable def qStateComplex (N : ℕ) (q : ℤ) (j : Fin N) : ℂ :=
  Complex.exp (Complex.I * (qState N q j : ℂ))
theorem qStateComplex_def (N : ℕ) (q : ℤ) :
    qStateComplex N q = fun j : Fin N ↦ Complex.exp (Complex.I * (qState N q j : ℂ)) := rfl
@[grind =] theorem qStateComplex_apply (N : ℕ) (q : ℤ) (j : Fin N) :
    qStateComplex N q j = Complex.exp (Complex.I * (qState N q j : ℂ)) := rfl
@[simp, grind =] theorem norm_qStateComplex (N : ℕ) (q : ℤ) (j : Fin N) :
    ‖qStateComplex N q j‖ = 1 := by
  rw [qStateComplex_apply, mul_comm, Complex.norm_exp_ofReal_mul_I]
@[simp] theorem qStateComplex_ne_zero (N : ℕ) (q : ℤ) (j : Fin N) :
    qStateComplex N q j ≠ 0 := Complex.exp_ne_zero _
@[simp, grind =] theorem qStateComplex_zero_mode (N : ℕ) (j : Fin N) :
    qStateComplex N 0 j = 1 := by
  simp only [qStateComplex_apply, qState_zero_mode, Pi.zero_apply, Complex.ofReal_zero, mul_zero,
    Complex.exp_zero]

/-- Collective angular frequency
$\Omega_q = \varepsilon \sum_{r=0}^{N-1} a_r \sin(2\pi q r / N - \psi_r)$ of the $q$-state on a
row-circulant Sakaguchi–Kuramoto network with coupling generator `a` and phase-lag generator `ψ`. -/
noncomputable def qStateFrequency (N : ℕ) (ε : ℝ) (a ψ : Fin N → ℝ) (q : ℤ) : ℝ :=
  ε * ∑ r : Fin N, a r * Real.sin (2 * Real.pi * (q : ℝ) * (r : ℝ) / (N : ℝ) - ψ r)
theorem qStateFrequency_def (N : ℕ) (ε : ℝ) (a ψ : Fin N → ℝ) (q : ℤ) :
    qStateFrequency N ε a ψ q =
      ε * ∑ r : Fin N, a r * Real.sin (2 * Real.pi * (q : ℝ) * (r : ℝ) / (N : ℝ) - ψ r) := rfl
theorem qStateFrequency_eq_sum_qState (N : ℕ) (ε : ℝ) (a ψ : Fin N → ℝ) (q : ℤ) :
    qStateFrequency N ε a ψ q = ε * ∑ r : Fin N, a r * Real.sin (qState N q r - ψ r) := rfl

private lemma fin_sub_val_cast_real {N : ℕ} (k j : Fin N) :
    ∃ m : ℤ, (((k - j : Fin N) : ℕ) : ℝ) = (k : ℝ) - (j : ℝ) + (m : ℝ) * (N : ℝ) := by
  have : NeZero N := ⟨(Fin.pos j).ne'⟩
  by_cases hjk : j ≤ k
  · refine ⟨0, ?_⟩
    rw [Fin.sub_val_of_le hjk, Nat.cast_sub hjk, Int.cast_zero, zero_mul, add_zero]
  · push Not at hjk
    refine ⟨1, ?_⟩
    have hjk_val : (j - k : Fin N).val = j.val - k.val := Fin.sub_val_of_le hjk.le
    have hval : (k - j : Fin N).val = N - (j.val - k.val) := by
      rw [show (k - j : Fin N) = -(j - k) from (neg_sub j k).symm, Fin.val_neg' (j - k), hjk_val,
        Nat.mod_eq_of_lt (by omega)]
    have hle1 : k.val ≤ j.val := hjk.le
    have hle2 : j.val - k.val ≤ N := by omega
    rw [hval, Nat.cast_sub hle2, Nat.cast_sub hle1, Int.cast_one, one_mul]; ring

/-- Modular phase-difference identity for `Real.sin` on `qState`:
$\sin(\theta^{(q)}_k - \theta^{(q)}_j - \varphi) = \sin(\theta^{(q)}_{k-j} - \varphi)$. -/
theorem sin_qState_sub {N : ℕ} (q : ℤ) (k j : Fin N) (φ : ℝ) :
    Real.sin (qState N q k - qState N q j - φ) = Real.sin (qState N q (k - j) - φ) := by
  have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Fin.pos j).ne'
  obtain ⟨m, hm⟩ := fin_sub_val_cast_real k j
  have hdiff : qState N q (k - j) - φ =
      (qState N q k - qState N q j - φ) + ((m * q : ℤ) : ℝ) * (2 * Real.pi) := by
    simp only [qState_apply, hm, Int.cast_mul]; field_simp [hNne]; ring
  rw [hdiff, Real.sin_add_int_mul_two_pi]

/-- Modular phase-difference identity for `Real.cos` on `qState`:
$\cos(\theta^{(q)}_k - \theta^{(q)}_j - \varphi) = \cos(\theta^{(q)}_{k-j} - \varphi)$. -/
theorem cos_qState_sub {N : ℕ} (q : ℤ) (k j : Fin N) (φ : ℝ) :
    Real.cos (qState N q k - qState N q j - φ) = Real.cos (qState N q (k - j) - φ) := by
  have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Fin.pos j).ne'
  obtain ⟨m, hm⟩ := fin_sub_val_cast_real k j
  have hdiff : qState N q (k - j) - φ =
      (qState N q k - qState N q j - φ) + ((m * q : ℤ) : ℝ) * (2 * Real.pi) := by
    simp only [qState_apply, hm, Int.cast_mul]; field_simp [hNne]; ring
  rw [hdiff, Real.cos_add_int_mul_two_pi]

/-- On any row-circulant Sakaguchi–Kuramoto network, evaluating `sakaguchiKuramotoRHS` at
`qState N q` produces the spatially uniform frequency `qStateFrequency N ε a ψ q`. -/
theorem sakaguchiKuramotoRHS_rowCirculant_qState {N : ℕ} (ε : ℝ) (a ψ : Fin N → ℝ)
    (q : ℤ) (j : Fin N) :
    sakaguchiKuramotoRHS N ε (Matrix.rowCirculant a) (Matrix.rowCirculant ψ) (qState N q) j =
      qStateFrequency N ε a ψ q := by
  have : NeZero N := ⟨(Fin.pos j).ne'⟩
  rw [sakaguchiKuramotoRHS_apply, qStateFrequency_eq_sum_qState]
  congr 1
  have hcongr : ∑ k : Fin N, Matrix.rowCirculant a j k *
        Real.sin (qState N q k - qState N q j - Matrix.rowCirculant ψ j k) =
      ∑ k : Fin N, a (k - j) * Real.sin (qState N q (k - j) - ψ (k - j)) :=
    Finset.sum_congr rfl fun k _ ↦ by
      rw [Matrix.rowCirculant_apply, Matrix.rowCirculant_apply, sin_qState_sub]
  rw [hcongr]
  exact Fintype.sum_equiv (Equiv.subRight j) _ _ fun _ ↦ rfl

private lemma sin_qState_neg {N : ℕ} (q : ℤ) (r : Fin N) :
    Real.sin (qState N q (-r)) = -Real.sin (qState N q r) := by
  have : NeZero N := ⟨(Fin.pos r).ne'⟩
  have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  by_cases hr : r = 0
  · subst hr; simp only [neg_zero, qState_at_zero, Real.sin_zero, neg_zero]
  · have hr0 : (r : ℕ) ≠ 0 := fun h0 ↦ hr (Fin.ext h0)
    have hcast : (((-r : Fin N) : ℕ) : ℝ) = (N : ℝ) - (r : ℝ) := by
      rw [Fin.val_neg' r, Nat.mod_eq_of_lt (by omega), Nat.cast_sub r.isLt.le]
    have hshift : qState N q (-r) = -qState N q r + (q : ℝ) * (2 * Real.pi) := by
      simp only [qState_apply, hcast]; field_simp [hNne]; ring
    rw [hshift, Real.sin_add_int_mul_two_pi, Real.sin_neg]

/-- When `ψ = 0` and `a` is even-symmetric (`∀ r, a (-r) = a r`), `qStateFrequency N ε a 0 q = 0`
for every $q \in \mathbb{Z}$. -/
theorem qStateFrequency_zero_of_symm {N : ℕ} (ε : ℝ) {a : Fin N → ℝ}
    (hsymm : ∀ r : Fin N, a (-r) = a r) (q : ℤ) :
    qStateFrequency N ε a 0 q = 0 := by
  by_cases hN : N = 0
  · subst hN; simp only [qStateFrequency_def, Finset.univ_eq_empty, Finset.sum_empty, mul_zero]
  · have : NeZero N := ⟨hN⟩
    rw [qStateFrequency_eq_sum_qState]
    suffices hsum : (∑ r : Fin N, a r * Real.sin (qState N q r - (0 : Fin N → ℝ) r)) = 0 by
      rw [hsum, mul_zero]
    simp only [Pi.zero_apply, sub_zero]
    have hneg : (∑ r : Fin N, a r * Real.sin (qState N q r)) =
        -(∑ r : Fin N, a r * Real.sin (qState N q r)) := by
      calc
        ∑ r : Fin N, a r * Real.sin (qState N q r)
          = ∑ r : Fin N, a (-r) * Real.sin (qState N q (-r)) :=
            (Fintype.sum_equiv (Equiv.neg (Fin N)) _ _ fun _ ↦ rfl).symm
        _ = ∑ r : Fin N, -(a r * Real.sin (qState N q r)) :=
            Finset.sum_congr rfl fun r _ ↦ by rw [hsymm r, sin_qState_neg, mul_neg]
        _ = -(∑ r : Fin N, a r * Real.sin (qState N q r)) := by simp only [Finset.sum_neg_distrib]
    linarith

/-- Every $q$-state is an equilibrium of `kuramotoRHS` on a row-circulant network with
even-symmetric generator `a` (`∀ r, a (-r) = a r`). -/
theorem kuramotoRHS_qState_eq_zero {N : ℕ} (ε : ℝ) {a : Fin N → ℝ}
    (hsymm : ∀ r : Fin N, a (-r) = a r) (q : ℤ) :
    kuramotoRHS N ε (Matrix.rowCirculant a) (qState N q) = 0 := by
  ext j
  have h0 : Matrix.rowCirculant (0 : Fin N → ℝ) = 0 := by
    ext u v; simp only [Matrix.rowCirculant_apply, Pi.zero_apply, Matrix.zero_apply]
  rw [← sakaguchiKuramotoRHS_zero_lag, ← h0, sakaguchiKuramotoRHS_rowCirculant_qState,
    qStateFrequency_zero_of_symm ε hsymm q, Pi.zero_apply]

/-- For an even-symmetric circulant generator `a`, the stationary trajectory `fun _ ↦ qState N q`
is a global classical solution of the Kuramoto ODE `IsKuramotoSolution`. -/
theorem isKuramotoSolution_const_qState {N : ℕ} (ε : ℝ) {a : Fin N → ℝ}
    (hsymm : ∀ r : Fin N, a (-r) = a r) (q : ℤ) :
    IsKuramotoSolution N ε (Matrix.rowCirculant a) (fun _ ↦ qState N q) := by
  intro t j
  rw [kuramotoRHS_qState_eq_zero ε hsymm q, Pi.zero_apply]
  exact hasDerivAt_const t (qState N q j)

/-- On any row-circulant Sakaguchi–Kuramoto network with coupling generator `a` and phase-lag
generator `ψ`, `rotatingQState N q (qStateFrequency N ε a ψ q)` is an exact global solution
(`IsSakaguchiKuramotoSolution`). -/
theorem isSakaguchiKuramotoSolution_rotatingQState {N : ℕ} (ε : ℝ) (a ψ : Fin N → ℝ) (q : ℤ) :
    IsSakaguchiKuramotoSolution N ε (Matrix.rowCirculant a) (Matrix.rowCirculant ψ)
      (rotatingQState N q (qStateFrequency N ε a ψ q)) := by
  intro t j
  rw [rotatingQState_def, sakaguchiKuramotoRHS_const_add,
    sakaguchiKuramotoRHS_rowCirculant_qState]
  have hd : HasDerivAt (fun s : ℝ ↦ qStateFrequency N ε a ψ q * s + qState N q j)
      (qStateFrequency N ε a ψ q * 1) t :=
    ((hasDerivAt_id' t).const_mul (qStateFrequency N ε a ψ q)).add_const (qState N q j)
  simpa only [mul_one, rotatingQState_apply] using hd

/-- For $N \neq 0$ and $q \in \mathrm{Fin}\,N$, the complex $q$-state phasor vector equals
$\sqrt{N}$ times `Matrix.CirculantFourier.circulantPosEigvec N q`. -/
theorem qStateComplex_eq_smul_circulantPosEigvec {N : ℕ} [NeZero N] (q : Fin N) :
    qStateComplex N q = (Real.sqrt N : ℂ) • Matrix.CirculantFourier.circulantPosEigvec N q := by
  have hsqrt : (Real.sqrt N : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (NeZero.pos N))).ne'
  ext j
  rw [qStateComplex_apply, qState_apply, Pi.smul_apply, smul_eq_mul,
    Matrix.CirculantFourier.circulantPosEigvec_apply, Matrix.posDFTMatrix_apply, ← mul_assoc,
    mul_inv_cancel₀ hsqrt, one_mul]
  congr 1; push_cast; ring

private lemma circulantPosEigvec_eq_circulantEigvec_neg {N : ℕ} [NeZero N] (q : Fin N) :
    Matrix.CirculantFourier.circulantPosEigvec N q =
      Matrix.CirculantFourier.circulantEigvec N (-q) := by
  have hNne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  ext j
  rw [Matrix.CirculantFourier.circulantPosEigvec_apply,
    Matrix.CirculantFourier.circulantEigvec_apply, Matrix.posDFTMatrix_apply,
    Matrix.dftMatrix_apply]
  congr 1
  by_cases hq : q = 0
  · subst hq; simp only [neg_zero, Fin.val_zero, Nat.cast_zero, mul_zero, zero_div]
  · have hq0 : (q : ℕ) ≠ 0 := fun h0 ↦ hq (Fin.ext h0)
    have hcast : (((-q : Fin N) : ℕ) : ℂ) = (N : ℂ) - (q : ℂ) := by
      rw [Fin.val_neg' q, Nat.mod_eq_of_lt (by omega), Nat.cast_sub q.isLt.le]
    have hsub : -2 * Real.pi * Complex.I * (j : ℂ) * ((N : ℂ) - (q : ℂ)) / (N : ℂ) =
        2 * Real.pi * Complex.I * (j : ℂ) * (q : ℂ) / (N : ℂ) -
          (j : ℂ) * (2 * Real.pi * Complex.I) := by field_simp [hNne]; ring
    rw [hcast, hsub, Complex.exp_sub, Complex.exp_nat_mul_two_pi_mul_I, div_one]

/-- For $N \neq 0$ and $q \in \mathrm{Fin}\,N$, the complex $q$-state phasor vector equals
$\sqrt{N}$ times the negated-mode DFT eigenvector
`Matrix.CirculantFourier.circulantEigvec N (-q)`. -/
theorem qStateComplex_eq_smul_circulantEigvec_neg {N : ℕ} [NeZero N] (q : Fin N) :
    qStateComplex N q = (Real.sqrt N : ℂ) • Matrix.CirculantFourier.circulantEigvec N (-q) := by
  rw [qStateComplex_eq_smul_circulantPosEigvec, circulantPosEigvec_eq_circulantEigvec_neg]

/-- On any steady uniformly rotating wave $\theta_k(s) = \omega s + c_k$, the delayed Kuramoto
coupling with delay matrix $\tau$ equals the Sakaguchi–Kuramoto coupling with effective phase-lag
matrix $\omega \cdot \tau$. -/
theorem uniform_rotation_delay_eq_phaseLag {N : ℕ} (ω ε : ℝ) (A τ : Matrix (Fin N) (Fin N) ℝ)
    {θ : ℝ → Fin N → ℝ} {c : Fin N → ℝ} (hθ : ∀ s : ℝ, ∀ k : Fin N, θ s k = ω * s + c k)
    (t : ℝ) (j : Fin N) :
    ω + ε * ∑ k : Fin N, A j k * Real.sin (θ (t - τ j k) k - θ t j) =
      ω + sakaguchiKuramotoRHS N ε A (ω • τ) c j := by
  rw [sakaguchiKuramotoRHS_apply]
  congr 2
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [hθ (t - τ j k) k, hθ t j, Matrix.smul_apply, smul_eq_mul]
  congr 2; ring

/-! ### Section 3: Similarity Measurement $\mathcal{S}^{(q)}$ -/

/-- Similarity measurement $\mathcal{S}^{(q)}(\theta)$ between phase configuration $\theta$ and
`qState N q`, defined via `Dynamics.kuramotoOrderParam` on $\theta - \theta^{(q)}$. -/
noncomputable def kuramotoSimilarity (N : ℕ) (q : ℤ) (θ : Fin N → ℝ) : ℝ :=
  Dynamics.kuramotoOrderParam N (fun j ↦ θ j - qState N q j)
theorem kuramotoSimilarity_def (N : ℕ) (q : ℤ) (θ : Fin N → ℝ) :
    kuramotoSimilarity N q θ =
      Dynamics.kuramotoOrderParam N (fun j ↦ θ j - qState N q j) := rfl
@[simp, grind =] theorem kuramotoSimilarity_empty (q : ℤ) (θ : Fin 0 → ℝ) :
    kuramotoSimilarity 0 q θ = 0 := by
  rw [kuramotoSimilarity_def, Dynamics.kuramotoOrderParam_zero]

/-- The similarity measurement $\mathcal{S}^{(q)}(\theta)$ is nonnegative. -/
theorem kuramotoSimilarity_nonneg (N : ℕ) (q : ℤ) (θ : Fin N → ℝ) :
    0 ≤ kuramotoSimilarity N q θ := Dynamics.kuramotoOrderParam_nonneg N _

/-- The similarity measurement $\mathcal{S}^{(q)}(\theta)$ is bounded above by $1$. -/
theorem kuramotoSimilarity_le_one (N : ℕ) (q : ℤ) (θ : Fin N → ℝ) :
    kuramotoSimilarity N q θ ≤ 1 := Dynamics.kuramotoOrderParam_le_one N _

/-- Uniform phase translations $\theta_j \mapsto \theta_j + c$ preserve
`kuramotoSimilarity N q`. -/
@[simp] theorem kuramotoSimilarity_add_const (N : ℕ) (q : ℤ) (θ : Fin N → ℝ) (c : ℝ) :
    kuramotoSimilarity N q (fun j ↦ θ j + c) = kuramotoSimilarity N q θ := by
  rw [kuramotoSimilarity_def, kuramotoSimilarity_def]
  have hshift : (fun j : Fin N ↦ θ j + c - qState N q j) =
      fun j : Fin N ↦ (θ j - qState N q j) + c := by ext j; ring
  rw [hshift, Dynamics.kuramotoOrderParam_add_const]

@[simp] theorem kuramotoSimilarity_const_add (N : ℕ) (q : ℤ) (θ : Fin N → ℝ) (c : ℝ) :
    kuramotoSimilarity N q (fun j ↦ c + θ j) = kuramotoSimilarity N q θ := by
  simpa only [add_comm c] using kuramotoSimilarity_add_const N q θ c
@[simp, grind =] theorem kuramotoSimilarity_rotatingQState (N : ℕ) (p q : ℤ) (Ω t : ℝ) :
    kuramotoSimilarity N q (rotatingQState N p Ω t) = kuramotoSimilarity N q (qState N p) := by
  rw [rotatingQState_def, kuramotoSimilarity_const_add]

/-- At $q = 0$, `kuramotoSimilarity N 0` coincides with `Dynamics.kuramotoOrderParam N`. -/
@[simp, grind =] theorem kuramotoSimilarity_zero_eq_kuramotoOrderParam (N : ℕ) (θ : Fin N → ℝ) :
    kuramotoSimilarity N 0 θ = Dynamics.kuramotoOrderParam N θ := by
  rw [kuramotoSimilarity_def]; simp only [qState_zero_mode, Pi.zero_apply, sub_zero]

/-- Every $q$-state on $N \neq 0$ oscillators has unit self-similarity
$\mathcal{S}^{(q)}(\theta^{(q)}) = 1$. -/
@[simp, grind =] theorem kuramotoSimilarity_qState_self (N : ℕ) [NeZero N] (q : ℤ) :
    kuramotoSimilarity N q (qState N q) = 1 := by
  rw [kuramotoSimilarity_def]; simp only [sub_self]
  exact Dynamics.kuramotoOrderParam_const (NeZero.pos N) 0

private lemma sum_exp_two_pi_I_int_eq_zero_of_not_dvd {N : ℕ} [NeZero N] {m : ℤ}
    (hndvd : ¬ (N : ℤ) ∣ m) :
    ∑ j : Fin N, Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (j : ℂ) / (N : ℂ)) = 0 := by
  have hNne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  set z : ℂ := Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) / (N : ℂ))
  have hz_pow (r : ℕ) :
      Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (r : ℂ) / (N : ℂ)) = z ^ r := by
    rw [← Complex.exp_nat_mul]; congr 1; ring
  have hz_ne_one : z ≠ 1 := fun hz1 ↦ by
    obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp hz1
    have h2piI : (2 * Real.pi * Complex.I : ℂ) ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
        Complex.I_ne_zero
    have hmk : (m : ℂ) / (N : ℂ) = (k : ℂ) := mul_left_cancel₀ h2piI <| by linear_combination hk
    have hm_eq : (m : ℂ) = (N : ℂ) * (k : ℂ) := by rw [← hmk]; field_simp [hNne]
    exact hndvd ⟨k, by exact_mod_cast hm_eq⟩
  have hzN : z ^ N = 1 := by
    rw [← hz_pow N, show 2 * Real.pi * Complex.I * (m : ℂ) * (N : ℂ) / (N : ℂ) =
      (m : ℂ) * (2 * Real.pi * Complex.I) by field_simp [hNne]]
    exact Complex.exp_int_mul_two_pi_mul_I m
  rw [show (∑ j : Fin N, Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (j : ℂ) / (N : ℂ))) =
      ∑ r ∈ Finset.range N, z ^ r by
    rw [← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun j _ ↦ hz_pow j.val,
    geom_sum_eq hz_ne_one, hzN, sub_self, zero_div]

/-- Distinct $q$-states whose winding numbers $p, q \in \mathbb{Z}$ are not congruent modulo $N$
are mutually orthogonal under `kuramotoSimilarity`: $\mathcal{S}^{(q)}(\theta^{(p)}) = 0$. -/
theorem kuramotoSimilarity_qState_eq_zero_of_not_dvd {N : ℕ} [NeZero N] {p q : ℤ}
    (hndvd : ¬ (N : ℤ) ∣ (p - q)) :
    kuramotoSimilarity N q (qState N p) = 0 := by
  rw [kuramotoSimilarity_def, Dynamics.kuramotoOrderParam_def, Dynamics.kuramotoMeanField_def]
  have hsum : (∑ j : Fin N,
        Complex.exp (Complex.I * ((qState N p j - qState N q j : ℝ) : ℂ))) =
      ∑ j : Fin N,
        Complex.exp (2 * Real.pi * Complex.I * ((p - q : ℤ) : ℂ) * (j : ℂ) / (N : ℂ)) :=
    Finset.sum_congr rfl fun j _ ↦ by
      rw [← qState_sub_mode, qState_apply]; congr 1; push_cast; ring
  rw [hsum, sum_exp_two_pi_I_int_eq_zero_of_not_dvd hndvd, mul_zero, norm_zero]

/-! ### Section 4: Complex-Valued Operator Framework -/

/-- Elementwise unit-modulus normalization operator $\Lambda : \mathbb{C}^N \to \mathbb{C}^N$
mapping each nonzero entry $x_j$ to $x_j / \|x_j\|$ (and $0$ to $0$). -/
noncomputable def phaseModNormalize (N : ℕ) (x : Fin N → ℂ) (j : Fin N) : ℂ :=
  if x j = 0 then 0 else x j / (‖x j‖ : ℂ)
theorem phaseModNormalize_def (N : ℕ) (x : Fin N → ℂ) :
    phaseModNormalize N x = fun j : Fin N ↦ if x j = 0 then 0 else x j / (‖x j‖ : ℂ) := rfl
@[grind =] theorem phaseModNormalize_apply (N : ℕ) (x : Fin N → ℂ) (j : Fin N) :
    phaseModNormalize N x j = if x j = 0 then 0 else x j / (‖x j‖ : ℂ) := rfl
@[simp, grind =] theorem phaseModNormalize_zero (N : ℕ) : phaseModNormalize N 0 = 0 := by
  ext j; simp only [phaseModNormalize_apply, Pi.zero_apply, ↓reduceIte]

/-- Every nonzero coordinate is mapped by `phaseModNormalize` to a complex number of unit norm. -/
theorem norm_phaseModNormalize {N : ℕ} {x : Fin N → ℂ} {j : Fin N} (hx : x j ≠ 0) :
    ‖phaseModNormalize N x j‖ = 1 := by
  simp only [phaseModNormalize_apply, hx, ↓reduceIte, norm_div, Complex.norm_real,
    Real.norm_of_nonneg (norm_nonneg _), div_self (norm_ne_zero_iff.mpr hx)]

/-- Any vector of unit-modulus complex phasors is fixed by `phaseModNormalize`. -/
theorem phaseModNormalize_of_unit {N : ℕ} {x : Fin N → ℂ} (hunit : ∀ j : Fin N, ‖x j‖ = 1) :
    phaseModNormalize N x = x := by
  ext j
  have hxj : x j ≠ 0 := fun h0 ↦ by simpa [h0] using hunit j
  simp only [phaseModNormalize_apply, hxj, ↓reduceIte, hunit j, Complex.ofReal_one, div_one]

/-- Scaling a unit-modulus vector $x$ by $\exp(z)$ and applying `phaseModNormalize` cancels the
radial factor $\exp(\mathrm{Re}\,z)$ and retains $\exp(\mathrm{i}\,\mathrm{Im}\,z)$. -/
theorem phaseModNormalize_exp_smul {N : ℕ} (z : ℂ) {x : Fin N → ℂ}
    (hunit : ∀ j : Fin N, ‖x j‖ = 1) :
    phaseModNormalize N (Complex.exp z • x) = Complex.exp (Complex.I * (z.im : ℂ)) • x := by
  ext j
  have hxj : x j ≠ 0 := fun h0 ↦ by simpa [h0] using hunit j
  have hyj : Complex.exp z * x j ≠ 0 := mul_ne_zero (Complex.exp_ne_zero z) hxj
  simp only [phaseModNormalize_apply, Pi.smul_apply, smul_eq_mul, hyj, ↓reduceIte, norm_mul,
    Complex.norm_exp, hunit j, mul_one, Complex.ofReal_exp]
  rw [mul_div_right_comm, ← Complex.exp_sub]
  congr 2
  calc
    z - (z.re : ℂ) = ((z.re : ℂ) + (z.im : ℂ) * Complex.I) - (z.re : ℂ) := by
      nth_rw 1 [← Complex.re_add_im z]
    _ = Complex.I * (z.im : ℂ) := by ring

/-- The complex aggregated coupling matrix $\bm{K} \in \mathbb{C}^{N \times N}$ with entries
$K_{jk} = \varepsilon \exp(-\mathrm{i}\,\phi_{jk}) A_{jk}$ combining connectivity $A$ and
phase-lag $\phi$. -/
noncomputable def kuramotoAggMatrix (N : ℕ) (ε : ℝ) (A ϕ : Matrix (Fin N) (Fin N) ℝ) :
    Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun j k ↦ (ε : ℂ) * Complex.exp (-Complex.I * (ϕ j k : ℂ)) * (A j k : ℂ)
theorem kuramotoAggMatrix_def (N : ℕ) (ε : ℝ) (A ϕ : Matrix (Fin N) (Fin N) ℝ) :
    kuramotoAggMatrix N ε A ϕ =
      Matrix.of fun j k ↦ (ε : ℂ) * Complex.exp (-Complex.I * (ϕ j k : ℂ)) * (A j k : ℂ) := rfl
@[simp, grind =] theorem kuramotoAggMatrix_apply (N : ℕ) (ε : ℝ) (A ϕ : Matrix (Fin N) (Fin N) ℝ)
    (j k : Fin N) :
    kuramotoAggMatrix N ε A ϕ j k =
      (ε : ℂ) * Complex.exp (-Complex.I * (ϕ j k : ℂ)) * (A j k : ℂ) := rfl
@[simp, grind =] theorem kuramotoAggMatrix_zero_lag (N : ℕ) (ε : ℝ)
    (A : Matrix (Fin N) (Fin N) ℝ) :
    kuramotoAggMatrix N ε A 0 = (ε : ℂ) • A.map Complex.ofReal := by
  ext j k
  simp only [kuramotoAggMatrix_apply, Matrix.zero_apply, Complex.ofReal_zero, mul_zero,
    Complex.exp_zero, mul_one, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]

/-- Generating vector $h_r = \varepsilon \exp(-\mathrm{i}\,\psi_r) a_r$ of the row-circulant
aggregated coupling matrix `kuramotoAggMatrix`. -/
noncomputable def kuramotoAggGen (N : ℕ) (ε : ℝ) (a ψ : Fin N → ℝ) (r : Fin N) : ℂ :=
  (ε : ℂ) * Complex.exp (-Complex.I * (ψ r : ℂ)) * (a r : ℂ)
theorem kuramotoAggGen_def (N : ℕ) (ε : ℝ) (a ψ : Fin N → ℝ) :
    kuramotoAggGen N ε a ψ =
      fun r : Fin N ↦ (ε : ℂ) * Complex.exp (-Complex.I * (ψ r : ℂ)) * (a r : ℂ) := rfl
@[grind =] theorem kuramotoAggGen_apply (N : ℕ) (ε : ℝ) (a ψ : Fin N → ℝ) (r : Fin N) :
    kuramotoAggGen N ε a ψ r =
      (ε : ℂ) * Complex.exp (-Complex.I * (ψ r : ℂ)) * (a r : ℂ) := rfl
@[simp, grind =] theorem kuramotoAggGen_zero_lag (N : ℕ) (ε : ℝ) (a : Fin N → ℝ) :
    kuramotoAggGen N ε a 0 = fun r ↦ (ε : ℂ) * (a r : ℂ) := by
  ext r
  simp only [kuramotoAggGen_apply, Pi.zero_apply, Complex.ofReal_zero, mul_zero,
    Complex.exp_zero, mul_one]

/-- One-step complex-valued operator update $\bm{x} \mapsto \Lambda[\exp(\varsigma \bm{K}) \bm{x}]$
with step size $\varsigma \in \mathbb{R}$ and matrix $\bm{K} \in \mathbb{C}^{N \times N}$. -/
noncomputable def cvOperatorStep (N : ℕ) (ς : ℝ) (K : Matrix (Fin N) (Fin N) ℂ)
    (x : Fin N → ℂ) : Fin N → ℂ :=
  phaseModNormalize N (NormedSpace.exp ((ς : ℂ) • K) *ᵥ x)
theorem cvOperatorStep_def (N : ℕ) (ς : ℝ) (K : Matrix (Fin N) (Fin N) ℂ) (x : Fin N → ℂ) :
    cvOperatorStep N ς K x = phaseModNormalize N (NormedSpace.exp ((ς : ℂ) • K) *ᵥ x) := rfl
@[grind =] theorem cvOperatorStep_apply (N : ℕ) (ς : ℝ) (K : Matrix (Fin N) (Fin N) ℂ)
    (x : Fin N → ℂ) (j : Fin N) :
    cvOperatorStep N ς K x j =
      phaseModNormalize N (NormedSpace.exp ((ς : ℂ) • K) *ᵥ x) j := rfl
@[simp, grind =] theorem cvOperatorStep_zero_step (N : ℕ) (K : Matrix (Fin N) (Fin N) ℂ)
    (x : Fin N → ℂ) :
    cvOperatorStep N 0 K x = phaseModNormalize N x := by
  rw [cvOperatorStep_def, Complex.ofReal_zero, zero_smul, NormedSpace.exp_zero, Matrix.one_mulVec]

/-- When both $A = \mathrm{rowCirculant}(a)$ and $\phi = \mathrm{rowCirculant}(\psi)$ are
row-circulant, `kuramotoAggMatrix` equals `Matrix.rowCirculant (kuramotoAggGen N ε a ψ)`. -/
theorem kuramotoAggMatrix_rowCirculant {N : ℕ} (ε : ℝ) (a ψ : Fin N → ℝ) :
    kuramotoAggMatrix N ε (Matrix.rowCirculant a) (Matrix.rowCirculant ψ) =
      Matrix.rowCirculant (kuramotoAggGen N ε a ψ) := by
  ext j k; simp only [kuramotoAggMatrix_apply, Matrix.rowCirculant_apply, kuramotoAggGen_apply]

private lemma kuramotoAggGen_mul_exp_ofReal {N : ℕ} (ε : ℝ) (a ψ : Fin N → ℝ)
    (r : Fin N) (α : ℝ) :
    kuramotoAggGen N ε a ψ r * Complex.exp ((α : ℂ) * Complex.I) =
      ((ε * a r : ℝ) : ℂ) * Complex.exp (((α - ψ r : ℝ) : ℂ) * Complex.I) := by
  rw [kuramotoAggGen_apply]
  calc
    (ε : ℂ) * Complex.exp (-Complex.I * (ψ r : ℂ)) * (a r : ℂ) * Complex.exp ((α : ℂ) * Complex.I)
      = ((ε : ℂ) * (a r : ℂ)) *
          (Complex.exp (-Complex.I * (ψ r : ℂ)) * Complex.exp ((α : ℂ) * Complex.I)) := by ring
    _ = ((ε * a r : ℝ) : ℂ) * Complex.exp (((α - ψ r : ℝ) : ℂ) * Complex.I) := by
        rw [← Complex.exp_add]; push_cast; congr 2; ring

/-- The imaginary part of the $q$-th positive-phase DFT eigenvalue of `kuramotoAggGen N ε a ψ`
equals `qStateFrequency N ε a ψ q`. -/
theorem im_circulantPosEigval_kuramotoAggGen {N : ℕ} (ε : ℝ) (a ψ : Fin N → ℝ) (q : Fin N) :
    (Matrix.CirculantFourier.circulantPosEigval (kuramotoAggGen N ε a ψ) q).im =
      qStateFrequency N ε a ψ q := by
  rw [Matrix.CirculantFourier.circulantPosEigval_apply, qStateFrequency_def, Complex.im_sum,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have harg : 2 * Real.pi * Complex.I * (q : ℂ) * (r : ℂ) / (N : ℂ) =
      ((2 * Real.pi * (q : ℝ) * (r : ℝ) / (N : ℝ) : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [harg, kuramotoAggGen_mul_exp_ofReal, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im,
    mul_assoc]
  simp only [Int.cast_natCast]

/-- Real part of the $j$-th DFT eigenvalue of `kuramotoAggGen N ε a ψ` as an explicit cosine sum
incorporating phase-lags or delays. -/
theorem re_circulantEigval_kuramotoAggGen {N : ℕ} (ε : ℝ) (a ψ : Fin N → ℝ) (j : Fin N) :
    (Matrix.CirculantFourier.circulantEigval (kuramotoAggGen N ε a ψ) j).re =
      ∑ k : Fin N, ε * a k * Real.cos (-2 * Real.pi * (j : ℝ) * (k : ℝ) / (N : ℝ) - ψ k) := by
  rw [Matrix.CirculantFourier.circulantEigval_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have harg : -2 * Real.pi * Complex.I * (j : ℂ) * (k : ℂ) / (N : ℂ) =
      ((-2 * Real.pi * (j : ℝ) * (k : ℝ) / (N : ℝ) : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [harg, kuramotoAggGen_mul_exp_ofReal, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]

/-- **Eigenvector identity for `qStateComplex`** on row-circulant Sakaguchi–Kuramoto networks:
for $N \neq 0$ and $q \in \mathrm{Fin}\,N$, `qStateComplex N q` is an eigenvector of
`kuramotoAggMatrix N ε (rowCirculant a) (rowCirculant ψ)` with eigenvalue
`Matrix.CirculantFourier.circulantPosEigval (kuramotoAggGen N ε a ψ) q` (whose imaginary part equals
`qStateFrequency N ε a ψ q` by `im_circulantPosEigval_kuramotoAggGen`). -/
theorem kuramotoAggMatrix_rowCirculant_mulVec_qStateComplex {N : ℕ} [NeZero N] (ε : ℝ)
    (a ψ : Fin N → ℝ) (q : Fin N) :
    kuramotoAggMatrix N ε (Matrix.rowCirculant a) (Matrix.rowCirculant ψ) *ᵥ qStateComplex N q =
      Matrix.CirculantFourier.circulantPosEigval (kuramotoAggGen N ε a ψ) q •
        qStateComplex N q := by
  rw [kuramotoAggMatrix_rowCirculant, qStateComplex_eq_smul_circulantPosEigvec,
    Matrix.mulVec_smul, Matrix.CirculantFourier.rowCirculant_mulVec_circulantPosEigvec, smul_comm]

/-- **Exact $q$-state trajectory agreement for `cvOperatorStep`**: for every
$\varsigma \in \mathbb{R}$ and $q \in \mathrm{Fin}\,N$ ($N \neq 0$), applying `cvOperatorStep` at
step $\varsigma$ to `qStateComplex N q` yields the exact complex phasor of `rotatingQState` at time
$\varsigma$ with frequency `qStateFrequency N ε a ψ q`. -/
theorem cvOperatorStep_qStateComplex {N : ℕ} [NeZero N] (ς ε : ℝ) (a ψ : Fin N → ℝ) (q : Fin N) :
    cvOperatorStep N ς
      (kuramotoAggMatrix N ε (Matrix.rowCirculant a) (Matrix.rowCirculant ψ))
      (qStateComplex N q) =
      fun j ↦ Complex.exp
        (Complex.I * (rotatingQState N q (qStateFrequency N ε a ψ q) ς j : ℂ)) := by
  rw [cvOperatorStep_def, kuramotoAggMatrix_rowCirculant]
  have hexp :
      NormedSpace.exp ((ς : ℂ) • Matrix.rowCirculant (kuramotoAggGen N ε a ψ)) *ᵥ
        qStateComplex N q =
        Complex.exp ((ς : ℂ) *
            Matrix.CirculantFourier.circulantPosEigval (kuramotoAggGen N ε a ψ) q) •
          qStateComplex N q := by
    rw [qStateComplex_eq_smul_circulantEigvec_neg, Matrix.mulVec_smul,
      Matrix.CirculantFourier.exp_smul_rowCirculant_mulVec_circulantEigvec,
      ← Matrix.CirculantFourier.circulantPosEigval_eq_circulantEigval_neg, smul_comm]
  rw [hexp, phaseModNormalize_exp_smul _ (norm_qStateComplex N q)]
  have him : ((ς : ℂ) * Matrix.CirculantFourier.circulantPosEigval (kuramotoAggGen N ε a ψ) q).im =
      qStateFrequency N ε a ψ q * ς := by
    rw [Complex.im_ofReal_mul, im_circulantPosEigval_kuramotoAggGen, mul_comm]
  ext j
  rw [Pi.smul_apply, smul_eq_mul, him, qStateComplex_apply, ← Complex.exp_add,
    rotatingQState_apply]
  congr 1; push_cast; ring

/-- When $\psi = 0$ and `a` is even-symmetric, every `qStateComplex N q` is an exact fixed point
of `cvOperatorStep` for every step size $\varsigma \in \mathbb{R}$. -/
theorem cvOperatorStep_qStateComplex_of_symm {N : ℕ} [NeZero N] (ς ε : ℝ) {a : Fin N → ℝ}
    (hsymm : ∀ r : Fin N, a (-r) = a r) (q : Fin N) :
    cvOperatorStep N ς (kuramotoAggMatrix N ε (Matrix.rowCirculant a) 0) (qStateComplex N q) =
      qStateComplex N q := by
  have h0 : Matrix.rowCirculant (0 : Fin N → ℝ) = 0 := by
    ext u v; simp only [Matrix.rowCirculant_apply, Pi.zero_apply, Matrix.zero_apply]
  rw [← h0, cvOperatorStep_qStateComplex, qStateFrequency_zero_of_symm ε hsymm q]
  ext j; rw [rotatingQState_zero_freq, qStateComplex_apply]

private lemma exp_matrix_mulVec_eq_clm {N : ℕ} (M : Matrix (Fin N) (Fin N) ℂ) (x : Fin N → ℂ) :
    NormedSpace.exp M *ᵥ x =
      (NormedSpace.exp (LinearMap.toContinuousLinearMap M.mulVecLin)) x := by
  let φ : Matrix (Fin N) (Fin N) ℂ ≃ₐ[ℂ] ((Fin N → ℂ) →L[ℂ] (Fin N → ℂ)) :=
    Matrix.toLinAlgEquiv'.trans (Module.End.toContinuousLinearMap (Fin N → ℂ))
  have hcont_symm : Continuous φ.symm := φ.symm.toLinearMap.continuous_of_finiteDimensional
  have hsum_clm :
      HasSum (fun n : ℕ ↦ (Nat.factorial n : ℂ)⁻¹ • (φ M) ^ n) (NormedSpace.exp (φ M)) :=
    NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) (φ M)
  have hsum_mat :
      HasSum (fun n : ℕ ↦ (Nat.factorial n : ℂ)⁻¹ • M ^ n)
        (φ.symm (NormedSpace.exp (φ M))) := by
    have hcomp := hsum_clm.map φ.symm.toLinearMap.toAddMonoidHom hcont_symm
    refine hcomp.congr_fun fun n ↦ ?_
    change (Nat.factorial n : ℂ)⁻¹ • M ^ n = φ.symm ((Nat.factorial n : ℂ)⁻¹ • (φ M) ^ n)
    rw [map_smul, map_pow, AlgEquiv.symm_apply_apply]
  have hexp_eq : NormedSpace.exp M = φ.symm (NormedSpace.exp (φ M)) := by
    rw [congrFun (NormedSpace.exp_eq_tsum (𝕂 := ℂ)) M, hsum_mat.tsum_eq]
  have hφ_exp : φ (NormedSpace.exp M) = NormedSpace.exp (φ M) := by
    rw [hexp_eq, AlgEquiv.apply_symm_apply]
  exact congrArg (fun L : (Fin N → ℂ) →L[ℂ] (Fin N → ℂ) ↦ L x) hφ_exp

/-- General $\varsigma = 0$ matrix-exponential derivative lemma: for any
$K \in \mathbb{C}^{N \times N}$ and $x \in \mathbb{C}^N$,
$\varsigma \mapsto x_j^{-1} (\exp(\varsigma K) x)_j$ has derivative $x_j^{-1} (K x)_j$ at $0$. -/
theorem hasDerivAt_inv_mul_exp_mulVec_zero {N : ℕ} (K : Matrix (Fin N) (Fin N) ℂ)
    (x : Fin N → ℂ) (j : Fin N) :
    HasDerivAt (fun ς : ℝ ↦ (x j)⁻¹ * (NormedSpace.exp ((ς : ℂ) • K) *ᵥ x) j)
      ((x j)⁻¹ * (K *ᵥ x) j) 0 := by
  let L : (Fin N → ℂ) →L[ℂ] (Fin N → ℂ) := LinearMap.toContinuousLinearMap K.mulVecLin
  have hfun : (fun ς : ℝ ↦ (NormedSpace.exp ((ς : ℂ) • K) *ᵥ x) j) =
      fun ς : ℝ ↦ ((NormedSpace.exp (ς • L)) x) j := by
    ext ς
    rw [exp_matrix_mulVec_eq_clm]
    have hsmul : LinearMap.toContinuousLinearMap (((ς : ℂ) • K).mulVecLin) = ς • L := by
      ext v i
      change (((ς : ℂ) • K) *ᵥ v) i = (ς • (K *ᵥ v)) i
      rw [Matrix.smul_mulVec, Complex.coe_smul]
    rw [hsmul]
  let evalAt : ((Fin N → ℂ) →L[ℂ] (Fin N → ℂ)) →L[ℝ] ℂ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℂ) j).comp
      ((ContinuousLinearMap.apply ℂ (Fin N → ℂ) x).restrictScalars ℝ)
  have hexp_deriv : HasDerivAt (fun ς : ℝ ↦ NormedSpace.exp (ς • L)) L 0 := by
    simpa only [zero_smul, NormedSpace.exp_zero, one_mul] using
      hasDerivAt_exp_smul_const L (0 : ℝ)
  have hcoord : HasDerivAt (fun ς : ℝ ↦ (NormedSpace.exp ((ς : ℂ) • K) *ᵥ x) j)
      ((K *ᵥ x) j) 0 := by
    rw [hfun]
    exact evalAt.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hexp_deriv
  simpa only [mul_comm _ (x j)⁻¹] using hcoord.const_mul (x j)⁻¹

/-- **Infinitesimal ($\varsigma = 0$) operator-to-ODE derivative equivalence**: for any phase
configuration $\theta : \mathrm{Fin}\,N \to \mathbb{R}$, coupling matrix $A$, phase-lag matrix
$\phi$, and unit-phasor state $x_k = \exp(\mathrm{i}\,\theta_k)$, the map
$\varsigma \mapsto x_j^{-1} (\exp(\varsigma \bm{K}) x)_j$ has derivative
$d = x_j^{-1} (\bm{K} x)_j$ at $\varsigma = 0$ whose imaginary part equals
`sakaguchiKuramotoRHS N ε A ϕ θ j`. -/
theorem hasDerivAt_inv_mul_exp_kuramotoAggMatrix {N : ℕ} (ε : ℝ)
    (A ϕ : Matrix (Fin N) (Fin N) ℝ) (θ : Fin N → ℝ) {x : Fin N → ℂ}
    (hx : ∀ k : Fin N, x k = Complex.exp (Complex.I * (θ k : ℂ))) (j : Fin N) :
    HasDerivAt
      (fun ς : ℝ ↦ (x j)⁻¹ * (NormedSpace.exp ((ς : ℂ) • kuramotoAggMatrix N ε A ϕ) *ᵥ x) j)
      ((x j)⁻¹ * (kuramotoAggMatrix N ε A ϕ *ᵥ x) j) 0 ∧
    ((x j)⁻¹ * (kuramotoAggMatrix N ε A ϕ *ᵥ x) j).im =
      sakaguchiKuramotoRHS N ε A ϕ θ j := by
  refine ⟨hasDerivAt_inv_mul_exp_mulVec_zero (kuramotoAggMatrix N ε A ϕ) x j, ?_⟩
  rw [Matrix.mulVec, dotProduct, Finset.mul_sum, Complex.im_sum, sakaguchiKuramotoRHS_apply,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [hx j, hx k, kuramotoAggMatrix_apply, ← Complex.exp_neg]
  have hprod : Complex.exp (-(Complex.I * (θ j : ℂ))) *
        ((ε : ℂ) * Complex.exp (-Complex.I * (ϕ j k : ℂ)) * (A j k : ℂ) *
          Complex.exp (Complex.I * (θ k : ℂ))) =
      ((ε * A j k : ℝ) : ℂ) * Complex.exp (((θ k - θ j - ϕ j k : ℝ) : ℂ) * Complex.I) := by
    calc
      Complex.exp (-(Complex.I * (θ j : ℂ))) *
          ((ε : ℂ) * Complex.exp (-Complex.I * (ϕ j k : ℂ)) * (A j k : ℂ) *
            Complex.exp (Complex.I * (θ k : ℂ)))
        = ((ε : ℂ) * (A j k : ℂ)) * (Complex.exp (-(Complex.I * (θ j : ℂ))) *
            Complex.exp (-Complex.I * (ϕ j k : ℂ)) * Complex.exp (Complex.I * (θ k : ℂ))) := by
          ring
      _ = ((ε * A j k : ℝ) : ℂ) * Complex.exp (((θ k - θ j - ϕ j k : ℝ) : ℂ) * Complex.I) := by
          rw [← Complex.exp_add, ← Complex.exp_add]; push_cast; congr 2; ring
  rw [hprod, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im, mul_assoc]

/-- Direct real-derivative form of `hasDerivAt_inv_mul_exp_kuramotoAggMatrix`: the imaginary part
of $\varsigma \mapsto x_j^{-1} (\exp(\varsigma \bm{K}) x)_j$ has derivative
`sakaguchiKuramotoRHS N ε A ϕ θ j` at $\varsigma = 0$. -/
theorem hasDerivAt_im_inv_mul_exp_kuramotoAggMatrix {N : ℕ} (ε : ℝ)
    (A ϕ : Matrix (Fin N) (Fin N) ℝ) (θ : Fin N → ℝ) {x : Fin N → ℂ}
    (hx : ∀ k : Fin N, x k = Complex.exp (Complex.I * (θ k : ℂ))) (j : Fin N) :
    HasDerivAt
      (fun ς : ℝ ↦
        ((x j)⁻¹ * (NormedSpace.exp ((ς : ℂ) • kuramotoAggMatrix N ε A ϕ) *ᵥ x) j).im)
      (sakaguchiKuramotoRHS N ε A ϕ θ j) 0 := by
  obtain ⟨hd, him⟩ := hasDerivAt_inv_mul_exp_kuramotoAggMatrix ε A ϕ θ hx j
  rw [← him]
  exact Complex.imCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hd

/-! ### Section 5: Cyclic Ring Distance and $k$-Ring Graph -/

/-- Shortest edge distance $d_{jk} = \min((j - k) \bmod N, (k - j) \bmod N)$ on `Fin N`. -/
def ringDist (N : ℕ) (j k : Fin N) : ℕ := min ((j - k : Fin N).val) ((k - j : Fin N).val)
theorem ringDist_def (N : ℕ) (j k : Fin N) :
    ringDist N j k = min ((j - k : Fin N).val) ((k - j : Fin N).val) := rfl

/-- Symmetry of cyclic ring distance: $d_{jk} = d_{kj}$. -/
theorem ringDist_comm (N : ℕ) (j k : Fin N) : ringDist N j k = ringDist N k j := Nat.min_comm _ _

/-- Zero self-distance on the cyclic ring: $d_{jj} = 0$. -/
@[simp, grind =] theorem ringDist_self (N : ℕ) (j : Fin N) : ringDist N j j = 0 := by
  have : NeZero N := ⟨(Fin.pos j).ne'⟩
  simp only [ringDist_def, sub_self, Fin.val_zero, min_self]

/-- Identity of indiscernibles for `ringDist`: $d_{jk} = 0$ if and only if $j = k$. -/
@[simp, grind =] theorem ringDist_eq_zero_iff {N : ℕ} {j k : Fin N} :
    ringDist N j k = 0 ↔ j = k := by
  have : NeZero N := ⟨(Fin.pos j).ne'⟩
  rw [ringDist_def, Nat.min_eq_zero_iff, Fin.val_eq_zero_iff, Fin.val_eq_zero_iff,
    sub_eq_zero, sub_eq_zero, eq_comm (a := k), or_self_iff]

theorem one_le_ringDist_iff {N : ℕ} {j k : Fin N} :
    1 ≤ ringDist N j k ↔ j ≠ k := by rw [Nat.one_le_iff_ne_zero, ne_eq, ringDist_eq_zero_iff]
@[simp, grind =] theorem ringDist_zero_neg (N : ℕ) [NeZero N] (r : Fin N) :
    ringDist N 0 (-r) = ringDist N 0 r := by
  simp only [ringDist_def, zero_sub, sub_zero, neg_neg, Nat.min_comm]
theorem ringDist_eq_zero_sub (N : ℕ) [NeZero N] (j k : Fin N) :
    ringDist N j k = ringDist N 0 (k - j) := by
  simp only [ringDist_def, zero_sub, sub_zero, neg_sub]

/-- Translation invariance of `ringDist` on `Fin N`: $d_{j+d,\,k+d} = d_{jk}$. -/
@[simp, grind =] theorem ringDist_translate (N : ℕ) (j k d : Fin N) :
    ringDist N (j + d) (k + d) = ringDist N j k := by
  have : NeZero N := ⟨(Fin.pos j).ne'⟩
  simp only [ringDist_def, add_sub_add_right_eq_sub]

/-- Diameter bound on the $N$-node cycle: $2\,d_{jk} \le N$ for all $j, k \in \mathrm{Fin}\,N$. -/
theorem two_mul_ringDist_le (N : ℕ) (j k : Fin N) : 2 * ringDist N j k ≤ N := by
  have : NeZero N := ⟨(Fin.pos j).ne'⟩
  rw [ringDist_def]
  by_cases hjk : j = k
  · subst hjk; simp only [sub_self, Fin.val_zero, min_self, mul_zero, zero_le]
  · have hval0 : (j - k : Fin N).val ≠ 0 := fun h0 ↦ sub_ne_zero.mpr hjk (Fin.ext h0)
    have hsum : (j - k : Fin N).val + (k - j : Fin N).val = N := by
      rw [show (k - j : Fin N) = -(j - k) from (neg_sub j k).symm, Fin.val_neg' (j - k),
        Nat.mod_eq_of_lt (by omega)]
      have hlt := (j - k).isLt; omega
    have hle1 := Nat.min_le_left ((j - k : Fin N).val) ((k - j : Fin N).val)
    have hle2 := Nat.min_le_right ((j - k : Fin N).val) ((k - j : Fin N).val)
    omega

private lemma ringDist_eq_min_abs_of_le {N : ℕ} {j k : Fin N} (hle : k ≤ j) :
    ringDist N j k =
      min (Int.natAbs ((j : ℤ) - (k : ℤ))) (N - Int.natAbs ((j : ℤ) - (k : ℤ))) := by
  have : NeZero N := ⟨(Fin.pos j).ne'⟩
  by_cases heq : j = k
  · subst heq
    simp only [ringDist_self, sub_self, Int.natAbs_zero, tsub_zero, Nat.zero_min]
  · have hgt : k.val < j.val := lt_of_le_of_ne hle fun h ↦ heq (Fin.ext h.symm)
    have hj := j.isLt
    have habs : Int.natAbs ((j : ℤ) - (k : ℤ)) = j.val - k.val := by omega
    have hjk : (j - k : Fin N).val = j.val - k.val := Fin.sub_val_of_le hle
    have hkj : (k - j : Fin N).val = N - (j.val - k.val) := by
      rw [show (k - j : Fin N) = -(j - k) from (neg_sub j k).symm, Fin.val_neg' (j - k), hjk,
        Nat.mod_eq_of_lt (by omega)]
    rw [ringDist_def, habs, hjk, hkj]

/-- Equivalence between modular `ringDist` and the integer absolute-difference formula
$d_{jk} = \min(|j - k|, N - |j - k|)$. -/
theorem ringDist_eq_min_abs (N : ℕ) (j k : Fin N) :
    ringDist N j k =
      min (Int.natAbs ((j : ℤ) - (k : ℤ))) (N - Int.natAbs ((j : ℤ) - (k : ℤ))) := by
  rcases le_total k j with hle | hle
  · exact ringDist_eq_min_abs_of_le hle
  · rw [ringDist_comm, ringDist_eq_min_abs_of_le hle, ← Int.natAbs_neg]
    simp only [neg_sub]

/-- The $k$-ring graph on `Fin N` ($N \neq 0$), defined as `SimpleGraph.circulantGraph` with jump
set $\{r \in \mathrm{Fin}\,N \mid 1 \le d_{0r} \le k\}$. -/
def kRingGraph (N k : ℕ) [NeZero N] : SimpleGraph (Fin N) :=
  SimpleGraph.circulantGraph {r : Fin N | 1 ≤ ringDist N 0 r ∧ ringDist N 0 r ≤ k}
theorem kRingGraph_def (N k : ℕ) [NeZero N] :
    kRingGraph N k =
      SimpleGraph.circulantGraph {r : Fin N | 1 ≤ ringDist N 0 r ∧ ringDist N 0 r ≤ k} := rfl

/-- Generating vector $a^{(k)}_r \in \{0, 1\} \subset \mathbb{R}$ of the row-circulant adjacency
matrix of `kRingGraph N k`. -/
def kRingVec (N k : ℕ) [NeZero N] (r : Fin N) : ℝ :=
  if 1 ≤ ringDist N 0 r ∧ ringDist N 0 r ≤ k then 1 else 0
theorem kRingVec_def (N k : ℕ) [NeZero N] :
    kRingVec N k = fun r : Fin N ↦ if 1 ≤ ringDist N 0 r ∧ ringDist N 0 r ≤ k then 1 else 0 := rfl
@[grind =] theorem kRingVec_apply (N k : ℕ) [NeZero N] (r : Fin N) :
    kRingVec N k r = if 1 ≤ ringDist N 0 r ∧ ringDist N 0 r ≤ k then 1 else 0 := rfl

/-- Cyclic even symmetry $a^{(k)}_{-r} = a^{(k)}_r$ of the $k$-ring generating vector `kRingVec`. -/
theorem kRingVec_symm (N k : ℕ) [NeZero N] (r : Fin N) :
    kRingVec N k (-r) = kRingVec N k r := by simp only [kRingVec_apply, ringDist_zero_neg]

/-- Two vertices $u, v \in \mathrm{Fin}\,N$ are adjacent in `kRingGraph N k` if and only if
$1 \le d_{uv} \le k$. -/
@[simp, grind =] theorem kRingGraph_adj_iff {N k : ℕ} [NeZero N] {u v : Fin N} :
    (kRingGraph N k).Adj u v ↔ 1 ≤ ringDist N u v ∧ ringDist N u v ≤ k := by
  rw [kRingGraph_def, SimpleGraph.circulantGraph_adj]
  simp only [Set.mem_ofPred, ← ringDist_eq_zero_sub, ringDist_comm N v u, or_self,
    ← one_le_ringDist_iff]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.1, h⟩⟩

/-- Computable decidability of adjacency in `kRingGraph N k`. -/
instance instDecidableRelKRingGraphAdj (N k : ℕ) [NeZero N] :
    DecidableRel (kRingGraph N k).Adj :=
  fun u v ↦ decidable_of_iff (1 ≤ ringDist N u v ∧ ringDist N u v ≤ k) kRingGraph_adj_iff.symm

@[simp, grind =] theorem kRingGraph_zero (N : ℕ) [NeZero N] : kRingGraph N 0 = ⊥ := by
  ext u v; simp only [kRingGraph_adj_iff, SimpleGraph.bot_adj, iff_false]; omega

/-- The real adjacency matrix of `kRingGraph N k` equals the row-circulant matrix generated by
`kRingVec N k`. -/
theorem adjMatrix_kRingGraph_eq_rowCirculant (N k : ℕ) [NeZero N] :
    (kRingGraph N k).adjMatrix ℝ = Matrix.rowCirculant (kRingVec N k) := by
  ext i j
  simp only [SimpleGraph.adjMatrix_apply, kRingGraph_adj_iff, Matrix.rowCirculant_apply,
    kRingVec_apply, ← ringDist_eq_zero_sub]

/-- When $k \ge \lfloor N / 2 \rfloor$, the $k$-ring graph `kRingGraph N k` is the complete simple
graph $\top$ (all-to-all coupling without self-loops). -/
theorem kRingGraph_eq_top_of_half_le {N k : ℕ} [NeZero N] (hk : N / 2 ≤ k) :
    kRingGraph N k = ⊤ := by
  ext u v
  rw [kRingGraph_adj_iff, SimpleGraph.top_adj, one_le_ringDist_iff]
  have hdiam := two_mul_ringDist_le N u v
  exact ⟨fun h ↦ h.1, fun hne ↦ ⟨hne, by omega⟩⟩

end Papers.arxiv_2504_06377
