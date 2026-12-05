module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Avneet Kaur, Ruikun Zhou, Jun Liu, Kirsten
   Morris, "Stability of Jordan Recurrent Neural Network Estimator", arXiv:2502.04551,
   https://arxiv.org/abs/2502.04551. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_04551.LinearJRNStability
import Mathlib.Algebra.Order.Star.Real

/-!
# Nonlinear Neural SOS-Quadratic ISS-Lyapunov Functions, SMT Verification, and Errata Witnesses

This module formalizes the nonlinear counterexample-guided ISS-Lyapunov synthesis framework from
Section 3 ("Nonlinear systems", Eqs. (17)–(19)) and the down-pendulum comparison function
parameters from Section 5 of Kaur, Zhou, Liu, and Morris (`arXiv:2502.04551`), together with
compiled counterexample proofs for the source discrepancies recorded in
`README.md#formalization-notes`:

1. **One-hidden-layer zero-bias square-activation Lyapunov candidate (Eq. (17))**:
   `neuralQuadLyapunov`, origin vanishing `neuralQuadLyapunov_zero`, non-negativity
   `neuralQuadLyapunov_nonneg`, and continuity `continuous_neuralQuadLyapunov`.
2. **SMT falsification constraint, region gluing, and penalty loss (Eqs. (18)–(19))**:
   `issFalsificationFormula`, `issLyapunov_on_of_not_exists_falsification`,
   `isISSLyapunov_of_not_exists_falsification_univ`, `issRegionGlue`, `issLyapunovPenaltyLoss`,
   `issLyapunovPenaltyLoss_nonneg`, and `issLyapunovPenaltyLoss_eq_zero_iff`.
3. **Down-pendulum comparison function witness (Section 5)**:
   `downPendulumClassKInf_witness`.
4. **Source discrepancy counterexamples**:
   `erratum_stein_typo_counterexample`, `erratum_linear_gamma_sq_counterexample`, and
   `erratum_instantaneous_iss_counterexample`.

## Main declarations

- `neuralQuadLyapunov`, `neuralQuadLyapunov_zero`, `neuralQuadLyapunov_nonneg`,
  `continuous_neuralQuadLyapunov`.
- `issFalsificationFormula`, `issLyapunov_on_of_not_exists_falsification`,
  `isISSLyapunov_of_not_exists_falsification_univ`, `issRegionGlue`.
- `issLyapunovPenaltyLoss`, `issLyapunovPenaltyLoss_nonneg`, `issLyapunovPenaltyLoss_eq_zero_iff`.
- `downPendulumClassKInf_witness`.
- `erratum_stein_typo_counterexample`, `erratum_linear_gamma_sq_counterexample`,
  `erratum_instantaneous_iss_counterexample`.

## Source correspondence

In `root.tex` (`arXiv:2502.04551`):
- Section 3, "Nonlinear systems" (lines 243–276):
  - Eq. (17) (line 252): `neuralQuadLyapunov`, `neuralQuadLyapunov_zero`,
    `neuralQuadLyapunov_nonneg`, `continuous_neuralQuadLyapunov`.
  - Eq. (18) (`\label{SMT}`, lines 257–266): `issFalsificationFormula`,
    `issLyapunov_on_of_not_exists_falsification`,
    `isISSLyapunov_of_not_exists_falsification_univ`, `issRegionGlue`.
  - Eq. (19) (`\label{eqn:cost}`, lines 269–275): `issLyapunovPenaltyLoss`,
    `issLyapunovPenaltyLoss_nonneg`, `issLyapunovPenaltyLoss_eq_zero_iff`.
- Section 5, Down Pendulum parameters (lines 451–452): `downPendulumClassKInf_witness`.

## Formalization Notes

1. Eq. (16) (line 238) writes $\mathcal{A}^T P \mathcal{A} - \mathcal{A} + Q = 0$ instead of
   $\mathcal{A}^T P \mathcal{A} - P + Q = 0$; `erratum_stein_typo_counterexample` shows that with
   Schur-stable $\mathcal{A} = \frac{1}{2} I_1$ and $Q = I_1 \succ 0$, the printed equation forces
   $P = -2 I_1 \not\succ 0$.
2. Line 240 writes $|\mathcal{B}^T P \mathcal{B}|^2$ instead of $\|\mathcal{B}^T P \mathcal{B}\|$;
   `erratum_linear_gamma_sq_counterexample` shows that for $\mathcal{A} = 0$, $P = Q = I_1$,
   $\mathcal{B} = \frac{1}{2} I_1$, $e = 0$, $x = 1$,
   $V(\mathcal{A} e + \mathcal{B} x) - V(e) = \frac{1}{4} > \frac{1}{16}$.
3. Eq. (18) (lines 259–261) writes $V(x)$ instead of $V(e)$ in the falsification inequalities
   (whereas Eq. (19) correctly writes $V_\theta(e_i)$), and joins the ball bounds with $\vee$
   rather than $\wedge$; `issFalsificationFormula` formalizes the repaired formula on a region
   $\mathcal{R}$.
4. Line 195 writes $\|e^{(t)}(\eta, x)\| \le \beta_2(\|\eta\|, t) + \gamma(\|x^{(t)}\|)$ with
   $\|x^{(t)}\|$ in place of $\sup_{0 \le s < t} \|x^{(s)}\|$;
   `erratum_instantaneous_iss_counterexample` exhibits a 1D ISS system violating the instantaneous
   bound at $t = 1$.
-/

@[expose] public section

open Filter Dynamics Matrix
open scoped Topology

namespace Papers.arxiv_2502_04551

/-! ### 1. Neural SOS-quadratic ISS-Lyapunov function (Eq. (17)) -/

section NeuralLyapunov

variable {n h : ℕ}

/-- One-hidden-layer zero-bias neural network Lyapunov candidate
$V(e; W_1, W_2) = \sigma(W_2 \sigma(W_1 e))$ with quadratic activation $\sigma(z) = z^2$
(Eq. (17)). -/
def neuralQuadLyapunov (W₁ : Matrix (Fin h) (Fin n) ℝ) (W₂ : Fin h → ℝ)
    (e : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (∑ j : Fin h, W₂ j * ((W₁ *ᵥ e.ofLp) j) ^ 2) ^ 2

/-- Definitional characterization of `neuralQuadLyapunov`. -/
theorem neuralQuadLyapunov_def (W₁ : Matrix (Fin h) (Fin n) ℝ) (W₂ : Fin h → ℝ) :
    neuralQuadLyapunov W₁ W₂ =
      fun e ↦ (∑ j : Fin h, W₂ j * ((W₁ *ᵥ e.ofLp) j) ^ 2) ^ 2 := rfl

/-- `neuralQuadLyapunov` vanishes at the origin: $V(0; \theta) = 0$. -/
@[simp]
lemma neuralQuadLyapunov_zero (W₁ : Matrix (Fin h) (Fin n) ℝ) (W₂ : Fin h → ℝ) :
    neuralQuadLyapunov W₁ W₂ 0 = 0 := by
  simp [neuralQuadLyapunov]

/-- `neuralQuadLyapunov` is globally non-negative: $0 \le V(e; \theta)$. -/
theorem neuralQuadLyapunov_nonneg (W₁ : Matrix (Fin h) (Fin n) ℝ) (W₂ : Fin h → ℝ)
    (e : EuclideanSpace ℝ (Fin n)) :
    0 ≤ neuralQuadLyapunov W₁ W₂ e :=
  sq_nonneg _

/-- `neuralQuadLyapunov` is continuous on `EuclideanSpace ℝ (Fin n)`. -/
theorem continuous_neuralQuadLyapunov (W₁ : Matrix (Fin h) (Fin n) ℝ) (W₂ : Fin h → ℝ) :
    Continuous (neuralQuadLyapunov W₁ W₂) := by
  have h1 : Continuous (fun e : EuclideanSpace ℝ (Fin n) ↦ e.ofLp) :=
    (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).toContinuousLinearEquiv.continuous
  have h2 : Continuous (fun v : Fin n → ℝ ↦ W₁ *ᵥ v) :=
    W₁.mulVecLin.toContinuousLinearMap.continuous
  have hsum : Continuous (fun e : EuclideanSpace ℝ (Fin n) ↦
      ∑ j : Fin h, W₂ j * ((W₁ *ᵥ e.ofLp) j) ^ 2) := by
    refine Finset.induction_on Finset.univ continuous_const fun a s _ ih ↦ ?_
    simp only [Finset.sum_insert ‹a ∉ s›]
    exact (continuous_const.mul (((continuous_apply a).comp h2).comp h1 |>.pow 2)).add ih
  exact hsum.pow 2

end NeuralLyapunov

/-! ### 2. SMT falsification certificate, region gluing, and penalty loss (Eqs. (18)–(19)) -/

section VerificationAndLoss

variable {n : ℕ}

/-- Repaired first-order falsification predicate (Eq. (18)) asserting that a
state-error pair $(e, x)$ violates at least one ISS-Lyapunov inequality:
$V(e) < \alpha_1(\|e\|)$, $\alpha_2(\|e\|) < V(e)$, or
$V(g(e, x)) - V(e) > -\alpha_3(\|e\|) + \gamma(\|x\|)$. -/
def issFalsificationFormula
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (V : EuclideanSpace ℝ (Fin n) → ℝ) (α₁ α₂ α₃ γ : ℝ → ℝ)
    (p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) : Prop :=
  V p.1 < α₁ ‖p.1‖ ∨ α₂ ‖p.1‖ < V p.1 ∨ γ ‖p.2‖ - α₃ ‖p.1‖ < V (g p.1 p.2) - V p.1

/-- **SMT Unsatisfiability Certificate Theorem**: if `issFalsificationFormula` is unsatisfiable on
a region $\mathcal{R} \subseteq \mathbb{R}^n \times \mathbb{R}^n$, then $V$ satisfies both
ISS-Lyapunov inequalities (Eqs. (9) and (10)) at every $(e, x) \in \mathcal{R}$. -/
theorem issLyapunov_on_of_not_exists_falsification
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {V : EuclideanSpace ℝ (Fin n) → ℝ} {α₁ α₂ α₃ γ : ℝ → ℝ}
    {ℛ : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))}
    (hunsat : ¬ ∃ p ∈ ℛ, issFalsificationFormula g V α₁ α₂ α₃ γ p) :
    ∀ p ∈ ℛ,
      α₁ ‖p.1‖ ≤ V p.1 ∧ V p.1 ≤ α₂ ‖p.1‖ ∧
        V (g p.1 p.2) - V p.1 ≤ -α₃ ‖p.1‖ + γ ‖p.2‖ := by
  intro p hp
  have hnot : ¬ issFalsificationFormula g V α₁ α₂ α₃ γ p := fun hf ↦ hunsat ⟨p, hp, hf⟩
  simp only [issFalsificationFormula, not_or, not_lt] at hnot
  exact ⟨hnot.1, hnot.2.1, by linarith [hnot.2.2]⟩

/-- When `issFalsificationFormula` is globally unsatisfiable and `V` is continuous with valid
comparison functions $\alpha_1, \alpha_2, \alpha_3 \in \mathcal{K}_\infty$ and
$\gamma \in \mathcal{K}$, `V` is a global ISS-Lyapunov function (`IsISSLyapunov g V`). -/
theorem isISSLyapunov_of_not_exists_falsification_univ
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {V : EuclideanSpace ℝ (Fin n) → ℝ} {α₁ α₂ α₃ γ : ℝ → ℝ}
    (hV : Continuous V)
    (hα₁ : IsClassKInf α₁) (hα₂ : IsClassKInf α₂) (hα₃ : IsClassKInf α₃) (hγ : IsClassK γ)
    (hunsat : ¬ ∃ p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n),
      issFalsificationFormula g V α₁ α₂ α₃ γ p) :
    IsISSLyapunov g V := by
  have hall := issLyapunov_on_of_not_exists_falsification (ℛ := Set.univ)
    (fun ⟨p, _, hp⟩ ↦ hunsat ⟨p, hp⟩)
  refine ⟨hV, α₁, α₂, α₃, γ, hα₁, hα₂, hα₃, hγ, ?_, ?_⟩
  · intro e
    have h := hall (e, 0) (Set.mem_univ _)
    exact ⟨h.1, h.2.1⟩
  · intro e x
    exact (hall (e, x) (Set.mem_univ _)).2.2

/-- **Near-origin linearization + outer SMT verification gluing (line 266)**: if `V` satisfies
the ISS-Lyapunov inequalities inside the neighborhood $\{ \|e\| \le r_e \wedge \|x\| \le r_x \}$
and `issFalsificationFormula` is unsatisfiable outside that neighborhood, then `V` is a global
ISS-Lyapunov function. -/
theorem issRegionGlue
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {V : EuclideanSpace ℝ (Fin n) → ℝ} {α₁ α₂ α₃ γ : ℝ → ℝ} (r_e r_x : ℝ)
    (hV : Continuous V)
    (hα₁ : IsClassKInf α₁) (hα₂ : IsClassKInf α₂) (hα₃ : IsClassKInf α₃) (hγ : IsClassK γ)
    (h_inner : ∀ (e x : EuclideanSpace ℝ (Fin n)), ‖e‖ ≤ r_e → ‖x‖ ≤ r_x →
      α₁ ‖e‖ ≤ V e ∧ V e ≤ α₂ ‖e‖ ∧ V (g e x) - V e ≤ -α₃ ‖e‖ + γ ‖x‖)
    (h_outer : ¬ ∃ p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n),
      ¬ (‖p.1‖ ≤ r_e ∧ ‖p.2‖ ≤ r_x) ∧ issFalsificationFormula g V α₁ α₂ α₃ γ p) :
    IsISSLyapunov g V := by
  refine isISSLyapunov_of_not_exists_falsification_univ hV hα₁ hα₂ hα₃ hγ ?_
  rintro ⟨p, hp⟩
  by_cases hin : ‖p.1‖ ≤ r_e ∧ ‖p.2‖ ≤ r_x
  · obtain ⟨h1, h2, h3⟩ := h_inner p.1 p.2 hin.1 hin.2
    simp only [issFalsificationFormula] at hp
    rcases hp with hlt1 | hlt2 | hlt3 <;> linarith
  · exact h_outer ⟨p, hin, hp⟩

/-- Empirical ISS-Lyapunov violation penalty loss $L(\theta)$ over sample batches
$(e_i)_{i < N}$ and $(x_j)_{j < M}$ (Eq. (19)). -/
noncomputable def issLyapunovPenaltyLoss
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (V : EuclideanSpace ℝ (Fin n) → ℝ) (α₁ α₂ α₃ γ : ℝ → ℝ)
    {N M : ℕ} (eSamples : Fin N → EuclideanSpace ℝ (Fin n))
    (xSamples : Fin M → EuclideanSpace ℝ (Fin n)) : ℝ :=
  (1 / ((M : ℝ) * (N : ℝ))) *
    ∑ j : Fin M, ∑ i : Fin N,
      (max 0 (V (g (eSamples i) (xSamples j)) - V (eSamples i) +
          α₃ ‖eSamples i‖ - γ ‖xSamples j‖) +
        max 0 (V (eSamples i) - α₂ ‖eSamples i‖) +
        max 0 (α₁ ‖eSamples i‖ - V (eSamples i)))

/-- The ISS-Lyapunov penalty loss `issLyapunovPenaltyLoss` is always non-negative. -/
theorem issLyapunovPenaltyLoss_nonneg
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (V : EuclideanSpace ℝ (Fin n) → ℝ) (α₁ α₂ α₃ γ : ℝ → ℝ)
    {N M : ℕ} (eSamples : Fin N → EuclideanSpace ℝ (Fin n))
    (xSamples : Fin M → EuclideanSpace ℝ (Fin n)) :
    0 ≤ issLyapunovPenaltyLoss g V α₁ α₂ α₃ γ eSamples xSamples := by
  unfold issLyapunovPenaltyLoss
  refine mul_nonneg (by positivity) ?_
  refine Finset.sum_nonneg fun j _ ↦ Finset.sum_nonneg fun i _ ↦ ?_
  linarith [le_max_left (0 : ℝ) (V (g (eSamples i) (xSamples j)) - V (eSamples i) +
      α₃ ‖eSamples i‖ - γ ‖xSamples j‖),
    le_max_left (0 : ℝ) (V (eSamples i) - α₂ ‖eSamples i‖),
    le_max_left (0 : ℝ) (α₁ ‖eSamples i‖ - V (eSamples i))]

/-- For non-empty sample batches ($N > 0, M > 0$), `issLyapunovPenaltyLoss = 0` if and only if
every sample pair $(e_i, x_j)$ satisfies all three ISS-Lyapunov inequalities. -/
theorem issLyapunovPenaltyLoss_eq_zero_iff
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (V : EuclideanSpace ℝ (Fin n) → ℝ) (α₁ α₂ α₃ γ : ℝ → ℝ)
    {N M : ℕ} (hN : 0 < N) (hM : 0 < M)
    (eSamples : Fin N → EuclideanSpace ℝ (Fin n))
    (xSamples : Fin M → EuclideanSpace ℝ (Fin n)) :
    issLyapunovPenaltyLoss g V α₁ α₂ α₃ γ eSamples xSamples = 0 ↔
      ∀ (i : Fin N) (j : Fin M),
        α₁ ‖eSamples i‖ ≤ V (eSamples i) ∧
        V (eSamples i) ≤ α₂ ‖eSamples i‖ ∧
        V (g (eSamples i) (xSamples j)) - V (eSamples i) ≤
          -α₃ ‖eSamples i‖ + γ ‖xSamples j‖ := by
  have hpref : 0 < 1 / ((M : ℝ) * (N : ℝ)) := by
    have hM' : (0 : ℝ) < M := Nat.cast_pos.mpr hM
    have hN' : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    positivity
  have hterm_nn : ∀ (j : Fin M) (i : Fin N),
      0 ≤ max 0 (V (g (eSamples i) (xSamples j)) - V (eSamples i) +
            α₃ ‖eSamples i‖ - γ ‖xSamples j‖) +
          max 0 (V (eSamples i) - α₂ ‖eSamples i‖) +
          max 0 (α₁ ‖eSamples i‖ - V (eSamples i)) := fun j i ↦ by
    linarith [le_max_left (0 : ℝ) (V (g (eSamples i) (xSamples j)) - V (eSamples i) +
        α₃ ‖eSamples i‖ - γ ‖xSamples j‖),
      le_max_left (0 : ℝ) (V (eSamples i) - α₂ ‖eSamples i‖),
      le_max_left (0 : ℝ) (α₁ ‖eSamples i‖ - V (eSamples i))]
  unfold issLyapunovPenaltyLoss
  rw [mul_eq_zero, or_iff_right hpref.ne',
    Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ Finset.sum_nonneg fun i _ ↦ hterm_nn j i]
  constructor
  · intro hall i j
    have hj := hall j (Finset.mem_univ j)
    rw [Finset.sum_eq_zero_iff_of_nonneg fun i' _ ↦ hterm_nn j i'] at hj
    have hij := hj i (Finset.mem_univ i)
    have hm1 := le_max_left (0 : ℝ) (V (g (eSamples i) (xSamples j)) - V (eSamples i) +
      α₃ ‖eSamples i‖ - γ ‖xSamples j‖)
    have hm2 := le_max_left (0 : ℝ) (V (eSamples i) - α₂ ‖eSamples i‖)
    have hm3 := le_max_left (0 : ℝ) (α₁ ‖eSamples i‖ - V (eSamples i))
    have hz1 : max 0 (V (g (eSamples i) (xSamples j)) - V (eSamples i) +
        α₃ ‖eSamples i‖ - γ ‖xSamples j‖) = 0 := by linarith
    have hz2 : max 0 (V (eSamples i) - α₂ ‖eSamples i‖) = 0 := by linarith
    have hz3 : max 0 (α₁ ‖eSamples i‖ - V (eSamples i)) = 0 := by linarith
    rw [max_eq_left_iff] at hz1 hz2 hz3
    exact ⟨by linarith, by linarith, by linarith⟩
  · intro hall j _
    rw [Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ hterm_nn j i]
    intro i _
    obtain ⟨h1, h2, h3⟩ := hall i j
    have hz1 : max 0 (V (g (eSamples i) (xSamples j)) - V (eSamples i) +
        α₃ ‖eSamples i‖ - γ ‖xSamples j‖) = 0 := max_eq_left (by linarith)
    have hz2 : max 0 (V (eSamples i) - α₂ ‖eSamples i‖) = 0 := max_eq_left (by linarith)
    have hz3 : max 0 (α₁ ‖eSamples i‖ - V (eSamples i)) = 0 := max_eq_left (by linarith)
    linarith

/-- **Section 5 Down-Pendulum Comparison Function Witness (line 452)**: the linear comparison
functions $\alpha_1(r) = \alpha_3(r) = 0.01 r$ and $\alpha_2(r) = \gamma(r) = 100 r$ used for
the down-pendulum SMT verification on $[-2, 2]^2$ are valid class-$\mathcal{K}_\infty$
functions (`IsClassKInf`). -/
theorem downPendulumClassKInf_witness :
    IsClassKInf (fun r : ℝ ↦ (0.01 : ℝ) * r) ∧
      IsClassKInf (fun r : ℝ ↦ (100 : ℝ) * r) :=
  ⟨isClassKInf_const_mul_id (by norm_num), isClassKInf_const_mul_id (by norm_num)⟩

end VerificationAndLoss

/-! ### 3. Compiled counterexamples for source discrepancies -/

section SourceErrataCounterexamples

/-- **Counterexample for Eq. (16) (line 238)**: the printed equation
$\mathcal{A}^\top P \mathcal{A} - \mathcal{A} + Q = 0$ with Schur-stable
$\mathcal{A} = \frac{1}{2} I_1$ and positive definite $Q = I_1$ has unique solution
$P = -2 I_1$, which is not positive definite (`¬ P.PosDef`). -/
theorem erratum_stein_typo_counterexample :
    let 𝒜 : Matrix (Fin 1) (Fin 1) ℝ := (1 / 2 : ℝ) • 1
    let Q : Matrix (Fin 1) (Fin 1) ℝ := 1
    𝒜.IsSchurStable ∧ Q.PosDef ∧
      ∀ P : Matrix (Fin 1) (Fin 1) ℝ, 𝒜ᵀ * P * 𝒜 - 𝒜 + Q = 0 → ¬ P.PosDef := by
  intro 𝒜 Q
  refine ⟨?_, Matrix.PosDef.one, fun P hP hPos ↦ ?_⟩
  · have hnorm : ‖(1 / 2 : ℝ)‖ < 1 := by norm_num
    simpa [𝒜] using Matrix.isSchurStable_smul_one (n := Fin 1) hnorm
  · have h00 : (𝒜ᵀ * P * 𝒜 - 𝒜 + Q) 0 0 = 0 := congrFun (congrFun hP 0) 0
    simp [𝒜, Q] at h00
    have hpos00 : 0 < P 0 0 := by simpa using hPos.diag_pos (i := 0)
    linarith

/-- **Counterexample for line 240 input gain**: with $1 \times 1$ matrices $\mathcal{A} = 0$,
$P = I_1 \succ 0$, $Q = I_1 \succ 0$ solving $\mathcal{A}^\top P \mathcal{A} - P + Q = 0$,
$\mathcal{B} = \frac{1}{2} I_1$, $e = 0$, and $x = 1$,
$V(\mathcal{A} e + \mathcal{B} x) - V(e) = \frac{1}{4}$, whereas the paper's squared-norm
coefficient $\frac{2\|\mathcal{A}^\top P \mathcal{B}\|^2}{\lambda_{\min}(Q)} +
\|\mathcal{B}^\top P \mathcal{B}\|^2$ evaluates to $\frac{1}{16} < \frac{1}{4}$. -/
theorem erratum_linear_gamma_sq_counterexample :
    let 𝒜 : Matrix (Fin 1) (Fin 1) ℝ := 0
    let P : Matrix (Fin 1) (Fin 1) ℝ := 1
    let Q : Matrix (Fin 1) (Fin 1) ℝ := 1
    let ℬ : Matrix (Fin 1) (Fin 1) ℝ := (1 / 2 : ℝ) • 1
    let e : EuclideanSpace ℝ (Fin 1) := 0
    let x : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ 1
    P.PosDef ∧ Q.PosDef ∧ steinLinearMap 𝒜 P = Q ∧
      (2 * ‖toEuclideanCLM (𝒜ᵀ * P * ℬ)‖ ^ 2 / symmMinEig (n := 1) Matrix.isSymm_one +
        ‖toEuclideanCLM (ℬᵀ * P * ℬ)‖ ^ 2) * ‖x‖ ^ 2 <
        quadLyapunov P (WithLp.toLp 2 (𝒜 *ᵥ e.ofLp + ℬ *ᵥ x.ofLp)) - quadLyapunov P e := by
  intro 𝒜 P Q ℬ e x
  refine ⟨Matrix.PosDef.one, Matrix.PosDef.one, ?_, ?_⟩
  · rw [steinLinearMap_def]
    simp [𝒜, P, Q]
  have hx_norm : ‖x‖ = 1 := by
    have hsq : ‖x‖ ^ 2 = 1 := by
      rw [EuclideanSpace.real_norm_sq_eq]; simp [x]
    nlinarith [norm_nonneg x]
  have hQ_eig : symmMinEig (n := 1) Matrix.isSymm_one = 1 := by
    let hHerm : (1 : Matrix (Fin 1) (Fin 1) ℝ).IsHermitian :=
      Matrix.isHermitian_iff_isSymm.mpr Matrix.isSymm_one
    have h0 : hHerm.eigenvalues 0 = 1 := by
      rw [hHerm.eigenvalues_eq 0, RCLike.re_to_real]
      have hb : ‖hHerm.eigenvectorBasis 0‖ = 1 := hHerm.eigenvectorBasis.orthonormal.1 0
      have hb2 : (hHerm.eigenvectorBasis 0).ofLp ⬝ᵥ (hHerm.eigenvectorBasis 0).ofLp = 1 := by
        have := EuclideanSpace.real_norm_sq_eq (hHerm.eigenvectorBasis 0)
        rw [hb, one_pow] at this
        simpa [dotProduct, sq] using this.symm
      simpa using hb2
    rw [symmMinEig_def]
    simp [h0]
  have hA0 : toEuclideanCLM (𝒜ᵀ * P * ℬ) = 0 := by
    ext v i
    simp [𝒜]
  have hB_norm : ‖toEuclideanCLM (ℬᵀ * P * ℬ)‖ ≤ 1 / 4 := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun v ↦ ?_
    have hv_eq : toEuclideanCLM (ℬᵀ * P * ℬ) v = (1 / 4 : ℝ) • v := by
      ext i
      fin_cases i
      simp [ℬ, P, Matrix.mulVec, dotProduct]
      norm_num
    rw [hv_eq, norm_smul, Real.norm_of_nonneg (by norm_num)]
  have hquad_val :
      quadLyapunov P (WithLp.toLp 2 (𝒜 *ᵥ e.ofLp + ℬ *ᵥ x.ofLp)) - quadLyapunov P e = 1 / 4 := by
    rw [quadLyapunov_def]
    simp [𝒜, ℬ, P, e, x, dotProduct, Matrix.mulVec]
    norm_num
  rw [hquad_val, hx_norm, hQ_eig, hA0, norm_zero]
  have hB_sq : ‖toEuclideanCLM (ℬᵀ * P * ℬ)‖ ^ 2 ≤ (1 / 4 : ℝ) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hB_norm 2
  nlinarith

/-- **Counterexample for line 195 instantaneous ISS bound**: for the 1D system $f(x) = 0$
(whose origin is GAS) and $g(e, x) = x$ (which is causal discrete-time ISS with
$\beta_2(r, t) = 0$ and $\gamma(r) = r$, admitting ISS-Lyapunov function $V(e) = \|e\|^2$),
at $t = 1$, $\xi = 1$, $\eta = 0$, the error satisfies $\|e^{(1)}\| = 1$ whereas
$\beta_2(\|\eta\|, 1) + \gamma(\|x^{(1)}\|) = 0 < 1$. -/
theorem erratum_instantaneous_iss_counterexample :
    let f : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
    let g : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
      fun _ x ↦ x
    let ξ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ 1
    let η : EuclideanSpace ℝ (Fin 1) := 0
    IsDiscreteISS g ∧
      ∀ (β₂ : ℝ → ℝ → ℝ) (γ : ℝ → ℝ), IsClassKL β₂ → IsClassK γ →
        β₂ ‖η‖ (1 : ℕ) + γ ‖noiselessStateTraj f ξ 1‖ <
          ‖stateRollout (fun _ e v ↦ g e v) η (noiselessStateTraj f ξ) 1‖ := by
  intro f g ξ η
  refine ⟨?_, fun β₂ γ hβ₂ hγ ↦ ?_⟩
  · refine ⟨fun r t ↦ r / (t + 1), fun r ↦ r, ?_,
      by simpa using (isClassKInf_const_mul_id zero_lt_one).1, ?_⟩
    · have hcont : ContinuousOn (fun p : ℝ × ℝ ↦ p.1 / (p.2 + 1))
          (Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : ℝ)) :=
        continuousOn_fst.div (continuousOn_snd.add continuousOn_const) fun p hp ↦ by
          have hp2 : 0 ≤ p.2 := Set.mem_Ici.mp (Set.mem_prod.mp hp).2
          linarith
      refine ⟨hcont, fun t ht ↦ ?_, fun r hr t₁ ht₁ t₂ ht₂ ht ↦ ?_, fun r _ ↦ ?_⟩
      · refine ⟨continuousOn_id.div continuousOn_const fun _ _ ↦ by linarith, ?_, by simp⟩
        intro a _ b _ hab
        exact div_lt_div_of_pos_right hab (by linarith)
      · exact div_le_div_of_nonneg_left hr (by linarith [Set.mem_Ici.mp ht₁]) (by linarith)
      · simpa using (tendsto_const_nhds (x := r)).div_atTop
          (tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_id)
    · intro η' u t
      cases t with
      | zero =>
        simp [div_one]
      | succ t =>
        have hnn : 0 ≤ ‖η'‖ / ((t + 1 : ℕ) + 1 : ℝ) := by positivity
        have hle := norm_le_prefixSupNorm (u := u) (Nat.lt_succ_self t)
        simpa [g] using le_add_of_nonneg_of_le hnn hle
  · have hx1 : noiselessStateTraj f ξ 1 = 0 := rfl
    have he1 : ‖stateRollout (fun _ e v ↦ g e v) η (noiselessStateTraj f ξ) 1‖ = 1 := by
      have hsq : ‖ξ‖ ^ 2 = 1 := by rw [EuclideanSpace.real_norm_sq_eq]; simp [ξ]
      have hnorm : ‖ξ‖ = 1 := by nlinarith [norm_nonneg ξ]
      rw [noiselessStateTraj_def]
      simpa [g] using hnorm
    simp only [hx1, η, norm_zero, hγ.map_zero, add_zero, he1]
    rw [hβ₂.map_zero_left (by norm_num)]
    norm_num

end SourceErrataCounterexamples

end Papers.arxiv_2502_04551
