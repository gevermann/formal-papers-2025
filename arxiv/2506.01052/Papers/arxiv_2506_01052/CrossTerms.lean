module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wei-Cheng Lee, Francesco Orabona, "A Robust
   $\widetilde{\mathcal{O}}(1/\sqrt{T})$ Rate for Unprojected TD Learning with Linear Function
   Approximation", arXiv:2506.01052 (v3), https://arxiv.org/abs/2506.01052v3. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_01052.MarkovTrajectory

/-!
# Cross-Term Second-Moment Bounds and Scaling Helpers

Formalizes Appendix E, Lemma E.6 (`arxiv.tex`) of Lee and Orabona
(`arXiv:2506.01052v3`) together with trajectory integrability and Appendix G second-moment
scaling helpers:
* AM-GM second-moment bounds `integral_tdGradBoundSeq_mul_le` and
  `integral_distStar_mul_tdGradBoundSeq_le`.
* Trajectory prefix integrability helpers `integrable_traj_fn` and `integrable_tdIterate_pair`.
* Cauchy--Schwarz / variance moment helper `sq_integral_le_integral_sq`, scale bounds
  `scale_bounds` for $M = \max\{r_\infty^2/\phi_\infty^2, \|\theta^*\|_2^2\}$, and first-moment
  scaling bound `integral_norm_le_rho_sqrt`.

## Main declarations

* `integral_tdGradBoundSeq_mul_le`, `integral_distStar_mul_tdGradBoundSeq_le`: Appendix E,
  Lemma E.6.
* `integrable_traj_fn`, `integrable_tdIterate_pair`, `sq_integral_le_integral_sq`,
  `scale_bounds`, `integral_norm_le_rho_sqrt`: moment and integrability utilities.

## Source correspondence

`arxiv.tex` (`arXiv:2506.01052v3`):
* Appendix E, Lemma E.6: `integral_tdGradBoundSeq_mul_le`,
  `integral_distStar_mul_tdGradBoundSeq_le`.
* Appendix G: `scale_bounds`,
  `integral_norm_le_rho_sqrt`.
-/

public section

namespace Papers.arxiv_2506_01052

open scoped BigOperators Matrix InnerProductSpace Topology ENNReal NNReal
open Filter Finset MeasureTheory ProbabilityTheory TauCeti.Probability

section CrossTermBounds

variable {S A : Type*} [Fintype S] [Fintype A] [DecidableEq S]
  [MeasurableSpace S] [DiscreteMeasurableSpace S] {d : ℕ}

/-- Any trajectory observable factoring through the finite prefix `trajPrefix k` is integrable
with respect to the Markov trajectory measure `trajMeasure P hP s₀`. -/
lemma integrable_traj_fn {P : Matrix S S ℝ} (hP : IsStochasticMatrix P) (s₀ : S)
    {k : ℕ} (F : (Fin (k + 1) → S) → ℝ) (f : (ℕ → S) → ℝ)
    (hf : ∀ ω, f ω = F (trajPrefix k ω)) : Integrable f (trajMeasure P hP s₀) := by
  rw [show f = fun ω ↦ F (trajPrefix k ω) from funext hf]
  exact integrable_comp_trajPrefix P hP s₀ k F

/-- Any real-valued function of two TD iterates `(θ_{k'}, θ_k)` along a trajectory is
integrable with respect to `trajMeasure (inducedMatrix mdp μ) hP s₀`. -/
lemma integrable_tdIterate_pair (mdp : DiscountedMDP S A) (μ : StationaryPolicy S A)
    (hP : IsStochasticMatrix (inducedMatrix mdp μ)) (s₀ : S)
    (ϕ : S → EuclideanSpace ℝ (Fin d)) (c ϕInf : ℝ) (T k' k : ℕ)
    (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) :
    Integrable (fun ω ↦ g (tdIterate mdp μ ϕ c ϕInf T ω k') (tdIterate mdp μ ϕ c ϕInf T ω k))
      (trajMeasure (inducedMatrix mdp μ) hP s₀) :=
  integrable_traj_fn hP s₀ (k := max k' k)
    (fun w ↦ g (tdIteratePrefix mdp μ ϕ c ϕInf T k' (fun i ↦ w ⟨i.1, by omega⟩))
      (tdIteratePrefix mdp μ ϕ c ϕInf T k (fun i ↦ w ⟨i.1, by omega⟩))) _
    fun ω ↦ by
      rw [tdIterate_eq_tdIteratePrefix (k := k'), tdIterate_eq_tdIteratePrefix (k := k)]
      congr 2 <;> (ext i; simp)

private lemma integral_const_add_four_mul {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsProbabilityMeasure μ] (c0 a1 a2 a3 a4 : ℝ) {f1 f2 f3 f4 : α → ℝ}
    (h1 : Integrable f1 μ) (h2 : Integrable f2 μ) (h3 : Integrable f3 μ) (h4 : Integrable f4 μ) :
    ∫ ω, (c0 + a1 * f1 ω + a2 * f2 ω + a3 * f3 ω + a4 * f4 ω) ∂μ =
      c0 + a1 * ∫ ω, f1 ω ∂μ + a2 * ∫ ω, f2 ω ∂μ + a3 * ∫ ω, f3 ω ∂μ + a4 * ∫ ω, f4 ω ∂μ := by
  have hc : Integrable (fun _ : α ↦ c0) μ := integrable_const c0
  have hi12 : Integrable (fun ω ↦ c0 + a1 * f1 ω) μ := hc.add (h1.const_mul a1)
  have hi123 : Integrable (fun ω ↦ c0 + a1 * f1 ω + a2 * f2 ω) μ := hi12.add (h2.const_mul a2)
  have hi1234 : Integrable (fun ω ↦ c0 + a1 * f1 ω + a2 * f2 ω + a3 * f3 ω) μ :=
    hi123.add (h3.const_mul a3)
  calc ∫ ω, (c0 + a1 * f1 ω + a2 * f2 ω + a3 * f3 ω + a4 * f4 ω) ∂μ
      = ∫ ω, (c0 + a1 * f1 ω + a2 * f2 ω + a3 * f3 ω) ∂μ + ∫ ω, a4 * f4 ω ∂μ :=
        integral_add hi1234 (h4.const_mul a4)
    _ = (∫ ω, (c0 + a1 * f1 ω + a2 * f2 ω) ∂μ + ∫ ω, a3 * f3 ω ∂μ) +
          ∫ ω, a4 * f4 ω ∂μ :=
        congrArg (· + ∫ ω, a4 * f4 ω ∂μ) (integral_add hi123 (h3.const_mul a3))
    _ = ((∫ ω, (c0 + a1 * f1 ω) ∂μ + ∫ ω, a2 * f2 ω ∂μ) + ∫ ω, a3 * f3 ω ∂μ) +
          ∫ ω, a4 * f4 ω ∂μ :=
        congrArg (· + ∫ ω, a3 * f3 ω ∂μ + ∫ ω, a4 * f4 ω ∂μ) (integral_add hi12 (h2.const_mul a2))
    _ = (((∫ _, c0 ∂μ + ∫ ω, a1 * f1 ω ∂μ) + ∫ ω, a2 * f2 ω ∂μ) +
          ∫ ω, a3 * f3 ω ∂μ) + ∫ ω, a4 * f4 ω ∂μ :=
        congrArg (fun x ↦ ((x + ∫ ω, a2 * f2 ω ∂μ) + ∫ ω, a3 * f3 ω ∂μ) + ∫ ω, a4 * f4 ω ∂μ)
          (integral_add hc (h1.const_mul a1))
    _ = c0 + a1 * ∫ ω, f1 ω ∂μ + a2 * ∫ ω, f2 ω ∂μ + a3 * ∫ ω, f3 ω ∂μ +
          a4 * ∫ ω, f4 ω ∂μ := by
        rw [integral_const, probReal_univ, one_smul, integral_const_mul, integral_const_mul,
          integral_const_mul, integral_const_mul]

/-- AM-GM second-moment bound on $\mathbb{E}[\ell_{k'} \ell_k]$
(`arxiv.tex`). -/
theorem integral_tdGradBoundSeq_mul_le
    (mdp : DiscountedMDP S A) (μ : StationaryPolicy S A)
    (hP : IsStochasticMatrix (inducedMatrix mdp μ)) (s₀ : S)
    (ϕ : S → EuclideanSpace ℝ (Fin d)) (rInf ϕInf c : ℝ) (T k' k : ℕ) :
    let μ₀ := trajMeasure (inducedMatrix mdp μ) hP s₀
    let θ := fun ω m ↦ tdIterate mdp μ ϕ c ϕInf T ω m
    ∫ ω, tdGradBoundSeq rInf ϕInf (θ ω k') * tdGradBoundSeq rInf ϕInf (θ ω k) ∂μ₀ ≤
      rInf ^ 2 * ϕInf ^ 2 + 2 * rInf * ϕInf ^ 3 * ∫ ω, ‖θ ω k‖ ∂μ₀ +
        2 * rInf * ϕInf ^ 3 * ∫ ω, ‖θ ω k'‖ ∂μ₀ +
        2 * ϕInf ^ 4 * ∫ ω, ‖θ ω k‖ ^ 2 ∂μ₀ + 2 * ϕInf ^ 4 * ∫ ω, ‖θ ω k'‖ ^ 2 ∂μ₀ := by
  intro μ₀ θ
  have h1 := integrable_tdIterate_pair mdp μ hP s₀ ϕ c ϕInf T k k (fun x _ ↦ ‖x‖)
  have h2 := integrable_tdIterate_pair mdp μ hP s₀ ϕ c ϕInf T k' k' (fun x _ ↦ ‖x‖)
  have h3 := integrable_tdIterate_pair mdp μ hP s₀ ϕ c ϕInf T k k (fun x _ ↦ ‖x‖ ^ 2)
  have h4 := integrable_tdIterate_pair mdp μ hP s₀ ϕ c ϕInf T k' k' (fun x _ ↦ ‖x‖ ^ 2)
  have hrhs : Integrable (fun ω ↦ rInf ^ 2 * ϕInf ^ 2 + 2 * rInf * ϕInf ^ 3 * ‖θ ω k‖ +
      2 * rInf * ϕInf ^ 3 * ‖θ ω k'‖ + 2 * ϕInf ^ 4 * ‖θ ω k‖ ^ 2 +
      2 * ϕInf ^ 4 * ‖θ ω k'‖ ^ 2) μ₀ :=
    (((integrable_const (rInf ^ 2 * ϕInf ^ 2)).add
      (h1.const_mul (2 * rInf * ϕInf ^ 3))).add
      (h2.const_mul (2 * rInf * ϕInf ^ 3))).add
      (h3.const_mul (2 * ϕInf ^ 4)) |>.add (h4.const_mul (2 * ϕInf ^ 4))
  refine (integral_mono (integrable_tdIterate_pair mdp μ hP s₀ ϕ c ϕInf T k' k
    (fun x y ↦ tdGradBoundSeq rInf ϕInf x * tdGradBoundSeq rInf ϕInf y)) hrhs fun ω ↦ ?_).trans_eq
    (integral_const_add_four_mul _ _ _ _ _ h1 h2 h3 h4)
  rw [tdGradBoundSeq_apply, tdGradBoundSeq_apply]
  set a := rInf * ϕInf + 2 * ϕInf ^ 2 * ‖θ ω k'‖
  set b := rInf * ϕInf + 2 * ϕInf ^ 2 * ‖θ ω k‖
  have hamgm : 2 * (a * b) ≤ a ^ 2 + b ^ 2 := by nlinarith [sq_nonneg (a - b)]
  have hsq : a ^ 2 + b ^ 2 = 2 * (rInf ^ 2 * ϕInf ^ 2 + 2 * rInf * ϕInf ^ 3 * ‖θ ω k‖ +
      2 * rInf * ϕInf ^ 3 * ‖θ ω k'‖ + 2 * ϕInf ^ 4 * ‖θ ω k‖ ^ 2 +
      2 * ϕInf ^ 4 * ‖θ ω k'‖ ^ 2) := by dsimp [a, b]; ring
  linarith

/-- AM-GM second-moment bound on $\mathbb{E}[\phi_\infty^2 d_{k'} \ell_k]$
(`arxiv.tex`). -/
theorem integral_distStar_mul_tdGradBoundSeq_le
    (mdp : DiscountedMDP S A) (μ : StationaryPolicy S A)
    (hP : IsStochasticMatrix (inducedMatrix mdp μ)) (s₀ : S)
    (ϕ : S → EuclideanSpace ℝ (Fin d)) (θStar : EuclideanSpace ℝ (Fin d))
    (rInf ϕInf c : ℝ) (T k' k : ℕ) :
    let μ₀ := trajMeasure (inducedMatrix mdp μ) hP s₀
    let θ := fun ω m ↦ tdIterate mdp μ ϕ c ϕInf T ω m
    ∫ ω, ϕInf ^ 2 * ‖θ ω k' - θStar‖ * tdGradBoundSeq rInf ϕInf (θ ω k) ∂μ₀ ≤
      (ϕInf ^ 4 * ‖θStar‖ ^ 2 + rInf ^ 2 * ϕInf ^ 2) / 2 +
        2 * rInf * ϕInf ^ 3 * ∫ ω, ‖θ ω k‖ ∂μ₀ + 2 * ϕInf ^ 4 * ∫ ω, ‖θ ω k‖ ^ 2 ∂μ₀ +
        ϕInf ^ 4 * ‖θStar‖ * ∫ ω, ‖θ ω k'‖ ∂μ₀ + (ϕInf ^ 4 / 2) * ∫ ω, ‖θ ω k'‖ ^ 2 ∂μ₀ := by
  intro μ₀ θ
  have h1 := integrable_tdIterate_pair mdp μ hP s₀ ϕ c ϕInf T k k (fun x _ ↦ ‖x‖)
  have h2 := integrable_tdIterate_pair mdp μ hP s₀ ϕ c ϕInf T k k (fun x _ ↦ ‖x‖ ^ 2)
  have h3 := integrable_tdIterate_pair mdp μ hP s₀ ϕ c ϕInf T k' k' (fun x _ ↦ ‖x‖)
  have h4 := integrable_tdIterate_pair mdp μ hP s₀ ϕ c ϕInf T k' k' (fun x _ ↦ ‖x‖ ^ 2)
  have hrhs : Integrable (fun ω ↦ (ϕInf ^ 4 * ‖θStar‖ ^ 2 + rInf ^ 2 * ϕInf ^ 2) / 2 +
      2 * rInf * ϕInf ^ 3 * ‖θ ω k‖ + 2 * ϕInf ^ 4 * ‖θ ω k‖ ^ 2 +
      ϕInf ^ 4 * ‖θStar‖ * ‖θ ω k'‖ + (ϕInf ^ 4 / 2) * ‖θ ω k'‖ ^ 2) μ₀ :=
    (((integrable_const ((ϕInf ^ 4 * ‖θStar‖ ^ 2 + rInf ^ 2 * ϕInf ^ 2) / 2)).add
      (h1.const_mul (2 * rInf * ϕInf ^ 3))).add
      (h2.const_mul (2 * ϕInf ^ 4))).add
      (h3.const_mul (ϕInf ^ 4 * ‖θStar‖)) |>.add (h4.const_mul (ϕInf ^ 4 / 2))
  refine (integral_mono (integrable_tdIterate_pair mdp μ hP s₀ ϕ c ϕInf T k' k
    (fun x y ↦ ϕInf ^ 2 * ‖x - θStar‖ * tdGradBoundSeq rInf ϕInf y)) hrhs fun ω ↦ ?_).trans_eq
    (integral_const_add_four_mul _ _ _ _ _ h1 h2 h3 h4)
  rw [tdGradBoundSeq_apply]
  set a := ϕInf ^ 2 * ‖θ ω k' - θStar‖
  set b := rInf * ϕInf + 2 * ϕInf ^ 2 * ‖θ ω k‖
  have hamgm : 2 * (a * b) ≤ a ^ 2 + b ^ 2 := by nlinarith [sq_nonneg (a - b)]
  have hsq : ‖θ ω k' - θStar‖ ^ 2 ≤ (‖θ ω k'‖ + ‖θStar‖) ^ 2 :=
    sq_le_sq' (by linarith [norm_nonneg (θ ω k' - θStar), norm_nonneg (θ ω k'), norm_nonneg θStar])
      (norm_sub_le _ _)
  have ha_sq : a ^ 2 ≤ ϕInf ^ 4 * (‖θ ω k'‖ + ‖θStar‖) ^ 2 := by
    calc (ϕInf ^ 2 * ‖θ ω k' - θStar‖) ^ 2 = ϕInf ^ 4 * ‖θ ω k' - θStar‖ ^ 2 := by ring
      _ ≤ ϕInf ^ 4 * (‖θ ω k'‖ + ‖θStar‖) ^ 2 := mul_le_mul_of_nonneg_left hsq (by positivity)
  have hsum_id : ϕInf ^ 4 * (‖θ ω k'‖ + ‖θStar‖) ^ 2 + b ^ 2 =
      2 * ((ϕInf ^ 4 * ‖θStar‖ ^ 2 + rInf ^ 2 * ϕInf ^ 2) / 2 +
        2 * rInf * ϕInf ^ 3 * ‖θ ω k‖ + 2 * ϕInf ^ 4 * ‖θ ω k‖ ^ 2 +
        ϕInf ^ 4 * ‖θStar‖ * ‖θ ω k'‖ + (ϕInf ^ 4 / 2) * ‖θ ω k'‖ ^ 2) := by dsimp [b]; ring
  linarith

/-- Variance nonnegativity / Cauchy--Schwarz inequality $(\mathbb{E}[f])^2 \le \mathbb{E}[f^2]$
for a square-integrable real random variable on a probability space. -/
lemma sq_integral_le_integral_sq {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsProbabilityMeasure μ] {f : α → ℝ}
    (hf1 : Integrable f μ) (hf2 : Integrable (fun ω ↦ f ω ^ 2) μ) :
    (∫ ω, f ω ∂μ) ^ 2 ≤ ∫ ω, f ω ^ 2 ∂μ := by
  let a : ℝ := ∫ ω, f ω ∂μ
  have hnn : 0 ≤ ∫ ω, (f ω - a) ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
  have heq : ∫ ω, (f ω - a) ^ 2 ∂μ =
      (∫ ω, f ω ^ 2 ∂μ - 2 * a * ∫ ω, f ω ∂μ) + a ^ 2 := by
    calc ∫ ω, (f ω - a) ^ 2 ∂μ
        = ∫ ω, ((f ω ^ 2 - 2 * a * f ω) + a ^ 2) ∂μ := by congr 1; ext ω; ring
      _ = ∫ ω, (f ω ^ 2 - 2 * a * f ω) ∂μ + ∫ _, (a ^ 2 : ℝ) ∂μ :=
          integral_add (hf2.sub (hf1.const_mul _)) (integrable_const _)
      _ = (∫ ω, f ω ^ 2 ∂μ - ∫ ω, 2 * a * f ω ∂μ) + a ^ 2 := by
          rw [integral_sub hf2 (hf1.const_mul _), integral_const, probReal_univ, one_smul]
      _ = (∫ ω, f ω ^ 2 ∂μ - 2 * a * ∫ ω, f ω ∂μ) + a ^ 2 := by
          rw [integral_const_mul]
  rw [heq] at hnn; dsimp [a] at hnn; linarith

/-- Basic inequalities for $M = \max\{r_\infty^2 / \phi_\infty^2, \|\theta^*\|_2^2\}$:
$0 \le M$, $r_\infty \le \sqrt{M}\,\phi_\infty$, and $\|\theta^*\|_2 \le \sqrt{M}$. -/
lemma scale_bounds {rInf ϕInf : ℝ} (hϕ : 0 < ϕInf) (θStar : EuclideanSpace ℝ (Fin d)) :
    0 ≤ max (rInf ^ 2 / ϕInf ^ 2) (‖θStar‖ ^ 2) ∧
    rInf ≤ Real.sqrt (max (rInf ^ 2 / ϕInf ^ 2) (‖θStar‖ ^ 2)) * ϕInf ∧
    ‖θStar‖ ≤ Real.sqrt (max (rInf ^ 2 / ϕInf ^ 2) (‖θStar‖ ^ 2)) := by
  set M := max (rInf ^ 2 / ϕInf ^ 2) (‖θStar‖ ^ 2)
  have hM : 0 ≤ M := le_trans (sq_nonneg _) (le_max_right _ _)
  have hR_sq : Real.sqrt M ^ 2 = M := Real.sq_sqrt hM
  refine ⟨hM, ?_, ?_⟩
  · have hdiv : rInf ^ 2 / ϕInf ^ 2 ≤ M := le_max_left _ _
    rw [div_le_iff₀ (sq_pos_of_pos hϕ), ← hR_sq] at hdiv
    have hsq : rInf ^ 2 ≤ (Real.sqrt M * ϕInf) ^ 2 := by rw [mul_pow]; exact hdiv
    exact le_of_not_gt fun hlt ↦ by nlinarith [mul_nonneg (Real.sqrt_nonneg M) hϕ.le]
  · have hsq : ‖θStar‖ ^ 2 ≤ Real.sqrt M ^ 2 := by rw [hR_sq]; exact le_max_right _ _
    nlinarith [norm_nonneg θStar, Real.sqrt_nonneg M]

/-- First-moment iterate bound $\mathbb{E}[\|\theta_m\|_2] \le \rho_c \sqrt{M}$ from a
second-moment bound $\mathbb{E}[\|\theta_m\|_2^2] \le \rho_c^2 M$ via Cauchy--Schwarz
(`arxiv.tex`, App. G). -/
lemma integral_norm_le_rho_sqrt (mdp : DiscountedMDP S A) (μ : StationaryPolicy S A)
    (hP : IsStochasticMatrix (inducedMatrix mdp μ)) (s₀ : S)
    (ϕ : S → EuclideanSpace ℝ (Fin d)) (c ϕInf : ℝ) (T m : ℕ) {ρc M : ℝ}
    (hρ : 0 ≤ ρc) (hM : 0 ≤ M)
    (hsq : ∫ ω, ‖tdIterate mdp μ ϕ c ϕInf T ω m‖ ^ 2
      ∂(trajMeasure (inducedMatrix mdp μ) hP s₀) ≤ ρc ^ 2 * M) :
    ∫ ω, ‖tdIterate mdp μ ϕ c ϕInf T ω m‖
      ∂(trajMeasure (inducedMatrix mdp μ) hP s₀) ≤ ρc * Real.sqrt M := by
  have hcs := sq_integral_le_integral_sq
    (integrable_tdIterate_pair mdp μ hP s₀ ϕ c ϕInf T m m (fun x _ ↦ ‖x‖))
    (integrable_tdIterate_pair mdp μ hP s₀ ϕ c ϕInf T m m (fun x _ ↦ ‖x‖ ^ 2))
  have hnn : 0 ≤ ∫ ω, ‖tdIterate mdp μ ϕ c ϕInf T ω m‖
      ∂(trajMeasure (inducedMatrix mdp μ) hP s₀) := integral_nonneg fun _ ↦ norm_nonneg _
  have hrhs : ρc ^ 2 * M = (ρc * Real.sqrt M) ^ 2 := by rw [mul_pow, Real.sq_sqrt hM]
  nlinarith [mul_nonneg hρ (Real.sqrt_nonneg M)]

end CrossTermBounds

end Papers.arxiv_2506_01052
