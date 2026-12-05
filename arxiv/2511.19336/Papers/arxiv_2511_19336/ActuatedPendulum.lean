module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Stefano Di Gregorio, Guido Carnevale,
Giuseppe Notarstefano, "Nonlinear MPC for Feedback-Interconnected Systems: a Suboptimal and
Reduced-Order Model Approach", arXiv:2511.19336v2 (2026-04-02), https://arxiv.org/abs/2511.19336.
Original paper copyright (c) 2025-2026 Stefano Di Gregorio, Guido Carnevale, Giuseppe Notarstefano,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See Papers/arxiv_2511_19336/README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2511_19336.Setup

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# DC-Motor Actuated Pendulum Example and Reduced-Order Model (`arXiv:2511.19336`)

Continuous-time and Forward-Euler discretized dynamics of the DC-motor actuated pendulum
(`arXiv:2511.19336`, Example 1 and Section 5), verification of slow–fast Lipschitz plant bounds and
exponentially stable fast equilibrium manifold, explicit reduced-order dynamics formula, and Table 1
numerical benchmark parameters and MPC stage/terminal costs.

## Main declarations

- `Papers.arxiv_2511_19336.IsPendulumContinuousTrajectory`: continuous-time ODE for the
  DC-motor actuated pendulum (Eqs. (4)–(5)), compatible with angle projection to the circle
  `AddCircle (2 * Real.pi)`.
- `Papers.arxiv_2511_19336.pendulumSlow`, `Papers.arxiv_2511_19336.pendulumFast`,
  `Papers.arxiv_2511_19336.pendulumXiEq`,
  `Papers.arxiv_2511_19336.pendulumSlow_add_int_mul_two_pi`,
  `Papers.arxiv_2511_19336.pendulumFast_add_int_mul_two_pi`,
  `Papers.arxiv_2511_19336.pendulumXiEq_add_int_mul_two_pi`: Forward-Euler discretized slow–fast
  plant maps, fast armature-current equilibrium manifold, and `2πℤ` angular shift equivariance
  (Eqs. (7)–(8)).
- `Papers.arxiv_2511_19336.pendulum_isSlowFastPlant`,
  `Papers.arxiv_2511_19336.pendulum_hasExpStableFastManifold`,
  `Papers.arxiv_2511_19336.pendulum_fastSubsystem_ges`: verification of `IsSlowFastPlant`,
  `HasExpStableFastManifold` (with sharp Euclidean product-norm constant `√(1 + K_e ^ 2) / R`), and
  uniform global exponential stability of the fast equilibrium for all `Ltilde > R / 2`.
- `Papers.arxiv_2511_19336.pendulum_xiEq_sum_norm_lipschitz`,
  `Papers.arxiv_2511_19336.not_pendulum_xiEq_euclidean_lipschitz_max`: sum-norm Lipschitz bound
  with `max 1 K_e / R` and concrete counterexample showing `max 1 K_e / R` is strictly smaller than
  the Euclidean product-norm Lipschitz constant at `K_e = R = 1`.
- `Papers.arxiv_2511_19336.pendulum_reducedMap_eq`,
  `Papers.arxiv_2511_19336.pendulum_reducedMap_eq_inertia_ml2`: explicit reduced-order model
  formulas matching Section 5 (`J = m * l ^ 2`).
- `Papers.arxiv_2511_19336.pendulumStageCost`, `Papers.arxiv_2511_19336.pendulumTermCost`,
  `Papers.arxiv_2511_19336.pendulumInputSet`, `Papers.arxiv_2511_19336.pendulumTableOne_valid`:
  Table 1 parameter values and Section 5 MPC cost/saturation setup.

## Source correspondence

Corresponds to `final_sbm_arxiv_subopt_mpc_.tex`:
- Section 2, Example 1, Eqs. (4)–(8): `Papers.arxiv_2511_19336.IsPendulumContinuousTrajectory`,
  `Papers.arxiv_2511_19336.pendulumSlow`, `Papers.arxiv_2511_19336.pendulumFast`,
  `Papers.arxiv_2511_19336.pendulumXiEq`,
  `Papers.arxiv_2511_19336.pendulumSlow_add_int_mul_two_pi`,
  `Papers.arxiv_2511_19336.pendulumFast_add_int_mul_two_pi`,
  `Papers.arxiv_2511_19336.pendulumXiEq_add_int_mul_two_pi`,
  `Papers.arxiv_2511_19336.pendulum_isSlowFastPlant`,
  `Papers.arxiv_2511_19336.pendulum_hasExpStableFastManifold`,
  `Papers.arxiv_2511_19336.pendulum_fastSubsystem_ges`,
  `Papers.arxiv_2511_19336.pendulum_xiEq_sum_norm_lipschitz`,
  `Papers.arxiv_2511_19336.not_pendulum_xiEq_euclidean_lipschitz_max`.
- Section 5, Table 1, reduced pendulum equation, and MPC costs/constraints:
  `Papers.arxiv_2511_19336.pendulum_reducedMap_eq`,
  `Papers.arxiv_2511_19336.pendulum_reducedMap_eq_inertia_ml2`,
  `Papers.arxiv_2511_19336.pendulumStageCost`, `Papers.arxiv_2511_19336.pendulumTermCost`,
  `Papers.arxiv_2511_19336.pendulumInputSet`, `Papers.arxiv_2511_19336.pendulumTableOne_valid`.

See `README.md` (`## Formalization Notes`) for the Euclidean vs. sum-norm Lipschitz constant note
in Example 1.
-/

@[expose] public section

open Filter Metric Set Topology
open scoped RealInnerProductSpace

namespace Papers.arxiv_2511_19336

section ContinuousPendulum

/-- Continuous-time ODE trajectory `(θ, ω, I)` of the DC-motor actuated pendulum under applied
armature voltage `V` with physical parameters `(m, l, J, g, β, R, L, K_e, K_t)`. -/
def IsPendulumContinuousTrajectory (m l J g β R L K_e K_t : ℝ)
    (θ ω I V : ℝ → ℝ) : Prop :=
  ∀ t : ℝ,
    HasDerivAt θ (ω t) t ∧
    HasDerivAt ω (-(β / J) * ω t - (m * g * l / J) * Real.sin (θ t) + (K_t / J) * I t) t ∧
    HasDerivAt (fun s ↦ L * I s) (V t - R * I t - K_e * ω t) t

/-- Definitional equality for `Papers.arxiv_2511_19336.IsPendulumContinuousTrajectory`. -/
theorem isPendulumContinuousTrajectory_def (m l J g β R L K_e K_t : ℝ)
    (θ ω I V : ℝ → ℝ) :
    IsPendulumContinuousTrajectory m l J g β R L K_e K_t θ ω I V =
      (∀ t : ℝ,
        HasDerivAt θ (ω t) t ∧
        HasDerivAt ω
          (-(β / J) * ω t - (m * g * l / J) * Real.sin (θ t) + (K_t / J) * I t) t ∧
        HasDerivAt (fun s ↦ L * I s) (V t - R * I t - K_e * ω t) t) := rfl

@[simp, grind =]
theorem isPendulumContinuousTrajectory_iff {m l J g β R L K_e K_t : ℝ}
    {θ ω I V : ℝ → ℝ} :
    IsPendulumContinuousTrajectory m l J g β R L K_e K_t θ ω I V ↔
      ∀ t : ℝ,
        HasDerivAt θ (ω t) t ∧
        HasDerivAt ω
          (-(β / J) * ω t - (m * g * l / J) * Real.sin (θ t) + (K_t / J) * I t) t ∧
        HasDerivAt (fun s ↦ L * I s) (V t - R * I t - K_e * ω t) t := Iff.rfl

/-- Shifting the pendulum angle `θ` by an integer multiple of `2π` preserves
`IsPendulumContinuousTrajectory`, reflecting the `ℝ / 2πℤ` (`S¹`) angular symmetry. -/
theorem IsPendulumContinuousTrajectory.add_int_mul_two_pi {m l J g β R L K_e K_t : ℝ}
    {θ ω I V : ℝ → ℝ} (h : IsPendulumContinuousTrajectory m l J g β R L K_e K_t θ ω I V)
    (k : ℤ) :
    IsPendulumContinuousTrajectory m l J g β R L K_e K_t
      (fun t ↦ θ t + k * (2 * Real.pi)) ω I V := by
  intro t
  obtain ⟨hθ, hω, hI⟩ := h t
  refine ⟨hθ.add_const (k * (2 * Real.pi)), ?_, hI⟩
  simpa [Real.sin_add_int_mul_two_pi] using hω

end ContinuousPendulum

section DiscretizedPendulum

/-- Forward-Euler discretized slow pendulum dynamics `pendulumSlow` with state `(θ, ω) ∈ ℝ²`,
armature current `ξ ∈ ℝ`, voltage input `u ∈ ℝ`, and sampling period `δ`. -/
noncomputable def pendulumSlow (m l J g β K_t : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) (ξ : EuclideanSpace ℝ (Fin 1))
    (_ : EuclideanSpace ℝ (Fin 1)) (δ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 fun i : Fin 2 ↦
    if i = 0 then x 0 + δ * x 1
    else x 1 + δ * (-(β / J) * x 1 - (m * g * l / J) * Real.sin (x 0) + (K_t / J) * ξ 0)

/-- Definitional equality for `Papers.arxiv_2511_19336.pendulumSlow`. -/
theorem pendulumSlow_def (m l J g β K_t : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) (ξ u : EuclideanSpace ℝ (Fin 1)) (δ : ℝ) :
    pendulumSlow m l J g β K_t x ξ u δ = WithLp.toLp 2 fun i : Fin 2 ↦
      if i = 0 then x 0 + δ * x 1
      else x 1 + δ * (-(β / J) * x 1 - (m * g * l / J) * Real.sin (x 0) + (K_t / J) * ξ 0) :=
  rfl

@[simp]
theorem pendulumSlow_zero (m l J g β K_t : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) (ξ u : EuclideanSpace ℝ (Fin 1)) (δ : ℝ) :
    pendulumSlow m l J g β K_t x ξ u δ 0 = x 0 + δ * x 1 := rfl

@[simp]
theorem pendulumSlow_one (m l J g β K_t : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) (ξ u : EuclideanSpace ℝ (Fin 1)) (δ : ℝ) :
    pendulumSlow m l J g β K_t x ξ u δ 1 =
      x 1 + δ *
        (-(β / J) * x 1 - (m * g * l / J) * Real.sin (x 0) + (K_t / J) * ξ 0) := rfl

/-- Discretized fast armature-current dynamics `pendulumFast` under inductance scaling
`L = Ltilde * δ`. -/
noncomputable def pendulumFast (R Ltilde K_e : ℝ)
    (ξ : EuclideanSpace ℝ (Fin 1)) (x : EuclideanSpace ℝ (Fin 2))
    (u : EuclideanSpace ℝ (Fin 1)) (_ : ℝ) : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 fun _ : Fin 1 ↦
    (1 - R / Ltilde) * ξ 0 - (K_e / Ltilde) * x 1 + (1 / Ltilde) * u 0

/-- Definitional equality for `Papers.arxiv_2511_19336.pendulumFast`. -/
theorem pendulumFast_def (R Ltilde K_e : ℝ)
    (ξ : EuclideanSpace ℝ (Fin 1)) (x : EuclideanSpace ℝ (Fin 2))
    (u : EuclideanSpace ℝ (Fin 1)) (δ : ℝ) :
    pendulumFast R Ltilde K_e ξ x u δ = WithLp.toLp 2 fun _ : Fin 1 ↦
      (1 - R / Ltilde) * ξ 0 - (K_e / Ltilde) * x 1 + (1 / Ltilde) * u 0 := rfl

@[simp]
theorem pendulumFast_apply_zero (R Ltilde K_e : ℝ)
    (ξ : EuclideanSpace ℝ (Fin 1)) (x : EuclideanSpace ℝ (Fin 2))
    (u : EuclideanSpace ℝ (Fin 1)) (δ : ℝ) :
    pendulumFast R Ltilde K_e ξ x u δ 0 =
      (1 - R / Ltilde) * ξ 0 - (K_e / Ltilde) * x 1 + (1 / Ltilde) * u 0 := rfl

/-- Steady-state fast armature-current equilibrium map `pendulumXiEq x u = (u - K_e x₂) / R`. -/
noncomputable def pendulumXiEq (R K_e : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) (u : EuclideanSpace ℝ (Fin 1)) :
    EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 fun _ : Fin 1 ↦ (1 / R) * (-K_e * x 1 + u 0)

/-- Definitional equality for `Papers.arxiv_2511_19336.pendulumXiEq`. -/
theorem pendulumXiEq_def (R K_e : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) (u : EuclideanSpace ℝ (Fin 1)) :
    pendulumXiEq R K_e x u = WithLp.toLp 2 fun _ : Fin 1 ↦ (1 / R) * (-K_e * x 1 + u 0) := rfl

@[simp]
theorem pendulumXiEq_apply_zero (R K_e : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) (u : EuclideanSpace ℝ (Fin 1)) :
    pendulumXiEq R K_e x u 0 = (1 / R) * (-K_e * x 1 + u 0) := rfl

/-- Shifting the pendulum angle coordinate `x 0` by `k * 2π` shifts the slow discretized update
coordinate `0` by `k * 2π` and preserves the angular-velocity update (`S¹ × ℝ` equivariance). -/
theorem pendulumSlow_add_int_mul_two_pi (m l J g β K_t : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) (ξ u : EuclideanSpace ℝ (Fin 1)) (δ : ℝ) (k : ℤ) :
    pendulumSlow m l J g β K_t
        (WithLp.toLp 2 fun i : Fin 2 ↦ if i = 0 then x 0 + k * (2 * Real.pi) else x i)
        ξ u δ =
      WithLp.toLp 2 fun i : Fin 2 ↦
        if i = 0 then pendulumSlow m l J g β K_t x ξ u δ 0 + k * (2 * Real.pi)
        else pendulumSlow m l J g β K_t x ξ u δ i := by
  ext i
  fin_cases i
  · change pendulumSlow m l J g β K_t _ ξ u δ 0 = pendulumSlow m l J g β K_t x ξ u δ 0 + _
    simp only [pendulumSlow_zero, Fin.isValue, one_ne_zero, ↓reduceIte]
    ring
  · change pendulumSlow m l J g β K_t _ ξ u δ 1 = pendulumSlow m l J g β K_t x ξ u δ 1
    simp only [pendulumSlow_one, Fin.isValue, one_ne_zero, ↓reduceIte,
      Real.sin_add_int_mul_two_pi]

/-- Shifting the pendulum angle coordinate `x 0` by `k * 2π` leaves `pendulumFast` invariant. -/
theorem pendulumFast_add_int_mul_two_pi (R Ltilde K_e : ℝ)
    (ξ : EuclideanSpace ℝ (Fin 1)) (x : EuclideanSpace ℝ (Fin 2))
    (u : EuclideanSpace ℝ (Fin 1)) (δ : ℝ) (k : ℤ) :
    pendulumFast R Ltilde K_e ξ
        (WithLp.toLp 2 fun i : Fin 2 ↦ if i = 0 then x 0 + k * (2 * Real.pi) else x i)
        u δ =
      pendulumFast R Ltilde K_e ξ x u δ := by
  ext i
  fin_cases i
  change pendulumFast R Ltilde K_e ξ _ u δ 0 = pendulumFast R Ltilde K_e ξ x u δ 0
  simp only [pendulumFast_apply_zero, Fin.isValue, one_ne_zero, ↓reduceIte]

/-- Shifting the pendulum angle coordinate `x 0` by `k * 2π` leaves `pendulumXiEq` invariant. -/
theorem pendulumXiEq_add_int_mul_two_pi (R K_e : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) (u : EuclideanSpace ℝ (Fin 1)) (k : ℤ) :
    pendulumXiEq R K_e
        (WithLp.toLp 2 fun i : Fin 2 ↦ if i = 0 then x 0 + k * (2 * Real.pi) else x i) u =
      pendulumXiEq R K_e x u := by
  ext i
  fin_cases i
  change pendulumXiEq R K_e _ u 0 = pendulumXiEq R K_e x u 0
  simp only [pendulumXiEq_apply_zero, Fin.isValue, one_ne_zero, ↓reduceIte]

private lemma norm_fin1_eq_abs (v : EuclideanSpace ℝ (Fin 1)) : ‖v‖ = |v 0| := by
  have hsq : ‖v‖ ^ 2 = |v 0| ^ 2 := by
    simp [EuclideanSpace.real_norm_sq_eq]
  nlinarith [norm_nonneg v, abs_nonneg (v 0)]

private lemma abs_coord_le_norm_fin2 (x : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    |x i| ≤ ‖x‖ := by
  have hsq : |x i| ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [sq_abs, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    fin_cases i
    · exact le_add_of_nonneg_right (sq_nonneg _)
    · exact le_add_of_nonneg_left (sq_nonneg _)
  exact le_of_sq_le_sq hsq (norm_nonneg x)

/-- Verification of the slow–fast plant Lipschitz assumptions (`IsSlowFastPlant`) for the
discretized DC-motor actuated pendulum with `Lf = K_t / J` and
`Lg = max |1 - R / Ltilde| (max (K_e / Ltilde) (1 / Ltilde))`. -/
theorem pendulum_isSlowFastPlant {m l J g β R Ltilde K_e K_t δbar₁ : ℝ}
    (hJ : 0 < J) (hLtilde : 0 < Ltilde) (hKt : 0 < K_t) (hδbar₁ : 0 < δbar₁) :
    IsSlowFastPlant (pendulumSlow m l J g β K_t) (pendulumFast R Ltilde K_e)
      Set.univ Set.univ Set.univ δbar₁ (K_t / J)
      (max |1 - R / Ltilde| (max (K_e / Ltilde) (1 / Ltilde))) := by
  let Lf : ℝ := K_t / J
  let Lg : ℝ := max |1 - R / Ltilde| (max (K_e / Ltilde) (1 / Ltilde))
  have hLg_pos : 0 < Lg := by
    have h1 : 0 < 1 / Ltilde := div_pos zero_lt_one hLtilde
    exact lt_of_lt_of_le h1 ((le_max_right _ _).trans (le_max_right _ _))
  refine ⟨hδbar₁, div_pos hKt hJ, hLg_pos, fun _ _ _ _ _ _ _ _ ↦ trivial,
    fun _ _ _ _ _ _ _ _ ↦ trivial, fun δ hδ x _ ξ₁ _ ξ₂ _ u₁ _ u₂ _ ↦ ?_,
    fun δ _ ξ₁ _ ξ₂ _ x _ u₁ _ u₂ _ ↦ ?_⟩
  · have hδ0 : 0 ≤ δ := hδ.1.le
    have hdiff :
        pendulumSlow m l J g β K_t x ξ₁ u₁ δ - pendulumSlow m l J g β K_t x ξ₂ u₂ δ =
          WithLp.toLp 2 fun i : Fin 2 ↦
            if i = 0 then 0 else δ * (K_t / J) * (ξ₁ 0 - ξ₂ 0) := by
      ext i
      fin_cases i <;> simp [pendulumSlow_def]
      ring
    have hnorm_diff :
        ‖pendulumSlow m l J g β K_t x ξ₁ u₁ δ - pendulumSlow m l J g β K_t x ξ₂ u₂ δ‖ =
          δ * (K_t / J) * |ξ₁ 0 - ξ₂ 0| := by
      have hsq :
          ‖pendulumSlow m l J g β K_t x ξ₁ u₁ δ - pendulumSlow m l J g β K_t x ξ₂ u₂ δ‖ ^ 2 =
            (δ * (K_t / J) * |ξ₁ 0 - ξ₂ 0|) ^ 2 := by
        rw [hdiff, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
        simp [mul_pow, sq_abs]
      exact le_antisymm
        (le_of_sq_le_sq hsq.le (by positivity))
        (le_of_sq_le_sq hsq.symm.le (norm_nonneg _))
    rw [hnorm_diff, ← show ‖ξ₁ - ξ₂‖ = |ξ₁ 0 - ξ₂ 0| from norm_fin1_eq_abs (ξ₁ - ξ₂)]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (norm_nonneg _)) (by positivity)
  · have hdiff :
        ‖pendulumFast R Ltilde K_e ξ₁ x u₁ δ - pendulumFast R Ltilde K_e ξ₂ x u₂ δ‖ =
          |(1 - R / Ltilde) * (ξ₁ 0 - ξ₂ 0) + (1 / Ltilde) * (u₁ 0 - u₂ 0)| := by
      rw [norm_fin1_eq_abs]
      simp [pendulumFast_apply_zero]
      congr 1
      ring
    rw [hdiff, norm_fin1_eq_abs (ξ₁ - ξ₂), norm_fin1_eq_abs (u₁ - u₂)]
    have htri : |(1 - R / Ltilde) * (ξ₁ 0 - ξ₂ 0) + (1 / Ltilde) * (u₁ 0 - u₂ 0)| ≤
        |1 - R / Ltilde| * |ξ₁ 0 - ξ₂ 0| + |1 / Ltilde| * |u₁ 0 - u₂ 0| := by
      simpa [abs_mul] using abs_add_le
        ((1 - R / Ltilde) * (ξ₁ 0 - ξ₂ 0)) ((1 / Ltilde) * (u₁ 0 - u₂ 0))
    have hL1 : |1 - R / Ltilde| ≤ Lg := le_max_left _ _
    have hL2 : |1 / Ltilde| ≤ Lg := by
      rw [abs_of_pos (div_pos zero_lt_one hLtilde)]
      exact (le_max_right _ _).trans (le_max_right _ _)
    have hξ0 : |ξ₁ 0 - ξ₂ 0| = |(ξ₁ - ξ₂) 0| := rfl
    have hu0 : |u₁ 0 - u₂ 0| = |(u₁ - u₂) 0| := rfl
    rw [hξ0, hu0] at htri
    exact htri.trans (add_le_add
      (mul_le_mul_of_nonneg_right hL1 (abs_nonneg _))
      (mul_le_mul_of_nonneg_right hL2 (abs_nonneg _)))

/-- Verification of fast-equilibrium manifold exponential stability (`HasExpStableFastManifold`) for
the DC-motor actuated pendulum whenever `Ltilde > R / 2`, using the tight Euclidean product-norm
Lipschitz constant `√(1 + K_e ^ 2) / R`. -/
theorem pendulum_hasExpStableFastManifold {R Ltilde K_e δbar₂ : ℝ}
    (hR : 0 < R) (hLtilde : R / 2 < Ltilde) (hδbar₂ : 0 < δbar₂) :
    HasExpStableFastManifold (pendulumFast R Ltilde K_e) (pendulumXiEq R K_e)
      (fun ξt ↦ ‖ξt‖ ^ 2) (fun ξt ↦ (2 : ℝ) • ξt)
      Set.univ Set.univ Set.univ
      (Real.sqrt (1 + K_e ^ 2) / R) δbar₂ 1 1 (1 - (1 - R / Ltilde) ^ 2) 2 := by
  have hLtilde_pos : 0 < Ltilde := lt_trans (half_pos hR) hLtilde
  let α : ℝ := 1 - R / Ltilde
  have hα_lt_one : α < 1 := sub_lt_self 1 (div_pos hR hLtilde_pos)
  have hα_gt_neg_one : -1 < α := by
    have hdiv : R / Ltilde < 2 := (div_lt_iff₀ hLtilde_pos).mpr (by linarith)
    dsimp [α]
    linarith
  have hα_abs_lt : |α| < 1 := abs_lt.mpr ⟨hα_gt_neg_one, hα_lt_one⟩
  have hα_sq_lt : α ^ 2 < 1 := by nlinarith [abs_nonneg α, sq_abs α]
  have ha₃ : 0 < 1 - α ^ 2 := sub_pos.mpr hα_sq_lt
  have hsmooth : TauCeti.HasLipschitzGrad 2 (fun ξt : EuclideanSpace ℝ (Fin 1) ↦ ‖ξt‖ ^ 2)
      (fun ξt ↦ (2 : ℝ) • ξt) := by
    refine ⟨by norm_num, fun ξt ↦ ?_, fun x y ↦ ?_⟩
    · simpa [two_smul] using (hasStrictFDerivAt_norm_sq ξt).hasFDerivAt
    · rw [← smul_sub, norm_smul, Real.norm_of_nonneg (by norm_num)]
  refine ⟨by positivity, hδbar₂, zero_lt_one, zero_lt_one, ha₃, by norm_num,
    fun _ _ _ _ ↦ trivial, fun x₁ _ x₂ _ u₁ _ u₂ _ ↦ ?_, fun x _ u _ δ _ ↦ ?_,
    hsmooth, fun ξ _ x _ u _ ↦ ⟨by simp, by simp⟩, fun δ _ ξ _ x _ u _ ↦ ?_⟩
  · have hdiff :
        ‖pendulumXiEq R K_e x₁ u₁ - pendulumXiEq R K_e x₂ u₂‖ =
          (1 / R) * |(-K_e) * (x₁ 1 - x₂ 1) + 1 * (u₁ 0 - u₂ 0)| := by
      rw [norm_fin1_eq_abs]
      simp only [PiLp.sub_apply, pendulumXiEq_apply_zero]
      have hid : (1 / R) * (-K_e * x₁ 1 + u₁ 0) - (1 / R) * (-K_e * x₂ 1 + u₂ 0) =
          (1 / R) * ((-K_e) * (x₁ 1 - x₂ 1) + 1 * (u₁ 0 - u₂ 0)) := by ring
      rw [hid, abs_mul, abs_of_pos (div_pos zero_lt_one hR)]
    have hcs :
        |(-K_e) * (x₁ 1 - x₂ 1) + 1 * (u₁ 0 - u₂ 0)| ≤
          Real.sqrt (1 + K_e ^ 2) * ‖WithLp.toLp 2 (x₁ - x₂, u₁ - u₂)‖ := by
      have hsq1 : ((-K_e) * (x₁ 1 - x₂ 1) + 1 * (u₁ 0 - u₂ 0)) ^ 2 ≤
          (1 + K_e ^ 2) * ((x₁ 1 - x₂ 1) ^ 2 + (u₁ 0 - u₂ 0) ^ 2) := by
        nlinarith [sq_nonneg (x₁ 1 - x₂ 1 + K_e * (u₁ 0 - u₂ 0))]
      have hsq2 : (x₁ 1 - x₂ 1) ^ 2 + (u₁ 0 - u₂ 0) ^ 2 ≤
          ‖WithLp.toLp 2 (x₁ - x₂, u₁ - u₂)‖ ^ 2 := by
        rw [WithLp.prod_norm_sq_eq_of_L2]
        have hx : (x₁ 1 - x₂ 1) ^ 2 ≤ ‖x₁ - x₂‖ ^ 2 := by
          have habs : |(x₁ - x₂) 1| ≤ ‖x₁ - x₂‖ := abs_coord_le_norm_fin2 (x₁ - x₂) 1
          have hsq' : |(x₁ - x₂) 1| ^ 2 ≤ ‖x₁ - x₂‖ ^ 2 :=
            pow_le_pow_left₀ (abs_nonneg _) habs 2
          rw [sq_abs] at hsq'
          exact hsq'
        have hu : (u₁ 0 - u₂ 0) ^ 2 ≤ ‖u₁ - u₂‖ ^ 2 := by
          rw [norm_fin1_eq_abs, sq_abs]
          rfl
        exact add_le_add hx hu
      have hsq : |(-K_e) * (x₁ 1 - x₂ 1) + 1 * (u₁ 0 - u₂ 0)| ^ 2 ≤
          (Real.sqrt (1 + K_e ^ 2) * ‖WithLp.toLp 2 (x₁ - x₂, u₁ - u₂)‖) ^ 2 := by
        rw [sq_abs, mul_pow, Real.sq_sqrt (by positivity)]
        exact hsq1.trans (mul_le_mul_of_nonneg_left hsq2 (by positivity))
      exact le_of_sq_le_sq hsq (by positivity)
    calc
      ‖pendulumXiEq R K_e x₁ u₁ - pendulumXiEq R K_e x₂ u₂‖
          = (1 / R) * |(-K_e) * (x₁ 1 - x₂ 1) + 1 * (u₁ 0 - u₂ 0)| := hdiff
      _ ≤ (1 / R) * (Real.sqrt (1 + K_e ^ 2) * ‖WithLp.toLp 2 (x₁ - x₂, u₁ - u₂)‖) :=
          mul_le_mul_of_nonneg_left hcs (by positivity)
      _ = (Real.sqrt (1 + K_e ^ 2) / R) * ‖WithLp.toLp 2 (x₁ - x₂, u₁ - u₂)‖ := by ring
  · ext i
    fin_cases i
    change pendulumFast R Ltilde K_e (pendulumXiEq R K_e x u) x u δ 0 =
      pendulumXiEq R K_e x u 0
    rw [pendulumFast_apply_zero, pendulumXiEq_apply_zero]
    field_simp [hR.ne', hLtilde_pos.ne']
    ring
  · have hcoord :
        (pendulumFast R Ltilde K_e ξ x u δ - pendulumXiEq R K_e x u) 0 =
          α * (ξ - pendulumXiEq R K_e x u) 0 := by
      rw [PiLp.sub_apply, PiLp.sub_apply, pendulumFast_apply_zero, pendulumXiEq_apply_zero]
      dsimp [α]
      field_simp [hR.ne', hLtilde_pos.ne']
      ring
    have hnorm_next :
        ‖pendulumFast R Ltilde K_e ξ x u δ - pendulumXiEq R K_e x u‖ ^ 2 =
          α ^ 2 * ‖ξ - pendulumXiEq R K_e x u‖ ^ 2 := by
      rw [norm_fin1_eq_abs, norm_fin1_eq_abs, hcoord, abs_mul, mul_pow, sq_abs, sq_abs]
    dsimp only
    rw [hnorm_next]
    nlinarith [sq_nonneg ‖ξ - pendulumXiEq R K_e x u‖]

/-- For every `R > 0` and `Ltilde > R / 2`, the fast equilibrium `pendulumXiEq R K_e x u` is
discrete-time globally exponentially stable on `Set.univ` under `pendulumFast R Ltilde K_e`
uniformly in `(x, u)` and `δ > 0`. -/
theorem pendulum_fastSubsystem_ges {R Ltilde K_e : ℝ}
    (hR : 0 < R) (hLtilde : R / 2 < Ltilde)
    (x : EuclideanSpace ℝ (Fin 2)) (u : EuclideanSpace ℝ (Fin 1)) {δ : ℝ} (hδ : 0 < δ) :
    Dynamics.IsDiscreteGloballyExpStableIn
      (fun ξ ↦ pendulumFast R Ltilde K_e ξ x u δ) Set.univ (pendulumXiEq R K_e x u) := by
  have hPlant : IsSlowFastPlant (pendulumSlow 1 1 1 1 1 1) (pendulumFast R Ltilde K_e)
      Set.univ Set.univ Set.univ (δ + 1) (1 / 1)
      (max |1 - R / Ltilde| (max (K_e / Ltilde) (1 / Ltilde))) :=
    pendulum_isSlowFastPlant zero_lt_one (lt_trans (half_pos hR) hLtilde) zero_lt_one (by linarith)
  have hFast := pendulum_hasExpStableFastManifold (K_e := K_e) (δbar₂ := δ + 1)
    hR hLtilde (by linarith)
  exact isDiscreteGloballyExpStableIn_fastSubsystem hPlant hFast trivial trivial ⟨hδ, by linarith⟩

/-- In the sum norm `‖x₁ - x₂‖ + ‖u₁ - u₂‖`, `pendulumXiEq R K_e` is Lipschitz with constant
`max 1 K_e / R`. -/
theorem pendulum_xiEq_sum_norm_lipschitz {R K_e : ℝ} (hR : 0 < R) (hKe : 0 ≤ K_e)
    (x₁ x₂ : EuclideanSpace ℝ (Fin 2)) (u₁ u₂ : EuclideanSpace ℝ (Fin 1)) :
    ‖pendulumXiEq R K_e x₁ u₁ - pendulumXiEq R K_e x₂ u₂‖ ≤
      (max 1 K_e / R) * (‖x₁ - x₂‖ + ‖u₁ - u₂‖) := by
  have hdiff :
      ‖pendulumXiEq R K_e x₁ u₁ - pendulumXiEq R K_e x₂ u₂‖ =
        (1 / R) * |(-K_e) * (x₁ 1 - x₂ 1) + (u₁ 0 - u₂ 0)| := by
    rw [norm_fin1_eq_abs]
    simp only [PiLp.sub_apply, pendulumXiEq_apply_zero]
    have hid : (1 / R) * (-K_e * x₁ 1 + u₁ 0) - (1 / R) * (-K_e * x₂ 1 + u₂ 0) =
        (1 / R) * ((-K_e) * (x₁ 1 - x₂ 1) + (u₁ 0 - u₂ 0)) := by ring
    rw [hid, abs_mul, abs_of_pos (div_pos zero_lt_one hR)]
  have htri : |(-K_e) * (x₁ 1 - x₂ 1) + (u₁ 0 - u₂ 0)| ≤
      K_e * |(x₁ - x₂) 1| + |(u₁ - u₂) 0| := by
    have ha := abs_add_le ((-K_e) * (x₁ 1 - x₂ 1)) (u₁ 0 - u₂ 0)
    rwa [abs_mul, abs_neg, abs_of_nonneg hKe] at ha
  have hx1 : |(x₁ - x₂) 1| ≤ ‖x₁ - x₂‖ := abs_coord_le_norm_fin2 (x₁ - x₂) 1
  have hu0 : |(u₁ - u₂) 0| = ‖u₁ - u₂‖ := (norm_fin1_eq_abs (u₁ - u₂)).symm
  have hKe_le : K_e ≤ max 1 K_e := le_max_right _ _
  have h1_le : (1 : ℝ) ≤ max 1 K_e := le_max_left _ _
  calc
    ‖pendulumXiEq R K_e x₁ u₁ - pendulumXiEq R K_e x₂ u₂‖
        = (1 / R) * |(-K_e) * (x₁ 1 - x₂ 1) + (u₁ 0 - u₂ 0)| := hdiff
    _ ≤ (1 / R) * (K_e * ‖x₁ - x₂‖ + ‖u₁ - u₂‖) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          nlinarith [htri, hx1, hu0]
    _ ≤ (1 / R) * (max 1 K_e * ‖x₁ - x₂‖ + max 1 K_e * ‖u₁ - u₂‖) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact add_le_add
            (mul_le_mul_of_nonneg_right hKe_le (norm_nonneg _))
            (by simpa only [one_mul] using mul_le_mul_of_nonneg_right h1_le (norm_nonneg _))
    _ = (max 1 K_e / R) * (‖x₁ - x₂‖ + ‖u₁ - u₂‖) := by ring

/-- Concrete counterexample at `K_e = R = 1` showing that `max 1 K_e / R` is strictly smaller than
the Lipschitz constant of `pendulumXiEq` with respect to the Euclidean product norm
`‖(x₁ - x₂, u₁ - u₂)‖`. -/
theorem not_pendulum_xiEq_euclidean_lipschitz_max :
    ¬ (∀ x₁ x₂ : EuclideanSpace ℝ (Fin 2), ∀ u₁ u₂ : EuclideanSpace ℝ (Fin 1),
      ‖pendulumXiEq 1 1 x₁ u₁ - pendulumXiEq 1 1 x₂ u₂‖ ≤
        (max (1 : ℝ) 1 / 1) * ‖WithLp.toLp 2 (x₁ - x₂, u₁ - u₂)‖) := by
  intro h
  let x₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 fun i : Fin 2 ↦ if i = 0 then 0 else 1
  let u₁ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ : Fin 1 ↦ -1
  have hspec := h x₁ 0 u₁ 0
  have hlhs : ‖pendulumXiEq 1 1 x₁ u₁ - pendulumXiEq 1 1 0 0‖ = 2 := by
    rw [norm_fin1_eq_abs]
    simp [x₁, u₁, pendulumXiEq_apply_zero]
    norm_num
  have hrhs : ‖WithLp.toLp 2 (x₁ - (0 : EuclideanSpace ℝ (Fin 2)),
      u₁ - (0 : EuclideanSpace ℝ (Fin 1)))‖ = Real.sqrt 2 := by
    have hsq : ‖WithLp.toLp 2 (x₁ - (0 : EuclideanSpace ℝ (Fin 2)),
        u₁ - (0 : EuclideanSpace ℝ (Fin 1)))‖ ^ 2 = 2 := by
      rw [WithLp.prod_norm_sq_eq_of_L2]
      simp only [sub_zero, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, Finset.univ_unique,
        Fin.default_eq_zero, Finset.sum_singleton]
      simp [x₁, u₁]
      norm_num
    have hsq2 : ‖WithLp.toLp 2 (x₁ - (0 : EuclideanSpace ℝ (Fin 2)),
        u₁ - (0 : EuclideanSpace ℝ (Fin 1)))‖ ^ 2 = (Real.sqrt 2) ^ 2 := by
      rw [hsq, Real.sq_sqrt (by norm_num)]
    exact le_antisymm
      (le_of_sq_le_sq hsq2.le (by positivity))
      (le_of_sq_le_sq hsq2.symm.le (norm_nonneg _))
  rw [hlhs, hrhs] at hspec
  have hmax : (max (1 : ℝ) 1 / 1) = 1 := by norm_num
  rw [hmax, one_mul] at hspec
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  nlinarith [Real.sqrt_nonneg 2]

/-- Explicit reduced-order dynamics `reducedMap` of the DC-motor actuated pendulum. -/
theorem pendulum_reducedMap_eq {m l J g β R K_e K_t : ℝ} (hR : R ≠ 0)
    (x : EuclideanSpace ℝ (Fin 2)) (u : EuclideanSpace ℝ (Fin 1)) (δ : ℝ) :
    reducedMap (pendulumSlow m l J g β K_t) (pendulumXiEq R K_e) x u δ =
      WithLp.toLp 2 fun i : Fin 2 ↦
        if i = 0 then x 0 + δ * x 1
        else x 1 + δ * (-(m * g * l / J) * Real.sin (x 0) -
          ((β * R + K_t * K_e) / (J * R)) * x 1 + (K_t / (J * R)) * u 0) := by
  ext i
  fin_cases i
  · simp [pendulumSlow_zero]
  · rw [reducedMap_def]
    change pendulumSlow m l J g β K_t x (pendulumXiEq R K_e x u) u δ 1 =
      x 1 + δ * (-(m * g * l / J) * Real.sin (x 0) -
        ((β * R + K_t * K_e) / (J * R)) * x 1 + (K_t / (J * R)) * u 0)
    rw [pendulumSlow_one, pendulumXiEq_apply_zero]
    field_simp [hR]
    ring

/-- Reduced-order pendulum dynamics specialized to point-mass inertia `J = m * l ^ 2`. -/
theorem pendulum_reducedMap_eq_inertia_ml2 {m l J g β R K_e K_t : ℝ}
    (hJ : J = m * l ^ 2) (hm : m ≠ 0) (hl : l ≠ 0) (hR : R ≠ 0)
    (x : EuclideanSpace ℝ (Fin 2)) (u : EuclideanSpace ℝ (Fin 1)) (δ : ℝ) :
    reducedMap (pendulumSlow m l J g β K_t) (pendulumXiEq R K_e) x u δ =
      WithLp.toLp 2 fun i : Fin 2 ↦
        if i = 0 then x 0 + δ * x 1
        else x 1 + δ * (-(g / l) * Real.sin (x 0) -
          ((β * R + K_t * K_e) / (m * l ^ 2 * R)) * x 1 + (K_t / (m * l ^ 2 * R)) * u 0) := by
  rw [pendulum_reducedMap_eq hR x u δ]
  ext i
  fin_cases i
  · rfl
  · simp only [Fin.isValue]
    rw [hJ]
    field_simp [hm, hl, hR]

/-- Quadratic MPC stage cost `x^T diag(100, 0.1) x + 0.01 u^2` for the actuated pendulum
benchmark. -/
noncomputable def pendulumStageCost (x : EuclideanSpace ℝ (Fin 2))
    (u : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  100 * (x 0) ^ 2 + (1 / 10 : ℝ) * (x 1) ^ 2 + (1 / 100 : ℝ) * (u 0) ^ 2

/-- Definitional equality for `Papers.arxiv_2511_19336.pendulumStageCost`. -/
theorem pendulumStageCost_def (x : EuclideanSpace ℝ (Fin 2)) (u : EuclideanSpace ℝ (Fin 1)) :
    pendulumStageCost x u =
      100 * (x 0) ^ 2 + (1 / 10 : ℝ) * (x 1) ^ 2 + (1 / 100 : ℝ) * (u 0) ^ 2 := rfl

/-- Quadratic MPC terminal cost `x^T diag(100, 0.1) x` for the actuated pendulum benchmark. -/
noncomputable def pendulumTermCost (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  100 * (x 0) ^ 2 + (1 / 10 : ℝ) * (x 1) ^ 2

/-- Definitional equality for `Papers.arxiv_2511_19336.pendulumTermCost`. -/
theorem pendulumTermCost_def (x : EuclideanSpace ℝ (Fin 2)) :
    pendulumTermCost x = 100 * (x 0) ^ 2 + (1 / 10 : ℝ) * (x 1) ^ 2 := rfl

/-- Voltage saturation constraint set `{u ∈ ℝ | |u| ≤ 12}` for the actuated pendulum benchmark. -/
def pendulumInputSet : Set (EuclideanSpace ℝ (Fin 1)) :=
  {u | |u 0| ≤ 12}

/-- Definitional equality for `Papers.arxiv_2511_19336.pendulumInputSet`. -/
theorem pendulumInputSet_def : pendulumInputSet = {u : EuclideanSpace ℝ (Fin 1) | |u 0| ≤ 12} :=
  rfl

@[simp, grind =]
theorem mem_pendulumInputSet_iff {u : EuclideanSpace ℝ (Fin 1)} :
    u ∈ pendulumInputSet ↔ |u 0| ≤ 12 := Iff.rfl

/-- Verification that the actuated pendulum physical benchmark parameters (`l = 1.0`, `m = 0.5`,
`β = 0.5`, `J = 0.5`, `K_t = 0.4`, `K_e = 0.4`, `R = 0.6`, `Ltilde = 1.0`) satisfy all positivity,
inertia (`J = m * l ^ 2`), and fast stability (`Ltilde > R / 2`) conditions. -/
theorem pendulumTableOne_valid :
    let m : ℝ := 0.5
    let l : ℝ := 1.0
    let β : ℝ := 0.5
    let J : ℝ := 0.5
    let K_t : ℝ := 0.4
    let K_e : ℝ := 0.4
    let R : ℝ := 0.6
    let Ltilde : ℝ := 1.0
    0 < m ∧ 0 < l ∧ 0 < β ∧ 0 < J ∧ 0 < K_t ∧ 0 < K_e ∧ 0 < R ∧ 0 < Ltilde ∧
      J = m * l ^ 2 ∧ R / 2 < Ltilde := by
  norm_num

end DiscretizedPendulum

end Papers.arxiv_2511_19336
