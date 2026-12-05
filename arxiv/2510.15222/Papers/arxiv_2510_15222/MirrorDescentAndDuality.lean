module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gabriel Nixon Raj, "Stress-Aware Learning
   under KL Drift via Trust-Decayed Mirror Descent", arXiv:2510.15222 (v1),
   https://arxiv.org/abs/2510.15222v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Geometry.Convex.ConvexSpace.Barycenter
public import Papers.arxiv_2510_15222.SetupAndFragility

import PaperLib.InformationTheory.KullbackLeibler.ExponentialWeights

/-!
# Trust-Decayed Mirror Descent, Fenchel-Dual Bridge, and Regret Bounds

Formalizes Sections 4–5 and Appendix B of `arXiv:2510.15222v1`:
- Closed-form TD-MD update `tdmdStep` and trajectory `tdmdTrajectory`.
- Fenchel-dual equivalence (`tiltedPosteriorObj_eq_add_discreteKLDiv`, `tdmdStep_isMinOn`,
  `existsUnique_tdmdStep_minimizer`), variational trajectory coincidence
  and bound transfer (`belief_posterior_eq_tdmdTrajectory`, `bound_transfer_belief_to_tdmd`),
  and `tdmdStep` fragility control (`tdmdStep_fragility_control`
  with explicit `O(η_t)` discretization error under pre-step `g_t ∈ ∂f(x_t)`, linear-loss variant
  `tdmdStep_fragility_control_linear`, and counterexample
  `erratum_fragility_control_preStep_needs_step_error`).
- One-step KL bound (`discreteKLDiv_self_tdmdStep_le`), finite Pinsker bounds
  (`l1_sub_discreteKLDiv_le`, `l1_sub_tdmdStep_le`), three-point identity
  (`tdmdStep_three_point_eq`), one-step inequality (`tdmdStep_one_step_ineq`, `\eqref{eq:mdi}`),
  static-comparator bounds (`tdmd_static_regret_le`, `tdmd_static_regret_sqrtT`), unconditional
  dynamic regret with path length (`tdmd_dynamic_regret_with_path_length`), reusable single-switch
  lower bounds (`tdmd_single_switch_loss_regret_lb`, `tdmd_single_switch_regret_lb`), and
  counterexample `tdmd_dynamic_regret_counterexample` to `\label{thm:tdmd-regret}`.

## Main declarations

- `tdmdPartition`, `tdmdStep`, `tdmdTrajectory`, `uniformSimplex`
- `tiltedPosteriorObj`, `tiltedPosteriorObj_eq_add_discreteKLDiv`, `tdmdStep_isMinOn`,
  `existsUnique_tdmdStep_minimizer`, `belief_posterior_eq_tdmdTrajectory`,
  `bound_transfer_belief_to_tdmd`, `tdmdStep_fragility_control`,
  `tdmdStep_fragility_control_linear`, `erratum_fragility_control_preStep_needs_step_error`
- `discreteKLDiv_self_tdmdStep_le`, `l1_sub_discreteKLDiv_le`, `l1_sub_tdmdStep_le`,
  `tdmdStep_three_point_eq`, `tdmdStep_one_step_ineq`
- `tdmd_static_regret_le`, `sum_klDrift_le_sqrt_two_mul_pathLength`, `sum_lam_klDrift_eq`,
  `sum_lam_sq_mul_klDrift_eq`, `tdmd_dynamic_regret_with_path_length`, `tdmd_static_regret_sqrtT`,
  `tdmd_single_switch_loss_regret_lb`, `tdmd_single_switch_regret_lb`,
  `tdmd_dynamic_regret_counterexample`

## Source correspondence

- `\label{def:td-md}`, `\label{thm:tdmd-regret}` (refuted): Section 4.
- `\label{thm:bridge}`, `\label{cor:bound-transfer}`: Section 5.
- `\label{thm:fragility-control}`, `\label{app:fragility-control}`: Section 3 / Appendix A via
  `\label{def:td-md}` and `\label{thm:bridge}`.
- `\label{app:full-tdmd-regret}`: Appendix B.

## Formalization Notes

- For `tdmdStep_fragility_control`, under the pre-step subgradient `g_t ∈ ∂f(x_t)` used in
  `\label{def:td-md}` together with Assumption 1 (`G`-`ℓ₁`-Lipschitzness and `‖g_t‖_∞ ≤ G`), the
  update `x_{t+1} = tdmdStep x_t g_t σ_t η_t λ_t` satisfies fragility control with an explicit
  step-discretization residual `2 η_t G (G + λ_t B)`. When the expected loss is linear
  (`tdmdStep_fragility_control_linear`), this residual vanishes; without linearity or the `O(η_t)`
  residual, `erratum_fragility_control_preStep_needs_step_error` constructs a `1`-`ℓ₁`-Lipschitz
  convex loss (`ell x _ = |x_0 - 1 / 2|`) satisfying all standing and pre-step subgradient
  hypotheses where `KL(x⋆ ‖ x_t) / η_t < Frag_0(x_{t+1}, D)`.
- In Appendix B (`\label{app:full-tdmd-regret}`, `main.tex:908, 945-952`), the proof claims that
  negative entropy `ψ` is `1`-smooth on the boundary of `Δ_d` and that `G`-Lipschitz convexity
  alone implies `‖x⋆_t - x⋆_{t-1}‖_1 ≤ c G⁻¹ (f_t(x⋆_{t-1}) - f_t(x⋆_t))` (false for `f_t ≡ 0`).
  Moreover, Theorem 2 (`\label{thm:tdmd-regret}`, `main.tex:243-256`) is false as stated under all
  standing hypotheses: for every `G > 0`, `tdmd_dynamic_regret_counterexample` builds a two-expert
  `[0, min 1 G]`-bounded linear loss sequence with a single switch (`S_T ≤ 1`) whose TD-MD dynamic
  regret is `Ω(T)` while the claimed bound is `O(√T)`. Valid static and path-length bounds appear
  in `tdmd_static_regret_le`, `tdmd_static_regret_sqrtT`, and
  `tdmd_dynamic_regret_with_path_length`; see `ErrataWitnesses.lean` and `README.md`.
-/

public section

open Convexity Filter InformationTheory MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal

namespace Papers.arxiv_2510_15222

/-! ### Section 4: TD-MD update and trajectory on the simplex -/

/-- Normalizing partition sum `Z = ∑_j x_j exp(-η (g_j + λ σ_j))` for the TD-MD simplex update. -/
@[expose] noncomputable def tdmdPartition {d : ℕ} (x : StdSimplex ℝ (Fin d))
    (g σ : Fin d → ℝ) (η lam : ℝ) : ℝ :=
  ∑ j : Fin d, x.weights j * Real.exp (-η * (g j + lam * σ j))

/-- Unfolding lemma for `tdmdPartition`. -/
theorem tdmdPartition_def {d : ℕ} (x : StdSimplex ℝ (Fin d)) (g σ : Fin d → ℝ) (η lam : ℝ) :
    tdmdPartition x g σ η lam = ∑ j : Fin d, x.weights j * Real.exp (-η * (g j + lam * σ j)) :=
  rfl

/-- Positivity of the TD-MD partition sum for every element `x` of `StdSimplex ℝ (Fin d)`. -/
theorem tdmdPartition_pos {d : ℕ} (x : StdSimplex ℝ (Fin d))
    (g σ : Fin d → ℝ) (η lam : ℝ) : 0 < tdmdPartition x g σ η lam := by
  have hsum_pos : 0 < ∑ j : Fin d, x.weights j := by rw [x.total_of_fintype]; exact zero_lt_one
  obtain ⟨j₀, _, hj₀⟩ := (Finset.sum_pos_iff_of_nonneg fun j _ ↦ x.weights_nonneg j).mp hsum_pos
  exact Finset.sum_pos' (fun j _ ↦ mul_nonneg (x.weights_nonneg j) (Real.exp_pos _).le)
    ⟨j₀, Finset.mem_univ j₀, mul_pos hj₀ (Real.exp_pos _)⟩

/-- Definition 3: closed-form trust-decayed mirror-descent update
`x_{t+1, i} = x_{t, i} exp(-η (g_{t, i} + λ_t σ_{t, i})) / Z` on `StdSimplex ℝ (Fin d)`. -/
@[expose] noncomputable def tdmdStep {d : ℕ} (x : StdSimplex ℝ (Fin d))
    (g σ : Fin d → ℝ) (η lam : ℝ) : StdSimplex ℝ (Fin d) where
  weights := Finsupp.equivFunOnFinite.symm fun i : Fin d ↦
    x.weights i * Real.exp (-η * (g i + lam * σ i)) / tdmdPartition x g σ η lam
  nonneg i := by
    simp only [Finsupp.equivFunOnFinite_symm_apply_apply]
    exact div_nonneg (mul_nonneg (x.weights_nonneg i) (Real.exp_pos _).le)
      (tdmdPartition_pos x g σ η lam).le
  total := by
    rw [Finsupp.sum_fintype _ _ (by simp)]
    simp only [Finsupp.equivFunOnFinite_symm_apply_apply, ← Finset.sum_div]
    exact div_self (tdmdPartition_pos x g σ η lam).ne'

/-- Coordinate evaluation of `tdmdStep`. -/
theorem tdmdStep_weights_apply {d : ℕ} (x : StdSimplex ℝ (Fin d))
    (g σ : Fin d → ℝ) (η lam : ℝ) (i : Fin d) :
    (tdmdStep x g σ η lam).weights i =
      x.weights i * Real.exp (-η * (g i + lam * σ i)) / tdmdPartition x g σ η lam :=
  Finsupp.equivFunOnFinite_symm_apply_apply _ i

/-- At step size `η = 0`, `tdmdStep` leaves `x` unchanged. -/
@[simp]
theorem tdmdStep_zero_step {d : ℕ} (x : StdSimplex ℝ (Fin d)) (g σ : Fin d → ℝ) (lam : ℝ) :
    tdmdStep x g σ 0 lam = x := by
  ext i; simp [tdmdStep_weights_apply, tdmdPartition, x.total_of_fintype]

/-- Strict positivity invariance of `tdmdStep` when all coordinates of `x` are positive. -/
theorem tdmdStep_weights_pos {d : ℕ} {x : StdSimplex ℝ (Fin d)}
    (hx : ∀ i : Fin d, 0 < x.weights i) (g σ : Fin d → ℝ) (η lam : ℝ) (i : Fin d) :
    0 < (tdmdStep x g σ η lam).weights i := by
  rw [tdmdStep_weights_apply]
  exact div_pos (mul_pos (hx i) (Real.exp_pos _)) (tdmdPartition_pos x g σ η lam)

/-- Multi-round TD-MD trajectory `x_0, x_1, ...` starting from `x₀ : StdSimplex ℝ (Fin d)`. -/
@[expose] noncomputable def tdmdTrajectory {d : ℕ} (x₀ : StdSimplex ℝ (Fin d))
    (g σ : ℕ → Fin d → ℝ) (η lam : ℕ → ℝ) : ℕ → StdSimplex ℝ (Fin d)
  | 0 => x₀
  | t + 1 => tdmdStep (tdmdTrajectory x₀ g σ η lam t) (g t) (σ t) (η t) (lam t)

@[simp]
theorem tdmdTrajectory_zero {d : ℕ} (x₀ : StdSimplex ℝ (Fin d))
    (g σ : ℕ → Fin d → ℝ) (η lam : ℕ → ℝ) : tdmdTrajectory x₀ g σ η lam 0 = x₀ := rfl

@[simp]
theorem tdmdTrajectory_succ {d : ℕ} (x₀ : StdSimplex ℝ (Fin d))
    (g σ : ℕ → Fin d → ℝ) (η lam : ℕ → ℝ) (t : ℕ) :
    tdmdTrajectory x₀ g σ η lam (t + 1) =
      tdmdStep (tdmdTrajectory x₀ g σ η lam t) (g t) (σ t) (η t) (lam t) := rfl

theorem tdmdTrajectory_weights_pos {d : ℕ} {x₀ : StdSimplex ℝ (Fin d)}
    (hx₀ : ∀ i : Fin d, 0 < x₀.weights i) (g σ : ℕ → Fin d → ℝ) (η lam : ℕ → ℝ)
    (t : ℕ) (i : Fin d) : 0 < (tdmdTrajectory x₀ g σ η lam t).weights i := by
  induction t generalizing i with
  | zero => exact hx₀ i
  | succ t ih => exact tdmdStep_weights_pos ih (g t) (σ t) (η t) (lam t) i

/-- Uniform distribution `(1 / d, ..., 1 / d)` on `Fin d` (`[NeZero d]`). -/
noncomputable abbrev uniformSimplex (d : ℕ) [NeZero d] : StdSimplex ℝ (Fin d) :=
  Convexity.StdSimplex.barycenter

theorem uniformSimplex_weights_apply (d : ℕ) [NeZero d] (i : Fin d) :
    (uniformSimplex d).weights i = (1 : ℝ) / (d : ℝ) := by
  rw [Convexity.StdSimplex.weights_barycenter_apply, Fintype.card_fin, inv_eq_one_div]

theorem uniformSimplex_weights_pos (d : ℕ) [NeZero d] (i : Fin d) :
    0 < (uniformSimplex d).weights i := by
  rw [uniformSimplex_weights_apply]
  have : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne d))
  positivity

/-! ### Section 5.1: Fenchel-dual bridge on the simplex -/

/-- Tilted posterior variational objective
`Φ(q) = ∑_i (ℓ_i + λ σ_i) q_i + (1 / η) discreteKLDiv q P` on `StdSimplex ℝ (Fin d)`. -/
@[expose] noncomputable def tiltedPosteriorObj {d : ℕ} (P : StdSimplex ℝ (Fin d))
    (ell σ : Fin d → ℝ) (η lam : ℝ) (q : StdSimplex ℝ (Fin d)) : ℝ :=
  (∑ i : Fin d, (ell i + lam * σ i) * q.weights i) +
    (1 / η) * discreteKLDiv q.weights P.weights

theorem tiltedPosteriorObj_def {d : ℕ} (P : StdSimplex ℝ (Fin d))
    (ell σ : Fin d → ℝ) (η lam : ℝ) (q : StdSimplex ℝ (Fin d)) :
    tiltedPosteriorObj P ell σ η lam q =
      (∑ i : Fin d, (ell i + lam * σ i) * q.weights i) +
        (1 / η) * discreteKLDiv q.weights P.weights := rfl

/-- Exact variational decomposition of `tiltedPosteriorObj`: for `∀ i, 0 < P_i` and `η > 0`,
`Φ(q) = -log Z / η + (1 / η) discreteKLDiv q (tdmdStep P ℓ σ η λ)`. -/
theorem tiltedPosteriorObj_eq_add_discreteKLDiv {d : ℕ} {P : StdSimplex ℝ (Fin d)}
    (hP : ∀ i : Fin d, 0 < P.weights i) (ell σ : Fin d → ℝ) {η : ℝ} (hη : 0 < η) (lam : ℝ)
    (q : StdSimplex ℝ (Fin d)) :
    tiltedPosteriorObj P ell σ η lam q =
      -Real.log (tdmdPartition P ell σ η lam) / η +
        (1 / η) * discreteKLDiv q.weights (tdmdStep P ell σ η lam).weights := by
  let p := tdmdStep P ell σ η lam; let Z := tdmdPartition P ell σ η lam
  have hZ := tdmdPartition_pos P ell σ η lam
  have hcoord : ∀ i : Fin d, η * ((ell i + lam * σ i) * q.weights i) +
      q.weights i * Real.log (q.weights i / P.weights i) =
      q.weights i * Real.log (q.weights i / p.weights i) - q.weights i * Real.log Z := fun i ↦ by
    by_cases hqi : q.weights i = 0
    · simp [hqi]
    · have hqi_pos : 0 < q.weights i := lt_of_le_of_ne (q.weights_nonneg i) (Ne.symm hqi)
      have hpi_pos := tdmdStep_weights_pos hP ell σ η lam i
      have hlog_pi : Real.log (p.weights i) =
          Real.log (P.weights i) + (-η * (ell i + lam * σ i)) - Real.log Z := by
        rw [tdmdStep_weights_apply, Real.log_div (mul_pos (hP i) (Real.exp_pos _)).ne' hZ.ne',
          Real.log_mul (hP i).ne' (Real.exp_pos _).ne', Real.log_exp]
      rw [Real.log_div hqi_pos.ne' (hP i).ne', Real.log_div hqi_pos.ne' hpi_pos.ne', hlog_pi]; ring
  have hsum : η * (∑ i : Fin d, (ell i + lam * σ i) * q.weights i) +
      discreteKLDiv q.weights P.weights = discreteKLDiv q.weights p.weights - Real.log Z := by
    rw [discreteKLDiv_eq_sum, discreteKLDiv_eq_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    rw [← show ∑ i : Fin d, (q.weights i * Real.log (q.weights i / p.weights i) -
        q.weights i * Real.log Z) =
        (∑ i : Fin d, q.weights i * Real.log (q.weights i / p.weights i)) - Real.log Z by
      rw [Finset.sum_sub_distrib, ← Finset.sum_mul, q.total_of_fintype, one_mul]]
    exact Finset.sum_congr rfl fun i _ ↦ hcoord i
  rw [tiltedPosteriorObj_def, show (∑ i : Fin d, (ell i + lam * σ i) * q.weights i) +
      (1 / η) * discreteKLDiv q.weights P.weights =
      (η * (∑ i : Fin d, (ell i + lam * σ i) * q.weights i) +
        discreteKLDiv q.weights P.weights) / η by field_simp [hη.ne'], hsum]
  field_simp [hη.ne']; ring

/-- Theorem 3: `tdmdStep P ℓ σ η λ` minimizes `tiltedPosteriorObj P ℓ σ η λ`
over `StdSimplex ℝ (Fin d)`. -/
theorem tdmdStep_isMinOn {d : ℕ} {P : StdSimplex ℝ (Fin d)}
    (hP : ∀ i : Fin d, 0 < P.weights i) (ell σ : Fin d → ℝ) {η : ℝ} (hη : 0 < η) (lam : ℝ) :
    IsMinOn (tiltedPosteriorObj P ell σ η lam) Set.univ (tdmdStep P ell σ η lam) := by
  intro q _; change tiltedPosteriorObj P ell σ η lam _ ≤ tiltedPosteriorObj P ell σ η lam q
  rw [tiltedPosteriorObj_eq_add_discreteKLDiv hP ell σ hη lam (tdmdStep P ell σ η lam),
    tiltedPosteriorObj_eq_add_discreteKLDiv hP ell σ hη lam q, discreteKLDiv_self, mul_zero,
    add_zero]
  have hkl : 0 ≤ discreteKLDiv q.weights (tdmdStep P ell σ η lam).weights :=
    discreteKLDiv_nonneg q.weights_nonneg (fun i ↦ (tdmdStep P ell σ η lam).weights_nonneg i)
      q.total_of_fintype (tdmdStep P ell σ η lam).total_of_fintype
      fun i hi ↦ absurd hi (tdmdStep_weights_pos hP ell σ η lam i).ne'
  linarith [mul_nonneg (one_div_nonneg.mpr hη.le) hkl]

private lemma real_sub_le_mul_log_div {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) :
    a - b ≤ a * Real.log (a / b) := by
  by_cases ha0 : a = 0
  · simp only [ha0, zero_sub, zero_mul]; exact neg_nonpos.mpr hb.le
  · have hap : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
    have hlog := Real.log_le_sub_one_of_pos (div_pos hb hap)
    rw [Real.log_div hb.ne' hap.ne'] at hlog
    have hlog' : -Real.log (a / b) ≤ b / a - 1 := by
      rw [Real.log_div hap.ne' hb.ne']; linarith
    have hm := mul_le_mul_of_nonneg_left hlog' hap.le
    rw [mul_sub, mul_div_cancel₀ _ hap.ne', mul_one] at hm; linarith

/-- Theorem 3 (`\label{thm:bridge}`, uniqueness): `tdmdStep P ℓ σ η λ` is the unique minimizer of
the tilted posterior objective `tiltedPosteriorObj P ℓ σ η λ` on `StdSimplex ℝ (Fin d)`. -/
theorem existsUnique_tdmdStep_minimizer {d : ℕ} {P : StdSimplex ℝ (Fin d)}
    (hP : ∀ i : Fin d, 0 < P.weights i) (ell σ : Fin d → ℝ) {η : ℝ} (hη : 0 < η) (lam : ℝ) :
    ∃! q : StdSimplex ℝ (Fin d), IsMinOn (tiltedPosteriorObj P ell σ η lam) Set.univ q := by
  refine ⟨tdmdStep P ell σ η lam, tdmdStep_isMinOn hP ell σ hη lam, fun q hq ↦ ?_⟩
  have hle : tiltedPosteriorObj P ell σ η lam q ≤
      tiltedPosteriorObj P ell σ η lam (tdmdStep P ell σ η lam) := hq trivial
  rw [tiltedPosteriorObj_eq_add_discreteKLDiv hP ell σ hη lam q,
    tiltedPosteriorObj_eq_add_discreteKLDiv hP ell σ hη lam (tdmdStep P ell σ η lam),
    discreteKLDiv_self, mul_zero, add_zero] at hle
  have hkl_nonpos := nonpos_of_mul_nonpos_right (by linarith) (one_div_pos.mpr hη)
  ext i; by_contra hne
  have hstrict_i : q.weights i - (tdmdStep P ell σ η lam).weights i <
      q.weights i * Real.log (q.weights i / (tdmdStep P ell σ η lam).weights i) := by
    have hpi := tdmdStep_weights_pos hP ell σ η lam i
    by_cases hqi : q.weights i = 0
    · simp only [hqi, zero_sub, zero_mul, neg_lt_zero]; exact hpi
    · have hqi_pos : 0 < q.weights i := lt_of_le_of_ne (q.weights_nonneg i) (Ne.symm hqi)
      have hlog := Real.log_lt_sub_one_of_pos (div_pos hpi hqi_pos)
        (by rw [ne_eq, div_eq_one_iff_eq hqi_pos.ne']; exact Ne.symm hne)
      rw [Real.log_div hpi.ne' hqi_pos.ne'] at hlog
      have hlog' : -Real.log (q.weights i / (tdmdStep P ell σ η lam).weights i) <
          (tdmdStep P ell σ η lam).weights i / q.weights i - 1 := by
        rw [Real.log_div hqi_pos.ne' hpi.ne']; linarith
      have hm := mul_lt_mul_of_pos_left hlog' hqi_pos
      rw [mul_sub, mul_div_cancel₀ _ hqi_pos.ne', mul_one] at hm; linarith
  have hsum_gt : ∑ j : Fin d, (q.weights j - (tdmdStep P ell σ η lam).weights j) <
      discreteKLDiv q.weights (tdmdStep P ell σ η lam).weights := by
    rw [discreteKLDiv_eq_sum]
    exact Finset.sum_lt_sum (fun j _ ↦ real_sub_le_mul_log_div (q.weights_nonneg j)
      (tdmdStep_weights_pos hP ell σ η lam j)) ⟨i, Finset.mem_univ i, hstrict_i⟩
  rw [Finset.sum_sub_distrib, q.total_of_fintype, (tdmdStep P ell σ η lam).total_of_fintype,
    sub_self] at hsum_gt
  linarith

/-- Variational trajectory coincidence: any belief-space posterior trajectory `P` initialized at
`P 0 = x₀` (with `∀ i, 0 < x₀.weights i`) whose updates `P (t + 1)` minimize
`tiltedPosteriorObj (P t) (ell t) (σ t) (η t) (lam t)` with `ell t = g t` and `0 < η t`
coincides with `tdmdTrajectory x₀ g σ η lam` at every round `t`. -/
theorem belief_posterior_eq_tdmdTrajectory {d : ℕ} {x₀ : StdSimplex ℝ (Fin d)}
    (hx₀ : ∀ i : Fin d, 0 < x₀.weights i) {P : ℕ → StdSimplex ℝ (Fin d)} (hinit : P 0 = x₀)
    {ell g σ : ℕ → Fin d → ℝ} (hgrad : ∀ t : ℕ, ell t = g t) {η lam : ℕ → ℝ}
    (hη : ∀ t : ℕ, 0 < η t)
    (hP_min : ∀ t : ℕ,
      IsMinOn (tiltedPosteriorObj (P t) (ell t) (σ t) (η t) (lam t)) Set.univ (P (t + 1))) :
    ∀ t : ℕ, tdmdTrajectory x₀ g σ η lam t = P t := by
  intro t; induction t with
  | zero => exact hinit.symm
  | succ t ih =>
    have hPt_pos : ∀ i : Fin d, 0 < (P t).weights i := fun i ↦ by
      rw [← ih]; exact tdmdTrajectory_weights_pos hx₀ g σ η lam t i
    obtain ⟨_, _, huniq⟩ := existsUnique_tdmdStep_minimizer hPt_pos (ell t) (σ t) (hη t) (lam t)
    have hstep_eq := (huniq _ (tdmdStep_isMinOn hPt_pos (ell t) (σ t) (hη t) (lam t))).trans
      (huniq _ (hP_min t)).symm
    rw [tdmdTrajectory_succ, ih, ← hgrad t, hstep_eq]

/-- Corollary 2: any belief-space posterior trajectory `P`
initialized at `P 0 = x₀` (with positive initial weights) satisfying the variational update
`P (t + 1) ∈ argmin_{q ∈ Δ_d} tiltedPosteriorObj (P t) (ell t) (σ t) (η t) (lam t)` with
`ell t = g t` and `0 < η t` agrees with `tdmdTrajectory x₀ g σ η lam` and therefore transfers
dynamic regret, fragility, and belief bandwidth verbatim. -/
theorem bound_transfer_belief_to_tdmd {d : ℕ} {𝓩 : Type*} [MeasurableSpace 𝓩]
    {x₀ : StdSimplex ℝ (Fin d)} (hx₀ : ∀ i : Fin d, 0 < x₀.weights i)
    {P : ℕ → StdSimplex ℝ (Fin d)} (hinit : P 0 = x₀)
    {ell g σ : ℕ → Fin d → ℝ} (hgrad : ∀ t : ℕ, ell t = g t)
    {η lam : ℕ → ℝ} (hη : ∀ t : ℕ, 0 < η t)
    (hP_min : ∀ t : ℕ,
      IsMinOn (tiltedPosteriorObj (P t) (ell t) (σ t) (η t) (lam t)) Set.univ (P (t + 1)))
    (T t : ℕ) (f : ℕ → StdSimplex ℝ (Fin d) → ℝ) (xStar : ℕ → StdSimplex ℝ (Fin d))
    (loss : StdSimplex ℝ (Fin d) → 𝓩 → ℝ) (X : Set (StdSimplex ℝ (Fin d)))
    (D : Measure 𝓩) (ε δ : ℝ) :
    tdmdTrajectory x₀ g σ η lam t = P t ∧
    Optimization.dynamicRegret f (tdmdTrajectory x₀ g σ η lam) xStar T =
      Optimization.dynamicRegret f P xStar T ∧
    fragility loss X ε (tdmdTrajectory x₀ g σ η lam t) D = fragility loss X ε (P t) D ∧
    beliefBandwidth loss X δ (tdmdTrajectory x₀ g σ η lam t) D =
      beliefBandwidth loss X δ (P t) D := by
  have htraj : tdmdTrajectory x₀ g σ η lam = P :=
    funext (belief_posterior_eq_tdmdTrajectory hx₀ hinit hgrad hη hP_min)
  rw [htraj]
  exact ⟨rfl, rfl, rfl, rfl⟩

example (T t : ℕ) (f : ℕ → StdSimplex ℝ (Fin 2) → ℝ) (xStar : ℕ → StdSimplex ℝ (Fin 2))
    (loss : StdSimplex ℝ (Fin 2) → Bool → ℝ) (X : Set (StdSimplex ℝ (Fin 2)))
    (D : Measure Bool) (ε δ : ℝ) :
    ∃ (x₀ : StdSimplex ℝ (Fin 2)) (P : ℕ → StdSimplex ℝ (Fin 2))
      (ell g σ : ℕ → Fin 2 → ℝ) (η lam : ℕ → ℝ),
      (∀ i : Fin 2, 0 < x₀.weights i) ∧ P 0 = x₀ ∧ (∀ r : ℕ, ell r = g r) ∧
      (∀ r : ℕ, 0 < η r) ∧
      (∀ r : ℕ, IsMinOn (tiltedPosteriorObj (P r) (ell r) (σ r) (η r) (lam r)) Set.univ
        (P (r + 1))) ∧
      (tdmdTrajectory x₀ g σ η lam t = P t ∧
        Optimization.dynamicRegret f (tdmdTrajectory x₀ g σ η lam) xStar T =
          Optimization.dynamicRegret f P xStar T ∧
        fragility loss X ε (tdmdTrajectory x₀ g σ η lam t) D = fragility loss X ε (P t) D ∧
        beliefBandwidth loss X δ (tdmdTrajectory x₀ g σ η lam t) D =
          beliefBandwidth loss X δ (P t) D) := by
  let x₀ := uniformSimplex 2
  let g : ℕ → Fin 2 → ℝ := fun _ i ↦ if i = 0 then 1 else 0
  let σ : ℕ → Fin 2 → ℝ := fun _ i ↦ if i = 0 then 0 else 1
  let η : ℕ → ℝ := fun _ ↦ 1; let lam : ℕ → ℝ := fun _ ↦ 1
  let P := tdmdTrajectory x₀ g σ η lam
  have hx₀ := uniformSimplex_weights_pos 2
  have hP_min : ∀ r : ℕ,
      IsMinOn (tiltedPosteriorObj (P r) (g r) (σ r) (η r) (lam r)) Set.univ (P (r + 1)) :=
    fun r ↦ tdmdStep_isMinOn (tdmdTrajectory_weights_pos hx₀ g σ η lam r) (g r) (σ r)
      zero_lt_one (lam r)
  exact ⟨x₀, P, g, g, σ, η, lam, hx₀, rfl, fun _ ↦ rfl, fun _ ↦ zero_lt_one, hP_min,
    bound_transfer_belief_to_tdmd hx₀ rfl (fun _ ↦ rfl) (fun _ ↦ zero_lt_one) hP_min
      T t f xStar loss X D ε δ⟩

/-! ### Appendix B: One-step mirror-descent inequality, Pinsker stability, and regret -/

/-- Exact three-point identity for `tdmdStep` (`\eqref{eq:mdi}` before bounding the quadratic
moment term): for `∀ i, 0 < x_i`, `η > 0`, and any `u : StdSimplex ℝ (Fin d)`,
`∑_i (g_i + λ σ_i)(x_i - u_i) =`
`(discreteKLDiv u x - discreteKLDiv u x_{t+1} + discreteKLDiv x x_{t+1}) / η`. -/
theorem tdmdStep_three_point_eq {d : ℕ} {x : StdSimplex ℝ (Fin d)}
    (hx : ∀ i : Fin d, 0 < x.weights i) (g σ : Fin d → ℝ) {η : ℝ} (hη : 0 < η) (lam : ℝ)
    (u : StdSimplex ℝ (Fin d)) :
    ∑ i : Fin d, (g i + lam * σ i) * (x.weights i - u.weights i) =
      (discreteKLDiv u.weights x.weights -
        discreteKLDiv u.weights (tdmdStep x g σ η lam).weights +
        discreteKLDiv x.weights (tdmdStep x g σ η lam).weights) / η := by
  have h_u := tiltedPosteriorObj_eq_add_discreteKLDiv hx g σ hη lam u
  have h_x := tiltedPosteriorObj_eq_add_discreteKLDiv hx g σ hη lam x
  unfold tiltedPosteriorObj at h_u h_x
  rw [discreteKLDiv_self, mul_zero, add_zero] at h_x
  have hsum : ∑ i : Fin d, (g i + lam * σ i) * (x.weights i - u.weights i) =
      (∑ i : Fin d, (g i + lam * σ i) * x.weights i) -
        ∑ i : Fin d, (g i + lam * σ i) * u.weights i := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hsum, show (discreteKLDiv u.weights x.weights -
      discreteKLDiv u.weights (tdmdStep x g σ η lam).weights +
      discreteKLDiv x.weights (tdmdStep x g σ η lam).weights) / η =
      (1 / η) * discreteKLDiv u.weights x.weights -
        (1 / η) * discreteKLDiv u.weights (tdmdStep x g σ η lam).weights +
        (1 / η) * discreteKLDiv x.weights (tdmdStep x g σ η lam).weights by ring]
  linarith

/-- One-step KL step-size bound: when `|g i + lam * σ i| ≤ M` for all `i`,
`discreteKLDiv x.weights (tdmdStep x g σ η lam).weights ≤ η ^ 2 * M ^ 2 / 2`. -/
theorem discreteKLDiv_self_tdmdStep_le {d : ℕ} (x : StdSimplex ℝ (Fin d))
    (g σ : Fin d → ℝ) (η lam : ℝ) {M : ℝ} (hM : ∀ i : Fin d, |g i + lam * σ i| ≤ M) :
    discreteKLDiv x.weights (tdmdStep x g σ η lam).weights ≤ η ^ 2 * M ^ 2 / 2 := by
  let pmfX : PMF (Fin d) := PMF.ofFintype (fun i : Fin d ↦ ENNReal.ofReal (x.weights i)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ x.weights_nonneg i), x.total_of_fintype,
      ENNReal.ofReal_one])
  have hpmf : ∀ i : Fin d, (pmfX i).toReal = x.weights i := fun i ↦ by
    simp [pmfX, ENNReal.toReal_ofReal (x.weights_nonneg i)]
  let hfun : Fin d → ℝ := fun i ↦ g i + lam * σ i
  have hcgf := log_integral_exp_mul_le_of_ae_abs_le (P := pmfX.toMeasure) (X := hfun) (M := M)
    (measurable_of_finite hfun).aemeasurable (ae_of_all _ hM) (-η)
  have hint_exp : ∫ i, Real.exp (-η * hfun i) ∂pmfX.toMeasure = tdmdPartition x g σ η lam := by
    rw [integral_fintype Integrable.of_finite]
    simp [Measure.real, PMF.toMeasure_apply_fintype, hpmf, tdmdPartition, hfun, mul_comm]
  have hint_lin : ∫ i, hfun i ∂pmfX.toMeasure = ∑ i : Fin d, hfun i * x.weights i := by
    rw [integral_fintype Integrable.of_finite]
    simp [Measure.real, PMF.toMeasure_apply_fintype, hpmf, mul_comm]
  rw [hint_exp, hint_lin] at hcgf
  have hZ := tdmdPartition_pos x g σ η lam
  have hkl_eq : discreteKLDiv x.weights (tdmdStep x g σ η lam).weights =
      η * (∑ i : Fin d, hfun i * x.weights i) + Real.log (tdmdPartition x g σ η lam) := by
    rw [discreteKLDiv_eq_sum]
    have hterm : ∀ i : Fin d,
        x.weights i * Real.log (x.weights i / (tdmdStep x g σ η lam).weights i) =
          η * (hfun i * x.weights i) + x.weights i * Real.log (tdmdPartition x g σ η lam) := by
      intro i; by_cases hxi : x.weights i = 0
      · simp [hxi]
      · have hxi_pos : 0 < x.weights i := lt_of_le_of_ne (x.weights_nonneg i) (Ne.symm hxi)
        have hstep_pos : 0 < (tdmdStep x g σ η lam).weights i := by
          rw [tdmdStep_weights_apply]; exact div_pos (mul_pos hxi_pos (Real.exp_pos _)) hZ
        rw [Real.log_div hxi_pos.ne' hstep_pos.ne', tdmdStep_weights_apply,
          Real.log_div (mul_pos hxi_pos (Real.exp_pos _)).ne' hZ.ne',
          Real.log_mul hxi_pos.ne' (Real.exp_pos _).ne', Real.log_exp]
        dsimp [hfun]; ring
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
      x.total_of_fintype, one_mul]
  linarith [show (-η) ^ 2 * M ^ 2 / 2 = η ^ 2 * M ^ 2 / 2 by ring]

/-- One-step TD-MD inequality (`\eqref{eq:mdi}`, Appendix B line 866): when `|g_i + λ σ_i| ≤ M`
for all `i`,
`∑_i (g_i + λ σ_i)(x_i - u_i) ≤ (discreteKLDiv u x - discreteKLDiv u x_{t+1}) / η + (η / 2) M^2`. -/
theorem tdmdStep_one_step_ineq {d : ℕ} {x : StdSimplex ℝ (Fin d)}
    (hx : ∀ i : Fin d, 0 < x.weights i) (g σ : Fin d → ℝ) {η : ℝ} (hη : 0 < η) (lam : ℝ)
    {M : ℝ} (hM : ∀ i : Fin d, |g i + lam * σ i| ≤ M) (u : StdSimplex ℝ (Fin d)) :
    ∑ i : Fin d, (g i + lam * σ i) * (x.weights i - u.weights i) ≤
      (discreteKLDiv u.weights x.weights -
        discreteKLDiv u.weights (tdmdStep x g σ η lam).weights) / η + (η / 2) * M ^ 2 := by
  have hkl_le := discreteKLDiv_self_tdmdStep_le x g σ η lam hM
  rw [tdmdStep_three_point_eq hx g σ hη lam u, add_div]
  have h1 : discreteKLDiv x.weights (tdmdStep x g σ η lam).weights / η ≤ (η / 2) * M ^ 2 := by
    rw [div_le_iff₀ hη]; nlinarith
  linarith

private lemma pmf_ac_and_rnDeriv {α : Type*} [Finite α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (P Q : PMF α) (hsupp : ∀ x, Q x = 0 → P x = 0) :
    P.toMeasure ≪ Q.toMeasure ∧
      ∀ x, Q x ≠ 0 → P.toMeasure.rnDeriv Q.toMeasure x = P x / Q x := by
  have _ := Fintype.ofFinite α
  have hac : P.toMeasure ≪ Q.toMeasure := Measure.AbsolutelyContinuous.mk fun s _ hQs ↦ by
    rw [PMF.toMeasure_apply_fintype P s]
    rw [PMF.toMeasure_apply_fintype Q s, Finset.sum_eq_zero_iff] at hQs
    refine Finset.sum_eq_zero fun x hx ↦ ?_
    by_cases hxs : x ∈ s
    · have hQx : Q x = 0 := by simpa [hxs] using hQs x hx
      rw [Set.indicator_of_mem hxs, hsupp x hQx]
    · rw [Set.indicator_of_notMem hxs]
  refine ⟨hac, fun x hQx ↦ (ENNReal.eq_div_iff hQx (Q.apply_ne_top x)).mpr ?_⟩
  calc Q x * P.toMeasure.rnDeriv Q.toMeasure x
      = P.toMeasure.rnDeriv Q.toMeasure x * Q.toMeasure {x} := by
        rw [mul_comm, PMF.toMeasure_apply_singleton Q x (measurableSet_singleton x)]
    _ = (Q.toMeasure.withDensity (P.toMeasure.rnDeriv Q.toMeasure)) {x} := by
        rw [withDensity_apply _ (measurableSet_singleton x), lintegral_singleton]
    _ = P x := by
        rw [Measure.withDensity_rnDeriv_eq _ _ hac,
          PMF.toMeasure_apply_singleton P x (measurableSet_singleton x)]

private lemma klDiv_pmf_eq {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (P Q : PMF α) (hsupp : ∀ x, Q x = 0 → P x = 0) :
    klDiv P.toMeasure Q.toMeasure ≠ ∞ ∧ (klDiv P.toMeasure Q.toMeasure).toReal =
      discreteKLDiv (fun x ↦ (P x).toReal) (fun x ↦ (Q x).toReal) := by
  obtain ⟨hac, hrn⟩ := pmf_ac_and_rnDeriv P Q hsupp
  refine ⟨klDiv_ne_top hac Integrable.of_finite, ?_⟩
  rw [toReal_klDiv_of_measure_eq hac (by simp), integral_fintype Integrable.of_finite,
    discreteKLDiv_eq_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [smul_eq_mul, Measure.real, PMF.toMeasure_apply_singleton P x (measurableSet_singleton x)]
  by_cases hPx : P x = 0
  · simp [hPx]
  · simp only [llr_def]; rw [hrn x fun h ↦ hPx (hsupp x h), ENNReal.toReal_div]

private lemma tvDist_pmf_eq {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (P Q : PMF α) (hsupp : ∀ x, Q x = 0 → P x = 0) :
    tvDist P.toMeasure Q.toMeasure = ∑ x : α, |(P x).toReal - (Q x).toReal| := by
  obtain ⟨hac, hrn⟩ := pmf_ac_and_rnDeriv P Q hsupp
  rw [tvDist_eq_integral_abs_rnDeriv_of_ac hac, integral_fintype Integrable.of_finite]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [smul_eq_mul, Measure.real, PMF.toMeasure_apply_singleton Q x (measurableSet_singleton x)]
  by_cases hQx : Q x = 0
  · simp [hQx, hsupp x hQx]
  · have hQpos : 0 < (Q x).toReal := ENNReal.toReal_pos hQx (Q.apply_ne_top x)
    have hterm : |1 - (P x).toReal / (Q x).toReal| = |(Q x).toReal - (P x).toReal| / (Q x).toReal :=
      ((congrArg abs (by field_simp [hQpos.ne'] :
          1 - (P x).toReal / (Q x).toReal = ((Q x).toReal - (P x).toReal) / (Q x).toReal)).trans
        (abs_div _ _)).trans (by rw [abs_of_pos hQpos])
    rw [hrn x hQx, ENNReal.toReal_div, hterm, abs_sub_comm]; field_simp [hQpos.ne']

private lemma l1_sub_discreteKLDiv_le_of_supp {d : ℕ} (p q : StdSimplex ℝ (Fin d))
    (hsupp : ∀ i : Fin d, q.weights i = 0 → p.weights i = 0) :
    ∑ i : Fin d, |p.weights i - q.weights i| ≤
      Real.sqrt (2 * discreteKLDiv p.weights q.weights) := by
  let _ : MeasurableSpace (Fin d) := ⊤
  have _ : MeasurableSingletonClass (Fin d) := ⟨fun _ ↦ trivial⟩
  let P : PMF (Fin d) := PMF.ofFintype (fun i ↦ ENNReal.ofReal (p.weights i)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ p.weights_nonneg i), p.total_of_fintype,
      ENNReal.ofReal_one])
  let Q : PMF (Fin d) := PMF.ofFintype (fun i ↦ ENNReal.ofReal (q.weights i)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ q.weights_nonneg i), q.total_of_fintype,
      ENNReal.ofReal_one])
  have hP : ∀ i, (P i).toReal = p.weights i := fun i ↦ by
    simp [P, ENNReal.toReal_ofReal (p.weights_nonneg i)]
  have hQ : ∀ i, (Q i).toReal = q.weights i := fun i ↦ by
    simp [Q, ENNReal.toReal_ofReal (q.weights_nonneg i)]
  have hsupp' : ∀ i, Q i = 0 → P i = 0 := fun i hi ↦ by
    simp [P, hsupp i (by simpa [hQ i] using congrArg ENNReal.toReal hi)]
  obtain ⟨hfin, hkl⟩ := klDiv_pmf_eq P Q hsupp'
  simpa [tvDist_pmf_eq P Q hsupp', hkl, hP, hQ] using tvDist_le_sqrt_two_mul_toReal_klDiv hfin

/-- Finite Pinsker inequality on `StdSimplex ℝ (Fin d)`: when `∀ i, 0 < q.weights i`,
`∑ i : Fin d, |p.weights i - q.weights i| ≤ √(2 * discreteKLDiv p.weights q.weights)`. -/
theorem l1_sub_discreteKLDiv_le {d : ℕ} (p q : StdSimplex ℝ (Fin d))
    (hq : ∀ i : Fin d, 0 < q.weights i) :
    ∑ i : Fin d, |p.weights i - q.weights i| ≤ Real.sqrt (2 * discreteKLDiv p.weights q.weights) :=
  l1_sub_discreteKLDiv_le_of_supp p q fun i hi ↦ absurd hi (hq i).ne'

/-- One-step `ℓ₁` stability of `tdmdStep`: for `η > 0` and `∀ i, |g i + lam * σ i| ≤ M`,
`∑ i : Fin d, |x.weights i - (tdmdStep x g σ η lam).weights i| ≤ η * M`. -/
theorem l1_sub_tdmdStep_le {d : ℕ} (x : StdSimplex ℝ (Fin d))
    (g σ : Fin d → ℝ) {η : ℝ} (hη : 0 < η) (lam : ℝ)
    {M : ℝ} (hM : ∀ i : Fin d, |g i + lam * σ i| ≤ M) :
    ∑ i : Fin d, |x.weights i - (tdmdStep x g σ η lam).weights i| ≤ η * M := by
  have hd : 0 < d := by
    by_contra h0; have h0' : d = 0 := Nat.eq_zero_of_not_pos h0; subst h0'
    have := x.total_of_fintype; simp at this
  have hsupp : ∀ i : Fin d, (tdmdStep x g σ η lam).weights i = 0 → x.weights i = 0 := by
    intro i hi; rw [tdmdStep_weights_apply, div_eq_zero_iff, mul_eq_zero] at hi
    rcases hi with (hxi | hexp) | hZ
    · exact hxi
    · exact absurd hexp (Real.exp_pos _).ne'
    · exact absurd hZ (tdmdPartition_pos x g σ η lam).ne'
  calc ∑ i : Fin d, |x.weights i - (tdmdStep x g σ η lam).weights i|
      ≤ Real.sqrt (2 * discreteKLDiv x.weights (tdmdStep x g σ η lam).weights) :=
        l1_sub_discreteKLDiv_le_of_supp x (tdmdStep x g σ η lam) hsupp
    _ ≤ Real.sqrt (2 * (η ^ 2 * M ^ 2 / 2)) := Real.sqrt_le_sqrt
        (mul_le_mul_of_nonneg_left (discreteKLDiv_self_tdmdStep_le x g σ η lam hM) (by norm_num))
    _ = Real.sqrt ((η * M) ^ 2) := by congr 1; ring
    _ = η * M := Real.sqrt_sq (mul_nonneg hη.le ((abs_nonneg _).trans (hM ⟨0, hd⟩)))

private lemma simplex_l1_le_two {d : ℕ} (u x : StdSimplex ℝ (Fin d)) :
    ∑ i : Fin d, |u.weights i - x.weights i| ≤ 2 := calc
  ∑ i : Fin d, |u.weights i - x.weights i|
    ≤ ∑ i : Fin d, (u.weights i + x.weights i) := Finset.sum_le_sum fun i _ ↦ by
      rw [abs_le]; constructor <;> linarith [u.weights_nonneg i, x.weights_nonneg i]
  _ = 2 := by rw [Finset.sum_add_distrib, u.total_of_fintype, x.total_of_fintype]; norm_num

/-! ### Fragility control for TD-MD -/

private lemma isMinOn_expectedLoss_sInf {d : ℕ} {𝓩 : Type*} [MeasurableSpace 𝓩]
    {ell : StdSimplex ℝ (Fin d) → 𝓩 → ℝ} (hell_mem : ∀ x z, ell x z ∈ Icc (0 : ℝ) 1)
    {D : Measure 𝓩} {xStar : StdSimplex ℝ (Fin d)}
    (hmin : IsMinOn (expectedLoss ell D) Set.univ xStar) :
    sInf (expectedLoss ell D '' Set.univ) = expectedLoss ell D xStar :=
  le_antisymm
    (csInf_le ⟨0, by rintro _ ⟨u, _, h⟩; exact h ▸ integral_nonneg fun z ↦ (hell_mem u z).1⟩
      ⟨xStar, trivial, rfl⟩)
    (le_csInf ⟨expectedLoss ell D xStar, xStar, Set.mem_univ _, rfl⟩
      fun _ ⟨u, hu, h⟩ ↦ h ▸ hmin hu)

private lemma sum_mul_sub_le_two_mul {d : ℕ} (σ : Fin d → ℝ) {B : ℝ} (hB : 0 ≤ B)
    (hσ : ∀ i : Fin d, |σ i| ≤ B) (u x : StdSimplex ℝ (Fin d)) :
    ∑ i : Fin d, σ i * (u.weights i - x.weights i) ≤ 2 * B := calc
  ∑ i : Fin d, σ i * (u.weights i - x.weights i)
    ≤ ∑ i : Fin d, B * |u.weights i - x.weights i| := Finset.sum_le_sum fun i _ ↦
      (le_abs_self _).trans (by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hσ i) (abs_nonneg _))
  _ = B * ∑ i : Fin d, |u.weights i - x.weights i| := (Finset.mul_sum _ _ _).symm
  _ ≤ B * 2 := mul_le_mul_of_nonneg_left (simplex_l1_le_two u x) hB
  _ = 2 * B := mul_comm _ _

private noncomputable def quarterSimplex : StdSimplex ℝ (Fin 2) where
  weights := Finsupp.equivFunOnFinite.symm ![1 / 4, 3 / 4]
  nonneg i := by fin_cases i <;> simp; norm_num
  total := by rw [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two]; simp; norm_num

private lemma quarterSimplex_weights :
    quarterSimplex.weights 0 = 1 / 4 ∧ quarterSimplex.weights 1 = 3 / 4 := by
  simp [quarterSimplex]

private lemma quarterSimplex_pos (i : Fin 2) : 0 < quarterSimplex.weights i := by
  fin_cases i <;> simp [quarterSimplex]

/-- Exact `tdmdStep` fragility bound: under `G`-`ℓ₁`-Lipschitz expected loss `expectedLoss ell D`,
a pre-step subgradient `g_t` at `x_t` with `‖g_t‖_∞ ≤ G`, stress `‖σ_t‖_∞ ≤ B`, and
calibration `2 * λ_t * B ≤ C₂ * √ε̃`, the update `x_{t+1} = tdmdStep x_t g_t σ_t η_t λ_t` incurs
an explicit `2 * η_t * G * (G + λ_t * B)` step-discretization residual alongside
`√2 * √ε + C₂ * √ε̃ + KL(x⋆ ‖ x_t) / η_t`. -/
theorem tdmdStep_fragility_control {d : ℕ} {𝓩 : Type*} [MeasurableSpace 𝓩]
    {ell : StdSimplex ℝ (Fin d) → 𝓩 → ℝ} (hell_meas : ∀ x, Measurable (ell x))
    (hell_mem : ∀ x z, ell x z ∈ Icc (0 : ℝ) 1) {D : Measure 𝓩} [IsProbabilityMeasure D]
    {x_t xStar : StdSimplex ℝ (Fin d)} (hx_t_pos : ∀ i : Fin d, 0 < x_t.weights i)
    (hmin : IsMinOn (expectedLoss ell D) Set.univ xStar) {g_t σ_t : Fin d → ℝ}
    {G B η_t lam_t C₂ epsTilde : ℝ} (hG : 0 ≤ G) (hη_t : 0 < η_t)
    (hlam_t : 0 ≤ lam_t) (hB : 0 ≤ B)
    (hg : ∀ i : Fin d, |g_t i| ≤ G) (hσ : ∀ i : Fin d, |σ_t i| ≤ B)
    (hlip : ∀ x y : StdSimplex ℝ (Fin d),
      |expectedLoss ell D x - expectedLoss ell D y| ≤
        G * ∑ i : Fin d, |x.weights i - y.weights i|)
    (hsubgrad : expectedLoss ell D x_t - expectedLoss ell D xStar ≤
      ∑ i : Fin d, g_t i * (x_t.weights i - xStar.weights i))
    (hcalib : 2 * lam_t * B ≤ C₂ * Real.sqrt epsTilde) {ε : ℝ} (hε : 0 ≤ ε) :
    fragility ell Set.univ ε (tdmdStep x_t g_t σ_t η_t lam_t) D ≤
      Real.sqrt (2 : ℝ) * Real.sqrt ε + C₂ * Real.sqrt epsTilde +
        discreteKLDiv xStar.weights x_t.weights / η_t +
        2 * η_t * G * (G + lam_t * B) := by
  let x_next : StdSimplex ℝ (Fin d) := tdmdStep x_t g_t σ_t η_t lam_t
  have hM : ∀ i : Fin d, |g_t i + lam_t * σ_t i| ≤ G + lam_t * B := fun i ↦
    (abs_add_le _ _).trans (add_le_add (hg i) (by
      rw [abs_mul, abs_of_nonneg hlam_t]; exact mul_le_mul_of_nonneg_left (hσ i) hlam_t))
  have hl1 := l1_sub_tdmdStep_le x_t g_t σ_t hη_t lam_t hM
  have hloss_step : expectedLoss ell D x_next - expectedLoss ell D x_t ≤
      η_t * G * (G + lam_t * B) := by
    have h1 := (le_abs_self _).trans (hlip x_next x_t)
    rw [Finset.sum_congr rfl fun _ _ ↦ abs_sub_comm _ _] at h1
    exact h1.trans ((mul_le_mul_of_nonneg_left hl1 hG).trans_eq (by ring))
  have hgrad_step : ∑ i : Fin d, g_t i * (x_t.weights i - x_next.weights i) ≤
      η_t * G * (G + lam_t * B) := calc
    ∑ i : Fin d, g_t i * (x_t.weights i - x_next.weights i)
      ≤ ∑ i : Fin d, G * |x_t.weights i - x_next.weights i| := Finset.sum_le_sum fun i _ ↦
        (le_abs_self _).trans (by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hg i) (abs_nonneg _))
    _ = G * ∑ i : Fin d, |x_t.weights i - x_next.weights i| := (Finset.mul_sum _ _ _).symm
    _ ≤ η_t * G * (G + lam_t * B) := (mul_le_mul_of_nonneg_left hl1 hG).trans_eq (by ring)
  have hgrad_split : ∑ i : Fin d, g_t i * (x_t.weights i - xStar.weights i) =
      (∑ i : Fin d, g_t i * (x_next.weights i - xStar.weights i)) +
        ∑ i : Fin d, g_t i * (x_t.weights i - x_next.weights i) := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hopt := tdmdStep_isMinOn hx_t_pos g_t σ_t hη_t lam_t (Set.mem_univ xStar)
  dsimp [tiltedPosteriorObj] at hopt
  have hprox : ∑ i : Fin d, (g_t i + lam_t * σ_t i) * (x_next.weights i - xStar.weights i) ≤
      discreteKLDiv xStar.weights x_t.weights / η_t := by
    have hsum_sub :
        ∑ i : Fin d, (g_t i + lam_t * σ_t i) * (x_next.weights i - xStar.weights i) =
          (∑ i : Fin d, (g_t i + lam_t * σ_t i) * x_next.weights i) -
            ∑ i : Fin d, (g_t i + lam_t * σ_t i) * xStar.weights i := by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hdiv_next := mul_nonneg (one_div_nonneg.mpr hη_t.le)
      (discreteKLDiv_nonneg x_next.weights_nonneg (fun i ↦ x_t.weights_nonneg i)
        x_next.total_of_fintype x_t.total_of_fintype fun i hi ↦ absurd hi (hx_t_pos i).ne')
    have hdiv_star : (1 / η_t) * discreteKLDiv xStar.weights x_t.weights =
        discreteKLDiv xStar.weights x_t.weights / η_t := by ring
    linarith
  have h_stress := (mul_le_mul_of_nonneg_left (sum_mul_sub_le_two_mul σ_t hB hσ xStar x_next)
    hlam_t).trans_eq (by ring : lam_t * (2 * B) = 2 * lam_t * B)
  have h_rearr : ∑ i : Fin d, g_t i * (x_next.weights i - xStar.weights i) =
      (∑ i : Fin d, (g_t i + lam_t * σ_t i) * (x_next.weights i - xStar.weights i)) +
        lam_t * ∑ i : Fin d, σ_t i * (xStar.weights i - x_next.weights i) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have h_excess_D : excessRisk ell Set.univ D x_next ≤ C₂ * Real.sqrt epsTilde +
      discreteKLDiv xStar.weights x_t.weights / η_t + 2 * η_t * G * (G + lam_t * B) := by
    change expectedLoss ell D x_next - sInf (expectedLoss ell D '' Set.univ) ≤ _
    rw [isMinOn_expectedLoss_sInf hell_mem hmin]; linarith
  refine csSup_le ⟨excessRisk ell Set.univ D x_next, D, inferInstance, by simp, rfl⟩ ?_
  rintro r ⟨D', _, hkl, rfl⟩
  have h1 := excessRisk_le_add_sqrt_two_mul hell_meas hell_mem
    ⟨xStar, Set.mem_univ xStar⟩ hε hkl x_next
  linarith

example :
    ∃ (ell : StdSimplex ℝ (Fin 2) → Bool → ℝ) (D : Measure Bool)
      (_ : IsProbabilityMeasure D) (x_t xStar : StdSimplex ℝ (Fin 2)) (g_t σ_t : Fin 2 → ℝ),
      (∀ x, Measurable (ell x)) ∧ (∀ x z, ell x z ∈ Icc (0 : ℝ) 1) ∧
      (∀ i : Fin 2, 0 < x_t.weights i) ∧ IsMinOn (expectedLoss ell D) Set.univ xStar ∧
      (∀ i : Fin 2, |g_t i| ≤ (1 : ℝ)) ∧ (∀ i : Fin 2, |σ_t i| ≤ (1 : ℝ)) ∧
      (∀ x y : StdSimplex ℝ (Fin 2), |expectedLoss ell D x - expectedLoss ell D y| ≤
        (1 : ℝ) * ∑ i : Fin 2, |x.weights i - y.weights i|) ∧
      (expectedLoss ell D x_t - expectedLoss ell D xStar ≤
        ∑ i : Fin 2, g_t i * (x_t.weights i - xStar.weights i)) ∧
      2 * (1 / 2 : ℝ) * (1 : ℝ) ≤ (1 : ℝ) * Real.sqrt (1 : ℝ) ∧
      fragility ell Set.univ (1 / 4 : ℝ) (tdmdStep x_t g_t σ_t 1 (1 / 2)) D ≤
        Real.sqrt (2 : ℝ) * Real.sqrt (1 / 4 : ℝ) + (1 : ℝ) * Real.sqrt (1 : ℝ) +
          discreteKLDiv xStar.weights x_t.weights / (1 : ℝ) +
          2 * (1 : ℝ) * (1 : ℝ) * ((1 : ℝ) + (1 / 2 : ℝ) * (1 : ℝ)) := by
  let ell : StdSimplex ℝ (Fin 2) → Bool → ℝ :=
    fun x b ↦ (if b then (1 / 2 : ℝ) else 1) * (x.weights 0 - 1 / 2) ^ 2
  let P : PMF Bool := PMF.ofFintype (fun _ : Bool ↦ (1 / 2 : ℝ≥0∞))
    (by rw [Fintype.sum_bool, ENNReal.add_halves])
  let D : Measure Bool := P.toMeasure
  let xStar : StdSimplex ℝ (Fin 2) := uniformSimplex 2
  let g_t : Fin 2 → ℝ := ![-3 / 8, 0]; let σ_t : Fin 2 → ℝ := ![-1, 1]
  have hexp : ∀ x : StdSimplex ℝ (Fin 2),
      expectedLoss ell D x = (3 / 4 : ℝ) * (x.weights 0 - 1 / 2) ^ 2 := fun x ↦ by
    rw [expectedLoss_def, integral_fintype Integrable.of_finite, Fintype.sum_bool]
    have hpt : (P true).toReal = 1 / 2 := by simp [P]
    have hpf : (P false).toReal = 1 / 2 := by simp [P]
    simp only [smul_eq_mul, Measure.real, D, PMF.toMeasure_apply_singleton _ _
      (measurableSet_singleton _), hpt, hpf, ↓reduceIte, Bool.false_eq_true, ell]; ring
  have hell_meas : ∀ x, Measurable (ell x) := fun _ ↦ measurable_of_finite _
  have hell_mem : ∀ x z, ell x z ∈ Icc (0 : ℝ) 1 := fun x z ↦ by
    have h0 := x.weights_nonneg 0; have h1 := x.weights_apply_le_one 0
    have hsq : (x.weights 0 - 1 / 2) ^ 2 ∈ Icc (0 : ℝ) 1 :=
      ⟨sq_nonneg _, by nlinarith [sq_nonneg (x.weights 0 - 1 / 2)]⟩
    cases z <;> simp only [↓reduceIte, Bool.false_eq_true, one_mul, mem_Icc, ell] <;>
      [exact hsq; exact ⟨mul_nonneg (by norm_num) hsq.1, by linarith [hsq.1, hsq.2]⟩]
  have hmin : IsMinOn (expectedLoss ell D) Set.univ xStar := fun x _ ↦ by
    change expectedLoss ell D xStar ≤ expectedLoss ell D x
    rw [hexp, hexp, uniformSimplex_weights_apply]; norm_num; positivity
  have hg : ∀ i : Fin 2, |g_t i| ≤ (1 : ℝ) := fun i ↦ by
    fin_cases i; · simp [g_t]; norm_num
    · simp [g_t]
  have hσ : ∀ i : Fin 2, |σ_t i| ≤ (1 : ℝ) := fun i ↦ by fin_cases i <;> simp [σ_t]
  have hlip : ∀ x y : StdSimplex ℝ (Fin 2), |expectedLoss ell D x - expectedLoss ell D y| ≤
      (1 : ℝ) * ∑ i : Fin 2, |x.weights i - y.weights i| := fun x y ↦ by
    rw [hexp, hexp, one_mul, Fin.sum_univ_two]
    have hsum_abs : |x.weights 0 + y.weights 0 - 1| ≤ 1 := abs_le.mpr
      ⟨by linarith [x.weights_nonneg 0, y.weights_nonneg 0],
       by linarith [x.weights_apply_le_one 0, y.weights_apply_le_one 0]⟩
    have hdiff : |(3 / 4 : ℝ) * (x.weights 0 - 1 / 2) ^ 2 -
        (3 / 4 : ℝ) * (y.weights 0 - 1 / 2) ^ 2| =
        (3 / 4 : ℝ) * |x.weights 0 + y.weights 0 - 1| * |x.weights 0 - y.weights 0| := by
      rw [show (3 / 4 : ℝ) * (x.weights 0 - 1 / 2) ^ 2 -
          (3 / 4 : ℝ) * (y.weights 0 - 1 / 2) ^ 2 =
          (3 / 4 : ℝ) * (x.weights 0 + y.weights 0 - 1) * (x.weights 0 - y.weights 0) by ring,
        abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 4)]
    have hbd := mul_le_mul_of_nonneg_right
      (show (3 / 4 : ℝ) * |x.weights 0 + y.weights 0 - 1| ≤ 1 by linarith)
      (abs_nonneg (x.weights 0 - y.weights 0))
    linarith [abs_nonneg (x.weights 1 - y.weights 1)]
  have hsubgrad : expectedLoss ell D quarterSimplex - expectedLoss ell D xStar ≤
      ∑ i : Fin 2, g_t i * (quarterSimplex.weights i - xStar.weights i) := by
    rw [hexp, hexp, Fin.sum_univ_two, uniformSimplex_weights_apply,
      quarterSimplex_weights.1, quarterSimplex_weights.2]; simp [g_t]; norm_num
  have hcalib : 2 * (1 / 2 : ℝ) * (1 : ℝ) ≤ (1 : ℝ) * Real.sqrt (1 : ℝ) := by norm_num
  exact ⟨ell, D, inferInstance, quarterSimplex, xStar, g_t, σ_t, hell_meas, hell_mem,
    quarterSimplex_pos, hmin, hg, hσ, hlip, hsubgrad, hcalib, tdmdStep_fragility_control
      hell_meas hell_mem quarterSimplex_pos hmin zero_le_one zero_lt_one (by norm_num) zero_le_one
      hg hσ hlip hsubgrad hcalib (by norm_num)⟩

/-- Exact `tdmdStep` fragility bound for linear expected losses
(`∀ x, expectedLoss ell D x = ∑ i, g_t i * x.weights i`): since the subgradient inequality at
`x_{t+1}` holds with zero discretization residual, `tdmdStep` attains
`Frag_ε(x_{t+1}, D) ≤ √2 * √ε + C₂ * √ε̃ + KL(x⋆ ‖ x_t) / η_t` directly from
`fragility_control_via_trust_decay`. -/
theorem tdmdStep_fragility_control_linear {d : ℕ} {𝓩 : Type*} [MeasurableSpace 𝓩]
    {ell : StdSimplex ℝ (Fin d) → 𝓩 → ℝ} (hell_meas : ∀ x, Measurable (ell x))
    (hell_mem : ∀ x z, ell x z ∈ Icc (0 : ℝ) 1) {D : Measure 𝓩} [IsProbabilityMeasure D]
    {x_t xStar : StdSimplex ℝ (Fin d)} (hx_t_pos : ∀ i : Fin d, 0 < x_t.weights i)
    (hmin : IsMinOn (expectedLoss ell D) Set.univ xStar) {g_t σ_t : Fin d → ℝ}
    (hlin : ∀ x : StdSimplex ℝ (Fin d), expectedLoss ell D x = ∑ i : Fin d, g_t i * x.weights i)
    {B η_t lam_t C₂ epsTilde : ℝ} (hη_t : 0 < η_t) (hlam_t : 0 ≤ lam_t) (hB : 0 ≤ B)
    (hσ : ∀ i : Fin d, |σ_t i| ≤ B) (hcalib : 2 * lam_t * B ≤ C₂ * Real.sqrt epsTilde)
    {ε : ℝ} (hε : 0 ≤ ε) :
    fragility ell Set.univ ε (tdmdStep x_t g_t σ_t η_t lam_t) D ≤
      Real.sqrt (2 : ℝ) * Real.sqrt ε + C₂ * Real.sqrt epsTilde +
        discreteKLDiv xStar.weights x_t.weights / η_t := by
  have hsubgrad : expectedLoss ell D (tdmdStep x_t g_t σ_t η_t lam_t) - expectedLoss ell D xStar ≤
      ∑ i : Fin d, g_t i * ((tdmdStep x_t g_t σ_t η_t lam_t).weights i - xStar.weights i) := by
    rw [hlin, hlin, ← Finset.sum_sub_distrib]
    exact le_of_eq (Finset.sum_congr rfl fun _ _ ↦ by ring)
  have hopt := tdmdStep_isMinOn hx_t_pos g_t σ_t hη_t lam_t (Set.mem_univ xStar)
  dsimp [tiltedPosteriorObj] at hopt
  simpa using fragility_control_via_trust_decay hell_meas hell_mem hx_t_pos hmin hsubgrad
    hη_t hlam_t hB hσ (Δ_opt := 0) (by linarith) hcalib hε

/-- Counterexample showing that under a pre-step subgradient `g_t ∈ ∂f(x_t)`, fragility control
for a convex `G`-Lipschitz loss cannot drop the `O(η_t)` step-discretization error (unlike the
linear case `tdmdStep_fragility_control_linear`): taking `ell x _ = |x.weights 0 - 1 / 2|`,
`D = Measure.dirac ()`, `x_t` with weights `![1 / 4, 3 / 4]`, `xStar = uniformSimplex 2`,
`g_t = ![-1, 0]`, `σ_t = ![0, 0]`, `η_t = 10`, `lam_t = 0` (`G = 1, B = 0, ε = 0`) satisfies all
standing and pre-step subgradient hypotheses while violating
`Frag_0(tdmdStep x_t g_t σ_t 10 0, D) ≤ KL(xStar ‖ x_t) / 10`. -/
theorem erratum_fragility_control_preStep_needs_step_error :
    ∃ (ell : StdSimplex ℝ (Fin 2) → Unit → ℝ) (D : Measure Unit)
      (_ : IsProbabilityMeasure D) (x_t xStar : StdSimplex ℝ (Fin 2)) (g_t σ_t : Fin 2 → ℝ),
      (∀ x, Measurable (ell x)) ∧ (∀ x z, ell x z ∈ Icc (0 : ℝ) 1) ∧
      (∀ i : Fin 2, 0 < x_t.weights i) ∧ IsMinOn (expectedLoss ell D) Set.univ xStar ∧
      (∀ i : Fin 2, |g_t i| ≤ 1) ∧ (∀ i : Fin 2, |σ_t i| ≤ 0) ∧
      (∀ x y : StdSimplex ℝ (Fin 2), |expectedLoss ell D x - expectedLoss ell D y| ≤
        1 * ∑ i : Fin 2, |x.weights i - y.weights i|) ∧
      (∀ y : StdSimplex ℝ (Fin 2), expectedLoss ell D x_t - expectedLoss ell D y ≤
        ∑ i : Fin 2, g_t i * (x_t.weights i - y.weights i)) ∧
      (expectedLoss ell D x_t - expectedLoss ell D xStar ≤
        ∑ i : Fin 2, g_t i * (x_t.weights i - xStar.weights i)) ∧
      IsConvexLipschitzLoss Set.univ 1 (fun _ (x : Fin 2 → ℝ) ↦ |x 0 - 1 / 2|) ∧
      (∀ p : StdSimplex ℝ (Fin 2), expectedLoss ell D p = |p.weights 0 - 1 / 2|) ∧
      discreteKLDiv xStar.weights x_t.weights / 10 <
        fragility ell Set.univ 0 (tdmdStep x_t g_t σ_t 10 0) D := by
  let ell : StdSimplex ℝ (Fin 2) → Unit → ℝ := fun x _ ↦ |x.weights 0 - 1 / 2|
  let D : Measure Unit := Measure.dirac ()
  let xStar : StdSimplex ℝ (Fin 2) := uniformSimplex 2
  let g_t : Fin 2 → ℝ := ![-1, 0]; let σ_t : Fin 2 → ℝ := ![0, 0]
  have hexp : ∀ p : StdSimplex ℝ (Fin 2), expectedLoss ell D p = |p.weights 0 - 1 / 2| :=
    fun p ↦ by simp [expectedLoss_def, D, ell]
  have hell_meas : ∀ x, Measurable (ell x) := fun _ ↦ measurable_const
  have hell_mem : ∀ x z, ell x z ∈ Icc (0 : ℝ) 1 := fun x _ ↦ ⟨abs_nonneg _,
    abs_le.mpr ⟨by linarith [x.weights_nonneg 0], by linarith [x.weights_apply_le_one 0]⟩⟩
  have hmin : IsMinOn (expectedLoss ell D) Set.univ xStar := fun p _ ↦ by
    change expectedLoss ell D xStar ≤ expectedLoss ell D p
    rw [hexp, hexp, uniformSimplex_weights_apply]; norm_num
  have hg : ∀ i : Fin 2, |g_t i| ≤ 1 := fun i ↦ by fin_cases i <;> simp [g_t]
  have hσ : ∀ i : Fin 2, |σ_t i| ≤ 0 := fun i ↦ by fin_cases i <;> simp [σ_t]
  have hlip : ∀ x y : StdSimplex ℝ (Fin 2), |expectedLoss ell D x - expectedLoss ell D y| ≤
      1 * ∑ i : Fin 2, |x.weights i - y.weights i| := fun x y ↦ by
    rw [hexp, hexp, one_mul, Fin.sum_univ_two]
    have h1 := abs_abs_sub_abs_le_abs_sub (x.weights 0 - 1 / 2) (y.weights 0 - 1 / 2)
    rw [show (x.weights 0 - 1 / 2) - (y.weights 0 - 1 / 2) = x.weights 0 - y.weights 0 by ring]
      at h1
    linarith [abs_nonneg (x.weights 1 - y.weights 1)]
  have hsub_all : ∀ y : StdSimplex ℝ (Fin 2), expectedLoss ell D quarterSimplex -
      expectedLoss ell D y ≤ ∑ i : Fin 2, g_t i * (quarterSimplex.weights i - y.weights i) := by
    intro y; rw [hexp, hexp, Fin.sum_univ_two, quarterSimplex_weights.1, quarterSimplex_weights.2]
    simp only [g_t, Matrix.cons_val_zero, Matrix.cons_val_one, zero_mul, add_zero]
    have h_abs : 1 / 2 - y.weights 0 ≤ |y.weights 0 - 1 / 2| := by
      rw [abs_sub_comm]; exact le_abs_self _
    norm_num at *; linarith
  have hconv_lip : IsConvexLipschitzLoss Set.univ 1 (fun _ (x : Fin 2 → ℝ) ↦ |x 0 - 1 / 2|) := by
    refine ⟨zero_le_one, fun _ ↦ ⟨⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩, fun x _ y _ ↦ ?_⟩⟩
    · simp only [smul_eq_mul, Pi.add_apply, Pi.smul_apply]
      have h_eq : a * x 0 + b * y 0 - 1 / 2 = a * (x 0 - 1 / 2) + b * (y 0 - 1 / 2) := by
        nth_rw 1 [← mul_one (1 / 2 : ℝ), ← hab]; ring
      rw [h_eq]
      exact (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb])
    · have h1 := abs_abs_sub_abs_le_abs_sub (x 0 - 1 / 2) (y 0 - 1 / 2)
      rw [show (x 0 - 1 / 2) - (y 0 - 1 / 2) = (x - y) 0 by simp] at h1
      rw [one_mul]; exact h1.trans (by simpa [Real.norm_eq_abs] using norm_le_pi_norm (x - y) 0)
  have hkl_ub : discreteKLDiv xStar.weights quarterSimplex.weights / 10 ≤ 1 / 60 := by
    rw [discreteKLDiv_eq_sum, Fin.sum_univ_two, uniformSimplex_weights_apply,
      uniformSimplex_weights_apply, quarterSimplex_weights.1, quarterSimplex_weights.2]; norm_num
    have hlog_add : Real.log 2 + Real.log (2 / 3) = Real.log (4 / 3) := by
      rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
    have hlog_le := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4 / 3)
    rw [show ((1 / 2 : ℝ) * Real.log 2 + (1 / 2 : ℝ) * Real.log (2 / 3)) / 10 =
      Real.log (4 / 3) / 20 by rw [← mul_add, hlog_add]; ring]; linarith
  have hx_next_lb : 3 / 4 < (tdmdStep quarterSimplex g_t σ_t 10 0).weights 0 := by
    have hexp_gt : (9 : ℝ) < Real.exp 10 := by
      linarith [Real.add_one_lt_exp (by norm_num : (10 : ℝ) ≠ 0)]
    have hpart : tdmdPartition quarterSimplex g_t σ_t 10 0 = (1 / 4 : ℝ) * Real.exp 10 + 3 / 4 := by
      rw [tdmdPartition_def, Fin.sum_univ_two, quarterSimplex_weights.1, quarterSimplex_weights.2]
      simp [g_t, σ_t]
    have hw_next : (tdmdStep quarterSimplex g_t σ_t 10 0).weights 0 =
        ((1 / 4 : ℝ) * Real.exp 10) / ((1 / 4 : ℝ) * Real.exp 10 + 3 / 4) := by
      rw [tdmdStep_weights_apply, quarterSimplex_weights.1, hpart]; simp [g_t, σ_t]
    rw [hw_next, lt_div_iff₀ (by linarith [Real.exp_pos (10 : ℝ)])]; linarith
  have hfrag_lb : 1 / 4 < fragility ell Set.univ 0 (tdmdStep quarterSimplex g_t σ_t 10 0) D := by
    have h_er_gt : 1 / 4 < excessRisk ell Set.univ D (tdmdStep quarterSimplex g_t σ_t 10 0) := by
      change 1 / 4 < expectedLoss ell D (tdmdStep quarterSimplex g_t σ_t 10 0) -
        sInf (expectedLoss ell D '' Set.univ)
      rw [isMinOn_expectedLoss_sInf hell_mem hmin, hexp, hexp, uniformSimplex_weights_apply,
        abs_of_pos (by linarith), show ((1 : ℝ) / (2 : ℕ) : ℝ) = 1 / 2 by norm_num, sub_self,
        abs_zero, sub_zero]
      linarith
    have hS_bdd : BddAbove { r : ℝ | ∃ (D' : Measure Unit) (_ : IsProbabilityMeasure D'),
        klDiv D' D ≤ ENNReal.ofReal 0 ∧
          r = excessRisk ell Set.univ D' (tdmdStep quarterSimplex g_t σ_t 10 0) } := by
      refine ⟨1, fun r ⟨D', _, _, h⟩ ↦ ?_⟩
      have hexp_bdd : ∀ u : StdSimplex ℝ (Fin 2), expectedLoss ell D' u ∈ Icc (0 : ℝ) 1 :=
        fun u ↦ by
        rw [expectedLoss_def]
        exact ⟨integral_nonneg fun z ↦ (hell_mem u z).1,
          (integral_mono_of_nonneg (ae_of_all _ fun z ↦ (hell_mem u z).1)
            (integrable_const 1) (ae_of_all _ fun z ↦ (hell_mem u z).2)).trans_eq (by simp)⟩
      have hinf_nn : 0 ≤ sInf (expectedLoss ell D' '' Set.univ) :=
        le_csInf ⟨expectedLoss ell D' xStar, xStar, Set.mem_univ _, rfl⟩
          fun _ ⟨u, _, hu⟩ ↦ hu ▸ (hexp_bdd u).1
      rw [h]; change expectedLoss ell D' (tdmdStep quarterSimplex g_t σ_t 10 0) -
        sInf (expectedLoss ell D' '' Set.univ) ≤ 1
      linarith [(hexp_bdd (tdmdStep quarterSimplex g_t σ_t 10 0)).2]
    exact h_er_gt.trans_le (le_csSup hS_bdd ⟨D, inferInstance, by simp, rfl⟩)
  exact ⟨ell, D, inferInstance, quarterSimplex, xStar, g_t, σ_t, hell_meas, hell_mem,
    quarterSimplex_pos, hmin, hg, hσ, hlip, hsub_all, hsub_all xStar, hconv_lip, hexp, by linarith⟩

/-- Static-comparator TD-MD regret bound (`u : StdSimplex ℝ (Fin d)` fixed across `T` rounds):
for convex `f_t` with `f_t(x_t) - f_t(u) ≤ ∑_i g_{t, i} (x_{t, i} - u_i)`, `‖g_t‖_∞ ≤ G`,
`‖σ_t‖_∞ ≤ B`, and constant step size `η > 0`,
`∑_{t < T} (f_t(x_t) - f_t(u)) ≤ discreteKLDiv u x₀ / η +`
`η ∑_{t < T} (G^2 + λ_t^2 B^2) + 2 B ∑_{t < T} λ_t`. -/
theorem tdmd_static_regret_le {d : ℕ} {x₀ : StdSimplex ℝ (Fin d)}
    (hx₀ : ∀ i : Fin d, 0 < x₀.weights i)
    (f : ℕ → StdSimplex ℝ (Fin d) → ℝ) (g σ : ℕ → Fin d → ℝ)
    {η : ℝ} (hη : 0 < η) (lam : ℕ → ℝ) (hlam : ∀ t, 0 ≤ lam t)
    {G B : ℝ} (hB : 0 ≤ B) (hg_bound : ∀ t i, |g t i| ≤ G) (hσ_bound : ∀ t i, |σ t i| ≤ B)
    (u : StdSimplex ℝ (Fin d))
    (hsubgrad : ∀ t : ℕ, f t (tdmdTrajectory x₀ g σ (fun _ ↦ η) lam t) - f t u ≤
      ∑ i : Fin d, g t i * ((tdmdTrajectory x₀ g σ (fun _ ↦ η) lam t).weights i - u.weights i))
    (T : ℕ) :
    Optimization.dynamicRegret f (tdmdTrajectory x₀ g σ (fun _ ↦ η) lam) (fun _ ↦ u) T ≤
      discreteKLDiv u.weights x₀.weights / η +
        η * (∑ t ∈ Finset.range T, (G ^ 2 + (lam t) ^ 2 * B ^ 2)) +
        2 * B * (∑ t ∈ Finset.range T, lam t) := by
  let x := tdmdTrajectory x₀ g σ (fun _ ↦ η) lam
  have hstep : ∀ t : ℕ, f t (x t) - f t u ≤
      (discreteKLDiv u.weights (x t).weights - discreteKLDiv u.weights (x (t + 1)).weights) / η +
        η * (G ^ 2 + (lam t) ^ 2 * B ^ 2) + 2 * B * lam t := fun t ↦ by
    have hM : ∀ i : Fin d, |g t i + lam t * σ t i| ≤ G + lam t * B := fun i ↦
      (abs_add_le _ _).trans (add_le_add (hg_bound t i) (by
        rw [abs_mul, abs_of_nonneg (hlam t)]
        exact mul_le_mul_of_nonneg_left (hσ_bound t i) (hlam t)))
    have h1 := tdmdStep_one_step_ineq (tdmdTrajectory_weights_pos hx₀ g σ (fun _ ↦ η) lam t)
      (g t) (σ t) hη (lam t) hM u
    have hsq : ((G + lam t * B) ^ 2) / 2 ≤ G ^ 2 + (lam t) ^ 2 * B ^ 2 := by
      nlinarith [sq_nonneg (G - lam t * B)]
    have h_stress : lam t * ∑ i : Fin d, σ t i * (u.weights i - (x t).weights i) ≤ 2 * B * lam t :=
      (mul_le_mul_of_nonneg_left (sum_mul_sub_le_two_mul (σ t) hB (hσ_bound t) u (x t))
        (hlam t)).trans_eq (by ring)
    have h_split : ∑ i : Fin d, g t i * ((x t).weights i - u.weights i) =
        (∑ i : Fin d, (g t i + lam t * σ t i) * ((x t).weights i - u.weights i)) +
          lam t * ∑ i : Fin d, σ t i * (u.weights i - (x t).weights i) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ ↦ by ring
    have h_quad : (η / 2) * (G + lam t * B) ^ 2 ≤ η * (G ^ 2 + (lam t) ^ 2 * B ^ 2) := by
      rw [show (η / 2) * (G + lam t * B) ^ 2 = η * (((G + lam t * B) ^ 2) / 2) by ring]
      exact mul_le_mul_of_nonneg_left hsq hη.le
    exact (hsubgrad t).trans (by dsimp [x] at *; linarith)
  have htele : ∑ t ∈ Finset.range T,
      (discreteKLDiv u.weights (x t).weights - discreteKLDiv u.weights (x (t + 1)).weights) =
      discreteKLDiv u.weights (x 0).weights - discreteKLDiv u.weights (x T).weights := by
    induction T with | zero => simp | succ T ih => rw [Finset.sum_range_succ, ih]; ring
  have hkl_end : 0 ≤ discreteKLDiv u.weights (x T).weights :=
    discreteKLDiv_nonneg u.weights_nonneg (fun i ↦ (x T).weights_nonneg i) u.total_of_fintype
      (x T).total_of_fintype fun i hi ↦
        absurd hi (tdmdTrajectory_weights_pos hx₀ g σ (fun _ ↦ η) lam T i).ne'
  have hsum_step : Optimization.dynamicRegret f x (fun _ ↦ u) T ≤ (∑ t ∈ Finset.range T,
      (discreteKLDiv u.weights (x t).weights - discreteKLDiv u.weights (x (t + 1)).weights)) / η +
      η * (∑ t ∈ Finset.range T, (G ^ 2 + (lam t) ^ 2 * B ^ 2)) +
      2 * B * (∑ t ∈ Finset.range T, lam t) :=
    (Finset.sum_le_sum fun t _ ↦ hstep t).trans_eq
      (by simp only [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.mul_sum])
  have hdiv : (discreteKLDiv u.weights (x 0).weights - discreteKLDiv u.weights (x T).weights) / η ≤
      discreteKLDiv u.weights x₀.weights / η :=
    (div_le_div_iff_of_pos_right hη).mpr (by dsimp [x]; linarith)
  rw [htele] at hsum_step; linarith

/-- Cauchy–Schwarz / max-term absorption for squared KL drift:
`∑_{t < T - 1} klDrift D t ≤ √2 * klDriftPathLength D T * ∑_{t < T - 1} √(klDrift D t)`. -/
theorem sum_klDrift_le_sqrt_two_mul_pathLength {𝓩 : Type*} [MeasurableSpace 𝓩]
    (D : ℕ → Measure 𝓩) (T : ℕ) :
    ∑ t ∈ Finset.range (T - 1), klDrift D t ≤
      Real.sqrt 2 * klDriftPathLength D T *
        ∑ t ∈ Finset.range (T - 1), Real.sqrt (klDrift D t) := by
  have hterm : ∀ t ∈ Finset.range (T - 1),
      klDrift D t ≤ (Real.sqrt 2 * klDriftPathLength D T) * Real.sqrt (klDrift D t) := fun t ht ↦ by
    have hhalf_le : Real.sqrt (klDrift D t / 2) ≤ klDriftPathLength D T := by
      rw [klDriftPathLength_def]
      exact Finset.single_le_sum (f := fun s ↦ Real.sqrt (klDrift D s / 2))
        (fun _ _ ↦ Real.sqrt_nonneg _) ht
    have hsqrt_le : Real.sqrt (klDrift D t) ≤ Real.sqrt 2 * klDriftPathLength D T := by
      rw [show Real.sqrt (klDrift D t) = Real.sqrt 2 * Real.sqrt (klDrift D t / 2) by
        rw [← Real.sqrt_mul (by norm_num)]; congr 1; ring]
      exact mul_le_mul_of_nonneg_left hhalf_le (Real.sqrt_nonneg _)
    calc klDrift D t = Real.sqrt (klDrift D t) * Real.sqrt (klDrift D t) :=
          (Real.mul_self_sqrt (klDrift_nonneg D t)).symm
      _ ≤ (Real.sqrt 2 * klDriftPathLength D T) * Real.sqrt (klDrift D t) :=
          mul_le_mul_of_nonneg_right hsqrt_le (Real.sqrt_nonneg _)
  exact (Finset.sum_le_sum hterm).trans_eq (Finset.mul_sum _ _ _).symm

/-- Cumulative tilt intensity identity for `λ_0 = 0`, `λ_{s+1} = κ √(ε_{s+1})`. -/
theorem sum_lam_klDrift_eq {𝓩 : Type*} [MeasurableSpace 𝓩]
    (D : ℕ → Measure 𝓩) (κ : ℝ) {T : ℕ} (hT : 1 ≤ T) :
    (∑ t ∈ Finset.range T, (if t = 0 then 0 else κ * Real.sqrt (klDrift D (t - 1)))) =
      κ * ∑ t ∈ Finset.range (T - 1), Real.sqrt (klDrift D t) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : T ≠ 0)
  rw [Finset.sum_range_succ']
  simp only [↓reduceIte, add_zero, Nat.succ_ne_zero, Nat.succ_sub_one, ← Finset.mul_sum]

/-- Cumulative squared tilt intensity identity for `λ_0 = 0`, `λ_{s+1} = κ √(ε_{s+1})`. -/
theorem sum_lam_sq_mul_klDrift_eq {𝓩 : Type*} [MeasurableSpace 𝓩]
    (D : ℕ → Measure 𝓩) (κ B : ℝ) {T : ℕ} (hT : 1 ≤ T) :
    (∑ t ∈ Finset.range T,
      (if t = 0 then 0 else κ * Real.sqrt (klDrift D (t - 1))) ^ 2 * B ^ 2) =
      κ ^ 2 * B ^ 2 * ∑ t ∈ Finset.range (T - 1), klDrift D t := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : T ≠ 0)
  rw [Finset.sum_range_succ']
  simp only [↓reduceIte, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    zero_mul, add_zero, Nat.succ_ne_zero, Nat.succ_sub_one]
  have hsq : ∀ t : ℕ, (κ * Real.sqrt (klDrift D t)) ^ 2 * B ^ 2 = κ ^ 2 * B ^ 2 * klDrift D t :=
    fun t ↦ by rw [mul_pow, Real.sq_sqrt (klDrift_nonneg D t)]; ring
  simp_rw [hsq, ← Finset.mul_sum]

/-- Unconditional dynamic regret bound with explicit comparator `ℓ₁` path-length
(repaired `\label{app:full-tdmd-regret}`): for any `G`-Lipschitz loss sequence
`(|f t x - f t y| ≤ G ∑ i, |x.weights i - y.weights i|)` and any comparator sequence
`u : ℕ → StdSimplex ℝ (Fin d)`, TD-MD starting from `x₀` (`∀ i, 0 < x₀.weights i`) satisfies
`Reg_T(u) ≤ discreteKLDiv (u 0) x₀ / η + η ∑_{t < T} (G^2 + λ_t^2 B^2) + 2 B ∑_{t < T} λ_t`
`+ G T ∑_{s < T - 1} ‖u_{s+1} - u_s‖_1`. -/
theorem tdmd_dynamic_regret_with_path_length {d : ℕ} {x₀ : StdSimplex ℝ (Fin d)}
    (hx₀ : ∀ i : Fin d, 0 < x₀.weights i) (f : ℕ → StdSimplex ℝ (Fin d) → ℝ)
    (g σ : ℕ → Fin d → ℝ) {η : ℝ} (hη : 0 < η) (lam : ℕ → ℝ) (hlam : ∀ t, 0 ≤ lam t)
    {G B : ℝ} (hG : 0 ≤ G) (hB : 0 ≤ B) (hg_bound : ∀ t i, |g t i| ≤ G)
    (hσ_bound : ∀ t i, |σ t i| ≤ B) (hlip : ∀ (t : ℕ) (x y : StdSimplex ℝ (Fin d)),
      |f t x - f t y| ≤ G * ∑ i : Fin d, |x.weights i - y.weights i|)
    (u : ℕ → StdSimplex ℝ (Fin d))
    (hsubgrad : ∀ t : ℕ, f t (tdmdTrajectory x₀ g σ (fun _ ↦ η) lam t) - f t (u 0) ≤
      ∑ i : Fin d, g t i * ((tdmdTrajectory x₀ g σ (fun _ ↦ η) lam t).weights i - (u 0).weights i))
    (T : ℕ) :
    Optimization.dynamicRegret f (tdmdTrajectory x₀ g σ (fun _ ↦ η) lam) u T ≤
      discreteKLDiv (u 0).weights x₀.weights / η +
        η * (∑ t ∈ Finset.range T, (G ^ 2 + (lam t) ^ 2 * B ^ 2)) +
        2 * B * (∑ t ∈ Finset.range T, lam t) + G * (T : ℝ) *
          (∑ s ∈ Finset.range (T - 1), ∑ i : Fin d, |(u s).weights i - (u (s + 1)).weights i|) := by
  have hstat := tdmd_static_regret_le hx₀ f g σ hη lam hlam hB hg_bound hσ_bound (u 0) hsubgrad T
  let V : ℝ := ∑ s ∈ Finset.range (T - 1), ∑ i : Fin d, |(u s).weights i - (u (s + 1)).weights i|
  have hcoord : ∀ (t : ℕ) (i : Fin d), |(u 0).weights i - (u t).weights i| ≤
      ∑ s ∈ Finset.range t, |(u s).weights i - (u (s + 1)).weights i| := fun t i ↦ by
    induction t with
    | zero => simp
    | succ t ih =>
      rw [Finset.sum_range_succ]
      exact (abs_sub_le ((u 0).weights i) ((u t).weights i) ((u (t + 1)).weights i)).trans
        (add_le_add_left ih _)
  have hcomp_term : ∀ t ∈ Finset.range T, f t (u 0) - f t (u t) ≤ G * V := fun t ht ↦ by
    have hl1 : ∑ i : Fin d, |(u 0).weights i - (u t).weights i| ≤ V :=
      ((Finset.sum_le_sum fun i _ ↦ hcoord t i).trans_eq Finset.sum_comm).trans
        (Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.range_mono (by have := Finset.mem_range.mp ht; omega))
          fun _ _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
    exact (le_abs_self _).trans ((hlip t (u 0) (u t)).trans (mul_le_mul_of_nonneg_left hl1 hG))
  have hcomp_sum : ∑ t ∈ Finset.range T, (f t (u 0) - f t (u t)) ≤ G * (T : ℝ) * V :=
    (Finset.sum_le_sum hcomp_term).trans_eq (by simp; ring)
  have hdecomp : Optimization.dynamicRegret f (tdmdTrajectory x₀ g σ (fun _ ↦ η) lam) u T =
      Optimization.dynamicRegret f (tdmdTrajectory x₀ g σ (fun _ ↦ η) lam) (fun _ ↦ u 0) T +
        ∑ t ∈ Finset.range T, (f t (u 0) - f t (u t)) := by
    rw [Optimization.dynamicRegret_def, Optimization.dynamicRegret_def,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  linarith

/-- Static-comparator `√T` regret bound for TD-MD (`\label{thm:tdmd-regret}` repaired for a fixed
comparator `u : StdSimplex ℝ (Fin d)`): starting from `x₀ = uniformSimplex d` (`d ≥ 2`, `T ≥ 1`)
with `η = c_η √(log d / T)`, `λ_0 = 0`, and `λ_{s+1} = κ √(klDrift D s)`,
`Reg_T(u) ≤ (1 / c_η + c_η G^2) √(T log d) + c_η √(log d / T) κ^2 B^2 ∑_{t < T-1} ε_{t+1}`
`+ 2 κ B ∑_{t < T-1} √ε_{t+1}`. -/
theorem tdmd_static_regret_sqrtT {d : ℕ} [NeZero d] (hd : 2 ≤ d)
    {T : ℕ} (hT : 1 ≤ T) {𝓩 : Type*} [MeasurableSpace 𝓩] (D : ℕ → Measure 𝓩)
    (f : ℕ → StdSimplex ℝ (Fin d) → ℝ) (g σ : ℕ → Fin d → ℝ) (u : StdSimplex ℝ (Fin d))
    {G B κ c_η : ℝ} (hB : 0 ≤ B) (hκ : 0 ≤ κ) (hc_η : 0 < c_η)
    (hg_bound : ∀ t i, |g t i| ≤ G) (hσ_bound : ∀ t i, |σ t i| ≤ B)
    (hsubgrad : ∀ t : ℕ, f t (tdmdTrajectory (uniformSimplex d) g σ
        (fun _ ↦ c_η * Real.sqrt (Real.log d / (T : ℝ)))
        (fun s ↦ if s = 0 then 0 else κ * Real.sqrt (klDrift D (s - 1))) t) - f t u ≤
      ∑ i : Fin d, g t i * ((tdmdTrajectory (uniformSimplex d) g σ
        (fun _ ↦ c_η * Real.sqrt (Real.log d / (T : ℝ)))
        (fun s ↦ if s = 0 then 0 else κ * Real.sqrt (klDrift D (s - 1))) t).weights i -
        u.weights i)) :
    Optimization.dynamicRegret f (tdmdTrajectory (uniformSimplex d) g σ
        (fun _ ↦ c_η * Real.sqrt (Real.log d / (T : ℝ)))
        (fun s ↦ if s = 0 then 0 else κ * Real.sqrt (klDrift D (s - 1)))) (fun _ ↦ u) T ≤
      (1 / c_η + c_η * G ^ 2) * Real.sqrt ((T : ℝ) * Real.log d) +
        c_η * Real.sqrt (Real.log d / (T : ℝ)) * κ ^ 2 * B ^ 2 *
          (∑ t ∈ Finset.range (T - 1), klDrift D t) +
        2 * κ * B * (∑ t ∈ Finset.range (T - 1), Real.sqrt (klDrift D t)) := by
  have hd2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hlog : 0 < Real.log (d : ℝ) := Real.log_pos (by linarith)
  have hTp : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (by omega)
  let η : ℝ := c_η * Real.sqrt (Real.log d / (T : ℝ))
  have hη : 0 < η := mul_pos hc_η (Real.sqrt_pos.mpr (div_pos hlog hTp))
  let lam : ℕ → ℝ := fun s ↦ if s = 0 then 0 else κ * Real.sqrt (klDrift D (s - 1))
  have hlam : ∀ t, 0 ≤ lam t := fun t ↦ by
    dsimp [lam]; split_ifs <;> [exact le_rfl; exact mul_nonneg hκ (Real.sqrt_nonneg _)]
  have hkl_unif : discreteKLDiv u.weights (uniformSimplex d).weights ≤ Real.log d := by
    rw [discreteKLDiv_eq_sum]
    have hterm : ∀ i : Fin d, u.weights i * Real.log (u.weights i / (uniformSimplex d).weights i) ≤
        u.weights i * Real.log d := fun i ↦ by
      rw [uniformSimplex_weights_apply]; by_cases hi : u.weights i = 0
      · simp [hi]
      · have hip : 0 < u.weights i := lt_of_le_of_ne (u.weights_nonneg i) (Ne.symm hi)
        refine mul_le_mul_of_nonneg_left (Real.log_le_log (div_pos hip (by positivity)) ?_) hip.le
        rw [div_div_eq_mul_div, div_one]
        exact mul_le_of_le_one_left (by positivity) (u.weights_apply_le_one i)
    exact (Finset.sum_le_sum fun i _ ↦ hterm i).trans_eq
      (by rw [← Finset.sum_mul, u.total_of_fintype, one_mul])
  have hstat := tdmd_static_regret_le (uniformSimplex_weights_pos d) f g σ hη lam hlam hB
    hg_bound hσ_bound u hsubgrad T
  have hlam_sum := sum_lam_klDrift_eq D κ hT; have hlam_sq := sum_lam_sq_mul_klDrift_eq D κ B hT
  have h_eta : Real.log d / η + η * (∑ _t ∈ Finset.range T, G ^ 2) =
      (1 / c_η + c_η * G ^ 2) * Real.sqrt ((T : ℝ) * Real.log d) := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; dsimp [η]
    rw [Real.sqrt_div hlog.le (T : ℝ), Real.sqrt_mul hTp.le (Real.log d)]
    field_simp [hc_η.ne', (Real.sqrt_pos.mpr hTp).ne', (Real.sqrt_pos.mpr hlog).ne']
    rw [Real.sq_sqrt hTp.le, Real.sq_sqrt hlog.le]; ring
  rw [show η * ∑ t ∈ Finset.range T, (G ^ 2 + (lam t) ^ 2 * B ^ 2) =
      η * (∑ _t ∈ Finset.range T, G ^ 2) +
        c_η * Real.sqrt (Real.log d / (T : ℝ)) * κ ^ 2 * B ^ 2 *
          (∑ t ∈ Finset.range (T - 1), klDrift D t) by
      rw [Finset.sum_add_distrib, mul_add, hlam_sq]; dsimp [η]; ring,
    show 2 * B * (∑ t ∈ Finset.range T, lam t) =
      2 * κ * B * (∑ t ∈ Finset.range (T - 1), Real.sqrt (klDrift D t)) by rw [hlam_sum]; ring]
    at hstat
  linarith [div_le_div_of_nonneg_right hkl_unif hη.le]

private noncomputable def twoPointBoolPMF (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : PMF Bool :=
  PMF.ofFintype (fun b : Bool ↦ ENNReal.ofReal (if b then p else 1 - p)) (by
    rw [Fintype.sum_bool]
    simp only [↓reduceIte, Bool.false_eq_true, ← ENNReal.ofReal_add hp0 (sub_nonneg.mpr hp1),
      add_sub_cancel, ENNReal.ofReal_one])

private lemma twoPointBoolPMF_real {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (twoPointBoolPMF p hp0 hp1).toMeasure.real {true} = p ∧
      (twoPointBoolPMF p hp0 hp1).toMeasure.real {false} = 1 - p := by
  simp [Measure.real, twoPointBoolPMF, ENNReal.toReal_ofReal hp0,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hp1)]

private lemma twoExpert_logRatio_step {x : StdSimplex ℝ (Fin 2)}
    (hx : ∀ i : Fin 2, 0 < x.weights i) (g σ : Fin 2 → ℝ) (η lam : ℝ) :
    Real.log ((tdmdStep x g σ η lam).weights 1 / (tdmdStep x g σ η lam).weights 0) =
      Real.log (x.weights 1 / x.weights 0) + η * ((g 0 - g 1) + lam * (σ 0 - σ 1)) := by
  have hZ := tdmdPartition_pos x g σ η lam
  have hratio : (tdmdStep x g σ η lam).weights 1 / (tdmdStep x g σ η lam).weights 0 =
      (x.weights 1 / x.weights 0) * Real.exp (η * ((g 0 - g 1) + lam * (σ 0 - σ 1))) := by
    rw [tdmdStep_weights_apply, tdmdStep_weights_apply,
      show (x.weights 1 * Real.exp (-η * (g 1 + lam * σ 1)) / tdmdPartition x g σ η lam) /
          (x.weights 0 * Real.exp (-η * (g 0 + lam * σ 0)) / tdmdPartition x g σ η lam) =
        (x.weights 1 / x.weights 0) *
          (Real.exp (-η * (g 1 + lam * σ 1)) / Real.exp (-η * (g 0 + lam * σ 0))) by
        field_simp [hZ.ne', (hx 0).ne'], ← Real.exp_sub]
    congr 2; ring
  rw [hratio, Real.log_mul (div_pos (hx 1) (hx 0)).ne' (Real.exp_pos _).ne', Real.log_exp]

/-- Reusable two-expert single-switch lower bound with horizon- and algorithm-independent
`[0, s]`-bounded linear loss `ell`: for any scale `0 < s ≤ 1`, there exists a `[0, s]`-bounded
measurable linear loss `ell` on `StdSimplex ℝ (Fin 2) × Bool` such that for every half-horizon
`m ≥ 1` (`T = 2 * m`), switching from `Bernoulli(1/4)` to `Bernoulli(3/4)` at round `m` yields
finite KL drift, `klDriftPathLength D (2 * m) ≤ 1`, `∑ t ∈ range (2 * m - 1), √(klDrift D t) ≤ 1`,
`s`-Lipschitz convex linear expected losses with `|g t i| ≤ s`, and TD-MD dynamic regret
`≥ (m : ℝ) * s / 4` for every `c_η > 0` and `κ ≥ 0`. -/
theorem tdmd_single_switch_loss_regret_lb {s : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) :
    ∃ ell : StdSimplex ℝ (Fin 2) → Bool → ℝ,
      (∀ x, Measurable (ell x)) ∧
      (∀ x z, ell x z ∈ Icc (0 : ℝ) 1) ∧
      (∀ x z, ell x z ∈ Icc (0 : ℝ) s) ∧
      ∀ {m : ℕ}, 1 ≤ m →
        ∃ (D : ℕ → Measure Bool) (g : ℕ → Fin 2 → ℝ) (xStar : ℕ → StdSimplex ℝ (Fin 2)),
          (∀ t, IsProbabilityMeasure (D t)) ∧
          (∀ t, klDiv (D (t + 1)) (D t) ≠ ∞) ∧
          klDriftPathLength D (2 * m) ≤ 1 ∧
          (∑ t ∈ Finset.range (2 * m - 1), Real.sqrt (klDrift D t)) ≤ 1 ∧
          (∀ t x y, |expectedLoss ell (D t) x - expectedLoss ell (D t) y| ≤
            s * ∑ i : Fin 2, |x.weights i - y.weights i|) ∧
          IsConvexLipschitzLoss Set.univ s
            (fun t (x : Fin 2 → ℝ) ↦ ∑ i : Fin 2, g t i * x i) ∧
          (∀ t (x : StdSimplex ℝ (Fin 2)),
            expectedLoss ell (D t) x = ∑ i : Fin 2, g t i * x.weights i) ∧
          (∀ t, IsMinOn (expectedLoss ell (D t)) Set.univ (xStar t)) ∧
          (∀ t (x u : StdSimplex ℝ (Fin 2)),
            expectedLoss ell (D t) x - expectedLoss ell (D t) u =
              ∑ i : Fin 2, g t i * (x.weights i - u.weights i)) ∧
          (∀ t i, |g t i| ≤ s) ∧
          ∀ {c_η κ : ℝ}, 0 < c_η → 0 ≤ κ →
            (m : ℝ) * s / 4 ≤ Optimization.dynamicRegret (fun t ↦ expectedLoss ell (D t))
              (tdmdTrajectory (uniformSimplex 2) g (fun _ _ ↦ 0)
                (fun _ ↦ c_η * Real.sqrt (Real.log 2 / ((2 * m : ℕ) : ℝ)))
                (fun r ↦ if r = 0 then 0 else κ * Real.sqrt (klDrift D (r - 1))))
              xStar (2 * m) := by
  let ell : StdSimplex ℝ (Fin 2) → Bool → ℝ :=
    fun x b ↦ s * (if b then x.weights 0 else x.weights 1)
  have hell_meas : ∀ x, Measurable (ell x) := fun _ ↦ measurable_of_finite _
  have hell_mem_s : ∀ x z, ell x z ∈ Icc (0 : ℝ) s := fun x z ↦ by
    cases z
    · simp only [mul_ite, Bool.false_eq_true, ↓reduceIte, mem_Icc, ell]
      exact ⟨mul_nonneg hs.le (x.weights_nonneg 1),
        mul_le_of_le_one_right hs.le (x.weights_apply_le_one 1)⟩
    · simp only [↓reduceIte, mem_Icc, ell]
      exact ⟨mul_nonneg hs.le (x.weights_nonneg 0),
        mul_le_of_le_one_right hs.le (x.weights_apply_le_one 0)⟩
  have hell_mem_one : ∀ x z, ell x z ∈ Icc (0 : ℝ) 1 := fun x z ↦
    ⟨(hell_mem_s x z).1, (hell_mem_s x z).2.trans hs1⟩
  let p0 := twoPointBoolPMF (1 / 4) (by norm_num) (by norm_num)
  let p1 := twoPointBoolPMF (3 / 4) (by norm_num) (by norm_num)
  have hp0t : p0.toMeasure.real {true} = 1 / 4 :=
    (twoPointBoolPMF_real (p := 1 / 4) (by norm_num) (by norm_num)).1
  have hp0f : p0.toMeasure.real {false} = 3 / 4 := by
    have h := (twoPointBoolPMF_real (p := 1 / 4) (by norm_num) (by norm_num)).2
    norm_num at h; exact h
  have hp1t : p1.toMeasure.real {true} = 3 / 4 :=
    (twoPointBoolPMF_real (p := 3 / 4) (by norm_num) (by norm_num)).1
  have hp1f : p1.toMeasure.real {false} = 1 / 4 := by
    have h := (twoPointBoolPMF_real (p := 3 / 4) (by norm_num) (by norm_num)).2
    norm_num at h; exact h
  obtain ⟨hkl10_fin, hkl10_real⟩ := klDiv_pmf_eq p1 p0 fun b hb ↦ by
    cases b <;> simp [p0, twoPointBoolPMF] at hb; linarith
  have hkl10_le : (klDiv p1.toMeasure p0.toMeasure).toReal ≤ 1 := by
    rw [hkl10_real, discreteKLDiv_eq_sum, Fintype.sum_bool]
    have h0t : (p0 true).toReal = 1 / 4 := by simp [p0, twoPointBoolPMF]
    have h0f : (p0 false).toReal = 3 / 4 := by simp [p0, twoPointBoolPMF]; norm_num
    have h1t : (p1 true).toReal = 3 / 4 := by simp [p1, twoPointBoolPMF]; norm_num
    have h1f : (p1 false).toReal = 1 / 4 := by simp [p1, twoPointBoolPMF]; norm_num
    rw [h0t, h0f, h1t, h1f, show (3 / 4 : ℝ) / (1 / 4) = 3 by norm_num,
      show (1 / 4 : ℝ) / (3 / 4) = 3⁻¹ by norm_num, Real.log_inv]
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)]
  refine ⟨ell, hell_meas, hell_mem_one, hell_mem_s, fun {m} hm ↦ ?_⟩
  let T : ℕ := 2 * m
  let D : ℕ → Measure Bool := fun t ↦ if t < m then p0.toMeasure else p1.toMeasure
  let g : ℕ → Fin 2 → ℝ := fun t ↦ if t < m then ![s / 4, 3 * s / 4] else ![3 * s / 4, s / 4]
  let σ : ℕ → Fin 2 → ℝ := fun _ _ ↦ 0
  let xStar : ℕ → StdSimplex ℝ (Fin 2) :=
    fun t ↦ if t < m then StdSimplex.single 0 else StdSimplex.single 1
  have hD_prob : ∀ t, IsProbabilityMeasure (D t) := fun t ↦ by
    dsimp [D]; split_ifs <;> infer_instance
  have hD_fin : ∀ t, klDiv (D (t + 1)) (D t) ≠ ∞ := fun t ↦ by
    by_cases h1 : t + 1 < m
    · simp only [D, h1, show t < m by omega, ↓reduceIte, klDiv_self]; exact ENNReal.zero_ne_top
    · by_cases h2 : t < m
      · simp only [D, h1, h2, ↓reduceIte]; exact hkl10_fin
      · simp only [D, h1, h2, ↓reduceIte, klDiv_self]; exact ENNReal.zero_ne_top
  have hdrift_zero : ∀ t, t ≠ m - 1 → klDrift D t = 0 := fun t ht ↦ by
    rw [klDrift_def]; dsimp [D]; split_ifs <;> first | simp [klDiv_self] | omega
  have hdrift_le1 : ∀ t, klDrift D t ≤ 1 := fun t ↦ by
    by_cases ht : t = m - 1
    · subst ht; rw [klDrift_def]
      simpa [D, show ¬ (m - 1 + 1 < m) by omega, show m - 1 < m by omega] using hkl10_le
    · rw [hdrift_zero t ht]; norm_num
  have hpath_le : klDriftPathLength D T ≤ 1 := by
    rw [klDriftPathLength_def, Finset.sum_eq_single (m - 1)
      (fun t _ ht ↦ by simp [hdrift_zero t ht])
      (fun h ↦ absurd (Finset.mem_range.mpr (by dsimp [T]; omega)) h)]
    exact (Real.sqrt_le_sqrt (by linarith [hdrift_le1 (m - 1)])).trans_eq Real.sqrt_one
  have hsum_sqrt_le : ∑ t ∈ Finset.range (T - 1), Real.sqrt (klDrift D t) ≤ 1 := by
    rw [Finset.sum_eq_single (m - 1) (fun t _ ht ↦ by simp [hdrift_zero t ht])
      (fun h ↦ absurd (Finset.mem_range.mpr (by dsimp [T]; omega)) h)]
    exact (Real.sqrt_le_sqrt (hdrift_le1 (m - 1))).trans_eq Real.sqrt_one
  have hexp_loss : ∀ (t : ℕ) (x : StdSimplex ℝ (Fin 2)),
      expectedLoss ell (D t) x = ∑ i : Fin 2, g t i * x.weights i := fun t x ↦ by
    rw [expectedLoss_def, integral_fintype Integrable.of_finite, Fintype.sum_bool, Fin.sum_univ_two]
    by_cases ht : t < m <;>
      · simp only [ht, ↓reduceIte, Fin.isValue, mul_ite, smul_eq_mul, Bool.false_eq_true,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, D, ell, g]
        first | (rw [hp0t, hp0f]; ring) | (rw [hp1t, hp1f]; ring)
  have hg_sum_abs : ∀ t, ∑ i : Fin 2, |g t i| = s := fun t ↦ by
    rw [Fin.sum_univ_two]; by_cases ht : t < m <;>
      · simp only [Fin.isValue, ht, ↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one, g]
        rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]; ring
  have hg_bound : ∀ t i, |g t i| ≤ s := fun t i ↦
    (Finset.single_le_sum (fun j _ ↦ abs_nonneg (g t j)) (Finset.mem_univ i)).trans_eq
      (hg_sum_abs t)
  have hlip_exp : ∀ t (x y : StdSimplex ℝ (Fin 2)),
      |expectedLoss ell (D t) x - expectedLoss ell (D t) y| ≤
        s * ∑ i : Fin 2, |x.weights i - y.weights i| := fun t x y ↦ by
    rw [hexp_loss, hexp_loss, ← Finset.sum_sub_distrib]
    exact (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ ↦ by
      rw [← mul_sub, abs_mul]
      exact mul_le_mul_of_nonneg_right (hg_bound t i) (abs_nonneg _)).trans_eq
      (Finset.mul_sum _ _ _).symm)
  have hlip_g :
      IsConvexLipschitzLoss Set.univ s (fun t (x : Fin 2 → ℝ) ↦ ∑ i : Fin 2, g t i * x i) := by
    refine ⟨hs.le, fun t ↦ ⟨?_, fun x _ y _ ↦ ?_⟩⟩
    · exact ({ toFun := fun x ↦ ∑ i : Fin 2, g t i * x i
               map_add' := fun u v ↦ by simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
               map_smul' := fun c u ↦ by
                 simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
                 exact Finset.sum_congr rfl fun _ _ ↦ by ring } : (Fin 2 → ℝ) →ₗ[ℝ] ℝ).convexOn
        convex_univ
    · rw [← Finset.sum_sub_distrib]
      calc |∑ i : Fin 2, (g t i * x i - g t i * y i)|
          ≤ ∑ i : Fin 2, |g t i| * ‖(x - y) i‖ := (Finset.abs_sum_le_sum_abs _ _).trans_eq
            (Finset.sum_congr rfl fun _ _ ↦ by rw [← mul_sub, abs_mul, Real.norm_eq_abs]; rfl)
        _ ≤ ∑ i : Fin 2, |g t i| * ‖x - y‖ := Finset.sum_le_sum fun i _ ↦
            mul_le_mul_of_nonneg_left (norm_le_pi_norm (x - y) i) (abs_nonneg _)
        _ = s * ‖x - y‖ := by rw [← Finset.sum_mul, hg_sum_abs t]
  have hmin : ∀ t, IsMinOn (expectedLoss ell (D t)) Set.univ (xStar t) := fun t x _ ↦ by
    change expectedLoss ell (D t) (xStar t) ≤ expectedLoss ell (D t) x
    rw [hexp_loss, hexp_loss, Fin.sum_univ_two, Fin.sum_univ_two]
    have hsum := x.total_of_fintype; rw [Fin.sum_univ_two] at hsum
    by_cases ht : t < m
    · simp only [Fin.isValue, ht, ↓reduceIte, Matrix.cons_val_zero, StdSimplex.weights_single,
        Finsupp.single_eq_same, mul_one, Matrix.cons_val_one, Matrix.cons_val_fin_one, ne_eq,
        one_ne_zero, not_false_eq_true, Finsupp.single_eq_of_ne, mul_zero, add_zero, ge_iff_le, g,
        xStar]
      have hpos : 0 ≤ (s / 2) * x.weights 1 := mul_nonneg (by positivity) (x.weights_nonneg 1)
      have hdiff : (s / 4 * x.weights 0 + 3 * s / 4 * x.weights 1) - (s / 4) =
          (s / 2) * x.weights 1 := by
        calc _ = s / 4 * (x.weights 0 + x.weights 1 - 1) + (s / 2) * x.weights 1 := by ring
          _ = _ := by rw [hsum]; ring
      linarith
    · simp only [Fin.isValue, ht, ↓reduceIte, Matrix.cons_val_zero, StdSimplex.weights_single,
        ne_eq, zero_ne_one, not_false_eq_true, Finsupp.single_eq_of_ne, mul_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, Finsupp.single_eq_same, mul_one, zero_add,
        ge_iff_le, g, xStar]
      have hpos : 0 ≤ (s / 2) * x.weights 0 := mul_nonneg (by positivity) (x.weights_nonneg 0)
      have hdiff : (3 * s / 4 * x.weights 0 + s / 4 * x.weights 1) - (s / 4) =
          (s / 2) * x.weights 0 := by
        calc _ = s / 4 * (x.weights 0 + x.weights 1 - 1) + (s / 2) * x.weights 0 := by ring
          _ = _ := by rw [hsum]; ring
      linarith
  have hsubg : ∀ t (x u : StdSimplex ℝ (Fin 2)),
      expectedLoss ell (D t) x - expectedLoss ell (D t) u =
        ∑ i : Fin 2, g t i * (x.weights i - u.weights i) := fun t x u ↦ by
    rw [hexp_loss, hexp_loss, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  refine ⟨D, g, xStar, hD_prob, hD_fin, hpath_le, hsum_sqrt_le, hlip_exp, hlip_g, hexp_loss,
    hmin, hsubg, hg_bound, ?_⟩
  intro c_η κ hc_η _
  let η : ℝ := c_η * Real.sqrt (Real.log 2 / (T : ℝ))
  have hη_pos : 0 < η := mul_pos hc_η
    (Real.sqrt_pos.mpr (div_pos (Real.log_pos one_lt_two) (Nat.cast_pos.mpr (by omega))))
  let lam : ℕ → ℝ := fun r ↦ if r = 0 then 0 else κ * Real.sqrt (klDrift D (r - 1))
  let xSeq := tdmdTrajectory (uniformSimplex 2) g σ (fun _ ↦ η) lam
  have hx_pos := tdmdTrajectory_weights_pos (uniformSimplex_weights_pos 2) g σ (fun _ ↦ η) lam
  have hlog_le_m : ∀ t ≤ m,
      Real.log ((xSeq t).weights 1 / (xSeq t).weights 0) = -((t : ℝ) * s / 2) * η := fun t ht ↦ by
    induction t with
    | zero => simp [xSeq, uniformSimplex_weights_apply]
    | succ t ih =>
      have ht_lt : t < m := Nat.lt_of_succ_le ht
      rw [show xSeq (t + 1) = tdmdStep (xSeq t) (g t) (σ t) η (lam t) from rfl,
        twoExpert_logRatio_step (hx_pos t), ih ht_lt.le,
        show g t 0 - g t 1 = -s / 2 by simp [g, ht_lt]; ring]
      simp only [σ, sub_self, mul_zero, add_zero, Nat.cast_add, Nat.cast_one]; ring
  have hlog_ge_m : ∀ j : ℕ, Real.log ((xSeq (m + j)).weights 1 / (xSeq (m + j)).weights 0) =
      -(((m : ℝ) - (j : ℝ)) * s / 2) * η := fun j ↦ by
    induction j with
    | zero => rw [add_zero, Nat.cast_zero, sub_zero]; exact hlog_le_m m le_rfl
    | succ j ih =>
      have hnot : ¬ m + j < m := by omega
      rw [show m + (j + 1) = (m + j) + 1 by omega,
        show xSeq ((m + j) + 1) = tdmdStep (xSeq (m + j)) (g (m + j)) (σ (m + j)) η (lam (m + j))
          from rfl, twoExpert_logRatio_step (hx_pos (m + j)), ih,
        show g (m + j) 0 - g (m + j) 1 = s / 2 by simp [g, hnot]; ring]
      simp only [σ, sub_self, mul_zero, add_zero, Nat.cast_add, Nat.cast_one]; ring
  have hx_half : ∀ j < m, 1 / 2 ≤ (xSeq (m + j)).weights 0 := fun j hj ↦ by
    have hlog_np : Real.log ((xSeq (m + j)).weights 1 / (xSeq (m + j)).weights 0) ≤ 0 := by
      rw [hlog_ge_m j]
      have hjm : (j : ℝ) ≤ (m : ℝ) := by exact_mod_cast hj.le
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr
        (div_nonneg (mul_nonneg (sub_nonneg.mpr hjm) hs.le) (by norm_num))) hη_pos.le
    have h1le0 := (div_le_one (hx_pos (m + j) 0)).mp ((Real.log_nonpos_iff
      (div_pos (hx_pos (m + j) 1) (hx_pos (m + j) 0)).le).mp hlog_np)
    have hsum := (xSeq (m + j)).total_of_fintype; rw [Fin.sum_univ_two] at hsum; linarith
  have hreg1 : 0 ≤ ∑ t ∈ Finset.range m,
      (expectedLoss ell (D t) (xSeq t) - expectedLoss ell (D t) (xStar t)) :=
    Finset.sum_nonneg fun t _ ↦ sub_nonneg.mpr (hmin t (Set.mem_univ _))
  have hreg2 : (m : ℝ) * s / 4 ≤ ∑ j ∈ Finset.range m,
      (expectedLoss ell (D (m + j)) (xSeq (m + j)) -
        expectedLoss ell (D (m + j)) (xStar (m + j))) := by
    calc (m : ℝ) * s / 4 = ∑ _j ∈ Finset.range m, (s / 4 : ℝ) := by simp; ring
      _ ≤ _ := Finset.sum_le_sum fun j hj ↦ by
        have hjm := Finset.mem_range.mp hj; have hnot : ¬ m + j < m := by omega
        rw [hexp_loss, hexp_loss, Fin.sum_univ_two, Fin.sum_univ_two]
        have hsum := (xSeq (m + j)).total_of_fintype; rw [Fin.sum_univ_two] at hsum
        simp only [Fin.isValue, hnot, ↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one, StdSimplex.weights_single, ne_eq, zero_ne_one,
          not_false_eq_true, Finsupp.single_eq_of_ne, mul_zero, Finsupp.single_eq_same, mul_one,
          zero_add, ge_iff_le, g, xStar]
        have hlb := mul_le_mul_of_nonneg_left (hx_half j hjm) (by positivity : 0 ≤ s / 2)
        have hdiff : (3 * s / 4 * (xSeq (m + j)).weights 0 +
            s / 4 * (xSeq (m + j)).weights 1) - s / 4 = (s / 2) * (xSeq (m + j)).weights 0 := by
          calc _ = s / 4 * ((xSeq (m + j)).weights 0 + (xSeq (m + j)).weights 1 - 1) +
              (s / 2) * (xSeq (m + j)).weights 0 := by ring
            _ = _ := by rw [hsum]; ring
        linarith
  rw [Optimization.dynamicRegret_def,
    show Finset.range (2 * m) = Finset.range (m + m) by ring_nf, Finset.sum_range_add]
  linarith

/-- Reusable two-expert single-switch lower bound: for any `m ≥ 1` (`T = 2 * m`), scale
`0 < s ≤ 1`, `c_η > 0`, and `κ ≥ 0`, there exist `D`, `[0, s]`-bounded linear loss `ell`,
gradients `|g t i| ≤ s`, and minimizers `xStar` with finite consecutive KL drift,
`klDriftPathLength D (2 * m) ≤ 1`, `∑ t ∈ range (2 * m - 1), √(klDrift D t) ≤ 1`, and TD-MD
dynamic regret at least `(m : ℝ) * s / 4`. -/
theorem tdmd_single_switch_regret_lb {m : ℕ} (hm : 1 ≤ m) {s c_η κ : ℝ}
    (hs : 0 < s) (hs1 : s ≤ 1) (hc_η : 0 < c_η) (hκ : 0 ≤ κ) :
    ∃ (D : ℕ → Measure Bool) (ell : StdSimplex ℝ (Fin 2) → Bool → ℝ)
      (g : ℕ → Fin 2 → ℝ) (xStar : ℕ → StdSimplex ℝ (Fin 2)),
      (∀ t, IsProbabilityMeasure (D t)) ∧
      (∀ t, klDiv (D (t + 1)) (D t) ≠ ∞) ∧
      klDriftPathLength D (2 * m) ≤ 1 ∧
      (∑ t ∈ Finset.range (2 * m - 1), Real.sqrt (klDrift D t)) ≤ 1 ∧
      (∀ x, Measurable (ell x)) ∧
      (∀ x z, ell x z ∈ Icc (0 : ℝ) 1) ∧
      (∀ x z, ell x z ∈ Icc (0 : ℝ) s) ∧
      (∀ t x y, |expectedLoss ell (D t) x - expectedLoss ell (D t) y| ≤
        s * ∑ i : Fin 2, |x.weights i - y.weights i|) ∧
      IsConvexLipschitzLoss Set.univ s
        (fun t (x : Fin 2 → ℝ) ↦ ∑ i : Fin 2, g t i * x i) ∧
      (∀ t (x : StdSimplex ℝ (Fin 2)),
        expectedLoss ell (D t) x = ∑ i : Fin 2, g t i * x.weights i) ∧
      (∀ t, IsMinOn (expectedLoss ell (D t)) Set.univ (xStar t)) ∧
      (∀ t (x u : StdSimplex ℝ (Fin 2)),
        expectedLoss ell (D t) x - expectedLoss ell (D t) u =
          ∑ i : Fin 2, g t i * (x.weights i - u.weights i)) ∧
      (∀ t i, |g t i| ≤ s) ∧
      (m : ℝ) * s / 4 ≤ Optimization.dynamicRegret (fun t ↦ expectedLoss ell (D t))
        (tdmdTrajectory (uniformSimplex 2) g (fun _ _ ↦ 0)
          (fun _ ↦ c_η * Real.sqrt (Real.log 2 / ((2 * m : ℕ) : ℝ)))
          (fun r ↦ if r = 0 then 0 else κ * Real.sqrt (klDrift D (r - 1))))
        xStar (2 * m) := by
  obtain ⟨ell, hell_meas, hell_one, hell_s, hinst⟩ := tdmd_single_switch_loss_regret_lb hs hs1
  obtain ⟨D, g, xStar, hD, hfin, hpath, hsum, hlip_exp, hlip_g, hexp, hmin, hsubg, hg, hreg⟩ :=
    hinst hm
  exact ⟨D, ell, g, xStar, hD, hfin, hpath, hsum, hell_meas, hell_one, hell_s,
    hlip_exp, hlip_g, hexp, hmin, hsubg, hg, hreg hc_η hκ⟩

/-- Counterexample to Theorem 2 (`\label{thm:tdmd-regret}`, `main.tex:243-256`):
for every `G > 0`, `B ≥ 0`, `κ ≥ 0`, `c_η > 0`, and claimed universal constants `C₀, C₁, C₂ : ℝ`,
there exists a two-expert sequential prediction instance with `[0, 1]`-bounded linear losses
`ell` (so `expectedLoss ell (D t)` agrees on `StdSimplex ℝ (Fin 2)` with a convex `G`-Lipschitz
affine loss on `Fin 2 → ℝ`), exact subgradients `|g t i| ≤ G`, bounded stress `|σ t i| ≤ B`,
finite consecutive KL drift `klDiv (D (t + 1)) (D t) ≠ ∞` (`S_T ≤ 1`), and step size
`η = c_η √(log 2 / T)`, `λ_t = κ √(ε_t)` whose dynamic regret exceeds
`C₀ √(T log 2) + C₁ G S_T + C₂ κ B ∑_{t < T - 1} √ε_{t+1}`. -/
theorem tdmd_dynamic_regret_counterexample :
    ∀ {G B κ c_η : ℝ}, 0 < G → 0 ≤ B → 0 ≤ κ → 0 < c_η → ∀ C₀ C₁ C₂ : ℝ,
      ∃ (T : ℕ) (D : ℕ → Measure Bool) (ell : StdSimplex ℝ (Fin 2) → Bool → ℝ)
        (g σ : ℕ → Fin 2 → ℝ) (xStar : ℕ → StdSimplex ℝ (Fin 2)),
        1 ≤ T ∧ (∀ t, IsProbabilityMeasure (D t)) ∧ (∀ t, klDiv (D (t + 1)) (D t) ≠ ∞) ∧
        (∀ x, Measurable (ell x)) ∧ (∀ x z, ell x z ∈ Icc (0 : ℝ) 1) ∧
        (∀ t x y, |expectedLoss ell (D t) x - expectedLoss ell (D t) y| ≤
          G * ∑ i : Fin 2, |x.weights i - y.weights i|) ∧
        IsConvexLipschitzLoss Set.univ G (fun t (x : Fin 2 → ℝ) ↦ ∑ i : Fin 2, g t i * x i) ∧
        (∀ t (x : StdSimplex ℝ (Fin 2)),
          expectedLoss ell (D t) x = ∑ i : Fin 2, g t i * x.weights i) ∧
        (∀ t, IsMinOn (expectedLoss ell (D t)) Set.univ (xStar t)) ∧
        (∀ t (x u : StdSimplex ℝ (Fin 2)),
          expectedLoss ell (D t) x - expectedLoss ell (D t) u =
            ∑ i : Fin 2, g t i * (x.weights i - u.weights i)) ∧
        (∀ t i, |g t i| ≤ G) ∧ (∀ t i, |σ t i| ≤ B) ∧
        C₀ * Real.sqrt ((T : ℝ) * Real.log 2) + C₁ * G * klDriftPathLength D T +
          C₂ * κ * B * (∑ t ∈ Finset.range (T - 1), Real.sqrt (klDrift D t)) <
          Optimization.dynamicRegret (fun t ↦ expectedLoss ell (D t))
            (tdmdTrajectory (uniformSimplex 2) g σ
              (fun _ ↦ c_η * Real.sqrt (Real.log 2 / (T : ℝ)))
              (fun s ↦ if s = 0 then 0 else κ * Real.sqrt (klDrift D (s - 1)))) xStar T := by
  intro G B κ c_η hG hB hκ hc_η C₀ C₁ C₂
  let s : ℝ := min 1 G
  have hs_pos : 0 < s := lt_min zero_lt_one hG
  have hs1 : s ≤ 1 := min_le_left 1 G
  have hsG : s ≤ G := min_le_right 1 G
  let A : ℝ := |C₀| * Real.sqrt (2 * Real.log 2)
  let K : ℝ := |C₁| * G + |C₂| * κ * B
  have hA_nn : 0 ≤ A := by positivity
  have hK_nn : 0 ≤ K := by positivity
  obtain ⟨k, hk⟩ := exists_nat_gt ((4 * A + 4 * K + 5) / s)
  have hdiv_ge1 : (1 : ℝ) ≤ (4 * A + 4 * K + 5) / s :=
    (one_le_div hs_pos).mpr (by linarith)
  have hk1 : 1 ≤ k := by exact_mod_cast (by linarith : (1 : ℝ) ≤ (k : ℝ))
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
  let m : ℕ := k ^ 2
  let T : ℕ := 2 * m
  have hm1 : 1 ≤ m := by dsimp [m]; nlinarith
  obtain ⟨D, ell, g, xStar, hD, hfin, hpath_le, hsum_sqrt_le, hmeas, hell1, _, hlip_exp,
    hlip_g, hexp, hmin, hsubg, hg_s, hreg_lb⟩ :=
    tdmd_single_switch_regret_lb hm1 hs_pos hs1 hc_η hκ
  let σ : ℕ → Fin 2 → ℝ := fun _ _ ↦ 0
  refine ⟨T, D, ell, g, σ, xStar, by omega, hD, hfin, hmeas, hell1, ?_, ?_,
    hexp, hmin, hsubg, fun t i ↦ (hg_s t i).trans hsG,
    fun _ _ ↦ by simp only [σ, abs_zero]; exact hB, ?_⟩
  · intro t x y
    exact (hlip_exp t x y).trans
      (mul_le_mul_of_nonneg_right hsG (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))
  · refine ⟨hG.le, fun t ↦ ⟨(hlip_g.2 t).1, fun x hx y hy ↦ ?_⟩⟩
    exact ((hlip_g.2 t).2 x hx y hy).trans (mul_le_mul_of_nonneg_right hsG (norm_nonneg _))
  · have hmul_ub : ∀ (a b U : ℝ), 0 ≤ b → b ≤ U → a * b ≤ |a| * U := fun a b U hb0 hbU ↦
      (le_abs_self _).trans (by
        rw [abs_mul, abs_of_nonneg hb0]; exact mul_le_mul_of_nonneg_left hbU (abs_nonneg a))
    have hT_sqrt : Real.sqrt ((T : ℝ) * Real.log 2) = (k : ℝ) * Real.sqrt (2 * Real.log 2) := by
      rw [show (T : ℝ) * Real.log 2 = (k : ℝ) ^ 2 * (2 * Real.log 2) by
        dsimp [T, m]; push_cast; ring, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
    have h0 : C₀ * Real.sqrt ((T : ℝ) * Real.log 2) ≤ A * (k : ℝ) := by
      rw [hT_sqrt]; exact (hmul_ub C₀ _ _ (by positivity) le_rfl).trans_eq (by dsimp [A]; ring)
    have h1 := hmul_ub (C₁ * G) (klDriftPathLength D T) 1 (klDriftPathLength_nonneg D T) hpath_le
    rw [abs_mul, abs_of_nonneg hG.le, mul_one] at h1
    have h2 := hmul_ub (C₂ * κ * B) (∑ t ∈ Finset.range (T - 1), Real.sqrt (klDrift D t)) 1
      (Finset.sum_nonneg fun _ _ ↦ Real.sqrt_nonneg _) hsum_sqrt_le
    rw [abs_mul, abs_mul, abs_of_nonneg hκ, abs_of_nonneg hB, mul_one] at h2
    have hk_mul_s : 4 * A + 4 * K + 5 < (k : ℝ) * s := (div_lt_iff₀ hs_pos).mp hk
    have hm_eq : (m : ℝ) * s / 4 = (k : ℝ) * ((k : ℝ) * s / 4) := by
      dsimp [m]; push_cast; ring
    have hmul := mul_lt_mul_of_pos_left (show A + K + 1 < (k : ℝ) * s / 4 by linarith) hk_pos
    have hK_mul : K ≤ (k : ℝ) * K := le_mul_of_one_le_left hK_nn (by exact_mod_cast hk1)
    have hexpand : A * (k : ℝ) + (k : ℝ) * K + (k : ℝ) = (k : ℝ) * (A + K + 1) := by ring
    rw [← hm_eq] at hmul
    have hm_gt : A * (k : ℝ) + K < (m : ℝ) * s / 4 := by linarith
    dsimp [K] at hm_gt
    linarith [show (m : ℝ) * s / 4 ≤ Optimization.dynamicRegret (fun t ↦ expectedLoss ell (D t))
        (tdmdTrajectory (uniformSimplex 2) g σ
          (fun _ ↦ c_η * Real.sqrt (Real.log 2 / (T : ℝ)))
          (fun r ↦ if r = 0 then 0 else κ * Real.sqrt (klDrift D (r - 1)))) xStar T
      from hreg_lb]

end Papers.arxiv_2510_15222
