module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Matthias Chung, Deepanshu Verma, Max Collins, Amit N. Subrahmanya, Varuni Katti Sastry, and
Vishwas Rao, "Latent Twins", arXiv:2509.20615 (v1), https://arxiv.org/abs/2509.20615. Original
paper copyright (c) 2025 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2509_20615.Defs
public import Papers.arxiv_2509_20615.LinearODE
public import Papers.arxiv_2509_20615.ODEWellPosedness

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Latent Twins: Canonical ODE Benchmark Systems

This module formalizes the four canonical ODE benchmarks, their invariants, physics-aware
exponential Latent Twins, and local hypernetwork short-horizon error bounds from Section 4.1 of
Chung et al., *"Latent Twins"* (`arXiv:2509.20615v1`), under
standard Lean axioms:

1. **Harmonic Oscillator (`harmonicField`, `harmonicMatrix`, `harmonicEnergy`)**: `ω₀ = 2`, state
   `(1, 0)`, `T = 10`, Carathéodory well-posedness, energy conservation, trigonometric flow, and
   exact recovery plus perturbation bound for `linearLatentTwin 1 (harmonicMatrix ω₀)`.
2. **SIR Model (`sirField`)**: `β = 3/10`, `γ = 1/10`, simplex state `(99/100, 1/100, 0)`,
   `T = 60`, conservation of `S + I + R`, nonnegativity, monotonicity, and threshold `S ≤ γ / β`.
3. **Lotka–Volterra (`lotkaVolterraField`, `lotkaVolterraHamiltonian`)**: equilibrium `(20, 10)`,
   positive-quadrant invariance, and conservation of `δ u - γ log u + β v - α log v`.
4. **Lorenz–63 & Local Exponential Twin (`lorenzField`, `lorenzLyapunov`,
   `stateDependentExpLatentTwin`)**: negative divergence, absorbing Lyapunov sublevel sets, local
   hypernetwork `exp((t₂ - t₁) W(t₁, x₁, t₂)) x₁`, and short-horizon bound on `|t₂ - t₁| ≤ 4/10`.

## Main declarations

- `Papers.arxiv_2509_20615.harmonicOmega₀`, `harmonicOmega₀_def`, `harmonicInitState`,
  `harmonicHorizon`, `harmonicField`, `harmonicMatrix`, `harmonicEnergy`,
  `harmonicBenchmark_init_energy`, `harmonicField_eq_mulVec`, `harmonicField_wellposed`,
  `harmonic_energy_conserved`, `harmonic_closed_form`, `harmonic_physicsAware_exact`.
- `Papers.arxiv_2509_20615.sirBeta`, `sirGamma`, `sirInitState`, `sirHorizon`, `sirField`,
  `sirBenchmark_init_simplex`, `sirField_locally_wellposed`, `sir_total_population_conserved`,
  `sir_nonneg_and_monotone`, `sir_epidemic_threshold`.
- `Papers.arxiv_2509_20615.lvAlpha`, `lvBeta`, `lvDelta`, `lvGamma`, `lvInitState`, `lvHorizon`,
  `lotkaVolterraField`, `lotkaVolterraHamiltonian`, `lotkaVolterraBenchmark_equilibrium`,
  `lotkaVolterraField_locally_wellposed`, `lotkaVolterra_equilibrium`,
  `lotkaVolterra_positive_invariant`, `lotkaVolterra_hamiltonian_conserved`.
- `Papers.arxiv_2509_20615.lorenzSigma`, `lorenzRho`, `lorenzBeta`, `lorenzInitState`,
  `lorenzHorizon`, `lorenzLocalWindow`, `lorenzField`, `lorenzLyapunov`,
  `lorenzBenchmark_dissipative`, `lorenzField_locally_wellposed`, `lorenz_divergence_neg`,
  `lorenz_lyapunov_dissipative`, `lorenz_absorbing_sublevel_invariant`,
  `stateDependentExpLatentTwin`, `eval_stateDependentExpLatentTwin`,
  `stateDependentExpLatentTwin_const_eq_linearLatentTwin`,
  `lorenz_short_horizon_latentTwin_bound`.

## Source correspondence

- `main.tex` (`arXiv:2509.20615v1`), Section 4.1
  (`\label{subsec:odeexpt}`, lines 727–820).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2509_20615

open Filter MeasureTheory Set Topology
open scoped Matrix Matrix.Norms.L2Operator NNReal

section Helpers

private theorem hasDerivWithinAt_ofLp {n : ℕ} {x : ℝ → EuclideanSpace ℝ (Fin n)}
    {v : EuclideanSpace ℝ (Fin n)} {s : Set ℝ} {t : ℝ} (hx : HasDerivWithinAt x v s t)
    (i : Fin n) : HasDerivWithinAt (fun r ↦ (x r).ofLp i) (v.ofLp i) s t :=
  (EuclideanSpace.proj i (𝕜 := ℝ)).hasFDerivAt.comp_hasDerivWithinAt t hx

private theorem continuousOn_ofLp {n : ℕ} {x : ℝ → EuclideanSpace ℝ (Fin n)} {s : Set ℝ}
    (hx : ContinuousOn x s) (i : Fin n) : ContinuousOn (fun r ↦ (x r).ofLp i) s :=
  (EuclideanSpace.proj i (𝕜 := ℝ)).continuous.comp_continuousOn hx

private theorem abs_ofLp_le_norm {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    |x.ofLp i| ≤ ‖x‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x i

private theorem abs_const_mul_le (c a B : ℝ) (h : |a| ≤ B) : |c * a| ≤ |c| * B := by
  rw [abs_mul]; exact mul_le_mul_of_nonneg_left h (abs_nonneg c)

private theorem abs_mul_ofLp_sub_le {n : ℕ} {x y : EuclideanSpace ℝ (Fin n)} {R : ℝ}
    (hx : ‖x‖ ≤ R) (hy : ‖y‖ ≤ R) (i j : Fin n) :
    |x.ofLp i * x.ofLp j - y.ofLp i * y.ofLp j| ≤ 2 * R * ‖x - y‖ := by
  have hid : x.ofLp i * x.ofLp j - y.ofLp i * y.ofLp j =
      (x - y).ofLp i * x.ofLp j + y.ofLp i * (x - y).ofLp j := by simp; ring
  have h1 := mul_le_mul (abs_ofLp_le_norm (x - y) i) ((abs_ofLp_le_norm x j).trans hx)
    (abs_nonneg _) (norm_nonneg _)
  have h2 := mul_le_mul ((abs_ofLp_le_norm y i).trans hy) (abs_ofLp_le_norm (x - y) j)
    (abs_nonneg _) ((abs_nonneg _).trans ((abs_ofLp_le_norm y i).trans hy))
  have htri := abs_add_le ((x - y).ofLp i * x.ofLp j) (y.ofLp i * (x - y).ofLp j)
  rw [hid]; rw [abs_mul, abs_mul] at htri; linarith

private theorem norm_toLp2_le (a b : ℝ) : ‖WithLp.toLp 2 ![a, b]‖ ≤ |a| + |b| := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs]
  exact Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith [abs_nonneg a, abs_nonneg b]⟩

private theorem norm_toLp3_le (a b c : ℝ) : ‖WithLp.toLp 2 ![a, b, c]‖ ≤ |a| + |b| + |c| := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
  simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Fin.isValue, Matrix.cons_val_zero,
    Real.norm_eq_abs, sq_abs, Matrix.cons_val_one, Matrix.cons_val]
  exact Real.sqrt_le_iff.2 ⟨by positivity,
    by nlinarith [abs_nonneg a, abs_nonneg b, abs_nonneg c, sq_abs a, sq_abs b, sq_abs c]⟩

private theorem autonomous_locally_wellposed {E : Type*} [NormedAddCommGroup E] (G : E → E)
    (T : ℝ) (C : ℝ → ℝ) (hC : ∀ R, 0 ≤ R → 0 ≤ C R)
    (hlip : ∀ R, 0 ≤ R → ∀ x y : E, ‖x‖ ≤ R → ‖y‖ ≤ R → ‖G x - G y‖ ≤ C R * ‖x - y‖) :
    (∀ x, AEStronglyMeasurable (fun _ : ℝ ↦ G x) (volume.restrict (Set.Icc 0 T))) ∧
    (∀ x, ContinuousOn (fun _ : ℝ ↦ G x) (Set.Icc 0 T)) ∧
    (∀ R : ℝ, 0 ≤ R → ∃ K : ℝ≥0, ∀ _t ∈ Set.Icc 0 T,
      LipschitzOnWith K (fun x ↦ G x) (Metric.closedBall 0 R)) := by
  refine ⟨fun _ ↦ aestronglyMeasurable_const, fun _ ↦ continuousOn_const, fun R hR ↦ ?_⟩
  let K : ℝ≥0 := ⟨C R, hC R hR⟩
  have hK : (K : ℝ) = C R := rfl
  refine ⟨K, fun _ _ ↦ LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right] at hx hy
  rw [dist_eq_norm, dist_eq_norm, hK]; exact hlip R hR x y hx hy

private theorem nonpos_of_hasDerivWithinAt_nonpos_Icc {g g' : ℝ → ℝ} {t₁ t₂ : ℝ}
    (hg : ∀ t ∈ Set.Icc t₁ t₂, HasDerivWithinAt g (g' t) (Set.Icc t₁ t₂) t)
    (hg' : ∀ t ∈ Set.Icc t₁ t₂, g' t ≤ 0) {t : ℝ} (ht : t ∈ Set.Icc t₁ t₂) : g t ≤ g t₁ :=
  antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc t₁ t₂)
    (fun s hs ↦ (hg s hs).continuousWithinAt)
    (fun s hs ↦ (hg s (interior_subset hs)).mono interior_subset)
    (fun s hs ↦ hg' s (interior_subset hs)) ⟨le_rfl, ht.1.trans ht.2⟩ ht ht.1

private theorem nonneg_of_hasDerivWithinAt_nonneg_Icc {g g' : ℝ → ℝ} {t₁ t₂ : ℝ}
    (hg : ∀ t ∈ Set.Icc t₁ t₂, HasDerivWithinAt g (g' t) (Set.Icc t₁ t₂) t)
    (hg' : ∀ t ∈ Set.Icc t₁ t₂, 0 ≤ g' t) {t : ℝ} (ht : t ∈ Set.Icc t₁ t₂) : g t₁ ≤ g t := by
  linarith [nonpos_of_hasDerivWithinAt_nonpos_Icc (g := fun s ↦ -g s) (g' := fun s ↦ -g' s)
    (fun s hs ↦ (hg s hs).neg) (fun s hs ↦ neg_nonpos.2 (hg' s hs)) ht]

private theorem eq_of_hasDerivWithinAt_zero_Icc {g : ℝ → ℝ} {t₁ t₂ : ℝ}
    (hg : ∀ t ∈ Set.Icc t₁ t₂, HasDerivWithinAt g 0 (Set.Icc t₁ t₂) t)
    {t : ℝ} (ht : t ∈ Set.Icc t₁ t₂) : g t = g t₁ :=
  le_antisymm (nonpos_of_hasDerivWithinAt_nonpos_Icc hg (fun _ _ ↦ le_rfl) ht)
    (nonneg_of_hasDerivWithinAt_nonneg_Icc hg (fun _ _ ↦ le_rfl) ht)

private theorem exists_exp_factor_of_hasDerivWithinAt_mul {y r : ℝ → ℝ} {t₁ t₂ : ℝ}
    (ht₁₂ : t₁ ≤ t₂) (hr : ContinuousOn r (Set.Icc t₁ t₂))
    (hy : ∀ t ∈ Set.Icc t₁ t₂, HasDerivWithinAt y (r t * y t) (Set.Icc t₁ t₂) t) :
    ∃ F : ℝ → ℝ, ∀ t ∈ Set.Icc t₁ t₂, y t = y t₁ * Real.exp (F t) := by
  let clamp : ℝ → ℝ := fun s ↦ max t₁ (min t₂ s)
  have hclamp_eq : ∀ s ∈ Set.Icc t₁ t₂, clamp s = s :=
    fun s hs ↦ by simp [clamp, min_eq_right hs.2, max_eq_right hs.1]
  have hr_cont : Continuous (fun s ↦ r (clamp s)) := hr.comp_continuous
    (continuous_const.max (continuous_const.min continuous_id))
    fun s ↦ ⟨le_max_left _ _, max_le ht₁₂ (min_le_left _ _)⟩
  let F : ℝ → ℝ := fun t ↦ ∫ s in t₁..t, r (clamp s)
  let g : ℝ → ℝ := fun t ↦ y t * Real.exp (-F t)
  have hg_deriv : ∀ t ∈ Set.Icc t₁ t₂, HasDerivWithinAt g 0 (Set.Icc t₁ t₂) t := fun t ht ↦ by
    have hF : HasDerivAt F (r t) t := by
      have h := intervalIntegral.integral_hasDerivAt_right (hr_cont.intervalIntegrable t₁ t)
        hr_cont.aestronglyMeasurable.stronglyMeasurableAtFilter hr_cont.continuousAt
      rwa [hclamp_eq t ht] at h
    convert (hy t ht).mul (hF.neg.exp).hasDerivWithinAt using 1; ring
  refine ⟨F, fun t ht ↦ ?_⟩
  have hgt : g t = y t₁ := (eq_of_hasDerivWithinAt_zero_Icc hg_deriv ht).trans
    (by simp [g, F, intervalIntegral.integral_same])
  calc
    y t = g t * Real.exp (F t) := by
      dsimp [g]; rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
    _ = y t₁ * Real.exp (F t) := by rw [hgt]

end Helpers

/-! ### 1. Harmonic Oscillator (`main.tex` lines 732, 798–808) -/

section HarmonicOscillator

/-- Benchmark angular frequency `ω₀ = 2` for the harmonic oscillator. -/
def harmonicOmega₀ : ℝ := 2
/-- Definitional value of `harmonicOmega₀`. -/
theorem harmonicOmega₀_def : harmonicOmega₀ = 2 := by rfl
/-- Benchmark initial state `(x, v) = (1, 0)` for the harmonic oscillator. -/
noncomputable def harmonicInitState : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
/-- Definitional value of `harmonicInitState`. -/
theorem harmonicInitState_def : harmonicInitState = WithLp.toLp 2 ![1, 0] := by rfl
/-- Benchmark simulation horizon `T = 10` for the harmonic oscillator. -/
def harmonicHorizon : ℝ := 10
/-- Definitional value of `harmonicHorizon`. -/
theorem harmonicHorizon_def : harmonicHorizon = 10 := by rfl

/-- Harmonic oscillator vector field `x' = v`, `v' = -ω₀² x` on `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def harmonicField (ω₀ : ℝ) :
    EuclideanSpace ℝ (Fin 2) → ℝ → EuclideanSpace ℝ (Fin 2) :=
  fun state _t ↦ WithLp.toLp 2 ![state.ofLp 1, -(ω₀ ^ 2 * state.ofLp 0)]
/-- Definitional unfolding of `harmonicField`. -/
theorem harmonicField_def (ω₀ : ℝ) : harmonicField ω₀ =
    fun state _ ↦ WithLp.toLp 2 ![state.ofLp 1, -(ω₀ ^ 2 * state.ofLp 0)] := by rfl
/-- Pointwise evaluation of `harmonicField`. -/
@[simp, grind =] theorem harmonicField_apply (ω₀ : ℝ) (state : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    harmonicField ω₀ state t = WithLp.toLp 2 ![state.ofLp 1, -(ω₀ ^ 2 * state.ofLp 0)] := by rfl

/-- System matrix `M = [[0, 1], [-ω₀², 0]]` for the harmonic oscillator. -/
def harmonicMatrix (ω₀ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 1], ![-(ω₀ ^ 2), 0]]
/-- Definitional unfolding of `harmonicMatrix`. -/
theorem harmonicMatrix_def (ω₀ : ℝ) :
    harmonicMatrix ω₀ = Matrix.of ![![0, 1], ![-(ω₀ ^ 2), 0]] := by rfl
/-- Entrywise evaluation of `harmonicMatrix`. -/
@[simp, grind =] theorem harmonicMatrix_apply (ω₀ : ℝ) (i j : Fin 2) :
    harmonicMatrix ω₀ i j = ![![0, 1], ![-(ω₀ ^ 2), 0]] i j := by rfl

/-- Total mechanical energy `(ω₀² x² + v²) / 2` of the harmonic oscillator. -/
noncomputable def harmonicEnergy (ω₀ : ℝ) (state : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (ω₀ ^ 2 * (state.ofLp 0) ^ 2 + (state.ofLp 1) ^ 2) / 2
/-- Definitional unfolding of `harmonicEnergy`. -/
theorem harmonicEnergy_def (ω₀ : ℝ) : harmonicEnergy ω₀ =
    fun state ↦ (ω₀ ^ 2 * (state.ofLp 0) ^ 2 + (state.ofLp 1) ^ 2) / 2 := by rfl
/-- Pointwise evaluation of `harmonicEnergy`. -/
@[simp, grind =] theorem harmonicEnergy_apply (ω₀ : ℝ) (state : EuclideanSpace ℝ (Fin 2)) :
    harmonicEnergy ω₀ state = (ω₀ ^ 2 * (state.ofLp 0) ^ 2 + (state.ofLp 1) ^ 2) / 2 := by rfl

/-- Initial mechanical energy equals `2` and the benchmark horizon is positive. -/
theorem harmonicBenchmark_init_energy :
    harmonicEnergy harmonicOmega₀ harmonicInitState = 2 ∧ 0 < harmonicHorizon := by
  rw [harmonicEnergy_apply, harmonicOmega₀_def, harmonicInitState_def, harmonicHorizon_def]
  simp; norm_num

/-- `harmonicField ω₀` agrees with matrix-vector multiplication by `harmonicMatrix ω₀`. -/
theorem harmonicField_eq_mulVec (ω₀ : ℝ) (state : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    harmonicField ω₀ state t = WithLp.toLp 2 (harmonicMatrix ω₀ *ᵥ state.ofLp) := by
  ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- Global Carathéodory measurability, continuity, Lipschitz, and linear growth for
`harmonicField ω₀` on `[0, T]`. -/
theorem harmonicField_wellposed (ω₀ T : ℝ) :
    (∀ x, AEStronglyMeasurable (fun t ↦ harmonicField ω₀ x t) (volume.restrict (Set.Icc 0 T))) ∧
    (∀ x, ContinuousOn (fun t ↦ harmonicField ω₀ x t) (Set.Icc 0 T)) ∧
    (∀ R : ℝ, 0 ≤ R → ∃ K : ℝ≥0, ∀ t ∈ Set.Icc 0 T,
      LipschitzOnWith K (fun x ↦ harmonicField ω₀ x t) (Metric.closedBall 0 R)) ∧
    (∃ (a : ℝ → ℝ) (b : ℝ), 0 ≤ b ∧ IntegrableOn a (Set.Icc 0 T) ∧
      ∀ x, ∀ t ∈ Set.Icc 0 T, ‖harmonicField ω₀ x t‖ ≤ a t + b * ‖x‖) := by
  have hnorm_diff : ∀ (x y : EuclideanSpace ℝ (Fin 2)) (t : ℝ),
      ‖harmonicField ω₀ x t - harmonicField ω₀ y t‖ ≤ (1 + ω₀ ^ 2) * ‖x - y‖ := fun x y t ↦ by
    have hdiff : harmonicField ω₀ x t - harmonicField ω₀ y t =
        WithLp.toLp 2 ![(x - y).ofLp 1, -(ω₀ ^ 2 * (x - y).ofLp 0)] := by
      ext i; fin_cases i <;> simp; ring
    rw [hdiff]; refine (norm_toLp2_le _ _).trans ?_; rw [abs_neg, abs_mul, abs_sq]
    nlinarith [abs_ofLp_le_norm (x - y) 0, abs_ofLp_le_norm (x - y) 1, sq_nonneg ω₀]
  obtain ⟨hm, hc, hl⟩ := autonomous_locally_wellposed (fun x ↦ harmonicField ω₀ x 0) T
    (fun _ ↦ 1 + ω₀ ^ 2) (fun _ _ ↦ by positivity) (fun _ _ x y _ _ ↦ hnorm_diff x y 0)
  refine ⟨hm, hc, hl, ⟨fun _ ↦ 0, 1 + ω₀ ^ 2, by positivity, integrableOn_zero, fun x t _ ↦ ?_⟩⟩
  have h0 : harmonicField ω₀ 0 t = 0 := by ext i; fin_cases i <;> simp
  have h := hnorm_diff x 0 t; rw [h0, sub_zero, sub_zero] at h; linarith

/-- Conservation of `harmonicEnergy ω₀` along differentiable solutions on `[t₁, t₂]`. -/
theorem harmonic_energy_conserved (ω₀ : ℝ) {x : ℝ → EuclideanSpace ℝ (Fin 2)} {t₁ t₂ : ℝ}
    (hx : ∀ t ∈ Set.Icc t₁ t₂, HasDerivWithinAt x (harmonicField ω₀ (x t) t) (Set.Icc t₁ t₂) t)
    {t : ℝ} (ht : t ∈ Set.Icc t₁ t₂) :
    harmonicEnergy ω₀ (x t) = harmonicEnergy ω₀ (x t₁) := by
  refine eq_of_hasDerivWithinAt_zero_Icc (g := fun r ↦ harmonicEnergy ω₀ (x r)) (fun s hs ↦ ?_) ht
  have hd0 := hasDerivWithinAt_ofLp (hx s hs) 0
  have hd1 := hasDerivWithinAt_ofLp (hx s hs) 1
  simp only [harmonicField_apply, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one] at hd0 hd1
  convert (((hd0.pow 2).const_mul (ω₀ ^ 2)).add (hd1.pow 2)).div_const 2 using 1; · rfl
  ring

/-- Exact closed-form trigonometric solution flow of the harmonic oscillator for `ω₀ ≠ 0`. -/
theorem harmonic_closed_form {ω₀ : ℝ} (hω : ω₀ ≠ 0) {T : ℝ} (hT : 0 ≤ T)
    (hmeas : ∀ x, AEStronglyMeasurable (fun t ↦ harmonicField ω₀ x t)
      (volume.restrict (Set.Icc 0 T)))
    (hlocLip : ∀ R : ℝ, 0 ≤ R → ∃ K : ℝ≥0, ∀ t ∈ Set.Icc 0 T,
      LipschitzOnWith K (fun x ↦ harmonicField ω₀ x t) (Metric.closedBall 0 R))
    (hgrowth : ∃ (a : ℝ → ℝ) (b : ℝ), 0 ≤ b ∧ IntegrableOn a (Set.Icc 0 T) ∧
      ∀ x, ∀ t ∈ Set.Icc 0 T, ‖harmonicField ω₀ x t‖ ≤ a t + b * ‖x‖)
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ Set.Icc 0 T) (ht₂ : t₂ ∈ Set.Icc 0 T)
    (x₁ : EuclideanSpace ℝ (Fin 2)) :
    odeFlow (harmonicField ω₀) hT hmeas hlocLip hgrowth t₂ t₁ x₁ = WithLp.toLp 2 ![
      x₁.ofLp 0 * Real.cos (ω₀ * (t₂ - t₁)) + (x₁.ofLp 1 / ω₀) * Real.sin (ω₀ * (t₂ - t₁)),
      -ω₀ * x₁.ofLp 0 * Real.sin (ω₀ * (t₂ - t₁)) + x₁.ofLp 1 * Real.cos (ω₀ * (t₂ - t₁))] := by
  let γ : ℝ → EuclideanSpace ℝ (Fin 2) := fun s ↦ WithLp.toLp 2 ![
    x₁.ofLp 0 * Real.cos (ω₀ * (s - t₁)) + (x₁.ofLp 1 / ω₀) * Real.sin (ω₀ * (s - t₁)),
    -ω₀ * x₁.ofLp 0 * Real.sin (ω₀ * (s - t₁)) + x₁.ofLp 1 * Real.cos (ω₀ * (s - t₁))]
  have hγ_cont : ContinuousOn γ (Set.Icc 0 T) := ((PiLp.continuous_toLp 2 _).comp
    (continuous_pi fun i ↦ by fin_cases i <;> fun_prop)).continuousOn
  have hγ_deriv : ∀ s ∈ Set.Icc 0 T,
      HasDerivWithinAt γ (harmonicField ω₀ (γ s) s) (Set.Icc 0 T) s := fun s _ ↦ by
    have harg : HasDerivAt (fun r : ℝ ↦ ω₀ * (r - t₁)) ω₀ s :=
      (((hasDerivAt_id s).sub_const t₁).const_mul ω₀).congr_deriv (mul_one ω₀)
    have hd0 : HasDerivAt _ (-ω₀ * x₁.ofLp 0 * Real.sin (ω₀ * (s - t₁)) +
        x₁.ofLp 1 * Real.cos (ω₀ * (s - t₁))) s :=
      (((HasDerivAt.cos harg).const_mul (x₁.ofLp 0)).add
        ((HasDerivAt.sin harg).const_mul (x₁.ofLp 1 / ω₀))).congr_deriv (by field_simp [hω])
    have hd1 : HasDerivAt _ (-(ω₀ ^ 2 * (x₁.ofLp 0 * Real.cos (ω₀ * (s - t₁)) +
        (x₁.ofLp 1 / ω₀) * Real.sin (ω₀ * (s - t₁))))) s :=
      (((HasDerivAt.sin harg).const_mul (-ω₀ * x₁.ofLp 0)).add
        ((HasDerivAt.cos harg).const_mul (x₁.ofLp 1))).congr_deriv (by field_simp [hω]; ring)
    convert ((hd0.smul_const (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))).add
      (hd1.smul_const (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)))).hasDerivWithinAt using 1
    · funext r; ext i; fin_cases i <;> simp [γ]
    · ext i; fin_cases i <;> simp [γ]
  have heq := eq_odeFlow_of_hasDerivWithinAt (harmonicField ω₀) hT hmeas hlocLip hgrowth
    (fun _ ↦ continuousOn_const) hγ_cont hγ_deriv ht₁ ht₂
  have hγ_t₁ : γ t₁ = x₁ := by ext i; fin_cases i <;> simp [γ]
  rw [hγ_t₁] at heq; exact heq.symm

attribute [local instance] Matrix.l2OpNormedAlgebraReal in
/-- Physics-aware Latent Twin recovery: the harmonic oscillator flow agrees identically with
`linearFlow (harmonicMatrix ω₀)` and `linearLatentTwin 1 (harmonicMatrix ω₀)`, with perturbation
bound controlled by `‖W - harmonicMatrix ω₀‖`. -/
theorem harmonic_physicsAware_exact (ω₀ : ℝ) {T : ℝ} (hT : 0 ≤ T)
    (hmeas : ∀ x, AEStronglyMeasurable (fun t ↦ harmonicField ω₀ x t)
      (volume.restrict (Set.Icc 0 T)))
    (hlocLip : ∀ R : ℝ, 0 ≤ R → ∃ K : ℝ≥0, ∀ t ∈ Set.Icc 0 T,
      LipschitzOnWith K (fun x ↦ harmonicField ω₀ x t) (Metric.closedBall 0 R))
    (hgrowth : ∃ (a : ℝ → ℝ) (b : ℝ), 0 ≤ b ∧ IntegrableOn a (Set.Icc 0 T) ∧
      ∀ x, ∀ t ∈ Set.Icc 0 T, ‖harmonicField ω₀ x t‖ ≤ a t + b * ‖x‖)
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ Set.Icc 0 T) (ht₂ : t₂ ∈ Set.Icc 0 T)
    (x₁ : EuclideanSpace ℝ (Fin 2)) (W : Matrix (Fin 2) (Fin 2) ℝ) {H : ℝ} (hh : |t₂ - t₁| ≤ H) :
    odeFlow (harmonicField ω₀) hT hmeas hlocLip hgrowth t₂ t₁ x₁ =
      linearFlow (harmonicMatrix ω₀) t₂ t₁ x₁ ∧
    odeFlow (harmonicField ω₀) hT hmeas hlocLip hgrowth t₂ t₁ x₁ =
      (linearLatentTwin (1 : Matrix (Fin 2) (Fin 2) ℝ) (harmonicMatrix ω₀)).eval t₁ x₁ t₂ ∧
    ‖(linearLatentTwin (1 : Matrix (Fin 2) (Fin 2) ℝ) W).eval t₁ x₁ t₂ -
        odeFlow (harmonicField ω₀) hT hmeas hlocLip hgrowth t₂ t₁ x₁‖ ≤
      H * Real.exp (H * (‖harmonicMatrix ω₀‖ + ‖W - harmonicMatrix ω₀‖)) *
        ‖W - harmonicMatrix ω₀‖ * ‖x₁‖ := by
  have hflow_eq : odeFlow (harmonicField ω₀) hT hmeas hlocLip hgrowth t₂ t₁ x₁ =
      linearFlow (harmonicMatrix ω₀) t₂ t₁ x₁ := by
    let γ : ℝ → EuclideanSpace ℝ (Fin 2) := fun s ↦ linearFlow (harmonicMatrix ω₀) s t₁ x₁
    have hγ_deriv : ∀ s ∈ Set.Icc 0 T,
        HasDerivWithinAt γ (harmonicField ω₀ (γ s) s) (Set.Icc 0 T) s := fun s _ ↦ by
      have hd := (hasDerivAt_linearFlow (harmonicMatrix ω₀) t₁ s x₁).hasDerivWithinAt
        (s := Set.Icc 0 T)
      rwa [← harmonicField_eq_mulVec ω₀ (γ s) s] at hd
    simpa [γ] using (eq_odeFlow_of_hasDerivWithinAt (harmonicField ω₀) hT hmeas hlocLip hgrowth
      (fun _ ↦ continuousOn_const) (fun s hs ↦ (hγ_deriv s hs).continuousWithinAt)
      hγ_deriv ht₁ ht₂).symm
  refine ⟨hflow_eq, hflow_eq.trans (by rw [eval_linearLatentTwin, linearFlow_apply]; simp), ?_⟩
  rw [hflow_eq, show t₂ = t₁ + (t₂ - t₁) by ring]
  exact norm_eval_linearLatentTwin_one_sub_linearFlow_le (harmonicMatrix ω₀) W t₁ x₁ hh

end HarmonicOscillator

/-! ### 2. SIR Epidemiological Model (`main.tex` line 733) -/

section SIRModel

/-- Benchmark transmission rate `β = 3/10` for the SIR model. -/
noncomputable def sirBeta : ℝ := 3 / 10
/-- Definitional value of `sirBeta`. -/
theorem sirBeta_def : sirBeta = 3 / 10 := by rfl
/-- Benchmark recovery rate `γ = 1/10` for the SIR model. -/
noncomputable def sirGamma : ℝ := 1 / 10
/-- Definitional value of `sirGamma`. -/
theorem sirGamma_def : sirGamma = 1 / 10 := by rfl
/-- Benchmark initial state `(S, I, R) = (99/100, 1/100, 0)` for the SIR model. -/
noncomputable def sirInitState : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![99 / 100, 1 / 100, 0]
/-- Definitional value of `sirInitState`. -/
theorem sirInitState_def : sirInitState = WithLp.toLp 2 ![99 / 100, 1 / 100, 0] := by rfl
/-- Benchmark simulation horizon `T = 60` for the SIR model. -/
def sirHorizon : ℝ := 60
/-- Definitional value of `sirHorizon`. -/
theorem sirHorizon_def : sirHorizon = 60 := by rfl

/-- SIR epidemiological vector field `S' = -β S I`, `I' = β S I - γ I`, `R' = γ I`. -/
noncomputable def sirField (β γ : ℝ) :
    EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3) :=
  fun state _t ↦ WithLp.toLp 2 ![-(β * state.ofLp 0 * state.ofLp 1),
    β * state.ofLp 0 * state.ofLp 1 - γ * state.ofLp 1, γ * state.ofLp 1]
/-- Definitional unfolding of `sirField`. -/
theorem sirField_def (β γ : ℝ) : sirField β γ =
    fun state _ ↦ WithLp.toLp 2 ![-(β * state.ofLp 0 * state.ofLp 1),
      β * state.ofLp 0 * state.ofLp 1 - γ * state.ofLp 1, γ * state.ofLp 1] := by rfl
/-- Pointwise evaluation of `sirField`. -/
@[simp, grind =] theorem sirField_apply (β γ : ℝ) (state : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    sirField β γ state t = WithLp.toLp 2 ![-(β * state.ofLp 0 * state.ofLp 1),
      β * state.ofLp 0 * state.ofLp 1 - γ * state.ofLp 1, γ * state.ofLp 1] := by rfl

/-- Initial SIR state lies in the simplex above `γ / β` with positive infection growth. -/
theorem sirBenchmark_init_simplex :
    0 ≤ sirInitState.ofLp 0 ∧ 0 ≤ sirInitState.ofLp 1 ∧ 0 ≤ sirInitState.ofLp 2 ∧
    sirInitState.ofLp 0 + sirInitState.ofLp 1 + sirInitState.ofLp 2 = 1 ∧
    sirGamma / sirBeta < sirInitState.ofLp 0 ∧
    0 < (sirField sirBeta sirGamma sirInitState 0).ofLp 1 ∧ 0 < sirHorizon := by
  rw [sirField_apply, sirInitState_def, sirBeta_def, sirGamma_def, sirHorizon_def]; simp; norm_num

/-- Carathéodory measurability, continuity, and local Lipschitz regularity of `sirField β γ`. -/
theorem sirField_locally_wellposed (β γ T : ℝ) :
    (∀ x, AEStronglyMeasurable (fun t ↦ sirField β γ x t) (volume.restrict (Set.Icc 0 T))) ∧
    (∀ x, ContinuousOn (fun t ↦ sirField β γ x t) (Set.Icc 0 T)) ∧
    (∀ R : ℝ, 0 ≤ R → ∃ K : ℝ≥0, ∀ t ∈ Set.Icc 0 T,
      LipschitzOnWith K (fun x ↦ sirField β γ x t) (Metric.closedBall 0 R)) := by
  refine autonomous_locally_wellposed (fun x ↦ sirField β γ x 0) T
    (fun R ↦ 2 * (|β| * (2 * R) + |γ|)) (fun R hR ↦ by positivity) fun R _ x y hx hy ↦ ?_
  have hdiff : sirField β γ x 0 - sirField β γ y 0 = WithLp.toLp 2 ![
      -(β * (x.ofLp 0 * x.ofLp 1 - y.ofLp 0 * y.ofLp 1)),
      β * (x.ofLp 0 * x.ofLp 1 - y.ofLp 0 * y.ofLp 1) - γ * (x.ofLp 1 - y.ofLp 1),
      γ * (x.ofLp 1 - y.ofLp 1)] := by ext i; fin_cases i <;> (simp; ring)
  rw [hdiff]; refine (norm_toLp3_le _ _ _).trans ?_
  have h1 := abs_const_mul_le β _ _ (abs_mul_ofLp_sub_le hx hy 0 1)
  have h3 := abs_const_mul_le γ _ _ (by simpa using abs_ofLp_le_norm (x - y) 1)
  have h2 := abs_sub (β * (x.ofLp 0 * x.ofLp 1 - y.ofLp 0 * y.ofLp 1)) (γ * (x.ofLp 1 - y.ofLp 1))
  rw [abs_neg]; linarith

/-- Conservation of total population `S + I + R` along any differentiable SIR trajectory. -/
theorem sir_total_population_conserved (β γ : ℝ) {x : ℝ → EuclideanSpace ℝ (Fin 3)} {t₁ t₂ : ℝ}
    (hx : ∀ t ∈ Set.Icc t₁ t₂, HasDerivWithinAt x (sirField β γ (x t) t) (Set.Icc t₁ t₂) t)
    {t : ℝ} (ht : t ∈ Set.Icc t₁ t₂) :
    (x t).ofLp 0 + (x t).ofLp 1 + (x t).ofLp 2 =
      (x t₁).ofLp 0 + (x t₁).ofLp 1 + (x t₁).ofLp 2 := by
  refine eq_of_hasDerivWithinAt_zero_Icc
    (g := fun r ↦ (x r).ofLp 0 + (x r).ofLp 1 + (x r).ofLp 2) (fun s hs ↦ ?_) ht
  have hd0 := hasDerivWithinAt_ofLp (hx s hs) 0
  have hd1 := hasDerivWithinAt_ofLp (hx s hs) 1
  have hd2 := hasDerivWithinAt_ofLp (hx s hs) 2
  simp only [sirField_apply, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val] at hd0 hd1 hd2
  convert (hd0.add hd1).add hd2 using 1; ring

/-- Nonnegativity of `(S, I, R)`, antitone decay of `S`, and monotone growth of `R` along any
differentiable SIR solution starting in the nonnegative orthant. -/
theorem sir_nonneg_and_monotone {β γ : ℝ} (hβ : 0 ≤ β) (hγ : 0 ≤ γ)
    {x : ℝ → EuclideanSpace ℝ (Fin 3)} {t₁ t₂ : ℝ} (ht₁₂ : t₁ ≤ t₂)
    (hx : ∀ t ∈ Set.Icc t₁ t₂, HasDerivWithinAt x (sirField β γ (x t) t) (Set.Icc t₁ t₂) t)
    (hS₀ : 0 ≤ (x t₁).ofLp 0) (hI₀ : 0 ≤ (x t₁).ofLp 1) (hR₀ : 0 ≤ (x t₁).ofLp 2) :
    (∀ t ∈ Set.Icc t₁ t₂, 0 ≤ (x t).ofLp 0 ∧ 0 ≤ (x t).ofLp 1 ∧ 0 ≤ (x t).ofLp 2) ∧
    (∀ t ∈ Set.Icc t₁ t₂, (x t).ofLp 0 ≤ (x t₁).ofLp 0 ∧ (x t₁).ofLp 2 ≤ (x t).ofLp 2) := by
  have hx_cont : ContinuousOn x (Set.Icc t₁ t₂) := fun s hs ↦ (hx s hs).continuousWithinAt
  obtain ⟨FS, hFS⟩ := exists_exp_factor_of_hasDerivWithinAt_mul (r := fun s ↦ -β * (x s).ofLp 1)
    ht₁₂ (continuousOn_const.mul (continuousOn_ofLp hx_cont 1)) fun s hs ↦ by
      convert hasDerivWithinAt_ofLp (hx s hs) 0 using 1; simp; ring
  obtain ⟨FI, hFI⟩ := exists_exp_factor_of_hasDerivWithinAt_mul (r := fun s ↦ β * (x s).ofLp 0 - γ)
    ht₁₂ ((continuousOn_const.mul (continuousOn_ofLp hx_cont 0)).sub continuousOn_const)
    fun s hs ↦ by convert hasDerivWithinAt_ofLp (hx s hs) 1 using 1; simp; ring
  have hS_nn : ∀ t ∈ Set.Icc t₁ t₂, 0 ≤ (x t).ofLp 0 := fun t ht ↦
    (hFS t ht).symm ▸ mul_nonneg hS₀ (Real.exp_nonneg _)
  have hI_nn : ∀ t ∈ Set.Icc t₁ t₂, 0 ≤ (x t).ofLp 1 := fun t ht ↦
    (hFI t ht).symm ▸ mul_nonneg hI₀ (Real.exp_nonneg _)
  have hR_mono : ∀ t ∈ Set.Icc t₁ t₂, (x t₁).ofLp 2 ≤ (x t).ofLp 2 := fun t ht ↦
    nonneg_of_hasDerivWithinAt_nonneg_Icc (g := fun r ↦ (x r).ofLp 2)
      (g' := fun s ↦ γ * (x s).ofLp 1)
      (fun s hs ↦ by simpa using hasDerivWithinAt_ofLp (hx s hs) 2)
      (fun s hs ↦ mul_nonneg hγ (hI_nn s hs)) ht
  have hS_anti : ∀ t ∈ Set.Icc t₁ t₂, (x t).ofLp 0 ≤ (x t₁).ofLp 0 := fun t ht ↦
    nonpos_of_hasDerivWithinAt_nonpos_Icc (g := fun r ↦ (x r).ofLp 0)
      (g' := fun s ↦ -(β * (x s).ofLp 0 * (x s).ofLp 1))
      (fun s hs ↦ by simpa using hasDerivWithinAt_ofLp (hx s hs) 0)
      (fun s hs ↦ neg_nonpos.2 (mul_nonneg (mul_nonneg hβ (hS_nn s hs)) (hI_nn s hs))) ht
  exact ⟨fun t ht ↦ ⟨hS_nn t ht, hI_nn t ht, hR₀.trans (hR_mono t ht)⟩,
    fun t ht ↦ ⟨hS_anti t ht, hR_mono t ht⟩⟩

/-- Epidemic threshold: if `0 < β`, `0 ≤ I`, and `S ≤ γ / β`, then `(sirField β γ state t).ofLp 1`
is nonpositive. -/
theorem sir_epidemic_threshold {β γ : ℝ} (hβ : 0 < β) (state : EuclideanSpace ℝ (Fin 3))
    (hI : 0 ≤ state.ofLp 1) (hS : state.ofLp 0 ≤ γ / β) (t : ℝ) :
    (sirField β γ state t).ofLp 1 ≤ 0 := by
  have heq : (sirField β γ state t).ofLp 1 = (β * state.ofLp 0 - γ) * state.ofLp 1 := by simp; ring
  rw [heq]; exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 ((le_div_iff₀' hβ).1 hS)) hI

end SIRModel

/-! ### 3. Lotka–Volterra Predator–Prey System (`main.tex` line 734) -/

section LotkaVolterra

/-- Benchmark Lotka–Volterra prey growth rate `α = 1`. -/
def lvAlpha : ℝ := 1
/-- Definitional value of `lvAlpha`. -/
theorem lvAlpha_def : lvAlpha = 1 := by rfl
/-- Benchmark Lotka–Volterra predation rate `β = 1/10`. -/
noncomputable def lvBeta : ℝ := 1 / 10
/-- Definitional value of `lvBeta`. -/
theorem lvBeta_def : lvBeta = 1 / 10 := by rfl
/-- Benchmark Lotka–Volterra predator growth rate `δ = 75/1000`. -/
noncomputable def lvDelta : ℝ := 75 / 1000
/-- Definitional value of `lvDelta`. -/
theorem lvDelta_def : lvDelta = 75 / 1000 := by rfl
/-- Benchmark Lotka–Volterra predator mortality rate `γ = 3/2`. -/
noncomputable def lvGamma : ℝ := 3 / 2
/-- Definitional value of `lvGamma`. -/
theorem lvGamma_def : lvGamma = 3 / 2 := by rfl
/-- Benchmark initial state `(u, v) = (10, 5)` for Lotka–Volterra. -/
noncomputable def lvInitState : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![10, 5]
/-- Definitional value of `lvInitState`. -/
theorem lvInitState_def : lvInitState = WithLp.toLp 2 ![10, 5] := by rfl
/-- Benchmark simulation horizon `T = 30` for Lotka–Volterra. -/
def lvHorizon : ℝ := 30
/-- Definitional value of `lvHorizon`. -/
theorem lvHorizon_def : lvHorizon = 30 := by rfl

/-- Lotka–Volterra predator–prey vector field `u' = α u - β u v`, `v' = δ u v - γ v`. -/
noncomputable def lotkaVolterraField (α β γ δ : ℝ) :
    EuclideanSpace ℝ (Fin 2) → ℝ → EuclideanSpace ℝ (Fin 2) :=
  fun state _t ↦ WithLp.toLp 2 ![α * state.ofLp 0 - β * state.ofLp 0 * state.ofLp 1,
    δ * state.ofLp 0 * state.ofLp 1 - γ * state.ofLp 1]
/-- Definitional unfolding of `lotkaVolterraField`. -/
theorem lotkaVolterraField_def (α β γ δ : ℝ) : lotkaVolterraField α β γ δ =
    fun state _ ↦ WithLp.toLp 2 ![α * state.ofLp 0 - β * state.ofLp 0 * state.ofLp 1,
      δ * state.ofLp 0 * state.ofLp 1 - γ * state.ofLp 1] := by rfl
/-- Pointwise evaluation of `lotkaVolterraField`. -/
@[simp, grind =]
theorem lotkaVolterraField_apply (α β γ δ : ℝ) (state : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    lotkaVolterraField α β γ δ state t = WithLp.toLp 2 ![
      α * state.ofLp 0 - β * state.ofLp 0 * state.ofLp 1,
      δ * state.ofLp 0 * state.ofLp 1 - γ * state.ofLp 1] := by rfl

/-- Lotka–Volterra conserved first integral `H(u, v) = δ u - γ log u + β v - α log v`. -/
noncomputable def lotkaVolterraHamiltonian (α β γ δ : ℝ) (state : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  δ * state.ofLp 0 - γ * Real.log (state.ofLp 0) + β * state.ofLp 1 - α * Real.log (state.ofLp 1)
/-- Definitional unfolding of `lotkaVolterraHamiltonian`. -/
theorem lotkaVolterraHamiltonian_def (α β γ δ : ℝ) : lotkaVolterraHamiltonian α β γ δ =
    fun state ↦ δ * state.ofLp 0 - γ * Real.log (state.ofLp 0) +
      β * state.ofLp 1 - α * Real.log (state.ofLp 1) := by rfl
/-- Pointwise evaluation of `lotkaVolterraHamiltonian`. -/
@[simp, grind =]
theorem lotkaVolterraHamiltonian_apply (α β γ δ : ℝ) (state : EuclideanSpace ℝ (Fin 2)) :
    lotkaVolterraHamiltonian α β γ δ state = δ * state.ofLp 0 - γ * Real.log (state.ofLp 0) +
      β * state.ofLp 1 - α * Real.log (state.ofLp 1) := by rfl

/-- Carathéodory measurability, continuity, and local Lipschitz regularity of
`lotkaVolterraField α β γ δ` on closed balls. -/
theorem lotkaVolterraField_locally_wellposed (α β γ δ T : ℝ) :
    (∀ x, AEStronglyMeasurable (fun t ↦ lotkaVolterraField α β γ δ x t)
      (volume.restrict (Set.Icc 0 T))) ∧
    (∀ x, ContinuousOn (fun t ↦ lotkaVolterraField α β γ δ x t) (Set.Icc 0 T)) ∧
    (∀ R : ℝ, 0 ≤ R → ∃ K : ℝ≥0, ∀ t ∈ Set.Icc 0 T,
      LipschitzOnWith K (fun x ↦ lotkaVolterraField α β γ δ x t) (Metric.closedBall 0 R)) := by
  refine autonomous_locally_wellposed (fun x ↦ lotkaVolterraField α β γ δ x 0) T
    (fun R ↦ |α| + |γ| + (|β| + |δ|) * (2 * R)) (fun R hR ↦ by positivity) fun R _ x y hx hy ↦ ?_
  have hdiff : lotkaVolterraField α β γ δ x 0 - lotkaVolterraField α β γ δ y 0 = WithLp.toLp 2 ![
      α * (x.ofLp 0 - y.ofLp 0) - β * (x.ofLp 0 * x.ofLp 1 - y.ofLp 0 * y.ofLp 1),
      δ * (x.ofLp 0 * x.ofLp 1 - y.ofLp 0 * y.ofLp 1) - γ * (x.ofLp 1 - y.ofLp 1)] := by
    ext i; fin_cases i <;> (simp; ring)
  rw [hdiff]; refine (norm_toLp2_le _ _).trans ?_
  have hprod := abs_mul_ofLp_sub_le hx hy 0 1
  have ha0 := abs_const_mul_le α _ _ (by simpa using abs_ofLp_le_norm (x - y) 0)
  have hg1 := abs_const_mul_le γ _ _ (by simpa using abs_ofLp_le_norm (x - y) 1)
  have hs0 := abs_sub (α * (x.ofLp 0 - y.ofLp 0)) (β * (x.ofLp 0 * x.ofLp 1 - y.ofLp 0 * y.ofLp 1))
  have hs1 := abs_sub (δ * (x.ofLp 0 * x.ofLp 1 - y.ofLp 0 * y.ofLp 1)) (γ * (x.ofLp 1 - y.ofLp 1))
  linarith [abs_const_mul_le β _ _ hprod, abs_const_mul_le δ _ _ hprod]

/-- Positive coexistence equilibrium `(u*, v*) = (γ / δ, α / β)` of Lotka–Volterra. -/
theorem lotkaVolterra_equilibrium {α β γ δ : ℝ} (hβ : β ≠ 0) (hδ : δ ≠ 0) (t : ℝ) :
    lotkaVolterraField α β γ δ (WithLp.toLp 2 ![γ / δ, α / β]) t = 0 := by
  ext i; fin_cases i <;> simp <;> field_simp [hβ, hδ] <;> ring

/-- Positive initial Lotka–Volterra populations and coexistence equilibrium at `(20, 10)`. -/
theorem lotkaVolterraBenchmark_equilibrium :
    0 < lvInitState.ofLp 0 ∧ 0 < lvInitState.ofLp 1 ∧ 0 < lvHorizon ∧
    lotkaVolterraField lvAlpha lvBeta lvGamma lvDelta (WithLp.toLp 2 ![20, 10]) 0 = 0 := by
  refine ⟨by rw [lvInitState_def]; norm_num, by rw [lvInitState_def]; norm_num,
    by rw [lvHorizon_def]; norm_num, by ext i; fin_cases i <;>
      (rw [lotkaVolterraField_apply, lvAlpha_def, lvBeta_def, lvGamma_def, lvDelta_def]; norm_num)⟩

/-- Positive-quadrant invariance for differentiable Lotka–Volterra trajectories. -/
theorem lotkaVolterra_positive_invariant (α β γ δ : ℝ) {x : ℝ → EuclideanSpace ℝ (Fin 2)}
    {t₁ t₂ : ℝ} (ht₁₂ : t₁ ≤ t₂)
    (hx : ∀ t ∈ Set.Icc t₁ t₂,
      HasDerivWithinAt x (lotkaVolterraField α β γ δ (x t) t) (Set.Icc t₁ t₂) t)
    (hu₀ : 0 < (x t₁).ofLp 0) (hv₀ : 0 < (x t₁).ofLp 1) :
    ∀ t ∈ Set.Icc t₁ t₂, 0 < (x t).ofLp 0 ∧ 0 < (x t).ofLp 1 := by
  have hx_cont : ContinuousOn x (Set.Icc t₁ t₂) := fun s hs ↦ (hx s hs).continuousWithinAt
  obtain ⟨Fu, hFu⟩ := exists_exp_factor_of_hasDerivWithinAt_mul
    (r := fun s ↦ α - β * (x s).ofLp 1) ht₁₂
    (continuousOn_const.sub (continuousOn_const.mul (continuousOn_ofLp hx_cont 1))) fun s hs ↦ by
      convert hasDerivWithinAt_ofLp (hx s hs) 0 using 1; simp; ring
  obtain ⟨Fv, hFv⟩ := exists_exp_factor_of_hasDerivWithinAt_mul
    (r := fun s ↦ δ * (x s).ofLp 0 - γ) ht₁₂
    ((continuousOn_const.mul (continuousOn_ofLp hx_cont 0)).sub continuousOn_const) fun s hs ↦ by
      convert hasDerivWithinAt_ofLp (hx s hs) 1 using 1; simp; ring
  exact fun t ht ↦ ⟨(hFu t ht).symm ▸ mul_pos hu₀ (Real.exp_pos _),
    (hFv t ht).symm ▸ mul_pos hv₀ (Real.exp_pos _)⟩

/-- Conservation of `lotkaVolterraHamiltonian` along positive trajectories. -/
theorem lotkaVolterra_hamiltonian_conserved (α β γ δ : ℝ)
    {x : ℝ → EuclideanSpace ℝ (Fin 2)} {t₁ t₂ : ℝ}
    (hx : ∀ t ∈ Set.Icc t₁ t₂,
      HasDerivWithinAt x (lotkaVolterraField α β γ δ (x t) t) (Set.Icc t₁ t₂) t)
    (hpos : ∀ t ∈ Set.Icc t₁ t₂, 0 < (x t).ofLp 0 ∧ 0 < (x t).ofLp 1)
    {t : ℝ} (ht : t ∈ Set.Icc t₁ t₂) :
    lotkaVolterraHamiltonian α β γ δ (x t) = lotkaVolterraHamiltonian α β γ δ (x t₁) := by
  refine eq_of_hasDerivWithinAt_zero_Icc
    (g := fun r ↦ lotkaVolterraHamiltonian α β γ δ (x r)) (fun s hs ↦ ?_) ht
  have hu_pos : (x s).ofLp 0 ≠ 0 := (hpos s hs).1.ne'
  have hv_pos : (x s).ofLp 1 ≠ 0 := (hpos s hs).2.ne'
  have hdu := hasDerivWithinAt_ofLp (hx s hs) 0
  have hdv := hasDerivWithinAt_ofLp (hx s hs) 1
  simp only [lotkaVolterraField_apply, Fin.isValue, Matrix.cons_val_zero,
    Matrix.cons_val_one] at hdu hdv
  convert ((((hdu.const_mul δ).sub ((hdu.log hu_pos).const_mul γ)).add
    (hdv.const_mul β)).sub ((hdv.log hv_pos).const_mul α)) using 1; · rfl
  field_simp [hu_pos, hv_pos]; ring

end LotkaVolterra

/-! ### 4. Lorenz–63 & Local Exponential Latent Twin (`main.tex` lines 735, 778–817) -/

section Lorenz63

/-- Benchmark Lorenz–63 Prandtl parameter `σ = 10`. -/
def lorenzSigma : ℝ := 10
/-- Definitional value of `lorenzSigma`. -/
theorem lorenzSigma_def : lorenzSigma = 10 := by rfl
/-- Benchmark Lorenz–63 Rayleigh parameter `ρ = 28`. -/
def lorenzRho : ℝ := 28
/-- Definitional value of `lorenzRho`. -/
theorem lorenzRho_def : lorenzRho = 28 := by rfl
/-- Benchmark Lorenz–63 geometric parameter `β = 8/3`. -/
noncomputable def lorenzBeta : ℝ := 8 / 3
/-- Definitional value of `lorenzBeta`. -/
theorem lorenzBeta_def : lorenzBeta = 8 / 3 := by rfl
/-- Benchmark initial state `(x, y, z) = (1, 1, 1)` for Lorenz–63. -/
noncomputable def lorenzInitState : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 1, 1]
/-- Definitional value of `lorenzInitState`. -/
theorem lorenzInitState_def : lorenzInitState = WithLp.toLp 2 ![1, 1, 1] := by rfl
/-- Benchmark global simulation horizon `T = 40` for Lorenz–63. -/
def lorenzHorizon : ℝ := 40
/-- Definitional value of `lorenzHorizon`. -/
theorem lorenzHorizon_def : lorenzHorizon = 40 := by rfl
/-- Benchmark short-horizon pair window `4 / 10` (`0.4`) for Lorenz–63. -/
noncomputable def lorenzLocalWindow : ℝ := 4 / 10
/-- Definitional value of `lorenzLocalWindow`. -/
theorem lorenzLocalWindow_def : lorenzLocalWindow = 4 / 10 := by rfl

/-- Lorenz–63 vector field `x' = σ(y - x)`, `y' = x(ρ - z) - y`, `z' = xy - β z`. -/
noncomputable def lorenzField (σ ρ β : ℝ) :
    EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3) :=
  fun state _t ↦ WithLp.toLp 2 ![σ * (state.ofLp 1 - state.ofLp 0),
    state.ofLp 0 * (ρ - state.ofLp 2) - state.ofLp 1,
    state.ofLp 0 * state.ofLp 1 - β * state.ofLp 2]
/-- Definitional unfolding of `lorenzField`. -/
theorem lorenzField_def (σ ρ β : ℝ) : lorenzField σ ρ β =
    fun state _ ↦ WithLp.toLp 2 ![σ * (state.ofLp 1 - state.ofLp 0),
      state.ofLp 0 * (ρ - state.ofLp 2) - state.ofLp 1,
      state.ofLp 0 * state.ofLp 1 - β * state.ofLp 2] := by rfl
/-- Pointwise evaluation of `lorenzField`. -/
@[simp, grind =] theorem lorenzField_apply (σ ρ β : ℝ) (state : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    lorenzField σ ρ β state t = WithLp.toLp 2 ![σ * (state.ofLp 1 - state.ofLp 0),
      state.ofLp 0 * (ρ - state.ofLp 2) - state.ofLp 1,
      state.ofLp 0 * state.ofLp 1 - β * state.ofLp 2] := by rfl

/-- Shifted quadratic Lyapunov function `V(x, y, z) = (x² + y² + (z - ρ - σ)²) / 2`. -/
noncomputable def lorenzLyapunov (σ ρ : ℝ) (state : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  ((state.ofLp 0) ^ 2 + (state.ofLp 1) ^ 2 + (state.ofLp 2 - ρ - σ) ^ 2) / 2
/-- Definitional unfolding of `lorenzLyapunov`. -/
theorem lorenzLyapunov_def (σ ρ : ℝ) : lorenzLyapunov σ ρ =
    fun state ↦ ((state.ofLp 0) ^ 2 + (state.ofLp 1) ^ 2 + (state.ofLp 2 - ρ - σ) ^ 2) / 2 := by
  rfl
/-- Pointwise evaluation of `lorenzLyapunov`. -/
@[simp, grind =] theorem lorenzLyapunov_apply (σ ρ : ℝ) (state : EuclideanSpace ℝ (Fin 3)) :
    lorenzLyapunov σ ρ state =
      ((state.ofLp 0) ^ 2 + (state.ofLp 1) ^ 2 + (state.ofLp 2 - ρ - σ) ^ 2) / 2 := by rfl

/-- Lorenz–63 benchmark sanity: negative divergence, nested windows, and positive initial `V`. -/
theorem lorenzBenchmark_dissipative :
    -lorenzSigma - 1 - lorenzBeta < 0 ∧ 0 < lorenzLocalWindow ∧
    lorenzLocalWindow < lorenzHorizon ∧
    0 < lorenzLyapunov lorenzSigma lorenzRho lorenzInitState := by
  rw [lorenzLyapunov_apply, lorenzSigma_def, lorenzRho_def, lorenzBeta_def, lorenzInitState_def,
    lorenzLocalWindow_def, lorenzHorizon_def]; simp; norm_num

/-- Carathéodory measurability, continuity, and local Lipschitz regularity of `lorenzField`. -/
theorem lorenzField_locally_wellposed (σ ρ β T : ℝ) :
    (∀ x, AEStronglyMeasurable (fun t ↦ lorenzField σ ρ β x t) (volume.restrict (Set.Icc 0 T))) ∧
    (∀ x, ContinuousOn (fun t ↦ lorenzField σ ρ β x t) (Set.Icc 0 T)) ∧
    (∀ R : ℝ, 0 ≤ R → ∃ K : ℝ≥0, ∀ t ∈ Set.Icc 0 T,
      LipschitzOnWith K (fun x ↦ lorenzField σ ρ β x t) (Metric.closedBall 0 R)) := by
  refine autonomous_locally_wellposed (fun x ↦ lorenzField σ ρ β x 0) T
    (fun R ↦ 2 * |σ| + |ρ| + 1 + |β| + 4 * R) (fun R hR ↦ by positivity) fun R _ x y hx hy ↦ ?_
  have hdiff : lorenzField σ ρ β x 0 - lorenzField σ ρ β y 0 = WithLp.toLp 2 ![
      σ * ((x.ofLp 1 - y.ofLp 1) - (x.ofLp 0 - y.ofLp 0)),
      ρ * (x.ofLp 0 - y.ofLp 0) - (x.ofLp 0 * x.ofLp 2 - y.ofLp 0 * y.ofLp 2) -
        (x.ofLp 1 - y.ofLp 1),
      (x.ofLp 0 * x.ofLp 1 - y.ofLp 0 * y.ofLp 1) - β * (x.ofLp 2 - y.ofLp 2)] := by
    ext i; fin_cases i <;> (simp; ring)
  rw [hdiff]; refine (norm_toLp3_le _ _ _).trans ?_
  have hc0 : |x.ofLp 0 - y.ofLp 0| ≤ ‖x - y‖ := by simpa using abs_ofLp_le_norm (x - y) 0
  have hc1 : |x.ofLp 1 - y.ofLp 1| ≤ ‖x - y‖ := by simpa using abs_ofLp_le_norm (x - y) 1
  have h0 := abs_const_mul_le σ ((x.ofLp 1 - y.ofLp 1) - (x.ofLp 0 - y.ofLp 0)) (2 * ‖x - y‖)
    (by linarith [abs_sub (x.ofLp 1 - y.ofLp 1) (x.ofLp 0 - y.ofLp 0)])
  have hβ := abs_const_mul_le β _ _ (by simpa using abs_ofLp_le_norm (x - y) 2)
  have ha := abs_sub (ρ * (x.ofLp 0 - y.ofLp 0) - (x.ofLp 0 * x.ofLp 2 - y.ofLp 0 * y.ofLp 2))
    (x.ofLp 1 - y.ofLp 1)
  have hb := abs_sub (ρ * (x.ofLp 0 - y.ofLp 0)) (x.ofLp 0 * x.ofLp 2 - y.ofLp 0 * y.ofLp 2)
  have hc := abs_sub (x.ofLp 0 * x.ofLp 1 - y.ofLp 0 * y.ofLp 1) (β * (x.ofLp 2 - y.ofLp 2))
  nlinarith [abs_const_mul_le ρ _ _ hc0, abs_mul_ofLp_sub_le hx hy 0 1,
    abs_mul_ofLp_sub_le hx hy 0 2]

/-- Negative phase-space divergence `-σ - 1 - β < 0` of the Lorenz–63 vector field. -/
theorem lorenz_divergence_neg {σ β : ℝ} (hσ : 0 < σ) (hβ : 0 < β) : -σ - 1 - β < 0 := by linarith

/-- Exact Lyapunov dissipation identity along differentiable Lorenz–63 trajectories. -/
theorem lorenz_lyapunov_dissipative (σ ρ β : ℝ) {x : ℝ → EuclideanSpace ℝ (Fin 3)} {t₁ t₂ : ℝ}
    (hx : ∀ t ∈ Set.Icc t₁ t₂,
      HasDerivWithinAt x (lorenzField σ ρ β (x t) t) (Set.Icc t₁ t₂) t)
    {t : ℝ} (ht : t ∈ Set.Icc t₁ t₂) :
    HasDerivWithinAt (fun r ↦ lorenzLyapunov σ ρ (x r))
      (-σ * ((x t).ofLp 0) ^ 2 - ((x t).ofLp 1) ^ 2 -
        β * ((x t).ofLp 2 - (ρ + σ) / 2) ^ 2 + β * ((ρ + σ) / 2) ^ 2) (Set.Icc t₁ t₂) t := by
  have hd0 := hasDerivWithinAt_ofLp (hx t ht) 0
  have hd1 := hasDerivWithinAt_ofLp (hx t ht) 1
  have hd2 := ((hasDerivWithinAt_ofLp (hx t ht) 2).sub_const ρ).sub_const σ
  simp only [lorenzField_apply, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val] at hd0 hd1 hd2
  convert (((hd0.pow 2).add (hd1.pow 2)).add (hd2.pow 2)).div_const 2 using 1; · rfl
  ring

/-- Absorbing Lyapunov sublevel set `{ state | lorenzLyapunov σ ρ state ≤ R }` is forward
invariant whenever `σ > 0`, `β > 0`, and `R ≥ (1 + β / min σ (min 1 β)) * ((ρ + σ) / 2) ^ 2`. -/
theorem lorenz_absorbing_sublevel_invariant {σ ρ β R : ℝ} (hσ : 0 < σ) (hβ : 0 < β)
    {x : ℝ → EuclideanSpace ℝ (Fin 3)} {t₁ t₂ : ℝ}
    (hx : ∀ t ∈ Set.Icc t₁ t₂, HasDerivWithinAt x (lorenzField σ ρ β (x t) t) (Set.Icc t₁ t₂) t)
    (hR : (1 + β / min σ (min 1 β)) * ((ρ + σ) / 2) ^ 2 ≤ R)
    (hinit : lorenzLyapunov σ ρ (x t₁) ≤ R) {t : ℝ} (ht : t ∈ Set.Icc t₁ t₂) :
    lorenzLyapunov σ ρ (x t) ≤ R := by
  let c : ℝ := min σ (min 1 β)
  have hc_pos : 0 < c := lt_min hσ (lt_min zero_lt_one hβ)
  let W : ℝ → ℝ := fun r ↦ Real.exp (c * r) * (lorenzLyapunov σ ρ (x r) - R)
  have hW_deriv : ∀ s ∈ Set.Icc t₁ t₂, HasDerivWithinAt W
      (Real.exp (c * s) * (c * (lorenzLyapunov σ ρ (x s) - R) +
        (-σ * ((x s).ofLp 0) ^ 2 - ((x s).ofLp 1) ^ 2 -
          β * ((x s).ofLp 2 - (ρ + σ) / 2) ^ 2 + β * ((ρ + σ) / 2) ^ 2)))
      (Set.Icc t₁ t₂) s := fun s hs ↦ by
    have hid : HasDerivWithinAt (fun r : ℝ ↦ r) 1 (Set.Icc t₁ t₂) s :=
      hasDerivWithinAt_id s (Set.Icc t₁ t₂)
    have hexp_d : HasDerivWithinAt (fun r : ℝ ↦ Real.exp (c * r)) (Real.exp (c * s) * c)
        (Set.Icc t₁ t₂) s := by convert (hid.const_mul c).exp using 1; ring
    convert hexp_d.mul ((lorenz_lyapunov_dissipative σ ρ β hx hs).sub_const R) using 1; ring
  have hW_nonpos : ∀ s ∈ Set.Icc t₁ t₂,
      Real.exp (c * s) * (c * (lorenzLyapunov σ ρ (x s) - R) +
        (-σ * ((x s).ofLp 0) ^ 2 - ((x s).ofLp 1) ^ 2 -
          β * ((x s).ofLp 2 - (ρ + σ) / 2) ^ 2 + β * ((ρ + σ) / 2) ^ 2)) ≤ 0 := fun s _ ↦ by
    set x₀ : ℝ := (x s).ofLp 0; set x₁ : ℝ := (x s).ofLp 1; set x₂ : ℝ := (x s).ofLp 2
    set m : ℝ := (ρ + σ) / 2 with hm
    have hsq_split : (x₂ - ρ - σ) ^ 2 ≤ 2 * (x₂ - m) ^ 2 + 2 * m ^ 2 := by
      have hid : 2 * (x₂ - m) ^ 2 + 2 * m ^ 2 - (x₂ - ρ - σ) ^ 2 = x₂ ^ 2 := by rw [hm]; ring
      nlinarith [sq_nonneg x₂]
    have hV_le : lorenzLyapunov σ ρ (x s) ≤ x₀ ^ 2 + x₁ ^ 2 + (x₂ - m) ^ 2 + m ^ 2 := by
      rw [lorenzLyapunov_apply]; linarith [sq_nonneg x₀, sq_nonneg x₁]
    have hcV := mul_le_mul_of_nonneg_left hV_le hc_pos.le
    have h0 := mul_le_mul_of_nonneg_right (min_le_left σ (min 1 β)) (sq_nonneg x₀)
    have h1 := mul_le_mul_of_nonneg_right ((min_le_right σ _).trans (min_le_left 1 β))
      (sq_nonneg x₁)
    have h2 := mul_le_mul_of_nonneg_right ((min_le_right σ _).trans (min_le_right 1 β))
      (sq_nonneg (x₂ - m))
    have hmul : c * ((1 + β / c) * m ^ 2) ≤ c * R := mul_le_mul_of_nonneg_left hR hc_pos.le
    have heq : c * ((1 + β / c) * m ^ 2) = (c + β) * m ^ 2 := by field_simp [hc_pos.ne']
    exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_nonneg _) (by dsimp [c] at h0 h1 h2 ⊢; linarith)
  have hWt := (nonpos_of_hasDerivWithinAt_nonpos_Icc (g := W) hW_deriv hW_nonpos ht).trans
    (mul_nonpos_of_nonneg_of_nonpos (Real.exp_nonneg _) (sub_nonpos.2 hinit))
  have hmul := mul_le_mul_of_nonneg_left hWt (Real.exp_nonneg (-(c * t)))
  simp only [W, mul_zero, ← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero,
    one_mul] at hmul
  linarith

section LocalExpLatentTwin

attribute [local instance] Matrix.l2OpNormedAlgebraReal

/-- Local hypernetwork matrix-exponential Latent Twin `exp((t₂ - t₁) W(t₁, x₁, t₂)) x₁` with
identity encoder and decoder. -/
noncomputable def stateDependentExpLatentTwin {n : Type*} [Fintype n] [DecidableEq n]
    (W : ℝ → EuclideanSpace ℝ n → ℝ → Matrix n n ℝ) :
    DynamicalLatentTwin (EuclideanSpace ℝ n) (EuclideanSpace ℝ n) ℝ where
  encode := id
  decode := id
  latentMap z₁ t₁ t₂ := WithLp.toLp 2 (NormedSpace.exp ((t₂ - t₁) • W t₁ z₁ t₂) *ᵥ z₁.ofLp)

/-- Definitional unfolding of `stateDependentExpLatentTwin`. -/
theorem stateDependentExpLatentTwin_def {n : Type*} [Fintype n] [DecidableEq n]
    (W : ℝ → EuclideanSpace ℝ n → ℝ → Matrix n n ℝ) :
    stateDependentExpLatentTwin W =
      { encode := id, decode := id
        latentMap := fun z₁ t₁ t₂ ↦
          WithLp.toLp 2 (NormedSpace.exp ((t₂ - t₁) • W t₁ z₁ t₂) *ᵥ z₁.ofLp) } := by rfl

/-- Closed-form evaluation `(stateDependentExpLatentTwin W).eval t₁ x₁ t₂`. -/
theorem eval_stateDependentExpLatentTwin {n : Type*} [Fintype n] [DecidableEq n]
    (W : ℝ → EuclideanSpace ℝ n → ℝ → Matrix n n ℝ)
    (t₁ : ℝ) (x₁ : EuclideanSpace ℝ n) (t₂ : ℝ) :
    (stateDependentExpLatentTwin W).eval t₁ x₁ t₂ =
      WithLp.toLp 2 (NormedSpace.exp ((t₂ - t₁) • W t₁ x₁ t₂) *ᵥ x₁.ofLp) := by
  rw [DynamicalLatentTwin.eval_apply]; rfl

/-- For constant generator `W _ _ _ = W₀`, `stateDependentExpLatentTwin` agrees with
`linearLatentTwin 1 W₀`. -/
theorem stateDependentExpLatentTwin_const_eq_linearLatentTwin
    {n : Type*} [Fintype n] [DecidableEq n] (W₀ : Matrix n n ℝ) :
    (stateDependentExpLatentTwin (fun _ _ _ ↦ W₀)).eval =
      (linearLatentTwin (1 : Matrix n n ℝ) W₀).eval := by
  funext t₁ x₁ t₂; rw [eval_stateDependentExpLatentTwin, eval_linearLatentTwin]; simp

end LocalExpLatentTwin

/-- Short-horizon Lorenz–63 Latent Twin uniform approximation bound for temporally close pairs
`|t₂ - t₁| ≤ lorenzLocalWindow` (`4 / 10`) on an invariant set `𝒦`. -/
theorem lorenz_short_horizon_latentTwin_bound {Z : Type*} [NormedAddCommGroup Z]
    (dlt : DynamicalLatentTwin (EuclideanSpace ℝ (Fin 3)) Z ℝ)
    (Φ : ℝ → ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    {𝒦 : Set (EuclideanSpace ℝ (Fin 3))} {T L_d L_G ε_AE ε_map : ℝ}
    (hLd : 0 ≤ L_d) (hLG : 0 ≤ L_G)
    (hd_lip : ∀ z₁ z₂ : Z, ‖dlt.decode z₁ - dlt.decode z₂‖ ≤ L_d * ‖z₁ - z₂‖)
    (hmap : ∀ z₁ : Z, ∀ t₁ ∈ Set.Icc 0 T, ∀ t₂ ∈ Set.Icc 0 T,
      ‖dlt.latentMap z₁ t₁ t₂ - dlt.exactLatentFlow Φ z₁ t₁ t₂‖ ≤ ε_map)
    (hAE : ∀ x ∈ 𝒦, ‖dlt.autoencoder x - x‖ ≤ ε_AE)
    (hAE_mapsTo : Set.MapsTo dlt.autoencoder 𝒦 𝒦)
    (hΦ_inv : ∀ x ∈ 𝒦, ∀ t₁ ∈ Set.Icc 0 T, ∀ t₂ ∈ Set.Icc 0 T, Φ t₂ t₁ x ∈ 𝒦)
    (hΦ_lip : ∀ x ∈ 𝒦, ∀ y ∈ 𝒦, ∀ t₁ ∈ Set.Icc 0 T, ∀ t₂ ∈ Set.Icc 0 T,
      ‖Φ t₂ t₁ x - Φ t₂ t₁ y‖ ≤ Real.exp (L_G * |t₂ - t₁|) * ‖x - y‖)
    {x₁ : EuclideanSpace ℝ (Fin 3)} (hx₁ : x₁ ∈ 𝒦)
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ Set.Icc 0 T) (ht₂ : t₂ ∈ Set.Icc 0 T)
    (hclose : |t₂ - t₁| ≤ lorenzLocalWindow) :
    ‖dlt.eval t₁ x₁ t₂ - Φ t₂ t₁ x₁‖ ≤
      (1 + Real.exp (L_G * lorenzLocalWindow)) * ε_AE + L_d * ε_map := by
  let x_ae := dlt.autoencoder x₁
  let y_mid := Φ t₂ t₁ x_ae
  have hx_ae : x_ae ∈ 𝒦 := hAE_mapsTo hx₁
  have h1 : ‖dlt.eval t₁ x₁ t₂ - dlt.autoencoder y_mid‖ ≤ L_d * ε_map := by
    have hexact : dlt.encode y_mid = dlt.exactLatentFlow Φ (dlt.encode x₁) t₁ t₂ := by
      rw [DynamicalLatentTwin.exactLatentFlow_apply, ← DynamicalLatentTwin.autoencoder_apply]
    rw [DynamicalLatentTwin.eval_apply, DynamicalLatentTwin.autoencoder_apply, hexact]
    exact (hd_lip _ _).trans (mul_le_mul_of_nonneg_left (hmap _ t₁ ht₁ t₂ ht₂) hLd)
  have h2 : ‖dlt.autoencoder y_mid - y_mid‖ ≤ ε_AE := hAE y_mid (hΦ_inv x_ae hx_ae t₁ ht₁ t₂ ht₂)
  have h3 : ‖y_mid - Φ t₂ t₁ x₁‖ ≤ Real.exp (L_G * lorenzLocalWindow) * ε_AE :=
    (hΦ_lip x_ae hx_ae x₁ hx₁ t₁ ht₁ t₂ ht₂).trans
      (mul_le_mul (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hclose hLG))
        (hAE x₁ hx₁) (norm_nonneg _) (Real.exp_nonneg _))
  have htri1 := norm_sub_le_norm_sub_add_norm_sub (dlt.eval t₁ x₁ t₂) (dlt.autoencoder y_mid)
    (Φ t₂ t₁ x₁)
  have htri2 := norm_sub_le_norm_sub_add_norm_sub (dlt.autoencoder y_mid) y_mid (Φ t₂ t₁ x₁)
  linarith

end Lorenz63

end Papers.arxiv_2509_20615
