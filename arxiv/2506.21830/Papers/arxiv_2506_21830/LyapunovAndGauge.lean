module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthew M. Lin, Bing-Ze Lu, "Optimizing
   Mixed Quantum Channels via Projected Gradient Dynamics", arXiv:2506.21830,
   https://arxiv.org/abs/2506.21830, DOI: https://doi.org/10.1007/s11128-025-04995-0. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_21830.MonotonicityAndEquilibria
public import PaperLib.Analysis.ODE.OmegaLimitCompact

import PaperLib.Analysis.ODE.LyapunovComparison
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Lyapunov Convergence Repair and `U(1)^r` Gauge Non-Isolation

This module formalizes:

1. A 2D spiral counterexample (`exists_counterexample_literal_mainasymp`) showing that the literal
   statement of `\label{thm:mainasymp}` (`main0303.tex:465-483`) fails without a LaSalle condition
   at `ω`-limit points, together with the repaired theorem
   (`asymptotic_convergence_of_lyapunov_isolated`).
2. `U(1)^r` phase-rotation gauge symmetry (`gaugeRotate`, `not_isolated_equilibria_flow`,
   `exists_feasible_equilibrium_gaugeOrbit`), proving that feasible equilibria of
   `\label{eq:dyflow}` are never isolated when `n ≥ 1` and `r ≥ 1`.

## Main declarations

* `Papers.arxiv_2506_21830.exists_counterexample_literal_mainasymp`: 2D spiral disproof of the
  literal statement of `\label{thm:mainasymp}`.
* `Papers.arxiv_2506_21830.asymptotic_convergence_of_lyapunov_isolated`: repaired LaSalle
  convergence theorem for precompact flows with isolated equilibria.
* `Papers.arxiv_2506_21830.gaugeRotate`, `gaugeRotate_mem_unitaryGroup`,
  `gaugeRotate_mixedUnitaryChannel`, `gaugeRotate_channelRemainder`,
  `gaugeRotate_isEquilibrium_iff`: `U(1)^r` phase gauge action on unitaries.
* `Papers.arxiv_2506_21830.not_isolated_equilibria_flow` and
  `Papers.arxiv_2506_21830.exists_feasible_equilibrium_gaugeOrbit`: non-isolation of all
  unitary equilibria and density-matrix non-vacuity witness.

## Source correspondence

* `\label{thm:mainasymp}` (`main0303.tex:465-519`):
  `exists_counterexample_literal_mainasymp`, `asymptotic_convergence_of_lyapunov_isolated`.
* `\label{eq:dyflow}`, `\label{thm:mainasymp0}` (`main0303.tex:257-265`, `549-556`):
  `gaugeRotate`, `not_isolated_equilibria_flow`, `exists_feasible_equilibrium_gaugeOrbit`.

## Formalization Notes

* `main0303.tex:465-519`: the literal hypothesis only asserts
  `(d/dt) φ(x(t))|_{tHat} = 0 ↔ dx/dt|_{tHat} = 0` at a point `tHat` (and the proof assumes a
  local minimum of `φ` at an `ω`-limit point makes `dφ/dt` vanish while treating `ω(x)` as a
  real interval `[x₁, x₂]`). `exists_counterexample_literal_mainasymp` refutes the literal lemma
  even when the equivalence holds for all `tHat ≥ 0`; `asymptotic_convergence_of_lyapunov_isolated`
  gives the sharp repaired LaSalle theorem.
* `main0303.tex:527-556`: `\label{eq:dyflow}`
  is invariant under `U(1)^r` phase rotations (`not_isolated_equilibria_flow`), so its equilibria
  are never isolated when `n ≥ 1, r ≥ 1`.
-/

public section

noncomputable section

namespace Papers.arxiv_2506_21830

open Complex Filter Finset Matrix Set Topology
open scoped Matrix.Norms.Frobenius ComplexConjugate InnerProductSpace

/-! ### Abstract Lyapunov convergence: counterexample and repair -/

section AbstractAsymptotic

private lemma norm_sq_euclideanFin2 (y : EuclideanSpace ℝ (Fin 2)) :
    ‖y‖ ^ 2 = (y 0) ^ 2 + (y 1) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp [Real.norm_eq_abs, sq_abs]

private lemma inner_euclideanFin2 (y z : EuclideanSpace ℝ (Fin 2)) :
    ⟪y, z⟫_ℝ = y 0 * z 0 + y 1 * z 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp only [RCLike.inner_apply, conj_trivial]
  ring

private lemma hasDerivAt_euclideanFin2 {f₀ f₁ : ℝ → ℝ} {f₀' f₁' t : ℝ}
    (h₀ : HasDerivAt f₀ f₀' t) (h₁ : HasDerivAt f₁ f₁' t) :
    HasDerivAt (fun s ↦ (EuclideanSpace.equiv (Fin 2) ℝ).symm ![f₀ s, f₁ s])
      ((EuclideanSpace.equiv (Fin 2) ℝ).symm ![f₀', f₁']) t := by
  let e : (Fin 2 → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) := (EuclideanSpace.equiv (Fin 2) ℝ).symm
  have hpi : HasDerivAt (fun s ↦ (![f₀ s, f₁ s] : Fin 2 → ℝ)) ![f₀', f₁'] t := by
    rw [hasDerivAt_pi]
    intro i; fin_cases i
    · simpa using h₀
    · simpa using h₁
  exact (e : (Fin 2 → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 2)).hasFDerivAt.comp_hasDerivAt t hpi

/-- Counterexample to the literal statement of `\label{thm:mainasymp}` (`main0303.tex:465-483`):
the 2D spiral `x(t) = r(t) (cos t, sin t)` with `r(t) = (1 - (1 / 2) exp (-2 t)) ^ (-(1 / 2))`
solves `dx/dt = h(x) := -(‖x‖² - 1) x + (-x₁, x₀)` with `φ(x) := (‖x‖² - 1)² ≥ 0`,
`d/dt φ(x(t)) ≤ 0`, `(d/dt φ(x(t))|_{tHat} = 0 ↔ dx/dt|_{tHat} = 0)` for every `tHat ≥ 0`,
compact trajectory closure, and isolated equilibrium set `{0}`, yet `x(t)` fails to converge as
`t → ∞`. -/
theorem exists_counterexample_literal_mainasymp :
    ∃ (h : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (φ : EuclideanSpace ℝ (Fin 2) → ℝ)
      (φ' : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)
      (x : ℝ → EuclideanSpace ℝ (Fin 2)),
      Continuous h ∧ Continuous φ ∧ Continuous φ' ∧
      (∀ y, 0 ≤ φ y) ∧
      (∀ y, HasFDerivAt φ (φ' y) y) ∧
      (∀ t ≥ (0 : ℝ), HasDerivAt x (h (x t)) t) ∧
      (∀ t ≥ (0 : ℝ), φ' (x t) (h (x t)) ≤ 0) ∧
      (∀ tHat ≥ (0 : ℝ),
        (deriv (fun s ↦ φ (x s)) tHat = 0 ↔ deriv x tHat = 0) ∧
        (φ' (x tHat) (h (x tHat)) = 0 ↔ h (x tHat) = 0)) ∧
      IsCompact (closure (x '' Ici 0)) ∧
      {y | h y = 0} = {0} ∧
      (∀ z, h z = 0 → ∃ U ∈ 𝓝 z, U ∩ {y | h y = 0} = {z}) ∧
      ¬ ∃ L : EuclideanSpace ℝ (Fin 2), Tendsto x atTop (𝓝 L) := by
  let e : (Fin 2 → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) := (EuclideanSpace.equiv (Fin 2) ℝ).symm
  let p₀ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).comp
      (EuclideanSpace.equiv (Fin 2) ℝ : EuclideanSpace ℝ (Fin 2) →L[ℝ] (Fin 2 → ℝ))
  let p₁ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).comp
      (EuclideanSpace.equiv (Fin 2) ℝ : EuclideanSpace ℝ (Fin 2) →L[ℝ] (Fin 2 → ℝ))
  have hp₀ : ∀ y : EuclideanSpace ℝ (Fin 2), p₀ y = y 0 := fun _ ↦ rfl
  have hp₁ : ∀ y : EuclideanSpace ℝ (Fin 2), p₁ y = y 1 := fun _ ↦ rfl
  have he_val : ∀ (v : Fin 2 → ℝ) (i : Fin 2), (e v) i = v i := fun _ _ ↦ rfl
  let h : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun y ↦
    -((‖y‖ ^ 2 - 1) • y) + e ![-y 1, y 0]
  let φ : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ (‖y‖ ^ 2 - 1) ^ 2
  let φ' : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := fun y ↦
    (2 * (‖y‖ ^ 2 - 1)) • ((2 * y 0) • p₀ + (2 * y 1) • p₁)
  let g : ℝ → ℝ := fun t ↦ 1 - (1 / 2 : ℝ) * Real.exp (-2 * t)
  let r : ℝ → ℝ := fun t ↦ (g t) ^ (-(1 / 2 : ℝ))
  let x : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ e ![r t * Real.cos t, r t * Real.sin t]
  have hg_le : ∀ {t : ℝ}, 0 ≤ t → g t ≤ 1 := fun {t} _ ↦ by
    dsimp [g]; linarith [Real.exp_pos (-2 * t)]
  have hg_ge : ∀ {t : ℝ}, 0 ≤ t → (1 / 2 : ℝ) ≤ g t := fun {t} ht ↦ by
    dsimp [g]; linarith [Real.exp_le_one_iff.2 (by linarith : -2 * t ≤ 0)]
  have hg_pos : ∀ {t : ℝ}, 0 ≤ t → 0 < g t := fun ht ↦ by linarith [hg_ge ht]
  have hx_coord : ∀ t : ℝ, (x t) 0 = r t * Real.cos t ∧ (x t) 1 = r t * Real.sin t :=
    fun _ ↦ ⟨rfl, rfl⟩
  have hx_norm_sq : ∀ t : ℝ, ‖x t‖ ^ 2 = (r t) ^ 2 := fun t ↦ by
    rw [norm_sq_euclideanFin2, (hx_coord t).1, (hx_coord t).2]
    linear_combination (r t) ^ 2 * Real.cos_sq_add_sin_sq t
  have hr_sq : ∀ {t : ℝ}, 0 ≤ t → (r t) ^ 2 = (g t)⁻¹ := fun {t} ht ↦ by
    dsimp [r]; rw [← Real.rpow_natCast, ← Real.rpow_mul (hg_pos ht).le]
    norm_num [Real.rpow_neg_one]
  have hcont_h : Continuous h :=
    (((continuous_norm.pow 2).sub continuous_const).smul continuous_id).neg.add
      (e.continuous.comp <| continuous_pi fun i ↦ by
        fin_cases i
        · exact (continuous_apply 1 |>.comp (EuclideanSpace.equiv (Fin 2) ℝ).continuous).neg
        · exact continuous_apply 0 |>.comp (EuclideanSpace.equiv (Fin 2) ℝ).continuous)
  have hcont_φ : Continuous φ := ((continuous_norm.pow 2).sub continuous_const).pow 2
  have hcont_φ' : Continuous φ' :=
    (continuous_const.mul ((continuous_norm.pow 2).sub continuous_const)).smul
      (((continuous_const.mul p₀.continuous).smul continuous_const).add
        ((continuous_const.mul p₁.continuous).smul continuous_const))
  have hφ_nonneg : ∀ y, 0 ≤ φ y := fun y ↦ sq_nonneg _
  have hφ_fderiv : ∀ y, HasFDerivAt φ (φ' y) y := fun y ↦ by
    have hfun : (fun z : EuclideanSpace ℝ (Fin 2) ↦ ‖z‖ ^ 2 - 1) =
        fun z ↦ p₀ z ^ 2 + p₁ z ^ 2 - 1 := by ext z; rw [norm_sq_euclideanFin2, hp₀, hp₁]
    have hd0 : HasFDerivAt (fun z ↦ p₀ z ^ 2) ((2 * p₀ y) • p₀) y := by
      simpa [Nat.cast_ofNat, mul_comm (p₀ y) 2] using (p₀.hasFDerivAt (x := y)).pow 2
    have hd1 : HasFDerivAt (fun z ↦ p₁ z ^ 2) ((2 * p₁ y) • p₁) y := by
      simpa [Nat.cast_ofNat, mul_comm (p₁ y) 2] using (p₁.hasFDerivAt (x := y)).pow 2
    have hd_sub : HasFDerivAt (fun z ↦ ‖z‖ ^ 2 - 1) ((2 * y 0) • p₀ + (2 * y 1) • p₁) y := by
      rw [hfun]; simpa [hp₀, hp₁] using (hd0.add hd1).sub_const 1
    simpa [φ, φ', smul_smul] using hd_sub.pow 2
  have hx_deriv : ∀ t ≥ (0 : ℝ), HasDerivAt x (h (x t)) t := fun t ht ↦ by
    have hg0 := hg_pos ht
    have hgd : HasDerivAt g (Real.exp (-2 * t)) t := by
      have h1 : HasDerivAt (fun s ↦ (-2 : ℝ) * s) (-2) t := by
        simpa using (hasDerivAt_id t).const_mul (-2 : ℝ)
      exact (((h1.exp).const_mul (1 / 2 : ℝ)).const_sub 1).congr_deriv (by ring)
    have hrd : HasDerivAt r (-(1 / 2 : ℝ) * (g t) ^ (-(3 / 2 : ℝ)) * Real.exp (-2 * t)) t :=
      ((Real.hasDerivAt_rpow_const (p := -(1 / 2 : ℝ)) (Or.inl hg0.ne')).comp t hgd).congr_deriv
        (by norm_num [mul_assoc])
    have hr_ode : -(1 / 2 : ℝ) * (g t) ^ (-(3 / 2 : ℝ)) * Real.exp (-2 * t) =
        -(r t ^ 2 - 1) * r t := by
      rw [hr_sq ht, show (g t)⁻¹ - 1 = (1 - g t) * (g t)⁻¹ by field_simp [hg0.ne']]
      have hp : (g t) ^ (-(3 / 2 : ℝ)) = (g t)⁻¹ * (g t) ^ (-(1 / 2 : ℝ)) := by
        rw [← Real.rpow_neg_one, ← Real.rpow_add hg0]; norm_num
      dsimp [r]; rw [hp]; dsimp [g]; ring
    have h0 : HasDerivAt (fun s ↦ r s * Real.cos s)
        (-(r t ^ 2 - 1) * (r t * Real.cos t) - r t * Real.sin t) t :=
      (hrd.mul (Real.hasDerivAt_cos t)).congr_deriv (by rw [hr_ode]; ring)
    have h1 : HasDerivAt (fun s ↦ r s * Real.sin s)
        (-(r t ^ 2 - 1) * (r t * Real.sin t) + r t * Real.cos t) t :=
      (hrd.mul (Real.hasDerivAt_sin t)).congr_deriv (by rw [hr_ode]; ring)
    refine (hasDerivAt_euclideanFin2 h0 h1).congr_deriv ?_
    ext i; fin_cases i
    · change -(r t ^ 2 - 1) * (r t * Real.cos t) - r t * Real.sin t = (h (x t)) 0
      dsimp [h]
      simp only [he_val, Matrix.cons_val_zero, hx_norm_sq, (hx_coord t).1, (hx_coord t).2]; ring
    · change -(r t ^ 2 - 1) * (r t * Real.sin t) + r t * Real.cos t = (h (x t)) 1
      dsimp [h]
      simp only [he_val, Matrix.cons_val_one, Matrix.cons_val_zero, hx_norm_sq,
        (hx_coord t).1, (hx_coord t).2]; ring
  have hφ_eval : ∀ t : ℝ, φ' (x t) (h (x t)) = -4 * (‖x t‖ ^ 2 - 1) ^ 2 * ‖x t‖ ^ 2 := fun t ↦ by
    dsimp [φ', h]; rw [smul_apply, add_apply, smul_apply, smul_apply, hp₀, hp₁]
    simp only [PiLp.add_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul, he_val,
      Matrix.cons_val_zero, Matrix.cons_val_one, norm_sq_euclideanFin2]; ring
  have hφ_neg : ∀ t ≥ (0 : ℝ), φ' (x t) (h (x t)) < 0 := fun t ht ↦ by
    rw [hφ_eval t, hx_norm_sq t, hr_sq ht]
    have hg0 := hg_pos ht
    have hgt1 : 1 < (g t)⁻¹ := (one_lt_inv₀ hg0).2 (by dsimp [g]; linarith [Real.exp_pos (-2 * t)])
    nlinarith [sq_pos_of_pos (sub_pos.2 hgt1), inv_pos.2 hg0]
  have hderiv_ne : ∀ t ≥ (0 : ℝ), h (x t) ≠ 0 := fun t ht hz ↦ by
    have hlt := hφ_neg t ht; rw [hz, map_zero] at hlt; exact lt_irrefl 0 hlt
  have hiff_all : ∀ tHat ≥ (0 : ℝ),
      (deriv (fun s ↦ φ (x s)) tHat = 0 ↔ deriv x tHat = 0) ∧
      (φ' (x tHat) (h (x tHat)) = 0 ↔ h (x tHat) = 0) := fun tHat ht ↦ by
    have hcomp := (hφ_fderiv (x tHat)).comp_hasDerivAt tHat (hx_deriv tHat ht)
    rw [show (fun s ↦ φ (x s)) = φ ∘ x from rfl, hcomp.deriv, (hx_deriv tHat ht).deriv]
    exact ⟨⟨fun hz ↦ absurd hz (hφ_neg tHat ht).ne, fun hz ↦ absurd hz (hderiv_ne tHat ht)⟩,
      ⟨fun hz ↦ absurd hz (hφ_neg tHat ht).ne, fun hz ↦ absurd hz (hderiv_ne tHat ht)⟩⟩
  have hcomp : IsCompact (closure (x '' Ici 0)) := by
    refine (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 2).of_isClosed_subset
      isClosed_closure (closure_minimal ?_ Metric.isClosed_closedBall)
    rintro _ ⟨t, ht, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    refine (sq_le_sq₀ (norm_nonneg _) (by norm_num)).1 ?_
    rw [hx_norm_sq t, hr_sq ht]
    have h12 : (g t)⁻¹ ≤ 2 := (inv_le_comm₀ (hg_pos ht) (by norm_num)).2 (by linarith [hg_ge ht])
    linarith
  have heq_set : {y | h y = 0} = {0} := by
    ext y; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · intro hy
      have hinner : ⟪e ![-y 1, y 0], h y⟫_ℝ = 0 := by rw [hy, inner_zero_right]
      have hcalc : ⟪e ![-y 1, y 0], h y⟫_ℝ = ‖y‖ ^ 2 := by
        dsimp [h]; rw [inner_euclideanFin2]
        simp only [PiLp.add_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul, he_val,
          Matrix.cons_val_zero, Matrix.cons_val_one, norm_sq_euclideanFin2]; ring
      rwa [hcalc, sq_eq_zero_iff, norm_eq_zero] at hinner
    · rintro rfl; ext i; fin_cases i <;> simp [h, e]
  have hiso : ∀ z, h z = 0 → ∃ U ∈ 𝓝 z, U ∩ {y | h y = 0} = {z} := fun z hz ↦ by
    have hz0 : z = 0 := Set.mem_singleton_iff.1 (heq_set ▸ hz)
    subst hz0; exact ⟨Set.univ, Filter.univ_mem, by rw [Set.univ_inter, heq_set]⟩
  have hnolim : ¬ ∃ L : EuclideanSpace ℝ (Fin 2), Tendsto x atTop (𝓝 L) := by
    rintro ⟨L, hL⟩
    have hcoord0 : Tendsto (fun t ↦ (x t) 0) atTop (𝓝 (L 0)) := (p₀.continuous.tendsto L).comp hL
    have hr_ge1 : ∀ {s : ℝ}, 0 ≤ s → 1 ≤ r s := fun {s} hs ↦ by
      have hsq : 1 ≤ r s ^ 2 := by rw [hr_sq hs]; exact (one_le_inv₀ (hg_pos hs)).2 (hg_le hs)
      nlinarith [Real.rpow_nonneg (hg_pos hs).le (-(1 / 2 : ℝ))]
    have hL1 : 1 ≤ L 0 := by
      refine ge_of_tendsto (hcoord0.comp ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_mul_const
        (show 0 < 2 * Real.pi by positivity))) (Eventually.of_forall fun k ↦ ?_)
      change 1 ≤ (x ((k : ℝ) * (2 * Real.pi))) 0
      rw [(hx_coord _).1, Real.cos_nat_mul_two_pi, mul_one]; exact hr_ge1 (by positivity)
    have hL2 : L 0 ≤ -1 := by
      refine le_of_tendsto (hcoord0.comp (((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_mul_const
        (show 0 < 2 * Real.pi by positivity)).atTop_add (tendsto_const_nhds (x := Real.pi))))
        (Eventually.of_forall fun k ↦ ?_)
      change (x ((k : ℝ) * (2 * Real.pi) + Real.pi)) 0 ≤ -1
      rw [(hx_coord _).1, Real.cos_add_pi, Real.cos_nat_mul_two_pi, mul_neg_one]
      linarith [hr_ge1 (by positivity : 0 ≤ (k : ℝ) * (2 * Real.pi) + Real.pi)]
    linarith
  exact ⟨h, φ, φ', x, hcont_h, hcont_φ, hcont_φ', hφ_nonneg, hφ_fderiv, hx_deriv,
    fun t ht ↦ (hφ_neg t ht).le, hiff_all, hcomp, heq_set, hiso, hnolim⟩

/-- Repaired `\label{thm:mainasymp}` (`main0303.tex:465-519`): for a precompact solution `x` on
`[0, ∞)` of `dx/dt = h(x)` with continuous `h`, nonnegative `C¹` Lyapunov function `φ`
(`HasFDerivAt φ (φ' y) y` with continuous `φ'`), nonincreasing `φ(x(t))`, LaSalle condition
`φ' y (h y) = 0 → h y = 0` on `ODE.omegaLimitSet x`, and isolated equilibria, `x(t)` converges to a
unique equilibrium `x_star` as `t → ∞`. -/
theorem asymptotic_convergence_of_lyapunov_isolated {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {h : E → E} {φ : E → ℝ} {φ' : E → E →L[ℝ] ℝ} {x : ℝ → E}
    (hh : Continuous h) (hφ' : Continuous φ')
    (hφ_deriv : ∀ y, HasFDerivAt φ (φ' y) y)
    (hφ_nonneg : ∀ y, 0 ≤ φ y)
    (hx_deriv : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt x (h (x t)) (Ici 0) t)
    (hdec : ∀ t ∈ Ici (0 : ℝ), φ' (x t) (h (x t)) ≤ 0)
    (hlasalle : ∀ y ∈ ODE.omegaLimitSet x, φ' y (h y) = 0 → h y = 0)
    (hcomp : IsCompact (closure (x '' Ici 0)))
    (hiso : ∀ z, h z = 0 → ∃ U ∈ 𝓝 z, U ∩ {y | h y = 0} = {z}) :
    ∃ x_star : E, h x_star = 0 ∧ ODE.omegaLimitSet x = {x_star} ∧
      Tendsto x atTop (𝓝 x_star) := by
  let g : ℝ → ℝ := fun t ↦ φ (x t)
  let g' : ℝ → ℝ := fun t ↦ φ' (x t) (h (x t))
  have hg_deriv : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt g (g' t) (Ici 0) t := fun t ht ↦
    (hφ_deriv (x t)).comp_hasDerivWithinAt t (hx_deriv t ht)
  have hg_anti : AntitoneOn g (Ici 0) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0)
      (fun t ht ↦ (hg_deriv t ht).continuousWithinAt)
      (fun t ht ↦ by rw [interior_Ici] at ht; exact (hg_deriv t ht.le).mono interior_subset)
      (fun t ht ↦ hdec t (interior_subset ht))
  have hbdd : BddBelow (g '' Ici 0) := ⟨0, by rintro _ ⟨t, _, rfl⟩; exact hφ_nonneg (x t)⟩
  let L : ℝ := sInf (g '' Ici 0)
  have hg_lim : Tendsto g atTop (𝓝 L) := by
    have hne : (g '' Ici 0).Nonempty := ⟨g 0, 0, le_rfl, rfl⟩
    refine tendsto_order.mpr ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
    · exact (eventually_ge_atTop 0).mono fun t ht ↦ ha.trans_le (csInf_le hbdd ⟨t, ht, rfl⟩)
    · obtain ⟨_, ⟨t₁, ht₁, rfl⟩, hlt⟩ := exists_lt_of_csInf_lt hne hb
      exact (eventually_ge_atTop t₁).mono fun t ht ↦ (hg_anti ht₁ (ht₁.trans ht) ht).trans_lt hlt
  have hx_cont : ContinuousOn x (Ici 0) := fun t ht ↦ (hx_deriv t ht).continuousWithinAt
  obtain ⟨yM, _, hyM⟩ := hcomp.exists_isMaxOn ⟨x 0, subset_closure ⟨0, le_rfl, rfl⟩⟩
    hh.norm.continuousOn
  have hx_lip : LipschitzOnWith ⟨‖h yM‖, norm_nonneg _⟩ x (Ici 0) := by
    refine (convex_Ici (0 : ℝ)).lipschitzOnWith_of_nnNorm_derivWithin_le (f := x)
      (fun t ht ↦ (hx_deriv t ht).differentiableWithinAt) fun t ht ↦ ?_
    have hderiv_eq := (hx_deriv t ht).derivWithin (uniqueDiffOn_Ici (0 : ℝ) t ht)
    exact NNReal.coe_le_coe.1
      (by rw [coe_nnNorm, hderiv_eq]; exact hyM (subset_closure ⟨t, ht, rfl⟩))
  have hψ_cont : Continuous (fun y : E ↦ φ' y (h y)) := hφ'.clm_apply hh
  have hg'_uc : UniformContinuousOn g' (Ici 0) :=
    (hcomp.uniformContinuousOn_of_continuous hψ_cont.continuousOn).comp
      hx_lip.uniformContinuousOn fun t ht ↦ subset_closure ⟨t, ht, rfl⟩
  have hg'_lim : Tendsto g' atTop (𝓝 0) :=
    ODE.tendsto_zero_of_uniformContinuousOn_of_hasDerivWithinAt
      (fun t ht ↦ (hg_deriv t ht).continuousWithinAt) hg_lim
      (fun t ht ↦ (hg_deriv t ht).mono (Ici_subset_Ici.2 ht)) hg'_uc
  have hΩ_eq : ∀ y ∈ ODE.omegaLimitSet x, h y = 0 := fun y hy ↦ by
    obtain ⟨t, ht_top, hy_lim⟩ := ODE.mem_omegaLimitSet_iff_exists_seq.1 hy
    exact hlasalle y hy (tendsto_nhds_unique ((hψ_cont.tendsto y).comp hy_lim)
      (hg'_lim.comp ht_top))
  obtain ⟨x_star, hx_star⟩ := ODE.nonempty_omegaLimitSet_of_isCompact_closure hcomp
  obtain ⟨U, hU_nhds, hU_eq⟩ := hiso x_star (hΩ_eq x_star hx_star)
  obtain ⟨r, hr_pos, hr_ball⟩ := Metric.mem_nhds_iff.1 hU_nhds
  have hΩ_sub : ODE.omegaLimitSet x ⊆ {x_star} := by
    have hΩ_conn := ODE.isConnected_omegaLimitSet_of_isCompact_closure hx_cont hcomp
    have hsub_open : ODE.omegaLimitSet x ⊆
        Metric.ball x_star r ∪ (Metric.closedBall x_star (r / 2))ᶜ := fun y hy ↦ by
      by_cases hyx : y = x_star
      · left; subst hyx; exact Metric.mem_ball_self hr_pos
      · right
        have hy_notU : y ∉ U := fun hyU ↦
          hyx (Set.mem_singleton_iff.1 (hU_eq ▸ ⟨hyU, hΩ_eq y hy⟩))
        have hr_le : r ≤ dist y x_star := by
          by_contra! hlt; exact hy_notU (hr_ball (Metric.mem_ball.2 hlt))
        simp only [Set.mem_compl_iff, Metric.mem_closedBall, not_le]; linarith
    have hno_out : ODE.omegaLimitSet x ∩ (Metric.closedBall x_star (r / 2))ᶜ = ∅ := by
      by_contra hne
      obtain ⟨z, hzΩ, hz1, hz2⟩ := hΩ_conn.isPreconnected (Metric.ball x_star r)
        (Metric.closedBall x_star (r / 2))ᶜ Metric.isOpen_ball
        Metric.isClosed_closedBall.isOpen_compl hsub_open
        ⟨x_star, hx_star, Metric.mem_ball_self hr_pos⟩ (Set.nonempty_iff_ne_empty.2 hne)
      have hz_eq : z = x_star := Set.mem_singleton_iff.1 (hU_eq ▸ ⟨hr_ball hz1, hΩ_eq z hzΩ⟩)
      subst hz_eq; simp [Metric.mem_closedBall] at hz2; linarith [half_pos hr_pos]
    intro y hy; by_contra hy_ne
    exact Set.eq_empty_iff_forall_notMem.1 hno_out y ⟨hy, (hsub_open hy).resolve_left fun hyb ↦
      hy_ne (Set.mem_singleton_iff.1 (hU_eq ▸ ⟨hr_ball hyb, hΩ_eq y hy⟩))⟩
  have hΩ_sing : ODE.omegaLimitSet x = {x_star} :=
    Set.Subset.antisymm hΩ_sub (Set.singleton_subset_iff.2 hx_star)
  have hdist_lim : Tendsto (fun t ↦ dist (x t) x_star) atTop (𝓝 0) := by
    simpa [hΩ_sing, Metric.infDist_singleton] using
      ODE.tendsto_infDist_omegaLimitSet_zero_of_isCompact_closure hcomp
  exact ⟨x_star, hΩ_eq x_star hx_star, hΩ_sing, tendsto_iff_dist_tendsto_zero.2 hdist_lim⟩

end AbstractAsymptotic

/-! ### `U(1)^r` Gauge Symmetry and Equilibrium Non-Isolation -/

section GaugeSymmetry

/-- Componentwise `U(1)^r` phase rotation `U_k ↦ exp (I * θ_k) • U_k`. -/
def gaugeRotate {n r : ℕ} (θ : Fin r → ℝ)
    (U : Fin r → Matrix (Fin n) (Fin n) ℂ) : Fin r → Matrix (Fin n) (Fin n) ℂ :=
  fun k ↦ Complex.exp (Complex.I * (θ k : ℂ)) • U k

theorem gaugeRotate_def {n r : ℕ} (θ : Fin r → ℝ)
    (U : Fin r → Matrix (Fin n) (Fin n) ℂ) :
    gaugeRotate θ U = fun k ↦ Complex.exp (Complex.I * (θ k : ℂ)) • U k := by
  rfl

@[simp]
theorem gaugeRotate_apply {n r : ℕ} (θ : Fin r → ℝ)
    (U : Fin r → Matrix (Fin n) (Fin n) ℂ) (k : Fin r) :
    gaugeRotate θ U k = Complex.exp (Complex.I * (θ k : ℂ)) • U k := by
  rfl

private lemma exp_I_mul_ofReal_mul_conj (t : ℝ) :
    Complex.exp (Complex.I * (t : ℂ)) * star (Complex.exp (Complex.I * (t : ℂ))) = 1 := by
  rw [Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal,
    ← Complex.exp_add, show Complex.I * (t : ℂ) + -Complex.I * (t : ℂ) = 0 by ring,
    Complex.exp_zero]

private lemma conj_mul_exp_I_mul_ofReal (t : ℝ) :
    star (Complex.exp (Complex.I * (t : ℂ))) * Complex.exp (Complex.I * (t : ℂ)) = 1 := by
  rw [mul_comm]; exact exp_I_mul_ofReal_mul_conj t

/-- `gaugeRotate` preserves membership in `Matrix.unitaryGroup`. -/
theorem gaugeRotate_mem_unitaryGroup {n r : ℕ} (θ : Fin r → ℝ)
    {U : Fin r → Matrix (Fin n) (Fin n) ℂ}
    (hU : ∀ k : Fin r, U k ∈ Matrix.unitaryGroup (Fin n) ℂ) (k : Fin r) :
    gaugeRotate θ U k ∈ Matrix.unitaryGroup (Fin n) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, gaugeRotate_apply, star_smul, smul_mul_smul_comm,
    exp_I_mul_ofReal_mul_conj, one_smul]
  exact Matrix.mem_unitaryGroup_iff.1 (hU k)

/-- `gaugeRotate` leaves `mixedUnitaryChannel` invariant. -/
theorem gaugeRotate_mixedUnitaryChannel {n r : ℕ} (θ : Fin r → ℝ) (p : Fin r → ℝ)
    (U : Fin r → Matrix (Fin n) (Fin n) ℂ) (ρ : Matrix (Fin n) (Fin n) ℂ) :
    mixedUnitaryChannel p (gaugeRotate θ U) ρ = mixedUnitaryChannel p U ρ := by
  simp only [mixedUnitaryChannel_def, gaugeRotate_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Matrix.conjTranspose_smul, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul, smul_smul,
    smul_smul, mul_assoc (p k : ℂ), conj_mul_exp_I_mul_ofReal, mul_one]

/-- `gaugeRotate` leaves `channelRemainder` invariant. -/
theorem gaugeRotate_channelRemainder {n r : ℕ} (θ : Fin r → ℝ) (ρ : Matrix (Fin n) (Fin n) ℂ)
    (p : Fin r → ℝ) (U : Fin r → Matrix (Fin n) (Fin n) ℂ) (k : Fin r) :
    channelRemainder ρ p (gaugeRotate θ U) k = channelRemainder ρ p U k := by
  simp only [channelRemainder_def, gaugeRotate_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Matrix.conjTranspose_smul, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul, smul_smul,
    smul_smul, mul_assoc (p j : ℂ), conj_mul_exp_I_mul_ofReal, mul_one]

/-- `gaugeRotate` preserves `IsEquilibrium ρ σ` identically. -/
theorem gaugeRotate_isEquilibrium_iff {n r : ℕ} (θ : Fin r → ℝ)
    (ρ σ : Matrix (Fin n) (Fin n) ℂ) (p : Fin r → ℝ)
    (U : Fin r → Matrix (Fin n) (Fin n) ℂ) :
    IsEquilibrium ρ σ (p, gaugeRotate θ U) ↔ IsEquilibrium ρ σ (p, U) := by
  have hgp : ∀ k : Fin r, paperGradP ρ σ p (gaugeRotate θ U) k = paperGradP ρ σ p U k := fun k ↦ by
    rw [paperGradP_def, paperGradP_def, gaugeRotate_channelRemainder, gaugeRotate_apply,
      Matrix.conjTranspose_smul, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul, smul_smul,
      mul_comm (star _), exp_I_mul_ofReal_mul_conj, one_smul]
  have hgu : ∀ k : Fin r, paperGradU ρ σ p (gaugeRotate θ U) k =
      Complex.exp (Complex.I * (θ k : ℂ)) • paperGradU ρ σ p U k := fun k ↦ by
    rw [paperGradU_def, paperGradU_def, gaugeRotate_channelRemainder, gaugeRotate_apply,
      Matrix.mul_smul, Matrix.smul_mul]; simp only [smul_smul]; congr 1; ring
  have hfu : ∀ k : Fin r, flowFieldU ρ σ p (gaugeRotate θ U) k =
      Complex.exp (Complex.I * (θ k : ℂ)) • flowFieldU ρ σ p U k := fun k ↦ by
    rw [flowFieldU_def, flowFieldU_def, gaugeRotate_apply, hgu k, Matrix.conjTranspose_smul,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul, conj_mul_exp_I_mul_ofReal, one_smul,
      neg_mul, Matrix.smul_mul, ← smul_neg, neg_mul]
  rw [isEquilibrium_iff, isEquilibrium_iff]
  refine and_congr (forall_congr' fun k ↦ by simp only [flowFieldP_def, hgp])
    (forall_congr' fun k ↦ ?_)
  rw [hfu k]; exact smul_eq_zero_iff_right (Complex.exp_ne_zero _)

/-- Equilibria of `\label{eq:dyflow}` on `stdSimplexSet r × U(n)^r` are never isolated whenever
`1 ≤ n` and `1 ≤ r` (`U(1)^r` gauge orbit). -/
theorem not_isolated_equilibria_flow {n r : ℕ} (hn : 1 ≤ n) (hr : 1 ≤ r)
    (ρ σ : Matrix (Fin n) (Fin n) ℂ) (p : Fin r → ℝ)
    (U : Fin r → Matrix (Fin n) (Fin n) ℂ)
    (hU : ∀ k : Fin r, U k ∈ Matrix.unitaryGroup (Fin n) ℂ)
    (heq : IsEquilibrium ρ σ (p, U)) :
    ¬ ∃ V ∈ 𝓝 (p, U),
      V ∩ {x : (Fin r → ℝ) × (Fin r → Matrix (Fin n) (Fin n) ℂ) |
        IsEquilibrium ρ σ x} = {(p, U)} := by
  rintro ⟨V, hV_nhds, hV_eq⟩
  let θ : ℝ → Fin r → ℝ := fun t k ↦ if k = ⟨0, hr⟩ then t else 0
  let curve : ℝ → (Fin r → ℝ) × (Fin r → Matrix (Fin n) (Fin n) ℂ) :=
    fun t ↦ (p, gaugeRotate (θ t) U)
  have hcurve0 : curve 0 = (p, U) := by ext k i j <;> simp [curve, θ, gaugeRotate_apply]
  have hcont_curve : Continuous curve := continuous_const.prodMk <| continuous_pi fun k ↦ by
    have hcont_c : Continuous (fun t : ℝ ↦ Complex.exp (Complex.I * (θ t k : ℂ))) := by
      by_cases hk : k = ⟨0, hr⟩
      · simp only [θ, hk, ↓reduceIte]
        exact Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
      · simp only [θ, hk, ↓reduceIte]; exact continuous_const
    exact hcont_c.smul continuous_const
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.1
    ((hcont_curve.tendsto 0).eventually (by rwa [hcurve0]))
  let t : ℝ := min (δ / 2) Real.pi
  have ht_pos : 0 < t := lt_min (half_pos hδ_pos) Real.pi_pos
  have ht_lt : dist t 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos ht_pos]
    exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ_pos)
  have ht_eq_pt : curve t = (p, U) := Set.mem_singleton_iff.1
    (hV_eq ▸ ⟨hδ ht_lt, (gaugeRotate_isEquilibrium_iff (θ t) ρ σ p U).2 heq⟩)
  have hsub : (Complex.exp (Complex.I * (t : ℂ)) - 1) • U ⟨0, hr⟩ = 0 := by
    have h0 : Complex.exp (Complex.I * (t : ℂ)) • U ⟨0, hr⟩ = U ⟨0, hr⟩ := by
      simpa [curve, gaugeRotate_apply, θ] using congrFun (Prod.ext_iff.1 ht_eq_pt).2 ⟨0, hr⟩
    rw [sub_smul, one_smul, h0, sub_self]
  have hU0_ne : U ⟨0, hr⟩ ≠ 0 := fun hz ↦ by
    have h1 := Matrix.mem_unitaryGroup_iff.1 (hU ⟨0, hr⟩)
    rw [hz, Matrix.zero_mul] at h1
    simpa using congrArg (fun M : Matrix (Fin n) (Fin n) ℂ ↦ M ⟨0, hn⟩ ⟨0, hn⟩) h1
  have hexp_eq1 : Complex.exp ((t : ℂ) * Complex.I) = 1 := by
    simpa [mul_comm] using sub_eq_zero.1 ((smul_eq_zero.1 hsub).resolve_right hU0_ne)
  have hre : Real.cos t = 1 := by
    simpa [Complex.exp_ofReal_mul_I_re] using congrArg Complex.re hexp_eq1
  exact ht_pos.ne' ((Real.cos_eq_one_iff_of_lt_of_lt (by linarith [Real.pi_pos])
    (lt_of_le_of_lt (min_le_right _ _) (by linarith [Real.pi_pos]))).1 hre)

/-- Non-vacuity witness for `not_isolated_equilibria_flow`: for any `1 ≤ n` and `1 ≤ r`,
`(p_k = 1 / r, U_k = 1)` with maximally mixed density matrices `ρ = σ = (n : ℝ)⁻¹ • 1` is a
feasible equilibrium in `stdSimplexSet r × U(n)^r`. -/
theorem exists_feasible_equilibrium_gaugeOrbit {n r : ℕ} (hn : 1 ≤ n) (hr : 1 ≤ r) :
    let ρ : Matrix (Fin n) (Fin n) ℂ := (n : ℝ)⁻¹ • (1 : Matrix (Fin n) (Fin n) ℂ)
    let σ : Matrix (Fin n) (Fin n) ℂ := (n : ℝ)⁻¹ • (1 : Matrix (Fin n) (Fin n) ℂ)
    let p : Fin r → ℝ := fun _ ↦ (r : ℝ)⁻¹
    let U : Fin r → Matrix (Fin n) (Fin n) ℂ := fun _ ↦ 1
    ρ.IsDensityMatrix ∧
    σ.IsDensityMatrix ∧
    p ∈ stdSimplexSet r ∧
    (∀ k : Fin r, U k ∈ Matrix.unitaryGroup (Fin n) ℂ) ∧
    IsEquilibrium ρ σ (p, U) ∧
    (¬ ∃ V ∈ 𝓝 (p, U),
      V ∩ {x : (Fin r → ℝ) × (Fin r → Matrix (Fin n) (Fin n) ℂ) |
        IsEquilibrium ρ σ x} = {(p, U)}) := by
  intro ρ σ p U
  have hne : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hρ : ρ.IsDensityMatrix := by
    simpa only [ρ, Fintype.card_fin] using
      (Matrix.isDensityMatrix_inv_card_smul_one (𝕜 := ℂ) (m := Fin n))
  have hr_ne : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hp : p ∈ stdSimplexSet r := by
    rw [mem_stdSimplexSet_iff]
    exact ⟨fun _ ↦ inv_nonneg.2 (Nat.cast_nonneg r), by
      simp [p, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_inv_cancel₀ hr_ne]⟩
  have hU : ∀ k : Fin r, U k ∈ Matrix.unitaryGroup (Fin n) ℂ := fun _ ↦ by simp [U]
  have hmix : mixedUnitaryChannel p U ρ = σ := by
    rw [mixedUnitaryChannel_def]
    simp only [p, U, Matrix.conjTranspose_one, Matrix.mul_one, Matrix.one_mul,
      Complex.ofReal_inv, Complex.ofReal_natCast, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin]
    rw [← Nat.cast_smul_eq_nsmul ℂ r, smul_smul,
      mul_inv_cancel₀ (Nat.cast_ne_zero.2 (by omega)), one_smul]
  have hrem : ∀ k : Fin r, channelRemainder ρ p U k - σ = -(((r : ℝ)⁻¹ : ℂ) • ρ) := fun k ↦ by
    have hadd := channelRemainder_add_term ρ p U k
    rw [hmix] at hadd
    have hpk : (p k : ℂ) • (U k * ρ * (U k)ᴴ) = ((r : ℝ)⁻¹ : ℂ) • ρ := by
      dsimp only [p, U]
      rw [Matrix.conjTranspose_one, Matrix.mul_one, Matrix.one_mul,
        Complex.ofReal_inv, Complex.ofReal_natCast]
    rw [hpk] at hadd
    rw [← hadd, sub_add_cancel_left]
  have hgp : ∀ k : Fin r, paperGradP ρ σ p U k = 0 := fun k ↦ by
    rw [paperGradP_def, hrem k]
    dsimp only [U, p]
    rw [Matrix.conjTranspose_one, Matrix.mul_one, Matrix.one_mul, realFrobInner_neg_left,
      ← Complex.ofReal_inv, realFrobInner_ofReal_smul_left, realFrobInner_self, neg_add_cancel]
  have hfp : ∀ k : Fin r, flowFieldP ρ σ p U k = 0 := fun k ↦ by
    rw [flowFieldP_def]
    simp [hgp]
  have hfu : ∀ k : Fin r, flowFieldU ρ σ p U k = 0 := fun k ↦ by
    rw [flowFieldU_def]
    have hherm : ((U k)ᴴ * paperGradU ρ σ p U k).IsHermitian := by
      rw [paperGradU_def, hrem k]
      dsimp only [U, p]
      rw [Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one, Matrix.neg_mul,
        Matrix.smul_mul]
      rw [Matrix.IsHermitian]
      simp [Matrix.conjTranspose_smul, Matrix.conjTranspose_neg, Matrix.conjTranspose_mul,
        hρ.isHermitian.eq]
    rw [skewPart_eq_zero_of_isHermitian hherm, Matrix.mul_zero]
  have heq : IsEquilibrium ρ σ (p, U) := isEquilibrium_iff.2 ⟨hfp, hfu⟩
  exact ⟨hρ, hρ, hp, hU, heq, not_isolated_equilibria_flow hn hr ρ σ p U hU heq⟩

end GaugeSymmetry

end Papers.arxiv_2506_21830
