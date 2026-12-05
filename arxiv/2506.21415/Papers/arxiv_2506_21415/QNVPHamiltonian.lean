module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. W. Burby, D. A. Kaltsas, P. J. Morrison,
   E. Tassi, G. N. Throumoulopoulos, "Hamiltonian formulation of the quasineutral Vlasov-Poisson
   system", arXiv:2506.21415 (v2), https://arxiv.org/abs/2506.21415. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_21415.PoissonDirac
public import Papers.arxiv_2506_21415.SlowManifold

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Topology.Algebra.Module.Basic

/-!
# QNVP Hamiltonian, Slow-Manifold Functional Derivatives, and Planar Identities

This module formalizes the QNVP Hamiltonian $\mathcal{H}_\Sigma = \lim_{\delta \to 0}
\mathcal{H}_E|_{\Sigma}$, slow-manifold functional derivatives $\delta \mathcal{H}_\Sigma$,
and the planar vector/tensor identities used in Section III (`manuscript.tex:333-335, 355-359,
406-412, 420, 427`) of `arXiv:2506.21415v2`, under standard Lean axioms:

1. **QNVP Hamiltonian $\mathcal{H}_\Sigma$ and $\delta \to 0$ limit** (`manuscript.tex:406-408`):
   `qnvpHamiltonian`, `centeredHamiltonian_on_slowManifold_eq`,
   `tendsto_centeredHamiltonian_on_slowManifold`, and `tendsto_centeredHamiltonian_perturbed`.
2. **Slow-manifold functional derivatives** (`manuscript.tex:355-359, 410-412`):
   `HasSlowManifoldFuncDeriv`, `qnvpHamiltonianCovec`, `hasSlowManifoldFuncDeriv_qnvpHamiltonian`,
   and `qnvpHamiltonian_dn0_literal_counterexample`.
3. **Planar vector/tensor identities** (`manuscript.tex:420, 427`):
   `torusTensorDiv_dyad_divFree`, `momentum_advection_identity_literal_counterexample`,
   `grad_inner_eq_vecAdvect_sub_vorticity`, and
   `kinetic_vorticity_identity_literal_counterexample`.

## Formalization Notes

* Confirmed source discrepancy (#4a, `manuscript.tex:410`): under the pairing
  `manuscript.tex:357` over $\mathbb{T}^2$ of volume $(2\pi)^2$, the constant density functional
  derivative $\delta\mathcal{H}_\Sigma / \delta n_0$ carries a factor $(2\pi)^{-2}$
  (`qnvpHamiltonianCovec`, `qnvpHamiltonian_dn0_literal_counterexample`).
* Confirmed source discrepancy (#4b, `manuscript.tex:420`): for divergence-free $\bm{\pi}$ and
  constant $n_0 \neq 0$, the kinetic-energy gradient term carries a factor $\frac{1}{2}$
  (`torusTensorDiv_dyad_divFree`, `momentum_advection_identity_literal_counterexample`).
* Confirmed source discrepancy (#4c, `manuscript.tex:427`): with
  $\Omega = -\partial_{\bm{q}}\cdot(\mathbb{J} n_0^{-1}\bm{\pi})$, the identity holds for
  $n_0^{-1}\bm{\pi}$ rather than $\bm{\pi}$ (`grad_inner_eq_vecAdvect_sub_vorticity`,
  `kinetic_vorticity_identity_literal_counterexample`).
-/

public section

noncomputable section

namespace Papers.arxiv_2506_21415

open MeasureTheory Set Filter Topology
open scoped InnerProductSpace

/-! ### 1. QNVP Hamiltonian $\mathcal{H}_\Sigma$ and $\delta \to 0$ Limit -/

/-- Quasineutral Vlasov-Poisson Hamiltonian $\mathcal{H}_\Sigma(n_0, \bm{\pi}, \varrho)$ on the
slow manifold $\Sigma$ (`manuscript.tex:406`). -/
def qnvpHamiltonian (n₀ : ℝ) (vField : Torus2 → Vec2) (ϱ : PhaseFn) : ℝ :=
  2⁻¹ * (∫ z, ∫ ξ, ‖ξ‖ ^ 2 * (n₀ * ϱ z ξ) ∂volume ∂torusMeasure) +
    2⁻¹ * (∫ z, ‖n₀⁻¹ • vField z‖ ^ 2 * n₀ ∂torusMeasure)

theorem qnvpHamiltonian_def (n₀ : ℝ) (vField : Torus2 → Vec2) (ϱ : PhaseFn) :
    qnvpHamiltonian n₀ vField ϱ =
      2⁻¹ * (∫ z, ∫ ξ, ‖ξ‖ ^ 2 * (n₀ * ϱ z ξ) ∂volume ∂torusMeasure) +
        2⁻¹ * (∫ z, ‖n₀⁻¹ • vField z‖ ^ 2 * n₀ ∂torusMeasure) := by rfl

/-- On $\Sigma$, where $n \equiv n_0$ is spatially constant, the electrostatic energy in
`centeredHamiltonian` vanishes identically and $\mathcal{H}_E|_{\Sigma} = \mathcal{H}_\Sigma$. -/
theorem centeredHamiltonian_on_slowManifold_eq (δ Λ n₀ : ℝ) (vField : Torus2 → Vec2)
    (ϱ : PhaseFn) :
    centeredHamiltonian δ Λ (fun _ ↦ n₀, vField, ϱ) = qnvpHamiltonian n₀ vField ϱ := by
  have hpot : poissonPotential δ Λ (fun _ ↦ n₀) = fun _ ↦ 0 := funext fun z ↦ by
    rw [poissonPotential_def, invLaplacian_const, mul_zero]
  rw [centeredHamiltonian_def, qnvpHamiltonian_def, hpot, torusGrad_const]
  simp

/-- Constant-state quasineutral limit $\lim_{\delta \to 0} \mathcal{H}_E|_{\Sigma} =
\mathcal{H}_\Sigma$ on $\Sigma$ (`manuscript.tex:334`). -/
theorem tendsto_centeredHamiltonian_on_slowManifold (Λ n₀ : ℝ) (vField : Torus2 → Vec2)
    (ϱ : PhaseFn) :
    Tendsto (fun δ ↦ centeredHamiltonian δ Λ (fun _ ↦ n₀, vField, ϱ))
      (𝓝[≠] (0 : ℝ)) (𝓝 (qnvpHamiltonian n₀ vField ϱ)) := by
  simpa only [centeredHamiltonian_on_slowManifold_eq] using tendsto_const_nhds

/-- Perturbed quasineutral limit (`manuscript.tex:406`): for $n = n_0 + \delta^2 n_2$ with
$n - n_0 = O(\delta^2)$, the electrostatic energy vanishes as $\delta \to 0$ and
$\mathcal{H}_E(n_0 + \delta^2 n_2, \bm{\pi}, \varrho) \to \mathcal{H}_\Sigma(n_0, \bm{\pi},
\varrho)$. -/
theorem tendsto_centeredHamiltonian_perturbed {Λ n₀ : ℝ} (hΛ : Λ ≠ 0) (hn₀ : n₀ ≠ 0)
    {n₂ : Torus2 → ℝ} (hn₂ : IsSmoothTorus n₂)
    (_hn₂_mean : ∫ z, n₂ z ∂torusMeasure = 0)
    {vField : Torus2 → Vec2} (hv : IsSmoothTorusVec vField)
    {ϱ : PhaseFn} (hϱ : IsSchwartzPhase ϱ) :
    Tendsto (fun δ ↦ centeredHamiltonian δ Λ (fun z ↦ n₀ + δ ^ 2 * n₂ z, vField, ϱ))
      (𝓝[≠] (0 : ℝ)) (𝓝 (qnvpHamiltonian n₀ vField ϱ)) := by
  have hs1 := isPolyGrowthPhase_norm_sq.mul_isSchwartzPhase (hϱ.const_mul n₀)
  have hs2 := isPolyGrowthPhase_norm_sq.mul_isSchwartzPhase (hn₂.mul_isSchwartzPhase hϱ)
  have ht1_eq : ∀ δ : ℝ,
      (2⁻¹ * ∫ z, ∫ ξ, ‖ξ‖ ^ 2 * ((n₀ + δ ^ 2 * n₂ z) * ϱ z ξ) ∂volume ∂torusMeasure) =
        2⁻¹ * (∫ z, ∫ ξ, ‖ξ‖ ^ 2 * (n₀ * ϱ z ξ) ∂volume ∂torusMeasure) +
          (2⁻¹ * ∫ z, ∫ ξ, ‖ξ‖ ^ 2 * (n₂ z * ϱ z ξ) ∂volume ∂torusMeasure) * δ ^ 2 := fun δ ↦ by
    have hz : ∀ z, (∫ ξ, ‖ξ‖ ^ 2 * ((n₀ + δ ^ 2 * n₂ z) * ϱ z ξ)) =
        (∫ ξ, ‖ξ‖ ^ 2 * (n₀ * ϱ z ξ)) + δ ^ 2 * ∫ ξ, ‖ξ‖ ^ 2 * (n₂ z * ϱ z ξ) := fun z ↦ by
      rw [show (fun ξ ↦ ‖ξ‖ ^ 2 * ((n₀ + δ ^ 2 * n₂ z) * ϱ z ξ)) =
          fun ξ ↦ ‖ξ‖ ^ 2 * (n₀ * ϱ z ξ) + δ ^ 2 * (‖ξ‖ ^ 2 * (n₂ z * ϱ z ξ)) from
          funext fun ξ ↦ by ring,
        integral_add (hs1.integrable_vel z) ((hs2.integrable_vel z).const_mul _),
        integral_const_mul]
    simp_rw [hz]
    rw [integral_add hs1.isSmoothTorus_integral.integrable
      (hs2.isSmoothTorus_integral.const_mul _).integrable, integral_const_mul]; ring
  have ht1 : Tendsto
      (fun δ ↦ 2⁻¹ * ∫ z, ∫ ξ, ‖ξ‖ ^ 2 * ((n₀ + δ ^ 2 * n₂ z) * ϱ z ξ) ∂volume ∂torusMeasure)
      (𝓝[≠] (0 : ℝ)) (𝓝 (2⁻¹ * ∫ z, ∫ ξ, ‖ξ‖ ^ 2 * (n₀ * ϱ z ξ) ∂volume ∂torusMeasure)) := by
    have hc : Continuous (fun δ : ℝ ↦
        2⁻¹ * ∫ z, ∫ ξ, ‖ξ‖ ^ 2 * (n₀ * ϱ z ξ) ∂volume ∂torusMeasure +
          (2⁻¹ * ∫ z, ∫ ξ, ‖ξ‖ ^ 2 * (n₂ z * ϱ z ξ) ∂volume ∂torusMeasure) * δ ^ 2) :=
      continuous_const.add (continuous_const.mul (continuous_pow 2))
    simpa [ht1_eq] using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  obtain ⟨C₂, hC₂⟩ := isCompact_univ.exists_bound_of_continuousOn hn₂.continuous.continuousOn
  let M : ℝ := max C₂ 0
  have hM0 : 0 ≤ M := le_max_right C₂ 0
  have hM1 : 0 < M + 1 := by linarith
  have hn₂_le : ∀ z : Torus2, |n₂ z| ≤ M := fun z ↦
    (Real.norm_eq_abs _ ▸ hC₂ z (mem_univ z)).trans (le_max_left C₂ 0)
  obtain ⟨CV, hCV⟩ := isCompact_univ.exists_bound_of_continuousOn
    (hv.continuous.norm.pow 2).continuousOn
  let V : ℝ := max CV 0
  have hv_le : ∀ z : Torus2, ‖vField z‖ ^ 2 ≤ V := fun z ↦
    (Real.norm_of_nonneg (sq_nonneg _) ▸ hCV z (mem_univ z)).trans (le_max_left CV 0)
  let r : ℝ := Real.sqrt (|n₀| / (2 * (M + 1)))
  have hr : 0 < r := Real.sqrt_pos.mpr (div_pos (abs_pos.mpr hn₀) (by positivity))
  have hbound : ∀ᶠ δ in 𝓝[≠] (0 : ℝ),
      |2⁻¹ * (∫ z, ‖(n₀ + δ ^ 2 * n₂ z)⁻¹ • vField z‖ ^ 2 * (n₀ + δ ^ 2 * n₂ z) ∂torusMeasure) -
        2⁻¹ * (∫ z, ‖n₀⁻¹ • vField z‖ ^ 2 * n₀ ∂torusMeasure)| ≤
        δ ^ 2 * (2⁻¹ * (2 * Real.pi) ^ 2 * (2 * M * V / n₀ ^ 2)) := by
    filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) hr)] with δ hδ
    have hδ_lt : |δ| < r := by simpa [Real.dist_eq] using hδ
    have hδ_sq : δ ^ 2 ≤ |n₀| / (2 * (M + 1)) := by
      have h1 : |δ| ^ 2 ≤ r ^ 2 := by nlinarith [abs_nonneg δ, hr]
      rwa [sq_abs, Real.sq_sqrt (div_nonneg (abs_nonneg n₀) (by positivity))] at h1
    have hne : ∀ z : Torus2, n₀ + δ ^ 2 * n₂ z ≠ 0 ∧ |n₀| / 2 ≤ |n₀ + δ ^ 2 * n₂ z| := fun z ↦ by
      have hterm : |δ ^ 2 * n₂ z| ≤ |n₀| / 2 := by
        rw [abs_mul, abs_sq]
        calc δ ^ 2 * |n₂ z| ≤ (|n₀| / (2 * (M + 1))) * M :=
              mul_le_mul hδ_sq (hn₂_le z) (abs_nonneg _) (div_nonneg (abs_nonneg _) (by positivity))
          _ ≤ (|n₀| / (2 * (M + 1))) * (M + 1) := by gcongr; linarith
          _ = |n₀| / 2 := by field_simp [hM1.ne']
      have htri := abs_sub_abs_le_abs_sub n₀ (-(δ ^ 2 * n₂ z))
      rw [sub_neg_eq_add, abs_neg] at htri
      exact ⟨abs_pos.mp (by linarith [abs_pos.mpr hn₀]), by linarith⟩
    have hc1 : Continuous (fun z : Torus2 ↦ n₀ + δ ^ 2 * n₂ z) :=
      continuous_const.add (continuous_const.mul hn₂.continuous)
    have hint_g : Integrable (fun z : Torus2 ↦
        ‖(n₀ + δ ^ 2 * n₂ z)⁻¹ • vField z‖ ^ 2 * (n₀ + δ ^ 2 * n₂ z)) torusMeasure :=
      ((((hc1.inv₀ fun z ↦ (hne z).1).smul hv.continuous).norm.pow 2).mul
        hc1).integrable_of_hasCompactSupport (.of_compactSpace _)
    have hint_0 : Integrable (fun z : Torus2 ↦ ‖n₀⁻¹ • vField z‖ ^ 2 * n₀) torusMeasure := by
      rw [show (fun z : Torus2 ↦ ‖n₀⁻¹ • vField z‖ ^ 2 * n₀) =
          fun z ↦ n₀ * ⟪n₀⁻¹ • vField z, n₀⁻¹ • vField z⟫_ℝ from
          funext fun z ↦ by rw [real_inner_self_eq_norm_sq]; ring]
      exact (((hv.const_smul n₀⁻¹).inner_fun (hv.const_smul n₀⁻¹)).const_mul n₀).integrable
    have hdiff_pt : ∀ z : Torus2,
        |‖(n₀ + δ ^ 2 * n₂ z)⁻¹ • vField z‖ ^ 2 * (n₀ + δ ^ 2 * n₂ z) -
          ‖n₀⁻¹ • vField z‖ ^ 2 * n₀| ≤ δ ^ 2 * (2 * M * V / n₀ ^ 2) := fun z ↦ by
      have hz1 := (hne z).1; have hz2 := (hne z).2
      have heq : ‖(n₀ + δ ^ 2 * n₂ z)⁻¹ • vField z‖ ^ 2 * (n₀ + δ ^ 2 * n₂ z) -
          ‖n₀⁻¹ • vField z‖ ^ 2 * n₀ =
          (-(δ ^ 2 * n₂ z) / ((n₀ + δ ^ 2 * n₂ z) * n₀)) * ‖vField z‖ ^ 2 := by
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow,
          sq_abs, sq_abs]; field_simp [hz1, hn₀]; ring
      rw [heq, abs_mul, abs_div, abs_neg, abs_mul, abs_mul, abs_sq,
        abs_of_nonneg (sq_nonneg ‖vField z‖)]
      have hden : n₀ ^ 2 / 2 ≤ |n₀ + δ ^ 2 * n₂ z| * |n₀| := by
        have := mul_le_mul_of_nonneg_right hz2 (abs_nonneg n₀); nlinarith [sq_abs n₀]
      have hdiv : δ ^ 2 * |n₂ z| / (|n₀ + δ ^ 2 * n₂ z| * |n₀|) ≤ δ ^ 2 * M / (n₀ ^ 2 / 2) :=
        div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left (hn₂_le z) (sq_nonneg δ))
          (div_pos (sq_pos_of_ne_zero hn₀) zero_lt_two) hden
      exact (mul_le_mul hdiv (hv_le z) (sq_nonneg _)
        (div_nonneg (mul_nonneg (sq_nonneg _) hM0) (by positivity))).trans_eq (by ring)
    calc |2⁻¹ * (∫ z, ‖(n₀ + δ ^ 2 * n₂ z)⁻¹ • vField z‖ ^ 2 * (n₀ + δ ^ 2 * n₂ z) ∂torusMeasure) -
          2⁻¹ * (∫ z, ‖n₀⁻¹ • vField z‖ ^ 2 * n₀ ∂torusMeasure)|
        = 2⁻¹ * |∫ z, (‖(n₀ + δ ^ 2 * n₂ z)⁻¹ • vField z‖ ^ 2 * (n₀ + δ ^ 2 * n₂ z) -
            ‖n₀⁻¹ • vField z‖ ^ 2 * n₀) ∂torusMeasure| := by
          rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity), ← integral_sub hint_g hint_0]
      _ ≤ 2⁻¹ * ∫ z, |‖(n₀ + δ ^ 2 * n₂ z)⁻¹ • vField z‖ ^ 2 * (n₀ + δ ^ 2 * n₂ z) -
            ‖n₀⁻¹ • vField z‖ ^ 2 * n₀| ∂torusMeasure := by
              gcongr; exact abs_integral_le_integral_abs
      _ ≤ 2⁻¹ * ∫ _ : Torus2, δ ^ 2 * (2 * M * V / n₀ ^ 2) ∂torusMeasure :=
          mul_le_mul_of_nonneg_left
            (integral_mono (hint_g.sub hint_0).abs (integrable_const _) hdiff_pt) (by positivity)
      _ = δ ^ 2 * (2⁻¹ * (2 * Real.pi) ^ 2 * (2 * M * V / n₀ ^ 2)) := by
          rw [integral_torusMeasure_const]; ring
  have ht2 : Tendsto
      (fun δ ↦ 2⁻¹ * ∫ z, ‖(n₀ + δ ^ 2 * n₂ z)⁻¹ • vField z‖ ^ 2 * (n₀ + δ ^ 2 * n₂ z)
        ∂torusMeasure)
      (𝓝[≠] (0 : ℝ)) (𝓝 (2⁻¹ * ∫ z, ‖n₀⁻¹ • vField z‖ ^ 2 * n₀ ∂torusMeasure)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
      (by simpa [Real.norm_eq_abs] using hbound) ?_
    have hlim : Tendsto
        (fun t : ℝ ↦ t ^ 2 * (2⁻¹ * (2 * Real.pi) ^ 2 * (2 * M * V / n₀ ^ 2)))
        (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
      convert (((continuous_pow 2).tendsto (0 : ℝ)).mul_const
        (2⁻¹ * (2 * Real.pi) ^ 2 * (2 * M * V / n₀ ^ 2))).mono_left nhdsWithin_le_nhds
      ring
    exact hlim
  have ht3_ev : (fun δ : ℝ ↦ δ ^ 2 * Λ ^ 2 * 2⁻¹ *
        ∫ z, ‖torusGrad (poissonPotential δ Λ (fun w ↦ n₀ + δ ^ 2 * n₂ w)) z‖ ^ 2 ∂torusMeasure)
      =ᶠ[𝓝[≠] (0 : ℝ)]
      fun δ : ℝ ↦ δ ^ 2 * (Λ ^ 2 * 2⁻¹ *
        ∫ z, ‖Λ⁻¹ • torusGrad (invLaplacian n₂) z‖ ^ 2 ∂torusMeasure) := by
    filter_upwards [self_mem_nhdsWithin] with δ hδ
    have hδ' : δ ≠ 0 := hδ
    rw [show poissonPotential δ Λ (fun w ↦ n₀ + δ ^ 2 * n₂ w) = fun w ↦ Λ⁻¹ * invLaplacian n₂ w
        from funext fun w ↦ by
          rw [poissonPotential_def, invLaplacian_add (isSmoothTorus_const n₀) (hn₂.const_mul _) w,
            invLaplacian_const, zero_add, invLaplacian_const_mul]; field_simp [hδ', hΛ]]
    simp_rw [torusGrad_const_mul]; ring
  have ht3 : Tendsto
      (fun δ ↦ δ ^ 2 * Λ ^ 2 * 2⁻¹ *
        ∫ z, ‖torusGrad (poissonPotential δ Λ (fun w ↦ n₀ + δ ^ 2 * n₂ w)) z‖ ^ 2 ∂torusMeasure)
      (𝓝[≠] (0 : ℝ)) (𝓝 0) :=
    ((((continuous_pow 2).mul continuous_const).tendsto 0).mono_left nhdsWithin_le_nhds
      |>.congr' ht3_ev.symm).trans (by simp)
  simpa [centeredHamiltonian_def, qnvpHamiltonian_def] using (ht1.add ht2).add ht3

/-! ### 2. Slow-Manifold Functional Derivatives and Discrepancy #4a -/

/-- Functional derivative $\delta F \in \mathfrak{s}$ of a functional $F$ restricted to the slow
manifold $\Sigma$ (`manuscript.tex:355-359`), requiring $\delta F$ to be regular and in
$T_\sigma^*\Sigma$ (`IsSlowManifoldCovec`) and to match directional derivatives along every regular
tangent curve $(\delta n_0, \delta\bm{\pi}, \delta\varrho) \in T_\sigma\Sigma$. -/
def HasSlowManifoldFuncDeriv (F : ℝ × (Torus2 → Vec2) × PhaseFn → ℝ)
    (n₀ : ℝ) (vField : Torus2 → Vec2) (ϱ : PhaseFn) (δF : SemidirectAlg) : Prop :=
  IsRegularCovec δF ∧ IsSlowManifoldCovec δF ∧
    ∀ (δn₀ : ℝ) (δv : Torus2 → Vec2) (δϱ : PhaseFn),
      IsSmoothTorusVec δv → (∀ z, torusDiv δv z = 0) → IsSchwartzPhase δϱ →
        HasDerivAt (fun s : ℝ ↦ F (n₀ + s * δn₀, vField + s • δv, ϱ + s • δϱ))
          (sStarPairing (fun _ ↦ δn₀, δv, δϱ) δF) 0

theorem hasSlowManifoldFuncDeriv_def (F : ℝ × (Torus2 → Vec2) × PhaseFn → ℝ)
    (n₀ : ℝ) (vField : Torus2 → Vec2) (ϱ : PhaseFn) (δF : SemidirectAlg) :
    HasSlowManifoldFuncDeriv F n₀ vField ϱ δF =
      (IsRegularCovec δF ∧ IsSlowManifoldCovec δF ∧
        ∀ (δn₀ : ℝ) (δv : Torus2 → Vec2) (δϱ : PhaseFn),
          IsSmoothTorusVec δv → (∀ z, torusDiv δv z = 0) → IsSchwartzPhase δϱ →
            HasDerivAt (fun s : ℝ ↦ F (n₀ + s * δn₀, vField + s • δv, ϱ + s • δϱ))
              (sStarPairing (fun _ ↦ δn₀, δv, δϱ) δF) 0) := by rfl

theorem hasSlowManifoldFuncDeriv_iff (F : ℝ × (Torus2 → Vec2) × PhaseFn → ℝ)
    (n₀ : ℝ) (vField : Torus2 → Vec2) (ϱ : PhaseFn) (δF : SemidirectAlg) :
    HasSlowManifoldFuncDeriv F n₀ vField ϱ δF ↔
      IsRegularCovec δF ∧ IsSlowManifoldCovec δF ∧
        ∀ (δn₀ : ℝ) (δv : Torus2 → Vec2) (δϱ : PhaseFn),
          IsSmoothTorusVec δv → (∀ z, torusDiv δv z = 0) → IsSchwartzPhase δϱ →
            HasDerivAt (fun s : ℝ ↦ F (n₀ + s * δn₀, vField + s • δv, ϱ + s • δϱ))
              (sStarPairing (fun _ ↦ δn₀, δv, δϱ) δF) 0 := by rfl

/-- Functional derivative covector $\delta\mathcal{H}_\Sigma = ((\delta\mathcal{H}_\Sigma /
\delta n_0, \delta\mathcal{H}_\Sigma / \delta\bm{\pi}), \delta\mathcal{H}_\Sigma /
\delta\varrho)$ on $\Sigma$, including the normalizing $(2\pi)^{-2}$ factor on the constant
density component (`manuscript.tex:410`). -/
def qnvpHamiltonianCovec (n₀ : ℝ) (vField : Torus2 → Vec2) (ϱ : PhaseFn) : SemidirectAlg :=
  ((fun _ ↦ ((2 * Real.pi) ^ 2)⁻¹ *
      (2⁻¹ * (∫ z, ∫ ξ, ‖ξ‖ ^ 2 * ϱ z ξ ∂volume ∂torusMeasure) -
        2⁻¹ * ∫ z, ‖n₀⁻¹ • vField z‖ ^ 2 ∂torusMeasure),
    fun z ↦ n₀⁻¹ • vField z),
   fun _ ξ ↦ 2⁻¹ * n₀ * ‖ξ‖ ^ 2)

theorem qnvpHamiltonianCovec_def (n₀ : ℝ) (vField : Torus2 → Vec2) (ϱ : PhaseFn) :
    qnvpHamiltonianCovec n₀ vField ϱ =
      ((fun _ ↦ ((2 * Real.pi) ^ 2)⁻¹ *
          (2⁻¹ * (∫ z, ∫ ξ, ‖ξ‖ ^ 2 * ϱ z ξ ∂volume ∂torusMeasure) -
            2⁻¹ * ∫ z, ‖n₀⁻¹ • vField z‖ ^ 2 ∂torusMeasure),
        fun z ↦ n₀⁻¹ • vField z),
       fun _ ξ ↦ 2⁻¹ * n₀ * ‖ξ‖ ^ 2) := by rfl

/-- Regularity of `qnvpHamiltonianCovec`. -/
theorem isRegularCovec_qnvpHamiltonianCovec (n₀ : ℝ) {vField : Torus2 → Vec2}
    (hv : IsSmoothTorusVec vField) (ϱ : PhaseFn) :
    IsRegularCovec (qnvpHamiltonianCovec n₀ vField ϱ) := by
  rw [isRegularCovec_iff, qnvpHamiltonianCovec_def]
  refine ⟨isSmoothTorus_const _, hv.const_smul n₀⁻¹, ?_⟩
  rw [show (fun (_ : Torus2) (ξ : Vec2) ↦ 2⁻¹ * n₀ * ‖ξ‖ ^ 2) = fun _ ξ ↦ (2⁻¹ * n₀) * ‖ξ‖ ^ 2
    from by ext z ξ; ring]
  exact isPolyGrowthPhase_norm_sq.const_mul (2⁻¹ * n₀)

/-- Slow-manifold covector membership $d\mathcal{H}_\Sigma \in T_\sigma^*\Sigma$ of
`qnvpHamiltonianCovec` when $\bm{\pi}$ is divergence-free. -/
theorem isSlowManifoldCovec_qnvpHamiltonianCovec (n₀ : ℝ) {vField : Torus2 → Vec2}
    (hv_div : ∀ z, torusDiv vField z = 0) (ϱ : PhaseFn) :
    IsSlowManifoldCovec (qnvpHamiltonianCovec n₀ vField ϱ) := by
  rw [isSlowManifoldCovec_iff, qnvpHamiltonianCovec_def]
  exact ⟨fun _ ↦ by simp, fun z ↦ by rw [torusDiv_const_smul, hv_div z, mul_zero]⟩

/-- `qnvpHamiltonianCovec` is the exact slow-manifold functional derivative of `qnvpHamiltonian`. -/
theorem hasSlowManifoldFuncDeriv_qnvpHamiltonian {n₀ : ℝ} (hn₀ : n₀ ≠ 0)
    {vField : Torus2 → Vec2} (hv : IsSmoothTorusVec vField) (hv_div : ∀ z, torusDiv vField z = 0)
    {ϱ : PhaseFn} (hϱ : IsSchwartzPhase ϱ) :
    HasSlowManifoldFuncDeriv (fun σ ↦ qnvpHamiltonian σ.1 σ.2.1 σ.2.2) n₀ vField ϱ
      (qnvpHamiltonianCovec n₀ vField ϱ) := by
  refine ⟨isRegularCovec_qnvpHamiltonianCovec n₀ hv ϱ,
    isSlowManifoldCovec_qnvpHamiltonianCovec n₀ hv_div ϱ, fun δn₀ δv δϱ hδv _ hδϱ ↦ ?_⟩
  have hqϱ := isPolyGrowthPhase_norm_sq.mul_isSchwartzPhase hϱ
  have hqδϱ := isPolyGrowthPhase_norm_sq.mul_isSchwartzPhase hδϱ
  let A₀ := ∫ z, ∫ ξ, ‖ξ‖ ^ 2 * ϱ z ξ ∂volume ∂torusMeasure
  let A₁ := ∫ z, ∫ ξ, ‖ξ‖ ^ 2 * δϱ z ξ ∂volume ∂torusMeasure
  have hkin_eq : ∀ s : ℝ,
      (2⁻¹ * ∫ z, ∫ ξ, ‖ξ‖ ^ 2 * ((n₀ + s * δn₀) * (ϱ + s • δϱ) z ξ) ∂volume ∂torusMeasure) =
        2⁻¹ * (n₀ * A₀ + s * (δn₀ * A₀ + n₀ * A₁) + s ^ 2 * (δn₀ * A₁)) := fun s ↦ by
    have hsplit : ∀ z, (∫ ξ, ‖ξ‖ ^ 2 * ((n₀ + s * δn₀) * (ϱ + s • δϱ) z ξ)) =
        (n₀ + s * δn₀) * (∫ ξ, ‖ξ‖ ^ 2 * ϱ z ξ) +
          ((n₀ + s * δn₀) * s) * (∫ ξ, ‖ξ‖ ^ 2 * δϱ z ξ) := fun z ↦ by
      rw [show (fun ξ ↦ ‖ξ‖ ^ 2 * ((n₀ + s * δn₀) * (ϱ + s • δϱ) z ξ)) =
          fun ξ ↦ (n₀ + s * δn₀) * (‖ξ‖ ^ 2 * ϱ z ξ) +
            ((n₀ + s * δn₀) * s) * (‖ξ‖ ^ 2 * δϱ z ξ) from
          funext fun ξ ↦ by simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring,
        integral_add ((hqϱ.integrable_vel z).const_mul _)
          ((hqδϱ.integrable_vel z).const_mul _),
        integral_const_mul, integral_const_mul]
    simp_rw [hsplit]
    rw [integral_add (hqϱ.isSmoothTorus_integral.const_mul _).integrable
        (hqδϱ.isSmoothTorus_integral.const_mul _).integrable,
      integral_const_mul, integral_const_mul]
    dsimp only [A₀, A₁]; ring
  have hd_kin : HasDerivAt
      (fun s : ℝ ↦ 2⁻¹ * ∫ z, ∫ ξ, ‖ξ‖ ^ 2 * ((n₀ + s * δn₀) * (ϱ + s • δϱ) z ξ)
        ∂volume ∂torusMeasure)
      (2⁻¹ * (δn₀ * A₀ + n₀ * A₁)) 0 := by
    simp_rw [hkin_eq]
    have hs1 : HasDerivAt (fun s : ℝ ↦ s * (δn₀ * A₀ + n₀ * A₁)) (δn₀ * A₀ + n₀ * A₁) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).mul_const (δn₀ * A₀ + n₀ * A₁)
    have hs2 : HasDerivAt (fun s : ℝ ↦ s ^ 2 * (δn₀ * A₁)) 0 0 := by
      simpa using (hasDerivAt_pow 2 (0 : ℝ)).mul_const (δn₀ * A₁)
    convert (((hasDerivAt_const (0 : ℝ) (n₀ * A₀)).add hs1).add hs2).const_mul 2⁻¹ using 1; ring
  let I₀ := ∫ z, ‖vField z‖ ^ 2 ∂torusMeasure
  let I₁ := ∫ z, ⟪vField z, δv z⟫_ℝ ∂torusMeasure
  let I₂ := ∫ z, ‖δv z‖ ^ 2 ∂torusMeasure
  have hi0 : IsSmoothTorus (fun z ↦ ‖vField z‖ ^ 2) :=
    (funext fun z ↦ (real_inner_self_eq_norm_sq (vField z)).symm) ▸ hv.inner_fun hv
  have hi1 := hv.inner_fun hδv
  have hi2 : IsSmoothTorus (fun z ↦ ‖δv z‖ ^ 2) :=
    (funext fun z ↦ (real_inner_self_eq_norm_sq (δv z)).symm) ▸ hδv.inner_fun hδv
  have hcont_den : Continuous (fun s : ℝ ↦ n₀ + s * δn₀) :=
    continuous_const.add (continuous_id.mul continuous_const)
  have hbulk_eq : ∀ᶠ s in 𝓝 (0 : ℝ),
      (2⁻¹ * ∫ z, ‖(n₀ + s * δn₀)⁻¹ • (vField + s • δv) z‖ ^ 2 * (n₀ + s * δn₀) ∂torusMeasure) =
        2⁻¹ * (n₀ + s * δn₀)⁻¹ * (I₀ + 2 * s * I₁ + s ^ 2 * I₂) := by
    filter_upwards [hcont_den.continuousAt.preimage_mem_nhds
      (isOpen_ne.mem_nhds (by simpa using hn₀))] with s hs
    simp_rw [Pi.add_apply, Pi.smul_apply, show ∀ z,
        ‖(n₀ + s * δn₀)⁻¹ • (vField z + s • δv z)‖ ^ 2 * (n₀ + s * δn₀) = (n₀ + s * δn₀)⁻¹ *
          (‖vField z‖ ^ 2 + (2 * s) * ⟪vField z, δv z⟫_ℝ + s ^ 2 * ‖δv z‖ ^ 2) from fun z ↦ by
      rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, norm_add_sq_real, norm_smul,
        Real.norm_eq_abs, mul_pow, sq_abs, inner_smul_right]; field_simp [hs]]
    rw [integral_const_mul, integral_add (hi0.add_fun (hi1.const_mul (2 * s))).integrable
        (hi2.const_mul (s ^ 2)).integrable,
      integral_add hi0.integrable (hi1.const_mul (2 * s)).integrable,
      integral_const_mul, integral_const_mul]; dsimp only [I₀, I₁, I₂]; ring
  have hd_bulk_poly : HasDerivAt
      (fun s : ℝ ↦ 2⁻¹ * (n₀ + s * δn₀)⁻¹ * (I₀ + 2 * s * I₁ + s ^ 2 * I₂))
      (2⁻¹ * ((-δn₀ / n₀ ^ 2) * I₀ + n₀⁻¹ * (2 * I₁))) 0 := by
    have hd_den : HasDerivAt (fun s : ℝ ↦ n₀ + s * δn₀) δn₀ 0 := by
      simpa using (hasDerivAt_const (0 : ℝ) n₀).fun_add ((hasDerivAt_id (0 : ℝ)).mul_const δn₀)
    have hd_inv : HasDerivAt (fun s : ℝ ↦ (n₀ + s * δn₀)⁻¹) (-δn₀ / n₀ ^ 2) 0 := by
      simpa using hd_den.fun_inv (by simpa using hn₀)
    have hd_num : HasDerivAt (fun s : ℝ ↦ I₀ + 2 * s * I₁ + s ^ 2 * I₂) (2 * I₁) 0 := by
      have h1 : HasDerivAt (fun s : ℝ ↦ 2 * s * I₁) (2 * I₁) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).const_mul 2).mul_const I₁
      have h2 : HasDerivAt (fun s : ℝ ↦ s ^ 2 * I₂) 0 0 := by
        simpa using (hasDerivAt_pow 2 (0 : ℝ)).mul_const I₂
      simpa using ((hasDerivAt_const (0 : ℝ) I₀).fun_add h1).fun_add h2
    convert (hd_inv.const_mul 2⁻¹).mul hd_num using 1; simp; ring
  have hcomb := hd_kin.fun_add (hd_bulk_poly.congr_of_eventuallyEq hbulk_eq)
  have hpair : sStarPairing (fun _ ↦ δn₀, δv, δϱ) (qnvpHamiltonianCovec n₀ vField ϱ) =
      2⁻¹ * (δn₀ * A₀ + n₀ * A₁) + 2⁻¹ * ((-δn₀ / n₀ ^ 2) * I₀ + n₀⁻¹ * (2 * I₁)) := by
    rw [sStarPairing_def, qnvpHamiltonianCovec_def]
    have h1 : (∫ z, ((2 * Real.pi) ^ 2)⁻¹ * (2⁻¹ * A₀ - 2⁻¹ * ∫ w, ‖n₀⁻¹ • vField w‖ ^ 2
        ∂torusMeasure) * δn₀ ∂torusMeasure) =
        2⁻¹ * δn₀ * A₀ - 2⁻¹ * δn₀ * ∫ w, ‖n₀⁻¹ • vField w‖ ^ 2 ∂torusMeasure := by
      rw [integral_torusMeasure_const]; field_simp [show (2 * Real.pi) ^ 2 ≠ 0 by positivity]
    have h2 : (∫ z, ⟪n₀⁻¹ • vField z, δv z⟫_ℝ ∂torusMeasure) = n₀⁻¹ * I₁ := by
      rw [show (fun z ↦ ⟪n₀⁻¹ • vField z, δv z⟫_ℝ) = fun z ↦ n₀⁻¹ * ⟪vField z, δv z⟫_ℝ from
        funext fun z ↦ by rw [inner_smul_left, RCLike.conj_to_real], integral_const_mul]
    have h3 : (∫ z, ∫ ξ, (2⁻¹ * n₀ * ‖ξ‖ ^ 2) * δϱ z ξ ∂volume ∂torusMeasure) = 2⁻¹ * n₀ * A₁ := by
      simp_rw [show ∀ z ξ, (2⁻¹ * n₀ * ‖ξ‖ ^ 2) * δϱ z ξ = (2⁻¹ * n₀) * (‖ξ‖ ^ 2 * δϱ z ξ) from
        fun _ _ ↦ by ring, integral_const_mul]; rfl
    have hI₀ : (∫ w, ‖n₀⁻¹ • vField w‖ ^ 2 ∂torusMeasure) = (n₀⁻¹) ^ 2 * I₀ := by
      rw [show (fun w ↦ ‖n₀⁻¹ • vField w‖ ^ 2) = fun w ↦ (n₀⁻¹) ^ 2 * ‖vField w‖ ^ 2 from
        funext fun w ↦ by rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs], integral_const_mul]
    change (∫ z, ((2 * Real.pi) ^ 2)⁻¹ * (2⁻¹ * A₀ - 2⁻¹ * ∫ w, ‖n₀⁻¹ • vField w‖ ^ 2
        ∂torusMeasure) * δn₀ ∂torusMeasure) +
      (∫ z, ⟪n₀⁻¹ • vField z, δv z⟫_ℝ ∂torusMeasure) +
      (∫ z, ∫ ξ, (2⁻¹ * n₀ * ‖ξ‖ ^ 2) * δϱ z ξ ∂volume ∂torusMeasure) = _
    rw [h1, h2, h3, hI₀]; field_simp [hn₀]; ring
  rw [← hpair] at hcomb
  simpa only [qnvpHamiltonian_def] using hcomb

/-- Literal functional-derivative covector from `manuscript.tex:410` omitting the $(2\pi)^{-2}$
factor on $\delta\mathcal{H}_\Sigma / \delta n_0$. -/
def qnvpHamiltonianCovecLiteral (n₀ : ℝ) (vField : Torus2 → Vec2) (ϱ : PhaseFn) :
    SemidirectAlg :=
  ((fun _ ↦ 2⁻¹ * (∫ z, ∫ ξ, ‖ξ‖ ^ 2 * ϱ z ξ ∂volume ∂torusMeasure) -
      2⁻¹ * ∫ z, ‖n₀⁻¹ • vField z‖ ^ 2 ∂torusMeasure,
    fun z ↦ n₀⁻¹ • vField z),
   fun _ ξ ↦ 2⁻¹ * n₀ * ‖ξ‖ ^ 2)

theorem qnvpHamiltonianCovecLiteral_def (n₀ : ℝ) (vField : Torus2 → Vec2) (ϱ : PhaseFn) :
    qnvpHamiltonianCovecLiteral n₀ vField ϱ =
      ((fun _ ↦ 2⁻¹ * (∫ z, ∫ ξ, ‖ξ‖ ^ 2 * ϱ z ξ ∂volume ∂torusMeasure) -
          2⁻¹ * ∫ z, ‖n₀⁻¹ • vField z‖ ^ 2 ∂torusMeasure,
        fun z ↦ n₀⁻¹ • vField z),
       fun _ ξ ↦ 2⁻¹ * n₀ * ‖ξ‖ ^ 2) := by rfl

/-- Counterexample (#4a) on $(n_0, \bm{\pi}, \varrho) = (1, \bm{0}, M_{1,\bm{0},1})$ with
$\delta n_0 = 1$: omitting the $(2\pi)^{-2}$ factor from $\delta\mathcal{H}_\Sigma / \delta n_0$
at `manuscript.tex:410` disagrees with `HasSlowManifoldFuncDeriv` under the pairing
`manuscript.tex:357`. -/
theorem qnvpHamiltonian_dn0_literal_counterexample :
    ¬ HasSlowManifoldFuncDeriv (fun σ ↦ qnvpHamiltonian σ.1 σ.2.1 σ.2.2) 1 0 unitMaxwellian
        (qnvpHamiltonianCovecLiteral 1 0 unitMaxwellian) ∧
      sStarPairing (fun _ ↦ (1 : ℝ), (0 : Torus2 → Vec2), (0 : PhaseFn))
        (qnvpHamiltonianCovecLiteral 1 0 unitMaxwellian) ≠
        sStarPairing (fun _ ↦ (1 : ℝ), (0 : Torus2 → Vec2), (0 : PhaseFn))
          (qnvpHamiltonianCovec 1 0 unitMaxwellian) := by
  have hmax : IsSchwartzPhase unitMaxwellian := isSchwartzPhase_unitMaxwellian
  have hpos_vel : 0 < ∫ ξ : Vec2, ‖ξ‖ ^ 2 * unitMaxwellian 0 ξ := by
    have hint := (isPolyGrowthPhase_norm_sq.mul_isSchwartzPhase hmax).integrable_vel 0
    have hcont := (continuous_norm.pow 2).mul (hmax.isSmoothPhase.smooth_vel 0).continuous
    have hnn : 0 ≤ fun ξ : Vec2 ↦ ‖ξ‖ ^ 2 * unitMaxwellian 0 ξ := fun ξ ↦
      mul_nonneg (sq_nonneg _) (unitMaxwellian_pos 0 ξ).le
    have hne : (fun ξ : Vec2 ↦ ‖ξ‖ ^ 2 * unitMaxwellian 0 ξ) ≠ 0 := fun h0 ↦ by
      have hv := congr_fun h0 (vec2Mk 1 0)
      have hnorm : ‖vec2Mk 1 0‖ ^ 2 = 1 := by rw [norm_sq_vec2_eq]; simp
      simp only [Pi.zero_apply] at hv; rw [hnorm, one_mul] at hv
      linarith [unitMaxwellian_pos 0 (vec2Mk 1 0)]
    rcases lt_or_eq_of_le (integral_nonneg hnn) with hgt | heq
    · exact hgt
    · exact absurd ((hcont.ae_eq_iff_eq volume continuous_const).mp
        ((integral_eq_zero_iff_of_nonneg hnn hint).mp heq.symm)) hne
  have hI_pos : 0 < ∫ z, ∫ ξ, ‖ξ‖ ^ 2 * unitMaxwellian z ξ ∂volume ∂torusMeasure := by
    rw [show (fun z : Torus2 ↦ ∫ ξ, ‖ξ‖ ^ 2 * unitMaxwellian z ξ) =
        fun _ ↦ ∫ ξ, ‖ξ‖ ^ 2 * unitMaxwellian 0 ξ from
        funext fun z ↦ by congr 1; ext ξ; simp [unitMaxwellian_def, localMaxwellian_apply],
      integral_torusMeasure_const]; positivity
  have hderiv := (hasSlowManifoldFuncDeriv_qnvpHamiltonian one_ne_zero
    (isSmoothTorusVec_const 0) (fun _ ↦ by simp) hmax).2.2
    1 0 0 (isSmoothTorusVec_const 0) (fun _ ↦ by simp) isSchwartzPhase_zero
  have hpair_lit : sStarPairing (fun _ ↦ (1 : ℝ), (0 : Torus2 → Vec2), (0 : PhaseFn))
      (qnvpHamiltonianCovecLiteral 1 0 unitMaxwellian) =
      (2 * Real.pi) ^ 2 *
        (2⁻¹ * ∫ z, ∫ ξ, ‖ξ‖ ^ 2 * unitMaxwellian z ξ ∂volume ∂torusMeasure) := by
    simp [sStarPairing_def, qnvpHamiltonianCovecLiteral_def]
  have hpair_true : sStarPairing (fun _ ↦ (1 : ℝ), (0 : Torus2 → Vec2), (0 : PhaseFn))
      (qnvpHamiltonianCovec 1 0 unitMaxwellian) =
      2⁻¹ * ∫ z, ∫ ξ, ‖ξ‖ ^ 2 * unitMaxwellian z ξ ∂volume ∂torusMeasure := by
    simp only [sStarPairing_def, qnvpHamiltonianCovec_def, Pi.zero_apply, smul_zero,
      norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, integral_zero,
      mul_zero, sub_zero, mul_one, integral_torusMeasure_const, inner_zero_right, add_zero]
    field_simp [show (2 * Real.pi) ^ 2 ≠ 0 by positivity]
  have hne_pair : sStarPairing (fun _ ↦ (1 : ℝ), (0 : Torus2 → Vec2), (0 : PhaseFn))
      (qnvpHamiltonianCovecLiteral 1 0 unitMaxwellian) ≠
      sStarPairing (fun _ ↦ (1 : ℝ), (0 : Torus2 → Vec2), (0 : PhaseFn))
        (qnvpHamiltonianCovec 1 0 unitMaxwellian) := by
    rw [hpair_lit, hpair_true]; intro heq
    have hpi_gt : 1 < (2 * Real.pi) ^ 2 := by nlinarith [Real.two_le_pi]
    have hpos : 0 < 2⁻¹ * ∫ z, ∫ ξ, ‖ξ‖ ^ 2 * unitMaxwellian z ξ ∂volume ∂torusMeasure := by
      positivity
    nlinarith
  exact ⟨fun hlit ↦ hne_pair ((hlit.2.2 1 0 0 (isSmoothTorusVec_const 0) (fun _ ↦ by simp)
    isSchwartzPhase_zero).unique hderiv), hne_pair⟩

/-! ### 3. Planar Vector/Tensor Identities and Discrepancies #4b and #4c -/

/-- Evaluation of `cosCoord i` on lifted planar coordinates `toTorus2 q`. -/
theorem cosCoord_toTorus2 (i : Fin 2) (q : Vec2) :
    cosCoord i (toTorus2 q) = Real.cos (q i) := by
  have hpi : (2 * (Real.pi : ℂ)) ≠ 0 := by exact_mod_cast mul_ne_zero two_ne_zero Real.pi_ne_zero
  rw [cosCoord_def, toTorus2_apply, fourier_coe_apply,
    show 2 * ↑Real.pi * Complex.I * ↑(1 : ℤ) * ↑(q i / (2 * Real.pi)) / ↑(1 : ℝ) =
      (q i : ℂ) * Complex.I by push_cast; field_simp [hpi],
    Complex.exp_mul_I]
  simp [Complex.cos_ofReal_re]

/-- Smoothness of `cosCoord i` on $\mathbb{T}^2$. -/
theorem isSmoothTorus_cosCoord (i : Fin 2) : IsSmoothTorus (cosCoord i) := by
  rw [isSmoothTorus_iff, show torusLift (cosCoord i) = fun q : Vec2 ↦ Real.cos (q i) from
    funext fun q ↦ by rw [torusLift_apply]; exact cosCoord_toTorus2 i q]
  exact Real.contDiff_cos.comp (EuclideanSpace.proj i : Vec2 →L[ℝ] ℝ).contDiff

/-- Coordinate partial derivatives of `cosCoord i`. -/
theorem torusPartial_cosCoord (i j : Fin 2) (q : Vec2) :
    torusPartial j (cosCoord i) (toTorus2 q) = if j = i then -Real.sin (q i) else 0 := by
  have hcurve : (fun t : ℝ ↦ cosCoord i (toTorus2 q + toTorus2 (t • EuclideanSpace.single j 1))) =
      fun t : ℝ ↦ Real.cos (q i + t * (if j = i then 1 else 0)) := funext fun t ↦ by
    rw [← toTorus2_add, cosCoord_toTorus2]; congr 1; fin_cases i <;> fin_cases j <;> simp
  have h1 : HasDerivAt (fun t : ℝ ↦ q i + t * (if j = i then (1 : ℝ) else 0))
      (if j = i then (1 : ℝ) else 0) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (if j = i then (1 : ℝ) else 0)).const_add (q i)
  rw [torusPartial_def, hcurve, h1.cos.deriv]; by_cases hji : j = i <;> simp [hji]

/-- Eigenfunction identity $\Delta \cos(q_i) = -\cos(q_i)$ for `cosCoord i`. -/
theorem torusLaplacian_cosCoord (i : Fin 2) (z : Torus2) :
    torusLaplacian (cosCoord i) z = -cosCoord i z := by
  obtain ⟨q, rfl⟩ := toTorus2_surjective z
  have h01 : ∀ j : Fin 2, j ≠ i → torusPartial j (cosCoord i) = 0 := fun j hji ↦ funext fun w ↦ by
    obtain ⟨p, rfl⟩ := toTorus2_surjective w; simp [torusPartial_cosCoord, hji]
  have hsin : torusPartial i (torusPartial i (cosCoord i)) (toTorus2 q) = -Real.cos (q i) := by
    rw [torusPartial_def, show (fun t : ℝ ↦ torusPartial i (cosCoord i)
        (toTorus2 q + toTorus2 (t • EuclideanSpace.single i 1))) = fun t : ℝ ↦ -Real.sin (q i + t)
      from funext fun t ↦ by rw [← toTorus2_add, torusPartial_cosCoord]; simp]
    simpa using ((hasDerivAt_id (0 : ℝ)).const_add (q i)).sin.fun_neg.deriv
  rw [torusLaplacian_def, cosCoord_toTorus2]
  fin_cases i
  · rw [h01 1 (by decide), torusPartial_zero, Pi.zero_apply, add_zero]; exact hsin
  · rw [h01 0 (by decide), torusPartial_zero, Pi.zero_apply, zero_add]; exact hsin

/-- Smoothness of the shear-swapped vector field $\bm{q} \mapsto (\cos q_1, \cos q_0)$. -/
theorem isSmoothTorusVec_cosSwap :
    IsSmoothTorusVec (fun z : Torus2 ↦ vec2Mk (cosCoord 1 z) (cosCoord 0 z)) :=
  (isSmoothTorusVec_iff _).mpr fun i ↦ by
    fin_cases i <;> [simpa using isSmoothTorus_cosCoord 1; simpa using isSmoothTorus_cosCoord 0]

/-- Divergence-free property of $\bm{q} \mapsto (\cos q_1, \cos q_0)$. -/
theorem torusDiv_cosSwap (z : Torus2) :
    torusDiv (fun z : Torus2 ↦ vec2Mk (cosCoord 1 z) (cosCoord 0 z)) z = 0 := by
  obtain ⟨q, rfl⟩ := toTorus2_surjective z
  rw [torusDiv_def, show (fun w ↦ (vec2Mk (cosCoord 1 w) (cosCoord 0 w)) 0) = cosCoord 1 from
      funext fun w ↦ by simp,
    show (fun w ↦ (vec2Mk (cosCoord 1 w) (cosCoord 0 w)) 1) = cosCoord 0 from
      funext fun w ↦ by simp,
    torusPartial_cosCoord, torusPartial_cosCoord]; simp

/-- Sharp repaired divergence-free momentum-flux identity (`manuscript.tex:420`): for constant
$n_0 \neq 0$ and smooth divergence-free $\bm{\pi}$,
$\partial_{\bm{q}}\cdot(n_0^{-1}\bm{\pi}\bm{\pi}) = \frac{1}{2} n_0^{-1}
\partial_{\bm{q}}|\bm{\pi}|^2 + \Omega\,\mathbb{J}\bm{\pi}$. -/
theorem torusTensorDiv_dyad_divFree {n₀ : ℝ} (hn₀ : n₀ ≠ 0) {vField : Torus2 → Vec2}
    (hv : IsSmoothTorusVec vField) (hv_div : ∀ w, torusDiv vField w = 0) (z : Torus2) :
    torusTensorDiv (fun w ↦ n₀⁻¹ • dyad (vField w) (vField w)) z =
      (2⁻¹ * n₀⁻¹) • torusGrad (fun w ↦ ‖vField w‖ ^ 2) z +
        fluidVorticity (fun _ ↦ n₀) vField z • rotJ (vField z) := by
  have h := torusTensorDiv_divFree_dyad_eq hn₀ hv hv_div z
  rwa [mul_inv_rev, mul_comm n₀⁻¹ 2⁻¹] at h

/-- Counterexample (#4b) on $\bm{\pi}(\bm{q}) = (\cos q_1, \cos q_0)$ and $n_0 = 1$: the literal
identity at `manuscript.tex:420` without the $\frac{1}{2}$ factor fails. -/
theorem momentum_advection_identity_literal_counterexample :
    let vField : Torus2 → Vec2 := fun z ↦ vec2Mk (cosCoord 1 z) (cosCoord 0 z)
    IsSmoothTorusVec vField ∧ (∀ z, torusDiv vField z = 0) ∧
      ∃ z : Torus2,
        torusTensorDiv (fun w ↦ (1 : ℝ)⁻¹ • dyad (vField w) (vField w)) z ≠
          (1 : ℝ)⁻¹ • torusGrad (fun w ↦ ‖vField w‖ ^ 2) z +
            fluidVorticity (fun _ ↦ (1 : ℝ)) vField z • rotJ (vField z) := by
  intro vField
  let z₀ := toTorus2 (vec2Mk (Real.pi / 4) 0)
  refine ⟨isSmoothTorusVec_cosSwap, torusDiv_cosSwap, z₀, ?_⟩
  rw [torusTensorDiv_dyad_divFree one_ne_zero isSmoothTorusVec_cosSwap torusDiv_cosSwap z₀]
  intro heq
  have hsub : ((2⁻¹ * (1 : ℝ)⁻¹) - (1 : ℝ)⁻¹) • torusGrad (fun w ↦ ‖vField w‖ ^ 2) z₀ = 0 := by
    rw [sub_smul, sub_eq_zero]
    have h2 : (2⁻¹ * (1 : ℝ)⁻¹) • torusGrad (fun w ↦ ‖vField w‖ ^ 2) z₀ +
          fluidVorticity (fun _ ↦ (1 : ℝ)) vField z₀ • rotJ (vField z₀) =
        (1 : ℝ)⁻¹ • torusGrad (fun w ↦ ‖vField w‖ ^ 2) z₀ +
          fluidVorticity (fun _ ↦ (1 : ℝ)) vField z₀ • rotJ (vField z₀) := heq
    exact add_right_cancel h2
  have h0 := congrArg (fun v : Vec2 ↦ v 0) ((smul_eq_zero.mp hsub).resolve_left (by norm_num))
  have hnorm_eq : (fun w ↦ ‖vField w‖ ^ 2) =
      fun w ↦ cosCoord 1 w * cosCoord 1 w + cosCoord 0 w * cosCoord 0 w := by
    ext w; rw [norm_sq_vec2_eq]; simp [vField]; ring
  rw [torusGrad_apply, hnorm_eq,
    torusPartial_add ((isSmoothTorus_cosCoord 1).mul_fun (isSmoothTorus_cosCoord 1))
      ((isSmoothTorus_cosCoord 0).mul_fun (isSmoothTorus_cosCoord 0)),
    torusPartial_mul (isSmoothTorus_cosCoord 1) (isSmoothTorus_cosCoord 1),
    torusPartial_mul (isSmoothTorus_cosCoord 0) (isSmoothTorus_cosCoord 0)] at h0
  simp only [z₀, torusPartial_cosCoord, cosCoord_toTorus2, vec2Mk_zero_apply, vec2Mk_one_apply,
    Fin.zero_ne_one, ↓reduceIte, PiLp.zero_apply] at h0
  have hpi4 : -(Real.pi / 2) < Real.pi / 4 ∧ Real.pi / 4 < Real.pi / 2 :=
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hcos_pos : 0 < Real.cos (Real.pi / 4) := Real.cos_pos_of_mem_Ioo hpi4
  have hsin_pos : 0 < Real.sin (Real.pi / 4) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
  nlinarith

/-- Sharp repaired gradient-vorticity identity (`manuscript.tex:427`): for $n_0 \neq 0$ and
smooth $\bm{\pi}$, $(\partial_{\bm{q}}(n_0^{-1}\bm{\pi})) \cdot \bm{\xi} =
\bm{\xi} \cdot \partial_{\bm{q}}(n_0^{-1}\bm{\pi}) - \Omega\,\mathbb{J}\bm{\xi}$ where
$\Omega = -\partial_{\bm{q}}\cdot(\mathbb{J} n_0^{-1}\bm{\pi})$. -/
theorem grad_inner_eq_vecAdvect_sub_vorticity {n₀ : ℝ} (_hn₀ : n₀ ≠ 0)
    {vField : Torus2 → Vec2} (hv : IsSmoothTorusVec vField) (ξ : Vec2) (z : Torus2) :
    torusGrad (fun w ↦ ⟪ξ, n₀⁻¹ • vField w⟫_ℝ) z =
      vecAdvect (fun _ ↦ ξ) (fun w ↦ n₀⁻¹ • vField w) z -
        fluidVorticity (fun _ ↦ n₀) vField z • rotJ ξ := by
  rw [grad_dot_vec_eq_advect_sub_vorticity_rotJ (hv.const_smul n₀⁻¹) ξ z, fluidVorticity_def]

/-- Counterexample (#4c): for every $n_0 \neq 0$ with $n_0 \neq 1$, on
$\bm{\pi}(\bm{q}) = (\cos q_1, \cos q_0)$, the literal identity at `manuscript.tex:427`
$(\partial_{\bm{q}}\bm{\pi}) \cdot \bm{\xi} = \bm{\xi} \cdot \partial_{\bm{q}}\bm{\pi} -
\Omega\,\mathbb{J}\bm{\xi}$ with $\Omega = -\partial_{\bm{q}}\cdot(\mathbb{J} n_0^{-1}\bm{\pi})$
fails. -/
theorem kinetic_vorticity_identity_literal_counterexample {n₀ : ℝ} (_hn₀ : n₀ ≠ 0)
    (hn₀_ne1 : n₀ ≠ 1) :
    let vField : Torus2 → Vec2 := fun z ↦ vec2Mk (cosCoord 1 z) (cosCoord 0 z)
    IsSmoothTorusVec vField ∧ (∀ z, torusDiv vField z = 0) ∧
      ∃ (z : Torus2) (ξ : Vec2),
        torusGrad (fun w ↦ ⟪ξ, vField w⟫_ℝ) z ≠
          vecAdvect (fun _ ↦ ξ) vField z -
            fluidVorticity (fun _ ↦ n₀) vField z • rotJ ξ := by
  intro vField
  let z₀ := toTorus2 (vec2Mk (Real.pi / 2) 0)
  refine ⟨isSmoothTorusVec_cosSwap, torusDiv_cosSwap, z₀, vec2Mk 1 0, ?_⟩
  rw [grad_dot_vec_eq_advect_sub_vorticity_rotJ isSmoothTorusVec_cosSwap (vec2Mk 1 0) z₀]
  have htv_eq : torusVorticity vField z₀ = -1 := by
    rw [torusVorticity_eq_curl]; simp [vField, z₀, torusPartial_cosCoord, Real.sin_pi_div_two]
  have hfl_eq : fluidVorticity (fun _ ↦ n₀) vField z₀ = -n₀⁻¹ := by
    rw [fluidVorticity_def, torusVorticity_eq_curl,
      show (fun w ↦ (n₀⁻¹ • vField w) 1) = fun w ↦ n₀⁻¹ * cosCoord 0 w from
        funext fun w ↦ by simp [vField],
      show (fun w ↦ (n₀⁻¹ • vField w) 0) = fun w ↦ n₀⁻¹ * cosCoord 1 w from
        funext fun w ↦ by simp [vField],
      torusPartial_const_mul, torusPartial_const_mul]
    simp [z₀, torusPartial_cosCoord, Real.sin_pi_div_two]
  intro heq
  have h1 := congrArg (fun v : Vec2 ↦ v 1) heq
  simp only [PiLp.sub_apply, PiLp.smul_apply, rotJ_apply_one, vec2Mk_zero_apply, smul_eq_mul,
    mul_one, hfl_eq] at h1
  change (vecAdvect (fun _ ↦ vec2Mk 1 0) vField z₀) 1 - torusVorticity vField z₀ = _ at h1
  rw [htv_eq] at h1
  exact hn₀_ne1 (by simpa using congrArg Inv.inv (show n₀⁻¹ = 1 by linarith))

end Papers.arxiv_2506_21415
