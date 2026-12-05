module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ben Andrews, Sophie Chen, "Modulus of
   continuity for solutions of non-local heat equations", arXiv:2507.19023 (v5),
   https://arxiv.org/abs/2507.19023. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_19023.Defs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.Order.Compact
import Papers.arxiv_2507_19023.RnModulus
import TauCeti.Analysis.Calculus.DerivativeTest
import TauCeti.Analysis.InnerProductSpace.NormPow

/-!
# Nonlinear Nonlocal Modulus of Continuity on $\mathbb{R}^{n+1}$

Formalizes the nonlinear nonlocal modulus-of-continuity section of Andrews and
Chen, *Modulus of continuity for solutions of non-local heat equations* (`arXiv:2507.19023v5`)
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2507_19023.lipschitz_on_Ici_of_hasDerivWithinAt_bound`: mean-value Lipschitz
  bound on `[0, ∞)` from a uniform bound on the derivative within `[0, ∞)`.
* `Papers.arxiv_2507_19023.nonlocal_nonlinear_modulus_of_continuity_Rn`: modulus-of-continuity
  preservation for solutions of
  $u_t(x, t) = L u(x, t) + q(|D u(x, t)|)$ on $\mathbb{R}^{n+1} \times [0, \infty)$ under a
  regularisation barrier $\Psi \ge 1$ with $L \Psi \le K$ and $|D \Psi| \le K_\nabla \Psi$.

## Source correspondence

* `main.tex` (`\label{sec_non_linear_non_local_heat_eqn}`,
  lines 2833–2944):
  * `\label{eqn_nonlin_fractionalheat_Rn}`, `\label{thm_mod_cont_nonlin}` —
    `nonlocal_nonlinear_modulus_of_continuity_Rn`.
-/

public section

noncomputable section

namespace Papers.arxiv_2507_19023

open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace

section NonlinearModulus

/-- Mean-value Lipschitz bound on `[0, ∞)` from a uniform bound on the derivative within
`[0, ∞)`. -/
theorem lipschitz_on_Ici_of_hasDerivWithinAt_bound {q : ℝ → ℝ} {c : ℝ}
    (hq_deriv : ∀ p ≥ 0, ∃ q', HasDerivWithinAt q q' (Ici 0) p ∧ |q'| ≤ c)
    {p₁ p₂ : ℝ} (hp₁ : 0 ≤ p₁) (hp₂ : 0 ≤ p₂) :
    |q p₂ - q p₁| ≤ c * |p₂ - p₁| := by
  have hlt : ∀ a b : ℝ, 0 ≤ a → a < b → |q b - q a| ≤ c * (b - a) := fun a b ha hab ↦ by
    let f' : ℝ → ℝ := fun p ↦ if hp : 0 ≤ p then (hq_deriv p hp).choose else 0
    have hcont : ContinuousOn q (Icc a b) := fun p hp ↦
      (hq_deriv p (ha.trans hp.1)).choose_spec.1.continuousWithinAt.mono fun x hx ↦ ha.trans hx.1
    have hdiff : ∀ p ∈ Ioo a b, HasDerivAt q (f' p) p := fun p hp ↦ by
      have hp0 : 0 < p := lt_of_le_of_lt ha hp.1
      dsimp only [f']
      split_ifs with h
      · exact (hq_deriv p h).choose_spec.1.hasDerivAt (Ici_mem_nhds hp0)
      · exact (h hp0.le).elim
    obtain ⟨ξ, hξ_mem, hξ_eq⟩ := exists_hasDerivAt_eq_slope q f' hab hcont hdiff
    have hξ0 : 0 ≤ ξ := (lt_of_le_of_lt ha hξ_mem.1).le
    have hbd : |f' ξ| ≤ c := by
      dsimp only [f']
      split_ifs
      exact (hq_deriv ξ hξ0).choose_spec.2
    have hba : 0 < b - a := sub_pos.mpr hab
    calc |q b - q a| = |f' ξ * (b - a)| := by
          rw [hξ_eq, div_mul_cancel₀ _ hba.ne']
      _ = |f' ξ| * (b - a) := by rw [abs_mul, abs_of_pos hba]
      _ ≤ c * (b - a) := mul_le_mul_of_nonneg_right hbd hba.le
  rcases lt_trichotomy p₁ p₂ with h | rfl | h
  · rw [abs_of_pos (sub_pos.mpr h)]; exact hlt p₁ p₂ hp₁ h
  · simp
  · rw [abs_sub_comm (q p₂), abs_sub_comm p₂, abs_of_pos (sub_pos.mpr h)]
    exact hlt p₂ p₁ hp₂ h

private lemma fderiv_sub_eq_of_max_barrier {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {u Ψ : E → ℝ} (hu : Differentiable ℝ u) (hΨ : Differentiable ℝ Ψ)
    {φ : ℝ → ℝ} {x₀ y₀ : E} (hxy : x₀ ≠ y₀) {d E_val : ℝ}
    (hφ : HasDerivAt φ d (‖y₀ - x₀‖ / 2))
    (hmax : ∀ x y : E,
      u y - u x - 2 * φ (‖y - x‖ / 2) - E_val * (Ψ x + Ψ y) ≤
      u y₀ - u x₀ - 2 * φ (‖y₀ - x₀‖ / 2) - E_val * (Ψ x₀ + Ψ y₀)) :
    fderiv ℝ u y₀ - fderiv ℝ u x₀ = E_val • (fderiv ℝ Ψ y₀ + fderiv ℝ Ψ x₀) := by
  have hne : y₀ - x₀ ≠ 0 := sub_ne_zero.mpr hxy.symm
  let e₁ : E := ‖y₀ - x₀‖⁻¹ • (y₀ - x₀)
  have hφ_y : HasFDerivAt (fun y : E ↦ 2 * φ (‖y - x₀‖ / 2)) (d • innerSL ℝ e₁) y₀ := by
    have hn := ((TauCeti.hasFDerivAt_norm_of_ne hne).comp y₀
      ((hasFDerivAt_id y₀).sub_const x₀)).const_mul (1 / 2 : ℝ)
    refine ((hφ.comp_hasFDerivAt y₀ (hn.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y ↦ by dsimp; ring))).const_mul 2).congr_fderiv ?_
    ext v
    simp only [smul_apply, smul_eq_mul, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.id_apply, innerSL_apply_apply, e₁, real_inner_smul_left, inner_sub_left]
    ring
  have hφ_x : HasFDerivAt (fun x : E ↦ 2 * φ (‖y₀ - x‖ / 2)) (-(d • innerSL ℝ e₁)) x₀ := by
    have hn := ((TauCeti.hasFDerivAt_norm_of_ne hne).comp x₀
      ((hasFDerivAt_const y₀ x₀).sub (hasFDerivAt_id x₀))).const_mul (1 / 2 : ℝ)
    refine ((hφ.comp_hasFDerivAt x₀ (hn.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun x ↦ by dsimp; ring))).const_mul 2).congr_fderiv ?_
    ext v
    simp only [neg_apply, smul_apply, smul_eq_mul, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.id_apply, zero_sub, innerSL_apply_apply, e₁, real_inner_smul_left,
      inner_sub_left, inner_neg_right]
    ring
  have hgy_max : IsLocalMax
      (fun y : E ↦ u y - u x₀ - 2 * φ (‖y - x₀‖ / 2) - E_val * (Ψ x₀ + Ψ y)) y₀ :=
    Filter.Eventually.of_forall fun y ↦ hmax x₀ y
  have hgy_fd : HasFDerivAt
      (fun y : E ↦ u y - u x₀ - 2 * φ (‖y - x₀‖ / 2) - E_val * (Ψ x₀ + Ψ y))
      (fderiv ℝ u y₀ - d • innerSL ℝ e₁ - E_val • fderiv ℝ Ψ y₀) y₀ := by
    have h1 := (((hu.differentiableAt (x := y₀)).hasFDerivAt.sub_const (u x₀)).sub hφ_y).sub
      (((hΨ.differentiableAt (x := y₀)).hasFDerivAt.const_add (Ψ x₀)).const_mul E_val)
    exact h1.congr_fderiv (by ext v; simp only [sub_apply, smul_apply, smul_eq_mul])
  have hgy_zero : fderiv ℝ u y₀ - d • innerSL ℝ e₁ - E_val • fderiv ℝ Ψ y₀ = 0 := by
    have h0 := hgy_max.fderiv_eq_zero; rwa [hgy_fd.fderiv] at h0
  have hgx_max : IsLocalMax
      (fun x : E ↦ u y₀ - u x - 2 * φ (‖y₀ - x‖ / 2) - E_val * (Ψ x + Ψ y₀)) x₀ :=
    Filter.Eventually.of_forall fun x ↦ hmax x y₀
  have hgx_fd : HasFDerivAt
      (fun x : E ↦ u y₀ - u x - 2 * φ (‖y₀ - x‖ / 2) - E_val * (Ψ x + Ψ y₀))
      (-(fderiv ℝ u x₀) + d • innerSL ℝ e₁ - E_val • fderiv ℝ Ψ x₀) x₀ := by
    have h1 := (((hu.differentiableAt (x := x₀)).hasFDerivAt.const_sub (u y₀)).sub hφ_x).sub
      (((hΨ.differentiableAt (x := x₀)).hasFDerivAt.add_const (Ψ y₀)).const_mul E_val)
    exact h1.congr_fderiv
      (by ext v; simp only [neg_apply, add_apply, sub_apply, smul_apply, smul_eq_mul]; ring)
  have hgx_zero : -(fderiv ℝ u x₀) + d • innerSL ℝ e₁ - E_val • fderiv ℝ Ψ x₀ = 0 := by
    have h0 := hgx_max.fderiv_eq_zero; rwa [hgx_fd.fderiv] at h0
  ext v
  have hy_v := congrArg (fun L : E →L[ℝ] ℝ ↦ L v) hgy_zero
  have hx_v := congrArg (fun L : E →L[ℝ] ℝ ↦ L v) hgx_zero
  simp only [zero_apply, sub_apply, add_apply, neg_apply, smul_apply,
    smul_eq_mul] at hy_v hx_v ⊢
  linarith

/-- Nonlinear nonlocal modulus of continuity for solutions of
$u_t(x, t) = L u(x, t) + q(|D u(x, t)|)$ on $\mathbb{R}^{n+1} \times [0, \infty)$ under a
regularisation barrier `Ψ` with bounded nonlocal operator and logarithmic gradient. -/
theorem nonlocal_nonlinear_modulus_of_continuity_Rn {n : ℕ}
    {ρ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hρ : IsRadialNonnegAntitoneKernel ρ)
    (hρ_int : Integrable ρ)
    {q : ℝ → ℝ} {c : ℝ} (hc : 0 < c)
    (hq_deriv : ∀ p ≥ 0, ∃ q', HasDerivWithinAt q q' (Ici 0) p ∧ |q'| ≤ c)
    {u : EuclideanSpace ℝ (Fin (n + 1)) → ℝ → ℝ}
    (hu_cont : ContinuousOn (Function.uncurry u) (Set.univ ×ˢ Ici 0))
    (hu_bdd : ∀ x t, 0 ≤ t → |u x t| ≤ 1)
    (hu_diff : ∀ t > 0, Differentiable ℝ (fun x ↦ u x t))
    (hu_pde : ∀ x, ∀ t > 0,
      HasDerivAt (u x)
        (nonlocalOp Set.univ ρ (fun z ↦ u z t) x +
          q ‖fderiv ℝ (fun z ↦ u z t) x‖) t)
    {φ : ℝ → ℝ → ℝ}
    (hφ_cont : ContinuousOn (Function.uncurry φ) (Ici 0 ×ˢ Ici 0))
    (hφ_zero : ∀ t ≥ 0, φ 0 t = 0)
    (hφ_deriv : ∀ t ≥ 0, ∀ r > 0, ∃ d > 0, HasDerivAt (fun ξ ↦ φ ξ t) d r)
    (hφ_int : ∀ r > 0, ∀ t > 0,
      Integrable (fun w ↦ reducedKernel ρ w *
        (oddExtension (fun ξ ↦ φ ξ t) (r + w) - oddExtension (fun ξ ↦ φ ξ t) r)))
    (hφ_init : IsModulusOfContinuity (fun r ↦ φ r 0) Set.univ (fun x ↦ u x 0))
    (hφ_pde : ∀ r > 0, ∀ t > 0, ∃ φ_t, HasDerivAt (fun s ↦ φ r s) φ_t t ∧
      nonlocalOp Set.univ (reducedKernel ρ) (fun w ↦ oddExtension (fun ξ ↦ φ ξ t) w) r ≤ φ_t)
    {Ψ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} {K K_grad : ℝ}
    (hΨ_diff : Differentiable ℝ Ψ)
    (hΨ_one : ∀ x, 1 ≤ Ψ x)
    (hΨ_lim : Tendsto Ψ (cocompact (EuclideanSpace ℝ (Fin (n + 1)))) atTop)
    (hΨ_int : ∀ x, Integrable (fun z ↦ ρ (z - x) * (Ψ z - Ψ x)))
    (hK_nonneg : 0 ≤ K)
    (hK_bound : ∀ x, nonlocalOp Set.univ ρ Ψ x ≤ K)
    (hK_grad_nonneg : 0 ≤ K_grad)
    (hK_grad_bound : ∀ x, ‖fderiv ℝ Ψ x‖ ≤ K_grad * Ψ x) :
    ∀ t ≥ 0, IsModulusOfContinuity (fun r ↦ φ r t) Set.univ (fun x ↦ u x t) := by
  let E := EuclideanSpace ℝ (Fin (n + 1))
  have hΨ_cont : Continuous Ψ := hΨ_diff.continuous
  have hφ_mono : ∀ t ≥ 0, StrictMonoOn (fun r ↦ φ r t) (Ici 0) := fun t ht ↦ by
    have hcφ : ContinuousOn (fun r ↦ φ r t) (Ici 0) :=
      hφ_cont.comp (continuous_id.prodMk continuous_const).continuousOn fun _ hr ↦ ⟨hr, ht⟩
    let f' : ℝ → ℝ := fun r ↦ if hr : 0 < r then (hφ_deriv t ht r hr).choose else 1
    refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Ici 0) hcφ (f' := f')
      (fun r hr ↦ ?_) fun r hr ↦ ?_
    · rw [interior_Ici] at hr ⊢
      dsimp only [f']
      split_ifs with h
      · exact (hφ_deriv t ht r h).choose_spec.2.hasDerivWithinAt
      · exact (h hr).elim
    · rw [interior_Ici] at hr
      dsimp only [f']
      split_ifs with h
      · exact (hφ_deriv t ht r h).choose_spec.1
      · exact (h hr).elim
  have hφ_nonneg : ∀ t ≥ 0, ∀ r ≥ 0, 0 ≤ φ r t := fun t ht r hr ↦ by
    rcases eq_or_lt_of_le hr with rfl | hpos
    · exact (hφ_zero t ht).ge
    · rw [← hφ_zero t ht]; exact (hφ_mono t ht self_mem_Ici hr hpos).le
  have hmain_ineq : ∀ T ≥ 0, ∀ x y : E, u y T - u x T ≤ 2 * φ (‖y - x‖ / 2) T := by
    intro T hT x_star y_star
    by_contra hnot
    rw [not_le] at hnot
    let Δ : ℝ := u y_star T - u x_star T - 2 * φ (‖y_star - x_star‖ / 2) T
    have hΔ_pos : 0 < Δ := sub_pos.mpr hnot
    have hT_pos : 0 < T := lt_of_le_of_ne hT fun h0 ↦ by
      rw [← h0] at hnot
      linarith [hφ_init.sub_le (mem_univ x_star) (mem_univ y_star)]
    let C : ℝ := K + c * K_grad + 1
    have hC_pos : 0 < C := by
      have hcK : 0 ≤ c * K_grad := mul_nonneg hc.le hK_grad_nonneg
      linarith
    let P_star : ℝ := Real.exp (C * T) * (Ψ x_star + Ψ y_star)
    have hP_star_pos : 0 < P_star :=
      mul_pos (Real.exp_pos _) (by linarith [hΨ_one x_star, hΨ_one y_star])
    let ε : ℝ := Δ / (2 * P_star)
    have hε_pos : 0 < ε := div_pos hΔ_pos (mul_pos (by norm_num) hP_star_pos)
    let Z : (E × E) × ℝ → ℝ := fun p ↦
      u p.1.2 p.2 - u p.1.1 p.2 - 2 * φ (‖p.1.2 - p.1.1‖ / 2) p.2 -
        ε * Real.exp (C * p.2) * (Ψ p.1.1 + Ψ p.1.2)
    have hZ_cont : ContinuousOn Z (Set.univ ×ˢ Ici 0) := by
      have hu2 : ContinuousOn (fun p : (E × E) × ℝ ↦ u p.1.2 p.2) (Set.univ ×ˢ Ici 0) :=
        hu_cont.comp (continuous_fst.snd.prodMk continuous_snd).continuousOn
          fun _ h ↦ ⟨mem_univ _, h.2⟩
      have hu1 : ContinuousOn (fun p : (E × E) × ℝ ↦ u p.1.1 p.2) (Set.univ ×ˢ Ici 0) :=
        hu_cont.comp (continuous_fst.fst.prodMk continuous_snd).continuousOn
          fun _ h ↦ ⟨mem_univ _, h.2⟩
      have hφ_c : ContinuousOn (fun p : (E × E) × ℝ ↦ φ (‖p.1.2 - p.1.1‖ / 2) p.2)
          (Set.univ ×ˢ Ici 0) :=
        hφ_cont.comp (((continuous_fst.snd.sub continuous_fst.fst).norm.div_const 2).prodMk
          continuous_snd).continuousOn fun _ h ↦ ⟨Set.mem_Ici.mpr (by positivity), h.2⟩
      have hexp : Continuous (fun p : (E × E) × ℝ ↦ Real.exp (C * p.2)) :=
        Real.continuous_exp.comp (continuous_const.mul continuous_snd)
      have hΨ_sum : Continuous (fun p : (E × E) × ℝ ↦ Ψ p.1.1 + Ψ p.1.2) :=
        (hΨ_cont.comp continuous_fst.fst).add (hΨ_cont.comp continuous_fst.snd)
      exact ((hu2.sub hu1).sub (hφ_c.const_mul 2)).sub
        ((continuous_const.mul hexp).mul hΨ_sum).continuousOn
    have hZ_star_pos : 0 < Z ((x_star, y_star), T) := by
      have hε_eq : ε * Real.exp (C * T) * (Ψ x_star + Ψ y_star) = Δ / 2 := by
        calc ε * Real.exp (C * T) * (Ψ x_star + Ψ y_star)
            = (Δ / (2 * P_star)) * P_star := by dsimp [ε, P_star]; ring
          _ = Δ / 2 := by field_simp [hP_star_pos.ne']
      dsimp [Z, Δ] at *; linarith
    obtain ⟨K₀, hK₀_comp, hK₀_lim⟩ := Filter.hasBasis_cocompact.mem_iff.mp
      (hΨ_lim.eventually (Filter.eventually_gt_atTop (2 / ε)))
    obtain ⟨R₀, hR₀⟩ := hK₀_comp.isBounded.subset_closedBall (0 : E)
    let Rrad : ℝ := max R₀ (max ‖x_star‖ ‖y_star‖)
    let K_set : Set ((E × E) × ℝ) :=
      (Metric.closedBall (0 : E) Rrad ×ˢ Metric.closedBall (0 : E) Rrad) ×ˢ Icc 0 T
    have hK_compact : IsCompact K_set := ((isCompact_closedBall (0 : E) Rrad).prod
      (isCompact_closedBall (0 : E) Rrad)).prod isCompact_Icc
    have hstar_mem : ((x_star, y_star), T) ∈ K_set := by
      simp only [K_set, Set.mem_prod, Metric.mem_closedBall, dist_zero_right, Set.mem_Icc]
      exact ⟨⟨(le_max_left _ _).trans (le_max_right _ _),
        (le_max_right _ _).trans (le_max_right _ _)⟩, ⟨hT, le_rfl⟩⟩
    obtain ⟨⟨⟨x₀, y₀⟩, t₀⟩, hp₀_mem, hp₀_max⟩ :=
      hK_compact.exists_isMaxOn ⟨_, hstar_mem⟩ (hZ_cont.mono fun _ hp ↦ ⟨mem_univ _, hp.2.1⟩)
    have hZ₀_pos : 0 < Z ((x₀, y₀), t₀) := lt_of_lt_of_le hZ_star_pos (hp₀_max hstar_mem)
    have hZ_global : ∀ x y : E, ∀ t ∈ Icc (0 : ℝ) T, Z ((x, y), t) ≤ Z ((x₀, y₀), t₀) := by
      intro x y t ht
      by_cases hmem : ((x, y), t) ∈ K_set
      · exact hp₀_max hmem
      · have hnorm_gt : Rrad < ‖x‖ ∨ Rrad < ‖y‖ := by
          by_contra! hle
          exact hmem ⟨⟨Metric.mem_closedBall.mpr (by simpa [dist_zero_right] using hle.1),
            Metric.mem_closedBall.mpr (by simpa [dist_zero_right] using hle.2)⟩, ht⟩
        have hsum_gt : 2 / ε < Ψ x + Ψ y := by
          have hR_ge : R₀ ≤ Rrad := le_max_left _ _
          rcases hnorm_gt with hx | hy
          · have hx0 : x ∉ K₀ := fun hxk ↦ by
              have hb := Metric.mem_closedBall.mp (hR₀ hxk)
              rw [dist_zero_right] at hb; linarith
            have hx_lt : 2 / ε < Ψ x := hK₀_lim hx0
            linarith [hx_lt, hΨ_one y]
          · have hy0 : y ∉ K₀ := fun hyk ↦ by
              have hb := Metric.mem_closedBall.mp (hR₀ hyk)
              rw [dist_zero_right] at hb; linarith
            have hy_lt : 2 / ε < Ψ y := hK₀_lim hy0
            linarith [hy_lt, hΨ_one x]
        have hpen0 : 2 < ε * (Ψ x + Ψ y) := by
          have := mul_lt_mul_of_pos_left hsum_gt hε_pos
          rwa [mul_div_cancel₀ _ hε_pos.ne'] at this
        have hpen_gt : 2 < ε * Real.exp (C * t) * (Ψ x + Ψ y) := by
          calc 2 < ε * (Ψ x + Ψ y) := hpen0
            _ ≤ ε * Real.exp (C * t) * (Ψ x + Ψ y) := by
              rw [mul_assoc]
              exact mul_le_mul_of_nonneg_left
                (le_mul_of_one_le_left (by linarith [hΨ_one x, hΨ_one y])
                  (Real.one_le_exp (mul_nonneg hC_pos.le ht.1))) hε_pos.le
        exact (show Z ((x, y), t) < 0 by
          dsimp [Z]
          linarith [(abs_le.mp (hu_bdd y t ht.1)).2, (abs_le.mp (hu_bdd x t ht.1)).1,
            hφ_nonneg t ht.1 (‖y - x‖ / 2) (by positivity)]).le.trans hZ₀_pos.le
    have ht₀_pos : 0 < t₀ := lt_of_le_of_ne hp₀_mem.2.1 fun ht0 ↦ by
      have hinit := hφ_init.sub_le (mem_univ x₀) (mem_univ y₀)
      have hZ0 : Z ((x₀, y₀), t₀) < 0 := by
        dsimp [Z]; rw [← ht0, mul_zero, Real.exp_zero, mul_one]
        linarith [mul_pos hε_pos (by linarith [hΨ_one x₀, hΨ_one y₀] : 0 < Ψ x₀ + Ψ y₀)]
      linarith
    have hxy₀ : x₀ ≠ y₀ := fun heq ↦ by
      have hφ0 : φ (‖y₀ - x₀‖ / 2) t₀ = 0 := by
        rw [heq, sub_self, norm_zero, zero_div, hφ_zero t₀ hp₀_mem.2.1]
      have hZ_neg : Z ((x₀, y₀), t₀) < 0 := by
        dsimp [Z]; rw [hφ0, heq, sub_self]
        have hpen_pos : 0 < ε * Real.exp (C * t₀) * (Ψ y₀ + Ψ y₀) :=
          mul_pos (mul_pos hε_pos (Real.exp_pos _)) (by linarith [hΨ_one y₀])
        linarith
      linarith
    let s₀ : ℝ := ‖y₀ - x₀‖ / 2
    have hs₀_pos : 0 < s₀ :=
      div_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hxy₀.symm)) (by norm_num)
    have hg_max : IsLocalMaxOn (fun t ↦ Z ((x₀, y₀), t)) (Iic t₀) t₀ := by
      rw [IsLocalMaxOn, IsMaxFilter, eventually_nhdsWithin_iff]
      filter_upwards [Ioi_mem_nhds ht₀_pos] with t ht_pos ht_le
      exact hZ_global x₀ y₀ t ⟨ht_pos.le, ht_le.trans hp₀_mem.2.2⟩
    obtain ⟨φ_t, hφ_t_deriv, hφ_t_super⟩ := hφ_pde s₀ hs₀_pos t₀ ht₀_pos
    let E_val : ℝ := ε * Real.exp (C * t₀)
    have hE_pos : 0 < E_val := mul_pos hε_pos (Real.exp_pos _)
    have hexp_deriv : HasDerivAt (fun t : ℝ ↦ ε * Real.exp (C * t) * (Ψ x₀ + Ψ y₀))
        (C * E_val * (Ψ x₀ + Ψ y₀)) t₀ := by
      have hexp := ((hasDerivAt_id' t₀).const_mul C).exp
      refine ((hexp.const_mul ε).mul_const (Ψ x₀ + Ψ y₀)).congr_deriv ?_
      dsimp only [E_val]; simp only [mul_one]; ring
    have hg_deriv : HasDerivAt (fun t ↦ Z ((x₀, y₀), t))
        ((nonlocalOp Set.univ ρ (fun z ↦ u z t₀) y₀ +
            q ‖fderiv ℝ (fun z ↦ u z t₀) y₀‖) -
          (nonlocalOp Set.univ ρ (fun z ↦ u z t₀) x₀ +
            q ‖fderiv ℝ (fun z ↦ u z t₀) x₀‖) -
          2 * φ_t - C * E_val * (Ψ x₀ + Ψ y₀)) t₀ :=
      ((((hu_pde y₀ t₀ ht₀_pos).sub (hu_pde x₀ t₀ ht₀_pos)).sub
        (hφ_t_deriv.const_mul 2)).sub hexp_deriv)
    have hdt_nonneg := hg_max.hasDerivWithinAt_Iic_nonneg hg_deriv.hasDerivWithinAt
    have hu_t₀_meas : AEStronglyMeasurable (fun z : E ↦ u z t₀) volume :=
      (continuousOn_univ.mp (hu_cont.comp (continuous_id.prodMk continuous_const).continuousOn
        fun _ _ ↦ ⟨mem_univ _, hp₀_mem.2.1⟩)).aestronglyMeasurable
    have hω_t₀_cont : Continuous (oddExtension (fun ξ ↦ φ ξ t₀)) :=
      continuous_oddExtension (hφ_cont.comp (continuous_id.prodMk continuous_const).continuousOn
        fun _ hr ↦ ⟨hr, hp₀_mem.2.1⟩) (hφ_zero t₀ hp₀_mem.2.1)
    have hω_int := hφ_int s₀ hs₀_pos t₀ ht₀_pos
    have hcbr := coupling_by_reflection_nonlocalOp_sub_le_barrier
      (C := Z ((x₀, y₀), t₀)) (ε := E_val) hρ hρ_int
      hu_t₀_meas (fun z ↦ hu_bdd z t₀ hp₀_mem.2.1) hω_t₀_cont.measurable
      (fun z ↦ by linarith [hΨ_one z]) hΨ_int hxy₀ hω_int
      hZ₀_pos.le hE_pos.le
      (fun a b ↦ by
        have hle := hZ_global a b t₀ hp₀_mem.2
        dsimp [Z, E_val] at hle ⊢; linarith)
      (by dsimp [Z, E_val]; linarith)
    have hlin_bd : nonlocalOp Set.univ ρ (fun z ↦ u z t₀) y₀ -
        nonlocalOp Set.univ ρ (fun z ↦ u z t₀) x₀ - 2 * φ_t ≤ 2 * E_val * K := by
      have hK_sum : E_val * (nonlocalOp Set.univ ρ Ψ y₀ + nonlocalOp Set.univ ρ Ψ x₀) ≤
          2 * E_val * K := by
        nlinarith [hK_bound y₀, hK_bound x₀, hE_pos]
      change _ ≤ 2 * nonlocalOp Set.univ (reducedKernel ρ)
        (fun w ↦ oddExtension (fun ξ ↦ φ ξ t₀) w) s₀ + _ at hcbr
      linarith
    obtain ⟨d, _, hd⟩ := hφ_deriv t₀ hp₀_mem.2.1 s₀ hs₀_pos
    have hfd_sub := fderiv_sub_eq_of_max_barrier (hu_diff t₀ ht₀_pos) hΨ_diff hxy₀ hd
      (E_val := E_val) fun a b ↦ by
        have hle := hZ_global a b t₀ hp₀_mem.2
        dsimp only [Z, E_val] at hle ⊢; exact hle
    let P₀ : ℝ := E_val * (Ψ x₀ + Ψ y₀)
    have hP₀_pos : 0 < P₀ := mul_pos hE_pos (by linarith [hΨ_one x₀, hΨ_one y₀])
    have hnorm_diff :
        |‖fderiv ℝ (fun z ↦ u z t₀) y₀‖ - ‖fderiv ℝ (fun z ↦ u z t₀) x₀‖| ≤ K_grad * P₀ := by
      calc |‖fderiv ℝ (fun z ↦ u z t₀) y₀‖ - ‖fderiv ℝ (fun z ↦ u z t₀) x₀‖|
          ≤ ‖fderiv ℝ (fun z ↦ u z t₀) y₀ - fderiv ℝ (fun z ↦ u z t₀) x₀‖ :=
            abs_norm_sub_norm_le _ _
        _ = ‖E_val • (fderiv ℝ Ψ y₀ + fderiv ℝ Ψ x₀)‖ := by rw [hfd_sub]
        _ = E_val * ‖fderiv ℝ Ψ y₀ + fderiv ℝ Ψ x₀‖ := by
            rw [norm_smul, Real.norm_eq_abs, abs_of_pos hE_pos]
        _ ≤ E_val * (‖fderiv ℝ Ψ y₀‖ + ‖fderiv ℝ Ψ x₀‖) :=
            mul_le_mul_of_nonneg_left (norm_add_le _ _) hE_pos.le
        _ ≤ E_val * (K_grad * Ψ y₀ + K_grad * Ψ x₀) :=
            mul_le_mul_of_nonneg_left (add_le_add (hK_grad_bound y₀) (hK_grad_bound x₀)) hE_pos.le
        _ = K_grad * P₀ := by dsimp only [P₀]; ring
    have hq_bd : q ‖fderiv ℝ (fun z ↦ u z t₀) y₀‖ - q ‖fderiv ℝ (fun z ↦ u z t₀) x₀‖ ≤
        c * K_grad * P₀ := by
      have hlip := lipschitz_on_Ici_of_hasDerivWithinAt_bound hq_deriv
        (norm_nonneg (fderiv ℝ (fun z ↦ u z t₀) x₀))
        (norm_nonneg (fderiv ℝ (fun z ↦ u z t₀) y₀))
      calc q ‖fderiv ℝ (fun z ↦ u z t₀) y₀‖ - q ‖fderiv ℝ (fun z ↦ u z t₀) x₀‖
          ≤ |q ‖fderiv ℝ (fun z ↦ u z t₀) y₀‖ - q ‖fderiv ℝ (fun z ↦ u z t₀) x₀‖| := le_abs_self _
        _ ≤ c * |‖fderiv ℝ (fun z ↦ u z t₀) y₀‖ - ‖fderiv ℝ (fun z ↦ u z t₀) x₀‖| := hlip
        _ ≤ c * (K_grad * P₀) := mul_le_mul_of_nonneg_left hnorm_diff hc.le
        _ = c * K_grad * P₀ := by ring
    have h2EK_le : 2 * E_val * K ≤ K * P₀ := by
      have h2E : 2 * E_val ≤ P₀ := by
        dsimp only [P₀]; nlinarith [hΨ_one x₀, hΨ_one y₀, hE_pos]
      nlinarith [hK_nonneg]
    have hCP₀ : C * E_val * (Ψ x₀ + Ψ y₀) = C * P₀ := by dsimp only [P₀]; ring
    change 0 ≤ _ at hdt_nonneg
    rw [hCP₀] at hdt_nonneg
    have hcontra : 0 ≤ (K + c * K_grad - C) * P₀ := by linarith
    have hneg : (K + c * K_grad - C) * P₀ < 0 := by
      have hsub : K + c * K_grad - C = -1 := by dsimp only [C]; ring
      rw [hsub]; linarith
    linarith
  intro t ht
  rw [isModulusOfContinuity_iff]
  refine ⟨(hφ_cont.comp (continuous_id.prodMk continuous_const).continuousOn
    fun _ hr ↦ ⟨hr, ht⟩).continuousWithinAt self_mem_Ici, hφ_zero t ht, hφ_nonneg t ht,
    fun x _ y _ ↦ abs_sub_le_iff.mpr ⟨hmain_ineq t ht x y,
      by simpa [norm_sub_rev] using hmain_ineq t ht y x⟩⟩

end NonlinearModulus

end Papers.arxiv_2507_19023
