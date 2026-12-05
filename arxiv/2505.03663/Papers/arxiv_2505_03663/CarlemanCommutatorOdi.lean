module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hind El Baggari, Ilham Ouelddris,
   "Logarithmic Convexity and impulse Approximate Controllability for Degenerate Parabolic
   Equations with Robin Boundary Conditions", arXiv:2505.03663v1,
   https://arxiv.org/abs/2505.03663v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_03663.CarlemanConjugation

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Carleman Commutator Boundary Cancellation and Dirichlet Differential Inequality

Formalization of Section 3.2 (Steps 3 and 4, equations `\eqref{eqqq9}`–`\eqref{eq28}`,
lines 320–492) of `arXiv:2505.03663`:
1. `carlemanCommutator_boundary_ge_neg_quadBound` proves the commutator integration-by-parts
   bound
   $$-2 \int_0^1 (\mathcal{S} w)(\mathcal{A} w)\,dx - \int_0^1 \partial_t \eta\,w^2\,dx \le
   \mathcal{Q} w$$
   by differentiating the explicit boundary flux primitive
   $B(x) = c_1 x^{1-\alpha} g_w(x)^2 + c_1 g_w(x) w(x) - c_1 c_2 x^{3-\alpha} w(x)^2$ on $(0, 1)$
   and evaluating the limits as $x \to 0^+$ and $x \to 1^-$.
2. `deriv_carlemanConjDirichlet_le` differentiates
   $D_w(t) = \langle -\mathcal{S} w(t), w(t) \rangle$ on $(0, T)$, cancels the Robin boundary
   terms at $x = 0$ via integration by parts, substitutes $\partial_t w = \mathcal{S} w +
   \mathcal{A} w$, and deduces
   $$D_w'(t) \le -2 S_w^2(t) + \mathcal{Q} w(t).$$

## Main declarations

* `Papers.«arxiv-2505.03663».carlemanCommutator_boundary_ge_neg_quadBound`: commutator
  integration-by-parts and boundary-limit estimate (`\eqref{eq28}`).
* `Papers.«arxiv-2505.03663».deriv_carlemanConjDirichlet_le`: differentiability and differential
  inequality $D_w'(t) \le -2 S_w^2(t) + \mathcal{Q} w(t)$ (`Steps 2–4`).

## Source correspondence

- `main.tex`:
  - Section 3.2 Steps 2–4 (`\eqref{eqc}`–`\eqref{eq28}`, lines 312–492) —
    `carlemanCommutator_boundary_ge_neg_quadBound`, `deriv_carlemanConjDirichlet_le`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped Interval InnerProductSpace

namespace Papers.arxiv_2505_03663

/-! ### Carleman Commutator Boundary Cancellation & Differential Inequality (`Steps 3–4`) -/

private lemma hasDerivAt_carlemanPot_time {α T s h x t : ℝ}
    (hα : IsDegeneracyRate α) (hx : 0 < x) (hh : 0 < h) (ht : t ≤ T) :
    HasDerivAt (fun r ↦ carlemanPot α T s h x r)
      (-(s * (4 - s) / (8 * (2 - α) ^ 2 * carlemanTheta T h t ^ 3)) * x ^ (2 - α)) t := by
  have h2α : 2 - α ≠ 0 := by linarith [hα.2]
  have hθ : carlemanTheta T h t ≠ 0 := (carlemanTheta_pos hh ht).ne'
  have hd_inv : HasDerivAt (fun r ↦ (carlemanTheta T h r)⁻¹)
      (-(-1) / carlemanTheta T h t ^ 2) t :=
    (hasDerivAt_carlemanTheta T h t).inv hθ
  have hd_sq : HasDerivAt (fun r ↦ (carlemanTheta T h r)⁻¹ ^ 2)
      (2 * (carlemanTheta T h t)⁻¹ * (-(-1) / carlemanTheta T h t ^ 2)) t := by
    have hsq : (fun r ↦ (carlemanTheta T h r)⁻¹ ^ 2) =
        fun r ↦ (carlemanTheta T h r)⁻¹ * (carlemanTheta T h r)⁻¹ := by ext r; ring
    rw [hsq]
    exact (hd_inv.mul hd_inv).congr_deriv (by ring)
  have hd : HasDerivAt
      (fun r ↦ -(s * (4 - s) / (16 * (2 - α) ^ 2)) * x ^ (2 - α) * (carlemanTheta T h r)⁻¹ ^ 2)
      (-(s * (4 - s) / (8 * (2 - α) ^ 2 * carlemanTheta T h t ^ 3)) * x ^ (2 - α)) t := by
    refine (hd_sq.const_mul (-(s * (4 - s) / (16 * (2 - α) ^ 2)) * x ^ (2 - α))).congr_deriv ?_
    simp only [div_eq_mul_inv, mul_inv]; ring
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Iio.mem_nhds (show t < T + h by linarith)] with r hr
  have hθr : carlemanTheta T h r ≠ 0 := by
    have : 0 < carlemanTheta T h r := by
      simp only [carlemanTheta_apply]; linarith [show r < T + h from hr]
    exact this.ne'
  rw [carlemanPot_eq hα hx hθr]
  simp only [div_eq_mul_inv, mul_inv]; ring

/-- Commutator integration-by-parts bound (`Steps 3–4`, equation `\eqref{eq28}`, line 489):
$-2 \int_0^1 (\mathcal{S} w)(\mathcal{A} w)\,dx - \int_0^1 \partial_t \eta\,w^2\,dx \le
\mathcal{Q} w$. -/
theorem carlemanCommutator_boundary_ge_neg_quadBound {α β₀ β₁ T s h t : ℝ}
    (hα : IsDegeneracyRate α) (hβ₁ : β₁ ≠ 0) (hs : s ∈ Ioo 0 1) (hh : h ∈ Ioc 0 1)
    {u₀ : L2Unit} {u : ℝ → ℝ → ℝ} (hsol : IsClassicalDegenerateRobinSol α β₀ β₁ T u₀ u)
    (ht : t ∈ Ioo 0 T) :
    -2 * (∫ x in (0 : ℝ)..1,
          carlemanSymOp α T s h t (carlemanConjState α T s h u t) x *
            carlemanSkewOp α T s h t (carlemanConjState α T s h u t) x) -
        (∫ x in (0 : ℝ)..1,
          deriv (fun r ↦ carlemanPot α T s h x r) t *
            carlemanConjState α T s h u t x ^ 2) ≤
      carlemanQuadBound α β₀ β₁ T s h t (carlemanConjState α T s h u t) := by
  have hθ_pos : 0 < carlemanTheta T h t := carlemanTheta_pos hh.1 ht.2.le
  have hθ : carlemanTheta T h t ≠ 0 := hθ_pos.ne'
  have h1α : 0 < 1 - α := by linarith [hα.2]
  have h2α : 0 < 2 - α := by linarith [hα.2]
  have h3α : 0 < 3 - α := by linarith [hα.2]
  have ⟨_, _, _, _, _, _, hdom, _, hreg, _⟩ := hsol
  have ht_ioc : t ∈ Ioc 0 T := ⟨ht.1, ht.2.le⟩
  have hdom_u := hdom t ht_ioc
  have hw_dom := memDegenerateRobinDomain_carlemanConjState (s := s) hα hθ hdom_u
  set w : ℝ → ℝ := carlemanConjState α T s h u t
  set gw := hw_dom.1.2.choose
  obtain ⟨hgw_ac, hgw_eq, _⟩ := hw_dom.1.2.choose_spec
  have hgw_cont : ContinuousOn gw (Icc 0 1) := by
    have h := hgw_ac.continuousOn; rwa [uIcc_of_le zero_le_one] at h
  have hw_cont : ContinuousOn w (Icc 0 1) := by
    have h := hw_dom.1.1.2.1.continuousOn; rwa [uIcc_of_le zero_le_one] at h
  have hgw0 : gw 0 = (β₀ / β₁) * w 0 := by
    have hflux := robinBoundaryFlux_eq_of_eqOn hgw_cont hgw_eq
    have h0 := hw_dom.2
    rw [hflux, sub_eq_zero] at h0
    rw [div_mul_eq_mul_div, eq_div_iff hβ₁]
    linarith
  set c₁ : ℝ := -(s / (2 * (2 - α) * carlemanTheta T h t))
  set c₂ : ℝ := s * (4 - s) / (16 * (2 - α) ^ 2 * carlemanTheta T h t ^ 2)
  set c : ℝ := -(s / (4 * (2 - α) * carlemanTheta T h t))
  let B : ℝ → ℝ := fun x ↦
    c₁ * x ^ (1 - α) * gw x ^ 2 + c₁ * gw x * w x - c₁ * c₂ * x ^ (3 - α) * w x ^ 2
  let lhs_fn : ℝ → ℝ := fun x ↦
    -2 * (carlemanSymOp α T s h t w x * carlemanSkewOp α T s h t w x) -
      deriv (fun r ↦ carlemanPot α T s h x r) t * w x ^ 2
  let rhs_fn : ℝ → ℝ := fun x ↦
    (s / (2 * carlemanTheta T h t)) * (x ^ α * deriv w x ^ 2) +
      (s * (4 - s) ^ 2 / (32 * (2 - α) ^ 2 * carlemanTheta T h t ^ 3)) *
        (x ^ (2 - α) * w x ^ 2)
  have hint_lhs : IntervalIntegrable lhs_fn volume 0 1 := by
    have hSw_lp := memLp_carlemanSymOp_conjState (s := s) hα hθ hdom_u
    have hAw_lp := memLp_carlemanSkewOp_conjState (s := s) hα hθ hdom_u
    have h1 : IntervalIntegrable (fun x ↦ -2 * (carlemanSymOp α T s h t w x *
        carlemanSkewOp α T s h t w x)) volume 0 1 := by
      rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]
      exact (hSw_lp.integrable_mul hAw_lp).const_mul (-2)
    have h2 : IntervalIntegrable (fun x ↦ deriv (fun r ↦ carlemanPot α T s h x r) t *
        w x ^ 2) volume 0 1 := by
      have hcont : ContinuousOn (fun x ↦
          -(s * (4 - s) / (8 * (2 - α) ^ 2 * carlemanTheta T h t ^ 3)) *
            x ^ (2 - α) * w x ^ 2) (Icc 0 1) :=
        (continuousOn_const.mul
          (continuous_id.rpow_const fun _ ↦ Or.inr h2α.le).continuousOn).mul (hw_cont.pow 2)
      rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]
      refine (hcont.integrableOn_Icc.mono_set Ioo_subset_Icc_self).congr_fun (fun x hx ↦ ?_)
        measurableSet_Ioo
      rw [(hasDerivAt_carlemanPot_time (s := s) hα hx.1 hh.1 ht.2.le).deriv]
    exact h1.sub h2
  have hint_rhs : IntervalIntegrable rhs_fn volume 0 1 := by
    have h1 : IntervalIntegrable (fun x ↦
        (s / (2 * carlemanTheta T h t)) * (x ^ α * deriv w x ^ 2)) volume 0 1 := by
      rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]
      have hsq := hw_dom.1.1.2.2.1.integrable_sq
      refine IntegrableOn.congr_fun (hsq.const_mul (s / (2 * carlemanTheta T h t)))
        (fun x hx ↦ ?_) measurableSet_Ioo
      have hrpow : (x ^ (α / 2)) ^ 2 = x ^ α := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hx.1.le]
        congr 1; push_cast; ring
      calc (s / (2 * carlemanTheta T h t)) * (x ^ (α / 2) * deriv w x) ^ 2
          = (s / (2 * carlemanTheta T h t)) * ((x ^ (α / 2)) ^ 2 * deriv w x ^ 2) := by ring
        _ = (s / (2 * carlemanTheta T h t)) * (x ^ α * deriv w x ^ 2) := by rw [hrpow]
    have h2 : IntervalIntegrable (fun x ↦
        (s * (4 - s) ^ 2 / (32 * (2 - α) ^ 2 * carlemanTheta T h t ^ 3)) *
          (x ^ (2 - α) * w x ^ 2)) volume 0 1 := by
      have hcont : ContinuousOn (fun x ↦
          (s * (4 - s) ^ 2 / (32 * (2 - α) ^ 2 * carlemanTheta T h t ^ 3)) *
            (x ^ (2 - α) * w x ^ 2)) (uIcc 0 1) := by
        rw [uIcc_of_le zero_le_one]
        exact continuousOn_const.mul
          ((continuous_id.rpow_const fun _ ↦ Or.inr h2α.le).continuousOn.mul (hw_cont.pow 2))
      exact hcont.intervalIntegrable
    exact h1.add h2
  have hB_deriv : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt B (lhs_fn x - rhs_fn x) x := by
    intro x hx
    have hx_pos : 0 < x := hx.1
    have hc3 : ContDiffOn ℝ 3 (u t) (Ioo 0 1) := (hreg t ht).1
    have hu_c2 : ContDiffOn ℝ 2 (u t) (Ioo 0 1) := hc3.of_le (by norm_num)
    have hu_diff : DifferentiableAt ℝ (u t) x :=
      (hu_c2.contDiffAt (isOpen_Ioo.mem_nhds hx)).differentiableAt (by norm_num)
    have hdE_x := hasDerivAt_expHalfWeight_space (s := s) hα hx_pos hθ
    have hrpow_1α : HasDerivAt (fun y : ℝ ↦ y ^ (1 - α)) ((1 - α) * x ^ (-α)) x := by
      have hd := Real.hasDerivAt_rpow_const (Or.inl hx_pos.ne') (p := 1 - α)
      have hexp : 1 - α - 1 = -α := by ring
      rwa [hexp] at hd
    have hrpow_3α : HasDerivAt (fun y : ℝ ↦ y ^ (3 - α)) ((3 - α) * x ^ (2 - α)) x := by
      have hd := Real.hasDerivAt_rpow_const (Or.inl hx_pos.ne') (p := 3 - α)
      have hexp : 3 - α - 1 = 2 - α := by ring
      rwa [hexp] at hd
    have hd_w : HasDerivAt w
        (c * x ^ (1 - α) * Real.exp (carlemanWeight α T s h x t / 2) * u t x +
          Real.exp (carlemanWeight α T s h x t / 2) * deriv (u t) x) x :=
      (hdE_x.mul hu_diff.hasDerivAt).congr_deriv (by ring)
    have hd_gw : HasDerivAt gw (degenerateRobinOp α w x) x := by
      have hgw_c1 : ContDiffAt ℝ 1 gw x := by
        have hw_c2_on : ContDiffOn ℝ 2 w (Ioo 0 1) := by
          have hE_c2 : ContDiffOn ℝ 2 (fun y ↦ Real.exp (carlemanWeight α T s h y t / 2))
              (Ioo 0 1) := by
            refine ContDiffOn.exp ?_
            have hφ_c2 : ContDiffOn ℝ 2 (carlemanPhiSpace α) (Ioo 0 1) := by
              intro y hy
              have hr := Real.contDiffAt_rpow_const_of_ne (n := 2) (p := 2 - α) hy.1.ne'
              exact (contDiffAt_const.mul hr).contDiffWithinAt
            exact (contDiffOn_const.mul (hφ_c2.div_const _)).div_const 2
          exact hE_c2.mul hu_c2
        have hdw_c1 : ContDiffAt ℝ 1 (deriv w) x :=
          (ContDiffOn.deriv_of_isOpen hw_c2_on isOpen_Ioo (by norm_num)).contDiffAt
            (isOpen_Ioo.mem_nhds hx)
        have hflux_c1 : ContDiffAt ℝ 1 (fun y ↦ y ^ α * deriv w y) x :=
          (Real.contDiffAt_rpow_const_of_ne (n := 1) (p := α) hx_pos.ne').mul hdw_c1
        exact hflux_c1.congr_of_eventuallyEq
          (Set.EqOn.eventuallyEq_of_mem hgw_eq (isOpen_Ioo.mem_nhds hx))
      have hd1 := (hgw_c1.differentiableAt one_ne_zero).hasDerivAt
      rwa [degenerateRobinOp_eq_deriv_of_eqOn hgw_eq hx]
    have hd_t1 : HasDerivAt (fun y ↦ c₁ * y ^ (1 - α) * gw y ^ 2)
        (c₁ * ((1 - α) * x ^ (-α)) * gw x ^ 2 +
          c₁ * x ^ (1 - α) * (2 * gw x * degenerateRobinOp α w x)) x := by
      have h1 := hrpow_1α.const_mul c₁
      have h2 : HasDerivAt (fun y ↦ gw y ^ 2) (2 * gw x * degenerateRobinOp α w x) x := by
        have hsq : (fun y ↦ gw y ^ 2) = fun y ↦ gw y * gw y := by ext y; ring
        rw [hsq]
        exact (hd_gw.mul hd_gw).congr_deriv (by ring)
      exact (h1.mul h2).congr_deriv (by ring)
    have hd_t2 : HasDerivAt (fun y ↦ c₁ * gw y * w y)
        (c₁ * degenerateRobinOp α w x * w x + c₁ * gw x * deriv w x) x := by
      refine ((hd_gw.const_mul c₁).mul hd_w).congr_deriv ?_
      rw [← hd_w.deriv]
    have hd_t3 : HasDerivAt (fun y ↦ c₁ * c₂ * y ^ (3 - α) * w y ^ 2)
        (c₁ * c₂ * ((3 - α) * x ^ (2 - α)) * w x ^ 2 +
          c₁ * c₂ * x ^ (3 - α) * (2 * w x * deriv w x)) x := by
      have h1 := hrpow_3α.const_mul (c₁ * c₂)
      have h2 : HasDerivAt (fun y ↦ w y ^ 2) (2 * w x * deriv w x) x := by
        have hsq : (fun y ↦ w y ^ 2) = fun y ↦ w y * w y := by ext y; ring
        rw [hsq]
        refine (hd_w.mul hd_w).congr_deriv ?_
        rw [← hd_w.deriv]
        ring
      exact (h1.mul h2).congr_deriv (by ring)
    have hd_B := (hd_t1.add hd_t2).sub hd_t3
    refine hd_B.congr_deriv ?_
    have hd_φx : deriv (fun y ↦ carlemanWeight α T s h y t) x = c₁ * x ^ (1 - α) := by
      have hd := (hasDerivAt_halfWeight_space (s := s) hα hx_pos hθ).const_mul 2
      have h2 : (fun y ↦ 2 * (carlemanWeight α T s h y t / 2)) =
          fun y ↦ carlemanWeight α T s h y t := by ext y; ring
      rw [h2] at hd
      refine hd.deriv.trans ?_
      dsimp only [c₁]; field_simp [h2α.ne', hθ]; ring
    have hφx_flux_on : EqOn (fun y ↦ y ^ α * deriv (fun z ↦ carlemanWeight α T s h z t) y)
        (fun y ↦ c₁ * y) (Ioi 0) := by
      intro y hy
      dsimp only
      have hd := (hasDerivAt_halfWeight_space (s := s) hα hy hθ).const_mul 2
      have h2 : (fun z ↦ 2 * (carlemanWeight α T s h z t / 2)) =
          fun z ↦ carlemanWeight α T s h z t := by ext z; ring
      rw [h2] at hd
      rw [hd.deriv]
      have hrpow : y ^ α * y ^ (1 - α) = y := by
        rw [← Real.rpow_add hy, add_sub_cancel, Real.rpow_one]
      calc y ^ α * (2 * (-(s / (4 * (2 - α) * carlemanTheta T h t)) * y ^ (1 - α)))
          = 2 * -(s / (4 * (2 - α) * carlemanTheta T h t)) * (y ^ α * y ^ (1 - α)) := by ring
        _ = c₁ * y := by
            rw [hrpow]; simp only [c₁, div_eq_mul_inv, mul_inv]; ring
    have hd_φx_flux : deriv (fun y ↦ y ^ α * deriv (fun z ↦ carlemanWeight α T s h z t) y) x =
        c₁ := by
      have hd : HasDerivAt (fun y ↦ c₁ * y) c₁ x := by
        simpa using (hasDerivAt_id x).const_mul c₁
      exact (hd.congr_of_eventuallyEq (hφx_flux_on.eventuallyEq_of_mem (Ioi_mem_nhds hx_pos))).deriv
    have hpot_x : carlemanPot α T s h x t = -c₂ * x ^ (2 - α) := by
      rw [carlemanPot_eq hα hx_pos hθ]
    have hdpot_x : deriv (fun r ↦ carlemanPot α T s h x r) t =
        -(s * (4 - s) / (8 * (2 - α) ^ 2 * carlemanTheta T h t ^ 3)) * x ^ (2 - α) :=
      (hasDerivAt_carlemanPot_time (s := s) hα hx_pos hh.1 ht.2.le).deriv
    have hrpow_1 : x ^ α * x ^ (1 - α) = x := by
      rw [← Real.rpow_add hx_pos, add_sub_cancel, Real.rpow_one]
    have hrpow_2 : x ^ (-α) * (x ^ α) ^ 2 = x ^ α := by
      calc x ^ (-α) * (x ^ α) ^ 2 = (x ^ (-α) * x ^ α) * x ^ α := by ring
        _ = x ^ (-α + α) * x ^ α := by rw [← Real.rpow_add hx_pos]
        _ = x ^ α := by rw [neg_add_cancel, Real.rpow_zero, one_mul]
    have hrpow_3 : x ^ (1 - α) * x ^ α = x := by rw [mul_comm, hrpow_1]
    have hrpow_4 : x ^ (2 - α) * x = x ^ (3 - α) := by
      calc x ^ (2 - α) * x = x ^ (2 - α) * x ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = x ^ ((2 - α) + 1) := (Real.rpow_add hx_pos (2 - α) 1).symm
        _ = x ^ (3 - α) := by ring_nf
    dsimp only [lhs_fn, rhs_fn, gw]
    simp only [carlemanSymOp_apply, carlemanSkewOp_apply]
    rw [hpot_x, hdpot_x, hd_φx, hd_φx_flux, hgw_eq x hx]
    have hcoeff1' : s / (2 * carlemanTheta T h t) = -c₁ * (2 - α) := by
      dsimp only [c₁]; field_simp [h2α.ne', hθ]
    have hcoeff2' : s * (4 - s) ^ 2 / (32 * (2 - α) ^ 2 * carlemanTheta T h t ^ 3) =
        c₁ * c₂ * (2 - α) +
          s * (4 - s) / (8 * (2 - α) ^ 2 * carlemanTheta T h t ^ 3) := by
      dsimp only [c₁, c₂]; field_simp [h2α.ne', hθ]; ring
    calc c₁ * ((1 - α) * x ^ (-α)) * (x ^ α * deriv w x) ^ 2 +
          c₁ * x ^ (1 - α) * (2 * (x ^ α * deriv w x) * degenerateRobinOp α w x) +
          (c₁ * degenerateRobinOp α w x * w x + c₁ * (x ^ α * deriv w x) * deriv w x) -
          (c₁ * c₂ * ((3 - α) * x ^ (2 - α)) * w x ^ 2 +
            c₁ * c₂ * x ^ (3 - α) * (2 * w x * deriv w x))
        = c₁ * (1 - α) * (x ^ (-α) * (x ^ α) ^ 2) * deriv w x ^ 2 +
          2 * c₁ * (x ^ (1 - α) * x ^ α) * deriv w x * degenerateRobinOp α w x +
          c₁ * degenerateRobinOp α w x * w x + c₁ * x ^ α * deriv w x ^ 2 -
          c₁ * c₂ * (3 - α) * x ^ (2 - α) * w x ^ 2 -
          2 * c₁ * c₂ * x ^ (3 - α) * w x * deriv w x := by ring
      _ = c₁ * (1 - α) * x ^ α * deriv w x ^ 2 +
          2 * c₁ * x * deriv w x * degenerateRobinOp α w x +
          c₁ * degenerateRobinOp α w x * w x + c₁ * x ^ α * deriv w x ^ 2 -
          c₁ * c₂ * (3 - α) * x ^ (2 - α) * w x ^ 2 -
          2 * c₁ * c₂ * (x ^ (2 - α) * x) * w x * deriv w x := by
          rw [hrpow_2, hrpow_3, hrpow_4]
      _ = (-2 * ((degenerateRobinOp α w x + -c₂ * x ^ (2 - α) * w x) *
            (-(x ^ α * (c₁ * x ^ (1 - α)) * deriv w x) - 1 / 2 * c₁ * w x)) -
          -(s * (4 - s) / (8 * (2 - α) ^ 2 * carlemanTheta T h t ^ 3)) * x ^ (2 - α) * w x ^ 2) -
          ((s / (2 * carlemanTheta T h t)) * (x ^ α * deriv w x ^ 2) +
            (s * (4 - s) ^ 2 / (32 * (2 - α) ^ 2 * carlemanTheta T h t ^ 3)) *
              (x ^ (2 - α) * w x ^ 2)) := by
          have h1 : x ^ α * (c₁ * x ^ (1 - α)) = c₁ * x := by
            calc x ^ α * (c₁ * x ^ (1 - α)) = c₁ * (x ^ α * x ^ (1 - α)) := by ring
              _ = c₁ * x := by rw [hrpow_1]
          rw [h1, hcoeff1', hcoeff2']
          ring
  have hftc_ab : ∀ a b : ℝ, 0 < a → a ≤ b → b < 1 →
      (∫ x in a..b, lhs_fn x) - (∫ x in a..b, rhs_fn x) = B b - B a := by
    intro a b ha hab hb
    have ha_mem : a ∈ uIcc (0 : ℝ) 1 := by
      rw [uIcc_of_le zero_le_one]; exact ⟨ha.le, hab.trans hb.le⟩
    have hb_mem : b ∈ uIcc (0 : ℝ) 1 := by
      rw [uIcc_of_le zero_le_one]; exact ⟨ha.le.trans hab, hb.le⟩
    rw [← intervalIntegral.integral_sub
      (hint_lhs.mono_set (uIcc_subset_uIcc ha_mem hb_mem))
      (hint_rhs.mono_set (uIcc_subset_uIcc ha_mem hb_mem))]
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x hx ↦ ?_) ?_
    · rw [uIcc_of_le hab] at hx
      exact hB_deriv x ⟨ha.trans_le hx.1, hx.2.trans_lt hb⟩
    · exact (hint_lhs.sub hint_rhs).mono_set (uIcc_subset_uIcc ha_mem hb_mem)
  have hB_lim0 : Tendsto B (nhdsWithin 0 (Ioi 0))
      (nhds (-((β₀ / β₁) * (s / (2 * (2 - α) * carlemanTheta T h t)) * w 0 ^ 2))) := by
    have hsub0 : nhdsWithin (0 : ℝ) (Ioi 0) ≤ nhdsWithin 0 (Icc 0 1) :=
      nhdsWithin_le_iff.mpr
        (Filter.mem_of_superset (Ioo_mem_nhdsGT zero_lt_one) Ioo_subset_Icc_self)
    have hgw_tend : Tendsto gw (nhdsWithin 0 (Ioi 0)) (nhds (gw 0)) :=
      (hgw_cont.continuousWithinAt ⟨le_rfl, zero_le_one⟩).mono_left hsub0
    have hw_tend : Tendsto w (nhdsWithin 0 (Ioi 0)) (nhds (w 0)) :=
      (hw_cont.continuousWithinAt ⟨le_rfl, zero_le_one⟩).mono_left hsub0
    have hx1α_tend : Tendsto (fun x : ℝ ↦ x ^ (1 - α)) (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
      have h := ((Real.continuous_rpow_const h1α.le).tendsto (0 : ℝ)).mono_left
        (nhdsWithin_le_nhds (s := Ioi 0))
      rwa [Real.zero_rpow h1α.ne'] at h
    have hlim3 := (carlemanConjState_tendsto_zero (s := s) (h := h) hα hsol ht_ioc).1
    have ht1 : Tendsto (fun x ↦ c₁ * x ^ (1 - α) * gw x ^ 2) (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
      have h := ((tendsto_const_nhds (x := c₁)).mul hx1α_tend).mul (hgw_tend.pow 2)
      rwa [mul_zero, zero_mul] at h
    have ht2 : Tendsto (fun x ↦ c₁ * gw x * w x) (nhdsWithin 0 (Ioi 0))
        (nhds (-((β₀ / β₁) * (s / (2 * (2 - α) * carlemanTheta T h t)) * w 0 ^ 2))) := by
      have ht2' := ((tendsto_const_nhds (x := c₁)).mul hgw_tend).mul hw_tend
      have heq : c₁ * gw 0 * w 0 =
          -((β₀ / β₁) * (s / (2 * (2 - α) * carlemanTheta T h t)) * w 0 ^ 2) := by
        rw [hgw0]; dsimp only [c₁]; ring
      rwa [heq] at ht2'
    have ht3 : Tendsto (fun x ↦ c₁ * c₂ * x ^ (3 - α) * w x ^ 2)
        (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
      have h := (tendsto_const_nhds (x := c₁ * c₂)).mul hlim3
      rw [mul_zero] at h
      refine h.congr fun x ↦ by ring
    have hsum := (ht1.add ht2).sub ht3
    rwa [zero_add, sub_zero] at hsum
  obtain ⟨m, hm⟩ := (hreg t ht).2.1
  have hB_lim1 : ∃ L ≤ (0 : ℝ), Tendsto B (nhdsWithin 1 (Iio 1)) (nhds L) := by
    set E1 := Real.exp (carlemanWeight α T s h 1 t / 2)
    refine ⟨c₁ * (E1 * m) ^ 2, ?_, ?_⟩
    · have hc1_neg : c₁ ≤ 0 := by
        dsimp only [c₁]
        have : 0 ≤ s / (2 * (2 - α) * carlemanTheta T h t) :=
          div_nonneg hs.1.le (mul_nonneg (mul_nonneg (by norm_num) h2α.le) hθ_pos.le)
        linarith
      exact mul_nonpos_of_nonpos_of_nonneg hc1_neg (sq_nonneg _)
    have hsub1 : nhdsWithin (1 : ℝ) (Iio 1) ≤ nhdsWithin 1 (Icc 0 1) :=
      nhdsWithin_le_iff.mpr
        (Filter.mem_of_superset (Ioo_mem_nhdsLT zero_lt_one) Ioo_subset_Icc_self)
    have hE_cont := continuousOn_expHalfWeight T s h t hα
    have hE_tend : Tendsto (fun x ↦ Real.exp (carlemanWeight α T s h x t / 2))
        (nhdsWithin 1 (Iio 1)) (nhds E1) :=
      (hE_cont.continuousWithinAt ⟨zero_le_one, le_rfl⟩).mono_left hsub1
    have hu_cont : ContinuousOn (u t) (Icc 0 1) := by
      have h := hdom_u.1.1.2.1.continuousOn; rwa [uIcc_of_le zero_le_one] at h
    have hu_tend : Tendsto (u t) (nhdsWithin 1 (Iio 1)) (nhds 0) := by
      rw [← hdom_u.1.1.2.2.2]
      exact (hu_cont.continuousWithinAt ⟨zero_le_one, le_rfl⟩).mono_left hsub1
    have hw_tend : Tendsto w (nhdsWithin 1 (Iio 1)) (nhds 0) := by
      have h := hE_tend.mul hu_tend
      rwa [mul_zero] at h
    have hx1α_tend : Tendsto (fun x : ℝ ↦ x ^ (1 - α)) (nhdsWithin 1 (Iio 1)) (nhds 1) := by
      have h := ((Real.continuous_rpow_const h1α.le).tendsto (1 : ℝ)).mono_left
        (nhdsWithin_le_nhds (s := Iio 1))
      rwa [Real.one_rpow] at h
    have hdw_tend : Tendsto (deriv w) (nhdsWithin 1 (Iio 1)) (nhds (E1 * m)) := by
      have hlim := (hE_tend.mul hm).add
        ((((tendsto_const_nhds (x := c)).mul hx1α_tend).mul hE_tend).mul hu_tend)
      rw [mul_zero, add_zero] at hlim
      refine Tendsto.congr' ?_ hlim
      filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with x hx
      obtain ⟨hd_u, _⟩ := hasDerivAt_of_memH2Alpha hdom_u.1 hx
      have hd_E := hasDerivAt_expHalfWeight_space (s := s) hα hx.1 hθ
      exact (((hd_E.mul hd_u.hasDerivAt).congr_deriv (by ring)).deriv).symm
    have hxα_tend : Tendsto (fun x : ℝ ↦ x ^ α) (nhdsWithin 1 (Iio 1)) (nhds 1) := by
      have h := ((Real.continuous_rpow_const hα.1.le).tendsto (1 : ℝ)).mono_left
        (nhdsWithin_le_nhds (s := Iio 1))
      rwa [Real.one_rpow] at h
    have hgw_tend : Tendsto gw (nhdsWithin 1 (Iio 1)) (nhds (E1 * m)) := by
      have hlim := hxα_tend.mul hdw_tend
      rw [one_mul] at hlim
      refine Tendsto.congr' ?_ hlim
      filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with x hx
      exact (hgw_eq x hx).symm
    have hx3α_tend : Tendsto (fun x : ℝ ↦ x ^ (3 - α)) (nhdsWithin 1 (Iio 1)) (nhds 1) := by
      have h := ((Real.continuous_rpow_const h3α.le).tendsto (1 : ℝ)).mono_left
        (nhdsWithin_le_nhds (s := Iio 1))
      rwa [Real.one_rpow] at h
    have ht1 : Tendsto (fun x ↦ c₁ * x ^ (1 - α) * gw x ^ 2) (nhdsWithin 1 (Iio 1))
        (nhds (c₁ * (E1 * m) ^ 2)) := by
      have h := ((tendsto_const_nhds (x := c₁)).mul hx1α_tend).mul (hgw_tend.pow 2)
      rwa [mul_one] at h
    have ht2 : Tendsto (fun x ↦ c₁ * gw x * w x) (nhdsWithin 1 (Iio 1)) (nhds 0) := by
      have h := ((tendsto_const_nhds (x := c₁)).mul hgw_tend).mul hw_tend
      rwa [mul_zero] at h
    have ht3 : Tendsto (fun x ↦ c₁ * c₂ * x ^ (3 - α) * w x ^ 2)
        (nhdsWithin 1 (Iio 1)) (nhds 0) := by
      have h := ((tendsto_const_nhds (x := c₁ * c₂)).mul hx3α_tend).mul (hw_tend.pow 2)
      rwa [zero_pow two_ne_zero, mul_zero] at h
    have hsum := (ht1.add ht2).sub ht3
    rwa [add_zero, sub_zero] at hsum
  obtain ⟨L, hL_nonpos, hB_lim1'⟩ := hB_lim1
  let F : ℝ → ℝ := fun y ↦ ∫ x in (0 : ℝ)..y, (lhs_fn x - rhs_fn x)
  have hF_cont : ContinuousOn F (Icc 0 1) := by
    have h := ((hint_lhs.sub hint_rhs).absolutelyContinuousOnInterval_intervalIntegral
      (c := 0) (by simp)).continuousOn
    rwa [uIcc_of_le zero_le_one] at h
  let seq_a : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 3)
  let seq_b : ℕ → ℝ := fun n ↦ 1 - 1 / ((n : ℝ) + 3)
  have ha_pos : ∀ n : ℕ, 0 < seq_a n := fun n ↦ by dsimp only [seq_a]; positivity
  have hab_lt : ∀ n : ℕ, seq_a n < seq_b n := fun n ↦ by
    dsimp only [seq_a, seq_b]
    have h1 : 1 / ((n : ℝ) + 3) ≤ 1 / 3 := by
      gcongr; linarith [Nat.cast_nonneg (α := ℝ) n]
    linarith
  have hb_lt1 : ∀ n : ℕ, seq_b n < 1 := fun n ↦ by
    dsimp only [seq_b]; have := ha_pos n; dsimp only [seq_a] at this; linarith
  have hseq_a_tend0 : Tendsto seq_a atTop (nhds 0) := by
    have h1 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 2)
    refine h1.congr fun n ↦ ?_
    dsimp only [Function.comp_apply, seq_a]; push_cast; ring
  have ha_tend : Tendsto seq_a atTop (nhdsWithin 0 (Ioo 0 1)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hseq_a_tend0
      (Eventually.of_forall fun n ↦ ⟨ha_pos n, (hab_lt n).trans (hb_lt1 n)⟩)
  have hb_tend : Tendsto seq_b atTop (nhdsWithin 1 (Ioo 0 1)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
      (Eventually.of_forall fun n ↦ ⟨(ha_pos n).trans (hab_lt n), hb_lt1 n⟩)
    have h := (tendsto_const_nhds (x := (1 : ℝ))).sub hseq_a_tend0
    rwa [sub_zero] at h
  have hF_tend : Tendsto (fun n ↦ F (seq_b n) - F (seq_a n)) atTop (nhds (F 1 - F 0)) := by
    have hFb := (hF_cont.continuousWithinAt ⟨zero_le_one, le_rfl⟩).tendsto.comp
      (tendsto_nhdsWithin_mono_right Ioo_subset_Icc_self hb_tend)
    have hFa := (hF_cont.continuousWithinAt ⟨le_rfl, zero_le_one⟩).tendsto.comp
      (tendsto_nhdsWithin_mono_right Ioo_subset_Icc_self ha_tend)
    exact hFb.sub hFa
  have hB_tend : Tendsto (fun n ↦ B (seq_b n) - B (seq_a n)) atTop
      (nhds (L - (-((β₀ / β₁) * (s / (2 * (2 - α) * carlemanTheta T h t)) * w 0 ^ 2)))) :=
    (hB_lim1'.comp (tendsto_nhdsWithin_mono_right Ioo_subset_Iio_self hb_tend)).sub
      (hB_lim0.comp (tendsto_nhdsWithin_mono_right Ioo_subset_Ioi_self ha_tend))
  have hseq_eq : ∀ n : ℕ, F (seq_b n) - F (seq_a n) = B (seq_b n) - B (seq_a n) := by
    intro n
    have ha_mem : seq_a n ∈ uIcc (0 : ℝ) 1 := by
      rw [uIcc_of_le zero_le_one]
      exact ⟨(ha_pos n).le, (hab_lt n).le.trans (hb_lt1 n).le⟩
    have hb_mem : seq_b n ∈ uIcc (0 : ℝ) 1 := by
      rw [uIcc_of_le zero_le_one]
      exact ⟨(ha_pos n).le.trans (hab_lt n).le, (hb_lt1 n).le⟩
    have hadj := intervalIntegral.integral_add_adjacent_intervals
      ((hint_lhs.sub hint_rhs).mono_set (uIcc_subset_uIcc left_mem_uIcc ha_mem))
      ((hint_lhs.sub hint_rhs).mono_set (uIcc_subset_uIcc ha_mem hb_mem))
    have hsub_F : F (seq_b n) - F (seq_a n) = ∫ x in seq_a n..seq_b n, (lhs_fn x - rhs_fn x) := by
      dsimp only [F]; linarith
    rw [hsub_F, intervalIntegral.integral_sub
      (hint_lhs.mono_set (uIcc_subset_uIcc ha_mem hb_mem))
      (hint_rhs.mono_set (uIcc_subset_uIcc ha_mem hb_mem))]
    exact hftc_ab (seq_a n) (seq_b n) (ha_pos n) (hab_lt n).le (hb_lt1 n)
  have hlim_eq : F 1 - F 0 =
      L - (-((β₀ / β₁) * (s / (2 * (2 - α) * carlemanTheta T h t)) * w 0 ^ 2)) :=
    tendsto_nhds_unique hF_tend (hB_tend.congr fun n ↦ (hseq_eq n).symm)
  have hF0 : F 0 = 0 := intervalIntegral.integral_same
  have hF1 : F 1 = (∫ x in (0 : ℝ)..1, lhs_fn x) - ∫ x in (0 : ℝ)..1, rhs_fn x :=
    intervalIntegral.integral_sub hint_lhs hint_rhs
  have hrhs_split : (∫ x in (0 : ℝ)..1, rhs_fn x) =
      (s / (2 * carlemanTheta T h t)) * (∫ x in (0 : ℝ)..1, x ^ α * deriv w x ^ 2) +
        (s * (4 - s) ^ 2 / (32 * (2 - α) ^ 2 * carlemanTheta T h t ^ 3)) *
          (∫ x in (0 : ℝ)..1, x ^ (2 - α) * w x ^ 2) := by
    have hint1 : IntervalIntegrable (fun x ↦
        (s / (2 * carlemanTheta T h t)) * (x ^ α * deriv w x ^ 2)) volume 0 1 := by
      rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]
      have hsq := hw_dom.1.1.2.2.1.integrable_sq
      refine IntegrableOn.congr_fun (hsq.const_mul (s / (2 * carlemanTheta T h t)))
        (fun x hx ↦ ?_) measurableSet_Ioo
      have hrpow : (x ^ (α / 2)) ^ 2 = x ^ α := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hx.1.le]; congr 1; push_cast; ring
      calc (s / (2 * carlemanTheta T h t)) * (x ^ (α / 2) * deriv w x) ^ 2
          = (s / (2 * carlemanTheta T h t)) * ((x ^ (α / 2)) ^ 2 * deriv w x ^ 2) := by ring
        _ = (s / (2 * carlemanTheta T h t)) * (x ^ α * deriv w x ^ 2) := by rw [hrpow]
    have hint2 : IntervalIntegrable (fun x ↦
        (s * (4 - s) ^ 2 / (32 * (2 - α) ^ 2 * carlemanTheta T h t ^ 3)) *
          (x ^ (2 - α) * w x ^ 2)) volume 0 1 := by
      have hcont : ContinuousOn (fun x ↦
          (s * (4 - s) ^ 2 / (32 * (2 - α) ^ 2 * carlemanTheta T h t ^ 3)) *
            (x ^ (2 - α) * w x ^ 2)) (uIcc 0 1) := by
        rw [uIcc_of_le zero_le_one]
        exact continuousOn_const.mul
          ((continuous_id.rpow_const fun _ ↦ Or.inr h2α.le).continuousOn.mul (hw_cont.pow 2))
      exact hcont.intervalIntegrable
    dsimp only [rhs_fn]
    rw [intervalIntegral.integral_add hint1 hint2,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  have hlhs_split : (∫ x in (0 : ℝ)..1, lhs_fn x) =
      -2 * (∫ x in (0 : ℝ)..1, carlemanSymOp α T s h t w x * carlemanSkewOp α T s h t w x) -
        (∫ x in (0 : ℝ)..1, deriv (fun r ↦ carlemanPot α T s h x r) t * w x ^ 2) := by
    have hSw_lp := memLp_carlemanSymOp_conjState (s := s) hα hθ hdom_u
    have hAw_lp := memLp_carlemanSkewOp_conjState (s := s) hα hθ hdom_u
    have h1 : IntervalIntegrable (fun x ↦ -2 * (carlemanSymOp α T s h t w x *
        carlemanSkewOp α T s h t w x)) volume 0 1 := by
      rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]
      exact (hSw_lp.integrable_mul hAw_lp).const_mul (-2)
    have h2 : IntervalIntegrable (fun x ↦ deriv (fun r ↦ carlemanPot α T s h x r) t *
        w x ^ 2) volume 0 1 := by
      have hcont : ContinuousOn (fun x ↦
          -(s * (4 - s) / (8 * (2 - α) ^ 2 * carlemanTheta T h t ^ 3)) *
            x ^ (2 - α) * w x ^ 2) (Icc 0 1) :=
        (continuousOn_const.mul
          (continuous_id.rpow_const fun _ ↦ Or.inr h2α.le).continuousOn).mul (hw_cont.pow 2)
      rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]
      refine (hcont.integrableOn_Icc.mono_set Ioo_subset_Icc_self).congr_fun (fun x hx ↦ ?_)
        measurableSet_Ioo
      rw [(hasDerivAt_carlemanPot_time (s := s) hα hx.1 hh.1 ht.2.le).deriv]
    dsimp only [lhs_fn]
    rw [intervalIntegral.integral_sub h1 h2, intervalIntegral.integral_const_mul]
  rw [carlemanQuadBound_def]
  linarith

/-- Differentiability and differential inequality for $D_w(t)$ (`Steps 2–4`, equation
`\eqref{eq28}`, lines 320–490): $D_w'(t) \le -2 S_w^2(t) + \mathcal{Q} w(t)$ for all
$t \in (0, T)$. -/
theorem deriv_carlemanConjDirichlet_le {α β₀ β₁ T s h t : ℝ}
    (hα : IsDegeneracyRate α) (hβ₁ : β₁ ≠ 0) (hs : s ∈ Ioo 0 1) (hh : h ∈ Ioc 0 1)
    {u₀ : L2Unit} {u : ℝ → ℝ → ℝ} (hsol : IsClassicalDegenerateRobinSol α β₀ β₁ T u₀ u)
    (ht : t ∈ Ioo 0 T) :
    HasDerivAt (carlemanConjDirichlet α T s h u) (deriv (carlemanConjDirichlet α T s h u) t) t ∧
      deriv (carlemanConjDirichlet α T s h u) t ≤
        -2 * carlemanSymOpNormSq α T s h u t +
          carlemanQuadBound α β₀ β₁ T s h t (carlemanConjState α T s h u t) := by
  have hθ : carlemanTheta T h t ≠ 0 := (carlemanTheta_pos hh.1 ht.2.le).ne'
  have h1α : 0 < 1 - α := by linarith [hα.2]
  have h2α : 0 < 2 - α := by linarith [hα.2]
  have ⟨_, _, _, _, _, _, hdom, _, hreg, hint_reg⟩ := hsol
  have ht_ioc : t ∈ Ioc 0 T := ⟨ht.1, ht.2.le⟩
  have hdom_u := hdom t ht_ioc
  have hw_dom := memDegenerateRobinDomain_carlemanConjState (s := s) hα hθ hdom_u
  have hwt_dom := memDegenerateRobinDomain_deriv_carlemanConjState (s := s) hα hθ hsol ht
  set w : ℝ → ℝ := carlemanConjState α T s h u t
  set wt : ℝ → ℝ := fun x ↦ deriv (fun r ↦ carlemanConjState α T s h u r x) t
  set gw := hw_dom.1.2.choose
  obtain ⟨hgw_ac, hgw_eq, _⟩ := hw_dom.1.2.choose_spec
  have hgw_cont : ContinuousOn gw (Icc 0 1) := by
    have h := hgw_ac.continuousOn; rwa [uIcc_of_le zero_le_one] at h
  have hgw0 : gw 0 = (β₀ / β₁) * w 0 := by
    have hflux := robinBoundaryFlux_eq_of_eqOn hgw_cont hgw_eq
    have h0 := hw_dom.2
    rw [hflux, sub_eq_zero] at h0
    rw [div_mul_eq_mul_div, eq_div_iff hβ₁]
    linarith
  have hDw_eq_on : ∀ r ∈ Ioo 0 T,
      carlemanConjDirichlet α T s h u r =
        (β₀ / β₁) * carlemanConjState α T s h u r 0 ^ 2 +
          (∫ x in (0 : ℝ)..1,
            x ^ α * deriv (carlemanConjState α T s h u r) x ^ 2) -
          (∫ x in (0 : ℝ)..1,
            carlemanPot α T s h x r * carlemanConjState α T s h u r x ^ 2) := by
    intro r hr
    have hθr : carlemanTheta T h r ≠ 0 := (carlemanTheta_pos hh.1 hr.2.le).ne'
    have hwr_dom := memDegenerateRobinDomain_carlemanConjState (s := s) hα hθr
      (hdom r ⟨hr.1, hr.2.le⟩)
    have hinv := inv_theta_mul_neg_integral_carlemanSymOp_eq (s := s) hα hβ₁ hθr hwr_dom
    have h1 : (1 / carlemanTheta T h r) * carlemanConjDirichlet α T s h u r =
        (1 / carlemanTheta T h r) *
          ((β₀ / β₁) * carlemanConjState α T s h u r 0 ^ 2 +
            (∫ x in (0 : ℝ)..1,
              x ^ α * deriv (carlemanConjState α T s h u r) x ^ 2) -
            (∫ x in (0 : ℝ)..1,
              carlemanPot α T s h x r * carlemanConjState α T s h u r x ^ 2)) := by
      rw [carlemanConjDirichlet_def]
      rw [hinv]
      have hpot_int : (∫ x in (0 : ℝ)..1,
          carlemanPot α T s h x r * carlemanConjState α T s h u r x ^ 2) =
          -(s * (4 - s) / (16 * (2 - α) ^ 2 * carlemanTheta T h r ^ 2)) *
            ∫ x in (0 : ℝ)..1, x ^ (2 - α) * carlemanConjState α T s h u r x ^ 2 := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun x hx ↦ ?_)
        rw [uIoc_of_le zero_le_one] at hx
        rw [carlemanPot_eq hα hx.1 hθr]; ring
      rw [hpot_int]
      field_simp [h2α.ne', hθr]; ring
    exact mul_left_cancel₀ (one_div_ne_zero hθr) h1
  have hd_w0 : HasDerivAt (fun r ↦ (β₀ / β₁) * carlemanConjState α T s h u r 0 ^ 2)
      ((β₀ / β₁) * (2 * wt 0 * w 0)) t := by
    have hd0 := hasDerivAt_carlemanConjState_time (s := s) hθ hsol ht ⟨le_rfl, zero_le_one⟩
    refine (((hd0.mul hd0).const_mul (β₀ / β₁)).congr_of_eventuallyEq
      (Eventually.of_forall fun r ↦ ?_)).congr_deriv ?_
    · dsimp only [Pi.mul_apply]; ring
    · dsimp only [w, wt]; rw [← hd0.deriv]; ring
  have hd_grad_raw := ((hint_reg s hs h hh).2.2 t ht).2.1
  have hd_pot_raw := ((hint_reg s hs h hh).2.2 t ht).2.2
  have hd_sum := (hd_w0.add hd_grad_raw).sub hd_pot_raw
  have hd_Dw : HasDerivAt (carlemanConjDirichlet α T s h u)
      ((β₀ / β₁) * (2 * wt 0 * w 0) +
        (∫ x in (0 : ℝ)..1, deriv (fun r ↦
          x ^ α * deriv (fun y ↦
            Real.exp (s * (-(1 / (2 * (2 - α) ^ 2)) * y ^ (2 - α) / (T - r + h)) / 2) *
              u r y) x ^ 2) t) -
        (∫ x in (0 : ℝ)..1, deriv (fun r ↦
          ((1 / 2) * (s * (-(1 / (2 * (2 - α) ^ 2)) * x ^ (2 - α)) / (T - r + h) ^ 2) +
            (1 / 4) * x ^ α *
              (s * (-(1 / (2 * (2 - α))) * x ^ (1 - α)) / (T - r + h)) ^ 2) *
          (Real.exp (s * (-(1 / (2 * (2 - α) ^ 2)) * x ^ (2 - α) / (T - r + h)) / 2) *
            u r x) ^ 2) t)) t := by
    refine hd_sum.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioo.mem_nhds ht] with r hr
    exact hDw_eq_on r hr
  refine ⟨hd_Dw.deriv ▸ hd_Dw, ?_⟩
  rw [hd_Dw.deriv]
  set E : ℝ → ℝ := fun x ↦ Real.exp (carlemanWeight α T s h x t / 2)
  set c : ℝ := -(s / (4 * (2 - α) * carlemanTheta T h t))
  have hgrad_congr : (∫ x in (0 : ℝ)..1, deriv (fun r ↦
      x ^ α * deriv (fun y ↦
        Real.exp (s * (-(1 / (2 * (2 - α) ^ 2)) * y ^ (2 - α) / (T - r + h)) / 2) *
          u r y) x ^ 2) t) =
      ∫ x in (0 : ℝ)..1, 2 * (gw x * deriv wt x) := by
    refine intervalIntegral.integral_congr_uIoo ?_
    rw [uIoo_of_le zero_le_one]
    intro x hx
    have hx_pos : 0 < x := hx.1
    have hdw_rx : ∀ r ∈ Ioo 0 T,
        deriv (carlemanConjState α T s h u r) x =
          Real.exp (carlemanWeight α T s h x r / 2) * deriv (u r) x +
            (-(s / (4 * (2 - α) * carlemanTheta T h r))) * x ^ (1 - α) *
              Real.exp (carlemanWeight α T s h x r / 2) * u r x := by
      intro r hr
      have hθr : carlemanTheta T h r ≠ 0 := (carlemanTheta_pos hh.1 hr.2.le).ne'
      obtain ⟨hd_ur, _⟩ := hasDerivAt_of_memH2Alpha (hdom r ⟨hr.1, hr.2.le⟩).1 hx
      have hd_Er := hasDerivAt_expHalfWeight_space (s := s) hα hx_pos hθr
      exact ((hd_Er.mul hd_ur.hasDerivAt).congr_deriv (by ring)).deriv
    have hd_ux_t := ((hreg t ht).2.2.2.1 x hx).1.hasDerivAt
    have hux_comm := ((hreg t ht).2.2.2.1 x hx).2
    have hd_u_t := ((hreg t ht).2.2.1 x (Ioo_subset_Icc_self hx)).hasDerivAt
    have hd_Et := (hasDerivAt_halfWeight_time (α := α) (s := s) (x := x) hθ).exp
    have hd_cr : HasDerivAt (fun r ↦ -(s / (4 * (2 - α) * carlemanTheta T h r)))
        (-(s / (4 * (2 - α) * carlemanTheta T h t ^ 2))) t := by
      have hd_inv : HasDerivAt (fun r ↦ (carlemanTheta T h r)⁻¹)
          (-(-1) / carlemanTheta T h t ^ 2) t :=
        (hasDerivAt_carlemanTheta T h t).inv hθ
      have h1 : HasDerivAt (fun r ↦ -(s / (4 * (2 - α))) * (carlemanTheta T h r)⁻¹)
          (-(s / (4 * (2 - α))) * (-(-1) / carlemanTheta T h t ^ 2)) t :=
        hd_inv.const_mul (-(s / (4 * (2 - α))))
      refine (h1.congr_of_eventuallyEq (Eventually.of_forall fun r ↦ ?_)).congr_deriv ?_
      · simp only [div_eq_mul_inv, mul_inv]; ring
      · simp only [div_eq_mul_inv, mul_inv]; ring
    have hd_dwx_r : HasDerivAt (fun r ↦ deriv (carlemanConjState α T s h u r) x)
        (((1 / 2) * (s * carlemanPhiSpace α x / carlemanTheta T h t ^ 2) * E x) * deriv (u t) x +
          E x * deriv (fun r ↦ deriv (u r) x) t +
          ((-(s / (4 * (2 - α) * carlemanTheta T h t ^ 2))) * x ^ (1 - α) * E x * u t x +
            c * x ^ (1 - α) *
              ((1 / 2) * (s * carlemanPhiSpace α x / carlemanTheta T h t ^ 2) * E x) * u t x +
            c * x ^ (1 - α) * E x * deriv (fun r ↦ u r x) t)) t := by
      have hpart1 := hd_Et.mul hd_ux_t
      have hpart2 := ((hd_cr.const_mul (x ^ (1 - α))).mul hd_Et).mul hd_u_t
      refine ((hpart1.add hpart2).congr_of_eventuallyEq ?_).congr_deriv (by
        dsimp only [Pi.mul_apply, E, c]; ring)
      filter_upwards [isOpen_Ioo.mem_nhds ht] with r hr
      dsimp only [Pi.add_apply, Pi.mul_apply]
      rw [hdw_rx r hr]; ring
    have hwt_on : EqOn wt
        (fun y ↦ (1 / 2) * (s * carlemanPhiSpace α y / carlemanTheta T h t ^ 2) *
            carlemanConjState α T s h u t y +
          Real.exp (carlemanWeight α T s h y t / 2) * deriv (fun r ↦ u r y) t) (Ioo 0 1) :=
      fun y hy ↦
        (hasDerivAt_carlemanConjState_time (s := s) hθ hsol ht (Ioo_subset_Icc_self hy)).deriv
    have hd_φy : HasDerivAt (fun y ↦ (1 / 2) * (s * carlemanPhiSpace α y / carlemanTheta T h t ^ 2))
        (-(s / (4 * (2 - α) * carlemanTheta T h t ^ 2)) * x ^ (1 - α)) x := by
      have hd := (((hasDerivAt_carlemanPhiSpace hα hx_pos).div_const
        (carlemanTheta T h t ^ 2)).const_mul s).const_mul (1 / 2)
      refine (hd.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ by ring)).congr_deriv ?_
      field_simp [h2α.ne', hθ]; ring
    have hd_w_x : HasDerivAt w
        (c * x ^ (1 - α) * E x * u t x + E x * deriv (u t) x) x := by
      obtain ⟨hd_u, _⟩ := hasDerivAt_of_memH2Alpha hdom_u.1 hx
      exact (hasDerivAt_expHalfWeight_space (s := s) hα hx_pos hθ).mul hd_u.hasDerivAt
    have hd_ut_x : DifferentiableAt ℝ (fun y ↦ deriv (fun r ↦ u r y) t) x := by
      obtain ⟨hd, _⟩ := hasDerivAt_of_memH2Alpha (hreg t ht).2.2.2.2.1 hx
      exact hd
    have hd_E_x := hasDerivAt_expHalfWeight_space (s := s) hα hx_pos hθ
    have hd_wt_x : HasDerivAt wt
        ((-(s / (4 * (2 - α) * carlemanTheta T h t ^ 2)) * x ^ (1 - α)) * w x +
          ((1 / 2) * (s * carlemanPhiSpace α x / carlemanTheta T h t ^ 2)) *
            (c * x ^ (1 - α) * E x * u t x + E x * deriv (u t) x) +
          (c * x ^ (1 - α) * E x * deriv (fun r ↦ u r x) t +
            E x * deriv (fun y ↦ deriv (fun r ↦ u r y) t) x)) x := by
      have h1 := (hd_φy.mul hd_w_x).add (hd_E_x.mul hd_ut_x.hasDerivAt)
      exact h1.congr_of_eventuallyEq (hwt_on.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hx))
    have hd_comm_w : deriv (fun r ↦ deriv (carlemanConjState α T s h u r) x) t = deriv wt x := by
      rw [hd_dwx_r.deriv, hd_wt_x.deriv, hux_comm]
      dsimp only [w, E]; simp only [carlemanConjState_apply]; ring
    have hfun_eq_x : (fun r ↦ x ^ α * deriv (fun y ↦
        Real.exp (s * (-(1 / (2 * (2 - α) ^ 2)) * y ^ (2 - α) / (T - r + h)) / 2) * u r y) x ^ 2) =
        fun r ↦ x ^ α * deriv (carlemanConjState α T s h u r) x ^ 2 := rfl
    dsimp only
    rw [hfun_eq_x]
    have hd_sq := ((hd_dwx_r.mul hd_dwx_r).const_mul (x ^ α)).deriv
    dsimp only [Pi.mul_apply, gw] at hd_sq ⊢
    simp only [sq]
    rw [hd_sq, ← hd_dwx_r.deriv, hd_comm_w, hgw_eq x hx]
    dsimp only [w]
    ring
  have hibp := hgw_ac.integral_mul_deriv_eq_deriv_mul hwt_dom.1.1.2.1
  change ∫ x in (0 : ℝ)..1, gw x * deriv wt x =
    gw 1 * wt 1 - gw 0 * wt 0 - ∫ x in (0 : ℝ)..1, deriv gw x * wt x at hibp
  rw [hwt_dom.1.1.2.2.2, mul_zero, zero_sub, hgw0] at hibp
  have hint_gw_dwt : IntervalIntegrable (fun x ↦ gw x * deriv wt x) volume 0 1 :=
    hwt_dom.1.1.2.1.intervalIntegrable_deriv.continuousOn_mul hgw_ac.continuousOn
  have hint_dgw_wt : IntervalIntegrable (fun x ↦ deriv gw x * wt x) volume 0 1 :=
    hgw_ac.intervalIntegrable_deriv.mul_continuousOn hwt_dom.1.1.2.1.continuousOn
  have hgrad_ibp : (∫ x in (0 : ℝ)..1, 2 * (gw x * deriv wt x)) =
      -2 * ((β₀ / β₁) * w 0 * wt 0) -
        2 * ∫ x in (0 : ℝ)..1, degenerateRobinOp α w x * wt x := by
    rw [intervalIntegral.integral_const_mul, hibp]
    have hdgw_eq : (∫ x in (0 : ℝ)..1, deriv gw x * wt x) =
        ∫ x in (0 : ℝ)..1, degenerateRobinOp α w x * wt x := by
      refine intervalIntegral.integral_congr_uIoo ?_
      rw [uIoo_of_le zero_le_one]
      intro x hx
      dsimp only
      rw [degenerateRobinOp_eq_deriv_of_eqOn hgw_eq hx]
    rw [hdgw_eq]
    ring
  have hpot_congr : (∫ x in (0 : ℝ)..1, deriv (fun r ↦
      ((1 / 2) * (s * (-(1 / (2 * (2 - α) ^ 2)) * x ^ (2 - α)) / (T - r + h) ^ 2) +
        (1 / 4) * x ^ α *
          (s * (-(1 / (2 * (2 - α))) * x ^ (1 - α)) / (T - r + h)) ^ 2) *
      (Real.exp (s * (-(1 / (2 * (2 - α) ^ 2)) * x ^ (2 - α) / (T - r + h)) / 2) *
        u r x) ^ 2) t) =
      (∫ x in (0 : ℝ)..1, deriv (fun r ↦ carlemanPot α T s h x r) t * w x ^ 2) +
        2 * ∫ x in (0 : ℝ)..1, carlemanPot α T s h x t * w x * wt x := by
    have hpot_x_diff : ∀ x ∈ Ioo (0 : ℝ) 1,
        DifferentiableAt ℝ (fun r ↦ carlemanPot α T s h x r) t := fun x hx ↦
      (hasDerivAt_carlemanPot_time (s := s) hα hx.1 hh.1 ht.2.le).differentiableAt
    have hw_cont : ContinuousOn w (Icc 0 1) := by
      have h := hw_dom.1.1.2.1.continuousOn; rwa [uIcc_of_le zero_le_one] at h
    have hwt_cont : ContinuousOn wt (Icc 0 1) := by
      have h := hwt_dom.1.1.2.1.continuousOn; rwa [uIcc_of_le zero_le_one] at h
    have hint_p1 : IntervalIntegrable (fun x ↦
        deriv (fun r ↦ carlemanPot α T s h x r) t * w x ^ 2) volume 0 1 := by
      have hcont : ContinuousOn (fun x ↦
          -(s * (4 - s) / (8 * (2 - α) ^ 2 * carlemanTheta T h t ^ 3)) *
            x ^ (2 - α) * w x ^ 2) (Icc 0 1) :=
        (continuousOn_const.mul
          (continuous_id.rpow_const fun _ ↦ Or.inr h2α.le).continuousOn).mul (hw_cont.pow 2)
      rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]
      refine (hcont.integrableOn_Icc.mono_set Ioo_subset_Icc_self).congr_fun (fun x hx ↦ ?_)
        measurableSet_Ioo
      rw [(hasDerivAt_carlemanPot_time (s := s) hα hx.1 hh.1 ht.2.le).deriv]
    have hint_p2 : IntervalIntegrable (fun x ↦
        2 * (carlemanPot α T s h x t * w x * wt x)) volume 0 1 := by
      have hpot_cont : ContinuousOn (fun x ↦ carlemanPot α T s h x t) (Icc 0 1) := by
        have heq : EqOn (fun x ↦ carlemanPot α T s h x t)
            (fun x ↦ -(s * (4 - s) / (16 * (2 - α) ^ 2 * carlemanTheta T h t ^ 2)) *
              x ^ (2 - α)) (Icc 0 1) := by
          intro x hx
          rcases eq_or_lt_of_le hx.1 with rfl | hx_pos
          · simp only [carlemanPot_apply, carlemanPhiSpace_apply]
            rw [Real.zero_rpow h2α.ne', Real.zero_rpow h1α.ne']; ring
          · exact carlemanPot_eq hα hx_pos hθ
        exact ContinuousOn.congr
          (continuousOn_const.mul (continuous_id.rpow_const fun _ ↦ Or.inr h2α.le).continuousOn)
          heq
      have hcont : ContinuousOn (fun x ↦
          2 * (carlemanPot α T s h x t * w x * wt x)) (uIcc 0 1) := by
        rw [uIcc_of_le zero_le_one]
        exact continuousOn_const.mul ((hpot_cont.mul hw_cont).mul hwt_cont)
      exact hcont.intervalIntegrable
    have hcongr : (∫ x in (0 : ℝ)..1, deriv (fun r ↦
        ((1 / 2) * (s * (-(1 / (2 * (2 - α) ^ 2)) * x ^ (2 - α)) / (T - r + h) ^ 2) +
          (1 / 4) * x ^ α *
            (s * (-(1 / (2 * (2 - α))) * x ^ (1 - α)) / (T - r + h)) ^ 2) *
        (Real.exp (s * (-(1 / (2 * (2 - α) ^ 2)) * x ^ (2 - α) / (T - r + h)) / 2) *
          u r x) ^ 2) t) =
        ∫ x in (0 : ℝ)..1,
          (deriv (fun r ↦ carlemanPot α T s h x r) t * w x ^ 2 +
            2 * (carlemanPot α T s h x t * w x * wt x)) := by
      refine intervalIntegral.integral_congr_uIoo ?_
      rw [uIoo_of_le zero_le_one]
      intro x hx
      dsimp only
      have hfun_x : (fun r ↦
          ((1 / 2) * (s * (-(1 / (2 * (2 - α) ^ 2)) * x ^ (2 - α)) / (T - r + h) ^ 2) +
            (1 / 4) * x ^ α *
              (s * (-(1 / (2 * (2 - α))) * x ^ (1 - α)) / (T - r + h)) ^ 2) *
          (Real.exp (s * (-(1 / (2 * (2 - α) ^ 2)) * x ^ (2 - α) / (T - r + h)) / 2) *
            u r x) ^ 2) =
          fun r ↦ carlemanPot α T s h x r * carlemanConjState α T s h u r x ^ 2 := rfl
      rw [hfun_x]
      have hd_w := hasDerivAt_carlemanConjState_time (s := s) hθ hsol ht (Ioo_subset_Icc_self hx)
      have hd_mul := ((hpot_x_diff x hx).hasDerivAt.mul (hd_w.mul hd_w)).deriv
      change deriv (fun r ↦ carlemanPot α T s h x r *
        (carlemanConjState α T s h u r x * carlemanConjState α T s h u r x)) t = _ at hd_mul
      simp only [sq]
      rw [hd_mul]
      dsimp only [Pi.mul_apply, w, wt]
      rw [← hd_w.deriv]
      ring
    rw [hcongr, intervalIntegral.integral_add hint_p1 hint_p2,
      intervalIntegral.integral_const_mul]
  have hSw_wt_split : (∫ x in (0 : ℝ)..1, degenerateRobinOp α w x * wt x) +
      (∫ x in (0 : ℝ)..1, carlemanPot α T s h x t * w x * wt x) =
      carlemanSymOpNormSq α T s h u t +
        ∫ x in (0 : ℝ)..1,
          carlemanSymOp α T s h t w x * carlemanSkewOp α T s h t w x := by
    have h1 : IntervalIntegrable (fun x ↦ degenerateRobinOp α w x * wt x) volume 0 1 := by
      have h := hint_dgw_wt
      rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one] at h ⊢
      refine h.congr_fun (fun x hx ↦ ?_) measurableSet_Ioo
      dsimp only [Pi.mul_apply]; rw [degenerateRobinOp_eq_deriv_of_eqOn hgw_eq hx]
    have h2 : IntervalIntegrable (fun x ↦ carlemanPot α T s h x t * w x * wt x) volume 0 1 := by
      have hw_cont : ContinuousOn w (Icc 0 1) := by
        have h := hw_dom.1.1.2.1.continuousOn; rwa [uIcc_of_le zero_le_one] at h
      have hwt_cont : ContinuousOn wt (Icc 0 1) := by
        have h := hwt_dom.1.1.2.1.continuousOn; rwa [uIcc_of_le zero_le_one] at h
      have hpot_cont : ContinuousOn (fun x ↦ carlemanPot α T s h x t) (Icc 0 1) := by
        have heq : EqOn (fun x ↦ carlemanPot α T s h x t)
            (fun x ↦ -(s * (4 - s) / (16 * (2 - α) ^ 2 * carlemanTheta T h t ^ 2)) *
              x ^ (2 - α)) (Icc 0 1) := by
          intro x hx
          rcases eq_or_lt_of_le hx.1 with rfl | hx_pos
          · simp only [carlemanPot_apply, carlemanPhiSpace_apply]
            rw [Real.zero_rpow h2α.ne', Real.zero_rpow h1α.ne']; ring
          · exact carlemanPot_eq hα hx_pos hθ
        exact ContinuousOn.congr
          (continuousOn_const.mul (continuous_id.rpow_const fun _ ↦ Or.inr h2α.le).continuousOn)
          heq
      have hcont : ContinuousOn (fun x ↦ carlemanPot α T s h x t * w x * wt x) (uIcc 0 1) := by
        rw [uIcc_of_le zero_le_one]
        exact (hpot_cont.mul hw_cont).mul hwt_cont
      exact hcont.intervalIntegrable
    rw [← intervalIntegral.integral_add h1 h2]
    have hSw_lp := memLp_carlemanSymOp_conjState (s := s) hα hθ hdom_u
    have hAw_lp := memLp_carlemanSkewOp_conjState (s := s) hα hθ hdom_u
    have h3 : IntervalIntegrable (fun x ↦ carlemanSymOp α T s h t w x ^ 2) volume 0 1 := by
      rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]
      exact IntegrableOn.congr_fun (hSw_lp.integrable_mul hSw_lp)
        (fun x _ ↦ by dsimp only [Pi.mul_apply]; ring) measurableSet_Ioo
    have h4 : IntervalIntegrable (fun x ↦
        carlemanSymOp α T s h t w x * carlemanSkewOp α T s h t w x) volume 0 1 := by
      rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]
      exact hSw_lp.integrable_mul hAw_lp
    have hcongr : (∫ x in (0 : ℝ)..1,
        (degenerateRobinOp α w x * wt x + carlemanPot α T s h x t * w x * wt x)) =
        ∫ x in (0 : ℝ)..1,
          (carlemanSymOp α T s h t w x ^ 2 +
            carlemanSymOp α T s h t w x * carlemanSkewOp α T s h t w x) := by
      refine intervalIntegral.integral_congr_uIoo ?_
      rw [uIoo_of_le zero_le_one]
      intro x hx
      dsimp only [wt, w]
      rw [deriv_carlemanConjState_eq hα hθ hsol ht hx]
      simp only [carlemanSymOp_apply]
      ring
    rw [hcongr, intervalIntegral.integral_add h3 h4]
    rfl
  have hcomm := carlemanCommutator_boundary_ge_neg_quadBound hα hβ₁ hs hh hsol ht
  rw [hgrad_congr, hgrad_ibp, hpot_congr]
  have hcancel : (β₀ / β₁) * (2 * wt 0 * w 0) +
      (-2 * ((β₀ / β₁) * w 0 * wt 0) - 2 * ∫ x in (0 : ℝ)..1, degenerateRobinOp α w x * wt x) -
      ((∫ x in (0 : ℝ)..1, deriv (fun r ↦ carlemanPot α T s h x r) t * w x ^ 2) +
        2 * ∫ x in (0 : ℝ)..1, carlemanPot α T s h x t * w x * wt x) =
      -2 * ((∫ x in (0 : ℝ)..1, degenerateRobinOp α w x * wt x) +
        (∫ x in (0 : ℝ)..1, carlemanPot α T s h x t * w x * wt x)) -
      (∫ x in (0 : ℝ)..1, deriv (fun r ↦ carlemanPot α T s h x r) t * w x ^ 2) := by ring
  rw [hcancel, hSw_wt_split]
  dsimp only [w] at hcomm ⊢
  linarith

end Papers.arxiv_2505_03663
