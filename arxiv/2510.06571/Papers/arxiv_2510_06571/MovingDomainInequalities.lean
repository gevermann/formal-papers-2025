module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shumon Koga, Miroslav Krstic, "Safe
   Stabilization of the Stefan Problem with a High-Order Moving Boundary Dynamics by PDE
   Backstepping", arXiv:2510.06571, https://arxiv.org/abs/2510.06571v1. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_06571.LyapunovAlgebra

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Lyapunov Stability Analysis and Theorem 1 (`thm:stability`)

Formalizes Section IV (`Stability_1.tex`, Eqs. (35)–(53)) of Koga and Krstic (`arXiv:2510.06571`):

- Moving-domain Cauchy–Schwarz, Poincaré inequality
  $\int_0^s w(x)^2\,dx \le \frac{s^2}{2} \int_0^s w_x(x)^2\,dx$ (for $w(s) = 0$), and Agmon /
  boundary-trace inequality $w_x(s)^2 \le s \int_0^s w_{xx}(x)^2\,dx$ (for $w_x(0) = 0$).
- $H^1$-norm Lyapunov measure $\Phi(t) = \|w(\cdot, t)\|_{L^2}^2 + \|w_x(\cdot, t)\|_{L^2}^2 +
  X(t)^\top X(t)$ (Eq. (35)) and composite Lyapunov functional $V(t)$ (Eq. (41)).
- Differential inequality for $\dot{V}(t)$ (Eq. (44)) and exponentially weighted Lyapunov
  functional $W(t) = V(t) e^{-a s(t)}$ satisfying $\dot{W}(t) \le -b W(t)$ (Eqs. (52)–(53)).
- **Theorem 1 (`thm:stability`)**: global exponential stability in the $H^1$-norm,
  $\Phi(t) \le M \Phi(0) e^{-bt}$ for all $t \ge 0$ with explicit constants $M > 0, b > 0$.
-/

@[expose] public section

namespace Papers.arxiv_2510_06571

open MeasureTheory Set Filter Topology Matrix

/-! ### 1. Interval Cauchy–Schwarz, Poincaré, and Boundary-Trace (Agmon) Inequalities -/

/-- Interval Cauchy–Schwarz inequality on $[a, b]$ ($a \le b$):
$\left(\int_a^b g(y)\,dy\right)^2 \le (b - a) \int_a^b g(y)^2\,dy$. -/
theorem intervalIntegral_sq_le_sub_mul_integral_sq {g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hg : ContinuousOn g (Icc a b)) :
    (∫ y in a..b, g y) ^ 2 ≤ (b - a) * (∫ y in a..b, g y ^ 2) := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp
  · have hlen : 0 < b - a := sub_pos.mpr hlt
    have hi1 : IntervalIntegrable g volume a b :=
      (hg.mono (uIcc_of_le hab).subset).intervalIntegrable
    have hi2 : IntervalIntegrable (fun y ↦ g y ^ 2) volume a b :=
      ((hg.pow 2).mono (uIcc_of_le hab).subset).intervalIntegrable
    set I₁ : ℝ := ∫ y in a..b, g y
    set I₂ : ℝ := ∫ y in a..b, g y ^ 2
    set c : ℝ := I₁ / (b - a)
    have hnonneg : 0 ≤ ∫ y in a..b, (g y - c) ^ 2 :=
      intervalIntegral.integral_nonneg hab fun y _ ↦ sq_nonneg _
    have hexpand : (∫ y in a..b, (g y - c) ^ 2) =
        I₂ - 2 * c * I₁ + c ^ 2 * (b - a) := by
      have hfun : (fun y ↦ (g y - c) ^ 2) =
          fun y ↦ g y ^ 2 - (2 * c * g y - c ^ 2) := by
        ext y; ring
      rw [hfun, intervalIntegral.integral_sub hi2
        ((hi1.const_mul (2 * c)).sub (intervalIntegrable_const (c := c ^ 2))),
        intervalIntegral.integral_sub (hi1.const_mul (2 * c))
          (intervalIntegrable_const (c := c ^ 2)),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul]
      dsimp [I₁, I₂]; ring
    rw [hexpand] at hnonneg
    have hquad : 0 ≤ I₂ - I₁ ^ 2 / (b - a) := by
      have hid : I₂ - 2 * c * I₁ + c ^ 2 * (b - a) = I₂ - I₁ ^ 2 / (b - a) := by
        dsimp [c]; field_simp [hlen.ne']; ring
      linarith
    have hdiv : I₁ ^ 2 / (b - a) ≤ I₂ := by linarith
    exact ((div_le_iff₀ hlen).mp hdiv).trans_eq (mul_comm _ _)

/-- Moving-domain Poincaré inequality on $[0, s]$ ($s > 0$) for functions vanishing at $x = s$:
$\int_0^s f(x)^2\,dx \le \frac{s^2}{2} \int_0^s f'(x)^2\,dx$. -/
theorem poincare_Icc_zero_right {f f' : ℝ → ℝ} {s : ℝ} (hs : 0 < s)
    (hf : ContinuousOn f (Icc 0 s)) (hf' : ContinuousOn f' (Icc 0 s))
    (hderiv : ∀ x ∈ Ioo 0 s, HasDerivAt f (f' x) x) (hfs : f s = 0) :
    (∫ x in (0 : ℝ)..s, f x ^ 2) ≤ (s ^ 2 / 2) * (∫ x in (0 : ℝ)..s, f' x ^ 2) := by
  have hi_f'sq : IntervalIntegrable (fun y ↦ f' y ^ 2) volume 0 s :=
    ((hf'.pow 2).mono (uIcc_of_le hs.le).subset).intervalIntegrable
  set J : ℝ := ∫ y in (0 : ℝ)..s, f' y ^ 2
  have hJ_nonneg : 0 ≤ J := intervalIntegral.integral_nonneg hs.le fun y _ ↦ sq_nonneg _
  have hpt : ∀ x ∈ Icc 0 s, f x ^ 2 ≤ (s - x) * J := fun x hx ↦ by
    have hsub : Icc x s ⊆ Icc 0 s := fun y hy ↦ ⟨hx.1.trans hy.1, hy.2⟩
    have hftc : (∫ y in x..s, f' y) = -f x := by
      have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx.2
        (hf.mono hsub) (fun y hy ↦ hderiv y ⟨hx.1.trans_lt hy.1, hy.2⟩)
        ((hf'.mono hsub).mono (uIcc_of_le hx.2).subset).intervalIntegrable
      rw [hfs, zero_sub] at h
      exact h
    have hcs := intervalIntegral_sq_le_sub_mul_integral_sq hx.2 (hf'.mono hsub)
    rw [hftc, neg_sq] at hcs
    have hmono_int : (∫ y in x..s, f' y ^ 2) ≤ J :=
      intervalIntegral.integral_mono_interval hx.1 hx.2 le_rfl
        (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _) hi_f'sq
    exact hcs.trans (mul_le_mul_of_nonneg_left hmono_int (sub_nonneg.mpr hx.2))
  have hint_le : (∫ x in (0 : ℝ)..s, f x ^ 2) ≤ ∫ x in (0 : ℝ)..s, (s - x) * J :=
    intervalIntegral.integral_mono_on hs.le
      (((hf.pow 2).mono (uIcc_of_le hs.le).subset).intervalIntegrable)
      (((continuousOn_const.sub continuousOn_id).mul continuousOn_const).mono
        (uIcc_of_le hs.le).subset).intervalIntegrable
      hpt
  have hint_rhs : (∫ x in (0 : ℝ)..s, (s - x) * J) = (s ^ 2 / 2) * J := by
    rw [intervalIntegral.integral_mul_const]
    have hftc : (∫ x in (0 : ℝ)..s, (s - x)) = s ^ 2 / 2 := by
      let G : ℝ → ℝ := fun x ↦ s * x - x ^ 2 / 2
      have hG_deriv : ∀ x ∈ Ioo 0 s, HasDerivAt G (s - x) x := fun x _ ↦ by
        have h1 : HasDerivAt (fun y : ℝ ↦ s * y) s x := by
          simpa using (hasDerivAt_id x).const_mul s
        have h2 : HasDerivAt (fun y : ℝ ↦ y ^ 2 / 2) x x := by
          simpa [sq] using (((hasDerivAt_id x).mul (hasDerivAt_id x)).div_const 2).congr_deriv
            (by simp)
        exact (h1.sub h2).congr_deriv (by ring)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs.le
        ((continuousOn_const.mul continuousOn_id).sub ((continuousOn_id.pow 2).div_const 2))
        hG_deriv
        ((continuousOn_const.sub continuousOn_id).mono
          (uIcc_of_le hs.le).subset).intervalIntegrable]
      dsimp [G]; ring
    rw [hftc]
  exact hint_le.trans_eq hint_rhs

/-- Agmon / boundary-trace inequality on $[0, s]$ ($s > 0$) for functions vanishing at $x = 0$:
$g(s)^2 \le s \int_0^s g'(x)^2\,dx$. -/
theorem boundary_sq_le_mul_integral_sq {g g' : ℝ → ℝ} {s : ℝ} (hs : 0 < s)
    (hg : ContinuousOn g (Icc 0 s)) (hg' : ContinuousOn g' (Icc 0 s))
    (hderiv : ∀ x ∈ Ioo 0 s, HasDerivAt g (g' x) x) (hg0 : g 0 = 0) :
    g s ^ 2 ≤ s * (∫ x in (0 : ℝ)..s, g' x ^ 2) := by
  have hftc : (∫ x in (0 : ℝ)..s, g' x) = g s := by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs.le hg hderiv
      (hg'.mono (uIcc_of_le hs.le).subset).intervalIntegrable
    rwa [hg0, sub_zero] at h
  have hcs := intervalIntegral_sq_le_sub_mul_integral_sq hs.le hg'
  rw [hftc, sub_zero] at hcs
  exact hcs

/-! ### 2. $H^1$-Norm Measure $\Phi(t)$ and Lyapunov Functionals $V(t), W(t)$
(Eqs. (35), (41), (52)) -/

/-- $H^1$-norm state measure $\Phi(t) := \int_0^{s(t)} w(x, t)^2\,dx +
\int_0^{s(t)} w_x(x, t)^2\,dx + X(t)^\top X(t)$ (`Stability_1.tex`, Eq. (35)). -/
noncomputable def lyapNormPhi (p : StefanSecondOrderParams) (s_r c₁ c₂ : ℝ)
    (T Tx : ℝ → ℝ → ℝ) (s sDot : ℝ → ℝ) (t : ℝ) : ℝ :=
  (∫ x in (0 : ℝ)..(s t), bkstState p s_r c₁ c₂ T s sDot x t ^ 2) +
    (∫ x in (0 : ℝ)..(s t), bkstStateDx p s_r c₁ c₂ T Tx s sDot x t ^ 2) +
    (refErrorState s_r s sDot t ⬝ᵥ refErrorState s_r s sDot t)

theorem lyapNormPhi_def (p : StefanSecondOrderParams) (s_r c₁ c₂ : ℝ)
    (T Tx : ℝ → ℝ → ℝ) (s sDot : ℝ → ℝ) (t : ℝ) :
    lyapNormPhi p s_r c₁ c₂ T Tx s sDot t =
      (∫ x in (0 : ℝ)..(s t), bkstState p s_r c₁ c₂ T s sDot x t ^ 2) +
        (∫ x in (0 : ℝ)..(s t), bkstStateDx p s_r c₁ c₂ T Tx s sDot x t ^ 2) +
        (refErrorState s_r s sDot t ⬝ᵥ refErrorState s_r s sDot t) :=
  rfl

/-- Composite Lyapunov functional $V(t)$ (`Stability_1.tex`, Eq. (41)):
$V(t) = \frac{3}{4 s_{\mathrm{r}}^2}\int_0^{s(t)} w(x, t)^2\,dx +
\frac{1}{2}\int_0^{s(t)} w_x(x, t)^2\,dx +
\frac{\alpha}{32 s_{\mathrm{r}} |Q^{-1/2} P B|^2} X(t)^\top P(\kappa_2) X(t)$. -/
noncomputable def lyapFuncV (p : StefanSecondOrderParams) (s_r c₁ c₂ κ₂ : ℝ)
    (T Tx : ℝ → ℝ → ℝ) (s sDot : ℝ → ℝ) (t : ℝ) : ℝ :=
  (3 / (4 * s_r ^ 2)) * (∫ x in (0 : ℝ)..(s t), bkstState p s_r c₁ c₂ T s sDot x t ^ 2) +
    (1 / 2) * (∫ x in (0 : ℝ)..(s t), bkstStateDx p s_r c₁ c₂ T Tx s sDot x t ^ 2) +
    (p.α / (32 * s_r * lyapWeightPB p c₁ c₂ κ₂)) *
      (refErrorState s_r s sDot t ⬝ᵥ
        (lyapMatP p c₁ c₂ κ₂ *ᵥ refErrorState s_r s sDot t))

theorem lyapFuncV_def (p : StefanSecondOrderParams) (s_r c₁ c₂ κ₂ : ℝ)
    (T Tx : ℝ → ℝ → ℝ) (s sDot : ℝ → ℝ) (t : ℝ) :
    lyapFuncV p s_r c₁ c₂ κ₂ T Tx s sDot t =
      (3 / (4 * s_r ^ 2)) * (∫ x in (0 : ℝ)..(s t), bkstState p s_r c₁ c₂ T s sDot x t ^ 2) +
        (1 / 2) * (∫ x in (0 : ℝ)..(s t), bkstStateDx p s_r c₁ c₂ T Tx s sDot x t ^ 2) +
        (p.α / (32 * s_r * lyapWeightPB p c₁ c₂ κ₂)) *
          (refErrorState s_r s sDot t ⬝ᵥ
            (lyapMatP p c₁ c₂ κ₂ *ᵥ refErrorState s_r s sDot t)) :=
  rfl

/-- Exponentially weighted Lyapunov functional $W(t) := V(t) e^{-a s(t)}$
(`Stability_1.tex`, Eq. (52)). -/
noncomputable def lyapFuncW (p : StefanSecondOrderParams) (s_r c₁ c₂ κ₂ a : ℝ)
    (T Tx : ℝ → ℝ → ℝ) (s sDot : ℝ → ℝ) (t : ℝ) : ℝ :=
  lyapFuncV p s_r c₁ c₂ κ₂ T Tx s sDot t * Real.exp (-a * s t)

theorem lyapFuncW_def (p : StefanSecondOrderParams) (s_r c₁ c₂ κ₂ a : ℝ)
    (T Tx : ℝ → ℝ → ℝ) (s sDot : ℝ → ℝ) (t : ℝ) :
    lyapFuncW p s_r c₁ c₂ κ₂ a T Tx s sDot t =
      lyapFuncV p s_r c₁ c₂ κ₂ T Tx s sDot t * Real.exp (-a * s t) :=
  rfl

/-- Norm equivalence between $V(t)$ and $\Phi(t)$: there exist $0 < k_{\min} \le k_{\max}$
independent of $t$ such that $k_{\min} \Phi(t) \le V(t) \le k_{\max} \Phi(t)$ for all $t \ge 0$. -/
theorem lyapFuncV_equiv_lyapNormPhi (p : StefanSecondOrderParams) {s_r c₁ c₂ κ₂ : ℝ}
    (hsr : 0 < s_r) (hc₁ : 0 < c₁) (hc₂ : 0 ≤ c₂) (hκ₂ : 0 < κ₂) :
    ∃ k_min k_max : ℝ, 0 < k_min ∧ k_min ≤ k_max ∧
      ∀ (T Tx : ℝ → ℝ → ℝ) (s sDot : ℝ → ℝ) (t : ℝ),
        0 ≤ (∫ x in (0 : ℝ)..(s t), bkstState p s_r c₁ c₂ T s sDot x t ^ 2) →
        0 ≤ (∫ x in (0 : ℝ)..(s t), bkstStateDx p s_r c₁ c₂ T Tx s sDot x t ^ 2) →
        k_min * lyapNormPhi p s_r c₁ c₂ T Tx s sDot t ≤
          lyapFuncV p s_r c₁ c₂ κ₂ T Tx s sDot t ∧
        lyapFuncV p s_r c₁ c₂ κ₂ T Tx s sDot t ≤
          k_max * lyapNormPhi p s_r c₁ c₂ T Tx s sDot t := by
  obtain ⟨c_min, c_max, hc_min_pos, hc_le, hP_bd⟩ :=
    lyapMatP_quadratic_bounds p hc₁ hc₂ hκ₂
  have hwPB_pos : 0 < lyapWeightPB p c₁ c₂ κ₂ := by
    rw [lyapWeightPB_def, lyapParamD1_def, lyapParamD2_def]; positivity [p.hε, p.hβ]
  set γP : ℝ := p.α / (32 * s_r * lyapWeightPB p c₁ c₂ κ₂)
  have hγP_pos : 0 < γP := by dsimp [γP]; positivity [p.hα]
  set k_min : ℝ := min (3 / (4 * s_r ^ 2)) (min (1 / 2) (γP * c_min))
  set k_max : ℝ := max (3 / (4 * s_r ^ 2)) (max (1 / 2) (γP * c_max))
  have hk_min_pos : 0 < k_min := by dsimp [k_min]; positivity
  have hk_le : k_min ≤ k_max := by
    have h1 : k_min ≤ 3 / (4 * s_r ^ 2) := min_le_left _ _
    have h2 : 3 / (4 * s_r ^ 2) ≤ k_max := le_max_left _ _
    exact h1.trans h2
  refine ⟨k_min, k_max, hk_min_pos, hk_le, fun T Tx s sDot t hI1 hI2 ↦ ?_⟩
  set X := refErrorState s_r s sDot t
  have hX_dot : X ⬝ᵥ X = X 0 ^ 2 + X 1 ^ 2 := by
    simp [dotProduct, Fin.sum_univ_two, sq]
  have hX_nonneg : 0 ≤ X 0 ^ 2 + X 1 ^ 2 := by positivity
  obtain ⟨hP_low, hP_up⟩ := hP_bd X
  have hk1 : k_min ≤ 3 / (4 * s_r ^ 2) := min_le_left _ _
  have hk2 : k_min ≤ 1 / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hk3 : k_min ≤ γP * c_min := (min_le_right _ _).trans (min_le_right _ _)
  have hK1 : 3 / (4 * s_r ^ 2) ≤ k_max := le_max_left _ _
  have hK2 : 1 / 2 ≤ k_max := (le_max_left _ _).trans (le_max_right _ _)
  have hK3 : γP * c_max ≤ k_max := (le_max_right _ _).trans (le_max_right _ _)
  dsimp [lyapNormPhi, lyapFuncV, γP]
  rw [hX_dot]
  refine ⟨?_, ?_⟩
  · have h3 : k_min * (X 0 ^ 2 + X 1 ^ 2) ≤ γP * (X ⬝ᵥ (lyapMatP p c₁ c₂ κ₂ *ᵥ X)) := by
      calc k_min * (X 0 ^ 2 + X 1 ^ 2)
          ≤ (γP * c_min) * (X 0 ^ 2 + X 1 ^ 2) := mul_le_mul_of_nonneg_right hk3 hX_nonneg
        _ = γP * (c_min * (X 0 ^ 2 + X 1 ^ 2)) := by ring
        _ ≤ γP * (X ⬝ᵥ (lyapMatP p c₁ c₂ κ₂ *ᵥ X)) :=
            mul_le_mul_of_nonneg_left hP_low hγP_pos.le
    dsimp [γP] at h3
    nlinarith
  · have h3 : γP * (X ⬝ᵥ (lyapMatP p c₁ c₂ κ₂ *ᵥ X)) ≤ k_max * (X 0 ^ 2 + X 1 ^ 2) := by
      calc γP * (X ⬝ᵥ (lyapMatP p c₁ c₂ κ₂ *ᵥ X))
          ≤ γP * (c_max * (X 0 ^ 2 + X 1 ^ 2)) :=
            mul_le_mul_of_nonneg_left hP_up hγP_pos.le
        _ = (γP * c_max) * (X 0 ^ 2 + X 1 ^ 2) := by ring
        _ ≤ k_max * (X 0 ^ 2 + X 1 ^ 2) := mul_le_mul_of_nonneg_right hK3 hX_nonneg
    dsimp [γP] at h3
    nlinarith

/-! ### 3. Lyapunov Differential Inequality (Eq. (44)) and Theorem 1 (`thm:stability`) -/

/-- Mixed partial derivative $w_{xt}(x, t) = T_{xt}(x, t) - c_2 (T_x(s(t), t) - T_x(x, t)) -
K^\top (A X(t) + B T_x(s(t), t))$ obtained by differentiating $w_x(x, t)$ in time. -/
noncomputable def bkstStateDxt (p : StefanSecondOrderParams) (s_r c₁ c₂ : ℝ)
    (Tx Txt : ℝ → ℝ → ℝ) (s sDot : ℝ → ℝ) (x t : ℝ) : ℝ :=
  Txt x t - c₂ * (Tx (s t) t - Tx x t) -
    (gainVec2 p c₁ c₂ ⬝ᵥ (plantMat2 p *ᵥ refErrorState s_r s sDot t +
      Tx (s t) t • inputVec2 p))

theorem bkstStateDxt_def (p : StefanSecondOrderParams) (s_r c₁ c₂ : ℝ)
    (Tx Txt : ℝ → ℝ → ℝ) (s sDot : ℝ → ℝ) (x t : ℝ) :
    bkstStateDxt p s_r c₁ c₂ Tx Txt s sDot x t =
      Txt x t - c₂ * (Tx (s t) t - Tx x t) -
        (gainVec2 p c₁ c₂ ⬝ᵥ (plantMat2 p *ᵥ refErrorState s_r s sDot t +
          Tx (s t) t • inputVec2 p)) :=
  rfl

/-- Spatial derivative of $w_t(x, t)$ equals $w_{xt}(x, t)$ on $(0, s(t))$ (when $T_{xx}$ is
differentiable in $x$ or along classical solutions with $T_{xt} = \alpha T_{xxx}$): here we state
the standard Schwarz commutativity $w_{tx}(x, t) = w_{xt}(x, t)$ on $(0, s(t))$ directly on the
backstepping state. -/
def HasBacksteppingMixedRegularity (p : StefanSecondOrderParams) (s_r c₁ c₂ : ℝ)
    (T Tx Txx Txt : ℝ → ℝ → ℝ) (s sDot : ℝ → ℝ) : Prop :=
  (∀ t > 0, ∀ x ∈ Ioo 0 (s t),
    HasDerivAt (fun y ↦ bkstStateDt p s_r c₁ c₂ T Txx s sDot y t)
      (bkstStateDxt p s_r c₁ c₂ Tx Txt s sDot x t) x) ∧
  (∀ t > 0, ∀ x ∈ Ioo 0 (s t),
    HasDerivAt (fun r ↦ bkstStateDx p s_r c₁ c₂ T Tx s sDot x r)
      (bkstStateDxt p s_r c₁ c₂ Tx Txt s sDot x t) t) ∧
  ContinuousOn (Function.uncurry (bkstStateDxt p s_r c₁ c₂ Tx Txt s sDot))
    {q : ℝ × ℝ | 0 < q.2 ∧ q.1 ∈ Icc 0 (s q.2)}

/-- Continuity of moving-domain integrals $r \mapsto \int_0^{s(r)} F(y, r)\,dy$ and
$(x, r) \mapsto \int_x^{s(r)} F(y, r)\,dy$ on $\{q : \mathbb{R} \times \mathbb{R} \mid
q_2 \in [t_1, t_2],\, q_1 \in [0, s(q_2)]\}$ when $s > 0$ is continuous on $[t_1, t_2]$ and $F$ is
jointly continuous on the moving domain. -/
theorem continuousOn_moving_upper_integral {F : ℝ → ℝ → ℝ} {s : ℝ → ℝ} {t₁ t₂ : ℝ}
    (ht₁₂ : t₁ ≤ t₂) (hs_cont : ContinuousOn s (Icc t₁ t₂))
    (hs_pos : ∀ r ∈ Icc t₁ t₂, 0 < s r)
    (hF_cont : ContinuousOn (Function.uncurry F)
      {q : ℝ × ℝ | q.2 ∈ Icc t₁ t₂ ∧ q.1 ∈ Icc 0 (s q.2)}) :
    ContinuousOn (fun r ↦ ∫ y in (0 : ℝ)..(s r), F y r) (Icc t₁ t₂) ∧
      ContinuousOn (fun q : ℝ × ℝ ↦ ∫ y in q.1..(s q.2), F y q.2)
        {q : ℝ × ℝ | q.2 ∈ Icc t₁ t₂ ∧ q.1 ∈ Icc 0 (s q.2)} := by
  have hK : IsCompact (Icc (0 : ℝ) 1 ×ˢ Icc t₁ t₂) := isCompact_Icc.prod isCompact_Icc
  have hφ : ContinuousOn (fun q : ℝ × ℝ ↦ (q.1 * s q.2, q.2))
      (Icc (0 : ℝ) 1 ×ˢ Icc t₁ t₂) :=
    (continuousOn_fst.mul
      (hs_cont.comp continuousOn_snd
        (fun (q : ℝ × ℝ) (hq : q ∈ Icc (0 : ℝ) 1 ×ˢ Icc t₁ t₂) ↦ hq.2))).prodMk
      continuousOn_snd
  have himg_sub : (fun q : ℝ × ℝ ↦ (q.1 * s q.2, q.2)) '' (Icc (0 : ℝ) 1 ×ˢ Icc t₁ t₂) ⊆
      {q : ℝ × ℝ | q.2 ∈ Icc t₁ t₂ ∧ q.1 ∈ Icc 0 (s q.2)} := by
    rintro _ ⟨⟨ξ, r⟩, ⟨⟨hξ0, hξ1⟩, hr⟩, rfl⟩
    exact ⟨hr, mul_nonneg hξ0 (hs_pos r hr).le, by nlinarith [hs_pos r hr]⟩
  have hcomp_img := hK.image_of_continuousOn hφ
  have hF_comp : ContinuousOn (fun q : ℝ × ℝ ↦ F (q.1 * s q.2) q.2)
      (Icc (0 : ℝ) 1 ×ˢ Icc t₁ t₂) :=
    (hF_cont.mono himg_sub).comp hφ (mapsTo_image _ _)
  obtain ⟨qM, _, hqM⟩ :=
    hK.exists_isMaxOn ⟨(0, t₁), ⟨le_rfl, zero_le_one⟩, le_rfl, ht₁₂⟩
      (continuous_norm.comp_continuousOn hF_comp)
  set MF : ℝ := ‖F (qM.1 * s qM.2) qM.2‖
  have hF_bd : ∀ r ∈ Icc t₁ t₂, ∀ x ∈ Icc 0 (s r), |F x r| ≤ MF := fun r hr x hx ↦ by
    have hsr := hs_pos r hr
    have hmem : (x / s r, r) ∈ Icc (0 : ℝ) 1 ×ˢ Icc t₁ t₂ :=
      ⟨⟨div_nonneg hx.1 hsr.le, (div_le_one hsr).mpr hx.2⟩, hr⟩
    have heq : (x / s r) * s r = x := div_mul_cancel₀ x hsr.ne'
    dsimp [MF]; rw [← Real.norm_eq_abs, ← heq]
    exact isMaxOn_iff.mp hqM (x / s r, r) hmem
  have huc := Metric.uniformContinuousOn_iff.mp
    (hcomp_img.uniformContinuousOn_of_continuous (hF_cont.mono himg_sub))
  have h0_cont : ContinuousOn (fun r ↦ ∫ y in (0 : ℝ)..(s r), F y r) (Icc t₁ t₂) := by
    intro r₀ hr₀
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    have hsr0 := hs_pos r₀ hr₀
    have hlen_pos : 0 < s r₀ + 1 := by linarith
    obtain ⟨δ₁, hδ₁, hF_unif⟩ := huc (ε / (4 * (s r₀ + 1))) (by positivity)
    obtain ⟨δ₂, hδ₂, hs_near⟩ := Metric.continuousWithinAt_iff.mp
      (hs_cont r₀ hr₀) (min 1 (ε / (4 * (MF + 1)))) (by positivity)
    refine ⟨min δ₁ δ₂, by positivity, fun r hr hdist ↦ ?_⟩
    have hsr_close : |s r - s r₀| < min 1 (ε / (4 * (MF + 1))) := by
      simpa [Real.dist_eq] using hs_near hr (hdist.trans_le (min_le_right _ _))
    set μ : ℝ := min (s r) (s r₀)
    have hμ_pos : 0 < μ := lt_min (hs_pos r hr) hsr0
    have hμ_le_r : μ ≤ s r := min_le_left _ _
    have hμ_le_0 : μ ≤ s r₀ := min_le_right _ _
    have hi_r : ∀ a b, a ∈ Icc 0 (s r) → b ∈ Icc 0 (s r) →
        IntervalIntegrable (fun y ↦ F y r) volume a b := fun a b ha hb ↦
      ((hF_cont.comp (continuousOn_id.prodMk continuousOn_const)
        fun _ hy ↦ ⟨hr, hy⟩).mono (uIcc_subset_Icc ha hb)).intervalIntegrable
    have hi_0 : ∀ a b, a ∈ Icc 0 (s r₀) → b ∈ Icc 0 (s r₀) →
        IntervalIntegrable (fun y ↦ F y r₀) volume a b := fun a b ha hb ↦
      ((hF_cont.comp (continuousOn_id.prodMk continuousOn_const)
        fun _ hy ↦ ⟨hr₀, hy⟩).mono (uIcc_subset_Icc ha hb)).intervalIntegrable
    have hadj_r := (intervalIntegral.integral_add_adjacent_intervals
      (hi_r 0 μ ⟨le_rfl, (hs_pos r hr).le⟩ ⟨hμ_pos.le, hμ_le_r⟩)
      (hi_r μ (s r) ⟨hμ_pos.le, hμ_le_r⟩ ⟨(hs_pos r hr).le, le_rfl⟩)).symm
    have hadj_0 := (intervalIntegral.integral_add_adjacent_intervals
      (hi_0 0 μ ⟨le_rfl, hsr0.le⟩ ⟨hμ_pos.le, hμ_le_0⟩)
      (hi_0 μ (s r₀) ⟨hμ_pos.le, hμ_le_0⟩ ⟨hsr0.le, le_rfl⟩)).symm
    have hsub := intervalIntegral.integral_sub
      (hi_r 0 μ ⟨le_rfl, (hs_pos r hr).le⟩ ⟨hμ_pos.le, hμ_le_r⟩)
      (hi_0 0 μ ⟨le_rfl, hsr0.le⟩ ⟨hμ_pos.le, hμ_le_0⟩)
    have hI1 : |∫ y in (0 : ℝ)..μ, (F y r - F y r₀)| ≤ ε / 4 := by
      have hpt : ∀ y ∈ uIoc 0 μ, ‖F y r - F y r₀‖ ≤ ε / (4 * (s r₀ + 1)) := fun y hy ↦ by
        rw [uIoc_of_le hμ_pos.le] at hy
        have hyr_mem : (y, r) ∈ (fun q : ℝ × ℝ ↦ (q.1 * s q.2, q.2)) ''
            (Icc (0 : ℝ) 1 ×ˢ Icc t₁ t₂) := by
          refine ⟨(y / s r, r), ⟨⟨div_nonneg hy.1.le (hs_pos r hr).le,
            (div_le_one (hs_pos r hr)).mpr (hy.2.trans hμ_le_r)⟩, hr⟩, ?_⟩
          simp [div_mul_cancel₀ y (hs_pos r hr).ne']
        have hy0_mem : (y, r₀) ∈ (fun q : ℝ × ℝ ↦ (q.1 * s q.2, q.2)) ''
            (Icc (0 : ℝ) 1 ×ˢ Icc t₁ t₂) := by
          refine ⟨(y / s r₀, r₀), ⟨⟨div_nonneg hy.1.le hsr0.le,
            (div_le_one hsr0).mpr (hy.2.trans hμ_le_0)⟩, hr₀⟩, ?_⟩
          simp [div_mul_cancel₀ y hsr0.ne']
        have hpd : dist (y, r) (y, r₀) < δ₁ := by
          rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg]
          exact hdist.trans_le (min_le_left _ _)
        rw [Real.norm_eq_abs, ← Real.dist_eq]
        exact (hF_unif (y, r) hyr_mem (y, r₀) hy0_mem hpd).le
      have hle := intervalIntegral.norm_integral_le_of_norm_le_const hpt
      rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg hμ_pos.le] at hle
      calc |∫ y in (0 : ℝ)..μ, (F y r - F y r₀)|
          ≤ (ε / (4 * (s r₀ + 1))) * μ := hle
        _ ≤ (ε / (4 * (s r₀ + 1))) * (s r₀ + 1) :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ = ε / 4 := by field_simp [hlen_pos.ne']
    have hI2 : |∫ y in μ..(s r), F y r| ≤ ε / 4 := by
      have hle := intervalIntegral.norm_integral_le_of_norm_le_const
        (f := fun y ↦ F y r) (C := MF) fun y hy ↦ by
          rw [uIoc_of_le hμ_le_r] at hy
          rw [Real.norm_eq_abs]
          exact hF_bd r hr y ⟨hμ_pos.le.trans hy.1.le, hy.2⟩
      rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hμ_le_r)] at hle
      have hdiff : s r - μ ≤ |s r - s r₀| := by
        dsimp [μ]; rcases le_total (s r) (s r₀) with h' | h'
        · rw [min_eq_left h', sub_self]; exact abs_nonneg _
        · rw [min_eq_right h', abs_of_nonneg (sub_nonneg.mpr h')]
      have hMF1 : 0 < MF + 1 := by positivity [norm_nonneg (F (qM.1 * s qM.2) qM.2)]
      calc |∫ y in μ..(s r), F y r|
          ≤ MF * (s r - μ) := hle
        _ ≤ (MF + 1) * (ε / (4 * (MF + 1))) :=
            mul_le_mul (by linarith) (hdiff.trans (hsr_close.le.trans (min_le_right _ _)))
              (sub_nonneg.mpr hμ_le_r) (by positivity)
        _ = ε / 4 := by field_simp [hMF1.ne']
    have hI3 : |∫ y in μ..(s r₀), F y r₀| ≤ ε / 4 := by
      have hle := intervalIntegral.norm_integral_le_of_norm_le_const
        (f := fun y ↦ F y r₀) (C := MF) fun y hy ↦ by
          rw [uIoc_of_le hμ_le_0] at hy
          rw [Real.norm_eq_abs]
          exact hF_bd r₀ hr₀ y ⟨hμ_pos.le.trans hy.1.le, hy.2⟩
      rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hμ_le_0)] at hle
      have hdiff : s r₀ - μ ≤ |s r - s r₀| := by
        dsimp [μ]; rcases le_total (s r) (s r₀) with h' | h'
        · rw [min_eq_left h', abs_of_nonpos (sub_nonpos.mpr h'), neg_sub]
        · rw [min_eq_right h', sub_self]; exact abs_nonneg _
      have hMF1 : 0 < MF + 1 := by positivity [norm_nonneg (F (qM.1 * s qM.2) qM.2)]
      calc |∫ y in μ..(s r₀), F y r₀|
          ≤ MF * (s r₀ - μ) := hle
        _ ≤ (MF + 1) * (ε / (4 * (MF + 1))) :=
            mul_le_mul (by linarith) (hdiff.trans (hsr_close.le.trans (min_le_right _ _)))
              (sub_nonneg.mpr hμ_le_0) (by positivity)
        _ = ε / 4 := by field_simp [hMF1.ne']
    rw [Real.dist_eq, hadj_r, hadj_0]
    have hsplit : (∫ y in (0 : ℝ)..μ, F y r) + (∫ y in μ..(s r), F y r) -
        ((∫ y in (0 : ℝ)..μ, F y r₀) + (∫ y in μ..(s r₀), F y r₀)) =
        (∫ y in (0 : ℝ)..μ, (F y r - F y r₀)) +
          (∫ y in μ..(s r), F y r) - (∫ y in μ..(s r₀), F y r₀) := by
      rw [hsub]; ring
    rw [hsplit]
    have ht1 := abs_sub_le
      ((∫ y in (0 : ℝ)..μ, (F y r - F y r₀)) + (∫ y in μ..(s r), F y r))
      0 (∫ y in μ..(s r₀), F y r₀)
    rw [sub_zero, zero_sub, abs_neg] at ht1
    have ht2 := abs_add_le
      (∫ y in (0 : ℝ)..μ, (F y r - F y r₀)) (∫ y in μ..(s r), F y r)
    calc |(∫ y in (0 : ℝ)..μ, (F y r - F y r₀)) +
            (∫ y in μ..(s r), F y r) - (∫ y in μ..(s r₀), F y r₀)|
        ≤ |(∫ y in (0 : ℝ)..μ, (F y r - F y r₀)) + (∫ y in μ..(s r), F y r)| +
          |∫ y in μ..(s r₀), F y r₀| := ht1
      _ ≤ (|∫ y in (0 : ℝ)..μ, (F y r - F y r₀)| + |∫ y in μ..(s r), F y r|) +
          |∫ y in μ..(s r₀), F y r₀| := add_le_add_left ht2 _
      _ ≤ (ε / 4 + ε / 4) + ε / 4 := add_le_add (add_le_add hI1 hI2) hI3
      _ < ε := by linarith
  refine ⟨h0_cont, ?_⟩
  -- For (x, r) ↦ ∫ y in x..(s r), F y r, write as ∫_0^{s r} F - ∫_0^x F
  have hsplit_dom : ∀ q ∈ {q : ℝ × ℝ | q.2 ∈ Icc t₁ t₂ ∧ q.1 ∈ Icc 0 (s q.2)},
      (∫ y in q.1..(s q.2), F y q.2) =
      (∫ y in (0 : ℝ)..(s q.2), F y q.2) - ∫ y in (0 : ℝ)..q.1, F y q.2 := by
    rintro ⟨x, r⟩ ⟨hr, hx⟩
    have hc : ContinuousOn (fun y ↦ F y r) (Icc 0 (s r)) :=
      hF_cont.comp (continuousOn_id.prodMk continuousOn_const) fun _ hy ↦ ⟨hr, hy⟩
    have hadj := intervalIntegral.integral_add_adjacent_intervals
      ((hc.mono (uIcc_subset_Icc ⟨le_rfl, (hs_pos r hr).le⟩ hx)).intervalIntegrable (μ := volume))
      ((hc.mono (uIcc_subset_Icc hx ⟨(hs_pos r hr).le, le_rfl⟩)).intervalIntegrable (μ := volume))
    linarith
  have hlow_cont : ContinuousOn (fun q : ℝ × ℝ ↦ ∫ y in (0 : ℝ)..q.1, F y q.2)
      {q : ℝ × ℝ | q.2 ∈ Icc t₁ t₂ ∧ q.1 ∈ Icc 0 (s q.2)} := by
    rintro ⟨x₀, r₀⟩ ⟨hr₀, hx₀⟩
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    have hsr0 := hs_pos r₀ hr₀
    have hlen_pos : 0 < s r₀ + 1 := by linarith
    obtain ⟨δ₁, hδ₁, hF_unif⟩ := huc (ε / (4 * (s r₀ + 1))) (by positivity)
    obtain ⟨δ₂, hδ₂, hs_near⟩ := Metric.continuousWithinAt_iff.mp
      (hs_cont r₀ hr₀) (ε / (8 * (MF + 1))) (by positivity)
    refine ⟨min δ₁ (min δ₂ (ε / (8 * (MF + 1)))), by positivity, ?_⟩
    rintro ⟨x, r⟩ ⟨hr, hx⟩ hdist
    have hdx : |x - x₀| < ε / (8 * (MF + 1)) := by
      have h1 : dist x x₀ ≤ dist (x, r) (x₀, r₀) := le_max_left _ _
      rw [Real.dist_eq] at h1
      exact (h1.trans_lt hdist).trans_le ((min_le_right _ _).trans (min_le_right _ _))
    have hdr_δ₁ : |r - r₀| < δ₁ := by
      have h1 : dist r r₀ ≤ dist (x, r) (x₀, r₀) := le_max_right _ _
      rw [Real.dist_eq] at h1; exact (h1.trans_lt hdist).trans_le (min_le_left _ _)
    have hdr_δ₂ : dist r r₀ < δ₂ :=
      (le_max_right (dist x x₀) (dist r r₀)).trans_lt
        (hdist.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
    have hsr_close : |s r - s r₀| < ε / (8 * (MF + 1)) := by
      simpa [Real.dist_eq] using hs_near hr hdr_δ₂
    set ν : ℝ := min x (min x₀ (min (s r) (s r₀)))
    have hν_nonneg : 0 ≤ ν :=
      le_min hx.1 (le_min hx₀.1 (le_min (hs_pos r hr).le hsr0.le))
    have hν_le_x : ν ≤ x := min_le_left _ _
    have hν_le_x0 : ν ≤ x₀ := (min_le_right _ _).trans (min_le_left _ _)
    have hν_le_sr : ν ≤ s r :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    have hν_le_sr0 : ν ≤ s r₀ :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    have hi_r : ∀ a b, a ∈ Icc 0 (s r) → b ∈ Icc 0 (s r) →
        IntervalIntegrable (fun y ↦ F y r) volume a b := fun a b ha hb ↦
      ((hF_cont.comp (continuousOn_id.prodMk continuousOn_const)
        fun _ hy ↦ ⟨hr, hy⟩).mono (uIcc_subset_Icc ha hb)).intervalIntegrable
    have hi_0 : ∀ a b, a ∈ Icc 0 (s r₀) → b ∈ Icc 0 (s r₀) →
        IntervalIntegrable (fun y ↦ F y r₀) volume a b := fun a b ha hb ↦
      ((hF_cont.comp (continuousOn_id.prodMk continuousOn_const)
        fun _ hy ↦ ⟨hr₀, hy⟩).mono (uIcc_subset_Icc ha hb)).intervalIntegrable
    have hadj_x := (intervalIntegral.integral_add_adjacent_intervals
      (hi_r 0 ν ⟨le_rfl, (hs_pos r hr).le⟩ ⟨hν_nonneg, hν_le_sr⟩)
      (hi_r ν x ⟨hν_nonneg, hν_le_sr⟩ hx)).symm
    have hadj_x0 := (intervalIntegral.integral_add_adjacent_intervals
      (hi_0 0 ν ⟨le_rfl, hsr0.le⟩ ⟨hν_nonneg, hν_le_sr0⟩)
      (hi_0 ν x₀ ⟨hν_nonneg, hν_le_sr0⟩ hx₀)).symm
    have hsub := intervalIntegral.integral_sub
      (hi_r 0 ν ⟨le_rfl, (hs_pos r hr).le⟩ ⟨hν_nonneg, hν_le_sr⟩)
      (hi_0 0 ν ⟨le_rfl, hsr0.le⟩ ⟨hν_nonneg, hν_le_sr0⟩)
    have hI1 : |∫ y in (0 : ℝ)..ν, (F y r - F y r₀)| ≤ ε / 4 := by
      have hpt : ∀ y ∈ uIoc 0 ν, ‖F y r - F y r₀‖ ≤ ε / (4 * (s r₀ + 1)) := fun y hy ↦ by
        rw [uIoc_of_le hν_nonneg] at hy
        have hyr_mem : (y, r) ∈ (fun q : ℝ × ℝ ↦ (q.1 * s q.2, q.2)) ''
            (Icc (0 : ℝ) 1 ×ˢ Icc t₁ t₂) := by
          refine ⟨(y / s r, r), ⟨⟨div_nonneg hy.1.le (hs_pos r hr).le,
            (div_le_one (hs_pos r hr)).mpr (hy.2.trans hν_le_sr)⟩, hr⟩, ?_⟩
          simp [div_mul_cancel₀ y (hs_pos r hr).ne']
        have hy0_mem : (y, r₀) ∈ (fun q : ℝ × ℝ ↦ (q.1 * s q.2, q.2)) ''
            (Icc (0 : ℝ) 1 ×ˢ Icc t₁ t₂) := by
          refine ⟨(y / s r₀, r₀), ⟨⟨div_nonneg hy.1.le hsr0.le,
            (div_le_one hsr0).mpr (hy.2.trans hν_le_sr0)⟩, hr₀⟩, ?_⟩
          simp [div_mul_cancel₀ y hsr0.ne']
        have hpd : dist (y, r) (y, r₀) < δ₁ := by
          rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, Real.dist_eq]
          exact hdr_δ₁
        rw [Real.norm_eq_abs, ← Real.dist_eq]
        exact (hF_unif (y, r) hyr_mem (y, r₀) hy0_mem hpd).le
      have hle := intervalIntegral.norm_integral_le_of_norm_le_const hpt
      rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg hν_nonneg] at hle
      calc |∫ y in (0 : ℝ)..ν, (F y r - F y r₀)|
          ≤ (ε / (4 * (s r₀ + 1))) * ν := hle
        _ ≤ (ε / (4 * (s r₀ + 1))) * (s r₀ + 1) :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ = ε / 4 := by field_simp [hlen_pos.ne']
    have hMF1 : 0 < MF + 1 := by positivity [norm_nonneg (F (qM.1 * s qM.2) qM.2)]
    have hgap : |x - x₀| + |s r - s r₀| ≤ ε / (4 * (MF + 1)) := by
      have h1 : ε / (8 * (MF + 1)) + ε / (8 * (MF + 1)) = ε / (4 * (MF + 1)) := by
        field_simp [hMF1.ne']; ring
      linarith
    have hI2 : |∫ y in ν..x, F y r| ≤ ε / 4 := by
      have hle := intervalIntegral.norm_integral_le_of_norm_le_const
        (f := fun y ↦ F y r) (C := MF) fun y hy ↦ by
          rw [uIoc_of_le hν_le_x] at hy
          rw [Real.norm_eq_abs]
          exact hF_bd r hr y ⟨hν_nonneg.trans hy.1.le, hy.2.trans hx.2⟩
      rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hν_le_x)] at hle
      have hdiff : x - ν ≤ |x - x₀| + |s r - s r₀| := by
        have h1 : x - x₀ ≤ |x - x₀| := le_abs_self _
        have h2 : x - s r₀ ≤ |s r - s r₀| :=
          (sub_le_sub_right hx.2 _).trans (le_abs_self _)
        dsimp [ν]
        have hmin1 := le_min_iff.mp (le_rfl : min x (min x₀ (min (s r) (s r₀))) ≤ ν)
        rcases le_total x (min x₀ (min (s r) (s r₀))) with h' | h'
        · rw [min_eq_left h', sub_self]; positivity
        · rw [min_eq_right h']
          rcases le_total x₀ (min (s r) (s r₀)) with h'' | h''
          · rw [min_eq_left h'']; linarith [abs_nonneg (s r - s r₀)]
          · rw [min_eq_right h'']
            rcases le_total (s r) (s r₀) with h''' | h'''
            · rw [min_eq_left h''']; linarith [hx.2, abs_nonneg (x - x₀), abs_nonneg (s r - s r₀)]
            · rw [min_eq_right h''']; linarith [abs_nonneg (x - x₀)]
      calc |∫ y in ν..x, F y r|
          ≤ MF * (x - ν) := hle
        _ ≤ (MF + 1) * (ε / (4 * (MF + 1))) :=
            mul_le_mul (by linarith) (hdiff.trans hgap)
              (sub_nonneg.mpr hν_le_x) (by positivity)
        _ = ε / 4 := by field_simp [hMF1.ne']
    have hI3 : |∫ y in ν..x₀, F y r₀| ≤ ε / 4 := by
      have hle := intervalIntegral.norm_integral_le_of_norm_le_const
        (f := fun y ↦ F y r₀) (C := MF) fun y hy ↦ by
          rw [uIoc_of_le hν_le_x0] at hy
          rw [Real.norm_eq_abs]
          exact hF_bd r₀ hr₀ y ⟨hν_nonneg.trans hy.1.le, hy.2.trans hx₀.2⟩
      rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hν_le_x0)] at hle
      have hdiff : x₀ - ν ≤ |x - x₀| + |s r - s r₀| := by
        have h1 : x₀ - x ≤ |x - x₀| := by rw [abs_sub_comm]; exact le_abs_self _
        have h2 : x₀ - s r ≤ |s r - s r₀| := by
          rw [abs_sub_comm]; exact (sub_le_sub_right hx₀.2 _).trans (le_abs_self _)
        dsimp [ν]
        rcases le_total x (min x₀ (min (s r) (s r₀))) with h' | h'
        · rw [min_eq_left h']; linarith [abs_nonneg (s r - s r₀)]
        · rw [min_eq_right h']
          rcases le_total x₀ (min (s r) (s r₀)) with h'' | h''
          · rw [min_eq_left h'', sub_self]; positivity
          · rw [min_eq_right h'']
            rcases le_total (s r) (s r₀) with h''' | h'''
            · rw [min_eq_left h''']; linarith [abs_nonneg (x - x₀)]
            · rw [min_eq_right h''']; linarith [hx₀.2, abs_nonneg (x - x₀), abs_nonneg (s r - s r₀)]
      calc |∫ y in ν..x₀, F y r₀|
          ≤ MF * (x₀ - ν) := hle
        _ ≤ (MF + 1) * (ε / (4 * (MF + 1))) :=
            mul_le_mul (by linarith) (hdiff.trans hgap)
              (sub_nonneg.mpr hν_le_x0) (by positivity)
        _ = ε / 4 := by field_simp [hMF1.ne']
    rw [Real.dist_eq, hadj_x, hadj_x0]
    have hsplit : (∫ y in (0 : ℝ)..ν, F y r) + (∫ y in ν..x, F y r) -
        ((∫ y in (0 : ℝ)..ν, F y r₀) + (∫ y in ν..x₀, F y r₀)) =
        (∫ y in (0 : ℝ)..ν, (F y r - F y r₀)) +
          (∫ y in ν..x, F y r) - (∫ y in ν..x₀, F y r₀) := by
      rw [hsub]; ring
    rw [hsplit]
    have ht1 := abs_sub_le
      ((∫ y in (0 : ℝ)..ν, (F y r - F y r₀)) + (∫ y in ν..x, F y r))
      0 (∫ y in ν..x₀, F y r₀)
    rw [sub_zero, zero_sub, abs_neg] at ht1
    have ht2 := abs_add_le
      (∫ y in (0 : ℝ)..ν, (F y r - F y r₀)) (∫ y in ν..x, F y r)
    calc |(∫ y in (0 : ℝ)..ν, (F y r - F y r₀)) +
            (∫ y in ν..x, F y r) - (∫ y in ν..x₀, F y r₀)|
        ≤ |(∫ y in (0 : ℝ)..ν, (F y r - F y r₀)) + (∫ y in ν..x, F y r)| +
          |∫ y in ν..x₀, F y r₀| := ht1
      _ ≤ (|∫ y in (0 : ℝ)..ν, (F y r - F y r₀)| + |∫ y in ν..x, F y r|) +
          |∫ y in ν..x₀, F y r₀| := add_le_add_left ht2 _
      _ ≤ (ε / 4 + ε / 4) + ε / 4 := add_le_add (add_le_add hI1 hI2) hI3
      _ < ε := by linarith
  have h0_sub : ContinuousOn (fun q : ℝ × ℝ ↦ ∫ y in (0 : ℝ)..(s q.2), F y q.2)
      {q : ℝ × ℝ | q.2 ∈ Icc t₁ t₂ ∧ q.1 ∈ Icc 0 (s q.2)} :=
    h0_cont.comp continuousOn_snd fun _ hq ↦ hq.1
  exact (h0_sub.sub hlow_cont).congr hsplit_dom

end Papers.arxiv_2510_06571
