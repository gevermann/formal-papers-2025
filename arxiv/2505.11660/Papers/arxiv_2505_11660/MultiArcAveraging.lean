module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Noah Lifset and Ryan P. Russell,
   "Advancing Averaged Primer Vector Theory with Bang-Bang Control and Eclipsing",
   arXiv:2505.11660 (v1), https://arxiv.org/abs/2505.11660, DOI:
   https://doi.org/10.2514/1.G009348. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.Quadrature.GaussLegendreLobatto
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
public import Papers.arxiv_2505_11660.SwitchingPolynomial

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Orbital Averaging, Multi-Arc Leibniz Decomposition, and Eclipsing Regularization

Formalizes the single-arc and multi-arc orbital averaging theory, implicit root sensitivities,
eclipsing singularity regularization, and multi-arc evaluation algorithm of Lifset and Russell
(2026), *Advancing Averaged Primer Vector Theory with Bang-Bang Control and Eclipsing*
(`arXiv:2505.11660v1`):

* Change of integration variable from time $t \in [-T_0/2, T_0/2]$ to true longitude
  $L \in [-\pi, \pi]$ via $s = n / \dot{L}$, 9-state augmented state/costate vectors, and
  single-arc Gauss–Legendre quadrature (`sec:averaging_basic`, Eqs. 19–25) built on
  `Quadrature.gaussLegendreUnitRule`.
* Multi-arc Hamiltonian decomposition across switching and eclipsing roots (Eq. 29), the
  Leibniz integral rule with parameter-dependent limits (Eq. 30), and the multi-arc averaged
  costate and state equations of motion (Eqs. 31–32, `fig:multiarc`, `fig:multiarc_math`).
* Adaptive arc quadrature count $n_j = q [1 + 2\,\mathrm{round}(L_j^* - L_{j-1}^*)]$ (Eq. 33)
  and implicit root sensitivities $dL_j^*/d\mathbf{x}, dL_j^*/d\bm{\lambda}$ (Eqs. 34–35),
  including proof that Leibniz boundary jumps cancel identically at switching roots ($S = 0$).
* Eclipsing singularity analysis as $\Delta L \to 0^+$ (`sec:singularity`, Eq. 36) and the $C^7$
  polynomial regularization $k_e(\Delta L) = \frac{1}{256}(15625\Delta L^3 - 1875\Delta L^2 + 4)^4$
  for $\Delta L < \Delta L^\star = 0.08$ (Eqs. 37–39, `fig:ke_fix`), plus Algorithm 1 (`alg:cap`).

## Main declarations

* `orbitalTimeScaleFactor`, `timeAveragedHamiltonian`, `longitudeAveragedHamiltonian`,
  `timeAveragedHamiltonian_eq_longitudeAveraged`: true-longitude orbital averaging (Eq. 19).
* `gaussLegendreIntervalApprox`, `singleArcStateDerivApprox`, `singleArcCostateDerivApprox`:
  Gauss–Legendre quadrature on `[-π, π]` and `[a, b]` (Eqs. 23–25).
* `multiArcAveragedHamiltonian`, `leibniz_integral_rule`, `multiArcCostateDeriv`,
  `multiArcStateDeriv`: multi-arc averaged dynamics and Leibniz boundary terms (Eqs. 29–32).
* `switchingRootSensitivityX`, `switchingRootSensitivityLam`, `eclipseRootSensitivityX`,
  `switching_boundary_jump_vanishes`: implicit root derivatives and switch-jump cancellation
  (Eqs. 34–35).
* `eclipseArcThreshold`, `regularizedEclipsePoly`, `regularizedEclipseFactor`,
  `regularizedEclipsePoly_factorization`, `eclipse_singularity_regularized_vanishes`:
  $C^7$ eclipsing singularity removal (Eqs. 36–39).
* `multiArcAveragedStep`: Algorithm 1 (`alg:cap`).

## Source correspondence

* `sec:averaging_basic`, Eqs. (19)–(25), `sec:averaging_multi`, Eqs. (29)–(35), `fig:multiarc`,
  `fig:multiarc_math`, `sec:singularity`, Eqs. (36)–(39), `fig:ke_fix`, and Algorithm 1
  (`alg:cap`) in `main_updated.tex`.
-/

namespace Papers.arxiv_2505_11660

noncomputable section

public section

/-! ### 1. Orbital Averaging and Single-Arc Gauss–Legendre Quadrature (Eqs. 19–25) -/

/-- Longitude-to-time scaling factor `s = n / \dot{L}` (Eq. 19). -/
def orbitalTimeScaleFactor (n LDot : ℝ) : ℝ :=
  n / LDot

theorem orbitalTimeScaleFactor_def (n LDot : ℝ) :
    orbitalTimeScaleFactor n LDot = n / LDot := by
  unfold orbitalTimeScaleFactor; rfl

/-- Time-averaged Hamiltonian `\tilde{H} = \frac{1}{T_0} \int_{-T_0/2}^{T_0/2} H(t) \, dt`
(Eq. 19). -/
def timeAveragedHamiltonian (T₀ : ℝ) (H : ℝ → ℝ) : ℝ :=
  (1 / T₀) * ∫ t in (-T₀ / 2)..(T₀ / 2), H t

/-- True-longitude-averaged Hamiltonian
`\tilde{H} = \frac{1}{2\pi} \int_{-\pi}^{\pi} s(L) H(L) \, dL` (Eq. 19). -/
def longitudeAveragedHamiltonian (n : ℝ) (LDot H : ℝ → ℝ) : ℝ :=
  (1 / (2 * Real.pi)) * ∫ L in (-Real.pi)..Real.pi, orbitalTimeScaleFactor n (LDot L) * H L

/-- Equivalence of time-averaged and true-longitude-averaged Hamiltonians (Eq. 19) under the
differentiable longitude-to-time map `t = \varphi(L)` with `d\varphi/dL = 1/\dot{L}` and
`T_0 n = 2\pi`. -/
theorem timeAveragedHamiltonian_eq_longitudeAveraged {T₀ n : ℝ} (hT₀ : T₀ ≠ 0)
    (hperiod : T₀ * n = 2 * Real.pi) {φ LDot H : ℝ → ℝ}
    (hφ_left : φ (-Real.pi) = -T₀ / 2) (hφ_right : φ Real.pi = T₀ / 2)
    (hφ_deriv : ∀ L ∈ Set.uIcc (-Real.pi) Real.pi, HasDerivAt φ (1 / LDot L) L)
    (hLDot_cont : ContinuousOn (fun L ↦ 1 / LDot L) (Set.uIcc (-Real.pi) Real.pi))
    (hH_cont : Continuous H) :
    timeAveragedHamiltonian T₀ H = longitudeAveragedHamiltonian n LDot (fun L ↦ H (φ L)) := by
  unfold timeAveragedHamiltonian longitudeAveragedHamiltonian
  have hcov :
      ∫ L in (-Real.pi)..Real.pi, H (φ L) * (1 / LDot L) =
        ∫ t in (-T₀ / 2)..(T₀ / 2), H t := by
    rw [← hφ_left, ← hφ_right]
    exact intervalIntegral.integral_comp_mul_deriv hφ_deriv hLDot_cont hH_cont
  have hintegrand :
      (fun L ↦ orbitalTimeScaleFactor n (LDot L) * H (φ L)) =
        (fun L ↦ n * (H (φ L) * (1 / LDot L))) := by
    ext L
    rw [orbitalTimeScaleFactor_def]
    ring
  rw [hintegrand, intervalIntegral.integral_const_mul, hcov]
  have hpi : (2 * Real.pi) ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
  have hscale : 1 / T₀ = 1 / (2 * Real.pi) * n := by
    calc
      1 / T₀ = n / (T₀ * n) := by
        have hn : n ≠ 0 := fun hn0 ↦ hpi (by rw [← hperiod, hn0, mul_zero])
        field_simp [hT₀, hn]
      _ = n / (2 * Real.pi) := by rw [hperiod]
      _ = 1 / (2 * Real.pi) * n := by ring
  rw [hscale, mul_assoc]

/-- Augmented 9-state vector `\mathbf{x}_9 = [\mathbf{x}^T, m]^T` (Eq. 22). -/
def augmentedState9 (x : Fin 8 → ℝ) (m : ℝ) : Fin 9 → ℝ :=
  Fin.snoc x m

/-- Augmented 9-costate vector `\bm{\lambda}_9 = [\bm{\lambda}^T, \lambda_m]^T` (Eq. 22). -/
def augmentedCostate9 (lam : Fin 8 → ℝ) (lamM : ℝ) : Fin 9 → ℝ :=
  Fin.snoc lam lamM

/-- `(n + 1)`-point Gauss–Legendre quadrature approximation on `[a, b]` via
`Quadrature.gaussLegendreUnitRule n` (Eq. 23). -/
def gaussLegendreIntervalApprox (n : ℕ) (a b : ℝ) (f : ℝ → ℝ) : ℝ :=
  (Quadrature.gaussLegendreUnitRule n).evalInterval a (b - a) f

/-- Standard `[-1, 1]` Gauss–Legendre node `z_i = 2 \xi_i - 1` associated to unit node
`\xi_i \in [0, 1]`. -/
def gaussLegendreStdNode (n : ℕ) (i : Fin (n + 1)) : ℝ :=
  2 * Quadrature.gaussLegendreUnitNodes n i - 1

/-- Standard `[-1, 1]` Gauss–Legendre weight `w_i = 2 w_i^{[0,1]}`. -/
def gaussLegendreStdWeight (n : ℕ) (i : Fin (n + 1)) : ℝ :=
  2 * (Quadrature.gaussLegendreUnitRule n).weights i

/-- Equivalence of `gaussLegendreIntervalApprox` with the midpoint-scaled `[-1, 1]` formula
`\frac{b - a}{2} \sum_{i=1}^{n+1} w_i f(\frac{b - a}{2} z_i + \frac{a + b}{2})` (Eq. 23). -/
theorem gaussLegendreIntervalApprox_midpoint_form (n : ℕ) (a b : ℝ) (f : ℝ → ℝ) :
    gaussLegendreIntervalApprox n a b f =
      ((b - a) / 2) * ∑ i : Fin (n + 1),
        gaussLegendreStdWeight n i *
          f (((b - a) / 2) * gaussLegendreStdNode n i + (a + b) / 2) := by
  unfold gaussLegendreIntervalApprox gaussLegendreStdWeight gaussLegendreStdNode
  rw [Quadrature.UnitRule.evalInterval_apply, smul_eq_mul, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have harg :
      a + (b - a) * (Quadrature.gaussLegendreUnitRule n).nodes i =
        ((b - a) / 2) * (2 * Quadrature.gaussLegendreUnitNodes n i - 1) + (a + b) / 2 := by
    rw [Quadrature.gaussLegendreUnitRule_nodes]
    ring
  rw [smul_eq_mul, harg]
  ring

/-- Polynomial exactness of `gaussLegendreIntervalApprox n` up to degree `2 * n + 1` (Eq. 23). -/
theorem gaussLegendreIntervalApprox_exact_poly (n : ℕ) (a b : ℝ) {p : Polynomial ℝ}
    (hp : p.natDegree ≤ 2 * n + 1) :
    gaussLegendreIntervalApprox n a b (fun L ↦ p.eval L) = ∫ L in a..b, p.eval L := by
  unfold gaussLegendreIntervalApprox
  have h := (Quadrature.isExactOfDegree_gaussLegendreUnitRule n).evalInterval_poly a (b - a) hp
  simpa [add_sub_cancel] using h

/-- Single-arc Gauss–Legendre state derivative approximation `\dot{\mathbf{x}}` on `[-\pi, \pi]`
with `L_i = \pi z_i` (Eq. 24). -/
def singleArcStateDerivApprox (n : ℕ) (sDHdLam : ℝ → Fin 9 → ℝ) (k : Fin 9) : ℝ :=
  (1 / 2) * ∑ i : Fin (n + 1),
    gaussLegendreStdWeight n i * sDHdLam (Real.pi * gaussLegendreStdNode n i) k

/-- Single-arc Gauss–Legendre costate derivative approximation `\dot{\bm{\lambda}}` on
`[-\pi, \pi]` with `L_i = \pi z_i` (Eq. 25). -/
def singleArcCostateDerivApprox (n : ℕ) (dsHdX : ℝ → Fin 9 → ℝ) (k : Fin 9) : ℝ :=
  -(1 / 2) * ∑ i : Fin (n + 1),
    gaussLegendreStdWeight n i * dsHdX (Real.pi * gaussLegendreStdNode n i) k

/-! ### 2. Multi-Arc Averaging, Leibniz Integral Rule, and Root Sensitivities (Eqs. 29–35) -/

/-- Multi-arc averaged Hamiltonian `\tilde{H} = \frac{1}{2\pi} \sum_{j=1}^M
\int_{L_{j-1}^*}^{L_j^*} s_j H_j \, dL` across `M` switching/eclipsing arcs (Eq. 29). -/
def multiArcAveragedHamiltonian {M : ℕ} (LStar : Fin (M + 1) → ℝ)
    (arcIntegrand : Fin M → ℝ → ℝ) : ℝ :=
  (1 / (2 * Real.pi)) * ∑ j : Fin M, ∫ L in (LStar j.castSucc)..(LStar j.succ), arcIntegrand j L

/-- Additivity of the multi-arc decomposition on `[-\pi, \pi]` when `L_0^* = -\pi` and
`L_M^* = \pi` (Eq. 29). -/
theorem multiArcAveragedHamiltonian_eq_single_integral {M : ℕ} (LStar : Fin (M + 1) → ℝ)
    (hleft : LStar 0 = -Real.pi) (hright : LStar (Fin.last M) = Real.pi)
    (f : ℝ → ℝ) (hf : IntervalIntegrable f MeasureTheory.volume (-Real.pi) Real.pi)
    (hmono : Monotone LStar) :
    multiArcAveragedHamiltonian LStar (fun _ ↦ f) =
      (1 / (2 * Real.pi)) * ∫ L in (-Real.pi)..Real.pi, f L := by
  unfold multiArcAveragedHamiltonian
  congr 1
  let LNat : ℕ → ℝ := fun k ↦ if hk : k ≤ M then LStar ⟨k, Nat.lt_succ_of_le hk⟩ else 0
  have hint : ∀ k < M,
      IntervalIntegrable f MeasureTheory.volume (LNat k) (LNat (k + 1)) := by
    intro k hk
    have hk0 : k ≤ M := hk.le
    have hk1 : k + 1 ≤ M := hk
    simp only [LNat, hk0, hk1, ↓reduceDIte]
    refine hf.mono_set (Set.uIcc_subset_uIcc ?_ ?_)
    · rw [← hleft, ← hright]
      exact Set.mem_uIcc_of_le (hmono (Fin.zero_le _)) (hmono (Fin.le_last _))
    · rw [← hleft, ← hright]
      exact Set.mem_uIcc_of_le (hmono (Fin.zero_le _)) (hmono (Fin.le_last _))
  have hsum_nat := intervalIntegral.sum_integral_adjacent_intervals hint
  have hL0 : LNat 0 = -Real.pi := by simp [LNat, ← hleft]
  have hLM : LNat M = Real.pi := by simp [LNat, Fin.last, ← hright]
  rw [hL0, hLM] at hsum_nat
  rw [← hsum_nat, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hj0 : (j : ℕ) ≤ M := Nat.le_of_lt j.isLt
  have hj1 : (j : ℕ) + 1 ≤ M := j.isLt
  have h1 : LStar j.castSucc = LNat (j : ℕ) := by
    simp only [LNat, hj0, ↓reduceDIte]
    rfl
  have h2 : LStar j.succ = LNat ((j : ℕ) + 1) := by
    simp only [LNat, hj1, ↓reduceDIte]
    rfl
  rw [h1, h2]

/-- Leibniz integral rule for differentiation under an integral sign with parameter-dependent
limits (Eq. 30):
`\frac{d}{dx} \int_{a(x)}^{b(x)} f(x, t) \, dt = f(x, b(x)) b'(x) - f(x, a(x)) a'(x) +
\int_{a(x)}^{b(x)} \frac{\partial f}{\partial x}(x, t) \, dt`. -/
theorem leibniz_integral_rule {f fx : ℝ → ℝ → ℝ} {a b : ℝ → ℝ} {x₀ a' b' K : ℝ}
    (ha : HasDerivAt a a' x₀) (hb : HasDerivAt b b' x₀)
    (hf_meas : ∀ᶠ x in nhds x₀, MeasureTheory.AEStronglyMeasurable (f x) MeasureTheory.volume)
    (hf_int : IntervalIntegrable (f x₀) MeasureTheory.volume (a x₀) (b x₀))
    (hfx_meas : MeasureTheory.AEStronglyMeasurable (fx x₀) MeasureTheory.volume)
    (hf_bound : ∀ᶠ x in nhds x₀, ∀ t, ‖fx x t‖ ≤ K)
    (hf_deriv : ∀ᶠ x in nhds x₀, ∀ t, HasDerivAt (fun u ↦ f u t) (fx x t) x)
    (hf_cont : Continuous (fun p : ℝ × ℝ ↦ f p.1 p.2)) :
    HasDerivAt (fun x ↦ ∫ t in (a x)..(b x), f x t)
      (f x₀ (b x₀) * b' - f x₀ (a x₀) * a' + ∫ t in (a x₀)..(b x₀), fx x₀ t) x₀ := by
  let a₀ := a x₀
  let b₀ := b x₀
  have hf_x_cont : ∀ x, Continuous (f x) := fun x ↦
    hf_cont.comp (continuous_const.prodMk continuous_id)
  obtain ⟨δ, hδ_pos, hδ_prop⟩ := Metric.eventually_nhds_iff.mp (hf_bound.and hf_deriv)
  have hF1 : HasDerivAt (fun x ↦ ∫ t in a₀..b₀, f x t) (∫ t in a₀..b₀, fx x₀ t) x₀ := by
    have h_set : ∀ (u v : ℝ),
        MeasureTheory.IntegrableOn (f x₀) (Set.Ioc u v) MeasureTheory.volume →
        HasDerivAt (fun x ↦ ∫ t in Set.Ioc u v, f x t) (∫ t in Set.Ioc u v, fx x₀ t) x₀ := by
      intro u v hint_uv
      have hs : Metric.ball x₀ δ ∈ nhds x₀ := Metric.ball_mem_nhds x₀ hδ_pos
      have hF_meas' : ∀ᶠ x in nhds x₀,
          MeasureTheory.AEStronglyMeasurable (f x)
            (MeasureTheory.volume.restrict (Set.Ioc u v)) :=
        hf_meas.mono fun _ hx ↦ hx.restrict
      have h_bound : ∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Ioc u v)),
          ∀ x ∈ Metric.ball x₀ δ, ‖fx x t‖ ≤ K :=
        Filter.Eventually.of_forall fun t x hx ↦ (hδ_prop (Metric.mem_ball.mp hx)).1 t
      have hbound_int : MeasureTheory.Integrable (fun _ : ℝ ↦ K)
          (MeasureTheory.volume.restrict (Set.Ioc u v)) :=
        MeasureTheory.integrableOn_const (hs := measure_Ioc_lt_top.ne)
      have h_diff : ∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Ioc u v)),
          ∀ x ∈ Metric.ball x₀ δ, HasDerivAt (fun y ↦ f y t) (fx x t) x :=
        Filter.Eventually.of_forall fun t x hx ↦ (hδ_prop (Metric.mem_ball.mp hx)).2 t
      exact (_root_.hasDerivAt_integral_of_dominated_loc_of_deriv_le hs hF_meas' hint_uv
        hfx_meas.restrict h_bound hbound_int h_diff).2
    exact (h_set a₀ b₀ hf_int.1).sub (h_set b₀ a₀ hf_int.2)
  have h_endpoint : ∀ {c : ℝ → ℝ} {c' : ℝ}, HasDerivAt c c' x₀ →
      HasDerivAt (fun x ↦ ∫ t in (c x₀)..(c x), f x t) (f x₀ (c x₀) * c') x₀ := by
    intro c c' hc
    set c₀ := c x₀
    have hftc : HasDerivAt (fun u ↦ ∫ t in c₀..u, f x₀ t) (f x₀ c₀) c₀ :=
      intervalIntegral.integral_hasDerivAt_right ((hf_x_cont x₀).intervalIntegrable c₀ c₀)
        ((hf_x_cont x₀).stronglyMeasurableAtFilter _ _) (hf_x_cont x₀).continuousAt
    have hcomp : HasDerivAt (fun x ↦ ∫ t in c₀..(c x), f x₀ t) (f x₀ c₀ * c') x₀ := by
      simpa [Function.comp_def, smul_eq_mul, mul_comm] using hftc.comp x₀ hc
    rw [hasDerivAt_iff_isLittleO_nhds_zero] at hcomp ⊢
    have hrem : (fun h : ℝ ↦ ∫ t in c₀..(c (x₀ + h)), (f (x₀ + h) t - f x₀ t)) =o[nhds 0]
        (fun h : ℝ ↦ h) := by
      rw [Asymptotics.isLittleO_iff]
      intro ε hε
      have hlim : Filter.Tendsto (fun h : ℝ ↦ (|K| + 1) * |c (x₀ + h) - c₀|)
          (nhds 0) (nhds 0) := by
        have hshift : ContinuousAt (fun h : ℝ ↦ c (x₀ + h)) 0 := by
          have hc' : ContinuousAt c (x₀ + 0) := by simpa using hc.continuousAt
          exact hc'.comp (continuousAt_const.add continuousAt_id)
        have hca : ContinuousAt (fun h : ℝ ↦ (|K| + 1) * |c (x₀ + h) - c₀|) 0 :=
          continuousAt_const.mul (hshift.sub continuousAt_const).abs
        simpa [c₀] using hca.tendsto
      have hev_c : ∀ᶠ h : ℝ in nhds 0, (|K| + 1) * |c (x₀ + h) - c₀| ≤ ε := by
        filter_upwards [Metric.tendsto_nhds.mp hlim ε hε] with h hh
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hh
        exact hh.le
      have hev_h : ∀ᶠ h : ℝ in nhds 0, dist (x₀ + h) x₀ < δ := by
        have hball : ∀ᶠ h : ℝ in nhds (0 : ℝ), dist h 0 < δ :=
          Metric.ball_mem_nhds (0 : ℝ) hδ_pos
        filter_upwards [hball] with h hh
        simpa [Real.dist_eq, add_sub_cancel_left] using hh
      filter_upwards [hev_c, hev_h] with h hh_c hh_ball
      have hmvt : ∀ t, ‖f (x₀ + h) t - f x₀ t‖ ≤ (|K| + 1) * ‖(x₀ + h) - x₀‖ := by
        intro t
        refine (convex_ball x₀ δ).norm_image_sub_le_of_norm_hasDerivWithin_le
          (f := fun u ↦ f u t) (f' := fun u ↦ fx u t) ?_ ?_ (Metric.mem_ball_self hδ_pos)
          hh_ball
        · intro u hu
          exact ((hδ_prop hu).2 t).hasDerivWithinAt
        · intro u hu
          linarith [(hδ_prop hu).1 t, le_abs_self K]
      have hint_bound : ‖∫ t in c₀..(c (x₀ + h)), (f (x₀ + h) t - f x₀ t)‖ ≤
          ((|K| + 1) * |h|) * |c (x₀ + h) - c₀| := by
        refine intervalIntegral.norm_integral_le_of_norm_le_const fun t _ ↦ ?_
        simpa [Real.norm_eq_abs, add_sub_cancel_left] using hmvt t
      calc ‖∫ t in c₀..(c (x₀ + h)), (f (x₀ + h) t - f x₀ t)‖
          ≤ ((|K| + 1) * |h|) * |c (x₀ + h) - c₀| := hint_bound
        _ = ((|K| + 1) * |c (x₀ + h) - c₀|) * |h| := by ring
        _ ≤ ε * ‖h‖ := by
          rw [Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_right hh_c (abs_nonneg h)
    have hsplit : (fun h : ℝ ↦ (∫ t in c₀..(c (x₀ + h)), f (x₀ + h) t) -
        (∫ t in c₀..c₀, f x₀ t) - h • (f x₀ c₀ * c')) =
        (fun h : ℝ ↦ (∫ t in c₀..(c (x₀ + h)), (f (x₀ + h) t - f x₀ t)) +
          ((∫ t in c₀..(c (x₀ + h)), f x₀ t) - (∫ t in c₀..c₀, f x₀ t) -
            h • (f x₀ c₀ * c'))) := by
      ext h
      rw [intervalIntegral.integral_sub ((hf_x_cont (x₀ + h)).intervalIntegrable _ _)
        ((hf_x_cont x₀).intervalIntegrable _ _)]
      ring
    rw [hsplit]
    exact hrem.add hcomp
  have hsum_fn : (fun x ↦ ∫ t in (a x)..(b x), f x t) =
      (fun x ↦ (∫ t in b₀..(b x), f x t) - (∫ t in a₀..(a x), f x t) +
        (∫ t in a₀..b₀, f x t)) := by
    ext x
    have h1 : (∫ t in a₀..b₀, f x t) + (∫ t in b₀..(b x), f x t) =
        ∫ t in a₀..(b x), f x t :=
      intervalIntegral.integral_add_adjacent_intervals
        ((hf_x_cont x).intervalIntegrable a₀ b₀) ((hf_x_cont x).intervalIntegrable b₀ (b x))
    have h2 : (∫ t in (a x)..a₀, f x t) + (∫ t in a₀..(b x), f x t) =
        ∫ t in (a x)..(b x), f x t :=
      intervalIntegral.integral_add_adjacent_intervals
        ((hf_x_cont x).intervalIntegrable (a x) a₀) ((hf_x_cont x).intervalIntegrable a₀ (b x))
    have h3 : ∫ t in (a x)..a₀, f x t = -∫ t in a₀..(a x), f x t :=
      intervalIntegral.integral_symm a₀ (a x)
    linarith
  rw [hsum_fn]
  have hcomb := ((h_endpoint hb).sub (h_endpoint ha)).add hF1
  convert hcomb using 1

/-- Multi-arc averaged costate derivative `\dot{\bm{\lambda}}` combining arc Gauss–Legendre
quadrature and Leibniz boundary terms (Eq. 31). -/
def multiArcCostateDeriv {M : ℕ} (LStar dLStarDX : Fin (M + 1) → ℝ)
    (nArc : Fin M → ℕ) (sH : Fin M → ℝ → ℝ) (dsHdX : Fin M → ℝ → ℝ) : ℝ :=
  -(1 / (2 * Real.pi)) * ∑ j : Fin M,
    let a := LStar j.castSucc
    let b := LStar j.succ
    let quad := ((b - a) / 2) * ∑ i : Fin (nArc j + 1),
      gaussLegendreStdWeight (nArc j) i *
        dsHdX j (((b - a) / 2) * gaussLegendreStdNode (nArc j) i + (a + b) / 2)
    let bdry := dLStarDX j.succ * sH j b - dLStarDX j.castSucc * sH j a
    quad + bdry

/-- Multi-arc averaged state derivative `\dot{\mathbf{x}}` combining arc Gauss–Legendre
quadrature and Leibniz boundary terms (Eq. 32). -/
def multiArcStateDeriv {M : ℕ} (LStar dLStarDLam : Fin (M + 1) → ℝ)
    (nArc : Fin M → ℕ) (sH : Fin M → ℝ → ℝ) (sDHdLam : Fin M → ℝ → ℝ) : ℝ :=
  (1 / (2 * Real.pi)) * ∑ j : Fin M,
    let a := LStar j.castSucc
    let b := LStar j.succ
    let quad := ((b - a) / 2) * ∑ i : Fin (nArc j + 1),
      gaussLegendreStdWeight (nArc j) i *
        sDHdLam j (((b - a) / 2) * gaussLegendreStdNode (nArc j) i + (a + b) / 2)
    let bdry := dLStarDLam j.succ * sH j b - dLStarDLam j.castSucc * sH j a
    quad + bdry

/-- Adaptive number of Gauss–Legendre quadrature points `n_j = q [1 + 2 \, \mathrm{round}(L_j^* -
L_{j-1}^*)]` on an arc of angular length `\Delta L_j = L_j^* - L_{j-1}^*` (Eq. 33). -/
def arcQuadratureCount (q : ℕ) (dL : ℝ) : ℕ :=
  q * (1 + 2 * Int.natAbs (round dL))

/-- Implicit switching-root sensitivity `dL_j^*/d\mathbf{x} = -(\partial S/\partial \mathbf{x}) /
(\partial S/\partial L)` (Eq. 34). -/
def switchingRootSensitivityX (dSdX dSdL : ℝ) : ℝ :=
  -(dSdX / dSdL)

/-- Implicit switching-root sensitivity `dL_j^*/d\bm{\lambda} = -(\partial S/\partial \bm{\lambda})
/ (\partial S/\partial L)` (Eq. 34). -/
def switchingRootSensitivityLam (dSdLam dSdL : ℝ) : ℝ :=
  -(dSdLam / dSdL)

/-- Implicit eclipse-root sensitivity `dL_j^*/d\mathbf{x} = -(\partial E/\partial \mathbf{x}) /
(\partial E/\partial L)` (Eq. 35). -/
def eclipseRootSensitivityX (dEdX dEdL : ℝ) : ℝ :=
  -(dEdX / dEdL)

/-- Implicit eclipse-root sensitivity `dL_j^*/d\bm{\lambda} = 0` because `E(\mathbf{x}, L)` is
independent of the costates `\bm{\lambda}` (Eq. 35). -/
def eclipseRootSensitivityLam : ℝ :=
  0

/-- Chain-rule derivation of Eq. (34): differentiating `S(p, L^*(p)) = 0` yields
`dL^*/dp = -(\partial S/\partial p)/(\partial S/\partial L)` whenever `\partial S/\partial L ≠ 0`.
-/
theorem implicit_root_sensitivity_eq {S : ℝ → ℝ → ℝ} {LStar : ℝ → ℝ} {p₀ dSdp dSdL dLdp : ℝ}
    (hdS : HasFDerivAt (fun q : ℝ × ℝ ↦ S q.1 q.2)
      (dSdp • ContinuousLinearMap.fst ℝ ℝ ℝ + dSdL • ContinuousLinearMap.snd ℝ ℝ ℝ)
      (p₀, LStar p₀))
    (hdL : HasDerivAt LStar dLdp p₀)
    (hconst : ∀ p, S p (LStar p) = 0)
    (hne : dSdL ≠ 0) :
    dLdp = -(dSdp / dSdL) := by
  have hcomp : HasDerivAt (fun p ↦ S p (LStar p)) (dSdp * 1 + dSdL * dLdp) p₀ := by
    have hpair : HasDerivAt (fun p ↦ (p, LStar p)) (1, dLdp) p₀ :=
      (hasDerivAt_id p₀).prodMk hdL
    have hraw := hdS.comp_hasDerivAt p₀ hpair
    simpa [Function.comp_def, smul_eq_mul] using hraw
  have hzero : HasDerivAt (fun _ : ℝ ↦ (0 : ℝ)) 0 p₀ := hasDerivAt_const p₀ 0
  have hcongr : (fun p ↦ S p (LStar p)) = (fun _ ↦ (0 : ℝ)) := funext hconst
  rw [hcongr] at hcomp
  have heq : dSdp * 1 + dSdL * dLdp = 0 := hcomp.unique hzero
  field_simp [hne]
  linarith

/-- Vanishing of the Leibniz boundary jump across a pure switching boundary (`S = 0`) where the
eclipsing factor `k_e` is unchanged across adjacent arcs: `s H(\sigma_1) - s H(\sigma_2) = 0`. -/
theorem switching_boundary_jump_vanishes {μ α tMin tMax c ke m s : ℝ} (hc : c ≠ 0)
    (x lam : Fin 8 → ℝ) (lamM σ₁ σ₂ : ℝ) (γ : Fin 3 → ℝ)
    (hS : switchingFunction μ c m x lam lamM = 0) :
    s * directionMinimizedHamiltonian μ α tMin tMax c ke σ₁ m x lam lamM γ -
      s * directionMinimizedHamiltonian μ α tMin tMax c ke σ₂ m x lam lamM γ = 0 := by
  rw [directionMinimizedHamiltonian_decomp hc x lam lamM γ (σ := σ₁),
    directionMinimizedHamiltonian_decomp hc x lam lamM γ (σ := σ₂),
    fullSwitchingFunction_eq, hS]
  ring

/-! ### 3. Eclipsing Singularity and C7 Polynomial Regularization (Eqs. 36–39, Algorithm 1) -/

/-- Critical eclipsing arc length threshold `\Delta L^\star = 0.08` radians (Eq. 38). -/
def eclipseArcThreshold : ℝ :=
  0.08

/-- Seventh-order-smooth regularization polynomial
`k_e(\Delta L) = \frac{1}{256} (15625 \Delta L^3 - 1875 \Delta L^2 + 4)^4` (Eq. 39). -/
def regularizedEclipsePoly (dL : ℝ) : ℝ :=
  (1 / 256) * (15625 * dL ^ 3 - 1875 * dL ^ 2 + 4) ^ 4

/-- Regularized multi-arc eclipsing factor `k_e(E, \Delta L)` (Eq. 37): `1` in sunlight (`E < 0`),
`0` in full shadow (`E > 0` and `\Delta L > \Delta L^\star`), and `regularizedEclipsePoly \Delta L`
for grazing eclipses (`E > 0` and `\Delta L \le \Delta L^\star`). -/
def regularizedEclipseFactor (E dL : ℝ) : ℝ :=
  if E < 0 then 1
  else if eclipseArcThreshold < dL then 0
  else regularizedEclipsePoly dL

/-- Boundary condition at zero eclipse arc length: `k_e(0) = 1` (Section 3.3). -/
theorem regularizedEclipsePoly_zero :
    regularizedEclipsePoly 0 = 1 := by
  unfold regularizedEclipsePoly
  norm_num

/-- Boundary condition at critical arc length `\Delta L^\star = 0.08`: `k_e(0.08) = 0`
(Section 3.3). -/
theorem regularizedEclipsePoly_threshold :
    regularizedEclipsePoly eclipseArcThreshold = 0 := by
  unfold regularizedEclipsePoly eclipseArcThreshold
  norm_num

/-- Exact root factorization `k_e(\Delta L) = (1 - \frac{25}{2}\Delta L)^8 (1 + 25\Delta L)^4`,
exhibiting the order-8 zero at `\Delta L^\star = 0.08 = 2/25` (`C^7` smooth transition into full
shadow). -/
theorem regularizedEclipsePoly_factorization (dL : ℝ) :
    regularizedEclipsePoly dL =
      (1 - (25 / 2) * dL) ^ 8 * (1 + 25 * dL) ^ 4 := by
  unfold regularizedEclipsePoly
  have hfac : 15625 * dL ^ 3 - 1875 * dL ^ 2 + 4 =
      4 * (1 - (25 / 2) * dL) ^ 2 * (1 + 25 * dL) := by ring
  rw [hfac]
  ring

/-- Nonnegativity of `regularizedEclipsePoly` for all `\Delta L \in \mathbb{R}`. -/
theorem regularizedEclipsePoly_nonneg (dL : ℝ) :
    0 ≤ regularizedEclipsePoly dL := by
  unfold regularizedEclipsePoly
  positivity

/-- Upper bound `regularizedEclipsePoly \Delta L \le 1` on `[0, 0.08]`. -/
theorem regularizedEclipsePoly_le_one {dL : ℝ} (hdL0 : 0 ≤ dL) (hdL1 : dL ≤ eclipseArcThreshold) :
    regularizedEclipsePoly dL ≤ 1 := by
  unfold eclipseArcThreshold at hdL1
  unfold regularizedEclipsePoly
  have hinner_nonneg : 0 ≤ 15625 * dL ^ 3 - 1875 * dL ^ 2 + 4 := by
    have hfac : 15625 * dL ^ 3 - 1875 * dL ^ 2 + 4 =
        4 * (1 - (25 / 2) * dL) ^ 2 * (1 + 25 * dL) := by ring
    rw [hfac]
    positivity
  have hinner_le : 15625 * dL ^ 3 - 1875 * dL ^ 2 + 4 ≤ 4 := by
    have hdiff : 4 - (15625 * dL ^ 3 - 1875 * dL ^ 2 + 4) =
        1875 * dL ^ 2 * (1 - (25 / 3) * dL) := by ring
    have hpos : 0 ≤ 1875 * dL ^ 2 * (1 - (25 / 3) * dL) := by
      have : 0 ≤ 1 - (25 / 3) * dL := by linarith
      positivity
    linarith
  have hpow : (15625 * dL ^ 3 - 1875 * dL ^ 2 + 4) ^ 4 ≤ 4 ^ 4 :=
    pow_le_pow_left₀ hinner_nonneg hinner_le 4
  linarith

/-- Singularity cancellation in Eq. (36): as `\Delta L \to 0^+`, `1 - k_e(\Delta L) = O(\Delta L^2)`
so the product `(dL^*_{\text{in}}/d\mathbf{x} - dL^*_{\text{out}}/d\mathbf{x}) (s_1 H_1 - s_2 H_2)`
with `|dL^*_{\text{in}}/d\mathbf{x} - dL^*_{\text{out}}/d\mathbf{x}| \le C / \Delta L` vanishes
linearly in `\Delta L`. -/
theorem eclipse_singularity_regularized_vanishes {C_sens C_ham dL : ℝ}
    (hdL_pos : 0 < dL) (hdL_le : dL ≤ eclipseArcThreshold)
    (hsens : |C_sens| * dL ≤ 1) (hC_ham : 0 ≤ C_ham) :
    |C_sens| * (C_ham * (1 - regularizedEclipsePoly dL)) ≤ C_ham * (3000 * dL) := by
  have hle1 : regularizedEclipsePoly dL ≤ 1 := regularizedEclipsePoly_le_one hdL_pos.le hdL_le
  unfold eclipseArcThreshold at hdL_le
  unfold regularizedEclipsePoly at hle1 ⊢
  have h1 : 1 - (1 / 256) * (15625 * dL ^ 3 - 1875 * dL ^ 2 + 4) ^ 4 ≤
      3000 * dL ^ 2 := by
    have hq : 15625 * dL ^ 3 - 1875 * dL ^ 2 + 4 =
        4 - 1875 * dL ^ 2 * (1 - (25 / 3) * dL) := by ring
    set δ := 1875 * dL ^ 2 * (1 - (25 / 3) * dL)
    have hδ_nonneg : 0 ≤ δ := by
      have : 0 ≤ 1 - (25 / 3) * dL := by linarith
      dsimp only [δ]; positivity
    have hδ_le : δ ≤ 1875 * dL ^ 2 := by
      dsimp only [δ]; nlinarith [sq_nonneg dL]
    have hδ_le4 : δ ≤ 4 := by
      have hfac : 4 - δ = 4 * (1 - (25 / 2) * dL) ^ 2 * (1 + 25 * dL) := by
        dsimp only [δ]; ring
      have hnonneg : 0 ≤ 4 * (1 - (25 / 2) * dL) ^ 2 * (1 + 25 * dL) := by positivity
      linarith
    have halg : 256 - (4 - δ) ^ 4 = δ * (256 - 96 * δ + 16 * δ ^ 2 - δ ^ 3) := by ring
    have hpoly_le : 256 - 96 * δ + 16 * δ ^ 2 - δ ^ 3 ≤ 256 := by
      have hsub : 96 * δ - 16 * δ ^ 2 + δ ^ 3 = δ * ((8 - δ) ^ 2 + 32) := by ring
      have hpos_sub : 0 ≤ δ * ((8 - δ) ^ 2 + 32) := by positivity
      linarith
    have h256 : 1 - (1 / 256) * (4 - δ) ^ 4 ≤ δ := by
      nlinarith
    rw [hq]
    linarith
  calc
    |C_sens| * (C_ham * (1 - (1 / 256) * (15625 * dL ^ 3 - 1875 * dL ^ 2 + 4) ^ 4))
        ≤ |C_sens| * (C_ham * (3000 * dL ^ 2)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 hC_ham) (abs_nonneg _)
    _ = (|C_sens| * dL) * (C_ham * (3000 * dL)) := by ring
    _ ≤ 1 * (C_ham * (3000 * dL)) :=
          mul_le_mul_of_nonneg_right hsens (by positivity)
    _ = C_ham * (3000 * dL) := one_mul _

/-- Algorithm 1 (`alg:cap`): multi-arc averaged dynamics evaluation given sorted boundary roots
`LStar : Fin (M + 1) → ℝ` (with `M = 0` representing the zero-root single-arc fallback),
per-arc midpoints `(S_mid, E_mid, dL_eclipse)`, quadrature tuning parameter `q`, and boundary
sensitivities. -/
def multiArcAveragedStep {M : ℕ} (q : ℕ)
    (singleArcX singleArcLam : Fin 9 → ℝ)
    (LStar : Fin (M + 1) → ℝ)
    (dLStarDX dLStarDLam : Fin (M + 1) → Fin 9 → ℝ)
    (S_mid E_mid dL_eclipse : Fin M → ℝ)
    (sH : Fin M → ℝ → ℝ → ℝ → ℝ)
    (sDHdLam dsHdX : Fin M → ℝ → ℝ → ℝ → Fin 9 → ℝ) :
    (Fin 9 → ℝ) × (Fin 9 → ℝ) :=
  if M = 0 then
    (singleArcX, singleArcLam)
  else
    let xDot : Fin 9 → ℝ := fun k ↦
      multiArcStateDeriv LStar (fun i ↦ dLStarDLam i k)
        (fun j ↦ arcQuadratureCount q (LStar j.succ - LStar j.castSucc))
        (fun j L ↦
          let σ := if S_mid j < 0 then (1 : ℝ) else 0
          let ke := regularizedEclipseFactor (E_mid j) (dL_eclipse j)
          sH j ke σ L)
        (fun j L ↦
          let σ := if S_mid j < 0 then (1 : ℝ) else 0
          let ke := regularizedEclipseFactor (E_mid j) (dL_eclipse j)
          sDHdLam j ke σ L k)
    let lamDot : Fin 9 → ℝ := fun k ↦
      multiArcCostateDeriv LStar (fun i ↦ dLStarDX i k)
        (fun j ↦ arcQuadratureCount q (LStar j.succ - LStar j.castSucc))
        (fun j L ↦
          let σ := if S_mid j < 0 then (1 : ℝ) else 0
          let ke := regularizedEclipseFactor (E_mid j) (dL_eclipse j)
          sH j ke σ L)
        (fun j L ↦
          let σ := if S_mid j < 0 then (1 : ℝ) else 0
          let ke := regularizedEclipseFactor (E_mid j) (dL_eclipse j)
          dsHdX j ke σ L k)
    (xDot, lamDot)

end

end

end Papers.arxiv_2505_11660
