module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Flank D. M. Bezerra, Silvia Sastre-Gómez,
   "Non-autonomous problem for a $2m$-th order semilinear nonlocal parabolic equation",
   arXiv:2507.20257v1, https://arxiv.org/abs/2507.20257, DOI:
   https://doi.org/10.1007/s00028-025-01174-7. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2507_20257/README.md.
-/

public import Papers.arxiv_2507_20257.AutonomousEnergy

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Autonomous Variational Existence for the $2m$-th Order Nonlocal Elliptic Problem

Existence of relative energy minimizers on order intervals and nontrivial unconstrained global
energy minimizers (weak solutions) for the autonomous $2m$-th order nonlocal elliptic problem
$$a\Big(\int_\Omega ((A + \lambda_0 I)u) u\,dx\Big)(A + \lambda_0 I) u = f(x, u)$$
in $H_0^m(\Omega) = \mathrm{W}_0^{m,2}(\Omega)$ for all $m \ge 1$ and $2m < N$ under standard
Lean axioms.

## Main declarations

- `Papers.arxiv_2507_20257.exists_relativeMinimizer_orderInterval`,
  `Papers.arxiv_2507_20257.exists_relativeMinimizer_orderInterval_of_ae_le_const`: direct-method
  relative energy minimizers on closed convex order intervals.
- `Papers.arxiv_2507_20257.primitive_ge_quadratic_sub_rpow_of_subcritical`,
  `Papers.arxiv_2507_20257.exists_neg_nonlocalEnergy`: strictly negative energy near zero
  under $a(0)\mu_1 < c_0$.
- `Papers.arxiv_2507_20257.exists_nontrivial_autonomousWeakSolution`,
  `Papers.arxiv_2507_20257.not_dissipative_and_ar_of_pos_C₀`: global nontrivial weak solution
  existence for $m \ge 1$ and compatibility remark on Eq. (8) vs Eq. (19).
- `Papers.arxiv_2507_20257.biharmonicEllipticForm`,
  `Papers.arxiv_2507_20257.norm_sq_le_ellipticForm_biharmonic`,
  `Papers.arxiv_2507_20257.exists_concrete_biharmonic_nontrivial_weakSolution`: concrete
  biharmonic ($m = 2, N = 5 > 4$) instantiation on $B(0, 1) \subset \mathbb{R}^5$.

## Source correspondence

Compiled source `NODEA_FB_SSG_25.tex` (`arXiv:2507.20257v1`):
- Section 1 (Eq. (8)) and Section 3 (Eq. (16), Eq. (17), Eq. (19), Eq. (20), and the minimization /
  negative-energy steps of Theorem 3.2, lines 541–660).

## Formalization notes

See `README.md#formalization-notes` for why higher-order ($m \ge 1$) Stampacchia truncation in
$\mathcal{M}$ is replaced by unconstrained global energy minimization and why positivity for $m = 1$
with constant supersolution $\overline{c} > 0$ is proved in `FirstOrderPositiveSolution`.
-/

public section

namespace Papers.arxiv_2507_20257

open Bornology Filter Function MeasureTheory Metric Set TopologicalSpace Topology
open scoped ENNReal InnerProductSpace

/-! ### 1. Direct-method relative minimization on order intervals -/

section RelativeMinimization

variable {N m : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin N))}

/-- Direct-method existence of a relative minimizer of `nonlocalEnergy` on the nonempty closed
convex order interval `{w : TauCeti.Wkp0 volume Ω 2 m | 0 ≤ w ∧ w ≤ u_bar}` for `m ≥ 1` on a
bounded open domain `Ω ⊆ ℝ^N`. -/
theorem exists_relativeMinimizer_orderInterval (hm : 1 ≤ m)
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin N))))
    {pA : TauCeti.Wkp0 volume Ω 2 m →L[ℝ] TauCeti.Wkp0 volume Ω 2 m →L[ℝ] ℝ}
    (hpA : ∀ w₁ w₂, pA w₁ w₂ = pA w₂ w₁) {lam₀ C₁ σ c₂ c₀ : ℝ} (hC₁ : 0 < C₁)
    (hcoerc : ∀ w : TauCeti.Wkp0 volume Ω 2 m, C₁ * ‖w‖ ^ 2 ≤ ellipticForm N m Ω pA lam₀ w w)
    {a : ℝ → ℝ} (ha : Continuous a) (hσ : 0 < σ) (ha_lb : ∀ s : ℝ, 0 ≤ s → σ ≤ a s)
    {F : EuclideanSpace ℝ (Fin N) → ℝ → ℝ}
    (hF_cont : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))), Continuous (F x))
    (hF_int : ∀ w : TauCeti.Wkp0 volume Ω 2 m,
      Integrable (fun x ↦ F x (wkp0ValueL2 N m Ω w x))
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))))
    (hF_ub : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))),
      ∀ y : ℝ, F x y ≤ c₂ * y ^ 2 + c₀)
    (hc₂ : c₂ * ‖wkp0ValueL2 N m Ω‖ ^ 2 < σ * C₁ / 2)
    {u_bar : TauCeti.Wkp0 volume Ω 2 m} (hu_bar : 0 ≤ u_bar) :
    ∃ u : TauCeti.Wkp0 volume Ω 2 m, 0 ≤ u ∧ u ≤ u_bar ∧
      IsMinOn (nonlocalEnergy N m Ω pA lam₀ a F)
        {w : TauCeti.Wkp0 volume Ω 2 m | 0 ≤ w ∧ w ≤ u_bar} u := by
  let M : Set (TauCeti.Wkp0 volume Ω 2 m) := {w | 0 ≤ w ∧ w ≤ u_bar}
  have hQ_nn : ∀ w, 0 ≤ ellipticForm N m Ω pA lam₀ w w := fun w ↦
    (mul_nonneg hC₁.le (sq_nonneg ‖w‖)).trans (hcoerc w)
  have hM_closed : TauCeti.IsWeakSeqClosed M :=
    (isClosed_wkp0OrderInterval 0 u_bar).isWeakSeqClosed_of_convex
      (convex_wkp0OrderInterval 0 u_bar)
  have hrefl := TauCeti.Wkp0.surjective_inclusionInDoubleDual (mu := volume) (Omega := Ω)
    (p := 2) (by norm_num) ENNReal.ofNat_ne_top m
  have hlsc := (isWeakSeqLowerSemicontinuous_nonlocalEnergy hm hΩ hpA hQ_nn ha
    (fun τ hτ ↦ hσ.le.trans (ha_lb τ hτ)) hF_cont hF_int hF_ub).isWeakSeqLowerSemicontinuousOn M
  have hcoerc_M :=
    (isNormCoercive_nonlocalEnergy hΩ hC₁ hcoerc ha hσ ha_lb hF_int hF_ub hc₂).isNormCoerciveOn M
  obtain ⟨u, hu_mem, hu_min, _⟩ := TauCeti.exists_isMinOn_of_isWeakSeqLowerSemicontinuousOn
    hrefl (nonempty_wkp0OrderInterval hu_bar) hM_closed hlsc (Or.inr hcoerc_M)
  exact ⟨u, hu_mem.1, hu_mem.2, fun w hw ↦ EReal.coe_le_coe_iff.mp (hu_min hw)⟩

/-- Relative minimization on `{w : TauCeti.Wkp0 volume Ω 2 m | 0 ≤ w ∧ w ≤ u_bar}` under an a.e.
upper bound `wkp0ValueL2 N m Ω u_bar x ≤ c_bar` and Carathéodory boundedness of `F` on
`[0, c_bar]`, without requiring global subquadratic growth at infinity. -/
theorem exists_relativeMinimizer_orderInterval_of_ae_le_const (hm : 1 ≤ m)
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin N))))
    {pA : TauCeti.Wkp0 volume Ω 2 m →L[ℝ] TauCeti.Wkp0 volume Ω 2 m →L[ℝ] ℝ}
    (hpA : ∀ w₁ w₂, pA w₁ w₂ = pA w₂ w₁) {lam₀ C₁ σ c_bar M_F : ℝ} (hC₁ : 0 < C₁)
    (hcoerc : ∀ w : TauCeti.Wkp0 volume Ω 2 m, C₁ * ‖w‖ ^ 2 ≤ ellipticForm N m Ω pA lam₀ w w)
    {a : ℝ → ℝ} (ha : Continuous a) (hσ : 0 < σ) (ha_lb : ∀ s : ℝ, 0 ≤ s → σ ≤ a s)
    {F : EuclideanSpace ℝ (Fin N) → ℝ → ℝ}
    (hF_cont : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))),
      ContinuousOn (F x) (Icc 0 c_bar))
    (hF_meas : ∀ y ∈ Icc (0 : ℝ) c_bar,
      AEStronglyMeasurable (fun x ↦ F x y)
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))))
    (hF_bdd : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))),
      ∀ y ∈ Icc (0 : ℝ) c_bar, |F x y| ≤ M_F)
    {u_bar : TauCeti.Wkp0 volume Ω 2 m} (hu_bar_nn : 0 ≤ u_bar) (hc_bar : 0 ≤ c_bar)
    (hu_bar_le : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))),
      wkp0ValueL2 N m Ω u_bar x ≤ c_bar) :
    ∃ u : TauCeti.Wkp0 volume Ω 2 m, 0 ≤ u ∧ u ≤ u_bar ∧
      IsMinOn (nonlocalEnergy N m Ω pA lam₀ a F)
        {w : TauCeti.Wkp0 volume Ω 2 m | 0 ≤ w ∧ w ≤ u_bar} u := by
  let μ := volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))
  have _ : IsFiniteMeasure μ := ⟨by rw [Measure.restrict_apply_univ]; exact hΩ.measure_lt_top⟩
  let clamp : ℝ → ℝ := fun y ↦ min c_bar (max 0 y)
  have hclamp_mem : ∀ y : ℝ, clamp y ∈ Icc (0 : ℝ) c_bar :=
    fun y ↦ ⟨le_min hc_bar (le_max_left 0 y), min_le_left c_bar _⟩
  let Ftilde : EuclideanSpace ℝ (Fin N) → ℝ → ℝ := fun x y ↦ F x (clamp y)
  have hFt_cont : ∀ᵐ x ∂μ, Continuous (Ftilde x) := hF_cont.mono fun _ hx ↦
    hx.comp_continuous (continuous_const.min (continuous_const.max continuous_id)) hclamp_mem
  have hFt_int : ∀ w : TauCeti.Wkp0 volume Ω 2 m,
      Integrable (fun x ↦ Ftilde x (wkp0ValueL2 N m Ω w x)) μ := fun w ↦
    (integrable_const (max M_F 0)).mono'
      (aestronglyMeasurable_caratheodory_comp hFt_cont
        (fun y ↦ hF_meas (clamp y) (hclamp_mem y))
        (Lp.aestronglyMeasurable (wkp0ValueL2 N m Ω w)))
      (hF_bdd.mono fun _ hx ↦
        (Real.norm_eq_abs _).trans_le ((hx _ (hclamp_mem _)).trans (le_max_left M_F 0)))
  have hFt_ub : ∀ᵐ x ∂μ, ∀ y : ℝ, Ftilde x y ≤ 0 * y ^ 2 + max M_F 0 :=
    hF_bdd.mono fun x hx y ↦ by
      linarith [(le_abs_self (Ftilde x y)).trans (hx _ (hclamp_mem y)), le_max_left M_F 0]
  obtain ⟨u, hu0, hu_le, hu_min⟩ := exists_relativeMinimizer_orderInterval hm hΩ hpA hC₁ hcoerc
    ha hσ ha_lb hFt_cont hFt_int hFt_ub (by rw [zero_mul]; positivity) hu_bar_nn
  have heq_on : ∀ w : TauCeti.Wkp0 volume Ω 2 m, 0 ≤ w → w ≤ u_bar →
      nonlocalEnergy N m Ω pA lam₀ a Ftilde w = nonlocalEnergy N m Ω pA lam₀ a F w := by
    intro w hw0 hw_le; rw [nonlocalEnergy_apply, nonlocalEnergy_apply]
    congr 1; refine integral_congr_ae ?_
    filter_upwards [(Lp.coeFn_nonneg (wkp0ValueL2 N m Ω w)).mpr (wkp0ValueL2_nonneg_iff.mp hw0),
      (Lp.coeFn_le (wkp0ValueL2 N m Ω w) (wkp0ValueL2 N m Ω u_bar)).mpr
        (wkp0ValueL2_le_iff.mp hw_le), hu_bar_le] with x hx0 hx_u hxu
    dsimp only [Ftilde, clamp]
    rw [max_eq_right (by simpa only [Pi.zero_apply] using hx0), min_eq_right (hx_u.trans hxu)]
  refine ⟨u, hu0, hu_le, fun w hw ↦ ?_⟩
  have h1 : nonlocalEnergy N m Ω pA lam₀ a Ftilde u ≤
      nonlocalEnergy N m Ω pA lam₀ a Ftilde w := hu_min hw
  rwa [heq_on u hu0 hu_le, heq_on w hw.1 hw.2] at h1

end RelativeMinimization

/-! ### 2. Small-amplitude Rayleigh–Ritz negativity $E(\delta \varphi_1) < 0$ -/

section RayleighRitzNegativity

/-- Subcritical Lipschitz growth of `f` ($1 \le \rho$, $\rho + 1 \le 2^*$) and local quadratic
coercivity $F(x, y) \ge \frac{c_0}{2} y^2$ on $[-r_0, r_0]$ yield
$F(x, y) \ge \frac{c_0}{2} y^2 - K_0 |y|^{2^*}$ globally a.e. -/
theorem primitive_ge_quadratic_sub_rpow_of_subcritical {N m : ℕ} (hm : 1 ≤ m) (hN : 2 * m < N)
    {α : Type*} [MeasurableSpace α] {μ : Measure α} {f F : α → ℝ → ℝ} {M₀ c ρ c₀ r₀ : ℝ}
    (hρ_lo : 1 ≤ ρ) (hρ_hi : ρ + 1 ≤ sobolevCriticalExp N m)
    (hf_cont : ∀ᵐ x ∂μ, Continuous (f x)) (hf0_bdd : ∀ᵐ x ∂μ, |f x 0| ≤ M₀)
    (hf_lip : ∀ᵐ x ∂μ, ∀ y₁ y₂ : ℝ,
      |f x y₁ - f x y₂| ≤ c * |y₁ - y₂| * (|y₁| ^ (ρ - 1) + |y₂| ^ (ρ - 1) + 1))
    (hF_prim : ∀ᵐ x ∂μ, ∀ y : ℝ, F x y = ∫ θ in (0 : ℝ)..y, f x θ) (hr₀ : 0 < r₀)
    (hF_loc : ∀ᵐ x ∂μ, ∀ y : ℝ, |y| ≤ r₀ → (c₀ / 2) * y ^ 2 ≤ F x y) :
    ∃ K₀ : ℝ, 0 ≤ K₀ ∧ ∀ᵐ x ∂μ, ∀ y : ℝ,
      (c₀ / 2) * y ^ 2 - K₀ * |y| ^ sobolevCriticalExp N m ≤ F x y := by
  let pStar := sobolevCriticalExp N m
  have hpStar_gt : 2 < pStar := two_lt_sobolevCriticalExp hm hN
  let K₀ : ℝ := max (c₀ / 2) 0 * r₀ ^ (2 - pStar) + max M₀ 0 * r₀ ^ (1 - pStar) +
    max c 0 * (r₀ ^ (ρ + 1 - pStar) / (ρ + 1) + r₀ ^ (2 - pStar))
  have hK₀_nn : 0 ≤ K₀ := by
    have hρ1 : 0 < ρ + 1 := by linarith
    have hr1 : 0 ≤ r₀ ^ (1 - pStar) := Real.rpow_nonneg hr₀.le _
    have hr2 : 0 ≤ r₀ ^ (2 - pStar) := Real.rpow_nonneg hr₀.le _
    have hr3 : 0 ≤ r₀ ^ (ρ + 1 - pStar) := Real.rpow_nonneg hr₀.le _
    positivity
  refine ⟨K₀, hK₀_nn, ?_⟩
  filter_upwards [abs_primitive_le_of_subcritical hρ_lo hf_cont hf0_bdd hf_lip hF_prim,
    hF_loc] with x hF_abs hloc y
  rcases le_or_gt |y| r₀ with hy_le | hy_gt
  · linarith [hloc y hy_le, mul_nonneg hK₀_nn (Real.rpow_nonneg (abs_nonneg y) pStar)]
  · have hrpow_dom : ∀ q ≤ pStar, |y| ^ q ≤ r₀ ^ (q - pStar) * |y| ^ pStar := fun q hq ↦ by
      have hpow_le := Real.rpow_le_rpow_of_exponent_le ((one_lt_div hr₀).mpr hy_gt).le hq
      rw [Real.div_rpow (abs_nonneg y) hr₀.le q,
        Real.div_rpow (abs_nonneg y) hr₀.le pStar] at hpow_le
      have hmul : |y| ^ q ≤ (r₀ ^ q / r₀ ^ pStar) * |y| ^ pStar :=
        ((div_le_iff₀ (Real.rpow_pos_of_pos hr₀ q)).mp hpow_le).trans_eq (by ring)
      rwa [← Real.rpow_sub hr₀ q pStar] at hmul
    have hy1 : |y| ≤ r₀ ^ (1 - pStar) * |y| ^ pStar := by
      simpa only [Real.rpow_one] using hrpow_dom 1 (by linarith)
    have hy2 : y ^ 2 ≤ r₀ ^ (2 - pStar) * |y| ^ pStar := by
      have h := hrpow_dom 2 hpStar_gt.le; rwa [Real.rpow_two, sq_abs] at h
    have hyρ := hrpow_dom (ρ + 1) hρ_hi
    have hneg_F : -(max M₀ 0 * |y| + max c 0 * (|y| ^ (ρ + 1) / (ρ + 1) + y ^ 2)) ≤ F x y := by
      have h1 := neg_le_of_abs_le (hF_abs y); rwa [sq_abs] at h1
    have hρ1_pos : 0 < ρ + 1 := by linarith
    have h1 := mul_le_mul_of_nonneg_left hy2 (le_max_right (c₀ / 2) 0)
    have h2 := mul_le_mul_of_nonneg_left hy1 (le_max_right M₀ 0)
    have h3 := mul_le_mul_of_nonneg_left
      (add_le_add (div_le_div_of_nonneg_right hyρ hρ1_pos.le) hy2) (le_max_right c 0)
    have hK_eq : K₀ * |y| ^ pStar = max (c₀ / 2) 0 * (r₀ ^ (2 - pStar) * |y| ^ pStar) +
        max M₀ 0 * (r₀ ^ (1 - pStar) * |y| ^ pStar) + max c 0 * (r₀ ^ (ρ + 1 - pStar) *
        |y| ^ pStar / (ρ + 1) + r₀ ^ (2 - pStar) * |y| ^ pStar) := by dsimp only [K₀]; ring
    linarith [mul_le_mul_of_nonneg_right (le_max_left (c₀ / 2) 0) (sq_nonneg y)]

/-- Existence of a normalized principal eigenfunction `φ₁` and small amplitude `δ > 0` with
`nonlocalEnergy N m Ω pA lam₀ a F (δ • φ₁) < 0` for any $m \ge 1, 2m < N$ whenever
`a 0 * firstEigenvalue N m Ω pA lam₀ < c₀`. -/
theorem exists_neg_nonlocalEnergy {N m : ℕ} (hm : 1 ≤ m) (hN : 2 * m < N)
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin N))))
    (hΩ_ne : (Ω : Set (EuclideanSpace ℝ (Fin N))).Nonempty)
    {pA : TauCeti.Wkp0 volume Ω 2 m →L[ℝ] TauCeti.Wkp0 volume Ω 2 m →L[ℝ] ℝ}
    (hpA : ∀ u v, pA u v = pA v u) {lam₀ C₁ : ℝ} (hC₁ : 0 < C₁)
    (hcoerc : ∀ w : TauCeti.Wkp0 volume Ω 2 m, C₁ * ‖w‖ ^ 2 ≤ ellipticForm N m Ω pA lam₀ w w)
    {a : ℝ → ℝ} (ha : Continuous a)
    {f F : EuclideanSpace ℝ (Fin N) → ℝ → ℝ} {M₀ c ρ c₀ r₀ : ℝ}
    (hρ_lo : 1 ≤ ρ) (hρ_hi : ρ + 1 ≤ sobolevCriticalExp N m)
    (hf_cont : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))), Continuous (f x))
    (hf_meas : ∀ y : ℝ, AEStronglyMeasurable (fun x ↦ f x y)
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))))
    (hf0_bdd : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))), |f x 0| ≤ M₀)
    (hf_lip : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))), ∀ y₁ y₂ : ℝ,
      |f x y₁ - f x y₂| ≤ c * |y₁ - y₂| * (|y₁| ^ (ρ - 1) + |y₂| ^ (ρ - 1) + 1))
    (hF_prim : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))),
      ∀ y : ℝ, F x y = ∫ θ in (0 : ℝ)..y, f x θ)
    (hr₀ : 0 < r₀)
    (hF_loc : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))),
      ∀ y : ℝ, |y| ≤ r₀ → (c₀ / 2) * y ^ 2 ≤ F x y)
    (hc₀ : a 0 * firstEigenvalue N m Ω pA lam₀ < c₀) :
    ∃ φ₁ : TauCeti.Wkp0 volume Ω 2 m,
      ‖wkp0ValueL2 N m Ω φ₁‖ = 1 ∧ φ₁ ≠ 0 ∧
      ellipticForm N m Ω pA lam₀ φ₁ φ₁ = firstEigenvalue N m Ω pA lam₀ ∧
      ∃ δ : ℝ, 0 < δ ∧ nonlocalEnergy N m Ω pA lam₀ a F (δ • φ₁) < 0 := by
  obtain ⟨φ₁, hφ₁_norm, hφ₁_ne, hφ₁_eig, _⟩ :=
    exists_firstEigenfunction hm hΩ hΩ_ne hpA hC₁ hcoerc
  refine ⟨φ₁, hφ₁_norm, hφ₁_ne, hφ₁_eig, ?_⟩
  let μ := volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))
  let μ₁ : ℝ := firstEigenvalue N m Ω pA lam₀
  have hμ₁_pos : 0 < μ₁ := firstEigenvalue_pos hΩ_ne hC₁ hcoerc
  obtain ⟨K₀, hK₀_nn, hF_lb⟩ := primitive_ge_quadratic_sub_rpow_of_subcritical hm hN hρ_lo
    hρ_hi hf_cont hf0_bdd hf_lip hF_prim hr₀ hF_loc
  let pStar := sobolevCriticalExp N m
  have hpStar_gt : 2 < pStar := two_lt_sobolevCriticalExp hm hN
  let ε : ℝ := (c₀ - a 0 * μ₁) / (4 * μ₁)
  obtain ⟨η, hη_pos, hη⟩ :=
    Metric.continuousAt_iff.mp ha.continuousAt ε (div_pos (sub_pos.mpr hc₀) (by positivity))
  let I_star : ℝ := ∫ x, |wkp0ValueL2 N m Ω φ₁ x| ^ pStar ∂μ
  let A : ℝ := K₀ * I_star
  have hA_nn : 0 ≤ A :=
    mul_nonneg hK₀_nn (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) pStar)
  let B : ℝ := (3 / 8 : ℝ) * (c₀ - a 0 * μ₁)
  have hB_pos : 0 < B := mul_pos (by norm_num) (sub_pos.mpr hc₀)
  let δ : ℝ := min (Real.sqrt (η / (2 * μ₁))) ((B / (2 * (A + 1))) ^ (1 / (pStar - 2)))
  have hδ_pos : 0 < δ :=
    lt_min (Real.sqrt_pos.mpr (by positivity)) (Real.rpow_pos_of_pos (by positivity) _)
  refine ⟨δ, hδ_pos, ?_⟩
  have hδ_sq_lt : δ ^ 2 * μ₁ < η := by
    have hsq :=
      (pow_le_pow_left₀ hδ_pos.le (min_le_left _ _) 2).trans_eq (Real.sq_sqrt (by positivity))
    linarith [mul_le_mul_of_nonneg_right hsq hμ₁_pos.le,
      show (η / (2 * μ₁)) * μ₁ = η / 2 by field_simp [hμ₁_pos.ne']]
  have hδ_rpow_le : A * δ ^ (pStar - 2) ≤ B / 2 := by
    have hexp : 0 < pStar - 2 := sub_pos.mpr hpStar_gt
    have hp := (Real.rpow_le_rpow hδ_pos.le (min_le_right _ _) hexp.le).trans_eq <| by
      rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hexp.ne', Real.rpow_one]
    calc A * δ ^ (pStar - 2) ≤ A * (B / (2 * (A + 1))) := mul_le_mul_of_nonneg_left hp hA_nn
      _ ≤ (A + 1) * (B / (2 * (A + 1))) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = B / 2 := by field_simp [(by linarith : A + 1 ≠ 0)]
  have hkirch_ub : (1 / 2 : ℝ) *
      (∫ s in (0 : ℝ)..(ellipticForm N m Ω pA lam₀ (δ • φ₁) (δ • φ₁)), a s) ≤
      (1 / 2 : ℝ) * (a 0 + ε) * (δ ^ 2 * μ₁) := by
    rw [show ellipticForm N m Ω pA lam₀ (δ • φ₁) (δ • φ₁) = δ ^ 2 * μ₁ by
      rw [ellipticForm_smul_left, ellipticForm_smul_right, hφ₁_eig]; dsimp [μ₁]; ring]
    have hmono := intervalIntegral.integral_mono_on (mul_nonneg (sq_nonneg δ) hμ₁_pos.le)
      (ha.intervalIntegrable (μ := volume) 0 _) intervalIntegrable_const
      (g := fun _ ↦ a 0 + ε) fun s hs ↦ by
        have hd := hη (by rw [Real.dist_eq, sub_zero, abs_of_nonneg hs.1]
                          exact hs.2.trans_lt hδ_sq_lt)
        rw [Real.dist_eq] at hd; linarith [le_abs_self (a s - a 0)]
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm (δ ^ 2 * μ₁)] at hmono
    linarith
  have hv_sq_int : Integrable (fun x ↦ (wkp0ValueL2 N m Ω φ₁ x) ^ 2) μ := by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs] using
      (Lp.memLp (wkp0ValueL2 N m Ω φ₁)).integrable_norm_rpow (by norm_num) ENNReal.ofNat_ne_top
  have hv_sq_val : ∫ x, (wkp0ValueL2 N m Ω φ₁ x) ^ 2 ∂μ = 1 := by
    simpa only [Real.norm_eq_abs, sq_abs, hφ₁_norm, one_pow] using
      Lp.integral_norm_sq_eq_norm_sq (wkp0ValueL2 N m Ω φ₁)
  have hv_star_int := integrable_rpow_abs_wkp0ValueL2 hm hN hΩ (by linarith) le_rfl φ₁
  have hF_int := integrable_primitive_of_subcritical hm hN hΩ hρ_lo hρ_hi hf_cont hf_meas
    hf0_bdd hf_lip hF_prim (δ • φ₁)
  have hlb_ae : (fun x ↦ (c₀ / 2) * δ ^ 2 * (wkp0ValueL2 N m Ω φ₁ x) ^ 2 -
      K₀ * δ ^ pStar * |wkp0ValueL2 N m Ω φ₁ x| ^ pStar) ≤ᵐ[μ]
      fun x ↦ F x (wkp0ValueL2 N m Ω (δ • φ₁) x) := by
    rw [map_smul]
    filter_upwards [hF_lb, Lp.coeFn_smul δ (wkp0ValueL2 N m Ω φ₁)] with x hfx hx
    rw [hx, Pi.smul_apply, smul_eq_mul]
    have hloc_x := hfx (δ * wkp0ValueL2 N m Ω φ₁ x)
    rw [abs_mul, abs_of_pos hδ_pos, Real.mul_rpow hδ_pos.le (abs_nonneg _)] at hloc_x; linarith
  have hint_F_lb : (c₀ / 2) * δ ^ 2 - K₀ * δ ^ pStar * I_star ≤
      ∫ x, F x (wkp0ValueL2 N m Ω (δ • φ₁) x) ∂μ := by
    have hlb_int : Integrable (fun x ↦ (c₀ / 2) * δ ^ 2 * (wkp0ValueL2 N m Ω φ₁ x) ^ 2 -
        K₀ * δ ^ pStar * |wkp0ValueL2 N m Ω φ₁ x| ^ pStar) μ :=
      (hv_sq_int.const_mul _).sub (hv_star_int.const_mul _)
    have hmono := integral_mono_ae hlb_int hF_int hlb_ae
    rwa [integral_sub (hv_sq_int.const_mul _) (hv_star_int.const_mul _),
      integral_const_mul, integral_const_mul, hv_sq_val, mul_one] at hmono
  have hδ_split : δ ^ pStar = δ ^ 2 * δ ^ (pStar - 2) := by
    have h1 := (Real.rpow_add hδ_pos 2 (pStar - 2)).symm
    rw [add_sub_cancel, Real.rpow_two] at h1; exact h1.symm
  have henergy_ub : nonlocalEnergy N m Ω pA lam₀ a F (δ • φ₁) ≤
      δ ^ 2 * (-B + A * δ ^ (pStar - 2)) := by
    rw [nonlocalEnergy_apply]
    have hdiff : (1 / 2 : ℝ) * (a 0 + ε) * (δ ^ 2 * μ₁) - ((c₀ / 2) * δ ^ 2 -
        K₀ * δ ^ pStar * I_star) = δ ^ 2 * (-B + A * δ ^ (pStar - 2)) := by
      rw [hδ_split]; dsimp only [A, B, ε]; field_simp [hμ₁_pos.ne']; ring
    linarith
  exact henergy_ub.trans_lt (mul_neg_of_pos_of_neg (sq_pos_of_pos hδ_pos) (by linarith))
end RayleighRitzNegativity
/-! ### 3. Unconstrained global minimizer and nontrivial weak solution -/
section GlobalStationaryExistence

/-- Existence of a global energy minimizer `u₀ ∈ H_0^m(Ω)` (`m ≥ 1`, `2m < N`) with strictly
negative energy `nonlocalEnergy ... u₀ < 0`, nontriviality `u₀ ≠ 0`, and satisfying the weak
autonomous nonlocal elliptic equation `IsAutonomousNonlocalWeakSolution`. -/
theorem exists_nontrivial_autonomousWeakSolution {N m : ℕ} (hm : 1 ≤ m) (hN : 2 * m < N)
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin N))))
    (hΩ_ne : (Ω : Set (EuclideanSpace ℝ (Fin N))).Nonempty)
    {pA : TauCeti.Wkp0 volume Ω 2 m →L[ℝ] TauCeti.Wkp0 volume Ω 2 m →L[ℝ] ℝ}
    (hpA : ∀ u v, pA u v = pA v u) {lam₀ C₁ σ c₂ b₀ M₀ c ρ c₀ r₀ : ℝ} (hC₁ : 0 < C₁)
    (hcoerc : ∀ w : TauCeti.Wkp0 volume Ω 2 m, C₁ * ‖w‖ ^ 2 ≤ ellipticForm N m Ω pA lam₀ w w)
    {a : ℝ → ℝ} (ha : Continuous a) (hσ : 0 < σ) (ha_lb : ∀ s : ℝ, 0 ≤ s → σ ≤ a s)
    {f F : EuclideanSpace ℝ (Fin N) → ℝ → ℝ}
    (hρ_lo : 1 ≤ ρ) (hρ_hi : ρ + 1 ≤ sobolevCriticalExp N m)
    (hf_cont : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))), Continuous (f x))
    (hf_meas : ∀ y : ℝ, AEStronglyMeasurable (fun x ↦ f x y)
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))))
    (hf0_bdd : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))), |f x 0| ≤ M₀)
    (hf_lip : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))), ∀ y₁ y₂ : ℝ,
      |f x y₁ - f x y₂| ≤ c * |y₁ - y₂| * (|y₁| ^ (ρ - 1) + |y₂| ^ (ρ - 1) + 1))
    (hF_prim : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))),
      ∀ y : ℝ, F x y = ∫ θ in (0 : ℝ)..y, f x θ)
    (hF_ub : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))),
      ∀ y : ℝ, F x y ≤ c₂ * y ^ 2 + b₀)
    (hc₂ : c₂ * ‖wkp0ValueL2 N m Ω‖ ^ 2 < σ * C₁ / 2) (hr₀ : 0 < r₀)
    (hF_loc : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))),
      ∀ y : ℝ, |y| ≤ r₀ → (c₀ / 2) * y ^ 2 ≤ F x y)
    (hc₀ : a 0 * firstEigenvalue N m Ω pA lam₀ < c₀) :
    ∃ u₀ : TauCeti.Wkp0 volume Ω 2 m,
      IsMinOn (nonlocalEnergy N m Ω pA lam₀ a F) Set.univ u₀ ∧
      nonlocalEnergy N m Ω pA lam₀ a F u₀ < 0 ∧ u₀ ≠ 0 ∧
      IsAutonomousNonlocalWeakSolution N m Ω pA lam₀ a f u₀ := by
  let E := TauCeti.Wkp0 volume Ω 2 m
  have hQ_nn : ∀ w : E, 0 ≤ ellipticForm N m Ω pA lam₀ w w := fun w ↦
    (mul_nonneg hC₁.le (sq_nonneg ‖w‖)).trans (hcoerc w)
  have hF_meas : ∀ w : E, AEStronglyMeasurable (fun x ↦ F x (wkp0ValueL2 N m Ω w x))
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))) := fun w ↦
    aestronglyMeasurable_primitive_comp_of_caratheodory hf_cont hf_meas hF_prim
      (Lp.aestronglyMeasurable (wkp0ValueL2 N m Ω w))
  have hF_int : ∀ w : E, Integrable (fun x ↦ F x (wkp0ValueL2 N m Ω w x))
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))) := fun w ↦
    integrable_primitive_of_subcritical hm hN hΩ hρ_lo hρ_hi hf_cont hf_meas hf0_bdd hf_lip
      hF_prim w
  have hrefl := TauCeti.Wkp0.surjective_inclusionInDoubleDual (mu := volume) (Omega := Ω)
    (p := 2) (by norm_num) ENNReal.ofNat_ne_top m
  have hlsc := (isWeakSeqLowerSemicontinuous_nonlocalEnergy hm hΩ hpA hQ_nn ha
    (fun τ hτ ↦ hσ.le.trans (ha_lb τ hτ))
    (ae_continuous_primitive_of_caratheodory hf_cont hF_prim)
    hF_int hF_ub).isWeakSeqLowerSemicontinuousOn Set.univ
  have hcoerc_univ :=
    (isNormCoercive_nonlocalEnergy hΩ hC₁ hcoerc ha hσ ha_lb hF_int hF_ub hc₂).isNormCoerciveOn
      Set.univ
  obtain ⟨u₀, -, hu₀_min, _⟩ := TauCeti.exists_isMinOn_of_isWeakSeqLowerSemicontinuousOn
    hrefl Set.univ_nonempty TauCeti.isWeakSeqClosed_univ hlsc (Or.inr hcoerc_univ)
  have hmin : IsMinOn (nonlocalEnergy N m Ω pA lam₀ a F) Set.univ u₀ :=
    fun _ hw ↦ EReal.coe_le_coe_iff.mp (hu₀_min hw)
  obtain ⟨φ₁, _, _, _, δ, _, hneg⟩ := exists_neg_nonlocalEnergy hm hN hΩ hΩ_ne hpA hC₁
    hcoerc ha hρ_lo hρ_hi hf_cont hf_meas hf0_bdd hf_lip hF_prim hr₀ hF_loc hc₀
  have hu₀_neg : nonlocalEnergy N m Ω pA lam₀ a F u₀ < 0 :=
    (hmin (Set.mem_univ (δ • φ₁))).trans_lt hneg
  have hF0 : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))), F x 0 = 0 :=
    hF_prim.mono fun x hx ↦ by rw [hx 0, intervalIntegral.integral_same]
  have hu₀_ne : u₀ ≠ 0 :=
    fun h0 ↦ lt_irrefl 0 ((h0 ▸ nonlocalEnergy_zero pA lam₀ a hF0).symm.trans_lt hu₀_neg)
  exact ⟨u₀, hmin, hu₀_neg, hu₀_ne, isAutonomousNonlocalWeakSolution_of_isLocalMin hpA ha
    (hmin.isLocalMin Filter.univ_mem) hF_prim hf_cont hF_meas (hF_int u₀) fun v ↦
      exists_dominated_line_bound_of_subcritical hm hN hΩ hρ_lo hρ_hi hf0_bdd hf_lip u₀ v⟩

/-- Algebraic incompatibility showing that for `C₀ > 0`, `C₁ ≥ 0`, `R > 0`, and `μ > 0`, no
function `g : ℝ → ℝ` can simultaneously satisfy `y * g y ≤ -C₀ * y ^ 2 + C₁ * y` for all `y`
and `0 < μ * F (-R) ≤ (-R) * g (-R)`, motivating `F x y ≤ c₂ * y ^ 2 + b₀`. -/
theorem not_dissipative_and_ar_of_pos_C₀ {C₀ C₁ R μ : ℝ}
    (hC₀ : 0 < C₀) (hC₁ : 0 ≤ C₁) (hR : 0 < R) (hμ : 0 < μ) :
    ¬ ∃ (g F : ℝ → ℝ), (∀ y : ℝ, y * g y ≤ -C₀ * y ^ 2 + C₁ * y) ∧
      (0 < μ * F (-R) ∧ μ * F (-R) ≤ (-R) * g (-R)) := by
  rintro ⟨g, F, hdiss, har⟩
  have hF_pos : 0 < F (-R) := pos_of_mul_pos_right har.1 hμ.le
  nlinarith [hdiss (-R), har.2, mul_pos hμ hF_pos, sq_pos_of_pos hR, mul_nonneg hC₁ hR.le]

end GlobalStationaryExistence
/-! ### 4. Concrete higher-order ($m = 2, N = 5 > 4$) biharmonic instantiation -/
section ConcreteBiharmonicModel

/-- Full second-order gradient-and-Hessian Frobenius bilinear form on $H_0^2(\Omega)$ for
$\Omega \subseteq \mathbb{R}^N$: $p_A(u, v) = \langle \nabla u, \nabla v \rangle_{L^2(\Omega)}
+ \sum_{i=1}^N \langle (\nabla^2 u) e_i, (\nabla^2 v) e_i \rangle_{L^2(\Omega)}$. -/
noncomputable def biharmonicEllipticForm (N : ℕ) (Ω : Opens (EuclideanSpace ℝ (Fin N))) :
    TauCeti.Wkp0 volume Ω 2 2 →L[ℝ] TauCeti.Wkp0 volume Ω 2 2 →L[ℝ] ℝ :=
  let coeL := (TauCeti.wkp0Submodule volume Ω 2 2).toSubmodule.subtypeL
  let g0L := (TauCeti.Wkp.iteratedGradientL (mu := volume) (Omega := Ω) (p := 2) 0).comp
    ((TauCeti.Wkp.lowerOrderL (mu := volume) (Omega := Ω) (p := 2) 1).comp coeL)
  let g1L (i : Fin N) := ((ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin N))
    (EuclideanSpace.single i (1 : ℝ))).compLpL 2
    (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))))).comp
    ((TauCeti.Wkp.iteratedGradientL (mu := volume) (Omega := Ω) (p := 2) 1).comp coeL)
  (innerSL ℝ).bilinearComp g0L g0L + ∑ i : Fin N, (innerSL ℝ).bilinearComp (g1L i) (g1L i)

/-- Definitional unfolding of `biharmonicEllipticForm`. -/
theorem biharmonicEllipticForm_def (N : ℕ) (Ω : Opens (EuclideanSpace ℝ (Fin N))) :
    biharmonicEllipticForm N Ω =
      let coeL := (TauCeti.wkp0Submodule volume Ω 2 2).toSubmodule.subtypeL
      let g0L := (TauCeti.Wkp.iteratedGradientL (mu := volume) (Omega := Ω) (p := 2) 0).comp
        ((TauCeti.Wkp.lowerOrderL (mu := volume) (Omega := Ω) (p := 2) 1).comp coeL)
      let g1L (i : Fin N) := ((ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin N))
        (EuclideanSpace.single i (1 : ℝ))).compLpL 2
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))))).comp
        ((TauCeti.Wkp.iteratedGradientL (mu := volume) (Omega := Ω) (p := 2) 1).comp coeL)
      (innerSL ℝ).bilinearComp g0L g0L +
        ∑ i : Fin N, (innerSL ℝ).bilinearComp (g1L i) (g1L i) := by
  rfl

/-- Pointwise evaluation of `biharmonicEllipticForm` on $H_0^2(\Omega)$. -/
theorem biharmonicEllipticForm_apply (N : ℕ) (Ω : Opens (EuclideanSpace ℝ (Fin N)))
    (u v : TauCeti.Wkp0 volume Ω 2 2) :
    biharmonicEllipticForm N Ω u v =
      ⟪TauCeti.Wkp.iteratedGradient 0 (TauCeti.Wkp.lowerOrder 1 (u : TauCeti.Wkp volume Ω 2 2)),
        TauCeti.Wkp.iteratedGradient 0
          (TauCeti.Wkp.lowerOrder 1 (v : TauCeti.Wkp volume Ω 2 2))⟫_ℝ +
        ∑ i : Fin N,
          ⟪(ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin N))
              (EuclideanSpace.single i (1 : ℝ))).compLpL 2
              (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))))
              (TauCeti.Wkp.iteratedGradient 1 (u : TauCeti.Wkp volume Ω 2 2)),
            (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin N))
              (EuclideanSpace.single i (1 : ℝ))).compLpL 2
              (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))))
              (TauCeti.Wkp.iteratedGradient 1 (v : TauCeti.Wkp volume Ω 2 2))⟫_ℝ := by
  rw [biharmonicEllipticForm_def]
  simp only [add_apply, FunLike.coe_sum, Finset.sum_apply,
    ContinuousLinearMap.bilinearComp_apply, ContinuousLinearMap.comp_apply,
    Submodule.coe_subtypeL, Submodule.coe_subtype, innerSL_apply_apply]
  rw [TauCeti.Wkp.lowerOrderL_apply 1 (u : TauCeti.Wkp volume Ω 2 2),
    TauCeti.Wkp.lowerOrderL_apply 1 (v : TauCeti.Wkp volume Ω 2 2),
    TauCeti.Wkp.iteratedGradientL_apply 0, TauCeti.Wkp.iteratedGradientL_apply 0,
    TauCeti.Wkp.iteratedGradientL_apply 1 (u : TauCeti.Wkp volume Ω 2 2),
    TauCeti.Wkp.iteratedGradientL_apply 1 (v : TauCeti.Wkp volume Ω 2 2)]

/-- Symmetry of `biharmonicEllipticForm`. -/
theorem biharmonicEllipticForm_symm (N : ℕ) (Ω : Opens (EuclideanSpace ℝ (Fin N)))
    (u v : TauCeti.Wkp0 volume Ω 2 2) :
    biharmonicEllipticForm N Ω u v = biharmonicEllipticForm N Ω v u := by
  rw [biharmonicEllipticForm_apply, biharmonicEllipticForm_apply, real_inner_comm]
  congr 1; exact Finset.sum_congr rfl fun _ _ ↦ real_inner_comm _ _

private lemma sq_opNorm_le_sum_sq_norm_basis {N : ℕ}
    (L : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N)) :
    ‖L‖ ^ 2 ≤ ∑ i : Fin N, ‖L (EuclideanSpace.single i (1 : ℝ))‖ ^ 2 := by
  let b := EuclideanSpace.basisFun (Fin N) ℝ
  have hsum_nn : 0 ≤ ∑ i : Fin N, ‖L (EuclideanSpace.single i (1 : ℝ))‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hop : ‖L‖ ≤ Real.sqrt (∑ i : Fin N, ‖L (EuclideanSpace.single i (1 : ℝ))‖ ^ 2) := by
    refine ContinuousLinearMap.opNorm_le_bound L (Real.sqrt_nonneg _) fun y ↦ ?_
    have hLy : L y = ∑ i : Fin N, ⟪b i, y⟫_ℝ • L (b i) := by
      conv_lhs => rw [← b.sum_repr' y]
      rw [map_sum]; exact Finset.sum_congr rfl fun _ _ ↦ map_smul L _ _
    have htri : ‖L y‖ ≤ ∑ i : Fin N, |⟪b i, y⟫_ℝ| * ‖L (b i)‖ := by
      rw [hLy]; exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ ↦ by
        rw [norm_smul, Real.norm_eq_abs])
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i ↦ |⟪b i, y⟫_ℝ|)
      (fun i ↦ ‖L (b i)‖)
    have hparseval : ∑ i : Fin N, |⟪b i, y⟫_ℝ| ^ 2 = ‖y‖ ^ 2 := by
      simpa only [Real.norm_eq_abs] using b.sum_sq_norm_inner_right y
    have hsq : ‖L y‖ ^ 2 ≤
        (Real.sqrt (∑ i : Fin N, ‖L (EuclideanSpace.single i (1 : ℝ))‖ ^ 2) * ‖y‖) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hsum_nn]
      calc ‖L y‖ ^ 2 ≤ (∑ i : Fin N, |⟪b i, y⟫_ℝ| * ‖L (b i)‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) htri 2
        _ ≤ ‖y‖ ^ 2 * ∑ i : Fin N, ‖L (b i)‖ ^ 2 := by rwa [hparseval] at hcs
        _ = (∑ i : Fin N, ‖L (EuclideanSpace.single i (1 : ℝ))‖ ^ 2) * ‖y‖ ^ 2 := by
            simp_rw [show ∀ i : Fin N, b i = EuclideanSpace.single i (1 : ℝ) from
              fun i ↦ EuclideanSpace.basisFun_apply (Fin N) ℝ i, mul_comm]
    exact nonneg_le_nonneg_of_sq_le_sq (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
      (by simpa only [sq] using hsq)
  exact (pow_le_pow_left₀ (norm_nonneg L) hop 2).trans_eq (Real.sq_sqrt hsum_nn)

/-- Coerciveness of the shifted `biharmonicEllipticForm` with unit shift $\lambda_0 = 1$ and
constant $C_1 = 1$: `1 * ‖w‖ ^ 2 ≤ ellipticForm N 2 Ω (biharmonicEllipticForm N Ω) 1 w w`. -/
theorem norm_sq_le_ellipticForm_biharmonic (N : ℕ) (Ω : Opens (EuclideanSpace ℝ (Fin N)))
    (w : TauCeti.Wkp0 volume Ω 2 2) :
    1 * ‖w‖ ^ 2 ≤ ellipticForm N 2 Ω (biharmonicEllipticForm N Ω) 1 w w := by
  let μ := volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))
  let u2 : TauCeti.Wkp volume Ω 2 2 := w.1
  let u1 : TauCeti.Wkp volume Ω 2 1 := TauCeti.Wkp.lowerOrder 1 u2
  have hw_norm : ‖w‖ ^ 2 = ‖wkp0ValueL2 N 2 Ω w‖ ^ 2 +
      ‖TauCeti.Wkp.iteratedGradient 0 u1‖ ^ 2 + ‖TauCeti.Wkp.iteratedGradient 1 u2‖ ^ 2 := by
    have hval : TauCeti.Wkp.lowerOrder 0 u1 = wkp0ValueL2 N 2 Ω w := by
      rw [wkp0ValueL2_apply, TauCeti.Wkp.value_succ 1 u2, TauCeti.Wkp.value_one,
        TauCeti.Wkp.lowerOrder_zero]
    change ‖u2‖ ^ 2 = _
    rw [TauCeti.Wkp.norm_sq_eq_norm_lowerOrder_sq_add_norm_iteratedGradient_sq 1 u2,
      TauCeti.Wkp.norm_sq_eq_norm_lowerOrder_sq_add_norm_iteratedGradient_sq 0 u1, hval]
  let F := TauCeti.Wkp.iteratedGradient 1 u2
  let eval (i : Fin N) := ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin N))
    (EuclideanSpace.single i (1 : ℝ))
  have hhess_le : ‖F‖ ^ 2 ≤ ∑ i : Fin N, ‖(eval i).compLpL 2 μ F‖ ^ 2 := by
    have hR : ∀ i : Fin N, ‖(eval i).compLpL 2 μ F‖ ^ 2 =
        ∫ x, ‖F x (EuclideanSpace.single i (1 : ℝ))‖ ^ 2 ∂μ := fun i ↦ by
      rw [← Lp.integral_norm_sq_eq_norm_sq ((eval i).compLpL 2 μ F)]
      refine integral_congr_ae ?_
      filter_upwards [(eval i).coeFn_compLpL F] with x hx; rw [hx]; rfl
    have hint_F : Integrable (fun x ↦ ‖F x‖ ^ 2) μ := by
      simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
        (Lp.memLp F).integrable_norm_rpow (by norm_num) ENNReal.ofNat_ne_top
    have hint_i : ∀ i : Fin N,
        Integrable (fun x ↦ ‖F x (EuclideanSpace.single i (1 : ℝ))‖ ^ 2) μ := fun i ↦ by
      have h := (Lp.memLp ((eval i).compLpL 2 μ F)).integrable_norm_rpow (by norm_num)
        ENNReal.ofNat_ne_top
      simp only [ENNReal.toReal_ofNat, Real.rpow_two] at h
      refine h.congr ?_; filter_upwards [(eval i).coeFn_compLpL F] with x hx; rw [hx]; rfl
    rw [← Lp.integral_norm_sq_eq_norm_sq F, Finset.sum_congr rfl fun i _ ↦ hR i,
      ← integral_finsetSum Finset.univ fun i _ ↦ hint_i i]
    exact integral_mono_ae hint_F (integrable_finsetSum Finset.univ fun i _ ↦ hint_i i)
      (Filter.Eventually.of_forall fun x ↦ sq_opNorm_le_sum_sq_norm_basis (F x))
  rw [ellipticForm_apply, biharmonicEllipticForm_apply, one_mul, one_mul,
    real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
  have hsum_sq : ∑ i : Fin N, ⟪(eval i).compLpL 2 μ F, (eval i).compLpL 2 μ F⟫_ℝ =
      ∑ i : Fin N, ‖(eval i).compLpL 2 μ F‖ ^ 2 :=
    Finset.sum_congr rfl fun _ _ ↦ real_inner_self_eq_norm_sq _
  change ‖w‖ ^ 2 ≤ ‖TauCeti.Wkp.iteratedGradient 0 u1‖ ^ 2 +
    ∑ i : Fin N, ⟪(eval i).compLpL 2 μ F, (eval i).compLpL 2 μ F⟫_ℝ + ‖wkp0ValueL2 N 2 Ω w‖ ^ 2
  rw [hsum_sq, hw_norm]; linarith

/-- Concrete higher-order ($m = 2$, $N = 5 > 4$, $2^* = 10$) nontrivial weak solution on
$B(0, 1) \subset \mathbb{R}^5$ for `biharmonicEllipticForm`, $\lambda_0 = 1$,
$a(s) = 1 + \frac{s}{1 + |s|}$, and $f(x, y) = \kappa y - y^3$ with $\kappa = 2 \mu_1 + 2$. -/
theorem exists_concrete_biharmonic_nontrivial_weakSolution :
    let Ω : Opens (EuclideanSpace ℝ (Fin 5)) :=
      ⟨Metric.ball (0 : EuclideanSpace ℝ (Fin 5)) 1, Metric.isOpen_ball⟩
    let pA := biharmonicEllipticForm 5 Ω
    let a : ℝ → ℝ := fun s ↦ 1 + s / (1 + |s|)
    let κ : ℝ := 2 * firstEigenvalue 5 2 Ω pA 1 + 2
    let f : EuclideanSpace ℝ (Fin 5) → ℝ → ℝ := fun _ y ↦ κ * y - y ^ 3
    let F : EuclideanSpace ℝ (Fin 5) → ℝ → ℝ := fun _ y ↦ (κ / 2) * y ^ 2 - y ^ 4 / 4
    ∃ u₀ : TauCeti.Wkp0 volume Ω 2 2,
      IsMinOn (nonlocalEnergy 5 2 Ω pA 1 a F) Set.univ u₀ ∧
      nonlocalEnergy 5 2 Ω pA 1 a F u₀ < 0 ∧ u₀ ≠ 0 ∧
      IsAutonomousNonlocalWeakSolution 5 2 Ω pA 1 a f u₀ := by
  dsimp only
  let Ω : Opens (EuclideanSpace ℝ (Fin 5)) :=
    ⟨Metric.ball (0 : EuclideanSpace ℝ (Fin 5)) 1, Metric.isOpen_ball⟩
  let pA := biharmonicEllipticForm 5 Ω; let a : ℝ → ℝ := fun s ↦ 1 + s / (1 + |s|)
  let κ : ℝ := 2 * firstEigenvalue 5 2 Ω pA 1 + 2
  have hΩ_ne : (Ω : Set (EuclideanSpace ℝ (Fin 5))).Nonempty :=
    ⟨0, Metric.mem_ball_self zero_lt_one⟩
  have hκ_pos : 0 < κ := by
    dsimp [κ]
    linarith [firstEigenvalue_pos hΩ_ne zero_lt_one (norm_sq_le_ellipticForm_biharmonic 5 Ω)]
  have ha_cont : Continuous a := continuous_const.add <|
    continuous_id.div (continuous_const.add continuous_abs) fun s ↦ by linarith [abs_nonneg s]
  have ha_lb : ∀ s : ℝ, 0 ≤ s → (1 : ℝ) ≤ a s := fun s hs ↦ by
    dsimp [a]; linarith [div_nonneg hs (by linarith [abs_nonneg s] : 0 ≤ 1 + |s|)]
  have hf_lip : ∀ᵐ _ ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 5))), ∀ y₁ y₂ : ℝ,
      |(κ * y₁ - y₁ ^ 3) - (κ * y₂ - y₂ ^ 3)| ≤
        (2 + κ) * |y₁ - y₂| * (|y₁| ^ ((3 : ℝ) - 1) + |y₂| ^ ((3 : ℝ) - 1) + 1) :=
    Filter.Eventually.of_forall fun _ y₁ y₂ ↦ by
      rw [show (κ * y₁ - y₁ ^ 3) - (κ * y₂ - y₂ ^ 3) =
        (y₁ - y₂) * (κ - (y₁ ^ 2 + y₁ * y₂ + y₂ ^ 2)) by ring, abs_mul]
      have h1 : |κ - (y₁ ^ 2 + y₁ * y₂ + y₂ ^ 2)| ≤ κ + (y₁ ^ 2 + |y₁ * y₂| + y₂ ^ 2) := by
        have htri := abs_sub κ (y₁ ^ 2 + y₁ * y₂ + y₂ ^ 2)
        have ha1 := abs_add_le (y₁ ^ 2 + y₁ * y₂) (y₂ ^ 2)
        have ha2 := abs_add_le (y₁ ^ 2) (y₁ * y₂)
        rw [abs_of_pos hκ_pos] at htri; rw [abs_of_nonneg (sq_nonneg y₂)] at ha1
        rw [abs_of_nonneg (sq_nonneg y₁)] at ha2; linarith
      have h2 : |y₁ * y₂| ≤ (y₁ ^ 2 + y₂ ^ 2) / 2 := by
        rw [abs_mul]; nlinarith [sq_nonneg (|y₁| - |y₂|), sq_abs y₁, sq_abs y₂]
      rw [show (|y₁| ^ ((3 : ℝ) - 1) + |y₂| ^ ((3 : ℝ) - 1) + 1) = y₁ ^ 2 + y₂ ^ 2 + 1 by
        norm_num [Real.rpow_two, sq_abs]]
      have hquad : κ + (y₁ ^ 2 + |y₁ * y₂| + y₂ ^ 2) ≤ (2 + κ) * (y₁ ^ 2 + y₂ ^ 2 + 1) := by
        nlinarith [sq_nonneg y₁, sq_nonneg y₂]
      exact (mul_le_mul_of_nonneg_left (h1.trans hquad) (abs_nonneg _)).trans_eq (by ring)
  have hF_prim : ∀ᵐ _ ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 5))),
      ∀ y : ℝ, (κ / 2) * y ^ 2 - y ^ 4 / 4 = ∫ θ in (0 : ℝ)..y, (κ * θ - θ ^ 3) :=
    Filter.Eventually.of_forall fun _ y ↦ by
      have hd : ∀ θ ∈ uIcc (0 : ℝ) y,
          HasDerivAt (fun s : ℝ ↦ (κ / 2) * s ^ 2 - s ^ 4 / 4) (κ * θ - θ ^ 3) θ :=
        fun θ _ ↦ (((hasDerivAt_pow 2 θ).const_mul (κ / 2)).sub
          ((hasDerivAt_pow 4 θ).div_const 4)).congr_deriv (by push_cast; ring)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        (((continuous_const.mul continuous_id).sub (continuous_pow 3)).intervalIntegrable 0 y)]
      ring
  have hr₀_pos : 0 < Real.sqrt κ := Real.sqrt_pos.mpr hκ_pos
  have hF_loc : ∀ᵐ _ ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 5))),
      ∀ y : ℝ, |y| ≤ Real.sqrt κ → ((κ / 2) / 2) * y ^ 2 ≤ (κ / 2) * y ^ 2 - y ^ 4 / 4 :=
    Filter.Eventually.of_forall fun _ y hy ↦ by
      have h2 := sq_le_sq.mpr (by rwa [abs_of_pos hr₀_pos] : |y| ≤ |Real.sqrt κ|)
      rw [Real.sq_sqrt hκ_pos.le] at h2; nlinarith [sq_nonneg y]
  have hc₀_gt : a 0 * firstEigenvalue 5 2 Ω pA 1 < κ / 2 := by
    rw [show a 0 = 1 by simp [a], one_mul]; dsimp [κ]; linarith
  exact exists_nontrivial_autonomousWeakSolution (M₀ := 0) (b₀ := κ ^ 2 / 4) (by norm_num)
    (by norm_num) Metric.isBounded_ball hΩ_ne (biharmonicEllipticForm_symm 5 Ω) zero_lt_one
    (norm_sq_le_ellipticForm_biharmonic 5 Ω) ha_cont zero_lt_one ha_lb (by norm_num)
    (by rw [sobolevCriticalExp_def]; norm_num)
    (Filter.Eventually.of_forall fun _ ↦
      (continuous_const.mul continuous_id).sub (continuous_pow 3))
    (fun _ ↦ aestronglyMeasurable_const) (Filter.Eventually.of_forall fun _ ↦ by norm_num)
    hf_lip hF_prim (Filter.Eventually.of_forall fun _ y ↦ by nlinarith [sq_nonneg (y ^ 2 - κ)])
    (by norm_num : (0 : ℝ) * ‖wkp0ValueL2 5 2 Ω‖ ^ 2 < 1 * 1 / 2) hr₀_pos hF_loc hc₀_gt
end ConcreteBiharmonicModel
end Papers.arxiv_2507_20257
