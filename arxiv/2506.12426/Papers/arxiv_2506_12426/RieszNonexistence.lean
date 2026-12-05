module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marius Ghergu, Nikos I. Kavallaris,
   Yasuhito Miyamoto, "The Gierer-Meinhardt system in the entire space with non-local
   proliferation rates", arXiv:2506.12426, https://arxiv.org/abs/2506.12426, DOI:
   https://doi.org/10.1016/j.jde.2025.113559. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Papers.arxiv_2506_12426.Defs

import Mathlib.MeasureTheory.Integral.Bochner.Set
import Papers.arxiv_2506_12426.KernelHolder
import Papers.arxiv_2506_12426.SingularComparison
import TauCeti.MeasureTheory.Integral.NormRpow

/-!
# Riesz Potential Nonexistence Theorem (`arXiv:2506.12426v1`, Theorem 2.3(i) & Section 6)

This module formalizes Theorem 2.3(i) (`\label{thl}`(i), `\eqref{ro3}`) and its complete proof in
Section 6 (lines 1094–1118) of `arXiv:2506.12426v1`
(`GM_Nonlocal.tex`), establishing nonexistence of positive
classical solutions to the steady-state non-local Gierer-Meinhardt system on $\mathbb{R}^N$
driven by the singular Riesz potential kernel $J(y) = \|y\|^{\theta - N}$ ($0 < \theta < N$)
whenever the source decay rate satisfies $0 < a \le \theta / \min(m, p)$, together with concrete
$\mathbb{R}^3$ intended-domain witnesses, proved under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2506.12426».exists_pos_neg_laplacian_add_mul_phiProfile_le_source`: upper barrier
  bound $-\Delta \Phi_a(x) + \lambda \Phi_a(x) \le C \rho(x)$ on $\mathbb{R}^N$ when
  $\rho \simeq (1 + \|x\|)^{-a}$.
* `Papers.«arxiv-2506.12426».lower_bound_activator_of_isPositiveClassicalSolution`: whole-space
  comparison principle yielding $c_u \Phi_a(x) \le u(x)$ for any positive classical solution
  $(u, v)$ with nonnegative kernel $J$ away from the origin.
* `Papers.«arxiv-2506.12426».rpow_neg_le_phiProfile_of_one_le_norm`,
  `Papers.«arxiv-2506.12426».exists_exterior_rpow_lower_bound_activator`: exterior algebraic lower
  bounds $2^{-a/2} \|y\|^{-a} \le \Phi_a(y)$ and $c \|x\|^{-a} \le u(x)$ for $\|x\| \ge 1$.
* `Papers.«arxiv-2506.12426».rieszKernel_sub_ge_of_max_lt_norm`,
  `Papers.«arxiv-2506.12426».not_integrable_rieszKernel_mul_rpow_of_le_theta`: exterior Riesz
  kernel lower bound and tail divergence of
  $\int_{\mathbb{R}^N} \|x - y\|^{\theta - N} u(y)^\kappa \, dy$ whenever $a \kappa \le \theta$.
* `Papers.«arxiv-2506.12426».not_exists_isPositiveClassicalSolution_rieszKernel`: main Riesz
  potential nonexistence result when $0 < a \le \theta / \min(m, p)$ (strictly strengthening the
  paper's statement by dropping unused Hölder, anti-Turing, and inhibitor-exponent assumptions on
  a negative existential claim).
* `Papers.«arxiv-2506.12426».rieszKernel_nonexistence_witness_dim3`,
  `Papers.«arxiv-2506.12426».exists_admissible_rieszKernel_nonexistence_dim3`: concrete
  multidimensional $\mathbb{R}^3$ witnesses verifying simultaneous satisfiability of all standing
  and local assumptions together with nonexistence of positive classical solutions.

## Source correspondence

* Section 2, Theorem 2.3(i) (`\label{thl}`, `\eqref{ro3}`, lines 324–334):
  `not_exists_isPositiveClassicalSolution_rieszKernel`,
  `rieszKernel_nonexistence_witness_dim3`,
  `exists_admissible_rieszKernel_nonexistence_dim3`.
* Section 6, Proof of Theorem 2.3(i) (lines 1094–1118):
  * Lines 1096–1100 (`-\Delta w + \lambda w \le C \rho`):
    `exists_pos_neg_laplacian_add_mul_phiProfile_le_source`.
  * Lines 1101–1106 (whole-space comparison with $\mu = \lambda$, $s = 0$, $K = \rho$):
    `lower_bound_activator_of_isPositiveClassicalSolution`,
    `rpow_neg_le_phiProfile_of_one_le_norm`,
    `exists_exterior_rpow_lower_bound_activator`.
  * Lines 1108–1117 (exterior Riesz convolution divergence contradicting `\eqref{Jpm}`):
    `rieszKernel_sub_ge_of_max_lt_norm`,
    `not_integrable_rieszKernel_mul_rpow_of_le_theta`.
-/

public section

noncomputable section

namespace Papers.arxiv_2506_12426

open Filter InnerProductSpace Laplacian MeasureTheory Metric Module Real Set TauCeti
open scoped ContDiff NNReal ENNReal Topology

/-! ### 1. Activator lower barrier via whole-space comparison -/

/-- For $N \ge 1$, $a \ge 0$, $\lambda > 0$, and any source $\rho$ globally comparable to the
polynomial weight $(1 + \|x\|)^{-a}$, there exists a constant $C > 0$ such that
$-\Delta \Phi_a(x) + \lambda \Phi_a(x) \le C \rho(x)$ for all $x \in \mathbb{R}^N$. -/
theorem exists_pos_neg_laplacian_add_mul_phiProfile_le_source {N : ℕ} (hN : 1 ≤ N)
    {a lam : ℝ} {ρ : EuclideanSpace ℝ (Fin N) → ℝ}
    (ha : 0 ≤ a) (hlam : 0 < lam) (hρ : AsympEquiv ρ (powerWeight a)) :
    ∃ C : ℝ, 0 < C ∧ ∀ x, -Δ (phiProfile a) x + lam * phiProfile a x ≤ C * ρ x := by
  have hρ_phi : AsympEquiv ρ (phiProfile a) :=
    hρ.trans (asympEquiv_phiProfile_powerWeight ha).symm
  obtain ⟨c_ρ, _, hc_ρ, _, hb⟩ :=
    (asympEquiv_iff_mul_bounds (phiProfile_pos a)).mp hρ_phi
  have hnum_pos : 0 < lam + (N : ℝ) * a := by positivity
  refine ⟨(lam + (N : ℝ) * a) / c_ρ, div_pos hnum_pos hc_ρ, fun x ↦ ?_⟩
  have hΔ_le := neg_laplacian_add_mul_phiProfile_le hN ha hlam x
  have hρ_ge : c_ρ * phiProfile a x ≤ ρ x := (hb x).1
  calc
    -Δ (phiProfile a) x + lam * phiProfile a x
      ≤ (lam + (N : ℝ) * a) * phiProfile a x := hΔ_le
    _ = ((lam + (N : ℝ) * a) / c_ρ) * (c_ρ * phiProfile a x) := by
        field_simp [hc_ρ.ne']
    _ ≤ ((lam + (N : ℝ) * a) / c_ρ) * ρ x :=
        mul_le_mul_of_nonneg_left hρ_ge (div_pos hnum_pos hc_ρ).le

/-- Any positive classical solution $(u, v)$ of the steady-state non-local Gierer-Meinhardt system
in dimension $N \ge 1$ with nonnegative kernel $J$ away from the origin, activator mortality
$\lambda > 0$, and source $\rho \simeq (1 + \|x\|)^{-a}$ ($a > 0$) satisfies a global lower
barrier $c_u \Phi_a(x) \le u(x)$ for some constant $c_u > 0$. -/
theorem lower_bound_activator_of_isPositiveClassicalSolution {N : ℕ}
    {J ρ u v : EuclideanSpace ℝ (Fin N) → ℝ} {a p q m s lam μ : ℝ}
    (hN : 1 ≤ N) (ha : 0 < a) (hlam : 0 < lam)
    (hJ : ∀ z ≠ 0, 0 ≤ J z)
    (hρ : AsympEquiv ρ (powerWeight a))
    (hsol : IsPositiveClassicalSolution J ρ p q m s lam μ u v) :
    ∃ c_u : ℝ, 0 < c_u ∧ ∀ x, c_u * phiProfile a x ≤ u x := by
  obtain ⟨C, hC_pos, hC_le⟩ :=
    exists_pos_neg_laplacian_add_mul_phiProfile_le_source hN ha.le hlam hρ
  obtain ⟨hu_cd, _, hu_pos, hv_pos, _, hu_pde, _, hu_zero, _⟩ :=
    isPositiveClassicalSolution_iff.mp hsol
  set c_u : ℝ := C⁻¹
  have hc_u_pos : 0 < c_u := inv_pos.mpr hC_pos
  let w_low : EuclideanSpace ℝ (Fin N) → ℝ := c_u • phiProfile a
  have hw_low_cd : ContDiff ℝ 2 w_low :=
    ((contDiff_phiProfile a).of_le (by simp)).const_smul c_u
  have hw_low_pos : ∀ x, 0 < w_low x :=
    fun x ↦ mul_pos hc_u_pos (phiProfile_pos a x)
  have hw_low_zero :
      Filter.Tendsto w_low (Filter.cocompact (EuclideanSpace ℝ (Fin N))) (nhds 0) := by
    rw [show w_low = fun x ↦ c_u * phiProfile (N := N) a x from rfl, ← mul_zero c_u]
    exact (tendsto_phiProfile_cocompact_zero ha).const_mul c_u
  refine ⟨c_u, hc_u_pos, ?_⟩
  refine le_of_singularElliptic_sub_super_tendsto_zero (s := 0) (μ := lam)
    le_rfl hlam hρ.pos_left hu_cd hw_low_cd hu_pos hw_low_pos
    (fun x ↦ ?_) (fun x ↦ ?_) hu_zero hw_low_zero
  · rw [Real.rpow_zero, div_one]
    have hconv_nn : 0 ≤ kernelConv J (fun z ↦ (u z) ^ p) x :=
      kernelConv_nonneg hN hJ (fun z ↦ Real.rpow_nonneg (hu_pos z).le p)
    have hv_rpow_pos : 0 < (v x) ^ q := Real.rpow_pos_of_pos (hv_pos x) q
    have hfrac_nn : 0 ≤ kernelConv J (fun z ↦ (u z) ^ p) x / (v x) ^ q :=
      div_nonneg hconv_nn hv_rpow_pos.le
    linarith [hu_pde x]
  · rw [Real.rpow_zero, div_one]
    have hΔ_smul : Δ (fun y ↦ c_u * phiProfile a y) x = c_u * Δ (phiProfile a) x := by
      change Δ (c_u • phiProfile a) x = c_u * Δ (phiProfile a) x
      rw [laplacian_smul c_u (((contDiff_phiProfile a).of_le (by simp)).contDiffAt),
        smul_eq_mul]
    rw [hΔ_smul]
    calc
      -(c_u * Δ (phiProfile a) x) + lam * (c_u * phiProfile a x)
        = c_u * (-Δ (phiProfile a) x + lam * phiProfile a x) := by ring
      _ ≤ c_u * (C * ρ x) := mul_le_mul_of_nonneg_left (hC_le x) hc_u_pos.le
      _ = ρ x := by
          dsimp only [c_u]
          rw [← mul_assoc, inv_mul_cancel₀ hC_pos.ne', one_mul]

/-- On the exterior region $\|y\| \ge 1$, the smooth power profile
$\Phi_a(y) = (1 + \|y\|^2)^{-a/2}$ ($a \ge 0$) dominates $2^{-a/2} \|y\|^{-a}$. -/
theorem rpow_neg_le_phiProfile_of_one_le_norm {N : ℕ} {a : ℝ} (ha : 0 ≤ a)
    {y : EuclideanSpace ℝ (Fin N)} (hy : 1 ≤ ‖y‖) :
    (2 : ℝ) ^ (-a / 2) * ‖y‖ ^ (-a) ≤ phiProfile a y := by
  have hy_pos : 0 < ‖y‖ := lt_of_lt_of_le zero_lt_one hy
  have hsq_le : 1 + ‖y‖ ^ 2 ≤ 2 * ‖y‖ ^ 2 := by nlinarith
  have hle : (2 * ‖y‖ ^ 2) ^ (-a / 2) ≤ phiProfile a y := by
    rw [phiProfile_apply]
    exact Real.rpow_le_rpow_of_nonpos (by positivity) hsq_le (by linarith)
  have hrpow_eq : (2 * ‖y‖ ^ 2) ^ (-a / 2) = (2 : ℝ) ^ (-a / 2) * ‖y‖ ^ (-a) := by
    rw [Real.mul_rpow zero_le_two (sq_nonneg ‖y‖), ← Real.rpow_natCast ‖y‖ 2,
      ← Real.rpow_mul hy_pos.le]
    congr 2
    ring
  rwa [hrpow_eq] at hle

/-- Under the hypotheses of `lower_bound_activator_of_isPositiveClassicalSolution`, the activator
component $u$ satisfies an explicit algebraic lower bound $c \|x\|^{-a} \le u(x)$ across the
exterior domain $\{\|x\| \ge 1\}$. -/
theorem exists_exterior_rpow_lower_bound_activator {N : ℕ}
    {J ρ u v : EuclideanSpace ℝ (Fin N) → ℝ} {a p q m s lam μ : ℝ}
    (hN : 1 ≤ N) (ha : 0 < a) (hlam : 0 < lam)
    (hJ : ∀ z ≠ 0, 0 ≤ J z)
    (hρ : AsympEquiv ρ (powerWeight a))
    (hsol : IsPositiveClassicalSolution J ρ p q m s lam μ u v) :
    ∃ c : ℝ, 0 < c ∧ ∀ x : EuclideanSpace ℝ (Fin N), 1 ≤ ‖x‖ → c * ‖x‖ ^ (-a) ≤ u x := by
  obtain ⟨c_u, hc_u, hu_ge⟩ :=
    lower_bound_activator_of_isPositiveClassicalSolution hN ha hlam hJ hρ hsol
  refine ⟨c_u * (2 : ℝ) ^ (-a / 2), by positivity, fun x hx ↦ ?_⟩
  calc
    c_u * (2 : ℝ) ^ (-a / 2) * ‖x‖ ^ (-a)
      = c_u * ((2 : ℝ) ^ (-a / 2) * ‖x‖ ^ (-a)) := mul_assoc _ _ _
    _ ≤ c_u * phiProfile a x :=
        mul_le_mul_of_nonneg_left (rpow_neg_le_phiProfile_of_one_le_norm ha.le hx) hc_u.le
    _ ≤ u x := hu_ge x

/-! ### 2. Exterior Riesz potential tail divergence -/

/-- For $\theta \le N$ and any point $y \in \mathbb{R}^N$ strictly outside the closed ball of
radius $\max(2 \|x\|, 1)$, the translated Riesz kernel satisfies
$(3 / 2)^{\theta - N} \|y\|^{\theta - N} \le \|x - y\|^{\theta - N}$. -/
theorem rieszKernel_sub_ge_of_max_lt_norm {N : ℕ} {θ : ℝ} (hθN : θ ≤ (N : ℝ))
    (x : EuclideanSpace ℝ (Fin N)) {y : EuclideanSpace ℝ (Fin N)}
    (hy : max (2 * ‖x‖) 1 < ‖y‖) :
    (3 / 2 : ℝ) ^ (θ - (N : ℝ)) * ‖y‖ ^ (θ - (N : ℝ)) ≤ rieszKernel N θ (x - y) := by
  have hy1 : 1 < ‖y‖ := lt_of_le_of_lt (le_max_right _ _) hy
  have hy2x : 2 * ‖x‖ < ‖y‖ := lt_of_le_of_lt (le_max_left _ _) hy
  have hy_pos : 0 < ‖y‖ := zero_lt_one.trans hy1
  have hxy_pos : 0 < ‖x - y‖ := by
    have htri : ‖y‖ ≤ ‖x - y‖ + ‖x‖ := by
      calc
        ‖y‖ = ‖(y - x) + x‖ := by rw [sub_add_cancel]
        _ ≤ ‖y - x‖ + ‖x‖ := norm_add_le _ _
        _ = ‖x - y‖ + ‖x‖ := by rw [norm_sub_rev]
    linarith
  have hxy_le : ‖x - y‖ ≤ (3 / 2) * ‖y‖ := by
    have htri : ‖x - y‖ ≤ ‖x‖ + ‖y‖ := norm_sub_le x y
    linarith
  rw [rieszKernel_apply, ← Real.mul_rpow (by positivity) hy_pos.le]
  exact Real.rpow_le_rpow_of_nonpos hxy_pos hxy_le (by linarith)

/-- If $0 < \theta < N$, $a > 0$, $\kappa > 0$, $a \kappa \le \theta$, and $u$ satisfies a global
lower bound $c_u \Phi_a(y) \le u(y)$ with $c_u > 0$, then at every $x \in \mathbb{R}^N$ the Riesz
convolution integrand $y \mapsto \|x - y\|^{\theta - N} u(y)^\kappa$ is not integrable on
$\mathbb{R}^N$. -/
theorem not_integrable_rieszKernel_mul_rpow_of_le_theta {N : ℕ}
    {θ a κ c_u : ℝ} {u : EuclideanSpace ℝ (Fin N) → ℝ}
    (hθ0 : 0 < θ) (hθN : θ < (N : ℝ))
    (ha : 0 < a) (hκ : 0 < κ) (haκ : a * κ ≤ θ)
    (hc_u : 0 < c_u) (hu_ge : ∀ y, c_u * phiProfile a y ≤ u y)
    (x : EuclideanSpace ℝ (Fin N)) :
    ¬ MeasureTheory.Integrable (fun y ↦ rieszKernel N θ (x - y) * (u y) ^ κ)
        MeasureTheory.volume := by
  intro hint
  have hN_pos : (0 : ℝ) < (N : ℝ) := hθ0.trans hθN
  have hN1 : 1 ≤ N := by exact_mod_cast hN_pos
  have : Nontrivial (EuclideanSpace ℝ (Fin N)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; omega)
  set R : ℝ := max (2 * ‖x‖) 1
  have hR_pos : 0 < R := by positivity
  have hint_on : IntegrableOn
      (fun y : EuclideanSpace ℝ (Fin N) ↦ rieszKernel N θ (x - y) * (u y) ^ κ)
      (closedBall 0 R)ᶜ volume := hint.integrableOn
  set c_pow : ℝ := (c_u * (2 : ℝ) ^ (-a / 2)) ^ κ
  have hc_pow_pos : 0 < c_pow := Real.rpow_pos_of_pos (by positivity) κ
  set c₀ : ℝ := (3 / 2 : ℝ) ^ (θ - (N : ℝ)) * c_pow
  have hc₀_pos : 0 < c₀ := by positivity
  set s_exp : ℝ := θ - (N : ℝ) - a * κ
  have hmeas_dom : AEStronglyMeasurable
      (fun y : EuclideanSpace ℝ (Fin N) ↦ c₀ * ‖y‖ ^ s_exp)
      (volume.restrict (closedBall 0 R)ᶜ) :=
    (by fun_prop : Measurable fun y : EuclideanSpace ℝ (Fin N) ↦
      c₀ * ‖y‖ ^ s_exp).aestronglyMeasurable
  have hint_tail : IntegrableOn
      (fun y : EuclideanSpace ℝ (Fin N) ↦ c₀ * ‖y‖ ^ s_exp)
      (closedBall 0 R)ᶜ volume := by
    refine hint_on.mono' hmeas_dom ?_
    rw [ae_restrict_iff' isClosed_closedBall.measurableSet.compl]
    refine Filter.Eventually.of_forall fun y hy ↦ ?_
    have hyR : R < ‖y‖ := not_le.mp (mt mem_closedBall_zero_iff.mpr hy)
    have hy1 : 1 < ‖y‖ := lt_of_le_of_lt (le_max_right _ _) hyR
    have hy_pos : 0 < ‖y‖ := zero_lt_one.trans hy1
    have hriesz_ge :
        (3 / 2 : ℝ) ^ (θ - (N : ℝ)) * ‖y‖ ^ (θ - (N : ℝ)) ≤ rieszKernel N θ (x - y) :=
      rieszKernel_sub_ge_of_max_lt_norm hθN.le x hyR
    have hu_lower : c_u * ((2 : ℝ) ^ (-a / 2) * ‖y‖ ^ (-a)) ≤ u y :=
      (mul_le_mul_of_nonneg_left
        (rpow_neg_le_phiProfile_of_one_le_norm ha.le hy1.le) hc_u.le).trans (hu_ge y)
    have hu_rpow_ge : c_pow * ‖y‖ ^ (-(a * κ)) ≤ (u y) ^ κ := by
      have hle : (c_u * ((2 : ℝ) ^ (-a / 2) * ‖y‖ ^ (-a))) ^ κ ≤ (u y) ^ κ :=
        Real.rpow_le_rpow (by positivity) hu_lower hκ.le
      have heq : (c_u * ((2 : ℝ) ^ (-a / 2) * ‖y‖ ^ (-a))) ^ κ =
          c_pow * ‖y‖ ^ (-(a * κ)) := by
        rw [← mul_assoc, Real.mul_rpow (by positivity) (by positivity),
          ← Real.rpow_mul hy_pos.le, neg_mul]
      rwa [heq] at hle
    have hriesz_nn : 0 ≤ rieszKernel N θ (x - y) :=
      (by positivity : (0 : ℝ) ≤ _).trans hriesz_ge
    rw [Real.norm_of_nonneg (by positivity)]
    calc
      c₀ * ‖y‖ ^ s_exp
        = ((3 / 2 : ℝ) ^ (θ - (N : ℝ)) * ‖y‖ ^ (θ - (N : ℝ))) *
            (c_pow * ‖y‖ ^ (-(a * κ))) := by
          dsimp only [c₀, s_exp]
          have hrpow_add : ‖y‖ ^ (θ - (N : ℝ) - a * κ) =
              ‖y‖ ^ (θ - (N : ℝ)) * ‖y‖ ^ (-(a * κ)) := by
            rw [sub_eq_add_neg (θ - (N : ℝ)) (a * κ), Real.rpow_add hy_pos]
          rw [hrpow_add]
          ring
      _ ≤ rieszKernel N θ (x - y) * (u y) ^ κ :=
          mul_le_mul hriesz_ge hu_rpow_ge (by positivity) hriesz_nn
  have hint_rpow : IntegrableOn
      (fun y : EuclideanSpace ℝ (Fin N) ↦ ‖y‖ ^ s_exp)
      (closedBall 0 R)ᶜ volume := by
    refine (hint_tail.const_mul c₀⁻¹).congr (Filter.Eventually.of_forall fun y ↦ ?_)
    dsimp only
    rw [← mul_assoc, inv_mul_cancel₀ hc₀_pos.ne', one_mul]
  rw [TauCeti.integrableOn_norm_rpow_compl_closedBall_iff hR_pos,
    finrank_euclideanSpace_fin] at hint_rpow
  dsimp only [s_exp] at hint_rpow
  linarith

/-! ### 3. Main Riesz potential nonexistence result and $\mathbb{R}^3$ witnesses -/

/-- For the singular Riesz potential kernel $J(y) = \|y\|^{\theta - N}$ with $0 < \theta < N$,
activator exponents $p, m > 0$, activator mortality $\lambda > 0$, and positive source
$\rho \simeq (1 + \|x\|)^{-a}$ satisfying $0 < a \le \theta / \min(m, p)$, the steady-state
non-local Gierer-Meinhardt system admits no positive classical solution on $\mathbb{R}^N$. -/
theorem not_exists_isPositiveClassicalSolution_rieszKernel {N : ℕ}
    {θ p q m s a lam μ : ℝ} {ρ : EuclideanSpace ℝ (Fin N) → ℝ}
    (hθ0 : 0 < θ) (hθN : θ < (N : ℝ))
    (hp : 0 < p) (hm : 0 < m) (hlam : 0 < lam)
    (ha0 : 0 < a) (ha_le : a ≤ θ / min m p)
    (hρ_asymp : AsympEquiv ρ (powerWeight a)) :
    ¬ ∃ u v : EuclideanSpace ℝ (Fin N) → ℝ,
      IsPositiveClassicalSolution (rieszKernel N θ) ρ p q m s lam μ u v := by
  rintro ⟨u, v, hsol⟩
  have hN_pos : (0 : ℝ) < (N : ℝ) := hθ0.trans hθN
  have hN : 1 ≤ N := by exact_mod_cast hN_pos
  have hJ_nn : ∀ z : EuclideanSpace ℝ (Fin N), z ≠ 0 → 0 ≤ rieszKernel N θ z := fun z _ ↦ by
    rw [rieszKernel_apply]
    exact Real.rpow_nonneg (norm_nonneg z) _
  obtain ⟨c_u, hc_u, hu_ge⟩ :=
    lower_bound_activator_of_isPositiveClassicalSolution hN ha0 hlam hJ_nn hρ_asymp hsol
  obtain ⟨_, _, _, _, hint_conv, _, _, _, _⟩ := isPositiveClassicalSolution_iff.mp hsol
  have hmin_pos : 0 < min m p := lt_min hm hp
  have ha_min : a * min m p ≤ θ := (le_div_iff₀ hmin_pos).mp ha_le
  let x₀ : EuclideanSpace ℝ (Fin N) :=
    (2 : ℝ) • EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ)
  rcases min_cases m p with ⟨hm_eq, _⟩ | ⟨hp_eq, _⟩
  · rw [hm_eq] at ha_min
    exact not_integrable_rieszKernel_mul_rpow_of_le_theta hθ0 hθN ha0 hm ha_min hc_u hu_ge x₀
      (hint_conv x₀).2
  · rw [hp_eq] at ha_min
    exact not_integrable_rieszKernel_mul_rpow_of_le_theta hθ0 hθN ha0 hp ha_min hc_u hu_ge x₀
      (hint_conv x₀).1

/-- Concrete intended-domain witness in $\mathbb{R}^3$ ($N = 3$, $\theta = 2$, $p = 2$, $q = 1$,
$m = 1$, $s = 1$, $a = 1$, $\rho = \Phi_1$, $\gamma = 1 / 2$, $\lambda = 1$, $\mu = 1$)
simultaneously verifying Riesz exponent bounds, global Hölder regularity, polynomial decay
comparability, the critical threshold $a \le \theta / \min(m, p)$, and nonexistence of positive
classical solutions. -/
theorem rieszKernel_nonexistence_witness_dim3 :
    0 < (2 : ℝ) ∧
      (2 : ℝ) < (3 : ℕ) ∧
      MemHolder (1 / 2) (phiProfile (N := 3) 1) ∧
      AsympEquiv (phiProfile (N := 3) 1) (powerWeight 1) ∧
      (1 : ℝ) ≤ 2 / min 1 2 ∧
      ¬ ∃ u v : EuclideanSpace ℝ (Fin 3) → ℝ,
          IsPositiveClassicalSolution (rieszKernel 3 2) (phiProfile 1) 2 1 1 1 1 1 u v := by
  have h_asymp : AsympEquiv (phiProfile (N := 3) 1) (powerWeight 1) :=
    asympEquiv_phiProfile_powerWeight (by norm_num)
  refine ⟨by norm_num, by norm_num, memHolder_phiProfile (by norm_num) (by norm_num),
    h_asymp, by norm_num, ?_⟩
  exact not_exists_isPositiveClassicalSolution_rieszKernel
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) h_asymp

/-- Full structural witness on $\mathbb{R}^3$ verifying that all standing system hypotheses
(kernel admissibility, non-membership of $J$ in $L^r(\mathbb{R}^3)$ for every
$1 \le r \le \infty$, anti-Turing ratio $0 < \sigma \le 1$, global $C^{0,1/2}(\mathbb{R}^3)$
regularity, and polynomial source comparability $\rho \simeq (1 + \|x\|)^{-a}$) hold jointly in
the subcritical-decay regime $0 < a \le \theta / \min(m, p)$ where no positive classical solution
exists. -/
theorem exists_admissible_rieszKernel_nonexistence_dim3 :
    ∃ (θ p q m s a lam μ : ℝ) (γ : ℝ≥0) (ρ : EuclideanSpace ℝ (Fin 3) → ℝ),
      0 < θ ∧ θ < (3 : ℕ) ∧
      IsAdmissibleKernel θ (rieszKernel 3 θ) ∧
      (∀ r : ℝ≥0∞, 1 ≤ r → ¬ MeasureTheory.MemLp (rieszKernel 3 θ) r MeasureTheory.volume) ∧
      1 < p ∧ 0 < q ∧ 0 < m ∧ 0 < s ∧ 0 < lam ∧ 0 < μ ∧
      0 < turingSigma p q m s ∧ turingSigma p q m s ≤ 1 ∧
      0 < γ ∧ γ < 1 ∧ MemHolder γ ρ ∧
      0 < a ∧ a ≤ θ / min m p ∧ AsympEquiv ρ (powerWeight a) ∧
      ¬ ∃ u v : EuclideanSpace ℝ (Fin 3) → ℝ,
          IsPositiveClassicalSolution (rieszKernel 3 θ) ρ p q m s lam μ u v := by
  obtain ⟨hθ0, hθ3, hhold, hasymp, ha_le, hno⟩ := rieszKernel_nonexistence_witness_dim3
  have hσ_pos : 0 < turingSigma 2 1 1 1 := by
    rw [turingSigma_apply]
    norm_num
  have hσ_le : turingSigma 2 1 1 1 ≤ 1 := by
    rw [turingSigma_apply]
    norm_num
  refine ⟨2, 2, 1, 1, 1, 1, 1, 1, 1 / 2, phiProfile (N := 3) 1,
    hθ0, hθ3, isAdmissibleKernel_rieszKernel hθ0 hθ3,
    fun r hr ↦ not_memLp_rieszKernel hθ0 hθ3 hr,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    hσ_pos, hσ_le, by norm_num, by norm_num, hhold,
    by norm_num, ha_le, hasymp, hno⟩

end Papers.arxiv_2506_12426
