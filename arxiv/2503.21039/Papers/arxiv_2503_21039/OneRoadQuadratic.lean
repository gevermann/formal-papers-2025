module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Héctor A. Chang-Lara and Sergio D. Zapeta-Tzul, "A dynamic model of congestion",
arXiv:2503.21039, https://arxiv.org/abs/2503.21039v1. Original paper copyright (c) 2025 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2503_21039.Appendix

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Data.Finset.Max
import Mathlib.Topology.Order.IntermediateValue

/-!
# One-Road Quadratic Potential and Explicit Obstacle Solution

Explicit analysis of the one-road dynamic congestion model with quadratic stationary potential
$H_{1,\beta,\varepsilon}(i) = \frac{1}{2} i_{ab}^2 + \frac{\beta}{2} i_{aa}^2 + \varepsilon i_{aa}$
(`arXiv:2503.21039v1`, Section 5.1.2, under standard Lean axioms).

## Main declarations

- `Papers.arxiv_2503_21039.quadCharRho`, `Papers.arxiv_2503_21039.quadCharRoot`,
  `Papers.arxiv_2503_21039.quadFreeSol`: characteristic root
  $r = \rho + \sqrt{\rho^2 - 1}$ ($\rho = 1 + \beta / 2$) and closed-form solution $J_T$ of the
  free discrete boundary value problem $\Delta J - \beta J - \varepsilon = 0$ on
  $\{1, \ldots, T - 1\}$ with $J(0) = 1$, $J(T) = 0$.
- `Papers.arxiv_2503_21039.quadFreeSol_laplacian`,
  `Papers.arxiv_2503_21039.eq_quadFreeSol_of_free_pde`,
  `Papers.arxiv_2503_21039.quadFreeSol_nonneg_of_eps_zero`: verification and uniqueness of the
  free-problem solution, and nonnegativity when $\varepsilon = 0$.
- `Papers.arxiv_2503_21039.quadCutoffTime`,
  `Papers.arxiv_2503_21039.quadFreeSol_nonneg_iff_le_cutoff`,
  `Papers.arxiv_2503_21039.exists_cutoff_quadFreeSol_nonneg_iff`: finite propagation cutoff
  time $T_0(\beta, \varepsilon) = \min \{T \ge 1 \mid J_{T+1}(T) < 0\}$ characterizing
  $J_T \ge 0$ on $\{0, \ldots, T\}$ via $T \le T_0(\beta, \varepsilon)$.
- `Papers.arxiv_2503_21039.quadObstacleSol`,
  `Papers.arxiv_2503_21039.quadObstacleSol_solves_obstacle_eq`,
  `Papers.arxiv_2503_21039.quadObstacleEnergy`,
  `Papers.arxiv_2503_21039.quadObstacle_eq_iff_isMin`,
  `Papers.arxiv_2503_21039.quadObstacle_unique`: explicit quadratic obstacle solution
  $J_{\min(T, T_0)}(t) \mathbf{1}_{t \le \min(T, T_0)}$, variational optimality, and uniqueness.
- `Papers.arxiv_2503_21039.quadObstacle_le_of_supersol`,
  `Papers.arxiv_2503_21039.quadObstacleSol_anti`,
  `Papers.arxiv_2503_21039.quadCutoffTime_anti`: obstacle supersolution comparison and
  antitonicity of the obstacle solution and $T_0(\beta, \varepsilon)$ in $(\beta, \varepsilon)$.
- `Papers.arxiv_2503_21039.quadCutoffAux`,
  `Papers.arxiv_2503_21039.quadCutoffTime_eq_floor_add_one`: auxiliary strictly increasing
  function $f_\beta(x)$ and the representation
  $T_0(\beta, \varepsilon) = \lfloor f_\beta^{-1}(1 + \beta / \varepsilon) \rfloor + 1$.

## Source correspondence

Anchored to `main.tex` (`arXiv:2503.21039v1`, Section 5.1.2):
- Lines 2420–2436: `quadCharRho`, `quadCharRoot`, `quadFreeSol`,
  `quadFreeSol_laplacian`, `eq_quadFreeSol_of_free_pde`, `quadFreeSol_nonneg_of_eps_zero`.
- Lines 2440–2472: `tendsto_quadFreeSol_pred_of_pos`,
  `tendsto_quadFreeSol_pred_zero`, `exists_quadFreeSol_succ_neg`, `quadCutoffTime`,
  `quadFreeSol_succ_neg_step`, `quadFreeSol_nonneg_iff_le_cutoff`,
  `exists_cutoff_quadFreeSol_nonneg_iff`.
- Lines 2481–2504: `quadObstacleSol`, `quadObstacleSol_solves_obstacle_eq`, `quadObstacleEnergy`,
  `quadObstacle_eq_iff_isMin`, `quadObstacle_unique`, `quadObstacle_le_of_supersol`,
  `quadObstacleSol_anti`, `quadCutoffTime_anti`, `quadCutoffAux`,
  `quadCutoffTime_eq_floor_add_one`.
-/

@[expose] public section

namespace Papers.arxiv_2503_21039

/-! ### 1. Characteristic Root and Free-Problem Solution -/

/-- Half-trace parameter $\rho = 1 + \beta / 2$ of the discrete characteristic polynomial
$x^2 - 2 \rho x + 1$. -/
noncomputable def quadCharRho (β : ℝ) : ℝ := 1 + β / 2
lemma quadCharRho_def (β : ℝ) : quadCharRho β = 1 + β / 2 := rfl
@[simp, grind =] lemma quadCharRho_zero : quadCharRho 0 = 1 := by rw [quadCharRho_def]; norm_num

/-- Largest characteristic root $r = \rho + \sqrt{\rho^2 - 1}$ of $x^2 - 2 \rho x + 1 = 0$,
where $\rho = 1 + \beta / 2$. -/
noncomputable def quadCharRoot (β : ℝ) : ℝ :=
  quadCharRho β + Real.sqrt ((quadCharRho β) ^ 2 - 1)

lemma quadCharRoot_def (β : ℝ) :
    quadCharRoot β = quadCharRho β + Real.sqrt ((quadCharRho β) ^ 2 - 1) := rfl

/-- For $\beta \ge 0$, the characteristic root satisfies $r \ge 1$. -/
theorem quadCharRoot_ge_one {β : ℝ} (hβ : 0 ≤ β) : 1 ≤ quadCharRoot β := by
  rw [quadCharRoot_def, quadCharRho_def]
  linarith [Real.sqrt_nonneg ((1 + β / 2) ^ 2 - 1)]

/-- For $\beta > 0$, the characteristic root satisfies $r > 1$. -/
theorem quadCharRoot_gt_one {β : ℝ} (hβ : 0 < β) : 1 < quadCharRoot β := by
  rw [quadCharRoot_def, quadCharRho_def]
  linarith [Real.sqrt_nonneg ((1 + β / 2) ^ 2 - 1)]

/-- At $\beta = 0$, the characteristic polynomial has a double root at $1$. -/
@[simp, grind =]
theorem quadCharRoot_zero : quadCharRoot 0 = 1 := by
  rw [quadCharRoot_def, quadCharRho_zero]; norm_num

private lemma quadCharRoot_pos {β : ℝ} (hβ : 0 ≤ β) : 0 < quadCharRoot β :=
  lt_of_lt_of_le zero_lt_one (quadCharRoot_ge_one hβ)

/-- For $\beta \ge 0$, $r = \mathrm{quadCharRoot}(\beta)$ solves $r^2 - 2 \rho r + 1 = 0$. -/
theorem quadCharRoot_sq_sub {β : ℝ} (hβ : 0 ≤ β) :
    quadCharRoot β ^ 2 - 2 * quadCharRho β * quadCharRoot β + 1 = 0 := by
  have hdisc : 0 ≤ (quadCharRho β) ^ 2 - 1 := by rw [quadCharRho_def]; nlinarith
  have hsq : (quadCharRoot β - quadCharRho β) ^ 2 = (quadCharRho β) ^ 2 - 1 := by
    rw [quadCharRoot_def, add_sub_cancel_left, Real.sq_sqrt hdisc]
  linarith [show (quadCharRoot β - quadCharRho β) ^ 2 =
    quadCharRoot β ^ 2 - 2 * quadCharRho β * quadCharRoot β + (quadCharRho β) ^ 2 by ring]

/-- For $\beta \ge 0$, the characteristic root and its reciprocal satisfy
$r + r^{-1} = 2 + \beta$. -/
theorem quadCharRoot_add_inv {β : ℝ} (hβ : 0 ≤ β) :
    quadCharRoot β + (quadCharRoot β)⁻¹ = 2 + β := by
  have hr_ne : quadCharRoot β ≠ 0 := (quadCharRoot_pos hβ).ne'
  have hsq := quadCharRoot_sq_sub hβ; rw [quadCharRho_def] at hsq
  apply mul_left_cancel₀ hr_ne
  have hmul : quadCharRoot β * (quadCharRoot β + (quadCharRoot β)⁻¹) =
      quadCharRoot β ^ 2 + 1 := by field_simp
  linarith

/-- For $\beta > 0$ and $n \ge 1$, $r^n - r^{-n} > 0$. -/
theorem quadCharRoot_pow_sub_inv_pos {β : ℝ} (hβ : 0 < β) {n : ℕ} (hn : 1 ≤ n) :
    0 < quadCharRoot β ^ n - (quadCharRoot β)⁻¹ ^ n := by
  have hpow1 : 1 < quadCharRoot β ^ n := one_lt_pow₀ (quadCharRoot_gt_one hβ) (by omega)
  have hinv1 : (quadCharRoot β)⁻¹ ^ n < 1 := by rw [inv_pow]; exact inv_lt_one_of_one_lt₀ hpow1
  linarith

/-- Closed-form solution $J_T$ of the 1D free discrete boundary value problem
$\Delta J - \beta J - \varepsilon = 0$ on $\{1, \ldots, T - 1\}$ with $J(0) = 1$ and
$J(T) = 0$. -/
noncomputable def quadFreeSol (β ε : ℝ) (T t : ℕ) : ℝ :=
  if 0 < β then
    let r := quadCharRoot β
    (1 + ε / β) * ((r ^ (T - t) - r⁻¹ ^ (T - t)) / (r ^ T - r⁻¹ ^ T)) +
      (ε / β) * ((r ^ t - r⁻¹ ^ t) / (r ^ T - r⁻¹ ^ T)) - ε / β
  else
    1 - (1 + ε * (T : ℝ) ^ 2 / 2) * ((t : ℝ) / T) + ε * (t : ℝ) ^ 2 / 2

lemma quadFreeSol_def (β ε : ℝ) (T t : ℕ) :
    quadFreeSol β ε T t =
      if 0 < β then
        let r := quadCharRoot β
        (1 + ε / β) * ((r ^ (T - t) - r⁻¹ ^ (T - t)) / (r ^ T - r⁻¹ ^ T)) +
          (ε / β) * ((r ^ t - r⁻¹ ^ t) / (r ^ T - r⁻¹ ^ T)) - ε / β
      else
        1 - (1 + ε * (T : ℝ) ^ 2 / 2) * ((t : ℝ) / T) + ε * (t : ℝ) ^ 2 / 2 := rfl

/-- Boundary value $J_T(0) = 1$ for $\beta \ge 0$ and $T \ge 1$. -/
@[simp, grind =]
theorem quadFreeSol_zero {β ε : ℝ} (hβ : 0 ≤ β) {T : ℕ} (hT : 1 ≤ T) :
    quadFreeSol β ε T 0 = 1 := by
  rw [quadFreeSol_def]
  rcases eq_or_lt_of_le hβ with rfl | hβpos
  · simp
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hβpos h]
    have hden := (quadCharRoot_pow_sub_inv_pos hβpos hT).ne'
    dsimp only
    simp only [Nat.sub_zero, pow_zero, sub_self, zero_div, mul_zero, add_zero, div_self hden]; ring

/-- Boundary value $J_T(T) = 0$ for $\beta \ge 0$ and $T \ge 1$. -/
@[simp, grind =]
theorem quadFreeSol_self {β ε : ℝ} (hβ : 0 ≤ β) {T : ℕ} (hT : 1 ≤ T) :
    quadFreeSol β ε T T = 0 := by
  rw [quadFreeSol_def]
  rcases eq_or_lt_of_le hβ with rfl | hβpos
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (lt_irrefl 0)]
    have hT_ne : (T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [div_self hT_ne]; ring
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hβpos h]
    have hden := (quadCharRoot_pow_sub_inv_pos hβpos hT).ne'
    dsimp only
    simp only [Nat.sub_self, pow_zero, sub_self, zero_div, mul_zero, zero_add, div_self hden]; ring

private lemma geom_laplacian_sub {q β : ℝ} (hq : q ≠ 0) (hsum : q + q⁻¹ = 2 + β) {t : ℕ}
    (ht1 : 1 ≤ t) : q ^ (t + 1) - 2 * q ^ t + q ^ (t - 1) - β * q ^ t = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' ht1
  simp only [Nat.add_sub_cancel]
  have hident : q ^ (k + 1 + 1) - 2 * q ^ (k + 1) + q ^ k - β * q ^ (k + 1) =
      q ^ k * q * (q + q⁻¹ - (2 + β)) := by rw [pow_succ, pow_succ]; field_simp; ring
  rw [hident, hsum, sub_self, mul_zero]

private lemma geom_rev_laplacian_sub {q β : ℝ} (hq : q ≠ 0) (hsum : q + q⁻¹ = 2 + β) {T t : ℕ}
    (ht1 : 1 ≤ t) (htT : t < T) :
    q ^ (T - (t + 1)) - 2 * q ^ (T - t) + q ^ (T - (t - 1)) - β * q ^ (T - t) = 0 := by
  let m : ℕ := T - (t + 1)
  rw [show T - (t + 1) = m from rfl, show T - t = m + 1 by omega,
    show T - (t - 1) = m + 1 + 1 by omega]
  have hident : q ^ m - 2 * q ^ (m + 1) + q ^ (m + 1 + 1) - β * q ^ (m + 1) =
      q ^ m * q * (q + q⁻¹ - (2 + β)) := by rw [pow_succ, pow_succ]; field_simp; ring
  rw [hident, hsum, sub_self, mul_zero]

/-- On the interior $\{1, \ldots, T - 1\}$, $J_T$ satisfies the free discrete PDE
$\Delta J_T(t) - \beta J_T(t) - \varepsilon = 0$. -/
theorem quadFreeSol_laplacian {β ε : ℝ} (hβ : 0 ≤ β) {T t : ℕ} (ht1 : 1 ≤ t) (htT : t < T) :
    laplacian1D (quadFreeSol β ε T) t - β * quadFreeSol β ε T t - ε = 0 := by
  rw [laplacian1D_apply]; simp only [quadFreeSol_def]; split_ifs with hβpos
  · set r := quadCharRoot β
    have hr_ne : r ≠ 0 := (quadCharRoot_pos hβ).ne'
    have hr_sum : r + r⁻¹ = 2 + β := quadCharRoot_add_inv hβ
    have hrinv_sum : r⁻¹ + (r⁻¹)⁻¹ = 2 + β := by rw [inv_inv, add_comm]; exact hr_sum
    have hg1 := geom_laplacian_sub hr_ne hr_sum ht1
    have hg2 := geom_laplacian_sub (inv_ne_zero hr_ne) hrinv_sum ht1
    have hr1 := geom_rev_laplacian_sub hr_ne hr_sum ht1 htT
    have hr2 := geom_rev_laplacian_sub (inv_ne_zero hr_ne) hrinv_sum ht1 htT
    have hβ_mul : β * (ε / β) = ε := mul_div_cancel₀ ε hβpos.ne'
    linear_combination
      ((1 + ε / β) / (r ^ T - r⁻¹ ^ T)) * hr1 - ((1 + ε / β) / (r ^ T - r⁻¹ ^ T)) * hr2 +
      ((ε / β) / (r ^ T - r⁻¹ ^ T)) * hg1 - ((ε / β) / (r ^ T - r⁻¹ ^ T)) * hg2 + hβ_mul
  · have hβ0 : β = 0 := le_antisymm (not_lt.mp hβpos) hβ
    subst hβ0; push_cast [Nat.cast_sub ht1]; ring

/-- Uniqueness of the solution to the free discrete boundary value problem
$\Delta J - \beta J - \varepsilon = 0$ on $\{1, \ldots, T - 1\}$ with $J(0) = 1$, $J(T) = 0$. -/
theorem eq_quadFreeSol_of_free_pde {β ε : ℝ} (hβ : 0 ≤ β) {T : ℕ} (hT : 1 ≤ T) {J : ℕ → ℝ}
    (h0 : J 0 = 1) (hT_val : J T = 0)
    (hpde : ∀ t, 1 ≤ t → t < T → laplacian1D J t - β * J t - ε = 0) :
    ∀ t ≤ T, J t = quadFreeSol β ε T t := fun t ht ↦ by
  have hm : t ∈ Finset.Icc 0 T := Finset.mem_Icc.mpr ⟨Nat.zero_le t, ht⟩
  refine le_antisymm
    ((discrete_comparison_principle_nat hβ (by omega : 0 < T) (v := quadFreeSol β ε T) (w := J)
      (fun s hs0 hs1 ↦ by linarith [hpde s hs0 hs1, quadFreeSol_laplacian (ε := ε) hβ hs0 hs1])
      (by rw [h0, quadFreeSol_zero hβ hT]) (by rw [hT_val, quadFreeSol_self hβ hT])).1 t hm)
    ((discrete_comparison_principle_nat hβ (by omega : 0 < T) (v := J) (w := quadFreeSol β ε T)
      (fun s hs0 hs1 ↦ by linarith [hpde s hs0 hs1, quadFreeSol_laplacian (ε := ε) hβ hs0 hs1])
      (by rw [h0, quadFreeSol_zero hβ hT]) (by rw [hT_val, quadFreeSol_self hβ hT])).1 t hm)

/-- When $\varepsilon = 0$, the free-problem solution $J_T$ is nonnegative on $\{0, \ldots, T\}$. -/
theorem quadFreeSol_nonneg_of_eps_zero {β : ℝ} (hβ : 0 ≤ β) {T t : ℕ} (hT : 1 ≤ T) (ht : t ≤ T) :
    0 ≤ quadFreeSol β 0 T t := by
  have hmp := discrete_weak_maximum_principle_nat hβ (t₀ := 0) (t₁ := T) (by omega)
    (u := fun s ↦ -quadFreeSol β 0 T s)
    (fun s hs0 hs1 ↦ by
      have hlap := quadFreeSol_laplacian (ε := 0) hβ hs0 hs1
      simp only [laplacian1D_apply] at hlap ⊢; linarith)
    (by rw [quadFreeSol_zero hβ hT]; norm_num) (by rw [quadFreeSol_self hβ hT]; norm_num)
    t (Finset.mem_Icc.mpr ⟨Nat.zero_le t, ht⟩)
  linarith

/-- When $\varepsilon = 0$, the free-problem solution $J_T$ also solves the obstacle problem on
$\{1, \ldots, T - 1\}$. -/
theorem quadFreeSol_eps_zero_solves_obstacle_eq {β : ℝ} (hβ : 0 ≤ β) {T : ℕ} (hT : 1 ≤ T) :
    ∀ t ∈ Finset.Icc 1 (T - 1),
      min (quadFreeSol β 0 T t)
        (-laplacian1D (quadFreeSol β 0 T) t + β * quadFreeSol β 0 T t) = 0 := by
  intro t ht
  obtain ⟨ht1, htT1⟩ := Finset.mem_Icc.mp ht
  have hrhs : -laplacian1D (quadFreeSol β 0 T) t + β * quadFreeSol β 0 T t = 0 := by
    linarith [quadFreeSol_laplacian (ε := 0) hβ ht1 (by omega : t < T)]
  rw [hrhs, min_eq_right (quadFreeSol_nonneg_of_eps_zero hβ hT (by omega))]

/-- Factorization of $J_T(t)$ at $\beta = 0$ for $T \ge 1$. -/
theorem quadFreeSol_zero_beta_eq (ε : ℝ) {T : ℕ} (hT : 1 ≤ T) (t : ℕ) :
    quadFreeSol 0 ε T t = (1 - (t : ℝ) / T) * (1 - ε * (T : ℝ) * (t : ℝ) / 2) := by
  have hT_ne : (T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [quadFreeSol_def, ite_eq_right_iff.mpr fun h ↦ absurd h (lt_irrefl 0)]
  field_simp; ring

/-- Factorization of $J_T(t)$ for $\beta > 0$, $T \ge 1$, and $t \le T$ into a nonnegative
boundary factor and an affine function of $r^t$. -/
theorem quadFreeSol_pos_beta_eq {β : ℝ} (hβ : 0 < β) (ε : ℝ) {T t : ℕ} (hT : 1 ≤ T)
    (ht : t ≤ T) :
    let r := quadCharRoot β
    quadFreeSol β ε T t =
      ((r ^ (T - t) - 1) / (r ^ T - r⁻¹ ^ T)) *
        (1 + (ε / β) * (1 - r⁻¹ ^ T) + r ^ t * (r⁻¹ ^ T - (ε / β) * (1 - r⁻¹ ^ T))) := by
  dsimp only
  rw [quadFreeSol_def, ite_eq_left_iff.mpr fun h ↦ absurd hβ h]
  set r := quadCharRoot β
  have hr1 : 1 < r := quadCharRoot_gt_one hβ
  have hr_ne : r ≠ 0 := (lt_trans zero_lt_one hr1).ne'
  let A : ℝ := r ^ t
  let B : ℝ := r ^ (T - t)
  have hA_ne : A ≠ 0 := pow_ne_zero t hr_ne
  have hB_ne : B ≠ 0 := pow_ne_zero (T - t) hr_ne
  have hAB : r ^ T = A * B := by dsimp only [A, B]; rw [← pow_add, Nat.add_sub_of_le ht]
  have hAB_gt1 : 1 < A * B := by rw [← hAB]; exact one_lt_pow₀ hr1 (by omega)
  have hsq_ne : B ^ 2 * A ^ 2 - 1 ≠ 0 := by nlinarith
  have hsq_ne' : -1 + B ^ 2 * A ^ 2 ≠ 0 := by nlinarith
  have hden : r ^ T - r⁻¹ ^ T ≠ 0 := (quadCharRoot_pow_sub_inv_pos hβ hT).ne'
  change (1 + ε / β) * ((B - r⁻¹ ^ (T - t)) / (r ^ T - r⁻¹ ^ T)) +
      (ε / β) * ((A - r⁻¹ ^ t) / (r ^ T - r⁻¹ ^ T)) - ε / β =
    ((B - 1) / (r ^ T - r⁻¹ ^ T)) *
      (1 + (ε / β) * (1 - r⁻¹ ^ T) + A * (r⁻¹ ^ T - (ε / β) * (1 - r⁻¹ ^ T)))
  rw [show r⁻¹ ^ t = A⁻¹ from inv_pow r t, show r⁻¹ ^ (T - t) = B⁻¹ from inv_pow r (T - t),
    show r⁻¹ ^ T = A⁻¹ * B⁻¹ by rw [inv_pow, hAB, mul_inv], hAB]
  rw [hAB, show r⁻¹ ^ T = A⁻¹ * B⁻¹ by rw [inv_pow, hAB, mul_inv]] at hden
  field_simp [hA_ne, hB_ne, hden, hsq_ne, hsq_ne', hβ.ne']
  ring

/-- If $\beta \ge 0$, $\varepsilon \ge 0$, $T \ge 1$, and $J_T(T - 1) \ge 0$, then $J_T(t) \ge 0$
for all $t \le T$. -/
theorem quadFreeSol_nonneg_of_pred_nonneg {β ε : ℝ} (hβ : 0 ≤ β) (hε : 0 ≤ ε) {T : ℕ}
    (hT : 1 ≤ T) (hpred : 0 ≤ quadFreeSol β ε T (T - 1)) :
    ∀ t ≤ T, 0 ≤ quadFreeSol β ε T t := by
  intro t₀ ht₀; by_contra hneg; push Not at hneg
  have ht₀_gt0 : 0 < t₀ := by
    by_contra h0; rw [show t₀ = 0 by omega, quadFreeSol_zero hβ hT] at hneg; linarith
  have ht₀_lt_pred : t₀ < T - 1 := by
    by_contra hge
    rcases (by omega : t₀ = T - 1 ∨ t₀ = T) with rfl | rfl
    · linarith
    · rw [quadFreeSol_self hβ hT] at hneg; linarith
  have hsub : ∀ s : ℕ, t₀ < s → s < T →
      0 ≤ laplacian1D (quadFreeSol β ε T) s - β * quadFreeSol β ε T s :=
    fun s hs0 hs1 ↦ by linarith [quadFreeSol_laplacian (ε := ε) hβ (by omega : 1 ≤ s) hs1]
  have hweak := discrete_weak_maximum_principle_nat hβ (by omega : t₀ < T) hsub hneg.le
    (by rw [quadFreeSol_self hβ hT]) (T - 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
  have hstrong := discrete_strong_maximum_principle_nat hβ (by omega : t₀ < T) hsub hneg.le
    (by rw [quadFreeSol_self hβ hT]) ⟨T - 1, ht₀_lt_pred, by omega, le_antisymm hweak hpred⟩
    t₀ (Finset.mem_Icc.mpr ⟨le_rfl, ht₀⟩)
  linarith

/-! ### 2. Cutoff Time $T_0(\beta, \varepsilon)$ and Finite-Horizon Positivity -/

/-- For $\beta > 0$, $\lim_{T \to \infty} J_{T+1}(T) = (\varepsilon / \beta) (r^{-1} - 1)$. -/
theorem tendsto_quadFreeSol_pred_of_pos {β : ℝ} (hβ : 0 < β) (ε : ℝ) :
    Filter.Tendsto (fun T : ℕ ↦ quadFreeSol β ε (T + 1) T) Filter.atTop
      (nhds ((ε / β) * ((quadCharRoot β)⁻¹ - 1))) := by
  set r := quadCharRoot β
  let q := r⁻¹
  have hr1 : 1 < r := quadCharRoot_gt_one hβ
  have hr_pos : 0 < r := lt_trans zero_lt_one hr1
  have hq_tend : Filter.Tendsto (fun T : ℕ ↦ q ^ T) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr hr_pos.le) (inv_lt_one_of_one_lt₀ hr1)
  have hq2_tend : Filter.Tendsto (fun T : ℕ ↦ (q ^ 2) ^ T) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (sq_nonneg q)
      (by have := inv_lt_one_of_one_lt₀ hr1; have := inv_nonneg.mpr hr_pos.le; nlinarith)
  have hden : Filter.Tendsto (fun T : ℕ ↦ 1 - (q ^ 2) ^ T * q ^ 2) Filter.atTop (nhds 1) := by
    simpa using tendsto_const_nhds.sub (hq2_tend.mul_const (q ^ 2))
  have hf1 : Filter.Tendsto
      (fun T : ℕ ↦ ((r - q) * (q ^ T * q)) / (1 - (q ^ 2) ^ T * q ^ 2))
      Filter.atTop (nhds 0) := by
    have hnum : Filter.Tendsto (fun T : ℕ ↦ (r - q) * (q ^ T * q)) Filter.atTop (nhds 0) := by
      simpa using (hq_tend.mul_const q).const_mul (r - q)
    simpa [Pi.div_def] using hnum.div hden one_ne_zero
  have hf2 : Filter.Tendsto
      (fun T : ℕ ↦ (q - (q ^ 2) ^ T * q) / (1 - (q ^ 2) ^ T * q ^ 2))
      Filter.atTop (nhds q) := by
    have hnum : Filter.Tendsto (fun T : ℕ ↦ q - (q ^ 2) ^ T * q) Filter.atTop (nhds q) := by
      simpa using tendsto_const_nhds.sub (hq2_tend.mul_const q)
    simpa [Pi.div_def] using hnum.div hden one_ne_zero
  have hcomb : Filter.Tendsto
      (fun T : ℕ ↦ (1 + ε / β) * (((r - q) * (q ^ T * q)) / (1 - (q ^ 2) ^ T * q ^ 2)) +
        (ε / β) * ((q - (q ^ 2) ^ T * q) / (1 - (q ^ 2) ^ T * q ^ 2)) - ε / β)
      Filter.atTop (nhds ((ε / β) * (q - 1))) := by
    have hlim := ((hf1.const_mul (1 + ε / β)).add (hf2.const_mul (ε / β))).sub_const (ε / β)
    rwa [show (1 + ε / β) * 0 + ε / β * q - ε / β = (ε / β) * (q - 1) by ring] at hlim
  refine hcomb.congr fun T ↦ ?_
  rw [quadFreeSol_def, ite_eq_left_iff.mpr fun h ↦ absurd hβ h]
  dsimp only [q]
  rw [Nat.add_sub_cancel_left, pow_one, pow_one]
  have hr_ne : r ≠ 0 := hr_pos.ne'
  have hmul1 : r ^ (T + 1) * (r⁻¹ ^ T * r⁻¹) = 1 := by
    rw [← pow_succ, ← mul_pow, mul_inv_cancel₀ hr_ne, one_pow]
  have hmulT : r ^ T * r⁻¹ ^ T = 1 := by rw [← mul_pow, mul_inv_cancel₀ hr_ne, one_pow]
  have hinv_ne : r⁻¹ ^ T * r⁻¹ ≠ 0 :=
    mul_ne_zero (pow_ne_zero T (inv_ne_zero hr_ne)) (inv_ne_zero hr_ne)
  have hden_eq :
      (r ^ (T + 1) - r⁻¹ ^ (T + 1)) * (r⁻¹ ^ T * r⁻¹) = 1 - (r⁻¹ ^ 2) ^ T * r⁻¹ ^ 2 := by
    calc (r ^ (T + 1) - r⁻¹ ^ (T + 1)) * (r⁻¹ ^ T * r⁻¹)
        = r ^ (T + 1) * (r⁻¹ ^ T * r⁻¹) - r⁻¹ ^ (T + 1) * (r⁻¹ ^ T * r⁻¹) := sub_mul _ _ _
      _ = 1 - (r⁻¹ ^ 2) ^ T * r⁻¹ ^ 2 := by rw [hmul1, ← pow_mul]; ring
  have hnum2_eq : (r ^ T - r⁻¹ ^ T) * (r⁻¹ ^ T * r⁻¹) = r⁻¹ - (r⁻¹ ^ 2) ^ T * r⁻¹ := by
    calc (r ^ T - r⁻¹ ^ T) * (r⁻¹ ^ T * r⁻¹)
        = (r ^ T * r⁻¹ ^ T) * r⁻¹ - r⁻¹ ^ T * (r⁻¹ ^ T * r⁻¹) := by ring
      _ = r⁻¹ - (r⁻¹ ^ 2) ^ T * r⁻¹ := by rw [hmulT, ← pow_mul]; ring
  rw [← mul_div_mul_right (r - r⁻¹) _ hinv_ne, ← mul_div_mul_right (r ^ T - r⁻¹ ^ T) _ hinv_ne,
    hden_eq, hnum2_eq]

/-- For $\beta = 0$ and $\varepsilon > 0$, $\lim_{T \to \infty} J_{T+1}(T) = -\infty$. -/
theorem tendsto_quadFreeSol_pred_zero {ε : ℝ} (hε : 0 < ε) :
    Filter.Tendsto (fun T : ℕ ↦ quadFreeSol 0 ε (T + 1) T) Filter.atTop Filter.atBot := by
  rw [Filter.tendsto_atBot]; intro b
  obtain ⟨N, hN⟩ := exists_nat_ge (2 * (1 - b) / ε)
  refine Filter.eventually_atTop.mpr ⟨N, fun T hT ↦ ?_⟩
  have hval : quadFreeSol 0 ε (T + 1) T = 1 / ((T : ℝ) + 1) - (ε / 2) * (T : ℝ) := by
    rw [quadFreeSol_zero_beta_eq ε (by omega : 1 ≤ T + 1) T]
    have hT1_ne : ((T + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    push_cast; field_simp [hT1_ne]; ring
  have h0T : (0 : ℝ) ≤ T := Nat.cast_nonneg T
  have h1 : 1 / ((T : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
  have hmul := (div_le_iff₀ hε).mp (le_trans hN (Nat.cast_le.mpr hT))
  linarith

/-- For $\beta \ge 0$ and $\varepsilon > 0$, there exists $T \ge 1$ such that
$J_{T+1}(T) < 0$. -/
theorem exists_quadFreeSol_succ_neg {β ε : ℝ} (hβ : 0 ≤ β) (hε : 0 < ε) :
    ∃ T : ℕ, 1 ≤ T ∧ quadFreeSol β ε (T + 1) T < 0 := by
  rcases eq_or_lt_of_le hβ with rfl | hβpos
  · obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
      ((Filter.tendsto_atBot.mp (tendsto_quadFreeSol_pred_zero hε)) (-1))
    exact ⟨max N 1, le_max_right N 1, by linarith [hN (max N 1) (le_max_left N 1)]⟩
  · have hlim_neg : (ε / β) * ((quadCharRoot β)⁻¹ - 1) < 0 :=
      mul_neg_of_pos_of_neg (div_pos hε hβpos)
        (sub_neg.mpr (inv_lt_one_of_one_lt₀ (quadCharRoot_gt_one hβpos)))
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
      ((tendsto_order.mp (tendsto_quadFreeSol_pred_of_pos hβpos ε)).2 0 hlim_neg)
    exact ⟨max N 1, le_max_right N 1, hN (max N 1) (le_max_left N 1)⟩

/-- Cutoff time $T_0(\beta, \varepsilon) = \min \{T \ge 1 \mid J_{T+1}(T) < 0\}$ (totalized to
$1$ outside the domain $\beta \ge 0$, $\varepsilon > 0$). -/
noncomputable def quadCutoffTime (β ε : ℝ) : ℕ := by
  classical
  exact if h : ∃ T : ℕ, 1 ≤ T ∧ quadFreeSol β ε (T + 1) T < 0 then Nat.find h else 1

/-- The cutoff time satisfies $1 \le T_0(\beta, \varepsilon)$. -/
theorem one_le_quadCutoffTime (β ε : ℝ) : 1 ≤ quadCutoffTime β ε := by
  classical
  unfold quadCutoffTime; split_ifs with h
  · exact (Nat.find_spec h).1
  · exact le_rfl

/-- For $\beta \ge 0$ and $\varepsilon > 0$, $J_{T_0 + 1}(T_0) < 0$ at
$T_0 = \mathrm{quadCutoffTime}(\beta, \varepsilon)$. -/
theorem quadFreeSol_succ_cutoff_neg {β ε : ℝ} (hβ : 0 ≤ β) (hε : 0 < ε) :
    quadFreeSol β ε (quadCutoffTime β ε + 1) (quadCutoffTime β ε) < 0 := by
  classical
  unfold quadCutoffTime; split_ifs with h
  · exact (Nat.find_spec h).2
  · exact absurd (exists_quadFreeSol_succ_neg hβ hε) h

/-- For $1 \le T < T_0(\beta, \varepsilon)$, one has $J_{T+1}(T) \ge 0$. -/
theorem quadFreeSol_succ_nonneg_of_lt_cutoff {β ε : ℝ} (hβ : 0 ≤ β) (hε : 0 < ε) {T : ℕ}
    (hT1 : 1 ≤ T) (hT : T < quadCutoffTime β ε) :
    0 ≤ quadFreeSol β ε (T + 1) T := by
  classical
  unfold quadCutoffTime at hT; split_ifs at hT with h
  · have hmin := Nat.find_min h hT; push Not at hmin; exact hmin hT1
  · exact absurd (exists_quadFreeSol_succ_neg hβ hε) h

/-- Defining characterization of `quadCutoffTime β ε` on $\beta \ge 0$, $\varepsilon > 0$. -/
theorem quadCutoffTime_eq_iff {β ε : ℝ} (hβ : 0 ≤ β) (hε : 0 < ε) {T₀ : ℕ} :
    quadCutoffTime β ε = T₀ ↔
      1 ≤ T₀ ∧ quadFreeSol β ε (T₀ + 1) T₀ < 0 ∧
        ∀ T, 1 ≤ T → T < T₀ → 0 ≤ quadFreeSol β ε (T + 1) T := by
  constructor
  · rintro rfl
    exact ⟨one_le_quadCutoffTime β ε, quadFreeSol_succ_cutoff_neg hβ hε,
      fun _ h1 hlt ↦ quadFreeSol_succ_nonneg_of_lt_cutoff hβ hε h1 hlt⟩
  · rintro ⟨h1, hneg, hmin⟩
    rcases lt_trichotomy (quadCutoffTime β ε) T₀ with hlt | heq | hgt
    · linarith [hmin _ (one_le_quadCutoffTime β ε) hlt, quadFreeSol_succ_cutoff_neg hβ hε]
    · exact heq
    · linarith [quadFreeSol_succ_nonneg_of_lt_cutoff hβ hε h1 hgt]

private lemma laplacian1D_ite_le (g : ℕ → ℝ) {M t : ℕ} (ht : t < M) :
    laplacian1D (fun s ↦ if s ≤ M then g s else 0) t = laplacian1D g t := by
  simp only [laplacian1D_apply, ite_eq_left_iff.mpr fun h ↦ absurd (by omega : t + 1 ≤ M) h,
    ite_eq_left_iff.mpr fun h ↦ absurd (by omega : t ≤ M) h,
    ite_eq_left_iff.mpr fun h ↦ absurd (by omega : t - 1 ≤ M) h]

/-- Inductive negativity step via the discrete comparison and strong maximum principles: if
$J_{T+1}(T) < 0$ ($T \ge 1$), then $J_{T+2}(T+1) < 0$. -/
theorem quadFreeSol_succ_neg_step {β ε : ℝ} (hβ : 0 ≤ β) (hε : 0 < ε) {T : ℕ} (hT : 1 ≤ T)
    (hneg : quadFreeSol β ε (T + 1) T < 0) :
    quadFreeSol β ε (T + 2) (T + 1) < 0 := by
  let J : ℕ → ℝ := fun t ↦ if t ≤ T + 1 then quadFreeSol β ε (T + 1) t else 0
  have hJ0 : J 0 = 1 := by simp [J, quadFreeSol_zero hβ (by omega : 1 ≤ T + 1)]
  have hJT1 : J (T + 1) = 0 := by simp [J, quadFreeSol_self hβ (by omega : 1 ≤ T + 1)]
  have hJT2 : J (T + 2) = 0 := ite_eq_right_iff.mpr fun h ↦ by omega
  have hJT : J T = quadFreeSol β ε (T + 1) T := ite_eq_left_iff.mpr fun h ↦ absurd (by omega) h
  have hlap_T1 : laplacian1D J (T + 1) - β * J (T + 1) = quadFreeSol β ε (T + 1) T := by
    rw [laplacian1D_apply, show T + 1 + 1 = T + 2 by ring, Nat.add_sub_cancel, hJT2, hJT1, hJT]
    ring
  have hdiff : ∀ t : ℕ, 0 < t → t < T + 2 →
      laplacian1D J t - β * J t ≤
        laplacian1D (quadFreeSol β ε (T + 2)) t - β * quadFreeSol β ε (T + 2) t := by
    intro t ht0 ht2
    rw [show laplacian1D (quadFreeSol β ε (T + 2)) t - β * quadFreeSol β ε (T + 2) t = ε by
      linarith [quadFreeSol_laplacian (ε := ε) hβ ht0 ht2]]
    rcases eq_or_lt_of_le (by omega : t ≤ T + 1) with rfl | hlt
    · linarith [hlap_T1]
    · rw [laplacian1D_ite_le _ hlt,
        show J t = quadFreeSol β ε (T + 1) t from ite_eq_left_iff.mpr fun h ↦ absurd hlt.le h]
      linarith [quadFreeSol_laplacian (ε := ε) hβ ht0 hlt]
  have hcp := discrete_comparison_principle_nat hβ (t₀ := 0) (t₁ := T + 2) (by omega) hdiff
    (by rw [hJ0, quadFreeSol_zero hβ (by omega : 1 ≤ T + 2)])
    (by rw [hJT2, quadFreeSol_self hβ (by omega : 1 ≤ T + 2)])
  have hle0 : quadFreeSol β ε (T + 2) (T + 1) ≤ 0 := by
    linarith [hcp.1 (T + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩), hJT1]
  refine lt_of_le_of_ne hle0 fun heq ↦ ?_
  have hall := hcp.2 ⟨T + 1, by omega, by omega, by rw [heq, hJT1]⟩
  have heqT := hall T (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
  have heqT1 := hall (T + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
  have heqT2 := hall (T + 2) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
  have hpde := quadFreeSol_laplacian (ε := ε) hβ (t := T + 1) (T := T + 2) (by omega) (by omega)
  rw [laplacian1D_apply, show T + 1 + 1 = T + 2 by ring, Nat.add_sub_cancel, heqT, heqT1, heqT2,
    hJT2, hJT1, hJT] at hpde
  linarith

private lemma quadFreeSol_succ_neg_of_cutoff_le {β ε : ℝ} (hβ : 0 ≤ β) (hε : 0 < ε) {T : ℕ}
    (hT : quadCutoffTime β ε ≤ T) : quadFreeSol β ε (T + 1) T < 0 := by
  induction T, hT using Nat.le_induction with
  | base => exact quadFreeSol_succ_cutoff_neg hβ hε
  | succ k hk ih =>
    exact quadFreeSol_succ_neg_step hβ hε (le_trans (one_le_quadCutoffTime β ε) hk) ih

/-- Characterization of finite-horizon positivity of the free solution: for $\beta \ge 0$,
$\varepsilon > 0$, and $T \ge 1$, $J_T(t) \ge 0$ for all $t \in \{0, \ldots, T\}$ if and only if
$T \le T_0(\beta, \varepsilon)$. -/
theorem quadFreeSol_nonneg_iff_le_cutoff {β ε : ℝ} (hβ : 0 ≤ β) (hε : 0 < ε) {T : ℕ}
    (hT : 1 ≤ T) :
    (∀ t ≤ T, 0 ≤ quadFreeSol β ε T t) ↔ T ≤ quadCutoffTime β ε := by
  constructor
  · intro hall; by_contra hgt; push Not at hgt
    have hneg := quadFreeSol_succ_neg_of_cutoff_le hβ hε (by omega : quadCutoffTime β ε ≤ T - 1)
    rw [Nat.sub_add_cancel hT] at hneg
    linarith [hall (T - 1) (by omega)]
  · intro hle
    rcases eq_or_lt_of_le hT with rfl | hT2
    · intro t ht
      rcases (by omega : t = 0 ∨ t = 1) with rfl | rfl
      · rw [quadFreeSol_zero hβ le_rfl]; norm_num
      · rw [quadFreeSol_self hβ le_rfl]
    · have hstep := quadFreeSol_succ_nonneg_of_lt_cutoff hβ hε (T := T - 1) (by omega) (by omega)
      rw [Nat.sub_add_cancel hT] at hstep
      exact quadFreeSol_nonneg_of_pred_nonneg hβ hε.le hT hstep

/-- Existential formulation of the cutoff-time positivity characterization: for $\beta \ge 0$
and $\varepsilon > 0$, there exists $T_0 \ge 1$ such that for every $T \ge 1$,
$J_T \ge 0$ on $\{0, \ldots, T\}$ if and only if $T \le T_0$. -/
theorem exists_cutoff_quadFreeSol_nonneg_iff {β ε : ℝ} (hβ : 0 ≤ β) (hε : 0 < ε) :
    ∃ T₀ : ℕ, 1 ≤ T₀ ∧ ∀ ⦃T : ℕ⦄, 1 ≤ T → ((∀ t ≤ T, 0 ≤ quadFreeSol β ε T t) ↔ T ≤ T₀) :=
  ⟨quadCutoffTime β ε, one_le_quadCutoffTime β ε,
    fun _ hT ↦ quadFreeSol_nonneg_iff_le_cutoff hβ hε hT⟩

/-! ### 3. Explicit Quadratic Obstacle Solution, Variational Optimality, and Cutoff Formula -/

/-- Explicit solution $j(t) = J_{\min(T, T_0)}(t) \mathbf{1}_{t \le \min(T, T_0)}$ of the
discrete quadratic obstacle problem on $\{0, \ldots, T\}$. -/
noncomputable def quadObstacleSol (β ε : ℝ) (T t : ℕ) : ℝ :=
  if t ≤ min T (quadCutoffTime β ε) then
    quadFreeSol β ε (min T (quadCutoffTime β ε)) t
  else 0

lemma quadObstacleSol_def (β ε : ℝ) (T t : ℕ) :
    quadObstacleSol β ε T t =
      if t ≤ min T (quadCutoffTime β ε) then
        quadFreeSol β ε (min T (quadCutoffTime β ε)) t
      else 0 := rfl

/-- Boundary value $j(0) = 1$ of the quadratic obstacle solution for $\beta \ge 0$, $T \ge 1$. -/
@[simp, grind =]
theorem quadObstacleSol_zero {β ε : ℝ} (hβ : 0 ≤ β) {T : ℕ} (hT : 1 ≤ T) :
    quadObstacleSol β ε T 0 = 1 := by
  rw [quadObstacleSol_def]; simp [quadFreeSol_zero hβ (le_min hT (one_le_quadCutoffTime β ε))]

/-- Boundary value $j(T) = 0$ of the quadratic obstacle solution for $\beta \ge 0$, $T \ge 1$. -/
@[simp, grind =]
theorem quadObstacleSol_self {β ε : ℝ} (hβ : 0 ≤ β) {T : ℕ} (hT : 1 ≤ T) :
    quadObstacleSol β ε T T = 0 := by
  rw [quadObstacleSol_def]; split_ifs with hle
  · rw [le_antisymm (min_le_left _ _) hle, quadFreeSol_self hβ hT]
  · rfl

/-- Nonnegativity of the quadratic obstacle solution for $\beta \ge 0$, $\varepsilon > 0$,
$T \ge 1$. -/
theorem quadObstacleSol_nonneg {β ε : ℝ} (hβ : 0 ≤ β) (hε : 0 < ε) {T : ℕ} (hT : 1 ≤ T)
    (t : ℕ) : 0 ≤ quadObstacleSol β ε T t := by
  rw [quadObstacleSol_def]; split_ifs with ht
  · exact (quadFreeSol_nonneg_iff_le_cutoff hβ hε (le_min hT (one_le_quadCutoffTime β ε))).mpr
      (min_le_right _ _) t ht
  · exact le_rfl

private lemma quadFreeSol_cutoff_pred_le_eps {β ε : ℝ} (hβ : 0 ≤ β) (hε : 0 < ε) :
    quadFreeSol β ε (quadCutoffTime β ε) (quadCutoffTime β ε - 1) ≤ ε := by
  let T₀ := quadCutoffTime β ε
  have hT₀ : 1 ≤ T₀ := one_le_quadCutoffTime β ε
  by_contra hgt; push Not at hgt
  let w : ℕ → ℝ := fun s ↦ if s ≤ T₀ then quadFreeSol β ε T₀ s else 0
  have hw0 : w 0 = 1 := by simp [w, quadFreeSol_zero hβ hT₀]
  have hwT0 : w T₀ = 0 := by simp [w, quadFreeSol_self hβ hT₀]
  have hwT1 : w (T₀ + 1) = 0 := ite_eq_right_iff.mpr fun h ↦ by omega
  have hdiff : ∀ s : ℕ, 0 < s → s < T₀ + 1 →
      laplacian1D (quadFreeSol β ε (T₀ + 1)) s - β * quadFreeSol β ε (T₀ + 1) s ≤
        laplacian1D w s - β * w s := by
    intro s hs0 hs1
    rw [show laplacian1D (quadFreeSol β ε (T₀ + 1)) s - β * quadFreeSol β ε (T₀ + 1) s = ε by
      linarith [quadFreeSol_laplacian (ε := ε) hβ hs0 hs1]]
    rcases eq_or_lt_of_le (by omega : s ≤ T₀) with rfl | hlt
    · have hw_pred : w (T₀ - 1) = quadFreeSol β ε T₀ (T₀ - 1) :=
        ite_eq_left_iff.mpr fun h ↦ absurd (by omega) h
      rw [laplacian1D_apply, hwT1, hwT0, hw_pred]; linarith
    · rw [laplacian1D_ite_le _ hlt,
        show w s = quadFreeSol β ε T₀ s from ite_eq_left_iff.mpr fun h ↦ absurd hlt.le h]
      linarith [quadFreeSol_laplacian (ε := ε) hβ hs0 hlt]
  have hcp := (discrete_comparison_principle_nat hβ (t₀ := 0) (t₁ := T₀ + 1) (by omega) hdiff
    (by rw [hw0, quadFreeSol_zero hβ (by omega : 1 ≤ T₀ + 1)])
    (by rw [hwT1, quadFreeSol_self hβ (by omega : 1 ≤ T₀ + 1)])).1
    T₀ (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
  linarith [hwT0, quadFreeSol_succ_cutoff_neg hβ hε]

/-- The explicit function `quadObstacleSol β ε T` solves the discrete quadratic obstacle problem
$\min \{j(t), -\Delta j(t) + \beta j(t) + \varepsilon\} = 0$ on $\{1, \ldots, T - 1\}$. -/
theorem quadObstacleSol_solves_obstacle_eq {β ε : ℝ} (hβ : 0 ≤ β) (hε : 0 < ε) {T : ℕ}
    (hT : 1 ≤ T) :
    ∀ t ∈ Finset.Icc 1 (T - 1),
      min (quadObstacleSol β ε T t)
        (-laplacian1D (quadObstacleSol β ε T) t + β * quadObstacleSol β ε T t + ε) = 0 := by
  intro t ht
  obtain ⟨ht1, htT1⟩ := Finset.mem_Icc.mp ht
  have htT : t < T := by omega
  let M := min T (quadCutoffTime β ε)
  have hM1 : 1 ≤ M := le_min hT (one_le_quadCutoffTime β ε)
  have hjM : quadObstacleSol β ε T M = 0 := by
    rw [quadObstacleSol_def]; simp [M, quadFreeSol_self hβ hM1]
  rcases lt_trichotomy t M with hlt | rfl | hgt
  · have hrhs : -laplacian1D (quadObstacleSol β ε T) t + β * quadObstacleSol β ε T t + ε = 0 := by
      have hfun : quadObstacleSol β ε T = fun s ↦ if s ≤ M then quadFreeSol β ε M s else 0 := rfl
      rw [hfun, laplacian1D_ite_le _ hlt]; dsimp only
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hlt.le h]
      linarith [quadFreeSol_laplacian (ε := ε) hβ ht1 hlt]
    rw [hrhs, min_eq_right (quadObstacleSol_nonneg hβ hε hT t)]
  · have hM_eq : M = quadCutoffTime β ε := by simp only [M] at htT ⊢; omega
    have hp1 : quadObstacleSol β ε T (M + 1) = 0 := by
      rw [quadObstacleSol_def]; exact ite_eq_right_iff.mpr fun h ↦ by omega
    have hm1 : quadObstacleSol β ε T (M - 1) = quadFreeSol β ε M (M - 1) := by
      rw [quadObstacleSol_def]; exact ite_eq_left_iff.mpr fun h ↦ absurd (by omega) h
    rw [laplacian1D_apply, hp1, hjM, hm1, hM_eq]
    exact min_eq_left (by linarith [quadFreeSol_cutoff_pred_le_eps hβ hε])
  · have hp1 : quadObstacleSol β ε T (t + 1) = 0 := by
      rw [quadObstacleSol_def]; exact ite_eq_right_iff.mpr fun h ↦ by omega
    have h0 : quadObstacleSol β ε T t = 0 := by
      rw [quadObstacleSol_def]; exact ite_eq_right_iff.mpr fun h ↦ by omega
    have hm1 : quadObstacleSol β ε T (t - 1) = 0 := by
      rcases eq_or_lt_of_le (by omega : M ≤ t - 1) with heq | _
      · rw [← heq]; exact hjM
      · rw [quadObstacleSol_def]; exact ite_eq_right_iff.mpr fun h ↦ by omega
    rw [laplacian1D_apply, hp1, h0, hm1]; simp [min_eq_left hε.le]

/-- Monotonicity of the explicit quadratic obstacle solution (`diffBack ≤ 0` for $t \ge 1$,
ensuring $i(a, b, t) = i(a, a, t - 1) - i(a, a, t) \ge 0$ in the dynamic Beckmann flow). -/
theorem diffBack_quadObstacleSol_nonpos {β ε : ℝ} (hβ : 0 ≤ β) (hε : 0 < ε) {T t : ℕ}
    (hT : 1 ≤ T) (ht1 : 1 ≤ t) :
    diffBack (quadObstacleSol β ε T) t ≤ 0 := by
  let M := min T (quadCutoffTime β ε)
  have hM1 : 1 ≤ M := le_min hT (one_le_quadCutoffTime β ε)
  have hJM_nonneg : ∀ s ≤ M, 0 ≤ quadFreeSol β ε M s :=
    (quadFreeSol_nonneg_iff_le_cutoff hβ hε hM1).mpr (min_le_right _ _)
  rcases le_or_gt t M with hle | hgt
  · have hg : ∀ k < M - 1,
        diffFwd (fun r ↦ -diffBack (quadFreeSol β ε M) (r + 1)) k ≤ 0 := fun k hk ↦ by
      have hlap := diffFwd_diffBack_eq_laplacian1D (quadFreeSol β ε M) (t := k + 1) (by omega)
      have hpde := quadFreeSol_laplacian (ε := ε) hβ (t := k + 1) (T := M) (by omega) (by omega)
      have hpos : 0 ≤ quadFreeSol β ε M (k + 1) := hJM_nonneg (k + 1) (by omega)
      rw [diffFwd_apply] at hlap ⊢
      nlinarith
    have hmono := nonincreasing_of_diffFwd_nonpos hg (by omega : t - 1 ≤ M - 1) le_rfl
    have htop : diffBack (quadFreeSol β ε M) M ≤ 0 := by
      rw [diffBack_apply, quadFreeSol_self hβ hM1]
      linarith [hJM_nonneg (M - 1) (by omega)]
    rw [Nat.sub_add_cancel ht1, Nat.sub_add_cancel hM1] at hmono
    rw [diffBack_apply, quadObstacleSol_def, quadObstacleSol_def,
      ite_eq_left_iff.mpr fun h ↦ absurd hle h,
      ite_eq_left_iff.mpr fun h ↦ absurd (by omega : t - 1 ≤ M) h, ← diffBack_apply]
    linarith
  · rw [diffBack_apply, quadObstacleSol_def, ite_eq_right_iff.mpr fun h ↦ by omega]
    linarith [quadObstacleSol_nonneg hβ hε hT (t - 1)]

/-- Discrete quadratic energy functional
$\mathcal{E}_{\beta,\varepsilon}^T(j) = \sum_{t=1}^T \bigl(\frac{1}{2} (D^- j(t))^2 +
\frac{\beta}{2} j(t)^2 + \varepsilon j(t)\bigr)$. -/
noncomputable def quadObstacleEnergy (β ε : ℝ) (T : ℕ) (j : ℕ → ℝ) : ℝ :=
  ∑ t ∈ Finset.Icc 1 T, ((1 / 2 : ℝ) * (diffBack j t) ^ 2 + (β / 2) * (j t) ^ 2 + ε * j t)

lemma quadObstacleEnergy_def (β ε : ℝ) (T : ℕ) (j : ℕ → ℝ) :
    quadObstacleEnergy β ε T j =
      ∑ t ∈ Finset.Icc 1 T, ((1 / 2 : ℝ) * (diffBack j t) ^ 2 + (β / 2) * (j t) ^ 2 + ε * j t) :=
  rfl

private lemma quadObstacleEnergy_sub_eq (β ε : ℝ) {T : ℕ} (hT : 1 ≤ T) {j k : ℕ → ℝ}
    (h0 : k 0 = j 0) (hT_bd : k T = j T) :
    let h : ℕ → ℝ := fun t ↦ k t - j t
    quadObstacleEnergy β ε T k - quadObstacleEnergy β ε T j =
      (∑ t ∈ Finset.Icc 1 T, ((1 / 2 : ℝ) * (diffBack h t) ^ 2 + (β / 2) * (h t) ^ 2)) +
        ∑ t ∈ Finset.Icc 1 (T - 1), (-laplacian1D j t + β * j t + ε) * h t := by
  dsimp only
  let h : ℕ → ℝ := fun t ↦ k t - j t
  have hh0 : h 0 = 0 := sub_eq_zero.mpr h0
  have hhT : h T = 0 := sub_eq_zero.mpr hT_bd
  have hpt : ∀ t : ℕ,
      ((1 / 2 : ℝ) * (diffBack k t) ^ 2 + (β / 2) * (k t) ^ 2 + ε * k t) -
        ((1 / 2 : ℝ) * (diffBack j t) ^ 2 + (β / 2) * (j t) ^ 2 + ε * j t) =
      ((1 / 2 : ℝ) * (diffBack h t) ^ 2 + (β / 2) * (h t) ^ 2) +
        (diffBack j t * diffBack h t + (β * j t + ε) * h t) := fun t ↦ by
    have hd : diffBack k t = diffBack j t + diffBack h t := by simp [h, diffBack_apply]; ring
    rw [hd, show k t = j t + h t by simp [h]]; ring
  rw [quadObstacleEnergy_def, quadObstacleEnergy_def, ← Finset.sum_sub_distrib]
  simp_rw [hpt]
  nth_rw 1 [Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_add_distrib, sum_diffBack_mul_diffBack_eq j h hT, hh0, hhT]
  have hsplit : ∑ t ∈ Finset.Icc 1 T, (β * j t + ε) * h t =
      ∑ t ∈ Finset.Icc 1 (T - 1), (β * j t + ε) * h t := by
    conv_lhs =>
      rw [← Nat.sub_add_cancel hT, Finset.sum_Icc_succ_top (by omega : 1 ≤ T - 1 + 1),
        Nat.sub_add_cancel hT, hhT, mul_zero, add_zero]
  rw [hsplit, mul_zero, mul_zero, sub_self, zero_sub, ← Finset.sum_neg_distrib,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun t _ ↦ by ring

/-- Variational optimality characterization: a nonnegative function $j$ with $j(0) = 1$ and
$j(T) = 0$ solves the discrete quadratic obstacle problem on $\{1, \ldots, T - 1\}$ if and only
if it minimizes `quadObstacleEnergy β ε T` over all nonnegative $k$ with $k(0) = 1$, $k(T) = 0$. -/
theorem quadObstacle_eq_iff_isMin {β ε : ℝ} (hβ : 0 ≤ β) {T : ℕ} (hT : 1 ≤ T) {j : ℕ → ℝ}
    (hj0 : j 0 = 1) (hjT : j T = 0) (hj_nonneg : ∀ t ≤ T, 0 ≤ j t) :
    (∀ t ∈ Finset.Icc 1 (T - 1), min (j t) (-laplacian1D j t + β * j t + ε) = 0) ↔
      (∀ k : ℕ → ℝ, (∀ t ≤ T, 0 ≤ k t) → k 0 = 1 → k T = 0 →
        quadObstacleEnergy β ε T j ≤ quadObstacleEnergy β ε T k) := by
  constructor
  · intro hj k hk_nonneg hk0 hkT
    have hsub := quadObstacleEnergy_sub_eq β ε hT (hk0.trans hj0.symm) (hkT.trans hjT.symm)
    have hq_nonneg : 0 ≤ ∑ t ∈ Finset.Icc 1 T,
        ((1 / 2 : ℝ) * (diffBack (fun s ↦ k s - j s) t) ^ 2 + (β / 2) * (k t - j t) ^ 2) :=
      Finset.sum_nonneg fun t _ ↦ by positivity
    have hl_nonneg : 0 ≤ ∑ t ∈ Finset.Icc 1 (T - 1),
        (-laplacian1D j t + β * j t + ε) * (k t - j t) := by
      refine Finset.sum_nonneg fun t ht ↦ ?_
      have hge := le_min_iff.mp (hj t ht).symm.le
      have hk_t : 0 ≤ k t := hk_nonneg t (by have := (Finset.mem_Icc.mp ht).2; omega)
      rcases min_eq_iff.mp (hj t ht) with ⟨hjt0, _⟩ | ⟨hrhs0, _⟩
      · have hprod : 0 ≤ (-laplacian1D j t + β * j t + ε) * k t := mul_nonneg hge.2 hk_t
        linarith [show (-laplacian1D j t + β * j t + ε) * (k t - j t) =
          (-laplacian1D j t + β * j t + ε) * k t by rw [hjt0, sub_zero]]
      · rw [hrhs0, zero_mul]
    linarith
  · intro hmin t₀ ht₀
    obtain ⟨ht₀1, ht₀2⟩ := Finset.mem_Icc.mp ht₀
    let rhs : ℝ := -laplacian1D j t₀ + β * j t₀ + ε
    let u : ℕ → ℝ := fun t ↦ if t = t₀ then 1 else 0
    let C : ℝ := ∑ t ∈ Finset.Icc 1 T, ((1 / 2 : ℝ) * (diffBack u t) ^ 2 + (β / 2) * (u t) ^ 2)
    have hC_nonneg : 0 ≤ C := Finset.sum_nonneg fun t _ ↦ by positivity
    have hu0 : u 0 = 0 := ite_eq_right_iff.mpr fun h ↦ by omega
    have huT : u T = 0 := ite_eq_right_iff.mpr fun h ↦ by omega
    have hpert : ∀ δ : ℝ, (∀ t ≤ T, 0 ≤ j t + δ * u t) → 0 ≤ δ ^ 2 * C + δ * rhs :=
      fun δ hnonneg ↦ by
        let k : ℕ → ℝ := fun t ↦ j t + δ * u t
        have hk0 : k 0 = 1 := by simp [k, hu0, hj0]
        have hkT : k T = 0 := by simp [k, huT, hjT]
        have hle := hmin k hnonneg hk0 hkT
        have hsub := quadObstacleEnergy_sub_eq β ε hT (hk0.trans hj0.symm) (hkT.trans hjT.symm)
        rw [show (fun t ↦ k t - j t) = fun t ↦ δ * u t by ext t; simp [k]] at hsub
        have hq : (∑ t ∈ Finset.Icc 1 T,
            ((1 / 2 : ℝ) * (diffBack (fun s ↦ δ * u s) t) ^ 2 + (β / 2) * (δ * u t) ^ 2)) =
            δ ^ 2 * C := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun t _ ↦ by rw [diffBack_smul]; ring
        have hl : (∑ t ∈ Finset.Icc 1 (T - 1),
            (-laplacian1D j t + β * j t + ε) * (δ * u t)) = δ * rhs := by
          have hsum_u : (∑ t ∈ Finset.Icc 1 (T - 1),
              (-laplacian1D j t + β * j t + ε) * (δ * u t)) =
              ∑ t ∈ Finset.Icc 1 (T - 1),
                if t = t₀ then δ * (-laplacian1D j t + β * j t + ε) else 0 :=
            Finset.sum_congr rfl fun t _ ↦ by simp only [u]; split_ifs <;> ring
          rw [hsum_u, Finset.sum_ite_eq' _ _ (fun t ↦ δ * (-laplacian1D j t + β * j t + ε)),
            ite_eq_left_iff.mpr fun h ↦ absurd ht₀ h]
        linarith
    have hrhs_nonneg : 0 ≤ rhs := by
      by_contra hneg; push Not at hneg
      let δ : ℝ := -rhs / (2 * (C + 1))
      have hδ_pos : 0 < δ := div_pos (neg_pos.mpr hneg) (by linarith)
      have hineq := hpert δ fun t ht ↦ by
        have hu_t : 0 ≤ u t := by simp only [u]; split_ifs <;> norm_num
        nlinarith [hj_nonneg t ht]
      have hmul : δ * (2 * (C + 1)) = -rhs := div_mul_cancel₀ (-rhs) (by linarith)
      nlinarith
    have hj_t0 : 0 ≤ j t₀ := hj_nonneg t₀ (by omega)
    change min (j t₀) rhs = 0
    rcases eq_or_lt_of_le hj_t0 with hj0_eq | hj_pos
    · rw [← hj0_eq, min_eq_left hrhs_nonneg]
    · have hrhs_eq0 : rhs = 0 := by
        refine le_antisymm ?_ hrhs_nonneg
        by_contra hpos; push Not at hpos
        let δ₀ : ℝ := min (j t₀) (rhs / (2 * (C + 1)))
        have hδ₀_pos : 0 < δ₀ := lt_min hj_pos (div_pos hpos (by linarith))
        have hineq := hpert (-δ₀) fun t ht ↦ by
          simp only [u]; split_ifs with heq
          · subst heq; linarith [min_le_left (j t) (rhs / (2 * (C + 1)))]
          · simpa using hj_nonneg t ht
        have h1 : δ₀ * (2 * (C + 1)) ≤ rhs :=
          (le_div_iff₀ (by linarith)).mp (min_le_right _ _)
        nlinarith
      rw [hrhs_eq0, min_eq_right hj_t0]

/-- Supersolution comparison principle for the discrete quadratic obstacle problem: if $j$ solves
the obstacle equation on $\{1, \ldots, T - 1\}$, $v$ is a supersolution, and $j \le v$ on the
boundary $\{0, T\}$, then $j \le v$ on $\{0, \ldots, T\}$. -/
theorem quadObstacle_le_of_supersol {β ε : ℝ} (hβ : 0 ≤ β) {T : ℕ} (hT : 1 ≤ T) {j v : ℕ → ℝ}
    (hj : ∀ t ∈ Finset.Icc 1 (T - 1), min (j t) (-laplacian1D j t + β * j t + ε) = 0)
    (hv : ∀ t ∈ Finset.Icc 1 (T - 1), 0 ≤ min (v t) (-laplacian1D v t + β * v t + ε))
    (h0 : j 0 ≤ v 0) (hT_bd : j T ≤ v T) :
    ∀ t ∈ Finset.Icc 0 T, j t ≤ v t := by
  classical
  intro t ht; by_contra hgt; push Not at hgt
  let u : ℕ → ℝ := fun s ↦ j s - v s
  obtain ⟨t_max, ht_max_mem, ht_max_ge⟩ := Finset.exists_max_image (Finset.Icc 0 T) u ⟨t, ht⟩
  let M : ℝ := u t_max
  have hM_pos : 0 < M := lt_of_lt_of_le (sub_pos.mpr hgt) (ht_max_ge t ht)
  let S : Finset ℕ := (Finset.Icc 0 T).filter (fun s ↦ u s = M)
  have hS_ne : S.Nonempty := ⟨t_max, Finset.mem_filter.mpr ⟨ht_max_mem, rfl⟩⟩
  let tStar : ℕ := S.min' hS_ne
  have htStar := Finset.mem_filter.mp (Finset.min'_mem S hS_ne)
  have huStar : u tStar = M := htStar.2
  have htStar_bounds := Finset.mem_Icc.mp htStar.1
  have htStar_gt0 : 0 < tStar := by
    by_contra h0_eq; rw [show tStar = 0 by omega] at huStar
    linarith [show u 0 ≤ 0 from sub_nonpos.mpr h0]
  have htStar_ltT : tStar < T := lt_of_le_of_ne htStar_bounds.2 fun heq ↦ by
    rw [heq] at huStar; linarith [show u T ≤ 0 from sub_nonpos.mpr hT_bd]
  have htStar_int : tStar ∈ Finset.Icc 1 (T - 1) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hv_min := le_min_iff.mp (hv tStar htStar_int)
  have hj_pos : 0 < j tStar := by
    have hu_def : j tStar - v tStar = M := huStar
    linarith [hv_min.1]
  have hj_eq : -laplacian1D j tStar + β * j tStar + ε = 0 := by
    rcases min_eq_iff.mp (hj tStar htStar_int) with ⟨hj0, _⟩ | ⟨heq, _⟩
    · linarith
    · exact heq
  have hlap_u : 0 ≤ laplacian1D u tStar - β * u tStar := by
    rw [laplacian1D_sub j v tStar]; dsimp only [u]; linarith [hv_min.2, hj_eq]
  have hu_p1 : u (tStar + 1) ≤ M :=
    ht_max_ge (tStar + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
  have hu_m1 : u (tStar - 1) < M := lt_of_le_of_ne
    (ht_max_ge (tStar - 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)) fun heq ↦ by
      have hle := Finset.min'_le S (tStar - 1)
        (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, heq⟩)
      omega
  rw [laplacian1D_apply, huStar] at hlap_u
  nlinarith

/-- Uniqueness of solutions to the discrete quadratic obstacle problem with matching boundary
values on $\{0, T\}$. -/
theorem quadObstacle_unique {β ε : ℝ} (hβ : 0 ≤ β) {T : ℕ} (hT : 1 ≤ T) {j₁ j₂ : ℕ → ℝ}
    (hj₁ : ∀ t ∈ Finset.Icc 1 (T - 1), min (j₁ t) (-laplacian1D j₁ t + β * j₁ t + ε) = 0)
    (hj₂ : ∀ t ∈ Finset.Icc 1 (T - 1), min (j₂ t) (-laplacian1D j₂ t + β * j₂ t + ε) = 0)
    (h0 : j₁ 0 = j₂ 0) (hT_bd : j₁ T = j₂ T) :
    ∀ t ∈ Finset.Icc 0 T, j₁ t = j₂ t := fun t ht ↦
  le_antisymm
    (quadObstacle_le_of_supersol hβ hT hj₁ (fun s hs ↦ (hj₂ s hs).symm.le) h0.le hT_bd.le t ht)
    (quadObstacle_le_of_supersol hβ hT hj₂ (fun s hs ↦ (hj₁ s hs).symm.le) h0.ge hT_bd.ge t ht)

/-- Monotonicity of supersolutions in $(\beta, \varepsilon)$: any solution of the obstacle
equation for $(\beta_1, \varepsilon_1)$ is a supersolution for $(\beta_2, \varepsilon_2)$
whenever $\beta_1 \le \beta_2$ and $\varepsilon_1 \le \varepsilon_2$. -/
theorem quadObstacle_supersol_of_le_params {β₁ β₂ ε₁ ε₂ : ℝ} (hβ : β₁ ≤ β₂) (hε : ε₁ ≤ ε₂)
    {j : ℕ → ℝ} {t : ℕ} (hj : min (j t) (-laplacian1D j t + β₁ * j t + ε₁) = 0) :
    0 ≤ min (j t) (-laplacian1D j t + β₂ * j t + ε₂) := by
  have hge := le_min_iff.mp hj.symm.le
  exact le_min hge.1 (by linarith [mul_le_mul_of_nonneg_right hβ hge.1, hge.2])

/-- Antitonicity of the explicit quadratic obstacle solution with respect to
$(\beta, \varepsilon)$. -/
theorem quadObstacleSol_anti {β₁ β₂ ε₁ ε₂ : ℝ} (hβ₁ : 0 ≤ β₁) (hβ : β₁ ≤ β₂) (hε₁ : 0 < ε₁)
    (hε : ε₁ ≤ ε₂) {T t : ℕ} (hT : 1 ≤ T) (ht : t ≤ T) :
    quadObstacleSol β₂ ε₂ T t ≤ quadObstacleSol β₁ ε₁ T t := by
  have hβ₂ : 0 ≤ β₂ := le_trans hβ₁ hβ
  have hε₂ : 0 < ε₂ := lt_of_lt_of_le hε₁ hε
  exact quadObstacle_le_of_supersol hβ₂ hT (quadObstacleSol_solves_obstacle_eq hβ₂ hε₂ hT)
    (fun s hs ↦ quadObstacle_supersol_of_le_params hβ hε
      (quadObstacleSol_solves_obstacle_eq hβ₁ hε₁ hT s hs))
    (by rw [quadObstacleSol_zero hβ₂ hT, quadObstacleSol_zero hβ₁ hT])
    (by rw [quadObstacleSol_self hβ₂ hT, quadObstacleSol_self hβ₁ hT])
    t (Finset.mem_Icc.mpr ⟨Nat.zero_le t, ht⟩)

/-- Antitonicity of the cutoff time $T_0(\beta, \varepsilon)$ with respect to
$(\beta, \varepsilon)$: if $0 \le \beta_1 \le \beta_2$ and $0 < \varepsilon_1 \le \varepsilon_2$,
then $T_0(\beta_2, \varepsilon_2) \le T_0(\beta_1, \varepsilon_1)$. -/
theorem quadCutoffTime_anti {β₁ β₂ ε₁ ε₂ : ℝ} (hβ₁ : 0 ≤ β₁) (hβ : β₁ ≤ β₂) (hε₁ : 0 < ε₁)
    (hε : ε₁ ≤ ε₂) : quadCutoffTime β₂ ε₂ ≤ quadCutoffTime β₁ ε₁ := by
  have hβ₂ : 0 ≤ β₂ := le_trans hβ₁ hβ
  have hε₂ : 0 < ε₂ := lt_of_lt_of_le hε₁ hε
  let T := quadCutoffTime β₂ ε₂
  have hT : 1 ≤ T := one_le_quadCutoffTime β₂ ε₂
  have hJ₂_nonneg : ∀ t ≤ T, 0 ≤ quadFreeSol β₂ ε₂ T t :=
    (quadFreeSol_nonneg_iff_le_cutoff hβ₂ hε₂ hT).mpr le_rfl
  have hcp := (discrete_comparison_principle_nat hβ₁ (t₀ := 0) (t₁ := T) (by omega)
    (v := quadFreeSol β₁ ε₁ T) (w := quadFreeSol β₂ ε₂ T)
    (fun t ht0 ht1 ↦ by
      have hp1 := quadFreeSol_laplacian (ε := ε₁) hβ₁ ht0 ht1
      have hp2 := quadFreeSol_laplacian (ε := ε₂) hβ₂ ht0 ht1
      linarith [mul_nonneg (sub_nonneg.mpr hβ) (hJ₂_nonneg t ht1.le)])
    (by rw [quadFreeSol_zero hβ₂ hT, quadFreeSol_zero hβ₁ hT])
    (by rw [quadFreeSol_self hβ₂ hT, quadFreeSol_self hβ₁ hT])).1
  exact (quadFreeSol_nonneg_iff_le_cutoff hβ₁ hε₁ hT).mp fun t ht ↦
    le_trans (hJ₂_nonneg t ht) (hcp t (Finset.mem_Icc.mpr ⟨Nat.zero_le t, ht⟩))

/-- Auxiliary function $f_\beta(x) = \frac{r^{x+1} - r^{-(x+1)} - r^x + r^{-x}}{r - r^{-1}}$
governing the cutoff equation $J_{T+1}(T) = 0$ for $\beta > 0$. -/
noncomputable def quadCutoffAux (β x : ℝ) : ℝ :=
  let r := quadCharRoot β
  (r ^ (x + 1) - r ^ (-(x + 1)) - r ^ x + r ^ (-x)) / (r - r⁻¹)

lemma quadCutoffAux_def (β x : ℝ) :
    quadCutoffAux β x =
      let r := quadCharRoot β
      (r ^ (x + 1) - r ^ (-(x + 1)) - r ^ x + r ^ (-x)) / (r - r⁻¹) := rfl

private lemma quadCutoffAux_eq_simplified {β : ℝ} (hβ : 0 < β) (x : ℝ) :
    quadCutoffAux β x =
      ((quadCharRoot β) ^ x + (quadCharRoot β) ^ (-(x + 1))) / (1 + (quadCharRoot β)⁻¹) := by
  set r := quadCharRoot β
  have hr1 : 1 < r := quadCharRoot_gt_one hβ
  have hr_pos : 0 < r := lt_trans zero_lt_one hr1
  have h1 : r ^ (x + 1) = r ^ x * r := by rw [Real.rpow_add hr_pos, Real.rpow_one]
  have h2 : r ^ (-x) = r ^ (-(x + 1)) * r := by
    rw [show -x = -(x + 1) + 1 by ring, Real.rpow_add hr_pos, Real.rpow_one]
  have hden : r - r⁻¹ = (r - 1) * (1 + r⁻¹) := by field_simp [hr_pos.ne']; ring
  have hnum : r ^ (x + 1) - r ^ (-(x + 1)) - r ^ x + r ^ (-x) =
      (r - 1) * (r ^ x + r ^ (-(x + 1))) := by rw [h1, h2]; ring
  rw [quadCutoffAux_def]; dsimp only
  rw [hnum, hden, mul_div_mul_left _ _ (sub_ne_zero.mpr hr1.ne')]

/-- At $x = 0$, $f_\beta(0) = 1$ for every $\beta > 0$. -/
@[simp, grind =]
theorem quadCutoffAux_zero {β : ℝ} (hβ : 0 < β) : quadCutoffAux β 0 = 1 := by
  rw [quadCutoffAux_eq_simplified hβ 0]
  have hr_pos : 0 < quadCharRoot β := quadCharRoot_pos hβ.le
  simp only [Real.rpow_zero, zero_add, Real.rpow_neg_one]
  exact div_self (by positivity)

/-- For $\beta > 0$, $f_\beta$ is strictly increasing on $[0, \infty)$. -/
theorem strictMonoOn_quadCutoffAux {β : ℝ} (hβ : 0 < β) :
    StrictMonoOn (quadCutoffAux β) (Set.Ici 0) := by
  intro x hx y hy hxy
  rw [quadCutoffAux_eq_simplified hβ x, quadCutoffAux_eq_simplified hβ y]
  set r := quadCharRoot β
  have hr1 : 1 < r := quadCharRoot_gt_one hβ
  have hr_pos : 0 < r := lt_trans zero_lt_one hr1
  refine div_lt_div_of_pos_right ?_ (by positivity)
  let A : ℝ := r ^ x
  let B : ℝ := r ^ y
  have hA1 : 1 ≤ A := Real.one_le_rpow hr1.le hx
  have hAB : A < B := (Real.rpow_lt_rpow_left_iff hr1).mpr hxy
  have hA_pos : 0 < A := lt_of_lt_of_le zero_lt_one hA1
  have hB_pos : 0 < B := lt_trans hA_pos hAB
  change A + r ^ (-(x + 1)) < B + r ^ (-(y + 1))
  rw [show r ^ (-(x + 1)) = (r * A)⁻¹ by
      rw [Real.rpow_neg hr_pos.le, Real.rpow_add hr_pos, Real.rpow_one, mul_comm],
    show r ^ (-(y + 1)) = (r * B)⁻¹ by
      rw [Real.rpow_neg hr_pos.le, Real.rpow_add hr_pos, Real.rpow_one, mul_comm]]
  have hprod_gt1 : 1 < r * A * B :=
    one_lt_mul_of_lt_of_le (one_lt_mul_of_lt_of_le hr1 hA1) (le_trans hA1 hAB.le)
  have hdiff_eq : (B + (r * B)⁻¹) - (A + (r * A)⁻¹) = (B - A) * (1 - (r * A * B)⁻¹) := by
    field_simp [hr_pos.ne', hA_pos.ne', hB_pos.ne']; ring
  linarith [mul_pos (sub_pos.mpr hAB) (sub_pos.mpr (inv_lt_one_of_one_lt₀ hprod_gt1))]

/-- For $\beta > 0$, $\lim_{x \to \infty} f_\beta(x) = +\infty$. -/
theorem tendsto_quadCutoffAux_atTop {β : ℝ} (hβ : 0 < β) :
    Filter.Tendsto (quadCutoffAux β) Filter.atTop Filter.atTop := by
  set r := quadCharRoot β
  have hr1 : 1 < r := quadCharRoot_gt_one hβ
  have hr_pos : 0 < r := lt_trans zero_lt_one hr1
  have hden_pos : 0 < 1 + r⁻¹ := by positivity
  refine Filter.tendsto_atTop_mono (fun x ↦ ?_)
    ((tendsto_rpow_atTop_of_base_gt_one r hr1).atTop_div_const hden_pos)
  rw [quadCutoffAux_eq_simplified hβ x]
  exact div_le_div_of_nonneg_right (by linarith [Real.rpow_pos_of_pos hr_pos (-(x + 1))])
    hden_pos.le

/-- Representation of $J_{T+1}(T)$ in terms of $f_\beta(T)$ for $\beta > 0$ and
$\varepsilon \ne 0$. -/
theorem quadFreeSol_succ_eq_quadCutoffAux {β ε : ℝ} (hβ : 0 < β) (hε : ε ≠ 0) (T : ℕ) :
    quadFreeSol β ε (T + 1) T =
      (ε / β) * ((quadCharRoot β - (quadCharRoot β)⁻¹) /
        (quadCharRoot β ^ (T + 1) - (quadCharRoot β)⁻¹ ^ (T + 1))) *
        (1 + β / ε - quadCutoffAux β (T : ℝ)) := by
  rw [quadFreeSol_def, ite_eq_left_iff.mpr fun h ↦ absurd hβ h, quadCutoffAux_def]
  dsimp only
  set r := quadCharRoot β
  have hr_pos : 0 < r := quadCharRoot_pos hβ.le
  have hrpow1 : r ^ ((T : ℝ) + 1) = r ^ (T + 1) := by
    rw [← Nat.cast_one, ← Nat.cast_add, Real.rpow_natCast]
  have hrpow2 : r ^ (-((T : ℝ) + 1)) = r⁻¹ ^ (T + 1) := by
    rw [Real.rpow_neg hr_pos.le, hrpow1, inv_pow]
  have hrpow3 : r ^ (T : ℝ) = r ^ T := Real.rpow_natCast r T
  have hrpow4 : r ^ (-(T : ℝ)) = r⁻¹ ^ T := by rw [Real.rpow_neg hr_pos.le, hrpow3, inv_pow]
  rw [Nat.add_sub_cancel_left, pow_one, pow_one, hrpow1, hrpow2, hrpow3, hrpow4]
  set S : ℝ := r - r⁻¹
  set D : ℝ := r ^ (T + 1) - r⁻¹ ^ (T + 1)
  set U : ℝ := r ^ T - r⁻¹ ^ T
  have hS : S ≠ 0 :=
    (show 0 < S by simpa [S, r] using quadCharRoot_pow_sub_inv_pos hβ (le_rfl : 1 ≤ 1)).ne'
  have hD : D ≠ 0 := (quadCharRoot_pow_sub_inv_pos hβ (by omega : 1 ≤ T + 1)).ne'
  have hnum : r ^ (T + 1) - r⁻¹ ^ (T + 1) - r ^ T + r⁻¹ ^ T = D - U := by dsimp [D, U]; ring
  rw [hnum]
  field_simp [hβ.ne', hε, hS, hD]
  ring

/-- Explicit floor representation of the cutoff time for $\beta > 0$ and $\varepsilon > 0$:
there exists $x > 0$ with $f_\beta(x) = 1 + \beta / \varepsilon$ such that
$T_0(\beta, \varepsilon) = \lfloor x \rfloor + 1$. -/
theorem quadCutoffTime_eq_floor_add_one {β ε : ℝ} (hβ : 0 < β) (hε : 0 < ε) :
    ∃ x : ℝ, 0 < x ∧ quadCutoffAux β x = 1 + β / ε ∧ quadCutoffTime β ε = Nat.floor x + 1 := by
  let y : ℝ := 1 + β / ε
  have hy_gt1 : 1 < y := by dsimp only [y]; linarith [div_pos hβ hε]
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp
    ((Filter.tendsto_atTop.mp (tendsto_quadCutoffAux_atTop hβ)) y)
  let B : ℝ := max M 0
  have hcont : Continuous (quadCutoffAux β) := by
    rw [funext (quadCutoffAux_eq_simplified hβ)]
    have hr_ne : quadCharRoot β ≠ 0 := (quadCharRoot_pos hβ.le).ne'
    exact ((Real.continuous_const_rpow hr_ne).add
      ((Real.continuous_const_rpow hr_ne).comp
        (continuous_id.add continuous_const).neg)).div_const _
  obtain ⟨x, hx_mem, hfx⟩ := intermediate_value_Icc (le_max_right M 0) hcont.continuousOn
    ⟨by rw [quadCutoffAux_zero hβ]; exact hy_gt1.le, hM B (le_max_left M 0)⟩
  have hfx' : quadCutoffAux β x = 1 + β / ε := hfx
  have hx0 : 0 ≤ x := hx_mem.1
  have hx_pos : 0 < x := lt_of_le_of_ne hx0 fun heq ↦ by
    rw [← heq, quadCutoffAux_zero hβ] at hfx; linarith
  refine ⟨x, hx_pos, hfx', ?_⟩
  let N : ℕ := Nat.floor x
  have hmono := strictMonoOn_quadCutoffAux hβ
  have hpos_factor : ∀ T : ℕ, 0 < (ε / β) * ((quadCharRoot β - (quadCharRoot β)⁻¹) /
      (quadCharRoot β ^ (T + 1) - (quadCharRoot β)⁻¹ ^ (T + 1))) := fun T ↦ by
    have h1 : 0 < ε / β := div_pos hε hβ
    have h2 : 0 < quadCharRoot β - (quadCharRoot β)⁻¹ := by
      simpa using quadCharRoot_pow_sub_inv_pos hβ (le_rfl : 1 ≤ 1)
    have h3 : 0 < quadCharRoot β ^ (T + 1) - (quadCharRoot β)⁻¹ ^ (T + 1) :=
      quadCharRoot_pow_sub_inv_pos hβ (by omega : 1 ≤ T + 1)
    positivity
  have hneg_N1 : quadFreeSol β ε (N + 1 + 1) (N + 1) < 0 := by
    rw [quadFreeSol_succ_eq_quadCutoffAux hβ hε.ne' (N + 1), ← hfx']
    have hx_lt : x < ((N + 1 : ℕ) : ℝ) := by push_cast; exact Nat.lt_floor_add_one x
    have hf_lt := hmono hx0 (Nat.cast_nonneg _) hx_lt
    exact mul_neg_of_pos_of_neg (hpos_factor (N + 1)) (by linarith)
  have hcutoff_le : quadCutoffTime β ε ≤ N + 1 := by
    by_contra hgt; push Not at hgt
    linarith [quadFreeSol_succ_nonneg_of_lt_cutoff hβ.le hε (by omega : 1 ≤ N + 1) hgt]
  have hnot_lt : ¬ quadCutoffTime β ε < N + 1 := fun hlt ↦ by
    let T₀ := quadCutoffTime β ε
    have hT₀_le_x : (T₀ : ℝ) ≤ x :=
      le_trans (Nat.cast_le.mpr (by omega : T₀ ≤ N)) (Nat.floor_le hx0)
    have hf_le := hmono.monotoneOn (Nat.cast_nonneg T₀) hx0 hT₀_le_x
    have hnonneg : 0 ≤ quadFreeSol β ε (T₀ + 1) T₀ := by
      rw [quadFreeSol_succ_eq_quadCutoffAux hβ hε.ne' T₀, ← hfx']
      exact mul_nonneg (hpos_factor T₀).le (by linarith)
    linarith [quadFreeSol_succ_cutoff_neg hβ.le hε]
  omega

end Papers.arxiv_2503_21039
