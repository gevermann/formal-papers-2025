module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitriy Bilyk, Johann S. Brauchart, "On the
   lower bounds for the spherical cap discrepancy", arXiv:2502.15984,
   https://arxiv.org/abs/2502.15984. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_15984.ExplicitConstants

import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Order.IntermediateValue

/-!
# Power-Distance Generalizations, Zonal Kernels, Antipodal Limits, and Concrete Witnesses

Formalizes Section 5.4 and Section 6 of Dmitriy Bilyk
and Johann S. Brauchart, *On the lower bounds for the spherical cap discrepancy*
(`arXiv:2502.15984`), together with concrete joint non-vacuity witnesses:
1. **Wagner's power-distance lower bound**: both the eventual and
   all-$N \ge 2$ lower bounds
   $S_\alpha(\mathbf{x}_1, \dots, \mathbf{x}_N) \ge \beta_{\alpha,d} N^{-1 - \alpha/d}$
   for $0 < \alpha < 2$.
2. **General zonal analytic kernels** (**Proposition 8**, and the even-index
   generalization on line 1495): if $K(t) = \sum_{m=0}^\infty a_m t^m$ has $a_m > 0$ for $m \ge 1$
   and $a_m \asymp m^{-(1 + \alpha/2)}$ for some $\alpha > 0$, then the series converges absolutely
   on $[-1, 1]$ and $\frac{1}{N^2} \sum_{j,k} K(\langle \mathbf{x}_j, \mathbf{x}_k \rangle) -
   \iint K(\langle \mathbf{u}, \mathbf{v} \rangle) \, d\sigma_d \, d\sigma_d \ge \gamma_{K,d}
   N^{-1 - \alpha/d}$ for all sufficiently large $N$; instantiated explicitly on the hypergeometric
   kernel $K(t) = \frac{1}{1 + \sqrt{1 - t}} = \frac{1}{2} \sum_{m=0}^\infty \frac{(1/2)_m}{(2)_m}
   t^m$ ($\alpha = 1$).
3. **Section 5.4 remarks**: coarse tail bound $\mathcal{O}(M^{-1/2})$ and exact `liminf`/`limsup`
   relations $\liminf_{m \to \infty} S(m) = \frac{1}{N} - \frac{2K}{N^2}$ and
   $\limsup_{m \to \infty} S(m) = \frac{1}{N} + \frac{2K}{N^2}$ for pairwise distinct $N$-point
   configurations with $K$ antipodal pairs.
4. **Concrete non-vacuity witnesses**: explicit point configurations (`antipodalPairS2`,
   `orthoTripleS2`) and the great-circle curve (`equatorCurveS2`) on $\mathbb{S}^2$ jointly
   inhabiting the hypotheses and strictly positive lower bounds of every main theorem.

## Main declarations

* `Papers.arxiv_2502_15984.wagner_powerDistDiscrepancy_eventually`,
  `Papers.arxiv_2502_15984.wagner_powerDistDiscrepancy_lower_bound`.
* `Papers.arxiv_2502_15984.summable_zonalKernel_Icc`,
  `Papers.arxiv_2502_15984.zonalKernel_discrepancy_lower_bound_of_even`,
  `Papers.arxiv_2502_15984.zonalKernel_discrepancy_lower_bound`.
* `Papers.arxiv_2502_15984.hypergeomKernelCoeff`,
  `Papers.arxiv_2502_15984.hasSum_hypergeomKernel_Icc`,
  `Papers.arxiv_2502_15984.tendsto_hypergeomKernelCoeff_asymp`,
  `Papers.arxiv_2502_15984.hypergeomKernel_discrepancy_lower_bound`.
* `Papers.arxiv_2502_15984.zonalDiscrepancyTerm`,
  `Papers.arxiv_2502_15984.tsum_binomCoeff_mul_zonalDiscrepancyTerm_le`,
  `Papers.arxiv_2502_15984.liminf_zonalDiscrepancyTerm_antipodal`,
  `Papers.arxiv_2502_15984.limsup_zonalDiscrepancyTerm_antipodal`.
* `Papers.arxiv_2502_15984.witness_antipodalPair_S2`,
  `Papers.arxiv_2502_15984.witness_orthoTriple_S2`,
  `Papers.arxiv_2502_15984.witness_equatorCurve_S2`.

## Source correspondence

* `Lower_bound_spherical_discrepancy_d_sphere_03.tex` (`arXiv:2502.15984`):
  Section 5.4 (lines 1209–1229) and Section 6 (`\label{sec:powers.and.generalizations}`,
  lines 1483–1496).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2502_15984

open MeasureTheory Metric Set Filter Asymptotics
open scoped ENNReal NNReal Nat RealInnerProductSpace Topology

/-! ### Section 1: Wagner's power-distance lower bound (`eq:wagner`) -/

/-- **Wagner's power-distance lower bound** (eventual form, line 1358): for
every $d \ge 2$ and $0 < \alpha < 2$, there exists $\beta_{\alpha,d} > 0$ such that for all
sufficiently large $N$ and all $\mathbf{x}_1, \dots, \mathbf{x}_N \in \mathbb{S}^d$,
$$S_\alpha(\mathbf{x}_1, \dots, \mathbf{x}_N) \ge
  \beta_{\alpha, d} \, N^{-1 - \frac{\alpha}{d}}.$$ -/
theorem wagner_powerDistDiscrepancy_eventually {d : ℕ} (hd : 2 ≤ d) {α : ℝ}
    (hα0 : 0 < α) (hα2 : α < 2) :
    ∃ β > 0, ∀ᶠ N : ℕ in atTop, ∀ x : Fin N → SpherePt d,
      β * (N : ℝ) ^ (-(1 : ℝ) - α / (d : ℝ)) ≤ powerDistDiscrepancy α x := by
  have hc := powerAsympConst_pos hα0 hα2 (by omega : 1 ≤ d)
  refine ⟨powerAsympConst α d / 2, half_pos hc, ?_⟩
  have hev := eventually_powerDistDiscrepancy_ge_asymp hd hα0 hα2 (half_pos hc)
  filter_upwards [hev] with N hN x
  have hhalf : powerAsympConst α d - powerAsympConst α d / 2 = powerAsympConst α d / 2 := by ring
  simpa [hhalf] using hN x

private lemma powerDistDiscrepancy_single_even_lb {d N : ℕ} (hd : 2 ≤ d) (hN : 1 ≤ N)
    {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2) :
    ∃ b > 0, ∀ x : Fin N → SpherePt d, b ≤ powerDistDiscrepancy α x := by
  let _ := fun x : Fin N → SpherePt d ↦ isProbabilityMeasure_empiricalSphereMeasure hN x
  have hd_pos : 0 < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hN_pos : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
  let β_d : ℝ := Real.Gamma (((d : ℝ) + 1) / 2) / Real.Gamma (1 / 2)
  have hβ_pos : 0 < β_d := div_pos (Real.Gamma_pos_of_pos (by positivity))
    (Real.Gamma_pos_of_pos (by norm_num))
  let r₀ : ℕ := max 1 ⌈(2 * β_d * (N : ℝ)) ^ (2 / (d : ℝ))⌉₊
  have hr₀1 : 1 ≤ r₀ := le_max_left _ _
  let b : ℝ := (2 : ℝ) ^ (α / 2) * binomCoeff α (2 * r₀) * (1 / (2 * (N : ℝ)))
  have hb_pos : 0 < b := mul_pos
    (mul_pos (Real.rpow_pos_of_pos two_pos _) (binomCoeff_pos hα0 hα2 (by omega)))
    (by positivity)
  refine ⟨b, hb_pos, fun x ↦ ?_⟩
  let _ : IsProbabilityMeasure (empiricalSphereMeasure x) :=
    isProbabilityMeasure_empiricalSphereMeasure hN x
  rw [powerDistDiscrepancy_eq_tsum hN hα0 hα2 x]
  let f : ℕ → ℝ := fun k ↦
    binomCoeff α (k + 1) *
      ((1 / (N : ℝ) ^ 2) *
          (∑ j : Fin N, ∑ l : Fin N,
            ⟪(x j : EuclideanSpace ℝ (Fin (d + 1))),
              (x l : EuclideanSpace ℝ (Fin (d + 1)))⟫ ^ (k + 1)) -
        ∫ u : SpherePt d, ∫ v : SpherePt d,
          ⟪(u : EuclideanSpace ℝ (Fin (d + 1))),
            (v : EuclideanSpace ℝ (Fin (d + 1)))⟫ ^ (k + 1)
          ∂uniformSphere d ∂uniformSphere d)
  have hf_sum : Summable f := by
    refine (summable_binomCoeff_mul_zonalMoment_diff (by omega : 1 ≤ d) hα0 hα2
      (empiricalSphereMeasure x)).congr fun k ↦ ?_
    dsimp only [f]
    rw [zonalMomentEnergy_empiricalSphereMeasure, zonalMomentEnergy_def]
  have hf_nn : ∀ k : ℕ, 0 ≤ f k := fun k ↦
    mul_nonneg (binomCoeff_pos hα0 hα2 (by omega)).le
      (empirical_inner_pow_sub_integral_nonneg hd hN x (k + 1))
  have hle_single := hf_sum.le_tsum (2 * r₀ - 1) fun j _ ↦ hf_nn j
  dsimp only [f] at hle_single
  rw [show 2 * r₀ - 1 + 1 = 2 * r₀ by omega,
    double_integral_inner_pow_even (by omega : 1 ≤ d) r₀] at hle_single
  have hemp_ge : 1 / (N : ℝ) ≤
      (1 / (N : ℝ) ^ 2) *
        ∑ j : Fin N, ∑ l : Fin N,
          ⟪(x j : EuclideanSpace ℝ (Fin (d + 1))),
            (x l : EuclideanSpace ℝ (Fin (d + 1)))⟫ ^ (2 * r₀) := by
    have hsum_ge : (N : ℝ) ≤
        ∑ j : Fin N, ∑ l : Fin N,
          ⟪(x j : EuclideanSpace ℝ (Fin (d + 1))),
            (x l : EuclideanSpace ℝ (Fin (d + 1)))⟫ ^ (2 * r₀) := by
      calc (N : ℝ) = ∑ _j : Fin N, (1 : ℝ) := by simp
        _ ≤ _ := Finset.sum_le_sum fun j _ ↦ by
            calc (1 : ℝ)
                = ⟪(x j : EuclideanSpace ℝ (Fin (d + 1))),
                    (x j : EuclideanSpace ℝ (Fin (d + 1)))⟫ ^ (2 * r₀) := by
                  rw [inner_self_spherePt, one_pow]
              _ ≤ ∑ l : Fin N,
                    ⟪(x j : EuclideanSpace ℝ (Fin (d + 1))),
                      (x l : EuclideanSpace ℝ (Fin (d + 1)))⟫ ^ (2 * r₀) :=
                  Finset.single_le_sum
                    (f := fun l : Fin N ↦
                      ⟪(x j : EuclideanSpace ℝ (Fin (d + 1))),
                        (x l : EuclideanSpace ℝ (Fin (d + 1)))⟫ ^ (2 * r₀))
                    (fun l _ ↦ by
                      rw [pow_mul]; exact pow_nonneg (sq_nonneg _) _) (Finset.mem_univ j)
    calc 1 / (N : ℝ) = (1 / (N : ℝ) ^ 2) * (N : ℝ) := by field_simp [hN_pos.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_left hsum_ge (by positivity)
  have hp_le : pochhammer (1 / 2) r₀ / pochhammer (((d : ℝ) + 1) / 2) r₀ ≤
      1 / (2 * (N : ℝ)) := by
    have hr₀_ge : (2 * β_d * (N : ℝ)) ^ (2 / (d : ℝ)) ≤ (r₀ : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 1 _)
    have hrd_ge : 2 * β_d * (N : ℝ) ≤ (r₀ : ℝ) ^ ((d : ℝ) / 2) := by
      have hp := Real.rpow_le_rpow (by positivity) hr₀_ge (by positivity : 0 ≤ (d : ℝ) / 2)
      rwa [← Real.rpow_mul (by positivity),
        show (2 / (d : ℝ)) * ((d : ℝ) / 2) = 1 by field_simp [hd_pos.ne'],
        Real.rpow_one] at hp
    calc pochhammer (1 / 2) r₀ / pochhammer (((d : ℝ) + 1) / 2) r₀
        ≤ β_d * (1 / (r₀ : ℝ) ^ ((d : ℝ) / 2)) :=
          (pochhammer_half_div_lt (by omega : 1 ≤ d) hr₀1).le
      _ ≤ β_d * (1 / (2 * β_d * (N : ℝ))) :=
          mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le (by positivity) hrd_ge) hβ_pos.le
      _ = 1 / (2 * (N : ℝ)) := by field_simp [hβ_pos.ne', hN_pos.ne']
  have hhalf : 1 / (N : ℝ) - 1 / (2 * (N : ℝ)) = 1 / (2 * (N : ℝ)) := by
    field_simp [hN_pos.ne']; ring
  have hterm_ge : binomCoeff α (2 * r₀) * (1 / (2 * (N : ℝ))) ≤
      ∑' k : ℕ, f k :=
    (mul_le_mul_of_nonneg_left (by linarith)
      (binomCoeff_pos hα0 hα2 (by omega)).le).trans hle_single
  dsimp only [b]
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left hterm_ge (Real.rpow_pos_of_pos two_pos _).le

/-- **Wagner's power-distance lower bound** (uniform form for all $N \ge 2$):
for every $d \ge 2$ and $0 < \alpha < 2$, there exists $\beta_{\alpha, d} > 0$ such that for all
$N \ge 2$ and all $\mathbf{x}_1, \dots, \mathbf{x}_N \in \mathbb{S}^d$,
$$S_\alpha(\mathbf{x}_1, \dots, \mathbf{x}_N)
  \ge \beta_{\alpha, d} \, N^{-1 - \frac{\alpha}{d}}.$$ -/
theorem wagner_powerDistDiscrepancy_lower_bound {d : ℕ} (hd : 2 ≤ d) {α : ℝ}
    (hα0 : 0 < α) (hα2 : α < 2) :
    ∃ β > 0, ∀ {N : ℕ}, 2 ≤ N → ∀ x : Fin N → SpherePt d,
      β * (N : ℝ) ^ (-(1 : ℝ) - α / (d : ℝ)) ≤ powerDistDiscrepancy α x := by
  obtain ⟨β₀, hβ₀_pos, hev⟩ := wagner_powerDistDiscrepancy_eventually hd hα0 hα2
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hev
  have hfin : ∀ M : ℕ, ∃ β > 0, ∀ {N : ℕ}, 2 ≤ N → N < M + 2 →
      ∀ x : Fin N → SpherePt d,
        β * (N : ℝ) ^ (-(1 : ℝ) - α / (d : ℝ)) ≤ powerDistDiscrepancy α x := by
    intro M
    induction M with
    | zero =>
      refine ⟨1, zero_lt_one, ?_⟩
      intro N h2 hlt; omega
    | succ M ih =>
      obtain ⟨β₁, hβ₁_pos, hβ₁⟩ := ih
      obtain ⟨b, hb_pos, hb⟩ := powerDistDiscrepancy_single_even_lb (d := d) (N := M + 2) hd
        (by omega) hα0 hα2
      let b_scaled : ℝ := b / ((M + 2 : ℕ) : ℝ) ^ (-(1 : ℝ) - α / (d : ℝ))
      have hb_scaled_pos : 0 < b_scaled := div_pos hb_pos
        (Real.rpow_pos_of_pos (by positivity) _)
      refine ⟨min β₁ b_scaled, lt_min hβ₁_pos hb_scaled_pos, ?_⟩
      intro N h2 hlt x
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ hlt) with hlt' | rfl
      · exact (mul_le_mul_of_nonneg_right (min_le_left _ _)
          (Real.rpow_nonneg (Nat.cast_nonneg N) _)).trans (hβ₁ h2 hlt' x)
      · calc min β₁ b_scaled * ((M + 2 : ℕ) : ℝ) ^ (-(1 : ℝ) - α / (d : ℝ))
            ≤ b_scaled * ((M + 2 : ℕ) : ℝ) ^ (-(1 : ℝ) - α / (d : ℝ)) :=
              mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
          _ = b := div_mul_cancel₀ b (Real.rpow_pos_of_pos (by positivity) _).ne'
          _ ≤ powerDistDiscrepancy α x := hb x
  obtain ⟨β_init, hβ_init_pos, hβ_init⟩ := hfin N₀
  refine ⟨min β₀ β_init, lt_min hβ₀_pos hβ_init_pos, ?_⟩
  intro N hN x
  by_cases hge : N₀ ≤ N
  · exact (mul_le_mul_of_nonneg_right (min_le_left _ _)
      (Real.rpow_nonneg (Nat.cast_nonneg N) _)).trans (hN₀ N hge x)
  · exact (mul_le_mul_of_nonneg_right (min_le_right _ _)
      (Real.rpow_nonneg (Nat.cast_nonneg N) _)).trans (hβ_init hN (by omega) x)

/-! ### Section 2: Proposition 8 (general zonal analytic kernels) and hypergeometric example -/

/-- Absolute convergence on $[-1, 1]$ of $K(t) = \sum_{m=0}^\infty a_m t^m$ whenever
$|a_m|\,m^{1 + \alpha/2}$ is eventually bounded above for some $\alpha > 0$
(parenthetical claim in Proposition 8, line 1473). -/
theorem summable_zonalKernel_Icc {α : ℝ} (hα : 0 < α) {a : ℕ → ℝ}
    (ha_ub : ∃ c₂ > 0, ∀ᶠ m : ℕ in atTop, |a m| * (m : ℝ) ^ (1 + α / 2) ≤ c₂)
    {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) :
    Summable (fun m : ℕ ↦ |a m * t ^ m|) := by
  obtain ⟨c₂, hc₂_pos, hev⟩ := ha_ub
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp hev
  let K₀ : ℕ := max 1 M₀
  rw [← summable_nat_add_iff K₀]
  have hp_sum : Summable (fun n : ℕ ↦ c₂ * ((n + K₀ : ℕ) : ℝ) ^ (-(1 + α / 2))) :=
    ((Real.summable_nat_rpow.mpr (by linarith : -(1 + α / 2) < -1)).comp_injective
      (add_left_injective K₀)).mul_left c₂
  refine Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun n ↦ ?_) hp_sum
  have hpos : 0 < ((n + K₀ : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hub := hM₀ (n + K₀) (by omega)
  have ht1 : |t| ≤ 1 := abs_le.mpr ht
  rw [abs_mul, abs_pow]
  calc |a (n + K₀)| * |t| ^ (n + K₀)
      ≤ |a (n + K₀)| * 1 := mul_le_mul_of_nonneg_left
        (pow_le_one₀ (abs_nonneg t) ht1) (abs_nonneg _)
    _ = (|a (n + K₀)| * ((n + K₀ : ℕ) : ℝ) ^ (1 + α / 2)) *
          ((n + K₀ : ℕ) : ℝ) ^ (-(1 + α / 2)) := by
        rw [mul_one, mul_assoc, ← Real.rpow_add hpos, add_neg_cancel, Real.rpow_zero, mul_one]
    _ ≤ c₂ * ((n + K₀ : ℕ) : ℝ) ^ (-(1 + α / 2)) :=
        mul_le_mul_of_nonneg_right hub (Real.rpow_pos_of_pos hpos _).le

/-- **Even-index generalization of Proposition 8** (Section 6, line 1495): if $K(t) =
\sum_{m=0}^\infty a_m t^m$ satisfies $\sum_{m=0}^\infty |a_m| < \infty$, $a_m \ge 0$ for all
$m \ge 1$, and $a_{2r} \cdot (2r)^{1 + \alpha/2} \ge c_1 > 0$ eventually as $r \to \infty$ for some
$\alpha > 0$, then for $d \ge 2$ there exists $\gamma_{K,d} > 0$ such that for all sufficiently
large $N$ and all $\mathbf{x}_1, \dots, \mathbf{x}_N \in \mathbb{S}^d$,
$$\frac{1}{N^2} \sum_{j,k=1}^N K(\langle \mathbf{x}_j, \mathbf{x}_k \rangle)
  - \iint_{\mathbb{S}^d \times \mathbb{S}^d} K(\langle \mathbf{u}, \mathbf{v} \rangle)
    \, d\sigma_d \, d\sigma_d
  \ge \gamma_{K,d} \, N^{-1 - \frac{\alpha}{d}}.$$ -/
theorem zonalKernel_discrepancy_lower_bound_of_even {d : ℕ} (hd : 2 ≤ d) {α : ℝ} (hα : 0 < α)
    {a : ℕ → ℝ} (hsum_abs : Summable (fun m : ℕ ↦ |a m|))
    (ha_nn : ∀ m : ℕ, 1 ≤ m → 0 ≤ a m)
    (ha_even_lb : ∃ c₁ > 0, ∀ᶠ r : ℕ in atTop,
      c₁ ≤ a (2 * r) * ((2 * r : ℕ) : ℝ) ^ (1 + α / 2)) :
    let K : ℝ → ℝ := fun t ↦ ∑' m : ℕ, a m * t ^ m
    ∃ γ > 0, ∀ᶠ N : ℕ in atTop, ∀ x : Fin N → SpherePt d,
      γ * (N : ℝ) ^ (-(1 : ℝ) - α / (d : ℝ)) ≤
        (1 / (N : ℝ) ^ 2) *
            (∑ j : Fin N, ∑ k : Fin N,
              K ⟪(x j : EuclideanSpace ℝ (Fin (d + 1))),
                (x k : EuclideanSpace ℝ (Fin (d + 1)))⟫) -
          ∫ u : SpherePt d, ∫ v : SpherePt d,
            K ⟪(u : EuclideanSpace ℝ (Fin (d + 1))),
              (v : EuclideanSpace ℝ (Fin (d + 1)))⟫
            ∂uniformSphere d ∂uniformSphere d := by
  intro K
  have hd_pos : 0 < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  obtain ⟨c₁, hc₁_pos, hev_r⟩ := ha_even_lb
  obtain ⟨R₀, hR₀⟩ := eventually_atTop.mp hev_r
  have hK_cont : ContinuousOn K (Icc (-1 : ℝ) 1) := by
    have hu : ∀ m : ℕ, ContinuousOn (fun t : ℝ ↦ a m * t ^ m) (Icc (-1 : ℝ) 1) :=
      fun m ↦ Continuous.continuousOn (by fun_prop)
    refine continuousOn_tsum hu hsum_abs fun m t ht ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_pow]
    exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (abs_nonneg _) (abs_le.mpr ht))
  have hK_int : ∀ μ : Measure (SpherePt d), [IsProbabilityMeasure μ] →
      Integrable (fun p : SpherePt d × SpherePt d ↦
        K ⟪(p.1 : EuclideanSpace ℝ (Fin (d + 1))),
          (p.2 : EuclideanSpace ℝ (Fin (d + 1)))⟫) (μ.prod μ) ∧
      (∫ u : SpherePt d, ∫ v : SpherePt d,
          K ⟪(u : EuclideanSpace ℝ (Fin (d + 1))),
            (v : EuclideanSpace ℝ (Fin (d + 1)))⟫ ∂μ ∂μ) =
        a 0 + ∑' k : ℕ, a (k + 1) * zonalMomentEnergy (k + 1) μ := by
    intro μ _
    have : IsProbabilityMeasure (μ.prod μ) := inferInstance
    let g : ℕ → SpherePt d × SpherePt d → ℝ := fun m p ↦
      a m * ⟪(p.1 : EuclideanSpace ℝ (Fin (d + 1))),
        (p.2 : EuclideanSpace ℝ (Fin (d + 1)))⟫ ^ m
    have hg_meas : ∀ m : ℕ, AEStronglyMeasurable (g m) (μ.prod μ) := fun m ↦
      (Continuous.aestronglyMeasurable (by dsimp only [g]; fun_prop))
    have hg_norm : ∑' m : ℕ, ∫⁻ p : SpherePt d × SpherePt d, ‖g m p‖ₑ ∂(μ.prod μ) ≠ ⊤ := by
      have hle : ∀ m : ℕ, ∫⁻ p : SpherePt d × SpherePt d, ‖g m p‖ₑ ∂(μ.prod μ) ≤
          ENNReal.ofReal |a m| := by
        intro m
        calc ∫⁻ p, ‖g m p‖ₑ ∂(μ.prod μ)
            ≤ ∫⁻ _p, ENNReal.ofReal |a m| ∂(μ.prod μ) := by
              refine lintegral_mono fun p ↦ ?_
              rw [Real.eNorm_eq_ofReal_abs]
              refine ENNReal.ofReal_le_ofReal ?_
              dsimp only [g]
              rw [abs_mul, abs_pow]
              exact mul_le_of_le_one_right (abs_nonneg _)
                (pow_le_one₀ (abs_nonneg _) (abs_le.mpr (inner_mem_Icc_of_spherePt p.1 p.2)))
          _ = ENNReal.ofReal |a m| := by rw [lintegral_const, measure_univ, mul_one]
      have hfin_enn : (∑' m : ℕ, ENNReal.ofReal |a m|) < ⊤ := by
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ abs_nonneg _) hsum_abs]
        exact ENNReal.ofReal_lt_top
      exact ne_top_of_le_ne_top hfin_enn.ne (tsum_le_tsum hle)
    have hK_eq_tsum : (fun p : SpherePt d × SpherePt d ↦
        K ⟪(p.1 : EuclideanSpace ℝ (Fin (d + 1))),
          (p.2 : EuclideanSpace ℝ (Fin (d + 1)))⟫) = fun p ↦ ∑' m : ℕ, g m p := rfl
    have hint_prod : Integrable (fun p : SpherePt d × SpherePt d ↦
        K ⟪(p.1 : EuclideanSpace ℝ (Fin (d + 1))),
          (p.2 : EuclideanSpace ℝ (Fin (d + 1)))⟫) (μ.prod μ) :=
      integrable_continuous_sphere_prod
        (hK_cont.comp_continuous (by fun_prop) fun p ↦ inner_mem_Icc_of_spherePt p.1 p.2)
    refine ⟨hint_prod, ?_⟩
    rw [← integral_prod _ hint_prod, hK_eq_tsum, integral_tsum hg_meas hg_norm]
    have hgm_eval : ∀ m : ℕ,
        (∫ p : SpherePt d × SpherePt d, g m p ∂(μ.prod μ)) =
          a m * zonalMomentEnergy m μ := by
      intro m
      have hc : Continuous (fun p : SpherePt d × SpherePt d ↦
          ⟪(p.1 : EuclideanSpace ℝ (Fin (d + 1))),
            (p.2 : EuclideanSpace ℝ (Fin (d + 1)))⟫ ^ m) := by fun_prop
      dsimp only [g]
      rw [integral_const_mul, integral_prod _ (integrable_continuous_sphere_prod hc),
        ← zonalMomentEnergy_def]
    simp_rw [hgm_eval]
    have hsum_az : Summable (fun m : ℕ ↦ a m * zonalMomentEnergy m μ) := by
      refine Summable.of_norm_bounded hsum_abs fun m ↦ ?_
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (zonalMomentEnergy_nonneg m μ)]
      refine mul_le_of_le_one_right (abs_nonneg _) ?_
      have hc : Continuous (fun p : SpherePt d × SpherePt d ↦
          ⟪(p.1 : EuclideanSpace ℝ (Fin (d + 1))),
            (p.2 : EuclideanSpace ℝ (Fin (d + 1)))⟫ ^ m) := by fun_prop
      rw [zonalMomentEnergy_def, ← integral_prod _ (integrable_continuous_sphere_prod hc)]
      refine (Real.le_norm_self _).trans ((norm_integral_le_integral_norm _).trans ?_)
      calc ∫ p : SpherePt d × SpherePt d,
              ‖⟪(p.1 : EuclideanSpace ℝ (Fin (d + 1))),
                (p.2 : EuclideanSpace ℝ (Fin (d + 1)))⟫ ^ m‖ ∂(μ.prod μ)
          ≤ ∫ _p : SpherePt d × SpherePt d, (1 : ℝ) ∂(μ.prod μ) := by
            refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _)
              (integrable_const 1) (ae_of_all _ fun p ↦ ?_)
            dsimp only
            rw [Real.norm_eq_abs, abs_pow]
            exact pow_le_one₀ (abs_nonneg _) (abs_le.mpr (inner_mem_Icc_of_spherePt p.1 p.2))
        _ = 1 := by rw [integral_const, probReal_univ, one_smul]
    rw [hsum_az.tsum_eq_zero_add, zonalMomentEnergy_def]
    simp only [pow_zero, integral_const, probReal_univ, one_smul, mul_one]
  let β_d : ℝ := Real.Gamma (((d : ℝ) + 1) / 2) / Real.Gamma (1 / 2)
  have hβ_pos : 0 < β_d := div_pos (Real.Gamma_pos_of_pos (by positivity))
    (Real.Gamma_pos_of_pos (by norm_num))
  let γ_const : ℝ := (c₁ / (2 * (4 : ℝ) ^ (1 + α / 2))) *
    (1 / (2 * (2 * β_d) ^ (2 / (d : ℝ))) ^ (α / 2))
  have hγ_pos : 0 < γ_const := by dsimp only [γ_const]; positivity
  refine ⟨γ_const, hγ_pos, ?_⟩
  let M_fn : ℕ → ℕ := fun N ↦ ⌈(2 * β_d * (N : ℝ)) ^ (2 / (d : ℝ))⌉₊
  have hxN_tendsto : Tendsto (fun N : ℕ ↦ (2 * β_d * (N : ℝ)) ^ (2 / (d : ℝ))) atTop atTop :=
    (tendsto_rpow_atTop (by positivity)).comp
      (Tendsto.const_mul_atTop (by positivity) tendsto_natCast_atTop_atTop)
  filter_upwards [hxN_tendsto.eventually_ge_atTop (max 1 (R₀ : ℝ)),
    eventually_ge_atTop 1] with N hxN hN1 x
  have hN_pos : 0 < (N : ℝ) := Nat.cast_pos.mpr hN1
  have hx1 : 1 ≤ (2 * β_d * (N : ℝ)) ^ (2 / (d : ℝ)) := (le_max_left 1 (R₀ : ℝ)).trans hxN
  have hM_ge_x : (2 * β_d * (N : ℝ)) ^ (2 / (d : ℝ)) ≤ (M_fn N : ℝ) := Nat.le_ceil _
  have hM1 : 1 ≤ M_fn N := by
    have : (1 : ℝ) ≤ (M_fn N : ℝ) := hx1.trans hM_ge_x
    exact_mod_cast this
  have hM_pos : 0 < (M_fn N : ℝ) := Nat.cast_pos.mpr hM1
  have hM_ge_R₀ : R₀ ≤ M_fn N := by
    have : (R₀ : ℝ) ≤ (M_fn N : ℝ) := ((le_max_right 1 (R₀ : ℝ)).trans hxN).trans hM_ge_x
    exact_mod_cast this
  have hM_le_2x : (M_fn N : ℝ) ≤ 2 * (2 * β_d * (N : ℝ)) ^ (2 / (d : ℝ)) := by
    have hlt := (Nat.ceil_lt_add_one (zero_le_one.trans hx1)).le
    linarith
  have hMd2 : 2 * β_d * (N : ℝ) ≤ (M_fn N : ℝ) ^ ((d : ℝ) / 2) := by
    have hp := Real.rpow_le_rpow (by positivity) hM_ge_x (by positivity : 0 ≤ (d : ℝ) / 2)
    rwa [← Real.rpow_mul (by positivity),
      show (2 / (d : ℝ)) * ((d : ℝ) / 2) = 1 by field_simp [hd_pos.ne'],
      Real.rpow_one] at hp
  let _ : IsProbabilityMeasure (empiricalSphereMeasure x) :=
    isProbabilityMeasure_empiricalSphereMeasure hN1 x
  have hemp_K : (∫ u : SpherePt d, ∫ v : SpherePt d,
        K ⟪(u : EuclideanSpace ℝ (Fin (d + 1))),
          (v : EuclideanSpace ℝ (Fin (d + 1)))⟫
        ∂empiricalSphereMeasure x ∂empiricalSphereMeasure x) =
      (1 / (N : ℝ) ^ 2) *
        ∑ j : Fin N, ∑ k : Fin N,
          K ⟪(x j : EuclideanSpace ℝ (Fin (d + 1))),
            (x k : EuclideanSpace ℝ (Fin (d + 1)))⟫ := by
    have hKc : ∀ u : SpherePt d, Continuous (fun v : SpherePt d ↦
        K ⟪(u : EuclideanSpace ℝ (Fin (d + 1))),
          (v : EuclideanSpace ℝ (Fin (d + 1)))⟫) := fun u ↦
      hK_cont.comp_continuous (by fun_prop) fun v ↦ inner_mem_Icc_of_spherePt u v
    have hinner : ∀ u : SpherePt d,
        ∫ v : SpherePt d,
            K ⟪(u : EuclideanSpace ℝ (Fin (d + 1))),
              (v : EuclideanSpace ℝ (Fin (d + 1)))⟫ ∂empiricalSphereMeasure x =
          (1 / (N : ℝ)) * ∑ k : Fin N,
            K ⟪(u : EuclideanSpace ℝ (Fin (d + 1))),
              (x k : EuclideanSpace ℝ (Fin (d + 1)))⟫ := fun u ↦
      empirical_integral_eq_sum x (hKc u)
    simp_rw [hinner]
    have houter_cont : Continuous (fun u : SpherePt d ↦
        (1 / (N : ℝ)) * ∑ k : Fin N,
          K ⟪(u : EuclideanSpace ℝ (Fin (d + 1))),
            (x k : EuclideanSpace ℝ (Fin (d + 1)))⟫) :=
      Continuous.mul continuous_const (continuous_finsetSum _ fun k _ ↦
        hK_cont.comp_continuous (by fun_prop) fun u ↦ inner_mem_Icc_of_spherePt u (x k))
    rw [empirical_integral_eq_sum x houter_cont, ← Finset.mul_sum, ← mul_assoc,
      one_div_mul_one_div, sq]
  rw [← hemp_K, (hK_int (empiricalSphereMeasure x)).2, (hK_int (uniformSphere d)).2]
  let f : ℕ → ℝ := fun k ↦
    a (k + 1) *
      (zonalMomentEnergy (k + 1) (empiricalSphereMeasure x) -
        zonalMomentEnergy (k + 1) (uniformSphere d))
  have hf_sum : Summable f := by
    refine Summable.of_nonneg_of_le
      (fun k ↦ mul_nonneg (ha_nn (k + 1) (by omega))
        (zonalMomentEnergy_sub_uniformSphere_nonneg (by omega : 1 ≤ d) (k + 1)
          (empiricalSphereMeasure x)))
      (fun k ↦ ?_)
      (hsum_abs.comp_injective (add_left_injective 1))
    dsimp only [f]
    rw [Function.comp_apply, abs_of_nonneg (ha_nn (k + 1) (by omega))]
    refine mul_le_of_le_one_right (ha_nn (k + 1) (by omega)) ?_
    have hz_nn := zonalMomentEnergy_nonneg (k + 1) (uniformSphere d)
    have hz_le : zonalMomentEnergy (k + 1) (empiricalSphereMeasure x) ≤ 1 := by
      rw [zonalMomentEnergy_empiricalSphereMeasure]
      have hs : ∑ j : Fin N, ∑ k_1 : Fin N,
          ⟪(x j : EuclideanSpace ℝ (Fin (d + 1))),
            (x k_1 : EuclideanSpace ℝ (Fin (d + 1)))⟫ ^ (k + 1) ≤ (N : ℝ) ^ 2 := by
        calc _ ≤ ∑ _j : Fin N, ∑ _l : Fin N, (1 : ℝ) :=
              Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun l _ ↦
                (le_abs_self _).trans (by
                  rw [abs_pow]
                  exact pow_le_one₀ (abs_nonneg _)
                    (abs_le.mpr (inner_mem_Icc_of_spherePt (x j) (x l))))
          _ = (N : ℝ) ^ 2 := by simp [sq]
      calc _ ≤ (1 / (N : ℝ) ^ 2) * (N : ℝ) ^ 2 :=
            mul_le_mul_of_nonneg_left hs (by positivity)
        _ = 1 := one_div_mul_cancel (pow_ne_zero 2 hN_pos.ne')
    linarith
  have hsub_tsum : (a 0 + ∑' k : ℕ, a (k + 1) *
        zonalMomentEnergy (k + 1) (empiricalSphereMeasure x)) -
      (a 0 + ∑' k : ℕ, a (k + 1) * zonalMomentEnergy (k + 1) (uniformSphere d)) =
      ∑' k : ℕ, f k := by
    have hs_emp : Summable (fun k : ℕ ↦
        a (k + 1) * zonalMomentEnergy (k + 1) (empiricalSphereMeasure x)) := by
      refine Summable.of_nonneg_of_le
        (fun k ↦ mul_nonneg (ha_nn (k + 1) (by omega)) (zonalMomentEnergy_nonneg _ _))
        (fun k ↦ ?_) (hsum_abs.comp_injective (add_left_injective 1))
      rw [Function.comp_apply, abs_of_nonneg (ha_nn (k + 1) (by omega))]
      refine mul_le_of_le_one_right (ha_nn (k + 1) (by omega)) ?_
      rw [zonalMomentEnergy_empiricalSphereMeasure]
      have hs : ∑ j : Fin N, ∑ l : Fin N,
          ⟪(x j : EuclideanSpace ℝ (Fin (d + 1))),
            (x l : EuclideanSpace ℝ (Fin (d + 1)))⟫ ^ (k + 1) ≤ (N : ℝ) ^ 2 := by
        calc _ ≤ ∑ _j : Fin N, ∑ _l : Fin N, (1 : ℝ) :=
              Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun l _ ↦
                (le_abs_self _).trans (by
                  rw [abs_pow]
                  exact pow_le_one₀ (abs_nonneg _)
                    (abs_le.mpr (inner_mem_Icc_of_spherePt (x j) (x l))))
          _ = (N : ℝ) ^ 2 := by simp [sq]
      calc _ ≤ (1 / (N : ℝ) ^ 2) * (N : ℝ) ^ 2 :=
            mul_le_mul_of_nonneg_left hs (by positivity)
        _ = 1 := one_div_mul_cancel (pow_ne_zero 2 hN_pos.ne')
    have hs_unif : Summable (fun k : ℕ ↦
        a (k + 1) * zonalMomentEnergy (k + 1) (uniformSphere d)) := by
      refine Summable.of_nonneg_of_le
        (fun k ↦ mul_nonneg (ha_nn (k + 1) (by omega)) (zonalMomentEnergy_nonneg _ _))
        (fun k ↦ ?_) (hsum_abs.comp_injective (add_left_injective 1))
      rw [Function.comp_apply, abs_of_nonneg (ha_nn (k + 1) (by omega))]
      refine mul_le_of_le_one_right (ha_nn (k + 1) (by omega)) ?_
      rcases Nat.even_or_odd (k + 1) with ⟨r, hr⟩ | hodd
      · rw [zonalMomentEnergy_def, hr, ← two_mul,
          double_integral_inner_pow_even (by omega : 1 ≤ d) r]
        rcases r with _ | r'
        · rw [pochhammer_zero, pochhammer_zero, div_one]
        · exact (pochhammer_half_div_strictAnti hd
            (Nat.zero_lt_succ r')).le.trans
              (by dsimp only; rw [pochhammer_zero, pochhammer_zero, div_one])
      · rw [zonalMomentEnergy_def, double_integral_inner_pow_odd hodd]; norm_num
    rw [add_sub_add_left_eq_sub, ← Summable.tsum_sub hs_emp hs_unif]
    exact tsum_congr fun k ↦ (mul_sub _ _ _).symm
  rw [hsub_tsum]
  have hf_nn : ∀ k : ℕ, 0 ≤ f k := fun k ↦
    mul_nonneg (ha_nn (k + 1) (by omega))
      (zonalMomentEnergy_sub_uniformSphere_nonneg (by omega : 1 ≤ d) (k + 1)
        (empiricalSphereMeasure x))
  let g_idx : ℕ → ℕ := fun q ↦ 2 * (M_fn N + q) - 1
  have hg_inj : Function.Injective g_idx := fun u v huv ↦ by dsimp only [g_idx] at huv; omega
  have hblock_le : ∑ q ∈ Finset.range (M_fn N), f (g_idx q) ≤ ∑' k : ℕ, f k := by
    rw [← Finset.sum_image hg_inj.injOn]
    exact hf_sum.sum_le_tsum _ fun k _ ↦ hf_nn k
  have hterm_lb : ∀ q ∈ Finset.range (M_fn N),
      (c₁ / ((4 : ℝ) ^ (1 + α / 2) * (M_fn N : ℝ) ^ (1 + α / 2))) * (1 / (2 * (N : ℝ))) ≤
        f (g_idx q) := by
    intro q hq
    have hq_lt : q < M_fn N := Finset.mem_range.mp hq
    set r : ℕ := M_fn N + q
    have hr1 : 1 ≤ r := by omega
    have hr_ge_R₀ : R₀ ≤ r := hM_ge_R₀.trans (Nat.le_add_right _ _)
    dsimp only [f, g_idx]
    rw [show 2 * r - 1 + 1 = 2 * r by omega]
    have ha_lb : c₁ / ((4 : ℝ) ^ (1 + α / 2) * (M_fn N : ℝ) ^ (1 + α / 2)) ≤ a (2 * r) := by
      have h1 := hR₀ r hr_ge_R₀
      have h2r_pos : 0 < ((2 * r : ℕ) : ℝ) ^ (1 + α / 2) :=
        Real.rpow_pos_of_pos (Nat.cast_pos.mpr (by omega)) _
      have ha_r_ge : c₁ / ((2 * r : ℕ) : ℝ) ^ (1 + α / 2) ≤ a (2 * r) :=
        (div_le_iff₀ h2r_pos).mpr h1
      refine le_trans ?_ ha_r_ge
      refine div_le_div_of_nonneg_left hc₁_pos.le h2r_pos ?_
      rw [← Real.mul_rpow (by norm_num) hM_pos.le]
      refine Real.rpow_le_rpow (by positivity) ?_ (by positivity)
      have hq_le : (q : ℝ) ≤ (M_fn N : ℝ) := by exact_mod_cast hq_lt.le
      dsimp only [r]; push_cast; linarith
    have hz_lb : 1 / (2 * (N : ℝ)) ≤
        zonalMomentEnergy (2 * r) (empiricalSphereMeasure x) -
          zonalMomentEnergy (2 * r) (uniformSphere d) := by
      rw [zonalMomentEnergy_empiricalSphereMeasure, zonalMomentEnergy_def,
        double_integral_inner_pow_even (by omega : 1 ≤ d) r]
      have hemp_ge : 1 / (N : ℝ) ≤
          (1 / (N : ℝ) ^ 2) *
            ∑ j : Fin N, ∑ l : Fin N,
              ⟪(x j : EuclideanSpace ℝ (Fin (d + 1))),
                (x l : EuclideanSpace ℝ (Fin (d + 1)))⟫ ^ (2 * r) := by
        have hsum_ge : (N : ℝ) ≤
            ∑ j : Fin N, ∑ l : Fin N,
              ⟪(x j : EuclideanSpace ℝ (Fin (d + 1))),
                (x l : EuclideanSpace ℝ (Fin (d + 1)))⟫ ^ (2 * r) := by
          calc (N : ℝ) = ∑ _j : Fin N, (1 : ℝ) := by simp
            _ ≤ _ := Finset.sum_le_sum fun j _ ↦ by
                calc (1 : ℝ)
                    = ⟪(x j : EuclideanSpace ℝ (Fin (d + 1))),
                        (x j : EuclideanSpace ℝ (Fin (d + 1)))⟫ ^ (2 * r) := by
                      rw [inner_self_spherePt, one_pow]
                  _ ≤ ∑ l : Fin N,
                        ⟪(x j : EuclideanSpace ℝ (Fin (d + 1))),
                          (x l : EuclideanSpace ℝ (Fin (d + 1)))⟫ ^ (2 * r) :=
                      Finset.single_le_sum
                        (f := fun l : Fin N ↦
                          ⟪(x j : EuclideanSpace ℝ (Fin (d + 1))),
                            (x l : EuclideanSpace ℝ (Fin (d + 1)))⟫ ^ (2 * r))
                        (fun l _ ↦ by
                          rw [pow_mul]; exact pow_nonneg (sq_nonneg _) _) (Finset.mem_univ j)
        calc 1 / (N : ℝ) = (1 / (N : ℝ) ^ 2) * (N : ℝ) := by field_simp [hN_pos.ne']
          _ ≤ _ := mul_le_mul_of_nonneg_left hsum_ge (by positivity)
      have hp_le : pochhammer (1 / 2) r / pochhammer (((d : ℝ) + 1) / 2) r ≤
          1 / (2 * (N : ℝ)) := by
        have hr_ge_M : (M_fn N : ℝ) ^ ((d : ℝ) / 2) ≤ (r : ℝ) ^ ((d : ℝ) / 2) :=
          Real.rpow_le_rpow hM_pos.le (by exact_mod_cast Nat.le_add_right (M_fn N) q)
            (by positivity)
        calc pochhammer (1 / 2) r / pochhammer (((d : ℝ) + 1) / 2) r
            ≤ β_d * (1 / (r : ℝ) ^ ((d : ℝ) / 2)) :=
              (pochhammer_half_div_lt (by omega : 1 ≤ d) hr1).le
          _ ≤ β_d * (1 / (2 * β_d * (N : ℝ))) :=
              mul_le_mul_of_nonneg_left
                (one_div_le_one_div_of_le (by positivity) (hMd2.trans hr_ge_M)) hβ_pos.le
          _ = 1 / (2 * (N : ℝ)) := by field_simp [hβ_pos.ne', hN_pos.ne']
      have hhalf : 1 / (N : ℝ) - 1 / (2 * (N : ℝ)) = 1 / (2 * (N : ℝ)) := by
        field_simp [hN_pos.ne']; ring
      linarith
    exact mul_le_mul ha_lb hz_lb (by positivity) (ha_nn (2 * r) (by omega))
  have hsum_ge := (Finset.sum_le_sum hterm_lb).trans hblock_le
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum_ge
  have hM_cancel : (M_fn N : ℝ) *
      ((c₁ / ((4 : ℝ) ^ (1 + α / 2) * (M_fn N : ℝ) ^ (1 + α / 2))) * (1 / (2 * (N : ℝ)))) =
      (c₁ / (2 * (4 : ℝ) ^ (1 + α / 2))) * (1 / (N : ℝ)) *
        (1 / (M_fn N : ℝ) ^ (α / 2)) := by
    rw [Real.rpow_add hM_pos 1 (α / 2), Real.rpow_one]
    field_simp [hM_pos.ne', hN_pos.ne']
  rw [hM_cancel] at hsum_ge
  have hM_alpha_ub : (M_fn N : ℝ) ^ (α / 2) ≤
      (2 * (2 * β_d) ^ (2 / (d : ℝ))) ^ (α / 2) * (N : ℝ) ^ (α / (d : ℝ)) := by
    have h1 := Real.rpow_le_rpow hM_pos.le hM_le_2x (by positivity : 0 ≤ α / 2)
    have hrew : (2 * (2 * β_d * (N : ℝ)) ^ (2 / (d : ℝ))) ^ (α / 2) =
        (2 * (2 * β_d) ^ (2 / (d : ℝ))) ^ (α / 2) * (N : ℝ) ^ (α / (d : ℝ)) := by
      rw [Real.mul_rpow (by positivity) hN_pos.le, ← mul_assoc,
        Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hN_pos.le,
        show (2 / (d : ℝ)) * (α / 2) = α / (d : ℝ) by ring]
    rwa [hrew] at h1
  refine le_trans ?_ hsum_ge
  have hrN : (N : ℝ) ^ (-(1 : ℝ) - α / (d : ℝ)) =
      (1 / (N : ℝ)) * (1 / (N : ℝ) ^ (α / (d : ℝ))) := by
    rw [show -(1 : ℝ) - α / (d : ℝ) = -(1 + α / (d : ℝ)) by ring,
      Real.rpow_neg hN_pos.le, Real.rpow_add hN_pos, Real.rpow_one]
    ring
  calc γ_const * (N : ℝ) ^ (-(1 : ℝ) - α / (d : ℝ))
      = (c₁ / (2 * (4 : ℝ) ^ (1 + α / 2))) * (1 / (N : ℝ)) *
          (1 / ((2 * (2 * β_d) ^ (2 / (d : ℝ))) ^ (α / 2) *
            (N : ℝ) ^ (α / (d : ℝ)))) := by
        dsimp only [γ_const]
        rw [hrN]
        ring
    _ ≤ (c₁ / (2 * (4 : ℝ) ^ (1 + α / 2))) * (1 / (N : ℝ)) *
          (1 / (M_fn N : ℝ) ^ (α / 2)) :=
        mul_le_mul_of_nonneg_left
          (one_div_le_one_div_of_le (by positivity) hM_alpha_ub) (by positivity)

/-- **Proposition 8** (`\label{prop:wagner+}`, lines 1467–1477): if $K(t) = \sum_{m=0}^\infty a_m
t^m$ has $a_m > 0$ for all $m \ge 1$ and $c_1 \le a_m \, m^{1 + \alpha/2} \le c_2$ eventually as
$m \to \infty$ for some $\alpha > 0$ and $c_1, c_2 > 0$, then for $d \ge 2$ there exists
$\gamma_{K,d} > 0$ such that for all sufficiently large $N$ and all $\mathbf{x}_1, \dots,
\mathbf{x}_N \in \mathbb{S}^d$,
$$\frac{1}{N^2} \sum_{j,k=1}^N K(\langle \mathbf{x}_j, \mathbf{x}_k \rangle)
  - \iint_{\mathbb{S}^d \times \mathbb{S}^d} K(\langle \mathbf{u}, \mathbf{v} \rangle)
    \, d\sigma_d \, d\sigma_d
  \ge \gamma_{K,d} \, N^{-1 - \frac{\alpha}{d}}.$$ -/
theorem zonalKernel_discrepancy_lower_bound {d : ℕ} (hd : 2 ≤ d) {α : ℝ} (hα : 0 < α)
    {a : ℕ → ℝ} (ha_pos : ∀ m : ℕ, 1 ≤ m → 0 < a m)
    (ha_order : ∃ c₁ > 0, ∃ c₂ > 0, ∀ᶠ m : ℕ in atTop,
      c₁ ≤ a m * (m : ℝ) ^ (1 + α / 2) ∧ a m * (m : ℝ) ^ (1 + α / 2) ≤ c₂) :
    let K : ℝ → ℝ := fun t ↦ ∑' m : ℕ, a m * t ^ m
    ∃ γ > 0, ∀ᶠ N : ℕ in atTop, ∀ x : Fin N → SpherePt d,
      γ * (N : ℝ) ^ (-(1 : ℝ) - α / (d : ℝ)) ≤
        (1 / (N : ℝ) ^ 2) *
            (∑ j : Fin N, ∑ k : Fin N,
              K ⟪(x j : EuclideanSpace ℝ (Fin (d + 1))),
                (x k : EuclideanSpace ℝ (Fin (d + 1)))⟫) -
          ∫ u : SpherePt d, ∫ v : SpherePt d,
            K ⟪(u : EuclideanSpace ℝ (Fin (d + 1))),
              (v : EuclideanSpace ℝ (Fin (d + 1)))⟫
            ∂uniformSphere d ∂uniformSphere d := by
  obtain ⟨c₁, hc₁_pos, c₂, hc₂_pos, hev⟩ := ha_order
  have hsum_abs : Summable (fun m : ℕ ↦ |a m|) := by
    have hub : ∃ c₂ > 0, ∀ᶠ m : ℕ in atTop, |a m| * (m : ℝ) ^ (1 + α / 2) ≤ c₂ := by
      refine ⟨c₂, hc₂_pos, ?_⟩
      filter_upwards [hev, eventually_ge_atTop 1] with m hm hm1
      rw [abs_of_pos (ha_pos m hm1)]
      exact hm.2
    simpa using summable_zonalKernel_Icc hα hub (t := 1) ⟨by norm_num, le_rfl⟩
  refine zonalKernel_discrepancy_lower_bound_of_even hd hα hsum_abs
    (fun m hm ↦ (ha_pos m hm).le) ⟨c₁, hc₁_pos, ?_⟩
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp hev
  filter_upwards [eventually_ge_atTop M₀] with r hr
  exact (hM₀ (2 * r) (by omega)).1

/-- Coefficients $a_m = \frac{1}{2} \frac{(1/2)_m}{(2)_m}$ of the hypergeometric kernel example
$K(t) = \frac{1}{2} {}_2F_1(\frac{1}{2}, 1; 2; t) = \frac{1}{1 + \sqrt{1 - t}}$
(lines 1485–1493). -/
def hypergeomKernelCoeff (m : ℕ) : ℝ :=
  (1 / 2 : ℝ) * (pochhammer (1 / 2) m / pochhammer 2 m)

/-- Exact identity $\frac{1}{2} \frac{(1/2)_m}{(2)_m} = a_{m+1}(1) =
\frac{1}{2\sqrt{\pi}} \frac{\Gamma(m + 1/2)}{\Gamma(m + 2)}$ for all $m \ge 0$ (line 1493). -/
theorem hypergeomKernelCoeff_eq_binomCoeff_succ (m : ℕ) :
    hypergeomKernelCoeff m = binomCoeff 1 (m + 1) := by
  dsimp only [hypergeomKernelCoeff]
  have hp_num : ∀ n : ℕ, pochhammer (-1 / 2 : ℝ) (n + 1) = -(1 / 2 : ℝ) * pochhammer (1 / 2) n :=
    fun n ↦ by
      induction n with
      | zero => rw [pochhammer_one, pochhammer_zero]; ring
      | succ k ih =>
        rw [pochhammer_succ (-1 / 2) (k + 1), ih, pochhammer_succ (1 / 2) k, Nat.cast_succ]
        ring
  have hp_den : ∀ n : ℕ, pochhammer 2 n = ((n + 1)! : ℝ) := fun n ↦ by
    induction n with
    | zero => rw [pochhammer_zero, zero_add, Nat.factorial_one, Nat.cast_one]
    | succ k ih =>
      rw [pochhammer_succ, ih, Nat.factorial_succ (k + 1), Nat.cast_mul, Nat.cast_add,
        Nat.cast_add, Nat.cast_one]
      ring
  rw [binomCoeff_def, show -(1 : ℝ) / 2 = (-1 / 2 : ℝ) by ring, hp_num m, hp_den m]
  ring

theorem hypergeomKernelCoeff_eq_gamma (m : ℕ) :
    hypergeomKernelCoeff m =
      (1 / (2 * Real.sqrt Real.pi)) *
        (Real.Gamma ((m : ℝ) + 1 / 2) / Real.Gamma ((m : ℝ) + 2)) := by
  rw [hypergeomKernelCoeff_eq_binomCoeff_succ, binomCoeff_one_eq_gamma (by omega : 1 ≤ m + 1),
    Nat.cast_succ, show (m : ℝ) + 1 - 1 / 2 = (m : ℝ) + 1 / 2 by ring,
    show (m : ℝ) + 1 + 1 = (m : ℝ) + 2 by ring]

/-- Hypergeometric summation identity $\frac{1}{2} \sum_{m=0}^\infty \frac{(1/2)_m}{(2)_m} t^m =
\frac{1}{1 + \sqrt{1 - t}}$ for all $t \in [-1, 1]$ (Prudnikov–Brychkov–Marichev Formula
7.3.2.84, lines 1485–1492). -/
theorem hasSum_hypergeomKernel_Icc {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) :
    HasSum (fun m : ℕ ↦ hypergeomKernelCoeff m * t ^ m) (1 / (1 + Real.sqrt (1 - t))) := by
  by_cases ht0 : t = 0
  · subst ht0
    rw [sub_zero, Real.sqrt_one, show (1 : ℝ) / (1 + 1) = hypergeomKernelCoeff 0 * 0 ^ 0 by
      simp [hypergeomKernelCoeff]; norm_num]
    exact hasSum_single 0 fun m hm ↦ by rw [zero_pow hm, mul_zero]
  have hb := hasSum_one_sub_rpow_Icc (α := 1) zero_lt_one (by norm_num) ht
  rw [← Real.sqrt_eq_rpow] at hb
  have hshift := (hasSum_nat_add_iff' 1).mpr hb
  simp only [Finset.sum_range_one, pow_zero, Ring.choose_zero_right, mul_one] at hshift
  have hneg := hshift.neg
  have hrew_sum : (fun m : ℕ ↦ -((-1 : ℝ) ^ (m + 1) * Ring.choose (1 / 2 : ℝ) (m + 1) *
      t ^ (m + 1))) = fun m ↦ t * (hypergeomKernelCoeff m * t ^ m) := by
    ext m
    rw [hypergeomKernelCoeff_eq_binomCoeff_succ, neg_one_pow_mul_choose_half_eq_neg_binomCoeff,
      pow_succ]
    ring
  rw [hrew_sum] at hneg
  have hmul_inv := hneg.mul_left t⁻¹
  have hcancel : (fun m : ℕ ↦ t⁻¹ * (t * (hypergeomKernelCoeff m * t ^ m))) =
      fun m ↦ hypergeomKernelCoeff m * t ^ m := by
    ext m; rw [← mul_assoc, inv_mul_cancel₀ ht0, one_mul]
  have hrhs_eq : t⁻¹ * -(Real.sqrt (1 - t) - 1) = 1 / (1 + Real.sqrt (1 - t)) := by
    have h1t : 0 ≤ 1 - t := by linarith [ht.2]
    have hpos : 0 < 1 + Real.sqrt (1 - t) := by positivity
    have hprod : (1 - Real.sqrt (1 - t)) * (1 + Real.sqrt (1 - t)) = t := by
      calc (1 - Real.sqrt (1 - t)) * (1 + Real.sqrt (1 - t))
          = 1 - Real.sqrt (1 - t) * Real.sqrt (1 - t) := by ring
        _ = 1 - (1 - t) := by rw [Real.mul_self_sqrt h1t]
        _ = t := by ring
    field_simp [ht0, hpos.ne']
    linarith
  rwa [hcancel, hrhs_eq] at hmul_inv

/-- Asymptotic coefficient law $\frac{1}{2} \frac{(1/2)_m}{(2)_m} \sim \frac{1}{2\sqrt{\pi}}
m^{-3/2}$ as $m \to \infty$ (line 1493). -/
theorem tendsto_hypergeomKernelCoeff_asymp :
    Tendsto
      (fun m : ℕ ↦
        hypergeomKernelCoeff m /
          ((1 / (2 * Real.sqrt Real.pi)) * (1 / (m : ℝ) ^ ((3 : ℝ) / 2))))
      atTop (𝓝 1) := by
  have hg := tendsto_gamma_add_div_gamma_add (1 / 2 : ℝ) 2
  refine hg.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with m hm
  have hm_pos : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
  rw [hypergeomKernelCoeff_eq_gamma, show (1 / 2 : ℝ) - 2 = -((3 : ℝ) / 2) by norm_num,
    Real.rpow_neg hm_pos.le]
  have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hGm2 : Real.Gamma ((m : ℝ) + 2) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  have hrp : (m : ℝ) ^ ((3 : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos hm_pos _).ne'
  field_simp [hpi, hGm2, hrp]

/-- Concrete instantiation of Proposition 8 for $K(t) = \frac{1}{1 + \sqrt{1 - t}}$ ($\alpha = 1$,
lines 1485–1493): for every $d \ge 2$, there exists $\gamma > 0$ such that for all sufficiently
large $N$ and all $\mathbf{x}_1, \dots, \mathbf{x}_N \in \mathbb{S}^d$,
$$\frac{1}{N^2} \sum_{j,k=1}^N \frac{1}{1 + \sqrt{1 - \langle \mathbf{x}_j, \mathbf{x}_k \rangle}}
  - \iint_{\mathbb{S}^d \times \mathbb{S}^d}
      \frac{1}{1 + \sqrt{1 - \langle \mathbf{u}, \mathbf{v} \rangle}} \, d\sigma_d \, d\sigma_d
  \ge \gamma \, N^{-1 - \frac{1}{d}}.$$ -/
theorem hypergeomKernel_discrepancy_lower_bound {d : ℕ} (hd : 2 ≤ d) :
    ∃ γ > 0, ∀ᶠ N : ℕ in atTop, ∀ x : Fin N → SpherePt d,
      γ * (N : ℝ) ^ (-(1 : ℝ) - 1 / (d : ℝ)) ≤
        (1 / (N : ℝ) ^ 2) *
            (∑ j : Fin N, ∑ k : Fin N,
              1 / (1 + Real.sqrt (1 -
                ⟪(x j : EuclideanSpace ℝ (Fin (d + 1))),
                  (x k : EuclideanSpace ℝ (Fin (d + 1)))⟫))) -
          ∫ u : SpherePt d, ∫ v : SpherePt d,
            (1 / (1 + Real.sqrt (1 -
              ⟪(u : EuclideanSpace ℝ (Fin (d + 1))),
                (v : EuclideanSpace ℝ (Fin (d + 1)))⟫)))
            ∂uniformSphere d ∂uniformSphere d := by
  have ha_pos : ∀ m : ℕ, 1 ≤ m → 0 < hypergeomKernelCoeff m := fun m _ ↦ by
    rw [hypergeomKernelCoeff_eq_binomCoeff_succ]
    exact binomCoeff_pos zero_lt_one (by norm_num) (by omega)
  let c₀ : ℝ := 1 / (2 * Real.sqrt Real.pi)
  have hc₀_pos : 0 < c₀ := by dsimp only [c₀]; positivity
  have ha_order : ∃ c₁ > 0, ∃ c₂ > 0, ∀ᶠ m : ℕ in atTop,
      c₁ ≤ hypergeomKernelCoeff m * (m : ℝ) ^ (1 + (1 : ℝ) / 2) ∧
        hypergeomKernelCoeff m * (m : ℝ) ^ (1 + (1 : ℝ) / 2) ≤ c₂ := by
    refine ⟨c₀ / 2, half_pos hc₀_pos, 2 * c₀, by positivity, ?_⟩
    have ht := tendsto_hypergeomKernelCoeff_asymp.eventually
      (Ioo_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1) (by norm_num : (1 : ℝ) < 2))
    filter_upwards [ht, eventually_ge_atTop 1] with m hm hm1
    have hm_pos : 0 < (m : ℝ) := Nat.cast_pos.mpr hm1
    have hr_pos : 0 < (m : ℝ) ^ ((3 : ℝ) / 2) := Real.rpow_pos_of_pos hm_pos _
    have hrew : hypergeomKernelCoeff m / (c₀ * (1 / (m : ℝ) ^ ((3 : ℝ) / 2))) =
        (hypergeomKernelCoeff m * (m : ℝ) ^ (1 + (1 : ℝ) / 2)) / c₀ := by
      rw [show (1 : ℝ) + 1 / 2 = 3 / 2 by norm_num]
      field_simp [hc₀_pos.ne', hr_pos.ne']
    dsimp only [c₀] at hrew ⊢
    rw [hrew] at hm
    obtain ⟨hl, hu⟩ := mem_Ioo.mp hm
    rw [lt_div_iff₀ hc₀_pos] at hl
    rw [div_lt_iff₀ hc₀_pos] at hu
    exact ⟨( by dsimp only [c₀] at hl; linarith ), ( by dsimp only [c₀] at hu; linarith )⟩
  obtain ⟨γ, hγ_pos, hev⟩ := zonalKernel_discrepancy_lower_bound hd zero_lt_one ha_pos ha_order
  refine ⟨γ, hγ_pos, ?_⟩
  filter_upwards [hev] with N hN x
  have hpt : ∀ t ∈ Icc (-1 : ℝ) 1,
      (∑' m : ℕ, hypergeomKernelCoeff m * t ^ m) = 1 / (1 + Real.sqrt (1 - t)) :=
    fun t ht ↦ (hasSum_hypergeomKernel_Icc ht).tsum_eq
  have hx_eq : ∑ j : Fin N, ∑ k : Fin N,
      (∑' m : ℕ, hypergeomKernelCoeff m *
        ⟪(x j : EuclideanSpace ℝ (Fin (d + 1))),
          (x k : EuclideanSpace ℝ (Fin (d + 1)))⟫ ^ m) =
      ∑ j : Fin N, ∑ k : Fin N,
        1 / (1 + Real.sqrt (1 -
          ⟪(x j : EuclideanSpace ℝ (Fin (d + 1))),
            (x k : EuclideanSpace ℝ (Fin (d + 1)))⟫)) :=
    Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦
      hpt _ (inner_mem_Icc_of_spherePt (x j) (x k))
  have hint_eq : (∫ u : SpherePt d, ∫ v : SpherePt d,
      (∑' m : ℕ, hypergeomKernelCoeff m *
        ⟪(u : EuclideanSpace ℝ (Fin (d + 1))),
          (v : EuclideanSpace ℝ (Fin (d + 1)))⟫ ^ m)
      ∂uniformSphere d ∂uniformSphere d) =
      ∫ u : SpherePt d, ∫ v : SpherePt d,
        (1 / (1 + Real.sqrt (1 -
          ⟪(u : EuclideanSpace ℝ (Fin (d + 1))),
            (v : EuclideanSpace ℝ (Fin (d + 1)))⟫)))
        ∂uniformSphere d ∂uniformSphere d :=
    integral_congr_ae (ae_of_all _ fun u ↦ integral_congr_ae (ae_of_all _ fun v ↦
      hpt _ (inner_mem_Icc_of_spherePt u v)))
  have h := hN x
  rwa [hx_eq, hint_eq] at h

/-! ### Section 3: Section 5.4 remarks (tail truncation and antipodal `liminf`/`limsup`) -/

/-- Individual $m$-th zonal moment discrepancy $S(m)$ of an $N$-point configuration (Section 5.4,
line 1178). -/
def zonalDiscrepancyTerm {d N : ℕ} (x : Fin N → SpherePt d) (m : ℕ) : ℝ :=
  (1 / (N : ℝ) ^ 2) *
      (∑ j : Fin N, ∑ k : Fin N,
        ⟪(x j : EuclideanSpace ℝ (Fin (d + 1))),
          (x k : EuclideanSpace ℝ (Fin (d + 1)))⟫ ^ m) -
    ∫ u : SpherePt d, ∫ v : SpherePt d,
      ⟪(u : EuclideanSpace ℝ (Fin (d + 1))),
        (v : EuclideanSpace ℝ (Fin (d + 1)))⟫ ^ m
      ∂uniformSphere d ∂uniformSphere d

theorem zonalDiscrepancyTerm_def {d N : ℕ} (x : Fin N → SpherePt d) (m : ℕ) :
    zonalDiscrepancyTerm x m =
      (1 / (N : ℝ) ^ 2) *
          (∑ j : Fin N, ∑ k : Fin N,
            ⟪(x j : EuclideanSpace ℝ (Fin (d + 1))),
              (x k : EuclideanSpace ℝ (Fin (d + 1)))⟫ ^ m) -
        ∫ u : SpherePt d, ∫ v : SpherePt d,
          ⟪(u : EuclideanSpace ℝ (Fin (d + 1))),
            (v : EuclideanSpace ℝ (Fin (d + 1)))⟫ ^ m
          ∂uniformSphere d ∂uniformSphere d := by
  rfl

/-- Coarse tail truncation bound for the series expansion (Section 5.4, line 1209): for $d \ge 2$,
$N \ge 1$, $M \ge 1$, and all $\mathbf{x}_1, \dots, \mathbf{x}_N \in \mathbb{S}^d$,
$$0 \le \sum_{k=0}^\infty \frac{-(-1/2)_{2M+k}}{(2M+k)!} S(2M + k)
  \le b_{2M}(1) \le \frac{1}{\sqrt{\pi}} \frac{1}{M^{1/2}}.$$ -/
theorem tsum_binomCoeff_mul_zonalDiscrepancyTerm_le {d N M : ℕ} (hd : 2 ≤ d) (hN : 1 ≤ N)
    (hM : 1 ≤ M) (x : Fin N → SpherePt d) :
    0 ≤ (∑' k : ℕ, binomCoeff 1 (2 * M + k) * zonalDiscrepancyTerm x (2 * M + k)) ∧
      (∑' k : ℕ, binomCoeff 1 (2 * M + k) * zonalDiscrepancyTerm x (2 * M + k)) ≤
        (1 / Real.sqrt Real.pi) * (1 / (M : ℝ) ^ ((1 : ℝ) / 2)) := by
  let _ : IsProbabilityMeasure (empiricalSphereMeasure x) :=
    isProbabilityMeasure_empiricalSphereMeasure hN x
  have hN_pos : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
  have hM_pos : 0 < (M : ℝ) := Nat.cast_pos.mpr hM
  have hS_bounds : ∀ m : ℕ, 0 ≤ zonalDiscrepancyTerm x m ∧ zonalDiscrepancyTerm x m ≤ 1 := by
    intro m
    refine ⟨empirical_inner_pow_sub_integral_nonneg hd hN x m, ?_⟩
    rw [zonalDiscrepancyTerm_def, ← zonalMomentEnergy_def]
    have hnn := zonalMomentEnergy_nonneg m (uniformSphere d)
    have hle1 : (1 / (N : ℝ) ^ 2) *
        (∑ j : Fin N, ∑ k : Fin N,
          ⟪(x j : EuclideanSpace ℝ (Fin (d + 1))),
            (x k : EuclideanSpace ℝ (Fin (d + 1)))⟫ ^ m) ≤ 1 := by
      have hs : ∑ j : Fin N, ∑ k : Fin N,
          ⟪(x j : EuclideanSpace ℝ (Fin (d + 1))),
            (x k : EuclideanSpace ℝ (Fin (d + 1)))⟫ ^ m ≤ (N : ℝ) ^ 2 := by
        calc _ ≤ ∑ _j : Fin N, ∑ _k : Fin N, (1 : ℝ) :=
              Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun k _ ↦
                (le_abs_self _).trans (by
                  rw [abs_pow]
                  exact pow_le_one₀ (abs_nonneg _)
                    (abs_le.mpr (inner_mem_Icc_of_spherePt (x j) (x k))))
          _ = (N : ℝ) ^ 2 := by simp [sq]
      calc _ ≤ (1 / (N : ℝ) ^ 2) * (N : ℝ) ^ 2 :=
            mul_le_mul_of_nonneg_left hs (by positivity)
        _ = 1 := one_div_mul_cancel (pow_ne_zero 2 hN_pos.ne')
    linarith
  have hb_sum : Summable (fun k : ℕ ↦ binomCoeff 1 (2 * M + k)) :=
    (hasSum_binomCoeff_from zero_lt_one (by norm_num) (by omega : 1 ≤ 2 * M)).summable
  have hprod_sum : Summable (fun k : ℕ ↦
      binomCoeff 1 (2 * M + k) * zonalDiscrepancyTerm x (2 * M + k)) :=
    Summable.of_nonneg_of_le
      (fun k ↦ mul_nonneg (binomCoeff_pos zero_lt_one (by norm_num) (by omega)).le
        (hS_bounds (2 * M + k)).1)
      (fun k ↦ mul_le_of_le_one_right
        (binomCoeff_pos zero_lt_one (by norm_num) (by omega)).le (hS_bounds (2 * M + k)).2)
      hb_sum
  refine ⟨tsum_nonneg fun k ↦ mul_nonneg
    (binomCoeff_pos zero_lt_one (by norm_num) (by omega)).le (hS_bounds (2 * M + k)).1, ?_⟩
  calc (∑' k : ℕ, binomCoeff 1 (2 * M + k) * zonalDiscrepancyTerm x (2 * M + k))
      ≤ ∑' k : ℕ, binomCoeff 1 (2 * M + k) :=
        Summable.tsum_le_tsum
          (fun k ↦ mul_le_of_le_one_right
            (binomCoeff_pos zero_lt_one (by norm_num) (by omega)).le (hS_bounds (2 * M + k)).2)
          hprod_sum hb_sum
    _ = binomTailTerm 1 (2 * M) :=
        tsum_binomCoeff_from zero_lt_one (by norm_num) (by omega : 1 ≤ 2 * M)
    _ ≤ (1 / Real.sqrt Real.pi) * (1 / (M : ℝ) ^ ((1 : ℝ) / 2)) := by
        rw [binomTailTerm_def, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, Real.Gamma_one_half_eq]
        have hle := gamma_sub_le_rpow_mul_gamma (β := 1 / 2) (by norm_num) (by norm_num)
          (m := 2 * M) (by omega)
        have hG2M : 0 < Real.Gamma ((2 * M : ℕ) : ℝ) := Real.Gamma_pos_of_pos (by positivity)
        have hpi : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
        have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
        calc Real.Gamma (((2 * M : ℕ) : ℝ) - 1 / 2) /
                (Real.sqrt Real.pi * Real.Gamma ((2 * M : ℕ) : ℝ))
            ≤ ((((2 * M : ℕ) : ℝ) - 1) ^ (-(1 / 2 : ℝ)) * Real.Gamma ((2 * M : ℕ) : ℝ)) /
                (Real.sqrt Real.pi * Real.Gamma ((2 * M : ℕ) : ℝ)) :=
              div_le_div_of_nonneg_right hle (by positivity)
          _ = (1 / Real.sqrt Real.pi) * (1 / (((2 * M : ℕ) : ℝ) - 1) ^ ((1 : ℝ) / 2)) := by
              rw [Real.rpow_neg (by rw [Nat.cast_mul, Nat.cast_ofNat]; linarith)]
              field_simp [hpi.ne', hG2M.ne']
          _ ≤ (1 / Real.sqrt Real.pi) * (1 / (M : ℝ) ^ ((1 : ℝ) / 2)) := by
              refine mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le (by positivity) ?_)
                (by positivity)
              refine Real.rpow_le_rpow hM_pos.le ?_ (by norm_num)
              rw [Nat.cast_mul, Nat.cast_ofNat]; linarith

/-- Number of ordered antipodal pairs $(j, k) \in \{1, \dots, N\}^2$ with $\mathbf{x}_j =
-\mathbf{x}_k$ (equals $2K$, where $K$ is the number of unordered antipodal pairs in Section 5.4,
line 1222). -/
def orderedAntipodalCount {d N : ℕ} (x : Fin N → SpherePt d) : ℕ :=
  Nat.card {p : Fin N × Fin N //
    (x p.1 : EuclideanSpace ℝ (Fin (d + 1))) = -(x p.2 : EuclideanSpace ℝ (Fin (d + 1)))}

private lemma tendsto_zonalDiscrepancyTerm_parity {d N : ℕ} (hd : 2 ≤ d) (hN : 1 ≤ N)
    {x : Fin N → SpherePt d} (hinj : Function.Injective x) :
    Tendsto (fun r : ℕ ↦ zonalDiscrepancyTerm x (2 * r)) atTop
        (𝓝 (1 / (N : ℝ) + (orderedAntipodalCount x : ℝ) / (N : ℝ) ^ 2)) ∧
      Tendsto (fun r : ℕ ↦ zonalDiscrepancyTerm x (2 * r + 1)) atTop
        (𝓝 (1 / (N : ℝ) - (orderedAntipodalCount x : ℝ) / (N : ℝ) ^ 2)) := by
  classical
  have hN_pos : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
  let S_diag : Finset (Fin N × Fin N) := Finset.univ.filter fun p ↦ p.1 = p.2
  let S_anti : Finset (Fin N × Fin N) := Finset.univ.filter fun p ↦
    (x p.1 : EuclideanSpace ℝ (Fin (d + 1))) = -(x p.2 : EuclideanSpace ℝ (Fin (d + 1)))
  let S_rem : Finset (Fin N × Fin N) := Finset.univ.filter fun p ↦
    p.1 ≠ p.2 ∧
      (x p.1 : EuclideanSpace ℝ (Fin (d + 1))) ≠ -(x p.2 : EuclideanSpace ℝ (Fin (d + 1)))
  have hdisj_da : Disjoint S_diag S_anti := by
    rw [Finset.disjoint_filter]
    intro p _ h1 h2
    rw [h1] at h2
    have hnorm := norm_eq_of_mem_sphere (x p.2)
    have hzero : (x p.2 : EuclideanSpace ℝ (Fin (d + 1))) = 0 := by
      ext i
      have hi := congrArg (fun v : EuclideanSpace ℝ (Fin (d + 1)) ↦ v.ofLp i) h2
      simp only [PiLp.neg_apply, PiLp.zero_apply] at hi ⊢
      linarith
    rw [hzero, norm_zero] at hnorm
    exact zero_ne_one hnorm
  have hdisj_dr : Disjoint (S_diag ∪ S_anti) S_rem := by
    rw [Finset.disjoint_left]
    intro p hp hr
    simp only [S_diag, S_anti, S_rem, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
      true_and] at hp hr
    rcases hp with h1 | h2
    · exact hr.1 h1
    · exact hr.2 h2
  have hunion : S_diag ∪ S_anti ∪ S_rem = Finset.univ := by
    ext p
    simp only [S_diag, S_anti, S_rem, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
      true_and, iff_true]
    tauto
  have hcard_diag : S_diag.card = N := by
    have heq : S_diag = Finset.univ.image (fun j : Fin N ↦ (j, j)) := by
      ext ⟨j, k⟩
      simp [S_diag, eq_comm]
    rw [heq, Finset.card_image_of_injective _ (fun a b h ↦ (Prod.mk.inj h).1),
      Finset.card_univ, Fintype.card_fin]
  have hcard_anti : S_anti.card = orderedAntipodalCount x := by
    dsimp only [orderedAntipodalCount, S_anti]
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hsplit_sum : ∀ m : ℕ,
      (∑ j : Fin N, ∑ k : Fin N,
          ⟪(x j : EuclideanSpace ℝ (Fin (d + 1))),
            (x k : EuclideanSpace ℝ (Fin (d + 1)))⟫ ^ m) =
        (N : ℝ) + (-1 : ℝ) ^ m * (orderedAntipodalCount x : ℝ) +
          ∑ p ∈ S_rem,
            ⟪(x p.1 : EuclideanSpace ℝ (Fin (d + 1))),
              (x p.2 : EuclideanSpace ℝ (Fin (d + 1)))⟫ ^ m := by
    intro m
    rw [← Fintype.sum_prod_type', ← hunion, Finset.sum_union hdisj_dr,
      Finset.sum_union hdisj_da]
    have hs1 : ∑ p ∈ S_diag,
        ⟪(x p.1 : EuclideanSpace ℝ (Fin (d + 1))),
          (x p.2 : EuclideanSpace ℝ (Fin (d + 1)))⟫ ^ m = (N : ℝ) := by
      have hc : ∀ p ∈ S_diag,
          ⟪(x p.1 : EuclideanSpace ℝ (Fin (d + 1))),
            (x p.2 : EuclideanSpace ℝ (Fin (d + 1)))⟫ ^ m = 1 := by
        intro p hp
        have h12 : p.1 = p.2 := (Finset.mem_filter.mp hp).2
        rw [h12, inner_self_spherePt, one_pow]
      rw [Finset.sum_congr rfl hc, Finset.sum_const, hcard_diag, nsmul_eq_mul, mul_one]
    have hs2 : ∑ p ∈ S_anti,
        ⟪(x p.1 : EuclideanSpace ℝ (Fin (d + 1))),
          (x p.2 : EuclideanSpace ℝ (Fin (d + 1)))⟫ ^ m =
        (-1 : ℝ) ^ m * (orderedAntipodalCount x : ℝ) := by
      have hc : ∀ p ∈ S_anti,
          ⟪(x p.1 : EuclideanSpace ℝ (Fin (d + 1))),
            (x p.2 : EuclideanSpace ℝ (Fin (d + 1)))⟫ ^ m = (-1 : ℝ) ^ m := by
        intro p hp
        have hneg : (x p.1 : EuclideanSpace ℝ (Fin (d + 1))) =
            -(x p.2 : EuclideanSpace ℝ (Fin (d + 1))) := (Finset.mem_filter.mp hp).2
        rw [hneg, inner_neg_left, inner_self_spherePt]
      rw [Finset.sum_congr rfl hc, Finset.sum_const, hcard_anti, nsmul_eq_mul, mul_comm]
    rw [hs1, hs2]
  have hrem_tendsto : Tendsto (fun m : ℕ ↦
      ∑ p ∈ S_rem,
        ⟪(x p.1 : EuclideanSpace ℝ (Fin (d + 1))),
          (x p.2 : EuclideanSpace ℝ (Fin (d + 1)))⟫ ^ m) atTop (𝓝 0) := by
    rw [show (0 : ℝ) = ∑ _p ∈ S_rem, (0 : ℝ) by simp]
    refine tendsto_finsetSum S_rem fun p hp ↦ ?_
    obtain ⟨_, hne_idx, hne_anti⟩ := Finset.mem_filter.mp hp
    refine tendsto_pow_atTop_nhds_zero_of_abs_lt_one (abs_lt.mpr ⟨?_, ?_⟩)
    · refine lt_of_le_of_ne (inner_mem_Icc_of_spherePt (x p.1) (x p.2)).1 fun heq ↦ hne_anti ?_
      have hadd_sq : ‖(x p.1 : EuclideanSpace ℝ (Fin (d + 1))) +
          (x p.2 : EuclideanSpace ℝ (Fin (d + 1)))‖ ^ 2 = 0 := by
        rw [norm_add_sq_real, norm_eq_of_mem_sphere (x p.1), norm_eq_of_mem_sphere (x p.2),
          ← heq]
        ring
      have hadd0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hadd_sq)
      exact eq_neg_iff_add_eq_zero.mpr hadd0
    · refine lt_of_le_of_ne (inner_mem_Icc_of_spherePt (x p.1) (x p.2)).2 fun heq ↦ hne_idx ?_
      have hsub_sq : ‖(x p.1 : EuclideanSpace ℝ (Fin (d + 1))) -
          (x p.2 : EuclideanSpace ℝ (Fin (d + 1)))‖ ^ 2 = 0 := by
        rw [norm_sub_sq_spherePt, heq]; ring
      have hsub0 := sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsub_sq))
      exact hinj (Subtype.ext hsub0)
  have hint_even_zero : Tendsto (fun r : ℕ ↦
      ∫ u : SpherePt d, ∫ v : SpherePt d,
        ⟪(u : EuclideanSpace ℝ (Fin (d + 1))),
          (v : EuclideanSpace ℝ (Fin (d + 1)))⟫ ^ (2 * r)
        ∂uniformSphere d ∂uniformSphere d) atTop (𝓝 0) := by
    let β_d : ℝ := Real.Gamma (((d : ℝ) + 1) / 2) / Real.Gamma (1 / 2)
    have hbd0 : Tendsto (fun r : ℕ ↦ β_d * (r : ℝ) ^ (-((d : ℝ) / 2))) atTop (𝓝 0) := by
      simpa using ((tendsto_rpow_neg_atTop (by positivity : 0 < (d : ℝ) / 2)).comp
        tendsto_natCast_atTop_atTop).const_mul β_d
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbd0
      (Eventually.of_forall fun r ↦ by
        rw [← zonalMomentEnergy_def]; exact zonalMomentEnergy_nonneg _ _) ?_
    filter_upwards [eventually_ge_atTop 1] with r hr
    have hr_pos : 0 < (r : ℝ) := Nat.cast_pos.mpr hr
    have hlt := (double_integral_inner_pow_even_lt (by omega : 1 ≤ d) hr).le
    rwa [Real.rpow_neg hr_pos.le, ← one_div]
  constructor
  · have hrem_even := hrem_tendsto.comp (tendsto_id.const_mul_atTop' two_pos)
    have h1 := ((tendsto_const_nhds (x := (N : ℝ) + (orderedAntipodalCount x : ℝ))).add
      hrem_even).const_mul (1 / (N : ℝ) ^ 2)
    have h2 := h1.sub hint_even_zero
    have hlim_eq : (1 / (N : ℝ) ^ 2) * ((N : ℝ) + (orderedAntipodalCount x : ℝ) + 0) - 0 =
        1 / (N : ℝ) + (orderedAntipodalCount x : ℝ) / (N : ℝ) ^ 2 := by
      field_simp [hN_pos.ne']
      ring
    rw [hlim_eq] at h2
    refine h2.congr' (Eventually.of_forall fun r ↦ ?_)
    dsimp only [Function.comp_apply, id_eq]
    rw [zonalDiscrepancyTerm_def, hsplit_sum (2 * r), Even.neg_one_pow ⟨r, by ring⟩, one_mul]
  · have hodd_map : Tendsto (fun r : ℕ ↦ 2 * r + 1) atTop atTop :=
      tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun r hr ↦ by omega⟩
    have hrem_odd := hrem_tendsto.comp hodd_map
    have h1 := ((tendsto_const_nhds (x := (N : ℝ) - (orderedAntipodalCount x : ℝ))).add
      hrem_odd).const_mul (1 / (N : ℝ) ^ 2)
    have hlim_eq : (1 / (N : ℝ) ^ 2) * ((N : ℝ) - (orderedAntipodalCount x : ℝ) + 0) =
        1 / (N : ℝ) - (orderedAntipodalCount x : ℝ) / (N : ℝ) ^ 2 := by
      field_simp [hN_pos.ne']
      ring
    rw [hlim_eq] at h1
    refine h1.congr' (Eventually.of_forall fun r ↦ ?_)
    dsimp only [Function.comp_apply, id_eq]
    rw [zonalDiscrepancyTerm_def, double_integral_inner_pow_odd ⟨r, rfl⟩, sub_zero,
      hsplit_sum (2 * r + 1), Odd.neg_one_pow ⟨r, rfl⟩, neg_one_mul, ← sub_eq_add_neg]

private theorem zonalDiscrepancyTerm_le_one {d N : ℕ} (hN : 1 ≤ N) (x : Fin N → SpherePt d)
    (m : ℕ) :
    zonalDiscrepancyTerm x m ≤ 1 := by
  have hN_pos : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
  rw [zonalDiscrepancyTerm_def, ← zonalMomentEnergy_def]
  have hnn := zonalMomentEnergy_nonneg m (uniformSphere d)
  have hle1 : (1 / (N : ℝ) ^ 2) *
      (∑ j : Fin N, ∑ k : Fin N,
        ⟪(x j : EuclideanSpace ℝ (Fin (d + 1))),
          (x k : EuclideanSpace ℝ (Fin (d + 1)))⟫ ^ m) ≤ 1 := by
    have hs : ∑ j : Fin N, ∑ k : Fin N,
        ⟪(x j : EuclideanSpace ℝ (Fin (d + 1))),
          (x k : EuclideanSpace ℝ (Fin (d + 1)))⟫ ^ m ≤ (N : ℝ) ^ 2 := by
      calc _ ≤ ∑ _j : Fin N, ∑ _k : Fin N, (1 : ℝ) :=
            Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun k _ ↦
              (le_abs_self _).trans (by
                rw [abs_pow]
                exact pow_le_one₀ (abs_nonneg _)
                  (abs_le.mpr (inner_mem_Icc_of_spherePt (x j) (x k))))
        _ = (N : ℝ) ^ 2 := by simp [sq]
    calc _ ≤ (1 / (N : ℝ) ^ 2) * (N : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_left hs (by positivity)
      _ = 1 := one_div_mul_cancel (pow_ne_zero 2 hN_pos.ne')
  linarith

/-- Exact limit inferior $\liminf_{m \to \infty} S(m) = \frac{1}{N} - \frac{2K}{N^2}$ for pairwise
distinct points on $\mathbb{S}^d$ ($d \ge 2$, $N \ge 1$, Section 5.4, line 1228). -/
theorem liminf_zonalDiscrepancyTerm_antipodal {d N : ℕ} (hd : 2 ≤ d) (hN : 1 ≤ N)
    {x : Fin N → SpherePt d} (hinj : Function.Injective x) :
    liminf (zonalDiscrepancyTerm x) atTop =
      1 / (N : ℝ) - (orderedAntipodalCount x : ℝ) / (N : ℝ) ^ 2 := by
  obtain ⟨heven, hodd⟩ := tendsto_zonalDiscrepancyTerm_parity hd hN hinj
  set L_odd : ℝ := 1 / (N : ℝ) - (orderedAntipodalCount x : ℝ) / (N : ℝ) ^ 2
  set L_even : ℝ := 1 / (N : ℝ) + (orderedAntipodalCount x : ℝ) / (N : ℝ) ^ 2
  have hle_L : L_odd ≤ L_even := by dsimp only [L_odd, L_even]; linarith [
    (by positivity : 0 ≤ (orderedAntipodalCount x : ℝ) / (N : ℝ) ^ 2)]
  have hbdd_below : IsBoundedUnder (· ≥ ·) atTop (zonalDiscrepancyTerm x) :=
    ⟨0, eventually_map.mpr (Eventually.of_forall fun m ↦
      empirical_inner_pow_sub_integral_nonneg hd hN x m)⟩
  have hbdd_above : IsBoundedUnder (· ≤ ·) atTop (zonalDiscrepancyTerm x) :=
    ⟨1, eventually_map.mpr (Eventually.of_forall (zonalDiscrepancyTerm_le_one hN x))⟩
  apply le_antisymm
  · have hodd_map : Tendsto (fun r : ℕ ↦ 2 * r + 1) atTop atTop :=
      tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun r hr ↦ by omega⟩
    have hsub_bdd : (map (fun r : ℕ ↦ 2 * r + 1) atTop).IsBoundedUnder (· ≤ ·)
        (zonalDiscrepancyTerm x) :=
      ⟨1, eventually_map.mpr (eventually_map.mpr (Eventually.of_forall fun r ↦
        zonalDiscrepancyTerm_le_one hN x (2 * r + 1)))⟩
    have hcomp := hodd_map.liminf_le_liminf_comp hsub_bdd.isCobounded_ge hbdd_below
    rw [Function.comp_def, hodd.liminf_eq] at hcomp
    exact hcomp
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨R₁, hR₁⟩ := eventually_atTop.mp (heven.eventually (Ici_mem_nhds (by linarith :
      L_odd - ε < L_even)))
    obtain ⟨R₂, hR₂⟩ := eventually_atTop.mp (hodd.eventually (Ici_mem_nhds (by linarith :
      L_odd - ε < L_odd)))
    have hev : ∀ᶠ m : ℕ in atTop, L_odd - ε ≤ zonalDiscrepancyTerm x m := by
      filter_upwards [eventually_ge_atTop (2 * max R₁ R₂ + 2)] with m hm
      rcases Nat.even_or_odd m with ⟨r, rfl⟩ | ⟨r, rfl⟩
      · rw [← two_mul]; exact hR₁ r (le_trans (le_max_left R₁ R₂) (by omega))
      · exact hR₂ r (le_trans (le_max_right R₁ R₂) (by omega))
    have hle := le_liminf_of_le hbdd_above.isCobounded_ge hev
    linarith

/-- Exact limit superior $\limsup_{m \to \infty} S(m) = \frac{1}{N} + \frac{2K}{N^2}$ for pairwise
distinct points on $\mathbb{S}^d$ ($d \ge 2$, $N \ge 1$, Section 5.4, line 1228). -/
theorem limsup_zonalDiscrepancyTerm_antipodal {d N : ℕ} (hd : 2 ≤ d) (hN : 1 ≤ N)
    {x : Fin N → SpherePt d} (hinj : Function.Injective x) :
    limsup (zonalDiscrepancyTerm x) atTop =
      1 / (N : ℝ) + (orderedAntipodalCount x : ℝ) / (N : ℝ) ^ 2 := by
  obtain ⟨heven, hodd⟩ := tendsto_zonalDiscrepancyTerm_parity hd hN hinj
  set L_odd : ℝ := 1 / (N : ℝ) - (orderedAntipodalCount x : ℝ) / (N : ℝ) ^ 2
  set L_even : ℝ := 1 / (N : ℝ) + (orderedAntipodalCount x : ℝ) / (N : ℝ) ^ 2
  have hle_L : L_odd ≤ L_even := by dsimp only [L_odd, L_even]; linarith [
    (by positivity : 0 ≤ (orderedAntipodalCount x : ℝ) / (N : ℝ) ^ 2)]
  have hbdd_below : IsBoundedUnder (· ≥ ·) atTop (zonalDiscrepancyTerm x) :=
    ⟨0, eventually_map.mpr (Eventually.of_forall fun m ↦
      empirical_inner_pow_sub_integral_nonneg hd hN x m)⟩
  have hbdd_above : IsBoundedUnder (· ≤ ·) atTop (zonalDiscrepancyTerm x) :=
    ⟨1, eventually_map.mpr (Eventually.of_forall (zonalDiscrepancyTerm_le_one hN x))⟩
  apply le_antisymm
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨R₁, hR₁⟩ := eventually_atTop.mp (heven.eventually (Iic_mem_nhds (by linarith :
      L_even < L_even + ε)))
    obtain ⟨R₂, hR₂⟩ := eventually_atTop.mp (hodd.eventually (Iic_mem_nhds (by linarith :
      L_odd < L_even + ε)))
    have hev : ∀ᶠ m : ℕ in atTop, zonalDiscrepancyTerm x m ≤ L_even + ε := by
      filter_upwards [eventually_ge_atTop (2 * max R₁ R₂ + 2)] with m hm
      rcases Nat.even_or_odd m with ⟨r, rfl⟩ | ⟨r, rfl⟩
      · rw [← two_mul]; exact hR₁ r (le_trans (le_max_left R₁ R₂) (by omega))
      · exact hR₂ r (le_trans (le_max_right R₁ R₂) (by omega))
    exact limsup_le_of_le hbdd_below.isCobounded_le hev
  · have heven_map : Tendsto (fun r : ℕ ↦ 2 * r) atTop atTop :=
      tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun r hr ↦ by omega⟩
    have hsub_bdd : (map (fun r : ℕ ↦ 2 * r) atTop).IsBoundedUnder (· ≥ ·)
        (zonalDiscrepancyTerm x) :=
      ⟨0, eventually_map.mpr (eventually_map.mpr (Eventually.of_forall fun r ↦
        empirical_inner_pow_sub_integral_nonneg hd hN x (2 * r)))⟩
    have hcomp := heven_map.limsup_comp_le_limsup hsub_bdd.isCobounded_le hbdd_above
    rw [Function.comp_def, heven.limsup_eq] at hcomp
    exact hcomp

/-! ### Section 4: Concrete joint non-vacuity witnesses on $\mathbb{S}^2$ -/

/-- Explicit antipodal 2-point configuration $((1,0,0), (-1,0,0))$ on $\mathbb{S}^2$. -/
def antipodalPairS2 : Fin 2 → SpherePt 2 :=
  ![⟨EuclideanSpace.single 0 1, by simp⟩, ⟨-EuclideanSpace.single 0 1, by simp⟩]

/-- Explicit orthonormal 3-point configuration $((1,0,0), (0,1,0), (0,0,1))$ on $\mathbb{S}^2$. -/
def orthoTripleS2 : Fin 3 → SpherePt 2 :=
  ![⟨EuclideanSpace.single 0 1, by simp⟩,
    ⟨EuclideanSpace.single 1 1, by simp⟩,
    ⟨EuclideanSpace.single 2 1, by simp⟩]

/-- Joint non-vacuity witness on $\mathbb{S}^2$ ($d = 2, N = 2$): `antipodalPairS2` is an injective
spherical $1$-design achieving the Proposition 4 frame-potential lower bound
$\ge \frac{1}{24\sqrt{2}}$, the uniform bound $c_2^* \cdot 2^{-3/4}$, and the antipodal oscillation
extremes $\liminf_{m \to \infty} S(m) = 0$ and $\limsup_{m \to \infty} S(m) = 1$. -/
theorem witness_antipodalPair_S2 :
    Function.Injective antipodalPairS2 ∧
      IsSphericalDesign 1 antipodalPairS2 ∧
      1 / (24 * Real.sqrt 2) ≤ (sphericalCapDiscrepancy antipodalPairS2) ^ 2 ∧
      (1 / Real.sqrt (6 * Real.sqrt (6 * Real.pi))) * (2 : ℝ) ^ (-(3 : ℝ) / 4) ≤
        sphericalCapDiscrepancy antipodalPairS2 ∧
      liminf (zonalDiscrepancyTerm antipodalPairS2) atTop = 0 ∧
      limsup (zonalDiscrepancyTerm antipodalPairS2) atTop = 1 := by
  have hinj2 : Function.Injective antipodalPairS2 := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · rfl
    · exfalso
      have h0 := congrArg (fun p : SpherePt 2 ↦ (p : EuclideanSpace ℝ (Fin 3)).ofLp 0) hij
      simp [antipodalPairS2] at h0
      linarith
    · exfalso
      have h0 := congrArg (fun p : SpherePt 2 ↦ (p : EuclideanSpace ℝ (Fin 3)).ofLp 0) hij
      simp [antipodalPairS2] at h0
      linarith
    · rfl
  have hcent2 : (1 / (2 : ℝ)) •
      (∑ j : Fin 2, (antipodalPairS2 j : EuclideanSpace ℝ (Fin 3))) = 0 := by
    rw [Fin.sum_univ_two]
    dsimp only [antipodalPairS2, Matrix.cons_val_zero, Matrix.cons_val_one]
    simp
  have hdes2 : IsSphericalDesign 1 antipodalPairS2 :=
    (centroid_eq_zero_iff_isSphericalDesign_one (by norm_num) (by norm_num) antipodalPairS2).mp
      hcent2
  have hprop4 := sphericalCapDiscrepancy_sq_ge_frame_potential (d := 2) (N := 2) le_rfl le_rfl
    antipodalPairS2
  have hfp2 : ∑ j : Fin 2, ∑ k : Fin 2,
      ⟪(antipodalPairS2 j : EuclideanSpace ℝ (Fin 3)),
        (antipodalPairS2 k : EuclideanSpace ℝ (Fin 3))⟫ ^ 2 = 4 := by
    simp [Fin.sum_univ_two, antipodalPairS2]
    norm_num
  rw [stolarskyConst_two, Nat.cast_ofNat, hfp2] at hprop4
  have hprop4_lhs : ((1 / 4 : ℝ) / (4 * Real.sqrt 2)) * ((1 / 2 ^ 2 : ℝ) * 4 - 1 / (2 + 1)) =
      1 / (24 * Real.sqrt 2) := by ring
  rw [hprop4_lhs] at hprop4
  have hunif := sphericalCapDiscrepancy_ge_uniformBoundConst (d := 2) (N := 2) le_rfl le_rfl
    antipodalPairS2
  rw [uniformBoundConst_two, Nat.cast_ofNat,
    show -(1 / 2 : ℝ) - 1 / (2 * 2) = -(3 : ℝ) / 4 by norm_num] at hunif
  have hanti_cnt : orderedAntipodalCount antipodalPairS2 = 2 := by
    classical
    dsimp only [orderedAntipodalCount]
    rw [Nat.card_eq_fintype_card]
    let S : Finset (Fin 2 × Fin 2) := {(0, 1), (1, 0)}
    have hmem : ∀ p : Fin 2 × Fin 2, p ∈ S ↔
        (antipodalPairS2 p.1 : EuclideanSpace ℝ (Fin 3)) =
          -(antipodalPairS2 p.2 : EuclideanSpace ℝ (Fin 3)) := by
      rintro ⟨i, j⟩
      fin_cases i <;> fin_cases j
      · constructor
        · simp [S]
        · intro h
          have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v.ofLp 0) h
          simp [antipodalPairS2] at h0
          linarith
      · constructor
        · intro _; simp [antipodalPairS2]
        · intro _; simp [S]
      · constructor
        · intro _; simp [antipodalPairS2]
        · intro _; simp [S]
      · constructor
        · simp [S]
        · intro h
          have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v.ofLp 0) h
          simp [antipodalPairS2] at h0
          linarith
    rw [Fintype.card_of_subtype S hmem]
    decide
  have hliminf := liminf_zonalDiscrepancyTerm_antipodal le_rfl (by norm_num) hinj2
  have hlimsup := limsup_zonalDiscrepancyTerm_antipodal le_rfl (by norm_num) hinj2
  rw [hanti_cnt, Nat.cast_ofNat] at hliminf hlimsup
  norm_num at hliminf hlimsup
  exact ⟨hinj2, hdes2, hprop4, hunif, hliminf, hlimsup⟩

/-- Joint non-vacuity witness on $\mathbb{S}^2$ ($d = 2, N = 3$): `orthoTripleS2` is pairwise
injective, satisfies $D_{\mathbb{L}_2, 0}^{\mathrm{C}}(\{\mathbf{x}_1, \mathbf{x}_2, \mathbf{x}_3\})
= D_{\mathbb{L}_2}^{\mathrm{C}}(\mathbf{x}_1, \mathbf{x}_2, \mathbf{x}_3)$, is not a spherical
$1$-design, and achieves the strictly positive Proposition 3 centroid lower bound
$\ge \frac{1}{2\sqrt{3\sqrt{2}}}$. -/
theorem witness_orthoTriple_S2 :
    Function.Injective orthoTripleS2 ∧
      hausdorffCapDiscrepancy 0 (Set.range orthoTripleS2) = sphericalCapDiscrepancy orthoTripleS2 ∧
      ¬IsSphericalDesign 1 orthoTripleS2 ∧
      1 / (2 * Real.sqrt (3 * Real.sqrt 2)) ≤ sphericalCapDiscrepancy orthoTripleS2 := by
  have hinj3 : Function.Injective orthoTripleS2 := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> first | rfl | (
      exfalso
      have h0 := congrArg (fun p : SpherePt 2 ↦ (p : EuclideanSpace ℝ (Fin 3)).ofLp 0) hij
      have h1 := congrArg (fun p : SpherePt 2 ↦ (p : EuclideanSpace ℝ (Fin 3)).ofLp 1) hij
      simp [orthoTripleS2] at h0 h1)
  have hcent3_norm : ‖(1 / (3 : ℝ)) •
      (∑ j : Fin 3, (orthoTripleS2 j : EuclideanSpace ℝ (Fin 3)))‖ = 1 / Real.sqrt 3 := by
    have hsq : ‖(1 / (3 : ℝ)) •
        (∑ j : Fin 3, (orthoTripleS2 j : EuclideanSpace ℝ (Fin 3)))‖ ^ 2 = 1 / 3 := by
      rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ sq_nonneg _),
        Fin.sum_univ_three, Fin.sum_univ_three]
      simp [orthoTripleS2]
      norm_num
    rw [← Real.sqrt_sq (norm_nonneg _), hsq, Real.sqrt_div zero_le_one, Real.sqrt_one]
  have hnot_des3 : ¬IsSphericalDesign 1 orthoTripleS2 := by
    intro hdes
    have hz := (centroid_eq_zero_iff_isSphericalDesign_one (by norm_num) (by norm_num)
      orthoTripleS2).mpr hdes
    rw [Nat.cast_ofNat] at hz
    rw [hz, norm_zero] at hcent3_norm
    exact (div_pos one_pos (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3))).ne hcent3_norm
  have hprop3 := sphericalCapDiscrepancy_ge_centroid (d := 2) (N := 3) le_rfl (by norm_num)
    orthoTripleS2
  rw [stolarskyConst_two, Nat.cast_ofNat, hcent3_norm] at hprop3
  have hprop3_lhs : Real.sqrt ((1 / 4 : ℝ) / Real.sqrt 2) * (1 / Real.sqrt 3) =
      1 / (2 * Real.sqrt (3 * Real.sqrt 2)) := by
    rw [show (1 / 4 : ℝ) / Real.sqrt 2 = 1 / (4 * Real.sqrt 2) by ring,
      Real.sqrt_div zero_le_one, Real.sqrt_one, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
      show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq two_pos.le],
      Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3)]
    ring
  rw [hprop3_lhs] at hprop3
  exact ⟨hinj3, hausdorffCapDiscrepancy_zero_range_eq (by norm_num) hinj3, hnot_des3, hprop3⟩

/-- Great-circle parametrization $\gamma(t) = (\cos(2\pi t), \sin(2\pi t), 0)$ on $\mathbb{S}^2$. -/
def equatorParamS2 (t : ℝ) : SpherePt 2 :=
  ⟨(WithLp.equiv 2 (Fin 3 → ℝ)).symm ![Real.cos (2 * Real.pi * t), Real.sin (2 * Real.pi * t), 0],
   by
     rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq]
     simp [Fin.sum_univ_three, Real.cos_sq_add_sin_sq]⟩

/-- Equator curve $\Gamma = \gamma([0, 1]) \subseteq \mathbb{S}^2$. -/
def equatorCurveS2 : Set (SpherePt 2) :=
  equatorParamS2 '' Icc (0 : ℝ) 1

/-- Joint continuum non-vacuity witness on $\mathbb{S}^2$ ($d = 2, s = 1$): the equator
`equatorCurveS2` is a genuine rectifiable curve of length $\ell(\Gamma) \ge 2 \ge 1$, Hausdorff
dimension $\dim_{\mathrm{H}}(\Gamma) = 1$, and lower Ahlfors–David regularity constant $a = 1 / 2$,
simultaneously inhabiting **Theorem 5** and **Corollary 6** with strictly positive spherical cap
discrepancy $D_{\mathbb{L}_2, 1}^{\mathrm{C}}(\Gamma) > 0$. -/
theorem witness_equatorCurve_S2 :
    IsRectifiableCurve equatorCurveS2 ∧
      2 ≤ curveLength equatorCurveS2 ∧
      dimH equatorCurveS2 = 1 ∧
      IsLowerAhlforsDavidRegular 1 (1 / 2) equatorCurveS2 ∧
      0 < hausdorffCapDiscrepancy 1 equatorCurveS2 := by
  let L_const : ℝ≥0 := ⟨4 * Real.pi, by positivity⟩
  have hlip : LipschitzWith L_const equatorParamS2 := by
    rw [lipschitzWith_iff_dist_le_mul]
    intro t s
    rw [Subtype.dist_eq, dist_eq_norm, Real.dist_eq, EuclideanSpace.norm_eq]
    have hc : |Real.cos (2 * Real.pi * t) - Real.cos (2 * Real.pi * s)| ≤
        2 * Real.pi * |t - s| := by
      calc |Real.cos (2 * Real.pi * t) - Real.cos (2 * Real.pi * s)|
          ≤ |2 * Real.pi * t - 2 * Real.pi * s| := Real.abs_cos_sub_cos_le _ _
        _ = 2 * Real.pi * |t - s| := by
            rw [← mul_sub, abs_mul, abs_of_pos (by positivity)]
    have hs : |Real.sin (2 * Real.pi * t) - Real.sin (2 * Real.pi * s)| ≤
        2 * Real.pi * |t - s| := by
      calc |Real.sin (2 * Real.pi * t) - Real.sin (2 * Real.pi * s)|
          ≤ |2 * Real.pi * t - 2 * Real.pi * s| := Real.abs_sin_sub_sin_le _ _
        _ = 2 * Real.pi * |t - s| := by
            rw [← mul_sub, abs_mul, abs_of_pos (by positivity)]
    have hsum_sq : ∑ i : Fin 3,
        ‖((equatorParamS2 t : EuclideanSpace ℝ (Fin 3)) -
          (equatorParamS2 s : EuclideanSpace ℝ (Fin 3))).ofLp i‖ ^ 2 ≤
        (4 * Real.pi * |t - s|) ^ 2 := by
      suffices (Real.cos (2 * Real.pi * t) - Real.cos (2 * Real.pi * s)) ^ 2 +
          (Real.sin (2 * Real.pi * t) - Real.sin (2 * Real.pi * s)) ^ 2 ≤
          (4 * Real.pi * |t - s|) ^ 2 by
        simpa [Fin.sum_univ_three, equatorParamS2] using this
      have h1 : (Real.cos (2 * Real.pi * t) - Real.cos (2 * Real.pi * s)) ^ 2 ≤
          (2 * Real.pi * |t - s|) ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) hc 2
      have h2 : (Real.sin (2 * Real.pi * t) - Real.sin (2 * Real.pi * s)) ^ 2 ≤
          (2 * Real.pi * |t - s|) ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) hs 2
      nlinarith [sq_nonneg (Real.pi * |t - s|)]
    calc Real.sqrt (∑ i : Fin 3,
            ‖((equatorParamS2 t : EuclideanSpace ℝ (Fin 3)) -
              (equatorParamS2 s : EuclideanSpace ℝ (Fin 3))).ofLp i‖ ^ 2)
        ≤ Real.sqrt ((4 * Real.pi * |t - s|) ^ 2) := Real.sqrt_le_sqrt hsum_sq
      _ = 4 * Real.pi * |t - s| := Real.sqrt_sq (by positivity)
      _ = (L_const : ℝ) * |t - s| := rfl
  have hvar_lt : eVariationOn equatorParamS2 (Icc (0 : ℝ) 1) < ⊤ := by
    have hvar_le : eVariationOn equatorParamS2 (Icc (0 : ℝ) 1) ≤ (L_const : ℝ≥0∞) := by
      refine iSup_le fun ⟨n, ⟨u, hu_mono, hu_mem⟩⟩ ↦ ?_
      have hstep : ∀ i ∈ Finset.range n,
          edist (equatorParamS2 (u (i + 1))) (equatorParamS2 (u i)) ≤
            (L_const : ℝ≥0∞) * ENNReal.ofReal (u (i + 1) - u i) := by
        intro i _
        refine (hlip (u (i + 1)) (u i)).trans ?_
        rw [edist_dist, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (hu_mono (Nat.le_succ i)))]
      calc ∑ i ∈ Finset.range n, edist (equatorParamS2 (u (i + 1))) (equatorParamS2 (u i))
          ≤ ∑ i ∈ Finset.range n, (L_const : ℝ≥0∞) * ENNReal.ofReal (u (i + 1) - u i) :=
            Finset.sum_le_sum hstep
        _ = (L_const : ℝ≥0∞) * ∑ i ∈ Finset.range n, ENNReal.ofReal (u (i + 1) - u i) :=
            (Finset.mul_sum _ _ _).symm
        _ = (L_const : ℝ≥0∞) * ENNReal.ofReal (u n - u 0) := by
            congr 1
            rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ sub_nonneg.mpr (hu_mono (Nat.le_succ i))),
              Finset.sum_range_sub (fun i ↦ u i)]
        _ ≤ (L_const : ℝ≥0∞) * 1 := by
            refine mul_le_mul_of_nonneg_left ?_ zero_le
            rw [← ENNReal.ofReal_one]
            exact ENNReal.ofReal_le_ofReal (by linarith [(hu_mem n).2, (hu_mem 0).1])
        _ = (L_const : ℝ≥0∞) := mul_one _
    exact hvar_le.trans_lt ENNReal.coe_lt_top
  have hrect : IsRectifiableCurve equatorCurveS2 :=
    isRectifiableCurve_iff.mpr ⟨equatorParamS2, hlip.continuous.continuousOn, hvar_lt, rfl⟩
  have hlen_ge_two : 2 ≤ curveLength equatorCurveS2 := by
    have hfin : μH[1] equatorCurveS2 ≠ ⊤ :=
      ((hausdorffMeasure_one_le_eVariationOn hlip.continuous.continuousOn).trans_lt hvar_lt).ne
    let p₀ := equatorParamS2 0
    let p₁ := equatorParamS2 (1 / 2)
    have hp₀ : p₀ ∈ equatorCurveS2 := ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩
    have hp₁ : p₁ ∈ equatorCurveS2 := ⟨1 / 2, ⟨by norm_num, by norm_num⟩, rfl⟩
    have hdist_two : dist p₁ p₀ = 2 := by
      dsimp only [p₀, p₁, equatorParamS2]
      rw [Subtype.dist_eq, dist_eq_norm, EuclideanSpace.norm_eq, Fin.sum_univ_three]
      suffices Real.sqrt ((Real.cos (2 * Real.pi * (2 : ℝ)⁻¹) - 1) ^ 2 +
          Real.sin (2 * Real.pi * (2 : ℝ)⁻¹) ^ 2) = 2 by
        simpa using this
      rw [show 2 * Real.pi * (2 : ℝ)⁻¹ = Real.pi by ring, Real.cos_pi, Real.sin_pi]
      norm_num
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq two_pos.le]
    have hconn : IsConnected ((fun z : SpherePt 2 ↦ dist z p₀) '' equatorCurveS2) :=
      ((isConnected_Icc zero_le_one).image equatorParamS2 hlip.continuous.continuousOn).image _
        (LipschitzWith.dist_left p₀).continuous.continuousOn
    have hIcc_sub : Icc (0 : ℝ) 2 ⊆ (fun z : SpherePt 2 ↦ dist z p₀) '' equatorCurveS2 := by
      rw [← hdist_two]
      exact hconn.Icc_subset ⟨p₀, hp₀, dist_self p₀⟩ ⟨p₁, hp₁, rfl⟩
    have hlip_meas := (LipschitzWith.dist_left p₀).hausdorffMeasure_image_le zero_le_one
      equatorCurveS2
    simp only [ENNReal.coe_one, ENNReal.one_rpow, one_mul, hausdorffMeasure_real] at hlip_meas
    have h2_le : ENNReal.ofReal 2 ≤ μH[1] equatorCurveS2 := by
      calc ENNReal.ofReal 2 = volume (Icc (0 : ℝ) 2) := by rw [Real.volume_Icc, sub_zero]
        _ ≤ volume ((fun z : SpherePt 2 ↦ dist z p₀) '' equatorCurveS2) := measure_mono hIcc_sub
        _ ≤ μH[1] equatorCurveS2 := hlip_meas
    rw [curveLength_def, measureReal_def]
    have htr := ENNReal.toReal_mono hfin h2_le
    rwa [ENNReal.toReal_ofReal two_pos.le] at htr
  have hlen1 : 1 ≤ curveLength equatorCurveS2 := by linarith
  have h1_real : 1 ≤ μH[1].real equatorCurveS2 := by rwa [← curveLength_def]
  obtain ⟨_, _, hdim⟩ := dimH_eq_of_one_le_hausdorffMeasure_real zero_le_one h1_real
  rw [ENNReal.ofReal_one] at hdim
  have hadr := isRectifiableCurve_isLowerAhlforsDavidRegular hrect hlen1
  obtain ⟨c, hc_pos, hc_bound⟩ := curve_hausdorffCapDiscrepancy_lower_bound (d := 2) le_rfl
  have hpos_disc : 0 < hausdorffCapDiscrepancy 1 equatorCurveS2 :=
    lt_of_lt_of_le (mul_pos hc_pos (Real.rpow_pos_of_pos (by linarith) _))
      (hc_bound equatorCurveS2 hrect hlen1)
  exact ⟨hrect, hlen_ge_two, hdim, hadr, hpos_disc⟩

end Papers.arxiv_2502_15984
