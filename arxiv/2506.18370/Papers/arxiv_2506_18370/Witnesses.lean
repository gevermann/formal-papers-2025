module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Víctor J. Maciá, "Galton-Watson
   processes, simple varieties of trees and Khinchin families", arXiv:2506.18370,
   https://arxiv.org/abs/2506.18370. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_18370.UniformConditioning
public import Mathlib.Combinatorics.Enumerative.Catalan.Basic

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.RingTheory.PowerSeries.Catalan

/-!
# Concrete Benchmarks, Non-Vacuity Witnesses, and Small-n Counterexample

This module formalizes the concrete Section 1 examples (`main.tex:142-158`), non-vacuity and
separation witnesses across $\mathcal{K}$, $\mathcal{K}^\star$, $\mathcal{K}_s$, boundary ratio
regimes, and uniform conditioning, and the small-$n$ congruence-positivity counterexample
(`main.tex:950, 975`) of `arXiv:2506.18370` (Víctor J. Maciá, *"Galton-Watson processes,
simple varieties of trees and Khinchin families"*):

1. **Cayley / Poisson benchmark (`ψ = PowerSeries.exp ℝ`, `main.tex:149-155`)**: membership in
   $\mathcal{K}^\star$ (`inKhinchinStarClass_exp`), apex $\tau = 1$ (`apex_exp`), critical radius
   $\rho = e^{-1}$ (`rho_exp`), Poisson mass formula (`khinchinLaw_exp_real_singleton`),
   explicit Cayley-tree extinction series
   $q(t) = \sum_{k=0}^\infty \frac{(k+1)^k t^k}{(k+1)! e^{(k+1)t}}$ (`extinctionProb_exp_eq_tsum`),
   and the phase transition at $t = 1$ (`extinctionProb_exp_eq_one_of_le_one`,
   `extinctionProb_exp_lt_one_of_one_lt`).
2. **Catalan / geometric plane-tree benchmark (`ψ = ∑ X^n`, `main.tex:142`)**: `geometricSeries`,
   membership in $\mathcal{K}^\star$ (`inKhinchinStarClass_geometricSeries`), $\tau = 1/2$
   (`apex_geometricSeries`), $\rho = 1/4$ (`rho_geometricSeries`), Catalan coefficients
   $A_{n+1} = C_n$ (`coeff_succ_lagrangeSolution_geometricSeries`), and exact extinction
   formula $q(t) = 1$ on $[0, 1/2]$ and $q(t) = (1 - t) / t$ on $(1/2, 1)$
   (`extinctionProb_geometricSeries_eq_one`, `extinctionProb_geometricSeries_of_gt`).
3. **Non-vacuity and separation witnesses**: $\mathcal{K}^\star$ vs.
   $\mathcal{K} \setminus \mathcal{K}^\star$ (`exists_inKhinchinStarClass_and_not_star`),
   $\mathcal{K}_s$ witness `lagrangeSolution (PowerSeries.exp ℝ)`, $Q_\psi = 2$ periodicity
   witness `1 + X ^ 2`, infinite-radius bounded ratio witness `1 + X`
   (`bounded_atTop_one_add_X_witness`), finite-radius bounded ratio witness `telescopingSeries`
   (`bounded_finite_radius_witness`), and uniform conditioning witness
   `cond_finiteTreesOfSize_exp_witness`.
4. **Small-$n$ congruence-positivity counterexample (`main.tex:950, 975`)**: for
   `erratumSeries = 1 + X ^ 2 + X ^ 3 ∈ K`, `coeffPeriod = 1` so `2 ≡ 1 [MOD 1]`, yet
   $A_2 = 0$ (`coeff_two_lagrangeSolution_erratumSeries`), witnessing that
   `n ≡ 1 [MOD Q_ψ]` does not force `A_n ≠ 0` for all `n ≥ 1`
   (`not_forall_modEq_coeff_lagrangeSolution_ne_zero`) and showing
   $\mathbf{P}(|T_1| = 2) = 0$ (`parametricGWTreeMeasure_erratumSeries_two`).

## Main declarations

- `Papers.arxiv_2506_18370.inKhinchinStarClass_exp`,
  `Papers.arxiv_2506_18370.apex_exp`, `Papers.arxiv_2506_18370.rho_exp`,
  `Papers.arxiv_2506_18370.khinchinLaw_exp_real_singleton`,
  `Papers.arxiv_2506_18370.extinctionProb_exp_eq_tsum`,
  `Papers.arxiv_2506_18370.extinctionProb_exp_eq_one_of_le_one`,
  `Papers.arxiv_2506_18370.extinctionProb_exp_lt_one_of_one_lt`
- `Papers.arxiv_2506_18370.geometricSeries`,
  `Papers.arxiv_2506_18370.inKhinchinStarClass_geometricSeries`,
  `Papers.arxiv_2506_18370.apex_geometricSeries`,
  `Papers.arxiv_2506_18370.rho_geometricSeries`,
  `Papers.arxiv_2506_18370.coeff_succ_lagrangeSolution_geometricSeries`,
  `Papers.arxiv_2506_18370.card_finsetRootedOrderedTrees_succ`,
  `Papers.arxiv_2506_18370.extinctionProb_geometricSeries_eq_one`,
  `Papers.arxiv_2506_18370.extinctionProb_geometricSeries_of_gt`
- `Papers.arxiv_2506_18370.exists_inKhinchinStarClass_and_not_star`,
  `Papers.arxiv_2506_18370.inKhinchinShiftedClass_lagrangeSolution_exp`,
  `Papers.arxiv_2506_18370.coeffPeriod_one_add_X_sq_witness`,
  `Papers.arxiv_2506_18370.bounded_atTop_one_add_X_witness`,
  `Papers.arxiv_2506_18370.telescopingSeries`,
  `Papers.arxiv_2506_18370.bounded_finite_radius_witness`,
  `Papers.arxiv_2506_18370.cond_finiteTreesOfSize_exp_witness`
- `Papers.arxiv_2506_18370.erratumSeries`,
  `Papers.arxiv_2506_18370.inKhinchinClass_erratumSeries`,
  `Papers.arxiv_2506_18370.coeffPeriod_erratumSeries`,
  `Papers.arxiv_2506_18370.coeff_two_lagrangeSolution_erratumSeries`,
  `Papers.arxiv_2506_18370.exists_modEq_coeff_lagrangeSolution_eq_zero`,
  `Papers.arxiv_2506_18370.not_forall_modEq_coeff_lagrangeSolution_ne_zero`,
  `Papers.arxiv_2506_18370.parametricGWTreeMeasure_erratumSeries_two`

## Source correspondence

- Section 1 (`main.tex:142-158`): Cayley/Poisson and
  Catalan/plane-tree benchmarks.
- Section 6.3 (`main.tex:815-830`): boundary ratio witnesses
  `bounded_atTop_one_add_X_witness` and `bounded_finite_radius_witness`.
- Section 6.4 (`main.tex:950, 967-994`): uniform conditioning
  witness `cond_finiteTreesOfSize_exp_witness` and small-$n$ congruence-positivity counterexample
  `erratumSeries`.

## Formalization notes

- Section 6.4 (`main.tex:950, 975`) remarks that restricting $n \ge 1$ to $n \equiv 1 \pmod{Q_\psi}$
  ensures $A_n \neq 0$; `erratumSeries` (`1 + X ^ 2 + X ^ 3`) witnesses $A_2 = 0$ despite
  $2 \equiv 1 \pmod{1}$, while sharp positivity (`0 < coeff n (lagrangeSolution ψ)`) and
  asymptotic congruence positivity (`eventually_coeff_lagrangeSolution_pos_of_modEq`) are
  established in `SimpleVarieties.lean` and `UniformConditioning.lean`.
-/

public section

open Filter MeasureTheory PowerSeries ProbabilityTheory Set
open scoped ENNReal NNReal PowerSeries ProbabilityTheory Topology

namespace Papers.arxiv_2506_18370

/-! ### Cayley / Poisson Benchmark (`ψ = exp`) -/

section PoissonCayley

private lemma radius_exp_real : (PowerSeries.exp ℝ).radius = ⊤ :=
  radius_eq_top_iff.mpr isEntire_exp_real

/-- `PowerSeries.exp ℝ` belongs to $\mathcal{K}$. -/
theorem inKhinchinClass_exp : InKhinchinClass (PowerSeries.exp ℝ) := by
  rw [inKhinchinClass_def]
  refine ⟨inferInstance, ?_, ?_, 1, le_rfl, ?_⟩
  · rw [radius_exp_real]; simp
  · simp
  · simp

/-- `PowerSeries.exp ℝ` belongs to $\mathcal{K}^\star$ (`main.tex:149-155`). -/
theorem inKhinchinStarClass_exp : InKhinchinStarClass (PowerSeries.exp ℝ) := by
  rw [inKhinchinStarClass_iff_existsUnique_apex]
  refine ⟨inKhinchinClass_exp, 1, ⟨one_pos, ?_, tiltedMean_exp_real 1⟩, ?_⟩
  · rw [radius_exp_real]; exact ENNReal.ofReal_lt_top
  · intro τ ⟨_, _, hmean⟩
    rwa [tiltedMean_exp_real] at hmean

/-- The apex of `PowerSeries.exp ℝ` is $\tau = 1$ (`main.tex:153`). -/
theorem apex_exp : apex (PowerSeries.exp ℝ) = 1 := by
  refine (eq_apex_of_tiltedMean_eq inKhinchinStarClass_exp one_pos ?_
    (tiltedMean_exp_real 1)).symm
  rw [radius_exp_real]
  exact ENNReal.ofReal_lt_top

/-- The critical Lagrange radius of `PowerSeries.exp ℝ` is $\rho = e^{-1}$ (`main.tex:153`). -/
theorem rho_exp : rho (PowerSeries.exp ℝ) = Real.exp (-1) := by
  rw [rho_def, apex_exp, evalAt_exp_real 1, Real.exp_neg, one_div]

/-- For $t \ge 0$, `khinchinLaw (PowerSeries.exp ℝ) t` is the $\mathrm{Poisson}(t)$ distribution
(`main.tex:149`). -/
theorem khinchinLaw_exp_real_singleton {t : ℝ} (ht0 : 0 ≤ t) (n : ℕ) :
    (khinchinLaw (PowerSeries.exp ℝ) t).real {n} =
      Real.exp (-t) * t ^ n / (n.factorial : ℝ) := by
  have htR : ENNReal.ofReal t < (PowerSeries.exp ℝ).radius := by
    rw [radius_exp_real]; exact ENNReal.ofReal_lt_top
  rw [khinchinLaw_real_singleton inKhinchinClass_exp ht0 htR n, evalAt_exp_real,
    coeff_exp, Real.exp_neg]
  simp only [eq_ratCast, Rat.cast_div, Rat.cast_one, Rat.cast_natCast]
  ring

/-- Cayley tree formula: $A_{n+1} = (n + 1)^n / (n + 1)!$ for `PowerSeries.exp ℝ`. -/
theorem coeff_succ_lagrangeSolution_exp (n : ℕ) :
    coeff (n + 1) (lagrangeSolution (PowerSeries.exp ℝ)) =
      ((n + 1 : ℝ) ^ n) / ((n + 1).factorial : ℝ) := by
  rw [coeff_lagrangeSolution_of_pos inKhinchinClass_exp.isUnit_constantCoeff (Nat.succ_pos n),
    Nat.succ_sub_one, exp_pow_eq_rescale_exp, coeff_rescale, coeff_exp, Nat.succ_eq_add_one,
    Nat.factorial_succ]
  simp only [eq_ratCast, Rat.cast_div, Rat.cast_one, Rat.cast_natCast, Nat.cast_add,
    Nat.cast_one, Nat.cast_mul]
  have h1 : (n : ℝ) + 1 ≠ 0 := by positivity
  have h2 : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  field_simp [h1, h2]

/-- Explicit Poisson–Cayley extinction series (`main.tex:151`): for $t > 0$,
$q(t) = \sum_{k=0}^\infty \frac{(k+1)^k t^k}{(k+1)! e^{(k+1)t}}$. -/
theorem extinctionProb_exp_eq_tsum {t : ℝ} (ht0 : 0 < t) :
    extinctionProb (PowerSeries.exp ℝ) t =
      ∑' k : ℕ, ((k + 1 : ℝ) ^ k * t ^ k) /
        (((k + 1).factorial : ℝ) * Real.exp ((k + 1 : ℕ) * t)) := by
  have htR : ENNReal.ofReal t < (PowerSeries.exp ℝ).radius := by
    rw [radius_exp_real]; exact ENNReal.ofReal_lt_top
  rw [extinctionProb_eq_tsum inKhinchinClass_exp ht0 htR]
  refine tsum_congr fun k ↦ ?_
  rw [coeff_succ_lagrangeSolution_exp, evalAt_exp_real, ← Real.exp_nat_mul]
  ring

/-- Almost-sure extinction $q(t) = 1$ for $\mathrm{Poisson}(t)$ offspring when $0 \le t \le 1$
(`main.tex:153`). -/
theorem extinctionProb_exp_eq_one_of_le_one {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    extinctionProb (PowerSeries.exp ℝ) t = 1 :=
  extinctionProb_eq_one_of_le_apex inKhinchinStarClass_exp ht0 (apex_exp ▸ ht1)

/-- Positive survival probability $q(t) < 1$ for $\mathrm{Poisson}(t)$ offspring when $1 < t$
(`main.tex:153`). -/
theorem extinctionProb_exp_lt_one_of_one_lt {t : ℝ} (ht1 : 1 < t) :
    extinctionProb (PowerSeries.exp ℝ) t < 1 := by
  refine extinctionProb_lt_one_of_apex_lt inKhinchinStarClass_exp (apex_exp ▸ ht1) ?_
  rw [radius_exp_real]
  exact ENNReal.ofReal_lt_top

end PoissonCayley

/-! ### Catalan / Geometric Plane-Tree Benchmark (`ψ = 1 / (1 - X)`) -/

section CatalanGeometric

/-- Generating power series $\psi(z) = \sum_{n=0}^\infty z^n = (1 - z)^{-1}$ of rooted plane trees
(`main.tex:142`). -/
noncomputable def geometricSeries : ℝ⟦X⟧ :=
  PowerSeries.mk fun _ ↦ (1 : ℝ)

/-- Definitional unfolding of `geometricSeries`. -/
theorem geometricSeries_def : geometricSeries = PowerSeries.mk fun _ ↦ (1 : ℝ) := by
  rw [geometricSeries]

/-- Coefficient formula $[X^n] \psi = 1$ for `geometricSeries`. -/
@[simp]
theorem coeff_geometricSeries (n : ℕ) : coeff n geometricSeries = 1 := by
  rw [geometricSeries_def, coeff_mk]

private lemma one_sub_X_mul_geometricSeries : (1 - X) * geometricSeries = 1 := by
  ext n
  rw [sub_mul, one_mul, map_sub, coeff_one]
  cases n with
  | zero => simp
  | succ k => simp [coeff_succ_X_mul]

/-- The radius of convergence of `geometricSeries` is `1`. -/
theorem radius_geometricSeries : geometricSeries.radius = 1 := by
  refine le_antisymm ?_ ?_
  · rw [radius_def]
    refine iSup₂_le fun r hr ↦ ?_
    by_contra hgt
    push Not at hgt
    have hr_gt : (1 : ℝ≥0) < r := ENNReal.coe_lt_coe.mp hgt
    have hr1 : (1 : ℝ) ≤ (r : ℝ) := NNReal.one_le_coe.mpr hr_gt.le
    rw [isRestricted_iff'] at hr
    have hge : ∀ n : ℕ, 1 ≤ ‖coeff n geometricSeries‖ * (r : ℝ) ^ n := fun n ↦ by
      rw [coeff_geometricSeries, norm_one, one_mul]
      exact one_le_pow₀ hr1
    have hlim := le_of_tendsto_of_tendsto' tendsto_const_nhds hr hge
    linarith
  · rw [radius_def]
    refine ENNReal.le_of_forall_nnreal_lt fun r hr ↦ ?_
    have hr1 : (r : ℝ) < 1 := NNReal.coe_lt_one.mpr (ENNReal.coe_lt_coe.mp hr)
    have hres : geometricSeries.IsRestricted (r : ℝ) := by
      rw [isRestricted_iff']
      have heq : (fun n : ℕ ↦ ‖coeff n geometricSeries‖ * (r : ℝ) ^ n) =
          fun n : ℕ ↦ (r : ℝ) ^ n := by
        ext n
        rw [coeff_geometricSeries, norm_one, one_mul]
      rw [heq]
      exact tendsto_pow_atTop_nhds_zero_of_lt_one r.coe_nonneg hr1
    exact le_iSup₂ (f := fun (s : ℝ≥0) (_ : geometricSeries.IsRestricted s) ↦ (s : ℝ≥0∞)) r hres

/-- Membership of `geometricSeries` in $\mathcal{K}$. -/
theorem inKhinchinClass_geometricSeries : InKhinchinClass geometricSeries := by
  rw [inKhinchinClass_def]
  refine ⟨?_, ?_, ?_, 1, le_rfl, ?_⟩
  · rw [hasNonnegCoeffs_iff]
    intro n
    simp
  · rw [radius_geometricSeries]; exact zero_lt_one
  · simp
  · simp

/-- Exact evaluation $\psi(t) = (1 - t)^{-1}$ of `geometricSeries` on $(-1, 1)$. -/
theorem evalAt_geometricSeries {t : ℝ} (ht : |t| < 1) :
    geometricSeries.evalAt t = (1 - t)⁻¹ := by
  have hsum : HasSum (fun n : ℕ ↦ coeff n geometricSeries • t ^ n) (1 - t)⁻¹ := by
    simpa only [coeff_geometricSeries, smul_eq_mul, one_mul] using hasSum_geometric_of_abs_lt_one ht
  rw [evalAt_def, hsum.tsum_eq]

private lemma tiltedMean_geometricSeries {t : ℝ} (ht : |t| < 1) :
    geometricSeries.tiltedMean t = t / (1 - t) := by
  have hdisc : geometricSeries.OnOpenDisc 1 :=
    onOpenDisc_of_ofReal_le_radius (by rw [radius_geometricSeries, ENNReal.ofReal_one])
  have hderiv1 : HasDerivAt geometricSeries.evalAt ((d⁄dX geometricSeries).evalAt t) t :=
    hdisc.hasDerivAt_evalAt ht
  have h1t : 1 - t ≠ 0 := sub_ne_zero.mpr (abs_lt.mp ht).2.ne'
  have hderiv2 : HasDerivAt (fun x : ℝ ↦ (1 - x)⁻¹) ((1 - t) ^ 2)⁻¹ t := by
    have hsub : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) t := (hasDerivAt_id t).const_sub 1
    convert hsub.inv h1t using 1
    ring
  have hev : geometricSeries.evalAt =ᶠ[𝓝 t] fun x : ℝ ↦ (1 - x)⁻¹ := by
    filter_upwards [Metric.isOpen_ball.mem_nhds (by rwa [Metric.mem_ball, dist_zero_right,
      Real.norm_eq_abs] : t ∈ Metric.ball (0 : ℝ) 1)] with x hx
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hx
    exact evalAt_geometricSeries hx
  have hdeq : (d⁄dX geometricSeries).evalAt t = ((1 - t) ^ 2)⁻¹ :=
    hderiv1.unique (hderiv2.congr_of_eventuallyEq hev)
  rw [tiltedMean_def, hdeq, evalAt_geometricSeries ht]
  field_simp [h1t]

/-- Membership of `geometricSeries` in $\mathcal{K}^\star$ (`main.tex:142`). -/
theorem inKhinchinStarClass_geometricSeries : InKhinchinStarClass geometricSeries := by
  rw [inKhinchinStarClass_iff_existsUnique_apex]
  have hhalf : ENNReal.ofReal (1 / 2 : ℝ) < geometricSeries.radius := by
    rw [radius_geometricSeries, ← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff one_pos).mpr (by norm_num)
  refine ⟨inKhinchinClass_geometricSeries, 1 / 2, ⟨by norm_num, hhalf, ?_⟩, ?_⟩
  · rw [tiltedMean_geometricSeries (by norm_num)]
    norm_num
  · intro τ ⟨hτ0, hτR, hmean⟩
    have hτ1 : τ < 1 := by
      rw [radius_geometricSeries, ← ENNReal.ofReal_one] at hτR
      exact (ENNReal.ofReal_lt_ofReal_iff one_pos).mp hτR
    have hτ_abs : |τ| < 1 := by rwa [abs_of_pos hτ0]
    rw [tiltedMean_geometricSeries hτ_abs] at hmean
    have h1τ : 1 - τ ≠ 0 := by linarith
    have heq := (div_eq_one_iff_eq h1τ).mp hmean
    linarith

/-- The apex of `geometricSeries` is $\tau = 1/2$. -/
theorem apex_geometricSeries : apex geometricSeries = 1 / 2 := by
  have hhalf : ENNReal.ofReal (1 / 2 : ℝ) < geometricSeries.radius := by
    rw [radius_geometricSeries, ← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff one_pos).mpr (by norm_num)
  refine (eq_apex_of_tiltedMean_eq inKhinchinStarClass_geometricSeries (by norm_num) hhalf ?_).symm
  rw [tiltedMean_geometricSeries (by norm_num)]
  norm_num

/-- The critical Lagrange radius of `geometricSeries` is $\rho = 1/4$. -/
theorem rho_geometricSeries : rho geometricSeries = 1 / 4 := by
  rw [rho_def, apex_geometricSeries, evalAt_geometricSeries (by norm_num)]
  norm_num

/-- Catalan formula for plane trees (`main.tex:142`): for `geometricSeries`,
$[X^{n+1}] g = C_n = \frac{1}{n+1} \binom{2n}{n}$. -/
theorem coeff_succ_lagrangeSolution_geometricSeries (n : ℕ) :
    coeff (n + 1) (lagrangeSolution geometricSeries) = (catalan n : ℝ) := by
  let C : ℝ⟦X⟧ := PowerSeries.catalanSeries.map (algebraMap ℕ ℝ)
  have hC_eq : C ^ 2 * X + 1 = C := by
    have hnat := congrArg (PowerSeries.map (algebraMap ℕ ℝ)) catalanSeries_sq_mul_X_add_one
    simpa [C] using hnat
  let g : ℝ⟦X⟧ := X * C
  have hinv_C : C * (1 - g) = 1 := by
    calc C * (1 - g) = C - C ^ 2 * X := by dsimp only [g]; ring
      _ = 1 := by linear_combination -hC_eq
  have hg_subst : HasSubst g := HasSubst.of_constantCoeff_zero' (by simp [g])
  have h1_subst : (1 - X : ℝ⟦X⟧).subst g = 1 - g := by
    rw [← coe_substAlgHom hg_subst, map_sub, map_one, substAlgHom_X]
  have hmul_subst : (1 - g) * geometricSeries.subst g = 1 := by
    calc (1 - g) * geometricSeries.subst g
        = (substAlgHom hg_subst (1 - X : ℝ⟦X⟧)) * (substAlgHom hg_subst geometricSeries) := by
          rw [coe_substAlgHom hg_subst, h1_subst]
      _ = substAlgHom hg_subst ((1 - X) * geometricSeries) := by rw [← map_mul]
      _ = 1 := by rw [one_sub_X_mul_geometricSeries, map_one]
  have hsubst_eq : geometricSeries.subst g = C := by
    calc geometricSeries.subst g = C * (1 - g) * geometricSeries.subst g := by rw [hinv_C, one_mul]
      _ = C * ((1 - g) * geometricSeries.subst g) := by ring
      _ = C * 1 := by rw [hmul_subst]
      _ = C := mul_one C
  have hg_sol : g = lagrangeSolution geometricSeries := by
    rw [eq_lagrangeSolution_iff inKhinchinClass_geometricSeries.isUnit_constantCoeff, hsubst_eq]
  rw [← hg_sol]
  simp [g, C, coeff_succ_X_mul]

/-- Rooted plane tree enumeration (`main.tex:142`): the number of rooted plane trees with
`n + 1` vertices equals the `n`-th Catalan number `catalan n`. -/
theorem card_finsetRootedOrderedTrees_succ (n : ℕ) :
    (finsetRootedOrderedTrees (n + 1)).card = catalan n := by
  have hsum := coeff_lagrangeSolution_eq_sum_treeWeight
    inKhinchinClass_geometricSeries.isUnit_constantCoeff (n + 1)
  have hwt : ∑ V ∈ finsetRootedOrderedTrees (n + 1), treeWeight geometricSeries V =
      ((finsetRootedOrderedTrees (n + 1)).card : ℝ) := by
    have h1 : ∀ V ∈ finsetRootedOrderedTrees (n + 1), treeWeight geometricSeries V = 1 :=
      fun V _ ↦ by
        rw [treeWeight_def, orderedTreeWeight_def]
        exact Finset.prod_eq_one fun u _ ↦ coeff_geometricSeries _
    rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [coeff_succ_lagrangeSolution_geometricSeries, hwt] at hsum
  exact Nat.cast_injective hsum.symm

/-- Extinction probability $q(t) = 1$ for the geometric plane-tree process when
$0 \le t \le 1/2$. -/
theorem extinctionProb_geometricSeries_eq_one {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2) :
    extinctionProb geometricSeries t = 1 :=
  extinctionProb_eq_one_of_le_apex inKhinchinStarClass_geometricSeries ht0
    (apex_geometricSeries ▸ ht1)

/-- Exact extinction probability $q(t) = (1 - t) / t$ for the geometric plane-tree process
when $1/2 < t < 1$. -/
theorem extinctionProb_geometricSeries_of_gt {t : ℝ} (ht1 : 1 / 2 < t) (ht2 : t < 1) :
    extinctionProb geometricSeries t = (1 - t) / t := by
  have ht0 : 0 < t := by linarith
  have htR : ENNReal.ofReal t < geometricSeries.radius := by
    rw [radius_geometricSeries, ← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff one_pos).mpr ht2
  set q : ℝ := extinctionProb geometricSeries t
  have hq_lt : q < 1 :=
    extinctionProb_lt_one_of_apex_lt inKhinchinStarClass_geometricSeries
      (apex_geometricSeries ▸ ht1) htR
  have hq_nn : 0 ≤ q := extinctionProb_nonneg geometricSeries t
  have hfp := evalAt_mul_extinctionProb_eq inKhinchinClass_geometricSeries ht0.le htR
  have ht_abs : |t| < 1 := by rwa [abs_of_pos ht0]
  have htq_abs : |t * q| < 1 := by
    rw [abs_of_nonneg (mul_nonneg ht0.le hq_nn)]
    exact (mul_le_of_le_one_right ht0.le hq_lt.le).trans_lt ht2
  change geometricSeries.evalAt (t * q) = q * geometricSeries.evalAt t at hfp
  rw [evalAt_geometricSeries htq_abs, evalAt_geometricSeries ht_abs] at hfp
  have h1t : 1 - t ≠ 0 := by linarith
  have h1tq : 1 - t * q ≠ 0 := by
    have : t * q < 1 := (mul_le_of_le_one_right ht0.le hq_lt.le).trans_lt ht2
    linarith
  have hquad : (q - 1) * (t * q - (1 - t)) = 0 := by
    have hmul : 1 - t = q * (1 - t * q) := by
      have := congrArg (fun x ↦ x * (1 - t) * (1 - t * q)) hfp
      field_simp [h1t, h1tq] at this
      exact this
    linarith
  rcases mul_eq_zero.mp hquad with hq1 | hqt
  · exact absurd (sub_eq_zero.mp hq1) hq_lt.ne
  · exact eq_div_of_mul_eq ht0.ne' (by linarith)

end CatalanGeometric

/-! ### Non-Vacuity and Separation Witnesses -/

section NonVacuity

/-- Membership of `(1 + X : ℝ⟦X⟧)` in $\mathcal{K} \setminus \mathcal{K}^\star$. -/
theorem inKhinchinClass_one_add_X_and_not_star :
    InKhinchinClass (1 + X : ℝ⟦X⟧) ∧ ¬ InKhinchinStarClass (1 + X : ℝ⟦X⟧) := by
  have hpoly : (1 + X : ℝ⟦X⟧) = ((1 + Polynomial.X : Polynomial ℝ) : ℝ⟦X⟧) := by simp
  have hrad : (1 + X : ℝ⟦X⟧).radius = ⊤ := by rw [hpoly, radius_coe]
  have hk : InKhinchinClass (1 + X : ℝ⟦X⟧) := by
    rw [inKhinchinClass_def]
    refine ⟨?_, ?_, by simp, 1, le_rfl, by simp⟩
    · rw [hasNonnegCoeffs_iff]
      intro n
      rcases n with _ | _ | n <;> simp [coeff_X]
    · rw [hrad]; simp
  refine ⟨hk, fun hstar ↦ ?_⟩
  have hlt := tiltedMean_and_radius_lagrangeSeries_one_add_X.1 (apex (1 + X : ℝ⟦X⟧))
    (apex_pos hstar).le
  linarith [tiltedMean_apex hstar]

/-- Separation witness: both $\mathcal{K}^\star$ and $\mathcal{K} \setminus \mathcal{K}^\star$
are nonempty (`PowerSeries.exp ℝ` and `1 + X`). -/
theorem exists_inKhinchinStarClass_and_not_star :
    ∃ f g : ℝ⟦X⟧, InKhinchinStarClass f ∧ InKhinchinClass g ∧ ¬ InKhinchinStarClass g :=
  ⟨PowerSeries.exp ℝ, 1 + X, inKhinchinStarClass_exp,
    inKhinchinClass_one_add_X_and_not_star.1, inKhinchinClass_one_add_X_and_not_star.2⟩

/-- Non-vacuity witness for `InKhinchinShiftedClass`: `lagrangeSolution (PowerSeries.exp ℝ)`. -/
theorem inKhinchinShiftedClass_lagrangeSolution_exp :
    InKhinchinShiftedClass (lagrangeSolution (PowerSeries.exp ℝ)) :=
  inKhinchinShiftedClass_lagrangeSolution inKhinchinClass_exp

/-- Periodic $\mathcal{K}^\star$ witness with $Q_\psi = 2$: `(1 + X ^ 2 : ℝ⟦X⟧)`. -/
theorem coeffPeriod_one_add_X_sq_witness :
    InKhinchinStarClass (1 + X ^ 2 : ℝ⟦X⟧) ∧ (1 + X ^ 2 : ℝ⟦X⟧).coeffPeriod = 2 := by
  have hpoly : (1 + X ^ 2 : ℝ⟦X⟧) = ((1 + Polynomial.X ^ 2 : Polynomial ℝ) : ℝ⟦X⟧) := by simp
  have hrad : (1 + X ^ 2 : ℝ⟦X⟧).radius = ⊤ := by rw [hpoly, radius_coe]
  have hk : InKhinchinClass (1 + X ^ 2 : ℝ⟦X⟧) := by
    rw [inKhinchinClass_def]
    refine ⟨?_, ?_, by simp, 2, by omega, by simp⟩
    · rw [hasNonnegCoeffs_iff]
      intro n
      rcases n with _ | _ | _ | n <;> simp [coeff_X_pow]
    · rw [hrad]; simp
  have hder : d⁄dX (1 + X ^ 2 : ℝ⟦X⟧) =
      (((2 : Polynomial ℝ) * Polynomial.X : Polynomial ℝ) : ℝ⟦X⟧) := by
    rw [hpoly, derivative_coe]
    congr 1
    simp
    norm_num
  have hmean : (1 + X ^ 2 : ℝ⟦X⟧).tiltedMean 1 = 1 := by
    rw [tiltedMean_def, hder, hpoly, evalAt_coe, evalAt_coe]
    norm_num
  have hstar : InKhinchinStarClass (1 + X ^ 2 : ℝ⟦X⟧) := by
    rw [inKhinchinStarClass_iff_existsUnique_apex]
    refine ⟨hk, 1, ⟨one_pos, hrad ▸ ENNReal.ofReal_lt_top, hmean⟩, fun τ ⟨hτ0, hτR, hτm⟩ ↦ ?_⟩
    exact hk.strictMonoOn_tiltedMean.injOn ⟨hτ0.le, hτR⟩
      ⟨zero_le_one, hrad ▸ ENNReal.ofReal_lt_top⟩ (hτm.trans hmean.symm)
  exact ⟨hstar, coeffPeriod_one_add_X_sq⟩

/-- Joint non-vacuity witness for the infinite-radius bounded ratio regime
(`deg_eq_one_and_extinctionProb_eq_one_of_bounded_atTop`): `1 + X ∈ K` has radius `⊤` and
`(1 + X).evalAt t / t ≤ 2` eventually as `t → ∞`. -/
theorem bounded_atTop_one_add_X_witness :
    InKhinchinClass (1 + X : ℝ⟦X⟧) ∧ (1 + X : ℝ⟦X⟧).radius = ⊤ ∧
      (∃ C : ℝ, ∀ᶠ t : ℝ in nhdsLT (1 + X : ℝ⟦X⟧).radius,
        (1 + X : ℝ⟦X⟧).evalAt t / t ≤ C) := by
  have hpoly : (1 + X : ℝ⟦X⟧) = ((1 + Polynomial.X : Polynomial ℝ) : ℝ⟦X⟧) := by simp
  have hrad : (1 + X : ℝ⟦X⟧).radius = ⊤ := by rw [hpoly, radius_coe]
  refine ⟨inKhinchinClass_one_add_X_and_not_star.1, hrad, 2, ?_⟩
  rw [hrad, nhdsLT_top]
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht1
  have ht0 : 0 < t := lt_of_lt_of_le one_pos ht1
  have heval : (1 + X : ℝ⟦X⟧).evalAt t = 1 + t := by
    rw [hpoly, evalAt_coe]
    simp
  rw [heval, div_le_iff₀ ht0]
  linarith

/-- Telescoping generating power series $\psi(z) = \sum_{n=0}^\infty \frac{z^n}{(n+1)(n+2)}$
with radius of convergence $1$ and finite boundary value $\psi(1) = 1$. -/
noncomputable def telescopingSeries : ℝ⟦X⟧ :=
  PowerSeries.mk fun n : ℕ ↦ (1 : ℝ) / (((n : ℝ) + 1) * ((n : ℝ) + 2))

/-- Definitional unfolding of `telescopingSeries`. -/
theorem telescopingSeries_def :
    telescopingSeries = PowerSeries.mk fun n : ℕ ↦ (1 : ℝ) / (((n : ℝ) + 1) * ((n : ℝ) + 2)) := by
  rw [telescopingSeries]

/-- Coefficient formula $[X^n] \psi = \frac{1}{(n+1)(n+2)}$ for `telescopingSeries`. -/
@[simp]
theorem coeff_telescopingSeries (n : ℕ) :
    coeff n telescopingSeries = (1 : ℝ) / (((n : ℝ) + 1) * ((n : ℝ) + 2)) := by
  rw [telescopingSeries_def, coeff_mk]

private lemma radius_telescopingSeries : telescopingSeries.radius = 1 := by
  refine le_antisymm ?_ ?_
  · rw [radius_def]
    refine iSup₂_le fun r hr ↦ ?_
    by_contra hgt
    push Not at hgt
    have hr_gt : (1 : ℝ≥0) < r := ENNReal.coe_lt_coe.mp hgt
    have hr1 : (1 : ℝ) < (r : ℝ) := NNReal.one_lt_coe.mpr hr_gt
    rw [isRestricted_iff'] at hr
    have hpow_lim : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 2) ^ 2 / (r : ℝ) ^ n) atTop (𝓝 0) := by
      have h2 := tendsto_pow_const_div_const_pow_of_one_lt 2 hr1
      have h1 := tendsto_pow_const_div_const_pow_of_one_lt 1 hr1
      have h0 := tendsto_pow_const_div_const_pow_of_one_lt 0 hr1
      have hcomb : Tendsto (fun n : ℕ ↦
          (n : ℝ) ^ 2 / (r : ℝ) ^ n + 4 * ((n : ℝ) ^ 1 / (r : ℝ) ^ n) +
            4 * ((n : ℝ) ^ 0 / (r : ℝ) ^ n)) atTop (𝓝 0) := by
        simpa using (h2.add (h1.const_mul 4)).add (h0.const_mul 4)
      refine hcomb.congr fun n ↦ ?_
      ring
    have hzero : (1 : ℝ) ≤ 0 := by
      have hprod : Tendsto (fun n : ℕ ↦
          (((n : ℝ) + 2) ^ 2 / (r : ℝ) ^ n) * (‖coeff n telescopingSeries‖ * (r : ℝ) ^ n))
          atTop (𝓝 0) := by
        simpa using hpow_lim.mul hr
      refine ge_of_tendsto hprod ?_
      filter_upwards [Filter.eventually_ge_atTop 0] with n _
      rw [coeff_telescopingSeries, Real.norm_of_nonneg (by positivity)]
      have hn1 : (n : ℝ) + 1 ≤ (n : ℝ) + 2 := by linarith
      have hrn : (r : ℝ) ^ n ≠ 0 := pow_ne_zero n (by linarith)
      have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have hn2_pos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
      calc
        (1 : ℝ) = ((n : ℝ) + 1) / ((n : ℝ) + 1) := (div_self hn1_pos.ne').symm
        _ ≤ ((n : ℝ) + 2) / ((n : ℝ) + 1) := div_le_div_of_nonneg_right hn1 hn1_pos.le
        _ = (((n : ℝ) + 2) ^ 2 / (r : ℝ) ^ n) *
              ((1 / (((n : ℝ) + 1) * ((n : ℝ) + 2))) * (r : ℝ) ^ n) := by
            field_simp [hrn, hn1_pos.ne', hn2_pos.ne']
    linarith
  · rw [radius_def]
    refine ENNReal.le_of_forall_nnreal_lt fun r hr ↦ ?_
    have hr1 : (r : ℝ) < 1 := NNReal.coe_lt_one.mpr (ENNReal.coe_lt_coe.mp hr)
    have hres : telescopingSeries.IsRestricted (r : ℝ) := by
      rw [isRestricted_iff']
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (tendsto_pow_atTop_nhds_zero_of_lt_one r.coe_nonneg hr1) (fun n ↦ by positivity)
        fun n ↦ ?_
      rw [coeff_telescopingSeries, Real.norm_of_nonneg (by positivity)]
      have hden : (1 : ℝ) ≤ ((n : ℝ) + 1) * ((n : ℝ) + 2) := by
        have h1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith
        have h2 : (1 : ℝ) ≤ (n : ℝ) + 2 := by linarith
        nlinarith
      exact mul_le_of_le_one_left (pow_nonneg r.coe_nonneg n)
        (div_le_one_of_le₀ hden (by positivity))
    exact le_iSup₂ (f := fun (s : ℝ≥0) (_ : telescopingSeries.IsRestricted s) ↦ (s : ℝ≥0∞)) r hres

private lemma sum_range_telescopingSeries_le (N : ℕ) :
    ∑ k ∈ Finset.range N, coeff k telescopingSeries ≤ 1 := by
  have hterm : ∀ k : ℕ,
      coeff k telescopingSeries = (1 : ℝ) / ((k : ℝ) + 1) - (1 : ℝ) / ((k : ℝ) + 2) := fun k ↦ by
    rw [coeff_telescopingSeries]
    have h1 : (k : ℝ) + 1 ≠ 0 := by positivity
    have h2 : (k : ℝ) + 2 ≠ 0 := by positivity
    field_simp [h1, h2]
    ring
  simp_rw [hterm]
  have htel := Finset.sum_range_sub' (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1)) N
  have hshift : (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1) - (1 : ℝ) / (((k + 1 : ℕ) : ℝ) + 1)) =
      fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1) - (1 : ℝ) / ((k : ℝ) + 2) := by
    ext k
    push_cast
    ring
  rw [← hshift, htel]
  have hnonneg : (0 : ℝ) ≤ 1 / ((N : ℝ) + 1) := by positivity
  linarith

/-- Joint non-vacuity witness for the finite-radius bounded ratio regime
(`tendsto_extinctionProb_nhdsLT_of_radius_lt_top_of_bounded` and
`tendsto_evalAt_nhdsLT_of_radius_lt_top_of_bounded`): `telescopingSeries ∈ K` has finite radius
`1 < ⊤` and satisfies `telescopingSeries.evalAt t / t ≤ 2` eventually as `t ↑ 1`. -/
theorem bounded_finite_radius_witness :
    InKhinchinClass telescopingSeries ∧ telescopingSeries.radius < ⊤ ∧
      ∃ C : ℝ, ∀ᶠ t : ℝ in nhdsLT telescopingSeries.radius,
        telescopingSeries.evalAt t / t ≤ C := by
  have hk : InKhinchinClass telescopingSeries := by
    rw [inKhinchinClass_def]
    refine ⟨?_, ?_, ?_, 1, le_rfl, ?_⟩
    · rw [hasNonnegCoeffs_iff]
      intro n
      rw [coeff_telescopingSeries]
      positivity
    · rw [radius_telescopingSeries]; exact zero_lt_one
    · rw [coeff_telescopingSeries]; norm_num
    · rw [coeff_telescopingSeries]; norm_num
  have hfin : telescopingSeries.radius < ⊤ := by
    rw [radius_telescopingSeries]
    exact ENNReal.one_lt_top
  refine ⟨hk, hfin, 2, ?_⟩
  rw [radius_telescopingSeries, ← ENNReal.ofReal_one, nhdsLT_ofReal one_pos]
  filter_upwards [Ioo_mem_nhdsLT (by norm_num : (1 / 2 : ℝ) < 1)] with t ⟨ht_half, ht1⟩
  have ht0 : 0 < t := by linarith
  have ht_rad : ENNReal.ofReal t < telescopingSeries.radius := by
    rw [radius_telescopingSeries, ← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff one_pos).mpr ht1
  have hsum_t : Summable fun n : ℕ ↦ coeff n telescopingSeries * t ^ n :=
    hk.summable_of_lt_radius ht0.le ht_rad
  have heval_le : telescopingSeries.evalAt t ≤ 1 := by
    rw [evalAt_def]
    simp only [smul_eq_mul]
    refine Real.tsum_le_of_sum_range_le
      (fun n ↦ mul_nonneg (hk.hasNonnegCoeffs.coeff_nonneg n) (pow_nonneg ht0.le n)) fun N ↦ ?_
    calc
      ∑ k ∈ Finset.range N, coeff k telescopingSeries * t ^ k
          ≤ ∑ k ∈ Finset.range N, coeff k telescopingSeries := by
            refine Finset.sum_le_sum fun k _ ↦ ?_
            exact mul_le_of_le_one_right (hk.hasNonnegCoeffs.coeff_nonneg k)
              (pow_le_one₀ ht0.le ht1.le)
      _ ≤ 1 := sum_range_telescopingSeries_le N
  rw [div_le_iff₀ ht0]
  linarith

/-- Joint non-vacuity witness for uniform conditioning on tree size
(`cond_finiteTreesOfSize_real` at `ψ = PowerSeries.exp ℝ`, `t = 2`, `n = 2`,
`R = finiteTreesOfSize 2`). -/
theorem cond_finiteTreesOfSize_exp_witness :
    InKhinchinClass (PowerSeries.exp ℝ) ∧ (0 : ℝ) < 2 ∧
      ENNReal.ofReal (2 : ℝ) < (PowerSeries.exp ℝ).radius ∧ (1 : ℕ) ≤ 2 ∧
      0 < coeff 2 (lagrangeSolution (PowerSeries.exp ℝ)) ∧
      ((parametricGWTreeMeasure (PowerSeries.exp ℝ) 2)[|finiteTreesOfSize 2]).real
        (finiteTreesOfSize 2) = 1 := by
  have h2R : ENNReal.ofReal (2 : ℝ) < (PowerSeries.exp ℝ).radius := by
    rw [radius_exp_real]
    exact ENNReal.ofReal_lt_top
  have hA2 : 0 < coeff 2 (lagrangeSolution (PowerSeries.exp ℝ)) := by
    rw [coeff_succ_lagrangeSolution_exp 1]
    norm_num
  refine ⟨inKhinchinClass_exp, by norm_num, h2R, by omega, hA2, ?_⟩
  rw [cond_finiteTreesOfSize_real inKhinchinClass_exp (by norm_num) h2R (finiteTreesOfSize 2)
    (by omega) hA2]
  have hsub : subclassWeightSum (PowerSeries.exp ℝ) (finiteTreesOfSize 2) 2 =
      coeff 2 (lagrangeSolution (PowerSeries.exp ℝ)) := by
    have h1 := subclassWeightSum_inter_finiteTreesOfSize (PowerSeries.exp ℝ) Set.univ 2
    rw [Set.univ_inter] at h1
    rw [h1, subclassWeightSum_univ inKhinchinClass_exp.isUnit_constantCoeff 2]
  rw [hsub, div_self hA2.ne']

end NonVacuity

/-! ### Small-n Congruence-Positivity Counterexample (`main.tex:950, 975`) -/

section CongruenceCounterexample

/-- Polynomial counterexample $\psi(z) = 1 + z^2 + z^3$ to the small-$n$ congruence
positivity remark at `main.tex:950, 975`. -/
noncomputable def erratumSeries : ℝ⟦X⟧ :=
  1 + X ^ 2 + X ^ 3

/-- Definitional unfolding of `erratumSeries`. -/
theorem erratumSeries_def : erratumSeries = 1 + X ^ 2 + X ^ 3 := by
  rw [erratumSeries]

private lemma erratumSeries_eq_coe :
    erratumSeries = ((1 + Polynomial.X ^ 2 + Polynomial.X ^ 3 : Polynomial ℝ) : ℝ⟦X⟧) := by
  simp [erratumSeries]

/-- Membership of `erratumSeries` in $\mathcal{K}$. -/
theorem inKhinchinClass_erratumSeries : InKhinchinClass erratumSeries := by
  rw [inKhinchinClass_def]
  refine ⟨?_, ?_, ?_, 2, by omega, ?_⟩
  · rw [hasNonnegCoeffs_iff]
    intro n
    rw [erratumSeries_def]
    rcases n with _ | _ | _ | _ | n <;> simp [coeff_X_pow]
  · rw [erratumSeries_eq_coe, radius_coe]; simp
  · simp [erratumSeries]
  · simp [erratumSeries]

/-- The coefficient period of `erratumSeries` is $Q_\psi = \gcd(2, 3) = 1$. -/
theorem coeffPeriod_erratumSeries : erratumSeries.coeffPeriod = 1 := by
  have hd2 : erratumSeries.coeffPeriod ∣ 2 :=
    coeffPeriod_dvd_of_coeff_ne_zero erratumSeries (by omega) (by simp [erratumSeries])
  have hd3 : erratumSeries.coeffPeriod ∣ 3 :=
    coeffPeriod_dvd_of_coeff_ne_zero erratumSeries (by omega) (by simp [erratumSeries])
  have h1 : erratumSeries.coeffPeriod ∣ 1 := by
    have hsub := Nat.dvd_sub hd3 hd2
    simpa using hsub
  exact Nat.dvd_one.mp h1

/-- Vanishing of $A_2 = [X^2] g$ for `erratumSeries` (`main.tex:950, 975`). -/
theorem coeff_two_lagrangeSolution_erratumSeries :
    coeff 2 (lagrangeSolution erratumSeries) = 0 := by
  rw [coeff_lagrangeSolution_eq_sum_treeWeight inKhinchinClass_erratumSeries.isUnit_constantCoeff 2,
    finsetRootedOrderedTrees_two, Finset.sum_singleton, treeWeight_def, orderedTreeWeight_def]
  have hnil : ([] : List ℕ) ∈ ({[], [0]} : Finset (List ℕ)) := by simp
  have h1 : treeOffspringCount ({[], [0]} : Finset (List ℕ)) [] = 1 := by
    have hch : treeChildIndices ({[], [0]} : Finset (List ℕ)) [] = {0} := by
      ext j
      simp [mem_treeChildIndices_iff]
    rw [treeOffspringCount_apply, hch, Finset.card_singleton]
  have h0 : coeff 1 erratumSeries = 0 := by simp [erratumSeries]
  exact Finset.prod_eq_zero hnil (by rw [h1, h0])

/-- **Small-$n$ congruence-positivity counterexample (`main.tex:950, 975`)**: there exists
$\psi \in \mathcal{K}$ and $n \ge 1$ satisfying $n \equiv 1 \pmod{Q_\psi}$ with $A_n = 0$
(witnessed by `erratumSeries` at `n = 2`). -/
theorem exists_modEq_coeff_lagrangeSolution_eq_zero :
    ∃ ψ : ℝ⟦X⟧, InKhinchinClass ψ ∧
      ∃ n : ℕ, 1 ≤ n ∧ n ≡ 1 [MOD ψ.coeffPeriod] ∧ coeff n (lagrangeSolution ψ) = 0 :=
  ⟨erratumSeries, inKhinchinClass_erratumSeries, 2, by omega,
    by rw [coeffPeriod_erratumSeries]; exact Nat.modEq_one,
    coeff_two_lagrangeSolution_erratumSeries⟩

/-- Negation form of the literal claim at `main.tex:950, 975`: `n ≡ 1 [MOD Q_ψ]` does not imply
`A_n ≠ 0` for all `n ≥ 1`. -/
theorem not_forall_modEq_coeff_lagrangeSolution_ne_zero :
    ¬ ∀ ψ : ℝ⟦X⟧, InKhinchinClass ψ → ∀ n : ℕ, 1 ≤ n → n ≡ 1 [MOD ψ.coeffPeriod] →
      coeff n (lagrangeSolution ψ) ≠ 0 := by
  intro hall
  obtain ⟨ψ, hψ, n, hn, hmod, h0⟩ := exists_modEq_coeff_lagrangeSolution_eq_zero
  exact hall ψ hψ n hn hmod h0

/-- Conditioning breakdown at `n = 2` for `erratumSeries` (`main.tex:950, 975`): although
`finiteTreesOfSize 2` is nonempty, `parametricGWTreeMeasure erratumSeries 1 (finiteTreesOfSize 2)
= 0`, so the conditioned measure `[|finiteTreesOfSize 2]` vanishes and gives `0 ≠ 1` on
`finiteTreesOfSize 2`. -/
theorem parametricGWTreeMeasure_erratumSeries_two :
    (parametricGWTreeMeasure erratumSeries 1) (finiteTreesOfSize 2) = 0 ∧
      ((parametricGWTreeMeasure erratumSeries 1)[|finiteTreesOfSize 2]) = 0 ∧
      (finiteTreesOfSize 2).Nonempty ∧
      ((parametricGWTreeMeasure erratumSeries 1)[|finiteTreesOfSize 2]).real
        (finiteTreesOfSize 2) ≠ 1 := by
  have h1R : ENNReal.ofReal (1 : ℝ) < erratumSeries.radius := by
    rw [erratumSeries_eq_coe, radius_coe]; exact ENNReal.ofReal_lt_top
  have hreal0 : (parametricGWTreeMeasure erratumSeries 1).real (finiteTreesOfSize 2) = 0 := by
    rw [parametricGWTreeMeasure_real_finiteTreesOfSize inKhinchinClass_erratumSeries one_pos h1R
      (by omega), coeff_two_lagrangeSolution_erratumSeries, zero_mul, zero_div]
  have hmeas0 : (parametricGWTreeMeasure erratumSeries 1) (finiteTreesOfSize 2) = 0 := by
    rw [Measure.real] at hreal0
    exact (ENNReal.toReal_eq_zero_iff _).mp hreal0 |>.resolve_right (measure_ne_top _ _)
  have hcond0 : ((parametricGWTreeMeasure erratumSeries 1)[|finiteTreesOfSize 2]) = 0 :=
    cond_eq_zero_of_meas_eq_zero hmeas0
  have hVmem : ({[], [0]} : Finset (List ℕ)) ∈ finsetRootedOrderedTrees 2 := by
    rw [finsetRootedOrderedTrees_two]
    exact Finset.mem_singleton_self _
  obtain ⟨ha, _, hcard⟩ := planeTreeOfFinset_spec 2 ⟨{[], [0]}, hVmem⟩
  have hne : (finiteTreesOfSize 2).Nonempty :=
    ⟨planeTreeOfFinset 2 ⟨{[], [0]}, hVmem⟩, mem_finiteTreesOfSize_iff.mpr ⟨ha, hcard⟩⟩
  refine ⟨hmeas0, hcond0, hne, ?_⟩
  rw [hcond0]
  simp

end CongruenceCounterexample

end Papers.arxiv_2506_18370
