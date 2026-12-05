module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhonghua Li, Zhenlu Wang, "Interpolated
   multiple $t$-values of general level with fixed weight, depth and height", arXiv:2504.14599,
   https://arxiv.org/abs/2504.14599. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.MultipleZeta.IteratedIntegral
public import Papers.arxiv_2504_14599.Convergence

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Finset.SDiff
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic
import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-!
# Derivative Equations and Iterated Integral Representation of $\mathcal{L}_{N,a}^r$

This module establishes the shift-coefficient recurrences, the derivative equations Eq. (2.1),
the iterated integral representation of the interpolated level-$N$ multiple $t$-polylogarithm
$\mathcal{L}_{N,a}^r(\mathbf{k}; z)$, and the fixed-weight-depth-height derivative equations
Eqs. (2.2) and (2.3) from Zhonghua Li and Zhenlu Wang (`arXiv:2504.14599`, Section 2).

## Main declarations

* `interpTLogShiftCoeff_cons_cons`, `interpTLogShiftCoeff_succ_head`,
  `interpTLogShiftCoeff_one_cons`: shift-coefficient recurrences.
* `hasDerivAt_interpolatedMultipleTLog_head_gt_one`,
  `hasDerivAt_interpolatedMultipleTLog_head_one_cons`,
  `hasDerivAt_interpolatedMultipleTLog_singleton_one`: Eq. (2.1).
* `tLogForms`, `tLogForms_length`, `tLogForms_reverse_getElem`,
  `interpolatedMultipleTLog_eq_iteratedIntegral`: differential-form list matching the piecewise
  integrands $f_i(z)$ and the iterated integral representation via `MultipleZeta.iteratedIntegral`.
* `hasDerivAt_sumInterpolatedTLog₀`, `hasDerivAt_sumInterpolatedTLog_sub_sumInterpolatedTLog₀`:
  Eqs. (2.2) and (2.3) for fixed weight, depth, and height.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2504.14599`), Section 2
(lines 223–264).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2504_14599

open Finset Filter Topology

/-! ### 1. Shift-Coefficient Recurrences and Eq. (2.1) -/

private lemma sum_range_list_map_sum {α : Type*} (l : List α) (f : α → ℕ → ℂ) (q : ℕ) :
    (∑ j ∈ Finset.range q, (l.map fun p ↦ f p j).sum) =
      (l.map fun p ↦ ∑ j ∈ Finset.range q, f p j).sum := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib, ih]

/-- Recursive expansion of `interpTLogShiftCoeff` on indices of depth at least $2$. -/
theorem interpTLogShiftCoeff_cons_cons (N a : ℕ) (r : ℂ) (k₁ k₂ : ℕ) (rest : List ℕ) (q : ℕ) :
    interpTLogShiftCoeff N a r (k₁ :: k₂ :: rest) q =
      (1 / (((q * N + a : ℕ) : ℂ) ^ k₁)) *
        (∑ j ∈ Finset.range q, interpTLogShiftCoeff N a r (k₂ :: rest) j) +
      r * interpTLogShiftCoeff N a r ((k₁ + k₂) :: rest) q := by
  rw [interpTLogShiftCoeff_def, mergeChoices_cons_cons, List.map_append, List.sum_append]
  have h1 : (((mergeChoices (k₂ :: rest)).map (k₁ :: ·)).map fun p ↦
      r ^ ((k₁ :: k₂ :: rest).length - p.length) * (tLogShiftCoeff N a p q : ℂ)).sum =
      (1 / (((q * N + a : ℕ) : ℂ) ^ k₁)) *
        ∑ j ∈ Finset.range q, interpTLogShiftCoeff N a r (k₂ :: rest) j := by
    simp_rw [interpTLogShiftCoeff_def]
    rw [sum_range_list_map_sum, ← List.sum_map_mul_left, List.map_map]
    congr 1
    apply List.map_congr_left
    intro p hp
    have hne : p ≠ [] := ne_nil_of_mem_mergeChoices (List.cons_ne_nil _ _) hp
    cases p with
    | nil => exact (hne rfl).elim
    | cons p₁ ps =>
      simp only [Function.comp_apply, List.length_cons, Nat.add_sub_add_right]
      rw [tLogShiftCoeff_cons_cons]
      push_cast
      simp_rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
  have h2 : ((mergeChoices ((k₁ + k₂) :: rest)).map fun p ↦
      r ^ ((k₁ :: k₂ :: rest).length - p.length) * (tLogShiftCoeff N a p q : ℂ)).sum =
      r * interpTLogShiftCoeff N a r ((k₁ + k₂) :: rest) q := by
    rw [interpTLogShiftCoeff_def, ← List.sum_map_mul_left]
    congr 1; apply List.map_congr_left; intro p hp
    have hle := length_le_of_mem_mergeChoices hp
    simp only [List.length_cons] at hle ⊢
    rw [show rest.length + 1 + 1 - p.length = (rest.length + 1 - p.length) + 1 by omega,
      pow_succ']; ring
  rw [h1, h2]

/-- Incrementing the leading exponent divides `interpTLogShiftCoeff` by $qN + a$. -/
theorem interpTLogShiftCoeff_succ_head (N a : ℕ) (r : ℂ) (k₁ : ℕ) (rest : List ℕ) (q : ℕ) :
    interpTLogShiftCoeff N a r ((k₁ + 1) :: rest) q =
      (1 / ((q * N + a : ℕ) : ℂ)) * interpTLogShiftCoeff N a r (k₁ :: rest) q := by
  cases rest with
  | nil =>
    rw [interpTLogShiftCoeff_singleton, interpTLogShiftCoeff_singleton, tLogShiftCoeff_succ_head]
    push_cast; rfl
  | cons k₂ tail =>
    rw [interpTLogShiftCoeff_cons_cons, interpTLogShiftCoeff_cons_cons]
    have hih := interpTLogShiftCoeff_succ_head N a r (k₁ + k₂) tail q
    rw [show k₁ + 1 + k₂ = (k₁ + k₂) + 1 by omega, hih, pow_succ']
    ring
termination_by rest.length

/-- Leading-one recurrence for `interpTLogShiftCoeff`:
$$(qN + a)\, c_{N,a}^r(1, k_2, \dots, k_n; q) =
  r\, c_{N,a}^r(k_2, \dots, k_n; q) + \sum_{j < q} c_{N,a}^r(k_2, \dots, k_n; j).$$ -/
theorem interpTLogShiftCoeff_one_cons {N a : ℕ} (ha1 : 1 ≤ a) (r : ℂ) (k₂ : ℕ) (rest : List ℕ)
    (q : ℕ) :
    ((q * N + a : ℕ) : ℂ) * interpTLogShiftCoeff N a r (1 :: k₂ :: rest) q =
      r * interpTLogShiftCoeff N a r (k₂ :: rest) q +
        ∑ j ∈ Finset.range q, interpTLogShiftCoeff N a r (k₂ :: rest) j := by
  have hm : ((q * N + a : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (by omega : q * N + a ≠ 0)
  rw [interpTLogShiftCoeff_cons_cons, pow_one, show 1 + k₂ = k₂ + 1 by omega,
    interpTLogShiftCoeff_succ_head]
  field_simp [hm]
  ring

/-- Polynomial-times-geometric summability for $(q + 1)^k \rho^q$ when $0 < \rho < 1$. -/
theorem summable_succ_pow_mul_geom (k : ℕ) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    Summable (fun q : ℕ ↦ ((q + 1 : ℝ) ^ k) * ρ ^ q) := by
  have h : Summable (fun n : ℕ ↦ (n : ℝ) ^ k * ρ ^ n) :=
    summable_pow_mul_geometric_of_norm_lt_one k (by rw [Real.norm_of_nonneg hρ0.le]; exact hρ1)
  refine (((summable_nat_add_iff 1).mpr h).mul_left ρ⁻¹).congr fun q ↦ ?_
  simp only [Nat.cast_add, Nat.cast_one, pow_succ]; field_simp [hρ0.ne']

/-- Monotonicity bound $\rho^{qN + a - 1} \le \rho^{-1} \rho^q$ for $0 < \rho < 1$ and
$1 \le a \le N$. -/
theorem pow_shift_sub_one_le {N a : ℕ} (ha1 : 1 ≤ a) (haN : a ≤ N) {ρ : ℝ}
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (q : ℕ) :
    ρ ^ (q * N + a - 1) ≤ ρ⁻¹ * ρ ^ q := by
  have h1 : ρ ^ (q * N + a) ≤ ρ ^ q :=
    pow_le_pow_of_le_one hρ0.le hρ1.le (by nlinarith)
  rw [show q * N + a = (q * N + a - 1) + 1 by omega, pow_succ'] at h1
  calc ρ ^ (q * N + a - 1) = ρ⁻¹ * (ρ * ρ ^ (q * N + a - 1)) := by field_simp [hρ0.ne']
    _ ≤ ρ⁻¹ * ρ ^ q := by gcongr

/-- Term-by-term differentiation of a shifted power series $\sum_q c_q y^{qN+a}$ with uniformly
bounded coefficients on the open unit disk. -/
theorem hasDerivAt_tsum_shift_pow {N a : ℕ} (ha1 : 1 ≤ a) (haN : a ≤ N)
    {c : ℕ → ℂ} {B : ℝ} (hB : 0 ≤ B) (hc : ∀ q, ‖c q‖ ≤ B) {z : ℂ} (hz : ‖z‖ < 1) :
    HasDerivAt (fun y : ℂ ↦ ∑' q : ℕ, c q * y ^ (q * N + a))
      (∑' q : ℕ, c q * ((q * N + a : ℕ) : ℂ) * z ^ (q * N + a - 1)) z := by
  set ρ : ℝ := (‖z‖ + 1) / 2 with hρ_def
  have hρ0 : 0 < ρ := by rw [hρ_def]; linarith [norm_nonneg z]
  have hρ1 : ρ < 1 := by rw [hρ_def]; linarith
  have hzρ : z ∈ Metric.ball (0 : ℂ) ρ := by
    rw [Metric.mem_ball, dist_zero_right, hρ_def]; linarith
  have h0ρ : (0 : ℂ) ∈ Metric.ball (0 : ℂ) ρ := by
    rw [Metric.mem_ball, dist_self]; exact hρ0
  let u : ℕ → ℝ := fun q ↦ (B * ((N + a : ℕ) : ℝ) * ρ⁻¹) * ((q + 1 : ℝ) ^ 1 * ρ ^ q)
  have hu : Summable u :=
    (summable_succ_pow_mul_geom 1 hρ0 hρ1).mul_left (B * ((N + a : ℕ) : ℝ) * ρ⁻¹)
  exact hasDerivAt_tsum_of_isPreconnected (g := fun q y ↦ c q * y ^ (q * N + a))
    (g' := fun q y ↦ c q * ((q * N + a : ℕ) : ℂ) * y ^ (q * N + a - 1))
    hu Metric.isOpen_ball Metric.isPreconnected_ball
    (fun q y _ ↦ by
      have hd := (hasDerivAt_pow (q * N + a) y).const_mul (c q)
      simpa only [mul_assoc] using hd)
    (fun q y hy ↦ by
      rw [Metric.mem_ball, dist_zero_right] at hy
      have hρm : ρ ^ (q * N + a - 1) ≤ ρ⁻¹ * ρ ^ q :=
        pow_shift_sub_one_le ha1 haN hρ0 hρ1 q
      have hye : ‖y‖ ^ (q * N + a - 1) ≤ ρ ^ (q * N + a - 1) :=
        pow_le_pow_left₀ (norm_nonneg y) hy.le _
      have hem : ((q * N + a : ℕ) : ℝ) ≤ (q + 1 : ℝ) * ((N + a : ℕ) : ℝ) := by
        exact_mod_cast (by nlinarith : q * N + a ≤ (q + 1) * (N + a))
      rw [norm_mul, norm_mul, Complex.norm_natCast, norm_pow]
      calc ‖c q‖ * ((q * N + a : ℕ) : ℝ) * ‖y‖ ^ (q * N + a - 1)
          ≤ B * ((q + 1 : ℝ) * ((N + a : ℕ) : ℝ)) * (ρ⁻¹ * ρ ^ q) := by
            gcongr
            · exact hc q
            · exact hye.trans hρm
        _ = u q := by simp only [u, pow_one]; ring)
    h0ρ
    (summable_of_ne_finset_zero (s := ∅) fun q _ ↦ by
      have hpos : q * N + a ≠ 0 := by omega
      rw [zero_pow hpos, mul_zero])
    hzρ

/-- Uniform norm bound $\|c_{N,a}^r(k_1, \dots, k_n; q)\| \le (2 + \|r\|)^{n-1}$. -/
theorem norm_interpTLogShiftCoeff_le_pow {N a : ℕ} (ha1 : 1 ≤ a) (haN : a ≤ N)
    (r : ℂ) {k₁ : ℕ} {rest : List ℕ} (hk₁ : 1 ≤ k₁) (hrest : IsIndex rest) (q : ℕ) :
    ‖interpTLogShiftCoeff N a r (k₁ :: rest) q‖ ≤ (2 + ‖r‖) ^ rest.length := by
  have hden : (1 : ℝ) ≤ (q + 1 : ℝ) ^ (k₁ - 1) * Real.sqrt (q + 1 : ℝ) :=
    one_le_mul_of_one_le_of_one_le
      (one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) q]))
      (Real.one_le_sqrt.mpr (by linarith [Nat.cast_nonneg (α := ℝ) q]))
  exact (norm_interpTLogShiftCoeff_le ha1 haN r hk₁ hrest q).trans
    ((div_le_div_of_nonneg_left (by positivity) zero_lt_one hden).trans (by rw [div_one]))

private lemma hasDerivAt_interpolatedMultipleTLog_tsum {N a : ℕ} (ha1 : 1 ≤ a) (haN : a ≤ N)
    (r : ℂ) {k₁ : ℕ} {rest : List ℕ} (hk : IsIndex (k₁ :: rest)) {z : ℂ} (hz : ‖z‖ < 1) :
    HasDerivAt (interpolatedMultipleTLog N a r (k₁ :: rest))
      (∑' q : ℕ, interpTLogShiftCoeff N a r (k₁ :: rest) q * ((q * N + a : ℕ) : ℂ) *
        z ^ (q * N + a - 1)) z := by
  rw [isIndex_cons] at hk
  have hd := hasDerivAt_tsum_shift_pow ha1 haN
    (c := interpTLogShiftCoeff N a r (k₁ :: rest)) (B := (2 + ‖r‖) ^ rest.length)
    (by positivity) (fun q ↦ norm_interpTLogShiftCoeff_le_pow ha1 haN r hk.1 hk.2 q) hz
  refine hd.congr_of_eventuallyEq ?_
  have hzball : z ∈ Metric.ball (0 : ℂ) 1 := by rwa [Metric.mem_ball, dist_zero_right]
  filter_upwards [Metric.isOpen_ball.mem_nhds hzball] with y hy
  rw [Metric.mem_ball, dist_zero_right] at hy
  exact interpolatedMultipleTLog_eq_tsum_shiftCoeff ha1 haN r (isIndex_cons.mpr hk) hy

/-- Geometric evaluation $\sum_{q=0}^\infty z^{qN + a - 1} = z^{a-1} / (1 - z^N)$ for $|z| < 1$. -/
theorem tsum_pow_shift_sub_one {N a : ℕ} (ha1 : 1 ≤ a) (haN : a ≤ N) {z : ℂ} (hz : ‖z‖ < 1) :
    (∑' q : ℕ, z ^ (q * N + a - 1)) = z ^ (a - 1) / (1 - z ^ N) := by
  have hzN : ‖z ^ N‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg z) hz (by omega)
  have heq : (fun q : ℕ ↦ z ^ (q * N + a - 1)) = fun q ↦ z ^ (a - 1) * (z ^ N) ^ q := by
    funext q
    rw [show q * N + a - 1 = (a - 1) + N * q by rw [Nat.mul_comm q N]; omega, pow_add, pow_mul]
  rw [heq, tsum_mul_left, tsum_geometric_of_norm_lt_one hzN, div_eq_mul_inv]

/-- Cauchy-product identity for partial sums of shifted coefficients:
$\sum_{q=0}^\infty (\sum_{j < q} c_j) z^{qN + a - 1} =
 \frac{z^{N-1}}{1 - z^N} \sum_{j=0}^\infty c_j z^{jN + a}$. -/
theorem tsum_sum_range_mul_pow_shift {N a : ℕ} (ha1 : 1 ≤ a) (haN : a ≤ N)
    {c : ℕ → ℂ} {B : ℝ} (hB : 0 ≤ B) (hc : ∀ q, ‖c q‖ ≤ B) {z : ℂ} (hz : ‖z‖ < 1) :
    (∑' q : ℕ, (∑ j ∈ Finset.range q, c j) * z ^ (q * N + a - 1)) =
      (z ^ (N - 1) / (1 - z ^ N)) * ∑' j : ℕ, c j * z ^ (j * N + a) := by
  have hzN : ‖z ^ N‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg z) hz (by omega)
  have hsum_d : Summable (fun d : ℕ ↦ ‖(z ^ N) ^ d‖) := by
    simp_rw [norm_pow]; exact summable_geometric_of_lt_one (by positivity)
      (pow_lt_one₀ (norm_nonneg z) hz (by omega))
  have hsum_j : Summable (fun j : ℕ ↦ ‖c j * z ^ (j * N + a)‖) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun j ↦ ?_)
      ((summable_geometric_of_lt_one (norm_nonneg z) hz).mul_left B)
    rw [norm_mul, norm_pow]
    exact mul_le_mul (hc j) (pow_le_pow_of_le_one (norm_nonneg z) hz.le (by nlinarith))
      (by positivity) hB
  let F : ℕ × ℕ → ℂ := fun p ↦ (c p.1 * z ^ (p.1 * N + a)) * (z ^ (N - 1) * (z ^ N) ^ p.2)
  have hF_norm : Summable (fun p : ℕ × ℕ ↦ ‖F p‖) := by
    have h2 : Summable (fun d : ℕ ↦ ‖z ^ (N - 1) * (z ^ N) ^ d‖) := by
      simp_rw [norm_mul]; exact hsum_d.mul_left ‖z ^ (N - 1)‖
    refine (summable_mul_of_summable_norm
      (hsum_j.congr fun _ ↦ (Real.norm_of_nonneg (norm_nonneg _)).symm)
      (h2.congr fun _ ↦ (Real.norm_of_nonneg (norm_nonneg _)).symm)).congr fun p ↦ ?_
    simp only [F, norm_mul]
  have hF : Summable F := hF_norm.of_norm
  let e : ℕ × ℕ ≃ Σ q : ℕ, Fin q :=
    { toFun := fun p ↦ ⟨p.1 + p.2 + 1, ⟨p.1, by omega⟩⟩
      invFun := fun s ↦ (s.2.1, s.1 - s.2.1 - 1)
      left_inv := fun p ↦ Prod.ext rfl (by dsimp; omega)
      right_inv := fun s ↦ by
        rcases s with ⟨q, ⟨j, hj⟩⟩
        have hq : j + (q - j - 1) + 1 = q := by omega
        exact Sigma.ext hq ((Fin.heq_ext_iff hq).mpr rfl) }
  have htsum_eq : (∑' p : ℕ × ℕ, F p) =
      ∑' q : ℕ, (∑ j ∈ Finset.range q, c j) * z ^ (q * N + a - 1) := by
    rw [← Equiv.tsum_eq e.symm F]
    have hsigma : Summable (F ∘ e.symm) := (e.symm.summable_iff).mpr hF
    change (∑' s : Σ q : ℕ, Fin q, (F ∘ e.symm) s) = _
    rw [hsigma.tsum_sigma']
    · refine tsum_congr fun q ↦ ?_
      rw [tsum_fintype, Finset.sum_mul,
        ← Fin.sum_univ_eq_sum_range (fun j ↦ c j * z ^ (q * N + a - 1))]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [Function.comp_apply, F, e, Equiv.coe_fn_symm_mk]
      have hexp : (j.1 * N + a) + (N - 1) + N * (q - j.1 - 1) = q * N + a - 1 := by
        have hj : j.1 + 1 ≤ q := j.2
        have h1 : N * (q - j.1 - 1) + j.1 * N + N = q * N := by
          have hq' : (q - j.1 - 1) + j.1 + 1 = q := by omega
          calc N * (q - j.1 - 1) + j.1 * N + N
              = ((q - j.1 - 1) + j.1 + 1) * N := by ring
            _ = q * N := by rw [hq']
        have hN1 : 1 ≤ N := ha1.trans haN
        omega
      rw [← pow_mul]
      calc c j.1 * z ^ (j.1 * N + a) * (z ^ (N - 1) * z ^ (N * (q - j.1 - 1)))
          = c j.1 * (z ^ (j.1 * N + a) * z ^ (N - 1) * z ^ (N * (q - j.1 - 1))) := by ring
        _ = c j.1 * z ^ (q * N + a - 1) := by rw [← pow_add, ← pow_add, hexp]
    · intro q; exact (hasSum_fintype _).summable
  rw [← htsum_eq]
  have hprod := Summable.tsum_mul_tsum (f := fun j : ℕ ↦ c j * z ^ (j * N + a))
    (g := fun d : ℕ ↦ z ^ (N - 1) * (z ^ N) ^ d)
    hsum_j.of_norm
    ((hsum_d.mul_left ‖z ^ (N - 1)‖).congr (fun _ ↦ (norm_mul _ _).symm)).of_norm hF
  rw [← hprod, tsum_mul_left, tsum_geometric_of_norm_lt_one hzN]
  ring

/-- Derivative equation Eq. (2.1), first case: for $k_1 \ge 2$ and $0 < |z| < 1$,
$$\frac{d}{dz} \mathcal{L}_{N,a}^r(k_1, \dots, k_n; z) =
  \frac{1}{z} \mathcal{L}_{N,a}^r(k_1 - 1, k_2, \dots, k_n; z).$$ -/
theorem hasDerivAt_interpolatedMultipleTLog_head_gt_one {N a : ℕ} (ha1 : 1 ≤ a) (haN : a ≤ N)
    (r : ℂ) {k₁ : ℕ} {rest : List ℕ} (hk₁ : 2 ≤ k₁) (hk : IsIndex (k₁ :: rest))
    {z : ℂ} (hz : ‖z‖ < 1) (hz0 : z ≠ 0) :
    HasDerivAt (interpolatedMultipleTLog N a r (k₁ :: rest))
      (z⁻¹ * interpolatedMultipleTLog N a r ((k₁ - 1) :: rest) z) z := by
  have hd := hasDerivAt_interpolatedMultipleTLog_tsum ha1 haN r hk hz
  have hk' : IsIndex ((k₁ - 1) :: rest) :=
    isIndex_cons.mpr ⟨by omega, (isIndex_cons.mp hk).2⟩
  convert hd using 1
  rw [interpolatedMultipleTLog_eq_tsum_shiftCoeff ha1 haN r hk' hz, ← tsum_mul_left]
  refine tsum_congr fun q ↦ ?_
  have hm : ((q * N + a : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (by omega : q * N + a ≠ 0)
  have hk1 : k₁ = (k₁ - 1) + 1 := by omega
  have hcoef : interpTLogShiftCoeff N a r (k₁ :: rest) q * ((q * N + a : ℕ) : ℂ) =
      interpTLogShiftCoeff N a r ((k₁ - 1) :: rest) q := by
    conv_lhs => rw [hk1]
    rw [interpTLogShiftCoeff_succ_head]
    field_simp [hm]
  have hzpow : z ^ (q * N + a) = z * z ^ (q * N + a - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel (by omega)]
  rw [hcoef, hzpow]
  field_simp [hz0]

/-- Derivative equation Eq. (2.1), second case: for $n \ge 2$ and $0 < |z| < 1$,
$$\frac{d}{dz} \mathcal{L}_{N,a}^r(1, k_2, \dots, k_n; z) =
  \left(\frac{r}{z} + \frac{z^{N-1}}{1 - z^N}\right)
  \mathcal{L}_{N,a}^r(k_2, \dots, k_n; z).$$ -/
theorem hasDerivAt_interpolatedMultipleTLog_head_one_cons {N a : ℕ} (ha1 : 1 ≤ a) (haN : a ≤ N)
    (r : ℂ) {k₂ : ℕ} {rest : List ℕ} (hk : IsIndex (k₂ :: rest))
    {z : ℂ} (hz : ‖z‖ < 1) (hz0 : z ≠ 0) :
    HasDerivAt (interpolatedMultipleTLog N a r (1 :: k₂ :: rest))
      ((r / z + z ^ (N - 1) / (1 - z ^ N)) *
        interpolatedMultipleTLog N a r (k₂ :: rest) z) z := by
  have hk1 : IsIndex (1 :: k₂ :: rest) := isIndex_cons.mpr ⟨le_rfl, hk⟩
  have hd := hasDerivAt_interpolatedMultipleTLog_tsum ha1 haN r hk1 hz
  convert hd using 1
  set c : ℕ → ℂ := interpTLogShiftCoeff N a r (k₂ :: rest)
  set B : ℝ := (2 + ‖r‖) ^ rest.length
  have hB : 0 ≤ B := by positivity
  have hbd : ∀ q : ℕ, ‖c q‖ ≤ B :=
    fun q ↦ norm_interpTLogShiftCoeff_le_pow ha1 haN r (isIndex_cons.mp hk).1
      (isIndex_cons.mp hk).2 q
  have hzpos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
  have hsum1 : Summable (fun q : ℕ ↦ r * c q * z ^ (q * N + a - 1)) := by
    refine (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun q ↦ ?_)
      ((summable_geometric_of_lt_one (norm_nonneg z) hz).mul_left
        (‖r‖ * B * ‖z‖⁻¹))).of_norm
    rw [norm_mul, norm_mul, norm_pow]
    have hzp := pow_shift_sub_one_le ha1 haN hzpos hz q
    have h1 : ‖r‖ * ‖c q‖ * ‖z‖ ^ (q * N + a - 1) ≤ ‖r‖ * B * (‖z‖⁻¹ * ‖z‖ ^ q) :=
      mul_le_mul (mul_le_mul_of_nonneg_left (hbd q) (norm_nonneg r)) hzp
        (pow_nonneg (norm_nonneg z) _) (by positivity)
    linarith [show ‖r‖ * B * (‖z‖⁻¹ * ‖z‖ ^ q) = ‖r‖ * B * ‖z‖⁻¹ * ‖z‖ ^ q by ring]
  have hsum2 : Summable (fun q : ℕ ↦ (∑ j ∈ Finset.range q, c j) * z ^ (q * N + a - 1)) := by
    have hmaj : Summable (fun q : ℕ ↦ B * ‖z‖⁻¹ * ((q + 1 : ℝ) ^ 1 * ‖z‖ ^ q)) :=
      (summable_succ_pow_mul_geom 1 hzpos hz).mul_left (B * ‖z‖⁻¹)
    have hnorm : Summable (fun q : ℕ ↦ ‖(∑ j ∈ Finset.range q, c j) * z ^ (q * N + a - 1)‖) := by
      refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun q ↦ ?_) hmaj
      rw [norm_mul, norm_pow]
      have hfin : ‖∑ j ∈ Finset.range q, c j‖ ≤ (q + 1 : ℝ) * B := by
        refine (norm_sum_le _ _).trans ?_
        calc ∑ j ∈ Finset.range q, ‖c j‖
            ≤ ∑ _j ∈ Finset.range q, B := Finset.sum_le_sum fun j _ ↦ hbd j
          _ = (q : ℝ) * B := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          _ ≤ (q + 1 : ℝ) * B := mul_le_mul_of_nonneg_right (by linarith) hB
      have hzp := pow_shift_sub_one_le ha1 haN hzpos hz q
      have h1 : ‖∑ j ∈ Finset.range q, c j‖ * ‖z‖ ^ (q * N + a - 1) ≤
          ((q + 1 : ℝ) * B) * (‖z‖⁻¹ * ‖z‖ ^ q) :=
        mul_le_mul hfin hzp (pow_nonneg (norm_nonneg z) _) (by positivity)
      have h2 : ((q + 1 : ℝ) * B) * (‖z‖⁻¹ * ‖z‖ ^ q) =
          B * ‖z‖⁻¹ * ((q + 1 : ℝ) ^ 1 * ‖z‖ ^ q) := by
        rw [pow_one]; ring
      exact h1.trans_eq h2
    exact hnorm.of_norm
  have hrew : (∑' q : ℕ, interpTLogShiftCoeff N a r (1 :: k₂ :: rest) q * ((q * N + a : ℕ) : ℂ) *
      z ^ (q * N + a - 1)) =
      (∑' q : ℕ, r * c q * z ^ (q * N + a - 1)) +
      (∑' q : ℕ, (∑ j ∈ Finset.range q, c j) * z ^ (q * N + a - 1)) := by
    rw [← hsum1.tsum_add hsum2]
    refine tsum_congr fun q ↦ ?_
    have hrec := interpTLogShiftCoeff_one_cons (N := N) ha1 r k₂ rest q
    rw [mul_comm (interpTLogShiftCoeff N a r (1 :: k₂ :: rest) q) ((q * N + a : ℕ) : ℂ),
      hrec, add_mul]
  rw [hrew, tsum_sum_range_mul_pow_shift ha1 haN hB hbd hz,
    ← interpolatedMultipleTLog_eq_tsum_shiftCoeff ha1 haN r hk hz]
  have hfirst : (∑' q : ℕ, r * c q * z ^ (q * N + a - 1)) =
      (r / z) * interpolatedMultipleTLog N a r (k₂ :: rest) z := by
    rw [interpolatedMultipleTLog_eq_tsum_shiftCoeff ha1 haN r hk hz, ← tsum_mul_left]
    refine tsum_congr fun q ↦ ?_
    have hzpow : z ^ (q * N + a) = z * z ^ (q * N + a - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel (by omega)]
    rw [hzpow]; simp only [c]; field_simp [hz0]
  rw [hfirst]; ring

/-- Derivative equation Eq. (2.1), third case: for $|z| < 1$,
$$\frac{d}{dz} \mathcal{L}_{N,a}^r(1; z) = \frac{z^{a-1}}{1 - z^N}.$$ -/
theorem hasDerivAt_interpolatedMultipleTLog_singleton_one {N a : ℕ} (ha1 : 1 ≤ a) (haN : a ≤ N)
    (r : ℂ) {z : ℂ} (hz : ‖z‖ < 1) :
    HasDerivAt (interpolatedMultipleTLog N a r [1]) (z ^ (a - 1) / (1 - z ^ N)) z := by
  have hk : IsIndex [1] := isIndex_cons.mpr ⟨le_rfl, isIndex_nil⟩
  have hd := hasDerivAt_interpolatedMultipleTLog_tsum ha1 haN r hk hz
  convert hd using 1
  rw [← tsum_pow_shift_sub_one ha1 haN hz]
  refine tsum_congr fun q ↦ ?_
  have hm : ((q * N + a : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (by omega : q * N + a ≠ 0)
  rw [interpTLogShiftCoeff_singleton, tLogShiftCoeff_singleton, pow_one]
  push_cast at hm ⊢
  field_simp [hm]

/-! ### 2. Iterated Integral Representation -/

/-- Recursive differential-form list for the iterated integral representation of
$\mathcal{L}_{N,a}^r(\mathbf{k}; z)$, ordered from innermost to outermost integration variable
to match `MultipleZeta.iteratedIntegral`. -/
noncomputable def tLogForms (N a : ℕ) (r : ℂ) : List ℕ → List (ℂ → ℂ)
  | [] => []
  | 0 :: _ => []
  | [1] => [fun t ↦ t ^ (a - 1) / (1 - t ^ N)]
  | [k₁ + 2] => tLogForms N a r [k₁ + 1] ++ [fun t ↦ 1 / t]
  | 1 :: k₂ :: rest =>
      tLogForms N a r (k₂ :: rest) ++ [fun t ↦ r / t + t ^ (N - 1) / (1 - t ^ N)]
  | (k₁ + 2) :: k₂ :: rest =>
      tLogForms N a r ((k₁ + 1) :: k₂ :: rest) ++ [fun t ↦ 1 / t]
termination_by k => k.sum

/-- `tLogForms` on the empty index is empty. -/
@[simp] theorem tLogForms_nil (N a : ℕ) (r : ℂ) : tLogForms N a r [] = [] := by
  rw [tLogForms]

/-- `tLogForms` on `[1]` is the single form $t^{a-1}/(1 - t^N)$. -/
@[simp] theorem tLogForms_singleton_one (N a : ℕ) (r : ℂ) :
    tLogForms N a r [1] = [fun t ↦ t ^ (a - 1) / (1 - t ^ N)] := by
  rw [tLogForms]

/-- `tLogForms` on `[k₁ + 2]` appends `1 / t` to `tLogForms N a r [k₁ + 1]`. -/
theorem tLogForms_singleton_add_two (N a : ℕ) (r : ℂ) (k₁ : ℕ) :
    tLogForms N a r [k₁ + 2] = tLogForms N a r [k₁ + 1] ++ [fun t ↦ 1 / t] := by
  rw [tLogForms]

/-- `tLogForms` on `1 :: k₂ :: rest` appends `r / t + t ^ (N - 1) / (1 - t ^ N)`. -/
theorem tLogForms_one_cons (N a : ℕ) (r : ℂ) (k₂ : ℕ) (rest : List ℕ) :
    tLogForms N a r (1 :: k₂ :: rest) =
      tLogForms N a r (k₂ :: rest) ++ [fun t ↦ r / t + t ^ (N - 1) / (1 - t ^ N)] := by
  rw [tLogForms]

/-- `tLogForms` on `(k₁ + 2) :: k₂ :: rest` appends `1 / t`. -/
theorem tLogForms_add_two_cons (N a : ℕ) (r : ℂ) (k₁ k₂ : ℕ) (rest : List ℕ) :
    tLogForms N a r ((k₁ + 2) :: k₂ :: rest) =
      tLogForms N a r ((k₁ + 1) :: k₂ :: rest) ++ [fun t ↦ 1 / t] := by
  rw [tLogForms]

/-- The number of differential forms in `tLogForms N a r k` equals `indexWeight k`. -/
theorem tLogForms_length (N a : ℕ) (r : ℂ) {k : List ℕ} (hk : IsIndex k) :
    (tLogForms N a r k).length = indexWeight k := by
  match k with
  | [] => simp
  | 0 :: _ => rw [isIndex_cons] at hk; omega
  | [1] => simp [indexWeight_def]
  | [k₁ + 2] =>
    rw [tLogForms_singleton_add_two, List.length_append, List.length_singleton,
      tLogForms_length N a r (isIndex_cons.mpr ⟨by omega, isIndex_nil⟩)]
    simp [indexWeight_def]
  | 1 :: k₂ :: rest =>
    rw [isIndex_cons] at hk
    rw [tLogForms_one_cons, List.length_append, List.length_singleton,
      tLogForms_length N a r hk.2]
    simp [indexWeight_def]; omega
  | (k₁ + 2) :: k₂ :: rest =>
    rw [isIndex_cons] at hk
    rw [tLogForms_add_two_cons, List.length_append, List.length_singleton,
      tLogForms_length N a r (isIndex_cons.mpr ⟨by omega, hk.2⟩)]
    simp [indexWeight_def]; omega
termination_by k.sum

/-- Piecewise characterization of the reversed list `(tLogForms N a r k).reverse = [f₁, ..., fₖ]`,
matching the exact 1-based piecewise definition of $f_i(z)$ in the paper. -/
theorem tLogForms_reverse_getElem (N a : ℕ) (r : ℂ) {k : List ℕ} (hk : IsIndex k)
    (j : ℕ) (hj : j < (tLogForms N a r k).reverse.length) :
    (tLogForms N a r k).reverse[j] =
      if ∃ m ∈ Finset.range k.length, 1 ≤ m ∧ j + 1 = (k.take m).sum then
        fun t ↦ r / t + t ^ (N - 1) / (1 - t ^ N)
      else if j + 1 = indexWeight k then
        fun t ↦ t ^ (a - 1) / (1 - t ^ N)
      else
        fun t ↦ 1 / t := by
  match k with
  | [] => simp at hj
  | 0 :: _ => rw [isIndex_cons] at hk; omega
  | [1] =>
    have hj0 : j = 0 := by simp [tLogForms_singleton_one] at hj; omega
    subst hj0
    simp [tLogForms_singleton_one, indexWeight_def]
  | [k₁ + 2] =>
    have hrev : (tLogForms N a r [k₁ + 2]).reverse =
        (fun t ↦ 1 / t) :: (tLogForms N a r [k₁ + 1]).reverse := by
      rw [tLogForms_singleton_add_two, List.reverse_append]; rfl
    cases j with
    | zero =>
      simp only [hrev, List.getElem_cons_zero, List.length_singleton, indexWeight_cons,
        indexWeight_nil]
      rw [ite_eq_right_iff.mpr (by rintro ⟨m, hm2, hm1, _⟩; rw [Finset.mem_range] at hm2; omega),
        ite_eq_right_iff.mpr (by omega)]
    | succ j' =>
      have hj' : j' < (tLogForms N a r [k₁ + 1]).reverse.length := by
        rw [hrev, List.length_cons] at hj; omega
      have hih := tLogForms_reverse_getElem N a r
        (isIndex_cons.mpr ⟨by omega, isIndex_nil⟩) j' hj'
      simp only [hrev, List.getElem_cons_succ, hih, List.length_singleton, indexWeight_cons,
        indexWeight_nil]
      have hno1 : ¬∃ m ∈ Finset.range 1, 1 ≤ m ∧ j' + 1 = ([k₁ + 1].take m).sum := by
        rintro ⟨m, hm2, hm1, _⟩; rw [Finset.mem_range] at hm2; omega
      have hno2 : ¬∃ m ∈ Finset.range 1, 1 ≤ m ∧ j' + 1 + 1 = ([k₁ + 2].take m).sum := by
        rintro ⟨m, hm2, hm1, _⟩; rw [Finset.mem_range] at hm2; omega
      have hiff : (j' + 1 + 1 = k₁ + 2 + 0) ↔ (j' + 1 = k₁ + 1 + 0) := by omega
      simp only [hno1, hno2, ↓reduceIte, hiff]
  | 1 :: k₂ :: rest =>
    rw [isIndex_cons] at hk
    have hrev : (tLogForms N a r (1 :: k₂ :: rest)).reverse =
        (fun t ↦ r / t + t ^ (N - 1) / (1 - t ^ N)) ::
          (tLogForms N a r (k₂ :: rest)).reverse := by
      rw [tLogForms_one_cons, List.reverse_append]; rfl
    cases j with
    | zero =>
      simp only [hrev, List.getElem_cons_zero]
      rw [ite_eq_left_iff.mpr]
      intro hno
      exfalso; apply hno
      exact ⟨1, Finset.mem_range.mpr (by simp), le_rfl, by simp⟩
    | succ j' =>
      have hj' : j' < (tLogForms N a r (k₂ :: rest)).reverse.length := by
        rw [hrev, List.length_cons] at hj; omega
      have hih := tLogForms_reverse_getElem N a r hk.2 j' hj'
      simp only [hrev, List.getElem_cons_succ, hih]
      have hiff1 : (∃ m ∈ Finset.range (1 :: k₂ :: rest).length, 1 ≤ m ∧
          j' + 1 + 1 = ((1 :: k₂ :: rest).take m).sum) ↔
          (∃ m ∈ Finset.range (k₂ :: rest).length, 1 ≤ m ∧
            j' + 1 = ((k₂ :: rest).take m).sum) := by
        constructor
        · rintro ⟨m, hm2, hm1, hsum⟩
          rw [Finset.mem_range] at hm2
          cases m with
          | zero => omega
          | succ m' =>
            cases m' with
            | zero => simp at hsum
            | succ m'' =>
              refine ⟨m'' + 1, Finset.mem_range.mpr (by simp at hm2 ⊢; omega), by omega, ?_⟩
              simp only [List.take_succ_cons, List.sum_cons] at hsum ⊢; omega
        · rintro ⟨m, hm2, hm1, hsum⟩
          rw [Finset.mem_range] at hm2
          refine ⟨m + 1, Finset.mem_range.mpr (by simp at hm2 ⊢; omega), by omega, ?_⟩
          simp only [List.take_succ_cons, List.sum_cons]; omega
      have hiff2 : j' + 1 + 1 = indexWeight (1 :: k₂ :: rest) ↔
          j' + 1 = indexWeight (k₂ :: rest) := by
        simp only [indexWeight_cons]; omega
      simp only [hiff1, hiff2]
  | (k₁ + 2) :: k₂ :: rest =>
    rw [isIndex_cons] at hk
    have hrev : (tLogForms N a r ((k₁ + 2) :: k₂ :: rest)).reverse =
        (fun t ↦ 1 / t) :: (tLogForms N a r ((k₁ + 1) :: k₂ :: rest)).reverse := by
      rw [tLogForms_add_two_cons, List.reverse_append]; rfl
    cases j with
    | zero =>
      simp only [hrev, List.getElem_cons_zero]
      rw [ite_eq_right_iff.mpr, ite_eq_right_iff.mpr]
      · simp only [indexWeight_cons]; omega
      · rintro ⟨m, _, hm1, hsum⟩
        cases m with
        | zero => omega
        | succ m' => simp only [List.take_succ_cons, List.sum_cons] at hsum; omega
    | succ j' =>
      have hj' : j' < (tLogForms N a r ((k₁ + 1) :: k₂ :: rest)).reverse.length := by
        rw [hrev, List.length_cons] at hj; omega
      have hih := tLogForms_reverse_getElem N a r
        (isIndex_cons.mpr ⟨by omega, hk.2⟩) j' hj'
      simp only [hrev, List.getElem_cons_succ, hih]
      have hiff1 : (∃ m ∈ Finset.range ((k₁ + 2) :: k₂ :: rest).length, 1 ≤ m ∧
          j' + 1 + 1 = (((k₁ + 2) :: k₂ :: rest).take m).sum) ↔
          (∃ m ∈ Finset.range ((k₁ + 1) :: k₂ :: rest).length, 1 ≤ m ∧
            j' + 1 = (((k₁ + 1) :: k₂ :: rest).take m).sum) := by
        constructor <;> rintro ⟨m, hm2, hm1, hsum⟩ <;>
        · rw [Finset.mem_range] at hm2
          cases m with
          | zero => omega
          | succ m' =>
            refine ⟨m' + 1, Finset.mem_range.mpr (by simpa using hm2), by omega, ?_⟩
            simp only [List.take_succ_cons, List.sum_cons] at hsum ⊢; omega
      have hiff2 : j' + 1 + 1 = indexWeight ((k₁ + 2) :: k₂ :: rest) ↔
          j' + 1 = indexWeight ((k₁ + 1) :: k₂ :: rest) := by
        simp only [indexWeight_cons]; omega
      simp only [hiff1, hiff2]
termination_by k.sum

private lemma hasDerivAt_comp_real_mul {f : ℂ → ℂ} {f' z : ℂ} {u : ℝ}
    (hf : HasDerivAt f f' ((u : ℂ) * z)) :
    HasDerivAt (fun t : ℝ ↦ f ((t : ℂ) * z)) (f' * z) u := by
  have h1 : HasDerivAt (fun t : ℝ ↦ (t : ℂ) * z) z u := by
    simpa [Complex.ofRealCLM_apply] using (Complex.ofRealCLM.hasDerivAt (x := u)).mul_const z
  have h2 : HasDerivAt (fun t : ℝ ↦ f ((t : ℂ) * z)) (z * f') u := hf.scomp u h1
  rwa [mul_comm] at h2

private lemma pathIntStep_eq_of_hasDerivAt_ball {F G f : ℂ → ℂ} {z : ℂ} (hz : ‖z‖ < 1)
    (hF0 : F 0 = 0) (hFdiff : ∀ w : ℂ, ‖w‖ < 1 → DifferentiableAt ℂ F w)
    (hF'cont : ContinuousOn (deriv F) (Metric.ball 0 1))
    (hderiv : ∀ w : ℂ, ‖w‖ < 1 → w ≠ 0 → HasDerivAt F (f w * G w) w) :
    F z = MultipleZeta.pathIntStep 0 f G z := by
  by_cases hz0 : z = 0
  · subst hz0; rw [hF0, MultipleZeta.pathIntStep_self]
  rw [MultipleZeta.pathIntStep_def]
  simp only [zero_add, sub_zero]
  have hball : ∀ u ∈ Set.Icc (0 : ℝ) 1, ‖(u : ℂ) * z‖ < 1 := fun u hu ↦ by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hu.1]
    calc u * ‖z‖ ≤ 1 * ‖z‖ := mul_le_mul_of_nonneg_right hu.2 (norm_nonneg z)
      _ = ‖z‖ := one_mul _
      _ < 1 := hz
  have hcongr : (∫ u in (0 : ℝ)..1, G ((u : ℂ) * z) * f ((u : ℂ) * z) * z) =
      ∫ u in (0 : ℝ)..1, deriv F ((u : ℂ) * z) * z := by
    refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun u hu ↦ ?_)
    rw [Set.uIoc_of_le (zero_le_one' ℝ)] at hu
    have huw : ‖(u : ℂ) * z‖ < 1 := hball u ⟨hu.1.le, hu.2⟩
    have hne : (u : ℂ) * z ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr hu.1.ne') hz0
    rw [(hderiv _ huw hne).deriv, mul_comm (f _)]
  rw [hcongr]
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun u : ℝ ↦ F ((u : ℂ) * z)) (f' := fun u : ℝ ↦ deriv F ((u : ℂ) * z) * z)
    (a := 0) (b := 1)
    (fun u hu ↦ by
      rw [Set.uIcc_of_le (zero_le_one' ℝ)] at hu
      exact hasDerivAt_comp_real_mul (hFdiff _ (hball u hu)).hasDerivAt)
    (ContinuousOn.intervalIntegrable (by
      rw [Set.uIcc_of_le (zero_le_one' ℝ)]
      refine (hF'cont.comp (Complex.continuous_ofReal.mul continuous_const).continuousOn
        fun u hu ↦ ?_).mul continuousOn_const
      rw [Metric.mem_ball, dist_zero_right]
      exact hball u hu))
  rw [hftc]; simp [hF0]

private lemma continuousOn_deriv_interpolatedMultipleTLog {N a : ℕ} (ha1 : 1 ≤ a) (haN : a ≤ N)
    (r : ℂ) {k₁ : ℕ} {rest : List ℕ} (hk : IsIndex (k₁ :: rest)) :
    ContinuousOn (deriv (interpolatedMultipleTLog N a r (k₁ :: rest))) (Metric.ball 0 1) := by
  rw [continuousOn_iff_continuous_domRestrict]
  refine continuous_iff_continuousAt.mpr fun ⟨z, hz⟩ ↦ ?_
  rw [Metric.mem_ball, dist_zero_right] at hz
  set ρ : ℝ := (‖z‖ + 1) / 2 with hρ_def
  have hρ0 : 0 < ρ := by rw [hρ_def]; linarith [norm_nonneg z]
  have hρ1 : ρ < 1 := by rw [hρ_def]; linarith
  have hcont_ball : ContinuousOn (fun y : ℂ ↦
      ∑' q : ℕ, interpTLogShiftCoeff N a r (k₁ :: rest) q * ((q * N + a : ℕ) : ℂ) *
        y ^ (q * N + a - 1)) (Metric.ball 0 ρ) := by
    refine continuousOn_tsum (fun q ↦ (continuous_const.mul (continuous_pow _)).continuousOn)
      ((summable_succ_pow_mul_geom 1 hρ0 hρ1).mul_left
        ((2 + ‖r‖) ^ rest.length * ((N + a : ℕ) : ℝ) * ρ⁻¹))
      (fun q y hy ↦ ?_)
    rw [Metric.mem_ball, dist_zero_right] at hy
    rw [isIndex_cons] at hk
    have hc := norm_interpTLogShiftCoeff_le_pow ha1 haN r hk.1 hk.2 q
    have hρm := pow_shift_sub_one_le ha1 haN hρ0 hρ1 q
    have hem : ((q * N + a : ℕ) : ℝ) ≤ (q + 1 : ℝ) * ((N + a : ℕ) : ℝ) := by
      exact_mod_cast (by nlinarith : q * N + a ≤ (q + 1) * (N + a))
    rw [norm_mul, norm_mul, Complex.norm_natCast, norm_pow]
    calc ‖interpTLogShiftCoeff N a r (k₁ :: rest) q‖ * ((q * N + a : ℕ) : ℝ) *
            ‖y‖ ^ (q * N + a - 1)
        ≤ (2 + ‖r‖) ^ rest.length * ((q + 1 : ℝ) * ((N + a : ℕ) : ℝ)) * (ρ⁻¹ * ρ ^ q) := by
          gcongr
          exact (pow_le_pow_left₀ (norm_nonneg y) hy.le _).trans hρm
      _ = (2 + ‖r‖) ^ rest.length * ((N + a : ℕ) : ℝ) * ρ⁻¹ * ((q + 1 : ℝ) ^ 1 * ρ ^ q) := by
          rw [pow_one]; ring
  have hcont_at : ContinuousAt (deriv (interpolatedMultipleTLog N a r (k₁ :: rest))) z := by
    have hzρ : z ∈ Metric.ball (0 : ℂ) ρ := by
      rw [Metric.mem_ball, dist_zero_right, hρ_def]; linarith
    refine (hcont_ball.continuousAt (Metric.isOpen_ball.mem_nhds hzρ)).congr ?_
    filter_upwards [Metric.isOpen_ball.mem_nhds hzρ] with y hy
    rw [Metric.mem_ball, dist_zero_right] at hy
    exact (hasDerivAt_interpolatedMultipleTLog_tsum ha1 haN r hk (hy.trans hρ1)).deriv.symm
  exact hcont_at.comp continuous_subtype_val.continuousAt

/-- Iterated integral representation of the interpolated level-$N$ multiple $t$-polylogarithm:
for $1 \le a \le N$, any positive index $\mathbf{k}$, and $|z| < 1$,
$$\mathcal{L}_{N,a}^r(\mathbf{k}; z) =
  \int_{z > z_1 > \cdots > z_k > 0} \prod_{i=1}^k f_i(z_i)\,dz_i.$$ -/
theorem interpolatedMultipleTLog_eq_iteratedIntegral {N a : ℕ} (ha1 : 1 ≤ a) (haN : a ≤ N)
    (r : ℂ) {k : List ℕ} (hk : IsIndex k) {z : ℂ} (hz : ‖z‖ < 1) :
    interpolatedMultipleTLog N a r k z = MultipleZeta.iteratedIntegral 0 z (tLogForms N a r k) := by
  match k with
  | [] => simp
  | 0 :: _ => rw [isIndex_cons] at hk; omega
  | [1] =>
    rw [tLogForms_singleton_one]
    have hstep := pathIntStep_eq_of_hasDerivAt_ball (F := interpolatedMultipleTLog N a r [1])
      (G := fun _ ↦ 1) (f := fun t ↦ t ^ (a - 1) / (1 - t ^ N)) hz
      (interpolatedMultipleTLog_cons_zero N a r 1 [])
      (fun w hw ↦ (hasDerivAt_interpolatedMultipleTLog_singleton_one ha1 haN r hw).differentiableAt)
      (continuousOn_deriv_interpolatedMultipleTLog ha1 haN r hk)
      (fun w hw _ ↦ by
        simpa only [mul_one] using hasDerivAt_interpolatedMultipleTLog_singleton_one ha1 haN r hw)
    simpa only [MultipleZeta.iteratedIntegral_singleton, MultipleZeta.pathIntStep_def, one_mul]
      using hstep
  | [k₁ + 2] =>
    have hk' : IsIndex [k₁ + 1] := isIndex_cons.mpr ⟨by omega, isIndex_nil⟩
    rw [tLogForms_singleton_add_two, MultipleZeta.iteratedIntegral_concat]
    have hstep := pathIntStep_eq_of_hasDerivAt_ball (F := interpolatedMultipleTLog N a r [k₁ + 2])
      (G := interpolatedMultipleTLog N a r [k₁ + 1]) (f := fun t ↦ 1 / t) hz
      (interpolatedMultipleTLog_cons_zero N a r (k₁ + 2) [])
      (fun w hw ↦ (hasDerivAt_interpolatedMultipleTLog_tsum ha1 haN r hk hw).differentiableAt)
      (continuousOn_deriv_interpolatedMultipleTLog ha1 haN r hk)
      (fun w hw hw0 ↦ by
        simpa only [one_div, show k₁ + 2 - 1 = k₁ + 1 by omega] using
          hasDerivAt_interpolatedMultipleTLog_head_gt_one ha1 haN r (by omega) hk hw hw0)
    rw [hstep, MultipleZeta.pathIntStep_def, MultipleZeta.pathIntStep_def]
    refine intervalIntegral.integral_congr fun u hu ↦ ?_
    rw [Set.uIcc_of_le (zero_le_one' ℝ)] at hu
    have huw : ‖(u : ℂ) * z‖ < 1 := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hu.1]
      exact (mul_le_mul_of_nonneg_right hu.2 (norm_nonneg z)).trans_lt (by simpa using hz)
    simp only [zero_add, sub_zero]
    rw [interpolatedMultipleTLog_eq_iteratedIntegral ha1 haN r hk' huw]
  | 1 :: k₂ :: rest =>
    rw [isIndex_cons] at hk
    rw [tLogForms_one_cons, MultipleZeta.iteratedIntegral_concat]
    have hstep := pathIntStep_eq_of_hasDerivAt_ball
      (F := interpolatedMultipleTLog N a r (1 :: k₂ :: rest))
      (G := interpolatedMultipleTLog N a r (k₂ :: rest))
      (f := fun t ↦ r / t + t ^ (N - 1) / (1 - t ^ N)) hz
      (interpolatedMultipleTLog_cons_zero N a r 1 (k₂ :: rest))
      (fun w hw ↦ (hasDerivAt_interpolatedMultipleTLog_tsum ha1 haN r
        (isIndex_cons.mpr hk) hw).differentiableAt)
      (continuousOn_deriv_interpolatedMultipleTLog ha1 haN r (isIndex_cons.mpr hk))
      (fun w hw hw0 ↦ hasDerivAt_interpolatedMultipleTLog_head_one_cons ha1 haN r hk.2 hw hw0)
    rw [hstep, MultipleZeta.pathIntStep_def, MultipleZeta.pathIntStep_def]
    refine intervalIntegral.integral_congr fun u hu ↦ ?_
    rw [Set.uIcc_of_le (zero_le_one' ℝ)] at hu
    have huw : ‖(u : ℂ) * z‖ < 1 := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hu.1]
      exact (mul_le_mul_of_nonneg_right hu.2 (norm_nonneg z)).trans_lt (by simpa using hz)
    simp only [zero_add, sub_zero]
    rw [interpolatedMultipleTLog_eq_iteratedIntegral ha1 haN r hk.2 huw]
  | (k₁ + 2) :: k₂ :: rest =>
    rw [isIndex_cons] at hk
    have hk' : IsIndex ((k₁ + 1) :: k₂ :: rest) := isIndex_cons.mpr ⟨by omega, hk.2⟩
    rw [tLogForms_add_two_cons, MultipleZeta.iteratedIntegral_concat]
    have hstep := pathIntStep_eq_of_hasDerivAt_ball
      (F := interpolatedMultipleTLog N a r ((k₁ + 2) :: k₂ :: rest))
      (G := interpolatedMultipleTLog N a r ((k₁ + 1) :: k₂ :: rest))
      (f := fun t ↦ 1 / t) hz
      (interpolatedMultipleTLog_cons_zero N a r (k₁ + 2) (k₂ :: rest))
      (fun w hw ↦ (hasDerivAt_interpolatedMultipleTLog_tsum ha1 haN r
        (isIndex_cons.mpr hk) hw).differentiableAt)
      (continuousOn_deriv_interpolatedMultipleTLog ha1 haN r (isIndex_cons.mpr hk))
      (fun w hw hw0 ↦ by
        simpa only [one_div, show k₁ + 2 - 1 = k₁ + 1 by omega] using
          hasDerivAt_interpolatedMultipleTLog_head_gt_one ha1 haN r (by omega)
            (isIndex_cons.mpr hk) hw hw0)
    rw [hstep, MultipleZeta.pathIntStep_def, MultipleZeta.pathIntStep_def]
    refine intervalIntegral.integral_congr fun u hu ↦ ?_
    rw [Set.uIcc_of_le (zero_le_one' ℝ)] at hu
    have huw : ‖(u : ℂ) * z‖ < 1 := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hu.1]
      exact (mul_le_mul_of_nonneg_right hu.2 (norm_nonneg z)).trans_lt (by simpa using hz)
    simp only [zero_add, sub_zero]
    rw [interpolatedMultipleTLog_eq_iteratedIntegral ha1 haN r hk' huw]
termination_by k.sum

/-! ### 3. Fixed-Weight-Depth-Height Derivative Equations Eqs. (2.2) and (2.3) -/

/-- Decrement the leading entry of an index list. -/
def decHead : List ℕ → List ℕ
  | [] => []
  | k₁ :: rest => (k₁ - 1) :: rest

/-- `decHead` on the empty list is empty. -/
@[simp] theorem decHead_nil : decHead [] = [] := by rfl

/-- `decHead` on a nonempty list decrements the head entry by $1$. -/
@[simp] theorem decHead_cons (k₁ : ℕ) (rest : List ℕ) :
    decHead (k₁ :: rest) = (k₁ - 1) :: rest := by rfl

/-- Every admissible index of weight $k$, depth $n$, and height $s$ belongs to `indexSet k n s`. -/
theorem admissibleIndexSet_subset_indexSet (k n s : ℕ) :
    admissibleIndexSet k n s ⊆ indexSet k n s := fun _ hl ↦ by
  rcases mem_admissibleIndexSet.mp hl with ⟨ha, hw, hd, hh⟩
  exact mem_indexSet.mpr ⟨ha.isIndex, hw, hd, hh⟩

private lemma image_decHead_admissibleIndexSet {k n s : ℕ} (_hkn : n + s ≤ k) (hs1 : 1 ≤ s)
    (hsn : s ≤ n) :
    (admissibleIndexSet k n s).image decHead =
      (indexSet (k - 1) n (s - 1) \ admissibleIndexSet (k - 1) n (s - 1)) ∪
        admissibleIndexSet (k - 1) n s := by
  ext l
  simp only [Finset.mem_image, Finset.mem_union, Finset.mem_sdiff, mem_admissibleIndexSet,
    mem_indexSet]
  constructor
  · rintro ⟨idx, ⟨hadm, hw, hd, hh⟩, rfl⟩
    cases idx with
    | nil => exact (isAdmissible_nil hadm).elim
    | cons k₁ rest =>
      rw [isAdmissible_cons] at hadm
      simp only [indexWeight_cons, indexDepth_cons, indexHeight_cons, hadm.1,
        ↓reduceIte] at hw hd hh
      by_cases hk1 : k₁ = 2
      · subst hk1
        left
        refine ⟨⟨isIndex_cons.mpr ⟨le_rfl, hadm.2⟩, ?_, ?_, ?_⟩, ?_⟩
        · simp [decHead_cons, indexWeight_cons]; omega
        · simp [decHead_cons, indexDepth_cons]; omega
        · simp [decHead_cons, indexHeight_cons]; omega
        · rintro ⟨h2, _, _, _⟩; simp [decHead_cons, isAdmissible_cons] at h2
      · right
        have hk3 : 3 ≤ k₁ := by omega
        refine ⟨isAdmissible_cons.mpr ⟨by omega, hadm.2⟩, ?_, ?_, ?_⟩
        · simp [decHead_cons, indexWeight_cons]; omega
        · simp [decHead_cons, indexDepth_cons]; omega
        · simp only [decHead_cons, indexHeight_cons, show 2 ≤ k₁ - 1 by omega, ↓reduceIte]; omega
  · rintro (⟨⟨hi, hw, hd, hh⟩, hna⟩ | ⟨hadm, hw, hd, hh⟩)
    · cases l with
      | nil => simp [indexDepth_def] at hd; omega
      | cons l₁ rest =>
        rw [isIndex_cons] at hi
        have hl1 : l₁ = 1 := by
          by_contra hne
          apply hna
          exact ⟨isAdmissible_cons.mpr ⟨by omega, hi.2⟩, hw, hd, hh⟩
        subst hl1
        refine ⟨2 :: rest, ⟨isAdmissible_cons.mpr ⟨le_rfl, hi.2⟩, ?_, ?_, ?_⟩, rfl⟩
        · simp only [indexWeight_cons] at hw ⊢; omega
        · simp only [indexDepth_cons] at hd ⊢; omega
        · simp only [indexHeight_cons] at hh ⊢; split_ifs at hh ⊢ <;> omega
    · cases l with
      | nil => exact (isAdmissible_nil hadm).elim
      | cons l₁ rest =>
        rw [isAdmissible_cons] at hadm
        refine ⟨(l₁ + 1) :: rest, ⟨isAdmissible_cons.mpr ⟨by omega, hadm.2⟩, ?_, ?_, ?_⟩,
          by simp [decHead_cons]⟩
        · simp only [indexWeight_cons] at hw ⊢; omega
        · simp only [indexDepth_cons] at hd ⊢; omega
        · simp only [indexHeight_cons, hadm.1, show 2 ≤ l₁ + 1 by omega, ↓reduceIte] at hh ⊢
          omega

/-- Sum reindexing identity for decrementing the head entry over `admissibleIndexSet k n s`. -/
theorem sum_decHead_admissibleIndexSet {k n s : ℕ} (hkn : n + s ≤ k) (hs1 : 1 ≤ s)
    (hsn : s ≤ n) (f : List ℕ → ℂ) :
    (∑ idx ∈ admissibleIndexSet k n s, f (decHead idx)) =
      (∑ idx ∈ indexSet (k - 1) n (s - 1), f idx) +
      (∑ idx ∈ admissibleIndexSet (k - 1) n s, f idx) -
      (∑ idx ∈ admissibleIndexSet (k - 1) n (s - 1), f idx) := by
  have hinj : Set.InjOn decHead (admissibleIndexSet k n s : Set (List ℕ)) := by
    intro a ha b hb hab
    have ha' := (mem_admissibleIndexSet.mp ha).1
    have hb' := (mem_admissibleIndexSet.mp hb).1
    cases a with
    | nil => exact (isAdmissible_nil ha').elim
    | cons a₁ as =>
      cases b with
      | nil => exact (isAdmissible_nil hb').elim
      | cons b₁ bs =>
        rw [isAdmissible_cons] at ha' hb'
        simp only [decHead_cons, List.cons.injEq] at hab
        exact congrArg₂ List.cons (by omega) hab.2
  have hdisj : Disjoint
      (indexSet (k - 1) n (s - 1) \ admissibleIndexSet (k - 1) n (s - 1))
      (admissibleIndexSet (k - 1) n s) := by
    rw [Finset.disjoint_left]
    intro l hl1 hl2
    rw [Finset.mem_sdiff] at hl1
    rcases mem_admissibleIndexSet.mp hl2 with ⟨ha, _, _, hh⟩
    rcases mem_indexSet.mp hl1.1 with ⟨_, _, _, hh'⟩
    omega
  rw [← Finset.sum_image hinj, image_decHead_admissibleIndexSet hkn hs1 hsn,
    Finset.sum_union hdisj,
    Finset.sum_sdiff_eq_sub (admissibleIndexSet_subset_indexSet (k - 1) n (s - 1))]
  ring

/-- Non-admissible indices in `indexSet k n s` for $n \ge 2$ are obtained by prepending $1$ to
`indexSet (k - 1) (n - 1) s`. -/
theorem sdiff_indexSet_eq_image_one_cons {k n s : ℕ} (hkn : n + s ≤ k) (hsn : s ≤ n)
    (hn2 : 2 ≤ n) :
    indexSet k n s \ admissibleIndexSet k n s =
      (indexSet (k - 1) (n - 1) s).image (1 :: ·) := by
  ext l
  simp only [Finset.mem_sdiff, mem_indexSet, mem_admissibleIndexSet, Finset.mem_image]
  constructor
  · rintro ⟨⟨hi, hw, hd, hh⟩, hna⟩
    cases l with
    | nil => simp [indexDepth_def] at hd; omega
    | cons k₁ rest =>
      rw [isIndex_cons] at hi
      have hk1 : k₁ = 1 := by
        by_contra hne
        exact hna ⟨isAdmissible_cons.mpr ⟨by omega, hi.2⟩, hw, hd, hh⟩
      subst hk1
      refine ⟨rest, ⟨hi.2, ?_, ?_, ?_⟩, rfl⟩
      · simp only [indexWeight_cons] at hw; omega
      · simp only [indexDepth_cons] at hd; omega
      · simp only [indexHeight_cons] at hh; split_ifs at hh <;> omega
  · rintro ⟨rest, ⟨hi, hw, hd, hh⟩, rfl⟩
    refine ⟨⟨isIndex_cons.mpr ⟨le_rfl, hi⟩, ?_, ?_, ?_⟩, ?_⟩
    · simp only [indexWeight_cons]; omega
    · simp only [indexDepth_cons]; omega
    · simp only [indexHeight_cons]; split_ifs <;> omega
    · rintro ⟨ha, _, _, _⟩; rw [isAdmissible_cons] at ha; omega

/-- Derivative equation Eq. (2.2): for $k \ge n + s$, $n \ge s \ge 1$, and $0 < |z| < 1$,
$$\frac{d}{dz} X_0^r(k, n, s; z) = \frac{1}{z}\Big[X^r(k - 1, n, s - 1; z)
  + X_0^r(k - 1, n, s; z) - X_0^r(k - 1, n, s - 1; z)\Big].$$ -/
theorem hasDerivAt_sumInterpolatedTLog₀ {N a : ℕ} (ha1 : 1 ≤ a) (haN : a ≤ N) (r : ℂ)
    {k n s : ℕ} (hkn : n + s ≤ k) (hs1 : 1 ≤ s) (hsn : s ≤ n)
    {z : ℂ} (hz : ‖z‖ < 1) (hz0 : z ≠ 0) :
    HasDerivAt (sumInterpolatedTLog₀ N a r k n s)
      (z⁻¹ * (sumInterpolatedTLog N a r (k - 1) n (s - 1) z +
        sumInterpolatedTLog₀ N a r (k - 1) n s z -
        sumInterpolatedTLog₀ N a r (k - 1) n (s - 1) z)) z := by
  have hsum : HasDerivAt (fun w ↦ ∑ idx ∈ admissibleIndexSet k n s,
      interpolatedMultipleTLog N a r idx w)
      (∑ idx ∈ admissibleIndexSet k n s,
        z⁻¹ * interpolatedMultipleTLog N a r (decHead idx) z) z := by
    refine HasDerivAt.fun_sum fun idx hidx ↦ ?_
    have hadm := (mem_admissibleIndexSet.mp hidx).1
    cases idx with
    | nil => exact (isAdmissible_nil hadm).elim
    | cons k₁ rest =>
      have h2 := (isAdmissible_cons.mp hadm).1
      exact hasDerivAt_interpolatedMultipleTLog_head_gt_one ha1 haN r h2 hadm.isIndex hz hz0
  convert hsum using 1
  · ext w; exact sumInterpolatedTLog₀_def N a r k n s w
  · rw [← Finset.mul_sum, sum_decHead_admissibleIndexSet hkn hs1 hsn
      (fun idx ↦ interpolatedMultipleTLog N a r idx z)]
    simp only [sumInterpolatedTLog_def, sumInterpolatedTLog₀_def]

/-- Derivative equation Eq. (2.3): for $k \ge n + s$, $n \ge s \ge 0$, $n \ge 2$, and
$0 < |z| < 1$,
$$\frac{d}{dz}\Big[X^r(k, n, s; z) - X_0^r(k, n, s; z)\Big] =
  \left(\frac{r}{z} + \frac{z^{N-1}}{1 - z^N}\right) X^r(k - 1, n - 1, s; z).$$ -/
theorem hasDerivAt_sumInterpolatedTLog_sub_sumInterpolatedTLog₀ {N a : ℕ} (ha1 : 1 ≤ a)
    (haN : a ≤ N) (r : ℂ) {k n s : ℕ} (hkn : n + s ≤ k) (hsn : s ≤ n) (hn2 : 2 ≤ n)
    {z : ℂ} (hz : ‖z‖ < 1) (hz0 : z ≠ 0) :
    HasDerivAt (fun w ↦ sumInterpolatedTLog N a r k n s w - sumInterpolatedTLog₀ N a r k n s w)
      ((r / z + z ^ (N - 1) / (1 - z ^ N)) * sumInterpolatedTLog N a r (k - 1) (n - 1) s z) z := by
  have heq : (fun w ↦ sumInterpolatedTLog N a r k n s w - sumInterpolatedTLog₀ N a r k n s w) =
      fun w ↦ ∑ idx ∈ indexSet (k - 1) (n - 1) s,
        interpolatedMultipleTLog N a r (1 :: idx) w := by
    ext w
    rw [sumInterpolatedTLog_def, sumInterpolatedTLog₀_def,
      ← Finset.sum_sdiff_eq_sub (admissibleIndexSet_subset_indexSet k n s),
      sdiff_indexSet_eq_image_one_cons hkn hsn hn2,
      Finset.sum_image (fun _ _ _ _ h ↦ (List.cons.inj h).2)]
  rw [heq]
  have hsum : HasDerivAt (fun w ↦ ∑ idx ∈ indexSet (k - 1) (n - 1) s,
      interpolatedMultipleTLog N a r (1 :: idx) w)
      (∑ idx ∈ indexSet (k - 1) (n - 1) s,
        (r / z + z ^ (N - 1) / (1 - z ^ N)) * interpolatedMultipleTLog N a r idx z) z := by
    refine HasDerivAt.fun_sum fun idx hidx ↦ ?_
    rcases mem_indexSet.mp hidx with ⟨hi, _, hd, _⟩
    cases idx with
    | nil => simp [indexDepth_def] at hd; omega
    | cons k₂ rest =>
      exact hasDerivAt_interpolatedMultipleTLog_head_one_cons ha1 haN r hi hz hz0
  convert hsum using 1
  rw [← Finset.mul_sum, sumInterpolatedTLog_def]

end Papers.arxiv_2504_14599
