module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yue Wang, Xiao-Ming Zhang, Xiao Yuan, Qi
   Zhao, "Efficient Preparation of Quantum States via Randomized Truncation", arXiv:2510.12247,
   https://arxiv.org/abs/2510.12247. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import Papers.arxiv_2510_12247.Defs
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Decay Models for `ℓ¹`-Smallness and Resource Savings Analysis

This module formalizes:
* Appendix B (`main.tex`, L584–629; `arXiv:2510.12247`):
  - The Cauchy–Schwarz bound `S ≤ √|B| ε` (`eq:cs`) and its sharpness on uniform tails.
  - Counterexamples showing that one-sided upper bounds `|α|_(k) ≤ C r^(k-1)` or
    `|α|_(k) ≤ C k^(-r)` alone do not imply a dimension-free ratio `S / ε`, paired with sharp
    repairs under exact decay, two-sided decay, and geometric ratio decay
    (`|α|_(k+1) ≤ r |α|_(k)`).
  - Exact geometric-decay identity and bound `S / ε ≤ √((1 + r) / (1 - r))` (`eq:geom`).
  - Power-law decay asymptotics in all three regimes (`eq:power`):
    * `r > 1`: `S_K / ε_K ≤ ζ(r) / √ζ(2r)` and `S_K / ε_K → ζ(r) / √ζ(2r)`;
    * `r = 1`: `S_K / ε_K` diverges like `log K` with exact constant `1 / √ζ(2)`;
    * `1/2 < r < 1`: `S_K / ε_K` diverges like `K^(1 - r)` with exact constant
      `1 / ((1 - r) √ζ(2r))`.
* Main text "Resource Savings" (L315–323):
  - Tail `ℓ²` scaling `ε(K) = Θ(K^((1 - 2r)/2))` for power-law decay `r > 1`.
  - Inversion of `ε(K)` for target accuracy `τ`:
    * Exponential decay: `K_det(τ) / K_rand(τ) → 2` as `τ → 0⁺`.
    * Power-law decay (`r > 1`): `K_det(τ) = Θ(τ^(-2 / (2r - 1)))`,
      `K_rand(τ) = Θ(τ^(-1 / (2r - 1)))`, and `K_det(τ) / K_rand(τ) = Θ(τ^(-1 / (2r - 1)))`.

## Main results

* `tailL1_le_sqrt_card_mul_tailL2`, `tailL1_div_tailL2_const_eq_sqrt_card`: Cauchy–Schwarz bound
  and tightness (`eq:cs`).
* `counterexample_one_sided_geometric_decay`, `exists_one_sided_geometric_ratio_gt`,
  `exists_one_sided_power_law_ratio_gt`: counterexamples to literal one-sided decay bounds.
* `geometric_l1_l2_ratio_eq`, `geometric_l1_l2_ratio_le`,
  `l1_le_sqrt_ratio_mul_l2_of_ratio_decay`, `l1_le_of_two_sided_geometric_decay`: geometric-decay
  `ℓ¹`-smallness bounds (`eq:geom`).
* `powerLaw_l1_l2_ratio_le_zeta`, `tendsto_powerLaw_l1_l2_ratio_zeta`,
  `tendsto_powerLaw_one_div_log`, `tendsto_powerLaw_subcritical_div_rpow`: power-law decay
  dichotomy (`eq:power`).
* `geometric_resource_savings_tendsto_two`, `powerLaw_resource_savings_bounds`: resource-savings
  comparisons (L315–323).
-/

public section

namespace Papers.arxiv_2510_12247

open Finset Filter Topology

/-! ### Cauchy–Schwarz bound and sharpness (Appendix B, Eq. `eq:cs`, L584–590) -/

/-- **Cauchy–Schwarz bound** (`eq:cs`, L586–588): `S ≤ √|B| · ε`. -/
theorem tailL1_le_sqrt_card_mul_tailL2 {ι : Type*} (α : ι → ℂ) (B : Finset ι) :
    tailL1 α B ≤ Real.sqrt (B.card : ℝ) * tailL2 α B := by
  have hcs := Real.sum_mul_le_sqrt_mul_sqrt B (fun _ ↦ (1 : ℝ)) (fun j ↦ ‖α j‖)
  simpa only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one, ← tailL1_eq_sum,
    ← tailL2Sq_eq_sum, ← tailL2_eq_sqrt] using hcs

/-- Tightness of Cauchy–Schwarz: for a uniform nonzero tail on `B`, `S / ε = √|B|`. -/
theorem tailL1_div_tailL2_const_eq_sqrt_card {ι : Type*} (α : ι → ℂ) {B : Finset ι}
    (hB : B.Nonempty) {v : ℝ} (hv : 0 < v) (hconst : ∀ j ∈ B, ‖α j‖ = v) :
    tailL1 α B / tailL2 α B = Real.sqrt (B.card : ℝ) := by
  have hcard : (0 : ℝ) < (B.card : ℝ) := Nat.cast_pos.mpr hB.card_pos
  have hS : tailL1 α B = (B.card : ℝ) * v := by
    rw [tailL1_eq_sum, Finset.sum_congr rfl fun j hj ↦ hconst j hj, Finset.sum_const, nsmul_eq_mul]
  have hε : tailL2 α B = Real.sqrt (B.card : ℝ) * v := by
    rw [tailL2_eq_sqrt, tailL2Sq_eq_sum,
      Finset.sum_congr rfl fun j hj ↦ by rw [hconst j hj],
      Finset.sum_const, nsmul_eq_mul, Real.sqrt_mul hcard.le, Real.sqrt_sq hv.le]
  rw [hS, hε]
  have hsq : Real.sqrt (B.card : ℝ) * Real.sqrt (B.card : ℝ) = (B.card : ℝ) :=
    Real.mul_self_sqrt hcard.le
  have hsqrt_ne : Real.sqrt (B.card : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hcard).ne'
  field_simp [hv.ne', hsqrt_ne]
  nlinarith [hsq]

/-! ### Counterexamples to one-sided decay bounds (Formalization Note for L599–627) -/

/-- Concrete counterexample showing that the literal one-sided geometric upper bound
`|α|_(k) ≤ C r^(k-1)` (L599) does not imply `S / ε ≤ √((1 + r) / (1 - r))` (L603–607):
for `K = 4`, `r = 1/2`, `C = 1`, the positive nonincreasing sequence `a_k = 1/8` satisfies
`a_k ≤ (1/2)^k` for all `k ∈ {0, 1, 2, 3}`, yet `S / ε = 2 > √3 = √((1 + 1/2) / (1 - 1/2))`. -/
theorem counterexample_one_sided_geometric_decay :
    let r : ℝ := 1 / 2
    let C : ℝ := 1
    let a : Fin 4 → ℝ := fun _ ↦ 1 / 8
    Antitone a ∧
      (∀ k : Fin 4, 0 < a k) ∧
      (∀ k : Fin 4, a k ≤ C * r ^ (k : ℕ)) ∧
      Real.sqrt ((1 + r) / (1 - r)) < (∑ k : Fin 4, a k) / Real.sqrt (∑ k : Fin 4, a k ^ 2) := by
  intro r C a
  refine ⟨fun _ _ _ ↦ le_rfl, fun _ ↦ by norm_num [a], ?_, ?_⟩
  · intro k
    fin_cases k <;> norm_num [a, C, r]
  · have hsum : (∑ k : Fin 4, a k) = 1 / 2 := by
      simp [a]
      norm_num
    have hsq : (∑ k : Fin 4, a k ^ 2) = 1 / 16 := by
      simp [a]
      norm_num
    rw [hsum, hsq]
    have hsqrt16 : Real.sqrt (1 / 16 : ℝ) = 1 / 4 := by
      rw [show (1 / 16 : ℝ) = (1 / 4) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [hsqrt16]
    have hlhs : Real.sqrt ((1 + r) / (1 - r)) = Real.sqrt 3 := by
      congr 1
      norm_num [r]
    rw [hlhs]
    have h4 : (1 / 2 : ℝ) / (1 / 4) = 2 := by norm_num
    rw [h4]
    calc
      Real.sqrt 3 < Real.sqrt 4 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
      _ = 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

/-- General unboundedness under a one-sided geometric upper bound: for any `M : ℝ`, `0 < r < 1`,
and `C > 0`, there is a positive nonincreasing finite tail satisfying `a_k ≤ C r^k` whose ratio
`S / ε` strictly exceeds `M`. -/
theorem exists_one_sided_geometric_ratio_gt (M : ℝ) {r C : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (hC : 0 < C) :
    ∃ (K : ℕ) (_ : 0 < K) (a : Fin K → ℝ),
      Antitone a ∧ (∀ k, 0 < a k) ∧ (∀ k : Fin K, a k ≤ C * r ^ (k : ℕ)) ∧
        M < (∑ k, a k) / Real.sqrt (∑ k, a k ^ 2) := by
  obtain ⟨N, hN⟩ := exists_nat_gt (max M 0 ^ 2)
  let K : ℕ := max N 1
  have hK_pos : 0 < K := lt_of_lt_of_le zero_lt_one (le_max_right N 1)
  have hK_gt : max M 0 ^ 2 < (K : ℝ) :=
    lt_of_lt_of_le hN (Nat.cast_le.mpr (le_max_left N 1))
  let v : ℝ := C * r ^ K
  have hv_pos : 0 < v := mul_pos hC (pow_pos hr0 K)
  refine ⟨K, hK_pos, fun _ ↦ v, fun _ _ _ ↦ le_rfl, fun _ ↦ hv_pos, ?_, ?_⟩
  · intro k
    exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hr0.le hr1.le k.isLt.le) hC.le
  · have hsum : (∑ _ : Fin K, v) = (K : ℝ) * v := by simp
    have hsq : (∑ _ : Fin K, v ^ 2) = (K : ℝ) * v ^ 2 := by simp
    have hK_real_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK_pos
    rw [hsum, hsq, Real.sqrt_mul hK_real_pos.le, Real.sqrt_sq hv_pos.le]
    have hratio : (K : ℝ) * v / (Real.sqrt (K : ℝ) * v) = Real.sqrt (K : ℝ) := by
      have hsqrt_ne : Real.sqrt (K : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hK_real_pos).ne'
      field_simp [hv_pos.ne', hsqrt_ne]
      exact (Real.sq_sqrt hK_real_pos.le).symm
    rw [hratio]
    calc
      M ≤ max M 0 := le_max_left M 0
      _ = Real.sqrt (max M 0 ^ 2) := (Real.sqrt_sq (le_max_right M 0)).symm
      _ < Real.sqrt (K : ℝ) := Real.sqrt_lt_sqrt (sq_nonneg _) hK_gt

/-- General unboundedness under a one-sided power-law upper bound: for any `M : ℝ`, `r > 0`, and
`C > 0`, there is a positive nonincreasing finite tail satisfying `a_k ≤ C (k + 1)^(-r)` whose
ratio `S / ε` strictly exceeds `M`. -/
theorem exists_one_sided_power_law_ratio_gt (M : ℝ) {r C : ℝ} (hr : 0 < r) (hC : 0 < C) :
    ∃ (K : ℕ) (_ : 0 < K) (a : Fin K → ℝ),
      Antitone a ∧ (∀ k, 0 < a k) ∧
        (∀ k : Fin K, a k ≤ C * ((k : ℕ) + 1 : ℝ) ^ (-r)) ∧
        M < (∑ k, a k) / Real.sqrt (∑ k, a k ^ 2) := by
  obtain ⟨N, hN⟩ := exists_nat_gt (max M 0 ^ 2)
  let K : ℕ := max N 1
  have hK_pos : 0 < K := lt_of_lt_of_le zero_lt_one (le_max_right N 1)
  have hK_gt : max M 0 ^ 2 < (K : ℝ) :=
    lt_of_lt_of_le hN (Nat.cast_le.mpr (le_max_left N 1))
  have hK_real_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK_pos
  let v : ℝ := C * (K : ℝ) ^ (-r)
  have hv_pos : 0 < v := mul_pos hC (Real.rpow_pos_of_pos hK_real_pos _)
  refine ⟨K, hK_pos, fun _ ↦ v, fun _ _ _ ↦ le_rfl, fun _ ↦ hv_pos, ?_, ?_⟩
  · intro k
    have hk_pos : (0 : ℝ) < ((k : ℕ) + 1 : ℝ) := by positivity
    have hk_le : ((k : ℕ) + 1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast k.isLt
    have hrpow : (K : ℝ) ^ (-r) ≤ ((k : ℕ) + 1 : ℝ) ^ (-r) := by
      rw [Real.rpow_neg hK_real_pos.le, Real.rpow_neg hk_pos.le]
      exact inv_anti₀ (Real.rpow_pos_of_pos hk_pos r)
        (Real.rpow_le_rpow hk_pos.le hk_le hr.le)
    exact mul_le_mul_of_nonneg_left hrpow hC.le
  · have hsum : (∑ _ : Fin K, v) = (K : ℝ) * v := by simp
    have hsq : (∑ _ : Fin K, v ^ 2) = (K : ℝ) * v ^ 2 := by simp
    rw [hsum, hsq, Real.sqrt_mul hK_real_pos.le, Real.sqrt_sq hv_pos.le]
    have hratio : (K : ℝ) * v / (Real.sqrt (K : ℝ) * v) = Real.sqrt (K : ℝ) := by
      have hsqrt_ne : Real.sqrt (K : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hK_real_pos).ne'
      field_simp [hv_pos.ne', hsqrt_ne]
      exact (Real.sq_sqrt hK_real_pos.le).symm
    rw [hratio]
    calc
      M ≤ max M 0 := le_max_left M 0
      _ = Real.sqrt (max M 0 ^ 2) := (Real.sqrt_sq (le_max_right M 0)).symm
      _ < Real.sqrt (K : ℝ) := Real.sqrt_lt_sqrt (sq_nonneg _) hK_gt

/-! ### Geometric (exponential) decay bounds (Appendix B, Eq. `eq:geom`, L597–609) -/

/-- Exact geometric-series `ℓ¹ / ℓ²` ratio identity (Appendix B, Eq. (27), L603–607):
for `K ≥ 1`, `0 < r < 1`, and `C > 0`,
`(∑_{k < K} C r^k) / √(∑_{k < K} (C r^k)²) = ((1 - r^K) / (1 - r)) √((1 - r²) / (1 - r^(2K)))`. -/
theorem geometric_l1_l2_ratio_eq {K : ℕ} (hK : 0 < K) {r C : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (hC : 0 < C) :
    (∑ k ∈ range K, C * r ^ k) / Real.sqrt (∑ k ∈ range K, (C * r ^ k) ^ 2) =
      (1 - r ^ K) / (1 - r) * Real.sqrt ((1 - r ^ 2) / (1 - r ^ (2 * K))) := by
  have hr_ne : r ≠ 1 := hr1.ne
  have hr2_lt : r ^ 2 < 1 := by nlinarith
  have hr2_ne : r ^ 2 ≠ 1 := hr2_lt.ne
  have h1r_pos : 0 < 1 - r := by linarith
  have h1r2_pos : 0 < 1 - r ^ 2 := by nlinarith
  have hrK_lt : r ^ K < 1 := pow_lt_one₀ hr0.le hr1 hK.ne'
  have h1rK_pos : 0 < 1 - r ^ K := by linarith
  have hr2K_lt : r ^ (2 * K) < 1 := pow_lt_one₀ hr0.le hr1 (by omega)
  have h1r2K_pos : 0 < 1 - r ^ (2 * K) := by linarith
  have hnum : ∑ k ∈ range K, C * r ^ k = C * ((1 - r ^ K) / (1 - r)) := by
    rw [← Finset.mul_sum, geom_sum_eq hr_ne]
    congr 1
    field_simp [sub_ne_zero.mpr hr_ne, sub_ne_zero.mpr hr_ne.symm]
    ring
  have hden_sum : ∑ k ∈ range K, (C * r ^ k) ^ 2 = C ^ 2 * ((1 - r ^ (2 * K)) / (1 - r ^ 2)) := by
    have hterm : ∑ k ∈ range K, (C * r ^ k) ^ 2 = C ^ 2 * ∑ k ∈ range K, (r ^ 2) ^ k := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      ring
    rw [hterm, geom_sum_eq hr2_ne]
    congr 1
    rw [show (r ^ 2) ^ K = r ^ (2 * K) by rw [← pow_mul]]
    field_simp [sub_ne_zero.mpr hr2_ne, sub_ne_zero.mpr hr2_ne.symm]
    ring
  rw [hnum, hden_sum, Real.sqrt_mul (sq_nonneg C), Real.sqrt_sq hC.le,
    Real.sqrt_div h1r2K_pos.le, Real.sqrt_div h1r2_pos.le]
  have hs1 : Real.sqrt (1 - r ^ 2) ≠ 0 := (Real.sqrt_pos.mpr h1r2_pos).ne'
  have hs2 : Real.sqrt (1 - r ^ (2 * K)) ≠ 0 := (Real.sqrt_pos.mpr h1r2K_pos).ne'
  field_simp [hC.ne', h1r_pos.ne', hs1, hs2]

/-- Dimension-free upper bound on the exact geometric-series ratio (Appendix B, Eq. (27), L606–607):
`((1 - r^K) / (1 - r)) √((1 - r²) / (1 - r^(2K))) ≤ √((1 + r) / (1 - r))`. -/
theorem geometric_l1_l2_ratio_le {K : ℕ} (hK : 0 < K) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    (1 - r ^ K) / (1 - r) * Real.sqrt ((1 - r ^ 2) / (1 - r ^ (2 * K))) ≤
      Real.sqrt ((1 + r) / (1 - r)) := by
  have h1r_pos : 0 < 1 - r := by linarith
  have hrK_pos : 0 < r ^ K := pow_pos hr0 K
  have hrK_lt : r ^ K < 1 := pow_lt_one₀ hr0.le hr1 hK.ne'
  have h1rK_pos : 0 < 1 - r ^ K := by linarith
  have h1prK_pos : 0 < 1 + r ^ K := by linarith
  have h1r2K_pos : 0 < 1 - r ^ (2 * K) := by
    have : 1 - r ^ (2 * K) = (1 - r ^ K) * (1 + r ^ K) := by
      rw [show r ^ (2 * K) = (r ^ K) ^ 2 by rw [← pow_mul, mul_comm]]
      ring
    nlinarith
  have hlhs_nonneg : 0 ≤ (1 - r ^ K) / (1 - r) * Real.sqrt ((1 - r ^ 2) / (1 - r ^ (2 * K))) :=
    mul_nonneg (div_nonneg h1rK_pos.le h1r_pos.le) (Real.sqrt_nonneg _)
  rw [← Real.sqrt_sq hlhs_nonneg]
  refine Real.sqrt_le_sqrt ?_
  rw [mul_pow, Real.sq_sqrt (div_nonneg (by nlinarith) h1r2K_pos.le)]
  have hfac : 1 - r ^ (2 * K) = (1 - r ^ K) * (1 + r ^ K) := by
    rw [show r ^ (2 * K) = (r ^ K) ^ 2 by rw [← pow_mul, mul_comm]]
    ring
  have hsq : ((1 - r ^ K) / (1 - r)) ^ 2 * ((1 - r ^ 2) / (1 - r ^ (2 * K))) =
      ((1 - r ^ K) / (1 + r ^ K)) * ((1 + r) / (1 - r)) := by
    rw [hfac]
    have h1r2 : 1 - r ^ 2 = (1 - r) * (1 + r) := by ring
    rw [h1r2]
    field_simp [h1r_pos.ne', h1rK_pos.ne', h1prK_pos.ne']
  rw [hsq]
  have hfrac_le : (1 - r ^ K) / (1 + r ^ K) ≤ 1 := by
    rw [div_le_one h1prK_pos]
    linarith
  calc
    (1 - r ^ K) / (1 + r ^ K) * ((1 + r) / (1 - r))
        ≤ 1 * ((1 + r) / (1 - r)) :=
          mul_le_mul_of_nonneg_right hfrac_le (div_nonneg (by linarith) h1r_pos.le)
    _ = (1 + r) / (1 - r) := one_mul _

/-- **Sharp repair of geometric decay (`eq:geom`)**: if a nonnegative finite sequence satisfies the
consecutive ratio decay condition `a (k + 1) ≤ r * a k` (`0 ≤ r < 1`), then unconditionally
`∑_{k < K} a_k ≤ √((1 + r) / (1 - r)) √(∑_{k < K} a_k²)`. -/
theorem l1_le_sqrt_ratio_mul_l2_of_ratio_decay (K : ℕ) (a : ℕ → ℝ) {r : ℝ} (hr0 : 0 ≤ r)
    (hr1 : r < 1) (ha_nonneg : ∀ k < K, 0 ≤ a k)
    (hratio : ∀ k, k + 1 < K → a (k + 1) ≤ r * a k) :
    ∑ k ∈ range K, a k ≤
      Real.sqrt ((1 + r) / (1 - r)) * Real.sqrt (∑ k ∈ range K, a k ^ 2) := by
  have h1r_pos : 0 < 1 - r := by linarith
  have hstep : ∀ i d, i + d < K → a (i + d) ≤ r ^ d * a i := by
    intro i d
    induction d with
    | zero => intro _; simp
    | succ d ih =>
      intro hid
      have h1 : a (i + d + 1) ≤ r * a (i + d) := hratio (i + d) (by omega)
      have h2 : a (i + d) ≤ r ^ d * a i := ih (by omega)
      calc
        a (i + (d + 1)) = a (i + d + 1) := by ring_nf
        _ ≤ r * a (i + d) := h1
        _ ≤ r * (r ^ d * a i) := mul_le_mul_of_nonneg_left h2 hr0
        _ = r ^ (d + 1) * a i := by rw [pow_succ]; ring
  have hgeom_sum (m : ℕ) : ∑ d ∈ range m, r ^ (d + 1) ≤ r / (1 - r) := by
    have hfactor : ∑ d ∈ range m, r ^ (d + 1) = r * ∑ d ∈ range m, r ^ d := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun d _ ↦ by rw [pow_succ]; ring
    rw [hfactor, geom_sum_eq hr1.ne]
    have hge : 0 ≤ r ^ m := pow_nonneg hr0 m
    have hle : (r ^ m - 1) / (r - 1) ≤ 1 / (1 - r) := by
      have hrew : (r ^ m - 1) / (r - 1) = (1 - r ^ m) / (1 - r) := by
        field_simp [sub_ne_zero.mpr hr1.ne, sub_ne_zero.mpr hr1.ne.symm]
        ring
      rw [hrew]
      exact div_le_div_of_nonneg_right (by linarith) h1r_pos.le
    calc
      r * ((r ^ m - 1) / (r - 1)) ≤ r * (1 / (1 - r)) := mul_le_mul_of_nonneg_left hle hr0
      _ = r / (1 - r) := by ring
  have hcross : ∑ i ∈ range K, ∑ j ∈ Ioo i K, a i * a j ≤
      (r / (1 - r)) * ∑ i ∈ range K, a i ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi ↦ ?_
    have hiK : i < K := Finset.mem_range.mp hi
    have hinner : ∑ j ∈ Ioo i K, a i * a j ≤
        a i ^ 2 * ∑ d ∈ range (K - 1 - i), r ^ (d + 1) := by
      rw [Finset.mul_sum]
      have hbij : ∑ j ∈ Ioo i K, a i * a j =
          ∑ d ∈ range (K - 1 - i), a i * a (i + (d + 1)) := by
        refine Finset.sum_nbij (fun j ↦ j - (i + 1)) ?_ ?_ ?_ ?_
        · intro j hj
          rw [Finset.mem_Ioo] at hj
          rw [Finset.mem_range]
          omega
        · intro j₁ hj₁ j₂ hj₂ hEq
          simp only [Finset.mem_coe, Finset.mem_Ioo] at hj₁ hj₂
          dsimp only at hEq
          omega
        · intro d hd
          simp only [Finset.mem_coe, Finset.mem_range] at hd
          refine ⟨i + (d + 1), ?_, by dsimp only; omega⟩
          simp only [Finset.mem_coe, Finset.mem_Ioo]
          omega
        · intro j hj
          rw [Finset.mem_Ioo] at hj
          congr 2
          omega
      rw [hbij]
      refine Finset.sum_le_sum fun d hd ↦ ?_
      rw [Finset.mem_range] at hd
      have hle := hstep i (d + 1) (by omega)
      have ha_i : 0 ≤ a i := ha_nonneg i hiK
      calc
        a i * a (i + (d + 1)) ≤ a i * (r ^ (d + 1) * a i) := mul_le_mul_of_nonneg_left hle ha_i
        _ = a i ^ 2 * r ^ (d + 1) := by ring
    calc
      ∑ j ∈ Ioo i K, a i * a j
          ≤ a i ^ 2 * ∑ d ∈ range (K - 1 - i), r ^ (d + 1) := hinner
      _ ≤ a i ^ 2 * (r / (1 - r)) := mul_le_mul_of_nonneg_left (hgeom_sum _) (sq_nonneg _)
      _ = r / (1 - r) * a i ^ 2 := mul_comm _ _
  have hsq_expand : (∑ i ∈ range K, a i) ^ 2 =
      (∑ i ∈ range K, a i ^ 2) + 2 * ∑ i ∈ range K, ∑ j ∈ Ioo i K, a i * a j := by
    rw [sq, Finset.sum_mul_sum]
    have hsplit (i : ℕ) (hi : i ∈ range K) :
        ∑ j ∈ range K, a i * a j =
          (∑ j ∈ range i, a i * a j) + a i ^ 2 + ∑ j ∈ Ioo i K, a i * a j := by
      have hiK : i < K := Finset.mem_range.mp hi
      have hpart : range K = (range i ∪ {i}) ∪ Ioo i K := by
        ext j
        simp only [Finset.mem_union, Finset.mem_range, Finset.mem_singleton, Finset.mem_Ioo]
        omega
      have hd1 : Disjoint (range i) {i} := by simp
      have hd2 : Disjoint (range i ∪ {i}) (Ioo i K) := by
        rw [Finset.disjoint_left]
        intro j hj1 hj2
        simp only [Finset.mem_union, Finset.mem_range, Finset.mem_singleton] at hj1
        rw [Finset.mem_Ioo] at hj2
        omega
      rw [hpart, Finset.sum_union hd2, Finset.sum_union hd1, Finset.sum_singleton, sq]
    have h1 : ∑ i ∈ range K, ∑ j ∈ range K, a i * a j =
        (∑ i ∈ range K, ∑ j ∈ range i, a i * a j) +
          (∑ i ∈ range K, a i ^ 2) +
          (∑ i ∈ range K, ∑ j ∈ Ioo i K, a i * a j) := by
      calc
        ∑ i ∈ range K, ∑ j ∈ range K, a i * a j
            = ∑ i ∈ range K,
                ((∑ j ∈ range i, a i * a j) + a i ^ 2 + ∑ j ∈ Ioo i K, a i * a j) :=
              Finset.sum_congr rfl fun i hi ↦ hsplit i hi
        _ = _ := by simp only [Finset.sum_add_distrib]
    have hsymm : ∑ i ∈ range K, ∑ j ∈ range i, a i * a j =
        ∑ i ∈ range K, ∑ j ∈ Ioo i K, a i * a j := by
      rw [Finset.sum_sigma', Finset.sum_sigma']
      refine Finset.sum_nbij (fun p ↦ ⟨p.2, p.1⟩) ?_ ?_ ?_ ?_
      · rintro ⟨i, j⟩ hp
        simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_Ioo] at hp ⊢
        omega
      · rintro ⟨i₁, j₁⟩ _ ⟨i₂, j₂⟩ _ hEq
        simp only [Sigma.mk.inj_iff, heq_eq_eq] at hEq
        rcases hEq with ⟨rfl, rfl⟩
        rfl
      · rintro ⟨j, i⟩ hp
        simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_range, Finset.mem_Ioo] at hp
        refine ⟨⟨i, j⟩, ?_, rfl⟩
        simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_range]
        omega
      · rintro ⟨i, j⟩ _
        exact mul_comm (a i) (a j)
    linarith
  have hsq_le : (∑ k ∈ range K, a k) ^ 2 ≤
      ((1 + r) / (1 - r)) * ∑ k ∈ range K, a k ^ 2 := by
    have hcoeff : (1 : ℝ) + 2 * (r / (1 - r)) = (1 + r) / (1 - r) := by
      field_simp [h1r_pos.ne']
      ring
    rw [hsq_expand, ← hcoeff]
    linarith [hcross]
  have hsum_nonneg : 0 ≤ ∑ k ∈ range K, a k := Finset.sum_nonneg fun k hk ↦
    ha_nonneg k (Finset.mem_range.mp hk)
  calc
    ∑ k ∈ range K, a k = Real.sqrt ((∑ k ∈ range K, a k) ^ 2) := (Real.sqrt_sq hsum_nonneg).symm
    _ ≤ Real.sqrt (((1 + r) / (1 - r)) * ∑ k ∈ range K, a k ^ 2) := Real.sqrt_le_sqrt hsq_le
    _ = Real.sqrt ((1 + r) / (1 - r)) * Real.sqrt (∑ k ∈ range K, a k ^ 2) :=
        Real.sqrt_mul (div_nonneg (by linarith) h1r_pos.le) _

/-- **Two-sided geometric decay repair**: if `c₁ r^k ≤ a_k ≤ c₂ r^k` (`0 < c₁`, `0 ≤ c₂`,
`0 < r < 1`), then `∑_{k < K} a_k ≤ (c₂ / c₁) √((1 + r) / (1 - r)) √(∑_{k < K} a_k²)`. -/
theorem l1_le_of_two_sided_geometric_decay (K : ℕ) (a : ℕ → ℝ) {r c₁ c₂ : ℝ}
    (hr0 : 0 < r) (hr1 : r < 1) (hc₁ : 0 < c₁) (hc₂ : 0 ≤ c₂)
    (hlo : ∀ k < K, c₁ * r ^ k ≤ a k) (hhi : ∀ k < K, a k ≤ c₂ * r ^ k) :
    ∑ k ∈ range K, a k ≤
      (c₂ / c₁) * Real.sqrt ((1 + r) / (1 - r)) * Real.sqrt (∑ k ∈ range K, a k ^ 2) := by
  have h1 : ∑ k ∈ range K, a k ≤ c₂ * ∑ k ∈ range K, r ^ k := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun k hk ↦ hhi k (Finset.mem_range.mp hk)
  have h2 : c₁ * Real.sqrt (∑ k ∈ range K, (r ^ k) ^ 2) ≤ Real.sqrt (∑ k ∈ range K, a k ^ 2) := by
    rw [← Real.sqrt_sq hc₁.le, ← Real.sqrt_mul (sq_nonneg c₁), Finset.mul_sum]
    refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun k hk ↦ ?_)
    have hlo_k := hlo k (Finset.mem_range.mp hk)
    have hnonneg : 0 ≤ c₁ * r ^ k := mul_nonneg hc₁.le (pow_nonneg hr0.le k)
    have hsq := sq_le_sq' (by linarith) hlo_k
    linarith [mul_pow c₁ (r ^ k) 2]
  have hgeom : ∑ k ∈ range K, r ^ k ≤
      Real.sqrt ((1 + r) / (1 - r)) * Real.sqrt (∑ k ∈ range K, (r ^ k) ^ 2) := by
    have h := l1_le_sqrt_ratio_mul_l2_of_ratio_decay K (fun k ↦ r ^ k) hr0.le hr1
      (fun k _ ↦ pow_nonneg hr0.le k) (fun k _ ↦ by rw [pow_succ, mul_comm])
    exact h
  have hstep : ∑ k ∈ range K, a k ≤
      (c₂ / c₁) * Real.sqrt ((1 + r) / (1 - r)) *
        (c₁ * Real.sqrt (∑ k ∈ range K, (r ^ k) ^ 2)) := by
    have hmul := mul_le_mul_of_nonneg_left hgeom hc₂
    have heq :
        c₂ * (Real.sqrt ((1 + r) / (1 - r)) * Real.sqrt (∑ k ∈ range K, (r ^ k) ^ 2)) =
          (c₂ / c₁) * Real.sqrt ((1 + r) / (1 - r)) *
            (c₁ * Real.sqrt (∑ k ∈ range K, (r ^ k) ^ 2)) := by
      field_simp [hc₁.ne']
    linarith
  exact hstep.trans (mul_le_mul_of_nonneg_left h2
    (mul_nonneg (div_nonneg hc₂ hc₁.le) (Real.sqrt_nonneg _)))

/-! ### Power-law decay dichotomy and Riemann zeta constant (Appendix B, `eq:power`, L611–629) -/

/-- Finite partial sum `H_K^(r) = ∑_{k=1}^K k^(-r)`. -/
noncomputable def powerPartialSum (r : ℝ) (K : ℕ) : ℝ :=
  ∑ k ∈ range K, ((k + 1 : ℝ) ^ (-r))

/-- Real Riemann zeta series `ζ(r) = ∑_{n=1}^∞ n^(-r)` for `r > 1`. -/
noncomputable def realZeta (r : ℝ) : ℝ :=
  ∑' n : ℕ, ((n + 1 : ℝ) ^ (-r))

/-- Sum expression for `powerPartialSum`. -/
theorem powerPartialSum_eq_sum (r : ℝ) (K : ℕ) :
    powerPartialSum r K = ∑ k ∈ range K, ((k + 1 : ℝ) ^ (-r)) := by
  rfl

/-- Infinite series expression for `realZeta`. -/
theorem realZeta_eq_tsum (r : ℝ) :
    realZeta r = ∑' n : ℕ, ((n + 1 : ℝ) ^ (-r)) := by
  rfl

/-- Agreement of `realZeta r` with the real part of Mathlib's `riemannZeta (r : ℂ)` for `r > 1`. -/
theorem realZeta_eq_riemannZeta_re {r : ℝ} (hr : 1 < r) :
    realZeta r = (riemannZeta (r : ℂ)).re := by
  have hz := zeta_eq_tsum_one_div_nat_add_one_cpow (s := (r : ℂ)) (by simpa using hr)
  have hterm (n : ℕ) :
      (1 : ℂ) / ((n : ℂ) + 1) ^ (r : ℂ) = (((n + 1 : ℝ) ^ (-r) : ℝ) : ℂ) := by
    have hn : (0 : ℝ) < (n + 1 : ℝ) := by positivity
    rw [show ((n : ℂ) + 1) = (((n + 1 : ℝ) : ℂ)) by push_cast; rfl,
      ← Complex.ofReal_cpow hn.le, ← Complex.ofReal_one, ← Complex.ofReal_div,
      Real.rpow_neg hn.le, one_div]
  have hs : Summable fun n : ℕ ↦ ((n + 1 : ℝ) ^ (-r)) := by
    have h0 : Summable fun n : ℕ ↦ ((n : ℝ) ^ r)⁻¹ := Real.summable_nat_rpow_inv.mpr hr
    have h1 := (summable_nat_add_iff 1).mpr h0
    refine h1.congr fun n ↦ ?_
    have hn : (0 : ℝ) ≤ (n + 1 : ℝ) := by positivity
    rw [Nat.cast_add, Nat.cast_one, Real.rpow_neg hn]
  rw [hz, show (∑' n : ℕ, (1 : ℂ) / ((n : ℂ) + 1) ^ (r : ℂ)) =
      ∑' n : ℕ, (((n + 1 : ℝ) ^ (-r) : ℝ) : ℂ) from tsum_congr hterm,
    ← Complex.ofReal_tsum, Complex.ofReal_re, realZeta_eq_tsum]

/-- Summability of `n ↦ (n + 1)^(-r)` for `r > 1`. -/
theorem summable_nat_add_one_rpow_neg {r : ℝ} (hr : 1 < r) :
    Summable fun n : ℕ ↦ ((n + 1 : ℝ) ^ (-r)) := by
  have h0 : Summable fun n : ℕ ↦ ((n : ℝ) ^ r)⁻¹ := Real.summable_nat_rpow_inv.mpr hr
  have h1 := (summable_nat_add_iff 1).mpr h0
  refine h1.congr fun n ↦ ?_
  have hn : (0 : ℝ) ≤ (n + 1 : ℝ) := by positivity
  rw [Nat.cast_add, Nat.cast_one, Real.rpow_neg hn]

/-- Positivity of `realZeta r` for `r > 1` (in fact `1 ≤ realZeta r`). -/
theorem one_le_realZeta {r : ℝ} (hr : 1 < r) : 1 ≤ realZeta r := by
  rw [realZeta_eq_tsum]
  have hs := summable_nat_add_one_rpow_neg hr
  have h0 := hs.le_tsum 0 (fun n _ ↦ Real.rpow_nonneg (by positivity) (-r))
  simpa using h0

/-- Convergence of finite power-law partial sums `powerPartialSum r K → realZeta r` for `r > 1`. -/
theorem tendsto_powerPartialSum_realZeta {r : ℝ} (hr : 1 < r) :
    Tendsto (powerPartialSum r) atTop (𝓝 (realZeta r)) :=
  (summable_nat_add_one_rpow_neg hr).hasSum.tendsto_sum_nat

/-- Monotonicity of the `ℓ¹ / ℓ²` ratio along any positive nonincreasing sequence:
`K ↦ (∑_{k < K} a_k) / √(∑_{k < K} a_k²)` is nondecreasing for `K ≥ 1`. -/
theorem l1_div_l2_antitone_mono (a : ℕ → ℝ) (hpos : ∀ k, 0 < a k) (hanti : Antitone a)
    {K₁ K₂ : ℕ} (h1 : 1 ≤ K₁) (hle : K₁ ≤ K₂) :
    (∑ k ∈ range K₁, a k) / Real.sqrt (∑ k ∈ range K₁, a k ^ 2) ≤
      (∑ k ∈ range K₂, a k) / Real.sqrt (∑ k ∈ range K₂, a k ^ 2) := by
  have hstep (K : ℕ) (hK : 1 ≤ K) :
      (∑ k ∈ range K, a k) / Real.sqrt (∑ k ∈ range K, a k ^ 2) ≤
        (∑ k ∈ range (K + 1), a k) / Real.sqrt (∑ k ∈ range (K + 1), a k ^ 2) := by
    set S := ∑ k ∈ range K, a k
    set Q := ∑ k ∈ range K, a k ^ 2
    set x := a K
    have hK_pos : 0 < K := hK
    have hS_pos : 0 < S :=
      Finset.sum_pos (fun k _ ↦ hpos k) (Finset.nonempty_range_iff.mpr hK_pos.ne')
    have hQ_pos : 0 < Q :=
      Finset.sum_pos (fun k _ ↦ sq_pos_of_pos (hpos k)) (Finset.nonempty_range_iff.mpr hK_pos.ne')
    have hx_pos : 0 < x := hpos K
    have hS1 : ∑ k ∈ range (K + 1), a k = S + x := Finset.sum_range_succ a K
    have hQ1 : ∑ k ∈ range (K + 1), a k ^ 2 = Q + x ^ 2 := Finset.sum_range_succ (fun k ↦ a k ^ 2) K
    have hxS_le_Q : x * S ≤ Q := by
      rw [show x * S = ∑ k ∈ range K, x * a k by rw [Finset.mul_sum]]
      refine Finset.sum_le_sum fun k hk ↦ ?_
      have hle_k : x ≤ a k := hanti (le_of_lt (Finset.mem_range.mp hk))
      nlinarith [hpos k]
    rw [hS1, hQ1]
    have hsqQ_pos : 0 < Real.sqrt Q := Real.sqrt_pos.mpr hQ_pos
    have hsqQ1_pos : 0 < Real.sqrt (Q + x ^ 2) := Real.sqrt_pos.mpr (by positivity)
    rw [div_le_div_iff₀ hsqQ_pos hsqQ1_pos]
    have hsq_ineq : (S * Real.sqrt (Q + x ^ 2)) ^ 2 ≤ ((S + x) * Real.sqrt Q) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hQ_pos.le]
      have hdiff : (S + x) ^ 2 * Q - S ^ 2 * (Q + x ^ 2) =
          x * S * (Q - x * S) + x * S * Q + x ^ 2 * Q := by ring
      have ht1 : 0 ≤ x * S * (Q - x * S) :=
        mul_nonneg (mul_pos hx_pos hS_pos).le (sub_nonneg.mpr hxS_le_Q)
      have ht2 : 0 ≤ x * S * Q := (mul_pos (mul_pos hx_pos hS_pos) hQ_pos).le
      have ht3 : 0 ≤ x ^ 2 * Q := (mul_pos (sq_pos_of_pos hx_pos) hQ_pos).le
      linarith
    nlinarith [hsq_ineq, mul_pos hS_pos hsqQ1_pos, mul_pos (add_pos hS_pos hx_pos) hsqQ_pos]
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
  induction d with
  | zero => simp
  | succ d ih =>
    exact (ih (by omega)).trans (hstep (K₁ + d) (by omega))

/-- **Power-law decay (`r > 1`) limit** (Appendix B, Eq. `eq:power`, L618–623):
`H_K^(r) / √(H_K^(2r)) → ζ(r) / √ζ(2r)` as `K → ∞`. -/
theorem tendsto_powerLaw_l1_l2_ratio_zeta {r : ℝ} (hr : 1 < r) :
    Tendsto (fun K ↦ powerPartialSum r K / Real.sqrt (powerPartialSum (2 * r) K))
      atTop (𝓝 (realZeta r / Real.sqrt (realZeta (2 * r)))) := by
  have h2r : 1 < 2 * r := by linarith
  have hnum := tendsto_powerPartialSum_realZeta hr
  have hden := (tendsto_powerPartialSum_realZeta h2r).sqrt
  have hden_ne : Real.sqrt (realZeta (2 * r)) ≠ 0 :=
    (Real.sqrt_pos.mpr (lt_of_lt_of_le zero_lt_one (one_le_realZeta h2r))).ne'
  exact hnum.div hden hden_ne

/-- **Dimension-free finite bound for power-law decay (`r > 1`)**:
for every `K ≥ 1`, `H_K^(r) / √(H_K^(2r)) ≤ ζ(r) / √ζ(2r)`. -/
theorem powerLaw_l1_l2_ratio_le_zeta {r : ℝ} (hr : 1 < r) {K : ℕ} (hK : 1 ≤ K) :
    powerPartialSum r K / Real.sqrt (powerPartialSum (2 * r) K) ≤
      realZeta r / Real.sqrt (realZeta (2 * r)) := by
  have hpos : ∀ k : ℕ, 0 < ((k + 1 : ℝ) ^ (-r)) := fun k ↦
    Real.rpow_pos_of_pos (by positivity) (-r)
  have hanti : Antitone fun k : ℕ ↦ ((k + 1 : ℝ) ^ (-r)) := by
    intro k₁ k₂ hle
    dsimp only
    have h1 : (0 : ℝ) < (k₁ + 1 : ℝ) := by positivity
    have h2 : (k₁ + 1 : ℝ) ≤ (k₂ + 1 : ℝ) := by exact_mod_cast Nat.add_le_add_right hle 1
    rw [Real.rpow_neg h1.le, Real.rpow_neg (by linarith)]
    exact inv_anti₀ (Real.rpow_pos_of_pos h1 r) (Real.rpow_le_rpow h1.le h2 (by linarith))
  have hsq_eq (M : ℕ) :
      ∑ k ∈ range M, (((k + 1 : ℝ) ^ (-r)) ^ 2) = powerPartialSum (2 * r) M := by
    rw [powerPartialSum_eq_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hk : (0 : ℝ) ≤ (k + 1 : ℝ) := by positivity
    rw [← Real.rpow_natCast ((k + 1 : ℝ) ^ (-r)) 2, ← Real.rpow_mul hk]
    congr 1
    push_cast
    ring
  have hge : ∀ᶠ M in atTop,
      powerPartialSum r K / Real.sqrt (powerPartialSum (2 * r) K) ≤
        powerPartialSum r M / Real.sqrt (powerPartialSum (2 * r) M) := by
    filter_upwards [eventually_ge_atTop K] with M hKM
    have hm := l1_div_l2_antitone_mono (fun k ↦ (k + 1 : ℝ) ^ (-r)) hpos hanti hK hKM
    simpa only [← powerPartialSum_eq_sum, hsq_eq] using hm
  exact ge_of_tendsto (tendsto_powerLaw_l1_l2_ratio_zeta hr) hge

/-- **Two-sided power-law decay repair (`r > 1`)**: if `c₁ (k+1)^(-r) ≤ a_k ≤ c₂ (k+1)^(-r)`
(`0 < c₁`, `0 ≤ c₂`, `r > 1`), then
`∑_{k < K} a_k ≤ (c₂ / c₁) (ζ(r) / √ζ(2r)) √(∑_{k < K} a_k²)`. -/
theorem l1_le_of_two_sided_powerLaw_decay {K : ℕ} (hK : 1 ≤ K) (a : ℕ → ℝ) {r c₁ c₂ : ℝ}
    (hr : 1 < r) (hc₁ : 0 < c₁) (hc₂ : 0 ≤ c₂)
    (hlo : ∀ k < K, c₁ * ((k + 1 : ℝ) ^ (-r)) ≤ a k)
    (hhi : ∀ k < K, a k ≤ c₂ * ((k + 1 : ℝ) ^ (-r))) :
    ∑ k ∈ range K, a k ≤
      (c₂ / c₁) * (realZeta r / Real.sqrt (realZeta (2 * r))) *
        Real.sqrt (∑ k ∈ range K, a k ^ 2) := by
  have h1 : ∑ k ∈ range K, a k ≤ c₂ * powerPartialSum r K := by
    rw [powerPartialSum_eq_sum, Finset.mul_sum]
    exact Finset.sum_le_sum fun k hk ↦ hhi k (Finset.mem_range.mp hk)
  have hsq_eq : ∑ k ∈ range K, ((k + 1 : ℝ) ^ (-r)) ^ 2 = powerPartialSum (2 * r) K := by
    rw [powerPartialSum_eq_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← Real.rpow_natCast ((k + 1 : ℝ) ^ (-r)) 2, ← Real.rpow_mul (by positivity)]
    congr 1
    push_cast
    ring
  have h2 : c₁ * Real.sqrt (powerPartialSum (2 * r) K) ≤ Real.sqrt (∑ k ∈ range K, a k ^ 2) := by
    rw [← hsq_eq, ← Real.sqrt_sq hc₁.le, ← Real.sqrt_mul (sq_nonneg c₁), Finset.mul_sum]
    refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun k hk ↦ ?_)
    have hlo_k := hlo k (Finset.mem_range.mp hk)
    have hnonneg : 0 ≤ c₁ * ((k + 1 : ℝ) ^ (-r)) :=
      mul_nonneg hc₁.le (Real.rpow_nonneg (by positivity) (-r))
    have hsq := sq_le_sq' (by linarith) hlo_k
    linarith [mul_pow c₁ ((k + 1 : ℝ) ^ (-r)) 2]
  have hpos_den : 0 < Real.sqrt (powerPartialSum (2 * r) K) := by
    apply Real.sqrt_pos.mpr
    rw [powerPartialSum_eq_sum]
    exact Finset.sum_pos (fun k _ ↦ Real.rpow_pos_of_pos (by positivity) _)
      (Finset.nonempty_range_iff.mpr (by omega))
  have hrat := powerLaw_l1_l2_ratio_le_zeta hr hK
  have hpow : powerPartialSum r K ≤
      (realZeta r / Real.sqrt (realZeta (2 * r))) * Real.sqrt (powerPartialSum (2 * r) K) :=
    (div_le_iff₀ hpos_den).mp hrat
  have hcoeff_nonneg : 0 ≤ (c₂ / c₁) * (realZeta r / Real.sqrt (realZeta (2 * r))) := by
    have hz1 : 0 ≤ realZeta r := le_trans zero_le_one (one_le_realZeta hr)
    exact mul_nonneg (div_nonneg hc₂ hc₁.le) (div_nonneg hz1 (Real.sqrt_nonneg _))
  calc
    ∑ k ∈ range K, a k ≤ c₂ * powerPartialSum r K := h1
    _ ≤ c₂ * ((realZeta r / Real.sqrt (realZeta (2 * r))) *
          Real.sqrt (powerPartialSum (2 * r) K)) := mul_le_mul_of_nonneg_left hpow hc₂
    _ = (c₂ / c₁) * (realZeta r / Real.sqrt (realZeta (2 * r))) *
          (c₁ * Real.sqrt (powerPartialSum (2 * r) K)) := by field_simp [hc₁.ne']
    _ ≤ (c₂ / c₁) * (realZeta r / Real.sqrt (realZeta (2 * r))) *
          Real.sqrt (∑ k ∈ range K, a k ^ 2) := mul_le_mul_of_nonneg_left h2 hcoeff_nonneg

/-- Harmonic sum comparison: `log (K + 1) ≤ H_K^(1) ≤ 1 + log K` for all `K ≥ 1`. -/
theorem harmonic_partialSum_bounds {K : ℕ} (hK : 1 ≤ K) :
    Real.log (K + 1 : ℝ) ≤ powerPartialSum 1 K ∧ powerPartialSum 1 K ≤ 1 + Real.log (K : ℝ) := by
  have hterm (k : ℕ) : ((k + 1 : ℝ) ^ (-(1 : ℝ))) = (k + 1 : ℝ)⁻¹ := by
    rw [Real.rpow_neg_one]
  have hlo : ∀ M : ℕ, Real.log (M + 1 : ℝ) ≤ powerPartialSum 1 M := by
    intro M
    induction M with
    | zero => simp [powerPartialSum_eq_sum]
    | succ M ih =>
      rw [powerPartialSum_eq_sum, Finset.sum_range_succ, ← powerPartialSum_eq_sum, hterm]
      have hM1 : (0 : ℝ) < (M + 1 : ℝ) := by positivity
      have hM2 : (0 : ℝ) < (M + 2 : ℝ) := by positivity
      have hstep : Real.log (M + 2 : ℝ) - Real.log (M + 1 : ℝ) ≤ (M + 1 : ℝ)⁻¹ := by
        rw [← Real.log_div hM2.ne' hM1.ne']
        have h := Real.log_le_sub_one_of_pos (div_pos hM2 hM1)
        have heq : (M + 2 : ℝ) / (M + 1 : ℝ) - 1 = (M + 1 : ℝ)⁻¹ := by
          field_simp [hM1.ne']
          ring
        linarith
      have hcast : ((M + 1 : ℕ) : ℝ) + 1 = (M : ℝ) + 2 := by push_cast; ring
      rw [hcast]
      linarith
  have hhi : ∀ M : ℕ, 1 ≤ M → powerPartialSum 1 M ≤ 1 + Real.log (M : ℝ) := by
    intro M
    induction M with
    | zero => intro h; omega
    | succ M ih =>
      intro _
      rcases Nat.eq_zero_or_pos M with rfl | hMpos
      · simp [powerPartialSum_eq_sum]
      · rw [powerPartialSum_eq_sum, Finset.sum_range_succ, ← powerPartialSum_eq_sum, hterm]
        have hM : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hMpos
        have hM1 : (0 : ℝ) < (M + 1 : ℝ) := by positivity
        have hstep : (M + 1 : ℝ)⁻¹ ≤ Real.log (M + 1 : ℝ) - Real.log (M : ℝ) := by
          have h := Real.log_le_sub_one_of_pos (div_pos hM hM1)
          rw [Real.log_div hM.ne' hM1.ne'] at h
          have heq : (M : ℝ) / (M + 1 : ℝ) - 1 = -(M + 1 : ℝ)⁻¹ := by
            field_simp [hM1.ne']
            ring
          linarith
        have ih' := ih hMpos
        push_cast
        linarith
  exact ⟨hlo K, hhi K hK⟩

/-- **Power-law critical regime (`r = 1`)** (Appendix B, Eq. `eq:power`, L624):
`H_K^(1) / √(H_K^(2))` diverges logarithmically like `log K`, with exact asymptotic constant
`1 / √ζ(2)`. -/
theorem tendsto_powerLaw_one_div_log :
    Tendsto
      (fun K : ℕ ↦ (powerPartialSum 1 K / Real.sqrt (powerPartialSum 2 K)) / Real.log (K : ℝ))
      atTop (𝓝 (1 / Real.sqrt (realZeta 2))) := by
  have hH1_div_log : Tendsto (fun K : ℕ ↦ powerPartialSum 1 K / Real.log (K : ℝ)) atTop (𝓝 1) := by
    have hlog_inf : Tendsto (fun K : ℕ ↦ Real.log (K : ℝ)) atTop atTop :=
      Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    have hhi_lim : Tendsto (fun K : ℕ ↦ (1 + Real.log (K : ℝ)) / Real.log (K : ℝ)) atTop (𝓝 1) := by
      have h0 : Tendsto (fun K : ℕ ↦ (Real.log (K : ℝ))⁻¹ + 1) atTop (𝓝 (0 + 1)) :=
        (tendsto_inv_atTop_zero.comp hlog_inf).add tendsto_const_nhds
      rw [zero_add] at h0
      refine h0.congr' ?_
      filter_upwards [hlog_inf.eventually_gt_atTop 0] with K hK
      field_simp [hK.ne']
    have hlo_lim : Tendsto (fun K : ℕ ↦ Real.log ((K : ℝ) + 1) / Real.log (K : ℝ)) atTop (𝓝 1) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hhi_lim ?_ ?_
      · filter_upwards [hlog_inf.eventually_gt_atTop 0, eventually_ge_atTop 2] with K hlog hK2
        have hK_pos : (0 : ℝ) < (K : ℝ) := by positivity
        rw [le_div_iff₀ hlog, one_mul]
        exact Real.log_le_log hK_pos (by linarith)
      · filter_upwards [hlog_inf.eventually_gt_atTop 0, eventually_ge_atTop 2] with K hlog hK2
        have hK_pos : (0 : ℝ) < (K : ℝ) := by positivity
        have hdiff : Real.log ((K : ℝ) + 1) ≤ Real.log (K : ℝ) + 1 := by
          have h := Real.log_le_sub_one_of_pos
            (div_pos (by linarith : (0 : ℝ) < (K : ℝ) + 1) hK_pos)
          rw [Real.log_div (by linarith) hK_pos.ne'] at h
          have h1 : ((K : ℝ) + 1) / (K : ℝ) - 1 ≤ 1 := by
            have hK1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast (by omega : 1 ≤ K)
            rw [div_sub_one hK_pos.ne', add_sub_cancel_left]
            exact (div_le_one hK_pos).mpr hK1
          linarith
        exact div_le_div_of_nonneg_right (by linarith) hlog.le
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo_lim hhi_lim ?_ ?_
    · filter_upwards [hlog_inf.eventually_gt_atTop 0, eventually_ge_atTop 1] with K hlog hK1
      exact div_le_div_of_nonneg_right (harmonic_partialSum_bounds hK1).1 hlog.le
    · filter_upwards [hlog_inf.eventually_gt_atTop 0, eventually_ge_atTop 1] with K hlog hK1
      exact div_le_div_of_nonneg_right (harmonic_partialSum_bounds hK1).2 hlog.le
  have hden := (tendsto_powerPartialSum_realZeta (r := 2) (by norm_num)).sqrt
  have hden_ne : Real.sqrt (realZeta 2) ≠ 0 :=
    (Real.sqrt_pos.mpr (lt_of_lt_of_le zero_lt_one (one_le_realZeta (by norm_num)))).ne'
  have hcomb := hH1_div_log.div hden hden_ne
  refine hcomb.congr fun K ↦ ?_
  dsimp only [Pi.div_apply]
  ring

/-- Integral comparison bounds for `powerPartialSum r K` in the subcritical regime `0 < r < 1`:
`((K + 1)^(1 - r) - 1) / (1 - r) ≤ H_K^(r) ≤ 1 + (K^(1 - r) - 1) / (1 - r)` for `K ≥ 1`. -/
theorem subcritical_partialSum_bounds {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) {K : ℕ} (hK : 1 ≤ K) :
    (((K : ℝ) + 1) ^ (1 - r) - 1) / (1 - r) ≤ powerPartialSum r K ∧
      powerPartialSum r K ≤ 1 + ((K : ℝ) ^ (1 - r) - 1) / (1 - r) := by
  have h1r : 0 < 1 - r := by linarith
  have hmvt (a : ℝ) (ha : 0 < a) :
      (a + 1) ^ (-r) ≤ ((a + 1) ^ (1 - r) - a ^ (1 - r)) / (1 - r) ∧
        ((a + 1) ^ (1 - r) - a ^ (1 - r)) / (1 - r) ≤ a ^ (-r) := by
    let f : ℝ → ℝ := fun x ↦ x ^ (1 - r) / (1 - r)
    have hcont : ContinuousOn f (Set.Icc a (a + 1)) := by
      intro x hx
      have hx_pos : 0 < x := lt_of_lt_of_le ha hx.1
      exact ((Real.continuousAt_rpow_const x (1 - r)
        (Or.inl hx_pos.ne')).div_const _).continuousWithinAt
    have hderiv : ∀ x ∈ Set.Ioo a (a + 1), HasDerivAt f (x ^ (-r)) x := by
      intro x hx
      have hx_pos : 0 < x := lt_trans ha hx.1
      have h1 := (Real.hasDerivAt_rpow_const (p := 1 - r) (Or.inl hx_pos.ne')).div_const (1 - r)
      have heq : (1 - r) * x ^ (1 - r - 1) / (1 - r) = x ^ (-r) := by
        rw [show 1 - r - 1 = -r by ring]
        field_simp [h1r.ne']
      exact heq ▸ h1
    obtain ⟨ξ, hξ_mem, hξ_eq⟩ :=
      exists_hasDerivAt_eq_slope f (fun x ↦ x ^ (-r)) (by linarith : a < a + 1) hcont hderiv
    have hξ_pos : 0 < ξ := lt_trans ha hξ_mem.1
    have hslope : ((a + 1) ^ (1 - r) - a ^ (1 - r)) / (1 - r) = ξ ^ (-r) := by
      have hval : (f (a + 1) - f a) / (a + 1 - a) = ξ ^ (-r) := hξ_eq.symm
      rw [show a + 1 - a = 1 by ring, div_one] at hval
      dsimp only [f] at hval
      rw [← sub_div] at hval
      exact hval
    rw [hslope]
    constructor
    · rw [Real.rpow_neg (by linarith), Real.rpow_neg hξ_pos.le]
      exact inv_anti₀ (Real.rpow_pos_of_pos hξ_pos r)
        (Real.rpow_le_rpow hξ_pos.le hξ_mem.2.le hr0.le)
    · rw [Real.rpow_neg hξ_pos.le, Real.rpow_neg ha.le]
      exact inv_anti₀ (Real.rpow_pos_of_pos ha r)
        (Real.rpow_le_rpow ha.le hξ_mem.1.le hr0.le)
  have hlo : ∀ M : ℕ, (((M : ℝ) + 1) ^ (1 - r) - 1) / (1 - r) ≤ powerPartialSum r M := by
    intro M
    induction M with
    | zero => simp [powerPartialSum_eq_sum]
    | succ M ih =>
      rw [powerPartialSum_eq_sum, Finset.sum_range_succ, ← powerPartialSum_eq_sum]
      have hstep := (hmvt ((M : ℝ) + 1) (by positivity)).2
      have hcast : ((M + 1 : ℕ) : ℝ) + 1 = ((M : ℝ) + 1) + 1 := by push_cast; ring
      rw [hcast]
      have hdiv : ((((M : ℝ) + 1) + 1) ^ (1 - r) - ((M : ℝ) + 1) ^ (1 - r)) / (1 - r) =
          ((((M : ℝ) + 1) + 1) ^ (1 - r) - 1) / (1 - r) -
            (((M : ℝ) + 1) ^ (1 - r) - 1) / (1 - r) := by
        field_simp [h1r.ne']
        ring
      linarith
  have hhi : ∀ M : ℕ, 1 ≤ M →
      powerPartialSum r M ≤ 1 + ((M : ℝ) ^ (1 - r) - 1) / (1 - r) := by
    intro M
    induction M with
    | zero => intro h; omega
    | succ M ih =>
      intro _
      rcases Nat.eq_zero_or_pos M with rfl | hMpos
      · simp [powerPartialSum_eq_sum]
      · rw [powerPartialSum_eq_sum, Finset.sum_range_succ, ← powerPartialSum_eq_sum]
        have hstep := (hmvt (M : ℝ) (Nat.cast_pos.mpr hMpos)).1
        have ih' := ih hMpos
        have hcast : ((M + 1 : ℕ) : ℝ) = (M : ℝ) + 1 := by push_cast; rfl
        rw [hcast]
        have hdiv : (((M : ℝ) + 1) ^ (1 - r) - (M : ℝ) ^ (1 - r)) / (1 - r) =
            (((M : ℝ) + 1) ^ (1 - r) - 1) / (1 - r) - ((M : ℝ) ^ (1 - r) - 1) / (1 - r) := by
          field_simp [h1r.ne']
          ring
        linarith
  exact ⟨hlo K, hhi K hK⟩

/-- **Power-law subcritical regime (`1/2 < r < 1`)** (Appendix B, Eq. `eq:power`, L625):
`H_K^(r) / √(H_K^(2r))` diverges like `K^(1 - r)`, with exact asymptotic constant
`1 / ((1 - r) √ζ(2r))`. -/
theorem tendsto_powerLaw_subcritical_div_rpow {r : ℝ} (hr_lo : (1 : ℝ) / 2 < r) (hr_hi : r < 1) :
    Tendsto
      (fun K : ℕ ↦
        (powerPartialSum r K / Real.sqrt (powerPartialSum (2 * r) K)) / (K : ℝ) ^ (1 - r))
      atTop (𝓝 (1 / ((1 - r) * Real.sqrt (realZeta (2 * r))))) := by
  have hr0 : 0 < r := by linarith
  have h1r : 0 < 1 - r := by linarith
  have h2r : 1 < 2 * r := by linarith
  have hKr_inf : Tendsto (fun K : ℕ ↦ (K : ℝ) ^ (1 - r)) atTop atTop :=
    (tendsto_rpow_atTop h1r).comp tendsto_natCast_atTop_atTop
  have hinv_zero : Tendsto (fun K : ℕ ↦ ((K : ℝ) ^ (1 - r))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hKr_inf
  have hratio_one : Tendsto (fun K : ℕ ↦ (((K : ℝ) + 1) / (K : ℝ)) ^ (1 - r)) atTop (𝓝 1) := by
    have hbase : Tendsto (fun K : ℕ ↦ ((K : ℝ) + 1) / (K : ℝ)) atTop (𝓝 1) := by
      have h0 : Tendsto (fun K : ℕ ↦ (1 : ℝ) + ((K : ℝ))⁻¹) atTop (𝓝 (1 + 0)) :=
        tendsto_const_nhds.add (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
      rw [add_zero] at h0
      refine h0.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with K hK
      have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
      field_simp [hK_pos.ne']
    have hcont : ContinuousAt (fun x : ℝ ↦ x ^ (1 - r)) 1 :=
      Real.continuousAt_rpow_const 1 (1 - r) (Or.inl one_ne_zero)
    simpa only [Function.comp_def, Real.one_rpow] using hcont.tendsto.comp hbase
  have hnum_lim :
      Tendsto (fun K : ℕ ↦ powerPartialSum r K / (K : ℝ) ^ (1 - r)) atTop (𝓝 (1 / (1 - r))) := by
    have hlo_lim :
        Tendsto (fun K : ℕ ↦ ((((K : ℝ) + 1) ^ (1 - r) - 1) / (1 - r)) / (K : ℝ) ^ (1 - r))
          atTop (𝓝 (1 / (1 - r))) := by
      have h0 : Tendsto
          (fun K : ℕ ↦ ((((K : ℝ) + 1) / (K : ℝ)) ^ (1 - r) - ((K : ℝ) ^ (1 - r))⁻¹) / (1 - r))
          atTop (𝓝 ((1 - 0) / (1 - r))) :=
        (hratio_one.sub hinv_zero).div_const (1 - r)
      rw [sub_zero] at h0
      refine h0.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with K hK
      have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
      have hKr_pos : 0 < (K : ℝ) ^ (1 - r) := Real.rpow_pos_of_pos hK_pos _
      rw [Real.div_rpow (by positivity) hK_pos.le]
      field_simp [h1r.ne', hKr_pos.ne']
    have hhi_lim :
        Tendsto (fun K : ℕ ↦ (1 + ((K : ℝ) ^ (1 - r) - 1) / (1 - r)) / (K : ℝ) ^ (1 - r))
          atTop (𝓝 (1 / (1 - r))) := by
      have h0 : Tendsto
          (fun K : ℕ ↦ ((K : ℝ) ^ (1 - r))⁻¹ + (1 - ((K : ℝ) ^ (1 - r))⁻¹) / (1 - r))
          atTop (𝓝 (0 + (1 - 0) / (1 - r))) :=
        hinv_zero.add ((tendsto_const_nhds.sub hinv_zero).div_const (1 - r))
      rw [zero_add, sub_zero] at h0
      refine h0.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with K hK
      have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
      have hKr_pos : 0 < (K : ℝ) ^ (1 - r) := Real.rpow_pos_of_pos hK_pos _
      field_simp [h1r.ne', hKr_pos.ne']
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo_lim hhi_lim ?_ ?_
    · filter_upwards [eventually_ge_atTop 1] with K hK
      have hKr_pos : 0 < (K : ℝ) ^ (1 - r) := Real.rpow_pos_of_pos (Nat.cast_pos.mpr hK) _
      exact div_le_div_of_nonneg_right (subcritical_partialSum_bounds hr0 hr_hi hK).1 hKr_pos.le
    · filter_upwards [eventually_ge_atTop 1] with K hK
      have hKr_pos : 0 < (K : ℝ) ^ (1 - r) := Real.rpow_pos_of_pos (Nat.cast_pos.mpr hK) _
      exact div_le_div_of_nonneg_right (subcritical_partialSum_bounds hr0 hr_hi hK).2 hKr_pos.le
  have hden := (tendsto_powerPartialSum_realZeta h2r).sqrt
  have hden_ne : Real.sqrt (realZeta (2 * r)) ≠ 0 :=
    (Real.sqrt_pos.mpr (lt_of_lt_of_le zero_lt_one (one_le_realZeta h2r))).ne'
  have hcomb := hnum_lim.div hden hden_ne
  rw [div_div] at hcomb
  refine hcomb.congr fun K ↦ ?_
  dsimp only [Pi.div_apply]
  ring

/-! ### Resource Savings Analysis (Main text, L315–323) -/

/-- Minimal number of kept amplitudes `K` needed to make error `E K` at most target accuracy `τ`. -/
noncomputable def minKeptCount (E : ℕ → ℝ) (τ : ℝ) : ℕ := by
  classical
  exact if h : ∃ K, E K ≤ τ then Nat.find h else 0

/-- Specification of `minKeptCount`: if some `K` attains `E K ≤ τ`, then `minKeptCount E τ` is the
least such `K`. -/
theorem minKeptCount_spec {E : ℕ → ℝ} {τ : ℝ} (h : ∃ K, E K ≤ τ) :
    E (minKeptCount E τ) ≤ τ ∧ ∀ K < minKeptCount E τ, τ < E K := by
  classical
  have hdef : minKeptCount E τ = Nat.find h := by simp [minKeptCount, h]
  rw [hdef]
  exact ⟨Nat.find_spec h, fun K hK ↦ lt_of_not_ge (Nat.find_min h hK)⟩

/-- Tail `ℓ²` norm squared of an exact power-law sequence `k ↦ k^(-r)` (`r > 1`):
`(K + 1)^(1 - 2r) / (2r - 1) ≤ ∑_{n=0}^∞ (K + 1 + n)^(-2r) ≤ K^(1 - 2r) / (2r - 1)` for `K ≥ 1`.
Taking square roots yields `ε(K) = Θ(K^((1 - 2r)/2))` (L315). -/
theorem powerLaw_tailL2Sq_bounds {r : ℝ} (hr : 1 < r) {K : ℕ} (hK : 1 ≤ K) :
    ((K : ℝ) + 1) ^ (1 - 2 * r) / (2 * r - 1) ≤
      ∑' n : ℕ, (((K + 1 + n : ℕ) : ℝ) ^ (-(2 * r))) ∧
    ∑' n : ℕ, (((K + 1 + n : ℕ) : ℝ) ^ (-(2 * r))) ≤
      (K : ℝ) ^ (1 - 2 * r) / (2 * r - 1) := by
  have h2r : 1 < 2 * r := by linarith
  have h2r1 : 0 < 2 * r - 1 := by linarith
  have hmvt (a : ℝ) (ha : 0 < a) :
      (a + 1) ^ (-(2 * r)) ≤ (a ^ (1 - 2 * r) - (a + 1) ^ (1 - 2 * r)) / (2 * r - 1) ∧
        (a ^ (1 - 2 * r) - (a + 1) ^ (1 - 2 * r)) / (2 * r - 1) ≤ a ^ (-(2 * r)) := by
    let f : ℝ → ℝ := fun x ↦ -(x ^ (1 - 2 * r) / (2 * r - 1))
    have hcont : ContinuousOn f (Set.Icc a (a + 1)) := by
      intro x hx
      have hx_pos : 0 < x := lt_of_lt_of_le ha hx.1
      exact (((Real.continuousAt_rpow_const x (1 - 2 * r)
        (Or.inl hx_pos.ne')).div_const _).neg).continuousWithinAt
    have hderiv : ∀ x ∈ Set.Ioo a (a + 1), HasDerivAt f (x ^ (-(2 * r))) x := by
      intro x hx
      have hx_pos : 0 < x := lt_trans ha hx.1
      have h1 := ((Real.hasDerivAt_rpow_const (p := 1 - 2 * r)
        (Or.inl hx_pos.ne')).div_const (2 * r - 1)).neg
      have heq : -((1 - 2 * r) * x ^ (1 - 2 * r - 1) / (2 * r - 1)) = x ^ (-(2 * r)) := by
        rw [show 1 - 2 * r - 1 = -(2 * r) by ring]
        field_simp [h2r1.ne']
        ring
      exact heq ▸ h1
    obtain ⟨ξ, hξ_mem, hξ_eq⟩ :=
      exists_hasDerivAt_eq_slope f (fun x ↦ x ^ (-(2 * r))) (by linarith : a < a + 1) hcont hderiv
    have hξ_pos : 0 < ξ := lt_trans ha hξ_mem.1
    have hslope : (a ^ (1 - 2 * r) - (a + 1) ^ (1 - 2 * r)) / (2 * r - 1) = ξ ^ (-(2 * r)) := by
      have hval : (f (a + 1) - f a) / (a + 1 - a) = ξ ^ (-(2 * r)) := hξ_eq.symm
      rw [show a + 1 - a = 1 by ring, div_one] at hval
      dsimp only [f] at hval
      linarith [sub_div (a ^ (1 - 2 * r)) ((a + 1) ^ (1 - 2 * r)) (2 * r - 1)]
    rw [hslope]
    constructor
    · rw [Real.rpow_neg (by linarith), Real.rpow_neg hξ_pos.le]
      exact inv_anti₀ (Real.rpow_pos_of_pos hξ_pos (2 * r))
        (Real.rpow_le_rpow hξ_pos.le hξ_mem.2.le (by linarith))
    · rw [Real.rpow_neg hξ_pos.le, Real.rpow_neg ha.le]
      exact inv_anti₀ (Real.rpow_pos_of_pos ha (2 * r))
        (Real.rpow_le_rpow ha.le hξ_mem.1.le (by linarith))
  have hs : Summable fun n : ℕ ↦ (((K + 1 + n : ℕ) : ℝ) ^ (-(2 * r))) := by
    have h0 := summable_nat_add_one_rpow_neg h2r
    have h1 := (summable_nat_add_iff K).mpr h0
    refine h1.congr fun n ↦ ?_
    congr 1
    push_cast
    ring
  have hpartial (M : ℕ) :
      (((K : ℝ) + 1) ^ (1 - 2 * r) - ((K : ℝ) + 1 + M) ^ (1 - 2 * r)) / (2 * r - 1) ≤
        ∑ n ∈ range M, (((K + 1 + n : ℕ) : ℝ) ^ (-(2 * r))) ∧
      ∑ n ∈ range M, (((K + 1 + n : ℕ) : ℝ) ^ (-(2 * r))) ≤
        ((K : ℝ) ^ (1 - 2 * r) - ((K : ℝ) + M) ^ (1 - 2 * r)) / (2 * r - 1) := by
    induction M with
    | zero => simp
    | succ M ih =>
      rw [Finset.sum_range_succ]
      have h1 := (hmvt ((K : ℝ) + 1 + M) (by positivity)).2
      have h2 := (hmvt ((K : ℝ) + M) (by positivity)).1
      have hcast : ((K + 1 + M : ℕ) : ℝ) = (K : ℝ) + 1 + M := by push_cast; ring
      have hcast2 : ((K : ℝ) + M) + 1 = (K : ℝ) + 1 + M := by ring
      have hcast3 : ((K : ℝ) + 1 + (M + 1 : ℕ)) = ((K : ℝ) + 1 + M) + 1 := by push_cast; ring
      have hcast4 : ((K : ℝ) + (M + 1 : ℕ)) = (K : ℝ) + 1 + M := by push_cast; ring
      rw [hcast, hcast3, hcast4]
      rw [hcast2] at h2
      have hd1 :
          (((K : ℝ) + 1) ^ (1 - 2 * r) - (((K : ℝ) + 1 + M) + 1) ^ (1 - 2 * r)) / (2 * r - 1) =
            (((K : ℝ) + 1) ^ (1 - 2 * r) - ((K : ℝ) + 1 + M) ^ (1 - 2 * r)) / (2 * r - 1) +
            (((K : ℝ) + 1 + M) ^ (1 - 2 * r) -
              (((K : ℝ) + 1 + M) + 1) ^ (1 - 2 * r)) / (2 * r - 1) := by
        field_simp [h2r1.ne']
        ring
      have hd2 :
          ((K : ℝ) ^ (1 - 2 * r) - ((K : ℝ) + 1 + M) ^ (1 - 2 * r)) / (2 * r - 1) =
            ((K : ℝ) ^ (1 - 2 * r) - ((K : ℝ) + M) ^ (1 - 2 * r)) / (2 * r - 1) +
            (((K : ℝ) + M) ^ (1 - 2 * r) - ((K : ℝ) + 1 + M) ^ (1 - 2 * r)) / (2 * r - 1) := by
        field_simp [h2r1.ne']
        ring
      constructor <;> linarith [ih.1, ih.2, hd1, hd2, h1, h2]
  have hzero1 : Tendsto (fun M : ℕ ↦ ((K : ℝ) + 1 + M) ^ (1 - 2 * r)) atTop (𝓝 0) := by
    have hbase : Tendsto (fun M : ℕ ↦ (K : ℝ) + 1 + (M : ℝ)) atTop atTop :=
      tendsto_atTop_add_const_left atTop ((K : ℝ) + 1) tendsto_natCast_atTop_atTop
    exact ((tendsto_rpow_neg_atTop h2r1).comp hbase).congr fun M ↦ by
      dsimp only [Function.comp_apply]
      rw [show -(2 * r - 1) = 1 - 2 * r by ring]
  have hzero2 : Tendsto (fun M : ℕ ↦ ((K : ℝ) + M) ^ (1 - 2 * r)) atTop (𝓝 0) := by
    have hbase : Tendsto (fun M : ℕ ↦ (K : ℝ) + (M : ℝ)) atTop atTop :=
      tendsto_atTop_add_const_left atTop (K : ℝ) tendsto_natCast_atTop_atTop
    exact ((tendsto_rpow_neg_atTop h2r1).comp hbase).congr fun M ↦ by
      dsimp only [Function.comp_apply]
      rw [show -(2 * r - 1) = 1 - 2 * r by ring]
  have hlo_lim :
      Tendsto (fun M : ℕ ↦ (((K : ℝ) + 1) ^ (1 - 2 * r) - ((K : ℝ) + 1 + M) ^ (1 - 2 * r)) /
        (2 * r - 1)) atTop (𝓝 (((K : ℝ) + 1) ^ (1 - 2 * r) / (2 * r - 1))) := by
    simpa only [sub_zero] using (tendsto_const_nhds.sub hzero1).div_const (2 * r - 1)
  have hhi_lim :
      Tendsto (fun M : ℕ ↦ ((K : ℝ) ^ (1 - 2 * r) - ((K : ℝ) + M) ^ (1 - 2 * r)) / (2 * r - 1))
        atTop (𝓝 ((K : ℝ) ^ (1 - 2 * r) / (2 * r - 1))) := by
    simpa only [sub_zero] using (tendsto_const_nhds.sub hzero2).div_const (2 * r - 1)
  have hsum_lim := hs.hasSum.tendsto_sum_nat
  exact ⟨le_of_tendsto_of_tendsto hlo_lim hsum_lim (Eventually.of_forall fun M ↦ (hpartial M).1),
    le_of_tendsto_of_tendsto hsum_lim hhi_lim (Eventually.of_forall fun M ↦ (hpartial M).2)⟩

/-- Exact continuous inversion ratio for exponential decay (L317–319):
`log(1 / τ) / log(1 / r)` divided by `(1 / 2) log(1 / τ) / log(1 / r)` equals `2`. -/
theorem geometric_continuous_savings_ratio {r τ : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (hτ0 : 0 < τ) (hτ1 : τ < 1) :
    (Real.log (1 / τ) / Real.log (1 / r)) /
      ((1 / 2) * Real.log (1 / τ) / Real.log (1 / r)) = 2 := by
  have hlogr : 0 < Real.log (1 / r) := Real.log_pos (one_lt_one_div hr0 hr1)
  have hlogτ : 0 < Real.log (1 / τ) := Real.log_pos (one_lt_one_div hτ0 hτ1)
  field_simp [hlogr.ne', hlogτ.ne']

/-- **Exponential decay resource savings** (L315–323): under geometric tail decay
`c₁ r^K ≤ ε(K) ≤ c₂ r^K` (`0 < r < 1`, `0 < c₁ ≤ c₂`), with deterministic error
`A₁ ε(K) ≤ E_det(K) ≤ A₂ ε(K)` and randomized error `B₁ ε(K)² ≤ E_rand(K) ≤ B₂ ε(K)²`,
the ratio of minimal kept amplitudes converges to `2` as target error `τ → 0⁺`. -/
theorem geometric_resource_savings_tendsto_two {ε E_det E_rand : ℕ → ℝ}
    {r c₁ c₂ A₁ A₂ B₁ B₂ : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hA₁ : 0 < A₁) (hA₂ : 0 < A₂) (hB₁ : 0 < B₁) (hB₂ : 0 < B₂)
    (hε : ∀ K, c₁ * r ^ K ≤ ε K ∧ ε K ≤ c₂ * r ^ K)
    (hdet : ∀ K, A₁ * ε K ≤ E_det K ∧ E_det K ≤ A₂ * ε K)
    (hrand : ∀ K, B₁ * ε K ^ 2 ≤ E_rand K ∧ E_rand K ≤ B₂ * ε K ^ 2) :
    Tendsto
      (fun τ : ℝ ↦ (minKeptCount E_det τ : ℝ) / (minKeptCount E_rand τ : ℝ))
      (𝓝[>] 0) (𝓝 2) := by
  have hlogr_pos : 0 < Real.log (1 / r) := Real.log_pos (one_lt_one_div hr0 hr1)
  have hlogr_neg : Real.log r < 0 := Real.log_neg hr0 hr1
  have hlog_inv : Real.log (1 / r) = -Real.log r := by rw [one_div, Real.log_inv]
  have hdet_bounds (τ : ℝ) (hτ : 0 < τ) (hτ_small : τ ≤ A₂ * c₂) :
      Real.log (A₁ * c₁ / τ) / Real.log (1 / r) ≤ (minKeptCount E_det τ : ℝ) ∧
        (minKeptCount E_det τ : ℝ) ≤ Real.log (A₂ * c₂ / τ) / Real.log (1 / r) + 1 := by
    have hex : ∃ K, E_det K ≤ τ := by
      have htend : Tendsto (fun K : ℕ ↦ (A₂ * c₂) * r ^ K) atTop (𝓝 0) := by
        simpa only [mul_zero] using
          tendsto_const_nhds.mul (tendsto_pow_atTop_nhds_zero_of_lt_one hr0.le hr1)
      obtain ⟨K, hK⟩ := (htend.eventually (gt_mem_nhds hτ)).exists
      exact ⟨K, ((hdet K).2.trans (mul_le_mul_of_nonneg_left (hε K).2 hA₂.le)).trans
        (by linarith)⟩
    obtain ⟨hK_le, hK_min⟩ := minKeptCount_spec hex
    set K := minKeptCount E_det τ
    constructor
    · have h1 : A₁ * c₁ * r ^ K ≤ τ := by
        have h := (hdet K).1
        have h' := (hε K).1
        nlinarith
      have h2 : r ^ K ≤ τ / (A₁ * c₁) := by
        rw [le_div_iff₀ (mul_pos hA₁ hc₁)]
        linarith
      have h3 := Real.log_le_log (pow_pos hr0 K) h2
      rw [Real.log_pow, Real.log_div hτ.ne' (mul_pos hA₁ hc₁).ne'] at h3
      rw [div_le_iff₀ hlogr_pos, hlog_inv, Real.log_div (mul_pos hA₁ hc₁).ne' hτ.ne']
      linarith
    · by_cases hK0 : K = 0
      · rw [hK0, Nat.cast_zero]
        have hlog_nonneg : 0 ≤ Real.log (A₂ * c₂ / τ) :=
          Real.log_nonneg ((one_le_div hτ).mpr hτ_small)
        have hdiv_nonneg : 0 ≤ Real.log (A₂ * c₂ / τ) / Real.log (1 / r) :=
          div_nonneg hlog_nonneg hlogr_pos.le
        linarith
      · have hK_pos : 0 < K := Nat.pos_of_ne_zero hK0
        have hprev : τ < E_det (K - 1) := hK_min (K - 1) (Nat.sub_lt hK_pos zero_lt_one)
        have h1 : τ < A₂ * c₂ * r ^ (K - 1) := by
          have h := (hdet (K - 1)).2
          have h' := (hε (K - 1)).2
          nlinarith
        have h2 : τ / (A₂ * c₂) < r ^ (K - 1) := by
          rw [div_lt_iff₀ (mul_pos hA₂ hc₂)]
          linarith
        have h3 := Real.log_lt_log (div_pos hτ (mul_pos hA₂ hc₂)) h2
        rw [Real.log_pow, Real.log_div hτ.ne' (mul_pos hA₂ hc₂).ne'] at h3
        have hcast : ((K - 1 : ℕ) : ℝ) = (K : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega : 1 ≤ K), Nat.cast_one]
        rw [hcast] at h3
        have h4 : (K : ℝ) - 1 < Real.log (A₂ * c₂ / τ) / Real.log (1 / r) := by
          rw [lt_div_iff₀ hlogr_pos, hlog_inv, Real.log_div (mul_pos hA₂ hc₂).ne' hτ.ne']
          linarith
        linarith
  have hrand_bounds (τ : ℝ) (hτ : 0 < τ) (hτ_small : τ ≤ B₂ * c₂ ^ 2) :
      Real.log (B₁ * c₁ ^ 2 / τ) / (2 * Real.log (1 / r)) ≤ (minKeptCount E_rand τ : ℝ) ∧
        (minKeptCount E_rand τ : ℝ) ≤
          Real.log (B₂ * c₂ ^ 2 / τ) / (2 * Real.log (1 / r)) + 1 := by
    have hr2_pos : 0 < r ^ 2 := sq_pos_of_pos hr0
    have hr2_lt : r ^ 2 < 1 := by nlinarith
    have hex : ∃ K, E_rand K ≤ τ := by
      have htend : Tendsto (fun K : ℕ ↦ (B₂ * c₂ ^ 2) * (r ^ 2) ^ K) atTop (𝓝 0) := by
        simpa only [mul_zero] using
          tendsto_const_nhds.mul (tendsto_pow_atTop_nhds_zero_of_lt_one hr2_pos.le hr2_lt)
      obtain ⟨K, hK⟩ := (htend.eventually (gt_mem_nhds hτ)).exists
      refine ⟨K, ?_⟩
      have hε_nonneg : 0 ≤ ε K := le_trans (mul_nonneg hc₁.le (pow_nonneg hr0.le K)) (hε K).1
      have hε_sq : ε K ^ 2 ≤ c₂ ^ 2 * (r ^ 2) ^ K := by
        have hsq := sq_le_sq' (by linarith [mul_nonneg hc₂.le (pow_nonneg hr0.le K)]) (hε K).2
        rw [mul_pow, ← pow_mul, mul_comm K 2, pow_mul] at hsq
        exact hsq
      have h1 := (hrand K).2
      nlinarith
    obtain ⟨hK_le, hK_min⟩ := minKeptCount_spec hex
    set K := minKeptCount E_rand τ
    have hlogr2_pos : 0 < 2 * Real.log (1 / r) := by linarith
    constructor
    · have hε_sq : c₁ ^ 2 * (r ^ 2) ^ K ≤ ε K ^ 2 := by
        have hlo_nonneg : 0 ≤ c₁ * r ^ K := mul_nonneg hc₁.le (pow_nonneg hr0.le K)
        have hsq := sq_le_sq' (by linarith [(hε K).1]) (hε K).1
        rw [mul_pow, ← pow_mul, mul_comm K 2, pow_mul] at hsq
        exact hsq
      have h1 : B₁ * c₁ ^ 2 * (r ^ 2) ^ K ≤ τ := by
        have h := (hrand K).1
        nlinarith
      have h2 : (r ^ 2) ^ K ≤ τ / (B₁ * c₁ ^ 2) := by
        rw [le_div_iff₀ (mul_pos hB₁ (sq_pos_of_pos hc₁))]
        linarith
      have h3 := Real.log_le_log (pow_pos hr2_pos K) h2
      rw [Real.log_pow, Real.log_pow,
        Real.log_div hτ.ne' (mul_pos hB₁ (sq_pos_of_pos hc₁)).ne'] at h3
      rw [div_le_iff₀ hlogr2_pos, hlog_inv,
        Real.log_div (mul_pos hB₁ (sq_pos_of_pos hc₁)).ne' hτ.ne']
      push_cast at h3
      linarith
    · by_cases hK0 : K = 0
      · rw [hK0, Nat.cast_zero]
        have hlog_nonneg : 0 ≤ Real.log (B₂ * c₂ ^ 2 / τ) :=
          Real.log_nonneg ((one_le_div hτ).mpr hτ_small)
        have hdiv_nonneg : 0 ≤ Real.log (B₂ * c₂ ^ 2 / τ) / (2 * Real.log (1 / r)) :=
          div_nonneg hlog_nonneg hlogr2_pos.le
        linarith
      · have hK_pos : 0 < K := Nat.pos_of_ne_zero hK0
        have hprev : τ < E_rand (K - 1) := hK_min (K - 1) (Nat.sub_lt hK_pos zero_lt_one)
        have hε_nonneg : 0 ≤ ε (K - 1) :=
          le_trans (mul_nonneg hc₁.le (pow_nonneg hr0.le (K - 1))) (hε (K - 1)).1
        have hε_sq : ε (K - 1) ^ 2 ≤ c₂ ^ 2 * (r ^ 2) ^ (K - 1) := by
          have hsq := sq_le_sq' (by linarith [mul_nonneg hc₂.le (pow_nonneg hr0.le (K - 1))])
            (hε (K - 1)).2
          rw [mul_pow, ← pow_mul, mul_comm (K - 1) 2, pow_mul] at hsq
          exact hsq
        have h1 : τ < B₂ * c₂ ^ 2 * (r ^ 2) ^ (K - 1) := by
          have h := (hrand (K - 1)).2
          nlinarith
        have h2 : τ / (B₂ * c₂ ^ 2) < (r ^ 2) ^ (K - 1) := by
          rw [div_lt_iff₀ (mul_pos hB₂ (sq_pos_of_pos hc₂))]
          linarith
        have h3 := Real.log_lt_log (div_pos hτ (mul_pos hB₂ (sq_pos_of_pos hc₂))) h2
        rw [Real.log_pow, Real.log_pow, Real.log_div hτ.ne'
          (mul_pos hB₂ (sq_pos_of_pos hc₂)).ne'] at h3
        have hcast : ((K - 1 : ℕ) : ℝ) = (K : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega : 1 ≤ K), Nat.cast_one]
        rw [hcast] at h3
        push_cast at h3
        have h4 : (K : ℝ) - 1 < Real.log (B₂ * c₂ ^ 2 / τ) / (2 * Real.log (1 / r)) := by
          rw [lt_div_iff₀ hlogr2_pos, hlog_inv,
            Real.log_div (mul_pos hB₂ (sq_pos_of_pos hc₂)).ne' hτ.ne']
          linarith
        linarith
  have hlogτ_inf : Tendsto (fun τ : ℝ ↦ Real.log (1 / τ)) (𝓝[>] 0) atTop := by
    have hinv : Tendsto (fun τ : ℝ ↦ (1 : ℝ) / τ) (𝓝[>] 0) atTop := by
      simpa only [one_div] using tendsto_inv_nhdsGT_zero
    exact Real.tendsto_log_atTop.comp hinv
  have hdiv_lim (C : ℝ) (hC : 0 < C) :
      Tendsto (fun τ : ℝ ↦ Real.log (C / τ) / Real.log (1 / τ)) (𝓝[>] 0) (𝓝 1) := by
    have h0 : Tendsto (fun τ : ℝ ↦ Real.log C / Real.log (1 / τ) + 1) (𝓝[>] 0) (𝓝 (0 + 1)) :=
      (tendsto_const_nhds.div_atTop hlogτ_inf).add tendsto_const_nhds
    rw [zero_add] at h0
    refine h0.congr' ?_
    filter_upwards [self_mem_nhdsWithin, hlogτ_inf.eventually_gt_atTop 0] with τ hτ hlog
    have hτ_pos : 0 < τ := hτ
    have hlog_eq : Real.log (C / τ) = Real.log C + Real.log (1 / τ) := by
      rw [Real.log_div hC.ne' hτ_pos.ne', one_div, Real.log_inv]
      ring
    rw [hlog_eq]
    field_simp [hlog.ne']
  have hdet_lim :
      Tendsto (fun τ : ℝ ↦ (minKeptCount E_det τ : ℝ) / (Real.log (1 / τ) / Real.log (1 / r)))
        (𝓝[>] 0) (𝓝 1) := by
    have hhi : Tendsto
        (fun τ : ℝ ↦
          (Real.log (A₂ * c₂ / τ) / Real.log (1 / r) + 1) / (Real.log (1 / τ) / Real.log (1 / r)))
        (𝓝[>] 0) (𝓝 1) := by
      have h0 : Tendsto
          (fun τ : ℝ ↦
            Real.log (A₂ * c₂ / τ) / Real.log (1 / τ) +
              Real.log (1 / r) / Real.log (1 / τ))
          (𝓝[>] 0) (𝓝 (1 + 0)) :=
        (hdiv_lim (A₂ * c₂) (mul_pos hA₂ hc₂)).add (tendsto_const_nhds.div_atTop hlogτ_inf)
      rw [add_zero] at h0
      refine h0.congr' ?_
      filter_upwards [hlogτ_inf.eventually_gt_atTop 0] with τ hlog
      field_simp [hlogr_pos.ne', hlog.ne']
    have hlo : Tendsto
        (fun τ : ℝ ↦
          (Real.log (A₁ * c₁ / τ) / Real.log (1 / r)) / (Real.log (1 / τ) / Real.log (1 / r)))
        (𝓝[>] 0) (𝓝 1) := by
      refine (hdiv_lim (A₁ * c₁) (mul_pos hA₁ hc₁)).congr' ?_
      filter_upwards [hlogτ_inf.eventually_gt_atTop 0] with τ hlog
      field_simp [hlogr_pos.ne', hlog.ne']
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
    · filter_upwards [self_mem_nhdsWithin,
        nhdsWithin_le_nhds (Iio_mem_nhds (mul_pos hA₂ hc₂)),
        hlogτ_inf.eventually_gt_atTop 0] with τ hτ hτs hlog
      exact div_le_div_of_nonneg_right (hdet_bounds τ hτ hτs.le).1 (div_pos hlog hlogr_pos).le
    · filter_upwards [self_mem_nhdsWithin,
        nhdsWithin_le_nhds (Iio_mem_nhds (mul_pos hA₂ hc₂)),
        hlogτ_inf.eventually_gt_atTop 0] with τ hτ hτs hlog
      exact div_le_div_of_nonneg_right (hdet_bounds τ hτ hτs.le).2 (div_pos hlog hlogr_pos).le
  have hrand_lim :
      Tendsto (fun τ : ℝ ↦ (minKeptCount E_rand τ : ℝ) / (Real.log (1 / τ) / Real.log (1 / r)))
        (𝓝[>] 0) (𝓝 (1 / 2)) := by
    have hhi : Tendsto
        (fun τ : ℝ ↦
          (Real.log (B₂ * c₂ ^ 2 / τ) / (2 * Real.log (1 / r)) + 1) /
            (Real.log (1 / τ) / Real.log (1 / r)))
        (𝓝[>] 0) (𝓝 (1 / 2)) := by
      have h0 : Tendsto
          (fun τ : ℝ ↦
            (Real.log (B₂ * c₂ ^ 2 / τ) / Real.log (1 / τ)) / 2 +
              Real.log (1 / r) / Real.log (1 / τ))
          (𝓝[>] 0) (𝓝 (1 / 2 + 0)) :=
        ((hdiv_lim (B₂ * c₂ ^ 2) (mul_pos hB₂ (sq_pos_of_pos hc₂))).div_const 2).add
          (tendsto_const_nhds.div_atTop hlogτ_inf)
      rw [add_zero] at h0
      refine h0.congr' ?_
      filter_upwards [hlogτ_inf.eventually_gt_atTop 0] with τ hlog
      field_simp [hlogr_pos.ne', hlog.ne']
    have hlo : Tendsto
        (fun τ : ℝ ↦
          (Real.log (B₁ * c₁ ^ 2 / τ) / (2 * Real.log (1 / r))) /
            (Real.log (1 / τ) / Real.log (1 / r)))
        (𝓝[>] 0) (𝓝 (1 / 2)) := by
      have h0 := (hdiv_lim (B₁ * c₁ ^ 2) (mul_pos hB₁ (sq_pos_of_pos hc₁))).div_const 2
      refine h0.congr' ?_
      filter_upwards [hlogτ_inf.eventually_gt_atTop 0] with τ hlog
      field_simp [hlogr_pos.ne', hlog.ne']
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
    · filter_upwards [self_mem_nhdsWithin,
        nhdsWithin_le_nhds (Iio_mem_nhds (mul_pos hB₂ (sq_pos_of_pos hc₂))),
        hlogτ_inf.eventually_gt_atTop 0] with τ hτ hτs hlog
      exact div_le_div_of_nonneg_right (hrand_bounds τ hτ hτs.le).1 (div_pos hlog hlogr_pos).le
    · filter_upwards [self_mem_nhdsWithin,
        nhdsWithin_le_nhds (Iio_mem_nhds (mul_pos hB₂ (sq_pos_of_pos hc₂))),
        hlogτ_inf.eventually_gt_atTop 0] with τ hτ hτs hlog
      exact div_le_div_of_nonneg_right (hrand_bounds τ hτ hτs.le).2 (div_pos hlog hlogr_pos).le
  have hquot := hdet_lim.div hrand_lim (by norm_num : (1 / 2 : ℝ) ≠ 0)
  rw [show (1 : ℝ) / (1 / 2) = 2 by norm_num] at hquot
  refine hquot.congr' ?_
  filter_upwards [hlogτ_inf.eventually_gt_atTop 0] with τ hlog
  dsimp only [Pi.div_apply]
  have hd_ne : Real.log (1 / τ) / Real.log (1 / r) ≠ 0 := (div_pos hlog hlogr_pos).ne'
  exact div_div_div_cancel_right₀ hd_ne _ _

/-- **Power-law decay resource savings** (L315–323): under power-law tail decay
`c₁ K^((1 - 2r)/2) ≤ ε(K) ≤ c₂ K^((1 - 2r)/2)` (`r > 1`, `K ≥ 1`), with deterministic error
`A₁ ε(K) ≤ E_det(K) ≤ A₂ ε(K)` and randomized error `B₁ ε(K)² ≤ E_rand(K) ≤ B₂ ε(K)²`
(and `E_det 0 > 0`, `E_rand 0 > 0`), there exist positive constants `L_d, U_d, L_r, U_r, L_q, U_q`
and `τ₀ > 0` such that for all `τ ∈ (0, τ₀]`:
* `L_d τ^(-2 / (2r - 1)) ≤ K_det(τ) ≤ U_d τ^(-2 / (2r - 1))`,
* `L_r τ^(-1 / (2r - 1)) ≤ K_rand(τ) ≤ U_r τ^(-1 / (2r - 1))`, and
* `L_q τ^(-1 / (2r - 1)) ≤ K_det(τ) / K_rand(τ) ≤ U_q τ^(-1 / (2r - 1))`. -/
theorem powerLaw_resource_savings_bounds {ε E_det E_rand : ℕ → ℝ}
    {r c₁ c₂ A₁ A₂ B₁ B₂ : ℝ} (hr : 1 < r)
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hA₁ : 0 < A₁) (hA₂ : 0 < A₂) (hB₁ : 0 < B₁) (hB₂ : 0 < B₂)
    (hdet0 : 0 < E_det 0) (hrand0 : 0 < E_rand 0)
    (hε : ∀ K : ℕ, 1 ≤ K → c₁ * (K : ℝ) ^ ((1 - 2 * r) / 2) ≤ ε K ∧
      ε K ≤ c₂ * (K : ℝ) ^ ((1 - 2 * r) / 2))
    (hdet : ∀ K : ℕ, 1 ≤ K → A₁ * ε K ≤ E_det K ∧ E_det K ≤ A₂ * ε K)
    (hrand : ∀ K : ℕ, 1 ≤ K → B₁ * ε K ^ 2 ≤ E_rand K ∧ E_rand K ≤ B₂ * ε K ^ 2) :
    ∃ (τ₀ L_d U_d L_r U_r L_q U_q : ℝ),
      0 < τ₀ ∧ 0 < L_d ∧ 0 < U_d ∧ 0 < L_r ∧ 0 < U_r ∧ 0 < L_q ∧ 0 < U_q ∧
      ∀ τ, 0 < τ → τ ≤ τ₀ →
        (L_d * τ ^ (-(2 / (2 * r - 1))) ≤ (minKeptCount E_det τ : ℝ) ∧
          (minKeptCount E_det τ : ℝ) ≤ U_d * τ ^ (-(2 / (2 * r - 1)))) ∧
        (L_r * τ ^ (-(1 / (2 * r - 1))) ≤ (minKeptCount E_rand τ : ℝ) ∧
          (minKeptCount E_rand τ : ℝ) ≤ U_r * τ ^ (-(1 / (2 * r - 1)))) ∧
        (L_q * τ ^ (-(1 / (2 * r - 1))) ≤
            (minKeptCount E_det τ : ℝ) / (minKeptCount E_rand τ : ℝ) ∧
          (minKeptCount E_det τ : ℝ) / (minKeptCount E_rand τ : ℝ) ≤
            U_q * τ ^ (-(1 / (2 * r - 1)))) := by
  set β : ℝ := (2 * r - 1) / 2
  have hβ : 0 < β := by dsimp only [β]; linarith
  have h2r1 : 0 < 2 * r - 1 := by linarith
  have hnegβ : (1 - 2 * r) / 2 = -β := by dsimp only [β]; ring
  set L_d : ℝ := (A₁ * c₁) ^ (1 / β)
  set U_d : ℝ := 2 * (A₂ * c₂) ^ (1 / β)
  set L_r : ℝ := (B₁ * c₁ ^ 2) ^ (1 / (2 * β))
  set U_r : ℝ := 2 * (B₂ * c₂ ^ 2) ^ (1 / (2 * β))
  have hLd : 0 < L_d := Real.rpow_pos_of_pos (mul_pos hA₁ hc₁) _
  have hUd : 0 < U_d := mul_pos two_pos (Real.rpow_pos_of_pos (mul_pos hA₂ hc₂) _)
  have hLr : 0 < L_r := Real.rpow_pos_of_pos (mul_pos hB₁ (sq_pos_of_pos hc₁)) _
  have hUr : 0 < U_r := mul_pos two_pos (Real.rpow_pos_of_pos (mul_pos hB₂ (sq_pos_of_pos hc₂)) _)
  set τ₀ : ℝ := min (min (E_det 0 / 2) (E_rand 0 / 2))
    (min (A₂ * c₂) (B₂ * c₂ ^ 2))
  have hτ₀ : 0 < τ₀ := by
    refine lt_min (lt_min (half_pos hdet0) (half_pos hrand0))
      (lt_min (mul_pos hA₂ hc₂) (mul_pos hB₂ (sq_pos_of_pos hc₂)))
  refine ⟨τ₀, L_d, U_d, L_r, U_r, L_d / U_r, U_d / L_r, hτ₀, hLd, hUd, hLr, hUr,
    div_pos hLd hUr, div_pos hUd hLr, ?_⟩
  intro τ hτ_pos hτ_le
  have hτ_det0 : τ < E_det 0 := by
    have h1 : τ₀ ≤ E_det 0 / 2 := (min_le_left _ _).trans (min_le_left _ _)
    linarith
  have hτ_rand0 : τ < E_rand 0 := by
    have h1 : τ₀ ≤ E_rand 0 / 2 := (min_le_left _ _).trans (min_le_right _ _)
    linarith
  have hτ_A2 : τ ≤ A₂ * c₂ := hτ_le.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hτ_B2 : τ ≤ B₂ * c₂ ^ 2 := hτ_le.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hexp_d : -(2 / (2 * r - 1)) = -(1 / β) := by dsimp only [β]; field_simp [h2r1.ne']
  have hexp_r : -(1 / (2 * r - 1)) = -(1 / (2 * β)) := by dsimp only [β]; field_simp [h2r1.ne']
  -- Helper inversion for `E K` sandwiched by `M₁ K^(-p) ≤ E K ≤ M₂ K^(-p)` for `K ≥ 1`.
  have hinvert (E : ℕ → ℝ) (p M₁ M₂ : ℝ) (hp : 0 < p) (hM₁ : 0 < M₁) (hM₂ : 0 < M₂)
      (hE0 : τ < E 0) (hτM₂ : τ ≤ M₂)
      (hE : ∀ K : ℕ, 1 ≤ K → M₁ * (K : ℝ) ^ (-p) ≤ E K ∧ E K ≤ M₂ * (K : ℝ) ^ (-p)) :
      M₁ ^ (1 / p) * τ ^ (-(1 / p)) ≤ (minKeptCount E τ : ℝ) ∧
        (minKeptCount E τ : ℝ) ≤ 2 * M₂ ^ (1 / p) * τ ^ (-(1 / p)) := by
    set X : ℝ := (M₂ / τ) ^ (1 / p)
    have hX_ge_one : 1 ≤ X := Real.one_le_rpow ((one_le_div hτ_pos).mpr hτM₂) (by positivity)
    let K₀ : ℕ := ⌈X⌉₊
    have hK₀_ge_X : X ≤ (K₀ : ℝ) := Nat.le_ceil X
    have hK₀_pos : 1 ≤ K₀ := by
      have : (1 : ℝ) ≤ (K₀ : ℝ) := hX_ge_one.trans hK₀_ge_X
      exact_mod_cast this
    have hK₀_le : (K₀ : ℝ) ≤ 2 * X := by
      have hceil : (K₀ : ℝ) < X + 1 := Nat.ceil_lt_add_one (by linarith)
      linarith
    have hK₀_ok : E K₀ ≤ τ := by
      have h1 := (hE K₀ hK₀_pos).2
      have hpow : (K₀ : ℝ) ^ (-p) ≤ X ^ (-p) := by
        rw [Real.rpow_neg (by linarith), Real.rpow_neg (by linarith)]
        exact inv_anti₀ (Real.rpow_pos_of_pos (by linarith) p)
          (Real.rpow_le_rpow (by linarith) hK₀_ge_X hp.le)
      have hXp : X ^ (-p) = τ / M₂ := by
        dsimp only [X]
        rw [← Real.rpow_mul (div_pos hM₂ hτ_pos).le,
          show 1 / p * (-p) = -1 by field_simp [hp.ne'], Real.rpow_neg_one, inv_div]
      calc
        E K₀ ≤ M₂ * (K₀ : ℝ) ^ (-p) := h1
        _ ≤ M₂ * X ^ (-p) := mul_le_mul_of_nonneg_left hpow hM₂.le
        _ = M₂ * (τ / M₂) := by rw [hXp]
        _ = τ := mul_div_cancel₀ τ hM₂.ne'
    have hex : ∃ K, E K ≤ τ := ⟨K₀, hK₀_ok⟩
    obtain ⟨hmin_le, hmin_lt⟩ := minKeptCount_spec hex
    set K := minKeptCount E τ
    have hK_ge1 : 1 ≤ K := by
      by_contra h0
      have hK0 : K = 0 := by omega
      rw [hK0] at hmin_le
      linarith
    have hK_le_K₀ : K ≤ K₀ := by
      by_contra hgt
      push Not at hgt
      exact absurd hK₀_ok (not_le_of_gt (hmin_lt K₀ hgt))
    constructor
    · have h1 : M₁ * (K : ℝ) ^ (-p) ≤ τ := (hE K hK_ge1).1.trans hmin_le
      have h2 : M₁ / τ ≤ (K : ℝ) ^ p := by
        have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK_ge1
        rw [Real.rpow_neg hK_pos.le] at h1
        rw [div_le_iff₀ hτ_pos]
        have hKp := Real.rpow_pos_of_pos hK_pos p
        have := mul_le_mul_of_nonneg_right h1 hKp.le
        rw [mul_assoc, inv_mul_cancel₀ hKp.ne', mul_one] at this
        linarith
      have h3 := Real.rpow_le_rpow (div_pos hM₁ hτ_pos).le h2 (div_nonneg zero_le_one hp.le)
      rw [← Real.rpow_mul (Nat.cast_nonneg K), show p * (1 / p) = 1 by field_simp [hp.ne'],
        Real.rpow_one, Real.div_rpow hM₁.le hτ_pos.le, div_eq_mul_inv,
        ← Real.rpow_neg hτ_pos.le] at h3
      exact h3
    · have hX_eq : X = M₂ ^ (1 / p) * τ ^ (-(1 / p)) := by
        dsimp only [X]
        rw [Real.div_rpow hM₂.le hτ_pos.le, div_eq_mul_inv, ← Real.rpow_neg hτ_pos.le]
      have hK_le_real : (K : ℝ) ≤ (K₀ : ℝ) := Nat.cast_le.mpr hK_le_K₀
      calc
        (K : ℝ) ≤ (K₀ : ℝ) := hK_le_real
        _ ≤ 2 * X := hK₀_le
        _ = 2 * M₂ ^ (1 / p) * τ ^ (-(1 / p)) := by rw [hX_eq]; ring
  have hdet_bnd := hinvert E_det β (A₁ * c₁) (A₂ * c₂) hβ (mul_pos hA₁ hc₁) (mul_pos hA₂ hc₂)
    hτ_det0 hτ_A2 fun K hK ↦ by
      have h1 := hε K hK
      have h2 := hdet K hK
      rw [hnegβ] at h1
      exact ⟨by nlinarith, by nlinarith⟩
  have hrand_bnd := hinvert E_rand (2 * β) (B₁ * c₁ ^ 2) (B₂ * c₂ ^ 2) (by linarith)
    (mul_pos hB₁ (sq_pos_of_pos hc₁)) (mul_pos hB₂ (sq_pos_of_pos hc₂)) hτ_rand0 hτ_B2 fun K hK ↦ by
      have h1 := hε K hK
      have h2 := hrand K hK
      rw [hnegβ] at h1
      have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
      have hrpow_sq : ((K : ℝ) ^ (-β)) ^ 2 = (K : ℝ) ^ (-(2 * β)) := by
        rw [← Real.rpow_natCast ((K : ℝ) ^ (-β)) 2, ← Real.rpow_mul hK_pos.le]
        congr 1
        push_cast
        ring
      have hε_nonneg : 0 ≤ ε K :=
        le_trans (mul_nonneg hc₁.le (Real.rpow_nonneg hK_pos.le (-β))) h1.1
      have hsq_lo : c₁ ^ 2 * (K : ℝ) ^ (-(2 * β)) ≤ ε K ^ 2 := by
        have hsq := sq_le_sq'
          (by linarith [mul_nonneg hc₁.le (Real.rpow_nonneg hK_pos.le (-β))]) h1.1
        rw [mul_pow, hrpow_sq] at hsq
        exact hsq
      have hsq_hi : ε K ^ 2 ≤ c₂ ^ 2 * (K : ℝ) ^ (-(2 * β)) := by
        have hsq := sq_le_sq'
          (by linarith [mul_nonneg hc₂.le (Real.rpow_nonneg hK_pos.le (-β))]) h1.2
        rw [mul_pow, hrpow_sq] at hsq
        exact hsq
      exact ⟨by nlinarith, by nlinarith⟩
  rw [← hexp_d] at hdet_bnd
  rw [← hexp_r] at hrand_bnd
  refine ⟨hdet_bnd, hrand_bnd, ?_, ?_⟩
  · have hτr_pos : 0 < τ ^ (-(1 / (2 * r - 1))) := Real.rpow_pos_of_pos hτ_pos _
    have hKrand_pos : 0 < (minKeptCount E_rand τ : ℝ) :=
      lt_of_lt_of_le (mul_pos hLr hτr_pos) hrand_bnd.1
    have hpow_mul : τ ^ (-(1 / (2 * r - 1))) * τ ^ (-(1 / (2 * r - 1))) =
        τ ^ (-(2 / (2 * r - 1))) := by
      rw [← Real.rpow_add hτ_pos]
      congr 1
      ring
    rw [le_div_iff₀ hKrand_pos]
    calc
      L_d / U_r * τ ^ (-(1 / (2 * r - 1))) * (minKeptCount E_rand τ : ℝ)
          ≤ L_d / U_r * τ ^ (-(1 / (2 * r - 1))) * (U_r * τ ^ (-(1 / (2 * r - 1)))) :=
            mul_le_mul_of_nonneg_left hrand_bnd.2 (by positivity)
      _ = L_d * (τ ^ (-(1 / (2 * r - 1))) * τ ^ (-(1 / (2 * r - 1)))) := by
            field_simp [hUr.ne']
      _ = L_d * τ ^ (-(2 / (2 * r - 1))) := by rw [hpow_mul]
      _ ≤ (minKeptCount E_det τ : ℝ) := hdet_bnd.1
  · have hτr_pos : 0 < τ ^ (-(1 / (2 * r - 1))) := Real.rpow_pos_of_pos hτ_pos _
    have hKrand_pos : 0 < (minKeptCount E_rand τ : ℝ) :=
      lt_of_lt_of_le (mul_pos hLr hτr_pos) hrand_bnd.1
    have hpow_mul : τ ^ (-(1 / (2 * r - 1))) * τ ^ (-(1 / (2 * r - 1))) =
        τ ^ (-(2 / (2 * r - 1))) := by
      rw [← Real.rpow_add hτ_pos]
      congr 1
      ring
    rw [div_le_iff₀ hKrand_pos]
    calc
      (minKeptCount E_det τ : ℝ) ≤ U_d * τ ^ (-(2 / (2 * r - 1))) := hdet_bnd.2
      _ = U_d * (τ ^ (-(1 / (2 * r - 1))) * τ ^ (-(1 / (2 * r - 1)))) := by rw [hpow_mul]
      _ = U_d / L_r * τ ^ (-(1 / (2 * r - 1))) * (L_r * τ ^ (-(1 / (2 * r - 1)))) := by
            field_simp [hLr.ne']
      _ ≤ U_d / L_r * τ ^ (-(1 / (2 * r - 1))) * (minKeptCount E_rand τ : ℝ) :=
            mul_le_mul_of_nonneg_left hrand_bnd.1 (by positivity)

end Papers.arxiv_2510_12247
