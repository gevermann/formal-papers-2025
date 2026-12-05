module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. I. Yukalov, E. P. Yukalova, D. Sornette,
   "Self-Similar Bridge between Regular and Critical Regions", arXiv:2503.23386 (v1),
   https://arxiv.org/abs/2503.23386v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Order.Filter.Basic
public import Mathlib.Topology.Order.Basic
public import Papers.arxiv_2503_23386.FactorApproximants

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Critical Point Extrapolation and Minimal-Information Limits for Factor Approximants

Formalization of the second half of Section 2 ("Self-Similar Approximation Theory",
Equations `\label{A4}`–`\label{A10}`) of V. I. Yukalov, E. P. Yukalova, and D. Sornette,
*Self-Similar Bridge between Regular and Critical Regions* (`arXiv:2503.23386v1`).

## Main declarations

- `criticalPoint`, `criticalPoint_def`, `criticalPoint_apply`, `criticalExponent`,
  `criticalExponent_def`, `criticalExponent_apply`, `factor_critical_rewrite`,
  `repairedCriticalAmplitude`, `repairedCriticalAmplitude_ne_zero`, `critical_factorization`,
  `tendsto_critical_amplitude`, `unscaledCriticalAmplitudePaper`, `erratum_A7_counterexample`,
  `erratum_A7_counterexample_tendsto`: critical point, critical exponent, exact algebraic
  factorization near the critical point, repaired critical amplitude limit, and counterexample
  to the unscaled amplitude formula.
- `large_variable_critical_identity`, `tendsto_large_variable_atTop`,
  `tendsto_large_variable_critical`: large-variable inversion transformation (`z = x⁻¹`) and its
  asymptotic and critical limits.
- `iteratedDeriv_zero_singleFactor`, `iteratedDeriv_one_singleFactor`,
  `iteratedDeriv_two_singleFactor`, `quadratic_training_consistency`,
  `erratum_A8_a2_zero_limit`, `erratum_A8_tendsto_a2_zero`, `repaired_A8_limit`,
  `tendsto_exponential_limit`, `tendsto_factorApproximant_exponential_limit`,
  `tendsto_factorApproximant_of_a2`: minimal-information single-factor Maclaurin derivatives,
  quadratic consistency relation, correction to the `a₂` limit, and exponential limit.

## Source correspondence

- Equations `\label{A4}`–`\label{A7}`: `criticalPoint`, `criticalExponent`,
  `factor_critical_rewrite`, `repairedCriticalAmplitude`, `repairedCriticalAmplitude_ne_zero`,
  `critical_factorization`, `tendsto_critical_amplitude`, `unscaledCriticalAmplitudePaper`,
  `erratum_A7_counterexample`, `erratum_A7_counterexample_tendsto`.
- Large-variable inversion (`z = 1 / x`, lines 311–313): `large_variable_critical_identity`,
  `tendsto_large_variable_atTop`, `tendsto_large_variable_critical`.
- Equations `\label{A8}`–`\label{A10}`: `iteratedDeriv_zero_singleFactor`,
  `iteratedDeriv_one_singleFactor`, `iteratedDeriv_two_singleFactor`,
  `quadratic_training_consistency`, `erratum_A8_a2_zero_limit`, `erratum_A8_tendsto_a2_zero`,
  `repaired_A8_limit`, `tendsto_exponential_limit`,
  `tendsto_factorApproximant_exponential_limit`, `tendsto_factorApproximant_of_a2`.

## Formalization Notes

1. **Missing critical amplitude scale factor in `\label{A7}`**: Rewriting `1 + A_m x` as
   `x_c⁻¹ (x_c - x)` where `x_c = |A_m|⁻¹` yields `(1 + A_m x) ^ n_m = x_c ^ α * (x_c - x) ^ (-α)`
   for `α = |n_m| = -n_m`, so the critical amplitude carries an additional factor `x_c ^ α`
   (`repairedCriticalAmplitude`). For `k = 2` (`N = 1`), `a₀ = 1`, `A₀ = -2`, `n₀ = -1`, all
   hypotheses hold with `x_c = 1 / 2` and `α = 1`, giving critical amplitude `1 / 2` rather than
   the unscaled value `1` (`erratum_A7_counterexample`).
2. **Minimal-information quadratic `a₂` limit in `\label{A8}`–`\label{A9}`**: Matching
   `f*(x) = a₀ (1 + A x) ^ n` to `a₀ + a₁ x + a₂ x ^ 2` with `a₀ ≠ 0` enforces
   `a₂ = a₁ ^ 2 / (2 * a₀) - (a₁ / 2) * A`. Consequently, sending `a₂ → 0` while keeping fixed
   nonzero `a₀` and `a₁` drives `A → a₁ / a₀ ≠ 0` and `n → 1` rather than `A → 0`
   (`erratum_A8_a2_zero_limit`, `erratum_A8_tendsto_a2_zero`); the limit `A → 0` producing the
   exponential approximant `\label{A10}` occurs instead as `a₂ → a₁ ^ 2 / (2 * a₀)`
   (`repaired_A8_limit`, `tendsto_factorApproximant_of_a2`).
-/

@[expose] public section

open Filter Topology

namespace Papers.arxiv_2503_23386

/-! ### Critical Point, Critical Exponent, Repaired Critical Amplitude, and Inversion -/

/-- Critical point `x_c = |A_m|⁻¹` associated with a negative scale parameter `A_m`. -/
noncomputable def criticalPoint (A_m : ℝ) : ℝ :=
  |A_m|⁻¹

/-- Definitional equality for `criticalPoint`. -/
theorem criticalPoint_def (A_m : ℝ) :
    criticalPoint A_m = |A_m|⁻¹ :=
  rfl

/-- Evaluation formula for `criticalPoint`. -/
@[simp]
theorem criticalPoint_apply (A_m : ℝ) :
    criticalPoint A_m = |A_m|⁻¹ :=
  rfl

/-- Critical exponent `α = |n_m|` associated with a negative factor exponent `n_m`. -/
def criticalExponent (n_m : ℝ) : ℝ :=
  |n_m|

/-- Definitional equality for `criticalExponent`. -/
theorem criticalExponent_def (n_m : ℝ) :
    criticalExponent n_m = |n_m| :=
  rfl

/-- Evaluation formula for `criticalExponent`. -/
@[simp]
theorem criticalExponent_apply (n_m : ℝ) :
    criticalExponent n_m = |n_m| :=
  rfl

private lemma tendsto_finset_prod_nhds {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (l : Filter ℝ) (c : ι → ℝ) (hf : ∀ i ∈ s, Filter.Tendsto (f i) l (𝓝 (c i))) :
    Filter.Tendsto (fun x ↦ ∏ i ∈ s, f i x) l (𝓝 (∏ i ∈ s, c i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).mul
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-- Exact factor rewrite `(1 + A_m * x) ^ n_m = (|A_m|⁻¹) ^ |n_m| * (|A_m|⁻¹ - x) ^ (-|n_m|)`
for `A_m < 0`, `n_m < 0`, and `x < |A_m|⁻¹`. -/
theorem factor_critical_rewrite (A_m n_m x : ℝ) (hA : A_m < 0) (hn : n_m < 0)
    (hx : x < |A_m|⁻¹) :
    (1 + A_m * x) ^ n_m = (|A_m|⁻¹) ^ |n_m| * (|A_m|⁻¹ - x) ^ (-|n_m|) := by
  have habsA : |A_m| = -A_m := abs_of_neg hA
  have habsn : |n_m| = -n_m := abs_of_neg hn
  have hdiff_pos : 0 < |A_m|⁻¹ - x := sub_pos.mpr hx
  have hlin : 1 + A_m * x = |A_m| * (|A_m|⁻¹ - x) := by
    rw [habsA]
    have hAne : A_m ≠ 0 := hA.ne
    field_simp
    ring
  rw [hlin, Real.mul_rpow (abs_nonneg A_m) hdiff_pos.le, habsn, neg_neg,
    Real.inv_rpow (abs_nonneg A_m), Real.rpow_neg (abs_nonneg A_m), inv_inv]

/-- Repaired critical amplitude `C_k = a₀ * x_c ^ α * ∏ j ≠ m, (1 + A_j * x_c) ^ n_j`
including the scale factor `x_c ^ α` arising from `(1 + A_m * x) ^ n_m`. -/
noncomputable def repairedCriticalAmplitude (N m : ℕ) (a₀ : ℝ) (A n : ℕ → ℝ) : ℝ :=
  a₀ * (criticalPoint (A m)) ^ (criticalExponent (n m)) *
    ∏ j ∈ Finset.range N with j ≠ m, (1 + A j * criticalPoint (A m)) ^ (n j)

/-- Exact algebraic factorization of `(x_c - x) ^ α * f*(x)` for `x < x_c`. -/
theorem critical_factorization {N m : ℕ} {a₀ x : ℝ} {A n : ℕ → ℝ} (hm : m < N)
    (hA : A m < 0) (hn : n m < 0) (hx : x < criticalPoint (A m)) :
    (criticalPoint (A m) - x) ^ (criticalExponent (n m)) * factorApproximant N a₀ A n x =
      a₀ * (criticalPoint (A m)) ^ (criticalExponent (n m)) *
        ∏ j ∈ Finset.range N with j ≠ m, (1 + A j * x) ^ (n j) := by
  have hm_mem : m ∈ Finset.range N := Finset.mem_range.mpr hm
  have hprod :
      (∏ j ∈ Finset.range N, (1 + A j * x) ^ (n j)) =
        (1 + A m * x) ^ (n m) *
          ∏ j ∈ Finset.range N with j ≠ m, (1 + A j * x) ^ (n j) := by
    rw [← Finset.mul_prod_erase (Finset.range N) (fun j ↦ (1 + A j * x) ^ (n j)) hm_mem]
    congr 1
    refine Finset.prod_congr ?_ fun _ _ ↦ rfl
    ext j
    simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_range]
    tauto
  have hdiff_pos : 0 < criticalPoint (A m) - x := sub_pos.mpr hx
  have hcancel :
      (criticalPoint (A m) - x) ^ (criticalExponent (n m)) *
        (criticalPoint (A m) - x) ^ (-(criticalExponent (n m))) = 1 := by
    rw [← Real.rpow_add hdiff_pos, add_neg_cancel, Real.rpow_zero]
  rw [criticalPoint_apply, criticalExponent_apply] at hcancel
  rw [factorApproximant_apply, hprod, criticalPoint_apply, criticalExponent_apply,
    factor_critical_rewrite (A m) (n m) x hA hn hx]
  calc
    (|A m|⁻¹ - x) ^ |n m| *
        (a₀ * ((|A m|⁻¹) ^ |n m| * (|A m|⁻¹ - x) ^ (-|n m|) *
          ∏ j ∈ Finset.range N with j ≠ m, (1 + A j * x) ^ (n j))) =
      a₀ * (|A m|⁻¹) ^ |n m| *
        ((|A m|⁻¹ - x) ^ |n m| * (|A m|⁻¹ - x) ^ (-|n m|)) *
        ∏ j ∈ Finset.range N with j ≠ m, (1 + A j * x) ^ (n j) := by ring
    _ = a₀ * (|A m|⁻¹) ^ |n m| *
        ∏ j ∈ Finset.range N with j ≠ m, (1 + A j * x) ^ (n j) := by
      rw [hcancel, mul_one]

/-- Left-hand critical-point limit `lim_{x → x_c^-} (x_c - x) ^ α * f*(x) = C_k` yielding
the repaired critical amplitude. -/
theorem tendsto_critical_amplitude {N m : ℕ} {a₀ : ℝ} {A n : ℕ → ℝ} (hm : m < N)
    (hA : A m < 0) (hn : n m < 0) (hmin : ∀ j ∈ Finset.range N, j ≠ m → A m < A j) :
    Filter.Tendsto
        (fun x ↦ (criticalPoint (A m) - x) ^ (criticalExponent (n m)) *
          factorApproximant N a₀ A n x)
        (𝓝[<] criticalPoint (A m)) (𝓝 (repairedCriticalAmplitude N m a₀ A n)) := by
  have hxc_pos : 0 < criticalPoint (A m) := inv_pos.mpr (abs_pos.mpr hA.ne)
  have hfactor_lim :
      ∀ j ∈ (Finset.range N).filter (· ≠ m),
        Filter.Tendsto (fun x : ℝ ↦ (1 + A j * x) ^ (n j))
          (𝓝 (criticalPoint (A m))) (𝓝 ((1 + A j * criticalPoint (A m)) ^ (n j))) := by
    intro j hj
    rw [Finset.mem_filter] at hj
    have hlt : A m < A j := hmin j hj.1 hj.2
    have hpos : 0 < 1 + A j * criticalPoint (A m) := by
      have hmul : A m * criticalPoint (A m) < A j * criticalPoint (A m) :=
        mul_lt_mul_of_pos_right hlt hxc_pos
      have hm_eq : A m * criticalPoint (A m) = -1 := by
        simp only [criticalPoint, abs_of_neg hA]
        have hAne : A m ≠ 0 := hA.ne
        field_simp
      linarith
    have hlin : Filter.Tendsto (fun x : ℝ ↦ 1 + A j * x)
        (𝓝 (criticalPoint (A m))) (𝓝 (1 + A j * criticalPoint (A m))) :=
      tendsto_const_nhds.add (tendsto_const_nhds.mul tendsto_id)
    exact hlin.rpow_const (Or.inl hpos.ne')
  have hprod_lim :
      Filter.Tendsto
        (fun x : ℝ ↦ a₀ * (criticalPoint (A m)) ^ (criticalExponent (n m)) *
          ∏ j ∈ Finset.range N with j ≠ m, (1 + A j * x) ^ (n j))
        (𝓝[<] criticalPoint (A m)) (𝓝 (repairedCriticalAmplitude N m a₀ A n)) := by
    rw [repairedCriticalAmplitude]
    exact ((tendsto_finset_prod_nhds _ _ _ _ hfactor_lim).const_mul _).mono_left
      nhdsWithin_le_nhds
  refine hprod_lim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  exact (critical_factorization hm hA hn hx).symm

/-- Nonvanishing of `repairedCriticalAmplitude` when `a₀ ≠ 0`, `A m < 0`, and `A m < A j`
for all `j ≠ m` in `Finset.range N`. -/
theorem repairedCriticalAmplitude_ne_zero {N m : ℕ} {a₀ : ℝ} {A n : ℕ → ℝ} (ha₀ : a₀ ≠ 0)
    (hA : A m < 0) (hmin : ∀ j ∈ Finset.range N, j ≠ m → A m < A j) :
    repairedCriticalAmplitude N m a₀ A n ≠ 0 := by
  have hxc_pos : 0 < criticalPoint (A m) := inv_pos.mpr (abs_pos.mpr hA.ne)
  have hpow_ne : (criticalPoint (A m)) ^ (criticalExponent (n m)) ≠ 0 :=
    (Real.rpow_pos_of_pos hxc_pos _).ne'
  have hprod_ne :
      (∏ j ∈ Finset.range N with j ≠ m, (1 + A j * criticalPoint (A m)) ^ (n j)) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun j hj ↦ ?_
    rw [Finset.mem_filter] at hj
    have hpos : 0 < 1 + A j * criticalPoint (A m) := by
      have hmul : A m * criticalPoint (A m) < A j * criticalPoint (A m) :=
        mul_lt_mul_of_pos_right (hmin j hj.1 hj.2) hxc_pos
      have hm_eq : A m * criticalPoint (A m) = -1 := by
        simp only [criticalPoint, abs_of_neg hA]
        have hAne : A m ≠ 0 := hA.ne
        field_simp
      linarith
    exact (Real.rpow_pos_of_pos hpos _).ne'
  exact mul_ne_zero (mul_ne_zero ha₀ hpow_ne) hprod_ne

/-- Unscaled critical amplitude expression written in the source paper without `x_c ^ α`. -/
noncomputable def unscaledCriticalAmplitudePaper (N m : ℕ) (a₀ : ℝ) (A n : ℕ → ℝ) : ℝ :=
  a₀ * ∏ j ∈ Finset.range N with j ≠ m, (1 + A j * criticalPoint (A m)) ^ (n j)

/-- Explicit `k = 2` (`N = 1`) counterexample demonstrating that all critical-point hypotheses
hold with `x_c = 1 / 2` and `α = 1`, where the true critical limit is `1 / 2` while the
unscaled formula evaluates to `1`. -/
theorem erratum_A7_counterexample :
    let A : ℕ → ℝ := fun _j ↦ -2
    let n : ℕ → ℝ := fun _j ↦ -1
    0 < (1 : ℕ) ∧ A 0 < 0 ∧ n 0 < 0 ∧
      (∀ j ∈ Finset.range 1, j ≠ 0 → A 0 < A j) ∧
      repairedCriticalAmplitude 1 0 1 A n = 1 / 2 ∧
      unscaledCriticalAmplitudePaper 1 0 1 A n = 1 ∧
      repairedCriticalAmplitude 1 0 1 A n ≠ unscaledCriticalAmplitudePaper 1 0 1 A n := by
  intro A n
  have hfilt : (Finset.range 1).filter (· ≠ 0) = ∅ := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_range, Nat.lt_one_iff, Finset.notMem_empty, iff_false]
    tauto
  refine ⟨Nat.one_pos, by norm_num [A], by norm_num [n], fun j hj hne ↦ ?_, ?_, ?_, ?_⟩
  · simp only [Finset.mem_range, Nat.lt_one_iff] at hj
    exact absurd hj hne
  · simp [repairedCriticalAmplitude, criticalPoint, criticalExponent, hfilt, A, n]
  · simp [unscaledCriticalAmplitudePaper, hfilt, A, n]
  · simp [repairedCriticalAmplitude, unscaledCriticalAmplitudePaper, criticalPoint,
      criticalExponent, hfilt, A, n]

/-- Critical limit on the `k = 2` counterexample converging to `1 / 2` rather than `1`. -/
theorem erratum_A7_counterexample_tendsto :
    let A : ℕ → ℝ := fun _j ↦ -2
    let n : ℕ → ℝ := fun _j ↦ -1
    Filter.Tendsto
        (fun x ↦ (criticalPoint (A 0) - x) ^ (criticalExponent (n 0)) *
          factorApproximant 1 1 A n x)
        (𝓝[<] criticalPoint (A 0)) (𝓝 (1 / 2)) := by
  intro A n
  have ht := tendsto_critical_amplitude (N := 1) (m := 0) (a₀ := 1) (A := A) (n := n)
    Nat.one_pos (by norm_num [A]) (by norm_num [n]) (fun j hj hne ↦ by
      simp only [Finset.mem_range, Nat.lt_one_iff] at hj
      exact absurd hj hne)
  have hval : repairedCriticalAmplitude 1 0 1 A n = 1 / 2 := by
    have hfilt : (Finset.range 1).filter (· ≠ 0) = ∅ := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_range, Nat.lt_one_iff, Finset.notMem_empty,
        iff_false]
      tauto
    simp [repairedCriticalAmplitude, criticalPoint, criticalExponent, hfilt, A, n]
  rwa [hval] at ht

/-- Exact algebraic identity under the large-variable inversion `z = x⁻¹` for `z > x_c⁻¹`. -/
theorem large_variable_critical_identity {N m : ℕ} {a₀ z : ℝ} {A n : ℕ → ℝ} (hm : m < N)
    (hA : A m < 0) (hn : n m < 0) (hz : (criticalPoint (A m))⁻¹ < z) :
    (z - (criticalPoint (A m))⁻¹) ^ (criticalExponent (n m)) *
        z ^ (-(criticalExponent (n m))) * factorApproximant N a₀ A n z⁻¹ =
      a₀ * ∏ j ∈ Finset.range N with j ≠ m, (1 + A j * z⁻¹) ^ (n j) := by
  have hxc_pos : 0 < criticalPoint (A m) := inv_pos.mpr (abs_pos.mpr hA.ne)
  have hxc_inv_pos : 0 < (criticalPoint (A m))⁻¹ := inv_pos.mpr hxc_pos
  have hz_pos : 0 < z := lt_trans hxc_inv_pos hz
  have hz_inv_lt : z⁻¹ < criticalPoint (A m) := by
    rw [← inv_inv (criticalPoint (A m))]
    exact inv_strictAnti₀ hxc_inv_pos hz
  have hfac := @critical_factorization N m a₀ z⁻¹ A n hm hA hn hz_inv_lt
  have hdiff_pos : 0 < z - (criticalPoint (A m))⁻¹ := sub_pos.mpr hz
  have hdiff_eq : criticalPoint (A m) - z⁻¹ =
      (criticalPoint (A m) * z⁻¹) * (z - (criticalPoint (A m))⁻¹) := by
    have hne : z ≠ 0 := hz_pos.ne'
    field_simp
  have hpow_eq :
      (criticalPoint (A m) - z⁻¹) ^ (criticalExponent (n m)) =
        (criticalPoint (A m)) ^ (criticalExponent (n m)) *
          z ^ (-(criticalExponent (n m))) *
          (z - (criticalPoint (A m))⁻¹) ^ (criticalExponent (n m)) := by
    rw [hdiff_eq, Real.mul_rpow (mul_pos hxc_pos (inv_pos.mpr hz_pos)).le hdiff_pos.le,
      Real.mul_rpow hxc_pos.le (inv_pos.mpr hz_pos).le, Real.inv_rpow hz_pos.le,
      Real.rpow_neg hz_pos.le]
  have hxc_pow_ne : (criticalPoint (A m)) ^ (criticalExponent (n m)) ≠ 0 :=
    (Real.rpow_pos_of_pos hxc_pos _).ne'
  rw [hpow_eq] at hfac
  have hrearr :
      (criticalPoint (A m)) ^ (criticalExponent (n m)) *
        ((z - (criticalPoint (A m))⁻¹) ^ (criticalExponent (n m)) *
          z ^ (-(criticalExponent (n m))) * factorApproximant N a₀ A n z⁻¹) =
      (criticalPoint (A m)) ^ (criticalExponent (n m)) *
        (a₀ * ∏ j ∈ Finset.range N with j ≠ m, (1 + A j * z⁻¹) ^ (n j)) := by
    calc
      (criticalPoint (A m)) ^ (criticalExponent (n m)) *
          ((z - (criticalPoint (A m))⁻¹) ^ (criticalExponent (n m)) *
            z ^ (-(criticalExponent (n m))) * factorApproximant N a₀ A n z⁻¹) =
        (criticalPoint (A m)) ^ (criticalExponent (n m)) *
          z ^ (-(criticalExponent (n m))) *
          (z - (criticalPoint (A m))⁻¹) ^ (criticalExponent (n m)) *
          factorApproximant N a₀ A n z⁻¹ := by ring
      _ = a₀ * (criticalPoint (A m)) ^ (criticalExponent (n m)) *
          ∏ j ∈ Finset.range N with j ≠ m, (1 + A j * z⁻¹) ^ (n j) := hfac
      _ = (criticalPoint (A m)) ^ (criticalExponent (n m)) *
          (a₀ * ∏ j ∈ Finset.range N with j ≠ m, (1 + A j * z⁻¹) ^ (n j)) := by ring
  exact mul_left_cancel₀ hxc_pow_ne hrearr

/-- Large-variable asymptotic limit as `z → ∞` under the inversion `z = x⁻¹`. -/
theorem tendsto_large_variable_atTop {N m : ℕ} {a₀ : ℝ} {A n : ℕ → ℝ} (hm : m < N)
    (hA : A m < 0) (hn : n m < 0) :
    Filter.Tendsto
        (fun z : ℝ ↦ (z - (criticalPoint (A m))⁻¹) ^ (criticalExponent (n m)) *
          z ^ (-(criticalExponent (n m))) * factorApproximant N a₀ A n z⁻¹)
        Filter.atTop (𝓝 a₀) := by
  have hfactor_lim :
      ∀ j ∈ (Finset.range N).filter (· ≠ m),
        Filter.Tendsto (fun z : ℝ ↦ (1 + A j * z⁻¹) ^ (n j))
          Filter.atTop (𝓝 (1 : ℝ)) := by
    intro j _
    have hlin : Filter.Tendsto (fun z : ℝ ↦ 1 + A j * z⁻¹) Filter.atTop (𝓝 (1 + A j * 0)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.mul tendsto_inv_atTop_zero)
    rw [mul_zero, add_zero] at hlin
    simpa using hlin.rpow_const (Or.inl one_ne_zero)
  have hprod_lim :
      Filter.Tendsto
        (fun z : ℝ ↦ a₀ * ∏ j ∈ Finset.range N with j ≠ m, (1 + A j * z⁻¹) ^ (n j))
        Filter.atTop (𝓝 a₀) := by
    simpa using (tendsto_finset_prod_nhds _ _ _ _ hfactor_lim).const_mul a₀
  refine hprod_lim.congr' ?_
  filter_upwards [eventually_gt_atTop (criticalPoint (A m))⁻¹] with z hz
  exact (large_variable_critical_identity hm hA hn hz).symm

/-- Inverted-variable critical-point limit as `z → (x_c⁻¹)^+`. -/
theorem tendsto_large_variable_critical {N m : ℕ} {a₀ : ℝ} {A n : ℕ → ℝ} (hm : m < N)
    (hA : A m < 0) (hn : n m < 0) (hmin : ∀ j ∈ Finset.range N, j ≠ m → A m < A j) :
    Filter.Tendsto
        (fun z : ℝ ↦ (z - (criticalPoint (A m))⁻¹) ^ (criticalExponent (n m)) *
          factorApproximant N a₀ A n z⁻¹)
        (𝓝[>] (criticalPoint (A m))⁻¹)
        (𝓝 (a₀ * (criticalPoint (A m)) ^ (-(criticalExponent (n m))) *
          ∏ j ∈ Finset.range N with j ≠ m, (1 + A j * criticalPoint (A m)) ^ (n j))) := by
  have hxc_pos : 0 < criticalPoint (A m) := inv_pos.mpr (abs_pos.mpr hA.ne)
  have hxc_inv_pos : 0 < (criticalPoint (A m))⁻¹ := inv_pos.mpr hxc_pos
  have hz_pow :
      Filter.Tendsto (fun z : ℝ ↦ z ^ (criticalExponent (n m)))
        (𝓝 (criticalPoint (A m))⁻¹)
        (𝓝 ((criticalPoint (A m)) ^ (-(criticalExponent (n m))))) := by
    have hpow := tendsto_id.rpow_const (p := criticalExponent (n m)) (Or.inl hxc_inv_pos.ne')
    rw [Real.inv_rpow hxc_pos.le, ← Real.rpow_neg hxc_pos.le] at hpow
    exact hpow
  have hfactor_lim :
      ∀ j ∈ (Finset.range N).filter (· ≠ m),
        Filter.Tendsto (fun z : ℝ ↦ (1 + A j * z⁻¹) ^ (n j))
          (𝓝 (criticalPoint (A m))⁻¹)
          (𝓝 ((1 + A j * criticalPoint (A m)) ^ (n j))) := by
    intro j hj
    rw [Finset.mem_filter] at hj
    have hpos : 0 < 1 + A j * criticalPoint (A m) := by
      have hmul : A m * criticalPoint (A m) < A j * criticalPoint (A m) :=
        mul_lt_mul_of_pos_right (hmin j hj.1 hj.2) hxc_pos
      have hm_eq : A m * criticalPoint (A m) = -1 := by
        simp only [criticalPoint, abs_of_neg hA]
        have hAne : A m ≠ 0 := hA.ne
        field_simp
      linarith
    have hinv : Filter.Tendsto (fun z : ℝ ↦ z⁻¹)
        (𝓝 (criticalPoint (A m))⁻¹) (𝓝 (criticalPoint (A m))) := by
      simpa using (continuousAt_inv₀ hxc_inv_pos.ne').tendsto
    have hlin : Filter.Tendsto (fun z : ℝ ↦ 1 + A j * z⁻¹)
        (𝓝 (criticalPoint (A m))⁻¹) (𝓝 (1 + A j * criticalPoint (A m))) :=
      tendsto_const_nhds.add (tendsto_const_nhds.mul hinv)
    exact hlin.rpow_const (Or.inl hpos.ne')
  have hprod_lim :
      Filter.Tendsto
        (fun z : ℝ ↦ a₀ * z ^ (criticalExponent (n m)) *
          ∏ j ∈ Finset.range N with j ≠ m, (1 + A j * z⁻¹) ^ (n j))
        (𝓝[>] (criticalPoint (A m))⁻¹)
        (𝓝 (a₀ * (criticalPoint (A m)) ^ (-(criticalExponent (n m))) *
          ∏ j ∈ Finset.range N with j ≠ m, (1 + A j * criticalPoint (A m)) ^ (n j))) := by
    exact ((hz_pow.const_mul a₀).mul (tendsto_finset_prod_nhds _ _ _ _ hfactor_lim)).mono_left
      nhdsWithin_le_nhds
  refine hprod_lim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z hz
  have hz_pos : 0 < z := lt_trans hxc_inv_pos hz
  have hid := @large_variable_critical_identity N m a₀ z A n hm hA hn hz
  have hcancel : z ^ (criticalExponent (n m)) * z ^ (-(criticalExponent (n m))) = 1 := by
    rw [← Real.rpow_add hz_pos, add_neg_cancel, Real.rpow_zero]
  symm
  calc
    (z - (criticalPoint (A m))⁻¹) ^ (criticalExponent (n m)) *
        factorApproximant N a₀ A n z⁻¹ =
      (z ^ (criticalExponent (n m)) * z ^ (-(criticalExponent (n m)))) *
        ((z - (criticalPoint (A m))⁻¹) ^ (criticalExponent (n m)) *
          factorApproximant N a₀ A n z⁻¹) := by rw [hcancel, one_mul]
    _ = z ^ (criticalExponent (n m)) *
        ((z - (criticalPoint (A m))⁻¹) ^ (criticalExponent (n m)) *
          z ^ (-(criticalExponent (n m))) * factorApproximant N a₀ A n z⁻¹) := by ring
    _ = z ^ (criticalExponent (n m)) *
        (a₀ * ∏ j ∈ Finset.range N with j ≠ m, (1 + A j * z⁻¹) ^ (n j)) := by rw [hid]
    _ = a₀ * z ^ (criticalExponent (n m)) *
        ∏ j ∈ Finset.range N with j ≠ m, (1 + A j * z⁻¹) ^ (n j) := by ring

/-! ### Minimal-Information Quadratic Constraint and Exponential Limit -/

private lemma hasDerivAt_const_mul_one_add_rpow {c A p x : ℝ} (hx : 0 < 1 + A * x) :
    HasDerivAt (fun y : ℝ ↦ c * (1 + A * y) ^ p)
      (c * p * A * (1 + A * x) ^ (p - 1)) x := by
  have hlin : HasDerivAt (fun y : ℝ ↦ 1 + A * y) A x := by
    simpa using (hasDerivAt_id x).const_mul A |>.const_add 1
  have hrpow : HasDerivAt (fun y : ℝ ↦ (1 + A * y) ^ p) (A * p * (1 + A * x) ^ (p - 1)) x :=
    hlin.rpow_const (Or.inl hx.ne')
  convert hrpow.const_mul c using 1
  ring

/-- Zeroth derivative of `x ↦ a₀ * (1 + A * x) ^ n` at `x = 0`. -/
theorem iteratedDeriv_zero_singleFactor (a₀ A n : ℝ) :
    iteratedDeriv 0 (fun x : ℝ ↦ a₀ * (1 + A * x) ^ n) 0 = a₀ := by
  simp

/-- First derivative of `x ↦ a₀ * (1 + A * x) ^ n` at `x = 0`. -/
theorem iteratedDeriv_one_singleFactor (a₀ A n : ℝ) :
    iteratedDeriv 1 (fun x : ℝ ↦ a₀ * (1 + A * x) ^ n) 0 = a₀ * n * A := by
  have h0 : (0 : ℝ) < 1 + A * 0 := by norm_num
  have hd : HasDerivAt (fun x : ℝ ↦ a₀ * (1 + A * x) ^ n)
      (a₀ * n * A * (1 + A * 0) ^ (n - 1)) 0 :=
    hasDerivAt_const_mul_one_add_rpow h0
  rw [iteratedDeriv_one, hd.deriv]
  simp

/-- Second derivative of `x ↦ a₀ * (1 + A * x) ^ n` at `x = 0`. -/
theorem iteratedDeriv_two_singleFactor (a₀ A n : ℝ) :
    iteratedDeriv 2 (fun x : ℝ ↦ a₀ * (1 + A * x) ^ n) 0 = a₀ * n * (n - 1) * A ^ 2 := by
  let U : Set ℝ := {x : ℝ | 0 < 1 + A * x}
  have hU_open : IsOpen U :=
    isOpen_lt continuous_const (continuous_const.add (continuous_const.mul continuous_id))
  have h0U : (0 : ℝ) ∈ U := by norm_num [U]
  have heq : deriv (fun x : ℝ ↦ a₀ * (1 + A * x) ^ n) =ᶠ[𝓝 0]
      fun x : ℝ ↦ (a₀ * n * A) * (1 + A * x) ^ (n - 1) := by
    filter_upwards [hU_open.mem_nhds h0U] with x hx
    exact (hasDerivAt_const_mul_one_add_rpow hx).deriv
  rw [iteratedDeriv_succ, iteratedDeriv_one, heq.deriv_eq]
  have hd2 : HasDerivAt (fun x : ℝ ↦ (a₀ * n * A) * (1 + A * x) ^ (n - 1))
      ((a₀ * n * A) * (n - 1) * A * (1 + A * 0) ^ (n - 1 - 1)) 0 :=
    hasDerivAt_const_mul_one_add_rpow h0U
  rw [hd2.deriv]
  simp only [mul_zero, add_zero, Real.one_rpow, mul_one]
  ring

/-- Quadratic consistency identity linking `a₀, a₁, a₂` and `A` when matching
`f*(x) = a₀ * (1 + A * x) ^ n` up to second order at `x = 0`. -/
theorem quadratic_training_consistency {a₀ a₁ a₂ A n : ℝ} (ha₀ : a₀ ≠ 0)
    (h₁ : a₀ * n * A = a₁) (h₂ : (a₀ * n * (n - 1) * A ^ 2) / 2 = a₂) :
    a₂ = a₁ ^ 2 / (2 * a₀) - (a₁ / 2) * A := by
  rw [← h₁, ← h₂]
  field_simp

/-- When `a₀ ≠ 0`, `a₁ ≠ 0`, and `a₂ = 0`, matching `a₀, a₁, a₂` forces `A = a₁ / a₀ ≠ 0` and
`n = 1`, showing that `A` cannot tend to `0` at `a₂ = 0`. -/
theorem erratum_A8_a2_zero_limit {a₀ a₁ A n : ℝ} (ha₀ : a₀ ≠ 0) (ha₁ : a₁ ≠ 0)
    (h₁ : a₀ * n * A = a₁) (h₂ : (a₀ * n * (n - 1) * A ^ 2) / 2 = 0) :
    A = a₁ / a₀ ∧ A ≠ 0 ∧ n = 1 := by
  have hquad := quadratic_training_consistency ha₀ h₁ h₂
  have hA : A = a₁ / a₀ := by
    have hmul : (a₁ / 2) * A = a₁ ^ 2 / (2 * a₀) := sub_eq_zero.mp (by linarith [hquad])
    have ha12 : a₁ / 2 ≠ 0 := div_ne_zero ha₁ two_ne_zero
    calc
      A = (a₁ / 2)⁻¹ * ((a₁ / 2) * A) := by field_simp
      _ = (a₁ / 2)⁻¹ * (a₁ ^ 2 / (2 * a₀)) := by rw [hmul]
      _ = a₁ / a₀ := by field_simp
  have hAne : A ≠ 0 := by
    rw [hA]
    exact div_ne_zero ha₁ ha₀
  have hn : n = 1 := by
    have hn_mul : a₀ * A * n = a₀ * A * 1 := by
      calc
        a₀ * A * n = a₀ * n * A := by ring
        _ = a₁ := h₁
        _ = a₀ * (a₁ / a₀) * 1 := by field_simp
        _ = a₀ * A * 1 := by rw [hA]
    exact mul_left_cancel₀ (mul_ne_zero ha₀ hAne) hn_mul
  exact ⟨hA, hAne, hn⟩

/-- With fixed nonzero `a₀` and `a₁`, sending `a₂ → 0` drives `A = a₁ / a₀ - 2 * a₂ / a₁` to
`a₁ / a₀ ≠ 0`. -/
theorem erratum_A8_tendsto_a2_zero {a₀ a₁ : ℝ} (ha₀ : a₀ ≠ 0) (ha₁ : a₁ ≠ 0) :
    Filter.Tendsto (fun a₂ : ℝ ↦ a₁ / a₀ - 2 * a₂ / a₁) (𝓝 0) (𝓝 (a₁ / a₀)) ∧
      a₁ / a₀ ≠ 0 := by
  refine ⟨?_, div_ne_zero ha₁ ha₀⟩
  have ht : Filter.Tendsto (fun a₂ : ℝ ↦ a₁ / a₀ - 2 * a₂ / a₁)
      (𝓝 0) (𝓝 (a₁ / a₀ - 2 * 0 / a₁)) :=
    tendsto_const_nhds.sub ((tendsto_const_nhds.mul tendsto_id).div_const a₁)
  simpa using ht

/-- Repaired limit: `A = a₁ / a₀ - 2 * a₂ / a₁` tends to `0` as `a₂ → a₁ ^ 2 / (2 * a₀)`. -/
theorem repaired_A8_limit {a₀ a₁ : ℝ} (ha₀ : a₀ ≠ 0) (ha₁ : a₁ ≠ 0) :
    Filter.Tendsto (fun a₂ : ℝ ↦ a₁ / a₀ - 2 * a₂ / a₁)
      (𝓝 (a₁ ^ 2 / (2 * a₀))) (𝓝 0) := by
  have ht : Filter.Tendsto (fun a₂ : ℝ ↦ a₁ / a₀ - 2 * a₂ / a₁)
      (𝓝 (a₁ ^ 2 / (2 * a₀))) (𝓝 (a₁ / a₀ - 2 * (a₁ ^ 2 / (2 * a₀)) / a₁)) :=
    tendsto_const_nhds.sub ((tendsto_const_nhds.mul tendsto_id).div_const a₁)
  have hdiv : 2 * (a₁ ^ 2 / (2 * a₀)) / a₁ = a₁ / a₀ := by
    rw [div_eq_iff ha₁]
    field_simp [ha₀]
  have hlim : a₁ / a₀ - 2 * (a₁ ^ 2 / (2 * a₀)) / a₁ = 0 := by
    rw [hdiv, sub_self]
  rwa [hlim] at ht

/-- Exponential limit `lim_{A → 0} a₀ * (1 + A * x) ^ (a₁ / (a₀ * A)) = a₀ * exp((a₁ / a₀) * x)`
proved via the derivative of `u ↦ log(1 + u * x)` at `u = 0`. -/
theorem tendsto_exponential_limit {a₀ a₁ : ℝ} (ha₀ : a₀ ≠ 0) (x : ℝ) :
    Filter.Tendsto (fun A : ℝ ↦ a₀ * (1 + A * x) ^ (a₁ / (a₀ * A)))
      (𝓝[≠] 0) (𝓝 (a₀ * Real.exp ((a₁ / a₀) * x))) := by
  have hlog_deriv : HasDerivAt (fun u : ℝ ↦ Real.log (1 + u * x)) x 0 := by
    have hlin : HasDerivAt (fun u : ℝ ↦ 1 + u * x) x 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).mul_const x |>.const_add 1
    have hcomp : HasDerivAt (fun u : ℝ ↦ Real.log (1 + u * x))
        ((1 + (0 : ℝ) * x)⁻¹ * x) 0 :=
      (Real.hasDerivAt_log (by norm_num)).comp (0 : ℝ) hlin
    simpa using hcomp
  have hslope : Filter.Tendsto (fun A : ℝ ↦ Real.log (1 + A * x) / A) (𝓝[≠] 0) (𝓝 x) := by
    have hs := hlog_deriv.tendsto_slope_zero
    simpa [slope_def_field, div_eq_inv_mul] using hs
  have hexp :
      Filter.Tendsto (fun A : ℝ ↦ Real.exp ((a₁ / a₀) * (Real.log (1 + A * x) / A)))
        (𝓝[≠] 0) (𝓝 (Real.exp ((a₁ / a₀) * x))) :=
    Real.continuous_exp.continuousAt.tendsto.comp (hslope.const_mul (a₁ / a₀))
  have hU_open : IsOpen {A : ℝ | 0 < 1 + A * x} :=
    isOpen_lt continuous_const (continuous_const.add (continuous_id.mul continuous_const))
  have h0U : (0 : ℝ) ∈ {A : ℝ | 0 < 1 + A * x} := by norm_num
  have hrpow :
      Filter.Tendsto (fun A : ℝ ↦ (1 + A * x) ^ (a₁ / (a₀ * A)))
        (𝓝[≠] 0) (𝓝 (Real.exp ((a₁ / a₀) * x))) := by
    refine hexp.congr' ?_
    filter_upwards [nhdsWithin_le_nhds (hU_open.mem_nhds h0U), self_mem_nhdsWithin]
      with A hpos hAne
    rw [Real.rpow_def_of_pos hpos]
    congr 1
    have hAne' : A ≠ 0 := hAne
    field_simp
  exact hrpow.const_mul a₀

/-- Exponential limit formulated directly on the single-factor approximant `factorApproximant 1`
with `A 0 = A` and `n 0 = a₁ / (a₀ * A)`. -/
theorem tendsto_factorApproximant_exponential_limit {a₀ a₁ : ℝ} (ha₀ : a₀ ≠ 0) (x : ℝ) :
    Filter.Tendsto
        (fun A : ℝ ↦ factorApproximant 1 a₀ (fun _j ↦ A) (fun _j ↦ a₁ / (a₀ * A)) x)
        (𝓝[≠] 0) (𝓝 (a₀ * Real.exp ((a₁ / a₀) * x))) := by
  simpa using tendsto_exponential_limit ha₀ x

/-- End-to-end minimal-information quadratic-to-exponential bridge: for fixed nonzero `a₀` and
`a₁`, setting `A(a₂) = a₁ / a₀ - 2 * a₂ / a₁` and `n(a₂) = a₁ / (a₀ * A(a₂))` matches
`a₀ + a₁ x + a₂ x ^ 2` at `x = 0` for every `a₂ ≠ a₁ ^ 2 / (2 * a₀)` and converges to
`a₀ * exp ((a₁ / a₀) * x)` as `a₂ → a₁ ^ 2 / (2 * a₀)`. -/
theorem tendsto_factorApproximant_of_a2 {a₀ a₁ : ℝ} (ha₀ : a₀ ≠ 0) (ha₁ : a₁ ≠ 0) (x : ℝ) :
    let Afn : ℝ → ℝ := fun a₂ ↦ a₁ / a₀ - 2 * a₂ / a₁
    let nfn : ℝ → ℝ := fun a₂ ↦ a₁ / (a₀ * Afn a₂)
    (∀ a₂ : ℝ, a₂ ≠ a₁ ^ 2 / (2 * a₀) →
      iteratedDeriv 0 (fun u ↦ a₀ * (1 + Afn a₂ * u) ^ nfn a₂) 0 = a₀ ∧
      iteratedDeriv 1 (fun u ↦ a₀ * (1 + Afn a₂ * u) ^ nfn a₂) 0 = a₁ ∧
      iteratedDeriv 2 (fun u ↦ a₀ * (1 + Afn a₂ * u) ^ nfn a₂) 0 / 2 = a₂) ∧
    Filter.Tendsto (fun a₂ : ℝ ↦ a₀ * (1 + Afn a₂ * x) ^ nfn a₂)
      (𝓝[≠] (a₁ ^ 2 / (2 * a₀))) (𝓝 (a₀ * Real.exp ((a₁ / a₀) * x))) := by
  intro Afn nfn
  have hAne : ∀ a₂ : ℝ, a₂ ≠ a₁ ^ 2 / (2 * a₀) → Afn a₂ ≠ 0 := by
    intro a₂ ha₂ hzero
    apply ha₂
    dsimp [Afn] at hzero
    rw [sub_eq_zero] at hzero
    field_simp [ha₀, ha₁] at hzero ⊢
    linarith
  refine ⟨fun a₂ ha₂ ↦ ?_, ?_⟩
  · have hA0 : Afn a₂ ≠ 0 := hAne a₂ ha₂
    refine ⟨iteratedDeriv_zero_singleFactor a₀ (Afn a₂) (nfn a₂), ?_, ?_⟩
    · rw [iteratedDeriv_one_singleFactor]
      dsimp [nfn]
      field_simp [ha₀, hA0]
    · rw [iteratedDeriv_two_singleFactor]
      dsimp [nfn, Afn]
      have hnz : a₁ ^ 2 - a₀ * a₂ * 2 ≠ 0 := fun h ↦ ha₂ (by field_simp [ha₀]; linarith)
      field_simp [ha₀, ha₁, hA0]
      linear_combination a₁ ^ 2 * mul_inv_cancel₀ hnz
  · have hA_lim :
        Filter.Tendsto Afn (𝓝[≠] (a₁ ^ 2 / (2 * a₀))) (𝓝[≠] 0) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        ((repaired_A8_limit ha₀ ha₁).mono_left nhdsWithin_le_nhds) ?_
      filter_upwards [self_mem_nhdsWithin] with a₂ ha₂
      exact hAne a₂ ha₂
    exact (tendsto_exponential_limit ha₀ x).comp hA_lim

end Papers.arxiv_2503_23386
