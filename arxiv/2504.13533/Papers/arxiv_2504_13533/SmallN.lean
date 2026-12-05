module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eric A. Carlen, Gustavo Posta, and Imre Péter
   Tóth, "Spectral Gap for the Stochastic Exchange Model", arXiv:2504.13533 (v2),
   https://arxiv.org/abs/2504.13533, DOI: https://doi.org/10.1016/j.spa.2025.104769. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import Papers.arxiv_2504_13533.ReducedForm
public import Papers.arxiv_2504_13533.ScalingGap
public import Papers.arxiv_2504_13533.Simplex

import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Papers.arxiv_2504_13533.Induction
import Papers.arxiv_2504_13533.SpectrumP0

/-!
# Spectral gap bounds for small `N`: `γ = 0`, `γ = 1`, and polynomial lower bounds

This module formalizes Section 4 of the paper together with Lemma `\label{CONJMAIN1}` from
Section 2 under standard Lean axioms. It first provides general infinite-product convergence and
monotonicity helpers for `∏' i, (1 - a i)` and a general inductive product principle for
`spectralGap`, then proves the sharp uniform lower bound for `γ = 0` (Theorem
`\label{GAMZERGAP}`), Sasada's uniform lower bound for `γ = 1` (Theorem `\label{GAMONEGAP}`), the
weight comparison between `G_{γ,N}` and `G_{1,N}`, and the polynomial lower bound
`Δ_{γ,N} ≥ C N ^ (γ - 1)` for all `γ ∈ [0, 1]` and `N ≥ 3` (Lemma `\label{CONJMAIN1}`), implying
strict positivity `Δ_{γ,N} > 0` for all `γ ∈ [0, 1]` and `N ≥ 2`.

## Main declarations

* `Papers.«arxiv-2504.13533».tprod_one_sub_pos`: strict positivity of `∏' i, (1 - a i)` when
  `∀ i, a i < 1` and `Summable a`.
* `Papers.«arxiv-2504.13533».tprod_one_sub_le_finset_prod`: monotonicity bound
  `∏' i, (1 - a i) ≤ ∏ i ∈ s, (1 - a i)` when `0 ≤ a i < 1` and `Summable a`.
* `Papers.«arxiv-2504.13533».spectralGap_ge_mul_prod_Ioc`: iterated inductive lower bound on
  `Δ_{γ,N}` starting from any `N₀ ≥ 2`.
* `Papers.«arxiv-2504.13533».reducedGap_zero_ge` and
  `Papers.«arxiv-2504.13533».spectralGap_zero_ge`: Theorem `\label{GAMZERGAP}`
  (`Γ_{0,N} ≥ 1 - 1 / N - 2 / N ^ 2 > 0` and `Δ_{0,N} ≥ (2 / 3) * (N + 1) / (N - 1) ≥ 2 / 3`).
* `Papers.«arxiv-2504.13533».reducedGap_one_ge` and
  `Papers.«arxiv-2504.13533».spectralGap_one_ge`: Theorem `\label{GAMONEGAP}`
  (`Γ_{1,N} ≥ 1 - 1 / (N - 1) - 2 / (N * (N - 1)) > 0` and
  `Δ_{1,N} ≥ 4 * ∏' j, (1 - 3 / (j + 2) ^ 2) > 0`).
* `Papers.«arxiv-2504.13533».reducedGap_poly_lower_bound`: intermediate lower bound
  `Γ_{γ,N} ≥ (N / (N - 1)) ^ (γ - 2) * (1 - 3 / (N - 1) ^ 2)`.
* `Papers.«arxiv-2504.13533».spectralGap_poly_lower_bound`: Lemma `\label{CONJMAIN1}`
  (`∃ C > 0, ∀ N ≥ 3, C * N ^ (γ - 1) ≤ Δ_{γ,N}`).
* `Papers.«arxiv-2504.13533».spectralGap_pos`: strict positivity `0 < Δ_{γ,N}` for all
  `γ ∈ [0, 1]` and `N ≥ 2`.

## Source correspondence

From `arXiv:2504.13533v2` (`SESGv2.tex`, Sections 2 and 4):
* Theorem `\label{GAMZERGAP}` (`\label{GAMZERGAP0}`) -> `reducedGap_zero_bound_pos`,
  `reducedGap_zero_ge`, `reducedGap_zero_pos`, `spectralGap_zero_ge`,
  `spectralGap_zero_ge_two_thirds`.
* Theorem `\label{GAMONEGAP}` -> `reducedGap_one_bound_pos`, `reducedGap_one_ge`,
  `reducedGap_one_pos`, `spectralGap_one_const_pos`, `spectralGap_one_ge`.
* Comparison between `G_{γ,N}` and `G_{1,N}` (Section 4) -> `sliceWeight_ge_ratio_mul_one`,
  `reducedForm_ge_ratio_mul_reducedForm_one`, `reducedGap_ge_ratio_mul_reducedGap_one`.
* Lemma `\label{CONJMAIN1}` (`\label{SMNJK!2}`) -> `reducedGap_poly_lower_bound`,
  `reducedGap_pos`, `spectralGap_poly_lower_bound_explicit`, `spectralGap_poly_lower_bound`,
  `spectralGap_pos`, `spectralGap_pos_of_energy`.

## Formalization notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal InnerProductSpace

namespace Papers.arxiv_2504_13533

/-! ### Infinite product helpers and iterated inductive bound -/

section InfiniteProducts

private theorem summable_log_one_sub {ι : Type*} {a : ι → ℝ} (hsum : Summable a) :
    Summable (fun i ↦ Real.log (1 - a i)) := by
  simpa only [← sub_eq_add_neg] using Real.summable_log_one_add_of_summable hsum.neg

private theorem tprod_one_sub_eq_exp_tsum_log {ι : Type*} {a : ι → ℝ} (ha1 : ∀ i, a i < 1)
    (hsum : Summable a) :
    ∏' i, (1 - a i) = Real.exp (∑' i, Real.log (1 - a i)) :=
  (Real.rexp_tsum_eq_tprod (fun i ↦ by linarith [ha1 i]) (summable_log_one_sub hsum)).symm

/-- Strict positivity of an infinite product `∏' i, (1 - a i)` when `a i < 1` for all `i` and
`Summable a`. -/
theorem tprod_one_sub_pos {ι : Type*} {a : ι → ℝ} (ha1 : ∀ i, a i < 1) (hsum : Summable a) :
    0 < ∏' i, (1 - a i) := by
  rw [tprod_one_sub_eq_exp_tsum_log ha1 hsum]
  exact Real.exp_pos _

/-- Monotonicity of partial products: when `0 ≤ a i < 1` for all `i` and `Summable a`, the
infinite product `∏' i, (1 - a i)` is bounded above by every finite subproduct
`∏ i ∈ s, (1 - a i)`. -/
theorem tprod_one_sub_le_finset_prod {ι : Type*} {a : ι → ℝ} (ha0 : ∀ i, 0 ≤ a i)
    (ha1 : ∀ i, a i < 1) (hsum : Summable a) (s : Finset ι) :
    ∏' i, (1 - a i) ≤ ∏ i ∈ s, (1 - a i) := by
  have hlog : Summable (fun i ↦ Real.log (1 - a i)) := summable_log_one_sub hsum
  have hneg_nonneg : ∀ i, 0 ≤ -Real.log (1 - a i) := fun i ↦
    neg_nonneg.mpr (Real.log_nonpos (by linarith [ha1 i]) (by linarith [ha0 i]))
  have hsum_le : ∑ i ∈ s, (-Real.log (1 - a i)) ≤ ∑' i, (-Real.log (1 - a i)) :=
    hlog.neg.sum_le_tsum s (fun i _ ↦ hneg_nonneg i)
  rw [Finset.sum_neg_distrib, tsum_neg] at hsum_le
  have htsum_le : ∑' i, Real.log (1 - a i) ≤ ∑ i ∈ s, Real.log (1 - a i) := by linarith
  rw [tprod_one_sub_eq_exp_tsum_log ha1 hsum]
  calc Real.exp (∑' i, Real.log (1 - a i))
      ≤ Real.exp (∑ i ∈ s, Real.log (1 - a i)) := Real.exp_le_exp.mpr htsum_le
    _ = ∏ i ∈ s, Real.exp (Real.log (1 - a i)) := Real.exp_sum s (fun i ↦ Real.log (1 - a i))
    _ = ∏ i ∈ s, (1 - a i) :=
        Finset.prod_congr rfl fun i _ ↦ Real.exp_log (by linarith [ha1 i])

private theorem Ioc_succ_eq_insert {a k : ℕ} (hk : a ≤ k) :
    Finset.Ioc a (k + 1) = insert (k + 1) (Finset.Ioc a k) := by
  ext j; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega

/-- Iterated inductive lower bound on `spectralGap` from `\label{red1}`: if
`0 ≤ b j ≤ (j / (j - 1)) * Γ_{γ,j}` for every `N₀ < j ≤ N`, then
`Δ_{γ,N₀} * ∏ j ∈ Finset.Ioc N₀ N, b j ≤ Δ_{γ,N}`. -/
theorem spectralGap_ge_mul_prod_Ioc {γ : ℝ} (hγ : γ ∈ Set.Icc (0 : ℝ) 1)
    {N₀ N : ℕ} (hN₀ : 2 ≤ N₀) (hN₀N : N₀ ≤ N) {b : ℕ → ℝ}
    (hb_nonneg : ∀ j, N₀ < j → j ≤ N → 0 ≤ b j)
    (hb_le : ∀ j (hj : N₀ < j), j ≤ N →
      b j ≤ ((j : ℝ) / ((j : ℝ) - 1)) * reducedGap γ j (by omega) hγ.1) :
    spectralGap γ N₀ 1 hN₀ hγ.1 one_pos * ∏ j ∈ Finset.Ioc N₀ N, b j ≤
      spectralGap γ N 1 (by omega) hγ.1 one_pos := by
  induction N, hN₀N using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    have hnotmem : k + 1 ∉ Finset.Ioc N₀ k := by simp
    have hih := ih (fun j hj1 hj2 ↦ hb_nonneg j hj1 (by omega))
      (fun j hj1 hj2 ↦ hb_le j hj1 (by omega))
    have hb_step_nonneg : 0 ≤ b (k + 1) := hb_nonneg (k + 1) (by omega) le_rfl
    have hb_step_le := hb_le (k + 1) (by omega) le_rfl
    have hgap_nonneg := spectralGap_nonneg γ k 1 (by omega) hγ.1 one_pos
    have hind := spectralGap_inductive_step (γ := γ) (N := k + 1) (by omega) hγ
    simp only [Nat.add_sub_cancel] at hind
    rw [Ioc_succ_eq_insert hk, Finset.prod_insert hnotmem]
    calc spectralGap γ N₀ 1 hN₀ hγ.1 one_pos * (b (k + 1) * ∏ j ∈ Finset.Ioc N₀ k, b j)
        = (spectralGap γ N₀ 1 hN₀ hγ.1 one_pos * ∏ j ∈ Finset.Ioc N₀ k, b j) * b (k + 1) := by
            ring
      _ ≤ spectralGap γ k 1 (by omega) hγ.1 one_pos * b (k + 1) :=
            mul_le_mul_of_nonneg_right hih hb_step_nonneg
      _ ≤ spectralGap γ k 1 (by omega) hγ.1 one_pos *
            ((((k + 1 : ℕ) : ℝ) / (((k + 1 : ℕ) : ℝ) - 1)) *
              reducedGap γ (k + 1) (by omega) hγ.1) :=
            mul_le_mul_of_nonneg_left hb_step_le hgap_nonneg
      _ = spectralGap γ k 1 (by omega) hγ.1 one_pos *
            (((k + 1 : ℕ) : ℝ) / (((k + 1 : ℕ) : ℝ) - 1)) *
            reducedGap γ (k + 1) (by omega) hγ.1 := by ring
      _ ≤ spectralGap γ (k + 1) 1 (by omega) hγ.1 one_pos := hind

end InfiniteProducts

/-! ### Private arithmetic and product helpers for `3 / (j - 1) ^ 2` -/

section PrivateHelpers

private theorem three_div_sq_nonneg (j : ℕ) :
    0 ≤ 3 / (((j + 3 : ℕ) : ℝ) - 1) ^ 2 := by positivity

private theorem three_div_sq_lt_one (j : ℕ) :
    3 / (((j + 3 : ℕ) : ℝ) - 1) ^ 2 < 1 := by
  have hj : (2 : ℝ) ≤ ((j + 3 : ℕ) : ℝ) - 1 := by
    push_cast; linarith [Nat.cast_nonneg (α := ℝ) j]
  have hden : (4 : ℝ) ≤ (((j + 3 : ℕ) : ℝ) - 1) ^ 2 := by nlinarith
  rw [div_lt_one (by linarith)]; linarith

private theorem summable_three_div_sq :
    Summable (fun j : ℕ ↦ 3 / (((j + 3 : ℕ) : ℝ) - 1) ^ 2) := by
  have hbase : Summable (fun n : ℕ ↦ ((n : ℝ) ^ 2)⁻¹) :=
    Real.summable_nat_pow_inv.mpr (by norm_num)
  have hmul : Summable (fun j : ℕ ↦ (3 : ℝ) * (((j + 2 : ℕ) : ℝ) ^ 2)⁻¹) :=
    ((summable_nat_add_iff 2).mpr hbase).mul_left 3
  refine hmul.congr fun j ↦ ?_
  have heq : ((j + 2 : ℕ) : ℝ) = ((j + 3 : ℕ) : ℝ) - 1 := by push_cast; ring
  rw [heq, div_eq_mul_inv]

private theorem tprod_one_sub_three_div_sq_pos :
    0 < ∏' j : ℕ, (1 - 3 / (((j + 3 : ℕ) : ℝ) - 1) ^ 2) :=
  tprod_one_sub_pos three_div_sq_lt_one summable_three_div_sq

private theorem tprod_one_sub_three_div_sq_le_prod_Ioc (N : ℕ) :
    ∏' j : ℕ, (1 - 3 / (((j + 3 : ℕ) : ℝ) - 1) ^ 2) ≤
      ∏ j ∈ Finset.Ioc 2 N, (1 - 3 / ((j : ℝ) - 1) ^ 2) := by
  have hle := tprod_one_sub_le_finset_prod three_div_sq_nonneg three_div_sq_lt_one
    summable_three_div_sq (Finset.range (N - 2))
  refine hle.trans_eq (Finset.prod_nbij' (fun j ↦ j + 3) (fun k ↦ k - 3)
    (fun j hj ↦ by rw [Finset.mem_range] at hj; rw [Finset.mem_Ioc]; omega)
    (fun k hk ↦ by rw [Finset.mem_Ioc] at hk; rw [Finset.mem_range]; omega)
    (fun j _ ↦ by omega) (fun k hk ↦ by rw [Finset.mem_Ioc] at hk; omega) (fun _ _ ↦ rfl))

private theorem one_sub_three_div_sq_pos {N : ℕ} (hN : 3 ≤ N) :
    0 < 1 - 3 / ((N : ℝ) - 1) ^ 2 := by
  have h3 : (3 : ℝ) ≤ N := Nat.cast_le.mpr hN
  have hden : (4 : ℝ) ≤ ((N : ℝ) - 1) ^ 2 := by nlinarith
  have hlt : 3 / ((N : ℝ) - 1) ^ 2 < 1 := by rw [div_lt_one (by linarith)]; linarith
  linarith

private theorem prod_telescoping_zero {N : ℕ} (hN : 3 ≤ N) :
    ∏ j ∈ Finset.Ioc 2 N, ((((j : ℝ) + 1) / ((j : ℝ) - 1)) * (((j : ℝ) / ((j : ℝ) - 2))⁻¹)) =
      (1 / 3 : ℝ) * (((N : ℝ) + 1) / ((N : ℝ) - 1)) := by
  induction N, hN using Nat.le_induction with
  | base =>
    have hIoc : Finset.Ioc 2 3 = {3} := by decide
    rw [hIoc, Finset.prod_singleton]; norm_num
  | succ k hk ih =>
    have hk3 : (3 : ℝ) ≤ k := Nat.cast_le.mpr hk
    have hk0 : (k : ℝ) ≠ 0 := by linarith
    have hk1 : (k : ℝ) - 1 ≠ 0 := by linarith
    have hkp1 : (k : ℝ) + 1 ≠ 0 := by linarith
    rw [Ioc_succ_eq_insert (by omega : 2 ≤ k), Finset.prod_insert (by simp), ih]
    push_cast; field_simp [hk0, hk1, hkp1]; ring

private theorem prod_telescoping_rpow (γ : ℝ) {N : ℕ} (hN : 2 ≤ N) :
    ∏ j ∈ Finset.Ioc 2 N, ((j : ℝ) / ((j : ℝ) - 1)) ^ (γ - 1) =
      ((N : ℝ) / 2) ^ (γ - 1) := by
  induction N, hN using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    have hk2 : (2 : ℝ) ≤ k := Nat.cast_le.mpr hk
    have hkpos : (0 : ℝ) < k := by linarith
    have hcast : ((k + 1 : ℕ) : ℝ) - 1 = (k : ℝ) := by push_cast; ring
    rw [Ioc_succ_eq_insert hk, Finset.prod_insert (by simp), ih, hcast,
      ← Real.mul_rpow (div_nonneg (by positivity) hkpos.le)
        (div_nonneg hkpos.le (by norm_num))]
    congr 1; field_simp [hkpos.ne']

end PrivateHelpers

/-! ### Theorem `\label{GAMZERGAP}`: sharp spectral gap for `γ = 0` -/

section GammaZero

/-- Strict positivity of the lower bound `1 - 1 / N - 2 / N ^ 2` for `3 ≤ N`
(Theorem `\label{GAMZERGAP}`). -/
theorem reducedGap_zero_bound_pos {N : ℕ} (hN : 3 ≤ N) :
    0 < 1 - 1 / (N : ℝ) - 2 / ((N : ℝ) ^ 2) := by
  have h3 : (3 : ℝ) ≤ N := Nat.cast_le.mpr hN
  have hNpos : (0 : ℝ) < N := by linarith
  have hfac : 1 - 1 / (N : ℝ) - 2 / ((N : ℝ) ^ 2) =
      (((N : ℝ) - 2) * ((N : ℝ) + 1)) / (N : ℝ) ^ 2 := by
    field_simp [hNpos.ne']; ring
  rw [hfac]
  exact div_pos (mul_pos (by linarith) (by linarith)) (sq_pos_of_pos hNpos)

/-- Theorem `\label{GAMZERGAP}`, first estimate (`\label{GAMZERGAP0}`): for all `3 ≤ N`,
`1 - 1 / N - 2 / N ^ 2 ≤ Γ_{0,N}`. -/
theorem reducedGap_zero_ge {N : ℕ} (hN : 3 ≤ N) :
    1 - 1 / (N : ℝ) - 2 / ((N : ℝ) ^ 2) ≤ reducedGap 0 N (by omega) le_rfl := by
  refine le_reducedGap_of_forall (by omega) le_rfl fun f hnorm hperp ↦ ?_
  rw [reducedForm_zero_eq N (by omega) f, inner_sub_right, real_inner_self_eq_norm_sq, hnorm,
    one_pow]
  have hle := inner_weightedProjOp_zero_le hN hperp
  rw [muN_def, hnorm, one_pow, mul_one] at hle
  linarith

/-- Theorem `\label{GAMZERGAP}`: `Γ_{0,N}` is strictly positive for all `3 ≤ N`. -/
theorem reducedGap_zero_pos {N : ℕ} (hN : 3 ≤ N) :
    0 < reducedGap 0 N (by omega) le_rfl :=
  lt_of_lt_of_le (reducedGap_zero_bound_pos hN) (reducedGap_zero_ge hN)

/-- Theorem `\label{GAMZERGAP}`, second estimate: for all `3 ≤ N`,
`(2 / 3) * ((N + 1) / (N - 1)) ≤ Δ_{0,N,1}`. -/
theorem spectralGap_zero_ge {N : ℕ} (hN : 3 ≤ N) :
    (2 / 3 : ℝ) * (((N : ℝ) + 1) / ((N : ℝ) - 1)) ≤
      spectralGap 0 N 1 (by omega) le_rfl one_pos := by
  let b : ℕ → ℝ := fun j ↦
    (((j : ℝ) + 1) / ((j : ℝ) - 1)) * (((j : ℝ) / ((j : ℝ) - 2))⁻¹)
  have hb_nonneg : ∀ j, 2 < j → j ≤ N → 0 ≤ b j := fun j hj _ ↦ by
    have hj3 : (3 : ℝ) ≤ j := by exact_mod_cast (by omega : 3 ≤ j)
    dsimp only [b]
    exact mul_nonneg (div_nonneg (by linarith) (by linarith))
      (inv_nonneg.mpr (div_nonneg (by linarith) (by linarith)))
  have hb_le : ∀ j (hj : 2 < j), j ≤ N →
      b j ≤ ((j : ℝ) / ((j : ℝ) - 1)) * reducedGap 0 j (by omega) le_rfl := fun j hj _ ↦ by
    have hj3 : (3 : ℝ) ≤ j := by exact_mod_cast (by omega : 3 ≤ j)
    have hj0 : (j : ℝ) ≠ 0 := by linarith
    have hj1 : (j : ℝ) - 1 ≠ 0 := by linarith
    have hj2 : (j : ℝ) - 2 ≠ 0 := by linarith
    have hid : b j = ((j : ℝ) / ((j : ℝ) - 1)) * (1 - 1 / (j : ℝ) - 2 / ((j : ℝ) ^ 2)) := by
      dsimp only [b]; field_simp [hj0, hj1, hj2]; ring
    rw [hid]
    exact mul_le_mul_of_nonneg_left (reducedGap_zero_ge (by omega))
      (div_nonneg (by linarith) (by linarith))
  have hprod := spectralGap_ge_mul_prod_Ioc (γ := 0) ⟨le_rfl, zero_le_one⟩ (N₀ := 2) (N := N)
    le_rfl (by omega) hb_nonneg hb_le
  have hΔ2 : spectralGap 0 2 1 (by omega) le_rfl one_pos = 2 := by
    rw [spectralGap_two 0 le_rfl]; norm_num
  rw [hΔ2, prod_telescoping_zero hN] at hprod
  linarith

/-- Uniform lower bound `2 / 3 ≤ Δ_{0,N,1}` for all `3 ≤ N` (Theorem `\label{GAMZERGAP}`). -/
theorem spectralGap_zero_ge_two_thirds {N : ℕ} (hN : 3 ≤ N) :
    (2 / 3 : ℝ) ≤ spectralGap 0 N 1 (by omega) le_rfl one_pos := by
  have h3 : (3 : ℝ) ≤ N := Nat.cast_le.mpr hN
  have hratio : (1 : ℝ) ≤ ((N : ℝ) + 1) / ((N : ℝ) - 1) := by
    rw [one_le_div (by linarith)]
    linarith
  have hmul : (2 / 3 : ℝ) ≤ (2 / 3 : ℝ) * (((N : ℝ) + 1) / ((N : ℝ) - 1)) := by nlinarith
  exact hmul.trans (spectralGap_zero_ge hN)

end GammaZero

/-! ### Theorem `\label{GAMONEGAP}`: uniform spectral gap for `γ = 1` -/

section GammaOne

/-- Strict positivity of the lower bound `1 - 1 / (N - 1) - 2 / (N * (N - 1))` for `3 ≤ N`
(Theorem `\label{GAMONEGAP}`). -/
theorem reducedGap_one_bound_pos {N : ℕ} (hN : 3 ≤ N) :
    0 < 1 - 1 / ((N : ℝ) - 1) - 2 / ((N : ℝ) * ((N : ℝ) - 1)) := by
  have h3 : (3 : ℝ) ≤ N := Nat.cast_le.mpr hN
  have hNpos : (0 : ℝ) < N := by linarith
  have hNm1 : (0 : ℝ) < (N : ℝ) - 1 := by linarith
  have hfac : 1 - 1 / ((N : ℝ) - 1) - 2 / ((N : ℝ) * ((N : ℝ) - 1)) =
      (((N : ℝ) - 3) * ((N : ℝ) + 1) + 1) / ((N : ℝ) * ((N : ℝ) - 1)) := by
    field_simp [hNpos.ne', hNm1.ne']
    ring
  rw [hfac]
  exact div_pos (by nlinarith) (mul_pos hNpos hNm1)

/-- Theorem `\label{GAMONEGAP}`, first estimate: for all `3 ≤ N`,
`1 - 1 / (N - 1) - 2 / (N * (N - 1)) ≤ Γ_{1,N}`. -/
theorem reducedGap_one_ge {N : ℕ} (hN : 3 ≤ N) :
    1 - 1 / ((N : ℝ) - 1) - 2 / ((N : ℝ) * ((N : ℝ) - 1)) ≤
      reducedGap 1 N (by omega) zero_le_one := by
  have h3 : (3 : ℝ) ≤ N := Nat.cast_le.mpr hN
  have hNpos : (0 : ℝ) < N := by linarith
  have hNm1 : (0 : ℝ) < (N : ℝ) - 1 := by linarith
  refine le_reducedGap_of_forall (by omega) zero_le_one fun f hnorm hperp ↦ ?_
  rw [reducedForm_one_eq N (by omega) f, inner_sub_right, real_inner_self_eq_norm_sq, hnorm,
    one_pow]
  have hproj := inner_weightedProjOp_le (γ := 1) (by omega) ⟨zero_le_one, le_rfl⟩ f
  rw [Real.rpow_one] at hproj
  have hP0 := inner_weightedProjOp_zero_le hN hperp
  rw [muN_def, hnorm, one_pow, mul_one] at hP0
  have hcomb : ⟪f, weightedProjOp 1 N (by omega) zero_le_one f⟫_ℝ ≤
      ((N : ℝ) / ((N : ℝ) - 1)) * (1 / (N : ℝ) + 2 / ((N : ℝ) ^ 2)) :=
    hproj.trans (mul_le_mul_of_nonneg_left hP0 (div_nonneg hNpos.le hNm1.le))
  have halg : ((N : ℝ) / ((N : ℝ) - 1)) * (1 / (N : ℝ) + 2 / ((N : ℝ) ^ 2)) =
      1 / ((N : ℝ) - 1) + 2 / ((N : ℝ) * ((N : ℝ) - 1)) := by
    field_simp [hNpos.ne', hNm1.ne']
  linarith

/-- Theorem `\label{GAMONEGAP}`: `Γ_{1,N}` is strictly positive for all `3 ≤ N`. -/
theorem reducedGap_one_pos {N : ℕ} (hN : 3 ≤ N) :
    0 < reducedGap 1 N (by omega) zero_le_one :=
  lt_of_lt_of_le (reducedGap_one_bound_pos hN) (reducedGap_one_ge hN)

/-- Strict positivity of the uniform lower-bound constant in Theorem `\label{GAMONEGAP}`:
`0 < 4 * ∏' j : ℕ, (1 - 3 / (((j + 3 : ℕ) : ℝ) - 1) ^ 2)`. -/
theorem spectralGap_one_const_pos :
    0 < 4 * ∏' j : ℕ, (1 - 3 / (((j + 3 : ℕ) : ℝ) - 1) ^ 2) :=
  mul_pos (by norm_num) tprod_one_sub_three_div_sq_pos

/-- Theorem `\label{GAMONEGAP}`, second estimate: for all `3 ≤ N`,
`4 * ∏' j : ℕ, (1 - 3 / (((j + 3 : ℕ) : ℝ) - 1) ^ 2) ≤ Δ_{1,N,1}`. -/
theorem spectralGap_one_ge {N : ℕ} (hN : 3 ≤ N) :
    4 * ∏' j : ℕ, (1 - 3 / (((j + 3 : ℕ) : ℝ) - 1) ^ 2) ≤
      spectralGap 1 N 1 (by omega) zero_le_one one_pos := by
  let b : ℕ → ℝ := fun j ↦ 1 - 3 / ((j : ℝ) - 1) ^ 2
  have hb_nonneg : ∀ j, 2 < j → j ≤ N → 0 ≤ b j := fun j hj _ ↦
    (one_sub_three_div_sq_pos (by omega)).le
  have hb_le : ∀ j (hj : 2 < j), j ≤ N →
      b j ≤ ((j : ℝ) / ((j : ℝ) - 1)) * reducedGap 1 j (by omega) zero_le_one := fun j hj _ ↦ by
    have hj3 : (3 : ℝ) ≤ j := by exact_mod_cast (by omega : 3 ≤ j)
    have hj0 : (j : ℝ) ≠ 0 := by linarith
    have hj1 : (j : ℝ) - 1 ≠ 0 := by linarith
    have hid : b j =
        ((j : ℝ) / ((j : ℝ) - 1)) * (1 - 1 / ((j : ℝ) - 1) - 2 / ((j : ℝ) * ((j : ℝ) - 1))) := by
      dsimp only [b]; field_simp [hj0, hj1]; ring
    rw [hid]
    exact mul_le_mul_of_nonneg_left (reducedGap_one_ge (by omega))
      (div_nonneg (by linarith) (by linarith))
  have hprod := spectralGap_ge_mul_prod_Ioc (γ := 1) ⟨zero_le_one, le_rfl⟩ (N₀ := 2) (N := N)
    le_rfl (by omega) hb_nonneg hb_le
  have hΔ2 : spectralGap 1 2 1 (by omega) zero_le_one one_pos = 4 := by
    rw [spectralGap_two 1 zero_le_one]; norm_num
  rw [hΔ2] at hprod
  exact (mul_le_mul_of_nonneg_left (tprod_one_sub_three_div_sq_le_prod_Ioc N)
    (by norm_num)).trans hprod

end GammaOne

/-! ### Weight comparison between `G_{γ,N}` and `G_{1,N}` -/

section WeightComparison

/-- Pointwise weight comparison from Section 4: for `2 ≤ N`, `γ ∈ [0, 1]`, and `0 ≤ η ≤ N`,
`((N - 1) / N) ^ (1 - γ) * w^{(1)}_N(η) ≤ w^{(γ)}_N(η)`. -/
theorem sliceWeight_ge_ratio_mul_one {γ : ℝ} (hγ : γ ∈ Set.Icc (0 : ℝ) 1) {N : ℕ} (hN : 2 ≤ N)
    {η : ℝ} (hη0 : 0 ≤ η) (hηN : η ≤ N) :
    (((N : ℝ) - 1) / (N : ℝ)) ^ (1 - γ) * sliceWeight 1 N η ≤ sliceWeight γ N η := by
  have h2 : (2 : ℝ) ≤ N := Nat.cast_le.mpr hN
  have hNpos : (0 : ℝ) < N := by linarith
  have hNm1 : (0 : ℝ) < (N : ℝ) - 1 := by linarith
  let x : ℝ := ((N : ℝ) - η) / ((N : ℝ) - 1)
  let R : ℝ := (N : ℝ) / ((N : ℝ) - 1)
  have hRpos : 0 < R := div_pos hNpos hNm1
  have hx0 : 0 ≤ x := div_nonneg (by linarith) hNm1.le
  have hxR : x ≤ R := div_le_div_of_nonneg_right (by linarith) hNm1.le
  rw [sliceWeight_one_exponent, sliceWeight_def]
  change (((N : ℝ) - 1) / (N : ℝ)) ^ (1 - γ) * x ≤ x ^ γ
  by_cases hx : x = 0
  · rw [hx, mul_zero]
    exact Real.rpow_nonneg le_rfl γ
  · have hxpos : 0 < x := lt_of_le_of_ne hx0 (Ne.symm hx)
    have hinv : ((N : ℝ) - 1) / (N : ℝ) = R⁻¹ := by dsimp only [R]; rw [inv_div]
    have hpow_le : (x / R) ^ (1 - γ) ≤ 1 :=
      Real.rpow_le_one (div_nonneg hx0 hRpos.le) ((div_le_one hRpos).mpr hxR) (by linarith [hγ.2])
    have heq : (((N : ℝ) - 1) / (N : ℝ)) ^ (1 - γ) * x = (x / R) ^ (1 - γ) * x ^ γ := by
      rw [hinv, Real.inv_rpow hRpos.le, Real.div_rpow hx0 hRpos.le, div_eq_mul_inv]
      have hsplit : x ^ (1 - γ) * x ^ γ = x := by
        rw [← Real.rpow_add hxpos, sub_add_cancel, Real.rpow_one]
      calc (R ^ (1 - γ))⁻¹ * x
          = (R ^ (1 - γ))⁻¹ * (x ^ (1 - γ) * x ^ γ) := by rw [hsplit]
        _ = x ^ (1 - γ) * (R ^ (1 - γ))⁻¹ * x ^ γ := by ring
    rw [heq]
    calc (x / R) ^ (1 - γ) * x ^ γ
        ≤ 1 * x ^ γ := mul_le_mul_of_nonneg_right hpow_le (Real.rpow_nonneg hx0 γ)
      _ = x ^ γ := one_mul _

/-- Reduced-form comparison from Section 4: for `2 ≤ N`, `γ ∈ [0, 1]`, and all
`f : EnergySpace N 1`, `((N - 1) / N) ^ (1 - γ) * G_{1,N}(f, f) ≤ G_{γ,N}(f, f)`. -/
theorem reducedForm_ge_ratio_mul_reducedForm_one {γ : ℝ} (hγ : γ ∈ Set.Icc (0 : ℝ) 1)
    {N : ℕ} (hN : 2 ≤ N) (f : EnergySpace N 1) :
    (((N : ℝ) - 1) / (N : ℝ)) ^ (1 - γ) * reducedForm 1 N hN zero_le_one f f ≤
      reducedForm γ N hN hγ.1 f f := by
  have h2 : (2 : ℝ) ≤ N := Nat.cast_le.mpr hN
  have hNpos : (0 : ℝ) < N := by linarith
  have hNm1 : (0 : ℝ) < (N : ℝ) - 1 := by linarith
  let c : ℝ := (((N : ℝ) - 1) / (N : ℝ)) ^ (1 - γ)
  have hc0 : 0 ≤ c := Real.rpow_nonneg (div_nonneg hNm1.le hNpos.le) (1 - γ)
  rw [reducedForm_self_eq, reducedForm_self_eq]
  change c * ((1 / (N : ℝ)) * _) ≤ (1 / (N : ℝ)) * _
  rw [← mul_assoc, mul_comm c (1 / (N : ℝ)), mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  rw [← integral_const_mul]
  have hint_sub : ∀ (α : ℝ) (hα : 0 ≤ α),
      Integrable (fun η : EuclideanSpace ℝ (Fin N) ↦
          sliceWeight α N (η k) * (f η - (coordProjOp N k f) η) ^ 2)
        (uniformSimplexMeasure N 1) := fun α hα ↦ by
    let d : EnergySpace N 1 := f - coordProjOp N k f
    have hmem := memLp_mul_of_ae_abs_le (uniformSimplexMeasure N 1)
      (fun η : EuclideanSpace ℝ (Fin N) ↦ sliceWeight α N (η k))
      (((N : ℝ) / ((N : ℝ) - 1)) ^ α)
      ((measurable_sliceWeight α N).comp (PiLp.continuous_apply 2 _ k).measurable)
      (ae_abs_sliceWeight_le hα hN k) d
    refine (hmem.integrable_mul (Lp.memLp d)).congr ?_
    filter_upwards [Lp.coeFn_sub f (coordProjOp N k f)] with η hη
    simp only [d, Pi.mul_apply, hη, Pi.sub_apply]
    ring
  refine integral_mono_ae ((hint_sub 1 zero_le_one).const_mul c) (hint_sub γ hγ.1) ?_
  filter_upwards [ae_mem_energySimplex_uniformSimplexMeasure (by omega : 1 ≤ N) one_pos]
    with η hη
  have h0 : 0 ≤ η k := (mem_energySimplex_iff.mp hη).1 k
  have hle : η k ≤ N := by simpa only [mul_one] using coord_le_of_mem_energySimplex hη k
  calc c * (sliceWeight 1 N (η k) * (f η - (coordProjOp N k f) η) ^ 2)
      = (c * sliceWeight 1 N (η k)) * (f η - (coordProjOp N k f) η) ^ 2 := by ring
    _ ≤ sliceWeight γ N (η k) * (f η - (coordProjOp N k f) η) ^ 2 :=
        mul_le_mul_of_nonneg_right (sliceWeight_ge_ratio_mul_one hγ hN h0 hle) (sq_nonneg _)

/-- Reduced-gap comparison from Section 4: for `2 ≤ N` and `γ ∈ [0, 1]`,
`((N - 1) / N) ^ (1 - γ) * Γ_{1,N} ≤ Γ_{γ,N}`. -/
theorem reducedGap_ge_ratio_mul_reducedGap_one {γ : ℝ} (hγ : γ ∈ Set.Icc (0 : ℝ) 1)
    {N : ℕ} (hN : 2 ≤ N) :
    (((N : ℝ) - 1) / (N : ℝ)) ^ (1 - γ) * reducedGap 1 N hN zero_le_one ≤
      reducedGap γ N hN hγ.1 := by
  have h2 : (2 : ℝ) ≤ N := Nat.cast_le.mpr hN
  have hc0 : 0 ≤ (((N : ℝ) - 1) / (N : ℝ)) ^ (1 - γ) :=
    Real.rpow_nonneg (div_nonneg (by linarith) (by linarith)) (1 - γ)
  refine le_reducedGap_of_forall hN hγ.1 fun f hnorm hperp ↦ ?_
  exact (mul_le_mul_of_nonneg_left
      (reducedGap_le_reducedForm_of_norm_eq_one hN zero_le_one hnorm hperp) hc0).trans
    (reducedForm_ge_ratio_mul_reducedForm_one hγ hN f)

end WeightComparison

/-! ### Lemma `\label{CONJMAIN1}`: polynomial lower bound and strict positivity -/

section PolynomialLowerBound

/-- Intermediate lower bound in the proof of Lemma `\label{CONJMAIN1}`: for all `3 ≤ N` and
`γ ∈ [0, 1]`, `(N / (N - 1)) ^ (γ - 2) * (1 - 3 / (N - 1) ^ 2) ≤ Γ_{γ,N}`. -/
theorem reducedGap_poly_lower_bound {γ : ℝ} (hγ : γ ∈ Set.Icc (0 : ℝ) 1)
    {N : ℕ} (hN : 3 ≤ N) :
    ((N : ℝ) / ((N : ℝ) - 1)) ^ (γ - 2) * (1 - 3 / ((N : ℝ) - 1) ^ 2) ≤
      reducedGap γ N (by omega) hγ.1 := by
  have h3 : (3 : ℝ) ≤ N := Nat.cast_le.mpr hN
  have hNpos : (0 : ℝ) < N := by linarith
  have hNm1 : (0 : ℝ) < (N : ℝ) - 1 := by linarith
  let r : ℝ := (N : ℝ) / ((N : ℝ) - 1)
  have hrpos : 0 < r := div_pos hNpos hNm1
  have hrpow_id :
      (((N : ℝ) - 1) / (N : ℝ)) ^ (1 - γ) - r ^ γ * (1 / (N : ℝ) + 2 / ((N : ℝ) ^ 2)) =
        r ^ (γ - 2) * (1 - 3 / ((N : ℝ) - 1) ^ 2) := by
    have hinv : ((N : ℝ) - 1) / (N : ℝ) = r⁻¹ := by dsimp only [r]; rw [inv_div]
    have hterm1 : (((N : ℝ) - 1) / (N : ℝ)) ^ (1 - γ) = r ^ (γ - 2) * r := by
      rw [hinv, Real.inv_rpow hrpos.le, ← Real.rpow_neg hrpos.le]
      calc r ^ (-(1 - γ))
          = r ^ ((γ - 2) + 1) := by congr 1; ring
        _ = r ^ (γ - 2) * r ^ (1 : ℝ) := Real.rpow_add hrpos (γ - 2) 1
        _ = r ^ (γ - 2) * r := by rw [Real.rpow_one]
    have hterm2 : r ^ γ = r ^ (γ - 2) * r ^ 2 := by
      calc r ^ γ
          = r ^ ((γ - 2) + 2) := by congr 1; ring
        _ = r ^ (γ - 2) * r ^ (2 : ℝ) := Real.rpow_add hrpos (γ - 2) 2
        _ = r ^ (γ - 2) * r ^ 2 := by rw [Real.rpow_two]
    have hinner : r - r ^ 2 * (1 / (N : ℝ) + 2 / ((N : ℝ) ^ 2)) =
        1 - 3 / ((N : ℝ) - 1) ^ 2 := by
      dsimp only [r]
      field_simp [hNpos.ne', hNm1.ne']
      ring
    rw [hterm1, hterm2, mul_assoc, ← mul_sub, hinner]
  refine le_reducedGap_of_forall (by omega) hγ.1 fun f hnorm hperp ↦ ?_
  rw [reducedForm_eq_avgWeight_sub_weightedProjOp]
  have hint_sq : Integrable (fun η : EuclideanSpace ℝ (Fin N) ↦ f η ^ 2)
      (uniformSimplexMeasure N 1) :=
    ((Lp.memLp f).integrable_mul (Lp.memLp f)).congr
      (Filter.Eventually.of_forall fun _ ↦ by simp only [Pi.mul_apply, sq])
  have hae_abs_W : ∀ᵐ η ∂uniformSimplexMeasure N 1, |avgWeight γ N η| ≤ 1 := by
    filter_upwards [ae_mem_energySimplex_uniformSimplexMeasure (by omega : 1 ≤ N) one_pos]
      with η hη
    rw [abs_of_nonneg (avgWeight_nonneg (by omega) hη)]
    exact (avgWeight_bounds (by omega) hγ hη).2
  have hint_W : Integrable (fun η : EuclideanSpace ℝ (Fin N) ↦ avgWeight γ N η * f η ^ 2)
      (uniformSimplexMeasure N 1) := by
    have hmem := memLp_mul_of_ae_abs_le (uniformSimplexMeasure N 1) (avgWeight γ N) 1
      (measurable_avgWeight γ N) hae_abs_W f
    exact (hmem.integrable_mul (Lp.memLp f)).congr
      (Filter.Eventually.of_forall fun _ ↦ by simp only [Pi.mul_apply]; ring)
  have hW_ge : (((N : ℝ) - 1) / (N : ℝ)) ^ (1 - γ) ≤
      ∫ η, avgWeight γ N η * f η ^ 2 ∂uniformSimplexMeasure N 1 := by
    calc (((N : ℝ) - 1) / (N : ℝ)) ^ (1 - γ)
        = (((N : ℝ) - 1) / (N : ℝ)) ^ (1 - γ) * ‖f‖ ^ 2 := by rw [hnorm, one_pow, mul_one]
      _ = ∫ η, (((N : ℝ) - 1) / (N : ℝ)) ^ (1 - γ) * f η ^ 2 ∂uniformSimplexMeasure N 1 := by
          rw [norm_sq_eq_integral_sq, integral_const_mul]
      _ ≤ ∫ η, avgWeight γ N η * f η ^ 2 ∂uniformSimplexMeasure N 1 := by
          refine integral_mono_ae (hint_sq.const_mul _) hint_W ?_
          filter_upwards [ae_mem_energySimplex_uniformSimplexMeasure (by omega : 1 ≤ N) one_pos]
            with η hη
          exact mul_le_mul_of_nonneg_right (avgWeight_bounds (by omega) hγ hη).1 (sq_nonneg _)
  have hP_le : ⟪f, weightedProjOp γ N (by omega) hγ.1 f⟫_ℝ ≤
      r ^ γ * (1 / (N : ℝ) + 2 / ((N : ℝ) ^ 2)) := by
    have hproj := inner_weightedProjOp_le (by omega) hγ f
    have hP0 := inner_weightedProjOp_zero_le hN hperp
    rw [muN_def, hnorm, one_pow, mul_one] at hP0
    exact hproj.trans (mul_le_mul_of_nonneg_left hP0 (Real.rpow_nonneg hrpos.le γ))
  linarith [hrpow_id]

/-- Strict positivity of the reduced spectral gap `Γ_{γ,N}` for all `γ ∈ [0, 1]` and `3 ≤ N`. -/
theorem reducedGap_pos {γ : ℝ} (hγ : γ ∈ Set.Icc (0 : ℝ) 1) {N : ℕ} (hN : 3 ≤ N) :
    0 < reducedGap γ N (by omega) hγ.1 := by
  have h3 : (3 : ℝ) ≤ N := Nat.cast_le.mpr hN
  have hpos : 0 < ((N : ℝ) / ((N : ℝ) - 1)) ^ (γ - 2) * (1 - 3 / ((N : ℝ) - 1) ^ 2) :=
    mul_pos (Real.rpow_pos_of_pos (div_pos (by linarith) (by linarith)) (γ - 2))
      (one_sub_three_div_sq_pos hN)
  exact lt_of_lt_of_le hpos (reducedGap_poly_lower_bound hγ hN)

/-- Explicit polynomial lower bound in the proof of Lemma `\label{CONJMAIN1}`: for all
`γ ∈ [0, 1]` and `2 ≤ N`,
`((2 / N) ^ (1 - γ) * Δ_{γ,2,1}) * ∏' j, (1 - 3 / (j + 2) ^ 2) =
  (4 * ∏' j, (1 - 3 / (j + 2) ^ 2)) * N ^ (γ - 1) ≤ Δ_{γ,N,1}`. -/
theorem spectralGap_poly_lower_bound_explicit {γ : ℝ} (hγ : γ ∈ Set.Icc (0 : ℝ) 1)
    {N : ℕ} (hN : 2 ≤ N) :
    (4 * ∏' j : ℕ, (1 - 3 / (((j + 3 : ℕ) : ℝ) - 1) ^ 2)) * (N : ℝ) ^ (γ - 1) ≤
      spectralGap γ N 1 hN hγ.1 one_pos := by
  have h2 : (2 : ℝ) ≤ N := Nat.cast_le.mpr hN
  have hNpos : (0 : ℝ) < N := by linarith
  let b : ℕ → ℝ := fun j ↦
    ((j : ℝ) / ((j : ℝ) - 1)) ^ (γ - 1) * (1 - 3 / ((j : ℝ) - 1) ^ 2)
  have hb_nonneg : ∀ j, 2 < j → j ≤ N → 0 ≤ b j := fun j hj _ ↦ by
    have hj3 : (3 : ℝ) ≤ j := by exact_mod_cast (by omega : 3 ≤ j)
    exact mul_nonneg (Real.rpow_nonneg (div_nonneg (by linarith) (by linarith)) (γ - 1))
      (one_sub_three_div_sq_pos (by omega)).le
  have hb_le : ∀ j (hj : 2 < j), j ≤ N →
      b j ≤ ((j : ℝ) / ((j : ℝ) - 1)) * reducedGap γ j (by omega) hγ.1 := fun j hj _ ↦ by
    have hj3 : (3 : ℝ) ≤ j := by exact_mod_cast (by omega : 3 ≤ j)
    have hrpos : 0 < (j : ℝ) / ((j : ℝ) - 1) := div_pos (by linarith) (by linarith)
    have hrpow : ((j : ℝ) / ((j : ℝ) - 1)) ^ (γ - 1) =
        ((j : ℝ) / ((j : ℝ) - 1)) * ((j : ℝ) / ((j : ℝ) - 1)) ^ (γ - 2) := by
      calc ((j : ℝ) / ((j : ℝ) - 1)) ^ (γ - 1)
          = ((j : ℝ) / ((j : ℝ) - 1)) ^ ((1 : ℝ) + (γ - 2)) := by congr 1; ring
        _ = ((j : ℝ) / ((j : ℝ) - 1)) ^ (1 : ℝ) * ((j : ℝ) / ((j : ℝ) - 1)) ^ (γ - 2) :=
            Real.rpow_add hrpos 1 (γ - 2)
        _ = ((j : ℝ) / ((j : ℝ) - 1)) * ((j : ℝ) / ((j : ℝ) - 1)) ^ (γ - 2) := by
            rw [Real.rpow_one]
    dsimp only [b]; rw [hrpow, mul_assoc]
    exact mul_le_mul_of_nonneg_left (reducedGap_poly_lower_bound hγ (by omega)) hrpos.le
  have hprod := spectralGap_ge_mul_prod_Ioc hγ (N₀ := 2) (N := N) le_rfl hN hb_nonneg hb_le
  have hsplit : ∏ j ∈ Finset.Ioc 2 N, b j =
      ((N : ℝ) / 2) ^ (γ - 1) * ∏ j ∈ Finset.Ioc 2 N, (1 - 3 / ((j : ℝ) - 1) ^ 2) := by
    dsimp only [b]; rw [Finset.prod_mul_distrib, prod_telescoping_rpow γ hN]
  have hcoeff : spectralGap γ 2 1 (by omega) hγ.1 one_pos * ((N : ℝ) / 2) ^ (γ - 1) =
      4 * (N : ℝ) ^ (γ - 1) := by
    rw [spectralGap_two γ hγ.1, Real.div_rpow hNpos.le (by norm_num : (0 : ℝ) ≤ 2)]
    have hpow2 : (2 : ℝ) ^ (γ + 1) / (2 : ℝ) ^ (γ - 1) = 4 := by
      rw [← Real.rpow_sub two_pos, show (γ + 1) - (γ - 1) = (2 : ℝ) by ring, Real.rpow_two]
      norm_num
    calc (2 : ℝ) ^ (γ + 1) * ((N : ℝ) ^ (γ - 1) / (2 : ℝ) ^ (γ - 1))
        = ((2 : ℝ) ^ (γ + 1) / (2 : ℝ) ^ (γ - 1)) * (N : ℝ) ^ (γ - 1) := by ring
      _ = 4 * (N : ℝ) ^ (γ - 1) := by rw [hpow2]
  have htail := tprod_one_sub_three_div_sq_le_prod_Ioc N
  rw [hsplit, ← mul_assoc, hcoeff] at hprod
  calc (4 * ∏' j : ℕ, (1 - 3 / (((j + 3 : ℕ) : ℝ) - 1) ^ 2)) * (N : ℝ) ^ (γ - 1)
      = (4 * (N : ℝ) ^ (γ - 1)) * ∏' j : ℕ, (1 - 3 / (((j + 3 : ℕ) : ℝ) - 1) ^ 2) := by ring
    _ ≤ (4 * (N : ℝ) ^ (γ - 1)) * ∏ j ∈ Finset.Ioc 2 N, (1 - 3 / ((j : ℝ) - 1) ^ 2) :=
        mul_le_mul_of_nonneg_left htail (mul_nonneg (by norm_num) (Real.rpow_nonneg hNpos.le _))
    _ ≤ spectralGap γ N 1 hN hγ.1 one_pos := hprod

/-- Lemma `\label{CONJMAIN1}` (equation `\label{SMNJK!2}`): for all `γ ∈ [0, 1]`, there exists
`C > 0` such that `C * N ^ (γ - 1) ≤ Δ_{γ,N,1}` for all `3 ≤ N`. -/
theorem spectralGap_poly_lower_bound (γ : ℝ) (hγ : γ ∈ Set.Icc (0 : ℝ) 1) :
    ∃ C > 0, ∀ (N : ℕ) (hN : 3 ≤ N),
      C * (N : ℝ) ^ (γ - 1) ≤ spectralGap γ N 1 (by omega) hγ.1 one_pos :=
  ⟨4 * ∏' j : ℕ, (1 - 3 / (((j + 3 : ℕ) : ℝ) - 1) ^ 2), spectralGap_one_const_pos,
    fun _ hN ↦ spectralGap_poly_lower_bound_explicit hγ (by omega)⟩

/-- Strict positivity of the unit-energy spectral gap `Δ_{γ,N,1}` for all `γ ∈ [0, 1]` and
`2 ≤ N`. -/
theorem spectralGap_pos {γ : ℝ} (hγ : γ ∈ Set.Icc (0 : ℝ) 1) {N : ℕ} (hN : 2 ≤ N) :
    0 < spectralGap γ N 1 hN hγ.1 one_pos := by
  have h2 : (2 : ℝ) ≤ N := Nat.cast_le.mpr hN
  have hpos : 0 < (4 * ∏' j : ℕ, (1 - 3 / (((j + 3 : ℕ) : ℝ) - 1) ^ 2)) * (N : ℝ) ^ (γ - 1) :=
    mul_pos spectralGap_one_const_pos (Real.rpow_pos_of_pos (by linarith) (γ - 1))
  exact lt_of_lt_of_le hpos (spectralGap_poly_lower_bound_explicit hγ hN)

/-- Strict positivity of the spectral gap `Δ_{γ,N,E}` for all `γ ∈ [0, 1]`, `2 ≤ N`, and
`0 < E`. -/
theorem spectralGap_pos_of_energy {γ : ℝ} (hγ : γ ∈ Set.Icc (0 : ℝ) 1) {N : ℕ} (hN : 2 ≤ N)
    {E : ℝ} (hE : 0 < E) :
    0 < spectralGap γ N E hN hγ.1 hE := by
  rw [spectralGap_scaling γ N hN hγ.1 hE one_pos]
  exact mul_pos (Real.rpow_pos_of_pos (div_pos hE one_pos) γ) (spectralGap_pos hγ hN)

end PolynomialLowerBound

end Papers.arxiv_2504_13533
