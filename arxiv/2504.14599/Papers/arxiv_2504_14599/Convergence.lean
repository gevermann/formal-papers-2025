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

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Analytic.OfScalars
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Papers.arxiv_2504_14599.Defs
public import Papers.arxiv_2504_14599.Indices

import Mathlib.Analysis.Analytic.ChangeOrigin
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic

/-!
# Convergence, Power-Series Expansions, and Vieta Root Bounds

This module establishes absolute convergence, $z$-power series expansions, continuity on the
closed unit disk, analyticity and term-by-term differentiation on the open unit disk, the
$r = 1$ interpolation identity $t_{N,a}^1(\mathbf{k}) = t_{N,a}^\star(\mathbf{k})$, and Vieta
root bounds for the generating functions of interpolated multiple $t$-values of level $N$ from
Zhonghua Li and Zhenlu Wang (`arXiv:2504.14599`, Sections 1–3).

## Main declarations

* `tLogShiftCoeff`, `tLogShiftCoeff_le`, `tLogShiftCoeff_succ_head`: nested finite coefficients of
  $z^{qN+a}$ in $\mathcal{L}_{N,a}(\mathbf{k}; z)$ with explicit growth bounds.
* `summable_multipleTValue_term`, `multipleTValue_eq_tsum_shiftCoeff`,
  `summable_multipleTLog_term`, `multipleTLog_eq_tsum_shiftCoeff`, `multipleTLog_one`,
  `interpolatedMultipleTLog_one`, `interpolatedMultipleTValue_one`: summability, $z$-series
  representations, $z = 1$ evaluation, and $t_{N,a}^1(\mathbf{k}) = t_{N,a}^\star(\mathbf{k})$.
* `interpTLogShiftCoeff`, `norm_interpTLogShiftCoeff_le`, `card_positiveCompositions_le`,
  `summable_genFunc_norm`, `summable_genFunc₀_norm`, `genFunc₀_one`, `genFunc₀Coeff`,
  `summable_genFunc₀Coeff_norm`, `genFunc₀_eq_tsum_pow`, `continuousOn_genFunc₀`,
  `genFunc₀NatCoeff`, `genFunc₀_eq_tsum_nat`, `hasFPowerSeriesOnBall_genFunc₀`,
  `analyticOnNhd_genFunc₀`, `hasDerivAt_genFunc₀`, `hasDerivAt_deriv_genFunc₀`: generating-function
  summability, power series, continuity on `‖z‖ ≤ 1`, analyticity, and first/second derivatives.
* `exists_vieta_roots`, `norm_vieta_root_lt_half`, `norm_alpha_lt_half`, `norm_beta_lt_half`,
  `norm_gamma_lt_half`, `add_mul_sub_ne_zero`, `div_add_one_add_ne_zero`: Vieta root existence,
  `< 1 / 2` norm bounds on the polydisk of radius `genRadius r`, and non-vanishing denominators.

## Source correspondence

Corresponds to the convergence, power-series, and root-parameter framework underlying Sections 1–3
of `main.tex` (`arXiv:2504.14599`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2504_14599

open Finset

/-! ### 1. Shift-Coefficient API and Multiple $t$-Polylogarithm Series -/

/-- Nested finite coefficient of $z^{qN + a}$ in $\mathcal{L}_{N,a}(\mathbf{k}; z)$. -/
noncomputable def tLogShiftCoeff (N a : ℕ) : List ℕ → ℕ → ℝ
  | [], _ => 0
  | [k₁], q => 1 / (((q * N + a : ℕ) : ℝ) ^ k₁)
  | k₁ :: k₂ :: rest, q =>
    (1 / (((q * N + a : ℕ) : ℝ) ^ k₁)) *
      ∑ j ∈ Finset.range q, tLogShiftCoeff N a (k₂ :: rest) j

@[simp] theorem tLogShiftCoeff_nil (N a q : ℕ) : tLogShiftCoeff N a [] q = 0 := by rfl

@[simp] theorem tLogShiftCoeff_singleton (N a k₁ q : ℕ) :
    tLogShiftCoeff N a [k₁] q = 1 / (((q * N + a : ℕ) : ℝ) ^ k₁) := by rfl

/-- Recursive expansion of `tLogShiftCoeff` on indices of depth at least $2$. -/
theorem tLogShiftCoeff_cons_cons (N a k₁ k₂ : ℕ) (rest : List ℕ) (q : ℕ) :
    tLogShiftCoeff N a (k₁ :: k₂ :: rest) q =
      (1 / (((q * N + a : ℕ) : ℝ) ^ k₁)) *
        ∑ j ∈ Finset.range q, tLogShiftCoeff N a (k₂ :: rest) j := by rfl

/-- Every `tLogShiftCoeff` entry is nonnegative. -/
theorem tLogShiftCoeff_nonneg (N a : ℕ) (k : List ℕ) (q : ℕ) : 0 ≤ tLogShiftCoeff N a k q := by
  induction k generalizing q with
  | nil => simp
  | cons k₁ rest ih =>
    cases rest with
    | nil => simp only [tLogShiftCoeff_singleton]; positivity
    | cons k₂ tail => exact mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ ↦ ih j)

/-- Incrementing the leading exponent divides `tLogShiftCoeff` by $qN + a$. -/
theorem tLogShiftCoeff_succ_head (N a k₁ : ℕ) (rest : List ℕ) (q : ℕ) :
    tLogShiftCoeff N a ((k₁ + 1) :: rest) q =
      (1 / ((q * N + a : ℕ) : ℝ)) * tLogShiftCoeff N a (k₁ :: rest) q := by
  cases rest with
  | nil => simp only [tLogShiftCoeff_singleton, pow_succ', one_div, mul_inv]
  | cons k₂ tail => simp only [tLogShiftCoeff_cons_cons, pow_succ', one_div, mul_inv, mul_assoc]

private lemma sum_one_div_sqrt_range_le (q : ℕ) :
    (∑ j ∈ Finset.range q, 1 / Real.sqrt (j + 1 : ℝ)) ≤ 2 * Real.sqrt (q + 1 : ℝ) := by
  have hstep : ∀ j : ℕ, 1 / Real.sqrt (j + 1 : ℝ) ≤
      2 * Real.sqrt ((j + 1 : ℕ) : ℝ) - 2 * Real.sqrt (j : ℝ) := fun j ↦ by
    have hj1 : (0 : ℝ) < j + 1 := by positivity
    have hsq : 0 < Real.sqrt (j + 1 : ℝ) := Real.sqrt_pos.mpr hj1
    have hle : Real.sqrt (j : ℝ) ≤ Real.sqrt (j + 1 : ℝ) := Real.sqrt_le_sqrt (by linarith)
    have hdiff : (Real.sqrt (j + 1 : ℝ) + Real.sqrt (j : ℝ)) *
        (Real.sqrt (j + 1 : ℝ) - Real.sqrt (j : ℝ)) = 1 := by
      rw [← sq_sub_sq, Real.sq_sqrt hj1.le, Real.sq_sqrt (Nat.cast_nonneg j), add_sub_cancel_left]
    simp only [Nat.cast_add, Nat.cast_one]; rw [div_le_iff₀ hsq]; nlinarith
  calc (∑ j ∈ Finset.range q, 1 / Real.sqrt (j + 1 : ℝ))
      ≤ ∑ j ∈ Finset.range q, (2 * Real.sqrt ((j + 1 : ℕ) : ℝ) - 2 * Real.sqrt (j : ℝ)) :=
        Finset.sum_le_sum fun j _ ↦ hstep j
    _ = 2 * Real.sqrt (q : ℝ) - 2 * Real.sqrt ((0 : ℕ) : ℝ) :=
        Finset.sum_range_sub (fun j : ℕ ↦ 2 * Real.sqrt (j : ℝ)) q
    _ ≤ 2 * Real.sqrt (q + 1 : ℝ) := by
        simp only [Nat.cast_zero, Real.sqrt_zero, mul_zero, sub_zero]
        gcongr; linarith

private lemma summable_one_div_succ_mul_sqrt :
    Summable (fun q : ℕ ↦ 1 / ((q + 1 : ℝ) * Real.sqrt (q + 1 : ℝ))) := by
  have h := ((Real.summable_nat_rpow_inv (p := 3 / 2)).mpr (by norm_num)).comp_injective
    (add_left_injective 1)
  refine h.congr fun q ↦ ?_
  have hr : (q + 1 : ℝ) * Real.sqrt (q + 1 : ℝ) = (q + 1 : ℝ) ^ (3 / 2 : ℝ) := by
    rw [Real.sqrt_eq_rpow, mul_comm, ← Real.rpow_add_one (by positivity)]; norm_num
  simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one, one_div, hr]

/-- Explicit uniform upper bound on `tLogShiftCoeff`:
$$c_{N,a}(k_1, \dots, k_n; q) \le \frac{2^{n - 1}}{(q + 1)^{k_1 - 1} \sqrt{q + 1}}.$$ -/
theorem tLogShiftCoeff_le {N a : ℕ} (ha1 : 1 ≤ a) (haN : a ≤ N) {k₁ : ℕ} {rest : List ℕ}
    (hk₁ : 1 ≤ k₁) (hrest : IsIndex rest) (q : ℕ) :
    tLogShiftCoeff N a (k₁ :: rest) q ≤
      (2 : ℝ) ^ rest.length / (((q + 1 : ℝ) ^ (k₁ - 1)) * Real.sqrt (q + 1 : ℝ)) := by
  induction rest generalizing k₁ q with
  | nil =>
    rw [tLogShiftCoeff_singleton, List.length_nil, pow_zero]
    have hqN : (q + 1 : ℝ) ≤ ((q * N + a : ℕ) : ℝ) := by exact_mod_cast (by nlinarith : q + 1 ≤ _)
    have hpos : (0 : ℝ) < q + 1 := by positivity
    have hsq : Real.sqrt (q + 1 : ℝ) ≤ q + 1 := by
      have h1 : (1 : ℝ) ≤ Real.sqrt (q + 1 : ℝ) :=
        Real.one_le_sqrt.mpr (by linarith [Nat.cast_nonneg (α := ℝ) q])
      nlinarith [Real.mul_self_sqrt hpos.le]
    have hpow : (q + 1 : ℝ) ^ (k₁ - 1) * Real.sqrt (q + 1 : ℝ) ≤ ((q * N + a : ℕ) : ℝ) ^ k₁ :=
      (mul_le_mul_of_nonneg_left hsq (by positivity)).trans (by
        rw [← pow_succ, Nat.sub_add_cancel hk₁]; gcongr)
    exact one_div_le_one_div_of_le (by positivity) hpow
  | cons k₂ tail ih =>
    rw [isIndex_cons] at hrest; rw [tLogShiftCoeff_cons_cons, List.length_cons]
    have hsum : (∑ j ∈ Finset.range q, tLogShiftCoeff N a (k₂ :: tail) j) ≤
        (2 : ℝ) ^ (tail.length + 1) * Real.sqrt (q + 1 : ℝ) := by
      calc (∑ j ∈ Finset.range q, tLogShiftCoeff N a (k₂ :: tail) j)
          ≤ ∑ j ∈ Finset.range q, (2 : ℝ) ^ tail.length * (1 / Real.sqrt (j + 1 : ℝ)) := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            have h1 : (1 : ℝ) ≤ (j + 1 : ℝ) ^ (k₂ - 1) :=
              one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) j])
            exact (ih hrest.1 hrest.2 j).trans (by
              calc (2 : ℝ) ^ tail.length / (((j + 1 : ℝ) ^ (k₂ - 1)) * Real.sqrt (j + 1 : ℝ))
                  ≤ (2 : ℝ) ^ tail.length / (1 * Real.sqrt (j + 1 : ℝ)) := by gcongr
                _ = (2 : ℝ) ^ tail.length * (1 / Real.sqrt (j + 1 : ℝ)) := by ring)
        _ = (2 : ℝ) ^ tail.length * ∑ j ∈ Finset.range q, 1 / Real.sqrt (j + 1 : ℝ) :=
            (Finset.mul_sum ..).symm
        _ ≤ (2 : ℝ) ^ tail.length * (2 * Real.sqrt (q + 1 : ℝ)) := by
            gcongr; exact sum_one_div_sqrt_range_le q
        _ = (2 : ℝ) ^ (tail.length + 1) * Real.sqrt (q + 1 : ℝ) := by ring
    have hqN : (q + 1 : ℝ) ≤ ((q * N + a : ℕ) : ℝ) := by exact_mod_cast (by nlinarith : q + 1 ≤ _)
    have hpos : (0 : ℝ) < q + 1 := by positivity
    have hsq_ne : Real.sqrt (q + 1 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
    have hinv : 1 / (((q * N + a : ℕ) : ℝ) ^ k₁) ≤ 1 / ((q + 1 : ℝ) ^ k₁) :=
      one_div_le_one_div_of_le (by positivity) (by gcongr)
    calc (1 / (((q * N + a : ℕ) : ℝ) ^ k₁)) *
            ∑ j ∈ Finset.range q, tLogShiftCoeff N a (k₂ :: tail) j
        ≤ (1 / ((q + 1 : ℝ) ^ k₁)) * ((2 : ℝ) ^ (tail.length + 1) * Real.sqrt (q + 1 : ℝ)) :=
          mul_le_mul hinv hsum (Finset.sum_nonneg fun _ _ ↦ tLogShiftCoeff_nonneg ..)
            (by positivity)
      _ = (2 : ℝ) ^ (tail.length + 1) * Real.sqrt (q + 1 : ℝ) /
            ((q + 1 : ℝ) ^ (k₁ - 1) * (Real.sqrt (q + 1 : ℝ) * Real.sqrt (q + 1 : ℝ))) := by
          rw [Real.mul_self_sqrt hpos.le, ← pow_succ, Nat.sub_add_cancel hk₁]; ring
      _ = (2 : ℝ) ^ (tail.length + 1) / (((q + 1 : ℝ) ^ (k₁ - 1)) * Real.sqrt (q + 1 : ℝ)) := by
          field_simp [hsq_ne]

private abbrev BoundedStrictAnti (r q : ℕ) : Type := {m : Fin r → Fin q // StrictAnti m}

private def boundedStrictAntiZeroEquiv (q : ℕ) : BoundedStrictAnti 0 q ≃ Unit where
  toFun _ := ()
  invFun _ := ⟨Fin.elim0, fun i ↦ i.elim0⟩
  left_inv _ := Subtype.ext (funext fun i ↦ i.elim0)
  right_inv _ := rfl

private def boundedStrictAntiSuccEquiv (r q : ℕ) :
    BoundedStrictAnti (r + 1) q ≃ Σ j : Fin q, BoundedStrictAnti r j.val where
  toFun m := ⟨m.1 0, ⟨fun i ↦ ⟨(m.1 i.succ).val, m.2 (Fin.succ_pos i)⟩,
    fun _ _ hij ↦ m.2 (Fin.succ_lt_succ_iff.mpr hij)⟩⟩
  invFun p := ⟨Fin.cons p.1 (fun i ↦ ⟨(p.2.1 i).val, lt_trans (p.2.1 i).2 p.1.2⟩), by
    intro i j hij
    cases i using Fin.cases with
    | zero => cases j using Fin.cases with
      | zero => exact (lt_irrefl _ hij).elim
      | succ j' => exact (p.2.1 j').2
    | succ i' => cases j using Fin.cases with
      | zero => exact (not_lt_of_ge (Fin.zero_le i'.succ) hij).elim
      | succ j' => exact p.2.2 (Fin.succ_lt_succ_iff.mp hij)⟩
  left_inv m := Subtype.ext (funext fun i ↦ by cases i using Fin.cases <;> rfl)
  right_inv p := by rcases p with ⟨j, m⟩; exact Sigma.ext rfl (heq_of_eq (Subtype.ext rfl))

private def strictAntiSuccEquiv (r : ℕ) :
    {m : Fin (r + 1) → ℕ // StrictAnti m} ≃ Σ q : ℕ, BoundedStrictAnti r q where
  toFun m := ⟨m.1 0, ⟨fun i ↦ ⟨m.1 i.succ, m.2 (Fin.succ_pos i)⟩,
    fun _ _ hij ↦ m.2 (Fin.succ_lt_succ_iff.mpr hij)⟩⟩
  invFun p := ⟨Fin.cons p.1 (fun i ↦ (p.2.1 i).val), by
    intro i j hij
    cases i using Fin.cases with
    | zero => cases j using Fin.cases with
      | zero => exact (lt_irrefl _ hij).elim
      | succ j' => exact (p.2.1 j').2
    | succ i' => cases j using Fin.cases with
      | zero => exact (not_lt_of_ge (Fin.zero_le i'.succ) hij).elim
      | succ j' => exact p.2.2 (Fin.succ_lt_succ_iff.mp hij)⟩
  left_inv m := Subtype.ext (funext fun i ↦ by cases i using Fin.cases <;> rfl)
  right_inv p := by rcases p with ⟨q, m⟩; exact Sigma.ext rfl (heq_of_eq (Subtype.ext rfl))

private lemma tLogShiftCoeff_eq_sum_bounded (N a k₁ : ℕ) (rest : List ℕ) (q : ℕ) :
    tLogShiftCoeff N a (k₁ :: rest) q =
      (1 / (((q * N + a : ℕ) : ℝ) ^ k₁)) *
        ∑ m : BoundedStrictAnti rest.length q,
          ∏ i : Fin rest.length, 1 / ((((m.1 i : ℕ) * N + a : ℕ) : ℝ) ^ rest[i]) := by
  induction rest generalizing k₁ q with
  | nil =>
    rw [tLogShiftCoeff_singleton]
    let g : BoundedStrictAnti 0 q → ℝ := fun m ↦
      ∏ i : Fin 0, 1 / ((((m.1 i : ℕ) * N + a : ℕ) : ℝ) ^ ([][i]))
    change _ = _ * ∑ m : BoundedStrictAnti 0 q, g m
    rw [← (boundedStrictAntiZeroEquiv q).symm.sum_comp g]; simp [g]
  | cons k₂ tail ih =>
    rw [tLogShiftCoeff_cons_cons]
    let g : BoundedStrictAnti (tail.length + 1) q → ℝ := fun m ↦
      ∏ i : Fin (tail.length + 1), 1 / ((((m.1 i : ℕ) * N + a : ℕ) : ℝ) ^ (k₂ :: tail)[i])
    change _ = _ * ∑ m : BoundedStrictAnti (tail.length + 1) q, g m
    rw [← (boundedStrictAntiSuccEquiv tail.length q).symm.sum_comp g, Fintype.sum_sigma]
    congr 1; rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [ih k₂ j.val, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    simp only [g, Fin.prod_univ_succ]; rfl

private lemma natMod_reconstruct {N a : ℕ} (ha1 : 1 ≤ a) (haN : a ≤ N) {m : ℕ}
    (hm : 0 < m ∧ m ≡ a [MOD N]) : ((m - a) / N) * N + a = m := by
  have h1 := congrArg Subtype.val ((natModOrderIso ha1 haN).apply_symm_apply ⟨m, hm⟩)
  rw [natModOrderIso_apply] at h1
  have h2 : (natModOrderIso ha1 haN).symm ⟨m, hm⟩ = (m - a) / N := by
    have hN : 0 < N := by omega
    have := congrArg (fun x ↦ (x - a) / N) h1
    simpa [Nat.mul_div_cancel _ hN] using this
  rwa [← h2]

private lemma summable_and_tsum_strictAnti_complex {N a k₁ : ℕ} (ha1 : 1 ≤ a) (haN : a ≤ N)
    (rest : List ℕ) (f : ℕ → ℂ)
    (hf : Summable (fun q : ℕ ↦ ‖f q‖ * tLogShiftCoeff N a (k₁ :: rest) q)) :
    Summable (fun m : {m : Fin (k₁ :: rest).length → ℕ //
        StrictAnti m ∧ ∀ i, 0 < m i ∧ m i ≡ a [MOD N]} ↦
      f ((m.1 0 - a) / N) / ∏ i : Fin (k₁ :: rest).length,
        ((m.1 i : ℂ) ^ (k₁ :: rest)[i])) ∧
    (∑' m : {m : Fin (k₁ :: rest).length → ℕ //
        StrictAnti m ∧ ∀ i, 0 < m i ∧ m i ≡ a [MOD N]},
      f ((m.1 0 - a) / N) / ∏ i : Fin (k₁ :: rest).length,
        ((m.1 i : ℂ) ^ (k₁ :: rest)[i])) =
      ∑' q : ℕ, (tLogShiftCoeff N a (k₁ :: rest) q : ℂ) * f q := by
  let e := (strictAntiSuccEquiv rest.length).symm.trans
    (strictAntiModEquiv ha1 haN (rest.length + 1))
  let G : {m : Fin (rest.length + 1) → ℕ //
      StrictAnti m ∧ ∀ i, 0 < m i ∧ m i ≡ a [MOD N]} → ℂ := fun m ↦
    f ((m.1 0 - a) / N) / ∏ i : Fin (rest.length + 1), ((m.1 i : ℂ) ^ (k₁ :: rest)[i])
  have hGe : ∀ p : Σ q : ℕ, BoundedStrictAnti rest.length q,
      G (e p) = f p.1 * ((1 / (((p.1 * N + a : ℕ) : ℂ) ^ k₁)) *
        ∏ i : Fin rest.length, (1 / ((((p.2.1 i : ℕ) * N + a : ℕ) : ℂ) ^ rest[i]))) := by
    rintro ⟨q, m⟩
    have hq0 : (q * N + a - a) / N = q := by
      rw [Nat.add_sub_cancel]; exact Nat.mul_div_cancel q (by omega)
    simp only [G, e, Equiv.trans_apply, strictAntiModEquiv_apply, strictAntiSuccEquiv,
      Equiv.coe_fn_symm_mk, Fin.cons_zero, hq0]
    rw [Fin.prod_univ_succ (fun i : Fin (rest.length + 1) ↦
      (((Fin.cons (α := fun _ ↦ ℕ) q (fun j ↦ (m.1 j : ℕ)) i * N + a : ℕ) : ℂ) ^
        (k₁ :: rest)[i]))]
    simp only [Fin.cons_zero, Fin.cons_succ, Fin.getElem_fin, Fin.val_zero, Fin.val_succ,
      List.getElem_cons_zero, List.getElem_cons_succ, Finset.prod_div_distrib,
      Finset.prod_const_one]; ring
  have hnorm_sum : ∀ q : ℕ, (∑' m : BoundedStrictAnti rest.length q, ‖G (e ⟨q, m⟩)‖) =
      ‖f q‖ * tLogShiftCoeff N a (k₁ :: rest) q := fun q ↦ by
    rw [tsum_fintype, tLogShiftCoeff_eq_sum_bounded, ← mul_assoc, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [hGe ⟨q, m⟩, norm_mul, norm_mul, norm_div, norm_one, norm_pow, Complex.norm_natCast,
      norm_prod]
    simp only [norm_div, norm_one, norm_pow, Complex.norm_natCast, mul_assoc]
  have hsum_e : Summable (fun p ↦ G (e p)) :=
    ((summable_sigma_of_nonneg (fun _ ↦ norm_nonneg _)).mpr
      ⟨fun _ ↦ (hasSum_fintype _).summable, by simpa only [hnorm_sum] using hf⟩).of_norm
  refine ⟨e.summable_iff.mp hsum_e, ?_⟩
  change ∑' m, G m = _
  rw [← e.tsum_eq G, hsum_e.tsum_sigma' (fun _ ↦ (hasSum_fintype _).summable)]
  refine tsum_congr fun q ↦ ?_
  rw [tsum_fintype, tLogShiftCoeff_eq_sum_bounded]
  push_cast; rw [mul_comm, Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun m _ ↦ by rw [hGe ⟨q, m⟩]; push_cast; rfl

private lemma summable_tLogShiftCoeff_of_admissible {N a : ℕ} (ha1 : 1 ≤ a) (haN : a ≤ N)
    {k₁ : ℕ} {rest : List ℕ} (hk : IsAdmissible (k₁ :: rest)) :
    Summable (fun q : ℕ ↦ tLogShiftCoeff N a (k₁ :: rest) q) := by
  rw [isAdmissible_cons] at hk
  refine Summable.of_nonneg_of_le (tLogShiftCoeff_nonneg N a _) (fun q ↦ ?_)
    (summable_one_div_succ_mul_sqrt.mul_left ((2 : ℝ) ^ rest.length))
  have hpow : (q + 1 : ℝ) ≤ (q + 1 : ℝ) ^ (k₁ - 1) := by
    simpa only [pow_one] using
      pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) q]) (by omega : 1 ≤ k₁ - 1)
  calc tLogShiftCoeff N a (k₁ :: rest) q
      ≤ (2 : ℝ) ^ rest.length / (((q + 1 : ℝ) ^ (k₁ - 1)) * Real.sqrt (q + 1 : ℝ)) :=
        tLogShiftCoeff_le ha1 haN (by omega) hk.2 q
    _ ≤ (2 : ℝ) ^ rest.length / ((q + 1 : ℝ) * Real.sqrt (q + 1 : ℝ)) := by gcongr
    _ = (2 : ℝ) ^ rest.length * (1 / ((q + 1 : ℝ) * Real.sqrt (q + 1 : ℝ))) := by ring

/-- Summability of the defining series of `multipleTValue` for admissible indices. -/
theorem summable_multipleTValue_term {N a : ℕ} (ha1 : 1 ≤ a) (haN : a ≤ N)
    {k : List ℕ} (hk : IsAdmissible k) :
    Summable (fun m : {m : Fin k.length → ℕ // StrictAnti m ∧ ∀ i, 0 < m i ∧ m i ≡ a [MOD N]} ↦
      ∏ i : Fin k.length, 1 / ((m.1 i : ℝ) ^ k[i])) := by
  cases k with
  | nil => exact (isAdmissible_nil hk).elim
  | cons k₁ rest =>
    have hc := (summable_and_tsum_strictAnti_complex ha1 haN rest (fun _ ↦ (1 : ℂ)) (by
      simpa using summable_tLogShiftCoeff_of_admissible ha1 haN hk)).1
    refine (hc.map Complex.reCLM Complex.reCLM.continuous).congr fun m ↦ ?_
    have hcast : (1 : ℂ) / ∏ i : Fin (k₁ :: rest).length, ((m.1 i : ℂ) ^ (k₁ :: rest)[i]) =
        ((∏ i : Fin (k₁ :: rest).length, 1 / ((m.1 i : ℝ) ^ (k₁ :: rest)[i]) : ℝ) : ℂ) := by
      push_cast; simp
    change (1 / ∏ i : Fin (k₁ :: rest).length, ((m.1 i : ℂ) ^ (k₁ :: rest)[i])).re = _
    rw [hcast, Complex.ofReal_re]

/-- Series expansion of `multipleTValue` in terms of `tLogShiftCoeff` for admissible indices. -/
theorem multipleTValue_eq_tsum_shiftCoeff {N a : ℕ} (ha1 : 1 ≤ a) (haN : a ≤ N)
    {k : List ℕ} (hk : IsAdmissible k) :
    multipleTValue N a k = ∑' q : ℕ, tLogShiftCoeff N a k q := by
  cases k with
  | nil => exact (isAdmissible_nil hk).elim
  | cons k₁ rest =>
    have hsum_r := summable_multipleTValue_term ha1 haN hk
    have hsum_q := summable_tLogShiftCoeff_of_admissible ha1 haN hk
    have hc := (summable_and_tsum_strictAnti_complex ha1 haN rest (fun _ ↦ (1 : ℂ)) (by
      simpa using hsum_q)).2
    apply Complex.ofReal_injective
    rw [multipleTValue_def,
      ← Complex.ofRealCLM_apply, ← Complex.ofRealCLM_apply,
      ← (hsum_r.hasSum.map Complex.ofRealCLM Complex.ofRealCLM.continuous).tsum_eq,
      ← (hsum_q.hasSum.map Complex.ofRealCLM Complex.ofRealCLM.continuous).tsum_eq]
    convert hc using 1
    · refine tsum_congr fun m ↦ ?_
      change ((∏ i : Fin (k₁ :: rest).length, 1 / ((m.1 i : ℝ) ^ (k₁ :: rest)[i]) : ℝ) : ℂ) = _
      push_cast; simp
    · exact tsum_congr fun q ↦ by simp

private lemma summable_mul_tLogShiftCoeff_pow {N a k₁ : ℕ} (ha1 : 1 ≤ a) (haN : a ≤ N)
    {rest : List ℕ} (hk : IsIndex (k₁ :: rest)) {z : ℂ} (hz : ‖z‖ < 1) :
    Summable (fun q : ℕ ↦ ‖z ^ (q * N + a)‖ * tLogShiftCoeff N a (k₁ :: rest) q) := by
  rw [isIndex_cons] at hk
  refine Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg (norm_nonneg _) (tLogShiftCoeff_nonneg ..))
    (fun q ↦ ?_) ((summable_geometric_of_lt_one (norm_nonneg z) hz).mul_left
      ((2 : ℝ) ^ rest.length))
  have hzp : ‖z ^ (q * N + a)‖ ≤ ‖z‖ ^ q := by
    rw [norm_pow]; exact pow_le_pow_of_le_one (norm_nonneg z) hz.le (by nlinarith)
  have hden : (1 : ℝ) ≤ (q + 1 : ℝ) ^ (k₁ - 1) * Real.sqrt (q + 1 : ℝ) :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) q]))
      (Real.one_le_sqrt.mpr (by linarith [Nat.cast_nonneg (α := ℝ) q]))
  have hcoeff : tLogShiftCoeff N a (k₁ :: rest) q ≤ (2 : ℝ) ^ rest.length :=
    (tLogShiftCoeff_le ha1 haN hk.1 hk.2 q).trans (by
      simpa only [div_one] using div_le_div_of_nonneg_left (by positivity) zero_lt_one hden)
  calc ‖z ^ (q * N + a)‖ * tLogShiftCoeff N a (k₁ :: rest) q
      ≤ ‖z‖ ^ q * (2 : ℝ) ^ rest.length :=
        mul_le_mul hzp hcoeff (tLogShiftCoeff_nonneg ..) (by positivity)
    _ = (2 : ℝ) ^ rest.length * ‖z‖ ^ q := mul_comm _ _

private lemma summable_mul_tLogShiftCoeff_pow_admissible {N a k₁ : ℕ} (ha1 : 1 ≤ a) (haN : a ≤ N)
    {rest : List ℕ} (hk : IsAdmissible (k₁ :: rest)) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    Summable (fun q : ℕ ↦ ‖z ^ (q * N + a)‖ * tLogShiftCoeff N a (k₁ :: rest) q) :=
  Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg (norm_nonneg _) (tLogShiftCoeff_nonneg ..))
    (fun q ↦ by
      calc ‖z ^ (q * N + a)‖ * tLogShiftCoeff N a (k₁ :: rest) q
          ≤ 1 * tLogShiftCoeff N a (k₁ :: rest) q :=
            mul_le_mul_of_nonneg_right (by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg z) hz)
              (tLogShiftCoeff_nonneg ..)
        _ = tLogShiftCoeff N a (k₁ :: rest) q := one_mul _)
    (summable_tLogShiftCoeff_of_admissible ha1 haN hk)

/-- Summability of the defining series of `multipleTLog` on the open unit disk `‖z‖ < 1`. -/
theorem summable_multipleTLog_term {N a : ℕ} (ha1 : 1 ≤ a) (haN : a ≤ N)
    {k₁ : ℕ} {rest : List ℕ} (hk : IsIndex (k₁ :: rest)) {z : ℂ} (hz : ‖z‖ < 1) :
    Summable (fun m : {m : Fin (k₁ :: rest).length → ℕ //
        StrictAnti m ∧ ∀ i, 0 < m i ∧ m i ≡ a [MOD N]} ↦
      z ^ m.1 0 / ∏ i : Fin (k₁ :: rest).length, ((m.1 i : ℂ) ^ (k₁ :: rest)[i])) :=
  (summable_and_tsum_strictAnti_complex ha1 haN rest (fun q ↦ z ^ (q * N + a))
    (summable_mul_tLogShiftCoeff_pow ha1 haN hk hz)).1.congr
      fun m ↦ by rw [natMod_reconstruct ha1 haN (m.2.2 0)]

/-- Summability of the defining series of `multipleTLog` on `‖z‖ ≤ 1` for admissible indices. -/
theorem summable_multipleTLog_term_of_admissible {N a : ℕ} (ha1 : 1 ≤ a) (haN : a ≤ N)
    {k₁ : ℕ} {rest : List ℕ} (hk : IsAdmissible (k₁ :: rest)) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    Summable (fun m : {m : Fin (k₁ :: rest).length → ℕ //
        StrictAnti m ∧ ∀ i, 0 < m i ∧ m i ≡ a [MOD N]} ↦
      z ^ m.1 0 / ∏ i : Fin (k₁ :: rest).length, ((m.1 i : ℂ) ^ (k₁ :: rest)[i])) :=
  (summable_and_tsum_strictAnti_complex ha1 haN rest (fun q ↦ z ^ (q * N + a))
    (summable_mul_tLogShiftCoeff_pow_admissible ha1 haN hk hz)).1.congr
      fun m ↦ by rw [natMod_reconstruct ha1 haN (m.2.2 0)]

/-- $z$-series expansion of `multipleTLog` on the open unit disk `‖z‖ < 1`. -/
theorem multipleTLog_eq_tsum_shiftCoeff {N a : ℕ} (ha1 : 1 ≤ a) (haN : a ≤ N)
    {k₁ : ℕ} {rest : List ℕ} (hk : IsIndex (k₁ :: rest)) {z : ℂ} (hz : ‖z‖ < 1) :
    multipleTLog N a (k₁ :: rest) z =
      ∑' q : ℕ, (tLogShiftCoeff N a (k₁ :: rest) q : ℂ) * z ^ (q * N + a) := by
  rw [multipleTLog_cons, ← (summable_and_tsum_strictAnti_complex ha1 haN rest
    (fun q ↦ z ^ (q * N + a)) (summable_mul_tLogShiftCoeff_pow ha1 haN hk hz)).2]
  exact tsum_congr fun m ↦ by rw [natMod_reconstruct ha1 haN (m.2.2 0)]

/-- $z$-series expansion of `multipleTLog` on `‖z‖ ≤ 1` for admissible indices. -/
theorem multipleTLog_eq_tsum_shiftCoeff_of_admissible {N a : ℕ} (ha1 : 1 ≤ a) (haN : a ≤ N)
    {k₁ : ℕ} {rest : List ℕ} (hk : IsAdmissible (k₁ :: rest)) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    multipleTLog N a (k₁ :: rest) z =
      ∑' q : ℕ, (tLogShiftCoeff N a (k₁ :: rest) q : ℂ) * z ^ (q * N + a) := by
  rw [multipleTLog_cons, ← (summable_and_tsum_strictAnti_complex ha1 haN rest
    (fun q ↦ z ^ (q * N + a)) (summable_mul_tLogShiftCoeff_pow_admissible ha1 haN hk hz)).2]
  exact tsum_congr fun m ↦ by rw [natMod_reconstruct ha1 haN (m.2.2 0)]

/-- Evaluation at $z = 1$: $\mathcal{L}_{N,a}(\mathbf{k}; 1) = t_{N,a}(\mathbf{k})$ for admissible
indices. -/
theorem multipleTLog_one {N a : ℕ} (ha1 : 1 ≤ a) (haN : a ≤ N)
    {k : List ℕ} (hk : IsAdmissible k) :
    multipleTLog N a k 1 = (multipleTValue N a k : ℂ) := by
  cases k with
  | nil => exact (isAdmissible_nil hk).elim
  | cons k₁ rest =>
    rw [multipleTLog_eq_tsum_shiftCoeff_of_admissible ha1 haN hk (by simp),
      multipleTValue_eq_tsum_shiftCoeff ha1 haN hk, ← Complex.ofRealCLM_apply]
    have hsum := summable_tLogShiftCoeff_of_admissible ha1 haN hk
    rw [← (hsum.hasSum.map Complex.ofRealCLM Complex.ofRealCLM.continuous).tsum_eq]
    exact tsum_congr fun q ↦ by simp

/-- Evaluation at $z = 1$: $\mathcal{L}_{N,a}^r(\mathbf{k}; 1) = t_{N,a}^r(\mathbf{k})$ for
admissible indices. -/
theorem interpolatedMultipleTLog_one {N a : ℕ} (ha1 : 1 ≤ a) (haN : a ≤ N) (r : ℂ)
    {k : List ℕ} (hk : IsAdmissible k) :
    interpolatedMultipleTLog N a r k 1 = interpolatedMultipleTValue N a r k := by
  rw [interpolatedMultipleTLog_def, interpolatedMultipleTValue_def]
  congr 1; apply List.map_congr_left; intro p hp
  rw [multipleTLog_one ha1 haN (isAdmissible_of_mem_mergeChoices hk hp), Complex.coe_algebraMap]

private noncomputable def tStarShiftCoeff (N a : ℕ) : List ℕ → ℕ → ℝ
  | [], _ => 0
  | [k₁], q => 1 / (((q * N + a : ℕ) : ℝ) ^ k₁)
  | k₁ :: k₂ :: rest, q =>
    (1 / (((q * N + a : ℕ) : ℝ) ^ k₁)) *
      ∑ j ∈ Finset.range (q + 1), tStarShiftCoeff N a (k₂ :: rest) j

private lemma tStarShiftCoeff_eq_sum_bounded (N a k₁ : ℕ) (rest : List ℕ) (q : ℕ) :
    tStarShiftCoeff N a (k₁ :: rest) q =
      (1 / (((q * N + a : ℕ) : ℝ) ^ k₁)) *
        ∑ m : MultipleZeta.BoundedAntitone rest.length q,
          ∏ i : Fin rest.length, 1 / ((((m.1 i : ℕ) * N + a : ℕ) : ℝ) ^ rest[i]) := by
  induction rest generalizing k₁ q with
  | nil =>
    simp only [tStarShiftCoeff]
    let g : MultipleZeta.BoundedAntitone 0 q → ℝ := fun m ↦
      ∏ i : Fin 0, 1 / ((((m.1 i : ℕ) * N + a : ℕ) : ℝ) ^ ([][i]))
    change _ = _ * ∑ m : MultipleZeta.BoundedAntitone 0 q, g m
    rw [← (MultipleZeta.boundedAntitoneZeroEquiv q).symm.sum_comp g]; simp [g]
  | cons k₂ tail ih =>
    simp only [tStarShiftCoeff]
    let g : MultipleZeta.BoundedAntitone (tail.length + 1) q → ℝ := fun m ↦
      ∏ i : Fin (tail.length + 1), 1 / ((((m.1 i : ℕ) * N + a : ℕ) : ℝ) ^ (k₂ :: tail)[i])
    change _ = _ * ∑ m : MultipleZeta.BoundedAntitone (tail.length + 1) q, g m
    rw [← (MultipleZeta.boundedAntitoneSuccEquiv tail.length q).symm.sum_comp g, Fintype.sum_sigma]
    congr 1; rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [ih k₂ j.val, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    simp only [g, Fin.prod_univ_succ]; rfl

private lemma list_sum_finset_sum {α : Type*} (l : List α) (s : Finset ℕ) (f : α → ℕ → ℝ) :
    (l.map fun x ↦ ∑ j ∈ s, f x j).sum = ∑ j ∈ s, (l.map fun x ↦ f x j).sum := by
  induction l with
  | nil => simp
  | cons x xs ih => simp [ih, Finset.sum_add_distrib]

private lemma tStarShiftCoeff_eq_sum_mergeChoices (N a : ℕ) (k : List ℕ) (q : ℕ) :
    tStarShiftCoeff N a k q = ((mergeChoices k).map fun p ↦ tLogShiftCoeff N a p q).sum := by
  cases k with
  | nil => simp [tStarShiftCoeff]
  | cons k₁ rest =>
    cases rest with
    | nil => simp [tStarShiftCoeff]
    | cons k₂ tail =>
      have hmerge : (1 / (((q * N + a : ℕ) : ℝ) ^ k₁)) *
          tStarShiftCoeff N a (k₂ :: tail) q = tStarShiftCoeff N a ((k₁ + k₂) :: tail) q := by
        cases tail with
        | nil => simp only [tStarShiftCoeff, pow_add, one_div, mul_inv]
        | cons k₃ tail' => simp only [tStarShiftCoeff, pow_add, one_div, mul_inv, mul_assoc]
      have hsplit : tStarShiftCoeff N a (k₁ :: k₂ :: tail) q =
          (1 / (((q * N + a : ℕ) : ℝ) ^ k₁)) *
            (∑ j ∈ Finset.range q, tStarShiftCoeff N a (k₂ :: tail) j) +
            tStarShiftCoeff N a ((k₁ + k₂) :: tail) q := by
        simp only [tStarShiftCoeff, Finset.sum_range_succ, mul_add, hmerge]
      have hih_m := tStarShiftCoeff_eq_sum_mergeChoices N a ((k₁ + k₂) :: tail) q
      rw [hsplit, mergeChoices_cons_cons, List.map_append, List.sum_append, ← hih_m]
      congr 1
      have hleft : (((mergeChoices (k₂ :: tail)).map (k₁ :: ·)).map fun p ↦
            tLogShiftCoeff N a p q).sum =
          (1 / (((q * N + a : ℕ) : ℝ) ^ k₁)) *
            ((mergeChoices (k₂ :: tail)).map fun p ↦
              ∑ j ∈ Finset.range q, tLogShiftCoeff N a p j).sum := by
        rw [List.map_map, ← List.sum_map_mul_left]
        congr 1; apply List.map_congr_left; intro p hp
        cases p with
        | nil => exact (ne_nil_of_mem_mergeChoices (List.cons_ne_nil k₂ tail) hp rfl).elim
        | cons p₁ ps => rfl
      rw [hleft, list_sum_finset_sum]
      congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
      exact tStarShiftCoeff_eq_sum_mergeChoices N a (k₂ :: tail) j
termination_by k.length

private lemma summable_list_map {α β G : Type*} [AddCommMonoid G] [TopologicalSpace G]
    [ContinuousAdd G] (l : List α) (f : α → β → G) (hf : ∀ x ∈ l, Summable (f x)) :
    Summable (fun b : β ↦ (l.map fun x ↦ f x b).sum) := by
  induction l with
  | nil => simp [summable_zero]
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (hf x (by simp)).add (ih fun y hy ↦ hf y (by simp [hy]))

private lemma tsum_list_map {α β G : Type*} [AddCommMonoid G] [TopologicalSpace G]
    [ContinuousAdd G] [T2Space G] (l : List α) (f : α → β → G)
    (hf : ∀ x ∈ l, Summable (f x)) :
    (∑' b : β, (l.map fun x ↦ f x b).sum) = (l.map fun x ↦ ∑' b : β, f x b).sum := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [(hf x (by simp)).tsum_add (summable_list_map xs f (fun y hy ↦ hf y (by simp [hy]))),
      ih fun y hy ↦ hf y (by simp [hy])]

/-- Specialization at $r = 1$: $t_{N,a}^1(\mathbf{k}) = t_{N,a}^\star(\mathbf{k})$ for admissible
indices over any commutative $\mathbb{R}$-algebra. -/
theorem interpolatedMultipleTValue_one {N a : ℕ} (ha1 : 1 ≤ a) (haN : a ≤ N)
    {R : Type*} [CommSemiring R] [Algebra ℝ R] {k : List ℕ} (hk : IsAdmissible k) :
    interpolatedMultipleTValue N a (1 : R) k = algebraMap ℝ R (multipleTStarValue N a k) := by
  have hreal : interpolatedMultipleTValue N a (1 : ℝ) k = multipleTStarValue N a k := by
    cases k with
    | nil => exact (isAdmissible_nil hk).elim
    | cons k₁ rest =>
      have hmem : ∀ p ∈ mergeChoices (k₁ :: rest), Summable (tLogShiftCoeff N a p) :=
        fun p hp ↦ by
          have hpa := isAdmissible_of_mem_mergeChoices hk hp
          cases p with
          | nil => exact (isAdmissible_nil hpa).elim
          | cons p₁ ps => exact summable_tLogShiftCoeff_of_admissible ha1 haN hpa
      have hstar : multipleTStarValue N a (k₁ :: rest) =
          ∑' q : ℕ, tStarShiftCoeff N a (k₁ :: rest) q := by
        rw [multipleTStarValue_eq_tsum_shift ha1 haN (k₁ :: rest)]
        let e := (MultipleZeta.antitoneSuccEquiv rest.length).symm
        let F : {q : Fin (rest.length + 1) → ℕ // Antitone q} → ℝ := fun q ↦
          ∏ i : Fin (rest.length + 1), 1 / (((q.1 i * N + a : ℕ) : ℝ) ^ (k₁ :: rest)[i])
        change ∑' q, F q = _
        have hsum_q : Summable (fun q : ℕ ↦ tStarShiftCoeff N a (k₁ :: rest) q) := by
          simp_rw [tStarShiftCoeff_eq_sum_mergeChoices]
          exact summable_list_map _ (fun p q ↦ tLogShiftCoeff N a p q) hmem
        have hfiber : ∀ q : ℕ, (∑' m : MultipleZeta.BoundedAntitone rest.length q, F (e ⟨q, m⟩)) =
            tStarShiftCoeff N a (k₁ :: rest) q := fun q ↦ by
          rw [tsum_fintype, tStarShiftCoeff_eq_sum_bounded, Finset.mul_sum]
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          simp only [F, e, Fin.prod_univ_succ,
            MultipleZeta.antitoneSuccEquiv_symm_apply_zero,
            MultipleZeta.antitoneSuccEquiv_symm_apply_succ]; rfl
        have hsum_sig : Summable (fun p : Σ q : ℕ, MultipleZeta.BoundedAntitone rest.length q ↦
            F (e p)) := by
          rw [summable_sigma_of_nonneg (fun _ ↦ Finset.prod_nonneg fun _ _ ↦ by positivity)]
          exact ⟨fun _ ↦ (hasSum_fintype _).summable, hsum_q.congr fun q ↦ (hfiber q).symm⟩
        rw [← e.tsum_eq F, hsum_sig.tsum_sigma' (fun _ ↦ (hasSum_fintype _).summable)]
        exact tsum_congr hfiber
      rw [hstar]; simp_rw [tStarShiftCoeff_eq_sum_mergeChoices]
      rw [tsum_list_map _ (fun p q ↦ tLogShiftCoeff N a p q) hmem, interpolatedMultipleTValue_def]
      congr 1; apply List.map_congr_left; intro p hp
      simp [multipleTValue_eq_tsum_shiftCoeff ha1 haN (isAdmissible_of_mem_mergeChoices hk hp)]
  rw [← hreal]
  simpa only [Algebra.ofId_apply, map_one] using
    (map_interpolatedMultipleTValue (Algebra.ofId ℝ R) N a (1 : ℝ) k).symm

/-! ### 2. Interpolated Shift Coefficients and Generating-Function Power Series -/

/-- Nested finite coefficient of $z^{qN + a}$ in $\mathcal{L}_{N,a}^r(\mathbf{k}; z)$. -/
noncomputable def interpTLogShiftCoeff (N a : ℕ) (r : ℂ) (k : List ℕ) (q : ℕ) : ℂ :=
  ((mergeChoices k).map fun p ↦
    r ^ (k.length - p.length) * (tLogShiftCoeff N a p q : ℂ)).sum

/-- Definitional expansion of `interpTLogShiftCoeff`. -/
theorem interpTLogShiftCoeff_def (N a : ℕ) (r : ℂ) (k : List ℕ) (q : ℕ) :
    interpTLogShiftCoeff N a r k q =
      ((mergeChoices k).map fun p ↦
        r ^ (k.length - p.length) * (tLogShiftCoeff N a p q : ℂ)).sum := by rfl

@[simp] theorem interpTLogShiftCoeff_nil (N a : ℕ) (r : ℂ) (q : ℕ) :
    interpTLogShiftCoeff N a r [] q = 0 := by simp [interpTLogShiftCoeff_def]

@[simp] theorem interpTLogShiftCoeff_singleton (N a : ℕ) (r : ℂ) (k₁ q : ℕ) :
    interpTLogShiftCoeff N a r [k₁] q = (tLogShiftCoeff N a [k₁] q : ℂ) := by
  simp [interpTLogShiftCoeff_def]

private lemma head_le_of_mem_mergeChoices {k₁ : ℕ} {rest p : List ℕ}
    (hp : p ∈ mergeChoices (k₁ :: rest)) : ∃ p₁ ps, p = p₁ :: ps ∧ k₁ ≤ p₁ := by
  cases rest with
  | nil =>
    rw [mergeChoices_singleton, List.mem_singleton] at hp; subst hp; exact ⟨k₁, [], rfl, le_rfl⟩
  | cons k₂ tail =>
    rw [mergeChoices_cons_cons, List.mem_append, List.mem_map] at hp
    rcases hp with ⟨q, _, rfl⟩ | hp
    · exact ⟨k₁, q, rfl, le_rfl⟩
    · rcases head_le_of_mem_mergeChoices hp with ⟨p₁, ps, rfl, hle⟩; exact ⟨p₁, ps, rfl, by omega⟩
termination_by rest.length

private lemma sum_mergeChoices_weight (r : ℂ) (k₁ : ℕ) (rest : List ℕ) :
    ((mergeChoices (k₁ :: rest)).map fun p ↦
      ‖r‖ ^ ((k₁ :: rest).length - p.length) * (2 : ℝ) ^ (p.length - 1)).sum =
      (2 + ‖r‖) ^ rest.length := by
  cases rest with
  | nil => simp
  | cons k₂ tail =>
    rw [mergeChoices_cons_cons, List.map_append, List.sum_append]
    have hih1 := sum_mergeChoices_weight r k₂ tail
    have hih2 := sum_mergeChoices_weight r (k₁ + k₂) tail
    have h1 : (((mergeChoices (k₂ :: tail)).map (k₁ :: ·)).map fun p ↦
        ‖r‖ ^ ((k₁ :: k₂ :: tail).length - p.length) * (2 : ℝ) ^ (p.length - 1)).sum =
        2 * (2 + ‖r‖) ^ tail.length := by
      rw [← hih1, ← List.sum_map_mul_left, List.map_map]
      congr 1; apply List.map_congr_left; intro q hq
      have hpos : 1 ≤ q.length :=
        List.length_pos_of_ne_nil (ne_nil_of_mem_mergeChoices (List.cons_ne_nil k₂ tail) hq)
      simp only [Function.comp_apply, List.length_cons, Nat.add_sub_add_right, Nat.add_sub_cancel]
      have h2q : (2 : ℝ) ^ q.length = 2 * (2 : ℝ) ^ (q.length - 1) := by
        rw [← pow_succ', Nat.sub_add_cancel hpos]
      rw [h2q]; ring
    have h2 : ((mergeChoices ((k₁ + k₂) :: tail)).map fun p ↦
        ‖r‖ ^ ((k₁ :: k₂ :: tail).length - p.length) * (2 : ℝ) ^ (p.length - 1)).sum =
        ‖r‖ * (2 + ‖r‖) ^ tail.length := by
      rw [← hih2, ← List.sum_map_mul_left]
      congr 1; apply List.map_congr_left; intro p hp
      have hle := length_le_of_mem_mergeChoices hp
      simp only [List.length_cons] at hle ⊢
      rw [show tail.length + 1 + 1 - p.length = (tail.length + 1 - p.length) + 1 by omega,
        pow_succ']; ring
    rw [h1, h2, List.length_cons, pow_succ']; ring
termination_by rest.length

private lemma norm_list_sum_le_sum_map {α : Type*} (l : List α) (f : α → ℂ) :
    ‖(l.map f).sum‖ ≤ (l.map fun x ↦ ‖f x‖).sum := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (norm_add_le _ _).trans (add_le_add_right ih _)

private lemma list_sum_map_le {α : Type*} (l : List α) (f g : α → ℝ)
    (h : ∀ x ∈ l, f x ≤ g x) : (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]
    exact add_le_add (h x (by simp)) (ih fun y hy ↦ h y (by simp [hy]))

/-- Uniform norm bound on `interpTLogShiftCoeff`:
$$\left|c_{N,a}^r(k_1, \dots, k_n; q)\right| \le
  \frac{(2 + |r|)^{n - 1}}{(q + 1)^{k_1 - 1} \sqrt{q + 1}}.$$ -/
theorem norm_interpTLogShiftCoeff_le {N a : ℕ} (ha1 : 1 ≤ a) (haN : a ≤ N) (r : ℂ)
    {k₁ : ℕ} {rest : List ℕ} (hk₁ : 1 ≤ k₁) (hrest : IsIndex rest) (q : ℕ) :
    ‖interpTLogShiftCoeff N a r (k₁ :: rest) q‖ ≤
      (2 + ‖r‖) ^ rest.length / (((q + 1 : ℝ) ^ (k₁ - 1)) * Real.sqrt (q + 1 : ℝ)) := by
  rw [interpTLogShiftCoeff_def]
  calc
    ‖((mergeChoices (k₁ :: rest)).map fun p ↦
        r ^ ((k₁ :: rest).length - p.length) * (tLogShiftCoeff N a p q : ℂ)).sum‖
      ≤ ((mergeChoices (k₁ :: rest)).map fun p ↦
          ‖r ^ ((k₁ :: rest).length - p.length) * (tLogShiftCoeff N a p q : ℂ)‖).sum :=
        norm_list_sum_le_sum_map _ _
    _ ≤ ((mergeChoices (k₁ :: rest)).map fun p ↦
          (‖r‖ ^ ((k₁ :: rest).length - p.length) * (2 : ℝ) ^ (p.length - 1)) *
            (1 / (((q + 1 : ℝ) ^ (k₁ - 1)) * Real.sqrt (q + 1 : ℝ)))).sum := by
        refine list_sum_map_le _ _ _ fun p hp ↦ ?_
        rcases head_le_of_mem_mergeChoices hp with ⟨p₁, ps, rfl, hp₁⟩
        have hpi := isIndex_cons.mp
          (isIndex_of_mem_mergeChoices (isIndex_cons.mpr ⟨hk₁, hrest⟩) hp)
        rw [norm_mul, norm_pow, Complex.norm_real,
          Real.norm_of_nonneg (tLogShiftCoeff_nonneg N a _ q)]
        have hpow : (q + 1 : ℝ) ^ (k₁ - 1) ≤ (q + 1 : ℝ) ^ (p₁ - 1) :=
          pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) q]) (by omega)
        have hle : tLogShiftCoeff N a (p₁ :: ps) q ≤
            (2 : ℝ) ^ ps.length / (((q + 1 : ℝ) ^ (k₁ - 1)) * Real.sqrt (q + 1 : ℝ)) :=
          (tLogShiftCoeff_le ha1 haN (by omega) hpi.2 q).trans (by gcongr)
        simp only [List.length_cons, Nat.add_sub_cancel]
        calc ‖r‖ ^ ((k₁ :: rest).length - (ps.length + 1)) * tLogShiftCoeff N a (p₁ :: ps) q
            ≤ ‖r‖ ^ ((k₁ :: rest).length - (ps.length + 1)) *
                ((2 : ℝ) ^ ps.length / (((q + 1 : ℝ) ^ (k₁ - 1)) * Real.sqrt (q + 1 : ℝ))) := by
              gcongr
          _ = ‖r‖ ^ ((k₁ :: rest).length - (ps.length + 1)) * (2 : ℝ) ^ ps.length *
                (1 / (((q + 1 : ℝ) ^ (k₁ - 1)) * Real.sqrt (q + 1 : ℝ))) := by ring
    _ = (2 + ‖r‖) ^ rest.length / (((q + 1 : ℝ) ^ (k₁ - 1)) * Real.sqrt (q + 1 : ℝ)) := by
        rw [List.sum_map_mul_right, sum_mergeChoices_weight]; ring

/-- $z$-series expansion of `interpolatedMultipleTLog` on `‖z‖ < 1`. -/
theorem interpolatedMultipleTLog_eq_tsum_shiftCoeff {N a : ℕ} (ha1 : 1 ≤ a) (haN : a ≤ N)
    (r : ℂ) {k₁ : ℕ} {rest : List ℕ} (hk : IsIndex (k₁ :: rest)) {z : ℂ} (hz : ‖z‖ < 1) :
    interpolatedMultipleTLog N a r (k₁ :: rest) z =
      ∑' q : ℕ, interpTLogShiftCoeff N a r (k₁ :: rest) q * z ^ (q * N + a) := by
  rw [interpolatedMultipleTLog_def]
  simp_rw [interpTLogShiftCoeff_def, ← List.sum_map_mul_right]
  rw [tsum_list_map _ (fun p q ↦
      r ^ ((k₁ :: rest).length - p.length) * (tLogShiftCoeff N a p q : ℂ) * z ^ (q * N + a))
      (fun p hp ↦ by
        have hpi := isIndex_of_mem_mergeChoices hk hp
        cases p with
        | nil => exact (ne_nil_of_mem_mergeChoices (List.cons_ne_nil k₁ rest) hp rfl).elim
        | cons p₁ ps =>
          have hnorm := (summable_mul_tLogShiftCoeff_pow ha1 haN hpi hz).mul_left
            (‖r ^ ((k₁ :: rest).length - (p₁ :: ps).length)‖)
          refine (hnorm.congr fun q ↦ ?_).of_norm
          rw [norm_mul, norm_mul, Complex.norm_real,
            Real.norm_of_nonneg (tLogShiftCoeff_nonneg N a _ q)]; ring)]
  congr 1; apply List.map_congr_left; intro p hp
  have hpi := isIndex_of_mem_mergeChoices hk hp
  cases p with
  | nil => exact (ne_nil_of_mem_mergeChoices (List.cons_ne_nil k₁ rest) hp rfl).elim
  | cons p₁ ps =>
    rw [multipleTLog_eq_tsum_shiftCoeff ha1 haN hpi hz, ← tsum_mul_left]
    exact tsum_congr fun q ↦ by ring

/-- $z$-series expansion of `interpolatedMultipleTLog` on `‖z‖ ≤ 1` for admissible indices. -/
theorem interpolatedMultipleTLog_eq_tsum_shiftCoeff_of_admissible {N a : ℕ} (ha1 : 1 ≤ a)
    (haN : a ≤ N) (r : ℂ) {k₁ : ℕ} {rest : List ℕ} (hk : IsAdmissible (k₁ :: rest))
    {z : ℂ} (hz : ‖z‖ ≤ 1) :
    interpolatedMultipleTLog N a r (k₁ :: rest) z =
      ∑' q : ℕ, interpTLogShiftCoeff N a r (k₁ :: rest) q * z ^ (q * N + a) := by
  rw [interpolatedMultipleTLog_def]
  simp_rw [interpTLogShiftCoeff_def, ← List.sum_map_mul_right]
  rw [tsum_list_map _ (fun p q ↦
      r ^ ((k₁ :: rest).length - p.length) * (tLogShiftCoeff N a p q : ℂ) * z ^ (q * N + a))
      (fun p hp ↦ by
        have hpa := isAdmissible_of_mem_mergeChoices hk hp
        cases p with
        | nil => exact (isAdmissible_nil hpa).elim
        | cons p₁ ps =>
          have hnorm := (summable_mul_tLogShiftCoeff_pow_admissible ha1 haN hpa hz).mul_left
            (‖r ^ ((k₁ :: rest).length - (p₁ :: ps).length)‖)
          refine (hnorm.congr fun q ↦ ?_).of_norm
          rw [norm_mul, norm_mul, Complex.norm_real,
            Real.norm_of_nonneg (tLogShiftCoeff_nonneg N a _ q)]; ring)]
  congr 1; apply List.map_congr_left; intro p hp
  have hpa := isAdmissible_of_mem_mergeChoices hk hp
  cases p with
  | nil => exact (isAdmissible_nil hpa).elim
  | cons p₁ ps =>
    rw [multipleTLog_eq_tsum_shiftCoeff_of_admissible ha1 haN hpa hz, ← tsum_mul_left]
    exact tsum_congr fun q ↦ by ring

/-- Evaluation of $X_0^r(k, n, s; z)$ at $z = 1$. -/
theorem sumInterpolatedTLog₀_one {N a : ℕ} (ha1 : 1 ≤ a) (haN : a ≤ N)
    (r : ℂ) (k n s : ℕ) :
    sumInterpolatedTLog₀ N a r k n s 1 = sumInterpolatedT₀ N a r k n s := by
  rw [sumInterpolatedTLog₀_def, sumInterpolatedT₀_def]
  exact Finset.sum_congr rfl fun idx hidx ↦
    interpolatedMultipleTLog_one ha1 haN r (mem_admissibleIndexSet.mp hidx).1

/-- Combinatorial upper bound on the number of positive compositions of `k` of length `n`. -/
theorem card_positiveCompositions_le (n k : ℕ) : (positiveCompositions n k).card ≤ 2 ^ k := by
  induction n generalizing k with
  | zero =>
    have hsub : positiveCompositions 0 k ⊆ {[]} := fun l hl ↦ by
      rw [mem_positiveCompositions, indexDepth_def] at hl
      exact mem_singleton.mpr (List.eq_nil_of_length_eq_zero hl.2.2)
    exact (Finset.card_le_card hsub).trans (by simp [Nat.one_le_two_pow])
  | succ n ih =>
    have hsub : positiveCompositions (n + 1) k ⊆
        (Finset.Icc 1 k).biUnion fun a ↦ (positiveCompositions n (k - a)).image (a :: ·) := by
      intro l hl; rw [mem_positiveCompositions] at hl
      cases l with
      | nil => simp [indexDepth_def] at hl
      | cons a t =>
        rw [isIndex_cons] at hl; simp only [indexWeight_cons, indexDepth_cons] at hl
        exact mem_biUnion.mpr ⟨a, mem_Icc.mpr ⟨hl.1.1, by omega⟩,
          mem_image.mpr ⟨t, mem_positiveCompositions.mpr ⟨hl.1.2, by omega, by omega⟩, rfl⟩⟩
    have hsum : (∑ a ∈ Finset.Icc 1 k, 2 ^ (k - a)) + 1 = 2 ^ k := by
      clear ih n hsub
      induction k with
      | zero => simp
      | succ m ihm =>
        have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
          ext x; simp only [mem_Icc, mem_insert]; omega
        rw [hIcc, Finset.sum_insert (by simp), Nat.sub_self, pow_zero]
        have h2 : (∑ a ∈ Finset.Icc 1 m, 2 ^ (m + 1 - a)) =
            2 * ∑ a ∈ Finset.Icc 1 m, 2 ^ (m - a) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a ha ↦ ?_
          rw [mem_Icc] at ha; rw [show m + 1 - a = (m - a) + 1 by omega, pow_succ']
        rw [h2, pow_succ']; omega
    calc (positiveCompositions (n + 1) k).card
        ≤ ((Finset.Icc 1 k).biUnion fun a ↦
            (positiveCompositions n (k - a)).image (a :: ·)).card := Finset.card_le_card hsub
      _ ≤ ∑ a ∈ Finset.Icc 1 k, ((positiveCompositions n (k - a)).image (a :: ·)).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ a ∈ Finset.Icc 1 k, (positiveCompositions n (k - a)).card :=
          Finset.sum_le_sum fun _ _ ↦ Finset.card_image_le
      _ ≤ ∑ a ∈ Finset.Icc 1 k, 2 ^ (k - a) := Finset.sum_le_sum fun a _ ↦ ih (k - a)
      _ ≤ 2 ^ k := by omega

private def genIndexEquiv :
    {t : ℕ × ℕ × ℕ // t.2.1 + t.2.2 ≤ t.1 ∧ t.2.2 ≤ t.2.1} ≃ ℕ × ℕ × ℕ where
  toFun t := (t.1.1 - t.1.2.1 - t.1.2.2, t.1.2.1 - t.1.2.2, t.1.2.2)
  invFun p := ⟨(p.1 + p.2.1 + 2 * p.2.2, p.2.1 + p.2.2, p.2.2), by dsimp; omega, by dsimp; omega⟩
  left_inv t := by rcases t with ⟨⟨k, n, s⟩, h1, h2⟩; dsimp at h1 h2; ext <;> dsimp <;> omega
  right_inv p := by rcases p with ⟨a₁, a₂, a₃⟩; ext <;> dsimp <;> omega

private def genIndex₀Equiv :
    {t : ℕ × ℕ × ℕ // t.2.1 + t.2.2 ≤ t.1 ∧ 1 ≤ t.2.2 ∧ t.2.2 ≤ t.2.1} ≃ ℕ × ℕ × ℕ where
  toFun t := (t.1.1 - t.1.2.1 - t.1.2.2, t.1.2.1 - t.1.2.2, t.1.2.2 - 1)
  invFun p := ⟨(p.1 + p.2.1 + 2 * (p.2.2 + 1), p.2.1 + (p.2.2 + 1), p.2.2 + 1),
    by dsimp; omega, by dsimp; omega, by dsimp; omega⟩
  left_inv t := by
    rcases t with ⟨⟨k, n, s⟩, h1, h2, h3⟩; dsimp at h1 h2 h3; ext <;> dsimp <;> omega
  right_inv p := by rcases p with ⟨a₁, a₂, a₃⟩; ext <;> dsimp <;> omega

private lemma summable_half_triple :
    Summable (fun p : ℕ × ℕ × ℕ ↦
      (1 / 2 : ℝ) ^ p.1 * (1 / 2 : ℝ) ^ p.2.1 * (1 / 2 : ℝ) ^ p.2.2) := by
  have h1 : Summable (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have h2 : Summable (fun q : ℕ × ℕ ↦ (1 / 2 : ℝ) ^ q.1 * (1 / 2 : ℝ) ^ q.2) :=
    summable_mul_of_summable_norm (by simpa using h1) (by simpa using h1)
  simpa only [mul_assoc] using summable_mul_of_summable_norm (by simpa using h1)
    (h2.congr fun _ ↦ (Real.norm_of_nonneg (by positivity)).symm)

private lemma genRadius_ratios {r u v w : ℂ}
    (hu : ‖u‖ < genRadius r) (hv : ‖v‖ < genRadius r) (hw : ‖w‖ < genRadius r) :
    2 * ‖u‖ ≤ 1 / 2 ∧ 2 * (2 + ‖r‖) * ‖v‖ ≤ 1 / 2 ∧ 4 * (2 + ‖r‖) * ‖w‖ ^ 2 ≤ 1 / 2 := by
  rw [genRadius_def] at hu hv hw
  have hR : (1 : ℝ) ≤ 1 + ‖r‖ := by linarith [norm_nonneg r]
  have h2r : 2 + ‖r‖ ≤ 2 * (1 + ‖r‖) := by linarith
  refine ⟨?_, ?_, ?_⟩
  · have : (8 * (1 + ‖r‖))⁻¹ ≤ 1 / 8 := by
      rw [one_div]; exact inv_anti₀ (by norm_num) (by linarith)
    linarith
  · calc 2 * (2 + ‖r‖) * ‖v‖ ≤ 2 * (2 * (1 + ‖r‖)) * (8 * (1 + ‖r‖))⁻¹ := by gcongr
      _ = 1 / 2 := by field_simp; ring
  · calc 4 * (2 + ‖r‖) * ‖w‖ ^ 2 ≤ 4 * (2 * (1 + ‖r‖)) * ((8 * (1 + ‖r‖))⁻¹) ^ 2 := by gcongr
      _ = (8 * (1 + ‖r‖))⁻¹ := by field_simp; ring
      _ ≤ 1 / 2 := by rw [one_div]; exact inv_anti₀ (by norm_num) (by linarith)

/-- Absolute summability of the generating function `genFunc` on the polydisk of radius
`genRadius r` and `‖z‖ < 1`. -/
theorem summable_genFunc_norm {N a : ℕ} (ha1 : 1 ≤ a) (haN : a ≤ N) {r u v w z : ℂ}
    (hu : ‖u‖ < genRadius r) (hv : ‖v‖ < genRadius r) (hw : ‖w‖ < genRadius r) (hz : ‖z‖ < 1) :
    Summable (fun t : {t : ℕ × ℕ × ℕ // t.2.1 + t.2.2 ≤ t.1 ∧ t.2.2 ≤ t.2.1} ↦
      ‖sumInterpolatedTLog N a r t.1.1 t.1.2.1 t.1.2.2 z *
        u ^ (t.1.1 - t.1.2.1 - t.1.2.2) * v ^ (t.1.2.1 - t.1.2.2) * w ^ (2 * t.1.2.2)‖) := by
  rw [← genIndexEquiv.symm.summable_iff]
  have hrat := genRadius_ratios hu hv hw
  have h1z : (0 : ℝ) < 1 - ‖z‖ := sub_pos.mpr hz
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun p ↦ ?_)
    (summable_half_triple.mul_left (1 - ‖z‖)⁻¹)
  rcases p with ⟨a₁, a₂, a₃⟩
  set k := a₁ + a₂ + 2 * a₃; set n := a₂ + a₃; set s := a₃
  have hX : ‖sumInterpolatedTLog N a r k n s z‖ ≤ (2 : ℝ) ^ k * (2 + ‖r‖) ^ n * (1 - ‖z‖)⁻¹ := by
    rw [sumInterpolatedTLog_def]
    have hcard : ((indexSet k n s).card : ℝ) ≤ (2 : ℝ) ^ k := by
      have hsub : indexSet k n s ⊆ positiveCompositions n k := fun l hl ↦ by
        rcases mem_indexSet.mp hl with ⟨hi, hw, hd, _⟩
        exact mem_positiveCompositions.mpr ⟨hi, hw, hd⟩
      exact_mod_cast (Finset.card_le_card hsub).trans (card_positiveCompositions_le n k)
    refine (norm_sum_le _ _).trans ?_
    calc ∑ idx ∈ indexSet k n s, ‖interpolatedMultipleTLog N a r idx z‖
        ≤ ∑ _idx ∈ indexSet k n s, (2 + ‖r‖) ^ n * (1 - ‖z‖)⁻¹ := by
          refine Finset.sum_le_sum fun idx hidx ↦ ?_
          rcases mem_indexSet.mp hidx with ⟨hi, _, hd, _⟩
          cases idx with
          | nil =>
            rw [interpolatedMultipleTLog_nil, norm_one]
            exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith [norm_nonneg r]))
              ((one_le_inv₀ h1z).mpr (by linarith [norm_nonneg z]))
          | cons k₁ rest =>
            rw [interpolatedMultipleTLog_eq_tsum_shiftCoeff ha1 haN r hi hz]
            have hbound : ∀ q : ℕ, ‖interpTLogShiftCoeff N a r (k₁ :: rest) q * z ^ (q * N + a)‖ ≤
                (2 + ‖r‖) ^ n * ‖z‖ ^ q := fun q ↦ by
              rw [norm_mul, norm_pow]
              have hzp : ‖z‖ ^ (q * N + a) ≤ ‖z‖ ^ q :=
                pow_le_pow_of_le_one (norm_nonneg z) hz.le (by nlinarith)
              have hden : (1 : ℝ) ≤ (q + 1 : ℝ) ^ (k₁ - 1) * Real.sqrt (q + 1 : ℝ) :=
                one_le_mul_of_one_le_of_one_le
                  (one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) q]))
                  (Real.one_le_sqrt.mpr (by linarith [Nat.cast_nonneg (α := ℝ) q]))
              have h2n : (2 + ‖r‖) ^ rest.length ≤ (2 + ‖r‖) ^ n :=
                pow_le_pow_right₀ (by linarith [norm_nonneg r])
                  (by rw [indexDepth_def] at hd; simp at hd; omega)
              have hc : ‖interpTLogShiftCoeff N a r (k₁ :: rest) q‖ ≤ (2 + ‖r‖) ^ n :=
                (norm_interpTLogShiftCoeff_le ha1 haN r (isIndex_cons.mp hi).1
                  (isIndex_cons.mp hi).2 q).trans
                  ((div_le_div_of_nonneg_left (by positivity) zero_lt_one hden).trans
                    (by rwa [div_one]))
              exact mul_le_mul hc hzp (by positivity) (by positivity)
            have hsum_g := (summable_geometric_of_lt_one (norm_nonneg z) hz).mul_left
              ((2 + ‖r‖) ^ n)
            have hsum_n : Summable (fun q ↦
                ‖interpTLogShiftCoeff N a r (k₁ :: rest) q * z ^ (q * N + a)‖) :=
              Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hbound hsum_g
            exact (norm_tsum_le_tsum_norm hsum_n).trans
              ((hsum_n.tsum_le_tsum hbound hsum_g).trans_eq
                (by rw [tsum_mul_left, tsum_geometric_of_lt_one (norm_nonneg z) hz]))
      _ = ((indexSet k n s).card : ℝ) * ((2 + ‖r‖) ^ n * (1 - ‖z‖)⁻¹) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (2 : ℝ) ^ k * (2 + ‖r‖) ^ n * (1 - ‖z‖)⁻¹ := by rw [mul_assoc]; gcongr
  have hsub : k - n - s = a₁ ∧ n - s = a₂ := by omega
  change ‖sumInterpolatedTLog N a r k n s z * u ^ (k - n - s) * v ^ (n - s) * w ^ (2 * s)‖ ≤ _
  rw [hsub.1, hsub.2, norm_mul, norm_mul, norm_mul, norm_pow, norm_pow, norm_pow]
  calc ‖sumInterpolatedTLog N a r k n s z‖ * ‖u‖ ^ a₁ * ‖v‖ ^ a₂ * ‖w‖ ^ (2 * a₃)
      ≤ ((2 : ℝ) ^ k * (2 + ‖r‖) ^ n * (1 - ‖z‖)⁻¹) * ‖u‖ ^ a₁ * ‖v‖ ^ a₂ * ‖w‖ ^ (2 * a₃) := by
        gcongr
    _ = (1 - ‖z‖)⁻¹ * ((2 * ‖u‖) ^ a₁ * (2 * (2 + ‖r‖) * ‖v‖) ^ a₂ *
          (4 * (2 + ‖r‖) * ‖w‖ ^ 2) ^ a₃) := by
        simp only [k, n, pow_add, pow_mul, mul_pow]; norm_num; ring
    _ ≤ (1 - ‖z‖)⁻¹ * ((1 / 2 : ℝ) ^ a₁ * (1 / 2 : ℝ) ^ a₂ * (1 / 2 : ℝ) ^ a₃) := by
        gcongr
        · exact hrat.1
        · exact hrat.2.1
        · exact hrat.2.2

/-- Joint coefficient of $z^{qN + a}$ in the admissible generating function `genFunc₀`. -/
noncomputable def genFunc₀Coeff (N a : ℕ) (r u v w : ℂ) (q : ℕ) : ℂ :=
  ∑' t : {t : ℕ × ℕ × ℕ // t.2.1 + t.2.2 ≤ t.1 ∧ 1 ≤ t.2.2 ∧ t.2.2 ≤ t.2.1},
    (∑ idx ∈ admissibleIndexSet t.1.1 t.1.2.1 t.1.2.2, interpTLogShiftCoeff N a r idx q) *
      u ^ (t.1.1 - t.1.2.1 - t.1.2.2) * v ^ (t.1.2.1 - t.1.2.2) * w ^ (2 * t.1.2.2 - 2)

/-- Definitional expansion of `genFunc₀Coeff`. -/
theorem genFunc₀Coeff_def (N a : ℕ) (r u v w : ℂ) (q : ℕ) :
    genFunc₀Coeff N a r u v w q =
      ∑' t : {t : ℕ × ℕ × ℕ // t.2.1 + t.2.2 ≤ t.1 ∧ 1 ≤ t.2.2 ∧ t.2.2 ≤ t.2.1},
        (∑ idx ∈ admissibleIndexSet t.1.1 t.1.2.1 t.1.2.2, interpTLogShiftCoeff N a r idx q) *
          u ^ (t.1.1 - t.1.2.1 - t.1.2.2) * v ^ (t.1.2.1 - t.1.2.2) * w ^ (2 * t.1.2.2 - 2) := by
  rfl

private lemma genFunc₀_term_bound {N a : ℕ} (ha1 : 1 ≤ a) (haN : a ≤ N) {r u v w : ℂ}
    (hu : ‖u‖ < genRadius r) (hv : ‖v‖ < genRadius r) (hw : ‖w‖ < genRadius r)
    (p : ℕ × ℕ × ℕ) (q : ℕ) :
    let t := genIndex₀Equiv.symm p
    ‖(∑ idx ∈ admissibleIndexSet t.1.1 t.1.2.1 t.1.2.2, interpTLogShiftCoeff N a r idx q) *
        u ^ (t.1.1 - t.1.2.1 - t.1.2.2) * v ^ (t.1.2.1 - t.1.2.2) * w ^ (2 * t.1.2.2 - 2)‖ ≤
      4 * ((1 / 2 : ℝ) ^ p.1 * (1 / 2 : ℝ) ^ p.2.1 * (1 / 2 : ℝ) ^ p.2.2) *
        (1 / ((q + 1 : ℝ) * Real.sqrt (q + 1 : ℝ))) := by
  rcases p with ⟨a₁, a₂, a₃⟩; dsimp only
  set k := a₁ + a₂ + 2 * (a₃ + 1); set n := a₂ + (a₃ + 1); set s := a₃ + 1
  have hrat := genRadius_ratios hu hv hw
  have hsum_bd : ‖∑ idx ∈ admissibleIndexSet k n s, interpTLogShiftCoeff N a r idx q‖ ≤
      (2 : ℝ) ^ k * (2 + ‖r‖) ^ (a₂ + a₃) / ((q + 1 : ℝ) * Real.sqrt (q + 1 : ℝ)) := by
    have hcard : ((admissibleIndexSet k n s).card : ℝ) ≤ (2 : ℝ) ^ k := by
      have hsub : admissibleIndexSet k n s ⊆ positiveCompositions n k := fun l hl ↦ by
        rcases mem_admissibleIndexSet.mp hl with ⟨ha, hw, hd, _⟩
        exact mem_positiveCompositions.mpr ⟨ha.isIndex, hw, hd⟩
      exact_mod_cast (Finset.card_le_card hsub).trans (card_positiveCompositions_le n k)
    refine (norm_sum_le _ _).trans ?_
    calc ∑ idx ∈ admissibleIndexSet k n s, ‖interpTLogShiftCoeff N a r idx q‖
        ≤ ∑ _idx ∈ admissibleIndexSet k n s,
            (2 + ‖r‖) ^ (a₂ + a₃) / ((q + 1 : ℝ) * Real.sqrt (q + 1 : ℝ)) := by
          refine Finset.sum_le_sum fun idx hidx ↦ ?_
          rcases mem_admissibleIndexSet.mp hidx with ⟨hadm, _, hd, _⟩
          cases idx with
          | nil => exact (isAdmissible_nil hadm).elim
          | cons k₁ rest =>
            rw [isAdmissible_cons] at hadm
            have hlen : rest.length = a₂ + a₃ := by rw [indexDepth_def] at hd; simp at hd; omega
            have hpow : (q + 1 : ℝ) ≤ (q + 1 : ℝ) ^ (k₁ - 1) := by
              simpa only [pow_one] using
                pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) q])
                  (by omega : 1 ≤ k₁ - 1)
            exact (norm_interpTLogShiftCoeff_le ha1 haN r (by omega) hadm.2 q).trans
              (by rw [hlen]; gcongr)
      _ = ((admissibleIndexSet k n s).card : ℝ) *
            ((2 + ‖r‖) ^ (a₂ + a₃) / ((q + 1 : ℝ) * Real.sqrt (q + 1 : ℝ))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (2 : ℝ) ^ k * (2 + ‖r‖) ^ (a₂ + a₃) / ((q + 1 : ℝ) * Real.sqrt (q + 1 : ℝ)) := by
          rw [mul_div_assoc]; gcongr
  have hsub : k - n - s = a₁ ∧ n - s = a₂ ∧ 2 * s - 2 = 2 * a₃ := by omega
  change ‖(∑ idx ∈ admissibleIndexSet k n s, interpTLogShiftCoeff N a r idx q) *
    u ^ (k - n - s) * v ^ (n - s) * w ^ (2 * s - 2)‖ ≤ _
  rw [hsub.1, hsub.2.1, hsub.2.2, norm_mul, norm_mul, norm_mul, norm_pow, norm_pow, norm_pow]
  calc ‖∑ idx ∈ admissibleIndexSet k n s, interpTLogShiftCoeff N a r idx q‖ *
          ‖u‖ ^ a₁ * ‖v‖ ^ a₂ * ‖w‖ ^ (2 * a₃)
      ≤ ((2 : ℝ) ^ k * (2 + ‖r‖) ^ (a₂ + a₃) / ((q + 1 : ℝ) * Real.sqrt (q + 1 : ℝ))) *
          ‖u‖ ^ a₁ * ‖v‖ ^ a₂ * ‖w‖ ^ (2 * a₃) := by gcongr
    _ = 4 * ((2 * ‖u‖) ^ a₁ * (2 * (2 + ‖r‖) * ‖v‖) ^ a₂ * (4 * (2 + ‖r‖) * ‖w‖ ^ 2) ^ a₃) *
          (1 / ((q + 1 : ℝ) * Real.sqrt (q + 1 : ℝ))) := by
        rw [div_eq_mul_inv, one_div]
        have hk : (2 : ℝ) ^ k = 4 * 2 ^ a₁ * 2 ^ a₂ * 4 ^ a₃ := by
          simp only [k, mul_add, pow_add, pow_mul]; norm_num; ring
        rw [hk, pow_add (2 + ‖r‖) a₂ a₃, pow_mul ‖w‖ 2 a₃, mul_pow, mul_pow, mul_pow, mul_pow,
          mul_pow]
        ring
    _ ≤ 4 * ((1 / 2 : ℝ) ^ a₁ * (1 / 2 : ℝ) ^ a₂ * (1 / 2 : ℝ) ^ a₃) *
          (1 / ((q + 1 : ℝ) * Real.sqrt (q + 1 : ℝ))) := by
        gcongr
        · exact hrat.1
        · exact hrat.2.1
        · exact hrat.2.2

private lemma summable_genFunc₀_double {N a : ℕ} (ha1 : 1 ≤ a) (haN : a ≤ N) {r u v w z : ℂ}
    (hu : ‖u‖ < genRadius r) (hv : ‖v‖ < genRadius r) (hw : ‖w‖ < genRadius r) (hz : ‖z‖ ≤ 1) :
    Summable (fun x : {t : ℕ × ℕ × ℕ // t.2.1 + t.2.2 ≤ t.1 ∧ 1 ≤ t.2.2 ∧ t.2.2 ≤ t.2.1} × ℕ ↦
      ‖(∑ idx ∈ admissibleIndexSet x.1.1.1 x.1.1.2.1 x.1.1.2.2,
            interpTLogShiftCoeff N a r idx x.2) *
          u ^ (x.1.1.1 - x.1.1.2.1 - x.1.1.2.2) * v ^ (x.1.1.2.1 - x.1.1.2.2) *
          w ^ (2 * x.1.1.2.2 - 2) * z ^ (x.2 * N + a)‖) := by
  let e := genIndex₀Equiv.symm.prodCongr (Equiv.refl ℕ)
  rw [← e.summable_iff]
  have hmaj : Summable (fun x : (ℕ × ℕ × ℕ) × ℕ ↦
      4 * ((1 / 2 : ℝ) ^ x.1.1 * (1 / 2 : ℝ) ^ x.1.2.1 * (1 / 2 : ℝ) ^ x.1.2.2) *
        (1 / ((x.2 + 1 : ℝ) * Real.sqrt (x.2 + 1 : ℝ)))) :=
    summable_mul_of_summable_norm
      ((summable_half_triple.mul_left 4).congr fun _ ↦ (Real.norm_of_nonneg (by positivity)).symm)
      (summable_one_div_succ_mul_sqrt.congr fun _ ↦ (Real.norm_of_nonneg (by positivity)).symm)
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun x ↦ ?_) hmaj
  rcases x with ⟨p, q⟩
  change ‖(∑ idx ∈ admissibleIndexSet (genIndex₀Equiv.symm p).1.1 (genIndex₀Equiv.symm p).1.2.1
      (genIndex₀Equiv.symm p).1.2.2, interpTLogShiftCoeff N a r idx q) *
    u ^ ((genIndex₀Equiv.symm p).1.1 - (genIndex₀Equiv.symm p).1.2.1 -
      (genIndex₀Equiv.symm p).1.2.2) *
    v ^ ((genIndex₀Equiv.symm p).1.2.1 - (genIndex₀Equiv.symm p).1.2.2) *
    w ^ (2 * (genIndex₀Equiv.symm p).1.2.2 - 2) * z ^ (q * N + a)‖ ≤ _
  rw [norm_mul, norm_pow]
  calc _ ≤ ‖(∑ idx ∈ admissibleIndexSet (genIndex₀Equiv.symm p).1.1 (genIndex₀Equiv.symm p).1.2.1
            (genIndex₀Equiv.symm p).1.2.2, interpTLogShiftCoeff N a r idx q) *
          u ^ ((genIndex₀Equiv.symm p).1.1 - (genIndex₀Equiv.symm p).1.2.1 -
            (genIndex₀Equiv.symm p).1.2.2) *
          v ^ ((genIndex₀Equiv.symm p).1.2.1 - (genIndex₀Equiv.symm p).1.2.2) *
          w ^ (2 * (genIndex₀Equiv.symm p).1.2.2 - 2)‖ * 1 :=
        mul_le_mul_of_nonneg_left (pow_le_one₀ (norm_nonneg z) hz) (norm_nonneg _)
    _ ≤ 4 * ((1 / 2 : ℝ) ^ p.1 * (1 / 2 : ℝ) ^ p.2.1 * (1 / 2 : ℝ) ^ p.2.2) *
          (1 / ((q + 1 : ℝ) * Real.sqrt (q + 1 : ℝ))) := by
        rw [mul_one]; exact genFunc₀_term_bound ha1 haN hu hv hw p q

private lemma sumInterpolatedTLog₀_eq_tsum {N a : ℕ} (ha1 : 1 ≤ a) (haN : a ≤ N)
    (r : ℂ) (k n s : ℕ) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    sumInterpolatedTLog₀ N a r k n s z =
      ∑' q : ℕ, (∑ idx ∈ admissibleIndexSet k n s, interpTLogShiftCoeff N a r idx q) *
        z ^ (q * N + a) := by
  rw [sumInterpolatedTLog₀_def]; simp_rw [Finset.sum_mul]
  rw [Summable.tsum_finsetSum (fun idx hidx ↦ ?_)]
  · refine Finset.sum_congr rfl fun idx hidx ↦ ?_
    have hadm := (mem_admissibleIndexSet.mp hidx).1
    cases idx with
    | nil => exact (isAdmissible_nil hadm).elim
    | cons k₁ rest =>
      exact interpolatedMultipleTLog_eq_tsum_shiftCoeff_of_admissible ha1 haN r hadm hz
  · have hadm := (mem_admissibleIndexSet.mp hidx).1
    cases idx with
    | nil => exact (isAdmissible_nil hadm).elim
    | cons k₁ rest =>
      rw [isAdmissible_cons] at hadm
      refine (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun q ↦ ?_)
        (summable_one_div_succ_mul_sqrt.mul_left ((2 + ‖r‖) ^ rest.length))).of_norm
      rw [norm_mul, norm_pow]
      have hpow : (q + 1 : ℝ) ≤ (q + 1 : ℝ) ^ (k₁ - 1) := by
        simpa only [pow_one] using
          pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) q]) (by omega : 1 ≤ k₁ - 1)
      calc ‖interpTLogShiftCoeff N a r (k₁ :: rest) q‖ * ‖z‖ ^ (q * N + a)
          ≤ ((2 + ‖r‖) ^ rest.length / (((q + 1 : ℝ) ^ (k₁ - 1)) * Real.sqrt (q + 1 : ℝ))) * 1 :=
            mul_le_mul (norm_interpTLogShiftCoeff_le ha1 haN r (by omega) hadm.2 q)
              (pow_le_one₀ (norm_nonneg z) hz) (by positivity) (by positivity)
        _ ≤ (2 + ‖r‖) ^ rest.length * (1 / ((q + 1 : ℝ) * Real.sqrt (q + 1 : ℝ))) := by
            rw [mul_one, mul_one_div]; gcongr

/-- Absolute summability of `genFunc₀` on the polydisk of radius `genRadius r` and `‖z‖ ≤ 1`. -/
theorem summable_genFunc₀_norm {N a : ℕ} (ha1 : 1 ≤ a) (haN : a ≤ N) {r u v w z : ℂ}
    (hu : ‖u‖ < genRadius r) (hv : ‖v‖ < genRadius r) (hw : ‖w‖ < genRadius r) (hz : ‖z‖ ≤ 1) :
    Summable (fun t : {t : ℕ × ℕ × ℕ // t.2.1 + t.2.2 ≤ t.1 ∧ 1 ≤ t.2.2 ∧ t.2.2 ≤ t.2.1} ↦
      ‖sumInterpolatedTLog₀ N a r t.1.1 t.1.2.1 t.1.2.2 z *
        u ^ (t.1.1 - t.1.2.1 - t.1.2.2) * v ^ (t.1.2.1 - t.1.2.2) * w ^ (2 * t.1.2.2 - 2)‖) := by
  have hdbl := summable_genFunc₀_double ha1 haN hu hv hw hz
  have hprod := (summable_prod_of_nonneg (fun _ ↦ norm_nonneg _)).mp hdbl
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun t ↦ ?_) hprod.2
  rw [sumInterpolatedTLog₀_eq_tsum ha1 haN r _ _ _ hz, ← tsum_mul_right, ← tsum_mul_right,
    ← tsum_mul_right]
  have hfib : Summable (fun q : ℕ ↦
      ‖(∑ idx ∈ admissibleIndexSet t.1.1 t.1.2.1 t.1.2.2, interpTLogShiftCoeff N a r idx q) *
        z ^ (q * N + a) * u ^ (t.1.1 - t.1.2.1 - t.1.2.2) * v ^ (t.1.2.1 - t.1.2.2) *
        w ^ (2 * t.1.2.2 - 2)‖) :=
    (hprod.1 t).congr fun q ↦ by congr 1; ring
  exact (norm_tsum_le_tsum_norm hfib).trans_eq (tsum_congr fun q ↦ by congr 1; ring)

/-- Evaluation of the admissible generating function `genFunc₀` at $z = 1$. -/
theorem genFunc₀_one {N a : ℕ} (ha1 : 1 ≤ a) (haN : a ≤ N) (r u v w : ℂ) :
    genFunc₀ N a r u v w 1 =
      ∑' t : {t : ℕ × ℕ × ℕ // t.2.1 + t.2.2 ≤ t.1 ∧ 1 ≤ t.2.2 ∧ t.2.2 ≤ t.2.1},
        sumInterpolatedT₀ N a r t.1.1 t.1.2.1 t.1.2.2 *
          u ^ (t.1.1 - t.1.2.1 - t.1.2.2) * v ^ (t.1.2.1 - t.1.2.2) * w ^ (2 * t.1.2.2 - 2) := by
  rw [genFunc₀_def]; exact tsum_congr fun t ↦ by rw [sumInterpolatedTLog₀_one ha1 haN]

/-- Absolute summability of the coefficient sequence `genFunc₀Coeff`. -/
theorem summable_genFunc₀Coeff_norm {N a : ℕ} (ha1 : 1 ≤ a) (haN : a ≤ N) {r u v w : ℂ}
    (hu : ‖u‖ < genRadius r) (hv : ‖v‖ < genRadius r) (hw : ‖w‖ < genRadius r) :
    Summable (fun q : ℕ ↦ ‖genFunc₀Coeff N a r u v w q‖) := by
  have hdbl := summable_genFunc₀_double ha1 haN hu hv hw (z := 1) (by simp)
  have hswap : Summable (fun x : ℕ ×
      {t : ℕ × ℕ × ℕ // t.2.1 + t.2.2 ≤ t.1 ∧ 1 ≤ t.2.2 ∧ t.2.2 ≤ t.2.1} ↦
      ‖(∑ idx ∈ admissibleIndexSet x.2.1.1 x.2.1.2.1 x.2.1.2.2,
            interpTLogShiftCoeff N a r idx x.1) *
          u ^ (x.2.1.1 - x.2.1.2.1 - x.2.1.2.2) * v ^ (x.2.1.2.1 - x.2.1.2.2) *
          w ^ (2 * x.2.1.2.2 - 2)‖) :=
    (hdbl.comp_injective Prod.swap_injective).congr fun x ↦ by simp
  have hprod := (summable_prod_of_nonneg (fun _ ↦ norm_nonneg _)).mp hswap
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun q ↦ ?_) hprod.2
  rw [genFunc₀Coeff_def]; exact norm_tsum_le_tsum_norm (hprod.1 q)

/-- Power-series expansion of `genFunc₀` along powers $z^{qN + a}$ on `‖z‖ ≤ 1`. -/
theorem genFunc₀_eq_tsum_pow {N a : ℕ} (ha1 : 1 ≤ a) (haN : a ≤ N) {r u v w z : ℂ}
    (hu : ‖u‖ < genRadius r) (hv : ‖v‖ < genRadius r) (hw : ‖w‖ < genRadius r) (hz : ‖z‖ ≤ 1) :
    genFunc₀ N a r u v w z = ∑' q : ℕ, genFunc₀Coeff N a r u v w q * z ^ (q * N + a) := by
  let F : {t : ℕ × ℕ × ℕ // t.2.1 + t.2.2 ≤ t.1 ∧ 1 ≤ t.2.2 ∧ t.2.2 ≤ t.2.1} → ℕ → ℂ :=
    fun t q ↦ (∑ idx ∈ admissibleIndexSet t.1.1 t.1.2.1 t.1.2.2,
      interpTLogShiftCoeff N a r idx q) * u ^ (t.1.1 - t.1.2.1 - t.1.2.2) *
      v ^ (t.1.2.1 - t.1.2.2) * w ^ (2 * t.1.2.2 - 2) * z ^ (q * N + a)
  have hdbl : Summable (Function.uncurry F) :=
    (summable_genFunc₀_double ha1 haN hu hv hw hz).of_norm
  rw [genFunc₀_def]
  have hlhs : (∑' t : {t : ℕ × ℕ × ℕ // t.2.1 + t.2.2 ≤ t.1 ∧ 1 ≤ t.2.2 ∧ t.2.2 ≤ t.2.1},
      sumInterpolatedTLog₀ N a r t.1.1 t.1.2.1 t.1.2.2 z *
        u ^ (t.1.1 - t.1.2.1 - t.1.2.2) * v ^ (t.1.2.1 - t.1.2.2) * w ^ (2 * t.1.2.2 - 2)) =
      ∑' t, ∑' q, F t q := by
    refine tsum_congr fun t ↦ ?_
    rw [sumInterpolatedTLog₀_eq_tsum ha1 haN r _ _ _ hz, ← tsum_mul_right, ← tsum_mul_right,
      ← tsum_mul_right]
    exact tsum_congr fun q ↦ by simp only [F]; ring
  have hcomm : (∑' t, ∑' q, F t q) = ∑' q, ∑' t, F t q := by
    simpa only [Function.uncurry] using hdbl.tsum_comm.symm
  rw [hlhs, hcomm]
  exact tsum_congr fun q ↦ by simp only [F, genFunc₀Coeff_def, ← tsum_mul_right]

/-- Continuity of `genFunc₀ N a r u v w` on the closed unit disk `Metric.closedBall 0 1`. -/
theorem continuousOn_genFunc₀ {N a : ℕ} (ha1 : 1 ≤ a) (haN : a ≤ N) {r u v w : ℂ}
    (hu : ‖u‖ < genRadius r) (hv : ‖v‖ < genRadius r) (hw : ‖w‖ < genRadius r) :
    ContinuousOn (genFunc₀ N a r u v w) (Metric.closedBall 0 1) := by
  have hcont : ContinuousOn (fun z : ℂ ↦ ∑' q : ℕ, genFunc₀Coeff N a r u v w q * z ^ (q * N + a))
      (Metric.closedBall 0 1) :=
    continuousOn_tsum (fun q ↦ (continuous_const.mul (continuous_pow (q * N + a))).continuousOn)
      (summable_genFunc₀Coeff_norm ha1 haN hu hv hw) (fun q z hz ↦ by
        rw [Metric.mem_closedBall, dist_zero_right] at hz; rw [norm_mul, norm_pow]
        calc ‖genFunc₀Coeff N a r u v w q‖ * ‖z‖ ^ (q * N + a)
            ≤ ‖genFunc₀Coeff N a r u v w q‖ * 1 := by gcongr; exact pow_le_one₀ (norm_nonneg z) hz
          _ = ‖genFunc₀Coeff N a r u v w q‖ := mul_one _)
  exact hcont.congr fun z hz ↦ by
    rw [Metric.mem_closedBall, dist_zero_right] at hz
    exact genFunc₀_eq_tsum_pow ha1 haN hu hv hw hz

/-- Full `ℕ`-indexed power-series coefficient of `genFunc₀` (supported on $m > 0, m \equiv a
\pmod N$). -/
noncomputable def genFunc₀NatCoeff (N a : ℕ) (r u v w : ℂ) (m : ℕ) : ℂ :=
  if 0 < m ∧ m ≡ a [MOD N] then genFunc₀Coeff N a r u v w ((m - a) / N) else 0

/-- Definitional expansion of `genFunc₀NatCoeff`. -/
theorem genFunc₀NatCoeff_def (N a : ℕ) (r u v w : ℂ) (m : ℕ) :
    genFunc₀NatCoeff N a r u v w m =
      if 0 < m ∧ m ≡ a [MOD N] then genFunc₀Coeff N a r u v w ((m - a) / N) else 0 := by rfl

/-- Evaluation of `genFunc₀NatCoeff` at congruence-class indices $m = qN + a$. -/
@[simp] theorem genFunc₀NatCoeff_mul_add {N a : ℕ} (ha1 : 1 ≤ a) (haN : a ≤ N)
    (r u v w : ℂ) (q : ℕ) :
    genFunc₀NatCoeff N a r u v w (q * N + a) = genFunc₀Coeff N a r u v w q := by
  have hmod : 0 < q * N + a ∧ q * N + a ≡ a [MOD N] :=
    ⟨by omega, by rw [Nat.ModEq, Nat.mul_add_mod_self_right]⟩
  have hdiv : (q * N + a - a) / N = q := by
    rw [Nat.add_sub_cancel]; exact Nat.mul_div_cancel q (by omega)
  rw [genFunc₀NatCoeff_def, ite_eq_left_iff.mpr (fun h ↦ (h hmod).elim), hdiv]

/-- Vanishing of `genFunc₀NatCoeff` off the congruence class $m > 0, m \equiv a \pmod N$. -/
theorem genFunc₀NatCoeff_eq_zero (N a : ℕ) (r u v w : ℂ) {m : ℕ}
    (hm : ¬ (0 < m ∧ m ≡ a [MOD N])) :
    genFunc₀NatCoeff N a r u v w m = 0 := by
  rw [genFunc₀NatCoeff_def, ite_eq_right_iff.mpr (fun h ↦ (hm h).elim)]

/-- Full `ℕ`-indexed power-series expansion of `genFunc₀` on `‖z‖ ≤ 1`. -/
theorem genFunc₀_eq_tsum_nat {N a : ℕ} (ha1 : 1 ≤ a) (haN : a ≤ N) {r u v w z : ℂ}
    (hu : ‖u‖ < genRadius r) (hv : ‖v‖ < genRadius r) (hw : ‖w‖ < genRadius r) (hz : ‖z‖ ≤ 1) :
    genFunc₀ N a r u v w z = ∑' m : ℕ, genFunc₀NatCoeff N a r u v w m * z ^ m := by
  rw [genFunc₀_eq_tsum_pow ha1 haN hu hv hw hz]
  refine (tsum_eq_tsum_of_ne_zero_bij (fun q ↦ q.1 * N + a) ?_ ?_ ?_).symm
  · intro q₁ q₂ h; dsimp only at h
    exact Subtype.ext (Nat.eq_of_mul_eq_mul_right (by omega : 0 < N) (by omega))
  · intro m hm; rw [Function.mem_support] at hm
    have hcond : 0 < m ∧ m ≡ a [MOD N] := by
      by_contra hc; exact hm (by rw [genFunc₀NatCoeff_eq_zero N a r u v w hc, zero_mul])
    have hq : ((m - a) / N) * N + a = m := natMod_reconstruct ha1 haN hcond
    refine ⟨⟨(m - a) / N, ?_⟩, hq⟩
    rw [Function.mem_support]; intro h0; apply hm
    rw [← hq, genFunc₀NatCoeff_mul_add ha1 haN]; exact h0
  · intro q; rw [genFunc₀NatCoeff_mul_add ha1 haN]

/-- Power-series representation of `genFunc₀ N a r u v w` on the open unit disk. -/
theorem hasFPowerSeriesOnBall_genFunc₀ {N a : ℕ} (ha1 : 1 ≤ a) (haN : a ≤ N) {r u v w : ℂ}
    (hu : ‖u‖ < genRadius r) (hv : ‖v‖ < genRadius r) (hw : ‖w‖ < genRadius r) :
    HasFPowerSeriesOnBall (genFunc₀ N a r u v w)
      (FormalMultilinearSeries.ofScalars ℂ (genFunc₀NatCoeff N a r u v w)) 0 1 := by
  have hsum_q := summable_genFunc₀Coeff_norm ha1 haN hu hv hw
  have hbd : ∀ m : ℕ, ‖genFunc₀NatCoeff N a r u v w m‖ ≤ ∑' q, ‖genFunc₀Coeff N a r u v w q‖ := by
    intro m; rw [genFunc₀NatCoeff_def]; split_ifs
    · exact hsum_q.le_tsum ((m - a) / N) (fun _ _ ↦ norm_nonneg _)
    · rw [norm_zero]; exact tsum_nonneg fun _ ↦ norm_nonneg _
  refine ⟨?_, by norm_num, ?_⟩
  · refine FormalMultilinearSeries.le_radius_of_bound _ (∑' q, ‖genFunc₀Coeff N a r u v w q‖)
      fun m ↦ by
        rw [FormalMultilinearSeries.ofScalars_norm]
        simpa only [NNReal.coe_one, one_pow, mul_one] using hbd m
  · intro y hy
    rw [Metric.mem_eball, edist_zero_right, ← ofReal_norm, ← ENNReal.ofReal_one,
      ENNReal.ofReal_lt_ofReal_iff zero_lt_one] at hy
    rw [zero_add, genFunc₀_eq_tsum_nat ha1 haN hu hv hw hy.le]
    have hsum : Summable (fun m : ℕ ↦ genFunc₀NatCoeff N a r u v w m * y ^ m) := by
      refine (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun m ↦ ?_)
        ((summable_geometric_of_lt_one (norm_nonneg y) hy).mul_left
          (∑' q, ‖genFunc₀Coeff N a r u v w q‖))).of_norm
      rw [norm_mul, norm_pow]; gcongr; exact hbd m
    simpa only [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul] using hsum.hasSum

/-- Analyticity of `genFunc₀ N a r u v w` on the open unit disk `Metric.ball 0 1`. -/
theorem analyticOnNhd_genFunc₀ {N a : ℕ} (ha1 : 1 ≤ a) (haN : a ≤ N) {r u v w : ℂ}
    (hu : ‖u‖ < genRadius r) (hv : ‖v‖ < genRadius r) (hw : ‖w‖ < genRadius r) :
    AnalyticOnNhd ℂ (genFunc₀ N a r u v w) (Metric.ball 0 1) := by
  have h := (hasFPowerSeriesOnBall_genFunc₀ ha1 haN hu hv hw).analyticOnNhd
  convert h using 1; ext z
  rw [Metric.mem_ball, dist_zero_right, Metric.mem_eball, edist_zero_right, ← ofReal_norm,
    ← ENNReal.ofReal_one, ENNReal.ofReal_lt_ofReal_iff zero_lt_one]

private lemma summable_succ_pow_mul_geom (k : ℕ) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    Summable (fun q : ℕ ↦ ((q + 1 : ℝ) ^ k) * ρ ^ q) := by
  have h : Summable (fun n : ℕ ↦ (n : ℝ) ^ k * ρ ^ n) :=
    summable_pow_mul_geometric_of_norm_lt_one k (by rw [Real.norm_of_nonneg hρ0.le]; exact hρ1)
  refine (((summable_nat_add_iff 1).mpr h).mul_left ρ⁻¹).congr fun q ↦ ?_
  simp only [Nat.cast_add, Nat.cast_one, pow_succ]; field_simp [hρ0.ne']

private lemma hasDerivAt_tsum_shift_pow {c : ℕ → ℂ} {e : ℕ → ℕ} {B : ℝ} {d M : ℕ}
    (hB : 0 ≤ B) (hc : ∀ q, ‖c q‖ ≤ B * (q + 1 : ℝ) ^ d)
    (he_le : ∀ q, e q ≤ (q + 1) * M) (he_ge : ∀ q, q ≤ e q) {z : ℂ} (hz : ‖z‖ < 1) :
    HasDerivAt (fun y : ℂ ↦ ∑' q : ℕ, c q * y ^ (e q))
      (∑' q : ℕ, c q * (e q : ℂ) * z ^ (e q - 1)) z := by
  set ρ : ℝ := (‖z‖ + 1) / 2 with hρ_def
  have hρ0 : 0 < ρ := by rw [hρ_def]; linarith [norm_nonneg z]
  have hρ1 : ρ < 1 := by rw [hρ_def]; linarith
  have hzρ : z ∈ Metric.ball (0 : ℂ) ρ := by rw [Metric.mem_ball, dist_zero_right, hρ_def]; linarith
  have h0ρ : (0 : ℂ) ∈ Metric.ball (0 : ℂ) ρ := by rw [Metric.mem_ball, dist_self]; exact hρ0
  let u : ℕ → ℝ := fun q ↦ (B * (M : ℝ) * ρ⁻¹) * ((q + 1 : ℝ) ^ (d + 1) * ρ ^ q)
  have hu : Summable u :=
    (summable_succ_pow_mul_geom (d + 1) hρ0 hρ1).mul_left (B * (M : ℝ) * ρ⁻¹)
  exact hasDerivAt_tsum_of_isPreconnected (g := fun q y ↦ c q * y ^ (e q))
    (g' := fun q y ↦ c q * (e q : ℂ) * y ^ (e q - 1))
    hu Metric.isOpen_ball Metric.isPreconnected_ball
    (fun q y _ ↦ by
      cases h : e q with
      | zero =>
        simp only [pow_zero, mul_one, Nat.cast_zero, mul_zero, zero_mul]
        exact hasDerivAt_const y (c q)
      | succ m =>
        simpa only [Nat.add_sub_cancel, mul_assoc] using
          (hasDerivAt_pow (m + 1) y).const_mul (c q))
    (fun q y hy ↦ by
      rw [Metric.mem_ball, dist_zero_right] at hy
      cases h : e q with
      | zero =>
        simp only [Nat.cast_zero, mul_zero, zero_mul, norm_zero]
        exact mul_nonneg (by positivity) (by positivity)
      | succ m =>
        have hqm : q ≤ m + 1 := h ▸ he_ge q
        have hρm : ρ ^ m ≤ ρ⁻¹ * ρ ^ q := by
          have h1 : ρ ^ (m + 1) ≤ ρ ^ q := pow_le_pow_of_le_one hρ0.le hρ1.le hqm
          rw [pow_succ'] at h1
          calc ρ ^ m = ρ⁻¹ * (ρ * ρ ^ m) := by field_simp [hρ0.ne']
            _ ≤ ρ⁻¹ * ρ ^ q := by gcongr
        have hye : ‖y‖ ^ m ≤ ρ ^ m := pow_le_pow_left₀ (norm_nonneg y) hy.le m
        have hem : ((m + 1 : ℕ) : ℝ) ≤ (q + 1 : ℝ) * (M : ℝ) := by exact_mod_cast (h ▸ he_le q)
        rw [Nat.add_sub_cancel, norm_mul, norm_mul, Complex.norm_natCast, norm_pow]
        calc ‖c q‖ * ((m + 1 : ℕ) : ℝ) * ‖y‖ ^ m
            ≤ (B * (q + 1 : ℝ) ^ d) * ((q + 1 : ℝ) * (M : ℝ)) * (ρ⁻¹ * ρ ^ q) := by
              gcongr
              · exact hc q
              · exact hye.trans hρm
          _ = u q := by simp only [u, pow_succ]; ring)
    h0ρ
    (summable_of_ne_finset_zero (s := {0}) fun q hq ↦ by
      have hne : q ≠ 0 := by simpa using hq
      have hpos : e q ≠ 0 := by have := he_ge q; omega
      rw [zero_pow hpos, mul_zero])
    hzρ

/-- Term-by-term first derivative of `genFunc₀` on the open unit disk `‖z‖ < 1`. -/
theorem hasDerivAt_genFunc₀ {N a : ℕ} (ha1 : 1 ≤ a) (haN : a ≤ N) {r u v w z : ℂ}
    (hu : ‖u‖ < genRadius r) (hv : ‖v‖ < genRadius r) (hw : ‖w‖ < genRadius r) (hz : ‖z‖ < 1) :
    HasDerivAt (genFunc₀ N a r u v w)
      (∑' q : ℕ, genFunc₀Coeff N a r u v w q * ((q * N + a : ℕ) : ℂ) *
        z ^ (q * N + a - 1)) z := by
  have hsum := summable_genFunc₀Coeff_norm ha1 haN hu hv hw
  set B := ∑' q : ℕ, ‖genFunc₀Coeff N a r u v w q‖
  have hB : 0 ≤ B := tsum_nonneg fun _ ↦ norm_nonneg _
  have hd := hasDerivAt_tsum_shift_pow (c := genFunc₀Coeff N a r u v w) (e := fun q ↦ q * N + a)
    (B := B) (d := 0) (M := N + a) hB
    (fun q ↦ by simp only [pow_zero, mul_one]; exact hsum.le_tsum q (fun _ _ ↦ norm_nonneg _))
    (fun q ↦ by nlinarith) (fun q ↦ by nlinarith) hz
  refine hd.congr_of_eventuallyEq ?_
  have hzball : z ∈ Metric.ball (0 : ℂ) 1 := by rwa [Metric.mem_ball, dist_zero_right]
  filter_upwards [Metric.isOpen_ball.mem_nhds hzball] with y hy
  rw [Metric.mem_ball, dist_zero_right] at hy
  exact genFunc₀_eq_tsum_pow ha1 haN hu hv hw hy.le

/-- Term-by-term second derivative of `genFunc₀` on the open unit disk `‖z‖ < 1`. -/
theorem hasDerivAt_deriv_genFunc₀ {N a : ℕ} (ha1 : 1 ≤ a) (haN : a ≤ N) {r u v w z : ℂ}
    (hu : ‖u‖ < genRadius r) (hv : ‖v‖ < genRadius r) (hw : ‖w‖ < genRadius r) (hz : ‖z‖ < 1) :
    HasDerivAt (deriv (genFunc₀ N a r u v w))
      (∑' q : ℕ, genFunc₀Coeff N a r u v w q * ((q * N + a : ℕ) : ℂ) *
        ((q * N + a - 1 : ℕ) : ℂ) * z ^ (q * N + a - 2)) z := by
  have hsum := summable_genFunc₀Coeff_norm ha1 haN hu hv hw
  set B := ∑' q : ℕ, ‖genFunc₀Coeff N a r u v w q‖
  have hB : 0 ≤ B := tsum_nonneg fun _ ↦ norm_nonneg _
  have hc : ∀ q : ℕ, ‖genFunc₀Coeff N a r u v w q * ((q * N + a : ℕ) : ℂ)‖ ≤
      (B * ((N + a : ℕ) : ℝ)) * (q + 1 : ℝ) ^ 1 := fun q ↦ by
    rw [norm_mul, Complex.norm_natCast, pow_one]
    have hqN : ((q * N + a : ℕ) : ℝ) ≤ ((N + a : ℕ) : ℝ) * (q + 1 : ℝ) := by
      exact_mod_cast (by nlinarith : q * N + a ≤ (N + a) * (q + 1))
    calc ‖genFunc₀Coeff N a r u v w q‖ * ((q * N + a : ℕ) : ℝ)
        ≤ B * (((N + a : ℕ) : ℝ) * (q + 1 : ℝ)) :=
          mul_le_mul (hsum.le_tsum q (fun _ _ ↦ norm_nonneg _)) hqN (by positivity) hB
      _ = B * ((N + a : ℕ) : ℝ) * (q + 1 : ℝ) := by ring
  have hd := hasDerivAt_tsum_shift_pow
    (c := fun q ↦ genFunc₀Coeff N a r u v w q * ((q * N + a : ℕ) : ℂ))
    (e := fun q ↦ q * N + a - 1) (B := B * ((N + a : ℕ) : ℝ)) (d := 1) (M := N + a)
    (by positivity) hc (fun q ↦ (Nat.sub_le _ 1).trans (by nlinarith))
    (fun q ↦ Nat.le_sub_of_add_le (by nlinarith : q + 1 ≤ q * N + a)) hz
  have hsub : ∀ q : ℕ, q * N + a - 1 - 1 = q * N + a - 2 := fun q ↦ by omega
  simp_rw [hsub] at hd
  refine hd.congr_of_eventuallyEq ?_
  have hzball : z ∈ Metric.ball (0 : ℂ) 1 := by rwa [Metric.mem_ball, dist_zero_right]
  filter_upwards [Metric.isOpen_ball.mem_nhds hzball] with y hy
  rw [Metric.mem_ball, dist_zero_right] at hy
  exact (hasDerivAt_genFunc₀ ha1 haN hu hv hw hy).deriv

/-! ### 3. Vieta Root Existence, Polydisk Bounds, and Non-Vanishing Denominators -/

/-- Existence of complex roots with prescribed sum `S` and product `P`. -/
theorem exists_vieta_roots (S P : ℂ) : ∃ x₁ x₂ : ℂ, x₁ + x₂ = S ∧ x₁ * x₂ = P := by
  set d := S ^ 2 - 4 * P
  have hsq : ∃ s : ℂ, s ^ 2 = d := by
    by_cases hd : d = 0
    · exact ⟨0, by simp [hd]⟩
    · refine ⟨Complex.exp (Complex.log d / 2), ?_⟩
      rw [← Complex.exp_nat_mul]
      have h2 : ((2 : ℕ) : ℂ) * (Complex.log d / 2) = Complex.log d := by push_cast; ring
      rw [h2, Complex.exp_log hd]
  rcases hsq with ⟨s, hs⟩
  refine ⟨(S + s) / 2, (S - s) / 2, by ring, ?_⟩
  calc ((S + s) / 2) * ((S - s) / 2) = (S ^ 2 - s ^ 2) / 4 := by ring
    _ = P := by rw [hs]; simp only [d]; ring

/-- Any complex roots with `‖x₁ + x₂‖ ≤ 1 / 4` and `‖x₁ * x₂‖ ≤ 1 / 32` satisfy
`‖x₁‖ < 1 / 2` and `‖x₂‖ < 1 / 2`. -/
theorem norm_vieta_root_lt_half {S P x₁ x₂ : ℂ} (hS : ‖S‖ ≤ 1 / 4) (hP : ‖P‖ ≤ 1 / 32)
    (hsum : x₁ + x₂ = S) (hprod : x₁ * x₂ = P) : ‖x₁‖ < 1 / 2 ∧ ‖x₂‖ < 1 / 2 := by
  have hroot : ∀ x : ℂ, x ^ 2 = S * x - P → ‖x‖ < 1 / 2 := fun x hx ↦ by
    by_contra hge; push Not at hge
    have h1 : ‖x‖ ^ 2 ≤ ‖S‖ * ‖x‖ + ‖P‖ := by
      calc ‖x‖ ^ 2 = ‖x ^ 2‖ := (norm_pow x 2).symm
        _ = ‖S * x - P‖ := by rw [hx]
        _ ≤ ‖S * x‖ + ‖P‖ := norm_sub_le _ _
        _ = ‖S‖ * ‖x‖ + ‖P‖ := by rw [norm_mul]
    nlinarith [norm_nonneg x]
  exact ⟨hroot x₁ (by rw [← hsum, ← hprod]; ring), hroot x₂ (by rw [← hsum, ← hprod]; ring)⟩

/-- Polydisk bound `‖α₁‖, ‖α₂‖ < 1 / 2` for the $\alpha$-parameters of Theorem 2.3. -/
theorem norm_alpha_lt_half {r u v w α₁ α₂ : ℂ}
    (hu : ‖u‖ < genRadius r) (hv : ‖v‖ < genRadius r) (hw : ‖w‖ < genRadius r)
    (hsum : α₁ + α₂ = u + v * r) (hprod : α₁ * α₂ = r * (u * v - w ^ 2)) :
    ‖α₁‖ < 1 / 2 ∧ ‖α₂‖ < 1 / 2 := by
  rw [genRadius_def] at hu hv hw
  have hR : (1 : ℝ) ≤ 1 + ‖r‖ := by linarith [norm_nonneg r]
  refine norm_vieta_root_lt_half ?_ ?_ hsum hprod
  · calc ‖u + v * r‖ ≤ ‖u‖ + ‖v‖ * ‖r‖ := (norm_add_le _ _).trans (by rw [norm_mul])
      _ ≤ (8 * (1 + ‖r‖))⁻¹ + (8 * (1 + ‖r‖))⁻¹ * ‖r‖ := by gcongr
      _ = 1 / 8 := by field_simp
      _ ≤ 1 / 4 := by norm_num
  · calc ‖r * (u * v - w ^ 2)‖ = ‖r‖ * ‖u * v - w ^ 2‖ := norm_mul _ _
      _ ≤ (1 + ‖r‖) * (‖u‖ * ‖v‖ + ‖w‖ ^ 2) :=
          mul_le_mul (by linarith) ((norm_sub_le _ _).trans (by rw [norm_mul, norm_pow]))
            (norm_nonneg _) (by positivity)
      _ ≤ (1 + ‖r‖) * ((8 * (1 + ‖r‖))⁻¹ * (8 * (1 + ‖r‖))⁻¹ + ((8 * (1 + ‖r‖))⁻¹) ^ 2) := by
          gcongr
      _ = (32 * (1 + ‖r‖))⁻¹ := by field_simp; ring
      _ ≤ 1 / 32 := by rw [one_div]; exact inv_anti₀ (by norm_num) (by linarith)

/-- Polydisk bound `‖β₁‖, ‖β₂‖ < 1 / 2` for the $\beta$-parameters of Theorem 2.3. -/
theorem norm_beta_lt_half {r u v w β₁ β₂ : ℂ}
    (hu : ‖u‖ < genRadius r) (hv : ‖v‖ < genRadius r) (hw : ‖w‖ < genRadius r)
    (hsum : β₁ + β₂ = -u + v * (1 - r)) (hprod : β₁ * β₂ = (r - 1) * (u * v - w ^ 2)) :
    ‖β₁‖ < 1 / 2 ∧ ‖β₂‖ < 1 / 2 := by
  rw [genRadius_def] at hu hv hw
  have hR : (1 : ℝ) ≤ 1 + ‖r‖ := by linarith [norm_nonneg r]
  have h1r : ‖1 - r‖ ≤ 1 + ‖r‖ := (norm_sub_le _ _).trans (by simp)
  have hr1 : ‖r - 1‖ ≤ 1 + ‖r‖ := (norm_sub_le _ _).trans (by simp [add_comm])
  refine norm_vieta_root_lt_half ?_ ?_ hsum hprod
  · calc ‖-u + v * (1 - r)‖ ≤ ‖u‖ + ‖v‖ * ‖1 - r‖ :=
          (norm_add_le _ _).trans (by rw [norm_neg, norm_mul])
      _ ≤ (8 * (1 + ‖r‖))⁻¹ + (8 * (1 + ‖r‖))⁻¹ * (1 + ‖r‖) := by gcongr
      _ = (2 + ‖r‖) / (8 * (1 + ‖r‖)) := by field_simp; ring
      _ ≤ (2 * (1 + ‖r‖)) / (8 * (1 + ‖r‖)) := by gcongr; linarith
      _ = 1 / 4 := by field_simp; ring
  · calc ‖(r - 1) * (u * v - w ^ 2)‖ = ‖r - 1‖ * ‖u * v - w ^ 2‖ := norm_mul _ _
      _ ≤ (1 + ‖r‖) * (‖u‖ * ‖v‖ + ‖w‖ ^ 2) := by
          gcongr; exact (norm_sub_le _ _).trans (by rw [norm_mul, norm_pow])
      _ ≤ (1 + ‖r‖) * ((8 * (1 + ‖r‖))⁻¹ * (8 * (1 + ‖r‖))⁻¹ + ((8 * (1 + ‖r‖))⁻¹) ^ 2) := by
          gcongr
      _ = (32 * (1 + ‖r‖))⁻¹ := by field_simp; ring
      _ ≤ 1 / 32 := by rw [one_div]; exact inv_anti₀ (by norm_num) (by linarith)

/-- Polydisk bound `‖γ₁‖, ‖γ₂‖ < 1 / 2` for the $\gamma$-parameters of Corollary 3.2. -/
theorem norm_gamma_lt_half {r u w γ₁ γ₂ : ℂ}
    (hu : ‖u‖ < genRadius r) (hw : ‖w‖ < genRadius r)
    (hsum : γ₁ + γ₂ = u) (hprod : γ₁ * γ₂ = (1 - r) * w ^ 2) :
    ‖γ₁‖ < 1 / 2 ∧ ‖γ₂‖ < 1 / 2 := by
  rw [genRadius_def] at hu hw
  have hR : (1 : ℝ) ≤ 1 + ‖r‖ := by linarith [norm_nonneg r]
  have h1r : ‖1 - r‖ ≤ 1 + ‖r‖ := (norm_sub_le _ _).trans (by simp)
  refine norm_vieta_root_lt_half ?_ ?_ hsum hprod
  · have : (8 * (1 + ‖r‖))⁻¹ ≤ 1 / 4 := by
      rw [one_div]; exact inv_anti₀ (by norm_num) (by linarith)
    linarith
  · calc ‖(1 - r) * w ^ 2‖ = ‖1 - r‖ * ‖w‖ ^ 2 := by rw [norm_mul, norm_pow]
      _ ≤ (1 + ‖r‖) * ((8 * (1 + ‖r‖))⁻¹) ^ 2 := by gcongr
      _ = (64 * (1 + ‖r‖))⁻¹ := by field_simp; ring
      _ ≤ 1 / 32 := by rw [one_div]; exact inv_anti₀ (by norm_num) (by linarith)

/-- Non-vanishing of shifted denominators $a + nN - \alpha$ for $1 \le a$ and $|\alpha| < 1/2$. -/
theorem add_mul_sub_ne_zero {N a : ℕ} (ha1 : 1 ≤ a) {α : ℂ} (hα : ‖α‖ < 1 / 2) (n : ℕ) :
    ((a : ℂ) + (n : ℂ) * (N : ℂ) - α) ≠ 0 := by
  intro h
  have hre := congrArg Complex.re h
  simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.natCast_re,
    Complex.natCast_im, mul_zero, sub_zero, Complex.zero_re] at hre
  have ha : (1 : ℝ) ≤ a := by exact_mod_cast ha1
  have hnN : (0 : ℝ) ≤ (n : ℝ) * (N : ℝ) := by positivity
  linarith [Complex.re_le_norm α]

/-- Non-vanishing of shifted denominators $a + nN + \beta$ for $1 \le a$ and $|\beta| < 1/2$. -/
theorem add_mul_add_ne_zero {N a : ℕ} (ha1 : 1 ≤ a) {β : ℂ} (hβ : ‖β‖ < 1 / 2) (n : ℕ) :
    ((a : ℂ) + (n : ℂ) * (N : ℂ) + β) ≠ 0 := by
  simpa only [sub_neg_eq_add] using
    add_mul_sub_ne_zero (N := N) ha1 (α := -β) (by rwa [norm_neg]) n

/-- Non-vanishing of hypergeometric bottom parameters $(a - \alpha) / N + 1 + n$ when
$1 \le a \le N$ and $|\alpha| < 1/2$. -/
theorem div_add_one_add_ne_zero {N a : ℕ} (ha1 : 1 ≤ a) (haN : a ≤ N) {α : ℂ}
    (hα : ‖α‖ < 1 / 2) (n : ℕ) :
    ((a : ℂ) - α) / (N : ℂ) + 1 + (n : ℂ) ≠ 0 := by
  intro h
  have hN : (N : ℂ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
  have hmul : ((a : ℂ) + ((n + 1 : ℕ) : ℂ) * (N : ℂ) - α) = 0 := by
    have h0 := congrArg (· * (N : ℂ)) h; simp only [zero_mul] at h0
    rw [← h0]; push_cast; field_simp [hN]; ring
  exact add_mul_sub_ne_zero ha1 hα (n + 1) hmul

/-- Non-vanishing of hypergeometric top parameters $(a + \beta) / N + n$ when $1 \le a \le N$
and $|\beta| < 1/2$. -/
theorem div_add_nat_ne_zero {N a : ℕ} (ha1 : 1 ≤ a) (haN : a ≤ N) {β : ℂ}
    (hβ : ‖β‖ < 1 / 2) (n : ℕ) :
    ((a : ℂ) + β) / (N : ℂ) + (n : ℂ) ≠ 0 := by
  intro h
  have hN : (N : ℂ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
  have hmul : ((a : ℂ) + (n : ℂ) * (N : ℂ) + β) = 0 := by
    have h0 := congrArg (· * (N : ℂ)) h; simp only [zero_mul] at h0
    rw [← h0]; field_simp [hN]; ring
  exact add_mul_add_ne_zero ha1 hβ n hmul

end Papers.arxiv_2504_14599
