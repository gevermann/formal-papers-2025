module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mihai Prunescu, Joseph M. Shunia, "On
   modular representations of C-recursive integer sequences", arXiv:2502.16928 (v1),
   https://arxiv.org/abs/2502.16928. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.LinearRecurrence.Basic
public import Mathlib.Algebra.Polynomial.Reverse
public import Mathlib.Analysis.Analytic.OfScalars
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Rat.Floor
public import Mathlib.RingTheory.PowerSeries.Basic

import PaperLib.Algebra.LinearRecurrence.Lucas
import Mathlib.Tactic.IntervalCases

/-!
# Technical Preparations for Modular Representations of C-Recursive Sequences

This module formalizes Section 2 (`main.tex:128–195`) of Mihai Prunescu and
Joseph M. Shunia, *On modular representations of C-recursive integer sequences*
(`arXiv:2502.16928v1`), under standard Lean axioms.

We establish:
1. The generating-function power series, convergence radius, and real evaluation API for natural
   number sequences `t : ℕ → ℕ`, with summability and complex-bridge lemmas guarding `tsum`.
2. Exponential upper bounds `‖t n‖ < g ^ (n + 1)` for C-finite sequences over `ℂ`, together with
   integer and natural specializations.
3. Generating-function floor-modulo extraction formulas
   `t n = ⌊c ^ (n ^ 2) * f(c ^ (-n))⌋ % c ^ n` under geometric and cube-root growth bounds.
4. Base monotonicity from `c` to any `d ≥ c` for all `m ≥ 2` (unconditionally from the
   floor-modulo representation), base monotonicity at `m = 1` under the cube-root growth condition
   or tail bound `< 1`, and a concrete positive C-finite counterexample at `m = 1` when only the
   representation at `c` is assumed.
5. Modular arithmetic identities converting floor-modulo representations into double-remainder
   (`mod-mod`) representations for negative and positive constant terms.

## Main declarations

* `Papers.arxiv_2502_16928.genFunSeries`, `Papers.arxiv_2502_16928.genFunRadius`,
  `Papers.arxiv_2502_16928.genFunEval`: power series, radius of convergence, and real series
  evaluation of a sequence `t : ℕ → ℕ`, together with `summable_genFun_of_lt_genFunRadius`,
  `summable_complex_genFun_of_lt_genFunRadius`, `ofReal_genFunEval_eq_tsum_complex`, and
  `le_genFunRadius_of_bound`.
* `Papers.arxiv_2502_16928.exists_norm_lt_pow_succ_of_isCFinite`,
  `Papers.arxiv_2502_16928.exists_abs_lt_pow_succ_of_isCFinite_int`,
  `Papers.arxiv_2502_16928.exists_lt_pow_succ_of_isCFinite_nat`: uniform geometric bound
  `‖t n‖ < g ^ (n + 1)` (`g ≥ 1`) for C-finite sequences.
* `Papers.arxiv_2502_16928.nat_eq_floor_mul_genFunEval_emod_of_lt_pow_sub_two`,
  `Papers.arxiv_2502_16928.nat_eq_floor_mul_genFunEval_emod_of_lt_rpow_div_three`:
  generating-function extraction formulas for `n ≥ m ≥ 2` and `n ≥ 1`.
* `Papers.arxiv_2502_16928.nat_eq_floor_mul_genFunEval_emod_of_ge`,
  `Papers.arxiv_2502_16928.nat_eq_floor_mul_genFunEval_emod_of_ge_one`,
  `Papers.arxiv_2502_16928.nat_eq_floor_mul_genFunEval_emod_of_ge_of_tail_lt_one`:
  monotonicity of the extraction base from `c` to `d ≥ c`.
* `Papers.arxiv_2502_16928.corBiggerBaseCounterexample`,
  `Papers.arxiv_2502_16928.corBiggerBaseCounterexample_spec`,
  `Papers.arxiv_2502_16928.corBiggerBaseCounterexample_genFun`,
  `Papers.arxiv_2502_16928.theoApplication_single_base_counterexample`: concrete C-finite
  counterexamples showing the failure of `m = 1` base monotonicity and bare single-base div-mod
  hypotheses.
* `Papers.arxiv_2502_16928.neg_floor_neg_div_eq_floor_div_add_one`,
  `Papers.arxiv_2502_16928.neg_ediv_neg_eq_ediv_add_one`,
  `Papers.arxiv_2502_16928.natCast_mul_emod_eq_of_lt`,
  `Papers.arxiv_2502_16928.nat_mul_mod_eq_of_lt`,
  `Papers.arxiv_2502_16928.add_one_emod_eq_of_not_modEq_sub_one`: elementary floor and modular
  identities.
* `Papers.arxiv_2502_16928.emod_emod_eq_abs_mul_of_neg`,
  `Papers.arxiv_2502_16928.neg_emod_emod_eq_mul_one_add_of_pos`: double-remainder reduction of
  `A % B % C` and `(-A) % B % C`.

## Source correspondence

* Lemma 2.1 (`main.tex:133–134`): `exists_norm_lt_pow_succ_of_isCFinite`,
  `exists_abs_lt_pow_succ_of_isCFinite_int`, `exists_lt_pow_succ_of_isCFinite_nat`.
* Theorem 2.1 (`main.tex:136–138`): `nat_eq_floor_mul_genFunEval_emod_of_lt_pow_sub_two`,
  `nat_eq_floor_mul_genFunEval_emod_of_lt_rpow_div_three`.
* Corollary 2.1 (`main.tex:142–144`): `nat_eq_floor_mul_genFunEval_emod_of_ge`,
  `nat_eq_floor_mul_genFunEval_emod_of_ge_one`,
  `nat_eq_floor_mul_genFunEval_emod_of_ge_of_tail_lt_one`, `corBiggerBaseCounterexample`,
  `corBiggerBaseCounterexample_spec`, `corBiggerBaseCounterexample_genFun`,
  `theoApplication_single_base_counterexample`.
* Lemma 2.2 (`main.tex:148–150`): `neg_floor_neg_div_eq_floor_div_add_one`,
  `neg_ediv_neg_eq_ediv_add_one`.
* Lemma 2.3 (`main.tex:151–153`): `natCast_mul_emod_eq_of_lt`, `nat_mul_mod_eq_of_lt`.
* Lemma 2.4 (`main.tex:154–156`): `add_one_emod_eq_of_not_modEq_sub_one`.
* Lemma 2.5 (`main.tex:160–172`): `emod_emod_eq_abs_mul_of_neg`,
  `neg_emod_emod_eq_mul_one_add_of_pos`.

## Notes on Corollary 2.1

* Corollary 2.1 (`main.tex:142–144`, `arXiv:2502.16928v1`, Section 2) states without
  qualification on `m` that if `t(n) = ⌊c^(n^2) f(c^(-n))⌋ mod c^n` holds for all `n ≥ m`, then it
  also holds for every `d ≥ c` and all `n ≥ m`. For `m ≥ 2` (`c ≥ 2`, `c^(-m) < R`), this holds
  unconditionally (`nat_eq_floor_mul_genFunEval_emod_of_ge`), because the `mod c^k` bounds force
  the series tail at index `n ≥ 2` to be strictly less than `c^n` and hence strictly less than `1`.
  At `m = 1`, however, the tail at `n = 1` can be a positive multiple of `c` (so its floor vanishes
  modulo `c` while failing to vanish modulo `d > c`): `corBiggerBaseCounterexample` (`t(0) = 3`,
  `t(1) = 2`, `t(n + 2) = t(n + 1) + t(n)`, generating function `(3 - z) / (1 - z - z^2)`)
  satisfies the formula at `c = 3` for all `n ≥ 1`, whereas at `d = 4, n = 1` one obtains
  `⌊4 * f(1/4)⌋ mod 4 = 16 mod 4 = 0 ≠ 2 = t(1)` (`corBiggerBaseCounterexample_spec`). At `m = 1`,
  monotonicity holds whenever the hypotheses of the second part of Theorem 2.1 are met
  (`nat_eq_floor_mul_genFunEval_emod_of_ge_one`) or whenever the series tail at `c` is strictly
  less than `1` (`nat_eq_floor_mul_genFunEval_emod_of_ge_of_tail_lt_one`).
-/

public section

namespace Papers.arxiv_2502_16928

/-! ### 1. Generating-function radius and real evaluation API -/

/-- The formal multilinear power series over `ℂ` associated to a natural-number sequence
`t : ℕ → ℕ`, with `k`-th scalar coefficient `(t k : ℂ)`. -/
noncomputable def genFunSeries (t : ℕ → ℕ) : FormalMultilinearSeries ℂ ℂ ℂ :=
  FormalMultilinearSeries.ofScalars ℂ (fun k ↦ (t k : ℂ))

/-- Definitional unfolding of `genFunSeries`. -/
theorem genFunSeries_def (t : ℕ → ℕ) :
    genFunSeries t = FormalMultilinearSeries.ofScalars ℂ (fun k ↦ (t k : ℂ)) := by
  rfl

/-- The radius of convergence at `0` in `ENNReal` of the generating function of `t : ℕ → ℕ`. -/
noncomputable def genFunRadius (t : ℕ → ℕ) : ENNReal :=
  (genFunSeries t).radius

/-- Definitional unfolding of `genFunRadius`. -/
theorem genFunRadius_def (t : ℕ → ℕ) :
    genFunRadius t = (genFunSeries t).radius := by
  rfl

/-- Real evaluation `∑' k : ℕ, (t k : ℝ) * x ^ k` of the generating function of `t : ℕ → ℕ` at
`x : ℝ`. -/
noncomputable def genFunEval (t : ℕ → ℕ) (x : ℝ) : ℝ :=
  ∑' k : ℕ, (t k : ℝ) * x ^ k

/-- Definitional unfolding of `genFunEval`. -/
theorem genFunEval_def (t : ℕ → ℕ) (x : ℝ) :
    genFunEval t x = ∑' k : ℕ, (t k : ℝ) * x ^ k := by
  rfl

/-- Evaluating `genFunEval t` at `0` recovers `(t 0 : ℝ)`. -/
@[simp, grind =]
theorem genFunEval_zero (t : ℕ → ℕ) : genFunEval t 0 = t 0 := by
  rw [genFunEval_def, tsum_eq_single 0]
  · simp
  · intro k hk
    rw [zero_pow hk, mul_zero]

/-- For every `x ≥ 0`, `genFunEval t x` is nonnegative. -/
theorem genFunEval_nonneg {t : ℕ → ℕ} {x : ℝ} (hx : 0 ≤ x) : 0 ≤ genFunEval t x := by
  rw [genFunEval_def]
  exact tsum_nonneg fun k ↦ mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hx k)

/-- Complex summability of `k ↦ (t k : ℂ) * z ^ k` inside the disk of radius `genFunRadius t`. -/
theorem summable_complex_genFun_of_lt_genFunRadius {t : ℕ → ℕ} {z : ℂ}
    (hz : (‖z‖₊ : ENNReal) < genFunRadius t) :
    Summable (fun k : ℕ ↦ (t k : ℂ) * z ^ k) := by
  have hnorm : Summable (fun k : ℕ ↦ ‖genFunSeries t k‖ * (‖z‖₊ : ℝ) ^ k) :=
    (genFunSeries t).summable_norm_mul_pow hz
  refine Summable.of_norm ?_
  refine hnorm.congr fun k ↦ ?_
  rw [genFunSeries_def, FormalMultilinearSeries.ofScalars_norm, norm_mul, norm_pow, coe_nnNorm]

/-- Real summability of `k ↦ (t k : ℝ) * x ^ k` whenever `ENNReal.ofReal |x| < genFunRadius t`. -/
theorem summable_genFun_of_lt_genFunRadius {t : ℕ → ℕ} {x : ℝ}
    (hx : ENNReal.ofReal |x| < genFunRadius t) :
    Summable (fun k : ℕ ↦ (t k : ℝ) * x ^ k) := by
  have hz : (‖(x : ℂ)‖₊ : ENNReal) < genFunRadius t := by
    rwa [← ENNReal.ofReal_coe_nnreal, coe_nnNorm, Complex.norm_real, Real.norm_eq_abs]
  have hc := summable_complex_genFun_of_lt_genFunRadius hz
  have hre := Complex.reCLM.summable hc
  refine hre.congr fun k ↦ ?_
  have hcast : (((t k : ℝ) * x ^ k : ℝ) : ℂ) = (t k : ℂ) * (x : ℂ) ^ k := by
    push_cast
    rfl
  rw [← hcast, Complex.reCLM_apply, Complex.ofReal_re]

/-- Coercion bridge identifying `(genFunEval t x : ℂ)` with the complex power series sum at
`(x : ℂ)` inside the radius of convergence. -/
theorem ofReal_genFunEval_eq_tsum_complex {t : ℕ → ℕ} {x : ℝ}
    (hx : ENNReal.ofReal |x| < genFunRadius t) :
    (genFunEval t x : ℂ) = ∑' k : ℕ, (t k : ℂ) * (x : ℂ) ^ k := by
  have hs := (summable_genFun_of_lt_genFunRadius hx).hasSum
  have hc : HasSum (fun k : ℕ ↦ (t k : ℂ) * (x : ℂ) ^ k) (genFunEval t x : ℂ) := by
    refine (Complex.ofRealCLM.hasSum hs).congr_fun fun k ↦ ?_
    simp
  exact hc.tsum_eq.symm

/-- If `(t k : ℝ) ≤ C * B ^ k` for all `k` with `B > 0`, then `ENNReal.ofReal B⁻¹` is a lower bound
for `genFunRadius t`. -/
theorem le_genFunRadius_of_bound {t : ℕ → ℕ} {C B : ℝ} (hB : 0 < B)
    (h : ∀ k, (t k : ℝ) ≤ C * B ^ k) :
    ENNReal.ofReal B⁻¹ ≤ genFunRadius t := by
  let r : NNReal := ⟨B⁻¹, inv_nonneg.mpr hB.le⟩
  rw [ENNReal.ofReal_eq_coe_nnreal (inv_nonneg.mpr hB.le)]
  refine (genFunSeries t).le_radius_of_bound C (r := r) fun k ↦ ?_
  rw [genFunSeries_def, FormalMultilinearSeries.ofScalars_norm]
  have htk : ‖(t k : ℂ)‖ = (t k : ℝ) := by simp
  rw [htk]
  change (t k : ℝ) * B⁻¹ ^ k ≤ C
  rw [inv_pow, ← div_eq_mul_inv, div_le_iff₀ (pow_pos hB k)]
  exact h k

/-! ### 2. Exponential upper bounds for C-finite sequences -/

/-- Every C-finite complex sequence `t : ℕ → ℂ` satisfies a strict geometric bound
`‖t n‖ < (g : ℝ) ^ (n + 1)` for some natural number `g ≥ 1`. -/
theorem exists_norm_lt_pow_succ_of_isCFinite {t : ℕ → ℂ} (ht : LinearRecurrence.IsCFinite t) :
    ∃ g : ℕ, 1 ≤ g ∧ ∀ n : ℕ, ‖t n‖ < (g : ℝ) ^ (n + 1) := by
  obtain ⟨E, hE⟩ := (LinearRecurrence.isCFinite_iff t).mp ht
  set d := E.order
  let M₀ : ℝ := 1 + ∑ k ∈ Finset.range d, ‖t k‖
  let M₁ : ℝ := 1 + ∑ i : Fin d, ‖E.coeffs i‖
  let g : ℕ := max 1 ⌈max M₀ M₁⌉₊
  have hg1 : 1 ≤ g := le_max_left _ _
  have hg_real : (1 : ℝ) ≤ (g : ℝ) := by exact_mod_cast hg1
  have hg_pos : (0 : ℝ) < (g : ℝ) := lt_of_lt_of_le zero_lt_one hg_real
  have hg_max : max M₀ M₁ ≤ (g : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 1 ⌈max M₀ M₁⌉₊)
  have hM₀ : M₀ ≤ (g : ℝ) := (le_max_left _ _).trans hg_max
  have hM₁ : M₁ ≤ (g : ℝ) := (le_max_right _ _).trans hg_max
  refine ⟨g, hg1, fun n ↦ ?_⟩
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hnd : n < d
    · have hle : ‖t n‖ ≤ ∑ k ∈ Finset.range d, ‖t k‖ :=
        Finset.single_le_sum (fun _ _ ↦ norm_nonneg _) (Finset.mem_range.mpr hnd)
      have hlt_g : ‖t n‖ < (g : ℝ) := by linarith
      calc ‖t n‖ < (g : ℝ) ^ 1 := by simpa using hlt_g
        _ ≤ (g : ℝ) ^ (n + 1) := pow_le_pow_right₀ hg_real (Nat.le_add_left 1 n)
    · have hdn : d ≤ n := Nat.le_of_not_lt hnd
      set m := n - d
      have hmn : n = m + d := (Nat.sub_add_cancel hdn).symm
      rw [hmn, hE m]
      calc ‖∑ i : Fin d, E.coeffs i * t (m + i)‖
          ≤ ∑ i : Fin d, ‖E.coeffs i * t (m + i)‖ := norm_sum_le _ _
        _ = ∑ i : Fin d, ‖E.coeffs i‖ * ‖t (m + i)‖ := by simp_rw [norm_mul]
        _ ≤ ∑ i : Fin d, ‖E.coeffs i‖ * (g : ℝ) ^ (m + d) := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            have hlt_n : m + i < n := by omega
            have hih := (ih (m + i) hlt_n).le
            have hexp : (g : ℝ) ^ (m + i + 1) ≤ (g : ℝ) ^ (m + d) :=
              pow_le_pow_right₀ hg_real (by omega)
            exact mul_le_mul_of_nonneg_left (hih.trans hexp) (norm_nonneg _)
        _ = (∑ i : Fin d, ‖E.coeffs i‖) * (g : ℝ) ^ (m + d) := (Finset.sum_mul _ _ _).symm
        _ < (g : ℝ) * (g : ℝ) ^ (m + d) := by
            have hsum_lt : ∑ i : Fin d, ‖E.coeffs i‖ < (g : ℝ) := by linarith
            exact mul_lt_mul_of_pos_right hsum_lt (pow_pos hg_pos (m + d))
        _ = (g : ℝ) ^ (m + d + 1) := (pow_succ' (g : ℝ) (m + d)).symm

/-- Every C-finite integer sequence `t : ℕ → ℤ` satisfies `|t n| < (g : ℤ) ^ (n + 1)` for some
natural number `g ≥ 1`. -/
theorem exists_abs_lt_pow_succ_of_isCFinite_int {t : ℕ → ℤ} (ht : LinearRecurrence.IsCFinite t) :
    ∃ g : ℕ, 1 ≤ g ∧ ∀ n : ℕ, |t n| < (g : ℤ) ^ (n + 1) := by
  obtain ⟨g, hg1, hbound⟩ := exists_norm_lt_pow_succ_of_isCFinite (ht.map (Int.castRingHom ℂ))
  refine ⟨g, hg1, fun n ↦ ?_⟩
  have hn := hbound n
  change ‖(t n : ℂ)‖ < (g : ℝ) ^ (n + 1) at hn
  rw [Complex.norm_intCast, ← Int.cast_abs] at hn
  have hcast : ((|t n| : ℤ) : ℝ) < (((g : ℤ) ^ (n + 1) : ℤ) : ℝ) := by simpa using hn
  exact Int.cast_lt.mp hcast

/-- Every natural-number sequence `t : ℕ → ℕ` that is C-finite over `ℤ` satisfies
`t n < g ^ (n + 1)` for some natural number `g ≥ 1`. -/
theorem exists_lt_pow_succ_of_isCFinite_nat {t : ℕ → ℕ}
    (ht : LinearRecurrence.IsCFinite (fun n ↦ (t n : ℤ))) :
    ∃ g : ℕ, 1 ≤ g ∧ ∀ n : ℕ, t n < g ^ (n + 1) := by
  obtain ⟨g, hg1, hbound⟩ := exists_abs_lt_pow_succ_of_isCFinite_int ht
  refine ⟨g, hg1, fun n ↦ ?_⟩
  have hn := hbound n
  rw [abs_of_nonneg (Nat.cast_nonneg (t n))] at hn
  have hcast : ((t n : ℕ) : ℤ) < ((g ^ (n + 1) : ℕ) : ℤ) := by simpa using hn
  exact Nat.cast_lt.mp hcast

/-! ### 3. Generating-function floor-modulo extraction and base monotonicity -/

private noncomputable def genFunTail (t : ℕ → ℕ) (c n : ℕ) : ℝ :=
  ∑' j : ℕ, (t (n + 1 + j) : ℝ) * (((c : ℝ) ^ n)⁻¹) ^ (j + 1)

private lemma genFunTail_nonneg (t : ℕ → ℕ) (c n : ℕ) : 0 ≤ genFunTail t c n :=
  tsum_nonneg fun j ↦
    mul_nonneg (Nat.cast_nonneg _)
      (pow_nonneg (inv_nonneg.mpr (pow_nonneg (Nat.cast_nonneg c) n)) (j + 1))

private lemma ofReal_abs_pow_inv_eq {c : ℕ} (hc : 1 ≤ c) (n : ℕ) :
    ENNReal.ofReal |(((c : ℝ) ^ n)⁻¹)| = ((c : ENNReal) ^ n)⁻¹ := by
  have hc_pos : (0 : ℝ) < (c : ℝ) := by exact_mod_cast hc
  have hpow_pos : (0 : ℝ) < (c : ℝ) ^ n := pow_pos hc_pos n
  rw [abs_of_pos (inv_pos.mpr hpow_pos), ENNReal.ofReal_inv_of_pos hpow_pos,
    ENNReal.ofReal_pow hc_pos.le n, ENNReal.ofReal_natCast]

private lemma inv_pow_le_inv_pow_ennreal {c d m n : ℕ} (hc : 1 ≤ c) (hcd : c ≤ d) (hmn : m ≤ n) :
    ((d : ENNReal) ^ n)⁻¹ ≤ ((c : ENNReal) ^ m)⁻¹ := by
  have hc1 : (1 : ENNReal) ≤ (c : ENNReal) := by exact_mod_cast hc
  have hcd' : (c : ENNReal) ≤ (d : ENNReal) := by exact_mod_cast hcd
  have h1 : (c : ENNReal) ^ m ≤ (c : ENNReal) ^ n := pow_le_pow_right' hc1 hmn
  have h2 : (c : ENNReal) ^ n ≤ (d : ENNReal) ^ n := pow_le_pow_left' hcd' n
  exact ENNReal.inv_le_inv.mpr (h1.trans h2)

private lemma summable_at_pow_inv {t : ℕ → ℕ} {c m n : ℕ} (hc : 1 ≤ c) (hmn : m ≤ n)
    (hR : ((c : ENNReal) ^ m)⁻¹ < genFunRadius t) :
    Summable (fun k : ℕ ↦ (t k : ℝ) * (((c : ℝ) ^ n)⁻¹) ^ k) := by
  refine summable_genFun_of_lt_genFunRadius ?_
  rw [ofReal_abs_pow_inv_eq hc n]
  exact (inv_pow_le_inv_pow_ennreal hc (le_refl c) hmn).trans_lt hR

private lemma pow_sq_mul_inv_pow_tail {c : ℕ} (hc : 1 ≤ c) (n j : ℕ) :
    (c : ℝ) ^ (n ^ 2) * (((c : ℝ) ^ n)⁻¹) ^ (n + 1 + j) = (((c : ℝ) ^ n)⁻¹) ^ (j + 1) := by
  have hc0 : (c : ℝ) ≠ 0 := by
    have : (0 : ℝ) < (c : ℝ) := by exact_mod_cast hc
    exact this.ne'
  have hexp : n + 1 + j = n + (j + 1) := by omega
  rw [hexp, pow_add, inv_pow, ← pow_mul, ← sq, ← mul_assoc,
    mul_inv_cancel₀ (pow_ne_zero (n ^ 2) hc0), one_mul]

private lemma summable_genFunTail {t : ℕ → ℕ} {c n : ℕ} (hc : 1 ≤ c)
    (hs : Summable (fun k : ℕ ↦ (t k : ℝ) * (((c : ℝ) ^ n)⁻¹) ^ k)) :
    Summable (fun j : ℕ ↦ (t (n + 1 + j) : ℝ) * (((c : ℝ) ^ n)⁻¹) ^ (j + 1)) := by
  have hshift : Summable (fun j : ℕ ↦ (t (n + 1 + j) : ℝ) * (((c : ℝ) ^ n)⁻¹) ^ (n + 1 + j)) :=
    hs.comp_injective (add_right_injective (n + 1))
  refine (hshift.mul_left ((c : ℝ) ^ (n ^ 2))).congr fun j ↦ ?_
  calc (c : ℝ) ^ (n ^ 2) * ((t (n + 1 + j) : ℝ) * (((c : ℝ) ^ n)⁻¹) ^ (n + 1 + j))
      = (t (n + 1 + j) : ℝ) * ((c : ℝ) ^ (n ^ 2) * (((c : ℝ) ^ n)⁻¹) ^ (n + 1 + j)) := by ring
    _ = (t (n + 1 + j) : ℝ) * (((c : ℝ) ^ n)⁻¹) ^ (j + 1) := by
        rw [pow_sq_mul_inv_pow_tail hc n j]

private lemma floor_mul_genFunEval_emod_eq {t : ℕ → ℕ} {c n : ℕ} (hc : 1 ≤ c)
    (hs : Summable (fun k : ℕ ↦ (t k : ℝ) * (((c : ℝ) ^ n)⁻¹) ^ k)) :
    ⌊(c : ℝ) ^ (n ^ 2) * genFunEval t (((c : ℝ) ^ n)⁻¹)⌋ % (c : ℤ) ^ n =
      ((t n : ℤ) + ⌊genFunTail t c n⌋) % (c : ℤ) ^ n := by
  have hc0 : (c : ℝ) ≠ 0 := by
    have : (0 : ℝ) < (c : ℝ) := by exact_mod_cast hc
    exact this.ne'
  have hsplit := hs.sum_add_tsum_nat_add (n + 1)
  rw [genFunEval_def, ← hsplit, mul_add]
  have htail_eq :
      (c : ℝ) ^ (n ^ 2) * ∑' j : ℕ, (t (j + (n + 1)) : ℝ) * (((c : ℝ) ^ n)⁻¹) ^ (j + (n + 1)) =
        genFunTail t c n := by
    rw [← tsum_mul_left]
    refine tsum_congr fun j ↦ ?_
    rw [add_comm j (n + 1)]
    calc (c : ℝ) ^ (n ^ 2) * ((t (n + 1 + j) : ℝ) * (((c : ℝ) ^ n)⁻¹) ^ (n + 1 + j))
        = (t (n + 1 + j) : ℝ) * ((c : ℝ) ^ (n ^ 2) * (((c : ℝ) ^ n)⁻¹) ^ (n + 1 + j)) := by ring
      _ = (t (n + 1 + j) : ℝ) * (((c : ℝ) ^ n)⁻¹) ^ (j + 1) := by
          rw [pow_sq_mul_inv_pow_tail hc n j]
  let M : ℤ := ∑ k ∈ Finset.range n, (t k : ℤ) * (c : ℤ) ^ (n ^ 2 - n * k - n)
  have hfin_eq :
      (c : ℝ) ^ (n ^ 2) * ∑ k ∈ Finset.range (n + 1), (t k : ℝ) * (((c : ℝ) ^ n)⁻¹) ^ k =
        (((c : ℤ) ^ n * M + (t n : ℤ) : ℤ) : ℝ) := by
    rw [Finset.sum_range_succ, mul_add, Finset.mul_sum]
    have hlast : (c : ℝ) ^ (n ^ 2) * ((t n : ℝ) * (((c : ℝ) ^ n)⁻¹) ^ n) = (t n : ℝ) := by
      rw [inv_pow, ← pow_mul, ← sq]
      calc (c : ℝ) ^ (n ^ 2) * ((t n : ℝ) * ((c : ℝ) ^ (n ^ 2))⁻¹)
          = (t n : ℝ) * ((c : ℝ) ^ (n ^ 2) * ((c : ℝ) ^ (n ^ 2))⁻¹) := by ring
        _ = (t n : ℝ) := by rw [mul_inv_cancel₀ (pow_ne_zero (n ^ 2) hc0), mul_one]
    have hinit :
        ∑ k ∈ Finset.range n, (c : ℝ) ^ (n ^ 2) * ((t k : ℝ) * (((c : ℝ) ^ n)⁻¹) ^ k) =
          (((c : ℤ) ^ n * M : ℤ) : ℝ) := by
      simp only [M, Finset.mul_sum, Int.cast_sum, Int.cast_mul, Int.cast_pow, Int.cast_natCast]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkn : k + 1 ≤ n := Finset.mem_range.mp hk
      have hnk : n * k + n ≤ n ^ 2 := by
        calc n * k + n = n * (k + 1) := by ring
          _ ≤ n * n := Nat.mul_le_mul_left n hkn
          _ = n ^ 2 := (sq n).symm
      have hexp : n ^ 2 = (n + (n ^ 2 - n * k - n)) + n * k := by omega
      rw [inv_pow, ← pow_mul]
      calc (c : ℝ) ^ (n ^ 2) * ((t k : ℝ) * ((c : ℝ) ^ (n * k))⁻¹)
          = (t k : ℝ) * (((c : ℝ) ^ (n + (n ^ 2 - n * k - n)) * (c : ℝ) ^ (n * k)) *
              ((c : ℝ) ^ (n * k))⁻¹) := by rw [← pow_add, ← hexp]; ring
        _ = (t k : ℝ) * (c : ℝ) ^ (n + (n ^ 2 - n * k - n)) := by
            rw [mul_assoc, mul_inv_cancel₀ (pow_ne_zero (n * k) hc0), mul_one]
        _ = (c : ℝ) ^ n * ((t k : ℝ) * (c : ℝ) ^ (n ^ 2 - n * k - n)) := by rw [pow_add]; ring
    rw [hinit, hlast, Int.cast_add, Int.cast_natCast]
  rw [htail_eq, hfin_eq, Int.floor_intCast_add, add_assoc, Int.mul_add_emod_self_left]

private lemma eq_floor_mul_genFunEval_emod_of_tail_lt_one {t : ℕ → ℕ} {c n : ℕ} (hc : 1 ≤ c)
    (hs : Summable (fun k : ℕ ↦ (t k : ℝ) * (((c : ℝ) ^ n)⁻¹) ^ k)) (htn : t n < c ^ n)
    (htail : genFunTail t c n < 1) :
    (t n : ℤ) = ⌊(c : ℝ) ^ (n ^ 2) * genFunEval t (((c : ℝ) ^ n)⁻¹)⌋ % (c : ℤ) ^ n := by
  rw [floor_mul_genFunEval_emod_eq hc hs]
  have hfl : ⌊genFunTail t c n⌋ = 0 :=
    Int.floor_eq_iff.mpr ⟨by simpa using genFunTail_nonneg t c n, by simpa using htail⟩
  rw [hfl, add_zero]
  have hlt_int : (t n : ℤ) < (c : ℤ) ^ n := by exact_mod_cast htn
  exact (Int.emod_eq_of_lt (Nat.cast_nonneg (t n)) hlt_int).symm

/-- **Generating-function floor-modulo extraction (exponential bound).** If `c ≥ 2`, `n ≥ m ≥ 2`,
`((c : ENNReal) ^ m)⁻¹ < genFunRadius t`, and `t k < c ^ (k - 2)` for every `k ≥ m`, then
`(t n : ℤ) = ⌊(c : ℝ) ^ (n ^ 2) * genFunEval t (((c : ℝ) ^ n)⁻¹)⌋ % (c : ℤ) ^ n`. -/
theorem nat_eq_floor_mul_genFunEval_emod_of_lt_pow_sub_two {t : ℕ → ℕ} {c m n : ℕ} (hc : 2 ≤ c)
    (hm : 2 ≤ m) (hmn : m ≤ n) (hR : ((c : ENNReal) ^ m)⁻¹ < genFunRadius t)
    (ht : ∀ k : ℕ, m ≤ k → t k < c ^ (k - 2)) :
    (t n : ℤ) = ⌊(c : ℝ) ^ (n ^ 2) * genFunEval t (((c : ℝ) ^ n)⁻¹)⌋ % (c : ℤ) ^ n := by
  have hc1 : 1 ≤ c := le_trans (by decide : 1 ≤ 2) hc
  have hn2 : 2 ≤ n := le_trans hm hmn
  have hc_real : (2 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc
  have hc_pos : (0 : ℝ) < (c : ℝ) := by linarith
  have hs := summable_at_pow_inv hc1 hmn hR
  have htn : t n < c ^ n :=
    (ht n hmn).trans_le (Nat.pow_le_pow_right hc1 (Nat.sub_le n 2))
  refine eq_floor_mul_genFunEval_emod_of_tail_lt_one hc1 hs htn ?_
  set q : ℝ := ((c : ℝ) ^ (n - 1))⁻¹
  have hc_pow_ge : (c : ℝ) ≤ (c : ℝ) ^ (n - 1) := by
    simpa using pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ (c : ℝ)) (by omega : 1 ≤ n - 1)
  have hq_nonneg : 0 ≤ q := inv_nonneg.mpr (by linarith)
  have hq_le_inv_c : q ≤ (c : ℝ)⁻¹ := inv_anti₀ hc_pos hc_pow_ge
  have hq_lt_one : q < 1 := by
    have hinv_le : (c : ℝ)⁻¹ ≤ 1 / 2 := by
      rw [one_div]
      exact inv_anti₀ zero_lt_two hc_real
    linarith
  have hgeom : Summable (fun j : ℕ ↦ (c : ℝ)⁻¹ * q ^ j) :=
    (summable_geometric_of_lt_one hq_nonneg hq_lt_one).mul_left (c : ℝ)⁻¹
  have hterm_id (j : ℕ) :
      (c : ℝ) ^ (n - 1 + j) * (((c : ℝ) ^ n)⁻¹) ^ (j + 1) = (c : ℝ)⁻¹ * q ^ j := by
    have hn_eq : n = (n - 1) + 1 := by omega
    have hc_pow_n : (c : ℝ) ^ n = (c : ℝ) ^ (n - 1) * (c : ℝ) := by
      conv_lhs => rw [hn_eq, pow_succ]
    have hstep : (c : ℝ) * ((c : ℝ) ^ n)⁻¹ = q := by
      rw [hc_pow_n, mul_inv, mul_comm ((c : ℝ) ^ (n - 1))⁻¹, ← mul_assoc,
        mul_inv_cancel₀ hc_pos.ne', one_mul]
    calc (c : ℝ) ^ (n - 1 + j) * (((c : ℝ) ^ n)⁻¹) ^ (j + 1)
        = ((c : ℝ) ^ (n - 1) * ((c : ℝ) ^ n)⁻¹) * ((c : ℝ) * ((c : ℝ) ^ n)⁻¹) ^ j := by
            rw [pow_add, pow_succ', mul_pow]
            ring
      _ = (c : ℝ)⁻¹ * q ^ j := by
          rw [hstep, hc_pow_n, mul_inv, ← mul_assoc,
            mul_inv_cancel₀ (pow_ne_zero (n - 1) hc_pos.ne'), one_mul]
  have hle (j : ℕ) :
      (t (n + 1 + j) : ℝ) * (((c : ℝ) ^ n)⁻¹) ^ (j + 1) ≤ (c : ℝ)⁻¹ * q ^ j := by
    have hk : t (n + 1 + j) < c ^ (n + 1 + j - 2) :=
      ht (n + 1 + j) (le_trans hmn (by omega))
    have hidx : n + 1 + j - 2 = n - 1 + j := by omega
    rw [hidx] at hk
    have hk_real : (t (n + 1 + j) : ℝ) ≤ (c : ℝ) ^ (n - 1 + j) := by exact_mod_cast hk.le
    calc (t (n + 1 + j) : ℝ) * (((c : ℝ) ^ n)⁻¹) ^ (j + 1)
        ≤ (c : ℝ) ^ (n - 1 + j) * (((c : ℝ) ^ n)⁻¹) ^ (j + 1) :=
          mul_le_mul_of_nonneg_right hk_real
            (pow_nonneg (inv_nonneg.mpr (pow_nonneg hc_pos.le n)) (j + 1))
      _ = (c : ℝ)⁻¹ * q ^ j := hterm_id j
  have hlt0 : (t (n + 1 + 0) : ℝ) * (((c : ℝ) ^ n)⁻¹) ^ (0 + 1) < (c : ℝ)⁻¹ * q ^ 0 := by
    have hk : t (n + 1) < c ^ (n + 1 - 2) := ht (n + 1) (le_trans hmn (Nat.le_succ n))
    have hidx : n + 1 - 2 = n - 1 := by omega
    rw [hidx] at hk
    have hk_real : (t (n + 1) : ℝ) < (c : ℝ) ^ (n - 1) := by exact_mod_cast hk
    have hpos_inv : (0 : ℝ) < (((c : ℝ) ^ n)⁻¹) ^ 1 := by positivity
    calc (t (n + 1 + 0) : ℝ) * (((c : ℝ) ^ n)⁻¹) ^ (0 + 1)
        < (c : ℝ) ^ (n - 1 + 0) * (((c : ℝ) ^ n)⁻¹) ^ (0 + 1) := by
          simpa using mul_lt_mul_of_pos_right hk_real hpos_inv
      _ = (c : ℝ)⁻¹ * q ^ 0 := hterm_id 0
  have htail_lt : genFunTail t c n < ∑' j : ℕ, (c : ℝ)⁻¹ * q ^ j :=
    (summable_genFunTail hc1 hs).tsum_lt_tsum hle hlt0 hgeom (i := 0)
  have hsum_le_one : (∑' j : ℕ, (c : ℝ)⁻¹ * q ^ j) ≤ 1 := by
    rw [tsum_mul_left, tsum_geometric_of_lt_one hq_nonneg hq_lt_one, ← mul_inv]
    have hprod_ge : 1 ≤ (c : ℝ) * (1 - q) := by
      have hsub : 1 - (c : ℝ)⁻¹ ≤ 1 - q := by linarith
      calc (1 : ℝ) ≤ (c : ℝ) - 1 := by linarith
        _ = (c : ℝ) * (1 - (c : ℝ)⁻¹) := by
            rw [mul_sub, mul_one, mul_inv_cancel₀ hc_pos.ne']
        _ ≤ (c : ℝ) * (1 - q) := mul_le_mul_of_nonneg_left hsub hc_pos.le
    simpa using inv_anti₀ zero_lt_one hprod_ge
  exact htail_lt.trans_le hsum_le_one

/-- **Generating-function floor-modulo extraction (cube-root bound).** If `c ≥ 8`,
`(c : ENNReal)⁻¹ < genFunRadius t`, and `(t k : ℝ) < (c : ℝ) ^ ((k : ℝ) / 3)` for every `k ≥ 1`,
then `(t n : ℤ) = ⌊(c : ℝ) ^ (n ^ 2) * genFunEval t (((c : ℝ) ^ n)⁻¹)⌋ % (c : ℤ) ^ n` for every
`n ≥ 1`. -/
theorem nat_eq_floor_mul_genFunEval_emod_of_lt_rpow_div_three {t : ℕ → ℕ} {c : ℕ} (hc : 8 ≤ c)
    (hR : (c : ENNReal)⁻¹ < genFunRadius t)
    (ht : ∀ k : ℕ, 1 ≤ k → (t k : ℝ) < (c : ℝ) ^ ((k : ℝ) / 3)) {n : ℕ} (hn : 1 ≤ n) :
    (t n : ℤ) = ⌊(c : ℝ) ^ (n ^ 2) * genFunEval t (((c : ℝ) ^ n)⁻¹)⌋ % (c : ℤ) ^ n := by
  have hc1 : 1 ≤ c := le_trans (by decide : 1 ≤ 8) hc
  have hR1 : ((c : ENNReal) ^ 1)⁻¹ < genFunRadius t := by simpa using hR
  have hs := summable_at_pow_inv hc1 hn hR1
  have hc_real : (8 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc
  have hc_nonneg : (0 : ℝ) ≤ (c : ℝ) := by linarith
  set a : ℝ := (c : ℝ) ^ ((1 : ℝ) / 3)
  have ha_nonneg : 0 ≤ a := Real.rpow_nonneg hc_nonneg _
  have ha_pow (k : ℕ) : a ^ k = (c : ℝ) ^ ((k : ℝ) / 3) := by
    rw [← Real.rpow_natCast a k, ← Real.rpow_mul hc_nonneg]
    congr 1
    ring
  have ha_cube : a ^ 3 = (c : ℝ) := by
    rw [ha_pow 3]
    norm_num
  have ha_ge_two : (2 : ℝ) ≤ a := by
    by_contra! hlt
    have hcube_lt : a ^ 3 < (2 : ℝ) ^ 3 := pow_lt_pow_left₀ hlt ha_nonneg (by decide)
    linarith [ha_cube]
  have ha_pos : 0 < a := by linarith
  have htn : t n < c ^ n := by
    have htn_r : (t n : ℝ) < (c : ℝ) ^ ((n : ℝ) / 3) := ht n hn
    have hle_pow : (c : ℝ) ^ ((n : ℝ) / 3) ≤ ((c ^ n : ℕ) : ℝ) := by
      rw [← ha_pow n, Nat.cast_pow, ← ha_cube, ← pow_mul]
      exact pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ a) (by omega)
    exact_mod_cast htn_r.trans_le hle_pow
  refine eq_floor_mul_genFunEval_emod_of_tail_lt_one hc1 hs htn ?_
  have hgeom : Summable (fun j : ℕ ↦ (1 / 2 : ℝ) * (1 / 4 : ℝ) ^ j) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left (1 / 2 : ℝ)
  have hinv_a : a⁻¹ ≤ 1 / 2 := by
    rw [one_div]
    exact inv_anti₀ zero_lt_two ha_ge_two
  have hinv_a2 : (a ^ 2)⁻¹ ≤ 1 / 4 := by
    have ha2 : (4 : ℝ) ≤ a ^ 2 := by nlinarith
    have h4 : (1 / 4 : ℝ) = (4 : ℝ)⁻¹ := by norm_num
    rw [h4]
    exact inv_anti₀ (by norm_num) ha2
  have hterm_lt (j : ℕ) :
      (t (n + 1 + j) : ℝ) * (((c : ℝ) ^ n)⁻¹) ^ (j + 1) < (1 / 2 : ℝ) * (1 / 4 : ℝ) ^ j := by
    have hk : (t (n + 1 + j) : ℝ) < a ^ (n + 1 + j) := by
      rw [ha_pow]
      exact ht (n + 1 + j) (by omega)
    have hpos_inv : (0 : ℝ) < (((c : ℝ) ^ n)⁻¹) ^ (j + 1) := by positivity
    have hstep1 :
        (t (n + 1 + j) : ℝ) * (((c : ℝ) ^ n)⁻¹) ^ (j + 1) <
          a ^ (n + 1 + j) * (((c : ℝ) ^ n)⁻¹) ^ (j + 1) :=
      mul_lt_mul_of_pos_right hk hpos_inv
    have hexp_le : (n + 1 + j) + (1 + 2 * j) ≤ 3 * n * (j + 1) := by
      have h1 : n + 2 ≤ 3 * n := by omega
      have h2 : 3 * j ≤ 3 * n * j := by
        calc 3 * j = 3 * 1 * j := by ring
          _ ≤ 3 * n * j := Nat.mul_le_mul_right j (Nat.mul_le_mul_left 3 hn)
      calc (n + 1 + j) + (1 + 2 * j) = (n + 2) + 3 * j := by ring
        _ ≤ 3 * n + 3 * n * j := add_le_add h1 h2
        _ = 3 * n * (j + 1) := by ring
    have hstep2 :
        a ^ (n + 1 + j) * (((c : ℝ) ^ n)⁻¹) ^ (j + 1) ≤ a⁻¹ * ((a ^ 2)⁻¹) ^ j := by
      rw [← ha_cube, ← pow_mul, inv_pow, ← pow_mul]
      rw [← div_eq_mul_inv, div_le_iff₀ (pow_pos ha_pos (3 * n * (j + 1)))]
      have hinv_eq : (a⁻¹ * ((a ^ 2)⁻¹) ^ j) * a ^ (1 + 2 * j) = 1 := by
        rw [pow_add, pow_one, pow_mul, inv_pow]
        have ha2_ne : a ^ 2 ≠ 0 := pow_ne_zero 2 ha_pos.ne'
        calc a⁻¹ * ((a ^ 2) ^ j)⁻¹ * (a * (a ^ 2) ^ j)
            = (a⁻¹ * a) * (((a ^ 2) ^ j)⁻¹ * (a ^ 2) ^ j) := by ring
          _ = 1 := by
              rw [inv_mul_cancel₀ ha_pos.ne', inv_mul_cancel₀ (pow_ne_zero j ha2_ne), mul_one]
      calc a ^ (n + 1 + j)
          = a ^ (n + 1 + j) * ((a⁻¹ * ((a ^ 2)⁻¹) ^ j) * a ^ (1 + 2 * j)) := by
              rw [hinv_eq, mul_one]
        _ = (a⁻¹ * ((a ^ 2)⁻¹) ^ j) * a ^ ((n + 1 + j) + (1 + 2 * j)) := by
              rw [pow_add]
              ring
        _ ≤ (a⁻¹ * ((a ^ 2)⁻¹) ^ j) * a ^ (3 * n * (j + 1)) := by
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              exact pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ a) hexp_le
    have hstep3 : a⁻¹ * ((a ^ 2)⁻¹) ^ j ≤ (1 / 2 : ℝ) * (1 / 4 : ℝ) ^ j :=
      mul_le_mul hinv_a (pow_le_pow_left₀ (by positivity) hinv_a2 j)
        (by positivity) (by norm_num)
    exact hstep1.trans_le (hstep2.trans hstep3)
  have htail_lt : genFunTail t c n < ∑' j : ℕ, (1 / 2 : ℝ) * (1 / 4 : ℝ) ^ j :=
    (summable_genFunTail hc1 hs).tsum_lt_tsum
      (fun j ↦ (hterm_lt j).le) (hterm_lt 0) hgeom (i := 0)
  have hsum_eq : (∑' j : ℕ, (1 / 2 : ℝ) * (1 / 4 : ℝ) ^ j) = 2 / 3 := by
    rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    norm_num
  linarith

/-- **Base-monotonicity criterion under a tail `< 1` bound.** If `2 ≤ c ≤ d`,
`((c : ENNReal) ^ n)⁻¹ < genFunRadius t`, `t n < c ^ n`, and the scaled generating-function tail
`∑' j : ℕ, (t (n + 1 + j) : ℝ) * (((c : ℝ) ^ n)⁻¹) ^ (j + 1)` is strictly less than `1`, then
`(t n : ℤ) = ⌊(d : ℝ) ^ (n ^ 2) * genFunEval t (((d : ℝ) ^ n)⁻¹)⌋ % (d : ℤ) ^ n`. -/
theorem nat_eq_floor_mul_genFunEval_emod_of_ge_of_tail_lt_one {t : ℕ → ℕ} {c d n : ℕ}
    (hc : 2 ≤ c) (hd : c ≤ d) (hR : ((c : ENNReal) ^ n)⁻¹ < genFunRadius t) (htn : t n < c ^ n)
    (htail : ∑' j : ℕ, (t (n + 1 + j) : ℝ) * (((c : ℝ) ^ n)⁻¹) ^ (j + 1) < 1) :
    (t n : ℤ) = ⌊(d : ℝ) ^ (n ^ 2) * genFunEval t (((d : ℝ) ^ n)⁻¹)⌋ % (d : ℤ) ^ n := by
  have hc1 : 1 ≤ c := le_trans (by decide : 1 ≤ 2) hc
  have hd1 : 1 ≤ d := le_trans hc1 hd
  have hRd : ((d : ENNReal) ^ n)⁻¹ < genFunRadius t :=
    (inv_pow_le_inv_pow_ennreal hc1 hd (le_refl n)).trans_lt hR
  have hsc := summable_at_pow_inv hc1 (le_refl n) hR
  have hsd := summable_at_pow_inv hd1 (le_refl n) hRd
  have htn_d : t n < d ^ n := htn.trans_le (Nat.pow_le_pow_left hd n)
  refine eq_floor_mul_genFunEval_emod_of_tail_lt_one hd1 hsd htn_d ?_
  have hc_pos : (0 : ℝ) < (c : ℝ) := by exact_mod_cast hc1
  have hcd_real : (c : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hinv_le : ((d : ℝ) ^ n)⁻¹ ≤ ((c : ℝ) ^ n)⁻¹ := by
    rcases eq_or_ne n 0 with rfl | hn0
    · simp
    · exact inv_anti₀ (pow_pos hc_pos n) (pow_le_pow_left₀ hc_pos.le hcd_real n)
  have htail_le : genFunTail t d n ≤ genFunTail t c n := by
    refine (summable_genFunTail hd1 hsd).tsum_le_tsum (fun j ↦ ?_) (summable_genFunTail hc1 hsc)
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    exact pow_le_pow_left₀ (by positivity) hinv_le (j + 1)
  exact htail_le.trans_lt htail

/-- **Unconditional base monotonicity for `m ≥ 2`.** If `c ≥ 2`, `m ≥ 2`,
`((c : ENNReal) ^ m)⁻¹ < genFunRadius t`, and the floor-modulo representation holds at base `c` for
all `n ≥ m`, then for every `d ≥ c` we have `((d : ENNReal) ^ m)⁻¹ < genFunRadius t` and the
floor-modulo representation holds at base `d` for all `n ≥ m`. -/
theorem nat_eq_floor_mul_genFunEval_emod_of_ge {t : ℕ → ℕ} {c d m : ℕ} (hc : 2 ≤ c) (hm : 2 ≤ m)
    (hR : ((c : ENNReal) ^ m)⁻¹ < genFunRadius t)
    (hrep : ∀ n : ℕ, m ≤ n →
      (t n : ℤ) = ⌊(c : ℝ) ^ (n ^ 2) * genFunEval t (((c : ℝ) ^ n)⁻¹)⌋ % (c : ℤ) ^ n)
    (hd : c ≤ d) :
    ((d : ENNReal) ^ m)⁻¹ < genFunRadius t ∧
      ∀ n : ℕ, m ≤ n →
        (t n : ℤ) = ⌊(d : ℝ) ^ (n ^ 2) * genFunEval t (((d : ℝ) ^ n)⁻¹)⌋ % (d : ℤ) ^ n := by
  have hc1 : 1 ≤ c := le_trans (by decide : 1 ≤ 2) hc
  have hRd : ((d : ENNReal) ^ m)⁻¹ < genFunRadius t :=
    (inv_pow_le_inv_pow_ennreal hc1 hd (le_refl m)).trans_lt hR
  refine ⟨hRd, fun n hmn ↦ ?_⟩
  have hn2 : 2 ≤ n := le_trans hm hmn
  have hRn : ((c : ENNReal) ^ n)⁻¹ < genFunRadius t :=
    (inv_pow_le_inv_pow_ennreal hc1 (le_refl c) hmn).trans_lt hR
  have hsc := summable_at_pow_inv hc1 (le_refl n) hRn
  have hbound_k {k : ℕ} (hmk : m ≤ k) : t k < c ^ k := by
    have hk_eq := hrep k hmk
    have hc_pos_int : (0 : ℤ) < (c : ℤ) ^ k := pow_pos (by exact_mod_cast hc1) k
    have hlt_int : (t k : ℤ) < (c : ℤ) ^ k := by
      rw [hk_eq]
      exact Int.emod_lt_of_pos _ hc_pos_int
    exact_mod_cast hlt_int
  have htn : t n < c ^ n := hbound_k hmn
  refine nat_eq_floor_mul_genFunEval_emod_of_ge_of_tail_lt_one hc hd hRn htn ?_
  change genFunTail t c n < 1
  have hc_real : (2 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc
  have hc_pos : (0 : ℝ) < (c : ℝ) := by linarith
  set q : ℝ := ((c : ℝ) ^ (n - 1))⁻¹
  have hc_pow_ge : (2 : ℝ) ≤ (c : ℝ) ^ (n - 1) := by
    calc (2 : ℝ) ≤ (c : ℝ) ^ 1 := by simpa using hc_real
      _ ≤ (c : ℝ) ^ (n - 1) :=
        pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ (c : ℝ)) (by omega : 1 ≤ n - 1)
  have hq_nonneg : 0 ≤ q := inv_nonneg.mpr (by linarith)
  have hq_lt_one : q < 1 := by
    have hq_le : q ≤ (2 : ℝ)⁻¹ := inv_anti₀ zero_lt_two hc_pow_ge
    linarith
  have hgeom : Summable (fun j : ℕ ↦ (c : ℝ) * q ^ j) :=
    (summable_geometric_of_lt_one hq_nonneg hq_lt_one).mul_left (c : ℝ)
  have hterm_id (j : ℕ) :
      (c : ℝ) ^ (n + 1 + j) * (((c : ℝ) ^ n)⁻¹) ^ (j + 1) = (c : ℝ) * q ^ j := by
    have hn_eq : n = (n - 1) + 1 := by omega
    have hc_pow_n : (c : ℝ) ^ n = (c : ℝ) ^ (n - 1) * (c : ℝ) := by
      conv_lhs => rw [hn_eq, pow_succ]
    have hstep : (c : ℝ) * ((c : ℝ) ^ n)⁻¹ = q := by
      rw [hc_pow_n, mul_inv, mul_comm ((c : ℝ) ^ (n - 1))⁻¹, ← mul_assoc,
        mul_inv_cancel₀ hc_pos.ne', one_mul]
    calc (c : ℝ) ^ (n + 1 + j) * (((c : ℝ) ^ n)⁻¹) ^ (j + 1)
        = ((c : ℝ) ^ n * ((c : ℝ) ^ n)⁻¹) * (c : ℝ) * ((c : ℝ) * ((c : ℝ) ^ n)⁻¹) ^ j := by
            rw [pow_add, pow_add, pow_one, pow_succ', mul_pow]
            ring
      _ = (c : ℝ) * q ^ j := by
          rw [mul_inv_cancel₀ (pow_ne_zero n hc_pos.ne'), one_mul, hstep]
  have hle (j : ℕ) :
      (t (n + 1 + j) : ℝ) * (((c : ℝ) ^ n)⁻¹) ^ (j + 1) ≤ (c : ℝ) * q ^ j := by
    have hk : (t (n + 1 + j) : ℝ) ≤ (c : ℝ) ^ (n + 1 + j) := by
      exact_mod_cast (hbound_k (le_trans hmn (by omega))).le
    calc (t (n + 1 + j) : ℝ) * (((c : ℝ) ^ n)⁻¹) ^ (j + 1)
        ≤ (c : ℝ) ^ (n + 1 + j) * (((c : ℝ) ^ n)⁻¹) ^ (j + 1) :=
          mul_le_mul_of_nonneg_right hk (by positivity)
      _ = (c : ℝ) * q ^ j := hterm_id j
  have hlt0 : (t (n + 1 + 0) : ℝ) * (((c : ℝ) ^ n)⁻¹) ^ (0 + 1) < (c : ℝ) * q ^ 0 := by
    have hk : (t (n + 1) : ℝ) < (c : ℝ) ^ (n + 1) := by
      exact_mod_cast hbound_k (le_trans hmn (Nat.le_succ n))
    have hpos_inv : (0 : ℝ) < (((c : ℝ) ^ n)⁻¹) ^ 1 := by positivity
    calc (t (n + 1 + 0) : ℝ) * (((c : ℝ) ^ n)⁻¹) ^ (0 + 1)
        < (c : ℝ) ^ (n + 1 + 0) * (((c : ℝ) ^ n)⁻¹) ^ (0 + 1) := by
          simpa using mul_lt_mul_of_pos_right hk hpos_inv
      _ = (c : ℝ) * q ^ 0 := hterm_id 0
  have htail_lt_cn : genFunTail t c n < (c : ℝ) ^ n := by
    have hlt_sum := (summable_genFunTail hc1 hsc).tsum_lt_tsum hle hlt0 hgeom (i := 0)
    refine hlt_sum.trans_le ?_
    rw [tsum_mul_left, tsum_geometric_of_lt_one hq_nonneg hq_lt_one, ← div_eq_mul_inv,
      div_le_iff₀ (by linarith)]
    have hn_eq : n = (n - 1) + 1 := by omega
    have hc_pow_n : (c : ℝ) ^ n = (c : ℝ) * (c : ℝ) ^ (n - 1) := by
      conv_lhs => rw [hn_eq, pow_succ']
    have hprod : (c : ℝ) ^ n * (1 - q) = (c : ℝ) * ((c : ℝ) ^ (n - 1) - 1) := by
      rw [hc_pow_n, mul_assoc, mul_sub, mul_one,
        mul_inv_cancel₀ (pow_ne_zero (n - 1) hc_pos.ne')]
    rw [hprod]
    nlinarith
  have hfl_nonneg : 0 ≤ ⌊genFunTail t c n⌋ := Int.floor_nonneg.mpr (genFunTail_nonneg t c n)
  have hfl_lt : ⌊genFunTail t c n⌋ < (c : ℤ) ^ n :=
    Int.floor_lt.mpr (by simpa using htail_lt_cn)
  have hmod_eq : (t n : ℤ) = ((t n : ℤ) + ⌊genFunTail t c n⌋) % (c : ℤ) ^ n := by
    rw [← floor_mul_genFunEval_emod_eq hc1 hsc, ← hrep n hmn]
  have hfl_zero : ⌊genFunTail t c n⌋ = 0 := by
    have htn_mod : (t n : ℤ) % (c : ℤ) ^ n = (t n : ℤ) :=
      Int.emod_eq_of_lt (Nat.cast_nonneg (t n)) (by exact_mod_cast htn)
    have hdvd : (c : ℤ) ^ n ∣ ⌊genFunTail t c n⌋ := by
      have hcong : (t n : ℤ) + ⌊genFunTail t c n⌋ ≡ (t n : ℤ) [ZMOD (c : ℤ) ^ n] := by
        change ((t n : ℤ) + ⌊genFunTail t c n⌋) % (c : ℤ) ^ n = (t n : ℤ) % (c : ℤ) ^ n
        rw [← hmod_eq, htn_mod]
      have hcong0 := hcong.sub_left (t n : ℤ)
      simpa using hcong0.symm.dvd
    by_contra hne
    have hpos : 0 < ⌊genFunTail t c n⌋ := lt_of_le_of_ne hfl_nonneg (Ne.symm hne)
    exact (not_le_of_gt hfl_lt) (Int.le_of_dvd hpos hdvd)
  exact (Int.floor_eq_iff.mp hfl_zero).2.trans_eq (by norm_num)

/-- **Base monotonicity at `m = 1` under the cube-root bound.** If `c ≥ 8`,
`(c : ENNReal)⁻¹ < genFunRadius t`, `(t k : ℝ) < (c : ℝ) ^ ((k : ℝ) / 3)` for all `k ≥ 1`, and
`c ≤ d`, then the floor-modulo representation holds at base `d` for every `n ≥ 1`. -/
theorem nat_eq_floor_mul_genFunEval_emod_of_ge_one {t : ℕ → ℕ} {c d : ℕ} (hc : 8 ≤ c)
    (hR : (c : ENNReal)⁻¹ < genFunRadius t)
    (ht : ∀ k : ℕ, 1 ≤ k → (t k : ℝ) < (c : ℝ) ^ ((k : ℝ) / 3)) (hd : c ≤ d) {n : ℕ}
    (hn : 1 ≤ n) :
    (t n : ℤ) = ⌊(d : ℝ) ^ (n ^ 2) * genFunEval t (((d : ℝ) ^ n)⁻¹)⌋ % (d : ℤ) ^ n := by
  have hd8 : 8 ≤ d := le_trans hc hd
  have hc1 : 1 ≤ c := le_trans (by decide : 1 ≤ 8) hc
  have hRd : (d : ENNReal)⁻¹ < genFunRadius t := by
    have hle := inv_pow_le_inv_pow_ennreal hc1 hd (le_refl 1)
    simpa using hle.trans_lt (by simpa using hR)
  have htd (k : ℕ) (hk : 1 ≤ k) : (t k : ℝ) < (d : ℝ) ^ ((k : ℝ) / 3) := by
    have hcd : (c : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    exact (ht k hk).trans_le (Real.rpow_le_rpow (Nat.cast_nonneg c) hcd (by positivity))
  exact nat_eq_floor_mul_genFunEval_emod_of_lt_rpow_div_three hd8 hRd htd hn

/-! ### 4. Counterexample at `m = 1` without growth bounds -/

/-- Positive second-order C-finite natural sequence `t(0) = 3`, `t(1) = 2`,
`t(n + 2) = t(n + 1) + t(n)`, witnessing that at `m = 1` the floor-modulo extraction formula can
hold at `c = 3` for every `n ≥ 1` while failing at `d = 4, n = 1`. -/
def corBiggerBaseCounterexample : ℕ → ℕ
  | 0 => 3
  | 1 => 2
  | n + 2 => corBiggerBaseCounterexample (n + 1) + corBiggerBaseCounterexample n

/-- Recursive unfolding formula for `corBiggerBaseCounterexample`. -/
theorem corBiggerBaseCounterexample_def (n : ℕ) :
    corBiggerBaseCounterexample n = match n with
      | 0 => 3
      | 1 => 2
      | n + 2 => corBiggerBaseCounterexample (n + 1) + corBiggerBaseCounterexample n := by
  cases n with
  | zero => rfl
  | succ k => cases k <;> rfl

@[simp, grind =]
theorem corBiggerBaseCounterexample_zero : corBiggerBaseCounterexample 0 = 3 := by
  rfl

@[simp, grind =]
theorem corBiggerBaseCounterexample_one : corBiggerBaseCounterexample 1 = 2 := by
  rfl

@[simp, grind =]
theorem corBiggerBaseCounterexample_add_two (n : ℕ) :
    corBiggerBaseCounterexample (n + 2) =
      corBiggerBaseCounterexample (n + 1) + corBiggerBaseCounterexample n := by
  rfl

private lemma corBiggerBaseCounterexample_le_mul_two_pow (n : ℕ) :
    corBiggerBaseCounterexample n ≤ 3 * 2 ^ n := by
  induction n using Nat.twoStepInduction with
  | zero => decide
  | one => decide
  | more k ih0 ih1 =>
    rw [corBiggerBaseCounterexample_add_two]
    calc corBiggerBaseCounterexample (k + 1) + corBiggerBaseCounterexample k
        ≤ 3 * 2 ^ (k + 1) + 3 * 2 ^ k := add_le_add ih1 ih0
      _ ≤ 3 * 2 ^ (k + 2) := by ring_nf; omega

private lemma half_le_genFunRadius_corBiggerBaseCounterexample :
    ENNReal.ofReal (2 : ℝ)⁻¹ ≤ genFunRadius corBiggerBaseCounterexample := by
  refine le_genFunRadius_of_bound (C := 3) (B := 2) zero_lt_two fun k ↦ ?_
  exact_mod_cast corBiggerBaseCounterexample_le_mul_two_pow k

private lemma genFunEval_corBiggerBaseCounterexample {x : ℝ} (hx : |x| < (2 : ℝ)⁻¹) :
    genFunEval corBiggerBaseCounterexample x = (3 - x) / (1 - x - x ^ 2) := by
  have hR : ENNReal.ofReal |x| < genFunRadius corBiggerBaseCounterexample := by
    have hlt : ENNReal.ofReal |x| < ENNReal.ofReal (2 : ℝ)⁻¹ :=
      (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr hx
    exact hlt.trans_le half_le_genFunRadius_corBiggerBaseCounterexample
  have hs := summable_genFun_of_lt_genFunRadius hR
  set f : ℕ → ℝ := fun k ↦ (corBiggerBaseCounterexample k : ℝ) * x ^ k
  have hs1 : Summable (fun k : ℕ ↦ f (k + 1)) := hs.comp_injective (add_left_injective 1)
  have hsplit1 := hs.sum_add_tsum_nat_add 1
  have hsplit2 := hs.sum_add_tsum_nat_add 2
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, f,
    corBiggerBaseCounterexample_zero, corBiggerBaseCounterexample_one, Nat.cast_ofNat, pow_zero,
    mul_one, pow_one] at hsplit1 hsplit2
  have hrec_tsum :
      (∑' k : ℕ, (corBiggerBaseCounterexample (k + 2) : ℝ) * x ^ (k + 2)) =
        x * (∑' k : ℕ, (corBiggerBaseCounterexample (k + 1) : ℝ) * x ^ (k + 1)) +
          x ^ 2 * (∑' k : ℕ, (corBiggerBaseCounterexample k : ℝ) * x ^ k) := by
    rw [← tsum_mul_left, ← tsum_mul_left, ← (hs1.mul_left x).tsum_add (hs.mul_left (x ^ 2))]
    refine tsum_congr fun k ↦ ?_
    simp only [f, corBiggerBaseCounterexample_add_two, Nat.cast_add]
    ring
  have hlin : (1 - x - x ^ 2) * genFunEval corBiggerBaseCounterexample x = 3 - x := by
    rw [genFunEval_def]
    have hs1_eq :
        (∑' i : ℕ, (corBiggerBaseCounterexample (i + 1) : ℝ) * x ^ (i + 1)) =
          (∑' k : ℕ, (corBiggerBaseCounterexample k : ℝ) * x ^ k) - 3 := by linarith
    have hs2_eq :
        (∑' i : ℕ, (corBiggerBaseCounterexample (i + 2) : ℝ) * x ^ (i + 2)) =
          (∑' k : ℕ, (corBiggerBaseCounterexample k : ℝ) * x ^ k) - 3 - 2 * x := by linarith
    rw [hs1_eq, hs2_eq] at hrec_tsum
    have hring :
        (1 - x - x ^ 2) * (∑' k : ℕ, (corBiggerBaseCounterexample k : ℝ) * x ^ k) =
          (∑' k : ℕ, (corBiggerBaseCounterexample k : ℝ) * x ^ k) -
            (x * ((∑' k : ℕ, (corBiggerBaseCounterexample k : ℝ) * x ^ k) - 3) +
              x ^ 2 * (∑' k : ℕ, (corBiggerBaseCounterexample k : ℝ) * x ^ k)) - 3 * x := by ring
    linarith
  have hden : 1 - x - x ^ 2 ≠ 0 := by
    have hx_lt : x < 1 / 2 := by
      have : (2 : ℝ)⁻¹ = 1 / 2 := by norm_num
      linarith [le_abs_self x]
    have hx2_lt : x ^ 2 < 1 / 4 := by
      have habs2 : |x| ^ 2 < ((2 : ℝ)⁻¹) ^ 2 :=
        pow_lt_pow_left₀ hx (abs_nonneg x) (by decide)
      rw [sq_abs] at habs2
      norm_num at habs2
      exact habs2
    linarith
  exact (eq_div_iff hden).mpr (by linarith)

private lemma corBiggerBaseCounterexample_lt_three_pow_sub_two :
    ∀ k : ℕ, 5 ≤ k → corBiggerBaseCounterexample k < 3 ^ (k - 2) := by
  intro k hk
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = m + 5 := ⟨k - 5, (Nat.sub_add_cancel hk).symm⟩
  clear hk
  induction m using Nat.twoStepInduction with
  | zero => decide
  | one => decide
  | more j ih0 ih1 =>
    have hidx : j + 2 + 5 = (j + 5) + 2 := by omega
    rw [hidx, corBiggerBaseCounterexample_add_two]
    have h1 : j + 5 + 1 = j + 1 + 5 := by omega
    rw [h1] at *
    have he1 : j + 1 + 5 - 2 = (j + 3) + 1 := by omega
    have he0 : j + 5 - 2 = j + 3 := by omega
    have he2 : (j + 5) + 2 - 2 = (j + 3) + 2 := by omega
    rw [he1] at ih1
    rw [he0] at ih0
    rw [he2]
    calc corBiggerBaseCounterexample (j + 1 + 5) + corBiggerBaseCounterexample (j + 5)
        < 3 ^ (j + 3 + 1) + 3 ^ (j + 3) := add_lt_add ih1 ih0
      _ < 3 ^ (j + 3 + 2) := by
          rw [pow_succ 3 (j + 3 + 1), pow_succ 3 (j + 3)]
          omega

/-- Full verification of the `m = 1` counterexample `corBiggerBaseCounterexample`: it is C-finite
over `ℤ`, strictly positive at every index, has convergence radius strictly exceeding `1 / 3` and
`1 / 4`, satisfies the floor-modulo extraction formula at `c = 3` for all `n ≥ 1`, and violates it
at `d = 4, n = 1`. -/
theorem corBiggerBaseCounterexample_spec :
    LinearRecurrence.IsCFinite (fun n ↦ (corBiggerBaseCounterexample n : ℤ)) ∧
      (∀ n, 0 < corBiggerBaseCounterexample n) ∧
      (3 : ENNReal)⁻¹ < genFunRadius corBiggerBaseCounterexample ∧
      (∀ n : ℕ, 1 ≤ n →
        (corBiggerBaseCounterexample n : ℤ) =
          ⌊(3 : ℝ) ^ (n ^ 2) *
            genFunEval corBiggerBaseCounterexample (((3 : ℝ) ^ n)⁻¹)⌋ % (3 : ℤ) ^ n) ∧
      (4 : ENNReal)⁻¹ < genFunRadius corBiggerBaseCounterexample ∧
      ⌊(4 : ℝ) ^ (1 ^ 2) *
        genFunEval corBiggerBaseCounterexample (((4 : ℝ) ^ 1)⁻¹)⌋ % (4 : ℤ) ^ 1 ≠
        (corBiggerBaseCounterexample 1 : ℤ) := by
  have hcfin : LinearRecurrence.IsCFinite (fun n ↦ (corBiggerBaseCounterexample n : ℤ)) := by
    rw [LinearRecurrence.isCFinite_iff]
    refine ⟨LinearRecurrence.orderTwo 1 (-1), ?_⟩
    rw [LinearRecurrence.isSolution_orderTwo_iff]
    intro n
    rw [corBiggerBaseCounterexample_add_two]
    push_cast
    ring
  have hpos : ∀ n, 0 < corBiggerBaseCounterexample n := by
    intro n
    induction n using Nat.twoStepInduction with
    | zero => decide
    | one => decide
    | more k ih0 ih1 =>
      rw [corBiggerBaseCounterexample_add_two]
      exact add_pos ih1 ih0
  have hR3 : (3 : ENNReal)⁻¹ < genFunRadius corBiggerBaseCounterexample := by
    have heq : (3 : ENNReal)⁻¹ = ENNReal.ofReal (3 : ℝ)⁻¹ := by
      rw [ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat]
    rw [heq]
    exact ((ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by norm_num)).trans_le
      half_le_genFunRadius_corBiggerBaseCounterexample
  have hR4 : (4 : ENNReal)⁻¹ < genFunRadius corBiggerBaseCounterexample := by
    have heq : (4 : ENNReal)⁻¹ = ENNReal.ofReal (4 : ℝ)⁻¹ := by
      rw [ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat]
    rw [heq]
    exact ((ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by norm_num)).trans_le
      half_le_genFunRadius_corBiggerBaseCounterexample
  have hrep3 : ∀ n : ℕ, 1 ≤ n →
      (corBiggerBaseCounterexample n : ℤ) =
        ⌊(3 : ℝ) ^ (n ^ 2) *
          genFunEval corBiggerBaseCounterexample (((3 : ℝ) ^ n)⁻¹)⌋ % (3 : ℤ) ^ n := by
    intro n hn
    rcases lt_or_ge n 5 with hn5 | hn5
    · interval_cases n
      · rw [genFunEval_corBiggerBaseCounterexample (by norm_num)]
        have hfl : ⌊(3 : ℝ) ^ (1 ^ 2) * ((3 - ((3 : ℝ) ^ 1)⁻¹) /
            (1 - ((3 : ℝ) ^ 1)⁻¹ - (((3 : ℝ) ^ 1)⁻¹) ^ 2))⌋ = 14 :=
          Int.floor_eq_iff.mpr ⟨by norm_num, by norm_num⟩
        rw [hfl]
        decide
      · rw [genFunEval_corBiggerBaseCounterexample (by norm_num)]
        have hfl : ⌊(3 : ℝ) ^ (2 ^ 2) * ((3 - ((3 : ℝ) ^ 2)⁻¹) /
            (1 - ((3 : ℝ) ^ 2)⁻¹ - (((3 : ℝ) ^ 2)⁻¹) ^ 2))⌋ = 266 :=
          Int.floor_eq_iff.mpr ⟨by norm_num, by norm_num⟩
        rw [hfl]
        decide
      · rw [genFunEval_corBiggerBaseCounterexample (by norm_num)]
        have hfl : ⌊(3 : ℝ) ^ (3 ^ 2) * ((3 - ((3 : ℝ) ^ 3)⁻¹) /
            (1 - ((3 : ℝ) ^ 3)⁻¹ - (((3 : ℝ) ^ 3)⁻¹) ^ 2))⌋ = 60649 :=
          Int.floor_eq_iff.mpr ⟨by norm_num, by norm_num⟩
        rw [hfl]
        decide
      · rw [genFunEval_corBiggerBaseCounterexample (by norm_num)]
        have hfl : ⌊(3 : ℝ) ^ (4 ^ 2) * ((3 - ((3 : ℝ) ^ 4)⁻¹) /
            (1 - ((3 : ℝ) ^ 4)⁻¹ - (((3 : ℝ) ^ 4)⁻¹) ^ 2))⌋ = 130236429 :=
          Int.floor_eq_iff.mpr ⟨by norm_num, by norm_num⟩
        rw [hfl]
        decide
    · have hR3_5 : ((3 : ENNReal) ^ 5)⁻¹ < genFunRadius corBiggerBaseCounterexample := by
        have hle := inv_pow_le_inv_pow_ennreal (by decide : 1 ≤ 3) (le_refl 3) (by decide : 1 ≤ 5)
        exact hle.trans_lt (by simpa using hR3)
      exact nat_eq_floor_mul_genFunEval_emod_of_lt_pow_sub_two (by decide : 2 ≤ 3)
        (by decide : 2 ≤ 5) hn5 hR3_5 corBiggerBaseCounterexample_lt_three_pow_sub_two
  have hfail4 :
      ⌊(4 : ℝ) ^ (1 ^ 2) *
        genFunEval corBiggerBaseCounterexample (((4 : ℝ) ^ 1)⁻¹)⌋ % (4 : ℤ) ^ 1 ≠
        (corBiggerBaseCounterexample 1 : ℤ) := by
    rw [genFunEval_corBiggerBaseCounterexample (by norm_num)]
    have hfl : ⌊(4 : ℝ) ^ (1 ^ 2) * ((3 - ((4 : ℝ) ^ 1)⁻¹) /
        (1 - ((4 : ℝ) ^ 1)⁻¹ - (((4 : ℝ) ^ 1)⁻¹) ^ 2))⌋ = 16 :=
      Int.floor_eq_iff.mpr ⟨by norm_num, by norm_num⟩
    rw [hfl]
    decide
  exact ⟨hcfin, hpos, hR3, hrep3, hR4, hfail4⟩

/-- Generating-function verification for `corBiggerBaseCounterexample`: setting `A = 3 - X`,
`B = 1 - X - X ^ 2`, and `d = 2`, all Section 1 standing assumptions hold (`0 < A.coeff 0`,
`0 < B.coeff 0`, `A.degree < 2`, `B.degree = 2`, `(reflect 2 B).coeff 0 ≠ 0`, and
`(B : PowerSeries ℤ) * PowerSeries.mk (corBiggerBaseCounterexample ·) = (A : PowerSeries ℤ)`). -/
theorem corBiggerBaseCounterexample_genFun :
    let A : Polynomial ℤ := 3 - Polynomial.X
    let B : Polynomial ℤ := 1 - Polynomial.X - Polynomial.X ^ 2
    0 < A.coeff 0 ∧ 0 < B.coeff 0 ∧
      A.degree < (2 : WithBot ℕ) ∧ B.degree = (2 : WithBot ℕ) ∧
      (Polynomial.reflect 2 B).coeff 0 ≠ 0 ∧
      (B : PowerSeries ℤ) * PowerSeries.mk (fun n ↦ (corBiggerBaseCounterexample n : ℤ)) =
        (A : PowerSeries ℤ) := by
  dsimp only
  set A : Polynomial ℤ := 3 - Polynomial.X
  set B : Polynomial ℤ := 1 - Polynomial.X - Polynomial.X ^ 2
  have hA0 : 0 < A.coeff 0 := by simp [A]
  have hB0 : 0 < B.coeff 0 := by simp [B]
  have hAdeg : A.degree < (2 : WithBot ℕ) := by
    refine (Polynomial.degree_sub_le _ _).trans_lt (max_lt ?_ ?_)
    · exact Polynomial.degree_C_le.trans_lt (by decide)
    · rw [Polynomial.degree_X]; decide
  have hB_nat : B.natDegree ≤ 2 := by
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro k hk
    simp only [B, Polynomial.coeff_sub, Polynomial.coeff_one, Polynomial.coeff_X,
      Polynomial.coeff_X_pow]
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    norm_num
  have hB2 : B.coeff 2 = -1 := by
    simp [B, Polynomial.coeff_one, Polynomial.coeff_X, Polynomial.coeff_X_pow]
  have hBdeg : B.degree = (2 : WithBot ℕ) :=
    le_antisymm (Polynomial.degree_le_natDegree.trans (WithBot.coe_le_coe.mpr hB_nat))
      (Polynomial.le_degree_of_ne_zero (by rw [hB2]; decide))
  have hα : (Polynomial.reflect 2 B).coeff 0 ≠ 0 := by
    rw [Polynomial.coeff_reflect, Polynomial.revAt_zero, hB2]
    decide
  have hgen :
      (B : PowerSeries ℤ) * PowerSeries.mk (fun n ↦ (corBiggerBaseCounterexample n : ℤ)) =
        (A : PowerSeries ℤ) := by
    ext n
    rw [Polynomial.coeff_coe, PowerSeries.coeff_mul]
    rcases n with _ | _ | k
    · simp [A, B, corBiggerBaseCounterexample_zero]
    · rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      simp [A, B, Finset.sum_range_succ, corBiggerBaseCounterexample_zero,
        corBiggerBaseCounterexample_one]
    · rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      simp only [Polynomial.coeff_coe, PowerSeries.coeff_mk]
      rw [Finset.sum_range_succ', Finset.sum_range_succ', Finset.sum_range_succ']
      have hhi : ∑ x ∈ Finset.range k,
          B.coeff (x + 1 + 1 + 1) * (corBiggerBaseCounterexample (k + 2 - (x + 1 + 1 + 1)) : ℤ) =
          0 := by
        refine Finset.sum_eq_zero fun x hx ↦ ?_
        have hB0' : B.coeff (x + 1 + 1 + 1) = 0 := by
          simp only [B, Polynomial.coeff_sub, Polynomial.coeff_one, Polynomial.coeff_X,
            Polynomial.coeff_X_pow]
          rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
          norm_num
        rw [hB0', zero_mul]
      have hB0' : B.coeff 0 = 1 := by simp [B]
      have hB1' : B.coeff 1 = -1 := by simp [B, Polynomial.coeff_one, Polynomial.coeff_X]
      have hA_coeff : A.coeff (k + 2) = 0 :=
        Polynomial.coeff_eq_zero_of_degree_lt
          (hAdeg.trans_le (WithBot.coe_le_coe.mpr (show 2 ≤ k + 2 by omega)))
      rw [hhi, zero_add, hB0', hB1', hB2, hA_coeff, show k + 2 - 0 = k + 2 by omega,
        show k + 2 - 1 = k + 1 by omega, show k + 2 - 2 = k by omega,
        corBiggerBaseCounterexample_add_two]
      push_cast
      ring
  exact ⟨hA0, hB0, hAdeg, hBdeg, hα, hgen⟩

/-! ### 5. Modular arithmetic identities and the mod-mod reduction -/

private lemma floor_rat_div_eq_ediv (x : ℤ) {B : ℤ} (hB : 0 < B) :
    ⌊(x : ℚ) / (B : ℚ)⌋ = x / B := by
  have hB_rat : (0 : ℚ) < (B : ℚ) := by exact_mod_cast hB
  have hdiv : B * (x / B) + x % B = x := Int.mul_ediv_add_emod x B
  have hr_nonneg : (0 : ℚ) ≤ ((x % B : ℤ) : ℚ) := by
    exact_mod_cast Int.emod_nonneg x hB.ne'
  have hr_lt : ((x % B : ℤ) : ℚ) < (B : ℚ) := by
    exact_mod_cast Int.emod_lt_of_pos x hB
  have hdecomp : (x : ℚ) / (B : ℚ) = (x / B : ℤ) + ((x % B : ℤ) : ℚ) / (B : ℚ) := by
    rw [div_eq_iff hB_rat.ne']
    have hcast : ((B * (x / B) + x % B : ℤ) : ℚ) = (x : ℚ) := by exact_mod_cast hdiv
    calc (x : ℚ)
        = (B : ℚ) * (x / B : ℤ) + ((x % B : ℤ) : ℚ) := by
            simpa [Int.cast_add, Int.cast_mul] using hcast.symm
      _ = (B : ℚ) * (x / B : ℤ) + ((x % B : ℤ) : ℚ) / (B : ℚ) * (B : ℚ) := by
            rw [div_mul_cancel₀ _ hB_rat.ne']
      _ = ((x / B : ℤ) + ((x % B : ℤ) : ℚ) / (B : ℚ)) * (B : ℚ) := by ring
  refine Int.floor_eq_iff.mpr ⟨?_, ?_⟩
  · rw [hdecomp]
    linarith [div_nonneg hr_nonneg hB_rat.le]
  · rw [hdecomp]
    have hfrac_lt : ((x % B : ℤ) : ℚ) / (B : ℚ) < 1 := (div_lt_one hB_rat).mpr hr_lt
    linarith

/-- For integers `B ≥ 2` and `A ≥ 1` with `¬ (B ∣ A)`, Euclidean integer division satisfies
`-((-A) / B) = A / B + 1`. -/
theorem neg_ediv_neg_eq_ediv_add_one {A B : ℤ} (hB : 2 ≤ B) (hA : 1 ≤ A) (hndvd : ¬ (B ∣ A)) :
    -((-A) / B) = A / B + 1 := by
  have hA0 : 0 ≤ A := le_trans zero_le_one hA
  have hB0 : 0 ≤ B := le_trans (by decide : (0 : ℤ) ≤ 2) hB
  have ha_nat : (A.natAbs : ℤ) = A := Int.natAbs_of_nonneg hA0
  have hb_nat : (B.natAbs : ℤ) = B := Int.natAbs_of_nonneg hB0
  rw [← ha_nat, ← hb_nat] at hndvd ⊢
  set m := A.natAbs
  set n := B.natAbs
  have hn_pos : (0 : ℤ) < (n : ℤ) := by
    rw [hb_nat]
    linarith
  have hr_ne : m % n ≠ 0 := by
    intro hr0
    apply hndvd
    exact_mod_cast Nat.dvd_of_mod_eq_zero hr0
  have hr_lt : m % n < n := Nat.mod_lt m (by exact_mod_cast hn_pos)
  have hdiv_nat : n * (m / n) + m % n = m := Nat.div_add_mod m n
  have hneg : -((m : ℤ)) = ((n - m % n : ℕ) : ℤ) + (n : ℤ) * (-((m / n : ℕ) : ℤ) - 1) := by
    have hcast : (n : ℤ) * ((m / n : ℕ) : ℤ) + ((m % n : ℕ) : ℤ) = (m : ℤ) := by
      exact_mod_cast hdiv_nat
    have hsub : ((n - m % n : ℕ) : ℤ) = (n : ℤ) - ((m % n : ℕ) : ℤ) := Nat.cast_sub hr_lt.le
    rw [hsub, ← hcast]
    ring
  rw [hneg, Int.add_mul_ediv_left _ _ hn_pos.ne']
  have hsmall : ((n - m % n : ℕ) : ℤ) / (n : ℤ) = 0 := by
    have hsub_lt : n - m % n < n := by omega
    exact Int.ediv_eq_zero_of_lt (Nat.cast_nonneg _) (by exact_mod_cast hsub_lt)
  have hpos_div : (m : ℤ) / (n : ℤ) = ((m / n : ℕ) : ℤ) := (Int.natCast_ediv m n).symm
  rw [hsmall, hpos_div]
  ring

/-- For integers `B ≥ 2` and `A ≥ 1` with `¬ (B ∣ A)`, rational floor division satisfies
`-⌊(-A : ℚ) / (B : ℚ)⌋ = ⌊(A : ℚ) / (B : ℚ)⌋ + 1`. -/
theorem neg_floor_neg_div_eq_floor_div_add_one {A B : ℤ} (hB : 2 ≤ B) (hA : 1 ≤ A)
    (hndvd : ¬ (B ∣ A)) :
    -⌊(-A : ℚ) / (B : ℚ)⌋ = ⌊(A : ℚ) / (B : ℚ)⌋ + 1 := by
  have hB_pos : 0 < B := lt_of_lt_of_le (by decide : (0 : ℤ) < 2) hB
  have hneg_cast : (-A : ℚ) = ((-A : ℤ) : ℚ) := by push_cast; rfl
  rw [hneg_cast, floor_rat_div_eq_ediv (-A) hB_pos, floor_rat_div_eq_ediv A hB_pos]
  exact neg_ediv_neg_eq_ediv_add_one hB hA hndvd

/-- For natural numbers `a, y : ℕ` and an integer `C : ℤ` with `(a : ℤ) * (y : ℤ) < C`,
`((a : ℤ) * (y : ℤ)) % C = (a : ℤ) * ((y : ℤ) % C)`. -/
theorem natCast_mul_emod_eq_of_lt {a y : ℕ} {C : ℤ} (hC : ((a : ℤ) * (y : ℤ)) < C) :
    ((a : ℤ) * (y : ℤ)) % C = (a : ℤ) * ((y : ℤ) % C) := by
  rcases eq_or_ne a 0 with rfl | ha0
  · simp
  · have ha1 : 1 ≤ (a : ℤ) := by exact_mod_cast Nat.pos_of_ne_zero ha0
    have hy0 : 0 ≤ (y : ℤ) := Nat.cast_nonneg y
    have hy_lt : (y : ℤ) < C := by nlinarith
    have hprod0 : 0 ≤ (a : ℤ) * (y : ℤ) := mul_nonneg (by linarith) hy0
    rw [Int.emod_eq_of_lt hprod0 hC, Int.emod_eq_of_lt hy0 hy_lt]

/-- Natural-number companion: if `a * y < c`, then `(a * y) % c = a * (y % c)`. -/
theorem nat_mul_mod_eq_of_lt {a y c : ℕ} (h : a * y < c) :
    (a * y) % c = a * (y % c) := by
  have hC : ((a : ℤ) * (y : ℤ)) < (c : ℤ) := by exact_mod_cast h
  have hint := natCast_mul_emod_eq_of_lt hC
  exact_mod_cast hint

/-- If `C ≥ 1` and `x` is not congruent to `C - 1` modulo `C`, then `(x + 1) % C = x % C + 1`. -/
theorem add_one_emod_eq_of_not_modEq_sub_one {x C : ℤ} (hC : 1 ≤ C)
    (hx : ¬ (x ≡ C - 1 [ZMOD C])) :
    (x + 1) % C = x % C + 1 := by
  have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one hC
  have hr_nonneg : 0 ≤ x % C := Int.emod_nonneg x hC_pos.ne'
  have hr_lt : x % C < C := Int.emod_lt_of_pos x hC_pos
  have hr_ne : x % C ≠ C - 1 := by
    intro heq
    apply hx
    calc x ≡ x % C [ZMOD C] := (Int.mod_modEq x C).symm
      _ ≡ C - 1 [ZMOD C] := by rw [heq]
  have hr1_lt : x % C + 1 < C := by omega
  have hcong : x + 1 ≡ x % C + 1 [ZMOD C] := (Int.mod_modEq x C).symm.add_right 1
  change (x + 1) % C = (x % C + 1) % C at hcong
  rw [hcong, Int.emod_eq_of_lt (by omega) hr1_lt]

/-- **Double-remainder reduction for `a < 0`.** If `A, B > 0`, `C ≥ 2`, `C ∣ A`,
`B % C ≡ a [ZMOD C]`, `a < 0`, and `|a| * (⌊(A : ℚ) / (B : ℚ)⌋ % C) < C`, then
`(A % B) % C = |a| * (⌊(A : ℚ) / (B : ℚ)⌋ % C)`. -/
theorem emod_emod_eq_abs_mul_of_neg {A B C a : ℤ} (hA : 0 < A) (hB : 0 < B) (hC : 2 ≤ C)
    (hdvd : C ∣ A) (hBmod : B % C ≡ a [ZMOD C]) (ha : a < 0)
    (hbound : |a| * (⌊(A : ℚ) / (B : ℚ)⌋ % C) < C) :
    (A % B) % C = |a| * (⌊(A : ℚ) / (B : ℚ)⌋ % C) := by
  have hC_pos : 0 < C := lt_of_lt_of_le (by decide : (0 : ℤ) < 2) hC
  have hA_rat : (0 : ℚ) ≤ (A : ℚ) := by exact_mod_cast hA.le
  have hB_rat : (0 : ℚ) ≤ (B : ℚ) := by exact_mod_cast hB.le
  set q : ℤ := ⌊(A : ℚ) / (B : ℚ)⌋
  have hq_nonneg : 0 ≤ q := Int.floor_nonneg.mpr (div_nonneg hA_rat hB_rat)
  have hq_ediv : q = A / B := floor_rat_div_eq_ediv A hB
  have hrem_eq : A % B = A - B * q := by
    have hdiv := Int.mul_ediv_add_emod A B
    rw [← hq_ediv] at hdiv
    linarith
  have hB_cong : B ≡ a [ZMOD C] := (Int.mod_modEq B C).symm.trans hBmod
  have hA_cong : A ≡ 0 [ZMOD C] := Int.modEq_zero_iff_dvd.mpr hdvd
  have habs_a : -a = |a| := (abs_of_neg ha).symm
  have hcong : A % B ≡ |a| * (q % C) [ZMOD C] := by
    rw [hrem_eq]
    calc A - B * q ≡ 0 - a * (q % C) [ZMOD C] :=
          hA_cong.sub (hB_cong.mul (Int.mod_modEq q C).symm)
      _ = |a| * (q % C) := by rw [zero_sub, ← neg_mul, habs_a]
  change (A % B) % C = (|a| * (q % C)) % C at hcong
  rw [hcong]
  have hq_mod_nonneg : 0 ≤ q % C := by
    have hq_nat : (q.toNat : ℤ) = q := Int.toNat_of_nonneg hq_nonneg
    rw [← hq_nat]
    exact Int.emod_nonneg _ hC_pos.ne'
  have hrhs_nonneg : 0 ≤ |a| * (q % C) := mul_nonneg (abs_nonneg a) hq_mod_nonneg
  exact Int.emod_eq_of_lt hrhs_nonneg hbound

/-- **Double-remainder reduction for `a > 0`.** If `A, B > 0`, `C ≥ 2`, `C ∣ A`, `¬ (B ∣ A)`,
`B % C ≡ a [ZMOD C]`, `0 < a`, and `a + a * (⌊(A : ℚ) / (B : ℚ)⌋ % C) < C`, then
`((-A) % B) % C = a * (1 + ⌊(A : ℚ) / (B : ℚ)⌋ % C)`. -/
theorem neg_emod_emod_eq_mul_one_add_of_pos {A B C a : ℤ} (hA : 0 < A) (hB : 0 < B) (hC : 2 ≤ C)
    (hdvd : C ∣ A) (hndvd : ¬ (B ∣ A)) (hBmod : B % C ≡ a [ZMOD C]) (ha : 0 < a)
    (hbound : a + a * (⌊(A : ℚ) / (B : ℚ)⌋ % C) < C) :
    ((-A) % B) % C = a * (1 + ⌊(A : ℚ) / (B : ℚ)⌋ % C) := by
  have hC1 : 1 ≤ C := le_trans (by decide : (1 : ℤ) ≤ 2) hC
  have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one hC1
  have hB2 : 2 ≤ B := by
    by_contra! hlt
    have hB1 : B = 1 := by omega
    exact hndvd (hB1 ▸ one_dvd A)
  set q : ℤ := ⌊(A : ℚ) / (B : ℚ)⌋
  have hneg_floor : -⌊(-A : ℚ) / (B : ℚ)⌋ = q + 1 :=
    neg_floor_neg_div_eq_floor_div_add_one hB2 hA hndvd
  have hneg_ediv : ⌊(-A : ℚ) / (B : ℚ)⌋ = (-A) / B := by
    have hcast : (-A : ℚ) = ((-A : ℤ) : ℚ) := by push_cast; rfl
    rw [hcast, floor_rat_div_eq_ediv (-A) hB]
  have hrem_eq : (-A) % B = -A + B * (q + 1) := by
    have hdiv := Int.mul_ediv_add_emod (-A) B
    have hfl_eq : ⌊(-A : ℚ) / (B : ℚ)⌋ = -(q + 1) := by linarith [hneg_floor]
    have hmul_neg : B * -(q + 1) = -(B * (q + 1)) := by ring
    rw [← hneg_ediv, hfl_eq] at hdiv
    linarith
  have hq_mod_nonneg : 0 ≤ q % C := Int.emod_nonneg q hC_pos.ne'
  have hnot_modEq : ¬ (q ≡ C - 1 [ZMOD C]) := by
    intro hqC
    have hqm : q % C = C - 1 := by
      change q % C = (C - 1) % C at hqC
      rw [hqC, Int.emod_eq_of_lt (by omega) (by omega)]
    rw [hqm] at hbound
    nlinarith
  have hadd1_mod : (q + 1) % C = 1 + q % C := by
    rw [add_one_emod_eq_of_not_modEq_sub_one hC1 hnot_modEq, add_comm]
  have hB_cong : B ≡ a [ZMOD C] := (Int.mod_modEq B C).symm.trans hBmod
  have hnegA_cong : -A ≡ 0 [ZMOD C] := Int.modEq_zero_iff_dvd.mpr (dvd_neg.mpr hdvd)
  have hcong : (-A) % B ≡ a * (1 + q % C) [ZMOD C] := by
    rw [hrem_eq, ← hadd1_mod]
    calc -A + B * (q + 1) ≡ 0 + a * ((q + 1) % C) [ZMOD C] :=
          hnegA_cong.add (hB_cong.mul (Int.mod_modEq (q + 1) C).symm)
      _ = a * ((q + 1) % C) := zero_add _
  change ((-A) % B) % C = (a * (1 + q % C)) % C at hcong
  rw [hcong]
  have hrhs_nonneg : 0 ≤ a * (1 + q % C) := mul_nonneg ha.le (by omega)
  have hrhs_lt : a * (1 + q % C) < C := by linarith
  exact Int.emod_eq_of_lt hrhs_nonneg hrhs_lt

/-- Insufficiency of a bare single-base `m = 1` div-mod assumption without tying `A, B` to `t` via
its rational generating function (or assuming eventual div-mod): there exist a nonzero C-finite
`t : ℕ → ℕ` and `A = 3 + X, B = 1 - 3*X + 2*X^2` (`α₂ = 2 > 0`) satisfying the div-mod formula at
`c = 3` for all `n ≥ 1`, yet failing the `mod-mod` formula for every `e ≥ 2`. -/
theorem theoApplication_single_base_counterexample :
    let A_tilde : Polynomial ℤ := Polynomial.reflect 2 (3 + Polynomial.X)
    let B_tilde : Polynomial ℤ := Polynomial.reflect 2 (1 - 3 * Polynomial.X + 2 * Polynomial.X ^ 2)
    ∃ t : ℕ → ℕ, t ≠ 0 ∧ LinearRecurrence.IsCFinite (fun n ↦ (t n : ℂ)) ∧
      0 < A_tilde.leadingCoeff ∧ 0 < B_tilde.leadingCoeff ∧ B_tilde.coeff 0 = 2 ∧
      (∀ n : ℕ, 1 ≤ n → (t n : ℤ) =
        ⌊(((3 : ℤ) ^ (n ^ 2) * A_tilde.eval ((3 : ℤ) ^ n) : ℤ) : ℚ) /
          ((B_tilde.eval ((3 : ℤ) ^ n) : ℤ) : ℚ)⌋ % (3 : ℤ) ^ n) ∧
      ¬ ∃ e : ℕ, 2 ≤ e ∧ ∀ n : ℕ, 1 ≤ n → (t n : ℚ) =
        -1 + (1 / 2 : ℚ) * ((((-(e : ℤ) ^ (n ^ 2) * A_tilde.eval ((e : ℤ) ^ n)) %
            B_tilde.eval ((e : ℤ) ^ n)) % (e : ℤ) ^ n : ℤ) : ℚ) := by
  dsimp only
  let t : ℕ → ℕ := fun n ↦ if n < 7 then
    (((3 : ℤ) ^ (n ^ 2) * (3 * (3 : ℤ) ^ (2 * n) + (3 : ℤ) ^ n)) /
      ((3 : ℤ) ^ (2 * n) - 3 * (3 : ℤ) ^ n + 2) % (3 : ℤ) ^ n).toNat else 7 * 2 ^ n - 4
  have hreflA : Polynomial.reflect 2 (3 + Polynomial.X : Polynomial ℤ) =
      3 * Polynomial.X ^ 2 + Polynomial.X := by
    have h1 : Polynomial.reflect 2 (Polynomial.C (3 : ℤ) * Polynomial.X ^ 0) =
        Polynomial.C (3 : ℤ) * Polynomial.X ^ 2 := by
      simpa using (Polynomial.reflect_C_mul_X_pow 2 0 (c := (3 : ℤ)))
    have h2 : Polynomial.reflect 2 (Polynomial.X : Polynomial ℤ) = Polynomial.X := by
      simpa using (Polynomial.reflect_monomial 2 1 (R := ℤ))
    have hsum : (3 + Polynomial.X : Polynomial ℤ) =
        Polynomial.C (3 : ℤ) * Polynomial.X ^ 0 + Polynomial.X := by simp
    rw [hsum, Polynomial.reflect_add, h1, h2]
    simp
  have hreflB : Polynomial.reflect 2 (1 - 3 * Polynomial.X + 2 * Polynomial.X ^ 2 : Polynomial ℤ) =
      Polynomial.X ^ 2 - 3 * Polynomial.X + 2 := by
    have h1 : Polynomial.reflect 2 (1 : Polynomial ℤ) = Polynomial.X ^ 2 := Polynomial.reflect_one 2
    have h2 : Polynomial.reflect 2 (Polynomial.C (-3 : ℤ) * Polynomial.X) =
        Polynomial.C (-3 : ℤ) * Polynomial.X := by
      simpa using (Polynomial.reflect_C_mul_X_pow 2 1 (c := (-3 : ℤ)))
    have h3 : Polynomial.reflect 2 (Polynomial.C (2 : ℤ) * Polynomial.X ^ 2) =
        Polynomial.C (2 : ℤ) := by
      simpa using (Polynomial.reflect_C_mul_X_pow 2 2 (c := (2 : ℤ)))
    have hsum : (1 - 3 * Polynomial.X + 2 * Polynomial.X ^ 2 : Polynomial ℤ) =
        1 + Polynomial.C (-3 : ℤ) * Polynomial.X + Polynomial.C (2 : ℤ) * Polynomial.X ^ 2 := by
      simp [map_neg, map_ofNat]; ring
    rw [hsum, Polynomial.reflect_add, Polynomial.reflect_add, h1, h2, h3]
    simp; ring
  refine ⟨t, fun h ↦ by have := congrFun h 2; norm_num [t] at this, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [LinearRecurrence.isCFinite_iff]
    refine ⟨⟨9, fun i ↦ if i.1 = 7 then -2 else if i.1 = 8 then 3 else 0⟩, fun m ↦ ?_⟩
    simp only [Fin.sum_univ_succ, Fin.val_zero, Fin.val_succ]; norm_num
    have h7 : 4 ≤ 7 * 2 ^ (m + 7) := by
      have : 1 ≤ 2 ^ (m + 7) := Nat.one_le_pow _ 2 (by decide); omega
    have h8 : 4 ≤ 7 * 2 ^ (m + 8) := by
      have : 1 ≤ 2 ^ (m + 8) := Nat.one_le_pow _ 2 (by decide); omega
    have h9 : 4 ≤ 7 * 2 ^ (m + 9) := by
      have : 1 ≤ 2 ^ (m + 9) := Nat.one_le_pow _ 2 (by decide); omega
    simp only [t, ite_eq_right (by omega : ¬ m + 7 < 7), ite_eq_right (by omega : ¬ m + 8 < 7),
      ite_eq_right (by omega : ¬ m + 9 < 7)]
    rw [Nat.cast_sub h7, Nat.cast_sub h8, Nat.cast_sub h9]; push_cast
    rw [show m + 9 = (m + 7) + 2 by omega, show m + 8 = (m + 7) + 1 by omega]; ring
  · rw [hreflA, Polynomial.leadingCoeff,
      show (3 * Polynomial.X ^ 2 + Polynomial.X : Polynomial ℤ).natDegree = 2 by compute_degree!]
    simp [Polynomial.coeff_X]
  · rw [hreflB, Polynomial.leadingCoeff,
      show (Polynomial.X ^ 2 - 3 * Polynomial.X + 2 : Polynomial ℤ).natDegree = 2 by
        compute_degree!]
    simp [Polynomial.coeff_X]
  · rw [hreflB]; simp
  · intro n hn; rw [hreflA, hreflB]
    have hBpos : 0 < (3 : ℤ) ^ (2 * n) - 3 * (3 : ℤ) ^ n + 2 := by
      have h1 : (3 : ℤ) ≤ 3 ^ n := le_trans (by decide) (pow_le_pow_right₀ (by decide) hn)
      have : (3 : ℤ) ^ (2 * n) = ((3 : ℤ) ^ n) ^ 2 := by rw [← pow_mul, mul_comm 2 n]
      nlinarith
    rcases lt_or_ge n 7 with hn7 | hn7
    · simp only [t, ite_eq_left hn7, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul,
        Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_ofNat]
      rw [show 3 * ((3 : ℤ) ^ n) ^ 2 = 3 * (3 : ℤ) ^ (2 * n) by rw [← pow_mul, mul_comm 2 n],
        show ((3 : ℤ) ^ n) ^ 2 = (3 : ℤ) ^ (2 * n) by rw [← pow_mul, mul_comm 2 n],
        floor_rat_div_eq_ediv _ hBpos,
        Int.toNat_of_nonneg (Int.emod_nonneg _ (pow_ne_zero n (by decide)))]
    · set x : ℤ := (3 : ℤ) ^ n; set u : ℕ → ℤ := fun k ↦ 7 * (2 : ℤ) ^ k - 4
      have htel : ∀ m : ℕ, x ^ m * (3 * x ^ 2 + x) = (x ^ 2 - 3 * x + 2) *
          (∑ k ∈ Finset.range (m + 1), u k * x ^ (m - k)) + (u (m + 1) * x - 2 * u m) := by
        intro m; induction m with
        | zero => simp [u]; ring
        | succ m ih =>
          have hshift : ∑ k ∈ Finset.range (m + 2), u k * x ^ (m + 1 - k) =
              x * (∑ k ∈ Finset.range (m + 1), u k * x ^ (m - k)) + u (m + 1) := by
            rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one, Finset.mul_sum]
            congr 1; refine Finset.sum_congr rfl fun k hk ↦ ?_
            have hk_le : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
            rw [Nat.succ_sub hk_le, pow_succ]; ring
          have hu : u (m + 2) = 3 * u (m + 1) - 2 * u m := by simp [u, pow_succ]; ring
          rw [pow_succ', mul_assoc, ih, hshift, hu]; ring
      have hmod_sum : ∀ m : ℕ,
          (∑ k ∈ Finset.range (m + 1), u k * x ^ (m - k)) % x = u m % x := by
        intro m; induction m with
        | zero => simp
        | succ m _ =>
          have hshift : ∑ k ∈ Finset.range (m + 2), u k * x ^ (m + 1 - k) =
              x * (∑ k ∈ Finset.range (m + 1), u k * x ^ (m - k)) + u (m + 1) := by
            rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one, Finset.mul_sum]
            congr 1; refine Finset.sum_congr rfl fun k hk ↦ ?_
            have hk_le : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
            rw [Nat.succ_sub hk_le, pow_succ]; ring
          rw [hshift, add_comm, Int.add_mul_emod_self_left]
      have hbound : ∀ k : ℕ, 7 ≤ k → (7 : ℤ) * 2 ^ (k + 1) - 4 < (3 : ℤ) ^ k - 3 := by
        intro k hk; obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk; clear hk
        induction m with
        | zero => norm_num
        | succ m ih =>
          rw [show m + 1 + 7 = (m + 7) + 1 by omega, pow_succ (2 : ℤ) ((m + 7) + 1),
            pow_succ (3 : ℤ) (m + 7)]
          have h3 : (2 : ℤ) ≤ (3 : ℤ) ^ (m + 7) :=
            le_trans (by decide : (2 : ℤ) ≤ 3 ^ 1)
              (pow_le_pow_right₀ (by decide : (1 : ℤ) ≤ 3) (by omega))
          linarith
      have hx_ge : (2187 : ℤ) ≤ x :=
        le_trans (by decide) (pow_le_pow_right₀ (by decide : (1 : ℤ) ≤ 3) hn7)
      have hu_n0 : 0 ≤ u n := by
        have : (1 : ℤ) ≤ 2 ^ n := one_le_pow₀ (by decide); simp [u]; linarith
      have hu_n1 : u (n + 1) < x - 3 := hbound n hn7
      have hu_mul : 2 * u n ≤ u (n + 1) := by simp [u, pow_succ]; linarith
      have hr0 : 0 ≤ u (n + 1) * x - 2 * u n := by nlinarith
      have hrB : u (n + 1) * x - 2 * u n < x ^ 2 - 3 * x + 2 := by nlinarith
      have hx_eq : x ^ 2 - 3 * x + 2 = (3 : ℤ) ^ (2 * n) - 3 * (3 : ℤ) ^ n + 2 := by
        simp [x, ← pow_mul, mul_comm 2 n]
      have hdiv : (x ^ n * (3 * x ^ 2 + x)) / (x ^ 2 - 3 * x + 2) =
          ∑ k ∈ Finset.range (n + 1), u k * x ^ (n - k) := by
        rw [htel n, add_comm, Int.add_mul_ediv_left _ _ (hx_eq ▸ hBpos).ne',
          Int.ediv_eq_zero_of_lt hr0 hrB, zero_add]
      have hpow_sq : (3 : ℤ) ^ (n ^ 2) = x ^ n := by simp [x, ← pow_mul, sq]
      simp only [t, ite_eq_right (by omega : ¬ n < 7), Polynomial.eval_add, Polynomial.eval_sub,
        Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_ofNat]
      rw [← hpow_sq.symm]
      change ((7 * 2 ^ n - 4 : ℕ) : ℤ) =
        ⌊((x ^ n * (3 * x ^ 2 + x) : ℤ) : ℚ) / ((x ^ 2 - 3 * x + 2 : ℤ) : ℚ)⌋ % x
      rw [floor_rat_div_eq_ediv _ (hx_eq ▸ hBpos), hdiv, hmod_sum n,
        Int.emod_eq_of_lt hu_n0 (by linarith)]
      have hnat : 4 ≤ 7 * 2 ^ n := by have : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by decide); omega
      rw [Nat.cast_sub hnat]; simp [u]
  · rintro ⟨e, he2, he⟩; rw [hreflA, hreflB] at he
    have ht1 : t 1 = 0 := by decide
    have ht2 : t 2 = 4 := by decide
    rcases lt_or_ge e 28 with he28 | he28
    · have h1 := he 1 (by decide); have h2 := he 2 (by decide)
      rw [ht1] at h1; rw [ht2] at h2
      interval_cases e <;> first | (norm_num at h1; done) | norm_num at h2
    · have h1 := he 1 (by decide); rw [ht1] at h1
      simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
        Polynomial.eval_X, Polynomial.eval_ofNat, pow_one, one_pow] at h1
      set ez : ℤ := (e : ℤ)
      have hez28 : (28 : ℤ) ≤ ez := by dsimp [ez]; exact_mod_cast he28
      have hdecomp : -ez * (3 * ez ^ 2 + ez) =
          (ez ^ 2 - 3 * ez + 2) * -(3 * ez + 11) + (ez ^ 2 - 27 * ez + 22) := by ring
      have hr0 : 0 ≤ ez ^ 2 - 27 * ez + 22 := by nlinarith
      have hrB : ez ^ 2 - 27 * ez + 22 < ez ^ 2 - 3 * ez + 2 := by nlinarith
      have hm1 : (-ez * (3 * ez ^ 2 + ez)) % (ez ^ 2 - 3 * ez + 2) = ez ^ 2 - 27 * ez + 22 := by
        rw [hdecomp, add_comm, Int.add_mul_emod_self_left, Int.emod_eq_of_lt hr0 hrB]
      have hm2 : (ez ^ 2 - 27 * ez + 22) % ez = 22 := by
        rw [show ez ^ 2 - 27 * ez + 22 = 22 + ez * (ez - 27) by ring, Int.add_mul_emod_self_left,
          Int.emod_eq_of_lt (by decide) (by linarith)]
      rw [hm1, hm2] at h1; norm_num at h1

end Papers.arxiv_2502_16928
