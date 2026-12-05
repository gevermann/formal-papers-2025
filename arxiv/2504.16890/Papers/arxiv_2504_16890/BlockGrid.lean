module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lauren Conger, Franca Hoffmann, Ricardo
   Baptista, Eric Mazumdar, "Computing Optimal Transport Plans via Min-Max Gradient Flows",
   arXiv:2504.16890, https://arxiv.org/abs/2504.16890. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2504_16890.Defs

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.MeasureTheory.Measure.Sum

/-!
# Countable Three-State Block Counterexample Grid and Admissibility

Constructs the parameterized countable 3-state-per-block discrete family `(blockCost, blockMu,
blockNu)` on `EuclideanSpace ℝ (Fin 1)` used to refute `lem:cv_second_moments`, `lem:continuity_b`
in `W₂`, and `W₂`-convergence of the final Corollary in Section 3 of `arXiv:2504.16890`.

## Main declarations

* `Papers.arxiv_2504_16890.toE1`: canonical embedding `ℝ → EuclideanSpace ℝ (Fin 1)`.
* `Papers.arxiv_2504_16890.BlockParam`: parameter predicate for inverse-temperature targets
  `\beta^*_k \in [1/(k+1), 2]` with summable tails `(k+1) e^{-(k+1)^3 |\beta - \beta^*_k|}`.
* `Papers.arxiv_2504_16890.blockCost`, `Papers.arxiv_2504_16890.blockMu`,
  `Papers.arxiv_2504_16890.blockNu`: nonnegative lower semicontinuous cost and probability
  measures with finite second moments.
* `Papers.arxiv_2504_16890.blockParam_admissible`: proof of `AssumpAdmissible blockCost
  (blockMu βstar) blockNu` for every `BlockParam βstar`.

## Source correspondence

* Section 3.2–3.3 (`arxiv.tex:173-176, 330-332, 373-375, 497-499`): counterexample domain and
  Assumption 3.1 verification for `SecondMomentErrata.lean`.
-/

public section

noncomputable section

namespace Papers.arxiv_2504_16890

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal

/-! ### 1. 1D Euclidean embedding and block parameters -/

/-- Canonical embedding of `ℝ` into `EuclideanSpace ℝ (Fin 1)`. -/
def toE1 (r : ℝ) : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ : Fin 1 ↦ r)

@[simp]
theorem toE1_apply (r : ℝ) (i : Fin 1) : toE1 r i = r := (rfl)

theorem toE1_injective : Function.Injective toE1 := fun _ _ h ↦ by
  simpa only [toE1_apply] using congrFun (congrArg WithLp.ofLp h) 0

@[simp]
theorem norm_toE1 (r : ℝ) : ‖toE1 r‖ = |r| := by
  have hsq : ‖toE1 r‖ ^ 2 = r ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]; simp [toE1_apply]
  rw [← Real.sqrt_sq (norm_nonneg _), hsq, Real.sqrt_sq_eq_abs]

@[simp]
theorem dist_toE1 (r s : ℝ) : dist (toE1 r) (toE1 s) = |r - s| := by
  rw [dist_eq_norm, show toE1 r - toE1 s = toE1 (r - s) from rfl, norm_toE1]

/-- Parameter family `\beta^* : ℕ → ℝ` satisfying `1/(k+1) \le \beta^*_k \le 2` and exponential
tail summability for every `\beta > 0`. -/
structure BlockParam (βstar : ℕ → ℝ) : Prop where
  lo : ∀ k : ℕ, 1 / ((k : ℝ) + 1) ≤ βstar k
  hi : ∀ k : ℕ, βstar k ≤ 2
  summable_tail : ∀ β : ℝ, 0 < β →
    Summable fun k : ℕ ↦ ((k : ℝ) + 1) * Real.exp (-((k : ℝ) + 1) ^ 3 * |β - βstar k|)

/-- Dyadic block probability `q_k = 2^{-(k+1)}`. -/
def blockQ (k : ℕ) : ℝ := (1 / 2 : ℝ) ^ (k + 1)

/-- Intermediate block energy `d_k = (k+1)^3`. -/
def blockD (k : ℕ) : ℝ := ((k : ℝ) + 1) ^ 3

/-- High block energy `M_k = 4 d_k = 4(k+1)^3`. -/
def blockM (k : ℕ) : ℝ := 4 * blockD k

/-- Large coordinate height `H_k = \exp(4(k+1)^3)`. -/
def blockH (k : ℕ) : ℝ := Real.exp (blockM k)

/-- Weight of state `i = 0` in block `k`: `a_k = (q_k/2) \exp(-M_k \beta^*_k)`. -/
def blockA (βstar : ℕ → ℝ) (k : ℕ) : ℝ :=
  (blockQ k / 2) * Real.exp (-blockM k * βstar k)

/-- Second-moment target weight `B_k = \frac{k+1}{10} \exp(-d_k \beta^*_k)`. -/
def blockB_moment (βstar : ℕ → ℝ) (k : ℕ) : ℝ :=
  (1 / 10 : ℝ) * ((k : ℝ) + 1) * Real.exp (-blockD k * βstar k)

/-- Weight of state `i = 1` in block `k`: `b_k = B_k / H_k^2`. -/
def blockB (βstar : ℕ → ℝ) (k : ℕ) : ℝ := blockB_moment βstar k / blockH k ^ 2

/-- Weight of state `i = 2` in block `k`: `p_{k,2} = q_k - a_k - b_k`. -/
def blockP2 (βstar : ℕ → ℝ) (k : ℕ) : ℝ := blockQ k - blockA βstar k - blockB βstar k

/-- Probability weights `p_{k,i}` (`i : Fin 3`) on the three states in block `k`. -/
def blockP (βstar : ℕ → ℝ) (k : ℕ) (i : Fin 3) : ℝ :=
  match i with
  | 0 => blockA βstar k
  | 1 => blockB βstar k
  | 2 => blockP2 βstar k

theorem blockQ_def (k : ℕ) : blockQ k = (1 / 2 : ℝ) ^ (k + 1) := (rfl)
theorem blockD_def (k : ℕ) : blockD k = ((k : ℝ) + 1) ^ 3 := (rfl)
theorem blockH_def (k : ℕ) : blockH k = Real.exp (blockM k) := (rfl)
theorem blockA_def (βstar : ℕ → ℝ) (k : ℕ) :
    blockA βstar k = (blockQ k / 2) * Real.exp (-blockM k * βstar k) := (rfl)
theorem blockB_moment_def (βstar : ℕ → ℝ) (k : ℕ) :
    blockB_moment βstar k = (1 / 10 : ℝ) * ((k : ℝ) + 1) * Real.exp (-blockD k * βstar k) :=
  (rfl)
theorem blockB_def (βstar : ℕ → ℝ) (k : ℕ) :
    blockB βstar k = blockB_moment βstar k / blockH k ^ 2 := (rfl)
theorem blockP2_def (βstar : ℕ → ℝ) (k : ℕ) :
    blockP2 βstar k = blockQ k - blockA βstar k - blockB βstar k := (rfl)

@[simp] theorem blockP_zero (βstar : ℕ → ℝ) (k : ℕ) : blockP βstar k 0 = blockA βstar k := (rfl)
@[simp] theorem blockP_one (βstar : ℕ → ℝ) (k : ℕ) : blockP βstar k 1 = blockB βstar k := (rfl)
@[simp] theorem blockP_two (βstar : ℕ → ℝ) (k : ℕ) : blockP βstar k 2 = blockP2 βstar k := (rfl)

theorem blockQ_pos (k : ℕ) : 0 < blockQ k := by unfold blockQ; positivity
theorem blockD_ge_one (k : ℕ) : 1 ≤ blockD k := by
  have hk : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith
  simpa [blockD] using one_le_pow₀ hk
theorem blockM_eq (k : ℕ) : blockM k = 4 * blockD k := (rfl)
theorem blockM_ge_four (k : ℕ) : 4 ≤ blockM k := by linarith [blockD_ge_one k, blockM_eq k]
theorem blockH_gt_one (k : ℕ) : 1 < blockH k :=
  Real.one_lt_exp_iff.mpr (by linarith [blockM_ge_four k])
theorem blockA_pos (βstar : ℕ → ℝ) (k : ℕ) : 0 < blockA βstar k := by
  unfold blockA; exact mul_pos (half_pos (blockQ_pos k)) (Real.exp_pos _)
theorem blockB_moment_pos (βstar : ℕ → ℝ) (k : ℕ) : 0 < blockB_moment βstar k := by
  unfold blockB_moment; positivity
theorem blockB_pos (βstar : ℕ → ℝ) (k : ℕ) : 0 < blockB βstar k := by
  unfold blockB
  exact div_pos (blockB_moment_pos βstar k) (sq_pos_of_pos (zero_lt_one.trans (blockH_gt_one k)))

theorem blockB_mul_H_sq (βstar : ℕ → ℝ) (k : ℕ) :
    blockB βstar k * blockH k ^ 2 = blockB_moment βstar k := by
  unfold blockB
  exact div_mul_cancel₀ _ (sq_pos_of_pos (zero_lt_one.trans (blockH_gt_one k))).ne'

theorem summable_blockQ : Summable blockQ := by
  have h : blockQ = fun k : ℕ ↦ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ k := funext fun k ↦ by
    simp [blockQ, pow_succ']
  rw [h]; exact summable_geometric_two.mul_left _

theorem tsum_blockQ : ∑' k : ℕ, blockQ k = 1 := by
  have h : blockQ = fun k : ℕ ↦ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ k := funext fun k ↦ by
    simp [blockQ, pow_succ']
  rw [h, tsum_mul_left, tsum_geometric_two]; norm_num

private lemma two_pow_le_exp (n : ℕ) : (2 : ℝ) ^ n ≤ Real.exp n := by
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  calc (2 : ℝ) ^ n ≤ (Real.exp 1) ^ n := pow_le_pow_left₀ (by norm_num) h2 n
    _ = Real.exp n := by rw [← Real.exp_nat_mul, mul_one]

theorem blockB_le_blockA {βstar : ℕ → ℝ} (hβ : BlockParam βstar) (k : ℕ) :
    blockB βstar k ≤ blockA βstar k := by
  have hpow : blockH k ^ 2 = Real.exp (8 * blockD k) := by
    rw [blockH, sq, ← Real.exp_add, blockM]; ring_nf
  have hratio : blockB βstar k / blockA βstar k =
      ((1 / 5 : ℝ) * ((k : ℝ) + 1) * (2 : ℝ) ^ (k + 1)) *
        Real.exp (3 * blockD k * βstar k - 8 * blockD k) := by
    rw [blockB, blockB_moment, hpow, blockA, blockQ]
    have hq_inv : ((1 / 2 : ℝ) ^ (k + 1))⁻¹ = (2 : ℝ) ^ (k + 1) := by
      rw [one_div, inv_pow, inv_inv]
    have hexp : Real.exp (-blockD k * βstar k) /
        (Real.exp (8 * blockD k) * Real.exp (-blockM k * βstar k)) =
        Real.exp (3 * blockD k * βstar k - 8 * blockD k) := by
      rw [← Real.exp_add, ← Real.exp_sub, blockM]
      congr 1; ring
    calc ((1 / 10 : ℝ) * ((k : ℝ) + 1) * Real.exp (-blockD k * βstar k) /
          Real.exp (8 * blockD k)) /
          (((1 / 2 : ℝ) ^ (k + 1) / 2) * Real.exp (-blockM k * βstar k))
        = ((1 / 10 : ℝ) * ((k : ℝ) + 1) * (2 * ((1 / 2 : ℝ) ^ (k + 1))⁻¹)) *
            (Real.exp (-blockD k * βstar k) /
              (Real.exp (8 * blockD k) * Real.exp (-blockM k * βstar k))) := by
          field_simp
      _ = ((1 / 5 : ℝ) * ((k : ℝ) + 1) * (2 : ℝ) ^ (k + 1)) *
            Real.exp (3 * blockD k * βstar k - 8 * blockD k) := by
          rw [hq_inv, hexp]; ring
  have hk_exp : (k : ℝ) + 1 ≤ Real.exp ((k : ℝ) + 1) := by
    linarith [Real.add_one_le_exp ((k : ℝ) + 1)]
  have hprod_le : (1 / 5 : ℝ) * ((k : ℝ) + 1) * (2 : ℝ) ^ (k + 1) ≤
      Real.exp (2 * ((k : ℝ) + 1)) := by
    have h1 : (k : ℝ) + 1 ≤ Real.exp ((k : ℝ) + 1) := hk_exp
    have h2 : (2 : ℝ) ^ (k + 1) ≤ Real.exp ((k + 1 : ℕ)) := two_pow_le_exp (k + 1)
    push_cast at h2
    calc (1 / 5 : ℝ) * ((k : ℝ) + 1) * (2 : ℝ) ^ (k + 1)
        ≤ 1 * Real.exp ((k : ℝ) + 1) * Real.exp ((k : ℝ) + 1) := by
          gcongr; norm_num
      _ = Real.exp (2 * ((k : ℝ) + 1)) := by rw [one_mul, ← Real.exp_add]; ring_nf
  have hd_ge : (k : ℝ) + 1 ≤ blockD k := by
    have hk1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith
    calc (k : ℝ) + 1 = ((k : ℝ) + 1) * 1 := (mul_one _).symm
      _ ≤ ((k : ℝ) + 1) * ((k : ℝ) + 1) ^ 2 := by gcongr; exact one_le_pow₀ hk1
      _ = blockD k := by unfold blockD; ring
  have hexp_le : Real.exp (3 * blockD k * βstar k - 8 * blockD k) ≤ Real.exp (-2 * blockD k) := by
    rw [Real.exp_le_exp]
    have hd0 : 0 ≤ blockD k := by linarith [blockD_ge_one k]
    nlinarith [hβ.hi k]
  have hle1 : blockB βstar k / blockA βstar k ≤ 1 := by
    rw [hratio]
    calc ((1 / 5 : ℝ) * ((k : ℝ) + 1) * (2 : ℝ) ^ (k + 1)) *
          Real.exp (3 * blockD k * βstar k - 8 * blockD k)
        ≤ Real.exp (2 * ((k : ℝ) + 1)) * Real.exp (-2 * blockD k) :=
          mul_le_mul hprod_le hexp_le (Real.exp_pos _).le (by positivity)
      _ = Real.exp (2 * ((k : ℝ) + 1) - 2 * blockD k) := by rw [← Real.exp_add]; ring_nf
      _ ≤ Real.exp 0 := Real.exp_le_exp.mpr (by linarith)
      _ = 1 := Real.exp_zero
  exact (div_le_one (blockA_pos βstar k)).mp hle1

theorem blockA_le_blockQ_div_ten {βstar : ℕ → ℝ} (hβ : BlockParam βstar) (k : ℕ) :
    blockA βstar k ≤ blockQ k / 10 := by
  have hprod : 4 ≤ blockM k * βstar k := by
    have hk1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith
    have hd0 : 0 ≤ blockD k := by unfold blockD; positivity
    have hmul : ((k : ℝ) + 1) ^ 2 ≤ blockD k * βstar k := by
      have := mul_le_mul_of_nonneg_left (hβ.lo k) hd0
      calc ((k : ℝ) + 1) ^ 2 = blockD k * (1 / ((k : ℝ) + 1)) := by
            unfold blockD; field_simp
        _ ≤ blockD k * βstar k := this
    have hsq : (1 : ℝ) ≤ ((k : ℝ) + 1) ^ 2 := one_le_pow₀ hk1
    rw [blockM_eq]; linarith
  have hexp5 : Real.exp (-blockM k * βstar k) ≤ 1 / 5 := by
    have h5 : (5 : ℝ) ≤ Real.exp (blockM k * βstar k) :=
      (by linarith [Real.add_one_le_exp (4 : ℝ)] : (5 : ℝ) ≤ Real.exp 4).trans
        (Real.exp_le_exp.mpr hprod)
    rw [show -blockM k * βstar k = -(blockM k * βstar k) by ring, Real.exp_neg, one_div]
    exact inv_anti₀ (by norm_num) h5
  rw [blockA]
  calc (blockQ k / 2) * Real.exp (-blockM k * βstar k)
      ≤ (blockQ k / 2) * (1 / 5) :=
        mul_le_mul_of_nonneg_left hexp5 (half_pos (blockQ_pos k)).le
    _ = blockQ k / 10 := by ring

theorem blockP2_ge {βstar : ℕ → ℝ} (hβ : BlockParam βstar) (k : ℕ) :
    4 / 5 * blockQ k ≤ blockP2 βstar k := by
  unfold blockP2
  linarith [blockB_le_blockA hβ k, blockA_le_blockQ_div_ten hβ k]

theorem blockP_pos {βstar : ℕ → ℝ} (hβ : BlockParam βstar) (k : ℕ) (i : Fin 3) :
    0 < blockP βstar k i := by
  fin_cases i
  · exact blockA_pos βstar k
  · exact blockB_pos βstar k
  · exact lt_of_lt_of_le (mul_pos (by norm_num) (blockQ_pos k)) (blockP2_ge hβ k)

theorem sum_blockP (βstar : ℕ → ℝ) (k : ℕ) : ∑ i : Fin 3, blockP βstar k i = blockQ k := by
  simp [Fin.sum_univ_three, blockP, blockP2]

theorem blockP_le_blockQ {βstar : ℕ → ℝ} (hβ : BlockParam βstar) (k : ℕ) (i : Fin 3) :
    blockP βstar k i ≤ blockQ k := by
  calc blockP βstar k i ≤ ∑ j : Fin 3, blockP βstar k j :=
        Finset.single_le_sum (fun j _ ↦ (blockP_pos hβ k j).le) (Finset.mem_univ i)
    _ = blockQ k := sum_blockP βstar k

theorem summable_blockP {βstar : ℕ → ℝ} (hβ : BlockParam βstar) :
    Summable fun a : ℕ × Fin 3 ↦ blockP βstar a.1 a.2 :=
  (summable_prod_of_nonneg fun a ↦ (blockP_pos hβ a.1 a.2).le).2
    ⟨fun _ ↦ Summable.of_finite, by simpa only [tsum_fintype, sum_blockP] using summable_blockQ⟩

theorem tsum_blockP {βstar : ℕ → ℝ} (hβ : BlockParam βstar) :
    ∑' a : ℕ × Fin 3, blockP βstar a.1 a.2 = 1 := by
  have h := summable_blockP hβ
  rw [h.tsum_prod' (fun _ ↦ Summable.of_finite),
    show (fun k ↦ ∑' i : Fin 3, blockP βstar k i) = blockQ from funext fun k ↦ by
      rw [tsum_fintype, sum_blockP], tsum_blockQ]

theorem summable_blockB_moment {βstar : ℕ → ℝ} (hβ : BlockParam βstar) :
    Summable (blockB_moment βstar) := by
  refine Summable.of_nonneg_of_le (fun k ↦ (blockB_moment_pos βstar k).le) (fun k ↦ ?_)
    ((summable_geometric_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (by norm_num :
      (-1 : ℝ) < 0))).mul_left (1 / 10 : ℝ))
  have h1 : ((k : ℝ) + 1) ≤ Real.exp ((k : ℝ) + 1) := by
    linarith [Real.add_one_le_exp ((k : ℝ) + 1)]
  have h2 : ((k : ℝ) + 1) ^ 2 ≤ blockD k * βstar k := by
    have hk : 0 ≤ blockD k := by linarith [blockD_ge_one k]
    calc ((k : ℝ) + 1) ^ 2 = blockD k * (1 / ((k : ℝ) + 1)) := by unfold blockD; field_simp
      _ ≤ blockD k * βstar k := mul_le_mul_of_nonneg_left (hβ.lo k) hk
  have hk_sq : (k : ℝ) ≤ (k : ℝ) * ((k : ℝ) + 1) :=
    le_mul_of_one_le_right (Nat.cast_nonneg k) (by linarith)
  have hexp : ((k : ℝ) + 1) * Real.exp (-blockD k * βstar k) ≤ Real.exp (-1 : ℝ) ^ k := by
    calc ((k : ℝ) + 1) * Real.exp (-blockD k * βstar k)
        ≤ Real.exp ((k : ℝ) + 1) * Real.exp (-((k : ℝ) + 1) ^ 2) := by
          gcongr; linarith
      _ = Real.exp (-((k : ℝ) * ((k : ℝ) + 1))) := by rw [← Real.exp_add]; ring_nf
      _ ≤ Real.exp (-(k : ℝ)) := Real.exp_le_exp.mpr (by linarith)
      _ = Real.exp (-1 : ℝ) ^ k := by rw [← Real.exp_nat_mul]; ring_nf
  rw [blockB_moment, mul_assoc]
  exact mul_le_mul_of_nonneg_left hexp (by norm_num)

theorem summable_blockQ_mul_pow (m : ℕ) : Summable fun k : ℕ ↦ blockQ k * ((k : ℝ) + 1) ^ m := by
  have hpoly := (summable_pow_mul_geometric_of_norm_lt_one m
    (by norm_num : ‖(1 / 2 : ℝ)‖ < 1)).mul_left ((1 / 2 : ℝ) * 2 ^ m)
  have hsum_dom : Summable fun k : ℕ ↦
      ((1 / 2 : ℝ) * 2 ^ m) * ((k : ℝ) ^ m * (1 / 2 : ℝ) ^ k) +
        ((1 / 2 : ℝ) * 2 ^ m) * (1 / 2 : ℝ) ^ k :=
    hpoly.add (summable_geometric_two.mul_left _)
  refine Summable.of_nonneg_of_le
    (fun k ↦ mul_nonneg (blockQ_pos k).le (by positivity)) (fun k ↦ ?_) hsum_dom
  have hk : ((k : ℝ) + 1) ^ m ≤ 2 ^ m * ((k : ℝ) ^ m + 1) := by
    by_cases hk0 : k = 0
    · subst hk0
      simp only [Nat.cast_zero, zero_add, one_pow]
      have h0m : (0 : ℝ) ≤ (0 : ℝ) ^ m := by positivity
      have h2m : (1 : ℝ) ≤ (2 : ℝ) ^ m := one_le_pow₀ (by norm_num)
      nlinarith
    · have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast Nat.pos_of_ne_zero hk0
      calc ((k : ℝ) + 1) ^ m ≤ (2 * (k : ℝ)) ^ m := pow_le_pow_left₀ (by positivity) (by linarith) m
        _ = 2 ^ m * (k : ℝ) ^ m := mul_pow _ _ _
        _ ≤ 2 ^ m * ((k : ℝ) ^ m + 1) := by gcongr; linarith
  have hsplit : ((1 / 2 : ℝ) * 2 ^ m) * ((k : ℝ) ^ m * (1 / 2 : ℝ) ^ k) +
      ((1 / 2 : ℝ) * 2 ^ m) * (1 / 2 : ℝ) ^ k =
      (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ k * (2 ^ m * ((k : ℝ) ^ m + 1)) := by ring
  rw [hsplit, blockQ, pow_succ']
  have hhalf : 0 ≤ (1 / 2 : ℝ) ^ k := by positivity
  calc (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ k * ((k : ℝ) + 1) ^ m
      ≤ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ k * (2 ^ m * ((k : ℝ) ^ m + 1)) := by gcongr

/-! ### 2. Grid points, separation, and lower semicontinuous cost -/

/-- Scalar coordinate of `x_{k,i}` (`x_{k,0} = -(3k+1)`, `x_{k,1} = H_k`, `x_{k,2} = -(3k+2)`). -/
def blockXVal (k : ℕ) (i : Fin 3) : ℝ :=
  match i with
  | 0 => -((3 * (k : ℝ)) + 1)
  | 1 => blockH k
  | 2 => -((3 * (k : ℝ)) + 2)

/-- Scalar coordinate of `y_k = k + 1`. -/
def blockYVal (k : ℕ) : ℝ := (k : ℝ) + 1

/-- Grid point `x_{k,i}` in `EuclideanSpace ℝ (Fin 1)`. -/
def blockPtX (a : ℕ × Fin 3) : EuclideanSpace ℝ (Fin 1) := toE1 (blockXVal a.1 a.2)

/-- Grid point `y_k` in `EuclideanSpace ℝ (Fin 1)`. -/
def blockPtY (k : ℕ) : EuclideanSpace ℝ (Fin 1) := toE1 (blockYVal k)

/-- Joint grid point `(x_{k,i}, y_j)` in `WithLp 2 (ℝ^1 × ℝ^1)`. -/
def blockPtZ (a : ℕ × Fin 3) (j : ℕ) :
    WithLp 2 (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) :=
  WithLp.toLp 2 (blockPtX a, blockPtY j)

private lemma blockH_step_ge_one {k₁ k₂ : ℕ} (hk : k₁ < k₂) : 1 ≤ blockH k₂ - blockH k₁ := by
  have hm : blockM k₁ + 1 ≤ blockM k₂ := by
    have hk12 : (k₁ : ℝ) + 1 + 1 ≤ (k₂ : ℝ) + 1 := by exact_mod_cast (by omega : k₁ + 2 ≤ k₂ + 1)
    have hpow : ((k₁ : ℝ) + 1 + 1) ^ 3 ≤ ((k₂ : ℝ) + 1) ^ 3 :=
      pow_le_pow_left₀ (by positivity) hk12 3
    have hd : blockD k₁ + 1 ≤ blockD k₂ := by
      unfold blockD
      nlinarith [show (0 : ℝ) ≤ (k₁ : ℝ) + 1 by positivity]
    rw [blockM_eq, blockM_eq]; linarith
  have hexp1 : 1 ≤ Real.exp (blockM k₂ - blockM k₁) - 1 := by
    have := Real.add_one_le_exp (blockM k₂ - blockM k₁)
    linarith
  have heq : blockH k₂ - blockH k₁ = blockH k₁ * (Real.exp (blockM k₂ - blockM k₁) - 1) := by
    rw [blockH, blockH, mul_sub, mul_one, ← Real.exp_add]; ring_nf
  rw [heq]
  exact one_le_mul_of_one_le_of_one_le (blockH_gt_one k₁).le hexp1

theorem blockPtX_separated {a b : ℕ × Fin 3} (hab : a ≠ b) :
    1 ≤ dist (blockPtX a) (blockPtX b) := by
  rw [blockPtX, blockPtX, dist_toE1]
  rcases a with ⟨k₁, i₁⟩; rcases b with ⟨k₂, i₂⟩
  have hneg : ∀ (n₁ n₂ : ℕ), n₁ ≠ n₂ → (1 : ℝ) ≤ |-(n₁ : ℝ) - (-(n₂ : ℝ))| := fun n₁ n₂ hne ↦ by
    have : ((n₂ : ℤ) - n₁) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hne.symm)
    have h1 : (1 : ℝ) ≤ |((n₂ : ℤ) - n₁ : ℝ)| := by exact_mod_cast Int.one_le_abs this
    simpa [show -((n₁ : ℝ)) - -(n₂ : ℝ) = ((n₂ : ℤ) - n₁ : ℝ) by push_cast; ring] using h1
  fin_cases i₁ <;> fin_cases i₂ <;> simp only [blockXVal]
  · simpa [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] using
      hneg (3 * k₁ + 1) (3 * k₂ + 1) (fun h ↦ hab (Prod.ext (by omega) rfl))
  · have := blockH_gt_one k₂; rw [abs_of_neg (by linarith)]; linarith
  · simpa [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] using
      hneg (3 * k₁ + 1) (3 * k₂ + 2) (fun h ↦ by omega)
  · have := blockH_gt_one k₁; rw [abs_of_pos (by linarith)]; linarith
  · have hk : k₁ ≠ k₂ := fun h ↦ hab (Prod.ext h rfl)
    rcases lt_or_gt_of_ne hk with hlt | hgt
    · rw [abs_of_neg (by linarith [blockH_step_ge_one hlt])]; linarith [blockH_step_ge_one hlt]
    · rw [abs_of_pos (by linarith [blockH_step_ge_one hgt])]; linarith [blockH_step_ge_one hgt]
  · have := blockH_gt_one k₁; rw [abs_of_pos (by linarith)]; linarith
  · simpa [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] using
      hneg (3 * k₁ + 2) (3 * k₂ + 1) (fun h ↦ by omega)
  · have := blockH_gt_one k₂; rw [abs_of_neg (by linarith)]; linarith
  · simpa [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] using
      hneg (3 * k₁ + 2) (3 * k₂ + 2) (fun h ↦ hab (Prod.ext (by omega) rfl))

theorem blockPtX_injective : Function.Injective blockPtX := fun a b h ↦ by
  by_contra hne
  have := blockPtX_separated hne
  rw [h, dist_self] at this; linarith

theorem blockPtY_separated {j₁ j₂ : ℕ} (hj : j₁ ≠ j₂) :
    1 ≤ dist (blockPtY j₁) (blockPtY j₂) := by
  rw [blockPtY, blockPtY, dist_toE1, blockYVal, blockYVal]
  have : ((j₁ : ℤ) - j₂) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hj)
  have h1 : (1 : ℝ) ≤ |((j₁ : ℤ) - j₂ : ℝ)| := by exact_mod_cast Int.one_le_abs this
  simpa [show ((j₁ : ℝ) + 1) - ((j₂ : ℝ) + 1) = ((j₁ : ℤ) - j₂ : ℝ) by push_cast; ring] using h1

theorem blockPtY_injective : Function.Injective blockPtY := fun a b h ↦ by
  by_contra hne
  have := blockPtY_separated hne
  rw [h, dist_self] at this; linarith

theorem blockPtZ_injective : Function.Injective (fun p : (ℕ × Fin 3) × ℕ ↦ blockPtZ p.1 p.2) :=
  fun _ _ h ↦ by
    have hxy : (_, _) = (_, _) := congrArg WithLp.ofLp h
    rw [Prod.mk.injEq] at hxy
    exact Prod.ext (blockPtX_injective hxy.1) (blockPtY_injective hxy.2)

theorem norm_blockPtX_ge (k : ℕ) (i : Fin 3) : (k : ℝ) + 1 ≤ ‖blockPtX (k, i)‖ := by
  rw [blockPtX, norm_toE1]
  fin_cases i <;> simp only [blockXVal]
  · rw [abs_neg, abs_of_pos (by positivity)]; linarith
  · rw [abs_of_pos (by linarith [blockH_gt_one k]), blockH]
    have hm : (k : ℝ) + 1 ≤ blockM k := by
      have hk1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith
      calc (k : ℝ) + 1 ≤ ((k : ℝ) + 1) * ((k : ℝ) + 1) ^ 2 := by
            simpa using mul_le_mul_of_nonneg_left (one_le_pow₀ hk1) (by positivity)
        _ = blockD k := by unfold blockD; ring
        _ ≤ blockM k := by linarith [blockM_eq k, blockD_ge_one k]
    linarith [Real.add_one_le_exp (blockM k)]
  · rw [abs_neg, abs_of_pos (by positivity)]; linarith

theorem norm_blockPtX_sq_le (k : ℕ) (i : Fin 3) (hi : i = 0 ∨ i = 2) :
    ‖blockPtX (k, i)‖ ^ 2 ≤ 9 * ((k : ℝ) + 1) ^ 2 := by
  rw [blockPtX, norm_toE1, sq_abs]
  rcases hi with rfl | rfl <;> simp only [blockXVal] <;> nlinarith [Nat.cast_nonneg (α := ℝ) k]

theorem norm_blockPtY_eq (k : ℕ) : ‖blockPtY k‖ = (k : ℝ) + 1 := by
  rw [blockPtY, norm_toE1, blockYVal, abs_of_pos (by positivity)]

/-- Cost table `c(x_{k,i}, y_j)` on the discrete grid. -/
def blockCostVal (k : ℕ) (i : Fin 3) (j : ℕ) : ℝ :=
  if j = k then
    match i with
    | 0 => 0
    | 1 => blockD k
    | 2 => blockM k
  else blockM k + blockM j + 1

theorem blockPtZ_def (a : ℕ × Fin 3) (j : ℕ) :
    blockPtZ a j = WithLp.toLp 2 (blockPtX a, blockPtY j) := (rfl)

@[simp]
theorem norm_blockPtX_one (k : ℕ) : ‖blockPtX (k, 1)‖ = blockH k := by
  rw [blockPtX, norm_toE1, blockXVal, abs_of_pos (zero_lt_one.trans (blockH_gt_one k))]

@[simp]
theorem norm_blockPtZ_sq (a : ℕ × Fin 3) (j : ℕ) :
    ‖blockPtZ a j‖ ^ 2 = ‖blockPtX a‖ ^ 2 + ‖blockPtY j‖ ^ 2 := by
  simpa [blockPtZ_def] using WithLp.prod_norm_sq_eq_of_L2 (blockPtZ a j)

@[simp] theorem blockCostVal_self_zero (k : ℕ) : blockCostVal k 0 k = 0 := by
  simp [blockCostVal]
@[simp] theorem blockCostVal_self_one (k : ℕ) : blockCostVal k 1 k = blockD k := by
  simp [blockCostVal]
@[simp] theorem blockCostVal_self_two (k : ℕ) : blockCostVal k 2 k = blockM k := by
  simp [blockCostVal]

theorem blockCostVal_of_ne (k : ℕ) (i : Fin 3) {j : ℕ} (hj : j ≠ k) :
    blockCostVal k i j = blockM k + blockM j + 1 := by
  simp [blockCostVal, hj]

theorem blockCostVal_self_le_blockM (k : ℕ) (i : Fin 3) : blockCostVal k i k ≤ blockM k := by
  fin_cases i <;> simp <;> linarith [blockD_ge_one k, blockM_ge_four k, blockM_eq k]

theorem blockCostVal_nonneg (k : ℕ) (i : Fin 3) (j : ℕ) : 0 ≤ blockCostVal k i j := by
  unfold blockCostVal; split_ifs
  · fin_cases i
    · exact le_rfl
    · exact (by linarith [blockD_ge_one k])
    · exact (by linarith [blockM_ge_four k])
  · linarith [blockM_ge_four k, blockM_ge_four j]

theorem blockCostVal_le (k : ℕ) (i : Fin 3) (j : ℕ) :
    blockCostVal k i j ≤ blockM k + blockM j + 1 := by
  unfold blockCostVal; split_ifs
  · fin_cases i <;> linarith [blockD_ge_one k, blockM_ge_four k, blockM_ge_four j, blockM_eq k]
  · exact le_rfl

/-- Lower semicontinuous cost `blockCost` coinciding with `blockCostVal` on `S_X × S_Y` and
`4‖x‖^3 + 4‖y‖^3 + 1` elsewhere. -/
def blockCost (z : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) : ℝ :=
  @dite ℝ ((∃ a : ℕ × Fin 3, blockPtX a = z.1) ∧ (∃ j : ℕ, blockPtY j = z.2))
    (Classical.propDecidable _)
    (fun h ↦ blockCostVal h.1.choose.1 h.1.choose.2 h.2.choose)
    (fun _ ↦ 4 * ‖z.1‖ ^ 3 + 4 * ‖z.2‖ ^ 3 + 1)

theorem blockCost_apply_grid (k : ℕ) (i : Fin 3) (j : ℕ) :
    blockCost (blockPtX (k, i), blockPtY j) = blockCostVal k i j := by
  have h : (∃ a : ℕ × Fin 3, blockPtX a = blockPtX (k, i)) ∧ (∃ m : ℕ, blockPtY m = blockPtY j) :=
    ⟨⟨(k, i), rfl⟩, ⟨j, rfl⟩⟩
  dsimp only [blockCost]
  rw [dite_eq_left h]
  have ha : h.1.choose = (k, i) := blockPtX_injective h.1.choose_spec
  have hj : h.2.choose = j := blockPtY_injective h.2.choose_spec
  rw [ha, hj]

theorem blockCost_nonneg (z : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) :
    0 ≤ blockCost z := by
  unfold blockCost; split_ifs
  · exact blockCostVal_nonneg _ _ _
  · positivity

theorem blockCost_le_dom (z : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) :
    blockCost z ≤ 4 * ‖z.1‖ ^ 3 + 4 * ‖z.2‖ ^ 3 + 1 := by
  unfold blockCost; split_ifs with h
  · have hx' : blockPtX h.1.choose = z.1 := h.1.choose_spec
    have hy' : blockPtY h.2.choose = z.2 := h.2.choose_spec
    have hnx : blockM h.1.choose.1 ≤ 4 * ‖z.1‖ ^ 3 := by
      have hge := norm_blockPtX_ge h.1.choose.1 h.1.choose.2
      rw [hx'] at hge
      have hpow : ((h.1.choose.1 : ℝ) + 1) ^ 3 ≤ ‖z.1‖ ^ 3 :=
        pow_le_pow_left₀ (by positivity) hge 3
      rw [blockM_eq, blockD]
      linarith
    have hny : blockM h.2.choose ≤ 4 * ‖z.2‖ ^ 3 := by
      have hne := norm_blockPtY_eq h.2.choose
      rw [hy'] at hne
      rw [blockM_eq, blockD, hne]
    exact (blockCostVal_le _ _ _).trans (by linarith)
  · exact le_rfl

theorem lowerSemicontinuous_blockCost : LowerSemicontinuous blockCost := by
  rw [lowerSemicontinuous_iff]
  intro z₀ b hb
  let fdom : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) → ℝ :=
    fun z ↦ 4 * ‖z.1‖ ^ 3 + 4 * ‖z.2‖ ^ 3 + 1
  have hf_cont : Continuous fdom := by fun_prop
  let S : Set (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) :=
    (Set.range blockPtX) ×ˢ (Set.range blockPtY)
  have huniq_ball : ∀ w₁ ∈ S ∩ Metric.ball z₀ (1 / 3),
      ∀ w₂ ∈ S ∩ Metric.ball z₀ (1 / 3), w₁ = w₂ := by
    rintro w₁ ⟨⟨⟨a₁, ha₁⟩, ⟨j₁, hj₁⟩⟩, hw₁⟩ w₂ ⟨⟨⟨a₂, ha₂⟩, ⟨j₂, hj₂⟩⟩, hw₂⟩
    have hdx : dist (blockPtX a₁) (blockPtX a₂) < 2 / 3 := by
      calc dist (blockPtX a₁) (blockPtX a₂) = dist w₁.1 w₂.1 := by rw [ha₁, ha₂]
        _ ≤ dist w₁.1 z₀.1 + dist z₀.1 w₂.1 := dist_triangle _ _ _
        _ ≤ dist w₁ z₀ + dist w₂ z₀ := add_le_add (le_max_left _ _)
              ((dist_comm z₀.1 w₂.1).le.trans (le_max_left _ _))
        _ < 1 / 3 + 1 / 3 := add_lt_add (Metric.mem_ball.mp hw₁) (Metric.mem_ball.mp hw₂)
        _ = 2 / 3 := by norm_num
    have hdy : dist (blockPtY j₁) (blockPtY j₂) < 2 / 3 := by
      calc dist (blockPtY j₁) (blockPtY j₂) = dist w₁.2 w₂.2 := by rw [hj₁, hj₂]
        _ ≤ dist w₁.2 z₀.2 + dist z₀.2 w₂.2 := dist_triangle _ _ _
        _ ≤ dist w₁ z₀ + dist w₂ z₀ := add_le_add (le_max_right _ _)
              ((dist_comm z₀.2 w₂.2).le.trans (le_max_right _ _))
        _ < 1 / 3 + 1 / 3 := add_lt_add (Metric.mem_ball.mp hw₁) (Metric.mem_ball.mp hw₂)
        _ = 2 / 3 := by norm_num
    have ha : a₁ = a₂ := by by_contra hne; linarith [blockPtX_separated hne]
    have hj : j₁ = j₂ := by by_contra hne; linarith [blockPtY_separated hne]
    exact Prod.ext (ha₁.symm.trans (ha ▸ ha₂)) (hj₁.symm.trans (hj ▸ hj₂))
  have hnbhd_off : ∃ r > 0, ∀ z ∈ Metric.ball z₀ r, z ≠ z₀ → z ∉ S := by
    by_cases hex : ∃ w ∈ S ∩ Metric.ball z₀ (1 / 3), w ≠ z₀
    · obtain ⟨w, hw, hw_ne⟩ := hex
      refine ⟨min (1 / 3) (dist w z₀), lt_min (by norm_num) (dist_pos.mpr hw_ne),
        fun z hz hz_ne hzS ↦ ?_⟩
      have hzw : z = w :=
        huniq_ball z ⟨hzS, Metric.ball_subset_ball (min_le_left _ _) hz⟩ w hw
      have hlt : dist z z₀ < dist w z₀ := (Metric.mem_ball.mp hz).trans_le (min_le_right _ _)
      rw [hzw] at hlt
      exact lt_irrefl _ hlt
    · push Not at hex
      refine ⟨1 / 3, by norm_num, fun z hz hz_ne hzS ↦ ?_⟩
      exact hz_ne (hex z ⟨hzS, hz⟩)
  obtain ⟨r, hr, h_off⟩ := hnbhd_off
  have hbf : b < fdom z₀ := lt_of_lt_of_le hb (blockCost_le_dom z₀)
  obtain ⟨δ, hδ, hδ_lt⟩ :=
    Metric.continuousAt_iff.mp hf_cont.continuousAt (fdom z₀ - b) (sub_pos.mpr hbf)
  refine Metric.eventually_nhds_iff.mpr ⟨min r δ, lt_min hr hδ, fun z hz ↦ ?_⟩
  by_cases hz0 : z = z₀
  · simpa only [hz0] using hb
  · have hz_not : ¬ ((∃ a : ℕ × Fin 3, blockPtX a = z.1) ∧ (∃ j : ℕ, blockPtY j = z.2)) :=
      fun h ↦ h_off z (Metric.ball_subset_ball (min_le_left _ _) hz) hz0 h
    have heq : blockCost z = fdom z := by unfold blockCost; rw [dite_eq_right hz_not]
    have hclose := hδ_lt (Metric.mem_ball.mp (Metric.ball_subset_ball (min_le_right _ _) hz))
    rw [Real.dist_eq, abs_lt] at hclose
    linarith

/-! ### 3. Block measures `blockMu`, `blockNu` and Assumption 3.1 -/

/-- Source marginal `\mu = \sum_{k,i} p_{k,i} \delta_{x_{k,i}}`. -/
def blockMu (βstar : ℕ → ℝ) : Measure (EuclideanSpace ℝ (Fin 1)) :=
  Measure.sum fun a : ℕ × Fin 3 ↦ ENNReal.ofReal (blockP βstar a.1 a.2) • Measure.dirac (blockPtX a)

/-- Target marginal `\nu = \sum_j q_j \delta_{y_j}`. -/
def blockNu : Measure (EuclideanSpace ℝ (Fin 1)) :=
  Measure.sum fun j : ℕ ↦ ENNReal.ofReal (blockQ j) • Measure.dirac (blockPtY j)

theorem blockMu_isProbabilityMeasure {βstar : ℕ → ℝ} (hβ : BlockParam βstar) :
    IsProbabilityMeasure (blockMu βstar) := by
  refine ⟨?_⟩
  rw [blockMu, Measure.sum_apply _ MeasurableSet.univ]
  simp only [smul_apply, smul_eq_mul, measure_univ, mul_one]
  rw [← ENNReal.ofReal_tsum_of_nonneg (f := fun a : ℕ × Fin 3 ↦ blockP βstar a.1 a.2)
      (fun a ↦ (blockP_pos hβ a.1 a.2).le) (summable_blockP hβ),
    tsum_blockP hβ, ENNReal.ofReal_one]

theorem blockNu_isProbabilityMeasure : IsProbabilityMeasure blockNu := by
  refine ⟨?_⟩
  rw [blockNu, Measure.sum_apply _ MeasurableSet.univ]
  simp only [smul_apply, smul_eq_mul, measure_univ, mul_one]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun j ↦ (blockQ_pos j).le) summable_blockQ,
    tsum_blockQ, ENNReal.ofReal_one]

theorem blockMu_singleton (βstar : ℕ → ℝ) (a : ℕ × Fin 3) :
    blockMu βstar {blockPtX a} = ENNReal.ofReal (blockP βstar a.1 a.2) := by
  rw [blockMu, Measure.sum_apply _ (measurableSet_singleton _)]
  rw [tsum_eq_single a]
  · simp
  · intro b hb
    have hne : blockPtX a ≠ blockPtX b := fun h ↦ hb (blockPtX_injective h).symm
    simp [Measure.dirac_apply' _ (measurableSet_singleton _), hne]

theorem blockNu_singleton (j : ℕ) : blockNu {blockPtY j} = ENNReal.ofReal (blockQ j) := by
  rw [blockNu, Measure.sum_apply _ (measurableSet_singleton _)]
  rw [tsum_eq_single j]
  · simp
  · intro m hm
    have hne : blockPtY j ≠ blockPtY m := fun h ↦ hm (blockPtY_injective h).symm
    simp [Measure.dirac_apply' _ (measurableSet_singleton _), hne]

theorem blockMu_compl_range (βstar : ℕ → ℝ) :
    blockMu βstar (Set.range blockPtX)ᶜ = 0 := by
  rw [blockMu, Measure.sum_apply_eq_zero]
  intro a
  simp [Measure.dirac_apply' _ (Set.Countable.measurableSet (Set.countable_range _)).compl]

theorem blockNu_compl_range : blockNu (Set.range blockPtY)ᶜ = 0 := by
  rw [blockNu, Measure.sum_apply_eq_zero]
  intro j
  simp [Measure.dirac_apply' _ (Set.Countable.measurableSet (Set.countable_range _)).compl]

theorem blockParam_summable_secondMoment_mu {βstar : ℕ → ℝ} (hβ : BlockParam βstar) :
    Summable fun a : ℕ × Fin 3 ↦ blockP βstar a.1 a.2 * ‖blockPtX a‖ ^ 2 := by
  refine (summable_prod_of_nonneg fun a ↦
    mul_nonneg (blockP_pos hβ a.1 a.2).le (sq_nonneg _)).2 ⟨fun _ ↦ Summable.of_finite, ?_⟩
  simp only [tsum_fintype, Fin.sum_univ_three]
  refine Summable.of_nonneg_of_le
    (fun k ↦ add_nonneg (add_nonneg
      (mul_nonneg (blockP_pos hβ k 0).le (sq_nonneg _))
      (mul_nonneg (blockP_pos hβ k 1).le (sq_nonneg _)))
      (mul_nonneg (blockP_pos hβ k 2).le (sq_nonneg _)))
    (fun k ↦ ?_) (((summable_blockQ_mul_pow 2).mul_left 18).add (summable_blockB_moment hβ))
  have h0 : blockP βstar k 0 * ‖blockPtX (k, 0)‖ ^ 2 ≤ blockQ k * (9 * ((k : ℝ) + 1) ^ 2) :=
    mul_le_mul (blockP_le_blockQ hβ k 0) (norm_blockPtX_sq_le k 0 (Or.inl rfl))
      (sq_nonneg _) (blockQ_pos k).le
  have h1 : blockP βstar k 1 * ‖blockPtX (k, 1)‖ ^ 2 = blockB_moment βstar k := by
    rw [blockP, blockPtX, norm_toE1, blockXVal, sq_abs]
    exact blockB_mul_H_sq βstar k
  have h2 : blockP βstar k 2 * ‖blockPtX (k, 2)‖ ^ 2 ≤ blockQ k * (9 * ((k : ℝ) + 1) ^ 2) :=
    mul_le_mul (blockP_le_blockQ hβ k 2) (norm_blockPtX_sq_le k 2 (Or.inr rfl))
      (sq_nonneg _) (blockQ_pos k).le
  linarith

private lemma blockParam_summable_cost_dom {βstar : ℕ → ℝ} (hβ : BlockParam βstar) :
    Summable fun p : (ℕ × Fin 3) × ℕ ↦
      blockP βstar p.1.1 p.1.2 * blockQ p.2 * (blockM p.1.1 + blockM p.2 + 1) := by
  have hM : Summable fun k : ℕ ↦ blockQ k * blockM k := by
    have heq : (fun k : ℕ ↦ blockQ k * blockM k) = fun k ↦ 4 * (blockQ k * ((k : ℝ) + 1) ^ 3) :=
      funext fun k ↦ by rw [blockM_eq, blockD]; ring
    rw [heq]; exact (summable_blockQ_mul_pow 3).mul_left 4
  have hQM_add : Summable fun k : ℕ ↦ blockQ k * (blockM k + 1) := by
    simpa only [mul_add, mul_one] using hM.add summable_blockQ
  have hQa : Summable fun a : ℕ × Fin 3 ↦ blockQ a.1 := by
    simpa only [mul_one] using summable_blockQ.mul_of_nonneg
      (Summable.of_finite (f := fun _ : Fin 3 ↦ (1 : ℝ)))
      (fun k ↦ (blockQ_pos k).le) (fun _ ↦ zero_le_one)
  have hQMa : Summable fun a : ℕ × Fin 3 ↦ blockQ a.1 * (blockM a.1 + 1) := by
    simpa only [mul_one] using hQM_add.mul_of_nonneg
      (Summable.of_finite (f := fun _ : Fin 3 ↦ (1 : ℝ)))
      (fun k ↦ mul_nonneg (blockQ_pos k).le (by linarith [blockM_ge_four k])) (fun _ ↦ zero_le_one)
  have h1 := hQMa.mul_of_nonneg summable_blockQ
    (fun a ↦ mul_nonneg (blockQ_pos a.1).le (by linarith [blockM_ge_four a.1]))
    (fun j ↦ (blockQ_pos j).le)
  have h2 := hQa.mul_of_nonneg hM (fun a ↦ (blockQ_pos a.1).le)
    (fun j ↦ mul_nonneg (blockQ_pos j).le (by linarith [blockM_ge_four j]))
  refine Summable.of_nonneg_of_le (fun p ↦ mul_nonneg
    (mul_nonneg (blockP_pos hβ p.1.1 p.1.2).le (blockQ_pos p.2).le)
    (by linarith [blockM_ge_four p.1.1, blockM_ge_four p.2])) (fun p ↦ ?_) (h1.add h2)
  have hmul : blockP βstar p.1.1 p.1.2 * blockQ p.2 * (blockM p.1.1 + blockM p.2 + 1) ≤
      blockQ p.1.1 * blockQ p.2 * (blockM p.1.1 + blockM p.2 + 1) :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (blockP_le_blockQ hβ p.1.1 p.1.2) (blockQ_pos p.2).le)
      (by linarith [blockM_ge_four p.1.1, blockM_ge_four p.2])
  linarith

private lemma blockParam_integrable_cost {βstar : ℕ → ℝ} (hβ : BlockParam βstar) :
    Integrable blockCost ((blockMu βstar).prod blockNu) := by
  have hμ_prob := blockMu_isProbabilityMeasure hβ
  have hν_prob := blockNu_isProbabilityMeasure
  refine (lintegral_ofReal_ne_top_iff_integrable
    lowerSemicontinuous_blockCost.measurable.aestronglyMeasurable
    (ae_of_all _ blockCost_nonneg)).mp ?_
  rw [lintegral_prod _ lowerSemicontinuous_blockCost.measurable.ennreal_ofReal.aemeasurable]
  have hinner : (fun x ↦ ∫⁻ y, ENNReal.ofReal (blockCost (x, y)) ∂blockNu) =
      fun x ↦ ∑' j : ℕ, ENNReal.ofReal (blockQ j) * ENNReal.ofReal (blockCost (x, blockPtY j)) :=
    funext fun x ↦ by
      rw [blockNu, lintegral_sum_measure]
      simp_rw [lintegral_smul_measure, lintegral_dirac, smul_eq_mul]
  rw [hinner, blockMu, lintegral_sum_measure]
  simp_rw [lintegral_smul_measure, lintegral_dirac, smul_eq_mul]
  have hle : (∑' a : ℕ × Fin 3, ENNReal.ofReal (blockP βstar a.1 a.2) *
        ∑' j : ℕ, ENNReal.ofReal (blockQ j) *
          ENNReal.ofReal (blockCost (blockPtX a, blockPtY j))) ≤
      ∑' p : (ℕ × Fin 3) × ℕ,
        ENNReal.ofReal (blockP βstar p.1.1 p.1.2 * blockQ p.2 *
          (blockM p.1.1 + blockM p.2 + 1)) := by
    rw [tsum_prod' (f := fun p : (ℕ × Fin 3) × ℕ ↦
      ENNReal.ofReal (blockP βstar p.1.1 p.1.2 * blockQ p.2 * (blockM p.1.1 + blockM p.2 + 1)))]
    refine tsum_le_tsum fun a ↦ ?_
    rw [← ENNReal.tsum_mul_left]
    refine tsum_le_tsum fun j ↦ ?_
    rw [← ENNReal.ofReal_mul (blockQ_pos j).le,
      ← ENNReal.ofReal_mul (blockP_pos hβ a.1 a.2).le, blockCost_apply_grid]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (blockCostVal_le a.1 a.2 j) (blockQ_pos j).le)
      (blockP_pos hβ a.1 a.2).le
  exact (hle.trans_lt (blockParam_summable_cost_dom hβ).tsum_ofReal_lt_top).ne

theorem blockParam_admissible {βstar : ℕ → ℝ} (hβ : BlockParam βstar) :
    AssumpAdmissible blockCost (blockMu βstar) blockNu := by
  have hμ_prob := blockMu_isProbabilityMeasure hβ
  have hν_prob := blockNu_isProbabilityMeasure
  have hμ_mom : TauCeti.HasFiniteMoment 2 (blockMu βstar) := by
    rw [TauCeti.hasFiniteMoment_iff_lintegral_edist_rpow_ne_top two_ne_zero
      ENNReal.ofNat_ne_top 0]
    simp only [ENNReal.toReal_ofNat, edist_zero_left]
    rw [blockMu, lintegral_sum_measure]
    have heq : ∀ a : ℕ × Fin 3,
        ∫⁻ x, (‖x‖₊ : ℝ≥0∞) ^ (2 : ℝ) ∂
          (ENNReal.ofReal (blockP βstar a.1 a.2) • Measure.dirac (blockPtX a)) =
        ENNReal.ofReal (blockP βstar a.1 a.2 * ‖blockPtX a‖ ^ 2) := fun a ↦ by
      rw [lintegral_smul_measure, lintegral_dirac, smul_eq_mul, ENNReal.rpow_two,
        ← ENNReal.ofReal_coe_nnreal, coe_nnNorm, ← ENNReal.ofReal_pow (norm_nonneg _),
        ← ENNReal.ofReal_mul (blockP_pos hβ a.1 a.2).le]
    simp_rw [heq]
    exact (blockParam_summable_secondMoment_mu hβ).tsum_ofReal_ne_top
  have hν_mom : TauCeti.HasFiniteMoment 2 blockNu := by
    rw [TauCeti.hasFiniteMoment_iff_lintegral_edist_rpow_ne_top two_ne_zero
      ENNReal.ofNat_ne_top 0]
    simp only [ENNReal.toReal_ofNat, edist_zero_left]
    rw [blockNu, lintegral_sum_measure]
    have heq : ∀ j : ℕ,
        ∫⁻ y, (‖y‖₊ : ℝ≥0∞) ^ (2 : ℝ) ∂(ENNReal.ofReal (blockQ j) • Measure.dirac (blockPtY j)) =
        ENNReal.ofReal (blockQ j * ((j : ℝ) + 1) ^ 2) := fun j ↦ by
      rw [lintegral_smul_measure, lintegral_dirac, smul_eq_mul, ENNReal.rpow_two,
        ← ENNReal.ofReal_coe_nnreal, coe_nnNorm, norm_blockPtY_eq,
        ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (blockQ_pos j).le]
    simp_rw [heq]
    exact (summable_blockQ_mul_pow 2).tsum_ofReal_ne_top
  exact ⟨blockCost_nonneg, lowerSemicontinuous_blockCost, hμ_prob, hν_prob, hμ_mom, hν_mom,
    blockParam_integrable_cost hβ⟩

end Papers.arxiv_2504_16890

end
