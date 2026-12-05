module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chuan He, Zhaosong Lu, Defeng Sun, Zhanwang
   Deng, "Complexity of normalized stochastic first-order methods with momentum under
   heavy-tailed noise", arXiv:2506.11214 (v2), https://arxiv.org/abs/2506.11214, DOI:
   https://doi.org/10.1287/moor.2025.1081. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Data.Matrix.Mul
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import Papers.arxiv_2506_11214.Defs

import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.EulerSineProd
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.NumberTheory.ZetaValues
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.MetricSpace.Cauchy
import Mathlib.Topology.UniformSpace.UniformApproximation
import Mathlib.Topology.UniformSpace.UniformConvergence

/-!
# Extrapolation Weights, Punctured Euler Product, and Vandermonde System

Formalization of the algebraic and analytic machinery governing the multi-extrapolated momentum
weights `(γ_{k,t}, θ_{k,t})` in `arXiv:2506.11214v2` (`arXiv:2506.11214`, *Complexity of normalized
stochastic first-order methods with momentum under heavy-tailed noise*, Mathematics of Operations
Research, DOI `10.1287/moor.2025.1081`), proved under standard Lean axioms.

## Main declarations

- **Weierstrass product inequalities**:
  `Papers.arxiv_2506_11214.one_sub_sum_le_prod_one_sub`,
  `Papers.arxiv_2506_11214.prod_one_sub_le_inv_one_add_sum`,
  `Papers.arxiv_2506_11214.weierstrass_prod_Icc`.
- **Punctured Euler infinite product**:
  `Papers.arxiv_2506_11214.tendsto_prod_Icc_erase_one_sub_sq_div_sq`,
  `Papers.arxiv_2506_11214.hasProd_one_sub_sq_div_sq_ne`,
  `Papers.arxiv_2506_11214.tprod_one_sub_sq_div_sq_ne`,
  `Papers.arxiv_2506_11214.half_le_prod_Icc_erase_abs_sq_div_sq_sub_one`.
- **Vandermonde matrix formulation**:
  `Papers.arxiv_2506_11214.vandermondeExtrapMatrix`,
  `Papers.arxiv_2506_11214.vandermondeExtrapCond_iff_mulVec`.
- **Lagrange–Vandermonde weight properties**:
  `Papers.arxiv_2506_11214.memExtrapGamma_mem_Ioo`,
  `Papers.arxiv_2506_11214.vandermondeExtrapCond_memExtrap`,
  `Papers.arxiv_2506_11214.sum_memExtrapTheta_eq`,
  `Papers.arxiv_2506_11214.sum_memExtrapTheta_gt`,
  `Papers.arxiv_2506_11214.sum_memExtrapTheta_lt`,
  `Papers.arxiv_2506_11214.sumThetaInUnit_memExtrap`,
  `Papers.arxiv_2506_11214.abs_memExtrapTheta_le`,
  `Papers.arxiv_2506_11214.memExtrapTheta_properties`,
  `Papers.arxiv_2506_11214.memKnownGammaBase_bounds`,
  `Papers.arxiv_2506_11214.memUnknownGammaBase_bounds`.

## References

Read against `main.tex` (`arXiv:2506.11214v2`):
- Section 3.2, Remark 3(i) (`\label{pth-lss}`, lines 419–440):
  `vandermondeExtrapMatrix`, `vandermondeExtrapCond_iff_mulVec`.
- Section 5.2, Weierstrass product inequalities (`\label{W-ineq}`, lines 1027–1029):
  `one_sub_sum_le_prod_one_sub`, `prod_one_sub_le_inv_one_add_sum`, `weierstrass_prod_Icc`.
- Section 5.2, Lemma 8 (`\label{lem:inf-prod-tool}`, lines 1033–1068):
  `tendsto_prod_Icc_erase_one_sub_sq_div_sq`, `hasProd_one_sub_sq_div_sq_ne`,
  `tprod_one_sub_sq_div_sq_ne`, `half_le_prod_Icc_erase_abs_sq_div_sq_sub_one`.
- Section 5.2, Lemma 9 (`\label{lem:ppt-thetakt}`,
  lines 1072–1167):
  `vandermondeExtrapCond_memExtrap`, `sum_memExtrapTheta_eq`, `sum_memExtrapTheta_gt`,
  `sum_memExtrapTheta_lt`, `sumThetaInUnit_memExtrap`, `abs_memExtrapTheta_le`,
  `memExtrapTheta_properties`.
-/

public section

noncomputable section

namespace Papers.arxiv_2506_11214

open Filter Finset Set
open scoped Topology

/-! ### Weierstrass Product Inequalities -/

/-- Lower Weierstrass product inequality: for `a_t ∈ [0, 1]` on a finite index
set `s`, `1 - ∑_{t ∈ s} a_t ≤ ∏_{t ∈ s} (1 - a_t)`. -/
theorem one_sub_sum_le_prod_one_sub {ι : Type*} (s : Finset ι) (a : ι → ℝ)
    (ha : ∀ t ∈ s, 0 ≤ a t ∧ a t ≤ 1) :
    1 - ∑ t ∈ s, a t ≤ ∏ t ∈ s, (1 - a t) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert x s hx ih =>
    rw [Finset.sum_insert hx, Finset.prod_insert hx]
    have hax := ha x (Finset.mem_insert_self x s)
    have has : ∀ t ∈ s, 0 ≤ a t ∧ a t ≤ 1 := fun t ht ↦ ha t (Finset.mem_insert_of_mem ht)
    have hsum_nonneg : 0 ≤ ∑ t ∈ s, a t := Finset.sum_nonneg fun t ht ↦ (has t ht).1
    have hmul := mul_le_mul_of_nonneg_left (ih has) (by linarith : 0 ≤ 1 - a x)
    nlinarith

/-- Upper Weierstrass product inequality: for `a_t ∈ [0, 1]` on a finite index
set `s`, `∏_{t ∈ s} (1 - a_t) ≤ 1 / (1 + ∑_{t ∈ s} a_t)`. -/
theorem prod_one_sub_le_inv_one_add_sum {ι : Type*} (s : Finset ι) (a : ι → ℝ)
    (ha : ∀ t ∈ s, 0 ≤ a t ∧ a t ≤ 1) :
    ∏ t ∈ s, (1 - a t) ≤ 1 / (1 + ∑ t ∈ s, a t) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert x s hx ih =>
    rw [Finset.sum_insert hx, Finset.prod_insert hx]
    have hax := ha x (Finset.mem_insert_self x s)
    have has : ∀ t ∈ s, 0 ≤ a t ∧ a t ≤ 1 := fun t ht ↦ ha t (Finset.mem_insert_of_mem ht)
    have hsum_nonneg : 0 ≤ ∑ t ∈ s, a t := Finset.sum_nonneg fun t ht ↦ (has t ht).1
    have hden1 : 0 < 1 + ∑ t ∈ s, a t := by linarith
    have hden2 : 0 < 1 + (a x + ∑ t ∈ s, a t) := by linarith
    calc
      (1 - a x) * ∏ t ∈ s, (1 - a t) ≤ (1 - a x) * (1 / (1 + ∑ t ∈ s, a t)) :=
        mul_le_mul_of_nonneg_left (ih has) (by linarith)
      _ = (1 - a x) / (1 + ∑ t ∈ s, a t) := mul_one_div _ _
      _ ≤ 1 / (1 + (a x + ∑ t ∈ s, a t)) := by
        rw [div_le_div_iff₀ hden1 hden2]
        nlinarith [sq_nonneg (a x), mul_nonneg hax.1 hsum_nonneg]

/-- Combined Weierstrass product inequalities on `{1, …, m}`: for
`{a_t}_{t=1}^m ⊂ (0, 1)`,
`1 - ∑_{t=1}^m a_t ≤ ∏_{t=1}^m (1 - a_t) ≤ 1 / (1 + ∑_{t=1}^m a_t)`. -/
theorem weierstrass_prod_Icc (m : ℕ) (a : ℕ → ℝ)
    (ha : ∀ t ∈ Finset.Icc 1 m, 0 < a t ∧ a t < 1) :
    1 - ∑ t ∈ Finset.Icc 1 m, a t ≤ ∏ t ∈ Finset.Icc 1 m, (1 - a t) ∧
      ∏ t ∈ Finset.Icc 1 m, (1 - a t) ≤ 1 / (1 + ∑ t ∈ Finset.Icc 1 m, a t) := by
  have ha' : ∀ t ∈ Finset.Icc 1 m, 0 ≤ a t ∧ a t ≤ 1 :=
    fun t ht ↦ ⟨(ha t ht).1.le, (ha t ht).2.le⟩
  exact ⟨one_sub_sum_le_prod_one_sub _ _ ha', prod_one_sub_le_inv_one_add_sum _ _ ha'⟩

/-! ### Punctured Euler Infinite Product -/

private def puncturedEulerPartial (t r : ℕ) (a : ℝ) : ℝ :=
  ∏ s ∈ (Finset.Icc 1 r).erase t, (1 - a ^ 2 / (s : ℝ) ^ 2)

private theorem continuous_puncturedEulerPartial (t r : ℕ) :
    Continuous (puncturedEulerPartial t r) := by
  classical
  unfold puncturedEulerPartial
  refine Finset.induction_on ((Finset.Icc 1 r).erase t) continuous_const fun s S hs ih ↦ ?_
  simp_rw [Finset.prod_insert hs]
  exact (continuous_const.sub ((continuous_pow 2).div_const _)).mul ih

private theorem erase_Icc_split {t r₁ r₂ : ℕ} (ht : t ≤ r₁) (hr : r₁ ≤ r₂) :
    (Finset.Icc 1 r₂).erase t = (Finset.Icc 1 r₁).erase t ∪ Finset.Icc (r₁ + 1) r₂ ∧
      Disjoint ((Finset.Icc 1 r₁).erase t) (Finset.Icc (r₁ + 1) r₂) := by
  refine ⟨?_, Finset.disjoint_left.mpr fun s hs₁ hs₂ ↦ ?_⟩
  · ext s; simp only [Finset.mem_erase, Finset.mem_Icc, Finset.mem_union]; omega
  · simp only [Finset.mem_erase, Finset.mem_Icc] at hs₁ hs₂; omega

private theorem sum_inv_sq_Icc_le {r₁ r₂ : ℕ} (hr₁ : 1 ≤ r₁) (hr : r₁ ≤ r₂) :
    ∑ s ∈ Finset.Icc (r₁ + 1) r₂, (1 : ℝ) / (s : ℝ) ^ 2 ≤ 1 / (r₁ : ℝ) := by
  have htele :
      ∑ k ∈ Finset.Ico r₁ r₂, (1 / (k : ℝ) - 1 / ((k + 1 : ℕ) : ℝ)) =
        1 / (r₁ : ℝ) - 1 / (r₂ : ℝ) := by
    induction r₂, hr using Nat.le_induction with
    | base => simp
    | succ m hm ih =>
      have hnot : m ∉ Finset.Ico r₁ m := by simp
      rw [Nat.Ico_succ_right_eq_insert_Ico hm, Finset.sum_insert hnot, ih]
      ring
  have hreindex :
      ∑ s ∈ Finset.Icc (r₁ + 1) r₂, (1 : ℝ) / (s : ℝ) ^ 2 =
        ∑ k ∈ Finset.Ico r₁ r₂, (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ^ 2 := by
    refine Finset.sum_nbij' (· - 1) (· + 1) ?_ ?_ ?_ (fun _ _ ↦ by omega) ?_
    · intro s hs; simp only [Finset.mem_Icc] at hs; simp only [Finset.mem_Ico]; omega
    · intro k hk; simp only [Finset.mem_Ico] at hk; simp only [Finset.mem_Icc]; omega
    · intro s hs; simp only [Finset.mem_Icc] at hs; omega
    · intro s hs; simp only [Finset.mem_Icc] at hs; rw [show s - 1 + 1 = s by omega]
  rw [hreindex]
  have hle :
      ∑ k ∈ Finset.Ico r₁ r₂, (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ^ 2 ≤
        ∑ k ∈ Finset.Ico r₁ r₂, (1 / (k : ℝ) - 1 / ((k + 1 : ℕ) : ℝ)) := by
    refine Finset.sum_le_sum fun k hk ↦ ?_
    have hk_ge : 1 ≤ k := hr₁.trans (Finset.mem_Ico.mp hk).1
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk_ge
    have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    have hdiff :
        1 / (k : ℝ) - 1 / ((k + 1 : ℕ) : ℝ) = 1 / ((k : ℝ) * ((k + 1 : ℕ) : ℝ)) := by
      push_cast; field_simp [hk_pos.ne', (by positivity : (k : ℝ) + 1 ≠ 0)]; ring
    rw [hdiff]
    refine one_div_le_one_div_of_le (mul_pos hk_pos hk1_pos) ?_
    push_cast; nlinarith
  have hr₂_nonneg : 0 ≤ 1 / (r₂ : ℝ) := by positivity
  linarith

private theorem abs_puncturedEulerPartial_le {t r : ℕ} {a : ℝ} (ht : 1 ≤ t) (hr : 2 * t ≤ r)
    (ha : a ∈ Set.Icc (0 : ℝ) (2 * (t : ℝ))) :
    |puncturedEulerPartial t r a| ≤ (1 + 4 * (t : ℝ) ^ 2) ^ (2 * t) := by
  have hsplit := erase_Icc_split (t := t) (r₁ := 2 * t) (r₂ := r) (by omega) hr
  unfold puncturedEulerPartial
  rw [hsplit.1, Finset.prod_union hsplit.2, abs_mul]
  have htail : |∏ s ∈ Finset.Icc (2 * t + 1) r, (1 - a ^ 2 / (s : ℝ) ^ 2)| ≤ 1 := by
    rw [Finset.abs_prod]
    refine Finset.prod_le_one₀ (fun _ _ ↦ abs_nonneg _) fun s hs ↦ ?_
    have hs_ge : 2 * t + 1 ≤ s := (Finset.mem_Icc.mp hs).1
    have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr (by omega)
    have hs_gt : 2 * (t : ℝ) < (s : ℝ) := by exact_mod_cast (by omega : 2 * t < s)
    have hsq_le : a ^ 2 ≤ (s : ℝ) ^ 2 := sq_le_sq' (by linarith [ha.1]) (ha.2.trans hs_gt.le)
    have hdiv_nonneg : 0 ≤ a ^ 2 / (s : ℝ) ^ 2 := by positivity
    have hdiv_le : a ^ 2 / (s : ℝ) ^ 2 ≤ 1 := (div_le_one (sq_pos_of_pos hs_pos)).mpr hsq_le
    rw [abs_of_nonneg (by linarith)]; linarith
  have hhead :
      |∏ s ∈ (Finset.Icc 1 (2 * t)).erase t, (1 - a ^ 2 / (s : ℝ) ^ 2)| ≤
        (1 + 4 * (t : ℝ) ^ 2) ^ (2 * t) := by
    rw [Finset.abs_prod]
    have hterm : ∀ s ∈ (Finset.Icc 1 (2 * t)).erase t,
        |1 - a ^ 2 / (s : ℝ) ^ 2| ≤ 1 + 4 * (t : ℝ) ^ 2 := by
      intro s hs
      have hs_one : 1 ≤ s := (Finset.mem_Icc.mp (Finset.mem_erase.mp hs).2).1
      have hs_sq : (1 : ℝ) ≤ (s : ℝ) ^ 2 := by
        have hs_cast : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs_one
        nlinarith
      have hdiv_le : a ^ 2 / (s : ℝ) ^ 2 ≤ 4 * (t : ℝ) ^ 2 :=
        (div_le_div_of_nonneg_left (sq_nonneg a) zero_lt_one hs_sq).trans
          (by nlinarith [ha.1, ha.2])
      have hdiv_nonneg : 0 ≤ a ^ 2 / (s : ℝ) ^ 2 := by positivity
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    have hcard : ((Finset.Icc 1 (2 * t)).erase t).card ≤ 2 * t :=
      Finset.card_erase_le.trans (by simp [Nat.card_Icc])
    calc
      ∏ s ∈ (Finset.Icc 1 (2 * t)).erase t, |1 - a ^ 2 / (s : ℝ) ^ 2|
          ≤ ∏ _s ∈ (Finset.Icc 1 (2 * t)).erase t, (1 + 4 * (t : ℝ) ^ 2) :=
        Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) hterm
      _ = (1 + 4 * (t : ℝ) ^ 2) ^ ((Finset.Icc 1 (2 * t)).erase t).card := Finset.prod_const _
      _ ≤ (1 + 4 * (t : ℝ) ^ 2) ^ (2 * t) := pow_le_pow_right₀ (by nlinarith) hcard
  exact (mul_le_mul hhead htail (abs_nonneg _) (by positivity)).trans_eq (mul_one _)

private theorem dist_puncturedEulerPartial_le {t r₁ r₂ : ℕ} {a : ℝ} (ht : 1 ≤ t)
    (hr₁ : 2 * t ≤ r₁) (hr : r₁ ≤ r₂) (ha : a ∈ Set.Icc (0 : ℝ) (2 * (t : ℝ))) :
    dist (puncturedEulerPartial t r₁ a) (puncturedEulerPartial t r₂ a) ≤
      (4 * (t : ℝ) ^ 2 * (1 + 4 * (t : ℝ) ^ 2) ^ (2 * t)) / (r₁ : ℝ) := by
  have hsplit := erase_Icc_split (t := t) (r₁ := r₁) (r₂ := r₂) (by omega) hr
  have hprod :
      puncturedEulerPartial t r₂ a =
        puncturedEulerPartial t r₁ a *
          ∏ s ∈ Finset.Icc (r₁ + 1) r₂, (1 - a ^ 2 / (s : ℝ) ^ 2) := by
    unfold puncturedEulerPartial; rw [hsplit.1, Finset.prod_union hsplit.2]
  rw [Real.dist_eq, hprod,
    show puncturedEulerPartial t r₁ a -
        puncturedEulerPartial t r₁ a * ∏ s ∈ Finset.Icc (r₁ + 1) r₂, (1 - a ^ 2 / (s : ℝ) ^ 2) =
      (1 - ∏ s ∈ Finset.Icc (r₁ + 1) r₂, (1 - a ^ 2 / (s : ℝ) ^ 2)) *
        puncturedEulerPartial t r₁ a by ring,
    abs_mul]
  have hterm_bounds : ∀ s ∈ Finset.Icc (r₁ + 1) r₂,
      0 ≤ a ^ 2 / (s : ℝ) ^ 2 ∧ a ^ 2 / (s : ℝ) ^ 2 ≤ 1 := by
    intro s hs
    have hs_ge : r₁ + 1 ≤ s := (Finset.mem_Icc.mp hs).1
    have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr (by omega)
    have hs_gt : 2 * (t : ℝ) < (s : ℝ) := by exact_mod_cast (by omega : 2 * t < s)
    have hsq_le : a ^ 2 ≤ (s : ℝ) ^ 2 := sq_le_sq' (by linarith [ha.1]) (ha.2.trans hs_gt.le)
    exact ⟨by positivity, (div_le_one (sq_pos_of_pos hs_pos)).mpr hsq_le⟩
  have htail_le_one : ∏ s ∈ Finset.Icc (r₁ + 1) r₂, (1 - a ^ 2 / (s : ℝ) ^ 2) ≤ 1 :=
    Finset.prod_le_one₀ (fun s hs ↦ by linarith [(hterm_bounds s hs).2])
      (fun s hs ↦ by linarith [(hterm_bounds s hs).1])
  have htail_ge := one_sub_sum_le_prod_one_sub _ _ hterm_bounds
  have hsum_le :
      ∑ s ∈ Finset.Icc (r₁ + 1) r₂, a ^ 2 / (s : ℝ) ^ 2 ≤ 4 * (t : ℝ) ^ 2 / (r₁ : ℝ) := by
    have hpull :
        ∑ s ∈ Finset.Icc (r₁ + 1) r₂, a ^ 2 / (s : ℝ) ^ 2 =
          a ^ 2 * ∑ s ∈ Finset.Icc (r₁ + 1) r₂, (1 : ℝ) / (s : ℝ) ^ 2 := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hpull]
    have hinv := sum_inv_sq_Icc_le (r₁ := r₁) (r₂ := r₂) (by omega) hr
    have hr₁_pos : (0 : ℝ) < (r₁ : ℝ) := Nat.cast_pos.mpr (by omega)
    calc
      a ^ 2 * ∑ s ∈ Finset.Icc (r₁ + 1) r₂, (1 : ℝ) / (s : ℝ) ^ 2
          ≤ a ^ 2 * (1 / (r₁ : ℝ)) := mul_le_mul_of_nonneg_left hinv (sq_nonneg a)
      _ = a ^ 2 / (r₁ : ℝ) := mul_one_div _ _
      _ ≤ 4 * (t : ℝ) ^ 2 / (r₁ : ℝ) :=
        div_le_div_of_nonneg_right (by nlinarith [ha.1, ha.2]) hr₁_pos.le
  have habs_diff :
      |1 - ∏ s ∈ Finset.Icc (r₁ + 1) r₂, (1 - a ^ 2 / (s : ℝ) ^ 2)| ≤
        4 * (t : ℝ) ^ 2 / (r₁ : ℝ) := by
    rw [abs_of_nonneg (by linarith)]; linarith
  calc
    |1 - ∏ s ∈ Finset.Icc (r₁ + 1) r₂, (1 - a ^ 2 / (s : ℝ) ^ 2)| *
        |puncturedEulerPartial t r₁ a|
        ≤ (4 * (t : ℝ) ^ 2 / (r₁ : ℝ)) * (1 + 4 * (t : ℝ) ^ 2) ^ (2 * t) :=
      mul_le_mul habs_diff (abs_puncturedEulerPartial_le ht hr₁ ha)
        (abs_nonneg _) (by positivity)
    _ = (4 * (t : ℝ) ^ 2 * (1 + 4 * (t : ℝ) ^ 2) ^ (2 * t)) / (r₁ : ℝ) := by ring

private theorem uniformCauchySeqOn_puncturedEulerPartial {t : ℕ} (ht : 1 ≤ t) :
    UniformCauchySeqOn (puncturedEulerPartial t) atTop (Set.Icc (0 : ℝ) (2 * (t : ℝ))) := by
  rw [Metric.uniformCauchySeqOn_iff]
  intro ε hε
  let M : ℝ := 4 * (t : ℝ) ^ 2 * (1 + 4 * (t : ℝ) ^ 2) ^ (2 * t)
  have hM_pos : 0 < M := by
    have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht
    positivity
  obtain ⟨R₀, hR₀⟩ := exists_nat_gt (M / ε)
  let N : ℕ := max (2 * t) R₀
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by dsimp [N]; omega)
  have hM_div : M / (N : ℝ) < ε := by
    have hgt : M / ε < (N : ℝ) :=
      hR₀.trans_le (Nat.cast_le.mpr (le_max_right (2 * t) R₀))
    exact (div_lt_iff₀ hN_pos).mpr (((div_lt_iff₀ hε).mp hgt).trans_eq (mul_comm _ _))
  refine ⟨N, fun m hm n hn a ha ↦ ?_⟩
  rcases le_total m n with hmn | hnm
  · exact (dist_puncturedEulerPartial_le ht ((le_max_left _ _).trans hm) hmn ha).trans_lt
      ((div_le_div_of_nonneg_left hM_pos.le hN_pos (Nat.cast_le.mpr hm)).trans_lt hM_div)
  · rw [dist_comm]
    exact (dist_puncturedEulerPartial_le ht ((le_max_left _ _).trans hn) hnm ha).trans_lt
      ((div_le_div_of_nonneg_left hM_pos.le hN_pos (Nat.cast_le.mpr hn)).trans_lt hM_div)

private theorem tendsto_puncturedEulerPartial_of_ne {t : ℕ} (ht : 1 ≤ t) {a : ℝ}
    (ha_pos : 0 < a) (ha_ne : a ≠ (t : ℝ)) :
    Tendsto (fun r : ℕ ↦ puncturedEulerPartial t r a) atTop
      (𝓝 (Real.sin (Real.pi * a) / (Real.pi * a * (1 - a ^ 2 / (t : ℝ) ^ 2)))) := by
  have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht
  have hpi_a_ne : Real.pi * a ≠ 0 := mul_ne_zero Real.pi_ne_zero ha_pos.ne'
  have hsub_sq_ne : (t : ℝ) ^ 2 - a ^ 2 ≠ 0 := by
    intro hzero
    have hmul : ((t : ℝ) - a) * ((t : ℝ) + a) = 0 := by linarith
    rcases mul_eq_zero.mp hmul with h | h
    · exact ha_ne (by linarith)
    · linarith
  have hfac_ne : 1 - a ^ 2 / (t : ℝ) ^ 2 ≠ 0 := by
    rw [show 1 - a ^ 2 / (t : ℝ) ^ 2 = ((t : ℝ) ^ 2 - a ^ 2) / (t : ℝ) ^ 2 by
      field_simp [ht_pos.ne']]
    exact div_ne_zero hsub_sq_ne (sq_pos_of_pos ht_pos).ne'
  refine ((Real.tendsto_euler_sin_prod a).div_const
    (Real.pi * a * (1 - a ^ 2 / (t : ℝ) ^ 2))).congr' ?_
  filter_upwards [eventually_ge_atTop t] with r hr
  have hrange_eq :
      ∏ j ∈ Finset.range r, (1 - a ^ 2 / ((j : ℝ) + 1) ^ 2) =
        ∏ s ∈ Finset.Icc 1 r, (1 - a ^ 2 / (s : ℝ) ^ 2) := by
    refine Finset.prod_nbij' (· + 1) (· - 1) ?_ ?_ (fun _ _ ↦ by omega) ?_ ?_
    · intro j hj; simp only [Finset.mem_range] at hj; simp only [Finset.mem_Icc]; omega
    · intro s hs; simp only [Finset.mem_Icc] at hs; simp only [Finset.mem_range]; omega
    · intro s hs; simp only [Finset.mem_Icc] at hs; omega
    · intro _ _; push_cast; rfl
  have ht_mem : t ∈ Finset.Icc 1 r := Finset.mem_Icc.mpr ⟨ht, hr⟩
  rw [hrange_eq, ← Finset.mul_prod_erase (Finset.Icc 1 r) _ ht_mem]
  unfold puncturedEulerPartial
  field_simp [hpi_a_ne, ht_pos.ne', hsub_sq_ne, hfac_ne]

private theorem tendsto_sinc_punctured_at_nat {t : ℕ} (ht : 1 ≤ t) :
    Tendsto (fun a : ℝ ↦ Real.sin (Real.pi * a) / (Real.pi * a * (1 - a ^ 2 / (t : ℝ) ^ 2)))
      (𝓝[≠] (t : ℝ)) (𝓝 (((-1 : ℝ) ^ (t - 1)) / 2)) := by
  have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht
  have hderiv :
      HasDerivAt (fun a : ℝ ↦ Real.sin (Real.pi * a))
        (Real.cos (Real.pi * (t : ℝ)) * Real.pi) (t : ℝ) := by
    have hid : HasDerivAt (fun a : ℝ ↦ Real.pi * a) Real.pi (t : ℝ) := by
      simpa using (hasDerivAt_id (t : ℝ)).const_mul Real.pi
    exact hid.sin
  have hsin_t : Real.sin (Real.pi * (t : ℝ)) = 0 := by
    rw [mul_comm]; exact Real.sin_nat_mul_pi t
  have hcos_t : Real.cos (Real.pi * (t : ℝ)) = (-1 : ℝ) ^ t := by
    rw [mul_comm]; exact Real.cos_nat_mul_pi t
  have hquot :
      Tendsto (fun a : ℝ ↦ Real.sin (Real.pi * a) / (a - (t : ℝ)))
        (𝓝[≠] (t : ℝ)) (𝓝 ((-1 : ℝ) ^ t * Real.pi)) := by
    rw [← hcos_t]
    refine (hasDerivAt_iff_tendsto_slope.mp hderiv).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with a _
    simp [slope_def_field, hsin_t]
  have haux_cont :
      ContinuousAt (fun a : ℝ ↦ -((t : ℝ) ^ 2) / (Real.pi * a * (a + (t : ℝ)))) (t : ℝ) := by
    refine ContinuousAt.div continuousAt_const ?_ ?_
    · exact (continuousAt_const.mul continuousAt_id).mul (continuousAt_id.add continuousAt_const)
    · have hpi_pos : 0 < Real.pi := Real.pi_pos
      positivity
  have hprod := hquot.mul (haux_cont.tendsto.mono_left nhdsWithin_le_nhds)
  have hval :
      ((-1 : ℝ) ^ t * Real.pi) *
          (-((t : ℝ) ^ 2) / (Real.pi * (t : ℝ) * ((t : ℝ) + (t : ℝ)))) =
        ((-1 : ℝ) ^ (t - 1)) / 2 := by
    have ht_pow : (-1 : ℝ) ^ t = -((-1 : ℝ) ^ (t - 1)) := by
      conv_lhs => rw [show t = (t - 1) + 1 by omega, pow_succ]
      ring
    rw [ht_pow]
    field_simp [Real.pi_ne_zero, ht_pos.ne']
    ring
  rw [hval] at hprod
  refine hprod.congr' ?_
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds ht_pos)] with
    a ha_ne ha_pos
  have ha_ne_t : a - (t : ℝ) ≠ 0 := sub_ne_zero.mpr ha_ne
  have ha_pos' : (0 : ℝ) < a := ha_pos
  have hsum_pos : 0 < a + (t : ℝ) := by linarith
  have hsub_sq_ne : (t : ℝ) ^ 2 - a ^ 2 ≠ 0 := by
    intro h
    exact mul_ne_zero ha_ne_t hsum_pos.ne' (by linarith)
  have hfac_ne : 1 - a ^ 2 / (t : ℝ) ^ 2 ≠ 0 := by
    rw [show 1 - a ^ 2 / (t : ℝ) ^ 2 = ((t : ℝ) ^ 2 - a ^ 2) / (t : ℝ) ^ 2 by
      field_simp [ht_pos.ne']]
    exact div_ne_zero hsub_sq_ne (sq_pos_of_pos ht_pos).ne'
  field_simp [ha_ne_t, ha_pos'.ne', Real.pi_ne_zero, ht_pos.ne', hsum_pos.ne', hsub_sq_ne, hfac_ne]
  ring

/-- Partial-product limit form of the punctured Euler sine product:
for every integer `t ≥ 1`,
`lim_{r → ∞} ∏_{1 ≤ s ≤ r, s ≠ t} (1 - t² / s²) = (-1)^{t - 1} / 2`. -/
theorem tendsto_prod_Icc_erase_one_sub_sq_div_sq {t : ℕ} (ht : 1 ≤ t) :
    Filter.Tendsto
      (fun r : ℕ ↦ ∏ s ∈ (Finset.Icc 1 r).erase t, (1 - (t : ℝ) ^ 2 / (s : ℝ) ^ 2))
      Filter.atTop (𝓝 (((-1 : ℝ) ^ (t - 1)) / 2)) := by
  let S : Set ℝ := Set.Icc (0 : ℝ) (2 * (t : ℝ))
  have huc : UniformCauchySeqOn (puncturedEulerPartial t) atTop S :=
    uniformCauchySeqOn_puncturedEulerPartial ht
  let φ : ℝ → ℝ := fun a ↦ limUnder atTop (fun r : ℕ ↦ puncturedEulerPartial t r a)
  have hpt : ∀ a ∈ S, Tendsto (fun r : ℕ ↦ puncturedEulerPartial t r a) atTop (𝓝 (φ a)) := by
    intro a ha
    have hcauchy : CauchySeq (fun r : ℕ ↦ puncturedEulerPartial t r a) := by
      rw [Metric.cauchySeq_iff]
      intro ε hε
      obtain ⟨N, hN⟩ := (Metric.uniformCauchySeqOn_iff.mp huc) ε hε
      exact ⟨N, fun m hm n hn ↦ hN m hm n hn a ha⟩
    obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete hcauchy
    simpa [φ, hy.limUnder_eq] using hy
  have hunif : TendstoUniformlyOn (puncturedEulerPartial t) φ atTop S :=
    huc.tendstoUniformlyOn_of_tendsto hpt
  have hcontOn : ContinuousOn φ S :=
    hunif.continuousOn
      (Eventually.of_forall fun r ↦ (continuous_puncturedEulerPartial t r).continuousOn).frequently
  have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht
  have hcontAt : ContinuousAt φ (t : ℝ) :=
    hcontOn.continuousAt (Icc_mem_nhds ht_pos (by linarith))
  have hφ_lim1 : Tendsto φ (𝓝[≠] (t : ℝ)) (𝓝 (φ (t : ℝ))) :=
    hcontAt.tendsto.mono_left nhdsWithin_le_nhds
  have hφ_lim2 : Tendsto φ (𝓝[≠] (t : ℝ)) (𝓝 (((-1 : ℝ) ^ (t - 1)) / 2)) := by
    refine (tendsto_sinc_punctured_at_nat ht).congr' ?_
    have hIoo : Set.Ioo (0 : ℝ) (2 * (t : ℝ)) ∈ 𝓝 (t : ℝ) :=
      Ioo_mem_nhds ht_pos (by linarith)
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hIoo] with a ha_ne ha_mem
    exact tendsto_nhds_unique (tendsto_puncturedEulerPartial_of_ne ht ha_mem.1 ha_ne)
      (hpt a (Set.Ioo_subset_Icc_self ha_mem))
  have hφ_eq : φ (t : ℝ) = ((-1 : ℝ) ^ (t - 1)) / 2 := tendsto_nhds_unique hφ_lim1 hφ_lim2
  have ht_S : (t : ℝ) ∈ S := ⟨ht_pos.le, by linarith⟩
  simpa [puncturedEulerPartial, hφ_eq] using hpt (t : ℝ) ht_S

/-- Unconditional infinite-product (`HasProd`) form of the punctured Euler product: for every
integer `t ≥ 1`,
`∏_{s ≥ 1, s ≠ t} (1 - t² / s²) = (-1)^{t - 1} / 2`. -/
theorem hasProd_one_sub_sq_div_sq_ne {t : ℕ} (ht : 1 ≤ t) :
    HasProd (fun s : { s : ℕ // 1 ≤ s ∧ s ≠ t } ↦ (1 - (t : ℝ) ^ 2 / (s.1 : ℝ) ^ 2))
      (((-1 : ℝ) ^ (t - 1)) / 2) := by
  let A : Set ℕ := { s : ℕ | 1 ≤ s ∧ s ≠ t }
  let f : ℕ → ℝ := fun s ↦ 1 - (t : ℝ) ^ 2 / (s : ℝ) ^ 2
  change HasProd (f ∘ (↑) : A → ℝ) (((-1 : ℝ) ^ (t - 1)) / 2)
  rw [hasProd_subtype_iff_mulIndicator]
  let d : ℕ → ℝ := fun s ↦ if 1 ≤ s ∧ s ≠ t then -((t : ℝ) ^ 2 / (s : ℝ) ^ 2) else 0
  have hd_sum : Summable d := by
    refine Summable.of_norm_bounded (hasSum_zeta_two.summable.mul_left ((t : ℝ) ^ 2)) fun s ↦ ?_
    rw [Real.norm_eq_abs]
    dsimp [d]
    split_ifs with hs
    · rw [abs_neg, abs_of_nonneg (by positivity)]
      exact (div_eq_mul_one_div _ _).le
    · rw [abs_zero]; positivity
  have hmul_eq : A.mulIndicator f = fun s ↦ 1 + d s := by
    ext s
    by_cases hs : 1 ≤ s ∧ s ≠ t
    · have hsA : s ∈ A := hs
      rw [Set.mulIndicator_of_mem hsA]
      simp [f, d, hs, sub_eq_add_neg]
    · have hsA : s ∉ A := hs
      rw [Set.mulIndicator_of_notMem hsA]
      simp [d, hs]
  have hmult : Multipliable (A.mulIndicator f) := by
    rw [hmul_eq]; exact Real.multipliable_one_add_of_summable hd_sum
  rw [hmult.hasProd_iff_tendsto_nat, ← Filter.tendsto_add_atTop_iff_nat 1]
  refine (tendsto_prod_Icc_erase_one_sub_sq_div_sq ht).congr fun r ↦ ?_
  classical
  have hsub : (Finset.Icc 1 r).erase t ⊆ Finset.range (r + 1) := by
    intro s hs; simp only [Finset.mem_erase, Finset.mem_Icc] at hs
    simp only [Finset.mem_range]; omega
  rw [← Finset.prod_subset hsub]
  · refine Finset.prod_congr rfl fun s hs ↦ ?_
    simp only [Finset.mem_erase, Finset.mem_Icc] at hs
    have hsA : s ∈ A := ⟨hs.2.1, hs.1⟩
    exact (Set.mulIndicator_of_mem hsA f).symm
  · intro s hs hnot
    have hs_lt : s < r + 1 := Finset.mem_range.mp hs
    have hnotA : s ∉ A := fun hsA ↦
      hnot (Finset.mem_erase.mpr ⟨hsA.2, Finset.mem_Icc.mpr ⟨hsA.1, by omega⟩⟩)
    exact Set.mulIndicator_of_notMem hnotA f

/-- `tprod` evaluation of the punctured Euler product. -/
theorem tprod_one_sub_sq_div_sq_ne {t : ℕ} (ht : 1 ≤ t) :
    (∏' s : { s : ℕ // 1 ≤ s ∧ s ≠ t }, (1 - (t : ℝ) ^ 2 / (s.1 : ℝ) ^ 2)) =
      ((-1 : ℝ) ^ (t - 1)) / 2 :=
  (hasProd_one_sub_sq_div_sq_ne ht).tprod_eq

/-- Truncated punctured-product lower bound deduced from the punctured Euler product: for `t ∈
{1, …, q}`,
`1 / 2 ≤ ∏_{1 ≤ s ≤ q, s ≠ t} |t² / s² - 1|`. -/
theorem half_le_prod_Icc_erase_abs_sq_div_sq_sub_one {q t : ℕ} (ht : t ∈ Finset.Icc 1 q) :
    (1 : ℝ) / 2 ≤ ∏ s ∈ (Finset.Icc 1 q).erase t, |(t : ℝ) ^ 2 / (s : ℝ) ^ 2 - 1| := by
  have ht_bounds := Finset.mem_Icc.mp ht
  have hlim := (tendsto_prod_Icc_erase_one_sub_sq_div_sq ht_bounds.1).abs
  rw [abs_div, abs_pow, abs_neg, abs_one, one_pow, abs_of_pos zero_lt_two] at hlim
  refine le_of_tendsto hlim ?_
  filter_upwards [eventually_ge_atTop q] with r hr
  have hsplit := erase_Icc_split ht_bounds.2 hr
  rw [hsplit.1, Finset.prod_union hsplit.2, abs_mul]
  have hhead_eq :
      |∏ s ∈ (Finset.Icc 1 q).erase t, (1 - (t : ℝ) ^ 2 / (s : ℝ) ^ 2)| =
        ∏ s ∈ (Finset.Icc 1 q).erase t, |(t : ℝ) ^ 2 / (s : ℝ) ^ 2 - 1| := by
    rw [Finset.abs_prod]; exact Finset.prod_congr rfl fun _ _ ↦ abs_sub_comm _ _
  have htail_le :
      |∏ s ∈ Finset.Icc (q + 1) r, (1 - (t : ℝ) ^ 2 / (s : ℝ) ^ 2)| ≤ 1 := by
    rw [Finset.abs_prod]
    refine Finset.prod_le_one₀ (fun _ _ ↦ abs_nonneg _) fun s hs ↦ ?_
    have hs_ge : q + 1 ≤ s := (Finset.mem_Icc.mp hs).1
    have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr (by omega)
    have ht_lt_s : (t : ℝ) < (s : ℝ) := by exact_mod_cast (by omega : t < s)
    have ht_nonneg : (0 : ℝ) ≤ (t : ℝ) := Nat.cast_nonneg t
    have hsq_le : (t : ℝ) ^ 2 ≤ (s : ℝ) ^ 2 := sq_le_sq' (by linarith) ht_lt_s.le
    have hdiv_le : (t : ℝ) ^ 2 / (s : ℝ) ^ 2 ≤ 1 := (div_le_one (sq_pos_of_pos hs_pos)).mpr hsq_le
    have hdiv_nonneg : 0 ≤ (t : ℝ) ^ 2 / (s : ℝ) ^ 2 := by positivity
    rw [abs_of_nonneg (by linarith)]; linarith
  rw [hhead_eq]
  exact mul_le_of_le_one_right (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _) htail_le

/-! ### Vandermonde Matrix Formulation -/

/-- Coefficient matrix `Γ_k ∈ ℝ^{q × q}` of the Vandermonde extrapolation linear system, with
`(r, t)` entry `1 / γ_{k, t + 1}^{r + 1}`. -/
def vandermondeExtrapMatrix (q : ℕ) (γ : ℕ → ℕ → ℝ) (k : ℕ) : Matrix (Fin q) (Fin q) ℝ :=
  Matrix.of fun r t ↦ 1 / (γ k (t.1 + 1)) ^ (r.1 + 1)

/-- Definitional unfolding of `vandermondeExtrapMatrix`. -/
theorem vandermondeExtrapMatrix_def (q : ℕ) (γ : ℕ → ℕ → ℝ) (k : ℕ) :
    vandermondeExtrapMatrix q γ k =
      Matrix.of fun r t ↦ 1 / (γ k (t.1 + 1)) ^ (r.1 + 1) := by rfl

@[simp, grind =]
theorem vandermondeExtrapMatrix_apply (q : ℕ) (γ : ℕ → ℕ → ℝ) (k : ℕ) (r t : Fin q) :
    vandermondeExtrapMatrix q γ k r t = 1 / (γ k (t.1 + 1)) ^ (r.1 + 1) := by rfl

private theorem sum_fin_succ_eq_sum_Icc {q : ℕ} (g : ℕ → ℝ) :
    (∑ t : Fin q, g (t.1 + 1)) = ∑ s ∈ Finset.Icc 1 q, g s := by
  rcases Nat.eq_zero_or_pos q with rfl | hq_pos
  · simp
  · refine Finset.sum_nbij' (fun t : Fin q ↦ t.1 + 1)
      (fun s : ℕ ↦ ⟨(s - 1) % q, Nat.mod_lt _ hq_pos⟩) ?_ ?_ ?_ ?_ (fun _ _ ↦ rfl)
    · intro t _; simp only [Finset.mem_Icc]; omega
    · intro _ _; exact Finset.mem_univ _
    · intro t _; ext; simp [Nat.mod_eq_of_lt t.2]
    · intro s hs
      simp only [Finset.mem_Icc] at hs
      simp only [Nat.mod_eq_of_lt (by omega : s - 1 < q)]
      omega

/-- Equivalence between `VandermondeExtrapCond q γ θ` and the matrix-vector linear system
`Γ_k θ_k = 1`. -/
theorem vandermondeExtrapCond_iff_mulVec (q : ℕ) (γ θ : ℕ → ℕ → ℝ) :
    VandermondeExtrapCond q γ θ ↔
      ∀ k : ℕ,
        Matrix.mulVec (vandermondeExtrapMatrix q γ k) (fun t : Fin q ↦ θ k (t.1 + 1)) =
          fun _ ↦ 1 := by
  rw [vandermondeExtrapCond_iff]
  refine forall_congr' fun k ↦ ⟨fun hk ↦ ?_, fun hk r hr ↦ ?_⟩
  · ext r
    simp only [Matrix.mulVec, dotProduct, vandermondeExtrapMatrix_apply, one_div_mul_eq_div]
    rw [sum_fin_succ_eq_sum_Icc (fun s ↦ θ k s / (γ k s) ^ (r.1 + 1))]
    exact hk (r.1 + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
  · have hr_bounds := Finset.mem_Icc.mp hr
    let rFin : Fin q := ⟨r - 1, by omega⟩
    have hr_eq := congr_fun hk rFin
    simp only [Matrix.mulVec, dotProduct, vandermondeExtrapMatrix_apply,
      one_div_mul_eq_div] at hr_eq
    rw [show rFin.1 + 1 = r by dsimp [rFin]; omega,
      sum_fin_succ_eq_sum_Icc (fun s ↦ θ k s / (γ k s) ^ r)] at hr_eq
    exact hr_eq

/-! ### Lagrange–Vandermonde Extrapolation Weights -/

/-- Extrapolation weight bounds `0 < γ_{k,t} < 1` (with `γ_{k,t} ≤ 1 / 2`) for `γ_k ∈ (0, 1 / 2]`
and `1 ≤ t ≤ q`. -/
theorem memExtrapGamma_mem_Ioo {q : ℕ} {γBase : ℕ → ℝ}
    (hγ : ∀ k : ℕ, 0 < γBase k ∧ γBase k ≤ 1 / 2) (k : ℕ) {t : ℕ}
    (ht : t ∈ Finset.Icc 1 q) :
    0 < memExtrapGamma γBase k t ∧ memExtrapGamma γBase k t < 1 := by
  have ht_one : 1 ≤ t := (Finset.mem_Icc.mp ht).1
  have ht_sq : (1 : ℝ) ≤ (t : ℝ) ^ 2 := by
    have ht_cast : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht_one
    nlinarith
  have hk := hγ k
  rw [memExtrapGamma_apply]
  have hle : γBase k / (t : ℝ) ^ 2 ≤ γBase k :=
    (div_le_div_of_nonneg_left hk.1.le zero_lt_one ht_sq).trans_eq (div_one _)
  exact ⟨div_pos hk.1 (by linarith), by linarith⟩

private def extrapNode (γBase : ℕ → ℝ) (k t : ℕ) : ℝ :=
  1 / memExtrapGamma γBase k t

private theorem extrapNode_eq (γBase : ℕ → ℝ) (k t : ℕ) :
    extrapNode γBase k t = (t : ℝ) ^ 2 / γBase k := by
  rw [extrapNode, memExtrapGamma_apply, one_div_div]

private theorem extrapNode_pos {k : ℕ} {γBase : ℕ → ℝ} (hγ : 0 < γBase k) {t : ℕ} (ht : 1 ≤ t) :
    0 < extrapNode γBase k t := by
  rw [extrapNode_eq]
  have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht
  positivity

private theorem extrapNode_injOn {q k : ℕ} {γBase : ℕ → ℝ} (hγ : 0 < γBase k) :
    Set.InjOn (extrapNode γBase k) (Finset.Icc 1 q : Set ℕ) := by
  intro s _ t _ hst
  simp only [extrapNode_eq] at hst
  have hsq : (s : ℝ) ^ 2 = (t : ℝ) ^ 2 := (div_left_inj₀ hγ.ne').mp hst
  have hs0 : (0 : ℝ) ≤ (s : ℝ) := Nat.cast_nonneg s
  have ht0 : (0 : ℝ) ≤ (t : ℝ) := Nat.cast_nonneg t
  have hmul : ((s : ℝ) - (t : ℝ)) * ((s : ℝ) + (t : ℝ)) = 0 := by linarith
  have hst_eq : (s : ℝ) = (t : ℝ) := by rcases mul_eq_zero.mp hmul with h | h <;> linarith
  exact Nat.cast_injective hst_eq

private def extrapBasisPoly (q : ℕ) (γBase : ℕ → ℝ) (k t : ℕ) : Polynomial ℝ :=
  Polynomial.C ((extrapNode γBase k t *
    ∏ s ∈ (Finset.Icc 1 q).erase t, (extrapNode γBase k t - extrapNode γBase k s))⁻¹) *
    (Polynomial.X *
      ∏ s ∈ (Finset.Icc 1 q).erase t, (Polynomial.X - Polynomial.C (extrapNode γBase k s)))

private theorem extrapBasisPoly_eval_zero (q : ℕ) (γBase : ℕ → ℝ) (k t : ℕ) :
    (extrapBasisPoly q γBase k t).eval 0 = 0 := by
  simp [extrapBasisPoly]

private theorem extrapBasisPoly_coeff_zero (q : ℕ) (γBase : ℕ → ℝ) (k t : ℕ) :
    (extrapBasisPoly q γBase k t).coeff 0 = 0 := by
  rw [Polynomial.coeff_zero_eq_eval_zero, extrapBasisPoly_eval_zero]

private theorem extrapBasisPoly_natDegree_le {q : ℕ} (hq : 1 ≤ q) (γBase : ℕ → ℝ) (k : ℕ)
    {t : ℕ} (ht : t ∈ Finset.Icc 1 q) :
    (extrapBasisPoly q γBase k t).natDegree ≤ q := by
  unfold extrapBasisPoly
  refine (Polynomial.natDegree_C_mul_le _ _).trans (Polynomial.natDegree_mul_le.trans ?_)
  let S := (Finset.Icc 1 q).erase t
  let lin : ℕ → Polynomial ℝ := fun s ↦ Polynomial.X - Polynomial.C (extrapNode γBase k s)
  have hprod_deg : (∏ s ∈ S, lin s).natDegree ≤ q - 1 := by
    have h1 : (∏ s ∈ S, lin s).natDegree ≤ ∑ s ∈ S, (lin s).natDegree :=
      Polynomial.natDegree_prod_le S lin
    have h2 : ∑ s ∈ S, (lin s).natDegree ≤ ∑ _s ∈ S, 1 :=
      Finset.sum_le_sum fun s _ ↦ Polynomial.natDegree_X_sub_C_le (extrapNode γBase k s)
    have h3 : ∑ _s ∈ S, 1 = q - 1 := by
      rw [Finset.sum_const, Nat.nsmul_eq_mul, mul_one]
      dsimp [S]
      rw [Finset.card_erase_of_mem ht, Nat.card_Icc]
      omega
    omega
  have hX : (Polynomial.X : Polynomial ℝ).natDegree ≤ 1 := Polynomial.natDegree_X_le
  dsimp only [S, lin] at hprod_deg
  omega

private theorem extrapBasisPoly_eval_eq_sum {q : ℕ} (hq : 1 ≤ q) (γBase : ℕ → ℝ) (k : ℕ)
    {t : ℕ} (ht : t ∈ Finset.Icc 1 q) (z : ℝ) :
    (extrapBasisPoly q γBase k t).eval z =
      ∑ s : Fin q, (extrapBasisPoly q γBase k t).coeff (s.1 + 1) * z ^ (s.1 + 1) := by
  have hdeg : (extrapBasisPoly q γBase k t).natDegree < q + 1 :=
    Nat.lt_succ_of_le (extrapBasisPoly_natDegree_le hq γBase k ht)
  rw [Polynomial.eval_eq_sum_range' hdeg, Finset.sum_range_succ',
    extrapBasisPoly_coeff_zero, zero_mul, add_zero,
    ← Fin.sum_univ_eq_sum_range
      (fun m ↦ (extrapBasisPoly q γBase k t).coeff (m + 1) * z ^ (m + 1)) q]

private theorem extrapBasisPoly_eval_node {q k : ℕ} {γBase : ℕ → ℝ} (hγ : 0 < γBase k)
    {t u : ℕ} (ht : t ∈ Finset.Icc 1 q) (hu : u ∈ Finset.Icc 1 q) :
    (extrapBasisPoly q γBase k t).eval (extrapNode γBase k u) = if t = u then 1 else 0 := by
  unfold extrapBasisPoly
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_prod,
    Polynomial.eval_sub]
  split_ifs with htu
  · subst htu
    have hxt_ne : extrapNode γBase k t ≠ 0 := (extrapNode_pos hγ (Finset.mem_Icc.mp ht).1).ne'
    have hprod_ne :
        ∏ s ∈ (Finset.Icc 1 q).erase t, (extrapNode γBase k t - extrapNode γBase k s) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun s hs ↦ sub_ne_zero.mpr fun heq ↦
        (Finset.mem_erase.mp hs).1 (extrapNode_injOn hγ ht (Finset.mem_erase.mp hs).2 heq).symm
    exact inv_mul_cancel₀ (mul_ne_zero hxt_ne hprod_ne)
  · have hu_mem : u ∈ (Finset.Icc 1 q).erase t := Finset.mem_erase.mpr ⟨Ne.symm htu, hu⟩
    have hprod_zero :
        ∏ s ∈ (Finset.Icc 1 q).erase t, (extrapNode γBase k u - extrapNode γBase k s) = 0 :=
      Finset.prod_eq_zero hu_mem (sub_self _)
    rw [hprod_zero, mul_zero, mul_zero]

private theorem extrapBasisPoly_eval_one (q : ℕ) (γBase : ℕ → ℝ) (k t : ℕ) :
    (extrapBasisPoly q γBase k t).eval 1 = memExtrapTheta q γBase k t := by
  unfold extrapBasisPoly
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_prod,
    Polynomial.eval_sub, one_mul, memExtrapTheta_apply]
  simp_rw [extrapNode_eq, ← sub_div]
  exact (div_eq_inv_mul _ _).symm

/-- The reciprocal-square schedule `(γ_{k,t}, θ_{k,t})` satisfies the Vandermonde linear system
`\eqref{pth-lss}`. -/
theorem vandermondeExtrapCond_memExtrap {q : ℕ} (hq : 1 ≤ q) {γBase : ℕ → ℝ}
    (hγ : ∀ k : ℕ, 0 < γBase k ∧ γBase k ≤ 1 / 2) :
    VandermondeExtrapCond q (memExtrapGamma γBase) (memExtrapTheta q γBase) := by
  rw [vandermondeExtrapCond_iff_mulVec]
  intro k
  have hk_pos : 0 < γBase k := (hγ k).1
  let Γ : Matrix (Fin q) (Fin q) ℝ := vandermondeExtrapMatrix q (memExtrapGamma γBase) k
  let V : Matrix (Fin q) (Fin q) ℝ :=
    Matrix.of fun t s ↦ (extrapBasisPoly q γBase k (t.1 + 1)).coeff (s.1 + 1)
  have hVΓ : V * Γ = 1 := by
    ext t u
    simp only [Matrix.mul_apply, V, Γ, Matrix.of_apply, vandermondeExtrapMatrix_apply,
      Matrix.one_apply]
    have hextrap : 1 / memExtrapGamma γBase k (u.1 + 1) = extrapNode γBase k (u.1 + 1) := rfl
    simp_rw [← one_div_pow (memExtrapGamma γBase k (u.1 + 1)), hextrap]
    have ht_mem : t.1 + 1 ∈ Finset.Icc 1 q := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hu_mem : u.1 + 1 ∈ Finset.Icc 1 q := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    rw [← extrapBasisPoly_eval_eq_sum hq γBase k ht_mem (extrapNode γBase k (u.1 + 1)),
      extrapBasisPoly_eval_node hk_pos ht_mem hu_mem]
    simp [Fin.val_inj]
  have hdet : IsUnit Γ.det := Matrix.isUnit_det_of_left_inverse hVΓ
  have hV_eq : V = Γ⁻¹ := by rw [← Matrix.mul_nonsing_inv_cancel_right Γ V hdet, hVΓ, one_mul]
  have hΓV : Γ * V = 1 := by rw [hV_eq, Matrix.mul_nonsing_inv Γ hdet]
  have hθ_eq :
      (fun t : Fin q ↦ memExtrapTheta q γBase k (t.1 + 1)) =
        Matrix.mulVec V (fun _ : Fin q ↦ 1) := by
    ext t
    have ht_mem : t.1 + 1 ∈ Finset.Icc 1 q := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    simp only [Matrix.mulVec, dotProduct, V, Matrix.of_apply, mul_one]
    have heval := extrapBasisPoly_eval_eq_sum hq γBase k ht_mem 1
    simp only [one_pow, mul_one] at heval
    rw [← heval, extrapBasisPoly_eval_one]
  change Matrix.mulVec Γ (fun t : Fin q ↦ memExtrapTheta q γBase k (t.1 + 1)) = fun _ ↦ 1
  rw [hθ_eq, Matrix.mulVec_mulVec, hΓV, Matrix.one_mulVec]

/-- Closed-form product identity `∑_{t=1}^q θ_{k,t} = 1 - ∏_{t=1}^q (1 - γ_k / t²)` established by
polynomial interpolation uniqueness at `{0, 1 / γ_{k,1}, …, 1 / γ_{k,q}}`. -/
theorem sum_memExtrapTheta_eq {q : ℕ} (hq : 1 ≤ q) {γBase : ℕ → ℝ}
    (hγ : ∀ k : ℕ, 0 < γBase k ∧ γBase k ≤ 1 / 2) (k : ℕ) :
    ∑ t ∈ Finset.Icc 1 q, memExtrapTheta q γBase k t =
      1 - ∏ t ∈ Finset.Icc 1 q, (1 - γBase k / (t : ℝ) ^ 2) := by
  have hk_pos : 0 < γBase k := (hγ k).1
  let P : Polynomial ℝ := ∑ t ∈ Finset.Icc 1 q, extrapBasisPoly q γBase k t
  let cDenom : ℝ := ∏ t ∈ Finset.Icc 1 q, extrapNode γBase k t
  let Q : Polynomial ℝ :=
    1 - Polynomial.C cDenom⁻¹ *
      ∏ t ∈ Finset.Icc 1 q, (Polynomial.C (extrapNode γBase k t) - Polynomial.X)
  have hcDenom_ne : cDenom ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun t ht ↦ (extrapNode_pos hk_pos (Finset.mem_Icc.mp ht).1).ne'
  have hP_deg : P.natDegree ≤ q :=
    Polynomial.natDegree_sum_le_of_forall_le _ _ fun t ht ↦
      extrapBasisPoly_natDegree_le hq γBase k ht
  have hQ_deg : Q.natDegree ≤ q := by
    refine (Polynomial.natDegree_sub_le _ _).trans (max_le (by simp) ?_)
    refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
    calc
      (∏ t ∈ Finset.Icc 1 q,
          (Polynomial.C (extrapNode γBase k t) - Polynomial.X)).natDegree
          ≤ ∑ _t ∈ Finset.Icc 1 q, 1 := by
        refine (Polynomial.natDegree_prod_le _ _).trans (Finset.sum_le_sum fun _ _ ↦ ?_)
        rw [← neg_sub, Polynomial.natDegree_neg]
        exact Polynomial.natDegree_X_sub_C_le _
      _ = q := by simp [Nat.card_Icc]
  have hsub_deg : (P - Q).natDegree ≤ q :=
    (Polynomial.natDegree_sub_le P Q).trans (max_le hP_deg hQ_deg)
  let nodes : Finset ℝ := insert 0 ((Finset.Icc 1 q).image (extrapNode γBase k))
  have h0_notMem : (0 : ℝ) ∉ (Finset.Icc 1 q).image (extrapNode γBase k) := by
    intro hmem
    obtain ⟨t, ht, ht0⟩ := Finset.mem_image.mp hmem
    exact (extrapNode_pos hk_pos (Finset.mem_Icc.mp ht).1).ne' ht0
  have hdeg_lt : (P - Q).degree < nodes.card := by
    rw [Finset.card_insert_of_notMem h0_notMem,
      Finset.card_image_of_injOn (extrapNode_injOn hk_pos)]
    simp only [Nat.card_Icc, show q + 1 - 1 = q by omega]
    exact Polynomial.degree_le_natDegree.trans_lt
      (WithBot.coe_lt_coe.mpr (Nat.lt_succ_of_le hsub_deg))
  have heval_sum : ∀ z : ℝ, P.eval z = ∑ t ∈ Finset.Icc 1 q, (extrapBasisPoly q γBase k t).eval z :=
    fun z ↦ map_sum (Polynomial.evalRingHom z) _ _
  have hPQ : P = Q := by
    refine Polynomial.eq_of_degree_sub_lt_of_eval_finset_eq nodes hdeg_lt fun z hz ↦ ?_
    rcases Finset.mem_insert.mp hz with rfl | hz_img
    · rw [heval_sum 0]
      simp [Q, Polynomial.eval_prod, cDenom, inv_mul_cancel₀ hcDenom_ne, extrapBasisPoly_eval_zero]
    · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hz_img
      rw [heval_sum]
      have hPu :
          ∑ t ∈ Finset.Icc 1 q, (extrapBasisPoly q γBase k t).eval (extrapNode γBase k u) = 1 := by
        rw [Finset.sum_eq_single u]
        · rw [extrapBasisPoly_eval_node hk_pos hu hu, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
        · intro t ht htu
          rw [extrapBasisPoly_eval_node hk_pos ht hu, ite_eq_right_iff.mpr (fun h ↦ absurd h htu)]
        · intro hnot; exact absurd hu hnot
      have hQu : Q.eval (extrapNode γBase k u) = 1 := by
        simp only [Q, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_mul,
          Polynomial.eval_C, Polynomial.eval_prod, Polynomial.eval_X]
        rw [Finset.prod_eq_zero hu (sub_self _), mul_zero, sub_zero]
      rw [hPu, hQu]
  calc
    ∑ t ∈ Finset.Icc 1 q, memExtrapTheta q γBase k t
        = ∑ t ∈ Finset.Icc 1 q, (extrapBasisPoly q γBase k t).eval 1 :=
          Finset.sum_congr rfl fun t _ ↦ (extrapBasisPoly_eval_one q γBase k t).symm
    _ = P.eval 1 := (heval_sum 1).symm
    _ = Q.eval 1 := by rw [hPQ]
    _ = 1 - ∏ t ∈ Finset.Icc 1 q, (1 - γBase k / (t : ℝ) ^ 2) := by
          simp only [Q, cDenom, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_mul,
            Polynomial.eval_C, Polynomial.eval_prod, Polynomial.eval_X]
          rw [← div_eq_inv_mul, ← Finset.prod_div_distrib]
          congr 1
          refine Finset.prod_congr rfl fun t ht ↦ ?_
          have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr (Finset.mem_Icc.mp ht).1
          rw [extrapNode_eq]
          field_simp [hk_pos.ne', ht_pos.ne']

private theorem sum_inv_sq_Icc_bounds {q : ℕ} (hq : 1 ≤ q) :
    1 ≤ ∑ t ∈ Finset.Icc 1 q, (1 : ℝ) / (t : ℝ) ^ 2 ∧
      ∑ t ∈ Finset.Icc 1 q, (1 : ℝ) / (t : ℝ) ^ 2 < Real.pi ^ 2 / 6 := by
  refine ⟨?_, ?_⟩
  · have h1_mem : 1 ∈ Finset.Icc 1 q := Finset.mem_Icc.mpr ⟨le_rfl, hq⟩
    have hle := Finset.single_le_sum (f := fun t : ℕ ↦ (1 : ℝ) / (t : ℝ) ^ 2)
      (fun _ _ ↦ by positivity) h1_mem
    exact (by norm_num : (1 : ℝ) ≤ (1 : ℝ) / ((1 : ℕ) : ℝ) ^ 2).trans hle
  · have hq1_notMem : q + 1 ∉ Finset.Icc 1 q := by simp only [Finset.mem_Icc]; omega
    have hq1_pos : (0 : ℝ) < (1 : ℝ) / ((q + 1 : ℕ) : ℝ) ^ 2 := by positivity
    have hle_tsum :
        ∑ t ∈ insert (q + 1) (Finset.Icc 1 q), (1 : ℝ) / (t : ℝ) ^ 2 ≤ Real.pi ^ 2 / 6 := by
      rw [← hasSum_zeta_two.tsum_eq]
      exact hasSum_zeta_two.summable.sum_le_tsum _ fun _ _ ↦ by positivity
    rw [Finset.sum_insert hq1_notMem] at hle_tsum
    linarith

/-- Strict lower bound `γ_k / (1 + π² / 6) < ∑_{t=1}^q θ_{k,t}`. -/
theorem sum_memExtrapTheta_gt {q : ℕ} (hq : 1 ≤ q) {γBase : ℕ → ℝ}
    (hγ : ∀ k : ℕ, 0 < γBase k ∧ γBase k ≤ 1 / 2) (k : ℕ) :
    γBase k / (1 + Real.pi ^ 2 / 6) < ∑ t ∈ Finset.Icc 1 q, memExtrapTheta q γBase k t := by
  have hk_pos : 0 < γBase k := (hγ k).1
  have hk_le : γBase k ≤ 1 / 2 := (hγ k).2
  obtain ⟨hS_ge, hS_lt⟩ := sum_inv_sq_Icc_bounds hq
  let S : ℝ := ∑ t ∈ Finset.Icc 1 q, (1 : ℝ) / (t : ℝ) ^ 2
  have ha_bounds : ∀ t ∈ Finset.Icc 1 q, 0 < γBase k / (t : ℝ) ^ 2 ∧ γBase k / (t : ℝ) ^ 2 < 1 :=
    fun t ht ↦ by simpa only [memExtrapGamma_apply] using memExtrapGamma_mem_Ioo hγ k ht
  have hw := (weierstrass_prod_Icc q (fun t ↦ γBase k / (t : ℝ) ^ 2) ha_bounds).2
  have hsum_eq : ∑ t ∈ Finset.Icc 1 q, γBase k / (t : ℝ) ^ 2 = γBase k * S := by
    dsimp [S]; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hsum_eq] at hw
  rw [sum_memExtrapTheta_eq hq hγ k]
  have hpi_nonneg : 0 ≤ Real.pi ^ 2 / 6 := div_nonneg (sq_nonneg _) (by norm_num)
  have hden1 : 0 < 1 + Real.pi ^ 2 / 6 := by linarith
  have hden2 : 0 < 1 + γBase k * S := by nlinarith
  have hstrict : γBase k / (1 + Real.pi ^ 2 / 6) < 1 - 1 / (1 + γBase k * S) := by
    rw [show 1 - 1 / (1 + γBase k * S) = γBase k * S / (1 + γBase k * S) by
      field_simp [hden2.ne']; ring, div_lt_div_iff₀ hden1 hden2, mul_assoc]
    refine mul_lt_mul_of_pos_left ?_ hk_pos
    nlinarith [mul_nonneg (sub_nonneg.mpr hS_ge) hpi_nonneg]
  linarith

/-- Strict upper bound `∑_{t=1}^q θ_{k,t} < 2 γ_k`. -/
theorem sum_memExtrapTheta_lt {q : ℕ} (hq : 1 ≤ q) {γBase : ℕ → ℝ}
    (hγ : ∀ k : ℕ, 0 < γBase k ∧ γBase k ≤ 1 / 2) (k : ℕ) :
    ∑ t ∈ Finset.Icc 1 q, memExtrapTheta q γBase k t < 2 * γBase k := by
  have hk_pos : 0 < γBase k := (hγ k).1
  obtain ⟨_, hS_lt⟩ := sum_inv_sq_Icc_bounds hq
  let S : ℝ := ∑ t ∈ Finset.Icc 1 q, (1 : ℝ) / (t : ℝ) ^ 2
  have ha_bounds : ∀ t ∈ Finset.Icc 1 q, 0 < γBase k / (t : ℝ) ^ 2 ∧ γBase k / (t : ℝ) ^ 2 < 1 :=
    fun t ht ↦ by simpa only [memExtrapGamma_apply] using memExtrapGamma_mem_Ioo hγ k ht
  have hw := (weierstrass_prod_Icc q (fun t ↦ γBase k / (t : ℝ) ^ 2) ha_bounds).1
  have hsum_eq : ∑ t ∈ Finset.Icc 1 q, γBase k / (t : ℝ) ^ 2 = γBase k * S := by
    dsimp [S]; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hsum_eq] at hw
  rw [sum_memExtrapTheta_eq hq hγ k]
  have hpi_sq : Real.pi ^ 2 / 6 < 2 := by nlinarith [Real.pi_pos, Real.pi_lt_d2]
  nlinarith

/-- Unit-interval momentum sum property `∑_{t=1}^q θ_{k,t} ∈ (0, 1)`. -/
theorem sumThetaInUnit_memExtrap {q : ℕ} (hq : 1 ≤ q) {γBase : ℕ → ℝ}
    (hγ : ∀ k : ℕ, 0 < γBase k ∧ γBase k ≤ 1 / 2) :
    SumThetaInUnit q (memExtrapTheta q γBase) := by
  rw [sumThetaInUnit_iff]
  intro k
  have hk_pos : 0 < γBase k := (hγ k).1
  have hk_le : γBase k ≤ 1 / 2 := (hγ k).2
  have hden : 0 < 1 + Real.pi ^ 2 / 6 := by positivity
  have hpos : 0 < γBase k / (1 + Real.pi ^ 2 / 6) := div_pos hk_pos hden
  exact ⟨hpos.trans (sum_memExtrapTheta_gt hq hγ k),
    by linarith [sum_memExtrapTheta_lt hq hγ k]⟩

/-- Pointwise magnitude bound `|θ_{k,t}| ≤ 4 γ_k / t²` for `1 ≤ t ≤ q`. -/
theorem abs_memExtrapTheta_le {q : ℕ} {γBase : ℕ → ℝ}
    (hγ : ∀ k : ℕ, 0 < γBase k ∧ γBase k ≤ 1 / 2) (k : ℕ) {t : ℕ}
    (ht : t ∈ Finset.Icc 1 q) :
    |memExtrapTheta q γBase k t| ≤ 4 * γBase k / (t : ℝ) ^ 2 := by
  have hk_pos : 0 < γBase k := (hγ k).1
  have hk_le : γBase k ≤ 1 / 2 := (hγ k).2
  have ht_one : 1 ≤ t := (Finset.mem_Icc.mp ht).1
  have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht_one
  have ht_sq_ge_one : (1 : ℝ) ≤ (t : ℝ) ^ 2 := by
    have ht_cast : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht_one
    nlinarith
  rw [memExtrapTheta_apply, abs_div, abs_mul, Finset.abs_prod, Finset.abs_prod]
  have hnum_eq :
      ∏ s ∈ (Finset.Icc 1 q).erase t, |1 - (s : ℝ) ^ 2 / γBase k| =
        (∏ s ∈ (Finset.Icc 1 q).erase t, ((s : ℝ) ^ 2 / γBase k)) *
          ∏ s ∈ (Finset.Icc 1 q).erase t, (1 - γBase k / (s : ℝ) ^ 2) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun s hs ↦ ?_
    have hs_mem : s ∈ Finset.Icc 1 q := (Finset.mem_erase.mp hs).2
    have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr (Finset.mem_Icc.mp hs_mem).1
    have hγs := memExtrapGamma_mem_Ioo hγ k hs_mem
    rw [memExtrapGamma_apply] at hγs
    have h1_sub_pos : 0 < 1 - γBase k / (s : ℝ) ^ 2 := by linarith [hγs.2]
    rw [show 1 - (s : ℝ) ^ 2 / γBase k =
        -(((s : ℝ) ^ 2 / γBase k) * (1 - γBase k / (s : ℝ) ^ 2)) by
      field_simp [hk_pos.ne', hs_pos.ne']; ring,
      abs_neg, abs_of_pos (mul_pos (by positivity) h1_sub_pos)]
  have hden_eq :
      ∏ s ∈ (Finset.Icc 1 q).erase t, |((t : ℝ) ^ 2 - (s : ℝ) ^ 2) / γBase k| =
        (∏ s ∈ (Finset.Icc 1 q).erase t, ((s : ℝ) ^ 2 / γBase k)) *
          ∏ s ∈ (Finset.Icc 1 q).erase t, |(t : ℝ) ^ 2 / (s : ℝ) ^ 2 - 1| := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun s hs ↦ ?_
    have hs_pos : (0 : ℝ) < (s : ℝ) :=
      Nat.cast_pos.mpr (Finset.mem_Icc.mp (Finset.mem_erase.mp hs).2).1
    rw [show ((t : ℝ) ^ 2 - (s : ℝ) ^ 2) / γBase k =
        ((s : ℝ) ^ 2 / γBase k) * ((t : ℝ) ^ 2 / (s : ℝ) ^ 2 - 1) by
      field_simp [hk_pos.ne', hs_pos.ne'], abs_mul, abs_of_pos (by positivity)]
  have hscale_pos : 0 < ∏ s ∈ (Finset.Icc 1 q).erase t, ((s : ℝ) ^ 2 / γBase k) := by
    refine Finset.prod_pos fun s hs ↦ ?_
    have hs_pos : (0 : ℝ) < (s : ℝ) :=
      Nat.cast_pos.mpr (Finset.mem_Icc.mp (Finset.mem_erase.mp hs).2).1
    positivity
  rw [hnum_eq, hden_eq, abs_of_pos (by positivity : 0 < (t : ℝ) ^ 2 / γBase k)]
  have ht_sub_pos : 0 < (t : ℝ) ^ 2 / γBase k - 1 := by
    have : 1 < (t : ℝ) ^ 2 / γBase k := (one_lt_div hk_pos).mpr (by linarith)
    linarith
  have ht_sub_γ_ne : (t : ℝ) ^ 2 - γBase k ≠ 0 := by linarith
  have hcancel :
      ((∏ s ∈ (Finset.Icc 1 q).erase t, ((s : ℝ) ^ 2 / γBase k)) *
          ∏ s ∈ (Finset.Icc 1 q).erase t, (1 - γBase k / (s : ℝ) ^ 2)) /
        (((t : ℝ) ^ 2 / γBase k) *
          ((∏ s ∈ (Finset.Icc 1 q).erase t, ((s : ℝ) ^ 2 / γBase k)) *
            ∏ s ∈ (Finset.Icc 1 q).erase t, |(t : ℝ) ^ 2 / (s : ℝ) ^ 2 - 1|)) =
      (∏ s ∈ Finset.Icc 1 q, (1 - γBase k / (s : ℝ) ^ 2)) /
        ((∏ s ∈ (Finset.Icc 1 q).erase t, |(t : ℝ) ^ 2 / (s : ℝ) ^ 2 - 1|) *
          ((t : ℝ) ^ 2 / γBase k - 1)) := by
    rw [← Finset.mul_prod_erase (Finset.Icc 1 q) (fun s ↦ 1 - γBase k / (s : ℝ) ^ 2) ht]
    field_simp [hscale_pos.ne', hk_pos.ne', ht_pos.ne', ht_sub_pos.ne', ht_sub_γ_ne]
  rw [hcancel]
  have hprod_le_one : ∏ s ∈ Finset.Icc 1 q, (1 - γBase k / (s : ℝ) ^ 2) ≤ 1 := by
    refine Finset.prod_le_one₀ (fun s hs ↦ ?_) (fun s hs ↦ ?_)
    · have hγs := memExtrapGamma_mem_Ioo hγ k hs
      rw [memExtrapGamma_apply] at hγs; linarith [hγs.2]
    · have hγs := memExtrapGamma_mem_Ioo hγ k hs
      rw [memExtrapGamma_apply] at hγs; linarith [hγs.1]
  have hden_ge := mul_le_mul_of_nonneg_right
    (half_le_prod_Icc_erase_abs_sq_div_sq_sub_one ht) ht_sub_pos.le
  calc
    (∏ s ∈ Finset.Icc 1 q, (1 - γBase k / (s : ℝ) ^ 2)) /
        ((∏ s ∈ (Finset.Icc 1 q).erase t, |(t : ℝ) ^ 2 / (s : ℝ) ^ 2 - 1|) *
          ((t : ℝ) ^ 2 / γBase k - 1))
        ≤ 1 / (((1 : ℝ) / 2) * ((t : ℝ) ^ 2 / γBase k - 1)) :=
      div_le_div₀ zero_le_one hprod_le_one (by positivity) hden_ge
    _ = 2 / ((t : ℝ) ^ 2 / γBase k - 1) := by field_simp [ht_sub_pos.ne']
    _ ≤ 4 * γBase k / (t : ℝ) ^ 2 := by
      rw [div_le_div_iff₀ ht_sub_pos (sq_pos_of_pos ht_pos),
        show 4 * γBase k * ((t : ℝ) ^ 2 / γBase k - 1) = 4 * (t : ℝ) ^ 2 - 4 * γBase k by
          field_simp [hk_pos.ne']]
      linarith

/-- Full bundle of extrapolation-weight properties. -/
theorem memExtrapTheta_properties {q : ℕ} (hq : 1 ≤ q) {γBase : ℕ → ℝ}
    (hγ : ∀ k : ℕ, 0 < γBase k ∧ γBase k ≤ 1 / 2) :
    VandermondeExtrapCond q (memExtrapGamma γBase) (memExtrapTheta q γBase) ∧
      SumThetaInUnit q (memExtrapTheta q γBase) ∧
      (∀ k : ℕ,
        γBase k / (1 + Real.pi ^ 2 / 6) < ∑ t ∈ Finset.Icc 1 q, memExtrapTheta q γBase k t ∧
          ∑ t ∈ Finset.Icc 1 q, memExtrapTheta q γBase k t < 2 * γBase k) ∧
      ∀ k : ℕ, ∀ t ∈ Finset.Icc 1 q,
        |memExtrapTheta q γBase k t| ≤ 4 * γBase k / (t : ℝ) ^ 2 :=
  ⟨vandermondeExtrapCond_memExtrap hq hγ,
    sumThetaInUnit_memExtrap hq hγ,
    fun k ↦ ⟨sum_memExtrapTheta_gt hq hγ k, sum_memExtrapTheta_lt hq hγ k⟩,
    fun k _ ht ↦ abs_memExtrapTheta_le hγ k ht⟩

/-- Schedule bounds `0 < γ_k ≤ 1 / 2` for the known-`α` base extrapolation schedule
`memKnownGammaBase` when `p ≥ 2` and `α ∈ (1, 2]`. -/
theorem memKnownGammaBase_bounds {p : ℕ} (hp : 2 ≤ p) {α : ℝ} (hα₁ : 1 < α) (hα₂ : α ≤ 2)
    (k : ℕ) :
    0 < memKnownGammaBase p α k ∧ memKnownGammaBase p α k ≤ 1 / 2 := by
  rw [memKnownGammaBase_apply]
  have hp_cast : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hk_nonneg : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  have hden_pos : 0 < (p : ℝ) * (2 * α - 1) + α - 1 := by nlinarith
  have hexp_ge_half : (1 : ℝ) / 2 ≤ ((p : ℝ) * α) / ((p : ℝ) * (2 * α - 1) + α - 1) := by
    rw [div_le_div_iff₀ zero_lt_two hden_pos]; nlinarith
  have hfour_half : (4 : ℝ) ^ ((1 : ℝ) / 2) = 2 := by
    rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast, ← Real.rpow_mul zero_le_two]
    norm_num
  have hrpow_ge_two :
      (2 : ℝ) ≤ ((k : ℝ) + 4) ^ (((p : ℝ) * α) / ((p : ℝ) * (2 * α - 1) + α - 1)) :=
    hfour_half.symm.le.trans ((Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_ge_half).trans
      (Real.rpow_le_rpow (by norm_num) (by linarith) (by linarith)))
  exact ⟨by positivity, one_div_le_one_div_of_le zero_lt_two hrpow_ge_two⟩

/-- Schedule bounds `0 < γ_k ≤ 1 / 2` for the unknown-`α` base extrapolation schedule
`memUnknownGammaBase` when `p ≥ 2`. -/
theorem memUnknownGammaBase_bounds {p : ℕ} (hp : 2 ≤ p) (k : ℕ) :
    0 < memUnknownGammaBase p k ∧ memUnknownGammaBase p k ≤ 1 / 2 := by
  rw [memUnknownGammaBase_apply]
  have hp_cast : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hk_nonneg : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  have hden_pos : 0 < 3 * (p : ℝ) + 1 := by linarith
  have hexp_ge_half : (1 : ℝ) / 2 ≤ (2 * (p : ℝ)) / (3 * (p : ℝ) + 1) := by
    rw [div_le_div_iff₀ zero_lt_two hden_pos]; linarith
  have hfour_half : (4 : ℝ) ^ ((1 : ℝ) / 2) = 2 := by
    rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast, ← Real.rpow_mul zero_le_two]
    norm_num
  have hrpow_ge_two :
      (2 : ℝ) ≤ ((k : ℝ) + 4) ^ ((2 * (p : ℝ)) / (3 * (p : ℝ) + 1)) :=
    hfour_half.symm.le.trans ((Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_ge_half).trans
      (Real.rpow_le_rpow (by norm_num) (by linarith) (by linarith)))
  exact ⟨by positivity, one_div_le_one_div_of_le zero_lt_two hrpow_ge_two⟩

end Papers.arxiv_2506_11214
