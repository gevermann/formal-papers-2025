module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tetiana Manzhos, Tetiana Ianevych, Olga
   Melnyk, "Average Precision at Cutoff k under Random Rankings: Expectation and Variance",
   arXiv:2511.02571 (v1), https://arxiv.org/abs/2511.02571. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2511_02571.Defs
public import Papers.arxiv_2511_02571.HarmonicSums
public import Mathlib.Probability.Moments.Variance

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Probability.Independence.Integration
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Expectation and Variance of $AP@k$ under Sampling with Replacement

This module formalizes Section 4 of Manzhos, Ianevych, and Melnyk (`arXiv:2511.02571v1`),
deriving the closed-form expectation (`th1wr`, `eq5`) and variance (`th2wr`) of Average Precision
at cutoff $k$ ($AP@k$) and Mean Average Precision ($MAP_{WR}@k$) in the online evaluation model
where item relevance indicators $I_1, \dots, I_k$ are independent $\mathrm{Bernoulli}(p)$ random
variables.

## Main declarations
- `isProbabilityMeasure_wrMeasure`: `wrMeasure k p hp0 hp1` is a probability measure.
- `wrRel_sq`, `integral_wrRel`, `integral_wrRel_mul`, `integral_wrRel_mul₃`, `integral_wrRel_mul₄`:
  idempotence and $1$- through $4$-point moments of `wrRel` under `wrMeasure`.
- `integral_precisionAt_wr`: $\mathbb{E}_{WR}[P@i] = p$ for $1 \le i \le k$.
- `integral_wrTerm`, `integral_averagePrecisionAt_wr`, `mean_integral_averagePrecisionAt_wr`:
  Theorem 4.1 (`th1wr`, `eq5`), $\mathbb{E}_{WR}[AP@k] = MAP_{WR}@k = p(p + (1 - p)\frac{1}{k}H_k)$.
- `wrTermCov_diag`, `wrTermCov_offDiag`, `variance_averagePrecisionAt_wr`:
  Theorem 4.2 (`th2wr`), closed-form diagonal and off-diagonal covariances and
  $\mathrm{Var}_{WR}(AP@k)$.

## Source correspondence
- `integral_wrTerm`, `integral_averagePrecisionAt_wr`, `mean_integral_averagePrecisionAt_wr`:
  `ManzhosIanevychMelnyk.tex` Section 4, Theorem 4.1 (`th1wr`, `eq5`).
- `wrTermCov_diag`, `wrTermCov_offDiag`, `variance_averagePrecisionAt_wr`:
  `ManzhosIanevychMelnyk.tex` Section 4, Theorem 4.2 (`th2wr`).

## Formalization Notes
None.
-/

namespace Papers.arxiv_2511_02571

open MeasureTheory ProbabilityTheory Finset

public section

/-- The product Bernoulli measure `wrMeasure k p hp0 hp1` is a probability measure. -/
theorem isProbabilityMeasure_wrMeasure (k : ℕ) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    IsProbabilityMeasure (wrMeasure k p hp0 hp1) := by
  rw [wrMeasure_def]
  infer_instance

local instance instIsProbabilityMeasureWrMeasure (k : ℕ) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    IsProbabilityMeasure (wrMeasure k p hp0 hp1) :=
  isProbabilityMeasure_wrMeasure k p hp0 hp1

private noncomputable def coordInd {k : ℕ} (i : Fin k) (ω : Fin k → Bool) : ℝ :=
  if ω i then 1 else 0

private lemma wrRel_eq_coordInd {k : ℕ} (ω : Fin k → Bool) {j : ℕ} (hj1 : 1 ≤ j) (hjk : j ≤ k) :
    wrRel ω j = coordInd ⟨j - 1, by omega⟩ ω := by
  rw [wrRel_def]
  simp only [hj1, hjk, and_self, dite_true]
  rfl

private lemma integral_coordInd {k : ℕ} (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (i : Fin k) :
    ∫ ω, coordInd i ω ∂wrMeasure k p hp0 hp1 = p := by
  rw [wrMeasure_def]
  have hmap :
      (Measure.pi fun _ : Fin k ↦ bernoulliMeasure true false ⟨p, hp0, hp1⟩).map
        (Function.eval i) = bernoulliMeasure true false ⟨p, hp0, hp1⟩ :=
    (measurePreserving_eval (fun _ : Fin k ↦ bernoulliMeasure true false ⟨p, hp0, hp1⟩) i).map_eq
  have hcomp :
      (∫ ω, coordInd i ω ∂Measure.pi fun _ : Fin k ↦ bernoulliMeasure true false ⟨p, hp0, hp1⟩) =
        ∫ b, (if b then (1 : ℝ) else 0)
          ∂(Measure.pi fun _ : Fin k ↦ bernoulliMeasure true false ⟨p, hp0, hp1⟩).map
            (Function.eval i) := by
    rw [integral_map (measurable_pi_apply i).aemeasurable
      Measurable.of_discrete.aestronglyMeasurable]
    rfl
  rw [hcomp, hmap, integral_bernoulliMeasure]
  simp

private lemma integral_prod_coordInd {k : ℕ} (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (S : Finset (Fin k)) :
    ∫ ω, ∏ i ∈ S, coordInd i ω ∂wrMeasure k p hp0 hp1 = p ^ S.card := by
  have hindep :
      iIndepFun (fun i : Fin k ↦ coordInd i) (wrMeasure k p hp0 hp1) := by
    rw [wrMeasure_def]
    exact iIndepFun_pi (X := fun (_ : Fin k) (b : Bool) ↦ if b then (1 : ℝ) else 0)
      fun _ ↦ Measurable.of_discrete.aemeasurable
  have hindepS : iIndepFun (fun i : S ↦ coordInd i.1) (wrMeasure k p hp0 hp1) :=
    iIndepFun.precomp (β := fun _ : Fin k ↦ ℝ) (m := fun _ : Fin k ↦ inferInstance)
      (g := ((↑) : S → Fin k)) Subtype.val_injective hindep
  have hprod :
      (∫ ω, ∏ i ∈ S, coordInd i ω ∂wrMeasure k p hp0 hp1) =
        ∫ ω, ∏ i : S, coordInd i.1 ω ∂wrMeasure k p hp0 hp1 := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
    dsimp only
    rw [← Finset.prod_coe_sort]
  rw [hprod, hindepS.integral_fun_prod_eq_prod_integral
    fun _ ↦ Measurable.of_discrete.aestronglyMeasurable]
  simp [integral_coordInd]

/-- Idempotence $I_j(\omega)^2 = I_j(\omega)$ of the binary relevance indicator. -/
theorem wrRel_sq {k : ℕ} (ω : Fin k → Bool) (j : ℕ) :
    wrRel ω j ^ 2 = wrRel ω j := by
  rw [wrRel_def]
  split_ifs <;> norm_num

/-- First moment $\mathbb{E}_{WR}[I_j] = p$ for $1 \le j \le k$. -/
theorem integral_wrRel {k : ℕ} (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {j : ℕ} (hj1 : 1 ≤ j) (hjk : j ≤ k) :
    ∫ ω, wrRel ω j ∂wrMeasure k p hp0 hp1 = p := by
  let a : Fin k := ⟨j - 1, by omega⟩
  have hcongr :
      (∫ ω, wrRel ω j ∂wrMeasure k p hp0 hp1) =
        ∫ ω, ∏ x ∈ ({a} : Finset (Fin k)), coordInd x ω ∂wrMeasure k p hp0 hp1 := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
    dsimp only
    rw [Finset.prod_singleton, wrRel_eq_coordInd ω hj1 hjk]
  rw [hcongr, integral_prod_coordInd, Finset.card_singleton, pow_one]

/-- Two-point moment $\mathbb{E}_{WR}[I_i I_j] = p^2$ for distinct $1 \le i, j \le k$. -/
theorem integral_wrRel_mul {k : ℕ} (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {i j : ℕ} (hi1 : 1 ≤ i) (hik : i ≤ k) (hj1 : 1 ≤ j) (hjk : j ≤ k) (hij : i ≠ j) :
    ∫ ω, wrRel ω i * wrRel ω j ∂wrMeasure k p hp0 hp1 = p ^ 2 := by
  let a : Fin k := ⟨i - 1, by omega⟩
  let b : Fin k := ⟨j - 1, by omega⟩
  have hab : a ≠ b := by
    intro h
    have := congrArg Fin.val h
    dsimp [a, b] at this
    omega
  have hcongr :
      (∫ ω, wrRel ω i * wrRel ω j ∂wrMeasure k p hp0 hp1) =
        ∫ ω, ∏ x ∈ ({a, b} : Finset (Fin k)), coordInd x ω ∂wrMeasure k p hp0 hp1 := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
    dsimp only
    rw [Finset.prod_pair hab, wrRel_eq_coordInd ω hi1 hik, wrRel_eq_coordInd ω hj1 hjk]
  rw [hcongr, integral_prod_coordInd, Finset.card_pair hab]

/-- Three-point moment $\mathbb{E}_{WR}[I_i I_j I_r] = p^3$ for pairwise distinct
$1 \le i, j, r \le k$. -/
theorem integral_wrRel_mul₃ {k : ℕ} (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {i j r : ℕ} (hi1 : 1 ≤ i) (hik : i ≤ k) (hj1 : 1 ≤ j) (hjk : j ≤ k)
    (hr1 : 1 ≤ r) (hrk : r ≤ k) (hij : i ≠ j) (hir : i ≠ r) (hjr : j ≠ r) :
    ∫ ω, wrRel ω i * wrRel ω j * wrRel ω r ∂wrMeasure k p hp0 hp1 = p ^ 3 := by
  let a : Fin k := ⟨i - 1, by omega⟩
  let b : Fin k := ⟨j - 1, by omega⟩
  let c : Fin k := ⟨r - 1, by omega⟩
  have hab : a ≠ b := fun h ↦ by have := congrArg Fin.val h; dsimp [a, b] at this; omega
  have hac : a ≠ c := fun h ↦ by have := congrArg Fin.val h; dsimp [a, c] at this; omega
  have hbc : b ≠ c := fun h ↦ by have := congrArg Fin.val h; dsimp [b, c] at this; omega
  have ha : a ∉ ({b, c} : Finset (Fin k)) := by simp [hab, hac]
  let S : Finset (Fin k) := insert a {b, c}
  have hcongr :
      (∫ ω, wrRel ω i * wrRel ω j * wrRel ω r ∂wrMeasure k p hp0 hp1) =
        ∫ ω, ∏ x ∈ S, coordInd x ω ∂wrMeasure k p hp0 hp1 := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
    dsimp only [S]
    rw [Finset.prod_insert ha, Finset.prod_pair hbc, wrRel_eq_coordInd ω hi1 hik,
      wrRel_eq_coordInd ω hj1 hjk, wrRel_eq_coordInd ω hr1 hrk, mul_assoc]
  have hcard : S.card = 3 := by
    dsimp [S]
    rw [Finset.card_insert_of_notMem ha, Finset.card_pair hbc]
  rw [hcongr, integral_prod_coordInd, hcard]

/-- Four-point moment $\mathbb{E}_{WR}[I_i I_j I_r I_l] = p^4$ for pairwise distinct
$1 \le i, j, r, l \le k$. -/
theorem integral_wrRel_mul₄ {k : ℕ} (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {i j r l : ℕ} (hi1 : 1 ≤ i) (hik : i ≤ k) (hj1 : 1 ≤ j) (hjk : j ≤ k)
    (hr1 : 1 ≤ r) (hrk : r ≤ k) (hl1 : 1 ≤ l) (hlk : l ≤ k)
    (hij : i ≠ j) (hir : i ≠ r) (hil : i ≠ l) (hjr : j ≠ r) (hjl : j ≠ l) (hrl : r ≠ l) :
    ∫ ω, wrRel ω i * wrRel ω j * wrRel ω r * wrRel ω l ∂wrMeasure k p hp0 hp1 = p ^ 4 := by
  let a : Fin k := ⟨i - 1, by omega⟩
  let b : Fin k := ⟨j - 1, by omega⟩
  let c : Fin k := ⟨r - 1, by omega⟩
  let d : Fin k := ⟨l - 1, by omega⟩
  have hab : a ≠ b := fun h ↦ by have := congrArg Fin.val h; dsimp [a, b] at this; omega
  have hac : a ≠ c := fun h ↦ by have := congrArg Fin.val h; dsimp [a, c] at this; omega
  have had : a ≠ d := fun h ↦ by have := congrArg Fin.val h; dsimp [a, d] at this; omega
  have hbc : b ≠ c := fun h ↦ by have := congrArg Fin.val h; dsimp [b, c] at this; omega
  have hbd : b ≠ d := fun h ↦ by have := congrArg Fin.val h; dsimp [b, d] at this; omega
  have hcd : c ≠ d := fun h ↦ by have := congrArg Fin.val h; dsimp [c, d] at this; omega
  have hb : b ∉ ({c, d} : Finset (Fin k)) := by simp [hbc, hbd]
  have ha : a ∉ insert b ({c, d} : Finset (Fin k)) := by simp [hab, hac, had]
  let S : Finset (Fin k) := insert a (insert b {c, d})
  have hcongr :
      (∫ ω, wrRel ω i * wrRel ω j * wrRel ω r * wrRel ω l ∂wrMeasure k p hp0 hp1) =
        ∫ ω, ∏ x ∈ S, coordInd x ω ∂wrMeasure k p hp0 hp1 := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
    dsimp only [S]
    rw [Finset.prod_insert ha, Finset.prod_insert hb, Finset.prod_pair hcd,
      wrRel_eq_coordInd ω hi1 hik, wrRel_eq_coordInd ω hj1 hjk,
      wrRel_eq_coordInd ω hr1 hrk, wrRel_eq_coordInd ω hl1 hlk]
    ring
  have hcard : S.card = 4 := by
    dsimp [S]
    rw [Finset.card_insert_of_notMem ha, Finset.card_insert_of_notMem hb, Finset.card_pair hcd]
  rw [hcongr, integral_prod_coordInd, hcard]

private lemma integrable_wr {k : ℕ} (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (f : (Fin k → Bool) → ℝ) :
    Integrable f (wrMeasure k p hp0 hp1) :=
  Integrable.of_finite

private lemma memLp_wr {k : ℕ} (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (f : (Fin k → Bool) → ℝ) :
    MemLp f 2 (wrMeasure k p hp0 hp1) :=
  MemLp.of_discrete

/-- Expected precision at position `i` (`1 ≤ i ≤ k`) under sampling with replacement:
$\mathbb{E}_{WR}[P@i] = p$. -/
theorem integral_precisionAt_wr {k : ℕ} (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {i : ℕ} (hi1 : 1 ≤ i) (hik : i ≤ k) :
    ∫ ω, precisionAt (wrRel ω) i ∂wrMeasure k p hp0 hp1 = p := by
  have hcongr :
      (∫ ω, precisionAt (wrRel ω) i ∂wrMeasure k p hp0 hp1) =
        ∫ ω, (1 / (i : ℝ)) * ∑ j ∈ Finset.Icc 1 i, wrRel ω j ∂wrMeasure k p hp0 hp1 := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
    dsimp only
    rw [precisionAt_def, one_div_mul_eq_div]
  rw [hcongr, integral_const_mul,
    integral_finsetSum _ fun _ _ ↦ integrable_wr p hp0 hp1 _]
  have hsum : (∑ j ∈ Finset.Icc 1 i, ∫ ω, wrRel ω j ∂wrMeasure k p hp0 hp1) = (i : ℝ) * p := by
    have hterm : ∀ j ∈ Finset.Icc 1 i, ∫ ω, wrRel ω j ∂wrMeasure k p hp0 hp1 = p := by
      intro j hj
      rw [Finset.mem_Icc] at hj
      exact integral_wrRel p hp0 hp1 hj.1 (by omega)
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
    have hcard : i + 1 - 1 = i := by omega
    rw [hcard]
  rw [hsum]
  have hi0 : (i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp

private lemma wrTerm_eq {k : ℕ} (ω : Fin k → Bool) {i : ℕ} (hi1 : 1 ≤ i) :
    precisionAt (wrRel ω) i * wrRel ω i =
      (1 / (i : ℝ)) * wrRel ω i * (1 + ∑ j ∈ Finset.Icc 1 (i - 1), wrRel ω j) := by
  have hsplit : Finset.Icc 1 i = insert i (Finset.Icc 1 (i - 1)) := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have hnm : i ∉ Finset.Icc 1 (i - 1) := by simp; omega
  rw [precisionAt_def, hsplit, Finset.sum_insert hnm, div_eq_mul_inv, one_div]
  linear_combination ((i : ℝ)⁻¹) * wrRel_sq ω i

private lemma integral_wrRel_mul_one_add_sum {k : ℕ} (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {i : ℕ} (hi1 : 1 ≤ i) (hik : i ≤ k) :
    ∫ ω, wrRel ω i * (1 + ∑ j ∈ Finset.Icc 1 (i - 1), wrRel ω j) ∂wrMeasure k p hp0 hp1 =
      p * (1 + ((i : ℝ) - 1) * p) := by
  have hexp :
      (∫ ω, wrRel ω i * (1 + ∑ j ∈ Finset.Icc 1 (i - 1), wrRel ω j) ∂wrMeasure k p hp0 hp1) =
        ∫ ω, (wrRel ω i + ∑ j ∈ Finset.Icc 1 (i - 1), wrRel ω i * wrRel ω j)
          ∂wrMeasure k p hp0 hp1 := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
    dsimp only
    rw [mul_add, mul_one, Finset.mul_sum]
  rw [hexp, integral_add (integrable_wr p hp0 hp1 _) (integrable_wr p hp0 hp1 _),
    integral_wrRel p hp0 hp1 hi1 hik,
    integral_finsetSum _ fun _ _ ↦ integrable_wr p hp0 hp1 _]
  have hsum :
      (∑ j ∈ Finset.Icc 1 (i - 1), ∫ ω, wrRel ω i * wrRel ω j ∂wrMeasure k p hp0 hp1) =
        ((i : ℝ) - 1) * p ^ 2 := by
    have hterm : ∀ j ∈ Finset.Icc 1 (i - 1),
        ∫ ω, wrRel ω i * wrRel ω j ∂wrMeasure k p hp0 hp1 = p ^ 2 := by
      intro j hj
      rw [Finset.mem_Icc] at hj
      exact integral_wrRel_mul p hp0 hp1 hi1 hik hj.1 (by omega) (by omega)
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
    have hcard : i - 1 + 1 - 1 = i - 1 := by omega
    rw [hcard, Nat.cast_sub hi1, Nat.cast_one]
  rw [hsum]
  ring

/-- Expected $i$-th summand $\mathbb{E}_{WR}[P@i \cdot I_i]$ in Theorem 4.1 (`th1wr`). -/
theorem integral_wrTerm {k : ℕ} (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {i : ℕ} (hi1 : 1 ≤ i) (hik : i ≤ k) :
    ∫ ω, precisionAt (wrRel ω) i * wrRel ω i ∂wrMeasure k p hp0 hp1 =
      p * (p + (1 - p) * (1 / (i : ℝ))) := by
  have hcongr :
      (∫ ω, precisionAt (wrRel ω) i * wrRel ω i ∂wrMeasure k p hp0 hp1) =
        ∫ ω, (1 / (i : ℝ)) * (wrRel ω i * (1 + ∑ j ∈ Finset.Icc 1 (i - 1), wrRel ω j))
          ∂wrMeasure k p hp0 hp1 := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
    dsimp only
    rw [wrTerm_eq ω hi1, mul_assoc]
  rw [hcongr, integral_const_mul, integral_wrRel_mul_one_add_sum p hp0 hp1 hi1 hik]
  have hi0 : (i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp
  ring

/-- Theorem 4.1 (`th1wr`, `eq5`): expected Average Precision at cutoff $k \ge 1$ under
sampling with replacement,
$\mathbb{E}_{WR}[AP@k] = p\left(p + (1 - p)\frac{1}{k} H_k\right)$. -/
theorem integral_averagePrecisionAt_wr {k : ℕ} (hk : 1 ≤ k) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∫ ω, averagePrecisionAt (wrRel ω) k ∂wrMeasure k p hp0 hp1 = expectedAPWr k p := by
  have hcongr :
      (∫ ω, averagePrecisionAt (wrRel ω) k ∂wrMeasure k p hp0 hp1) =
        ∫ ω, (1 / (k : ℝ)) * ∑ i ∈ Finset.Icc 1 k, precisionAt (wrRel ω) i * wrRel ω i
          ∂wrMeasure k p hp0 hp1 := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
    dsimp only
    rw [averagePrecisionAt_def]
  rw [hcongr, integral_const_mul,
    integral_finsetSum _ fun _ _ ↦ integrable_wr p hp0 hp1 _]
  have hterm : ∀ i ∈ Finset.Icc 1 k,
      ∫ ω, precisionAt (wrRel ω) i * wrRel ω i ∂wrMeasure k p hp0 hp1 =
        p ^ 2 + p * (1 - p) * (1 / (i : ℝ)) := by
    intro i hi
    rw [Finset.mem_Icc] at hi
    rw [integral_wrTerm p hp0 hp1 hi.1 hi.2]
    ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc,
    nsmul_eq_mul, ← Finset.mul_sum, ← harmonic_cast_real, expectedAPWr_def]
  have hcard : k + 1 - 1 = k := by omega
  rw [hcard]
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp

/-- Theorem 4.1 (`th1wr`, `eq5`): Mean Average Precision $MAP_{WR}@k$ across a nonempty finite
user set $U$ under homogeneous online $\mathrm{Bernoulli}(p)$ relevance equals
`expectedAPWr k p`. -/
theorem mean_integral_averagePrecisionAt_wr {ι : Type*} {U : Finset ι} (hU : U.Nonempty)
    {k : ℕ} (hk : 1 ≤ k) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    meanAveragePrecisionAt U (fun _ ↦ ∫ ω, averagePrecisionAt (wrRel ω) k ∂wrMeasure k p hp0 hp1) =
      expectedAPWr k p := by
  rw [meanAveragePrecisionAt_def, Finset.sum_const, nsmul_eq_mul,
    integral_averagePrecisionAt_wr hk p hp0 hp1]
  have hcard : (U.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr hU)
  field_simp

private lemma one_add_sum_wrRel_sq {k : ℕ} (ω : Fin k → Bool) (m : ℕ) :
    (1 + ∑ j ∈ Finset.Icc 1 m, wrRel ω j) ^ 2 =
      1 + 3 * (∑ j ∈ Finset.Icc 1 m, wrRel ω j) +
        2 * ∑ j ∈ Finset.Icc 1 (m - 1), ∑ r ∈ Finset.Icc (j + 1) m,
          wrRel ω j * wrRel ω r := by
  have hsq := sum_sq_Icc_eq_diag_add_two_sum_lt m (wrRel ω)
  have hdiag : (∑ j ∈ Finset.Icc 1 m, wrRel ω j ^ 2) = ∑ j ∈ Finset.Icc 1 m, wrRel ω j :=
    Finset.sum_congr rfl fun j _ ↦ wrRel_sq ω j
  rw [hdiag] at hsq
  linear_combination hsq

private lemma sum_Icc_Icc_one (m : ℕ) :
    (∑ j ∈ Finset.Icc 1 (m - 1), ∑ _r ∈ Finset.Icc (j + 1) m, (1 : ℝ)) =
      (1 / 2 : ℝ) * (m : ℝ) * ((m : ℝ) - 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    cases m with
    | zero => simp
    | succ n =>
      have hsplit : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
        ext x
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      have hnm : n + 1 ∉ Finset.Icc 1 n := by simp
      have hterm : ∀ j ∈ Finset.Icc 1 n,
          (∑ _r ∈ Finset.Icc (j + 1) (n + 2), (1 : ℝ)) =
            (∑ _r ∈ Finset.Icc (j + 1) (n + 1), (1 : ℝ)) + 1 := by
        intro j hj
        rw [Finset.mem_Icc] at hj
        simp only [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, mul_one]
        have h1 : n + 2 + 1 - (j + 1) = (n + 1 + 1 - (j + 1)) + 1 := by omega
        rw [h1, Nat.cast_add, Nat.cast_one]
      simp only [Nat.add_sub_cancel] at ih ⊢
      rw [hsplit, Finset.sum_insert hnm, Finset.sum_congr rfl hterm,
        Finset.sum_add_distrib, ih]
      simp only [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, mul_one]
      have h0 : n + 2 + 1 - (n + 1 + 1) = 1 := by omega
      have hcard : n + 1 - 1 = n := by omega
      rw [h0, hcard]
      push_cast
      ring

private lemma integral_wrRel_mul_one_add_sum_sq {k : ℕ} (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {i : ℕ} (hi1 : 1 ≤ i) (hik : i ≤ k) :
    ∫ ω, wrRel ω i * (1 + ∑ j ∈ Finset.Icc 1 (i - 1), wrRel ω j) ^ 2 ∂wrMeasure k p hp0 hp1 =
      p * (1 + 3 * ((i : ℝ) - 1) * p + ((i : ℝ) - 1) * ((i : ℝ) - 2) * p ^ 2) := by
  have hexp :
      (∫ ω, wrRel ω i * (1 + ∑ j ∈ Finset.Icc 1 (i - 1), wrRel ω j) ^ 2 ∂wrMeasure k p hp0 hp1) =
        ∫ ω, (wrRel ω i +
            3 * ∑ j ∈ Finset.Icc 1 (i - 1), wrRel ω i * wrRel ω j +
            2 * ∑ j ∈ Finset.Icc 1 (i - 1 - 1), ∑ r ∈ Finset.Icc (j + 1) (i - 1),
              wrRel ω i * wrRel ω j * wrRel ω r) ∂wrMeasure k p hp0 hp1 := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
    dsimp only
    rw [one_add_sum_wrRel_sq]
    simp only [mul_add, Finset.mul_sum, mul_one, mul_left_comm, mul_assoc]
  rw [hexp,
    integral_add (integrable_wr p hp0 hp1 _) (integrable_wr p hp0 hp1 _),
    integral_add (integrable_wr p hp0 hp1 _) (integrable_wr p hp0 hp1 _),
    integral_wrRel p hp0 hp1 hi1 hik,
    integral_const_mul,
    integral_finsetSum _ fun _ _ ↦ integrable_wr p hp0 hp1 _,
    integral_const_mul,
    integral_finsetSum _ fun _ _ ↦ integrable_wr p hp0 hp1 _]
  have hsum1 :
      (∑ j ∈ Finset.Icc 1 (i - 1), ∫ ω, wrRel ω i * wrRel ω j ∂wrMeasure k p hp0 hp1) =
        ((i : ℝ) - 1) * p ^ 2 := by
    have hterm : ∀ j ∈ Finset.Icc 1 (i - 1),
        ∫ ω, wrRel ω i * wrRel ω j ∂wrMeasure k p hp0 hp1 = p ^ 2 := by
      intro j hj
      rw [Finset.mem_Icc] at hj
      exact integral_wrRel_mul p hp0 hp1 hi1 hik hj.1 (by omega) (by omega)
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
    have hcard : i - 1 + 1 - 1 = i - 1 := by omega
    rw [hcard, Nat.cast_sub hi1, Nat.cast_one]
  have hsum2 :
      (∑ j ∈ Finset.Icc 1 (i - 1 - 1),
          ∫ ω, ∑ r ∈ Finset.Icc (j + 1) (i - 1), wrRel ω i * wrRel ω j * wrRel ω r
            ∂wrMeasure k p hp0 hp1) =
        (1 / 2 : ℝ) * ((i : ℝ) - 1) * ((i : ℝ) - 2) * p ^ 3 := by
    have hterm : ∀ j ∈ Finset.Icc 1 (i - 1 - 1),
        (∫ ω, ∑ r ∈ Finset.Icc (j + 1) (i - 1), wrRel ω i * wrRel ω j * wrRel ω r
          ∂wrMeasure k p hp0 hp1) =
        (∑ _r ∈ Finset.Icc (j + 1) (i - 1), (1 : ℝ)) * p ^ 3 := by
      intro j hj
      rw [Finset.mem_Icc] at hj
      rw [integral_finsetSum _ fun _ _ ↦ integrable_wr p hp0 hp1 _]
      have hinner : ∀ r ∈ Finset.Icc (j + 1) (i - 1),
          ∫ ω, wrRel ω i * wrRel ω j * wrRel ω r ∂wrMeasure k p hp0 hp1 = p ^ 3 := by
        intro r hr
        rw [Finset.mem_Icc] at hr
        exact integral_wrRel_mul₃ p hp0 hp1 hi1 hik hj.1 (by omega) (by omega) (by omega)
          (by omega) (by omega) (by omega)
      rw [Finset.sum_congr rfl hinner]
      simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, sum_Icc_Icc_one (i - 1),
      Nat.cast_sub hi1, Nat.cast_one]
    ring
  rw [hsum1, hsum2]
  ring

/-- Theorem 4.2 (`th2wr`), diagonal covariance $c_{ii} = \mathrm{Var}_{WR}(P@i \cdot I_i)$
for $1 \le i \le k$. -/
theorem wrTermCov_diag {k : ℕ} (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {i : ℕ} (hi1 : 1 ≤ i) (hik : i ≤ k) :
    cov[fun ω ↦ precisionAt (wrRel ω) i * wrRel ω i,
        fun ω ↦ precisionAt (wrRel ω) i * wrRel ω i; wrMeasure k p hp0 hp1] =
      p * (1 - p) * (p ^ 2 + p * (3 - 2 * p) * (1 / (i : ℝ)) +
        (1 - 3 * p + p ^ 2) * (1 / (i : ℝ) ^ 2)) := by
  rw [covariance_eq_sub (memLp_wr p hp0 hp1 _) (memLp_wr p hp0 hp1 _)]
  have hsq :
      (∫ ω, (precisionAt (wrRel ω) i * wrRel ω i) * (precisionAt (wrRel ω) i * wrRel ω i)
          ∂wrMeasure k p hp0 hp1) =
        (1 / (i : ℝ) ^ 2) *
          (p * (1 + 3 * ((i : ℝ) - 1) * p + ((i : ℝ) - 1) * ((i : ℝ) - 2) * p ^ 2)) := by
    have hcongr :
        (∫ ω, (precisionAt (wrRel ω) i * wrRel ω i) * (precisionAt (wrRel ω) i * wrRel ω i)
            ∂wrMeasure k p hp0 hp1) =
          ∫ ω, (1 / (i : ℝ) ^ 2) *
              (wrRel ω i * (1 + ∑ j ∈ Finset.Icc 1 (i - 1), wrRel ω j) ^ 2)
            ∂wrMeasure k p hp0 hp1 := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
      dsimp only
      rw [wrTerm_eq ω hi1]
      have hrel := wrRel_sq ω i
      calc ((1 / (i : ℝ)) * wrRel ω i * (1 + ∑ j ∈ Finset.Icc 1 (i - 1), wrRel ω j)) *
              ((1 / (i : ℝ)) * wrRel ω i * (1 + ∑ j ∈ Finset.Icc 1 (i - 1), wrRel ω j))
          _ = (1 / (i : ℝ) ^ 2) * wrRel ω i ^ 2 *
                (1 + ∑ j ∈ Finset.Icc 1 (i - 1), wrRel ω j) ^ 2 := by ring
          _ = (1 / (i : ℝ) ^ 2) *
                (wrRel ω i * (1 + ∑ j ∈ Finset.Icc 1 (i - 1), wrRel ω j) ^ 2) := by
                rw [hrel]; ring
    rw [hcongr, integral_const_mul, integral_wrRel_mul_one_add_sum_sq p hp0 hp1 hi1 hik]
  change (∫ ω, (precisionAt (wrRel ω) i * wrRel ω i) * (precisionAt (wrRel ω) i * wrRel ω i)
      ∂wrMeasure k p hp0 hp1) -
    (∫ ω, precisionAt (wrRel ω) i * wrRel ω i ∂wrMeasure k p hp0 hp1) *
      (∫ ω, precisionAt (wrRel ω) i * wrRel ω i ∂wrMeasure k p hp0 hp1) = _
  rw [hsq, integral_wrTerm p hp0 hp1 hi1 hik]
  have hi0 : (i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp
  ring

private lemma wrTerm_mul_wrTerm_eq {k : ℕ} (ω : Fin k → Bool) {i l : ℕ}
    (hi1 : 1 ≤ i) (hil : i < l) :
    (precisionAt (wrRel ω) i * wrRel ω i) * (precisionAt (wrRel ω) l * wrRel ω l) =
      (1 / ((i : ℝ) * (l : ℝ))) *
        (wrRel ω i * wrRel ω l * (1 + ∑ j ∈ Finset.Icc 1 (i - 1), wrRel ω j) ^ 2 +
          wrRel ω i * wrRel ω l * (1 + ∑ j ∈ Finset.Icc 1 (i - 1), wrRel ω j) +
          wrRel ω i * wrRel ω l * (1 + ∑ j ∈ Finset.Icc 1 (i - 1), wrRel ω j) *
            ∑ r ∈ Finset.Icc (i + 1) (l - 1), wrRel ω r) := by
  have hsplit :
      Finset.Icc 1 (l - 1) =
        insert i (Finset.Icc 1 (i - 1) ∪ Finset.Icc (i + 1) (l - 1)) := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_union]
    omega
  have hdisj : Disjoint (Finset.Icc 1 (i - 1)) (Finset.Icc (i + 1) (l - 1)) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rw [Finset.mem_Icc] at hx1 hx2
    omega
  have hnm : i ∉ Finset.Icc 1 (i - 1) ∪ Finset.Icc (i + 1) (l - 1) := by
    simp only [Finset.mem_union, Finset.mem_Icc]
    omega
  have hsuml :
      (1 + ∑ r ∈ Finset.Icc 1 (l - 1), wrRel ω r) =
        (1 + ∑ r ∈ Finset.Icc 1 (i - 1), wrRel ω r) + wrRel ω i +
          ∑ r ∈ Finset.Icc (i + 1) (l - 1), wrRel ω r := by
    rw [hsplit, Finset.sum_insert hnm, Finset.sum_union hdisj]
    ring
  rw [wrTerm_eq ω hi1, wrTerm_eq ω (by omega : 1 ≤ l), hsuml]
  have hrel := wrRel_sq ω i
  set S₁ := ∑ j ∈ Finset.Icc 1 (i - 1), wrRel ω j
  set S₂ := ∑ r ∈ Finset.Icc (i + 1) (l - 1), wrRel ω r
  calc ((1 / (i : ℝ)) * wrRel ω i * (1 + S₁)) *
          ((1 / (l : ℝ)) * wrRel ω l * ((1 + S₁) + wrRel ω i + S₂))
      _ = (1 / ((i : ℝ) * (l : ℝ))) *
            (wrRel ω i * wrRel ω l * (1 + S₁) ^ 2 +
              wrRel ω i ^ 2 * wrRel ω l * (1 + S₁) +
              wrRel ω i * wrRel ω l * (1 + S₁) * S₂) := by ring
      _ = (1 / ((i : ℝ) * (l : ℝ))) *
            (wrRel ω i * wrRel ω l * (1 + S₁) ^ 2 +
              wrRel ω i * wrRel ω l * (1 + S₁) +
              wrRel ω i * wrRel ω l * (1 + S₁) * S₂) := by rw [hrel]

private lemma integral_wrTerm_mul_part1 {k : ℕ} (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {i l : ℕ} (hi1 : 1 ≤ i) (hil : i < l) (hlk : l ≤ k) :
    ∫ ω, wrRel ω i * wrRel ω l * (1 + ∑ j ∈ Finset.Icc 1 (i - 1), wrRel ω j) ^ 2
        ∂wrMeasure k p hp0 hp1 =
      p ^ 2 * (1 + 3 * ((i : ℝ) - 1) * p + ((i : ℝ) - 1) * ((i : ℝ) - 2) * p ^ 2) := by
  have hexp :
      (∫ ω, wrRel ω i * wrRel ω l * (1 + ∑ j ∈ Finset.Icc 1 (i - 1), wrRel ω j) ^ 2
          ∂wrMeasure k p hp0 hp1) =
        ∫ ω, (wrRel ω i * wrRel ω l +
            3 * ∑ j ∈ Finset.Icc 1 (i - 1), wrRel ω i * wrRel ω l * wrRel ω j +
            2 * ∑ j ∈ Finset.Icc 1 (i - 1 - 1), ∑ r ∈ Finset.Icc (j + 1) (i - 1),
              wrRel ω i * wrRel ω l * wrRel ω j * wrRel ω r) ∂wrMeasure k p hp0 hp1 := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
    dsimp only
    rw [one_add_sum_wrRel_sq]
    simp only [mul_add, Finset.mul_sum, mul_one, mul_left_comm, mul_assoc]
  rw [hexp,
    integral_add (integrable_wr p hp0 hp1 _) (integrable_wr p hp0 hp1 _),
    integral_add (integrable_wr p hp0 hp1 _) (integrable_wr p hp0 hp1 _),
    integral_wrRel_mul p hp0 hp1 hi1 (by omega) (by omega) hlk (by omega),
    integral_const_mul,
    integral_finsetSum _ fun _ _ ↦ integrable_wr p hp0 hp1 _,
    integral_const_mul,
    integral_finsetSum _ fun _ _ ↦ integrable_wr p hp0 hp1 _]
  have hsum1 :
      (∑ j ∈ Finset.Icc 1 (i - 1),
          ∫ ω, wrRel ω i * wrRel ω l * wrRel ω j ∂wrMeasure k p hp0 hp1) =
        ((i : ℝ) - 1) * p ^ 3 := by
    have hterm : ∀ j ∈ Finset.Icc 1 (i - 1),
        ∫ ω, wrRel ω i * wrRel ω l * wrRel ω j ∂wrMeasure k p hp0 hp1 = p ^ 3 := by
      intro j hj
      rw [Finset.mem_Icc] at hj
      exact integral_wrRel_mul₃ p hp0 hp1 hi1 (by omega) (by omega) hlk hj.1 (by omega)
        (by omega) (by omega) (by omega)
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
    have hcard : i - 1 + 1 - 1 = i - 1 := by omega
    rw [hcard, Nat.cast_sub hi1, Nat.cast_one]
  have hsum2 :
      (∑ j ∈ Finset.Icc 1 (i - 1 - 1),
          ∫ ω, ∑ r ∈ Finset.Icc (j + 1) (i - 1),
            wrRel ω i * wrRel ω l * wrRel ω j * wrRel ω r ∂wrMeasure k p hp0 hp1) =
        (1 / 2 : ℝ) * ((i : ℝ) - 1) * ((i : ℝ) - 2) * p ^ 4 := by
    have hterm : ∀ j ∈ Finset.Icc 1 (i - 1 - 1),
        (∫ ω, ∑ r ∈ Finset.Icc (j + 1) (i - 1),
            wrRel ω i * wrRel ω l * wrRel ω j * wrRel ω r ∂wrMeasure k p hp0 hp1) =
          (∑ _r ∈ Finset.Icc (j + 1) (i - 1), (1 : ℝ)) * p ^ 4 := by
      intro j hj
      rw [Finset.mem_Icc] at hj
      rw [integral_finsetSum _ fun _ _ ↦ integrable_wr p hp0 hp1 _]
      have hinner : ∀ r ∈ Finset.Icc (j + 1) (i - 1),
          ∫ ω, wrRel ω i * wrRel ω l * wrRel ω j * wrRel ω r ∂wrMeasure k p hp0 hp1 = p ^ 4 := by
        intro r hr
        rw [Finset.mem_Icc] at hr
        exact integral_wrRel_mul₄ p hp0 hp1 hi1 (by omega) (by omega) hlk hj.1 (by omega)
          (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      rw [Finset.sum_congr rfl hinner]
      simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, sum_Icc_Icc_one (i - 1),
      Nat.cast_sub hi1, Nat.cast_one]
    ring
  rw [hsum1, hsum2]
  ring

private lemma integral_wrTerm_mul_part2 {k : ℕ} (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {i l : ℕ} (hi1 : 1 ≤ i) (hil : i < l) (hlk : l ≤ k) :
    ∫ ω, wrRel ω i * wrRel ω l * (1 + ∑ j ∈ Finset.Icc 1 (i - 1), wrRel ω j)
        ∂wrMeasure k p hp0 hp1 =
      p ^ 2 * (1 + ((i : ℝ) - 1) * p) := by
  have hexp :
      (∫ ω, wrRel ω i * wrRel ω l * (1 + ∑ j ∈ Finset.Icc 1 (i - 1), wrRel ω j)
          ∂wrMeasure k p hp0 hp1) =
        ∫ ω, (wrRel ω i * wrRel ω l +
            ∑ j ∈ Finset.Icc 1 (i - 1), wrRel ω i * wrRel ω l * wrRel ω j)
          ∂wrMeasure k p hp0 hp1 := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
    dsimp only
    rw [mul_add, mul_one, Finset.mul_sum]
  rw [hexp, integral_add (integrable_wr p hp0 hp1 _) (integrable_wr p hp0 hp1 _),
    integral_wrRel_mul p hp0 hp1 hi1 (by omega) (by omega) hlk (by omega),
    integral_finsetSum _ fun _ _ ↦ integrable_wr p hp0 hp1 _]
  have hsum :
      (∑ j ∈ Finset.Icc 1 (i - 1),
          ∫ ω, wrRel ω i * wrRel ω l * wrRel ω j ∂wrMeasure k p hp0 hp1) =
        ((i : ℝ) - 1) * p ^ 3 := by
    have hterm : ∀ j ∈ Finset.Icc 1 (i - 1),
        ∫ ω, wrRel ω i * wrRel ω l * wrRel ω j ∂wrMeasure k p hp0 hp1 = p ^ 3 := by
      intro j hj
      rw [Finset.mem_Icc] at hj
      exact integral_wrRel_mul₃ p hp0 hp1 hi1 (by omega) (by omega) hlk hj.1 (by omega)
        (by omega) (by omega) (by omega)
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
    have hcard : i - 1 + 1 - 1 = i - 1 := by omega
    rw [hcard, Nat.cast_sub hi1, Nat.cast_one]
  rw [hsum]
  ring

private lemma integral_wrTerm_mul_part3 {k : ℕ} (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {i l : ℕ} (hi1 : 1 ≤ i) (hil : i < l) (hlk : l ≤ k) :
    ∫ ω, wrRel ω i * wrRel ω l * (1 + ∑ j ∈ Finset.Icc 1 (i - 1), wrRel ω j) *
          ∑ r ∈ Finset.Icc (i + 1) (l - 1), wrRel ω r ∂wrMeasure k p hp0 hp1 =
      p ^ 2 * (1 + ((i : ℝ) - 1) * p) * (((l : ℝ) - 1 - (i : ℝ)) * p) := by
  have hexp :
      (∫ ω, wrRel ω i * wrRel ω l * (1 + ∑ j ∈ Finset.Icc 1 (i - 1), wrRel ω j) *
            ∑ r ∈ Finset.Icc (i + 1) (l - 1), wrRel ω r ∂wrMeasure k p hp0 hp1) =
        ∫ ω, ((∑ r ∈ Finset.Icc (i + 1) (l - 1), wrRel ω i * wrRel ω l * wrRel ω r) +
            ∑ j ∈ Finset.Icc 1 (i - 1), ∑ r ∈ Finset.Icc (i + 1) (l - 1),
              wrRel ω i * wrRel ω l * wrRel ω j * wrRel ω r) ∂wrMeasure k p hp0 hp1 := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
    dsimp only
    simp only [mul_add, add_mul, Finset.mul_sum, Finset.sum_mul, Finset.sum_add_distrib, mul_one]
    congr 1
    rw [Finset.sum_comm]
  rw [hexp, integral_add (integrable_wr p hp0 hp1 _) (integrable_wr p hp0 hp1 _),
    integral_finsetSum _ fun _ _ ↦ integrable_wr p hp0 hp1 _,
    integral_finsetSum _ fun _ _ ↦ integrable_wr p hp0 hp1 _]
  have hsum1 :
      (∑ r ∈ Finset.Icc (i + 1) (l - 1),
          ∫ ω, wrRel ω i * wrRel ω l * wrRel ω r ∂wrMeasure k p hp0 hp1) =
        ((l : ℝ) - 1 - (i : ℝ)) * p ^ 3 := by
    have hterm : ∀ r ∈ Finset.Icc (i + 1) (l - 1),
        ∫ ω, wrRel ω i * wrRel ω l * wrRel ω r ∂wrMeasure k p hp0 hp1 = p ^ 3 := by
      intro r hr
      rw [Finset.mem_Icc] at hr
      exact integral_wrRel_mul₃ p hp0 hp1 hi1 (by omega) (by omega) hlk (by omega) (by omega)
        (by omega) (by omega) (by omega)
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
    have hcard : l - 1 + 1 - (i + 1) = (l - 1) - i := by omega
    rw [hcard, Nat.cast_sub (by omega : i ≤ l - 1), Nat.cast_sub (by omega : 1 ≤ l), Nat.cast_one]
  have hsum2 :
      (∑ j ∈ Finset.Icc 1 (i - 1),
          ∫ ω, ∑ r ∈ Finset.Icc (i + 1) (l - 1),
            wrRel ω i * wrRel ω l * wrRel ω j * wrRel ω r ∂wrMeasure k p hp0 hp1) =
        ((i : ℝ) - 1) * ((l : ℝ) - 1 - (i : ℝ)) * p ^ 4 := by
    have hterm : ∀ j ∈ Finset.Icc 1 (i - 1),
        (∫ ω, ∑ r ∈ Finset.Icc (i + 1) (l - 1),
            wrRel ω i * wrRel ω l * wrRel ω j * wrRel ω r ∂wrMeasure k p hp0 hp1) =
          ((l : ℝ) - 1 - (i : ℝ)) * p ^ 4 := by
      intro j hj
      rw [Finset.mem_Icc] at hj
      rw [integral_finsetSum _ fun _ _ ↦ integrable_wr p hp0 hp1 _]
      have hinner : ∀ r ∈ Finset.Icc (i + 1) (l - 1),
          ∫ ω, wrRel ω i * wrRel ω l * wrRel ω j * wrRel ω r ∂wrMeasure k p hp0 hp1 = p ^ 4 := by
        intro r hr
        rw [Finset.mem_Icc] at hr
        exact integral_wrRel_mul₄ p hp0 hp1 hi1 (by omega) (by omega) hlk hj.1 (by omega)
          (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      rw [Finset.sum_congr rfl hinner, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
      have hcard : l - 1 + 1 - (i + 1) = (l - 1) - i := by omega
      rw [hcard, Nat.cast_sub (by omega : i ≤ l - 1), Nat.cast_sub (by omega : 1 ≤ l), Nat.cast_one]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
    have hcard : i - 1 + 1 - 1 = i - 1 := by omega
    rw [hcard, Nat.cast_sub hi1, Nat.cast_one]
    ring
  rw [hsum1, hsum2]
  ring

/-- Theorem 4.2 (`th2wr`), off-diagonal covariance
$c_{il} = \mathrm{cov}_{WR}(P@i \cdot I_i, P@l \cdot I_l)$ for $1 \le i < l \le k$. -/
theorem wrTermCov_offDiag {k : ℕ} (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {i l : ℕ} (hi1 : 1 ≤ i) (hil : i < l) (hlk : l ≤ k) :
    cov[fun ω ↦ precisionAt (wrRel ω) i * wrRel ω i,
        fun ω ↦ precisionAt (wrRel ω) l * wrRel ω l; wrMeasure k p hp0 hp1] =
      (1 / (l : ℝ)) * p ^ 2 * (1 - p) * ((1 - 2 * p) * (1 / (i : ℝ)) + 2 * p) := by
  rw [covariance_eq_sub (memLp_wr p hp0 hp1 _) (memLp_wr p hp0 hp1 _)]
  have hprod :
      (∫ ω, (precisionAt (wrRel ω) i * wrRel ω i) * (precisionAt (wrRel ω) l * wrRel ω l)
          ∂wrMeasure k p hp0 hp1) =
        (1 / ((i : ℝ) * (l : ℝ))) *
          (p ^ 2 * (1 + 3 * ((i : ℝ) - 1) * p + ((i : ℝ) - 1) * ((i : ℝ) - 2) * p ^ 2) +
            p ^ 2 * (1 + ((i : ℝ) - 1) * p) +
            p ^ 2 * (1 + ((i : ℝ) - 1) * p) * (((l : ℝ) - 1 - (i : ℝ)) * p)) := by
    have hcongr :
        (∫ ω, (precisionAt (wrRel ω) i * wrRel ω i) * (precisionAt (wrRel ω) l * wrRel ω l)
            ∂wrMeasure k p hp0 hp1) =
          ∫ ω, (1 / ((i : ℝ) * (l : ℝ))) *
              (wrRel ω i * wrRel ω l * (1 + ∑ j ∈ Finset.Icc 1 (i - 1), wrRel ω j) ^ 2 +
                wrRel ω i * wrRel ω l * (1 + ∑ j ∈ Finset.Icc 1 (i - 1), wrRel ω j) +
                wrRel ω i * wrRel ω l * (1 + ∑ j ∈ Finset.Icc 1 (i - 1), wrRel ω j) *
                  ∑ r ∈ Finset.Icc (i + 1) (l - 1), wrRel ω r)
            ∂wrMeasure k p hp0 hp1 := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
      dsimp only
      exact wrTerm_mul_wrTerm_eq ω hi1 hil
    rw [hcongr, integral_const_mul,
      integral_add (integrable_wr p hp0 hp1 _) (integrable_wr p hp0 hp1 _),
      integral_add (integrable_wr p hp0 hp1 _) (integrable_wr p hp0 hp1 _),
      integral_wrTerm_mul_part1 p hp0 hp1 hi1 hil hlk,
      integral_wrTerm_mul_part2 p hp0 hp1 hi1 hil hlk,
      integral_wrTerm_mul_part3 p hp0 hp1 hi1 hil hlk]
  change (∫ ω, (precisionAt (wrRel ω) i * wrRel ω i) * (precisionAt (wrRel ω) l * wrRel ω l)
      ∂wrMeasure k p hp0 hp1) -
    (∫ ω, precisionAt (wrRel ω) i * wrRel ω i ∂wrMeasure k p hp0 hp1) *
      (∫ ω, precisionAt (wrRel ω) l * wrRel ω l ∂wrMeasure k p hp0 hp1) = _
  rw [hprod, integral_wrTerm p hp0 hp1 hi1 (by omega),
    integral_wrTerm p hp0 hp1 (by omega) hlk]
  have hi0 : (i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hl0 : (l : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp
  ring

/-- Theorem 4.2 (`th2wr`): closed-form variance $\mathrm{Var}_{WR}(AP@k)$ under sampling with
replacement for $k \ge 1$. -/
theorem variance_averagePrecisionAt_wr {k : ℕ} (hk : 1 ≤ k) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    variance (fun ω ↦ averagePrecisionAt (wrRel ω) k) (wrMeasure k p hp0 hp1) =
      varianceAPWr k p := by
  let Y : ℕ → (Fin k → Bool) → ℝ := fun i ω ↦ precisionAt (wrRel ω) i * wrRel ω i
  have hfun : (fun ω ↦ averagePrecisionAt (wrRel ω) k) =
      (1 / (k : ℝ)) • ∑ i ∈ Finset.Icc 1 k, Y i := by
    ext ω
    simp [Y, averagePrecisionAt_def, smul_eq_mul]
  rw [hfun, variance_smul,
    variance_sum' fun _ _ ↦ memLp_wr p hp0 hp1 _,
    sum_sum_Icc_of_symm k (fun i l ↦ cov[Y i, Y l; wrMeasure k p hp0 hp1])
      (fun i l ↦ covariance_comm _ _)]
  have hdiag :
      (∑ i ∈ Finset.Icc 1 k, cov[Y i, Y i; wrMeasure k p hp0 hp1]) =
        p * (1 - p) * ((k : ℝ) * p ^ 2 + p * (3 - 2 * p) * (harmonic k : ℝ) +
          (1 - 3 * p + p ^ 2) * (harmonicSecond k : ℝ)) := by
    have hterm : ∀ i ∈ Finset.Icc 1 k,
        cov[Y i, Y i; wrMeasure k p hp0 hp1] =
          p * (1 - p) * p ^ 2 + p * (1 - p) * p * (3 - 2 * p) * (1 / (i : ℝ)) +
            p * (1 - p) * (1 - 3 * p + p ^ 2) * (1 / (i : ℝ) ^ 2) := by
      intro i hi
      rw [Finset.mem_Icc] at hi
      dsimp [Y]
      rw [wrTermCov_diag p hp0 hp1 hi.1 hi.2]
      ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_add_distrib,
      Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.mul_sum,
      ← harmonic_cast_real, ← harmonicSecond_cast_real]
    have hcard : k + 1 - 1 = k := by omega
    rw [hcard]
    ring
  have hoff :
      (∑ i ∈ Finset.Icc 1 (k - 1), ∑ l ∈ Finset.Icc (i + 1) k,
          cov[Y i, Y l; wrMeasure k p hp0 hp1]) =
        p ^ 2 * (1 - p) * ((1 - 2 * p) * ((1 / 2 : ℝ) * ((harmonic k : ℝ) ^ 2 -
          (harmonicSecond k : ℝ))) + 2 * p * ((k : ℝ) - (harmonic k : ℝ))) := by
    have hterm : ∀ i ∈ Finset.Icc 1 (k - 1),
        (∑ l ∈ Finset.Icc (i + 1) k, cov[Y i, Y l; wrMeasure k p hp0 hp1]) =
          p ^ 2 * (1 - p) * (1 - 2 * p) *
            (∑ l ∈ Finset.Icc (i + 1) k, (1 / ((i : ℝ) * (l : ℝ)))) +
          p ^ 2 * (1 - p) * (2 * p) * (∑ l ∈ Finset.Icc (i + 1) k, (1 / (l : ℝ))) := by
      intro i hi
      rw [Finset.mem_Icc] at hi
      have hinner : ∀ l ∈ Finset.Icc (i + 1) k,
          cov[Y i, Y l; wrMeasure k p hp0 hp1] =
            p ^ 2 * (1 - p) * (1 - 2 * p) * (1 / ((i : ℝ) * (l : ℝ))) +
              p ^ 2 * (1 - p) * (2 * p) * (1 / (l : ℝ)) := by
        intro l hl
        rw [Finset.mem_Icc] at hl
        dsimp [Y]
        rw [wrTermCov_offDiag p hp0 hp1 hi.1 (by omega) hl.2]
        ring
      rw [Finset.sum_congr rfl hinner, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      sum_Icc_Icc_inv_mul k, sum_Icc_Icc_inv_right hk]
    ring
  rw [hdiag, hoff, varianceAPWr_def]
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp
  ring

end

end Papers.arxiv_2511_02571
