/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuanhao Yan, Li He, "Polynomial
   Approximation in Higher-Order Weighted Dirichlet Spaces", arXiv:2510.26133,
   https://arxiv.org/abs/2510.26133. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_26133.PartialSumDivergence

import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Convergence via Weighted Polynomial Modifications

Formalizes Section 3 of Yuanhao Yan and Li He, *Polynomial Approximation in Higher-Order Weighted
Dirichlet Spaces* (`arXiv:2510.26133`, `20251223.tex`), proving norm
convergence of modified Taylor polynomials $p_n(z) = \sum_{k=m+1}^{m+n+1} w_{n,k} a_k z^k$ to
$f \in \widehat{\mathcal{H}}_{\mu, m+1}(\mathbb{D})$ in $\widehat{\mathcal{H}}_{\mu, m}$ for any
finite positive Borel measure $\mu$ on $\mathbb{T}$ and $1 \le m$.

## Source correspondence (`20251223.tex`, Section 3)
* `\label{def4.1}` (Eqs. (3.1)–(3.4)): `ModifiedWeightArray`.
* `\label{lm4.2}`: `localDouglas_coeff_recurrence`.
* `\label{def4.3}` & Eq. (3.5): `modifiedTaylorPoly`, `modifiedQuotientPoly`.
* `\label{lm4.4}`: `weightedDirichletIntegral_dirac_pred_le`.
* `\label{co4.5}`: `tendsto_weightedDirichletIntegral_dirac_sub_mul_modifiedQuotientPoly`,
  `tendsto_weightedDirichletIntegral_dirac_sub_mul_modifiedQuotientPoly_zero`.
* `\label{co4.6}`: `exists_const_weightedDirichletIntegral_dirac_sub_mul_modifiedQuotientPoly_le`.
* `\label{lm4.7}`: `weightedDirichletIntegral_dirac_poly_le`.
* `\label{lm4.8}`: `integrable_weightedDirichletIntegral_dirac_succ`,
  `ae_eWeightedDirichletIntegral_dirac_succ_ne_top`,
  `tendsto_weightedDirichletIntegral_dirac_sub_modifiedTaylorPoly`,
  `exists_const_weightedDirichletIntegral_dirac_sub_modifiedTaylorPoly_le`.
* `\label{tm4.9}`: `tendsto_weightedDirichletIntegral_sub_modifiedTaylorPoly`.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Real

namespace Papers.arxiv_2510_26133

section Helpers

private lemma Ico_add_one_eq_Icc (a b : ℕ) : Finset.Ico a (b + 1) = Finset.Icc a b := by
  ext k; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega

private lemma sum_Icc_eq_insert_left {α : Type*} [AddCommMonoid α] {a b : ℕ} (hab : a ≤ b)
    (f : ℕ → α) : ∑ k ∈ Finset.Icc a b, f k = f a + ∑ k ∈ Finset.Icc (a + 1) b, f k := by
  have hset : Finset.Icc a b = insert a (Finset.Icc (a + 1) b) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hset, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]

private lemma sum_Icc_eq_insert_right {α : Type*} [AddCommMonoid α] {a b : ℕ} (hab : a ≤ b)
    (f : ℕ → α) : ∑ k ∈ Finset.Icc a (b + 1), f k = (∑ k ∈ Finset.Icc a b, f k) + f (b + 1) := by
  rw [← Ico_add_one_eq_Icc, Finset.sum_Ico_succ_top (by omega : a ≤ b + 1), Ico_add_one_eq_Icc]

private lemma sum_Icc_shift_add {α : Type*} [AddCommMonoid α] (a b s : ℕ) (f : ℕ → α) :
    ∑ k ∈ Finset.Icc a b, f (k + s) = ∑ k ∈ Finset.Icc (a + s) (b + s), f k :=
  Finset.sum_nbij (· + s)
    (fun _ hk ↦ by
      obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hk; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    (fun _ _ _ _ h ↦ Nat.add_right_cancel h)
    (fun k hk ↦ by
      obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hk
      exact ⟨k - s, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by dsimp only; omega⟩)
    (fun _ _ ↦ rfl)

private lemma tendsto_tsum_tail_zero {a : ℕ → ℝ} (ha : Summable a) :
    Tendsto (fun N : ℕ ↦ ∑' j : ℕ, a (j + N)) atTop (𝓝 0) := by
  have hsub : Tendsto (fun N : ℕ ↦ (∑' j : ℕ, a j) - ∑ j ∈ Finset.range N, a j) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := ∑' j : ℕ, a j)).sub ha.hasSum.tendsto_sum_nat
  exact hsub.congr fun N ↦ by linarith [ha.sum_add_tsum_nat_add N]

private lemma tendsto_finset_sum_zero {ι : Type*} (s : Finset ι) (f : ℕ → ι → ℝ)
    (hf : ∀ i ∈ s, Tendsto (fun n ↦ f n i) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ∑ i ∈ s, f n i) atTop (𝓝 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    simpa using (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma choose_pred_le_mul_choose {m : ℕ} (hm : 1 ≤ m) (k : ℕ) :
    (Nat.choose (k + m) (m - 1) : ℝ) ≤ (m : ℝ) * (Nat.choose (k + m) m : ℝ) := by
  rcases m with _ | p
  · omega
  · rw [Nat.add_sub_cancel]
    have h := Nat.choose_succ_right_eq (k + (p + 1)) p
    rw [show k + (p + 1) - p = k + 1 by omega] at h
    have h1 := Nat.le_mul_of_pos_right ((k + (p + 1)).choose p) (Nat.succ_pos k)
    exact_mod_cast
      (show (k + (p + 1)).choose p ≤ (p + 1) * (k + (p + 1)).choose (p + 1) by linarith)

private lemma modifiedQuotient_tail_term_le {m : ℕ} (hm : 1 ≤ m) {w : ℕ → ℕ → ℂ} {M : ℝ}
    (hM : ∀ n k, m + 1 ≤ k → ‖w n k‖ ≤ M) (n j : ℕ) (c : ℂ) :
    (Nat.choose (j + m) (m - 1) : ℝ) * ‖(1 - w n (j + m + 1)) * c‖ ^ 2 ≤
      ((m : ℝ) * (1 + M) ^ 2) * ((Nat.choose (j + m) m : ℝ) * ‖c‖ ^ 2) := by
  have hw_norm : ‖1 - w n (j + m + 1)‖ ^ 2 ≤ (1 + M) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _)
      ((norm_sub_le _ _).trans (by simp [hM n (j + m + 1) (by omega)])) 2
  rw [norm_mul, mul_pow]
  calc (Nat.choose (j + m) (m - 1) : ℝ) * (‖1 - w n (j + m + 1)‖ ^ 2 * ‖c‖ ^ 2)
      ≤ ((m : ℝ) * (Nat.choose (j + m) m : ℝ)) * ((1 + M) ^ 2 * ‖c‖ ^ 2) :=
        mul_le_mul (choose_pred_le_mul_choose hm j)
          (mul_le_mul_of_nonneg_right hw_norm (sq_nonneg _)) (by positivity) (by positivity)
    _ = ((m : ℝ) * (1 + M) ^ 2) * ((Nat.choose (j + m) m : ℝ) * ‖c‖ ^ 2) := by ring

private lemma sum_Icc_choose_pred_eq {m : ℕ} (hm : 1 ≤ m) (n : ℕ) :
    ∑ k ∈ Finset.Icc (m - 1) (n + m), Nat.choose k (m - 1) = Nat.choose (n + m + 1) m := by
  have h := Nat.sum_Icc_choose (n + m) (m - 1); rwa [Nat.sub_add_cancel hm] at h

private lemma sq_sum_finset_le {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    (∑ k ∈ s, f k) ^ 2 ≤ (s.card : ℝ) * ∑ k ∈ s, f k ^ 2 := by
  have hnonneg : 0 ≤ ∑ j ∈ s, ∑ k ∈ s, (f j - f k) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  simp_rw [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
    nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul, ← Finset.mul_sum] at hnonneg
  linarith [show (2 * ∑ i ∈ s, f i) * ∑ i ∈ s, f i = 2 * (∑ k ∈ s, f k) ^ 2 by ring]

private lemma measurable_ball_indicator_of_continuousOn {φ : ℂ → ℝ≥0∞}
    (hφ : ContinuousOn φ (ball (0 : ℂ) 1)) : Measurable ((ball (0 : ℂ) 1).indicator φ) := by
  refine measurable_of_restrict_of_restrict_compl
    (isOpen_ball (x := (0 : ℂ)) (ε := 1)).measurableSet ?_ ?_
  · rw [show (ball (0 : ℂ) 1).domRestrict ((ball (0 : ℂ) 1).indicator φ) =
        (ball (0 : ℂ) 1).domRestrict φ by ext z; exact indicator_of_mem z.2 _]
    exact (continuousOn_iff_continuous_domRestrict.mp hφ).measurable
  · rw [show (ball (0 : ℂ) 1)ᶜ.domRestrict ((ball (0 : ℂ) 1).indicator φ) = fun _ ↦ 0 by
        ext z; exact indicator_of_notMem z.2 _]
    exact measurable_const

private lemma diskTaylorCoeff_sum_Icc_mul_pow (a b : ℕ) (c : ℕ → ℂ) (k : ℕ) :
    diskTaylorCoeff (fun z : ℂ ↦ ∑ j ∈ Finset.Icc a b, c j * z ^ j) k =
      if a ≤ k ∧ k ≤ b then c k else 0 := by
  rw [show (fun z : ℂ ↦ ∑ j ∈ Finset.Icc a b, c j * z ^ j) =
      ∑ j ∈ Finset.Icc a b, fun z : ℂ ↦ c j * z ^ j from by ext z; simp,
    diskTaylorCoeff_finset_sum (Finset.Icc a b) (f := fun j z ↦ c j * z ^ j)
      fun j _ ↦ (differentiableOn_const _).mul (differentiableOn_pow j)]
  have hterm : ∀ j : ℕ, diskTaylorCoeff (fun z : ℂ ↦ c j * z ^ j) k =
      if j = k then c k else 0 := fun j ↦ by
    change diskTaylorCoeff (c j • fun z : ℂ ↦ z ^ j) k = _
    rw [diskTaylorCoeff_smul, diskTaylorCoeff_pow]; by_cases hjk : j = k <;> simp [hjk, Ne.symm]
  simp_rw [hterm, Finset.sum_ite_eq', Finset.mem_Icc]

private lemma differentiableOn_sum_Icc (a b : ℕ) (c : ℕ → ℂ) (s : Set ℂ) :
    DifferentiableOn ℂ (fun z : ℂ ↦ ∑ j ∈ Finset.Icc a b, c j * z ^ j) s :=
  DifferentiableOn.fun_sum fun j _ ↦ (differentiableOn_const _).mul (differentiableOn_pow j)

private lemma eWeightedDirichletIntegral_unitCircleMeasure_sum_Icc_ne_top (m' a b : ℕ)
    (c : ℕ → ℂ) :
    eWeightedDirichletIntegral unitCircleMeasure m'
      (fun z : ℂ ↦ ∑ j ∈ Finset.Icc a b, c j * z ^ j) ≠ ⊤ := by
  rw [eWeightedDirichletIntegral_unitCircleMeasure_ne_top_iff m' (differentiableOn_sum_Icc a b c _)]
  refine summable_of_ne_finset_zero (s := Finset.range (b + 1 - m')) fun k hk ↦ ?_
  rw [diskTaylorCoeff_sum_Icc_mul_pow,
    ite_eq_right_iff.mpr fun h ↦ by simp [Finset.mem_range] at hk; omega, norm_zero, sq,
    mul_zero, mul_zero]

private lemma weightedDirichletIntegral_unitCircleMeasure_sum_Icc (m' a b : ℕ) (c : ℕ → ℂ) :
    weightedDirichletIntegral unitCircleMeasure m'
        (fun z : ℂ ↦ ∑ j ∈ Finset.Icc a b, c j * z ^ j) =
      ∑ k ∈ Finset.Icc (max m' a) b, (Nat.choose k m' : ℝ) * ‖c k‖ ^ 2 := by
  have hcoeff := diskTaylorCoeff_sum_Icc_mul_pow a b c
  rw [weightedDirichletIntegral_unitCircleMeasure_eq_tsum (differentiableOn_sum_Icc a b c _)
      (eWeightedDirichletIntegral_unitCircleMeasure_sum_Icc_ne_top m' a b c),
    tsum_eq_sum (s := Finset.range (b + 1 - m')) fun k hk ↦ by
      rw [hcoeff (k + m'), ite_eq_right_iff.mpr fun h ↦ by
        simp only [Finset.mem_range, not_lt] at hk; omega, norm_zero, sq, mul_zero, mul_zero]]
  by_cases hm'b : m' ≤ b
  · have h1 : ∑ k ∈ Finset.range (b + 1 - m'),
        (Nat.choose (k + m') m' : ℝ) * ‖diskTaylorCoeff
          (fun z : ℂ ↦ ∑ j ∈ Finset.Icc a b, c j * z ^ j) (k + m')‖ ^ 2 =
        ∑ k ∈ Finset.range (b + 1 - m'),
          (if a ≤ m' + k then (Nat.choose (m' + k) m' : ℝ) * ‖c (m' + k)‖ ^ 2 else 0) :=
      Finset.sum_congr rfl fun k hk ↦ by
        have hk_lt := Finset.mem_range.mp hk
        rw [hcoeff (k + m'), add_comm k m']
        by_cases hak : a ≤ m' + k <;> simp [hak, show m' + k ≤ b by omega]
    rw [h1, ← Finset.sum_Ico_eq_sum_range
      (f := fun k ↦ if a ≤ k then (Nat.choose k m' : ℝ) * ‖c k‖ ^ 2 else 0),
      Ico_add_one_eq_Icc, ← Finset.sum_filter]
    congr 1; ext k; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
  · rw [show b + 1 - m' = 0 by omega, Finset.range_zero, Finset.sum_empty,
      Finset.Icc_eq_empty (by omega : ¬(max m' a ≤ b)), Finset.sum_empty]

private lemma weightedDirichletIntegral_dirac_monomial {m : ℕ} (hm : 1 ≤ m) {ζ : ℂ}
    (hζ : ζ ∈ sphere (0 : ℂ) 1) (c : ℂ) :
    weightedDirichletIntegral (Measure.dirac ζ) m (fun z : ℂ ↦ c * z ^ m) = ‖c‖ ^ 2 := by
  have hsmul : (fun z : ℂ ↦ c * z ^ m) = c • (fun z : ℂ ↦ z ^ m) := rfl
  rw [weightedDirichletIntegral_def, hsmul,
    Complex.WeightedDirichletSpace.eWeightedDirichletIntegral_smul_fun,
    eWeightedDirichletIntegral_dirac_pow_self hm hζ, mul_one, ENNReal.toReal_ofReal (sq_nonneg _)]

private lemma pow_add_succ_factorization (ζ : ℂ) (m n : ℕ) (z : ℂ) :
    z ^ (n + m + 1) = ζ ^ (n + m + 1) +
      (z - ζ) * ∑ k ∈ Finset.Icc 0 (n + m), ζ ^ (n + m - k) * z ^ k := by
  rw [← Ico_add_one_eq_Icc 0 (n + m), Finset.mul_sum]
  have hterm : ∀ k ∈ Finset.Ico 0 (n + m + 1),
      (z - ζ) * (ζ ^ (n + m - k) * z ^ k) =
        ζ ^ (n + m + 1 - (k + 1)) * z ^ (k + 1) - ζ ^ (n + m + 1 - k) * z ^ k := fun k hk ↦ by
    have hk_lt : k < n + m + 1 := (Finset.mem_Ico.mp hk).2
    have hpow : ζ * ζ ^ (n + m - k) = ζ ^ (n + m + 1 - k) := by
      rw [← pow_succ', show n + m - k + 1 = n + m + 1 - k by omega]
    rw [sub_mul, mul_left_comm z _, ← pow_succ', ← mul_assoc ζ, hpow, Nat.succ_sub_succ_eq_sub]
  rw [Finset.sum_congr rfl hterm, ← Finset.range_eq_Ico,
    Finset.sum_range_sub (fun k ↦ ζ ^ (n + m + 1 - k) * z ^ k)]
  simp only [Nat.sub_self, pow_zero, one_mul, tsub_zero]; ring

private lemma weightedDirichletIntegral_dirac_pow_add_succ {m : ℕ} (hm : 1 ≤ m) {ζ : ℂ}
    (hζ : ζ ∈ sphere (0 : ℂ) 1) (n : ℕ) :
    weightedDirichletIntegral (Measure.dirac ζ) m (fun z : ℂ ↦ z ^ (n + m + 1)) =
      (Nat.choose (n + m + 1) m : ℝ) := by
  rw [weightedDirichletIntegral_dirac_eq_of_factorization hm hζ
      (differentiableOn_sum_Icc 0 (n + m) _ _)
      (eWeightedDirichletIntegral_unitCircleMeasure_sum_Icc_ne_top (m - 1) 0 (n + m) _)
      (fun z _ ↦ pow_add_succ_factorization ζ m n z),
    weightedDirichletIntegral_unitCircleMeasure_sum_Icc (m - 1) 0 (n + m),
    Nat.max_eq_left (Nat.zero_le _)]
  have hζ1 : ‖ζ‖ = 1 := mem_sphere_zero_iff_norm.mp hζ
  rw [Finset.sum_congr rfl fun k _ ↦ by rw [norm_pow, hζ1, one_pow, one_pow, mul_one]]
  exact_mod_cast sum_Icc_choose_pred_eq hm n

private lemma eWeightedDirichletIntegral_dirac_pow_add_succ_ne_top {m : ℕ} (hm : 1 ≤ m) {ζ : ℂ}
    (hζ : ζ ∈ sphere (0 : ℂ) 1) (n : ℕ) :
    eWeightedDirichletIntegral (Measure.dirac ζ) m (fun z : ℂ ↦ z ^ (n + m + 1)) ≠ ⊤ :=
  eWeightedDirichletIntegral_dirac_ne_top_of_factorization hm hζ
    (differentiableOn_sum_Icc 0 (n + m) _ _)
    (eWeightedDirichletIntegral_unitCircleMeasure_sum_Icc_ne_top (m - 1) 0 (n + m) _)
    (fun z _ ↦ pow_add_succ_factorization ζ m n z)

private lemma weightedDirichletIntegral_dirac_add_le {m : ℕ} {ζ : ℂ} {f g : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1)) (hg : DifferentiableOn ℂ g (ball (0 : ℂ) 1))
    (hfin_f : eWeightedDirichletIntegral (Measure.dirac ζ) m f ≠ ⊤)
    (hfin_g : eWeightedDirichletIntegral (Measure.dirac ζ) m g ≠ ⊤) :
    weightedDirichletIntegral (Measure.dirac ζ) m (f + g) ≤
      2 * weightedDirichletIntegral (Measure.dirac ζ) m f +
        2 * weightedDirichletIntegral (Measure.dirac ζ) m g := by
  have h2f : (2 : ℝ≥0∞) * eWeightedDirichletIntegral (Measure.dirac ζ) m f ≠ ⊤ :=
    ENNReal.mul_ne_top (by simp) hfin_f
  have h2g : (2 : ℝ≥0∞) * eWeightedDirichletIntegral (Measure.dirac ζ) m g ≠ ⊤ :=
    ENNReal.mul_ne_top (by simp) hfin_g
  have hreal := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨h2f, h2g⟩)
    (Complex.WeightedDirichletSpace.eWeightedDirichletIntegral_add_le (Measure.dirac ζ) m hf hg)
  rwa [ENNReal.toReal_add h2f h2g, ENNReal.toReal_mul, ENNReal.toReal_mul,
    show (2 : ℝ≥0∞).toReal = 2 by simp, ← weightedDirichletIntegral_def,
    ← weightedDirichletIntegral_def, ← weightedDirichletIntegral_def] at hreal

end Helpers

section Definitions

/-- Admissible modification weight array $(w_{n,k})_{n \ge 0,\, k \ge m+1}$ for order $m$
(Definition 3.1, Eqs. (3.1)–(3.4)). -/
@[expose] def ModifiedWeightArray (m : ℕ) (w : ℕ → ℕ → ℂ) : Prop :=
  (∀ n k, m + n + 1 < k → w n k = 0) ∧
  (∃ M : ℝ, 0 ≤ M ∧ ∀ n k, m + 1 ≤ k → k ≤ m + n + 1 → ‖w n k‖ ≤ M) ∧
  (∀ k, m + 1 ≤ k → Tendsto (fun n ↦ w n k) atTop (𝓝 1)) ∧
  (∃ L : ℝ, 0 ≤ L ∧ ∀ n k, m + 1 ≤ k → k < m + n + 1 →
    ‖w n (k + 1) - w n k‖ ≤
      L / Real.sqrt ((n + 1 : ℝ) * (Nat.choose (m + n + 1) m : ℝ)))

/-- Characterization of `ModifiedWeightArray m w`. -/
@[simp]
theorem modifiedWeightArray_iff (m : ℕ) (w : ℕ → ℕ → ℂ) :
    ModifiedWeightArray m w ↔
      (∀ n k, m + n + 1 < k → w n k = 0) ∧
      (∃ M : ℝ, 0 ≤ M ∧ ∀ n k, m + 1 ≤ k → k ≤ m + n + 1 → ‖w n k‖ ≤ M) ∧
      (∀ k, m + 1 ≤ k → Tendsto (fun n ↦ w n k) atTop (𝓝 1)) ∧
      (∃ L : ℝ, 0 ≤ L ∧ ∀ n k, m + 1 ≤ k → k < m + n + 1 →
        ‖w n (k + 1) - w n k‖ ≤
          L / Real.sqrt ((n + 1 : ℝ) * (Nat.choose (m + n + 1) m : ℝ))) :=
  Iff.rfl

/-- Uniform bound on `‖w n k‖` for all `k ≥ m + 1` (combining Eqs. (3.1) and (3.2)). -/
theorem modifiedWeightArray_exists_uniform_bound {m : ℕ} {w : ℕ → ℕ → ℂ}
    (hw : ModifiedWeightArray m w) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ n k, m + 1 ≤ k → ‖w n k‖ ≤ M := by
  obtain ⟨hzero, ⟨M, hM0, hM⟩, _, _⟩ := hw
  refine ⟨M, hM0, fun n k hk ↦ ?_⟩
  by_cases hle : k ≤ m + n + 1
  · exact hM n k hk hle
  · rw [hzero n k (by omega), norm_zero]; exact hM0

/-- Modified Taylor polynomial $p_n(z) = \sum_{k=m+1}^{m+n+1} w_{n,k} a_k z^k$ (Definition 3.3). -/
@[expose] def modifiedTaylorPoly (m : ℕ) (w : ℕ → ℕ → ℂ) (n : ℕ) (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  ∑ k ∈ Finset.Icc (m + 1) (m + n + 1), w n k * diskTaylorCoeff f k * z ^ k

/-- Unapplied definitional expansion of `modifiedTaylorPoly`. -/
theorem modifiedTaylorPoly_def (m : ℕ) (w : ℕ → ℕ → ℂ) (n : ℕ) (f : ℂ → ℂ) :
    modifiedTaylorPoly m w n f = fun z ↦
      ∑ k ∈ Finset.Icc (m + 1) (m + n + 1), w n k * diskTaylorCoeff f k * z ^ k :=
  rfl

/-- Pointwise evaluation of `modifiedTaylorPoly`. -/
@[simp, grind =]
theorem modifiedTaylorPoly_apply (m : ℕ) (w : ℕ → ℕ → ℂ) (n : ℕ) (f : ℂ → ℂ) (z : ℂ) :
    modifiedTaylorPoly m w n f z =
      ∑ k ∈ Finset.Icc (m + 1) (m + n + 1), w n k * diskTaylorCoeff f k * z ^ k :=
  rfl

/-- Every `modifiedTaylorPoly m w n f` is holomorphic on any set `s : Set ℂ`. -/
theorem differentiableOn_modifiedTaylorPoly (m : ℕ) (w : ℕ → ℕ → ℂ) (n : ℕ) (f : ℂ → ℂ)
    (s : Set ℂ) : DifferentiableOn ℂ (modifiedTaylorPoly m w n f) s :=
  differentiableOn_sum_Icc (m + 1) (m + n + 1) (fun k ↦ w n k * diskTaylorCoeff f k) s

/-- Taylor coefficients of `modifiedTaylorPoly m w n f`. -/
theorem diskTaylorCoeff_modifiedTaylorPoly (m : ℕ) (w : ℕ → ℕ → ℂ) (n : ℕ) (f : ℂ → ℂ) (j : ℕ) :
    diskTaylorCoeff (modifiedTaylorPoly m w n f) j =
      if m + 1 ≤ j ∧ j ≤ m + n + 1 then w n j * diskTaylorCoeff f j else 0 :=
  diskTaylorCoeff_sum_Icc_mul_pow (m + 1) (m + n + 1) (fun k ↦ w n k * diskTaylorCoeff f k) j

/-- The quotient polynomial $g_n(z) = \sum_{k=m}^{n+m} w_{n,k+1} b_k z^k$ from Eq. (3.5). -/
@[expose] def modifiedQuotientPoly (m : ℕ) (w : ℕ → ℕ → ℂ) (n : ℕ) (g : ℂ → ℂ) (z : ℂ) : ℂ :=
  ∑ k ∈ Finset.Icc m (n + m), w n (k + 1) * diskTaylorCoeff g k * z ^ k

/-- Unapplied definitional expansion of `modifiedQuotientPoly`. -/
theorem modifiedQuotientPoly_def (m : ℕ) (w : ℕ → ℕ → ℂ) (n : ℕ) (g : ℂ → ℂ) :
    modifiedQuotientPoly m w n g = fun z ↦
      ∑ k ∈ Finset.Icc m (n + m), w n (k + 1) * diskTaylorCoeff g k * z ^ k :=
  rfl

/-- Pointwise evaluation of `modifiedQuotientPoly`. -/
@[simp, grind =]
theorem modifiedQuotientPoly_apply (m : ℕ) (w : ℕ → ℕ → ℂ) (n : ℕ) (g : ℂ → ℂ) (z : ℂ) :
    modifiedQuotientPoly m w n g z =
      ∑ k ∈ Finset.Icc m (n + m), w n (k + 1) * diskTaylorCoeff g k * z ^ k :=
  rfl

end Definitions

section RecurrenceAndInclusion

/-- **Local Douglas coefficient correspondence (Lemma 3.2)**: for
$f \in \widehat{\mathcal{H}}_{\zeta, m+1}(\mathbb{D})$ with $\zeta \in \mathbb{T}$,
$a = \zeta b_0$, $b_{k-1} = \zeta b_k$ ($1 \le k \le m$), and $b_{k-1} - \zeta b_k = a_k$
($m + 1 \le k$). -/
theorem localDouglas_coeff_recurrence {m : ℕ} {ζ : ℂ} (hζ : ζ ∈ sphere (0 : ℂ) 1)
    (f : ZeroWeightedDirichletSpace (Measure.dirac ζ) (m + 1)) :
    let a := localDouglasLimit ζ f
    let b := diskTaylorCoeff (localDouglasQuotient ζ f)
    a = ζ * b 0 ∧
      (∀ k, 1 ≤ k → k ≤ m → b (k - 1) = ζ * b k) ∧
      (∀ k, m + 1 ≤ k → b (k - 1) - ζ * b k = diskTaylorCoeff f k) := by
  intro a b
  refine ⟨?_, ?_, ?_⟩
  · have h0 := diskTaylorCoeff_zero_localDouglasQuotient hζ f.differentiableOn
    rw [f.coeff_eq_zero (Nat.zero_lt_succ m)] at h0; exact sub_eq_zero.mp h0.symm
  · intro k hk1 hkm
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    have hs := diskTaylorCoeff_succ_localDouglasQuotient hζ f.differentiableOn j
    rw [f.coeff_eq_zero (by omega : j + 1 < m + 1)] at hs; exact sub_eq_zero.mp hs
  · intro k hkm
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    exact diskTaylorCoeff_succ_localDouglasQuotient hζ f.differentiableOn j

private lemma localDouglasQuotient_dirac_props {m : ℕ} (hm : 1 ≤ m) {ζ : ℂ}
    (hζ : ζ ∈ sphere (0 : ℂ) 1) (f : ZeroWeightedDirichletSpace (Measure.dirac ζ) (m + 1)) :
    DifferentiableOn ℂ (localDouglasQuotient ζ f) (ball (0 : ℂ) 1) ∧
      eWeightedDirichletIntegral unitCircleMeasure m (localDouglasQuotient ζ f) ≠ ⊤ ∧
      eWeightedDirichletIntegral unitCircleMeasure (m - 1) (localDouglasQuotient ζ f) ≠ ⊤ ∧
      weightedDirichletIntegral (Measure.dirac ζ) (m + 1) f =
        weightedDirichletIntegral unitCircleMeasure m (localDouglasQuotient ζ f) := by
  have hg_diff := differentiableOn_localDouglasQuotient hζ f.differentiableOn
  have hg_m : eWeightedDirichletIntegral unitCircleMeasure m (localDouglasQuotient ζ f) ≠ ⊤ := by
    simpa [Nat.add_sub_cancel] using
      eWeightedDirichletIntegral_unitCircleMeasure_localDouglasQuotient_ne_top
        (by omega : 1 ≤ m + 1) hζ f.differentiableOn f.eWeightedDirichletIntegral_ne_top
  refine ⟨hg_diff, hg_m,
    ((eWeightedDirichletIntegral_unitCircleMeasure_pred_le hm hg_diff).trans_lt
      (ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top,
        ENNReal.mul_lt_top ENNReal.ofReal_lt_top hg_m.lt_top⟩)).ne, ?_⟩
  simpa [Nat.add_sub_cancel] using
    weightedDirichletIntegral_dirac_eq_localDouglasQuotient
      (by omega : 1 ≤ m + 1) hζ f.differentiableOn f.eWeightedDirichletIntegral_ne_top

/-- **Order inclusion and norm comparison (Lemma 3.4)**: for $1 \le m$, $\zeta \in \mathbb{T}$,
and $f \in \widehat{\mathcal{H}}_{\zeta, m+1}(\mathbb{D})$, $f \in \widehat{\mathcal{H}}_{\zeta, m}
(\mathbb{D})$ with $D_{\delta_\zeta, m}(f) \le (m + 1) D_{\delta_\zeta, m+1}(f)$. -/
theorem weightedDirichletIntegral_dirac_pred_le {m : ℕ} (hm : 1 ≤ m) {ζ : ℂ}
    (hζ : ζ ∈ sphere (0 : ℂ) 1) (f : ZeroWeightedDirichletSpace (Measure.dirac ζ) (m + 1)) :
    eWeightedDirichletIntegral (Measure.dirac ζ) m f ≠ ⊤ ∧
      (∀ k < m, diskTaylorCoeff f k = 0) ∧
      weightedDirichletIntegral (Measure.dirac ζ) m f ≤
        ((m : ℝ) + 1) * weightedDirichletIntegral (Measure.dirac ζ) (m + 1) f := by
  let g : ℂ → ℂ := localDouglasQuotient ζ f
  obtain ⟨hg_diff, hg_m, hg_pred, heq_succ⟩ := localDouglasQuotient_dirac_props hm hζ f
  have hrep : ∀ z ∈ ball (0 : ℂ) 1, f z = localDouglasLimit ζ f + (z - ζ) * g z :=
    fun _ hz ↦ eq_add_mul_localDouglasQuotient hζ f hz
  refine ⟨eWeightedDirichletIntegral_dirac_ne_top_of_factorization hm hζ hg_diff hg_pred hrep,
    fun k hk ↦ f.coeff_eq_zero (by omega : k < m + 1), ?_⟩
  rw [weightedDirichletIntegral_dirac_eq_of_factorization hm hζ hg_diff hg_pred hrep]
  have hreal_pred := ENNReal.toReal_mono
    (ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top, ENNReal.mul_ne_top ENNReal.ofReal_ne_top hg_m⟩)
    (eWeightedDirichletIntegral_unitCircleMeasure_pred_le hm hg_diff)
  rw [ENNReal.toReal_add ENNReal.ofReal_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hg_m),
    ENNReal.toReal_ofReal (sq_nonneg _), ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (Nat.cast_nonneg m), ← weightedDirichletIntegral_def,
    ← weightedDirichletIntegral_def] at hreal_pred
  have hrec := (localDouglas_coeff_recurrence hζ f).2.1 m hm le_rfl
  have hb_pred_eq : ‖diskTaylorCoeff g (m - 1)‖ ^ 2 =
      (Nat.choose (0 + m) m : ℝ) * ‖diskTaylorCoeff g (0 + m)‖ ^ 2 := by
    dsimp [g]; rw [hrec, norm_mul, mem_sphere_zero_iff_norm.mp hζ, one_mul, zero_add,
      Nat.choose_self, Nat.cast_one, one_mul]
  have hsum_g := hasSum_weightedDirichletIntegral_unitCircleMeasure hg_diff hg_m
  have hb0_le : (Nat.choose (0 + m) m : ℝ) * ‖diskTaylorCoeff g (0 + m)‖ ^ 2 ≤
      weightedDirichletIntegral unitCircleMeasure m g :=
    (hsum_g.summable.le_tsum 0 (fun j _ ↦ by positivity)).trans_eq hsum_g.tsum_eq
  rw [heq_succ]; linarith [hb_pred_eq ▸ hb0_le]

end RecurrenceAndInclusion

/-! ### Boundary Quotient Convergence and Uniform Domination (Corollaries 3.5 & 3.6) -/

section BoundaryQuotientApproximation

private def correctedQuotientPoly (m : ℕ) (w : ℕ → ℕ → ℂ) (n : ℕ) (g : ℂ → ℂ) (z : ℂ) : ℂ :=
  (∑ k ∈ Finset.range m, diskTaylorCoeff g k * z ^ k) + modifiedQuotientPoly m w n g z

private lemma differentiableOn_correctedQuotientPoly (m : ℕ) (w : ℕ → ℕ → ℂ) (n : ℕ)
    (g : ℂ → ℂ) (s : Set ℂ) : DifferentiableOn ℂ (correctedQuotientPoly m w n g) s :=
  (DifferentiableOn.fun_sum fun k _ ↦ (differentiableOn_const _).mul (differentiableOn_pow k)).add
    (differentiableOn_sum_Icc m (n + m) (fun k ↦ w n (k + 1) * diskTaylorCoeff g k) s)

private lemma eWeightedDirichletIntegral_unitCircleMeasure_correctedQuotientPoly_ne_top
    (m' m : ℕ) (w : ℕ → ℕ → ℂ) (n : ℕ) (g : ℂ → ℂ) :
    eWeightedDirichletIntegral unitCircleMeasure m' (correctedQuotientPoly m w n g) ≠ ⊤ := by
  refine Complex.WeightedDirichletSpace.eWeightedDirichletIntegral_add_ne_top
    (DifferentiableOn.fun_sum fun k _ ↦ (differentiableOn_const _).mul (differentiableOn_pow k))
    (differentiableOn_sum_Icc m (n + m) (fun k ↦ w n (k + 1) * diskTaylorCoeff g k) _) ?_
    (eWeightedDirichletIntegral_unitCircleMeasure_sum_Icc_ne_top m' m (n + m) _)
  rcases m with _ | p
  · simp [show (fun _ : ℂ ↦ (0 : ℂ)) = 0 from rfl,
      Complex.WeightedDirichletSpace.eWeightedDirichletIntegral_zero_fun]
  · rw [Finset.range_eq_Ico, Ico_add_one_eq_Icc]
    exact eWeightedDirichletIntegral_unitCircleMeasure_sum_Icc_ne_top m' 0 p _

private lemma diskTaylorCoeff_correctedQuotientPoly {m : ℕ} (w : ℕ → ℕ → ℂ) (n : ℕ) (g : ℂ → ℂ)
    (j : ℕ) :
    diskTaylorCoeff (correctedQuotientPoly m w n g) j =
      if j < m then diskTaylorCoeff g j
      else if j ≤ n + m then w n (j + 1) * diskTaylorCoeff g j
      else 0 := by
  have hd1 : DifferentiableOn ℂ
      (fun z : ℂ ↦ ∑ k ∈ Finset.range m, diskTaylorCoeff g k * z ^ k) (ball 0 1) :=
    DifferentiableOn.fun_sum fun k _ ↦ (differentiableOn_const _).mul (differentiableOn_pow k)
  have hd2 : DifferentiableOn ℂ (modifiedQuotientPoly m w n g) (ball 0 1) :=
    differentiableOn_sum_Icc m (n + m) _ _
  rw [show correctedQuotientPoly m w n g =
      (fun z : ℂ ↦ ∑ k ∈ Finset.range m, diskTaylorCoeff g k * z ^ k) +
        modifiedQuotientPoly m w n g from rfl,
    diskTaylorCoeff_add hd1 hd2, modifiedQuotientPoly_def, diskTaylorCoeff_sum_Icc_mul_pow]
  have h1 : diskTaylorCoeff (fun z : ℂ ↦ ∑ k ∈ Finset.range m, diskTaylorCoeff g k * z ^ k) j =
      if j < m then diskTaylorCoeff g j else 0 := by
    rcases m with _ | p
    · simp
    · rw [Finset.range_eq_Ico, Ico_add_one_eq_Icc, diskTaylorCoeff_sum_Icc_mul_pow]
      by_cases hjp : j < p + 1 <;> simp [hjp, show j ≤ p ↔ j < p + 1 by omega]
  rw [h1]
  by_cases hjm : j < m
  · simp [hjm, show ¬(m ≤ j ∧ j ≤ n + m) by omega]
  · by_cases hjn : j ≤ n + m <;> simp [hjm, hjn, show m ≤ j by omega]

private lemma norm_diskTaylorCoeff_eq_of_recurrence {m : ℕ} {ζ : ℂ} (hζ : ζ ∈ sphere (0 : ℂ) 1)
    (f : ZeroWeightedDirichletSpace (Measure.dirac ζ) (m + 1)) {k : ℕ} (hk : k ≤ m) :
    ‖diskTaylorCoeff (localDouglasQuotient ζ f) k‖ = ‖localDouglasLimit ζ f‖ := by
  have hζ1 : ‖ζ‖ = 1 := mem_sphere_zero_iff_norm.mp hζ
  induction k with
  | zero => rw [(localDouglas_coeff_recurrence hζ f).1, norm_mul, hζ1, one_mul]
  | succ j ih =>
    have hj := (localDouglas_coeff_recurrence hζ f).2.1 (j + 1) (by omega) hk
    rw [Nat.add_sub_cancel] at hj; have hih := ih (by omega)
    rwa [hj, norm_mul, hζ1, one_mul] at hih

private lemma weightedDirichletIntegral_dirac_sub_quotientPoly_eq {m : ℕ} (hm : 1 ≤ m)
    {ζ : ℂ} (hζ : ζ ∈ sphere (0 : ℂ) 1) (w : ℕ → ℕ → ℂ) (hw : ModifiedWeightArray m w)
    (f : ZeroWeightedDirichletSpace (Measure.dirac ζ) (m + 1)) (n : ℕ)
    (P : ℂ → ℂ) (c₀ d₀ : ℂ)
    (hP_diff : DifferentiableOn ℂ P (ball (0 : ℂ) 1))
    (hP_fin : eWeightedDirichletIntegral unitCircleMeasure (m - 1) P ≠ ⊤)
    (hP_pred : diskTaylorCoeff P (m - 1) = d₀)
    (hP_coeff : ∀ j : ℕ, diskTaylorCoeff P (j + m) =
      if j + m ≤ n + m then w n (j + m + 1) * diskTaylorCoeff (localDouglasQuotient ζ f) (j + m)
      else 0) :
    let g := localDouglasQuotient ζ f
    let b := diskTaylorCoeff g
    weightedDirichletIntegral (Measure.dirac ζ) m
        (f - fun z ↦ (localDouglasLimit ζ f - c₀) + (z - ζ) * P z) =
      ‖b (m - 1) - d₀‖ ^ 2 +
        ∑' j : ℕ, (Nat.choose (j + m) (m - 1) : ℝ) *
          ‖(1 - w n (j + m + 1)) * b (j + m)‖ ^ 2 := by
  intro g b
  obtain ⟨hg_diff, _, hg_pred, _⟩ := localDouglasQuotient_dirac_props hm hζ f
  have hdiff_holo : DifferentiableOn ℂ (g - P) (ball (0 : ℂ) 1) := hg_diff.sub hP_diff
  have hdiff_fin : eWeightedDirichletIntegral unitCircleMeasure (m - 1) (g - P) ≠ ⊤ := by
    rw [sub_eq_add_neg]
    exact Complex.WeightedDirichletSpace.eWeightedDirichletIntegral_add_ne_top hg_diff hP_diff.neg
      hg_pred (by rwa [Complex.WeightedDirichletSpace.eWeightedDirichletIntegral_neg_fun])
  have hrep : ∀ z ∈ ball (0 : ℂ) 1,
      (f - fun w' ↦ (localDouglasLimit ζ f - c₀) + (w' - ζ) * P w') z =
        c₀ + (z - ζ) * (g - P) z := fun z hz ↦ by
    simp only [Pi.sub_apply]; rw [eq_add_mul_localDouglasQuotient hζ f hz]; ring
  rw [weightedDirichletIntegral_dirac_eq_of_factorization hm hζ hdiff_holo hdiff_fin hrep,
    weightedDirichletIntegral_unitCircleMeasure_eq_tsum hdiff_holo hdiff_fin,
    ((eWeightedDirichletIntegral_unitCircleMeasure_ne_top_iff (m - 1) hdiff_holo).mp
      hdiff_fin).tsum_eq_zero_add,
    zero_add, Nat.choose_self, Nat.cast_one, one_mul,
    diskTaylorCoeff_sub hg_diff hP_diff, hP_pred]
  congr 1; refine tsum_congr fun j ↦ ?_
  rw [show j + 1 + (m - 1) = j + m by omega, diskTaylorCoeff_sub hg_diff hP_diff, hP_coeff j]
  by_cases hj : j + m ≤ n + m
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hj h]; congr 1; dsimp [b, g]; ring
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hj, hw.1 n (j + m + 1) (by omega)]
    congr 1; dsimp [b, g]; ring

private lemma weightedDirichletIntegral_dirac_sub_mul_modifiedQuotientPoly_eq {m : ℕ} (hm : 1 ≤ m)
    {ζ : ℂ} (hζ : ζ ∈ sphere (0 : ℂ) 1) (w : ℕ → ℕ → ℂ) (hw : ModifiedWeightArray m w)
    (f : ZeroWeightedDirichletSpace (Measure.dirac ζ) (m + 1)) (n : ℕ) :
    let g := localDouglasQuotient ζ f; let b := diskTaylorCoeff g
    weightedDirichletIntegral (Measure.dirac ζ) m
        (f - fun z ↦ (z - ζ) * modifiedQuotientPoly m w n g z) =
      ‖localDouglasLimit ζ f‖ ^ 2 +
        ∑' j : ℕ, (Nat.choose (j + m) (m - 1) : ℝ) *
          ‖(1 - w n (j + m + 1)) * b (j + m)‖ ^ 2 := by
  intro g b
  have h := weightedDirichletIntegral_dirac_sub_quotientPoly_eq hm hζ w hw f n
    (modifiedQuotientPoly m w n g) (localDouglasLimit ζ f) 0
    (differentiableOn_sum_Icc m (n + m) _ _)
    (eWeightedDirichletIntegral_unitCircleMeasure_sum_Icc_ne_top (m - 1) m (n + m) _)
    (by rw [modifiedQuotientPoly_def, diskTaylorCoeff_sum_Icc_mul_pow,
      ite_eq_right_iff.mpr fun h ↦ by omega])
    (fun j ↦ by
      dsimp [g]; rw [modifiedQuotientPoly_def, diskTaylorCoeff_sum_Icc_mul_pow]
      by_cases hj : j + m ≤ n + m <;> simp [hj])
  simpa [g, b, sub_zero, norm_diskTaylorCoeff_eq_of_recurrence hζ f (by omega : m - 1 ≤ m)] using h

private lemma weightedDirichletIntegral_dirac_sub_correctedQuotientPoly_eq {m : ℕ} (hm : 1 ≤ m)
    {ζ : ℂ} (hζ : ζ ∈ sphere (0 : ℂ) 1) (w : ℕ → ℕ → ℂ) (hw : ModifiedWeightArray m w)
    (f : ZeroWeightedDirichletSpace (Measure.dirac ζ) (m + 1)) (n : ℕ) :
    let a := localDouglasLimit ζ f; let g := localDouglasQuotient ζ f; let b := diskTaylorCoeff g
    weightedDirichletIntegral (Measure.dirac ζ) m
        (f - fun z ↦ a + (z - ζ) * correctedQuotientPoly m w n g z) =
      ∑' j : ℕ, (Nat.choose (j + m) (m - 1) : ℝ) *
        ‖(1 - w n (j + m + 1)) * b (j + m)‖ ^ 2 := by
  intro a g b
  have h := weightedDirichletIntegral_dirac_sub_quotientPoly_eq hm hζ w hw f n
    (correctedQuotientPoly m w n g) 0 (b (m - 1)) (differentiableOn_correctedQuotientPoly m w n g _)
    (eWeightedDirichletIntegral_unitCircleMeasure_correctedQuotientPoly_ne_top (m - 1) m w n g)
    (by rw [diskTaylorCoeff_correctedQuotientPoly,
      ite_eq_left_iff.mpr fun h ↦ absurd (by omega : m - 1 < m) h])
    (fun j ↦ by
      dsimp [g]; rw [diskTaylorCoeff_correctedQuotientPoly,
        ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)])
  simpa [a, g, b, sub_zero] using h

private lemma eWeightedDirichletIntegral_dirac_sub_correctedQuotientPoly_ne_top {m : ℕ} (hm : 1 ≤ m)
    {ζ : ℂ} (hζ : ζ ∈ sphere (0 : ℂ) 1) (w : ℕ → ℕ → ℂ)
    (f : ZeroWeightedDirichletSpace (Measure.dirac ζ) (m + 1)) (n : ℕ) :
    let a := localDouglasLimit ζ f
    let g := localDouglasQuotient ζ f
    eWeightedDirichletIntegral (Measure.dirac ζ) m
      (f - fun z ↦ a + (z - ζ) * correctedQuotientPoly m w n g z) ≠ ⊤ := by
  intro a g
  obtain ⟨hg_diff, _, hg_pred, _⟩ := localDouglasQuotient_dirac_props hm hζ f
  have hgn_diff := differentiableOn_correctedQuotientPoly m w n g (ball (0 : ℂ) 1)
  refine eWeightedDirichletIntegral_dirac_ne_top_of_factorization (α := 0) hm hζ
    (hg_diff.sub hgn_diff) (by
      rw [sub_eq_add_neg]
      exact Complex.WeightedDirichletSpace.eWeightedDirichletIntegral_add_ne_top
        hg_diff hgn_diff.neg hg_pred (by
          rw [Complex.WeightedDirichletSpace.eWeightedDirichletIntegral_neg_fun]
          exact eWeightedDirichletIntegral_unitCircleMeasure_correctedQuotientPoly_ne_top
            (m - 1) m w n g))
    fun z hz ↦ ?_
  simp only [Pi.sub_apply]; dsimp [a, g]; rw [eq_add_mul_localDouglasQuotient hζ f hz]; ring

private lemma tendsto_tsum_modifiedQuotient_tail {m : ℕ} (hm : 1 ≤ m) {ζ : ℂ}
    (hζ : ζ ∈ sphere (0 : ℂ) 1) {w : ℕ → ℕ → ℂ} (hw : ModifiedWeightArray m w)
    (f : ZeroWeightedDirichletSpace (Measure.dirac ζ) (m + 1)) :
    let b := diskTaylorCoeff (localDouglasQuotient ζ f)
    Tendsto (fun n : ℕ ↦ ∑' j : ℕ, (Nat.choose (j + m) (m - 1) : ℝ) *
      ‖(1 - w n (j + m + 1)) * b (j + m)‖ ^ 2) atTop (𝓝 0) := by
  intro b
  obtain ⟨M, _, hM⟩ := modifiedWeightArray_exists_uniform_bound hw
  obtain ⟨hg_diff, hg_m, _, _⟩ := localDouglasQuotient_dirac_props hm hζ f
  have hsumb : Summable (fun j : ℕ ↦ (Nat.choose (j + m) m : ℝ) * ‖b (j + m)‖ ^ 2) :=
    (eWeightedDirichletIntegral_unitCircleMeasure_ne_top_iff m hg_diff).mp hg_m
  let C₀ : ℝ := (m : ℝ) * (1 + M) ^ 2
  have hsumb_n : ∀ n : ℕ, Summable (fun j : ℕ ↦ (Nat.choose (j + m) (m - 1) : ℝ) *
      ‖(1 - w n (j + m + 1)) * b (j + m)‖ ^ 2) := fun n ↦
    (hsumb.mul_left C₀).of_nonneg_of_le (fun _ ↦ by positivity)
      (fun j ↦ modifiedQuotient_tail_term_le hm hM n j (b (j + m)))
  rw [Metric.tendsto_atTop]; intro ε hε
  have ht' : Tendsto (fun N : ℕ ↦ ∑' j : ℕ, (Nat.choose (j + N + m) m : ℝ) * ‖b (j + N + m)‖ ^ 2)
      atTop (𝓝 0) :=
    (tendsto_tsum_tail_zero hsumb).congr fun N ↦ tsum_congr fun j ↦ by simp only [add_assoc]
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp
    (by simpa using (tendsto_const_nhds (x := C₀)).mul ht') (ε / 2) (half_pos hε)
  have htail_small : C₀ * ∑' j : ℕ, (Nat.choose (j + N + m) m : ℝ) * ‖b (j + N + m)‖ ^ 2 <
      ε / 2 := by
    have hd := hN N le_rfl; rwa [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hd
  have hhead_lim : Tendsto (fun n : ℕ ↦ ∑ j ∈ Finset.range N,
      (Nat.choose (j + m) (m - 1) : ℝ) * ‖(1 - w n (j + m + 1)) * b (j + m)‖ ^ 2)
      atTop (𝓝 0) := by
    refine tendsto_finset_sum_zero (Finset.range N) _ fun j _ ↦ ?_
    have hsub : Tendsto (fun n ↦ (1 - w n (j + m + 1)) * b (j + m)) atTop (𝓝 0) := by
      simpa using ((tendsto_const_nhds (x := (1 : ℂ))).sub
        (hw.2.2.1 (j + m + 1) (by omega))).mul_const (b (j + m))
    simpa using (tendsto_const_nhds (x := (Nat.choose (j + m) (m - 1) : ℝ))).mul ((hsub.norm).pow 2)
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp hhead_lim (ε / 2) (half_pos hε)
  refine ⟨N₁, fun n hn ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (tsum_nonneg fun _ ↦ by positivity),
    ← (hsumb_n n).sum_add_tsum_nat_add N]
  have hhead_lt : ∑ j ∈ Finset.range N,
      (Nat.choose (j + m) (m - 1) : ℝ) * ‖(1 - w n (j + m + 1)) * b (j + m)‖ ^ 2 < ε / 2 := by
    have hd := hN₁ n hn
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ by positivity)] at hd
  have htail_le : ∑' j : ℕ, (Nat.choose (j + N + m) (m - 1) : ℝ) *
      ‖(1 - w n (j + N + m + 1)) * b (j + N + m)‖ ^ 2 ≤
      C₀ * ∑' j : ℕ, (Nat.choose (j + N + m) m : ℝ) * ‖b (j + N + m)‖ ^ 2 := by
    have hs1 : Summable (fun j : ℕ ↦ (Nat.choose (j + N + m) (m - 1) : ℝ) *
        ‖(1 - w n (j + N + m + 1)) * b (j + N + m)‖ ^ 2) :=
      ((summable_nat_add_iff N).mpr (hsumb_n n)).congr fun j ↦ by simp only [add_assoc]
    have hs2 : Summable (fun j : ℕ ↦ (Nat.choose (j + N + m) m : ℝ) * ‖b (j + N + m)‖ ^ 2) :=
      ((summable_nat_add_iff N).mpr hsumb).congr fun j ↦ by simp only [add_assoc]
    rw [← tsum_mul_left]
    exact hs1.tsum_le_tsum (fun j ↦ modifiedQuotient_tail_term_le hm hM n (j + N) (b (j + N + m)))
      (hs2.mul_left C₀)
  linarith

private lemma tsum_modifiedQuotient_tail_le {m : ℕ} (hm : 1 ≤ m) {ζ : ℂ}
    (hζ : ζ ∈ sphere (0 : ℂ) 1) {w : ℕ → ℕ → ℂ} (hw : ModifiedWeightArray m w)
    (f : ZeroWeightedDirichletSpace (Measure.dirac ζ) (m + 1)) (n : ℕ) :
    let g := localDouglasQuotient ζ f; let b := diskTaylorCoeff g
    let M := (modifiedWeightArray_exists_uniform_bound hw).choose
    ∑' j : ℕ, (Nat.choose (j + m) (m - 1) : ℝ) * ‖(1 - w n (j + m + 1)) * b (j + m)‖ ^ 2 ≤
      ((m : ℝ) * (1 + M) ^ 2) * weightedDirichletIntegral unitCircleMeasure m g := by
  intro g b M
  have hM := (modifiedWeightArray_exists_uniform_bound hw).choose_spec.2
  obtain ⟨hg_diff, hg_m, _, _⟩ := localDouglasQuotient_dirac_props hm hζ f
  have hsum_g := hasSum_weightedDirichletIntegral_unitCircleMeasure hg_diff hg_m
  have hterm_le := fun j ↦ modifiedQuotient_tail_term_le hm hM n j (b (j + m))
  rw [← hsum_g.tsum_eq, ← tsum_mul_left]
  exact Summable.tsum_le_tsum hterm_le
    ((hsum_g.summable.mul_left ((m : ℝ) * (1 + M) ^ 2)).of_nonneg_of_le
      (fun _ ↦ by positivity) hterm_le) (hsum_g.summable.mul_left _)

/-- **Corollary 3.5 (exact boundary limit)**: $D_{\delta_\zeta, m}(f - f_n) \to
|\text{localDouglasLimit }\zeta\,f|^2$ as $n \to \infty$ for $f_n(z) = (z - \zeta) g_n(z)$. -/
theorem tendsto_weightedDirichletIntegral_dirac_sub_mul_modifiedQuotientPoly {m : ℕ} (hm : 1 ≤ m)
    {ζ : ℂ} (hζ : ζ ∈ sphere (0 : ℂ) 1) {w : ℕ → ℕ → ℂ} (hw : ModifiedWeightArray m w)
    (f : ZeroWeightedDirichletSpace (Measure.dirac ζ) (m + 1)) :
    Tendsto (fun n : ℕ ↦ weightedDirichletIntegral (Measure.dirac ζ) m
      (f - fun z ↦ (z - ζ) * modifiedQuotientPoly m w n (localDouglasQuotient ζ f) z))
      atTop (𝓝 (‖localDouglasLimit ζ f‖ ^ 2)) := by
  simp_rw [weightedDirichletIntegral_dirac_sub_mul_modifiedQuotientPoly_eq hm hζ w hw f]
  simpa using (tendsto_const_nhds (x := ‖localDouglasLimit ζ f‖ ^ 2)).add
    (tendsto_tsum_modifiedQuotient_tail hm hζ hw f)

/-- **Corollary 3.5 (vanishing boundary limit)**: $D_{\delta_\zeta, m}(f - f_n) \to 0$
when $\text{localDouglasLimit }\zeta\,f = 0$. -/
theorem tendsto_weightedDirichletIntegral_dirac_sub_mul_modifiedQuotientPoly_zero {m : ℕ}
    (hm : 1 ≤ m) {ζ : ℂ} (hζ : ζ ∈ sphere (0 : ℂ) 1) {w : ℕ → ℕ → ℂ}
    (hw : ModifiedWeightArray m w) (f : ZeroWeightedDirichletSpace (Measure.dirac ζ) (m + 1))
    (ha : localDouglasLimit ζ f = 0) :
    Tendsto (fun n : ℕ ↦ weightedDirichletIntegral (Measure.dirac ζ) m
      (f - fun z ↦ (z - ζ) * modifiedQuotientPoly m w n (localDouglasQuotient ζ f) z))
      atTop (𝓝 0) := by
  simpa [ha] using tendsto_weightedDirichletIntegral_dirac_sub_mul_modifiedQuotientPoly hm hζ hw f

private theorem tendsto_weightedDirichletIntegral_dirac_sub_correctedQuotientPoly {m : ℕ}
    (hm : 1 ≤ m) {ζ : ℂ} (hζ : ζ ∈ sphere (0 : ℂ) 1) {w : ℕ → ℕ → ℂ}
    (hw : ModifiedWeightArray m w) (f : ZeroWeightedDirichletSpace (Measure.dirac ζ) (m + 1)) :
    Tendsto (fun n : ℕ ↦ weightedDirichletIntegral (Measure.dirac ζ) m
      (f - fun z ↦ localDouglasLimit ζ f +
        (z - ζ) * correctedQuotientPoly m w n (localDouglasQuotient ζ f) z))
      atTop (𝓝 0) := by
  simp_rw [weightedDirichletIntegral_dirac_sub_correctedQuotientPoly_eq hm hζ w hw f]
  exact tendsto_tsum_modifiedQuotient_tail hm hζ hw f

/-- **Corollary 3.6**: there exists $C_1 > 0$ depending only on `w` and `m` such that
$D_{\delta_\zeta, m}(f - f_n) \le C_1^2 D_{\delta_\zeta, m+1}(f)$ for all $n$,
$\zeta \in \mathbb{T}$, and $f \in \widehat{\mathcal{H}}_{\zeta, m+1}(\mathbb{D})$. -/
theorem exists_const_weightedDirichletIntegral_dirac_sub_mul_modifiedQuotientPoly_le {m : ℕ}
    (hm : 1 ≤ m) {w : ℕ → ℕ → ℂ} (hw : ModifiedWeightArray m w) :
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ {ζ : ℂ} (_hζ : ζ ∈ sphere (0 : ℂ) 1)
      (f : ZeroWeightedDirichletSpace (Measure.dirac ζ) (m + 1)) (n : ℕ),
      weightedDirichletIntegral (Measure.dirac ζ) m
          (f - fun z ↦ (z - ζ) * modifiedQuotientPoly m w n (localDouglasQuotient ζ f) z) ≤
        C₁ ^ 2 * weightedDirichletIntegral (Measure.dirac ζ) (m + 1) f := by
  let M := (modifiedWeightArray_exists_uniform_bound hw).choose
  have hM0 := (modifiedWeightArray_exists_uniform_bound hw).choose_spec.1
  refine ⟨Real.sqrt (1 + (m : ℝ) * (1 + M) ^ 2),
    Real.sqrt_pos.mpr (by positivity), fun {ζ} hζ f n ↦ ?_⟩
  rw [Real.sq_sqrt (by positivity),
    weightedDirichletIntegral_dirac_sub_mul_modifiedQuotientPoly_eq hm hζ w hw f]
  let g := localDouglasQuotient ζ f
  obtain ⟨hg_diff, hg_m, _, heq_succ⟩ := localDouglasQuotient_dirac_props hm hζ f
  have hsum_g := hasSum_weightedDirichletIntegral_unitCircleMeasure hg_diff hg_m
  have hlim_le : ‖localDouglasLimit ζ f‖ ^ 2 ≤ weightedDirichletIntegral unitCircleMeasure m g := by
    rw [show ‖localDouglasLimit ζ f‖ ^ 2 =
        (Nat.choose (0 + m) m : ℝ) * ‖diskTaylorCoeff g (0 + m)‖ ^ 2 by
      rw [zero_add, norm_diskTaylorCoeff_eq_of_recurrence hζ f le_rfl,
        Nat.choose_self, Nat.cast_one, one_mul]]
    exact (hsum_g.summable.le_tsum 0 (fun j _ ↦ by positivity)).trans_eq hsum_g.tsum_eq
  have htail_le := tsum_modifiedQuotient_tail_le hm hζ hw f n
  rw [heq_succ]; linarith

end BoundaryQuotientApproximation

/-! ### Polynomial Norm Comparison (Lemma 3.7) -/

section PolynomialComparison

private lemma weightedDirichletIntegral_dirac_poly_le_zero (n : ℕ) {ζ : ℂ}
    (hζ : ζ ∈ sphere (0 : ℂ) 1) (c : ℕ → ℂ) :
    let q : ℂ → ℂ := fun z ↦ ∑ k ∈ Finset.Icc 1 (n + 1), c k * z ^ k
    weightedDirichletIntegral (Measure.dirac ζ) 0 q ≤
      ((n + 1 : ℝ) * (Nat.choose (n + 1) 0 : ℝ)) *
        weightedDirichletIntegral unitCircleMeasure 0 q := by
  intro q
  have hζ1 : ‖ζ‖ = 1 := mem_sphere_zero_iff_norm.mp hζ
  have hσ : weightedDirichletIntegral unitCircleMeasure 0 q =
      ∑ k ∈ Finset.Icc 1 (n + 1), ‖c k‖ ^ 2 := by
    rw [weightedDirichletIntegral_unitCircleMeasure_sum_Icc 0 1 (n + 1),
      Nat.max_eq_right (Nat.zero_le 1)]
    exact Finset.sum_congr rfl fun _ _ ↦ by simp
  rw [Nat.choose_zero_right, Nat.cast_one, mul_one, hσ, weightedDirichletIntegral_def,
    eWeightedDirichletIntegral_zero]
  have hdirac_eq : ∀ r : {r : ℝ // r ∈ Set.Ico (0 : ℝ) 1},
      ∫⁻ η in sphere (0 : ℂ) 1, ENNReal.ofReal (‖q ((r.1 : ℂ) * η)‖ ^ 2) ∂Measure.dirac ζ =
        ENNReal.ofReal (‖q ((r.1 : ℂ) * ζ)‖ ^ 2) := fun r ↦ by
    have hcont : Continuous (fun η : ℂ ↦ ENNReal.ofReal (‖q ((r.1 : ℂ) * η)‖ ^ 2)) :=
      ENNReal.continuous_ofReal.comp ((continuous_norm.comp
        ((continuousOn_univ.mp (differentiableOn_sum_Icc 1 (n + 1) c univ).continuousOn).comp
          (continuous_const.mul continuous_id))).pow 2)
    rw [← lintegral_indicator isClosed_sphere.measurableSet,
      lintegral_dirac' _ (hcont.measurable.indicator isClosed_sphere.measurableSet),
      Set.indicator_of_mem hζ]
  simp_rw [hdirac_eq]
  have hr_le : ∀ r : {r : ℝ // r ∈ Set.Ico (0 : ℝ) 1},
      ‖q ((r.1 : ℂ) * ζ)‖ ^ 2 ≤ (n + 1 : ℝ) * ∑ k ∈ Finset.Icc 1 (n + 1), ‖c k‖ ^ 2 := fun r ↦ by
    have hnorm_sum : ‖q ((r.1 : ℂ) * ζ)‖ ≤ ∑ k ∈ Finset.Icc 1 (n + 1), ‖c k‖ := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
      rw [norm_mul, norm_pow, norm_mul, Complex.norm_of_nonneg r.2.1, hζ1, mul_one]
      exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ r.2.1 r.2.2.le)
    have hcs := sq_sum_finset_le (Finset.Icc 1 (n + 1)) (fun k ↦ ‖c k‖)
    rw [Nat.card_Icc, Nat.add_sub_cancel] at hcs; push_cast at hcs
    exact (pow_le_pow_left₀ (norm_nonneg _) hnorm_sum 2).trans hcs
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top
    (iSup_le fun r ↦ ENNReal.ofReal_le_ofReal (hr_le r))).trans_eq
    (ENNReal.toReal_ofReal (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)))

private lemma poly_boundary_factorization {m : ℕ} (hm : 1 ≤ m) (n : ℕ) (ζ : ℂ) (c' : ℕ → ℂ)
    (hc'_low : ∀ k, 1 ≤ k → k ≤ m → c' k = 0) (z : ℂ) :
    let d : ℕ → ℂ := fun k ↦ ∑ j ∈ Finset.Icc (k + 1) (n + m + 1), ζ ^ (j - (k + 1)) * c' j
    ∑ k ∈ Finset.Icc (m + 1) (n + m + 1), c' k * z ^ k =
      (ζ * d 0) + (z - ζ) * ∑ k ∈ Finset.Icc 0 (n + m), d k * z ^ k := by
  intro d
  have hmul : (z - ζ) * ∑ k ∈ Finset.Icc 0 (n + m), d k * z ^ k =
      (∑ k ∈ Finset.Icc 0 (n + m), d k * z ^ (k + 1)) -
        ∑ k ∈ Finset.Icc 0 (n + m), (ζ * d k) * z ^ k := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [pow_succ]; ring
  have h1 : ∑ k ∈ Finset.Icc 0 (n + m), d k * z ^ (k + 1) =
      (∑ k ∈ Finset.Icc 1 (n + m), d (k - 1) * z ^ k) + d (n + m) * z ^ (n + m + 1) := by
    nth_rw 1 [show n + m = (n + m - 1) + 1 by omega]
    rw [sum_Icc_eq_insert_right (Nat.zero_le (n + m - 1)), show n + m - 1 + 1 = n + m by omega,
      show Finset.Icc 1 (n + m) = Finset.Icc (0 + 1) (n + m - 1 + 1) by congr 1; omega,
      ← sum_Icc_shift_add 0 (n + m - 1) 1 (fun k ↦ d (k - 1) * z ^ k)]; simp
  have h2 : ∑ k ∈ Finset.Icc 0 (n + m), (ζ * d k) * z ^ k =
      ζ * d 0 + ∑ k ∈ Finset.Icc 1 (n + m), (ζ * d k) * z ^ k := by
    rw [sum_Icc_eq_insert_left (Nat.zero_le (n + m)), pow_zero, mul_one]
  have hdiff_d : ∀ k ∈ Finset.Icc 1 (n + m), d (k - 1) - ζ * d k = c' k := fun k hk ↦ by
    obtain ⟨hk1, hkm⟩ := Finset.mem_Icc.mp hk; dsimp [d]
    rw [show k - 1 + 1 = k by omega, sum_Icc_eq_insert_left (by omega : k ≤ n + m + 1),
      Nat.sub_self, pow_zero, one_mul, Finset.mul_sum]
    have htail_eq : ∑ j ∈ Finset.Icc (k + 1) (n + m + 1), ζ ^ (j - k) * c' j =
        ∑ j ∈ Finset.Icc (k + 1) (n + m + 1), ζ * (ζ ^ (j - (k + 1)) * c' j) :=
      Finset.sum_congr rfl fun j hj ↦ by
        have hj1 := (Finset.mem_Icc.mp hj).1
        rw [← mul_assoc, ← pow_succ', show j - (k + 1) + 1 = j - k by omega]
    rw [htail_eq, add_sub_cancel_right]
  have hmid : (∑ k ∈ Finset.Icc 1 (n + m), d (k - 1) * z ^ k) -
      ∑ k ∈ Finset.Icc 1 (n + m), (ζ * d k) * z ^ k = ∑ k ∈ Finset.Icc 1 (n + m), c' k * z ^ k := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k hk ↦ by rw [← sub_mul, hdiff_d k hk]
  have hhead_zero : ∑ k ∈ Finset.Icc 1 m, c' k * z ^ k = 0 := Finset.sum_eq_zero fun k hk ↦ by
    obtain ⟨hk1, hkm⟩ := Finset.mem_Icc.mp hk; rw [hc'_low k hk1 hkm, zero_mul]
  have hsplit_c' : ∑ k ∈ Finset.Icc 1 (n + m + 1), c' k * z ^ k =
      (∑ k ∈ Finset.Icc 1 m, c' k * z ^ k) +
        ∑ k ∈ Finset.Icc (m + 1) (n + m + 1), c' k * z ^ k := by
    rw [← Ico_add_one_eq_Icc, ← Ico_add_one_eq_Icc, ← Ico_add_one_eq_Icc,
      Finset.sum_Ico_consecutive (fun k ↦ c' k * z ^ k)
        (by omega : 1 ≤ m + 1) (by omega : m + 1 ≤ n + m + 1 + 1)]
  symm; rw [hmul, h1, h2]
  have hlin : (ζ * d 0) + ((∑ k ∈ Finset.Icc 1 (n + m), d (k - 1) * z ^ k) +
      d (n + m) * z ^ (n + m + 1) - (ζ * d 0 + ∑ k ∈ Finset.Icc 1 (n + m), (ζ * d k) * z ^ k)) =
      ∑ k ∈ Finset.Icc 1 (n + m + 1), c' k * z ^ k := by
    rw [sum_Icc_eq_insert_right (by omega : 1 ≤ n + m),
      show d (n + m) = c' (n + m + 1) by dsimp [d]; simp, ← hmid]; ring
  rw [hlin, hsplit_c', hhead_zero, zero_add]

private lemma weightedDirichletIntegral_dirac_poly_le_pos {m : ℕ} (hm : 1 ≤ m) (n : ℕ) {ζ : ℂ}
    (hζ : ζ ∈ sphere (0 : ℂ) 1) (c : ℕ → ℂ) :
    let q : ℂ → ℂ := fun z ↦ ∑ k ∈ Finset.Icc (m + 1) (n + m + 1), c k * z ^ k
    weightedDirichletIntegral (Measure.dirac ζ) m q ≤
      ((n + 1 : ℝ) * (Nat.choose (n + m + 1) m : ℝ)) *
        weightedDirichletIntegral unitCircleMeasure m q := by
  intro q; have hζ1 : ‖ζ‖ = 1 := mem_sphere_zero_iff_norm.mp hζ
  let c' : ℕ → ℂ := fun j ↦ if m + 1 ≤ j ∧ j ≤ n + m + 1 then c j else 0
  let d : ℕ → ℂ := fun k ↦ ∑ j ∈ Finset.Icc (k + 1) (n + m + 1), ζ ^ (j - (k + 1)) * c' j
  have hq_c' : ∀ z, q z = ∑ k ∈ Finset.Icc (m + 1) (n + m + 1), c' k * z ^ k := fun z ↦
    Finset.sum_congr rfl fun k hk ↦ by
      have hk' := Finset.mem_Icc.mp hk; dsimp [c']; rw [ite_eq_left_iff.mpr fun h ↦ absurd hk' h]
  have hrep : ∀ z ∈ ball (0 : ℂ) 1,
      q z = (ζ * d 0) + (z - ζ) * ∑ k ∈ Finset.Icc 0 (n + m), d k * z ^ k := fun z _ ↦ by
    rw [hq_c' z]; exact poly_boundary_factorization hm n ζ c'
      (fun k _ hkm ↦ by dsimp [c']; rw [ite_eq_right_iff.mpr fun h ↦ absurd h.1 (by omega)]) z
  rw [weightedDirichletIntegral_dirac_eq_of_factorization hm hζ
      (differentiableOn_sum_Icc 0 (n + m) d _)
      (eWeightedDirichletIntegral_unitCircleMeasure_sum_Icc_ne_top (m - 1) 0 (n + m) d) hrep,
    weightedDirichletIntegral_unitCircleMeasure_sum_Icc (m - 1) 0 (n + m),
    Nat.max_eq_left (Nat.zero_le _)]
  have hσ_eq : weightedDirichletIntegral unitCircleMeasure m q =
      ∑ j ∈ Finset.Icc (m + 1) (n + m + 1), (Nat.choose j m : ℝ) * ‖c j‖ ^ 2 := by
    dsimp [q]; rw [weightedDirichletIntegral_unitCircleMeasure_sum_Icc m (m + 1) (n + m + 1),
      Nat.max_eq_right (by omega : m ≤ m + 1)]
  have hdm_bound : ∀ k : ℕ, m ≤ k → k ≤ n + m →
      ‖d k‖ ^ 2 ≤ (n + 1 : ℝ) * weightedDirichletIntegral unitCircleMeasure m q := by
    intro k hkm hknm
    have hnorm_sum : ‖d k‖ ≤ ∑ j ∈ Finset.Icc (k + 1) (n + m + 1), ‖c' j‖ :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ by
        rw [norm_mul, norm_pow, hζ1, one_pow, one_mul])
    have hcs := sq_sum_finset_le (Finset.Icc (k + 1) (n + m + 1)) (fun j ↦ ‖c' j‖)
    rw [Nat.card_Icc, show n + m + 1 + 1 - (k + 1) = n + m + 1 - k by omega] at hcs
    have hsub_sum : ∑ j ∈ Finset.Icc (k + 1) (n + m + 1), ‖c' j‖ ^ 2 ≤
        ∑ j ∈ Finset.Icc (m + 1) (n + m + 1), (Nat.choose j m : ℝ) * ‖c j‖ ^ 2 := by
      refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc (by omega) le_rfl)
        fun _ _ _ ↦ sq_nonneg _).trans (Finset.sum_le_sum fun j hj ↦ ?_)
      have hj' := Finset.mem_Icc.mp hj
      rw [show ‖c' j‖ ^ 2 = ‖c j‖ ^ 2 by dsimp [c']; rw [ite_eq_left_iff.mpr fun h ↦ absurd hj' h]]
      exact le_mul_of_one_le_left (sq_nonneg _)
        (by exact_mod_cast Nat.choose_pos (by omega : m ≤ j))
    rw [hσ_eq]; exact ((pow_le_pow_left₀ (norm_nonneg _) hnorm_sum 2).trans hcs).trans
      (mul_le_mul (by exact_mod_cast (by omega : n + m + 1 - k ≤ n + 1))
        hsub_sum (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (by positivity))
  have hdk_le : ∀ k ∈ Finset.Icc (m - 1) (n + m),
      ‖d k‖ ^ 2 ≤ (n + 1 : ℝ) * weightedDirichletIntegral unitCircleMeasure m q := by
    intro k hk; obtain ⟨hk1, hk2⟩ := Finset.mem_Icc.mp hk
    by_cases hkm : m ≤ k
    · exact hdm_bound k hkm hk2
    · have hk_eq : k = m - 1 := by omega
      subst hk_eq
      have hdm1 : d (m - 1) = ζ * d m := by
        dsimp [d]; rw [Nat.sub_add_cancel hm, sum_Icc_eq_insert_left (by omega : m ≤ n + m + 1),
          show c' m = 0 by dsimp [c']; rw [ite_eq_right_iff.mpr fun h ↦ absurd h.1 (by omega)],
          mul_zero, zero_add, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hj1 := (Finset.mem_Icc.mp hj).1
        rw [← mul_assoc, ← pow_succ', show j - (m + 1) + 1 = j - m by omega]
      rw [hdm1, norm_mul, hζ1, one_mul]; exact hdm_bound m le_rfl (by omega)
  calc ∑ k ∈ Finset.Icc (m - 1) (n + m), (Nat.choose k (m - 1) : ℝ) * ‖d k‖ ^ 2
      ≤ ∑ k ∈ Finset.Icc (m - 1) (n + m), (Nat.choose k (m - 1) : ℝ) *
          ((n + 1 : ℝ) * weightedDirichletIntegral unitCircleMeasure m q) :=
        Finset.sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_left (hdk_le k hk) (Nat.cast_nonneg _)
    _ = ((n + 1 : ℝ) * (Nat.choose (n + m + 1) m : ℝ)) *
          weightedDirichletIntegral unitCircleMeasure m q := by
        rw [← Finset.sum_mul, show (∑ k ∈ Finset.Icc (m - 1) (n + m),
          (Nat.choose k (m - 1) : ℝ)) = (Nat.choose (n + m + 1) m : ℝ) from by
          exact_mod_cast sum_Icc_choose_pred_eq hm n]; ring

/-- **Polynomial norm comparison (Lemma 3.7)**: for any $m, n \in \mathbb{N}$,
$\zeta \in \mathbb{T}$, and polynomial $q(z) = \sum_{k=m+1}^{n+m+1} c_k z^k$,
$D_{\delta_\zeta, m}(q) \le (n + 1)\binom{n + m + 1}{m} D_{\sigma, m}(q)$. -/
theorem weightedDirichletIntegral_dirac_poly_le (m n : ℕ) {ζ : ℂ}
    (hζ : ζ ∈ sphere (0 : ℂ) 1) (c : ℕ → ℂ) :
    let q : ℂ → ℂ := fun z ↦ ∑ k ∈ Finset.Icc (m + 1) (n + m + 1), c k * z ^ k
    weightedDirichletIntegral (Measure.dirac ζ) m q ≤
      ((n + 1 : ℝ) * (Nat.choose (n + m + 1) m : ℝ)) *
        weightedDirichletIntegral unitCircleMeasure m q := by
  cases m with
  | zero => exact weightedDirichletIntegral_dirac_poly_le_zero n hζ c
  | succ p => exact weightedDirichletIntegral_dirac_poly_le_pos (Nat.succ_pos p) n hζ c

end PolynomialComparison

section MainConvergence

private lemma restrict_sphere_eq_self {μ : Measure ℂ} (hμ : μ (sphere (0 : ℂ) 1)ᶜ = 0) :
    μ.restrict (sphere (0 : ℂ) 1) = μ :=
  Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hμ)

/-- **Lemma 3.8(a), integrability**: $\zeta \mapsto D_{\delta_\zeta, m+1}(f)$ is
$\mu$-integrable for $f \in \widehat{\mathcal{H}}_{\mu, m+1}(\mathbb{D})$. -/
theorem integrable_weightedDirichletIntegral_dirac_succ {μ : Measure ℂ} [IsFiniteMeasure μ]
    (hμ : μ (sphere (0 : ℂ) 1)ᶜ = 0) (m : ℕ) (f : ZeroWeightedDirichletSpace μ (m + 1)) :
    Integrable (fun ζ ↦ weightedDirichletIntegral (Measure.dirac ζ) (m + 1) f) μ := by
  have hint_on := Complex.integrableOn_weightedDirichletIntegral_dirac_of_ne_top
    (by omega : 1 ≤ m + 1) f.differentiableOn f.eWeightedDirichletIntegral_ne_top
  rwa [IntegrableOn, restrict_sphere_eq_self hμ] at hint_on

/-- **Lemma 3.8(a), a.e. finiteness**: $D_{\delta_\zeta, m+1}(f) < \infty$ for $\mu$-a.e.
$\zeta \in \mathbb{T}$. -/
theorem ae_eWeightedDirichletIntegral_dirac_succ_ne_top {μ : Measure ℂ} [IsFiniteMeasure μ]
    (hμ : μ (sphere (0 : ℂ) 1)ᶜ = 0) (m : ℕ) (f : ZeroWeightedDirichletSpace μ (m + 1)) :
    ∀ᵐ ζ ∂μ, eWeightedDirichletIntegral (Measure.dirac ζ) (m + 1) f ≠ ⊤ := by
  have h1m : Fact ((-1 : ℝ) < ((m + 1 : ℕ) : ℝ) - 1) :=
    ⟨by linarith [show (1 : ℝ) ≤ (m + 1 : ℕ) from Nat.one_le_cast.mpr (by omega)]⟩
  have hΨ := measurable_ball_indicator_of_continuousOn (ENNReal.continuous_ofReal.comp_continuousOn
    ((differentiableOn_iteratedDeriv f.differentiableOn (m + 1)).continuousOn.norm.pow 2))
  have hp : Measurable (fun p : ℂ × ℂ ↦ ENNReal.ofReal (_root_.poissonKernel 0 p.1 p.2)) := by
    refine Measurable.ennreal_ofReal ?_; simp_rw [_root_.poissonKernel_def, sub_zero]
    exact (((continuous_norm.comp continuous_snd).pow 2).sub
      ((continuous_norm.comp continuous_fst).pow 2)).measurable.div
      ((continuous_norm.comp (continuous_snd.sub continuous_fst)).pow 2).measurable
  have hmeas : AEMeasurable (fun ζ ↦ eWeightedDirichletIntegral (Measure.dirac ζ) (m + 1) f) μ :=
    (measurable_const.mul (hp.mul (hΨ.comp measurable_fst)).lintegral_prod_left).aemeasurable.congr
      ((ae_iff.mpr hμ).mono fun _ hζ ↦
        (eWeightedDirichletIntegral_dirac_kernel_eq (by omega : 1 ≤ m + 1)
          f.differentiableOn hζ).symm)
  have hlt : ∫⁻ ζ, eWeightedDirichletIntegral (Measure.dirac ζ) (m + 1) f ∂μ < ⊤ := by
    have hset : ∫⁻ ζ in sphere (0 : ℂ) 1,
        eWeightedDirichletIntegral (Measure.dirac ζ) (m + 1) f ∂μ =
        ∫⁻ ζ, eWeightedDirichletIntegral (Measure.dirac ζ) (m + 1) f ∂μ := by
      congr 1; exact restrict_sphere_eq_self hμ
    rw [← hset, ← Complex.eWeightedDirichletIntegral_eq_lintegral_dirac μ (by omega : 1 ≤ m + 1)
      f.differentiableOn]
    exact f.eWeightedDirichletIntegral_ne_top.lt_top
  exact (ae_lt_top' hmeas hlt.ne).mono fun _ h ↦ h.ne

private def diffMidPoly (m : ℕ) (w : ℕ → ℕ → ℂ) (n : ℕ) (ζ : ℂ) (b : ℕ → ℂ) (z : ℂ) : ℂ :=
  ∑ k ∈ Finset.Icc (m + 1) (n + m), (ζ * (w n k - w n (k + 1)) * b k) * z ^ k

private lemma differentiableOn_diffMidPoly (m : ℕ) (w : ℕ → ℕ → ℂ) (n : ℕ) (ζ : ℂ) (b : ℕ → ℂ)
    (s : Set ℂ) : DifferentiableOn ℂ (diffMidPoly m w n ζ b) s :=
  differentiableOn_sum_Icc (m + 1) (n + m) _ s

private lemma diffMidPoly_eq_sum_Icc_succ (m N n : ℕ) (hnN : N ≤ n) (w : ℕ → ℕ → ℂ) (ζ : ℂ)
    (b : ℕ → ℂ) (hb : ∀ k, N + m + 1 ≤ k → k ≤ n + m → b k = 0) :
    diffMidPoly m w n ζ b = fun z ↦ ∑ k ∈ Finset.Icc (m + 1) (N + m + 1),
      (if k ≤ N + m then ζ * (w n k - w n (k + 1)) * b k else 0) * z ^ k := by
  ext z; dsimp [diffMidPoly]
  have htail_zero : ∑ k ∈ Finset.Ico (N + m + 1) (n + m + 1),
      (ζ * (w n k - w n (k + 1)) * b k) * z ^ k = 0 := Finset.sum_eq_zero fun k hk ↦ by
    obtain ⟨h1, h2⟩ := Finset.mem_Ico.mp hk; rw [hb k h1 (by omega), mul_zero, zero_mul]
  rw [← Ico_add_one_eq_Icc (m + 1) (n + m), ← Finset.sum_Ico_consecutive _
    (by omega : m + 1 ≤ N + m + 1) (by omega : N + m + 1 ≤ n + m + 1),
    htail_zero, add_zero, Ico_add_one_eq_Icc (m + 1) (N + m)]
  rcases N with _ | N'
  · simp [show ¬(m + 1 ≤ m) by omega]
  · rw [show N' + 1 + m + 1 = (N' + 1 + m) + 1 by omega,
      sum_Icc_eq_insert_right (by omega : m + 1 ≤ N' + 1 + m),
      ite_eq_right_iff.mpr fun h ↦ absurd h (by omega), zero_mul, add_zero]
    exact Finset.sum_congr rfl fun k hk ↦ by
      have hk_le := (Finset.mem_Icc.mp hk).2; rw [ite_eq_left_iff.mpr fun h ↦ absurd hk_le h]

private lemma weightedDirichletIntegral_dirac_diffMidPoly_le_cutoff (m N n : ℕ) (hnN : N ≤ n)
    {ζ : ℂ} (hζ : ζ ∈ sphere (0 : ℂ) 1) (w : ℕ → ℕ → ℂ) (b : ℕ → ℂ)
    (hb : ∀ k, N + m + 1 ≤ k → k ≤ n + m → b k = 0) :
    weightedDirichletIntegral (Measure.dirac ζ) m (diffMidPoly m w n ζ b) ≤
      ((N + 1 : ℝ) * (Nat.choose (N + m + 1) m : ℝ)) * ∑ k ∈ Finset.Icc (m + 1) (N + m),
        (Nat.choose k m : ℝ) * ‖w n k - w n (k + 1)‖ ^ 2 * ‖b k‖ ^ 2 := by
  have hζ1 : ‖ζ‖ = 1 := mem_sphere_zero_iff_norm.mp hζ
  let c : ℕ → ℂ := fun k ↦ if k ≤ N + m then ζ * (w n k - w n (k + 1)) * b k else 0
  rw [diffMidPoly_eq_sum_Icc_succ m N n hnN w ζ b hb]
  refine (weightedDirichletIntegral_dirac_poly_le m N hζ c).trans_eq ?_
  congr 1; rw [weightedDirichletIntegral_unitCircleMeasure_sum_Icc m (m + 1) (N + m + 1),
    Nat.max_eq_right (by omega : m ≤ m + 1)]
  rcases N with _ | N'
  · simp [c]
  · rw [show N' + 1 + m + 1 = (N' + 1 + m) + 1 by omega,
      sum_Icc_eq_insert_right (by omega : m + 1 ≤ N' + 1 + m),
      show (Nat.choose (N' + 1 + m + 1) m : ℝ) * ‖c (N' + 1 + m + 1)‖ ^ 2 = 0 by
        dsimp [c]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by omega), norm_zero, sq,
          mul_zero, mul_zero], add_zero]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_le := (Finset.mem_Icc.mp hk).2
    dsimp [c]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hk_le h, norm_mul, norm_mul, hζ1,
      one_mul, mul_pow]; ring

private lemma eWeightedDirichletIntegral_dirac_diffMidPoly_ne_top {m : ℕ} (hm : 1 ≤ m) {ζ : ℂ}
    (hζ : ζ ∈ sphere (0 : ℂ) 1) (w : ℕ → ℕ → ℂ) (n : ℕ) (b : ℕ → ℂ) :
    eWeightedDirichletIntegral (Measure.dirac ζ) m (diffMidPoly m w n ζ b) ≠ ⊤ := by
  let c : ℕ → ℂ := fun k ↦ if m + 1 ≤ k ∧ k ≤ n + m then ζ * (w n k - w n (k + 1)) * b k else 0
  let d : ℕ → ℂ := fun k ↦ ∑ j ∈ Finset.Icc (k + 1) (n + m + 1), ζ ^ (j - (k + 1)) * c j
  refine eWeightedDirichletIntegral_dirac_ne_top_of_factorization (α := ζ * d 0) hm hζ
    (differentiableOn_sum_Icc 0 (n + m) d _)
    (eWeightedDirichletIntegral_unitCircleMeasure_sum_Icc_ne_top (m - 1) 0 (n + m) d) fun z _ ↦ ?_
  rw [congrFun (diffMidPoly_eq_sum_Icc_succ m n n le_rfl w ζ b fun _ h1 h2 ↦ by omega) z]
  refine (Finset.sum_congr rfl fun k hk ↦ ?_).trans (poly_boundary_factorization hm n ζ c
    (fun k _ hkm ↦ by dsimp [c]; rw [ite_eq_right_iff.mpr fun h ↦ by omega]) z)
  have hk_ge := (Finset.mem_Icc.mp hk).1
  by_cases hkn : k ≤ n + m <;> simp [c, hkn, show ¬(k ≤ m) by omega]

private lemma correctedQuotientPoly_sub_modifiedTaylorPoly_eq {m : ℕ} (hm : 1 ≤ m)
    {ζ : ℂ} (hζ : ζ ∈ sphere (0 : ℂ) 1) (w : ℕ → ℕ → ℂ)
    (f : ZeroWeightedDirichletSpace (Measure.dirac ζ) (m + 1)) (n : ℕ) (z : ℂ) :
    let a := localDouglasLimit ζ f
    let g := localDouglasQuotient ζ f
    let b := diskTaylorCoeff g
    (a + (z - ζ) * correctedQuotientPoly m w n g z) - modifiedTaylorPoly m w n f z =
      (ζ * (1 - w n (m + 1)) * b m) * z ^ m +
        (diffMidPoly m w n ζ b z + (ζ * w n (n + m + 1) * b (n + m + 1)) * z ^ (n + m + 1)) := by
  intro a g b
  have hrec0 : a = ζ * b 0 := (localDouglas_coeff_recurrence hζ f).1
  have hrec1 : ∀ k, 1 ≤ k → k ≤ m → b (k - 1) = ζ * b k :=
    (localDouglas_coeff_recurrence hζ f).2.1
  have hrec2 : ∀ k, m + 1 ≤ k → b (k - 1) - ζ * b k = diskTaylorCoeff f k :=
    (localDouglas_coeff_recurrence hζ f).2.2
  have hhead : a + (z - ζ) * ∑ k ∈ Finset.range m, b k * z ^ k = b (m - 1) * z ^ m := by
    have hmul : (z - ζ) * ∑ k ∈ Finset.range m, b k * z ^ k =
        (∑ k ∈ Finset.range m, b k * z ^ (k + 1)) - ∑ k ∈ Finset.range m, (ζ * b k) * z ^ k := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [pow_succ]; ring
    have h1 : ∑ k ∈ Finset.range m, b k * z ^ (k + 1) =
        (∑ k ∈ Finset.range (m - 1), b k * z ^ (k + 1)) + b (m - 1) * z ^ m := by
      nth_rw 1 [show m = (m - 1) + 1 by omega]; rw [Finset.sum_range_succ, Nat.sub_add_cancel hm]
    have h2 : ∑ k ∈ Finset.range m, (ζ * b k) * z ^ k =
        ζ * b 0 + ∑ k ∈ Finset.range (m - 1), (ζ * b (k + 1)) * z ^ (k + 1) := by
      nth_rw 1 [show m = (m - 1) + 1 by omega]
      rw [Finset.sum_range_succ', pow_zero, mul_one, add_comm]
    have hmid : (∑ k ∈ Finset.range (m - 1), b k * z ^ (k + 1)) -
        ∑ k ∈ Finset.range (m - 1), (ζ * b (k + 1)) * z ^ (k + 1) = 0 := by
      rw [← Finset.sum_sub_distrib]; refine Finset.sum_eq_zero fun k hk ↦ ?_
      have hk_lt := Finset.mem_range.mp hk
      have hbk := hrec1 (k + 1) (by omega) (by omega)
      rw [Nat.add_sub_cancel] at hbk; rw [← sub_mul, hbk, sub_self, zero_mul]
    rw [hmul, h1, h2, hrec0]; linear_combination hmid
  have hgn : (z - ζ) * modifiedQuotientPoly m w n g z =
      (-ζ * w n (m + 1) * b m) * z ^ m +
        (∑ k ∈ Finset.Icc (m + 1) (n + m),
          (w n k * b (k - 1) - ζ * w n (k + 1) * b k) * z ^ k) +
        (w n (n + m + 1) * b (n + m)) * z ^ (n + m + 1) := by
    dsimp [modifiedQuotientPoly, b]; rw [Finset.mul_sum]
    have hsplit : ∑ k ∈ Finset.Icc m (n + m),
        (z - ζ) * (w n (k + 1) * diskTaylorCoeff g k * z ^ k) =
        (∑ k ∈ Finset.Icc m (n + m), (w n (k + 1) * diskTaylorCoeff g k * z ^ k) * z) -
          ∑ k ∈ Finset.Icc m (n + m), ζ * (w n (k + 1) * diskTaylorCoeff g k * z ^ k) := by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun k _ ↦ by ring
    have h1 : ∑ k ∈ Finset.Icc m (n + m), (w n (k + 1) * diskTaylorCoeff g k * z ^ k) * z =
        (∑ k ∈ Finset.Icc (m + 1) (n + m), w n k * diskTaylorCoeff g (k - 1) * z ^ k) +
          (w n (n + m + 1) * diskTaylorCoeff g (n + m)) * z ^ (n + m + 1) := by
      rcases n with _ | n'
      · simp [pow_succ, mul_assoc]
      · rw [show n' + 1 + m = (n' + m) + 1 by omega,
          sum_Icc_eq_insert_right (by omega : m ≤ n' + m),
          ← sum_Icc_shift_add m (n' + m) 1
            (fun k ↦ w (n' + 1) k * diskTaylorCoeff g (k - 1) * z ^ k),
          show n' + m + 1 = n' + 1 + m by omega]
        congr 1
        · exact Finset.sum_congr rfl fun k _ ↦ by simp [pow_succ]; ring
        · rw [show n' + 1 + m + 1 = (n' + 1 + m) + 1 by omega, pow_succ]; ring
    have h2 : ∑ k ∈ Finset.Icc m (n + m), ζ * (w n (k + 1) * diskTaylorCoeff g k * z ^ k) =
        (ζ * w n (m + 1) * diskTaylorCoeff g m) * z ^ m +
          ∑ k ∈ Finset.Icc (m + 1) (n + m), (ζ * w n (k + 1) * diskTaylorCoeff g k) * z ^ k := by
      rw [sum_Icc_eq_insert_left (Nat.le_add_left m n)]
      exact congrArg₂ (· + ·) (by ring) (Finset.sum_congr rfl fun k _ ↦ by ring)
    have hmid : (∑ k ∈ Finset.Icc (m + 1) (n + m), w n k * diskTaylorCoeff g (k - 1) * z ^ k) -
        ∑ k ∈ Finset.Icc (m + 1) (n + m), (ζ * w n (k + 1) * diskTaylorCoeff g k) * z ^ k =
        ∑ k ∈ Finset.Icc (m + 1) (n + m),
          (w n k * diskTaylorCoeff g (k - 1) - ζ * w n (k + 1) * diskTaylorCoeff g k) * z ^ k := by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hsplit, h1, h2]; linear_combination hmid
  have hpn : modifiedTaylorPoly m w n f z =
      (∑ k ∈ Finset.Icc (m + 1) (n + m), w n k * diskTaylorCoeff f k * z ^ k) +
        w n (n + m + 1) * diskTaylorCoeff f (n + m + 1) * z ^ (n + m + 1) := by
    dsimp [modifiedTaylorPoly]; rcases n with _ | n'
    · simp
    · rw [show m + (n' + 1) + 1 = (n' + 1 + m) + 1 by omega,
        sum_Icc_eq_insert_right (by omega : m + 1 ≤ n' + 1 + m)]
  have hmid_sub : (∑ k ∈ Finset.Icc (m + 1) (n + m),
      (w n k * b (k - 1) - ζ * w n (k + 1) * b k) * z ^ k) -
      ∑ k ∈ Finset.Icc (m + 1) (n + m), w n k * diskTaylorCoeff f k * z ^ k =
      diffMidPoly m w n ζ b z := by
    rw [← Finset.sum_sub_distrib]; dsimp [diffMidPoly]
    exact Finset.sum_congr rfl fun k hk ↦ by rw [← hrec2 k (Finset.mem_Icc.mp hk).1]; ring
  have htop_sub : (w n (n + m + 1) * b (n + m)) * z ^ (n + m + 1) -
      w n (n + m + 1) * diskTaylorCoeff f (n + m + 1) * z ^ (n + m + 1) =
      (ζ * w n (n + m + 1) * b (n + m + 1)) * z ^ (n + m + 1) := by
    have hbk := hrec2 (n + m + 1) (by omega); rw [Nat.add_sub_cancel] at hbk; rw [← hbk]; ring
  have hhead_sub : b (m - 1) * z ^ m + (-ζ * w n (m + 1) * b m) * z ^ m =
      (ζ * (1 - w n (m + 1)) * b m) * z ^ m := by rw [hrec1 m hm le_rfl]; ring
  have htot : a + (z - ζ) * correctedQuotientPoly m w n g z =
      (a + (z - ζ) * ∑ k ∈ Finset.range m, b k * z ^ k) +
        (z - ζ) * modifiedQuotientPoly m w n g z := by dsimp [correctedQuotientPoly]; ring
  rw [htot, hhead, hgn, hpn]; linear_combination hhead_sub + hmid_sub + htop_sub

private lemma weightedDirichletIntegral_dirac_diffMidPoly_le_of_bound {m : ℕ} {ζ : ℂ}
    (hζ : ζ ∈ sphere (0 : ℂ) 1) {w : ℕ → ℕ → ℂ} {L : ℝ}
    (hL : ∀ n k, m + 1 ≤ k → k < m + n + 1 →
      ‖w n (k + 1) - w n k‖ ≤ L / Real.sqrt ((n + 1 : ℝ) * (Nat.choose (m + n + 1) m : ℝ)))
    (b : ℕ → ℂ) (n : ℕ) :
    weightedDirichletIntegral (Measure.dirac ζ) m (diffMidPoly m w n ζ b) ≤
      L ^ 2 * ∑ k ∈ Finset.Icc (m + 1) (n + m), (Nat.choose k m : ℝ) * ‖b k‖ ^ 2 := by
  have hden_pos : 0 < (n + 1 : ℝ) * (Nat.choose (n + m + 1) m : ℝ) := by
    have : (0 : ℝ) < Nat.choose (n + m + 1) m := by
      exact_mod_cast Nat.choose_pos (by omega : m ≤ n + m + 1)
    positivity
  refine (weightedDirichletIntegral_dirac_diffMidPoly_le_cutoff m n n le_rfl hζ w b
    fun _ h1 h2 ↦ by omega).trans ?_
  rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_le_sum fun k hk ↦ ?_
  simp only [Finset.mem_Icc] at hk
  have h1 := hL n k hk.1 (by omega : k < m + n + 1); rw [norm_sub_rev, add_comm m n] at h1
  have hmul_le : ((n + 1 : ℝ) * (Nat.choose (n + m + 1) m : ℝ)) * ‖w n k - w n (k + 1)‖ ^ 2 ≤
      L ^ 2 :=
    (mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ (norm_nonneg _) h1 2).trans_eq
      (by rw [div_pow, Real.sq_sqrt hden_pos.le])) hden_pos.le).trans_eq
      (mul_div_cancel₀ _ hden_pos.ne')
  calc ((n + 1 : ℝ) * (Nat.choose (n + m + 1) m : ℝ)) *
        ((Nat.choose k m : ℝ) * ‖w n k - w n (k + 1)‖ ^ 2 * ‖b k‖ ^ 2)
      = (((n + 1 : ℝ) * (Nat.choose (n + m + 1) m : ℝ)) * ‖w n k - w n (k + 1)‖ ^ 2) *
          ((Nat.choose k m : ℝ) * ‖b k‖ ^ 2) := by ring
    _ ≤ L ^ 2 * ((Nat.choose k m : ℝ) * ‖b k‖ ^ 2) :=
        mul_le_mul_of_nonneg_right hmul_le (by positivity)

private lemma weightedDirichletIntegral_dirac_smul_pow_add_succ {m : ℕ} (hm : 1 ≤ m) {ζ : ℂ}
    (hζ : ζ ∈ sphere (0 : ℂ) 1) (n : ℕ) (c : ℂ) :
    weightedDirichletIntegral (Measure.dirac ζ) m (fun z : ℂ ↦ c * z ^ (n + m + 1)) =
      ‖c‖ ^ 2 * (Nat.choose (n + m + 1) m : ℝ) := by
  have hsmul : (fun z : ℂ ↦ c * z ^ (n + m + 1)) = c • (fun z : ℂ ↦ z ^ (n + m + 1)) := rfl
  rw [weightedDirichletIntegral_def, hsmul,
    Complex.WeightedDirichletSpace.eWeightedDirichletIntegral_smul_fun,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg _), ← weightedDirichletIntegral_def,
    weightedDirichletIntegral_dirac_pow_add_succ hm hζ n]

private lemma dirac_sub_modifiedTaylorPoly_split {m : ℕ} (hm : 1 ≤ m)
    {ζ : ℂ} (hζ : ζ ∈ sphere (0 : ℂ) 1) (w : ℕ → ℕ → ℂ)
    (f : ZeroWeightedDirichletSpace (Measure.dirac ζ) (m + 1)) (n : ℕ) :
    let a := localDouglasLimit ζ f; let g := localDouglasQuotient ζ f; let b := diskTaylorCoeff g
    eWeightedDirichletIntegral (Measure.dirac ζ) m (f - modifiedTaylorPoly m w n f) ≠ ⊤ ∧
      weightedDirichletIntegral (Measure.dirac ζ) m (f - modifiedTaylorPoly m w n f) ≤
        4 * weightedDirichletIntegral (Measure.dirac ζ) m
            (f - fun z ↦ a + (z - ζ) * correctedQuotientPoly m w n g z) +
          4 * weightedDirichletIntegral (Measure.dirac ζ) m
            (fun z ↦ (ζ * (1 - w n (m + 1)) * b m) * z ^ m) +
          4 * weightedDirichletIntegral (Measure.dirac ζ) m (diffMidPoly m w n ζ b) +
          4 * weightedDirichletIntegral (Measure.dirac ζ) m
            (fun z ↦ (ζ * w n (n + m + 1) * b (n + m + 1)) * z ^ (n + m + 1)) := by
  intro a g b
  let u₁ : ℂ → ℂ := f - fun z ↦ a + (z - ζ) * correctedQuotientPoly m w n g z
  let u₂ : ℂ → ℂ := (ζ * (1 - w n (m + 1)) * b m) • (fun z : ℂ ↦ z ^ m)
  let u₃ : ℂ → ℂ := diffMidPoly m w n ζ b
  let u₄ : ℂ → ℂ := (ζ * w n (n + m + 1) * b (n + m + 1)) • (fun z : ℂ ↦ z ^ (n + m + 1))
  have heq : f - modifiedTaylorPoly m w n f = (u₁ + u₂) + (u₃ + u₄) := by
    ext z; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, u₁, u₂, u₃, u₄]
    have hsub := correctedQuotientPoly_sub_modifiedTaylorPoly_eq hm hζ w f n z
    dsimp [a, g, b] at hsub ⊢; linear_combination hsub
  have hd1 : DifferentiableOn ℂ u₁ (ball 0 1) := f.differentiableOn.sub
    ((differentiableOn_const a).add ((differentiableOn_id.sub (differentiableOn_const ζ)).mul
      (differentiableOn_correctedQuotientPoly m w n g _)))
  have hd2 : DifferentiableOn ℂ u₂ (ball 0 1) :=
    (differentiableOn_const _).mul (differentiableOn_pow m)
  have hd3 : DifferentiableOn ℂ u₃ (ball 0 1) := differentiableOn_diffMidPoly m w n ζ b _
  have hd4 : DifferentiableOn ℂ u₄ (ball 0 1) :=
    (differentiableOn_const _).mul (differentiableOn_pow (n + m + 1))
  have hf1 := eWeightedDirichletIntegral_dirac_sub_correctedQuotientPoly_ne_top hm hζ w f n
  have hf2 : eWeightedDirichletIntegral (Measure.dirac ζ) m u₂ ≠ ⊤ := by
    rw [Complex.WeightedDirichletSpace.eWeightedDirichletIntegral_smul_fun,
      eWeightedDirichletIntegral_dirac_pow_self hm hζ]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (by simp)
  have hf3 := eWeightedDirichletIntegral_dirac_diffMidPoly_ne_top hm hζ w n b
  have hf4 : eWeightedDirichletIntegral (Measure.dirac ζ) m u₄ ≠ ⊤ := by
    rw [Complex.WeightedDirichletSpace.eWeightedDirichletIntegral_smul_fun]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (eWeightedDirichletIntegral_dirac_pow_add_succ_ne_top hm hζ n)
  have hf12 := Complex.WeightedDirichletSpace.eWeightedDirichletIntegral_add_ne_top hd1 hd2 hf1 hf2
  have hf34 := Complex.WeightedDirichletSpace.eWeightedDirichletIntegral_add_ne_top hd3 hd4 hf3 hf4
  rw [heq]; refine ⟨Complex.WeightedDirichletSpace.eWeightedDirichletIntegral_add_ne_top
    (hd1.add hd2) (hd3.add hd4) hf12 hf34, ?_⟩
  have h12 := weightedDirichletIntegral_dirac_add_le hd1 hd2 hf1 hf2
  have h34 := weightedDirichletIntegral_dirac_add_le hd3 hd4 hf3 hf4
  have h1234 := weightedDirichletIntegral_dirac_add_le (hd1.add hd2) (hd3.add hd4) hf12 hf34
  dsimp only [u₁, u₂, u₃, u₄] at h12 h34 h1234 ⊢
  simp only [Pi.smul_def, smul_eq_mul] at h12 h34 h1234 ⊢; linarith

/-- **Lemma 3.8(b), uniform domination**: there exists $C > 0$ depending only on `w` and `m`
such that for every $\zeta \in \mathbb{T}$ and
$f \in \widehat{\mathcal{H}}_{\zeta, m+1}(\mathbb{D})$,
$D_{\delta_\zeta, m}(f - p_n) \le C^2 D_{\delta_\zeta, m+1}(f)$ for all $n \in \mathbb{N}$. -/
theorem exists_const_weightedDirichletIntegral_dirac_sub_modifiedTaylorPoly_le {m : ℕ}
    (hm : 1 ≤ m) {w : ℕ → ℕ → ℂ} (hw : ModifiedWeightArray m w) :
    ∃ C : ℝ, 0 < C ∧ ∀ {ζ : ℂ} (_hζ : ζ ∈ sphere (0 : ℂ) 1)
      (f : ZeroWeightedDirichletSpace (Measure.dirac ζ) (m + 1)) (n : ℕ),
      weightedDirichletIntegral (Measure.dirac ζ) m (f - modifiedTaylorPoly m w n f) ≤
        C ^ 2 * weightedDirichletIntegral (Measure.dirac ζ) (m + 1) f := by
  let M := (modifiedWeightArray_exists_uniform_bound hw).choose
  have hM0 := (modifiedWeightArray_exists_uniform_bound hw).choose_spec.1
  have hM := (modifiedWeightArray_exists_uniform_bound hw).choose_spec.2
  obtain ⟨L, hL0, hL⟩ := hw.2.2.2
  let Csq : ℝ := 4 * ((m : ℝ) * (1 + M) ^ 2 + (1 + M) ^ 2 + L ^ 2 + M ^ 2) + 1
  refine ⟨Real.sqrt Csq, Real.sqrt_pos.mpr (by dsimp [Csq]; positivity), fun {ζ} hζ f n ↦ ?_⟩
  rw [Real.sq_sqrt (by dsimp [Csq]; positivity)]
  have hζ1 : ‖ζ‖ = 1 := mem_sphere_zero_iff_norm.mp hζ
  let g := localDouglasQuotient ζ f; let b := diskTaylorCoeff g
  obtain ⟨hg_diff, hg_m, _, heq_succ⟩ := localDouglasQuotient_dirac_props hm hζ f
  have hsum_g := hasSum_weightedDirichletIntegral_unitCircleMeasure hg_diff hg_m
  have hsplit := (dirac_sub_modifiedTaylorPoly_split hm hζ w f n).2
  have hb1 : weightedDirichletIntegral (Measure.dirac ζ) m
      (f - fun z ↦ localDouglasLimit ζ f + (z - ζ) * correctedQuotientPoly m w n g z) ≤
      ((m : ℝ) * (1 + M) ^ 2) * weightedDirichletIntegral unitCircleMeasure m g := by
    rw [weightedDirichletIntegral_dirac_sub_correctedQuotientPoly_eq hm hζ w hw f]
    exact tsum_modifiedQuotient_tail_le hm hζ hw f n
  have hb2 : weightedDirichletIntegral (Measure.dirac ζ) m
      (fun z ↦ (ζ * (1 - w n (m + 1)) * b m) * z ^ m) ≤
      (1 + M) ^ 2 * weightedDirichletIntegral unitCircleMeasure m g := by
    rw [weightedDirichletIntegral_dirac_monomial hm hζ, norm_mul, norm_mul, hζ1, one_mul, mul_pow]
    have hw_norm : ‖1 - w n (m + 1)‖ ^ 2 ≤ (1 + M) ^ 2 := pow_le_pow_left₀ (norm_nonneg _)
      ((norm_sub_le _ _).trans (by have := hM n (m + 1) le_rfl; simp; linarith)) 2
    have h0_le : ‖b m‖ ^ 2 ≤ weightedDirichletIntegral unitCircleMeasure m g := by
      have h0 := hsum_g.summable.le_tsum 0 (fun j _ ↦ by positivity)
      rwa [hsum_g.tsum_eq, zero_add, Nat.choose_self, Nat.cast_one, one_mul] at h0
    exact mul_le_mul hw_norm h0_le (sq_nonneg _) (by positivity)
  have hb3 : weightedDirichletIntegral (Measure.dirac ζ) m (diffMidPoly m w n ζ b) ≤
      L ^ 2 * weightedDirichletIntegral unitCircleMeasure m g := by
    refine (weightedDirichletIntegral_dirac_diffMidPoly_le_of_bound hζ hL b n).trans
      (mul_le_mul_of_nonneg_left ?_ (sq_nonneg L))
    rw [show m + 1 = 1 + m by omega,
      ← sum_Icc_shift_add 1 n m (fun k ↦ (Nat.choose k m : ℝ) * ‖b k‖ ^ 2), ← hsum_g.tsum_eq]
    exact hsum_g.summable.sum_le_tsum (Finset.Icc 1 n) (fun _ _ ↦ by positivity)
  have hb4 : weightedDirichletIntegral (Measure.dirac ζ) m
      (fun z ↦ (ζ * w n (n + m + 1) * b (n + m + 1)) * z ^ (n + m + 1)) ≤
      M ^ 2 * weightedDirichletIntegral unitCircleMeasure m g := by
    rw [weightedDirichletIntegral_dirac_smul_pow_add_succ hm hζ n, norm_mul, norm_mul, hζ1,
      one_mul, mul_pow, mul_assoc, mul_comm (‖b (n + m + 1)‖ ^ 2)]
    have hterm_le : (Nat.choose (n + m + 1) m : ℝ) * ‖b (n + m + 1)‖ ^ 2 ≤
        weightedDirichletIntegral unitCircleMeasure m g := by
      have h0 := hsum_g.summable.le_tsum (n + 1) (fun j _ ↦ by positivity)
      rwa [hsum_g.tsum_eq, show n + 1 + m = n + m + 1 by omega] at h0
    exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (hM n (n + m + 1) (by omega)) 2)
      hterm_le (by positivity) (sq_nonneg M)
  have hDg_nonneg := weightedDirichletIntegral_nonneg unitCircleMeasure m g
  dsimp [Csq]; rw [heq_succ]; linarith

private lemma tendsto_weightedDirichletIntegral_dirac_diffMidPoly {m : ℕ} (hm : 1 ≤ m) {ζ : ℂ}
    (hζ : ζ ∈ sphere (0 : ℂ) 1) {w : ℕ → ℕ → ℂ} (hw : ModifiedWeightArray m w)
    (f : ZeroWeightedDirichletSpace (Measure.dirac ζ) (m + 1)) :
    Tendsto (fun n : ℕ ↦ weightedDirichletIntegral (Measure.dirac ζ) m
      (diffMidPoly m w n ζ (diskTaylorCoeff (localDouglasQuotient ζ f)))) atTop (𝓝 0) := by
  obtain ⟨L, hL0, hL⟩ := hw.2.2.2; let g := localDouglasQuotient ζ f; let b := diskTaylorCoeff g
  obtain ⟨hg_diff, hg_m, _, _⟩ := localDouglasQuotient_dirac_props hm hζ f
  have hsumb : Summable (fun j : ℕ ↦ (Nat.choose (j + m) m : ℝ) * ‖b (j + m)‖ ^ 2) :=
    (eWeightedDirichletIntegral_unitCircleMeasure_ne_top_iff m hg_diff).mp hg_m
  rw [Metric.tendsto_atTop]; intro ε hε
  have ht' : Tendsto (fun N : ℕ ↦ ∑' j : ℕ, (Nat.choose (j + N + m) m : ℝ) * ‖b (j + N + m)‖ ^ 2)
      atTop (𝓝 0) :=
    (tendsto_tsum_tail_zero hsumb).congr fun N ↦ tsum_congr fun j ↦ by simp only [add_assoc]
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp
    (by simpa using (tendsto_const_nhds (x := 2 * (L ^ 2 + 1))).mul ht') (ε / 2) (half_pos hε)
  have htail_small : 2 * (L ^ 2 + 1) *
      ∑' j : ℕ, (Nat.choose (j + N + m) m : ℝ) * ‖b (j + N + m)‖ ^ 2 < ε / 2 := by
    have hd := hN N le_rfl; rwa [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hd
  let b_head : ℕ → ℂ := fun k ↦ if k ≤ N + m then b k else 0
  let headPoly : ℕ → ℂ → ℂ := fun n ↦ diffMidPoly m w n ζ b_head
  have hhead_lim : Tendsto (fun n : ℕ ↦
      2 * weightedDirichletIntegral (Measure.dirac ζ) m (headPoly n)) atTop (𝓝 0) := by
    have hsum_lim : Tendsto (fun n : ℕ ↦ ∑ k ∈ Finset.Icc (m + 1) (N + m),
        (Nat.choose k m : ℝ) * ‖w n k - w n (k + 1)‖ ^ 2 * ‖b k‖ ^ 2) atTop (𝓝 0) := by
      refine tendsto_finset_sum_zero (Finset.Icc (m + 1) (N + m)) _ fun k hk ↦ ?_
      have hk_ge := (Finset.mem_Icc.mp hk).1
      have hsub : Tendsto (fun n ↦ ‖w n k - w n (k + 1)‖ ^ 2) atTop (𝓝 0) := by
        simpa using (((hw.2.2.1 k hk_ge).sub (hw.2.2.1 (k + 1) (by omega))).norm).pow 2
      simpa using ((tendsto_const_nhds (x := (Nat.choose k m : ℝ))).mul hsub).mul_const (‖b k‖ ^ 2)
    have hterm_lim : Tendsto (fun n : ℕ ↦ 2 * (((N + 1 : ℝ) * (Nat.choose (N + m + 1) m : ℝ)) *
        ∑ k ∈ Finset.Icc (m + 1) (N + m),
          (Nat.choose k m : ℝ) * ‖w n k - w n (k + 1)‖ ^ 2 * ‖b k‖ ^ 2)) atTop (𝓝 0) := by
      simpa [mul_assoc] using (tendsto_const_nhds
        (x := 2 * ((N + 1 : ℝ) * (Nat.choose (N + m + 1) m : ℝ)))).mul hsum_lim
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hterm_lim
      (Filter.Eventually.of_forall fun _ ↦
        mul_nonneg (by norm_num) (weightedDirichletIntegral_nonneg _ _ _))
      (Filter.eventually_atTop.mpr ⟨N, fun n hnN ↦ mul_le_mul_of_nonneg_left ?_ (by norm_num)⟩)
    refine (weightedDirichletIntegral_dirac_diffMidPoly_le_cutoff m N n hnN hζ w b_head
      fun k hk _ ↦ by dsimp [b_head]; rw [ite_eq_right_iff.mpr fun h ↦ by omega]).trans_eq ?_
    congr 1; exact Finset.sum_congr rfl fun k hk ↦ by
      have hk_le := (Finset.mem_Icc.mp hk).2; dsimp [b_head]
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hk_le h]
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp hhead_lim (ε / 2) (half_pos hε)
  refine ⟨max N N₁, fun n hn ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (weightedDirichletIntegral_nonneg _ _ _)]
  have hnN : N ≤ n := (le_max_left N N₁).trans hn
  let b_tail : ℕ → ℂ := fun k ↦ if N + m + 1 ≤ k then b k else 0
  have hsplit_poly : diffMidPoly m w n ζ b = headPoly n + diffMidPoly m w n ζ b_tail := by
    ext z; simp only [Pi.add_apply, headPoly, diffMidPoly, b_head, b_tail, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases hk : k ≤ N + m
    · have hk' : ¬(N + m + 1 ≤ k) := by omega
      simp [hk, hk']
    · have hk' : N + m + 1 ≤ k := by omega
      simp [hk, hk']
  have hadd := weightedDirichletIntegral_dirac_add_le
    (differentiableOn_diffMidPoly m w n ζ b_head _) (differentiableOn_diffMidPoly m w n ζ b_tail _)
    (eWeightedDirichletIntegral_dirac_diffMidPoly_ne_top hm hζ w n b_head)
    (eWeightedDirichletIntegral_dirac_diffMidPoly_ne_top hm hζ w n b_tail)
  have hhead_lt : 2 * weightedDirichletIntegral (Measure.dirac ζ) m (headPoly n) < ε / 2 := by
    have hd := hN₁ n ((le_max_right N N₁).trans hn)
    rwa [Real.dist_eq, sub_zero,
      abs_of_nonneg (mul_nonneg (by norm_num) (weightedDirichletIntegral_nonneg _ _ _))] at hd
  have hsum_tail : ∑ k ∈ Finset.Icc (m + 1) (n + m), (Nat.choose k m : ℝ) * ‖b_tail k‖ ^ 2 ≤
      ∑' j : ℕ, (Nat.choose (j + N + m) m : ℝ) * ‖b (j + N + m)‖ ^ 2 := by
    rw [← Ico_add_one_eq_Icc, ← Finset.sum_Ico_consecutive _ (by omega : m + 1 ≤ N + m + 1)
      (by omega : N + m + 1 ≤ n + m + 1), Finset.sum_eq_zero fun k hk ↦ by
        have hk2 := (Finset.mem_Ico.mp hk).2; dsimp [b_tail]
        rw [ite_eq_right_iff.mpr fun h ↦ by omega, norm_zero, sq, mul_zero, mul_zero],
      zero_add, Ico_add_one_eq_Icc, show N + m + 1 = 1 + (N + m) by omega,
      show n + m = n - N + (N + m) by omega,
      ← sum_Icc_shift_add 1 (n - N) (N + m) (fun k ↦ (Nat.choose k m : ℝ) * ‖b_tail k‖ ^ 2)]
    have hshift_eq : ∑ j ∈ Finset.Icc 1 (n - N),
        (Nat.choose (j + (N + m)) m : ℝ) * ‖b_tail (j + (N + m))‖ ^ 2 =
        ∑ j ∈ Finset.Icc 1 (n - N), (Nat.choose (j + N + m) m : ℝ) * ‖b (j + N + m)‖ ^ 2 :=
      Finset.sum_congr rfl fun j hj ↦ by
        have hj1 := (Finset.mem_Icc.mp hj).1; dsimp [b_tail]
        rw [ite_eq_left_iff.mpr fun h ↦ by omega]; simp only [add_assoc]
    rw [hshift_eq]
    exact (((summable_nat_add_iff N).mpr hsumb).congr fun j ↦ by simp only [add_assoc]).sum_le_tsum
      (Finset.Icc 1 (n - N)) (fun _ _ ↦ by positivity)
  have htail_le : 2 * weightedDirichletIntegral (Measure.dirac ζ) m (diffMidPoly m w n ζ b_tail) ≤
      2 * (L ^ 2 + 1) * ∑' j : ℕ, (Nat.choose (j + N + m) m : ℝ) * ‖b (j + N + m)‖ ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_left
      (weightedDirichletIntegral_dirac_diffMidPoly_le_of_bound hζ hL b_tail n)
      (by norm_num : (0 : ℝ) ≤ 2)
    have h2 := mul_le_mul (by linarith : L ^ 2 ≤ L ^ 2 + 1) hsum_tail
      (Finset.sum_nonneg fun _ _ ↦ by positivity) (by positivity)
    linarith
  rw [hsplit_poly]; linarith

/-- **Lemma 3.8(b), pointwise convergence**: $\lim_{n \to \infty} D_{\delta_\zeta, m}(f - p_n) = 0$
for $\zeta \in \mathbb{T}$ and $f \in \widehat{\mathcal{H}}_{\zeta, m+1}(\mathbb{D})$. -/
theorem tendsto_weightedDirichletIntegral_dirac_sub_modifiedTaylorPoly {m : ℕ} (hm : 1 ≤ m)
    {ζ : ℂ} (hζ : ζ ∈ sphere (0 : ℂ) 1) {w : ℕ → ℕ → ℂ} (hw : ModifiedWeightArray m w)
    (f : ZeroWeightedDirichletSpace (Measure.dirac ζ) (m + 1)) :
    Tendsto (fun n : ℕ ↦ weightedDirichletIntegral (Measure.dirac ζ) m
      (f - modifiedTaylorPoly m w n f)) atTop (𝓝 0) := by
  obtain ⟨M, _, hM⟩ := modifiedWeightArray_exists_uniform_bound hw
  have hζ1 : ‖ζ‖ = 1 := mem_sphere_zero_iff_norm.mp hζ
  let g := localDouglasQuotient ζ f; let b := diskTaylorCoeff g
  obtain ⟨hg_diff, hg_m, _, _⟩ := localDouglasQuotient_dirac_props hm hζ f
  have hsumb : Summable (fun j : ℕ ↦ (Nat.choose (j + m) m : ℝ) * ‖b (j + m)‖ ^ 2) :=
    (eWeightedDirichletIntegral_unitCircleMeasure_ne_top_iff m hg_diff).mp hg_m
  have hlim1 : Tendsto (fun n : ℕ ↦ 4 * weightedDirichletIntegral (Measure.dirac ζ) m
      (f - fun z ↦ localDouglasLimit ζ f + (z - ζ) * correctedQuotientPoly m w n g z))
      atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := (4 : ℝ))).mul
      (tendsto_weightedDirichletIntegral_dirac_sub_correctedQuotientPoly hm hζ hw f)
  have hlim2 : Tendsto (fun n : ℕ ↦ 4 * weightedDirichletIntegral (Measure.dirac ζ) m
      (fun z ↦ (ζ * (1 - w n (m + 1)) * b m) * z ^ m)) atTop (𝓝 0) := by
    have hsub : Tendsto (fun n ↦ ‖1 - w n (m + 1)‖ ^ 2) atTop (𝓝 0) := by
      simpa using (((tendsto_const_nhds (x := (1 : ℂ))).sub (hw.2.2.1 (m + 1) le_rfl)).norm).pow 2
    have hcoeff : Tendsto (fun n : ℕ ↦ 4 * (‖1 - w n (m + 1)‖ ^ 2 * ‖b m‖ ^ 2)) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := (4 : ℝ))).mul (hsub.mul_const (‖b m‖ ^ 2))
    refine hcoeff.congr fun n ↦ ?_
    rw [weightedDirichletIntegral_dirac_monomial hm hζ, norm_mul, norm_mul, hζ1, one_mul, mul_pow]
  have hlim3 : Tendsto (fun n : ℕ ↦ 4 * weightedDirichletIntegral (Measure.dirac ζ) m
      (diffMidPoly m w n ζ b)) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := (4 : ℝ))).mul
      (tendsto_weightedDirichletIntegral_dirac_diffMidPoly hm hζ hw f)
  have hlim4 : Tendsto (fun n : ℕ ↦ 4 * weightedDirichletIntegral (Measure.dirac ζ) m
      (fun z ↦ (ζ * w n (n + m + 1) * b (n + m + 1)) * z ^ (n + m + 1))) atTop (𝓝 0) := by
    have htop_lim : Tendsto (fun n : ℕ ↦
        4 * (M ^ 2 * ((Nat.choose (n + 1 + m) m : ℝ) * ‖b (n + 1 + m)‖ ^ 2))) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := (4 : ℝ))).mul ((tendsto_const_nhds (x := M ^ 2)).mul
        (hsumb.tendsto_atTop_zero.comp (tendsto_add_atTop_nat 1)))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htop_lim
      (fun _ ↦ mul_nonneg (by norm_num) (weightedDirichletIntegral_nonneg _ _ _)) fun n ↦ ?_
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    rw [weightedDirichletIntegral_dirac_smul_pow_add_succ hm hζ n, norm_mul, norm_mul, hζ1,
      one_mul, mul_pow, mul_assoc, mul_comm (‖b (n + m + 1)‖ ^ 2),
      show n + 1 + m = n + m + 1 by omega]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (norm_nonneg _) (hM n (n + m + 1) (by omega)) 2) (by positivity)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa using ((hlim1.add hlim2).add hlim3).add hlim4)
    (fun _ ↦ weightedDirichletIntegral_nonneg _ _ _)
    (fun n ↦ (dirac_sub_modifiedTaylorPoly_split hm hζ w f n).2)

private lemma dirac_restrict_mem_of_ne_top {μ : Measure ℂ} {m : ℕ} (hm : 1 ≤ m)
    (f : ZeroWeightedDirichletSpace μ (m + 1)) {ζ : ℂ} (hζ : ζ ∈ sphere (0 : ℂ) 1)
    (hfin : eWeightedDirichletIntegral (Measure.dirac ζ) (m + 1) f ≠ ⊤) :
    ∃ fζ : ZeroWeightedDirichletSpace (Measure.dirac ζ) (m + 1),
      weightedDirichletIntegral (Measure.dirac ζ) (m + 1) fζ =
        weightedDirichletIntegral (Measure.dirac ζ) (m + 1) f ∧
      ∀ w n, eWeightedDirichletIntegral (Measure.dirac ζ) m (f - modifiedTaylorPoly m w n f) ≠ ⊤ ∧
        weightedDirichletIntegral (Measure.dirac ζ) m (f - modifiedTaylorPoly m w n f) =
          weightedDirichletIntegral (Measure.dirac ζ) m (fζ - modifiedTaylorPoly m w n fζ) := by
  let fζ := ZeroWeightedDirichletSpace.mkOfDifferentiableOn (Measure.dirac ζ) (m + 1) f
    f.differentiableOn hfin (fun k hk ↦ f.coeff_eq_zero hk)
  have hEqOn : Set.EqOn (f : ℂ → ℂ) (fζ : ℂ → ℂ) (ball (0 : ℂ) 1) := fun _ hz ↦
    (ZeroWeightedDirichletSpace.mkOfDifferentiableOn_apply_of_mem _ _ _ _ _ _ hz).symm
  refine ⟨fζ, weightedDirichletIntegral_congr _ _ (fun _ hz ↦ (hEqOn hz).symm), fun w n ↦ ?_⟩
  have hdiff_eq : Set.EqOn ((f : ℂ → ℂ) - modifiedTaylorPoly m w n f)
      ((fζ : ℂ → ℂ) - modifiedTaylorPoly m w n fζ) (ball (0 : ℂ) 1) := fun z hz ↦ by
    simp only [Pi.sub_apply, modifiedTaylorPoly_apply, hEqOn hz]
    congr 1; exact Finset.sum_congr rfl fun k _ ↦ by rw [diskTaylorCoeff_congr hEqOn k]
  refine ⟨?_, weightedDirichletIntegral_congr (Measure.dirac ζ) m hdiff_eq⟩
  rw [eWeightedDirichletIntegral_congr (Measure.dirac ζ) m hdiff_eq]
  exact (dirac_sub_modifiedTaylorPoly_split hm hζ w fζ n).1

/-- **Main convergence theorem (Theorem 3.9)**: for $1 \le m$, a finite Borel measure $\mu$ on
$\mathbb{T}$, weights $(w_{n,k})$ satisfying Definition 3.1, and
$f \in \widehat{\mathcal{H}}_{\mu, m+1}(\mathbb{D})$, $\lim_{n \to \infty} D_{\mu, m}(f - p_n) = 0$.
-/
theorem tendsto_weightedDirichletIntegral_sub_modifiedTaylorPoly {μ : Measure ℂ}
    [IsFiniteMeasure μ] (hμ : μ (sphere (0 : ℂ) 1)ᶜ = 0) {m : ℕ} (hm : 1 ≤ m)
    {w : ℕ → ℕ → ℂ} (hw : ModifiedWeightArray m w) (f : ZeroWeightedDirichletSpace μ (m + 1)) :
    Tendsto (fun n : ℕ ↦
      weightedDirichletIntegral μ m (f - modifiedTaylorPoly m w n f)) atTop (𝓝 0) := by
  obtain ⟨C, _, hC⟩ := exists_const_weightedDirichletIntegral_dirac_sub_modifiedTaylorPoly_le hm hw
  have hae_sphere : ∀ᵐ ζ ∂μ, ζ ∈ sphere (0 : ℂ) 1 := ae_iff.mpr hμ
  have hae_fin := ae_eWeightedDirichletIntegral_dirac_succ_ne_top hμ m f
  let P : ℕ → ℂ → ℂ := fun n ↦ (f : ℂ → ℂ) - modifiedTaylorPoly m w n f
  have hmeas : ∀ n : ℕ,
      AEStronglyMeasurable (fun ζ ↦ weightedDirichletIntegral (Measure.dirac ζ) m (P n)) μ :=
    fun n ↦ by
      have hm_on := Complex.aestronglyMeasurable_weightedDirichletIntegral_dirac μ hm
        (f.differentiableOn.sub (differentiableOn_modifiedTaylorPoly m w n f (ball 0 1)))
      rwa [restrict_sphere_eq_self hμ] at hm_on
  have hbound_ae : ∀ n : ℕ, ∀ᵐ ζ ∂μ,
      ‖weightedDirichletIntegral (Measure.dirac ζ) m (P n)‖ ≤
        C ^ 2 * weightedDirichletIntegral (Measure.dirac ζ) (m + 1) f := fun n ↦ by
    filter_upwards [hae_sphere, hae_fin] with ζ hζ hfin
    rw [Real.norm_of_nonneg (weightedDirichletIntegral_nonneg _ _ _)]
    obtain ⟨fζ, hval_eq, hcongr⟩ := dirac_restrict_mem_of_ne_top hm f hζ hfin
    dsimp [P]; rw [(hcongr w n).2, ← hval_eq]; exact hC hζ fζ n
  have hpt_ae : ∀ᵐ ζ ∂μ,
      Tendsto (fun n : ℕ ↦ weightedDirichletIntegral (Measure.dirac ζ) m (P n)) atTop (𝓝 0) := by
    filter_upwards [hae_sphere, hae_fin] with ζ hζ hfin
    obtain ⟨fζ, _, hcongr⟩ := dirac_restrict_mem_of_ne_top hm f hζ hfin
    dsimp [P]; simp_rw [fun n ↦ (hcongr w n).2]
    exact tendsto_weightedDirichletIntegral_dirac_sub_modifiedTaylorPoly hm hζ hw fζ
  have hint_dom : Tendsto (fun n : ℕ ↦
      ∫ ζ, weightedDirichletIntegral (Measure.dirac ζ) m (P n) ∂μ) atTop (𝓝 0) := by
    simpa using tendsto_integral_of_dominated_convergence
      (fun ζ ↦ C ^ 2 * weightedDirichletIntegral (Measure.dirac ζ) (m + 1) f) hmeas
      ((integrable_weightedDirichletIntegral_dirac_succ hμ m f).const_mul (C ^ 2)) hbound_ae hpt_ae
  refine hint_dom.congr fun n ↦ ?_
  have hd_diff : DifferentiableOn ℂ (P n) (ball 0 1) :=
    f.differentiableOn.sub (differentiableOn_modifiedTaylorPoly m w n f (ball 0 1))
  have hd_fin : eWeightedDirichletIntegral μ m (P n) ≠ ⊤ := by
    have hlin_le : ∫⁻ ζ in sphere (0 : ℂ) 1,
        eWeightedDirichletIntegral (Measure.dirac ζ) m (P n) ∂μ ≤ ENNReal.ofReal (C ^ 2) *
          ∫⁻ ζ in sphere (0 : ℂ) 1, eWeightedDirichletIntegral (Measure.dirac ζ) (m + 1) f ∂μ := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]; refine lintegral_mono_ae ?_
      have hae_r : ∀ᵐ ζ ∂μ.restrict (sphere (0 : ℂ) 1),
          ζ ∈ sphere (0 : ℂ) 1 ∧ eWeightedDirichletIntegral (Measure.dirac ζ) (m + 1) f ≠ ⊤ := by
        rw [restrict_sphere_eq_self hμ]; exact hae_sphere.and hae_fin
      refine hae_r.mono fun ζ ⟨hζ, hfin⟩ ↦ ?_
      obtain ⟨fζ, hval_eq, hcongr⟩ := dirac_restrict_mem_of_ne_top hm f hζ hfin
      dsimp [P]; rw [← ENNReal.ofReal_toReal (hcongr w n).1, ← ENNReal.ofReal_toReal hfin,
        ← ENNReal.ofReal_mul (sq_nonneg C), ← weightedDirichletIntegral_def,
        ← weightedDirichletIntegral_def, (hcongr w n).2, ← hval_eq]
      exact ENNReal.ofReal_le_ofReal (hC hζ fζ n)
    rw [Complex.eWeightedDirichletIntegral_eq_lintegral_dirac μ hm hd_diff]
    have hrhs_lt : ENNReal.ofReal (C ^ 2) *
        ∫⁻ ζ in sphere 0 1, eWeightedDirichletIntegral (Measure.dirac ζ) (m + 1) f ∂μ < ⊤ := by
      rw [← Complex.eWeightedDirichletIntegral_eq_lintegral_dirac μ (by omega : 1 ≤ m + 1)
        f.differentiableOn]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top f.eWeightedDirichletIntegral_ne_top.lt_top
    exact (hlin_le.trans_lt hrhs_lt).ne
  rw [Complex.weightedDirichletIntegral_eq_setIntegral_dirac hm hd_diff hd_fin,
    restrict_sphere_eq_self hμ]

end MainConvergence

end Papers.arxiv_2510_26133
