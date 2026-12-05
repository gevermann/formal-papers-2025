module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nina M. Gottschling, David Iagaru, Jakob
   Gawlikowski, Ioannis Sgouralis, "Average Kernel Sizes -- Computable Sharp Accuracy Bounds for
   Inverse Problems", arXiv:2510.10229, https://arxiv.org/abs/2510.10229. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_10229.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.EMetricSpace.Lipschitz
public import Mathlib.Topology.MetricSpace.ProperSpace.Real

import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Order.Compact

/-!
# Sharp Finite-Sample Accuracy Bounds

Formalization of Theorem `thm:lowerboundapprx`, its Lipschitz and regularized decoder
corollaries, and Remark 3.4 from Section 3.3 and Section 8.1 of Gottschling et al.
(`arXiv:2510.10229`), proved under standard Lean axioms. Note that Theorem `thm:lowerboundapprx`
requires distinct measurements (`Function.Injective A.y`) and a singleton selection `{z*_k}`
from each argmin set for attainment and the upper bound; the full-set argmin map
characterization is given in `argmin_set_attains_accuracyLimit_of_subsingleton`.

## Main declarations
- `rpow_add_le_mul_rpow_add_rpow_real`, `empiricalReconError_reindexing`,
  `singleEmpiricalReconError_reindexing`, `empiricalReconErrorEDist_reindexing`.
- `half_averageKernelSize_le_empiricalReconError`,
  `half_averageKernelSize_le_empiricalReconError_of_isNonemptyBoundedDecoder`,
  `half_averageKernelSize_le_singleEmpiricalReconError`,
  `half_averageKernelSize_le_empiricalReconErrorEDist`,
  `accuracyLimit_eq_sInf_isNonemptyBoundedDecoder`,
  `half_averageKernelSize_le_accuracyLimit`, `half_averageKernelSize_le_singleAccuracyLimit`.
- `blockObj`, `blockObj_rpow_lipschitz`, `continuous_blockObj`,
  `blockObj_ge_of_notMem_closedBall`, `exists_isMinOn_blockObj`,
  `exists_singleOptimalDecoder_attains`, `exists_singleOptimalDecoder_isMinOn_attains`,
  `accuracyBounds_sandwich`.
- `half_averageKernelSize_le_lipschitz_inf`, `half_averageKernelSize_le_regularizedDecoder`,
  `half_averageKernelSize_le_regularizedForwardDecoder`,
  `remark_finiteDataset_allocation`, `remark_finiteDataset_allocation_of_injective`,
  `exists_accuracyBounds_nondegenerate_witness`.
-/

public section

namespace Papers.arxiv_2510_10229

open scoped ENNReal NNReal

/-! ### 1. Power inequalities and block-sum reindexing -/

section Helpers

/-- Unweighted power-sum inequality on nonnegative reals: for `a, b ≥ 0` and `p ≥ 1`,
`(a + b) ^ p ≤ 2 ^ (p - 1) * (a ^ p + b ^ p)`. -/
theorem rpow_add_le_mul_rpow_add_rpow_real {a b p : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hp : 1 ≤ p) :
    (a + b) ^ p ≤ (2 : ℝ) ^ (p - 1) * (a ^ p + b ^ p) := by
  exact_mod_cast NNReal.rpow_add_le_mul_rpow_add_rpow ⟨a, ha⟩ ⟨b, hb⟩ hp

/-- Block reindexing identity for the $p$-th power of `empiricalReconError`
(`eq:importantinequality`). -/
theorem empiricalReconError_reindexing {X Z Y : Type*} [PseudoMetricSpace X]
    {F : X → Z → Y} {M₁ : Set X} {E : Set Z} {K : ℕ} {N : Fin K → ℕ}
    (A : FeasibleAllocation F M₁ E K N) (φ : Y → Set X) {p : ℝ} (hp : 0 < p) :
    (empiricalReconError A.dataset φ p) ^ p = (A.totalSamples : ℝ)⁻¹ *
      ∑ k : Fin K, ∑ n : Fin (N k),
        (Metric.hausdorffDist ({A.x k n} : Set X) (φ (A.y k))) ^ p := by
  rw [empiricalReconError_rpow_eq A.dataset φ hp]
  exact congrArg _ (A.sum_dataset (fun q ↦ (Metric.hausdorffDist ({q.1} : Set X) (φ q.2)) ^ p))

/-- Block reindexing identity for the $p$-th power of `singleEmpiricalReconError`. -/
theorem singleEmpiricalReconError_reindexing {X Z Y : Type*} [PseudoMetricSpace X]
    {F : X → Z → Y} {M₁ : Set X} {E : Set Z} {K : ℕ} {N : Fin K → ℕ}
    (A : FeasibleAllocation F M₁ E K N) (φ : Y → X) {p : ℝ} (hp : 0 < p) :
    (singleEmpiricalReconError A.dataset φ p) ^ p = (A.totalSamples : ℝ)⁻¹ *
      ∑ k : Fin K, ∑ n : Fin (N k), (dist (A.x k n) (φ (A.y k))) ^ p := by
  rw [singleEmpiricalReconError_rpow_eq A.dataset φ hp]
  exact congrArg _ (A.sum_dataset (fun q ↦ (dist q.1 (φ q.2)) ^ p))

/-- $p$-th power of `empiricalReconErrorEDist` for `0 < p`. -/
theorem empiricalReconErrorEDist_rpow_eq {X Y : Type*} [PseudoEMetricSpace X] {M : ℕ}
    (D : Fin M → X × Y) (φ : Y → Set X) {p : ℝ} (hp : 0 < p) :
    (empiricalReconErrorEDist D φ p) ^ p = (M : ℝ≥0∞)⁻¹ *
      ∑ m : Fin M, (Metric.hausdorffEDist ({(D m).1} : Set X) (φ (D m).2)) ^ p := by
  rw [empiricalReconErrorEDist_apply, ← ENNReal.rpow_mul, one_div_mul_cancel hp.ne',
    ENNReal.rpow_one]

/-- Block reindexing identity for the $p$-th power of `empiricalReconErrorEDist`. -/
theorem empiricalReconErrorEDist_reindexing {X Z Y : Type*} [PseudoEMetricSpace X]
    {F : X → Z → Y} {M₁ : Set X} {E : Set Z} {K : ℕ} {N : Fin K → ℕ}
    (A : FeasibleAllocation F M₁ E K N) (φ : Y → Set X) {p : ℝ} (hp : 0 < p) :
    (empiricalReconErrorEDist A.dataset φ p) ^ p = (A.totalSamples : ℝ≥0∞)⁻¹ *
      ∑ k : Fin K, ∑ n : Fin (N k),
        (Metric.hausdorffEDist ({A.x k n} : Set X) (φ (A.y k))) ^ p := by
  rw [empiricalReconErrorEDist_rpow_eq A.dataset φ hp]
  exact congrArg _ (A.sum_dataset (fun q ↦ (Metric.hausdorffEDist ({q.1} : Set X) (φ q.2)) ^ p))

/-- Any decoder assigning an unbounded set to a dataset measurement has extended-real error
`⊤`. -/
theorem empiricalReconErrorEDist_eq_top_of_unbounded {X Y : Type*} [PseudoMetricSpace X] {M : ℕ}
    (D : Fin M → X × Y) (φ : Y → Set X) {p : ℝ} (hp : 0 < p)
    (hm : ∃ m : Fin M, ¬ Bornology.IsBounded (φ (D m).2)) :
    empiricalReconErrorEDist D φ p = ⊤ := by
  rcases hm with ⟨m₀, hm₀⟩
  have hne : (φ (D m₀).2).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    exact hm₀ (hemp ▸ Bornology.isBounded_empty)
  have htop : Metric.hausdorffEDist ({(D m₀).1} : Set X) (φ (D m₀).2) = ⊤ := by
    by_contra hfin
    rw [hausdorffEDist_singleton_left hne] at hfin
    refine hm₀ ((Metric.isBounded_iff_subset_closedBall (D m₀).1).2
      ⟨(⨆ z ∈ φ (D m₀).2, edist (D m₀).1 z).toReal, fun z hz ↦ ?_⟩)
    rw [Metric.mem_closedBall, dist_comm, dist_edist]
    exact ENNReal.toReal_mono hfin (le_iSup₂_of_le z hz le_rfl)
  rw [empiricalReconErrorEDist_apply]
  have hp_term : (Metric.hausdorffEDist ({(D m₀).1} : Set X) (φ (D m₀).2)) ^ p = ⊤ := by
    rw [htop, ENNReal.top_rpow_of_pos hp]
  have hsum : ∑ m : Fin M,
      (Metric.hausdorffEDist ({(D m).1} : Set X) (φ (D m).2)) ^ p = ⊤ :=
    eq_top_iff.mpr (hp_term ▸ Finset.single_le_sum (f := fun m : Fin M ↦
      (Metric.hausdorffEDist ({(D m).1} : Set X) (φ (D m).2)) ^ p)
      (fun _ _ ↦ bot_le) (Finset.mem_univ m₀))
  have hM : 0 < M := Fin.pos m₀
  have hinv : (M : ℝ≥0∞)⁻¹ ≠ 0 := by simp [ENNReal.inv_eq_zero]
  rw [hsum, ENNReal.mul_top hinv, ENNReal.top_rpow_of_pos (one_div_pos.mpr hp)]

end Helpers

/-! ### 2. Unconditional lower bound (`thm:lowerboundapprx`, Part 1) -/

section LowerBound

private lemma two_mul_sum_lt_symm {m : ℕ} (g : Fin m → Fin m → ℝ)
    (hg : ∀ i j : Fin m, g i j = g j i) :
    2 * ∑ q ∈ Finset.univ.filter (fun q : Fin m × Fin m ↦ q.1 < q.2), g q.1 q.2 =
      ∑ i : Fin m, ∑ j : Fin m, g i j - ∑ i : Fin m, g i i := by
  let S_lt := Finset.univ.filter (fun q : Fin m × Fin m ↦ q.1 < q.2)
  let S_gt := Finset.univ.filter (fun q : Fin m × Fin m ↦ q.2 < q.1)
  let S_eq := Finset.univ.filter (fun q : Fin m × Fin m ↦ q.1 = q.2)
  have hgt_eq : ∑ q ∈ S_gt, g q.1 q.2 = ∑ q ∈ S_lt, g q.1 q.2 :=
    Finset.sum_bij (fun q _ ↦ (q.2, q.1)) (fun q hq ↦ by simpa [S_gt, S_lt] using hq)
      (fun _ _ _ _ h ↦ Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))
      (fun q hq ↦ ⟨(q.2, q.1), by simpa [S_gt, S_lt] using hq, rfl⟩) (fun q _ ↦ hg q.1 q.2)
  have hsum_eq : ∑ q ∈ S_eq, g q.1 q.2 = ∑ i : Fin m, g i i :=
    Finset.sum_bij (fun q _ ↦ q.1) (fun _ _ ↦ Finset.mem_univ _)
      (fun _ h₁ _ h₂ heq ↦ by
        simp only [S_eq, Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
        exact Prod.ext heq (h₁.symm.trans (heq.trans h₂)))
      (fun i _ ↦ ⟨(i, i), by simp [S_eq], rfl⟩)
      (fun q hq ↦ by
        simp only [S_eq, Finset.mem_filter, Finset.mem_univ, true_and] at hq; rw [hq])
  have hd1 : Disjoint S_lt S_gt := Finset.disjoint_left.mpr fun q h1 h2 ↦ by
    simp only [S_lt, S_gt, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    exact lt_asymm h1 h2
  have hd2 : Disjoint (S_lt ∪ S_gt) S_eq := Finset.disjoint_left.mpr fun q h1 h2 ↦ by
    simp only [S_lt, S_gt, S_eq, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
      true_and] at h1 h2
    rcases h1 with h1 | h1 <;> exact ne_of_lt h1 (by first | exact h2 | exact h2.symm)
  have huniv : (Finset.univ : Finset (Fin m × Fin m)) = (S_lt ∪ S_gt) ∪ S_eq := by
    ext q
    simp only [S_lt, S_gt, S_eq, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun _ ↦ by rcases lt_trichotomy q.1 q.2 with h | h | h <;> tauto, fun _ ↦ trivial⟩
  have hfull : ∑ q : Fin m × Fin m, g q.1 q.2 = ∑ i : Fin m, ∑ j : Fin m, g i j :=
    Fintype.sum_prod_type _
  rw [huniv, Finset.sum_union hd2, Finset.sum_union hd1, hgt_eq, hsum_eq] at hfull; linarith

private lemma block_kernel_le_hausdorff {X Z Y : Type*} [PseudoMetricSpace X]
    {F : X → Z → Y} {M₁ : Set X} {E : Set Z} {K : ℕ} {N : Fin K → ℕ}
    (A : FeasibleAllocation F M₁ E K N) (φ : Y → Set X) {p : ℝ} (hp : 1 ≤ p)
    (k : Fin K) (hk : 2 ≤ N k) (hφk : (φ (A.y k)).Nonempty ∧ Bornology.IsBounded (φ (A.y k))) :
    (2 / ((N k : ℝ) - 1)) *
      ∑ q ∈ Finset.univ.filter (fun q : Fin (N k) × Fin (N k) ↦ q.1 < q.2),
        (dist (A.x k q.1) (A.x k q.2)) ^ p ≤
      (2 : ℝ) ^ p *
        ∑ n : Fin (N k), (Metric.hausdorffDist ({A.x k n} : Set X) (φ (A.y k))) ^ p := by
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp
  rcases hφk with ⟨⟨z, hz⟩, hbd⟩
  let a : Fin (N k) → ℝ := fun n ↦ (Metric.hausdorffDist ({A.x k n} : Set X) (φ (A.y k))) ^ p
  have hpair : ∀ n n' : Fin (N k),
      (dist (A.x k n) (A.x k n')) ^ p ≤ (2 : ℝ) ^ (p - 1) * (a n + a n') := fun n n' ↦
    (Real.rpow_le_rpow dist_nonneg ((dist_triangle (A.x k n) z (A.x k n')).trans
      (add_le_add (dist_le_hausdorffDist_of_mem hbd hz) (by
        simpa [dist_comm] using dist_le_hausdorffDist_of_mem (x := A.x k n') hbd hz)))
      hp0.le).trans (rpow_add_le_mul_rpow_add_rpow_real
        Metric.hausdorffDist_nonneg Metric.hausdorffDist_nonneg hp)
  have hNk_sub_pos : (0 : ℝ) < (N k : ℝ) - 1 := by
    have h2 : (2 : ℝ) ≤ (N k : ℝ) := by exact_mod_cast hk
    linarith
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun q _ ↦ hpair q.1 q.2)
    (div_nonneg (by norm_num) hNk_sub_pos.le)).trans_eq ?_
  rw [← Finset.mul_sum]
  have hsymm := two_mul_sum_lt_symm (fun i j : Fin (N k) ↦ a i + a j) (fun _ _ ↦ add_comm _ _)
  have hfull : (∑ i : Fin (N k), ∑ j : Fin (N k), (a i + a j)) - ∑ i : Fin (N k), (a i + a i) =
      2 * ((N k : ℝ) - 1) * ∑ i : Fin (N k), a i := by
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← Finset.mul_sum]; ring
  have hhalf : ∑ q ∈ Finset.univ.filter (fun q : Fin (N k) × Fin (N k) ↦ q.1 < q.2),
      (a q.1 + a q.2) = ((N k : ℝ) - 1) * ∑ i : Fin (N k), a i := by linarith
  have h2p : (2 : ℝ) * (2 : ℝ) ^ (p - 1) = (2 : ℝ) ^ p := by
    conv_lhs => lhs; rw [← Real.rpow_one 2]
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2), add_sub_cancel]
  rw [hhalf]
  calc 2 / ((N k : ℝ) - 1) * ((2 : ℝ) ^ (p - 1) * (((N k : ℝ) - 1) * ∑ i : Fin (N k), a i))
      = (2 * (2 : ℝ) ^ (p - 1)) * (((N k : ℝ) - 1) / ((N k : ℝ) - 1)) *
          ∑ i : Fin (N k), a i := by ring
    _ = (2 : ℝ) ^ p * ∑ i : Fin (N k), a i := by rw [h2p, div_self hNk_sub_pos.ne', mul_one]

/-- Lower bound of Theorem `thm:lowerboundapprx` (`arxivedited.tex:459-462`) for arbitrary
nonempty bounded set-valued decoders: half the average kernel size is at most the empirical
reconstruction error. -/
theorem half_averageKernelSize_le_empiricalReconError {X Z Y : Type*} [PseudoMetricSpace X]
    {F : X → Z → Y} {M₁ : Set X} {E : Set Z} {K : ℕ} {N : Fin K → ℕ}
    (A : FeasibleAllocation F M₁ E K N) (φ : Y → Set X) {p : ℝ} (hp : 1 ≤ p)
    (hN : ∀ k : Fin K, 2 ≤ N k)
    (hφ : ∀ k : Fin K, (φ (A.y k)).Nonempty ∧ Bornology.IsBounded (φ (A.y k))) :
    (1 / 2 : ℝ) * averageKernelSize A p ≤ empiricalReconError A.dataset φ p := by
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have hpow : ((1 / 2 : ℝ) * averageKernelSize A p) ^ p ≤
      (empiricalReconError A.dataset φ p) ^ p := by
    have hsum : ∑ k : Fin K, (2 / ((N k : ℝ) - 1)) *
          ∑ q ∈ Finset.univ.filter (fun q : Fin (N k) × Fin (N k) ↦ q.1 < q.2),
            (dist (A.x k q.1) (A.x k q.2)) ^ p ≤
        (2 : ℝ) ^ p * ∑ k : Fin K, ∑ n : Fin (N k),
          (Metric.hausdorffDist ({A.x k n} : Set X) (φ (A.y k))) ^ p := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun k _ ↦ block_kernel_le_hausdorff A φ hp k (hN k) (hφ k)
    rw [Real.mul_rpow (by norm_num) (averageKernelSize_nonneg A p),
      averageKernelSize_rpow_eq A hp0, empiricalReconError_reindexing A φ hp0,
      one_div, Real.inv_rpow (by norm_num)]
    have hmul := mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr (Nat.cast_nonneg A.totalSamples))
    have h2p_ne : (2 : ℝ) ^ p ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) p).ne'
    refine (mul_le_mul_of_nonneg_left hmul
      (inv_nonneg.mpr (Real.rpow_nonneg (by norm_num) p))).trans_eq ?_
    field_simp [h2p_ne]
  have hroot := Real.rpow_le_rpow
    (Real.rpow_nonneg (mul_nonneg (by norm_num) (averageKernelSize_nonneg A p)) p)
    hpow (one_div_nonneg.mpr hp0.le)
  rw [show (1 / p : ℝ) = p⁻¹ from one_div p] at hroot
  rwa [Real.rpow_rpow_inv (mul_nonneg (by norm_num) (averageKernelSize_nonneg A p)) hp0.ne',
    Real.rpow_rpow_inv (empiricalReconError_nonneg A.dataset φ p) hp0.ne'] at hroot

/-- Lower bound of Theorem `thm:lowerboundapprx` (`arxivedited.tex:459-462`) for decoders
satisfying `IsNonemptyBoundedDecoder (measurementImage F M₁ E) φ`. -/
theorem half_averageKernelSize_le_empiricalReconError_of_isNonemptyBoundedDecoder
    {X Z Y : Type*} [PseudoMetricSpace X]
    {F : X → Z → Y} {M₁ : Set X} {E : Set Z} {K : ℕ} {N : Fin K → ℕ}
    (A : FeasibleAllocation F M₁ E K N) (φ : Y → Set X) {p : ℝ} (hp : 1 ≤ p)
    (hN : ∀ k : Fin K, 2 ≤ N k)
    (hφ : IsNonemptyBoundedDecoder (measurementImage F M₁ E) φ) :
    (1 / 2 : ℝ) * averageKernelSize A p ≤ empiricalReconError A.dataset φ p :=
  half_averageKernelSize_le_empiricalReconError A φ hp hN fun k ↦
    (isNonemptyBoundedDecoder_iff _ _).mp hφ (A.y k)
      (A.y_mem_measurementImage (lt_of_lt_of_le (by omega) (hN k)))

/-- Lower bound of Theorem `thm:lowerboundapprx` for any single-valued decoder `φ : Y → X`. -/
theorem half_averageKernelSize_le_singleEmpiricalReconError {X Z Y : Type*} [PseudoMetricSpace X]
    {F : X → Z → Y} {M₁ : Set X} {E : Set Z} {K : ℕ} {N : Fin K → ℕ}
    (A : FeasibleAllocation F M₁ E K N) (φ : Y → X) {p : ℝ} (hp : 1 ≤ p)
    (hN : ∀ k : Fin K, 2 ≤ N k) :
    (1 / 2 : ℝ) * averageKernelSize A p ≤ singleEmpiricalReconError A.dataset φ p := by
  rw [← empiricalReconError_singleton_eq A.dataset φ p]
  exact half_averageKernelSize_le_empiricalReconError A (fun y ↦ {φ y}) hp hN
    (fun _ ↦ ⟨Set.singleton_nonempty _, Bornology.isBounded_singleton⟩)

/-- Extended-real lower bound of Theorem `thm:lowerboundapprx` in `ℝ≥0∞` using
`Metric.hausdorffEDist`, with no boundedness or nonemptiness hypotheses on `φ : Y → Set X`. -/
theorem half_averageKernelSize_le_empiricalReconErrorEDist {X Z Y : Type*} [PseudoMetricSpace X]
    {F : X → Z → Y} {M₁ : Set X} {E : Set Z} {K : ℕ} {N : Fin K → ℕ}
    (A : FeasibleAllocation F M₁ E K N) (φ : Y → Set X) {p : ℝ} (hp : 1 ≤ p)
    (hN : ∀ k : Fin K, 2 ≤ N k) :
    ENNReal.ofReal ((1 / 2 : ℝ) * averageKernelSize A p) ≤
      empiricalReconErrorEDist A.dataset φ p := by
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp
  by_cases hφ : ∀ k : Fin K, (φ (A.y k)).Nonempty ∧ Bornology.IsBounded (φ (A.y k))
  · have hm : ∀ m : Fin A.totalSamples,
        (φ (A.dataset m).2).Nonempty ∧ Bornology.IsBounded (φ (A.dataset m).2) := fun m ↦ by
      rw [A.dataset_def]; exact hφ (A.indexEquiv m).1
    rw [empiricalReconErrorEDist_eq_ofReal A.dataset φ hp0 hm]
    exact ENNReal.ofReal_le_ofReal (half_averageKernelSize_le_empiricalReconError A φ hp hN hφ)
  · push Not at hφ
    rcases hφ with ⟨k, hk⟩
    let m : Fin A.totalSamples := A.indexEquiv.symm ⟨k, ⟨0, lt_of_lt_of_le (by omega) (hN k)⟩⟩
    have hm_y : (A.dataset m).2 = A.y k := by simp only [m, A.dataset_indexEquiv_symm]
    by_cases hne : (φ (A.y k)).Nonempty
    · rw [empiricalReconErrorEDist_eq_top_of_unbounded A.dataset φ hp0 ⟨m, hm_y ▸ hk hne⟩]
      exact le_top
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      rw [empiricalReconErrorEDist_eq_top_of_empty A.dataset φ hp0 ⟨m, hm_y ▸ hne⟩]
      exact le_top

/-- Characterization of `accuracyLimit D p` as the infimum of `empiricalReconError D φ p` over
all decoders `φ : Y → Set X` satisfying `IsNonemptyBoundedDecoder M₂ φ` whenever `M₂` contains
all dataset measurements (`eq:empiricalerrorlimit`, `arxivedited.tex:236-238`). -/
theorem accuracyLimit_eq_sInf_isNonemptyBoundedDecoder {X Y : Type*} [PseudoMetricSpace X]
    [Nonempty X] {M : ℕ} (D : Fin M → X × Y) (M₂ : Set Y)
    (hD : ∀ m : Fin M, (D m).2 ∈ M₂) (p : ℝ) :
    accuracyLimit D p = sInf {r : ℝ | ∃ φ : Y → Set X,
      IsNonemptyBoundedDecoder M₂ φ ∧ r = empiricalReconError D φ p} := by
  classical
  rw [accuracyLimit_apply]
  congr 1
  ext r
  constructor
  · rintro ⟨φ, hφ, rfl⟩
    let ψ : Y → Set X := fun y ↦
      if ∃ m : Fin M, (D m).2 = y then φ y else {Classical.arbitrary X}
    have hψ_bd : IsNonemptyBoundedDecoder M₂ ψ := by
      rw [isNonemptyBoundedDecoder_iff]
      intro y _
      dsimp only [ψ]
      split_ifs with h
      · rcases h with ⟨m, rfl⟩
        exact hφ m
      · exact ⟨Set.singleton_nonempty _, Bornology.isBounded_singleton⟩
    have hψ_eq : ∀ m : Fin M, ψ (D m).2 = φ (D m).2 := fun m ↦ by
      dsimp only [ψ]
      split_ifs with h
      · rfl
      · exact absurd ⟨m, rfl⟩ h
    have herr : empiricalReconError D ψ p = empiricalReconError D φ p := by
      simp only [empiricalReconError_apply]
      congr 2
      exact Finset.sum_congr rfl fun m _ ↦ by rw [hψ_eq m]
    exact ⟨ψ, hψ_bd, herr.symm⟩
  · rintro ⟨φ, hφ, rfl⟩
    exact ⟨φ, fun m ↦ (isNonemptyBoundedDecoder_iff _ _).mp hφ (D m).2 (hD m), rfl⟩

/-- Half the average kernel size is a lower bound to `accuracyLimit A.dataset p`. -/
theorem half_averageKernelSize_le_accuracyLimit {X Z Y : Type*} [PseudoMetricSpace X]
    {F : X → Z → Y} {M₁ : Set X} {E : Set Z} {K : ℕ} {N : Fin K → ℕ}
    (A : FeasibleAllocation F M₁ E K N) {p : ℝ} (hp : 1 ≤ p)
    (hN : ∀ k : Fin K, 2 ≤ N k) :
    (1 / 2 : ℝ) * averageKernelSize A p ≤ accuracyLimit A.dataset p := by
  let φ₀ : Y → Set X := fun y ↦
    {x : X | ∃ m : Fin A.totalSamples, (A.dataset m).2 = y ∧ (A.dataset m).1 = x}
  have hφ₀ : ∀ m : Fin A.totalSamples,
      (φ₀ (A.dataset m).2).Nonempty ∧ Bornology.IsBounded (φ₀ (A.dataset m).2) := fun m ↦
    ⟨⟨(A.dataset m).1, m, rfl, rfl⟩,
      (Set.finite_range (fun i : Fin A.totalSamples ↦ (A.dataset i).1)).isBounded.subset
        (fun _ ⟨i, _, hi⟩ ↦ ⟨i, hi⟩)⟩
  rw [accuracyLimit_apply]
  refine le_csInf ⟨empiricalReconError A.dataset φ₀ p, φ₀, hφ₀, rfl⟩ fun _ ⟨φ, hφ, hr⟩ ↦ ?_
  rw [hr]
  refine half_averageKernelSize_le_empiricalReconError A φ hp hN fun k ↦ ?_
  let m : Fin A.totalSamples := A.indexEquiv.symm ⟨k, ⟨0, lt_of_lt_of_le (by omega) (hN k)⟩⟩
  simpa [m, A.dataset_indexEquiv_symm] using hφ m

/-- Half the average kernel size is a lower bound to `singleAccuracyLimit A.dataset p`. -/
theorem half_averageKernelSize_le_singleAccuracyLimit {X Z Y : Type*} [PseudoMetricSpace X]
    {F : X → Z → Y} {M₁ : Set X} {E : Set Z} {K : ℕ} {N : Fin K → ℕ}
    (A : FeasibleAllocation F M₁ E K N) {p : ℝ} (hp : 1 ≤ p)
    (hN : ∀ k : Fin K, 2 ≤ N k) :
    (1 / 2 : ℝ) * averageKernelSize A p ≤ singleAccuracyLimit A.dataset p :=
  (half_averageKernelSize_le_accuracyLimit A hp hN).trans
    (accuracyLimit_le_singleAccuracyLimit A.dataset (lt_of_lt_of_le zero_lt_one hp))

/-- Strict positivity of `averageKernelSize A p` on a metric space whenever some block contains
two distinct feasible signals (`arxivedited.tex:238-240, 455`). -/
theorem averageKernelSize_pos_of_ne {X Z Y : Type*} [MetricSpace X]
    {F : X → Z → Y} {M₁ : Set X} {E : Set Z} {K : ℕ} {N : Fin K → ℕ}
    (A : FeasibleAllocation F M₁ E K N) {p : ℝ} (_hp : 0 < p)
    (hN : ∀ k : Fin K, 2 ≤ N k)
    (hne : ∃ k : Fin K, ∃ n n' : Fin (N k), A.x k n ≠ A.x k n') :
    0 < averageKernelSize A p := by
  rcases hne with ⟨k₀, n₁, n₂, hne⟩
  have hpair : ∃ q ∈ Finset.univ.filter (fun q : Fin (N k₀) × Fin (N k₀) ↦ q.1 < q.2),
      0 < (dist (A.x k₀ q.1) (A.x k₀ q.2)) ^ p := by
    rcases lt_trichotomy n₁ n₂ with hlt | rfl | hgt
    · exact ⟨(n₁, n₂), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩,
        Real.rpow_pos_of_pos (dist_pos.mpr hne) p⟩
    · exact absurd rfl hne
    · exact ⟨(n₂, n₁), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩,
        Real.rpow_pos_of_pos (dist_pos.mpr hne.symm) p⟩
  rcases hpair with ⟨q₀, hq₀, hpos_q⟩
  have hsum_inner : 0 < ∑ q ∈ Finset.univ.filter (fun q : Fin (N k₀) × Fin (N k₀) ↦ q.1 < q.2),
      (dist (A.x k₀ q.1) (A.x k₀ q.2)) ^ p :=
    Finset.sum_pos' (fun _ _ ↦ Real.rpow_nonneg dist_nonneg p) ⟨q₀, hq₀, hpos_q⟩
  have hNk₀ : (0 : ℝ) < (N k₀ : ℝ) - 1 := by
    have h2 : (2 : ℝ) ≤ (N k₀ : ℝ) := by exact_mod_cast hN k₀
    linarith
  have hterm_k₀ : 0 < (2 / ((N k₀ : ℝ) - 1)) *
      ∑ q ∈ Finset.univ.filter (fun q : Fin (N k₀) × Fin (N k₀) ↦ q.1 < q.2),
        (dist (A.x k₀ q.1) (A.x k₀ q.2)) ^ p :=
    mul_pos (div_pos (by norm_num) hNk₀) hsum_inner
  have hterm_nn : ∀ k : Fin K, 0 ≤ (2 / ((N k : ℝ) - 1)) *
      ∑ q ∈ Finset.univ.filter (fun q : Fin (N k) × Fin (N k) ↦ q.1 < q.2),
        (dist (A.x k q.1) (A.x k q.2)) ^ p := fun k ↦ by
    have hNk : (0 : ℝ) < (N k : ℝ) - 1 := by
      have h2 : (2 : ℝ) ≤ (N k : ℝ) := by exact_mod_cast hN k
      linarith
    exact mul_nonneg (div_nonneg (by norm_num) hNk.le)
      (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg dist_nonneg p)
  have hsum_outer : 0 < ∑ k : Fin K, (2 / ((N k : ℝ) - 1)) *
      ∑ q ∈ Finset.univ.filter (fun q : Fin (N k) × Fin (N k) ↦ q.1 < q.2),
        (dist (A.x k q.1) (A.x k q.2)) ^ p :=
    Finset.sum_pos' (fun k _ ↦ hterm_nn k) ⟨k₀, Finset.mem_univ k₀, hterm_k₀⟩
  have htot_pos : 0 < A.totalSamples := by
    rw [FeasibleAllocation.totalSamples_eq]
    exact Finset.sum_pos' (fun _ _ ↦ Nat.zero_le _)
      ⟨k₀, Finset.mem_univ k₀, lt_of_lt_of_le (by omega) (hN k₀)⟩
  rw [averageKernelSize_apply]
  exact Real.rpow_pos_of_pos (mul_pos (inv_pos.mpr (Nat.cast_pos.mpr htot_pos)) hsum_outer) _

/-- Non-vanishing of `accuracyLimit A.dataset p` (`c_lim(D_M, p) > 0`, `arxivedited.tex:238-240`)
when some block contains two distinct feasible signals. -/
theorem accuracyLimit_pos_of_ne {X Z Y : Type*} [MetricSpace X]
    {F : X → Z → Y} {M₁ : Set X} {E : Set Z} {K : ℕ} {N : Fin K → ℕ}
    (A : FeasibleAllocation F M₁ E K N) {p : ℝ} (hp : 1 ≤ p)
    (hN : ∀ k : Fin K, 2 ≤ N k)
    (hne : ∃ k : Fin K, ∃ n n' : Fin (N k), A.x k n ≠ A.x k n') :
    0 < accuracyLimit A.dataset p :=
  lt_of_lt_of_le (mul_pos (by norm_num)
    (averageKernelSize_pos_of_ne A (lt_of_lt_of_le zero_lt_one hp) hN hne))
    (half_averageKernelSize_le_accuracyLimit A hp hN)

/-- Non-vanishing of `accuracyLimit D p` (`c_lim(D_M, p) > 0`, `arxivedited.tex:238-240`)
for any dataset `D : Fin M → X × Y` containing two distinct signals with the same measurement. -/
theorem accuracyLimit_pos_of_dataset_ne {X Y : Type*} [MetricSpace X] {M : ℕ}
    (D : Fin M → X × Y) {p : ℝ} (hp : 0 < p)
    (hne : ∃ m₁ m₂ : Fin M, (D m₁).2 = (D m₂).2 ∧ (D m₁).1 ≠ (D m₂).1) :
    0 < accuracyLimit D p := by
  rcases hne with ⟨m₁, m₂, hy, hne⟩
  have hM : 0 < M := Fin.pos m₁
  have hd_pos : 0 < dist (D m₁).1 (D m₂).1 := dist_pos.mpr hne
  let c : ℝ := ((M : ℝ)⁻¹ * (dist (D m₁).1 (D m₂).1 / 2) ^ p) ^ (1 / p)
  have hc_pos : 0 < c := Real.rpow_pos_of_pos
    (mul_pos (inv_pos.mpr (Nat.cast_pos.mpr hM)) (Real.rpow_pos_of_pos (half_pos hd_pos) p)) _
  rw [accuracyLimit_apply]
  refine lt_of_lt_of_le hc_pos (le_csInf
    ⟨_, fun _ ↦ {(D ⟨0, hM⟩).1}, fun _ ↦ ⟨Set.singleton_nonempty _,
      Bornology.isBounded_singleton⟩, rfl⟩ ?_)
  rintro _ ⟨φ, hφ, rfl⟩
  rcases (hφ m₁).1 with ⟨z, hz⟩
  have hbd : Bornology.IsBounded (φ (D m₁).2) := (hφ m₁).2
  have h1 : dist (D m₁).1 z ≤ Metric.hausdorffDist ({(D m₁).1} : Set X) (φ (D m₁).2) :=
    dist_le_hausdorffDist_of_mem hbd hz
  have h2 : dist (D m₂).1 z ≤ Metric.hausdorffDist ({(D m₂).1} : Set X) (φ (D m₂).2) := by
    rw [← hy]; exact dist_le_hausdorffDist_of_mem hbd hz
  have hmax : dist (D m₁).1 (D m₂).1 / 2 ≤
      max (Metric.hausdorffDist ({(D m₁).1} : Set X) (φ (D m₁).2))
        (Metric.hausdorffDist ({(D m₂).1} : Set X) (φ (D m₂).2)) := by
    have htri : dist (D m₁).1 (D m₂).1 ≤ dist (D m₁).1 z + dist (D m₂).1 z := by
      simpa [dist_comm] using dist_triangle (D m₁).1 z (D m₂).1
    linarith [le_max_left (Metric.hausdorffDist ({(D m₁).1} : Set X) (φ (D m₁).2))
      (Metric.hausdorffDist ({(D m₂).1} : Set X) (φ (D m₂).2)),
      le_max_right (Metric.hausdorffDist ({(D m₁).1} : Set X) (φ (D m₁).2))
      (Metric.hausdorffDist ({(D m₂).1} : Set X) (φ (D m₂).2))]
  have hpow : (dist (D m₁).1 (D m₂).1 / 2) ^ p ≤
      ∑ m : Fin M, (Metric.hausdorffDist ({(D m).1} : Set X) (φ (D m).2)) ^ p := by
    rcases le_total (Metric.hausdorffDist ({(D m₁).1} : Set X) (φ (D m₁).2))
        (Metric.hausdorffDist ({(D m₂).1} : Set X) (φ (D m₂).2)) with hle | hle
    · rw [max_eq_right hle] at hmax
      exact (Real.rpow_le_rpow (half_pos hd_pos).le hmax hp.le).trans
        (Finset.single_le_sum (f := fun m : Fin M ↦
          (Metric.hausdorffDist ({(D m).1} : Set X) (φ (D m).2)) ^ p)
          (fun _ _ ↦ Real.rpow_nonneg Metric.hausdorffDist_nonneg p) (Finset.mem_univ m₂))
    · rw [max_eq_left hle] at hmax
      exact (Real.rpow_le_rpow (half_pos hd_pos).le hmax hp.le).trans
        (Finset.single_le_sum (f := fun m : Fin M ↦
          (Metric.hausdorffDist ({(D m).1} : Set X) (φ (D m).2)) ^ p)
          (fun _ _ ↦ Real.rpow_nonneg Metric.hausdorffDist_nonneg p) (Finset.mem_univ m₁))
  rw [empiricalReconError_apply]
  exact Real.rpow_le_rpow (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg M))
    (Real.rpow_nonneg (half_pos hd_pos).le p))
    (mul_le_mul_of_nonneg_left hpow (inv_nonneg.mpr (Nat.cast_nonneg M)))
    (one_div_pos.mpr hp).le

end LowerBound

/-! ### 3. Block minimizer existence, attainment, and upper bound (`thm:lowerboundapprx`) -/

section OptimalDecoder

/-- Normalized $p$-th power block distance objective
$f_k(z) = N_0^{-1} \sum_{n=1}^{N_0} d_{\mathcal{X}}(x_n, z)^p$. -/
noncomputable def blockObj {X : Type*} [PseudoMetricSpace X] {N₀ : ℕ}
    (x : Fin N₀ → X) (p : ℝ) (z : X) : ℝ :=
  (N₀ : ℝ)⁻¹ * ∑ n : Fin N₀, (dist (x n) z) ^ p

theorem blockObj_def {X : Type*} [PseudoMetricSpace X] {N₀ : ℕ}
    (x : Fin N₀ → X) (p : ℝ) :
    blockObj x p = fun z ↦ (N₀ : ℝ)⁻¹ * ∑ n : Fin N₀, (dist (x n) z) ^ p := by rfl

@[simp, grind =] theorem blockObj_apply {X : Type*} [PseudoMetricSpace X] {N₀ : ℕ}
    (x : Fin N₀ → X) (p : ℝ) (z : X) :
    blockObj x p z = (N₀ : ℝ)⁻¹ * ∑ n : Fin N₀, (dist (x n) z) ^ p := by rfl

theorem blockObj_nonneg {X : Type*} [PseudoMetricSpace X] {N₀ : ℕ}
    (x : Fin N₀ → X) (p : ℝ) (z : X) : 0 ≤ blockObj x p z := by
  rw [blockObj_apply]
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N₀))
    (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg dist_nonneg p)

private lemma blockObj_rpow_sub_le {X : Type*} [PseudoMetricSpace X] {N₀ : ℕ}
    (hN₀ : 0 < N₀) (x : Fin N₀ → X) {p : ℝ} (hp : 1 ≤ p) (a b : X) :
    (blockObj x p a) ^ (1 / p) ≤ (blockObj x p b) ^ (1 / p) + dist a b := by
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have hN0_pos : (0 : ℝ) < N₀ := Nat.cast_pos.mpr hN₀
  have hinv_nn : (0 : ℝ) ≤ (N₀ : ℝ)⁻¹ := inv_nonneg.mpr hN0_pos.le
  have hsum_le : ∑ n : Fin N₀, (dist (x n) a) ^ p ≤
      ∑ n : Fin N₀, (dist (x n) b + dist a b) ^ p :=
    Finset.sum_le_sum fun n _ ↦ Real.rpow_le_rpow dist_nonneg
      (by simpa [dist_comm a b] using dist_triangle (x n) b a) hp0.le
  have hpow_le : (blockObj x p a) ^ (1 / p) ≤
      ((N₀ : ℝ)⁻¹ * ∑ n : Fin N₀, (dist (x n) b + dist a b) ^ p) ^ (1 / p) :=
    Real.rpow_le_rpow (blockObj_nonneg x p a)
      (by rw [blockObj_apply]; exact mul_le_mul_of_nonneg_left hsum_le hinv_nn)
      (one_div_nonneg.mpr hp0.le)
  have hmink : (∑ n : Fin N₀, (dist (x n) b + dist a b) ^ p) ^ (1 / p) ≤
      (∑ n : Fin N₀, (dist (x n) b) ^ p) ^ (1 / p) + (∑ _n : Fin N₀, (dist a b) ^ p) ^ (1 / p) :=
    Real.Lp_add_le_of_nonneg Finset.univ hp (fun _ _ ↦ dist_nonneg) (fun _ _ ↦ dist_nonneg)
  have hscaled := mul_le_mul_of_nonneg_left hmink (Real.rpow_nonneg hinv_nn (1 / p))
  rw [← Real.mul_rpow hinv_nn (Finset.sum_nonneg fun _ _ ↦
    Real.rpow_nonneg (add_nonneg dist_nonneg dist_nonneg) p)] at hscaled
  refine hpow_le.trans (hscaled.trans_eq ?_)
  rw [mul_add, ← Real.mul_rpow hinv_nn (Finset.sum_nonneg fun _ _ ↦
    Real.rpow_nonneg dist_nonneg p), ← Real.mul_rpow hinv_nn (Finset.sum_nonneg fun _ _ ↦
    Real.rpow_nonneg dist_nonneg p), ← blockObj_apply]
  congr 1
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, one_div]
  rw [← mul_assoc, inv_mul_cancel₀ hN0_pos.ne', one_mul, Real.rpow_rpow_inv dist_nonneg hp0.ne']

/-- Step (I) of Theorem `thm:lowerboundapprx`: by Minkowski's inequality,
`(blockObj x p ·) ^ (1/p)` is 1-Lipschitz for `0 < N₀` and `1 ≤ p`. -/
theorem blockObj_rpow_lipschitz {X : Type*} [PseudoMetricSpace X] {N₀ : ℕ}
    (hN₀ : 0 < N₀) (x : Fin N₀ → X) {p : ℝ} (hp : 1 ≤ p) (z z' : X) :
    |(blockObj x p z) ^ (1 / p) - (blockObj x p z') ^ (1 / p)| ≤ dist z z' :=
  abs_sub_le_iff.mpr ⟨by linarith [blockObj_rpow_sub_le hN₀ x hp z z'],
    by linarith [blockObj_rpow_sub_le hN₀ x hp z' z, dist_comm z' z]⟩

/-- 1-Lipschitz continuity of `z ↦ (blockObj x p z) ^ (1 / p)`. -/
theorem lipschitzWith_blockObj_rpow {X : Type*} [PseudoMetricSpace X] {N₀ : ℕ}
    (hN₀ : 0 < N₀) (x : Fin N₀ → X) {p : ℝ} (hp : 1 ≤ p) :
    LipschitzWith 1 (fun z ↦ (blockObj x p z) ^ (1 / p)) :=
  lipschitzWith_iff_dist_le_mul.mpr fun z z' ↦ by
    simpa [Real.dist_eq] using blockObj_rpow_lipschitz hN₀ x hp z z'

/-- Continuity of `blockObj x p` for `1 ≤ p` (established via `lipschitzWith_blockObj_rpow`). -/
theorem continuous_blockObj {X : Type*} [PseudoMetricSpace X] {N₀ : ℕ}
    (x : Fin N₀ → X) {p : ℝ} (hp : 1 ≤ p) :
    Continuous (blockObj x p) := by
  rcases Nat.eq_zero_or_pos N₀ with rfl | hN₀
  · simpa [blockObj_def] using continuous_const
  · have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp
    have heq : blockObj x p = fun z ↦ ((blockObj x p z) ^ (1 / p)) ^ p := by
      ext z; rw [one_div, Real.rpow_inv_rpow (blockObj_nonneg x p z) hp0.ne']
    rw [heq]
    exact (lipschitzWith_blockObj_rpow hN₀ x hp).continuous.rpow_const (fun _ ↦ Or.inr hp0.le)

/-- Step (II) of Theorem `thm:lowerboundapprx`: outside `Metric.closedBall (x n₀) (2 * r)`
where `r` bounds all pairwise distances among `{x n}`,
`blockObj x p z ≥ r ^ p ≥ blockObj x p (x n₀)`. -/
theorem blockObj_ge_of_notMem_closedBall {X : Type*} [PseudoMetricSpace X] {N₀ : ℕ}
    (hN₀ : 0 < N₀) (x : Fin N₀ → X) {p : ℝ} (hp : 0 ≤ p) {r : ℝ}
    (hr : ∀ n n' : Fin N₀, dist (x n) (x n') ≤ r) (n₀ : Fin N₀)
    {z : X} (hz : z ∉ Metric.closedBall (x n₀) (2 * r)) :
    blockObj x p (x n₀) ≤ r ^ p ∧ r ^ p ≤ blockObj x p z := by
  have hr0 : 0 ≤ r := by simpa using hr n₀ n₀
  have hN0_pos : (0 : ℝ) < N₀ := Nat.cast_pos.mpr hN₀
  have h2r : 2 * r < dist z (x n₀) := by simpa [Metric.mem_closedBall, not_le] using hz
  have hinv_N0 : (N₀ : ℝ)⁻¹ * ((N₀ : ℝ) * r ^ p) = r ^ p := by
    rw [← mul_assoc, inv_mul_cancel₀ hN0_pos.ne', one_mul]
  refine ⟨?_, ?_⟩
  · rw [blockObj_apply]
    have hsum : ∑ n : Fin N₀, (dist (x n) (x n₀)) ^ p ≤ (N₀ : ℝ) * r ^ p :=
      (Finset.sum_le_sum (s := Finset.univ) fun n _ ↦
        Real.rpow_le_rpow dist_nonneg (hr n n₀) hp).trans_eq (by simp)
    exact (mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hN0_pos.le)).trans_eq hinv_N0
  · rw [blockObj_apply]
    have hsum : (N₀ : ℝ) * r ^ p ≤ ∑ n : Fin N₀, (dist (x n) z) ^ p :=
      (Finset.sum_le_sum (s := Finset.univ) fun n _ ↦ Real.rpow_le_rpow hr0 (by
        have htri : dist z (x n₀) ≤ dist (x n) z + dist (x n) (x n₀) := by
          simpa [dist_comm] using dist_triangle z (x n) (x n₀)
        linarith [hr n n₀]) hp).trans_eq' (by simp)
    exact hinv_N0.symm.trans_le (mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hN0_pos.le))

/-- Existence of a global minimizer `z* : X` of the block reconstruction objective
`z ↦ ∑ n, dist (x n) z ^ p` when `ProperSpace (SeparationQuotient X)` holds. -/
theorem exists_isMinOn_blockObj {X : Type*} [PseudoMetricSpace X]
    [ProperSpace (SeparationQuotient X)] {N₀ : ℕ} (hN₀ : 0 < N₀)
    (x : Fin N₀ → X) {p : ℝ} (hp : 1 ≤ p) :
    ∃ zstar : X, IsMinOn (fun z ↦ ∑ n : Fin N₀, (dist (x n) z) ^ p) Set.univ zstar := by
  have hp0 : 0 ≤ p := zero_le_one.trans hp
  let n₀ : Fin N₀ := ⟨0, hN₀⟩
  let r : ℝ := (Finset.univ.sup (fun q : Fin N₀ × Fin N₀ ↦ nndist (x q.1) (x q.2)) : ℝ≥0)
  have hr : ∀ n n' : Fin N₀, dist (x n) (x n') ≤ r := fun n n' ↦ by
    exact_mod_cast Finset.le_sup (f := fun q : Fin N₀ × Fin N₀ ↦ nndist (x q.1) (x q.2))
      (Finset.mem_univ (n, n'))
  have hr0 : 0 ≤ r := by simpa using hr n₀ n₀
  let objQuot : SeparationQuotient X → ℝ :=
    fun q ↦ (N₀ : ℝ)⁻¹ * ∑ n : Fin N₀, (dist (SeparationQuotient.mk (x n)) q) ^ p
  have hobjQuot_mk : ∀ z : X, objQuot (SeparationQuotient.mk z) = blockObj x p z := fun z ↦ by
    simp only [objQuot, blockObj_apply, SeparationQuotient.dist_mk]
  have hcont_quot : Continuous objQuot := continuous_const.mul (continuous_finsetSum Finset.univ
    fun n _ ↦ (continuous_const.dist continuous_id).rpow_const (fun _ ↦ Or.inr hp0))
  let B : Set (SeparationQuotient X) :=
    Metric.closedBall (SeparationQuotient.mk (x n₀)) (2 * r)
  have hB_cpt : IsCompact B := isCompact_closedBall _ _
  rcases hB_cpt.exists_isMinOn
      ⟨SeparationQuotient.mk (x n₀), Metric.mem_closedBall_self (by linarith)⟩
      hcont_quot.continuousOn with ⟨qstar, _, hqmin⟩
  rcases SeparationQuotient.surjective_mk qstar with ⟨zstar, rfl⟩
  refine ⟨zstar, fun z _ ↦ ?_⟩
  have hmin_avg : blockObj x p zstar ≤ blockObj x p z := by
    by_cases hz : z ∈ Metric.closedBall (x n₀) (2 * r)
    · have hqz : SeparationQuotient.mk z ∈ B := by
        simpa [B, Metric.mem_closedBall, dist_comm, SeparationQuotient.dist_mk] using hz
      simpa [hobjQuot_mk] using hqmin hqz
    · have hx0_le : blockObj x p zstar ≤ blockObj x p (x n₀) := by
        simpa [hobjQuot_mk] using hqmin (Metric.mem_closedBall_self (by linarith) :
          SeparationQuotient.mk (x n₀) ∈ B)
      have hx0_z := blockObj_ge_of_notMem_closedBall hN₀ x hp0 hr n₀ hz
      exact hx0_le.trans (hx0_z.1.trans hx0_z.2)
  rw [blockObj_apply, blockObj_apply] at hmin_avg
  exact le_of_mul_le_mul_left hmin_avg (inv_pos.mpr (Nat.cast_pos.mpr hN₀))

/-- Any single-valued decoder `θ : Y → X` whose values on `{A.y k}` minimize each block objective
attains both `singleAccuracyLimit` and `accuracyLimit`, and achieves reconstruction error at most
`averageKernelSize A p`. -/
theorem isMinOn_sum_rpow_singleton_attains_accuracyLimit {X Z Y : Type*} [PseudoMetricSpace X]
    {F : X → Z → Y} {M₁ : Set X} {E : Set Z} {K : ℕ} {N : Fin K → ℕ}
    (A : FeasibleAllocation F M₁ E K N) (θ : Y → X) {p : ℝ} (hp : 1 ≤ p)
    (hN : ∀ k : Fin K, 2 ≤ N k)
    (hmin : ∀ k : Fin K,
      IsMinOn (fun z ↦ ∑ n : Fin (N k), (dist (A.x k n) z) ^ p) Set.univ (θ (A.y k))) :
    singleEmpiricalReconError A.dataset θ p = singleAccuracyLimit A.dataset p ∧
      empiricalReconError A.dataset (fun y ↦ {θ y}) p = accuracyLimit A.dataset p ∧
      singleAccuracyLimit A.dataset p = accuracyLimit A.dataset p ∧
      accuracyLimit A.dataset p ≤ averageKernelSize A p := by
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have hrpow_le : ∀ {a b : ℝ}, 0 ≤ a → 0 ≤ b → a ^ p ≤ b ^ p → a ≤ b := fun ha hb hle ↦ by
    have hroot := Real.rpow_le_rpow (Real.rpow_nonneg ha p) hle (one_div_nonneg.mpr hp0.le)
    rw [show (1 / p : ℝ) = p⁻¹ from one_div p] at hroot
    rwa [Real.rpow_rpow_inv ha hp0.ne', Real.rpow_rpow_inv hb hp0.ne'] at hroot
  have hset_le : ∀ φ : Y → Set X,
      (∀ m : Fin A.totalSamples,
        (φ (A.dataset m).2).Nonempty ∧ Bornology.IsBounded (φ (A.dataset m).2)) →
      empiricalReconError A.dataset (fun y ↦ {θ y}) p ≤ empiricalReconError A.dataset φ p := by
    intro φ hφ
    refine hrpow_le (empiricalReconError_nonneg _ _ _) (empiricalReconError_nonneg _ _ _) ?_
    rw [empiricalReconError_reindexing A (fun y ↦ {θ y}) hp0,
      empiricalReconError_reindexing A φ hp0]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ ?_)
      (inv_nonneg.mpr (Nat.cast_nonneg _))
    let m : Fin A.totalSamples := A.indexEquiv.symm ⟨k, ⟨0, lt_of_lt_of_le (by omega) (hN k)⟩⟩
    have hm_y : (A.dataset m).2 = A.y k := by simp [m]
    rcases hm_y ▸ hφ m with ⟨⟨w, hw⟩, hbd⟩
    calc ∑ n : Fin (N k), (Metric.hausdorffDist ({A.x k n} : Set X) {θ (A.y k)}) ^ p
        = ∑ n : Fin (N k), (dist (A.x k n) (θ (A.y k))) ^ p := by simp
      _ ≤ ∑ n : Fin (N k), (dist (A.x k n) w) ^ p := hmin k (Set.mem_univ w)
      _ ≤ ∑ n : Fin (N k), (Metric.hausdorffDist ({A.x k n} : Set X) (φ (A.y k))) ^ p :=
        Finset.sum_le_sum fun n _ ↦ Real.rpow_le_rpow dist_nonneg
          (dist_le_hausdorffDist_of_mem hbd hw) hp0.le
  have hθ_bd : ∀ m : Fin A.totalSamples,
      (({θ (A.dataset m).2} : Set X).Nonempty ∧
        Bornology.IsBounded ({θ (A.dataset m).2} : Set X)) :=
    fun _ ↦ ⟨Set.singleton_nonempty _, Bornology.isBounded_singleton⟩
  have hlim_eq : empiricalReconError A.dataset (fun y ↦ {θ y}) p = accuracyLimit A.dataset p := by
    refine le_antisymm ?_ (accuracyLimit_le_empiricalReconError A.dataset (fun y ↦ {θ y}) p hθ_bd)
    rw [accuracyLimit_apply]
    exact le_csInf ⟨_, fun y ↦ {θ y}, hθ_bd, rfl⟩ (fun _ ⟨φ, hφ, hr⟩ ↦ hr ▸ hset_le φ hφ)
  have hsgl_eq : singleEmpiricalReconError A.dataset θ p = singleAccuracyLimit A.dataset p := by
    refine le_antisymm ?_ (singleAccuracyLimit_le_singleEmpiricalReconError A.dataset θ p)
    rw [singleAccuracyLimit_apply]
    refine le_csInf ⟨_, θ, rfl⟩ fun _ ⟨ψ, hr⟩ ↦ ?_
    rw [hr, ← empiricalReconError_singleton_eq A.dataset θ p,
      ← empiricalReconError_singleton_eq A.dataset ψ p]
    exact hset_le (fun y ↦ {ψ y})
      (fun _ ↦ ⟨Set.singleton_nonempty _, Bornology.isBounded_singleton⟩)
  have hlims : singleAccuracyLimit A.dataset p = accuracyLimit A.dataset p := by
    rw [← hsgl_eq, ← hlim_eq, empiricalReconError_singleton_eq]
  have hupper : accuracyLimit A.dataset p ≤ averageKernelSize A p := by
    rw [← hlim_eq, empiricalReconError_singleton_eq]
    refine hrpow_le (singleEmpiricalReconError_nonneg _ _ _) (averageKernelSize_nonneg _ _) ?_
    rw [singleEmpiricalReconError_reindexing A θ hp0, averageKernelSize_rpow_eq A hp0]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ ?_)
      (inv_nonneg.mpr (Nat.cast_nonneg _))
    have hNk_real : (0 : ℝ) < N k := Nat.cast_pos.mpr (lt_of_lt_of_le (by omega) (hN k))
    have hNk_sub : (0 : ℝ) < (N k : ℝ) - 1 := by
      have h2 : (2 : ℝ) ≤ (N k : ℝ) := by exact_mod_cast hN k
      linarith
    have hsum_n' : (N k : ℝ) * ∑ n : Fin (N k), (dist (A.x k n) (θ (A.y k))) ^ p ≤
        ∑ n' : Fin (N k), ∑ n : Fin (N k), (dist (A.x k n) (A.x k n')) ^ p :=
      calc (N k : ℝ) * ∑ n : Fin (N k), (dist (A.x k n) (θ (A.y k))) ^ p
          = ∑ _n' : Fin (N k), ∑ n : Fin (N k), (dist (A.x k n) (θ (A.y k))) ^ p := by simp
        _ ≤ ∑ n' : Fin (N k), ∑ n : Fin (N k), (dist (A.x k n) (A.x k n')) ^ p :=
          Finset.sum_le_sum fun n' _ ↦ hmin k (Set.mem_univ (A.x k n'))
    have hsymm := two_mul_sum_lt_symm
      (fun i j : Fin (N k) ↦ (dist (A.x k i) (A.x k j)) ^ p) (fun _ _ ↦ by rw [dist_comm])
    have hdiag : ∑ i : Fin (N k), (dist (A.x k i) (A.x k i)) ^ p = 0 := by simp [hp0.ne']
    rw [hdiag, sub_zero] at hsymm
    rw [Finset.sum_comm, ← hsymm] at hsum_n'
    have hdiv_Nk : ∑ n : Fin (N k), (dist (A.x k n) (θ (A.y k))) ^ p ≤ (2 / (N k : ℝ)) *
        ∑ q ∈ Finset.univ.filter (fun q : Fin (N k) × Fin (N k) ↦ q.1 < q.2),
          (dist (A.x k q.1) (A.x k q.2)) ^ p := by
      have hle := mul_le_mul_of_nonneg_left hsum_n' (inv_pos.mpr hNk_real).le
      rw [← mul_assoc, inv_mul_cancel₀ hNk_real.ne', one_mul] at hle
      simpa [div_eq_mul_inv, mul_assoc, mul_left_comm] using hle
    exact hdiv_Nk.trans (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_left (by norm_num) hNk_sub (by linarith))
      (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg dist_nonneg p))
  exact ⟨hsgl_eq, hlim_eq, hlims, hupper⟩

/-- Erratum #1 characterization: when each block argmin set
`Θ_k = {z | IsMinOn (fun w ↦ ∑ n, dist (A.x k n) w ^ p) univ z}` is a singleton (nonempty and
subsingleton), the full-set argmin decoder attains `accuracyLimit A.dataset p`. (When `Θ_k` is not
a singleton, the full-set argmin decoder can strictly exceed `accuracyLimit`; see
`ErrataWitnesses.lean`.) -/
theorem argmin_set_attains_accuracyLimit_of_subsingleton {X Z Y : Type*} [PseudoMetricSpace X]
    [Nonempty X] {F : X → Z → Y} {M₁ : Set X} {E : Set Z} {K : ℕ} {N : Fin K → ℕ}
    (A : FeasibleAllocation F M₁ E K N) (φ : Y → Set X) {p : ℝ} (hp : 1 ≤ p)
    (hN : ∀ k : Fin K, 2 ≤ N k)
    (hφ_eq : ∀ k : Fin K, φ (A.y k) =
      {z : X | IsMinOn (fun w ↦ ∑ n : Fin (N k), (dist (A.x k n) w) ^ p) Set.univ z})
    (hφ_ne : ∀ k : Fin K, (φ (A.y k)).Nonempty)
    (hφ_sub : ∀ k : Fin K, (φ (A.y k)).Subsingleton) :
    empiricalReconError A.dataset φ p = accuracyLimit A.dataset p := by
  classical
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp
  let zpick : Fin K → X := fun k ↦ (hφ_ne k).some
  let θ : Y → X := fun y ↦
    if h : ∃ k : Fin K, A.y k = y then zpick h.choose else Classical.arbitrary X
  have hθ_eq : ∀ k : Fin K, {θ (A.y k)} = φ (A.y k) := fun k ↦ by
    have hex : ∃ k' : Fin K, A.y k' = A.y k := ⟨k, rfl⟩
    have hmem : zpick hex.choose ∈ φ (A.y hex.choose) := (hφ_ne hex.choose).some_mem
    rw [hex.choose_spec] at hmem
    have hsame : zpick hex.choose = zpick k := (hφ_sub k) hmem (hφ_ne k).some_mem
    dsimp only [θ]
    rw [dite_eq_left hex, hsame]
    exact (Set.Subsingleton.eq_singleton_of_mem (hφ_sub k) (hφ_ne k).some_mem).symm
  have hθ_min : ∀ k : Fin K,
      IsMinOn (fun z ↦ ∑ n : Fin (N k), (dist (A.x k n) z) ^ p) Set.univ (θ (A.y k)) := fun k ↦ by
    have hmem : θ (A.y k) ∈ φ (A.y k) := by rw [← hθ_eq k]; exact Set.mem_singleton _
    rwa [hφ_eq k, Set.mem_ofPred_eq] at hmem
  have hrecon_eq : empiricalReconError A.dataset φ p =
      empiricalReconError A.dataset (fun y ↦ {θ y}) p := by
    have hpow : (empiricalReconError A.dataset φ p) ^ p =
        (empiricalReconError A.dataset (fun y ↦ {θ y}) p) ^ p := by
      rw [empiricalReconError_reindexing A φ hp0,
        empiricalReconError_reindexing A (fun y ↦ {θ y}) hp0]
      exact congrArg _ (Finset.sum_congr rfl fun k _ ↦ by rw [hθ_eq k])
    have hroot := congrArg (· ^ p⁻¹) hpow
    rwa [Real.rpow_rpow_inv (empiricalReconError_nonneg A.dataset φ p) hp0.ne',
      Real.rpow_rpow_inv (empiricalReconError_nonneg A.dataset (fun y ↦ {θ y}) p) hp0.ne']
      at hroot
  rw [hrecon_eq]
  exact (isMinOn_sum_rpow_singleton_attains_accuracyLimit A θ hp hN hθ_min).2.1

/-- Existence and attainment of an optimal single-valued decoder (`thm:lowerboundapprx`, Part 2,
`arxivedited.tex:463-472`) under `Function.Injective A.y` and
`ProperSpace (SeparationQuotient X)`. -/
theorem exists_singleOptimalDecoder_attains {X Z Y : Type*} [PseudoMetricSpace X]
    [ProperSpace (SeparationQuotient X)] [Nonempty X]
    {F : X → Z → Y} {M₁ : Set X} {E : Set Z} {K : ℕ} {N : Fin K → ℕ}
    (A : FeasibleAllocation F M₁ E K N) (hInj : Function.Injective A.y)
    {p : ℝ} (hp : 1 ≤ p) (hN : ∀ k : Fin K, 2 ≤ N k) :
    ∃ θ : Y → X,
      singleEmpiricalReconError A.dataset θ p = singleAccuracyLimit A.dataset p ∧
      empiricalReconError A.dataset (fun y ↦ {θ y}) p = accuracyLimit A.dataset p ∧
      accuracyLimit A.dataset p ≤ averageKernelSize A p := by
  classical
  choose zstar hzstar using fun k : Fin K ↦
    exists_isMinOn_blockObj (lt_of_lt_of_le (by omega) (hN k)) (A.x k) hp
  let θ : Y → X := fun y ↦
    if h : ∃ k : Fin K, A.y k = y then zstar h.choose else Classical.arbitrary X
  have hmin : ∀ k : Fin K,
      IsMinOn (fun z ↦ ∑ n : Fin (N k), (dist (A.x k n) z) ^ p) Set.univ (θ (A.y k)) := fun k ↦ by
    have hex : ∃ k' : Fin K, A.y k' = A.y k := ⟨k, rfl⟩
    dsimp only [θ]
    rw [dite_eq_left hex, hInj hex.choose_spec]
    exact hzstar k
  rcases isMinOn_sum_rpow_singleton_attains_accuracyLimit A θ hp hN hmin with ⟨h1, h2, _, h4⟩
  exact ⟨θ, h1, h2, h4⟩

/-- Existence of a block-minimizing optimal single-valued decoder (`thm:lowerboundapprx`, Part 2,
`arxivedited.tex:463-472`) under `Function.Injective A.y` and
`ProperSpace (SeparationQuotient X)`, explicitly exposing the blockwise `IsMinOn` property
alongside attainment and the upper bound. -/
theorem exists_singleOptimalDecoder_isMinOn_attains {X Z Y : Type*} [PseudoMetricSpace X]
    [ProperSpace (SeparationQuotient X)] [Nonempty X]
    {F : X → Z → Y} {M₁ : Set X} {E : Set Z} {K : ℕ} {N : Fin K → ℕ}
    (A : FeasibleAllocation F M₁ E K N) (hInj : Function.Injective A.y)
    {p : ℝ} (hp : 1 ≤ p) (hN : ∀ k : Fin K, 2 ≤ N k) :
    ∃ θ : Y → X,
      (∀ k : Fin K,
        IsMinOn (fun z ↦ ∑ n : Fin (N k), (dist (A.x k n) z) ^ p) Set.univ (θ (A.y k))) ∧
      singleEmpiricalReconError A.dataset θ p = singleAccuracyLimit A.dataset p ∧
      empiricalReconError A.dataset (fun y ↦ {θ y}) p = accuracyLimit A.dataset p ∧
      accuracyLimit A.dataset p ≤ averageKernelSize A p := by
  classical
  choose zstar hzstar using fun k : Fin K ↦
    exists_isMinOn_blockObj (lt_of_lt_of_le (by omega) (hN k)) (A.x k) hp
  let θ : Y → X := fun y ↦
    if h : ∃ k : Fin K, A.y k = y then zstar h.choose else Classical.arbitrary X
  have hmin : ∀ k : Fin K,
      IsMinOn (fun z ↦ ∑ n : Fin (N k), (dist (A.x k n) z) ^ p) Set.univ (θ (A.y k)) :=
    fun k ↦ by
      have hex : ∃ k' : Fin K, A.y k' = A.y k := ⟨k, rfl⟩
      dsimp only [θ]
      rw [dite_eq_left hex, hInj hex.choose_spec]
      exact hzstar k
  rcases isMinOn_sum_rpow_singleton_attains_accuracyLimit A θ hp hN hmin with ⟨h1, h2, _, h4⟩
  exact ⟨θ, hmin, h1, h2, h4⟩

/-- Coincidence of single-valued and set-valued accuracy limits under `Function.Injective A.y`. -/
theorem singleAccuracyLimit_eq_accuracyLimit {X Z Y : Type*} [PseudoMetricSpace X] [Nonempty X]
    {F : X → Z → Y} {M₁ : Set X} {E : Set Z} {K : ℕ} {N : Fin K → ℕ}
    (A : FeasibleAllocation F M₁ E K N) (hInj : Function.Injective A.y)
    {p : ℝ} (hp : 1 ≤ p) (hN : ∀ k : Fin K, 2 ≤ N k) :
    singleAccuracyLimit A.dataset p = accuracyLimit A.dataset p := by
  classical
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp
  refine le_antisymm ?_ (accuracyLimit_le_singleAccuracyLimit A.dataset hp0)
  let φ₀ : Y → Set X := fun _ ↦ {Classical.arbitrary X}
  have hφ₀ : ∀ m : Fin A.totalSamples,
      (φ₀ (A.dataset m).2).Nonempty ∧ Bornology.IsBounded (φ₀ (A.dataset m).2) :=
    fun _ ↦ ⟨Set.singleton_nonempty _, Bornology.isBounded_singleton⟩
  rw [accuracyLimit_apply]
  refine le_csInf ⟨_, φ₀, hφ₀, rfl⟩ ?_
  rintro _ ⟨φ, hφ, rfl⟩
  have hφ_k : ∀ k : Fin K, (φ (A.y k)).Nonempty ∧ Bornology.IsBounded (φ (A.y k)) := fun k ↦ by
    let m : Fin A.totalSamples := A.indexEquiv.symm ⟨k, ⟨0, lt_of_lt_of_le (by omega) (hN k)⟩⟩
    simpa [m, A.dataset_indexEquiv_symm] using hφ m
  choose z hz using fun k : Fin K ↦ (hφ_k k).1
  let ψ : Y → X := fun y ↦
    if h : ∃ k : Fin K, A.y k = y then z h.choose else Classical.arbitrary X
  have hψ_eq : ∀ k : Fin K, ψ (A.y k) = z k := fun k ↦ by
    have hex : ∃ k' : Fin K, A.y k' = A.y k := ⟨k, rfl⟩
    dsimp only [ψ]
    rw [dite_eq_left hex, hInj hex.choose_spec]
  refine (singleAccuracyLimit_le_singleEmpiricalReconError A.dataset ψ p).trans ?_
  have hpow : (singleEmpiricalReconError A.dataset ψ p) ^ p ≤
      (empiricalReconError A.dataset φ p) ^ p := by
    rw [singleEmpiricalReconError_reindexing A ψ hp0, empiricalReconError_reindexing A φ hp0]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun n _ ↦ ?_)
      (inv_nonneg.mpr (Nat.cast_nonneg _))
    rw [hψ_eq k]
    exact Real.rpow_le_rpow dist_nonneg (dist_le_hausdorffDist_of_mem (hφ_k k).2 (hz k)) hp0.le
  have hroot := Real.rpow_le_rpow
    (Real.rpow_nonneg (singleEmpiricalReconError_nonneg A.dataset ψ p) p)
    hpow (one_div_nonneg.mpr hp0.le)
  rw [show (1 / p : ℝ) = p⁻¹ from one_div p,
    Real.rpow_rpow_inv (singleEmpiricalReconError_nonneg A.dataset ψ p) hp0.ne',
    Real.rpow_rpow_inv (empiricalReconError_nonneg A.dataset φ p) hp0.ne'] at hroot
  exact hroot

/-- Full two-sided accuracy-limit sandwich of Theorem `thm:lowerboundapprx`
(`arxivedited.tex:465`):
`(1/2) * averageKernelSize A p ≤ accuracyLimit A.dataset p ≤ averageKernelSize A p`. -/
theorem accuracyBounds_sandwich {X Z Y : Type*} [PseudoMetricSpace X] [Nonempty X]
    {F : X → Z → Y} {M₁ : Set X} {E : Set Z} {K : ℕ} {N : Fin K → ℕ}
    (A : FeasibleAllocation F M₁ E K N) (hInj : Function.Injective A.y)
    {p : ℝ} (hp : 1 ≤ p) (hN : ∀ k : Fin K, 2 ≤ N k) :
    (1 / 2 : ℝ) * averageKernelSize A p ≤ accuracyLimit A.dataset p ∧
      accuracyLimit A.dataset p ≤ averageKernelSize A p := by
  classical
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp
  refine ⟨half_averageKernelSize_le_accuracyLimit A hp hN, ?_⟩
  have hex_min : ∀ k : Fin K, ∃ n₀ : Fin (N k), ∀ n' : Fin (N k),
      ∑ n : Fin (N k), (dist (A.x k n) (A.x k n₀)) ^ p ≤
        ∑ n : Fin (N k), (dist (A.x k n) (A.x k n')) ^ p := fun k ↦ by
    have hne : (Finset.univ : Finset (Fin (N k))).Nonempty :=
      ⟨⟨0, lt_of_lt_of_le (by omega) (hN k)⟩, Finset.mem_univ _⟩
    rcases Finset.exists_min_image Finset.univ
        (fun n' : Fin (N k) ↦ ∑ n : Fin (N k), (dist (A.x k n) (A.x k n')) ^ p) hne with
      ⟨n₀, _, hn₀⟩
    exact ⟨n₀, fun n' ↦ hn₀ n' (Finset.mem_univ n')⟩
  choose n₀ hn₀ using hex_min
  let θ : Y → X := fun y ↦
    if h : ∃ k : Fin K, A.y k = y then A.x h.choose (n₀ h.choose) else Classical.arbitrary X
  have hθ_eq : ∀ k : Fin K, θ (A.y k) = A.x k (n₀ k) := fun k ↦ by
    have hex : ∃ k' : Fin K, A.y k' = A.y k := ⟨k, rfl⟩
    dsimp only [θ]
    rw [dite_eq_left hex, hInj hex.choose_spec]
  refine (accuracyLimit_le_singleAccuracyLimit A.dataset hp0).trans
    ((singleAccuracyLimit_le_singleEmpiricalReconError A.dataset θ p).trans ?_)
  have hpow : (singleEmpiricalReconError A.dataset θ p) ^ p ≤ (averageKernelSize A p) ^ p := by
    rw [singleEmpiricalReconError_reindexing A θ hp0, averageKernelSize_rpow_eq A hp0]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ ?_)
      (inv_nonneg.mpr (Nat.cast_nonneg _))
    have hNk_real : (0 : ℝ) < N k := Nat.cast_pos.mpr (lt_of_lt_of_le (by omega) (hN k))
    have hNk_sub : (0 : ℝ) < (N k : ℝ) - 1 := by
      have h2 : (2 : ℝ) ≤ (N k : ℝ) := by exact_mod_cast hN k
      linarith
    have hsum_n' : (N k : ℝ) * ∑ n : Fin (N k), (dist (A.x k n) (θ (A.y k))) ^ p ≤
        ∑ n' : Fin (N k), ∑ n : Fin (N k), (dist (A.x k n) (A.x k n')) ^ p := by
      rw [hθ_eq k]
      calc (N k : ℝ) * ∑ n : Fin (N k), (dist (A.x k n) (A.x k (n₀ k))) ^ p
          = ∑ _n' : Fin (N k), ∑ n : Fin (N k), (dist (A.x k n) (A.x k (n₀ k))) ^ p := by simp
        _ ≤ ∑ n' : Fin (N k), ∑ n : Fin (N k), (dist (A.x k n) (A.x k n')) ^ p :=
          Finset.sum_le_sum fun n' _ ↦ hn₀ k n'
    have hsymm := two_mul_sum_lt_symm
      (fun i j : Fin (N k) ↦ (dist (A.x k i) (A.x k j)) ^ p) (fun _ _ ↦ by rw [dist_comm])
    have hdiag : ∑ i : Fin (N k), (dist (A.x k i) (A.x k i)) ^ p = 0 := by simp [hp0.ne']
    rw [hdiag, sub_zero] at hsymm
    rw [Finset.sum_comm, ← hsymm] at hsum_n'
    have hdiv_Nk : ∑ n : Fin (N k), (dist (A.x k n) (θ (A.y k))) ^ p ≤ (2 / (N k : ℝ)) *
        ∑ q ∈ Finset.univ.filter (fun q : Fin (N k) × Fin (N k) ↦ q.1 < q.2),
          (dist (A.x k q.1) (A.x k q.2)) ^ p := by
      have hle := mul_le_mul_of_nonneg_left hsum_n' (inv_pos.mpr hNk_real).le
      rw [← mul_assoc, inv_mul_cancel₀ hNk_real.ne', one_mul] at hle
      simpa [div_eq_mul_inv, mul_assoc, mul_left_comm] using hle
    exact hdiv_Nk.trans (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_left (by norm_num) hNk_sub (by linarith))
      (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg dist_nonneg p))
  have hroot := Real.rpow_le_rpow
    (Real.rpow_nonneg (singleEmpiricalReconError_nonneg A.dataset θ p) p)
    hpow (one_div_nonneg.mpr hp0.le)
  rw [show (1 / p : ℝ) = p⁻¹ from one_div p,
    Real.rpow_rpow_inv (singleEmpiricalReconError_nonneg A.dataset θ p) hp0.ne',
    Real.rpow_rpow_inv (averageKernelSize_nonneg A p) hp0.ne'] at hroot
  exact hroot

end OptimalDecoder

/-! ### 4. Lipschitz and regularized decoder corollaries, and Remark 3.4 -/

section Corollaries

/-- `singleAccuracyLimit` is bounded above by the infimum of empirical error over Lipschitz
decoders (`arxivedited.tex:476-479`). -/
theorem singleAccuracyLimit_le_lipschitz_inf {X Z Y : Type*}
    [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {F : X → Z → Y} {M₁ : Set X} {E : Set Z} {K : ℕ} {N : Fin K → ℕ}
    (A : FeasibleAllocation F M₁ E K N) (p : ℝ) :
    singleAccuracyLimit A.dataset p ≤
      sInf {r : ℝ | ∃ φ : Y → X, (∃ L : ℝ≥0, LipschitzWith L φ) ∧
        r = singleEmpiricalReconError A.dataset φ p} := by
  by_cases hfun : Nonempty (Y → X)
  · rcases hfun with ⟨φ₀⟩
    refine le_csInf ?_ fun _ ⟨φ, _, hr⟩ ↦
        hr ▸ singleAccuracyLimit_le_singleEmpiricalReconError A.dataset φ p
    by_cases hY : Nonempty Y
    · rcases hY with ⟨y₀⟩
      exact ⟨_, fun _ ↦ φ₀ y₀, ⟨0, LipschitzWith.const' _⟩, rfl⟩
    · have hEY : IsEmpty Y := not_nonempty_iff.mp hY
      exact ⟨_, φ₀, ⟨0, fun y _ ↦ (hEY.false y).elim⟩, rfl⟩
  · rw [not_nonempty_iff] at hfun
    have h1 : {r : ℝ | ∃ φ : Y → X, (∃ L : ℝ≥0, LipschitzWith L φ) ∧
        r = singleEmpiricalReconError A.dataset φ p} = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun _ ⟨φ, _⟩ ↦ hfun.false φ
    have h2 : {r : ℝ | ∃ φ : Y → X, r = singleEmpiricalReconError A.dataset φ p} = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun _ ⟨φ, _⟩ ↦ hfun.false φ
    rw [singleAccuracyLimit_apply, h1, h2]

/-- `accuracyLimit` is bounded above by the infimum of empirical error over Lipschitz decoders
(`arxivedited.tex:476-479`). -/
theorem accuracyLimit_le_lipschitz_inf {X Z Y : Type*}
    [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {F : X → Z → Y} {M₁ : Set X} {E : Set Z} {K : ℕ} {N : Fin K → ℕ}
    (A : FeasibleAllocation F M₁ E K N) {p : ℝ} (hp : 0 < p) :
    accuracyLimit A.dataset p ≤
      sInf {r : ℝ | ∃ φ : Y → X, (∃ L : ℝ≥0, LipschitzWith L φ) ∧
        r = singleEmpiricalReconError A.dataset φ p} :=
  (accuracyLimit_le_singleAccuracyLimit A.dataset hp).trans
    (singleAccuracyLimit_le_lipschitz_inf A p)

/-- Lower bound for Lipschitz continuous decoders (`arxivedited.tex:475-479`). -/
theorem half_averageKernelSize_le_lipschitz_inf {X Z Y : Type*}
    [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {F : X → Z → Y} {M₁ : Set X} {E : Set Z} {K : ℕ} {N : Fin K → ℕ}
    (A : FeasibleAllocation F M₁ E K N) {p : ℝ} (hp : 1 ≤ p)
    (hN : ∀ k : Fin K, 2 ≤ N k) :
    (1 / 2 : ℝ) * averageKernelSize A p ≤
      sInf {r : ℝ | ∃ φ : Y → X, (∃ L : ℝ≥0, LipschitzWith L φ) ∧
        r = singleEmpiricalReconError A.dataset φ p} :=
  (half_averageKernelSize_le_singleAccuracyLimit A hp hN).trans
    (singleAccuracyLimit_le_lipschitz_inf A p)

/-- `singleAccuracyLimit` is bounded above by the infimum of empirical error over decoders
Lipschitz on `measurementImage F M₁ E` (`arxivedited.tex:476-479`). -/
theorem singleAccuracyLimit_le_lipschitzOn_inf {X Z Y : Type*}
    [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {F : X → Z → Y} {M₁ : Set X} {E : Set Z} {K : ℕ} {N : Fin K → ℕ}
    (A : FeasibleAllocation F M₁ E K N) (p : ℝ) :
    singleAccuracyLimit A.dataset p ≤
      sInf {r : ℝ | ∃ φ : Y → X, (∃ L : ℝ≥0, LipschitzOnWith L φ (measurementImage F M₁ E)) ∧
        r = singleEmpiricalReconError A.dataset φ p} := by
  by_cases hfun : Nonempty (Y → X)
  · rcases hfun with ⟨φ₀⟩
    refine le_csInf ?_ fun _ ⟨φ, _, hr⟩ ↦
        hr ▸ singleAccuracyLimit_le_singleEmpiricalReconError A.dataset φ p
    by_cases hY : Nonempty Y
    · rcases hY with ⟨y₀⟩
      exact ⟨_, fun _ ↦ φ₀ y₀, ⟨0, (LipschitzWith.const' _).lipschitzOnWith⟩, rfl⟩
    · have hEY : IsEmpty Y := not_nonempty_iff.mp hY
      exact ⟨_, φ₀, ⟨0, fun y _ ↦ (hEY.false y).elim⟩, rfl⟩
  · rw [not_nonempty_iff] at hfun
    have h1 : {r : ℝ | ∃ φ : Y → X,
        (∃ L : ℝ≥0, LipschitzOnWith L φ (measurementImage F M₁ E)) ∧
        r = singleEmpiricalReconError A.dataset φ p} = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun _ ⟨φ, _⟩ ↦ hfun.false φ
    have h2 : {r : ℝ | ∃ φ : Y → X, r = singleEmpiricalReconError A.dataset φ p} = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun _ ⟨φ, _⟩ ↦ hfun.false φ
    rw [singleAccuracyLimit_apply, h1, h2]

/-- `accuracyLimit` is bounded above by the infimum of empirical error over decoders
Lipschitz on `measurementImage F M₁ E` (`arxivedited.tex:476-479`). -/
theorem accuracyLimit_le_lipschitzOn_inf {X Z Y : Type*}
    [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {F : X → Z → Y} {M₁ : Set X} {E : Set Z} {K : ℕ} {N : Fin K → ℕ}
    (A : FeasibleAllocation F M₁ E K N) {p : ℝ} (hp : 0 < p) :
    accuracyLimit A.dataset p ≤
      sInf {r : ℝ | ∃ φ : Y → X, (∃ L : ℝ≥0, LipschitzOnWith L φ (measurementImage F M₁ E)) ∧
        r = singleEmpiricalReconError A.dataset φ p} :=
  (accuracyLimit_le_singleAccuracyLimit A.dataset hp).trans
    (singleAccuracyLimit_le_lipschitzOn_inf A p)

/-- Lower bound for decoders Lipschitz continuous on `measurementImage F M₁ E`
(`arxivedited.tex:475-479`). -/
theorem half_averageKernelSize_le_lipschitzOn_inf {X Z Y : Type*}
    [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {F : X → Z → Y} {M₁ : Set X} {E : Set Z} {K : ℕ} {N : Fin K → ℕ}
    (A : FeasibleAllocation F M₁ E K N) {p : ℝ} (hp : 1 ≤ p)
    (hN : ∀ k : Fin K, 2 ≤ N k) :
    (1 / 2 : ℝ) * averageKernelSize A p ≤
      sInf {r : ℝ | ∃ φ : Y → X, (∃ L : ℝ≥0, LipschitzOnWith L φ (measurementImage F M₁ E)) ∧
        r = singleEmpiricalReconError A.dataset φ p} :=
  (half_averageKernelSize_le_singleAccuracyLimit A hp hN).trans
    (singleAccuracyLimit_le_lipschitzOn_inf A p)

/-- `singleAccuracyLimit` is bounded above by the infimum of empirical error over regularized
decoders when at least one regularized decoder exists (`eq:regsolvers`,
`arxivedited.tex:480-484`). -/
theorem singleAccuracyLimit_le_regularized_inf {X Z Y : Type*}
    [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {F : X → Z → Y} {M₁ : Set X} {E : Set Z} {K : ℕ} {N : Fin K → ℕ}
    (A : FeasibleAllocation F M₁ E K N) (G : X → Y) (R : X → ℝ) (α : ℝ)
    (hex : ∃ φ : Y → X, IsRegularizedDecoder (measurementImage F M₁ E) G R α φ) (p : ℝ) :
    singleAccuracyLimit A.dataset p ≤
      sInf {r : ℝ | ∃ φ : Y → X,
        IsRegularizedDecoder (measurementImage F M₁ E) G R α φ ∧
          r = singleEmpiricalReconError A.dataset φ p} := by
  rcases hex with ⟨φ₀, hφ₀⟩
  exact le_csInf ⟨_, φ₀, hφ₀, rfl⟩
    fun _ ⟨φ, _, hr⟩ ↦ hr ▸ singleAccuracyLimit_le_singleEmpiricalReconError A.dataset φ p

/-- Infimum form of the lower bound over regularized decoders when at least one regularized
decoder exists (`arxivedited.tex:480-484`). -/
theorem half_averageKernelSize_le_regularized_inf {X Z Y : Type*}
    [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {F : X → Z → Y} {M₁ : Set X} {E : Set Z} {K : ℕ} {N : Fin K → ℕ}
    (A : FeasibleAllocation F M₁ E K N) (G : X → Y) (R : X → ℝ) (α : ℝ)
    (hex : ∃ φ : Y → X, IsRegularizedDecoder (measurementImage F M₁ E) G R α φ)
    {p : ℝ} (hp : 1 ≤ p) (hN : ∀ k : Fin K, 2 ≤ N k) :
    (1 / 2 : ℝ) * averageKernelSize A p ≤
      sInf {r : ℝ | ∃ φ : Y → X,
        IsRegularizedDecoder (measurementImage F M₁ E) G R α φ ∧
          r = singleEmpiricalReconError A.dataset φ p} :=
  (half_averageKernelSize_le_singleAccuracyLimit A hp hN).trans
    (singleAccuracyLimit_le_regularized_inf A G R α hex p)

/-- Lower bound for regularized variational decoders (`eq:regsolvers`,
`arxivedited.tex:480-484`). -/
theorem half_averageKernelSize_le_regularizedDecoder {X Z Y : Type*}
    [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {F : X → Z → Y} {M₁ : Set X} {E : Set Z} {K : ℕ} {N : Fin K → ℕ}
    (A : FeasibleAllocation F M₁ E K N) {G : X → Y} {R : X → ℝ} {α : ℝ}
    {φ : Y → X} (hreg : IsRegularizedDecoder (measurementImage F M₁ E) G R α φ)
    {p : ℝ} (hp : 1 ≤ p) (hN : ∀ k : Fin K, 2 ≤ N k) :
    (1 / 2 : ℝ) * averageKernelSize A p ≤ singleEmpiricalReconError A.dataset φ p :=
  (half_averageKernelSize_le_regularized_inf A G R α ⟨φ, hreg⟩ hp hN).trans
    (csInf_le ⟨0, fun _ ⟨ψ, _, hr⟩ ↦ hr ▸ singleEmpiricalReconError_nonneg A.dataset ψ p⟩
      ⟨φ, hreg, rfl⟩)

/-- Lower bound for regularized variational decoders with noiseless forward operator
`z ↦ F z 0` (`eq:regsolvers`, `arxivedited.tex:229, 480-484`). -/
theorem half_averageKernelSize_le_regularizedForwardDecoder {X Z Y : Type*}
    [PseudoMetricSpace X] [PseudoMetricSpace Y] [Zero Z]
    {F : X → Z → Y} {M₁ : Set X} {E : Set Z} {K : ℕ} {N : Fin K → ℕ}
    (A : FeasibleAllocation F M₁ E K N) {R : X → ℝ} {α : ℝ}
    {φ : Y → X} (hreg : IsRegularizedDecoder (measurementImage F M₁ E) (fun z ↦ F z 0) R α φ)
    {p : ℝ} (hp : 1 ≤ p) (hN : ∀ k : Fin K, 2 ≤ N k) :
    (1 / 2 : ℝ) * averageKernelSize A p ≤ singleEmpiricalReconError A.dataset φ p :=
  half_averageKernelSize_le_regularizedDecoder A hreg hp hN

/-- Remark 3.4 (`arxivedited.tex:487-489`): a finite dataset `D' : Fin M' → X × Y` consistent with
`(F, M₁, E)` whose measurement fibers have size at most `Nmax` allocates into a feasible
allocation `A` over `Set.range (Prod.fst ∘ D')` with
`K = (Finset.univ.image (fun m ↦ (D' m).2)).card` distinct measurements
(`Function.Injective A.y`), `Set.range D' ⊆ Set.range A.dataset`, and `M' ≤ A.totalSamples`. -/
theorem remark_finiteDataset_allocation {X Z Y : Type*} [DecidableEq Y]
    (F : X → Z → Y) (E : Set Z) {M' : ℕ} (D' : Fin M' → X × Y)
    (hD' : ∀ m : Fin M', ∃ e ∈ E, F (D' m).1 e = (D' m).2) (Nmax : ℕ)
    (hNmax : ∀ y : Y, (Finset.univ.filter (fun m : Fin M' ↦ (D' m).2 = y)).card ≤ Nmax) :
    let Y_img := Finset.univ.image (fun m : Fin M' ↦ (D' m).2)
    ∃ A : FeasibleAllocation F (Set.range (Prod.fst ∘ D')) E Y_img.card (fun _ ↦ Nmax),
      Function.Injective A.y ∧ Set.range D' ⊆ Set.range A.dataset ∧ M' ≤ A.totalSamples := by
  classical
  let Y_img := Finset.univ.image (fun m : Fin M' ↦ (D' m).2)
  let K := Y_img.card
  let y_enum : Fin K → Y := fun k ↦ ((Y_img.equivFin).symm k).1
  have hy_inj : Function.Injective y_enum :=
    Subtype.val_injective.comp (Y_img.equivFin).symm.injective
  let fiber : Fin K → Finset (Fin M') :=
    fun k ↦ Finset.univ.filter (fun m : Fin M' ↦ (D' m).2 = y_enum k)
  have hfiber_pos : ∀ k : Fin K, 0 < (fiber k).card := fun k ↦ Finset.card_pos.mpr <| by
    rcases Finset.mem_image.mp ((Y_img.equivFin).symm k).2 with ⟨m, _, hm⟩
    exact ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_univ m, hm⟩⟩
  let pickIdx : ∀ k : Fin K, Fin Nmax → Fin M' := fun k n ↦
    if h : n.val < (fiber k).card then ((fiber k).equivFin.symm ⟨n.val, h⟩).1
    else ((fiber k).equivFin.symm ⟨0, hfiber_pos k⟩).1
  have hpick_y : ∀ k : Fin K, ∀ n : Fin Nmax, (D' (pickIdx k n)).2 = y_enum k := fun k n ↦ by
    have hmem : pickIdx k n ∈ fiber k := by
      by_cases h : n.val < (fiber k).card
      · dsimp only [pickIdx]; rw [dite_eq_left h]; exact Finset.coe_mem _
      · dsimp only [pickIdx]; rw [dite_eq_right h]; exact Finset.coe_mem _
    exact (Finset.mem_filter.mp hmem).2
  choose e_of he_mem he_F using hD'
  let A : FeasibleAllocation F (Set.range (Prod.fst ∘ D')) E K (fun _ ↦ Nmax) :=
    ⟨y_enum, fun k n ↦ (D' (pickIdx k n)).1, fun k n ↦ e_of (pickIdx k n),
      fun k n ↦ ⟨pickIdx k n, rfl⟩, fun k n ↦ he_mem (pickIdx k n),
      fun k n ↦ (he_F (pickIdx k n)).trans (hpick_y k n)⟩
  refine ⟨A, hy_inj, ?_, ?_⟩
  · rintro _ ⟨m, rfl⟩
    let k : Fin K := Y_img.equivFin ⟨(D' m).2, Finset.mem_image_of_mem _ (Finset.mem_univ m)⟩
    have hk_y : y_enum k = (D' m).2 := by simp [y_enum, k]
    let i : Fin (fiber k).card :=
      (fiber k).equivFin ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_univ m, hk_y.symm⟩⟩
    let n : Fin Nmax := ⟨i.val, lt_of_lt_of_le i.isLt (hNmax (y_enum k))⟩
    have hpick_eq : pickIdx k n = m := by
      dsimp only [pickIdx, n]; rw [dite_eq_left i.isLt]; simp [i]
    refine ⟨A.indexEquiv.symm ⟨k, n⟩, ?_⟩
    rw [A.dataset_indexEquiv_symm]; ext <;> simp [A, hpick_eq, hk_y]
  · calc
      M' = ∑ y ∈ Y_img, (Finset.univ.filter (fun m : Fin M' ↦ (D' m).2 = y)).card := by
        simpa [Finset.card_univ, Fintype.card_fin] using
          Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset (Fin M')))
            (t := Y_img) (f := fun m : Fin M' ↦ (D' m).2)
            (fun m _ ↦ Finset.mem_image_of_mem _ (Finset.mem_univ m))
      _ ≤ ∑ _y ∈ Y_img, Nmax := Finset.sum_le_sum fun y _ ↦ hNmax y
      _ = A.totalSamples := by simp [FeasibleAllocation.totalSamples_eq, K]

/-- Under `2 ≤ Nmax` and `[PseudoMetricSpace X]`, the Remark 3.4 allocation satisfies the lower
bound of Theorem `thm:lowerboundapprx` directly. -/
theorem remark_finiteDataset_allocation_bound {X Z Y : Type*}
    [PseudoMetricSpace X] [DecidableEq Y]
    (F : X → Z → Y) (E : Set Z) {M' : ℕ} (D' : Fin M' → X × Y)
    (hD' : ∀ m : Fin M', ∃ e ∈ E, F (D' m).1 e = (D' m).2)
    (Nmax : ℕ) (hN2 : 2 ≤ Nmax)
    (hNmax : ∀ y : Y, (Finset.univ.filter (fun m : Fin M' ↦ (D' m).2 = y)).card ≤ Nmax) :
    let Y_img := Finset.univ.image (fun m : Fin M' ↦ (D' m).2)
    ∃ A : FeasibleAllocation F (Set.range (Prod.fst ∘ D')) E Y_img.card (fun _ ↦ Nmax),
      Function.Injective A.y ∧ Set.range D' ⊆ Set.range A.dataset ∧ M' ≤ A.totalSamples ∧
      ∀ (φ : Y → Set X) {p : ℝ}, 1 ≤ p →
        (∀ k, (φ (A.y k)).Nonempty ∧ Bornology.IsBounded (φ (A.y k))) →
        (1 / 2 : ℝ) * averageKernelSize A p ≤ empiricalReconError A.dataset φ p := by
  rcases remark_finiteDataset_allocation F E D' hD' Nmax hNmax with ⟨A, hInj, hsub, hM⟩
  exact ⟨A, hInj, hsub, hM, fun φ _ hp hφ ↦
    half_averageKernelSize_le_empiricalReconError A φ hp (fun _ ↦ hN2) hφ⟩

/-- Remark 3.4 (`arxivedited.tex:487-489`) for an injective finite dataset `D' : Fin M' → X × Y`:
setting `Nmax := (Finset.univ.image (fun m : Fin M' ↦ (D' m).1)).card` (`|\mathcal{M}_1|`),
every measurement fiber has cardinality at most `Nmax`, so `D'` allocates into a feasible
allocation `A` over `Set.range (Prod.fst ∘ D')` with
`K = (Finset.univ.image (fun m ↦ (D' m).2)).card` distinct measurements,
`Set.range D' ⊆ Set.range A.dataset`, and `M' ≤ A.totalSamples`. -/
theorem remark_finiteDataset_allocation_of_injective {X Z Y : Type*}
    [DecidableEq X] [DecidableEq Y]
    (F : X → Z → Y) (E : Set Z) {M' : ℕ} (D' : Fin M' → X × Y)
    (hD' : ∀ m : Fin M', ∃ e ∈ E, F (D' m).1 e = (D' m).2)
    (hInjD' : Function.Injective D') :
    let Y_img := Finset.univ.image (fun m : Fin M' ↦ (D' m).2)
    let Nmax := (Finset.univ.image (fun m : Fin M' ↦ (D' m).1)).card
    ∃ A : FeasibleAllocation F (Set.range (Prod.fst ∘ D')) E Y_img.card (fun _ ↦ Nmax),
      Function.Injective A.y ∧ Set.range D' ⊆ Set.range A.dataset ∧ M' ≤ A.totalSamples := by
  intro Y_img Nmax
  have hNmax : ∀ y : Y,
      (Finset.univ.filter (fun m : Fin M' ↦ (D' m).2 = y)).card ≤ Nmax := fun y ↦ by
    refine Finset.card_le_card_of_injOn (fun m : Fin M' ↦ (D' m).1)
      (fun m _ ↦ Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ m))) ?_
    intro m₁ hm₁ m₂ hm₂ hfst
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hm₁ hm₂
    exact hInjD' (Prod.ext hfst (hm₁.trans hm₂.symm))
  exact remark_finiteDataset_allocation F E D' hD' Nmax hNmax

end Corollaries

/-! ### 5. Non-vacuity witness on `EuclideanSpace ℝ (Fin 2)` -/

section NonVacuity

private lemma dist_euclidean2 (a b c d : ℝ) :
    dist (WithLp.toLp 2 ![a, b] : EuclideanSpace ℝ (Fin 2))
      (WithLp.toLp 2 ![c, d] : EuclideanSpace ℝ (Fin 2)) =
      √((a - c) ^ 2 + (b - d) ^ 2) := by
  rw [dist_eq_norm, EuclideanSpace.norm_eq, Fin.sum_univ_two]
  simp [Real.norm_eq_abs, sq_abs]

/-- Nondegenerate instantiation on `EuclideanSpace ℝ (Fin 2)` with first-coordinate projection
`F(x, e) = x₀`: constructs an explicit `FeasibleAllocation` with injective measurements,
`N k = 2`, strictly positive `averageKernelSize A 2 = 2`, exact optimal decoder attainment at
`accuracyLimit = 1`, and sharpness of the lower bound `(1 / 2) * averageKernelSize A 2 = 1`. -/
theorem exists_accuracyBounds_nondegenerate_witness :
    let F : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ := fun x _ ↦ x 0
    let M₁ : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 2
    let E : Set ℝ := {0}
    ∃ A : FeasibleAllocation F M₁ E 2 (fun _ ↦ 2),
      Function.Injective A.y ∧
      0 < averageKernelSize A 2 ∧
      averageKernelSize A 2 = 2 ∧
      ∃ θ : ℝ → EuclideanSpace ℝ (Fin 2),
        singleEmpiricalReconError A.dataset θ 2 = singleAccuracyLimit A.dataset 2 ∧
        empiricalReconError A.dataset (fun y ↦ {θ y}) 2 = accuracyLimit A.dataset 2 ∧
        (1 / 2 : ℝ) * averageKernelSize A 2 = accuracyLimit A.dataset 2 ∧
        accuracyLimit A.dataset 2 < averageKernelSize A 2 ∧
        ∃ φ : ℝ → EuclideanSpace ℝ (Fin 2),
          IsRegularizedDecoder (measurementImage F M₁ E)
            (fun x ↦ F x 0) (fun z ↦ (z 1) ^ 2) 1 φ ∧
          (1 / 2 : ℝ) * averageKernelSize A 2 ≤ singleEmpiricalReconError A.dataset φ 2 := by
  let F : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ := fun x _ ↦ x 0
  let M₁ : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 2
  let E : Set ℝ := {0}
  let xfn : Fin 2 → Fin 2 → EuclideanSpace ℝ (Fin 2) :=
    fun k n ↦ WithLp.toLp 2 ![(k.val : ℝ), if n.val = 0 then 1 else -1]
  let yfn : Fin 2 → ℝ := fun k ↦ (k.val : ℝ)
  have hzero : (0 : EuclideanSpace ℝ (Fin 2)) = WithLp.toLp 2 ![0, 0] := by
    ext i; fin_cases i <;> rfl
  have hx_mem : ∀ k n : Fin 2, xfn k n ∈ M₁ := fun k n ↦ by
    change dist (xfn k n) 0 ≤ 2; rw [hzero]
    fin_cases k <;> fin_cases n <;>
      simp only [xfn, dist_euclidean2] <;> rw [Real.sqrt_le_left (by norm_num)] <;> norm_num
  have hF_eq : ∀ k n : Fin 2, F (xfn k n) 0 = yfn k := fun k n ↦ by simp [F, xfn, yfn]
  let A : FeasibleAllocation F M₁ E 2 (fun _ ↦ 2) :=
    ⟨yfn, xfn, fun _ _ ↦ 0, hx_mem, fun _ _ ↦ Set.mem_singleton 0, hF_eq⟩
  have hInj : Function.Injective A.y := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all [A, yfn]
  have hdist : ∀ k : Fin 2, dist (A.x k 0) (A.x k 1) = 2 := fun k ↦ by
    fin_cases k <;> simp [A, xfn, dist_euclidean2] <;> norm_num
  have hker_sq : (averageKernelSize A 2) ^ (2 : ℕ) = 4 := by
    have hpow := averageKernelSize_rpow_eq A (p := 2) (by norm_num)
    rw [Real.rpow_two] at hpow
    have htot : A.totalSamples = 4 := by simp [A, FeasibleAllocation.totalSamples_eq]
    have hfilt : Finset.univ.filter (fun q : Fin 2 × Fin 2 ↦ q.1 < q.2) = {(0, 1)} := by decide
    rw [hpow, htot, Fin.sum_univ_two]; simp only [hfilt, Finset.sum_singleton, hdist]; norm_num
  have hker : averageKernelSize A 2 = 2 := by nlinarith [averageKernelSize_nonneg A 2]
  have hproper : ProperSpace (SeparationQuotient (EuclideanSpace ℝ (Fin 2))) := by
    refine ⟨fun q r ↦ ?_⟩
    rcases SeparationQuotient.surjective_mk q with ⟨x, rfl⟩
    have hisom : Isometry (SeparationQuotient.mk :
        EuclideanSpace ℝ (Fin 2) → SeparationQuotient (EuclideanSpace ℝ (Fin 2))) :=
      fun a b ↦ by simp [edist_dist, SeparationQuotient.dist_mk]
    have himg : Metric.closedBall (SeparationQuotient.mk x) r =
        SeparationQuotient.mk '' Metric.closedBall x r := by
      ext q'; rcases SeparationQuotient.surjective_mk q' with ⟨y, rfl⟩
      simp only [Metric.mem_closedBall, SeparationQuotient.dist_mk, Set.mem_image]
      refine ⟨fun h ↦ ⟨y, h, rfl⟩, fun ⟨z, hz, hzx⟩ ↦ ?_⟩
      have hdist : dist z y = 0 := by rw [← SeparationQuotient.dist_mk, hzx, dist_self]
      simpa [dist_congr_right hdist] using hz
    rw [himg]; exact (isCompact_closedBall x r).image hisom.continuous
  rcases @exists_singleOptimalDecoder_attains _ _ _ _ hproper _ _ _ _ _ _ A hInj (p := 2)
      (by norm_num) (fun _ ↦ le_rfl) with ⟨θ, hθ_sgl, hθ_lim, _⟩
  let θ_half : ℝ → EuclideanSpace ℝ (Fin 2) := fun y ↦ WithLp.toLp 2 ![y, 0]
  have hθ_half_err : singleEmpiricalReconError A.dataset θ_half 2 = 1 := by
    have hpow : (singleEmpiricalReconError A.dataset θ_half 2) ^ (2 : ℕ) = 1 := by
      have hp := singleEmpiricalReconError_reindexing A θ_half (p := 2) (by norm_num)
      rw [Real.rpow_two] at hp
      have htot : A.totalSamples = 4 := by simp [A, FeasibleAllocation.totalSamples_eq]
      have hd : ∀ k n : Fin 2, dist (A.x k n) (θ_half (A.y k)) = 1 := fun k n ↦ by
        fin_cases k <;> fin_cases n <;> simp [A, xfn, yfn, θ_half, dist_euclidean2]
      rw [hp, htot, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]; simp [hd]; norm_num
    nlinarith [singleEmpiricalReconError_nonneg A.dataset θ_half 2]
  have hlim_le_one : accuracyLimit A.dataset 2 ≤ 1 :=
    (accuracyLimit_le_singleAccuracyLimit A.dataset (by norm_num)).trans
      ((singleAccuracyLimit_le_singleEmpiricalReconError A.dataset θ_half 2).trans_eq hθ_half_err)
  have hlim_ge_one :=
    half_averageKernelSize_le_accuracyLimit A (p := 2) (by norm_num) (fun _ ↦ le_rfl)
  have hreg : IsRegularizedDecoder (measurementImage F M₁ E)
      (fun x ↦ F x 0) (fun z ↦ (z 1) ^ 2) 1 θ_half := by
    rw [isRegularizedDecoder_iff_forall]
    refine ⟨one_pos, fun y _ z ↦ ?_⟩
    have h0 : dist y (F (θ_half y) 0) + 1 * ((θ_half y) 1) ^ 2 = 0 := by simp [F, θ_half]
    rw [h0]
    exact add_nonneg dist_nonneg (mul_nonneg zero_le_one (sq_nonneg _))
  exact ⟨A, hInj, by linarith, hker, θ, hθ_sgl, hθ_lim, by linarith, by linarith, θ_half, hreg,
    half_averageKernelSize_le_regularizedDecoder A hreg (by norm_num) (fun _ ↦ le_rfl)⟩

end NonVacuity

end Papers.arxiv_2510_10229
