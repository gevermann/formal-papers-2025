module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andreas Anastasiou, Piotr Fryzlewicz,
   "Non-parametric multiple change-point detection", arXiv:2504.21379,
   https://arxiv.org/abs/2504.21379v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_21379.Defs
public import PaperLib.Probability.Concentration.WeightedEmpiricalSupremum
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Probability.Independence.Basic

/-!
# Empirical Concentration Bounds and Lemmas 1–2 for NPID

Finite-sample concentration inequalities for non-parametric CUSUM contrasts, uniform subinterval
bounds across Carlstein mean-dominant norms, point-level `O_P(1)`
deviation bounds, and all-horizon dyadic empirical peeling bounds along
left and right segments around a change-point for `arXiv:2504.21379`.

## Main declarations

* `Papers.arxiv_2504_21379.cusumWeights`, `cusumWeights_sq_sum`
* `Papers.arxiv_2504_21379.cusumErrorSup`, `blockErrorSup`
* `Papers.arxiv_2504_21379.nonparamCusum_sub_popCusum_eq`,
  `abs_nonparamCusum_sub_popCusum_le_cusumErrorSup`,
  `L_aggVec_sub_popAggVec_le_cusumErrorSup`,
  `abs_L_aggVec_sub_L_popAggVec_le_cusumErrorSup`,
  `blockSum_sub_cdf_le_sqrt_mul_blockErrorSup`
* `Papers.arxiv_2504_21379.eventAT`, `eventATStar`, `GoodEmpiricalEvent`
* `Papers.arxiv_2504_21379.lemma_distance_P_B_star`, `lemma_distance_P_B`
* `Papers.arxiv_2504_21379.measureReal_cusumAtPoint_sub_pop_ge_le`, `lemma_orderB_P`
* `Papers.arxiv_2504_21379.leftPeelBad`, `rightPeelBad`,
  `measureReal_leftPeelBad_le`, `measureReal_rightPeelBad_le`

## Source correspondence

* `main_arxiv.tex` (`arXiv:2504.21379v1`):
  * Supplement §S3, Lemma 1 (`main_arxiv.tex:1423–1432`, Eq. (S12)):
    `eventAT`, `eventATStar`, `lemma_distance_P_B_star`, `lemma_distance_P_B`.
  * Supplement §S3, Lemma 2 (`main_arxiv.tex:1569–1576`, Eq. (S33)):
    `measureReal_cusumAtPoint_sub_pop_ge_le`, `lemma_orderB_P`.
  * Supplement §S3 (`main_arxiv.tex:1880`, Eq. (S53)):
    `leftPeelBad`, `rightPeelBad`, `measureReal_leftPeelBad_le`, `measureReal_rightPeelBad_le`.

## Formalization Notes

None in this module; see `README.md#formalization-notes`.
-/

public section

noncomputable section

namespace Papers.arxiv_2504_21379

open Finset MeasureTheory PaperLib.ProbabilityTheory ProbabilityTheory Real Set
open scoped BigOperators

/-! ### 1. CUSUM and Block Empirical Error Bounds -/

section CusumAndBlockSup

private lemma nonparamCusum_eq (X : ℕ → ℝ) (s b e : ℕ) (u : ℝ) :
    nonparamCusum X s b e u =
      √(((e - b : ℕ) : ℝ) / (((b - s + 1 : ℕ) : ℝ) * ((e - s + 1 : ℕ) : ℝ))) *
          (∑ t ∈ Finset.Icc s b, if X t ≤ u then (1 : ℝ) else 0) -
        √(((b - s + 1 : ℕ) : ℝ) / (((e - b : ℕ) : ℝ) * ((e - s + 1 : ℕ) : ℝ))) *
          (∑ t ∈ Finset.Icc (b + 1) e, if X t ≤ u then (1 : ℝ) else 0) :=
  rfl

private lemma popCusum_eq (F : ℕ → Measure ℝ) (s b e : ℕ) (u : ℝ) :
    popCusum F s b e u =
      √(((e - b : ℕ) : ℝ) / (((b - s + 1 : ℕ) : ℝ) * ((e - s + 1 : ℕ) : ℝ))) *
          (∑ t ∈ Finset.Icc s b, cdf (F t) u) -
        √(((b - s + 1 : ℕ) : ℝ) / (((e - b : ℕ) : ℝ) * ((e - s + 1 : ℕ) : ℝ))) *
          (∑ t ∈ Finset.Icc (b + 1) e, cdf (F t) u) :=
  rfl

private lemma aggVec_apply' (X : ℕ → ℝ) (T s b e : ℕ) (i : Fin T) :
    aggVec X T s b e i = nonparamCusum X s b e (X (i.val + 1)) :=
  rfl

private lemma popAggVec_apply' (X : ℕ → ℝ) (F : ℕ → Measure ℝ) (T s b e : ℕ) (i : Fin T) :
    popAggVec X F T s b e i = popCusum F s b e (X (i.val + 1)) :=
  rfl

private lemma bddAbove_range_abs_weightedSum {κ Ω : Type*} [Fintype κ] [MeasurableSpace Ω]
    (P : Measure Ω) (X : κ → Ω → ℝ) (w : κ → ℝ) (ω : Ω) :
    BddAbove (Set.range fun u : ℝ ↦
      |∑ i : κ, w i * ((if X i ω ≤ u then (1 : ℝ) else 0) - cdf (P.map (X i)) u)|) := by
  refine ⟨∑ i : κ, |w i|, ?_⟩
  rintro _ ⟨u, rfl⟩
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  rw [abs_mul]
  have h1 : |(if X i ω ≤ u then (1 : ℝ) else 0) - cdf (P.map (X i)) u| ≤ 1 := by
    have h0 : 0 ≤ cdf (P.map (X i)) u := cdf_nonneg _ u
    have hle : cdf (P.map (X i)) u ≤ 1 := cdf_le_one _ u
    split_ifs <;> rw [abs_le] <;> constructor <;> linarith
  exact mul_le_of_le_one_right (abs_nonneg _) h1

private lemma abs_weightedSum_le_weightedEmpiricalSup {κ Ω : Type*} [Fintype κ]
    [MeasurableSpace Ω] (P : Measure Ω) (X : κ → Ω → ℝ) (w : κ → ℝ) (ω : Ω) (u : ℝ) :
    |∑ i : κ, w i * ((if X i ω ≤ u then (1 : ℝ) else 0) - cdf (P.map (X i)) u)| ≤
      weightedEmpiricalSup P X w ω := by
  rw [weightedEmpiricalSup_def]
  exact le_ciSup (bddAbove_range_abs_weightedSum P X w ω) u

/-- Normalized CUSUM contrast weights on `Fin (e - s + 1)` corresponding to indices
`s, s + 1, ..., e` split at `b`. -/
def cusumWeights (s b e : ℕ) : Fin (e - s + 1) → ℝ :=
  fun k ↦
    if k.val < b - s + 1 then
      √(((e - b : ℕ) : ℝ) / (((b - s + 1 : ℕ) : ℝ) * ((e - s + 1 : ℕ) : ℝ)))
    else
      -√(((b - s + 1 : ℕ) : ℝ) / (((e - b : ℕ) : ℝ) * ((e - s + 1 : ℕ) : ℝ)))

/-- When `s ≤ b < e`, the squared `cusumWeights` sum to `1`. -/
theorem cusumWeights_sq_sum {s b e : ℕ} (hsb : s ≤ b) (hbe : b < e) :
    ∑ k : Fin (e - s + 1), (cusumWeights s b e k) ^ 2 = 1 := by
  let wL : ℝ := √(((e - b : ℕ) : ℝ) / (((b - s + 1 : ℕ) : ℝ) * ((e - s + 1 : ℕ) : ℝ)))
  let wR : ℝ := √(((b - s + 1 : ℕ) : ℝ) / (((e - b : ℕ) : ℝ) * ((e - s + 1 : ℕ) : ℝ)))
  have hdef : ∀ k : Fin (e - s + 1),
      (cusumWeights s b e k) ^ 2 = (if k.val < b - s + 1 then wL else -wR) ^ 2 := fun _ ↦ rfl
  simp_rw [hdef]
  rw [Fin.sum_univ_eq_sum_range (fun k ↦ (if k < b - s + 1 then wL else -wR) ^ 2),
    show e - s + 1 = (b - s + 1) + (e - b) by omega, Finset.sum_range_add]
  have h1 : ∑ k ∈ Finset.range (b - s + 1), (if k < b - s + 1 then wL else -wR) ^ 2 =
      ((b - s + 1 : ℕ) : ℝ) * wL ^ 2 := by
    have heq : ∑ k ∈ Finset.range (b - s + 1), (if k < b - s + 1 then wL else -wR) ^ 2 =
        ∑ _ ∈ Finset.range (b - s + 1), wL ^ 2 :=
      Finset.sum_congr rfl fun k hk ↦ by simp only [Finset.mem_range.mp hk, ↓reduceIte]
    rw [heq, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have h2 : ∑ k ∈ Finset.range (e - b),
      (if b - s + 1 + k < b - s + 1 then wL else -wR) ^ 2 =
      ((e - b : ℕ) : ℝ) * wR ^ 2 := by
    have heq : ∑ k ∈ Finset.range (e - b),
        (if b - s + 1 + k < b - s + 1 then wL else -wR) ^ 2 =
        ∑ _ ∈ Finset.range (e - b), wR ^ 2 :=
      Finset.sum_congr rfl fun k _ ↦ by
        have hnot : ¬ (b - s + 1 + k < b - s + 1) := by omega
        simp only [hnot, ↓reduceIte, neg_sq]
    rw [heq, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  rw [h1, h2]
  exact cusum_weights_sq_sum hsb hbe

/-- Weighted empirical supremum controlling the deviation between sample and population CUSUM
contrasts on `[s, e]` at split `b`. -/
def cusumErrorSup {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : ℕ → Ω → ℝ)
    (s b e : ℕ) (ω : Ω) : ℝ :=
  weightedEmpiricalSup P (fun k : Fin (e - s + 1) ↦ X (s + k.val)) (cusumWeights s b e) ω

/-- Weighted empirical supremum controlling the normalized block empirical CDF fluctuation on
`[s, e]`. -/
def blockErrorSup {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : ℕ → Ω → ℝ)
    (s e : ℕ) (ω : Ω) : ℝ :=
  weightedEmpiricalSup P (fun k : Fin (e - s + 1) ↦ X (s + k.val))
    (fun _ ↦ (√((e - s + 1 : ℕ) : ℝ))⁻¹) ω

/-- Nonnegativity of `cusumErrorSup`. -/
theorem cusumErrorSup_nonneg {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : ℕ → Ω → ℝ)
    (s b e : ℕ) (ω : Ω) : 0 ≤ cusumErrorSup P X s b e ω :=
  weightedEmpiricalSup_nonneg _ _ _ _

/-- Nonnegativity of `blockErrorSup`. -/
theorem blockErrorSup_nonneg {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : ℕ → Ω → ℝ)
    (s e : ℕ) (ω : Ω) : 0 ≤ blockErrorSup P X s e ω :=
  weightedEmpiricalSup_nonneg _ _ _ _

/-- Exact weighted centered sum identity for `nonparamCusum - popCusum` when `s ≤ b < e`. -/
theorem nonparamCusum_sub_popCusum_eq {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : ℕ → Ω → ℝ) {s b e : ℕ} (hsb : s ≤ b) (hbe : b < e) (ω : Ω) (u : ℝ) :
    nonparamCusum (fun t ↦ X t ω) s b e u - popCusum (fun t ↦ P.map (X t)) s b e u =
      ∑ k : Fin (e - s + 1), cusumWeights s b e k *
        ((if X (s + k.val) ω ≤ u then (1 : ℝ) else 0) - cdf (P.map (X (s + k.val))) u) := by
  let wL : ℝ := √(((e - b : ℕ) : ℝ) / (((b - s + 1 : ℕ) : ℝ) * ((e - s + 1 : ℕ) : ℝ)))
  let wR : ℝ := √(((b - s + 1 : ℕ) : ℝ) / (((e - b : ℕ) : ℝ) * ((e - s + 1 : ℕ) : ℝ)))
  let g : ℕ → ℝ := fun t ↦ (if X t ω ≤ u then (1 : ℝ) else 0) - cdf (P.map (X t)) u
  have hdef : ∀ k : Fin (e - s + 1),
      cusumWeights s b e k * g (s + k.val) =
        (if k.val < b - s + 1 then wL else -wR) * g (s + k.val) := fun _ ↦ rfl
  have hsplit : ∑ k : Fin (e - s + 1), cusumWeights s b e k * g (s + k.val) =
      wL * (∑ t ∈ Finset.Icc s b, g t) - wR * (∑ t ∈ Finset.Icc (b + 1) e, g t) := by
    simp_rw [hdef]
    rw [Fin.sum_univ_eq_sum_range (fun k ↦ (if k < b - s + 1 then wL else -wR) * g (s + k)),
      show e - s + 1 = (b - s + 1) + (e - b) by omega, Finset.sum_range_add]
    have hL : ∑ k ∈ Finset.range (b - s + 1), (if k < b - s + 1 then wL else -wR) * g (s + k) =
        wL * (∑ t ∈ Finset.Icc s b, g t) := by
      have heq : ∑ k ∈ Finset.range (b - s + 1),
          (if k < b - s + 1 then wL else -wR) * g (s + k) =
          ∑ k ∈ Finset.range (b - s + 1), wL * g (s + k) :=
        Finset.sum_congr rfl fun k hk ↦ by simp only [Finset.mem_range.mp hk, ↓reduceIte]
      rw [heq, ← Finset.mul_sum, show Finset.Icc s b = Finset.Ico s (b + 1) by rfl,
        Finset.sum_Ico_eq_sum_range, show b + 1 - s = b - s + 1 by omega]
    have hR : ∑ k ∈ Finset.range (e - b),
        (if b - s + 1 + k < b - s + 1 then wL else -wR) * g (s + (b - s + 1 + k)) =
        -(wR * (∑ t ∈ Finset.Icc (b + 1) e, g t)) := by
      have heq : ∑ k ∈ Finset.range (e - b),
          (if b - s + 1 + k < b - s + 1 then wL else -wR) * g (s + (b - s + 1 + k)) =
          ∑ k ∈ Finset.range (e - b), (-wR) * g (b + 1 + k) :=
        Finset.sum_congr rfl fun k _ ↦ by
          have hnot : ¬ (b - s + 1 + k < b - s + 1) := by omega
          simp only [hnot, ↓reduceIte, show s + (b - s + 1 + k) = b + 1 + k by omega]
      rw [heq, ← Finset.mul_sum, neg_mul, show Finset.Icc (b + 1) e = Finset.Ico (b + 1) (e + 1)
        by rfl, Finset.sum_Ico_eq_sum_range, show e + 1 - (b + 1) = e - b by omega]
    rw [hL, hR, sub_eq_add_neg]
  rw [hsplit, nonparamCusum_eq, popCusum_eq]
  dsimp only [wL, wR, g]
  simp only [Finset.sum_sub_distrib, mul_sub]
  ring

/-- Explicit pre-`b` minus post-`b` sum form of `nonparamCusum - popCusum`. -/
theorem nonparamCusum_sub_popCusum_eq_sub {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : ℕ → Ω → ℝ) {s b e : ℕ} (ω : Ω) (u : ℝ) :
    nonparamCusum (fun t ↦ X t ω) s b e u - popCusum (fun t ↦ P.map (X t)) s b e u =
      √(((e - b : ℕ) : ℝ) / (((b - s + 1 : ℕ) : ℝ) * ((e - s + 1 : ℕ) : ℝ))) *
          (∑ t ∈ Finset.Icc s b,
            ((if X t ω ≤ u then (1 : ℝ) else 0) - cdf (P.map (X t)) u)) -
        √(((b - s + 1 : ℕ) : ℝ) / (((e - b : ℕ) : ℝ) * ((e - s + 1 : ℕ) : ℝ))) *
          (∑ t ∈ Finset.Icc (b + 1) e,
            ((if X t ω ≤ u then (1 : ℝ) else 0) - cdf (P.map (X t)) u)) := by
  rw [nonparamCusum_eq, popCusum_eq]
  simp only [Finset.sum_sub_distrib, mul_sub]
  ring

/-- Uniform pointwise bound on `|nonparamCusum - popCusum|` by `cusumErrorSup`. -/
theorem abs_nonparamCusum_sub_popCusum_le_cusumErrorSup {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : ℕ → Ω → ℝ) {s b e : ℕ} (hsb : s ≤ b) (hbe : b < e) (ω : Ω) (u : ℝ) :
    |nonparamCusum (fun t ↦ X t ω) s b e u - popCusum (fun t ↦ P.map (X t)) s b e u| ≤
      cusumErrorSup P X s b e ω := by
  rw [nonparamCusum_sub_popCusum_eq P X hsb hbe ω u, cusumErrorSup]
  exact abs_weightedSum_le_weightedEmpiricalSup P (fun k : Fin (e - s + 1) ↦ X (s + k.val))
    (cusumWeights s b e) ω u

/-- Norm bound `L (aggVec - popAggVec) ≤ cusumErrorSup` for any Carlstein mean-dominant norm. -/
theorem L_aggVec_sub_popAggVec_le_cusumErrorSup {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : ℕ → Ω → ℝ) {T s b e : ℕ} (hsb : s ≤ b) (hbe : b < e)
    (L : MeanDominantNorm (Fin T)) (ω : Ω) :
    L (aggVec (fun t ↦ X t ω) T s b e -
        popAggVec (fun t ↦ X t ω) (fun t ↦ P.map (X t)) T s b e) ≤
      cusumErrorSup P X s b e ω := by
  refine L.le_of_forall_abs_le (cusumErrorSup_nonneg P X s b e ω) fun i ↦ ?_
  rw [Pi.sub_apply, aggVec_apply', popAggVec_apply']
  exact abs_nonparamCusum_sub_popCusum_le_cusumErrorSup P X hsb hbe ω (X (i.val + 1) ω)

/-- Norm bound on coordinatewise magnitude differences
`L (fun i ↦ |aggVec ... i| - |popAggVec ... i|) ≤ cusumErrorSup`. -/
theorem L_abs_sub_abs_aggVec_le_cusumErrorSup {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : ℕ → Ω → ℝ) {T s b e : ℕ} (hsb : s ≤ b) (hbe : b < e)
    (L : MeanDominantNorm (Fin T)) (ω : Ω) :
    L (fun i ↦ |aggVec (fun t ↦ X t ω) T s b e i| -
        |popAggVec (fun t ↦ X t ω) (fun t ↦ P.map (X t)) T s b e i|) ≤
      cusumErrorSup P X s b e ω := by
  refine L.le_of_forall_abs_le (cusumErrorSup_nonneg P X s b e ω) fun i ↦ ?_
  exact (abs_abs_sub_abs_le_abs_sub _ _).trans
    (abs_nonparamCusum_sub_popCusum_le_cusumErrorSup P X hsb hbe ω (X (i.val + 1) ω))

/-- Difference of norms bound `|L (aggVec ...) - L (popAggVec ...)| ≤ cusumErrorSup`. -/
theorem abs_L_aggVec_sub_L_popAggVec_le_cusumErrorSup {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : ℕ → Ω → ℝ) {T s b e : ℕ} (hsb : s ≤ b) (hbe : b < e)
    (L : MeanDominantNorm (Fin T)) (ω : Ω) :
    |L (aggVec (fun t ↦ X t ω) T s b e) -
        L (popAggVec (fun t ↦ X t ω) (fun t ↦ P.map (X t)) T s b e)| ≤
      cusumErrorSup P X s b e ω :=
  (L.abs_sub_le _ _).trans (L_aggVec_sub_popAggVec_le_cusumErrorSup P X hsb hbe L ω)

/-- Uniform block empirical sum bound via `blockErrorSup` for `s ≤ e`. -/
theorem blockSum_sub_cdf_le_sqrt_mul_blockErrorSup {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : ℕ → Ω → ℝ) {s e : ℕ} (hse : s ≤ e) (ω : Ω) (u : ℝ) :
    |∑ t ∈ Finset.Icc s e, ((if X t ω ≤ u then (1 : ℝ) else 0) - cdf (P.map (X t)) u)| ≤
      √((e - s + 1 : ℕ) : ℝ) * blockErrorSup P X s e ω := by
  have hn_pos : (0 : ℝ) < ((e - s + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsqrt_pos : 0 < √((e - s + 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hsum :
      (√((e - s + 1 : ℕ) : ℝ))⁻¹ *
        (∑ t ∈ Finset.Icc s e,
          ((if X t ω ≤ u then (1 : ℝ) else 0) - cdf (P.map (X t)) u)) =
        ∑ k : Fin (e - s + 1), (√((e - s + 1 : ℕ) : ℝ))⁻¹ *
          ((if X (s + k.val) ω ≤ u then (1 : ℝ) else 0) - cdf (P.map (X (s + k.val))) u) := by
    rw [Fin.sum_univ_eq_sum_range (fun k ↦ (√((e - s + 1 : ℕ) : ℝ))⁻¹ *
      ((if X (s + k) ω ≤ u then (1 : ℝ) else 0) - cdf (P.map (X (s + k))) u)),
      ← Finset.mul_sum, show Finset.Icc s e = Finset.Ico s (e + 1) by rfl,
      Finset.sum_Ico_eq_sum_range, show e + 1 - s = e - s + 1 by omega]
  have hbound :
      (√((e - s + 1 : ℕ) : ℝ))⁻¹ *
        |∑ t ∈ Finset.Icc s e, ((if X t ω ≤ u then (1 : ℝ) else 0) - cdf (P.map (X t)) u)| ≤
        blockErrorSup P X s e ω := by
    rw [← abs_of_pos (inv_pos.mpr hsqrt_pos), ← abs_mul, hsum, blockErrorSup]
    exact abs_weightedSum_le_weightedEmpiricalSup P
      (fun k : Fin (e - s + 1) ↦ X (s + k.val)) (fun _ ↦ (√((e - s + 1 : ℕ) : ℝ))⁻¹) ω u
  have hmul := mul_le_mul_of_nonneg_left hbound hsqrt_pos.le
  rwa [← mul_assoc, mul_inv_cancel₀ hsqrt_pos.ne', one_mul] at hmul

/-- Borel measurability of `cusumErrorSup P X s b e` when coordinates in `[s, e]` are
measurable. -/
theorem measurable_cusumErrorSup {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {X : ℕ → Ω → ℝ} {s b e : ℕ} (hse : s ≤ e)
    (hX : ∀ t ∈ Finset.Icc s e, Measurable (X t)) :
    Measurable (cusumErrorSup P X s b e) :=
  measurable_weightedEmpiricalSup
    (fun k : Fin (e - s + 1) ↦ hX (s + k.val) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩))
    (cusumWeights s b e)

/-- Borel measurability of `blockErrorSup P X s e` when coordinates in `[s, e]` are measurable. -/
theorem measurable_blockErrorSup {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {X : ℕ → Ω → ℝ} {s e : ℕ} (hse : s ≤ e)
    (hX : ∀ t ∈ Finset.Icc s e, Measurable (X t)) :
    Measurable (blockErrorSup P X s e) :=
  measurable_weightedEmpiricalSup
    (fun k : Fin (e - s + 1) ↦ hX (s + k.val) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩))
    (fun _ ↦ (√((e - s + 1 : ℕ) : ℝ))⁻¹)

private lemma iIndepFun_slice {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → ℝ} {T s e : ℕ} (hind : iIndepFun (fun i : Fin T ↦ X (i.val + 1)) P)
    (hs : 1 ≤ s) (hse : s ≤ e) (he : e ≤ T) :
    iIndepFun (fun k : Fin (e - s + 1) ↦ X (s + k.val)) P := by
  let f : Fin (e - s + 1) → Fin T := fun k ↦ ⟨s + k.val - 1, by omega⟩
  have hf_inj : Function.Injective f := by
    intro a b hab
    have hval := congrArg Fin.val hab
    dsimp only [f] at hval
    exact Fin.ext (by omega)
  have heq : (fun k : Fin (e - s + 1) ↦ X (s + k.val)) =
      fun k ↦ (fun i : Fin T ↦ X (i.val + 1)) (f k) := by
    ext k
    dsimp only [f]
    congr 1
    omega
  rw [heq]
  exact hind.precomp hf_inj

/-- Exponential tail bound for `cusumErrorSup` under `IsPiecewiseLaw`. -/
theorem measureReal_cusumErrorSup_ge_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} {T N s b e : ℕ} {r : ℕ → ℕ}
    {segDist : ℕ → Measure ℝ} (hLaw : IsPiecewiseLaw P X T N r segDist)
    (hs : 1 ≤ s) (hsb : s ≤ b) (hbe : b < e) (he : e ≤ T) {ε : ℝ} (hε : 4 ≤ ε) :
    P.real {ω | ε ≤ cusumErrorSup P X s b e ω} ≤ Real.exp (-2 * (ε - 4) ^ 2) := by
  have hX : ∀ k : Fin (e - s + 1), Measurable (X (s + k.val)) := fun k ↦
    hLaw.2.2.2.1 (s + k.val) (by omega) (by omega)
  have hind := iIndepFun_slice hLaw.2.2.2.2.1 hs (hsb.trans hbe.le) he
  have htail := measureReal_weightedEmpiricalSup_ge_le hX hind (cusumWeights s b e)
    (ε := ε - 4) (by linarith)
  rw [cusumWeights_sq_sum hsb hbe, Real.sqrt_one, mul_one, add_sub_cancel, div_one] at htail
  exact htail

/-- Exponential tail bound for `blockErrorSup` under `IsPiecewiseLaw`. -/
theorem measureReal_blockErrorSup_ge_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} {T N s e : ℕ} {r : ℕ → ℕ}
    {segDist : ℕ → Measure ℝ} (hLaw : IsPiecewiseLaw P X T N r segDist)
    (hs : 1 ≤ s) (hse : s ≤ e) (he : e ≤ T) {ε : ℝ} (hε : 4 ≤ ε) :
    P.real {ω | ε ≤ blockErrorSup P X s e ω} ≤ Real.exp (-2 * (ε - 4) ^ 2) := by
  have hX : ∀ k : Fin (e - s + 1), Measurable (X (s + k.val)) := fun k ↦
    hLaw.2.2.2.1 (s + k.val) (by omega) (by omega)
  have hind := iIndepFun_slice hLaw.2.2.2.2.1 hs hse he
  let w : Fin (e - s + 1) → ℝ := fun _ ↦ (√((e - s + 1 : ℕ) : ℝ))⁻¹
  have hn_pos : (0 : ℝ) < ((e - s + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hw_sq : ∑ k : Fin (e - s + 1), w k ^ 2 = 1 := by
    simp only [w, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, inv_pow,
      Real.sq_sqrt hn_pos.le]
    exact mul_inv_cancel₀ hn_pos.ne'
  have htail := measureReal_weightedEmpiricalSup_ge_le hX hind w (ε := ε - 4) (by linarith)
  rw [hw_sq, Real.sqrt_one, mul_one, add_sub_cancel, div_one] at htail
  exact htail

end CusumAndBlockSup

/-! ### 2. Lemma 1 and Uniform Subinterval Event -/

section LemmaDistancePB

/-- Uniform CUSUM norm closeness event `A_T` on `[s, e)`
(Supplement §S3 Eq. (S12), `main_arxiv.tex:1426`). -/
@[expose] def eventAT {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : ℕ → Ω → ℝ)
    (T s e : ℕ) (L : MeanDominantNorm (Fin T)) : Set Ω :=
  {ω | ∀ b, s ≤ b → b < e →
    |L (aggVec (fun t ↦ X t ω) T s b e) -
        L (popAggVec (fun t ↦ X t ω) (fun t ↦ P.map (X t)) T s b e)| ≤
      4 * √(Real.log T)}

/-- Strengthened coordinatewise magnitude difference event `A_T^*` on `[s, e)`
(Supplement §S3 Eq. (S12), `main_arxiv.tex:1426`). -/
@[expose] def eventATStar {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : ℕ → Ω → ℝ)
    (T s e : ℕ) (L : MeanDominantNorm (Fin T)) : Set Ω :=
  {ω | ∀ b, s ≤ b → b < e →
    L (fun i ↦ |aggVec (fun t ↦ X t ω) T s b e i| -
        |popAggVec (fun t ↦ X t ω) (fun t ↦ P.map (X t)) T s b e i|) ≤
      4 * √(Real.log T)}

/-- Inclusion `A_T^* ⊆ A_T` via the reverse triangle inequality and `L.map_abs`. -/
theorem eventA_T_star_subset_eventA_T {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : ℕ → Ω → ℝ) (T s e : ℕ) (L : MeanDominantNorm (Fin T)) :
    eventATStar P X T s e L ⊆ eventAT P X T s e L := by
  intro ω hω b hsb hbe
  have hle : |L (aggVec (fun t ↦ X t ω) T s b e) -
      L (popAggVec (fun t ↦ X t ω) (fun t ↦ P.map (X t)) T s b e)| ≤
      L (fun i ↦ |aggVec (fun t ↦ X t ω) T s b e i| -
        |popAggVec (fun t ↦ X t ω) (fun t ↦ P.map (X t)) T s b e i|) := by
    rw [← L.map_abs (aggVec (fun t ↦ X t ω) T s b e),
      ← L.map_abs (popAggVec (fun t ↦ X t ω) (fun t ↦ P.map (X t)) T s b e)]
    exact L.abs_sub_le _ _
  exact hle.trans (hω b hsb hbe)

/-- Uniform high-probability empirical control across all CUSUM intervals `[s, b, e]` and all
blocks `[s, e]` within `1..T`. -/
@[expose] def GoodEmpiricalEvent {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : ℕ → Ω → ℝ)
    (T : ℕ) (ω : Ω) : Prop :=
  (∀ s b e, 1 ≤ s → s ≤ b → b < e → e ≤ T →
    cusumErrorSup P X s b e ω ≤ 4 * √(Real.log T)) ∧
  (∀ s e, 1 ≤ s → s ≤ e → e ≤ T →
    blockErrorSup P X s e ω ≤ 4 * √(Real.log T))

/-- Unfolding equivalence for `GoodEmpiricalEvent`. -/
theorem goodEmpiricalEvent_iff {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : ℕ → Ω → ℝ) (T : ℕ) (ω : Ω) :
    GoodEmpiricalEvent P X T ω ↔
      (∀ s b e, 1 ≤ s → s ≤ b → b < e → e ≤ T →
        cusumErrorSup P X s b e ω ≤ 4 * √(Real.log T)) ∧
      (∀ s e, 1 ≤ s → s ≤ e → e ≤ T →
        blockErrorSup P X s e ω ≤ 4 * √(Real.log T)) :=
  Iff.rfl

/-- Extract the CUSUM supremum bound from `GoodEmpiricalEvent`. -/
theorem goodEmpiricalEvent_cusumErrorSup {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → ℝ} {T s b e : ℕ} {ω : Ω} (hgood : GoodEmpiricalEvent P X T ω)
    (hs : 1 ≤ s) (hsb : s ≤ b) (hbe : b < e) (he : e ≤ T) :
    cusumErrorSup P X s b e ω ≤ 4 * √(Real.log T) :=
  hgood.1 s b e hs hsb hbe he

/-- Extract the block supremum bound from `GoodEmpiricalEvent`. -/
theorem goodEmpiricalEvent_blockErrorSup {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → ℝ} {T s e : ℕ} {ω : Ω} (hgood : GoodEmpiricalEvent P X T ω)
    (hs : 1 ≤ s) (hse : s ≤ e) (he : e ≤ T) :
    blockErrorSup P X s e ω ≤ 4 * √(Real.log T) :=
  hgood.2 s e hs hse he

/-- Every `ω` satisfying `GoodEmpiricalEvent P X T ω` lies in `eventATStar P X T s e L` when
`1 ≤ s` and `e ≤ T`. -/
theorem goodEmpiricalEvent_subset_eventA_T_star {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : ℕ → Ω → ℝ) {T s e : ℕ} (hs : 1 ≤ s) (he : e ≤ T)
    (L : MeanDominantNorm (Fin T)) :
    {ω | GoodEmpiricalEvent P X T ω} ⊆ eventATStar P X T s e L := by
  intro ω hgood b hsb hbe
  exact (L_abs_sub_abs_aggVec_le_cusumErrorSup P X hsb hbe L ω).trans
    (hgood.1 s b e hs hsb hbe he)

/-- Analytic threshold bound `4 log T ≤ 32 (√(log T) - 1)^2` for all `T ≥ 13`. -/
theorem four_mul_log_le_thirtyTwo_sq {T : ℕ} (hT : 13 ≤ T) :
    4 * Real.log T ≤ 32 * (√(Real.log T) - 1) ^ 2 := by
  have hexp1 : Real.exp 1 ≤ 49 / 18 := by
    have hb := Real.exp_bound' (x := (1 : ℝ)) zero_le_one le_rfl (n := 3) (by decide)
    have hsum : (∑ m ∈ Finset.range 3, (1 : ℝ) ^ m / m.factorial) +
        (1 : ℝ) ^ 3 * ((3 : ℕ) + 1) / (Nat.factorial 3 * 3) = 49 / 18 := by
      simp [Finset.sum_range_succ, Nat.factorial]
      norm_num
    linarith
  have hexp5 : Real.exp 5 < (T : ℝ) ^ 2 := by
    have h5 : Real.exp 5 = Real.exp 1 ^ 5 := by
      rw [← Real.exp_nat_mul]
      norm_num
    have hpow : Real.exp 1 ^ 5 ≤ (49 / 18 : ℝ) ^ 5 :=
      pow_le_pow_left₀ (Real.exp_pos 1).le hexp1 5
    have hnum : (49 / 18 : ℝ) ^ 5 < 169 := by norm_num
    have hT2 : (169 : ℝ) ≤ (T : ℝ) ^ 2 := by
      have h13 : (13 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
      nlinarith
    linarith [h5, hpow, hnum, hT2]
  have hhalf : Real.exp (5 / 2) < (T : ℝ) := by
    have hsq : Real.exp (5 / 2) ^ 2 < (T : ℝ) ^ 2 := by
      rw [← Real.exp_nat_mul, show ((2 : ℕ) : ℝ) * (5 / 2) = 5 by norm_num]
      exact hexp5
    have hT0 : 0 ≤ (T : ℝ) := Nat.cast_nonneg T
    nlinarith [Real.exp_pos (5 / 2)]
  have hlog_gt : (5 / 2 : ℝ) < Real.log T :=
    (Real.lt_log_iff_exp_lt (by exact_mod_cast (by omega : 0 < T))).mpr hhalf
  set y : ℝ := √(Real.log T)
  have hy_nn : 0 ≤ y := Real.sqrt_nonneg _
  have hy_sq : y ^ 2 = Real.log T := Real.sq_sqrt (by linarith)
  have hy_ge : (11 / 7 : ℝ) ≤ y := by
    have h121 : (11 / 7 : ℝ) ^ 2 < y ^ 2 := by linarith
    nlinarith
  have hquad : 0 ≤ 7 * y ^ 2 - 16 * y + 8 := by
    have hprod : 0 ≤ (y - 11 / 7) * (y - 5 / 7) := by nlinarith
    linarith
  rw [← hy_sq]
  linarith

private lemma measurableSet_goodEmpiricalEvent {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) {X : ℕ → Ω → ℝ} {T : ℕ} (hX : ∀ t, 1 ≤ t → t ≤ T → Measurable (X t)) :
    MeasurableSet {ω | GoodEmpiricalEvent P X T ω} := by
  let triples := (Finset.Icc 1 T ×ˢ Finset.Icc 1 T ×ˢ Finset.Icc 1 T).filter
    fun p ↦ p.1 ≤ p.2.1 ∧ p.2.1 < p.2.2
  let pairs := (Finset.Icc 1 T ×ˢ Finset.Icc 1 T).filter fun p ↦ p.1 ≤ p.2
  have hset : {ω | GoodEmpiricalEvent P X T ω} =
      (⋂ p ∈ triples, {ω | cusumErrorSup P X p.1 p.2.1 p.2.2 ω ≤ 4 * √(Real.log T)}) ∩
        (⋂ p ∈ pairs, {ω | blockErrorSup P X p.1 p.2 ω ≤ 4 * √(Real.log T)}) := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, triples, pairs,
      Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, GoodEmpiricalEvent]
    constructor
    · rintro ⟨hc, hb⟩
      refine ⟨?_, ?_⟩
      · rintro ⟨s, b, e⟩ ⟨⟨⟨hs1, _⟩, ⟨_, _⟩, ⟨_, heT⟩⟩, hsb, hbe⟩
        exact hc s b e hs1 hsb hbe heT
      · rintro ⟨s, e⟩ ⟨⟨⟨hs1, _⟩, ⟨_, heT⟩⟩, hse⟩
        exact hb s e hs1 hse heT
    · rintro ⟨hc, hb⟩
      refine ⟨?_, ?_⟩
      · intro s b e hs1 hsb hbe heT
        refine hc (s, b, e) ?_
        dsimp only
        exact ⟨⟨⟨hs1, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, heT⟩⟩, hsb, hbe⟩
      · intro s e hs1 hse heT
        refine hb (s, e) ?_
        dsimp only
        exact ⟨⟨⟨hs1, by omega⟩, ⟨by omega, heT⟩⟩, hse⟩
  rw [hset]
  refine MeasurableSet.inter ?_ ?_
  · refine Finset.measurableSet_biInter triples fun p hp ↦ ?_
    simp only [triples, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp
    refine measurableSet_le (measurable_cusumErrorSup P (by omega) fun t ht ↦ ?_) measurable_const
    exact hX t (by have := (Finset.mem_Icc.1 ht).1; omega)
      (by have := (Finset.mem_Icc.1 ht).2; omega)
  · refine Finset.measurableSet_biInter pairs fun p hp ↦ ?_
    simp only [pairs, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp
    refine measurableSet_le (measurable_blockErrorSup P hp.2 fun t ht ↦ ?_) measurable_const
    exact hX t (by have := (Finset.mem_Icc.1 ht).1; omega)
      (by have := (Finset.mem_Icc.1 ht).2; omega)

/-- Union bound showing `{ω | ¬ GoodEmpiricalEvent P X T ω}` has probability at most `2 / T`
whenever `13 ≤ T`. -/
theorem measureReal_not_goodEmpiricalEvent_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} {T N : ℕ}
    {r : ℕ → ℕ} {segDist : ℕ → Measure ℝ} (hLaw : IsPiecewiseLaw P X T N r segDist)
    (hT : 13 ≤ T) :
    P.real {ω | ¬ GoodEmpiricalEvent P X T ω} ≤ 2 / (T : ℝ) := by
  have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast (by omega : 0 < T)
  have h13 : (13 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
  have hlog1 : 1 ≤ Real.log T := by
    rw [Real.le_log_iff_exp_le hT_pos]
    have hb := Real.exp_bound' (x := (1 : ℝ)) zero_le_one le_rfl (n := 2) (by decide)
    have hsum : (∑ m ∈ Finset.range 2, (1 : ℝ) ^ m / m.factorial) +
        (1 : ℝ) ^ 2 * ((2 : ℕ) + 1) / (Nat.factorial 2 * 2) = 11 / 4 := by
      simp [Finset.sum_range_succ, Nat.factorial]
      norm_num
    linarith
  have hthr_ge : 4 ≤ 4 * √(Real.log T) := by
    have hsqrt1 : 1 ≤ √(Real.log T) := (Real.sqrt_one.symm).trans_le (Real.sqrt_le_sqrt hlog1)
    linarith
  have hexp_bound : Real.exp (-2 * (4 * √(Real.log T) - 4) ^ 2) ≤ ((T : ℝ) ^ 4)⁻¹ := by
    have hsq := four_mul_log_le_thirtyTwo_sq hT
    have harg : -2 * (4 * √(Real.log T) - 4) ^ 2 ≤ -(4 * Real.log T) := by linarith
    have hexp_eq : Real.exp (-(4 * Real.log T)) = ((T : ℝ) ^ 4)⁻¹ := by
      rw [Real.exp_neg, show (4 : ℝ) * Real.log T = ((4 : ℕ) : ℝ) * Real.log T by norm_num,
        Real.exp_nat_mul, Real.exp_log hT_pos]
    exact (Real.exp_le_exp.mpr harg).trans_eq hexp_eq
  let triples := (Finset.Icc 1 T ×ˢ Finset.Icc 1 T ×ˢ Finset.Icc 1 T).filter
    fun p ↦ p.1 ≤ p.2.1 ∧ p.2.1 < p.2.2
  let pairs := (Finset.Icc 1 T ×ˢ Finset.Icc 1 T).filter fun p ↦ p.1 ≤ p.2
  have hsub : {ω | ¬ GoodEmpiricalEvent P X T ω} ⊆
      (⋃ p ∈ triples, {ω | 4 * √(Real.log T) ≤ cusumErrorSup P X p.1 p.2.1 p.2.2 ω}) ∪
        (⋃ p ∈ pairs, {ω | 4 * √(Real.log T) ≤ blockErrorSup P X p.1 p.2 ω}) := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, GoodEmpiricalEvent, not_and_or, not_forall, not_le] at hω
    rcases hω with ⟨s, b, e, hs, hsb, hbe, he, hgt⟩ | ⟨s, e, hs, hse, he, hgt⟩
    · refine Set.mem_union_left _ (Set.mem_iUnion₂.mpr ⟨(s, b, e), ?_, hgt.le⟩)
      simp only [triples, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
      exact ⟨⟨⟨hs, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, he⟩⟩, hsb, hbe⟩
    · refine Set.mem_union_right _ (Set.mem_iUnion₂.mpr ⟨(s, e), ?_, hgt.le⟩)
      simp only [pairs, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
      exact ⟨⟨⟨hs, by omega⟩, ⟨by omega, he⟩⟩, hse⟩
  have htriples_le : (triples.card : ℝ) ≤ (T : ℝ) ^ 3 := by
    have hcard : triples.card ≤ T ^ 3 := by
      calc triples.card
          ≤ (Finset.Icc 1 T ×ˢ Finset.Icc 1 T ×ˢ Finset.Icc 1 T).card :=
            Finset.card_filter_le _ _
        _ = T ^ 3 := by simp [Nat.card_Icc]; ring
    exact_mod_cast hcard
  have hpairs_le : (pairs.card : ℝ) ≤ (T : ℝ) ^ 2 := by
    have hcard : pairs.card ≤ T ^ 2 := by
      calc pairs.card
          ≤ (Finset.Icc 1 T ×ˢ Finset.Icc 1 T).card := Finset.card_filter_le _ _
        _ = T ^ 2 := by simp [Nat.card_Icc]; ring
    exact_mod_cast hcard
  have hU1 :
      P.real (⋃ p ∈ triples, {ω | 4 * √(Real.log T) ≤ cusumErrorSup P X p.1 p.2.1 p.2.2 ω}) ≤
        (triples.card : ℝ) * ((T : ℝ) ^ 4)⁻¹ := by
    refine (measureReal_biUnion_finset_le triples _).trans ?_
    calc ∑ p ∈ triples, P.real {ω | 4 * √(Real.log T) ≤ cusumErrorSup P X p.1 p.2.1 p.2.2 ω}
        ≤ ∑ _ ∈ triples, ((T : ℝ) ^ 4)⁻¹ := by
          refine Finset.sum_le_sum fun p hp ↦ ?_
          simp only [triples, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp
          exact (measureReal_cusumErrorSup_ge_le hLaw hp.1.1.1 hp.2.1 hp.2.2 hp.1.2.2.2
            hthr_ge).trans hexp_bound
      _ = (triples.card : ℝ) * ((T : ℝ) ^ 4)⁻¹ := by simp
  have hU2 :
      P.real (⋃ p ∈ pairs, {ω | 4 * √(Real.log T) ≤ blockErrorSup P X p.1 p.2 ω}) ≤
        (pairs.card : ℝ) * ((T : ℝ) ^ 4)⁻¹ := by
    refine (measureReal_biUnion_finset_le pairs _).trans ?_
    calc ∑ p ∈ pairs, P.real {ω | 4 * √(Real.log T) ≤ blockErrorSup P X p.1 p.2 ω}
        ≤ ∑ _ ∈ pairs, ((T : ℝ) ^ 4)⁻¹ := by
          refine Finset.sum_le_sum fun p hp ↦ ?_
          simp only [pairs, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp
          exact (measureReal_blockErrorSup_ge_le hLaw hp.1.1.1 hp.2 hp.1.2.2 hthr_ge).trans
            hexp_bound
      _ = (pairs.card : ℝ) * ((T : ℝ) ^ 4)⁻¹ := by simp
  have hT_ne : (T : ℝ) ≠ 0 := hT_pos.ne'
  have hpow1 : (T : ℝ) ^ 3 * ((T : ℝ) ^ 4)⁻¹ = (T : ℝ)⁻¹ := by field_simp [hT_ne]
  have hpow2 : (T : ℝ) ^ 2 * ((T : ℝ) ^ 4)⁻¹ ≤ (T : ℝ)⁻¹ := by
    have hT_ge1 : (1 : ℝ) ≤ (T : ℝ) := by linarith
    have heq : (T : ℝ) ^ 2 * ((T : ℝ) ^ 4)⁻¹ = ((T : ℝ) ^ 2)⁻¹ := by field_simp [hT_ne]
    rw [heq]
    exact inv_anti₀ hT_pos (by nlinarith)
  calc P.real {ω | ¬ GoodEmpiricalEvent P X T ω}
      ≤ P.real ((⋃ p ∈ triples, {ω | 4 * √(Real.log T) ≤ cusumErrorSup P X p.1 p.2.1 p.2.2 ω}) ∪
          (⋃ p ∈ pairs, {ω | 4 * √(Real.log T) ≤ blockErrorSup P X p.1 p.2 ω})) :=
        measureReal_mono hsub
    _ ≤ P.real (⋃ p ∈ triples, {ω | 4 * √(Real.log T) ≤ cusumErrorSup P X p.1 p.2.1 p.2.2 ω}) +
          P.real (⋃ p ∈ pairs, {ω | 4 * √(Real.log T) ≤ blockErrorSup P X p.1 p.2 ω}) :=
        measureReal_union_le _ _
    _ ≤ (triples.card : ℝ) * ((T : ℝ) ^ 4)⁻¹ + (pairs.card : ℝ) * ((T : ℝ) ^ 4)⁻¹ :=
        add_le_add hU1 hU2
    _ ≤ (T : ℝ) ^ 3 * ((T : ℝ) ^ 4)⁻¹ + (T : ℝ) ^ 2 * ((T : ℝ) ^ 4)⁻¹ :=
        add_le_add (mul_le_mul_of_nonneg_right htriples_le (by positivity))
          (mul_le_mul_of_nonneg_right hpairs_le (by positivity))
    _ ≤ (T : ℝ)⁻¹ + (T : ℝ)⁻¹ := by linarith [hpow1, hpow2]
    _ = 2 / (T : ℝ) := by ring

/-- High-probability lower bound `1 - 2 / T ≤ P.real {ω | GoodEmpiricalEvent P X T ω}` when
`13 ≤ T`. -/
theorem measureReal_goodEmpiricalEvent_ge {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} {T N : ℕ}
    {r : ℕ → ℕ} {segDist : ℕ → Measure ℝ} (hLaw : IsPiecewiseLaw P X T N r segDist)
    (hT : 13 ≤ T) :
    1 - 2 / (T : ℝ) ≤ P.real {ω | GoodEmpiricalEvent P X T ω} := by
  have hmeas := measurableSet_goodEmpiricalEvent P hLaw.2.2.2.1
  have hcompl : P.real {ω | GoodEmpiricalEvent P X T ω}ᶜ =
      1 - P.real {ω | GoodEmpiricalEvent P X T ω} := by
    rw [measureReal_compl hmeas, probReal_univ]
  have hnot := measureReal_not_goodEmpiricalEvent_le hLaw hT
  change P.real {ω | GoodEmpiricalEvent P X T ω}ᶜ ≤ 2 / (T : ℝ) at hnot
  linarith

/-- **Paper Lemma 1 (Supplement §S3, `main_arxiv.tex:1423`, strengthened event `A_T^*`).**
For any interval `[s, e)` with `1 ≤ s < e ≤ T` and any Carlstein mean-dominant norm `L`,
`1 - 12 / T ≤ P(A_T^*)`. -/
theorem lemma_distance_P_B_star {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} {T N s e : ℕ} {r : ℕ → ℕ}
    {segDist : ℕ → Measure ℝ} (hLaw : IsPiecewiseLaw P X T N r segDist)
    (hs : 1 ≤ s) (hse : s < e) (he : e ≤ T) (L : MeanDominantNorm (Fin T)) :
    1 - 12 / (T : ℝ) ≤ P.real (eventATStar P X T s e L) := by
  have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast (by omega : 0 < T)
  by_cases hT : 13 ≤ T
  · have hgood := measureReal_goodEmpiricalEvent_ge hLaw hT
    have hsub := goodEmpiricalEvent_subset_eventA_T_star P X hs he L
    have hmono : P.real {ω | GoodEmpiricalEvent P X T ω} ≤
        P.real (eventATStar P X T s e L) :=
      measureReal_mono hsub
    have hdiv : 2 / (T : ℝ) ≤ 12 / (T : ℝ) := by
      exact div_le_div_of_nonneg_right (by norm_num) hT_pos.le
    linarith
  · have hT12 : (T : ℝ) ≤ 12 := by exact_mod_cast (by omega : T ≤ 12)
    have hdiv : 1 ≤ 12 / (T : ℝ) := (one_le_div hT_pos).mpr hT12
    have hnn : 0 ≤ P.real (eventATStar P X T s e L) := measureReal_nonneg
    linarith

/-- **Paper Lemma 1 (Supplement §S3, `main_arxiv.tex:1423`, event `A_T`).**
For any interval `[s, e)` with `1 ≤ s < e ≤ T` and any Carlstein mean-dominant norm `L`,
`1 - 12 / T ≤ P(A_T)`. -/
theorem lemma_distance_P_B {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} {T N s e : ℕ} {r : ℕ → ℕ}
    {segDist : ℕ → Measure ℝ} (hLaw : IsPiecewiseLaw P X T N r segDist)
    (hs : 1 ≤ s) (hse : s < e) (he : e ≤ T) (L : MeanDominantNorm (Fin T)) :
    1 - 12 / (T : ℝ) ≤ P.real (eventAT P X T s e L) :=
  (lemma_distance_P_B_star hLaw hs hse he L).trans
    (measureReal_mono (eventA_T_star_subset_eventA_T P X T s e L))

end LemmaDistancePB

/-! ### 3. Lemma 2 -/

section LemmaOrderBP

/-- Exponential tail bound at any fixed split point `s ≤ b < e` for
`L (fun i ↦ |aggVec ... i - popAggVec ... i|)`. -/
theorem measureReal_cusumAtPoint_sub_pop_ge_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} {T N s b e : ℕ} {r : ℕ → ℕ}
    {segDist : ℕ → Measure ℝ} (hLaw : IsPiecewiseLaw P X T N r segDist)
    (hs : 1 ≤ s) (hsb : s ≤ b) (hbe : b < e) (he : e ≤ T) (L : MeanDominantNorm (Fin T))
    {ε : ℝ} (hε : 4 ≤ ε) :
    P.real {ω | ε ≤ L (fun i ↦ |aggVec (fun t ↦ X t ω) T s b e i -
        popAggVec (fun t ↦ X t ω) (fun t ↦ P.map (X t)) T s b e i|)} ≤
      Real.exp (-2 * (ε - 4) ^ 2) := by
  have hsub : {ω | ε ≤ L (fun i ↦ |aggVec (fun t ↦ X t ω) T s b e i -
        popAggVec (fun t ↦ X t ω) (fun t ↦ P.map (X t)) T s b e i|)} ⊆
      {ω | ε ≤ cusumErrorSup P X s b e ω} := by
    intro ω hω
    have hL : L (fun i ↦ |aggVec (fun t ↦ X t ω) T s b e i -
        popAggVec (fun t ↦ X t ω) (fun t ↦ P.map (X t)) T s b e i|) ≤
        cusumErrorSup P X s b e ω := by
      have hmap : L (fun i ↦ |aggVec (fun t ↦ X t ω) T s b e i -
          popAggVec (fun t ↦ X t ω) (fun t ↦ P.map (X t)) T s b e i|) =
          L (aggVec (fun t ↦ X t ω) T s b e -
            popAggVec (fun t ↦ X t ω) (fun t ↦ P.map (X t)) T s b e) :=
        L.map_abs (_ - _)
      rw [hmap]
      exact L_aggVec_sub_popAggVec_le_cusumErrorSup P X hsb hbe L ω
    exact hω.trans hL
  exact (measureReal_mono hsub).trans (measureReal_cusumErrorSup_ge_le hLaw hs hsb hbe he hε)

/-- **Paper Lemma 2 (Supplement §S3, `main_arxiv.tex:1569`, `O_P(1)` bound).**
Uniformly across all probability spaces, models `IsPiecewiseLaw`, intervals `[s, e]` containing
`r j`, and Carlstein mean-dominant norms `L`, the CUSUM norm deviation at `r j` is `O_P(1)`. -/
theorem lemma_orderB_P {δ : ℝ} (hδ : 0 < δ) :
    ∃ M > 0, ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      {X : ℕ → Ω → ℝ} {T N s e j : ℕ} {r : ℕ → ℕ} {segDist : ℕ → Measure ℝ},
      IsPiecewiseLaw P X T N r segDist → 1 ≤ s → s ≤ r j → r j < e → e ≤ T →
      ∀ L : MeanDominantNorm (Fin T),
        P.real {ω | M < L (fun i ↦ |aggVec (fun t ↦ X t ω) T s (r j) e i -
          popAggVec (fun t ↦ X t ω) (fun t ↦ P.map (X t)) T s (r j) e i|)} ≤ δ := by
  let M : ℝ := 4 + √(max 1 (-Real.log δ))
  have hsqrt_nn : 0 ≤ √(max 1 (-Real.log δ)) := Real.sqrt_nonneg _
  have hM_ge4 : 4 ≤ M := by dsimp only [M]; linarith
  have hM_pos : 0 < M := by linarith
  refine ⟨M, hM_pos, ?_⟩
  intro Ω _ P _ X T N s e j r segDist hLaw hs hsrj hrje he L
  have hsub : {ω | M < L (fun i ↦ |aggVec (fun t ↦ X t ω) T s (r j) e i -
        popAggVec (fun t ↦ X t ω) (fun t ↦ P.map (X t)) T s (r j) e i|)} ⊆
      {ω | M ≤ L (fun i ↦ |aggVec (fun t ↦ X t ω) T s (r j) e i -
        popAggVec (fun t ↦ X t ω) (fun t ↦ P.map (X t)) T s (r j) e i|)} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω ⊢
    exact le_of_lt hω
  have htail := (measureReal_mono hsub).trans
    (measureReal_cusumAtPoint_sub_pop_ge_le hLaw hs hsrj hrje he L hM_ge4)
  have hexp_le : Real.exp (-2 * (M - 4) ^ 2) ≤ δ := by
    have hsq : (M - 4) ^ 2 = max 1 (-Real.log δ) := by
      dsimp only [M]
      rw [add_sub_cancel_left]
      exact Real.sq_sqrt (by positivity)
    by_cases h1 : 1 ≤ δ
    · have hle0 : -2 * (M - 4) ^ 2 ≤ 0 := by
        rw [hsq]
        have : 1 ≤ max 1 (-Real.log δ) := le_max_left _ _
        linarith
      exact (Real.exp_le_exp.mpr hle0).trans (by simpa only [Real.exp_zero] using h1)
    · have hlt1 : δ < 1 := lt_of_not_ge h1
      have hlog_neg : Real.log δ < 0 := Real.log_neg hδ hlt1
      have harg : -2 * (M - 4) ^ 2 ≤ Real.log δ := by
        rw [hsq]
        have : -Real.log δ ≤ max 1 (-Real.log δ) := le_max_right _ _
        linarith
      exact (Real.exp_le_exp.mpr harg).trans_eq (Real.exp_log hδ)
  exact htail.trans hexp_le

end LemmaOrderBP

/-! ### 4. Segment Empirical Peeling Bounds -/

section PeelingBounds

/-- Leftward empirical peeling bad event starting at `r j` and peeling back by `m ≥ m₀`
observations within segment `j`. -/
@[expose] def leftPeelBad {Ω : Type*} [MeasurableSpace Ω] (_ : Measure Ω) (X : ℕ → Ω → ℝ)
    (r : ℕ → ℕ) (segDist : ℕ → Measure ℝ) (j m₀ : ℕ) (η : ℝ) (ω : Ω) : Prop :=
  ∃ m : ℕ, m₀ ≤ m ∧ m ≤ segSpacing r j ∧
    η < (m : ℝ)⁻¹ * ⨆ u : ℝ,
      |∑ t ∈ Finset.Icc (r j - m + 1) (r j),
        ((if X t ω ≤ u then (1 : ℝ) else 0) - cdf (segDist j) u)|

/-- Rightward empirical peeling bad event starting at `r j + 1` and peeling forward by `m ≥ m₀`
observations within segment `j + 1`. -/
@[expose] def rightPeelBad {Ω : Type*} [MeasurableSpace Ω] (_ : Measure Ω) (X : ℕ → Ω → ℝ)
    (r : ℕ → ℕ) (segDist : ℕ → Measure ℝ) (j m₀ : ℕ) (η : ℝ) (ω : Ω) : Prop :=
  ∃ m : ℕ, m₀ ≤ m ∧ m ≤ segSpacing r (j + 1) ∧
    η < (m : ℝ)⁻¹ * ⨆ u : ℝ,
      |∑ t ∈ Finset.Icc (r j + 1) (r j + m),
        ((if X t ω ≤ u then (1 : ℝ) else 0) - cdf (segDist (j + 1)) u)|

private lemma bddAbove_abs_sum_indicator_sub_cdf (X : ℕ → ℝ) (μ : Measure ℝ)
    (S : Finset ℕ) :
    BddAbove (Set.range fun u : ℝ ↦
      |∑ t ∈ S, ((if X t ≤ u then (1 : ℝ) else 0) - cdf μ u)|) := by
  refine ⟨(S.card : ℝ), ?_⟩
  rintro _ ⟨u, rfl⟩
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ t ∈ S, |(if X t ≤ u then (1 : ℝ) else 0) - cdf μ u|
      ≤ ∑ _ ∈ S, (1 : ℝ) := by
        refine Finset.sum_le_sum fun t _ ↦ ?_
        have h0 : 0 ≤ cdf μ u := cdf_nonneg μ u
        have h1 : cdf μ u ≤ 1 := cdf_le_one μ u
        split_ifs <;> rw [abs_le] <;> constructor <;> linarith
    _ = (S.card : ℝ) := by simp

/-- Extract the leftward empirical peeling bound from `¬ leftPeelBad`. -/
theorem abs_sum_le_of_not_leftPeelBad {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → ℝ} {r : ℕ → ℕ} {segDist : ℕ → Measure ℝ} {j m₀ m : ℕ} {η : ℝ} {ω : Ω}
    (hnot : ¬ leftPeelBad P X r segDist j m₀ η ω)
    (hm₀ : m₀ ≤ m) (hm_pos : 1 ≤ m) (hm_le : m ≤ segSpacing r j) (u : ℝ) :
    |∑ t ∈ Finset.Icc (r j - m + 1) (r j),
        ((if X t ω ≤ u then (1 : ℝ) else 0) - cdf (segDist j) u)| ≤ (m : ℝ) * η := by
  have hm_r : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
  have hle : (m : ℝ)⁻¹ * ⨆ v : ℝ,
      |∑ t ∈ Finset.Icc (r j - m + 1) (r j),
        ((if X t ω ≤ v then (1 : ℝ) else 0) - cdf (segDist j) v)| ≤ η := by
    by_contra hlt
    push Not at hlt
    exact hnot ⟨m, hm₀, hm_le, hlt⟩
  have hsup : |∑ t ∈ Finset.Icc (r j - m + 1) (r j),
      ((if X t ω ≤ u then (1 : ℝ) else 0) - cdf (segDist j) u)| ≤
      ⨆ v : ℝ, |∑ t ∈ Finset.Icc (r j - m + 1) (r j),
        ((if X t ω ≤ v then (1 : ℝ) else 0) - cdf (segDist j) v)| :=
    le_ciSup (bddAbove_abs_sum_indicator_sub_cdf (fun t ↦ X t ω) (segDist j) _) u
  have hmul := mul_le_mul_of_nonneg_left hle hm_r.le
  rw [← mul_assoc, mul_inv_cancel₀ hm_r.ne', one_mul] at hmul
  exact hsup.trans hmul

/-- Extract the rightward empirical peeling bound from `¬ rightPeelBad`. -/
theorem abs_sum_le_of_not_rightPeelBad {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → ℝ} {r : ℕ → ℕ} {segDist : ℕ → Measure ℝ} {j m₀ m : ℕ} {η : ℝ} {ω : Ω}
    (hnot : ¬ rightPeelBad P X r segDist j m₀ η ω)
    (hm₀ : m₀ ≤ m) (hm_pos : 1 ≤ m) (hm_le : m ≤ segSpacing r (j + 1)) (u : ℝ) :
    |∑ t ∈ Finset.Icc (r j + 1) (r j + m),
        ((if X t ω ≤ u then (1 : ℝ) else 0) - cdf (segDist (j + 1)) u)| ≤ (m : ℝ) * η := by
  have hm_r : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
  have hle : (m : ℝ)⁻¹ * ⨆ v : ℝ,
      |∑ t ∈ Finset.Icc (r j + 1) (r j + m),
        ((if X t ω ≤ v then (1 : ℝ) else 0) - cdf (segDist (j + 1)) v)| ≤ η := by
    by_contra hlt
    push Not at hlt
    exact hnot ⟨m, hm₀, hm_le, hlt⟩
  have hsup : |∑ t ∈ Finset.Icc (r j + 1) (r j + m),
      ((if X t ω ≤ u then (1 : ℝ) else 0) - cdf (segDist (j + 1)) u)| ≤
      ⨆ v : ℝ, |∑ t ∈ Finset.Icc (r j + 1) (r j + m),
        ((if X t ω ≤ v then (1 : ℝ) else 0) - cdf (segDist (j + 1)) v)| :=
    le_ciSup (bddAbove_abs_sum_indicator_sub_cdf (fun t ↦ X t ω) (segDist (j + 1)) _) u
  have hmul := mul_le_mul_of_nonneg_left hle hm_r.le
  rw [← mul_assoc, mul_inv_cancel₀ hm_r.ne', one_mul] at hmul
  exact hsup.trans hmul

private lemma iIndepFun_pad_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {T M : ℕ} {Z : Fin T → Ω → ℝ}
    (hind : iIndepFun Z P) {g : ℕ → Fin T}
    (hg_inj : ∀ k₁ k₂, k₁ < M → k₂ < M → g k₁ = g k₂ → k₁ = k₂) :
    iIndepFun (fun k ω ↦ if k < M then Z (g k) ω else 0) P := by
  classical
  let Y : ℕ → Ω → ℝ := fun k ω ↦ if k < M then Z (g k) ω else 0
  change iIndepFun Y P
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S sets hsets
  let S1 := S.filter (· < M)
  let S2 := S.filter (fun k ↦ ¬ k < M)
  by_cases hzero : ∃ k ∈ S2, (0 : ℝ) ∉ sets k
  · obtain ⟨k0, hk0_mem, hk0_not⟩ := hzero
    have hk0_S : k0 ∈ S := (Finset.mem_filter.mp hk0_mem).1
    have hk0_notM : ¬ k0 < M := (Finset.mem_filter.mp hk0_mem).2
    have hpre0 : Y k0 ⁻¹' sets k0 = ∅ := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_empty_iff_false, iff_false, Y, hk0_notM, ↓reduceIte]
      exact hk0_not
    have hinter : (⋂ k ∈ S, Y k ⁻¹' sets k) = ∅ :=
      Set.eq_empty_of_subset_empty (hpre0 ▸ Set.biInter_subset_of_mem hk0_S)
    have hprod : ∏ k ∈ S, P (Y k ⁻¹' sets k) = 0 :=
      Finset.prod_eq_zero hk0_S (by rw [hpre0, measure_empty])
    rw [hinter, measure_empty, hprod]
  · push Not at hzero
    have hS2_univ : ∀ k ∈ S2, Y k ⁻¹' sets k = Set.univ := by
      intro k hk
      have hk_notM : ¬ k < M := (Finset.mem_filter.mp hk).2
      ext ω
      simp only [Set.mem_preimage, Set.mem_univ, iff_true, Y, hk_notM, ↓reduceIte]
      exact hzero k hk
    have hinter_eq : (⋂ k ∈ S, Y k ⁻¹' sets k) = ⋂ k ∈ S1, Y k ⁻¹' sets k := by
      ext ω
      simp only [Set.mem_iInter, S1, Finset.mem_filter]
      constructor
      · intro h k hk; exact h k hk.1
      · intro h k hkS
        by_cases hkM : k < M
        · exact h k ⟨hkS, hkM⟩
        · have hmem : Y k ⁻¹' sets k = Set.univ :=
            hS2_univ k (Finset.mem_filter.mpr ⟨hkS, hkM⟩)
          exact hmem.symm ▸ Set.mem_univ ω
    have hprod_eq : ∏ k ∈ S, P (Y k ⁻¹' sets k) = ∏ k ∈ S1, P (Y k ⁻¹' sets k) := by
      rw [← Finset.prod_filter_mul_prod_filter_not S (· < M)]
      have hprod2 : ∏ k ∈ S2, P (Y k ⁻¹' sets k) = 1 :=
        Finset.prod_eq_one fun k hk ↦ by rw [hS2_univ k hk, measure_univ]
      change (∏ k ∈ S1, P (Y k ⁻¹' sets k)) * (∏ k ∈ S2, P (Y k ⁻¹' sets k)) =
        ∏ k ∈ S1, P (Y k ⁻¹' sets k)
      rw [hprod2, mul_one]
    rw [hinter_eq, hprod_eq]
    let S' : Finset (Fin T) := S1.image g
    let sets' : Fin T → Set ℝ := fun i ↦
      if h : ∃ k ∈ S1, g k = i then sets (Classical.choose h) else Set.univ
    have hsets'_eq : ∀ k ∈ S1, sets' (g k) = sets k := by
      intro k hk
      dsimp only [sets']
      split_ifs with h
      · have hspec := Classical.choose_spec h
        have hk_eq : Classical.choose h = k :=
          hg_inj _ _ (Finset.mem_filter.mp hspec.1).2 (Finset.mem_filter.mp hk).2 hspec.2
        rw [hk_eq]
      · exact absurd ⟨k, hk, rfl⟩ h
    have hsets'_meas : ∀ i ∈ S', MeasurableSet (sets' i) := by
      intro i hi
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hi
      rw [hsets'_eq k hk]
      exact hsets k (Finset.mem_filter.mp hk).1
    have hinter_S' : (⋂ k ∈ S1, Y k ⁻¹' sets k) = ⋂ i ∈ S', Z i ⁻¹' sets' i := by
      ext ω
      simp only [Set.mem_iInter, S', Finset.mem_image]
      constructor
      · intro h i ⟨k, hk, hgk⟩
        subst hgk
        rw [hsets'_eq k hk]
        have hkM : k < M := (Finset.mem_filter.mp hk).2
        simpa only [Set.mem_preimage, Y, hkM, ↓reduceIte] using h k hk
      · intro h k hk
        have hkM : k < M := (Finset.mem_filter.mp hk).2
        have hmem := h (g k) ⟨k, hk, rfl⟩
        rw [hsets'_eq k hk] at hmem
        simpa only [Set.mem_preimage, Y, hkM, ↓reduceIte] using hmem
    have hprod_S' : ∏ k ∈ S1, P (Y k ⁻¹' sets k) = ∏ i ∈ S', P (Z i ⁻¹' sets' i) := by
      have hinj_on : Set.InjOn g ↑S1 := fun k₁ hk₁ k₂ hk₂ hgk ↦
        hg_inj k₁ k₂ (Finset.mem_filter.mp hk₁).2 (Finset.mem_filter.mp hk₂).2 hgk
      rw [show S' = S1.image g by rfl, Finset.prod_image hinj_on]
      refine Finset.prod_congr rfl fun k hk ↦ ?_
      have hkM : k < M := (Finset.mem_filter.mp hk).2
      rw [hsets'_eq k hk]
      have heq_pre : Y k ⁻¹' sets k = Z (g k) ⁻¹' sets k := by
        ext ω; simp only [Set.mem_preimage, Y, hkM, ↓reduceIte]
      rw [heq_pre]
    rw [hinter_S', hprod_S']
    exact (iIndepFun_iff_measure_inter_preimage_eq_mul.mp hind S' hsets'_meas)

/-- **Leftward segment empirical peeling bound.**
For `1 ≤ j ≤ N`, `1 ≤ m₀`, `0 < η`, and `512 ≤ m₀ * η^2`, the bad peeling event on the left
of `r j` has probability at most `4 * exp (-m₀ * η^2 / 16)`. -/
theorem measureReal_leftPeelBad_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} {T N j m₀ : ℕ} {r : ℕ → ℕ}
    {segDist : ℕ → Measure ℝ} (hLaw : IsPiecewiseLaw P X T N r segDist)
    (hj1 : 1 ≤ j) (hjN : j ≤ N) (hm₀ : 1 ≤ m₀) {η : ℝ} (hη : 0 < η)
    (hcond : 512 ≤ (m₀ : ℝ) * η ^ 2) :
    P.real {ω | leftPeelBad P X r segDist j m₀ η ω} ≤
      4 * Real.exp (-((m₀ : ℝ) * η ^ 2) / 16) := by
  have hr_prev_lt : r (j - 1) < r j := by
    have := hLaw.1.2.2 (j - 1) (by omega)
    rwa [show j - 1 + 1 = j by omega] at this
  have hr_j_le_T : r j ≤ T := by
    rw [← hLaw.1.2.1]
    exact hLaw.1.mono (by omega) (by omega)
  let M : ℕ := segSpacing r j
  have hM_eq : M = r j - r (j - 1) := rfl
  have hM_le_rj : M ≤ r j := Nat.sub_le (r j) (r (j - 1))
  let g : ℕ → Fin T := fun k ↦
    if hk : k < M then ⟨r j - k - 1, by omega⟩ else ⟨0, by omega⟩
  have hg_inj : ∀ k₁ k₂, k₁ < M → k₂ < M → g k₁ = g k₂ → k₁ = k₂ := by
    intro k₁ k₂ hk₁ hk₂ hgk
    have hval := congrArg Fin.val hgk
    simp only [g, hk₁, hk₂, ↓reduceDIte] at hval
    omega
  let Y : ℕ → Ω → ℝ := fun k ω ↦ if k < M then X ((g k).val + 1) ω else 0
  have hY_eq : ∀ k, k < M → Y k = X (r j - k) := by
    intro k hk
    ext ω
    simp only [Y, g, hk, ↓reduceIte, ↓reduceDIte]
    congr 1
    omega
  have hY_meas : ∀ k, Measurable (Y k) := by
    intro k
    by_cases hk : k < M
    · rw [hY_eq k hk]
      exact hLaw.2.2.2.1 (r j - k) (by omega) (by omega)
    · have heq : Y k = fun _ ↦ 0 := by ext ω; simp only [Y, hk, ↓reduceIte]
      rw [heq]
      exact measurable_const
  have hindY : iIndepFun Y P := iIndepFun_pad_zero hLaw.2.2.2.2.1 hg_inj
  have hY_map : ∀ k, k < M → P.map (Y k) = segDist j := by
    intro k hk
    rw [hY_eq k hk]
    exact hLaw.2.2.2.2.2 j hj1 (by omega) (r j - k) (by omega) (by omega)
  have hsub : {ω | leftPeelBad P X r segDist j m₀ η ω} ⊆
      {ω | ∃ m : ℕ, m₀ ≤ m ∧ η < (m : ℝ)⁻¹ * empiricalSumSup P Y m ω} := by
    intro ω ⟨m, hm_ge, hm_le, hlt⟩
    refine ⟨m, hm_ge, ?_⟩
    have hsup_eq :
        (⨆ u : ℝ, |∑ t ∈ Finset.Icc (r j - m + 1) (r j),
          ((if X t ω ≤ u then (1 : ℝ) else 0) - cdf (segDist j) u)|) =
          empiricalSumSup P Y m ω := by
      rw [empiricalSumSup_def, weightedEmpiricalSup_def]
      refine iSup_congr fun u ↦ ?_
      congr 1
      have hIcc :
          ∑ t ∈ Finset.Icc (r j - m + 1) (r j),
            ((if X t ω ≤ u then (1 : ℝ) else 0) - cdf (segDist j) u) =
            ∑ k ∈ Finset.range m,
              ((if X (r j - k) ω ≤ u then (1 : ℝ) else 0) - cdf (segDist j) u) := by
        rw [show Finset.Icc (r j - m + 1) (r j) = Finset.Ico (r j - m + 1) (r j + 1) by rfl,
          Finset.sum_Ico_eq_sum_range, show r j + 1 - (r j - m + 1) = m by omega]
        rw [← Finset.sum_range_reflect
          (fun k ↦ (if X (r j - k) ω ≤ u then (1 : ℝ) else 0) - cdf (segDist j) u) m]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hk' := Finset.mem_range.mp hk
        have hidx : r j - m + 1 + k = r j - (m - 1 - k) := by omega
        rw [hidx]
      rw [hIcc, Fin.sum_univ_eq_sum_range (fun k ↦ (1 : ℝ) *
        ((if Y k ω ≤ u then (1 : ℝ) else 0) - cdf (P.map (Y k)) u)) m]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkM : k < M := (Finset.mem_range.mp hk).trans_le hm_le
      rw [hY_map k hkM, hY_eq k hkM, one_mul]
    rwa [← hsup_eq]
  exact (measureReal_mono hsub).trans
    (measureReal_exists_ge_div_weightedEmpiricalSup_le hY_meas hindY hm₀ hη hcond)

/-- **Rightward segment empirical peeling bound.**
For `1 ≤ j ≤ N`, `1 ≤ m₀`, `0 < η`, and `512 ≤ m₀ * η^2`, the bad peeling event on the right
of `r j` has probability at most `4 * exp (-m₀ * η^2 / 16)`. -/
theorem measureReal_rightPeelBad_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} {T N j m₀ : ℕ} {r : ℕ → ℕ}
    {segDist : ℕ → Measure ℝ} (hLaw : IsPiecewiseLaw P X T N r segDist)
    (hj1 : 1 ≤ j) (hjN : j ≤ N) (hm₀ : 1 ≤ m₀) {η : ℝ} (hη : 0 < η)
    (hcond : 512 ≤ (m₀ : ℝ) * η ^ 2) :
    P.real {ω | rightPeelBad P X r segDist j m₀ η ω} ≤
      4 * Real.exp (-((m₀ : ℝ) * η ^ 2) / 16) := by
  have hr_j_lt : r j < r (j + 1) := hLaw.1.2.2 j hjN
  have hr_j1_le_T : r (j + 1) ≤ T := by
    rw [← hLaw.1.2.1]
    exact hLaw.1.mono (by omega) (by omega)
  let M : ℕ := segSpacing r (j + 1)
  have hM_eq : M = r (j + 1) - r j := rfl
  let g : ℕ → Fin T := fun k ↦
    if hk : k < M then ⟨r j + k, by omega⟩ else ⟨0, by omega⟩
  have hg_inj : ∀ k₁ k₂, k₁ < M → k₂ < M → g k₁ = g k₂ → k₁ = k₂ := by
    intro k₁ k₂ hk₁ hk₂ hgk
    have hval := congrArg Fin.val hgk
    simp only [g, hk₁, hk₂, ↓reduceDIte] at hval
    omega
  let Y : ℕ → Ω → ℝ := fun k ω ↦ if k < M then X ((g k).val + 1) ω else 0
  have hY_eq : ∀ k, k < M → Y k = X (r j + 1 + k) := by
    intro k hk
    ext ω
    simp only [Y, g, hk, ↓reduceIte, ↓reduceDIte]
    congr 1
    omega
  have hY_meas : ∀ k, Measurable (Y k) := by
    intro k
    by_cases hk : k < M
    · rw [hY_eq k hk]
      exact hLaw.2.2.2.1 (r j + 1 + k) (by omega) (by omega)
    · have heq : Y k = fun _ ↦ 0 := by ext ω; simp only [Y, hk, ↓reduceIte]
      rw [heq]
      exact measurable_const
  have hindY : iIndepFun Y P := iIndepFun_pad_zero hLaw.2.2.2.2.1 hg_inj
  have hY_map : ∀ k, k < M → P.map (Y k) = segDist (j + 1) := by
    intro k hk
    rw [hY_eq k hk]
    exact hLaw.2.2.2.2.2 (j + 1) (by omega) (by omega) (r j + 1 + k)
      (by simp only [Nat.add_sub_cancel]; omega) (by omega)
  have hsub : {ω | rightPeelBad P X r segDist j m₀ η ω} ⊆
      {ω | ∃ m : ℕ, m₀ ≤ m ∧ η < (m : ℝ)⁻¹ * empiricalSumSup P Y m ω} := by
    intro ω ⟨m, hm_ge, hm_le, hlt⟩
    refine ⟨m, hm_ge, ?_⟩
    have hsup_eq :
        (⨆ u : ℝ, |∑ t ∈ Finset.Icc (r j + 1) (r j + m),
          ((if X t ω ≤ u then (1 : ℝ) else 0) - cdf (segDist (j + 1)) u)|) =
          empiricalSumSup P Y m ω := by
      rw [empiricalSumSup_def, weightedEmpiricalSup_def]
      refine iSup_congr fun u ↦ ?_
      congr 1
      have hIcc :
          ∑ t ∈ Finset.Icc (r j + 1) (r j + m),
            ((if X t ω ≤ u then (1 : ℝ) else 0) - cdf (segDist (j + 1)) u) =
            ∑ k ∈ Finset.range m,
              ((if X (r j + 1 + k) ω ≤ u then (1 : ℝ) else 0) - cdf (segDist (j + 1)) u) := by
        rw [show Finset.Icc (r j + 1) (r j + m) = Finset.Ico (r j + 1) (r j + m + 1) by rfl,
          Finset.sum_Ico_eq_sum_range, show r j + m + 1 - (r j + 1) = m by omega]
      rw [hIcc, Fin.sum_univ_eq_sum_range (fun k ↦ (1 : ℝ) *
        ((if Y k ω ≤ u then (1 : ℝ) else 0) - cdf (P.map (Y k)) u)) m]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkM : k < M := (Finset.mem_range.mp hk).trans_le hm_le
      rw [hY_map k hkM, hY_eq k hkM, one_mul]
    rwa [← hsup_eq]
  exact (measureReal_mono hsub).trans
    (measureReal_exists_ge_div_weightedEmpiricalSup_le hY_meas hindY hm₀ hη hcond)

end PeelingBounds

end Papers.arxiv_2504_21379

end
