module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Donatella Bongiornoa, Alireza Khalili
   Golmankhanehb, "Exact Solutions for Classes of Nonlinear Differential Equations on Fractal
   Supports", arXiv:2511.00036 (v1), https://arxiv.org/abs/2511.00036. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_00036.Defs
public import Mathlib.Topology.Instances.CantorSet

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Probability.ProductMeasure

/-!
# $\alpha$-Perfectness of the Ternary Cantor Set

Proof that the classical ternary Cantor set $C \subset [0, 1]$ is $\alpha$-perfect on $[0, 1]$
at its Hausdorff dimension $\alpha = \log 2 / \log 3$, and that its associated staircase
function $S_C^\alpha(t)$ anchored at $0$ is strictly positive on $C \cap (0, 1]$.

## Main declarations

- `Papers.arxiv_2511_00036.cantorDim`: the Hausdorff dimension $\log 2 / \log 3$.
- `Papers.arxiv_2511_00036.hausdorffMeasure_cantorSet_le_one`: upper Hausdorff measure bound
  $\mathcal{H}^\alpha(C) \le 1$.
- `Papers.arxiv_2511_00036.hausdorffMeasure_cantorSet_nhd_pos`: strictly positive
  $\mathcal{H}^\alpha$-measure on every neighborhood of every point of $C$.
- `Papers.arxiv_2511_00036.isAlphaPerfectOn_cantorSet`:
  `IsAlphaPerfectOn cantorSet cantorDim 0 1`.
- `Papers.arxiv_2511_00036.staircase_cantorSet_pos_of_mem_Ioc`: strict positivity of
  `staircase cantorSet cantorDim 0 t` on $C \cap (0, 1]$.

## Source correspondence

Supports the ternary Cantor set examples in Section 3 (`\label{S-3}`, Example
`\label{iu657,333,23222,fig:SF_logSF}`) and Section 4 (`\label{S-4}`, Example
`\label{e1,e2,e3,e4,e5,e6,e7,e8,1fig:fractal_y_function}`) of `arXiv:2511.00036v1`.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace Papers.arxiv_2511_00036

/-! ### Hausdorff dimension of the ternary Cantor set -/

/-- The Hausdorff dimension $\alpha = \log 2 / \log 3$ of the classical ternary Cantor set. -/
noncomputable def cantorDim : ℝ :=
  Real.log 2 / Real.log 3

/-- Unfolding lemma for `cantorDim`. -/
theorem cantorDim_def : cantorDim = Real.log 2 / Real.log 3 := by
  unfold cantorDim
  rfl

/-- Positivity of `cantorDim`. -/
theorem cantorDim_pos : 0 < cantorDim := by
  rw [cantorDim_def]
  exact div_pos (Real.log_pos (by norm_num)) (Real.log_pos (by norm_num))

/-- Upper bound `cantorDim ≤ 1`. -/
theorem cantorDim_le_one : cantorDim ≤ 1 := by
  rw [cantorDim_def]
  exact (div_le_one (Real.log_pos (by norm_num))).mpr (Real.log_le_log (by norm_num) (by norm_num))

/-- Identity $3^{\alpha} = 2$ for $\alpha = \log 2 / \log 3$. -/
theorem three_rpow_cantorDim : (3 : ℝ) ^ cantorDim = 2 := by
  have hlog3 : Real.log 3 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  rw [cantorDim_def, Real.rpow_def_of_pos (by norm_num), mul_div_cancel₀ _ hlog3,
    Real.exp_log (by norm_num)]

/-- Identity $3^{-\alpha} = 1 / 2$ for $\alpha = \log 2 / \log 3$. -/
theorem three_rpow_neg_cantorDim : (3 : ℝ) ^ (-cantorDim) = 1 / 2 := by
  rw [Real.rpow_neg (by norm_num), three_rpow_cantorDim]
  norm_num

/-- Identity $(3^{-1})^{\alpha} = 1 / 2$ for $\alpha = \log 2 / \log 3$. -/
theorem inv_three_rpow_cantorDim : ((3 : ℝ)⁻¹) ^ cantorDim = 1 / 2 := by
  rw [Real.inv_rpow (by norm_num), three_rpow_cantorDim]
  norm_num

private lemma ennreal_inv_three_rpow_cantorDim : ((3 : ℝ≥0∞)⁻¹) ^ cantorDim = 1 / 2 := by
  have h3 : (3 : ℝ≥0∞)⁻¹ = ENNReal.ofReal ((3 : ℝ)⁻¹) := by
    rw [ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 3), ENNReal.ofReal_ofNat]
  rw [h3, ENNReal.ofReal_rpow_of_pos (by norm_num : (0 : ℝ) < 3⁻¹), inv_three_rpow_cantorDim,
    ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2), ENNReal.ofReal_one, ENNReal.ofReal_ofNat]

/-! ### Dyadic ternary cylinder intervals and upper Hausdorff measure bound -/

private noncomputable def cantorBranch (b : Bool) (x : ℝ) : ℝ :=
  if b then (2 + x) / 3 else x / 3

private lemma preCantorSet_succ_eq_branch (n : ℕ) :
    preCantorSet (n + 1) =
      cantorBranch false '' preCantorSet n ∪ cantorBranch true '' preCantorSet n := by
  rw [preCantorSet_succ]
  rfl

private noncomputable def cantorMap : ∀ {n : ℕ}, (Fin n → Bool) → ℝ → ℝ
  | 0, _, x => x
  | _ + 1, w, x => cantorBranch (w 0) (cantorMap (Fin.tail w) x)

private noncomputable def cantorLeft {n : ℕ} (w : Fin n → Bool) : ℝ :=
  cantorMap w 0

private noncomputable def cantorInterval {n : ℕ} (w : Fin n → Bool) : Set ℝ :=
  cantorMap w '' Icc 0 1

private lemma cantorMap_eq_left_add : ∀ {n : ℕ} (w : Fin n → Bool) (x : ℝ),
    cantorMap w x = cantorLeft w + x * ((3 : ℝ)⁻¹) ^ n
  | 0, w, x => by simp [cantorMap, cantorLeft]
  | n + 1, w, x => by
    have ih := cantorMap_eq_left_add (Fin.tail w) x
    simp only [cantorMap, cantorLeft, cantorBranch, ih, pow_succ]
    cases w 0 <;> simp <;> ring

private lemma cantorInterval_eq_Icc {n : ℕ} (w : Fin n → Bool) :
    cantorInterval w = Icc (cantorLeft w) (cantorLeft w + ((3 : ℝ)⁻¹) ^ n) := by
  ext y
  simp only [cantorInterval, mem_image, mem_Icc, cantorMap_eq_left_add]
  have hpos : (0 : ℝ) < ((3 : ℝ)⁻¹) ^ n := by positivity
  constructor
  · rintro ⟨x, ⟨hx0, hx1⟩, rfl⟩
    exact ⟨by nlinarith, by nlinarith⟩
  · rintro ⟨hy0, hy1⟩
    refine ⟨(y - cantorLeft w) / ((3 : ℝ)⁻¹) ^ n, ⟨?_, ?_⟩, ?_⟩
    · exact div_nonneg (sub_nonneg.mpr hy0) hpos.le
    · exact (div_le_one hpos).mpr (sub_le_iff_le_add'.mpr hy1)
    · rw [div_mul_cancel₀ _ hpos.ne', add_sub_cancel]

private lemma measurableSet_cantorInterval {n : ℕ} (w : Fin n → Bool) :
    MeasurableSet (cantorInterval w) := by
  rw [cantorInterval_eq_Icc]
  exact measurableSet_Icc

private lemma preCantorSet_eq_iUnion_cantorInterval : ∀ (n : ℕ),
    preCantorSet n = ⋃ w : Fin n → Bool, cantorInterval w
  | 0 => by
    ext x
    simp [preCantorSet_zero, cantorInterval, cantorMap]
  | n + 1 => by
    rw [preCantorSet_succ_eq_branch, preCantorSet_eq_iUnion_cantorInterval n,
      image_iUnion, image_iUnion]
    ext x
    simp only [mem_union, mem_iUnion, cantorInterval, mem_image]
    constructor
    · rintro (⟨v, _, ⟨y, hy, rfl⟩, rfl⟩ | ⟨v, _, ⟨y, hy, rfl⟩, rfl⟩)
      · refine ⟨Fin.cons false v, y, hy, ?_⟩
        simp [cantorMap]
      · refine ⟨Fin.cons true v, y, hy, ?_⟩
        simp [cantorMap]
    · rintro ⟨w, y, hy, rfl⟩
      cases h0 : w 0 with
      | false =>
        left
        refine ⟨Fin.tail w, cantorMap (Fin.tail w) y, ⟨y, hy, rfl⟩, ?_⟩
        simp [cantorMap, h0]
      | true =>
        right
        refine ⟨Fin.tail w, cantorMap (Fin.tail w) y, ⟨y, hy, rfl⟩, ?_⟩
        simp [cantorMap, h0]

private lemma cantorInterval_subset_Icc {n : ℕ} (w : Fin n → Bool) :
    cantorInterval w ⊆ Icc 0 1 := by
  have hsub : cantorInterval w ⊆ preCantorSet n := by
    rw [preCantorSet_eq_iUnion_cantorInterval]
    exact subset_iUnion _ w
  exact hsub.trans preCantorSet_subset_unitInterval

private lemma ediam_cantorInterval {n : ℕ} (w : Fin n → Bool) :
    Metric.ediam (cantorInterval w) = ((3 : ℝ≥0∞)⁻¹) ^ n := by
  rw [cantorInterval_eq_Icc, Real.ediam_Icc, add_sub_cancel_left,
    ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_inv_of_pos (by norm_num),
    ENNReal.ofReal_ofNat]

/-- Upper Hausdorff measure bound $\mathcal{H}^\alpha(C) \le 1$ at $\alpha = \log 2 / \log 3$. -/
theorem hausdorffMeasure_cantorSet_le_one : μH[cantorDim] cantorSet ≤ 1 := by
  refine (Measure.hausdorffMeasure_le_liminf_sum (l := atTop) cantorDim cantorSet
    (fun n : ℕ ↦ ((3 : ℝ≥0∞)⁻¹) ^ n) ?_
    (fun n (w : Fin n → Bool) ↦ cantorInterval w) ?_ ?_).trans ?_
  · exact ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
  · exact Eventually.of_forall fun n w ↦ (ediam_cantorInterval w).le
  · refine Eventually.of_forall fun n ↦ ?_
    rw [← preCantorSet_eq_iUnion_cantorInterval]
    exact iInter_subset _ n
  · have hterm : ∀ n : ℕ,
        (∑ w : Fin n → Bool, Metric.ediam (cantorInterval w) ^ cantorDim) = 1 := by
      intro n
      have hcard : Fintype.card (Fin n → Bool) = 2 ^ n := by
        simp
      have hrpow : (((3 : ℝ≥0∞)⁻¹) ^ n) ^ cantorDim = ((1 / 2 : ℝ≥0∞)) ^ n := by
        rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, mul_comm, ENNReal.rpow_mul,
          ennreal_inv_three_rpow_cantorDim, ENNReal.rpow_natCast]
      simp only [ediam_cantorInterval, Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul,
        Nat.cast_pow, Nat.cast_ofNat, hrpow]
      rw [← mul_pow, one_div, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_pow]
    simp_rw [hterm]
    rw [liminf_const]

/-! ### Bernoulli product measure and lower Hausdorff measure bound -/

private noncomputable def bernoulliBool : Measure Bool :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac false + (1 / 2 : ℝ≥0∞) • Measure.dirac true

private instance : IsProbabilityMeasure bernoulliBool where
  measure_univ := by
    simp only [bernoulliBool, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
      measure_univ, smul_eq_mul, mul_one, one_div]
    exact ENNReal.inv_two_add_inv_two

private lemma bernoulliBool_singleton (b : Bool) : bernoulliBool {b} = 1 / 2 := by
  cases b <;> simp [bernoulliBool]

private noncomputable def cantorProdMeasure : Measure (ℕ → Bool) :=
  Measure.infinitePi (fun _ : ℕ ↦ bernoulliBool)

private noncomputable def cantorEmbed (y : ℕ → Bool) : ℝ :=
  (cantorSetHomeomorphNatToBool.symm y : ℝ)

private lemma measurable_cantorEmbed : Measurable cantorEmbed :=
  (continuous_subtype_val.comp cantorSetHomeomorphNatToBool.symm.continuous).measurable

private lemma cantorEmbed_mem_cantorSet (y : ℕ → Bool) : cantorEmbed y ∈ cantorSet :=
  (cantorSetHomeomorphNatToBool.symm y).2

private lemma cantorEmbed_eq_ofDigits (y : ℕ → Bool) :
    cantorEmbed y = Real.ofDigits (fun i ↦ cond (y i) (2 : Fin 3) 0) :=
  rfl

private lemma cantorEmbed_succ (y : ℕ → Bool) :
    cantorEmbed y = cantorBranch (y 0) (cantorEmbed (fun i ↦ y (i + 1))) := by
  rw [cantorEmbed_eq_ofDigits, Real.ofDigits_eq_sum_add_ofDigits _ 1, Finset.range_one,
    Finset.sum_singleton, Real.ofDigitsTerm, pow_one, cantorEmbed_eq_ofDigits]
  cases h0 : y 0 <;> simp [cantorBranch] <;> ring

private def prefixBool (n : ℕ) (y : ℕ → Bool) : Fin n → Bool :=
  fun i ↦ y i

private lemma cantorEmbed_eq_cantorMap : ∀ (n : ℕ) (y : ℕ → Bool),
    cantorEmbed y = cantorMap (prefixBool n y) (cantorEmbed (fun i ↦ y (i + n)))
  | 0, y => by simp [cantorMap]
  | n + 1, y => by
    rw [cantorEmbed_succ, cantorEmbed_eq_cantorMap n (fun i ↦ y (i + 1))]
    simp only [cantorMap, prefixBool]
    congr 1

private lemma cantorEmbed_mem_cantorInterval (n : ℕ) (y : ℕ → Bool) :
    cantorEmbed y ∈ cantorInterval (prefixBool n y) := by
  rw [cantorEmbed_eq_cantorMap n y]
  exact ⟨_, cantorSet_subset_unitInterval (cantorEmbed_mem_cantorSet _), rfl⟩

private lemma cantorInterval_sep : ∀ {n : ℕ} {w₁ w₂ : Fin n → Bool}, w₁ ≠ w₂ →
    ∀ x₁ ∈ cantorInterval w₁, ∀ x₂ ∈ cantorInterval w₂, ((3 : ℝ)⁻¹) ^ n ≤ |x₁ - x₂|
  | 0, w₁, w₂, hne, _, _, _, _ => absurd (Subsingleton.elim w₁ w₂) hne
  | n + 1, w₁, w₂, hne, x₁, hx₁, x₂, hx₂ => by
    simp only [cantorInterval, cantorMap, mem_image] at hx₁ hx₂
    obtain ⟨u₁, hu₁, rfl⟩ := hx₁
    obtain ⟨u₂, hu₂, rfl⟩ := hx₂
    have hu₁' : cantorMap (Fin.tail w₁) u₁ ∈ Icc 0 1 :=
      cantorInterval_subset_Icc (Fin.tail w₁) ⟨u₁, hu₁, rfl⟩
    have hu₂' : cantorMap (Fin.tail w₂) u₂ ∈ Icc 0 1 :=
      cantorInterval_subset_Icc (Fin.tail w₂) ⟨u₂, hu₂, rfl⟩
    by_cases h0 : w₁ 0 = w₂ 0
    · have htail : Fin.tail w₁ ≠ Fin.tail w₂ := by
        intro heq
        apply hne
        ext i
        cases i using Fin.cases with
        | zero => exact h0
        | succ j => exact congrFun heq j
      have ih := cantorInterval_sep htail _ ⟨u₁, hu₁, rfl⟩ _ ⟨u₂, hu₂, rfl⟩
      rw [h0]
      have habs : |cantorBranch (w₂ 0) (cantorMap (Fin.tail w₁) u₁) -
          cantorBranch (w₂ 0) (cantorMap (Fin.tail w₂) u₂)| =
          |cantorMap (Fin.tail w₁) u₁ - cantorMap (Fin.tail w₂) u₂| / 3 := by
        cases w₂ 0 <;> simp only [cantorBranch, Bool.false_eq_true, ↓reduceIte]
        · rw [← sub_div, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
        · have hsub : (2 + cantorMap (Fin.tail w₁) u₁) / 3 -
              (2 + cantorMap (Fin.tail w₂) u₂) / 3 =
              (cantorMap (Fin.tail w₁) u₁ - cantorMap (Fin.tail w₂) u₂) / 3 := by ring
          rw [hsub, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
      rw [habs, pow_succ]
      linarith
    · have hpow_le : ((3 : ℝ)⁻¹) ^ (n + 1) ≤ 1 / 3 := by
        calc
          ((3 : ℝ)⁻¹) ^ (n + 1) ≤ ((3 : ℝ)⁻¹) ^ 1 :=
            pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_add_left 1 n)
          _ = 1 / 3 := by norm_num
      cases h1 : w₁ 0 <;> cases h2 : w₂ 0 <;> simp_all only [ne_eq, not_true_eq_false]
      · simp only [cantorBranch, Bool.false_eq_true, ↓reduceIte]
        have hlt : cantorMap (Fin.tail w₁) u₁ / 3 ≤ 1 / 3 := by linarith [hu₁'.2]
        have hgt : 2 / 3 ≤ (2 + cantorMap (Fin.tail w₂) u₂) / 3 := by linarith [hu₂'.1]
        rw [abs_of_nonpos (by linarith)]
        linarith
      · simp only [cantorBranch, Bool.false_eq_true, ↓reduceIte]
        have hgt : 2 / 3 ≤ (2 + cantorMap (Fin.tail w₁) u₁) / 3 := by linarith [hu₁'.1]
        have hlt : cantorMap (Fin.tail w₂) u₂ / 3 ≤ 1 / 3 := by linarith [hu₂'.2]
        rw [abs_of_nonneg (by linarith)]
        linarith

private lemma cantorInterval_disjoint {n : ℕ} {w₁ w₂ : Fin n → Bool} (hne : w₁ ≠ w₂) :
    Disjoint (cantorInterval w₁) (cantorInterval w₂) := by
  rw [disjoint_left]
  intro x hx₁ hx₂
  have hsep := cantorInterval_sep hne x hx₁ x hx₂
  rw [sub_self, abs_zero] at hsep
  have hpos : (0 : ℝ) < ((3 : ℝ)⁻¹) ^ n := by positivity
  linarith

private lemma preimage_cantorInterval {n : ℕ} (w : Fin n → Bool) :
    cantorEmbed ⁻¹' cantorInterval w =
      (Finset.range n : Set ℕ).pi (fun i ↦ if hi : i < n then {w ⟨i, hi⟩} else univ) := by
  ext y
  simp only [mem_preimage, Set.mem_pi, Finset.mem_coe, Finset.mem_range]
  constructor
  · intro hy i hi
    rw [dite_eq_left hi]
    have hmem := cantorEmbed_mem_cantorInterval n y
    have heq : prefixBool n y = w := by
      by_contra hne
      exact disjoint_left.mp (cantorInterval_disjoint hne) hmem hy
    exact congrFun heq ⟨i, hi⟩
  · intro hpi
    have heq : prefixBool n y = w := by
      ext ⟨i, hi⟩
      have h1 := hpi i hi
      rw [dite_eq_left hi] at h1
      exact h1
    rw [← heq]
    exact cantorEmbed_mem_cantorInterval n y

private noncomputable def cantorMeasure : Measure ℝ :=
  cantorProdMeasure.map cantorEmbed

private lemma cantorMeasure_cantorInterval {n : ℕ} (w : Fin n → Bool) :
    cantorMeasure (cantorInterval w) = (1 / 2 : ℝ≥0∞) ^ n := by
  rw [cantorMeasure, Measure.map_apply measurable_cantorEmbed (measurableSet_cantorInterval w),
    preimage_cantorInterval, cantorProdMeasure, Measure.infinitePi_pi]
  · have hprod : ∀ i ∈ Finset.range n,
        bernoulliBool (if hi : i < n then {w ⟨i, hi⟩} else univ) = 1 / 2 := by
      intro i hi
      rw [dite_eq_left (Finset.mem_range.mp hi)]
      exact bernoulliBool_singleton _
    rw [Finset.prod_congr rfl hprod, Finset.prod_const, Finset.card_range]
  · intro i hi
    rw [dite_eq_left (Finset.mem_range.mp hi)]
    exact measurableSet_singleton _

private lemma cantorMeasure_compl_cantorSet : cantorMeasure (univ \ cantorSet) = 0 := by
  rw [cantorMeasure, Measure.map_apply measurable_cantorEmbed
    (MeasurableSet.univ.diff isClosed_cantorSet.measurableSet)]
  have hempty : cantorEmbed ⁻¹' (univ \ cantorSet) = ∅ := by
    ext y
    simp [cantorEmbed_mem_cantorSet y]
  rw [hempty, measure_empty]

private lemma cantorMeasure_eq_inter_cantorSet (S : Set ℝ) :
    cantorMeasure S = cantorMeasure (S ∩ cantorSet) := by
  have h1 : S ⊆ (S ∩ cantorSet) ∪ (univ \ cantorSet) := by
    intro x hx
    by_cases hxC : x ∈ cantorSet
    · exact Or.inl ⟨hx, hxC⟩
    · exact Or.inr ⟨trivial, hxC⟩
  refine le_antisymm ?_ (measure_mono inter_subset_left)
  calc
    cantorMeasure S ≤ cantorMeasure ((S ∩ cantorSet) ∪ (univ \ cantorSet)) := measure_mono h1
    _ ≤ cantorMeasure (S ∩ cantorSet) + cantorMeasure (univ \ cantorSet) := measure_union_le _ _
    _ = cantorMeasure (S ∩ cantorSet) := by rw [cantorMeasure_compl_cantorSet, add_zero]

private lemma abs_three_sep_contra {x₁ x₂ x₃ δ : ℝ} (hδ : 0 < δ)
    (hs12 : δ ≤ |x₁ - x₂|) (hs13 : δ ≤ |x₁ - x₃|) (hs23 : δ ≤ |x₂ - x₃|)
    (hd12 : |x₁ - x₂| ≤ δ) (hd13 : |x₁ - x₃| ≤ δ) (hd23 : |x₂ - x₃| ≤ δ) : False := by
  have he12 : x₁ - x₂ = δ ∨ x₁ - x₂ = -δ := abs_eq hδ.le |>.mp (le_antisymm hd12 hs12)
  have he23 : x₂ - x₃ = δ ∨ x₂ - x₃ = -δ := abs_eq hδ.le |>.mp (le_antisymm hd23 hs23)
  rcases he12 with h12 | h12 <;> rcases he23 with h23 | h23
  · have h13 : x₁ - x₃ = 2 * δ := by linarith
    rw [h13, abs_of_pos (by linarith)] at hd13
    linarith
  · have h13 : x₁ - x₃ = 0 := by linarith
    rw [h13, abs_zero] at hs13
    linarith
  · have h13 : x₁ - x₃ = 0 := by linarith
    rw [h13, abs_zero] at hs13
    linarith
  · have h13 : x₁ - x₃ = -(2 * δ) := by linarith
    rw [h13, abs_neg, abs_of_pos (by linarith)] at hd13
    linarith

private lemma cantorMeasure_le_two_mul_pow {S : Set ℝ} {n : ℕ}
    (hdiam : Metric.ediam S ≤ ((3 : ℝ≥0∞)⁻¹) ^ n) :
    cantorMeasure S ≤ 2 * (1 / 2 : ℝ≥0∞) ^ n := by
  classical
  rw [cantorMeasure_eq_inter_cantorSet]
  let W : Finset (Fin n → Bool) :=
    Finset.univ.filter (fun w ↦ (S ∩ cantorInterval w).Nonempty)
  have hsub : S ∩ cantorSet ⊆ ⋃ w ∈ W, cantorInterval w := by
    intro x ⟨hxS, hxC⟩
    have hxpre : x ∈ preCantorSet n := mem_iInter.mp hxC n
    rw [preCantorSet_eq_iUnion_cantorInterval] at hxpre
    obtain ⟨w, hw⟩ := mem_iUnion.mp hxpre
    exact mem_biUnion (Finset.mem_filter.mpr ⟨Finset.mem_univ w, ⟨x, hxS, hw⟩⟩) hw
  have hcard : W.card ≤ 2 := by
    by_contra! hgt
    obtain ⟨w₁, hw₁, w₂, hw₂, w₃, hw₃, h12, h13, h23⟩ := Finset.two_lt_card.mp hgt
    simp only [W, Finset.mem_filter, Finset.mem_univ, true_and] at hw₁ hw₂ hw₃
    obtain ⟨x₁, hx₁S, hx₁I⟩ := hw₁
    obtain ⟨x₂, hx₂S, hx₂I⟩ := hw₂
    obtain ⟨x₃, hx₃S, hx₃I⟩ := hw₃
    have hdist_le : ∀ a ∈ S, ∀ b ∈ S, |a - b| ≤ ((3 : ℝ)⁻¹) ^ n := by
      intro a ha b hb
      have he : edist a b ≤ ((3 : ℝ≥0∞)⁻¹) ^ n :=
        (Metric.edist_le_ediam_of_mem ha hb).trans hdiam
      rw [edist_dist, Real.dist_eq] at he
      have hr : ((3 : ℝ≥0∞)⁻¹) ^ n = ENNReal.ofReal (((3 : ℝ)⁻¹) ^ n) := by
        rw [ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_inv_of_pos (by norm_num),
          ENNReal.ofReal_ofNat]
      rw [hr] at he
      exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp he
    exact abs_three_sep_contra (by positivity)
      (cantorInterval_sep h12 x₁ hx₁I x₂ hx₂I)
      (cantorInterval_sep h13 x₁ hx₁I x₃ hx₃I)
      (cantorInterval_sep h23 x₂ hx₂I x₃ hx₃I)
      (hdist_le x₁ hx₁S x₂ hx₂S)
      (hdist_le x₁ hx₁S x₃ hx₃S)
      (hdist_le x₂ hx₂S x₃ hx₃S)
  calc
    cantorMeasure (S ∩ cantorSet) ≤ cantorMeasure (⋃ w ∈ W, cantorInterval w) :=
      measure_mono hsub
    _ ≤ ∑ w ∈ W, cantorMeasure (cantorInterval w) := measure_biUnion_finset_le _ _
    _ = ∑ _w ∈ W, (1 / 2 : ℝ≥0∞) ^ n := by
      refine Finset.sum_congr rfl fun w _ ↦ cantorMeasure_cantorInterval w
    _ = (W.card : ℝ≥0∞) * (1 / 2 : ℝ≥0∞) ^ n := by simp
    _ ≤ 2 * (1 / 2 : ℝ≥0∞) ^ n := by gcongr; exact_mod_cast hcard

private lemma cantorMeasure_le_four_mul_hausdorffMeasure :
    cantorMeasure ≤ (4 : ℝ≥0∞) • μH[cantorDim] := by
  have hle : (4 : ℝ≥0∞)⁻¹ • cantorMeasure ≤ μH[cantorDim] := by
    refine Measure.le_hausdorffMeasure cantorDim ((4 : ℝ≥0∞)⁻¹ • cantorMeasure) 1 zero_lt_one
      fun S hS1 ↦ ?_
    simp only [smul_apply, smul_eq_mul]
    rcases eq_or_ne (Metric.ediam S) 0 with hd0 | hdne
    · have h0 : cantorMeasure S = 0 := by
        refine le_antisymm ?_ zero_le
        refine ge_of_tendsto' (x := atTop) (f := fun n : ℕ ↦ 2 * (1 / 2 : ℝ≥0∞) ^ n) ?_ fun n ↦ ?_
        · rw [show (0 : ℝ≥0∞) = 2 * 0 by simp]
          exact ENNReal.Tendsto.const_mul
            (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num))
            (Or.inr ENNReal.ofNat_ne_top)
        · exact cantorMeasure_le_two_mul_pow (by rw [hd0]; exact zero_le)
      rw [h0, mul_zero]
      exact zero_le
    · have hd_lt_top : Metric.ediam S < ⊤ := lt_of_le_of_lt hS1 ENNReal.one_lt_top
      set d : ℝ := (Metric.ediam S).toReal
      have hd_pos : 0 < d := ENNReal.toReal_pos hdne hd_lt_top.ne
      have hd_le_one : d ≤ 1 := by
        simpa [d] using ENNReal.toReal_mono ENNReal.one_ne_top hS1
      have hexists : ∃ k : ℕ, ((3 : ℝ)⁻¹) ^ k < d :=
        exists_pow_lt_of_lt_one hd_pos (by norm_num)
      classical
      let m : ℕ := Nat.find hexists
      have hm_lt : ((3 : ℝ)⁻¹) ^ m < d := Nat.find_spec hexists
      have hm_pos : 1 ≤ m := by
        by_contra! hm0
        have hm_eq : m = 0 := by omega
        rw [hm_eq, pow_zero] at hm_lt
        linarith
      let n : ℕ := m - 1
      have hn_succ : n + 1 = m := Nat.sub_add_cancel hm_pos
      have hn_lt : n < m := Nat.sub_lt hm_pos zero_lt_one
      have hle_pow : d ≤ ((3 : ℝ)⁻¹) ^ n := not_lt.mp (Nat.find_min hexists hn_lt)
      have hdiam_le : Metric.ediam S ≤ ((3 : ℝ≥0∞)⁻¹) ^ n := by
        rw [← ENNReal.ofReal_toReal hd_lt_top.ne]
        have hr : ((3 : ℝ≥0∞)⁻¹) ^ n = ENNReal.ofReal (((3 : ℝ)⁻¹) ^ n) := by
          rw [ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_inv_of_pos (by norm_num),
            ENNReal.ofReal_ofNat]
        rw [hr]
        exact ENNReal.ofReal_le_ofReal hle_pow
      have hmeas_le : cantorMeasure S ≤ 2 * (1 / 2 : ℝ≥0∞) ^ n :=
        cantorMeasure_le_two_mul_pow hdiam_le
      have hpow_dim : (1 / 2 : ℝ≥0∞) ^ (n + 1) ≤ Metric.ediam S ^ cantorDim := by
        have h1 : (((3 : ℝ)⁻¹) ^ (n + 1)) ^ cantorDim ≤ d ^ cantorDim :=
          Real.rpow_le_rpow (by positivity) (hn_succ.symm ▸ hm_lt.le) cantorDim_pos.le
        have h2 : (((3 : ℝ)⁻¹) ^ (n + 1)) ^ cantorDim = (1 / 2 : ℝ) ^ (n + 1) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), mul_comm,
            Real.rpow_mul (by norm_num), inv_three_rpow_cantorDim, Real.rpow_natCast]
        rw [h2] at h1
        have h3 := ENNReal.ofReal_le_ofReal h1
        rw [ENNReal.ofReal_pow (by norm_num),
          ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2),
          ENNReal.ofReal_one, ENNReal.ofReal_ofNat,
          ← ENNReal.ofReal_rpow_of_pos hd_pos, ENNReal.ofReal_toReal hd_lt_top.ne] at h3
        exact h3
      have hhalf : (1 / 2 : ℝ≥0∞) ^ n = 2 * (1 / 2 : ℝ≥0∞) ^ (n + 1) := by
        rw [pow_succ']
        have h2 : (2 : ℝ≥0∞) * (1 / 2 : ℝ≥0∞) = 1 := by
          rw [one_div, ENNReal.mul_inv_cancel (by norm_num) (by norm_num)]
        rw [← mul_assoc, h2, one_mul]
      calc
        (4 : ℝ≥0∞)⁻¹ * cantorMeasure S ≤ (4 : ℝ≥0∞)⁻¹ * (2 * (1 / 2 : ℝ≥0∞) ^ n) := by gcongr
        _ = (4 : ℝ≥0∞)⁻¹ * (2 * (2 * (1 / 2 : ℝ≥0∞) ^ (n + 1))) := by rw [hhalf]
        _ = (1 / 2 : ℝ≥0∞) ^ (n + 1) := by
          have h4 : (4 : ℝ≥0∞)⁻¹ * (2 * 2) = 1 := by
            rw [show (2 : ℝ≥0∞) * 2 = 4 by norm_num,
              ENNReal.inv_mul_cancel (by norm_num) (by norm_num)]
          calc
            (4 : ℝ≥0∞)⁻¹ * (2 * (2 * (1 / 2 : ℝ≥0∞) ^ (n + 1))) =
                ((4 : ℝ≥0∞)⁻¹ * (2 * 2)) * (1 / 2 : ℝ≥0∞) ^ (n + 1) := by ring
            _ = (1 / 2 : ℝ≥0∞) ^ (n + 1) := by rw [h4, one_mul]
        _ ≤ Metric.ediam S ^ cantorDim := hpow_dim
  intro S
  have hS := hle S
  simp only [smul_apply, smul_eq_mul] at hS ⊢
  calc
    cantorMeasure S = 4 * ((4 : ℝ≥0∞)⁻¹ * cantorMeasure S) := by
      rw [← mul_assoc, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]
    _ ≤ 4 * μH[cantorDim] S := by gcongr

/-- Every open neighborhood of every point of `cantorSet` has strictly positive
$\mathcal{H}^\alpha$-measure at $\alpha = \log 2 / \log 3$. -/
theorem hausdorffMeasure_cantorSet_nhd_pos :
    ∀ t ∈ cantorSet, ∀ r > 0, 0 < μH[cantorDim] (Ioo (t - r) (t + r) ∩ (cantorSet ∩ Icc 0 1)) := by
  intro t ht r hr
  let y : ℕ → Bool := cantorSetHomeomorphNatToBool ⟨t, ht⟩
  have hy_eq : cantorEmbed y = t := by
    simp [cantorEmbed, y]
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hr (by norm_num : (3 : ℝ)⁻¹ < 1)
  let w : Fin N → Bool := prefixBool N y
  have ht_mem : t ∈ cantorInterval w := by
    rw [← hy_eq]
    exact cantorEmbed_mem_cantorInterval N y
  have hsub : cantorInterval w ∩ cantorSet ⊆ Ioo (t - r) (t + r) ∩ (cantorSet ∩ Icc 0 1) := by
    intro z ⟨hzI, hzC⟩
    have hzI' := hzI
    have htI' := ht_mem
    rw [cantorInterval_eq_Icc] at hzI' htI'
    refine ⟨⟨by linarith [hzI'.1, htI'.2], by linarith [hzI'.2, htI'.1]⟩,
      ⟨hzC, cantorSet_subset_unitInterval hzC⟩⟩
  have hmeas_pos : 0 < cantorMeasure (cantorInterval w ∩ cantorSet) := by
    have heq : cantorMeasure (cantorInterval w ∩ cantorSet) = cantorMeasure (cantorInterval w) :=
      (cantorMeasure_eq_inter_cantorSet (cantorInterval w)).symm
    rw [heq, cantorMeasure_cantorInterval]
    exact ENNReal.pow_pos (by norm_num) N
  have hle : cantorMeasure (cantorInterval w ∩ cantorSet) ≤
      4 * μH[cantorDim] (Ioo (t - r) (t + r) ∩ (cantorSet ∩ Icc 0 1)) := by
    calc
      cantorMeasure (cantorInterval w ∩ cantorSet) ≤
          4 * μH[cantorDim] (cantorInterval w ∩ cantorSet) :=
        cantorMeasure_le_four_mul_hausdorffMeasure _
      _ ≤ 4 * μH[cantorDim] (Ioo (t - r) (t + r) ∩ (cantorSet ∩ Icc 0 1)) := by
        gcongr
  by_contra! hzero
  rw [nonpos_iff_eq_zero] at hzero
  rw [hzero, mul_zero] at hle
  exact (not_le_of_gt hmeas_pos) hle

/-! ### $\alpha$-perfectness and positivity of the Cantor staircase function -/

/-- The classical ternary Cantor set is $\alpha$-perfect on $[0, 1]$ at
$\alpha = \log 2 / \log 3$. -/
theorem isAlphaPerfectOn_cantorSet : IsAlphaPerfectOn cantorSet cantorDim 0 1 where
  alpha_pos := cantorDim_pos
  alpha_le_one := cantorDim_le_one
  isCompact_inter := by
    rw [inter_eq_left.mpr cantorSet_subset_unitInterval]
    exact isCompact_cantorSet
  nonempty_inter := ⟨0, zero_mem_cantorSet, by norm_num, by norm_num⟩
  measure_ne_top := by
    rw [inter_eq_left.mpr cantorSet_subset_unitInterval]
    exact ne_top_of_le_ne_top ENNReal.one_ne_top hausdorffMeasure_cantorSet_le_one
  measure_nhd_pos := fun t ht r hr ↦ hausdorffMeasure_cantorSet_nhd_pos t ht.1 r hr

/-- The Hausdorff dimension of the classical ternary Cantor set equals $\log 2 / \log 3$. -/
theorem dimH_cantorSet : dimH cantorSet = ENNReal.ofReal cantorDim := by
  simpa [inter_eq_left.mpr cantorSet_subset_unitInterval] using
    isAlphaPerfectOn_cantorSet.dimH_inter

/-- On $C \cap (0, 1]$, the Cantor staircase function $S_C^\alpha(t)$ anchored at $0$ is strictly
positive. -/
theorem staircase_cantorSet_pos_of_mem_Ioc {t : ℝ} (ht : t ∈ cantorSet ∩ Ioc 0 1) :
    0 < staircase cantorSet cantorDim 0 t := by
  rw [staircase_of_le cantorSet cantorDim ht.2.1.le]
  have hnhd : 0 < μH[cantorDim] (Ioo (0 - t) (0 + t) ∩ (cantorSet ∩ Icc 0 1)) :=
    hausdorffMeasure_cantorSet_nhd_pos 0 zero_mem_cantorSet t ht.2.1
  have hsub : Ioo (0 - t) (0 + t) ∩ (cantorSet ∩ Icc 0 1) ⊆ cantorSet ∩ Icc 0 t := by
    intro z ⟨hzIoo, hzC, hzIcc⟩
    exact ⟨hzC, hzIcc.1, by linarith [hzIoo.2]⟩
  have hmeas_pos : 0 < μH[cantorDim] (cantorSet ∩ Icc 0 t) :=
    lt_of_lt_of_le hnhd (measure_mono hsub)
  have hmeas_ne_top : μH[cantorDim] (cantorSet ∩ Icc 0 t) ≠ ⊤ :=
    isAlphaPerfectOn_cantorSet.measure_inter_subset_ne_top (Icc_subset_Icc_right ht.2.2)
  exact mul_pos isAlphaPerfectOn_cantorSet.gamma_pos (ENNReal.toReal_pos hmeas_pos.ne' hmeas_ne_top)

private lemma one_mem_preCantorSet (n : ℕ) : (1 : ℝ) ∈ preCantorSet n := by
  induction n with
  | zero => simp [preCantorSet]
  | succ n ih => exact Or.inr ⟨1, ih, by norm_num⟩

private lemma one_mem_cantorSet : (1 : ℝ) ∈ cantorSet :=
  Set.mem_iInter.mpr one_mem_preCantorSet

private lemma cantorSet_subset_thirds : cantorSet ⊆ Icc 0 (1 / 3) ∪ Icc (2 / 3) 1 := by
  intro x hx
  have hx1 : x ∈ preCantorSet 1 := Set.mem_iInter.mp hx 1
  simp only [preCantorSet_succ, preCantorSet_zero, Set.mem_union, Set.mem_image,
    Set.mem_Icc] at hx1 ⊢
  rcases hx1 with ⟨u, ⟨hu0, hu1⟩, rfl⟩ | ⟨u, ⟨hu0, hu1⟩, rfl⟩
  · left; exact ⟨by linarith, by linarith⟩
  · right; exact ⟨by linarith, by linarith⟩

/-- Discontinuous step function
$H(t) = \mathbf{1}_{C \cap [2/3, 1]}(t) + 2\,\mathbf{1}_{[0, 1] \setminus C}(t)$
demonstrating that Proposition 2.3 requires continuity of the primitive difference on $[a, b]$. -/
noncomputable def cantorStepCounterexample (t : ℝ) : ℝ :=
  (cantorSet ∩ Icc (2 / 3) 1).indicator (fun _ ↦ (1 : ℝ)) t +
    (Icc 0 1 \ cantorSet).indicator (fun _ ↦ (2 : ℝ)) t

theorem cantorStepCounterexample_def (t : ℝ) :
    cantorStepCounterexample t =
      (cantorSet ∩ Icc (2 / 3) 1).indicator (fun _ ↦ (1 : ℝ)) t +
        (Icc 0 1 \ cantorSet).indicator (fun _ ↦ (2 : ℝ)) t := by rfl

private lemma cantorStepCounterexample_of_mem_left {t : ℝ}
    (htC : t ∈ cantorSet) (htle : t ≤ 1 / 3) : cantorStepCounterexample t = 0 := by
  have h1 : t ∉ cantorSet ∩ Icc (2 / 3) 1 := fun h ↦ by linarith [h.2.1]
  have h2 : t ∉ Icc 0 1 \ cantorSet := fun h ↦ h.2 htC
  rw [cantorStepCounterexample_def, indicator_of_notMem h1, indicator_of_notMem h2, add_zero]

private lemma cantorStepCounterexample_of_mem_right {t : ℝ}
    (htC : t ∈ cantorSet) (htIcc : t ∈ Icc (2 / 3) 1) : cantorStepCounterexample t = 1 := by
  have h1 : t ∈ cantorSet ∩ Icc (2 / 3) 1 := ⟨htC, htIcc⟩
  have h2 : t ∉ Icc 0 1 \ cantorSet := fun h ↦ h.2 htC
  rw [cantorStepCounterexample_def, indicator_of_mem h1, indicator_of_notMem h2, add_zero]

private lemma cantorStepCounterexample_of_notMem {t : ℝ}
    (htIcc : t ∈ Icc 0 1) (htC : t ∉ cantorSet) : cantorStepCounterexample t = 2 := by
  have h1 : t ∉ cantorSet ∩ Icc (2 / 3) 1 := fun h ↦ htC h.1
  have h2 : t ∈ Icc 0 1 \ cantorSet := ⟨htIcc, htC⟩
  rw [cantorStepCounterexample_def, indicator_of_notMem h1, indicator_of_mem h2, zero_add]

/-- Compiling counterexample for Section 2, Proposition 2.3 without continuity: on the ternary
Cantor set $C \subset [0, 1]$, $\Psi = \mathrm{cantorStepCounterexample}$ and $\Phi = 0$ are
fractal-primitives of $0$ with $\mathrm{Sch}(\Psi - \Phi) \subseteq C \cap [0, 1]$, yet
$\Psi - \Phi$ is non-constant on $C \cap [0, 1]$. -/
theorem proposition2_3_discontinuous_counterexample :
    IsFractalPrimitive cantorSet cantorDim 0 0 1 (fun _ ↦ 0) cantorStepCounterexample ∧
      IsFractalPrimitive cantorSet cantorDim 0 0 1 (fun _ ↦ 0) (fun _ ↦ 0) ∧
      setOfChange 0 1 (fun t ↦ cantorStepCounterexample t - 0) ⊆ cantorSet ∩ Icc 0 1 ∧
      ¬ ∃ c : ℝ, ∀ t ∈ cantorSet ∩ Icc 0 1, cantorStepCounterexample t = 0 + c := by
  have hH_deriv :
      ∀ t : ℝ, HasFractalDerivAt cantorSet cantorDim 0 0 1 cantorStepCounterexample t 0 := by
    intro t
    by_cases ht : t ∈ cantorSet ∩ Icc 0 1
    · rw [hasFractalDerivAt_of_mem ht, FractalCurveCalculus.hasFDerivCurveAt_iff]
      intro ε hε
      refine ⟨1 / 3, by norm_num, fun y hy _ hdist ↦ ?_⟩
      rcases cantorSet_subset_thirds ht.1 with htL | htR
      · have hHt : cantorStepCounterexample t = 0 :=
          cantorStepCounterexample_of_mem_left ht.1 htL.2
        have hyL : y ≤ 1 / 3 := by
          rcases cantorSet_subset_thirds hy.1 with hyL | hyR
          · exact hyL.2
          · exfalso
            have habs := abs_lt.mp hdist
            linarith [htL.2, hyR.1, habs.1]
        have hHy : cantorStepCounterexample y = 0 :=
          cantorStepCounterexample_of_mem_left hy.1 hyL
        rw [hHy, hHt, sub_self, smul_zero, sub_self, norm_zero]
        exact hε
      · have hHt : cantorStepCounterexample t = 1 :=
          cantorStepCounterexample_of_mem_right ht.1 htR
        have hyR : y ∈ Icc (2 / 3) 1 := by
          rcases cantorSet_subset_thirds hy.1 with hyL | hyR
          · exfalso
            have habs := abs_lt.mp hdist
            linarith [htR.1, hyL.2, habs.2]
          · exact hyR
        have hHy : cantorStepCounterexample y = 1 :=
          cantorStepCounterexample_of_mem_right hy.1 hyR
        rw [hHy, hHt, sub_self, smul_zero, sub_self, norm_zero]
        exact hε
    · exact (hasFractalDerivAt_of_notMem ht).mpr rfl
  rw [isFractalPrimitive_def, isFractalPrimitive_def,
    isFractalDerivableOn_def, isFractalDerivableOn_def]
  have hp0 : (0 : ℝ) ∈ Icc 0 1 := ⟨le_rfl, zero_le_one⟩
  refine ⟨⟨fun t _ ↦ ⟨0, hH_deriv t⟩, fun t _ ↦ ?_⟩,
    ⟨fun t _ ↦ ⟨0, hasFractalDerivAt_const cantorSet cantorDim 0 0 1 0 t⟩, fun t _ ↦ ?_⟩,
    ?_, ?_⟩
  · rw [(hH_deriv t).fractalDeriv_eq isAlphaPerfectOn_cantorSet hp0]
    by_cases ht : t ∈ cantorSet ∩ Icc 0 1
    · rw [indicator_of_mem ht]
    · rw [indicator_of_notMem ht]
  · rw [fractalDeriv_const isAlphaPerfectOn_cantorSet hp0]
    by_cases ht : t ∈ cantorSet ∩ Icc 0 1
    · rw [indicator_of_mem ht]
    · rw [indicator_of_notMem ht]
  · intro t ht
    rw [mem_setOfChange_iff] at ht
    refine ⟨?_, ht.1⟩
    by_contra htC
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp isClosed_cantorSet.isOpen_compl t htC
    obtain ⟨y₁, hy₁, y₂, hy₂, hne⟩ := ht.2 δ hδ
    have hy₁C : y₁ ∉ cantorSet := hball (by
      rw [Metric.mem_ball, Real.dist_eq]
      exact abs_lt.mpr ⟨by linarith [hy₁.1.1], by linarith [hy₁.1.2]⟩)
    have hy₂C : y₂ ∉ cantorSet := hball (by
      rw [Metric.mem_ball, Real.dist_eq]
      exact abs_lt.mpr ⟨by linarith [hy₂.1.1], by linarith [hy₂.1.2]⟩)
    have hval1 : cantorStepCounterexample y₁ = 2 :=
      cantorStepCounterexample_of_notMem hy₁.2 hy₁C
    have hval2 : cantorStepCounterexample y₂ = 2 :=
      cantorStepCounterexample_of_notMem hy₂.2 hy₂C
    exact hne (by simp [hval1, hval2])
  · rintro ⟨c, hc⟩
    have h0 := hc 0 ⟨zero_mem_cantorSet, le_rfl, zero_le_one⟩
    have h1 := hc 1 ⟨one_mem_cantorSet, zero_le_one, le_rfl⟩
    rw [cantorStepCounterexample_of_mem_left zero_mem_cantorSet (by norm_num)] at h0
    rw [cantorStepCounterexample_of_mem_right one_mem_cantorSet ⟨by norm_num, le_rfl⟩] at h1
    linarith

end Papers.arxiv_2511_00036
