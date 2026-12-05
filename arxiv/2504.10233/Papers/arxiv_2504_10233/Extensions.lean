module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pinhuan Wang, Chengying Huan, Zhibin Wang,
   Chen Tian, Yuede Ji, Hang Liu, "Bingo: Radix-based Bias Factorization for Random Walk on
   Dynamic Graphs", arXiv:2504.10233, https://arxiv.org/abs/2504.10233, DOI:
   https://doi.org/10.1145/3689031.3717456. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2504_10233.Correctness
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Basic.ENNReal.BigOperators
import Mathlib.Basic.ENNReal.Inv
import Mathlib.Basic.ENNReal.Real
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Floating-Point Biases, Adaptive Group Representation, and Arbitrary Radix Bases

This module formalizes the three algorithmic extensions of Bingo from Wang et al.,
*Bingo: Radix-based Bias Factorization for Random Walk on Dynamic Graphs* (`arXiv:2504.10233`),
Sections 4.3, 4.4, 5.1, and 8.2:

## Main definitions

* `Papers.arxiv_2504_10233.fpIntPart`, `Papers.arxiv_2504_10233.fpDecPart`,
  `Papers.arxiv_2504_10233.fpIntWeight`, `Papers.arxiv_2504_10233.fpDecWeight`,
  `Papers.arxiv_2504_10233.fpBingoPMF`: floating-point bias amortization by scaling factor
  `λ > 0`, integer/decimal decomposition, and hybrid hierarchical sampling
  (Section 4.3, `main.tex:420-432`).
* `Papers.arxiv_2504_10233.GroupKind` and `Papers.arxiv_2504_10233.classifyGroup`:
  four-way adaptive group representation (Dense, One-element, Sparse, Regular)
  (Section 5.1, Eq. (9), `main.tex:505-518`).
* `Papers.arxiv_2504_10233.radixDigit`, `Papers.arxiv_2504_10233.radixSubgroup`,
  `Papers.arxiv_2504_10233.radixSubgroupWeight`, `Papers.arxiv_2504_10233.radixGroupWeight`,
  `Papers.arxiv_2504_10233.arbitraryRadixBingoPMF`, `Papers.arxiv_2504_10233.radixWidth`:
  three-level hierarchical sampling for arbitrary radix bases `b ≥ 2`
  (Section 8.2, `main.tex:956-975`).

## Main results

* `Papers.arxiv_2504_10233.fpBingoPMF_eq_targetNNRealPMF`: floating-point Bingo preserves
  the exact transition distribution `targetNNRealPMF w hpos` for every scaling factor `λ > 0`.
* `Papers.arxiv_2504_10233.fpExpectedIntraTrials_lt_two` and
  `Papers.arxiv_2504_10233.fp_ratio_lt_inv_card_of_scale_ge`: whenever
  `W_D / (W_I + W_D) < 1 / d` (achieved by any `λ ≥ d^2 / ∑_i w_i`), expected intra-group
  sampling trials are strictly less than `2`, establishing `O(1)` sampling complexity
  (`main.tex:445`).
* `Papers.arxiv_2504_10233.classifyGroup_conditions_disjoint`: pairwise disjointness and
  exhaustiveness of Eq. (9) whenever `β ≤ α` and `100 ≤ α · d`.
* `Papers.arxiv_2504_10233.denseGroupRejectionPMF_eq_intraGroupPMF`,
  `Papers.arxiv_2504_10233.denseGroup_rejectionRate_lt`,
  `Papers.arxiv_2504_10233.denseGroup_expectedTrials_lt`, and
  `Papers.arxiv_2504_10233.oneElementGroup_pure_eq_intraGroupPMF`: exactness and constant-time
  bounds of dense-group rejection sampling (`< 1 - α%` rejection rate, `< 100 / α` expected
  trials) and one-element groups (`main.tex:521-534`).
* `Papers.arxiv_2504_10233.arbitraryRadixBingoPMF_eq_targetPMF`,
  `Papers.arxiv_2504_10233.arbitraryRadixBingoPMF_base2_eq_bingoPMF`, and
  `Papers.arxiv_2504_10233.radixWidth_antitone`: exactness for all radix bases `b ≥ 2`,
  reduction to binary Bingo at `b = 2`, and monotone group-count reduction for larger bases
  (`main.tex:970-975`).
* `Papers.arxiv_2504_10233.fpExample_witness` and
  `Papers.arxiv_2504_10233.base4Example_witness`: concrete non-degenerate ground witnesses
  matching Figure 7 (`main.tex:430, 445`) and Section 8.2 (`main.tex:970-972`).
-/

public section

namespace Papers.arxiv_2504_10233

open Finset
open scoped ENNReal NNReal

/-! ### Floating-Point Bias Factorization (Sections 4.3 and 4.4, `main.tex:413-446`) -/

/-- Integer part `⌊λ · w_i⌋` of scaled nonnegative real bias `λ · w_i` (`main.tex:421`). -/
noncomputable def fpIntPart {ι : Type*} (scale : ℝ≥0) (w : ι → ℝ≥0) (i : ι) : ℕ :=
  Nat.floor ((scale * w i : ℝ≥0) : ℝ)

/-- Decimal (fractional) part `λ · w_i - ⌊λ · w_i⌋ ∈ [0, 1)` of scaled bias `λ · w_i`
(`main.tex:421`). -/
noncomputable def fpDecPart {ι : Type*} (scale : ℝ≥0) (w : ι → ℝ≥0) (i : ι) : ℝ≥0 :=
  scale * w i - (fpIntPart scale w i : ℝ≥0)

/-- The integer part never exceeds the scaled bias: `⌊λ · w_i⌋ ≤ λ · w_i`. -/
theorem fpIntPart_le {ι : Type*} (scale : ℝ≥0) (w : ι → ℝ≥0) (i : ι) :
    (fpIntPart scale w i : ℝ≥0) ≤ scale * w i := by
  exact_mod_cast Nat.floor_le (NNReal.coe_nonneg (scale * w i))

/-- Exact integer/decimal decomposition: `⌊λ · w_i⌋ + {λ · w_i} = λ · w_i`. -/
theorem fpIntPart_add_fpDecPart {ι : Type*} (scale : ℝ≥0) (w : ι → ℝ≥0) (i : ι) :
    (fpIntPart scale w i : ℝ≥0) + fpDecPart scale w i = scale * w i :=
  add_tsub_cancel_of_le (fpIntPart_le scale w i)

/-- Every decimal part lies strictly in `[0, 1)`. -/
theorem fpDecPart_lt_one {ι : Type*} (scale : ℝ≥0) (w : ι → ℝ≥0) (i : ι) :
    (fpDecPart scale w i : ℝ) < 1 := by
  have hle := fpIntPart_le scale w i
  have hlt : ((scale * w i : ℝ≥0) : ℝ) < (fpIntPart scale w i : ℝ) + 1 :=
    Nat.lt_floor_add_one ((scale * w i : ℝ≥0) : ℝ)
  have hsub :
      (fpDecPart scale w i : ℝ) = ((scale * w i : ℝ≥0) : ℝ) - (fpIntPart scale w i : ℝ) := by
    rw [fpDecPart, NNReal.coe_sub hle, NNReal.coe_natCast]
  linarith

/-- Sum `W_I = ∑_i ⌊λ · w_i⌋` of integer-part biases (`main.tex:445`). -/
noncomputable def fpIntWeight {ι : Type*} [Fintype ι] (scale : ℝ≥0) (w : ι → ℝ≥0) : ℝ≥0 :=
  ∑ i, (fpIntPart scale w i : ℝ≥0)

/-- Sum `W_D = ∑_i {λ · w_i}` of decimal-part biases (`main.tex:445`). -/
noncomputable def fpDecWeight {ι : Type*} [Fintype ι] (scale : ℝ≥0) (w : ι → ℝ≥0) : ℝ≥0 :=
  ∑ i, fpDecPart scale w i

/-- Conservation of total scaled bias: `W_I + W_D = λ · ∑_i w_i`. -/
theorem fpIntWeight_add_fpDecWeight {ι : Type*} [Fintype ι] (scale : ℝ≥0) (w : ι → ℝ≥0) :
    fpIntWeight scale w + fpDecWeight scale w = scale * ∑ i, w i := by
  rw [fpIntWeight, fpDecWeight, ← Finset.sum_add_distrib, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ fpIntPart_add_fpDecPart scale w i

/-- Total decimal bias is strictly smaller than the vertex degree `d` when `d > 0`. -/
theorem fpDecWeight_lt_card {ι : Type*} [Fintype ι] [Nonempty ι] (scale : ℝ≥0) (w : ι → ℝ≥0) :
    (fpDecWeight scale w : ℝ) < (Fintype.card ι : ℝ) := by
  rw [fpDecWeight, NNReal.coe_sum]
  calc ∑ i : ι, (fpDecPart scale w i : ℝ)
      < ∑ _i : ι, (1 : ℝ) :=
        Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ ↦ fpDecPart_lt_one scale w i
    _ = (Fintype.card ι : ℝ) := by simp

/-- Inter-group weight vector for floating-point Bingo over `Option (Fin K)`:
`some k` carries binary integer group weight `W(p_k)` and `none` carries decimal weight `W_D`. -/
noncomputable def fpGroupWeight {ι : Type*} [Fintype ι] (scale : ℝ≥0) (w : ι → ℝ≥0) (K : ℕ) :
    Option (Fin K) → ℝ≥0
  | some k => (groupWeight (fpIntPart scale w) k.val : ℝ≥0)
  | none => fpDecWeight scale w

/-- Total inter-group weight across all `K` integer groups and the decimal group equals
`λ · ∑_i w_i`. -/
theorem sum_fpGroupWeight_eq {ι : Type*} [Fintype ι] (scale : ℝ≥0) (w : ι → ℝ≥0) (K : ℕ)
    (hbound : ∀ i, fpIntPart scale w i < 2 ^ K) :
    ∑ g : Option (Fin K), fpGroupWeight scale w K g = scale * ∑ i, w i := by
  rw [Fintype.sum_option]
  change fpDecWeight scale w + ∑ k : Fin K, (groupWeight (fpIntPart scale w) k.val : ℝ≥0) =
    scale * ∑ i, w i
  have hsumI :
      ∑ k : Fin K, (groupWeight (fpIntPart scale w) k.val : ℝ≥0) = fpIntWeight scale w := by
    rw [fpIntWeight, ← Nat.cast_sum, sum_groupWeight_eq_sum (fpIntPart scale w) K hbound,
      Nat.cast_sum]
  rw [hsumI, add_comm, fpIntWeight_add_fpDecWeight]

/-- Floating-point Bingo hierarchical sampling distribution (`main.tex:420-432`):
Stage (i) picks either an integer radix group `some k` (weight `W(p_k)`) or the decimal group
`none` (weight `W_D`); Stage (ii) performs uniform sampling inside integer groups and weighted
sampling (ITS / rejection) inside the decimal group. -/
noncomputable def fpBingoPMF {ι : Type*} [Fintype ι] (scale : ℝ≥0) (hscale : 0 < scale)
    (w : ι → ℝ≥0) (K : ℕ) (hbound : ∀ i, fpIntPart scale w i < 2 ^ K)
    (hpos : 0 < ∑ j, w j) : PMF ι :=
  have htot : 0 < ∑ g : Option (Fin K), fpGroupWeight scale w K g := by
    rw [sum_fpGroupWeight_eq scale w K hbound]
    exact mul_pos hscale hpos
  (targetNNRealPMF (fpGroupWeight scale w K) htot).bindOnSupport fun g hg ↦
    match g, hg with
    | some k, hk =>
      have hgw : 0 < groupWeight (fpIntPart scale w) k.val := by
        rw [mem_support_targetNNRealPMF_iff, fpGroupWeight] at hk
        exact Nat.pos_of_ne_zero (by exact_mod_cast hk)
      intraGroupPMF (fpIntPart scale w) k.val ((groupWeight_pos_iff _ _).mp hgw)
    | none, hdec =>
      have hDpos : 0 < ∑ j, fpDecPart scale w j := by
        rw [mem_support_targetNNRealPMF_iff] at hdec
        exact pos_iff_ne_zero.mpr hdec
      targetNNRealPMF (fpDecPart scale w) hDpos

/-- **Exactness of Floating-Point Bingo** (`main.tex:420-432`): for every positive scaling
factor `λ > 0`, floating-point Bingo produces the exact target distribution
`targetNNRealPMF w hpos`. -/
theorem fpBingoPMF_eq_targetNNRealPMF {ι : Type*} [Fintype ι] (scale : ℝ≥0) (hscale : 0 < scale)
    (w : ι → ℝ≥0) (K : ℕ) (hbound : ∀ i, fpIntPart scale w i < 2 ^ K)
    (hpos : 0 < ∑ j, w j) :
    fpBingoPMF scale hscale w K hbound hpos = targetNNRealPMF w hpos := by
  have htot : 0 < ∑ g : Option (Fin K), fpGroupWeight scale w K g := by
    rw [sum_fpGroupWeight_eq scale w K hbound]
    exact mul_pos hscale hpos
  have hsum_eq : ∑ g : Option (Fin K), fpGroupWeight scale w K g = scale * ∑ j, w j :=
    sum_fpGroupWeight_eq scale w K hbound
  rw [← targetNNRealPMF_scale w hpos hscale]
  ext i
  rw [fpBingoPMF, PMF.bindOnSupport_apply, tsum_fintype, Fintype.sum_option]
  conv_rhs => rw [targetNNRealPMF_apply]
  have hdenom : (∑ j, scale * w j : ℝ≥0) = scale * ∑ j, w j := (Finset.mul_sum _ _ _).symm
  rw [hdenom]
  have hdec_term :
      targetNNRealPMF (fpGroupWeight scale w K) htot none *
          (if h : targetNNRealPMF (fpGroupWeight scale w K) htot none = 0 then 0
            else
              (targetNNRealPMF (fpDecPart scale w) (by
                have hsupp : none ∈ (targetNNRealPMF (fpGroupWeight scale w K) htot).support :=
                  (PMF.mem_support_iff _ _).mpr h
                rw [mem_support_targetNNRealPMF_iff] at hsupp
                exact pos_iff_ne_zero.mpr hsupp)) i) =
        (fpDecPart scale w i : ℝ≥0∞) / ((scale * ∑ j, w j : ℝ≥0) : ℝ≥0∞) := by
    by_cases hD : fpDecWeight scale w = 0
    · have h0 : targetNNRealPMF (fpGroupWeight scale w K) htot none = 0 := by
        rw [targetNNRealPMF_apply, fpGroupWeight, hD, ENNReal.coe_zero, ENNReal.zero_div]
      have hFi0 : fpDecPart scale w i = 0 := by
        have hle : fpDecPart scale w i ≤ fpDecWeight scale w :=
          Finset.single_le_sum (f := fun j ↦ fpDecPart scale w j)
            (fun _ _ ↦ zero_le) (Finset.mem_univ i)
        exact le_antisymm (hD ▸ hle) zero_le
      rw [dite_eq_left h0, mul_zero, hFi0, ENNReal.coe_zero, ENNReal.zero_div]
    · have hne0 : targetNNRealPMF (fpGroupWeight scale w K) htot none ≠ 0 :=
        (PMF.mem_support_iff _ _).mp ((mem_support_targetNNRealPMF_iff _ _ none).mpr hD)
      rw [dite_eq_right hne0]
      have h1 :
          targetNNRealPMF (fpGroupWeight scale w K) htot none =
            (fpDecWeight scale w : ℝ≥0∞) / ((scale * ∑ j, w j : ℝ≥0) : ℝ≥0∞) := by
        rw [targetNNRealPMF_apply, fpGroupWeight, hsum_eq]
      conv_lhs => arg 1; rw [h1]
      rw [targetNNRealPMF_apply]
      have hD0 : (fpDecWeight scale w : ℝ≥0∞) ≠ 0 := by exact_mod_cast hD
      have hDtop : (fpDecWeight scale w : ℝ≥0∞) ≠ ⊤ := ENNReal.coe_ne_top
      change ((fpDecWeight scale w : ℝ≥0∞) / ((scale * ∑ j, w j : ℝ≥0) : ℝ≥0∞)) *
          ((fpDecPart scale w i : ℝ≥0∞) / (fpDecWeight scale w : ℝ≥0∞)) = _
      rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv]
      calc (fpDecWeight scale w : ℝ≥0∞) * ((scale * ∑ j, w j : ℝ≥0) : ℝ≥0∞)⁻¹ *
            ((fpDecPart scale w i : ℝ≥0∞) * (fpDecWeight scale w : ℝ≥0∞)⁻¹)
          = ((fpDecWeight scale w : ℝ≥0∞) * (fpDecWeight scale w : ℝ≥0∞)⁻¹) *
            ((fpDecPart scale w i : ℝ≥0∞) * ((scale * ∑ j, w j : ℝ≥0) : ℝ≥0∞)⁻¹) := by ring
        _ = 1 * ((fpDecPart scale w i : ℝ≥0∞) * ((scale * ∑ j, w j : ℝ≥0) : ℝ≥0∞)⁻¹) := by
            rw [ENNReal.mul_inv_cancel hD0 hDtop]
        _ = (fpDecPart scale w i : ℝ≥0∞) * ((scale * ∑ j, w j : ℝ≥0) : ℝ≥0∞)⁻¹ := one_mul _
  have hint_term :
      ∀ k : Fin K,
        targetNNRealPMF (fpGroupWeight scale w K) htot (some k) *
            (if h : targetNNRealPMF (fpGroupWeight scale w K) htot (some k) = 0 then 0
              else
                intraGroupPMF (fpIntPart scale w) k.val (by
                  have hsupp :
                      some k ∈ (targetNNRealPMF (fpGroupWeight scale w K) htot).support :=
                    (PMF.mem_support_iff _ _).mpr h
                  rw [mem_support_targetNNRealPMF_iff, fpGroupWeight] at hsupp
                  exact (groupWeight_pos_iff _ _).mp
                    (Nat.pos_of_ne_zero (by exact_mod_cast hsupp))) i) =
          (((fpIntPart scale w i &&& 2 ^ k.val : ℕ) : ℝ≥0∞)) /
            ((scale * ∑ j, w j : ℝ≥0) : ℝ≥0∞) := by
    intro k
    by_cases hgw : groupWeight (fpIntPart scale w) k.val = 0
    · have h0 : targetNNRealPMF (fpGroupWeight scale w K) htot (some k) = 0 := by
        rw [targetNNRealPMF_apply, fpGroupWeight, hgw, Nat.cast_zero, ENNReal.coe_zero,
          ENNReal.zero_div]
      have hwi0 : fpIntPart scale w i &&& 2 ^ k.val = 0 := by
        have hle : fpIntPart scale w i &&& 2 ^ k.val ≤ groupWeight (fpIntPart scale w) k.val := by
          rw [groupWeight_eq_sum]
          exact Finset.single_le_sum (f := fun j ↦ fpIntPart scale w j &&& 2 ^ k.val)
            (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
        omega
      rw [dite_eq_left h0, mul_zero, hwi0, Nat.cast_zero, ENNReal.zero_div]
    · have hne0 : targetNNRealPMF (fpGroupWeight scale w K) htot (some k) ≠ 0 := by
        refine (PMF.mem_support_iff _ _).mp ((mem_support_targetNNRealPMF_iff _ _ (some k)).mpr ?_)
        rw [fpGroupWeight]
        exact_mod_cast hgw
      rw [dite_eq_right hne0, intraGroupPMF_apply_eq_bitand_div]
      have h1 :
          targetNNRealPMF (fpGroupWeight scale w K) htot (some k) =
            (groupWeight (fpIntPart scale w) k.val : ℝ≥0∞) /
              ((scale * ∑ j, w j : ℝ≥0) : ℝ≥0∞) := by
        rw [targetNNRealPMF_apply, fpGroupWeight, hsum_eq, ENNReal.coe_natCast]
      conv_lhs => arg 1; rw [h1]
      have hW0 : (groupWeight (fpIntPart scale w) k.val : ℝ≥0∞) ≠ 0 := by exact_mod_cast hgw
      have hWtop : (groupWeight (fpIntPart scale w) k.val : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
      rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv]
      calc (groupWeight (fpIntPart scale w) k.val : ℝ≥0∞) *
              ((scale * ∑ j, w j : ℝ≥0) : ℝ≥0∞)⁻¹ *
            (((fpIntPart scale w i &&& 2 ^ k.val : ℕ) : ℝ≥0∞) *
              (groupWeight (fpIntPart scale w) k.val : ℝ≥0∞)⁻¹)
          = ((groupWeight (fpIntPart scale w) k.val : ℝ≥0∞) *
              (groupWeight (fpIntPart scale w) k.val : ℝ≥0∞)⁻¹) *
            (((fpIntPart scale w i &&& 2 ^ k.val : ℕ) : ℝ≥0∞) *
              ((scale * ∑ j, w j : ℝ≥0) : ℝ≥0∞)⁻¹) := by ring
        _ = 1 * (((fpIntPart scale w i &&& 2 ^ k.val : ℕ) : ℝ≥0∞) *
              ((scale * ∑ j, w j : ℝ≥0) : ℝ≥0∞)⁻¹) := by
            rw [ENNReal.mul_inv_cancel hW0 hWtop]
        _ = ((fpIntPart scale w i &&& 2 ^ k.val : ℕ) : ℝ≥0∞) *
              ((scale * ∑ j, w j : ℝ≥0) : ℝ≥0∞)⁻¹ := one_mul _
  rw [hdec_term]
  simp_rw [hint_term, div_eq_mul_inv]
  rw [← Finset.sum_mul, ← Nat.cast_sum, sum_fin_land_two_pow_eq (fpIntPart scale w i) K (hbound i),
    ← add_mul]
  congr 1
  rw [add_comm, ← ENNReal.coe_natCast, ← ENNReal.coe_add, fpIntPart_add_fpDecPart]

/-- **Floating-Point Constant-Time Complexity Theorem** (`main.tex:445`):
for any `d > 0` neighbors with nonnegative biases `w : Fin d → ℝ≥0` and scaling factor `scale`,
whenever `W_D > 0` and `W_D / (W_I + W_D) < 1 / d`, the expected number of intra-group sampling
trials `(W_D / (W_I + W_D)) · (d · max_i F_i / W_D) + W_I / (W_I + W_D)` is strictly less than `2`
(`O(1)`), where `F_i = fpDecPart scale w i`, `W_I = fpIntWeight scale w`, and
`W_D = fpDecWeight scale w`. -/
theorem fpExpectedIntraTrials_lt_two {d : ℕ} (hd : 0 < d) (scale : ℝ≥0) (w : Fin d → ℝ≥0)
    (hWD : 0 < fpDecWeight scale w)
    (hratio : (fpDecWeight scale w : ℝ) /
        ((fpIntWeight scale w : ℝ) + (fpDecWeight scale w : ℝ)) < 1 / (d : ℝ)) :
    ((fpDecWeight scale w : ℝ) / ((fpIntWeight scale w : ℝ) + (fpDecWeight scale w : ℝ))) *
      ((d : ℝ) * ((Finset.univ.sup (fun i ↦ fpDecPart scale w i) : ℝ≥0) : ℝ) /
        (fpDecWeight scale w : ℝ)) +
      (fpIntWeight scale w : ℝ) / ((fpIntWeight scale w : ℝ) + (fpDecWeight scale w : ℝ)) < 2 := by
  set W_I : ℝ := (fpIntWeight scale w : ℝ)
  set W_D : ℝ := (fpDecWeight scale w : ℝ)
  set M : ℝ := ((Finset.univ.sup (fun i ↦ fpDecPart scale w i) : ℝ≥0) : ℝ)
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hWI : 0 ≤ W_I := NNReal.coe_nonneg _
  have hWD_pos : 0 < W_D := by exact_mod_cast hWD
  have hM : M ≤ W_D := by
    have hM_nn : Finset.univ.sup (fun i ↦ fpDecPart scale w i) ≤ fpDecWeight scale w := by
      rw [fpDecWeight]
      exact Finset.sup_le fun i _ ↦
        Finset.single_le_sum (fun _ _ ↦ zero_le) (Finset.mem_univ i)
    exact NNReal.coe_le_coe.mpr hM_nn
  have hsum_pos : 0 < W_I + W_D := by linarith
  have hterm1 : (W_D / (W_I + W_D)) * ((d : ℝ) * M / W_D) < 1 := by
    have hcancel : (W_D / (W_I + W_D)) * ((d : ℝ) * M / W_D) = (d : ℝ) * M / (W_I + W_D) := by
      field_simp [hWD_pos.ne', hsum_pos.ne']
    rw [hcancel]
    have hle : (d : ℝ) * M / (W_I + W_D) ≤ (d : ℝ) * W_D / (W_I + W_D) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hM hd_pos.le) hsum_pos.le
    have hlt1 : (d : ℝ) * W_D / (W_I + W_D) < 1 := by
      have hmul := mul_lt_mul_of_pos_left hratio hd_pos
      have h1 : (d : ℝ) * (1 / (d : ℝ)) = 1 := mul_one_div_cancel hd_pos.ne'
      have h2 : (d : ℝ) * (W_D / (W_I + W_D)) = (d : ℝ) * W_D / (W_I + W_D) := by ring
      linarith
    exact lt_of_le_of_lt hle hlt1
  have hterm2 : W_I / (W_I + W_D) ≤ 1 := by
    rw [div_le_one hsum_pos]
    linarith
  linarith

/-- Corollary covering the paper's literal complexity expression at `main.tex:445` with
`M_w = max_i w_i`: whenever `0 < scale`, `0 < ∑_i w_i`, and `W_D / (W_I + W_D) < 1 / d`,
`(W_D / (W_I + W_D)) · (d · max_i w_i / ∑_i w_i) + W_I / (W_I + W_D) < 2`. -/
theorem fpExpectedIntraTrials_origBias_lt_two {d : ℕ} (hd : 0 < d) (scale : ℝ≥0)
    (hscale : 0 < scale) (w : Fin d → ℝ≥0) (hpos : 0 < ∑ j, w j)
    (hratio : (fpDecWeight scale w : ℝ) /
        ((fpIntWeight scale w : ℝ) + (fpDecWeight scale w : ℝ)) < 1 / (d : ℝ)) :
    ((fpDecWeight scale w : ℝ) / ((fpIntWeight scale w : ℝ) + (fpDecWeight scale w : ℝ))) *
      ((d : ℝ) * ((Finset.univ.sup w : ℝ≥0) : ℝ) / ∑ j, (w j : ℝ)) +
      (fpIntWeight scale w : ℝ) / ((fpIntWeight scale w : ℝ) + (fpDecWeight scale w : ℝ)) < 2 := by
  set W_I : ℝ := (fpIntWeight scale w : ℝ)
  set W_D : ℝ := (fpDecWeight scale w : ℝ)
  set M_w : ℝ := ((Finset.univ.sup w : ℝ≥0) : ℝ)
  set S : ℝ := ∑ j, (w j : ℝ)
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hWD : 0 ≤ W_D := NNReal.coe_nonneg _
  have hS : 0 < S := by simpa [S, NNReal.coe_sum] using NNReal.coe_pos.mpr hpos
  have hsum_eq : W_I + W_D = (scale : ℝ) * S := by
    have h := congrArg NNReal.toReal (fpIntWeight_add_fpDecWeight scale w)
    simpa [W_I, W_D, S, NNReal.coe_add, NNReal.coe_mul, NNReal.coe_sum] using h
  have hsum_pos : 0 < W_I + W_D := by
    rw [hsum_eq]
    have hsc : (0 : ℝ) < (scale : ℝ) := by exact_mod_cast hscale
    exact mul_pos hsc hS
  have hM : M_w ≤ S := by
    have hM_nn : Finset.univ.sup w ≤ ∑ j, w j :=
      Finset.sup_le fun i _ ↦ Finset.single_le_sum (fun _ _ ↦ zero_le) (Finset.mem_univ i)
    simpa [M_w, S, NNReal.coe_sum] using NNReal.coe_le_coe.mpr hM_nn
  have hfrac_le : (d : ℝ) * M_w / S ≤ (d : ℝ) := by
    rw [div_le_iff₀ hS]
    exact mul_le_mul_of_nonneg_left hM hd_pos.le
  have hterm1 : (W_D / (W_I + W_D)) * ((d : ℝ) * M_w / S) < 1 := by
    calc (W_D / (W_I + W_D)) * ((d : ℝ) * M_w / S)
        ≤ (W_D / (W_I + W_D)) * (d : ℝ) :=
          mul_le_mul_of_nonneg_left hfrac_le (div_nonneg hWD hsum_pos.le)
      _ < (1 / (d : ℝ)) * (d : ℝ) := mul_lt_mul_of_pos_right hratio hd_pos
      _ = 1 := one_div_mul_cancel hd_pos.ne'
  have hterm2 : W_I / (W_I + W_D) ≤ 1 := by
    rw [div_le_one hsum_pos]
    linarith
  linarith

/-- **Existence of an `O(1)` Scaling Factor `λ`** (`main.tex:445`): for any positive biases on
`d > 0` neighbors, every scaling factor `λ ≥ d^2 / ∑_i w_i` guarantees
`W_D / (W_I + W_D) < 1 / d`. -/
theorem fp_ratio_lt_inv_card_of_scale_ge {d : ℕ} (hd : 0 < d) (w : Fin d → ℝ≥0)
    (hpos : 0 < ∑ j, w j) {scale : ℝ≥0}
    (hscale : ((d : ℝ) ^ 2) / ∑ j, (w j : ℝ) ≤ (scale : ℝ)) :
    (fpDecWeight scale w : ℝ) / ((fpIntWeight scale w : ℝ) + (fpDecWeight scale w : ℝ)) <
      1 / (d : ℝ) := by
  have : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hS_pos : (0 : ℝ) < ∑ j, (w j : ℝ) := by exact_mod_cast hpos
  have hsum_eq : (fpIntWeight scale w : ℝ) + (fpDecWeight scale w : ℝ) =
      (scale : ℝ) * ∑ j, (w j : ℝ) := by
    have h := congrArg NNReal.toReal (fpIntWeight_add_fpDecWeight scale w)
    simpa [NNReal.coe_add, NNReal.coe_mul, NNReal.coe_sum] using h
  have hdenom_ge : (d : ℝ) ^ 2 ≤ (fpIntWeight scale w : ℝ) + (fpDecWeight scale w : ℝ) := by
    rw [hsum_eq]
    have hmul := mul_le_mul_of_nonneg_right hscale hS_pos.le
    rwa [div_mul_cancel₀ _ hS_pos.ne'] at hmul
  have hdenom_pos : 0 < (fpIntWeight scale w : ℝ) + (fpDecWeight scale w : ℝ) := by
    have : 0 < (d : ℝ) ^ 2 := by positivity
    linarith
  have hWD_lt : (fpDecWeight scale w : ℝ) < (d : ℝ) := by
    simpa [Fintype.card_fin] using fpDecWeight_lt_card scale w
  rw [div_lt_div_iff₀ hdenom_pos hd_pos]
  nlinarith

/-- End-to-end `O(1)` intra-group complexity from the scaling threshold `λ ≥ d^2 / ∑_i w_i`:
for any positive biases on `d > 0` neighbors with nontrivial decimal weight `0 < W_D`, every
scaling factor `λ ≥ d^2 / ∑_i w_i` yields expected intra-group trials `< 2` (`main.tex:445`). -/
theorem fpExpectedIntraTrials_lt_two_of_scale_ge {d : ℕ} (hd : 0 < d) (w : Fin d → ℝ≥0)
    (hpos : 0 < ∑ j, w j) {scale : ℝ≥0}
    (hscale : ((d : ℝ) ^ 2) / ∑ j, (w j : ℝ) ≤ (scale : ℝ))
    (hWD : 0 < fpDecWeight scale w) :
    ((fpDecWeight scale w : ℝ) / ((fpIntWeight scale w : ℝ) + (fpDecWeight scale w : ℝ))) *
      ((d : ℝ) * ((Finset.univ.sup (fun i ↦ fpDecPart scale w i) : ℝ≥0) : ℝ) /
        (fpDecWeight scale w : ℝ)) +
      (fpIntWeight scale w : ℝ) / ((fpIntWeight scale w : ℝ) + (fpDecWeight scale w : ℝ)) < 2 :=
  fpExpectedIntraTrials_lt_two hd scale w hWD
    (fp_ratio_lt_inv_card_of_scale_ge hd w hpos hscale)

/-- Concrete non-degenerate witness matching Figure 7 (`main.tex:430-431, 445`):
biases `[0.554, 0.726, 0.320]` with scaling factor `λ = 10` yield `W_I = 15`, `W_D = 1`,
and `W_D / (W_I + W_D) = 1 / 16 < 1 / 3`. -/
theorem fpExample_witness :
    let w : Fin 3 → ℝ≥0 := fun i ↦
      match i with
      | 0 => (554 : ℝ≥0) / 1000
      | 1 => (726 : ℝ≥0) / 1000
      | 2 => (320 : ℝ≥0) / 1000
    let scale : ℝ≥0 := 10
    fpIntPart scale w 0 = 5 ∧ fpIntPart scale w 1 = 7 ∧ fpIntPart scale w 2 = 3 ∧
    (fpIntWeight scale w : ℝ) = 15 ∧ (fpDecWeight scale w : ℝ) = 1 ∧
    (fpDecWeight scale w : ℝ) / ((fpIntWeight scale w : ℝ) + (fpDecWeight scale w : ℝ)) = 1 / 16 ∧
    (fpDecWeight scale w : ℝ) / ((fpIntWeight scale w : ℝ) + (fpDecWeight scale w : ℝ)) <
      1 / (3 : ℝ) := by
  intro w scale
  have h0 : fpIntPart scale w 0 = 5 := by
    rw [fpIntPart, Nat.floor_eq_iff (by positivity)]
    dsimp only [w, scale]
    push_cast
    norm_num
  have h1 : fpIntPart scale w 1 = 7 := by
    rw [fpIntPart, Nat.floor_eq_iff (by positivity)]
    dsimp only [w, scale]
    push_cast
    norm_num
  have h2 : fpIntPart scale w 2 = 3 := by
    rw [fpIntPart, Nat.floor_eq_iff (by positivity)]
    dsimp only [w, scale]
    push_cast
    norm_num
  have hWI : (fpIntWeight scale w : ℝ) = 15 := by
    rw [fpIntWeight, NNReal.coe_sum, Fin.sum_univ_three]
    simp only [NNReal.coe_natCast, h0, h1, h2]
    norm_num
  have hsum : (fpIntWeight scale w : ℝ) + (fpDecWeight scale w : ℝ) = 16 := by
    have h := congrArg NNReal.toReal (fpIntWeight_add_fpDecWeight scale w)
    rw [NNReal.coe_add, NNReal.coe_mul, NNReal.coe_sum, Fin.sum_univ_three] at h
    rw [h]
    dsimp only [w, scale]
    push_cast
    norm_num
  have hWD : (fpDecWeight scale w : ℝ) = 1 := by linarith
  refine ⟨h0, h1, h2, hWI, hWD, ?_, ?_⟩ <;>
  · rw [hWI, hWD]; norm_num

/-! ### Adaptive Group Representation (Section 5.1, Eq. (9), `main.tex:488-554`) -/

/-- The four adaptive radix-group representations in Bingo (`main.tex:505-515`, Eq. (9)). -/
inductive GroupKind where
  /-- Dense group (`|G_k| / d > α%`): no intra-group array or inverted index; uses rejection
  sampling on the original neighbor list (`main.tex:521-530`). -/
  | dense
  /-- One-element group (`|G_k| = 1`): stores only the unique neighbor (`main.tex:533-534`). -/
  | oneElement
  /-- Sparse group (`|G_k| / d < β%` and `|G_k| ≠ 1`): uses a compacted large-bias inverted index
  (`main.tex:546-552`). -/
  | sparse
  /-- Regular group (otherwise): stores full inverted index and compact group array
  (`main.tex:553`). -/
  | regular
  deriving DecidableEq

/-- Adaptive group classification following Eq. (9) (`main.tex:505-515`) with percentage
thresholds `α, β` (default `α = 40`, `β = 10`). -/
def classifyGroup (α β d gSize : ℕ) : GroupKind :=
  if α * d < 100 * gSize then .dense
  else if gSize = 1 then .oneElement
  else if 100 * gSize < β * d then .sparse
  else .regular

/-- Whenever `β ≤ α` and `100 ≤ α · d` (in particular `d ≥ 3` for the paper's default `α = 40`,
`β = 10`), the three explicit guards of Eq. (9) (`main.tex:509-511`) are pairwise mutually
exclusive. -/
theorem classifyGroup_conditions_disjoint {α β d gSize : ℕ} (hβα : β ≤ α) (hd : 100 ≤ α * d) :
    ¬ (α * d < 100 * gSize ∧ gSize = 1) ∧
    ¬ (α * d < 100 * gSize ∧ (100 * gSize < β * d ∧ gSize ≠ 1)) ∧
    ¬ (gSize = 1 ∧ (100 * gSize < β * d ∧ gSize ≠ 1)) := by
  have hβd : β * d ≤ α * d := Nat.mul_le_mul_right d hβα
  refine ⟨?_, ?_, ?_⟩ <;> omega

/-- Acceptance indicator for dense-group rejection sampling: accept neighbor `i` iff
`w_i ∧ 2^k ≠ 0` (`main.tex:527`). -/
noncomputable def denseGroupAccept {d : ℕ} (w : Fin d → ℕ) (k : ℕ) (i : Fin d) : ℝ≥0∞ :=
  if w i &&& 2 ^ k ≠ 0 then 1 else 0

/-- Per-round acceptance probability of dense-group rejection sampling equals `|G_k| / d`
(`main.tex:527`). -/
theorem denseGroup_acceptProb {d : ℕ} (hd : 0 < d) (w : Fin d → ℕ) (k : ℕ) :
    let _ : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd
    rejectionAcceptProb (Cslib.Probability.PMF.uniformOfFintype (Fin d))
      (denseGroupAccept w k) =
      ((radixGroup w k).card : ℝ≥0∞) / (d : ℝ≥0∞) := by
  intro _
  rw [rejectionAcceptProb_eq]
  simp_rw [Cslib.Probability.PMF.uniformOfFintype_apply, Fintype.card_fin, denseGroupAccept]
  have hterm :
      ∀ i : Fin d,
        (d : ℝ≥0∞)⁻¹ * (if w i &&& 2 ^ k ≠ 0 then (1 : ℝ≥0∞) else 0) =
          if i ∈ radixGroup w k then (d : ℝ≥0∞)⁻¹ else 0 := by
    intro i
    by_cases h : w i &&& 2 ^ k ≠ 0
    · simp [h, mem_radixGroup_iff]
    · simp [h, mem_radixGroup_iff]
  simp_rw [hterm]
  rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_const,
    nsmul_eq_mul, div_eq_mul_inv]

/-- **Exactness of Dense-Group Rejection Sampling** (`main.tex:527-530`): drawing uniformly from
all `d` neighbors and accepting iff `w_i ∧ 2^k ≠ 0` yields `intraGroupPMF w k hne`. -/
theorem denseGroupRejectionPMF_eq_intraGroupPMF {d : ℕ} (hd : 0 < d) (w : Fin d → ℕ) (k : ℕ)
    (hne : (radixGroup w k).Nonempty) :
    let _ : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd
    have hle : ∀ i, denseGroupAccept w k i ≤ 1 := fun i ↦ by
      rw [denseGroupAccept]; split_ifs <;> simp
    have hacc :
        rejectionAcceptProb (Cslib.Probability.PMF.uniformOfFintype (Fin d))
          (denseGroupAccept w k) ≠ 0 := by
      rw [denseGroup_acceptProb hd w k]
      exact ENNReal.div_ne_zero.mpr ⟨by exact_mod_cast hne.card_pos.ne', ENNReal.natCast_ne_top d⟩
    rejectionOutputPMF (Cslib.Probability.PMF.uniformOfFintype (Fin d))
      (denseGroupAccept w k) hle hacc = intraGroupPMF w k hne := by
  intro _ hle hacc
  ext i
  rw [rejectionOutputPMF_apply, denseGroup_acceptProb hd w k,
    Cslib.Probability.PMF.uniformOfFintype_apply, Fintype.card_fin, intraGroupPMF_apply,
    denseGroupAccept]
  have hd0 : (d : ℝ≥0∞) ≠ 0 := by exact_mod_cast hd.ne'
  have hdtop : (d : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top d
  have hG0 : ((radixGroup w k).card : ℝ≥0∞) ≠ 0 := by exact_mod_cast hne.card_pos.ne'
  have hGtop : ((radixGroup w k).card : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  by_cases hi : w i &&& 2 ^ k ≠ 0
  · rw [ite_eq_left hi, ite_eq_left hi, mul_one, div_eq_mul_inv, div_eq_mul_inv,
      ENNReal.mul_inv (Or.inl hG0) (Or.inl hGtop), inv_inv]
    calc (d : ℝ≥0∞)⁻¹ * (((radixGroup w k).card : ℝ≥0∞)⁻¹ * (d : ℝ≥0∞))
        = ((d : ℝ≥0∞)⁻¹ * (d : ℝ≥0∞)) * ((radixGroup w k).card : ℝ≥0∞)⁻¹ := by ring
      _ = 1 * ((radixGroup w k).card : ℝ≥0∞)⁻¹ := by rw [ENNReal.inv_mul_cancel hd0 hdtop]
      _ = ((radixGroup w k).card : ℝ≥0∞)⁻¹ := one_mul _
  · rw [ite_eq_right hi, ite_eq_right hi, mul_zero, ENNReal.zero_div]

/-- **Dense-Group Rejection Rate Bound** (`main.tex:527`): for a dense group
(`|G_k| / d > α%`), the rejection probability `1 - |G_k| / d` is strictly below `1 - α / 100`
(`< 60%` for the default `α = 40`). -/
theorem denseGroup_rejectionRate_lt {d α : ℕ} (hd : 0 < d) (w : Fin d → ℕ) (k : ℕ)
    (hdense : α * d < 100 * (radixGroup w k).card) :
    1 - ((radixGroup w k).card : ℝ) / (d : ℝ) < 1 - (α : ℝ) / 100 := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hlt : (α : ℝ) / 100 < ((radixGroup w k).card : ℝ) / (d : ℝ) := by
    rw [div_lt_div_iff₀ (by norm_num) hd_pos, mul_comm ((radixGroup w k).card : ℝ)]
    exact_mod_cast hdense
  linarith

/-- **Dense-Group Constant Expected Trials** (`main.tex:527`): for a dense group with threshold
`α > 0`, the expected number of rejection-sampling trials equals `d / |G_k| < 100 / α`
(`< 2.5` for `α = 40`). -/
theorem denseGroup_expectedTrials_lt {d α : ℕ} (hd : 0 < d) (hα : 0 < α) (w : Fin d → ℕ)
    (k : ℕ) (hdense : α * d < 100 * (radixGroup w k).card) :
    let p : ℝ := ((radixGroup w k).card : ℝ) / (d : ℝ)
    ∑' t : ℕ, ((t + 1 : ℕ) : ℝ) * (1 - p) ^ t * p = (d : ℝ) / ((radixGroup w k).card : ℝ) ∧
    (d : ℝ) / ((radixGroup w k).card : ℝ) < 100 / (α : ℝ) := by
  intro p
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hα_pos : (0 : ℝ) < (α : ℝ) := by exact_mod_cast hα
  have hG_pos : (0 : ℝ) < ((radixGroup w k).card : ℝ) := by
    have : 0 < (radixGroup w k).card := by
      have h1 : 0 < α * d := Nat.mul_pos hα hd
      omega
    exact_mod_cast this
  have hG_le : ((radixGroup w k).card : ℝ) ≤ (d : ℝ) := by
    have : (radixGroup w k).card ≤ d := by
      simpa using Finset.card_le_univ (radixGroup w k)
    exact_mod_cast this
  have hp0 : 0 < p := div_pos hG_pos hd_pos
  have hp1 : p ≤ 1 := (div_le_one hd_pos).mpr hG_le
  refine ⟨?_, ?_⟩
  · rw [geometric_expected_trials hp0 hp1]
    simp only [p, one_div, inv_div]
  · rw [div_lt_div_iff₀ hG_pos hα_pos]
    have hR : (α : ℝ) * (d : ℝ) < 100 * ((radixGroup w k).card : ℝ) := by exact_mod_cast hdense
    linarith

/-- **One-Element Group Exactness** (`main.tex:533-534`): when a radix group has cardinality `1`
with unique member `u`, deterministic selection `PMF.pure u` equals `intraGroupPMF w k hne`. -/
theorem oneElementGroup_pure_eq_intraGroupPMF {ι : Type*} [Fintype ι] (w : ι → ℕ) (k : ℕ)
    {u : ι} (hsingle : radixGroup w k = {u}) :
    have hne : (radixGroup w k).Nonempty := by rw [hsingle]; exact Finset.singleton_nonempty u
    PMF.pure u = intraGroupPMF w k hne := by
  intro hne
  ext i
  rw [PMF.pure_apply, intraGroupPMF_apply]
  have hcard : (radixGroup w k).card = 1 := by rw [hsingle, Finset.card_singleton]
  have hiff : w i &&& 2 ^ k ≠ 0 ↔ i = u := by
    rw [← mem_radixGroup_iff, hsingle, Finset.mem_singleton]
  by_cases hi : i = u
  · rw [ite_eq_left hi, ite_eq_left (hiff.mpr hi), hcard, Nat.cast_one, inv_one]
  · rw [ite_eq_right hi, ite_eq_right (fun h ↦ hi (hiff.mp h))]

/-- Compact large-bias neighbor list for a sparse group at radix level `k` (`main.tex:546-552`):
all neighbors whose bias is at least `2 ^ k`. -/
def largeBiasNeighbors {ι : Type*} [Fintype ι] (w : ι → ℕ) (k : ℕ) : Finset ι :=
  Finset.univ.filter fun i ↦ 2 ^ k ≤ w i

/-- Membership characterization of `largeBiasNeighbors`. -/
theorem mem_largeBiasNeighbors_iff {ι : Type*} [Fintype ι] (w : ι → ℕ) (k : ℕ) (i : ι) :
    i ∈ largeBiasNeighbors w k ↔ 2 ^ k ≤ w i := by
  simp [largeBiasNeighbors]

/-- **Sparse-Group Containment** (`main.tex:546-552`): every neighbor in `radixGroup w k` has bias
at least `2 ^ k`, so the compacted large-bias neighbor list `largeBiasNeighbors w k` contains all
members of `radixGroup w k`. -/
theorem radixGroup_subset_largeBiasNeighbors {ι : Type*} [Fintype ι] (w : ι → ℕ) (k : ℕ) :
    radixGroup w k ⊆ largeBiasNeighbors w k := by
  intro i hi
  rw [mem_radixGroup_iff] at hi
  rw [mem_largeBiasNeighbors_iff]
  have hEq : w i &&& 2 ^ k = 2 ^ k := by
    rw [nat_land_two_pow_eq_ite_ne_zero, ite_eq_left hi]
  calc 2 ^ k = w i &&& 2 ^ k := hEq.symm
    _ ≤ w i := Nat.and_le_left

/-- Monotonicity of large-bias neighbor lists: higher radix levels `k₂ ≥ k₁` have nested subsets
`largeBiasNeighbors w k₂ ⊆ largeBiasNeighbors w k₁`, so a single compacted list at threshold `2^k₁`
covers every higher sparse group. -/
theorem largeBiasNeighbors_anti {ι : Type*} [Fintype ι] (w : ι → ℕ) {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) :
    largeBiasNeighbors w k₂ ⊆ largeBiasNeighbors w k₁ := by
  intro i hi
  rw [mem_largeBiasNeighbors_iff] at hi ⊢
  exact le_trans (Nat.pow_le_pow_right (by omega) h) hi

/-- **Sparse-Group Space Reduction & Markov Bound** (`main.tex:546-552`): the compacted large-bias
inverted index has cardinality at most `|ι|` and satisfies
`2 ^ k · |largeBiasNeighbors w k| ≤ ∑ w_i`, explaining why high-power radix groups require
substantially smaller inverted indices. -/
theorem sparseGroup_index_space_le {ι : Type*} [Fintype ι] (w : ι → ℕ) (k : ℕ) :
    (largeBiasNeighbors w k).card ≤ Fintype.card ι ∧
      2 ^ k * (largeBiasNeighbors w k).card ≤ ∑ i, w i := by
  refine ⟨Finset.card_le_univ _, ?_⟩
  calc 2 ^ k * (largeBiasNeighbors w k).card
      = ∑ _ ∈ largeBiasNeighbors w k, 2 ^ k := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    _ ≤ ∑ i ∈ largeBiasNeighbors w k, w i := by
        refine Finset.sum_le_sum fun i hi ↦ (mem_largeBiasNeighbors_iff w k i).mp hi
    _ ≤ ∑ i ∈ Finset.univ, w i :=
        Finset.sum_le_sum_of_subset (Finset.subset_univ _)

/-! ### Bingo with Arbitrary Radix Bases `b ≥ 2` (Section 8.2, `main.tex:956-975`) -/

/-- Base-`b` digit `d_k(n) = ⌊n / b^k⌋ mod b` at radix position `k` (`main.tex:970-973`). -/
def radixDigit (b n k : ℕ) : ℕ := (n / b ^ k) % b

/-- Every base-`b` digit is strictly less than `b` when `b > 0`. -/
theorem radixDigit_lt {b : ℕ} (hb : 0 < b) (n k : ℕ) : radixDigit b n k < b :=
  Nat.mod_lt _ hb

/-- Summing `radixDigit b n k * b ^ k` over `k < K` recovers `n % b ^ K`. -/
theorem sum_radixDigit_mul_pow_eq_mod {b : ℕ} (hb : 2 ≤ b) (n K : ℕ) :
    ∑ k ∈ Finset.range K, radixDigit b n k * b ^ k = n % b ^ K := by
  induction K generalizing n with
  | zero => simp [Nat.mod_one]
  | succ K ih =>
    rw [Finset.sum_range_succ']
    have h0 : radixDigit b n 0 * b ^ 0 = n % b := by
      simp [radixDigit]
    have hshift :
        ∀ k, radixDigit b n (k + 1) * b ^ (k + 1) = b * (radixDigit b (n / b) k * b ^ k) := by
      intro k
      rw [radixDigit, radixDigit, pow_succ', ← Nat.div_div_eq_div_mul]
      ring
    simp_rw [hshift]
    rw [← Finset.mul_sum, ih (n / b), h0, pow_succ']
    have hb_pos : 0 < b := by omega
    have hlt : b * (n / b % b ^ K) + n % b < b * b ^ K := by
      have h1 : n / b % b ^ K < b ^ K := Nat.mod_lt _ (pow_pos hb_pos K)
      have h2 : n % b < b := Nat.mod_lt _ hb_pos
      have hmul : b * (n / b % b ^ K + 1) ≤ b * b ^ K := Nat.mul_le_mul_left b h1
      linarith
    have hdecomp : n = b * b ^ K * (n / b / b ^ K) + (b * (n / b % b ^ K) + n % b) := by
      have h1 : b * (n / b) + n % b = n := Nat.div_add_mod n b
      have h2 : b ^ K * (n / b / b ^ K) + n / b % b ^ K = n / b :=
        Nat.div_add_mod (n / b) (b ^ K)
      calc n = b * (n / b) + n % b := h1.symm
        _ = b * (b ^ K * (n / b / b ^ K) + n / b % b ^ K) + n % b := by rw [h2]
        _ = b * b ^ K * (n / b / b ^ K) + (b * (n / b % b ^ K) + n % b) := by ring
    conv_rhs => rw [hdecomp]
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]

/-- Base-`b` reconstruction over `Fin K`: for `n < b ^ K`,
`∑_{k < K} radixDigit b n k · b^k = n`. -/
theorem sum_fin_radixDigit_mul_pow_eq {b : ℕ} (hb : 2 ≤ b) (n K : ℕ) (hn : n < b ^ K) :
    ∑ k : Fin K, radixDigit b n k.val * b ^ k.val = n := by
  rw [Fin.sum_univ_eq_sum_range (fun k ↦ radixDigit b n k * b ^ k) K,
    sum_radixDigit_mul_pow_eq_mod hb n K, Nat.mod_eq_of_lt hn]

/-- Subgroup `G_{k, r}` of neighbors whose base-`b` digit at position `k` equals `r`
(`main.tex:972`, Figure 17(c)). -/
def radixSubgroup {ι : Type*} [Fintype ι] (b : ℕ) (w : ι → ℕ) (k r : ℕ) : Finset ι :=
  Finset.univ.filter (fun i ↦ radixDigit b (w i) k = r)

/-- Membership in `radixSubgroup b w k r`. -/
@[simp]
theorem mem_radixSubgroup_iff {ι : Type*} [Fintype ι] (b : ℕ) (w : ι → ℕ) (k r : ℕ) (i : ι) :
    i ∈ radixSubgroup b w k r ↔ radixDigit b (w i) k = r := by
  simp [radixSubgroup]

/-- Total weight of subgroup `(k, r)`: `|G_{k, r}| · r · b^k` (`main.tex:972`). -/
def radixSubgroupWeight {ι : Type*} [Fintype ι] (b : ℕ) (w : ι → ℕ) (k r : ℕ) : ℕ :=
  (radixSubgroup b w k r).card * r * b ^ k

/-- Total weight of radix group `k` in base `b`: `W_b(p_k) = ∑_i d_k(w_i) · b^k`. -/
def radixGroupWeight {ι : Type*} [Fintype ι] (b : ℕ) (w : ι → ℕ) (k : ℕ) : ℕ :=
  ∑ i, radixDigit b (w i) k * b ^ k

/-- Within radix group `k`, the group weight decomposes across the `b - 1` nonzero-digit
subgroups `r ∈ {1, ..., b - 1}` (`main.tex:972`, Figure 17(c)–(d)). -/
theorem radixGroupWeight_eq_sum_subgroups {ι : Type*} [Fintype ι] {b : ℕ} (hb : 2 ≤ b)
    (w : ι → ℕ) (k : ℕ) :
    radixGroupWeight b w k = ∑ r : Fin (b - 1), radixSubgroupWeight b w k (r.val + 1) := by
  have hb_pos : 0 < b := by omega
  rw [radixGroupWeight]
  have hinner :
      ∀ i : ι,
        radixDigit b (w i) k * b ^ k =
          ∑ r : Fin (b - 1),
            if radixDigit b (w i) k = r.val + 1 then (r.val + 1) * b ^ k else 0 := by
    intro i
    by_cases hd0 : radixDigit b (w i) k = 0
    · rw [hd0, zero_mul]
      symm
      refine Finset.sum_eq_zero fun r _ ↦ ?_
      simp
    · have hlt : radixDigit b (w i) k < b := radixDigit_lt hb_pos (w i) k
      let r0 : Fin (b - 1) := ⟨radixDigit b (w i) k - 1, by omega⟩
      have hr0_eq : r0.val + 1 = radixDigit b (w i) k := by simp [r0]; omega
      symm
      rw [Finset.sum_eq_single r0]
      · simp [hr0_eq]
      · intro r _ hne
        have hval_ne : radixDigit b (w i) k ≠ r.val + 1 := by
          intro heq
          apply hne
          apply Fin.ext
          simp only [r0]
          omega
        simp [hval_ne]
      · intro hnot; exact absurd (Finset.mem_univ r0) hnot
  simp_rw [hinner]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [radixSubgroupWeight, radixSubgroup, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul,
    mul_assoc]

/-- Summing all `K` radix group weights in base `b` preserves the total bias `∑_i w_i`. -/
theorem sum_radixGroupWeight_eq_sum {ι : Type*} [Fintype ι] {b : ℕ} (hb : 2 ≤ b)
    (w : ι → ℕ) (K : ℕ) (hbound : ∀ i, w i < b ^ K) :
    ∑ k : Fin K, radixGroupWeight b w k.val = ∑ i, w i := by
  simp_rw [radixGroupWeight]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ sum_fin_radixDigit_mul_pow_eq hb (w i) K (hbound i)

/-- Three-level hierarchical Bingo sampling for an arbitrary radix base `b ≥ 2`
(`main.tex:970-973`, Figure 17):
1. Inter-group sampling chooses radix position `k : Fin K` with weight `W_b(p_k)`.
2. Inter-subgroup sampling chooses nonzero digit `r : Fin (b - 1)` with weight
   `radixSubgroupWeight b w k (r + 1)`.
3. Intra-subgroup sampling draws a neighbor uniformly from `radixSubgroup b w k (r + 1)`. -/
noncomputable def arbitraryRadixBingoPMF {ι : Type*} [Fintype ι] (b : ℕ) (hb : 2 ≤ b)
    (w : ι → ℕ) (K : ℕ) (hbound : ∀ i, w i < b ^ K) (hpos : 0 < ∑ j, w j) : PMF ι :=
  have hGpos : 0 < ∑ k : Fin K, radixGroupWeight b w k.val := by
    rwa [sum_radixGroupWeight_eq_sum hb w K hbound]
  (targetPMF (fun k : Fin K ↦ radixGroupWeight b w k.val) hGpos).bindOnSupport fun k hk ↦
    have hSpos : 0 < ∑ r : Fin (b - 1), radixSubgroupWeight b w k.val (r.val + 1) := by
      rw [← radixGroupWeight_eq_sum_subgroups hb w k.val]
      rw [mem_support_targetPMF_iff] at hk
      exact Nat.pos_of_ne_zero hk
    (targetPMF (fun r : Fin (b - 1) ↦ radixSubgroupWeight b w k.val (r.val + 1))
      hSpos).bindOnSupport fun r hr ↦
      have hne : (radixSubgroup b w k.val (r.val + 1)).Nonempty := by
        rw [mem_support_targetPMF_iff, radixSubgroupWeight] at hr
        rw [← Finset.card_pos]
        exact Nat.pos_of_ne_zero fun h0 ↦ hr (by simp [h0])
      Cslib.Probability.PMF.uniformOfFinset (radixSubgroup b w k.val (r.val + 1)) hne

/-- **Exactness of Arbitrary-Radix Bingo** (`main.tex:970-975`): for every radix base `b ≥ 2`,
three-level hierarchical sampling produces the exact target distribution `targetPMF w hpos`. -/
theorem arbitraryRadixBingoPMF_eq_targetPMF {ι : Type*} [Fintype ι] (b : ℕ) (hb : 2 ≤ b)
    (w : ι → ℕ) (K : ℕ) (hbound : ∀ i, w i < b ^ K) (hpos : 0 < ∑ j, w j) :
    arbitraryRadixBingoPMF b hb w K hbound hpos = targetPMF w hpos := by
  have hb_pos : 0 < b := by omega
  have hGsum : ∑ k : Fin K, radixGroupWeight b w k.val = ∑ j, w j :=
    sum_radixGroupWeight_eq_sum hb w K hbound
  have hGpos : 0 < ∑ k : Fin K, radixGroupWeight b w k.val := hGsum.symm ▸ hpos
  ext i
  rw [arbitraryRadixBingoPMF, PMF.bindOnSupport_apply, tsum_fintype, targetPMF_apply]
  have houter :
      ∀ k : Fin K,
        targetPMF (fun j : Fin K ↦ radixGroupWeight b w j.val) hGpos k *
            (if h : targetPMF (fun j : Fin K ↦ radixGroupWeight b w j.val) hGpos k = 0 then 0
              else
                ((targetPMF (fun r : Fin (b - 1) ↦ radixSubgroupWeight b w k.val (r.val + 1)) (by
                  rw [← radixGroupWeight_eq_sum_subgroups hb w k.val]
                  have hs := (PMF.mem_support_iff _ _).mpr h
                  rw [mem_support_targetPMF_iff] at hs
                  exact Nat.pos_of_ne_zero hs)).bindOnSupport fun r hr ↦
                  Cslib.Probability.PMF.uniformOfFinset (radixSubgroup b w k.val (r.val + 1)) (by
                    rw [mem_support_targetPMF_iff, radixSubgroupWeight] at hr
                    rw [← Finset.card_pos]
                    exact Nat.pos_of_ne_zero fun h0 ↦ hr (by simp [h0]))) i) =
          ((radixDigit b (w i) k.val * b ^ k.val : ℕ) : ℝ≥0∞) /
            ((∑ j, w j : ℕ) : ℝ≥0∞) := by
    intro k
    by_cases hk0 : radixGroupWeight b w k.val = 0
    · have h0 : targetPMF (fun j : Fin K ↦ radixGroupWeight b w j.val) hGpos k = 0 := by
        rw [targetPMF_apply, hk0, Nat.cast_zero, ENNReal.zero_div]
      have hdi0 : radixDigit b (w i) k.val * b ^ k.val = 0 := by
        have hle : radixDigit b (w i) k.val * b ^ k.val ≤ radixGroupWeight b w k.val :=
          Finset.single_le_sum (f := fun j ↦ radixDigit b (w j) k.val * b ^ k.val)
            (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
        omega
      rw [dite_eq_left h0, mul_zero, hdi0, Nat.cast_zero, ENNReal.zero_div]
    · have hne0 : targetPMF (fun j : Fin K ↦ radixGroupWeight b w j.val) hGpos k ≠ 0 :=
        (PMF.mem_support_iff _ _).mp ((mem_support_targetPMF_iff _ _ k).mpr hk0)
      rw [dite_eq_right hne0, PMF.bindOnSupport_apply, tsum_fintype]
      have houter_val :
          targetPMF (fun j : Fin K ↦ radixGroupWeight b w j.val) hGpos k =
            (radixGroupWeight b w k.val : ℝ≥0∞) / ((∑ j, w j : ℕ) : ℝ≥0∞) := by
        rw [targetPMF_apply, hGsum]
      conv_lhs => arg 1; rw [houter_val]
      have hSsum :
          ∑ r : Fin (b - 1), radixSubgroupWeight b w k.val (r.val + 1) =
            radixGroupWeight b w k.val :=
        (radixGroupWeight_eq_sum_subgroups hb w k.val).symm
      have hinner :
          ∀ r : Fin (b - 1),
            targetPMF (fun r' : Fin (b - 1) ↦ radixSubgroupWeight b w k.val (r'.val + 1))
                (by rw [hSsum]; exact Nat.pos_of_ne_zero hk0) r *
              (if hr :
                  targetPMF (fun r' : Fin (b - 1) ↦ radixSubgroupWeight b w k.val (r'.val + 1))
                    (by rw [hSsum]; exact Nat.pos_of_ne_zero hk0) r = 0 then 0
                else
                  Cslib.Probability.PMF.uniformOfFinset (radixSubgroup b w k.val (r.val + 1)) (by
                    have hs := (PMF.mem_support_iff _ _).mpr hr
                    rw [mem_support_targetPMF_iff, radixSubgroupWeight] at hs
                    rw [← Finset.card_pos]
                    exact Nat.pos_of_ne_zero fun h0 ↦ hs (by simp [h0])) i) =
              (if radixDigit b (w i) k.val = r.val + 1 then
                (((r.val + 1) * b ^ k.val : ℕ) : ℝ≥0∞) / (radixGroupWeight b w k.val : ℝ≥0∞)
              else 0) := by
        intro r
        by_cases hr0 : radixSubgroupWeight b w k.val (r.val + 1) = 0
        · have h0 :
              targetPMF (fun r' : Fin (b - 1) ↦ radixSubgroupWeight b w k.val (r'.val + 1))
                (by rw [hSsum]; exact Nat.pos_of_ne_zero hk0) r = 0 := by
            rw [targetPMF_apply, hr0, Nat.cast_zero, ENNReal.zero_div]
          rw [dite_eq_left h0, mul_zero]
          have hnot_eq : radixDigit b (w i) k.val ≠ r.val + 1 := by
            intro heq
            have hmem : i ∈ radixSubgroup b w k.val (r.val + 1) :=
              (mem_radixSubgroup_iff b w k.val (r.val + 1) i).mpr heq
            have hcard_pos : 0 < (radixSubgroup b w k.val (r.val + 1)).card :=
              Finset.card_pos.mpr ⟨i, hmem⟩
            have hWpos : 0 < radixSubgroupWeight b w k.val (r.val + 1) := by
              rw [radixSubgroupWeight]
              exact Nat.mul_pos (Nat.mul_pos hcard_pos (Nat.succ_pos _)) (pow_pos hb_pos _)
            omega
          rw [ite_eq_right hnot_eq]
        · have hrne :
              targetPMF (fun r' : Fin (b - 1) ↦ radixSubgroupWeight b w k.val (r'.val + 1))
                (by rw [hSsum]; exact Nat.pos_of_ne_zero hk0) r ≠ 0 :=
            (PMF.mem_support_iff _ _).mp ((mem_support_targetPMF_iff _ _ r).mpr hr0)
          rw [dite_eq_right hrne, Cslib.Probability.PMF.uniformOfFinset_apply]
          have hr_val :
              targetPMF (fun r' : Fin (b - 1) ↦ radixSubgroupWeight b w k.val (r'.val + 1))
                (by rw [hSsum]; exact Nat.pos_of_ne_zero hk0) r =
                (radixSubgroupWeight b w k.val (r.val + 1) : ℝ≥0∞) /
                  (radixGroupWeight b w k.val : ℝ≥0∞) := by
            rw [targetPMF_apply, hSsum]
          conv_lhs => arg 1; rw [hr_val]
          simp only [mem_radixSubgroup_iff]
          by_cases hdig : radixDigit b (w i) k.val = r.val + 1
          · rw [ite_eq_left hdig, ite_eq_left hdig, radixSubgroupWeight]
            have hcard_ne : ((radixSubgroup b w k.val (r.val + 1)).card : ℝ≥0∞) ≠ 0 := by
              have hcard_pos : 0 < (radixSubgroup b w k.val (r.val + 1)).card :=
                Finset.card_pos.mpr ⟨i, (mem_radixSubgroup_iff _ _ _ _ _).mpr hdig⟩
              exact_mod_cast hcard_pos.ne'
            have hcard_top : ((radixSubgroup b w k.val (r.val + 1)).card : ℝ≥0∞) ≠ ⊤ :=
              ENNReal.natCast_ne_top _
            rw [div_eq_mul_inv, div_eq_mul_inv, mul_assoc, Nat.cast_mul, Nat.cast_mul,
              Nat.cast_mul]
            calc ((radixSubgroup b w k.val (r.val + 1)).card : ℝ≥0∞) *
                  ((r.val + 1 : ℕ) : ℝ≥0∞) * (b ^ k.val : ℕ) *
                  ((radixGroupWeight b w k.val : ℝ≥0∞)⁻¹ *
                    ((radixSubgroup b w k.val (r.val + 1)).card : ℝ≥0∞)⁻¹)
                = (((radixSubgroup b w k.val (r.val + 1)).card : ℝ≥0∞) *
                    ((radixSubgroup b w k.val (r.val + 1)).card : ℝ≥0∞)⁻¹) *
                  (((r.val + 1 : ℕ) : ℝ≥0∞) * (b ^ k.val : ℕ) *
                    (radixGroupWeight b w k.val : ℝ≥0∞)⁻¹) := by ring
              _ = 1 * (((r.val + 1 : ℕ) : ℝ≥0∞) * (b ^ k.val : ℕ) *
                    (radixGroupWeight b w k.val : ℝ≥0∞)⁻¹) := by
                  rw [ENNReal.mul_inv_cancel hcard_ne hcard_top]
              _ = ((r.val + 1 : ℕ) : ℝ≥0∞) * (b ^ k.val : ℕ) *
                    (radixGroupWeight b w k.val : ℝ≥0∞)⁻¹ := one_mul _
          · rw [ite_eq_right hdig, ite_eq_right hdig, mul_zero]
      simp_rw [hinner]
      have hsum_inner :
          ∑ r : Fin (b - 1),
              (if radixDigit b (w i) k.val = r.val + 1 then
                (((r.val + 1) * b ^ k.val : ℕ) : ℝ≥0∞) / (radixGroupWeight b w k.val : ℝ≥0∞)
              else 0) =
            ((radixDigit b (w i) k.val * b ^ k.val : ℕ) : ℝ≥0∞) /
              (radixGroupWeight b w k.val : ℝ≥0∞) := by
        by_cases hd0 : radixDigit b (w i) k.val = 0
        · rw [hd0, zero_mul, Nat.cast_zero, ENNReal.zero_div]
          refine Finset.sum_eq_zero fun r _ ↦ ?_
          simp
        · have hlt : radixDigit b (w i) k.val < b := radixDigit_lt hb_pos (w i) k.val
          let r0 : Fin (b - 1) := ⟨radixDigit b (w i) k.val - 1, by omega⟩
          have hr0_eq : r0.val + 1 = radixDigit b (w i) k.val := by simp [r0]; omega
          rw [Finset.sum_eq_single r0]
          · simp [hr0_eq]
          · intro r _ hne
            have hval_ne : radixDigit b (w i) k.val ≠ r.val + 1 := by
              intro heq; apply hne; apply Fin.ext; simp only [r0]; omega
            simp [hval_ne]
          · intro hnot; exact absurd (Finset.mem_univ r0) hnot
      rw [hsum_inner]
      have hW0 : (radixGroupWeight b w k.val : ℝ≥0∞) ≠ 0 := by exact_mod_cast hk0
      have hWtop : (radixGroupWeight b w k.val : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
      rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv]
      calc (radixGroupWeight b w k.val : ℝ≥0∞) * ((∑ j, w j : ℕ) : ℝ≥0∞)⁻¹ *
            (((radixDigit b (w i) k.val * b ^ k.val : ℕ) : ℝ≥0∞) *
              (radixGroupWeight b w k.val : ℝ≥0∞)⁻¹)
          = ((radixGroupWeight b w k.val : ℝ≥0∞) * (radixGroupWeight b w k.val : ℝ≥0∞)⁻¹) *
            (((radixDigit b (w i) k.val * b ^ k.val : ℕ) : ℝ≥0∞) *
              ((∑ j, w j : ℕ) : ℝ≥0∞)⁻¹) := by ring
        _ = 1 * (((radixDigit b (w i) k.val * b ^ k.val : ℕ) : ℝ≥0∞) *
              ((∑ j, w j : ℕ) : ℝ≥0∞)⁻¹) := by
            rw [ENNReal.mul_inv_cancel hW0 hWtop]
        _ = ((radixDigit b (w i) k.val * b ^ k.val : ℕ) : ℝ≥0∞) *
              ((∑ j, w j : ℕ) : ℝ≥0∞)⁻¹ := one_mul _
  simp_rw [houter, div_eq_mul_inv]
  rw [← Finset.sum_mul, ← Nat.cast_sum, sum_fin_radixDigit_mul_pow_eq hb (w i) K (hbound i)]

/-- At radix base `b = 2`, the digit term `radixDigit 2 n k * 2 ^ k` coincides identically with
bitwise AND `n &&& 2 ^ k`. -/
theorem radixDigit_two_mul_pow_eq_land (n k : ℕ) :
    radixDigit 2 n k * 2 ^ k = n &&& 2 ^ k := by
  rw [radixDigit, nat_land_two_pow, Nat.testBit_eq_decide_div_mod_eq]
  rcases Nat.mod_two_eq_zero_or_one (n / 2 ^ k) with h | h <;> simp [h]

/-- At radix base `b = 2`, three-level arbitrary-radix Bingo collapses identically to binary
Bingo `bingoPMF`. -/
theorem arbitraryRadixBingoPMF_base2_eq_bingoPMF {ι : Type*} [Fintype ι] (w : ι → ℕ) (K : ℕ)
    (hbound : ∀ i, w i < 2 ^ K) (hpos : 0 < ∑ j, w j) :
    arbitraryRadixBingoPMF 2 (by decide) w K hbound hpos = bingoPMF w K hbound hpos := by
  rw [arbitraryRadixBingoPMF_eq_targetPMF, bingoPMF_eq_targetPMF]

/-- Number of radix groups `K_b(M) = ⌊log_b M⌋ + 1` in base `b ≥ 2` (`main.tex:974`). -/
def radixWidth (b M : ℕ) : ℕ := Nat.log b M + 1

/-- Every bias `w ≤ M` fits strictly within `radixWidth b M` base-`b` digits when `b ≥ 2`. -/
theorem lt_pow_radixWidth {b w M : ℕ} (hb : 2 ≤ b) (hw : w ≤ M) :
    w < b ^ radixWidth b M :=
  lt_of_le_of_lt hw (Nat.lt_pow_succ_log_self (by omega) M)

/-- **Group-Count Monotonicity in Radix Base** (`main.tex:974`): increasing the radix base
from `b₁` to `b₂` (`2 ≤ b₁ ≤ b₂`) never increases the number of radix groups `K`. -/
theorem radixWidth_antitone {b₁ b₂ : ℕ} (hb₁ : 2 ≤ b₁) (hle : b₁ ≤ b₂) (M : ℕ) :
    radixWidth b₂ M ≤ radixWidth b₁ M := by
  rw [radixWidth, radixWidth]
  exact Nat.add_le_add_right (Nat.log_anti_left (by omega) hle) 1

/-- Concrete base-4 ground witness (`main.tex:970-974`): biases `[2, 3, 6, 7]` in base `4`
with `K = 2` radix groups (`4^0` and `4^1`), showing exact subgroup weights, transition
probabilities, and strict group-count reduction `radixWidth 4 15 = 2 < 4 = radixWidth 2 15`. -/
theorem base4Example_witness :
    let w : Fin 4 → ℕ := ![2, 3, 6, 7]
    (∀ i : Fin 4, w i < 4 ^ 2) ∧
    0 < ∑ j : Fin 4, w j ∧
    radixSubgroupWeight 4 w 0 2 = 4 ∧
    radixSubgroupWeight 4 w 0 3 = 6 ∧
    radixGroupWeight 4 w 0 = 10 ∧
    radixGroupWeight 4 w 1 = 8 ∧
    radixWidth 4 15 = 2 ∧
    radixWidth 2 15 = 4 ∧
    (∀ hbound hpos,
      (arbitraryRadixBingoPMF 4 (by decide) w 2 hbound hpos 0).toReal = 2 / 18 ∧
      (arbitraryRadixBingoPMF 4 (by decide) w 2 hbound hpos 3).toReal = 7 / 18) := by
  intro w
  have hbound : ∀ i : Fin 4, w i < 4 ^ 2 := by decide
  have hsum : ∑ j : Fin 4, w j = 18 := by decide
  refine ⟨hbound, by omega, by decide, by decide, by decide, by decide, by decide, by decide, ?_⟩
  intro hb hp
  refine ⟨?_, ?_⟩ <;>
  · rw [arbitraryRadixBingoPMF_eq_targetPMF, targetPMF_apply_toReal]
    have hsumR : ∑ j : Fin 4, (w j : ℝ) = 18 := by exact_mod_cast hsum
    rw [hsumR]
    norm_num [w]

end Papers.arxiv_2504_10233
