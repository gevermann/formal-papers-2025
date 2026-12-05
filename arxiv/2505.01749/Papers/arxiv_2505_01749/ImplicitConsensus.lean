module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qi Song, Ziyuan Luo, Xiufeng Huang, Sheng
   Li, Renjie Wan, "Unified Steganography via Implicit Neural Representation", arXiv:2505.01749,
   https://arxiv.org/abs/2505.01749. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_01749.Defs

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Implicit Consensus Mechanism: Order-Statistic, Cardinality, Optimality, and Symmetry Theorems

This module establishes the mathematical properties of the implicit consensus mask-generation
procedure (Section 4.2 and Algorithm 1 of `arXiv:2505.01749`, `main.tex:270-333`):

- **Order-statistic & threshold properties**: descending monotonicity of `sortedAbsWeights` and
  `magnitudeThreshold`.
- **Cardinality bounds & exactness**: `consensusMask` selects at least `p = ⌊S · N⌋` weights,
  and selects **exactly** `p` weights whenever there is no magnitude tie at the boundary (in
  particular whenever all weight magnitudes are distinct).
- **Literal strict-inequality & signed-value discrepancies (`## Formalization Notes`)**:
  `consensusMaskStrict` (`|w_i| > t_S`, `main.tex:322`) selects at most `p - 1` weights (and
  exactly `p - 1` when magnitudes are distinct), and taking the signed value `w_{π(p-1)}`
  (`main.tex:318`) can select all weights when that entry is negative. Both discrepancies are
  witnessed by explicit compiling counterexamples on `Fin 4 → ℝ`.
- **Top-`k` magnitude optimality (`main.tex:297-299`)**: for any nonnegative monotone weight
  functional `φ` (in particular `ℓ₁` magnitude sum and `ℓ₂²` weight energy), `consensusMask`
  maximizes `∑_{i ∈ M} φ(|w_i|)` over all masks of cardinality at most `|M_e|`.
- **Monotonicity, determinism, and symmetry invariances**: nesting of supports in `S`, sender–
  receiver determinism from shared key `k_e`, permutation equivariance, sign-flip invariance,
  and positive-scaling invariance.
-/

public section

namespace Papers.arxiv_2505_01749

/-! ### Order-Statistic Properties of Sorted Weight Magnitudes -/

/-- The sorted weight magnitudes are antitone (non-increasing). -/
theorem sortedAbsWeights_antitone {n : ℕ} (w : Fin n → ℝ) :
    Antitone (sortedAbsWeights w) := by
  rw [sortedAbsWeights_eq_comp]
  exact Tuple.antitone_sortDesc (absWeight w)

/-- Every sorted weight magnitude is nonnegative. -/
theorem sortedAbsWeights_nonneg {n : ℕ} (w : Fin n → ℝ) (i : Fin n) :
    0 ≤ sortedAbsWeights w i := by
  rw [sortedAbsWeights_eq_comp, Function.comp_apply, absWeight_eq_abs]
  exact abs_nonneg _

/-- The magnitude threshold `t_S` is nonnegative. -/
theorem magnitudeThreshold_nonneg {n : ℕ} (w : Fin n → ℝ) {p : ℕ}
    (hp : 1 ≤ p) (hpn : p ≤ n) : 0 ≤ magnitudeThreshold w p hp hpn := by
  rw [magnitudeThreshold_eq_sorted]
  exact sortedAbsWeights_nonneg w _

/-- Increasing the target count `p` lowers (or maintains) the magnitude threshold `t_S`. -/
theorem magnitudeThreshold_antitone {n : ℕ} (w : Fin n → ℝ) {p₁ p₂ : ℕ}
    (hp₁ : 1 ≤ p₁) (h₁₂ : p₁ ≤ p₂) (hp₂n : p₂ ≤ n) :
    magnitudeThreshold w p₂ (le_trans hp₁ h₁₂) hp₂n ≤
      magnitudeThreshold w p₁ hp₁ (le_trans h₁₂ hp₂n) := by
  rw [magnitudeThreshold_eq_sorted, magnitudeThreshold_eq_sorted]
  exact sortedAbsWeights_antitone w (Fin.mk_le_mk.mpr (by omega))

/-- When weight magnitudes are pairwise distinct, `sortedAbsWeights` is strictly antitone. -/
theorem sortedAbsWeights_strictAnti_of_injective {n : ℕ} {w : Fin n → ℝ}
    (hinj : Function.Injective (absWeight w)) :
    StrictAnti (sortedAbsWeights w) := by
  intro i j hij
  have hle : sortedAbsWeights w j ≤ sortedAbsWeights w i :=
    sortedAbsWeights_antitone w (le_of_lt hij)
  have hne : sortedAbsWeights w j ≠ sortedAbsWeights w i := by
    rw [sortedAbsWeights_eq_comp, Function.comp_apply, Function.comp_apply]
    intro heq
    have hperm := hinj heq
    have : j = i := (Tuple.sortDesc (absWeight w)).injective hperm
    exact ne_of_gt hij this
  exact lt_of_le_of_ne hle hne

/-! ### Cardinality of Repaired Non-Strict and Literal Strict Consensus Masks -/

private theorem card_filter_abs_ge_eq_sorted {n : ℕ} (w : Fin n → ℝ) (t : ℝ) :
    (Finset.univ.filter fun i : Fin n ↦ t ≤ |w i|).card =
      (Finset.univ.filter fun j : Fin n ↦ t ≤ sortedAbsWeights w j).card := by
  classical
  refine Finset.card_bij (fun i _ ↦ (Tuple.sortDesc (absWeight w)).symm i) ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    rw [sortedAbsWeights_eq_comp, Function.comp_apply, Equiv.apply_symm_apply, absWeight_eq_abs]
    exact hi
  · intro i₁ _ i₂ _ h
    exact (Tuple.sortDesc (absWeight w)).symm.injective h
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    refine ⟨Tuple.sortDesc (absWeight w) j, ?_, by simp⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [sortedAbsWeights_eq_comp, Function.comp_apply, absWeight_eq_abs] at hj
    exact hj

private theorem card_filter_abs_gt_eq_sorted {n : ℕ} (w : Fin n → ℝ) (t : ℝ) :
    (Finset.univ.filter fun i : Fin n ↦ t < |w i|).card =
      (Finset.univ.filter fun j : Fin n ↦ t < sortedAbsWeights w j).card := by
  classical
  refine Finset.card_bij (fun i _ ↦ (Tuple.sortDesc (absWeight w)).symm i) ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    rw [sortedAbsWeights_eq_comp, Function.comp_apply, Equiv.apply_symm_apply, absWeight_eq_abs]
    exact hi
  · intro i₁ _ i₂ _ h
    exact (Tuple.sortDesc (absWeight w)).symm.injective h
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    refine ⟨Tuple.sortDesc (absWeight w) j, ?_, by simp⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [sortedAbsWeights_eq_comp, Function.comp_apply, absWeight_eq_abs] at hj
    exact hj

/-- For `1 ≤ p ≤ n`, the support of `consensusMaskOfCount w p` equals `{i | t_S ≤ |w i|}`. -/
theorem consensusMaskOfCount_support_eq_filter {n : ℕ} (w : Fin n → ℝ) {p : ℕ}
    (hp : 1 ≤ p) (hpn : p ≤ n) :
    (consensusMaskOfCount w p).support =
      Finset.univ.filter (fun i : Fin n ↦ magnitudeThreshold w p hp hpn ≤ |w i|) := by
  ext i
  simp [StegaMask.mem_support_iff, consensusMaskOfCount_bit_eq_true_iff w hp hpn]

/-- For `1 ≤ p ≤ n`, the support of `consensusMaskStrictOfCount w p` equals `{i | t_S < |w i|}`. -/
theorem consensusMaskStrictOfCount_support_eq_filter {n : ℕ} (w : Fin n → ℝ) {p : ℕ}
    (hp : 1 ≤ p) (hpn : p ≤ n) :
    (consensusMaskStrictOfCount w p).support =
      Finset.univ.filter (fun i : Fin n ↦ magnitudeThreshold w p hp hpn < |w i|) := by
  ext i
  simp [StegaMask.mem_support_iff, consensusMaskStrictOfCount_bit_eq_true_iff w hp hpn]

/-- Repaired non-strict Algorithm 1 selects at least `p` weights for every `p ≤ n`. -/
theorem consensusMaskOfCount_support_card_ge {n : ℕ} (w : Fin n → ℝ) {p : ℕ} (hpn : p ≤ n) :
    p ≤ (consensusMaskOfCount w p).support.card := by
  by_cases hp : 1 ≤ p
  · rw [consensusMaskOfCount_support_eq_filter w hp hpn, card_filter_abs_ge_eq_sorted]
    have hlt :
        p - 1 < (Finset.univ.filter
          fun j : Fin n ↦ magnitudeThreshold w p hp hpn ≤ sortedAbsWeights w j).card := by
      have hiff := Tuple.lt_card_ge_iff_apply_ge_of_antitone
        (f := sortedAbsWeights w) (j := ⟨p - 1, by omega⟩)
        (a := magnitudeThreshold w p hp hpn) (sortedAbsWeights_antitone w)
      exact hiff.mpr (by rw [magnitudeThreshold_eq_sorted])
    omega
  · have hp0 : p = 0 := by omega
    subst hp0
    simp

/-- When there is a strict magnitude gap between rank `p` and rank `p + 1`, `consensusMaskOfCount`
selects **exactly** `p` weights. -/
theorem consensusMaskOfCount_support_card_eq_of_strict_gap {n : ℕ} (w : Fin n → ℝ) {p : ℕ}
    (hp : 1 ≤ p) (hpn : p < n)
    (hgap : sortedAbsWeights w ⟨p, hpn⟩ < sortedAbsWeights w ⟨p - 1, by omega⟩) :
    (consensusMaskOfCount w p).support.card = p := by
  have hge : p ≤ (consensusMaskOfCount w p).support.card :=
    consensusMaskOfCount_support_card_ge w (le_of_lt hpn)
  have hle : (consensusMaskOfCount w p).support.card ≤ p := by
    by_contra hgt
    push Not at hgt
    rw [consensusMaskOfCount_support_eq_filter w hp (le_of_lt hpn),
      card_filter_abs_ge_eq_sorted] at hgt
    have hiff := Tuple.lt_card_ge_iff_apply_ge_of_antitone
      (f := sortedAbsWeights w) (j := ⟨p, hpn⟩)
      (a := magnitudeThreshold w p hp (le_of_lt hpn)) (sortedAbsWeights_antitone w)
    have hle_t := hiff.mp hgt
    rw [magnitudeThreshold_eq_sorted] at hle_t
    linarith
  exact le_antisymm hle hge

/-- When all weight magnitudes are pairwise distinct, `consensusMaskOfCount w p` selects
**exactly** `p` weights for every `p ≤ n`. -/
theorem consensusMaskOfCount_support_card_eq_of_injective {n : ℕ} {w : Fin n → ℝ}
    (hinj : Function.Injective (absWeight w)) {p : ℕ} (hpn : p ≤ n) :
    (consensusMaskOfCount w p).support.card = p := by
  by_cases hp0 : p = 0
  · subst hp0
    simp
  · have hp : 1 ≤ p := by omega
    by_cases hlt : p < n
    · have hgap : sortedAbsWeights w ⟨p, hlt⟩ < sortedAbsWeights w ⟨p - 1, by omega⟩ :=
        sortedAbsWeights_strictAnti_of_injective hinj (Fin.mk_lt_mk.mpr (by omega))
      exact consensusMaskOfCount_support_card_eq_of_strict_gap w hp hlt hgap
    · have hpeq : p = n := by omega
      subst hpeq
      have hge := consensusMaskOfCount_support_card_ge w (le_refl p)
      have hle : (consensusMaskOfCount w p).support.card ≤ p := by
        simpa using Finset.card_le_univ (consensusMaskOfCount w p).support
      exact le_antisymm hle hge

/-- Exact cardinality theorem for Algorithm 1 (`main.tex:297`): when initialized weight magnitudes
are distinct and `ratio ≤ 1`, `consensusMask w ratio` selects exactly `⌊ratio · n⌋` weights. -/
theorem consensusMask_support_card_eq_of_injective {n : ℕ} {w : Fin n → ℝ}
    (hinj : Function.Injective (absWeight w)) {ratio : ℝ} (hr : ratio ≤ 1) :
    (consensusMask w ratio).support.card = stegaCount ratio n := by
  rw [consensusMask_eq_ofCount]
  exact consensusMaskOfCount_support_card_eq_of_injective hinj (stegaCount_le hr)

/-- Literal strict-inequality Algorithm 1 (`|w_i| > t_S`, `main.tex:322`) selects at most `p - 1`
weights whenever `1 ≤ p ≤ n`. -/
theorem consensusMaskStrictOfCount_support_card_le {n : ℕ} (w : Fin n → ℝ) {p : ℕ}
    (hp : 1 ≤ p) (hpn : p ≤ n) :
    (consensusMaskStrictOfCount w p).support.card ≤ p - 1 := by
  by_contra hgt
  push Not at hgt
  rw [consensusMaskStrictOfCount_support_eq_filter w hp hpn,
    card_filter_abs_gt_eq_sorted] at hgt
  have hiff := Tuple.lt_card_gt_iff_apply_gt_of_antitone
    (f := sortedAbsWeights w) (j := ⟨p - 1, by omega⟩)
    (a := magnitudeThreshold w p hp hpn) (sortedAbsWeights_antitone w)
  have hlt := hiff.mp hgt
  rw [magnitudeThreshold_eq_sorted] at hlt
  exact lt_irrefl _ hlt

/-- When weight magnitudes are pairwise distinct and `1 ≤ p ≤ n`, the literal strict-inequality
Algorithm 1 (`main.tex:322`) selects **exactly** `p - 1` weights (one fewer than `p`). -/
theorem consensusMaskStrictOfCount_support_card_eq_of_injective {n : ℕ} {w : Fin n → ℝ}
    (hinj : Function.Injective (absWeight w)) {p : ℕ} (hp : 1 ≤ p) (hpn : p ≤ n) :
    (consensusMaskStrictOfCount w p).support.card = p - 1 := by
  have hle := consensusMaskStrictOfCount_support_card_le w hp hpn
  by_cases hp1 : p = 1
  · subst hp1
    omega
  · have hge : p - 1 ≤ (consensusMaskStrictOfCount w p).support.card := by
      rw [consensusMaskStrictOfCount_support_eq_filter w hp hpn, card_filter_abs_gt_eq_sorted]
      have hgap : sortedAbsWeights w ⟨p - 1, by omega⟩ < sortedAbsWeights w ⟨p - 2, by omega⟩ :=
        sortedAbsWeights_strictAnti_of_injective hinj (Fin.mk_lt_mk.mpr (by omega))
      have hiff := Tuple.lt_card_gt_iff_apply_gt_of_antitone
        (f := sortedAbsWeights w) (j := ⟨p - 2, by omega⟩)
        (a := magnitudeThreshold w p hp hpn) (sortedAbsWeights_antitone w)
      have hlt : p - 2 < (Finset.univ.filter
          fun j : Fin n ↦ magnitudeThreshold w p hp hpn < sortedAbsWeights w j).card := by
        apply hiff.mpr
        rw [magnitudeThreshold_eq_sorted]
        exact hgap
      omega
    exact le_antisymm hle hge

/-- For `1 ≤ ⌊ratio · n⌋` and `ratio ≤ 1` with distinct weight magnitudes, literal strict
Algorithm 1 (`main.tex:322`) selects `⌊ratio · n⌋ - 1` weights rather than `⌊ratio · n⌋`. -/
theorem consensusMaskStrict_support_card_eq_pred_of_injective {n : ℕ} {w : Fin n → ℝ}
    (hinj : Function.Injective (absWeight w)) {ratio : ℝ}
    (hr1 : ratio ≤ 1) (hp : 1 ≤ stegaCount ratio n) :
    (consensusMaskStrict w ratio).support.card = stegaCount ratio n - 1 := by
  rw [consensusMaskStrict_eq_ofCount]
  exact consensusMaskStrictOfCount_support_card_eq_of_injective hinj hp (stegaCount_le hr1)

/-! ### Compiling Counterexamples for Algorithm 1 Threshold Subtleties (`## Formalization Notes`) -/

private def sampleWeights4 : Fin 4 → ℝ := ![1, -4, 2, -3]

private theorem sampleWeights4_abs_injective : Function.Injective (absWeight sampleWeights4) := by
  intro i j h
  rw [absWeight_eq_abs, absWeight_eq_abs] at h
  fin_cases i <;> fin_cases j <;> simp [sampleWeights4] at h ⊢

private theorem stegaCount_half_four : stegaCount (1 / 2 : ℝ) 4 = 2 := by
  rw [stegaCount_eq_floor]
  have h : (1 / 2 : ℝ) * (4 : ℕ) = (2 : ℕ) := by norm_num
  rw [h, Nat.floor_natCast]

/-- Counterexample showing the literal strict inequality `|w_i| > t_S` in Algorithm 1
(`main.tex:322`) selects only `p - 1 = 1` weight when `N = 4`, `S = 1/2` (`p = 2`), whereas
the non-strict threshold `consensusMask` selects the claimed `p = 2` weights (`main.tex:297`). -/
theorem consensusMaskStrict_card_ne_floor_counterexample :
    ∃ (w : Fin 4 → ℝ),
      Function.Injective (absWeight w) ∧
      stegaCount (1 / 2 : ℝ) 4 = 2 ∧
      (consensusMask w (1 / 2 : ℝ)).support.card = 2 ∧
      (consensusMaskStrict w (1 / 2 : ℝ)).support.card = 1 := by
  refine ⟨sampleWeights4, sampleWeights4_abs_injective, stegaCount_half_four, ?_, ?_⟩
  · rw [consensusMask_support_card_eq_of_injective sampleWeights4_abs_injective (by norm_num),
      stegaCount_half_four]
  · have hp : 1 ≤ stegaCount (1 / 2 : ℝ) 4 := by rw [stegaCount_half_four]; omega
    rw [consensusMaskStrict_support_card_eq_pred_of_injective sampleWeights4_abs_injective
      (by norm_num) hp, stegaCount_half_four]

private def samplePerm4 : Equiv.Perm (Fin 4) where
  toFun := ![⟨1, by omega⟩, ⟨3, by omega⟩, ⟨2, by omega⟩, ⟨0, by omega⟩]
  invFun := ![⟨3, by omega⟩, ⟨0, by omega⟩, ⟨2, by omega⟩, ⟨1, by omega⟩]
  left_inv i := by fin_cases i <;> rfl
  right_inv i := by fin_cases i <;> rfl

private theorem sampleWeights4_sortDesc_one :
    Tuple.sortDesc (absWeight sampleWeights4) ⟨1, by omega⟩ = ⟨3, by omega⟩ := by
  have hanti : Antitone (absWeight sampleWeights4 ∘ samplePerm4) := by
    intro i j hij
    rw [Function.comp_apply, Function.comp_apply, absWeight_eq_abs, absWeight_eq_abs]
    fin_cases i <;> fin_cases j <;>
      simp [samplePerm4, sampleWeights4] at hij ⊢ <;> norm_num
  have heq := Tuple.unique_antitone (Tuple.antitone_sortDesc (absWeight sampleWeights4)) hanti
  have h1 := congrFun heq ⟨1, by omega⟩
  exact sampleWeights4_abs_injective h1

/-- Counterexample showing that taking the literal signed value `w_{π(p-1)}` as threshold
(`main.tex:318`) with `|w_i| > t_S` selects all `4` weights (the full mask) when the `p`-th
largest-magnitude weight is negative (`-3`). -/
theorem consensusMaskSignedStrict_selects_all_counterexample :
    ∃ (w : Fin 4 → ℝ),
      Function.Injective (absWeight w) ∧
      stegaCount (1 / 2 : ℝ) 4 = 2 ∧
      signedThreshold w 2 (by omega) (by omega) = -3 ∧
      consensusMaskSignedStrict w (1 / 2 : ℝ) = StegaMask.full 4 := by
  have hthr : signedThreshold sampleWeights4 2 (by omega) (by omega) = -3 := by
    rw [signedThreshold_eq_apply, sampleWeights4_sortDesc_one]
    simp [sampleWeights4]
  refine ⟨sampleWeights4, sampleWeights4_abs_injective, stegaCount_half_four, hthr, ?_⟩
  ext i
  rw [consensusMaskSignedStrict_eq_ofCount, stegaCount_half_four, StegaMask.full_bit]
  apply (consensusMaskSignedStrictOfCount_bit_eq_true_iff
    sampleWeights4 (by omega) (by omega) i).mpr
  rw [hthr]
  linarith [abs_nonneg (sampleWeights4 i)]

/-! ### Top-`k` Magnitude Dominance and Greedy Optimality (`main.tex:297-299`) -/

/-- Every weight selected by `consensusMaskOfCount w p` has magnitude at least every unselected
weight (and strictly greater when `1 ≤ p ≤ n`). -/
theorem consensusMaskOfCount_dominates {n : ℕ} (w : Fin n → ℝ) {p : ℕ} (hpn : p ≤ n)
    {i j : Fin n} (hi : i ∈ (consensusMaskOfCount w p).support)
    (hj : j ∉ (consensusMaskOfCount w p).support) :
    |w j| ≤ |w i| := by
  by_cases hp : 1 ≤ p
  · rw [consensusMaskOfCount_support_eq_filter w hp hpn] at hi hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
    linarith
  · have hp0 : p = 0 := by omega
    subst hp0
    simp at hi

/-- Greedy top-`k` optimality (`main.tex:297-299`): for any monotone nonnegative functional
`φ : ℝ → ℝ`, `consensusMaskOfCount w p` maximizes `∑_{i ∈ M} φ(|w_i|)` over all binary masks `M`
with `|M| ≤ |M_e|`. -/
theorem consensusMaskOfCount_sum_optimal {n : ℕ} (w : Fin n → ℝ) {p : ℕ} (hpn : p ≤ n)
    {φ : ℝ → ℝ} (hmono : Monotone φ) (hnonneg : ∀ x : ℝ, 0 ≤ x → 0 ≤ φ x)
    (m' : StegaMask n) (hcard : m'.support.card ≤ (consensusMaskOfCount w p).support.card) :
    ∑ i ∈ m'.support, φ |w i| ≤ ∑ i ∈ (consensusMaskOfCount w p).support, φ |w i| := by
  by_cases hp : 1 ≤ p
  · set A := (consensusMaskOfCount w p).support
    set B := m'.support
    set t := magnitudeThreshold w p hp hpn
    have ht_nonneg : 0 ≤ t := magnitudeThreshold_nonneg w hp hpn
    have hφt_nonneg : 0 ≤ φ t := hnonneg t ht_nonneg
    have hdisjA : Disjoint (A ∩ B) (A \ B) :=
      Finset.disjoint_left.mpr fun _ hx hy ↦ (Finset.mem_sdiff.mp hy).2 (Finset.mem_inter.mp hx).2
    have hdisjB : Disjoint (A ∩ B) (B \ A) :=
      Finset.disjoint_left.mpr fun _ hx hy ↦ (Finset.mem_sdiff.mp hy).2 (Finset.mem_inter.mp hx).1
    have hUnionA : A ∩ B ∪ A \ B = A := by
      ext x; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
    have hUnionB : A ∩ B ∪ B \ A = B := by
      ext x; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
    have hsplitA : ∑ i ∈ A, φ |w i| = (∑ i ∈ A ∩ B, φ |w i|) + ∑ i ∈ A \ B, φ |w i| := by
      rw [← Finset.sum_union hdisjA, hUnionA]
    have hsplitB : ∑ i ∈ B, φ |w i| = (∑ i ∈ A ∩ B, φ |w i|) + ∑ i ∈ B \ A, φ |w i| := by
      rw [← Finset.sum_union hdisjB, hUnionB]
    rw [hsplitA, hsplitB]
    have hcard_diff : (B \ A).card ≤ (A \ B).card := by
      have hA : (A ∩ B).card + (A \ B).card = A.card := by
        rw [← Finset.card_union_of_disjoint hdisjA, hUnionA]
      have hB : (A ∩ B).card + (B \ A).card = B.card := by
        rw [← Finset.card_union_of_disjoint hdisjB, hUnionB]
      omega
    have hB_le : ∑ i ∈ B \ A, φ |w i| ≤ ((B \ A).card : ℝ) * φ t := by
      calc ∑ i ∈ B \ A, φ |w i|
          ≤ ∑ _i ∈ B \ A, φ t := by
            refine Finset.sum_le_sum fun i hi ↦ ?_
            have hnotA : i ∉ (consensusMaskOfCount w p).support := (Finset.mem_sdiff.mp hi).2
            rw [consensusMaskOfCount_support_eq_filter w hp hpn] at hnotA
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hnotA
            exact hmono (le_of_lt hnotA)
        _ = ((B \ A).card : ℝ) * φ t := by simp
    have hA_ge : ((A \ B).card : ℝ) * φ t ≤ ∑ i ∈ A \ B, φ |w i| := by
      calc ((A \ B).card : ℝ) * φ t
          = ∑ _i ∈ A \ B, φ t := by simp
        _ ≤ ∑ i ∈ A \ B, φ |w i| := by
            refine Finset.sum_le_sum fun i hi ↦ ?_
            have hA' : i ∈ (consensusMaskOfCount w p).support := (Finset.mem_sdiff.mp hi).1
            rw [consensusMaskOfCount_support_eq_filter w hp hpn] at hA'
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hA'
            exact hmono hA'
    have hmid : ((B \ A).card : ℝ) * φ t ≤ ((A \ B).card : ℝ) * φ t :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard_diff) hφt_nonneg
    linarith
  · have hp0 : p = 0 := by omega
    subst hp0
    simp only [consensusMaskOfCount_zero, StegaMask.support_empty, Finset.card_empty,
      Nat.le_zero, Finset.card_eq_zero] at hcard ⊢
    simp [hcard]

/-- `ℓ₁` weight-magnitude optimality of `consensusMask`. -/
theorem consensusMask_sum_abs_optimal {n : ℕ} (w : Fin n → ℝ) {ratio : ℝ} (hr : ratio ≤ 1)
    (m' : StegaMask n) (hcard : m'.support.card ≤ (consensusMask w ratio).support.card) :
    ∑ i ∈ m'.support, |w i| ≤ ∑ i ∈ (consensusMask w ratio).support, |w i| := by
  rw [consensusMask_eq_ofCount] at hcard ⊢
  exact consensusMaskOfCount_sum_optimal w (stegaCount_le hr)
    (φ := id) monotone_id (fun x hx ↦ hx) m' hcard

/-- `ℓ₂²` weight-energy optimality of `consensusMask`. -/
theorem consensusMask_sum_sq_optimal {n : ℕ} (w : Fin n → ℝ) {ratio : ℝ} (hr : ratio ≤ 1)
    (m' : StegaMask n) (hcard : m'.support.card ≤ (consensusMask w ratio).support.card) :
    ∑ i ∈ m'.support, (w i) ^ 2 ≤ ∑ i ∈ (consensusMask w ratio).support, (w i) ^ 2 := by
  have hsq : ∀ s : Finset (Fin n), ∑ i ∈ s, (w i) ^ 2 = ∑ i ∈ s, (max 0 |w i|) ^ 2 := by
    intro s
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [max_eq_right (abs_nonneg _), sq_abs]
  rw [hsq m'.support, hsq (consensusMask w ratio).support, consensusMask_eq_ofCount]
  rw [consensusMask_eq_ofCount] at hcard
  refine consensusMaskOfCount_sum_optimal w (stegaCount_le hr)
    (φ := fun x ↦ (max 0 x) ^ 2) ?_ (fun x _ ↦ sq_nonneg _) m' hcard
  intro a b hab
  have h0 : 0 ≤ max 0 a := le_max_left 0 a
  have hle : max 0 a ≤ max 0 b := max_le_max_left 0 hab
  nlinarith

/-! ### Monotonicity in Stega Ratio, Determinism, and Symmetry Invariances -/

/-- Support nesting under increasing count: `p₁ ≤ p₂ ≤ n` implies `supp(M(p₁)) ⊆ supp(M(p₂))`. -/
theorem consensusMaskOfCount_support_mono {n : ℕ} (w : Fin n → ℝ) {p₁ p₂ : ℕ}
    (h₁₂ : p₁ ≤ p₂) (hp₂n : p₂ ≤ n) :
    (consensusMaskOfCount w p₁).support ⊆ (consensusMaskOfCount w p₂).support := by
  by_cases hp₁ : 1 ≤ p₁
  · have hp₂ : 1 ≤ p₂ := le_trans hp₁ h₁₂
    intro i hi
    rw [consensusMaskOfCount_support_eq_filter w hp₁ (le_trans h₁₂ hp₂n)] at hi
    rw [consensusMaskOfCount_support_eq_filter w hp₂ hp₂n]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact le_trans (magnitudeThreshold_antitone w hp₁ h₁₂ hp₂n) hi
  · have h0 : p₁ = 0 := by omega
    subst h0
    simp

/-- Support nesting in stega ratio (`main.tex:528-529`): `r₁ ≤ r₂ ≤ 1` implies
`supp(M_e(r₁)) ⊆ supp(M_e(r₂))`. -/
theorem consensusMask_support_mono {n : ℕ} (w : Fin n → ℝ) {r₁ r₂ : ℝ}
    (h₁₂ : r₁ ≤ r₂) (hr₂ : r₂ ≤ 1) :
    (consensusMask w r₁).support ⊆ (consensusMask w r₂).support := by
  rw [consensusMask_eq_ofCount, consensusMask_eq_ofCount]
  exact consensusMaskOfCount_support_mono w (stegaCount_mono h₁₂) (stegaCount_le hr₂)

/-- Implicit consensus determinism (`main.tex:295, 299, 378`): any sender and receiver sharing
key `k_e`, initialization `I`, and stega ratio `S` derive the exact same binary mask `M_e`. -/
theorem keyConsensusMask_deterministic {Key : Type*} {n : ℕ}
    (init : Key → Fin n → ℝ) {k₁ k₂ : Key} (hk : k₁ = k₂) (ratio : ℝ) :
    keyConsensusMask init k₁ ratio = keyConsensusMask init k₂ ratio := by
  rw [hk]

/-- Permuting weight indices preserves the descending sorted weight magnitudes. -/
theorem sortedAbsWeights_perm {n : ℕ} (w : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) :
    sortedAbsWeights (w ∘ σ) = sortedAbsWeights w := by
  rw [sortedAbsWeights_eq_comp, sortedAbsWeights_eq_comp]
  have habs : absWeight (w ∘ σ) = absWeight w ∘ σ := by
    ext i
    simp [absWeight_eq_abs]
  rw [habs]
  exact Tuple.comp_perm_comp_sortDesc_eq_comp_sortDesc

/-- Permuting weight indices preserves the magnitude threshold `t_S`. -/
theorem magnitudeThreshold_perm {n : ℕ} (w : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) {p : ℕ}
    (hp : 1 ≤ p) (hpn : p ≤ n) :
    magnitudeThreshold (w ∘ σ) p hp hpn = magnitudeThreshold w p hp hpn := by
  rw [magnitudeThreshold_eq_sorted, magnitudeThreshold_eq_sorted, sortedAbsWeights_perm]

/-- Permutation equivariance of `consensusMask`: permuting weights permutes the mask identically. -/
theorem consensusMask_perm_bit {n : ℕ} (w : Fin n → ℝ) (σ : Equiv.Perm (Fin n))
    {ratio : ℝ} (hr : ratio ≤ 1) (i : Fin n) :
    (consensusMask (w ∘ σ) ratio).bit i = (consensusMask w ratio).bit (σ i) := by
  rw [consensusMask_eq_ofCount, consensusMask_eq_ofCount]
  set p := stegaCount ratio n
  have hpn : p ≤ n := stegaCount_le hr
  by_cases hp : 1 ≤ p
  · apply Bool.eq_iff_iff.mpr
    rw [consensusMaskOfCount_bit_eq_true_iff (w ∘ σ) hp hpn i,
      consensusMaskOfCount_bit_eq_true_iff w hp hpn (σ i),
      magnitudeThreshold_perm w σ hp hpn, Function.comp_apply]
  · have hp0 : p = 0 := by omega
    rw [hp0, consensusMaskOfCount_zero, consensusMaskOfCount_zero,
      StegaMask.empty_bit, StegaMask.empty_bit]

/-- Sign-flip invariance: replacing weights with any weight vector having identical entrywise
absolute values leaves `consensusMask` unchanged. -/
theorem consensusMask_eq_of_abs_eq {n : ℕ} {w₁ w₂ : Fin n → ℝ}
    (habs : ∀ i, |w₁ i| = |w₂ i|) (ratio : ℝ) :
    consensusMask w₁ ratio = consensusMask w₂ ratio := by
  have hfun : absWeight w₁ = absWeight w₂ := by
    ext i
    rw [absWeight_eq_abs, absWeight_eq_abs, habs i]
  have hsort : sortedAbsWeights w₁ = sortedAbsWeights w₂ := by
    rw [sortedAbsWeights_eq_comp, sortedAbsWeights_eq_comp, hfun]
  ext i
  rw [consensusMask_eq_ofCount, consensusMask_eq_ofCount]
  set p := stegaCount ratio n
  by_cases h : 1 ≤ p ∧ p ≤ n
  · apply Bool.eq_iff_iff.mpr
    rw [consensusMaskOfCount_bit_eq_true_iff w₁ h.1 h.2 i,
      consensusMaskOfCount_bit_eq_true_iff w₂ h.1 h.2 i,
      magnitudeThreshold_eq_sorted, magnitudeThreshold_eq_sorted, hsort, habs i]
  · by_cases hlt : n < p
    · rw [consensusMaskOfCount_of_gt w₁ hlt, consensusMaskOfCount_of_gt w₂ hlt]
    · have hp0 : p = 0 := by omega
      rw [hp0, consensusMaskOfCount_zero, consensusMaskOfCount_zero]

/-- Positive scaling invariance: scaling all weights by `c > 0` scales `sortedAbsWeights` by `c`. -/
theorem sortedAbsWeights_pos_scale {n : ℕ} (w : Fin n → ℝ) {c : ℝ} (hc : 0 < c) :
    sortedAbsWeights (fun i ↦ c * w i) = fun j ↦ c * sortedAbsWeights w j := by
  have hscale : absWeight (fun i ↦ c * w i) = fun i ↦ c * absWeight w i := by
    ext i
    rw [absWeight_eq_abs, absWeight_eq_abs, abs_mul, abs_of_pos hc]
  rw [sortedAbsWeights_eq_comp, sortedAbsWeights_eq_comp, hscale]
  have hanti1 : Antitone ((fun i ↦ c * absWeight w i) ∘
      Tuple.sortDesc (fun i ↦ c * absWeight w i)) :=
    Tuple.antitone_sortDesc (fun i ↦ c * absWeight w i)
  have hanti2 : Antitone ((fun i ↦ c * absWeight w i) ∘ Tuple.sortDesc (absWeight w)) := by
    intro i j hij
    exact mul_le_mul_of_nonneg_left (Tuple.antitone_sortDesc (absWeight w) hij) (le_of_lt hc)
  exact Tuple.unique_antitone hanti1 hanti2

/-- Positive scaling invariance of `consensusMask`: scaling weights by `c > 0` leaves `M_e`
unchanged. -/
theorem consensusMask_pos_scale_invariant {n : ℕ} (w : Fin n → ℝ) {c : ℝ} (hc : 0 < c)
    {ratio : ℝ} (hr : ratio ≤ 1) :
    consensusMask (fun i ↦ c * w i) ratio = consensusMask w ratio := by
  rw [consensusMask_eq_ofCount, consensusMask_eq_ofCount]
  set p := stegaCount ratio n
  have hpn : p ≤ n := stegaCount_le hr
  by_cases hp : 1 ≤ p
  · ext i
    apply Bool.eq_iff_iff.mpr
    rw [consensusMaskOfCount_bit_eq_true_iff (fun i ↦ c * w i) hp hpn i,
      consensusMaskOfCount_bit_eq_true_iff w hp hpn i,
      magnitudeThreshold_eq_sorted, magnitudeThreshold_eq_sorted,
      sortedAbsWeights_pos_scale w hc, abs_mul, abs_of_pos hc]
    exact mul_le_mul_iff_right₀ hc
  · have hp0 : p = 0 := by omega
    rw [hp0, consensusMaskOfCount_zero, consensusMaskOfCount_zero]

end Papers.arxiv_2505_01749
