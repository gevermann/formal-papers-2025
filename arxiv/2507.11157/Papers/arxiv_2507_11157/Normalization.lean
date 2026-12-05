module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Patrick Sonnentag, "Finding the Smallest
   Possible Exact Aggregation of a Markov Chain", arXiv:2507.11157v1,
   https://arxiv.org/abs/2507.11157v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_11157.MarkovAggregation

/-!
# L1 Normalization of Approximated Transient Distributions

Formalization and complete proofs of all results and conjectures in Section 4.1.1
(`subsec:normalization-of-the-approximated-transient-distribution`, lines 1012–1070) of Patrick
Sonnentag, *"Finding the Smallest Possible Exact Aggregation of a Markov Chain"*
(`arXiv:2507.11157v1`), under standard Lean axioms:

- **Proposition 4.1.1 (`‖x‖₁ ≥ 2`)**: `‖x‖₁ ≥ 2` guarantees `‖x / ‖x‖₁ - p‖₁ ≤ ‖x - p‖₁` for every
  probability distribution `p` (`normalization_helps_of_l1Norm_ge_two`).
- **Proposition 4.1.2 (`‖x‖₁ ≥ 1`, `x ≤ 0`)**: `‖x‖₁ ≥ 1` and `x ≤ 0` componentwise guarantees
  `‖x / ‖x‖₁ - p‖₁ ≤ ‖x - p‖₁` (`normalization_helps_of_nonpos_of_l1Norm_ge_one`).
- **Conjectures 4.1.3 & 4.1.5**: both follow from the unifying sufficient condition
  `∑_{x_i ≤ 0} |x_i| ≥ 1` (`normalization_helps_of_neg_l1Sum_ge_one`), yielding full unconditional
  proofs for `∃ i, x i ≤ -1` (`normalization_helps_of_exists_le_neg_one`) and for `n - 1` distinct
  indices summing to `≤ -1` (`normalization_helps_of_card_sub_one_sum_le_neg_one`).
- **Conjecture 4.1.4**: full unconditional proof that `∃ i, x i ≥ 9 / 8` implies
  `‖x / ‖x‖₁ - p‖₁ ≤ ‖x - p‖₁` (`normalization_helps_of_exists_ge_nine_eighths`), via a sharp
  quadratic identity showing `-(s - 3/2)^2 - (2 r - 9/4) ≤ 0`.
- **Counterexamples & tightness**: `(1/3, 1/3, 1/3)` violates all five conditions yet achieves
  equality (`normalization_one_third_witness`), and `(1, -1/2)` shows the `9/8` threshold is
  sharp against `(1, 0)` (`normalization_nine_eighths_sharpness`).

## Main declarations

- `NormHelps`, `normalization_helps_of_l1Norm_ge_two`,
  `normalization_helps_of_nonpos_of_l1Norm_ge_one`, `normalization_helps_of_neg_l1Sum_ge_one`,
  `normalization_helps_of_exists_le_neg_one`, `normalization_helps_of_exists_ge_nine_eighths`,
  `normalization_helps_of_card_sub_one_sum_le_neg_one`.
- `approxTransDistr_norm_helps_of_ge_two`, `approxTransDistr_norm_helps_of_nonpos`,
  `approxTransDistr_norm_helps_of_exists_le_neg_one`,
  `approxTransDistr_norm_helps_of_exists_ge_nine_eighths`,
  `approxTransDistr_norm_helps_of_card_sub_one_sum_le_neg_one`.
- `normalization_one_third_witness`, `normalization_nine_eighths_sharpness`.

## Source correspondence

- `main.tex` (`arXiv:2507.11157v1`),
  `subsec:normalization-of-the-approximated-transient-distribution` (lines 1012–1070):
  `eq:normalization-helps`, Propositions 4.1.1–4.1.2, and Conjectures 4.1.3–4.1.5
  (`conj:unproven1`, `conj:unproven2`, `conj:unproven3`).
-/

@[expose] public section

namespace Papers.arxiv_2507_11157

open Matrix PaperLib ProbabilityTheory
open scoped BigOperators

section GeneralNormalization

variable {S : Type*} [Fintype S]

/-- Vector `L¹` normalization (`x / ‖x‖₁`) does not increase `L¹` distance to `p`. -/
def NormHelps (x p : S → ℝ) : Prop :=
  Matrix.vecL1Norm ((Matrix.vecL1Norm x)⁻¹ • x - p) ≤ Matrix.vecL1Norm (x - p)

@[simp]
theorem normHelps_iff (x p : S → ℝ) :
    NormHelps x p ↔
      Matrix.vecL1Norm ((Matrix.vecL1Norm x)⁻¹ • x - p) ≤ Matrix.vecL1Norm (x - p) :=
  Iff.rfl

/-- `L¹` normalization proposition
(`subsec:normalization-of-the-approximated-transient-distribution`): if `‖x‖₁ ≥ 2`, then
`‖x / ‖x‖₁ - p‖₁ ≤ ‖x - p‖₁` for every probability distribution `p`. -/
theorem normalization_helps_of_l1Norm_ge_two {x p : S → ℝ} (hp : IsProbDist p)
    (hx : 2 ≤ Matrix.vecL1Norm x) : NormHelps x p := by
  set s := Matrix.vecL1Norm x
  have hs_pos : 0 < s := by linarith
  have hrev : s - 1 ≤ Matrix.vecL1Norm (x - p) := by
    have h1 : Matrix.vecL1Norm p = 1 := by
      simp only [Matrix.vecL1Norm_def]
      convert hp.sum_eq_one with i
      exact abs_of_nonneg (hp.nonneg i)
    calc
      s - 1 = Matrix.vecL1Norm x - Matrix.vecL1Norm p := by rw [h1]
      _ = ∑ i : S, (|x i| - |p i|) := by simp [Matrix.vecL1Norm_def, Finset.sum_sub_distrib]
      _ ≤ ∑ i : S, |x i - p i| := Finset.sum_le_sum fun i _ ↦ sub_le_iff_le_add.mpr (by
        have := abs_add_le (x i - p i) (p i)
        simpa using this)
      _ = Matrix.vecL1Norm (x - p) := (Matrix.vecL1Norm_def _).symm
  have hscaled : s * Matrix.vecL1Norm (s⁻¹ • x - p) ≤ 2 * Matrix.vecL1Norm (x - p) := by
    calc
      s * Matrix.vecL1Norm (s⁻¹ • x - p) = ∑ i : S, s * |s⁻¹ * x i - p i| := by
        simp [Matrix.vecL1Norm_def, Finset.mul_sum]
      _ = ∑ i : S, |x i - s * p i| := Finset.sum_congr rfl fun i _ ↦ by
        rw [← abs_of_pos hs_pos, ← abs_mul, abs_of_pos hs_pos, mul_sub,
          mul_inv_cancel_left₀ hs_pos.ne']
      _ = ∑ i : S, |(x i - p i) + (1 - s) * p i| := Finset.sum_congr rfl fun i _ ↦ by
        ring_nf
      _ ≤ ∑ i : S, (|x i - p i| + |(1 - s) * p i|) :=
        Finset.sum_le_sum fun i _ ↦ abs_add_le _ _
      _ = Matrix.vecL1Norm (x - p) + (s - 1) * ∑ i : S, p i := by
        rw [Finset.sum_add_distrib, Matrix.vecL1Norm_def]
        congr 1
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [abs_mul, abs_of_nonpos (by linarith : 1 - s ≤ 0), abs_of_nonneg (hp.nonneg i)]
        ring
      _ = Matrix.vecL1Norm (x - p) + (s - 1) := by rw [hp.sum_eq_one, mul_one]
      _ ≤ Matrix.vecL1Norm (x - p) + Matrix.vecL1Norm (x - p) := add_le_add le_rfl hrev
      _ = 2 * Matrix.vecL1Norm (x - p) := by ring
  have hle : s * Matrix.vecL1Norm (s⁻¹ • x - p) ≤ s * Matrix.vecL1Norm (x - p) :=
    hscaled.trans (mul_le_mul_of_nonneg_right hx (Matrix.vecL1Norm_nonneg _))
  exact le_of_mul_le_mul_left hle hs_pos

/-- Nonpositive `L¹` normalization proposition
(`subsec:normalization-of-the-approximated-transient-distribution`): if `‖x‖₁ ≥ 1` and `x i ≤ 0` for
all `i`, then `‖x / ‖x‖₁ - p‖₁ ≤ ‖x - p‖₁` for every probability distribution `p`. -/
theorem normalization_helps_of_nonpos_of_l1Norm_ge_one {x p : S → ℝ} (hp : IsProbDist p)
    (hx_norm : 1 ≤ Matrix.vecL1Norm x) (hx_nonpos : ∀ i : S, x i ≤ 0) : NormHelps x p := by
  set s := Matrix.vecL1Norm x
  have hs_pos : 0 < s := by linarith
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hdiv_nonpos : s⁻¹ * x i ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hs_pos.le) (hx_nonpos i)
  have hx_le : x i ≤ s⁻¹ * x i := by
    have hmul : 0 ≤ (1 - s⁻¹) * (-x i) :=
      mul_nonneg (sub_nonneg.mpr (inv_le_one_of_one_le₀ hx_norm)) (neg_nonneg.mpr (hx_nonpos i))
    linarith
  rw [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.sub_apply,
    abs_of_nonpos (sub_nonpos.mpr (hdiv_nonpos.trans (hp.nonneg i))),
    abs_of_nonpos (sub_nonpos.mpr ((hx_nonpos i).trans (hp.nonneg i)))]
  linarith

private lemma abs_sub_abs_inv_smul_of_nonpos {a p s : ℝ} (ha : a ≤ 0) (hp : 0 ≤ p) (hs : 1 ≤ s) :
    |a - p| - |s⁻¹ * a - p| = (1 - s⁻¹) * |a| := by
  have hs_pos : 0 < s := by linarith
  have hdiv : s⁻¹ * a ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hs_pos.le) ha
  rw [abs_of_nonpos (sub_nonpos.mpr (ha.trans hp)),
    abs_of_nonpos (sub_nonpos.mpr (hdiv.trans hp)), abs_of_nonpos ha]
  ring

private lemma abs_sub_abs_inv_smul_ge_neg {a p s : ℝ} (hs : 1 ≤ s) :
    -(1 - s⁻¹) * |a| ≤ |a - p| - |s⁻¹ * a - p| := by
  have h1s : 0 ≤ 1 - s⁻¹ := sub_nonneg.mpr (inv_le_one_of_one_le₀ hs)
  have htri : |s⁻¹ * a - p| ≤ |a - p| + |a - s⁻¹ * a| := by
    have heq : s⁻¹ * a - p = (a - p) - (a - s⁻¹ * a) := by ring
    rw [heq]
    exact abs_sub _ _
  have hdiff : |a - s⁻¹ * a| = (1 - s⁻¹) * |a| := by
    rw [show a - s⁻¹ * a = (1 - s⁻¹) * a by ring, abs_mul, abs_of_nonneg h1s]
  linarith

/-- Unifying theorem behind `conj:unproven1` and `conj:unproven3`: whenever the negative entries of
`x` contribute at least `1` to `‖x‖₁`, normalizing `x` does not increase `‖x - p‖₁`. -/
theorem normalization_helps_of_neg_l1Sum_ge_one {x p : S → ℝ} (hp : IsProbDist p)
    (hneg : 1 ≤ ∑ i : S, if x i ≤ 0 then |x i| else 0) : NormHelps x p := by
  classical
  set s := Matrix.vecL1Norm x
  set A := ∑ i : S, if x i ≤ 0 then |x i| else 0
  set B := ∑ i : S, if 0 < x i then |x i| else 0
  have hs_eq : s = A + B := by
    simp only [s, Matrix.vecL1Norm_def, A, B, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hi : x i ≤ 0
    · simp [hi, not_lt.mpr hi]
    · have hgt : 0 < x i := lt_of_not_ge hi
      simp [hi, hgt]
  have hB_nonneg : 0 ≤ B := Finset.sum_nonneg fun i _ ↦ by split_ifs <;> positivity
  have hs_ge_one : 1 ≤ s := by linarith
  by_cases hs2 : 2 ≤ s
  · exact normalization_helps_of_l1Norm_ge_two hp hs2
  · have hAB : B ≤ A := by linarith
    have hdiff : 0 ≤ ∑ i : S, (|x i - p i| - |(s⁻¹ • x - p) i|) := by
      have hcomp : ∑ i : S, ((1 - s⁻¹) *
            ((if x i ≤ 0 then |x i| else 0) - (if 0 < x i then |x i| else 0))) ≤
          ∑ i : S, (|x i - p i| - |(s⁻¹ • x - p) i|) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        by_cases hi : x i ≤ 0
        · simp only [hi, ↓reduceIte, not_lt.mpr hi, sub_zero, Pi.sub_apply, Pi.smul_apply,
            smul_eq_mul]
          exact abs_sub_abs_inv_smul_of_nonpos hi (hp.nonneg i) hs_ge_one |>.ge
        · have hgt : 0 < x i := lt_of_not_ge hi
          simp only [hi, ↓reduceIte, hgt, zero_sub, mul_neg, Pi.sub_apply, Pi.smul_apply,
            smul_eq_mul]
          rw [← neg_mul]
          exact abs_sub_abs_inv_smul_ge_neg hs_ge_one
      have hlhs : ∑ i : S, ((1 - s⁻¹) *
            ((if x i ≤ 0 then |x i| else 0) - (if 0 < x i then |x i| else 0))) =
          (1 - s⁻¹) * (A - B) := by
        rw [← Finset.mul_sum, Finset.sum_sub_distrib]
      have h1s : 0 ≤ 1 - s⁻¹ := sub_nonneg.mpr (inv_le_one_of_one_le₀ hs_ge_one)
      exact le_trans (mul_nonneg h1s (sub_nonneg.mpr hAB)) (hlhs ▸ hcomp)
    rw [normHelps_iff]
    change Matrix.vecL1Norm (s⁻¹ • x - p) ≤ Matrix.vecL1Norm (x - p)
    rw [← sub_nonneg, Matrix.vecL1Norm_def (x - p), Matrix.vecL1Norm_def (s⁻¹ • x - p),
      ← Finset.sum_sub_distrib]
    exact hdiff

/-- Unconditional proof of `conj:unproven1`: if there exists `i` with `x i ≤ -1`, then
`‖x / ‖x‖₁ - p‖₁ ≤ ‖x - p‖₁` for every probability distribution `p`. -/
theorem normalization_helps_of_exists_le_neg_one {x p : S → ℝ} (hp : IsProbDist p)
    (hx : ∃ i : S, x i ≤ -1) : NormHelps x p := by
  obtain ⟨i₀, hi₀⟩ := hx
  refine normalization_helps_of_neg_l1Sum_ge_one hp ?_
  have hsingle : (if x i₀ ≤ 0 then |x i₀| else 0) ≤ ∑ i : S, if x i ≤ 0 then |x i| else 0 :=
    Finset.single_le_sum (f := fun i ↦ if x i ≤ 0 then |x i| else 0)
      (fun i _ ↦ by split_ifs <;> positivity) (Finset.mem_univ i₀)
  have hi₀_nonpos : x i₀ ≤ 0 := by linarith
  have hi₀_abs : 1 ≤ if x i₀ ≤ 0 then |x i₀| else 0 := by
    simp only [hi₀_nonpos, ↓reduceIte, abs_of_nonpos]
    linarith
  exact hi₀_abs.trans hsingle

/-- Unconditional proof of `conj:unproven3`: if there exist `n - 1` pairwise distinct indices
`i₁, ..., i_{n-1}` with `∑ j, x (i_j) ≤ -1`, then `‖x / ‖x‖₁ - p‖₁ ≤ ‖x - p‖₁` for every
probability distribution `p`. -/
theorem normalization_helps_of_card_sub_one_sum_le_neg_one {x p : S → ℝ} (hp : IsProbDist p)
    (idx : Fin (Fintype.card S - 1) ↪ S) (hsum : ∑ j : Fin (Fintype.card S - 1), x (idx j) ≤ -1) :
    NormHelps x p := by
  classical
  refine normalization_helps_of_neg_l1Sum_ge_one hp ?_
  have h1 : 1 ≤ ∑ j : Fin (Fintype.card S - 1), (if x (idx j) ≤ 0 then |x (idx j)| else 0) := by
    calc
      (1 : ℝ) ≤ ∑ j : Fin (Fintype.card S - 1), (-x (idx j)) := by
        rw [Finset.sum_neg_distrib]
        linarith
      _ ≤ ∑ j : Fin (Fintype.card S - 1), (if x (idx j) ≤ 0 then |x (idx j)| else 0) := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        by_cases hj : x (idx j) ≤ 0
        · simp [hj, abs_of_nonpos hj]
        · have hgt : 0 < x (idx j) := lt_of_not_ge hj
          simp [hj]
          linarith
  have h2 : ∑ j : Fin (Fintype.card S - 1), (if x (idx j) ≤ 0 then |x (idx j)| else 0) =
      ∑ i ∈ Finset.univ.map idx, (if x i ≤ 0 then |x i| else 0) := by
    rw [Finset.sum_map]
  have h3 : ∑ i ∈ Finset.univ.map idx, (if x i ≤ 0 then |x i| else 0) ≤
      ∑ i : S, (if x i ≤ 0 then |x i| else 0) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ ↦ by
      split_ifs <;> positivity
  exact h1.trans (h2 ▸ h3)

private lemma abs_inv_smul_sub_abs_le_two_mul {a p s : ℝ} (hp : 0 ≤ p) (hs : 1 ≤ s) :
    |s⁻¹ * a - p| - |a - p| ≤ 2 * p - (1 - s⁻¹) * |a| := by
  have hs_pos : 0 < s := by linarith
  by_cases ha : a ≤ 0
  · have hinv : s⁻¹ * a ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hs_pos.le) ha
    rw [abs_of_nonpos ha, abs_of_nonpos (sub_nonpos.mpr (hinv.trans hp)),
      abs_of_nonpos (sub_nonpos.mpr (ha.trans hp))]
    linarith
  · have ha_pos : 0 < a := lt_of_not_ge ha
    have hinv_le : s⁻¹ * a ≤ a := mul_le_of_le_one_left ha_pos.le (inv_le_one_of_one_le₀ hs)
    have hinv_nonneg : 0 ≤ s⁻¹ * a := mul_nonneg (inv_nonneg.mpr hs_pos.le) ha_pos.le
    rw [abs_of_pos ha_pos]
    rcases le_total p (s⁻¹ * a) with h1 | h1
    · rw [abs_of_nonneg (sub_nonneg.mpr h1), abs_of_nonneg (sub_nonneg.mpr (h1.trans hinv_le))]
      nlinarith
    · rcases le_total p a with h2 | h2
      · rw [abs_of_nonpos (sub_nonpos.mpr h1), abs_of_nonneg (sub_nonneg.mpr h2)]
        linarith
      · rw [abs_of_nonpos (sub_nonpos.mpr h1), abs_of_nonpos (sub_nonpos.mpr h2)]
        linarith

/-- Unconditional proof of `conj:unproven2`: if there exists `i` with `x i ≥ 9 / 8`, then
`‖x / ‖x‖₁ - p‖₁ ≤ ‖x - p‖₁` for every probability distribution `p`. -/
theorem normalization_helps_of_exists_ge_nine_eighths {x p : S → ℝ} (hp : IsProbDist p)
    (hx : ∃ i : S, (9 / 8 : ℝ) ≤ x i) : NormHelps x p := by
  classical
  obtain ⟨i₀, hi₀⟩ := hx
  set s := Matrix.vecL1Norm x
  set r := x i₀
  have hr_pos : 0 < r := by linarith
  have hs_ge_r : r ≤ s := by
    have hle : |r| ≤ s := Finset.single_le_sum (fun i _ ↦ abs_nonneg (x i)) (Finset.mem_univ i₀)
    rwa [abs_of_pos hr_pos] at hle
  have hs_ge : (9 / 8 : ℝ) ≤ s := hi₀.trans hs_ge_r
  have hs_ge_one : 1 ≤ s := by linarith
  have hs_gt_one : 1 < s := by linarith
  have hs_pos : 0 < s := by linarith
  by_cases hs2 : 2 ≤ s
  · exact normalization_helps_of_l1Norm_ge_two hp hs2
  · have hs_lt2 : s < 2 := lt_of_not_ge hs2
    by_cases hp0 : p i₀ ≤ s⁻¹ * r
    · have h0 : |r - p i₀| - |(s⁻¹ • x - p) i₀| = (1 - s⁻¹) * r := by
        have hlt : s⁻¹ * r ≤ r := mul_le_of_le_one_left hr_pos.le (inv_le_one_of_one_le₀ hs_ge_one)
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        rw [abs_of_nonneg (sub_nonneg.mpr (hp0.trans hlt)), abs_of_nonneg (sub_nonneg.mpr hp0)]
        ring
      have hrest : -(1 - s⁻¹) * (s - r) ≤
          ∑ i ∈ Finset.univ.erase i₀, (|x i - p i| - |(s⁻¹ • x - p) i|) := by
        have hsum_erase : ∑ i ∈ Finset.univ.erase i₀, |x i| = s - r := by
          have hadd := Finset.add_sum_erase Finset.univ (fun i ↦ |x i|) (Finset.mem_univ i₀)
          change |r| + ∑ i ∈ Finset.univ.erase i₀, |x i| = s at hadd
          rw [abs_of_pos hr_pos] at hadd
          linarith
        calc
          -(1 - s⁻¹) * (s - r) = ∑ i ∈ Finset.univ.erase i₀, (-(1 - s⁻¹) * |x i|) := by
            rw [← hsum_erase, ← Finset.mul_sum]
          _ ≤ ∑ i ∈ Finset.univ.erase i₀, (|x i - p i| - |(s⁻¹ • x - p) i|) := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            exact abs_sub_abs_inv_smul_ge_neg hs_ge_one
      have h1s_pos : 0 < 1 - s⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ hs_gt_one)
      have hsum_pos : 0 ≤ ∑ i : S, (|x i - p i| - |(s⁻¹ • x - p) i|) := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀), h0]
        have h2r : 0 ≤ (1 - s⁻¹) * (2 * r - s) := mul_nonneg h1s_pos.le (by linarith)
        linarith
      rw [normHelps_iff]
      change Matrix.vecL1Norm (s⁻¹ • x - p) ≤ Matrix.vecL1Norm (x - p)
      rw [← sub_nonneg, Matrix.vecL1Norm_def (x - p), Matrix.vecL1Norm_def (s⁻¹ • x - p),
        ← Finset.sum_sub_distrib]
      exact hsum_pos
    · have hp0_gt : s⁻¹ * r < p i₀ := lt_of_not_ge hp0
      have hp0_le1 : p i₀ ≤ 1 := by
        have hle := Finset.single_le_sum (fun i _ ↦ hp.nonneg i) (Finset.mem_univ i₀)
        rwa [hp.sum_eq_one] at hle
      have h0 : |(s⁻¹ • x - p) i₀| - |r - p i₀| = 2 * p i₀ - (1 + s⁻¹) * r := by
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        rw [abs_of_neg (sub_neg.mpr hp0_gt),
          abs_of_nonneg (sub_nonneg.mpr (by linarith : p i₀ ≤ r))]
        ring
      have hsum_erase_p : ∑ i ∈ Finset.univ.erase i₀, p i = 1 - p i₀ := by
        have hadd := Finset.add_sum_erase Finset.univ p (Finset.mem_univ i₀)
        linarith [hp.sum_eq_one]
      have hsum_erase_x : ∑ i ∈ Finset.univ.erase i₀, |x i| = s - r := by
        have hadd := Finset.add_sum_erase Finset.univ (fun i ↦ |x i|) (Finset.mem_univ i₀)
        change |r| + ∑ i ∈ Finset.univ.erase i₀, |x i| = s at hadd
        rw [abs_of_pos hr_pos] at hadd
        linarith
      have hrest : ∑ i ∈ Finset.univ.erase i₀, (|(s⁻¹ • x - p) i| - |x i - p i|) ≤
          2 * (1 - p i₀) - (1 - s⁻¹) * (s - r) := by
        calc
          ∑ i ∈ Finset.univ.erase i₀, (|(s⁻¹ • x - p) i| - |x i - p i|) ≤
              ∑ i ∈ Finset.univ.erase i₀, (2 * p i - (1 - s⁻¹) * |x i|) :=
            Finset.sum_le_sum fun i _ ↦ abs_inv_smul_sub_abs_le_two_mul (hp.nonneg i) hs_ge_one
          _ = 2 * ∑ i ∈ Finset.univ.erase i₀, p i -
                (1 - s⁻¹) * ∑ i ∈ Finset.univ.erase i₀, |x i| := by
            rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
          _ = 2 * (1 - p i₀) - (1 - s⁻¹) * (s - r) := by rw [hsum_erase_p, hsum_erase_x]
      have hquad : 2 - (1 + s⁻¹) * r - (1 - s⁻¹) * (s - r) ≤ 0 := by
        have hnum : s * (2 - (1 + s⁻¹) * r - (1 - s⁻¹) * (s - r)) =
            -((s - 3 / 2) ^ 2 + (2 * r - 9 / 4)) := by
          field_simp [hs_pos.ne']
          ring
        have hneg : s * (2 - (1 + s⁻¹) * r - (1 - s⁻¹) * (s - r)) ≤ 0 := by
          rw [hnum]
          nlinarith [sq_nonneg (s - 3 / 2)]
        exact nonpos_of_mul_nonpos_right hneg hs_pos
      have htotal : ∑ i : S, (|(s⁻¹ • x - p) i| - |x i - p i|) ≤ 0 := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀), h0]
        linarith
      rw [normHelps_iff]
      change Matrix.vecL1Norm (s⁻¹ • x - p) ≤ Matrix.vecL1Norm (x - p)
      rw [← sub_nonpos, Matrix.vecL1Norm_def (s⁻¹ • x - p), Matrix.vecL1Norm_def (x - p),
        ← Finset.sum_sub_distrib]
      exact htotal

end GeneralNormalization

/-! ### 2. Specialization to Aggregated Distributions and Sharpness Witnesses -/

section AggregationCorollaries

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- `L¹` normalization of `approxTransDistr agg k` reduces error whenever `‖p̃_k‖₁ ≥ 2`. -/
theorem approxTransDistr_norm_helps_of_ge_two {m : ℕ} {P : Matrix S S ℝ}
    (hP : IsStochasticMatrix P) {p₀ : S → ℝ} (hp₀ : IsProbDist p₀)
    (agg : MarkovAggregation S m) (k : ℕ) (hx : 2 ≤ Matrix.vecL1Norm (approxTransDistr agg k)) :
    NormHelps (approxTransDistr agg k) (transientDistr p₀ P k) :=
  normalization_helps_of_l1Norm_ge_two (isProbDist_transientDistr hp₀ hP k) hx

/-- `L¹` normalization of `approxTransDistr agg k` reduces error when
`‖p̃_k‖₁ ≥ 1` and `p̃_k ≤ 0`. -/
theorem approxTransDistr_norm_helps_of_nonpos {m : ℕ} {P : Matrix S S ℝ}
    (hP : IsStochasticMatrix P) {p₀ : S → ℝ} (hp₀ : IsProbDist p₀)
    (agg : MarkovAggregation S m) (k : ℕ)
    (hx_norm : 1 ≤ Matrix.vecL1Norm (approxTransDistr agg k))
    (hx_nonpos : ∀ i : S, approxTransDistr agg k i ≤ 0) :
    NormHelps (approxTransDistr agg k) (transientDistr p₀ P k) :=
  normalization_helps_of_nonpos_of_l1Norm_ge_one (isProbDist_transientDistr hp₀ hP k)
    hx_norm hx_nonpos

/-- Aggregated specialization of `conj:unproven1`. -/
theorem approxTransDistr_norm_helps_of_exists_le_neg_one {m : ℕ} {P : Matrix S S ℝ}
    (hP : IsStochasticMatrix P) {p₀ : S → ℝ} (hp₀ : IsProbDist p₀)
    (agg : MarkovAggregation S m) (k : ℕ) (hx : ∃ i : S, approxTransDistr agg k i ≤ -1) :
    NormHelps (approxTransDistr agg k) (transientDistr p₀ P k) :=
  normalization_helps_of_exists_le_neg_one (isProbDist_transientDistr hp₀ hP k) hx

/-- Aggregated specialization of `conj:unproven2`. -/
theorem approxTransDistr_norm_helps_of_exists_ge_nine_eighths {m : ℕ} {P : Matrix S S ℝ}
    (hP : IsStochasticMatrix P) {p₀ : S → ℝ} (hp₀ : IsProbDist p₀)
    (agg : MarkovAggregation S m) (k : ℕ)
    (hx : ∃ i : S, (9 / 8 : ℝ) ≤ approxTransDistr agg k i) :
    NormHelps (approxTransDistr agg k) (transientDistr p₀ P k) :=
  normalization_helps_of_exists_ge_nine_eighths (isProbDist_transientDistr hp₀ hP k) hx

/-- Aggregated specialization of `conj:unproven3`. -/
theorem approxTransDistr_norm_helps_of_card_sub_one_sum_le_neg_one {m : ℕ} {P : Matrix S S ℝ}
    (hP : IsStochasticMatrix P) {p₀ : S → ℝ} (hp₀ : IsProbDist p₀)
    (agg : MarkovAggregation S m) (k : ℕ) (idx : Fin (Fintype.card S - 1) ↪ S)
    (hsum : ∑ j : Fin (Fintype.card S - 1), approxTransDistr agg k (idx j) ≤ -1) :
    NormHelps (approxTransDistr agg k) (transientDistr p₀ P k) :=
  normalization_helps_of_card_sub_one_sum_le_neg_one (isProbDist_transientDistr hp₀ hP k) idx hsum

end AggregationCorollaries

section Witnesses

/-- Equal-coordinate witness (`subsec:normalization-of-the-approximated-transient-distribution`):
`(1/3, 1/3, 1/3)` violates all five sufficient criteria yet satisfies Eq. `eq:normalization-helps`
with equality for every `p`. -/
theorem normalization_one_third_witness :
    let x : Fin 3 → ℝ := fun _ ↦ 1 / 3
    Matrix.vecL1Norm x = 1 ∧
      ¬ (2 ≤ Matrix.vecL1Norm x) ∧
      ¬ (∀ i, x i ≤ 0) ∧
      ¬ (∃ i, x i ≤ -1) ∧
      ¬ (∃ i, (9 / 8 : ℝ) ≤ x i) ∧
      ¬ (∃ idx : Fin 2 ↪ Fin 3, ∑ j, x (idx j) ≤ -1) ∧
      ∀ p : Fin 3 → ℝ,
        Matrix.vecL1Norm ((Matrix.vecL1Norm x)⁻¹ • x - p) = Matrix.vecL1Norm (x - p) := by
  dsimp only
  have hnorm : Matrix.vecL1Norm (fun _ : Fin 3 ↦ (1 / 3 : ℝ)) = 1 := by
    rw [Matrix.vecL1Norm_def, Fin.sum_univ_three]
    norm_num
  refine ⟨hnorm, by linarith, fun h ↦ by norm_num at h, ?_, ?_, ?_, fun p ↦ ?_⟩
  · rintro ⟨i, hi⟩; norm_num at hi
  · rintro ⟨i, hi⟩; norm_num at hi
  · rintro ⟨idx, hsum⟩
    have : ∑ j : Fin 2, (1 / 3 : ℝ) = 2 / 3 := by norm_num
    linarith
  · rw [hnorm, inv_one, one_smul]

/-- Sharpness witness for `9 / 8` in `conj:unproven2`: for `x = (1, -1/2)` and `p = (1, 0)`,
`‖x‖₁ = 3/2`, yet normalizing increases the `L¹` error from `1/2` to `2/3`. -/
theorem normalization_nine_eighths_sharpness :
    let x : Fin 2 → ℝ := ![1, -1 / 2]
    let p : Fin 2 → ℝ := ![1, 0]
    IsProbDist p ∧ 1 ≤ x 0 ∧ ¬ NormHelps x p := by
  dsimp only
  let x : Fin 2 → ℝ := ![1, -1 / 2]
  let p : Fin 2 → ℝ := ![1, 0]
  have hp : IsProbDist p := by
    rw [isProbDist_iff]
    refine ⟨fun i ↦ by fin_cases i <;> norm_num [p], by simp [p, Fin.sum_univ_two]⟩
  have hnorm : Matrix.vecL1Norm x = 3 / 2 := by
    simp [Matrix.vecL1Norm_def, Fin.sum_univ_two, x]
    norm_num
  refine ⟨hp, by norm_num [x], fun h ↦ ?_⟩
  have hlhs : Matrix.vecL1Norm ((Matrix.vecL1Norm x)⁻¹ • x - p) = 2 / 3 := by
    rw [hnorm]
    simp [Matrix.vecL1Norm_def, Fin.sum_univ_two, x, p]
    norm_num
  have hrhs : Matrix.vecL1Norm (x - p) = 1 / 2 := by
    simp [Matrix.vecL1Norm_def, Fin.sum_univ_two, x, p]
    norm_num
  rw [normHelps_iff, hlhs, hrhs] at h
  norm_num at h

end Witnesses

end Papers.arxiv_2507_11157
