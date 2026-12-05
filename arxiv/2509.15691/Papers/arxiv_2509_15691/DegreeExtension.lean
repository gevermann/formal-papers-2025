module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paweł Woźny, Filip Chudy, "Fast subdivision
   of Bézier curves", arXiv:2509.15691 (v3), https://arxiv.org/abs/2509.15691. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Polynomial.Bernstein
public import Papers.arxiv_2509_15691.Basic
public import Papers.arxiv_2509_15691.ConvolutionReduction
public import Mathlib.Data.Nat.Factorial.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Factorial.Cast
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Incremental Degree Extensions and Boundary Witnesses

Formalization under standard Lean axioms of the algebraic prefix-invariance and incremental
degree-extension identities in Sections 3 and 4 of
`BC-fast-subdivision-NUMA-rev.tex` (`arXiv:2509.15691v3`), together with standalone algebraic
witnesses confirming the sharpness of the `1 ≤ n` hypothesis in the expanded degree-`+2` formula
and the necessity of the rescaling and buffer separation in Algorithm 4.1 (companion straight-line
arithmetic circuits and complexity reductions are formalized in
`Papers/arxiv_2509_15691/DegreeExtensionCircuits.lean`):

1. **Prefix invariance and degree-`+1` extension (Remark 3.4)**:
   `scalarLeftControlPoint_eq_of_eqOn`, `leftSubdivisionControlPoints_extend_castSucc`,
   `scalarLeftControlPoint_succ_eq`, `scalarLeftControlPoint_succ_eq_scaled`,
   `leftSubdivisionControlPoints_succ_last`.
2. **Degree-`+2` and general degree-`+m` extensions (Remark 3.4, Corollary 3.5)**:
   `scalarLeftControlPoint_add_r_eq`, `scalarLeftControlPoint_add_two_eq_scaled`,
   `scalarLeftControlPoint_add_two_eq` (along with `scaledGamma_eq_zero_of_two_mul_lt` re-exported
   from `Papers.arxiv_2509_15691.ConvolutionReduction`).
3. **Standalone rescaling and sharp boundary witnesses (Algorithm 4.1, Remark 3.4)**:
   `alg1MissingFactorialRescaling_counterexample`, `alg1ParameterShadowing_counterexample`, and
   `remark2DegTwoOverlap_at_zero_counterexample`.

## Main declarations

- `Papers.arxiv_2509_15691.scalarLeftControlPoint_eq_of_eqOn`,
  `Papers.arxiv_2509_15691.leftSubdivisionControlPoints_extend_castSucc`,
  `Papers.arxiv_2509_15691.scalarLeftControlPoint_succ_eq`,
  `Papers.arxiv_2509_15691.scalarLeftControlPoint_succ_eq_scaled`,
  `Papers.arxiv_2509_15691.leftSubdivisionControlPoints_succ_last`
- `Papers.arxiv_2509_15691.scalarLeftControlPoint_add_r_eq`,
  `Papers.arxiv_2509_15691.scalarLeftControlPoint_add_two_eq_scaled`,
  `Papers.arxiv_2509_15691.scalarLeftControlPoint_add_two_eq`
- `Papers.arxiv_2509_15691.alg1MissingFactorialRescaling_counterexample`,
  `Papers.arxiv_2509_15691.alg1ParameterShadowing_counterexample`,
  `Papers.arxiv_2509_15691.remark2DegTwoOverlap_at_zero_counterexample`

## Source correspondence

From `BC-fast-subdivision-NUMA-rev.tex` (`arXiv:2509.15691v3`):
- Section 3, Remark 3.4 & Section 4:
  `scalarLeftControlPoint_eq_of_eqOn`, `leftSubdivisionControlPoints_extend_castSucc`,
  `scalarLeftControlPoint_succ_eq`, `scalarLeftControlPoint_succ_eq_scaled`,
  `leftSubdivisionControlPoints_succ_last`, `scalarLeftControlPoint_add_r_eq`,
  `scalarLeftControlPoint_add_two_eq`, `scalarLeftControlPoint_add_two_eq_scaled`.
- Section 3, Corollary 3.5:
  `scalarLeftControlPoint_add_r_eq`.
-/

public section

namespace Papers.arxiv_2509_15691

/-! ### Prefix Invariance and Degree-`+1` Incremental Update -/

/-- `scalarLeftControlPoint k c w` depends only on `w i` for `i ≤ k`. -/
theorem scalarLeftControlPoint_eq_of_eqOn (k : ℕ) (c : ℝ) {w₁ w₂ : ℕ → ℝ}
    (h : ∀ i ≤ k, w₁ i = w₂ i) :
    scalarLeftControlPoint k c w₁ = scalarLeftControlPoint k c w₂ := by
  rw [scalarLeftControlPoint_apply, scalarLeftControlPoint_apply]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [h i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))]

/-- Appending a new control point `W_{n+1}` leaves the first `n + 1` left subdivision control
points `V_0, …, V_n` unchanged. -/
theorem leftSubdivisionControlPoints_extend_castSucc {d : ℕ} (n : ℕ) (c : ℝ)
    (W : Fin (n + 2) → EuclideanSpace ℝ (Fin d)) (k : Fin (n + 1)) :
    leftSubdivisionControlPoints (n + 1) c W k.castSucc =
      leftSubdivisionControlPoints n c (fun i ↦ W i.castSucc) k := by
  ext j
  rw [leftSubdivisionControlPoints_coord_eq, leftSubdivisionControlPoints_coord_eq]
  refine scalarLeftControlPoint_eq_of_eqOn k.val c fun i hik ↦ ?_
  have hin1 : i < n + 1 := Nat.lt_of_le_of_lt hik k.isLt
  have hin2 : i < n + 2 := Nat.lt_succ_of_lt hin1
  simp [hin1, hin2]

private lemma unscaledGamma_succ_eq_sum (n : ℕ) (c : ℝ) (w : ℕ → ℝ) :
    unscaledGamma n c w (n + 1) =
      ∑ i ∈ Finset.Icc 1 n, unscaledAlpha n c w i * unscaledBeta n c (n + 1 - i) := by
  rw [unscaledGamma_apply]
  have h0 : (0 : ℕ) ∈ Finset.range (n + 2) := Finset.mem_range.mpr (by omega)
  rw [← Finset.add_sum_erase _ _ h0]
  have hterm0 :
      unscaledAlpha n c w 0 * unscaledBeta n c (n + 1 - 0) = 0 := by
    rw [Nat.sub_zero, unscaledBeta_of_gt (Nat.lt_succ_self n), mul_zero]
  rw [hterm0, zero_add]
  have hn1 : n + 1 ∈ (Finset.range (n + 2)).erase 0 :=
    Finset.mem_erase.mpr ⟨by omega, Finset.mem_range.mpr (by omega)⟩
  rw [← Finset.add_sum_erase _ _ hn1]
  have htermn1 :
      unscaledAlpha n c w (n + 1) * unscaledBeta n c (n + 1 - (n + 1)) = 0 := by
    rw [unscaledAlpha_of_gt (Nat.lt_succ_self n), zero_mul]
  rw [htermn1, zero_add]
  congr 1
  ext x
  simp only [Finset.mem_erase, Finset.mem_range, Finset.mem_Icc]
  omega

/-- Unscaled degree-`+1` update formula from Remark 3.4:
`v_{n+1}(c) = w_0 (1 - c)^{n+1} + (n + 1)! γ_{n+1} + w_{n+1} c^{n+1}`. -/
theorem scalarLeftControlPoint_succ_eq (n : ℕ) (c : ℝ) (w : ℕ → ℝ) :
    scalarLeftControlPoint (n + 1) c w =
      w 0 * (1 - c) ^ (n + 1) +
        ((n + 1).factorial : ℝ) * unscaledGamma n c w (n + 1) +
        w (n + 1) * c ^ (n + 1) := by
  rw [scalarLeftControlPoint_apply]
  have h0 : (0 : ℕ) ∈ Finset.range (n + 2) := Finset.mem_range.mpr (by omega)
  rw [← Finset.add_sum_erase _ _ h0]
  have hn1 : n + 1 ∈ (Finset.range (n + 2)).erase 0 :=
    Finset.mem_erase.mpr ⟨by omega, Finset.mem_range.mpr (by omega)⟩
  rw [← Finset.add_sum_erase _ _ hn1]
  have herase : ((Finset.range (n + 2)).erase 0).erase (n + 1) = Finset.Icc 1 n := by
    ext x
    simp only [Finset.mem_erase, Finset.mem_range, Finset.mem_Icc]
    omega
  rw [herase, unscaledGamma_succ_eq_sum, Finset.mul_sum]
  have hb0 : bernsteinBasis (n + 1) 0 c * w 0 = w 0 * (1 - c) ^ (n + 1) := by
    rw [bernsteinBasis_apply]
    simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, tsub_zero, one_mul]
    ring
  have hbn1 :
      bernsteinBasis (n + 1) (n + 1) c * w (n + 1) = w (n + 1) * c ^ (n + 1) := by
    rw [bernsteinBasis_apply]
    simp only [Nat.choose_self, Nat.cast_one, tsub_self, pow_zero, mul_one, one_mul]
    ring
  have hmid :
      (∑ i ∈ Finset.Icc 1 n, bernsteinBasis (n + 1) i c * w i) =
        ∑ i ∈ Finset.Icc 1 n,
          ((n + 1).factorial : ℝ) *
            (unscaledAlpha n c w i * unscaledBeta n c (n + 1 - i)) := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    obtain ⟨hi1, hin⟩ := Finset.mem_Icc.mp hi
    have hik : i ≤ n + 1 := by omega
    have hsub : n + 1 - i ≤ n := by omega
    rw [bernsteinBasis_apply, unscaledAlpha_of_le hin, unscaledBeta_of_le hsub]
    have hchoose :
        ((Nat.choose (n + 1) i : ℝ) * (i.factorial : ℝ) * ((n + 1 - i).factorial : ℝ)) =
          ((n + 1).factorial : ℝ) := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hik
    have hfi : (i.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)
    have hfk : ((n + 1 - i).factorial : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n + 1 - i))
    calc
      (Nat.choose (n + 1) i : ℝ) * c ^ i * (1 - c) ^ (n + 1 - i) * w i
        = ((Nat.choose (n + 1) i : ℝ) * (i.factorial : ℝ) * ((n + 1 - i).factorial : ℝ)) *
            ((w i * c ^ i / (i.factorial : ℝ)) *
              ((1 - c) ^ (n + 1 - i) / ((n + 1 - i).factorial : ℝ))) := by
          field_simp [hfi, hfk]
      _ = ((n + 1).factorial : ℝ) *
            ((w i * c ^ i / (i.factorial : ℝ)) *
              ((1 - c) ^ (n + 1 - i) / ((n + 1 - i).factorial : ℝ))) := by
          rw [hchoose]
  rw [hb0, hbn1, hmid]
  ring

/-- Scaled degree-`+1` update formula (Section 4 extension of Remark 3.4):
for any `s ≠ 0`,
`v_{n+1}(c) = w_0 (1 - c)^{n+1} + s^{-(n+1)} (n + 1)! γ^s_{n+1} + w_{n+1} c^{n+1}`. -/
theorem scalarLeftControlPoint_succ_eq_scaled (n : ℕ) {s : ℝ} (hs : s ≠ 0) (c : ℝ) (w : ℕ → ℝ) :
    scalarLeftControlPoint (n + 1) c w =
      w 0 * (1 - c) ^ (n + 1) +
        s⁻¹ ^ (n + 1) * ((n + 1).factorial : ℝ) * scaledGamma n s c w (n + 1) +
        w (n + 1) * c ^ (n + 1) := by
  rw [scalarLeftControlPoint_succ_eq, scaledGamma_eq_pow_mul_unscaledGamma]
  have hcancel :
      s⁻¹ ^ (n + 1) * ((n + 1).factorial : ℝ) * (s ^ (n + 1) * unscaledGamma n c w (n + 1)) =
        ((n + 1).factorial : ℝ) * unscaledGamma n c w (n + 1) := by
    calc
      s⁻¹ ^ (n + 1) * ((n + 1).factorial : ℝ) * (s ^ (n + 1) * unscaledGamma n c w (n + 1))
        = (s⁻¹ ^ (n + 1) * s ^ (n + 1)) *
            (((n + 1).factorial : ℝ) * unscaledGamma n c w (n + 1)) := by ring
      _ = 1 * (((n + 1).factorial : ℝ) * unscaledGamma n c w (n + 1)) := by
          rw [← mul_pow, inv_mul_cancel₀ hs, one_pow]
      _ = ((n + 1).factorial : ℝ) * unscaledGamma n c w (n + 1) := one_mul _
  rw [hcancel]

/-- Vector form in `EuclideanSpace ℝ (Fin d)` of the scaled degree-`+1` update formula. -/
theorem leftSubdivisionControlPoints_succ_last {d : ℕ} (n : ℕ) {s : ℝ} (hs : s ≠ 0) (c : ℝ)
    (W : Fin (n + 2) → EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    (leftSubdivisionControlPoints (n + 1) c W (Fin.last (n + 1))) j =
      W 0 j * (1 - c) ^ (n + 1) +
        s⁻¹ ^ (n + 1) * ((n + 1).factorial : ℝ) *
          scaledGamma n s c (fun i ↦ if hi : i < n + 1 then W ⟨i, by omega⟩ j else 0) (n + 1) +
        W (Fin.last (n + 1)) j * c ^ (n + 1) := by
  rw [leftSubdivisionControlPoints_coord_eq]
  let wext : ℕ → ℝ := fun i ↦ if hi : i < n + 2 then W ⟨i, hi⟩ j else 0
  let wtrunc : ℕ → ℝ := fun i ↦ if hi : i < n + 1 then W ⟨i, by omega⟩ j else 0
  change scalarLeftControlPoint (n + 1) c wext = _
  rw [scalarLeftControlPoint_succ_eq_scaled n hs c wext]
  have hw0 : wext 0 = W 0 j := by simp [wext]
  have hwn1 : wext (n + 1) = W (Fin.last (n + 1)) j := by
    simp [wext, Fin.last]
  have hgamma : scaledGamma n s c wext (n + 1) = scaledGamma n s c wtrunc (n + 1) := by
    rw [scaledGamma_apply, scaledGamma_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hin : i ≤ n
    · have hi1 : i < n + 1 := Nat.lt_succ_of_le hin
      have hi2 : i < n + 2 := Nat.lt_succ_of_lt hi1
      simp only [scaledAlpha_apply, unscaledAlpha_of_le hin, wext, wtrunc, hi1, hi2, ↓reduceDIte]
    · simp [scaledAlpha_apply, unscaledAlpha_of_gt (Nat.lt_of_not_ge hin)]
  rw [hw0, hwn1, hgamma]

/-! ### Degree-`+2` and General Degree-`+m` Incremental Identities -/

private lemma sum_Ico_succ_right_eq_Icc (a b : ℕ) (f : ℕ → ℝ) :
    ∑ i ∈ Finset.Ico a (b + 1), f i = ∑ i ∈ Finset.Icc a b, f i :=
  Finset.sum_congr (by ext x; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega) fun _ _ ↦ rfl

/-- General degree-`+r` update identity (Remark 3.4 and Corollary 3.5, `1 ≤ r ≤ n`):
`v_{n+r}(c) = s^{-(n+r)} (n+r)! γ^s_{n+r} + ∑_{i < r} B^{n+r}_i(c) w_i +
∑_{i=n+1}^{n+r} B^{n+r}_i(c) w_i`. -/
theorem scalarLeftControlPoint_add_r_eq {n r : ℕ} (hr1 : 1 ≤ r) (hrn : r ≤ n) {s : ℝ} (hs : s ≠ 0)
    (c : ℝ) (w : ℕ → ℝ) :
    scalarLeftControlPoint (n + r) c w =
      s⁻¹ ^ (n + r) * ((n + r).factorial : ℝ) * scaledGamma n s c w (n + r) +
        (∑ i ∈ Finset.range r, bernsteinBasis (n + r) i c * w i) +
        (∑ i ∈ Finset.Icc (n + 1) (n + r), bernsteinBasis (n + r) i c * w i) := by
  rw [scalarLeftControlPoint_apply,
    ← Finset.sum_range_add_sum_Ico _ (by omega : n + 1 ≤ n + r + 1),
    sum_Ico_succ_right_eq_Icc,
    ← Finset.sum_range_add_sum_Ico _ (by omega : r ≤ n + 1),
    sum_Ico_succ_right_eq_Icc]
  have hgamma_split :
      unscaledGamma n c w (n + r) =
        ∑ i ∈ Finset.Icc r n, unscaledAlpha n c w i * unscaledBeta n c (n + r - i) := by
    rw [unscaledGamma_apply,
      ← Finset.sum_range_add_sum_Ico _ (by omega : r ≤ n + r + 1),
      ← Finset.sum_Ico_consecutive _ (by omega : r ≤ n + 1) (by omega : n + 1 ≤ n + r + 1)]
    have hlow :
        (∑ i ∈ Finset.range r, unscaledAlpha n c w i * unscaledBeta n c (n + r - i)) = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      have hir : i < r := Finset.mem_range.mp hi
      rw [unscaledBeta_of_gt (by omega), mul_zero]
    have hhigh :
        (∑ i ∈ Finset.Icc (n + 1) (n + r),
          unscaledAlpha n c w i * unscaledBeta n c (n + r - i)) = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      have hin : n + 1 ≤ i := (Finset.mem_Icc.mp hi).1
      rw [unscaledAlpha_of_gt (by omega), zero_mul]
    have hico : ∀ a b : ℕ, Finset.Ico a (b + 1) = Finset.Icc a b := fun a b ↦ by
      ext x
      simp only [Finset.mem_Ico, Finset.mem_Icc]
      omega
    rw [hico (n + 1) (n + r), hlow, hhigh, zero_add, add_zero, hico r n]
  have hmid :
      (∑ i ∈ Finset.Icc r n, bernsteinBasis (n + r) i c * w i) =
        s⁻¹ ^ (n + r) * ((n + r).factorial : ℝ) * scaledGamma n s c w (n + r) := by
    rw [scaledGamma_eq_pow_mul_unscaledGamma, hgamma_split, mul_assoc]
    simp only [Finset.mul_sum, ← mul_assoc]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    obtain ⟨hir, hin⟩ := Finset.mem_Icc.mp hi
    have hik : i ≤ n + r := by omega
    have hsub : n + r - i ≤ n := by omega
    rw [bernsteinBasis_apply, unscaledAlpha_of_le hin, unscaledBeta_of_le hsub]
    have hchoose :
        ((Nat.choose (n + r) i : ℝ) * (i.factorial : ℝ) * ((n + r - i).factorial : ℝ)) =
          ((n + r).factorial : ℝ) := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hik
    have hfi : (i.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)
    have hfk : ((n + r - i).factorial : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n + r - i))
    have hinv : s⁻¹ ^ (n + r) * s ^ (n + r) = 1 := by
      rw [← mul_pow, inv_mul_cancel₀ hs, one_pow]
    calc
      (Nat.choose (n + r) i : ℝ) * c ^ i * (1 - c) ^ (n + r - i) * w i
        = ((Nat.choose (n + r) i : ℝ) * (i.factorial : ℝ) * ((n + r - i).factorial : ℝ)) *
            ((w i * c ^ i / (i.factorial : ℝ)) *
              ((1 - c) ^ (n + r - i) / ((n + r - i).factorial : ℝ))) := by
          field_simp [hfi, hfk]
      _ = ((n + r).factorial : ℝ) *
            ((w i * c ^ i / (i.factorial : ℝ)) *
              ((1 - c) ^ (n + r - i) / ((n + r - i).factorial : ℝ))) := by
          rw [hchoose]
      _ = (s⁻¹ ^ (n + r) * s ^ (n + r)) *
            (((n + r).factorial : ℝ) *
              ((w i * c ^ i / (i.factorial : ℝ)) *
                ((1 - c) ^ (n + r - i) / ((n + r - i).factorial : ℝ)))) := by
          rw [hinv, one_mul]
      _ = s⁻¹ ^ (n + r) * ((n + r).factorial : ℝ) * s ^ (n + r) *
            (w i * c ^ i / (i.factorial : ℝ)) *
            ((1 - c) ^ (n + r - i) / ((n + r - i).factorial : ℝ)) := by
          ring
  rw [hmid]
  ring

/-- Scaled degree-`+2` update formula specializing Remark 3.4 to `j = 2` (`1 ≤ n`):
`v_{n+2}(c) = w_0(1-c)^{n+2} + (n+2) w_1 c(1-c)^{n+1} + s^{-(n+2)}(n+2)! γ^s_{n+2}
+ (n+2) w_{n+1} c^{n+1}(1-c) + w_{n+2} c^{n+2}`. -/
theorem scalarLeftControlPoint_add_two_eq_scaled {n : ℕ} (hn : 1 ≤ n) {s : ℝ} (hs : s ≠ 0)
    (c : ℝ) (w : ℕ → ℝ) :
    scalarLeftControlPoint (n + 2) c w =
      w 0 * (1 - c) ^ (n + 2) +
        ((n : ℝ) + 2) * w 1 * c * (1 - c) ^ (n + 1) +
        s⁻¹ ^ (n + 2) * ((n + 2).factorial : ℝ) * scaledGamma n s c w (n + 2) +
        ((n : ℝ) + 2) * w (n + 1) * c ^ (n + 1) * (1 - c) +
        w (n + 2) * c ^ (n + 2) := by
  by_cases hn1 : n = 1
  · subst hn1
    rw [scalarLeftControlPoint_apply,
      scaledGamma_eq_zero_of_two_mul_lt (by omega : 2 * 1 < 1 + 2)]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      bernsteinBasis_apply, Nat.reduceAdd, Nat.choose_zero_right, Nat.cast_one, pow_zero,
      tsub_zero, one_mul, Nat.choose_one_right, Nat.cast_ofNat, pow_one, Nat.reduceSub,
      Nat.choose_succ_self_right, Nat.choose_self, tsub_self, mul_one, mul_zero, add_zero]
    ring
  · have hn2 : 2 ≤ n := by omega
    rw [scalarLeftControlPoint_add_r_eq (by omega) hn2 hs c w]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
    have hicc : Finset.Icc (n + 1) (n + 2) = {n + 1, n + 2} := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]
      omega
    rw [hicc, Finset.sum_pair (by omega : n + 1 ≠ n + 2)]
    have hb0 : bernsteinBasis (n + 2) 0 c * w 0 = w 0 * (1 - c) ^ (n + 2) := by
      rw [bernsteinBasis_apply]
      simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, tsub_zero, one_mul]
      ring
    have hb1 :
        bernsteinBasis (n + 2) 1 c * w 1 = ((n : ℝ) + 2) * w 1 * c * (1 - c) ^ (n + 1) := by
      rw [bernsteinBasis_apply]
      simp only [Nat.choose_one_right, pow_one]
      push_cast
      ring
    have hbn1 :
        bernsteinBasis (n + 2) (n + 1) c * w (n + 1) =
          ((n : ℝ) + 2) * w (n + 1) * c ^ (n + 1) * (1 - c) := by
      rw [bernsteinBasis_apply]
      have hsub : n + 2 - (n + 1) = 1 := by omega
      rw [hsub, Nat.choose_succ_self_right]
      simp only [pow_one]
      push_cast
      ring
    have hbn2 :
        bernsteinBasis (n + 2) (n + 2) c * w (n + 2) = w (n + 2) * c ^ (n + 2) := by
      rw [bernsteinBasis_apply]
      simp only [Nat.choose_self, Nat.cast_one, tsub_self, pow_zero, mul_one, one_mul]
      ring
    rw [hb0, hb1, hbn1, hbn2]
    ring

/-- Unscaled degree-`+2` update formula specializing Remark 3.4 to `j = 2` (`1 ≤ n`). -/
theorem scalarLeftControlPoint_add_two_eq {n : ℕ} (hn : 1 ≤ n) (c : ℝ) (w : ℕ → ℝ) :
    scalarLeftControlPoint (n + 2) c w =
      w 0 * (1 - c) ^ (n + 2) +
        ((n : ℝ) + 2) * w 1 * c * (1 - c) ^ (n + 1) +
        ((n + 2).factorial : ℝ) * unscaledGamma n c w (n + 2) +
        ((n : ℝ) + 2) * w (n + 1) * c ^ (n + 1) * (1 - c) +
        w (n + 2) * c ^ (n + 2) := by
  have h := scalarLeftControlPoint_add_two_eq_scaled hn one_ne_zero c w
  simpa [scaledGamma_one] using h

/-! ### Standalone Rescaling and Sharp Boundary Witnesses -/

/-- Standalone witness confirming that the final `f_i * X[i]` rescaling step (`f_i = s^{-i} i!`)
in Algorithm 4.1 (`FastSubdivisionBC-L`) is essential: without multiplying the raw convolution
output `γ^s_i` by `f_i`, for `n = 2`, `c = 1 / 2`, `s = 1`, and scalar control points
`(0, 0, 4)`, `γ^1_2 = 1 / 2 ≠ 1 = v_2`. -/
theorem alg1MissingFactorialRescaling_counterexample :
    let w : ℕ → ℝ := fun i ↦ if i = 2 then 4 else 0
    scaledGamma 2 1 (1 / 2 : ℝ) w 2 = 1 / 2 ∧
      scalarLeftControlPoint 2 (1 / 2 : ℝ) w = 1 ∧
      scaledGamma 2 1 (1 / 2 : ℝ) w 2 ≠ scalarLeftControlPoint 2 (1 / 2 : ℝ) w := by
  intro w
  have hgamma : scaledGamma 2 1 (1 / 2 : ℝ) w 2 = 1 / 2 := by
    rw [scaledGamma_apply]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      scaledAlpha_apply, scaledBeta_apply, one_pow, one_mul,
      unscaledAlpha_of_le (by omega : 0 ≤ 2), unscaledAlpha_of_le (by omega : 1 ≤ 2),
      unscaledAlpha_of_le (by omega : 2 ≤ 2),
      unscaledBeta_of_le (by omega : 2 ≤ 2), unscaledBeta_of_le (by omega : 1 ≤ 2),
      unscaledBeta_of_le (by omega : 0 ≤ 2)]
    simp [w]
    norm_num
  have hv : scalarLeftControlPoint 2 (1 / 2 : ℝ) w = 1 := by
    rw [scalarLeftControlPoint_apply]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      bernsteinBasis_apply]
    simp [w]
    norm_num
  exact ⟨hgamma, hv, by linarith⟩

/-- Standalone witness confirming why Algorithm 4.1 (`FastSubdivisionBC-L`) keeps the local
`IRFFT` output vector `X` separate from the subdivision parameter `c`: for `n = 1`, `c = 1 / 4`,
`s = 1`, and `w = (1 / 2, 0)`, `γ^1_0 = 1 / 2 ≠ 1 / 4 = c`. -/
theorem alg1ParameterShadowing_counterexample :
    let w : ℕ → ℝ := fun i ↦ if i = 0 then (1 / 2 : ℝ) else 0
    scaledGamma 1 1 (1 / 4 : ℝ) w 0 = 1 / 2 ∧
      scaledGamma 1 1 (1 / 4 : ℝ) w 0 ≠ (1 / 4 : ℝ) := by
  intro w
  have hgamma : scaledGamma 1 1 (1 / 4 : ℝ) w 0 = 1 / 2 := by
    rw [scaledGamma_apply]
    simp [scaledAlpha_apply, scaledBeta_apply, w]
  exact ⟨hgamma, by linarith⟩

/-- Sharp boundary witness showing that the hypothesis `1 ≤ n` in the expanded degree-`+2`
specialization (`scalarLeftControlPoint_add_two_eq` / `scalarLeftControlPoint_add_two_eq_scaled`,
specializing the general `1 ≤ j ≤ n` formula of Remark 3.4 to `j = 2`) cannot be relaxed to
`n = 0`: at `n = 0`, the indices `i = 1` and `i = n + 1` coincide, so the expanded five-term
expression double-counts the middle Bernstein term (`1 ≠ 1 / 2` for `c = 1 / 2` and
`(w_0, w_1, w_2) = (0, 1, 0)`). -/
theorem remark2DegTwoOverlap_at_zero_counterexample :
    let w : ℕ → ℝ := fun i ↦ if i = 1 then 1 else 0
    let c : ℝ := 1 / 2
    let remark2Rhs :=
      w 0 * (1 - c) ^ 2 +
        ((0 : ℝ) + 2) * w 1 * c * (1 - c) ^ 1 +
        ((2).factorial : ℝ) * unscaledGamma 0 c w 2 +
        ((0 : ℝ) + 2) * w 1 * c ^ 1 * (1 - c) +
        w 2 * c ^ 2
    remark2Rhs = 1 ∧
      scalarLeftControlPoint 2 c w = 1 / 2 ∧
      remark2Rhs ≠ scalarLeftControlPoint 2 c w := by
  intro w c remark2Rhs
  have hgamma : unscaledGamma 0 c w 2 = 0 := by
    have h := scaledGamma_eq_zero_of_two_mul_lt (n := 0) (k := 2) (by omega) 1 c w
    simpa [scaledGamma_one] using h
  have hrhs : remark2Rhs = 1 := by
    unfold remark2Rhs
    rw [hgamma]
    simp [w, c]
    norm_num
  have hv : scalarLeftControlPoint 2 c w = 1 / 2 := by
    rw [scalarLeftControlPoint_apply]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      bernsteinBasis_apply]
    simp [w, c]
    norm_num
  exact ⟨hrhs, hv, by linarith⟩

end Papers.arxiv_2509_15691
