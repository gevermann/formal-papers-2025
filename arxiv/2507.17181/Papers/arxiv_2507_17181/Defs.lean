module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Xiance Tian, Penghui Wang, Zeyou Zhu, "The norms for symmetric and antisymmetric tensor products of
the weighted shift operators", arXiv:2507.17181 (Canadian Journal of Mathematics, 2026-01-26,
DOI: https://doi.org/10.4153/s0008414x26101990), https://arxiv.org/abs/2507.17181.
Original paper copyright (c) 2026 Xiance Tian, Penghui Wang, and Zeyou Zhu, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import PaperLib.Analysis.InnerProductSpace.DiagonalNorm

/-!
# Weighted Shift Operators and Weight Regularity

Foundational definitions and weighted-shift operator infrastructure for
*The norms for symmetric and antisymmetric tensor products of the weighted shift operators*
(`Norms_of_symmetric_tensor_of_operators-final-version.tex`).

## Main declarations

* Boundedness: `Papers.arxiv_2507_17181.bddAbove_range_norm_of_tendsto`,
  `Papers.arxiv_2507_17181.bddAbove_range_norm_const`,
  `Papers.arxiv_2507_17181.bddAbove_range_norm_of_bddAbove_le`,
  `Papers.arxiv_2507_17181.bddAbove_range_norm_smul`.
* Zero extensions: `Papers.arxiv_2507_17181.extWeight`, `Papers.arxiv_2507_17181.extBasis`,
  `Papers.arxiv_2507_17181.inner_extBasis_ofNat`.
* Shift products & minima: `Papers.arxiv_2507_17181.shiftBeta`,
  `Papers.arxiv_2507_17181.shiftBeta_neg_of_le`,
  `Papers.arxiv_2507_17181.shiftBeta_eq_zero_of_add_lt`,
  `Papers.arxiv_2507_17181.norm_shiftBeta_le_pow`, `Papers.arxiv_2507_17181.shiftBeta_smul`,
  `Papers.arxiv_2507_17181.shiftBeta_const_one`, `Papers.arxiv_2507_17181.shiftGamma`,
  `Papers.arxiv_2507_17181.pow_le_norm_shiftBeta_of_shiftGamma_neg`,
  `Papers.arxiv_2507_17181.pow_lt_norm_shiftBeta_of_shiftGamma_neg`,
  `Papers.arxiv_2507_17181.one_sub_pow_le_norm_shiftBeta_of_shiftGamma_neg`,
  `Papers.arxiv_2507_17181.le_add_natAbs_of_shiftGamma_neg_le`.
* Regularity: `Papers.arxiv_2507_17181.IsRegularWeight`,
  `Papers.arxiv_2507_17181.isRegularWeight_iff_norm_le`,
  `Papers.arxiv_2507_17181.isRegularWeight_const_one`,
  `Papers.arxiv_2507_17181.isRegularWeight_smul`,
  `Papers.arxiv_2507_17181.eq_zero_of_isRegularWeight_tendsto_zero`.
* Shifts & signed powers: `Papers.arxiv_2507_17181.weightedShift`,
  `Papers.arxiv_2507_17181.weightedShift_basis`,
  `Papers.arxiv_2507_17181.weightedShift_pow_basis`,
  `Papers.arxiv_2507_17181.norm_weightedShift`,
  `Papers.arxiv_2507_17181.norm_weightedShift_pow`,
  `Papers.arxiv_2507_17181.norm_weightedShift_pow_of_isRegularWeight`,
  `Papers.arxiv_2507_17181.weightedShiftPow`, `Papers.arxiv_2507_17181.weightedShiftPow_basis`,
  `Papers.arxiv_2507_17181.weightedShiftPow_smul`,
  `Papers.arxiv_2507_17181.norm_weightedShiftPow`,
  `Papers.arxiv_2507_17181.weightedShiftPow_adjoint`.
* Unilateral & tail projections: `Papers.arxiv_2507_17181.unilateralShift`,
  `Papers.arxiv_2507_17181.unilateralShiftPow`, `Papers.arxiv_2507_17181.tailSubspace`,
  `Papers.arxiv_2507_17181.tailProj`, `Papers.arxiv_2507_17181.basis_mem_tailSubspace`,
  `Papers.arxiv_2507_17181.tailProj_basis`,
  `Papers.arxiv_2507_17181.tendsto_opNorm_weightedShiftPow_sub_unilateralShiftPow_comp_tailProj`.
* Non-vacuity witnesses: `Papers.arxiv_2507_17181.weightedShift_witness_lp`,
  `Papers.arxiv_2507_17181.not_isRegularWeight_spike_witness`.

## Source correspondence

* Section 1: `IsRegularWeight`, `isRegularWeight_iff_norm_le`,
  `weightedShift`, `unilateralShift`, `norm_weightedShift_pow_of_isRegularWeight`.
* Section 2 (`\label{eq1}`, L232):
  `extWeight`, `extBasis`, `shiftBeta`, `shiftGamma`, `weightedShiftPow`,
  `pow_le_norm_shiftBeta_of_shiftGamma_neg`, `le_add_natAbs_of_shiftGamma_neg_le`.
* Section 3 (Case 2.2 tail approximation): `tailSubspace`, `tailProj`,
  `tendsto_opNorm_weightedShiftPow_sub_unilateralShiftPow_comp_tailProj`.

## Formalization Notes

None for the definitions and preliminary operator properties formalized in this module. Note: for
the index bound in `\label{lemma2.6}`, `le_add_natAbs_of_shiftGamma_neg_le` establishes the sharp
bound `j ≤ N + l.natAbs` from `∀ m > N, 1 - ε < ‖α m‖`, and
`one_sub_pow_le_norm_shiftBeta_of_shiftGamma_neg` records the non-strict inequality `≤` (equality
at `l = 0`, with strict `<` for `l ≠ 0` in `pow_lt_norm_shiftBeta_of_shiftGamma_neg`).
-/

@[expose] public section

noncomputable section

open scoped ENNReal InnerProduct InnerProductSpace Topology

namespace Papers.arxiv_2507_17181

/-! ### Weight boundedness helpers -/

section WeightBounds

/-- A convergent complex weight sequence has bounded norm range. -/
theorem bddAbove_range_norm_of_tendsto {α : ℕ → ℂ} {μ : ℂ}
    (hα : Filter.Tendsto α Filter.atTop (𝓝 μ)) : BddAbove (Set.range fun k ↦ ‖α k‖) :=
  hα.norm.bddAbove_range

/-- A constant complex weight sequence has bounded norm range. -/
theorem bddAbove_range_norm_const (c : ℂ) : BddAbove (Set.range fun _ : ℕ ↦ ‖c‖) := by
  rw [Set.range_const]; exact bddAbove_singleton

/-- If `‖β k‖ ≤ ‖α k‖` everywhere and `α` has bounded norm range, so does `β`. -/
theorem bddAbove_range_norm_of_bddAbove_le {α β : ℕ → ℂ}
    (hα : BddAbove (Set.range fun k ↦ ‖α k‖)) (hle : ∀ k, ‖β k‖ ≤ ‖α k‖) :
    BddAbove (Set.range fun k ↦ ‖β k‖) :=
  let ⟨M, hM⟩ := hα; ⟨M, by rintro _ ⟨k, rfl⟩; exact (hle k).trans (hM ⟨k, rfl⟩)⟩

/-- Scaling a weight sequence by `c : ℂ` preserves boundedness of its norm range. -/
theorem bddAbove_range_norm_smul (c : ℂ) {α : ℕ → ℂ}
    (hα : BddAbove (Set.range fun k ↦ ‖α k‖)) :
    BddAbove (Set.range fun k ↦ ‖(c • α) k‖) :=
  let ⟨M, hM⟩ := hα
  ⟨‖c‖ * M, by rintro _ ⟨k, rfl⟩; simpa [Pi.smul_apply, norm_smul] using
    mul_le_mul_of_nonneg_left (hM ⟨k, rfl⟩) (norm_nonneg c)⟩

end WeightBounds

/-! ### Zero-extension conventions -/

section ZeroExtension

/-- Zero-extension of a weight sequence `α : ℕ → ℂ` to `ℤ` (`α z = 0` for `z < 0`). -/
def extWeight (α : ℕ → ℂ) (z : ℤ) : ℂ := if 0 ≤ z then α z.toNat else 0
theorem extWeight_def (α : ℕ → ℂ) (z : ℤ) : extWeight α z = if 0 ≤ z then α z.toNat else 0 := rfl
@[simp, grind =] theorem extWeight_ofNat (α : ℕ → ℂ) (n : ℕ) : extWeight α (n : ℤ) = α n := by
  simp [extWeight]
@[simp] theorem extWeight_zero (α : ℕ → ℂ) : extWeight α 0 = α 0 := by simp [extWeight]
@[simp] theorem extWeight_neg (α : ℕ → ℂ) {z : ℤ} (hz : z < 0) : extWeight α z = 0 :=
  ite_eq_right_iff.mpr fun h ↦ absurd h (not_le_of_gt hz)
private lemma extWeight_smul (c : ℂ) (α : ℕ → ℂ) (z : ℤ) :
    extWeight (c • α) z = c * extWeight α z := by
  rw [extWeight_def, extWeight_def]; split_ifs <;> simp [Pi.smul_apply, smul_eq_mul]
private lemma norm_extWeight_le {α : ℕ → ℂ} {C : ℝ} (hC : ∀ k : ℕ, ‖α k‖ ≤ C) (z : ℤ) :
    ‖extWeight α z‖ ≤ C := by
  rw [extWeight_def]; split_ifs
  · exact hC _
  · simpa using (norm_nonneg (α 0)).trans (hC 0)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Zero-extension of a Hilbert basis `e : HilbertBasis ℕ ℂ H` to `ℤ` (`e z = 0` for `z < 0`). -/
def extBasis (e : HilbertBasis ℕ ℂ H) (z : ℤ) : H := if 0 ≤ z then e z.toNat else 0
theorem extBasis_def (e : HilbertBasis ℕ ℂ H) (z : ℤ) :
    extBasis e z = if 0 ≤ z then e z.toNat else 0 := rfl
@[simp, grind =] theorem extBasis_ofNat (e : HilbertBasis ℕ ℂ H) (n : ℕ) :
    extBasis e (n : ℤ) = e n := by simp [extBasis]
@[simp] theorem extBasis_zero (e : HilbertBasis ℕ ℂ H) : extBasis e 0 = e 0 := by simp [extBasis]
@[simp] theorem extBasis_neg (e : HilbertBasis ℕ ℂ H) {z : ℤ} (hz : z < 0) : extBasis e z = 0 :=
  ite_eq_right_iff.mpr fun h ↦ absurd h (not_le_of_gt hz)

/-- Inner product between the zero-extended basis vector `extBasis e z` and `e n`. -/
theorem inner_extBasis_ofNat (e : HilbertBasis ℕ ℂ H) (z : ℤ) (n : ℕ) :
    ⟪extBasis e z, e n⟫_ℂ = if z = (n : ℤ) then (1 : ℂ) else 0 := by
  rw [extBasis_def]; by_cases hz : 0 ≤ z
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hz h)]
    by_cases hzn : z = (n : ℤ)
    · rw [show z.toNat = n by omega, ite_eq_left_iff.mpr (fun h ↦ absurd hzn h),
        orthonormal_iff_ite.mp e.orthonormal, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hzn), orthonormal_iff_ite.mp e.orthonormal,
        ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega : z.toNat ≠ n))]
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hz),
      ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega : z ≠ (n : ℤ))), inner_zero_left]

end ZeroExtension

/-! ### Shift weight products `shiftBeta` and minima `shiftGamma` -/

section ShiftBetaGamma

/-- Weight product `\beta_{i,t}` along a shift of `t : ℤ` steps starting at `i : ℕ`. -/
def shiftBeta (α : ℕ → ℂ) (i : ℕ) (t : ℤ) : ℂ :=
  if 0 ≤ t then ∏ m ∈ Finset.range t.toNat, α (i + m)
  else ∏ m ∈ Finset.range (-t).toNat, star (extWeight α ((i : ℤ) - 1 - (m : ℤ)))

theorem shiftBeta_def (α : ℕ → ℂ) (i : ℕ) (t : ℤ) :
    shiftBeta α i t =
      if 0 ≤ t then ∏ m ∈ Finset.range t.toNat, α (i + m)
      else ∏ m ∈ Finset.range (-t).toNat, star (extWeight α ((i : ℤ) - 1 - (m : ℤ))) := rfl

@[simp] theorem shiftBeta_zero (α : ℕ → ℂ) (i : ℕ) : shiftBeta α i 0 = 1 := by simp [shiftBeta]
/-- Formula for `shiftBeta` at a nonnegative integer shift `(n : ℤ)`. -/
theorem shiftBeta_ofNat (α : ℕ → ℂ) (i n : ℕ) :
    shiftBeta α i (n : ℤ) = ∏ m ∈ Finset.range n, α (i + m) := by simp [shiftBeta]

/-- Formula for `shiftBeta` at a nonpositive shift `t ≤ 0` when `(-t).toNat ≤ i`. -/
theorem shiftBeta_neg_of_le (α : ℕ → ℂ) {i : ℕ} {t : ℤ} (ht : t ≤ 0) (hi : (-t).toNat ≤ i) :
    shiftBeta α i t = ∏ m ∈ Finset.range (-t).toNat, star (α (i - 1 - m)) := by
  rcases eq_or_lt_of_le ht with rfl | hlt
  · simp
  · rw [shiftBeta_def, ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le_of_gt hlt))]
    refine Finset.prod_congr rfl fun m hm ↦ ?_
    rw [Finset.mem_range] at hm
    rw [extWeight_def, ite_eq_left_iff.mpr (fun h ↦ absurd (by omega : 0 ≤ (i : ℤ) - 1 - m) h),
      show ((i : ℤ) - 1 - (m : ℤ)).toNat = i - 1 - m by omega]

/-- `shiftBeta α i t` vanishes whenever `(i : ℤ) + t < 0`. -/
theorem shiftBeta_eq_zero_of_add_lt (α : ℕ → ℂ) {i : ℕ} {t : ℤ} (h : (i : ℤ) + t < 0) :
    shiftBeta α i t = 0 := by
  rw [shiftBeta_def, ite_eq_right_iff.mpr (fun hle ↦ absurd hle (by omega))]
  refine Finset.prod_eq_zero (Finset.mem_range.mpr (by omega : i < (-t).toNat)) ?_
  rw [extWeight_neg α (by omega : (i : ℤ) - 1 - (i : ℤ) < 0), star_zero]

/-- Pointwise bound `‖shiftBeta α i t‖ ≤ C ^ t.natAbs` when `∀ k, ‖α k‖ ≤ C`. -/
theorem norm_shiftBeta_le_pow {α : ℕ → ℂ} {C : ℝ} (hC : ∀ k : ℕ, ‖α k‖ ≤ C)
    (i : ℕ) (t : ℤ) : ‖shiftBeta α i t‖ ≤ C ^ t.natAbs := by
  rw [shiftBeta_def]; split_ifs with ht
  · rw [norm_prod, ← show t.toNat = t.natAbs by omega]
    calc ∏ m ∈ Finset.range t.toNat, ‖α (i + m)‖ ≤ ∏ _m ∈ Finset.range t.toNat, C :=
          Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun m _ ↦ hC (i + m)
      _ = C ^ t.toNat := by simp
  · rw [norm_prod, ← show (-t).toNat = t.natAbs by omega]
    calc ∏ m ∈ Finset.range (-t).toNat, ‖star (extWeight α ((i : ℤ) - 1 - (m : ℤ)))‖
        ≤ ∏ _m ∈ Finset.range (-t).toNat, C :=
          Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun m _ ↦
            by rw [norm_star]; exact norm_extWeight_le hC _
      _ = C ^ (-t).toNat := by simp

/-- Scaling property of `shiftBeta` under scalar multiplication of the weight sequence. -/
theorem shiftBeta_smul (c : ℂ) (α : ℕ → ℂ) (i : ℕ) (t : ℤ) :
    shiftBeta (c • α) i t = (if 0 ≤ t then c else star c) ^ t.natAbs * shiftBeta α i t := by
  rw [shiftBeta_def, shiftBeta_def]; split_ifs with ht
  · simp only [Pi.smul_apply, smul_eq_mul, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_range, show t.toNat = t.natAbs by omega]
  · have hprod :
        (∏ m ∈ Finset.range (-t).toNat, star (extWeight (c • α) ((i : ℤ) - 1 - (m : ℤ)))) =
        ∏ m ∈ Finset.range (-t).toNat, star c * star (extWeight α ((i : ℤ) - 1 - (m : ℤ))) :=
      Finset.prod_congr rfl fun m _ ↦ by rw [extWeight_smul, star_mul']
    rw [hprod, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range,
      show (-t).toNat = t.natAbs by omega]

/-- For the constant weight `1`, `shiftBeta` is `1` when `0 ≤ (i : ℤ) + t` and `0` otherwise. -/
theorem shiftBeta_const_one (i : ℕ) (t : ℤ) :
    shiftBeta (fun _ ↦ 1) i t = if 0 ≤ (i : ℤ) + t then 1 else 0 := by
  split_ifs with h
  · by_cases ht : 0 ≤ t
    · rw [shiftBeta_def, ite_eq_left_iff.mpr (fun hle ↦ absurd ht hle)]
      exact Finset.prod_eq_one fun _ _ ↦ rfl
    · rw [shiftBeta_neg_of_le _ (le_of_not_ge ht) (by omega)]
      exact Finset.prod_eq_one fun _ _ ↦ star_one ℂ
  · exact shiftBeta_eq_zero_of_add_lt _ (lt_of_not_ge h)

/-- Minimum modulus `\Gamma_{i,t}` along the shift window of `t : ℤ` steps from `i : ℕ`,
defined via `Finset.inf'` on nonempty image sets. -/
def shiftGamma (α : ℕ → ℂ) (i : ℕ) (t : ℤ) : ℝ :=
  if h : t = 0 then 1
  else if hpos : 0 < t then
    Finset.inf' ((Finset.range t.toNat).image fun m ↦ ‖α (i + m)‖)
      ((Finset.nonempty_range_iff.mpr (by omega)).image _) id
  else
    Finset.inf' ((Finset.range (-t).toNat).image fun m : ℕ ↦ ‖extWeight α ((i : ℤ) - 1 - m)‖)
      ((Finset.nonempty_range_iff.mpr (by omega)).image _) id

theorem shiftGamma_def (α : ℕ → ℂ) (i : ℕ) (t : ℤ) :
    shiftGamma α i t = if h : t = 0 then 1 else if hpos : 0 < t then
      Finset.inf' ((Finset.range t.toNat).image fun m ↦ ‖α (i + m)‖)
        ((Finset.nonempty_range_iff.mpr (by omega)).image _) id
    else Finset.inf' ((Finset.range (-t).toNat).image fun m : ℕ ↦ ‖extWeight α ((i : ℤ) - 1 - m)‖)
        ((Finset.nonempty_range_iff.mpr (by omega)).image _) id := rfl

@[simp] theorem shiftGamma_zero (α : ℕ → ℂ) (i : ℕ) : shiftGamma α i 0 = 1 := by simp [shiftGamma]

private lemma shiftGamma_pos_eq (α : ℕ → ℂ) (i : ℕ) {t : ℤ} (ht : 0 < t) :
    shiftGamma α i t = (Finset.range t.toNat).inf'
      (Finset.nonempty_range_iff.mpr (by omega)) (fun m ↦ ‖α (i + m)‖) := by
  rw [shiftGamma_def]; simp only [ht.ne', ↓reduceDIte, ht, Finset.inf'_image]; rfl

private lemma shiftGamma_neg_eq (α : ℕ → ℂ) (i : ℕ) {t : ℤ} (ht : t < 0) :
    shiftGamma α i t = (Finset.range (-t).toNat).inf'
      (Finset.nonempty_range_iff.mpr (by omega)) (fun m : ℕ ↦ ‖extWeight α ((i : ℤ) - 1 - m)‖) := by
  rw [shiftGamma_def]; simp only [ht.ne, ↓reduceDIte, not_lt_of_gt ht, Finset.inf'_image]; rfl

/-- `shiftGamma α i t` is always nonnegative. -/
theorem shiftGamma_nonneg (α : ℕ → ℂ) (i : ℕ) (t : ℤ) : 0 ≤ shiftGamma α i t := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · rw [shiftGamma_neg_eq α i ht]; exact (Finset.le_inf'_iff _ _).mpr fun _ _ ↦ norm_nonneg _
  · simp
  · rw [shiftGamma_pos_eq α i ht]; exact (Finset.le_inf'_iff _ _).mpr fun _ _ ↦ norm_nonneg _

/-- For `0 < t`, `shiftGamma α i t` is bounded above by `‖α (i + m)‖` for each `m < t.toNat`. -/
theorem shiftGamma_le_norm_pos (α : ℕ → ℂ) (i : ℕ) {t : ℤ} (ht : 0 < t)
    {m : ℕ} (hm : m < t.toNat) : shiftGamma α i t ≤ ‖α (i + m)‖ := by
  rw [shiftGamma_pos_eq α i ht]
  exact Finset.inf'_le (fun m ↦ ‖α (i + m)‖) (Finset.mem_range.mpr hm)

/-- For `t < 0`, `shiftGamma α i t` is bounded above by `‖extWeight α ((i : ℤ) - 1 - m)‖`
for each `m < (-t).toNat`. -/
theorem shiftGamma_le_norm_neg (α : ℕ → ℂ) (i : ℕ) {t : ℤ} (ht : t < 0)
    {m : ℕ} (hm : m < (-t).toNat) :
    shiftGamma α i t ≤ ‖extWeight α ((i : ℤ) - 1 - (m : ℤ))‖ := by
  rw [shiftGamma_neg_eq α i ht]
  exact Finset.inf'_le (fun m : ℕ ↦ ‖extWeight α ((i : ℤ) - 1 - m)‖) (Finset.mem_range.mpr hm)

/-- Characterization of `r < shiftGamma α i t` when `0 < t`. -/
theorem lt_shiftGamma_pos_iff (α : ℕ → ℂ) (i : ℕ) {t : ℤ} (ht : 0 < t) (r : ℝ) :
    r < shiftGamma α i t ↔ ∀ m < t.toNat, r < ‖α (i + m)‖ := by
  rw [shiftGamma_pos_eq α i ht, Finset.lt_inf'_iff]; simp only [Finset.mem_range]

/-- Characterization of `r < shiftGamma α i t` when `t < 0`. -/
theorem lt_shiftGamma_neg_iff (α : ℕ → ℂ) (i : ℕ) {t : ℤ} (ht : t < 0) (r : ℝ) :
    r < shiftGamma α i t ↔ ∀ m < (-t).toNat, r < ‖extWeight α ((i : ℤ) - 1 - (m : ℤ))‖ := by
  rw [shiftGamma_neg_eq α i ht, Finset.lt_inf'_iff]; simp only [Finset.mem_range]

private lemma le_norm_shiftBeta_factors_of_shiftGamma_neg {α : ℕ → ℂ} {i : ℕ} {l : ℤ}
    (hil : 0 ≤ (i : ℤ) + l) :
    (0 < l → ∀ m < l.toNat, shiftGamma α ((i : ℤ) + l).toNat (-l) ≤ ‖α (i + m)‖) ∧
    (l < 0 → ∀ m < (-l).toNat, shiftGamma α ((i : ℤ) + l).toNat (-l) ≤ ‖α (i - 1 - m)‖) := by
  refine ⟨fun hl m hm ↦ ?_, fun hl m hm ↦ ?_⟩
  · have hle := shiftGamma_le_norm_neg α ((i : ℤ) + l).toNat (by omega)
      (by omega : l.toNat - 1 - m < (-(-l)).toNat)
    rwa [show (((i : ℤ) + l).toNat : ℤ) - 1 - ((l.toNat - 1 - m : ℕ) : ℤ) = (i + m : ℕ) by omega,
      extWeight_ofNat] at hle
  · have hle := shiftGamma_le_norm_pos α ((i : ℤ) + l).toNat (by omega)
      (by omega : (-l).toNat - 1 - m < (-l).toNat)
    rwa [show ((i : ℤ) + l).toNat + ((-l).toNat - 1 - m) = i - 1 - m by omega] at hle

private lemma pow_lt_prod_of_forall_lt {s : Finset ℕ} (hs : s.Nonempty) {f : ℕ → ℝ} {r : ℝ}
    (hr : 0 ≤ r) (hf : ∀ m ∈ s, r < f m) : r ^ s.card < ∏ m ∈ s, f m := by
  rcases eq_or_lt_of_le hr with rfl | hrpos
  · rw [zero_pow hs.card_ne_zero]; exact Finset.prod_pos fun m hm ↦ hf m hm
  · calc r ^ s.card = ∏ _m ∈ s, r := by simp
      _ < ∏ m ∈ s, f m := Finset.prod_lt_prod_of_nonempty₀ (fun _ _ ↦ hrpos) hf hs

/-- Lower bound on `‖shiftBeta α i l‖` in terms of `shiftGamma α ((i : ℤ) + l).toNat (-l)`
whenever `0 ≤ (i : ℤ) + l`. -/
theorem pow_le_norm_shiftBeta_of_shiftGamma_neg {α : ℕ → ℂ} {i : ℕ} {l : ℤ} {r : ℝ}
    (hr : 0 ≤ r) (hil : 0 ≤ (i : ℤ) + l) (hγ : r ≤ shiftGamma α ((i : ℤ) + l).toNat (-l)) :
    r ^ l.natAbs ≤ ‖shiftBeta α i l‖ := by
  rcases lt_trichotomy l 0 with hl | rfl | hl
  · rw [shiftBeta_neg_of_le α hl.le (by omega), norm_prod, ← show (-l).toNat = l.natAbs by omega]
    calc r ^ (-l).toNat = ∏ _m ∈ Finset.range (-l).toNat, r := by simp
      _ ≤ ∏ m ∈ Finset.range (-l).toNat, ‖star (α (i - 1 - m))‖ :=
          Finset.prod_le_prod₀ (fun _ _ ↦ hr) fun m hm ↦ by
            rw [norm_star]; exact hγ.trans
              ((le_norm_shiftBeta_factors_of_shiftGamma_neg hil).2 hl m (Finset.mem_range.mp hm))
  · simp
  · rw [shiftBeta_def, ite_eq_left_iff.mpr (fun h ↦ absurd hl.le h), norm_prod,
      ← show l.toNat = l.natAbs by omega]
    calc r ^ l.toNat = ∏ _m ∈ Finset.range l.toNat, r := by simp
      _ ≤ ∏ m ∈ Finset.range l.toNat, ‖α (i + m)‖ :=
          Finset.prod_le_prod₀ (fun _ _ ↦ hr) fun m hm ↦ hγ.trans
            ((le_norm_shiftBeta_factors_of_shiftGamma_neg hil).1 hl m (Finset.mem_range.mp hm))

/-- Strict lower bound on `‖shiftBeta α i l‖` when `l ≠ 0` and
`r < shiftGamma α ((i : ℤ) + l).toNat (-l)`. -/
theorem pow_lt_norm_shiftBeta_of_shiftGamma_neg {α : ℕ → ℂ} {i : ℕ} {l : ℤ} (hl0 : l ≠ 0)
    {r : ℝ} (hr : 0 ≤ r) (hil : 0 ≤ (i : ℤ) + l)
    (hγ : r < shiftGamma α ((i : ℤ) + l).toNat (-l)) : r ^ l.natAbs < ‖shiftBeta α i l‖ := by
  rcases lt_or_gt_of_ne hl0 with hl | hl
  · have hne : (Finset.range (-l).toNat).Nonempty := Finset.nonempty_range_iff.mpr (by omega)
    rw [shiftBeta_neg_of_le α hl.le (by omega), norm_prod]
    calc r ^ l.natAbs = r ^ (Finset.range (-l).toNat).card := by
          rw [Finset.card_range, show (-l).toNat = l.natAbs by omega]
      _ < ∏ m ∈ Finset.range (-l).toNat, ‖star (α (i - 1 - m))‖ :=
          pow_lt_prod_of_forall_lt hne hr fun m hm ↦ by
            rw [norm_star]; exact hγ.trans_le
              ((le_norm_shiftBeta_factors_of_shiftGamma_neg hil).2 hl m (Finset.mem_range.mp hm))
  · have hne : (Finset.range l.toNat).Nonempty := Finset.nonempty_range_iff.mpr (by omega)
    rw [shiftBeta_def, ite_eq_left_iff.mpr (fun h ↦ absurd hl.le h), norm_prod]
    calc r ^ l.natAbs = r ^ (Finset.range l.toNat).card := by
          rw [Finset.card_range, show l.toNat = l.natAbs by omega]
      _ < ∏ m ∈ Finset.range l.toNat, ‖α (i + m)‖ :=
          pow_lt_prod_of_forall_lt hne hr fun m hm ↦ hγ.trans_le
            ((le_norm_shiftBeta_factors_of_shiftGamma_neg hil).1 hl m (Finset.mem_range.mp hm))

/-- Non-strict lower bound `(1 - ε) ^ l.natAbs ≤ ‖shiftBeta α i l‖` when `0 < ε < 1` and
`1 - ε < shiftGamma α ((i : ℤ) + l).toNat (-l)` (equality holds at `l = 0`). -/
theorem one_sub_pow_le_norm_shiftBeta_of_shiftGamma_neg {α : ℕ → ℂ} {i : ℕ} {l : ℤ} {ε : ℝ}
    (hε1 : ε ≤ 1) (hil : 0 ≤ (i : ℤ) + l)
    (hγ : 1 - ε < shiftGamma α ((i : ℤ) + l).toNat (-l)) :
    (1 - ε) ^ l.natAbs ≤ ‖shiftBeta α i l‖ :=
  pow_le_norm_shiftBeta_of_shiftGamma_neg (sub_nonneg.mpr hε1) hil hγ.le

/-- Index bound from a small-tail violation of `shiftGamma`: if `1 - ε < ‖α m‖` for all `m > N`
with `0 < ε`, and `shiftGamma α j (-l) ≤ 1 - ε`, then `l ≠ 0` and `j ≤ N + l.natAbs`. -/
theorem le_add_natAbs_of_shiftGamma_neg_le {α : ℕ → ℂ} {ε : ℝ} (hε : 0 < ε)
    {N j : ℕ} {l : ℤ} (hα : ∀ m > N, 1 - ε < ‖α m‖) (hγ : shiftGamma α j (-l) ≤ 1 - ε) :
    l ≠ 0 ∧ j ≤ N + l.natAbs := by
  rcases lt_trichotomy l 0 with hl | rfl | hl
  · refine ⟨hl.ne, ?_⟩
    rw [shiftGamma_pos_eq α j (by omega), Finset.inf'_le_iff] at hγ
    obtain ⟨m, -, hm⟩ := hγ
    have hjm : j + m ≤ N := by_contra fun hgt ↦
      absurd (hα (j + m) (Nat.lt_of_not_le hgt)) (not_lt_of_ge hm)
    omega
  · simp only [neg_zero, shiftGamma_zero] at hγ; linarith
  · refine ⟨hl.ne', ?_⟩
    rw [shiftGamma_neg_eq α j (by omega), Finset.inf'_le_iff] at hγ
    obtain ⟨m, hmrange, hm⟩ := hγ
    rw [Finset.mem_range] at hmrange
    by_cases hsign : (j : ℤ) - 1 - (m : ℤ) < 0
    · omega
    · have hnn : 0 ≤ (j : ℤ) - 1 - (m : ℤ) := le_of_not_gt hsign
      rw [extWeight_def, ite_eq_left_iff.mpr (fun h ↦ absurd hnn h)] at hm
      have hk : ((j : ℤ) - 1 - (m : ℤ)).toNat ≤ N := by_contra fun hgt ↦
        absurd (hα _ (Nat.lt_of_not_le hgt)) (not_lt_of_ge hm)
      omega

end ShiftBetaGamma

/-! ### Regular weight sequences -/

section RegularWeight

/-- A weight sequence `α : ℕ → ℂ` is **regular** if `lim_{i → ∞} ‖α i‖` exists and bounds
`‖α m‖` from above for every `m : ℕ`. -/
def IsRegularWeight (α : ℕ → ℂ) : Prop :=
  ∃ L : ℝ, Filter.Tendsto (fun i ↦ ‖α i‖) Filter.atTop (𝓝 L) ∧ ∀ m : ℕ, ‖α m‖ ≤ L

theorem isRegularWeight_def (α : ℕ → ℂ) :
    IsRegularWeight α =
      (∃ L : ℝ, Filter.Tendsto (fun i ↦ ‖α i‖) Filter.atTop (𝓝 L) ∧ ∀ m : ℕ, ‖α m‖ ≤ L) := rfl

/-- When `α` converges to `μ`, `IsRegularWeight α` holds iff `‖α m‖ ≤ ‖μ‖` for all `m`. -/
theorem isRegularWeight_iff_norm_le {α : ℕ → ℂ} {μ : ℂ}
    (hα : Filter.Tendsto α Filter.atTop (𝓝 μ)) :
    IsRegularWeight α ↔ ∀ m : ℕ, ‖α m‖ ≤ ‖μ‖ := by
  refine ⟨fun ⟨L, hL, hle⟩ m ↦ ?_, fun hle ↦ ⟨‖μ‖, hα.norm, hle⟩⟩
  rw [← tendsto_nhds_unique hL hα.norm]; exact hle m

/-- The constant weight `1` is regular. -/
theorem isRegularWeight_const_one : IsRegularWeight (fun _ : ℕ ↦ (1 : ℂ)) :=
  ⟨1, by simp, fun _ ↦ by simp⟩

/-- Scaling by any `c : ℂ` preserves weight regularity. -/
theorem isRegularWeight_smul {α : ℕ → ℂ} (hα : IsRegularWeight α) (c : ℂ) :
    IsRegularWeight (c • α) :=
  let ⟨L, hL, hle⟩ := hα
  ⟨‖c‖ * L, by simpa [Pi.smul_apply, norm_smul] using tendsto_const_nhds.mul hL, fun m ↦ by
    simpa [Pi.smul_apply, norm_smul] using mul_le_mul_of_nonneg_left (hle m) (norm_nonneg c)⟩

/-- A regular weight converging to `0` vanishes identically. -/
theorem eq_zero_of_isRegularWeight_tendsto_zero {α : ℕ → ℂ}
    (hreg : IsRegularWeight α) (hα : Filter.Tendsto α Filter.atTop (𝓝 0)) : α = 0 := by
  have hle := (isRegularWeight_iff_norm_le hα).mp hreg
  ext m; exact norm_eq_zero.mp (le_antisymm (by simpa using hle m) (norm_nonneg _))

end RegularWeight

/-! ### Weighted shift operators and signed powers -/

section WeightedShiftBase

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

private lemma clm_ext_basis {H' : Type*} [NormedAddCommGroup H'] [NormedSpace ℂ H']
    (e : HilbertBasis ℕ ℂ H) {T₁ T₂ : H →L[ℂ] H'} (h : ∀ i, T₁ (e i) = T₂ (e i)) : T₁ = T₂ := by
  ext x
  have h1 : HasSum (fun i ↦ e.repr x i • T₁ (e i)) (T₁ x) := by
    simpa only [Function.comp_def, map_smul] using (e.hasSum_repr x).map T₁ T₁.continuous
  have h2 : HasSum (fun i ↦ e.repr x i • T₁ (e i)) (T₂ x) := by
    simpa only [Function.comp_def, map_smul, h] using (e.hasSum_repr x).map T₂ T₂.continuous
  exact h1.unique h2

private lemma repr_symm_single_smul (e : HilbertBasis ℕ ℂ H) (j : ℕ) (c : ℂ) :
    (e.repr.symm : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] H) (lp.single 2 j c) = c • e j := by
  have hs : lp.single (E := fun _ : ℕ ↦ ℂ) 2 j c = c • lp.single 2 j 1 := by
    rw [← lp.single_smul, smul_eq_mul, mul_one]
  change e.repr.symm (lp.single 2 j c) = c • e j
  rw [hs, map_smul, e.repr_symm_single]

private lemma conj_shiftDiagCLM_basis_nonpos (e : HilbertBasis ℕ ℂ H) {d : ℤ} (hd : d ≤ 0)
    (f : ℕ → ℂ) (hf : BddAbove (Set.range fun k ↦ ‖f k‖)) (i : ℕ) :
    ((e.repr.symm : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] H) ∘L
        lp.shiftDiagCLM d (fun k ↦ f k • ContinuousLinearMap.id ℂ ℂ)
          (by simpa only [norm_smul, ContinuousLinearMap.norm_id, mul_one] using hf) ∘L
        (e.repr : H →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2)) (e i) = f i • e (i + (-d).toNat) := by
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
  have hrepr : (e.repr : H →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2) (e i) = lp.single 2 i 1 := e.repr_self i
  have hdiag : lp.diagIndex d i = (i + (-d).toNat, i) := by
    rw [lp.diagIndex_def]; split_ifs with h
    · have hd0 : d = 0 := by omega
      subst hd0; simp
    · rfl
  have hshift := lp.shiftDiagCLM_single_diagIndex d (fun k ↦ f k • ContinuousLinearMap.id ℂ ℂ)
    (by simpa only [norm_smul, ContinuousLinearMap.norm_id, mul_one] using hf) i 1
  rw [congrArg Prod.fst hdiag, congrArg Prod.snd hdiag] at hshift
  rw [hrepr, hshift, smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul, mul_one]
  exact repr_symm_single_smul e (i + (-d).toNat) (f i)

private lemma conj_shiftDiagCLM_basis_pos (e : HilbertBasis ℕ ℂ H) {d : ℤ} (hd : 0 < d)
    (f : ℕ → ℂ) (hf : BddAbove (Set.range fun k ↦ ‖f k‖)) (i : ℕ) :
    ((e.repr.symm : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] H) ∘L
        lp.shiftDiagCLM d (fun k ↦ f k • ContinuousLinearMap.id ℂ ℂ)
          (by simpa only [norm_smul, ContinuousLinearMap.norm_id, mul_one] using hf) ∘L
        (e.repr : H →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2)) (e i) =
      if d.toNat ≤ i then f (i - d.toNat) • e (i - d.toNat) else 0 := by
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
  have hrepr : (e.repr : H →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2) (e i) = lp.single 2 i 1 := e.repr_self i
  rw [hrepr]; split_ifs with hle
  · have hdiag : lp.diagIndex d (i - d.toNat) = (i - d.toNat, i) := by
      rw [lp.diagIndex_of_nonneg hd.le]; exact Prod.ext rfl (by omega)
    have hshift := lp.shiftDiagCLM_single_diagIndex d (fun k ↦ f k • ContinuousLinearMap.id ℂ ℂ)
      (by simpa only [norm_smul, ContinuousLinearMap.norm_id, mul_one] using hf) (i - d.toNat) 1
    rw [congrArg Prod.fst hdiag, congrArg Prod.snd hdiag] at hshift
    rw [hshift, smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul, mul_one]
    exact repr_symm_single_smul e (i - d.toNat) (f (i - d.toNat))
  · have hz : lp.shiftDiagCLM d (fun k ↦ f k • ContinuousLinearMap.id ℂ ℂ)
        (by simpa only [norm_smul, ContinuousLinearMap.norm_id, mul_one] using hf)
        (lp.single 2 i 1) = 0 := by
      ext j
      rw [lp.shiftDiagCLM_apply_of_nonneg hd.le, lp.coeFn_zero, Pi.zero_apply, smul_apply,
        ContinuousLinearMap.id_apply, smul_eq_mul, lp.coeFn_single,
        Pi.single_eq_of_ne (by omega : j + d.toNat ≠ i), mul_zero]
    rw [hz, map_zero]

private lemma opNorm_conj_repr (e : HilbertBasis ℕ ℂ H)
    (T : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2) :
    ‖(e.repr.symm : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] H) ∘L T ∘L
      (e.repr : H →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2)‖ = ‖T‖ := by
  let K : H →L[ℂ] H :=
    (e.repr.symm : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] H) ∘L T ∘L
      (e.repr : H →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2)
  change ‖K‖ = ‖T‖
  refine le_antisymm (K.opNorm_le_bound (norm_nonneg T) fun x ↦ ?_)
    (T.opNorm_le_bound (norm_nonneg K) fun y ↦ ?_)
  · calc ‖K x‖ = ‖T (e.repr x)‖ := e.repr.symm.norm_map _
      _ ≤ ‖T‖ * ‖e.repr x‖ := T.le_opNorm _
      _ = ‖T‖ * ‖x‖ := by rw [e.repr.norm_map]
  · calc ‖T y‖ = ‖K (e.repr.symm y)‖ := by
          change ‖T y‖ = ‖e.repr.symm (T (e.repr (e.repr.symm y)))‖
          rw [e.repr.symm.norm_map, e.repr.apply_symm_apply]
      _ ≤ ‖K‖ * ‖e.repr.symm y‖ := K.le_opNorm _
      _ = ‖K‖ * ‖y‖ := by rw [e.repr.symm.norm_map]

/-- Forward weighted shift operator `S_α` on `H` with respect to an orthonormal basis
`e : HilbertBasis ℕ ℂ H` and bounded weight sequence `α : ℕ → ℂ`, sending `e i ↦ α i • e (i + 1)`.
-/
def weightedShift (e : HilbertBasis ℕ ℂ H) (α : ℕ → ℂ)
    (hα : BddAbove (Set.range fun k ↦ ‖α k‖)) : H →L[ℂ] H :=
  (e.repr.symm : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] H) ∘L
    lp.shiftDiagCLM (-1) (fun k ↦ α k • ContinuousLinearMap.id ℂ ℂ)
      (by simpa only [norm_smul, ContinuousLinearMap.norm_id, mul_one] using hα) ∘L
    (e.repr : H →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2)

theorem weightedShift_def (e : HilbertBasis ℕ ℂ H) (α : ℕ → ℂ)
    (hα : BddAbove (Set.range fun k ↦ ‖α k‖)) :
    weightedShift e α hα =
      (e.repr.symm : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] H) ∘L
        lp.shiftDiagCLM (-1) (fun k ↦ α k • ContinuousLinearMap.id ℂ ℂ)
          (by simpa only [norm_smul, ContinuousLinearMap.norm_id, mul_one] using hα) ∘L
        (e.repr : H →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2) := rfl

@[simp] theorem weightedShift_basis (e : HilbertBasis ℕ ℂ H) (α : ℕ → ℂ)
    (hα : BddAbove (Set.range fun k ↦ ‖α k‖)) (i : ℕ) :
    weightedShift e α hα (e i) = α i • e (i + 1) := by
  rw [weightedShift_def]; exact conj_shiftDiagCLM_basis_nonpos e (by norm_num) α hα i
private lemma bddAbove_range_norm_shiftBeta {α : ℕ → ℂ}
    (hα : BddAbove (Set.range fun k ↦ ‖α k‖)) (t : ℤ) :
    BddAbove (Set.range fun k ↦ ‖shiftBeta α k t‖) :=
  ⟨(⨆ k, ‖α k‖) ^ t.natAbs, by
    rintro _ ⟨k, rfl⟩; exact norm_shiftBeta_le_pow (fun m ↦ le_ciSup hα m) k t⟩
private lemma weightedShift_smul (e : HilbertBasis ℕ ℂ H) (c : ℂ) (α : ℕ → ℂ)
    (hα : BddAbove (Set.range fun k ↦ ‖α k‖))
    (hsmul : BddAbove (Set.range fun k ↦ ‖(c • α) k‖)) :
    weightedShift e (c • α) hsmul = c • weightedShift e α hα := by
  refine clm_ext_basis e fun i ↦ ?_; simp [Pi.smul_apply, smul_smul]
/-- Action of `(weightedShift e α hα) ^ l` on basis vectors `e i`. -/
theorem weightedShift_pow_basis (e : HilbertBasis ℕ ℂ H) (α : ℕ → ℂ)
    (hα : BddAbove (Set.range fun k ↦ ‖α k‖)) (l i : ℕ) :
    (weightedShift e α hα ^ l) (e i) = shiftBeta α i (l : ℤ) • e (i + l) := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, map_smul, weightedShift_basis, smul_smul,
      shiftBeta_ofNat, shiftBeta_ofNat, Finset.prod_range_succ, add_assoc]
/-- Conjugated `lp.shiftDiagCLM` representation of `(weightedShift e α hα) ^ l`. -/
theorem weightedShift_pow_eq_conj_shiftDiagCLM (e : HilbertBasis ℕ ℂ H) (α : ℕ → ℂ)
    (hα : BddAbove (Set.range fun k ↦ ‖α k‖)) (l : ℕ) :
    weightedShift e α hα ^ l = (e.repr.symm : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] H) ∘L
      lp.shiftDiagCLM (-(l : ℤ)) (fun k ↦ shiftBeta α k (l : ℤ) • ContinuousLinearMap.id ℂ ℂ)
        (by simpa only [norm_smul, ContinuousLinearMap.norm_id, mul_one] using
          bddAbove_range_norm_shiftBeta hα (l : ℤ)) ∘L
      (e.repr : H →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2) := by
  refine clm_ext_basis e fun i ↦ ?_; rw [weightedShift_pow_basis]
  simpa using (conj_shiftDiagCLM_basis_nonpos e (d := -(l : ℤ)) (by omega)
    (fun k ↦ shiftBeta α k (l : ℤ)) (bddAbove_range_norm_shiftBeta hα (l : ℤ)) i).symm
/-- Exact operator norm of `weightedShift e α hα`. -/
theorem norm_weightedShift (e : HilbertBasis ℕ ℂ H) (α : ℕ → ℂ)
    (hα : BddAbove (Set.range fun k ↦ ‖α k‖)) : ‖weightedShift e α hα‖ = ⨆ k : ℕ, ‖α k‖ := by
  rw [weightedShift_def, opNorm_conj_repr, lp.norm_shiftDiagCLM]
  simp only [norm_smul, ContinuousLinearMap.norm_id, mul_one]
/-- Exact operator norm of `weightedShift e α hα ^ l`. -/
theorem norm_weightedShift_pow (e : HilbertBasis ℕ ℂ H) (α : ℕ → ℂ)
    (hα : BddAbove (Set.range fun k ↦ ‖α k‖)) (l : ℕ) :
    ‖weightedShift e α hα ^ l‖ = ⨆ k : ℕ, ‖shiftBeta α k (l : ℤ)‖ := by
  rw [weightedShift_pow_eq_conj_shiftDiagCLM, opNorm_conj_repr, lp.norm_shiftDiagCLM]
  simp only [norm_smul, ContinuousLinearMap.norm_id, mul_one]
/-- For a regular weight converging to `μ`, `‖weightedShift e α hα ^ l‖ = ‖μ‖ ^ l`. -/
theorem norm_weightedShift_pow_of_isRegularWeight (e : HilbertBasis ℕ ℂ H) {α : ℕ → ℂ}
    (hα : BddAbove (Set.range fun k ↦ ‖α k‖)) {μ : ℂ}
    (htend : Filter.Tendsto α Filter.atTop (𝓝 μ)) (hreg : IsRegularWeight α) (l : ℕ) :
    ‖weightedShift e α hα ^ l‖ = ‖μ‖ ^ l := by
  have hle := (isRegularWeight_iff_norm_le htend).mp hreg
  have hupper : ⨆ k : ℕ, ‖shiftBeta α k (l : ℤ)‖ ≤ ‖μ‖ ^ l := Real.iSup_le
    (fun k ↦ by simpa using norm_shiftBeta_le_pow hle k (l : ℤ)) (pow_nonneg (norm_nonneg μ) l)
  have htend_beta :
      Filter.Tendsto (fun k ↦ ‖shiftBeta α k (l : ℤ)‖) Filter.atTop (𝓝 (‖μ‖ ^ l)) := by
    have hprod : Filter.Tendsto (fun k ↦ ∏ m ∈ Finset.range l, α (k + m))
        Filter.atTop (𝓝 (∏ _m ∈ Finset.range l, μ)) :=
      tendsto_finsetProd (Finset.range l) fun m _ ↦ htend.comp (Filter.tendsto_add_atTop_nat m)
    simpa [shiftBeta_ofNat, Finset.prod_const, Finset.card_range, norm_pow] using hprod.norm
  have hlower : ‖μ‖ ^ l ≤ ⨆ k : ℕ, ‖shiftBeta α k (l : ℤ)‖ := le_of_tendsto htend_beta
    (Filter.Eventually.of_forall fun k ↦ le_ciSup (bddAbove_range_norm_shiftBeta hα (l : ℤ)) k)
  rw [norm_weightedShift_pow]; exact le_antisymm hupper hlower

end WeightedShiftBase

section WeightedShiftAdjointAndPow

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

@[simp] theorem weightedShift_adjoint_basis_zero (e : HilbertBasis ℕ ℂ H) (α : ℕ → ℂ)
    (hα : BddAbove (Set.range fun k ↦ ‖α k‖)) : ((weightedShift e α hα)†) (e 0) = 0 := by
  apply e.repr.injective; ext k
  rw [e.repr_apply_apply, ContinuousLinearMap.adjoint_inner_right, weightedShift_basis,
    inner_smul_left, orthonormal_iff_ite.mp e.orthonormal]; simp
@[simp] theorem weightedShift_adjoint_basis_succ (e : HilbertBasis ℕ ℂ H) (α : ℕ → ℂ)
    (hα : BddAbove (Set.range fun k ↦ ‖α k‖)) (i : ℕ) :
    ((weightedShift e α hα)†) (e (i + 1)) = star (α i) • e i := by
  apply e.repr.injective; ext k
  rw [e.repr_apply_apply, ContinuousLinearMap.adjoint_inner_right, weightedShift_basis,
    inner_smul_left, e.repr_apply_apply, inner_smul_right,
    orthonormal_iff_ite.mp e.orthonormal, orthonormal_iff_ite.mp e.orthonormal]
  simp only [Nat.add_right_cancel_iff]; by_cases hki : k = i <;> simp [hki]
/-- Signed power `S_{α, t}` of a weighted shift (`S_α^t` for `t ≥ 0` and `(S_α†)^{|t|}` for
`t < 0`). -/
def weightedShiftPow (e : HilbertBasis ℕ ℂ H) (α : ℕ → ℂ)
    (hα : BddAbove (Set.range fun k ↦ ‖α k‖)) (t : ℤ) : H →L[ℂ] H :=
  if 0 ≤ t then weightedShift e α hα ^ t.toNat else (weightedShift e α hα)† ^ (-t).toNat
theorem weightedShiftPow_def (e : HilbertBasis ℕ ℂ H) (α : ℕ → ℂ)
    (hα : BddAbove (Set.range fun k ↦ ‖α k‖)) (t : ℤ) : weightedShiftPow e α hα t =
      if 0 ≤ t then weightedShift e α hα ^ t.toNat else (weightedShift e α hα)† ^ (-t).toNat := rfl
@[simp] theorem weightedShiftPow_zero (e : HilbertBasis ℕ ℂ H) (α : ℕ → ℂ)
    (hα : BddAbove (Set.range fun k ↦ ‖α k‖)) : weightedShiftPow e α hα 0 = 1 := by
  simp [weightedShiftPow]
theorem weightedShiftPow_ofNat (e : HilbertBasis ℕ ℂ H) (α : ℕ → ℂ)
    (hα : BddAbove (Set.range fun k ↦ ‖α k‖)) (n : ℕ) :
    weightedShiftPow e α hα (n : ℤ) = weightedShift e α hα ^ n := by simp [weightedShiftPow]
theorem weightedShiftPow_neg (e : HilbertBasis ℕ ℂ H) (α : ℕ → ℂ)
    (hα : BddAbove (Set.range fun k ↦ ‖α k‖)) {t : ℤ} (ht : t < 0) :
    weightedShiftPow e α hα t = (weightedShift e α hα)† ^ (-t).toNat :=
  ite_eq_right_iff.mpr fun h ↦ absurd h (not_le_of_gt ht)
private lemma weightedShift_adjoint_extBasis (e : HilbertBasis ℕ ℂ H) (α : ℕ → ℂ)
    (hα : BddAbove (Set.range fun k ↦ ‖α k‖)) (z : ℤ) :
    ((weightedShift e α hα)†) (extBasis e z) =
      star (extWeight α (z - 1)) • extBasis e (z - 1) := by
  rcases lt_trichotomy z 0 with hz | rfl | hz
  · simp [extBasis_neg e hz, extBasis_neg e (by omega : z - 1 < 0)]
  · simp
  · obtain ⟨m, rfl⟩ : ∃ m : ℕ, z = (m + 1 : ℤ) := ⟨(z - 1).toNat, by omega⟩
    rw [show (m + 1 : ℤ) = ((m + 1 : ℕ) : ℤ) by push_cast; rfl, extBasis_ofNat,
      weightedShift_adjoint_basis_succ, show ((m + 1 : ℕ) : ℤ) - 1 = (m : ℤ) by omega,
      extWeight_ofNat, extBasis_ofNat]
private lemma weightedShift_adjoint_pow_basis (e : HilbertBasis ℕ ℂ H) (α : ℕ → ℂ)
    (hα : BddAbove (Set.range fun k ↦ ‖α k‖)) (k i : ℕ) :
    ((weightedShift e α hα)† ^ k) (e i) = shiftBeta α i (-(k : ℤ)) • extBasis e ((i : ℤ) - k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, map_smul, weightedShift_adjoint_extBasis, smul_smul,
      show (i : ℤ) - k - 1 = (i : ℤ) - (k + 1 : ℕ) by push_cast; ring]
    congr 1; by_cases hk : k = 0
    · subst hk; simp only [Nat.cast_zero, neg_zero, shiftBeta_zero, one_mul, zero_add, Nat.cast_one]
      rw [shiftBeta_def, ite_eq_right_iff.mpr (fun h ↦ absurd h (by norm_num))]; simp
    · rw [shiftBeta_def, ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega : ¬ 0 ≤ -(k : ℤ))),
        shiftBeta_def,
        ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega : ¬ 0 ≤ -((k + 1 : ℕ) : ℤ)))]
      simp only [neg_neg, Int.toNat_natCast, Finset.prod_range_succ]
      exact congrArg (_ * ·) (by
        rw [show (i : ℤ) - ((k + 1 : ℕ) : ℤ) = (i : ℤ) - 1 - (k : ℤ) by push_cast; ring])
/-- Action of the signed power `weightedShiftPow e α hα t` on basis vectors `e i`. -/
theorem weightedShiftPow_basis (e : HilbertBasis ℕ ℂ H) (α : ℕ → ℂ)
    (hα : BddAbove (Set.range fun k ↦ ‖α k‖)) (t : ℤ) (i : ℕ) :
    weightedShiftPow e α hα t (e i) = shiftBeta α i t • extBasis e ((i : ℤ) + t) := by
  by_cases ht : 0 ≤ t
  · rw [weightedShiftPow_def, ite_eq_left_iff.mpr (fun h ↦ absurd ht h), weightedShift_pow_basis,
      Int.toNat_of_nonneg ht, extBasis_def,
      ite_eq_left_iff.mpr (fun h ↦ absurd (by omega : 0 ≤ (i : ℤ) + t) h),
      show ((i : ℤ) + t).toNat = i + t.toNat by omega]
  · have ht1 : -((-t).toNat : ℤ) = t := by omega
    rw [weightedShiftPow_neg e α hα (lt_of_not_ge ht), weightedShift_adjoint_pow_basis,
      sub_eq_add_neg, ht1]
/-- Scaling property of `weightedShiftPow` under scalar multiplication of the weight sequence. -/
theorem weightedShiftPow_smul (e : HilbertBasis ℕ ℂ H) (c : ℂ) (α : ℕ → ℂ)
    (hα : BddAbove (Set.range fun k ↦ ‖α k‖))
    (hsmul : BddAbove (Set.range fun k ↦ ‖(c • α) k‖)) (t : ℤ) :
    weightedShiftPow e (c • α) hsmul t =
      (if 0 ≤ t then c else star c) ^ t.natAbs • weightedShiftPow e α hα t := by
  rw [weightedShiftPow_def, weightedShiftPow_def]; split_ifs with ht
  · rw [weightedShift_smul e c α hα hsmul, smul_pow, show t.toNat = t.natAbs by omega]
  · have hadj : (weightedShift e (c • α) hsmul)† = star c • (weightedShift e α hα)† := by
      rw [weightedShift_smul e c α hα hsmul, map_smulₛₗ]; simp
    rw [hadj, smul_pow, show (-t).toNat = t.natAbs by omega]
private lemma continuousLinearMap_adjoint_pow (T : H →L[ℂ] H) (n : ℕ) : (T ^ n)† = (T†) ^ n := by
  rw [← ContinuousLinearMap.star_eq_adjoint, ← ContinuousLinearMap.star_eq_adjoint, star_pow]
/-- The operator norm of `weightedShiftPow e α hα t` equals `‖weightedShift e α hα ^ t.natAbs‖`. -/
theorem norm_weightedShiftPow (e : HilbertBasis ℕ ℂ H) (α : ℕ → ℂ)
    (hα : BddAbove (Set.range fun k ↦ ‖α k‖)) (t : ℤ) :
    ‖weightedShiftPow e α hα t‖ = ‖weightedShift e α hα ^ t.natAbs‖ := by
  rw [weightedShiftPow_def]; split_ifs with ht
  · rw [show t.toNat = t.natAbs by omega]
  · rw [show (-t).toNat = t.natAbs by omega, ← continuousLinearMap_adjoint_pow,
      ContinuousLinearMap.adjoint.norm_map]
private lemma norm_shiftBeta_neg_add_natAbs (α : ℕ → ℂ) {t : ℤ} (hlt : t < 0) (k : ℕ) :
    ‖shiftBeta α (k + t.natAbs) t‖ = ‖shiftBeta α k (t.natAbs : ℤ)‖ := by
  rw [shiftBeta_ofNat, shiftBeta_neg_of_le α hlt.le (by omega), norm_prod, norm_prod,
    show (-t).toNat = t.natAbs by omega,
    ← Finset.prod_range_reflect (fun m ↦ ‖α (k + m)‖) t.natAbs]
  refine Finset.prod_congr rfl fun m hm ↦ ?_
  rw [Finset.mem_range] at hm; rw [norm_star]; congr 2; omega
/-- Exact supremum expression for `‖weightedShiftPow e α hα t‖`. -/
theorem norm_weightedShiftPow_eq_iSup (e : HilbertBasis ℕ ℂ H) (α : ℕ → ℂ)
    (hα : BddAbove (Set.range fun k ↦ ‖α k‖)) (t : ℤ) :
    ‖weightedShiftPow e α hα t‖ = ⨆ k : ℕ, ‖shiftBeta α k t‖ := by
  rw [norm_weightedShiftPow, norm_weightedShift_pow]; by_cases ht : 0 ≤ t
  · rw [show (t.natAbs : ℤ) = t by omega]
  · have hlt : t < 0 := lt_of_not_ge ht
    refine le_antisymm (Real.iSup_le (fun k ↦ ?_) (Real.iSup_nonneg fun _ ↦ norm_nonneg _))
      (Real.iSup_le (fun k ↦ ?_) (Real.iSup_nonneg fun _ ↦ norm_nonneg _))
    · rw [← norm_shiftBeta_neg_add_natAbs α hlt k]
      exact le_ciSup (bddAbove_range_norm_shiftBeta hα t) (k + t.natAbs)
    · by_cases hk : k < t.natAbs
      · rw [shiftBeta_eq_zero_of_add_lt α (by omega), norm_zero]
        exact Real.iSup_nonneg fun _ ↦ norm_nonneg _
      · rw [← show k - t.natAbs + t.natAbs = k by omega,
          norm_shiftBeta_neg_add_natAbs α hlt (k - t.natAbs)]
        exact le_ciSup (bddAbove_range_norm_shiftBeta hα (t.natAbs : ℤ)) (k - t.natAbs)
/-- For a regular weight converging to `μ`, `‖weightedShiftPow e α hα t‖ = ‖μ‖ ^ t.natAbs`. -/
theorem norm_weightedShiftPow_of_isRegularWeight (e : HilbertBasis ℕ ℂ H) {α : ℕ → ℂ}
    (hα : BddAbove (Set.range fun k ↦ ‖α k‖)) {μ : ℂ}
    (htend : Filter.Tendsto α Filter.atTop (𝓝 μ)) (hreg : IsRegularWeight α) (t : ℤ) :
    ‖weightedShiftPow e α hα t‖ = ‖μ‖ ^ t.natAbs := by
  rw [norm_weightedShiftPow, norm_weightedShift_pow_of_isRegularWeight e hα htend hreg]
/-- Taking the adjoint of `weightedShiftPow e α hα t` negates the exponent `t`. -/
theorem weightedShiftPow_adjoint (e : HilbertBasis ℕ ℂ H) (α : ℕ → ℂ)
    (hα : BddAbove (Set.range fun k ↦ ‖α k‖)) (t : ℤ) :
    (weightedShiftPow e α hα t)† = weightedShiftPow e α hα (-t) := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · rw [weightedShiftPow_neg e α hα ht, continuousLinearMap_adjoint_pow,
      ContinuousLinearMap.adjoint_adjoint, weightedShiftPow_def,
      ite_eq_left_iff.mpr (fun h ↦ absurd (by omega : 0 ≤ -t) h)]
  · rw [weightedShiftPow_zero, neg_zero, weightedShiftPow_zero, ContinuousLinearMap.adjoint_one]
  · rw [weightedShiftPow_def, ite_eq_left_iff.mpr (fun h ↦ absurd ht.le h),
      continuousLinearMap_adjoint_pow, weightedShiftPow_neg e α hα (by omega), neg_neg]

end WeightedShiftAdjointAndPow

/-! ### Unilateral shift, tail subspaces, and tail operator-norm convergence -/

section UnilateralAndTailBase

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Unilateral forward shift `S` with constant weight `1`. -/
def unilateralShift (e : HilbertBasis ℕ ℂ H) : H →L[ℂ] H :=
  weightedShift e (fun _ ↦ 1) (bddAbove_range_norm_const 1)
theorem unilateralShift_def (e : HilbertBasis ℕ ℂ H) :
    unilateralShift e = weightedShift e (fun _ ↦ 1) (bddAbove_range_norm_const 1) := rfl
@[simp] theorem unilateralShift_basis (e : HilbertBasis ℕ ℂ H) (i : ℕ) :
    unilateralShift e (e i) = e (i + 1) := by
  rw [unilateralShift_def, weightedShift_basis, one_smul]
/-- The unilateral shift has operator norm `1`. -/
theorem norm_unilateralShift (e : HilbertBasis ℕ ℂ H) : ‖unilateralShift e‖ = 1 := by
  rw [unilateralShift_def, norm_weightedShift, norm_one, ciSup_const]
/-- Closed tail subspace `H_d = \overline{\mathrm{span}\{e_k : k \ge d\}}`. -/
def tailSubspace (e : HilbertBasis ℕ ℂ H) (d : ℕ) : Submodule ℂ H :=
  (Submodule.span ℂ {v | ∃ k ≥ d, v = e k}).topologicalClosure
theorem tailSubspace_def (e : HilbertBasis ℕ ℂ H) (d : ℕ) :
    tailSubspace e d = (Submodule.span ℂ {v | ∃ k ≥ d, v = e k}).topologicalClosure := rfl
/-- For `d ≤ k`, the basis vector `e k` lies in `tailSubspace e d`. -/
theorem basis_mem_tailSubspace (e : HilbertBasis ℕ ℂ H) {d k : ℕ} (hk : d ≤ k) :
    e k ∈ tailSubspace e d := Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨k, hk, rfl⟩)

private lemma basis_mem_tailSubspace_orthogonal (e : HilbertBasis ℕ ℂ H) {d k : ℕ} (hk : k < d) :
    e k ∈ (tailSubspace e d)ᗮ := by
  rw [Submodule.mem_orthogonal]; intro v hv
  have hclosure : tailSubspace e d ≤ (_root_.innerSL ℂ (e k)).ker.topologicalClosure := by
    rw [tailSubspace_def]
    refine Submodule.topologicalClosure_mono (Submodule.span_le.mpr ?_)
    rintro _ ⟨m, hm, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, ContinuousLinearMap.coe_coe,
      innerSL_apply_apply, orthonormal_iff_ite.mp e.orthonormal]
    exact ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)
  have hvker : v ∈ (_root_.innerSL ℂ (e k)).ker :=
    (_root_.innerSL ℂ (e k)).isClosed_ker.submodule_topologicalClosure_eq ▸ hclosure hv
  simpa [inner_conj_symm] using congrArg star (show ⟪e k, v⟫_ℂ = 0 from hvker)

end UnilateralAndTailBase

section UnilateralAndTailComplete

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

@[simp] theorem unilateralShift_adjoint_basis_zero (e : HilbertBasis ℕ ℂ H) :
    ((unilateralShift e)†) (e 0) = 0 :=
  weightedShift_adjoint_basis_zero e (fun _ ↦ 1) (bddAbove_range_norm_const 1)
@[simp] theorem unilateralShift_adjoint_basis_succ (e : HilbertBasis ℕ ℂ H) (i : ℕ) :
    ((unilateralShift e)†) (e (i + 1)) = e i := by
  rw [unilateralShift_def, weightedShift_adjoint_basis_succ, star_one, one_smul]
/-- Signed power `S_t` of the unilateral shift `unilateralShift e`. -/
def unilateralShiftPow (e : HilbertBasis ℕ ℂ H) (t : ℤ) : H →L[ℂ] H :=
  weightedShiftPow e (fun _ ↦ 1) (bddAbove_range_norm_const 1) t
theorem unilateralShiftPow_def (e : HilbertBasis ℕ ℂ H) (t : ℤ) :
    unilateralShiftPow e t = weightedShiftPow e (fun _ ↦ 1) (bddAbove_range_norm_const 1) t := rfl
@[simp] theorem unilateralShiftPow_zero (e : HilbertBasis ℕ ℂ H) : unilateralShiftPow e 0 = 1 := by
  simp [unilateralShiftPow]
theorem unilateralShiftPow_ofNat (e : HilbertBasis ℕ ℂ H) (n : ℕ) :
    unilateralShiftPow e (n : ℤ) = unilateralShift e ^ n :=
  weightedShiftPow_ofNat e (fun _ ↦ 1) (bddAbove_range_norm_const 1) n
theorem unilateralShiftPow_neg (e : HilbertBasis ℕ ℂ H) {t : ℤ} (ht : t < 0) :
    unilateralShiftPow e t = (unilateralShift e)† ^ (-t).toNat :=
  weightedShiftPow_neg e (fun _ ↦ 1) (bddAbove_range_norm_const 1) ht
/-- Action of `unilateralShiftPow e t` on basis vectors `e i`. -/
theorem unilateralShiftPow_basis (e : HilbertBasis ℕ ℂ H) (t : ℤ) (i : ℕ) :
    unilateralShiftPow e t (e i) = extBasis e ((i : ℤ) + t) := by
  rw [unilateralShiftPow_def, weightedShiftPow_basis, shiftBeta_const_one]; split_ifs with h
  · rw [one_smul]
  · rw [zero_smul, extBasis_neg e (lt_of_not_ge h)]
/-- Every signed power `unilateralShiftPow e t` has operator norm `1`. -/
theorem norm_unilateralShiftPow (e : HilbertBasis ℕ ℂ H) (t : ℤ) :
    ‖unilateralShiftPow e t‖ = 1 := by
  rw [unilateralShiftPow_def, norm_weightedShiftPow_of_isRegularWeight e
    (bddAbove_range_norm_const 1) tendsto_const_nhds isRegularWeight_const_one]; simp
/-- Taking the adjoint of `unilateralShiftPow e t` negates the exponent `t`. -/
theorem unilateralShiftPow_adjoint (e : HilbertBasis ℕ ℂ H) (t : ℤ) :
    (unilateralShiftPow e t)† = unilateralShiftPow e (-t) :=
  weightedShiftPow_adjoint e (fun _ ↦ 1) (bddAbove_range_norm_const 1) t

instance instHasOrthogonalProjectionTailSubspace (e : HilbertBasis ℕ ℂ H) (d : ℕ) :
    (tailSubspace e d).HasOrthogonalProjection :=
  have : CompleteSpace (tailSubspace e d) :=
    (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  @Submodule.HasOrthogonalProjection.ofCompleteSpace ℂ H _ _ _ (tailSubspace e d) this
/-- Orthogonal projection onto `tailSubspace e d`. -/
def tailProj (e : HilbertBasis ℕ ℂ H) (d : ℕ) : H →L[ℂ] H := (tailSubspace e d).starProjection
theorem tailProj_def (e : HilbertBasis ℕ ℂ H) (d : ℕ) :
    tailProj e d = (tailSubspace e d).starProjection := rfl
/-- Action of the tail orthogonal projection `tailProj e d` on basis vectors `e k`. -/
@[simp] theorem tailProj_basis (e : HilbertBasis ℕ ℂ H) (d k : ℕ) :
    tailProj e d (e k) = if d ≤ k then e k else 0 := by
  rw [tailProj_def]; split_ifs with h
  · exact Submodule.starProjection_eq_self_iff.mpr (basis_mem_tailSubspace e h)
  · exact Submodule.eq_starProjection_of_mem_orthogonal (zero_mem _)
      (by simpa using basis_mem_tailSubspace_orthogonal e (lt_of_not_ge h))

private lemma tendsto_shiftBeta_one {α : ℕ → ℂ} (hα : Filter.Tendsto α Filter.atTop (𝓝 1))
    (t : ℤ) : Filter.Tendsto (fun i ↦ shiftBeta α i t) Filter.atTop (𝓝 1) := by
  by_cases ht : 0 ≤ t
  · have hprod : Filter.Tendsto (fun i ↦ ∏ m ∈ Finset.range t.toNat, α (i + m))
        Filter.atTop (𝓝 (∏ _m ∈ Finset.range t.toNat, (1 : ℂ))) :=
      tendsto_finsetProd (Finset.range t.toNat) fun m _ ↦ hα.comp (Filter.tendsto_add_atTop_nat m)
    simpa [shiftBeta_def, ht, Finset.prod_const] using hprod
  · have hprod : Filter.Tendsto
        (fun i ↦ ∏ m ∈ Finset.range (-t).toNat, star (α (i - 1 - m)))
        Filter.atTop (𝓝 (∏ _m ∈ Finset.range (-t).toNat, star (1 : ℂ))) :=
      tendsto_finsetProd (Finset.range (-t).toNat) fun m _ ↦
        (Continuous.tendsto continuous_star 1).comp
          (hα.comp (Filter.tendsto_atTop_atTop.mpr fun N ↦ ⟨N + 1 + m, fun i hi ↦ by omega⟩))
    simp only [star_one, Finset.prod_const, one_pow] at hprod
    refine hprod.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop (-t).toNat] with i hi
    exact (shiftBeta_neg_of_le α (le_of_not_ge ht) hi).symm

private lemma weightedShiftPow_sub_unilateral_basis (e : HilbertBasis ℕ ℂ H) (α : ℕ → ℂ)
    (hα : BddAbove (Set.range fun k ↦ ‖α k‖)) (t : ℤ) (i : ℕ) :
    (weightedShiftPow e α hα t - unilateralShiftPow e t) (e i) =
      (shiftBeta α i t - 1) • extBasis e ((i : ℤ) + t) := by
  rw [sub_apply, weightedShiftPow_basis, unilateralShiftPow_basis]
  by_cases hnn : 0 ≤ (i : ℤ) + t
  · nth_rw 2 [← one_smul ℂ (extBasis e ((i : ℤ) + t))]; rw [← sub_smul]
  · simp [extBasis_neg e (lt_of_not_ge hnn)]

/-- Tail operator-norm convergence: if `α → 1`, then
`‖(weightedShiftPow e α hα t - unilateralShiftPow e t) ∘L tailProj e d‖ → 0` as `d → ∞`. -/
theorem tendsto_opNorm_weightedShiftPow_sub_unilateralShiftPow_comp_tailProj
    (e : HilbertBasis ℕ ℂ H) {α : ℕ → ℂ} (hα : BddAbove (Set.range fun k ↦ ‖α k‖))
    (hα_tend : Filter.Tendsto α Filter.atTop (𝓝 1)) (t : ℤ) :
    Filter.Tendsto
      (fun d : ℕ ↦ ‖(weightedShiftPow e α hα t - unilateralShiftPow e t) ∘L tailProj e d‖)
      Filter.atTop (𝓝 0) := by
  let off : ℕ := if 0 ≤ t then 0 else (-t).toNat
  let coef (d k : ℕ) : ℂ := if d ≤ k + off then shiftBeta α (k + off) t - 1 else 0
  have hcoef_bdd (d : ℕ) : BddAbove (Set.range fun k ↦ ‖coef d k‖) := by
    obtain ⟨M, hM⟩ := bddAbove_range_norm_shiftBeta hα t
    refine ⟨M + 1, ?_⟩
    rintro _ ⟨k, rfl⟩; dsimp [coef]; split_ifs
    · exact (norm_sub_le _ _).trans (add_le_add (hM ⟨k + off, rfl⟩) (by simp))
    · simp only [norm_zero]; exact (norm_nonneg _).trans ((hM ⟨0, rfl⟩).trans (by linarith))
  have heq (d : ℕ) :
      (weightedShiftPow e α hα t - unilateralShiftPow e t) ∘L tailProj e d =
        (e.repr.symm : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] H) ∘L
          lp.shiftDiagCLM (-t) (fun k ↦ coef d k • ContinuousLinearMap.id ℂ ℂ)
            (by simpa only [norm_smul, ContinuousLinearMap.norm_id, mul_one] using hcoef_bdd d) ∘L
          (e.repr : H →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2) := by
    refine clm_ext_basis e fun i ↦ ?_
    rw [ContinuousLinearMap.comp_apply, tailProj_basis]
    by_cases ht : 0 ≤ t
    · have hoff : off = 0 := ite_eq_left_iff.mpr (fun h ↦ absurd ht h)
      rw [conj_shiftDiagCLM_basis_nonpos e (d := -t) (by omega) (coef d) (hcoef_bdd d) i]
      simp only [neg_neg]; split_ifs with hd
      · rw [weightedShiftPow_sub_unilateral_basis, extBasis_def,
          ite_eq_left_iff.mpr (fun h ↦ absurd (by omega : 0 ≤ (i : ℤ) + t) h),
          show ((i : ℤ) + t).toNat = i + t.toNat by omega]; simp [coef, hoff, hd]
      · simp [coef, hoff, hd]
    · have hoff : off = (-t).toNat := ite_eq_right_iff.mpr (fun h ↦ absurd h ht)
      rw [conj_shiftDiagCLM_basis_pos e (d := -t) (by omega) (coef d) (hcoef_bdd d) i]
      by_cases hi : (-t).toNat ≤ i
      · have hadd : i - (-t).toNat + off = i := by omega
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd hi h)]; split_ifs with hd
        · rw [weightedShiftPow_sub_unilateral_basis, extBasis_def,
            ite_eq_left_iff.mpr (fun h ↦ absurd (by omega : 0 ≤ (i : ℤ) + t) h),
            show ((i : ℤ) + t).toNat = i - (-t).toNat by omega]; simp [coef, hadd, hd]
        · simp [coef, hadd, hd]
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hi)]; split_ifs
        · rw [weightedShiftPow_sub_unilateral_basis, extBasis_neg e (by omega), smul_zero]
        · simp
  have hnorm (d : ℕ) :
      ‖(weightedShiftPow e α hα t - unilateralShiftPow e t) ∘L tailProj e d‖ =
        ⨆ k : ℕ, ‖coef d k‖ := by
    rw [heq d, opNorm_conj_repr, lp.norm_shiftDiagCLM]
    simp only [norm_smul, ContinuousLinearMap.norm_id, mul_one]
  simp_rw [hnorm]; rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (tendsto_shiftBeta_one hα_tend t) (ε / 2) (half_pos hε)
  refine ⟨N, fun d hd ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (Real.iSup_nonneg fun _ ↦ norm_nonneg _)]
  refine (Real.iSup_le (fun k ↦ ?_) (half_pos hε).le).trans_lt (half_lt_self hε)
  dsimp [coef]; split_ifs with hkd
  · exact (Complex.dist_eq _ 1 ▸ (hN (k + off) (hd.trans hkd))).le
  · simp [(half_pos hε).le]

end UnilateralAndTailComplete

/-! ### Concrete non-vacuity witnesses -/

section Witnesses

/-- Concrete non-vacuity witness on `lp (fun _ : ℕ ↦ ℂ) 2` using the Bergman-type regular
weight `k ↦ (k + 1) / (k + 2)` converging to `1`. -/
theorem weightedShift_witness_lp :
    let e : HilbertBasis ℕ ℂ (lp (fun _ : ℕ ↦ ℂ) 2) :=
      HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℂ _)
    let α : ℕ → ℂ := fun k ↦ ((((k : ℝ) + 1) / ((k : ℝ) + 2) : ℝ) : ℂ)
    ∃ hα : BddAbove (Set.range fun k ↦ ‖α k‖),
      IsRegularWeight α ∧ Filter.Tendsto α Filter.atTop (𝓝 1) ∧
        weightedShift e α hα ≠ 0 ∧ weightedShift e α hα ≠ unilateralShift e ∧
        (∀ l : ℕ, ‖weightedShift e α hα ^ l‖ = 1) ∧
        (∀ t : ℤ, ‖weightedShiftPow e α hα t‖ = 1) ∧
        (∀ t : ℤ, Filter.Tendsto
          (fun d ↦ ‖(weightedShiftPow e α hα t - unilateralShiftPow e t) ∘L tailProj e d‖)
          Filter.atTop (𝓝 0)) := by
  intro e α
  have htend_real :
      Filter.Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1) / ((k : ℝ) + 2)) Filter.atTop (𝓝 1) := by
    rw [show (fun k : ℕ ↦ ((k : ℝ) + 1) / ((k : ℝ) + 2)) = fun k : ℕ ↦ 1 - 1 / ((k : ℝ) + 2) by
      ext k; field_simp; ring]
    have hdiv : Filter.Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 2)) Filter.atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (Filter.tendsto_atTop_add_const_right Filter.atTop 2 tendsto_natCast_atTop_atTop)
    simpa using tendsto_const_nhds.sub hdiv
  have htend : Filter.Tendsto α Filter.atTop (𝓝 1) := by
    change Filter.Tendsto (Complex.ofReal ∘ fun k : ℕ ↦ ((k : ℝ) + 1) / ((k : ℝ) + 2))
      Filter.atTop (𝓝 (Complex.ofReal 1))
    exact (Complex.continuous_ofReal.continuousAt.tendsto).comp htend_real
  have hle : ∀ m : ℕ, ‖α m‖ ≤ ‖(1 : ℂ)‖ := fun m ↦ by
    dsimp [α]; rw [Complex.norm_real, Real.norm_of_nonneg (by positivity), norm_one,
      div_le_one (by positivity)]; linarith
  have hreg := (isRegularWeight_iff_norm_le htend).mpr hle
  have hα := bddAbove_range_norm_of_tendsto htend
  refine ⟨hα, hreg, htend, ?_, ?_, fun l ↦ ?_, fun t ↦ ?_, fun t ↦ ?_⟩
  · intro h0; have h0' : weightedShift e α hα (e 0) = 0 := by simp [h0]
    rw [weightedShift_basis] at h0'; exact (e.orthonormal.ne_zero 1) (by simpa [α] using h0')
  · intro heq; have hnorm := congrArg (fun T : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] _ ↦ ‖T (e 0)‖) heq
    rw [weightedShift_basis, unilateralShift_basis, norm_smul, e.orthonormal.norm_eq_one,
      mul_one] at hnorm
    dsimp [α] at hnorm; rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)] at hnorm
    norm_num at hnorm
  · simpa using norm_weightedShift_pow_of_isRegularWeight e hα htend hreg l
  · simpa using norm_weightedShiftPow_of_isRegularWeight e hα htend hreg t
  · exact tendsto_opNorm_weightedShiftPow_sub_unilateralShiftPow_comp_tailProj e hα htend t

/-- Negative witness: a convergent weight sequence with a single initial spike fails
`IsRegularWeight`. -/
theorem not_isRegularWeight_spike_witness :
    let β : ℕ → ℂ := fun k ↦ if k = 0 then 2 else 1
    Filter.Tendsto β Filter.atTop (𝓝 1) ∧ ¬ IsRegularWeight β := by
  intro β
  have htend : Filter.Tendsto β Filter.atTop (𝓝 1) := tendsto_const_nhds.congr' (by
    filter_upwards [Filter.eventually_ge_atTop 1] with k hk; simp [β, show k ≠ 0 by omega])
  exact ⟨htend, fun hreg ↦ by
    have hle := (isRegularWeight_iff_norm_le htend).mp hreg 0; simp [β] at hle⟩

end Witnesses

end Papers.arxiv_2507_17181
