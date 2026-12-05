module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thi Lan Dinh, G. S. Matthijs Jansen, D.
   Russell Luke, "Cyclic Relaxed Douglas-Rachford Splitting for Inconsistent Nonconvex
   Feasibility", arXiv:2502.12285 (v1), https://arxiv.org/abs/2502.12285, DOI:
   https://doi.org/10.1007/s10957-026-02996-2. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Hull
public import Papers.arxiv_2502_12285.Defs

import Mathlib.Analysis.Convex.Combination

/-!
# Characterization and Shadows of Cyclic Relaxed Douglas--Rachford Fixed Points

Fixed-point representation theorems, convex-hull and intersection bounds, extended versus standard
cyclic projection fixed-point equivalence, and affine shadow inclusions for the cyclic relaxed
Douglas--Rachford operator (`main.tex`, Section 3.1).

## Main declarations

- **Fixed-point representation sets and trajectory telescoping**: `fixPointSetM1`,
  `fixPointSetM2`, `trajectory_relaxedDR_telescope`.
- **Cyclic relaxed Douglas--Rachford fixed-point characterization**:
  `sum_cyclicRelaxedDR_weights`,
  `fixSet_cyclicRelaxedDROp_eq_fixPointSetM1`,
  `cyclicRelaxedDR_weights_nonneg`,
  `fixSet_cyclicRelaxedDROp_one_eq_fixPointSetM2`.
- **Convex-hull and common-intersection inclusions**:
  `fixSet_cyclicRelaxedDROp_subset_convexHull_iUnion`,
  `iInter_subset_fixSet_cyclicRelaxedDROp`,
  `iInter_subset_fixSet_subset_convexHull_iUnion`.
- **Extended versus standard cyclic projection fixed points**:
  `fixSet_extCyclicProjOp_eq_fixSet_cyclicProjOp`.
- **Affine subspace relaxed Douglas--Rachford single-valuedness and shadow inclusions**:
  `relaxedDROp_affineSubspace_eq_singleton`,
  `isSingleValuedAt_relaxedDROp_affineSubspace`,
  `isSingleValuedOn_relaxedDROp_affineSubspace`,
  `relaxedDROp_affineSubspace_zero`,
  `setComp_metricProjSet_cyclicRelaxedDROp_zero_affineSubspace`,
  `extCyclicProjOp_eq_metricProjSet_of_mem_fixSet`,
  `shadow_fixSet_cyclicRelaxedDROp_subset_fixSet_extCyclicProjOp`,
  `fixSet_extCyclicProjOp_nonempty_of_fixSet_cyclicRelaxedDROp_nonempty`,
  `image_extCyclicProjOp_fixSet_cyclicRelaxedDROp_subset`,
  `image_setComp_metricProjSet_cyclicRelaxedDROp_zero_fixSet_subset`,
  `shadow_fixSet_cyclicRelaxedDROp_subset_of_finiteDimensional`,
  `fixSet_extCyclicProjOp_nonempty_of_finiteDimensional`,
  `image_extCyclicProjOp_fixSet_subset_of_finiteDimensional`,
  `shadow_cyclicRelaxedDROp_zero_fixSet_subset_of_finiteDimensional`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2502.12285v1`, Section 3.1):
- Equations `\eqref{e:inter}`--`\eqref{eq:.x}` and `\label{theo:characterization.fix.T}`
  (`\label{theo:characterization.fix.T i}`, lines 578--734): `fixPointSetM1`, `fixPointSetM2`,
  `trajectory_relaxedDR_telescope`, `sum_cyclicRelaxedDR_weights`,
  `fixSet_cyclicRelaxedDROp_eq_fixPointSetM1`, `cyclicRelaxedDR_weights_nonneg`,
  `fixSet_cyclicRelaxedDROp_one_eq_fixPointSetM2`.
- `\label{coro:fixed.points.in.convexhull}` (lines 742--749):
  `fixSet_cyclicRelaxedDROp_subset_convexHull_iUnion`.
- `\label{rem:intersection.subset.fixed.points}` and equation `(20)` (lines 750--792):
  `iInter_subset_fixSet_cyclicRelaxedDROp`, `iInter_subset_fixSet_subset_convexHull_iUnion`.
- `\label{prop:shadow.fixed.point.subset.CP}` (`\label{prop:shadow.fixed.point.subset.CP i}`,
  lines 823--888): `extCyclicProjOp_eq_metricProjSet_of_mem_fixSet`,
  `shadow_fixSet_cyclicRelaxedDROp_subset_fixSet_extCyclicProjOp`,
  `fixSet_extCyclicProjOp_nonempty_of_fixSet_cyclicRelaxedDROp_nonempty`,
  `image_extCyclicProjOp_fixSet_cyclicRelaxedDROp_subset`,
  `image_setComp_metricProjSet_cyclicRelaxedDROp_zero_fixSet_subset`,
  `shadow_fixSet_cyclicRelaxedDROp_subset_of_finiteDimensional`,
  `fixSet_extCyclicProjOp_nonempty_of_finiteDimensional`,
  `image_extCyclicProjOp_fixSet_subset_of_finiteDimensional`,
  `shadow_cyclicRelaxedDROp_zero_fixSet_subset_of_finiteDimensional`.
- `\label{rem:fix.CP.bar.eq.fix.CP}` (lines 890--894):
  `fixSet_extCyclicProjOp_eq_fixSet_cyclicProjOp`.

## Formalization Notes

None.
-/

@[expose] public section

open Set

namespace Papers.arxiv_2502_12285

/-! ### Fixed-point representation sets and trajectory telescoping -/

section RepresentationSets

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- Fixed-point linear-combination representation set $\mathcal{M}_1$ for the cyclic relaxed
Douglas--Rachford operator with relaxation parameter `lam`. -/
def fixPointSetM1 {m : ℕ} (hm : 0 < m) (A : Fin m → Set E) (lam : ℝ) : Set E :=
  {x : E | ∃ (xSeq : Fin (m + 1) → E) (p q y : Fin m → E),
    xSeq (Fin.last m) = x ∧
    (∀ j : Fin m,
      relaxedDROp (A j) (A (cyclicNext hm j)) lam (xSeq j.succ) = {xSeq j.castSucc}) ∧
    (∀ j : Fin m, p j ∈ NormedSpace.metricProjSet (A (cyclicNext hm j)) (xSeq j.succ)) ∧
    (∀ j : Fin m, y j = (2 : ℝ) • p j - xSeq j.succ) ∧
    (∀ j : Fin m, q j ∈ NormedSpace.metricProjSet (A j) (y j)) ∧
    x = ∑ j : Fin m, ((lam ^ (j.val + 1) / (1 - lam ^ m)) • q j +
      ((1 - 2 * lam) * lam ^ j.val / (1 - lam ^ m)) • p j)}

theorem fixPointSetM1_def {m : ℕ} (hm : 0 < m) (A : Fin m → Set E) (lam : ℝ) :
    fixPointSetM1 hm A lam =
      {x : E | ∃ (xSeq : Fin (m + 1) → E) (p q y : Fin m → E),
        xSeq (Fin.last m) = x ∧
        (∀ j : Fin m,
          relaxedDROp (A j) (A (cyclicNext hm j)) lam (xSeq j.succ) = {xSeq j.castSucc}) ∧
        (∀ j : Fin m, p j ∈ NormedSpace.metricProjSet (A (cyclicNext hm j)) (xSeq j.succ)) ∧
        (∀ j : Fin m, y j = (2 : ℝ) • p j - xSeq j.succ) ∧
        (∀ j : Fin m, q j ∈ NormedSpace.metricProjSet (A j) (y j)) ∧
        x = ∑ j : Fin m, ((lam ^ (j.val + 1) / (1 - lam ^ m)) • q j +
          ((1 - 2 * lam) * lam ^ j.val / (1 - lam ^ m)) • p j)} := rfl

@[simp, grind =]
theorem mem_fixPointSetM1_iff {m : ℕ} {hm : 0 < m} {A : Fin m → Set E} {lam : ℝ} {x : E} :
    x ∈ fixPointSetM1 hm A lam ↔
      ∃ (xSeq : Fin (m + 1) → E) (p q y : Fin m → E),
        xSeq (Fin.last m) = x ∧
        (∀ j : Fin m,
          relaxedDROp (A j) (A (cyclicNext hm j)) lam (xSeq j.succ) = {xSeq j.castSucc}) ∧
        (∀ j : Fin m, p j ∈ NormedSpace.metricProjSet (A (cyclicNext hm j)) (xSeq j.succ)) ∧
        (∀ j : Fin m, y j = (2 : ℝ) • p j - xSeq j.succ) ∧
        (∀ j : Fin m, q j ∈ NormedSpace.metricProjSet (A j) (y j)) ∧
        x = ∑ j : Fin m, ((lam ^ (j.val + 1) / (1 - lam ^ m)) • q j +
          ((1 - 2 * lam) * lam ^ j.val / (1 - lam ^ m)) • p j) := Iff.rfl

/-- Fixed-point projection-difference representation set $\mathcal{M}_2$ for the unrelaxed
(`lam = 1`) cyclic Douglas--Rachford operator. -/
def fixPointSetM2 {m : ℕ} (hm : 0 < m) (A : Fin m → Set E) : Set E :=
  {x : E | ∃ (xSeq : Fin (m + 1) → E) (p q y : Fin m → E),
    xSeq (Fin.last m) = x ∧
    (∀ j : Fin m,
      relaxedDROp (A j) (A (cyclicNext hm j)) 1 (xSeq j.succ) = {xSeq j.castSucc}) ∧
    (∀ j : Fin m, p j ∈ NormedSpace.metricProjSet (A (cyclicNext hm j)) (xSeq j.succ)) ∧
    (∀ j : Fin m, y j = (2 : ℝ) • p j - xSeq j.succ) ∧
    (∀ j : Fin m, q j ∈ NormedSpace.metricProjSet (A j) (y j)) ∧
    p ⟨m - 1, Nat.sub_lt hm Nat.zero_lt_one⟩ =
      (∑ j : Fin m, q j) -
        ∑ j : Fin (m - 1), p ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.sub_le m 1)⟩}

theorem fixPointSetM2_def {m : ℕ} (hm : 0 < m) (A : Fin m → Set E) :
    fixPointSetM2 hm A =
      {x : E | ∃ (xSeq : Fin (m + 1) → E) (p q y : Fin m → E),
        xSeq (Fin.last m) = x ∧
        (∀ j : Fin m,
          relaxedDROp (A j) (A (cyclicNext hm j)) 1 (xSeq j.succ) = {xSeq j.castSucc}) ∧
        (∀ j : Fin m, p j ∈ NormedSpace.metricProjSet (A (cyclicNext hm j)) (xSeq j.succ)) ∧
        (∀ j : Fin m, y j = (2 : ℝ) • p j - xSeq j.succ) ∧
        (∀ j : Fin m, q j ∈ NormedSpace.metricProjSet (A j) (y j)) ∧
        p ⟨m - 1, Nat.sub_lt hm Nat.zero_lt_one⟩ =
          (∑ j : Fin m, q j) -
            ∑ j : Fin (m - 1), p ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.sub_le m 1)⟩} := rfl

@[simp, grind =]
theorem mem_fixPointSetM2_iff {m : ℕ} {hm : 0 < m} {A : Fin m → Set E} {x : E} :
    x ∈ fixPointSetM2 hm A ↔
      ∃ (xSeq : Fin (m + 1) → E) (p q y : Fin m → E),
        xSeq (Fin.last m) = x ∧
        (∀ j : Fin m,
          relaxedDROp (A j) (A (cyclicNext hm j)) 1 (xSeq j.succ) = {xSeq j.castSucc}) ∧
        (∀ j : Fin m, p j ∈ NormedSpace.metricProjSet (A (cyclicNext hm j)) (xSeq j.succ)) ∧
        (∀ j : Fin m, y j = (2 : ℝ) • p j - xSeq j.succ) ∧
        (∀ j : Fin m, q j ∈ NormedSpace.metricProjSet (A j) (y j)) ∧
        p ⟨m - 1, Nat.sub_lt hm Nat.zero_lt_one⟩ =
          (∑ j : Fin m, q j) -
            ∑ j : Fin (m - 1), p ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.sub_le m 1)⟩ := Iff.rfl

end RepresentationSets

section TelescopingAndWeights

/-- Telescoping expansion along any `m`-step trajectory `xSeq : Fin (m + 1) → E` satisfying the
linearized relaxed Douglas--Rachford recursion
`xSeq j.castSucc = lam • q j + (1 - 2 * lam) • p j + lam • xSeq j.succ`. -/
theorem trajectory_relaxedDR_telescope {E : Type*} [AddCommGroup E] [Module ℝ E] {m : ℕ}
    {lam : ℝ} {xSeq : Fin (m + 1) → E} {p q : Fin m → E}
    (hstep : ∀ j : Fin m,
      xSeq j.castSucc = lam • q j + (1 - 2 * lam) • p j + lam • xSeq j.succ) :
    xSeq 0 =
      (∑ j : Fin m, (lam ^ (j.val + 1) • q j + ((1 - 2 * lam) * lam ^ j.val) • p j)) +
        lam ^ m • xSeq (Fin.last m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hinit := ih (xSeq := fun i ↦ xSeq i.castSucc) (p := fun j ↦ p j.castSucc)
      (q := fun j ↦ q j.castSucc) (fun j ↦ by
        simpa only [Fin.succ_castSucc] using hstep j.castSucc)
    have hlast := hstep (Fin.last m)
    rw [Fin.succ_last] at hlast
    rw [Fin.castSucc_zero] at hinit
    rw [hinit, hlast, Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, smul_add, smul_smul]
    have hpow : lam ^ m * lam = lam ^ (m + 1) := (pow_succ lam m).symm
    have hmul : lam ^ m * (1 - 2 * lam) = (1 - 2 * lam) * lam ^ m := mul_comm _ _
    rw [hpow, hmul, ← add_assoc]

private lemma sum_sub_pow_succ_fin (lam : ℝ) (m : ℕ) :
    ∑ j : Fin m, (lam ^ j.val - lam ^ (j.val + 1)) = 1 - lam ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih]
    ring

/-- For `0 < m` and `lam ∈ [0, 1)`, the `2m` linear-combination weights of `fixPointSetM1` sum to
`1`. -/
theorem sum_cyclicRelaxedDR_weights {m : ℕ} (hm : 0 < m) {lam : ℝ}
    (hlam : lam ∈ Ico (0 : ℝ) 1) :
    ∑ j : Fin m, (lam ^ (j.val + 1) / (1 - lam ^ m) +
      (1 - 2 * lam) * lam ^ j.val / (1 - lam ^ m)) = 1 := by
  have hden : 0 < 1 - lam ^ m := sub_pos.mpr (pow_lt_one₀ hlam.1 hlam.2 hm.ne')
  have hterm (j : Fin m) :
      lam ^ (j.val + 1) / (1 - lam ^ m) + (1 - 2 * lam) * lam ^ j.val / (1 - lam ^ m) =
        (lam ^ j.val - lam ^ (j.val + 1)) / (1 - lam ^ m) := by
    rw [← add_div]
    congr 1
    rw [pow_succ']
    ring
  simp_rw [hterm, ← Finset.sum_div, sum_sub_pow_succ_fin]
  exact div_self hden.ne'

/-- For `0 < m` and `lam ∈ [0, 1 / 2]`, every weight in `fixPointSetM1` is nonnegative. -/
theorem cyclicRelaxedDR_weights_nonneg {m : ℕ} (hm : 0 < m) {lam : ℝ}
    (hlam : lam ∈ Icc (0 : ℝ) (1 / 2)) (j : Fin m) :
    0 ≤ lam ^ (j.val + 1) / (1 - lam ^ m) ∧
      0 ≤ (1 - 2 * lam) * lam ^ j.val / (1 - lam ^ m) := by
  have hlt1 : lam < 1 := by linarith [hlam.2]
  have hden : 0 < 1 - lam ^ m := sub_pos.mpr (pow_lt_one₀ hlam.1 hlt1 hm.ne')
  refine ⟨div_nonneg (pow_nonneg hlam.1 _) hden.le,
    div_nonneg (mul_nonneg (by linarith [hlam.2]) (pow_nonneg hlam.1 _)) hden.le⟩

end TelescopingAndWeights

/-! ### Characterization of fixed points, convex-hull bound, and intersection inclusion -/

section FixedPointCharacterization

private lemma sum_fin_eq_sum_pred_add_last {M : Type*} [AddCommMonoid M] {m : ℕ} (hm : 0 < m)
    (p : Fin m → M) :
    ∑ j : Fin m, p j =
      (∑ j : Fin (m - 1), p ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.sub_le m 1)⟩) +
        p ⟨m - 1, Nat.sub_lt hm Nat.zero_lt_one⟩ := by
  cases m with
  | zero => exact (Nat.lt_irrefl 0 hm).elim
  | succ k => exact Fin.sum_univ_castSucc p

/-- Common intersection inclusion: any point lying in all sets `A j` (`j : Fin m`) is a fixed point
of `cyclicRelaxedDROp hm A lam` for every relaxation parameter `lam : ℝ`. -/
theorem iInter_subset_fixSet_cyclicRelaxedDROp {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {m : ℕ} (hm : 0 < m) (A : Fin m → Set E) (lam : ℝ) :
    (⋂ j : Fin m, A j) ⊆ fixSet (cyclicRelaxedDROp hm A lam) := by
  intro x hx
  have hxA : ∀ j : Fin m, x ∈ A j := mem_iInter.mp hx
  rw [mem_fixSet_iff, mem_cyclicRelaxedDROp_iff]
  refine ⟨fun _ ↦ x, rfl, rfl, fun j ↦ ?_⟩
  rw [relaxedDROp_eq_singleton_of_mem (hxA j) (hxA (cyclicNext hm j)) lam]
  exact mem_singleton x

section ProperInnerProduct

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [ProperSpace E]

/-- Fixed-point characterization for `lam ∈ [0, 1)` in a proper real inner product space
(generalizing finite-dimensional Euclidean spaces): when each `A j` is nonempty and closed and each
two-set step operator `relaxedDROp (A i) (A (cyclicNext hm i)) lam` is single-valued on the
corresponding suffix image of `fixSet (cyclicRelaxedDROp hm A lam)`, the fixed-point set equals
`fixPointSetM1 hm A lam`. -/
theorem fixSet_cyclicRelaxedDROp_eq_fixPointSetM1 {m : ℕ} (hm : 0 < m) {A : Fin m → Set E}
    {lam : ℝ} (hne : ∀ j : Fin m, (A j).Nonempty) (hA : ∀ j : Fin m, IsClosed (A j))
    (hlam : lam ∈ Ico (0 : ℝ) 1)
    (hSV : ∀ i : Fin m, IsSingleValuedOn (relaxedDROp (A i) (A (cyclicNext hm i)) lam)
      (SetValuedMap.image (cyclicRelaxedDRSuffix hm A lam i.succ)
        (fixSet (cyclicRelaxedDROp hm A lam)))) :
    fixSet (cyclicRelaxedDROp hm A lam) = fixPointSetM1 hm A lam := by
  have hden : 1 - lam ^ m ≠ 0 := (sub_pos.mpr (pow_lt_one₀ hlam.1 hlam.2 hm.ne')).ne'
  ext x
  rw [mem_fixSet_iff, mem_fixPointSetM1_iff]
  constructor
  · intro hx
    have hxFix : x ∈ fixSet (cyclicRelaxedDROp hm A lam) := mem_fixSet_iff.mpr hx
    obtain ⟨xSeq, hlast, hx0, hstep⟩ := mem_cyclicRelaxedDROp_iff.mp hx
    have hSV' : ∀ j : Fin m, IsSingleValuedOn (relaxedDROp (A j) (A (cyclicNext hm j)) lam)
        (SetValuedMap.image
          (chainSuffix (fun k ↦ relaxedDROp (A k) (A (cyclicNext hm k)) lam) j.succ)
          (fixSet (cyclicRelaxedDROp hm A lam))) := by
      intro j
      simpa only [cyclicRelaxedDRSuffix_def] using hSV j
    have hsing : ∀ j : Fin m,
        relaxedDROp (A j) (A (cyclicNext hm j)) lam (xSeq j.succ) = {xSeq j.castSucc} :=
      (chainSuffix_eq_singleton_of_trajectory hSV' hxFix hlast hstep).2
    choose p hp using fun j : Fin m ↦
      metricProjSet_nonempty_of_isClosed (hA (cyclicNext hm j)) (hne (cyclicNext hm j))
        (xSeq j.succ)
    let y : Fin m → E := fun j ↦ (2 : ℝ) • p j - xSeq j.succ
    choose q hq using fun j : Fin m ↦
      metricProjSet_nonempty_of_isClosed (hA j) (hne j) (y j)
    have hlin : ∀ j : Fin m,
        xSeq j.castSucc = lam • q j + (1 - 2 * lam) • p j + lam • xSeq j.succ :=
      fun j ↦ relaxedDROp_eq_linear_comb_of_eq_singleton (hsing j) (hp j) (hq j)
    have htel := trajectory_relaxedDR_telescope hlin
    rw [hx0, hlast] at htel
    have hsub : (1 - lam ^ m) • x =
        ∑ j : Fin m, (lam ^ (j.val + 1) • q j + ((1 - 2 * lam) * lam ^ j.val) • p j) := by
      rw [sub_smul, one_smul]
      exact sub_eq_of_eq_add htel
    refine ⟨xSeq, p, q, y, hlast, hsing, hp, fun _ ↦ rfl, hq, ?_⟩
    calc x = (1 - lam ^ m)⁻¹ • ((1 - lam ^ m) • x) := (inv_smul_smul₀ hden x).symm
      _ = (1 - lam ^ m)⁻¹ •
            ∑ j : Fin m, (lam ^ (j.val + 1) • q j + ((1 - 2 * lam) * lam ^ j.val) • p j) := by
          rw [hsub]
      _ = ∑ j : Fin m, ((lam ^ (j.val + 1) / (1 - lam ^ m)) • q j +
            ((1 - 2 * lam) * lam ^ j.val / (1 - lam ^ m)) • p j) := by
          rw [Finset.smul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [smul_add, smul_smul, smul_smul, inv_mul_eq_div, inv_mul_eq_div]
  · rintro ⟨xSeq, p, q, y, hlast, hsing, hp, hy, hq, hxrep⟩
    have hlin : ∀ j : Fin m,
        xSeq j.castSucc = lam • q j + (1 - 2 * lam) • p j + lam • xSeq j.succ := fun j ↦ by
      have hqj : q j ∈ NormedSpace.metricProjSet (A j) ((2 : ℝ) • p j - xSeq j.succ) :=
        hy j ▸ hq j
      exact relaxedDROp_eq_linear_comb_of_eq_singleton (hsing j) (hp j) hqj
    have htel := trajectory_relaxedDR_telescope hlin
    have hsum : ∑ j : Fin m, (lam ^ (j.val + 1) • q j + ((1 - 2 * lam) * lam ^ j.val) • p j) =
        (1 - lam ^ m) • x := by
      calc ∑ j : Fin m, (lam ^ (j.val + 1) • q j + ((1 - 2 * lam) * lam ^ j.val) • p j)
          = (1 - lam ^ m) • ∑ j : Fin m,
              ((lam ^ (j.val + 1) / (1 - lam ^ m)) • q j +
                ((1 - 2 * lam) * lam ^ j.val / (1 - lam ^ m)) • p j) := by
            rw [Finset.smul_sum]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hden, mul_div_cancel₀ _ hden]
        _ = (1 - lam ^ m) • x := by rw [← hxrep]
    have hx0 : xSeq 0 = x := by
      rw [htel, hsum, hlast, sub_smul, one_smul, sub_add_cancel]
    exact mem_cyclicRelaxedDROp_iff.mpr ⟨xSeq, hlast, hx0, fun j ↦ by
      rw [hsing j]; exact mem_singleton _⟩

/-- Fixed-point characterization for the unrelaxed (`lam = 1`) cyclic Douglas--Rachford operator in
a proper real inner product space (generalizing finite-dimensional Euclidean spaces): under
nonemptiness, closedness, and suffix single-valuedness at `lam = 1`, the fixed-point set equals
`fixPointSetM2 hm A`. -/
theorem fixSet_cyclicRelaxedDROp_one_eq_fixPointSetM2 {m : ℕ} (hm : 0 < m)
    {A : Fin m → Set E} (hne : ∀ j : Fin m, (A j).Nonempty) (hA : ∀ j : Fin m, IsClosed (A j))
    (hSV : ∀ i : Fin m, IsSingleValuedOn (relaxedDROp (A i) (A (cyclicNext hm i)) 1)
      (SetValuedMap.image (cyclicRelaxedDRSuffix hm A 1 i.succ)
        (fixSet (cyclicRelaxedDROp hm A 1)))) :
    fixSet (cyclicRelaxedDROp hm A 1) = fixPointSetM2 hm A := by
  have hsimp (p q : Fin m → E) :
      (∑ j : Fin m, ((1 : ℝ) ^ (j.val + 1) • q j +
        ((1 - 2 * (1 : ℝ)) * (1 : ℝ) ^ j.val) • p j)) =
          (∑ j : Fin m, q j) - ∑ j : Fin m, p j := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [one_pow, mul_one, one_smul]
    rw [show (1 : ℝ) - 2 = -1 by norm_num, neg_one_smul, ← sub_eq_add_neg]
  ext x
  rw [mem_fixSet_iff, mem_fixPointSetM2_iff]
  constructor
  · intro hx
    have hxFix : x ∈ fixSet (cyclicRelaxedDROp hm A 1) := mem_fixSet_iff.mpr hx
    obtain ⟨xSeq, hlast, hx0, hstep⟩ := mem_cyclicRelaxedDROp_iff.mp hx
    have hSV' : ∀ j : Fin m, IsSingleValuedOn (relaxedDROp (A j) (A (cyclicNext hm j)) 1)
        (SetValuedMap.image
          (chainSuffix (fun k ↦ relaxedDROp (A k) (A (cyclicNext hm k)) 1) j.succ)
          (fixSet (cyclicRelaxedDROp hm A 1))) := by
      intro j
      simpa only [cyclicRelaxedDRSuffix_def] using hSV j
    have hsing : ∀ j : Fin m,
        relaxedDROp (A j) (A (cyclicNext hm j)) 1 (xSeq j.succ) = {xSeq j.castSucc} :=
      (chainSuffix_eq_singleton_of_trajectory hSV' hxFix hlast hstep).2
    choose p hp using fun j : Fin m ↦
      metricProjSet_nonempty_of_isClosed (hA (cyclicNext hm j)) (hne (cyclicNext hm j))
        (xSeq j.succ)
    let y : Fin m → E := fun j ↦ (2 : ℝ) • p j - xSeq j.succ
    choose q hq using fun j : Fin m ↦
      metricProjSet_nonempty_of_isClosed (hA j) (hne j) (y j)
    have hlin : ∀ j : Fin m,
        xSeq j.castSucc = (1 : ℝ) • q j + (1 - 2 * (1 : ℝ)) • p j + (1 : ℝ) • xSeq j.succ :=
      fun j ↦ relaxedDROp_eq_linear_comb_of_eq_singleton (hsing j) (hp j) (hq j)
    have htel := trajectory_relaxedDR_telescope hlin
    rw [hx0, hlast, hsimp p q, one_pow, one_smul] at htel
    have hsum_eq : ∑ j : Fin m, q j = ∑ j : Fin m, p j := by
      have hsub := congrArg (· - x) htel.symm
      rw [add_sub_cancel_right, sub_self] at hsub
      exact sub_eq_zero.mp hsub
    refine ⟨xSeq, p, q, y, hlast, hsing, hp, fun _ ↦ rfl, hq, ?_⟩
    rw [hsum_eq, sum_fin_eq_sum_pred_add_last hm p, add_sub_cancel_left]
  · rintro ⟨xSeq, p, q, y, hlast, hsing, hp, hy, hq, hpeq⟩
    have hlin : ∀ j : Fin m,
        xSeq j.castSucc = (1 : ℝ) • q j + (1 - 2 * (1 : ℝ)) • p j + (1 : ℝ) • xSeq j.succ :=
      fun j ↦ by
        have hqj : q j ∈ NormedSpace.metricProjSet (A j) ((2 : ℝ) • p j - xSeq j.succ) :=
          hy j ▸ hq j
        exact relaxedDROp_eq_linear_comb_of_eq_singleton (hsing j) (hp j) hqj
    have htel := trajectory_relaxedDR_telescope hlin
    have hzero : (∑ j : Fin m, q j) - ∑ j : Fin m, p j = 0 := by
      rw [sum_fin_eq_sum_pred_add_last hm p, hpeq]
      abel
    have hx0 : xSeq 0 = x := by
      rw [htel, hsimp p q, hzero, zero_add, one_pow, one_smul, hlast]
    exact mem_cyclicRelaxedDROp_iff.mpr ⟨xSeq, hlast, hx0, fun j ↦ by
      rw [hsing j]; exact mem_singleton _⟩

/-- Convex-hull inclusion for `lam ∈ [0, 1 / 2]` in a proper real inner product space: under the
nonemptiness, closedness, and suffix single-valuedness hypotheses, every fixed point of
`cyclicRelaxedDROp hm A lam` belongs to `convexHull ℝ (⋃ j : Fin m, A j)`. -/
theorem fixSet_cyclicRelaxedDROp_subset_convexHull_iUnion {m : ℕ} (hm : 0 < m)
    {A : Fin m → Set E} {lam : ℝ} (hne : ∀ j : Fin m, (A j).Nonempty)
    (hA : ∀ j : Fin m, IsClosed (A j)) (hlam : lam ∈ Icc (0 : ℝ) (1 / 2))
    (hSV : ∀ i : Fin m, IsSingleValuedOn (relaxedDROp (A i) (A (cyclicNext hm i)) lam)
      (SetValuedMap.image (cyclicRelaxedDRSuffix hm A lam i.succ)
        (fixSet (cyclicRelaxedDROp hm A lam)))) :
    fixSet (cyclicRelaxedDROp hm A lam) ⊆ convexHull ℝ (⋃ j : Fin m, A j) := by
  have hIco : lam ∈ Ico (0 : ℝ) 1 := ⟨hlam.1, by linarith [hlam.2]⟩
  rw [fixSet_cyclicRelaxedDROp_eq_fixPointSetM1 hm hne hA hIco hSV]
  intro x hx
  obtain ⟨xSeq, p, q, _, _, _, hp, _, hq, hxrep⟩ := mem_fixPointSetM1_iff.mp hx
  let w : Fin m ⊕ Fin m → ℝ :=
    Sum.elim (fun j ↦ lam ^ (j.val + 1) / (1 - lam ^ m))
      (fun j ↦ (1 - 2 * lam) * lam ^ j.val / (1 - lam ^ m))
  let z : Fin m ⊕ Fin m → E := Sum.elim q p
  have hw_nonneg : ∀ k ∈ (Finset.univ : Finset (Fin m ⊕ Fin m)), 0 ≤ w k := by
    rintro (j | j) _
    · exact (cyclicRelaxedDR_weights_nonneg hm hlam j).1
    · exact (cyclicRelaxedDR_weights_nonneg hm hlam j).2
  have hw_sum : ∑ k ∈ (Finset.univ : Finset (Fin m ⊕ Fin m)), w k = 1 := by
    rw [Fintype.sum_sum_type, ← Finset.sum_add_distrib]
    exact sum_cyclicRelaxedDR_weights hm hIco
  have hz_mem : ∀ k ∈ (Finset.univ : Finset (Fin m ⊕ Fin m)),
      z k ∈ convexHull ℝ (⋃ j : Fin m, A j) := by
    rintro (j | j) _
    · exact subset_convexHull ℝ _ (mem_iUnion.mpr ⟨j, NormedSpace.metricProjSet_subset _ _ (hq j)⟩)
    · exact subset_convexHull ℝ _
        (mem_iUnion.mpr ⟨cyclicNext hm j, NormedSpace.metricProjSet_subset _ _ (hp j)⟩)
  have hcomb : ∑ k ∈ (Finset.univ : Finset (Fin m ⊕ Fin m)), w k • z k = x := by
    rw [Fintype.sum_sum_type, ← Finset.sum_add_distrib]
    exact hxrep.symm
  rw [← hcomb]
  exact (convex_convexHull ℝ (⋃ j : Fin m, A j)).sum_mem hw_nonneg hw_sum hz_mem

/-- Two-sided sandwich bounding `fixSet (cyclicRelaxedDROp hm A lam)` between the common
intersection `⋂ j, A j` and the convex hull `convexHull ℝ (⋃ j, A j)` for `lam ∈ [0, 1 / 2]`. -/
theorem iInter_subset_fixSet_subset_convexHull_iUnion {m : ℕ} (hm : 0 < m)
    {A : Fin m → Set E} {lam : ℝ} (hne : ∀ j : Fin m, (A j).Nonempty)
    (hA : ∀ j : Fin m, IsClosed (A j)) (hlam : lam ∈ Icc (0 : ℝ) (1 / 2))
    (hSV : ∀ i : Fin m, IsSingleValuedOn (relaxedDROp (A i) (A (cyclicNext hm i)) lam)
      (SetValuedMap.image (cyclicRelaxedDRSuffix hm A lam i.succ)
        (fixSet (cyclicRelaxedDROp hm A lam)))) :
    (⋂ j : Fin m, A j) ⊆ fixSet (cyclicRelaxedDROp hm A lam) ∧
      fixSet (cyclicRelaxedDROp hm A lam) ⊆ convexHull ℝ (⋃ j : Fin m, A j) :=
  ⟨iInter_subset_fixSet_cyclicRelaxedDROp hm A lam,
    fixSet_cyclicRelaxedDROp_subset_convexHull_iUnion hm hne hA hlam hSV⟩

end ProperInnerProduct

end FixedPointCharacterization

/-! ### Equivalence of extended and standard cyclic projection fixed points -/

section ExtendedCyclicProjections

/-- In any metric space, the fixed-point set of the extended cyclic projection operator
$T_{\overline{CP}} = P_{A_1} \circ \dots \circ P_{A_m} \circ P_{A_1}$ coincides with the
fixed-point set of $T_{CP} = P_{A_1} \circ \dots \circ P_{A_m}$. -/
theorem fixSet_extCyclicProjOp_eq_fixSet_cyclicProjOp {X : Type*} [MetricSpace X] {m : ℕ}
    (hm : 0 < m) (A : Fin m → Set X) :
    fixSet (extCyclicProjOp hm A) = fixSet (cyclicProjOp m A) := by
  have hmemA0 : ∀ {x y : X}, x ∈ cyclicProjOp m A y → x ∈ A ⟨0, hm⟩ := by
    intro x y hxy
    rw [cyclicProjOp_apply, mem_chainComp_iff] at hxy
    obtain ⟨z, _, hz0, hstep⟩ := hxy
    have h0 : (⟨0, hm⟩ : Fin m).castSucc = 0 := rfl
    have hproj := hstep ⟨0, hm⟩
    rw [h0, hz0] at hproj
    exact NormedSpace.metricProjSet_subset _ _ hproj
  ext x
  rw [mem_fixSet_iff, mem_fixSet_iff, extCyclicProjOp_apply, mem_setComp_iff]
  constructor
  · rintro ⟨p, hp, hxp⟩
    have hxA0 : x ∈ A ⟨0, hm⟩ := hmemA0 hxp
    rw [metricProjSet_eq_singleton_of_mem hxA0, mem_singleton_iff] at hp
    exact hp ▸ hxp
  · intro hx
    exact ⟨x, NormedSpace.self_mem_metricProjSet (hmemA0 hx), hx⟩

end ExtendedCyclicProjections

/-! ### Shadow inclusions for affine subspaces -/

section AffineShadows

section OrthogonalProjection

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- For nonempty affine subspaces `s₁, s₂` whose directions admit orthogonal projections, the
two-set relaxed Douglas--Rachford operator `relaxedDROp (s₁ : Set E) (s₂ : Set E) lam` is globally
a singleton expressed via `affineStarProjection`. -/
theorem relaxedDROp_affineSubspace_eq_singleton (s₁ s₂ : AffineSubspace ℝ E) [Nonempty s₁]
    [Nonempty s₂] [s₁.direction.HasOrthogonalProjection] [s₂.direction.HasOrthogonalProjection]
    (lam : ℝ) (x : E) :
    relaxedDROp (s₁ : Set E) (s₂ : Set E) lam x =
      {lam • affineStarProjection s₁ ((2 : ℝ) • affineStarProjection s₂ x - x) +
        (1 - 2 * lam) • affineStarProjection s₂ x + lam • x} := by
  ext w
  rw [relaxedDROp_eq_linear_comb, Set.mem_ofPred_eq, metricProjSet_affineSubspace_eq_singleton]
  simp only [mem_singleton_iff, exists_eq_left, metricProjSet_affineSubspace_eq_singleton]

/-- Pointwise single-valuedness of `relaxedDROp` for nonempty affine subspaces admitting orthogonal
projections. -/
theorem isSingleValuedAt_relaxedDROp_affineSubspace (s₁ s₂ : AffineSubspace ℝ E) [Nonempty s₁]
    [Nonempty s₂] [s₁.direction.HasOrthogonalProjection] [s₂.direction.HasOrthogonalProjection]
    (lam : ℝ) (x : E) :
    IsSingleValuedAt (relaxedDROp (s₁ : Set E) (s₂ : Set E) lam) x :=
  ⟨_, relaxedDROp_affineSubspace_eq_singleton s₁ s₂ lam x⟩

/-- Setwise single-valuedness of `relaxedDROp` on any subset `U` for nonempty affine subspaces
admitting orthogonal projections. -/
theorem isSingleValuedOn_relaxedDROp_affineSubspace (s₁ s₂ : AffineSubspace ℝ E) [Nonempty s₁]
    [Nonempty s₂] [s₁.direction.HasOrthogonalProjection] [s₂.direction.HasOrthogonalProjection]
    (lam : ℝ) (U : Set E) :
    IsSingleValuedOn (relaxedDROp (s₁ : Set E) (s₂ : Set E) lam) U :=
  fun x _ ↦ isSingleValuedAt_relaxedDROp_affineSubspace s₁ s₂ lam x

/-- At `lam = 0`, `relaxedDROp (s₁ : Set E) (s₂ : Set E) 0` reduces to
`NormedSpace.metricProjSet (s₂ : Set E)` for nonempty affine subspaces admitting orthogonal
projections. -/
theorem relaxedDROp_affineSubspace_zero (s₁ s₂ : AffineSubspace ℝ E) [Nonempty s₁]
    [Nonempty s₂] [s₁.direction.HasOrthogonalProjection] [s₂.direction.HasOrthogonalProjection]
    (x : E) :
    relaxedDROp (s₁ : Set E) (s₂ : Set E) 0 x = NormedSpace.metricProjSet (s₂ : Set E) x := by
  rw [relaxedDROp_affineSubspace_eq_singleton, metricProjSet_affineSubspace_eq_singleton]
  simp

/-- Composing `NormedSpace.metricProjSet (S ⟨0, hm⟩ : Set E)` on the left of
`cyclicRelaxedDROp hm (fun j ↦ (S j : Set E)) 0` yields `extCyclicProjOp` for nonempty affine
subspaces admitting orthogonal projections. -/
theorem setComp_metricProjSet_cyclicRelaxedDROp_zero_affineSubspace {m : ℕ} (hm : 0 < m)
    (S : Fin m → AffineSubspace ℝ E) [∀ j, Nonempty (S j)]
    [∀ j, (S j).direction.HasOrthogonalProjection] :
    setComp (NormedSpace.metricProjSet (S ⟨0, hm⟩ : Set E))
      (cyclicRelaxedDROp hm (fun j ↦ (S j : Set E)) 0) =
        extCyclicProjOp hm (fun j ↦ (S j : Set E)) := by
  have h0 : cyclicRelaxedDROp hm (fun j ↦ (S j : Set E)) 0 =
      chainComp m (fun j ↦ NormedSpace.metricProjSet (S (cyclicNext hm j) : Set E)) := by
    rw [cyclicRelaxedDROp_def]
    congr 1
    ext j x w
    rw [relaxedDROp_affineSubspace_zero]
  rw [h0, extCyclicProjOp_def, cyclicProjOp_def]
  exact setComp_first_chainComp_cyclicNext hm (fun j ↦ NormedSpace.metricProjSet (S j : Set E))

private lemma sub_affine_comb_eq (lam : ℝ) (p q r : E) :
    (lam • q - lam • r + p) - q = (p - q) - lam • (r - q) := by
  rw [smul_sub]
  abel

private lemma affineStarProjection_relaxedDR_step (s₁ s₂ : AffineSubspace ℝ E) [Nonempty s₁]
    [Nonempty s₂] [s₁.direction.HasOrthogonalProjection] [s₂.direction.HasOrthogonalProjection]
    (lam : ℝ) {z w : E} (hw : w ∈ relaxedDROp (s₁ : Set E) (s₂ : Set E) lam z) :
    affineStarProjection s₁ w = affineStarProjection s₁ (affineStarProjection s₂ z) := by
  let p : E := affineStarProjection s₂ z
  let r : E := (2 : ℝ) • p - z
  let q : E := affineStarProjection s₁ r
  have hq_mem : q ∈ s₁ := affineStarProjection_mem s₁ r
  rw [relaxedDROp_affineSubspace_eq_singleton, mem_singleton_iff,
    relaxedDR_linear_comb_eq_sub_refl] at hw
  have hw' : w = lam • q - lam • r + p := hw
  have hsr : (s₁.direction.starProjection (r - q) : E) = 0 := by
    have hq_def : affineStarProjection s₁ r = q := rfl
    have hsub := congrArg (· - q) (affineStarProjection_apply_of_mem hq_mem r).symm
    rwa [add_sub_cancel_right, hq_def, sub_self] at hsub
  have hwq : w - q = (p - q) - lam • (r - q) := by
    rw [hw', sub_affine_comb_eq]
  rw [affineStarProjection_apply_of_mem hq_mem w, affineStarProjection_apply_of_mem hq_mem p,
    hwq, map_sub, map_smul, hsr, smul_zero, sub_zero]

/-- At any fixed point `x` of `cyclicRelaxedDROp hm (fun j ↦ (S j : Set E)) lam` for nonempty
affine subspaces admitting orthogonal projections, the extended cyclic projection fiber
`extCyclicProjOp hm (fun j ↦ (S j : Set E)) x` coincides with
`NormedSpace.metricProjSet (S ⟨0, hm⟩ : Set E) x`. -/
theorem extCyclicProjOp_eq_metricProjSet_of_mem_fixSet {m : ℕ} (hm : 0 < m)
    (S : Fin m → AffineSubspace ℝ E) [∀ j, Nonempty (S j)]
    [∀ j, (S j).direction.HasOrthogonalProjection] {lam : ℝ} {x : E}
    (hx : x ∈ fixSet (cyclicRelaxedDROp hm (fun j ↦ (S j : Set E)) lam)) :
    extCyclicProjOp hm (fun j ↦ (S j : Set E)) x =
      NormedSpace.metricProjSet (S ⟨0, hm⟩ : Set E) x := by
  let P : Fin m → E → Set E := fun j ↦ NormedSpace.metricProjSet (S j : Set E)
  obtain ⟨xSeq, hlast, hx0, hstep⟩ := mem_cyclicRelaxedDROp_iff.mp (mem_fixSet_iff.mp hx)
  have hPstep : ∀ j : Fin m,
      P j (xSeq j.castSucc) = setComp (P j) (P (cyclicNext hm j)) (xSeq j.succ) := fun j ↦ by
    have haff := affineStarProjection_relaxedDR_step (S j) (S (cyclicNext hm j)) lam (hstep j)
    ext u
    simp only [P, mem_setComp_iff, metricProjSet_affineSubspace_eq_singleton, mem_singleton_iff,
      exists_eq_left, haff]
  have hind : ∀ (k : ℕ) (hk : k ≤ m),
      P ⟨0, hm⟩ (xSeq 0) =
        setComp (chainComp k (fun r : Fin k ↦ P ⟨r.val, r.isLt.trans_le hk⟩))
          (P ⟨k % m, Nat.mod_lt k hm⟩) (xSeq ⟨k, Nat.lt_succ_of_le hk⟩) := by
    intro k
    induction k with
    | zero =>
      intro hk
      have hmod : (⟨0 % m, Nat.mod_lt 0 hm⟩ : Fin m) = ⟨0, hm⟩ := Fin.ext (Nat.zero_mod m)
      have hzero : (⟨0, Nat.lt_succ_of_le hk⟩ : Fin (m + 1)) = 0 := rfl
      have hc0 : chainComp 0 (fun r : Fin 0 ↦ P ⟨r.val, r.isLt.trans_le hk⟩) = fun z ↦ {z} :=
        funext (chainComp_zero _)
      rw [hc0, setComp_singleton_left, hmod, hzero]
    | succ k ih =>
      intro hk1
      have hk : k ≤ m := Nat.le_of_succ_le hk1
      let j : Fin m := ⟨k, hk1⟩
      have hmod : (⟨k % m, Nat.mod_lt k hm⟩ : Fin m) = j := Fin.ext (Nat.mod_eq_of_lt hk1)
      have hidx : (⟨k, Nat.lt_succ_of_le hk⟩ : Fin (m + 1)) = j.castSucc := rfl
      rw [ih hk, hmod, hidx, setComp_eq_image, hPstep j, ← setComp_eq_image, ← setComp_assoc]
      exact (congrFun
        (congrArg (fun Q ↦ setComp Q (P (cyclicNext hm j)))
          (chainComp_snoc_eq k (fun r : Fin (k + 1) ↦ P ⟨r.val, r.isLt.trans_le hk1⟩)))
        (xSeq j.succ)).symm
  have hm_eq := hind m le_rfl
  have hmod_m : (⟨m % m, Nat.mod_lt m hm⟩ : Fin m) = ⟨0, hm⟩ := Fin.ext (Nat.mod_self m)
  have hlast_m : (⟨m, Nat.lt_succ_of_le le_rfl⟩ : Fin (m + 1)) = Fin.last m := rfl
  have hP_id : (fun r : Fin m ↦ P ⟨r.val, r.isLt.trans_le le_rfl⟩) = P := rfl
  rw [hx0, hmod_m, hlast_m, hlast, hP_id] at hm_eq
  simpa only [extCyclicProjOp_apply, cyclicProjOp_def, P] using hm_eq.symm

/-- For nonempty affine subspaces admitting orthogonal projections, projecting any fixed point of
`cyclicRelaxedDROp hm (fun j ↦ (S j : Set E)) lam` onto the first subspace `S ⟨0, hm⟩` produces a
fixed point of the extended cyclic projection operator `extCyclicProjOp`. -/
theorem shadow_fixSet_cyclicRelaxedDROp_subset_fixSet_extCyclicProjOp {m : ℕ} (hm : 0 < m)
    (S : Fin m → AffineSubspace ℝ E) [∀ j, Nonempty (S j)]
    [∀ j, (S j).direction.HasOrthogonalProjection] (lam : ℝ) :
    SetValuedMap.image (NormedSpace.metricProjSet (S ⟨0, hm⟩ : Set E))
      (fixSet (cyclicRelaxedDROp hm (fun j ↦ (S j : Set E)) lam)) ⊆
        fixSet (extCyclicProjOp hm (fun j ↦ (S j : Set E))) := by
  intro y hy
  obtain ⟨x, hx, hyx⟩ := SetValuedMap.mem_image_iff.mp hy
  have hyS : y ∈ (S ⟨0, hm⟩ : Set E) := NormedSpace.metricProjSet_subset _ _ hyx
  have hPx : NormedSpace.metricProjSet (S ⟨0, hm⟩ : Set E) x = {y} := by
    rw [metricProjSet_affineSubspace_eq_singleton] at hyx ⊢
    rw [mem_singleton_iff.mp hyx]
  have hPy : NormedSpace.metricProjSet (S ⟨0, hm⟩ : Set E) y = {y} :=
    metricProjSet_eq_singleton_of_mem hyS
  rw [mem_fixSet_iff, extCyclicProjOp_apply, setComp_eq_image, hPy, ← hPx, ← setComp_eq_image,
    ← extCyclicProjOp_apply, extCyclicProjOp_eq_metricProjSet_of_mem_fixSet hm S hx, hPx]
  exact mem_singleton y

/-- Nonemptiness transfer: if `cyclicRelaxedDROp hm (fun j ↦ (S j : Set E)) lam` has a fixed point
for nonempty affine subspaces admitting orthogonal projections, then `extCyclicProjOp` also has a
fixed point. -/
theorem fixSet_extCyclicProjOp_nonempty_of_fixSet_cyclicRelaxedDROp_nonempty {m : ℕ} (hm : 0 < m)
    (S : Fin m → AffineSubspace ℝ E) [∀ j, Nonempty (S j)]
    [∀ j, (S j).direction.HasOrthogonalProjection] {lam : ℝ}
    (hFix : (fixSet (cyclicRelaxedDROp hm (fun j ↦ (S j : Set E)) lam)).Nonempty) :
    (fixSet (extCyclicProjOp hm (fun j ↦ (S j : Set E)))).Nonempty := by
  obtain ⟨x, hx⟩ := hFix
  refine ⟨affineStarProjection (S ⟨0, hm⟩) x,
    shadow_fixSet_cyclicRelaxedDROp_subset_fixSet_extCyclicProjOp hm S lam ?_⟩
  refine SetValuedMap.mem_image_iff.mpr ⟨x, hx, ?_⟩
  rw [metricProjSet_affineSubspace_eq_singleton]
  exact mem_singleton _

/-- For nonempty affine subspaces admitting orthogonal projections, the image under
`extCyclicProjOp` of `fixSet (cyclicRelaxedDROp hm (fun j ↦ (S j : Set E)) lam)` is contained in
`fixSet (extCyclicProjOp hm (fun j ↦ (S j : Set E)))`. -/
theorem image_extCyclicProjOp_fixSet_cyclicRelaxedDROp_subset {m : ℕ} (hm : 0 < m)
    (S : Fin m → AffineSubspace ℝ E) [∀ j, Nonempty (S j)]
    [∀ j, (S j).direction.HasOrthogonalProjection] (lam : ℝ) :
    SetValuedMap.image (extCyclicProjOp hm (fun j ↦ (S j : Set E)))
      (fixSet (cyclicRelaxedDROp hm (fun j ↦ (S j : Set E)) lam)) ⊆
        fixSet (extCyclicProjOp hm (fun j ↦ (S j : Set E))) := by
  intro y hy
  obtain ⟨x, hx, hyx⟩ := SetValuedMap.mem_image_iff.mp hy
  rw [extCyclicProjOp_eq_metricProjSet_of_mem_fixSet hm S hx] at hyx
  exact shadow_fixSet_cyclicRelaxedDROp_subset_fixSet_extCyclicProjOp hm S lam
    (SetValuedMap.mem_image_iff.mpr ⟨x, hx, hyx⟩)

/-- For nonempty affine subspaces admitting orthogonal projections, applying
$P_{A_1} \circ T_{CDR0}$ to `fixSet (cyclicRelaxedDROp hm (fun j ↦ (S j : Set E)) lam)` lands in
`fixSet (setComp (NormedSpace.metricProjSet (S ⟨0, hm⟩ : Set E)) (cyclicRelaxedDROp hm ... 0))`. -/
theorem image_setComp_metricProjSet_cyclicRelaxedDROp_zero_fixSet_subset {m : ℕ} (hm : 0 < m)
    (S : Fin m → AffineSubspace ℝ E) [∀ j, Nonempty (S j)]
    [∀ j, (S j).direction.HasOrthogonalProjection] (lam : ℝ) :
    SetValuedMap.image
      (setComp (NormedSpace.metricProjSet (S ⟨0, hm⟩ : Set E))
        (cyclicRelaxedDROp hm (fun j ↦ (S j : Set E)) 0))
      (fixSet (cyclicRelaxedDROp hm (fun j ↦ (S j : Set E)) lam)) ⊆
        fixSet (setComp (NormedSpace.metricProjSet (S ⟨0, hm⟩ : Set E))
          (cyclicRelaxedDROp hm (fun j ↦ (S j : Set E)) 0)) := by
  rw [setComp_metricProjSet_cyclicRelaxedDROp_zero_affineSubspace hm S]
  exact image_extCyclicProjOp_fixSet_cyclicRelaxedDROp_subset hm S lam

end OrthogonalProjection

section FiniteDimensional

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Finite-dimensional Euclidean specialization of
`shadow_fixSet_cyclicRelaxedDROp_subset_fixSet_extCyclicProjOp` requiring no explicit orthogonal
projection instances. -/
theorem shadow_fixSet_cyclicRelaxedDROp_subset_of_finiteDimensional {m : ℕ} (hm : 0 < m)
    (S : Fin m → AffineSubspace ℝ E) [∀ j, Nonempty (S j)] (lam : ℝ) :
    SetValuedMap.image (NormedSpace.metricProjSet (S ⟨0, hm⟩ : Set E))
      (fixSet (cyclicRelaxedDROp hm (fun j ↦ (S j : Set E)) lam)) ⊆
        fixSet (extCyclicProjOp hm (fun j ↦ (S j : Set E))) :=
  shadow_fixSet_cyclicRelaxedDROp_subset_fixSet_extCyclicProjOp hm S lam

/-- Finite-dimensional Euclidean specialization of
`fixSet_extCyclicProjOp_nonempty_of_fixSet_cyclicRelaxedDROp_nonempty` requiring no explicit
orthogonal projection instances. -/
theorem fixSet_extCyclicProjOp_nonempty_of_finiteDimensional {m : ℕ} (hm : 0 < m)
    (S : Fin m → AffineSubspace ℝ E) [∀ j, Nonempty (S j)] {lam : ℝ}
    (hFix : (fixSet (cyclicRelaxedDROp hm (fun j ↦ (S j : Set E)) lam)).Nonempty) :
    (fixSet (extCyclicProjOp hm (fun j ↦ (S j : Set E)))).Nonempty :=
  fixSet_extCyclicProjOp_nonempty_of_fixSet_cyclicRelaxedDROp_nonempty hm S hFix

/-- Finite-dimensional Euclidean specialization of
`image_extCyclicProjOp_fixSet_cyclicRelaxedDROp_subset` requiring no explicit orthogonal projection
instances. -/
theorem image_extCyclicProjOp_fixSet_subset_of_finiteDimensional {m : ℕ} (hm : 0 < m)
    (S : Fin m → AffineSubspace ℝ E) [∀ j, Nonempty (S j)] (lam : ℝ) :
    SetValuedMap.image (extCyclicProjOp hm (fun j ↦ (S j : Set E)))
      (fixSet (cyclicRelaxedDROp hm (fun j ↦ (S j : Set E)) lam)) ⊆
        fixSet (extCyclicProjOp hm (fun j ↦ (S j : Set E))) :=
  image_extCyclicProjOp_fixSet_cyclicRelaxedDROp_subset hm S lam

/-- Finite-dimensional Euclidean specialization of
`image_setComp_metricProjSet_cyclicRelaxedDROp_zero_fixSet_subset` requiring no explicit orthogonal
projection instances. -/
theorem shadow_cyclicRelaxedDROp_zero_fixSet_subset_of_finiteDimensional {m : ℕ} (hm : 0 < m)
    (S : Fin m → AffineSubspace ℝ E) [∀ j, Nonempty (S j)] (lam : ℝ) :
    SetValuedMap.image
      (setComp (NormedSpace.metricProjSet (S ⟨0, hm⟩ : Set E))
        (cyclicRelaxedDROp hm (fun j ↦ (S j : Set E)) 0))
      (fixSet (cyclicRelaxedDROp hm (fun j ↦ (S j : Set E)) lam)) ⊆
        fixSet (setComp (NormedSpace.metricProjSet (S ⟨0, hm⟩ : Set E))
          (cyclicRelaxedDROp hm (fun j ↦ (S j : Set E)) 0)) :=
  image_setComp_metricProjSet_cyclicRelaxedDROp_zero_fixSet_subset hm S lam

end FiniteDimensional

end AffineShadows

end Papers.arxiv_2502_12285
