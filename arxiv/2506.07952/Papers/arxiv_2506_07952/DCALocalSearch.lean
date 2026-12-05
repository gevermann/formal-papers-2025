module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: George Orfanides, Tim Hoheisel, Marwa El
   Halabi, "Discrete and Continuous Difference of Submodular Minimization", arXiv:2506.07952
   (arXiv:2506.07952v1), https://arxiv.org/abs/2506.07952. Original paper copyright (c) 2025
   George Orfanides, Tim Hoheisel, Marwa El Halabi, licensed under Creative Commons Attribution
   4.0 International (CC BY 4.0, https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2506_07952.ModularExtension
public import Papers.arxiv_2506_07952.Reductions

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Convex.EffectiveDomain

/-!
# DCA with Local Search on Integer Lattices (`arXiv:2506.07952v1`)

Formalization of integer-lattice neighborhoods `N_X(x)`, `ε`-local minima (`def:localmin`), DCA
with local search (`alg:DCALocalSearch`), the continuous-discrete relation
(`eq:ContDiscreteRelation`) and single-step properties (`prop:DCALocalSeachProperties`), main
convergence (`theorem:DCALocalSearch` items a–c), set-function and `‖x - x^T‖₁ ≤ c` repairs,
discrete and continuous reparametrization local-min implications, sequence existence, and an
`n = 2, m = 1` nontrivial DS witness (`DSMinIntegerLattice.tex:112-309`,
`appendix-proofs.tex:328-397`).

## Main declarations

- `Papers.arxiv_2506_07952.latticeNeighbors`
- `Papers.arxiv_2506_07952.IsEpsLocalMin`
- `Papers.arxiv_2506_07952.IsDCALocalSearchSeq`
- `Papers.arxiv_2506_07952.contDiscreteRelation`
- `Papers.arxiv_2506_07952.prop_DCALocalSearchProperties`
- `Papers.arxiv_2506_07952.theorem_DCALocalSearch`
- `Papers.arxiv_2506_07952.theorem_DCALocalSearch_chain_min_setFun`
- `Papers.arxiv_2506_07952.IsDCALocalSearchComparableSeq`
- `Papers.arxiv_2506_07952.comparableL1Neighborhood`
- `Papers.arxiv_2506_07952.theorem_DCALocalSearch_comparable_convergence`
- `Papers.arxiv_2506_07952.exists_isDCALocalSearchComparableSeq`
- `Papers.arxiv_2506_07952.not_exists_common_perm_of_incomparable`
- `Papers.arxiv_2506_07952.erratum_dcaLS_l1_ball_stagnation`
- `Papers.arxiv_2506_07952.discrete_reparam_localMin`
- `Papers.arxiv_2506_07952.continuous_reparam_localMin`
- `Papers.arxiv_2506_07952.exists_isDCALocalSearchSeq`
- `Papers.arxiv_2506_07952.nontrivial_dcaLocalSearch_witness`

## Formalization Notes

- `DSMinIntegerLattice.tex:282-286` (`Section 4.2`): claims setting
  `xbar^t ∈ argmin_{‖x - x^t‖₁ ≤ c} F(x)` in `alg:DCALocalSearch` guarantees
  `F(x^T) ≤ F(x) + ε + ε_x` for all `‖x - x^T‖₁ ≤ c`. For `c ≥ 2`, incomparable neighbors fail
  Line 4 (`not_exists_common_perm_of_incomparable`) and DCA-LS can stagnate at a non-local-minimum
  even for arbitrary `Y^t ∈ ∂h_↓(X^t)` (`erratum_dcaLS_l1_ball_stagnation`). Repaired for
  comparable neighborhoods `N'(x) ⊆ {x' | x ≤ x' ∨ x' ≤ x}`
  (`theorem_DCALocalSearch_comparable_convergence`).
-/

@[expose] public section

namespace Papers.arxiv_2506_07952

section LatticeNeighborhoodAndLocalMin

/-- Integer-lattice neighborhood `N_X(x)` of points differing from `x` in one coordinate by `±1`.
-/
def latticeNeighbors {n m : ℕ} (x : Fin n → Fin (m + 1)) : Finset (Fin n → Fin (m + 1)) :=
  Finset.univ.filter fun x' ↦ ∃ i : Fin n, (∀ k : Fin n, k ≠ i → x' k = x k) ∧
    ((x' i : ℕ) = (x i : ℕ) + 1 ∨ (x i : ℕ) = (x' i : ℕ) + 1)

theorem latticeNeighbors_def {n m : ℕ} (x : Fin n → Fin (m + 1)) :
    latticeNeighbors x = Finset.univ.filter (fun x' ↦ ∃ i : Fin n,
      (∀ k : Fin n, k ≠ i → x' k = x k) ∧
        ((x' i : ℕ) = (x i : ℕ) + 1 ∨ (x i : ℕ) = (x' i : ℕ) + 1)) := rfl

@[simp, grind =]
theorem mem_latticeNeighbors_iff {n m : ℕ} (x x' : Fin n → Fin (m + 1)) :
    x' ∈ latticeNeighbors x ↔ ∃ i : Fin n, (∀ k : Fin n, k ≠ i → x' k = x k) ∧
      ((x' i : ℕ) = (x i : ℕ) + 1 ∨ (x i : ℕ) = (x' i : ℕ) + 1) := by
  simp [latticeNeighbors_def]

/-- `ℓ₁`-distance characterization of `latticeNeighbors`: `x' ∈ N_X(x) ↔ ‖x' - x‖₁ = 1`. -/
theorem mem_latticeNeighbors_iff_l1_eq_one {n m : ℕ} (x x' : Fin n → Fin (m + 1)) :
    x' ∈ latticeNeighbors x ↔ ∑ i : Fin n, |(x' i : ℝ) - (x i : ℝ)| = 1 := by
  rw [mem_latticeNeighbors_iff]; constructor
  · rintro ⟨i, ho, hstep⟩; rw [Finset.sum_eq_single i]
    · rcases hstep with h1 | h1
      · have : ((x' i : ℕ) : ℝ) = ((x i : ℕ) : ℝ) + 1 := by exact_mod_cast h1
        simp [this]
      · have : ((x i : ℕ) : ℝ) = ((x' i : ℕ) : ℝ) + 1 := by exact_mod_cast h1
        simp [this]
    · intro k _ hki; simp [ho k hki]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  · intro hsum
    have hne : ∃ i : Fin n, x' i ≠ x i := by
      by_contra hall; push Not at hall
      have h0 : ∑ i : Fin n, |(x' i : ℝ) - (x i : ℝ)| = 0 :=
        Finset.sum_eq_zero fun i _ ↦ by simp [hall i]
      linarith
    obtain ⟨i, hi⟩ := hne
    have hsplit := Finset.add_sum_erase Finset.univ
      (fun k : Fin n ↦ |(x' k : ℝ) - (x k : ℝ)|) (Finset.mem_univ i)
    have hge1 : 1 ≤ |(x' i : ℝ) - (x i : ℝ)| := by
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hi) with hlt | hgt
      · have : ((x' i : ℕ) : ℝ) + 1 ≤ ((x i : ℕ) : ℝ) := by exact_mod_cast hlt
        rw [abs_of_neg (by linarith)]; linarith
      · have : ((x i : ℕ) : ℝ) + 1 ≤ ((x' i : ℕ) : ℝ) := by exact_mod_cast hgt
        rw [abs_of_pos (by linarith)]; linarith
    have hrest_nn : 0 ≤ ∑ k ∈ Finset.univ.erase i, |(x' k : ℝ) - (x k : ℝ)| :=
      Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    have hi_eq : |(x' i : ℝ) - (x i : ℝ)| = 1 := le_antisymm (by linarith) hge1
    have hrest0 : ∑ k ∈ Finset.univ.erase i, |(x' k : ℝ) - (x k : ℝ)| = 0 := by linarith
    refine ⟨i, fun k hki ↦ ?_, ?_⟩
    · have hk0 : |(x' k : ℝ) - (x k : ℝ)| = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ abs_nonneg _).1
          hrest0 k (Finset.mem_erase.2 ⟨hki, Finset.mem_univ k⟩)
      exact Fin.ext (by exact_mod_cast (by linarith [abs_eq_zero.1 hk0] :
        ((x' k : ℕ) : ℝ) = ((x k : ℕ) : ℝ)))
    · rcases (abs_eq zero_le_one).1 hi_eq with hp | hm
      · exact Or.inl (by exact_mod_cast (by linarith : ((x' i : ℕ) : ℝ) = ((x i : ℕ) : ℝ) + 1))
      · exact Or.inr (by exact_mod_cast (by linarith : ((x i : ℕ) : ℝ) = ((x' i : ℕ) : ℝ) + 1))

theorem update_add_one_mem_latticeNeighbors {n m : ℕ} (x : Fin n → Fin (m + 1)) (i : Fin n)
    (hlt : (x i : ℕ) + 1 < m + 1) :
    Function.update x i ⟨(x i : ℕ) + 1, hlt⟩ ∈ latticeNeighbors x :=
  (mem_latticeNeighbors_iff _ _).2 ⟨i, fun k hk ↦ Function.update_of_ne hk _ _,
    Or.inl (by simp [Function.update_self])⟩

theorem update_sub_one_mem_latticeNeighbors {n m : ℕ} (x : Fin n → Fin (m + 1)) (i : Fin n)
    (hpos : 0 < (x i : ℕ)) :
    Function.update x i ⟨(x i : ℕ) - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) (x i).isLt⟩ ∈
      latticeNeighbors x :=
  (mem_latticeNeighbors_iff _ _).2 ⟨i, fun k hk ↦ Function.update_of_ne hk _ _,
    Or.inr (by simp only [Function.update_self]; omega)⟩

/-- Whenever `0 < n` and `0 < m`, every lattice point has at least one neighbor. -/
theorem latticeNeighbors_nonempty {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (x : Fin n → Fin (m + 1)) : (latticeNeighbors x).Nonempty := by
  let i : Fin n := ⟨0, hn⟩
  by_cases h0 : (x i : ℕ) = 0
  · exact ⟨_, update_add_one_mem_latticeNeighbors x i (by omega)⟩
  · exact ⟨_, update_sub_one_mem_latticeNeighbors x i (Nat.pos_of_ne_zero h0)⟩

/-- Every lattice neighbor of `x` is comparable to `x` in the product order. -/
theorem latticeNeighbors_comparable {n m : ℕ} {x x' : Fin n → Fin (m + 1)}
    (hx' : x' ∈ latticeNeighbors x) : x ≤ x' ∨ x' ≤ x := by
  obtain ⟨i, hother, hstep⟩ := (mem_latticeNeighbors_iff x x').1 hx'
  rcases hstep with hinc | hdec
  · exact Or.inl fun k ↦ if hki : k = i then hki ▸ Fin.le_def.2 (by omega)
      else (hother k hki).symm.le
  · exact Or.inr fun k ↦ if hki : k = i then hki ▸ Fin.le_def.2 (by omega)
      else (hother k hki).le

theorem sum_val_le_mul {n m : ℕ} (y : Fin n → Fin (m + 1)) :
    ∑ i : Fin n, (y i : ℕ) ≤ n * m :=
  (Finset.sum_le_sum fun i _ ↦ Nat.le_of_lt_succ (y i).isLt).trans_eq (by simp)

private lemma sum_thetaInv_row {n m : ℕ} (y : Fin n → Fin (m + 1)) (i : Fin n) :
    (∑ j : Fin m, thetaInv y i j) = (y i : ℝ) := by
  have h1 := thetaMap_coe_eq_mulVec_one (thetaInv_mem_rowAntitoneBinMat y) i
  rw [thetaMap_thetaInv] at h1; simpa [Matrix.mulVec, dotProduct] using h1.symm

/-- For any lattice point `y` and any non-increasing permutation `σ` of `Θ⁻¹(y)` (not necessarily
row-stable), the chain vector at index `d = ∑ i, y_i` recovers `y`. -/
theorem chainVec_sum_eq_of_isNonIncreasingPerm {n m : ℕ} (y : Fin n → Fin (m + 1))
    {σ : Equiv.Perm (Fin (n * m))} (hσ : IsNonIncreasingPerm (thetaInv y) σ) :
    chainVec σ ⟨∑ i : Fin n, (y i : ℕ), Nat.lt_succ_of_le (sum_val_le_mul y)⟩ = y := by
  let X := thetaInv y
  have hX : X ∈ rowAntitoneBinMat n m := thetaInv_mem_rowAntitoneBinMat y
  let d : ℕ := ∑ i : Fin n, (y i : ℕ)
  let dFin : Fin (n * m + 1) := ⟨d, Nat.lt_succ_of_le (sum_val_le_mul y)⟩
  have hsum_X : ∑ r : Fin (n * m), matFlat X (σ r) = (d : ℝ) := by
    rw [Equiv.sum_comp σ (matFlat X), ← Equiv.sum_comp finProdFinEquiv (matFlat X),
      Fintype.sum_prod_type]
    simp only [matFlat_finProdFinEquiv]
    rw [Finset.sum_congr rfl fun i _ ↦ sum_thetaInv_row y i]; simp [d]
  have hbin : ∀ r : Fin (n * m), matFlat X (σ r) = 0 ∨ matFlat X (σ r) = 1 := fun r ↦ by
    simpa [matFlat_def] using hX.2 (matIdx (σ r)).1 (matIdx (σ r)).2
  have hval : ∀ r : Fin (n * m), matFlat X (σ r) = if (r : ℕ) < d then 1 else 0 := fun r ↦ by
    by_cases hr : (r : ℕ) < d
    · simp only [hr, ↓reduceIte]; by_contra hne
      have h0 : matFlat X (σ r) = 0 := (hbin r).resolve_right hne
      have hle_sum : ∑ s : Fin (n * m), matFlat X (σ s) ≤ (r : ℝ) := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· < r) (fun s ↦ matFlat X (σ s))]
        have hzero : ∑ s ∈ Finset.univ.filter (fun s : Fin (n * m) ↦ ¬ s < r),
            matFlat X (σ s) = 0 := Finset.sum_eq_zero fun s hs ↦ by
          have hle : matFlat X (σ s) ≤ 0 := h0 ▸ hσ (not_lt.1 (Finset.mem_filter.1 hs).2)
          rcases hbin s with h | h <;> [exact h; linarith]
        have hfilt : Finset.univ.filter (fun s : Fin (n * m) ↦ s < r) = Finset.Iio r := by
          ext s; simp
        rw [hzero, add_zero, hfilt]
        have hle1 : ∑ s ∈ Finset.Iio r, matFlat X (σ s) ≤ ∑ _s ∈ Finset.Iio r, (1 : ℝ) :=
          Finset.sum_le_sum fun s _ ↦ by rcases hbin s with h | h <;> [simp [h]; simp [h]]
        exact hle1.trans (by simp [Fin.card_Iio])
      rw [hsum_X] at hle_sum
      exact lt_irrefl (d : ℝ) (lt_of_le_of_lt hle_sum (by exact_mod_cast hr))
    · simp only [hr, ↓reduceIte]; by_contra hne
      have h1 : matFlat X (σ r) = 1 := (hbin r).resolve_left hne
      have hpart : ∑ s ∈ Finset.Iic r, matFlat X (σ s) = ((r : ℕ) + 1 : ℝ) := by
        have heq1 : ∑ s ∈ Finset.Iic r, matFlat X (σ s) = ∑ _s ∈ Finset.Iic r, (1 : ℝ) :=
          Finset.sum_congr rfl fun s hs ↦ by
            have hge : 1 ≤ matFlat X (σ s) := h1 ▸ hσ (Finset.mem_Iic.1 hs)
            rcases hbin s with h | h <;> [linarith; exact h]
        rw [heq1]; simp [Fin.card_Iic]
      have hge_sum : ((r : ℕ) + 1 : ℝ) ≤ ∑ s : Fin (n * m), matFlat X (σ s) :=
        hpart ▸ Finset.sum_le_univ_sum_of_nonneg fun s ↦ by
          rcases hbin s with h | h <;> [simp [h]; simp [h]]
      rw [hsum_X] at hge_sum
      have hlt : d ≤ (r : ℕ) := not_lt.1 hr
      have : (d : ℝ) + 1 ≤ (d : ℝ) := le_trans (by exact_mod_cast Nat.succ_le_succ hlt) hge_sum
      linarith
  ext i; rw [chainVec_val_eq_sum_lt]
  have h1 : (∑ s : Fin (n * m), if (s : ℕ) < (dFin : ℕ) ∧ (matIdx (σ s)).1 = i then 1 else 0) =
      ∑ s : Fin (n * m), if matFlat X (σ s) = 1 ∧ (matIdx (σ s)).1 = i then 1 else 0 :=
    Finset.sum_congr rfl fun s _ ↦ by rw [hval s]; by_cases hs : (s : ℕ) < d <;> simp [dFin, hs]
  rw [h1, Equiv.sum_comp σ (fun u ↦ if matFlat X u = 1 ∧ (matIdx u).1 = i then 1 else 0)]
  have h2 : (∑ u : Fin (n * m), if matFlat X u = 1 ∧ (matIdx u).1 = i then 1 else 0) =
      ∑ j : Fin m, if X i j = 1 then 1 else 0 := by
    rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type, Finset.sum_eq_single i]
    · exact Finset.sum_congr rfl fun j _ ↦ by simp [matFlat_finProdFinEquiv]
    · intro i' _ hi'; exact Finset.sum_eq_zero fun j _ ↦ by simp [matIdx_finProdFinEquiv, hi']
    · intro hi; exact absurd (Finset.mem_univ i) hi
  rw [h2]; refine Nat.cast_injective (R := ℝ) ?_; push_cast
  have hx_eq : ∑ j : Fin m, (if X i j = 1 then (1 : ℝ) else 0) = ∑ j : Fin m, X i j :=
    Finset.sum_congr rfl fun j _ ↦ by
      have hb : X i j = 0 ∨ X i j = 1 := by simpa using hX.2 i j
      rcases hb with h0 | h1' <;> [simp [h0]; simp [h1']]
  rw [hx_eq, sum_thetaInv_row y i]

/-- For any lattice neighbor `x'` of `x`, there exists a common row-stable non-increasing
permutation `σ` of `Θ⁻¹(x)` and `Θ⁻¹(x')` such that `x'` appears in the chain of `σ`. -/
theorem exists_common_rowStable_perm_of_neighbor {n m : ℕ} {x x' : Fin n → Fin (m + 1)}
    (hx' : x' ∈ latticeNeighbors x) :
    ∃ σ : Equiv.Perm (Fin (n * m)),
      IsNonIncreasingPerm (thetaInv x) σ ∧ IsNonIncreasingPerm (thetaInv x') σ ∧
        IsRowStablePerm σ ∧ ∃ r : Fin (n * m + 1), x' = chainVec σ r := by
  rcases latticeNeighbors_comparable hx' with hle | hge
  · obtain ⟨σ, hσx, hσx', hstab⟩ := exists_common_rowStable_perm_of_le
      (thetaInv_mem_rowAntitoneBinMat x) (thetaInv_mem_rowAntitoneBinMat x')
      (thetaInv_le_iff.2 hle)
    exact ⟨σ, hσx, hσx', hstab, ⟨_, (chainVec_sum_eq_of_isNonIncreasingPerm x' hσx').symm⟩⟩
  · obtain ⟨σ, hσx', hσx, hstab⟩ := exists_common_rowStable_perm_of_le
      (thetaInv_mem_rowAntitoneBinMat x') (thetaInv_mem_rowAntitoneBinMat x)
      (thetaInv_le_iff.2 hge)
    exact ⟨σ, hσx, hσx', hstab, ⟨_, (chainVec_sum_eq_of_isNonIncreasingPerm x' hσx').symm⟩⟩

/-- Approximate `ε`-local minimum on `[0 : m]^n` (`def:localmin`): `F(x) ≤ F(x') + ε` for every
lattice neighbor `x' ∈ N_X(x)`. -/
def IsEpsLocalMin {n m : ℕ} (F : (Fin n → Fin (m + 1)) → ℝ) (ε : ℝ)
    (x : Fin n → Fin (m + 1)) : Prop := ∀ x' ∈ latticeNeighbors x, F x ≤ F x' + ε

theorem isEpsLocalMin_def {n m : ℕ} (F : (Fin n → Fin (m + 1)) → ℝ) (ε : ℝ)
    (x : Fin n → Fin (m + 1)) :
    IsEpsLocalMin F ε x = ∀ x' ∈ latticeNeighbors x, F x ≤ F x' + ε := rfl

@[simp, grind =]
theorem isEpsLocalMin_iff {n m : ℕ} (F : (Fin n → Fin (m + 1)) → ℝ) (ε : ℝ)
    (x : Fin n → Fin (m + 1)) :
    IsEpsLocalMin F ε x ↔ ∀ x' ∈ latticeNeighbors x, F x ≤ F x' + ε := Iff.rfl

end LatticeNeighborhoodAndLocalMin

section DCALocalSearchAlgAndProps

/-- Predicate encoding an execution sequence of DCA with local search (`alg:DCALocalSearch`) with
subproblem primal tolerance `ε_x` for `F = G - H`. -/
def IsDCALocalSearchSeq {n m : ℕ} (F G H : (Fin n → Fin (m + 1)) → ℝ) (ε_x : ℝ)
    (x xbar : ℕ → Fin n → Fin (m + 1)) (σ : ℕ → Equiv.Perm (Fin (n * m)))
    (Xtilde Y : ℕ → Matrix (Fin n) (Fin m) ℝ) : Prop :=
  let g : Matrix (Fin n) (Fin m) ℝ → EReal :=
    fun Z ↦ bachExt G Z + VariationalAnalysis.charIndicator (rowAntitoneUnitMat n m) Z
  ∀ t : ℕ,
    (xbar t ∈ latticeNeighbors (x t) ∧ ∀ z ∈ latticeNeighbors (x t), F (xbar t) ≤ F z) ∧
    (IsNonIncreasingPerm (thetaInv (x t)) (σ t) ∧
      IsNonIncreasingPerm (thetaInv (xbar t)) (σ t)) ∧
    (Y t = bachSubgrad H (σ t) ∧
      Y t ∈ TauCeti.subdifferential (frobeniusPairing n m) (bachExt H) (thetaInv (x t))) ∧
    (Xtilde (t + 1) ∈ rowAntitoneUnitMat n m ∧
      ∀ X' : Matrix (Fin n) (Fin m) ℝ,
        g (Xtilde (t + 1)) - (frobeniusPairing n m (Xtilde (t + 1)) (Y t) : EReal) ≤
          g X' - (frobeniusPairing n m X' (Y t) : EReal) + (ε_x : EReal)) ∧
    x (t + 1) = (by
      classical
      exact if Xtilde (t + 1) ∈ rowAntitoneBinMat n m then thetaMap (Xtilde (t + 1))
        else roundMatrix F (Xtilde (t + 1)))

theorem isDCALocalSearchSeq_def {n m : ℕ} (F G H : (Fin n → Fin (m + 1)) → ℝ) (ε_x : ℝ)
    (x xbar : ℕ → Fin n → Fin (m + 1)) (σ : ℕ → Equiv.Perm (Fin (n * m)))
    (Xtilde Y : ℕ → Matrix (Fin n) (Fin m) ℝ) :
    IsDCALocalSearchSeq F G H ε_x x xbar σ Xtilde Y =
      (let g : Matrix (Fin n) (Fin m) ℝ → EReal :=
        fun Z ↦ bachExt G Z + VariationalAnalysis.charIndicator (rowAntitoneUnitMat n m) Z
      ∀ t : ℕ,
        (xbar t ∈ latticeNeighbors (x t) ∧ ∀ z ∈ latticeNeighbors (x t), F (xbar t) ≤ F z) ∧
        (IsNonIncreasingPerm (thetaInv (x t)) (σ t) ∧
          IsNonIncreasingPerm (thetaInv (xbar t)) (σ t)) ∧
        (Y t = bachSubgrad H (σ t) ∧
          Y t ∈ TauCeti.subdifferential (frobeniusPairing n m) (bachExt H) (thetaInv (x t))) ∧
        (Xtilde (t + 1) ∈ rowAntitoneUnitMat n m ∧
          ∀ X' : Matrix (Fin n) (Fin m) ℝ,
            g (Xtilde (t + 1)) - (frobeniusPairing n m (Xtilde (t + 1)) (Y t) : EReal) ≤
              g X' - (frobeniusPairing n m X' (Y t) : EReal) + (ε_x : EReal)) ∧
        x (t + 1) = (by
          classical
          exact if Xtilde (t + 1) ∈ rowAntitoneBinMat n m then thetaMap (Xtilde (t + 1))
            else roundMatrix F (Xtilde (t + 1)))) := rfl

private lemma toReal_dcObjective_of_mem_unit {n m : ℕ} {F G H : (Fin n → Fin (m + 1)) → ℝ}
    (hEq : ∀ z, F z = G z - H z) {Z : Matrix (Fin n) (Fin m) ℝ}
    (hZ : Z ∈ rowAntitoneUnitMat n m) :
    let g := fun W ↦ bachExt G W + VariationalAnalysis.charIndicator (rowAntitoneUnitMat n m) W
    dcObjective g (bachExt H) Z = (bachExtReal F Z : EReal) ∧
      (dcObjective g (bachExt H) Z).toReal = bachExtReal F Z := by
  intro g
  have hZ' := rowAntitoneUnitMat_subset_rowAntitoneMat n m hZ
  have hgZ : g Z = (bachExtReal G Z : EReal) := by simp [g, hZ', hZ]
  have hhZ : bachExt H Z = (bachExtReal H Z : EReal) := by simp [hZ']
  have hdc : dcObjective g (bachExt H) Z = (bachExtReal F Z : EReal) := by
    rw [dcObjective_of_ne_top (by rw [hgZ]; exact EReal.coe_ne_top _), hgZ, hhZ,
      ← EReal.coe_sub, prop_LE_sub hEq Z]
  exact ⟨hdc, by rw [hdc, EReal.toReal_coe]⟩

private lemma g_unit_ne_top_iff {n m : ℕ} (G : (Fin n → Fin (m + 1)) → ℝ)
    (Z : Matrix (Fin n) (Fin m) ℝ) :
    (bachExt G Z + VariationalAnalysis.charIndicator (rowAntitoneUnitMat n m) Z) ≠ ⊤ ↔
      Z ∈ rowAntitoneUnitMat n m := by
  by_cases hZ : Z ∈ rowAntitoneUnitMat n m
  · simp [rowAntitoneUnitMat_subset_rowAntitoneMat n m hZ, hZ]
  · simp [hZ, EReal.add_top_of_ne_bot (bachExt_ne_bot G Z)]

/-- **Continuous-discrete objective relation (`eq:ContDiscreteRelation`)**: for every step `t`
of DCA-LS, `F(x^t) - F(x^{t+1}) = f(X^t) - f(X^{t+1}) ≥ f(X^t) - f(\tilde{X}^{t+1})`. -/
theorem contDiscreteRelation {n m : ℕ} {F G H : (Fin n → Fin (m + 1)) → ℝ}
    (hG0 : G 0 = 0) (hH0 : H 0 = 0) (hEq : ∀ z, F z = G z - H z)
    {ε_x : ℝ} {x xbar : ℕ → Fin n → Fin (m + 1)} {σ : ℕ → Equiv.Perm (Fin (n * m))}
    {Xtilde Y : ℕ → Matrix (Fin n) (Fin m) ℝ}
    (hls : IsDCALocalSearchSeq F G H ε_x x xbar σ Xtilde Y) (t : ℕ) :
    let g := fun Z ↦ bachExt G Z + VariationalAnalysis.charIndicator (rowAntitoneUnitMat n m) Z
    let f := dcObjective g (bachExt H)
    F (x t) - F (x (t + 1)) = (f (thetaInv (x t))).toReal - (f (thetaInv (x (t + 1)))).toReal ∧
    (f (thetaInv (x t))).toReal - (f (Xtilde (t + 1))).toReal ≤ F (x t) - F (x (t + 1)) := by
  intro g f
  have hF0 : F 0 = 0 := by rw [hEq 0, hG0, hH0, sub_zero]
  have htx := rowAntitoneBinMat_subset_rowAntitoneUnitMat n m (thetaInv_mem_rowAntitoneBinMat (x t))
  have htx1 :=
    rowAntitoneBinMat_subset_rowAntitoneUnitMat n m (thetaInv_mem_rowAntitoneBinMat (x (t + 1)))
  have hXt : Xtilde (t + 1) ∈ rowAntitoneUnitMat n m := (hls t).2.2.2.1.1
  have hf_t : (f (thetaInv (x t))).toReal = F (x t) := by
    rw [(toReal_dcObjective_of_mem_unit hEq htx).2, bachExtReal_thetaInv hF0]
  have hf_t1 : (f (thetaInv (x (t + 1)))).toReal = F (x (t + 1)) := by
    rw [(toReal_dcObjective_of_mem_unit hEq htx1).2, bachExtReal_thetaInv hF0]
  have hf_Xt : (f (Xtilde (t + 1))).toReal = bachExtReal F (Xtilde (t + 1)) :=
    (toReal_dcObjective_of_mem_unit hEq hXt).2
  have hle_round : F (x (t + 1)) ≤ bachExtReal F (Xtilde (t + 1)) := by
    classical
    rw [(hls t).2.2.2.2]
    split_ifs with hbin
    · rw [(prop_LE_extension hF0 hbin).1]
    · exact prop_LE_round hF0 hXt
  refine ⟨by rw [hf_t, hf_t1], ?_⟩; rw [hf_t, hf_Xt]; linarith

/-- **Single-step DC properties for DCA-LS (`prop:DCALocalSeachProperties` items a & b)**:
primal descent `f(\tilde{X}^{t+1}) ≤ f(X^t) + ε_x` and approximate `(ε + ε_x)`-criticality when
`f(X^t) - f(\tilde{X}^{t+1}) ≤ ε`. -/
theorem prop_DCALocalSearchProperties {n m : ℕ} {F G H : (Fin n → Fin (m + 1)) → ℝ}
    (hG0 : G 0 = 0) (hGsub : IsSubmodularOn Set.univ G)
    {ε ε_x : ℝ} {x xbar : ℕ → Fin n → Fin (m + 1)} {σ : ℕ → Equiv.Perm (Fin (n * m))}
    {Xtilde Y : ℕ → Matrix (Fin n) (Fin m) ℝ}
    (hls : IsDCALocalSearchSeq F G H ε_x x xbar σ Xtilde Y) (t : ℕ) :
    let g := fun Z ↦ bachExt G Z + VariationalAnalysis.charIndicator (rowAntitoneUnitMat n m) Z
    let f := dcObjective g (bachExt H)
    ((f (Xtilde (t + 1))).toReal ≤ (f (thetaInv (x t))).toReal + ε_x ∧
      f (Xtilde (t + 1)) ≤ f (thetaInv (x t)) + (ε_x : EReal)) ∧
    ((f (thetaInv (x t))).toReal - (f (Xtilde (t + 1))).toReal ≤ ε →
      Y t ∈ TauCeti.epsSubdifferential (frobeniusPairing n m) g (ε + ε_x) (thetaInv (x t)) ∩
        TauCeti.subdifferential (frobeniusPairing n m) (bachExt H) (thetaInv (x t))) := by
  intro g f
  have hg : VariationalAnalysis.InGamma0 g := bachExt_add_charIndicator_inGamma0 hG0 hGsub
  have htx := rowAntitoneBinMat_subset_rowAntitoneUnitMat n m (thetaInv_mem_rowAntitoneBinMat (x t))
  have hXt : Xtilde (t + 1) ∈ rowAntitoneUnitMat n m := (hls t).2.2.2.1.1
  have hgx_ne : g (thetaInv (x t)) ≠ ⊤ := (g_unit_ne_top_iff G _).2 htx
  have hgXt_ne : g (Xtilde (t + 1)) ≠ ⊤ := (g_unit_ne_top_iff G _).2 hXt
  have hY_sub := (hls t).2.2.1.2
  have hhx_top := TauCeti.ne_top_of_mem_subdifferential _ hY_sub
  have hhx_bot := TauCeti.ne_bot_of_mem_subdifferential _ hY_sub
  have hhXt_top : bachExt H (Xtilde (t + 1)) ≠ ⊤ := by
    simp [rowAntitoneUnitMat_subset_rowAntitoneMat n m hXt]
  have hhXt_bot : bachExt H (Xtilde (t + 1)) ≠ ⊥ := bachExt_ne_bot H _
  have hsub_toReal : ∀ Z : Matrix (Fin n) (Fin m) ℝ, g Z ≠ ⊤ →
      (g (Xtilde (t + 1))).toReal - frobeniusPairing n m (Xtilde (t + 1)) (Y t) ≤
        (g Z).toReal - frobeniusPairing n m Z (Y t) + ε_x := fun Z hZ ↦ by
    have hle := (hls t).2.2.2.1.2 Z
    change g (Xtilde (t + 1)) - _ ≤ g Z - _ + _ at hle
    rw [← EReal.coe_toReal hgXt_ne (hg.ne_bot _), ← EReal.coe_toReal hZ (hg.ne_bot _),
      ← EReal.coe_sub, ← EReal.coe_sub, ← EReal.coe_add, EReal.coe_le_coe_iff] at hle
    exact hle
  have hh_sub := TauCeti.toReal_add_le_toReal_of_mem_subdifferential (frobeniusPairing n m)
    hY_sub hhXt_top
  rw [map_sub, LinearMap.sub_apply] at hh_sub
  have hf_tx := toReal_dcObjective (hg.ne_bot _) hgx_ne hhx_bot hhx_top
  have hf_Xt := toReal_dcObjective (hg.ne_bot _) hgXt_ne hhXt_bot hhXt_top
  have hdesc_real : (f (Xtilde (t + 1))).toReal ≤ (f (thetaInv (x t))).toReal + ε_x := by
    have := hsub_toReal (thetaInv (x t)) hgx_ne; dsimp only [f]; rw [hf_tx, hf_Xt]; linarith
  have hdesc_ereal : f (Xtilde (t + 1)) ≤ f (thetaInv (x t)) + (ε_x : EReal) := by
    dsimp only [f]
    rw [dcObjective_eq_coe_toReal (hg.ne_bot _) hgXt_ne hhXt_bot hhXt_top,
      dcObjective_eq_coe_toReal (hg.ne_bot _) hgx_ne hhx_bot hhx_top,
      ← EReal.coe_add, EReal.coe_le_coe_iff]
    dsimp only [f] at hdesc_real; rw [hf_tx, hf_Xt] at hdesc_real; exact hdesc_real
  refine ⟨⟨hdesc_real, hdesc_ereal⟩, fun hstep ↦ ⟨?_, hY_sub⟩⟩
  refine (TauCeti.mem_epsSubdifferential_iff_forall_toReal_add_sub_le (frobeniusPairing n m)
    hg.ne_bot hgx_ne).2 fun Z hZ ↦ ?_
  have := hsub_toReal Z hZ; dsimp only [f] at hstep; rw [hf_tx, hf_Xt] at hstep
  rw [map_sub, LinearMap.sub_apply]; linarith

end DCALocalSearchAlgAndProps

section MainConvergenceTheorem

/-- **DCA-LS approximate monotonicity (`theorem:DCALocalSearch` item a)**:
`F(x^{t+1}) ≤ F(x^t) + ε_x` for all `t`. -/
theorem theorem_DCALocalSearch_descent {n m : ℕ} {F G H : (Fin n → Fin (m + 1)) → ℝ}
    (hG0 : G 0 = 0) (hH0 : H 0 = 0) (hGsub : IsSubmodularOn Set.univ G)
    (hEq : ∀ z, F z = G z - H z)
    {ε_x : ℝ} {x xbar : ℕ → Fin n → Fin (m + 1)} {σ : ℕ → Equiv.Perm (Fin (n * m))}
    {Xtilde Y : ℕ → Matrix (Fin n) (Fin m) ℝ}
    (hls : IsDCALocalSearchSeq F G H ε_x x xbar σ Xtilde Y) (t : ℕ) :
    F (x (t + 1)) ≤ F (x t) + ε_x := by
  have hrel := (contDiscreteRelation hG0 hH0 hEq hls t).2
  have hdesc := (prop_DCALocalSearchProperties (ε := 0) hG0 hGsub hls t).1.1
  linarith

/-- **DCA-LS chain-vector optimality (`theorem:DCALocalSearch` item b)**: if `σ t` is row-stable
and `F(x^t) - F(x^{t+1}) ≤ ε`, then `F(x^t) ≤ F(y^r) + ε + ε_x` for every chain vector `y^r`. -/
theorem theorem_DCALocalSearch_chain_min {n m : ℕ} {F G H : (Fin n → Fin (m + 1)) → ℝ}
    (hG0 : G 0 = 0) (hH0 : H 0 = 0) (hGsub : IsSubmodularOn Set.univ G)
    (hHsub : IsSubmodularOn Set.univ H) (hEq : ∀ z, F z = G z - H z)
    {ε_x : ℝ} {x xbar : ℕ → Fin n → Fin (m + 1)} {σ : ℕ → Equiv.Perm (Fin (n * m))}
    {Xtilde Y : ℕ → Matrix (Fin n) (Fin m) ℝ}
    (hls : IsDCALocalSearchSeq F G H ε_x x xbar σ Xtilde Y)
    (t : ℕ) (ε : ℝ) (hstab : IsRowStablePerm (σ t))
    (hstep : F (x t) - F (x (t + 1)) ≤ ε) (r : Fin (n * m + 1)) :
    F (x t) ≤ F (chainVec (σ t) r) + ε + ε_x := by
  let g := fun Z ↦ bachExt G Z + VariationalAnalysis.charIndicator (rowAntitoneUnitMat n m) Z
  have hg := bachExt_add_charIndicator_inGamma0 hG0 hGsub
  have hh := bachExt_inGamma0_of_isSubmodularOn hH0 hHsub
  have hF0 : F 0 = 0 := by rw [hEq 0, hG0, hH0, sub_zero]
  have hcrit_x := ((prop_DCALocalSearchProperties hG0 hGsub hls t).2
    (le_trans (contDiscreteRelation hG0 hH0 hEq hls t).2 hstep)).1
  have htx := rowAntitoneBinMat_subset_rowAntitoneUnitMat n m (thetaInv_mem_rowAntitoneBinMat (x t))
  have htc := rowAntitoneBinMat_subset_rowAntitoneUnitMat n m
    (thetaInv_mem_rowAntitoneBinMat (chainVec (σ t) r))
  have hsub_ch : Y t ∈ TauCeti.subdifferential (frobeniusPairing n m) (bachExt H)
      (thetaInv (chainVec (σ t) r)) := by
    rw [(hls t).2.2.1.1]
    exact prop_LE_subgradient hH0 hHsub (rowAntitoneUnitMat_subset_rowAntitoneMat n m htc)
      (isNonIncreasingPerm_thetaInv_chainVec hstab r) hstab
  have hcrit := prop_criticality_toReal (B := frobeniusPairing n m) hg hh
    ⟨Y t, hcrit_x, hsub_ch⟩ (by simp [rowAntitoneUnitMat_subset_rowAntitoneMat n m htx])
    ((g_unit_ne_top_iff G _).2 htc)
  rw [(toReal_dcObjective_of_mem_unit hEq htx).2, (toReal_dcObjective_of_mem_unit hEq htc).2,
    bachExtReal_thetaInv hF0, bachExtReal_thetaInv hF0] at hcrit
  linarith

/-- **DCA-LS convergence to an `(ε + ε_x)`-local minimum (`theorem:DCALocalSearch` item c)**:
for `0 < ε` and lower bound `Fstar ≤ F`, within at most `(F(x^0) - Fstar) / ε` iterations
some iterate `x^t` satisfies `F(x^t) - F(x^{t+1}) ≤ ε` and is an `(ε + ε_x)`-local minimum. -/
theorem theorem_DCALocalSearch_convergence {n m : ℕ} {F G H : (Fin n → Fin (m + 1)) → ℝ}
    (hG0 : G 0 = 0) (hH0 : H 0 = 0) (hGsub : IsSubmodularOn Set.univ G)
    (hHsub : IsSubmodularOn Set.univ H) (hEq : ∀ z, F z = G z - H z)
    {ε_x : ℝ} {x xbar : ℕ → Fin n → Fin (m + 1)} {σ : ℕ → Equiv.Perm (Fin (n * m))}
    {Xtilde Y : ℕ → Matrix (Fin n) (Fin m) ℝ}
    (hls : IsDCALocalSearchSeq F G H ε_x x xbar σ Xtilde Y)
    {ε Fstar : ℝ} (hε : 0 < ε) (hFstar : ∀ z, Fstar ≤ F z) :
    ∃ t : ℕ, (t : ℝ) ≤ (F (x 0) - Fstar) / ε ∧ F (x t) - F (x (t + 1)) ≤ ε ∧
      IsEpsLocalMin F (ε + ε_x) (x t) := by
  let g := fun Z ↦ bachExt G Z + VariationalAnalysis.charIndicator (rowAntitoneUnitMat n m) Z
  have hg := bachExt_add_charIndicator_inGamma0 hG0 hGsub
  have hh := bachExt_inGamma0_of_isSubmodularOn hH0 hHsub
  have hF0 : F 0 = 0 := by rw [hEq 0, hG0, hH0, sub_zero]
  have hfind : ∃ t : ℕ, (t : ℝ) ≤ (F (x 0) - Fstar) / ε ∧ F (x t) - F (x (t + 1)) ≤ ε := by
    let α : ℝ := (F (x 0) - Fstar) / ε
    have hα_nn : 0 ≤ α := div_nonneg (sub_nonneg.2 (hFstar (x 0))) hε.le
    rcases eq_or_lt_of_le hα_nn with hα0 | hαpos
    · refine ⟨0, by simpa using hα_nn, ?_⟩
      have hnum0 : F (x 0) - Fstar = 0 := by
        have := congrArg (· * ε) hα0; dsimp only [α] at this
        rw [div_mul_cancel₀ _ hε.ne', zero_mul] at this; exact this.symm
      linarith [hFstar (x 1)]
    · let T : ℕ := Nat.ceil α
      have hex_step : ∃ t : Fin T, F (x t) - F (x (t + 1)) ≤ ε := by
        by_contra! hgt
        let _ : Nonempty (Fin T) := ⟨⟨0, Nat.ceil_pos.2 hαpos⟩⟩
        have hsum_gt : ∑ _t : Fin T, ε < ∑ t : Fin T, (F (x t) - F (x (t + 1))) :=
          Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun t _ ↦ hgt t
        have htele : ∑ t : Fin T, (F (x t) - F (x (t + 1))) = F (x 0) - F (x T) := by
          rw [Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ F (x k) - F (x (k + 1))) T]
          exact Finset.sum_range_sub' (fun k ↦ F (x k)) T
        rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, htele] at hsum_gt
        have hle_T : (T : ℝ) * ε < F (x 0) - Fstar :=
          lt_of_lt_of_le hsum_gt (by linarith [hFstar (x T)])
        exact (not_le_of_gt ((lt_div_iff₀ hε).2 hle_T)) (Nat.le_ceil α)
      obtain ⟨t, ht_step⟩ := hex_step
      exact ⟨t, (Nat.lt_ceil.1 t.isLt).le, ht_step⟩
  obtain ⟨t, ht_bound, ht_step⟩ := hfind
  refine ⟨t, ht_bound, ht_step, fun z hz ↦ ?_⟩
  have hcrit_x := ((prop_DCALocalSearchProperties hG0 hGsub hls t).2
    (le_trans (contDiscreteRelation hG0 hH0 hEq hls t).2 ht_step)).1
  have hxb := rowAntitoneBinMat_subset_rowAntitoneUnitMat n m
    (thetaInv_mem_rowAntitoneBinMat (xbar t))
  have htx := rowAntitoneBinMat_subset_rowAntitoneUnitMat n m (thetaInv_mem_rowAntitoneBinMat (x t))
  have hY_xbar : Y t ∈
      TauCeti.subdifferential (frobeniusPairing n m) (bachExt H) (thetaInv (xbar t)) := by
    have hY_x := (mem_subdifferential_bachExt_iff_posHom H (thetaInv (x t)) (Y t)).1
      (hls t).2.2.1.2
    refine (mem_subdifferential_bachExt_iff_posHom H (thetaInv (xbar t)) (Y t)).2
      ⟨rowAntitoneUnitMat_subset_rowAntitoneMat n m hxb, ?_, hY_x.2.2⟩
    rw [(hls t).2.2.1.1]; exact frobeniusPairing_bachSubgrad_eq_bachExtReal H (hls t).2.1.2
  have hcrit := prop_criticality_toReal (B := frobeniusPairing n m) hg hh
    ⟨Y t, hcrit_x, hY_xbar⟩ (by simp [rowAntitoneUnitMat_subset_rowAntitoneMat n m htx])
    ((g_unit_ne_top_iff G _).2 hxb)
  rw [(toReal_dcObjective_of_mem_unit hEq htx).2, (toReal_dcObjective_of_mem_unit hEq hxb).2,
    bachExtReal_thetaInv hF0, bachExtReal_thetaInv hF0] at hcrit
  linarith [(hls t).1.2 z hz]

/-- **Main convergence theorem for DCA with local search (`theorem:DCALocalSearch` items a–c)**:
combines approximate descent, chain-vector optimality under row-stability, and `O(1/ε)`
convergence to an `(ε + ε_x)`-local minimum. -/
theorem theorem_DCALocalSearch {n m : ℕ} {F G H : (Fin n → Fin (m + 1)) → ℝ}
    (hG0 : G 0 = 0) (hH0 : H 0 = 0) (hGsub : IsSubmodularOn Set.univ G)
    (hHsub : IsSubmodularOn Set.univ H) (hEq : ∀ z, F z = G z - H z)
    {ε_x : ℝ} {x xbar : ℕ → Fin n → Fin (m + 1)} {σ : ℕ → Equiv.Perm (Fin (n * m))}
    {Xtilde Y : ℕ → Matrix (Fin n) (Fin m) ℝ}
    (hls : IsDCALocalSearchSeq F G H ε_x x xbar σ Xtilde Y) :
    (∀ t, F (x (t + 1)) ≤ F (x t) + ε_x) ∧
    (∀ t ε, IsRowStablePerm (σ t) → F (x t) - F (x (t + 1)) ≤ ε →
      ∀ r : Fin (n * m + 1), F (x t) ≤ F (chainVec (σ t) r) + ε + ε_x) ∧
    (∀ {ε Fstar : ℝ}, 0 < ε → (∀ z, Fstar ≤ F z) →
      ∃ t : ℕ, (t : ℝ) ≤ (F (x 0) - Fstar) / ε ∧ F (x t) - F (x (t + 1)) ≤ ε ∧
        IsEpsLocalMin F (ε + ε_x) (x t)) :=
  ⟨theorem_DCALocalSearch_descent hG0 hH0 hGsub hEq hls,
    theorem_DCALocalSearch_chain_min hG0 hH0 hGsub hHsub hEq hls,
    fun hε hFstar ↦ theorem_DCALocalSearch_convergence hG0 hH0 hGsub hHsub hEq hls hε hFstar⟩

/-- Set-function specialization (`k = 2`, i.e., `m = 1`): every permutation is automatically
row-stable (`isRowStablePerm_fin_one`), so chain-vector optimality holds unconditionally. -/
theorem theorem_DCALocalSearch_chain_min_setFun {n : ℕ} {F G H : (Fin n → Fin 2) → ℝ}
    (hG0 : G 0 = 0) (hH0 : H 0 = 0) (hGsub : IsSubmodularOn Set.univ G)
    (hHsub : IsSubmodularOn Set.univ H) (hEq : ∀ z, F z = G z - H z)
    {ε_x : ℝ} {x xbar : ℕ → Fin n → Fin 2} {σ : ℕ → Equiv.Perm (Fin (n * 1))}
    {Xtilde Y : ℕ → Matrix (Fin n) (Fin 1) ℝ}
    (hls : IsDCALocalSearchSeq F G H ε_x x xbar σ Xtilde Y)
    (t : ℕ) (ε : ℝ) (hstep : F (x t) - F (x (t + 1)) ≤ ε) (r : Fin (n * 1 + 1)) :
    F (x t) ≤ F (chainVec (σ t) r) + ε + ε_x :=
  theorem_DCALocalSearch_chain_min hG0 hH0 hGsub hHsub hEq hls t ε
    (isRowStablePerm_fin_one (σ t)) hstep r

/-- Counterexample for `c = 2` incomparable steps on `Fin 2 → Fin 2`: `[1, 0]` and `[0, 1]` have
`‖x' - x‖₁ = 2`, are incomparable, and admit no common non-increasing permutation of `Θ⁻¹(x)` and
`Θ⁻¹(x')`. -/
theorem not_exists_common_perm_of_incomparable :
    let x : Fin 2 → Fin 2 := fun i ↦ if i = 0 then 1 else 0
    let x' : Fin 2 → Fin 2 := fun i ↦ if i = 0 then 0 else 1
    (∑ i : Fin 2, |(x' i : ℝ) - (x i : ℝ)| = 2) ∧ ¬ (x ≤ x' ∨ x' ≤ x) ∧
    ¬ ∃ σ : Equiv.Perm (Fin (2 * 1)),
        IsNonIncreasingPerm (thetaInv x) σ ∧ IsNonIncreasingPerm (thetaInv x') σ := by
  intro x x'
  refine ⟨by norm_num [Fin.sum_univ_two, x, x'], ?_, ?_⟩
  · rintro (hle | hge)
    · have := hle 0; simp [x, x'] at this
    · have := hge 1; simp [x, x'] at this
  · rintro ⟨σ, hσx, hσx'⟩
    have hinj : (σ 0 : ℕ) ≠ (σ 1 : ℕ) := Fin.val_ne_of_ne (σ.injective.ne (by decide))
    have hlt0 : (σ 0 : ℕ) < 2 := by simpa using (σ 0).isLt
    have hlt1 : (σ 1 : ℕ) < 2 := by simpa using (σ 1).isLt
    have h00 : matIdx (n := 2) (m := 1) 0 = (0, 0) := by decide
    have h10 : matIdx (n := 2) (m := 1) 1 = (1, 0) := by decide
    have hval0 : ((0 : Fin (2 * 1)) : ℕ) = 0 := rfl
    have hval1 : ((1 : Fin (2 * 1)) : ℕ) = 1 := rfl
    by_cases h0 : (σ 0 : ℕ) = 0
    · have hσ0 : σ 0 = 0 := Fin.ext (h0.trans hval0.symm)
      have hσ1 : σ 1 = 1 := Fin.ext (by rw [hval1]; omega)
      have hle := hσx' (by decide : (0 : Fin 2) ≤ 1)
      simp only [Function.comp_apply, matFlat_def, hσ0, hσ1, h00, h10, thetaInv_apply, x'] at hle
      norm_num at hle
    · have hσ0 : σ 0 = 1 := Fin.ext (by rw [hval1]; omega)
      have hσ1 : σ 1 = 0 := Fin.ext (by rw [hval0]; omega)
      have hle := hσx (by decide : (0 : Fin 2) ≤ 1)
      simp only [Function.comp_apply, matFlat_def, hσ0, hσ1, h00, h10, thetaInv_apply, x] at hle
      norm_num at hle

/-- **DS stagnation counterexample for the `‖x - x^T‖₁ ≤ c` claim
(`DSMinIntegerLattice.tex:282-286`)**: on `{0, 1}^2` with `G(x₀, x₁) = x₀` and
`H(x₀, x₁) = 2 * max x₀ x₁` (both normalized submodular), starting at `x⁰ = (1, 0)`, every
subgradient `Y ∈ ∂h_↓(Θ⁻¹(x⁰))` has `Y₀₀ - Y₁₀ = 2`, so exact DCA subproblem minimization at
`(1, 0)` returns `Xtilde = Θ⁻¹(x⁰)` (no step taken for any `Y ∈ ∂h_↓(Θ⁻¹(x⁰))`), while `(0, 1)`
satisfies `‖(0, 1) - (1, 0)‖₁ = 2` and `F(0, 1) = -2 < -1 = F(1, 0)`. Thus for `c = 2` and
`ε = ε_x = 0`, `x⁰` is a stationary fixed point of DCA-LS yet `F(x⁰) ≤ F(0, 1) + 0` fails. -/
theorem erratum_dcaLS_l1_ball_stagnation :
    let G : (Fin 2 → Fin 2) → ℝ := fun z ↦ (z 0 : ℝ)
    let H : (Fin 2 → Fin 2) → ℝ := fun z ↦ 2 * ((max (z 0) (z 1) : Fin 2) : ℝ)
    let F : (Fin 2 → Fin 2) → ℝ := fun z ↦ G z - H z
    let e10 : Fin 2 → Fin 2 := fun i ↦ if i = 0 then 1 else 0
    let e01 : Fin 2 → Fin 2 := fun i ↦ if i = 0 then 0 else 1
    G 0 = 0 ∧ H 0 = 0 ∧ IsSubmodularOn Set.univ G ∧ IsSubmodularOn Set.univ H ∧
      (∑ i : Fin 2, |(e01 i : ℝ) - (e10 i : ℝ)| = 2) ∧ F e01 < F e10 ∧
      ∀ Y : Matrix (Fin 2) (Fin 1) ℝ,
        Y ∈ TauCeti.subdifferential (frobeniusPairing 2 1) (bachExt H) (thetaInv e10) →
        ∀ Z : Matrix (Fin 2) (Fin 1) ℝ,
          let g := fun W ↦
            bachExt G W + VariationalAnalysis.charIndicator (rowAntitoneUnitMat 2 1) W
          g (thetaInv e10) - (frobeniusPairing 2 1 (thetaInv e10) Y : EReal) ≤
            g Z - (frobeniusPairing 2 1 Z Y : EReal) := by
  intro G H F e10 e01
  have f2 : ∀ a : Fin 2, a = 0 ∨ a = 1 := fun a ↦ by
    rcases Nat.eq_zero_or_pos a.1 with h | h
    · exact Or.inl (Fin.ext h)
    · exact Or.inr (Fin.ext (by have := a.isLt; omega))
  have fz : ∀ z : Fin 2 → Fin 2, z = 0 ∨ z = e10 ∨ z = e01 ∨ z = (fun _ ↦ 1) := fun z ↦ by
    rcases f2 (z 0) with h0 | h0 <;> rcases f2 (z 1) with h1 | h1
    · exact Or.inl (by ext i; fin_cases i <;> simp [h0, h1])
    · exact Or.inr (Or.inr (Or.inl (by ext i; fin_cases i <;> simp [h0, h1, e01])))
    · exact Or.inr (Or.inl (by ext i; fin_cases i <;> simp [h0, h1, e10]))
    · exact Or.inr (Or.inr (Or.inr (by ext i; fin_cases i <;> simp [h0, h1])))
  have hG0 : G 0 = 0 := by simp [G]
  have hH0 : H 0 = 0 := by simp [H]
  have hGsub : IsSubmodularOn Set.univ G := fun u _ v _ ↦ by
    dsimp only [G, Pi.sup_apply, Pi.inf_apply]
    rcases le_total (u 0) (v 0) with h | h
    · rw [max_eq_right h, min_eq_left h, add_comm]
    · rw [max_eq_left h, min_eq_right h]
  have hHsub : IsSubmodularOn Set.univ H := fun u _ v _ ↦ by
    dsimp only [H, Pi.sup_apply, Pi.inf_apply]
    have hsup : ((max (max (u 0) (v 0)) (max (u 1) (v 1)) : Fin 2) : ℝ) =
        max ((max (u 0) (u 1) : Fin 2) : ℝ) ((max (v 0) (v 1) : Fin 2) : ℝ) := by
      rcases f2 (u 0) with h0 | h0 <;> rcases f2 (u 1) with h1 | h1 <;>
        rcases f2 (v 0) with h2 | h2 <;> rcases f2 (v 1) with h3 | h3 <;>
        simp [h0, h1, h2, h3]
    have hinf : ((max (min (u 0) (v 0)) (min (u 1) (v 1)) : Fin 2) : ℝ) ≤
        min ((max (u 0) (u 1) : Fin 2) : ℝ) ((max (v 0) (v 1) : Fin 2) : ℝ) := by
      rcases f2 (u 0) with h0 | h0 <;> rcases f2 (u 1) with h1 | h1 <;>
        rcases f2 (v 0) with h2 | h2 <;> rcases f2 (v 1) with h3 | h3 <;>
        simp [h0, h1, h2, h3]
    linarith [min_add_max ((max (u 0) (u 1) : Fin 2) : ℝ) ((max (v 0) (v 1) : Fin 2) : ℝ)]
  have hdist : ∑ i : Fin 2, |(e01 i : ℝ) - (e10 i : ℝ)| = 2 := by
    norm_num [Fin.sum_univ_two, e01, e10]
  have hlt : F e01 < F e10 := by
    have he01 : F e01 = -2 := by simp [F, G, H, e01]
    have he10 : F e10 = -1 := by simp [F, G, H, e10]; norm_num
    linarith
  refine ⟨hG0, hH0, hGsub, hHsub, hdist, hlt, fun Y hY Z ↦ ?_⟩
  dsimp only
  have hY_prop := (mem_subdifferential_bachExt_iff_posHom H (thetaInv e10) Y).1 hY
  have htx : thetaInv e10 ∈ rowAntitoneUnitMat 2 1 :=
    rowAntitoneBinMat_subset_rowAntitoneUnitMat 2 1 (thetaInv_mem_rowAntitoneBinMat e10)
  have h00_mem : (0 : Matrix (Fin 2) (Fin 1) ℝ) ∈ rowAntitoneMat 2 1 :=
    (mem_rowAntitoneMat_iff _).2 (isRowAntitone_fin_one _)
  have he11_mem : thetaInv (fun _ : Fin 2 ↦ (1 : Fin 2)) ∈ rowAntitoneMat 2 1 :=
    (mem_rowAntitoneMat_iff _).2 (isRowAntitone_fin_one _)
  have he00_le : frobeniusPairing 2 1 0 Y ≤ bachExtReal H 0 := hY_prop.2.2 0 h00_mem
  have he11_le : frobeniusPairing 2 1 (thetaInv (fun _ : Fin 2 ↦ (1 : Fin 2))) Y ≤
      bachExtReal H (thetaInv (fun _ : Fin 2 ↦ (1 : Fin 2))) :=
    hY_prop.2.2 _ he11_mem
  have htx_eq : frobeniusPairing 2 1 (thetaInv e10) Y = bachExtReal H (thetaInv e10) := hY_prop.2.1
  have hHe10 : bachExtReal H (thetaInv e10) = 2 := by
    rw [bachExtReal_thetaInv hH0]; simp [H, e10]
  have hHe11 : bachExtReal H (thetaInv (fun _ : Fin 2 ↦ (1 : Fin 2))) = 2 := by
    rw [bachExtReal_thetaInv hH0]; simp [H]
  have hH0_ext : bachExtReal H 0 = 0 := by
    have h0eq : (0 : Matrix (Fin 2) (Fin 1) ℝ) = thetaInv 0 := by
      ext i j; simp [thetaInv_apply]
    rw [h0eq, bachExtReal_thetaInv hH0, hH0]
  have hf_tx : frobeniusPairing 2 1 (thetaInv e10) Y = Y 0 0 := by
    rw [frobeniusPairing_apply, Fin.sum_univ_two, Fin.sum_univ_one]
    simp [thetaInv_apply, e10]
  have hf_11 : frobeniusPairing 2 1 (thetaInv (fun _ : Fin 2 ↦ (1 : Fin 2))) Y =
      Y 0 0 + Y 1 0 := by
    rw [frobeniusPairing_apply, Fin.sum_univ_two, Fin.sum_univ_one]
    simp [thetaInv_apply]
  have hY00 : Y 0 0 = 2 := by linarith
  have hY10 : Y 1 0 ≤ 0 := by linarith
  have hmod_le : ∀ z : Fin 2 → Fin 2,
      G e10 - modularMatrixFun Y e10 ≤ G z - modularMatrixFun Y z := fun z ↦ by
    have hmod_z : modularMatrixFun Y z =
        (if (0 : ℕ) < (z 0 : ℕ) then Y 0 0 else 0) +
          (if (0 : ℕ) < (z 1 : ℕ) then Y 1 0 else 0) := by
      simp [modularMatrixFun_def, Fin.sum_univ_two]
    have hGe10 : G e10 = 1 := by simp [G, e10]
    have hme10 : modularMatrixFun Y e10 = Y 0 0 := by
      simp [modularMatrixFun_def, Fin.sum_univ_two, e10]
    rw [hGe10, hme10]
    rcases fz z with rfl | rfl | rfl | rfl
    · simp only [G, hmod_z]; simp; linarith
    · simp only [G, hmod_z, e10]; simp
    · simp only [G, hmod_z, e01]; simp; linarith
    · simp only [G, hmod_z]; simp; linarith
  have hsub := (subproblem_eps_min_to_discrete hG0 hGsub Y (ε_x := 0)).2 e10
    (fun z ↦ by linarith [hmod_le z]) Z
  simpa only [EReal.coe_zero, add_zero] using hsub

/-- Predicate encoding DCA-LS over any nonempty neighbor map `N' : (Fin n → Fin (m + 1)) →
Finset (Fin n → Fin (m + 1))` whose elements are comparable to `x` (`x' ≤ x ∨ x ≤ x'`).
This repairs the `‖x - x^T‖₁ ≤ c` modification (`DSMinIntegerLattice.tex:282-286`) by restricting
the radius-`c` `ℓ₁`-ball to comparable lattice points (e.g., `x ± s • e_i` for `1 ≤ s ≤ c` or
`{x' | ‖x' - x‖₁ ≤ c ∧ (x ≤ x' ∨ x' ≤ x)}`). -/
def IsDCALocalSearchComparableSeq {n m : ℕ}
    (N' : (Fin n → Fin (m + 1)) → Finset (Fin n → Fin (m + 1)))
    (F G H : (Fin n → Fin (m + 1)) → ℝ) (ε_x : ℝ)
    (x xbar : ℕ → Fin n → Fin (m + 1)) (σ : ℕ → Equiv.Perm (Fin (n * m)))
    (Xtilde Y : ℕ → Matrix (Fin n) (Fin m) ℝ) : Prop :=
  let g : Matrix (Fin n) (Fin m) ℝ → EReal :=
    fun Z ↦ bachExt G Z + VariationalAnalysis.charIndicator (rowAntitoneUnitMat n m) Z
  ∀ t : ℕ,
    (xbar t ∈ N' (x t) ∧ ∀ z ∈ N' (x t), F (xbar t) ≤ F z) ∧
    (IsNonIncreasingPerm (thetaInv (x t)) (σ t) ∧
      IsNonIncreasingPerm (thetaInv (xbar t)) (σ t)) ∧
    (Y t = bachSubgrad H (σ t) ∧
      Y t ∈ TauCeti.subdifferential (frobeniusPairing n m) (bachExt H) (thetaInv (x t))) ∧
    (Xtilde (t + 1) ∈ rowAntitoneUnitMat n m ∧
      ∀ X' : Matrix (Fin n) (Fin m) ℝ,
        g (Xtilde (t + 1)) - (frobeniusPairing n m (Xtilde (t + 1)) (Y t) : EReal) ≤
          g X' - (frobeniusPairing n m X' (Y t) : EReal) + (ε_x : EReal)) ∧
    x (t + 1) = (by
      classical
      exact if Xtilde (t + 1) ∈ rowAntitoneBinMat n m then thetaMap (Xtilde (t + 1))
        else roundMatrix F (Xtilde (t + 1)))

/-- Every comparable neighbor `x'` of `x` admits a common row-stable non-increasing permutation of
`Θ⁻¹(x)` and `Θ⁻¹(x')` such that `x'` appears in the chain of `σ`. -/
theorem exists_common_rowStable_perm_of_comparable {n m : ℕ} {x x' : Fin n → Fin (m + 1)}
    (hcomp : x ≤ x' ∨ x' ≤ x) :
    ∃ σ : Equiv.Perm (Fin (n * m)),
      IsNonIncreasingPerm (thetaInv x) σ ∧ IsNonIncreasingPerm (thetaInv x') σ ∧
        IsRowStablePerm σ ∧ ∃ r : Fin (n * m + 1), x' = chainVec σ r := by
  rcases hcomp with hle | hge
  · obtain ⟨σ, hσx, hσx', hstab⟩ := exists_common_rowStable_perm_of_le
      (thetaInv_mem_rowAntitoneBinMat x) (thetaInv_mem_rowAntitoneBinMat x')
      (thetaInv_le_iff.2 hle)
    exact ⟨σ, hσx, hσx', hstab, ⟨_, (chainVec_sum_eq_of_isNonIncreasingPerm x' hσx').symm⟩⟩
  · obtain ⟨σ, hσx', hσx, hstab⟩ := exists_common_rowStable_perm_of_le
      (thetaInv_mem_rowAntitoneBinMat x') (thetaInv_mem_rowAntitoneBinMat x)
      (thetaInv_le_iff.2 hge)
    exact ⟨σ, hσx, hσx', hstab, ⟨_, (chainVec_sum_eq_of_isNonIncreasingPerm x' hσx').symm⟩⟩

/-- **Repaired comparable-neighborhood DCA-LS convergence (`DSMinIntegerLattice.tex:282-286`)**:
for any neighborhood `N'` (such as `{x' | ‖x' - x‖₁ ≤ c ∧ (x ≤ x' ∨ x' ≤ x)}` or single-coordinate
steps `x ± s • e_i` with `1 ≤ s ≤ c`), DCA-LS using `N'` converges in at most
`(F(x⁰) - F^*) / ε` iterations to a point `x^t` satisfying `F(x^t) ≤ F(z) + ε + ε_x` for all
`z ∈ N'(x^t)`. -/
theorem theorem_DCALocalSearch_comparable_convergence {n m : ℕ}
    {N' : (Fin n → Fin (m + 1)) → Finset (Fin n → Fin (m + 1))}
    {F G H : (Fin n → Fin (m + 1)) → ℝ}
    (hG0 : G 0 = 0) (hH0 : H 0 = 0) (hGsub : IsSubmodularOn Set.univ G)
    (hHsub : IsSubmodularOn Set.univ H) (hEq : ∀ z, F z = G z - H z)
    {ε_x : ℝ} {x xbar : ℕ → Fin n → Fin (m + 1)} {σ : ℕ → Equiv.Perm (Fin (n * m))}
    {Xtilde Y : ℕ → Matrix (Fin n) (Fin m) ℝ}
    (hls : IsDCALocalSearchComparableSeq N' F G H ε_x x xbar σ Xtilde Y)
    {ε Fstar : ℝ} (hε : 0 < ε) (hFstar : ∀ z, Fstar ≤ F z) :
    ∃ t : ℕ, (t : ℝ) ≤ (F (x 0) - Fstar) / ε ∧ F (x t) - F (x (t + 1)) ≤ ε ∧
      ∀ z ∈ N' (x t), F (x t) ≤ F z + (ε + ε_x) := by
  let g := fun Z ↦ bachExt G Z + VariationalAnalysis.charIndicator (rowAntitoneUnitMat n m) Z
  let f := dcObjective g (bachExt H)
  have hg := bachExt_add_charIndicator_inGamma0 hG0 hGsub
  have hh := bachExt_inGamma0_of_isSubmodularOn hH0 hHsub
  have hF0 : F 0 = 0 := by rw [hEq 0, hG0, hH0, sub_zero]
  have hfind : ∃ t : ℕ, (t : ℝ) ≤ (F (x 0) - Fstar) / ε ∧ F (x t) - F (x (t + 1)) ≤ ε := by
    let α : ℝ := (F (x 0) - Fstar) / ε
    have hα_nn : 0 ≤ α := div_nonneg (sub_nonneg.2 (hFstar (x 0))) hε.le
    rcases eq_or_lt_of_le hα_nn with hα0 | hαpos
    · refine ⟨0, by simpa using hα_nn, ?_⟩
      have hnum0 : F (x 0) - Fstar = 0 := by
        have := congrArg (· * ε) hα0; dsimp only [α] at this
        rw [div_mul_cancel₀ _ hε.ne', zero_mul] at this; exact this.symm
      linarith [hFstar (x 1)]
    · let T : ℕ := Nat.ceil α
      have hex_step : ∃ t : Fin T, F (x t) - F (x (t + 1)) ≤ ε := by
        by_contra! hgt
        let _ : Nonempty (Fin T) := ⟨⟨0, Nat.ceil_pos.2 hαpos⟩⟩
        have hsum_gt : ∑ _t : Fin T, ε < ∑ t : Fin T, (F (x t) - F (x (t + 1))) :=
          Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun t _ ↦ hgt t
        have htele : ∑ t : Fin T, (F (x t) - F (x (t + 1))) = F (x 0) - F (x T) := by
          rw [Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ F (x k) - F (x (k + 1))) T]
          exact Finset.sum_range_sub' (fun k ↦ F (x k)) T
        rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, htele] at hsum_gt
        have hle_T : (T : ℝ) * ε < F (x 0) - Fstar :=
          lt_of_lt_of_le hsum_gt (by linarith [hFstar (x T)])
        exact (not_le_of_gt ((lt_div_iff₀ hε).2 hle_T)) (Nat.le_ceil α)
      obtain ⟨t, ht_step⟩ := hex_step
      exact ⟨t, (Nat.lt_ceil.1 t.isLt).le, ht_step⟩
  obtain ⟨t, ht_bound, ht_step⟩ := hfind
  refine ⟨t, ht_bound, ht_step, fun z hz ↦ ?_⟩
  have htx := rowAntitoneBinMat_subset_rowAntitoneUnitMat n m (thetaInv_mem_rowAntitoneBinMat (x t))
  have hXt : Xtilde (t + 1) ∈ rowAntitoneUnitMat n m := (hls t).2.2.2.1.1
  have hgx_ne : g (thetaInv (x t)) ≠ ⊤ := (g_unit_ne_top_iff G _).2 htx
  have hgXt_ne : g (Xtilde (t + 1)) ≠ ⊤ := (g_unit_ne_top_iff G _).2 hXt
  have hY_sub := (hls t).2.2.1.2
  have hhx_top := TauCeti.ne_top_of_mem_subdifferential _ hY_sub
  have hhx_bot := TauCeti.ne_bot_of_mem_subdifferential _ hY_sub
  have hhXt_top : bachExt H (Xtilde (t + 1)) ≠ ⊤ := by
    simp [rowAntitoneUnitMat_subset_rowAntitoneMat n m hXt]
  have hhXt_bot : bachExt H (Xtilde (t + 1)) ≠ ⊥ := bachExt_ne_bot H _
  have hle_round : F (x (t + 1)) ≤ bachExtReal F (Xtilde (t + 1)) := by
    classical
    rw [(hls t).2.2.2.2]
    split_ifs with hbin
    · rw [(prop_LE_extension hF0 hbin).1]
    · exact prop_LE_round hF0 hXt
  have hf_tx : (f (thetaInv (x t))).toReal = F (x t) := by
    rw [(toReal_dcObjective_of_mem_unit hEq htx).2, bachExtReal_thetaInv hF0]
  have hf_Xt : (f (Xtilde (t + 1))).toReal = bachExtReal F (Xtilde (t + 1)) :=
    (toReal_dcObjective_of_mem_unit hEq hXt).2
  have hstep_f : (f (thetaInv (x t))).toReal - (f (Xtilde (t + 1))).toReal ≤ ε := by
    rw [hf_tx, hf_Xt]; linarith
  have hcrit_x : Y t ∈ TauCeti.epsSubdifferential (frobeniusPairing n m) g (ε + ε_x)
      (thetaInv (x t)) := by
    refine (TauCeti.mem_epsSubdifferential_iff_forall_toReal_add_sub_le (frobeniusPairing n m)
      hg.ne_bot hgx_ne).2 fun Z hZ ↦ ?_
    have hle := (hls t).2.2.2.1.2 Z
    change g (Xtilde (t + 1)) - _ ≤ g Z - _ + _ at hle
    have hgZ_ne : g Z ≠ ⊤ := hZ
    rw [← EReal.coe_toReal hgXt_ne (hg.ne_bot _), ← EReal.coe_toReal hgZ_ne (hg.ne_bot _),
      ← EReal.coe_sub, ← EReal.coe_sub, ← EReal.coe_add, EReal.coe_le_coe_iff] at hle
    have hh_sub := TauCeti.toReal_add_le_toReal_of_mem_subdifferential (frobeniusPairing n m)
      hY_sub hhXt_top
    rw [map_sub, LinearMap.sub_apply] at hh_sub
    have htx_eq : (f (thetaInv (x t))).toReal = (g (thetaInv (x t))).toReal -
        (bachExt H (thetaInv (x t))).toReal :=
      toReal_dcObjective (hg.ne_bot _) hgx_ne hhx_bot hhx_top
    have hXt_eq : (f (Xtilde (t + 1))).toReal = (g (Xtilde (t + 1))).toReal -
        (bachExt H (Xtilde (t + 1))).toReal :=
      toReal_dcObjective (hg.ne_bot _) hgXt_ne hhXt_bot hhXt_top
    rw [htx_eq, hXt_eq] at hstep_f
    rw [map_sub, LinearMap.sub_apply]; linarith
  have hxb := rowAntitoneBinMat_subset_rowAntitoneUnitMat n m
    (thetaInv_mem_rowAntitoneBinMat (xbar t))
  have hY_xbar : Y t ∈
      TauCeti.subdifferential (frobeniusPairing n m) (bachExt H) (thetaInv (xbar t)) := by
    have hY_x := (mem_subdifferential_bachExt_iff_posHom H (thetaInv (x t)) (Y t)).1 hY_sub
    refine (mem_subdifferential_bachExt_iff_posHom H (thetaInv (xbar t)) (Y t)).2
      ⟨rowAntitoneUnitMat_subset_rowAntitoneMat n m hxb, ?_, hY_x.2.2⟩
    rw [(hls t).2.2.1.1]; exact frobeniusPairing_bachSubgrad_eq_bachExtReal H (hls t).2.1.2
  have hcrit := prop_criticality_toReal (B := frobeniusPairing n m) hg hh
    ⟨Y t, hcrit_x, hY_xbar⟩ (by simp [rowAntitoneUnitMat_subset_rowAntitoneMat n m htx])
    ((g_unit_ne_top_iff G _).2 hxb)
  rw [(toReal_dcObjective_of_mem_unit hEq htx).2, (toReal_dcObjective_of_mem_unit hEq hxb).2,
    bachExtReal_thetaInv hF0, bachExtReal_thetaInv hF0] at hcrit
  linarith [(hls t).1.2 z hz]

/-- Comparable radius-`c` `ℓ₁`-neighborhood `{x' | ‖x' - x‖₁ ≤ c ∧ (x ≤ x' ∨ x' ≤ x)}`: every
element is comparable to `x` and `x` itself belongs to it, so DCA-LS over this neighborhood
always exists and converges to an `(ε + ε_x)`-minimum over comparable points within `ℓ₁`-distance
`c` (`DSMinIntegerLattice.tex:282-286`). -/
noncomputable def comparableL1Neighborhood {n m : ℕ} (c : ℕ) (x : Fin n → Fin (m + 1)) :
    Finset (Fin n → Fin (m + 1)) := by
  classical
  exact Finset.univ.filter fun x' ↦
    (∑ i : Fin n, |(x' i : ℝ) - (x i : ℝ)| ≤ (c : ℝ)) ∧ (x ≤ x' ∨ x' ≤ x)

@[simp, grind =]
theorem mem_comparableL1Neighborhood_iff {n m : ℕ} (c : ℕ) (x x' : Fin n → Fin (m + 1)) :
    x' ∈ comparableL1Neighborhood c x ↔
      (∑ i : Fin n, |(x' i : ℝ) - (x i : ℝ)| ≤ (c : ℝ)) ∧ (x ≤ x' ∨ x' ≤ x) := by
  classical simp [comparableL1Neighborhood]

theorem self_mem_comparableL1Neighborhood {n m : ℕ} (c : ℕ) (x : Fin n → Fin (m + 1)) :
    x ∈ comparableL1Neighborhood c x :=
  (mem_comparableL1Neighborhood_iff c x x).2
    ⟨by simp [Nat.cast_nonneg], Or.inl le_rfl⟩

/-- Existence of comparable-neighborhood DCA-LS trajectories for any comparable nonempty
neighborhood `N'` (in particular `comparableL1Neighborhood c`). -/
theorem exists_isDCALocalSearchComparableSeq {n m : ℕ}
    {N' : (Fin n → Fin (m + 1)) → Finset (Fin n → Fin (m + 1))}
    (hN'_ne : ∀ u, (N' u).Nonempty) (hN'_comp : ∀ u, ∀ v ∈ N' u, u ≤ v ∨ v ≤ u)
    {G H : (Fin n → Fin (m + 1)) → ℝ} (hG0 : G 0 = 0) (hH0 : H 0 = 0)
    (hGsub : IsSubmodularOn Set.univ G) (hHsub : IsSubmodularOn Set.univ H)
    {ε_x : ℝ} (hεx : 0 ≤ ε_x) (x0 : Fin n → Fin (m + 1)) :
    ∃ x xbar σ Xtilde Y,
      x 0 = x0 ∧
      IsDCALocalSearchComparableSeq N' (fun z ↦ G z - H z) G H ε_x x xbar σ Xtilde Y := by
  let F := fun z ↦ G z - H z
  let step : (Fin n → Fin (m + 1)) →
      (Fin n → Fin (m + 1)) × Equiv.Perm (Fin (n * m)) ×
        Matrix (Fin n) (Fin m) ℝ × Matrix (Fin n) (Fin m) ℝ × (Fin n → Fin (m + 1)) := fun u ↦
    let hmin := (N' u).exists_min_image F (hN'_ne u)
    let σu := (exists_common_rowStable_perm_of_comparable (hN'_comp u _ hmin.choose_spec.1)).choose
    let Yu := bachSubgrad H σu
    let FY := fun z ↦ G z - modularMatrixFun Yu z
    let xstar := (Finset.univ.exists_min_image FY Finset.univ_nonempty).choose
    let Xtilde_next := thetaInv xstar
    let xnext := by
      classical
      exact if Xtilde_next ∈ rowAntitoneBinMat n m then thetaMap Xtilde_next
        else roundMatrix F Xtilde_next
    (hmin.choose, σu, Xtilde_next, Yu, xnext)
  let x : ℕ → Fin n → Fin (m + 1) := Nat.rec x0 fun _ u ↦ (step u).2.2.2.2
  let xbar : ℕ → Fin n → Fin (m + 1) := fun t ↦ (step (x t)).1
  let σ : ℕ → Equiv.Perm (Fin (n * m)) := fun t ↦ (step (x t)).2.1
  let Xtilde : ℕ → Matrix (Fin n) (Fin m) ℝ := fun t ↦
    match t with | 0 => 0 | k + 1 => (step (x k)).2.2.1
  let Y : ℕ → Matrix (Fin n) (Fin m) ℝ := fun t ↦ (step (x t)).2.2.2.1
  refine ⟨x, xbar, σ, Xtilde, Y, rfl, fun t ↦ ?_⟩
  have hmin_nb := ((N' (x t)).exists_min_image F (hN'_ne (x t))).choose_spec
  have hσ_spec :=
    (exists_common_rowStable_perm_of_comparable (hN'_comp (x t) _ hmin_nb.1)).choose_spec
  have hx_mem : thetaInv (x t) ∈ rowAntitoneMat n m :=
    rowAntitoneUnitMat_subset_rowAntitoneMat n m
      (rowAntitoneBinMat_subset_rowAntitoneUnitMat n m (thetaInv_mem_rowAntitoneBinMat _))
  have hY_sub := prop_LE_subgradient hH0 hHsub hx_mem hσ_spec.1 hσ_spec.2.2.1
  let FY := fun z ↦ G z - modularMatrixFun (Y t) z
  let xstar := (Finset.univ.exists_min_image FY Finset.univ_nonempty).choose
  have hxstar_min : ∀ z, FY xstar ≤ FY z + ε_x := fun z ↦ by
    linarith [(Finset.univ.exists_min_image FY Finset.univ_nonempty).choose_spec.2
      z (Finset.mem_univ z)]
  have hXt_mem : Xtilde (t + 1) ∈ rowAntitoneUnitMat n m :=
    rowAntitoneBinMat_subset_rowAntitoneUnitMat n m (thetaInv_mem_rowAntitoneBinMat _)
  exact ⟨hmin_nb, ⟨hσ_spec.1, hσ_spec.2.1⟩, ⟨rfl, hY_sub⟩,
    ⟨hXt_mem, (subproblem_eps_min_to_discrete hG0 hGsub (Y t) (ε_x := ε_x)).2 xstar hxstar_min⟩,
    rfl⟩

/-- **Discrete reparametrization local-min implication**: an `η`-local minimum `y` of
`F' = F ∘ m` under `canonicalBoxOrderIso` transfers to `m(y)` on `Set.univ.pi X` with respect to
moving any coordinate `i` to its immediate predecessor or successor on `X i`. -/
theorem discrete_reparam_localMin {n m : ℕ} {X : Fin n → Set ℝ}
    (hX : ∀ i : Fin n, (X i).Finite) (hcard : ∀ i : Fin n, (X i).ncard = m + 1)
    (F : (Fin n → ℝ) → ℝ) {η : ℝ} {y : Fin n → Fin (m + 1)}
    (hloc : IsEpsLocalMin
      (fun z ↦ F (canonicalBoxOrderIso X hX (fun i ↦ Fin.cast (hcard i).symm (z i)) : Fin n → ℝ))
      η y) :
    let mMap : (Fin n → Fin (m + 1)) → (Fin n → ℝ) :=
      fun z ↦ (canonicalBoxOrderIso X hX (fun i ↦ Fin.cast (hcard i).symm (z i)) : Fin n → ℝ)
    ∀ x' ∈ Set.univ.pi X, ∀ i : Fin n,
      (∀ k : Fin n, k ≠ i → x' k = mMap y k) →
      ((mMap y i < x' i ∧ ∀ z ∈ X i, mMap y i < z → x' i ≤ z) ∨
        (x' i < mMap y i ∧ ∀ z ∈ X i, z < mMap y i → z ≤ x' i)) →
      F (mMap y) ≤ F x' + η := by
  intro mMap x' hx' i hother hadj
  let b : ∀ k : Fin n, Fin (X k).ncard := (canonicalBoxOrderIso X hX).symm ⟨x', hx'⟩
  let y' : Fin n → Fin (m + 1) := fun k ↦ Fin.cast (hcard k) (b k)
  have hm_eq : mMap y' = x' := by
    ext k
    have hcast : (fun j : Fin n ↦ Fin.cast (hcard j).symm (y' j)) = b :=
      funext fun j ↦ Fin.ext rfl
    dsimp only [mMap]; rw [hcast]
    exact congrFun
      (congrArg Subtype.val ((canonicalBoxOrderIso X hX).apply_symm_apply ⟨x', hx'⟩)) k
  have hk_eq : ∀ k : Fin n, k ≠ i → y' k = y k := fun k hki ↦ by
    have hmk : mMap y' k = mMap y k := by rw [hm_eq]; exact hother k hki
    simp only [mMap, canonicalBoxOrderIso_apply] at hmk
    exact Fin.ext (congrArg (Fin.val (n := (X k).ncard))
      ((canonicalCoordOrderIso (hX k)).injective (Subtype.ext hmk)))
  let φ := canonicalCoordOrderIso (hX i)
  let yi' : Fin (X i).ncard := Fin.cast (hcard i).symm (y i)
  have hφy : (φ yi').1 = mMap y i := rfl
  have hφb : (φ (b i)).1 = x' i := by
    have := congrFun hm_eq i; simpa [mMap, y', canonicalBoxOrderIso_apply, φ] using this
  have hstep : (y' i : ℕ) = (y i : ℕ) + 1 ∨ (y i : ℕ) = (y' i : ℕ) + 1 := by
    rcases hadj with ⟨hgt, hleast⟩ | ⟨hlt, hgreatest⟩
    · have hylt : (y i : ℕ) < (b i : ℕ) :=
        φ.lt_iff_lt.1 (Subtype.mk_lt_mk.2 (hφy ▸ hφb ▸ hgt))
      let u : Fin (X i).ncard := ⟨(y i : ℕ) + 1, lt_of_le_of_lt hylt (b i).isLt⟩
      have hu_gt : mMap y i < (φ u).1 :=
        hφy ▸ φ.strictMono (Fin.lt_def.2 (Nat.lt_succ_self (y i : ℕ)))
      have hb_le : (b i : ℕ) ≤ (y i : ℕ) + 1 :=
        φ.le_iff_le.1 (Subtype.mk_le_mk.2 (hφb ▸ hleast _ (φ u).2 hu_gt))
      exact Or.inl (show (b i : ℕ) = (y i : ℕ) + 1 by omega)
    · have hylt : (b i : ℕ) < (y i : ℕ) :=
        φ.lt_iff_lt.1 (Subtype.mk_lt_mk.2 (hφb ▸ hφy ▸ hlt))
      have hy_card : (y i : ℕ) < (X i).ncard := yi'.isLt
      let u : Fin (X i).ncard := ⟨(y i : ℕ) - 1, by omega⟩
      have hu_lt : (φ u).1 < mMap y i :=
        hφy ▸ φ.strictMono (Fin.lt_def.2 (show (y i : ℕ) - 1 < (y i : ℕ) by omega))
      have hu_le : (y i : ℕ) - 1 ≤ (b i : ℕ) :=
        φ.le_iff_le.1 (Subtype.mk_le_mk.2 (hφb ▸ hgreatest _ (φ u).2 hu_lt))
      exact Or.inr (show (y i : ℕ) = (b i : ℕ) + 1 by omega)
  rw [← hm_eq]; exact hloc y' ((mem_latticeNeighbors_iff y y').2 ⟨i, hk_eq, hstep⟩)

/-- **Continuous reparametrization local-min implication**: an `η`-local minimum `x` of the
discretized function `F'(z) = F(discretizePoint (m + 1) z)` (`2 ≤ m + 1`) satisfies
`F(x̃) ≤ F(x̃ ± (1 / m) • e_i) + η` whenever the shifted point lies in `[0, 1]^n`. -/
theorem continuous_reparam_localMin {n m : ℕ} (hm : 0 < m) (F : (Fin n → ℝ) → ℝ)
    {η : ℝ} {x : Fin n → Fin (m + 1)}
    (hloc : IsEpsLocalMin (fun z ↦ F (discretizePoint (m + 1) z)) η x) (i : Fin n) :
    (discretizePoint (m + 1) x + (1 / (m : ℝ)) • Pi.single i 1 ∈ unitCube n →
      F (discretizePoint (m + 1) x) ≤
        F (discretizePoint (m + 1) x + (1 / (m : ℝ)) • Pi.single i 1) + η) ∧
    (discretizePoint (m + 1) x - (1 / (m : ℝ)) • Pi.single i 1 ∈ unitCube n →
      F (discretizePoint (m + 1) x) ≤
        F (discretizePoint (m + 1) x - (1 / (m : ℝ)) • Pi.single i 1) + η) := by
  have hm_not : ¬ (m + 1 ≤ 1) := by omega
  have hm_real : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.2 hm
  have hden : ((m + 1 : ℕ) : ℝ) - 1 = (m : ℝ) := by push_cast; ring
  constructor
  · intro hmem
    have hxi_le : ((x i : ℕ) : ℝ) / (m : ℝ) + 1 / (m : ℝ) ≤ 1 := by
      simpa [discretizePoint_def, hm_not, hden] using ((mem_unitCube_iff _).1 hmem i).2
    have hnat_le : (x i : ℕ) + 1 ≤ m := by
      have := mul_le_mul_of_nonneg_right hxi_le hm_real.le
      field_simp [hm_real.ne'] at this
      exact_mod_cast (by linarith : ((x i : ℕ) : ℝ) + 1 ≤ (m : ℝ))
    let x' := Function.update x i ⟨(x i : ℕ) + 1, Nat.lt_succ_of_le hnat_le⟩
    have heq : discretizePoint (m + 1) x' =
        discretizePoint (m + 1) x + (1 / (m : ℝ)) • Pi.single i 1 := by
      ext k; by_cases hki : k = i
      · subst hki
        simp only [discretizePoint_def, hm_not, ↓reduceIte, hden, Pi.add_apply, Pi.smul_apply,
          smul_eq_mul, Pi.single_eq_same, mul_one, x', Function.update_self]
        push_cast; ring
      · simp [discretizePoint_def, hm_not, x', Function.update_of_ne hki, Pi.single_eq_of_ne hki]
    simpa [heq] using hloc x' (update_add_one_mem_latticeNeighbors x i (Nat.lt_succ_of_le hnat_le))
  · intro hmem
    have hxi_ge : 0 ≤ ((x i : ℕ) : ℝ) / (m : ℝ) - 1 / (m : ℝ) := by
      simpa [discretizePoint_def, hm_not, hden] using ((mem_unitCube_iff _).1 hmem i).1
    have hpos : 0 < (x i : ℕ) := by
      have := mul_le_mul_of_nonneg_right hxi_ge hm_real.le
      field_simp [hm_real.ne'] at this
      have : 1 ≤ (x i : ℕ) := by exact_mod_cast (by linarith : (1 : ℝ) ≤ ((x i : ℕ) : ℝ))
      omega
    let x' := Function.update x i ⟨(x i : ℕ) - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) (x i).isLt⟩
    have heq : discretizePoint (m + 1) x' =
        discretizePoint (m + 1) x - (1 / (m : ℝ)) • Pi.single i 1 := by
      ext k; by_cases hki : k = i
      · subst hki
        simp only [discretizePoint_def, hm_not, ↓reduceIte, hden, Pi.sub_apply, Pi.smul_apply,
          smul_eq_mul, Pi.single_eq_same, mul_one, x', Function.update_self]
        rw [Nat.cast_sub hpos, Nat.cast_one]; ring
      · simp [discretizePoint_def, hm_not, x', Function.update_of_ne hki, Pi.single_eq_of_ne hki]
    simpa [heq] using hloc x' (update_sub_one_mem_latticeNeighbors x i hpos)

end MainConvergenceTheorem

section ExistenceAndNonVacuity

private noncomputable def dcaLocalSearchStep {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (G H : (Fin n → Fin (m + 1)) → ℝ) (u : Fin n → Fin (m + 1)) :
    (Fin n → Fin (m + 1)) × Equiv.Perm (Fin (n * m)) ×
      Matrix (Fin n) (Fin m) ℝ × Matrix (Fin n) (Fin m) ℝ × (Fin n → Fin (m + 1)) :=
  let F := fun z ↦ G z - H z
  let hmin := (latticeNeighbors u).exists_min_image F (latticeNeighbors_nonempty hn hm u)
  let σu := (exists_common_rowStable_perm_of_neighbor hmin.choose_spec.1).choose
  let Yu := bachSubgrad H σu
  let FY := fun z ↦ G z - modularMatrixFun Yu z
  let xstar := (Finset.univ.exists_min_image FY Finset.univ_nonempty).choose
  let Xtilde_next := thetaInv xstar
  let xnext := by
    classical
    exact if Xtilde_next ∈ rowAntitoneBinMat n m then thetaMap Xtilde_next
      else roundMatrix F Xtilde_next
  (hmin.choose, σu, Xtilde_next, Yu, xnext)

/-- **Existence of DCA-LS trajectories**: for `0 < n, 0 < m`, `0 ≤ ε_x`, normalized submodular
`G, H`, `F = G - H`, and any starting point `x0`, a sequence satisfying `IsDCALocalSearchSeq`
exists. -/
theorem exists_isDCALocalSearchSeq {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    {G H : (Fin n → Fin (m + 1)) → ℝ} (hG0 : G 0 = 0) (hH0 : H 0 = 0)
    (hGsub : IsSubmodularOn Set.univ G) (hHsub : IsSubmodularOn Set.univ H)
    {ε_x : ℝ} (hεx : 0 ≤ ε_x) (x0 : Fin n → Fin (m + 1)) :
    ∃ x xbar σ Xtilde Y,
      x 0 = x0 ∧ IsDCALocalSearchSeq (fun z ↦ G z - H z) G H ε_x x xbar σ Xtilde Y := by
  let F := fun z ↦ G z - H z
  let x : ℕ → Fin n → Fin (m + 1) :=
    Nat.rec x0 fun _ u ↦ (dcaLocalSearchStep hn hm G H u).2.2.2.2
  let xbar : ℕ → Fin n → Fin (m + 1) := fun t ↦ (dcaLocalSearchStep hn hm G H (x t)).1
  let σ : ℕ → Equiv.Perm (Fin (n * m)) := fun t ↦ (dcaLocalSearchStep hn hm G H (x t)).2.1
  let Xtilde : ℕ → Matrix (Fin n) (Fin m) ℝ := fun t ↦
    match t with | 0 => 0 | k + 1 => (dcaLocalSearchStep hn hm G H (x k)).2.2.1
  let Y : ℕ → Matrix (Fin n) (Fin m) ℝ := fun t ↦ (dcaLocalSearchStep hn hm G H (x t)).2.2.2.1
  refine ⟨x, xbar, σ, Xtilde, Y, rfl, fun t ↦ ?_⟩
  have hnb := latticeNeighbors_nonempty hn hm (x t)
  have hmin_nb := ((latticeNeighbors (x t)).exists_min_image F hnb).choose_spec
  have hσ_spec := (exists_common_rowStable_perm_of_neighbor hmin_nb.1).choose_spec
  have hx_mem : thetaInv (x t) ∈ rowAntitoneMat n m :=
    rowAntitoneUnitMat_subset_rowAntitoneMat n m
      (rowAntitoneBinMat_subset_rowAntitoneUnitMat n m (thetaInv_mem_rowAntitoneBinMat _))
  have hY_sub := prop_LE_subgradient hH0 hHsub hx_mem hσ_spec.1 hσ_spec.2.2.1
  let FY := fun z ↦ G z - modularMatrixFun (Y t) z
  let xstar := (Finset.univ.exists_min_image FY Finset.univ_nonempty).choose
  have hxstar_min : ∀ z, FY xstar ≤ FY z + ε_x := fun z ↦ by
    linarith [(Finset.univ.exists_min_image FY Finset.univ_nonempty).choose_spec.2
      z (Finset.mem_univ z)]
  have hXt_mem : Xtilde (t + 1) ∈ rowAntitoneUnitMat n m :=
    rowAntitoneBinMat_subset_rowAntitoneUnitMat n m (thetaInv_mem_rowAntitoneBinMat _)
  exact ⟨hmin_nb, ⟨hσ_spec.1, hσ_spec.2.1⟩, ⟨rfl, hY_sub⟩,
    ⟨hXt_mem, (subproblem_eps_min_to_discrete hG0 hGsub (Y t) (ε_x := ε_x)).2 xstar hxstar_min⟩,
    rfl⟩

/-- **Nontrivial `n = 2, m = 1` DS witness**: `G` and `H` are normalized submodular, `F = G - H`
is non-submodular, and DCA-LS starting from `x 0 = (1, 1)` executes a strictly decreasing step
`F(x 1) = -2 < 1 = F(x 0)` and terminates at the exact local minimum `x 1 = (1, 0)`. -/
theorem nontrivial_dcaLocalSearch_witness :
    let G : (Fin 2 → Fin 2) → ℝ := fun z ↦ if z = 0 then 0 else 1
    let H : (Fin 2 → Fin 2) → ℝ := fun z ↦
      if z 0 = 1 ∧ z 1 = 0 then 3 else if z 0 = 0 ∧ z 1 = 1 then 2 else 0
    let F : (Fin 2 → Fin 2) → ℝ := fun z ↦ G z - H z
    let e10 : Fin 2 → Fin 2 := fun i ↦ if i = 0 then 1 else 0
    let e11 : Fin 2 → Fin 2 := fun _ ↦ 1
    let x : ℕ → Fin 2 → Fin 2 := fun t ↦ if t = 0 then e11 else e10
    let xbar : ℕ → Fin 2 → Fin 2 := fun t ↦ if t = 0 then e10 else 0
    let σ : ℕ → Equiv.Perm (Fin (2 * 1)) := fun _ ↦ Equiv.refl _
    let Xtilde : ℕ → Matrix (Fin 2) (Fin 1) ℝ := fun _ ↦ thetaInv e10
    let Y : ℕ → Matrix (Fin 2) (Fin 1) ℝ := fun _ ↦ bachSubgrad H (Equiv.refl _)
    G 0 = 0 ∧ H 0 = 0 ∧ IsSubmodularOn Set.univ G ∧ IsSubmodularOn Set.univ H ∧
      ¬ IsSubmodularOn Set.univ F ∧ IsDCALocalSearchSeq F G H 0 x xbar σ Xtilde Y ∧
      F (x 1) < F (x 0) ∧ IsEpsLocalMin F 0 (x 1) := by
  intro G H F e10 e11 x xbar σ Xtilde Y
  let e01 : Fin 2 → Fin 2 := fun i ↦ if i = 0 then 0 else 1
  have f2 : ∀ a : Fin 2, a = 0 ∨ a = 1 := fun a ↦ by
    rcases Nat.eq_zero_or_pos a.1 with h | h
    · exact Or.inl (Fin.ext h)
    · exact Or.inr (Fin.ext (by have := a.isLt; omega))
  have fz : ∀ z : Fin 2 → Fin 2, z = 0 ∨ z = e10 ∨ z = e01 ∨ z = e11 := fun z ↦ by
    rcases f2 (z 0) with h0 | h0 <;> rcases f2 (z 1) with h1 | h1
    · exact Or.inl (by ext i; fin_cases i <;> simp [h0, h1])
    · exact Or.inr (Or.inr (Or.inl (by ext i; fin_cases i <;> simp [h0, h1, e01])))
    · exact Or.inr (Or.inl (by ext i; fin_cases i <;> simp [h0, h1, e10]))
    · exact Or.inr (Or.inr (Or.inr (by ext i; fin_cases i <;> simp [h0, h1, e11])))
  have he01 : e01 ≠ 0 := fun h ↦ absurd (congrFun h 1) (by simp [e01])
  have he10 : e10 ≠ 0 := fun h ↦ absurd (congrFun h 0) (by simp [e10])
  have he11 : e11 ≠ 0 := fun h ↦ absurd (congrFun h 0) (by simp [e11])
  have hG0 : G 0 = 0 := by simp [G]
  have hH0 : H 0 = 0 := by simp [H]
  have hGvals : G 0 = 0 ∧ G e10 = 1 ∧ G e01 = 1 ∧ G e11 = 1 := by
    simp [G, he10, he01, he11]
  have hHvals : H 0 = 0 ∧ H e10 = 3 ∧ H e01 = 2 ∧ H e11 = 0 := by
    simp [H, e10, e01, e11]
  have hFvals : F 0 = 0 ∧ F e10 = -2 ∧ F e01 = -1 ∧ F e11 = 1 := by
    simp only [F, hGvals.1, hGvals.2.1, hGvals.2.2.1, hGvals.2.2.2,
      hHvals.1, hHvals.2.1, hHvals.2.2.1, hHvals.2.2.2]; norm_num
  have hGsub : IsSubmodularOn Set.univ G := fun u _ v _ ↦ by
    by_cases hu : u = 0
    · have hs : u ⊔ v = v := by ext i; simp [hu]
      have hi : u ⊓ v = 0 := by ext i; simp [hu]
      rw [hs, hi, hu, add_comm]
    · by_cases hv : v = 0
      · have hs : u ⊔ v = u := by ext i; simp [hv]
        have hi : u ⊓ v = 0 := by ext i; simp [hv]
        rw [hs, hi, hv, add_comm]
      · have hs : u ⊔ v ≠ 0 := fun h ↦ hu (by
          ext i; have h0 := congrFun h i
          simp only [Pi.sup_apply, Pi.zero_apply, max_eq_iff] at h0
          rcases h0 with ⟨h0, _⟩ | ⟨h0, hle⟩
          · exact congrArg Fin.val h0
          · exact congrArg Fin.val (le_antisymm (hle.trans_eq h0) (Fin.zero_le _)))
        dsimp only [G]; simp only [hu, hv, hs, ↓reduceIte]; split_ifs <;> norm_num
  have hHsub : IsSubmodularOn Set.univ H := fun u _ v _ ↦ by
    by_cases huv : u ≤ v
    · rw [sup_of_le_right huv, inf_of_le_left huv, add_comm]
    · by_cases hvu : v ≤ u
      · rw [sup_of_le_left hvu, inf_of_le_right hvu, add_comm]
      · have hincomp : ∀ a b : Fin 2 → Fin 2, ¬ a ≤ b → ∃ i : Fin 2, b i < a i := fun a b h ↦ by
          by_contra hall; push Not at hall; exact h hall
        obtain ⟨i, hi⟩ := hincomp u v huv; obtain ⟨j, hj⟩ := hincomp v u hvu
        have hval01 : ∀ a b : Fin 2, a < b → a = 0 ∧ b = 1 := fun a b h ↦
          ⟨Fin.ext (by have := b.isLt; omega), Fin.ext (by have := b.isLt; omega)⟩
        rcases f2 i with rfl | rfl <;> rcases f2 j with rfl | rfl
        · exact absurd (lt_trans hi hj) (lt_irrefl _)
        · obtain ⟨hv0, hu0⟩ := hval01 (v 0) (u 0) hi
          obtain ⟨hu1, hv1⟩ := hval01 (u 1) (v 1) hj
          simp [H, Pi.sup_apply, Pi.inf_apply, hu0, hu1, hv0, hv1]; norm_num
        · obtain ⟨hv1, hu1⟩ := hval01 (v 1) (u 1) hi
          obtain ⟨hu0, hv0⟩ := hval01 (u 0) (v 0) hj
          simp [H, Pi.sup_apply, Pi.inf_apply, hu0, hu1, hv0, hv1]; norm_num
        · exact absurd (lt_trans hi hj) (lt_irrefl _)
  have hF_nonsub : ¬ IsSubmodularOn Set.univ F := fun hsub ↦ by
    have h := hsub e10 (Set.mem_univ _) e01 (Set.mem_univ _)
    have hsup : e10 ⊔ e01 = e11 := by ext i; fin_cases i <;> simp [e10, e01, e11]
    have hinf : e10 ⊓ e01 = 0 := by ext i; fin_cases i <;> simp [e10, e01]
    rw [hsup, hinf] at h; linarith [hFvals]
  have h00 : matIdx (n := 2) (m := 1) 0 = (0, 0) := by decide
  have h10 : matIdx (n := 2) (m := 1) 1 = (1, 0) := by decide
  have hperm10 : IsNonIncreasingPerm (thetaInv e10) (Equiv.refl (Fin (2 * 1))) :=
    fun r₁ r₂ hr ↦ by
      fin_cases r₁ <;> fin_cases r₂ <;> simp [matFlat_def, h00, h10, thetaInv_apply, e10] at hr ⊢
  have hperm11 : IsNonIncreasingPerm (thetaInv e11) (Equiv.refl (Fin (2 * 1))) :=
    fun r₁ r₂ hr ↦ by
      fin_cases r₁ <;> fin_cases r₂ <;> simp [matFlat_def, h00, h10, thetaInv_apply, e11] at hr ⊢
  have hperm00 : IsNonIncreasingPerm (thetaInv (0 : Fin 2 → Fin 2))
      (Equiv.refl (Fin (2 * 1))) := fun r₁ r₂ hr ↦ by
    fin_cases r₁ <;> fin_cases r₂ <;> simp [matFlat_def, h00, h10, thetaInv_apply] at hr ⊢
  have hc1 : chainVec (Equiv.refl (Fin (2 * 1))) (0 : Fin 2).succ = e10 := by
    ext i; rw [chainVec_succ_val, Fin.castSucc_zero, chainVec_zero]
    fin_cases i <;> simp [h00, e10]
  have hc2 : chainVec (Equiv.refl (Fin (2 * 1))) (1 : Fin 2).succ = e11 := by
    have : (1 : Fin 2).succ = Fin.last (2 * 1) := rfl
    rw [this, chainVec_last]; ext i; fin_cases i <;> simp [e11]
  have idx0 : (Equiv.refl (Fin (2 * 1))).symm (finProdFinEquiv ((0 : Fin 2), (0 : Fin 1))) = 0 :=
    by decide
  have idx1 : (Equiv.refl (Fin (2 * 1))).symm (finProdFinEquiv ((1 : Fin 2), (0 : Fin 1))) = 1 :=
    by decide
  have hY0 : bachSubgrad H (Equiv.refl (Fin (2 * 1))) 0 0 = 3 := by
    rw [bachSubgrad_def, idx0, Fin.castSucc_zero, chainVec_zero, hc1]
    exact by simp [hH0, hHvals.2.1]
  have hY1 : bachSubgrad H (Equiv.refl (Fin (2 * 1))) 1 0 = -3 := by
    rw [bachSubgrad_def, idx1, show (1 : Fin 2).castSucc = (0 : Fin 2).succ from rfl, hc1, hc2]
    linarith [hHvals]
  have hmod : ∀ z : Fin 2 → Fin 2, modularMatrixFun (bachSubgrad H (Equiv.refl (Fin 2))) z =
      (if (0 : ℕ) < (z 0 : ℕ) then (3 : ℝ) else 0) +
        (if (0 : ℕ) < (z 1 : ℕ) then (-3 : ℝ) else 0) := fun z ↦ by
    simp [modularMatrixFun_def, Fin.sum_univ_two, hY0, hY1]
  have hm0 : modularMatrixFun (bachSubgrad H (Equiv.refl (Fin 2))) 0 = 0 := by
    rw [hmod]; simp
  have hm10 : modularMatrixFun (bachSubgrad H (Equiv.refl (Fin 2))) e10 = 3 := by
    rw [hmod]; simp [e10]
  have hm01 : modularMatrixFun (bachSubgrad H (Equiv.refl (Fin 2))) e01 = -3 := by
    rw [hmod]; simp [e01]
  have hm11 : modularMatrixFun (bachSubgrad H (Equiv.refl (Fin 2))) e11 = 0 := by
    rw [hmod]; simp [e11]
  have hmin_sub : ∀ z : Fin 2 → Fin 2,
      (G e10 - modularMatrixFun (bachSubgrad H (Equiv.refl (Fin (2 * 1)))) e10) ≤
        (G z - modularMatrixFun (bachSubgrad H (Equiv.refl (Fin (2 * 1)))) z) + 0 := fun z ↦ by
    rcases fz z with rfl | rfl | rfl | rfl <;>
      linarith [hGvals, hm0, hm10, hm01, hm11]
  have hXt_min := (subproblem_eps_min_to_discrete hG0 hGsub
    (bachSubgrad H (Equiv.refl (Fin (2 * 1)))) (ε_x := 0)).2 e10 hmin_sub
  have hls : IsDCALocalSearchSeq F G H 0 x xbar σ Xtilde Y := fun t ↦ by
    have hxbar_spec : xbar t ∈ latticeNeighbors (x t) ∧
        ∀ z ∈ latticeNeighbors (x t), F (xbar t) ≤ F z := by
      rcases eq_or_ne t 0 with rfl | ht
      · refine ⟨(mem_latticeNeighbors_iff _ _).2 ⟨1, fun k hk ↦ by
            fin_cases k <;> simp_all [x, xbar, e10, e11], Or.inr (by simp [x, xbar, e10, e11])⟩,
          fun z _ ↦ ?_⟩
        rcases fz z with rfl | rfl | rfl | rfl <;>
          simp only [xbar, ↓reduceIte] <;> linarith [hFvals]
      · refine ⟨(mem_latticeNeighbors_iff _ _).2 ⟨0, fun k hk ↦ by
            fin_cases k <;> simp_all [x, xbar, e10], Or.inr (by simp [x, xbar, ht, e10])⟩,
          fun z hz ↦ ?_⟩
        obtain ⟨i, hother, hstep⟩ := (mem_latticeNeighbors_iff _ _).1 hz
        rcases fz z with rfl | rfl | rfl | rfl
        · simp only [xbar, ht, ↓reduceIte]; linarith [hFvals]
        · have hi0 := hstep
          rcases hi0 with h1 | h1 <;>
            · simp only [x, ht, ↓reduceIte, e10] at h1
              fin_cases i <;> simp at h1
        · have hcon := hother (if i = 0 then 1 else 0) (by fin_cases i <;> decide)
          simp only [x, ht, ↓reduceIte, e10, e01] at hcon
          fin_cases i <;> simp at hcon
        · simp only [xbar, ht, ↓reduceIte]; linarith [hFvals]
    have hperm_spec : IsNonIncreasingPerm (thetaInv (x t)) (σ t) ∧
        IsNonIncreasingPerm (thetaInv (xbar t)) (σ t) := by
      rcases eq_or_ne t 0 with rfl | ht
      · exact ⟨hperm11, hperm10⟩
      · simpa [x, xbar, ht] using ⟨hperm10, hperm00⟩
    have hXt_mem : Xtilde (t + 1) ∈ rowAntitoneUnitMat 2 1 :=
      rowAntitoneBinMat_subset_rowAntitoneUnitMat 2 1 (thetaInv_mem_rowAntitoneBinMat _)
    refine ⟨hxbar_spec, hperm_spec, ⟨rfl, prop_LE_subgradient hH0 hHsub
      ((mem_rowAntitoneMat_iff _).2 (isRowAntitone_fin_one _))
      hperm_spec.1 (isRowStablePerm_fin_one _)⟩, ⟨hXt_mem, hXt_min⟩, ?_⟩
    classical simp [x, Xtilde, thetaInv_mem_rowAntitoneBinMat e10, thetaMap_thetaInv]
  have hdec : F (x 1) < F (x 0) := by simp only [x, one_ne_zero, ↓reduceIte]; linarith [hFvals]
  have hloc : IsEpsLocalMin F 0 (x 1) := fun z _ ↦ by
    rcases fz z with rfl | rfl | rfl | rfl <;>
      simp only [x, one_ne_zero, ↓reduceIte, add_zero] <;> linarith [hFvals]
  exact ⟨hG0, hH0, hGsub, hHsub, hF_nonsub, hls, hdec, hloc⟩

end ExistenceAndNonVacuity

end Papers.arxiv_2506_07952
