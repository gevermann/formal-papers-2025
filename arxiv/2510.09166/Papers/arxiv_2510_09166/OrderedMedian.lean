module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Víctor Blanco, Diego Laborda, Miguel
   Martínez-Antón, "On the Strength of Linear Relaxations in Ordered Optimization",
   arXiv:2510.09166 (v1), https://arxiv.org/abs/2510.09166. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.DoublyStochasticMatrix
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Data.Finset.Max
public import Mathlib.Geometry.Convex.Cone.Pointed
public import Mathlib.Order.Monotone.Monovary
public import Mathlib.Topology.MetricSpace.Pseudo.Defs

import Mathlib.Algebra.Order.Rearrangement
import Mathlib.Analysis.Convex.Birkhoff
import Mathlib.Analysis.Convex.Combination
import Mathlib.Order.Interval.Finset.Fin

/-!
# Ordered Median Operator, Convexity, and Discrete `p`-DOMP Foundations

This module formalizes under standard Lean axioms the foundational objects and convexity theory
for the discrete `p`-ordered median problem (`p`-DOMP) from V. Blanco, D. Laborda, and
M. Martínez-Antón, *On the Strength of Linear Relaxations in Ordered Optimization*
(`arXiv:2510.09166v1`):

## Main declarations

- **Non-increasing sorting**: `IsSortingPerm`, `sortDescPerm`, `sortedDescVec`, uniqueness of
  non-increasing rearrangements, monotonicity, positive scaling, and extrema.
- **Ordered median operator on vectors**: `orderedMedianVec` (Equation `eq:om`), linearity in
  weights, positive homogeneity, monotonicity for nonnegative weights, and permutation invariance.
- **Partial largest-sum decomposition**: `thetaSum` (`θ_r`) and `deltaWeight` (`Δ_r`),
  summation-by-parts decomposition `orderedMedianVec_eq_sum_deltaWeight_thetaSum`, subset-maximum
  characterization `thetaSum_eq_sup'_finset_card`, and convexity `convexOn_thetaSum`.
- **Variational & Birkhoff theory**: `sum_mul_comp_perm_le_orderedMedianVec`,
  variational supremum `orderedMedianVec_eq_sup'_perm` (Equation `eq:convexom`), doubly-stochastic
  weights `permWeight`, Birkhoff extremality `permWeight_eq_of_forall_perm_maximizer`, and the
  equivalence of convexity/subadditivity with non-increasing weights
  (`orderedMedianVec_convexOn_iff_antitone`, `orderedMedianVec_subadditive_iff_antitone`,
  `orderedMedianVec_convexOn_nonneg_iff_antitone`).
- **Discrete `p`-DOMP and canonical weight families**: `pointDistMatrix`, `closestDist`,
  `orderedMedian`, `IsDompOptimal` (Equation `eq:domp`), `exists_isDompOptimal`,
  basis vectors `lambdaBasis` with conic/convex hull characterizations, and canonical families
  `medianWeights`, `centerWeights`, `kSumWeights`, `centdianWeights`.
-/

@[expose] public section

namespace Papers.arxiv_2510_09166

/-! ### Non-increasing sorting and sorting permutations -/

section Sorting

/-- A permutation `σ` of `Fin m` is a sorting permutation for `d : Fin m → ℝ` when `d ∘ σ` is
non-increasing (`Antitone`). -/
def IsSortingPerm {m : ℕ} (d : Fin m → ℝ) (σ : Equiv.Perm (Fin m)) : Prop :=
  Antitone (d ∘ σ)

lemma isSortingPerm_def {m : ℕ} (d : Fin m → ℝ) (σ : Equiv.Perm (Fin m)) :
    IsSortingPerm d σ ↔ Antitone (d ∘ σ) := Iff.rfl

@[simp, grind =]
lemma isSortingPerm_iff {m : ℕ} (d : Fin m → ℝ) (σ : Equiv.Perm (Fin m)) :
    IsSortingPerm d σ ↔ ∀ ⦃i j : Fin m⦄, i ≤ j → d (σ j) ≤ d (σ i) := Iff.rfl

lemma IsSortingPerm.antitone {m : ℕ} {d : Fin m → ℝ} {σ : Equiv.Perm (Fin m)}
    (h : IsSortingPerm d σ) : Antitone (d ∘ σ) := h

/-- Canonical sorting permutation placing `d : Fin m → ℝ` in non-increasing order. -/
noncomputable def sortDescPerm {m : ℕ} (d : Fin m → ℝ) : Equiv.Perm (Fin m) :=
  Tuple.sortDesc d

lemma sortDescPerm_def {m : ℕ} (d : Fin m → ℝ) :
    sortDescPerm d = Tuple.sortDesc d := rfl

lemma isSortingPerm_sortDescPerm {m : ℕ} (d : Fin m → ℝ) :
    IsSortingPerm d (sortDescPerm d) :=
  Tuple.antitone_sortDesc d

/-- Every vector `d : Fin m → ℝ` admits a sorting permutation. -/
theorem exists_isSortingPerm {m : ℕ} (d : Fin m → ℝ) :
    ∃ σ : Equiv.Perm (Fin m), IsSortingPerm d σ :=
  ⟨sortDescPerm d, isSortingPerm_sortDescPerm d⟩

/-- The vector `d : Fin m → ℝ` sorted in non-increasing order. -/
noncomputable def sortedDescVec {m : ℕ} (d : Fin m → ℝ) : Fin m → ℝ :=
  d ∘ sortDescPerm d

lemma sortedDescVec_def {m : ℕ} (d : Fin m → ℝ) :
    sortedDescVec d = d ∘ sortDescPerm d := rfl

@[grind =]
lemma sortedDescVec_apply {m : ℕ} (d : Fin m → ℝ) (r : Fin m) :
    sortedDescVec d r = d (sortDescPerm d r) := rfl

/-- The canonical sorted vector `sortedDescVec d` is non-increasing. -/
theorem antitone_sortedDescVec {m : ℕ} (d : Fin m → ℝ) :
    Antitone (sortedDescVec d) :=
  Tuple.antitone_sortDesc d

/-- Any sorting permutation yields the same sorted value vector as `sortedDescVec d`. -/
theorem sortedDescVec_eq_comp_of_isSortingPerm {m : ℕ} {d : Fin m → ℝ}
    {σ : Equiv.Perm (Fin m)} (hσ : IsSortingPerm d σ) :
    sortedDescVec d = d ∘ σ :=
  Tuple.unique_antitone (antitone_sortedDescVec d) hσ.antitone

@[simp, grind =]
lemma sortedDescVec_comp_perm {m : ℕ} (d : Fin m → ℝ) (σ : Equiv.Perm (Fin m)) :
    sortedDescVec (d ∘ σ) = sortedDescVec d :=
  Tuple.comp_perm_comp_sortDesc_eq_comp_sortDesc

lemma sortedDescVec_eq_self_of_antitone {m : ℕ} {d : Fin m → ℝ} (hd : Antitone d) :
    sortedDescVec d = d :=
  sortedDescVec_eq_comp_of_isSortingPerm (σ := Equiv.refl _) hd

@[simp]
lemma sortedDescVec_const (m : ℕ) (c : ℝ) :
    sortedDescVec (fun _ : Fin m ↦ c) = fun _ ↦ c :=
  sortedDescVec_eq_self_of_antitone fun _ _ _ ↦ le_rfl

lemma sortedDescVec_smul {m : ℕ} {c : ℝ} (hc : 0 ≤ c) (d : Fin m → ℝ) :
    sortedDescVec (c • d) = c • sortedDescVec d :=
  sortedDescVec_eq_comp_of_isSortingPerm fun _ _ hij ↦
    mul_le_mul_of_nonneg_left (antitone_sortedDescVec d hij) hc

/-- Non-increasing sorting is monotone in each coordinate of the input vector. -/
theorem sortedDescVec_mono {m : ℕ} {d d' : Fin m → ℝ}
    (h : ∀ i : Fin m, d i ≤ d' i) (r : Fin m) :
    sortedDescVec d r ≤ sortedDescVec d' r := by
  classical
  set a : ℝ := sortedDescVec d r
  have hr : (r : ℕ) < (Finset.univ.filter fun i : Fin m ↦ a ≤ sortedDescVec d i).card :=
    (Tuple.lt_card_ge_iff_apply_ge_of_antitone (antitone_sortedDescVec d)).2 le_rfl
  have hcard1 : (Finset.univ.filter fun i : Fin m ↦ a ≤ sortedDescVec d i).card =
      (Finset.univ.filter fun i : Fin m ↦ a ≤ d i).card := by
    refine Finset.card_bij (fun i _ ↦ sortDescPerm d i) (fun i hi ↦ ?_)
      (fun _ _ _ _ hEq ↦ (sortDescPerm d).injective hEq) (fun j hj ↦ ⟨(sortDescPerm d).symm j, ?_,
        by simp⟩)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      simpa [sortedDescVec_apply] using hi
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      simpa [sortedDescVec_apply] using hj
  have hcard12 : (Finset.univ.filter fun i : Fin m ↦ a ≤ d i).card ≤
      (Finset.univ.filter fun i : Fin m ↦ a ≤ d' i).card := by
    refine Finset.card_le_card fun i hi ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact hi.trans (h i)
  have hcard2 : (Finset.univ.filter fun i : Fin m ↦ a ≤ d' i).card =
      (Finset.univ.filter fun i : Fin m ↦ a ≤ sortedDescVec d' i).card := by
    refine Finset.card_bij (fun i _ ↦ (sortDescPerm d').symm i) (fun i hi ↦ ?_)
      (fun _ _ _ _ hEq ↦ (sortDescPerm d').symm.injective hEq)
      (fun ℓ hℓ ↦ ⟨sortDescPerm d' ℓ, ?_, by simp⟩)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      simpa [sortedDescVec_apply] using hi
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hℓ ⊢
      simpa [sortedDescVec_apply] using hℓ
  exact (Tuple.lt_card_ge_iff_apply_ge_of_antitone (antitone_sortedDescVec d')).1 (by omega)

@[simp, grind =]
lemma sum_sortedDescVec {m : ℕ} (d : Fin m → ℝ) :
    ∑ r : Fin m, sortedDescVec d r = ∑ i : Fin m, d i := by
  simpa [sortedDescVec_def] using Equiv.sum_comp (sortDescPerm d) d

/-- The leading entry of `sortedDescVec d` equals the maximum entry of `d`. -/
theorem sortedDescVec_zero_eq_sup' {m : ℕ} [NeZero m] (d : Fin m → ℝ) :
    sortedDescVec d 0 = Finset.univ.sup' Finset.univ_nonempty d := by
  refine le_antisymm (Finset.le_sup' d (Finset.mem_univ _)) (Finset.sup'_le _ _ fun i _ ↦ ?_)
  simpa [sortedDescVec_apply] using antitone_sortedDescVec d (Fin.zero_le ((sortDescPerm d).symm i))

/-- The last entry of `sortedDescVec d` equals the minimum entry of `d`. -/
theorem sortedDescVec_last_eq_inf' {m : ℕ} [NeZero m] (d : Fin m → ℝ) :
    sortedDescVec d ⟨m - 1, Nat.sub_lt (NeZero.pos m) one_pos⟩ =
      Finset.univ.inf' Finset.univ_nonempty d := by
  refine le_antisymm (Finset.le_inf' _ _ fun i _ ↦ ?_) (Finset.inf'_le d (Finset.mem_univ _))
  have hle : (sortDescPerm d).symm i ≤ ⟨m - 1, Nat.sub_lt (NeZero.pos m) one_pos⟩ :=
    Nat.le_sub_one_of_lt ((sortDescPerm d).symm i).isLt
  simpa [sortedDescVec_apply] using antitone_sortedDescVec d hle

end Sorting

/-! ### Ordered median operator on vectors -/

section OrderedMedianVec

/-- The ordered median operator `\mathrm{OM}_{\lambda}(d) = \sum_r \lambda_r d_{\sigma(r)}` on a
cost vector `d : Fin m → ℝ` with weight vector `lam : Fin m → ℝ`. -/
noncomputable def orderedMedianVec {m : ℕ} (lam d : Fin m → ℝ) : ℝ :=
  ∑ r : Fin m, lam r * sortedDescVec d r

lemma orderedMedianVec_def {m : ℕ} (lam d : Fin m → ℝ) :
    orderedMedianVec lam d = ∑ r : Fin m, lam r * sortedDescVec d r := rfl

/-- Any sorting permutation computes `orderedMedianVec lam d` as
`\sum_r \lambda_r d_{\sigma(r)}`. -/
theorem orderedMedianVec_eq_sum_of_isSortingPerm {m : ℕ} (lam d : Fin m → ℝ)
    {σ : Equiv.Perm (Fin m)} (hσ : IsSortingPerm d σ) :
    orderedMedianVec lam d = ∑ r : Fin m, lam r * d (σ r) := by
  rw [orderedMedianVec_def, sortedDescVec_eq_comp_of_isSortingPerm hσ]
  rfl

@[simp, grind =]
lemma orderedMedianVec_comp_perm {m : ℕ} (lam d : Fin m → ℝ) (σ : Equiv.Perm (Fin m)) :
    orderedMedianVec lam (d ∘ σ) = orderedMedianVec lam d := by
  rw [orderedMedianVec_def, sortedDescVec_comp_perm, ← orderedMedianVec_def]

lemma orderedMedianVec_eq_sum_of_antitone {m : ℕ} (lam : Fin m → ℝ) {d : Fin m → ℝ}
    (hd : Antitone d) :
    orderedMedianVec lam d = ∑ r : Fin m, lam r * d r := by
  rw [orderedMedianVec_def, sortedDescVec_eq_self_of_antitone hd]

@[simp]
lemma orderedMedianVec_zero_right {m : ℕ} (lam : Fin m → ℝ) :
    orderedMedianVec lam 0 = 0 := by
  have hconst : (0 : Fin m → ℝ) = fun _ ↦ 0 := rfl
  simp [orderedMedianVec_def, hconst]

@[simp]
lemma orderedMedianVec_zero_left {m : ℕ} (d : Fin m → ℝ) :
    orderedMedianVec 0 d = 0 := by
  simp [orderedMedianVec_def]

lemma orderedMedianVec_add_left {m : ℕ} (lam mu d : Fin m → ℝ) :
    orderedMedianVec (lam + mu) d = orderedMedianVec lam d + orderedMedianVec mu d := by
  simp [orderedMedianVec_def, add_mul, Finset.sum_add_distrib]

lemma orderedMedianVec_smul_left {m : ℕ} (c : ℝ) (lam d : Fin m → ℝ) :
    orderedMedianVec (c • lam) d = c * orderedMedianVec lam d := by
  simp [orderedMedianVec_def, Finset.mul_sum, mul_assoc]

/-- Positive homogeneity of `orderedMedianVec` in the cost vector. -/
theorem orderedMedianVec_smul_right {m : ℕ} (lam : Fin m → ℝ) {c : ℝ} (hc : 0 ≤ c)
    (d : Fin m → ℝ) :
    orderedMedianVec lam (c • d) = c * orderedMedianVec lam d := by
  rw [orderedMedianVec_def, sortedDescVec_smul hc d, orderedMedianVec_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  simp [Pi.smul_apply, smul_eq_mul, mul_left_comm]

/-- Monotonicity of `orderedMedianVec` in the cost vector under nonnegative weights. -/
theorem orderedMedianVec_mono_right {m : ℕ} {lam d d' : Fin m → ℝ}
    (hlam : ∀ r : Fin m, 0 ≤ lam r) (hd : ∀ i : Fin m, d i ≤ d' i) :
    orderedMedianVec lam d ≤ orderedMedianVec lam d' :=
  Finset.sum_le_sum fun r _ ↦ mul_le_mul_of_nonneg_left (sortedDescVec_mono hd r) (hlam r)

lemma orderedMedianVec_nonneg {m : ℕ} {lam d : Fin m → ℝ}
    (hlam : ∀ r : Fin m, 0 ≤ lam r) (hd : ∀ i : Fin m, 0 ≤ d i) :
    0 ≤ orderedMedianVec lam d := by
  have h0 : orderedMedianVec lam 0 ≤ orderedMedianVec lam d := orderedMedianVec_mono_right hlam hd
  simpa using h0

end OrderedMedianVec

/-! ### Partial largest sums and summation-by-parts decomposition -/

section ThetaSum

/-- Partial sum `\theta_r(d) = \sum_{\ell \le r} d_{\sigma(\ell)}` of the `(r + 1)` largest
entries of `d : Fin m → ℝ`. -/
noncomputable def thetaSum {m : ℕ} (r : Fin m) (d : Fin m → ℝ) : ℝ :=
  ∑ ℓ : Fin m, if ℓ ≤ r then sortedDescVec d ℓ else 0

lemma thetaSum_def {m : ℕ} (r : Fin m) (d : Fin m → ℝ) :
    thetaSum r d = ∑ ℓ : Fin m, if ℓ ≤ r then sortedDescVec d ℓ else 0 := rfl

@[grind =]
lemma thetaSum_apply {m : ℕ} (r : Fin m) (d : Fin m → ℝ) :
    thetaSum r d = ∑ ℓ ∈ Finset.Iic r, sortedDescVec d ℓ := by
  rw [thetaSum_def, ← Finset.sum_filter]
  congr 1
  ext ℓ
  simp

@[simp, grind =]
lemma thetaSum_comp_perm {m : ℕ} (r : Fin m) (d : Fin m → ℝ) (σ : Equiv.Perm (Fin m)) :
    thetaSum r (d ∘ σ) = thetaSum r d := by
  rw [thetaSum_def, sortedDescVec_comp_perm, ← thetaSum_def]

lemma thetaSum_eq_sum_of_isSortingPerm {m : ℕ} (r : Fin m) (d : Fin m → ℝ)
    {σ : Equiv.Perm (Fin m)} (hσ : IsSortingPerm d σ) :
    thetaSum r d = ∑ ℓ : Fin m, if ℓ ≤ r then d (σ ℓ) else 0 := by
  rw [thetaSum_def, sortedDescVec_eq_comp_of_isSortingPerm hσ]
  rfl

lemma thetaSum_smul {m : ℕ} (r : Fin m) {c : ℝ} (hc : 0 ≤ c) (d : Fin m → ℝ) :
    thetaSum r (c • d) = c * thetaSum r d := by
  rw [thetaSum_def, sortedDescVec_smul hc d, thetaSum_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  split_ifs <;> simp [smul_eq_mul]

lemma thetaSum_last {m : ℕ} [NeZero m] (d : Fin m → ℝ) :
    thetaSum ⟨m - 1, Nat.sub_lt (NeZero.pos m) one_pos⟩ d = ∑ i : Fin m, d i := by
  have hfull : Finset.Iic (⟨m - 1, Nat.sub_lt (NeZero.pos m) one_pos⟩ : Fin m) = Finset.univ := by
    ext ℓ
    simp only [Finset.mem_Iic, Finset.mem_univ, iff_true]
    exact Nat.le_sub_one_of_lt ℓ.isLt
  rw [thetaSum_apply, hfull, sum_sortedDescVec]

/-- Forward difference weights `\Delta_r = \lambda_r - \lambda_{r+1}` for `r + 1 < m` and
`\Delta_{m-1} = \lambda_{m-1}`. -/
def deltaWeight {m : ℕ} (lam : Fin m → ℝ) (r : Fin m) : ℝ :=
  if h : (r : ℕ) + 1 < m then lam r - lam ⟨(r : ℕ) + 1, h⟩ else lam r

lemma deltaWeight_def {m : ℕ} (lam : Fin m → ℝ) (r : Fin m) :
    deltaWeight lam r =
      if h : (r : ℕ) + 1 < m then lam r - lam ⟨(r : ℕ) + 1, h⟩ else lam r := rfl

lemma deltaWeight_of_lt {m : ℕ} (lam : Fin m → ℝ) {r : Fin m} (h : (r : ℕ) + 1 < m) :
    deltaWeight lam r = lam r - lam ⟨(r : ℕ) + 1, h⟩ :=
  dite_eq_left h

lemma deltaWeight_last {m : ℕ} [NeZero m] (lam : Fin m → ℝ) :
    deltaWeight lam ⟨m - 1, Nat.sub_lt (NeZero.pos m) one_pos⟩ =
      lam ⟨m - 1, Nat.sub_lt (NeZero.pos m) one_pos⟩ := by
  have hm_pos : 0 < m := NeZero.pos m
  refine dite_eq_right (fun hm ↦ ?_)
  dsimp at hm
  omega

private lemma sum_ite_le_deltaWeight_aux (m k : ℕ) (lam : Fin m → ℝ) :
    ∀ (d : ℕ) (hd : d < m), m - 1 - d = k →
      (∑ r : Fin m, if d ≤ (r : ℕ) then deltaWeight lam r else 0) = lam ⟨d, hd⟩ := by
  induction k with
  | zero =>
      intro d hd hmd
      have hd_last : d = m - 1 := by omega
      subst hd_last
      have hsingle : ∀ r : Fin m,
          (if m - 1 ≤ (r : ℕ) then deltaWeight lam r else 0) =
            if r = ⟨m - 1, hd⟩ then deltaWeight lam r else 0 := fun r ↦ by
        have hiff : m - 1 ≤ (r : ℕ) ↔ r = ⟨m - 1, hd⟩ :=
          ⟨fun hr ↦ Fin.ext (by have hlt : (r : ℕ) < m := r.isLt; dsimp; omega),
            fun hEq ↦ hEq ▸ le_rfl⟩
        simp only [hiff]
      simp_rw [hsingle, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      refine dite_eq_right (fun hm ↦ ?_)
      dsimp at hm
      omega
  | succ k ih =>
      intro d hd hmd
      have hd1 : d + 1 < m := by omega
      have hrec := ih (d + 1) hd1 (by omega)
      have hsplit : ∀ r : Fin m,
          (if d ≤ (r : ℕ) then deltaWeight lam r else 0) =
            (if r = ⟨d, hd⟩ then deltaWeight lam r else 0) +
              (if d + 1 ≤ (r : ℕ) then deltaWeight lam r else 0) := fun r ↦ by
        by_cases hr : r = ⟨d, hd⟩
        · subst hr; simp
        · have hne : (r : ℕ) ≠ d := fun hval ↦ hr (Fin.ext hval)
          by_cases hle : d ≤ (r : ℕ)
          · simp [hr, hle, show d + 1 ≤ (r : ℕ) by omega]
          · simp [hr, hle, show ¬ d + 1 ≤ (r : ℕ) by omega]
      simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      rw [hrec, deltaWeight_of_lt lam hd1]
      ring

lemma sum_ite_le_deltaWeight {m : ℕ} (lam : Fin m → ℝ) (ℓ : Fin m) :
    (∑ r : Fin m, if ℓ ≤ r then deltaWeight lam r else 0) = lam ℓ := by
  have haux := sum_ite_le_deltaWeight_aux m (m - 1 - (ℓ : ℕ)) lam (ℓ : ℕ) ℓ.isLt rfl
  simpa only [Fin.le_def, Fin.eta] using haux

/-- Abel / summation-by-parts decomposition of `orderedMedianVec` into `\Delta_r \theta_r`. -/
theorem orderedMedianVec_eq_sum_deltaWeight_thetaSum {m : ℕ} (lam d : Fin m → ℝ) :
    orderedMedianVec lam d = ∑ r : Fin m, deltaWeight lam r * thetaSum r d := by
  rw [orderedMedianVec_def]
  simp_rw [thetaSum_def, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  have hterm : (∑ r : Fin m, deltaWeight lam r * if ℓ ≤ r then sortedDescVec d ℓ else 0) =
      (∑ r : Fin m, if ℓ ≤ r then deltaWeight lam r else 0) * sortedDescVec d ℓ := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    split_ifs <;> ring
  rw [hterm, sum_ite_le_deltaWeight]

/-- Any `(r + 1)`-element subset sum of `d` is bounded above by `thetaSum r d`. -/
theorem sum_le_thetaSum_of_card_eq {m : ℕ} (r : Fin m) (d : Fin m → ℝ)
    {S : Finset (Fin m)} (hS : S.card = (r : ℕ) + 1) :
    ∑ i ∈ S, d i ≤ thetaSum r d := by
  classical
  let σ : Equiv.Perm (Fin m) := sortDescPerm d
  let T : Finset (Fin m) := S.image σ.symm
  let I : Finset (Fin m) := Finset.Iic r
  have hTcard : T.card = (r : ℕ) + 1 := by
    rw [Finset.card_image_of_injective _ σ.symm.injective, hS]
  have hIcard : I.card = (r : ℕ) + 1 := Fin.card_Iic r
  have hsumS : ∑ i ∈ S, d i = ∑ ℓ ∈ T, sortedDescVec d ℓ := by
    rw [Finset.sum_image (f := fun ℓ ↦ sortedDescVec d ℓ) fun _ _ _ _ hEq ↦ σ.symm.injective hEq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [sortedDescVec_apply, σ]
  have hcard_diff : (T \ I).card = (I \ T).card := by
    have h1 : (T ∩ I).card + (T \ I).card = T.card := Finset.card_inter_add_card_sdiff T I
    have h2 : (T ∩ I).card + (I \ T).card = I.card := by
      rw [Finset.inter_comm]
      exact Finset.card_inter_add_card_sdiff I T
    omega
  have hTI_le : ∀ ℓ' ∈ T \ I, sortedDescVec d ℓ' ≤ sortedDescVec d r := fun ℓ' hℓ' ↦
    antitone_sortedDescVec d (le_of_lt (lt_of_not_ge
      fun hle ↦ (Finset.mem_sdiff.1 hℓ').2 (Finset.mem_Iic.2 hle)))
  have hIT_ge : ∀ ℓ ∈ I \ T, sortedDescVec d r ≤ sortedDescVec d ℓ := fun ℓ hℓ ↦
    antitone_sortedDescVec d (Finset.mem_Iic.1 (Finset.mem_sdiff.1 hℓ).1)
  have hdiff_le : ∑ ℓ' ∈ T \ I, sortedDescVec d ℓ' ≤ ∑ ℓ ∈ I \ T, sortedDescVec d ℓ := by
    calc
      ∑ ℓ' ∈ T \ I, sortedDescVec d ℓ'
        ≤ ∑ _ℓ' ∈ T \ I, sortedDescVec d r := Finset.sum_le_sum fun ℓ' hℓ' ↦ hTI_le ℓ' hℓ'
      _ = ((T \ I).card : ℝ) * sortedDescVec d r := by simp
      _ = ((I \ T).card : ℝ) * sortedDescVec d r := by rw [hcard_diff]
      _ = ∑ _ℓ ∈ I \ T, sortedDescVec d r := by simp
      _ ≤ ∑ ℓ ∈ I \ T, sortedDescVec d ℓ := Finset.sum_le_sum fun ℓ hℓ ↦ hIT_ge ℓ hℓ
  rw [hsumS, thetaSum_apply, ← Finset.sdiff_union_inter T I,
    Finset.sum_union (Finset.disjoint_sdiff_inter T I)]
  change _ ≤ ∑ ℓ ∈ I, sortedDescVec d ℓ
  conv_rhs =>
    rw [← Finset.sdiff_union_inter I T, Finset.sum_union (Finset.disjoint_sdiff_inter I T),
      Finset.inter_comm I T]
  exact add_le_add_left hdiff_le _

/-- Witnessing `(r + 1)`-element subset achieving `thetaSum r d`. -/
theorem exists_finset_card_eq_sum_eq_thetaSum {m : ℕ} (r : Fin m) (d : Fin m → ℝ) :
    ∃ S : Finset (Fin m), S.card = (r : ℕ) + 1 ∧ ∑ i ∈ S, d i = thetaSum r d := by
  refine ⟨(Finset.Iic r).image (sortDescPerm d), ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ (sortDescPerm d).injective, Fin.card_Iic]
  · rw [thetaSum_apply, Finset.sum_image fun _ _ _ _ hEq ↦ (sortDescPerm d).injective hEq]
    rfl

/-- Variational characterization of `thetaSum r d` as the maximum `(r + 1)`-subset sum of `d`. -/
theorem thetaSum_eq_sup'_finset_card {m : ℕ} (r : Fin m) (d : Fin m → ℝ) :
    ∃ hne : ((Finset.univ : Finset (Finset (Fin m))).filter
        (fun S ↦ S.card = (r : ℕ) + 1)).Nonempty,
      thetaSum r d = ((Finset.univ : Finset (Finset (Fin m))).filter
        (fun S ↦ S.card = (r : ℕ) + 1)).sup' hne (fun S ↦ ∑ i ∈ S, d i) := by
  classical
  let s := (Finset.univ : Finset (Finset (Fin m))).filter (fun S ↦ S.card = (r : ℕ) + 1)
  obtain ⟨S₀, hS₀_card, hS₀_sum⟩ := exists_finset_card_eq_sum_eq_thetaSum r d
  have hS₀_mem : S₀ ∈ s := Finset.mem_filter.2 ⟨Finset.mem_univ _, hS₀_card⟩
  refine ⟨⟨S₀, hS₀_mem⟩, le_antisymm ?_ ?_⟩
  · rw [← hS₀_sum]
    exact Finset.le_sup' (fun S ↦ ∑ i ∈ S, d i) hS₀_mem
  · exact Finset.sup'_le _ _ fun S hS ↦ sum_le_thetaSum_of_card_eq r d (Finset.mem_filter.1 hS).2

/-- Subadditivity of `thetaSum r`. -/
theorem thetaSum_add_le {m : ℕ} (r : Fin m) (c d : Fin m → ℝ) :
    thetaSum r (c + d) ≤ thetaSum r c + thetaSum r d := by
  obtain ⟨S, hS_card, hS_sum⟩ := exists_finset_card_eq_sum_eq_thetaSum r (c + d)
  calc
    thetaSum r (c + d) = ∑ i ∈ S, (c i + d i) := hS_sum.symm
    _ = (∑ i ∈ S, c i) + ∑ i ∈ S, d i := Finset.sum_add_distrib
    _ ≤ thetaSum r c + thetaSum r d :=
        add_le_add (sum_le_thetaSum_of_card_eq r c hS_card) (sum_le_thetaSum_of_card_eq r d hS_card)

/-- Convexity of `thetaSum r` on all of `Fin m → ℝ`. -/
theorem convexOn_thetaSum {m : ℕ} (r : Fin m) :
    ConvexOn ℝ Set.univ (thetaSum r) := by
  refine ⟨convex_univ, fun c _ d _ a b ha hb _ ↦ ?_⟩
  obtain ⟨S, hS_card, hS_sum⟩ := exists_finset_card_eq_sum_eq_thetaSum r (a • c + b • d)
  calc
    thetaSum r (a • c + b • d) = ∑ i ∈ S, (a * c i + b * d i) := by
      rw [← hS_sum]
      rfl
    _ = a * (∑ i ∈ S, c i) + b * (∑ i ∈ S, d i) := by
      simp [Finset.sum_add_distrib, Finset.mul_sum]
    _ ≤ a * thetaSum r c + b * thetaSum r d := by
      gcongr
      · exact sum_le_thetaSum_of_card_eq r c hS_card
      · exact sum_le_thetaSum_of_card_eq r d hS_card

/-- Interior difference weights `\Delta_r` are nonnegative iff `lam` is non-increasing. -/
theorem deltaWeight_nonneg_iff_antitone {m : ℕ} {lam : Fin m → ℝ} :
    (∀ r : Fin m, (r : ℕ) + 1 < m → 0 ≤ deltaWeight lam r) ↔ Antitone lam := by
  constructor
  · intro h
    have hstep : ∀ d i : ℕ, (hi : i + d < m) → lam ⟨i + d, hi⟩ ≤ lam ⟨i, by omega⟩ := by
      intro d
      induction d with
      | zero => intro _ _; exact le_rfl
      | succ d ih =>
          intro i hi
          have h1 : i + d < m := by omega
          have hδ : 0 ≤ deltaWeight lam ⟨i + d, h1⟩ := h ⟨i + d, h1⟩ hi
          rw [deltaWeight_of_lt lam hi] at hδ
          have hidx : (⟨(⟨i + d, h1⟩ : Fin m).val + 1, hi⟩ : Fin m) = ⟨i + (d + 1), hi⟩ :=
            Fin.ext rfl
          rw [hidx] at hδ
          exact (sub_nonneg.1 hδ).trans (ih i h1)
    intro i j hij
    have hdiff : (i : ℕ) + ((j : ℕ) - (i : ℕ)) < m := by
      have hij' : (i : ℕ) ≤ (j : ℕ) := hij
      have hj : (j : ℕ) < m := j.isLt
      omega
    have hj_eq : (⟨(i : ℕ) + ((j : ℕ) - (i : ℕ)), hdiff⟩ : Fin m) = j := by
      ext; dsimp; have hij' : (i : ℕ) ≤ (j : ℕ) := hij; omega
    simpa only [hj_eq, Fin.eta] using hstep ((j : ℕ) - (i : ℕ)) (i : ℕ) hdiff
  · intro hanti r hr
    rw [deltaWeight_of_lt lam hr]
    exact sub_nonneg.2 (hanti (Fin.le_def.2 (Nat.le_succ _)))

lemma deltaWeight_nonneg_of_antitone_of_nonneg {m : ℕ} {lam : Fin m → ℝ}
    (hanti : Antitone lam) (hnonneg : ∀ r : Fin m, 0 ≤ lam r) (r : Fin m) :
    0 ≤ deltaWeight lam r := by
  by_cases hr : (r : ℕ) + 1 < m
  · exact deltaWeight_nonneg_iff_antitone.2 hanti r hr
  · rw [deltaWeight_def, dite_eq_right (fun h ↦ (hr h).elim)]
    exact hnonneg r

/-- All difference weights `\Delta_r` are nonnegative iff `lam` is non-increasing and
nonnegative. -/
theorem deltaWeight_nonneg_iff {m : ℕ} {lam : Fin m → ℝ} :
    (∀ r : Fin m, 0 ≤ deltaWeight lam r) ↔ Antitone lam ∧ ∀ r : Fin m, 0 ≤ lam r := by
  constructor
  · intro h
    refine ⟨deltaWeight_nonneg_iff_antitone.1 fun r _ ↦ h r, fun ℓ ↦ ?_⟩
    rw [← sum_ite_le_deltaWeight lam ℓ]
    refine Finset.sum_nonneg fun r _ ↦ ?_
    split_ifs <;> [exact h r; exact le_rfl]
  · rintro ⟨hanti, hnonneg⟩ r
    exact deltaWeight_nonneg_of_antitone_of_nonneg hanti hnonneg r

end ThetaSum

/-! ### Variational characterization, Birkhoff bounds, and convexity equivalence -/

section VariationalAndConvexity

/-- Rearrangement upper bound: for non-increasing `lam`, every permutation `σ` satisfies
`\sum_r \lambda_r d_{\sigma(r)} \le \mathrm{OM}_{\lambda}(d)`. -/
theorem sum_mul_comp_perm_le_orderedMedianVec {m : ℕ} {lam : Fin m → ℝ}
    (hlam : Antitone lam) (d : Fin m → ℝ) (σ : Equiv.Perm (Fin m)) :
    ∑ r : Fin m, lam r * d (σ r) ≤ orderedMedianVec lam d := by
  have hmono : Monovary lam (sortedDescVec d) := hlam.monovary (antitone_sortedDescVec d)
  let τ : Equiv.Perm (Fin m) := (sortDescPerm d).symm * σ
  simpa [orderedMedianVec_def, τ, sortedDescVec_apply] using
    hmono.sum_mul_comp_perm_le_sum_mul (σ := τ)

/-- Equality in the rearrangement bound holds iff `lam` and `d ∘ σ` monovary. -/
theorem sum_mul_comp_perm_eq_orderedMedianVec_iff_monovary {m : ℕ} {lam : Fin m → ℝ}
    (hlam : Antitone lam) (d : Fin m → ℝ) (σ : Equiv.Perm (Fin m)) :
    ∑ r : Fin m, lam r * d (σ r) = orderedMedianVec lam d ↔ Monovary lam (d ∘ σ) := by
  have hmono : Monovary lam (sortedDescVec d) := hlam.monovary (antitone_sortedDescVec d)
  let τ : Equiv.Perm (Fin m) := (sortDescPerm d).symm * σ
  have hcomp : sortedDescVec d ∘ τ = d ∘ σ := by
    ext r
    simp [τ, sortedDescVec_apply]
  have hiff := hmono.sum_mul_comp_perm_eq_sum_mul_iff (σ := τ)
  rw [hcomp] at hiff
  have hterm : ∀ r : Fin m, sortedDescVec d (τ r) = d (σ r) := fun r ↦ congrFun hcomp r
  simpa [orderedMedianVec_def, hterm] using hiff

/-- Rank-wise equality criterion for permutation maximizers of `orderedMedianVec`. -/
theorem sum_mul_comp_perm_eq_orderedMedianVec_iff {m : ℕ} {lam : Fin m → ℝ}
    (hlam : Antitone lam) (d : Fin m → ℝ) (σ : Equiv.Perm (Fin m)) :
    ∑ r : Fin m, lam r * d (σ r) = orderedMedianVec lam d ↔
      ∀ r s : Fin m, r < s → d (σ r) < d (σ s) → lam r = lam s := by
  rw [sum_mul_comp_perm_eq_orderedMedianVec_iff_monovary hlam d σ]
  exact ⟨fun h r s hrs hds ↦ le_antisymm (h hds) (hlam hrs.le),
    fun h r s hds ↦ (lt_or_ge r s).elim (fun hrs ↦ (h r s hrs hds).le) (fun hsr ↦ hlam hsr)⟩

/-- If `d (σ r)` is unique in `d` and `σ` maximizes `\sum_r \lambda_r d_{\sigma(r)}`, then
`\lambda_r` equals `\lambda` at the canonical sorted rank of `σ r`. -/
theorem lam_eq_of_sum_mul_comp_perm_eq_of_unique {m : ℕ} {lam : Fin m → ℝ}
    (hlam : Antitone lam) (d : Fin m → ℝ) (σ : Equiv.Perm (Fin m))
    (heq : ∑ r' : Fin m, lam r' * d (σ r') = orderedMedianVec lam d)
    {r : Fin m} (huniq : ∀ j : Fin m, j ≠ σ r → d j ≠ d (σ r)) :
    lam r = lam ((sortDescPerm d).symm (σ r)) := by
  classical
  have hmono : Monovary lam (d ∘ σ) :=
    (sum_mul_comp_perm_eq_orderedMedianVec_iff_monovary hlam d σ).1 heq
  let i : Fin m := σ r
  let r₀ : Fin m := (sortDescPerm d).symm i
  have hval_r₀ : sortedDescVec d r₀ = d i := by simp [sortedDescVec_apply, r₀]
  have h_gt_iff : ∀ ℓ : Fin m, d i < sortedDescVec d ℓ ↔ ℓ < r₀ := by
    intro ℓ
    refine ⟨fun hlt ↦ by_contra fun hnot ↦ hlt.not_ge
      ((antitone_sortedDescVec d (le_of_not_gt hnot)).trans_eq hval_r₀), fun hlt ↦ ?_⟩
    refine lt_of_le_of_ne (hval_r₀.symm.trans_le (antitone_sortedDescVec d hlt.le)) ?_
    intro heq_val
    have heq_idx : sortDescPerm d ℓ = i := by_contra fun hne ↦ huniq _ hne heq_val.symm
    exact hlt.ne (by rw [← (sortDescPerm d).symm_apply_apply ℓ, heq_idx])
  have h_lt_iff : ∀ ℓ : Fin m, sortedDescVec d ℓ < d i ↔ r₀ < ℓ := by
    intro ℓ
    refine ⟨fun hlt ↦ by_contra fun hnot ↦ hlt.not_ge
      (hval_r₀.symm.trans_le (antitone_sortedDescVec d (le_of_not_gt hnot))), fun hlt ↦ ?_⟩
    refine lt_of_le_of_ne ((antitone_sortedDescVec d hlt.le).trans_eq hval_r₀) ?_
    intro heq_val
    have heq_idx : sortDescPerm d ℓ = i := by_contra fun hne ↦ huniq _ hne heq_val
    exact hlt.ne' (by rw [← (sortDescPerm d).symm_apply_apply ℓ, heq_idx])
  rcases lt_trichotomy r r₀ with hrr₀ | hrr₀ | hr₀r
  · let A : Finset (Fin m) := Finset.univ.filter (fun s ↦ d i < d (σ s))
    let B : Finset (Fin m) := Finset.Iio r₀
    have hcard_AB : A.card = B.card := by
      refine Finset.card_bij (fun s _ ↦ (sortDescPerm d).symm (σ s)) ?_
        (fun _ _ _ _ hEq ↦ σ.injective ((sortDescPerm d).symm.injective hEq)) ?_
      · intro s hs
        simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hs
        simpa [B, Finset.mem_Iio, ← h_gt_iff, sortedDescVec_apply] using hs
      · intro ℓ hℓ
        refine ⟨σ.symm (sortDescPerm d ℓ), ?_, by simp⟩
        simp only [B, Finset.mem_Iio, ← h_gt_iff] at hℓ
        simpa [A, sortedDescVec_apply] using hℓ
    have hnot_sub : ¬ (A ⊆ B) := by
      intro hsub
      have hsub' : A ⊆ B.erase r := fun s hs ↦ Finset.mem_erase.2
        ⟨by rintro rfl; exact lt_irrefl (d i) (Finset.mem_filter.1 hs).2, hsub hs⟩
      have hlt : A.card < B.card :=
        (Finset.card_le_card hsub').trans_lt (Finset.card_erase_lt_of_mem (Finset.mem_Iio.2 hrr₀))
      omega
    obtain ⟨s, hsA, hsB⟩ := Finset.not_subset.1 hnot_sub
    have hrs : r < s := hrr₀.trans_le (le_of_not_gt (by simpa [B] using hsB))
    exact le_antisymm ((hmono (Finset.mem_filter.1 hsA).2).trans
      (hlam (le_of_not_gt (by simpa [B] using hsB)))) (hlam hrr₀.le)
  · rw [hrr₀]
    change lam r₀ = lam ((sortDescPerm d).symm (σ r₀))
    by_cases hsame : σ r₀ = i
    · rw [hsame]
    · exact (huniq (σ r₀) hsame (by rw [← hrr₀])).elim
  · let A' : Finset (Fin m) := Finset.univ.filter (fun s ↦ d (σ s) < d i)
    let B' : Finset (Fin m) := Finset.Ioi r₀
    have hcard_AB' : A'.card = B'.card := by
      refine Finset.card_bij (fun s _ ↦ (sortDescPerm d).symm (σ s)) ?_
        (fun _ _ _ _ hEq ↦ σ.injective ((sortDescPerm d).symm.injective hEq)) ?_
      · intro s hs
        simp only [A', Finset.mem_filter, Finset.mem_univ, true_and] at hs
        simpa [B', Finset.mem_Ioi, ← h_lt_iff, sortedDescVec_apply] using hs
      · intro ℓ hℓ
        refine ⟨σ.symm (sortDescPerm d ℓ), ?_, by simp⟩
        simp only [B', Finset.mem_Ioi, ← h_lt_iff] at hℓ
        simpa [A', sortedDescVec_apply] using hℓ
    have hnot_sub : ¬ (A' ⊆ B') := by
      intro hsub
      have hsub' : A' ⊆ B'.erase r := fun s hs ↦ Finset.mem_erase.2
        ⟨by rintro rfl; exact lt_irrefl (d i) (Finset.mem_filter.1 hs).2, hsub hs⟩
      have hlt : A'.card < B'.card :=
        (Finset.card_le_card hsub').trans_lt (Finset.card_erase_lt_of_mem (Finset.mem_Ioi.2 hr₀r))
      omega
    obtain ⟨s, hsA', hsB'⟩ := Finset.not_subset.1 hnot_sub
    have hsr : s < r := (le_of_not_gt (by simpa [B'] using hsB')).trans_lt hr₀r
    exact le_antisymm (hlam hr₀r.le)
      ((hlam (le_of_not_gt (by simpa [B'] using hsB'))).trans (hmono (Finset.mem_filter.1 hsA').2))

/-- The doubly-stochastic weighted combination `\sum_r \lambda_r M_{i r}` assigned to point `i`
by a doubly-stochastic rank matrix `M`. -/
def permWeight {m : ℕ} (lam : Fin m → ℝ) (M : Matrix (Fin m) (Fin m) ℝ) (i : Fin m) : ℝ :=
  ∑ r : Fin m, lam r * M i r

lemma permWeight_def {m : ℕ} (lam : Fin m → ℝ) (M : Matrix (Fin m) (Fin m) ℝ) (i : Fin m) :
    permWeight lam M i = ∑ r : Fin m, lam r * M i r := rfl

@[simp, grind =]
lemma permWeight_apply {m : ℕ} (lam : Fin m → ℝ) (M : Matrix (Fin m) (Fin m) ℝ) (i : Fin m) :
    permWeight lam M i = ∑ r : Fin m, lam r * M i r := rfl

lemma permWeight_permMatrix {m : ℕ} (lam : Fin m → ℝ) (π : Equiv.Perm (Fin m)) (i : Fin m) :
    permWeight lam (π.permMatrix ℝ) i = lam (π i) := by
  simp [PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, eq_comm]

lemma sum_permWeight_eq_sum {m : ℕ} (lam : Fin m → ℝ) {M : Matrix (Fin m) (Fin m) ℝ}
    (hM : M ∈ doublyStochastic ℝ (Fin m)) :
    ∑ i : Fin m, permWeight lam M i = ∑ r : Fin m, lam r := by
  simp_rw [permWeight_def]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [← Finset.mul_sum, sum_col_of_mem_doublyStochastic hM r, mul_one]

lemma permWeight_nonneg {m : ℕ} {lam : Fin m → ℝ} (hlam : ∀ r : Fin m, 0 ≤ lam r)
    {M : Matrix (Fin m) (Fin m) ℝ} (hM : M ∈ doublyStochastic ℝ (Fin m)) (i : Fin m) :
    0 ≤ permWeight lam M i :=
  Finset.sum_nonneg fun r _ ↦ mul_nonneg (hlam r) (nonneg_of_mem_doublyStochastic hM)

lemma permWeight_le_first {m : ℕ} [NeZero m] {lam : Fin m → ℝ} (hlam : Antitone lam)
    {M : Matrix (Fin m) (Fin m) ℝ} (hM : M ∈ doublyStochastic ℝ (Fin m)) (i : Fin m) :
    permWeight lam M i ≤ lam 0 := by
  calc
    permWeight lam M i = ∑ r : Fin m, lam r * M i r := permWeight_def lam M i
    _ ≤ ∑ r : Fin m, lam 0 * M i r := Finset.sum_le_sum fun r _ ↦
        mul_le_mul_of_nonneg_right (hlam (Fin.zero_le r)) (nonneg_of_mem_doublyStochastic hM)
    _ = lam 0 * ∑ r : Fin m, M i r := by rw [← Finset.mul_sum]
    _ = lam 0 := by rw [sum_row_of_mem_doublyStochastic hM i, mul_one]

private lemma sum_permWeight_permMatrix_mul {m : ℕ} (lam d : Fin m → ℝ)
    (π : Equiv.Perm (Fin m)) :
    ∑ i : Fin m, permWeight lam (π.permMatrix ℝ) i * d i =
      ∑ r : Fin m, lam r * d (π.symm r) := by
  simp_rw [permWeight_permMatrix]
  simpa using (Equiv.sum_comp π.symm (fun i ↦ lam (π i) * d i)).symm

private lemma permWeight_sum_permMatrix {m : ℕ} (lam : Fin m → ℝ)
    (w : Equiv.Perm (Fin m) → ℝ) (i : Fin m) :
    permWeight lam (∑ π : Equiv.Perm (Fin m), w π • π.permMatrix ℝ) i =
      ∑ π : Equiv.Perm (Fin m), w π * lam (π i) := by
  simp_rw [permWeight_def, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun π _ ↦ ?_
  have hterm : ∑ r : Fin m, lam r * (w π * π.permMatrix ℝ i r) =
      w π * ∑ r : Fin m, lam r * π.permMatrix ℝ i r := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun r _ ↦ by ring
  rw [hterm, ← permWeight_def, permWeight_permMatrix]

private lemma sum_permWeight_sum_permMatrix_mul {m : ℕ} (lam d : Fin m → ℝ)
    (w : Equiv.Perm (Fin m) → ℝ) :
    ∑ i : Fin m, permWeight lam (∑ π : Equiv.Perm (Fin m), w π • π.permMatrix ℝ) i * d i =
      ∑ π : Equiv.Perm (Fin m), w π * ∑ r : Fin m, lam r * d (π.symm r) := by
  simp_rw [permWeight_sum_permMatrix, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun π _ ↦ ?_
  rw [← sum_permWeight_permMatrix_mul lam d π, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [permWeight_permMatrix]
  ring

/-- Doubly-stochastic relaxation of the rearrangement bound via Birkhoff's theorem. -/
theorem sum_permWeight_mul_le_orderedMedianVec {m : ℕ} {lam : Fin m → ℝ}
    (hlam : Antitone lam) (d : Fin m → ℝ) {M : Matrix (Fin m) (Fin m) ℝ}
    (hM : M ∈ doublyStochastic ℝ (Fin m)) :
    ∑ i : Fin m, permWeight lam M i * d i ≤ orderedMedianVec lam d := by
  obtain ⟨w, hw0, hw1, hwM⟩ := exists_eq_sum_perm_of_mem_doublyStochastic hM
  rw [← hwM, sum_permWeight_sum_permMatrix_mul]
  calc
    ∑ π : Equiv.Perm (Fin m), w π * ∑ r : Fin m, lam r * d (π.symm r)
      ≤ ∑ π : Equiv.Perm (Fin m), w π * orderedMedianVec lam d :=
        Finset.sum_le_sum fun π _ ↦
          mul_le_mul_of_nonneg_left (sum_mul_comp_perm_le_orderedMedianVec hlam d π.symm) (hw0 π)
    _ = orderedMedianVec lam d := by rw [← Finset.sum_mul, hw1, one_mul]

/-- Characterization of equality in `sum_permWeight_mul_le_orderedMedianVec` via Birkhoff
convex combinations of maximizing permutations. -/
theorem sum_permWeight_mul_eq_orderedMedianVec_iff {m : ℕ} {lam : Fin m → ℝ}
    (hlam : Antitone lam) (d : Fin m → ℝ) {M : Matrix (Fin m) (Fin m) ℝ}
    (hM : M ∈ doublyStochastic ℝ (Fin m)) :
    ∑ i : Fin m, permWeight lam M i * d i = orderedMedianVec lam d ↔
      ∃ w : Equiv.Perm (Fin m) → ℝ,
        (∀ π, 0 ≤ w π) ∧ ∑ π, w π = 1 ∧ ∑ π, w π • π.permMatrix ℝ = M ∧
          ∀ π, 0 < w π → ∑ r : Fin m, lam r * d (π.symm r) = orderedMedianVec lam d := by
  constructor
  · intro heq
    obtain ⟨w, hw0, hw1, hwM⟩ := exists_eq_sum_perm_of_mem_doublyStochastic hM
    refine ⟨w, hw0, hw1, hwM, fun π hπ ↦ ?_⟩
    have hsum_eq : ∑ σ : Equiv.Perm (Fin m), w σ * orderedMedianVec lam d =
        ∑ σ : Equiv.Perm (Fin m), w σ * ∑ r : Fin m, lam r * d (σ.symm r) := by
      calc
        ∑ σ : Equiv.Perm (Fin m), w σ * orderedMedianVec lam d
          = orderedMedianVec lam d := by rw [← Finset.sum_mul, hw1, one_mul]
        _ = ∑ i : Fin m, permWeight lam M i * d i := heq.symm
        _ = ∑ σ : Equiv.Perm (Fin m), w σ * ∑ r : Fin m, lam r * d (σ.symm r) := by
            rw [← hwM, sum_permWeight_sum_permMatrix_mul]
    have hle_all : ∀ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin m))),
        w σ * ∑ r : Fin m, lam r * d (σ.symm r) ≤ w σ * orderedMedianVec lam d := fun σ _ ↦
      mul_le_mul_of_nonneg_left (sum_mul_comp_perm_le_orderedMedianVec hlam d σ.symm) (hw0 σ)
    exact mul_left_cancel₀ hπ.ne'
      ((Finset.sum_eq_sum_iff_of_le hle_all).1 hsum_eq.symm π (Finset.mem_univ π))
  · rintro ⟨w, hw0, hw1, hwM, hmax⟩
    rw [← hwM, sum_permWeight_sum_permMatrix_mul]
    calc
      ∑ π : Equiv.Perm (Fin m), w π * ∑ r : Fin m, lam r * d (π.symm r)
        = ∑ π : Equiv.Perm (Fin m), w π * orderedMedianVec lam d := by
          refine Finset.sum_congr rfl fun π _ ↦ ?_
          rcases eq_or_lt_of_le (hw0 π) with h0 | hpos
          · simp [← h0]
          · rw [hmax π hpos]
      _ = orderedMedianVec lam d := by rw [← Finset.sum_mul, hw1, one_mul]

/-- If every maximizing permutation assigns weight `c` to coordinate `i`, then `permWeight lam M i`
also equals `c` for any maximizing doubly-stochastic matrix `M`. -/
theorem permWeight_eq_of_forall_perm_maximizer {m : ℕ} {lam : Fin m → ℝ}
    (hlam : Antitone lam) (d : Fin m → ℝ) {M : Matrix (Fin m) (Fin m) ℝ}
    (hM : M ∈ doublyStochastic ℝ (Fin m))
    (heq : ∑ j : Fin m, permWeight lam M j * d j = orderedMedianVec lam d)
    {i : Fin m} {c : ℝ}
    (hmax : ∀ π : Equiv.Perm (Fin m),
      ∑ r : Fin m, lam r * d (π r) = orderedMedianVec lam d → lam (π.symm i) = c) :
    permWeight lam M i = c := by
  obtain ⟨w, hw0, hw1, hwM, hwmax⟩ :=
    (sum_permWeight_mul_eq_orderedMedianVec_iff hlam d hM).1 heq
  rw [← hwM, permWeight_sum_permMatrix]
  calc
    ∑ π : Equiv.Perm (Fin m), w π * lam (π i)
      = ∑ π : Equiv.Perm (Fin m), w π * c := by
        refine Finset.sum_congr rfl fun π _ ↦ ?_
        rcases eq_or_lt_of_le (hw0 π) with h0 | hpos
        · simp [← h0]
        · simpa using congrArg (w π * ·) (hmax π.symm (hwmax π hpos))
    _ = c := by rw [← Finset.sum_mul, hw1, one_mul]

/-- If `d i` is distinct from all other entries of `d`, then any maximizing doubly-stochastic
matrix `M` assigns `permWeight lam M i = \lambda_{r_0}` at the sorted rank `r_0` of `i`. -/
theorem permWeight_eq_of_unique_dist {m : ℕ} {lam : Fin m → ℝ}
    (hlam : Antitone lam) (d : Fin m → ℝ) {M : Matrix (Fin m) (Fin m) ℝ}
    (hM : M ∈ doublyStochastic ℝ (Fin m))
    (heq : ∑ j : Fin m, permWeight lam M j * d j = orderedMedianVec lam d)
    {i : Fin m} (huniq : ∀ j : Fin m, j ≠ i → d j ≠ d i) :
    permWeight lam M i = lam ((sortDescPerm d).symm i) := by
  refine permWeight_eq_of_forall_perm_maximizer hlam d hM heq fun π hπ ↦ ?_
  simpa using lam_eq_of_sum_mul_comp_perm_eq_of_unique hlam d π hπ
    (r := π.symm i) (by simpa using huniq)

/-- Variational permutation formula (`eq:convexom`): when `lam` is `Antitone`,
`\mathrm{OM}_{\lambda}(d) = \max_{\sigma \in S_m} \sum_r \lambda_r d_{\sigma(r)}`. -/
theorem orderedMedianVec_eq_sup'_perm {m : ℕ} {lam : Fin m → ℝ} (hlam : Antitone lam)
    (d : Fin m → ℝ) :
    orderedMedianVec lam d = Finset.univ.sup' Finset.univ_nonempty
      (fun σ : Equiv.Perm (Fin m) ↦ ∑ r, lam r * d (σ r)) := by
  refine le_antisymm ?_
    (Finset.sup'_le _ _ fun σ _ ↦ sum_mul_comp_perm_le_orderedMedianVec hlam d σ)
  rw [orderedMedianVec_eq_sum_of_isSortingPerm lam d (isSortingPerm_sortDescPerm d)]
  exact Finset.le_sup' (fun σ : Equiv.Perm (Fin m) ↦ ∑ r, lam r * d (σ r))
    (Finset.mem_univ (sortDescPerm d))

/-- Subadditivity of `orderedMedianVec lam` when `lam` is non-increasing. -/
theorem orderedMedianVec_subadditive_of_antitone {m : ℕ} {lam : Fin m → ℝ}
    (hlam : Antitone lam) (c d : Fin m → ℝ) :
    orderedMedianVec lam (c + d) ≤ orderedMedianVec lam c + orderedMedianVec lam d := by
  let σ : Equiv.Perm (Fin m) := sortDescPerm (c + d)
  calc
    orderedMedianVec lam (c + d)
      = ∑ r : Fin m, lam r * (c (σ r) + d (σ r)) :=
        orderedMedianVec_eq_sum_of_isSortingPerm lam (c + d) (isSortingPerm_sortDescPerm (c + d))
    _ = (∑ r : Fin m, lam r * c (σ r)) + ∑ r : Fin m, lam r * d (σ r) := by
        simp [mul_add, Finset.sum_add_distrib]
    _ ≤ orderedMedianVec lam c + orderedMedianVec lam d :=
        add_le_add (sum_mul_comp_perm_le_orderedMedianVec hlam c σ)
          (sum_mul_comp_perm_le_orderedMedianVec hlam d σ)

/-- Convexity of `orderedMedianVec lam` on `Fin m → ℝ` when `lam` is non-increasing. -/
theorem orderedMedianVec_convexOn_of_antitone {m : ℕ} {lam : Fin m → ℝ}
    (hlam : Antitone lam) : ConvexOn ℝ Set.univ (orderedMedianVec lam) := by
  refine ⟨convex_univ, fun c _ d _ a b ha hb _ ↦ ?_⟩
  calc
    orderedMedianVec lam (a • c + b • d)
      ≤ orderedMedianVec lam (a • c) + orderedMedianVec lam (b • d) :=
        orderedMedianVec_subadditive_of_antitone hlam (a • c) (b • d)
    _ = a * orderedMedianVec lam c + b * orderedMedianVec lam d := by
        rw [orderedMedianVec_smul_right lam ha c, orderedMedianVec_smul_right lam hb d]

private lemma exists_nonneg_binary_subadd_violation {m : ℕ} {lam : Fin m → ℝ}
    (hnot : ¬ Antitone lam) :
    ∃ c d : Fin m → ℝ, (∀ i, 0 ≤ c i) ∧ (∀ i, 0 ≤ d i) ∧
      orderedMedianVec lam c + orderedMedianVec lam d < orderedMedianVec lam (c + d) := by
  have hnot_delta : ¬ ∀ r : Fin m, (r : ℕ) + 1 < m → 0 ≤ deltaWeight lam r :=
    fun h ↦ hnot (deltaWeight_nonneg_iff_antitone.1 h)
  push Not at hnot_delta
  obtain ⟨s, hs, hδ⟩ := hnot_delta
  rw [deltaWeight_of_lt lam hs] at hδ
  let s1 : Fin m := ⟨(s : ℕ) + 1, hs⟩
  let c : Fin m → ℝ := fun i ↦ if i ≤ s then 1 else 0
  let d : Fin m → ℝ := fun i ↦ if i < s ∨ i = s1 then 1 else 0
  have hc_nonneg : ∀ i, 0 ≤ c i := fun i ↦ by dsimp [c]; split_ifs <;> norm_num
  have hd_nonneg : ∀ i, 0 ≤ d i := fun i ↦ by dsimp [d]; split_ifs <;> norm_num
  have hc_anti : Antitone c := by
    intro i j hij
    by_cases hi : i ≤ s <;> by_cases hj : j ≤ s
    · simp [c, hi, hj]
    · simp [c, hi, hj]
    · exact absurd (hij.trans hj) hi
    · simp [c, hi, hj]
  have hs_ne : s ≠ s1 := fun hEq ↦ absurd (congrArg Fin.val hEq) (by simp [s1])
  have hd_eq : d = c ∘ Equiv.swap s s1 := by
    ext i
    by_cases his : i = s
    · subst his
      simp [d, c, Equiv.swap_apply_left, hs_ne, show ¬ s1 ≤ i by simp [Fin.le_def, s1]]
    · by_cases his1 : i = s1
      · subst his1; simp [d, c, Equiv.swap_apply_right]
      · rw [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne his his1]
        have hiff : (i < s ∨ i = s1) ↔ i ≤ s :=
          ⟨fun h ↦ h.elim le_of_lt (fun hEq ↦ (his1 hEq).elim),
            fun hle ↦ Or.inl (lt_of_le_of_ne hle his)⟩
        simp [d, c, hiff]
  have hcd_eq : c + d = fun i ↦ if i < s then 2 else if i ≤ s1 then 1 else 0 := by
    ext i
    simp only [Pi.add_apply, c, d]
    by_cases hlt : i < s
    · simp [hlt, hlt.le]; norm_num
    · have hs_le : s ≤ i := le_of_not_gt hlt
      by_cases his : i = s
      · subst his
        simp [hs_ne, show i ≤ s1 by simp [Fin.le_def, s1]]
      · have hnot_le : ¬ i ≤ s := fun hle ↦ his (le_antisymm hle hs_le)
        by_cases his1 : i = s1
        · subst his1; simp [hlt, hnot_le]
        · have hnot_s1 : ¬ i ≤ s1 := by
            intro hle
            have hlt1 : (s : ℕ) < (i : ℕ) := lt_of_le_of_ne hs_le (fun h ↦ his (Fin.ext h.symm))
            have hle1 : (i : ℕ) ≤ (s1 : ℕ) := hle
            have hs1_val : (s1 : ℕ) = (s : ℕ) + 1 := rfl
            exact his1 (Fin.ext (by omega))
          simp [hlt, hnot_le, his1, hnot_s1]
  have hcd_anti : Antitone (c + d) := by
    rw [hcd_eq]
    intro i j hij
    by_cases hj1 : j < s
    · simp [lt_of_le_of_lt hij hj1, hj1]
    · by_cases hj2 : j ≤ s1
      · have hi2 : i ≤ s1 := hij.trans hj2
        by_cases hi1 : i < s <;> simp [hi1, hi2, hj1, hj2]
      · by_cases hi1 : i < s <;> by_cases hi2 : i ≤ s1 <;> simp [hi1, hi2, hj1, hj2]
  have hom_c : orderedMedianVec lam c = ∑ r : Fin m, lam r * c r :=
    orderedMedianVec_eq_sum_of_antitone lam hc_anti
  have hom_d : orderedMedianVec lam d = orderedMedianVec lam c := by
    rw [hd_eq, orderedMedianVec_comp_perm]
  have hom_cd : orderedMedianVec lam (c + d) =
      (∑ r : Fin m, lam r * c r) + ∑ r : Fin m, lam r * d r := by
    rw [orderedMedianVec_eq_sum_of_antitone lam hcd_anti]
    simp_rw [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  have hdiff : ∑ r : Fin m, lam r * d r = (∑ r : Fin m, lam r * c r) + (lam s1 - lam s) := by
    have hterm : ∀ r : Fin m, lam r * d r - lam r * c r =
        if r = s1 then lam s1 else if r = s then -lam s else 0 := by
      intro r
      by_cases hr1 : r = s1
      · subst hr1; simp [d, c, show ¬ s1 ≤ s by simp [Fin.le_def, s1]]
      · by_cases hrs : r = s
        · subst hrs; simp [d, c, hs_ne]
        · by_cases hle : r ≤ s
          · simp [d, c, hr1, hrs, lt_of_le_of_ne hle hrs, hle]
          · simp [d, c, hr1, hrs, show ¬ r < s from fun hlt ↦ hle hlt.le, hle]
    have hsum_diff : ∑ r : Fin m, (lam r * d r - lam r * c r) = lam s1 - lam s := by
      have hterm' : ∀ r : Fin m, lam r * d r - lam r * c r =
          (if r = s1 then lam s1 else 0) + (if r = s then -lam s else 0) := fun r ↦ by
        rw [hterm r]
        by_cases hr1 : r = s1
        · subst hr1; simp [hs_ne.symm]
        · simp [hr1]
      simp_rw [hterm', Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      ring
    rw [Finset.sum_sub_distrib] at hsum_diff
    linarith
  refine ⟨c, d, hc_nonneg, hd_nonneg, ?_⟩
  rw [hom_cd, hom_c, hom_d, hdiff]
  linarith

/-- Subadditivity of `orderedMedianVec lam` holds iff `lam` is non-increasing. -/
theorem orderedMedianVec_subadditive_iff_antitone {m : ℕ} {lam : Fin m → ℝ} :
    (∀ c d : Fin m → ℝ,
      orderedMedianVec lam (c + d) ≤ orderedMedianVec lam c + orderedMedianVec lam d) ↔
      Antitone lam := by
  refine ⟨fun hsub ↦ ?_, fun hanti ↦ orderedMedianVec_subadditive_of_antitone hanti⟩
  by_contra hnot
  obtain ⟨c, d, _, _, hlt⟩ := exists_nonneg_binary_subadd_violation hnot
  exact hlt.not_ge (hsub c d)

/-- Convexity of `orderedMedianVec lam` restricted to the nonnegative orthant holds iff `lam` is
non-increasing. -/
theorem orderedMedianVec_convexOn_nonneg_iff_antitone {m : ℕ} {lam : Fin m → ℝ} :
    ConvexOn ℝ {d : Fin m → ℝ | ∀ i : Fin m, 0 ≤ d i} (orderedMedianVec lam) ↔ Antitone lam := by
  constructor
  · intro hconv
    by_contra hnot
    obtain ⟨c, d, hc, hd, hlt⟩ := exists_nonneg_binary_subadd_violation hnot
    have hmid := hconv.2 hc hd (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
    have hsmul : orderedMedianVec lam ((1 / 2 : ℝ) • c + (1 / 2 : ℝ) • d) =
        (1 / 2 : ℝ) * orderedMedianVec lam (c + d) := by
      rw [← smul_add, orderedMedianVec_smul_right lam (by norm_num)]
    rw [hsmul] at hmid
    simp only [smul_eq_mul] at hmid
    linarith
  · intro hanti
    have hconv_univ := orderedMedianVec_convexOn_of_antitone hanti
    have hnonneg_conv : Convex ℝ {d : Fin m → ℝ | ∀ i : Fin m, 0 ≤ d i} :=
      fun _ hx _ hy _ _ ha hb _ i ↦ add_nonneg (mul_nonneg ha (hx i)) (mul_nonneg hb (hy i))
    exact hconv_univ.subset (Set.subset_univ _) hnonneg_conv

/-- Convexity of `orderedMedianVec lam` on `Fin m → ℝ` holds iff `lam` is non-increasing. -/
theorem orderedMedianVec_convexOn_iff_antitone {m : ℕ} {lam : Fin m → ℝ} :
    ConvexOn ℝ Set.univ (orderedMedianVec lam) ↔ Antitone lam := by
  constructor
  · intro hconv
    have hnonneg_conv : Convex ℝ {d : Fin m → ℝ | ∀ i : Fin m, 0 ≤ d i} :=
      fun _ hx _ hy _ _ ha hb _ i ↦ add_nonneg (mul_nonneg ha (hx i)) (mul_nonneg hb (hy i))
    exact orderedMedianVec_convexOn_nonneg_iff_antitone.1
      (hconv.subset (Set.subset_univ _) hnonneg_conv)
  · exact orderedMedianVec_convexOn_of_antitone

end VariationalAndConvexity

/-! ### Discrete `p`-Ordered Median Problem and canonical weight families -/

section DiscreteDomp

/-- Distance matrix induced by a finite point configuration `P : Fin m → X` in a pseudo-metric
space `X`. -/
def pointDistMatrix {X : Type*} [PseudoMetricSpace X] {m : ℕ} (P : Fin m → X) :
    Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i j ↦ dist (P i) (P j)

lemma pointDistMatrix_def {X : Type*} [PseudoMetricSpace X] {m : ℕ} (P : Fin m → X) :
    pointDistMatrix P = Matrix.of fun i j ↦ dist (P i) (P j) := rfl

@[simp, grind =]
lemma pointDistMatrix_apply {X : Type*} [PseudoMetricSpace X] {m : ℕ} (P : Fin m → X)
    (i j : Fin m) :
    pointDistMatrix P i j = dist (P i) (P j) := rfl

lemma pointDistMatrix_nonneg {X : Type*} [PseudoMetricSpace X] {m : ℕ} (P : Fin m → X)
    (i j : Fin m) : 0 ≤ pointDistMatrix P i j := dist_nonneg

lemma pointDistMatrix_diag {X : Type*} [PseudoMetricSpace X] {m : ℕ} (P : Fin m → X)
    (i : Fin m) : pointDistMatrix P i i = 0 := dist_self (P i)

lemma pointDistMatrix_symm {X : Type*} [PseudoMetricSpace X] {m : ℕ} (P : Fin m → X)
    (i j : Fin m) : pointDistMatrix P i j = pointDistMatrix P j i := dist_comm (P i) (P j)

lemma pointDistMatrix_triangle {X : Type*} [PseudoMetricSpace X] {m : ℕ} (P : Fin m → X)
    (i k j : Fin m) : pointDistMatrix P i j ≤ pointDistMatrix P i k + pointDistMatrix P k j :=
  dist_triangle (P i) (P k) (P j)

/-- Closest distance `d_j = \min_{c \in Q} d_{j c}` from point `j` to a nonempty center set
`Q ⊆ Fin m`. -/
def closestDist {m : ℕ} (d : Matrix (Fin m) (Fin m) ℝ) (Q : Finset (Fin m))
    (hQ : Q.Nonempty) (j : Fin m) : ℝ :=
  Q.inf' hQ (fun c ↦ d j c)

lemma closestDist_def {m : ℕ} (d : Matrix (Fin m) (Fin m) ℝ) (Q : Finset (Fin m))
    (hQ : Q.Nonempty) (j : Fin m) :
    closestDist d Q hQ j = Q.inf' hQ (fun c ↦ d j c) := rfl

@[simp, grind =]
lemma closestDist_apply {m : ℕ} (d : Matrix (Fin m) (Fin m) ℝ) (Q : Finset (Fin m))
    (hQ : Q.Nonempty) (j : Fin m) :
    closestDist d Q hQ j = Q.inf' hQ (fun c ↦ d j c) := rfl

lemma closestDist_le {m : ℕ} (d : Matrix (Fin m) (Fin m) ℝ) {Q : Finset (Fin m)}
    (hQ : Q.Nonempty) (j : Fin m) {c : Fin m} (hc : c ∈ Q) :
    closestDist d Q hQ j ≤ d j c :=
  Finset.inf'_le (fun c ↦ d j c) hc

lemma le_closestDist_iff {m : ℕ} (d : Matrix (Fin m) (Fin m) ℝ) {Q : Finset (Fin m)}
    (hQ : Q.Nonempty) (j : Fin m) {r : ℝ} :
    r ≤ closestDist d Q hQ j ↔ ∀ c ∈ Q, r ≤ d j c :=
  Finset.le_inf'_iff hQ (fun c ↦ d j c)

lemma closestDist_nonneg {m : ℕ} {d : Matrix (Fin m) (Fin m) ℝ}
    (hd : ∀ i k : Fin m, 0 ≤ d i k) {Q : Finset (Fin m)} (hQ : Q.Nonempty) (j : Fin m) :
    0 ≤ closestDist d Q hQ j :=
  (le_closestDist_iff d hQ j).2 fun c _ ↦ hd j c

lemma closestDist_eq_zero_of_mem {m : ℕ} {d : Matrix (Fin m) (Fin m) ℝ}
    {Q : Finset (Fin m)} (hQ : Q.Nonempty) {j : Fin m} (hj : j ∈ Q)
    (hdiag : d j j = 0) (hd : ∀ c ∈ Q, 0 ≤ d j c) :
    closestDist d Q hQ j = 0 :=
  le_antisymm ((closestDist_le d hQ j hj).trans_eq hdiag) ((le_closestDist_iff d hQ j).2 hd)

lemma exists_mem_eq_closestDist {m : ℕ} (d : Matrix (Fin m) (Fin m) ℝ)
    {Q : Finset (Fin m)} (hQ : Q.Nonempty) (j : Fin m) :
    ∃ c ∈ Q, d j c = closestDist d Q hQ j :=
  (Finset.exists_mem_eq_inf' hQ (fun c ↦ d j c)).imp fun _ hc ↦ ⟨hc.1, hc.2.symm⟩

lemma closestDist_mono_right {m : ℕ} (d : Matrix (Fin m) (Fin m) ℝ)
    {Q₁ Q₂ : Finset (Fin m)} (hQ₁ : Q₁.Nonempty) (hQ₂ : Q₂.Nonempty) (hsub : Q₁ ⊆ Q₂)
    (j : Fin m) :
    closestDist d Q₂ hQ₂ j ≤ closestDist d Q₁ hQ₁ j :=
  (le_closestDist_iff d hQ₁ j).2 fun _ hc ↦ closestDist_le d hQ₂ j (hsub hc)

/-- The ordered median objective `\mathrm{OM}_{\lambda}(Q)` of a nonempty center set `Q` for
distance matrix `d` and weight vector `lam`. -/
noncomputable def orderedMedian {m : ℕ} (d : Matrix (Fin m) (Fin m) ℝ)
    (lam : Fin m → ℝ) (Q : Finset (Fin m)) (hQ : Q.Nonempty) : ℝ :=
  orderedMedianVec lam (closestDist d Q hQ)

lemma orderedMedian_def {m : ℕ} (d : Matrix (Fin m) (Fin m) ℝ)
    (lam : Fin m → ℝ) (Q : Finset (Fin m)) (hQ : Q.Nonempty) :
    orderedMedian d lam Q hQ = orderedMedianVec lam (closestDist d Q hQ) := rfl

/-- Variational permutation formula (`eq:convexom`) for `orderedMedian d lam Q hQ`. -/
theorem orderedMedian_eq_sup'_perm {m : ℕ} (d : Matrix (Fin m) (Fin m) ℝ)
    {lam : Fin m → ℝ} (hlam : Antitone lam) (Q : Finset (Fin m)) (hQ : Q.Nonempty) :
    orderedMedian d lam Q hQ = Finset.univ.sup' Finset.univ_nonempty
      (fun σ : Equiv.Perm (Fin m) ↦ ∑ r, lam r * closestDist d Q hQ (σ r)) :=
  orderedMedianVec_eq_sup'_perm hlam (closestDist d Q hQ)

lemma orderedMedian_nonneg {m : ℕ} {d : Matrix (Fin m) (Fin m) ℝ}
    (hd : ∀ i k : Fin m, 0 ≤ d i k) {lam : Fin m → ℝ} (hlam : ∀ r : Fin m, 0 ≤ lam r)
    (Q : Finset (Fin m)) (hQ : Q.Nonempty) :
    0 ≤ orderedMedian d lam Q hQ :=
  orderedMedianVec_nonneg hlam fun j ↦ closestDist_nonneg hd hQ j

/-- Optimality predicate for the discrete `p`-ordered median problem (`p`-DOMP, Equation `eq:domp`):
`Q` has cardinality `p` and minimizes `\mathrm{OM}_{\lambda}(Q')` over all nonempty `p`-element
center subsets `Q' ⊆ Fin m`. -/
def IsDompOptimal {m : ℕ} (d : Matrix (Fin m) (Fin m) ℝ) (lam : Fin m → ℝ)
    (p : ℕ) (Q : Finset (Fin m)) : Prop :=
  Q.card = p ∧ ∃ hQ : Q.Nonempty,
    ∀ Q' : Finset (Fin m), Q'.card = p → ∀ hQ' : Q'.Nonempty,
      orderedMedian d lam Q hQ ≤ orderedMedian d lam Q' hQ'

lemma isDompOptimal_def {m : ℕ} (d : Matrix (Fin m) (Fin m) ℝ) (lam : Fin m → ℝ)
    (p : ℕ) (Q : Finset (Fin m)) :
    IsDompOptimal d lam p Q ↔ Q.card = p ∧ ∃ hQ : Q.Nonempty,
      ∀ Q' : Finset (Fin m), Q'.card = p → ∀ hQ' : Q'.Nonempty,
        orderedMedian d lam Q hQ ≤ orderedMedian d lam Q' hQ' := Iff.rfl

@[simp, grind =]
lemma isDompOptimal_iff {m : ℕ} (d : Matrix (Fin m) (Fin m) ℝ) (lam : Fin m → ℝ)
    (p : ℕ) (Q : Finset (Fin m)) :
    IsDompOptimal d lam p Q ↔ Q.card = p ∧ ∃ hQ : Q.Nonempty,
      ∀ Q' : Finset (Fin m), Q'.card = p → ∀ hQ' : Q'.Nonempty,
        orderedMedian d lam Q hQ ≤ orderedMedian d lam Q' hQ' := Iff.rfl

lemma IsDompOptimal.card {m : ℕ} {d : Matrix (Fin m) (Fin m) ℝ} {lam : Fin m → ℝ}
    {p : ℕ} {Q : Finset (Fin m)} (h : IsDompOptimal d lam p Q) : Q.card = p := h.1

lemma IsDompOptimal.nonempty {m : ℕ} {d : Matrix (Fin m) (Fin m) ℝ} {lam : Fin m → ℝ}
    {p : ℕ} {Q : Finset (Fin m)} (h : IsDompOptimal d lam p Q) : Q.Nonempty := h.2.1

lemma IsDompOptimal.le {m : ℕ} {d : Matrix (Fin m) (Fin m) ℝ} {lam : Fin m → ℝ}
    {p : ℕ} {Q : Finset (Fin m)} (h : IsDompOptimal d lam p Q) (hQ : Q.Nonempty)
    {Q' : Finset (Fin m)} (hQ'card : Q'.card = p) (hQ' : Q'.Nonempty) :
    orderedMedian d lam Q hQ ≤ orderedMedian d lam Q' hQ' :=
  h.2.2 Q' hQ'card hQ'

/-- Every finite discrete `p`-ordered median instance with `1 ≤ p ≤ m` admits an optimal `p`-center
subset `Q`. -/
theorem exists_isDompOptimal {m p : ℕ} (d : Matrix (Fin m) (Fin m) ℝ) (lam : Fin m → ℝ)
    (hp : 1 ≤ p) (hpm : p ≤ m) :
    ∃ Q : Finset (Fin m), IsDompOptimal d lam p Q := by
  classical
  let F : Finset (Finset (Fin m)) :=
    (Finset.univ : Finset (Finset (Fin m))).filter (fun Q ↦ Q.card = p)
  obtain ⟨Q₀, _, hQ₀⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin m)))
    (by simpa using hpm)
  have hF : F.Nonempty := ⟨Q₀, Finset.mem_filter.2 ⟨Finset.mem_univ _, hQ₀⟩⟩
  let obj : Finset (Fin m) → ℝ := fun Q ↦ if hQ : Q.Nonempty then orderedMedian d lam Q hQ else 0
  obtain ⟨Q, hQF, hQmin⟩ := Finset.exists_min_image F obj hF
  have hQcard : Q.card = p := (Finset.mem_filter.1 hQF).2
  have hQ : Q.Nonempty := Finset.card_pos.1 (by omega)
  refine ⟨Q, hQcard, hQ, fun Q' hQ'card hQ' ↦ ?_⟩
  have hQ'F : Q' ∈ F := Finset.mem_filter.2 ⟨Finset.mem_univ _, hQ'card⟩
  simpa [obj, hQ, hQ'] using hQmin Q' hQ'F

/-- Extremal weight basis vectors `\Lambda_i` given by `1` on `{0, ..., i}` and `0` beyond `i`. -/
def lambdaBasis (m : ℕ) (i : Fin m) : Fin m → ℝ :=
  fun j ↦ if j ≤ i then 1 else 0

lemma lambdaBasis_def (m : ℕ) (i : Fin m) :
    lambdaBasis m i = fun j ↦ if j ≤ i then 1 else 0 := rfl

@[simp, grind =]
lemma lambdaBasis_apply (m : ℕ) (i j : Fin m) :
    lambdaBasis m i j = if j ≤ i then 1 else 0 := rfl

lemma antitone_lambdaBasis (m : ℕ) (i : Fin m) : Antitone (lambdaBasis m i) := by
  intro r s hrs
  by_cases hr : r ≤ i
  · by_cases hs : s ≤ i <;> simp [lambdaBasis_apply, hr, hs]
  · simp [lambdaBasis_apply, hr, show ¬ s ≤ i from fun h ↦ hr (hrs.trans h)]

lemma lambdaBasis_nonneg (m : ℕ) (i j : Fin m) : 0 ≤ lambdaBasis m i j := by
  by_cases hj : j ≤ i <;> simp [lambdaBasis_apply, hj]

lemma lambdaBasis_zero (m : ℕ) [NeZero m] (i : Fin m) : lambdaBasis m i 0 = 1 := by
  simp [lambdaBasis_apply]

/-- Decomposition of any weight vector `lam` in the basis `lambdaBasis m`. -/
theorem sum_deltaWeight_smul_lambdaBasis {m : ℕ} (lam : Fin m → ℝ) :
    ∑ i : Fin m, deltaWeight lam i • lambdaBasis m i = lam := by
  ext j
  rw [Finset.sum_apply]
  have hterm : ∀ i : Fin m, (deltaWeight lam i • lambdaBasis m i) j =
      if j ≤ i then deltaWeight lam i else 0 := fun i ↦ by
    simp only [Pi.smul_apply, smul_eq_mul, lambdaBasis_apply]
    split_ifs <;> simp
  simp_rw [hterm, sum_ite_le_deltaWeight]

/-- Nonnegative conic combinations of `lambdaBasis m` coincide with non-increasing nonnegative
weight vectors. -/
theorem mem_conicComb_lambdaBasis_iff {m : ℕ} {lam : Fin m → ℝ} :
    (∃ c : Fin m → ℝ, (∀ i : Fin m, 0 ≤ c i) ∧ lam = ∑ i : Fin m, c i • lambdaBasis m i) ↔
      Antitone lam ∧ ∀ r : Fin m, 0 ≤ lam r := by
  constructor
  · rintro ⟨c, hc, rfl⟩
    refine ⟨fun r s hrs ↦ ?_, fun r ↦ ?_⟩
    · simp_rw [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      exact Finset.sum_le_sum fun i _ ↦
        mul_le_mul_of_nonneg_left (antitone_lambdaBasis m i hrs) (hc i)
    · simp_rw [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (hc i) (lambdaBasis_nonneg m i r)
  · rintro ⟨hanti, hnonneg⟩
    exact ⟨deltaWeight lam, fun i ↦ deltaWeight_nonneg_of_antitone_of_nonneg hanti hnonneg i,
      (sum_deltaWeight_smul_lambdaBasis lam).symm⟩

/-- Pointed cone hull characterization of non-increasing nonnegative weight vectors via
`lambdaBasis m`. -/
theorem mem_pointedCone_hull_lambdaBasis_iff {m : ℕ} {lam : Fin m → ℝ} :
    lam ∈ PointedCone.hull ℝ (Set.range (lambdaBasis m)) ↔
      Antitone lam ∧ ∀ r : Fin m, 0 ≤ lam r := by
  constructor
  · intro h
    let C : PointedCone ℝ (Fin m → ℝ) := {
      carrier := {w : Fin m → ℝ | Antitone w ∧ ∀ r : Fin m, 0 ≤ w r}
      zero_mem' := ⟨fun _ _ _ ↦ le_rfl, fun _ ↦ le_rfl⟩
      add_mem' := fun hx hy ↦ ⟨hx.1.add hy.1, fun r ↦ add_nonneg (hx.2 r) (hy.2 r)⟩
      smul_mem' := fun ⟨c, hc⟩ {x} hx ↦
        ⟨fun r s hrs ↦ mul_le_mul_of_nonneg_left (hx.1 hrs) hc, fun r ↦ mul_nonneg hc (hx.2 r)⟩
    }
    have hsub : Set.range (lambdaBasis m) ⊆ C := by
      rintro _ ⟨i, rfl⟩
      exact ⟨antitone_lambdaBasis m i, lambdaBasis_nonneg m i⟩
    exact Submodule.span_le.2 hsub h
  · rintro ⟨hanti, hnonneg⟩
    rw [← sum_deltaWeight_smul_lambdaBasis lam]
    refine Submodule.sum_mem _ fun i _ ↦ ?_
    exact (PointedCone.hull ℝ (Set.range (lambdaBasis m))).smul_mem
      (deltaWeight_nonneg_of_antitone_of_nonneg hanti hnonneg i) (PointedCone.subset_hull ⟨i, rfl⟩)

/-- Convex hull characterization of normalized non-increasing nonnegative weight vectors via
`lambdaBasis m`. -/
theorem mem_convexHull_lambdaBasis_iff {m : ℕ} [NeZero m] {lam : Fin m → ℝ} :
    lam ∈ convexHull ℝ (Set.range (lambdaBasis m)) ↔
      Antitone lam ∧ (∀ r : Fin m, 0 ≤ lam r) ∧ lam 0 = 1 := by
  constructor
  · intro h
    let S : Set (Fin m → ℝ) := {w : Fin m → ℝ | Antitone w ∧ (∀ r : Fin m, 0 ≤ w r) ∧ w 0 = 1}
    have hS_conv : Convex ℝ S := fun x hx y hy a b ha hb hab ↦
      ⟨fun r s hrs ↦ add_le_add (mul_le_mul_of_nonneg_left (hx.1 hrs) ha)
        (mul_le_mul_of_nonneg_left (hy.1 hrs) hb), fun r ↦ add_nonneg
        (mul_nonneg ha (hx.2.1 r)) (mul_nonneg hb (hy.2.1 r)),
        by simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hx.2.2, hy.2.2, mul_one, hab]⟩
    have hsub : Set.range (lambdaBasis m) ⊆ S := by
      rintro _ ⟨i, rfl⟩
      exact ⟨antitone_lambdaBasis m i, lambdaBasis_nonneg m i, lambdaBasis_zero m i⟩
    exact convexHull_min hsub hS_conv h
  · rintro ⟨hanti, hnonneg, h0⟩
    let c : Fin m → ℝ := deltaWeight lam
    have hc_nonneg : ∀ i ∈ (Finset.univ : Finset (Fin m)), 0 ≤ c i := fun i _ ↦
      deltaWeight_nonneg_of_antitone_of_nonneg hanti hnonneg i
    have hc_sum : ∑ i : Fin m, c i = 1 := by
      have hite : ∀ i : Fin m, c i = if (0 : Fin m) ≤ i then deltaWeight lam i else 0 := fun i ↦ by
        simp [c]
      simp_rw [hite, sum_ite_le_deltaWeight, h0]
    have hcm : (Finset.univ : Finset (Fin m)).centerMass c (lambdaBasis m) = lam := by
      rw [Finset.centerMass, hc_sum, inv_one, one_smul]
      exact sum_deltaWeight_smul_lambdaBasis lam
    rw [← hcm]
    exact Finset.centerMass_mem_convexHull _ hc_nonneg (hc_sum.symm ▸ zero_lt_one)
      fun i _ ↦ ⟨i, rfl⟩

/-- Weight vector `(1, ..., 1)` for the `p`-median problem (`M_p`). -/
def medianWeights (m : ℕ) : Fin m → ℝ := fun _ ↦ 1

lemma medianWeights_def (m : ℕ) : medianWeights m = fun _ : Fin m ↦ (1 : ℝ) := rfl

@[simp, grind =]
lemma medianWeights_apply (m : ℕ) (r : Fin m) : medianWeights m r = 1 := rfl

lemma antitone_medianWeights (m : ℕ) : Antitone (medianWeights m) := fun _ _ _ ↦ le_rfl

lemma medianWeights_nonneg (m : ℕ) (r : Fin m) : 0 ≤ medianWeights m r := zero_le_one

lemma sum_medianWeights (m : ℕ) : ∑ r : Fin m, medianWeights m r = m := by
  simp [medianWeights_apply]

/-- For `medianWeights m`, `orderedMedianVec` reduces to the sum of all entries. -/
theorem orderedMedianVec_medianWeights {m : ℕ} (d : Fin m → ℝ) :
    orderedMedianVec (medianWeights m) d = ∑ i : Fin m, d i := by
  rw [orderedMedianVec_def]
  simp [sum_sortedDescVec]

/-- For `medianWeights m`, `orderedMedian` equals the `p`-median total closest-distance
objective. -/
theorem orderedMedian_medianWeights {m : ℕ} (d : Matrix (Fin m) (Fin m) ℝ)
    (Q : Finset (Fin m)) (hQ : Q.Nonempty) :
    orderedMedian d (medianWeights m) Q hQ = ∑ j : Fin m, closestDist d Q hQ j :=
  orderedMedianVec_medianWeights (closestDist d Q hQ)

/-- Weight vector `(1, 0, ..., 0)` for the `p`-center problem (`C_p`). -/
def centerWeights (m : ℕ) : Fin m → ℝ :=
  fun r ↦ if (r : ℕ) = 0 then 1 else 0

lemma centerWeights_def (m : ℕ) :
    centerWeights m = fun r : Fin m ↦ if (r : ℕ) = 0 then (1 : ℝ) else 0 := rfl

@[simp, grind =]
lemma centerWeights_apply (m : ℕ) (r : Fin m) :
    centerWeights m r = if (r : ℕ) = 0 then 1 else 0 := rfl

lemma antitone_centerWeights (m : ℕ) : Antitone (centerWeights m) := by
  intro r s hrs
  by_cases hr : (r : ℕ) = 0
  · by_cases hs : (s : ℕ) = 0 <;> simp [centerWeights_apply, hr, hs]
  · have hs : (s : ℕ) ≠ 0 := by
      have hrs' : (r : ℕ) ≤ (s : ℕ) := hrs
      omega
    simp [centerWeights_apply, hr, hs]

lemma centerWeights_nonneg (m : ℕ) (r : Fin m) : 0 ≤ centerWeights m r := by
  by_cases hr : (r : ℕ) = 0 <;> simp [centerWeights_apply, hr]

lemma sum_centerWeights (m : ℕ) [NeZero m] : ∑ r : Fin m, centerWeights m r = 1 := by
  have hsingle : ∀ r : Fin m, centerWeights m r = if r = 0 then 1 else 0 := fun r ↦ by
    simp only [centerWeights_apply, Fin.val_eq_zero_iff]
  simp_rw [hsingle, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

lemma centerWeights_eq_lambdaBasis_zero (m : ℕ) [NeZero m] :
    centerWeights m = lambdaBasis m 0 := by
  ext r
  by_cases hr : r = 0
  · subst hr; simp [centerWeights_apply, lambdaBasis_apply]
  · have hr' : (r : ℕ) ≠ 0 := fun h ↦ hr (Fin.ext h)
    have hnot : ¬ r ≤ 0 := fun h ↦ hr (le_antisymm h (Fin.zero_le r))
    simp [centerWeights_apply, lambdaBasis_apply, hr', hnot]

/-- For `centerWeights m`, `orderedMedianVec` reduces to the maximum entry of `d`. -/
theorem orderedMedianVec_centerWeights {m : ℕ} [NeZero m] (d : Fin m → ℝ) :
    orderedMedianVec (centerWeights m) d = Finset.univ.sup' Finset.univ_nonempty d := by
  have hsingle : ∀ r : Fin m, centerWeights m r * sortedDescVec d r =
      if r = 0 then sortedDescVec d 0 else 0 := fun r ↦ by
    by_cases hr : r = 0
    · subst hr; simp [centerWeights_apply]
    · have hr' : (r : ℕ) ≠ 0 := fun h ↦ hr (Fin.ext h)
      simp [centerWeights_apply, hr, hr']
  rw [orderedMedianVec_def]
  simp_rw [hsingle, Finset.sum_ite_eq', Finset.mem_univ, ite_true, sortedDescVec_zero_eq_sup']

/-- For `centerWeights m`, `orderedMedian` equals the `p`-center maximum closest-distance
objective. -/
theorem orderedMedian_centerWeights {m : ℕ} [NeZero m] (d : Matrix (Fin m) (Fin m) ℝ)
    (Q : Finset (Fin m)) (hQ : Q.Nonempty) :
    orderedMedian d (centerWeights m) Q hQ =
      Finset.univ.sup' Finset.univ_nonempty (closestDist d Q hQ) :=
  orderedMedianVec_centerWeights (closestDist d Q hQ)

/-- Weight vector `(1, ..., 1, 0, ..., 0)` with `k` leading ones for the `p`-`k`-sum problem
(`S_p^k`). -/
def kSumWeights (m k : ℕ) : Fin m → ℝ :=
  fun r ↦ if (r : ℕ) < k then 1 else 0

lemma kSumWeights_def (m k : ℕ) :
    kSumWeights m k = fun r : Fin m ↦ if (r : ℕ) < k then (1 : ℝ) else 0 := rfl

@[simp, grind =]
lemma kSumWeights_apply (m k : ℕ) (r : Fin m) :
    kSumWeights m k r = if (r : ℕ) < k then 1 else 0 := rfl

lemma antitone_kSumWeights (m k : ℕ) : Antitone (kSumWeights m k) := by
  intro r s hrs
  by_cases hr : (r : ℕ) < k
  · by_cases hs : (s : ℕ) < k <;> simp [kSumWeights_apply, hr, hs]
  · have hs : ¬ (s : ℕ) < k := by
      have hrs' : (r : ℕ) ≤ (s : ℕ) := hrs
      omega
    simp [kSumWeights_apply, hr, hs]

lemma kSumWeights_nonneg (m k : ℕ) (r : Fin m) : 0 ≤ kSumWeights m k r := by
  by_cases hr : (r : ℕ) < k <;> simp [kSumWeights_apply, hr]

lemma sum_kSumWeights (m k : ℕ) : ∑ r : Fin m, kSumWeights m k r = (min k m : ℕ) := by
  simp_rw [kSumWeights_apply]
  rw [← Finset.sum_filter]
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
  have hcard : (Finset.univ.filter fun r : Fin m ↦ (r : ℕ) < k).card = min k m := by
    have hbij : (Finset.univ.filter fun r : Fin m ↦ (r : ℕ) < k).card =
        (Finset.range (min k m)).card := by
      refine Finset.card_bij (fun r _ ↦ (r : ℕ)) ?_ (fun _ _ _ _ hEq ↦ Fin.ext hEq) ?_
      · intro r hr
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
        exact Finset.mem_range.2 (lt_min hr r.isLt)
      · intro a ha
        rw [Finset.mem_range] at ha
        exact ⟨⟨a, lt_of_lt_of_le ha (min_le_right _ _)⟩,
          Finset.mem_filter.2 ⟨Finset.mem_univ _, lt_of_lt_of_le ha (min_le_left _ _)⟩, rfl⟩
    rw [hbij, Finset.card_range]
  exact_mod_cast hcard

lemma kSumWeights_eq_lambdaBasis {m k : ℕ} (hk0 : 0 < k) (hk : k ≤ m) :
    kSumWeights m k = lambdaBasis m ⟨k - 1, by omega⟩ := by
  ext r
  have hiff : (r : ℕ) < k ↔ r ≤ ⟨k - 1, by omega⟩ := by
    rw [Fin.le_def]; dsimp; omega
  simp only [kSumWeights_apply, lambdaBasis_apply, hiff]

@[simp]
lemma kSumWeights_one_eq_centerWeights (m : ℕ) : kSumWeights m 1 = centerWeights m := by
  ext r
  simp [kSumWeights_apply, centerWeights_apply]

@[simp]
lemma kSumWeights_self_eq_medianWeights (m : ℕ) : kSumWeights m m = medianWeights m := by
  ext r
  simp [kSumWeights_apply, medianWeights_apply, r.isLt]

/-- For `kSumWeights m (k + 1)` with `k < m`, `orderedMedianVec` equals `thetaSum ⟨k, hk⟩`. -/
theorem orderedMedianVec_kSumWeights_succ {m k : ℕ} (hk : k < m) (d : Fin m → ℝ) :
    orderedMedianVec (kSumWeights m (k + 1)) d = thetaSum ⟨k, hk⟩ d := by
  rw [orderedMedianVec_def, thetaSum_def]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hiff : (r : ℕ) < k + 1 ↔ r ≤ ⟨k, hk⟩ := by
    rw [Fin.le_def]; dsimp; omega
  simp [kSumWeights_apply, hiff]

/-- Weight vector `(1, \gamma, ..., \gamma)` for `p`-`\gamma`-centdian (`D_p^\gamma`). -/
def centdianWeights (m : ℕ) (γ : ℝ) : Fin m → ℝ :=
  fun r ↦ if (r : ℕ) = 0 then 1 else γ

lemma centdianWeights_def (m : ℕ) (γ : ℝ) :
    centdianWeights m γ = fun r : Fin m ↦ if (r : ℕ) = 0 then (1 : ℝ) else γ := rfl

@[simp, grind =]
lemma centdianWeights_apply (m : ℕ) (γ : ℝ) (r : Fin m) :
    centdianWeights m γ r = if (r : ℕ) = 0 then 1 else γ := rfl

lemma antitone_centdianWeights (m : ℕ) {γ : ℝ} (hγ : γ ≤ 1) :
    Antitone (centdianWeights m γ) := by
  intro r s hrs
  by_cases hr : (r : ℕ) = 0
  · by_cases hs : (s : ℕ) = 0 <;> simp [centdianWeights_apply, hr, hs, hγ]
  · have hs : (s : ℕ) ≠ 0 := by
      have hrs' : (r : ℕ) ≤ (s : ℕ) := hrs
      omega
    simp [centdianWeights_apply, hr, hs]

lemma centdianWeights_nonneg (m : ℕ) {γ : ℝ} (hγ : 0 ≤ γ) (r : Fin m) :
    0 ≤ centdianWeights m γ r := by
  by_cases hr : (r : ℕ) = 0 <;> simp [centdianWeights_apply, hr, hγ]

lemma centdianWeights_eq_smul_add (m : ℕ) (γ : ℝ) :
    centdianWeights m γ = (1 - γ) • centerWeights m + γ • medianWeights m := by
  ext r
  by_cases hr : (r : ℕ) = 0 <;> simp [centdianWeights_apply, centerWeights_apply,
    medianWeights_apply, hr]

@[simp]
lemma centdianWeights_zero (m : ℕ) : centdianWeights m 0 = centerWeights m := by
  ext r
  simp [centdianWeights_apply, centerWeights_apply]

@[simp]
lemma centdianWeights_one (m : ℕ) : centdianWeights m 1 = medianWeights m := by
  ext r
  simp [centdianWeights_apply, medianWeights_apply]

lemma sum_centdianWeights (m : ℕ) [NeZero m] (γ : ℝ) :
    ∑ r : Fin m, centdianWeights m γ r = 1 + ((m - 1 : ℕ) : ℝ) * γ := by
  rw [centdianWeights_eq_smul_add]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
    sum_centerWeights, sum_medianWeights]
  rw [Nat.cast_sub (NeZero.pos m), Nat.cast_one]
  ring

/-- For `centdianWeights m γ`, `orderedMedianVec` is the convex combination
`(1 - γ) max d + γ ∑ d`. -/
theorem orderedMedianVec_centdianWeights {m : ℕ} [NeZero m] (γ : ℝ) (d : Fin m → ℝ) :
    orderedMedianVec (centdianWeights m γ) d =
      (1 - γ) * Finset.univ.sup' Finset.univ_nonempty d + γ * ∑ i : Fin m, d i := by
  rw [centdianWeights_eq_smul_add, orderedMedianVec_add_left, orderedMedianVec_smul_left,
    orderedMedianVec_smul_left, orderedMedianVec_centerWeights, orderedMedianVec_medianWeights]

end DiscreteDomp

end Papers.arxiv_2510_09166
