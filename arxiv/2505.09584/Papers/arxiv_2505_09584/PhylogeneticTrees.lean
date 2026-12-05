module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shelby Cox, John Sabol, Roan Talbut, Ruriko
   Yoshida, "Tropical Fermat-Weber Points over Spaces of $M$-Ultrametrics", arXiv:2505.09584v1,
   https://arxiv.org/abs/2505.09584v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.RootedTree
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.Set.Card

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Phylogenetic Trees, Dissimilarity Matrices, and Safety-Radius Definitions

This module formalizes phylogenetic trees, dissimilarity and ultrametric matrix spaces, four-point
and three-point metric conditions, descendant-leaf cluster hierarchies, and distance-based
safety-radius predicates under standard Lean axioms on finite graph-theoretic tree carriers
(`SimpleGraph` with `SimpleGraph.IsTree`).

## Main declarations

- `Papers.arxiv_2505_09584.DissimilarityMatrix`, `Papers.arxiv_2505_09584.linfDist`,
  `Papers.arxiv_2505_09584.SatisfiesFourPointCondition`,
  `Papers.arxiv_2505_09584.IsUltrametricMatrix`: dissimilarity matrices $\mathcal{D}_p$,
  $\ell_\infty$ metric, four-point condition, and ultrametrics $\mathcal{U}_p$.
- `Papers.arxiv_2505_09584.RootedPhyloTree`, `Papers.arxiv_2505_09584.UnrootedPhyloTree`,
  `Papers.arxiv_2505_09584.SameTopology`, `Papers.arxiv_2505_09584.SameUnrootedTopology`:
  rooted and unrooted phylogenetic trees on `Fin p`, internal edges $E^\circ(T)$, binary tree
  topologies, path metrics $D_T$, four-point tree-metric theorem, equidistant ultrametricity, and
  descendant-leaf cluster isomorphism.
- `Papers.arxiv_2505_09584.HasTreeSafetyRadius`,
  `Papers.arxiv_2505_09584.HasUnrootedTreeSafetyRadius`,
  `Papers.arxiv_2505_09584.HasEquidistantHeightGapSafetyRadius`,
  `Papers.arxiv_2505_09584.HasEquidistantBranchSafetyRadius`: safety-radius predicates for
  rooted, unrooted, and equidistant distance-based phylogenetic reconstruction methods.

## Source correspondence

- Section 2.1 (`prototype.tex`, lines 170–239):
  `DissimilarityMatrix`, `linfDist`, `SatisfiesFourPointCondition`, `IsUltrametricMatrix`,
  `RootedPhyloTree`, `UnrootedPhyloTree`, `SameTopology`, `SameUnrootedTopology`,
  `HasTreeSafetyRadius`, `HasUnrootedTreeSafetyRadius`, `HasEquidistantHeightGapSafetyRadius`,
  `HasEquidistantBranchSafetyRadius`.

## Formalization Notes

- Section 2.1 (`prototype.tex`, line 214) defines the safety
  radius over binary rooted trees (`HasTreeSafetyRadius`), while also referencing unrooted Atteson
  bounds (`HasUnrootedTreeSafetyRadius`) and equidistant ultrametric scaling in cluster-gap units
  $2 \min_{e \in E^\circ(T)} l(e)$ (`HasEquidistantHeightGapSafetyRadius`) versus branch-length
  units $\min_{e \in E^\circ(T)} l(e)$ (`HasEquidistantBranchSafetyRadius`); all four predicates
  are formalized explicitly for downstream comparison in `SingleLinkageSafety.lean`.
-/

@[expose] public section

namespace Papers.arxiv_2505_09584

/-! ### Section 1: Dissimilarity Matrices, Four-Point Condition, and Ultrametrics -/

/-- A $p \times p$ dissimilarity matrix $D \in \mathcal{D}_p$: symmetric, non-negative, with zeros
on the diagonal. -/
structure DissimilarityMatrix (p : ℕ) where
  /-- Pairwise dissimilarity entry $D(i, j)$. -/
  entry : Fin p → Fin p → ℝ
  /-- Every entry is non-negative. -/
  nonneg : ∀ i j : Fin p, 0 ≤ entry i j
  /-- Every diagonal entry vanishes. -/
  diag_zero : ∀ i : Fin p, entry i i = 0
  /-- Pairwise dissimilarities are symmetric. -/
  symm : ∀ i j : Fin p, entry i j = entry j i

namespace DissimilarityMatrix
variable {p : ℕ}

/-- Coercion of a dissimilarity matrix to its entry function `Fin p → Fin p → ℝ`. -/
instance instCoeFun : CoeFun (DissimilarityMatrix p) (fun _ ↦ Fin p → Fin p → ℝ) := ⟨entry⟩

@[ext]
theorem ext {D₁ D₂ : DissimilarityMatrix p} (h : ∀ i j, D₁ i j = D₂ i j) : D₁ = D₂ := by
  cases D₁; cases D₂; congr; funext i j; exact h i j

@[simp]
theorem mk_apply (f : Fin p → Fin p → ℝ) (h₁ h₂ h₃) (i j : Fin p) :
    (⟨f, h₁, h₂, h₃⟩ : DissimilarityMatrix p) i j = f i j := by rfl

/-- Non-negativity of entries $0 \le D(i, j)$. -/
theorem apply_nonneg (D : DissimilarityMatrix p) (i j : Fin p) : 0 ≤ D i j := D.nonneg i j

@[simp]
theorem apply_self (D : DissimilarityMatrix p) (i : Fin p) : D i i = 0 := D.diag_zero i

/-- Symmetry $D(i, j) = D(j, i)$. -/
theorem apply_symm (D : DissimilarityMatrix p) (i j : Fin p) : D i j = D j i := D.symm i j

/-- The identically zero dissimilarity matrix on `Fin p`. -/
instance instZero : Zero (DissimilarityMatrix p) :=
  ⟨⟨fun _ _ ↦ 0, fun _ _ ↦ le_rfl, fun _ ↦ rfl, fun _ _ ↦ rfl⟩⟩

/-- Default inhabited instance via the zero dissimilarity matrix. -/
instance instInhabited : Inhabited (DissimilarityMatrix p) := ⟨0⟩

@[simp]
theorem zero_apply (i j : Fin p) : (0 : DissimilarityMatrix p) i j = 0 := by rfl

end DissimilarityMatrix

section MatrixSpaces
variable {p : ℕ}

/-- The $\ell_\infty$ distance $\|D_1 - D_2\|_\infty = \max_{i, j} |D_1(i, j) - D_2(i, j)|$ on
$\mathcal{D}_p$ (equal to $0$ when $p = 0$). -/
noncomputable def linfDist (D₁ D₂ : DissimilarityMatrix p) : ℝ :=
  if hp : 0 < p then
    (Finset.univ : Finset (Fin p × Fin p)).sup'
      (have : Nonempty (Fin p × Fin p) := ⟨(⟨0, hp⟩, ⟨0, hp⟩)⟩; Finset.univ_nonempty)
      (fun ij ↦ |D₁ ij.1 ij.2 - D₂ ij.1 ij.2|)
  else 0

theorem linfDist_def (D₁ D₂ : DissimilarityMatrix p) :
    linfDist D₁ D₂ = if hp : 0 < p then
      (Finset.univ : Finset (Fin p × Fin p)).sup'
        (have : Nonempty (Fin p × Fin p) := ⟨(⟨0, hp⟩, ⟨0, hp⟩)⟩; Finset.univ_nonempty)
        (fun ij ↦ |D₁ ij.1 ij.2 - D₂ ij.1 ij.2|)
    else 0 := by rfl

/-- Entrywise bound $|D_1(i, j) - D_2(i, j)| \le \|D_1 - D_2\|_\infty$. -/
theorem abs_sub_le_linfDist (D₁ D₂ : DissimilarityMatrix p) (i j : Fin p) :
    |D₁ i j - D₂ i j| ≤ linfDist D₁ D₂ := by
  rw [linfDist_def]; split_ifs with hp
  · exact Finset.le_sup' (fun ij : Fin p × Fin p ↦ |D₁ ij.1 ij.2 - D₂ ij.1 ij.2|)
      (Finset.mem_univ (i, j))
  · exact absurd i.pos hp

/-- Non-negativity $0 \le \|D_1 - D_2\|_\infty$. -/
theorem linfDist_nonneg (D₁ D₂ : DissimilarityMatrix p) : 0 ≤ linfDist D₁ D₂ := by
  rw [linfDist_def]; split_ifs with hp
  · exact (abs_nonneg _).trans (Finset.le_sup'
      (fun ij : Fin p × Fin p ↦ |D₁ ij.1 ij.2 - D₂ ij.1 ij.2|)
      (Finset.mem_univ (⟨0, hp⟩, ⟨0, hp⟩)))
  · exact le_rfl

/-- For $r \ge 0$, $\|D_1 - D_2\|_\infty \le r$ iff $|D_1(i, j) - D_2(i, j)| \le r$ for all
$i, j$. -/
theorem linfDist_le_iff {D₁ D₂ : DissimilarityMatrix p} {r : ℝ} (hr : 0 ≤ r) :
    linfDist D₁ D₂ ≤ r ↔ ∀ i j : Fin p, |D₁ i j - D₂ i j| ≤ r := by
  refine ⟨fun h i j ↦ (abs_sub_le_linfDist D₁ D₂ i j).trans h, fun h ↦ ?_⟩
  rw [linfDist_def]; split_ifs with hp
  · exact Finset.sup'_le _ _ fun ij _ ↦ h ij.1 ij.2
  · exact hr

/-- For $p > 0$, $\|D_1 - D_2\|_\infty < r$ iff $|D_1(i, j) - D_2(i, j)| < r$ for all $i, j$. -/
theorem linfDist_lt_iff (hp : 0 < p) {D₁ D₂ : DissimilarityMatrix p} {r : ℝ} :
    linfDist D₁ D₂ < r ↔ ∀ i j : Fin p, |D₁ i j - D₂ i j| < r := by
  rw [linfDist_def]; split_ifs; rw [Finset.sup'_lt_iff]
  exact ⟨fun h i j ↦ h (i, j) (Finset.mem_univ _), fun h ij _ ↦ h ij.1 ij.2⟩

@[simp]
theorem linfDist_self (D : DissimilarityMatrix p) : linfDist D D = 0 :=
  le_antisymm ((linfDist_le_iff le_rfl).mpr fun _ _ ↦ by simp) (linfDist_nonneg D D)

/-- Symmetry of the $\ell_\infty$ metric on $\mathcal{D}_p$. -/
theorem linfDist_comm (D₁ D₂ : DissimilarityMatrix p) : linfDist D₁ D₂ = linfDist D₂ D₁ := by
  refine le_antisymm ((linfDist_le_iff (linfDist_nonneg D₂ D₁)).mpr fun i j ↦ ?_)
    ((linfDist_le_iff (linfDist_nonneg D₁ D₂)).mpr fun i j ↦ ?_) <;>
  · rw [abs_sub_comm]; exact abs_sub_le_linfDist _ _ i j

/-- Triangle inequality for `linfDist` on $\mathcal{D}_p$. -/
theorem linfDist_triangle (D₁ D₂ D₃ : DissimilarityMatrix p) :
    linfDist D₁ D₃ ≤ linfDist D₁ D₂ + linfDist D₂ D₃ := by
  rw [linfDist_le_iff (add_nonneg (linfDist_nonneg D₁ D₂) (linfDist_nonneg D₂ D₃))]; intro i j
  exact (by ring_nf : |D₁ i j - D₃ i j| = |(D₁ i j - D₂ i j) + (D₂ i j - D₃ i j)|).trans_le
    ((abs_add_le _ _).trans (add_le_add (abs_sub_le_linfDist _ _ i j)
      (abs_sub_le_linfDist _ _ i j)))

/-- Identity of indiscernibles $\|D_1 - D_2\|_\infty = 0 \iff D_1 = D_2$. -/
theorem linfDist_eq_zero_iff (D₁ D₂ : DissimilarityMatrix p) : linfDist D₁ D₂ = 0 ↔ D₁ = D₂ :=
  ⟨fun h ↦ DissimilarityMatrix.ext fun i j ↦
    sub_eq_zero.mp (abs_nonpos_iff.mp ((abs_sub_le_linfDist D₁ D₂ i j).trans h.le)),
   fun h ↦ h ▸ linfDist_self D₁⟩

private lemma maxAchievedTwice_iff {a b c : ℝ} :
    ((a = b ∧ c ≤ a) ∨ (a = c ∧ b ≤ a) ∨ (b = c ∧ a ≤ b)) ↔
      a ≤ max b c ∧ b ≤ max a c ∧ c ≤ max a b := by
  refine ⟨?_, fun ⟨ha, hb, hc⟩ ↦ ?_⟩
  · rintro (⟨rfl, hca⟩ | ⟨rfl, hba⟩ | ⟨rfl, hab⟩)
    · exact ⟨le_max_left _ _, le_max_left _ _, hca.trans (le_max_left _ _)⟩
    · exact ⟨le_max_right _ _, hba.trans (le_max_left _ _), le_max_left _ _⟩
    · exact ⟨hab.trans (le_max_left _ _), le_max_right _ _, le_max_right _ _⟩
  · rcases le_max_iff.mp ha with hab | hac
    · have hcb : c ≤ b := by simpa [max_eq_right hab] using hc
      exact (le_max_iff.mp hb).elim (fun _ ↦ Or.inl ⟨by linarith, by linarith⟩)
        fun _ ↦ Or.inr (Or.inr ⟨by linarith, hab⟩)
    · have hbc : b ≤ c := by simpa [max_eq_right hac] using hb
      exact (le_max_iff.mp hc).elim (fun _ ↦ Or.inr (Or.inl ⟨by linarith, by linarith⟩))
        fun _ ↦ Or.inr (Or.inr ⟨by linarith, by linarith⟩)

/-- A dissimilarity matrix $D \in \mathcal{D}_p$ satisfies the *four-point condition* if for all
pairwise distinct $i, j, k, l$, the maximum of $D(i, j) + D(k, l)$, $D(i, k) + D(j, l)$, and
$D(i, l) + D(j, k)$ is achieved at least twice. -/
def SatisfiesFourPointCondition (D : DissimilarityMatrix p) : Prop :=
  ∀ ⦃i j k l : Fin p⦄, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
    let s₁ := D i j + D k l; let s₂ := D i k + D j l; let s₃ := D i l + D j k
    (s₁ = s₂ ∧ s₃ ≤ s₁) ∨ (s₁ = s₃ ∧ s₂ ≤ s₁) ∨ (s₂ = s₃ ∧ s₁ ≤ s₂)

theorem satisfiesFourPointCondition_def (D : DissimilarityMatrix p) :
    SatisfiesFourPointCondition D ↔
      ∀ ⦃i j k l : Fin p⦄, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
        let s₁ := D i j + D k l; let s₂ := D i k + D j l; let s₃ := D i l + D j k
        (s₁ = s₂ ∧ s₃ ≤ s₁) ∨ (s₁ = s₃ ∧ s₂ ≤ s₁) ∨ (s₂ = s₃ ∧ s₁ ≤ s₂) := by rfl

/-- Reformulation of `SatisfiesFourPointCondition` via pairwise-distinct max inequalities. -/
theorem satisfiesFourPointCondition_iff_distinct_le_max (D : DissimilarityMatrix p) :
    SatisfiesFourPointCondition D ↔
      ∀ ⦃i j k l : Fin p⦄, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
        D i j + D k l ≤ max (D i k + D j l) (D i l + D j k) := by
  refine ⟨fun h i j k l hij hik hil hjk hjl hkl ↦
    (maxAchievedTwice_iff.mp (h hij hik hil hjk hjl hkl)).1,
    fun h i j k l hij hik hil hjk hjl hkl ↦ maxAchievedTwice_iff.mpr
      ⟨h hij hik hil hjk hjl hkl, ?_, ?_⟩⟩
  · have h1 := h hik hij hil hjk.symm hkl hjl; rwa [D.apply_symm k j] at h1
  · have h2 := h hil hij hik hjl.symm hkl.symm hjk; rwa [D.apply_symm l j, D.apply_symm l k] at h2

/-- A dissimilarity matrix satisfies both the four-point condition and the triangle inequality iff
$D(i, j) + D(k, l) \le \max(D(i, k) + D(j, l), D(i, l) + D(j, k))$ holds for all (not necessarily
distinct) $i, j, k, l$. -/
theorem satisfiesFourPointCondition_and_triangle_iff_forall_le_max (D : DissimilarityMatrix p) :
    (SatisfiesFourPointCondition D ∧ ∀ i j k : Fin p, D i k ≤ D i j + D j k) ↔
      ∀ i j k l : Fin p, D i j + D k l ≤ max (D i k + D j l) (D i l + D j k) := by
  constructor
  · rintro ⟨h4, htri⟩ i j k l
    by_cases hij : i = j
    · subst hij; simp only [DissimilarityMatrix.apply_self, zero_add]
      exact (htri k i l).trans (by rw [D.apply_symm k i]; exact le_max_left _ _)
    by_cases hkl : k = l
    · subst hkl; simp only [DissimilarityMatrix.apply_self, add_zero]
      exact (htri i k j).trans (by rw [D.apply_symm k j]; exact le_max_left _ _)
    by_cases hik : i = k; · subst hik; exact le_max_of_le_right (by rw [D.apply_symm j i, add_comm])
    by_cases hil : i = l
    · subst hil; exact le_max_of_le_left (by rw [D.apply_symm k i, D.apply_symm j i, add_comm])
    by_cases hjk : j = k; · subst hjk; simp
    by_cases hjl : j = l; · subst hjl; simp [D.apply_symm k j]
    exact (satisfiesFourPointCondition_iff_distinct_le_max D).mp h4 hij hik hil hjk hjl hkl
  · intro hall; refine ⟨(satisfiesFourPointCondition_iff_distinct_le_max D).mpr
      fun _ _ _ _ _ _ _ _ _ _ ↦ hall _ _ _ _, fun i j k ↦ ?_⟩
    have h := hall i k j j; simp only [DissimilarityMatrix.apply_self, add_zero, max_self] at h
    rwa [D.apply_symm k j] at h

/-- A dissimilarity matrix $D \in \mathcal{D}_p$ is an *ultrametric* ($D \in \mathcal{U}_p$) if for
all pairwise distinct $i, j, k$, the maximum of $D(i, j)$, $D(i, k)$, $D(j, k)$ is achieved at
least twice (the three-point condition). -/
def IsUltrametricMatrix (D : DissimilarityMatrix p) : Prop :=
  ∀ ⦃i j k : Fin p⦄, i ≠ j → i ≠ k → j ≠ k →
    (D i j = D i k ∧ D j k ≤ D i j) ∨
      (D i j = D j k ∧ D i k ≤ D i j) ∨ (D i k = D j k ∧ D i j ≤ D i k)

theorem isUltrametricMatrix_def (D : DissimilarityMatrix p) :
    IsUltrametricMatrix D ↔
      ∀ ⦃i j k : Fin p⦄, i ≠ j → i ≠ k → j ≠ k →
        (D i j = D i k ∧ D j k ≤ D i j) ∨
          (D i j = D j k ∧ D i k ≤ D i j) ∨ (D i k = D j k ∧ D i j ≤ D i k) := by rfl

/-- Characterization of `IsUltrametricMatrix` via the unrestricted strong triangle inequality
$D(i, k) \le \max(D(i, j), D(j, k))$. -/
theorem isUltrametricMatrix_iff_le_max (D : DissimilarityMatrix p) :
    IsUltrametricMatrix D ↔ ∀ i j k : Fin p, D i k ≤ max (D i j) (D j k) := by
  constructor
  · intro h i j k
    by_cases hij : i = j; · subst hij; simp [D.apply_nonneg i k]
    by_cases hik : i = k; · subst hik; simp [D.apply_nonneg i j]
    by_cases hjk : j = k; · subst hjk; simp [D.apply_nonneg i j]
    exact (maxAchievedTwice_iff.mp (h hij hik hjk)).2.1
  · intro h i j k _ _ _
    refine maxAchievedTwice_iff.mpr ⟨by simpa [D.apply_symm k j] using h i k j, h i j k,
      by simpa [D.apply_symm j i, max_comm] using h j i k⟩

/-- Every ultrametric dissimilarity matrix satisfies the four-point condition. -/
theorem IsUltrametricMatrix.satisfiesFourPointCondition {D : DissimilarityMatrix p}
    (hD : IsUltrametricMatrix D) : SatisfiesFourPointCondition D := by
  have hu := (isUltrametricMatrix_iff_le_max D).mp hD
  refine ((satisfiesFourPointCondition_and_triangle_iff_forall_le_max D).mpr fun i j k l ↦ ?_).1
  have haux : ∀ a b c d : Fin p, D a b ≤ D a c →
      D a b + D c d ≤ max (D a c + D b d) (D a d + D b c) := fun a b c d hab ↦ by
    by_cases hcd : D c d ≤ D b d; · exact (add_le_add hab hcd).trans (le_max_left _ _)
    push Not at hcd
    have hcb : D c d ≤ D b c := (le_max_iff.mp (hu c b d)).elim
      (fun h1 ↦ by rwa [D.apply_symm c b] at h1) fun h2 ↦ by linarith
    by_cases had : D a b ≤ D a d; · exact (add_le_add had hcb).trans (le_max_right _ _)
    push Not at had
    have hbd : D a b ≤ D b d := (le_max_iff.mp (hu a d b)).elim
      (fun h1 ↦ by linarith) fun h2 ↦ by rwa [D.apply_symm d b] at h2
    have hac : D c d ≤ D a c := (le_max_iff.mp (hu c a d)).elim
      (fun h1 ↦ by rwa [D.apply_symm c a] at h1) fun h2 ↦ by linarith
    exact (add_le_add hbd hac).trans (by rw [add_comm]; exact le_max_left _ _)
  rcases le_max_iff.mp (hu i k j) with hik | hkj; · exact haux i j k l hik
  rw [D.apply_symm k j] at hkj
  simpa [D.apply_symm j i, D.apply_symm j k, D.apply_symm j l, add_comm, max_comm] using
    haux j i k l (by rwa [D.apply_symm j i])

end MatrixSpaces

/-! ### Section 2: Weighted Tree LCA, Rooted & Unrooted Phylogenetic Trees, and Path Metrics -/

section WeightedTreeHelpers
variable {V : Type*} {G : SimpleGraph V}

/-- Sum of edge weights `w` along the unique geodesic path between `u` and `v` in a tree `G`. -/
noncomputable def treePathDist (hG : G.IsTree) (w : Sym2 V → ℝ) (u v : V) : ℝ :=
  ((hG.uniquePath u v).edges.map w).sum

theorem treePathDist_def (hG : G.IsTree) (w : Sym2 V → ℝ) (u v : V) :
    treePathDist hG w u v = ((hG.uniquePath u v).edges.map w).sum := by rfl

@[simp]
theorem treePathDist_self (hG : G.IsTree) (w : Sym2 V → ℝ) (u : V) :
    treePathDist hG w u u = 0 := by simp [treePathDist]

/-- Symmetry of weighted geodesic path distance in a tree. -/
theorem treePathDist_comm (hG : G.IsTree) (w : Sym2 V → ℝ) (u v : V) :
    treePathDist hG w u v = treePathDist hG w v u := by
  simp only [treePathDist, ← hG.uniquePath_reverse u v, SimpleGraph.Walk.edges_reverse,
    List.map_reverse, List.sum_reverse]

/-- Non-negativity of `treePathDist` for non-negative edge weights. -/
theorem treePathDist_nonneg (hG : G.IsTree) {w : Sym2 V → ℝ}
    (hw : ∀ e ∈ G.edgeSet, 0 ≤ w e) (u v : V) : 0 ≤ treePathDist hG w u v :=
  List.sum_nonneg fun _ hx ↦ by
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
    exact hw e ((hG.uniquePath u v).edges_subset_edgeSet he)

/-- Additivity of `treePathDist` at any vertex on the unique path between `u` and `z`. -/
theorem treePathDist_add_of_mem_support (hG : G.IsTree) (w : Sym2 V → ℝ) {u v z : V}
    (hv : v ∈ (hG.uniquePath u z).support) :
    treePathDist hG w u v + treePathDist hG w v z = treePathDist hG w u z := by
  simp only [treePathDist, ← hG.uniquePath_append_of_mem_support hv,
    SimpleGraph.Walk.edges_append, List.map_append, List.sum_append]

/-- Weighted distance between adjacent vertices in a tree equals the weight of the edge between
them. -/
theorem treePathDist_adj (hG : G.IsTree) (w : Sym2 V → ℝ) {u v : V} (hadj : G.Adj u v) :
    treePathDist hG w u v = w s(u, v) := by
  have hp : hadj.toWalk.IsPath := SimpleGraph.Walk.IsPath.mk' (by simp [hadj.ne])
  rw [treePathDist_def, ← hG.uniquePath_eq_of_isPath hp]; simp

/-- Any two ancestors of a common vertex in a rooted tree are comparable under `IsAncestor`. -/
theorem isAncestor_total_of_isAncestor (hG : G.IsTree) {o x y a : V}
    (hx : hG.IsAncestor o x a) (hy : hG.IsAncestor o y a) :
    hG.IsAncestor o x y ∨ hG.IsAncestor o y x := by
  have hy_supp : y ∈ ((hG.uniquePath o x).append (hG.uniquePath x a)).support := by
    rwa [hG.uniquePath_append_of_mem_support hx]
  rcases (SimpleGraph.Walk.mem_support_append_iff _ _).mp hy_supp with hyx | hxa
  · exact Or.inr hyx
  · left; have h1 := hG.dist_add_dist_eq_of_mem_uniquePath_support hx
    have h2 := hG.dist_add_dist_eq_of_mem_uniquePath_support hy
    have h3 := hG.dist_add_dist_eq_of_mem_uniquePath_support hxa
    exact hG.isAncestor_iff_dist_add_dist_eq.mpr (by omega)

/-- Order-theoretic covering characterization of `IsChild` in a rooted tree. -/
theorem isChild_iff_isAncestor_cover (hG : G.IsTree) (o w v : V) :
    hG.IsChild o w v ↔ w ≠ v ∧ hG.IsAncestor o w v ∧
      ∀ z : V, hG.IsAncestor o w z → hG.IsAncestor o z v → z = w ∨ z = v := by
  refine ⟨fun h ↦ ⟨h.ne, h.isAncestor, fun z hwz hzv ↦ ?_⟩, fun ⟨hne, hwv, hcov⟩ ↦ ?_⟩
  · by_cases hzw : z = w; · exact Or.inl hzw
    by_cases hzv' : z = v; · exact Or.inr hzv'
    have h1 := hG.vertexLength_lt_of_isAncestor_ne hwz (Ne.symm hzw)
    have h2 := hG.vertexLength_lt_of_isAncestor_ne hzv hzv'
    have h3 := h.vertexLength_eq; omega
  · obtain ⟨c, ⟨huc, hvc⟩, -⟩ :=
      (hG.mem_sector_ne_iff_existsUnique_child (o := o) (u := w) (v := v)).mp ⟨hwv, hne.symm⟩
    exact (hcov c huc.isAncestor hvc).elim (fun hcw ↦ absurd hcw.symm huc.ne) (fun hcv ↦ hcv ▸ huc)

/-- Lowest common ancestor of `a` and `b` in a rooted tree `(G, o)`, chosen as the common ancestor
of maximal combinatorial depth from `o`. -/
noncomputable def treeLca [DecidableEq V] (hG : G.IsTree) (o a b : V) : V :=
  Classical.choose (Finset.exists_max_image (hG.ancestorFinset o a ∩ hG.ancestorFinset o b)
    (G.dist o) ⟨o, Finset.mem_inter.mpr ⟨hG.mem_ancestorFinset_iff.mpr (hG.isAncestor_root o a),
      hG.mem_ancestorFinset_iff.mpr (hG.isAncestor_root o b)⟩⟩)

/-- Universal property of `treeLca`: `z` is an ancestor of `treeLca hG o a b` iff `z` is a common
ancestor of `a` and `b`. -/
theorem isAncestor_treeLca_iff [DecidableEq V] (hG : G.IsTree) (o a b z : V) :
    hG.IsAncestor o z (treeLca hG o a b) ↔ hG.IsAncestor o z a ∧ hG.IsAncestor o z b := by
  have hspec := Classical.choose_spec (Finset.exists_max_image
    (hG.ancestorFinset o a ∩ hG.ancestorFinset o b) (G.dist o)
    ⟨o, Finset.mem_inter.mpr ⟨hG.mem_ancestorFinset_iff.mpr (hG.isAncestor_root o a),
      hG.mem_ancestorFinset_iff.mpr (hG.isAncestor_root o b)⟩⟩)
  change hG.IsAncestor o z (Classical.choose _) ↔ _; set m := Classical.choose _
  have hm_a : hG.IsAncestor o m a := hG.mem_ancestorFinset_iff.mp (Finset.mem_inter.mp hspec.1).1
  have hm_b : hG.IsAncestor o m b := hG.mem_ancestorFinset_iff.mp (Finset.mem_inter.mp hspec.1).2
  refine ⟨fun hzm ↦ ⟨hG.isAncestor_trans hzm hm_a, hG.isAncestor_trans hzm hm_b⟩,
    fun ⟨hza, hzb⟩ ↦ (isAncestor_total_of_isAncestor hG hza hm_a).elim id fun hmz ↦ ?_⟩
  by_cases hmz_eq : m = z; · subst hmz_eq; exact hG.isAncestor_refl o m
  have hlt := hG.vertexLength_lt_of_isAncestor_ne hmz hmz_eq
  rw [SimpleGraph.vertexLength_def, SimpleGraph.vertexLength_def] at hlt
  have hle := hspec.2 z (Finset.mem_inter.mpr
    ⟨hG.mem_ancestorFinset_iff.mpr hza, hG.mem_ancestorFinset_iff.mpr hzb⟩); omega

/-- `treeLca hG o a b` is an ancestor of `a`. -/
theorem treeLca_isAncestor_left [DecidableEq V] (hG : G.IsTree) (o a b : V) :
    hG.IsAncestor o (treeLca hG o a b) a :=
  ((isAncestor_treeLca_iff hG o a b _).mp (hG.isAncestor_refl o _)).1

/-- `treeLca hG o a b` is an ancestor of `b`. -/
theorem treeLca_isAncestor_right [DecidableEq V] (hG : G.IsTree) (o a b : V) :
    hG.IsAncestor o (treeLca hG o a b) b :=
  ((isAncestor_treeLca_iff hG o a b _).mp (hG.isAncestor_refl o _)).2

/-- `treeLca hG o a b` lies on the unique geodesic path between `a` and `b`. -/
theorem treeLca_mem_uniquePath_support [DecidableEq V] (hG : G.IsTree) (o a b : V) :
    treeLca hG o a b ∈ (hG.uniquePath a b).support := by
  set m := treeLca hG o a b
  have hma : m ∈ (hG.uniquePath o a).support := treeLca_isAncestor_left hG o a b
  have hmb : m ∈ (hG.uniquePath o b).support := treeLca_isAncestor_right hG o a b
  have hp_nodup : ((hG.uniquePath a m).append (hG.uniquePath m b)).support.Nodup := by
    rw [SimpleGraph.Walk.support_append, List.nodup_append']
    refine ⟨(hG.uniquePath_isPath a m).support_nodup,
      (hG.uniquePath_isPath m b).support_nodup.tail, fun z hz₁ hz₂ ↦ ?_⟩
    have hz_ma : z ∈ (hG.uniquePath m a).support := by
      rwa [← hG.uniquePath_reverse m a, SimpleGraph.Walk.support_reverse, List.mem_reverse] at hz₁
    have hz_oa : hG.IsAncestor o z a := by
      rw [SimpleGraph.IsTree.isAncestor_def, ← hG.uniquePath_append_of_mem_support hma]
      exact (SimpleGraph.Walk.mem_support_append_iff _ _).mpr (Or.inr hz_ma)
    have hz_ob : hG.IsAncestor o z b := by
      rw [SimpleGraph.IsTree.isAncestor_def, ← hG.uniquePath_append_of_mem_support hmb]
      exact (SimpleGraph.Walk.mem_support_append_iff _ _).mpr (Or.inr (List.mem_of_mem_tail hz₂))
    have hzm : hG.IsAncestor o z m := (isAncestor_treeLca_iff hG o a b z).mpr ⟨hz_oa, hz_ob⟩
    have hmz : hG.IsAncestor o m z := by
      have h1 := hG.dist_add_dist_eq_of_mem_uniquePath_support hma
      have h2 := hG.dist_add_dist_eq_of_mem_uniquePath_support hz_ma
      have h3 := hG.dist_add_dist_eq_of_mem_uniquePath_support hz_oa
      exact hG.isAncestor_iff_dist_add_dist_eq.mpr (by omega)
    rw [← hG.isAncestor_antisymm hmz hzm] at hz₂
    have hnot : ∀ {u v : V} (p : G.Walk u v), p.IsPath → u ∉ p.support.tail
      | _, _, .nil, _ => by simp
      | _, _, .cons _ _, hp => (List.nodup_cons.mp hp.support_nodup).1
    exact hnot (hG.uniquePath m b) (hG.uniquePath_isPath m b) hz₂
  rw [← hG.uniquePath_eq_of_isPath (SimpleGraph.Walk.IsPath.mk' hp_nodup)]
  exact (SimpleGraph.Walk.mem_support_append_iff _ _).mpr
    (Or.inl (hG.uniquePath a m).end_mem_support)

/-- Root-LCA distance identity $d(a, b) = d(o, a) + d(o, b) - 2 d(o, \mathrm{lca}_o(a, b))$. -/
theorem treePathDist_eq_add_sub_two_mul_treeLca [DecidableEq V] (hG : G.IsTree)
    (w : Sym2 V → ℝ) (o a b : V) :
    treePathDist hG w a b = treePathDist hG w o a + treePathDist hG w o b -
      2 * treePathDist hG w o (treeLca hG o a b) := by
  linarith [treePathDist_add_of_mem_support hG w (treeLca_isAncestor_left hG o a b),
    treePathDist_add_of_mem_support hG w (treeLca_isAncestor_right hG o a b),
    treePathDist_add_of_mem_support hG w (treeLca_mem_uniquePath_support hG o a b),
    treePathDist_comm hG w a (treeLca hG o a b)]

/-- Monotonicity of root distance along `IsAncestor` under non-negative edge weights. -/
theorem treePathDist_le_of_isAncestor (hG : G.IsTree) {w : Sym2 V → ℝ}
    (hw : ∀ e ∈ G.edgeSet, 0 ≤ w e) {o x y : V} (hxy : hG.IsAncestor o x y) :
    treePathDist hG w o x ≤ treePathDist hG w o y := by
  linarith [treePathDist_add_of_mem_support hG w hxy, treePathDist_nonneg hG hw x y]

private lemma treePathDist_four_point_le_max (hG : G.IsTree) {w : Sym2 V → ℝ}
    (hw : ∀ e ∈ G.edgeSet, 0 ≤ w e) (u v x y : V) :
    treePathDist hG w u v + treePathDist hG w x y ≤
      max (treePathDist hG w u x + treePathDist hG w v y)
          (treePathDist hG w u y + treePathDist hG w v x) := by
  classical
  have hxy := treePathDist_eq_add_sub_two_mul_treeLca hG w u x y
  have hvy := treePathDist_eq_add_sub_two_mul_treeLca hG w u v y
  have hvx := treePathDist_eq_add_sub_two_mul_treeLca hG w u v x
  rcases isAncestor_total_of_isAncestor hG
      (treeLca_isAncestor_left hG u v y) (treeLca_isAncestor_left hG u v x) with h12 | h21
  · have hm : hG.IsAncestor u (treeLca hG u v y) (treeLca hG u x y) :=
      (isAncestor_treeLca_iff hG u x y _).mpr
        ⟨hG.isAncestor_trans h12 (treeLca_isAncestor_right hG u v x),
         treeLca_isAncestor_right hG u v y⟩
    exact le_max_of_le_left (by linarith [treePathDist_le_of_isAncestor hG hw hm])
  · have hm : hG.IsAncestor u (treeLca hG u v x) (treeLca hG u x y) :=
      (isAncestor_treeLca_iff hG u x y _).mpr
        ⟨treeLca_isAncestor_right hG u v x,
         hG.isAncestor_trans h21 (treeLca_isAncestor_right hG u v y)⟩
    exact le_max_of_le_right (by linarith [treePathDist_le_of_isAncestor hG hw hm])

end WeightedTreeHelpers

/-- A rooted phylogenetic tree on $p$ leaves (`Fin p`) with non-negatively weighted edges. -/
structure RootedPhyloTree (p : ℕ) : Type where
  /-- Total number of vertices of the tree. -/
  numVertices : ℕ
  /-- Underlying unweighted simple graph on `Fin numVertices`. -/
  graph : SimpleGraph (Fin numVertices)
  /-- Proof that `graph` is connected and acyclic. -/
  isTree : graph.IsTree
  /-- Distinguished root vertex. -/
  root : Fin numVertices
  /-- Injective labeling of the $p$ leaves into `Fin numVertices`. -/
  leaf : Fin p ↪ Fin numVertices
  /-- The root is not a labeled leaf. -/
  root_not_leaf : root ∉ Set.range leaf
  /-- Every leaf has degree $1$. -/
  ncard_neighborSet_leaf : ∀ i : Fin p, (graph.neighborSet (leaf i)).ncard = 1
  /-- When $p \ge 2$, the root has degree at least $2$. -/
  two_le_ncard_neighborSet_root : 2 ≤ p → 2 ≤ (graph.neighborSet root).ncard
  /-- Every non-root, non-leaf vertex has degree at least $3$ (at least two non-parent edges). -/
  three_le_ncard_neighborSet_internal :
    ∀ v : Fin numVertices, v ≠ root → v ∉ Set.range leaf → 3 ≤ (graph.neighborSet v).ncard
  /-- Edge weight function on `Sym2 (Fin numVertices)`. -/
  edgeWeight : Sym2 (Fin numVertices) → ℝ
  /-- Every edge of `graph` has non-negative weight. -/
  edgeWeight_nonneg : ∀ e ∈ graph.edgeSet, 0 ≤ edgeWeight e

namespace RootedPhyloTree
variable {p : ℕ}

/-- The set $E^\circ(T)$ of internal edges of $T$: edges of $T$ incident to no leaf. -/
def internalEdges (T : RootedPhyloTree p) : Set (Sym2 (Fin T.numVertices)) :=
  {e ∈ T.graph.edgeSet | ∀ i : Fin p, T.leaf i ∉ e}

theorem internalEdges_def (T : RootedPhyloTree p) :
    T.internalEdges = {e ∈ T.graph.edgeSet | ∀ i : Fin p, T.leaf i ∉ e} := by rfl

@[simp, grind =]
theorem mem_internalEdges_iff (T : RootedPhyloTree p) (e : Sym2 (Fin T.numVertices)) :
    e ∈ T.internalEdges ↔ e ∈ T.graph.edgeSet ∧ ∀ i : Fin p, T.leaf i ∉ e := by rfl

/-- Minimum internal edge weight $\min_{e \in E^\circ(T)} l(e)$, defaulting to $0$ when
$E^\circ(T) = \emptyset$. -/
noncomputable def minInternalEdgeWeight (T : RootedPhyloTree p) : ℝ :=
  @ite ℝ T.internalEdges.Nonempty (Classical.propDecidable _)
    (sInf (T.edgeWeight '' T.internalEdges)) 0

theorem minInternalEdgeWeight_def (T : RootedPhyloTree p) :
    T.minInternalEdgeWeight = @ite ℝ T.internalEdges.Nonempty (Classical.propDecidable _)
      (sInf (T.edgeWeight '' T.internalEdges)) 0 := by rfl

/-- When $E^\circ(T)$ is nonempty, `minInternalEdgeWeight` equals $\inf_{e \in E^\circ(T)} l(e)$. -/
theorem minInternalEdgeWeight_eq_sInf (T : RootedPhyloTree p) (hne : T.internalEdges.Nonempty) :
    T.minInternalEdgeWeight = sInf (T.edgeWeight '' T.internalEdges) := by
  rw [minInternalEdgeWeight_def]; split_ifs; rfl

/-- When $E^\circ(T) = \emptyset$, `minInternalEdgeWeight` equals $0$. -/
theorem minInternalEdgeWeight_eq_zero_of_not_nonempty (T : RootedPhyloTree p)
    (hemp : ¬ T.internalEdges.Nonempty) : T.minInternalEdgeWeight = 0 := by
  rw [minInternalEdgeWeight_def]; exact @ite_eq_right_iff ℝ _ (Classical.propDecidable _) _ _ |>.mpr
    fun h ↦ absurd h hemp

/-- Every internal edge has weight at least `T.minInternalEdgeWeight`. -/
theorem minInternalEdgeWeight_le (T : RootedPhyloTree p) {e : Sym2 (Fin T.numVertices)}
    (he : e ∈ T.internalEdges) : T.minInternalEdgeWeight ≤ T.edgeWeight e := by
  rw [T.minInternalEdgeWeight_eq_sInf ⟨e, he⟩]
  exact csInf_le (T.internalEdges.toFinite.image T.edgeWeight).bddBelow ⟨e, he, rfl⟩

/-- When $E^\circ(T)$ is nonempty, some internal edge attains `T.minInternalEdgeWeight`. -/
theorem exists_mem_internalEdges_eq_minInternalEdgeWeight (T : RootedPhyloTree p)
    (hne : T.internalEdges.Nonempty) :
    ∃ e ∈ T.internalEdges, T.edgeWeight e = T.minInternalEdgeWeight := by
  rw [T.minInternalEdgeWeight_eq_sInf hne]
  exact Set.Nonempty.csInf_mem (hne.image T.edgeWeight)
    (T.internalEdges.toFinite.image T.edgeWeight)

/-- Non-negativity $0 \le \min_{e \in E^\circ(T)} l(e)$. -/
theorem minInternalEdgeWeight_nonneg (T : RootedPhyloTree p) : 0 ≤ T.minInternalEdgeWeight := by
  by_cases hne : T.internalEdges.Nonempty
  · obtain ⟨e, he, heq⟩ := T.exists_mem_internalEdges_eq_minInternalEdgeWeight hne
    exact heq ▸ T.edgeWeight_nonneg e he.1
  · exact (T.minInternalEdgeWeight_eq_zero_of_not_nonempty hne).ge

/-- A rooted phylogenetic tree $T$ is *binary* if its root has degree $2$ and every other non-leaf
vertex has degree $3$. -/
def IsBinary (T : RootedPhyloTree p) : Prop :=
  (T.graph.neighborSet T.root).ncard = 2 ∧
    ∀ v : Fin T.numVertices, v ≠ T.root → v ∉ Set.range T.leaf →
      (T.graph.neighborSet v).ncard = 3

theorem isBinary_def (T : RootedPhyloTree p) :
    T.IsBinary ↔ (T.graph.neighborSet T.root).ncard = 2 ∧
      ∀ v : Fin T.numVertices, v ≠ T.root → v ∉ Set.range T.leaf →
        (T.graph.neighborSet v).ncard = 3 := by rfl

/-- Weighted path distance between two vertices $u, v$ along `T.isTree.uniquePath u v`. -/
noncomputable def pathDist (T : RootedPhyloTree p) (u v : Fin T.numVertices) : ℝ :=
  treePathDist T.isTree T.edgeWeight u v

theorem pathDist_def (T : RootedPhyloTree p) (u v : Fin T.numVertices) :
    T.pathDist u v = ((T.isTree.uniquePath u v).edges.map T.edgeWeight).sum := by rfl

theorem pathDist_eq_treePathDist (T : RootedPhyloTree p) (u v : Fin T.numVertices) :
    T.pathDist u v = treePathDist T.isTree T.edgeWeight u v := by rfl

@[simp]
theorem pathDist_self (T : RootedPhyloTree p) (u : Fin T.numVertices) :
    T.pathDist u u = 0 := treePathDist_self T.isTree T.edgeWeight u

/-- Symmetry of `pathDist`. -/
theorem pathDist_comm (T : RootedPhyloTree p) (u v : Fin T.numVertices) :
    T.pathDist u v = T.pathDist v u := treePathDist_comm T.isTree T.edgeWeight u v

/-- Non-negativity of `pathDist`. -/
theorem pathDist_nonneg (T : RootedPhyloTree p) (u v : Fin T.numVertices) :
    0 ≤ T.pathDist u v := treePathDist_nonneg T.isTree T.edgeWeight_nonneg u v

/-- Monotonicity of root-to-vertex `pathDist` along `IsAncestor`. -/
theorem pathDist_le_of_isAncestor (T : RootedPhyloTree p) {x y : Fin T.numVertices}
    (hxy : T.isTree.IsAncestor T.root x y) : T.pathDist T.root x ≤ T.pathDist T.root y :=
  treePathDist_le_of_isAncestor T.isTree T.edgeWeight_nonneg hxy

/-- Stepping from a parent `u` to a child `v` adds `T.edgeWeight s(u, v)` to the root distance. -/
theorem pathDist_child (T : RootedPhyloTree p) {u v : Fin T.numVertices}
    (hc : T.isTree.IsChild T.root u v) :
    T.pathDist T.root v = T.pathDist T.root u + T.edgeWeight s(u, v) := by
  rw [pathDist_eq_treePathDist, pathDist_eq_treePathDist,
    ← treePathDist_add_of_mem_support T.isTree T.edgeWeight hc.isAncestor,
    treePathDist_adj T.isTree T.edgeWeight hc.adj]

/-- Lowest common ancestor of `u` and `v` relative to `T.root`. -/
noncomputable def lca (T : RootedPhyloTree p) (u v : Fin T.numVertices) : Fin T.numVertices :=
  treeLca T.isTree T.root u v

theorem lca_def (T : RootedPhyloTree p) (u v : Fin T.numVertices) :
    T.lca u v = treeLca T.isTree T.root u v := by rfl

/-- Universal property of `T.lca u v`. -/
theorem isAncestor_lca_iff (T : RootedPhyloTree p) (u v z : Fin T.numVertices) :
    T.isTree.IsAncestor T.root z (T.lca u v) ↔
      T.isTree.IsAncestor T.root z u ∧ T.isTree.IsAncestor T.root z v :=
  isAncestor_treeLca_iff T.isTree T.root u v z

/-- `T.lca u v` is an ancestor of `u`. -/
theorem lca_isAncestor_left (T : RootedPhyloTree p) (u v : Fin T.numVertices) :
    T.isTree.IsAncestor T.root (T.lca u v) u :=
  treeLca_isAncestor_left T.isTree T.root u v

/-- `T.lca u v` is an ancestor of `v`. -/
theorem lca_isAncestor_right (T : RootedPhyloTree p) (u v : Fin T.numVertices) :
    T.isTree.IsAncestor T.root (T.lca u v) v :=
  treeLca_isAncestor_right T.isTree T.root u v

/-- Root-LCA decomposition of `T.pathDist u v`. -/
theorem pathDist_eq_add_sub_two_mul_lca (T : RootedPhyloTree p) (u v : Fin T.numVertices) :
    T.pathDist u v = T.pathDist T.root u + T.pathDist T.root v -
      2 * T.pathDist T.root (T.lca u v) :=
  treePathDist_eq_add_sub_two_mul_treeLca T.isTree T.edgeWeight T.root u v

/-- The tree metric $D_T \in \mathcal{D}_p$ induced on the leaves `Fin p` of $T$. -/
noncomputable def treeMetric (T : RootedPhyloTree p) : DissimilarityMatrix p where
  entry i j := T.pathDist (T.leaf i) (T.leaf j)
  nonneg i j := T.pathDist_nonneg (T.leaf i) (T.leaf j)
  diag_zero i := T.pathDist_self (T.leaf i)
  symm i j := T.pathDist_comm (T.leaf i) (T.leaf j)

@[simp]
theorem treeMetric_apply (T : RootedPhyloTree p) (i j : Fin p) :
    T.treeMetric i j = T.pathDist (T.leaf i) (T.leaf j) := by rfl

/-- Every rooted phylogenetic tree metric satisfies the four-point condition. -/
theorem satisfiesFourPointCondition_treeMetric (T : RootedPhyloTree p) :
    SatisfiesFourPointCondition T.treeMetric :=
  ((satisfiesFourPointCondition_and_triangle_iff_forall_le_max T.treeMetric).mpr fun i j k l ↦
    treePathDist_four_point_le_max T.isTree T.edgeWeight_nonneg
      (T.leaf i) (T.leaf j) (T.leaf k) (T.leaf l)).1

/-- A rooted phylogenetic tree $T$ is *equidistant* if all root-to-leaf path lengths are equal. -/
def IsEquidistant (T : RootedPhyloTree p) : Prop :=
  ∃ h : ℝ, ∀ i : Fin p, T.pathDist T.root (T.leaf i) = h

theorem isEquidistant_def (T : RootedPhyloTree p) :
    T.IsEquidistant ↔ ∃ h : ℝ, ∀ i : Fin p, T.pathDist T.root (T.leaf i) = h := by rfl

/-- The tree metric of any equidistant rooted phylogenetic tree is an ultrametric. -/
theorem IsEquidistant.isUltrametricMatrix_treeMetric {T : RootedPhyloTree p}
    (hT : T.IsEquidistant) : IsUltrametricMatrix T.treeMetric := by
  obtain ⟨h, hh⟩ := hT; rw [isUltrametricMatrix_iff_le_max]; intro i j k
  have hform : ∀ a b : Fin p, T.treeMetric a b =
      2 * h - 2 * T.pathDist T.root (T.lca (T.leaf a) (T.leaf b)) := fun a b ↦ by
    have heq := T.pathDist_eq_add_sub_two_mul_lca (T.leaf a) (T.leaf b)
    rw [T.treeMetric_apply, heq, hh a, hh b]; ring
  rw [hform i k, hform i j, hform j k]
  rcases isAncestor_total_of_isAncestor T.isTree
      (treeLca_isAncestor_right T.isTree T.root (T.leaf i) (T.leaf j))
      (treeLca_isAncestor_left T.isTree T.root (T.leaf j) (T.leaf k)) with h12 | h21
  · have hm : T.isTree.IsAncestor T.root (T.lca (T.leaf i) (T.leaf j))
        (T.lca (T.leaf i) (T.leaf k)) :=
      (T.isAncestor_lca_iff (T.leaf i) (T.leaf k) _).mpr
        ⟨treeLca_isAncestor_left T.isTree T.root (T.leaf i) (T.leaf j),
         T.isTree.isAncestor_trans h12
           (treeLca_isAncestor_right T.isTree T.root (T.leaf j) (T.leaf k))⟩
    exact le_max_of_le_left (by linarith [T.pathDist_le_of_isAncestor hm])
  · have hm : T.isTree.IsAncestor T.root (T.lca (T.leaf j) (T.leaf k))
        (T.lca (T.leaf i) (T.leaf k)) :=
      (T.isAncestor_lca_iff (T.leaf i) (T.leaf k) _).mpr
        ⟨T.isTree.isAncestor_trans h21
           (treeLca_isAncestor_left T.isTree T.root (T.leaf i) (T.leaf j)),
         treeLca_isAncestor_right T.isTree T.root (T.leaf j) (T.leaf k)⟩
    exact le_max_of_le_right (by linarith [T.pathDist_le_of_isAncestor hm])

/-! #### Children Counts and Descendant-Leaf Clade Hierarchy -/

private lemma children_root_eq_neighborSet (T : RootedPhyloTree p) :
    T.isTree.children T.root T.root = T.graph.neighborSet T.root := by
  ext v; simp only [SimpleGraph.IsTree.mem_children_iff, SimpleGraph.mem_neighborSet]
  rw [T.isTree.adj_iff_isChild_or_isChild (o := T.root)]
  exact ⟨Or.inl, fun h ↦ h.resolve_right fun hc ↦ hc.ne_root rfl⟩

private lemma ncard_neighborSet_eq_children_add_one (T : RootedPhyloTree p)
    {u : Fin T.numVertices} (hu : u ≠ T.root) :
    (T.graph.neighborSet u).ncard = (T.isTree.children T.root u).ncard + 1 := by
  have hset : T.graph.neighborSet u =
      insert (T.isTree.treeParent T.root u) (T.isTree.children T.root u) := by
    ext v; simp only [SimpleGraph.mem_neighborSet, Set.mem_insert_iff,
      SimpleGraph.IsTree.mem_children_iff]
    rw [T.isTree.adj_iff_isChild_or_isChild (o := T.root),
      ← T.isTree.treeParent_eq_iff (o := T.root) hu, eq_comm (a := T.isTree.treeParent T.root u),
      or_comm]
  rw [hset, Set.ncard_insert_of_notMem]
  intro hmem; exact T.isTree.notMem_sector_of_isChild (T.isTree.isChild_treeParent hu) hmem.2

/-- A leaf vertex of $T$ has no children in `(T.graph, T.root)`. -/
theorem not_isChild_leaf (T : RootedPhyloTree p) (i : Fin p) (v : Fin T.numVertices) :
    ¬ T.isTree.IsChild T.root (T.leaf i) v := by
  have hne : T.leaf i ≠ T.root := fun h ↦ T.root_not_leaf ⟨i, h⟩
  have h1 := T.ncard_neighborSet_leaf i
  rw [T.ncard_neighborSet_eq_children_add_one hne] at h1
  have hemp : T.isTree.children T.root (T.leaf i) = ∅ :=
    (Set.ncard_eq_zero (s := T.isTree.children T.root (T.leaf i))).mp (by omega)
  intro hc; exact Set.notMem_empty v (hemp ▸ hc)

/-- When $p \ge 2$, every non-leaf vertex of $T$ has at least $2$ children. -/
theorem two_le_ncard_children_of_not_leaf (T : RootedPhyloTree p) (hp : 2 ≤ p)
    {u : Fin T.numVertices} (hu : u ∉ Set.range T.leaf) :
    2 ≤ (T.isTree.children T.root u).ncard := by
  by_cases hur : u = T.root
  · subst hur; rw [T.children_root_eq_neighborSet]; exact T.two_le_ncard_neighborSet_root hp
  · have h3 := T.three_le_ncard_neighborSet_internal u hur hu
    rw [T.ncard_neighborSet_eq_children_add_one hur] at h3; omega

/-- In a binary rooted phylogenetic tree, every non-leaf vertex has exactly $2$ children. -/
theorem ncard_children_eq_two_of_isBinary {T : RootedPhyloTree p} (hbin : T.IsBinary)
    {u : Fin T.numVertices} (hu : u ∉ Set.range T.leaf) :
    (T.isTree.children T.root u).ncard = 2 := by
  by_cases hur : u = T.root
  · subst hur; rw [T.children_root_eq_neighborSet]; exact hbin.1
  · have h3 := hbin.2 u hur hu
    rw [T.ncard_neighborSet_eq_children_add_one hur] at h3; omega

private lemma exists_leaf_in_sector_of_children_pos (T : RootedPhyloTree p)
    (hch : ∀ v : Fin T.numVertices, v ∉ Set.range T.leaf →
      (T.isTree.children T.root v).Nonempty) (u : Fin T.numVertices) :
    ∃ i : Fin p, T.isTree.IsAncestor T.root u (T.leaf i) := by
  classical
  let S : Finset (Fin T.numVertices) :=
    Finset.univ.filter (fun v ↦ T.isTree.IsAncestor T.root u v)
  obtain ⟨m, hmS, hmax⟩ := Finset.exists_max_image S (T.graph.dist T.root)
    ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, T.isTree.isAncestor_refl T.root u⟩⟩
  have hmu : T.isTree.IsAncestor T.root u m := (Finset.mem_filter.mp hmS).2
  by_cases hleaf : m ∈ Set.range T.leaf
  · obtain ⟨i, hi⟩ := hleaf; exact ⟨i, hi ▸ hmu⟩
  · obtain ⟨c, hc⟩ := hch m hleaf
    have hcS : c ∈ S := Finset.mem_filter.mpr
      ⟨Finset.mem_univ c, T.isTree.isAncestor_trans hmu hc.isAncestor⟩
    have hle := hmax c hcS
    have hlen := hc.vertexLength_eq
    rw [SimpleGraph.vertexLength_def, SimpleGraph.vertexLength_def] at hlen; omega

/-- Every binary rooted phylogenetic tree has at least $2$ leaves. -/
theorem two_le_of_isBinary {T : RootedPhyloTree p} (hbin : T.IsBinary) : 2 ≤ p := by
  have hch : ∀ v : Fin T.numVertices, v ∉ Set.range T.leaf →
      (T.isTree.children T.root v).Nonempty := fun v hv ↦
    Set.nonempty_of_ncard_ne_zero (by rw [T.ncard_children_eq_two_of_isBinary hbin hv]; omega)
  obtain ⟨c₁, c₂, hne, hset⟩ :=
    Set.ncard_eq_two.mp (T.ncard_children_eq_two_of_isBinary hbin T.root_not_leaf)
  have hc₁ : T.isTree.IsChild T.root T.root c₁ := by
    change c₁ ∈ T.isTree.children T.root T.root; rw [hset]; simp
  have hc₂ : T.isTree.IsChild T.root T.root c₂ := by
    change c₂ ∈ T.isTree.children T.root T.root; rw [hset]; simp
  obtain ⟨i₁, hi₁⟩ := T.exists_leaf_in_sector_of_children_pos hch c₁
  obtain ⟨i₂, hi₂⟩ := T.exists_leaf_in_sector_of_children_pos hch c₂
  have hij : i₁ ≠ i₂ := fun h ↦ Set.disjoint_left.mp
    (T.isTree.disjoint_sector_of_isChild_ne hc₁ hc₂ hne) hi₁ (h ▸ hi₂)
  have hcard : ({i₁, i₂} : Finset (Fin p)).card ≤ (Finset.univ : Finset (Fin p)).card :=
    Finset.card_le_card (Finset.subset_univ _)
  rw [Finset.card_pair hij, Finset.card_fin] at hcard; exact hcard

/-- If a binary rooted phylogenetic tree has at least one internal edge, then $p \ge 3$. -/
theorem three_le_of_isBinary_of_internalEdges_nonempty {T : RootedPhyloTree p}
    (hbin : T.IsBinary) (hne : T.internalEdges.Nonempty) : 3 ≤ p := by
  have hp2 : 2 ≤ p := T.two_le_of_isBinary hbin
  have hch : ∀ v : Fin T.numVertices, v ∉ Set.range T.leaf →
      (T.isTree.children T.root v).Nonempty := fun v hv ↦
    Set.nonempty_of_ncard_ne_zero (by rw [T.ncard_children_eq_two_of_isBinary hbin hv]; omega)
  obtain ⟨e, he⟩ := hne
  induction e using Sym2.ind with
  | _ a b =>
    rcases he with ⟨hadj, hnoleaf⟩
    rw [SimpleGraph.mem_edgeSet] at hadj
    have ha : a ∉ Set.range T.leaf := fun ⟨i, hi⟩ ↦ hnoleaf i (by simp [hi])
    have hb : b ∉ Set.range T.leaf := fun ⟨i, hi⟩ ↦ hnoleaf i (by simp [hi])
    suffices ∀ u v : Fin T.numVertices, T.isTree.IsChild T.root u v →
        u ∉ Set.range T.leaf → v ∉ Set.range T.leaf → 3 ≤ p by
      exact (T.isTree.adj_iff_isChild_or_isChild.mp hadj).elim
        (fun h ↦ this a b h ha hb) (fun h ↦ this b a h hb ha)
    intro u v huv hu hv
    obtain ⟨u₁, u₂, hu_ne, hu_set⟩ :=
      Set.ncard_eq_two.mp (T.ncard_children_eq_two_of_isBinary hbin hu)
    have hv_mem : v ∈ ({u₁, u₂} : Set (Fin T.numVertices)) := hu_set ▸ huv
    obtain ⟨w, hwu, hwv⟩ : ∃ w, T.isTree.IsChild T.root u w ∧ w ≠ v := by
      rcases hv_mem with rfl | hv₂
      · refine ⟨u₂, ?_, hu_ne.symm⟩
        change u₂ ∈ T.isTree.children T.root u; rw [hu_set]; simp
      · rw [Set.mem_singleton_iff] at hv₂; subst hv₂
        refine ⟨u₁, ?_, hu_ne⟩
        change u₁ ∈ T.isTree.children T.root u; rw [hu_set]; simp
    obtain ⟨v₁, v₂, hv_ne, hv_set⟩ :=
      Set.ncard_eq_two.mp (T.ncard_children_eq_two_of_isBinary hbin hv)
    have hv₁ : T.isTree.IsChild T.root v v₁ := by
      change v₁ ∈ T.isTree.children T.root v; rw [hv_set]; simp
    have hv₂ : T.isTree.IsChild T.root v v₂ := by
      change v₂ ∈ T.isTree.children T.root v; rw [hv_set]; simp
    obtain ⟨i₁, hi₁⟩ := T.exists_leaf_in_sector_of_children_pos hch v₁
    obtain ⟨i₂, hi₂⟩ := T.exists_leaf_in_sector_of_children_pos hch v₂
    obtain ⟨i₃, hi₃⟩ := T.exists_leaf_in_sector_of_children_pos hch w
    have h12 : i₁ ≠ i₂ := fun h ↦ Set.disjoint_left.mp
      (T.isTree.disjoint_sector_of_isChild_ne hv₁ hv₂ hv_ne) hi₁ (h ▸ hi₂)
    have h13 : i₁ ≠ i₃ := fun h ↦ Set.disjoint_left.mp
      (T.isTree.disjoint_sector_of_isChild_ne huv hwu hwv.symm)
      (T.isTree.isAncestor_trans hv₁.isAncestor hi₁) (h ▸ hi₃)
    have h23 : i₂ ≠ i₃ := fun h ↦ Set.disjoint_left.mp
      (T.isTree.disjoint_sector_of_isChild_ne huv hwu hwv.symm)
      (T.isTree.isAncestor_trans hv₂.isAncestor hi₂) (h ▸ hi₃)
    have hcard : ({i₁, i₂, i₃} : Finset (Fin p)).card ≤ (Finset.univ : Finset (Fin p)).card :=
      Finset.card_le_card (Finset.subset_univ _)
    rw [Finset.card_insert_of_notMem (by simp [h12, h13]), Finset.card_pair h23,
      Finset.card_fin] at hcard
    exact hcard

/-- The clade (descendant-leaf cluster) $L_T(u) \subseteq \{0, \dots, p - 1\}$ of leaves in the
rooted subtree below $u$. -/
noncomputable def descendantLeaves (T : RootedPhyloTree p) (u : Fin T.numVertices) :
    Finset (Fin p) :=
  @Finset.filter (Fin p) (fun i ↦ T.isTree.IsAncestor T.root u (T.leaf i))
    (fun _ ↦ Classical.propDecidable _) Finset.univ

theorem descendantLeaves_def (T : RootedPhyloTree p) (u : Fin T.numVertices) :
    T.descendantLeaves u =
      @Finset.filter (Fin p) (fun i ↦ T.isTree.IsAncestor T.root u (T.leaf i))
        (fun _ ↦ Classical.propDecidable _) Finset.univ := by rfl

@[simp, grind =]
theorem mem_descendantLeaves_iff (T : RootedPhyloTree p) (u : Fin T.numVertices) (i : Fin p) :
    i ∈ T.descendantLeaves u ↔ T.isTree.IsAncestor T.root u (T.leaf i) := by
  rw [descendantLeaves_def, @Finset.mem_filter]; simp

@[simp]
theorem descendantLeaves_root (T : RootedPhyloTree p) :
    T.descendantLeaves T.root = Finset.univ := by
  ext i; simp

@[simp]
theorem descendantLeaves_leaf (T : RootedPhyloTree p) (i : Fin p) :
    T.descendantLeaves (T.leaf i) = {i} := by
  ext j; simp only [mem_descendantLeaves_iff, Finset.mem_singleton]
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ T.isTree.isAncestor_refl T.root (T.leaf i)⟩
  by_contra hji
  obtain ⟨c, ⟨hc, -⟩, -⟩ := (T.isTree.mem_sector_ne_iff_existsUnique_child
    (o := T.root) (u := T.leaf i) (v := T.leaf j)).mp ⟨h, fun heq ↦ hji (T.leaf.injective heq)⟩
  exact T.not_isChild_leaf i c hc

/-- When $p \ge 2$, every vertex of $T$ has at least one descendant leaf. -/
theorem descendantLeaves_nonempty (T : RootedPhyloTree p) (hp : 2 ≤ p) (u : Fin T.numVertices) :
    (T.descendantLeaves u).Nonempty := by
  obtain ⟨i, hi⟩ := T.exists_leaf_in_sector_of_children_pos (fun v hv ↦
    Set.nonempty_of_ncard_ne_zero (by have := T.two_le_ncard_children_of_not_leaf hp hv; omega)) u
  exact ⟨i, (T.mem_descendantLeaves_iff u i).mpr hi⟩

/-- When $p \ge 2$, a vertex $u$ is a non-leaf vertex iff $|L_T(u)| \ge 2$. -/
theorem two_le_card_descendantLeaves_iff (T : RootedPhyloTree p) (hp : 2 ≤ p)
    (u : Fin T.numVertices) : 2 ≤ (T.descendantLeaves u).card ↔ u ∉ Set.range T.leaf := by
  refine ⟨fun h ⟨i, hi⟩ ↦ by subst hi; simp at h, fun hu ↦ ?_⟩
  have hlt : 1 < (T.isTree.children T.root u).ncard := by
    have := T.two_le_ncard_children_of_not_leaf hp hu; omega
  obtain ⟨c₁, hc₁⟩ :=
    Set.nonempty_of_ncard_ne_zero (s := T.isTree.children T.root u) (by omega)
  obtain ⟨c₂, hc₂, hne⟩ := Set.exists_ne_of_one_lt_ncard hlt c₁
  obtain ⟨i₁, hi₁⟩ := T.descendantLeaves_nonempty hp c₁
  obtain ⟨i₂, hi₂⟩ := T.descendantLeaves_nonempty hp c₂
  rw [T.mem_descendantLeaves_iff] at hi₁ hi₂
  have hij : i₁ ≠ i₂ := fun h ↦ Set.disjoint_left.mp
    (T.isTree.disjoint_sector_of_isChild_ne hc₁ hc₂ hne.symm) hi₁ (h ▸ hi₂)
  exact (Finset.card_pair hij) ▸ Finset.card_le_card (Finset.insert_subset_iff.mpr
    ⟨(T.mem_descendantLeaves_iff u i₁).mpr (T.isTree.isAncestor_trans hc₁.isAncestor hi₁),
     Finset.singleton_subset_iff.mpr
       ((T.mem_descendantLeaves_iff u i₂).mpr (T.isTree.isAncestor_trans hc₂.isAncestor hi₂))⟩)

/-- When $p \ge 2$, `u` is an ancestor of `v` in $T$ iff $L_T(v) \subseteq L_T(u)$. -/
theorem isAncestor_iff_descendantLeaves_subset (T : RootedPhyloTree p) (hp : 2 ≤ p)
    (u v : Fin T.numVertices) :
    T.isTree.IsAncestor T.root u v ↔ T.descendantLeaves v ⊆ T.descendantLeaves u := by
  refine ⟨fun huv i hi ↦ (T.mem_descendantLeaves_iff u i).mpr
    (T.isTree.isAncestor_trans huv ((T.mem_descendantLeaves_iff v i).mp hi)), fun hsub ↦ ?_⟩
  obtain ⟨i, hi⟩ := T.descendantLeaves_nonempty hp v
  have hiu := (T.mem_descendantLeaves_iff u i).mp (hsub hi)
  have hiv := (T.mem_descendantLeaves_iff v i).mp hi
  rcases isAncestor_total_of_isAncestor T.isTree hiu hiv with huv | hvu
  · exact huv
  · by_cases heq : u = v; · exact heq ▸ T.isTree.isAncestor_refl T.root u
    exfalso
    obtain ⟨c, ⟨hvc, huc⟩, -⟩ := (T.isTree.mem_sector_ne_iff_existsUnique_child
      (o := T.root) (u := v) (v := u)).mp ⟨hvu, heq⟩
    have hv_noleaf : v ∉ Set.range T.leaf := fun ⟨k, hk⟩ ↦ T.not_isChild_leaf k c (hk ▸ hvc)
    have hlt : 1 < (T.isTree.children T.root v).ncard := by
      have := T.two_le_ncard_children_of_not_leaf hp hv_noleaf; omega
    obtain ⟨c', hc', hcc'⟩ := Set.exists_ne_of_one_lt_ncard hlt c
    obtain ⟨j, hj⟩ := T.descendantLeaves_nonempty hp c'
    rw [T.mem_descendantLeaves_iff] at hj
    have hj_v : j ∈ T.descendantLeaves v :=
      (T.mem_descendantLeaves_iff v j).mpr (T.isTree.isAncestor_trans hc'.isAncestor hj)
    have hj_u : T.isTree.IsAncestor T.root u (T.leaf j) :=
      (T.mem_descendantLeaves_iff u j).mp (hsub hj_v)
    exact Set.disjoint_left.mp (T.isTree.disjoint_sector_of_isChild_ne hc' hvc hcc')
      hj (T.isTree.isAncestor_trans huc hj_u)

/-- When $p \ge 2$, distinct vertices of $T$ have distinct descendant-leaf clades. -/
theorem descendantLeaves_injective (T : RootedPhyloTree p) (hp : 2 ≤ p) :
    Function.Injective T.descendantLeaves := fun u v h ↦
  T.isTree.isAncestor_antisymm
    ((T.isAncestor_iff_descendantLeaves_subset hp u v).mpr h.symm.subset)
    ((T.isAncestor_iff_descendantLeaves_subset hp v u).mpr h.subset)

end RootedPhyloTree

/-- Leaf-preserving graph isomorphism between two rooted phylogenetic trees on `Fin p`. -/
def SameTopology {p : ℕ} (T₁ T₂ : RootedPhyloTree p) : Prop :=
  ∃ φ : T₁.graph ≃g T₂.graph, ∀ i : Fin p, φ (T₁.leaf i) = T₂.leaf i

theorem sameTopology_def {p : ℕ} (T₁ T₂ : RootedPhyloTree p) :
    SameTopology T₁ T₂ ↔ ∃ φ : T₁.graph ≃g T₂.graph, ∀ i : Fin p, φ (T₁.leaf i) = T₂.leaf i := by
  rfl

@[refl]
theorem SameTopology.refl {p : ℕ} (T : RootedPhyloTree p) : SameTopology T T :=
  ⟨SimpleGraph.Iso.refl, fun _ ↦ rfl⟩

@[symm]
theorem SameTopology.symm {p : ℕ} {T₁ T₂ : RootedPhyloTree p} (h : SameTopology T₁ T₂) :
    SameTopology T₂ T₁ :=
  let ⟨φ, hφ⟩ := h; ⟨φ.symm, fun i ↦ by rw [← hφ i, φ.symm_apply_apply]⟩

@[trans]
theorem SameTopology.trans {p : ℕ} {T₁ T₂ T₃ : RootedPhyloTree p}
    (h₁₂ : SameTopology T₁ T₂) (h₂₃ : SameTopology T₂ T₃) : SameTopology T₁ T₃ :=
  let ⟨φ₁, hφ₁⟩ := h₁₂; let ⟨φ₂, hφ₂⟩ := h₂₃; ⟨φ₁.trans φ₂, fun i ↦ by simp [hφ₁ i, hφ₂ i]⟩

private lemma iso_ncard_neighborSet_eq {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (φ : G₁ ≃g G₂) (v : V₁) : (G₂.neighborSet (φ v)).ncard = (G₁.neighborSet v).ncard := by
  have himg : G₂.neighborSet (φ v) = φ '' G₁.neighborSet v := by
    ext w; simp only [SimpleGraph.mem_neighborSet, Set.mem_image]
    exact ⟨fun hadj ↦ ⟨φ.symm w, by simpa using φ.symm.map_rel_iff.mpr hadj, φ.apply_symm_apply w⟩,
      fun ⟨u, hu, heq⟩ ↦ heq ▸ φ.map_rel_iff.mpr hu⟩
  rw [himg, Set.ncard_image_of_injective _ φ.injective]

/-- Any graph isomorphism between binary rooted phylogenetic trees preserves the root (the unique
degree-$2$ vertex). -/
theorem SameTopology.map_root_of_isBinary {p : ℕ} {T₁ T₂ : RootedPhyloTree p}
    (h₁ : T₁.IsBinary) (h₂ : T₂.IsBinary) (φ : T₁.graph ≃g T₂.graph) : φ T₁.root = T₂.root := by
  have hdeg := (iso_ncard_neighborSet_eq φ T₁.root).trans h₁.1
  by_contra hne; by_cases hleaf : φ T₁.root ∈ Set.range T₂.leaf
  · obtain ⟨i, hi⟩ := hleaf; have h1 := T₂.ncard_neighborSet_leaf i; rw [hi] at h1; omega
  · have h3 := h₂.2 (φ T₁.root) hne hleaf; omega

/-- Clade isomorphism theorem ($p \ge 2$): two rooted phylogenetic trees with the same set of
non-leaf descendant-leaf clusters have the same leaf-labeled topology. -/
theorem sameTopology_of_nonleaf_descendantLeaves_eq {p : ℕ} (hp : 2 ≤ p)
    {T₁ T₂ : RootedPhyloTree p}
    (hclades : {C | ∃ u ∉ Set.range T₁.leaf, T₁.descendantLeaves u = C} =
      {C | ∃ v ∉ Set.range T₂.leaf, T₂.descendantLeaves v = C}) :
    SameTopology T₁ T₂ := by
  have hrange : Set.range T₁.descendantLeaves = Set.range T₂.descendantLeaves := by
    ext C; simp only [Set.mem_range]
    constructor
    · rintro ⟨u, rfl⟩
      by_cases hu : u ∈ Set.range T₁.leaf
      · obtain ⟨i, rfl⟩ := hu; exact ⟨T₂.leaf i, by simp⟩
      · have hmem : T₁.descendantLeaves u ∈
            {C | ∃ v ∉ Set.range T₂.leaf, T₂.descendantLeaves v = C} := by
          rw [← hclades]; exact ⟨u, hu, rfl⟩
        obtain ⟨v, -, hv⟩ := hmem; exact ⟨v, hv⟩
    · rintro ⟨v, rfl⟩
      by_cases hv : v ∈ Set.range T₂.leaf
      · obtain ⟨i, rfl⟩ := hv; exact ⟨T₁.leaf i, by simp⟩
      · have hmem : T₂.descendantLeaves v ∈
            {C | ∃ u ∉ Set.range T₁.leaf, T₁.descendantLeaves u = C} := by
          rw [hclades]; exact ⟨v, hv, rfl⟩
        obtain ⟨u, -, hu⟩ := hmem; exact ⟨u, hu⟩
  let e₁ : Fin T₁.numVertices ≃ Set.range T₁.descendantLeaves :=
    Equiv.ofInjective T₁.descendantLeaves (T₁.descendantLeaves_injective hp)
  let e₂ : Fin T₂.numVertices ≃ Set.range T₂.descendantLeaves :=
    Equiv.ofInjective T₂.descendantLeaves (T₂.descendantLeaves_injective hp)
  let er : Set.range T₁.descendantLeaves ≃ Set.range T₂.descendantLeaves :=
    { toFun := fun x ↦ ⟨x.1, hrange ▸ x.2⟩
      invFun := fun x ↦ ⟨x.1, hrange.symm ▸ x.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let e : Fin T₁.numVertices ≃ Fin T₂.numVertices := (e₁.trans er).trans e₂.symm
  have he_clade : ∀ u : Fin T₁.numVertices, T₂.descendantLeaves (e u) = T₁.descendantLeaves u := by
    intro u
    have hval : (e₂ (e u) : Finset (Fin p)) = (e₁ u : Finset (Fin p)) := by simp [e, er]
    exact hval
  have he_anc : ∀ u v : Fin T₁.numVertices,
      T₂.isTree.IsAncestor T₂.root (e u) (e v) ↔ T₁.isTree.IsAncestor T₁.root u v := fun u v ↦ by
    rw [T₂.isAncestor_iff_descendantLeaves_subset hp, T₁.isAncestor_iff_descendantLeaves_subset hp,
      he_clade, he_clade]
  have he_child : ∀ u v : Fin T₁.numVertices,
      T₂.isTree.IsChild T₂.root (e u) (e v) ↔ T₁.isTree.IsChild T₁.root u v := fun u v ↦ by
    rw [isChild_iff_isAncestor_cover T₂.isTree, isChild_iff_isAncestor_cover T₁.isTree,
      e.injective.ne_iff, he_anc]
    refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ⟨fun h z h1 h2 ↦ ?_, fun h z h1 h2 ↦ ?_⟩
    · rcases h (e z) ((he_anc u z).mpr h1) ((he_anc z v).mpr h2) with h' | h'
      · exact Or.inl (e.injective h')
      · exact Or.inr (e.injective h')
    · rcases h (e.symm z) ((he_anc u _).mp (by simpa using h1))
          ((he_anc _ v).mp (by simpa using h2)) with h' | h'
      · exact Or.inl (by simpa using congrArg e h')
      · exact Or.inr (by simpa using congrArg e h')
  refine ⟨{ toEquiv := e, map_rel_iff' := fun {u v} ↦ ?_ }, fun i ↦ ?_⟩
  · rw [T₂.isTree.adj_iff_isChild_or_isChild (o := T₂.root),
      T₁.isTree.adj_iff_isChild_or_isChild (o := T₁.root), he_child, he_child]
  · apply T₂.descendantLeaves_injective hp
    change T₂.descendantLeaves (e (T₁.leaf i)) = T₂.descendantLeaves (T₂.leaf i)
    rw [he_clade]; simp

/-- An unrooted phylogenetic tree on $p$ leaves (`Fin p`) with non-negatively weighted edges. -/
structure UnrootedPhyloTree (p : ℕ) : Type where
  /-- Total number of vertices of the tree. -/
  numVertices : ℕ
  /-- Underlying unweighted simple graph on `Fin numVertices`. -/
  graph : SimpleGraph (Fin numVertices)
  /-- Proof that `graph` is connected and acyclic. -/
  isTree : graph.IsTree
  /-- Injective labeling of the $p$ leaves into `Fin numVertices`. -/
  leaf : Fin p ↪ Fin numVertices
  /-- Every leaf has degree $1$. -/
  ncard_neighborSet_leaf : ∀ i : Fin p, (graph.neighborSet (leaf i)).ncard = 1
  /-- Every non-leaf vertex has degree at least $3$. -/
  three_le_ncard_neighborSet_internal :
    ∀ v : Fin numVertices, v ∉ Set.range leaf → 3 ≤ (graph.neighborSet v).ncard
  /-- Edge weight function on `Sym2 (Fin numVertices)`. -/
  edgeWeight : Sym2 (Fin numVertices) → ℝ
  /-- Every edge of `graph` has non-negative weight. -/
  edgeWeight_nonneg : ∀ e ∈ graph.edgeSet, 0 ≤ edgeWeight e

namespace UnrootedPhyloTree
variable {p : ℕ}

/-- Set $E^\circ(T)$ of internal edges (incident to no leaf) of an unrooted phylogenetic tree. -/
def internalEdges (T : UnrootedPhyloTree p) : Set (Sym2 (Fin T.numVertices)) :=
  {e ∈ T.graph.edgeSet | ∀ i : Fin p, T.leaf i ∉ e}

@[simp, grind =]
theorem mem_internalEdges_iff (T : UnrootedPhyloTree p) (e : Sym2 (Fin T.numVertices)) :
    e ∈ T.internalEdges ↔ e ∈ T.graph.edgeSet ∧ ∀ i : Fin p, T.leaf i ∉ e := by rfl

/-- Minimum internal edge weight $\min_{e \in E^\circ(T)} l(e)$, defaulting to $0$ if empty. -/
noncomputable def minInternalEdgeWeight (T : UnrootedPhyloTree p) : ℝ :=
  @ite ℝ T.internalEdges.Nonempty (Classical.propDecidable _)
    (sInf (T.edgeWeight '' T.internalEdges)) 0

theorem minInternalEdgeWeight_def (T : UnrootedPhyloTree p) :
    T.minInternalEdgeWeight = @ite ℝ T.internalEdges.Nonempty (Classical.propDecidable _)
      (sInf (T.edgeWeight '' T.internalEdges)) 0 := by rfl

/-- When $E^\circ(T)$ is nonempty, `minInternalEdgeWeight` equals $\inf_{e \in E^\circ(T)} l(e)$. -/
theorem minInternalEdgeWeight_eq_sInf (T : UnrootedPhyloTree p) (hne : T.internalEdges.Nonempty) :
    T.minInternalEdgeWeight = sInf (T.edgeWeight '' T.internalEdges) := by
  rw [minInternalEdgeWeight_def]; split_ifs; rfl

/-- Every internal edge of $T$ has weight at least `T.minInternalEdgeWeight`. -/
theorem minInternalEdgeWeight_le (T : UnrootedPhyloTree p) {e : Sym2 (Fin T.numVertices)}
    (he : e ∈ T.internalEdges) : T.minInternalEdgeWeight ≤ T.edgeWeight e := by
  rw [T.minInternalEdgeWeight_eq_sInf ⟨e, he⟩]
  exact csInf_le (T.internalEdges.toFinite.image T.edgeWeight).bddBelow ⟨e, he, rfl⟩

/-- An unrooted phylogenetic tree is *binary* if every non-leaf vertex has degree $3$. -/
def IsBinary (T : UnrootedPhyloTree p) : Prop :=
  ∀ v : Fin T.numVertices, v ∉ Set.range T.leaf → (T.graph.neighborSet v).ncard = 3

theorem isBinary_def (T : UnrootedPhyloTree p) :
    T.IsBinary ↔ ∀ v : Fin T.numVertices, v ∉ Set.range T.leaf →
      (T.graph.neighborSet v).ncard = 3 := by rfl

/-- Weighted geodesic path distance on an unrooted phylogenetic tree. -/
noncomputable def pathDist (T : UnrootedPhyloTree p) (u v : Fin T.numVertices) : ℝ :=
  treePathDist T.isTree T.edgeWeight u v

theorem pathDist_def (T : UnrootedPhyloTree p) (u v : Fin T.numVertices) :
    T.pathDist u v = ((T.isTree.uniquePath u v).edges.map T.edgeWeight).sum := by rfl

/-- Leaf-to-leaf tree metric $D_T \in \mathcal{D}_p$ of an unrooted phylogenetic tree. -/
noncomputable def treeMetric (T : UnrootedPhyloTree p) : DissimilarityMatrix p where
  entry i j := T.pathDist (T.leaf i) (T.leaf j)
  nonneg i j := treePathDist_nonneg T.isTree T.edgeWeight_nonneg (T.leaf i) (T.leaf j)
  diag_zero i := treePathDist_self T.isTree T.edgeWeight (T.leaf i)
  symm i j := treePathDist_comm T.isTree T.edgeWeight (T.leaf i) (T.leaf j)

@[simp]
theorem treeMetric_apply (T : UnrootedPhyloTree p) (i j : Fin p) :
    T.treeMetric i j = T.pathDist (T.leaf i) (T.leaf j) := by rfl

/-- Every unrooted phylogenetic tree metric satisfies the four-point condition. -/
theorem satisfiesFourPointCondition_treeMetric (T : UnrootedPhyloTree p) :
    SatisfiesFourPointCondition T.treeMetric :=
  ((satisfiesFourPointCondition_and_triangle_iff_forall_le_max T.treeMetric).mpr fun i j k l ↦
    treePathDist_four_point_le_max T.isTree T.edgeWeight_nonneg
      (T.leaf i) (T.leaf j) (T.leaf k) (T.leaf l)).1

end UnrootedPhyloTree

/-- Leaf-preserving graph isomorphism between two unrooted phylogenetic trees on `Fin p`. -/
def SameUnrootedTopology {p : ℕ} (T₁ T₂ : UnrootedPhyloTree p) : Prop :=
  ∃ φ : T₁.graph ≃g T₂.graph, ∀ i : Fin p, φ (T₁.leaf i) = T₂.leaf i

theorem sameUnrootedTopology_def {p : ℕ} (T₁ T₂ : UnrootedPhyloTree p) :
    SameUnrootedTopology T₁ T₂ ↔
      ∃ φ : T₁.graph ≃g T₂.graph, ∀ i : Fin p, φ (T₁.leaf i) = T₂.leaf i := by rfl

@[refl]
theorem SameUnrootedTopology.refl {p : ℕ} (T : UnrootedPhyloTree p) :
    SameUnrootedTopology T T := ⟨SimpleGraph.Iso.refl, fun _ ↦ rfl⟩

@[symm]
theorem SameUnrootedTopology.symm {p : ℕ} {T₁ T₂ : UnrootedPhyloTree p}
    (h : SameUnrootedTopology T₁ T₂) : SameUnrootedTopology T₂ T₁ :=
  let ⟨φ, hφ⟩ := h; ⟨φ.symm, fun i ↦ by rw [← hφ i, φ.symm_apply_apply]⟩

@[trans]
theorem SameUnrootedTopology.trans {p : ℕ} {T₁ T₂ T₃ : UnrootedPhyloTree p}
    (h₁₂ : SameUnrootedTopology T₁ T₂) (h₂₃ : SameUnrootedTopology T₂ T₃) :
    SameUnrootedTopology T₁ T₃ :=
  let ⟨φ₁, hφ₁⟩ := h₁₂; let ⟨φ₂, hφ₂⟩ := h₂₃; ⟨φ₁.trans φ₂, fun i ↦ by simp [hφ₁ i, hφ₂ i]⟩

/-! ### Section 3: Distance-Based Reconstruction Safety-Radius Predicates -/

/-- Safety radius of a rooted distance-based phylogenetic reconstruction method: for every binary
rooted phylogenetic tree $T$ and every $D \in \mathcal{D}_p$ with
$\|D_T - D\|_\infty < s \min_{e \in E^\circ(T)} l(e)$, $\phi(D)$ has the same topology as $T$. -/
def HasTreeSafetyRadius {p : ℕ} (φ : DissimilarityMatrix p → RootedPhyloTree p) (s : ℝ) : Prop :=
  ∀ (T : RootedPhyloTree p), T.IsBinary → ∀ (D : DissimilarityMatrix p),
    linfDist T.treeMetric D < s * T.minInternalEdgeWeight → SameTopology (φ D) T

theorem hasTreeSafetyRadius_def {p : ℕ} (φ : DissimilarityMatrix p → RootedPhyloTree p) (s : ℝ) :
    HasTreeSafetyRadius φ s ↔ ∀ (T : RootedPhyloTree p), T.IsBinary → ∀ (D : DissimilarityMatrix p),
      linfDist T.treeMetric D < s * T.minInternalEdgeWeight → SameTopology (φ D) T := by rfl

/-- Safety radius of an unrooted distance-based phylogenetic reconstruction method (Atteson). -/
def HasUnrootedTreeSafetyRadius {p : ℕ} (φ : DissimilarityMatrix p → UnrootedPhyloTree p)
    (s : ℝ) : Prop :=
  ∀ (T : UnrootedPhyloTree p), T.IsBinary → ∀ (D : DissimilarityMatrix p),
    linfDist T.treeMetric D < s * T.minInternalEdgeWeight → SameUnrootedTopology (φ D) T

theorem hasUnrootedTreeSafetyRadius_def {p : ℕ} (φ : DissimilarityMatrix p → UnrootedPhyloTree p)
    (s : ℝ) : HasUnrootedTreeSafetyRadius φ s ↔
      ∀ (T : UnrootedPhyloTree p), T.IsBinary → ∀ (D : DissimilarityMatrix p),
        linfDist T.treeMetric D < s * T.minInternalEdgeWeight → SameUnrootedTopology (φ D) T := by
  rfl

/-- Equidistant safety radius in Gascuel–McKenzie cluster-gap units
$2 \min_{e \in E^\circ(T)} l(e)$ (matching the ultrametric circuit gap $w_{\min}(D_T)$). -/
def HasEquidistantHeightGapSafetyRadius {p : ℕ}
    (φ : DissimilarityMatrix p → RootedPhyloTree p) (s : ℝ) : Prop :=
  ∀ (T : RootedPhyloTree p), T.IsBinary → T.IsEquidistant → ∀ (D : DissimilarityMatrix p),
    linfDist T.treeMetric D < s * (2 * T.minInternalEdgeWeight) → SameTopology (φ D) T

theorem hasEquidistantHeightGapSafetyRadius_def {p : ℕ}
    (φ : DissimilarityMatrix p → RootedPhyloTree p) (s : ℝ) :
    HasEquidistantHeightGapSafetyRadius φ s ↔
      ∀ (T : RootedPhyloTree p), T.IsBinary → T.IsEquidistant → ∀ (D : DissimilarityMatrix p),
        linfDist T.treeMetric D < s * (2 * T.minInternalEdgeWeight) → SameTopology (φ D) T := by
  rfl

/-- Equidistant safety radius in edge-branch-length units $\min_{e \in E^\circ(T)} l(e)$. -/
def HasEquidistantBranchSafetyRadius {p : ℕ}
    (φ : DissimilarityMatrix p → RootedPhyloTree p) (s : ℝ) : Prop :=
  ∀ (T : RootedPhyloTree p), T.IsBinary → T.IsEquidistant → ∀ (D : DissimilarityMatrix p),
    linfDist T.treeMetric D < s * T.minInternalEdgeWeight → SameTopology (φ D) T

theorem hasEquidistantBranchSafetyRadius_def {p : ℕ}
    (φ : DissimilarityMatrix p → RootedPhyloTree p) (s : ℝ) :
    HasEquidistantBranchSafetyRadius φ s ↔
      ∀ (T : RootedPhyloTree p), T.IsBinary → T.IsEquidistant → ∀ (D : DissimilarityMatrix p),
        linfDist T.treeMetric D < s * T.minInternalEdgeWeight → SameTopology (φ D) T := by rfl

end Papers.arxiv_2505_09584
