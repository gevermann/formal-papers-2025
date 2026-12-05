module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manuel Kauers, Isaac Wood, "Exploring the
   Meta Flip Graph for Matrix Multiplication", arXiv:2510.19787,
   https://arxiv.org/abs/2510.19787. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_19787.Defs
public import Papers.arxiv_2510_19787.FlipGraph
public import Papers.arxiv_2510_19787.FlipGraphConnectivity
public import Papers.arxiv_2510_19787.SymmetryAndBase

import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Ring

/-!
# The Meta Flip Graph, Extension, Projection, and Scheme Patching

This module formalizes the cross-format operations and graphs introduced by Manuel Kauers and
Isaac Wood in *Exploring the Meta Flip Graph for Matrix Multiplication* (`arXiv:2510.19787`,
Sections 1, 2, and 5):

* **Patching / Combination** (`main.tex:465-475`): combining two schemes along any of the three
  matrix dimensions (`combineP`, `combineM`, `combineN`), proving subadditivity of tensor rank and
  the Section 5 `(3, 4, 6)`, `(3, 3, 8)`, and `(3, 6, 8)` decomposition inequalities.
* **Extension** (`main.tex:124-126`, `140-143`, `429-468`): increasing any dimension by `1` by
  patching with a rank-optimal thickness-`1` schoolbook scheme, including the block multiplication
  identity `A(B|C) = (AB|AC)`, Strassen's `(2, 2, 2) → (2, 2, 3)` rank-11 extension, the
  `(3, 4, 5) → (3, 4, 6)` rank `+12` extension, and the Hopcroft–Kerr `(2, 2, p)` family bound.
* **Projection** (`main.tex:145-165`): deleting any row or column index via `Fin.succAbove`,
  proving rectangular restriction monotonicity (`isRestriction_mm_of_le_triple`) and the
  `(2, 2, 3) → (2, 2, 2)` projection characterization.
* **Meta Flip Graph** (`main.tex:138-169`, `189-212`): connecting all fixed-format flip graphs
  via extension and projection edges, proving global connectivity (`metaFlipGraph_connected`) and
  reachability of optimal schemes for every format starting from `ExactScheme.standard R 2 2 2`.
* **Refined Meta Flip Graph** (`main.tex:491-512`): introducing combination dummy vertices with
  incoming edges from two source schemes and an outgoing edge to the patched scheme.

## Main definitions

* `Papers.arxiv_2510_19787.Scheme.combineP`, `combineM`, `combineN`
* `Papers.arxiv_2510_19787.Scheme.extendP`, `extendM`, `extendN`
* `Papers.arxiv_2510_19787.Scheme.projectP`, `projectM`, `projectN`
* `Papers.arxiv_2510_19787.MetaVertex`, `MetaFlipEdge`, `MetaFlipReachable`
* `Papers.arxiv_2510_19787.RefinedNode`, `RefinedEdge`, `RefinedDerivable`

## Main results

* `Papers.arxiv_2510_19787.tensorRank_add_right_le`, `tensorRank_add_mid_le`,
  `tensorRank_add_left_le`: subadditivity of tensor rank in each dimension.
* `Papers.arxiv_2510_19787.rank_mm_two_two_p`: `(2, 2, p)` rank upper bound
  `7 * (p / 2) + 4 * (p % 2)` over every commutative ring `R`.
* `Papers.arxiv_2510_19787.isRestriction_mm_of_le_triple`, `rank_mm_mono`, and
  `tensorRank_mono`: rectangular monotonicity of matrix multiplication tensors and tensor rank.
* `Papers.arxiv_2510_19787.metaFlipGraph_connected`: the meta flip graph over any commutative
  ring `R` is strongly connected across all formats `(n, m, p)`.
* `Papers.arxiv_2510_19787.metaFlipGraph_reaches_optimal_from_standard_222`: every format's
  minimal-rank scheme is reachable in the meta flip graph from `ExactScheme.standard R 2 2 2`.
-/

public section

namespace Papers.arxiv_2510_19787

open Cslib

section BlockPadding

variable {R : Type*}

/-- Horizontally concatenate an `m × p₁` matrix `B` and an `m × p₂` matrix `C` into `(B | C)`. -/
@[expose]
def concatCols {m p₁ p₂ : ℕ} (B : Matrix (Fin m) (Fin p₁) R) (C : Matrix (Fin m) (Fin p₂) R) :
    Matrix (Fin m) (Fin (p₁ + p₂)) R :=
  Matrix.of fun j k ↦ Fin.addCases (fun k₁ ↦ B j k₁) (fun k₂ ↦ C j k₂) k

@[simp]
theorem concatCols_castAdd {m p₁ p₂ : ℕ} (B : Matrix (Fin m) (Fin p₁) R)
    (C : Matrix (Fin m) (Fin p₂) R) (j : Fin m) (k₁ : Fin p₁) :
    concatCols B C j (Fin.castAdd p₂ k₁) = B j k₁ := by
  simp [concatCols]

@[simp]
theorem concatCols_natAdd {m p₁ p₂ : ℕ} (B : Matrix (Fin m) (Fin p₁) R)
    (C : Matrix (Fin m) (Fin p₂) R) (j : Fin m) (k₂ : Fin p₂) :
    concatCols B C j (Fin.natAdd p₁ k₂) = C j k₂ := by
  simp [concatCols]

variable [Zero R]

/-- Embed an `m × p₁` matrix as the left block of an `m × (p₁ + p₂)` matrix, zero-padding the
right `p₂` columns. -/
@[expose]
def padColsLeft {m p₁ p₂ : ℕ} (M : Matrix (Fin m) (Fin p₁) R) :
    Matrix (Fin m) (Fin (p₁ + p₂)) R :=
  Matrix.of fun j k ↦ Fin.addCases (fun k₁ ↦ M j k₁) (fun _ ↦ 0) k

/-- Embed an `m × p₂` matrix as the right block of an `m × (p₁ + p₂)` matrix, zero-padding the
left `p₁` columns. -/
@[expose]
def padColsRight {m p₁ p₂ : ℕ} (M : Matrix (Fin m) (Fin p₂) R) :
    Matrix (Fin m) (Fin (p₁ + p₂)) R :=
  Matrix.of fun j k ↦ Fin.addCases (fun _ ↦ 0) (fun k₂ ↦ M j k₂) k

@[simp]
theorem padColsLeft_castAdd {m p₁ p₂ : ℕ} (M : Matrix (Fin m) (Fin p₁) R) (j : Fin m)
    (k₁ : Fin p₁) : padColsLeft (p₂ := p₂) M j (Fin.castAdd p₂ k₁) = M j k₁ := by
  simp [padColsLeft]

@[simp]
theorem padColsLeft_natAdd {m p₁ p₂ : ℕ} (M : Matrix (Fin m) (Fin p₁) R) (j : Fin m)
    (k₂ : Fin p₂) : padColsLeft (p₂ := p₂) M j (Fin.natAdd p₁ k₂) = 0 := by
  simp [padColsLeft]

@[simp]
theorem padColsRight_castAdd {m p₁ p₂ : ℕ} (M : Matrix (Fin m) (Fin p₂) R) (j : Fin m)
    (k₁ : Fin p₁) : padColsRight (p₁ := p₁) M j (Fin.castAdd p₂ k₁) = 0 := by
  simp [padColsRight]

@[simp]
theorem padColsRight_natAdd {m p₁ p₂ : ℕ} (M : Matrix (Fin m) (Fin p₂) R) (j : Fin m)
    (k₂ : Fin p₂) : padColsRight (p₁ := p₁) M j (Fin.natAdd p₁ k₂) = M j k₂ := by
  simp [padColsRight]

end BlockPadding

namespace Scheme

section Combination

variable {R : Type*} [CommSemiring R]

/-- Patching two schemes of formats `(n, m, p₁)` and `(n, m, p₂)` along the third dimension
yields a scheme of format `(n, m, p₁ + p₂)` and rank `r₁ + r₂` (`main.tex:465-475`). -/
@[expose]
def combineP {n m p₁ p₂ r₁ r₂ : ℕ} (S₁ : Scheme R n m p₁ r₁) (S₂ : Scheme R n m p₂ r₂) :
    Scheme R n m (p₁ + p₂) (r₁ + r₂) where
  left := Fin.addCases S₁.left S₂.left
  right := Fin.addCases (fun l₁ ↦ padColsLeft (p₂ := p₂) (S₁.right l₁))
    (fun l₂ ↦ padColsRight (p₁ := p₁) (S₂.right l₂))
  out := Fin.addCases (fun l₁ ↦ padColsLeft (p₂ := p₂) (S₁.out l₁))
    (fun l₂ ↦ padColsRight (p₁ := p₁) (S₂.out l₂))

/-- Patching two valid schemes along the third dimension yields a valid scheme
(`main.tex:465-475`). -/
theorem isValid_combineP {n m p₁ p₂ r₁ r₂ : ℕ} {S₁ : Scheme R n m p₁ r₁}
    {S₂ : Scheme R n m p₂ r₂} (h₁ : S₁.IsValid) (h₂ : S₂.IsValid) :
    (S₁.combineP S₂).IsValid := by
  rw [isValid_iff_brent] at h₁ h₂ ⊢
  intro i a b c j d
  refine Fin.addCases ?_ ?_ j <;> refine Fin.addCases ?_ ?_ d
  · intro d₁ j₁
    rw [Fin.sum_univ_add]
    have h2 :
        (∑ x : Fin r₂,
          (S₁.combineP S₂).left (Fin.natAdd r₁ x) a b *
          (S₁.combineP S₂).right (Fin.natAdd r₁ x) c (Fin.castAdd p₂ d₁) *
          (S₁.combineP S₂).out (Fin.natAdd r₁ x) i (Fin.castAdd p₂ j₁)) = 0 := by
      simp [combineP]
    rw [h2, add_zero]
    have h1 :
        (∑ x : Fin r₁,
          (S₁.combineP S₂).left (Fin.castAdd r₂ x) a b *
          (S₁.combineP S₂).right (Fin.castAdd r₂ x) c (Fin.castAdd p₂ d₁) *
          (S₁.combineP S₂).out (Fin.castAdd r₂ x) i (Fin.castAdd p₂ j₁)) =
        ∑ x : Fin r₁, S₁.left x a b * S₁.right x c d₁ * S₁.out x i j₁ := by
      simp [combineP]
    rw [h1, h₁ i a b c j₁ d₁]
    simp [Fin.castAdd_inj]
  · intro d₂ j₁
    rw [Fin.sum_univ_add]
    have hsum :
        (∑ x : Fin r₁,
          (S₁.combineP S₂).left (Fin.castAdd r₂ x) a b *
          (S₁.combineP S₂).right (Fin.castAdd r₂ x) c (Fin.natAdd p₁ d₂) *
          (S₁.combineP S₂).out (Fin.castAdd r₂ x) i (Fin.castAdd p₂ j₁)) +
        (∑ x : Fin r₂,
          (S₁.combineP S₂).left (Fin.natAdd r₁ x) a b *
          (S₁.combineP S₂).right (Fin.natAdd r₁ x) c (Fin.natAdd p₁ d₂) *
          (S₁.combineP S₂).out (Fin.natAdd r₁ x) i (Fin.castAdd p₂ j₁)) = 0 := by
      simp [combineP]
    rw [hsum]
    have hne : Fin.natAdd p₁ d₂ ≠ Fin.castAdd p₂ j₁ := by
      intro h
      have hv := congrArg Fin.val h
      simp only [Fin.val_natAdd, Fin.val_castAdd] at hv
      have := j₁.isLt
      omega
    simp [hne]
  · intro d₁ j₂
    rw [Fin.sum_univ_add]
    have hsum :
        (∑ x : Fin r₁,
          (S₁.combineP S₂).left (Fin.castAdd r₂ x) a b *
          (S₁.combineP S₂).right (Fin.castAdd r₂ x) c (Fin.castAdd p₂ d₁) *
          (S₁.combineP S₂).out (Fin.castAdd r₂ x) i (Fin.natAdd p₁ j₂)) +
        (∑ x : Fin r₂,
          (S₁.combineP S₂).left (Fin.natAdd r₁ x) a b *
          (S₁.combineP S₂).right (Fin.natAdd r₁ x) c (Fin.castAdd p₂ d₁) *
          (S₁.combineP S₂).out (Fin.natAdd r₁ x) i (Fin.natAdd p₁ j₂)) = 0 := by
      simp [combineP]
    rw [hsum]
    have hne : Fin.castAdd p₂ d₁ ≠ Fin.natAdd p₁ j₂ := by
      intro h
      have hv := congrArg Fin.val h
      simp only [Fin.val_natAdd, Fin.val_castAdd] at hv
      have := d₁.isLt
      omega
    simp [hne]
  · intro d₂ j₂
    rw [Fin.sum_univ_add]
    have h1 :
        (∑ x : Fin r₁,
          (S₁.combineP S₂).left (Fin.castAdd r₂ x) a b *
          (S₁.combineP S₂).right (Fin.castAdd r₂ x) c (Fin.natAdd p₁ d₂) *
          (S₁.combineP S₂).out (Fin.castAdd r₂ x) i (Fin.natAdd p₁ j₂)) = 0 := by
      simp [combineP]
    rw [h1, zero_add]
    have h2 :
        (∑ x : Fin r₂,
          (S₁.combineP S₂).left (Fin.natAdd r₁ x) a b *
          (S₁.combineP S₂).right (Fin.natAdd r₁ x) c (Fin.natAdd p₁ d₂) *
          (S₁.combineP S₂).out (Fin.natAdd r₁ x) i (Fin.natAdd p₁ j₂)) =
        ∑ x : Fin r₂, S₂.left x a b * S₂.right x c d₂ * S₂.out x i j₂ := by
      simp [combineP]
    rw [h2, h₂ i a b c j₂ d₂]
    simp [Fin.natAdd_inj]

/-- Block matrix multiplication identity `A (B | C) = (A B | A C)` realized directly by
`Scheme.combineP` (`main.tex:125-126`). -/
theorem eval_combineP {n m p₁ p₂ r₁ r₂ : ℕ} (S₁ : Scheme R n m p₁ r₁) (S₂ : Scheme R n m p₂ r₂)
    (A : Matrix (Fin n) (Fin m) R) (B : Matrix (Fin m) (Fin p₁) R)
    (C : Matrix (Fin m) (Fin p₂) R) :
    (S₁.combineP S₂).eval A (concatCols B C) = concatCols (S₁.eval A B) (S₂.eval A C) := by
  ext i k
  have hevL1 : ∀ l₁ : Fin r₁, (S₁.combineP S₂).evalLeft A (Fin.castAdd r₂ l₁) = S₁.evalLeft A l₁ :=
    fun l₁ ↦ by simp [evalLeft_apply, combineP]
  have hevL2 : ∀ l₂ : Fin r₂, (S₁.combineP S₂).evalLeft A (Fin.natAdd r₁ l₂) = S₂.evalLeft A l₂ :=
    fun l₂ ↦ by simp [evalLeft_apply, combineP]
  have hevR1 : ∀ l₁ : Fin r₁,
      (S₁.combineP S₂).evalRight (concatCols B C) (Fin.castAdd r₂ l₁) = S₁.evalRight B l₁ := by
    intro l₁
    simp only [evalRight_apply, combineP, Fin.addCases_left]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Fin.sum_univ_add]
    simp
  have hevR2 : ∀ l₂ : Fin r₂,
      (S₁.combineP S₂).evalRight (concatCols B C) (Fin.natAdd r₁ l₂) = S₂.evalRight C l₂ := by
    intro l₂
    simp only [evalRight_apply, combineP, Fin.addCases_right]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Fin.sum_univ_add]
    simp
  refine Fin.addCases ?_ ?_ k
  · intro k₁
    rw [eval_apply, Fin.sum_univ_add, concatCols_castAdd, eval_apply]
    simp only [hevL1, hevL2, hevR1, hevR2]
    have hzero :
        (∑ l₂ : Fin r₂, S₂.evalLeft A l₂ * S₂.evalRight C l₂ *
          (S₁.combineP S₂).out (Fin.natAdd r₁ l₂) i (Fin.castAdd p₂ k₁)) = 0 := by
      simp [combineP]
    rw [hzero, add_zero]
    simp [combineP]
  · intro k₂
    rw [eval_apply, Fin.sum_univ_add, concatCols_natAdd, eval_apply]
    simp only [hevL1, hevL2, hevR1, hevR2]
    have hzero :
        (∑ l₁ : Fin r₁, S₁.evalLeft A l₁ * S₁.evalRight B l₁ *
          (S₁.combineP S₂).out (Fin.castAdd r₂ l₁) i (Fin.natAdd p₁ k₂)) = 0 := by
      simp [combineP]
    rw [hzero, zero_add]
    simp [combineP]

/-- Patching two schemes of formats `(n₁, m, p)` and `(n₂, m, p)` along the first dimension yields
a scheme of format `(n₁ + n₂, m, p)` and rank `r₁ + r₂` (`main.tex:470-471`). -/
@[expose]
def combineN {n₁ n₂ m p r₁ r₂ : ℕ} (S₁ : Scheme R n₁ m p r₁) (S₂ : Scheme R n₂ m p r₂) :
    Scheme R (n₁ + n₂) m p (r₁ + r₂) :=
  (S₁.transpose.combineP S₂.transpose).transpose

/-- Patching two valid schemes along the first dimension yields a valid scheme. -/
theorem isValid_combineN {n₁ n₂ m p r₁ r₂ : ℕ} {S₁ : Scheme R n₁ m p r₁}
    {S₂ : Scheme R n₂ m p r₂} (h₁ : S₁.IsValid) (h₂ : S₂.IsValid) :
    (S₁.combineN S₂).IsValid :=
  isValid_transpose (isValid_combineP (isValid_transpose h₁) (isValid_transpose h₂))

/-- Patching two schemes of formats `(n, m₁, p)` and `(n, m₂, p)` along the middle dimension yields
a scheme of format `(n, m₁ + m₂, p)` and rank `r₁ + r₂` (`main.tex:470-474`). -/
@[expose]
def combineM {n m₁ m₂ p r₁ r₂ : ℕ} (S₁ : Scheme R n m₁ p r₁) (S₂ : Scheme R n m₂ p r₂) :
    Scheme R n (m₁ + m₂) p (r₁ + r₂) :=
  (S₁.cyclicShift.cyclicShift.combineP S₂.cyclicShift.cyclicShift).cyclicShift

/-- Patching two valid schemes along the middle dimension yields a valid scheme. -/
theorem isValid_combineM {n m₁ m₂ p r₁ r₂ : ℕ} {S₁ : Scheme R n m₁ p r₁}
    {S₂ : Scheme R n m₂ p r₂} (h₁ : S₁.IsValid) (h₂ : S₂.IsValid) :
    (S₁.combineM S₂).IsValid :=
  isValid_cyclicShift
    (isValid_combineP (isValid_cyclicShift (isValid_cyclicShift h₁))
      (isValid_cyclicShift (isValid_cyclicShift h₂)))

end Combination

section Extension

variable {R : Type*} [CommSemiring R]

/-- Right-dimension extension of a `(n, m, p)` scheme of rank `r` to a `(n, m, p + 1)` scheme of
rank `r + n * m`, obtained by patching with the `(n, m, 1)` standard scheme
(`main.tex:140-143`, `429-468`). -/
@[expose]
def extendP {n m p r : ℕ} (S : Scheme R n m p r) : Scheme R n m (p + 1) (r + n * m) :=
  (S.combineP (Scheme.standard R n m 1)).reindex (finCongr (by rw [mul_one]))

/-- Extending a valid scheme along the third dimension yields a valid scheme. -/
theorem isValid_extendP {n m p r : ℕ} {S : Scheme R n m p r} (h : S.IsValid) :
    S.extendP.IsValid :=
  isValid_reindex _ (isValid_combineP h (isValid_standard R n m 1))

/-- Middle-dimension extension of a `(n, m, p)` scheme of rank `r` to a `(n, m + 1, p)` scheme of
rank `r + n * p`, obtained by patching with the `(n, 1, p)` standard scheme
(`main.tex:140-143`, `470-471`). -/
@[expose]
def extendM {n m p r : ℕ} (S : Scheme R n m p r) : Scheme R n (m + 1) p (r + n * p) :=
  (S.combineM (Scheme.standard R n 1 p)).reindex (finCongr (by rw [mul_one]))

/-- Extending a valid scheme along the middle dimension yields a valid scheme. -/
theorem isValid_extendM {n m p r : ℕ} {S : Scheme R n m p r} (h : S.IsValid) :
    S.extendM.IsValid :=
  isValid_reindex _ (isValid_combineM h (isValid_standard R n 1 p))

/-- First-dimension extension of a `(n, m, p)` scheme of rank `r` to a `(n + 1, m, p)` scheme of
rank `r + m * p`, obtained by patching with the `(1, m, p)` standard scheme
(`main.tex:140-143`, `470-471`). -/
@[expose]
def extendN {n m p r : ℕ} (S : Scheme R n m p r) : Scheme R (n + 1) m p (r + m * p) :=
  (S.combineN (Scheme.standard R 1 m p)).reindex (finCongr (by rw [one_mul]))

/-- Extending a valid scheme along the first dimension yields a valid scheme. -/
theorem isValid_extendN {n m p r : ℕ} {S : Scheme R n m p r} (h : S.IsValid) :
    S.extendN.IsValid :=
  isValid_reindex _ (isValid_combineN h (isValid_standard R 1 m p))

end Extension

section Projection

variable {R : Type*} [CommSemiring R]

/-- Project a `(n, m, p + 1)` scheme to `(n, m, p)` by setting column `k₀` of `B` and `C` to zero
and dropping those variables (`main.tex:145-165`). -/
@[expose, simps]
def projectP {n m p r : ℕ} (S : Scheme R n m (p + 1) r) (k₀ : Fin (p + 1)) :
    Scheme R n m p r where
  left := S.left
  right l := Matrix.of fun j k ↦ S.right l j (k₀.succAbove k)
  out l := Matrix.of fun i k ↦ S.out l i (k₀.succAbove k)

/-- Projecting a valid scheme along the third dimension preserves validity (`main.tex:145-165`). -/
theorem isValid_projectP {n m p r : ℕ} {S : Scheme R n m (p + 1) r} (h : S.IsValid)
    (k₀ : Fin (p + 1)) : (S.projectP k₀).IsValid := by
  rw [isValid_iff_brent] at h ⊢
  intro i a b c j d
  simpa only [projectP_left, projectP_right, projectP_out, Matrix.of_apply,
    Fin.succAbove_right_injective.eq_iff] using h i a b c (k₀.succAbove j) (k₀.succAbove d)

/-- Evaluating `S.projectP (Fin.last p)` on `(A, B)` agrees with evaluating `S` on `A` and `B`
zero-padded with an extra last column, then dropping the last column of the output
(`main.tex:148-165`). -/
theorem eval_projectP_last {n m p r : ℕ} (S : Scheme R n m (p + 1) r)
    (A : Matrix (Fin n) (Fin m) R) (B : Matrix (Fin m) (Fin p) R) (i : Fin n) (k : Fin p) :
    (S.projectP (Fin.last p)).eval A B i k =
      S.eval A (padColsLeft (p₂ := 1) B) i k.castSucc := by
  have hevL : ∀ l : Fin r, (S.projectP (Fin.last p)).evalLeft A l = S.evalLeft A l := fun l ↦ by
    simp only [evalLeft_apply, projectP_left]
  have hevR : ∀ l : Fin r,
      (S.projectP (Fin.last p)).evalRight B l = S.evalRight (padColsLeft (p₂ := 1) B) l := by
    intro l
    simp only [evalRight_apply, projectP_right, Matrix.of_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Fin.sum_univ_castSucc]
    have hzero :
        S.right l j (Fin.last p) * padColsLeft (p₂ := 1) B j (Fin.last p) = 0 := by
      have hlast : Fin.last p = Fin.natAdd p (0 : Fin 1) := by ext; simp
      rw [hlast, padColsLeft_natAdd, mul_zero]
    rw [hzero, add_zero]
    refine Finset.sum_congr rfl fun k' _ ↦ ?_
    have hcs : k'.castSucc = Fin.castAdd 1 k' := rfl
    rw [Fin.succAbove_last, hcs, padColsLeft_castAdd]
  simp only [eval_apply, hevL, hevR, projectP_out, Matrix.of_apply, Fin.succAbove_last]

/-- Project a `(n, m + 1, p)` scheme to `(n, m, p)` by dropping column `j₀` of `A` and row `j₀`
of `B` (`main.tex:145-148`). -/
@[expose, simps]
def projectM {n m p r : ℕ} (S : Scheme R n (m + 1) p r) (j₀ : Fin (m + 1)) :
    Scheme R n m p r where
  left l := Matrix.of fun i j ↦ S.left l i (j₀.succAbove j)
  right l := Matrix.of fun j k ↦ S.right l (j₀.succAbove j) k
  out := S.out

/-- Projecting a valid scheme along the middle dimension preserves validity. -/
theorem isValid_projectM {n m p r : ℕ} {S : Scheme R n (m + 1) p r} (h : S.IsValid)
    (j₀ : Fin (m + 1)) : (S.projectM j₀).IsValid := by
  rw [isValid_iff_brent] at h ⊢
  intro i a b c j d
  simpa only [projectM_left, projectM_right, projectM_out, Matrix.of_apply,
    Fin.succAbove_right_injective.eq_iff] using h i a (j₀.succAbove b) (j₀.succAbove c) j d

/-- Project a `(n + 1, m, p)` scheme to `(n, m, p)` by dropping row `i₀` of `A` and row `i₀`
of `C` (`main.tex:145-148`). -/
@[expose, simps]
def projectN {n m p r : ℕ} (S : Scheme R (n + 1) m p r) (i₀ : Fin (n + 1)) :
    Scheme R n m p r where
  left l := Matrix.of fun i j ↦ S.left l (i₀.succAbove i) j
  right := S.right
  out l := Matrix.of fun i k ↦ S.out l (i₀.succAbove i) k

/-- Projecting a valid scheme along the first dimension preserves validity. -/
theorem isValid_projectN {n m p r : ℕ} {S : Scheme R (n + 1) m p r} (h : S.IsValid)
    (i₀ : Fin (n + 1)) : (S.projectN i₀).IsValid := by
  rw [isValid_iff_brent] at h ⊢
  intro i a b c j d
  simpa only [projectN_left, projectN_right, projectN_out, Matrix.of_apply,
    Fin.succAbove_right_injective.eq_iff] using h (i₀.succAbove i) (i₀.succAbove a) b c j d

end Projection

end Scheme

namespace ExactScheme

variable {R : Type*} [CommSemiring R]

/-- Patch two exact schemes along the third dimension (`main.tex:465-475`). -/
def combineP {n m p₁ p₂ : ℕ} (E₁ : ExactScheme R n m p₁) (E₂ : ExactScheme R n m p₂) :
    ExactScheme R n m (p₁ + p₂) where
  rank := E₁.rank + E₂.rank
  scheme := E₁.scheme.combineP E₂.scheme
  valid := Scheme.isValid_combineP E₁.valid E₂.valid

@[simp]
theorem combineP_rank {n m p₁ p₂ : ℕ} (E₁ : ExactScheme R n m p₁) (E₂ : ExactScheme R n m p₂) :
    (E₁.combineP E₂).rank = E₁.rank + E₂.rank := by
  rfl

/-- Patch two exact schemes along the middle dimension (`main.tex:470-474`). -/
def combineM {n m₁ m₂ p : ℕ} (E₁ : ExactScheme R n m₁ p) (E₂ : ExactScheme R n m₂ p) :
    ExactScheme R n (m₁ + m₂) p where
  rank := E₁.rank + E₂.rank
  scheme := E₁.scheme.combineM E₂.scheme
  valid := Scheme.isValid_combineM E₁.valid E₂.valid

@[simp]
theorem combineM_rank {n m₁ m₂ p : ℕ} (E₁ : ExactScheme R n m₁ p) (E₂ : ExactScheme R n m₂ p) :
    (E₁.combineM E₂).rank = E₁.rank + E₂.rank := by
  rfl

/-- Patch two exact schemes along the first dimension (`main.tex:470-471`). -/
def combineN {n₁ n₂ m p : ℕ} (E₁ : ExactScheme R n₁ m p) (E₂ : ExactScheme R n₂ m p) :
    ExactScheme R (n₁ + n₂) m p where
  rank := E₁.rank + E₂.rank
  scheme := E₁.scheme.combineN E₂.scheme
  valid := Scheme.isValid_combineN E₁.valid E₂.valid

@[simp]
theorem combineN_rank {n₁ n₂ m p : ℕ} (E₁ : ExactScheme R n₁ m p) (E₂ : ExactScheme R n₂ m p) :
    (E₁.combineN E₂).rank = E₁.rank + E₂.rank := by
  rfl

/-- Extend an exact `(n, m, p)` scheme to `(n, m, p + 1)` (`main.tex:140-143`). -/
def extendP {n m p : ℕ} (E : ExactScheme R n m p) : ExactScheme R n m (p + 1) where
  rank := E.rank + n * m
  scheme := E.scheme.extendP
  valid := Scheme.isValid_extendP E.valid

@[simp]
theorem extendP_rank {n m p : ℕ} (E : ExactScheme R n m p) :
    E.extendP.rank = E.rank + n * m := by
  rfl

/-- Extend an exact `(n, m, p)` scheme to `(n, m + 1, p)` (`main.tex:140-143`). -/
def extendM {n m p : ℕ} (E : ExactScheme R n m p) : ExactScheme R n (m + 1) p where
  rank := E.rank + n * p
  scheme := E.scheme.extendM
  valid := Scheme.isValid_extendM E.valid

@[simp]
theorem extendM_rank {n m p : ℕ} (E : ExactScheme R n m p) :
    E.extendM.rank = E.rank + n * p := by
  rfl

/-- Extend an exact `(n, m, p)` scheme to `(n + 1, m, p)` (`main.tex:140-143`). -/
def extendN {n m p : ℕ} (E : ExactScheme R n m p) : ExactScheme R (n + 1) m p where
  rank := E.rank + m * p
  scheme := E.scheme.extendN
  valid := Scheme.isValid_extendN E.valid

@[simp]
theorem extendN_rank {n m p : ℕ} (E : ExactScheme R n m p) :
    E.extendN.rank = E.rank + m * p := by
  rfl

/-- Project an exact `(n, m, p + 1)` scheme to `(n, m, p)` (`main.tex:145-165`). -/
def projectP {n m p : ℕ} (E : ExactScheme R n m (p + 1)) (k₀ : Fin (p + 1)) :
    ExactScheme R n m p where
  rank := E.rank
  scheme := E.scheme.projectP k₀
  valid := Scheme.isValid_projectP E.valid k₀

@[simp]
theorem projectP_rank {n m p : ℕ} (E : ExactScheme R n m (p + 1)) (k₀ : Fin (p + 1)) :
    (E.projectP k₀).rank = E.rank := by
  rfl

/-- Project an exact `(n, m + 1, p)` scheme to `(n, m, p)` (`main.tex:145-148`). -/
def projectM {n m p : ℕ} (E : ExactScheme R n (m + 1) p) (j₀ : Fin (m + 1)) :
    ExactScheme R n m p where
  rank := E.rank
  scheme := E.scheme.projectM j₀
  valid := Scheme.isValid_projectM E.valid j₀

@[simp]
theorem projectM_rank {n m p : ℕ} (E : ExactScheme R n (m + 1) p) (j₀ : Fin (m + 1)) :
    (E.projectM j₀).rank = E.rank := by
  rfl

/-- Project an exact `(n + 1, m, p)` scheme to `(n, m, p)` (`main.tex:145-148`). -/
def projectN {n m p : ℕ} (E : ExactScheme R (n + 1) m p) (i₀ : Fin (n + 1)) :
    ExactScheme R n m p where
  rank := E.rank
  scheme := E.scheme.projectN i₀
  valid := Scheme.isValid_projectN E.valid i₀

@[simp]
theorem projectN_rank {n m p : ℕ} (E : ExactScheme R (n + 1) m p) (i₀ : Fin (n + 1)) :
    (E.projectN i₀).rank = E.rank := by
  rfl

end ExactScheme

section RankInequalities

/-- Subadditivity of `Cslib.Tensor.Rank` along the third matrix dimension (`main.tex:465-475`). -/
theorem rank_mm_add_right {R : Type*} [CommSemiring R] {n m p₁ p₂ r₁ r₂ : ℕ}
    (h₁ : Tensor.Rank r₁ (Tensor.mm n m p₁ : Tensor R _ _ _))
    (h₂ : Tensor.Rank r₂ (Tensor.mm n m p₂ : Tensor R _ _ _)) :
    Tensor.Rank (r₁ + r₂) (Tensor.mm n m (p₁ + p₂) : Tensor R _ _ _) := by
  obtain ⟨S₁, hS₁⟩ := rank_mm_iff_exists_valid_scheme.mp h₁
  obtain ⟨S₂, hS₂⟩ := rank_mm_iff_exists_valid_scheme.mp h₂
  exact (S₁.combineP S₂).rank_of_isValid (Scheme.isValid_combineP hS₁ hS₂)

/-- Subadditivity of `Cslib.Tensor.Rank` along the middle matrix dimension (`main.tex:470-474`). -/
theorem rank_mm_add_mid {R : Type*} [CommSemiring R] {n m₁ m₂ p r₁ r₂ : ℕ}
    (h₁ : Tensor.Rank r₁ (Tensor.mm n m₁ p : Tensor R _ _ _))
    (h₂ : Tensor.Rank r₂ (Tensor.mm n m₂ p : Tensor R _ _ _)) :
    Tensor.Rank (r₁ + r₂) (Tensor.mm n (m₁ + m₂) p : Tensor R _ _ _) := by
  obtain ⟨S₁, hS₁⟩ := rank_mm_iff_exists_valid_scheme.mp h₁
  obtain ⟨S₂, hS₂⟩ := rank_mm_iff_exists_valid_scheme.mp h₂
  exact (S₁.combineM S₂).rank_of_isValid (Scheme.isValid_combineM hS₁ hS₂)

/-- Subadditivity of `Cslib.Tensor.Rank` along the first matrix dimension (`main.tex:470-471`). -/
theorem rank_mm_add_left {R : Type*} [CommSemiring R] {n₁ n₂ m p r₁ r₂ : ℕ}
    (h₁ : Tensor.Rank r₁ (Tensor.mm n₁ m p : Tensor R _ _ _))
    (h₂ : Tensor.Rank r₂ (Tensor.mm n₂ m p : Tensor R _ _ _)) :
    Tensor.Rank (r₁ + r₂) (Tensor.mm (n₁ + n₂) m p : Tensor R _ _ _) := by
  obtain ⟨S₁, hS₁⟩ := rank_mm_iff_exists_valid_scheme.mp h₁
  obtain ⟨S₂, hS₂⟩ := rank_mm_iff_exists_valid_scheme.mp h₂
  exact (S₁.combineN S₂).rank_of_isValid (Scheme.isValid_combineN hS₁ hS₂)

/-- Subadditivity of `tensorRank` along the third dimension (`main.tex:465-475`). -/
theorem tensorRank_add_right_le (R : Type*) [CommSemiring R] (n m p₁ p₂ : ℕ) :
    tensorRank R n m (p₁ + p₂) ≤ tensorRank R n m p₁ + tensorRank R n m p₂ :=
  tensorRank_le_of_rank (rank_mm_add_right (rank_tensorRank R n m p₁) (rank_tensorRank R n m p₂))

/-- Subadditivity of `tensorRank` along the middle dimension (`main.tex:470-474`). -/
theorem tensorRank_add_mid_le (R : Type*) [CommSemiring R] (n m₁ m₂ p : ℕ) :
    tensorRank R n (m₁ + m₂) p ≤ tensorRank R n m₁ p + tensorRank R n m₂ p :=
  tensorRank_le_of_rank (rank_mm_add_mid (rank_tensorRank R n m₁ p) (rank_tensorRank R n m₂ p))

/-- Subadditivity of `tensorRank` along the first dimension (`main.tex:470-471`). -/
theorem tensorRank_add_left_le (R : Type*) [CommSemiring R] (n₁ n₂ m p : ℕ) :
    tensorRank R (n₁ + n₂) m p ≤ tensorRank R n₁ m p + tensorRank R n₂ m p :=
  tensorRank_le_of_rank (rank_mm_add_left (rank_tensorRank R n₁ m p) (rank_tensorRank R n₂ m p))

/-- Rectangular tensor restriction monotonicity: if `n₁ ≤ n₂`, `m₁ ≤ m₂`, and `p₁ ≤ p₂`, then
`Cslib.Tensor.mm n₁ m₁ p₁` is a restriction of `Cslib.Tensor.mm n₂ m₂ p₂`, generalizing
`Cslib.Tensor.isRestriction_mm_of_le` (`main.tex:145-165`). -/
theorem isRestriction_mm_of_le_triple (R : Type*) [CommSemiring R]
    {n₁ m₁ p₁ n₂ m₂ p₂ : ℕ} (hn : n₁ ≤ n₂) (hm : m₁ ≤ m₂) (hp : p₁ ≤ p₂) :
    Tensor.IsRestriction (Tensor.mm n₁ m₁ p₁ : Tensor R _ _ _)
      (Tensor.mm n₂ m₂ p₂ : Tensor R _ _ _) := by
  let α : Matrix (Fin n₂ × Fin m₂) (Fin n₁ × Fin m₁) R :=
    Matrix.of fun x y ↦ if x = (Fin.castLE hn y.1, Fin.castLE hm y.2) then 1 else 0
  let β : Matrix (Fin m₂ × Fin p₂) (Fin m₁ × Fin p₁) R :=
    Matrix.of fun x y ↦ if x = (Fin.castLE hm y.1, Fin.castLE hp y.2) then 1 else 0
  let γ : Matrix (Fin n₁ × Fin p₁) (Fin n₂ × Fin p₂) R :=
    Matrix.of fun x y ↦ if (Fin.castLE hn x.1, Fin.castLE hp x.2) = y then 1 else 0
  refine ⟨α, β, γ, ?_⟩
  funext ⟨a, b⟩ ⟨c, d⟩ ⟨i, j⟩
  simp only [Tensor.restrict, α, β, γ, Matrix.of_apply]
  rw [Finset.sum_eq_single (Fin.castLE hn a, Fin.castLE hm b)]
  · rw [Finset.sum_eq_single (Fin.castLE hm c, Fin.castLE hp d)]
    · rw [Finset.sum_eq_single (Fin.castLE hn i, Fin.castLE hp j)]
      · simp only [↓reduceIte, one_mul, mul_one, Tensor.mm_apply]
        simp only [Fin.ext_iff, Fin.val_castLE]
      · intro z _ hz
        have : ¬ (Fin.castLE hn i, Fin.castLE hp j) = z := fun h ↦ hz h.symm
        simp [this]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro y _ hy
      simp [hy]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro x _ hx
    simp [hx]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Rectangular monotonicity of `Cslib.Tensor.Rank` for matrix multiplication tensors
(`main.tex:145-165`). -/
theorem rank_mm_mono {R : Type*} [CommSemiring R] {n₁ m₁ p₁ n₂ m₂ p₂ r : ℕ}
    (hn : n₁ ≤ n₂) (hm : m₁ ≤ m₂) (hp : p₁ ≤ p₂)
    (h : Tensor.Rank r (Tensor.mm n₂ m₂ p₂ : Tensor R _ _ _)) :
    Tensor.Rank r (Tensor.mm n₁ m₁ p₁ : Tensor R _ _ _) :=
  Tensor.IsRestriction.trans (isRestriction_mm_of_le_triple R hn hm hp) h

/-- Rectangular monotonicity of `tensorRank` (`main.tex:145-165`). -/
theorem tensorRank_mono (R : Type*) [CommSemiring R] {n₁ m₁ p₁ n₂ m₂ p₂ : ℕ}
    (hn : n₁ ≤ n₂) (hm : m₁ ≤ m₂) (hp : p₁ ≤ p₂) :
    tensorRank R n₁ m₁ p₁ ≤ tensorRank R n₂ m₂ p₂ :=
  tensorRank_le_of_rank (rank_mm_mono hn hm hp (rank_tensorRank R n₂ m₂ p₂))

/-- Extending Strassen's rank-7 `(2, 2, 2)` scheme yields a rank-11 `(2, 2, 3)` scheme
(`main.tex:124-126`). -/
theorem strassen_extendP_rank (R : Type*) [CommRing R] :
    (ExactScheme.strassen R).extendP.rank = 11 := by
  simp

/-- Rank-11 upper bound for `(2, 2, 3)` matrix multiplication over every commutative ring `R`
(`main.tex:124-126`). -/
theorem rank_mm_two_two_three (R : Type*) [CommRing R] :
    Tensor.Rank 11 (Tensor.mm 2 2 3 : Tensor R _ _ _) := by
  simpa using (ExactScheme.strassen R).extendP.rank_bound

/-- Tensor rank upper bound `tensorRank R 2 2 3 ≤ 11` over every commutative ring `R`
(`main.tex:124-126`). -/
theorem tensorRank_two_two_three_le (R : Type*) [CommRing R] :
    tensorRank R 2 2 3 ≤ 11 :=
  tensorRank_le_of_rank (rank_mm_two_two_three R)

/-- Hopcroft–Kerr / Strassen upper bound for all `(2, 2, p)` matrix multiplication formats over
any commutative ring `R`: `rank(2, 2, p) ≤ 7 * (p / 2) + 4 * (p % 2)` (`main.tex:57-58`). -/
theorem rank_mm_two_two_p (R : Type*) [CommRing R] :
    ∀ p : ℕ, Tensor.Rank (7 * (p / 2) + 4 * (p % 2)) (Tensor.mm 2 2 p : Tensor R _ _ _)
  | 0 => by
    simpa using (ExactScheme.standard R 2 2 0).rank_bound
  | 1 => by
    simpa using (ExactScheme.standard R 2 2 1).rank_bound
  | p + 2 => by
    have ih := rank_mm_two_two_p R p
    have h2 : Tensor.Rank 7 (Tensor.mm 2 2 2 : Tensor R _ _ _) := rank_mm_two_two_two R
    have hadd := rank_mm_add_right ih h2
    have hnum : 7 * (p / 2) + 4 * (p % 2) + 7 = 7 * ((p + 2) / 2) + 4 * ((p + 2) % 2) := by
      omega
    rwa [hnum] at hadd

/-- Tensor rank upper bound for the `(2, 2, p)` family over any commutative ring `R`
(`main.tex:57-58`). -/
theorem tensorRank_two_two_p_le (R : Type*) [CommRing R] (p : ℕ) :
    tensorRank R 2 2 p ≤ 7 * (p / 2) + 4 * (p % 2) :=
  tensorRank_le_of_rank (rank_mm_two_two_p R p)

/-- Extending any exact `(3, 4, 5)` scheme to `(3, 4, 6)` adds exactly `12` multiplications
(`main.tex:430-468`). -/
theorem extendP_345_rank {R : Type*} [CommSemiring R] (E : ExactScheme R 3 4 5) :
    E.extendP.rank = E.rank + 12 := by
  simp

/-- The six Section 5 patching inequalities for format `(3, 4, 6)` (`main.tex:466-474`). -/
theorem section5_346_patching_bounds (R : Type*) [CommSemiring R] :
    tensorRank R 3 4 6 ≤ tensorRank R 3 4 5 + 12 ∧
    tensorRank R 3 4 6 ≤ tensorRank R 3 3 6 + 18 ∧
    tensorRank R 3 4 6 ≤ tensorRank R 2 4 6 + 24 ∧
    tensorRank R 3 4 6 ≤ tensorRank R 3 4 2 + tensorRank R 3 4 4 ∧
    tensorRank R 3 4 6 ≤ 2 * tensorRank R 3 4 3 ∧
    tensorRank R 3 4 6 ≤ 2 * tensorRank R 3 2 6 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (tensorRank_add_right_le R 3 4 5 1).trans
      (Nat.add_le_add_left (tensorRank_le_mul R 3 4 1) _)
  · exact (tensorRank_add_mid_le R 3 3 1 6).trans
      (Nat.add_le_add_left (tensorRank_le_mul R 3 1 6) _)
  · exact (tensorRank_add_left_le R 2 1 4 6).trans
      (Nat.add_le_add_left (tensorRank_le_mul R 1 4 6) _)
  · exact tensorRank_add_right_le R 3 4 2 4
  · simpa [two_mul] using tensorRank_add_right_le R 3 4 3 3
  · simpa [two_mul] using tensorRank_add_mid_le R 3 2 2 6

/-- The Section 5 genealogy patching inequalities for `(3, 6, 8)` and `(3, 3, 8)`
(`main.tex:501-512`). -/
theorem section5_368_genealogy_bounds (R : Type*) [CommSemiring R] :
    tensorRank R 3 6 8 ≤ 2 * tensorRank R 3 3 8 ∧
    tensorRank R 3 3 8 ≤ tensorRank R 3 3 7 + 9 ∧
    tensorRank R 3 3 8 ≤ tensorRank R 3 3 6 + tensorRank R 2 3 3 ∧
    tensorRank R 3 3 8 ≤ tensorRank R 3 3 5 + tensorRank R 3 3 3 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa [two_mul] using tensorRank_add_mid_le R 3 3 3 8
  · exact (tensorRank_add_right_le R 3 3 7 1).trans
      (Nat.add_le_add_left (tensorRank_le_mul R 3 3 1) _)
  · rw [← tensorRank_332_eq_233 R]
    exact tensorRank_add_right_le R 3 3 6 2
  · exact tensorRank_add_right_le R 3 3 5 3

end RankInequalities

section MetaFlipGraph

/-- A vertex of the meta flip graph over `R`: a matrix multiplication format `(n, m, p)` paired
with a valid multiplication scheme of that format (`main.tex:138-169`). -/
structure MetaVertex (R : Type*) [CommSemiring R] where
  /-- Number of rows of the left input matrix `A`. -/
  n : ℕ
  /-- Shared inner dimension of `A` and `B`. -/
  m : ℕ
  /-- Number of columns of the right input matrix `B`. -/
  p : ℕ
  /-- An exact multiplication scheme of format `(n, m, p)`. -/
  scheme : ExactScheme R n m p

/-- Directed edges of the meta flip graph (`main.tex:138-169`): fixed-format flip, reduction, and
plus edges, together with extension and projection edges in each of the three dimensions. -/
inductive MetaFlipEdge {R : Type*} [CommRing R] : MetaVertex R → MetaVertex R → Prop where
  | flip {n m p : ℕ} {E₁ E₂ : ExactScheme R n m p} (h : FlipEdge E₁ E₂) :
      MetaFlipEdge ⟨n, m, p, E₁⟩ ⟨n, m, p, E₂⟩
  | extendP {n m p : ℕ} (E : ExactScheme R n m p) :
      MetaFlipEdge ⟨n, m, p, E⟩ ⟨n, m, p + 1, E.extendP⟩
  | extendM {n m p : ℕ} (E : ExactScheme R n m p) :
      MetaFlipEdge ⟨n, m, p, E⟩ ⟨n, m + 1, p, E.extendM⟩
  | extendN {n m p : ℕ} (E : ExactScheme R n m p) :
      MetaFlipEdge ⟨n, m, p, E⟩ ⟨n + 1, m, p, E.extendN⟩
  | projectP {n m p : ℕ} (E : ExactScheme R n m (p + 1)) (k₀ : Fin (p + 1)) :
      MetaFlipEdge ⟨n, m, p + 1, E⟩ ⟨n, m, p, E.projectP k₀⟩
  | projectM {n m p : ℕ} (E : ExactScheme R n (m + 1) p) (j₀ : Fin (m + 1)) :
      MetaFlipEdge ⟨n, m + 1, p, E⟩ ⟨n, m, p, E.projectM j₀⟩
  | projectN {n m p : ℕ} (E : ExactScheme R (n + 1) m p) (i₀ : Fin (n + 1)) :
      MetaFlipEdge ⟨n + 1, m, p, E⟩ ⟨n, m, p, E.projectN i₀⟩

/-- Reachability (directed path existence) in the meta flip graph (`main.tex:167-169`). -/
inductive MetaFlipReachable {R : Type*} [CommRing R] : MetaVertex R → MetaVertex R → Prop where
  | refl (v : MetaVertex R) : MetaFlipReachable v v
  | head {v₁ v₂ v₃ : MetaVertex R} (h₁ : MetaFlipEdge v₁ v₂)
      (h₂ : MetaFlipReachable v₂ v₃) : MetaFlipReachable v₁ v₃

namespace MetaFlipReachable

variable {R : Type*} [CommRing R]

/-- A single meta flip edge yields a length-1 path. -/
theorem single {v₁ v₂ : MetaVertex R} (h : MetaFlipEdge v₁ v₂) : MetaFlipReachable v₁ v₂ :=
  head h (refl v₂)

/-- Concatenation of two paths in the meta flip graph. -/
theorem trans {v₁ v₂ v₃ : MetaVertex R} (h₁₂ : MetaFlipReachable v₁ v₂)
    (h₂₃ : MetaFlipReachable v₂ v₃) : MetaFlipReachable v₁ v₃ := by
  induction h₁₂ with
  | refl => exact h₂₃
  | head he _ ih => exact head he (ih h₂₃)

/-- Any fixed-format flip-graph path lifts to a path in the meta flip graph. -/
theorem of_flipReachable {n m p : ℕ} {E₁ E₂ : ExactScheme R n m p} (h : FlipReachable E₁ E₂) :
    MetaFlipReachable ⟨n, m, p, E₁⟩ ⟨n, m, p, E₂⟩ :=
  FlipReachable.ind (P := fun E ↦ MetaFlipReachable ⟨n, m, p, E₁⟩ ⟨n, m, p, E⟩)
    (refl _) (fun _ he ih ↦ ih.trans (single (MetaFlipEdge.flip he))) h

end MetaFlipReachable

private lemma metaFlipReachable_inc_p {R : Type*} [CommRing R] {n m p : ℕ}
    (E : ExactScheme R n m p) :
    ∀ d : ℕ, ∃ E' : ExactScheme R n m (p + d),
      MetaFlipReachable ⟨n, m, p, E⟩ ⟨n, m, p + d, E'⟩
  | 0 => ⟨E, MetaFlipReachable.refl _⟩
  | d + 1 => by
    obtain ⟨E', h⟩ := metaFlipReachable_inc_p E d
    exact ⟨E'.extendP, h.trans (MetaFlipReachable.single (MetaFlipEdge.extendP E'))⟩

private lemma metaFlipReachable_dec_p {R : Type*} [CommRing R] {n m : ℕ} :
    ∀ (d p' : ℕ) (E : ExactScheme R n m (p' + d)),
      ∃ E' : ExactScheme R n m p', MetaFlipReachable ⟨n, m, p' + d, E⟩ ⟨n, m, p', E'⟩
  | 0, _, E => ⟨E, MetaFlipReachable.refl _⟩
  | d + 1, p', E => by
    have hstep : MetaFlipEdge ⟨n, m, p' + d + 1, E⟩
        ⟨n, m, p' + d, E.projectP (Fin.last (p' + d))⟩ :=
      MetaFlipEdge.projectP E (Fin.last (p' + d))
    obtain ⟨E', h⟩ := metaFlipReachable_dec_p d p' (E.projectP (Fin.last (p' + d)))
    exact ⟨E', MetaFlipReachable.head hstep h⟩

private lemma metaFlipReachable_change_p {R : Type*} [CommRing R] {n m p : ℕ}
    (E : ExactScheme R n m p) (p' : ℕ) :
    ∃ E' : ExactScheme R n m p', MetaFlipReachable ⟨n, m, p, E⟩ ⟨n, m, p', E'⟩ := by
  by_cases h : p ≤ p'
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    exact metaFlipReachable_inc_p E d
  · have h' : p' ≤ p := by omega
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h'
    exact metaFlipReachable_dec_p d p' E

private lemma metaFlipReachable_inc_m {R : Type*} [CommRing R] {n m p : ℕ}
    (E : ExactScheme R n m p) :
    ∀ d : ℕ, ∃ E' : ExactScheme R n (m + d) p,
      MetaFlipReachable ⟨n, m, p, E⟩ ⟨n, m + d, p, E'⟩
  | 0 => ⟨E, MetaFlipReachable.refl _⟩
  | d + 1 => by
    obtain ⟨E', h⟩ := metaFlipReachable_inc_m E d
    exact ⟨E'.extendM, h.trans (MetaFlipReachable.single (MetaFlipEdge.extendM E'))⟩

private lemma metaFlipReachable_dec_m {R : Type*} [CommRing R] {n p : ℕ} :
    ∀ (d m' : ℕ) (E : ExactScheme R n (m' + d) p),
      ∃ E' : ExactScheme R n m' p, MetaFlipReachable ⟨n, m' + d, p, E⟩ ⟨n, m', p, E'⟩
  | 0, _, E => ⟨E, MetaFlipReachable.refl _⟩
  | d + 1, m', E => by
    have hstep : MetaFlipEdge ⟨n, m' + d + 1, p, E⟩
        ⟨n, m' + d, p, E.projectM (Fin.last (m' + d))⟩ :=
      MetaFlipEdge.projectM E (Fin.last (m' + d))
    obtain ⟨E', h⟩ := metaFlipReachable_dec_m d m' (E.projectM (Fin.last (m' + d)))
    exact ⟨E', MetaFlipReachable.head hstep h⟩

private lemma metaFlipReachable_change_m {R : Type*} [CommRing R] {n m p : ℕ}
    (E : ExactScheme R n m p) (m' : ℕ) :
    ∃ E' : ExactScheme R n m' p, MetaFlipReachable ⟨n, m, p, E⟩ ⟨n, m', p, E'⟩ := by
  by_cases h : m ≤ m'
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    exact metaFlipReachable_inc_m E d
  · have h' : m' ≤ m := by omega
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h'
    exact metaFlipReachable_dec_m d m' E

private lemma metaFlipReachable_inc_n {R : Type*} [CommRing R] {n m p : ℕ}
    (E : ExactScheme R n m p) :
    ∀ d : ℕ, ∃ E' : ExactScheme R (n + d) m p,
      MetaFlipReachable ⟨n, m, p, E⟩ ⟨n + d, m, p, E'⟩
  | 0 => ⟨E, MetaFlipReachable.refl _⟩
  | d + 1 => by
    obtain ⟨E', h⟩ := metaFlipReachable_inc_n E d
    exact ⟨E'.extendN, h.trans (MetaFlipReachable.single (MetaFlipEdge.extendN E'))⟩

private lemma metaFlipReachable_dec_n {R : Type*} [CommRing R] {m p : ℕ} :
    ∀ (d n' : ℕ) (E : ExactScheme R (n' + d) m p),
      ∃ E' : ExactScheme R n' m p, MetaFlipReachable ⟨n' + d, m, p, E⟩ ⟨n', m, p, E'⟩
  | 0, _, E => ⟨E, MetaFlipReachable.refl _⟩
  | d + 1, n', E => by
    have hstep : MetaFlipEdge ⟨n' + d + 1, m, p, E⟩
        ⟨n' + d, m, p, E.projectN (Fin.last (n' + d))⟩ :=
      MetaFlipEdge.projectN E (Fin.last (n' + d))
    obtain ⟨E', h⟩ := metaFlipReachable_dec_n d n' (E.projectN (Fin.last (n' + d)))
    exact ⟨E', MetaFlipReachable.head hstep h⟩

private lemma metaFlipReachable_change_n {R : Type*} [CommRing R] {n m p : ℕ}
    (E : ExactScheme R n m p) (n' : ℕ) :
    ∃ E' : ExactScheme R n' m p, MetaFlipReachable ⟨n, m, p, E⟩ ⟨n', m, p, E'⟩ := by
  by_cases h : n ≤ n'
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    exact metaFlipReachable_inc_n E d
  · have h' : n' ≤ n := by omega
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h'
    exact metaFlipReachable_dec_n d n' E

/-- **Global Connectivity of the Meta Flip Graph**: over any commutative ring `R`, any exact
multiplication scheme of any format `(n₁, m₁, p₁)` can reach any exact multiplication scheme of
any format `(n₂, m₂, p₂)` via extensions, projections, and fixed-format flip/reduction/plus
edges (`main.tex:138-169`). -/
theorem metaFlipGraph_connected {R : Type*} [CommRing R] (v₁ v₂ : MetaVertex R) :
    MetaFlipReachable v₁ v₂ := by
  rcases v₁ with ⟨n₁, m₁, p₁, E₁⟩
  rcases v₂ with ⟨n₂, m₂, p₂, E₂⟩
  obtain ⟨Ep, hp⟩ := metaFlipReachable_change_p E₁ p₂
  obtain ⟨Em, hm⟩ := metaFlipReachable_change_m Ep m₂
  obtain ⟨En, hn⟩ := metaFlipReachable_change_n Em n₂
  have hf := MetaFlipReachable.of_flipReachable (flipGraph_connected En E₂)
  exact hp.trans (hm.trans (hn.trans hf))

/-- Starting from the standard schoolbook algorithm for `(2, 2, 2)`, an optimal-rank scheme for
every format `(n, m, p)` is reachable in the meta flip graph (`main.tex:193-212`). -/
theorem metaFlipGraph_reaches_optimal_from_standard_222 (R : Type*) [CommRing R] (n m p : ℕ) :
    ∃ E : ExactScheme R n m p,
      E.rank = tensorRank R n m p ∧
      MetaFlipReachable ⟨2, 2, 2, ExactScheme.standard R 2 2 2⟩ ⟨n, m, p, E⟩ := by
  obtain ⟨E, hE⟩ := exists_exactScheme_tensorRank R n m p
  exact ⟨E, hE, metaFlipGraph_connected _ ⟨n, m, p, E⟩⟩

end MetaFlipGraph

section RefinedMetaFlipGraph

/-- Vertices of the refined meta flip graph (`main.tex:491-500`): ordinary scheme vertices
together with combination dummy vertices representing the patching of two schemes along any of
the three dimensions. -/
inductive RefinedNode (R : Type*) [CommSemiring R] where
  | scheme (v : MetaVertex R)
  | combineDummyP {n m p₁ p₂ : ℕ} (E₁ : ExactScheme R n m p₁) (E₂ : ExactScheme R n m p₂)
  | combineDummyM {n m₁ m₂ p : ℕ} (E₁ : ExactScheme R n m₁ p) (E₂ : ExactScheme R n m₂ p)
  | combineDummyN {n₁ n₂ m p : ℕ} (E₁ : ExactScheme R n₁ m p) (E₂ : ExactScheme R n₂ m p)

/-- Directed edges of the refined meta flip graph (`main.tex:491-500`): meta flip edges,
`S₃` symmetry edges, and the three-edge hyperedge gadgets `S₁ → dummy`, `S₂ → dummy`,
`dummy → combine(S₁, S₂)` for each combination axis. -/
inductive RefinedEdge {R : Type*} [CommRing R] : RefinedNode R → RefinedNode R → Prop where
  | metaStep {v₁ v₂ : MetaVertex R} (h : MetaFlipEdge v₁ v₂) :
      RefinedEdge (.scheme v₁) (.scheme v₂)
  | transpose {n m p : ℕ} (E : ExactScheme R n m p) :
      RefinedEdge (.scheme ⟨n, m, p, E⟩) (.scheme ⟨p, m, n, E.transpose⟩)
  | cyclicShift {n m p : ℕ} (E : ExactScheme R n m p) :
      RefinedEdge (.scheme ⟨n, m, p, E⟩) (.scheme ⟨m, p, n, E.cyclicShift⟩)
  | inLeftP {n m p₁ p₂ : ℕ} (E₁ : ExactScheme R n m p₁) (E₂ : ExactScheme R n m p₂) :
      RefinedEdge (.scheme ⟨n, m, p₁, E₁⟩) (.combineDummyP E₁ E₂)
  | inRightP {n m p₁ p₂ : ℕ} (E₁ : ExactScheme R n m p₁) (E₂ : ExactScheme R n m p₂) :
      RefinedEdge (.scheme ⟨n, m, p₂, E₂⟩) (.combineDummyP E₁ E₂)
  | outP {n m p₁ p₂ : ℕ} (E₁ : ExactScheme R n m p₁) (E₂ : ExactScheme R n m p₂) :
      RefinedEdge (.combineDummyP E₁ E₂) (.scheme ⟨n, m, p₁ + p₂, E₁.combineP E₂⟩)
  | inLeftM {n m₁ m₂ p : ℕ} (E₁ : ExactScheme R n m₁ p) (E₂ : ExactScheme R n m₂ p) :
      RefinedEdge (.scheme ⟨n, m₁, p, E₁⟩) (.combineDummyM E₁ E₂)
  | inRightM {n m₁ m₂ p : ℕ} (E₁ : ExactScheme R n m₁ p) (E₂ : ExactScheme R n m₂ p) :
      RefinedEdge (.scheme ⟨n, m₂, p, E₂⟩) (.combineDummyM E₁ E₂)
  | outM {n m₁ m₂ p : ℕ} (E₁ : ExactScheme R n m₁ p) (E₂ : ExactScheme R n m₂ p) :
      RefinedEdge (.combineDummyM E₁ E₂) (.scheme ⟨n, m₁ + m₂, p, E₁.combineM E₂⟩)
  | inLeftN {n₁ n₂ m p : ℕ} (E₁ : ExactScheme R n₁ m p) (E₂ : ExactScheme R n₂ m p) :
      RefinedEdge (.scheme ⟨n₁, m, p, E₁⟩) (.combineDummyN E₁ E₂)
  | inRightN {n₁ n₂ m p : ℕ} (E₁ : ExactScheme R n₁ m p) (E₂ : ExactScheme R n₂ m p) :
      RefinedEdge (.scheme ⟨n₂, m, p, E₂⟩) (.combineDummyN E₁ E₂)
  | outN {n₁ n₂ m p : ℕ} (E₁ : ExactScheme R n₁ m p) (E₂ : ExactScheme R n₂ m p) :
      RefinedEdge (.combineDummyN E₁ E₂) (.scheme ⟨n₁ + n₂, m, p, E₁.combineN E₂⟩)

/-- Genealogy derivability in the refined meta flip graph (`main.tex:481-512`): a scheme is
derivable from a starting `pool` if it lies in `pool` or is obtained by meta flip edges,
`S₃` symmetries, or combining two already-derivable schemes via a dummy vertex. -/
inductive RefinedDerivable {R : Type*} [CommRing R] (pool : Set (MetaVertex R)) :
    MetaVertex R → Prop where
  | base {v : MetaVertex R} (hv : v ∈ pool) : RefinedDerivable pool v
  | metaStep {v₁ v₂ : MetaVertex R} (h₁ : RefinedDerivable pool v₁) (he : MetaFlipEdge v₁ v₂) :
      RefinedDerivable pool v₂
  | transpose {n m p : ℕ} {E : ExactScheme R n m p}
      (h : RefinedDerivable pool ⟨n, m, p, E⟩) :
      RefinedDerivable pool ⟨p, m, n, E.transpose⟩
  | cyclicShift {n m p : ℕ} {E : ExactScheme R n m p}
      (h : RefinedDerivable pool ⟨n, m, p, E⟩) :
      RefinedDerivable pool ⟨m, p, n, E.cyclicShift⟩
  | combineP {n m p₁ p₂ : ℕ} {E₁ : ExactScheme R n m p₁} {E₂ : ExactScheme R n m p₂}
      (h₁ : RefinedDerivable pool ⟨n, m, p₁, E₁⟩)
      (h₂ : RefinedDerivable pool ⟨n, m, p₂, E₂⟩) :
      RefinedDerivable pool ⟨n, m, p₁ + p₂, E₁.combineP E₂⟩
  | combineM {n m₁ m₂ p : ℕ} {E₁ : ExactScheme R n m₁ p} {E₂ : ExactScheme R n m₂ p}
      (h₁ : RefinedDerivable pool ⟨n, m₁, p, E₁⟩)
      (h₂ : RefinedDerivable pool ⟨n, m₂, p, E₂⟩) :
      RefinedDerivable pool ⟨n, m₁ + m₂, p, E₁.combineM E₂⟩
  | combineN {n₁ n₂ m p : ℕ} {E₁ : ExactScheme R n₁ m p} {E₂ : ExactScheme R n₂ m p}
      (h₁ : RefinedDerivable pool ⟨n₁, m, p, E₁⟩)
      (h₂ : RefinedDerivable pool ⟨n₂, m, p, E₂⟩) :
      RefinedDerivable pool ⟨n₁ + n₂, m, p, E₁.combineN E₂⟩

/-- Every meta-flip-reachable vertex from a derivable vertex is itself derivable. -/
theorem RefinedDerivable.of_metaFlipReachable {R : Type*} [CommRing R]
    {pool : Set (MetaVertex R)} {v₁ v₂ : MetaVertex R}
    (h₁ : RefinedDerivable pool v₁) (hreach : MetaFlipReachable v₁ v₂) :
    RefinedDerivable pool v₂ := by
  induction hreach with
  | refl => exact h₁
  | head he _ ih => exact ih (RefinedDerivable.metaStep h₁ he)

/-- Monotonicity of genealogy derivability with respect to enlarging the starting pool. -/
theorem RefinedDerivable.mono {R : Type*} [CommRing R] {pool₁ pool₂ : Set (MetaVertex R)}
    (hsub : pool₁ ⊆ pool₂) {v : MetaVertex R} (h : RefinedDerivable pool₁ v) :
    RefinedDerivable pool₂ v := by
  induction h with
  | base hv => exact RefinedDerivable.base (hsub hv)
  | metaStep _ he ih => exact RefinedDerivable.metaStep ih he
  | transpose _ ih => exact RefinedDerivable.transpose ih
  | cyclicShift _ ih => exact RefinedDerivable.cyclicShift ih
  | combineP _ _ ih₁ ih₂ => exact RefinedDerivable.combineP ih₁ ih₂
  | combineM _ _ ih₁ ih₂ => exact RefinedDerivable.combineM ih₁ ih₂
  | combineN _ _ ih₁ ih₂ => exact RefinedDerivable.combineN ih₁ ih₂

/-- Every combination step along the third dimension is witnessed by three edges in the refined
meta flip graph through its combination dummy vertex (`main.tex:497-500`). -/
theorem refinedEdge_combineP_gadget {R : Type*} [CommRing R] {n m p₁ p₂ : ℕ}
    (E₁ : ExactScheme R n m p₁) (E₂ : ExactScheme R n m p₂) :
    RefinedEdge (.scheme ⟨n, m, p₁, E₁⟩) (.combineDummyP E₁ E₂) ∧
    RefinedEdge (.scheme ⟨n, m, p₂, E₂⟩) (.combineDummyP E₁ E₂) ∧
    RefinedEdge (.combineDummyP E₁ E₂) (.scheme ⟨n, m, p₁ + p₂, E₁.combineP E₂⟩) :=
  ⟨RefinedEdge.inLeftP E₁ E₂, RefinedEdge.inRightP E₁ E₂, RefinedEdge.outP E₁ E₂⟩

/-- Every vertex is derivable from a starting `pool` if and only if `pool` is nonempty. -/
theorem refinedDerivable_forall_iff_nonempty {R : Type*} [CommRing R] (pool : Set (MetaVertex R)) :
    (∀ v : MetaVertex R, RefinedDerivable pool v) ↔ pool.Nonempty := by
  constructor
  · intro hall
    have h0 := hall ⟨0, 0, 0, ExactScheme.standard R 0 0 0⟩
    generalize (⟨0, 0, 0, ExactScheme.standard R 0 0 0⟩ : MetaVertex R) = v₀ at h0
    induction h0 with
    | base hv => exact ⟨_, hv⟩
    | metaStep _ _ ih => exact ih
    | transpose _ ih => exact ih
    | cyclicShift _ ih => exact ih
    | combineP _ _ ih₁ _ => exact ih₁
    | combineM _ _ ih₁ _ => exact ih₁
    | combineN _ _ ih₁ _ => exact ih₁
  · rintro ⟨v₀, hv₀⟩ v
    exact RefinedDerivable.of_metaFlipReachable (RefinedDerivable.base hv₀)
      (metaFlipGraph_connected v₀ v)

/-- Every scheme of every format is derivable in the refined meta flip graph from the singleton
starting pool `{ExactScheme.standard R 2 2 2}` (`main.tex:476-500`). -/
theorem refinedDerivable_from_standard_222 {R : Type*} [CommRing R] (v : MetaVertex R) :
    RefinedDerivable {⟨2, 2, 2, ExactScheme.standard R 2 2 2⟩} v :=
  RefinedDerivable.of_metaFlipReachable
    (RefinedDerivable.base rfl)
    (metaFlipGraph_connected ⟨2, 2, 2, ExactScheme.standard R 2 2 2⟩ v)

/-- The Figure 1 genealogy step (`main.tex:501-512`): given derivable schemes of formats
`(3, 3, 6)` and `(2, 3, 3)`, combining `(3, 3, 6)` with the transposed `(3, 3, 2)` scheme yields
a derivable `(3, 3, 8)` scheme, and combining two copies of it yields a derivable `(3, 6, 8)`
scheme. -/
theorem genealogy_368_step {R : Type*} [CommRing R] {pool : Set (MetaVertex R)}
    {E336 : ExactScheme R 3 3 6} {E233 : ExactScheme R 2 3 3}
    (h336 : RefinedDerivable pool ⟨3, 3, 6, E336⟩)
    (h233 : RefinedDerivable pool ⟨2, 3, 3, E233⟩) :
    let E338 : ExactScheme R 3 3 8 := E336.combineP E233.transpose
    RefinedDerivable pool ⟨3, 6, 8, E338.combineM E338⟩ ∧
      (E338.combineM E338).rank = 2 * (E336.rank + E233.rank) := by
  have h332 : RefinedDerivable pool ⟨3, 3, 2, E233.transpose⟩ := h233.transpose
  have h338 : RefinedDerivable pool ⟨3, 3, 8, E336.combineP E233.transpose⟩ :=
    h336.combineP h332
  exact ⟨h338.combineM h338, by simp [two_mul]⟩

end RefinedMetaFlipGraph

end Papers.arxiv_2510_19787
