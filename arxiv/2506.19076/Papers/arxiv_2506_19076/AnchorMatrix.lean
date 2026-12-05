module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Carlos M Hernandez-Suarez, "Fast and
   Accurate Reconstruction of Voronoi Generators in Large Tessellations", arXiv:2506.19076,
   https://arxiv.org/abs/2506.19076v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_19076.RidgeReflector

/-!
# Anchor-Patch Linear System Assembly and Voronoi Consistency

This module formalizes the cyclic neighbor indexing, stacked $2(k + 1)$-coordinate vector, and
$4k \times 2(k + 1)$ block linear system $\mathbf{M}\mathbf{z} = \mathbf{b}$ from Section 2.1 of
Carlos M Hernandez-Suarez, *Fast and Accurate Reconstruction of Voronoi Generators in Large
Tessellations* (`arXiv:2506.19076`, `VoronoiFast.tex`):

- **Cyclic neighbor indexing and $2(k + 1)$-vector coordinate stacking**:
  `cyclicSucc` indexes the cyclic ring of $k$ neighbors around an anchor cell, while
  `stackGenerators`, `unstackAnchor`, and `unstackNeighbors` assemble and extract the stacked
  coordinate vector
  $\mathbf{z} = [\mathbf{g}_0^\top, \mathbf{g}_1^\top, \dots, \mathbf{g}_k^\top]^\top \in
  \mathbb{R}^{2(k + 1)}$ with full round-trip and $\mathbb{R}$-linear APIs.
- **The $4k \times 2(k + 1)$ block system $\mathbf{M}\mathbf{z} = \mathbf{b}$ and consistency**:
  `anchorPatchMatrix` and `anchorPatchRhs` assemble the $k$ anchor--neighbor reflection constraints
  and $k$ cyclic neighbor--neighbor reflection constraints into a $4k \times 2(k + 1)$ real matrix
  system that is tall for $k \ge 3$ (`anchorPatch_tall_of_three_le`) and satisfied by the true
  stacked generators whenever each ridge carries two distinct perpendicular-bisector or shared
  Voronoi boundary points (`anchorPatchMatrix_mulVec_stackGenerators_of_perpBisector`,
  `anchorPatchMatrix_mulVec_stackGenerators`).

## Main declarations

- `Papers.arxiv_2506_19076.cyclicSucc`,
  `Papers.arxiv_2506_19076.stackGenerators`,
  `Papers.arxiv_2506_19076.unstackAnchor`,
  `Papers.arxiv_2506_19076.unstackNeighbors`,
  `Papers.arxiv_2506_19076.stackGenerators_injective`:
  cyclic index successor and coordinate stacking/unstacking maps between
  $\mathbb{R}^2 \times (\mathrm{Fin}\,k \to \mathbb{R}^2)$ and $\mathrm{Fin}\,(2(k + 1)) \to
  \mathbb{R}$.
- `Papers.arxiv_2506_19076.anchorPatchMatrix`,
  `Papers.arxiv_2506_19076.anchorPatchRhs`,
  `Papers.arxiv_2506_19076.anchorPatch_tall_of_three_le`,
  `Papers.arxiv_2506_19076.anchorPatchMatrix_mulVec_top`,
  `Papers.arxiv_2506_19076.anchorPatchMatrix_mulVec_bot`,
  `Papers.arxiv_2506_19076.anchorPatchMatrix_mulVec_eq_rhs_iff`,
  `Papers.arxiv_2506_19076.anchorPatchMatrix_mulVec_eq_zero_iff`,
  `Papers.arxiv_2506_19076.anchorPatchMatrix_mulVec_stackGenerators_of_perpBisector`,
  `Papers.arxiv_2506_19076.anchorPatchMatrix_mulVec_stackGenerators`:
  assembly, block characterization, overdetermined row count, and Voronoi ridge consistency of
  $\mathbf{M}\mathbf{z} = \mathbf{b}$.

## Source correspondence

Corresponds to `VoronoiFast.tex` (`arXiv:2506.19076`):
- Section 2.1 (line 281, stacked coordinate vector
  $\mathbf{z} = [\mathbf{g}_0^\top, \mathbf{g}_1^\top, \dots, \mathbf{g}_k^\top]^\top \in
  \mathbb{R}^{2(k + 1)}$ and cyclic ring $B_1, \dots, B_k$):
  `Papers.arxiv_2506_19076.cyclicSucc`,
  `Papers.arxiv_2506_19076.cyclicSucc_def`,
  `Papers.arxiv_2506_19076.val_cyclicSucc`,
  `Papers.arxiv_2506_19076.stackGenerators`,
  `Papers.arxiv_2506_19076.stackGenerators_def`,
  `Papers.arxiv_2506_19076.unstackAnchor`,
  `Papers.arxiv_2506_19076.unstackAnchor_def`,
  `Papers.arxiv_2506_19076.unstackNeighbors`,
  `Papers.arxiv_2506_19076.unstackNeighbors_def`,
  `Papers.arxiv_2506_19076.unstackAnchor_stackGenerators`,
  `Papers.arxiv_2506_19076.unstackNeighbors_stackGenerators`,
  `Papers.arxiv_2506_19076.stackGenerators_unstack`,
  `Papers.arxiv_2506_19076.stackGenerators_injective`,
  `Papers.arxiv_2506_19076.stackGenerators_zero`,
  `Papers.arxiv_2506_19076.stackGenerators_add`,
  `Papers.arxiv_2506_19076.stackGenerators_sub`,
  `Papers.arxiv_2506_19076.stackGenerators_smul`,
  `Papers.arxiv_2506_19076.unstackAnchor_sub`,
  `Papers.arxiv_2506_19076.unstackNeighbors_sub`,
  `Papers.arxiv_2506_19076.unstackAnchor_zero`,
  `Papers.arxiv_2506_19076.unstackNeighbors_zero`.
- Section 2.1.3, Eq. `\label{eq:eq1}` (lines 287–294, $4k \times 2(k + 1)$ block linear system
  $\mathbf{M}\mathbf{z} = \mathbf{b}$, tallness for $k \ge 3$, and consistency):
  `Papers.arxiv_2506_19076.anchorPatchMatrix`,
  `Papers.arxiv_2506_19076.anchorPatchMatrix_def`,
  `Papers.arxiv_2506_19076.anchorPatchMatrix_mulVec_top`,
  `Papers.arxiv_2506_19076.anchorPatchMatrix_mulVec_bot`,
  `Papers.arxiv_2506_19076.anchorPatchRhs`,
  `Papers.arxiv_2506_19076.anchorPatchRhs_def`,
  `Papers.arxiv_2506_19076.anchorPatch_tall_of_three_le`,
  `Papers.arxiv_2506_19076.anchorPatchMatrix_mulVec_eq_rhs_iff`,
  `Papers.arxiv_2506_19076.anchorPatchMatrix_mulVec_eq_zero_iff`,
  `Papers.arxiv_2506_19076.anchorPatchMatrix_mulVec_stackGenerators_of_perpBisector`,
  `Papers.arxiv_2506_19076.anchorPatchMatrix_mulVec_stackGenerators`.

## Formalization Notes

None.
-/

public section

open EuclideanGeometry
open scoped RealInnerProductSpace Matrix

namespace Papers.arxiv_2506_19076

/-! ### Cyclic Index Successor and $2(k + 1)$-Vector Coordinate Stacking -/

/-- Cyclic successor $j \mapsto (j + 1) \bmod k$ on `Fin k` for $k \ge 1$, indexing consecutive
neighbors around the boundary cycle of an anchor cell. -/
def cyclicSucc {k : ℕ} [NeZero k] (j : Fin k) : Fin k :=
  ⟨(j.val + 1) % k, Nat.mod_lt _ (NeZero.pos k)⟩

/-- Definitional equality for `cyclicSucc`. -/
lemma cyclicSucc_def {k : ℕ} [NeZero k] (j : Fin k) :
    cyclicSucc j = ⟨(j.val + 1) % k, Nat.mod_lt _ (NeZero.pos k)⟩ := by
  rfl

@[simp, grind =]
lemma val_cyclicSucc {k : ℕ} [NeZero k] (j : Fin k) :
    (cyclicSucc j).val = (j.val + 1) % k := by
  rfl

/-- Stacks an anchor generator $g_0 \in \mathbb{R}^2$ and $k$ neighbor generators
$g : \mathrm{Fin}\,k \to \mathbb{R}^2$ into a single vector in $\mathrm{Fin}\,(2(k + 1)) \to
\mathbb{R}$. -/
def stackGenerators {k : ℕ} (g₀ : EuclideanSpace ℝ (Fin 2))
    (g : Fin k → EuclideanSpace ℝ (Fin 2)) : Fin (2 * (k + 1)) → ℝ :=
  fun m ↦
    (@Fin.cases k (fun _ ↦ EuclideanSpace ℝ (Fin 2)) g₀ g ⟨m.val / 2, by omega⟩).ofLp
      ⟨m.val % 2, by omega⟩

/-- Definitional equality for `stackGenerators`. -/
lemma stackGenerators_def {k : ℕ} (g₀ : EuclideanSpace ℝ (Fin 2))
    (g : Fin k → EuclideanSpace ℝ (Fin 2)) :
    stackGenerators g₀ g =
      fun m ↦
        (@Fin.cases k (fun _ ↦ EuclideanSpace ℝ (Fin 2)) g₀ g ⟨m.val / 2, by omega⟩).ofLp
          ⟨m.val % 2, by omega⟩ := by
  rfl

/-- Extracts the anchor generator $g_0 \in \mathbb{R}^2$ from the first two coordinates of a
stacked vector $z : \mathrm{Fin}\,(2(k + 1)) \to \mathbb{R}$. -/
noncomputable def unstackAnchor {k : ℕ} (z : Fin (2 * (k + 1)) → ℝ) :
    EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 (fun c : Fin 2 ↦ z ⟨c.val, by omega⟩)

/-- Definitional equality for `unstackAnchor`. -/
lemma unstackAnchor_def {k : ℕ} (z : Fin (2 * (k + 1)) → ℝ) :
    unstackAnchor z = WithLp.toLp 2 (fun c : Fin 2 ↦ z ⟨c.val, by omega⟩) := by
  rfl

/-- Extracts the $j$-th neighbor generator $g_j \in \mathbb{R}^2$ from coordinates
$2(j + 1)$ and $2(j + 1) + 1$ of a stacked vector $z : \mathrm{Fin}\,(2(k + 1)) \to \mathbb{R}$. -/
noncomputable def unstackNeighbors {k : ℕ} (z : Fin (2 * (k + 1)) → ℝ) (j : Fin k) :
    EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 (fun c : Fin 2 ↦ z ⟨2 * (j.val + 1) + c.val, by omega⟩)

/-- Definitional equality for `unstackNeighbors`. -/
lemma unstackNeighbors_def {k : ℕ} (z : Fin (2 * (k + 1)) → ℝ) (j : Fin k) :
    unstackNeighbors z j =
      WithLp.toLp 2 (fun c : Fin 2 ↦ z ⟨2 * (j.val + 1) + c.val, by omega⟩) := by
  rfl

@[simp, grind =]
lemma unstackAnchor_stackGenerators {k : ℕ} (g₀ : EuclideanSpace ℝ (Fin 2))
    (g : Fin k → EuclideanSpace ℝ (Fin 2)) :
    unstackAnchor (stackGenerators g₀ g) = g₀ := by
  ext c
  have hsite : (⟨c.val / 2, by omega⟩ : Fin (k + 1)) = 0 := Fin.ext (by simp; omega)
  have hcoord : (⟨c.val % 2, by omega⟩ : Fin 2) = c := Fin.ext (by dsimp only; omega)
  simp only [unstackAnchor, WithLp.ofLp_toLp, stackGenerators, hsite, Fin.cases_zero, hcoord]

@[simp, grind =]
lemma unstackNeighbors_stackGenerators {k : ℕ} (g₀ : EuclideanSpace ℝ (Fin 2))
    (g : Fin k → EuclideanSpace ℝ (Fin 2)) (j : Fin k) :
    unstackNeighbors (stackGenerators g₀ g) j = g j := by
  ext c
  have hsite : (⟨(2 * (j.val + 1) + c.val) / 2, by omega⟩ : Fin (k + 1)) = j.succ :=
    Fin.ext (by simp; omega)
  have hcoord : (⟨(2 * (j.val + 1) + c.val) % 2, by omega⟩ : Fin 2) = c :=
    Fin.ext (by dsimp only; omega)
  simp only [unstackNeighbors, WithLp.ofLp_toLp, stackGenerators, hsite, Fin.cases_succ, hcoord]

@[simp, grind =]
lemma stackGenerators_unstack {k : ℕ} (z : Fin (2 * (k + 1)) → ℝ) :
    stackGenerators (unstackAnchor z) (unstackNeighbors z) = z := by
  ext m
  simp only [stackGenerators]
  have hcase : ∀ (q : Fin (k + 1)), q.val = m.val / 2 →
      (@Fin.cases k (fun _ ↦ EuclideanSpace ℝ (Fin 2)) (unstackAnchor z)
        (unstackNeighbors z) q).ofLp ⟨m.val % 2, by omega⟩ = z m := by
    intro q hq
    cases q using Fin.cases with
    | zero =>
      simp only [Fin.val_zero] at hq
      simp only [Fin.cases_zero, unstackAnchor, WithLp.ofLp_toLp]
      congr 1
      exact Fin.ext (by dsimp only; omega)
    | succ j =>
      simp only [Fin.val_succ] at hq
      simp only [Fin.cases_succ, unstackNeighbors, WithLp.ofLp_toLp]
      congr 1
      exact Fin.ext (by dsimp only; omega)
  exact hcase ⟨m.val / 2, by omega⟩ rfl

/-- `stackGenerators` is jointly injective in the anchor generator and neighbor family. -/
theorem stackGenerators_injective {k : ℕ}
    {g₀ g₀' : EuclideanSpace ℝ (Fin 2)} {g g' : Fin k → EuclideanSpace ℝ (Fin 2)}
    (h : stackGenerators g₀ g = stackGenerators g₀' g') :
    g₀ = g₀' ∧ g = g' :=
  ⟨by simpa using congrArg unstackAnchor h,
    funext fun j ↦ by simpa using congrArg (fun z ↦ unstackNeighbors z j) h⟩

@[simp]
lemma stackGenerators_zero {k : ℕ} :
    stackGenerators (0 : EuclideanSpace ℝ (Fin 2)) (0 : Fin k → EuclideanSpace ℝ (Fin 2)) = 0 := by
  ext m
  simp only [stackGenerators, Pi.zero_apply]
  cases (⟨m.val / 2, by omega⟩ : Fin (k + 1)) using Fin.cases <;> simp

lemma stackGenerators_add {k : ℕ} (g₀ h₀ : EuclideanSpace ℝ (Fin 2))
    (g h : Fin k → EuclideanSpace ℝ (Fin 2)) :
    stackGenerators (g₀ + h₀) (g + h) = stackGenerators g₀ g + stackGenerators h₀ h := by
  ext m
  simp only [stackGenerators, Pi.add_apply]
  cases (⟨m.val / 2, by omega⟩ : Fin (k + 1)) using Fin.cases <;> simp

lemma stackGenerators_sub {k : ℕ} (g₀ h₀ : EuclideanSpace ℝ (Fin 2))
    (g h : Fin k → EuclideanSpace ℝ (Fin 2)) :
    stackGenerators (g₀ - h₀) (g - h) = stackGenerators g₀ g - stackGenerators h₀ h := by
  ext m
  simp only [stackGenerators, Pi.sub_apply]
  cases (⟨m.val / 2, by omega⟩ : Fin (k + 1)) using Fin.cases <;> simp

lemma stackGenerators_smul {k : ℕ} (c : ℝ) (g₀ : EuclideanSpace ℝ (Fin 2))
    (g : Fin k → EuclideanSpace ℝ (Fin 2)) :
    stackGenerators (c • g₀) (c • g) = c • stackGenerators g₀ g := by
  ext m
  simp only [stackGenerators, Pi.smul_apply]
  cases (⟨m.val / 2, by omega⟩ : Fin (k + 1)) using Fin.cases <;> simp

lemma unstackAnchor_sub {k : ℕ} (z w : Fin (2 * (k + 1)) → ℝ) :
    unstackAnchor (z - w) = unstackAnchor z - unstackAnchor w := by
  ext c
  simp [unstackAnchor]

lemma unstackNeighbors_sub {k : ℕ} (z w : Fin (2 * (k + 1)) → ℝ) (j : Fin k) :
    unstackNeighbors (z - w) j = unstackNeighbors z j - unstackNeighbors w j := by
  ext c
  simp [unstackNeighbors]

@[simp]
lemma unstackAnchor_zero {k : ℕ} :
    unstackAnchor (0 : Fin (2 * (k + 1)) → ℝ) = 0 := by
  ext c
  simp [unstackAnchor]

@[simp]
lemma unstackNeighbors_zero {k : ℕ} (j : Fin k) :
    unstackNeighbors (0 : Fin (2 * (k + 1)) → ℝ) j = 0 := by
  ext c
  simp [unstackNeighbors]

/-! ### The $4k \times 2(k + 1)$ Anchor-Patch Block System and Voronoi Consistency -/

/-- The $4k \times 2(k + 1)$ block matrix $\mathbf{M}$ of the anchor-patch linear system: the first
$2k$ rows encode $g_j - \mathbf{R}_{0j} g_0$ across anchor--neighbor ridges $(p_0(j), q_0(j))$, and
the last $2k$ rows encode $g_j - \mathbf{R}_{j,\mathrm{succ}(j)} g_{\mathrm{succ}(j)}$ across
cyclic neighbor--neighbor ridges $(p_{\mathrm{cyc}}(j), q_{\mathrm{cyc}}(j))$. -/
noncomputable def anchorPatchMatrix {k : ℕ} [NeZero k]
    (p₀ q₀ pCyc qCyc : Fin k → EuclideanSpace ℝ (Fin 2)) :
    Matrix (Fin (4 * k)) (Fin (2 * (k + 1))) ℝ :=
  Matrix.of fun r m ↦
    let colSite : Fin (k + 1) := ⟨m.val / 2, by omega⟩
    let b : Fin 2 := ⟨m.val % 2, by omega⟩
    if hr : r.val < 2 * k then
      let j : Fin k := ⟨r.val / 2, by omega⟩
      let a : Fin 2 := ⟨r.val % 2, by omega⟩
      (if colSite = Fin.succ j then (if a = b then 1 else 0) else 0) -
        (if colSite = 0 then ridgeReflector (ridgeUnitDir (p₀ j) (q₀ j)) a b else 0)
    else
      let j : Fin k := ⟨(r.val - 2 * k) / 2, by omega⟩
      let a : Fin 2 := ⟨(r.val - 2 * k) % 2, by omega⟩
      (if colSite = Fin.succ j then (if a = b then 1 else 0) else 0) -
        (if colSite = Fin.succ (cyclicSucc j) then
          ridgeReflector (ridgeUnitDir (pCyc j) (qCyc j)) a b else 0)

/-- Definitional equality for `anchorPatchMatrix`. -/
lemma anchorPatchMatrix_def {k : ℕ} [NeZero k]
    (p₀ q₀ pCyc qCyc : Fin k → EuclideanSpace ℝ (Fin 2)) :
    anchorPatchMatrix p₀ q₀ pCyc qCyc =
      Matrix.of fun r m ↦
        let colSite : Fin (k + 1) := ⟨m.val / 2, by omega⟩
        let b : Fin 2 := ⟨m.val % 2, by omega⟩
        if hr : r.val < 2 * k then
          let j : Fin k := ⟨r.val / 2, by omega⟩
          let a : Fin 2 := ⟨r.val % 2, by omega⟩
          (if colSite = Fin.succ j then (if a = b then 1 else 0) else 0) -
            (if colSite = 0 then ridgeReflector (ridgeUnitDir (p₀ j) (q₀ j)) a b else 0)
        else
          let j : Fin k := ⟨(r.val - 2 * k) / 2, by omega⟩
          let a : Fin 2 := ⟨(r.val - 2 * k) % 2, by omega⟩
          (if colSite = Fin.succ j then (if a = b then 1 else 0) else 0) -
            (if colSite = Fin.succ (cyclicSucc j) then
              ridgeReflector (ridgeUnitDir (pCyc j) (qCyc j)) a b else 0) := by
  rfl

/-- The right-hand side vector $\mathbf{b} \in \mathbb{R}^{4k}$ of the anchor-patch linear system,
stacking $(\mathbf{I} - \mathbf{R}_{0j}) c_{0j}$ for $j \in \mathrm{Fin}\,k$ above
$(\mathbf{I} - \mathbf{R}_{j,\mathrm{succ}(j)}) c_{j,\mathrm{succ}(j)}$ for
$j \in \mathrm{Fin}\,k$. -/
noncomputable def anchorPatchRhs {k : ℕ}
    (p₀ q₀ pCyc qCyc : Fin k → EuclideanSpace ℝ (Fin 2)) : Fin (4 * k) → ℝ :=
  fun r ↦
    if hr : r.val < 2 * k then
      let j : Fin k := ⟨r.val / 2, by omega⟩
      let a : Fin 2 := ⟨r.val % 2, by omega⟩
      ((1 - ridgeReflector (ridgeUnitDir (p₀ j) (q₀ j))) *ᵥ
        (ridgeMidpoint (p₀ j) (q₀ j)).ofLp) a
    else
      let j : Fin k := ⟨(r.val - 2 * k) / 2, by omega⟩
      let a : Fin 2 := ⟨(r.val - 2 * k) % 2, by omega⟩
      ((1 - ridgeReflector (ridgeUnitDir (pCyc j) (qCyc j))) *ᵥ
        (ridgeMidpoint (pCyc j) (qCyc j)).ofLp) a

/-- Definitional equality for `anchorPatchRhs`. -/
lemma anchorPatchRhs_def {k : ℕ}
    (p₀ q₀ pCyc qCyc : Fin k → EuclideanSpace ℝ (Fin 2)) :
    anchorPatchRhs p₀ q₀ pCyc qCyc =
      fun r ↦
        if hr : r.val < 2 * k then
          let j : Fin k := ⟨r.val / 2, by omega⟩
          let a : Fin 2 := ⟨r.val % 2, by omega⟩
          ((1 - ridgeReflector (ridgeUnitDir (p₀ j) (q₀ j))) *ᵥ
            (ridgeMidpoint (p₀ j) (q₀ j)).ofLp) a
        else
          let j : Fin k := ⟨(r.val - 2 * k) / 2, by omega⟩
          let a : Fin 2 := ⟨(r.val - 2 * k) % 2, by omega⟩
          ((1 - ridgeReflector (ridgeUnitDir (pCyc j) (qCyc j))) *ᵥ
            (ridgeMidpoint (pCyc j) (qCyc j)).ofLp) a := by
  rfl

/-- For an anchor cell with $k \ge 3$ neighbors, the $4k \times 2(k + 1)$ system has strictly more
scalar equations than scalar unknowns ($2(k + 1) < 4k$). -/
theorem anchorPatch_tall_of_three_le {k : ℕ} (hk : 3 ≤ k) : 2 * (k + 1) < 4 * k := by
  omega

private def colIndexEquiv (k : ℕ) : Fin (k + 1) × Fin 2 ≃ Fin (2 * (k + 1)) where
  toFun sb := ⟨2 * sb.1.val + sb.2.val, by omega⟩
  invFun m := (⟨m.val / 2, by omega⟩, ⟨m.val % 2, by omega⟩)
  left_inv sb := by
    ext
    · dsimp only
      omega
    · dsimp only
      omega
  right_inv m := Fin.ext (by dsimp only; omega)

private lemma sum_colIndex_block {k : ℕ} (z : Fin (2 * (k + 1)) → ℝ)
    (s₁ s₂ : Fin (k + 1)) (R : Matrix (Fin 2) (Fin 2) ℝ) (a : Fin 2) :
    (∑ m : Fin (2 * (k + 1)),
      ((if (⟨m.val / 2, by omega⟩ : Fin (k + 1)) = s₁ then
          (if a = (⟨m.val % 2, by omega⟩ : Fin 2) then (1 : ℝ) else 0) else 0) -
        (if (⟨m.val / 2, by omega⟩ : Fin (k + 1)) = s₂ then
          R a ⟨m.val % 2, by omega⟩ else 0)) * z m) =
      z ⟨2 * s₁.val + a.val, by omega⟩ -
        ∑ b : Fin 2, R a b * z ⟨2 * s₂.val + b.val, by omega⟩ := by
  rw [← Equiv.sum_comp (colIndexEquiv k)]
  have hsite : ∀ sb : Fin (k + 1) × Fin 2,
      (⟨(colIndexEquiv k sb).val / 2, by omega⟩ : Fin (k + 1)) = sb.1 :=
    fun sb ↦ Fin.ext (by dsimp [colIndexEquiv]; omega)
  have hcoord : ∀ sb : Fin (k + 1) × Fin 2,
      (⟨(colIndexEquiv k sb).val % 2, by omega⟩ : Fin 2) = sb.2 :=
    fun sb ↦ Fin.ext (by dsimp [colIndexEquiv]; omega)
  simp only [hsite, hcoord, Fintype.sum_prod_type, sub_mul, Finset.sum_sub_distrib]
  congr 1
  · simp only [ite_mul, one_mul, zero_mul]
    rw [Finset.sum_eq_single s₁]
    · simp [colIndexEquiv]
    · intro s _ hs
      simp [hs]
    · intro h
      exact absurd (Finset.mem_univ s₁) h
  · simp only [ite_mul, zero_mul]
    rw [Finset.sum_eq_single s₂]
    · simp [colIndexEquiv]
    · intro s _ hs
      simp [hs]
    · intro h
      exact absurd (Finset.mem_univ s₂) h

/-- Evaluation of `anchorPatchMatrix p₀ q₀ pCyc qCyc *ᵥ z` on any top-block row $r < 2k$. -/
theorem anchorPatchMatrix_mulVec_top {k : ℕ} [NeZero k]
    (p₀ q₀ pCyc qCyc : Fin k → EuclideanSpace ℝ (Fin 2))
    (z : Fin (2 * (k + 1)) → ℝ) (r : Fin (4 * k)) (hr : r.val < 2 * k) :
    (anchorPatchMatrix p₀ q₀ pCyc qCyc *ᵥ z) r =
      ((unstackNeighbors z ⟨r.val / 2, by omega⟩).ofLp -
        ridgeReflector (ridgeUnitDir (p₀ ⟨r.val / 2, by omega⟩) (q₀ ⟨r.val / 2, by omega⟩)) *ᵥ
          (unstackAnchor z).ofLp) ⟨r.val % 2, by omega⟩ := by
  rw [Matrix.mulVec, dotProduct]
  simp only [anchorPatchMatrix, Matrix.of_apply, hr, ↓reduceDIte]
  rw [sum_colIndex_block]
  simp [unstackNeighbors, unstackAnchor, Matrix.mulVec, dotProduct]

/-- Evaluation of `anchorPatchMatrix p₀ q₀ pCyc qCyc *ᵥ z` on any bottom-block row $r \ge 2k$. -/
theorem anchorPatchMatrix_mulVec_bot {k : ℕ} [NeZero k]
    (p₀ q₀ pCyc qCyc : Fin k → EuclideanSpace ℝ (Fin 2))
    (z : Fin (2 * (k + 1)) → ℝ) (r : Fin (4 * k)) (hr : 2 * k ≤ r.val) :
    (anchorPatchMatrix p₀ q₀ pCyc qCyc *ᵥ z) r =
      ((unstackNeighbors z ⟨(r.val - 2 * k) / 2, by omega⟩).ofLp -
        ridgeReflector
          (ridgeUnitDir (pCyc ⟨(r.val - 2 * k) / 2, by omega⟩)
            (qCyc ⟨(r.val - 2 * k) / 2, by omega⟩)) *ᵥ
          (unstackNeighbors z (cyclicSucc ⟨(r.val - 2 * k) / 2, by omega⟩)).ofLp)
        ⟨(r.val - 2 * k) % 2, by omega⟩ := by
  have hnot : ¬ r.val < 2 * k := not_lt.mpr hr
  rw [Matrix.mulVec, dotProduct]
  simp only [anchorPatchMatrix, Matrix.of_apply, hnot, ↓reduceDIte]
  rw [sum_colIndex_block]
  simp [unstackNeighbors, Matrix.mulVec, dotProduct]

private lemma anchorPatchMatrix_mulVec_eq_vecPair_iff {k : ℕ} [NeZero k]
    {p₀ q₀ pCyc qCyc : Fin k → EuclideanSpace ℝ (Fin 2)}
    {z : Fin (2 * (k + 1)) → ℝ}
    {rhs₀ rhsCyc : Fin k → Fin 2 → ℝ} :
    (anchorPatchMatrix p₀ q₀ pCyc qCyc *ᵥ z =
      fun r : Fin (4 * k) ↦
        if hr : r.val < 2 * k then
          rhs₀ ⟨r.val / 2, by omega⟩ ⟨r.val % 2, by omega⟩
        else
          rhsCyc ⟨(r.val - 2 * k) / 2, by omega⟩ ⟨(r.val - 2 * k) % 2, by omega⟩) ↔
      (∀ j : Fin k,
        (unstackNeighbors z j).ofLp -
            ridgeReflector (ridgeUnitDir (p₀ j) (q₀ j)) *ᵥ (unstackAnchor z).ofLp =
          rhs₀ j) ∧
      (∀ j : Fin k,
        (unstackNeighbors z j).ofLp -
            ridgeReflector (ridgeUnitDir (pCyc j) (qCyc j)) *ᵥ
              (unstackNeighbors z (cyclicSucc j)).ofLp =
          rhsCyc j) := by
  constructor
  · intro h
    refine ⟨fun j ↦ funext fun a ↦ ?_, fun j ↦ funext fun a ↦ ?_⟩
    · let r : Fin (4 * k) := ⟨2 * j.val + a.val, by omega⟩
      have hr : r.val < 2 * k := by dsimp [r]; omega
      have hj : (⟨r.val / 2, by omega⟩ : Fin k) = j := Fin.ext (by dsimp [r]; omega)
      have ha : (⟨r.val % 2, by omega⟩ : Fin 2) = a := Fin.ext (by dsimp [r]; omega)
      have hrow := congr_fun h r
      rw [anchorPatchMatrix_mulVec_top p₀ q₀ pCyc qCyc z r hr] at hrow
      simpa only [hr, ↓reduceDIte, hj, ha] using hrow
    · let r : Fin (4 * k) := ⟨2 * k + 2 * j.val + a.val, by omega⟩
      have hr : 2 * k ≤ r.val := by dsimp [r]; omega
      have hnot : ¬ r.val < 2 * k := not_lt.mpr hr
      have hj : (⟨(r.val - 2 * k) / 2, by omega⟩ : Fin k) = j := Fin.ext (by dsimp [r]; omega)
      have ha : (⟨(r.val - 2 * k) % 2, by omega⟩ : Fin 2) = a := Fin.ext (by dsimp [r]; omega)
      have hrow := congr_fun h r
      rw [anchorPatchMatrix_mulVec_bot p₀ q₀ pCyc qCyc z r hr] at hrow
      simpa only [hnot, ↓reduceDIte, hj, ha] using hrow
  · rintro ⟨h₀, hCyc⟩
    ext r
    by_cases hr : r.val < 2 * k
    · rw [anchorPatchMatrix_mulVec_top p₀ q₀ pCyc qCyc z r hr]
      simp only [hr, ↓reduceDIte]
      exact congr_fun (h₀ ⟨r.val / 2, by omega⟩) ⟨r.val % 2, by omega⟩
    · rw [anchorPatchMatrix_mulVec_bot p₀ q₀ pCyc qCyc z r (not_lt.mp hr)]
      simp only [hr, ↓reduceDIte]
      exact congr_fun (hCyc ⟨(r.val - 2 * k) / 2, by omega⟩) ⟨(r.val - 2 * k) % 2, by omega⟩

/-- Equivalence between the $4k \times 2(k + 1)$ scalar linear system
`anchorPatchMatrix p₀ q₀ pCyc qCyc *ᵥ z = anchorPatchRhs p₀ q₀ pCyc qCyc` and the $k$
anchor--neighbor plus $k$ cyclic neighbor--neighbor $2$-vector mirror equations. -/
theorem anchorPatchMatrix_mulVec_eq_rhs_iff {k : ℕ} [NeZero k]
    {p₀ q₀ pCyc qCyc : Fin k → EuclideanSpace ℝ (Fin 2)}
    {z : Fin (2 * (k + 1)) → ℝ} :
    anchorPatchMatrix p₀ q₀ pCyc qCyc *ᵥ z = anchorPatchRhs p₀ q₀ pCyc qCyc ↔
      (∀ j : Fin k,
        (unstackNeighbors z j).ofLp -
            ridgeReflector (ridgeUnitDir (p₀ j) (q₀ j)) *ᵥ (unstackAnchor z).ofLp =
          (1 - ridgeReflector (ridgeUnitDir (p₀ j) (q₀ j))) *ᵥ
            (ridgeMidpoint (p₀ j) (q₀ j)).ofLp) ∧
      (∀ j : Fin k,
        (unstackNeighbors z j).ofLp -
            ridgeReflector (ridgeUnitDir (pCyc j) (qCyc j)) *ᵥ
              (unstackNeighbors z (cyclicSucc j)).ofLp =
          (1 - ridgeReflector (ridgeUnitDir (pCyc j) (qCyc j))) *ᵥ
            (ridgeMidpoint (pCyc j) (qCyc j)).ofLp) := by
  rw [anchorPatchRhs_def]
  exact anchorPatchMatrix_mulVec_eq_vecPair_iff (k := k)
    (rhs₀ := fun j ↦
      (1 - ridgeReflector (ridgeUnitDir (p₀ j) (q₀ j))) *ᵥ (ridgeMidpoint (p₀ j) (q₀ j)).ofLp)
    (rhsCyc := fun j ↦
      (1 - ridgeReflector (ridgeUnitDir (pCyc j) (qCyc j))) *ᵥ
        (ridgeMidpoint (pCyc j) (qCyc j)).ofLp)

/-- Equivalence between `anchorPatchMatrix p₀ q₀ pCyc qCyc *ᵥ Δz = 0` and the homogeneous
anchor--neighbor and cyclic neighbor--neighbor reflection equations. -/
theorem anchorPatchMatrix_mulVec_eq_zero_iff {k : ℕ} [NeZero k]
    {p₀ q₀ pCyc qCyc : Fin k → EuclideanSpace ℝ (Fin 2)}
    {Δz : Fin (2 * (k + 1)) → ℝ} :
    anchorPatchMatrix p₀ q₀ pCyc qCyc *ᵥ Δz = 0 ↔
      (∀ j : Fin k,
        (unstackNeighbors Δz j).ofLp -
          ridgeReflector (ridgeUnitDir (p₀ j) (q₀ j)) *ᵥ (unstackAnchor Δz).ofLp = 0) ∧
      (∀ j : Fin k,
        (unstackNeighbors Δz j).ofLp -
          ridgeReflector (ridgeUnitDir (pCyc j) (qCyc j)) *ᵥ
            (unstackNeighbors Δz (cyclicSucc j)).ofLp = 0) := by
  have hzero :
      (0 : Fin (4 * k) → ℝ) =
        fun r : Fin (4 * k) ↦
          if hr : r.val < 2 * k then
            (0 : Fin k → Fin 2 → ℝ) ⟨r.val / 2, by omega⟩ ⟨r.val % 2, by omega⟩
          else
            (0 : Fin k → Fin 2 → ℝ)
              ⟨(r.val - 2 * k) / 2, by omega⟩ ⟨(r.val - 2 * k) % 2, by omega⟩ := by
    ext r
    split_ifs <;> rfl
  rw [hzero]
  exact anchorPatchMatrix_mulVec_eq_vecPair_iff (k := k)

private lemma mem_perpBisector_symm {x y z : EuclideanSpace ℝ (Fin 2)}
    (h : x ∈ AffineSubspace.perpBisector y z) :
    x ∈ AffineSubspace.perpBisector z y :=
  AffineSubspace.mem_perpBisector_iff_dist_eq.mpr
    (AffineSubspace.mem_perpBisector_iff_dist_eq.mp h).symm

/-- Consistency of the $4k \times 2(k + 1)$ anchor-patch system under perpendicular-bisector ridge
hypotheses: if $(p_0(j), q_0(j))$ are distinct points on `AffineSubspace.perpBisector g₀ (g j)` and
$(p_{\mathrm{cyc}}(j), q_{\mathrm{cyc}}(j))$ are distinct points on
`AffineSubspace.perpBisector (g j) (g (cyclicSucc j))`, then `stackGenerators g₀ g` satisfies
$\mathbf{M}\mathbf{z} = \mathbf{b}$. -/
theorem anchorPatchMatrix_mulVec_stackGenerators_of_perpBisector {k : ℕ} [NeZero k]
    {g₀ : EuclideanSpace ℝ (Fin 2)} {g p₀ q₀ pCyc qCyc : Fin k → EuclideanSpace ℝ (Fin 2)}
    (hne₀ : ∀ j, g₀ ≠ g j) (hneCyc : ∀ j, g (cyclicSucc j) ≠ g j)
    (hp₀ : ∀ j, p₀ j ≠ q₀ j) (hpCyc : ∀ j, pCyc j ≠ qCyc j)
    (hmem₀ : ∀ j, p₀ j ∈ AffineSubspace.perpBisector g₀ (g j) ∧
      q₀ j ∈ AffineSubspace.perpBisector g₀ (g j))
    (hmemCyc : ∀ j, pCyc j ∈ AffineSubspace.perpBisector (g j) (g (cyclicSucc j)) ∧
      qCyc j ∈ AffineSubspace.perpBisector (g j) (g (cyclicSucc j))) :
    anchorPatchMatrix p₀ q₀ pCyc qCyc *ᵥ stackGenerators g₀ g =
      anchorPatchRhs p₀ q₀ pCyc qCyc := by
  rw [anchorPatchMatrix_mulVec_eq_rhs_iff]
  refine ⟨fun j ↦ ?_, fun j ↦ ?_⟩
  · simp only [unstackNeighbors_stackGenerators, unstackAnchor_stackGenerators]
    exact mirror_eq_of_mem_perpBisector (hne₀ j) (hp₀ j) (hmem₀ j).1 (hmem₀ j).2
  · simp only [unstackNeighbors_stackGenerators]
    exact mirror_eq_of_mem_perpBisector (hneCyc j) (hpCyc j)
      (mem_perpBisector_symm (hmemCyc j).1) (mem_perpBisector_symm (hmemCyc j).2)

/-- Consistency of the $4k \times 2(k + 1)$ anchor-patch linear system on Voronoi ridges: when
$g_0, g_j \in S$ share distinct Voronoi boundary points $p_0(j) \ne q_0(j)$ and cyclic neighbors
$g_j, g_{\mathrm{succ}(j)} \in S$ share distinct Voronoi boundary points
$p_{\mathrm{cyc}}(j) \ne q_{\mathrm{cyc}}(j)$, the stacked generator vector `stackGenerators g₀ g`
solves $\mathbf{M}\mathbf{z} = \mathbf{b}$. -/
theorem anchorPatchMatrix_mulVec_stackGenerators {k : ℕ} [NeZero k]
    {S : Set (EuclideanSpace ℝ (Fin 2))}
    {g₀ : EuclideanSpace ℝ (Fin 2)} {g p₀ q₀ pCyc qCyc : Fin k → EuclideanSpace ℝ (Fin 2)}
    (hg₀ : g₀ ∈ S) (hg : ∀ j, g j ∈ S)
    (hne₀ : ∀ j, g₀ ≠ g j) (hneCyc : ∀ j, g (cyclicSucc j) ≠ g j)
    (hp₀ : ∀ j, p₀ j ≠ q₀ j) (hpCyc : ∀ j, pCyc j ≠ qCyc j)
    (hmem₀ : ∀ j,
      p₀ j ∈ Metric.voronoiCell S g₀ ∩ Metric.voronoiCell S (g j) ∧
        q₀ j ∈ Metric.voronoiCell S g₀ ∩ Metric.voronoiCell S (g j))
    (hmemCyc : ∀ j,
      pCyc j ∈ Metric.voronoiCell S (g j) ∩ Metric.voronoiCell S (g (cyclicSucc j)) ∧
        qCyc j ∈ Metric.voronoiCell S (g j) ∩ Metric.voronoiCell S (g (cyclicSucc j))) :
    anchorPatchMatrix p₀ q₀ pCyc qCyc *ᵥ stackGenerators g₀ g =
      anchorPatchRhs p₀ q₀ pCyc qCyc :=
  anchorPatchMatrix_mulVec_stackGenerators_of_perpBisector hne₀ hneCyc hp₀ hpCyc
    (fun j ↦ ⟨voronoiCell_inter_subset_perpBisector hg₀ (hg j) (hmem₀ j).1,
      voronoiCell_inter_subset_perpBisector hg₀ (hg j) (hmem₀ j).2⟩)
    (fun j ↦ ⟨voronoiCell_inter_subset_perpBisector (hg j) (hg (cyclicSucc j)) (hmemCyc j).1,
      voronoiCell_inter_subset_perpBisector (hg j) (hg (cyclicSucc j)) (hmemCyc j).2⟩)

end Papers.arxiv_2506_19076

end
