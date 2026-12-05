module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jeck Lim, Akshat Mudgal, Cosmin Pohoata,
   Xuancheng Shao, "On exponential Freiman dimension", arXiv:2512.14403,
   https://arxiv.org/abs/2512.14403. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.InformationTheory.Hamming
public import Mathlib.LinearAlgebra.LinearIndependent.Defs

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.NormNum

/-!
# Core Definitions for Exponential Freiman Dimension

Core definitions and equational specifications for *On exponential Freiman dimension*
(`arXiv:2512.14403`): `expFreimanConst`, `parallelepipedVertices`, `ContainsParallelepiped`,
`expFreimanDim`, `hammingWeight`, `basisVec`, `toGrid`, `sliceSum`, `strongCoeff`, and
`ValidCubeSeq`.

## Source correspondence

From `A+A_cubes_arxiv.tex`:
* Section 1: `expFreimanConst`, `parallelepipedVertices`,
  `ContainsParallelepiped`, `expFreimanDim`.
* Section 1: `ValidCubeSeq`.
* Section 3: `hammingWeight`, `strongCoeff`, `sliceSum`.
-/

public section

namespace Papers.arxiv_2512_14403

/-! ### Section 1: The Exponential Freiman Constant $C_d$ -/

/-- The sharp exponential Freiman doubling constant $C_d$ for dimension $d \ge 1$. -/
noncomputable def expFreimanConst (d : ℕ) : ℝ :=
  if d ≤ 5 then
    2 * ((3 : ℝ) / 2) ^ (d - 1)
  else if Even d then
    (2 : ℝ) ^ (d / 2 + 1) - 1
  else
    3 * (2 : ℝ) ^ ((d - 1) / 2) - 3 / 2

/-- Definitional unfolding of `expFreimanConst`. -/
theorem expFreimanConst_def (d : ℕ) :
    expFreimanConst d =
      if d ≤ 5 then 2 * ((3 : ℝ) / 2) ^ (d - 1)
      else if Even d then (2 : ℝ) ^ (d / 2 + 1) - 1
      else 3 * (2 : ℝ) ^ ((d - 1) / 2) - 3 / 2 := by
  rfl

@[simp]
theorem expFreimanConst_one : expFreimanConst 1 = 2 := by
  norm_num [expFreimanConst]

@[simp]
theorem expFreimanConst_two : expFreimanConst 2 = 3 := by
  norm_num [expFreimanConst]

@[simp]
theorem expFreimanConst_three : expFreimanConst 3 = 9 / 2 := by
  norm_num [expFreimanConst]

@[simp]
theorem expFreimanConst_four : expFreimanConst 4 = 27 / 4 := by
  norm_num [expFreimanConst]

@[simp]
theorem expFreimanConst_five : expFreimanConst 5 = 81 / 8 := by
  norm_num [expFreimanConst]

/-! ### Section 2: Parallelepipeds and Exponential Freiman Dimension -/

/-- The vertex set $v_0 + \sum_{i=1}^d \{0, 1\} \cdot v_i$ of a $d$-dimensional parallelepiped
in a real vector space $E$. -/
def parallelepipedVertices {E : Type*} [AddCommGroup E] [Module ℝ E] [DecidableEq E]
    {d : ℕ} (v₀ : E) (v : Fin d → E) : Finset E :=
  Finset.univ.image fun ε : Fin d → Fin 2 ↦ v₀ + ∑ i, ((ε i).val : ℝ) • v i

/-- Definitional unfolding of `parallelepipedVertices`. -/
theorem parallelepipedVertices_def {E : Type*} [AddCommGroup E] [Module ℝ E] [DecidableEq E]
    {d : ℕ} (v₀ : E) (v : Fin d → E) :
    parallelepipedVertices v₀ v =
      Finset.univ.image fun ε : Fin d → Fin 2 ↦ v₀ + ∑ i, ((ε i).val : ℝ) • v i := by
  rfl

/-- Membership characterization for `parallelepipedVertices`. -/
@[simp]
theorem mem_parallelepipedVertices {E : Type*} [AddCommGroup E] [Module ℝ E] [DecidableEq E]
    {d : ℕ} {v₀ : E} {v : Fin d → E} {x : E} :
    x ∈ parallelepipedVertices v₀ v ↔
      ∃ ε : Fin d → Fin 2, v₀ + ∑ i, ((ε i).val : ℝ) • v i = x := by
  simp [parallelepipedVertices_def]

/-- A finite subset $A$ of a real vector space $E$ contains a non-degenerate $d$-dimensional
parallelepiped if there exist a basepoint $v_0 \in E$ and linearly independent edge vectors
$v_1, \dots, v_d \in E$ such that $v_0 + \sum_{i=1}^d \varepsilon_i v_i \in A$ for all
$\varepsilon \in \{0, 1\}^d$. -/
def ContainsParallelepiped {E : Type*} [AddCommGroup E] [Module ℝ E]
    (A : Finset E) (d : ℕ) : Prop :=
  ∃ (v₀ : E) (v : Fin d → E), LinearIndependent ℝ v ∧
    ∀ ε : Fin d → Fin 2, v₀ + ∑ i, ((ε i).val : ℝ) • v i ∈ A

/-- Definitional unfolding of `ContainsParallelepiped`. -/
theorem containsParallelepiped_def {E : Type*} [AddCommGroup E] [Module ℝ E]
    (A : Finset E) (d : ℕ) :
    ContainsParallelepiped A d ↔
      ∃ (v₀ : E) (v : Fin d → E), LinearIndependent ℝ v ∧
        ∀ ε : Fin d → Fin 2, v₀ + ∑ i, ((ε i).val : ℝ) • v i ∈ A :=
  Iff.rfl

/-- Subset characterization of `ContainsParallelepiped` via `parallelepipedVertices`. -/
theorem containsParallelepiped_iff_subset {E : Type*} [AddCommGroup E] [Module ℝ E] [DecidableEq E]
    (A : Finset E) (d : ℕ) :
    ContainsParallelepiped A d ↔
      ∃ (v₀ : E) (v : Fin d → E), LinearIndependent ℝ v ∧ parallelepipedVertices v₀ v ⊆ A := by
  simp [containsParallelepiped_def, parallelepipedVertices_def, Finset.image_subset_iff]

/-- The exponential Freiman dimension of a finite set $A$ in a real vector space $E$: the
largest $d \in \mathbb{N}$ such that $A$ contains the vertices of a non-degenerate
$d$-dimensional parallelepiped (and $0$ if $A = \emptyset$). -/
noncomputable def expFreimanDim {E : Type*} [AddCommGroup E] [Module ℝ E] (A : Finset E) : ℕ :=
  sSup {d : ℕ | ContainsParallelepiped A d}

/-- Definitional unfolding of `expFreimanDim`. -/
theorem expFreimanDim_def {E : Type*} [AddCommGroup E] [Module ℝ E] (A : Finset E) :
    expFreimanDim A = sSup {d : ℕ | ContainsParallelepiped A d} := by
  rfl

/-! ### Section 3: Discrete Hypercube and Hypergrid Analytic Structures -/

/-- Hamming weight $|u| = d(u, 0)$ on $\{0, 1\}^k$, defined via Mathlib's `hammingNorm`. -/
abbrev hammingWeight {k : ℕ} (u : Fin k → Fin 2) : ℕ :=
  hammingNorm u

/-- Hamming weight on $\{0, 1\}^k$ equals $\sum_{i=1}^k u_i$. -/
theorem hammingWeight_eq_sum {k : ℕ} (u : Fin k → Fin 2) :
    hammingWeight u = ∑ i, (u i).val := by
  rw [hammingWeight, hammingNorm, Finset.card_filter]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hlt := (u i).2
  by_cases h : u i = 0
  · simp [h]
  · have hne : (u i).val ≠ 0 := Fin.val_ne_of_ne h
    have h1 : (u i).val = 1 := by omega
    simp [h, h1]

theorem hammingWeight_zero (k : ℕ) : hammingWeight (0 : Fin k → Fin 2) = 0 :=
  hammingNorm_zero

theorem hammingWeight_le {k : ℕ} (u : Fin k → Fin 2) : hammingWeight u ≤ k := by
  simpa using (hammingNorm_le_card_fintype (x := u))

/-- Standard basis vector $e_i \in \{0, 1\}^k$. -/
def basisVec {k : ℕ} (i : Fin k) : Fin k → Fin 2 :=
  fun j ↦ if j = i then 1 else 0

/-- Definitional unfolding of `basisVec`. -/
theorem basisVec_def {k : ℕ} (i : Fin k) :
    basisVec i = fun j ↦ if j = i then (1 : Fin 2) else 0 := by
  rfl

@[simp]
theorem basisVec_self {k : ℕ} (i : Fin k) : basisVec i i = 1 := by
  simp [basisVec]

@[simp]
theorem basisVec_of_ne {k : ℕ} {i j : Fin k} (h : j ≠ i) : basisVec i j = 0 := by
  simp [basisVec, h]

@[simp]
theorem hammingWeight_basisVec {k : ℕ} (i : Fin k) : hammingWeight (basisVec i) = 1 := by
  rw [hammingWeight_eq_sum]
  have hval : ∀ j : Fin k, (basisVec i j).val = if j = i then 1 else 0 := fun j ↦ by
    by_cases h : j = i <;> simp [basisVec, h]
  simp [hval]

/-- Coordinatewise inclusion of $\{0, 1\}^k$ into $\{0, 1, 2\}^k$. -/
def toGrid {k : ℕ} (u : Fin k → Fin 2) : Fin k → Fin 3 :=
  fun i ↦ ⟨(u i).val, by omega⟩

/-- Definitional unfolding of `toGrid`. -/
theorem toGrid_def {k : ℕ} (u : Fin k → Fin 2) :
    toGrid u = fun i ↦ ⟨(u i).val, by omega⟩ := by
  rfl

@[simp]
theorem toGrid_apply {k : ℕ} (u : Fin k → Fin 2) (i : Fin k) :
    (toGrid u i).val = (u i).val := by
  rfl

/-- Slice sum $X_s = \sum_{u \in \{0, 1\}^k : |u| = s} x_u^r$ for $0 \le s \le k$. -/
def sliceSum (k r : ℕ) (x : (Fin k → Fin 2) → ℝ) (s : ℕ) : ℝ :=
  ∑ u ∈ Finset.univ.filter fun u : Fin k → Fin 2 ↦ hammingWeight u = s, (x u) ^ r

/-- Definitional unfolding of `sliceSum`. -/
theorem sliceSum_def (k r : ℕ) (x : (Fin k → Fin 2) → ℝ) (s : ℕ) :
    sliceSum k r x s =
      ∑ u ∈ Finset.univ.filter fun u : Fin k → Fin 2 ↦ hammingWeight u = s, (x u) ^ r := by
  rfl

/-- Strong inequality weight $D_s = 2^{k - s} + (2^{d - k} - 1) 2^s$. -/
def strongCoeff (d k s : ℕ) : ℝ :=
  (2 : ℝ) ^ (k - s) + ((2 : ℝ) ^ (d - k) - 1) * (2 : ℝ) ^ s

/-- Definitional unfolding of `strongCoeff`. -/
theorem strongCoeff_def (d k s : ℕ) :
    strongCoeff d k s = (2 : ℝ) ^ (k - s) + ((2 : ℝ) ^ (d - k) - 1) * (2 : ℝ) ^ s := by
  rfl

/-- Hypothesis bundle for Theorem 1.2: non-negative families $\{x_u\}_{u \in \{0, 1\}^k}$ and
$\{y_w\}_{w \in \{0, 1, 2\}^k}$ satisfying $y_{u + v} \ge x_u + x_v$ for all $u, v \in \{0, 1\}^k$
and $x_u \ge x_v$ whenever $u \preceq v$ coordinatewise. -/
structure ValidCubeSeq (k : ℕ) (x : (Fin k → Fin 2) → ℝ) (y : (Fin k → Fin 3) → ℝ) : Prop where
  x_nonneg : ∀ u, 0 ≤ x u
  y_nonneg : ∀ w, 0 ≤ y w
  sum_le : ∀ u v, x u + x v ≤ y (toGrid u + toGrid v)
  mono : ∀ u v, u ≤ v → x v ≤ x u

end Papers.arxiv_2512_14403
