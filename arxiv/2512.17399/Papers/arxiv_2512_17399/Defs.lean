module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simon Marionnet, "Minimizing numerical
   radius of weighted cyclic matrices under permutation of the weights", arXiv:2512.17399,
   https://arxiv.org/abs/2512.17399, DOI: https://doi.org/10.1016/j.laa.2026.02.007. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.NumericalRange
public import Mathlib.Algebra.Group.Subgroup.Lattice
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.GroupTheory.QuotientGroup.Defs

/-!
# Definitions for Minimizing Numerical Radius of Weighted Cyclic Matrices

Core definitions for Simon Marionnet, *Minimizing numerical radius of weighted cyclic matrices
under permutation of the weights* (`arXiv:2512.17399`, DOI `10.1016/j.laa.2026.02.007`).

## Main definitions

* `IsValidWeights`: the set $\mathcal{A}_n$ of strictly increasing nonnegative real weights
  $0 \le a_1 < \dots < a_n$.
* `weightedCyclicMatrix`, `weightedCyclicMatrixC`, `twoReWeightedCyclic`: the weighted cyclic
  matrix $A_\sigma$ over $\mathbb{R}$ and $\mathbb{C}$, and twice its real part
  $2\mathrm{Re}(A_\sigma)$.
* `cyclePerm`, `reflectPerm`, `dihedralSubgroup`: the dihedral subgroup $H_n \le S_n$.
* `IsCanonicalRep`: the canonical coset representatives of $S_n / H_n$ with $\sigma(0) = 0$ and
  $\sigma(1) < \sigma(n - 1)$.
* `minimizingReps`, `minimizingQuot`: the set $\mathcal{M}_n$ of minimizing permutations in
  $S_n / H_n$.
* `adjSqSum`, `nonAdjSqSum`, `evenOddProdSqSum`, `charPolyTwoRe`, `reducedPoly`, `alphaDiff`,
  `betaDiff`, `discriminantDelta`, `critPointMax`, `minAdjSum`, `maxAdjSum`: Section 2 invariants
  for $n = 6$.
* `p53426`, `p54326`, `p45326`, `p46325`, `p54236`, `p45236`, `p46235`, `p35246`, `p36245`,
  `p36254`, `familyMinimizers`, `finalFive`: the 10 family minimizers and 5 global minimizers.
-/

public section

open scoped Matrix

namespace Papers.arxiv_2512_17399

/-! ### Weight sequences and weighted cyclic matrices -/

/-- The set $\mathcal{A}_n$ of strictly increasing nonnegative real weights
$0 \le a_0 < a_1 < \dots < a_{n-1}$. -/
def IsValidWeights {n : ℕ} (a : Fin n → ℝ) : Prop :=
  (∀ i : Fin n, 0 ≤ a i) ∧ StrictMono a

/-- Definitional unfolding of `IsValidWeights`. -/
theorem isValidWeights_def {n : ℕ} (a : Fin n → ℝ) :
    IsValidWeights a = ((∀ i : Fin n, 0 ≤ a i) ∧ StrictMono a) := by rfl

/-- Characterization of `IsValidWeights`. -/
@[simp]
theorem isValidWeights_iff {n : ℕ} {a : Fin n → ℝ} :
    IsValidWeights a ↔ (∀ i : Fin n, 0 ≤ a i) ∧ StrictMono a := by rfl

/-- For nonempty index type `Fin n`, `IsValidWeights a` is equivalent to
`0 ≤ a 0 ∧ StrictMono a`. -/
theorem isValidWeights_iff_zero_le {n : ℕ} [NeZero n] {a : Fin n → ℝ} :
    IsValidWeights a ↔ 0 ≤ a 0 ∧ StrictMono a := by
  refine ⟨fun ⟨hnn, hsm⟩ ↦ ⟨hnn 0, hsm⟩, fun ⟨h0, hsm⟩ ↦ ⟨fun i ↦ ?_, hsm⟩⟩
  exact h0.trans (hsm.monotone (Fin.zero_le i))

/-- Every entry `a i` with `i ≠ 0` of a valid weight sequence is strictly positive. -/
theorem IsValidWeights.pos_of_ne_zero {n : ℕ} [NeZero n] {a : Fin n → ℝ}
    (ha : IsValidWeights a) {i : Fin n} (hi : i ≠ 0) : 0 < a i :=
  lt_of_le_of_lt (ha.1 0) (ha.2 (lt_of_le_of_ne (Fin.zero_le i) hi.symm))

/-- The real weighted cyclic matrix $A_\sigma$ of size $n \times n$ with superdiagonal weights
$a_{\sigma(i)}$ at entry $(i, i + 1 \pmod n)$. -/
def weightedCyclicMatrix {n : ℕ} [NeZero n] (a : Fin n → ℝ)
    (σ : Equiv.Perm (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ if j = i + 1 then a (σ i) else 0

/-- Definitional unfolding of `weightedCyclicMatrix`. -/
theorem weightedCyclicMatrix_def {n : ℕ} [NeZero n] (a : Fin n → ℝ)
    (σ : Equiv.Perm (Fin n)) :
    weightedCyclicMatrix a σ = Matrix.of fun i j ↦ if j = i + 1 then a (σ i) else 0 := by rfl

/-- Entry formula for `weightedCyclicMatrix`. -/
@[simp]
theorem weightedCyclicMatrix_apply {n : ℕ} [NeZero n] (a : Fin n → ℝ)
    (σ : Equiv.Perm (Fin n)) (i j : Fin n) :
    weightedCyclicMatrix a σ i j = if j = i + 1 then a (σ i) else 0 := by rfl

/-- The complex weighted cyclic matrix $A_\sigma$ acting on $\mathbb{C}^n$. -/
def weightedCyclicMatrixC {n : ℕ} [NeZero n] (a : Fin n → ℝ)
    (σ : Equiv.Perm (Fin n)) : Matrix (Fin n) (Fin n) ℂ :=
  (weightedCyclicMatrix a σ).map Complex.ofReal

/-- Definitional unfolding of `weightedCyclicMatrixC`. -/
theorem weightedCyclicMatrixC_def {n : ℕ} [NeZero n] (a : Fin n → ℝ)
    (σ : Equiv.Perm (Fin n)) :
    weightedCyclicMatrixC a σ = (weightedCyclicMatrix a σ).map Complex.ofReal := by rfl

/-- Entry formula for `weightedCyclicMatrixC`. -/
@[simp]
theorem weightedCyclicMatrixC_apply {n : ℕ} [NeZero n] (a : Fin n → ℝ)
    (σ : Equiv.Perm (Fin n)) (i j : Fin n) :
    weightedCyclicMatrixC a σ i j = ((weightedCyclicMatrix a σ i j : ℝ) : ℂ) := by rfl

/-- Twice the real part $2\mathrm{Re}(A_\sigma) = A_\sigma + A_\sigma^{\mathsf{T}}$ of the
real weighted cyclic matrix $A_\sigma$. -/
def twoReWeightedCyclic {n : ℕ} [NeZero n] (a : Fin n → ℝ)
    (σ : Equiv.Perm (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  weightedCyclicMatrix a σ + (weightedCyclicMatrix a σ)ᵀ

/-- Definitional unfolding of `twoReWeightedCyclic`. -/
theorem twoReWeightedCyclic_def {n : ℕ} [NeZero n] (a : Fin n → ℝ)
    (σ : Equiv.Perm (Fin n)) :
    twoReWeightedCyclic a σ = weightedCyclicMatrix a σ + (weightedCyclicMatrix a σ)ᵀ := by rfl

/-- Entry formula for `twoReWeightedCyclic`. -/
@[simp]
theorem twoReWeightedCyclic_apply {n : ℕ} [NeZero n] (a : Fin n → ℝ)
    (σ : Equiv.Perm (Fin n)) (i j : Fin n) :
    twoReWeightedCyclic a σ i j =
      (if j = i + 1 then a (σ i) else 0) + (if i = j + 1 then a (σ j) else 0) := by rfl

/-- `twoReWeightedCyclic a σ` is symmetric (real Hermitian). -/
theorem isHermitian_twoReWeightedCyclic {n : ℕ} [NeZero n] (a : Fin n → ℝ)
    (σ : Equiv.Perm (Fin n)) : (twoReWeightedCyclic a σ).IsHermitian := by
  ext i j
  simp [twoReWeightedCyclic_apply, add_comm]

/-- For valid weights `a`, `weightedCyclicMatrix a σ` is entrywise nonnegative. -/
theorem weightedCyclicMatrix_nonneg {n : ℕ} [NeZero n] {a : Fin n → ℝ}
    (ha : IsValidWeights a) (σ : Equiv.Perm (Fin n)) (i j : Fin n) :
    0 ≤ weightedCyclicMatrix a σ i j := by
  simp only [weightedCyclicMatrix_apply]
  split_ifs
  · exact ha.1 (σ i)
  · exact le_rfl

/-- For valid weights `a`, `twoReWeightedCyclic a σ` is entrywise nonnegative. -/
theorem twoReWeightedCyclic_nonneg {n : ℕ} [NeZero n] {a : Fin n → ℝ}
    (ha : IsValidWeights a) (σ : Equiv.Perm (Fin n)) (i j : Fin n) :
    0 ≤ twoReWeightedCyclic a σ i j :=
  add_nonneg (weightedCyclicMatrix_nonneg ha σ i j) (weightedCyclicMatrix_nonneg ha σ j i)

/-! ### Dihedral subgroup $H_n$ and canonical coset representatives -/

/-- The cyclic shift permutation $c_n \in S_n$ sending $i \mapsto i - 1 \pmod n$ (in 1-based
indexing, $1 \mapsto n, 2 \mapsto 1, \dots, n \mapsto n - 1$). -/
def cyclePerm (n : ℕ) [NeZero n] : Equiv.Perm (Fin n) :=
  Equiv.subRight (1 : Fin n)

/-- Definitional unfolding of `cyclePerm`. -/
theorem cyclePerm_def (n : ℕ) [NeZero n] :
    cyclePerm n = Equiv.subRight (1 : Fin n) := by rfl

/-- Application formula for `cyclePerm`. -/
@[simp]
theorem cyclePerm_apply {n : ℕ} [NeZero n] (i : Fin n) : cyclePerm n i = i - 1 := by rfl

/-- The reflection permutation $m_n \in S_n$ sending $i \mapsto n - 1 - i$ (in 1-based indexing,
$k \mapsto n + 1 - k$). -/
def reflectPerm (n : ℕ) : Equiv.Perm (Fin n) :=
  Fin.revPerm

/-- Definitional unfolding of `reflectPerm`. -/
theorem reflectPerm_def (n : ℕ) : reflectPerm n = Fin.revPerm := by rfl

/-- Application formula for `reflectPerm`. -/
@[simp]
theorem reflectPerm_apply {n : ℕ} (i : Fin n) : reflectPerm n i = i.rev := by rfl

/-- The dihedral subgroup $H_n = \langle c_n, m_n \rangle \le S_n$. -/
def dihedralSubgroup (n : ℕ) [NeZero n] : Subgroup (Equiv.Perm (Fin n)) :=
  Subgroup.closure ({cyclePerm n, reflectPerm n} : Set (Equiv.Perm (Fin n)))

/-- Definitional unfolding of `dihedralSubgroup`. -/
theorem dihedralSubgroup_def (n : ℕ) [NeZero n] :
    dihedralSubgroup n =
      Subgroup.closure ({cyclePerm n, reflectPerm n} : Set (Equiv.Perm (Fin n))) := by rfl

/-- `cyclePerm n` belongs to `dihedralSubgroup n`. -/
theorem cyclePerm_mem_dihedralSubgroup (n : ℕ) [NeZero n] :
    cyclePerm n ∈ dihedralSubgroup n := by
  rw [dihedralSubgroup_def]
  exact Subgroup.subset_closure (by simp)

/-- `reflectPerm n` belongs to `dihedralSubgroup n`. -/
theorem reflectPerm_mem_dihedralSubgroup (n : ℕ) [NeZero n] :
    reflectPerm n ∈ dihedralSubgroup n := by
  rw [dihedralSubgroup_def]
  exact Subgroup.subset_closure (by simp)

/-- Canonical representative predicate for $S_n / H_n$: $\sigma(0) = 0$ and
$\sigma(1) < \sigma(n - 1)$ (in 1-based indexing, $\sigma(1) = 1$ and $\sigma(2) < \sigma(n)$). -/
def IsCanonicalRep {n : ℕ} [NeZero n] (σ : Equiv.Perm (Fin n)) : Prop :=
  σ 0 = 0 ∧ σ (1 : Fin n) < σ (-(1 : Fin n))

/-- Definitional unfolding of `IsCanonicalRep`. -/
theorem isCanonicalRep_def {n : ℕ} [NeZero n] (σ : Equiv.Perm (Fin n)) :
    IsCanonicalRep σ = (σ 0 = 0 ∧ σ (1 : Fin n) < σ (-(1 : Fin n))) := by rfl

/-- Characterization of `IsCanonicalRep`. -/
@[simp]
theorem isCanonicalRep_iff {n : ℕ} [NeZero n] {σ : Equiv.Perm (Fin n)} :
    IsCanonicalRep σ ↔ σ 0 = 0 ∧ σ (1 : Fin n) < σ (-(1 : Fin n)) := by rfl

/-- Decidability of `IsCanonicalRep`. -/
instance instDecidablePredIsCanonicalRep {n : ℕ} [NeZero n] :
    DecidablePred (IsCanonicalRep (n := n)) :=
  fun σ ↦ decidable_of_iff (σ 0 = 0 ∧ σ (1 : Fin n) < σ (-(1 : Fin n))) isCanonicalRep_iff.symm

/-- The set $\mathcal{M}_n$ of canonical representative permutations $\sigma \in S_n$ that achieve
the minimum numerical radius for some weight vector $a \in \mathcal{A}_n$. -/
def minimizingReps (n : ℕ) [NeZero n] : Set (Equiv.Perm (Fin n)) :=
  {σ | IsCanonicalRep σ ∧ ∃ a : Fin n → ℝ, IsValidWeights a ∧
    ∀ μ : Equiv.Perm (Fin n),
      (weightedCyclicMatrixC a σ).numericalRadius ≤ (weightedCyclicMatrixC a μ).numericalRadius}

/-- Definitional unfolding of `minimizingReps`. -/
theorem minimizingReps_def (n : ℕ) [NeZero n] :
    minimizingReps n = {σ | IsCanonicalRep σ ∧ ∃ a : Fin n → ℝ, IsValidWeights a ∧
      ∀ μ : Equiv.Perm (Fin n),
        (weightedCyclicMatrixC a σ).numericalRadius ≤
          (weightedCyclicMatrixC a μ).numericalRadius} := by rfl

/-- Membership characterization for `minimizingReps`. -/
@[simp]
theorem mem_minimizingReps_iff {n : ℕ} [NeZero n] {σ : Equiv.Perm (Fin n)} :
    σ ∈ minimizingReps n ↔ IsCanonicalRep σ ∧ ∃ a : Fin n → ℝ, IsValidWeights a ∧
      ∀ μ : Equiv.Perm (Fin n),
        (weightedCyclicMatrixC a σ).numericalRadius ≤
          (weightedCyclicMatrixC a μ).numericalRadius := by rfl

/-- The quotient set $\mathcal{M}_n \subseteq S_n / H_n$ of cosets achieving the minimum numerical
radius for some weight vector $a \in \mathcal{A}_n$. -/
def minimizingQuot (n : ℕ) [NeZero n] :
    Set (Equiv.Perm (Fin n) ⧸ dihedralSubgroup n) :=
  {q | ∃ σ : Equiv.Perm (Fin n), (σ : Equiv.Perm (Fin n) ⧸ dihedralSubgroup n) = q ∧
    ∃ a : Fin n → ℝ, IsValidWeights a ∧
      ∀ μ : Equiv.Perm (Fin n),
        (weightedCyclicMatrixC a σ).numericalRadius ≤
          (weightedCyclicMatrixC a μ).numericalRadius}

/-- Definitional unfolding of `minimizingQuot`. -/
theorem minimizingQuot_def (n : ℕ) [NeZero n] :
    minimizingQuot n =
      {q | ∃ σ : Equiv.Perm (Fin n), (σ : Equiv.Perm (Fin n) ⧸ dihedralSubgroup n) = q ∧
        ∃ a : Fin n → ℝ, IsValidWeights a ∧
          ∀ μ : Equiv.Perm (Fin n),
            (weightedCyclicMatrixC a σ).numericalRadius ≤
              (weightedCyclicMatrixC a μ).numericalRadius} := by rfl

/-- Membership characterization for `minimizingQuot`. -/
@[simp]
theorem mem_minimizingQuot_iff {n : ℕ} [NeZero n]
    {q : Equiv.Perm (Fin n) ⧸ dihedralSubgroup n} :
    q ∈ minimizingQuot n ↔
      ∃ σ : Equiv.Perm (Fin n), (σ : Equiv.Perm (Fin n) ⧸ dihedralSubgroup n) = q ∧
        ∃ a : Fin n → ℝ, IsValidWeights a ∧
          ∀ μ : Equiv.Perm (Fin n),
            (weightedCyclicMatrixC a σ).numericalRadius ≤
              (weightedCyclicMatrixC a μ).numericalRadius := by rfl

/-! ### Section 2 polynomial and combinatorial invariants for $n = 6$ -/

/-- The cyclic adjacent squared-weight sum
$\sum_{i \in \mathrm{Fin}\, 6} a_{\sigma(i)}^2 a_{\sigma(i+1)}^2$. -/
def adjSqSum (a : Fin 6 → ℝ) (σ : Equiv.Perm (Fin 6)) : ℝ :=
  ∑ i : Fin 6, a (σ i) ^ 2 * a (σ (i + 1)) ^ 2

/-- Definitional unfolding of `adjSqSum`. -/
theorem adjSqSum_def (a : Fin 6 → ℝ) (σ : Equiv.Perm (Fin 6)) :
    adjSqSum a σ = ∑ i : Fin 6, a (σ i) ^ 2 * a (σ (i + 1)) ^ 2 := by rfl

/-- The 9-term non-adjacent squared-weight sum (the coefficient of $x^2$ in
$\mathcal{P}_{\sigma,a}$). -/
def nonAdjSqSum (a : Fin 6 → ℝ) (σ : Equiv.Perm (Fin 6)) : ℝ :=
  a (σ 0) ^ 2 * a (σ 2) ^ 2 + a (σ 0) ^ 2 * a (σ 3) ^ 2 + a (σ 0) ^ 2 * a (σ 4) ^ 2 +
  a (σ 1) ^ 2 * a (σ 3) ^ 2 + a (σ 1) ^ 2 * a (σ 4) ^ 2 + a (σ 1) ^ 2 * a (σ 5) ^ 2 +
  a (σ 2) ^ 2 * a (σ 4) ^ 2 + a (σ 2) ^ 2 * a (σ 5) ^ 2 + a (σ 3) ^ 2 * a (σ 5) ^ 2

/-- Definitional unfolding of `nonAdjSqSum`. -/
theorem nonAdjSqSum_def (a : Fin 6 → ℝ) (σ : Equiv.Perm (Fin 6)) :
    nonAdjSqSum a σ =
      a (σ 0) ^ 2 * a (σ 2) ^ 2 + a (σ 0) ^ 2 * a (σ 3) ^ 2 + a (σ 0) ^ 2 * a (σ 4) ^ 2 +
      a (σ 1) ^ 2 * a (σ 3) ^ 2 + a (σ 1) ^ 2 * a (σ 4) ^ 2 + a (σ 1) ^ 2 * a (σ 5) ^ 2 +
      a (σ 2) ^ 2 * a (σ 4) ^ 2 + a (σ 2) ^ 2 * a (σ 5) ^ 2 +
      a (σ 3) ^ 2 * a (σ 5) ^ 2 := by rfl

/-- The permutation-dependent part $a_{\sigma(0)}^2 a_{\sigma(2)}^2 a_{\sigma(4)}^2 +
a_{\sigma(1)}^2 a_{\sigma(3)}^2 a_{\sigma(5)}^2$ of the constant term of
$\mathcal{P}_{\sigma,a}$. -/
def evenOddProdSqSum (a : Fin 6 → ℝ) (σ : Equiv.Perm (Fin 6)) : ℝ :=
  a (σ 0) ^ 2 * a (σ 2) ^ 2 * a (σ 4) ^ 2 + a (σ 1) ^ 2 * a (σ 3) ^ 2 * a (σ 5) ^ 2

/-- Definitional unfolding of `evenOddProdSqSum`. -/
theorem evenOddProdSqSum_def (a : Fin 6 → ℝ) (σ : Equiv.Perm (Fin 6)) :
    evenOddProdSqSum a σ =
      a (σ 0) ^ 2 * a (σ 2) ^ 2 * a (σ 4) ^ 2 +
      a (σ 1) ^ 2 * a (σ 3) ^ 2 * a (σ 5) ^ 2 := by rfl

/-- The reduced cubic polynomial $P_{\sigma,a}(x)$ whose roots are the squares of the eigenvalues
of $2\mathrm{Re}(A_\sigma)$ (with the corrected constant term $-2\prod_{i} a_i$; see
`README.md#formalization-notes`). -/
noncomputable def reducedPoly (a : Fin 6 → ℝ) (σ : Equiv.Perm (Fin 6)) : Polynomial ℝ :=
  Polynomial.X ^ 3 - Polynomial.C (∑ i : Fin 6, a i ^ 2) * Polynomial.X ^ 2 +
    Polynomial.C (nonAdjSqSum a σ) * Polynomial.X +
    Polynomial.C (-evenOddProdSqSum a σ - 2 * ∏ i : Fin 6, a i)

/-- Definitional unfolding of `reducedPoly`. -/
theorem reducedPoly_def (a : Fin 6 → ℝ) (σ : Equiv.Perm (Fin 6)) :
    reducedPoly a σ =
      Polynomial.X ^ 3 - Polynomial.C (∑ i : Fin 6, a i ^ 2) * Polynomial.X ^ 2 +
        Polynomial.C (nonAdjSqSum a σ) * Polynomial.X +
        Polynomial.C (-evenOddProdSqSum a σ - 2 * ∏ i : Fin 6, a i) := by rfl

/-- Evaluation formula for `reducedPoly`. -/
@[simp]
theorem reducedPoly_eval (a : Fin 6 → ℝ) (σ : Equiv.Perm (Fin 6)) (x : ℝ) :
    (reducedPoly a σ).eval x =
      x ^ 3 - (∑ i : Fin 6, a i ^ 2) * x ^ 2 + nonAdjSqSum a σ * x -
        evenOddProdSqSum a σ - 2 * ∏ i : Fin 6, a i := by
  simp only [reducedPoly_def, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul,
    Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C]
  ring

/-- The degree-6 polynomial $\mathcal{P}_{\sigma,a}(x) = P_{\sigma,a}(x^2)$ equal to the
characteristic polynomial of $2\mathrm{Re}(A_\sigma)$. -/
noncomputable def charPolyTwoRe (a : Fin 6 → ℝ) (σ : Equiv.Perm (Fin 6)) : Polynomial ℝ :=
  (reducedPoly a σ).comp (Polynomial.X ^ 2)

/-- Definitional unfolding of `charPolyTwoRe`. -/
theorem charPolyTwoRe_def (a : Fin 6 → ℝ) (σ : Equiv.Perm (Fin 6)) :
    charPolyTwoRe a σ = (reducedPoly a σ).comp (Polynomial.X ^ 2) := by rfl

/-- Evaluation formula for `charPolyTwoRe`. -/
@[simp]
theorem charPolyTwoRe_eval (a : Fin 6 → ℝ) (σ : Equiv.Perm (Fin 6)) (x : ℝ) :
    (charPolyTwoRe a σ).eval x = (reducedPoly a σ).eval (x ^ 2) := by
  simp [charPolyTwoRe_def]

/-- The linear coefficient difference $\alpha = c_2(\sigma) - c_2(\mu)$ in Propositions 2.5
and 2.8. -/
def alphaDiff (a : Fin 6 → ℝ) (σ μ : Equiv.Perm (Fin 6)) : ℝ :=
  nonAdjSqSum a σ - nonAdjSqSum a μ

/-- Definitional unfolding of `alphaDiff`. -/
theorem alphaDiff_def (a : Fin 6 → ℝ) (σ μ : Equiv.Perm (Fin 6)) :
    alphaDiff a σ μ = nonAdjSqSum a σ - nonAdjSqSum a μ := by rfl

/-- The constant-term difference $\beta = c_0(\sigma) - c_0(\mu)$ in Propositions 2.5 and 2.8. -/
def betaDiff (a : Fin 6 → ℝ) (σ μ : Equiv.Perm (Fin 6)) : ℝ :=
  -evenOddProdSqSum a σ + evenOddProdSqSum a μ

/-- Definitional unfolding of `betaDiff`. -/
theorem betaDiff_def (a : Fin 6 → ℝ) (σ μ : Equiv.Perm (Fin 6)) :
    betaDiff a σ μ = -evenOddProdSqSum a σ + evenOddProdSqSum a μ := by rfl

/-- Key difference identity: $P_{\sigma,a}(x) - P_{\mu,a}(x) = \alpha x + \beta$. -/
theorem reducedPoly_sub_eval (a : Fin 6 → ℝ) (σ μ : Equiv.Perm (Fin 6)) (x : ℝ) :
    (reducedPoly a σ - reducedPoly a μ).eval x = alphaDiff a σ μ * x + betaDiff a σ μ := by
  simp only [Polynomial.eval_sub, reducedPoly_eval, alphaDiff_def, betaDiff_def]
  ring

/-- The reduced discriminant $\Delta = (\sum a_i^2)^2 - 3 c_2(\sigma)$ of $P'_{\sigma,a}$ in
Proposition 2.5. -/
def discriminantDelta (a : Fin 6 → ℝ) (σ : Equiv.Perm (Fin 6)) : ℝ :=
  (∑ i : Fin 6, a i ^ 2) ^ 2 - 3 * nonAdjSqSum a σ

/-- Definitional unfolding of `discriminantDelta`. -/
theorem discriminantDelta_def (a : Fin 6 → ℝ) (σ : Equiv.Perm (Fin 6)) :
    discriminantDelta a σ = (∑ i : Fin 6, a i ^ 2) ^ 2 - 3 * nonAdjSqSum a σ := by rfl

/-- The larger critical point $x_M = \frac{1}{3}(\sum a_i^2 + \sqrt{\Delta})$ of $P_{\sigma,a}$
in Proposition 2.5. -/
noncomputable def critPointMax (a : Fin 6 → ℝ) (σ : Equiv.Perm (Fin 6)) : ℝ :=
  ((∑ i : Fin 6, a i ^ 2) + Real.sqrt (discriminantDelta a σ)) / 3

/-- Definitional unfolding of `critPointMax`. -/
theorem critPointMax_def (a : Fin 6 → ℝ) (σ : Equiv.Perm (Fin 6)) :
    critPointMax a σ =
      ((∑ i : Fin 6, a i ^ 2) + Real.sqrt (discriminantDelta a σ)) / 3 := by rfl

/-- The minimum adjacent weight sum $g_\sigma = \min_{i \in \mathrm{Fin}\, 6} (a_{\sigma(i)} +
a_{\sigma(i+1)})$ in Propositions 2.6 and 2.8. -/
def minAdjSum (a : Fin 6 → ℝ) (σ : Equiv.Perm (Fin 6)) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty fun i : Fin 6 ↦ a (σ i) + a (σ (i + 1))

/-- Definitional unfolding of `minAdjSum`. -/
theorem minAdjSum_def (a : Fin 6 → ℝ) (σ : Equiv.Perm (Fin 6)) :
    minAdjSum a σ =
      Finset.univ.inf' Finset.univ_nonempty fun i : Fin 6 ↦ a (σ i) + a (σ (i + 1)) := by rfl

/-- Lower-bound characterization of `minAdjSum`. -/
theorem le_minAdjSum_iff {a : Fin 6 → ℝ} {σ : Equiv.Perm (Fin 6)} {c : ℝ} :
    c ≤ minAdjSum a σ ↔ ∀ i : Fin 6, c ≤ a (σ i) + a (σ (i + 1)) := by
  simp [minAdjSum_def]

/-- Each adjacent sum is bounded below by `minAdjSum`. -/
theorem minAdjSum_le (a : Fin 6 → ℝ) (σ : Equiv.Perm (Fin 6)) (i : Fin 6) :
    minAdjSum a σ ≤ a (σ i) + a (σ (i + 1)) := by
  rw [minAdjSum_def]
  exact Finset.inf'_le (f := fun j : Fin 6 ↦ a (σ j) + a (σ (j + 1))) (Finset.mem_univ i)

/-- The maximum adjacent weight sum $G_\sigma = \max_{i \in \mathrm{Fin}\, 6} (a_{\sigma(i)} +
a_{\sigma(i+1)})$ in Propositions 2.6 and 2.8. -/
def maxAdjSum (a : Fin 6 → ℝ) (σ : Equiv.Perm (Fin 6)) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun i : Fin 6 ↦ a (σ i) + a (σ (i + 1))

/-- Definitional unfolding of `maxAdjSum`. -/
theorem maxAdjSum_def (a : Fin 6 → ℝ) (σ : Equiv.Perm (Fin 6)) :
    maxAdjSum a σ =
      Finset.univ.sup' Finset.univ_nonempty fun i : Fin 6 ↦ a (σ i) + a (σ (i + 1)) := by rfl

/-- Upper-bound characterization of `maxAdjSum`. -/
theorem maxAdjSum_le_iff {a : Fin 6 → ℝ} {σ : Equiv.Perm (Fin 6)} {c : ℝ} :
    maxAdjSum a σ ≤ c ↔ ∀ i : Fin 6, a (σ i) + a (σ (i + 1)) ≤ c := by
  simp [maxAdjSum_def]

/-- Each adjacent sum is bounded above by `maxAdjSum`. -/
theorem le_maxAdjSum (a : Fin 6 → ℝ) (σ : Equiv.Perm (Fin 6)) (i : Fin 6) :
    a (σ i) + a (σ (i + 1)) ≤ maxAdjSum a σ := by
  rw [maxAdjSum_def]
  exact Finset.le_sup' (f := fun j : Fin 6 ↦ a (σ j) + a (σ (j + 1))) (Finset.mem_univ i)

/-- The odd-position image set $\{\sigma(0), \sigma(2), \sigma(4)\}$ (corresponding to 1-based
$\{\sigma(1), \sigma(3), \sigma(5)\}$) indexing the 10 families of $S_6 / H_6$. -/
def oddIndexSet (σ : Equiv.Perm (Fin 6)) : Finset (Fin 6) :=
  {σ 0, σ 2, σ 4}

/-- Definitional unfolding of `oddIndexSet`. -/
theorem oddIndexSet_def (σ : Equiv.Perm (Fin 6)) :
    oddIndexSet σ = {σ 0, σ 2, σ 4} := by rfl

/-! ### Explicit permutations of $S_6$ (0-indexed from 1-based paper notation) -/

/-- Construct a computable permutation of `Fin 6` from explicit forward and inverse vectors. -/
def mkPerm6 (v w : Fin 6 → Fin 6) (hvw : ∀ i, w (v i) = i) (hwv : ∀ i, v (w i) = i) :
    Equiv.Perm (Fin 6) where
  toFun := v
  invFun := w
  left_inv := hvw
  right_inv := hwv

/-- Application formula for `mkPerm6`. -/
@[simp]
theorem mkPerm6_apply (v w : Fin 6 → Fin 6) (hvw : ∀ i, w (v i) = i)
    (hwv : ∀ i, v (w i) = i) (i : Fin 6) :
    mkPerm6 v w hvw hwv i = v i := by rfl

/-- The permutation `(1, 5, 3, 4, 2, 6)` in 1-based notation (`![0, 4, 2, 3, 1, 5]` in `Fin 6`). -/
def p53426 : Equiv.Perm (Fin 6) :=
  mkPerm6 ![0, 4, 2, 3, 1, 5] ![0, 4, 2, 3, 1, 5] (by decide) (by decide)

/-- The permutation `(1, 5, 4, 3, 2, 6)` in 1-based notation (`![0, 4, 3, 2, 1, 5]` in `Fin 6`). -/
def p54326 : Equiv.Perm (Fin 6) :=
  mkPerm6 ![0, 4, 3, 2, 1, 5] ![0, 4, 3, 2, 1, 5] (by decide) (by decide)

/-- The permutation `(1, 4, 5, 3, 2, 6)` in 1-based notation (`![0, 3, 4, 2, 1, 5]` in `Fin 6`). -/
def p45326 : Equiv.Perm (Fin 6) :=
  mkPerm6 ![0, 3, 4, 2, 1, 5] ![0, 4, 3, 1, 2, 5] (by decide) (by decide)

/-- The permutation `(1, 4, 6, 3, 2, 5)` in 1-based notation (`![0, 3, 5, 2, 1, 4]` in `Fin 6`). -/
def p46325 : Equiv.Perm (Fin 6) :=
  mkPerm6 ![0, 3, 5, 2, 1, 4] ![0, 4, 3, 1, 5, 2] (by decide) (by decide)

/-- The permutation `(1, 5, 4, 2, 3, 6)` in 1-based notation (`![0, 4, 3, 1, 2, 5]` in `Fin 6`). -/
def p54236 : Equiv.Perm (Fin 6) :=
  mkPerm6 ![0, 4, 3, 1, 2, 5] ![0, 3, 4, 2, 1, 5] (by decide) (by decide)

/-- The permutation `(1, 4, 5, 2, 3, 6)` in 1-based notation (`![0, 3, 4, 1, 2, 5]` in `Fin 6`). -/
def p45236 : Equiv.Perm (Fin 6) :=
  mkPerm6 ![0, 3, 4, 1, 2, 5] ![0, 3, 4, 1, 2, 5] (by decide) (by decide)

/-- The permutation `(1, 4, 6, 2, 3, 5)` in 1-based notation (`![0, 3, 5, 1, 2, 4]` in `Fin 6`). -/
def p46235 : Equiv.Perm (Fin 6) :=
  mkPerm6 ![0, 3, 5, 1, 2, 4] ![0, 3, 4, 1, 5, 2] (by decide) (by decide)

/-- The permutation `(1, 3, 5, 2, 4, 6)` in 1-based notation (`![0, 2, 4, 1, 3, 5]` in `Fin 6`). -/
def p35246 : Equiv.Perm (Fin 6) :=
  mkPerm6 ![0, 2, 4, 1, 3, 5] ![0, 3, 1, 4, 2, 5] (by decide) (by decide)

/-- The permutation `(1, 3, 6, 2, 4, 5)` in 1-based notation (`![0, 2, 5, 1, 3, 4]` in `Fin 6`). -/
def p36245 : Equiv.Perm (Fin 6) :=
  mkPerm6 ![0, 2, 5, 1, 3, 4] ![0, 3, 1, 4, 5, 2] (by decide) (by decide)

/-- The permutation `(1, 3, 6, 2, 5, 4)` in 1-based notation (`![0, 2, 5, 1, 4, 3]` in `Fin 6`). -/
def p36254 : Equiv.Perm (Fin 6) :=
  mkPerm6 ![0, 2, 5, 1, 4, 3] ![0, 3, 1, 5, 4, 2] (by decide) (by decide)

/-- Evaluation of `p53426`. -/
@[simp]
theorem p53426_apply (i : Fin 6) : p53426 i = ![0, 4, 2, 3, 1, 5] i := by rfl

/-- Evaluation of `p54326`. -/
@[simp]
theorem p54326_apply (i : Fin 6) : p54326 i = ![0, 4, 3, 2, 1, 5] i := by rfl

/-- Evaluation of `p45326`. -/
@[simp]
theorem p45326_apply (i : Fin 6) : p45326 i = ![0, 3, 4, 2, 1, 5] i := by rfl

/-- Evaluation of `p46325`. -/
@[simp]
theorem p46325_apply (i : Fin 6) : p46325 i = ![0, 3, 5, 2, 1, 4] i := by rfl

/-- Evaluation of `p54236`. -/
@[simp]
theorem p54236_apply (i : Fin 6) : p54236 i = ![0, 4, 3, 1, 2, 5] i := by rfl

/-- Evaluation of `p45236`. -/
@[simp]
theorem p45236_apply (i : Fin 6) : p45236 i = ![0, 3, 4, 1, 2, 5] i := by rfl

/-- Evaluation of `p46235`. -/
@[simp]
theorem p46235_apply (i : Fin 6) : p46235 i = ![0, 3, 5, 1, 2, 4] i := by rfl

/-- Evaluation of `p35246`. -/
@[simp]
theorem p35246_apply (i : Fin 6) : p35246 i = ![0, 2, 4, 1, 3, 5] i := by rfl

/-- Evaluation of `p36245`. -/
@[simp]
theorem p36245_apply (i : Fin 6) : p36245 i = ![0, 2, 5, 1, 3, 4] i := by rfl

/-- Evaluation of `p36254`. -/
@[simp]
theorem p36254_apply (i : Fin 6) : p36254 i = ![0, 2, 5, 1, 4, 3] i := by rfl

/-- The 10 family-minimizing canonical representatives from Proposition 2.4 (`Min des familles`). -/
def familyMinimizers : Finset (Equiv.Perm (Fin 6)) :=
  {p53426, p54326, p45326, p46325, p54236, p45236, p46235, p35246, p36245, p36254}

/-- Definitional unfolding of `familyMinimizers`. -/
theorem familyMinimizers_def :
    familyMinimizers =
      {p53426, p54326, p45326, p46325, p54236, p45236, p46235, p35246, p36245, p36254} := by rfl

/-- The five global minimizing canonical representatives in $\mathcal{M}_6$ from Theorems 3.1
and 3.2. -/
def finalFive : Finset (Equiv.Perm (Fin 6)) :=
  {p53426, p45326, p54326, p54236, p45236}

/-- Definitional unfolding of `finalFive`. -/
theorem finalFive_def :
    finalFive = {p53426, p45326, p54326, p54236, p45236} := by rfl

/-- `finalFive` has cardinality 5. -/
theorem card_finalFive : finalFive.card = 5 := by
  decide

/-- `familyMinimizers` has cardinality 10. -/
theorem card_familyMinimizers : familyMinimizers.card = 10 := by
  decide

/-- Every element of `familyMinimizers` is a canonical representative of $S_6 / H_6$. -/
theorem isCanonicalRep_of_mem_familyMinimizers {σ : Equiv.Perm (Fin 6)}
    (hσ : σ ∈ familyMinimizers) : IsCanonicalRep σ := by
  simp only [familyMinimizers_def, Finset.mem_insert, Finset.mem_singleton] at hσ
  rcases hσ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [isCanonicalRep_iff]

/-- Every element of `finalFive` is a canonical representative of $S_6 / H_6$. -/
theorem isCanonicalRep_of_mem_finalFive {σ : Equiv.Perm (Fin 6)}
    (hσ : σ ∈ finalFive) : IsCanonicalRep σ := by
  simp only [finalFive_def, Finset.mem_insert, Finset.mem_singleton] at hσ
  rcases hσ with rfl | rfl | rfl | rfl | rfl <;>
    simp [isCanonicalRep_iff]

/-- Non-vacuity of `IsValidWeights`: `(1, 2, 3, 4, 5, 6)` lies in $\mathcal{A}_6$. -/
theorem exists_isValidWeights_six : ∃ a : Fin 6 → ℝ, IsValidWeights a := by
  refine ⟨fun i ↦ (i.val : ℝ) + 1, fun i ↦ by positivity, fun i j hij ↦ ?_⟩
  have hlt : (i.val : ℝ) < (j.val : ℝ) := Nat.cast_lt.mpr hij
  linarith

end Papers.arxiv_2512_17399
