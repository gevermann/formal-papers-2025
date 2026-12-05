module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xin Mao, Anqi Dong, Ziqin He, Yidan Mei,
   Shenghan Mei, Can Chen, "Tensor-based homogeneous polynomial dynamical system analysis from
   data", arXiv:2503.17774 (arXiv:2503.17774v1), https://arxiv.org/abs/2503.17774. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import PaperLib.NumericalAnalysis.LinearAlgebra.RankReduction.UnitarySVD
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.Data.Sym.Card
public import Papers.arxiv_2503_17774.Preliminaries

import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Data-Driven Identification of Autonomous Tensor-Based HPDSs

This module formalizes data-driven system identification for autonomous tensor-based homogeneous
polynomial dynamical systems (HPDSs) from state and state-derivative snapshot matrices, formalized
under standard Lean axioms:

1. **Symmetric multi-index orbits and independent column count**: combinatorial formula
   `almostSymmColDim d n` matching $\binom{n + d - 1}{d}$, permutation equivalence classes
   `tuplePermSetoid` and sorted tuples `SortedTuple`, almost-symmetric unfolded matrices
   `IsAlmostSymmMatrix`, and deduplicated Khatri–Rao data matrices `khatriRaoOrbit` and
   `khatriRaoReduced`.
2. **Stacked block matrix operators and autonomous identifiability**: block matrix combinators
   `vertStack`, `horizStack`, `leftBlock`, and `rightBlock`, the unified almost-symmetric plus
   linear uniqueness equivalence `ausys_or_iosys_unique_iff`, the autonomous rank criterion
   `prop_3_1_ausysid`, and its degree-one (`k = 2`, `d = 1`) Willems specialization
   `prop_3_1_linear_willems`.
3. **Compact-SVD Moore–Penrose calculus and autonomous reconstruction**: exact Moore–Penrose
   pseudoinverse formulas for unitary reduced SVDs (`pinv_diagonal_of_pos`,
   `pinv_eq_of_isUnitaryReducedSVD`), row-duplication inheritance in left singular vectors
   (`leftFactor_row_eq_of_row_eq`, `unitaryReducedSVD_khatriRaoPow_row_perm_eq`), and exact
   autonomous SVD parameter recovery (`prop_3_2_auconstruct`).

## Main declarations

* `Papers.arxiv_2503_17774.almostSymmColDim`,
  `Papers.arxiv_2503_17774.almostSymmColDim_eq_choose`,
  `Papers.arxiv_2503_17774.tuplePermSetoid`, `Papers.arxiv_2503_17774.SortedTuple`,
  `Papers.arxiv_2503_17774.quotientTuplePermEquivSorted`,
  `Papers.arxiv_2503_17774.sortedTupleEquivSym`, `Papers.arxiv_2503_17774.IsAlmostSymmMatrix`,
  `Papers.arxiv_2503_17774.khatriRaoOrbit`, `Papers.arxiv_2503_17774.khatriRaoReduced`:
  almost-symmetric orbit combinatorics and deduplicated Khatri–Rao matrices.
* `Papers.arxiv_2503_17774.vertStack`, `Papers.arxiv_2503_17774.horizStack`,
  `Papers.arxiv_2503_17774.leftBlock`, `Papers.arxiv_2503_17774.rightBlock`,
  `Papers.arxiv_2503_17774.ausys_or_iosys_unique_iff`,
  `Papers.arxiv_2503_17774.prop_3_1_ausysid`,
  `Papers.arxiv_2503_17774.prop_3_1_linear_willems`: autonomous HPDS identifiability rank
  characterization and linear specialization.
* `Papers.arxiv_2503_17774.pinv_diagonal_of_pos`,
  `Papers.arxiv_2503_17774.pinv_eq_of_isUnitaryReducedSVD`,
  `Papers.arxiv_2503_17774.leftFactor_row_eq_of_row_eq`,
  `Papers.arxiv_2503_17774.unitaryReducedSVD_khatriRaoPow_row_perm_eq`,
  `Papers.arxiv_2503_17774.isAlmostSymmMatrix_svdReconstruct`,
  `Papers.arxiv_2503_17774.prop_3_2_auconstruct`: compact-SVD pseudoinverse calculus and exact
  autonomous HPDS reconstruction.

## Source correspondence

Corresponds to `manuscript.tex` (`arXiv:2503.17774v1`), Section 3.1
(`\label{sec: sysid}`, lines 202–248):
* Proposition 3.1 (`\label{thm: ausysid}`, lines 217–232) and $k = 2$
  Willems reduction (line 234): `almostSymmColDim`, `almostSymmColDim_eq_choose`,
  `prop_3_1_ausysid`, `prop_3_1_linear_willems`.
* Proposition 3.2 (`\label{thm: auconstruct}`, lines 236–245): `pinv_eq_of_isUnitaryReducedSVD`,
  `unitaryReducedSVD_khatriRaoPow_row_perm_eq`, `isAlmostSymmMatrix_svdReconstruct`,
  `prop_3_2_auconstruct`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2503_17774

open scoped Kronecker Matrix

/-! ### 1. Almost-symmetric column dimension, sorted multi-indices, and Khatri–Rao orbits -/

/-- Number of independent entries per row of the last-mode matricization of a `(d + 1)`-th order
`n`-dimensional almost-symmetric tensor, written as the combinatorial sum
$\sum_{j=1}^{\min(n, d)} \binom{n}{j} \binom{d - 1}{j - 1}$. -/
def almostSymmColDim (d n : ℕ) : ℕ :=
  ∑ j ∈ Finset.Icc 1 (min n d), Nat.choose n j * Nat.choose (d - 1) (j - 1)

/-- Definitional expansion of `almostSymmColDim`. -/
theorem almostSymmColDim_def (d n : ℕ) :
    almostSymmColDim d n =
      ∑ j ∈ Finset.Icc 1 (min n d), Nat.choose n j * Nat.choose (d - 1) (j - 1) := by
  rfl

/-- Vandermonde identity equating `almostSymmColDim d n` for `1 ≤ d` with the multiset count
$\binom{n + d - 1}{d}$. -/
theorem almostSymmColDim_eq_choose {d : ℕ} (hd : 1 ≤ d) (n : ℕ) :
    almostSymmColDim d n = Nat.choose (n + d - 1) d := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hd
  rw [almostSymmColDim_def, show m + 1 - 1 = m from by omega,
    show n + (m + 1) - 1 = n + m from by omega, Nat.add_choose_eq n m (m + 1),
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun j k ↦ n.choose j * m.choose k) (m + 1)]
  symm
  refine (Finset.sum_subset ?_ ?_).symm.trans (Finset.sum_congr rfl fun j hj ↦ ?_)
  · intro j hj
    rw [Finset.mem_Icc] at hj
    rw [Finset.mem_range]
    omega
  · intro j hj hnot
    rw [Finset.mem_range] at hj
    rw [Finset.mem_Icc] at hnot
    by_cases hj0 : j = 0
    · subst hj0; simp
    · simp [Nat.choose_eq_zero_of_lt (by omega : n < j)]
  · rw [Finset.mem_Icc] at hj
    have hjm : m + 1 - j ≤ m := by omega
    rw [← Nat.choose_symm hjm, show m - (m + 1 - j) = j - 1 by omega]

/-- For degree `d = 1` (`k = 2`), `almostSymmColDim 1 n` equals the state dimension `n`. -/
@[simp, grind =]
theorem almostSymmColDim_one (n : ℕ) : almostSymmColDim 1 n = n := by
  rw [almostSymmColDim_eq_choose le_rfl n]
  cases n <;> simp

/-- Coordinate-permutation equivalence relation on `d`-tuples `Fin d → Fin n`. -/
def tuplePermSetoid (d n : ℕ) : Setoid (Fin d → Fin n) where
  r f g := ∃ σ : Equiv.Perm (Fin d), f ∘ σ = g
  iseqv :=
    { refl := fun _ ↦ ⟨1, rfl⟩
      symm := fun ⟨σ, hσ⟩ ↦ ⟨σ.symm, by funext i; rw [← hσ]; simp⟩
      trans := fun {_ _ _} ⟨σ₁, h₁⟩ ⟨σ₂, h₂⟩ ↦ ⟨σ₂.trans σ₁, funext fun i ↦ by
        simp [Function.comp_apply, ← h₁, ← h₂]⟩ }

/-- Subtype of monotonically nondecreasing `d`-tuples in `Fin n`, canonically representing
coordinate-permutation orbits. -/
abbrev SortedTuple (d n : ℕ) : Type := {f : Fin d → Fin n // Monotone f}

/-- Canonical monotone sorting map sending any tuple `f : Fin d → Fin n` to `SortedTuple d n`. -/
def sortTuple {d n : ℕ} (f : Fin d → Fin n) : SortedTuple d n :=
  ⟨f ∘ Tuple.sort f, Tuple.monotone_sort f⟩

/-- Definitional expansion of `sortTuple`. -/
theorem sortTuple_def {d n : ℕ} (f : Fin d → Fin n) :
    sortTuple f = ⟨f ∘ Tuple.sort f, Tuple.monotone_sort f⟩ := by
  rfl

/-- Sorting a tuple is invariant under precomposition by any coordinate permutation `σ`. -/
@[simp, grind =]
theorem sortTuple_comp_perm {d n : ℕ} (f : Fin d → Fin n) (σ : Equiv.Perm (Fin d)) :
    sortTuple (f ∘ σ) = sortTuple f :=
  Subtype.ext Tuple.comp_perm_comp_sort_eq_comp_sort

/-- Sorting an already monotone tuple returns itself. -/
@[simp, grind =]
theorem sortTuple_coe {d n : ℕ} (s : SortedTuple d n) : sortTuple s.1 = s := by
  apply Subtype.ext
  funext i
  change (s.1 ∘ Tuple.sort s.1) i = s.1 i
  rw [Tuple.sort_eq_refl_iff_monotone.mpr s.2]
  rfl

/-- Two `d`-tuples lie in the same `Equiv.Perm (Fin d)` orbit if and only if they have the same
sorted representative. -/
theorem tuplePerm_iff_sortTuple_eq {d n : ℕ} (f g : Fin d → Fin n) :
    (tuplePermSetoid d n).r f g ↔ sortTuple f = sortTuple g := by
  refine ⟨fun ⟨σ, hσ⟩ ↦ by rw [← hσ, sortTuple_comp_perm], fun h ↦ ?_⟩
  have hval : f ∘ Tuple.sort f = g ∘ Tuple.sort g := congr_arg Subtype.val h
  refine ⟨(Tuple.sort g).symm.trans (Tuple.sort f), funext fun i ↦ ?_⟩
  change (f ∘ Tuple.sort f) ((Tuple.sort g).symm i) = g i
  rw [hval]
  simp

/-- Bijection between the coordinate-permutation quotient `Quotient (tuplePermSetoid d n)` and
`SortedTuple d n`. -/
def quotientTuplePermEquivSorted (d n : ℕ) :
    Quotient (tuplePermSetoid d n) ≃ SortedTuple d n where
  toFun := Quotient.lift sortTuple fun f g h ↦ (tuplePerm_iff_sortTuple_eq f g).mp h
  invFun s := Quotient.mk (tuplePermSetoid d n) s.1
  left_inv q := Quotient.inductionOn q fun f ↦ Quotient.sound <|
    (tuplePerm_iff_sortTuple_eq _ _).mpr (sortTuple_coe (sortTuple f))
  right_inv s := sortTuple_coe s

/-- Bijection between monotone `d`-tuples `SortedTuple d n` and unordered `d`-multisets
`Sym (Fin n) d`. -/
def sortedTupleEquivSym (d n : ℕ) : SortedTuple d n ≃ Sym (Fin n) d where
  toFun s := ⟨↑(List.ofFn s.1), by simp⟩
  invFun m :=
    let l := m.1.sort (· ≤ ·)
    have hlen : l.length = d := (Multiset.length_sort (r := (· ≤ ·))).trans m.2
    ⟨fun i ↦ l[i.1]'(by rw [hlen]; exact i.2), fun a b hab ↦ by
      rcases lt_or_eq_of_le hab with hlt | rfl
      · exact (List.pairwise_iff_getElem.mp (Multiset.pairwise_sort m.1 (· ≤ ·)))
          a.1 b.1 (by rw [hlen]; exact a.2) (by rw [hlen]; exact b.2) hlt
      · exact le_rfl⟩
  left_inv s := by
    apply Subtype.ext
    funext i
    dsimp only
    let l₁ : List (Fin n) := List.ofFn s.1
    let m₁ : Multiset (Fin n) := ↑l₁
    let l₂ : List (Fin n) := m₁.sort (· ≤ ·)
    have hpw₁ : l₁.Pairwise (· ≤ ·) := List.pairwise_iff_getElem.mpr fun a b ha hb hab ↦ by
      simp only [l₁, List.getElem_ofFn]
      exact s.2 (Nat.le_of_lt hab)
    have heq : l₂ = l₁ := (Multiset.coe_eq_coe.mp (Multiset.sort_eq m₁ (· ≤ ·))).eq_of_pairwise'
      (r := (· ≤ ·)) (Multiset.pairwise_sort m₁ _) hpw₁
    exact Fin.ext (congr_arg Fin.val (show l₂[i.1]'(by rw [heq, List.length_ofFn]; exact i.2) =
      s.1 i by simp [heq, l₁]))
  right_inv m := by
    apply Sym.ext
    dsimp only
    let l := m.1.sort (· ≤ ·)
    have hlen : l.length = d := (Multiset.length_sort (r := (· ≤ ·))).trans m.2
    have hofFn : List.ofFn (fun i : Fin d ↦ l[i.1]'(by rw [hlen]; exact i.2)) = l :=
      List.ext_getElem (by simp [hlen]) fun i _ _ ↦ by simp
    exact (congr_arg (Coe.coe : List (Fin n) → Multiset (Fin n)) hofFn).trans
      (Multiset.sort_eq m.1 (· ≤ ·))

/-- Cardinality of `SortedTuple d n` equals $\binom{n + d - 1}{d}$. -/
theorem card_sortedTuple_eq_choose (d n : ℕ) :
    Fintype.card (SortedTuple d n) = Nat.choose (n + d - 1) d := by
  rw [Fintype.card_congr (sortedTupleEquivSym d n), Sym.card_sym_eq_choose, Fintype.card_fin]

/-- Cardinality of `Quotient (tuplePermSetoid d n)` equals $\binom{n + d - 1}{d}$. -/
theorem card_quotient_tuplePerm (d n : ℕ) :
    @Fintype.card (Quotient (tuplePermSetoid d n))
      (Fintype.ofEquiv (SortedTuple d n) (quotientTuplePermEquivSorted d n).symm) =
      Nat.choose (n + d - 1) d := by
  rw [@Fintype.card_congr _ _ (Fintype.ofEquiv _ (quotientTuplePermEquivSorted d n).symm) _
    (quotientTuplePermEquivSorted d n), card_sortedTuple_eq_choose]

/-- For `1 ≤ d`, the cardinality of `SortedTuple d n` equals `almostSymmColDim d n`. -/
theorem card_sortedTuple_eq_almostSymmColDim {d : ℕ} (hd : 1 ≤ d) (n : ℕ) :
    Fintype.card (SortedTuple d n) = almostSymmColDim d n := by
  rw [card_sortedTuple_eq_choose, almostSymmColDim_eq_choose hd]

/-- Canonical equivalence indexing `SortedTuple d n` by `Fin (almostSymmColDim d n)` for `1 ≤ d`. -/
noncomputable def sortedTupleEquivFin (d n : ℕ) (hd : 1 ≤ d) :
    SortedTuple d n ≃ Fin (almostSymmColDim d n) :=
  (Fintype.equivFin (SortedTuple d n)).trans (finCongr (card_sortedTuple_eq_almostSymmColDim hd n))

/-- Column-permutation invariance characterizing `n × n^d` matrices arising as last-mode
matricizations of almost-symmetric `(d + 1)`-th order tensors. -/
def IsAlmostSymmMatrix {d n : ℕ} (M : Matrix (Fin n) (Fin (n ^ d)) ℝ) : Prop :=
  ∀ (σ : Equiv.Perm (Fin d)) (idx : Fin d → Fin n) (i : Fin n),
    M i (cubicPsiEquiv d n (idx ∘ σ)) = M i (cubicPsiEquiv d n idx)

/-- Definitional expansion of `IsAlmostSymmMatrix`. -/
theorem isAlmostSymmMatrix_def {d n : ℕ} (M : Matrix (Fin n) (Fin (n ^ d)) ℝ) :
    IsAlmostSymmMatrix M ↔ ∀ (σ : Equiv.Perm (Fin d)) (idx : Fin d → Fin n) (i : Fin n),
      M i (cubicPsiEquiv d n (idx ∘ σ)) = M i (cubicPsiEquiv d n idx) := by
  rfl

/-- Left multiplication by any square `n × n` matrix preserves `IsAlmostSymmMatrix`. -/
theorem isAlmostSymmMatrix_mul_left {d n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ)
    {M : Matrix (Fin n) (Fin (n ^ d)) ℝ} (hM : IsAlmostSymmMatrix M) :
    IsAlmostSymmMatrix (P * M) := by
  rw [isAlmostSymmMatrix_def] at hM ⊢
  intro σ idx i
  simp only [Matrix.mul_apply]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [hM σ idx j]

/-- The last-mode matricization of `𝒜` satisfies `IsAlmostSymmMatrix` if and only if `𝒜` is
almost symmetric. -/
@[simp, grind =]
theorem isAlmostSymmMatrix_lastModeMatricize_iff {d n : ℕ}
    (𝒜 : CubicOrderTensor (d + 1) n) :
    IsAlmostSymmMatrix (lastModeMatricize 𝒜) ↔ IsAlmostSymmetric 𝒜 := by
  rw [isAlmostSymmMatrix_def, isAlmostSymmetric_def]
  simp only [lastModeMatricize_cubicPsiEquiv]

/-- The inverse last-mode matricization of `M` is almost symmetric if and only if `M` satisfies
`IsAlmostSymmMatrix`. -/
theorem isAlmostSymmetric_lastModeMatricizeEquiv_symm_iff {d n : ℕ}
    (M : Matrix (Fin n) (Fin (n ^ d)) ℝ) :
    IsAlmostSymmetric ((lastModeMatricizeEquiv d n).symm M) ↔ IsAlmostSymmMatrix M := by
  rw [← isAlmostSymmMatrix_lastModeMatricize_iff, ← lastModeMatricizeEquiv_apply,
    LinearEquiv.apply_symm_apply]

/-- Projection from flattened column index `Fin (n ^ d)` to its sorted multi-index representative
in `SortedTuple d n`. -/
def orbitProj (d n : ℕ) (u : Fin (n ^ d)) : SortedTuple d n :=
  sortTuple ((cubicPsiEquiv d n).symm u)

/-- Canonical section embedding `SortedTuple d n` into `Fin (n ^ d)` via `cubicPsiEquiv`. -/
def orbitSec (d n : ℕ) (s : SortedTuple d n) : Fin (n ^ d) :=
  cubicPsiEquiv d n s.1

/-- Evaluating `orbitProj` at `cubicPsiEquiv d n idx` yields `sortTuple idx`. -/
@[simp, grind =]
theorem orbitProj_cubicPsiEquiv {d n : ℕ} (idx : Fin d → Fin n) :
    orbitProj d n (cubicPsiEquiv d n idx) = sortTuple idx := by
  simp [orbitProj]

/-- `orbitSec` is a right inverse to `orbitProj`. -/
@[simp, grind =]
theorem orbitProj_orbitSec {d n : ℕ} (s : SortedTuple d n) :
    orbitProj d n (orbitSec d n s) = s := by
  simp [orbitSec]

private def dupMatrix (d n : ℕ) : Matrix (Fin (n ^ d)) (SortedTuple d n) ℝ :=
  Matrix.of fun u s ↦ if orbitProj d n u = s then 1 else 0

private def secMatrix (d n : ℕ) : Matrix (SortedTuple d n) (Fin (n ^ d)) ℝ :=
  Matrix.of fun s u ↦ if u = orbitSec d n s then 1 else 0

private lemma secMatrix_mul_dupMatrix (d n : ℕ) : secMatrix d n * dupMatrix d n = 1 := by
  ext s₁ s₂
  rw [Matrix.mul_apply, Finset.sum_eq_single (orbitSec d n s₁)]
  · simp [secMatrix, dupMatrix, Matrix.one_apply]
  · intro u _ hu; simp [secMatrix, hu]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma orbit_card_pos (d n : ℕ) (s : SortedTuple d n) :
    0 < ((Finset.univ.filter fun u : Fin (n ^ d) ↦ orbitProj d n u = s).card : ℝ) := by
  exact_mod_cast Finset.card_pos.mpr ⟨orbitSec d n s, by simp⟩

private noncomputable def orbitMultInv (d n : ℕ) :
    Matrix (SortedTuple d n) (SortedTuple d n) ℝ :=
  Matrix.diagonal fun s ↦
    ((Finset.univ.filter fun u : Fin (n ^ d) ↦ orbitProj d n u = s).card : ℝ)⁻¹

private lemma dupMatrix_transpose_mul_self (d n : ℕ) :
    (dupMatrix d n)ᵀ * dupMatrix d n = Matrix.diagonal fun s : SortedTuple d n ↦
      ((Finset.univ.filter fun u : Fin (n ^ d) ↦ orbitProj d n u = s).card : ℝ) := by
  ext s₁ s₂
  rw [Matrix.mul_apply, Matrix.diagonal_apply]
  by_cases h : s₁ = s₂
  · subst h
    simp only [↓reduceIte, Finset.card_eq_sum_ones]
    push_cast
    rw [Finset.sum_filter]
    exact Finset.sum_congr rfl fun u _ ↦ by
      by_cases hu : orbitProj d n u = s₁ <;> simp [dupMatrix, hu]
  · simp only [h, ↓reduceIte]
    exact Finset.sum_eq_zero fun u _ ↦ by
      by_cases hu : orbitProj d n u = s₁ <;> simp [dupMatrix, hu, h]

private lemma dupMatrix_gram_mul_inv (d n : ℕ) :
    ((dupMatrix d n)ᵀ * dupMatrix d n) * orbitMultInv d n = 1 := by
  rw [dupMatrix_transpose_mul_self, orbitMultInv, Matrix.diagonal_mul_diagonal]
  convert Matrix.diagonal_one (n := SortedTuple d n) (α := ℝ) with s
  exact mul_inv_cancel₀ (orbit_card_pos d n s).ne'

private lemma inv_mul_dupMatrix_gram (d n : ℕ) :
    orbitMultInv d n * ((dupMatrix d n)ᵀ * dupMatrix d n) = 1 := by
  rw [dupMatrix_transpose_mul_self, orbitMultInv, Matrix.diagonal_mul_diagonal]
  convert Matrix.diagonal_one (n := SortedTuple d n) (α := ℝ) with s
  exact inv_mul_cancel₀ (orbit_card_pos d n s).ne'

private lemma isAlmostSymmMatrix_iff_factor {d n : ℕ} (M : Matrix (Fin n) (Fin (n ^ d)) ℝ) :
    IsAlmostSymmMatrix M ↔ M = (M * (secMatrix d n)ᵀ) * (dupMatrix d n)ᵀ := by
  refine ⟨fun hM ↦ ?_, fun hfac σ idx i ↦ ?_⟩
  · ext i u
    obtain ⟨idx, rfl⟩ := (cubicPsiEquiv d n).surjective u
    rw [Matrix.mul_apply, Finset.sum_eq_single (sortTuple idx)]
    · simp only [dupMatrix, Matrix.transpose_apply, Matrix.of_apply, orbitProj_cubicPsiEquiv,
        ↓reduceIte, mul_one, Matrix.mul_apply]
      rw [Finset.sum_eq_single (orbitSec d n (sortTuple idx))]
      · simp only [secMatrix, Matrix.of_apply, ↓reduceIte, mul_one, orbitSec, sortTuple]
        exact (hM (Tuple.sort idx) idx i).symm
      · intro v _ hv; simp [secMatrix, hv]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro s _ hs; simp [dupMatrix, Ne.symm hs]
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [hfac, Matrix.mul_apply, Matrix.mul_apply]
    exact Finset.sum_congr rfl fun s _ ↦ by simp [dupMatrix]

private lemma isAlmostSymmMatrix_mul_dupMatrix_transpose {d n : ℕ}
    (A : Matrix (Fin n) (SortedTuple d n) ℝ) :
    IsAlmostSymmMatrix (A * (dupMatrix d n)ᵀ) := by
  intro σ idx i
  rw [Matrix.mul_apply, Matrix.mul_apply]
  exact Finset.sum_congr rfl fun s _ ↦ by simp [dupMatrix]

/-- Rows of the `d`-fold Khatri–Rao power `khatriRaoPow X₀ d` indexed by coordinate-permuted
multi-indices `idx ∘ σ` and `idx` are identical. -/
theorem khatriRaoPow_cubicPsiEquiv_comp_perm {n T : ℕ} (X₀ : Matrix (Fin n) (Fin T) ℝ)
    (d : ℕ) (idx : Fin d → Fin n) (σ : Equiv.Perm (Fin d)) (t : Fin T) :
    khatriRaoPow X₀ d (cubicPsiEquiv d n (idx ∘ σ)) t =
      khatriRaoPow X₀ d (cubicPsiEquiv d n idx) t := by
  rw [khatriRaoPow_apply, khatriRaoPow_apply]
  exact kroneckerVecPow_cubicPsiEquiv_comp_perm (fun i ↦ X₀ i t) idx σ

/-- Row-deduplicated `d`-fold Khatri–Rao matrix indexed by `SortedTuple d n`. -/
def khatriRaoOrbit {n T : ℕ} (X₀ : Matrix (Fin n) (Fin T) ℝ) (d : ℕ) :
    Matrix (SortedTuple d n) (Fin T) ℝ :=
  Matrix.of fun s t ↦ khatriRaoPow X₀ d (orbitSec d n s) t

/-- Entrywise evaluation of `khatriRaoOrbit`. -/
@[simp, grind =]
theorem khatriRaoOrbit_apply {n T : ℕ} (X₀ : Matrix (Fin n) (Fin T) ℝ) (d : ℕ)
    (s : SortedTuple d n) (t : Fin T) :
    khatriRaoOrbit X₀ d s t = khatriRaoPow X₀ d (orbitSec d n s) t := by
  rfl

/-- Row-deduplicated `d`-fold Khatri–Rao matrix reindexed on `Fin (almostSymmColDim d n)` for
`1 ≤ d`. -/
noncomputable def khatriRaoReduced {n T : ℕ} (X₀ : Matrix (Fin n) (Fin T) ℝ)
    {d : ℕ} (hd : 1 ≤ d) : Matrix (Fin (almostSymmColDim d n)) (Fin T) ℝ :=
  (khatriRaoOrbit X₀ d).submatrix (sortedTupleEquivFin d n hd).symm id

/-- Definitional expansion of `khatriRaoReduced`. -/
theorem khatriRaoReduced_def {n T : ℕ} (X₀ : Matrix (Fin n) (Fin T) ℝ) {d : ℕ} (hd : 1 ≤ d) :
    khatriRaoReduced X₀ hd =
      (khatriRaoOrbit X₀ d).submatrix (sortedTupleEquivFin d n hd).symm id := by
  rfl

/-- Entrywise evaluation of `khatriRaoReduced`. -/
@[simp, grind =]
theorem khatriRaoReduced_apply {n T : ℕ} (X₀ : Matrix (Fin n) (Fin T) ℝ)
    {d : ℕ} (hd : 1 ≤ d) (i : Fin (almostSymmColDim d n)) (t : Fin T) :
    khatriRaoReduced X₀ hd i t =
      khatriRaoPow X₀ d (orbitSec d n ((sortedTupleEquivFin d n hd).symm i)) t := by
  rfl

private lemma dupMatrix_mul_khatriRaoOrbit {n T d : ℕ} (X₀ : Matrix (Fin n) (Fin T) ℝ) :
    dupMatrix d n * khatriRaoOrbit X₀ d = khatriRaoPow X₀ d := by
  ext u t
  obtain ⟨idx, rfl⟩ := (cubicPsiEquiv d n).surjective u
  rw [Matrix.mul_apply, Finset.sum_eq_single (sortTuple idx)]
  · simp only [dupMatrix, Matrix.of_apply, orbitProj_cubicPsiEquiv, ↓reduceIte, one_mul,
      khatriRaoOrbit_apply, orbitSec, sortTuple]
    exact khatriRaoPow_cubicPsiEquiv_comp_perm X₀ d idx (Tuple.sort idx) t
  · intro s _ hs; simp [dupMatrix, Ne.symm hs]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma secMatrix_mul_khatriRaoPow {n T d : ℕ} (X₀ : Matrix (Fin n) (Fin T) ℝ) :
    secMatrix d n * khatriRaoPow X₀ d = khatriRaoOrbit X₀ d := by
  rw [← dupMatrix_mul_khatriRaoOrbit X₀, ← Matrix.mul_assoc, secMatrix_mul_dupMatrix,
    Matrix.one_mul]

/-! ### 2. Stacked block matrices and autonomous HPDS identifiability -/

/-- Vertical stack `[A; B]` of matrices `A ∈ ℝ^{p × T}` and `B ∈ ℝ^{q × T}` indexed on
`Fin (p + q)`. -/
def vertStack {p q T : ℕ} (A : Matrix (Fin p) (Fin T) ℝ) (B : Matrix (Fin q) (Fin T) ℝ) :
    Matrix (Fin (p + q)) (Fin T) ℝ :=
  (Matrix.fromRows A B).submatrix finSumFinEquiv.symm id

/-- Definitional expansion of `vertStack`. -/
theorem vertStack_def {p q T : ℕ} (A : Matrix (Fin p) (Fin T) ℝ) (B : Matrix (Fin q) (Fin T) ℝ) :
    vertStack A B = (Matrix.fromRows A B).submatrix finSumFinEquiv.symm id := by
  rfl

/-- Top-block entry lookup on `vertStack A B`. -/
theorem vertStack_finSumFinEquiv_inl {p q T : ℕ} (A : Matrix (Fin p) (Fin T) ℝ)
    (B : Matrix (Fin q) (Fin T) ℝ) (i : Fin p) (t : Fin T) :
    vertStack A B (finSumFinEquiv (Sum.inl i)) t = A i t := by
  simp [vertStack]

/-- Bottom-block entry lookup on `vertStack A B`. -/
theorem vertStack_finSumFinEquiv_inr {p q T : ℕ} (A : Matrix (Fin p) (Fin T) ℝ)
    (B : Matrix (Fin q) (Fin T) ℝ) (j : Fin q) (t : Fin T) :
    vertStack A B (finSumFinEquiv (Sum.inr j)) t = B j t := by
  simp [vertStack]

/-- Horizontal stack `[A  B]` of matrices `A ∈ ℝ^{n × p}` and `B ∈ ℝ^{n × q}` indexed on
`Fin (p + q)`. -/
def horizStack {n p q : ℕ} (A : Matrix (Fin n) (Fin p) ℝ)
    (B : Matrix (Fin n) (Fin q) ℝ) : Matrix (Fin n) (Fin (p + q)) ℝ :=
  (Matrix.fromCols A B).submatrix id finSumFinEquiv.symm

/-- Definitional expansion of `horizStack`. -/
theorem horizStack_def {n p q : ℕ} (A : Matrix (Fin n) (Fin p) ℝ)
    (B : Matrix (Fin n) (Fin q) ℝ) :
    horizStack A B = (Matrix.fromCols A B).submatrix id finSumFinEquiv.symm := by
  rfl

/-- Left `r × p` block of an `r × (p + q)` matrix `M`. -/
def leftBlock {r : ℕ} (p q : ℕ) (M : Matrix (Fin r) (Fin (p + q)) ℝ) :
    Matrix (Fin r) (Fin p) ℝ :=
  M.submatrix id (finSumFinEquiv ∘ Sum.inl)

/-- Definitional expansion of `leftBlock`. -/
theorem leftBlock_def {r : ℕ} (p q : ℕ) (M : Matrix (Fin r) (Fin (p + q)) ℝ) :
    leftBlock p q M = M.submatrix id (finSumFinEquiv ∘ Sum.inl) := by
  rfl

/-- Entrywise evaluation of `leftBlock`. -/
@[simp, grind =]
theorem leftBlock_apply {r p q : ℕ} (M : Matrix (Fin r) (Fin (p + q)) ℝ)
    (i : Fin r) (j : Fin p) :
    leftBlock p q M i j = M i (finSumFinEquiv (Sum.inl j)) := by
  rfl

/-- Right `r × q` block of an `r × (p + q)` matrix `M`. -/
def rightBlock {r : ℕ} (p q : ℕ) (M : Matrix (Fin r) (Fin (p + q)) ℝ) :
    Matrix (Fin r) (Fin q) ℝ :=
  M.submatrix id (finSumFinEquiv ∘ Sum.inr)

/-- Definitional expansion of `rightBlock`. -/
theorem rightBlock_def {r : ℕ} (p q : ℕ) (M : Matrix (Fin r) (Fin (p + q)) ℝ) :
    rightBlock p q M = M.submatrix id (finSumFinEquiv ∘ Sum.inr) := by
  rfl

/-- Entrywise evaluation of `rightBlock`. -/
@[simp, grind =]
theorem rightBlock_apply {r p q : ℕ} (M : Matrix (Fin r) (Fin (p + q)) ℝ)
    (i : Fin r) (j : Fin q) :
    rightBlock p q M i j = M i (finSumFinEquiv (Sum.inr j)) := by
  rfl

/-- Block matrix multiplication `[A₁  A₂] * [B₁; B₂] = A₁ * B₁ + A₂ * B₂`. -/
@[simp, grind =]
theorem horizStack_mul_vertStack {n p q T : ℕ} (A₁ : Matrix (Fin n) (Fin p) ℝ)
    (A₂ : Matrix (Fin n) (Fin q) ℝ) (B₁ : Matrix (Fin p) (Fin T) ℝ)
    (B₂ : Matrix (Fin q) (Fin T) ℝ) :
    horizStack A₁ A₂ * vertStack B₁ B₂ = A₁ * B₁ + A₂ * B₂ := by
  change (Matrix.fromCols A₁ A₂).submatrix id finSumFinEquiv.symm *
    (Matrix.fromRows B₁ B₂).submatrix finSumFinEquiv.symm id = _
  rw [Matrix.submatrix_mul_equiv (Matrix.fromCols A₁ A₂) (Matrix.fromRows B₁ B₂)
    id finSumFinEquiv.symm id, Matrix.fromCols_mul_fromRows]
  rfl

/-- Reassembling `leftBlock p q M` and `rightBlock p q M` via `horizStack` recovers `M`. -/
@[simp, grind =]
theorem horizStack_leftBlock_rightBlock {r p q : ℕ}
    (M : Matrix (Fin r) (Fin (p + q)) ℝ) :
    horizStack (leftBlock p q M) (rightBlock p q M) = M := by
  ext i j
  obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective j
  cases s <;> simp [horizStack, leftBlock, rightBlock]

/-- Left multiplication commutes with extracting `leftBlock`. -/
@[simp, grind =]
theorem leftBlock_mul {r s p q : ℕ} (Z : Matrix (Fin r) (Fin s) ℝ)
    (M : Matrix (Fin s) (Fin (p + q)) ℝ) :
    leftBlock p q (Z * M) = Z * leftBlock p q M := by
  ext i j; simp [leftBlock, Matrix.mul_apply]

/-- Left multiplication commutes with extracting `rightBlock`. -/
@[simp, grind =]
theorem rightBlock_mul {r s p q : ℕ} (Z : Matrix (Fin r) (Fin s) ℝ)
    (M : Matrix (Fin s) (Fin (p + q)) ℝ) :
    rightBlock p q (Z * M) = Z * rightBlock p q M := by
  ext i j; simp [rightBlock, Matrix.mul_apply]

/-- Extracting `leftBlock` from `horizStack A B` returns `A`. -/
@[simp, grind =]
theorem leftBlock_horizStack {n p q : ℕ} (A : Matrix (Fin n) (Fin p) ℝ)
    (B : Matrix (Fin n) (Fin q) ℝ) :
    leftBlock p q (horizStack A B) = A := by
  ext i j; simp [leftBlock, horizStack]

/-- Extracting `rightBlock` from `horizStack A B` returns `B`. -/
@[simp, grind =]
theorem rightBlock_horizStack {n p q : ℕ} (A : Matrix (Fin n) (Fin p) ℝ)
    (B : Matrix (Fin n) (Fin q) ℝ) :
    rightBlock p q (horizStack A B) = B := by
  ext i j; simp [rightBlock, horizStack]

private def sumBlockDiag {α₁ α₂ β₁ β₂ : Type*} (A : Matrix α₁ β₁ ℝ) (B : Matrix α₂ β₂ ℝ) :
    Matrix (α₁ ⊕ α₂) (β₁ ⊕ β₂) ℝ :=
  Matrix.fromBlocks A 0 0 B

private lemma sumBlockDiag_mul_fromRows {α₁ α₂ β₁ β₂ γ : Type*} [Fintype β₁] [Fintype β₂]
    (A : Matrix α₁ β₁ ℝ) (B : Matrix α₂ β₂ ℝ) (X : Matrix β₁ γ ℝ) (Y : Matrix β₂ γ ℝ) :
    sumBlockDiag A B * Matrix.fromRows X Y = Matrix.fromRows (A * X) (B * Y) := by
  ext r c
  rcases r with i | j <;> simp [sumBlockDiag, Matrix.mul_apply, Fintype.sum_sum_type]

private lemma sumBlockDiag_mul {α₁ α₂ β₁ β₂ γ₁ γ₂ : Type*} [Fintype β₁] [Fintype β₂]
    (A₁ : Matrix α₁ β₁ ℝ) (B₁ : Matrix α₂ β₂ ℝ) (A₂ : Matrix β₁ γ₁ ℝ) (B₂ : Matrix β₂ γ₂ ℝ) :
    sumBlockDiag A₁ B₁ * sumBlockDiag A₂ B₂ = sumBlockDiag (A₁ * A₂) (B₁ * B₂) := by
  ext r c
  rcases r with i | j <;> rcases c with k | l <;>
    simp [sumBlockDiag, Matrix.mul_apply, Fintype.sum_sum_type]

/-- Left-multiplying the top block of `vertStack A B` by an invertible matrix `P` preserves matrix
rank. -/
theorem rank_vertStack_mul_left_of_isUnit {p q S : ℕ} {P : Matrix (Fin p) (Fin p) ℝ}
    (hP : IsUnit P) (A : Matrix (Fin p) (Fin S) ℝ) (B : Matrix (Fin q) (Fin S) ℝ) :
    (vertStack (P * A) B).rank = (vertStack A B).rank := by
  have hPinv := (Matrix.isUnit_iff_isUnit_det _).mp hP
  have hblock : IsUnit (sumBlockDiag P (1 : Matrix (Fin q) (Fin q) ℝ)) :=
    ⟨⟨sumBlockDiag P 1, sumBlockDiag P⁻¹ 1,
      by rw [sumBlockDiag_mul, Matrix.mul_one, Matrix.mul_nonsing_inv _ hPinv]
         ext (_ | _) (_ | _) <;> simp [sumBlockDiag, Matrix.one_apply],
      by rw [sumBlockDiag_mul, Matrix.mul_one, Matrix.nonsing_inv_mul _ hPinv]
         ext (_ | _) (_ | _) <;> simp [sumBlockDiag, Matrix.one_apply]⟩, rfl⟩
  change ((Matrix.fromRows (P * A) B).submatrix finSumFinEquiv.symm (Equiv.refl (Fin S))).rank =
    ((Matrix.fromRows A B).submatrix finSumFinEquiv.symm (Equiv.refl (Fin S))).rank
  rw [Matrix.rank_submatrix, Matrix.rank_submatrix,
    show Matrix.fromRows (P * A) B = sumBlockDiag P 1 * Matrix.fromRows A B by
      rw [sumBlockDiag_mul_fromRows, Matrix.one_mul]]
  exact Matrix.rank_mul_eq_right_of_isUnit_det _ _ ((Matrix.isUnit_iff_isUnit_det _).mp hblock)

private lemma rank_vertStack_khatriRaoPow_eq_fromRows {n m T d : ℕ}
    (X₀ : Matrix (Fin n) (Fin T) ℝ) (U₀ : Matrix (Fin m) (Fin T) ℝ) :
    (vertStack (khatriRaoPow X₀ d) U₀).rank =
      (Matrix.fromRows (khatriRaoOrbit X₀ d) U₀).rank := by
  have h1 : Matrix.fromRows (khatriRaoPow X₀ d) U₀ = sumBlockDiag (dupMatrix d n)
      (1 : Matrix (Fin m) (Fin m) ℝ) * Matrix.fromRows (khatriRaoOrbit X₀ d) U₀ := by
    rw [sumBlockDiag_mul_fromRows, dupMatrix_mul_khatriRaoOrbit, Matrix.one_mul]
  have h2 : Matrix.fromRows (khatriRaoOrbit X₀ d) U₀ = sumBlockDiag (secMatrix d n)
      (1 : Matrix (Fin m) (Fin m) ℝ) * Matrix.fromRows (khatriRaoPow X₀ d) U₀ := by
    rw [sumBlockDiag_mul_fromRows, secMatrix_mul_khatriRaoPow, Matrix.one_mul]
  change ((Matrix.fromRows (khatriRaoPow X₀ d) U₀).submatrix finSumFinEquiv.symm
    (Equiv.refl (Fin T))).rank = _
  rw [Matrix.rank_submatrix]
  exact le_antisymm (h1 ▸ Matrix.rank_mul_le_right _ _) (h2 ▸ Matrix.rank_mul_le_right _ _)

/-- Deduplicating coordinate-permuted rows preserves the rank of `khatriRaoPow X₀ d`. -/
theorem rank_khatriRaoPow_eq_rank_khatriRaoOrbit {n T d : ℕ} (X₀ : Matrix (Fin n) (Fin T) ℝ) :
    (khatriRaoPow X₀ d).rank = (khatriRaoOrbit X₀ d).rank :=
  le_antisymm (by rw [← dupMatrix_mul_khatriRaoOrbit X₀]; exact Matrix.rank_mul_le_right _ _)
    (by rw [← secMatrix_mul_khatriRaoPow X₀]; exact Matrix.rank_mul_le_right _ _)

/-- For `1 ≤ d`, the rank of `khatriRaoPow X₀ d` equals the rank of `khatriRaoReduced X₀ hd`. -/
theorem rank_khatriRaoPow_eq_rank_khatriRaoReduced {n T : ℕ} (X₀ : Matrix (Fin n) (Fin T) ℝ)
    {d : ℕ} (hd : 1 ≤ d) :
    (khatriRaoPow X₀ d).rank = (khatriRaoReduced X₀ hd).rank := by
  rw [rank_khatriRaoPow_eq_rank_khatriRaoOrbit]
  change (khatriRaoOrbit X₀ d).rank =
    ((khatriRaoOrbit X₀ d).submatrix (sortedTupleEquivFin d n hd).symm (Equiv.refl (Fin T))).rank
  rw [Matrix.rank_submatrix]

/-- Because `khatriRaoPow X₀ d` has at most `almostSymmColDim d n` distinct rows, its rank never
exceeds `almostSymmColDim d n` when `1 ≤ d`. -/
theorem rank_khatriRaoPow_le_almostSymmColDim {n T : ℕ} (X₀ : Matrix (Fin n) (Fin T) ℝ)
    {d : ℕ} (hd : 1 ≤ d) :
    (khatriRaoPow X₀ d).rank ≤ almostSymmColDim d n := by
  rw [rank_khatriRaoPow_eq_rank_khatriRaoReduced X₀ hd]
  exact ((khatriRaoReduced X₀ hd).rank_le_card_height).trans_eq (Fintype.card_fin _)

/-- Upper bound `rank([khatriRaoPow X₀ d; U₀]) ≤ almostSymmColDim d n + m` for `1 ≤ d`. -/
theorem rank_vertStack_khatriRaoPow_le {n m T d : ℕ} (hd : 1 ≤ d)
    (X₀ : Matrix (Fin n) (Fin T) ℝ) (U₀ : Matrix (Fin m) (Fin T) ℝ) :
    (vertStack (khatriRaoPow X₀ d) U₀).rank ≤ almostSymmColDim d n + m := by
  rw [rank_vertStack_khatriRaoPow_eq_fromRows]
  exact ((Matrix.fromRows (khatriRaoOrbit X₀ d) U₀).rank_le_card_height).trans_eq
    (by rw [Fintype.card_sum, card_sortedTuple_eq_almostSymmColDim hd, Fintype.card_fin])

/-- Unfolded matrix relation `X₁ = A_{(k)} X̂₀` holds if and only if each column of `X₁` equals
`hpdsDrift 𝒜` evaluated at the corresponding column of `X₀`. -/
theorem lastModeMatricize_mul_khatriRaoPow_eq_iff_hpdsDrift {d n T : ℕ}
    (𝒜 : CubicOrderTensor (d + 1) n) (X₀ X₁ : Matrix (Fin n) (Fin T) ℝ) :
    X₁ = lastModeMatricize 𝒜 * khatriRaoPow X₀ d ↔
      ∀ t : Fin T, (fun i ↦ X₁ i t) = hpdsDrift 𝒜 (fun i ↦ X₀ i t) := by
  refine ⟨fun h t ↦ funext fun i ↦ ?_, fun h ↦ ?_⟩
  · rw [h, ← lastModeMatricize_mulVec_kroneckerVecPow 𝒜 (fun j ↦ X₀ j t)]
    simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]
  · ext i t
    rw [congr_fun (h t) i, ← lastModeMatricize_mulVec_kroneckerVecPow 𝒜 (fun j ↦ X₀ j t)]
    simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]

/-- Unified linear-algebraic uniqueness equivalence for identifying an almost-symmetric `(d + 1)`-th
order drift tensor `𝒜₀` and an `n × m` input matrix `B₀` from `Z = τ • (A_{(k)} X̂₀) + B₀ U₀`
when `1 ≤ d`, `1 ≤ n ∨ m = 0`, and `τ ≠ 0`. -/
theorem ausys_or_iosys_unique_iff {d n m S : ℕ} (hd : 1 ≤ d) (hnm : 1 ≤ n ∨ m = 0)
    {τ : ℝ} (hτ : τ ≠ 0) {𝒜₀ : CubicOrderTensor (d + 1) n} (h𝒜₀ : IsAlmostSymmetric 𝒜₀)
    {B₀ : Matrix (Fin n) (Fin m) ℝ} {X₀ : Matrix (Fin n) (Fin S) ℝ}
    {U₀ : Matrix (Fin m) (Fin S) ℝ} {Z : Matrix (Fin n) (Fin S) ℝ}
    (hdata : Z = τ • (lastModeMatricize 𝒜₀ * khatriRaoPow X₀ d) + B₀ * U₀) :
    (∀ (𝒜 : CubicOrderTensor (d + 1) n) (B : Matrix (Fin n) (Fin m) ℝ), IsAlmostSymmetric 𝒜 →
        τ • (lastModeMatricize 𝒜 * khatriRaoPow X₀ d) + B * U₀ = Z → 𝒜 = 𝒜₀ ∧ B = B₀) ↔
      (vertStack (khatriRaoPow X₀ d) U₀).rank = almostSymmColDim d n + m := by
  rw [rank_vertStack_khatriRaoPow_eq_fromRows]
  refine ⟨fun huniq ↦ ?_, fun hrank 𝒜 B h𝒜 hmul ↦ ?_⟩
  · cases n with
    | zero =>
      have hm0 : m = 0 := by rcases hnm with hn | rfl <;> [omega; rfl]
      subst hm0
      let M0 : Matrix (SortedTuple d 0 ⊕ Fin 0) (Fin S) ℝ :=
        Matrix.fromRows (khatriRaoOrbit X₀ d) U₀
      have hcard0 : Fintype.card (SortedTuple d 0 ⊕ Fin 0) = almostSymmColDim d 0 + 0 := by
        rw [Fintype.card_sum, card_sortedTuple_eq_almostSymmColDim hd, Fintype.card_fin]
      have hle := (Matrix.rank_le_card_height M0).trans_eq hcard0
      have hdim0 : almostSymmColDim d 0 = 0 := by
        rw [almostSymmColDim_eq_choose hd, zero_add]
        exact Nat.choose_eq_zero_of_lt (by omega)
      change M0.rank = almostSymmColDim d 0 + 0
      rw [hdim0, add_zero] at hle ⊢
      omega
    | succ n' =>
      let M_orb : Matrix (SortedTuple d (n' + 1) ⊕ Fin m) (Fin S) ℝ :=
        Matrix.fromRows (khatriRaoOrbit X₀ d) U₀
      have hcard : Fintype.card (SortedTuple d (n' + 1) ⊕ Fin m) =
          almostSymmColDim d (n' + 1) + m := by
        rw [Fintype.card_sum, card_sortedTuple_eq_almostSymmColDim hd, Fintype.card_fin]
      by_contra hne
      have hni : ¬ Function.Injective M_orb.vecMul := fun hi ↦
        hne (((Matrix.rank_eq_card_iff_vecMul_injective M_orb).mpr hi).trans hcard)
      have hker : ∃ v : SortedTuple d (n' + 1) ⊕ Fin m → ℝ, v ≠ 0 ∧ v ᵥ* M_orb = 0 := by
        by_contra hall
        push Not at hall
        refine hni fun v₁ v₂ hv ↦ sub_eq_zero.mp ?_
        by_contra hsub
        exact hall (v₁ - v₂) hsub (by dsimp only at hv; rw [Matrix.sub_vecMul, hv, sub_self])
      obtain ⟨v, hv_ne, hv_ker⟩ := hker
      let ΔL : Matrix (Fin (n' + 1)) (SortedTuple d (n' + 1)) ℝ :=
        Matrix.of fun i s ↦ if i = 0 then v (Sum.inl s) else 0
      let ΔR := (τ⁻¹ • ΔL) * orbitMultInv d (n' + 1)
      let ΔM := ΔR * (dupMatrix d (n' + 1))ᵀ
      let ΔB : Matrix (Fin (n' + 1)) (Fin m) ℝ :=
        Matrix.of fun i j ↦ if i = 0 then v (Sum.inr j) else 0
      have hΔ_symm : IsAlmostSymmetric ((lastModeMatricizeEquiv d (n' + 1)).symm ΔM) :=
        (isAlmostSymmetric_lastModeMatricizeEquiv_symm_iff ΔM).mpr
          (isAlmostSymmMatrix_mul_dupMatrix_transpose ΔR)
      have hτΔ : τ • ΔM = ΔL * orbitMultInv d (n' + 1) * (dupMatrix d (n' + 1))ᵀ := by
        dsimp only [ΔM, ΔR]
        rw [Matrix.smul_mul, Matrix.smul_mul, smul_smul, mul_inv_cancel₀ hτ, one_smul,
          Matrix.mul_assoc]
      have hΔ_eq : τ • (ΔM * khatriRaoPow X₀ d) + ΔB * U₀ = 0 := by
        rw [← Matrix.smul_mul, hτΔ, ← dupMatrix_mul_khatriRaoOrbit X₀]
        calc ΔL * orbitMultInv d (n' + 1) * (dupMatrix d (n' + 1))ᵀ *
              (dupMatrix d (n' + 1) * khatriRaoOrbit X₀ d) + ΔB * U₀
            = ΔL * (orbitMultInv d (n' + 1) * ((dupMatrix d (n' + 1))ᵀ * dupMatrix d (n' + 1))) *
                khatriRaoOrbit X₀ d + ΔB * U₀ := by simp only [Matrix.mul_assoc]
          _ = ΔL * khatriRaoOrbit X₀ d + ΔB * U₀ := by rw [inv_mul_dupMatrix_gram, Matrix.mul_one]
          _ = 0 := by
              ext i t
              by_cases hi : i = 0
              · subst hi
                have hv := congr_fun hv_ker t
                simp only [Matrix.vecMul, dotProduct, M_orb, Fintype.sum_sum_type,
                  Matrix.fromRows_apply_inl, Matrix.fromRows_apply_inr, Pi.zero_apply] at hv
                simpa [Matrix.add_apply, Matrix.mul_apply, ΔL, ΔB] using hv
              · simp [Matrix.add_apply, Matrix.mul_apply, ΔL, ΔB, hi]
      have h𝒜sum : lastModeMatricize (𝒜₀ + (lastModeMatricizeEquiv d (n' + 1)).symm ΔM) =
          lastModeMatricize 𝒜₀ + ΔM := by
        rw [← lastModeMatricizeEquiv_apply, map_add, LinearEquiv.apply_symm_apply,
          lastModeMatricizeEquiv_apply]
      have hmul : τ • (lastModeMatricize (𝒜₀ + (lastModeMatricizeEquiv d (n' + 1)).symm ΔM) *
          khatriRaoPow X₀ d) + (B₀ + ΔB) * U₀ = Z := by
        rw [h𝒜sum, Matrix.add_mul, smul_add, Matrix.add_mul, add_add_add_comm, hΔ_eq, add_zero,
          hdata]
      have hsum_symm : IsAlmostSymmetric (𝒜₀ + (lastModeMatricizeEquiv d (n' + 1)).symm ΔM) := by
        rw [isAlmostSymmetric_def] at h𝒜₀ hΔ_symm ⊢
        intro σ idx i
        simp [h𝒜₀ σ idx i, hΔ_symm σ idx i]
      obtain ⟨h𝒜eq, hBeq⟩ := huniq _ (B₀ + ΔB) hsum_symm hmul
      have hΔM0 : ΔM = 0 := by
        have h0 : (lastModeMatricizeEquiv d (n' + 1)).symm ΔM = 0 := add_eq_left.mp h𝒜eq
        rw [← LinearEquiv.apply_symm_apply (lastModeMatricizeEquiv d (n' + 1)) ΔM]
        exact (congr_arg (lastModeMatricizeEquiv d (n' + 1)) h0).trans (map_zero _)
      have hΔB0 : ΔB = 0 := add_eq_left.mp hBeq
      refine hv_ne (funext fun x ↦ ?_)
      rcases x with s | j
      · have h1 : (ΔM * (secMatrix d (n' + 1))ᵀ *
            ((dupMatrix d (n' + 1))ᵀ * dupMatrix d (n' + 1))) 0 s = 0 := by
          rw [hΔM0, Matrix.zero_mul, Matrix.zero_mul]; rfl
        have h2 : ΔM * (secMatrix d (n' + 1))ᵀ * ((dupMatrix d (n' + 1))ᵀ * dupMatrix d (n' + 1)) =
            τ⁻¹ • ΔL := by
          calc ΔM * (secMatrix d (n' + 1))ᵀ * ((dupMatrix d (n' + 1))ᵀ * dupMatrix d (n' + 1))
              = ΔR * (secMatrix d (n' + 1) * dupMatrix d (n' + 1))ᵀ *
                  ((dupMatrix d (n' + 1))ᵀ * dupMatrix d (n' + 1)) := by
                simp only [ΔM, Matrix.transpose_mul, Matrix.mul_assoc]
            _ = (τ⁻¹ • ΔL) * (orbitMultInv d (n' + 1) *
                  ((dupMatrix d (n' + 1))ᵀ * dupMatrix d (n' + 1))) := by
                rw [secMatrix_mul_dupMatrix, Matrix.transpose_one, Matrix.mul_one, Matrix.mul_assoc]
            _ = τ⁻¹ • ΔL := by rw [inv_mul_dupMatrix_gram, Matrix.mul_one]
        rw [h2] at h1
        exact (mul_eq_zero.mp (by simpa [ΔL] using h1)).resolve_left (inv_ne_zero hτ)
      · exact by simpa [ΔB] using congr_fun (congr_fun hΔB0 0) j
  · let M_orb : Matrix (SortedTuple d n ⊕ Fin m) (Fin S) ℝ :=
      Matrix.fromRows (khatriRaoOrbit X₀ d) U₀
    have hcard : Fintype.card (SortedTuple d n ⊕ Fin m) = almostSymmColDim d n + m := by
      rw [Fintype.card_sum, card_sortedTuple_eq_almostSymmColDim hd, Fintype.card_fin]
    have hinj := (Matrix.rank_eq_card_iff_vecMul_injective M_orb).mp (hrank.trans hcard.symm)
    let M₁ := lastModeMatricize 𝒜
    let M₀ := lastModeMatricize 𝒜₀
    let R₁ := M₁ * (secMatrix d n)ᵀ
    let R₀ := M₀ * (secMatrix d n)ᵀ
    have hfac₁ : M₁ = R₁ * (dupMatrix d n)ᵀ := (isAlmostSymmMatrix_iff_factor M₁).mp
      ((isAlmostSymmMatrix_lastModeMatricize_iff 𝒜).mpr h𝒜)
    have hfac₀ : M₀ = R₀ * (dupMatrix d n)ᵀ := (isAlmostSymmMatrix_iff_factor M₀).mp
      ((isAlmostSymmMatrix_lastModeMatricize_iff 𝒜₀).mpr h𝒜₀)
    let G := (dupMatrix d n)ᵀ * dupMatrix d n
    let L := Matrix.fromCols (τ • ((R₁ - R₀) * G)) (B - B₀)
    have hLM : L * M_orb = 0 := by
      rw [Matrix.fromCols_mul_fromRows]
      have htop : τ • ((R₁ - R₀) * G) * khatriRaoOrbit X₀ d =
          τ • ((M₁ - M₀) * khatriRaoPow X₀ d) := by
        rw [Matrix.smul_mul]
        congr 1
        calc (R₁ - R₀) * G * khatriRaoOrbit X₀ d
            = (R₁ * (dupMatrix d n)ᵀ - R₀ * (dupMatrix d n)ᵀ) *
                (dupMatrix d n * khatriRaoOrbit X₀ d) := by
              simp [G, Matrix.sub_mul, Matrix.mul_assoc]
          _ = (M₁ - M₀) * khatriRaoPow X₀ d := by
              rw [← hfac₁, ← hfac₀, dupMatrix_mul_khatriRaoOrbit]
      rw [htop, Matrix.sub_mul, smul_sub, Matrix.sub_mul]
      calc τ • (M₁ * khatriRaoPow X₀ d) - τ • (M₀ * khatriRaoPow X₀ d) + (B * U₀ - B₀ * U₀)
          = (τ • (M₁ * khatriRaoPow X₀ d) + B * U₀) -
              (τ • (M₀ * khatriRaoPow X₀ d) + B₀ * U₀) := by abel
        _ = 0 := by rw [hmul, ← hdata, sub_self]
    have hL0 : L = 0 := by
      ext i x
      refine congr_fun (hinj ?_) x
      ext t
      simpa [Matrix.vecMul, dotProduct, Matrix.mul_apply] using congr_fun (congr_fun hLM i) t
    have hRG0 : (R₁ - R₀) * G = 0 := by
      ext i s
      have hs := congr_fun (congr_fun hL0 i) (Sum.inl s)
      simp only [L, Matrix.fromCols_apply_inl, Matrix.smul_apply, smul_eq_mul,
        Matrix.zero_apply] at hs
      exact (mul_eq_zero.mp hs).resolve_left hτ
    have hReq : R₁ = R₀ := sub_eq_zero.mp <| by
      calc R₁ - R₀ = ((R₁ - R₀) * G) * orbitMultInv d n := by
            rw [Matrix.mul_assoc, dupMatrix_gram_mul_inv, Matrix.mul_one]
        _ = 0 := by rw [hRG0, Matrix.zero_mul]
    have hMeq : lastModeMatricize 𝒜 = lastModeMatricize 𝒜₀ := by
      calc M₁ = R₁ * (dupMatrix d n)ᵀ := hfac₁
        _ = R₀ * (dupMatrix d n)ᵀ := by rw [hReq]
        _ = M₀ := hfac₀.symm
    have hMeq' : lastModeMatricizeEquiv d n 𝒜 = lastModeMatricizeEquiv d n 𝒜₀ := by
      simpa only [lastModeMatricizeEquiv_apply] using hMeq
    exact ⟨(lastModeMatricizeEquiv d n).injective hMeq',
      sub_eq_zero.mp <| by ext i j; exact congr_fun (congr_fun hL0 i) (Sum.inr j)⟩

/-- Necessary and sufficient rank condition for unique identification of an almost-symmetric
autonomous `(d + 1)`-th order HPDS tensor `𝒜₀` from sampled state data `(X₀, X₁)` (`1 ≤ d`):
`𝒜₀` is the unique almost-symmetric tensor satisfying `A_{(k)} X̂₀ = X₁` if and only if
`(khatriRaoPow X₀ d).rank = almostSymmColDim d n`. -/
theorem prop_3_1_ausysid {d n T : ℕ} (hd : 1 ≤ d)
    {𝒜₀ : CubicOrderTensor (d + 1) n} (h𝒜₀ : IsAlmostSymmetric 𝒜₀)
    {X₀ X₁ : Matrix (Fin n) (Fin T) ℝ}
    (hdata : X₁ = lastModeMatricize 𝒜₀ * khatriRaoPow X₀ d) :
    (∀ 𝒜 : CubicOrderTensor (d + 1) n,
        IsAlmostSymmetric 𝒜 → lastModeMatricize 𝒜 * khatriRaoPow X₀ d = X₁ → 𝒜 = 𝒜₀) ↔
      (khatriRaoPow X₀ d).rank = almostSymmColDim d n := by
  let U₀ : Matrix (Fin 0) (Fin T) ℝ := 0
  let B₀ : Matrix (Fin n) (Fin 0) ℝ := 0
  have h := ausys_or_iosys_unique_iff hd (Or.inr rfl) one_ne_zero h𝒜₀
    (show X₁ = (1 : ℝ) • (lastModeMatricize 𝒜₀ * khatriRaoPow X₀ d) + B₀ * U₀ by simp [hdata])
  have hsub : Matrix.fromRows (khatriRaoOrbit X₀ d) U₀ =
      (khatriRaoOrbit X₀ d).submatrix
        (Equiv.sumEmpty (SortedTuple d n) (Fin 0)) (Equiv.refl (Fin T)) := by
    ext r t
    rcases r with _ | j
    · rfl
    · exact j.elim0
  have hrank : (vertStack (khatriRaoPow X₀ d) U₀).rank = (khatriRaoPow X₀ d).rank := by
    rw [rank_vertStack_khatriRaoPow_eq_fromRows, rank_khatriRaoPow_eq_rank_khatriRaoOrbit, hsub,
      Matrix.rank_submatrix]
  rw [hrank, add_zero] at h
  exact ⟨fun hu ↦ h.mp fun 𝒜 _ h𝒜 hm ↦ ⟨hu 𝒜 h𝒜 (by simpa using hm), Subsingleton.elim _ _⟩,
    fun hr 𝒜 h𝒜 hm ↦ (h.mpr hr 𝒜 B₀ h𝒜 (by simpa using hm)).1⟩

/-- Every 2nd-order cubical tensor (`d = 1`, linear autonomous system) is vacuously almost
symmetric. -/
theorem isAlmostSymmetric_one {n : ℕ} (𝒜 : CubicOrderTensor 2 n) : IsAlmostSymmetric 𝒜 := by
  rw [isAlmostSymmetric_def]
  intro σ idx i
  rw [Subsingleton.elim σ 1]
  rfl

/-- For `d = 1`, `khatriRaoPow X₀ 1` coincides with `X₀` up to the index cast `n ^ 1 = n`. -/
theorem khatriRaoPow_one_eq_submatrix {n T : ℕ} (X₀ : Matrix (Fin n) (Fin T) ℝ) :
    khatriRaoPow X₀ 1 = X₀.submatrix (finCongr (Nat.pow_one n)) id := by
  ext u t
  obtain ⟨idx, rfl⟩ := (cubicPsiEquiv 1 n).surjective u
  rw [khatriRaoPow_apply, kroneckerVecPow_cubicPsiEquiv, Fin.prod_univ_one]
  congr 1
  exact Fin.ext (by simp [val_cubicPsiEquiv])

/-- For `d = 1`, `(khatriRaoPow X₀ 1).rank = X₀.rank`. -/
@[simp, grind =]
theorem rank_khatriRaoPow_one {n T : ℕ} (X₀ : Matrix (Fin n) (Fin T) ℝ) :
    (khatriRaoPow X₀ 1).rank = X₀.rank := by
  rw [khatriRaoPow_one_eq_submatrix]
  change (X₀.submatrix (finCongr (Nat.pow_one n)) (Equiv.refl (Fin T))).rank = X₀.rank
  rw [Matrix.rank_submatrix]

/-- Linear (`k = 2`, `d = 1`) specialization of autonomous HPDS identifiability: `𝒜₀` is uniquely
determined by `X₁ = A_{(2)} X̂₀` if and only if `X₀` has full row rank `n`. -/
theorem prop_3_1_linear_willems {n T : ℕ} {𝒜₀ : CubicOrderTensor 2 n}
    {X₀ X₁ : Matrix (Fin n) (Fin T) ℝ}
    (hdata : X₁ = lastModeMatricize 𝒜₀ * khatriRaoPow X₀ 1) :
    (∀ 𝒜 : CubicOrderTensor 2 n, lastModeMatricize 𝒜 * khatriRaoPow X₀ 1 = X₁ → 𝒜 = 𝒜₀) ↔
      X₀.rank = n := by
  have h := prop_3_1_ausysid (d := 1) le_rfl (isAlmostSymmetric_one 𝒜₀) hdata
  rw [rank_khatriRaoPow_one, almostSymmColDim_one] at h
  exact ⟨fun hall ↦ h.mp fun 𝒜 _ hm ↦ hall 𝒜 hm,
    fun hrank 𝒜 hm ↦ h.mpr hrank 𝒜 (isAlmostSymmetric_one 𝒜) hm⟩

/-! ### 3. Compact-SVD Moore–Penrose calculus and autonomous SVD reconstruction -/

/-- Moore–Penrose pseudoinverse of a diagonal matrix with strictly positive diagonal entries. -/
theorem pinv_diagonal_of_pos {r : ℕ} {σ : Fin r → ℝ} (hpos : ∀ i, 0 < σ i) :
    (Matrix.diagonal σ).pinv = Matrix.diagonal fun i ↦ (σ i)⁻¹ := by
  have h1 : Matrix.diagonal σ * Matrix.diagonal (fun i ↦ (σ i)⁻¹) = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    convert Matrix.diagonal_one (n := Fin r) (α := ℝ) with i
    exact mul_inv_cancel₀ (hpos i).ne'
  have h2 : Matrix.diagonal (fun i ↦ (σ i)⁻¹) * Matrix.diagonal σ = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    convert Matrix.diagonal_one (n := Fin r) (α := ℝ) with i
    exact inv_mul_cancel₀ (hpos i).ne'
  exact Matrix.pinv_eq_iff_isMoorePenroseInverse.mpr ⟨by rw [h1, Matrix.one_mul],
    by rw [h2, Matrix.one_mul], by rw [h1]; exact Matrix.isHermitian_one,
    by rw [h2]; exact Matrix.isHermitian_one⟩

/-- For any real unitary reduced SVD `A = U₀ * diag(σ₀) * V₀ᵀ`, the Moore–Penrose pseudoinverse
of `A` equals `V₀ * (diag σ₀).pinv * U₀ᵀ`. -/
theorem pinv_eq_of_isUnitaryReducedSVD {m n r : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} {U₀ : Matrix (Fin m) (Fin r) ℝ}
    {σ₀ : Fin r → ℝ} {V₀ : Matrix (Fin n) (Fin r) ℝ}
    (hSVD : Matrix.IsUnitaryReducedSVD A U₀ σ₀ V₀) :
    A.pinv = V₀ * (Matrix.diagonal σ₀).pinv * U₀ᵀ := by
  obtain ⟨hU, hV, hpos, _, hA⟩ := (Matrix.isUnitaryReducedSVD_def A U₀ σ₀ V₀).mp hSVD
  have hUU : U₀ᵀ * U₀ = 1 := by simpa using Matrix.isUnitaryCols_iff.mp hU
  have hVV : V₀ᵀ * V₀ = 1 := by simpa using Matrix.isUnitaryCols_iff.mp hV
  have hA' : A = U₀ * Matrix.diagonal σ₀ * V₀ᵀ := by simpa using hA
  have hD := pinv_diagonal_of_pos hpos
  have hDD₁ : Matrix.diagonal σ₀ * (Matrix.diagonal σ₀).pinv = 1 := by
    rw [hD, Matrix.diagonal_mul_diagonal]
    convert Matrix.diagonal_one (n := Fin r) (α := ℝ) with i
    exact mul_inv_cancel₀ (hpos i).ne'
  have hDD₂ : (Matrix.diagonal σ₀).pinv * Matrix.diagonal σ₀ = 1 := by
    rw [hD, Matrix.diagonal_mul_diagonal]
    convert Matrix.diagonal_one (n := Fin r) (α := ℝ) with i
    exact inv_mul_cancel₀ (hpos i).ne'
  let G := V₀ * (Matrix.diagonal σ₀).pinv * U₀ᵀ
  have hAG : A * G = U₀ * U₀ᵀ := by
    calc A * G = U₀ * (Matrix.diagonal σ₀ * (V₀ᵀ * V₀) * (Matrix.diagonal σ₀).pinv) * U₀ᵀ := by
          rw [hA']; simp only [G, Matrix.mul_assoc]
      _ = U₀ * U₀ᵀ := by rw [hVV, Matrix.mul_one, hDD₁, Matrix.mul_one]
  have hGA : G * A = V₀ * V₀ᵀ := by
    calc G * A = V₀ * ((Matrix.diagonal σ₀).pinv * (U₀ᵀ * U₀) * Matrix.diagonal σ₀) * V₀ᵀ := by
          rw [hA']; simp only [G, Matrix.mul_assoc]
      _ = V₀ * V₀ᵀ := by rw [hUU, Matrix.mul_one, hDD₂, Matrix.mul_one]
  refine Matrix.pinv_eq_iff_isMoorePenroseInverse.mpr ⟨?_, ?_, ?_, ?_⟩
  · calc A * G * A = U₀ * (U₀ᵀ * U₀) * Matrix.diagonal σ₀ * V₀ᵀ := by
          rw [hAG, hA']; simp only [Matrix.mul_assoc]
      _ = A := by rw [hUU, Matrix.mul_one, ← hA']
  · calc G * A * G = V₀ * (V₀ᵀ * V₀) * (Matrix.diagonal σ₀).pinv * U₀ᵀ := by
          rw [hGA]; simp only [G, Matrix.mul_assoc]
      _ = G := by rw [hVV, Matrix.mul_one]
  · rw [hAG, Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.transpose_mul, Matrix.transpose_transpose]
  · rw [hGA, Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.transpose_mul, Matrix.transpose_transpose]

/-- In any unitary reduced SVD `A = U₀ * diag(σ₀) * V₀ᵀ`, the left singular factor satisfies
`U₀ = A * V₀ * diag(σ₀⁻¹)`. -/
theorem leftFactor_eq_of_isUnitaryReducedSVD {m n r : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} {U₀ : Matrix (Fin m) (Fin r) ℝ}
    {σ₀ : Fin r → ℝ} {V₀ : Matrix (Fin n) (Fin r) ℝ}
    (hSVD : Matrix.IsUnitaryReducedSVD A U₀ σ₀ V₀) :
    U₀ = A * V₀ * Matrix.diagonal (fun i ↦ (σ₀ i)⁻¹) := by
  obtain ⟨_, hV, hpos, _, hA⟩ := (Matrix.isUnitaryReducedSVD_def A U₀ σ₀ V₀).mp hSVD
  have hVV : V₀ᵀ * V₀ = 1 := by simpa using Matrix.isUnitaryCols_iff.mp hV
  have hA' : A = U₀ * Matrix.diagonal σ₀ * V₀ᵀ := by simpa using hA
  have hDD : Matrix.diagonal σ₀ * Matrix.diagonal (fun i ↦ (σ₀ i)⁻¹) = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    convert Matrix.diagonal_one (n := Fin r) (α := ℝ) with i
    exact mul_inv_cancel₀ (hpos i).ne'
  calc U₀ = U₀ * (Matrix.diagonal σ₀ * Matrix.diagonal (fun i ↦ (σ₀ i)⁻¹)) := by
        rw [hDD, Matrix.mul_one]
    _ = U₀ * Matrix.diagonal σ₀ * (V₀ᵀ * V₀) * Matrix.diagonal (fun i ↦ (σ₀ i)⁻¹) := by
        rw [hVV, Matrix.mul_one, Matrix.mul_assoc]
    _ = A * V₀ * Matrix.diagonal (fun i ↦ (σ₀ i)⁻¹) := by
        rw [hA']; simp only [Matrix.mul_assoc]

/-- Duplicate rows `p` and `q` of `A` force identical rows `U₀ p = U₀ q` in any unitary reduced
SVD of `A`. -/
theorem leftFactor_row_eq_of_row_eq {m n r : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} {U₀ : Matrix (Fin m) (Fin r) ℝ}
    {σ₀ : Fin r → ℝ} {V₀ : Matrix (Fin n) (Fin r) ℝ}
    (hSVD : Matrix.IsUnitaryReducedSVD A U₀ σ₀ V₀)
    {p q : Fin m} (hpq : ∀ j : Fin n, A p j = A q j) :
    U₀ p = U₀ q := by
  have hU := leftFactor_eq_of_isUnitaryReducedSVD hSVD
  funext k
  have hEq : (A * (V₀ * Matrix.diagonal (fun i ↦ (σ₀ i)⁻¹))) p k =
      (A * (V₀ * Matrix.diagonal (fun i ↦ (σ₀ i)⁻¹))) q k := by
    simp only [Matrix.mul_apply, hpq]
  simpa only [← Matrix.mul_assoc, ← hU] using hEq

/-- In any compact SVD `khatriRaoPow X₀ d = U₀ * diag(σ₀) * V₀ᵀ`, rows of `U₀` indexed by
coordinate-permuted multi-indices `idx ∘ σ` and `idx` are equal. -/
theorem unitaryReducedSVD_khatriRaoPow_row_perm_eq {d n T r : ℕ}
    {X₀ : Matrix (Fin n) (Fin T) ℝ} {U₀ : Matrix (Fin (n ^ d)) (Fin r) ℝ}
    {σ₀ : Fin r → ℝ} {V₀ : Matrix (Fin T) (Fin r) ℝ}
    (hSVD : Matrix.IsUnitaryReducedSVD (khatriRaoPow X₀ d) U₀ σ₀ V₀)
    (σ : Equiv.Perm (Fin d)) (idx : Fin d → Fin n) :
    U₀ (cubicPsiEquiv d n (idx ∘ σ)) = U₀ (cubicPsiEquiv d n idx) :=
  leftFactor_row_eq_of_row_eq hSVD (khatriRaoPow_cubicPsiEquiv_comp_perm X₀ d idx σ)

/-- For any compact SVD `(U₀, σ₀, V₀)` of `khatriRaoPow X₀ d` and any matrix `X₁`, the SVD
estimator `X₁ * V₀ * (diag σ₀).pinv * U₀ᵀ` automatically satisfies `IsAlmostSymmMatrix`. -/
theorem isAlmostSymmMatrix_svdReconstruct {d n T r : ℕ}
    {X₀ : Matrix (Fin n) (Fin T) ℝ} (X₁ : Matrix (Fin n) (Fin T) ℝ)
    {U₀ : Matrix (Fin (n ^ d)) (Fin r) ℝ} {σ₀ : Fin r → ℝ} {V₀ : Matrix (Fin T) (Fin r) ℝ}
    (hSVD : Matrix.IsUnitaryReducedSVD (khatriRaoPow X₀ d) U₀ σ₀ V₀) :
    IsAlmostSymmMatrix (X₁ * V₀ * (Matrix.diagonal σ₀).pinv * U₀ᵀ) := by
  intro σ idx i
  have hrow := unitaryReducedSVD_khatriRaoPow_row_perm_eq hSVD σ idx
  rw [Matrix.mul_apply, Matrix.mul_apply]
  exact Finset.sum_congr rfl fun k _ ↦ by simp only [Matrix.transpose_apply, congr_fun hrow k]

/-- Compact-SVD autonomous HPDS reconstruction: when `(khatriRaoPow X₀ d).rank` equals
`almostSymmColDim d n` (`1 ≤ d`) and `khatriRaoPow X₀ d = U₀ * diag(σ₀) * V₀ᵀ` is a unitary
reduced SVD, `U₀` inherits coordinate-permutation row symmetry and `X₁ * V₀ * (diag σ₀).pinv * U₀ᵀ`
exactly recovers `lastModeMatricize 𝒜₀` and `𝒜₀`. -/
theorem prop_3_2_auconstruct {d n T r : ℕ} (hd : 1 ≤ d)
    {𝒜₀ : CubicOrderTensor (d + 1) n} (h𝒜₀ : IsAlmostSymmetric 𝒜₀)
    {X₀ X₁ : Matrix (Fin n) (Fin T) ℝ}
    (hdata : X₁ = lastModeMatricize 𝒜₀ * khatriRaoPow X₀ d)
    (hrank : (khatriRaoPow X₀ d).rank = almostSymmColDim d n)
    {U₀ : Matrix (Fin (n ^ d)) (Fin r) ℝ} {σ₀ : Fin r → ℝ} {V₀ : Matrix (Fin T) (Fin r) ℝ}
    (hSVD : Matrix.IsUnitaryReducedSVD (khatriRaoPow X₀ d) U₀ σ₀ V₀) :
    (∀ (σ : Equiv.Perm (Fin d)) (idx : Fin d → Fin n),
        U₀ (cubicPsiEquiv d n (idx ∘ σ)) = U₀ (cubicPsiEquiv d n idx)) ∧
      IsAlmostSymmetric
        ((lastModeMatricizeEquiv d n).symm (X₁ * V₀ * (Matrix.diagonal σ₀).pinv * U₀ᵀ)) ∧
      X₁ * V₀ * (Matrix.diagonal σ₀).pinv * U₀ᵀ = lastModeMatricize 𝒜₀ ∧
      (lastModeMatricizeEquiv d n).symm (X₁ * V₀ * (Matrix.diagonal σ₀).pinv * U₀ᵀ) = 𝒜₀ := by
  let M := X₁ * V₀ * (Matrix.diagonal σ₀).pinv * U₀ᵀ
  have hTsymm : IsAlmostSymmetric ((lastModeMatricizeEquiv d n).symm M) :=
    (isAlmostSymmetric_lastModeMatricizeEquiv_symm_iff M).mpr
      (isAlmostSymmMatrix_svdReconstruct X₁ hSVD)
  have hM_eq : M = X₁ * (khatriRaoPow X₀ d).pinv := by
    dsimp only [M]
    rw [pinv_eq_of_isUnitaryReducedSVD hSVD]
    simp only [Matrix.mul_assoc]
  have hM_data : lastModeMatricize ((lastModeMatricizeEquiv d n).symm M) * khatriRaoPow X₀ d =
      X₁ := by
    rw [← lastModeMatricizeEquiv_apply, LinearEquiv.apply_symm_apply, hM_eq, hdata,
      Matrix.mul_assoc, Matrix.mul_assoc,
      ← Matrix.mul_assoc (khatriRaoPow X₀ d) _ (khatriRaoPow X₀ d), Matrix.mul_pinv_mul_self]
  have hrec := (prop_3_1_ausysid hd h𝒜₀ hdata).mpr hrank _ hTsymm hM_data
  have hmat : M = lastModeMatricize 𝒜₀ := by
    have h1 := congr_arg (lastModeMatricizeEquiv d n) hrec
    rwa [LinearEquiv.apply_symm_apply, lastModeMatricizeEquiv_apply] at h1
  exact ⟨unitaryReducedSVD_khatriRaoPow_row_perm_eq hSVD, hTsymm, hmat, hrec⟩

end Papers.arxiv_2503_17774
