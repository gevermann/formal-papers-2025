module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: François Arnault, Philippe Gaborit, Wouter
   Rozendaal, Nicolas Saussay, Gilles Zémor, "Upper Bounds on the Minimum Distance of Structured
   LDPC Codes", arXiv:2501.19125, https://arxiv.org/abs/2501.19125. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
François Arnault, Philippe Gaborit, Wouter Rozendaal, Nicolas Saussay, and Gilles Zémor,
"Upper Bounds on the Minimum Distance of Structured LDPC Codes", arXiv:2501.19125 (v1),
https://arxiv.org/abs/2501.19125. Original paper copyright (c) 2025 the author(s),
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See Papers/arxiv_2501_19125/README.md.
-/

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Paths
public import Mathlib.Data.Sym.Sym2
public import TauCeti.InformationTheory.Coding.Matrix
public import TauCeti.InformationTheory.Coding.MinimumDistance.Basic
public import TauCeti.InformationTheory.Hamming

import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.Rank
import PaperLib.InformationTheory.Coding.SingletonBound
import TauCeti.InformationTheory.Coding.Elementary.Basic

/-!
# Structured LDPC Codes, Circular Distance, and Quasi-Collisions

This module formalizes the parity-check matrix model, existence characterization, Tanner graph
structure, circular coordinate distance, and initial codeword-weight strategy for binary
structured LDPC codes with parity-check matrix $\mathbf{H} = [\mathbf{C} \mid \mathbf{M}]$.

## Main declarations

* `circulantTwoMatrix`: the $m \times m$ binary circulant matrix $\mathbf{C}$ whose $j$-th column
  has ones in rows $j$ and $j + 1 \pmod m$.
* `parityCheckMatrix` and `structuredLDPCCode`: the $m \times n$ parity-check matrix
  $[\mathbf{C} \mid \mathbf{M}]$ and its binary linear code `TauCeti.LinearCode (ZMod 2) (Fin n)`.
* `IsStructuredLDPCMatrix` and `IsStructuredLDPCCode`: constant column weight $r \ge 3$ and
  nonzero rows for $\mathbf{M}$ ($m > 0$), corresponding to the $(n, m, r)$-structured LDPC
  ensemble.
* `existence_condition_iff` and `exists_structuredLDPCCode_iff`: existence of an
  $(n, m, r)$-structured LDPC matrix and code holds iff $r \ge 3$, $m \ge r$, and $(n - m) r \ge m$.
* `tannerGraph`: bipartite Tanner graph characterization with check degrees $\ge 3$, $m$ degree-$2$
  variable nodes on a single $2m$-cycle, and $n - m$ variable nodes of degree $r$.
* `circDist` and `circDist_mulVec_circulantTwoMatrix`: circular distance $\ell(i - j)$ on `Fin m`
  and realization of $e_i + e_j$ by $\ell(i - j)$ consecutive columns of $\mathbf{C}$.
* `HasQuasiCollidingPartition` and `prop_idea_of_proof`: upper bound
  $d_{\min} \le |S| + t \lfloor |S| r / 2 \rfloor$ from a nonempty column subset $S$ of
  $\mathbf{M}$ whose binary sum partitions into quasi-colliding pairs of tolerance $t$.
* `hammingMinDist_checkedBy_le`: rank/Singleton upper bound $d_{\min} \le m + 1$ for any
  $m \times n$ parity-check code.

## Source correspondence

* `main.tex` (`arXiv:2501.19125v1`):
  * Equation (1) (existence condition): `existence_condition_iff`,
    `exists_structuredLDPCCode_iff`.
  * Section 2 Tanner-graph characterization: `tannerGraph_check_degree_ge`,
    `tannerGraph_left_var_degree`, `tannerGraph_right_var_degree`, `tannerGraph_exists_cycle`.
  * Proposition 2: `prop_idea_of_proof`.

## Formalization notes

Proposition 2 requires `S.Nonempty` as the standard nonempty-support convention so the resulting
codeword is nonzero, and `IsStructuredLDPCMatrix` assumes `0 < m` so the parity-check matrix has
at least one check equation.
-/

@[expose] public section

open Finset Function Matrix Set
open TauCeti (LinearCode)

namespace Papers.arxiv_2501_19125

/-! ### The circulant left block and structured parity-check matrices -/

/-- The $m \times m$ binary circulant matrix $\mathbf{C}$ whose $j$-th column has ones at
rows $j$ and $j + 1 \pmod m$ over `ZMod 2`. -/
def circulantTwoMatrix (m : ℕ) : Matrix (Fin m) (Fin m) (ZMod 2) :=
  Matrix.of fun i j ↦
    (if i = j then (1 : ZMod 2) else 0) + (if i.1 = (j.1 + 1) % m then 1 else 0)

/-- Defining equation for `Papers.arxiv_2501_19125.circulantTwoMatrix`. -/
theorem circulantTwoMatrix_def (m : ℕ) :
    circulantTwoMatrix m =
      Matrix.of fun i j ↦
        (if i = j then (1 : ZMod 2) else 0) + (if i.1 = (j.1 + 1) % m then 1 else 0) :=
  rfl

/-- Entry formula for `Papers.arxiv_2501_19125.circulantTwoMatrix`. -/
@[simp]
theorem circulantTwoMatrix_apply (m : ℕ) (i j : Fin m) :
    circulantTwoMatrix m i j =
      (if i = j then (1 : ZMod 2) else 0) + (if i.1 = (j.1 + 1) % m then 1 else 0) :=
  rfl

private lemma fin_add_one_val {m : ℕ} [NeZero m] (j : Fin m) :
    (j + 1).1 = (j.1 + 1) % m := by
  rw [Fin.val_add, Fin.val_one', Nat.add_mod_mod]

private lemma fin_eq_add_one_iff {m : ℕ} [NeZero m] (i j : Fin m) :
    i.1 = (j.1 + 1) % m ↔ i = j + 1 := by
  rw [Fin.ext_iff, fin_add_one_val]

/-- Entry formula for `Papers.arxiv_2501_19125.circulantTwoMatrix` when `[NeZero m]`. -/
theorem circulantTwoMatrix_apply_neZero {m : ℕ} [NeZero m] (i j : Fin m) :
    circulantTwoMatrix m i j =
      (if i = j then (1 : ZMod 2) else 0) + (if i = j + 1 then 1 else 0) := by
  simp [fin_eq_add_one_iff]

/-- Multiplication of `circulantTwoMatrix m` on the left of `x : Fin m → ZMod 2` gives
`(C *ᵥ x) i = x i + x (i - 1)`. -/
@[simp]
theorem circulantTwoMatrix_mulVec_apply {m : ℕ} [NeZero m] (x : Fin m → ZMod 2) (i : Fin m) :
    (circulantTwoMatrix m *ᵥ x) i = x i + x (i - 1) := by
  simp only [Matrix.mulVec, dotProduct, circulantTwoMatrix_apply_neZero, add_mul,
    Finset.sum_add_distrib]
  have h1 : ∑ j : Fin m, (if i = j then (1 : ZMod 2) else 0) * x j = x i := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      simp [hji.symm]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  have h2 : ∑ j : Fin m, (if i = j + 1 then (1 : ZMod 2) else 0) * x j = x (i - 1) := by
    rw [Finset.sum_eq_single (i - 1)]
    · simp [sub_add_cancel]
    · intro j _ hj
      have hne : i ≠ j + 1 := fun h ↦ hj (eq_sub_of_add_eq h.symm)
      simp [hne]
    · intro hi
      exact absurd (Finset.mem_univ (i - 1)) hi
  rw [h1, h2]

private lemma fin_one_ne_zero {m : ℕ} [NeZero m] (hm : 2 ≤ m) : (1 : Fin m) ≠ 0 := by
  intro h
  have hval := congrArg Fin.val h
  rw [Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < m), Fin.val_zero] at hval
  omega

/-- For $m \ge 2$, every column of `circulantTwoMatrix m` has Hamming weight $2$. -/
theorem hammingNorm_col_circulantTwoMatrix {m : ℕ} (hm : 2 ≤ m) (j : Fin m) :
    hammingNorm ((circulantTwoMatrix m).col j) = 2 := by
  have : NeZero m := ⟨by omega⟩
  have hne : j ≠ j + 1 := fun h ↦ fin_one_ne_zero hm (by simpa using (sub_eq_zero.mpr h).symm)
  have hsupp : Function.support ((circulantTwoMatrix m).col j) = {j, j + 1} := by
    ext i
    simp only [Function.mem_support, Matrix.col_apply, circulantTwoMatrix_apply_neZero,
      Set.mem_insert_iff, Set.mem_singleton_iff]
    by_cases h1 : i = j
    · subst h1
      have hite1 : (if i = i then (1 : ZMod 2) else 0) = 1 := by simp
      have hite2 : (if i = i + 1 then (1 : ZMod 2) else 0) = 0 := by simp [hne]
      rw [hite1, hite2, add_zero]
      simp
    · by_cases h2 : i = j + 1
      · subst h2
        have hite1 : (if j + 1 = j then (1 : ZMod 2) else 0) = 0 := by simp [h1]
        have hite2 : (if j + 1 = j + 1 then (1 : ZMod 2) else 0) = 1 := by simp
        rw [hite1, hite2, zero_add]
        simp
      · have hite1 : (if i = j then (1 : ZMod 2) else 0) = 0 := by simp [h1]
        have hite2 : (if i = j + 1 then (1 : ZMod 2) else 0) = 0 := by simp [h2]
        rw [hite1, hite2, add_zero]
        simp [h1, h2]
  rw [TauCeti.hammingNorm_eq_ncard_support, hsupp, Set.ncard_pair hne]

/-- For $m \ge 2$, every row of `circulantTwoMatrix m` has Hamming weight $2$. -/
theorem hammingNorm_row_circulantTwoMatrix {m : ℕ} (hm : 2 ≤ m) (i : Fin m) :
    hammingNorm ((circulantTwoMatrix m).row i) = 2 := by
  have : NeZero m := ⟨by omega⟩
  have hne : i ≠ i - 1 := fun h ↦ fin_one_ne_zero hm (by
    have h1 : i - (i - 1) = 0 := sub_eq_zero.mpr h
    simpa [sub_sub_cancel] using h1)
  have hsupp : Function.support ((circulantTwoMatrix m).row i) = {i, i - 1} := by
    ext j
    simp only [Function.mem_support, Matrix.row_apply, circulantTwoMatrix_apply_neZero,
      Set.mem_insert_iff, Set.mem_singleton_iff]
    by_cases h1 : i = j
    · subst h1
      have hj1 : i ≠ i + 1 := fun h ↦ hne (eq_sub_of_add_eq h.symm)
      have hite1 : (if i = i then (1 : ZMod 2) else 0) = 1 := by simp
      have hite2 : (if i = i + 1 then (1 : ZMod 2) else 0) = 0 := by simp [hj1]
      rw [hite1, hite2, add_zero]
      simp
    · by_cases h2 : i = j + 1
      · have hj : j = i - 1 := eq_sub_of_add_eq h2.symm
        have hite1 : (if i = j then (1 : ZMod 2) else 0) = 0 := by simp [h1]
        have hite2 : (if i = j + 1 then (1 : ZMod 2) else 0) = 1 := by simp [h2]
        rw [hite1, hite2, zero_add]
        simp [hj]
      · have hne1 : j ≠ i := Ne.symm h1
        have hne2 : j ≠ i - 1 := fun h ↦ h2 (eq_add_of_sub_eq h.symm)
        have hite1 : (if i = j then (1 : ZMod 2) else 0) = 0 := by simp [h1]
        have hite2 : (if i = j + 1 then (1 : ZMod 2) else 0) = 0 := by simp [h2]
        rw [hite1, hite2, add_zero]
        simp [hne1, hne2]
  rw [TauCeti.hammingNorm_eq_ncard_support, hsupp, Set.ncard_pair hne]

/-- Coordinate equivalence splitting `Fin n` into `m` circulant columns and `n - m` columns
of $\mathbf{M}$ when `m ≤ n`. -/
def parityCheckEquiv {n m : ℕ} (hm : m ≤ n) : Fin m ⊕ Fin (n - m) ≃ Fin n :=
  finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hm))

/-- Defining equation for `Papers.arxiv_2501_19125.parityCheckEquiv`. -/
theorem parityCheckEquiv_def {n m : ℕ} (hm : m ≤ n) :
    parityCheckEquiv hm = finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hm)) :=
  rfl

/-- Evaluation of `parityCheckEquiv hm` on left (circulant) coordinates. -/
theorem parityCheckEquiv_inl {n m : ℕ} (hm : m ≤ n) (i : Fin m) :
    parityCheckEquiv hm (Sum.inl i) = Fin.castLE hm i := by
  ext
  simp [parityCheckEquiv]

/-- Evaluation of `parityCheckEquiv hm` on right ($\mathbf{M}$) coordinates. -/
theorem parityCheckEquiv_inr {n m : ℕ} (hm : m ≤ n) (j : Fin (n - m)) :
    parityCheckEquiv hm (Sum.inr j) = ⟨m + j.1, by omega⟩ := by
  ext
  simp [parityCheckEquiv]

/-- The $m \times n$ parity-check matrix $\mathbf{H} = [\mathbf{C} \mid \mathbf{M}]$. -/
def parityCheckMatrix {n m : ℕ} (hm : m ≤ n) (M : Matrix (Fin m) (Fin (n - m)) (ZMod 2)) :
    Matrix (Fin m) (Fin n) (ZMod 2) :=
  (Matrix.fromCols (circulantTwoMatrix m) M).submatrix id (parityCheckEquiv hm).symm

/-- Defining equation for `Papers.arxiv_2501_19125.parityCheckMatrix`. -/
theorem parityCheckMatrix_def {n m : ℕ} (hm : m ≤ n)
    (M : Matrix (Fin m) (Fin (n - m)) (ZMod 2)) :
    parityCheckMatrix hm M =
      (Matrix.fromCols (circulantTwoMatrix m) M).submatrix id (parityCheckEquiv hm).symm :=
  rfl

/-- Entry of `parityCheckMatrix hm M` at a left (circulant) column. -/
@[simp]
theorem parityCheckMatrix_inl {n m : ℕ} (hm : m ≤ n)
    (M : Matrix (Fin m) (Fin (n - m)) (ZMod 2)) (i j : Fin m) :
    parityCheckMatrix hm M i (parityCheckEquiv hm (Sum.inl j)) = circulantTwoMatrix m i j := by
  rw [parityCheckMatrix_def, Matrix.submatrix_apply, id_eq, Equiv.symm_apply_apply]
  simp

/-- Entry of `parityCheckMatrix hm M` at a right ($\mathbf{M}$) column. -/
@[simp]
theorem parityCheckMatrix_inr {n m : ℕ} (hm : m ≤ n)
    (M : Matrix (Fin m) (Fin (n - m)) (ZMod 2)) (i : Fin m) (j : Fin (n - m)) :
    parityCheckMatrix hm M i (parityCheckEquiv hm (Sum.inr j)) = M i j := by
  rw [parityCheckMatrix_def, Matrix.submatrix_apply, id_eq, Equiv.symm_apply_apply]
  simp

/-- Matrix-vector multiplication by `parityCheckMatrix hm M` splits into circulant and right
blocks. -/
@[simp]
theorem parityCheckMatrix_mulVec {n m : ℕ} (hm : m ≤ n)
    (M : Matrix (Fin m) (Fin (n - m)) (ZMod 2)) (x : Fin n → ZMod 2) :
    parityCheckMatrix hm M *ᵥ x =
      circulantTwoMatrix m *ᵥ (fun i ↦ x (parityCheckEquiv hm (Sum.inl i))) +
        M *ᵥ (fun j ↦ x (parityCheckEquiv hm (Sum.inr j))) := by
  ext i
  rw [parityCheckMatrix_def, Matrix.submatrix_mulVec_equiv, Function.comp_id]
  simp only [Matrix.fromCols_mulVec, Pi.add_apply]
  rfl

/-- Reassembling a word on `Fin n` from its circulant part `xC` and $\mathbf{M}$-part `xM`. -/
def splitToWord {n m : ℕ} (hm : m ≤ n) (xC : Fin m → ZMod 2) (xM : Fin (n - m) → ZMod 2) :
    Fin n → ZMod 2 :=
  (Sum.elim xC xM) ∘ (parityCheckEquiv hm).symm

/-- Defining equation for `Papers.arxiv_2501_19125.splitToWord`. -/
theorem splitToWord_def {n m : ℕ} (hm : m ≤ n) (xC : Fin m → ZMod 2)
    (xM : Fin (n - m) → ZMod 2) :
    splitToWord hm xC xM = (Sum.elim xC xM) ∘ (parityCheckEquiv hm).symm :=
  rfl

@[simp]
theorem splitToWord_inl {n m : ℕ} (hm : m ≤ n) (xC : Fin m → ZMod 2) (xM : Fin (n - m) → ZMod 2)
    (i : Fin m) :
    splitToWord hm xC xM (parityCheckEquiv hm (Sum.inl i)) = xC i := by
  rw [splitToWord_def, Function.comp_apply, Equiv.symm_apply_apply, Sum.elim_inl]

@[simp]
theorem splitToWord_inr {n m : ℕ} (hm : m ≤ n) (xC : Fin m → ZMod 2) (xM : Fin (n - m) → ZMod 2)
    (j : Fin (n - m)) :
    splitToWord hm xC xM (parityCheckEquiv hm (Sum.inr j)) = xM j := by
  rw [splitToWord_def, Function.comp_apply, Equiv.symm_apply_apply, Sum.elim_inr]

/-- Hamming weight of `splitToWord hm xC xM` equals the sum of the block weights. -/
@[simp]
theorem hammingNorm_splitToWord {n m : ℕ} (hm : m ≤ n) (xC : Fin m → ZMod 2)
    (xM : Fin (n - m) → ZMod 2) :
    hammingNorm (splitToWord hm xC xM) = hammingNorm xC + hammingNorm xM := by
  rw [splitToWord_def, Equiv.hammingNorm_comp, TauCeti.hammingNorm_sumElim]

/-- Syndrome of `splitToWord hm xC xM` under `parityCheckMatrix hm M`. -/
theorem parityCheckMatrix_mulVec_splitToWord {n m : ℕ} (hm : m ≤ n)
    (M : Matrix (Fin m) (Fin (n - m)) (ZMod 2)) (xC : Fin m → ZMod 2)
    (xM : Fin (n - m) → ZMod 2) :
    parityCheckMatrix hm M *ᵥ splitToWord hm xC xM =
      circulantTwoMatrix m *ᵥ xC + M *ᵥ xM := by
  rw [parityCheckMatrix_mulVec]
  simp only [splitToWord_inl, splitToWord_inr]

/-- Membership of `splitToWord hm xC xM` in `(parityCheckMatrix hm M).checkedBy` holds iff
`circulantTwoMatrix m *ᵥ xC = M *ᵥ xM` over `ZMod 2`. -/
theorem splitToWord_mem_checkedBy_iff {n m : ℕ} (hm : m ≤ n)
    (M : Matrix (Fin m) (Fin (n - m)) (ZMod 2)) (xC : Fin m → ZMod 2)
    (xM : Fin (n - m) → ZMod 2) :
    splitToWord hm xC xM ∈ (parityCheckMatrix hm M).checkedBy ↔
      circulantTwoMatrix m *ᵥ xC = M *ᵥ xM := by
  rw [Matrix.mem_checkedBy_iff, parityCheckMatrix_mulVec_splitToWord, funext_iff, funext_iff]
  simp only [Pi.add_apply, Pi.zero_apply, CharTwo.add_eq_zero]

/-- `splitToWord hm xC xM` is nonzero as soon as `xM` is nonzero. -/
theorem splitToWord_ne_zero_of_right {n m : ℕ} (hm : m ≤ n) (xC : Fin m → ZMod 2)
    {xM : Fin (n - m) → ZMod 2} (hxM : xM ≠ 0) :
    splitToWord hm xC xM ≠ 0 := by
  intro h
  apply hxM
  ext j
  have hj := congrFun h (parityCheckEquiv hm (Sum.inr j))
  rwa [splitToWord_inr, Pi.zero_apply] at hj

/-- The binary structured LDPC code checked by $\mathbf{H} = [\mathbf{C} \mid \mathbf{M}]$. -/
def structuredLDPCCode {n m : ℕ} (hm : m ≤ n) (M : Matrix (Fin m) (Fin (n - m)) (ZMod 2)) :
    LinearCode (ZMod 2) (Fin n) :=
  (parityCheckMatrix hm M).checkedBy

/-- Defining equation for `Papers.arxiv_2501_19125.structuredLDPCCode`. -/
theorem structuredLDPCCode_def {n m : ℕ} (hm : m ≤ n)
    (M : Matrix (Fin m) (Fin (n - m)) (ZMod 2)) :
    structuredLDPCCode hm M = (parityCheckMatrix hm M).checkedBy :=
  rfl

/-- Conditions on the right-hand block $\mathbf{M}$ of an $(n, m, r)$-structured LDPC code:
positive check count $m > 0$, column weight $r \ge 3$, no row of $\mathbf{M}$ is zero, and every
column of $\mathbf{M}$ has Hamming weight $r$. -/
def IsStructuredLDPCMatrix {m k : ℕ} (M : Matrix (Fin m) (Fin k) (ZMod 2)) (r : ℕ) : Prop :=
  0 < m ∧ 3 ≤ r ∧ (∀ i : Fin m, M.row i ≠ 0) ∧ (∀ j : Fin k, hammingNorm (M.col j) = r)

/-- Unfolding `Papers.arxiv_2501_19125.IsStructuredLDPCMatrix`. -/
theorem isStructuredLDPCMatrix_iff {m k : ℕ} (M : Matrix (Fin m) (Fin k) (ZMod 2)) (r : ℕ) :
    IsStructuredLDPCMatrix M r ↔
      0 < m ∧ 3 ≤ r ∧ (∀ i : Fin m, M.row i ≠ 0) ∧ (∀ j : Fin k, hammingNorm (M.col j) = r) :=
  Iff.rfl

/-- A binary linear code of blocklength $n$ is an $(n, m, r)$-structured LDPC code if it is
checked by $[\mathbf{C} \mid \mathbf{M}]$ for some $m \le n$ and $m \times (n - m)$ matrix
$\mathbf{M}$ with $m > 0$, no zero row, and constant column weight $r \ge 3$. -/
def IsStructuredLDPCCode (n m r : ℕ) (C : LinearCode (ZMod 2) (Fin n)) : Prop :=
  ∃ (hm : m ≤ n) (M : Matrix (Fin m) (Fin (n - m)) (ZMod 2)),
    IsStructuredLDPCMatrix M r ∧ C = structuredLDPCCode hm M

/-- Unfolding `Papers.arxiv_2501_19125.IsStructuredLDPCCode`. -/
theorem isStructuredLDPCCode_iff (n m r : ℕ) (C : LinearCode (ZMod 2) (Fin n)) :
    IsStructuredLDPCCode n m r C ↔
      ∃ (hm : m ≤ n) (M : Matrix (Fin m) (Fin (n - m)) (ZMod 2)),
        IsStructuredLDPCMatrix M r ∧ C = structuredLDPCCode hm M :=
  Iff.rfl

/-! ### Existence condition (Equation (1)) -/

private lemma one_le_hammingNorm_of_ne_zero {ι : Type*} [Fintype ι] {x : ι → ZMod 2}
    (hx : x ≠ 0) : 1 ≤ hammingNorm x := by
  classical
  refine Finset.card_pos.mpr (Finset.filter_nonempty_iff.mpr ?_)
  by_contra h
  push Not at h
  exact hx (funext fun j ↦ by simpa using h j (Finset.mem_univ j))

private lemma sum_row_hammingNorm_eq_sum_col_hammingNorm {m k : ℕ}
    (M : Matrix (Fin m) (Fin k) (ZMod 2)) :
    ∑ i : Fin m, hammingNorm (M.row i) = ∑ j : Fin k, hammingNorm (M.col j) := by
  simp only [hammingNorm, Finset.card_filter]
  exact Finset.sum_comm

private lemma hammingNorm_sum_le {ι κ α : Type*} [Fintype ι] [AddCommMonoid α] [DecidableEq α]
    (s : Finset κ) (f : κ → ι → α) :
    hammingNorm (∑ j ∈ s, f j) ≤ ∑ j ∈ s, hammingNorm (f j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (TauCeti.hammingNorm_add_le _ _).trans (Nat.add_le_add_left ih _)

/-- Positive check count from `IsStructuredLDPCMatrix`. -/
theorem IsStructuredLDPCMatrix.m_pos {m k r : ℕ}
    {M : Matrix (Fin m) (Fin k) (ZMod 2)} (hM : IsStructuredLDPCMatrix M r) : 0 < m :=
  hM.1

/-- Lower bound $r \ge 3$ from `IsStructuredLDPCMatrix`. -/
theorem IsStructuredLDPCMatrix.three_le {m k r : ℕ}
    {M : Matrix (Fin m) (Fin k) (ZMod 2)} (hM : IsStructuredLDPCMatrix M r) : 3 ≤ r :=
  hM.2.1

/-- Every row of $\mathbf{M}$ is nonzero under `IsStructuredLDPCMatrix`. -/
theorem IsStructuredLDPCMatrix.row_ne_zero {m k r : ℕ}
    {M : Matrix (Fin m) (Fin k) (ZMod 2)} (hM : IsStructuredLDPCMatrix M r) (i : Fin m) :
    M.row i ≠ 0 :=
  hM.2.2.1 i

/-- Every column of $\mathbf{M}$ has Hamming weight $r$ under `IsStructuredLDPCMatrix`. -/
theorem IsStructuredLDPCMatrix.hammingNorm_col {m k r : ℕ}
    {M : Matrix (Fin m) (Fin k) (ZMod 2)} (hM : IsStructuredLDPCMatrix M r) (j : Fin k) :
    hammingNorm (M.col j) = r :=
  hM.2.2.2 j

/-- Necessary parameter bounds implied by `IsStructuredLDPCMatrix M r`:
$r \ge 3$, $m \ge r$, $k r \ge m$, and $k > 0$. -/
theorem IsStructuredLDPCMatrix.existence_bounds {m k r : ℕ}
    {M : Matrix (Fin m) (Fin k) (ZMod 2)} (hM : IsStructuredLDPCMatrix M r) :
    3 ≤ r ∧ r ≤ m ∧ m ≤ k * r ∧ 0 < k := by
  rw [isStructuredLDPCMatrix_iff] at hM
  rcases hM with ⟨hm, hr, hrow, hcol⟩
  have hk : 0 < k := by
    by_contra hk0
    have hk_eq : k = 0 := by omega
    subst hk_eq
    have h0 := hrow ⟨0, hm⟩
    apply h0
    ext j
    exact Fin.elim0 j
  have hrm : r ≤ m := by
    have hle := hammingNorm_le_card_fintype (x := M.col ⟨0, hk⟩)
    rw [hcol ⟨0, hk⟩, Fintype.card_fin] at hle
    exact hle
  have hkr : m ≤ k * r := by
    calc
      m = ∑ _i : Fin m, 1 := by simp
      _ ≤ ∑ i : Fin m, hammingNorm (M.row i) :=
        Finset.sum_le_sum fun i _ ↦ one_le_hammingNorm_of_ne_zero (hrow i)
      _ = ∑ j : Fin k, hammingNorm (M.col j) := sum_row_hammingNorm_eq_sum_col_hammingNorm M
      _ = ∑ _j : Fin k, r := Finset.sum_congr rfl fun j _ ↦ hcol j
      _ = k * r := by simp
  exact ⟨hr, hrm, hkr, hk⟩

/-- Any $(n, m, r)$-structured LDPC code has $3 \le r \le m < n$ and $(n - m) r \ge m$. -/
theorem IsStructuredLDPCCode.parameter_bounds {n m r : ℕ}
    {C : LinearCode (ZMod 2) (Fin n)} (hC : IsStructuredLDPCCode n m r C) :
    3 ≤ r ∧ r ≤ m ∧ m < n ∧ m ≤ (n - m) * r := by
  rcases hC with ⟨hm, M, hM, _⟩
  obtain ⟨hr, hrm, hkr, hk⟩ := hM.existence_bounds
  exact ⟨hr, hrm, by omega, hkr⟩

/-- **Existence condition (Equation (1))**: an $m \times (n - m)$ binary
matrix $\mathbf{M}$ satisfying `IsStructuredLDPCMatrix M r` exists if and only if
$r \ge 3$, $m \ge r$, and $(n - m) r \ge m$. -/
theorem existence_condition_iff (n m r : ℕ) :
    (∃ (M : Matrix (Fin m) (Fin (n - m)) (ZMod 2)), IsStructuredLDPCMatrix M r) ↔
      3 ≤ r ∧ r ≤ m ∧ m ≤ (n - m) * r := by
  constructor
  · rintro ⟨M, hM⟩
    obtain ⟨hr, hrm, hkr, _⟩ := hM.existence_bounds
    exact ⟨hr, hrm, hkr⟩
  · rintro ⟨hr, hrm, hkr⟩
    have hm : 0 < m := by omega
    have : NeZero m := ⟨by omega⟩
    let shift : Fin (n - m) → Fin m := fun j ↦ ⟨(j.1 * r) % m, Nat.mod_lt _ hm⟩
    let M : Matrix (Fin m) (Fin (n - m)) (ZMod 2) :=
      Matrix.of fun i j ↦ if (i - shift j).val < r then 1 else 0
    refine ⟨M, hm, hr, ?_, ?_⟩
    · intro i
      have hdiv : i.1 / r < n - m := Nat.div_lt_of_lt_mul (lt_of_lt_of_le i.2 (by
        rw [Nat.mul_comm]; exact hkr))
      let j : Fin (n - m) := ⟨i.1 / r, hdiv⟩
      have hj_eq : j.1 = i.1 / r := rfl
      have hjr_lt : j.1 * r ≤ i.1 := by
        rw [hj_eq, Nat.mul_comm]
        exact Nat.mul_div_le i.1 r
      have hjr_mod : (j.1 * r) % m = j.1 * r := Nat.mod_eq_of_lt (lt_of_le_of_lt hjr_lt i.2)
      have hdiff : (i - shift j).val = i.1 % r := by
        have hle_shift : shift j ≤ i := by
          change (shift j).1 ≤ i.1
          dsimp [shift]
          rw [hjr_mod]
          exact hjr_lt
        rw [Fin.sub_val_of_le hle_shift]
        change i.1 - (j.1 * r) % m = i.1 % r
        rw [hjr_mod, hj_eq]
        have hdm := Nat.div_add_mod i.1 r
        rw [Nat.mul_comm] at hdm
        omega
      have hlt : (i - shift j).val < r := by
        rw [hdiff]
        exact Nat.mod_lt i.1 (by omega)
      intro hrow
      have heval := congrFun hrow j
      simp [M, hlt] at heval
    · intro j
      rw [hammingNorm]
      have hfilt : (Finset.univ.filter fun i : Fin m ↦ M.col j i ≠ 0).card =
          (Finset.univ.filter fun i : Fin m ↦ (i - shift j).val < r).card := by
        simp only [Finset.card_filter]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        by_cases h : (i - shift j).val < r <;> simp [M, h]
      rw [hfilt]
      have heq : (Finset.univ.filter fun i : Fin m ↦ (i - shift j).val < r).card =
          (Finset.univ.filter fun u : Fin m ↦ u.val < r).card :=
        Finset.card_equiv (Equiv.subRight (shift j)) (fun i ↦ by simp)
      rw [heq]
      have hcard : (Finset.univ.filter fun u : Fin m ↦ u.val < r) =
          Finset.map ⟨Fin.castLE hrm, Fin.castLE_injective hrm⟩ Finset.univ := by
        ext u
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
          Function.Embedding.coeFn_mk]
        constructor
        · intro hu
          exact ⟨⟨u.1, hu⟩, rfl⟩
        · rintro ⟨a, rfl⟩
          exact a.2
      rw [hcard, Finset.card_map, Finset.card_fin]

/-- **Existence condition (Equation (1)), code form**: a binary
$(n, m, r)$-structured LDPC code exists if and only if $r \ge 3$, $m \ge r$, and
$(n - m) r \ge m$. -/
theorem exists_structuredLDPCCode_iff (n m r : ℕ) :
    (∃ (C : LinearCode (ZMod 2) (Fin n)), IsStructuredLDPCCode n m r C) ↔
      3 ≤ r ∧ r ≤ m ∧ m ≤ (n - m) * r := by
  constructor
  · rintro ⟨C, hC⟩
    obtain ⟨hr, hrm, _, hmr⟩ := hC.parameter_bounds
    exact ⟨hr, hrm, hmr⟩
  · intro h
    obtain ⟨M, hM⟩ := (existence_condition_iff n m r).mpr h
    have hnm_pos : 0 < n - m := by nlinarith
    have hm_le : m ≤ n := by omega
    exact ⟨structuredLDPCCode hm_le M, hm_le, M, hM, rfl⟩

/-! ### Tanner graph characterization -/

/-- The bipartite Tanner graph of a binary parity-check matrix `H : Matrix (Fin m) (Fin n) (ZMod 2)`
on `Fin m ⊕ Fin n`, where check node `.inl i` is adjacent to variable node `.inr j` iff
`H i j ≠ 0`. -/
def tannerGraph {m n : ℕ} (H : Matrix (Fin m) (Fin n) (ZMod 2)) :
    SimpleGraph (Fin m ⊕ Fin n) where
  Adj u v := (∃ i j, u = Sum.inl i ∧ v = Sum.inr j ∧ H i j ≠ 0) ∨
    (∃ i j, u = Sum.inr j ∧ v = Sum.inl i ∧ H i j ≠ 0)
  symm := ⟨fun u v h ↦ by
    rcases h with ⟨i, j, rfl, rfl, hij⟩ | ⟨i, j, rfl, rfl, hij⟩
    · exact Or.inr ⟨i, j, rfl, rfl, hij⟩
    · exact Or.inl ⟨i, j, rfl, rfl, hij⟩⟩
  loopless := ⟨fun u h ↦ by
    rcases h with ⟨i, j, h1, h2, _⟩ | ⟨i, j, h1, h2, _⟩
    · cases h1.symm.trans h2
    · cases h1.symm.trans h2⟩

@[simp]
theorem tannerGraph_adj_inl_inl {m n : ℕ} (H : Matrix (Fin m) (Fin n) (ZMod 2)) (i i' : Fin m) :
    ¬ (tannerGraph H).Adj (Sum.inl i) (Sum.inl i') := by
  rintro (⟨_, _, _, h, _⟩ | ⟨_, _, h, _, _⟩) <;> cases h

@[simp]
theorem tannerGraph_adj_inr_inr {m n : ℕ} (H : Matrix (Fin m) (Fin n) (ZMod 2)) (j j' : Fin n) :
    ¬ (tannerGraph H).Adj (Sum.inr j) (Sum.inr j') := by
  rintro (⟨_, _, h, _, _⟩ | ⟨_, _, _, h, _⟩) <;> cases h

@[simp]
theorem tannerGraph_adj_inl_inr {m n : ℕ} (H : Matrix (Fin m) (Fin n) (ZMod 2)) (i : Fin m)
    (j : Fin n) :
    (tannerGraph H).Adj (Sum.inl i) (Sum.inr j) ↔ H i j ≠ 0 := by
  constructor
  · rintro (⟨i', j', hi, hj, h⟩ | ⟨_, _, h, _, _⟩)
    · cases hi; cases hj; exact h
    · cases h
  · intro h
    exact Or.inl ⟨i, j, rfl, rfl, h⟩

@[simp]
theorem tannerGraph_adj_inr_inl {m n : ℕ} (H : Matrix (Fin m) (Fin n) (ZMod 2)) (j : Fin n)
    (i : Fin m) :
    (tannerGraph H).Adj (Sum.inr j) (Sum.inl i) ↔ H i j ≠ 0 := by
  rw [SimpleGraph.adj_comm]
  exact tannerGraph_adj_inl_inr H i j

/-- Decidable adjacency relation for `Papers.arxiv_2501_19125.tannerGraph`. -/
instance instDecidableRelTannerAdj {m n : ℕ} (H : Matrix (Fin m) (Fin n) (ZMod 2)) :
    DecidableRel (tannerGraph H).Adj := fun u v ↦
  match u, v with
  | Sum.inl i, Sum.inl i' => isFalse (tannerGraph_adj_inl_inl H i i')
  | Sum.inl i, Sum.inr j => decidable_of_iff (H i j ≠ 0) (tannerGraph_adj_inl_inr H i j).symm
  | Sum.inr j, Sum.inl i => decidable_of_iff (H i j ≠ 0) (tannerGraph_adj_inr_inl H j i).symm
  | Sum.inr j, Sum.inr j' => isFalse (tannerGraph_adj_inr_inr H j j')

/-- Degree of check node `.inl i` in `tannerGraph H` equals the Hamming weight of row `i`. -/
theorem tannerGraph_degree_inl {m n : ℕ} (H : Matrix (Fin m) (Fin n) (ZMod 2)) (i : Fin m) :
    (tannerGraph H).degree (Sum.inl i) = hammingNorm (H.row i) := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have hmap : (tannerGraph H).neighborFinset (Sum.inl i) =
      (Finset.univ.filter fun j : Fin n ↦ H.row i j ≠ 0).map
        ⟨Sum.inr, Sum.inr_injective⟩ := by
    ext v
    simp only [SimpleGraph.mem_neighborFinset, Finset.mem_map, Finset.mem_filter,
      Finset.mem_univ, true_and, Function.Embedding.coeFn_mk]
    cases v with
    | inl i' => simp
    | inr j => simp [eq_comm]
  rw [hmap, Finset.card_map, hammingNorm]

/-- Degree of variable node `.inr j` in `tannerGraph H` equals the Hamming weight of column `j`.
-/
theorem tannerGraph_degree_inr {m n : ℕ} (H : Matrix (Fin m) (Fin n) (ZMod 2)) (j : Fin n) :
    (tannerGraph H).degree (Sum.inr j) = hammingNorm (H.col j) := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have hmap : (tannerGraph H).neighborFinset (Sum.inr j) =
      (Finset.univ.filter fun i : Fin m ↦ H.col j i ≠ 0).map
        ⟨Sum.inl, Sum.inl_injective⟩ := by
    ext v
    simp only [SimpleGraph.mem_neighborFinset, Finset.mem_map, Finset.mem_filter,
      Finset.mem_univ, true_and, Function.Embedding.coeFn_mk]
    cases v with
    | inr j' => simp
    | inl i => simp [eq_comm]
  rw [hmap, Finset.card_map, hammingNorm]

/-- In the Tanner graph of `parityCheckMatrix hm M` with `IsStructuredLDPCMatrix M r`, every
check node has degree at least $3$. -/
theorem tannerGraph_check_degree_ge {n m r : ℕ} (hm : m ≤ n)
    {M : Matrix (Fin m) (Fin (n - m)) (ZMod 2)} (hM : IsStructuredLDPCMatrix M r)
    (i : Fin m) :
    3 ≤ (tannerGraph (parityCheckMatrix hm M)).degree (Sum.inl i) := by
  obtain ⟨_, hrm, _⟩ := hM.existence_bounds
  have hm2 : 2 ≤ m := by omega
  rw [tannerGraph_degree_inl]
  have hrow_eq : (parityCheckMatrix hm M).row i =
      ((Sum.elim ((circulantTwoMatrix m).row i) (M.row i)) ∘ (parityCheckEquiv hm).symm) := by
    ext v
    obtain ⟨u, rfl⟩ := (parityCheckEquiv hm).surjective v
    cases u with
    | inl j => simp [Matrix.row_apply]
    | inr j => simp [Matrix.row_apply]
  rw [hrow_eq, Equiv.hammingNorm_comp, TauCeti.hammingNorm_sumElim,
    hammingNorm_row_circulantTwoMatrix hm2]
  have hM_pos : 1 ≤ hammingNorm (M.row i) := one_le_hammingNorm_of_ne_zero (hM.row_ne_zero i)
  omega

/-- Every left variable node of `parityCheckMatrix hm M` has degree $2$ when
`IsStructuredLDPCMatrix M r`. -/
theorem tannerGraph_left_var_degree {n m r : ℕ} (hm : m ≤ n)
    {M : Matrix (Fin m) (Fin (n - m)) (ZMod 2)} (hM : IsStructuredLDPCMatrix M r)
    (j : Fin m) :
    (tannerGraph (parityCheckMatrix hm M)).degree
        (Sum.inr (parityCheckEquiv hm (Sum.inl j))) = 2 := by
  obtain ⟨_, hrm, _⟩ := hM.existence_bounds
  rw [tannerGraph_degree_inr]
  have hcol : (parityCheckMatrix hm M).col (parityCheckEquiv hm (Sum.inl j)) =
      (circulantTwoMatrix m).col j := by
    ext i
    simp [Matrix.col_apply]
  rw [hcol, hammingNorm_col_circulantTwoMatrix (by omega)]

/-- Every right variable node of `parityCheckMatrix hm M` has degree $r$ when
`IsStructuredLDPCMatrix M r`. -/
theorem tannerGraph_right_var_degree {n m r : ℕ} (hm : m ≤ n)
    {M : Matrix (Fin m) (Fin (n - m)) (ZMod 2)} (hM : IsStructuredLDPCMatrix M r)
    (j : Fin (n - m)) :
    (tannerGraph (parityCheckMatrix hm M)).degree
        (Sum.inr (parityCheckEquiv hm (Sum.inr j))) = r := by
  rw [tannerGraph_degree_inr]
  have hcol : (parityCheckMatrix hm M).col (parityCheckEquiv hm (Sum.inr j)) = M.col j := by
    ext i
    simp [Matrix.col_apply]
  rw [hcol, hM.hammingNorm_col j]

/-- The $m$ check nodes and $m$ degree-$2$ left variable nodes of `parityCheckMatrix hm M` lie on
a single cycle of length $2m$ in the Tanner graph. -/
theorem tannerGraph_exists_cycle {n m r : ℕ} (hm : m ≤ n)
    {M : Matrix (Fin m) (Fin (n - m)) (ZMod 2)} (hM : IsStructuredLDPCMatrix M r) :
    ∃ c : (tannerGraph (parityCheckMatrix hm M)).Walk (Sum.inl ⟨0, hM.m_pos⟩)
        (Sum.inl ⟨0, hM.m_pos⟩),
      c.IsCycle ∧ c.length = 2 * m ∧
      (∀ i : Fin m, Sum.inl i ∈ c.support) ∧
      (∀ j : Fin m, Sum.inr (parityCheckEquiv hm (Sum.inl j)) ∈ c.support) := by
  obtain ⟨_, hrm, _⟩ := hM.existence_bounds
  have hm2 : 2 ≤ m := by omega
  have hm_pos : 0 < m := hM.m_pos
  have : NeZero m := ⟨by omega⟩
  let k : ℕ := 2 * m - 3
  have hk3 : k + 3 = 2 * m := by omega
  let f : Fin (k + 3) → Fin m ⊕ Fin n := fun a ↦
    if a.1 % 2 = 0 then
      Sum.inl ⟨a.1 / 2, by omega⟩
    else
      Sum.inr (parityCheckEquiv hm (Sum.inl ⟨a.1 / 2, by omega⟩))
  have hf_inj : Function.Injective f := by
    intro a b hab
    by_cases ha : a.1 % 2 = 0 <;> by_cases hb : b.1 % 2 = 0
    · simp only [f, ha, hb, ↓reduceIte] at hab
      have hdiv' : a.1 / 2 = b.1 / 2 := congrArg Fin.val (Sum.inl.inj hab)
      exact Fin.ext (by omega)
    · simp only [f, ha, hb, ↓reduceIte] at hab
      cases hab
    · simp only [f, ha, hb, ↓reduceIte] at hab
      cases hab
    · simp only [f, ha, hb, ↓reduceIte] at hab
      have hdiv'' : a.1 / 2 = b.1 / 2 :=
        congrArg Fin.val (Sum.inl.inj ((parityCheckEquiv hm).injective (Sum.inr.inj hab)))
      exact Fin.ext (by omega)
  have hadj : ∀ {a b : Fin (k + 3)},
      (SimpleGraph.cycleGraph (k + 3)).Adj a b →
        (tannerGraph (parityCheckMatrix hm M)).Adj (f a) (f b) := by
    have step : ∀ a : Fin (k + 3),
        (tannerGraph (parityCheckMatrix hm M)).Adj (f a) (f (a + 1)) := by
      intro a
      have ha1_lt : (a + 1).1 < 2 * m := hk3 ▸ (a + 1).2
      have ha1_val : (a + 1).1 = (a.1 + 1) % (2 * m) := by
        rw [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < k + 3)]
        exact congrArg (fun d ↦ (a.1 + 1) % d) hk3
      by_cases heven : a.1 % 2 = 0
      · have hne_last : a.1 + 1 < 2 * m := by omega
        have hmod : (a + 1).1 = a.1 + 1 := by
          rw [ha1_val, Nat.mod_eq_of_lt hne_last]
        have hodd : (a + 1).1 % 2 ≠ 0 := by omega
        have hdiv_eq : (a + 1).1 / 2 = a.1 / 2 := by omega
        dsimp [f]
        simp only [heven, ↓reduceIte, hodd, tannerGraph_adj_inl_inr]
        have heq_idx : (⟨(a + 1).1 / 2, by omega⟩ : Fin m) = ⟨a.1 / 2, by omega⟩ :=
          Fin.ext hdiv_eq
        rw [heq_idx, parityCheckMatrix_inl, circulantTwoMatrix_apply_neZero]
        have hne_one : (⟨a.1 / 2, by omega⟩ : Fin m) ≠
            (⟨a.1 / 2, by omega⟩ : Fin m) + 1 :=
          fun h ↦ fin_one_ne_zero hm2 (by simpa using (sub_eq_zero.mpr h).symm)
        simp [hne_one]
      · have hmod_even : (a + 1).1 % 2 = 0 := by
          rw [ha1_val]
          have h2 : ((a.1 + 1) % (2 * m)) % 2 = (a.1 + 1) % 2 :=
            Nat.mod_mod_of_dvd (a.1 + 1) ⟨m, rfl⟩
          omega
        dsimp [f]
        simp only [heven, ↓reduceIte, hmod_even, tannerGraph_adj_inr_inl, parityCheckMatrix_inl,
          circulantTwoMatrix_apply_neZero]
        have hsucc : (⟨(a + 1).1 / 2, by omega⟩ : Fin m) =
            (⟨a.1 / 2, by omega⟩ : Fin m) + 1 := by
          ext
          have hlhs : (⟨(a + 1).1 / 2, by omega⟩ : Fin m).1 = (a.1 + 1) % (2 * m) / 2 := by
            rw [Fin.val_mk, ha1_val]
          have hrhs : ((⟨a.1 / 2, by omega⟩ : Fin m) + 1).1 = (a.1 / 2 + 1) % m := by
            rw [fin_add_one_val, Fin.val_mk]
          rw [hlhs, hrhs]
          by_cases htop : a.1 + 1 = 2 * m
          · rw [htop, Nat.mod_self, Nat.zero_div]
            have ha_div : a.1 / 2 = m - 1 := by omega
            rw [ha_div, Nat.sub_add_cancel hm_pos, Nat.mod_self]
          · have hlt : a.1 + 1 < 2 * m := by omega
            rw [Nat.mod_eq_of_lt hlt]
            have ha_div : (a.1 + 1) / 2 = a.1 / 2 + 1 := by omega
            rw [ha_div, Nat.mod_eq_of_lt (by omega)]
        have hne_one : (⟨a.1 / 2, by omega⟩ : Fin m) + 1 ≠
            (⟨a.1 / 2, by omega⟩ : Fin m) :=
          fun h ↦ fin_one_ne_zero hm2 (by simpa using sub_eq_zero.mpr h)
        rw [hsucc]
        simp [hne_one]
    intro a b hab
    rw [SimpleGraph.cycleGraph_adj] at hab
    rcases hab with h | h
    · have ha : a = b + 1 := (eq_add_of_sub_eq h).trans (add_comm 1 b)
      rw [ha]
      exact (step b).symm
    · have hb : b = a + 1 := (eq_add_of_sub_eq h).trans (add_comm 1 a)
      rw [hb]
      exact step a
  let φ : SimpleGraph.cycleGraph (k + 3) →g tannerGraph (parityCheckMatrix hm M) :=
    ⟨f, fun hab ↦ hadj hab⟩
  have hf0 : f 0 = Sum.inl ⟨0, hM.m_pos⟩ := by
    simp [f]
  let w0 := (SimpleGraph.cycleGraph.cycle k).map φ
  let w : (tannerGraph (parityCheckMatrix hm M)).Walk (Sum.inl ⟨0, hM.m_pos⟩)
      (Sum.inl ⟨0, hM.m_pos⟩) :=
    w0.copy hf0 hf0
  refine ⟨w, ?_, ?_, ?_, ?_⟩
  · have hcyc : w0.IsCycle := (SimpleGraph.cycleGraph.isCycle_cycle).map hf_inj
    exact (SimpleGraph.Walk.isCycle_copy w0 hf0).mpr hcyc
  · calc
      w.length = w0.length := SimpleGraph.Walk.length_copy w0 hf0 hf0
      _ = (SimpleGraph.cycleGraph.cycle k).length := SimpleGraph.Walk.length_map _ _
      _ = k + 3 := SimpleGraph.cycleGraph.length_cycle
      _ = 2 * m := hk3
  · intro i
    have hmem0 : (⟨2 * i.1, by omega⟩ : Fin (k + 3)) ∈
        (SimpleGraph.cycleGraph.cycle k).support :=
      SimpleGraph.cycleGraph.mem_support_cycle _
    have hmem : f ⟨2 * i.1, by omega⟩ ∈ w0.support := by
      rw [SimpleGraph.Walk.support_map]
      exact List.mem_map_of_mem hmem0
    have hfi : f ⟨2 * i.1, by omega⟩ = Sum.inl i := by
      simp [f]
    rw [← hfi]
    change f ⟨2 * i.1, by omega⟩ ∈ (w0.copy hf0 hf0).support
    rwa [SimpleGraph.Walk.support_copy]
  · intro j
    have hmem0 : (⟨2 * j.1 + 1, by omega⟩ : Fin (k + 3)) ∈
        (SimpleGraph.cycleGraph.cycle k).support :=
      SimpleGraph.cycleGraph.mem_support_cycle _
    have hmem : f ⟨2 * j.1 + 1, by omega⟩ ∈ w0.support := by
      rw [SimpleGraph.Walk.support_map]
      exact List.mem_map_of_mem hmem0
    have hfj : f ⟨2 * j.1 + 1, by omega⟩ = Sum.inr (parityCheckEquiv hm (Sum.inl j)) := by
      have hidx : (⟨(2 * j.1 + 1) / 2, by omega⟩ : Fin m) = j := by
        ext
        rw [Fin.val_mk]
        omega
      have hodd : (2 * j.1 + 1) % 2 ≠ 0 := by omega
      simp only [f, hodd, ↓reduceIte, hidx]
    rw [← hfj]
    change f ⟨2 * j.1 + 1, by omega⟩ ∈ (w0.copy hf0 hf0).support
    rwa [SimpleGraph.Walk.support_copy]

/-! ### Circular distance and consecutive columns of $\mathbf{C}$ -/

/-- Circular distance $\ell(i - j)$ on `Fin m`, equal to $\min((i - j) \bmod m, (j - i) \bmod m)$.
-/
def circDist {m : ℕ} (i j : Fin m) : ℕ :=
  min (i - j).val (j - i).val

/-- Defining equation for `Papers.arxiv_2501_19125.circDist`. -/
theorem circDist_def {m : ℕ} (i j : Fin m) :
    circDist i j = min (i - j).val (j - i).val :=
  rfl

@[simp]
theorem circDist_self {m : ℕ} (i : Fin m) : circDist i i = 0 := by
  have : NeZero m := ⟨(Fin.pos i).ne'⟩
  simp [circDist]

theorem circDist_comm {m : ℕ} (i j : Fin m) : circDist i j = circDist j i := by
  simp only [circDist, min_comm]

@[simp]
theorem circDist_eq_zero_iff {m : ℕ} {i j : Fin m} : circDist i j = 0 ↔ i = j := by
  have : NeZero m := ⟨(Fin.pos i).ne'⟩
  simp only [circDist, Nat.min_eq_zero_iff, Fin.val_eq_zero_iff, sub_eq_zero]
  exact ⟨fun h ↦ h.elim id Eq.symm, fun h ↦ Or.inl h⟩

/-- The circular distance on `Fin m` is at most $m / 2$. -/
theorem two_mul_circDist_le {m : ℕ} (i j : Fin m) : 2 * circDist i j ≤ m := by
  have : NeZero m := ⟨(Fin.pos i).ne'⟩
  by_cases hij : i = j
  · subst hij
    simp
  · have hne : (i - j).val ≠ 0 := fun h ↦ hij (sub_eq_zero.mp (Fin.ext h))
    have hsum : (i - j).val + (j - i).val = m := by
      have hneg : j - i = -(i - j) := (neg_sub i j).symm
      rw [hneg, Fin.val_neg']
      have hlt : (i - j).val < m := (i - j).2
      have hpos : 0 < (i - j).val := Nat.pos_of_ne_zero hne
      rw [Nat.mod_eq_of_lt (by omega : m - (i - j).val < m)]
      omega
    have hmin := Nat.min_le_left (i - j).val (j - i).val
    have hmin' := Nat.min_le_right (i - j).val (j - i).val
    rw [circDist]
    omega

/-- The circular distance on `Fin m` is strictly less than $m$ when $m > 0$. -/
theorem circDist_lt {m : ℕ} (i j : Fin m) : circDist i j < m := by
  have hm : 0 < m := Fin.pos i
  have h := two_mul_circDist_le i j
  omega

private lemma circNorm_add_le {m : ℕ} (x y : Fin m) :
    min (x + y).val (-(x + y)).val ≤ min x.val (-x).val + min y.val (-y).val := by
  have hm : 0 < m := Fin.pos x
  have : NeZero m := ⟨hm.ne'⟩
  have hadd : ∀ a b : Fin m, (a + b).val ≤ a.val + b.val := fun a b ↦ by
    rw [Fin.val_add]
    exact Nat.mod_le _ _
  have hmix : ∀ a b : Fin m, min (a - b).val (b - a).val ≤ a.val + b.val := fun a b ↦ by
    by_cases hba : b.val ≤ a.val
    · refine (Nat.min_le_left _ _).trans ?_
      rw [Fin.sub_val_of_le hba]
      omega
    · refine (Nat.min_le_right _ _).trans ?_
      rw [Fin.sub_val_of_le (Nat.le_of_not_ge hba)]
      omega
  by_cases hx : x.val ≤ (-x).val <;> by_cases hy : y.val ≤ (-y).val
  · rw [min_eq_left hx, min_eq_left hy]
    exact (Nat.min_le_left _ _).trans (hadd x y)
  · have hy' : (-y).val ≤ y.val := Nat.le_of_not_ge hy
    rw [min_eq_left hx, min_eq_right hy']
    have h1 : x - (-y) = x + y := sub_neg_eq_add x y
    have h2 : (-y) - x = -(x + y) := by abel
    have hm1 := hmix x (-y)
    rwa [h1, h2] at hm1
  · have hx' : (-x).val ≤ x.val := Nat.le_of_not_ge hx
    rw [min_eq_right hx', min_eq_left hy, add_comm (-x).val y.val]
    have h1 : y - (-x) = x + y := by abel
    have h2 : (-x) - y = -(x + y) := by abel
    have hm1 := hmix y (-x)
    rwa [h1, h2] at hm1
  · have hx' : (-x).val ≤ x.val := Nat.le_of_not_ge hx
    have hy' : (-y).val ≤ y.val := Nat.le_of_not_ge hy
    rw [min_eq_right hx', min_eq_right hy']
    refine (Nat.min_le_right _ _).trans ?_
    rw [neg_add]
    exact hadd (-x) (-y)

/-- Triangle inequality for the circular distance on `Fin m`. -/
theorem circDist_triangle {m : ℕ} (i j l : Fin m) :
    circDist i l ≤ circDist i j + circDist j l := by
  have : NeZero m := ⟨(Fin.pos i).ne'⟩
  have hid : i - l = (i - j) + (j - l) := by abel
  have h := circNorm_add_le (i - j) (j - l)
  simpa only [circDist, ← hid, neg_sub] using h

private lemma circulantTwoMatrix_mulVec_arc {m : ℕ} (a : Fin m) {d : ℕ} (hd : d < m) :
    ∃ x : Fin m → ZMod 2,
      circulantTwoMatrix m *ᵥ x = Pi.single a 1 + Pi.single (a + ⟨d, hd⟩) 1 ∧
        hammingNorm x = d := by
  let x : Fin m → ZMod 2 := fun j ↦ if (j - a).val < d then 1 else 0
  have hm : 0 < m := Fin.pos a
  have : NeZero m := ⟨hm.ne'⟩
  have hnorm : hammingNorm x = d := by
    have hfilt : (Finset.univ.filter fun j : Fin m ↦ x j ≠ 0).card =
        (Finset.univ.filter fun j : Fin m ↦ (j - a).val < d).card := by
      simp only [Finset.card_filter]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases h : (j - a).val < d <;> simp [x, h]
    rw [hammingNorm, hfilt]
    have heq : (Finset.univ.filter fun j : Fin m ↦ (j - a).val < d).card =
        (Finset.univ.filter fun u : Fin m ↦ u.val < d).card :=
      Finset.card_equiv (Equiv.subRight a) (fun j ↦ by simp)
    rw [heq]
    have hmap : (Finset.univ.filter fun u : Fin m ↦ u.val < d) =
        Finset.map ⟨Fin.castLE hd.le, Fin.castLE_injective hd.le⟩ Finset.univ := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
        Function.Embedding.coeFn_mk]
      constructor
      · intro hu
        exact ⟨⟨u.1, hu⟩, rfl⟩
      · rintro ⟨v, rfl⟩
        exact v.2
    rw [hmap, Finset.card_map, Finset.card_fin]
  refine ⟨x, ?_, hnorm⟩
  ext i
  rw [circulantTwoMatrix_mulVec_apply, Pi.add_apply]
  by_cases hd0 : d = 0
  · subst hd0
    simp [x, CharTwo.add_self_eq_zero]
  · have hd_pos : 0 < d := Nat.pos_of_ne_zero hd0
    have hne : a ≠ a + ⟨d, hd⟩ := by
      intro heq
      have hval := congrArg Fin.val (eq_sub_of_add_eq' heq.symm)
      rw [Fin.val_mk, sub_self, Fin.val_zero] at hval
      exact hd0 hval
    have hprev : ((i - 1) - a).val = if (i - a).val = 0 then m - 1 else (i - a).val - 1 := by
      have hsub : (i - 1) - a = (i - a) - 1 := by abel
      rw [hsub, Fin.val_sub, Fin.val_one']
      have hm1 : 1 < m := by omega
      rw [Nat.mod_eq_of_lt hm1]
      split_ifs with h0
      · simp [h0, Nat.mod_eq_of_lt (by omega : m - 1 < m)]
      · have hpos : 0 < (i - a).val := Nat.pos_of_ne_zero h0
        have heq : m - 1 + (i - a).val = ((i - a).val - 1) + m := by omega
        rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    dsimp only [x]
    by_cases hia : i = a
    · subst hia
      have hid : i ≠ i + ⟨d, hd⟩ := hne
      have h0lt : (i - i).val < d := by simp [hd_pos]
      have hnotlt : ¬ ((i - 1) - i).val < d := by
        rw [hprev]
        simp only [sub_self, Fin.val_zero, ↓reduceIte]
        omega
      have h1 : (if (i - i).val < d then (1 : ZMod 2) else 0) = 1 :=
        ite_eq_left_of_eq_true _ _ (eq_true h0lt)
      have h2 : (if ((i - 1) - i).val < d then (1 : ZMod 2) else 0) = 0 :=
        ite_eq_right_of_eq_false _ _ (eq_false hnotlt)
      rw [Pi.single_eq_same, Pi.single_eq_of_ne hid, add_zero, h1, h2, add_zero]
    · by_cases hiad : i = a + ⟨d, hd⟩
      · subst hiad
        have hdiff : ((a + ⟨d, hd⟩) - a).val = d := by
          simp
        have hda : a + ⟨d, hd⟩ ≠ a := hne.symm
        have hnotlt : ¬ ((a + ⟨d, hd⟩) - a).val < d := by rw [hdiff]; exact Nat.lt_irrefl d
        have hprev_lt : (((a + ⟨d, hd⟩) - 1) - a).val < d := by
          rw [hprev, hdiff]
          simp [hd0]
          omega
        have h1 : (if ((a + ⟨d, hd⟩) - a).val < d then (1 : ZMod 2) else 0) = 0 :=
          ite_eq_right_of_eq_false _ _ (eq_false hnotlt)
        have h2 : (if (((a + ⟨d, hd⟩) - 1) - a).val < d then (1 : ZMod 2) else 0) = 1 :=
          ite_eq_left_of_eq_true _ _ (eq_true hprev_lt)
        rw [Pi.single_eq_of_ne hda, Pi.single_eq_same, zero_add, h1, h2, zero_add]
      · have hnz : (i - a).val ≠ 0 := fun h ↦ hia (sub_eq_zero.mp (Fin.ext h))
        have hnd : (i - a).val ≠ d := by
          intro h
          apply hiad
          have : i - a = ⟨d, hd⟩ := Fin.ext h
          exact eq_add_of_sub_eq' (by simpa [add_comm] using this)
        rw [Pi.single_eq_of_ne hia, Pi.single_eq_of_ne hiad, add_zero]
        by_cases hlt : (i - a).val < d
        · have hlt1 : ((i - 1) - a).val < d := by
            rw [hprev]
            simp [hnz]
            omega
          have h1 : (if (i - a).val < d then (1 : ZMod 2) else 0) = 1 :=
            ite_eq_left_of_eq_true _ _ (eq_true hlt)
          have h2 : (if ((i - 1) - a).val < d then (1 : ZMod 2) else 0) = 1 :=
            ite_eq_left_of_eq_true _ _ (eq_true hlt1)
          rw [h1, h2]
          exact CharTwo.add_self_eq_zero 1
        · have hge1 : ¬ ((i - 1) - a).val < d := by
            rw [hprev]
            simp [hnz]
            omega
          have h1 : (if (i - a).val < d then (1 : ZMod 2) else 0) = 0 :=
            ite_eq_right_of_eq_false _ _ (eq_false hlt)
          have h2 : (if ((i - 1) - a).val < d then (1 : ZMod 2) else 0) = 0 :=
            ite_eq_right_of_eq_false _ _ (eq_false hge1)
          rw [h1, h2, add_zero]

/-- For any two rows $a, b \in \mathrm{Fin}\, m$, the vector $e_a + e_b \in \mathbb{F}_2^m$ is
a sum of $\ell(a - b)$ columns of $\mathbf{C}$. -/
theorem circDist_mulVec_circulantTwoMatrix {m : ℕ} (a b : Fin m) :
    ∃ x : Fin m → ZMod 2,
      circulantTwoMatrix m *ᵥ x = Pi.single a 1 + Pi.single b 1 ∧ hammingNorm x = circDist a b := by
  have : NeZero m := ⟨(Fin.pos a).ne'⟩
  have hd : circDist a b < m := circDist_lt a b
  by_cases hle : (b - a).val ≤ (a - b).val
  · have heq : circDist a b = (b - a).val := by
      rw [circDist, min_eq_right hle]
    have hab : a + ⟨circDist a b, hd⟩ = b := by
      have : (⟨circDist a b, hd⟩ : Fin m) = b - a := Fin.ext heq
      rw [this, add_sub_cancel]
    obtain ⟨x, hx, hwt⟩ := circulantTwoMatrix_mulVec_arc a hd
    rw [hab] at hx
    exact ⟨x, hx, hwt⟩
  · have hle' : (a - b).val ≤ (b - a).val := Nat.le_of_not_ge hle
    have heq : circDist a b = (a - b).val := by
      rw [circDist, min_eq_left hle']
    have hba : b + ⟨circDist a b, hd⟩ = a := by
      have : (⟨circDist a b, hd⟩ : Fin m) = a - b := Fin.ext heq
      rw [this, add_sub_cancel]
    obtain ⟨x, hx, hwt⟩ := circulantTwoMatrix_mulVec_arc b hd
    rw [hba, add_comm] at hx
    exact ⟨x, hx, hwt⟩

/-! ### Quasi-colliding partitions and Proposition 2 -/

/-- The binary indicator vector of a column subset `S : Finset (Fin k)`. -/
def indicatorWord (k : ℕ) (S : Finset (Fin k)) : Fin k → ZMod 2 :=
  fun j ↦ if j ∈ S then 1 else 0

/-- Defining equation for `Papers.arxiv_2501_19125.indicatorWord`. -/
theorem indicatorWord_def (k : ℕ) (S : Finset (Fin k)) :
    indicatorWord k S = fun j ↦ if j ∈ S then 1 else 0 :=
  rfl

@[simp]
theorem indicatorWord_apply (k : ℕ) (S : Finset (Fin k)) (j : Fin k) :
    indicatorWord k S j = if j ∈ S then 1 else 0 :=
  rfl

@[simp]
theorem hammingNorm_indicatorWord (k : ℕ) (S : Finset (Fin k)) :
    hammingNorm (indicatorWord k S) = S.card := by
  classical
  simp [hammingNorm, indicatorWord]

theorem indicatorWord_ne_zero_iff (k : ℕ) (S : Finset (Fin k)) :
    indicatorWord k S ≠ 0 ↔ S.Nonempty := by
  constructor
  · intro h
    by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty] at hne
    apply h
    ext j
    simp [hne]
  · rintro ⟨j, hj⟩ h0
    have h1 := congrFun h0 j
    simp [hj] at h1

theorem mulVec_indicatorWord {m k : ℕ} (M : Matrix (Fin m) (Fin k) (ZMod 2))
    (S : Finset (Fin k)) :
    M *ᵥ indicatorWord k S = ∑ j ∈ S, M.col j := by
  classical
  ext i
  simp [Matrix.mulVec, dotProduct, Finset.sum_ite_mem]

/-- A vector `v : Fin m → ZMod 2` admits a quasi-colliding partition of tolerance `t` if its
support can be partitioned into disjoint pairs `{i, j}` with `circDist i j ≤ t`. -/
def HasQuasiCollidingPartition {m : ℕ} (t : ℕ) (v : Fin m → ZMod 2) : Prop :=
  ∃ P : Finset (Sym2 (Fin m)),
    (∀ e ∈ P, ¬ e.IsDiag ∧ ∀ i ∈ e, ∀ j ∈ e, circDist i j ≤ t) ∧
    (P : Set (Sym2 (Fin m))).PairwiseDisjoint Sym2.toFinset ∧
    P.biUnion Sym2.toFinset = Finset.univ.filter fun i ↦ v i ≠ 0

/-- Unfolding `Papers.arxiv_2501_19125.HasQuasiCollidingPartition`. -/
theorem hasQuasiCollidingPartition_iff {m : ℕ} (t : ℕ) (v : Fin m → ZMod 2) :
    HasQuasiCollidingPartition t v ↔
      ∃ P : Finset (Sym2 (Fin m)),
        (∀ e ∈ P, ¬ e.IsDiag ∧ ∀ i ∈ e, ∀ j ∈ e, circDist i j ≤ t) ∧
        (P : Set (Sym2 (Fin m))).PairwiseDisjoint Sym2.toFinset ∧
        P.biUnion Sym2.toFinset = Finset.univ.filter fun i ↦ v i ≠ 0 :=
  Iff.rfl

private lemma zmod_two_ne_zero_eq_one (a : ZMod 2) (ha : a ≠ 0) : a = 1 := by
  fin_cases a
  · exact absurd rfl ha
  · rfl

private lemma pair_indicator_eq_sum_single {m : ℕ} {e : Sym2 (Fin m)} (hnd : ¬ e.IsDiag) :
    ∃ a b : Fin m, a ≠ b ∧ e = s(a, b) ∧
      (fun i : Fin m ↦ if i ∈ e then (1 : ZMod 2) else 0) = Pi.single a 1 + Pi.single b 1 := by
  induction e using Sym2.ind with
  | _ a b =>
    have hab : a ≠ b := by simpa [Sym2.mk_isDiag_iff] using hnd
    refine ⟨a, b, hab, rfl, ?_⟩
    ext i
    rw [Pi.add_apply]
    by_cases hia : i = a
    · subst hia
      simp [hab]
    · by_cases hib : i = b
      · subst hib
        simp [hia]
      · simp [hia, hib, Sym2.mem_iff]

/-- **Proposition 2**: if a nonempty set $S$ of columns of
$\mathbf{M}$ sums over $\mathbb{F}_2$ to a vector whose support partitions into quasi-colliding
pairs of tolerance $t$, then
$d_{\min}(\mathbf{H}) \le |S| + t \lfloor |S| r / 2 \rfloor$. -/
theorem prop_idea_of_proof {n m r t : ℕ} (hm : m ≤ n)
    {M : Matrix (Fin m) (Fin (n - m)) (ZMod 2)} (hM : IsStructuredLDPCMatrix M r)
    {S : Finset (Fin (n - m))} (hS : S.Nonempty)
    (hpart : HasQuasiCollidingPartition t (M *ᵥ indicatorWord (n - m) S)) :
    Set.hammingMinDist (structuredLDPCCode hm M : Set (Fin n → ZMod 2)) ≤
      S.card + t * (S.card * r / 2) := by
  classical
  rcases hpart with ⟨P, hP_prop, hP_disj, hP_union⟩
  let v := M *ᵥ indicatorWord (n - m) S
  have hv_norm : hammingNorm v = 2 * P.card := by
    have hcard : (Finset.univ.filter fun i : Fin m ↦ v i ≠ 0).card = 2 * P.card := by
      rw [← hP_union, Finset.card_biUnion hP_disj]
      calc
        ∑ e ∈ P, (Sym2.toFinset e).card = ∑ _e ∈ P, 2 :=
          Finset.sum_congr rfl fun e he ↦ Sym2.card_toFinset_of_not_isDiag e (hP_prop e he).1
        _ = P.card * 2 := by simp
        _ = 2 * P.card := Nat.mul_comm _ _
    simpa [hammingNorm] using hcard
  have hv_le : hammingNorm v ≤ S.card * r := by
    rw [show v = ∑ j ∈ S, M.col j from mulVec_indicatorWord M S]
    calc
      hammingNorm (∑ j ∈ S, M.col j) ≤ ∑ j ∈ S, hammingNorm (M.col j) :=
        hammingNorm_sum_le S (fun j ↦ M.col j)
      _ = ∑ _j ∈ S, r := Finset.sum_congr rfl fun j _ ↦ hM.hammingNorm_col j
      _ = S.card * r := by simp
  have hP_card : P.card ≤ S.card * r / 2 :=
    Nat.le_div_iff_mul_le (by omega) |>.mpr (by rw [Nat.mul_comm]; exact hv_norm ▸ hv_le)
  have hpair_word : ∀ e : Sym2 (Fin m), ∃ x : Fin m → ZMod 2,
      (e ∈ P → circulantTwoMatrix m *ᵥ x = (fun i ↦ if i ∈ e then 1 else 0) ∧
        hammingNorm x ≤ t) := fun e ↦ by
    by_cases he : e ∈ P
    · obtain ⟨hnd, hdist⟩ := hP_prop e he
      obtain ⟨a, b, _, he_eq, hsing⟩ := pair_indicator_eq_sum_single hnd
      obtain ⟨x, hxC, hwt⟩ := circDist_mulVec_circulantTwoMatrix a b
      refine ⟨x, fun _ ↦ ⟨?_, ?_⟩⟩
      · rw [hxC, ← hsing]
      · rw [hwt]
        exact hdist a (he_eq ▸ Sym2.mem_mk_left a b) b (he_eq ▸ Sym2.mem_mk_right a b)
    · exact ⟨0, fun h ↦ absurd h he⟩
  choose x hx using hpair_word
  let xC : Fin m → ZMod 2 := ∑ e ∈ P, x e
  have hxC_mul : circulantTwoMatrix m *ᵥ xC = v := by
    have hsum : circulantTwoMatrix m *ᵥ xC = ∑ e ∈ P, circulantTwoMatrix m *ᵥ x e := by
      change (circulantTwoMatrix m).mulVecLin (∑ e ∈ P, x e) =
        ∑ e ∈ P, (circulantTwoMatrix m).mulVecLin (x e)
      exact map_sum _ x P
    rw [hsum]
    ext i
    rw [Finset.sum_apply]
    have heval : ∀ e ∈ P, (circulantTwoMatrix m *ᵥ x e) i = if i ∈ e then 1 else 0 :=
      fun e he ↦ congrFun (hx e he).1 i
    rw [Finset.sum_congr rfl heval]
    by_cases hvi : v i = 0
    · have hin : i ∉ Finset.univ.filter (fun i ↦ v i ≠ 0) := by simp [hvi]
      rw [← hP_union, Finset.mem_biUnion] at hin
      push Not at hin
      have hzero : ∀ e ∈ P, (if i ∈ e then (1 : ZMod 2) else 0) = 0 := fun e he ↦ by
        have hnot : i ∉ e.toFinset := hin e he
        rw [Sym2.mem_toFinset] at hnot
        simp [hnot]
      rw [Finset.sum_eq_zero hzero, hvi]
    · have hin : i ∈ Finset.univ.filter (fun i ↦ v i ≠ 0) := by simp [hvi]
      rw [← hP_union, Finset.mem_biUnion] at hin
      obtain ⟨e₀, he₀, hie₀⟩ := hin
      rw [Finset.sum_eq_single e₀]
      · rw [Sym2.mem_toFinset] at hie₀
        simp [hie₀, zmod_two_ne_zero_eq_one (v i) hvi]
      · intro e he hne
        have hdisj := hP_disj he₀ he hne.symm
        have hnot : i ∉ e.toFinset := Finset.disjoint_left.mp hdisj hie₀
        rw [Sym2.mem_toFinset] at hnot
        simp [hnot]
      · intro habs
        exact absurd he₀ habs
  have hxC_norm : hammingNorm xC ≤ P.card * t := by
    calc
      hammingNorm (∑ e ∈ P, x e) ≤ ∑ e ∈ P, hammingNorm (x e) := hammingNorm_sum_le P x
      _ ≤ ∑ _e ∈ P, t := Finset.sum_le_sum fun e he ↦ (hx e he).2
      _ = P.card * t := by simp
  let w := splitToWord hm xC (indicatorWord (n - m) S)
  have hw_mem : w ∈ structuredLDPCCode hm M := by
    rw [structuredLDPCCode_def, splitToWord_mem_checkedBy_iff]
    exact hxC_mul
  have hw_ne : w ≠ 0 :=
    splitToWord_ne_zero_of_right hm xC ((indicatorWord_ne_zero_iff (n - m) S).mpr hS)
  have hmin : Set.hammingMinDist (structuredLDPCCode hm M : Set (Fin n → ZMod 2)) ≤
      hammingNorm w :=
    Set.hammingMinDist_le_hammingNorm (structuredLDPCCode hm M).zero_mem hw_mem hw_ne
  have hwt : hammingNorm w ≤ S.card + t * (S.card * r / 2) := by
    rw [hammingNorm_splitToWord, hammingNorm_indicatorWord]
    have hmul : P.card * t ≤ t * (S.card * r / 2) := by
      rw [Nat.mul_comm]
      exact Nat.mul_le_mul_left t hP_card
    omega
  exact hmin.trans hwt

/-- Real-valued corollary of `prop_idea_of_proof`:
$d_{\min} \le |S| + t |S| r / 2$ in $\mathbb{R}$. -/
theorem prop_idea_of_proof_real {n m r t : ℕ} (hm : m ≤ n)
    {M : Matrix (Fin m) (Fin (n - m)) (ZMod 2)} (hM : IsStructuredLDPCMatrix M r)
    {S : Finset (Fin (n - m))} (hS : S.Nonempty)
    (hpart : HasQuasiCollidingPartition t (M *ᵥ indicatorWord (n - m) S)) :
    (Set.hammingMinDist (structuredLDPCCode hm M : Set (Fin n → ZMod 2)) : ℝ) ≤
      (S.card : ℝ) + (t : ℝ) * (S.card : ℝ) * (r : ℝ) / 2 := by
  have hnat := prop_idea_of_proof hm hM hS hpart
  have hreal : (Set.hammingMinDist (structuredLDPCCode hm M : Set (Fin n → ZMod 2)) : ℝ) ≤
      ((S.card + t * (S.card * r / 2) : ℕ) : ℝ) := by exact_mod_cast hnat
  have hdiv : ((S.card * r / 2 : ℕ) : ℝ) ≤ (S.card : ℝ) * (r : ℝ) / 2 := by
    have hmul : 2 * (S.card * r / 2) ≤ S.card * r := Nat.mul_div_le (S.card * r) 2
    have hmul_r : 2 * ((S.card * r / 2 : ℕ) : ℝ) ≤ (S.card : ℝ) * (r : ℝ) := by exact_mod_cast hmul
    linarith
  calc
    (Set.hammingMinDist (structuredLDPCCode hm M : Set (Fin n → ZMod 2)) : ℝ)
        ≤ (S.card : ℝ) + (t : ℝ) * ((S.card * r / 2 : ℕ) : ℝ) := by
      simpa [Nat.cast_add, Nat.cast_mul] using hreal
    _ ≤ (S.card : ℝ) + (t : ℝ) * ((S.card : ℝ) * (r : ℝ) / 2) := by
      gcongr
    _ = (S.card : ℝ) + (t : ℝ) * (S.card : ℝ) * (r : ℝ) / 2 := by ring

/-! ### Rank / Singleton bound for small check counts -/

/-- For any $m \times n$ matrix `H` over `ZMod 2`, the minimum distance of `H.checkedBy` is at
most $m + 1$. -/
theorem hammingMinDist_checkedBy_le {m n : ℕ} (H : Matrix (Fin m) (Fin n) (ZMod 2)) :
    Set.hammingMinDist (H.checkedBy : Set (Fin n → ZMod 2)) ≤ m + 1 := by
  by_cases hbot : H.checkedBy = ⊥
  · rw [hbot, Submodule.bot_coe, Set.hammingMinDist_singleton]
    omega
  · have hsing := TauCeti.finrank_add_hammingMinDist_le_card_add_one hbot
    rw [Matrix.finrank_checkedBy, Fintype.card_fin] at hsing
    have hrank : H.rank ≤ m := by
      simpa only [Fintype.card_fin] using H.rank_le_card_height
    have hrank_n : H.rank ≤ n := by
      simpa only [Fintype.card_fin] using H.rank_le_card_width
    omega

end Papers.arxiv_2501_19125
