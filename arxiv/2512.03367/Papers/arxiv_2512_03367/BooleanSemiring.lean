module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Weixi Chen, Mee Seong Im, Mikhail Khovanov,
   Catherine Lillja, Nicolas Rugo, "Pairs of eventually constant maps and nilpotent pairs",
   arXiv:2512.03367 (v1), https://arxiv.org/abs/2512.03367v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Algebra.Semimodule.Boolean
public import PaperLib.Combinatorics.Digraph.Acyclic
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.RingTheory.Nilpotent.Defs
public import Mathlib.SetTheory.Cardinal.Finite

import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Nilpotent Endomorphisms and Matrices over the Boolean Semiring

This module formalizes the enumeration and structural characterization of nilpotent matrices in
$M_n(\mathbb{B})$ and nilpotent endomorphisms of the free $\mathbb{B}$-semimodule $\mathbb{B}^n$
over the two-element Boolean semiring `BoolSemifield` ($\mathbb{B} = \{0, 1\}$ with $1 + 1 = 1$),
proved under standard Lean axioms:

1. **Free $\mathbb{B}$-semimodule endomorphisms and walk-power characterization**:
   `BoolSemifield`-algebra and semiring equivalences `boolMatrixEndAlgEquiv` and
   `boolMatrixEndRingEquiv` identifying `Matrix (Fin n) (Fin n) BoolSemifield` with
   `Module.End BoolSemifield (Fin n → BoolSemifield)`, the subtype `NilpotentBoolMatrix n` of
   nilpotent $n \times n$ Boolean matrices and its equivalence `nilpotentBoolMatrixEquivEnd` with
   nilpotent linear endomorphisms `NilpotentBoolEnd n` of $\mathbb{B}^n$, and the directed-walk
   characterization `boolMatrix_pow_apply_eq_one_iff` of entries of powers `(A ^ k) i j` over
   `BoolSemifield`.
2. **Cycle-free characterization and sharp nilpotency index bound**:
   oriented cycles of $1$-entries (`IsEntryCycle`, `HasEntryCycle`) and their equivalence with
   positive-length closed entry walks (`hasEntryCycle_iff_exists_closed_walk`), diagonal
   persistence (`diag_pow_eq_one_of_diag_eq_one`) and diagonal entries produced by entry $k$-cycles
   (`pow_diag_eq_one_of_isEntryCycle`), vanishing of diagonal entries
   (`diag_eq_zero_of_isNilpotent`) and exclusion of $2$-cycles (`symm_eq_zero_of_isNilpotent`),
   equivalence of nilpotency with absence of oriented cycles of $1$'s
   (`isNilpotent_boolMatrix_iff_not_hasEntryCycle`, `isNilpotent_boolMatrix_iff_no_cycle`), and
   `pow_eq_zero_of_isNilpotent` (`IsNilpotent A → A ^ n = 0`) together with its sharpness witness
   `shiftBoolMatrix_pow_pred_ne_zero` for all $n \ge 1$ and a $3 \times 3$ cycle witness showing
   that vanishing diagonal and asymmetry do not suffice when $n \ge 3$.
3. **Bijection between nilpotent Boolean matrices and labeled DAGs**:
   the canonical adjacency duality (`digraphOfBoolMatrix`, `boolMatrixOfDigraph`,
   `boolMatrixEquivDigraph`) assigning to $G$ on `Fin n` the matrix $A$ with
   $A_{ij} = 1 \leftrightarrow G.\mathrm{Adj}\ j\ i$, positive-power reachability duality
   `exists_pos_pow_eq_one_iff_transGen`, acyclicity equivalence
   `isAcyclic_digraphOfBoolMatrix_iff_isNilpotent`, and the bijection
   `nilpotentBoolMatrixEquivDAG` between `NilpotentBoolMatrix n` and
   `{G : Digraph (Fin n) // G.IsAcyclic}`.
4. **Robinson's signed recurrence relation and OEIS A003024 benchmarks**:
   the cardinality `nilpotentBoolMatrixCount n = Nat.card (NilpotentBoolMatrix n)`, source-subset
   decomposition `dagWithSourcesEquiv` and exact count `card_dag_with_sources` of DAGs whose source
   set contains a prescribed vertex subset $S \subseteq \mathrm{Fin}\ n$, alternating inclusion
   cancellation via existence of sources in nonempty finite DAGs, Robinson's signed recurrence
   `nilpotentBoolMatrixCount_recurrence` for all $n \ge 1$ together with base value
   `nilpotentBoolMatrixCount_zero`, and verified values $a_0 = 1$, $a_1 = 1$, $a_2 = 3$,
   $a_3 = 25$, $a_4 = 543$.

## Main declarations

* `Papers.arxiv_2512_03367.NilpotentBoolMatrix`, `Papers.arxiv_2512_03367.NilpotentBoolEnd`,
  `Papers.arxiv_2512_03367.boolMatrixEndAlgEquiv`,
  `Papers.arxiv_2512_03367.boolMatrixEndRingEquiv`,
  `Papers.arxiv_2512_03367.nilpotentBoolMatrixEquivEnd`
* `Papers.arxiv_2512_03367.boolMatrix_mul_apply_eq_one_iff`,
  `Papers.arxiv_2512_03367.boolMatrix_pow_apply_eq_one_iff`,
  `Papers.arxiv_2512_03367.boolMatrix_pow_eq_zero_iff`
* `Papers.arxiv_2512_03367.IsEntryCycle`, `Papers.arxiv_2512_03367.HasEntryCycle`,
  `Papers.arxiv_2512_03367.diag_eq_zero_of_isNilpotent`,
  `Papers.arxiv_2512_03367.symm_eq_zero_of_isNilpotent`,
  `Papers.arxiv_2512_03367.isNilpotent_boolMatrix_iff_not_hasEntryCycle`,
  `Papers.arxiv_2512_03367.isNilpotent_boolMatrix_iff_no_cycle`,
  `Papers.arxiv_2512_03367.pow_eq_zero_of_isNilpotent`,
  `Papers.arxiv_2512_03367.isNilpotent_boolMatrix_iff_pow_eq_zero`
* `Papers.arxiv_2512_03367.digraphOfBoolMatrix`, `Papers.arxiv_2512_03367.boolMatrixOfDigraph`,
  `Papers.arxiv_2512_03367.boolMatrixEquivDigraph`,
  `Papers.arxiv_2512_03367.nilpotentBoolMatrixEquivDAG`
* `Papers.arxiv_2512_03367.nilpotentBoolMatrixCount`,
  `Papers.arxiv_2512_03367.nilpotentBoolMatrixCount_zero`,
  `Papers.arxiv_2512_03367.nilpotentBoolMatrixCount_recurrence`,
  `Papers.arxiv_2512_03367.nilpotentBoolMatrixCount_one`,
  `Papers.arxiv_2512_03367.nilpotentBoolMatrixCount_two`,
  `Papers.arxiv_2512_03367.nilpotentBoolMatrixCount_three`,
  `Papers.arxiv_2512_03367.nilpotentBoolMatrixCount_four`

## Source correspondence

* `main.tex` (`arXiv:2512.03367v1`), Section 4
  (`\label{section_enumeration_Bool_semiring}`, lines 981–1028):
  * Lines 984–986 & 1027 (Boolean matrix semiring $M_n(\mathbb{B})$, $\mathcal{N}_n(\mathbb{B})$,
    and bijection with endomorphisms of the free $\mathbb{B}$-semimodule $\mathbb{B}^n$):
    `boolMatrixEndAlgEquiv`, `boolMatrixEndRingEquiv`, `NilpotentBoolMatrix`, `NilpotentBoolEnd`,
    `nilpotentBoolMatrixEquivEnd`.
  * Unlabelled Lemma & Proof (lines 989–996, vanishing diagonal, exclusion of $2$-cycles,
    oriented-cycle criterion, and $A^n = 0$):
    `diag_pow_eq_one_of_diag_eq_one`, `pow_diag_eq_one_of_isEntryCycle`,
    `diag_eq_zero_of_isNilpotent`, `symm_eq_zero_of_isNilpotent`,
    `isNilpotent_boolMatrix_iff_not_hasEntryCycle`, `isNilpotent_boolMatrix_iff_no_cycle`,
    `pow_eq_zero_of_isNilpotent`, `isNilpotent_boolMatrix_iff_pow_eq_zero`.
  * Corollary 4.2 (`\label{prop_nilp_boolean_semiring}`, lines 999–1007, bijection between
    $\mathcal{N}_n(\mathbb{B})$ and DAGs on $n$ ordered vertices via $A_{ij} = 1 \iff j \to i$):
    `digraphOfBoolMatrix`, `boolMatrixOfDigraph`, `boolMatrixEquivDigraph`,
    `nilpotentBoolMatrixEquivDAG`.
  * Corollary 4.3 (`\label{lemma_Boolean_nilpotent}` and
    `\label{eqn_recurrence_reln_nilpot_Bool}`, lines 1010–1025, recurrence for
    $a_n = |\mathcal{N}_n(\mathbb{B})|$):
    `nilpotentBoolMatrixCount`, `nilpotentBoolMatrixCount_zero`,
    `nilpotentBoolMatrixCount_recurrence`, plus OEIS A003024 evaluations
    `nilpotentBoolMatrixCount_one`, `nilpotentBoolMatrixCount_two`,
    `nilpotentBoolMatrixCount_three`, `nilpotentBoolMatrixCount_four`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2512_03367

open Relation
open scoped Matrix

/-! ### Boolean Matrices, Free Semimodule Endomorphisms, and Entry Walks -/

section EndomorphismsAndWalks

/-- The set $\mathcal{N}_n(\mathbb{B})$ of nilpotent $n \times n$ matrices over the Boolean
semiring `BoolSemifield`, represented as a subtype of `Matrix (Fin n) (Fin n) BoolSemifield`. -/
abbrev NilpotentBoolMatrix (n : ℕ) : Type :=
  {A : Matrix (Fin n) (Fin n) BoolSemifield // IsNilpotent A}

/-- The type of nilpotent `BoolSemifield`-linear endomorphisms of the free `BoolSemifield`-module
`Fin n → BoolSemifield`. -/
abbrev NilpotentBoolEnd (n : ℕ) : Type :=
  {f : Module.End BoolSemifield (Fin n → BoolSemifield) // IsNilpotent f}

/-- The canonical `BoolSemifield`-algebra equivalence between $n \times n$ Boolean matrices
`Matrix (Fin n) (Fin n) BoolSemifield` and linear endomorphisms of the free `BoolSemifield`-module
`Fin n → BoolSemifield`. -/
def boolMatrixEndAlgEquiv (n : ℕ) :
    Matrix (Fin n) (Fin n) BoolSemifield ≃ₐ[BoolSemifield]
      Module.End BoolSemifield (Fin n → BoolSemifield) :=
  Matrix.toLinAlgEquiv'
/-- Definitional unfolding of `boolMatrixEndAlgEquiv`. -/
lemma boolMatrixEndAlgEquiv_def (n : ℕ) : boolMatrixEndAlgEquiv n = Matrix.toLinAlgEquiv' := by rfl
@[simp] theorem boolMatrixEndAlgEquiv_apply (n : ℕ) (A : Matrix (Fin n) (Fin n) BoolSemifield)
    (v : Fin n → BoolSemifield) : boolMatrixEndAlgEquiv n A v = A *ᵥ v := by rfl
@[simp] theorem boolMatrixEndAlgEquiv_symm_apply (n : ℕ)
    (f : Module.End BoolSemifield (Fin n → BoolSemifield)) (i j : Fin n) :
    (boolMatrixEndAlgEquiv n).symm f i j = f (Pi.single j 1) i := by rfl

/-- The semiring isomorphism between $M_n(\mathbb{B})$ and
$\mathrm{End}_{\mathbb{B}}(\mathbb{B}^n)$. -/
def boolMatrixEndRingEquiv (n : ℕ) :
    Matrix (Fin n) (Fin n) BoolSemifield ≃+*
      Module.End BoolSemifield (Fin n → BoolSemifield) :=
  (boolMatrixEndAlgEquiv n).toRingEquiv
/-- Definitional unfolding of `boolMatrixEndRingEquiv`. -/
lemma boolMatrixEndRingEquiv_def (n : ℕ) :
    boolMatrixEndRingEquiv n = (boolMatrixEndAlgEquiv n).toRingEquiv := by rfl
@[simp] theorem boolMatrixEndRingEquiv_apply (n : ℕ) (A : Matrix (Fin n) (Fin n) BoolSemifield) :
    boolMatrixEndRingEquiv n A = boolMatrixEndAlgEquiv n A := by rfl
@[simp] theorem boolMatrixEndRingEquiv_symm_apply (n : ℕ)
    (f : Module.End BoolSemifield (Fin n → BoolSemifield)) :
    (boolMatrixEndRingEquiv n).symm f = (boolMatrixEndAlgEquiv n).symm f := by rfl

/-- A Boolean matrix `A` is nilpotent if and only if its associated linear endomorphism of
`Fin n → BoolSemifield` is nilpotent. -/
@[simp] theorem isNilpotent_boolMatrixEndAlgEquiv_iff {n : ℕ}
    (A : Matrix (Fin n) (Fin n) BoolSemifield) :
    IsNilpotent (boolMatrixEndAlgEquiv n A) ↔ IsNilpotent A := by
  refine ⟨fun ⟨k, hk⟩ ↦ ⟨k, (boolMatrixEndAlgEquiv n).injective ?_⟩,
    fun ⟨k, hk⟩ ↦ ⟨k, by rw [← map_pow, hk, map_zero]⟩⟩
  rw [map_pow, hk, map_zero]

/-- The canonical bijection between nilpotent $n \times n$ Boolean matrices and nilpotent linear
endomorphisms of the free `BoolSemifield`-semimodule `Fin n → BoolSemifield`. -/
def nilpotentBoolMatrixEquivEnd (n : ℕ) :
    NilpotentBoolMatrix n ≃ NilpotentBoolEnd n where
  toFun A := ⟨boolMatrixEndAlgEquiv n A.1, (isNilpotent_boolMatrixEndAlgEquiv_iff A.1).mpr A.2⟩
  invFun f := ⟨(boolMatrixEndAlgEquiv n).symm f.1, by
    have hf : IsNilpotent (boolMatrixEndAlgEquiv n ((boolMatrixEndAlgEquiv n).symm f.1)) := by
      simpa using f.2
    exact (isNilpotent_boolMatrixEndAlgEquiv_iff _).mp hf⟩
  left_inv A := Subtype.ext ((boolMatrixEndAlgEquiv n).symm_apply_apply A.1)
  right_inv f := Subtype.ext ((boolMatrixEndAlgEquiv n).apply_symm_apply f.1)
@[simp] theorem nilpotentBoolMatrixEquivEnd_apply_coe (n : ℕ) (A : NilpotentBoolMatrix n) :
    (nilpotentBoolMatrixEquivEnd n A).1 = boolMatrixEndAlgEquiv n A.1 := by rfl
@[simp] theorem nilpotentBoolMatrixEquivEnd_symm_apply_coe (n : ℕ) (f : NilpotentBoolEnd n) :
    ((nilpotentBoolMatrixEquivEnd n).symm f).1 = (boolMatrixEndAlgEquiv n).symm f.1 := by rfl

private lemma boolSemifield_mul_eq_one_iff {a b : BoolSemifield} :
    a * b = 1 ↔ a = 1 ∧ b = 1 := by
  rcases BoolSemifield.eq_zero_or_eq_one a with rfl | rfl <;>
    rcases BoolSemifield.eq_zero_or_eq_one b with rfl | rfl <;> simp
private lemma boolSemifield_finset_sum_eq_one_iff {α : Type*} (s : Finset α)
    (f : α → BoolSemifield) : ∑ x ∈ s, f x = 1 ↔ ∃ x ∈ s, f x = 1 := by
  rw [← BoolSemifield.ne_zero_iff_eq_one, ne_eq, Finset.sum_eq_zero_iff_of_isZeroSumFree]
  push Not; simp_rw [BoolSemifield.ne_zero_iff_eq_one]

/-- Entrywise characterization of Boolean matrix multiplication: `(A * B) i j = 1` if and only if
there is an intermediate index `m` with `A i m = 1` and `B m j = 1`. -/
theorem boolMatrix_mul_apply_eq_one_iff {α β γ : Type*} [Fintype β]
    (A : Matrix α β BoolSemifield) (B : Matrix β γ BoolSemifield) (i : α) (j : γ) :
    (A * B) i j = 1 ↔ ∃ m : β, A i m = 1 ∧ B m j = 1 := by
  rw [Matrix.mul_apply, boolSemifield_finset_sum_eq_one_iff]
  simp_rw [Finset.mem_univ, true_and, boolSemifield_mul_eq_one_iff]

/-- Entrywise vanishing characterization of Boolean matrix multiplication. -/
theorem boolMatrix_mul_apply_eq_zero_iff {α β γ : Type*} [Fintype β]
    (A : Matrix α β BoolSemifield) (B : Matrix β γ BoolSemifield) (i : α) (j : γ) :
    (A * B) i j = 0 ↔ ∀ m : β, A i m = 0 ∨ B m j = 0 := by
  rw [← BoolSemifield.ne_one_iff_eq_zero, ne_eq, boolMatrix_mul_apply_eq_one_iff]
  constructor
  · intro h m
    rcases BoolSemifield.eq_zero_or_eq_one (A i m) with hA | hA
    · exact Or.inl hA
    · rcases BoolSemifield.eq_zero_or_eq_one (B m j) with hB | hB
      · exact Or.inr hB
      · exact False.elim (h ⟨m, hA, hB⟩)
  · rintro h ⟨m, hA, hB⟩
    rcases h m with hA0 | hB0
    · exact zero_ne_one (hA0.symm.trans hA)
    · exact zero_ne_one (hB0.symm.trans hB)

/-- Directed-walk characterization of matrix powers over `BoolSemifield`: `(A ^ k) i j = 1` if and
only if there exists a sequence of `k + 1` indices starting at `i` and ending at `j` whose
consecutive steps all have entry `1` in `A`. -/
theorem boolMatrix_pow_apply_eq_one_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι BoolSemifield) (k : ℕ) (i j : ι) :
    (A ^ k) i j = 1 ↔
      ∃ v : Fin (k + 1) → ι, v 0 = i ∧ v (Fin.last k) = j ∧
        ∀ t : Fin k, A (v t.castSucc) (v t.succ) = 1 := by
  induction k generalizing j with
  | zero =>
    rw [pow_zero, Matrix.one_apply]
    refine ⟨fun h ↦ ?_, fun ⟨v, hv0, hvl, _⟩ ↦ ?_⟩
    · have hij : i = j := by by_contra hne; simp [hne] at h
      exact ⟨fun _ ↦ i, rfl, hij, fun t ↦ Fin.elim0 t⟩
    · have hij : i = j := hv0.symm.trans ((congrArg v (rfl : (0 : Fin 1) = Fin.last 0)).trans hvl)
      simp [hij]
  | succ k ih =>
    rw [pow_succ, boolMatrix_mul_apply_eq_one_iff]
    constructor
    · rintro ⟨m, hm, hmj⟩
      obtain ⟨w, hw0, hwl, hstep⟩ := (ih m).mp hm
      refine ⟨(Fin.snoc w j : Fin (k + 2) → ι), ?_, by simp, fun t ↦ ?_⟩
      · have h0 : (0 : Fin (k + 2)) = (0 : Fin (k + 1)).castSucc := rfl
        rw [h0, Fin.snoc_castSucc, hw0]
      · refine Fin.lastCases ?_ ?_ t
        · rw [Fin.snoc_castSucc, hwl, Fin.succ_last, Fin.snoc_last]; exact hmj
        · intro s
          have hs2 : (Fin.snoc w j : Fin (k + 2) → ι) s.castSucc.succ = w s.succ := by
            rw [Fin.succ_castSucc, Fin.snoc_castSucc]
          rw [Fin.snoc_castSucc, hs2]; exact hstep s
    · rintro ⟨v, hv0, hvl, hstep⟩
      refine ⟨v (Fin.last k).castSucc, (ih _).mpr ⟨fun s ↦ v s.castSucc, hv0, rfl, fun s ↦ ?_⟩, ?_⟩
      · have hstep_s := hstep s.castSucc; rwa [Fin.succ_castSucc] at hstep_s
      · have hlast := hstep (Fin.last k); rwa [Fin.succ_last, hvl] at hlast

/-- Nonzero entry characterization of powers `(A ^ k) i j` over `BoolSemifield`. -/
theorem boolMatrix_pow_apply_ne_zero_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι BoolSemifield) (k : ℕ) (i j : ι) :
    (A ^ k) i j ≠ 0 ↔
      ∃ v : Fin (k + 1) → ι, v 0 = i ∧ v (Fin.last k) = j ∧
        ∀ t : Fin k, A (v t.castSucc) (v t.succ) = 1 := by
  rw [BoolSemifield.ne_zero_iff_eq_one, boolMatrix_pow_apply_eq_one_iff]

/-- Vanishing characterization of `A ^ k` over `BoolSemifield`: `A ^ k = 0` if and only if no
sequence of `k + 1` indices has `1` along all `k` consecutive steps of `A`. -/
theorem boolMatrix_pow_eq_zero_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι BoolSemifield) (k : ℕ) :
    A ^ k = 0 ↔ ¬ ∃ v : Fin (k + 1) → ι, ∀ t : Fin k, A (v t.castSucc) (v t.succ) = 1 := by
  constructor
  · rintro h ⟨v, hv⟩
    have h1 : (A ^ k) (v 0) (v (Fin.last k)) = 1 :=
      (boolMatrix_pow_apply_eq_one_iff A k (v 0) (v (Fin.last k))).mpr ⟨v, rfl, rfl, hv⟩
    rw [h, Matrix.zero_apply] at h1
    exact zero_ne_one h1
  · intro h
    refine Matrix.ext fun i j ↦ ?_
    rw [Matrix.zero_apply, ← BoolSemifield.ne_one_iff_eq_zero, ne_eq,
      boolMatrix_pow_apply_eq_one_iff]
    exact fun ⟨v, _, _, hv⟩ ↦ h ⟨v, hv⟩

end EndomorphismsAndWalks

/-! ### Oriented Cycles of `1`-Entries and Characterization of Nilpotency -/

section EntryCyclesAndNilpotency

/-- A sequence `idx : Fin k → ι` of positive length `k > 0` forms an oriented cycle of `1`-entries
in `A` if `A (idx t) (idx ((t + 1) mod k)) = 1` for every `t : Fin k`. -/
def IsEntryCycle {ι : Type*} (A : Matrix ι ι BoolSemifield) {k : ℕ} (hk : 0 < k)
    (idx : Fin k → ι) : Prop :=
  ∀ t : Fin k, A (idx t) (idx ⟨(t.1 + 1) % k, Nat.mod_lt _ hk⟩) = 1
/-- Definitional unfolding of `IsEntryCycle`. -/
lemma isEntryCycle_def {ι : Type*} (A : Matrix ι ι BoolSemifield) {k : ℕ} (hk : 0 < k)
    (idx : Fin k → ι) :
    IsEntryCycle A hk idx =
      ∀ t : Fin k, A (idx t) (idx ⟨(t.1 + 1) % k, Nat.mod_lt _ hk⟩) = 1 := by rfl

/-- A Boolean matrix `A` contains an oriented cycle of `1`-entries if it admits an `IsEntryCycle`
of some positive length `k > 0`. -/
def HasEntryCycle {ι : Type*} (A : Matrix ι ι BoolSemifield) : Prop :=
  ∃ (k : ℕ) (hk : 0 < k) (idx : Fin k → ι), IsEntryCycle A hk idx
/-- Definitional unfolding of `HasEntryCycle`. -/
lemma hasEntryCycle_def {ι : Type*} (A : Matrix ι ι BoolSemifield) :
    HasEntryCycle A = ∃ (k : ℕ) (hk : 0 < k) (idx : Fin k → ι), IsEntryCycle A hk idx := by rfl
private lemma closed_walk_of_isEntryCycle {ι : Type*} {A : Matrix ι ι BoolSemifield} {k : ℕ}
    (hk : 0 < k) {idx : Fin k → ι} (hcyc : IsEntryCycle A hk idx) :
    ∃ v : Fin (k + 1) → ι, v 0 = idx ⟨0, hk⟩ ∧ v (Fin.last k) = idx ⟨0, hk⟩ ∧
      ∀ t : Fin k, A (v t.castSucc) (v t.succ) = 1 := by
  refine ⟨(Fin.snoc idx (idx ⟨0, hk⟩) : Fin (k + 1) → ι), ?_, by simp, fun t ↦ ?_⟩
  · have h0 : (0 : Fin (k + 1)) = (⟨0, hk⟩ : Fin k).castSucc := rfl
    rw [h0, Fin.snoc_castSucc]
  · rw [Fin.snoc_castSucc]
    by_cases hlt : t.1 + 1 < k
    · have hsucc : t.succ = (⟨t.1 + 1, hlt⟩ : Fin k).castSucc := Fin.ext rfl
      have hmod : (⟨t.1 + 1, hlt⟩ : Fin k) = ⟨(t.1 + 1) % k, Nat.mod_lt _ hk⟩ :=
        Fin.ext (Nat.mod_eq_of_lt hlt).symm
      rw [hsucc, Fin.snoc_castSucc, hmod]; exact hcyc t
    · have heq : t.1 + 1 = k := by omega
      have hsucc : t.succ = Fin.last k := Fin.ext heq
      have hmod : (⟨0, hk⟩ : Fin k) = ⟨(t.1 + 1) % k, Nat.mod_lt _ hk⟩ := Fin.ext (by simp [heq])
      rw [hsucc, Fin.snoc_last, hmod]; exact hcyc t

/-- Equivalence between modular `k`-cycles `IsEntryCycle` and positive-length closed entry walks
`v : Fin (k + 1) → ι` with `v 0 = v (Fin.last k)`. -/
theorem hasEntryCycle_iff_exists_closed_walk {ι : Type*} (A : Matrix ι ι BoolSemifield) :
    HasEntryCycle A ↔
      ∃ k > 0, ∃ v : Fin (k + 1) → ι,
        v 0 = v (Fin.last k) ∧ ∀ t : Fin k, A (v t.castSucc) (v t.succ) = 1 := by
  constructor
  · rintro ⟨k, hk, idx, hcyc⟩
    obtain ⟨v, hv0, hvl, hstep⟩ := closed_walk_of_isEntryCycle hk hcyc
    exact ⟨k, hk, v, hv0.trans hvl.symm, hstep⟩
  · rintro ⟨k, hk, v, hclosed, hstep⟩
    refine ⟨k, hk, fun t ↦ v t.castSucc, fun t ↦ ?_⟩
    dsimp only
    by_cases hlt : t.1 + 1 < k
    · have hmod : (⟨(t.1 + 1) % k, Nat.mod_lt _ hk⟩ : Fin k).castSucc = t.succ :=
        Fin.ext (Nat.mod_eq_of_lt hlt)
      rw [hmod]; exact hstep t
    · have heq : t.1 + 1 = k := by omega
      have hmod : (⟨(t.1 + 1) % k, Nat.mod_lt _ hk⟩ : Fin k).castSucc = 0 :=
        Fin.ext (by change (t.1 + 1) % k = 0; simp [heq])
      have hsucc : Fin.last k = t.succ := Fin.ext heq.symm
      rw [hmod, hclosed, hsucc]; exact hstep t

/-- A `1` on the diagonal of a Boolean matrix `A` remains `1` on the diagonal in every power
`A ^ k`. -/
theorem diag_pow_eq_one_of_diag_eq_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι BoolSemifield} {i : ι} (hii : A i i = 1) (k : ℕ) : (A ^ k) i i = 1 :=
  (boolMatrix_pow_apply_eq_one_iff A k i i).mpr ⟨fun _ ↦ i, rfl, rfl, fun _ ↦ hii⟩

/-- An oriented `k`-cycle of `1`-entries in `A` produces `1` on the diagonal of `A ^ k` at its
starting index. -/
theorem pow_diag_eq_one_of_isEntryCycle {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι BoolSemifield} {k : ℕ} (hk : 0 < k) {idx : Fin k → ι}
    (hcyc : IsEntryCycle A hk idx) : (A ^ k) (idx ⟨0, hk⟩) (idx ⟨0, hk⟩) = 1 := by
  obtain ⟨v, hv0, hvl, hstep⟩ := closed_walk_of_isEntryCycle hk hcyc
  exact (boolMatrix_pow_apply_eq_one_iff A k _ _).mpr ⟨v, hv0, hvl, hstep⟩

/-- No nilpotent Boolean matrix can contain an oriented cycle of `1`-entries. -/
theorem not_hasEntryCycle_of_isNilpotent {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι BoolSemifield} (hA : IsNilpotent A) : ¬ HasEntryCycle A := by
  rintro ⟨k, hk, idx, hcyc⟩
  obtain ⟨m, hm⟩ := hA
  have hdiag : ((A ^ k) ^ m) (idx ⟨0, hk⟩) (idx ⟨0, hk⟩) = 1 :=
    diag_pow_eq_one_of_diag_eq_one (pow_diag_eq_one_of_isEntryCycle hk hcyc) m
  have hzero : (A ^ k) ^ m = 0 := by rw [← pow_mul, mul_comm, pow_mul, hm, zero_pow hk.ne']
  rw [hzero, Matrix.zero_apply] at hdiag
  exact zero_ne_one hdiag

/-- Every diagonal entry of a nilpotent Boolean matrix vanishes. -/
theorem diag_eq_zero_of_isNilpotent {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι BoolSemifield} (hA : IsNilpotent A) (i : ι) : A i i = 0 := by
  rw [← BoolSemifield.ne_one_iff_eq_zero]
  exact fun hii ↦ not_hasEntryCycle_of_isNilpotent hA ⟨1, Nat.one_pos, fun _ ↦ i, fun _ ↦ hii⟩

/-- Every nilpotent Boolean matrix has asymmetric `1`-entries: if `A i j = 1`, then `A j i = 0`. -/
theorem symm_eq_zero_of_isNilpotent {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι BoolSemifield} (hA : IsNilpotent A) {i j : ι} (hij : A i j = 1) :
    A j i = 0 := by
  rw [← BoolSemifield.ne_one_iff_eq_zero]
  intro hji
  refine not_hasEntryCycle_of_isNilpotent hA ⟨2, Nat.zero_lt_two, ![i, j], fun t ↦ ?_⟩
  fin_cases t <;> simpa using ‹_›
/-- On `NilpotentBoolMatrix n`, all diagonal entries are `0`. -/
@[simp] theorem NilpotentBoolMatrix.diag_eq_zero {n : ℕ} (A : NilpotentBoolMatrix n) (i : Fin n) :
    A.1 i i = 0 :=
  diag_eq_zero_of_isNilpotent A.2 i
/-- On `NilpotentBoolMatrix n`, `A i j = 1` forces `A j i = 0`. -/
theorem NilpotentBoolMatrix.symm_eq_zero {n : ℕ} (A : NilpotentBoolMatrix n) {i j : Fin n}
    (hij : A.1 i j = 1) : A.1 j i = 0 :=
  symm_eq_zero_of_isNilpotent A.2 hij

/-- If a Boolean matrix `A` on a finite index type `ι` has no oriented cycles of `1`-entries, then
`A ^ Fintype.card ι = 0` by the pigeonhole principle on walks of `Fintype.card ι + 1` vertices. -/
theorem pow_card_eq_zero_of_not_hasEntryCycle {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι BoolSemifield} (hA : ¬ HasEntryCycle A) : A ^ Fintype.card ι = 0 := by
  rw [boolMatrix_pow_eq_zero_iff]
  rintro ⟨v, hv⟩
  have hlt : Fintype.card ι < Fintype.card (Fin (Fintype.card ι + 1)) := by simp
  obtain ⟨a, b, hab, hvab⟩ := Fintype.exists_ne_map_eq_of_card_lt v hlt
  have extractCycle : ∀ x y : Fin (Fintype.card ι + 1), x < y → v x = v y → HasEntryCycle A := by
    intro x y hxy hvxvy
    let k : ℕ := y.1 - x.1
    have hk : 0 < k := by have hlt_val : x.1 < y.1 := hxy; omega
    have hy_le : y.1 ≤ Fintype.card ι := Nat.le_of_lt_succ y.isLt
    let w : Fin (k + 1) → ι := fun s ↦ v ⟨x.1 + s.1, by omega⟩
    refine (hasEntryCycle_iff_exists_closed_walk A).mpr ⟨k, hk, w, ?_, fun t ↦ ?_⟩
    · have hw0 : w 0 = v x := congrArg v (Fin.ext (Nat.add_zero x.1))
      have hwl : w (Fin.last k) = v y := congrArg v (Fin.ext (by change x.1 + k = y.1; omega))
      exact hw0.trans (hvxvy.trans hwl.symm)
    · let u : Fin (Fintype.card ι) := ⟨x.1 + t.1, by omega⟩
      have hcs : w t.castSucc = v u.castSucc := rfl
      have hsc : w t.succ = v u.succ :=
        congrArg v (Fin.ext (by change x.1 + (t.1 + 1) = x.1 + t.1 + 1; omega))
      rw [hcs, hsc]; exact hv u
  rcases lt_or_gt_of_ne hab with hlt' | hgt'
  · exact hA (extractCycle a b hlt' hvab)
  · exact hA (extractCycle b a hgt' hvab.symm)

/-- A Boolean matrix on a finite index type is nilpotent if and only if it has no oriented cycle
of `1`-entries. -/
theorem isNilpotent_boolMatrix_iff_not_hasEntryCycle {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι BoolSemifield) : IsNilpotent A ↔ ¬ HasEntryCycle A :=
  ⟨not_hasEntryCycle_of_isNilpotent,
    fun h ↦ ⟨Fintype.card ι, pow_card_eq_zero_of_not_hasEntryCycle h⟩⟩

/-- Cycle-free characterization of nilpotent $n \times n$ Boolean matrices: `A` is nilpotent if and
only if there is no positive-length sequence `idx : Fin k → Fin n` satisfying
`A (idx t) (idx ((t + 1) mod k)) = 1` for all `t : Fin k`. -/
theorem isNilpotent_boolMatrix_iff_no_cycle {n : ℕ} (A : Matrix (Fin n) (Fin n) BoolSemifield) :
    IsNilpotent A ↔
      ∀ (k : ℕ) (hk : 0 < k) (idx : Fin k → Fin n),
        ¬ ∀ t : Fin k, A (idx t) (idx ⟨(t.1 + 1) % k, Nat.mod_lt _ hk⟩) = 1 := by
  simp only [isNilpotent_boolMatrix_iff_not_hasEntryCycle, hasEntryCycle_def, isEntryCycle_def,
    not_exists]

/-- Every nilpotent $n \times n$ Boolean matrix satisfies `A ^ n = 0`. -/
theorem pow_eq_zero_of_isNilpotent {n : ℕ} {A : Matrix (Fin n) (Fin n) BoolSemifield}
    (hA : IsNilpotent A) : A ^ n = 0 := by
  simpa [Fintype.card_fin] using
    pow_card_eq_zero_of_not_hasEntryCycle (not_hasEntryCycle_of_isNilpotent hA)
/-- An $n \times n$ Boolean matrix `A` is nilpotent if and only if `A ^ n = 0`. -/
theorem isNilpotent_boolMatrix_iff_pow_eq_zero {n : ℕ}
    (A : Matrix (Fin n) (Fin n) BoolSemifield) : IsNilpotent A ↔ A ^ n = 0 :=
  ⟨pow_eq_zero_of_isNilpotent, fun h ↦ ⟨n, h⟩⟩

/-- The superdiagonal shift Boolean matrix of size `n`, having `1` on `(i, i + 1)` and `0`
elsewhere. -/
def shiftBoolMatrix (n : ℕ) : Matrix (Fin n) (Fin n) BoolSemifield :=
  Matrix.of fun i j ↦ if i.1 + 1 = j.1 then 1 else 0
/-- Definitional unfolding of `shiftBoolMatrix`. -/
lemma shiftBoolMatrix_def (n : ℕ) :
    shiftBoolMatrix n = Matrix.of fun i j ↦ if i.1 + 1 = j.1 then 1 else 0 := by rfl
@[simp] theorem shiftBoolMatrix_apply (n : ℕ) (i j : Fin n) :
    shiftBoolMatrix n i j = if i.1 + 1 = j.1 then 1 else 0 := by rfl

/-- The superdiagonal shift Boolean matrix `shiftBoolMatrix n` is nilpotent for every `n : ℕ`. -/
theorem isNilpotent_shiftBoolMatrix (n : ℕ) : IsNilpotent (shiftBoolMatrix n) := by
  rw [isNilpotent_boolMatrix_iff_not_hasEntryCycle]
  intro hcyc
  obtain ⟨k, hk, v, hclosed, hstep⟩ := (hasEntryCycle_iff_exists_closed_walk _).mp hcyc
  have hmono : ∀ s : Fin (k + 1), (v s).1 = (v 0).1 + s.1 := by
    intro s
    induction s using Fin.induction with
    | zero => simp
    | succ t ih =>
      have ht := hstep t
      simp only [shiftBoolMatrix_apply] at ht
      split_ifs at ht with heq
      · change (v t.succ).1 = (v 0).1 + (t.1 + 1)
        have hcs : (v t.castSucc).1 = (v 0).1 + t.1 := ih
        omega
      · exact absurd ht zero_ne_one
  have hlast := hmono (Fin.last k)
  rw [← hclosed, Fin.val_last] at hlast
  omega

/-- Sharpness of the nilpotency exponent bound `n`: for every `n ≥ 1`, `shiftBoolMatrix n` is
nilpotent (`(shiftBoolMatrix n) ^ n = 0`) while `(shiftBoolMatrix n) ^ (n - 1) ≠ 0`. -/
theorem shiftBoolMatrix_pow_pred_ne_zero {n : ℕ} (hn : 1 ≤ n) :
    (shiftBoolMatrix n) ^ (n - 1) ≠ 0 := by
  intro hzero
  have h1 : ((shiftBoolMatrix n) ^ (n - 1)) ⟨0, hn⟩ ⟨n - 1, by omega⟩ = 1 := by
    rw [boolMatrix_pow_apply_eq_one_iff]
    refine ⟨fun s ↦ ⟨s.1, by omega⟩, Fin.ext rfl, Fin.ext (Fin.val_last (n - 1)), fun t ↦ ?_⟩
    simp only [shiftBoolMatrix_apply, Fin.val_castSucc, Fin.val_succ, ↓reduceIte]
  rw [hzero, Matrix.zero_apply] at h1
  exact zero_ne_one h1

/-- Non-sufficiency of excluding $1$-cycles and $2$-cycles when $n \ge 3$: the directed $3$-cycle
matrix on `Fin 3` satisfies `∀ i, C i i = 0` and `∀ i j, C i j = 1 → C j i = 0`, yet is not
nilpotent. -/
theorem exists_fin_three_diag_zero_asymm_not_isNilpotent :
    ∃ C : Matrix (Fin 3) (Fin 3) BoolSemifield,
      (∀ i, C i i = 0) ∧ (∀ i j, C i j = 1 → C j i = 0) ∧ ¬ IsNilpotent C := by
  let C : Matrix (Fin 3) (Fin 3) BoolSemifield :=
    Matrix.of fun i j ↦ if j = i + 1 then 1 else 0
  refine ⟨C, fun i ↦ by fin_cases i <;> decide, fun i j ↦ by fin_cases i <;> fin_cases j <;> decide,
    ?_⟩
  rw [isNilpotent_boolMatrix_iff_not_hasEntryCycle, not_not]
  exact ⟨3, by omega, id, fun t ↦ by fin_cases t <;> decide⟩

end EntryCyclesAndNilpotency

/-! ### Bijection with Directed Acyclic Graphs on Ordered Vertices -/

section DigraphBijection

/-- The directed graph on `V` associated to a Boolean matrix `A : Matrix V V BoolSemifield`,
having a directed arc from `j` to `i` if and only if `A i j = 1`. -/
def digraphOfBoolMatrix {V : Type*} (A : Matrix V V BoolSemifield) : Digraph V where
  Adj j i := A i j = 1
/-- Definitional unfolding of `digraphOfBoolMatrix`. -/
lemma digraphOfBoolMatrix_def {V : Type*} (A : Matrix V V BoolSemifield) :
    digraphOfBoolMatrix A = ⟨fun j i ↦ A i j = 1⟩ := by rfl
@[simp] theorem digraphOfBoolMatrix_adj {V : Type*} (A : Matrix V V BoolSemifield) (j i : V) :
    (digraphOfBoolMatrix A).Adj j i ↔ A i j = 1 := by rfl

/-- The Boolean matrix associated to a directed graph `G : Digraph V`, having `(i, j)`-entry `1`
if `G` has a directed arc from `j` to `i`, and `0` otherwise. -/
noncomputable def boolMatrixOfDigraph {V : Type*} (G : Digraph V) :
    Matrix V V BoolSemifield := by
  classical exact Matrix.of fun i j ↦ if G.Adj j i then 1 else 0
/-- Entrywise characterization of `boolMatrixOfDigraph`. -/
lemma boolMatrixOfDigraph_def {V : Type*} (G : Digraph V) (i j : V) [Decidable (G.Adj j i)] :
    boolMatrixOfDigraph G i j = if G.Adj j i then 1 else 0 := by
  unfold boolMatrixOfDigraph; simp only [Matrix.of_apply]; split_ifs <;> rfl
@[simp] theorem boolMatrixOfDigraph_eq_one_iff {V : Type*} (G : Digraph V) (i j : V) :
    boolMatrixOfDigraph G i j = 1 ↔ G.Adj j i := by
  classical rw [boolMatrixOfDigraph_def]; split_ifs with h <;> simp [h]
@[simp] theorem boolMatrixOfDigraph_eq_zero_iff {V : Type*} (G : Digraph V) (i j : V) :
    boolMatrixOfDigraph G i j = 0 ↔ ¬ G.Adj j i := by
  classical rw [boolMatrixOfDigraph_def]; split_ifs with h <;> simp [h]
@[simp] theorem digraphOfBoolMatrix_boolMatrixOfDigraph {V : Type*} (G : Digraph V) :
    digraphOfBoolMatrix (boolMatrixOfDigraph G) = G := by ext j i; simp
@[simp] theorem boolMatrixOfDigraph_digraphOfBoolMatrix {V : Type*} (A : Matrix V V BoolSemifield) :
    boolMatrixOfDigraph (digraphOfBoolMatrix A) = A := by
  refine Matrix.ext fun i j ↦ ?_
  rcases BoolSemifield.eq_zero_or_eq_one (A i j) with h0 | h1
  · rw [h0]; exact (boolMatrixOfDigraph_eq_zero_iff (digraphOfBoolMatrix A) i j).mpr (by simp [h0])
  · rw [h1]; exact (boolMatrixOfDigraph_eq_one_iff (digraphOfBoolMatrix A) i j).mpr h1

/-- Ambient bijection between `V × V` Boolean matrices and directed graphs on `V` under the
convention `A i j = 1 ↔ G.Adj j i`. -/
noncomputable def boolMatrixEquivDigraph (V : Type*) :
    Matrix V V BoolSemifield ≃ Digraph V where
  toFun := digraphOfBoolMatrix
  invFun := boolMatrixOfDigraph
  left_inv := boolMatrixOfDigraph_digraphOfBoolMatrix
  right_inv := digraphOfBoolMatrix_boolMatrixOfDigraph
@[simp] theorem boolMatrixEquivDigraph_apply {V : Type*} (A : Matrix V V BoolSemifield) :
    boolMatrixEquivDigraph V A = digraphOfBoolMatrix A := by rfl
@[simp] theorem boolMatrixEquivDigraph_symm_apply {V : Type*} (G : Digraph V) :
    (boolMatrixEquivDigraph V).symm G = boolMatrixOfDigraph G := by rfl

/-- Positive-length reachability from `j` to `i` in `digraphOfBoolMatrix A` holds if and only if
`(A ^ k) i j = 1` for some `k > 0`. -/
theorem exists_pos_pow_eq_one_iff_transGen {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι BoolSemifield) (i j : ι) :
    (∃ k > 0, (A ^ k) i j = 1) ↔ TransGen (digraphOfBoolMatrix A).Adj j i := by
  constructor
  · rintro ⟨k, hk, hpow⟩
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    clear hk
    induction m generalizing i with
    | zero => rw [pow_one] at hpow; exact .single hpow
    | succ m ih =>
      rw [pow_succ', boolMatrix_mul_apply_eq_one_iff] at hpow
      obtain ⟨x, hix, hxj⟩ := hpow
      exact (ih x hxj).tail hix
  · intro htr
    induction htr with
    | single hji => exact ⟨1, Nat.one_pos, by simpa using hji⟩
    | @tail x y _ hxy ih =>
      obtain ⟨k, _, hxj⟩ := ih
      refine ⟨k + 1, Nat.succ_pos k, ?_⟩
      rw [pow_succ', boolMatrix_mul_apply_eq_one_iff]
      exact ⟨x, hxy, hxj⟩

/-- On a finite vertex type `ι`, the digraph `digraphOfBoolMatrix A` is acyclic if and only if `A`
is nilpotent. -/
theorem isAcyclic_digraphOfBoolMatrix_iff_isNilpotent {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι BoolSemifield) :
    (digraphOfBoolMatrix A).IsAcyclic ↔ IsNilpotent A := by
  rw [Digraph.isAcyclic_iff, isNilpotent_boolMatrix_iff_not_hasEntryCycle,
    hasEntryCycle_iff_exists_closed_walk]
  simp_rw [← exists_pos_pow_eq_one_iff_transGen, boolMatrix_pow_apply_eq_one_iff]
  exact ⟨fun h ⟨k, hk, v, hclosed, hstep⟩ ↦ h (v 0) ⟨k, hk, v, rfl, hclosed.symm, hstep⟩,
    fun h _ ⟨k, hk, v, hv0, hvl, hstep⟩ ↦ h ⟨k, hk, v, hv0.trans hvl.symm, hstep⟩⟩

/-- On a finite vertex type `ι`, `boolMatrixOfDigraph G` is nilpotent if and only if `G` is
acyclic. -/
theorem isNilpotent_boolMatrixOfDigraph_iff_isAcyclic {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G : Digraph ι) : IsNilpotent (boolMatrixOfDigraph G) ↔ G.IsAcyclic := by
  rw [← isAcyclic_digraphOfBoolMatrix_iff_isNilpotent, digraphOfBoolMatrix_boolMatrixOfDigraph]

/-- Bijection between the set $\mathcal{N}_n(\mathbb{B})$ of nilpotent $n \times n$ Boolean
matrices and the set of directed acyclic graphs (DAGs) on `Fin n`, assigning to a DAG `G` the
Boolean matrix `A` with `A i j = 1 ↔ G.Adj j i`. -/
noncomputable def nilpotentBoolMatrixEquivDAG (n : ℕ) :
    NilpotentBoolMatrix n ≃ {G : Digraph (Fin n) // G.IsAcyclic} where
  toFun A := ⟨digraphOfBoolMatrix A.1,
    (isAcyclic_digraphOfBoolMatrix_iff_isNilpotent A.1).mpr A.2⟩
  invFun G := ⟨boolMatrixOfDigraph G.1,
    (isNilpotent_boolMatrixOfDigraph_iff_isAcyclic G.1).mpr G.2⟩
  left_inv A := Subtype.ext (boolMatrixOfDigraph_digraphOfBoolMatrix A.1)
  right_inv G := Subtype.ext (digraphOfBoolMatrix_boolMatrixOfDigraph G.1)
@[simp] theorem nilpotentBoolMatrixEquivDAG_apply_coe {n : ℕ} (A : NilpotentBoolMatrix n) :
    (nilpotentBoolMatrixEquivDAG n A).1 = digraphOfBoolMatrix A.1 := by rfl
@[simp] theorem nilpotentBoolMatrixEquivDAG_symm_apply_coe {n : ℕ}
    (G : {G : Digraph (Fin n) // G.IsAcyclic}) :
    ((nilpotentBoolMatrixEquivDAG n).symm G).1 = boolMatrixOfDigraph G.1 := by rfl
/-- Adjacency characterization of `nilpotentBoolMatrixEquivDAG`: `(nilpotentBoolMatrixEquivDAG n A)`
has a directed arc from `j` to `i` if and only if `A i j = 1`. -/
theorem nilpotentBoolMatrixEquivDAG_apply_adj {n : ℕ} (A : NilpotentBoolMatrix n) (j i : Fin n) :
    (nilpotentBoolMatrixEquivDAG n A).1.Adj j i ↔ A.1 i j = 1 := by rfl
/-- Entry characterization of `(nilpotentBoolMatrixEquivDAG n).symm`: entry `(i, j)` equals `1` if
and only if `G` has a directed arc from `j` to `i`. -/
theorem nilpotentBoolMatrixEquivDAG_symm_apply_eq_one_iff {n : ℕ}
    (G : {G : Digraph (Fin n) // G.IsAcyclic}) (i j : Fin n) :
    ((nilpotentBoolMatrixEquivDAG n).symm G).1 i j = 1 ↔ G.1.Adj j i :=
  boolMatrixOfDigraph_eq_one_iff G.1 i j

private def digraphCongr {V W : Type*} (e : V ≃ W) : Digraph V ≃ Digraph W where
  toFun D := ⟨fun w₁ w₂ ↦ D.Adj (e.symm w₁) (e.symm w₂)⟩
  invFun E := ⟨fun v₁ v₂ ↦ E.Adj (e v₁) (e v₂)⟩
  left_inv D := by ext; simp
  right_inv E := by ext; simp
private def dagCongr {V W : Type*} (e : V ≃ W) :
    {D : Digraph V // D.IsAcyclic} ≃ {E : Digraph W // E.IsAcyclic} :=
  Equiv.subtypeEquiv (digraphCongr e) fun D ↦ by
    let φ : D.Iso (digraphCongr e D) :=
      { toEquiv := e
        map_rel_iff' := by
          intro v₁ v₂
          change D.Adj (e.symm (e v₁)) (e.symm (e v₂)) ↔ D.Adj v₁ v₂
          simp }
    exact φ.isAcyclic_iff

end DigraphBijection

/-! ### Enumeration of Nilpotent Boolean Matrices and Robinson's Recurrence -/

section EnumerationAndRecurrence

/-- The number $a_n = |\mathcal{N}_n(\mathbb{B})|$ of nilpotent $n \times n$ matrices over the
Boolean semiring `BoolSemifield`. -/
noncomputable def nilpotentBoolMatrixCount (n : ℕ) : ℕ :=
  Nat.card (NilpotentBoolMatrix n)
/-- Definitional unfolding of `nilpotentBoolMatrixCount`. -/
lemma nilpotentBoolMatrixCount_def (n : ℕ) :
    nilpotentBoolMatrixCount n = Nat.card (NilpotentBoolMatrix n) := by rfl
/-- `nilpotentBoolMatrixCount n` equals the number of directed acyclic graphs on `Fin n`. -/
theorem nilpotentBoolMatrixCount_eq_card_dag (n : ℕ) :
    nilpotentBoolMatrixCount n = Nat.card {G : Digraph (Fin n) // G.IsAcyclic} :=
  Nat.card_congr (nilpotentBoolMatrixEquivDAG n)
/-- `nilpotentBoolMatrixCount n` equals the number of nilpotent linear endomorphisms of the free
`BoolSemifield`-semimodule `Fin n → BoolSemifield`. -/
theorem nilpotentBoolMatrixCount_eq_card_end (n : ℕ) :
    nilpotentBoolMatrixCount n = Nat.card (NilpotentBoolEnd n) :=
  Nat.card_congr (nilpotentBoolMatrixEquivEnd n)
/-- On any finite vertex type `V`, the number of acyclic digraphs on `V` equals
`nilpotentBoolMatrixCount (Fintype.card V)`. -/
theorem card_isAcyclic_eq_nilpotentBoolMatrixCount {V : Type*} [Fintype V] :
    Nat.card {G : Digraph V // G.IsAcyclic} = nilpotentBoolMatrixCount (Fintype.card V) := by
  rw [nilpotentBoolMatrixCount_eq_card_dag]; exact Nat.card_congr (dagCongr (Fintype.equivFin V))

/-- Base case $a_0 = 1$: there is a unique $0 \times 0$ nilpotent Boolean matrix. -/
@[simp] theorem nilpotentBoolMatrixCount_zero : nilpotentBoolMatrixCount 0 = 1 := by
  rw [nilpotentBoolMatrixCount_def]
  have huniq : Unique (NilpotentBoolMatrix 0) :=
    { default := ⟨0, IsNilpotent.zero⟩
      uniq := fun A ↦ Subtype.ext (Matrix.ext fun i ↦ Fin.elim0 i) }
  exact Nat.card_unique

private def digraphFromSourceSplit {V : Type*} [Fintype V] [DecidableEq V] (S : Finset V)
    (f : ↥S → ↥(Sᶜ) → Bool) (H : Digraph ↥(Sᶜ)) : Digraph V where
  Adj u v :=
    if hv : v ∈ Sᶜ then
      if hu : u ∈ S then f ⟨u, hu⟩ ⟨v, hv⟩ = true
      else H.Adj ⟨u, Finset.mem_compl.mpr hu⟩ ⟨v, hv⟩
    else False

private lemma isSource_digraphFromSourceSplit {V : Type*} [Fintype V] [DecidableEq V]
    (S : Finset V) (f : ↥S → ↥(Sᶜ) → Bool) (H : Digraph ↥(Sᶜ)) {s : V} (hs : s ∈ S) :
    (digraphFromSourceSplit S f H).IsSource s := by
  rw [Digraph.isSource_iff]; intro u; dsimp only [digraphFromSourceSplit]
  split_ifs with hsc
  · exact False.elim (Finset.mem_compl.mp hsc hs)
  · exact False.elim (Finset.mem_compl.mp hsc hs)
  · exact id

private lemma isAcyclic_digraphFromSourceSplit {V : Type*} [Fintype V] [DecidableEq V]
    (S : Finset V) (f : ↥S → ↥(Sᶜ) → Bool) {H : Digraph ↥(Sᶜ)} (hH : H.IsAcyclic) :
    (digraphFromSourceSplit S f H).IsAcyclic := by
  have target_mem_compl : ∀ {x y : V}, (digraphFromSourceSplit S f H).Adj x y → y ∈ Sᶜ := by
    intro x y hxy; dsimp only [digraphFromSourceSplit] at hxy
    split_ifs at hxy with hy; exacts [hy, hy]
  have adj_compl : ∀ {x y : V} (hx : x ∈ Sᶜ) (hy : y ∈ Sᶜ),
      (digraphFromSourceSplit S f H).Adj x y → H.Adj ⟨x, hx⟩ ⟨y, hy⟩ := by
    intro x y hx hy hxy; dsimp only [digraphFromSourceSplit] at hxy
    split_ifs at hxy with hx'
    · exact False.elim (Finset.mem_compl.mp hx hx')
    · exact hxy
  have transGen_compl :
      ∀ {u w : V} (hu : u ∈ Sᶜ), TransGen (digraphFromSourceSplit S f H).Adj u w →
        ∃ hw : w ∈ Sᶜ, TransGen H.Adj ⟨u, hu⟩ ⟨w, hw⟩ := by
    intro u w hu htr
    induction htr with
    | @single z hadj =>
      have hz : z ∈ Sᶜ := target_mem_compl hadj
      exact ⟨hz, .single (adj_compl hu hz hadj)⟩
    | @tail x y _ hxy ih =>
      obtain ⟨hx, htrH⟩ := ih
      have hy : y ∈ Sᶜ := target_mem_compl hxy
      exact ⟨hy, htrH.tail (adj_compl hx hy hxy)⟩
  rw [Digraph.isAcyclic_iff]; intro v hvv
  obtain ⟨x, -, hxv⟩ := TransGen.tail'_iff.mp hvv
  have hv : v ∈ Sᶜ := target_mem_compl hxv
  obtain ⟨_, htrH⟩ := transGen_compl hv hvv
  exact Digraph.isAcyclic_iff.mp hH ⟨v, hv⟩ htrH

/-- Decomposition of directed acyclic graphs on a finite vertex type `V` in which every vertex of a
prescribed subset `S` is a source: such DAGs correspond bijectively to arbitrary arc choices from
`S` into `Sᶜ` together with an arbitrary DAG on `Sᶜ`. -/
noncomputable def dagWithSourcesEquiv {V : Type*} [Fintype V] [DecidableEq V] (S : Finset V) :
    {G : Digraph V // G.IsAcyclic ∧ ∀ s ∈ S, G.IsSource s} ≃
      (↥S → ↥(Sᶜ) → Bool) × {H : Digraph ↥(Sᶜ) // H.IsAcyclic} := by
  classical
  refine
    { toFun := fun G ↦ (fun s v ↦ decide (G.1.Adj s.1 v.1), ⟨⟨fun u v ↦ G.1.Adj u.1 v.1⟩, ?_⟩)
      invFun := fun p ↦
        ⟨digraphFromSourceSplit S p.1 p.2.1, isAcyclic_digraphFromSourceSplit S p.1 p.2.2,
          fun _ hs ↦ isSource_digraphFromSourceSplit S p.1 p.2.1 hs⟩
      left_inv := ?_
      right_inv := ?_ }
  · let φ : (⟨fun u v : ↥(Sᶜ) ↦ G.1.Adj u.1 v.1⟩ : Digraph ↥(Sᶜ)).Hom G.1 :=
      ⟨Subtype.val, fun h ↦ h⟩
    exact φ.isAcyclic_of_codomain G.2.1
  · rintro ⟨G, -, hsrc⟩
    ext u v; dsimp only [digraphFromSourceSplit]
    split_ifs with hv hu
    · exact decide_eq_true_iff
    · exact Iff.rfl
    · exact iff_of_false id ((hsrc v (Finset.notMem_compl.mp hv)).not_adj u)
  · rintro ⟨f, ⟨H, -⟩⟩
    refine Prod.ext ?_ (Subtype.ext ?_)
    · funext s v; dsimp only [digraphFromSourceSplit]
      split_ifs with hv hs
      · exact Bool.decide_coe (f s v)
      · exact False.elim (hs s.2)
      · exact False.elim (hv v.2)
    · ext u v; dsimp only [digraphFromSourceSplit]
      split_ifs with hv hu
      · exact False.elim (Finset.mem_compl.mp u.2 hu)
      · exact Iff.rfl
      · exact False.elim (hv v.2)

/-- For every subset `S : Finset (Fin n)`, the number of DAGs on `Fin n` in which every vertex of
`S` is a source equals `2 ^ (S.card * (n - S.card)) * nilpotentBoolMatrixCount (n - S.card)`. -/
theorem card_dag_with_sources {n : ℕ} (S : Finset (Fin n)) :
    Nat.card {G : Digraph (Fin n) // G.IsAcyclic ∧ ∀ s ∈ S, G.IsSource s} =
      2 ^ (S.card * (n - S.card)) * nilpotentBoolMatrixCount (n - S.card) := by
  rw [Nat.card_congr (dagWithSourcesEquiv S), Nat.card_prod,
    card_isAcyclic_eq_nilpotentBoolMatrixCount]
  have hcompl : Fintype.card ↥(Sᶜ) = n - S.card := by
    rw [Fintype.card_coe, Finset.card_compl, Fintype.card_fin]
  have hfun : Nat.card (↥S → ↥(Sᶜ) → Bool) = 2 ^ (S.card * (n - S.card)) := by
    rw [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_coe, Fintype.card_coe, Finset.card_compl, Fintype.card_fin, ← pow_mul, mul_comm]
  rw [hfun, hcompl]

private lemma sum_powerset_neg_one_pow_card {α : Type*} (A : Finset α) (hA : A.Nonempty) :
    ∑ S ∈ A.powerset, (-1 : ℤ) ^ S.card = 0 := by
  classical
  obtain ⟨a, ha⟩ := hA
  rw [← Finset.sum_filter_add_sum_filter_not A.powerset (fun S ↦ a ∈ S)]
  have hbij :
      ∑ S ∈ A.powerset.filter (fun S ↦ a ∈ S), (-1 : ℤ) ^ S.card =
        ∑ T ∈ A.powerset.filter (fun T ↦ a ∉ T), -((-1 : ℤ) ^ T.card) := by
    refine Finset.sum_bij (fun S _ ↦ S.erase a) ?_ ?_ ?_ ?_
    · intro S hS
      rw [Finset.mem_filter, Finset.mem_powerset] at hS ⊢
      exact ⟨(Finset.erase_subset a S).trans hS.1, Finset.notMem_erase a S⟩
    · intro S₁ hS₁ S₂ hS₂ heq
      rw [Finset.mem_filter] at hS₁ hS₂
      rw [← Finset.insert_erase hS₁.2, heq, Finset.insert_erase hS₂.2]
    · intro T hT
      rw [Finset.mem_filter, Finset.mem_powerset] at hT
      refine ⟨insert a T, ?_, Finset.erase_insert hT.2⟩
      rw [Finset.mem_filter, Finset.mem_powerset]
      exact ⟨Finset.insert_subset_iff.mpr ⟨ha, hT.1⟩, Finset.mem_insert_self a T⟩
    · intro S hS
      rw [Finset.mem_filter] at hS
      rw [(Finset.card_erase_add_one hS.2).symm, pow_succ, mul_neg, mul_one]
  rw [hbij, Finset.sum_neg_distrib, neg_add_cancel]

private lemma alternating_sum_nilpotentBoolMatrixCount {n : ℕ} (hn : 1 ≤ n) :
    ∑ k ∈ Finset.range (n + 1),
      (-1 : ℤ) ^ k * (Nat.choose n k : ℤ) * (2 : ℤ) ^ (k * (n - k)) *
        (nilpotentBoolMatrixCount (n - k) : ℤ) = 0 := by
  classical
  let term : ℕ → ℤ := fun k ↦
    (-1 : ℤ) ^ k * (2 : ℤ) ^ (k * (n - k)) * (nilpotentBoolMatrixCount (n - k) : ℤ)
  have hsubset_sum : ∑ S : Finset (Fin n), term S.card = 0 := by
    let dags : Finset (Digraph (Fin n)) := Finset.univ.filter Digraph.IsAcyclic
    have hcard_S : ∀ S : Finset (Fin n),
        ((dags.filter (fun G ↦ ∀ s ∈ S, G.IsSource s)).card : ℤ) =
          (2 : ℤ) ^ (S.card * (n - S.card)) * (nilpotentBoolMatrixCount (n - S.card) : ℤ) := by
      intro S
      have hnat : (dags.filter (fun G ↦ ∀ s ∈ S, G.IsSource s)).card =
          Nat.card {G : Digraph (Fin n) // G.IsAcyclic ∧ ∀ s ∈ S, G.IsSource s} := by
        rw [Finset.filter_filter, Nat.card_eq_fintype_card, Fintype.card_subtype]
      rw [hnat, card_dag_with_sources]
      push_cast; rfl
    have hexpand : ∀ S : Finset (Fin n),
        term S.card = ∑ G ∈ dags, if ∀ s ∈ S, G.IsSource s then (-1 : ℤ) ^ S.card else 0 := by
      intro S
      dsimp only [term]
      rw [mul_assoc, ← hcard_S S, Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun G _ ↦ ?_
      split_ifs <;> simp
    simp_rw [hexpand]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun G hG ↦ ?_
    have hacyc : G.IsAcyclic := (Finset.mem_filter.mp hG).2
    let srcSet : Finset (Fin n) := Finset.univ.filter G.IsSource
    have hne_fin : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    obtain ⟨v, hv⟩ := hacyc.exists_isSource
    have hsrc_ne : srcSet.Nonempty := ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩⟩
    have hpow :
        (∑ S : Finset (Fin n), if ∀ s ∈ S, G.IsSource s then (-1 : ℤ) ^ S.card else 0) =
          ∑ S ∈ srcSet.powerset, (-1 : ℤ) ^ S.card := by
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext S
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_powerset,
        Finset.subset_iff, srcSet]
    rw [hpow]
    exact sum_powerset_neg_one_pow_card srcSet hsrc_ne
  have hfiber :
      (∑ S : Finset (Fin n), term S.card) =
        ∑ k ∈ Finset.range (n + 1), (Nat.choose n k : ℤ) * term k := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := Finset.card) (t := Finset.range (n + 1))
      (fun S _ ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (by simpa using S.card_le_univ)))]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hpowCard :
        Finset.univ.filter (fun S : Finset (Fin n) ↦ S.card = k) =
          (Finset.univ : Finset (Fin n)).powersetCard k := by
      ext S; simp [Finset.mem_powersetCard]
    rw [Finset.sum_congr rfl (fun S hS ↦ by rw [(Finset.mem_filter.mp hS).2]),
      Finset.sum_const, hpowCard, Finset.card_powersetCard, Finset.card_fin, nsmul_eq_mul]
  rw [← hsubset_sum, hfiber]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  dsimp [term]; ring

/-- Robinson's signed recurrence relation for the number $a_n = |\mathcal{N}_n(\mathbb{B})|$ of
nilpotent $n \times n$ Boolean matrices: for all $n \ge 1$,
$$a_n = \sum_{k=1}^{n} (-1)^{k-1} \binom{n}{k} 2^{k(n-k)} a_{n-k}.$$ -/
theorem nilpotentBoolMatrixCount_recurrence {n : ℕ} (hn : 1 ≤ n) :
    (nilpotentBoolMatrixCount n : ℤ) =
      ∑ k ∈ Finset.Icc 1 n,
        (-1 : ℤ) ^ (k - 1) * (Nat.choose n k : ℤ) * (2 : ℤ) ^ (k * (n - k)) *
          (nilpotentBoolMatrixCount (n - k) : ℤ) := by
  have halt := alternating_sum_nilpotentBoolMatrixCount hn
  have hrange : Finset.range (n + 1) = insert 0 (Finset.Icc 1 n) := by
    ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
  rw [hrange, Finset.sum_insert (by simp : (0 : ℕ) ∉ Finset.Icc 1 n)] at halt
  simp only [pow_zero, Nat.choose_zero_right, Nat.cast_one, zero_mul, Nat.sub_zero, one_mul] at halt
  have hneg :
      (∑ x ∈ Finset.Icc 1 n,
          (-1 : ℤ) ^ x * (Nat.choose n x : ℤ) * (2 : ℤ) ^ (x * (n - x)) *
            (nilpotentBoolMatrixCount (n - x) : ℤ)) =
        -∑ k ∈ Finset.Icc 1 n,
          (-1 : ℤ) ^ (k - 1) * (Nat.choose n k : ℤ) * (2 : ℤ) ^ (k * (n - k)) *
            (nilpotentBoolMatrixCount (n - k) : ℤ) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hpow_neg : (-1 : ℤ) ^ k = -((-1 : ℤ) ^ (k - 1)) := by
      have hk_eq : k = k - 1 + 1 := (Nat.sub_add_cancel hk1).symm
      conv_lhs => rw [hk_eq, pow_succ]
      ring
    rw [hpow_neg]; ring
  rw [hneg] at halt
  linarith

/-! ### Concrete OEIS A003024 Benchmark Values -/

/-- For $n = 1$, there is $a_1 = 1$ nilpotent $1 \times 1$ Boolean matrix (the zero matrix). -/
@[simp] theorem nilpotentBoolMatrixCount_one : nilpotentBoolMatrixCount 1 = 1 := by
  have h := nilpotentBoolMatrixCount_recurrence (n := 1) le_rfl
  norm_num [nilpotentBoolMatrixCount_zero] at h
  exact h

/-- For $n = 2$, there are $a_2 = 3$ nilpotent $2 \times 2$ Boolean matrices. -/
@[simp] theorem nilpotentBoolMatrixCount_two : nilpotentBoolMatrixCount 2 = 3 := by
  have h := nilpotentBoolMatrixCount_recurrence (n := 2) (by omega)
  have hIcc : Finset.Icc 1 2 = ({1, 2} : Finset ℕ) := by decide
  rw [hIcc] at h
  norm_num [nilpotentBoolMatrixCount_zero, nilpotentBoolMatrixCount_one] at h
  exact_mod_cast h

/-- For $n = 3$, there are $a_3 = 25$ nilpotent $3 \times 3$ Boolean matrices. -/
@[simp] theorem nilpotentBoolMatrixCount_three : nilpotentBoolMatrixCount 3 = 25 := by
  have h := nilpotentBoolMatrixCount_recurrence (n := 3) (by omega)
  have hIcc : Finset.Icc 1 3 = ({1, 2, 3} : Finset ℕ) := by decide
  rw [hIcc] at h
  norm_num [nilpotentBoolMatrixCount_zero, nilpotentBoolMatrixCount_one,
    nilpotentBoolMatrixCount_two] at h
  exact_mod_cast h

/-- For $n = 4$, there are $a_4 = 543$ nilpotent $4 \times 4$ Boolean matrices. -/
@[simp] theorem nilpotentBoolMatrixCount_four : nilpotentBoolMatrixCount 4 = 543 := by
  have h := nilpotentBoolMatrixCount_recurrence (n := 4) (by omega)
  have hIcc : Finset.Icc 1 4 = ({1, 2, 3, 4} : Finset ℕ) := by decide
  have hc2 : Nat.choose 4 2 = 6 := rfl
  have hc3 : Nat.choose 4 3 = 4 := rfl
  rw [hIcc] at h
  norm_num [hc2, hc3, nilpotentBoolMatrixCount_zero, nilpotentBoolMatrixCount_one,
    nilpotentBoolMatrixCount_two, nilpotentBoolMatrixCount_three] at h
  exact_mod_cast h

end EnumerationAndRecurrence

end Papers.arxiv_2512_03367
