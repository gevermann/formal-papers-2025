module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ernesto Vallejo, Pedro David Sánchez
   Salazar, "On the computation of Kronecker coefficients I: column-row polytopes",
   arXiv:2510.16278, https://arxiv.org/abs/2510.16278. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.Enumerative.Partition.YoungDiagram
public import Mathlib.Data.Matrix.Basic
public import Mathlib.SetTheory.Cardinal.Finite
public import TauCeti.Combinatorics.Young.LittlewoodRichardson.Basic

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Finite.Prod
import Mathlib.Basic.Finite.Sigma
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.Combinatorics.Young.Partitions

/-!
# Core Carriers and Polytope Definitions for Column-Row Polytopes

This module defines the combinatorial and polyhedral carriers for *On the computation of
Kronecker coefficients I: column-row polytopes* (`arXiv:2510.16278`) under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2510_16278.partVec`, `Papers.arxiv_2510_16278.IsWeakComp`,
  `Papers.arxiv_2510_16278.IsComp`: partition row-length vectors and compositions.
* `Papers.arxiv_2510_16278.LRMultitableau`, `Papers.arxiv_2510_16278.LRMultitableauPair`,
  `Papers.arxiv_2510_16278.lrMultitableauCount`: Littlewood–Richardson multitableaux, pairs of
  shared content, and their finite cardinality $\mathrm{lr}(\lambda, \mu; \tau)$.
* `Papers.arxiv_2510_16278.MatrixColVanish`, `Papers.arxiv_2510_16278.MatrixColIneq`,
  `Papers.arxiv_2510_16278.SatisfiesMatrixColCond`,
  `Papers.arxiv_2510_16278.MatrixRowVanish`, `Papers.arxiv_2510_16278.MatrixRowIneq`,
  `Papers.arxiv_2510_16278.SatisfiesMatrixRowCond`,
  `Papers.arxiv_2510_16278.IsAntiDiagConstMatrix`: matrix vanishing, column-sum, row-sum, and
  anti-diagonal constancy conditions.
* `Papers.arxiv_2510_16278.Tensor3`, `Papers.arxiv_2510_16278.transpose3`,
  `Papers.arxiv_2510_16278.matCol`, `Papers.arxiv_2510_16278.matRow`: three-dimensional
  tensors and stacked two-dimensional matrices $A^{\mathsf{col}}$, $A^{\mathsf{row}}$.
* `Papers.arxiv_2510_16278.rowMarginal`, `Papers.arxiv_2510_16278.colMarginal`,
  `Papers.arxiv_2510_16278.levelMarginal`, `Papers.arxiv_2510_16278.marginalAffineSpace`,
  `Papers.arxiv_2510_16278.transportPolytope`, `Papers.arxiv_2510_16278.contingencyTables`:
  plane marginals, affine marginal subspaces, three-way transportation polytopes, and integer
  three-way contingency tables.
* `Papers.arxiv_2510_16278.crCone`, `Papers.arxiv_2510_16278.crPolytope`,
  `Papers.arxiv_2510_16278.IsIntTensor`, `Papers.arxiv_2510_16278.intPointCount`,
  `Papers.arxiv_2510_16278.partInterDiagram`, `Papers.arxiv_2510_16278.partInterSize`:
  column-row cones, column-row polytopes, finite integer-point counting, and partition
  intersections.
* `Papers.arxiv_2510_16278.diagEntry`, `Papers.arxiv_2510_16278.colLevelSum`,
  `Papers.arxiv_2510_16278.reducedColSum`, `Papers.arxiv_2510_16278.HoldsColIneqC`,
  `Papers.arxiv_2510_16278.rowLevelSum`, `Papers.arxiv_2510_16278.reducedRowSum`,
  `Papers.arxiv_2510_16278.HoldsRowIneqR`: reduced column and row inequalities $\mathrm{C}(j,t)$
  and $\mathrm{R}(i,s)$.
* `Papers.arxiv_2510_16278.perturbZ`, `Papers.arxiv_2510_16278.cancelMap`,
  `Papers.arxiv_2510_16278.faceP1`, `Papers.arxiv_2510_16278.faceP2`,
  `Papers.arxiv_2510_16278.faceC`, `Papers.arxiv_2510_16278.faceR`,
  `Papers.arxiv_2510_16278.facesPlus`, `Papers.arxiv_2510_16278.facesMinus`: dimension-reduction
  perturbation tensors $Z_\ell$, affine translations $\Phi_\ell$, and face unions $F^+_\ell$,
  $F^-_\ell$.

## Source correspondence

`computing_kronecker_2.tex` (`arXiv:2510.16278`):
* `\label{sec:coef-de-kron}` & `\label{ecua:liri tableau}`: `partVec`, `IsWeakComp`, `IsComp`,
  `LRMultitableau`, `LRMultitableauPair`, `lrMultitableauCount`.
* `\label{lema:cano-cano}` & `\label{coro:cano-cano}`: `SatisfiesMatrixColCond`,
  `SatisfiesMatrixRowCond`, `IsAntiDiagConstMatrix`.
* `\label{sec:correspondencia}`,
  `\label{ecua:definicion de A-row}` & `\label{defi:cr-pol}`: `Tensor3`, `transpose3`, `matCol`,
  `matRow`, `marginalAffineSpace`, `transportPolytope`, `contingencyTables`, `SatisfiesVanishing`,
  `SatisfiesColIneq`, `SatisfiesRowIneq`, `crPolytope`, `intPointCount`.
* `\label{sec:cr-cones}` & `\label{teor:cdm}`: `crCone`, `partInterDiagram`, `partInterSize`.
* `\label{subsec:column-ineq}`, `\label{subsec:row-ineq}` &
  `\label{ecua:desigualdad Ris}`: `diagEntry`, `colLevelSum`, `reducedColSum`, `HoldsColIneqC`,
  `rowLevelSum`, `reducedRowSum`, `HoldsRowIneqR`.
* `\label{ecua:cancelacion parcial}`, `\label{lema:cara-menos}` & `\label{lema:cara-mas}`:
  `perturbZ`, `cancelMap`, `faceP1`, `faceP2`, `faceC`, `faceR`, `facesPlus`, `facesMinus`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2510_16278

/-! ### Partitions, compositions, and Littlewood–Richardson multitableaux -/

section Multitableaux

/-- Positive row-length vector $(\lambda_1, \dots, \lambda_p)$ of a partition $\lambda \vdash n$
of length $p = |\lambda.\mathrm{parts}|$, indexed by `Fin lam.parts.card`. -/
def partVec {n : ℕ} (lam : n.Partition) : Fin lam.parts.card → ℕ :=
  fun i ↦ (YoungDiagram.ofPartition lam).rowLen i.1

theorem partVec_def {n : ℕ} (lam : n.Partition) :
    partVec lam = fun i ↦ (YoungDiagram.ofPartition lam).rowLen i.1 := (rfl)

@[simp, grind =]
theorem partVec_apply {n : ℕ} (lam : n.Partition) (i : Fin lam.parts.card) :
    partVec lam i = (YoungDiagram.ofPartition lam).rowLen i.1 := (rfl)

/-- The coordinates of `partVec lam` sum to $n$. -/
theorem sum_partVec {n : ℕ} (lam : n.Partition) : ∑ i, partVec lam i = n := by
  simp only [partVec_apply]
  rw [Fin.sum_univ_eq_sum_range (fun i ↦ (YoungDiagram.ofPartition lam).rowLen i),
    ← YoungDiagram.card_eq_sum_range_rowLen (YoungDiagram.ofPartition lam)
      (YoungDiagram.colLen_zero_ofPartition lam).le,
    YoungDiagram.card_ofPartition]

/-- Every coordinate of `partVec lam` is strictly positive. -/
theorem partVec_pos {n : ℕ} (lam : n.Partition) (i : Fin lam.parts.card) :
    0 < partVec lam i := by
  rw [partVec_apply, ← YoungDiagram.mem_iff_lt_rowLen, YoungDiagram.mem_iff_lt_colLen,
    YoungDiagram.colLen_zero_ofPartition]
  exact i.isLt

/-- The coordinates of `partVec lam` are weakly decreasing. -/
theorem antitone_partVec {n : ℕ} (lam : n.Partition) : Antitone (partVec lam) :=
  fun i j hij ↦ (YoungDiagram.ofPartition lam).rowLen_anti i.1 j.1 hij

/-- A weak composition of $n$ into $r$ nonnegative integer parts summing to $n$. -/
def IsWeakComp {r : ℕ} (n : ℕ) (tau : Fin r → ℕ) : Prop := ∑ k, tau k = n

theorem isWeakComp_def {r : ℕ} (n : ℕ) (tau : Fin r → ℕ) :
    IsWeakComp n tau = (∑ k, tau k = n) := (rfl)

@[simp, grind =]
theorem isWeakComp_iff {r : ℕ} {n : ℕ} {tau : Fin r → ℕ} :
    IsWeakComp n tau ↔ ∑ k, tau k = n := Iff.rfl

/-- A composition of $n$ into $r$ strictly positive integer parts summing to $n$. -/
def IsComp {r : ℕ} (n : ℕ) (tau : Fin r → ℕ) : Prop := (∀ k, 0 < tau k) ∧ ∑ k, tau k = n

theorem isComp_def {r : ℕ} (n : ℕ) (tau : Fin r → ℕ) :
    IsComp n tau = ((∀ k, 0 < tau k) ∧ ∑ k, tau k = n) := (rfl)

@[simp, grind =]
theorem isComp_iff {r : ℕ} {n : ℕ} {tau : Fin r → ℕ} :
    IsComp n tau ↔ (∀ k, 0 < tau k) ∧ ∑ k, tau k = n := Iff.rfl

/-- Every positive composition of $n$ is a weak composition of $n$. -/
theorem IsComp.isWeakComp {r n : ℕ} {tau : Fin r → ℕ} (h : IsComp n tau) : IsWeakComp n tau :=
  h.2

/-- The row-length vector `partVec lam` of any partition $\lambda \vdash n$ is a composition. -/
theorem isComp_partVec {n : ℕ} (lam : n.Partition) : IsComp n (partVec lam) :=
  ⟨partVec_pos lam, sum_partVec lam⟩

/-- A **Littlewood–Richardson multitableau** of outer shape `lam` and content sequence `gamma`:
a chain $\varnothing = \lambda(0) \le \lambda(1) \le \dots \le \lambda(r) = \lambda$ of Young
diagrams equipped at each step $k$ with a Littlewood–Richardson skew tableau of shape
$\lambda(k+1)/\lambda(k)$ and content $\gamma(k)$. -/
@[ext]
structure LRMultitableau (lam : YoungDiagram) {r : ℕ} (gamma : Fin r → YoungDiagram) where
  /-- Intermediate Young diagram chain $\lambda(0), \dots, \lambda(r)$. -/
  chain : Fin (r + 1) → YoungDiagram
  /-- Initial diagram $\lambda(0) = \bot$. -/
  chain_zero : chain 0 = ⊥
  /-- Terminal diagram $\lambda(r) = \lambda$. -/
  chain_last : chain (Fin.last r) = lam
  /-- Stepwise Littlewood–Richardson skew tableaux of shape $\lambda(k+1)/\lambda(k)$ and content
  $\gamma(k)$. -/
  tabs : ∀ k : Fin r, TauCeti.LRTableau (chain k.castSucc) (chain k.succ) (gamma k)

/-- The shape chain of a Littlewood–Richardson multitableau is monotone. -/
theorem LRMultitableau.chain_mono {lam : YoungDiagram} {r : ℕ} {gamma : Fin r → YoungDiagram}
    (T : LRMultitableau lam gamma) : Monotone T.chain :=
  Fin.monotone_iff_le_succ.mpr fun k ↦ (T.tabs k).1.le

/-- Every intermediate shape in a Littlewood–Richardson multitableau of shape `lam` is contained
in `lam`. -/
theorem LRMultitableau.chain_le_lam {lam : YoungDiagram} {r : ℕ} {gamma : Fin r → YoungDiagram}
    (T : LRMultitableau lam gamma) (i : Fin (r + 1)) : T.chain i ≤ lam :=
  (T.chain_mono (Fin.le_last i)).trans T.chain_last.le

/-- The number of cells of `lam` equals the sum of cell counts of the content diagrams `gamma k`
whenever `LRMultitableau lam gamma` is inhabited. -/
theorem LRMultitableau.card_eq_sum {lam : YoungDiagram} {r : ℕ} {gamma : Fin r → YoungDiagram}
    (T : LRMultitableau lam gamma) : lam.card = ∑ k : Fin r, (gamma k).card := by
  have hstep : ∀ m : Fin (r + 1),
      (T.chain m).card = ∑ k ∈ Finset.univ.filter (fun k : Fin r ↦ k.1 < m.1), (gamma k).card := by
    intro m
    induction m using Fin.induction with
    | zero => simp [T.chain_zero]
    | succ k ih =>
      rw [(T.tabs k).card_eq, ih]
      have hfilt : Finset.univ.filter (fun j : Fin r ↦ j.1 < k.succ.1) =
          insert k (Finset.univ.filter (fun j : Fin r ↦ j.1 < k.castSucc.1)) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_succ, Fin.val_castSucc,
          Finset.mem_insert, Fin.ext_iff]
        omega
      rw [hfilt, Finset.sum_insert (by simp), add_comm]
  simpa [T.chain_last, Fin.is_lt] using hstep (Fin.last r)

/-- There are finitely many Littlewood–Richardson multitableaux of fixed outer shape and content
sequence. -/
instance instFiniteLRMultitableau (lam : YoungDiagram) {r : ℕ} (gamma : Fin r → YoungDiagram) :
    Finite (LRMultitableau lam gamma) := by
  have : Finite (Set.Iic lam) := lam.finite_Iic.to_subtype
  refine Finite.of_injective
    (β := Σ c : Fin (r + 1) → Set.Iic lam,
      ∀ k : Fin r, TauCeti.LRTableau (c k.castSucc).1 (c k.succ).1 (gamma k))
    (fun T ↦ ⟨fun i ↦ ⟨T.chain i, T.chain_le_lam i⟩, T.tabs⟩) ?_
  rintro ⟨c₁, h0₁, hl₁, t₁⟩ ⟨c₂, h0₂, hl₂, t₂⟩ h
  injection h with hc ht
  have hc' : c₁ = c₂ := funext fun i ↦ congrArg Subtype.val (congrFun hc i)
  subst hc'
  exact congrArg (LRMultitableau.mk c₁ h0₁ hl₁) (eq_of_heq ht)

/-- Canonical bijection between Young diagrams of size $m$ and integer partitions of $m$. -/
def youngDiagramCardEquivPartition (m : ℕ) : {D : YoungDiagram // D.card = m} ≃ m.Partition where
  toFun D := D.1.toPartition D.2
  invFun p := ⟨YoungDiagram.ofPartition p, YoungDiagram.card_ofPartition p⟩
  left_inv D := Subtype.ext (YoungDiagram.ofPartition_toPartition D.2)
  right_inv p := YoungDiagram.ofPartition_injective
    (YoungDiagram.ofPartition_toPartition (YoungDiagram.card_ofPartition p))

@[simp, grind =]
theorem youngDiagramCardEquivPartition_apply (m : ℕ) (D : {D : YoungDiagram // D.card = m}) :
    youngDiagramCardEquivPartition m D = D.1.toPartition D.2 := (rfl)

@[simp, grind =]
theorem youngDiagramCardEquivPartition_symm_apply_coe (m : ℕ) (p : m.Partition) :
    ((youngDiagramCardEquivPartition m).symm p : YoungDiagram) =
      YoungDiagram.ofPartition p := (rfl)

/-- There are finitely many Young diagrams of fixed size $m$. -/
instance instFiniteYoungDiagramCard (m : ℕ) : Finite {D : YoungDiagram // D.card = m} :=
  Finite.of_equiv m.Partition (youngDiagramCardEquivPartition m).symm

/-- The type $\mathrm{LR}(\lambda, \mu; \tau)$ of pairs $(T, S)$ of Littlewood–Richardson
multitableaux of shapes `lam` and `mu` sharing a common sequence of content diagrams $\gamma(k)$
of sizes $|\gamma(k)| = \tau_k$. -/
abbrev LRMultitableauPair (lam mu : YoungDiagram) {r : ℕ} (tau : Fin r → ℕ) : Type :=
  Σ gamma : (k : Fin r) → {D : YoungDiagram // D.card = tau k},
    LRMultitableau lam (fun k ↦ (gamma k).1) × LRMultitableau mu (fun k ↦ (gamma k).1)

theorem LRMultitableauPair_def (lam mu : YoungDiagram) {r : ℕ} (tau : Fin r → ℕ) :
    LRMultitableauPair lam mu tau =
      (Σ gamma : (k : Fin r) → {D : YoungDiagram // D.card = tau k},
        LRMultitableau lam (fun k ↦ (gamma k).1) ×
          LRMultitableau mu (fun k ↦ (gamma k).1)) := (rfl)

/-- The set $\mathrm{LR}(\lambda, \mu; \tau)$ of Littlewood–Richardson multitableau pairs is
finite. -/
instance instFiniteLRMultitableauPair (lam mu : YoungDiagram) {r : ℕ} (tau : Fin r → ℕ) :
    Finite (LRMultitableauPair lam mu tau) := inferInstance

/-- Multiplicity $\mathrm{lr}(\lambda, \mu; \tau) = \#\mathrm{LR}(\lambda, \mu; \tau)$ counting
pairs of Littlewood–Richardson multitableaux of shapes $\lambda, \mu$ and shared content of size
profile $\tau$. -/
noncomputable def lrMultitableauCount {n : ℕ} (lam mu : n.Partition) {r : ℕ}
    (tau : Fin r → ℕ) : ℕ :=
  Nat.card (LRMultitableauPair (YoungDiagram.ofPartition lam) (YoungDiagram.ofPartition mu) tau)

theorem lrMultitableauCount_def {n : ℕ} (lam mu : n.Partition) {r : ℕ} (tau : Fin r → ℕ) :
    lrMultitableauCount lam mu tau =
      Nat.card (LRMultitableauPair
        (YoungDiagram.ofPartition lam) (YoungDiagram.ofPartition mu) tau) := (rfl)

end Multitableaux

/-! ### Matrix vanishing, column-sum, row-sum, and anti-diagonal conditions -/

section MatrixConditions

/-- Column vanishing condition on a $p \times q$ matrix $B$: $b_{i,j} = 0$ whenever $p < i + j + 1$
in $0$-based indices (i.e., $(i+1) + (j+1) > p + 1$). -/
def MatrixColVanish {p q : ℕ} {R : Type*} [Zero R] (B : Matrix (Fin p) (Fin q) R) : Prop :=
  ∀ (i : Fin p) (j : Fin q), p < i.1 + j.1 + 1 → B i j = 0
theorem matrixColVanish_def {p q : ℕ} {R : Type*} [Zero R] (B : Matrix (Fin p) (Fin q) R) :
    MatrixColVanish B = ∀ (i : Fin p) (j : Fin q), p < i.1 + j.1 + 1 → B i j = 0 := (rfl)
@[simp, grind =]
theorem matrixColVanish_iff {p q : ℕ} {R : Type*} [Zero R] {B : Matrix (Fin p) (Fin q) R} :
    MatrixColVanish B ↔ ∀ (i : Fin p) (j : Fin q), p < i.1 + j.1 + 1 → B i j = 0 := Iff.rfl

/-- Column partial-sum inequalities on a $p \times q$ matrix $B$: for $m = \min(p, q)$, every
$0$-based column $j$ with $j + 1 < m$, and every $0$-based row $i$ with $1 \le i$ and $i + j < p$,
$\sum_{k=i-1}^{p-2-j} B_{k, j+1} \le \sum_{k=i}^{p-1-j} B_{k, j}$. -/
def MatrixColIneq {p q : ℕ} {R : Type*} [AddCommMonoid R] [LE R]
    (B : Matrix (Fin p) (Fin q) R) : Prop :=
  ∀ (j : ℕ) (hj : j + 1 < min p q) (i : ℕ), 1 ≤ i → i + j < p →
    ∑ k ∈ Finset.univ.filter (fun k : Fin p ↦ i ≤ k.1 + 1 ∧ k.1 + j + 1 < p),
        B k ⟨j + 1, Nat.lt_of_lt_of_le hj (Nat.min_le_right p q)⟩ ≤
      ∑ k ∈ Finset.univ.filter (fun k : Fin p ↦ i ≤ k.1 ∧ k.1 + j < p),
        B k ⟨j, Nat.lt_of_succ_lt (Nat.lt_of_lt_of_le hj (Nat.min_le_right p q))⟩
theorem matrixColIneq_def {p q : ℕ} {R : Type*} [AddCommMonoid R] [LE R]
    (B : Matrix (Fin p) (Fin q) R) :
    MatrixColIneq B =
      ∀ (j : ℕ) (hj : j + 1 < min p q) (i : ℕ), 1 ≤ i → i + j < p →
        ∑ k ∈ Finset.univ.filter (fun k : Fin p ↦ i ≤ k.1 + 1 ∧ k.1 + j + 1 < p),
            B k ⟨j + 1, Nat.lt_of_lt_of_le hj (Nat.min_le_right p q)⟩ ≤
          ∑ k ∈ Finset.univ.filter (fun k : Fin p ↦ i ≤ k.1 ∧ k.1 + j < p),
            B k ⟨j, Nat.lt_of_succ_lt (Nat.lt_of_lt_of_le hj (Nat.min_le_right p q))⟩ := (rfl)
@[simp, grind =]
theorem matrixColIneq_iff {p q : ℕ} {R : Type*} [AddCommMonoid R] [LE R]
    {B : Matrix (Fin p) (Fin q) R} :
    MatrixColIneq B ↔
      ∀ (j : ℕ) (hj : j + 1 < min p q) (i : ℕ), 1 ≤ i → i + j < p →
        ∑ k ∈ Finset.univ.filter (fun k : Fin p ↦ i ≤ k.1 + 1 ∧ k.1 + j + 1 < p),
            B k ⟨j + 1, Nat.lt_of_lt_of_le hj (Nat.min_le_right p q)⟩ ≤
          ∑ k ∈ Finset.univ.filter (fun k : Fin p ↦ i ≤ k.1 ∧ k.1 + j < p),
            B k ⟨j, Nat.lt_of_succ_lt (Nat.lt_of_lt_of_le hj (Nat.min_le_right p q))⟩ := Iff.rfl

/-- Combined column conditions (vanishing plus column partial-sum inequalities) characterizing
when the RSK insertion tableau of a nonnegative integer matrix $B$ is canonical. -/
def SatisfiesMatrixColCond {p q : ℕ} {R : Type*} [AddCommMonoid R] [LE R]
    (B : Matrix (Fin p) (Fin q) R) : Prop := MatrixColVanish B ∧ MatrixColIneq B
theorem satisfiesMatrixColCond_def {p q : ℕ} {R : Type*} [AddCommMonoid R] [LE R]
    (B : Matrix (Fin p) (Fin q) R) :
    SatisfiesMatrixColCond B = (MatrixColVanish B ∧ MatrixColIneq B) := (rfl)
@[simp, grind =]
theorem satisfiesMatrixColCond_iff {p q : ℕ} {R : Type*} [AddCommMonoid R] [LE R]
    {B : Matrix (Fin p) (Fin q) R} :
    SatisfiesMatrixColCond B ↔ MatrixColVanish B ∧ MatrixColIneq B := Iff.rfl

/-- Row vanishing condition on a $p \times q$ matrix $B$: $b_{i,j} = 0$ whenever $q < i + j + 1$
in $0$-based indices (i.e., $(i+1) + (j+1) > q + 1$). -/
def MatrixRowVanish {p q : ℕ} {R : Type*} [Zero R] (B : Matrix (Fin p) (Fin q) R) : Prop :=
  ∀ (i : Fin p) (j : Fin q), q < i.1 + j.1 + 1 → B i j = 0
theorem matrixRowVanish_def {p q : ℕ} {R : Type*} [Zero R] (B : Matrix (Fin p) (Fin q) R) :
    MatrixRowVanish B = ∀ (i : Fin p) (j : Fin q), q < i.1 + j.1 + 1 → B i j = 0 := (rfl)
@[simp, grind =]
theorem matrixRowVanish_iff {p q : ℕ} {R : Type*} [Zero R] {B : Matrix (Fin p) (Fin q) R} :
    MatrixRowVanish B ↔ ∀ (i : Fin p) (j : Fin q), q < i.1 + j.1 + 1 → B i j = 0 := Iff.rfl

theorem matrixRowVanish_iff_colVanish_transpose {p q : ℕ} {R : Type*} [Zero R]
    {B : Matrix (Fin p) (Fin q) R} : MatrixRowVanish B ↔ MatrixColVanish Bᵀ := by
  simp only [matrixRowVanish_iff, matrixColVanish_iff, Matrix.transpose_apply]
  exact ⟨fun h j i hij ↦ h i j (by omega), fun h i j hij ↦ h j i (by omega)⟩

/-- Row partial-sum inequalities on a $p \times q$ matrix $B$: for $m = \min(p, q)$, every
$0$-based row $i$ with $i + 1 < m$, and every $0$-based column $j$ with $1 \le j$ and $j + i < q$,
$\sum_{l=j-1}^{q-2-i} B_{i+1, l} \le \sum_{l=j}^{q-1-i} B_{i, l}$. -/
def MatrixRowIneq {p q : ℕ} {R : Type*} [AddCommMonoid R] [LE R]
    (B : Matrix (Fin p) (Fin q) R) : Prop :=
  ∀ (i : ℕ) (hi : i + 1 < min p q) (j : ℕ), 1 ≤ j → j + i < q →
    ∑ l ∈ Finset.univ.filter (fun l : Fin q ↦ j ≤ l.1 + 1 ∧ l.1 + i + 1 < q),
        B ⟨i + 1, Nat.lt_of_lt_of_le hi (Nat.min_le_left p q)⟩ l ≤
      ∑ l ∈ Finset.univ.filter (fun l : Fin q ↦ j ≤ l.1 ∧ l.1 + i < q),
        B ⟨i, Nat.lt_of_succ_lt (Nat.lt_of_lt_of_le hi (Nat.min_le_left p q))⟩ l
theorem matrixRowIneq_def {p q : ℕ} {R : Type*} [AddCommMonoid R] [LE R]
    (B : Matrix (Fin p) (Fin q) R) :
    MatrixRowIneq B =
      ∀ (i : ℕ) (hi : i + 1 < min p q) (j : ℕ), 1 ≤ j → j + i < q →
        ∑ l ∈ Finset.univ.filter (fun l : Fin q ↦ j ≤ l.1 + 1 ∧ l.1 + i + 1 < q),
            B ⟨i + 1, Nat.lt_of_lt_of_le hi (Nat.min_le_left p q)⟩ l ≤
          ∑ l ∈ Finset.univ.filter (fun l : Fin q ↦ j ≤ l.1 ∧ l.1 + i < q),
            B ⟨i, Nat.lt_of_succ_lt (Nat.lt_of_lt_of_le hi (Nat.min_le_left p q))⟩ l := (rfl)
@[simp, grind =]
theorem matrixRowIneq_iff {p q : ℕ} {R : Type*} [AddCommMonoid R] [LE R]
    {B : Matrix (Fin p) (Fin q) R} :
    MatrixRowIneq B ↔
      ∀ (i : ℕ) (hi : i + 1 < min p q) (j : ℕ), 1 ≤ j → j + i < q →
        ∑ l ∈ Finset.univ.filter (fun l : Fin q ↦ j ≤ l.1 + 1 ∧ l.1 + i + 1 < q),
            B ⟨i + 1, Nat.lt_of_lt_of_le hi (Nat.min_le_left p q)⟩ l ≤
          ∑ l ∈ Finset.univ.filter (fun l : Fin q ↦ j ≤ l.1 ∧ l.1 + i < q),
            B ⟨i, Nat.lt_of_succ_lt (Nat.lt_of_lt_of_le hi (Nat.min_le_left p q))⟩ l := Iff.rfl

theorem matrixRowIneq_iff_colIneq_transpose {p q : ℕ} {R : Type*} [AddCommMonoid R] [LE R]
    {B : Matrix (Fin p) (Fin q) R} : MatrixRowIneq B ↔ MatrixColIneq Bᵀ := by
  simp only [matrixRowIneq_iff, matrixColIneq_iff, Matrix.transpose_apply]
  constructor <;> intro h i hi j hj1 hj2
  · exact h i (Nat.min_comm q p ▸ hi) j hj1 hj2
  · exact h i (Nat.min_comm p q ▸ hi) j hj1 hj2

/-- Combined row conditions (vanishing plus row partial-sum inequalities) characterizing when the
RSK recording tableau of a nonnegative integer matrix $B$ is canonical. -/
def SatisfiesMatrixRowCond {p q : ℕ} {R : Type*} [AddCommMonoid R] [LE R]
    (B : Matrix (Fin p) (Fin q) R) : Prop := MatrixRowVanish B ∧ MatrixRowIneq B
theorem satisfiesMatrixRowCond_def {p q : ℕ} {R : Type*} [AddCommMonoid R] [LE R]
    (B : Matrix (Fin p) (Fin q) R) :
    SatisfiesMatrixRowCond B = (MatrixRowVanish B ∧ MatrixRowIneq B) := (rfl)
@[simp, grind =]
theorem satisfiesMatrixRowCond_iff {p q : ℕ} {R : Type*} [AddCommMonoid R] [LE R]
    {B : Matrix (Fin p) (Fin q) R} :
    SatisfiesMatrixRowCond B ↔ MatrixRowVanish B ∧ MatrixRowIneq B := Iff.rfl

/-- A matrix $B$ satisfies the row conditions if and only if $B^{\mathsf{T}}$ satisfies the column
conditions. -/
theorem satisfiesMatrixRowCond_iff_colCond_transpose {p q : ℕ} {R : Type*}
    [AddCommMonoid R] [LE R] {B : Matrix (Fin p) (Fin q) R} :
    SatisfiesMatrixRowCond B ↔ SatisfiesMatrixColCond Bᵀ := by
  rw [satisfiesMatrixRowCond_iff, satisfiesMatrixColCond_iff,
    matrixRowVanish_iff_colVanish_transpose, matrixRowIneq_iff_colIneq_transpose]

/-- Anti-diagonal constancy condition on a $p \times q$ matrix $B$: for $m = \min(p, q)$, entries
with $i + j + 1 > m$ vanish and entries along each of the first $m$ anti-diagonals $i + j = d$
($d < m$) are constant. -/
def IsAntiDiagConstMatrix {p q : ℕ} {R : Type*} [Zero R] (B : Matrix (Fin p) (Fin q) R) : Prop :=
  (∀ (i : Fin p) (j : Fin q), min p q < i.1 + j.1 + 1 → B i j = 0) ∧
    (∀ (i₁ i₂ : Fin p) (j₁ j₂ : Fin q),
      i₁.1 + j₁.1 = i₂.1 + j₂.1 → i₁.1 + j₁.1 < min p q → B i₁ j₁ = B i₂ j₂)
theorem isAntiDiagConstMatrix_def {p q : ℕ} {R : Type*} [Zero R]
    (B : Matrix (Fin p) (Fin q) R) :
    IsAntiDiagConstMatrix B =
      ((∀ (i : Fin p) (j : Fin q), min p q < i.1 + j.1 + 1 → B i j = 0) ∧
        (∀ (i₁ i₂ : Fin p) (j₁ j₂ : Fin q),
          i₁.1 + j₁.1 = i₂.1 + j₂.1 → i₁.1 + j₁.1 < min p q → B i₁ j₁ = B i₂ j₂)) := (rfl)
@[simp, grind =]
theorem isAntiDiagConstMatrix_iff {p q : ℕ} {R : Type*} [Zero R]
    {B : Matrix (Fin p) (Fin q) R} :
    IsAntiDiagConstMatrix B ↔
      (∀ (i : Fin p) (j : Fin q), min p q < i.1 + j.1 + 1 → B i j = 0) ∧
        (∀ (i₁ i₂ : Fin p) (j₁ j₂ : Fin q),
          i₁.1 + j₁.1 = i₂.1 + j₂.1 → i₁.1 + j₁.1 < min p q → B i₁ j₁ = B i₂ j₂) := Iff.rfl

/-- In an anti-diagonal constant matrix, any two entries on the same anti-diagonal coincide. -/
theorem IsAntiDiagConstMatrix.eq_of_add_eq {p q : ℕ} {R : Type*} [Zero R]
    {B : Matrix (Fin p) (Fin q) R} (hB : IsAntiDiagConstMatrix B)
    {i₁ i₂ : Fin p} {j₁ j₂ : Fin q} (hsum : i₁.1 + j₁.1 = i₂.1 + j₂.1) :
    B i₁ j₁ = B i₂ j₂ := by
  by_cases hlt : i₁.1 + j₁.1 < min p q
  · exact hB.2 i₁ i₂ j₁ j₂ hsum hlt
  · rw [hB.1 i₁ j₁ (by omega), hB.1 i₂ j₂ (by omega)]

theorem isAntiDiagConstMatrix_transpose_iff {p q : ℕ} {R : Type*} [Zero R]
    {B : Matrix (Fin p) (Fin q) R} : IsAntiDiagConstMatrix Bᵀ ↔ IsAntiDiagConstMatrix B := by
  simp only [isAntiDiagConstMatrix_iff, Matrix.transpose_apply]
  refine ⟨fun ⟨h₁, h₂⟩ ↦ ⟨fun i j hij ↦ h₁ j i (by omega),
    fun i₁ i₂ j₁ j₂ hs hlt ↦ h₂ j₁ j₂ i₁ i₂ (by omega) (by omega)⟩,
    fun ⟨h₁, h₂⟩ ↦ ⟨fun j i hij ↦ h₁ i j (by omega),
    fun j₁ j₂ i₁ i₂ hs hlt ↦ h₂ i₁ i₂ j₁ j₂ (by omega) (by omega)⟩⟩

end MatrixConditions

/-! ### Three-dimensional tensors, stacked matrices, marginals, cones, and polytopes -/

section TensorsAndPolytopes

/-- A three-dimensional $p \times q \times r$ array over $R$, represented by its $r$ level
matrices `X k : Matrix (Fin p) (Fin q) R` so that `X k i j` denotes $x_{i+1, j+1}^{(k+1)}$. -/
abbrev Tensor3 (p q r : ℕ) (R : Type*) : Type _ := Fin r → Matrix (Fin p) (Fin q) R

/-- Levelwise matrix transpose $A^{\mathsf{T}}$ of a three-dimensional array, swapping the first
two coordinates at every level $k$. -/
def transpose3 {p q r : ℕ} {R : Type*} (X : Tensor3 p q r R) : Tensor3 q p r R := fun k ↦ (X k)ᵀ

theorem transpose3_def {p q r : ℕ} {R : Type*} (X : Tensor3 p q r R) :
    transpose3 X = fun k ↦ (X k)ᵀ := (rfl)

@[simp, grind =]
theorem transpose3_apply {p q r : ℕ} {R : Type*} (X : Tensor3 p q r R)
    (k : Fin r) (j : Fin q) (i : Fin p) : transpose3 X k j i = X k i j := (rfl)

@[simp, grind =]
theorem transpose3_transpose3 {p q r : ℕ} {R : Type*} (X : Tensor3 p q r R) :
    transpose3 (transpose3 X) = X := (rfl)

/-- Stacked block index in `Fin (m * r)` corresponding to inner index `i : Fin m` in the block of
level `k : Fin r`, ordered from top block `k = r - 1` down to bottom block `k = 0`. -/
def levelBlockIdx {m r : ℕ} (k : Fin r) (i : Fin m) : Fin (m * r) :=
  ⟨m * k.rev.1 + i.1, by
    calc m * k.rev.1 + i.1 < m * k.rev.1 + m := Nat.add_lt_add_left i.isLt _
      _ = m * (k.rev.1 + 1) := (Nat.mul_succ m k.rev.1).symm
      _ ≤ m * r := Nat.mul_le_mul_left m (Nat.succ_le_of_lt k.rev.isLt)⟩

theorem levelBlockIdx_def {m r : ℕ} (k : Fin r) (i : Fin m) :
    (levelBlockIdx k i).1 = m * k.rev.1 + i.1 := (rfl)

@[simp, grind =]
theorem val_levelBlockIdx {m r : ℕ} (k : Fin r) (i : Fin m) :
    (levelBlockIdx k i).1 = m * k.rev.1 + i.1 := (rfl)

/-- Vertically stacked $(p \cdot r) \times q$ matrix $X^{\mathsf{col}}$ with blocks $X^{(r)},
\dots, X^{(1)}$ from top to bottom. -/
def matCol {p q r : ℕ} {R : Type*} (X : Tensor3 p q r R) : Matrix (Fin (p * r)) (Fin q) R :=
  Matrix.of fun u j ↦
    X (Fin.rev ⟨u.1 / p, Nat.div_lt_of_lt_mul u.isLt⟩)
      ⟨u.1 % p, Nat.mod_lt u.1 (Nat.pos_of_ne_zero fun hp ↦ absurd u.isLt (by simp [hp]))⟩ j

theorem matCol_def {p q r : ℕ} {R : Type*} (X : Tensor3 p q r R) :
    matCol X = Matrix.of fun u j ↦
      X (Fin.rev ⟨u.1 / p, Nat.div_lt_of_lt_mul u.isLt⟩)
        ⟨u.1 % p, Nat.mod_lt u.1 (Nat.pos_of_ne_zero fun hp ↦ absurd u.isLt (by simp [hp]))⟩ j :=
  (rfl)

@[grind =]
theorem matCol_apply {p q r : ℕ} {R : Type*} (X : Tensor3 p q r R)
    (u : Fin (p * r)) (j : Fin q) :
    matCol X u j =
      X (Fin.rev ⟨u.1 / p, Nat.div_lt_of_lt_mul u.isLt⟩)
        ⟨u.1 % p, Nat.mod_lt u.1 (Nat.pos_of_ne_zero fun hp ↦ absurd u.isLt (by simp [hp]))⟩ j :=
  (rfl)

@[simp, grind =]
theorem matCol_levelBlockIdx {p q r : ℕ} {R : Type*} (X : Tensor3 p q r R)
    (k : Fin r) (i : Fin p) (j : Fin q) : matCol X (levelBlockIdx k i) j = X k i j := by
  have hp : 0 < p := Nat.zero_lt_of_lt i.isLt
  have hdiv : (p * k.rev.1 + i.1) / p = k.rev.1 := by
    rw [Nat.mul_add_div hp, Nat.div_eq_zero_iff.mpr (Or.inr i.isLt), Nat.add_zero]
  have hmod : (p * k.rev.1 + i.1) % p = i.1 := by
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt i.isLt]
  simp only [matCol_apply, val_levelBlockIdx]
  exact congrArg₂ (X · · j)
    ((congrArg Fin.rev (Fin.ext hdiv)).trans (Fin.rev_rev k)) (Fin.ext hmod)

/-- Horizontally stacked $p \times (q \cdot r)$ matrix $X^{\mathsf{row}}$ with blocks
$[X^{(r)} \ \cdots \ X^{(1)}]$ from left to right. -/
def matRow {p q r : ℕ} {R : Type*} (X : Tensor3 p q r R) : Matrix (Fin p) (Fin (q * r)) R :=
  Matrix.of fun i v ↦
    X (Fin.rev ⟨v.1 / q, Nat.div_lt_of_lt_mul v.isLt⟩) i
      ⟨v.1 % q, Nat.mod_lt v.1 (Nat.pos_of_ne_zero fun hq ↦ absurd v.isLt (by simp [hq]))⟩

theorem matRow_def {p q r : ℕ} {R : Type*} (X : Tensor3 p q r R) :
    matRow X = Matrix.of fun i v ↦
      X (Fin.rev ⟨v.1 / q, Nat.div_lt_of_lt_mul v.isLt⟩) i
        ⟨v.1 % q, Nat.mod_lt v.1 (Nat.pos_of_ne_zero fun hq ↦ absurd v.isLt (by simp [hq]))⟩ :=
  (rfl)

@[grind =]
theorem matRow_apply {p q r : ℕ} {R : Type*} (X : Tensor3 p q r R)
    (i : Fin p) (v : Fin (q * r)) :
    matRow X i v =
      X (Fin.rev ⟨v.1 / q, Nat.div_lt_of_lt_mul v.isLt⟩) i
        ⟨v.1 % q, Nat.mod_lt v.1 (Nat.pos_of_ne_zero fun hq ↦ absurd v.isLt (by simp [hq]))⟩ :=
  (rfl)

@[simp, grind =]
theorem matRow_levelBlockIdx {p q r : ℕ} {R : Type*} (X : Tensor3 p q r R)
    (k : Fin r) (i : Fin p) (j : Fin q) : matRow X i (levelBlockIdx k j) = X k i j :=
  matCol_levelBlockIdx (transpose3 X) k j i

/-- Transposing $X^{\mathsf{row}}$ yields $(X^{\mathsf{T}})^{\mathsf{col}}$. -/
@[simp, grind =]
theorem transpose_matRow {p q r : ℕ} {R : Type*} (X : Tensor3 p q r R) :
    (matRow X)ᵀ = matCol (transpose3 X) := (rfl)

/-- Transposing $X^{\mathsf{col}}$ yields $(X^{\mathsf{T}})^{\mathsf{row}}$. -/
@[simp, grind =]
theorem transpose_matCol {p q r : ℕ} {R : Type*} (X : Tensor3 p q r R) :
    (matCol X)ᵀ = matRow (transpose3 X) := (rfl)

/-- First $1$-marginal (row-plane sum) $\sum_{k, j} x_{i,j}^{(k)}$ of a three-dimensional array. -/
def rowMarginal {p q r : ℕ} {R : Type*} [AddCommMonoid R] (X : Tensor3 p q r R) (i : Fin p) : R :=
  ∑ k : Fin r, ∑ j : Fin q, X k i j

theorem rowMarginal_def {p q r : ℕ} {R : Type*} [AddCommMonoid R] (X : Tensor3 p q r R) :
    rowMarginal X = fun i ↦ ∑ k : Fin r, ∑ j : Fin q, X k i j := (rfl)

@[simp, grind =]
theorem rowMarginal_apply {p q r : ℕ} {R : Type*} [AddCommMonoid R] (X : Tensor3 p q r R)
    (i : Fin p) : rowMarginal X i = ∑ k : Fin r, ∑ j : Fin q, X k i j := (rfl)

/-- Second $1$-marginal (column-plane sum) $\sum_{k, i} x_{i,j}^{(k)}$ of a three-dimensional
array. -/
def colMarginal {p q r : ℕ} {R : Type*} [AddCommMonoid R] (X : Tensor3 p q r R) (j : Fin q) : R :=
  ∑ k : Fin r, ∑ i : Fin p, X k i j

theorem colMarginal_def {p q r : ℕ} {R : Type*} [AddCommMonoid R] (X : Tensor3 p q r R) :
    colMarginal X = fun j ↦ ∑ k : Fin r, ∑ i : Fin p, X k i j := (rfl)

@[simp, grind =]
theorem colMarginal_apply {p q r : ℕ} {R : Type*} [AddCommMonoid R] (X : Tensor3 p q r R)
    (j : Fin q) : colMarginal X j = ∑ k : Fin r, ∑ i : Fin p, X k i j := (rfl)

/-- Third $1$-marginal (level-plane sum) $\sum_{i, j} x_{i,j}^{(k)}$ of a three-dimensional
array. -/
def levelMarginal {p q r : ℕ} {R : Type*} [AddCommMonoid R] (X : Tensor3 p q r R)
    (k : Fin r) : R := ∑ i : Fin p, ∑ j : Fin q, X k i j

theorem levelMarginal_def {p q r : ℕ} {R : Type*} [AddCommMonoid R] (X : Tensor3 p q r R) :
    levelMarginal X = fun k ↦ ∑ i : Fin p, ∑ j : Fin q, X k i j := (rfl)

@[simp, grind =]
theorem levelMarginal_apply {p q r : ℕ} {R : Type*} [AddCommMonoid R] (X : Tensor3 p q r R)
    (k : Fin r) : levelMarginal X k = ∑ i : Fin p, ∑ j : Fin q, X k i j := (rfl)

@[simp]
theorem rowMarginal_transpose3 {p q r : ℕ} {R : Type*} [AddCommMonoid R]
    (X : Tensor3 p q r R) : rowMarginal (transpose3 X) = colMarginal X := (rfl)

@[simp]
theorem colMarginal_transpose3 {p q r : ℕ} {R : Type*} [AddCommMonoid R]
    (X : Tensor3 p q r R) : colMarginal (transpose3 X) = rowMarginal X := (rfl)

@[simp]
theorem levelMarginal_transpose3 {p q r : ℕ} {R : Type*} [AddCommMonoid R]
    (X : Tensor3 p q r R) : levelMarginal (transpose3 X) = levelMarginal X :=
  funext fun _ ↦ Finset.sum_comm

/-- Affine space of real $p \times q \times r$ tensors with prescribed real $1$-marginals
`(rowSum, colSum, levSum)`. -/
def marginalAffineSpaceOf {p q r : ℕ} (rowSum : Fin p → ℝ) (colSum : Fin q → ℝ)
    (levSum : Fin r → ℝ) : Set (Tensor3 p q r ℝ) :=
  {X | rowMarginal X = rowSum ∧ colMarginal X = colSum ∧ levelMarginal X = levSum}

theorem marginalAffineSpaceOf_def {p q r : ℕ} (rowSum : Fin p → ℝ) (colSum : Fin q → ℝ)
    (levSum : Fin r → ℝ) :
    marginalAffineSpaceOf rowSum colSum levSum =
      {X | rowMarginal X = rowSum ∧ colMarginal X = colSum ∧ levelMarginal X = levSum} := (rfl)

@[simp, grind =]
theorem mem_marginalAffineSpaceOf_iff {p q r : ℕ} {rowSum : Fin p → ℝ} {colSum : Fin q → ℝ}
    {levSum : Fin r → ℝ} {X : Tensor3 p q r ℝ} :
    X ∈ marginalAffineSpaceOf rowSum colSum levSum ↔
      rowMarginal X = rowSum ∧ colMarginal X = colSum ∧ levelMarginal X = levSum := Iff.rfl

/-- Affine space $\mathrm{A}(\lambda, \mu, \tau)$ of real $p \times q \times r$ tensors with
$1$-marginals given by partitions $\lambda, \mu \vdash n$ and $\tau : \mathrm{Fin}\, r \to
\mathbb{N}$. -/
def marginalAffineSpace {n : ℕ} (lam mu : n.Partition) {r : ℕ} (tau : Fin r → ℕ) :
    Set (Tensor3 lam.parts.card mu.parts.card r ℝ) :=
  marginalAffineSpaceOf (fun i ↦ (partVec lam i : ℝ)) (fun j ↦ (partVec mu j : ℝ))
    (fun k ↦ (tau k : ℝ))

theorem marginalAffineSpace_def {n : ℕ} (lam mu : n.Partition) {r : ℕ} (tau : Fin r → ℕ) :
    marginalAffineSpace lam mu tau =
      marginalAffineSpaceOf (fun i ↦ (partVec lam i : ℝ)) (fun j ↦ (partVec mu j : ℝ))
        (fun k ↦ (tau k : ℝ)) := (rfl)

@[simp, grind =]
theorem mem_marginalAffineSpace_iff {n : ℕ} {lam mu : n.Partition} {r : ℕ} {tau : Fin r → ℕ}
    {X : Tensor3 lam.parts.card mu.parts.card r ℝ} :
    X ∈ marginalAffineSpace lam mu tau ↔
      rowMarginal X = (fun i ↦ (partVec lam i : ℝ)) ∧
        colMarginal X = (fun j ↦ (partVec mu j : ℝ)) ∧
        levelMarginal X = (fun k ↦ (tau k : ℝ)) := Iff.rfl

/-- Three-way transportation polytope of nonnegative real $p \times q \times r$ tensors with
prescribed real $1$-marginals `(rowSum, colSum, levSum)`. -/
def transportPolytopeOf {p q r : ℕ} (rowSum : Fin p → ℝ) (colSum : Fin q → ℝ)
    (levSum : Fin r → ℝ) : Set (Tensor3 p q r ℝ) :=
  {X ∈ marginalAffineSpaceOf rowSum colSum levSum | ∀ k i j, 0 ≤ X k i j}

theorem transportPolytopeOf_def {p q r : ℕ} (rowSum : Fin p → ℝ) (colSum : Fin q → ℝ)
    (levSum : Fin r → ℝ) :
    transportPolytopeOf rowSum colSum levSum =
      {X ∈ marginalAffineSpaceOf rowSum colSum levSum | ∀ k i j, 0 ≤ X k i j} := (rfl)

@[simp, grind =]
theorem mem_transportPolytopeOf_iff {p q r : ℕ} {rowSum : Fin p → ℝ} {colSum : Fin q → ℝ}
    {levSum : Fin r → ℝ} {X : Tensor3 p q r ℝ} :
    X ∈ transportPolytopeOf rowSum colSum levSum ↔
      X ∈ marginalAffineSpaceOf rowSum colSum levSum ∧ ∀ k i j, 0 ≤ X k i j := Iff.rfl

/-- Three-way transportation polytope $\mathrm{T}(\lambda, \mu, \tau)$ of nonnegative real tensors
in $\mathrm{A}(\lambda, \mu, \tau)$. -/
def transportPolytope {n : ℕ} (lam mu : n.Partition) {r : ℕ} (tau : Fin r → ℕ) :
    Set (Tensor3 lam.parts.card mu.parts.card r ℝ) :=
  transportPolytopeOf (fun i ↦ (partVec lam i : ℝ)) (fun j ↦ (partVec mu j : ℝ))
    (fun k ↦ (tau k : ℝ))

theorem transportPolytope_def {n : ℕ} (lam mu : n.Partition) {r : ℕ} (tau : Fin r → ℕ) :
    transportPolytope lam mu tau =
      {X ∈ marginalAffineSpace lam mu tau | ∀ k i j, 0 ≤ X k i j} := (rfl)

@[simp, grind =]
theorem mem_transportPolytope_iff {n : ℕ} {lam mu : n.Partition} {r : ℕ} {tau : Fin r → ℕ}
    {X : Tensor3 lam.parts.card mu.parts.card r ℝ} :
    X ∈ transportPolytope lam mu tau ↔
      X ∈ marginalAffineSpace lam mu tau ∧ ∀ k i j, 0 ≤ X k i j := Iff.rfl

/-- Set $\mathrm{M}(\lambda, \mu, \tau)$ of three-dimensional nonnegative integer contingency
tables with $1$-marginals $\lambda, \mu, \tau$. -/
def contingencyTables {n : ℕ} (lam mu : n.Partition) {r : ℕ} (tau : Fin r → ℕ) :
    Set (Tensor3 lam.parts.card mu.parts.card r ℕ) :=
  {A | rowMarginal A = partVec lam ∧ colMarginal A = partVec mu ∧ levelMarginal A = tau}

theorem contingencyTables_def {n : ℕ} (lam mu : n.Partition) {r : ℕ} (tau : Fin r → ℕ) :
    contingencyTables lam mu tau =
      {A | rowMarginal A = partVec lam ∧ colMarginal A = partVec mu ∧ levelMarginal A = tau} :=
  (rfl)

@[simp, grind =]
theorem mem_contingencyTables_iff {n : ℕ} {lam mu : n.Partition} {r : ℕ} {tau : Fin r → ℕ}
    {A : Tensor3 lam.parts.card mu.parts.card r ℕ} :
    A ∈ contingencyTables lam mu tau ↔
      rowMarginal A = partVec lam ∧ colMarginal A = partVec mu ∧ levelMarginal A = tau := Iff.rfl

private lemma entry_le_rowMarginal {p q r : ℕ} {R : Type*} [AddCommMonoid R] [PartialOrder R]
    [IsOrderedAddMonoid R] (X : Tensor3 p q r R) (h0 : ∀ k i j, 0 ≤ X k i j)
    (k : Fin r) (i : Fin p) (j : Fin q) : X k i j ≤ rowMarginal X i := by
  calc X k i j ≤ ∑ j' : Fin q, X k i j' :=
        Finset.single_le_sum (fun j' _ ↦ h0 k i j') (Finset.mem_univ j)
    _ ≤ ∑ k' : Fin r, ∑ j' : Fin q, X k' i j' :=
        Finset.single_le_sum
          (fun k' _ ↦ Finset.sum_nonneg fun j' _ ↦ h0 k' i j') (Finset.mem_univ k)

/-- There are finitely many nonnegative integer three-way contingency tables in
$\mathrm{M}(\lambda, \mu, \tau)$. -/
instance instFiniteContingencyTables {n : ℕ} (lam mu : n.Partition) {r : ℕ} (tau : Fin r → ℕ) :
    Finite ↥(contingencyTables lam mu tau) := by
  refine Finite.of_injective
    (β := Fin r → Fin lam.parts.card → Fin mu.parts.card → Fin (n + 1))
    (fun A k i j ↦ ⟨A.1 k i j, by
      have h1 : A.1 k i j ≤ partVec lam i :=
        (entry_le_rowMarginal A.1 (fun _ _ _ ↦ Nat.zero_le _) k i j).trans_eq
          (congrFun A.2.1 i)
      have h2 : partVec lam i ≤ n :=
        (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)).trans_eq
          (sum_partVec lam)
      omega⟩) ?_
  intro A₁ A₂ h
  ext k i j
  exact congrArg Fin.val (congrFun (congrFun (congrFun h k) i) j)

/-- Combined vanishing conditions on a $p \times q \times r$ tensor $X$: `matCol X` satisfies
column vanishing and `matRow X` satisfies row vanishing. -/
def SatisfiesVanishing {p q r : ℕ} {R : Type*} [Zero R] (X : Tensor3 p q r R) : Prop :=
  MatrixColVanish (matCol X) ∧ MatrixRowVanish (matRow X)

theorem satisfiesVanishing_def {p q r : ℕ} {R : Type*} [Zero R] (X : Tensor3 p q r R) :
    SatisfiesVanishing X = (MatrixColVanish (matCol X) ∧ MatrixRowVanish (matRow X)) := (rfl)

@[simp, grind =]
theorem satisfiesVanishing_iff {p q r : ℕ} {R : Type*} [Zero R] {X : Tensor3 p q r R} :
    SatisfiesVanishing X ↔ MatrixColVanish (matCol X) ∧ MatrixRowVanish (matRow X) := Iff.rfl

/-- Column inequalities on a $p \times q \times r$ tensor $X$: `matCol X` satisfies the column
partial-sum inequalities. -/
def SatisfiesColIneq {p q r : ℕ} {R : Type*} [AddCommMonoid R] [LE R]
    (X : Tensor3 p q r R) : Prop := MatrixColIneq (matCol X)
theorem satisfiesColIneq_def {p q r : ℕ} {R : Type*} [AddCommMonoid R] [LE R]
    (X : Tensor3 p q r R) : SatisfiesColIneq X = MatrixColIneq (matCol X) := (rfl)
@[simp, grind =]
theorem satisfiesColIneq_iff {p q r : ℕ} {R : Type*} [AddCommMonoid R] [LE R]
    {X : Tensor3 p q r R} : SatisfiesColIneq X ↔ MatrixColIneq (matCol X) := Iff.rfl

/-- Row inequalities on a $p \times q \times r$ tensor $X$: `matRow X` satisfies the row
partial-sum inequalities. -/
def SatisfiesRowIneq {p q r : ℕ} {R : Type*} [AddCommMonoid R] [LE R]
    (X : Tensor3 p q r R) : Prop := MatrixRowIneq (matRow X)
theorem satisfiesRowIneq_def {p q r : ℕ} {R : Type*} [AddCommMonoid R] [LE R]
    (X : Tensor3 p q r R) : SatisfiesRowIneq X = MatrixRowIneq (matRow X) := (rfl)
@[simp, grind =]
theorem satisfiesRowIneq_iff {p q r : ℕ} {R : Type*} [AddCommMonoid R] [LE R]
    {X : Tensor3 p q r R} : SatisfiesRowIneq X ↔ MatrixRowIneq (matRow X) := Iff.rfl

theorem satisfiesRowIneq_iff_colIneq_transpose3 {p q r : ℕ} {R : Type*} [AddCommMonoid R] [LE R]
    {X : Tensor3 p q r R} : SatisfiesRowIneq X ↔ SatisfiesColIneq (transpose3 X) := by
  rw [satisfiesRowIneq_iff, matrixRowIneq_iff_colIneq_transpose, transpose_matRow,
    satisfiesColIneq_iff]

theorem satisfiesVanishing_transpose3_iff {p q r : ℕ} {R : Type*} [Zero R]
    {X : Tensor3 p q r R} : SatisfiesVanishing (transpose3 X) ↔ SatisfiesVanishing X := by
  rw [satisfiesVanishing_iff, satisfiesVanishing_iff, matrixRowVanish_iff_colVanish_transpose,
    matrixRowVanish_iff_colVanish_transpose, transpose_matRow, transpose3_transpose3,
    transpose_matRow, and_comm]

/-- The **column-row cone** $\mathrm{CR}(p, q; r)$ of nonnegative real $p \times q \times r$
tensors satisfying the vanishing, column, and row conditions. -/
def crCone (p q r : ℕ) : Set (Tensor3 p q r ℝ) :=
  {X | (∀ k i j, 0 ≤ X k i j) ∧ SatisfiesVanishing X ∧ SatisfiesColIneq X ∧ SatisfiesRowIneq X}
theorem crCone_def (p q r : ℕ) :
    crCone p q r =
      {X | (∀ k i j, 0 ≤ X k i j) ∧ SatisfiesVanishing X ∧
        SatisfiesColIneq X ∧ SatisfiesRowIneq X} := (rfl)
@[simp, grind =]
theorem mem_crCone_iff {p q r : ℕ} {X : Tensor3 p q r ℝ} :
    X ∈ crCone p q r ↔
      (∀ k i j, 0 ≤ X k i j) ∧ SatisfiesVanishing X ∧
        SatisfiesColIneq X ∧ SatisfiesRowIneq X := Iff.rfl

/-- Levelwise transposition exchanges $\mathrm{CR}(p, q; r)$ and $\mathrm{CR}(q, p; r)$. -/
theorem mem_crCone_transpose3_iff {p q r : ℕ} {X : Tensor3 p q r ℝ} :
    transpose3 X ∈ crCone q p r ↔ X ∈ crCone p q r := by
  simp only [mem_crCone_iff, satisfiesVanishing_transpose3_iff,
    satisfiesRowIneq_iff_colIneq_transpose3, transpose3_transpose3, transpose3_apply]
  exact ⟨fun ⟨h0, hv, hc, hr⟩ ↦ ⟨fun k i j ↦ h0 k j i, hv, hr, hc⟩,
    fun ⟨h0, hv, hc, hr⟩ ↦ ⟨fun k j i ↦ h0 k i j, hv, hr, hc⟩⟩

/-- The **column-row polytope** $\mathrm{CR}(\lambda, \mu; \tau)$ of real tensors in the
transportation polytope $\mathrm{T}(\lambda, \mu, \tau)$ satisfying the column-row cone
conditions. -/
def crPolytope {n : ℕ} (lam mu : n.Partition) {r : ℕ} (tau : Fin r → ℕ) :
    Set (Tensor3 lam.parts.card mu.parts.card r ℝ) :=
  transportPolytope lam mu tau ∩ crCone lam.parts.card mu.parts.card r
theorem crPolytope_def {n : ℕ} (lam mu : n.Partition) {r : ℕ} (tau : Fin r → ℕ) :
    crPolytope lam mu tau =
      transportPolytope lam mu tau ∩ crCone lam.parts.card mu.parts.card r := (rfl)
@[simp, grind =]
theorem mem_crPolytope_iff {n : ℕ} {lam mu : n.Partition} {r : ℕ} {tau : Fin r → ℕ}
    {X : Tensor3 lam.parts.card mu.parts.card r ℝ} :
    X ∈ crPolytope lam mu tau ↔
      X ∈ transportPolytope lam mu tau ∧ X ∈ crCone lam.parts.card mu.parts.card r := Iff.rfl

/-- The column-row polytope $\mathrm{CR}(\lambda, \mu; \tau)$ equals the intersection of the
marginal affine space $\mathrm{A}(\lambda, \mu, \tau)$ with the cone $\mathrm{CR}(p, q; r)$. -/
theorem crPolytope_eq_marginalAffineSpace_inter_crCone {n : ℕ} (lam mu : n.Partition) {r : ℕ}
    (tau : Fin r → ℕ) :
    crPolytope lam mu tau =
      marginalAffineSpace lam mu tau ∩ crCone lam.parts.card mu.parts.card r := by
  ext X
  simp only [mem_crPolytope_iff, mem_transportPolytope_iff, Set.mem_inter_iff, mem_crCone_iff]
  tauto

/-- Every column-row polytope is contained in the corresponding transportation polytope. -/
theorem crPolytope_subset_transportPolytope {n : ℕ} (lam mu : n.Partition) {r : ℕ}
    (tau : Fin r → ℕ) : crPolytope lam mu tau ⊆ transportPolytope lam mu tau :=
  Set.inter_subset_left

/-- Predicate asserting that every entry of a real $p \times q \times r$ tensor is an integer. -/
def IsIntTensor {p q r : ℕ} (X : Tensor3 p q r ℝ) : Prop := ∀ k i j, ∃ z : ℤ, X k i j = z
theorem isIntTensor_def {p q r : ℕ} (X : Tensor3 p q r ℝ) :
    IsIntTensor X = ∀ k i j, ∃ z : ℤ, X k i j = z := (rfl)
@[simp, grind =]
theorem isIntTensor_iff {p q r : ℕ} {X : Tensor3 p q r ℝ} :
    IsIntTensor X ↔ ∀ k i j, ∃ z : ℤ, X k i j = z := Iff.rfl

/-- Casts a nonnegative integer $p \times q \times r$ array entrywise to a real tensor. -/
def natToRealTensor {p q r : ℕ} (A : Tensor3 p q r ℕ) : Tensor3 p q r ℝ :=
  fun k ↦ (A k).map Nat.cast
theorem natToRealTensor_def {p q r : ℕ} (A : Tensor3 p q r ℕ) :
    natToRealTensor A = fun k ↦ (A k).map Nat.cast := (rfl)
@[simp, grind =]
theorem natToRealTensor_apply {p q r : ℕ} (A : Tensor3 p q r ℕ)
    (k : Fin r) (i : Fin p) (j : Fin q) : natToRealTensor A k i j = (A k i j : ℝ) := (rfl)

theorem natToRealTensor_injective {p q r : ℕ} :
    Function.Injective (natToRealTensor (p := p) (q := q) (r := r)) := by
  intro A₁ A₂ h
  ext k i j
  have h' : (A₁ k i j : ℝ) = (A₂ k i j : ℝ) := congrFun (congrFun (congrFun h k) i) j
  exact Nat.cast_injective h'

theorem isIntTensor_natToRealTensor {p q r : ℕ} (A : Tensor3 p q r ℕ) :
    IsIntTensor (natToRealTensor A) := fun k i j ↦ ⟨A k i j, by simp⟩

/-- Number $\# S$ of integer-valued tensors belonging to a subset $S \subseteq
\mathbb{R}^{p \times q \times r}$. -/
noncomputable def intPointCount {p q r : ℕ} (S : Set (Tensor3 p q r ℝ)) : ℕ :=
  Nat.card {X : Tensor3 p q r ℝ // X ∈ S ∧ IsIntTensor X}
theorem intPointCount_def {p q r : ℕ} (S : Set (Tensor3 p q r ℝ)) :
    intPointCount S = Nat.card {X : Tensor3 p q r ℝ // X ∈ S ∧ IsIntTensor X} := (rfl)

private lemma cast_toNat_choose_eq {p q r : ℕ} {X : Tensor3 p q r ℝ}
    (h0 : ∀ k i j, 0 ≤ X k i j) (hZ : IsIntTensor X) (k : Fin r) (i : Fin p) (j : Fin q) :
    (((hZ k i j).choose.toNat : ℕ) : ℝ) = X k i j := by
  have hz : X k i j = ((hZ k i j).choose : ℝ) := (hZ k i j).choose_spec
  have hnonneg : (0 : ℝ) ≤ ((hZ k i j).choose : ℝ) := hz ▸ h0 k i j
  have hz0 : 0 ≤ (hZ k i j).choose := by exact_mod_cast hnonneg
  calc (((hZ k i j).choose.toNat : ℕ) : ℝ)
      = (((hZ k i j).choose.toNat : ℤ) : ℝ) := (Int.cast_natCast _).symm
    _ = ((hZ k i j).choose : ℝ) := congrArg Int.cast (Int.toNat_of_nonneg hz0)
    _ = X k i j := hz.symm

/-- The set of integer points in any real transportation polytope `transportPolytopeOf` is
finite. -/
instance instFiniteIntPointsTransportPolytopeOf {p q r : ℕ} (rowSum : Fin p → ℝ)
    (colSum : Fin q → ℝ) (levSum : Fin r → ℝ) :
    Finite {X : Tensor3 p q r ℝ // X ∈ transportPolytopeOf rowSum colSum levSum ∧ IsIntTensor X} :=
  by
  classical
  let bound : Fin p → ℕ := fun i ↦ (exists_nat_gt (rowSum i)).choose
  have hbound : ∀ i : Fin p, rowSum i < (bound i : ℝ) :=
    fun i ↦ (exists_nat_gt (rowSum i)).choose_spec
  refine Finite.of_injective (β := Fin r → (i : Fin p) → Fin q → Fin (bound i))
    (fun X k i j ↦ ⟨(X.2.2 k i j).choose.toNat, by
      have hcast := cast_toNat_choose_eq X.2.1.2 X.2.2 k i j
      have hle : X.1 k i j ≤ rowSum i :=
        (entry_le_rowMarginal X.1 X.2.1.2 k i j).trans_eq (congrFun X.2.1.1.1 i)
      exact Nat.cast_lt.mp (lt_of_le_of_lt (hcast.trans_le hle) (hbound i))⟩) ?_
  intro X₁ X₂ h
  ext k i j
  have hfin := congrArg Fin.val (congrFun (congrFun (congrFun h k) i) j)
  dsimp only at hfin
  rw [← cast_toNat_choose_eq X₁.2.1.2 X₁.2.2 k i j,
    ← cast_toNat_choose_eq X₂.2.1.2 X₂.2.2 k i j, hfin]

/-- Every subset of `transportPolytopeOf rowSum colSum levSum` contains finitely many integer
points. -/
theorem finite_intPoints_of_subset_transportPolytopeOf {p q r : ℕ} {rowSum : Fin p → ℝ}
    {colSum : Fin q → ℝ} {levSum : Fin r → ℝ} {S : Set (Tensor3 p q r ℝ)}
    (hS : S ⊆ transportPolytopeOf rowSum colSum levSum) :
    Finite {X : Tensor3 p q r ℝ // X ∈ S ∧ IsIntTensor X} :=
  Finite.of_injective
    (β := {X // X ∈ transportPolytopeOf rowSum colSum levSum ∧ IsIntTensor X})
    (fun X ↦ ⟨X.1, hS X.2.1, X.2.2⟩)
    (by intro X₁ X₂ h; injection h with h'; exact Subtype.ext h')

instance instFiniteIntPointsTransportPolytope {n : ℕ} (lam mu : n.Partition) {r : ℕ}
    (tau : Fin r → ℕ) :
    Finite {X : Tensor3 lam.parts.card mu.parts.card r ℝ //
      X ∈ transportPolytope lam mu tau ∧ IsIntTensor X} :=
  instFiniteIntPointsTransportPolytopeOf _ _ _

instance instFiniteIntPointsCrPolytope {n : ℕ} (lam mu : n.Partition) {r : ℕ} (tau : Fin r → ℕ) :
    Finite {X : Tensor3 lam.parts.card mu.parts.card r ℝ //
      X ∈ crPolytope lam mu tau ∧ IsIntTensor X} :=
  finite_intPoints_of_subset_transportPolytopeOf (crPolytope_subset_transportPolytope lam mu tau)

/-- Canonical bijection between nonnegative integer contingency tables $\mathrm{M}(\lambda, \mu,
\tau)$ and integer points in the transportation polytope $\mathrm{T}(\lambda, \mu, \tau)$. -/
noncomputable def contingencyTablesEquivIntPoints {n : ℕ} (lam mu : n.Partition) {r : ℕ}
    (tau : Fin r → ℕ) :
    ↥(contingencyTables lam mu tau) ≃
      {X : Tensor3 lam.parts.card mu.parts.card r ℝ //
        X ∈ transportPolytope lam mu tau ∧ IsIntTensor X} :=
  let toFun : ↥(contingencyTables lam mu tau) →
      {X : Tensor3 lam.parts.card mu.parts.card r ℝ //
        X ∈ transportPolytope lam mu tau ∧ IsIntTensor X} :=
    fun A ↦ ⟨natToRealTensor A.1, ⟨⟨by
        ext i; rw [rowMarginal_apply, ← congrFun A.2.1 i, rowMarginal_apply]; simp, by
        ext j; rw [colMarginal_apply, ← congrFun A.2.2.1 j, colMarginal_apply]; simp, by
        ext k; rw [levelMarginal_apply, ← congrFun A.2.2.2 k, levelMarginal_apply]; simp⟩,
      fun _ _ _ ↦ Nat.cast_nonneg _⟩, isIntTensor_natToRealTensor A.1⟩
  let invFun : {X : Tensor3 lam.parts.card mu.parts.card r ℝ //
        X ∈ transportPolytope lam mu tau ∧ IsIntTensor X} →
      ↥(contingencyTables lam mu tau) :=
    fun X ↦
      let A : Tensor3 lam.parts.card mu.parts.card r ℕ :=
        fun k ↦ Matrix.of fun i j ↦ (X.2.2 k i j).choose.toNat
      have hA : natToRealTensor A = X.1 := by
        ext k i j; exact cast_toNat_choose_eq X.2.1.2 X.2.2 k i j
      ⟨A, ⟨by
        ext i; exact Nat.cast_injective (R := ℝ) (by
          simpa [rowMarginal_apply] using
            (congrFun (congrArg rowMarginal hA) i).trans (congrFun X.2.1.1.1 i)), by
        ext j; exact Nat.cast_injective (R := ℝ) (by
          simpa [colMarginal_apply] using
            (congrFun (congrArg colMarginal hA) j).trans (congrFun X.2.1.1.2.1 j)), by
        ext k; exact Nat.cast_injective (R := ℝ) (by
          simpa [levelMarginal_apply] using
            (congrFun (congrArg levelMarginal hA) k).trans (congrFun X.2.1.1.2.2 k))⟩⟩
  have hright : Function.RightInverse invFun toFun := fun X ↦ by
    apply Subtype.ext; ext k i j
    exact cast_toNat_choose_eq X.2.1.2 X.2.2 k i j
  { toFun := toFun
    invFun := invFun
    left_inv := fun A ↦ Subtype.ext
      (natToRealTensor_injective (congrArg Subtype.val (hright (toFun A))))
    right_inv := hright }

@[simp, grind =]
theorem contingencyTablesEquivIntPoints_apply_coe {n : ℕ} (lam mu : n.Partition) {r : ℕ}
    (tau : Fin r → ℕ) (A : ↥(contingencyTables lam mu tau)) :
    (contingencyTablesEquivIntPoints lam mu tau A).1 = natToRealTensor A.1 := (rfl)

/-- The cardinality of $\mathrm{M}(\lambda, \mu, \tau)$ equals $\#\mathrm{T}(\lambda, \mu,
\tau)$. -/
theorem natCard_contingencyTables_eq_intPointCount {n : ℕ} (lam mu : n.Partition) {r : ℕ}
    (tau : Fin r → ℕ) :
    Nat.card ↥(contingencyTables lam mu tau) = intPointCount (transportPolytope lam mu tau) :=
  Nat.card_congr (contingencyTablesEquivIntPoints lam mu tau)

/-- Intersection Young diagram $\alpha \cap \beta$ formed by the cells common to $\alpha$ and
$\beta$. -/
def partInterDiagram (α β : YoungDiagram) : YoungDiagram := α ⊓ β
theorem partInterDiagram_def (α β : YoungDiagram) : partInterDiagram α β = α ⊓ β := (rfl)
@[simp, grind =]
theorem cells_partInterDiagram (α β : YoungDiagram) :
    (partInterDiagram α β).cells = α.cells ∩ β.cells := YoungDiagram.cells_inf α β

@[simp, grind =]
theorem rowLen_partInterDiagram (α β : YoungDiagram) (i : ℕ) :
    (partInterDiagram α β).rowLen i = min (α.rowLen i) (β.rowLen i) := by
  refine le_antisymm (le_min
      (YoungDiagram.rowLen_le_of_le inf_le_left i)
      (YoungDiagram.rowLen_le_of_le inf_le_right i)) ?_
  refine YoungDiagram.le_rowLen_of_forall_mem fun j hj ↦ ?_
  rw [← YoungDiagram.mem_cells, cells_partInterDiagram, Finset.mem_inter, YoungDiagram.mem_cells,
    YoungDiagram.mem_cells, YoungDiagram.mem_iff_lt_rowLen, YoungDiagram.mem_iff_lt_rowLen]
  exact ⟨lt_of_lt_of_le hj (Nat.min_le_left _ _), lt_of_lt_of_le hj (Nat.min_le_right _ _)⟩

/-- Size $|\lambda \cap \mu|$ of the intersection of two partitions $\lambda, \mu \vdash n$. -/
def partInterSize {n : ℕ} (lam mu : n.Partition) : ℕ :=
  (partInterDiagram (YoungDiagram.ofPartition lam) (YoungDiagram.ofPartition mu)).card
theorem partInterSize_def {n : ℕ} (lam mu : n.Partition) :
    partInterSize lam mu =
      (partInterDiagram (YoungDiagram.ofPartition lam) (YoungDiagram.ofPartition mu)).card := (rfl)

/-- The intersection size $|\lambda \cap \mu|$ equals $\sum_{i=0}^{p-1} \min(\lambda_{i+1},
\mu_{i+1})$. -/
theorem partInterSize_eq_sum_min {n : ℕ} (lam mu : n.Partition) :
    partInterSize lam mu =
      ∑ i ∈ Finset.range lam.parts.card,
        min ((YoungDiagram.ofPartition lam).rowLen i)
          ((YoungDiagram.ofPartition mu).rowLen i) := by
  have hcol : (partInterDiagram (YoungDiagram.ofPartition lam)
      (YoungDiagram.ofPartition mu)).colLen 0 ≤ lam.parts.card :=
    (YoungDiagram.colLen_le_of_le inf_le_left 0).trans
      (YoungDiagram.colLen_zero_ofPartition lam).le
  rw [partInterSize_def, YoungDiagram.card_eq_sum_range_rowLen _ hcol]
  exact Finset.sum_congr rfl fun i _ ↦ rowLen_partInterDiagram _ _ i

end TensorsAndPolytopes

/-! ### Reduced inequalities, perturbation tensors, and polytope faces -/

section DimensionReductionDefs

/-- First-level coordinate $x_{j+1} = x_{1, j+1}^{(1)}$ for $0$-based $j < p$ (with $0 < r$ and
$j < q$), vanishing for $j \ge p$. -/
def diagEntry {p q r : ℕ} (X : Tensor3 p q r ℝ) (j : ℕ) : ℝ :=
  if h : 0 < r ∧ j < p ∧ j < q then
    X ⟨0, h.1⟩ ⟨0, Nat.zero_lt_of_lt h.2.1⟩ ⟨j, h.2.2⟩
  else 0
theorem diagEntry_def {p q r : ℕ} (X : Tensor3 p q r ℝ) (j : ℕ) :
    diagEntry X j =
      if h : 0 < r ∧ j < p ∧ j < q then
        X ⟨0, h.1⟩ ⟨0, Nat.zero_lt_of_lt h.2.1⟩ ⟨j, h.2.2⟩
      else 0 := (rfl)

@[simp, grind =]
theorem diagEntry_of_lt {p q r : ℕ} (X : Tensor3 p q r ℝ) {j : ℕ}
    (hr : 0 < r) (hjp : j < p) (hjq : j < q) :
    diagEntry X j = X ⟨0, hr⟩ ⟨0, Nat.zero_lt_of_lt hjp⟩ ⟨j, hjq⟩ := by
  rw [diagEntry_def]; split_ifs with h
  · rfl
  · exact absurd ⟨hr, hjp, hjq⟩ h

@[simp, grind =]
theorem diagEntry_of_le {p q r : ℕ} (X : Tensor3 p q r ℝ) {j : ℕ} (hj : p ≤ j) :
    diagEntry X j = 0 := by
  rw [diagEntry_def]; split_ifs with h
  · exact absurd h.2.1 (not_lt_of_ge hj)
  · rfl

/-- Sum $\gamma_{j+1}^{(k+1)} = \sum_{i=0}^{p-1} x_{i+1, j+1}^{(k+1)}$ of all entries in column
`j` of level `k`. -/
def colLevelSum {p q r : ℕ} (X : Tensor3 p q r ℝ) (k : Fin r) (j : Fin q) : ℝ :=
  ∑ i : Fin p, X k i j
theorem colLevelSum_def {p q r : ℕ} (X : Tensor3 p q r ℝ) (k : Fin r) (j : Fin q) :
    colLevelSum X k j = ∑ i : Fin p, X k i j := (rfl)
@[simp, grind =]
theorem colLevelSum_apply {p q r : ℕ} (X : Tensor3 p q r ℝ) (k : Fin r) (j : Fin q) :
    colLevelSum X k j = ∑ i : Fin p, X k i j := (rfl)

/-- Reduced column partial sum $S_{j+1, t}^c$: the sum of the first $t$ entries of $0$-based
column `j` of $\overline{X}^{\mathsf{col}}$ counted from bottom to top starting at
$x_{p, j+1}^{(2)}$ (`X 1 (p - 1) j`), with $S_{j+1, 0}^c = 0$. -/
def reducedColSum {p q r : ℕ} (X : Tensor3 p q r ℝ) (j t : ℕ) : ℝ :=
  if h : 0 < p ∧ j < q then
    ∑ u ∈ Finset.range t,
      if hu : 1 + u / p < r then X ⟨1 + u / p, hu⟩ ⟨p - 1 - u % p, by omega⟩ ⟨j, h.2⟩ else 0
  else 0
theorem reducedColSum_def {p q r : ℕ} (X : Tensor3 p q r ℝ) (j t : ℕ) :
    reducedColSum X j t =
      if h : 0 < p ∧ j < q then
        ∑ u ∈ Finset.range t,
          if hu : 1 + u / p < r then X ⟨1 + u / p, hu⟩ ⟨p - 1 - u % p, by omega⟩ ⟨j, h.2⟩ else 0
      else 0 := (rfl)
@[simp, grind =]
theorem reducedColSum_zero {p q r : ℕ} (X : Tensor3 p q r ℝ) (j : ℕ) :
    reducedColSum X j 0 = 0 := by simp [reducedColSum_def]

/-- For $t \le p$ and $2 \le r$, `reducedColSum X j t` sums the bottom $t$ entries
$\sum_{i = p - t}^{p - 1} X_{1, i, j}$ in column `j` of the second level $X^{(2)}$. -/
theorem reducedColSum_of_le_rows {p q r : ℕ} (X : Tensor3 p q r ℝ) {j t : ℕ}
    (hp : 0 < p) (hj : j < q) (hr : 2 ≤ r) (ht : t ≤ p) :
    reducedColSum X j t =
      ∑ i ∈ Finset.univ.filter (fun i : Fin p ↦ p - t ≤ i.1), X ⟨1, by omega⟩ i ⟨j, hj⟩ := by
  have hcond : 0 < p ∧ j < q := ⟨hp, hj⟩
  rw [reducedColSum_def, dite_eq_left_of_eq_true (eq_true hcond)]
  refine Finset.sum_bij (fun u _ ↦ (⟨p - 1 - u, by omega⟩ : Fin p))
    (fun u hu ↦ ?_) (fun u₁ hu₁ u₂ hu₂ heq ↦ ?_) (fun i hi ↦ ?_) (fun u hu ↦ ?_)
  · simp only [Finset.mem_range] at hu
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
  · simp only [Finset.mem_range] at hu₁ hu₂
    have hv := congrArg Fin.val heq; dsimp only at hv; omega
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    exact ⟨p - 1 - i.1, Finset.mem_range.mpr (by omega), Fin.ext (by dsimp only; omega)⟩
  · simp only [Finset.mem_range] at hu
    have hdiv : u / p = 0 := Nat.div_eq_zero_iff.mpr (Or.inr (lt_of_lt_of_le hu ht))
    have hmod : u % p = u := Nat.mod_eq_of_lt (lt_of_lt_of_le hu ht)
    have hu' : 1 + u / p < r := by omega
    rw [dite_eq_left_of_eq_true (eq_true hu')]
    exact congrArg₂ (X · · ⟨j, hj⟩) (Fin.ext (by simp [hdiv])) (Fin.ext (by simp [hmod]))

/-- Decomposition of $S_{j+1, t}^c$ for $t = c \cdot p + d$ ($d \le p$, $c + 2 \le r$) into
full column sums $\gamma_{j+1}^{(m+2)}$ plus the bottom $d$ entries of column `j` in level
$X^{(c+2)}$. -/
theorem reducedColSum_eq_colLevelSum_add {p q r : ℕ} (X : Tensor3 p q r ℝ) {j c d : ℕ}
    (hp : 0 < p) (hj : j < q) (hdp : d ≤ p) (hcr : c + 2 ≤ r) :
    reducedColSum X j (c * p + d) =
      (∑ m : Fin c, colLevelSum X ⟨m.1 + 1, by omega⟩ ⟨j, hj⟩) +
        ∑ i ∈ Finset.univ.filter (fun i : Fin p ↦ p - d ≤ i.1),
          X ⟨c + 1, by omega⟩ i ⟨j, hj⟩ := by
  have hcond : 0 < p ∧ j < q := ⟨hp, hj⟩
  rw [reducedColSum_def, dite_eq_left_of_eq_true (eq_true hcond), Finset.sum_range_add]
  congr 1
  · induction c with
    | zero => simp
    | succ c ih =>
      rw [Nat.succ_mul, Finset.sum_range_add, ih (by omega), Fin.sum_univ_castSucc]
      congr 1
      rw [colLevelSum_apply]
      refine Finset.sum_bij (fun v _ ↦ (⟨p - 1 - v, by omega⟩ : Fin p))
        (fun _ _ ↦ Finset.mem_univ _)
        (fun v₁ hv₁ v₂ hv₂ heq ↦ by
          simp only [Finset.mem_range] at hv₁ hv₂
          have hv := congrArg Fin.val heq; dsimp only at hv; omega)
        (fun i _ ↦ ⟨p - 1 - i.1, Finset.mem_range.mpr (by omega), Fin.ext (by dsimp; omega)⟩)
        (fun v hv ↦ ?_)
      simp only [Finset.mem_range] at hv
      have hdiv : (c * p + v) / p = c := by
        rw [mul_comm, Nat.mul_add_div hp, Nat.div_eq_zero_iff.mpr (Or.inr hv), Nat.add_zero]
      have hmod : (c * p + v) % p = v := by
        rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hv]
      have hu : 1 + (c * p + v) / p < r := by omega
      rw [dite_eq_left_of_eq_true (eq_true hu)]
      exact congrArg₂ (X · · ⟨j, hj⟩)
        (Fin.ext (by dsimp [Fin.last]; rw [hdiv, add_comm])) (Fin.ext (by simp [hmod]))
  · refine Finset.sum_bij (fun v _ ↦ (⟨p - 1 - v, by omega⟩ : Fin p))
      (fun v hv ↦ by
        simp only [Finset.mem_range] at hv
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega)
      (fun v₁ hv₁ v₂ hv₂ heq ↦ by
        simp only [Finset.mem_range] at hv₁ hv₂
        have hv := congrArg Fin.val heq; dsimp only at hv; omega)
      (fun i hi ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        exact ⟨p - 1 - i.1, Finset.mem_range.mpr (by omega), Fin.ext (by dsimp; omega)⟩)
      (fun v hv ↦ ?_)
    simp only [Finset.mem_range] at hv
    have hvp : v < p := lt_of_lt_of_le hv hdp
    have hdiv : (c * p + v) / p = c := by
      rw [mul_comm, Nat.mul_add_div hp, Nat.div_eq_zero_iff.mpr (Or.inr hvp), Nat.add_zero]
    have hmod : (c * p + v) % p = v := by
      rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hvp]
    have hu : 1 + (c * p + v) / p < r := by omega
    rw [dite_eq_left_of_eq_true (eq_true hu)]
    exact congrArg₂ (X · · ⟨j, hj⟩)
      (Fin.ext (by dsimp only; rw [hdiv]; omega)) (Fin.ext (by simp [hmod]))

/-- Reduced column inequality $\mathrm{C}(j+1, t)$:
$S_{j+2, t}^c \le x_{j+1} + S_{j+1, t-1}^c$ (for $0$-based column `j` and $1$-based count `t`). -/
def HoldsColIneqC {p q r : ℕ} (X : Tensor3 p q r ℝ) (j t : ℕ) : Prop :=
  reducedColSum X (j + 1) t ≤ diagEntry X j + reducedColSum X j (t - 1)
theorem holdsColIneqC_def {p q r : ℕ} (X : Tensor3 p q r ℝ) (j t : ℕ) :
    HoldsColIneqC X j t =
      (reducedColSum X (j + 1) t ≤ diagEntry X j + reducedColSum X j (t - 1)) := (rfl)
@[simp, grind =]
theorem holdsColIneqC_iff {p q r : ℕ} {X : Tensor3 p q r ℝ} {j t : ℕ} :
    HoldsColIneqC X j t ↔
      reducedColSum X (j + 1) t ≤ diagEntry X j + reducedColSum X j (t - 1) := Iff.rfl

/-- Sum $\rho_{i+1}^{(k+1)} = \sum_{j=0}^{q-1} x_{i+1, j+1}^{(k+1)}$ of all entries in row `i` of
level `k`. -/
def rowLevelSum {p q r : ℕ} (X : Tensor3 p q r ℝ) (k : Fin r) (i : Fin p) : ℝ :=
  ∑ j : Fin q, X k i j
theorem rowLevelSum_def {p q r : ℕ} (X : Tensor3 p q r ℝ) (k : Fin r) (i : Fin p) :
    rowLevelSum X k i = ∑ j : Fin q, X k i j := (rfl)
@[simp, grind =]
theorem rowLevelSum_apply {p q r : ℕ} (X : Tensor3 p q r ℝ) (k : Fin r) (i : Fin p) :
    rowLevelSum X k i = ∑ j : Fin q, X k i j := (rfl)

/-- Reduced row partial sum $S_{i+1, s}^r$: the sum of the first $s$ entries of $0$-based row `i`
of $\overline{X}^{\mathsf{row}}$ counted from right to left starting at $x_{i+1, q}^{(2)}$
(`X 1 i (q - 1)`), with $S_{i+1, 0}^r = 0$. -/
def reducedRowSum {p q r : ℕ} (X : Tensor3 p q r ℝ) (i s : ℕ) : ℝ :=
  if h : 0 < q ∧ i < p then
    ∑ v ∈ Finset.range s,
      if hv : 1 + v / q < r then X ⟨1 + v / q, hv⟩ ⟨i, h.2⟩ ⟨q - 1 - v % q, by omega⟩ else 0
  else 0
theorem reducedRowSum_def {p q r : ℕ} (X : Tensor3 p q r ℝ) (i s : ℕ) :
    reducedRowSum X i s =
      if h : 0 < q ∧ i < p then
        ∑ v ∈ Finset.range s,
          if hv : 1 + v / q < r then X ⟨1 + v / q, hv⟩ ⟨i, h.2⟩ ⟨q - 1 - v % q, by omega⟩ else 0
      else 0 := (rfl)
@[simp, grind =]
theorem reducedRowSum_zero {p q r : ℕ} (X : Tensor3 p q r ℝ) (i : ℕ) :
    reducedRowSum X i 0 = 0 := by simp [reducedRowSum_def]

/-- Reduced row sums of $X$ coincide with reduced column sums of `transpose3 X`. -/
@[grind =]
theorem reducedRowSum_eq_reducedColSum_transpose3 {p q r : ℕ} (X : Tensor3 p q r ℝ) (i s : ℕ) :
    reducedRowSum X i s = reducedColSum (transpose3 X) i s := (rfl)

/-- For $s \le q$ and $2 \le r$, `reducedRowSum X i s` sums the rightmost $s$ entries
$\sum_{j = q - s}^{q - 1} X_{1, i, j}$ in row `i` of the second level $X^{(2)}$. -/
theorem reducedRowSum_of_le_cols {p q r : ℕ} (X : Tensor3 p q r ℝ) {i s : ℕ}
    (hq : 0 < q) (hi : i < p) (hr : 2 ≤ r) (hs : s ≤ q) :
    reducedRowSum X i s =
      ∑ j ∈ Finset.univ.filter (fun j : Fin q ↦ q - s ≤ j.1), X ⟨1, by omega⟩ ⟨i, hi⟩ j :=
  reducedColSum_of_le_rows (transpose3 X) hq hi hr hs

/-- Decomposition of $S_{i+1, s}^r$ for $s = e \cdot q + f$ ($f \le q$, $e + 2 \le r$) into
full row sums $\rho_{i+1}^{(m+2)}$ plus the rightmost $f$ entries of row `i` in level
$X^{(e+2)}$. -/
theorem reducedRowSum_eq_rowLevelSum_add {p q r : ℕ} (X : Tensor3 p q r ℝ) {i e f : ℕ}
    (hq : 0 < q) (hi : i < p) (hfq : f ≤ q) (her : e + 2 ≤ r) :
    reducedRowSum X i (e * q + f) =
      (∑ m : Fin e, rowLevelSum X ⟨m.1 + 1, by omega⟩ ⟨i, hi⟩) +
        ∑ j ∈ Finset.univ.filter (fun j : Fin q ↦ q - f ≤ j.1),
          X ⟨e + 1, by omega⟩ ⟨i, hi⟩ j :=
  reducedColSum_eq_colLevelSum_add (transpose3 X) hq hi hfq her

/-- Reduced row inequality $\mathrm{R}(i+1, s)$:
$S_{i+2, s}^r \le x_{i+1} + S_{i+1, s-1}^r$ (for $0$-based row `i` and $1$-based count `s`). -/
def HoldsRowIneqR {p q r : ℕ} (X : Tensor3 p q r ℝ) (i s : ℕ) : Prop :=
  reducedRowSum X (i + 1) s ≤ diagEntry X i + reducedRowSum X i (s - 1)
theorem holdsRowIneqR_def {p q r : ℕ} (X : Tensor3 p q r ℝ) (i s : ℕ) :
    HoldsRowIneqR X i s =
      (reducedRowSum X (i + 1) s ≤ diagEntry X i + reducedRowSum X i (s - 1)) := (rfl)
@[simp, grind =]
theorem holdsRowIneqR_iff {p q r : ℕ} {X : Tensor3 p q r ℝ} {i s : ℕ} :
    HoldsRowIneqR X i s ↔
      reducedRowSum X (i + 1) s ≤ diagEntry X i + reducedRowSum X i (s - 1) := Iff.rfl

/-- Perturbation tensor $Z_{\ell+1}$ of size $p \times q \times r$ for $0$-based
$\ell : \mathrm{Fin}\, p$ ($1$-based $\ell_1 = \ell + 1 \in [p]$): entry $+1$ at $k=0$ when
$i + j + 1 = \ell$, entry $-1$ at $k=0$ when $i + j = \ell$, entry $+1$ at $k=1$ when $i = \ell$
and $j = \ell$, and $0$ otherwise. -/
def perturbZ (p q r : ℕ) (ℓ : Fin p) : Tensor3 p q r ℝ :=
  fun k ↦ Matrix.of fun i j ↦
    if k.1 = 0 ∧ i.1 + j.1 + 1 = ℓ.1 then 1
    else if k.1 = 0 ∧ i.1 + j.1 = ℓ.1 then -1
    else if k.1 = 1 ∧ i.1 = ℓ.1 ∧ j.1 = ℓ.1 then 1
    else 0
theorem perturbZ_def (p q r : ℕ) (ℓ : Fin p) :
    perturbZ p q r ℓ = fun k ↦ Matrix.of fun i j ↦
      if k.1 = 0 ∧ i.1 + j.1 + 1 = ℓ.1 then 1
      else if k.1 = 0 ∧ i.1 + j.1 = ℓ.1 then -1
      else if k.1 = 1 ∧ i.1 = ℓ.1 ∧ j.1 = ℓ.1 then 1
      else 0 := (rfl)
@[simp, grind =]
theorem perturbZ_apply (p q r : ℕ) (ℓ : Fin p) (k : Fin r) (i : Fin p) (j : Fin q) :
    perturbZ p q r ℓ k i j =
      if k.1 = 0 ∧ i.1 + j.1 + 1 = ℓ.1 then 1
      else if k.1 = 0 ∧ i.1 + j.1 = ℓ.1 then -1
      else if k.1 = 1 ∧ i.1 = ℓ.1 ∧ j.1 = ℓ.1 then 1
      else 0 := (rfl)

/-- Every entry of `perturbZ p q r ℓ` is an integer ($\in \{-1, 0, 1\}$). -/
theorem isIntTensor_perturbZ (p q r : ℕ) (ℓ : Fin p) : IsIntTensor (perturbZ p q r ℓ) := by
  intro k i j; rw [perturbZ_apply]
  split_ifs
  · exact ⟨1, by norm_num⟩
  · exact ⟨-1, by norm_num⟩
  · exact ⟨1, by norm_num⟩
  · exact ⟨0, by norm_num⟩

/-- Concrete verification of $Z_1$ for $(p, q, r) = (2, 3, 2)$ ($\ell = 0$): level $1$ has $-1$
at $(0, 0)$ and $0$ elsewhere; level $2$ has $+1$ at $(0, 0)$ and $0$ elsewhere. -/
theorem perturbZ_two_three_two_zero :
    perturbZ 2 3 2 0 0 = Matrix.of ![![-1, 0, 0], ![0, 0, 0]] ∧
      perturbZ 2 3 2 0 1 = Matrix.of ![![1, 0, 0], ![0, 0, 0]] := by
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;> norm_num [perturbZ_apply]

/-- Concrete verification of $Z_3$ for $(p, q, r) = (3, 4, 3)$ ($\ell = 2$): level $1$ has $+1$
on $i + j = 1$ and $-1$ on $i + j = 2$; level $2$ has $+1$ at $(2, 2)$; level $3$ is zero. -/
theorem perturbZ_three_four_three_two :
    perturbZ 3 4 3 2 0 = Matrix.of ![![0, 1, -1, 0], ![1, -1, 0, 0], ![-1, 0, 0, 0]] ∧
      perturbZ 3 4 3 2 1 = Matrix.of ![![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 1, 0]] ∧
      perturbZ 3 4 3 2 2 = 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> ext i j <;> fin_cases i <;> fin_cases j <;> norm_num [perturbZ_apply]

/-- Affine translation $\Phi_{\ell+1}(X) = X + Z_{\ell+1}$ shifting the level marginals by
$(-1, +1, 0, \dots, 0)$ while preserving row and column marginals when $2 \le r$ and $p \le q$. -/
def cancelMap (p q r : ℕ) (ℓ : Fin p) (X : Tensor3 p q r ℝ) : Tensor3 p q r ℝ :=
  X + perturbZ p q r ℓ
theorem cancelMap_def (p q r : ℕ) (ℓ : Fin p) (X : Tensor3 p q r ℝ) :
    cancelMap p q r ℓ X = X + perturbZ p q r ℓ := (rfl)
@[simp, grind =]
theorem cancelMap_apply (p q r : ℕ) (ℓ : Fin p) (X : Tensor3 p q r ℝ)
    (k : Fin r) (i : Fin p) (j : Fin q) :
    cancelMap p q r ℓ X k i j = X k i j + perturbZ p q r ℓ k i j := (rfl)

/-- The affine translation `cancelMap p q r ℓ` is injective. -/
theorem cancelMap_injective (p q r : ℕ) (ℓ : Fin p) : Function.Injective (cancelMap p q r ℓ) :=
  add_left_injective (perturbZ p q r ℓ)

/-- `cancelMap p q r ℓ` preserves integrality in both directions. -/
@[grind =]
theorem isIntTensor_cancelMap_iff {p q r : ℕ} (ℓ : Fin p) {X : Tensor3 p q r ℝ} :
    IsIntTensor (cancelMap p q r ℓ X) ↔ IsIntTensor X := by
  constructor <;> intro h k i j
  · obtain ⟨z₁, hz₁⟩ := h k i j
    obtain ⟨z₂, hz₂⟩ := isIntTensor_perturbZ p q r ℓ k i j
    refine ⟨z₁ - z₂, ?_⟩; push_cast; linarith [cancelMap_apply p q r ℓ X k i j]
  · obtain ⟨z₁, hz₁⟩ := h k i j
    obtain ⟨z₂, hz₂⟩ := isIntTensor_perturbZ p q r ℓ k i j
    refine ⟨z₁ + z₂, ?_⟩; push_cast; linarith [cancelMap_apply p q r ℓ X k i j]

/-- Face $P_{i+1}(\lambda, \mu; \tau) = \{X \in \mathrm{CR}(\lambda, \mu; \tau) \mid x_{i+1} =
0\}$ of the column-row polytope. -/
def faceP1 {n : ℕ} (lam mu : n.Partition) {r : ℕ} (tau : Fin r → ℕ)
    (i : Fin lam.parts.card) : Set (Tensor3 lam.parts.card mu.parts.card r ℝ) :=
  {X ∈ crPolytope lam mu tau | diagEntry X i.1 = 0}
theorem faceP1_def {n : ℕ} (lam mu : n.Partition) {r : ℕ} (tau : Fin r → ℕ)
    (i : Fin lam.parts.card) :
    faceP1 lam mu tau i = {X ∈ crPolytope lam mu tau | diagEntry X i.1 = 0} := (rfl)
@[simp, grind =]
theorem mem_faceP1_iff {n : ℕ} {lam mu : n.Partition} {r : ℕ} {tau : Fin r → ℕ}
    {i : Fin lam.parts.card} {X : Tensor3 lam.parts.card mu.parts.card r ℝ} :
    X ∈ faceP1 lam mu tau i ↔ X ∈ crPolytope lam mu tau ∧ diagEntry X i.1 = 0 := Iff.rfl

/-- Face $P_{i+1, j+1}^{(2)}(\lambda, \mu; \tau) = \{X \in \mathrm{CR}(\lambda, \mu; \tau) \mid
x_{i+1, j+1}^{(2)} = 0\}$ for $0$-based $i, j : \mathrm{Fin}\, p$. -/
def faceP2 {n : ℕ} (lam mu : n.Partition) {r : ℕ} (tau : Fin r → ℕ)
    (i j : Fin lam.parts.card) : Set (Tensor3 lam.parts.card mu.parts.card r ℝ) :=
  {X ∈ crPolytope lam mu tau |
    ∃ (hr : 1 < r) (hj : j.1 < mu.parts.card), X ⟨1, hr⟩ i ⟨j.1, hj⟩ = 0}
theorem faceP2_def {n : ℕ} (lam mu : n.Partition) {r : ℕ} (tau : Fin r → ℕ)
    (i j : Fin lam.parts.card) :
    faceP2 lam mu tau i j =
      {X ∈ crPolytope lam mu tau |
        ∃ (hr : 1 < r) (hj : j.1 < mu.parts.card), X ⟨1, hr⟩ i ⟨j.1, hj⟩ = 0} := (rfl)
@[simp, grind =]
theorem mem_faceP2_iff {n : ℕ} {lam mu : n.Partition} {r : ℕ} {tau : Fin r → ℕ}
    {i j : Fin lam.parts.card} {X : Tensor3 lam.parts.card mu.parts.card r ℝ} :
    X ∈ faceP2 lam mu tau i j ↔
      X ∈ crPolytope lam mu tau ∧
        ∃ (hr : 1 < r) (hj : j.1 < mu.parts.card), X ⟨1, hr⟩ i ⟨j.1, hj⟩ = 0 := Iff.rfl

/-- Face $C_{j+1, t}(\lambda, \mu; \tau)$ cut out on $\mathrm{CR}(\lambda, \mu; \tau)$ by equality
in the reduced column inequality $\mathrm{C}(j+1, t)$ for $j \in \{0, \dots, p-1\}$ (with
$j + 1 < q$), $t \in \{1, \dots, p\}$, and $1 < r$. -/
def faceC {n : ℕ} (lam mu : n.Partition) {r : ℕ} (tau : Fin r → ℕ) (j t : ℕ) :
    Set (Tensor3 lam.parts.card mu.parts.card r ℝ) :=
  {X ∈ crPolytope lam mu tau |
    1 < r ∧ j < lam.parts.card ∧ j + 1 < mu.parts.card ∧
      1 ≤ t ∧ t ≤ lam.parts.card ∧
      diagEntry X j + reducedColSum X j (t - 1) = reducedColSum X (j + 1) t}
theorem faceC_def {n : ℕ} (lam mu : n.Partition) {r : ℕ} (tau : Fin r → ℕ) (j t : ℕ) :
    faceC lam mu tau j t =
      {X ∈ crPolytope lam mu tau |
        1 < r ∧ j < lam.parts.card ∧ j + 1 < mu.parts.card ∧
          1 ≤ t ∧ t ≤ lam.parts.card ∧
          diagEntry X j + reducedColSum X j (t - 1) = reducedColSum X (j + 1) t} := (rfl)
@[simp, grind =]
theorem mem_faceC_iff {n : ℕ} {lam mu : n.Partition} {r : ℕ} {tau : Fin r → ℕ} {j t : ℕ}
    {X : Tensor3 lam.parts.card mu.parts.card r ℝ} :
    X ∈ faceC lam mu tau j t ↔
      X ∈ crPolytope lam mu tau ∧
        1 < r ∧ j < lam.parts.card ∧ j + 1 < mu.parts.card ∧
        1 ≤ t ∧ t ≤ lam.parts.card ∧
        diagEntry X j + reducedColSum X j (t - 1) = reducedColSum X (j + 1) t := Iff.rfl

/-- Face $R_{i+1, s}(\lambda, \mu; \tau)$ cut out on $\mathrm{CR}(\lambda, \mu; \tau)$ by equality
in the reduced row inequality $\mathrm{R}(i+1, s)$ for $i \in \{0, \dots, p-2\}$,
$s \in \{1, \dots, q\}$, and $1 < r$. -/
def faceR {n : ℕ} (lam mu : n.Partition) {r : ℕ} (tau : Fin r → ℕ) (i s : ℕ) :
    Set (Tensor3 lam.parts.card mu.parts.card r ℝ) :=
  {X ∈ crPolytope lam mu tau |
    1 < r ∧ i + 1 < lam.parts.card ∧ 1 ≤ s ∧ s ≤ mu.parts.card ∧
      diagEntry X i + reducedRowSum X i (s - 1) = reducedRowSum X (i + 1) s}
theorem faceR_def {n : ℕ} (lam mu : n.Partition) {r : ℕ} (tau : Fin r → ℕ) (i s : ℕ) :
    faceR lam mu tau i s =
      {X ∈ crPolytope lam mu tau |
        1 < r ∧ i + 1 < lam.parts.card ∧ 1 ≤ s ∧ s ≤ mu.parts.card ∧
          diagEntry X i + reducedRowSum X i (s - 1) = reducedRowSum X (i + 1) s} := (rfl)
@[simp, grind =]
theorem mem_faceR_iff {n : ℕ} {lam mu : n.Partition} {r : ℕ} {tau : Fin r → ℕ} {i s : ℕ}
    {X : Tensor3 lam.parts.card mu.parts.card r ℝ} :
    X ∈ faceR lam mu tau i s ↔
      X ∈ crPolytope lam mu tau ∧
        1 < r ∧ i + 1 < lam.parts.card ∧ 1 ≤ s ∧ s ≤ mu.parts.card ∧
        diagEntry X i + reducedRowSum X i (s - 1) = reducedRowSum X (i + 1) s := Iff.rfl

/-- Union of faces $F^+_{\ell+1}(\lambda, \mu, \tau)$ for $0$-based $\ell : \mathrm{Fin}\, p$
($1$-based $\ell_1 = \ell + 1 \in [p]$): for $\ell = 0$ ($\ell_1 = 1$), $P_{1,1}^{(2)}(\lambda,
\mu; \tau)$; for $\ell > 0$ ($\ell_1 \ge 2$), $P_{\ell_1-1} \cup P_{\ell_1, \ell_1}^{(2)} \cup
\bigcup_{t=1}^{p-\ell_1} C_{\ell_1-1, t} \cup \bigcup_{s=1}^{q-\ell_1} R_{\ell_1-1, s}$. -/
def facesPlus {n : ℕ} (lam mu : n.Partition) {r : ℕ} (tau : Fin r → ℕ)
    (ℓ : Fin lam.parts.card) : Set (Tensor3 lam.parts.card mu.parts.card r ℝ) :=
  if 0 < ℓ.1 then
    faceP1 lam mu tau ⟨ℓ.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) ℓ.isLt⟩ ∪
      faceP2 lam mu tau ℓ ℓ ∪
      (⋃ (t : ℕ) (_ : 1 ≤ t ∧ t + ℓ.1 + 1 ≤ lam.parts.card), faceC lam mu tau (ℓ.1 - 1) t) ∪
      (⋃ (s : ℕ) (_ : 1 ≤ s ∧ s + ℓ.1 + 1 ≤ mu.parts.card), faceR lam mu tau (ℓ.1 - 1) s)
  else
    faceP2 lam mu tau ℓ ℓ
theorem facesPlus_def {n : ℕ} (lam mu : n.Partition) {r : ℕ} (tau : Fin r → ℕ)
    (ℓ : Fin lam.parts.card) :
    facesPlus lam mu tau ℓ =
      if 0 < ℓ.1 then
        faceP1 lam mu tau ⟨ℓ.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) ℓ.isLt⟩ ∪
          faceP2 lam mu tau ℓ ℓ ∪
          (⋃ (t : ℕ) (_ : 1 ≤ t ∧ t + ℓ.1 + 1 ≤ lam.parts.card),
            faceC lam mu tau (ℓ.1 - 1) t) ∪
          (⋃ (s : ℕ) (_ : 1 ≤ s ∧ s + ℓ.1 + 1 ≤ mu.parts.card),
            faceR lam mu tau (ℓ.1 - 1) s)
      else
        faceP2 lam mu tau ℓ ℓ := (rfl)
@[simp, grind =]
theorem mem_facesPlus_iff {n : ℕ} {lam mu : n.Partition} {r : ℕ} {tau : Fin r → ℕ}
    {ℓ : Fin lam.parts.card} {X : Tensor3 lam.parts.card mu.parts.card r ℝ} :
    X ∈ facesPlus lam mu tau ℓ ↔
      if 0 < ℓ.1 then
        X ∈ faceP1 lam mu tau ⟨ℓ.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) ℓ.isLt⟩ ∪
          faceP2 lam mu tau ℓ ℓ ∪
          (⋃ (t : ℕ) (_ : 1 ≤ t ∧ t + ℓ.1 + 1 ≤ lam.parts.card),
            faceC lam mu tau (ℓ.1 - 1) t) ∪
          (⋃ (s : ℕ) (_ : 1 ≤ s ∧ s + ℓ.1 + 1 ≤ mu.parts.card),
            faceR lam mu tau (ℓ.1 - 1) s)
      else
        X ∈ faceP2 lam mu tau ℓ ℓ := by
  rw [facesPlus_def]; split_ifs <;> rfl

/-- Union of faces $F^-_{\ell+1}(\lambda, \mu, \overline{\tau})$ for $0$-based
$\ell : \mathrm{Fin}\, p$ ($1$-based $\ell_1 = \ell + 1 \in [p]$): $P_p(\lambda, \mu;
\overline{\tau})$ when $\ell_1 = p$ and $p = q$, and
$\bigcup_{t=1}^{p-\ell_1+1} C_{\ell_1, t} \cup \bigcup_{s=1}^{q-\ell_1+1} R_{\ell_1, s}$ when
$\ell_1 < p$ or $p < q$. -/
def facesMinus {n : ℕ} (lam mu : n.Partition) {r : ℕ} (tau : Fin r → ℕ)
    (ℓ : Fin lam.parts.card) : Set (Tensor3 lam.parts.card mu.parts.card r ℝ) :=
  if ℓ.1 + 1 = lam.parts.card ∧ lam.parts.card = mu.parts.card then
    faceP1 lam mu tau ℓ
  else
    (⋃ (t : ℕ) (_ : 1 ≤ t ∧ t + ℓ.1 ≤ lam.parts.card), faceC lam mu tau ℓ.1 t) ∪
      (⋃ (s : ℕ) (_ : 1 ≤ s ∧ s + ℓ.1 ≤ mu.parts.card), faceR lam mu tau ℓ.1 s)
theorem facesMinus_def {n : ℕ} (lam mu : n.Partition) {r : ℕ} (tau : Fin r → ℕ)
    (ℓ : Fin lam.parts.card) :
    facesMinus lam mu tau ℓ =
      if ℓ.1 + 1 = lam.parts.card ∧ lam.parts.card = mu.parts.card then
        faceP1 lam mu tau ℓ
      else
        (⋃ (t : ℕ) (_ : 1 ≤ t ∧ t + ℓ.1 ≤ lam.parts.card), faceC lam mu tau ℓ.1 t) ∪
          (⋃ (s : ℕ) (_ : 1 ≤ s ∧ s + ℓ.1 ≤ mu.parts.card), faceR lam mu tau ℓ.1 s) := (rfl)
@[simp, grind =]
theorem mem_facesMinus_iff {n : ℕ} {lam mu : n.Partition} {r : ℕ} {tau : Fin r → ℕ}
    {ℓ : Fin lam.parts.card} {X : Tensor3 lam.parts.card mu.parts.card r ℝ} :
    X ∈ facesMinus lam mu tau ℓ ↔
      if ℓ.1 + 1 = lam.parts.card ∧ lam.parts.card = mu.parts.card then
        X ∈ faceP1 lam mu tau ℓ
      else
        X ∈ (⋃ (t : ℕ) (_ : 1 ≤ t ∧ t + ℓ.1 ≤ lam.parts.card), faceC lam mu tau ℓ.1 t) ∪
          (⋃ (s : ℕ) (_ : 1 ≤ s ∧ s + ℓ.1 ≤ mu.parts.card), faceR lam mu tau ℓ.1 s) := by
  rw [facesMinus_def]; split_ifs <;> rfl

/-- Every point of `facesPlus lam mu tau ℓ` belongs to `crPolytope lam mu tau`. -/
theorem facesPlus_subset_crPolytope {n : ℕ} (lam mu : n.Partition) {r : ℕ} (tau : Fin r → ℕ)
    (ℓ : Fin lam.parts.card) : facesPlus lam mu tau ℓ ⊆ crPolytope lam mu tau := by
  intro X hX; rw [facesPlus_def] at hX
  split_ifs at hX
  · rcases hX with ((h | h) | h) | h
    · exact (mem_faceP1_iff.mp h).1
    · exact (mem_faceP2_iff.mp h).1
    · obtain ⟨t, _, hX'⟩ := Set.mem_iUnion₂.mp h; exact (mem_faceC_iff.mp hX').1
    · obtain ⟨s, _, hX'⟩ := Set.mem_iUnion₂.mp h; exact (mem_faceR_iff.mp hX').1
  · exact (mem_faceP2_iff.mp hX).1

/-- Every point of `facesMinus lam mu tau ℓ` belongs to `crPolytope lam mu tau`. -/
theorem facesMinus_subset_crPolytope {n : ℕ} (lam mu : n.Partition) {r : ℕ} (tau : Fin r → ℕ)
    (ℓ : Fin lam.parts.card) : facesMinus lam mu tau ℓ ⊆ crPolytope lam mu tau := by
  intro X hX; rw [facesMinus_def] at hX
  split_ifs at hX
  · exact (mem_faceP1_iff.mp hX).1
  · rcases hX with h | h
    · obtain ⟨t, _, hX'⟩ := Set.mem_iUnion₂.mp h; exact (mem_faceC_iff.mp hX').1
    · obtain ⟨s, _, hX'⟩ := Set.mem_iUnion₂.mp h; exact (mem_faceR_iff.mp hX').1

instance instFiniteIntPointsFacesPlus {n : ℕ} (lam mu : n.Partition) {r : ℕ} (tau : Fin r → ℕ)
    (ℓ : Fin lam.parts.card) :
    Finite {X : Tensor3 lam.parts.card mu.parts.card r ℝ //
      X ∈ facesPlus lam mu tau ℓ ∧ IsIntTensor X} :=
  finite_intPoints_of_subset_transportPolytopeOf
    ((facesPlus_subset_crPolytope lam mu tau ℓ).trans
      (crPolytope_subset_transportPolytope lam mu tau))

instance instFiniteIntPointsFacesMinus {n : ℕ} (lam mu : n.Partition) {r : ℕ} (tau : Fin r → ℕ)
    (ℓ : Fin lam.parts.card) :
    Finite {X : Tensor3 lam.parts.card mu.parts.card r ℝ //
      X ∈ facesMinus lam mu tau ℓ ∧ IsIntTensor X} :=
  finite_intPoints_of_subset_transportPolytopeOf
    ((facesMinus_subset_crPolytope lam mu tau ℓ).trans
      (crPolytope_subset_transportPolytope lam mu tau))

end DimensionReductionDefs

end Papers.arxiv_2510_16278
