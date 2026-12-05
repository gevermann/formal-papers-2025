module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saintan Wu, Sen-Peng Eu, Kuo-Han Ku,
   Yu-Sheng Shih, "Combinatorial proofs of Petrie Pieri rule and Plethystic Pieri rule",
   arXiv:2509.16872, https://arxiv.org/abs/2509.16872v2. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Graph.Tree
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import TauCeti.Data.Finset.Inversions

import Mathlib.GroupTheory.Perm.Cycle.Concrete
import Mathlib.LinearAlgebra.Matrix.Block
import TauCeti.GroupTheory.Perm.Inversion

/-!
# Petrie Matrices, Petrie Graphs, and Good-Orientation Determinant Formula

Develops Petrie row vectors (`intervalVec`), Petrie and totally Petrie matrices (`IsPetrieMatrix`,
`IsTotallyPetrie`), Petrie multigraphs (`petrieGraphOfEndpoints`, `petrieGraph`), rooted
outdegree-1 orientations (`IsRootedOutOneOrientation`, `GoodOrientation`), and the weighted-sum
determinant formula via cycle-reversal involutions.

## Main declarations

* `intervalVec`, `IsPetrieRow`, `IsPetrieMatrix`,
  `IsTotallyPetrie`, `IsTotallyPetrie.isPetrieMatrix`.
* `petrieGraphOfEndpoints`, `petrieMatrixEndpoints`, `petrieGraph`,
  `petrieGraphOfEndpoints_eq_petrieGraph_of_loopless`.
* `orientTail`, `orientHead`, `IsGoodOrientation`, `GoodOrientation`, `GoodOrientation.size`,
  `GoodOrientation.perm`, `GoodOrientation.invCount`, `GoodOrientation.weight`.
* `signedTail`, `IsRootedOutOneOrientation`, `RootedOutOneOrientation`, `card_allOutOne_unicyclic`,
  `rootedOutOneCompEquiv`, `goodOrientationEquivRootedOutOne`, `card_rootedOutOne_eq_one_of_isTree`,
  `card_rootedOutOne_eq_zero_or_two_pow`, `card_rootedOutOne_ne_zero_spec`,
  `card_goodOrientation_eq_one_of_isTree`, `card_goodOrientation_eq_zero_or_two_pow`,
  `card_goodOrientation_ne_zero_spec`.
* `GoodOrientation.reverseCycle`, `GoodOrientation.weight_reverseCycle`,
  `det_intervalVec_eq_sum_goodOrientation`, `det_petrieMatrix_eq_sum_goodOrientation`,
  `det_petrieMatrix_ne_zero_iff_isTree`, `det_petrieMatrix_mem_neg_one_zero_one`.

## Source correspondence

Source: `Rev1-Petri.tex` (`arXiv:2509.16872v2`):
* Gordon--Wilkinson determinant criterion (§1.2 L264): `det_intervalVec_ne_zero_iff_isTree`,
  `det_petrieMatrix_ne_zero_iff_isTree`, `det_petrieMatrix_mem_neg_one_zero_one`.
* `\label{lemma:graph}` (§3 L713): `card_rootedOutOne_eq_one_of_isTree`,
  `card_rootedOutOne_eq_zero_or_two_pow`, `card_rootedOutOne_ne_zero_spec`,
  `card_goodOrientation_eq_one_of_isTree`, `card_goodOrientation_eq_zero_or_two_pow`,
  `card_goodOrientation_ne_zero_spec` (continued in `PetrieGraphLemma.lean`).
* `\label{thm:PetWeightInvo}` (§3): `det_intervalVec_eq_weight_of_subsingleton`,
  `det_petrieMatrix_eq_weight_of_subsingleton`, `GoodOrientation.reverseCycle`,
  `GoodOrientation.reverseCycle_reverseCycle`, `GoodOrientation.reverseCycle_ne`,
  `GoodOrientation.weight_reverseCycle`.
* `\label{thm:detPet_goodOrientation}` (§1.3): `det_intervalVec_eq_sum_goodOrientation`,
  `det_petrieMatrix_eq_sum_goodOrientation`.
-/

public section

namespace Papers.arxiv_2509_16872

open Finset
open scoped Graph

section IntervalVectors
/-! ### Interval Row Vectors and Petrie Matrices -/

/-- The signed interval vector `v[a, b] : Fin n → ℤ` (`1` on `[a, b)`, `-1` on `[b, a)`). -/
def intervalVec {n : ℕ} (a b : Fin (n + 1)) : Fin n → ℤ := fun j : Fin n ↦
  if (a : ℕ) ≤ (j : ℕ) ∧ (j : ℕ) < (b : ℕ) then 1
  else if (b : ℕ) ≤ (j : ℕ) ∧ (j : ℕ) < (a : ℕ) then -1 else 0

/-- Definitional unfolding of `intervalVec`. -/
theorem intervalVec_def {n : ℕ} (a b : Fin (n + 1)) :
    intervalVec a b = fun (j : Fin n) ↦
      if (a : ℕ) ≤ (j : ℕ) ∧ (j : ℕ) < (b : ℕ) then 1
      else if (b : ℕ) ≤ (j : ℕ) ∧ (j : ℕ) < (a : ℕ) then -1 else 0 := by ext j; rw [intervalVec]

private def stepVec {n : ℕ} (a : Fin (n + 1)) : Fin n → ℤ :=
  fun j ↦ if (a : ℕ) ≤ (j : ℕ) then 1 else 0

private theorem intervalVec_eq_stepVec_sub {n : ℕ} (a b : Fin (n + 1)) :
    intervalVec a b = stepVec a - stepVec b := by
  ext j; simp only [intervalVec_def, stepVec, Pi.sub_apply]; split_ifs <;> omega

/-- An interval vector with equal endpoints is identically zero. -/
@[simp, grind =] theorem intervalVec_self {n : ℕ} (a : Fin (n + 1)) : intervalVec a a = 0 := by
  simp [intervalVec_eq_stepVec_sub]

/-- Swapping the endpoints of an interval vector negates the vector. -/
theorem intervalVec_swap {n : ℕ} (a b : Fin (n + 1)) : intervalVec b a = -intervalVec a b := by
  simp [intervalVec_eq_stepVec_sub, neg_sub]

/-- Evaluation of `intervalVec a b` when `a ≤ b`. -/
theorem intervalVec_of_le {n : ℕ} {a b : Fin (n + 1)} (hab : a ≤ b) (j : Fin n) :
    intervalVec a b j = if (a : ℕ) ≤ (j : ℕ) ∧ (j : ℕ) < (b : ℕ) then 1 else 0 := by
  rw [intervalVec_eq_stepVec_sub, Pi.sub_apply]; dsimp only [stepVec]
  split_ifs <;> first | rfl | omega

/-- Path-independence identity: `v[a, b] + v[b, c] = v[a, c]` for all `a, b, c : Fin (n + 1)`. -/
theorem intervalVec_add_intervalVec {n : ℕ} (a b c : Fin (n + 1)) :
    intervalVec a b + intervalVec b c = intervalVec a c := by
  simp [intervalVec_eq_stepVec_sub, sub_add_sub_cancel]

/-- A vector `v : Fin n → ℤ` is a Petrie row if it equals `intervalVec a b` for some `a ≤ b`. -/
def IsPetrieRow {n : ℕ} (v : Fin n → ℤ) : Prop := ∃ a b : Fin (n + 1), a ≤ b ∧ v = intervalVec a b

/-- Unfolding characterization of `IsPetrieRow`. -/
theorem isPetrieRow_iff {n : ℕ} (v : Fin n → ℤ) :
    IsPetrieRow v ↔ ∃ a b : Fin (n + 1), a ≤ b ∧ v = intervalVec a b := Iff.rfl

/-- A matrix `P : Matrix (Fin m) (Fin n) ℤ` is a Petrie matrix if every row is a Petrie row. -/
def IsPetrieMatrix {m n : ℕ} (P : Matrix (Fin m) (Fin n) ℤ) : Prop := ∀ i : Fin m, IsPetrieRow (P i)

/-- Unfolding characterization of `IsPetrieMatrix`. -/
theorem isPetrieMatrix_iff {m n : ℕ} (P : Matrix (Fin m) (Fin n) ℤ) :
    IsPetrieMatrix P ↔ ∀ i : Fin m, IsPetrieRow (P i) := Iff.rfl

/-- A `{0, 1}`-matrix is totally Petrie if every `0` forces a `0` NE or SW quadrant. -/
def IsTotallyPetrie {m n : ℕ} (P : Matrix (Fin m) (Fin n) ℤ) : Prop :=
  (∀ i j, P i j = 0 ∨ P i j = 1) ∧ ∀ i j, P i j = 0 →
    (∀ i' ≤ i, ∀ j' ≥ j, P i' j' = 0) ∨ (∀ i' ≥ i, ∀ j' ≤ j, P i' j' = 0)

/-- Unfolding characterization of `IsTotallyPetrie`. -/
theorem isTotallyPetrie_iff {m n : ℕ} (P : Matrix (Fin m) (Fin n) ℤ) :
    IsTotallyPetrie P ↔ (∀ i j, P i j = 0 ∨ P i j = 1) ∧ ∀ i j, P i j = 0 →
      (∀ i' ≤ i, ∀ j' ≥ j, P i' j' = 0) ∨ (∀ i' ≥ i, ∀ j' ≤ j, P i' j' = 0) := Iff.rfl

/-- Every totally Petrie matrix is a Petrie matrix. -/
theorem IsTotallyPetrie.isPetrieMatrix {m n : ℕ} {P : Matrix (Fin m) (Fin n) ℤ}
    (hP : IsTotallyPetrie P) : IsPetrieMatrix P := by
  intro i; let S : Finset (Fin n) := univ.filter fun j ↦ P i j = 1
  by_cases hS : S.Nonempty
  · have hle : (S.min' hS).castSucc ≤ (S.max' hS).succ :=
      Nat.le_succ_of_le (S.min'_le _ (S.max'_mem hS))
    refine ⟨(S.min' hS).castSucc, (S.max' hS).succ, hle, funext fun j ↦ ?_⟩
    rw [intervalVec_of_le hle]; split_ifs with hj
    · exact (hP.1 i j).elim (fun h0 ↦ by
        rcases hP.2 i j h0 with hNE | hSW
        · have := (mem_filter.mp (S.max'_mem hS)).2
          have := hNE i le_rfl (S.max' hS) (Nat.lt_succ_iff.mp hj.2); omega
        · have := (mem_filter.mp (S.min'_mem hS)).2
          have := hSW i le_rfl (S.min' hS) hj.1; omega) id
    · exact (hP.1 i j).elim id fun h1 ↦ (hj ⟨S.min'_le j (mem_filter.mpr ⟨mem_univ j, h1⟩),
        Nat.lt_succ_of_le (S.le_max' j (mem_filter.mpr ⟨mem_univ j, h1⟩))⟩).elim
  · refine ⟨0, 0, le_rfl, funext fun j ↦ ?_⟩; rw [intervalVec_self, Pi.zero_apply]
    exact (hP.1 i j).elim id fun h1 ↦ (hS ⟨j, mem_filter.mpr ⟨mem_univ j, h1⟩⟩).elim

end IntervalVectors

section PetrieGraph
/-! ### Petrie Multigraphs and Canonical Endpoints -/

/-- The multigraph on `Fin (n + 1)` with edges `Fin m` joining `(ep e).1` and `(ep e).2`. -/
def petrieGraphOfEndpoints {m n : ℕ} (ep : Fin m → Fin (n + 1) × Fin (n + 1)) :
    Graph (Fin (n + 1)) (Fin m) where
  vertexSet := Set.univ
  edgeSet := Set.univ
  IsLink e x y := (x = (ep e).1 ∧ y = (ep e).2) ∨ (x = (ep e).2 ∧ y = (ep e).1)
  isLink_symm _ _ := { symm := by rintro x y (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp }
  eq_or_eq_of_isLink_of_isLink := by
    rintro e x y v w (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp
  edge_mem_iff_exists_isLink e := ⟨fun _ ↦ ⟨(ep e).1, (ep e).2, Or.inl ⟨rfl, rfl⟩⟩,
    fun _ ↦ Set.mem_univ e⟩
  left_mem_of_isLink _ _ _ _ := Set.mem_univ _

/-- The vertex set of `petrieGraphOfEndpoints ep` is `Set.univ`. -/
@[simp, grind =] theorem vertexSet_petrieGraphOfEndpoints {m n : ℕ}
    (ep : Fin m → Fin (n + 1) × Fin (n + 1)) :
    V(petrieGraphOfEndpoints ep) = Set.univ := by rw [petrieGraphOfEndpoints]

/-- The edge set of `petrieGraphOfEndpoints ep` is `Set.univ`. -/
@[simp, grind =] theorem edgeSet_petrieGraphOfEndpoints {m n : ℕ}
    (ep : Fin m → Fin (n + 1) × Fin (n + 1)) :
    E(petrieGraphOfEndpoints ep) = Set.univ := by rw [petrieGraphOfEndpoints]

/-- Link characterization for `petrieGraphOfEndpoints ep`. -/
@[simp, grind =] theorem isLink_petrieGraphOfEndpoints_iff {m n : ℕ}
    (ep : Fin m → Fin (n + 1) × Fin (n + 1)) (e : Fin m) (x y : Fin (n + 1)) :
    (petrieGraphOfEndpoints ep).IsLink e x y ↔
      (x = (ep e).1 ∧ y = (ep e).2) ∨ (x = (ep e).2 ∧ y = (ep e).1) := by
  rw [petrieGraphOfEndpoints]

/-- Canonical endpoints `(min, max + 1)` over `{j | P i j ≠ 0}`, or `(0, 0)` if row `i` is `0`. -/
def petrieMatrixEndpoints {m n : ℕ} (P : Matrix (Fin m) (Fin n) ℤ) (i : Fin m) :
    Fin (n + 1) × Fin (n + 1) :=
  let S : Finset (Fin n) := univ.filter fun j ↦ P i j ≠ 0
  if hS : S.Nonempty then ((S.min' hS).castSucc, (S.max' hS).succ) else (0, 0)

/-- Definitional unfolding of `petrieMatrixEndpoints`. -/
theorem petrieMatrixEndpoints_def {m n : ℕ} (P : Matrix (Fin m) (Fin n) ℤ) (i : Fin m) :
    petrieMatrixEndpoints P i =
      let S : Finset (Fin n) := univ.filter fun j ↦ P i j ≠ 0
      if hS : S.Nonempty then ((S.min' hS).castSucc, (S.max' hS).succ) else (0, 0) := (rfl)

/-- The first canonical endpoint is always at most the second. -/
theorem petrieMatrixEndpoints_fst_le_snd {m n : ℕ} (P : Matrix (Fin m) (Fin n) ℤ) (i : Fin m) :
    (petrieMatrixEndpoints P i).1 ≤ (petrieMatrixEndpoints P i).2 := by
  rw [petrieMatrixEndpoints]; split_ifs with hS
  · exact Nat.le_succ_of_le (min'_le _ _ (max'_mem _ hS))
  · exact le_rfl

/-- If `P i = intervalVec a b` with `a < b`, then `petrieMatrixEndpoints P i = (a, b)`. -/
theorem petrieMatrixEndpoints_eq_of_lt {m n : ℕ} (P : Matrix (Fin m) (Fin n) ℤ) (i : Fin m)
    {a b : Fin (n + 1)} (hab : a < b) (hrow : P i = intervalVec a b) :
    petrieMatrixEndpoints P i = (a, b) := by
  rw [petrieMatrixEndpoints]
  let j₀ : Fin n := ⟨a, lt_of_lt_of_le hab (Nat.lt_succ_iff.mp b.isLt)⟩
  let j₁ : Fin n :=
    ⟨(b : ℕ) - 1, by have : 0 < (b : ℕ) := lt_of_le_of_lt (Nat.zero_le _) hab; omega⟩
  have hmem : ∀ j : Fin n, P i j ≠ 0 ↔ (a : ℕ) ≤ (j : ℕ) ∧ (j : ℕ) < (b : ℕ) := fun j ↦ by
    rw [hrow, intervalVec_of_le hab.le]; split_ifs <;> simp_all
  have hj₀ : j₀ ∈ univ.filter fun j ↦ P i j ≠ 0 :=
    mem_filter.mpr ⟨mem_univ _, (hmem j₀).mpr (by dsimp [j₀]; omega)⟩
  have hj₁ : j₁ ∈ univ.filter fun j ↦ P i j ≠ 0 :=
    mem_filter.mpr ⟨mem_univ _, (hmem j₁).mpr (by dsimp [j₁]; omega)⟩
  split_ifs with hS
  · have hmin : (univ.filter fun j ↦ P i j ≠ 0).min' hS = j₀ := le_antisymm (min'_le _ _ hj₀)
      (le_min' _ _ _ fun j hj ↦ ((hmem j).mp (mem_filter.mp hj).2).1)
    have hmax : (univ.filter fun j ↦ P i j ≠ 0).max' hS = j₁ := le_antisymm
      (max'_le _ _ _ fun j hj ↦ Nat.le_pred_of_lt ((hmem j).mp (mem_filter.mp hj).2).2)
      (le_max' _ _ hj₁)
    rw [hmin, hmax]; ext <;> simp [j₀, j₁]; omega
  · exact (hS ⟨j₀, hj₀⟩).elim

/-- If row `i` of `P` vanishes, `petrieMatrixEndpoints P i = (0, 0)`. -/
theorem petrieMatrixEndpoints_eq_zero_of_eq {m n : ℕ} (P : Matrix (Fin m) (Fin n) ℤ) (i : Fin m)
    (hrow : P i = 0) : petrieMatrixEndpoints P i = (0, 0) := by
  rw [petrieMatrixEndpoints]; split_ifs with hS; exacts [absurd hS.choose_spec (by simp [hrow]),
    rfl]

/-- Canonical endpoints reproduce `P i` whenever `P i = intervalVec a b` with `a ≤ b`. -/
theorem intervalVec_petrieMatrixEndpoints_of_le {m n : ℕ} (P : Matrix (Fin m) (Fin n) ℤ)
    (i : Fin m) {a b : Fin (n + 1)} (hab : a ≤ b) (hrow : P i = intervalVec a b) :
    intervalVec (petrieMatrixEndpoints P i).1 (petrieMatrixEndpoints P i).2 = P i := by
  rcases hab.eq_or_lt with rfl | hlt
  · rw [intervalVec_self] at hrow
    rw [petrieMatrixEndpoints_eq_zero_of_eq P i hrow, hrow, intervalVec_self]
  · rw [petrieMatrixEndpoints_eq_of_lt P i hlt hrow, hrow]

/-- On a Petrie matrix, canonical endpoints reproduce every row vector. -/
theorem IsPetrieMatrix.intervalVec_petrieMatrixEndpoints {m n : ℕ}
    {P : Matrix (Fin m) (Fin n) ℤ} (hP : IsPetrieMatrix P) (i : Fin m) :
    intervalVec (petrieMatrixEndpoints P i).1 (petrieMatrixEndpoints P i).2 = P i :=
  let ⟨_, _, hab, hrow⟩ := hP i; intervalVec_petrieMatrixEndpoints_of_le P i hab hrow

/-- The Petrie multigraph associated to a matrix `P : Matrix (Fin m) (Fin n) ℤ`. -/
def petrieGraph {m n : ℕ} (P : Matrix (Fin m) (Fin n) ℤ) : Graph (Fin (n + 1)) (Fin m) :=
  petrieGraphOfEndpoints (petrieMatrixEndpoints P)

/-- Unfolding characterization of `petrieGraph`. -/
theorem petrieGraph_def {m n : ℕ} (P : Matrix (Fin m) (Fin n) ℤ) :
    petrieGraph P = petrieGraphOfEndpoints (petrieMatrixEndpoints P) := by rw [petrieGraph]

/-- Uniqueness of loopless ordered endpoint presentations realizing `P`. -/
theorem petrieMatrixEndpoints_eq_of_loopless {m n : ℕ} {P : Matrix (Fin m) (Fin n) ℤ}
    {ep : Fin m → Fin (n + 1) × Fin (n + 1)} (hle : ∀ i, (ep i).1 ≤ (ep i).2)
    (hrow : ∀ i, P i = intervalVec (ep i).1 (ep i).2)
    (hloop : (petrieGraphOfEndpoints ep).Loopless ∨ (petrieGraph P).Loopless) :
    ep = petrieMatrixEndpoints P := by
  funext i; rcases (hle i).eq_or_lt with heq | hlt
  · exfalso; rcases hloop with h1 | h2
    · exact h1.not_isLoopAt i (ep i).1
        (by rw [← Graph.isLink_self_iff, isLink_petrieGraphOfEndpoints_iff]; simp [heq])
    · have hpe := petrieMatrixEndpoints_eq_zero_of_eq P i (by rw [hrow i, heq, intervalVec_self])
      exact h2.not_isLoopAt i 0 (by
        rw [← Graph.isLink_self_iff, petrieGraph_def, isLink_petrieGraphOfEndpoints_iff, hpe]; simp)
  · exact (petrieMatrixEndpoints_eq_of_lt P i hlt (hrow i)).symm

/-- Graph-level uniqueness corresponding to `petrieMatrixEndpoints_eq_of_loopless`. -/
theorem petrieGraphOfEndpoints_eq_petrieGraph_of_loopless {m n : ℕ}
    {P : Matrix (Fin m) (Fin n) ℤ} {ep : Fin m → Fin (n + 1) × Fin (n + 1)}
    (hle : ∀ i, (ep i).1 ≤ (ep i).2) (hrow : ∀ i, P i = intervalVec (ep i).1 (ep i).2)
    (hloop : (petrieGraphOfEndpoints ep).Loopless ∨ (petrieGraph P).Loopless) :
    petrieGraphOfEndpoints ep = petrieGraph P := by
  rw [petrieGraph_def, petrieMatrixEndpoints_eq_of_loopless hle hrow hloop]

end PetrieGraph

section GoodOrientations
/-! ### Good Orientations, Weights, and Determinant Sum Formula -/

/-- The tail vertex of an endpoint pair `p` under orientation bit `b`. -/
def orientTail {α : Type*} (p : α × α) (b : Bool) : α := if b then p.2 else p.1

/-- The head vertex of an endpoint pair `p` under orientation bit `b`. -/
def orientHead {α : Type*} (p : α × α) (b : Bool) : α := if b then p.1 else p.2

/-- Evaluating `orientTail` at `false`. -/
@[simp, grind =] theorem orientTail_false {α : Type*} (p : α × α) :
    orientTail p false = p.1 := by rw [orientTail]; simp

/-- Evaluating `orientTail` at `true`. -/
@[simp, grind =] theorem orientTail_true {α : Type*} (p : α × α) :
    orientTail p true = p.2 := by rw [orientTail]; simp

/-- Evaluating `orientHead` at `false`. -/
@[simp, grind =] theorem orientHead_false {α : Type*} (p : α × α) :
    orientHead p false = p.2 := by rw [orientHead]; simp

/-- Evaluating `orientHead` at `true`. -/
@[simp, grind =] theorem orientHead_true {α : Type*} (p : α × α) :
    orientHead p true = p.1 := by rw [orientHead]; simp

/-- An orientation `σ : Fin n → Bool` is good if its tails avoid `Fin.last n` and are distinct. -/
def IsGoodOrientation {n : ℕ} (ep : Fin n → Fin (n + 1) × Fin (n + 1)) (σ : Fin n → Bool) :
    Prop :=
  (∀ i : Fin n, orientTail (ep i) (σ i) ≠ Fin.last n) ∧
    Function.Injective (fun i : Fin n ↦ orientTail (ep i) (σ i))

/-- Unfolding characterization of `IsGoodOrientation`. -/
theorem isGoodOrientation_iff {n : ℕ} (ep : Fin n → Fin (n + 1) × Fin (n + 1)) (σ : Fin n → Bool) :
    IsGoodOrientation ep σ ↔
      (∀ i : Fin n, orientTail (ep i) (σ i) ≠ Fin.last n) ∧
        Function.Injective (fun i : Fin n ↦ orientTail (ep i) (σ i)) := Iff.rfl

/-- Equivalence between `IsGoodOrientation` and admitting a permutation matching the tails. -/
theorem isGoodOrientation_iff_exists_perm {n : ℕ} (ep : Fin n → Fin (n + 1) × Fin (n + 1))
    (σ : Fin n → Bool) :
    IsGoodOrientation ep σ ↔
      ∃ τ : Equiv.Perm (Fin n), ∀ i : Fin n, orientTail (ep i) (σ i) = Fin.castSucc (τ i) := by
  rw [IsGoodOrientation]; constructor
  · rintro ⟨hne, hinj⟩
    let f : Fin n → Fin n := fun i ↦
      ⟨(orientTail (ep i) (σ i)).val,
        Nat.lt_of_le_of_ne (Fin.is_le _) fun heq ↦ hne i (Fin.ext heq)⟩
    exact ⟨Equiv.ofBijective f ((Finite.injective_iff_bijective).mp fun i j hij ↦
      hinj (Fin.ext (by simpa [f] using congrArg Fin.val hij))), fun _ ↦ Fin.ext rfl⟩
  · rintro ⟨τ, hτ⟩; refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩
    · rw [hτ i]; exact Fin.castSucc_ne_last (τ i)
    · dsimp only at hij; rw [hτ i, hτ j] at hij; exact τ.injective (Fin.castSucc_injective _ hij)

/-- The finite subtype of good orientations associated to endpoint pairs `ep`. -/
abbrev GoodOrientation {n : ℕ} (ep : Fin n → Fin (n + 1) × Fin (n + 1)) : Type :=
  {σ : Fin n → Bool // IsGoodOrientation ep σ}

/-- Canonical `Fintype` instance on `GoodOrientation ep`. -/
noncomputable scoped instance instFintypeGoodOrientation {n : ℕ}
    (ep : Fin n → Fin (n + 1) × Fin (n + 1)) : Fintype (GoodOrientation ep) := Fintype.ofFinite _

namespace GoodOrientation

/-- The number of reversed edges (`σ.1 i = true`) in a good orientation. -/
def size {n : ℕ} {ep : Fin n → Fin (n + 1) × Fin (n + 1)} (σ : GoodOrientation ep) : ℕ :=
  #(univ.filter fun i : Fin n ↦ σ.1 i = true)

/-- Definitional formula for `GoodOrientation.size`. -/
theorem size_def {n : ℕ} {ep : Fin n → Fin (n + 1) × Fin (n + 1)} (σ : GoodOrientation ep) :
    σ.size = #(univ.filter fun i : Fin n ↦ σ.1 i = true) := (rfl)

/-- The permutation of `Fin n` induced by the tail sequence of a good orientation. -/
noncomputable def perm {n : ℕ} {ep : Fin n → Fin (n + 1) × Fin (n + 1)}
    (σ : GoodOrientation ep) : Equiv.Perm (Fin n) :=
  let f : Fin n → Fin n := fun i ↦
    ⟨(orientTail (ep i) (σ.1 i)).val,
      Nat.lt_of_le_of_ne (Fin.is_le _) fun heq ↦ σ.2.1 i (Fin.ext heq)⟩
  Equiv.ofBijective f ((Finite.injective_iff_bijective).mp fun i j hij ↦
    σ.2.2 (Fin.ext (by simpa [f] using congrArg Fin.val hij)))

/-- Coercing `σ.perm i` to `ℕ` equals the tail vertex index. -/
@[simp, grind =] theorem coe_perm_apply {n : ℕ} {ep : Fin n → Fin (n + 1) × Fin (n + 1)}
    (σ : GoodOrientation ep) (i : Fin n) :
    (σ.perm i : ℕ) = (orientTail (ep i) (σ.1 i)).val := by rw [perm]; rfl

/-- Embedding `σ.perm i` via `Fin.castSucc` recovers `orientTail (ep i) (σ.1 i)`. -/
theorem castSucc_perm_apply {n : ℕ} {ep : Fin n → Fin (n + 1) × Fin (n + 1)}
    (σ : GoodOrientation ep) (i : Fin n) :
    Fin.castSucc (σ.perm i) = orientTail (ep i) (σ.1 i) := Fin.ext (σ.coe_perm_apply i)

/-- The inversion count of the tail sequence of a good orientation. -/
noncomputable def invCount {n : ℕ} {ep : Fin n → Fin (n + 1) × Fin (n + 1)}
    (σ : GoodOrientation ep) : ℕ :=
  #(univ.inversions (fun i : Fin n ↦ orientTail (ep i) (σ.1 i)))

/-- Definitional formula for `GoodOrientation.invCount`. -/
theorem invCount_def {n : ℕ} {ep : Fin n → Fin (n + 1) × Fin (n + 1)} (σ : GoodOrientation ep) :
    σ.invCount = #(univ.inversions (fun i : Fin n ↦ orientTail (ep i) (σ.1 i))) := (rfl)

/-- `σ.invCount` equals the inversion count of `σ.perm`. -/
theorem invCount_eq_inversions_perm {n : ℕ} {ep : Fin n → Fin (n + 1) × Fin (n + 1)}
    (σ : GoodOrientation ep) : σ.invCount = #(univ.inversions σ.perm) := by
  rw [invCount]; congr 1; ext ⟨i, j⟩
  simp only [mem_inversions, mem_univ, true_and, ← σ.castSucc_perm_apply,
    Fin.castSucc_lt_castSucc_iff]

/-- The inversion parity `(-1) ^ σ.invCount` equals `Equiv.Perm.sign σ.perm`. -/
theorem neg_one_pow_invCount_eq_sign {n : ℕ} {ep : Fin n → Fin (n + 1) × Fin (n + 1)}
    (σ : GoodOrientation ep) : (-1 : ℤ) ^ σ.invCount = (Equiv.Perm.sign σ.perm : ℤ) := by
  rw [σ.invCount_eq_inversions_perm]
  simpa using
    (congrArg (fun u : ℤˣ ↦ (u : ℤ)) (TauCeti.sign_eq_neg_one_pow_card_inversion σ.perm)).symm

/-- The signed weight `(-1) ^ (σ.size + σ.invCount)` of a good orientation. -/
noncomputable def weight {n : ℕ} {ep : Fin n → Fin (n + 1) × Fin (n + 1)}
    (σ : GoodOrientation ep) : ℤ := (-1 : ℤ) ^ (σ.size + σ.invCount)

/-- Definitional formula for `GoodOrientation.weight`. -/
theorem weight_def {n : ℕ} {ep : Fin n → Fin (n + 1) × Fin (n + 1)} (σ : GoodOrientation ep) :
    σ.weight = (-1 : ℤ) ^ (σ.size + σ.invCount) := (rfl)

end GoodOrientation

private theorem stepVec_last {n : ℕ} : stepVec (Fin.last n) = 0 := by ext j; simp [stepVec]

private theorem det_stepVec_upper {n : ℕ} :
    (Matrix.of (fun k j : Fin n ↦ stepVec k.castSucc j)).det = 1 := by
  have htri : (Matrix.of (fun k j : Fin n ↦ stepVec k.castSucc j)).IsUpperTriangular :=
    fun k j hjk ↦ by
      simp only [stepVec, Matrix.of_apply, ite_eq_right_iff]
      exact fun hle ↦ (not_le_of_gt (Fin.lt_def.mp hjk) hle).elim
  rw [Matrix.det_of_isUpperTriangular htri]; exact prod_eq_one fun i _ ↦ by simp [stepVec]

/-- Weighted-sum determinant formula: `det(v[a_i, b_i]) = ∑ σ : GoodOrientation ep, σ.weight`. -/
theorem det_intervalVec_eq_sum_goodOrientation {n : ℕ}
    (ep : Fin n → Fin (n + 1) × Fin (n + 1)) :
    (Matrix.of fun i j ↦ intervalVec (ep i).1 (ep i).2 j).det =
      ∑ σ : GoodOrientation ep, σ.weight := by
  classical
  have hrow : Matrix.of (fun i j ↦ intervalVec (ep i).1 (ep i).2 j) =
      fun i ↦ ∑ b : Bool, (if b then (-1 : ℤ) else 1) • stepVec (orientTail (ep i) b) := by
    ext i j; simp [intervalVec_eq_stepVec_sub, add_comm, sub_eq_add_neg]
  rw [hrow]
  change (Matrix.detRowAlternating : (Fin n → ℤ) [⋀^Fin n]→ₗ[ℤ] ℤ).toMultilinearMap
      (fun i ↦ ∑ b : Bool, (if b then (-1 : ℤ) else 1) • stepVec (orientTail (ep i) b)) = _
  rw [MultilinearMap.map_sum]
  have hterm : ∀ σ : Fin n → Bool,
      (Matrix.detRowAlternating : (Fin n → ℤ) [⋀^Fin n]→ₗ[ℤ] ℤ).toMultilinearMap
        (fun i ↦ (if σ i then (-1 : ℤ) else 1) • stepVec (orientTail (ep i) (σ i))) =
      if h : IsGoodOrientation ep σ then GoodOrientation.weight ⟨σ, h⟩ else 0 := by
    intro σ
    rw [MultilinearMap.map_smul_univ, smul_eq_mul]; simp only [RingHom.id_apply]
    rw [prod_ite, prod_const, prod_const_one, mul_one]
    change _ * (Matrix.of fun i j ↦ stepVec (orientTail (ep i) (σ i)) j).det = _
    by_cases hσ : IsGoodOrientation ep σ
    · let σ' : GoodOrientation ep := ⟨σ, hσ⟩
      have hsub : Matrix.of (fun i j ↦ stepVec (orientTail (ep i) (σ i)) j) =
          (Matrix.of fun k j ↦ stepVec (Fin.castSucc k) j).submatrix σ'.perm id := by
        ext i j; exact congrArg (fun x ↦ stepVec x j) (σ'.castSucc_perm_apply i).symm
      rw [hsub, Matrix.det_permute, det_stepVec_upper, mul_one, ← σ'.neg_one_pow_invCount_eq_sign]
      split_ifs; simp [σ', GoodOrientation.weight, GoodOrientation.size, pow_add]
    · have hzero : (Matrix.of fun i j ↦ stepVec (orientTail (ep i) (σ i)) j).det = 0 := by
        rw [IsGoodOrientation] at hσ; simp only [not_and] at hσ
        by_cases hlast : ∀ i : Fin n, orientTail (ep i) (σ i) ≠ Fin.last n
        · have hinj := hσ hlast; rw [Function.Injective] at hinj; push Not at hinj
          obtain ⟨i, j, hij_eq, hij_ne⟩ := hinj
          exact Matrix.det_zero_of_row_eq hij_ne (funext fun k ↦ by simp [hij_eq])
        · push Not at hlast; obtain ⟨i, hi⟩ := hlast
          exact Matrix.det_eq_zero_of_row_eq_zero i fun k ↦ by simp [hi, stepVec_last]
      rw [hzero, mul_zero]; split_ifs; rfl
  simp_rw [hterm]; refine Eq.trans ?_ (add_zero _)
  rw [← Fintype.sum_subtype_add_sum_subtype (IsGoodOrientation ep) _,
    Subsingleton.elim (Subtype.fintype (IsGoodOrientation ep)) (instFintypeGoodOrientation ep)]
  congr 1; · exact Fintype.sum_congr _ _ fun σ ↦ by split_ifs with h; exacts [rfl, (h σ.2).elim]
  · exact Fintype.sum_eq_zero _ fun σ ↦ by split_ifs with h; exacts [(σ.2 h).elim, rfl]

/-- Unconditional weighted-sum determinant formula for any Petrie matrix `P`. -/
theorem det_petrieMatrix_eq_sum_goodOrientation {n : ℕ} {P : Matrix (Fin n) (Fin n) ℤ}
    (hP : IsPetrieMatrix P) :
    P.det = ∑ σ : GoodOrientation (petrieMatrixEndpoints P), σ.weight := by
  have hM : P = Matrix.of fun i j ↦
      intervalVec (petrieMatrixEndpoints P i).1 (petrieMatrixEndpoints P i).2 j := by
    ext i j; exact (hP.intervalVec_petrieMatrixEndpoints i ▸ rfl)
  conv_lhs => rw [hM]; exact det_intervalVec_eq_sum_goodOrientation (petrieMatrixEndpoints P)

/-- When `GoodOrientation ep` is a subsingleton and inhabited by `σ`, `det = σ.weight`. -/
theorem det_intervalVec_eq_weight_of_subsingleton {n : ℕ}
    (ep : Fin n → Fin (n + 1) × Fin (n + 1)) [Subsingleton (GoodOrientation ep)]
    (σ : GoodOrientation ep) :
    (Matrix.of fun i j ↦ intervalVec (ep i).1 (ep i).2 j).det = σ.weight := by
  rw [det_intervalVec_eq_sum_goodOrientation, Fintype.sum_subsingleton _ σ]

/-- Petrie-matrix form of `det_intervalVec_eq_weight_of_subsingleton`. -/
theorem det_petrieMatrix_eq_weight_of_subsingleton {n : ℕ} {P : Matrix (Fin n) (Fin n) ℤ}
    (hP : IsPetrieMatrix P) [Subsingleton (GoodOrientation (petrieMatrixEndpoints P))]
    (σ : GoodOrientation (petrieMatrixEndpoints P)) : P.det = σ.weight := by
  rw [det_petrieMatrix_eq_sum_goodOrientation hP, Fintype.sum_subsingleton _ σ]

end GoodOrientations

section GraphLemma
/-! ### Rooted Outdegree-1 Orientations of Multigraphs -/

/-- The chosen tail vertex (in ambient `α`) of edge `e : E(G)` under `ref` and sign `σ`. -/
def signedTail {α β : Type*} {G : Graph α β} (ref : G.Orientation) (σ : E(G) → Bool)
    (e : E(G)) : α := if σ e then (ref.head e).1 else (ref.tail e).1

/-- Definitional unfolding of `signedTail`. -/
theorem signedTail_def {α β : Type*} {G : Graph α β} (ref : G.Orientation) (σ : E(G) → Bool)
    (e : E(G)) : signedTail ref σ e = if σ e then (ref.head e).1 else (ref.tail e).1 := by
  rw [signedTail]

/-- `σ : E(G) → Bool` (relative to `ref`) is a good orientation rooted at `r : V(G)` if every
vertex `v ≠ r` has outdegree `1`. -/
def IsRootedOutOneOrientation {α β : Type*} {G : Graph α β} (ref : G.Orientation) (r : V(G))
    (σ : E(G) → Bool) : Prop :=
  ∀ v : V(G), v ≠ r → Nat.card {e : E(G) // signedTail ref σ e = v.1} = 1

/-- Unfolding characterization of `IsRootedOutOneOrientation`. -/
theorem isRootedOutOneOrientation_iff {α β : Type*} {G : Graph α β} (ref : G.Orientation)
    (r : V(G)) (σ : E(G) → Bool) : IsRootedOutOneOrientation ref r σ ↔
      ∀ v : V(G), v ≠ r → Nat.card {e : E(G) // signedTail ref σ e = v.1} = 1 := Iff.rfl

/-- Subtype of good orientations of `G` rooted at `r` relative to `ref`. -/
abbrev RootedOutOneOrientation {α β : Type*} {G : Graph α β} (ref : G.Orientation) (r : V(G)) :
    Type _ := {σ : E(G) → Bool // IsRootedOutOneOrientation ref r σ}

/-- `σ : E(G) → Bool` (relative to `ref`) is an all-outdegree-1 orientation if every vertex has
outdegree `1`. -/
def IsAllOutOneOrientation {α β : Type*} {G : Graph α β} (ref : G.Orientation)
    (σ : E(G) → Bool) : Prop := ∀ v : V(G), Nat.card {e : E(G) // signedTail ref σ e = v.1} = 1

/-- Unfolding characterization of `IsAllOutOneOrientation`. -/
theorem isAllOutOneOrientation_iff {α β : Type*} {G : Graph α β} (ref : G.Orientation)
    (σ : E(G) → Bool) : IsAllOutOneOrientation ref σ ↔
      ∀ v : V(G), Nat.card {e : E(G) // signedTail ref σ e = v.1} = 1 := Iff.rfl

/-- Subtype of all-outdegree-1 orientations of `G` relative to `ref`. -/
abbrev AllOutOneOrientation {α β : Type*} {G : Graph α β} (ref : G.Orientation) :
    Type _ := {σ : E(G) → Bool // IsAllOutOneOrientation ref σ}

/-- Restrict a reference orientation of `G` to a closed-endpoint subgraph `H ≤ G`. -/
def restrictOrientation {α β : Type*} {G H : Graph α β} (hle : H ≤ G)
    (ref : G.Orientation) (hclosed : ∀ e : E(H),
      (ref.tail ⟨e.1, hle.edgeSet_mono e.2⟩).1 ∈ V(H) ∧
      (ref.head ⟨e.1, hle.edgeSet_mono e.2⟩).1 ∈ V(H)) : H.Orientation where
  tail e := ⟨(ref.tail ⟨e.1, hle.edgeSet_mono e.2⟩).1, (hclosed e).1⟩
  head e := ⟨(ref.head ⟨e.1, hle.edgeSet_mono e.2⟩).1, (hclosed e).2⟩
  isLink e := (hle.isLink_iff e.2).mpr (ref.isLink ⟨e.1, hle.edgeSet_mono e.2⟩)

/-- Tail vertex of an edge under `restrictOrientation`. -/
@[simp] theorem restrictOrientation_tail {α β : Type*} {G H : Graph α β} (hle : H ≤ G)
    (ref : G.Orientation) (hclosed : ∀ e : E(H),
      (ref.tail ⟨e.1, hle.edgeSet_mono e.2⟩).1 ∈ V(H) ∧
      (ref.head ⟨e.1, hle.edgeSet_mono e.2⟩).1 ∈ V(H)) (e : E(H)) :
    ((restrictOrientation hle ref hclosed).tail e).1 =
      (ref.tail ⟨e.1, hle.edgeSet_mono e.2⟩).1 := by rw [restrictOrientation]

/-- Head vertex of an edge under `restrictOrientation`. -/
@[simp] theorem restrictOrientation_head {α β : Type*} {G H : Graph α β} (hle : H ≤ G)
    (ref : G.Orientation) (hclosed : ∀ e : E(H),
      (ref.tail ⟨e.1, hle.edgeSet_mono e.2⟩).1 ∈ V(H) ∧
      (ref.head ⟨e.1, hle.edgeSet_mono e.2⟩).1 ∈ V(H)) (e : E(H)) :
    ((restrictOrientation hle ref hclosed).head e).1 =
      (ref.head ⟨e.1, hle.edgeSet_mono e.2⟩).1 := by rw [restrictOrientation]

private theorem card_eq_sum_card_fiber {ι κ : Type*} [Fintype ι] [Fintype κ] (f : ι → κ) :
    Fintype.card ι = ∑ y : κ, Nat.card {x : ι // f x = y} := by
  classical
  rw [← Fintype.card_congr (Equiv.sigmaFiberEquiv f), Fintype.card_sigma]
  exact sum_congr rfl fun _ _ ↦ Nat.card_eq_fintype_card.symm

/-- On finite types with `|ι| + 1 = |κ|`, a map whose non-`r` fibers all have size `1` has empty
fiber over `r`. -/
theorem fiber_isEmpty_of_card_add_one {ι κ : Type*} [Fintype ι] [Fintype κ]
    (f : ι → κ) (r : κ) (hcard : Fintype.card ι + 1 = Fintype.card κ)
    (h1 : ∀ y, y ≠ r → Nat.card {x : ι // f x = y} = 1) : IsEmpty {x : ι // f x = r} := by
  classical
  have hr0 : Nat.card {x : ι // f x = r} = 0 := by
    have hsum := card_eq_sum_card_fiber f
    have hpos : 0 < Fintype.card κ := Fintype.card_pos_iff.mpr ⟨r⟩
    rw [← add_sum_erase _ _ (mem_univ r), sum_congr rfl fun y hy ↦ h1 y (ne_of_mem_erase hy),
      sum_const, smul_eq_mul, mul_one, card_erase_of_mem (mem_univ r), card_univ] at hsum; omega
  exact (Nat.card_eq_zero.mp hr0).elim id fun hinf ↦ (hinf.false).elim

private theorem signedTail_inc {α β : Type*} {G : Graph α β} (ref : G.Orientation)
    (σ : E(G) → Bool) (e : E(G)) : G.Inc e.1 (signedTail ref σ e) := by
  rw [signedTail]; cases σ e <;> [exact ref.tail_inc e; exact ref.head_inc e]

private theorem card_fiber_val_eq {α β : Type*} {G : Graph α β} (ref : G.Orientation)
    (σ : E(G) → Bool) (hmem : ∀ e : E(G), signedTail ref σ e ∈ V(G)) (v : V(G)) :
    Nat.card {e : E(G) // (⟨signedTail ref σ e, hmem e⟩ : V(G)) = v} =
      Nat.card {e : E(G) // signedTail ref σ e = v.1} :=
  Nat.card_congr ⟨fun ⟨e, he⟩ ↦ ⟨e, congrArg Subtype.val he⟩, fun ⟨e, he⟩ ↦ ⟨e, Subtype.ext he⟩,
    fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Deleting a single edge `e₀` preserves fibers of `signedTail` away from `signedTail ref σ e₀`. -/
theorem card_fiber_sdiff_singleton {α β : Type*} {G H : Graph α β} (hle : H ≤ G)
    (ref : G.Orientation) (refH : H.Orientation) (hagree : ∀ e : E(H),
      (refH.tail e).1 = (ref.tail ⟨e.1, hle.edgeSet_mono e.2⟩).1 ∧
      (refH.head e).1 = (ref.head ⟨e.1, hle.edgeSet_mono e.2⟩).1)
    {e₀ : E(G)} (hcov : ∀ e : E(G), e ≠ e₀ → e.1 ∈ E(H))
    (σ : E(G) → Bool) (v : α) (hne : signedTail ref σ e₀ ≠ v) :
    Nat.card {e : E(G) // signedTail ref σ e = v} =
      Nat.card {e : E(H) // signedTail refH (fun f ↦ σ ⟨f.1, hle.edgeSet_mono f.2⟩) e = v} := by
  have htail : ∀ e : E(H), signedTail refH (fun f ↦ σ ⟨f.1, hle.edgeSet_mono f.2⟩) e =
      signedTail ref σ ⟨e.1, hle.edgeSet_mono e.2⟩ := fun e ↦ by
    rw [signedTail, signedTail]
    cases σ ⟨e.1, hle.edgeSet_mono e.2⟩ <;> [exact (hagree e).1; exact (hagree e).2]
  exact Nat.card_congr
    ⟨fun ⟨e, he⟩ ↦ ⟨⟨e.1, hcov e (fun h ↦ hne (h ▸ he))⟩, by rw [htail]; exact he⟩,
      fun ⟨e, he⟩ ↦ ⟨⟨e.1, hle.edgeSet_mono e.2⟩, by rw [← htail]; exact he⟩,
      fun _ ↦ Subtype.ext (Subtype.ext rfl), fun _ ↦ Subtype.ext (Subtype.ext rfl)⟩

private theorem card_rootedOutOne_tree_aux :
    ∀ (m : ℕ) {α β : Type*} {T : Graph α β} [Finite V(T)] [Finite E(T)]
      (ref : T.Orientation) (r : V(T)),
      T.IsTree → V(T).ncard = m → Nat.card (RootedOutOneOrientation ref r) = 1 := by
  intro m; induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro α β T _ _ ref r hT hm; classical
    rcases Nat.lt_trichotomy m 1 with hm0 | rfl | hm2
    · have hpos : 0 < V(T).ncard := (Set.ncard_pos (Set.toFinite V(T))).mpr hT.nonempty; omega
    · have hE0 : E(T).ncard = 0 := by have := hT.ncard_vertexSet_eq_ncard_edgeSet_add_one; omega
      have := Fintype.ofFinite E(T); have := Fintype.ofFinite V(T)
      have : IsEmpty E(T) := Fintype.card_eq_zero_iff.mp (by rw [Set.fintypeCard_eq_ncard, hE0])
      have : Subsingleton V(T) :=
        Fintype.card_le_one_iff_subsingleton.mp (by rw [Set.fintypeCard_eq_ncard, hm])
      exact Nat.card_eq_one_iff_exists.mpr
        ⟨⟨fun e ↦ (IsEmpty.false e).elim, fun v hv ↦ (hv (Subsingleton.elim v r)).elim⟩,
          fun _ ↦ Subtype.ext (funext fun e ↦ (IsEmpty.false e).elim)⟩
    · obtain ⟨u, w, huw, hu, hw⟩ := hT.exists_ne_isLeaf (by omega : 2 ≤ V(T).ncard)
      obtain ⟨ℓ, hℓleaf, hℓr⟩ : ∃ ℓ : V(T), T.IsLeaf ℓ.1 ∧ ℓ ≠ r := by
        by_cases hur : u = r.1
        · exact ⟨⟨w, hw.vertex_mem⟩, hw, fun h ↦ huw (hur ▸ (congrArg Subtype.val h).symm)⟩
        · exact ⟨⟨u, hu.vertex_mem⟩, hu, fun h ↦ hur (congrArg Subtype.val h)⟩
      obtain ⟨⟨e₀, he₀_inc, he₀_uniq⟩, hℓ_noloop⟩ :=
        Graph.isLeaf_iff_existsUnique_inc_and_not_isLoopAt.mp hℓleaf
      let e₀' : E(T) := ⟨e₀, he₀_inc.edge_mem⟩
      have hne_ends : ref.tail e₀' ≠ ref.head e₀' := fun heq ↦ hℓ_noloop e₀ <| by
        have hlk := ref.isLink e₀'; rw [heq] at hlk
        rcases he₀_inc.eq_or_eq_of_isLink hlk with h1 | h1 <;> rwa [← h1] at hlk
      obtain ⟨b₀, hb₀_eq, hb₀_uniq⟩ : ∃! b : Bool, signedTail ref (fun _ ↦ b) e₀' = ℓ.1 := by
        rcases he₀_inc.eq_or_eq_of_isLink (ref.isLink e₀') with h1 | h1
        · exact ⟨false, by simp [signedTail, h1], fun b hb ↦ by
            cases b <;> [rfl; exact (hne_ends (Subtype.ext (by simp_all [signedTail]))).elim]⟩
        · exact ⟨true, by simp [signedTail, h1], fun b hb ↦ by
            cases b <;> [exact (hne_ends (Subtype.ext (by simp_all [signedTail]))).elim; rfl]⟩
      have hnot_inc : ∀ e : E(T), e ≠ e₀' → ¬ T.Inc e.1 ℓ.1 :=
        fun e he hinc ↦ he (Subtype.ext (he₀_uniq e.1 hinc))
      let T' := T.deleteVerts {ℓ.1}
      have : Finite V(T') :=
        Set.Finite.to_subtype ((Set.toFinite V(T)).subset Graph.deleteVerts_le.vertexSet_mono)
      have : Finite E(T') :=
        Set.Finite.to_subtype ((Set.toFinite E(T)).subset Graph.deleteVerts_le.edgeSet_mono)
      have hr'mem : r.1 ∈ V(T') := by
        rw [Graph.vertexSet_deleteVerts]
        exact ⟨r.2, fun h ↦ hℓr (Subtype.ext (Set.mem_singleton_iff.mp h).symm)⟩
      have hT' : T'.IsTree := hT.isTree_deleteVerts_singleton_of_isLeaf hℓleaf
        ⟨r.1, by rwa [← Graph.vertexSet_deleteVerts T {ℓ.1}]⟩
      have hV'card : V(T').ncard = m - 1 := by
        rw [Graph.vertexSet_deleteVerts]
        have := Set.ncard_sdiff_singleton_add_one ℓ.2 (Set.toFinite V(T)); omega
      have hmem_T' : ∀ e : E(T), e ≠ e₀' → e.1 ∈ E(T') := fun e he ↦ by
        obtain ⟨x, y, hxy⟩ := Graph.exists_isLink_of_mem_edgeSet e.2; rw [Graph.edgeSet_deleteVerts]
        exact ⟨x, y, hxy, fun hx ↦ hnot_inc e he (Set.mem_singleton_iff.mp hx ▸ hxy.inc_left),
          fun hy ↦ hnot_inc e he (Set.mem_singleton_iff.mp hy ▸ hxy.inc_right)⟩
      have hne_T' : e₀'.1 ∉ E(T') := fun h ↦ by
        obtain ⟨x, y, hxy, hx, hy⟩ := Graph.edgeSet_deleteVerts T {ℓ.1} ▸ h
        rcases he₀_inc.eq_or_eq_of_isLink hxy with h1 | h1 <;> [exact hx h1.symm; exact hy h1.symm]
      let ref' : T'.Orientation := restrictOrientation Graph.deleteVerts_le ref fun e ↦
        ⟨by rw [Graph.vertexSet_deleteVerts]; exact ⟨(ref.tail _).2, fun h ↦ hnot_inc ⟨e.1, _⟩
            (fun h' ↦ hne_T' (h' ▸ e.2)) (Set.mem_singleton_iff.mp h ▸ ref.tail_inc _)⟩,
         by rw [Graph.vertexSet_deleteVerts]; exact ⟨(ref.head _).2, fun h ↦ hnot_inc ⟨e.1, _⟩
            (fun h' ↦ hne_T' (h' ▸ e.2)) (Set.mem_singleton_iff.mp h ▸ ref.head_inc _)⟩⟩
      let r' : V(T') := ⟨r.1, hr'mem⟩
      obtain ⟨σ', hσ'_uniq⟩ :=
        Nat.card_eq_one_iff_exists.mp (ih (m - 1) (by omega) ref' r' hT' hV'card)
      have hτ_b₀ : ∀ τ : RootedOutOneOrientation ref r, τ.1 e₀' = b₀ := fun τ ↦ by
        have h1 := τ.2 ℓ hℓr
        obtain ⟨e, he⟩ : Nonempty {e : E(T) // signedTail ref τ.1 e = ℓ.1} := by
          by_contra hemp; have := not_nonempty_iff.mp hemp; rw [Nat.card_of_isEmpty] at h1; omega
        have hee₀ : e = e₀' := by_contra fun hne ↦ hnot_inc e hne (he ▸ signedTail_inc ref τ.1 e)
        exact hb₀_uniq (τ.1 e₀') (by simpa [signedTail, ← hee₀] using he)
      have hfib_T' : ∀ (γ : E(T) → Bool), signedTail ref γ e₀' = ℓ.1 → ∀ v : V(T'),
          Nat.card {e : E(T) // signedTail ref γ e = v.1} = Nat.card {e : E(T') // signedTail ref'
            (fun f ↦ γ ⟨f.1, Graph.deleteVerts_le.edgeSet_mono f.2⟩) e = v.1} :=
        fun γ hγ v ↦ card_fiber_sdiff_singleton Graph.deleteVerts_le ref ref' (fun _ ↦ ⟨rfl, rfl⟩)
          hmem_T' γ v.1 fun h ↦ by
            have hvT : v.1 ∈ V(T) \ {ℓ.1} := by rw [← Graph.vertexSet_deleteVerts]; exact v.2
            exact hvT.2 (Set.mem_singleton_iff.mpr (hγ ▸ h).symm)
      let σ : E(T) → Bool := fun e ↦ if h : e = e₀' then b₀ else σ'.1 ⟨e.1, hmem_T' e h⟩
      have hσ_e0 : signedTail ref σ e₀' = ℓ.1 := by
        have hσe0 : σ e₀' = b₀ := by dsimp [σ]; exact dite_eq_left_iff.mpr fun h ↦ (h rfl).elim
        rw [signedTail, hσe0]; simpa [signedTail] using hb₀_eq
      have hσ_ext : IsRootedOutOneOrientation ref r σ := fun v hv ↦ by
        by_cases hvℓ : v = ℓ
        · subst hvℓ; exact Nat.card_eq_one_iff_exists.mpr ⟨⟨e₀', hσ_e0⟩, fun ⟨e, he⟩ ↦
            Subtype.ext <| by_contra fun hne ↦ hnot_inc e hne (he ▸ signedTail_inc ref σ e)⟩
        · have hv' : v.1 ∈ V(T') := by
            rw [Graph.vertexSet_deleteVerts]
            exact ⟨v.2, fun h ↦ hvℓ (Subtype.ext (Set.mem_singleton_iff.mp h))⟩
          have hσ_agree :
              (fun f : E(T') ↦ σ ⟨f.1, Graph.deleteVerts_le.edgeSet_mono f.2⟩) = σ'.1 :=
            funext fun f ↦ by
              dsimp only [σ]; split_ifs with h; exacts [(hne_T' (h ▸ f.2)).elim, rfl]
          have hfib := hfib_T' σ hσ_e0 ⟨v.1, hv'⟩; rw [hσ_agree] at hfib
          exact hfib.trans (σ'.2 ⟨v.1, hv'⟩ fun h ↦
            hv (Subtype.ext (congrArg (fun x : V(T') ↦ x.1) h)))
      refine Nat.card_eq_one_iff_exists.mpr ⟨⟨σ, hσ_ext⟩, fun τ ↦ Subtype.ext (funext fun e ↦ ?_)⟩
      by_cases he : e = e₀'
      · subst he; rw [hτ_b₀ τ]; dsimp [σ]; exact (dite_eq_left_iff.mpr fun h ↦ (h rfl).elim).symm
      · let τ' : RootedOutOneOrientation ref' r' :=
          ⟨fun f ↦ τ.1 ⟨f.1, Graph.deleteVerts_le.edgeSet_mono f.2⟩, fun v hv ↦ by
            have hvT : v.1 ∈ V(T) \ {ℓ.1} := by rw [← Graph.vertexSet_deleteVerts]; exact v.2
            have hst : signedTail ref τ.1 e₀' = ℓ.1 := by
              rw [signedTail, hτ_b₀ τ]; simpa [signedTail] using hb₀_eq
            rw [← hfib_T' τ.1 hst v]
            exact τ.2 ⟨v.1, hvT.1⟩ fun h ↦ hv (Subtype.ext (congrArg (fun x : V(T) ↦ x.1) h))⟩
        have heq := congrArg (fun x : RootedOutOneOrientation ref' r' ↦ x.1 ⟨e.1, hmem_T' e he⟩)
          (hσ'_uniq τ')
        dsimp only [τ'] at heq; rw [heq]; dsimp only [σ]
        exact (dite_eq_right_iff.mpr fun h ↦ (he h).elim).symm

/-- **Lemma 3.3 (Tree Case)**: on a finite tree `T` with root `r : V(T)`, there is a unique
good orientation rooted at `r`. -/
theorem card_rootedOutOne_eq_one_of_isTree {α β : Type*} (T : Graph α β) [Finite V(T)]
    [Finite E(T)] (ref : T.Orientation) (r : V(T)) (hT : T.IsTree) :
    Nat.card (RootedOutOneOrientation ref r) = 1 :=
  card_rootedOutOne_tree_aux V(T).ncard ref r hT rfl

/-- Every finite connected graph with `V(U).ncard = E(U).ncard` has exactly `2` all-outdegree-1
orientations. -/
theorem card_allOutOne_unicyclic {α β : Type*} {U : Graph α β} [Finite V(U)] [Finite E(U)]
    (ref : U.Orientation) (hconn : U.Connected) (hcard : V(U).ncard = E(U).ncard) :
    Nat.card (AllOutOneOrientation ref) = 2 := by
  classical
  have hnotF : ¬ U.IsForest := fun hF ↦ by
    have := hF.ncard_vertexSet_eq_ncard_edgeSet_add_componentCount
    rw [Graph.componentCount_eq_one_iff.mpr hconn] at this; omega
  rw [Graph.isForest_iff_forall_isBridge] at hnotF; push Not at hnotF
  obtain ⟨e₀, he₀, hnb⟩ := hnotF
  let T := U.deleteEdges {e₀}
  have : Finite V(T) := by rw [Graph.vertexSet_deleteEdges]; infer_instance
  have : Finite E(T) :=
    Set.Finite.to_subtype ((Set.toFinite E(U)).subset Graph.deleteEdges_le.edgeSet_mono)
  have hTconn : T.Connected := by
    rw [← Graph.componentCount_eq_one_iff, Graph.componentCount_deleteEdges_of_not_isBridge hnb,
      Graph.componentCount_eq_one_iff]; exact hconn
  have hTcard : V(T).ncard = E(T).ncard + 1 := by
    rw [Graph.vertexSet_deleteEdges, Graph.edgeSet_deleteEdges]
    have := Set.ncard_sdiff_singleton_add_one he₀ (Set.toFinite E(U)); omega
  have hT : T.IsTree := Graph.isTree_iff_connected_and_ncard_vertexSet_eq.mpr ⟨hTconn, hTcard⟩
  let refT : T.Orientation :=
    restrictOrientation Graph.deleteEdges_le ref fun _ ↦ ⟨(ref.tail _).2, (ref.head _).2⟩
  let e₀' : E(U) := ⟨e₀, he₀⟩
  let rBool (b : Bool) : V(T) :=
    ⟨(if b then ref.head e₀' else ref.tail e₀').1, (if b then ref.head e₀' else ref.tail e₀').2⟩
  have hrBool : ∀ b : Bool, (rBool b).1 = if b then (ref.head e₀').1 else (ref.tail e₀').1 :=
    fun b ↦ by cases b <;> rfl
  have hne_T : e₀'.1 ∉ E(T) := fun h ↦ (Graph.edgeSet_deleteEdges U {e₀} ▸ h).2 rfl
  have hmem_T : ∀ e : E(U), e ≠ e₀' → e.1 ∈ E(T) := fun e hne ↦ by
    rw [Graph.edgeSet_deleteEdges]; exact ⟨e.2, fun h ↦ hne (Subtype.ext h)⟩
  let eqv : AllOutOneOrientation ref ≃ Σ b : Bool, RootedOutOneOrientation refT (rBool b) :=
    { toFun := fun σ ↦ ⟨σ.1 e₀', ⟨fun f ↦ σ.1 ⟨f.1, Graph.deleteEdges_le.edgeSet_mono f.2⟩,
        fun v hv ↦ by
          have hne_st : signedTail ref σ.1 e₀' ≠ v.1 := by
            rw [signedTail, ← hrBool (σ.1 e₀')]; exact fun h ↦ hv (Subtype.ext h.symm)
          rw [← card_fiber_sdiff_singleton Graph.deleteEdges_le ref refT (fun _ ↦ ⟨rfl, rfl⟩)
            hmem_T σ.1 v.1 hne_st]
          exact σ.2 ⟨v.1, v.2⟩⟩⟩
      invFun := fun ⟨b, σT⟩ ↦ ⟨fun e ↦ if h : e = e₀' then b else σT.1 ⟨e.1, hmem_T e h⟩,
        fun v ↦ by
          let σU : E(U) → Bool := fun e ↦ if h : e = e₀' then b else σT.1 ⟨e.1, hmem_T e h⟩
          have hσU_e0 : σU e₀' = b := dite_eq_left_iff.mpr fun h ↦ (h rfl).elim
          have htail_e0 : signedTail ref σU e₀' = (rBool b).1 := by rw [signedTail, hσU_e0, hrBool]
          have hσ' : (fun f : E(T) ↦ σU ⟨f.1, Graph.deleteEdges_le.edgeSet_mono f.2⟩) = σT.1 :=
            funext fun f ↦ by
              dsimp only [σU]; split_ifs with h; exacts [(hne_T (h ▸ f.2)).elim, rfl]
          by_cases hv : (⟨v.1, v.2⟩ : V(T)) = rBool b
          · have := Fintype.ofFinite V(T); have := Fintype.ofFinite E(T)
            let hmemT : ∀ e : E(T), signedTail refT σT.1 e ∈ V(T) := fun e ↦ by
              rw [signedTail]; cases σT.1 e <;> [exact (refT.tail e).2; exact (refT.head e).2]
            have hemp_f := fiber_isEmpty_of_card_add_one
              (fun e : E(T) ↦ (⟨signedTail refT σT.1 e, hmemT e⟩ : V(T))) (rBool b)
              (by rw [Set.fintypeCard_eq_ncard, Set.fintypeCard_eq_ncard]; exact hTcard.symm)
              fun w hw ↦ (card_fiber_val_eq refT σT.1 hmemT w).trans (σT.2 w hw)
            exact Nat.card_eq_one_iff_exists.mpr
              ⟨⟨e₀', htail_e0.trans (congrArg Subtype.val hv).symm⟩,
                fun ⟨e, he⟩ ↦ Subtype.ext <| by_contra fun hne ↦ hemp_f.false ⟨⟨e.1, hmem_T e hne⟩,
                  Subtype.ext <| (by rw [← hσ', signedTail, signedTail]; cases σU ⟨e.1, _⟩ <;> rfl :
                    signedTail refT σT.1 ⟨e.1, hmem_T e hne⟩ = signedTail ref σU e).trans
                    (he.trans (congrArg Subtype.val hv))⟩⟩
          · have hfib := card_fiber_sdiff_singleton Graph.deleteEdges_le ref refT
              (fun _ ↦ ⟨rfl, rfl⟩) hmem_T σU v.1 (by
                rw [htail_e0]; exact fun heq ↦ hv (Subtype.ext heq.symm))
            rw [hσ'] at hfib; exact hfib.trans (σT.2 ⟨v.1, v.2⟩ hv)⟩
      left_inv := fun σ ↦ Subtype.ext (funext fun e ↦ by by_cases h : e = e₀' <;> simp [h])
      right_inv := fun ⟨b, σT⟩ ↦ by
        have hfst : (if h : e₀' = e₀' then b else σT.1 ⟨e₀'.1, hmem_T e₀' h⟩) = b :=
          dite_eq_left_iff.mpr fun h ↦ (h rfl).elim
        refine Sigma.ext hfst ((Subtype.heq_iff_coe_eq fun _ ↦ by dsimp only; rw [hfst]).mpr
          (funext fun f ↦ by
            dsimp only; split_ifs with h'; exacts [(hne_T (h' ▸ f.2)).elim, rfl])) }
  have := Fintype.ofFinite (AllOutOneOrientation ref)
  have hfc : ∀ b, Fintype (RootedOutOneOrientation refT (rBool b)) := fun _ ↦ Fintype.ofFinite _
  rw [Nat.card_congr eqv, Nat.card_eq_fintype_card, Fintype.card_sigma]
  simp [fun b ↦ Nat.card_eq_fintype_card.symm.trans
    (card_rootedOutOne_eq_one_of_isTree T refT (rBool b) hT)]

/-- Restrict a reference orientation of `G` to a connected component `C`. -/
def compRefOrientation {α β : Type*} {G : Graph α β} (ref : G.Orientation)
    (C : G.ConnectedComponent) : C.1.Orientation :=
  restrictOrientation C.property.le ref fun e ↦
    let hk := (C.property.le.isLink_iff e.2).mpr
      (ref.isLink ⟨e.1, C.property.le.edgeSet_mono e.2⟩)
    ⟨hk.left_mem, hk.right_mem⟩

/-- Tail vertex of an edge under `compRefOrientation`. -/
@[simp] theorem compRefOrientation_tail {α β : Type*} {G : Graph α β} (ref : G.Orientation)
    (C : G.ConnectedComponent) (e : E(C.1)) : ((compRefOrientation ref C).tail e).1 =
      (ref.tail ⟨e.1, C.property.le.edgeSet_mono e.2⟩).1 := by
  rw [compRefOrientation, restrictOrientation_tail]

/-- Head vertex of an edge under `compRefOrientation`. -/
@[simp] theorem compRefOrientation_head {α β : Type*} {G : Graph α β} (ref : G.Orientation)
    (C : G.ConnectedComponent) (e : E(C.1)) : ((compRefOrientation ref C).head e).1 =
      (ref.head ⟨e.1, C.property.le.edgeSet_mono e.2⟩).1 := by
  rw [compRefOrientation, restrictOrientation_head]

private theorem mem_edgeSet_comp_iff {α β : Type*} {G : Graph α β} (ref : G.Orientation)
    (e : E(G)) (C : G.ConnectedComponent) :
    e.1 ∈ E(C.1) ↔ G.connectedComponentOf (ref.tail e).1 (ref.tail e).2 = C :=
  ⟨fun heC ↦ (C.eq_connectedComponentOf
      ((C.property.le.isLink_iff heC).mpr (ref.isLink e)).left_mem).symm,
    fun h ↦ h ▸ (G.connectedComponentOf (ref.tail e).1
      (ref.tail e).2).property.isClosedSubgraph.closed
      (ref.tail_inc e) (G.mem_vertexSet_connectedComponentOf_self _)⟩

private theorem congr_comp_edge {α β : Type*} {G : Graph α β} {C₁ C₂ : G.ConnectedComponent}
    (h : C₁ = C₂) (τ : ∀ C : G.ConnectedComponent, E(C.1) → Bool)
    (e : β) (he₁ : e ∈ E(C₁.1)) (he₂ : e ∈ E(C₂.1)) :
    τ C₁ ⟨e, he₁⟩ = τ C₂ ⟨e, he₂⟩ := by subst h; rfl

/-- Decomposition of rooted good orientations across connected components: a good orientation
rooted at `r` restricts to a rooted good orientation on `r`'s component and an all-outdegree-1
orientation on every other component. -/
noncomputable def rootedOutOneCompEquiv {α β : Type*} (G : Graph α β)
    (ref : G.Orientation) (r : V(G)) :
    RootedOutOneOrientation ref r ≃
      RootedOutOneOrientation (compRefOrientation ref (G.connectedComponentOf r.1 r.2))
        ⟨r.1, G.mem_vertexSet_connectedComponentOf_self r.2⟩ ×
      ∀ C : {C : G.ConnectedComponent // C ≠ G.connectedComponentOf r.1 r.2},
        AllOutOneOrientation (compRefOrientation ref C.1) := by
  classical
  let Cr := G.connectedComponentOf r.1 r.2
  have hfiberC : ∀ (σ : E(G) → Bool) (C : G.ConnectedComponent) (v : α), v ∈ V(C.1) →
      Nat.card {e : E(G) // signedTail ref σ e = v} =
        Nat.card {e : E(C.1) // signedTail (compRefOrientation ref C)
          (fun f ↦ σ ⟨f.1, C.property.le.edgeSet_mono f.2⟩) e = v} := fun σ C v hv ↦ by
    have htail : ∀ e : E(C.1), signedTail (compRefOrientation ref C)
        (fun f ↦ σ ⟨f.1, C.property.le.edgeSet_mono f.2⟩) e =
          signedTail ref σ ⟨e.1, C.property.le.edgeSet_mono e.2⟩ := fun e ↦ by
      rw [signedTail, signedTail]; cases σ ⟨e.1, C.property.le.edgeSet_mono e.2⟩ <;> rfl
    exact Nat.card_congr
      ⟨fun ⟨e, he⟩ ↦ ⟨⟨e.1, C.property.isClosedSubgraph.closed (he ▸ signedTail_inc ref σ e) hv⟩,
        by rw [htail]; exact he⟩,
       fun ⟨e, he⟩ ↦ ⟨⟨e.1, C.property.le.edgeSet_mono e.2⟩, by rw [← htail]; exact he⟩,
       fun _ ↦ Subtype.ext (Subtype.ext rfl), fun _ ↦ Subtype.ext (Subtype.ext rfl)⟩
  let ePart : (E(G) → Bool) ≃ ∀ C : G.ConnectedComponent, E(C.1) → Bool :=
    ⟨fun σ C e ↦ σ ⟨e.1, C.property.le.edgeSet_mono e.2⟩,
      fun τ e ↦ τ (G.connectedComponentOf (ref.tail e).1 (ref.tail e).2)
        ⟨e.1, (mem_edgeSet_comp_iff ref e _).mpr rfl⟩,
      fun _ ↦ rfl, fun τ ↦ funext fun C ↦ funext fun e ↦ congr_comp_edge
        ((mem_edgeSet_comp_iff ref ⟨e.1, C.property.le.edgeSet_mono e.2⟩ C).mp e.2) τ e.1 _ e.2⟩
  let split := ePart.trans (Equiv.piSplitAt Cr fun C ↦ E(C.1) → Bool)
  have hsp1 : ∀ σ, (split σ).1 = fun f ↦ σ ⟨f.1, Cr.property.le.edgeSet_mono f.2⟩ :=
    fun σ ↦ by simp only [split, ePart, Equiv.trans_apply, Equiv.piSplitAt_apply, Equiv.coe_fn_mk]
  have hsp2 : ∀ σ C, (split σ).2 C = fun f ↦ σ ⟨f.1, C.1.property.le.edgeSet_mono f.2⟩ :=
    fun σ C ↦ by simp only [split, ePart, Equiv.trans_apply, Equiv.piSplitAt_apply, Equiv.coe_fn_mk]
  have hiff : ∀ σ : E(G) → Bool, IsRootedOutOneOrientation ref r σ ↔
      IsRootedOutOneOrientation (compRefOrientation ref Cr)
        ⟨r.1, G.mem_vertexSet_connectedComponentOf_self r.2⟩ (split σ).1 ∧
      ∀ C : {C : G.ConnectedComponent // C ≠ Cr},
        IsAllOutOneOrientation (compRefOrientation ref C.1) ((split σ).2 C) := fun σ ↦ by
    rw [hsp1]; simp_rw [hsp2]; constructor
    · intro hσ; refine ⟨fun v hv ↦ ?_, fun C v ↦ ?_⟩
      · rw [← hfiberC σ Cr v.1 v.2]
        exact hσ ⟨v.1, Cr.property.le.vertexSet_mono v.2⟩
          (fun h ↦ hv (Subtype.ext (congrArg Subtype.val h : v.1 = r.1)))
      · rw [← hfiberC σ C.1 v.1 v.2]
        exact hσ ⟨v.1, C.1.property.le.vertexSet_mono v.2⟩ (fun h ↦
          C.2 (C.1.eq_connectedComponentOf ((congrArg Subtype.val h : v.1 = r.1) ▸ v.2)))
    · rintro ⟨hr, hrest⟩ v hv
      let Cv := G.connectedComponentOf v.1 v.2
      have hvCv : v.1 ∈ V(Cv.1) := G.mem_vertexSet_connectedComponentOf_self v.2
      rw [hfiberC σ Cv v.1 hvCv]
      by_cases hCv : Cv = Cr
      · rw [← hfiberC σ Cv v.1 hvCv, hfiberC σ Cr v.1 (hCv ▸ hvCv)]
        exact hr ⟨v.1, hCv ▸ hvCv⟩ fun h ↦ hv (Subtype.ext (congrArg (fun x : V(Cr.1) ↦ x.1) h))
      · exact hrest ⟨Cv, hCv⟩ ⟨v.1, hvCv⟩
  exact ⟨fun σ ↦ ⟨⟨fun f ↦ σ.1 ⟨f.1, Cr.property.le.edgeSet_mono f.2⟩,
      hsp1 σ.1 ▸ ((hiff σ.1).mp σ.2).1⟩,
      fun C ↦ ⟨fun f ↦ σ.1 ⟨f.1, C.1.property.le.edgeSet_mono f.2⟩,
        hsp2 σ.1 C ▸ ((hiff σ.1).mp σ.2).2 C⟩⟩,
    fun ⟨σr, σrest⟩ ↦ ⟨split.symm ⟨σr.1, fun C ↦ (σrest C).1⟩,
      (hiff _).mpr <| by rw [split.apply_symm_apply]; exact ⟨σr.2, fun C ↦ (σrest C).2⟩⟩,
    fun σ ↦ Subtype.ext <| (congrArg split.symm (Prod.ext (hsp1 σ.1).symm
      (funext fun C ↦ (hsp2 σ.1 C).symm))).trans (split.symm_apply_apply σ.1),
    fun ⟨σr, σrest⟩ ↦ Prod.ext
      (Subtype.ext (by
        simpa only [hsp1] using congrArg Prod.fst
          (split.apply_symm_apply ⟨σr.1, fun C ↦ (σrest C).1⟩)))
      (funext fun C ↦ Subtype.ext (by
        simpa only [hsp2] using congrFun (congrArg Prod.snd
          (split.apply_symm_apply ⟨σr.1, fun C ↦ (σrest C).1⟩)) C))⟩

/-- First component of `rootedOutOneCompEquiv`: restriction to `r`'s component. -/
@[simp] theorem rootedOutOneCompEquiv_fst_apply {α β : Type*} (G : Graph α β)
    (ref : G.Orientation) (r : V(G)) (σ : RootedOutOneOrientation ref r)
    (e : E((G.connectedComponentOf r.1 r.2).1)) : (rootedOutOneCompEquiv G ref r σ).1.1 e =
      σ.1 ⟨e.1, (G.connectedComponentOf r.1 r.2).property.le.edgeSet_mono e.2⟩ := by
  rw [rootedOutOneCompEquiv]; rfl

/-- Second component of `rootedOutOneCompEquiv`: restriction to each non-root component. -/
@[simp] theorem rootedOutOneCompEquiv_snd_apply {α β : Type*} (G : Graph α β)
    (ref : G.Orientation) (r : V(G)) (σ : RootedOutOneOrientation ref r)
    (C : {C : G.ConnectedComponent // C ≠ G.connectedComponentOf r.1 r.2}) (e : E(C.1.1)) :
    ((rootedOutOneCompEquiv G ref r σ).2 C).1 e =
      σ.1 ⟨e.1, C.1.property.le.edgeSet_mono e.2⟩ := by rw [rootedOutOneCompEquiv]; rfl

/-- **Lemma 3.3 (Non-Zero Dichotomy Structure)**: if `G` is finite with
`V(G).ncard = E(G).ncard + 1` and admits a good orientation rooted at `r`, then `r`'s component
is a tree, all other components are unicyclic (`cyclomaticNumber = 1`, `|V| = |E|`), and the
count of good orientations is `2 ^ (G.componentCount - 1)`. -/
theorem card_rootedOutOne_ne_zero_spec {α β : Type*} (G : Graph α β) [Finite V(G)] [Finite E(G)]
    (ref : G.Orientation) (r : V(G)) (hcard : V(G).ncard = E(G).ncard + 1)
    (hne : Nat.card (RootedOutOneOrientation ref r) ≠ 0) :
    (G.connectedComponentOf r.1 r.2).1.IsTree ∧
      (∀ C : G.ConnectedComponent, C ≠ G.connectedComponentOf r.1 r.2 →
        C.1.cyclomaticNumber = 1 ∧ V(C.1).ncard = E(C.1).ncard) ∧
      Nat.card (RootedOutOneOrientation ref r) = 2 ^ (G.componentCount - 1) := by
  classical
  rw [Nat.card_congr (rootedOutOneCompEquiv G ref r)] at hne ⊢
  obtain ⟨σ₀⟩ := (Nat.card_ne_zero.mp hne).1
  let Cr := G.connectedComponentOf r.1 r.2
  have := Fintype.ofFinite V(G); have := Fintype.ofFinite E(G)
  have := Fintype.ofFinite G.ConnectedComponent
  have : ∀ C : G.ConnectedComponent, Finite V(C.1) :=
    fun C ↦ Set.Finite.to_subtype ((Set.toFinite V(G)).subset C.property.le.vertexSet_mono)
  have : ∀ C : G.ConnectedComponent, Finite E(C.1) :=
    fun C ↦ Set.Finite.to_subtype ((Set.toFinite E(G)).subset C.property.le.edgeSet_mono)
  have hVsum : V(G).ncard = ∑ C : G.ConnectedComponent, V(C.1).ncard := by
    rw [← Set.fintypeCard_eq_ncard,
      card_eq_sum_card_fiber (fun v : V(G) ↦ G.connectedComponentOf v.1 v.2)]
    refine sum_congr rfl fun C _ ↦ (Nat.card_congr
      ⟨fun ⟨v, hv⟩ ↦ ⟨v.1, hv ▸ G.mem_vertexSet_connectedComponentOf_self v.2⟩,
       fun v ↦ ⟨⟨v.1, C.property.le.vertexSet_mono v.2⟩, (C.eq_connectedComponentOf v.2).symm⟩,
       fun _ ↦ Subtype.ext (Subtype.ext rfl), fun _ ↦ Subtype.ext rfl⟩).trans
      (Nat.card_coe_set_eq _)
  have hEsum : E(G).ncard = ∑ C : G.ConnectedComponent, E(C.1).ncard := by
    rw [← Set.fintypeCard_eq_ncard,
      card_eq_sum_card_fiber (fun e : E(G) ↦ G.connectedComponentOf (ref.tail e).1 (ref.tail e).2)]
    refine sum_congr rfl fun C _ ↦ (Nat.card_congr
      ⟨fun ⟨e, he⟩ ↦ ⟨e.1, (mem_edgeSet_comp_iff ref e C).mpr he⟩,
       fun e ↦ ⟨⟨e.1, C.property.le.edgeSet_mono e.2⟩,
         (mem_edgeSet_comp_iff ref ⟨e.1, C.property.le.edgeSet_mono e.2⟩ C).mp e.2⟩,
       fun _ ↦ Subtype.ext (Subtype.ext rfl), fun _ ↦ Subtype.ext rfl⟩).trans
      (Nat.card_coe_set_eq _)
  have hother_card : ∀ C : G.ConnectedComponent, C ≠ Cr → V(C.1).ncard = E(C.1).ncard :=
    fun C hCCr ↦ by
    let σC := σ₀.2 ⟨C, hCCr⟩
    have := Fintype.ofFinite V(C.1); have := Fintype.ofFinite E(C.1)
    let hmem : ∀ e : E(C.1), signedTail (compRefOrientation ref C) σC.1 e ∈ V(C.1) := fun e ↦ by
      rw [signedTail]; cases σC.1 e <;> [exact ((compRefOrientation ref C).tail e).2;
        exact ((compRefOrientation ref C).head e).2]
    have hsum := card_eq_sum_card_fiber (fun e : E(C.1) ↦
      (⟨signedTail (compRefOrientation ref C) σC.1 e, hmem e⟩ : V(C.1)))
    rw [sum_congr rfl fun v _ ↦ (card_fiber_val_eq _ σC.1 hmem v).trans (σC.2 v)] at hsum
    simp [Set.fintypeCard_eq_ncard] at hsum; exact hsum.symm
  have hCr_card : V(Cr.1).ncard = E(Cr.1).ncard + 1 := by
    rw [← add_sum_erase _ _ (mem_univ Cr)] at hVsum hEsum
    rw [sum_congr rfl fun C hC ↦ hother_card C (ne_of_mem_erase hC)] at hVsum; omega
  have hCr_tree : Cr.1.IsTree :=
    Graph.isTree_iff_connected_and_ncard_vertexSet_eq.mpr ⟨Cr.property.connected, hCr_card⟩
  refine ⟨hCr_tree, fun C hCCr ↦ ⟨?_, hother_card C hCCr⟩, ?_⟩
  · rw [Graph.cyclomaticNumber_def, Graph.componentCount_eq_one_iff.mpr C.property.connected,
      hother_card C hCCr]; omega
  · rw [Nat.card_prod, Nat.card_pi, card_rootedOutOne_eq_one_of_isTree _ _ _ hCr_tree, one_mul,
      prod_congr rfl fun C _ ↦ card_allOutOne_unicyclic _ C.1.property.connected
        (hother_card C.1 C.2),
      prod_const, card_univ, Fintype.card_subtype_compl, Graph.componentCount_def,
      Nat.card_eq_fintype_card, Fintype.card_eq_one_iff.mpr
        ⟨(⟨Cr, rfl⟩ : {C : G.ConnectedComponent // C = Cr}), fun ⟨_, hx⟩ ↦ Subtype.ext hx⟩]

/-- **Lemma 3.3 (Non-Tree Dichotomy)**: if `G` is finite with `V(G).ncard = E(G).ncard + 1` and
is not a tree, then the number of good orientations rooted at `r` is `0` or `2 ^ k` (`k ≥ 1`). -/
theorem card_rootedOutOne_eq_zero_or_two_pow {α β : Type*} (G : Graph α β) [Finite V(G)]
    [Finite E(G)] (ref : G.Orientation) (r : V(G)) (hcard : V(G).ncard = E(G).ncard + 1)
    (hnot : ¬ G.IsTree) :
    Nat.card (RootedOutOneOrientation ref r) = 0 ∨
      ∃ k ≥ 1, Nat.card (RootedOutOneOrientation ref r) = 2 ^ k := by
  by_cases hz : Nat.card (RootedOutOneOrientation ref r) = 0
  · exact Or.inl hz
  · right; obtain ⟨-, -, hpow⟩ := card_rootedOutOne_ne_zero_spec G ref r hcard hz
    have hge2 : 2 ≤ G.componentCount := by
      by_contra hlt
      have hpos : 0 < G.componentCount := by
        have := Fintype.ofFinite V(G); rw [Nat.pos_iff_ne_zero, ne_eq,
          Graph.componentCount_eq_zero_iff]; exact fun hem ↦ (Set.ext_iff.mp hem r.1).mp r.2
      exact hnot (Graph.isTree_iff_connected_and_ncard_vertexSet_eq.mpr
        ⟨Graph.componentCount_eq_one_iff.mp (by omega), hcard⟩)
    exact ⟨G.componentCount - 1, by omega, hpow⟩

/-- Reference orientation on `petrieGraphOfEndpoints ep` orienting edge `i` from `(ep i).1` to
`(ep i).2`. -/
def petrieRefOrientation {n : ℕ} (ep : Fin n → Fin (n + 1) × Fin (n + 1)) :
    (petrieGraphOfEndpoints ep).Orientation where
  tail e := ⟨(ep e.1).1, vertexSet_petrieGraphOfEndpoints ep ▸ Set.mem_univ _⟩
  head e := ⟨(ep e.1).2, vertexSet_petrieGraphOfEndpoints ep ▸ Set.mem_univ _⟩
  isLink e := by rw [isLink_petrieGraphOfEndpoints_iff]; exact Or.inl ⟨rfl, rfl⟩

/-- Equivalence between `GoodOrientation ep` and rooted outdegree-1 orientations of
`petrieGraphOfEndpoints ep` rooted at `Fin.last n`. -/
def goodOrientationEquivRootedOutOne {n : ℕ}
    (ep : Fin n → Fin (n + 1) × Fin (n + 1)) :
    GoodOrientation ep ≃ RootedOutOneOrientation (petrieRefOrientation ep)
      ⟨Fin.last n, vertexSet_petrieGraphOfEndpoints ep ▸ Set.mem_univ (Fin.last n)⟩ :=
  let ref := petrieRefOrientation ep
  let toE (i : Fin n) : E(petrieGraphOfEndpoints ep) :=
    ⟨i, edgeSet_petrieGraphOfEndpoints ep ▸ Set.mem_univ i⟩
  let toV (v : Fin (n + 1)) : V(petrieGraphOfEndpoints ep) :=
    ⟨v, vertexSet_petrieGraphOfEndpoints ep ▸ Set.mem_univ v⟩
  let htail_eq : ∀ (σ : Fin n → Bool) (i : Fin n),
      signedTail ref (fun e ↦ σ e.1) (toE i) = orientTail (ep i) (σ i) := fun σ i ↦ by
    rw [signedTail]; dsimp only [ref, petrieRefOrientation, toE]; cases σ i <;> rfl
  { toFun := fun σ ↦ ⟨fun e ↦ σ.1 e.1, fun v hv ↦ by
      obtain ⟨τ, hτ⟩ := (isGoodOrientation_iff_exists_perm ep σ.1).mp σ.2
      let v' : Fin n :=
        ⟨v.1.val, Nat.lt_of_le_of_ne (Fin.is_le _) fun h ↦ hv (Subtype.ext (Fin.ext h))⟩
      refine Nat.card_eq_one_iff_exists.mpr ⟨⟨toE (τ.symm v'), by
        rw [htail_eq, hτ, Equiv.apply_symm_apply]; exact Fin.ext rfl⟩, fun ⟨e, he⟩ ↦
        Subtype.ext <| Subtype.ext <| τ.injective <| Fin.castSucc_injective _ <| by
          have he' : signedTail ref (fun e ↦ σ.1 e.1) e = orientTail (ep e.1) (σ.1 e.1) :=
            htail_eq σ.1 e.1
          rw [← hτ, ← he', he, Equiv.apply_symm_apply]; exact Fin.ext rfl⟩⟩
    invFun := fun σ ↦ ⟨fun i ↦ σ.1 (toE i), by
      have hfib : ∀ v : Fin (n + 1), v ≠ Fin.last n →
          Nat.card {i : Fin n // orientTail (ep i) (σ.1 (toE i)) = v} = 1 := fun v hv ↦
        (Nat.card_congr
          ⟨fun ⟨i, hi⟩ ↦ ⟨toE i, by rw [← hi]; exact htail_eq (fun f ↦ σ.1 (toE f)) i⟩,
           fun ⟨e, he⟩ ↦ ⟨e.1, (htail_eq (fun f ↦ σ.1 (toE f)) e.1).symm.trans he⟩,
           fun _ ↦ rfl, fun _ ↦ Subtype.ext (Subtype.ext rfl)⟩).trans
          (σ.2 (toV v) (fun h ↦ hv (congrArg Subtype.val h)))
      have hemp := fiber_isEmpty_of_card_add_one
        (fun j : Fin n ↦ orientTail (ep j) (σ.1 (toE j))) (Fin.last n) (by simp) hfib
      refine ⟨fun i hi ↦ hemp.false ⟨i, hi⟩, fun i j hij ↦ ?_⟩
      obtain ⟨_, hk⟩ := Nat.card_eq_one_iff_exists.mp (hfib _ fun hi ↦ hemp.false ⟨i, hi⟩)
      exact congrArg Subtype.val ((hk ⟨i, rfl⟩).trans (hk ⟨j, hij.symm⟩).symm)⟩
    left_inv := fun _ ↦ Subtype.ext rfl
    right_inv := fun _ ↦ Subtype.ext (funext fun ⟨_, _⟩ ↦ rfl) }

/-- Specialization of Lemma 3.3 to `GoodOrientation ep`: a tree has a unique good orientation. -/
theorem card_goodOrientation_eq_one_of_isTree {n : ℕ}
    (ep : Fin n → Fin (n + 1) × Fin (n + 1)) (hT : (petrieGraphOfEndpoints ep).IsTree) :
    Fintype.card (GoodOrientation ep) = 1 := by
  rw [← Nat.card_eq_fintype_card, Nat.card_congr (goodOrientationEquivRootedOutOne ep)]
  exact card_rootedOutOne_eq_one_of_isTree _ _ _ hT

/-- Specialization of Lemma 3.3 to `GoodOrientation ep`: a non-tree has `0` or `2 ^ k` (`k ≥ 1`)
good orientations. -/
theorem card_goodOrientation_eq_zero_or_two_pow {n : ℕ}
    (ep : Fin n → Fin (n + 1) × Fin (n + 1)) (hnot : ¬ (petrieGraphOfEndpoints ep).IsTree) :
    Fintype.card (GoodOrientation ep) = 0 ∨
      ∃ k ≥ 1, Fintype.card (GoodOrientation ep) = 2 ^ k := by
  rw [← Nat.card_eq_fintype_card, Nat.card_congr (goodOrientationEquivRootedOutOne ep)]
  exact card_rootedOutOne_eq_zero_or_two_pow _ _ _ (by simp [Set.ncard_univ]) hnot

/-- Specialization of Lemma 3.3 (non-zero structure) to `GoodOrientation ep`. -/
theorem card_goodOrientation_ne_zero_spec {n : ℕ}
    (ep : Fin n → Fin (n + 1) × Fin (n + 1)) (hne : Fintype.card (GoodOrientation ep) ≠ 0) :
    ((petrieGraphOfEndpoints ep).connectedComponentOf (Fin.last n)
        (vertexSet_petrieGraphOfEndpoints ep ▸ Set.mem_univ (Fin.last n))).1.IsTree ∧
      (∀ C : (petrieGraphOfEndpoints ep).ConnectedComponent,
        C ≠ (petrieGraphOfEndpoints ep).connectedComponentOf (Fin.last n)
          (vertexSet_petrieGraphOfEndpoints ep ▸ Set.mem_univ (Fin.last n)) →
            C.1.cyclomaticNumber = 1 ∧ V(C.1).ncard = E(C.1).ncard) ∧
      Fintype.card (GoodOrientation ep) = 2 ^ ((petrieGraphOfEndpoints ep).componentCount - 1) := by
  rw [← Nat.card_eq_fintype_card, Nat.card_congr (goodOrientationEquivRootedOutOne ep)] at hne ⊢
  exact card_rootedOutOne_ne_zero_spec _ _ _ (by simp [Set.ncard_univ]) hne

end GraphLemma

section CycleInvolutionAndMainTheorems
/-! ### Cycle-Reversal Involution and Main Determinant Theorems -/

/-- A finset `C : Finset (Fin n)` is an avoid-last cycle edge set in `petrieGraphOfEndpoints ep`. -/
def IsCycleEdgeSet {n : ℕ} (ep : Fin n → Fin (n + 1) × Fin (n + 1)) (C : Finset (Fin n)) : Prop :=
  ∃ (k : ℕ) (hk : 0 < k) (es : Fin k → Fin n) (vs : Fin k → Fin (n + 1)),
    Function.Injective es ∧ Function.Injective vs ∧ (∀ r : Fin k, vs r ≠ Fin.last n) ∧
      (∀ i : Fin n, i ∈ C ↔ i ∈ Set.range es) ∧
      (∀ r : Fin k, (petrieGraphOfEndpoints ep).IsLink (es r) (vs r)
        (vs ⟨(r.1 + 1) % k, Nat.mod_lt _ hk⟩))

/-- Unfolding characterization of `IsCycleEdgeSet`. -/
theorem isCycleEdgeSet_iff {n : ℕ} (ep : Fin n → Fin (n + 1) × Fin (n + 1)) (C : Finset (Fin n)) :
    IsCycleEdgeSet ep C ↔
      ∃ (k : ℕ) (hk : 0 < k) (es : Fin k → Fin n) (vs : Fin k → Fin (n + 1)),
        Function.Injective es ∧ Function.Injective vs ∧ (∀ r : Fin k, vs r ≠ Fin.last n) ∧
          (∀ i : Fin n, i ∈ C ↔ i ∈ Set.range es) ∧ (∀ r : Fin k, (petrieGraphOfEndpoints ep).IsLink
            (es r) (vs r) (vs ⟨(r.1 + 1) % k, Nat.mod_lt _ hk⟩)) := Iff.rfl

private theorem walk_isLink_getElem {α β : Type*} {G : Graph α β} {a b : α}
    (q : G.Walk a b) (i : ℕ) (hi : i < q.length) :
    G.IsLink (q.edges[i]'(by rw [q.length_edges]; exact hi))
      (q.support[i]'(by rw [q.length_support]; omega))
      (q.support[i + 1]'(by rw [q.length_support]; omega)) := by
  induction q generalizing i with
  | nil => simp at hi
  | @cons x y z e h p ih =>
    cases i with
    | zero =>
      have hy : p.support[0]'(by simp) = y := by
        rw [← List.head_eq_getElem (Graph.Walk.support_ne_nil p), Graph.Walk.head_support]
      simpa [Graph.Walk.edges_cons, Graph.Walk.support_cons, hy] using h
    | succ j =>
      rw [Graph.Walk.length_cons] at hi
      simpa [Graph.Walk.edges_cons, Graph.Walk.support_cons] using ih j (by omega)

private theorem isCycleEdgeSet_of_walk_isCycle {n : ℕ} {ep : Fin n → Fin (n + 1) × Fin (n + 1)}
    {u : Fin (n + 1)} {p : (petrieGraphOfEndpoints ep).Walk u u} (hp : p.IsCycle)
    (hlast : Fin.last n ∉ p.support) : IsCycleEdgeSet ep p.edges.toFinset := by
  have hk : 0 < p.length :=
    Nat.pos_of_ne_zero fun h ↦ hp.not_nil (Graph.Walk.length_eq_zero_iff.mp h)
  let es : Fin p.length → Fin n := fun r ↦ p.edges[r.1]'(by rw [p.length_edges]; exact r.2)
  let vs : Fin p.length → Fin (n + 1) :=
    fun r ↦ p.support[r.1]'(by rw [p.length_support]; omega)
  have htr : p.edges.Nodup := (Graph.Walk.isTrail_def p).mp hp.isTrail
  have hes : Function.Injective es := fun _ _ h ↦ Fin.ext ((List.Nodup.getElem_inj_iff htr).mp h)
  have hdrop : p.support.dropLast.Nodup :=
    (p.tail_support_perm_dropLast_support.nodup_iff).mp hp.support_tail_nodup
  have hvs : Function.Injective vs := fun r₁ r₂ h ↦ by
    have h1 : p.support.dropLast[r₁.1]'(by rw [List.length_dropLast, p.length_support]; omega) =
        vs r₁ := List.getElem_dropLast _
    have h2 : p.support.dropLast[r₂.1]'(by rw [List.length_dropLast, p.length_support]; omega) =
        vs r₂ := List.getElem_dropLast _
    exact Fin.ext ((List.Nodup.getElem_inj_iff hdrop).mp (h1.trans (h.trans h2.symm)))
  refine ⟨p.length, hk, es, vs, hes, hvs, fun r hr ↦ hlast (hr ▸ List.getElem_mem _), fun i ↦ ?_,
    fun r ↦ ?_⟩
  · rw [List.mem_toFinset, List.mem_iff_getElem]
    exact ⟨fun ⟨r, hr, hre⟩ ↦ ⟨⟨r, p.length_edges ▸ hr⟩, hre⟩,
      fun ⟨r, hr⟩ ↦ ⟨r.1, by rw [p.length_edges]; exact r.2, hr⟩⟩
  · have hstep := walk_isLink_getElem p r.1 r.2
    by_cases hlt : r.1 + 1 < p.length
    · simpa [es, vs, Nat.mod_eq_of_lt hlt] using hstep
    · have heq : r.1 + 1 = p.length := by omega
      have hgl := (List.getLast_eq_getElem (Graph.Walk.support_ne_nil p)).symm
      have hhd := (List.head_eq_getElem (Graph.Walk.support_ne_nil p)).symm
      simp only [Graph.Walk.getLast_support, Graph.Walk.head_support, Graph.Walk.length_support,
        Nat.add_sub_cancel] at hgl hhd
      have hlast_eq : p.support[r.1 + 1]'(by rw [p.length_support]; omega) =
          p.support[0]'(by simp) := by simpa [heq, hhd] using hgl
      simpa [es, vs, show (r.1 + 1) % p.length = 0 by rw [heq, Nat.mod_self], hlast_eq] using hstep

private theorem orientTail_flip_of_isLink {α : Type*} {p : α × α} {x y : α}
    (h : (x = p.1 ∧ y = p.2) ∨ (x = p.2 ∧ y = p.1)) {b : Bool} (hb : orientTail p b = x) :
    orientTail p (!b) = y := by cases b <;> rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp_all

private theorem cycle_tail_dichotomy {n : ℕ} {ep : Fin n → Fin (n + 1) × Fin (n + 1)}
    {C : Finset (Fin n)} {k : ℕ} (hk : 0 < k) (es : Fin k → Fin n) (vs : Fin k → Fin (n + 1))
    (hes : Function.Injective es) (hC : ∀ i : Fin n, i ∈ C ↔ i ∈ Set.range es)
    (hlink : ∀ r : Fin k, (petrieGraphOfEndpoints ep).IsLink (es r) (vs r)
      (vs ⟨(r.1 + 1) % k, Nat.mod_lt _ hk⟩)) (σ : GoodOrientation ep) :
    (∀ i ∉ C, orientTail (ep i) (σ.1 i) ∉ Set.range vs) ∧
      ((∀ r : Fin k, orientTail (ep (es r)) (σ.1 (es r)) = vs r) ∨
        (∀ r : Fin k, orientTail (ep (es r)) (σ.1 (es r)) =
          vs ⟨(r.1 + 1) % k, Nat.mod_lt _ hk⟩)) := by
  let nxt (r : Fin k) : Fin k := ⟨(r.1 + 1) % k, Nat.mod_lt _ hk⟩
  have hmem_ends : ∀ r : Fin k, orientTail (ep (es r)) (σ.1 (es r)) = vs r ∨
      orientTail (ep (es r)) (σ.1 (es r)) = vs (nxt r) := fun r ↦ by
    have hl := (isLink_petrieGraphOfEndpoints_iff ep (es r) (vs r) (vs (nxt r))).mp (hlink r)
    cases hσ : σ.1 (es r) <;> rcases hl with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2]
  have hdich : (∀ r : Fin k, orientTail (ep (es r)) (σ.1 (es r)) = vs r) ∨
      (∀ r : Fin k, orientTail (ep (es r)) (σ.1 (es r)) = vs (nxt r)) := by
    rcases Nat.eq_or_lt_of_le hk with rfl | hk2
    · left; intro r; rcases hmem_ends r with h | h <;> simpa [Fin.eq_zero r, nxt] using h
    · have hne_nxt : ∀ r : Fin k, r ≠ nxt r := fun r h ↦ by
        have := congrArg Fin.val h; dsimp [nxt] at this
        rcases Nat.lt_or_eq_of_le (show r.1 + 1 ≤ k from r.2) with h1 | h1
        · rw [Nat.mod_eq_of_lt h1] at this; omega
        · rw [h1, Nat.mod_self] at this; omega
      have hiter_g : ∀ d r, orientTail (ep (es r)) (σ.1 (es r)) = vs (nxt r) →
          orientTail (ep (es (nxt^[d] r))) (σ.1 (es (nxt^[d] r))) = vs (nxt (nxt^[d] r)) :=
        fun d r h0 ↦ by
        induction d with
        | zero => exact h0
        | succ d ih =>
          rw [Function.iterate_succ_apply']
          rcases hmem_ends (nxt (nxt^[d] r)) with h1 | h1
          · exfalso; exact hne_nxt (nxt^[d] r) (hes (σ.2.2 (ih.trans h1.symm)))
          · exact h1
      have hiter_val : ∀ d (r : Fin k), (nxt^[d] r).1 = (r.1 + d) % k := fun d r ↦ by
        induction d with
        | zero => simp [Nat.mod_eq_of_lt r.2]
        | succ d ih => rw [Function.iterate_succ_apply']; simp [nxt, ih, Nat.mod_add_mod, add_assoc]
      by_cases hex : ∃ r₀, orientTail (ep (es r₀)) (σ.1 (es r₀)) = vs (nxt r₀)
      · obtain ⟨r₀, hr₀⟩ := hex; right; intro r
        have heq : nxt^[k - r₀.1 + r.1] r₀ = r := Fin.ext (by
          rw [hiter_val, show r₀.1 + (k - r₀.1 + r.1) = k + r.1 by omega,
            Nat.add_mod_left, Nat.mod_eq_of_lt r.2])
        simpa [heq] using hiter_g (k - r₀.1 + r.1) r₀ hr₀
      · push Not at hex; left; intro r; exact (hmem_ends r).resolve_right (hex r)
  refine ⟨fun i hi ⟨s, hs⟩ ↦ hi ((hC i).mpr ?_), hdich⟩
  rcases hdich with hl | hr; · exact ⟨s, σ.2.2 ((hl s).trans hs)⟩
  · have hnxt : nxt ⟨(s.1 + (k - 1)) % k, Nat.mod_lt _ hk⟩ = s := Fin.ext (by
      dsimp [nxt]; rw [Nat.mod_add_mod, show s.1 + (k - 1) + 1 = s.1 + k by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt s.2])
    exact ⟨_, σ.2.2 ((hr _).trans (hnxt ▸ hs))⟩

private theorem nxt_injective {k : ℕ} (hk : 0 < k) :
    Function.Injective (fun r : Fin k ↦ (⟨(r.1 + 1) % k, Nat.mod_lt _ hk⟩ : Fin k)) := by
  intro r₁ r₂ h; have hv := congrArg Fin.val h; dsimp only at hv; apply Fin.ext
  rcases Nat.lt_or_eq_of_le (show r₁.1 + 1 ≤ k from r₁.2) with h1 | h1 <;>
    rcases Nat.lt_or_eq_of_le (show r₂.1 + 1 ≤ k from r₂.2) with h2 | h2
  · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hv; omega
  · rw [Nat.mod_eq_of_lt h1, h2, Nat.mod_self] at hv; omega
  · rw [h1, Nat.mod_self, Nat.mod_eq_of_lt h2] at hv; omega
  · omega

private theorem neg_one_pow_card_filter_xor {n : ℕ} (C : Finset (Fin n)) (p : Fin n → Bool) :
    (-1 : ℤ) ^ #(univ.filter fun i ↦ (if i ∈ C then !(p i) else p i) = true) =
      (-1 : ℤ) ^ C.card * (-1 : ℤ) ^ #(univ.filter fun i ↦ p i = true) := by
  classical
  have hprod : ∀ f : Fin n → Bool,
      (-1 : ℤ) ^ #(univ.filter fun i ↦ f i = true) = ∏ i : Fin n, if f i then (-1 : ℤ) else 1 :=
    fun f ↦ by rw [prod_ite, prod_const, prod_const_one, mul_one]
  rw [hprod, hprod]
  have hmul : (∏ i : Fin n, if (if i ∈ C then !(p i) else p i) = true then (-1 : ℤ) else 1) =
      ∏ i : Fin n, (if i ∈ C then (-1 : ℤ) else 1) * (if p i = true then (-1 : ℤ) else 1) :=
    prod_congr rfl fun i _ ↦ by by_cases hi : i ∈ C <;> cases p i <;> simp [hi]
  rw [hmul, prod_mul_distrib, prod_ite, prod_const, prod_const_one, mul_one,
    filter_mem_eq_inter, univ_inter]

namespace GoodOrientation

/-- Reversing all edges in an avoid-last cycle `C` maps good orientations to good orientations. -/
def reverseCycle {n : ℕ} {ep : Fin n → Fin (n + 1) × Fin (n + 1)} {C : Finset (Fin n)}
    (hC : IsCycleEdgeSet ep C) (σ : GoodOrientation ep) : GoodOrientation ep :=
  ⟨fun i ↦ if i ∈ C then !(σ.1 i) else σ.1 i, by
    obtain ⟨k, hk, es, vs, hes, hvs, hlast, hCmem, hlink⟩ := hC
    obtain ⟨hout, hdich⟩ := cycle_tail_dichotomy hk es vs hes hCmem hlink σ
    have hflip : ∀ r : Fin k, ∃ s : Fin k, orientTail (ep (es r)) (!(σ.1 (es r))) = vs s :=
      fun r ↦ hdich.elim
        (fun h1 ↦ ⟨_, orientTail_flip_of_isLink
          ((isLink_petrieGraphOfEndpoints_iff _ _ _ _).mp (hlink r)) (h1 r)⟩)
        (fun h2 ↦ ⟨r, orientTail_flip_of_isLink
          ((isLink_petrieGraphOfEndpoints_iff _ _ _ _).mp (hlink r).symm) (h2 r)⟩)
    refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩
    · by_cases hi : i ∈ C
      · obtain ⟨r, rfl⟩ := (hCmem i).mp hi; obtain ⟨s, hs⟩ := hflip r
        simp only [hi, ite_true, hs]; exact hlast s
      · simp only [hi, ite_false]; exact σ.2.1 i
    · by_cases hi : i ∈ C <;> by_cases hj : j ∈ C
      · obtain ⟨r₁, rfl⟩ := (hCmem i).mp hi; obtain ⟨r₂, rfl⟩ := (hCmem j).mp hj
        simp only [hi, hj, ite_true] at hij
        rcases hdich with h1 | h2
        · rw [orientTail_flip_of_isLink ((isLink_petrieGraphOfEndpoints_iff _ _ _ _).mp
              (hlink r₁)) (h1 r₁), orientTail_flip_of_isLink
              ((isLink_petrieGraphOfEndpoints_iff _ _ _ _).mp (hlink r₂)) (h1 r₂)] at hij
          exact congrArg es (nxt_injective hk (hvs hij))
        · rw [orientTail_flip_of_isLink ((isLink_petrieGraphOfEndpoints_iff _ _ _ _).mp
              (hlink r₁).symm) (h2 r₁), orientTail_flip_of_isLink
              ((isLink_petrieGraphOfEndpoints_iff _ _ _ _).mp (hlink r₂).symm) (h2 r₂)] at hij
          exact congrArg es (hvs hij)
      · obtain ⟨r, rfl⟩ := (hCmem i).mp hi; simp only [hi, hj, ite_true, ite_false] at hij
        obtain ⟨s, hs⟩ := hflip r; exact (hout j hj ⟨s, hs.symm.trans hij⟩).elim
      · obtain ⟨r, rfl⟩ := (hCmem j).mp hj; simp only [hi, hj, ite_true, ite_false] at hij
        obtain ⟨s, hs⟩ := hflip r; exact (hout i hi ⟨s, hs.symm.trans hij.symm⟩).elim
      · simp only [hi, hj, ite_false] at hij; exact σ.2.2 hij⟩

/-- Entrywise formula for `GoodOrientation.reverseCycle`. -/
@[simp, grind =]
theorem reverseCycle_apply {n : ℕ} {ep : Fin n → Fin (n + 1) × Fin (n + 1)}
    {C : Finset (Fin n)} (hC : IsCycleEdgeSet ep C) (σ : GoodOrientation ep) (i : Fin n) :
    (reverseCycle hC σ).1 i = if i ∈ C then !(σ.1 i) else σ.1 i := by rw [reverseCycle]

/-- Cycle reversal is an involution on `GoodOrientation ep`. -/
theorem reverseCycle_reverseCycle {n : ℕ} {ep : Fin n → Fin (n + 1) × Fin (n + 1)}
    {C : Finset (Fin n)} (hC : IsCycleEdgeSet ep C) (σ : GoodOrientation ep) :
    reverseCycle hC (reverseCycle hC σ) = σ := by
  ext i; simp only [reverseCycle_apply]; split_ifs <;> simp

/-- Cycle reversal has no fixed points. -/
theorem reverseCycle_ne {n : ℕ} {ep : Fin n → Fin (n + 1) × Fin (n + 1)}
    {C : Finset (Fin n)} (hC : IsCycleEdgeSet ep C) (σ : GoodOrientation ep) :
    reverseCycle hC σ ≠ σ := by
  have hC' := hC; obtain ⟨k, hk, es, _, _, _, _, hCmem, _⟩ := hC'
  let i₀ := es ⟨0, hk⟩; have hi₀ : i₀ ∈ C := (hCmem i₀).mpr ⟨⟨0, hk⟩, rfl⟩
  intro h; have hbit := congrArg (fun τ : GoodOrientation ep ↦ τ.1 i₀) h
  rw [reverseCycle_apply hC σ i₀, ite_eq_left_iff.mpr fun h' ↦ (h' hi₀).elim] at hbit
  cases hσ : σ.1 i₀ <;> simp [hσ] at hbit

/-- Cycle reversal negates the orientation weight: `(reverseCycle hC σ).weight = -σ.weight`. -/
theorem weight_reverseCycle {n : ℕ} {ep : Fin n → Fin (n + 1) × Fin (n + 1)}
    {C : Finset (Fin n)} (hC : IsCycleEdgeSet ep C) (σ : GoodOrientation ep) :
    (reverseCycle hC σ).weight = -σ.weight := by
  classical
  have hC' := hC; obtain ⟨k, hk, es, vs, hes, -, -, hCmem, hlink⟩ := hC'
  obtain ⟨_, hdich⟩ := cycle_tail_dichotomy hk es vs hes hCmem hlink σ
  let σ' := reverseCycle hC σ
  have hCcard : C.card = k := by
    rw [show C = univ.image es from by ext i; simp [hCmem], card_image_of_injective _ hes, card_fin]
  have hpow_size : (-1 : ℤ) ^ σ'.size = (-1 : ℤ) ^ k * (-1 : ℤ) ^ σ.size := by
    rw [size, size, ← hCcard]; simpa [σ',
      reverseCycle_apply] using neg_one_pow_card_filter_xor C σ.1
  let l : List (Fin n) := List.ofFn es
  have hl_nodup : l.Nodup := List.nodup_ofFn.mpr hes; have hl_len : l.length = k := List.length_ofFn
  let c : Equiv.Perm (Fin n) := l.formPerm
  have hc_mem : ∀ i : Fin n, i ∈ l ↔ i ∈ C := fun i ↦ by simp [l, hCmem]
  have hc_apply : ∀ r : Fin k, c (es r) = es ⟨(r.1 + 1) % k, Nat.mod_lt _ hk⟩ := fun r ↦ by
    simpa [l, hl_len] using List.formPerm_apply_getElem l hl_nodup r.1 (by rw [hl_len]; exact r.2)
  have hc_sign : (Equiv.Perm.sign c : ℤ) = -(-1 : ℤ) ^ k := by
    rcases Nat.eq_or_lt_of_le hk with rfl | hk2
    · simp [(List.formPerm_eq_one_iff l hl_nodup).mpr (by rw [hl_len]), c]
    · have hc_supp : c.support = C := by
        rw [List.support_formPerm_of_nodup l hl_nodup fun x hx ↦ by
          have := congrArg List.length hx; simp only [List.length_singleton, hl_len] at this; omega]
        ext i; simp [hc_mem]
      have hsign := Equiv.Perm.IsCycle.sign (List.isCycle_formPerm hl_nodup (hl_len ▸ hk2))
      rw [hc_supp, hCcard] at hsign; simpa using congrArg (fun u : ℤˣ ↦ (u : ℤ)) hsign
  have hperm_sign : (Equiv.Perm.sign σ'.perm : ℤ) =
      (Equiv.Perm.sign σ.perm : ℤ) * (Equiv.Perm.sign c : ℤ) := by
    rcases hdich with hl | hr
    · have hpeq : σ'.perm = σ.perm * c := by
        ext i; rw [Equiv.Perm.mul_apply, σ'.coe_perm_apply, σ.coe_perm_apply]
        by_cases hi : i ∈ C
        · obtain ⟨r, rfl⟩ := (hCmem i).mp hi; rw [hc_apply r, reverseCycle_apply,
            ite_eq_left_iff.mpr (fun h ↦ (h hi).elim), orientTail_flip_of_isLink
            ((isLink_petrieGraphOfEndpoints_iff _ _ _ _).mp (hlink r)) (hl r), hl _]
        · rw [List.formPerm_apply_of_notMem ((hc_mem i).not.mpr hi), reverseCycle_apply,
            ite_eq_right_iff.mpr (fun h ↦ (hi h).elim)]
      simp [hpeq]
    · have hpeq : σ'.perm * c = σ.perm := by
        ext i; rw [Equiv.Perm.mul_apply, σ'.coe_perm_apply, σ.coe_perm_apply]
        by_cases hi : i ∈ C
        · obtain ⟨r, rfl⟩ := (hCmem i).mp hi; rw [hc_apply r, reverseCycle_apply,
            ite_eq_left_iff.mpr (fun h ↦ (h ((hCmem _).mpr ⟨_, rfl⟩)).elim),
            orientTail_flip_of_isLink
              ((isLink_petrieGraphOfEndpoints_iff _ _ _ _).mp (hlink _).symm) (hr _), hr r]
        · rw [List.formPerm_apply_of_notMem ((hc_mem i).not.mpr hi), reverseCycle_apply,
            ite_eq_right_iff.mpr (fun h ↦ (hi h).elim)]
      have hmul : (Equiv.Perm.sign σ'.perm : ℤ) * (Equiv.Perm.sign c : ℤ) =
          (Equiv.Perm.sign σ.perm : ℤ) := by rw [← Units.val_mul, ← Equiv.Perm.sign_mul, hpeq]
      have hsq : (Equiv.Perm.sign c : ℤ) * (Equiv.Perm.sign c : ℤ) = 1 := by
        rw [← Units.val_mul, Int.units_mul_self]; rfl
      rw [← hmul, mul_assoc, hsq, mul_one]
  rw [weight, weight, pow_add, pow_add, hpow_size, σ'.neg_one_pow_invCount_eq_sign,
    σ.neg_one_pow_invCount_eq_sign, hperm_sign, hc_sign]
  have hsqk : (-1 : ℤ) ^ k * (-1 : ℤ) ^ k = 1 := by
    rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  rw [show (-1 : ℤ) ^ k * (-1 : ℤ) ^ σ.size * ((Equiv.Perm.sign σ.perm : ℤ) * -(-1 : ℤ) ^ k) =
    -((-1 : ℤ) ^ k * (-1 : ℤ) ^ k) * ((-1 : ℤ) ^ σ.size * (Equiv.Perm.sign σ.perm : ℤ)) by ring,
    hsqk, neg_mul, one_mul]

end GoodOrientation

/-- Any avoid-last cycle in `petrieGraphOfEndpoints ep` forces the weighted sum to vanish. -/
theorem sum_weight_eq_zero_of_isCycleEdgeSet {n : ℕ}
    {ep : Fin n → Fin (n + 1) × Fin (n + 1)} {C : Finset (Fin n)} (hC : IsCycleEdgeSet ep C) :
    (∑ σ : GoodOrientation ep, σ.weight) = 0 :=
  sum_involution (fun σ _ ↦ GoodOrientation.reverseCycle hC σ)
    (fun σ _ ↦ by rw [GoodOrientation.weight_reverseCycle, add_neg_cancel])
    (fun σ _ _ ↦ GoodOrientation.reverseCycle_ne hC σ) (fun _ _ ↦ mem_univ _)
    (fun σ _ ↦ GoodOrientation.reverseCycle_reverseCycle hC σ)

/-- **Gordon--Wilkinson Theorem (Endpoint-Parameterized Form)**: `det(v[a_i, b_i]) ≠ 0` if and
only if `petrieGraphOfEndpoints ep` is a tree. -/
theorem det_intervalVec_ne_zero_iff_isTree {n : ℕ}
    (ep : Fin n → Fin (n + 1) × Fin (n + 1)) :
    (Matrix.of fun i j ↦ intervalVec (ep i).1 (ep i).2 j).det ≠ 0 ↔
      (petrieGraphOfEndpoints ep).IsTree := by
  rw [det_intervalVec_eq_sum_goodOrientation]; constructor
  · intro hne; by_contra hnot; apply hne
    by_cases hcard0 : Fintype.card (GoodOrientation ep) = 0
    · have : IsEmpty (GoodOrientation ep) := Fintype.card_eq_zero_iff.mp hcard0; simp
    · obtain ⟨_, hother, -⟩ := card_goodOrientation_ne_zero_spec ep hcard0
      obtain ⟨C₀, hC₀⟩ : ∃ C : (petrieGraphOfEndpoints ep).ConnectedComponent,
          C ≠ (petrieGraphOfEndpoints ep).connectedComponentOf (Fin.last n)
            (vertexSet_petrieGraphOfEndpoints ep ▸ Set.mem_univ (Fin.last n)) := by
        by_contra hall; push Not at hall
        have := Fintype.ofFinite (petrieGraphOfEndpoints ep).ConnectedComponent
        have h1 : (petrieGraphOfEndpoints ep).componentCount = 1 := by
          rw [Graph.componentCount_def, Nat.card_eq_fintype_card, Fintype.card_eq_one_iff]
          exact ⟨_, hall⟩
        exact hnot (Graph.isTree_iff_connected_and_ncard_vertexSet_eq.mpr
          ⟨Graph.componentCount_eq_one_iff.mp h1, by simp [Set.ncard_univ]⟩)
      have hnotF : ¬ C₀.1.IsForest := by
        have hV : Finite V(C₀.1) := Set.Finite.to_subtype (Set.toFinite _)
        have hE : Finite E(C₀.1) := Set.Finite.to_subtype (Set.toFinite _)
        rw [← @Graph.cyclomaticNumber_eq_zero_iff_isForest _ _ C₀.1 hV hE, (hother C₀ hC₀).1]
        exact Nat.one_ne_zero
      rw [Graph.isForest_def] at hnotF; push Not at hnotF
      obtain ⟨u, p, hp⟩ := hnotF; let p' := p.mapLe C₀.property.le
      have hpos : 0 < p.length :=
        Nat.pos_of_ne_zero fun hz ↦ hp.not_nil (Graph.Walk.length_eq_zero_iff.mp hz)
      have hlast : Fin.last n ∉ p'.support := fun hm ↦ hC₀ <| C₀.eq_connectedComponentOf <|
        p.support_subset_vertexSet_of_pos hpos (Fin.last n) (by simpa [p'] using hm)
      exact sum_weight_eq_zero_of_isCycleEdgeSet
        (isCycleEdgeSet_of_walk_isCycle (hp.mapLe C₀.property.le) hlast)
  · intro hT
    have hcard1 := card_goodOrientation_eq_one_of_isTree ep hT
    obtain ⟨σ⟩ := Fintype.card_pos_iff.mp (hcard1 ▸ Nat.zero_lt_one)
    have : Subsingleton (GoodOrientation ep) := Fintype.card_le_one_iff_subsingleton.mp hcard1.le
    rw [Fintype.sum_subsingleton _ σ, GoodOrientation.weight]
    rcases Nat.even_or_odd (σ.size + σ.invCount) with h | h <;> simp [h.neg_one_pow]

/-- **Gordon--Wilkinson Theorem**: a square Petrie matrix has nonzero determinant if and only if
`petrieGraph P` is a tree. -/
theorem det_petrieMatrix_ne_zero_iff_isTree {n : ℕ} {P : Matrix (Fin n) (Fin n) ℤ}
    (hP : IsPetrieMatrix P) : P.det ≠ 0 ↔ (petrieGraph P).IsTree := by
  have hM : P = Matrix.of fun i j ↦
      intervalVec (petrieMatrixEndpoints P i).1 (petrieMatrixEndpoints P i).2 j := by
    ext i j; exact (hP.intervalVec_petrieMatrixEndpoints i ▸ rfl)
  rw [petrieGraph_def]; conv_lhs => rw [hM]
  exact det_intervalVec_ne_zero_iff_isTree (petrieMatrixEndpoints P)

/-- Every square Petrie matrix has determinant `-1`, `0`, or `1`. -/
theorem det_petrieMatrix_mem_neg_one_zero_one {n : ℕ} {P : Matrix (Fin n) (Fin n) ℤ}
    (hP : IsPetrieMatrix P) : P.det = -1 ∨ P.det = 0 ∨ P.det = 1 := by
  by_cases hT : (petrieGraph P).IsTree
  · rw [petrieGraph_def] at hT
    have hcard1 := card_goodOrientation_eq_one_of_isTree (petrieMatrixEndpoints P) hT
    obtain ⟨σ⟩ := Fintype.card_pos_iff.mp (hcard1 ▸ Nat.zero_lt_one)
    have : Subsingleton (GoodOrientation (petrieMatrixEndpoints P)) :=
      Fintype.card_le_one_iff_subsingleton.mp hcard1.le
    rw [det_petrieMatrix_eq_weight_of_subsingleton hP σ, GoodOrientation.weight]
    rcases Nat.even_or_odd (σ.size + σ.invCount) with h | h <;>
      [exact Or.inr (Or.inr h.neg_one_pow); exact Or.inl h.neg_one_pow]
  · exact Or.inr (Or.inl (not_not.mp (mt (det_petrieMatrix_ne_zero_iff_isTree hP).mp hT)))

end CycleInvolutionAndMainTheorems

section NonVacuityWitnesses
/-! ### Non-Vacuity Witnesses -/

/-- Positive non-vacuity witness: a `3 × 3` totally Petrie tree matrix with determinant `-1`. -/
theorem exists_totallyPetrie_tree_det_neg_one :
    ∃ P : Matrix (Fin 3) (Fin 3) ℤ,
      IsTotallyPetrie P ∧ IsPetrieMatrix P ∧ (petrieGraph P).IsTree ∧ P.det = -1 := by
  let P : Matrix (Fin 3) (Fin 3) ℤ :=
    Matrix.of fun i j ↦ if (i.1 = 0 ∧ j.1 = 2) ∨ (i.1 = 2 ∧ j.1 = 0) then 0 else 1
  have hTP : IsTotallyPetrie P := by
    refine ⟨fun i j ↦ by dsimp [P]; split_ifs <;> simp, fun i j h0 ↦ ?_⟩
    fin_cases i <;> fin_cases j <;> simp [P] at h0
    · left; intro i' hi' j' hj'; fin_cases i' <;> fin_cases j' <;> simp_all [P]
    · right; intro i' hi' j' hj'; fin_cases i' <;> fin_cases j' <;> simp_all [P]
  have hP := hTP.isPetrieMatrix; have hdet : P.det = -1 := by rw [Matrix.det_fin_three]; simp [P]
  exact ⟨P, hTP, hP, (det_petrieMatrix_ne_zero_iff_isTree hP).mp (by rw [hdet]; decide), hdet⟩

/-- Non-vacuity witness for a disconnected unicyclic Petrie graph with two cancelling
orientations (`P.det = 0`). -/
theorem exists_totallyPetrie_two_goodOrientations_cancel :
    ∃ P : Matrix (Fin 2) (Fin 2) ℤ,
      IsTotallyPetrie P ∧ IsPetrieMatrix P ∧ ¬ (petrieGraph P).IsTree ∧
        Fintype.card (GoodOrientation (petrieMatrixEndpoints P)) = 2 ∧
        P.det = 0 ∧ ∑ σ : GoodOrientation (petrieMatrixEndpoints P), σ.weight = 0 := by
  let P : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of fun _ j ↦ if j = 0 then 1 else 0
  have hTP : IsTotallyPetrie P := by
    refine ⟨fun i j ↦ by dsimp [P]; split_ifs <;> simp, fun i j h0 ↦ ?_⟩
    fin_cases i <;> fin_cases j <;> simp [P] at h0 <;>
      (left; intro i' hi' j' hj'; fin_cases i' <;> fin_cases j' <;> simp_all [P])
  have hP := hTP.isPetrieMatrix; have hdet : P.det = 0 := by rw [Matrix.det_fin_two]; simp [P]
  have hnT : ¬ (petrieGraph P).IsTree := fun hT ↦
    (det_petrieMatrix_ne_zero_iff_isTree hP).mpr hT hdet
  have hep : petrieMatrixEndpoints P = fun _ ↦ (0, 1) := by
    funext i; refine petrieMatrixEndpoints_eq_of_lt P i (by decide) (funext fun j ↦ ?_)
    fin_cases j <;> simp [P, intervalVec_def]
  have hcard : Fintype.card (GoodOrientation (petrieMatrixEndpoints P)) = 2 := by
    rw [hep]
    let inv (b : Bool) : GoodOrientation (fun _ : Fin 2 ↦ ((0 : Fin 3), (1 : Fin 3))) :=
      ⟨fun i ↦ if i = 0 then b else !b, ⟨fun i ↦ by fin_cases i <;> cases b <;> decide,
        fun i j hij ↦ by fin_cases i <;> fin_cases j <;> cases b <;> simp_all⟩⟩
    exact Fintype.card_congr (⟨fun σ ↦ σ.1 0, inv, fun σ ↦ Subtype.ext (funext fun i ↦ by
      have hne : orientTail ((0 : Fin 3), (1 : Fin 3)) (σ.1 0) ≠
          orientTail ((0 : Fin 3), (1 : Fin 3)) (σ.1 1) :=
        fun h ↦ (by decide : (0 : Fin 2) ≠ 1) (σ.2.2 h)
      fin_cases i <;> cases h0 : σ.1 0 <;> cases h1 : σ.1 1 <;> simp_all [inv]),
      fun _ ↦ rfl⟩ : GoodOrientation (fun _ : Fin 2 ↦ ((0 : Fin 3), (1 : Fin 3))) ≃ Bool)
  exact ⟨P, hTP, hP, hnT, hcard, hdet, (det_petrieMatrix_eq_sum_goodOrientation hP).symm.trans hdet⟩

end NonVacuityWitnesses

end Papers.arxiv_2509_16872
