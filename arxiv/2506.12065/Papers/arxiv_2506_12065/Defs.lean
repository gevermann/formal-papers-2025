module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jessie Pitsillides, "Segre Characteristic
   Equivalence", arXiv:2506.12065 (v1), https://arxiv.org/abs/2506.12065v1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Enumerative.ColoredPartition
public import PaperLib.Combinatorics.Enumerative.WeightedPartition
public import PaperLib.LinearAlgebra.JordanNormalForm.Decomposition
public import PaperLib.RepresentationTheory.NilpotentOrbit.Partition
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Definitions for Segre Characteristic Equivalence

Core definitions and basic API for *Segre Characteristic Equivalence*
(Jessie Pitsillides, `arXiv:2506.12065v1`, Section 1):

- `Papers.arxiv_2506_12065.SegreCharacteristic` and
  `Papers.arxiv_2506_12065.jordanBlockPartition`: the multiset of Jordan block-size partitions
  grouped by distinct eigenvalue for an $n \times n$ matrix, whose block sizes sum to $n$, and its
  constituent Jordan-block-size partition across all eigenvalues.
- `Papers.arxiv_2506_12065.hasProd_partitionSeries`,
  `Papers.arxiv_2506_12065.partitionSeries_eq_tprod`,
  `Papers.arxiv_2506_12065.partitionOfPartition`, and
  `Papers.arxiv_2506_12065.partitionOfPartitionSeries`: the Euler product generating series
  $\prod_{k=1}^\infty (1 - X^k)^{-1}$ for $p(n)$, the partition-of-partitions counting function
  $P(n)$ (OEIS A001970), and its formal generating series $\prod_{k=1}^\infty (1 - X^k)^{-p(k)}$.
- `Papers.arxiv_2506_12065.rankPattern`, `Papers.arxiv_2506_12065.nullityPattern`,
  `Papers.arxiv_2506_12065.nullityGrowth`, and
  `Papers.arxiv_2506_12065.rankPattern_eq_of_stabilizes`: the rank sequence $R_A(\lambda, k)$,
  nullity sequence $Q_A(\lambda, k) = n - R_A(\lambda, k)$, nullity growth sequence
  $q_A(\lambda, k) = Q_A(\lambda, k + 1) - Q_A(\lambda, k)$, and stabilization of $R_A(\lambda, k)$
  over any field $K$.
- `Papers.arxiv_2506_12065.jordanBlockPartitionFromRank`,
  `Papers.arxiv_2506_12065.segreCharacteristic`, and
  `Papers.arxiv_2506_12065.segreCharacteristicOfJordanBlocks`: extraction of the Jordan block
  partition for each eigenvalue via conjugation of the nullity growth sequence, assembly of the
  Segre characteristic of $A$, and direct construction of a Segre characteristic from Jordan
  Canonical Form blocks.
- `Papers.arxiv_2506_12065.SegreEquiv` and `Papers.arxiv_2506_12065.segreSetoid`: Segre
  equivalence of $n \times n$ matrices.

## Source correspondence
- `MAIN.tex`, Section 1 (`lines 227–248`):
  definitions of matrix similarity (`Matrix.IsSimilar`), Segre characteristic
  (`SegreCharacteristic`, `segreCharacteristic`, `segreCharacteristicOfJordanBlocks`,
  `jordanBlockPartition`), Segre equivalence (`SegreEquiv`), partition function $p(n)$
  (`Fintype.card (Nat.Partition n)`, `hasProd_partitionSeries`), partition-of-partitions function
  $P(n)$ (`partitionOfPartition`), generating functions (`partitionOfPartitionSeries`), and rank
  pattern $R_A(\lambda)$ (`rankPattern`, `rankPatternList`, `rankPattern_eq_of_stabilizes`).

## Formalization Notes
None.
-/

public section

namespace Papers.arxiv_2506_12065

open scoped Finset PowerSeries PowerSeries.WithPiTopology

/-! ### 1. Segre characteristics and partitions of partitions -/

/-- A **Segre characteristic** of dimension `n` is a finite multiset of integer partitions
`(m, μ)` of positive integers `m > 0` (representing the Jordan block sizes associated with each
distinct eigenvalue) whose sizes `m` sum to `n`. -/
@[ext]
structure SegreCharacteristic (n : ℕ) where
  /-- The multiset of eigenvalue-grouped Jordan block-size partitions `(m, μ)`. -/
  parts : Multiset (Σ m : ℕ, Nat.Partition m)
  /-- Every eigenvalue group has strictly positive algebraic multiplicity `m > 0`. -/
  parts_pos : ∀ {x}, x ∈ parts → 0 < x.1
  /-- The algebraic multiplicities across all distinct eigenvalues sum to `n`. -/
  parts_sum : (parts.map Sigma.fst).sum = n

instance instDecidableEqSegreCharacteristic (n : ℕ) :
    DecidableEq (SegreCharacteristic n) := fun S₁ S₂ ↦
  decidable_of_iff (S₁.parts = S₂.parts) SegreCharacteristic.ext_iff.symm

/-- For `n = 0`, the unique Segre characteristic is the empty multiset. -/
@[expose] def SegreCharacteristic.empty : SegreCharacteristic 0 where
  parts := 0
  parts_pos hx := by simp at hx
  parts_sum := rfl

@[simp]
theorem SegreCharacteristic.empty_parts : SegreCharacteristic.empty.parts = 0 := rfl

theorem SegreCharacteristic.eq_empty (S : SegreCharacteristic 0) :
    S = SegreCharacteristic.empty := by
  refine SegreCharacteristic.ext (Multiset.ext.mpr fun x ↦ ?_)
  have hsum := S.parts_sum
  rw [Multiset.sum_eq_zero_iff] at hsum
  have hnot : x ∉ S.parts := by
    intro hx
    have h0 := hsum x.1 (Multiset.mem_map.mpr ⟨x, hx, rfl⟩)
    exact (S.parts_pos hx).ne' h0
  simp [Multiset.count_eq_zero.mpr hnot]

instance instUniqueSegreCharacteristicZero : Unique (SegreCharacteristic 0) where
  default := SegreCharacteristic.empty
  uniq := SegreCharacteristic.eq_empty

/-- The constituent Jordan block-size partition of `n` obtained from a Segre characteristic by
forgetting eigenvalue grouping. -/
@[expose] def jordanBlockPartition {n : ℕ} (S : SegreCharacteristic n) : Nat.Partition n where
  parts := S.parts.bind fun x ↦ x.2.parts
  parts_pos hp := by
    rcases Multiset.mem_bind.mp hp with ⟨x, _, hpx⟩
    exact x.2.parts_pos hpx
  parts_sum := by
    rw [Multiset.sum_bind]
    have hmap : (S.parts.map fun x ↦ x.2.parts.sum) = S.parts.map Sigma.fst :=
      Multiset.map_congr rfl fun x _ ↦ x.2.parts_sum
    rw [hmap, S.parts_sum]

@[simp]
theorem jordanBlockPartition_parts {n : ℕ} (S : SegreCharacteristic n) :
    (jordanBlockPartition S).parts = S.parts.bind fun x ↦ x.2.parts := rfl

/-- Explicit equivalence between `SegreCharacteristic n` and colored partitions of `n` where
parts of size `k` have `p(k) = Fintype.card (Nat.Partition k)` colors. -/
noncomputable def segreCharacteristicEquivColoredPartition (n : ℕ) :
    SegreCharacteristic n ≃
      Combinatorics.ColoredPartition (fun k ↦ Fintype.card k.Partition) n where
  toFun S :=
    { parts := S.parts.map fun x ↦ (x.1, (Fintype.equivFin x.1.Partition x.2).1)
      parts_pos := by
        intro p hp
        rcases Multiset.mem_map.mp hp with ⟨x, hx, rfl⟩
        exact S.parts_pos hx
      parts_color := by
        intro p hp
        rcases Multiset.mem_map.mp hp with ⟨x, _, rfl⟩
        exact (Fintype.equivFin x.1.Partition x.2).2
      parts_sum := by
        rw [Multiset.map_map]
        simpa [Function.comp_def] using S.parts_sum }
  invFun Λ :=
    { parts := Λ.parts.map fun (p : ℕ × ℕ) ↦
        if hp : p.2 < Fintype.card p.1.Partition then
          ⟨p.1, (Fintype.equivFin p.1.Partition).symm ⟨p.2, hp⟩⟩
        else
          ⟨1, default⟩
      parts_pos := by
        intro x hx
        rcases Multiset.mem_map.mp hx with ⟨p, hp, rfl⟩
        split_ifs with hlt
        · exact Λ.parts_pos hp
        · exact Nat.one_pos
      parts_sum := by
        rw [Multiset.map_map]
        have hfst :
            Λ.parts.map (Sigma.fst ∘ fun (p : ℕ × ℕ) ↦
              if hp : p.2 < Fintype.card p.1.Partition then
                (⟨p.1, (Fintype.equivFin p.1.Partition).symm ⟨p.2, hp⟩⟩ :
                  Σ m : ℕ, Nat.Partition m)
              else ⟨1, default⟩) = Λ.parts.map Prod.fst := by
          refine Multiset.map_congr rfl fun p hp ↦ ?_
          dsimp only [Function.comp_apply]
          split_ifs with hlt
          · rfl
          · exact False.elim (hlt (Λ.parts_color hp))
        rw [hfst]
        exact Λ.parts_sum }
  left_inv S := by
    refine SegreCharacteristic.ext ?_
    dsimp only
    rw [Multiset.map_map]
    conv_rhs => rw [← Multiset.map_id S.parts]
    refine Multiset.map_congr rfl fun x _ ↦ ?_
    dsimp only [Function.comp_apply]
    split_ifs with hlt
    · exact Sigma.ext rfl (heq_of_eq (Equiv.symm_apply_apply _ _))
    · exact False.elim (hlt (Fintype.equivFin x.1.Partition x.2).2)
  right_inv Λ := by
    refine Combinatorics.ColoredPartition.ext ?_
    dsimp only
    rw [Multiset.map_map]
    conv_rhs => rw [← Multiset.map_id Λ.parts]
    refine Multiset.map_congr rfl fun p hp ↦ ?_
    dsimp only [Function.comp_apply]
    by_cases hlt : p.2 < Fintype.card p.1.Partition
    · have hq :
          (if hp : p.2 < Fintype.card p.1.Partition then
            (⟨p.1, (Fintype.equivFin p.1.Partition).symm ⟨p.2, hp⟩⟩ : Σ m : ℕ, Nat.Partition m)
          else ⟨1, default⟩) =
          ⟨p.1, (Fintype.equivFin p.1.Partition).symm ⟨p.2, hlt⟩⟩ := by simp [hlt]
      rw [hq]
      simp
    · exact False.elim (hlt (Λ.parts_color hp))

noncomputable instance instFintypeSegreCharacteristic (n : ℕ) : Fintype (SegreCharacteristic n) :=
  Fintype.ofEquiv _ (segreCharacteristicEquivColoredPartition n).symm

/-- The **Partition of Partition Function** $P(n)$ (OEIS A001970), counting the number of
partitions of partitions of `n` (Euler transform of the integer partition function $p(k)$). -/
noncomputable def partitionOfPartition (n : ℕ) : ℕ :=
  Combinatorics.weightedPartitionCount (fun k ↦ Fintype.card k.Partition) n

theorem partitionOfPartition_def (n : ℕ) :
    partitionOfPartition n =
      Combinatorics.weightedPartitionCount (fun k ↦ Fintype.card k.Partition) n := by rfl

@[simp]
theorem partitionOfPartition_zero : partitionOfPartition 0 = 1 :=
  Combinatorics.weightedPartitionCount_zero _

/-- The formal generating series $\sum_{n=0}^\infty P(n) X^n$ of the partition-of-partitions
function. -/
noncomputable def partitionOfPartitionSeries (R : Type*) [Semiring R] : R⟦X⟧ :=
  PowerSeries.weightedPartitionSeries R (fun k ↦ Fintype.card k.Partition)

theorem partitionOfPartitionSeries_def (R : Type*) [Semiring R] :
    partitionOfPartitionSeries R =
      PowerSeries.weightedPartitionSeries R (fun k ↦ Fintype.card k.Partition) := by rfl

@[simp]
theorem coeff_partitionOfPartitionSeries (R : Type*) [Semiring R] (n : ℕ) :
    PowerSeries.coeff n (partitionOfPartitionSeries R) = (partitionOfPartition n : R) := by
  rw [partitionOfPartitionSeries_def, partitionOfPartition_def]
  exact PowerSeries.coeff_weightedPartitionSeries R _ n

/-- Infinite Euler product identity for the integer partition generating series:
$\sum_{n=0}^\infty p(n) X^n = \prod_{k=1}^\infty (1 - X^k)^{-1}$. -/
theorem hasProd_partitionSeries (R : Type*) [CommRing R] [TopologicalSpace R] :
    HasProd (fun i : ℕ ↦
      (((PowerSeries.oneSubXPowUnit R (i + 1) i.succ_ne_zero)⁻¹ : R⟦X⟧ˣ) : R⟦X⟧))
      (Nat.Partition.partitionSeries R) := by
  rw [← PowerSeries.weightedPartitionSeries_const_one R]
  simpa only [pow_one] using PowerSeries.hasProd_weightedPartitionSeries (R := R) (fun _ ↦ 1)

/-- Infinite product identity
$\sum_{n=0}^\infty p(n) X^n = \prod_{k=1}^\infty (1 - X^k)^{-1}$. -/
theorem partitionSeries_eq_tprod (R : Type*) [CommRing R] [TopologicalSpace R] [T2Space R] :
    Nat.Partition.partitionSeries R = ∏' i : ℕ,
      (((PowerSeries.oneSubXPowUnit R (i + 1) i.succ_ne_zero)⁻¹ : R⟦X⟧ˣ) : R⟦X⟧) := by
  rw [← PowerSeries.weightedPartitionSeries_const_one R]
  simpa only [pow_one] using PowerSeries.weightedPartitionSeries_eq_tprod (R := R) (fun _ ↦ 1)

/-- Infinite Euler product identity for the partition-of-partitions generating series:
$\sum_{n=0}^\infty P(n) X^n = \prod_{k=1}^\infty (1 - X^k)^{-p(k)}$. -/
theorem hasProd_partitionOfPartitionSeries (R : Type*) [CommRing R] [TopologicalSpace R] :
    HasProd (fun i : ℕ ↦
      (((PowerSeries.oneSubXPowUnit R (i + 1) i.succ_ne_zero)⁻¹ ^
        Fintype.card (i + 1).Partition : R⟦X⟧ˣ) : R⟦X⟧))
      (partitionOfPartitionSeries R) := by
  rw [partitionOfPartitionSeries_def]
  exact PowerSeries.hasProd_weightedPartitionSeries (fun k ↦ Fintype.card k.Partition)

/-- Infinite product identity
$\sum_{n=0}^\infty P(n) X^n = \prod_{k=1}^\infty (1 - X^k)^{-p(k)}$. -/
theorem partitionOfPartitionSeries_eq_tprod (R : Type*) [CommRing R] [TopologicalSpace R]
    [T2Space R] :
    partitionOfPartitionSeries R = ∏' i : ℕ,
      (((PowerSeries.oneSubXPowUnit R (i + 1) i.succ_ne_zero)⁻¹ ^
        Fintype.card (i + 1).Partition : R⟦X⟧ˣ) : R⟦X⟧) := by
  rw [partitionOfPartitionSeries_def]
  exact PowerSeries.weightedPartitionSeries_eq_tprod (fun k ↦ Fintype.card k.Partition)

/-! ### 2. Rank pattern, nullity pattern, nullity growth, and Segre characteristic of a matrix -/

section MatrixPatterns

variable {n : ℕ} {K : Type*} [Field K]

/-- The $k$-th entry $R_A(\lambda, k) := \mathrm{rank}((A - \lambda I)^k)$ of the **Rank Pattern**
of a square matrix $A \in M_n(K)$ with respect to $\lambda \in K$. -/
noncomputable def rankPattern (A : Matrix (Fin n) (Fin n) K) (lam : K) (k : ℕ) : ℕ :=
  Module.finrank K
    (LinearMap.range (((A - algebraMap K (Matrix (Fin n) (Fin n) K) lam) ^ k).mulVecLin))

theorem rankPattern_def (A : Matrix (Fin n) (Fin n) K) (lam : K) (k : ℕ) :
    rankPattern A lam k = Module.finrank K
      (LinearMap.range (((A - algebraMap K (Matrix (Fin n) (Fin n) K) lam) ^ k).mulVecLin)) := by
  rfl

/-- The finite rank pattern list $[R_A(\lambda, 0), R_A(\lambda, 1), \dots, R_A(\lambda, n)]$,
capturing the entire rank pattern up to stabilization at $k = n$. -/
noncomputable def rankPatternList (A : Matrix (Fin n) (Fin n) K) (lam : K) : List ℕ :=
  (List.range (n + 1)).map (rankPattern A lam)

theorem rankPatternList_def (A : Matrix (Fin n) (Fin n) K) (lam : K) :
    rankPatternList A lam = (List.range (n + 1)).map (rankPattern A lam) := by rfl

/-- The $k$-th entry $Q_A(\lambda, k) := n - R_A(\lambda, k)$ of the **Nullity Pattern** of $A$
with respect to $\lambda$. -/
noncomputable def nullityPattern (A : Matrix (Fin n) (Fin n) K) (lam : K) (k : ℕ) : ℕ :=
  n - rankPattern A lam k

theorem nullityPattern_def (A : Matrix (Fin n) (Fin n) K) (lam : K) (k : ℕ) :
    nullityPattern A lam k = n - rankPattern A lam k := by rfl

/-- By the rank-nullity theorem, `nullityPattern A lam k` equals the dimension of
$\ker((A - \lambda I)^k)$. -/
theorem nullityPattern_eq_finrank_ker (A : Matrix (Fin n) (Fin n) K) (lam : K) (k : ℕ) :
    nullityPattern A lam k =
      Module.finrank K
        (LinearMap.ker (((A - algebraMap K (Matrix (Fin n) (Fin n) K) lam) ^ k).mulVecLin)) := by
  have hrk := LinearMap.finrank_range_add_finrank_ker
    (((A - algebraMap K (Matrix (Fin n) (Fin n) K) lam) ^ k).mulVecLin)
  rw [Module.finrank_fin_fun K] at hrk
  rw [nullityPattern_def, rankPattern_def]
  omega

@[simp]
theorem rankPattern_zero (A : Matrix (Fin n) (Fin n) K) (lam : K) :
    rankPattern A lam 0 = n := by
  rw [rankPattern_def, pow_zero]
  have hrange : LinearMap.range ((1 : Matrix (Fin n) (Fin n) K).mulVecLin) = ⊤ := by
    rw [LinearMap.range_eq_top]
    intro v
    exact ⟨v, by simp⟩
  rw [hrange, finrank_top, Module.finrank_fin_fun]

@[simp]
theorem nullityPattern_zero (A : Matrix (Fin n) (Fin n) K) (lam : K) :
    nullityPattern A lam 0 = 0 := by
  rw [nullityPattern_def, rankPattern_zero, Nat.sub_self]

theorem nullityPattern_le (A : Matrix (Fin n) (Fin n) K) (lam : K) (k : ℕ) :
    nullityPattern A lam k ≤ n :=
  Nat.sub_le n _

theorem rankPattern_le (A : Matrix (Fin n) (Fin n) K) (lam : K) (k : ℕ) :
    rankPattern A lam k ≤ n := by
  have hrk := LinearMap.finrank_range_add_finrank_ker
    (((A - algebraMap K (Matrix (Fin n) (Fin n) K) lam) ^ k).mulVecLin)
  rw [Module.finrank_fin_fun K] at hrk
  rw [rankPattern_def]
  omega

theorem rankPattern_eq_sub_nullityPattern (A : Matrix (Fin n) (Fin n) K) (lam : K) (k : ℕ) :
    rankPattern A lam k = n - nullityPattern A lam k := by
  have hr := rankPattern_le A lam k
  rw [nullityPattern_def]
  omega

theorem nullityPattern_mono (A : Matrix (Fin n) (Fin n) K) (lam : K) :
    Monotone (nullityPattern A lam) := by
  intro a b hab
  rw [nullityPattern_eq_finrank_ker, nullityPattern_eq_finrank_ker]
  refine Submodule.finrank_mono fun v hv ↦ ?_
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hv ⊢
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hab
  rw [Nat.add_comm, pow_add, ← Matrix.mulVec_mulVec, hv, Matrix.mulVec_zero]

theorem rankPattern_anti (A : Matrix (Fin n) (Fin n) K) (lam : K) :
    Antitone (rankPattern A lam) := by
  intro a b hab
  have hmono := nullityPattern_mono A lam hab
  have ha := rankPattern_le A lam a
  have hb := rankPattern_le A lam b
  rw [nullityPattern_def, nullityPattern_def] at hmono
  omega

/-- Once two consecutive terms of the rank pattern agree, the rank pattern stabilizes for all
larger exponents over any field $K$. -/
theorem rankPattern_eq_of_stabilizes (A : Matrix (Fin n) (Fin n) K) (lam : K) {m : ℕ}
    (hstab : rankPattern A lam m = rankPattern A lam (m + 1)) {k : ℕ} (hk : m ≤ k) :
    rankPattern A lam k = rankPattern A lam m := by
  let B : Matrix (Fin n) (Fin n) K := A - algebraMap K (Matrix (Fin n) (Fin n) K) lam
  have hle : ∀ a b : ℕ, a ≤ b →
      LinearMap.ker ((B ^ a).mulVecLin) ≤ LinearMap.ker ((B ^ b).mulVecLin) := by
    intro a b hab v hv
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hv ⊢
    obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hab
    rw [Nat.add_comm, pow_add, ← Matrix.mulVec_mulVec, hv, Matrix.mulVec_zero]
  have hker_step :
      LinearMap.ker ((B ^ m).mulVecLin) = LinearMap.ker ((B ^ (m + 1)).mulVecLin) := by
    refine Submodule.eq_of_le_of_finrank_eq (hle m (m + 1) (Nat.le_add_right m 1)) ?_
    rw [← nullityPattern_eq_finrank_ker, ← nullityPattern_eq_finrank_ker,
      nullityPattern_def, nullityPattern_def, hstab]
  have hker_add : ∀ j : ℕ,
      LinearMap.ker ((B ^ (m + j)).mulVecLin) = LinearMap.ker ((B ^ m).mulVecLin) := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
        refine le_antisymm (fun v hv ↦ ?_) (hle m (m + (j + 1)) (Nat.le_add_right m (j + 1)))
        rw [← ih]
        have hv1 : (B ^ j).mulVec v ∈ LinearMap.ker ((B ^ (m + 1)).mulVecLin) := by
          rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, ← pow_add]
          have hpow : m + 1 + j = m + (j + 1) := by omega
          rw [hpow]
          exact hv
        rw [← hker_step, LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec,
          ← pow_add] at hv1
        exact hv1
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [rankPattern_eq_sub_nullityPattern, rankPattern_eq_sub_nullityPattern,
    nullityPattern_eq_finrank_ker, nullityPattern_eq_finrank_ker, hker_add j]

/-- The $k$-th entry $q_A(\lambda, k) := Q_A(\lambda, k + 1) - Q_A(\lambda, k)$ of the **Nullity
Growth Pattern** of $A$ with respect to $\lambda$ (indexing from $k = 0$ for the first step
$Q_1 - Q_0$). -/
noncomputable def nullityGrowth (A : Matrix (Fin n) (Fin n) K) (lam : K) (k : ℕ) : ℕ :=
  nullityPattern A lam (k + 1) - nullityPattern A lam k

theorem nullityGrowth_def (A : Matrix (Fin n) (Fin n) K) (lam : K) (k : ℕ) :
    nullityGrowth A lam k = nullityPattern A lam (k + 1) - nullityPattern A lam k := by rfl

theorem nullityGrowth_eq_rank_sub (A : Matrix (Fin n) (Fin n) K) (lam : K) (k : ℕ) :
    nullityGrowth A lam k = rankPattern A lam k - rankPattern A lam (k + 1) := by
  have h0 := rankPattern_le A lam k
  have h1 := rankPattern_le A lam (k + 1)
  have hm := nullityPattern_mono A lam (Nat.le_add_right k 1)
  rw [nullityGrowth_def, nullityPattern_def, nullityPattern_def] at *
  omega

/-- The finite list $[q_A(\lambda, 0), \dots, q_A(\lambda, n - 1)]$ of nullity growth increments,
whose positive entries form the nullity growth partition. -/
noncomputable def nullityGrowthList (A : Matrix (Fin n) (Fin n) K) (lam : K) : List ℕ :=
  (List.range n).map (nullityGrowth A lam)

theorem nullityGrowthList_def (A : Matrix (Fin n) (Fin n) K) (lam : K) :
    nullityGrowthList A lam = (List.range n).map (nullityGrowth A lam) := by rfl

theorem sum_nullityGrowthList (A : Matrix (Fin n) (Fin n) K) (lam : K) :
    (nullityGrowthList A lam).sum = nullityPattern A lam n := by
  rw [nullityGrowthList_def]
  have hsum : ∀ m : ℕ, ((List.range m).map (nullityGrowth A lam)).sum = nullityPattern A lam m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
        rw [List.range_succ, List.map_append, List.sum_append, ih, List.map_singleton,
          List.sum_singleton, nullityGrowth_def]
        have hm := nullityPattern_mono A lam (Nat.le_add_right m 1)
        omega
  exact hsum n

/-- The **nullity growth partition** of $Q_A(\lambda, n)$ obtained from the positive increments
$q_A(\lambda, k) = Q_A(\lambda, k + 1) - Q_A(\lambda, k)$. -/
noncomputable def nullityGrowthPartition (A : Matrix (Fin n) (Fin n) K) (lam : K) :
    Nat.Partition (nullityPattern A lam n) :=
  Nat.Partition.ofList (nullityGrowthList A lam) (sum_nullityGrowthList A lam)

theorem nullityGrowthPartition_def (A : Matrix (Fin n) (Fin n) K) (lam : K) :
    nullityGrowthPartition A lam =
      Nat.Partition.ofList (nullityGrowthList A lam) (sum_nullityGrowthList A lam) := by rfl

/-- The **Jordan block-size partition** for $\lambda$ determined by the rank pattern of $A$,
defined as the conjugate partition of `nullityGrowthPartition A lam`. -/
noncomputable def jordanBlockPartitionFromRank (A : Matrix (Fin n) (Fin n) K) (lam : K) :
    Nat.Partition (nullityPattern A lam n) :=
  (nullityGrowthPartition A lam).conjugate

theorem jordanBlockPartitionFromRank_def (A : Matrix (Fin n) (Fin n) K) (lam : K) :
    jordanBlockPartitionFromRank A lam = (nullityGrowthPartition A lam).conjugate := by rfl

/-- The finite set of eigenvalues of $A$ detected via positive stabilized nullity
`0 < nullityPattern A lam n` among the roots of the characteristic polynomial of $A$. -/
noncomputable def spectrumFinset (A : Matrix (Fin n) (Fin n) K) : Finset K :=
  let _ := Classical.decEq K
  A.charpoly.roots.toFinset.filter (fun lam ↦ 0 < nullityPattern A lam n)

theorem spectrumFinset_def [DecidableEq K] (A : Matrix (Fin n) (Fin n) K) :
    spectrumFinset A = A.charpoly.roots.toFinset.filter (fun lam ↦ 0 < nullityPattern A lam n) := by
  ext lam
  simp [spectrumFinset]

@[simp]
theorem mem_spectrumFinset (A : Matrix (Fin n) (Fin n) K) (lam : K) :
    lam ∈ spectrumFinset A ↔ lam ∈ A.charpoly.roots ∧ 0 < nullityPattern A lam n := by
  classical
  simp [spectrumFinset_def]

end MatrixPatterns

/-- The **Segre Characteristic** read directly from a Jordan Canonical Form with block sizes
`r : Fin p → ℕ` (all positive, summing to `n`) and eigenvalues `μ : Fin p → K`, grouping block
sizes by distinct eigenvalue. -/
noncomputable def segreCharacteristicOfJordanBlocks {p n : ℕ} {K : Type*}
    (r : Fin p → ℕ) (μ : Fin p → K) (hsum : ∑ i, r i = n) (hr : ∀ i, 0 < r i) :
    SegreCharacteristic n := by
  classical
  refine
    { parts := (Finset.univ.image μ).val.map fun lam ↦
        ⟨∑ i with μ i = lam, r i,
          Nat.Partition.ofSums _ ((Finset.univ.filter fun i : Fin p ↦ μ i = lam).val.map r) rfl⟩
      parts_pos := ?_
      parts_sum := ?_ }
  · intro x hx
    rcases Multiset.mem_map.mp hx with ⟨lam, hlam, rfl⟩
    rcases Finset.mem_image.mp (Finset.mem_def.mpr hlam) with ⟨i, _, hi⟩
    exact Finset.sum_pos (fun j _ ↦ hr j) ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
  · rw [Multiset.map_map]
    change ∑ lam ∈ Finset.univ.image μ, ∑ i with μ i = lam, r i = n
    rw [← Finset.sum_biUnion]
    · have huniv : (Finset.univ.image μ).biUnion
          (fun lam ↦ Finset.univ.filter (fun i : Fin p ↦ μ i = lam)) = Finset.univ := by
        ext i
        simp
      rw [huniv, hsum]
    · intro x _ y _ hxy
      rw [Function.onFun, Finset.disjoint_left]
      intro i hi1 hi2
      rw [Finset.mem_filter] at hi1 hi2
      exact hxy (hi1.2.symm.trans hi2.2)

theorem segreCharacteristicOfJordanBlocks_parts {p n : ℕ} {K : Type*} [DecidableEq K]
    (r : Fin p → ℕ) (μ : Fin p → K) (hsum : ∑ i, r i = n) (hr : ∀ i, 0 < r i) :
    (segreCharacteristicOfJordanBlocks r μ hsum hr).parts =
      (Finset.univ.image μ).val.map fun lam ↦
        ⟨∑ i with μ i = lam, r i,
          Nat.Partition.ofSums _ ((Finset.univ.filter fun i : Fin p ↦ μ i = lam).val.map r)
            rfl⟩ := by
  dsimp only [segreCharacteristicOfJordanBlocks]
  have hdec : Classical.decEq K = ‹DecidableEq K› := Subsingleton.elim _ _
  cases hdec
  rfl

section SegreDef

variable {n : ℕ} {K : Type*} [Field K] [IsAlgClosed K]

private lemma sum_nullityPattern_spectrumFinset (A : Matrix (Fin n) (Fin n) K) :
    ∑ lam ∈ spectrumFinset A, nullityPattern A lam n = n := by
  classical
  obtain ⟨p, r, μ, hsum, hr, hsim⟩ := Matrix.exists_isSimilar_jordanNormalMatrix A
  have hnull (lam : K) : nullityPattern A lam n = ∑ i with μ i = lam, r i := by
    rw [nullityPattern_eq_finrank_ker, hsim.finrank_ker_sub_pow_eq lam n,
      Matrix.finrank_ker_jordanNormalMatrix_sub_pow r μ hsum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hri : r i ≤ n := by
      calc
        r i ≤ ∑ j, r j := Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
        _ = n := hsum
    exact Nat.min_eq_right hri
  have hchar : A.charpoly = (Matrix.jordanNormalMatrix r μ hsum).charpoly := hsim.charpoly_eq
  have htri : (Matrix.jordanNormalMatrix r μ hsum).IsUpperTriangular :=
    Matrix.isUpperTriangular_jordanNormalMatrix r μ hsum
  have hspec : spectrumFinset A = Finset.univ.image μ := by
    ext lam
    rw [mem_spectrumFinset, Finset.mem_image, hnull]
    constructor
    · rintro ⟨_, hpos⟩
      rw [Finset.sum_pos_iff] at hpos
      rcases hpos with ⟨i, hi, _⟩
      exact ⟨i, Finset.mem_univ i, (Finset.mem_filter.mp hi).2⟩
    · rintro ⟨i, _, rfl⟩
      refine ⟨?_, ?_⟩
      · rw [hchar, Polynomial.mem_roots (Matrix.charpoly_monic _).ne_zero, Polynomial.IsRoot.def,
          Matrix.charpoly_of_isUpperTriangular _ htri, Polynomial.eval_prod]
        refine Finset.prod_eq_zero (i := Fin.cast hsum (finSigmaFinEquiv ⟨i, ⟨0, hr i⟩⟩))
          (Finset.mem_univ _) ?_
        have hdiag : Matrix.jordanNormalMatrix r μ hsum
            (Fin.cast hsum (finSigmaFinEquiv ⟨i, ⟨0, hr i⟩⟩))
            (Fin.cast hsum (finSigmaFinEquiv ⟨i, ⟨0, hr i⟩⟩)) = μ i := by
          rw [Matrix.jordanNormalMatrix_apply_same, Matrix.upperJordanBlock_apply]
          simp
        simp [hdiag]
      · exact Finset.sum_pos (fun j _ ↦ hr j) ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩⟩
  rw [hspec]
  simp_rw [hnull]
  rw [← Finset.sum_biUnion]
  · have huniv : (Finset.univ.image μ).biUnion (fun lam ↦ Finset.univ.filter (fun i ↦ μ i = lam)) =
        Finset.univ := by
      ext i
      simp
    rw [huniv, hsum]
  · intro x _ y _ hxy
    rw [Function.onFun, Finset.disjoint_left]
    intro i hi1 hi2
    rw [Finset.mem_filter] at hi1 hi2
    exact hxy (hi1.2.symm.trans hi2.2)

/-- The **Segre Characteristic** of a square matrix $A \in M_n(K)$ over an algebraically closed
field $K$, grouping the Jordan block-size partitions by distinct eigenvalue. -/
noncomputable def segreCharacteristic (A : Matrix (Fin n) (Fin n) K) : SegreCharacteristic n where
  parts := (spectrumFinset A).val.map fun lam ↦
    ⟨nullityPattern A lam n, jordanBlockPartitionFromRank A lam⟩
  parts_pos hx := by
    rcases Multiset.mem_map.mp hx with ⟨lam, hlam, rfl⟩
    exact (mem_spectrumFinset A lam).mp (Finset.mem_def.mpr hlam) |>.2
  parts_sum := by
    rw [Multiset.map_map]
    exact sum_nullityPattern_spectrumFinset A

theorem segreCharacteristic_def (A : Matrix (Fin n) (Fin n) K) :
    (segreCharacteristic A).parts = (spectrumFinset A).val.map fun lam ↦
      ⟨nullityPattern A lam n, jordanBlockPartitionFromRank A lam⟩ := by rfl

/-- Two matrices $A, B \in M_n(K)$ are **Segre Equivalent** if they have the same Segre
Characteristic. -/
@[expose] def SegreEquiv (A B : Matrix (Fin n) (Fin n) K) : Prop :=
  segreCharacteristic A = segreCharacteristic B

theorem segreEquiv_def (A B : Matrix (Fin n) (Fin n) K) :
    SegreEquiv A B = (segreCharacteristic A = segreCharacteristic B) := rfl

@[simp]
theorem segreEquiv_iff (A B : Matrix (Fin n) (Fin n) K) :
    SegreEquiv A B ↔ segreCharacteristic A = segreCharacteristic B := Iff.rfl

theorem SegreEquiv.refl (A : Matrix (Fin n) (Fin n) K) : SegreEquiv A A := rfl

theorem SegreEquiv.symm {A B : Matrix (Fin n) (Fin n) K} (h : SegreEquiv A B) :
    SegreEquiv B A := Eq.symm h

theorem SegreEquiv.trans {A B C : Matrix (Fin n) (Fin n) K}
    (hAB : SegreEquiv A B) (hBC : SegreEquiv B C) : SegreEquiv A C := Eq.trans hAB hBC

end SegreDef

/-- The equivalence relation (`Setoid`) of Segre Characteristic equivalence on $M_n(K)$. -/
@[expose] def segreSetoid (n : ℕ) (K : Type*) [Field K] [IsAlgClosed K] :
    Setoid (Matrix (Fin n) (Fin n) K) where
  r := SegreEquiv
  iseqv := ⟨SegreEquiv.refl, SegreEquiv.symm, SegreEquiv.trans⟩

end Papers.arxiv_2506_12065
