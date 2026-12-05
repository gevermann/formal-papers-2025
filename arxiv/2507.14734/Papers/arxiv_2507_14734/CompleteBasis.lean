module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Krishnaswami Alladi, "Basis partitions and
   their signature", arXiv:2507.14734, https://arxiv.org/abs/2507.14734. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_14734.SlidingBijection
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Complete Basis Partitions and Diagonal Hook Bijection into $D_3$

Formalizes the rank-difference characterization of complete basis partitions, properties of
primary partitions into distinct parts, their diagonal-hook-length bijection with partitions
having part differences at least $3$ ($D_3$), the sliding bijection with complete basis
partitions, and the signature-weighted polynomial identity connecting complete basis partitions
to $D_3$.

## Main declarations

- `Papers.«arxiv-2507.14734».isCompleteBasis_iff_rankDiff_ne_zero`,
  `Papers.«arxiv-2507.14734».isCompleteBasis_iff_succRank_ne_succ`: rank-difference and
  consecutive successive-rank characterizations of complete basis partitions.
- `Papers.«arxiv-2507.14734».IsPrimaryDistinct`,
  `Papers.«arxiv-2507.14734».card_ge_pentagonal_of_isPrimaryDistinct`,
  `Papers.«arxiv-2507.14734».mem_rightArm_of_isPrimaryDistinct`,
  `Papers.«arxiv-2507.14734».primaryDistinctEquivD3`: distinct-part primary partitions and
  their diagonal-hook bijection with $D_3$.
- `Papers.«arxiv-2507.14734».completeBasisEquivPrimarySlide`,
  `Papers.«arxiv-2507.14734».sum_completeBasis_z_pow_fixed_durfee`,
  `Papers.«arxiv-2507.14734».completeBasis_sig_poly`: sliding bijection and signature polynomial
  identities.

## Source correspondence

Corresponds to Section 8 (`eq:8.1` and combinatorial framework for `thm:7`, `thm:8`) of
K. Alladi, *Basis partitions and their signature* (`arXiv:2507.14734v2`).

## Formalization notes

None in this module; see `CompleteSeries.lean` and `Papers/arxiv-2507.14734/README.md`
(`## Formalization Notes`) for the Section 8 generating-function and Theorem 8 discrepancies.
-/

public section

namespace Papers.arxiv_2507_14734

open Finset
open scoped Papers.arxiv_2507_14734

/-! ### Helper Lemmas on Empty Diagrams -/

/-- The row-length list of the empty Young diagram is `[]`. -/
theorem bot_rowLens : (⊥ : YoungDiagram).rowLens = [] := by
  rw [List.eq_nil_iff_forall_not_mem]
  intro l hl
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hl
  have hp := YoungDiagram.pos_of_mem_rowLens ⊥ _ (List.getElem_mem hi)
  rw [YoungDiagram.get_rowLens] at hp
  exact YoungDiagram.notMem_bot (i, 0) (YoungDiagram.mem_iff_lt_rowLen.mpr hp)

/-- The Durfee right arm of the empty Young diagram is `⊥`. -/
theorem durfeeRightArm_bot : (⊥ : YoungDiagram).durfeeRightArm = ⊥ := by
  ext c
  simp only [YoungDiagram.mem_cells, YoungDiagram.mem_durfeeRightArm]
  exact ⟨fun h ↦ False.elim (YoungDiagram.notMem_bot _ h),
    fun h ↦ False.elim (YoungDiagram.notMem_bot _ h)⟩

/-- The Durfee bottom leg of the empty Young diagram is `⊥`. -/
theorem durfeeBottomLeg_bot : (⊥ : YoungDiagram).durfeeBottomLeg = ⊥ := by
  ext c
  simp only [YoungDiagram.mem_cells, YoungDiagram.mem_durfeeBottomLeg]
  exact ⟨fun h ↦ False.elim (YoungDiagram.notMem_bot _ h),
    fun h ↦ False.elim (YoungDiagram.notMem_bot _ h)⟩

/-! ### Characterization of Complete Basis Partitions -/

/-- A basis partition is complete if and only if every interior successive rank difference
$\delta_i$ ($i + 1 < k$) is nonzero. -/
theorem isCompleteBasis_iff_rankDiff_ne_zero {n : ℕ} {p : Nat.Partition n}
    (hp : IsBasisPartition p) :
    IsCompleteBasis p ↔
      ∀ i : Fin (YoungDiagram.ofPartition p).durfee,
        i.1 + 1 < (YoungDiagram.ofPartition p).durfee →
          rankDiff (YoungDiagram.ofPartition p) i ≠ 0 := by
  rw [isCompleteBasis_iff]
  set μ := YoungDiagram.ofPartition p
  have hdiag : IsBasisDiagram μ := (isBasisPartition_iff p).mp hp
  have hchar := (basisChar_iff μ).mp ((isBasisDiagram_iff_basisChar μ).mp hdiag)
  constructor
  · rintro ⟨_, hcomp⟩ i hi
    have hj : i.1 + 1 ∈ Finset.Ico 1 μ.durfee := Finset.mem_Ico.mpr ⟨by omega, hi⟩
    rw [rankDiff_eq_mult_sub]
    rcases hcomp (i.1 + 1) hj with hR | hB
    · have hRpos : 0 < rightColMult μ (i.1 + 1) := by
        rw [rightColMult_def]; exact List.count_pos_iff.mpr hR
      have hB0 : bottomRowMult μ (i.1 + 1) = 0 := by
        rw [bottomRowMult_def, List.count_eq_zero]; exact hchar _ hR
      omega
    · have hBpos : 0 < bottomRowMult μ (i.1 + 1) := by
        rw [bottomRowMult_def]; exact List.count_pos_iff.mpr hB
      have hR0 : rightColMult μ (i.1 + 1) = 0 := by
        rw [rightColMult_def, List.count_eq_zero]
        intro hR; exact hchar _ hR hB
      omega
  · intro hne
    refine ⟨hdiag, fun j hj ↦ ?_⟩
    rw [Finset.mem_Ico] at hj
    have hdiff := hne ⟨j - 1, by omega⟩ (by dsimp only; omega)
    change rankDiff μ ⟨j - 1, _⟩ ≠ 0 at hdiff
    rw [rankDiff_eq_mult_sub] at hdiff
    have hsub : j - 1 + 1 = j := by omega
    simp only [hsub] at hdiff
    by_cases hR : rightColMult μ j = 0
    · right
      have hBpos : 0 < bottomRowMult μ j := by omega
      rw [bottomRowMult_def] at hBpos
      exact List.count_pos_iff.mp hBpos
    · left
      have hRpos : 0 < rightColMult μ j := Nat.pos_of_ne_zero hR
      rw [rightColMult_def] at hRpos
      exact List.count_pos_iff.mp hRpos

/-- A basis partition is complete if and only if consecutive successive ranks $r_i$ and
$r_{i+1}$ are distinct for all $i + 1 < k$. -/
theorem isCompleteBasis_iff_succRank_ne_succ {n : ℕ} {p : Nat.Partition n}
    (hp : IsBasisPartition p) :
    IsCompleteBasis p ↔
      ∀ (i : Fin (YoungDiagram.ofPartition p).durfee)
        (hi : i.1 + 1 < (YoungDiagram.ofPartition p).durfee),
        succRank (YoungDiagram.ofPartition p) i ≠
          succRank (YoungDiagram.ofPartition p) ⟨i.1 + 1, hi⟩ := by
  rw [isCompleteBasis_iff_rankDiff_ne_zero hp]
  constructor
  · intro h i hi
    have hne := h i hi
    rw [rankDiff_def] at hne
    simp only [hi, ↓reduceDIte] at hne
    exact sub_ne_zero.mp hne
  · intro h i hi
    rw [rankDiff_def]
    simp only [hi, ↓reduceDIte]
    exact sub_ne_zero.mpr (h i hi)

/-! ### Primary Partitions into Distinct Parts and Bijection with $D_3$ -/

/-- Primary partitions into distinct parts: primary partitions (`durfeeBottomLeg = ⊥`) whose
parts are pairwise distinct. -/
def IsPrimaryDistinct {n : ℕ} (p : Nat.Partition n) : Prop :=
  IsPrimary p ∧ p ∈ Nat.Partition.distincts n

theorem isPrimaryDistinct_iff {n : ℕ} (p : Nat.Partition n) :
    IsPrimaryDistinct p ↔ IsPrimary p ∧ p ∈ Nat.Partition.distincts n := by
  rfl

/-- Decidability of `IsPrimaryDistinct`. -/
instance instDecidableIsPrimaryDistinct {n : ℕ} (p : Nat.Partition n) :
    Decidable (IsPrimaryDistinct p) :=
  decidable_of_iff (IsPrimary p ∧ p ∈ Nat.Partition.distincts n) (isPrimaryDistinct_iff p).symm

/-- Number of parts of a primary partition equals its Durfee square size. -/
theorem parts_card_eq_durfee_of_isPrimary {n : ℕ} {p : Nat.Partition n}
    (hp : IsPrimary p) : p.parts.card = p.durfee := by
  rw [← rowLens_length_ofPartition, (isPrimary_iff_rowLens_length_eq_durfee p).mp hp]

private theorem mem_distincts_iff_strict_rowLen {n : ℕ} (p : Nat.Partition n) :
    p ∈ Nat.Partition.distincts n ↔
      ∀ i : ℕ, i + 1 < (YoungDiagram.ofPartition p).rowLens.length →
        (YoungDiagram.ofPartition p).rowLen (i + 1) < (YoungDiagram.ofPartition p).rowLen i := by
  set μ := YoungDiagram.ofPartition p
  have hsort : μ.rowLens = p.parts.sort (· ≥ ·) :=
    YoungDiagram.rowLens_ofPartition_eq_sort_parts p
  have hnd_iff : p ∈ Nat.Partition.distincts n ↔ μ.rowLens.Nodup := by
    simp only [Nat.Partition.distincts, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [hsort]
    have hperm : (p.parts.sort (· ≥ ·)).Perm p.parts.toList := by
      rw [← Multiset.coe_eq_coe, Multiset.coe_toList]
      exact Multiset.sort_eq p.parts (· ≥ ·)
    rw [hperm.nodup_iff, ← Multiset.coe_nodup, Multiset.coe_toList]
  rw [hnd_iff]
  constructor
  · intro hnd i hi
    have hle : μ.rowLen (i + 1) ≤ μ.rowLen i := μ.rowLen_anti i (i + 1) (Nat.le_succ i)
    have hne : μ.rowLens[i]'(by omega) ≠ μ.rowLens[i + 1]'hi := by
      rw [List.nodup_iff_injective_getElem] at hnd
      intro heq
      have hidx : (⟨i, by omega⟩ : Fin μ.rowLens.length) = ⟨i + 1, hi⟩ := hnd heq
      have hv := congrArg Fin.val hidx
      dsimp only at hv
      omega
    rw [YoungDiagram.get_rowLens, YoungDiagram.get_rowLens] at hne
    omega
  · intro hlt
    rw [List.nodup_iff_pairwise_ne]
    refine List.pairwise_iff_getElem.mpr ?_
    intro i j hi hj hij
    rw [YoungDiagram.get_rowLens, YoungDiagram.get_rowLens]
    have hstep : μ.rowLen j ≤ μ.rowLen (i + 1) := μ.rowLen_anti (i + 1) j (by omega)
    have h1 : μ.rowLen (i + 1) < μ.rowLen i := hlt i (by omega)
    omega

/-- A partition is primary with distinct parts if and only if it is primary and every length
`1 ≤ j < p.durfee` occurs as a column length to the right of its Durfee square. -/
theorem isPrimaryDistinct_iff_isPrimary_and_mem_rightArm {n : ℕ} (p : Nat.Partition n) :
    IsPrimaryDistinct p ↔
      IsPrimary p ∧
        ∀ j ∈ Finset.Ico 1 p.durfee, j ∈ (YoungDiagram.ofPartition p).durfeeRightArm.rowLens := by
  rw [isPrimaryDistinct_iff]
  set μ := YoungDiagram.ofPartition p with hμ_def
  constructor
  · rintro ⟨hprim, hdist⟩
    refine ⟨hprim, fun j hj ↦ ?_⟩
    rw [Finset.mem_Ico] at hj
    have hlen : μ.rowLens.length = p.durfee := by
      rw [hμ_def]; exact (isPrimary_iff_rowLens_length_eq_durfee p).mp hprim
    have hlt := (mem_distincts_iff_strict_rowLen p).mp hdist (j - 1) (by rw [← hμ_def]; omega)
    rw [← hμ_def] at hlt
    have hsub : j - 1 + 1 = j := by omega
    rw [hsub] at hlt
    have hd : μ.durfee = p.durfee := by rw [hμ_def]; exact Nat.Partition.durfee_ofPartition p
    rw [rowLen_eq_durfee_add_rightArm_colLen μ (by omega),
      rowLen_eq_durfee_add_rightArm_colLen μ (by omega)] at hlt
    have hstep := colLen_sub_colLen_succ μ.durfeeRightArm (j - 1)
    rw [hsub] at hstep
    exact List.count_pos_iff.mp (by omega)
  · rintro ⟨hprim, hmem⟩
    refine ⟨hprim, (mem_distincts_iff_strict_rowLen p).mpr fun i hi ↦ ?_⟩
    rw [← hμ_def] at hi ⊢
    have hlen : μ.rowLens.length = p.durfee := by
      rw [hμ_def]; exact (isPrimary_iff_rowLens_length_eq_durfee p).mp hprim
    have hd : μ.durfee = p.durfee := by rw [hμ_def]; exact Nat.Partition.durfee_ofPartition p
    have hpos : 0 < μ.durfeeRightArm.rowLens.count (i + 1) := by
      rw [hμ_def]
      exact List.count_pos_iff.mpr (hmem (i + 1) (Finset.mem_Ico.mpr ⟨by omega, by omega⟩))
    have hstep := colLen_sub_colLen_succ μ.durfeeRightArm i
    rw [rowLen_eq_durfee_add_rightArm_colLen μ (by omega),
      rowLen_eq_durfee_add_rightArm_colLen μ (by omega)]
    omega

/-- In a primary partition into distinct parts, every column length $1 \le j < k$ occurs to the
right of the Durfee square. -/
theorem mem_rightArm_of_isPrimaryDistinct {n : ℕ} {p : Nat.Partition n}
    (hp : IsPrimaryDistinct p) {j : ℕ} (hj1 : 1 ≤ j) (hj2 : j < p.durfee) :
    j ∈ (YoungDiagram.ofPartition p).durfeeRightArm.rowLens :=
  ((isPrimaryDistinct_iff_isPrimary_and_mem_rightArm p).mp hp).2 j
    (Finset.mem_Ico.mpr ⟨hj1, hj2⟩)

/-- Sum of `1, ..., k - 1` equals `k * (k - 1) / 2`. -/
theorem sum_Ico_one_eq_tri (k : ℕ) :
    ∑ l ∈ Finset.Ico 1 k, l = k * (k - 1) / 2 := by
  have heven_all : ∀ m : ℕ, 2 ∣ m * (m - 1) := fun m ↦ by
    rcases Nat.even_or_odd m with ⟨r, rfl⟩ | ⟨r, rfl⟩
    · exact ⟨r * (r + r - 1), by ring⟩
    · have hsub : 2 * r + 1 - 1 = 2 * r := by omega
      rw [hsub]
      exact ⟨(2 * r + 1) * r, by ring⟩
  induction k with
  | zero => simp
  | succ k ih =>
    by_cases hk : k = 0
    · subst hk; simp
    · have hIco : Finset.Ico 1 (k + 1) = insert k (Finset.Ico 1 k) := by
        ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      rw [hIco, Finset.sum_insert (by simp), ih]
      have hdiv1 := Nat.mul_div_cancel' (heven_all k)
      have hdiv2 := Nat.mul_div_cancel' (heven_all (k + 1))
      have hk1 : k * (k - 1) + 2 * k = (k + 1) * k := by
        cases k with
        | zero => omega
        | succ m => simp only [Nat.add_sub_cancel]; ring
      have hdiv2' : 2 * ((k + 1) * k / 2) = (k + 1) * k := by
        simpa only [Nat.add_sub_cancel] using hdiv2
      simp only [Nat.add_sub_cancel]
      omega

/-- Pentagonal identity `k^2 + k * (k - 1) / 2 = (3 * k^2 - k) / 2`. -/
theorem durfee_sq_add_tri_eq_pentagonal (k : ℕ) :
    k ^ 2 + k * (k - 1) / 2 = (3 * k ^ 2 - k) / 2 := by
  have heven : 2 ∣ k * (k - 1) := by
    rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · exact ⟨m * (m + m - 1), by ring⟩
    · have hsub : 2 * m + 1 - 1 = 2 * m := by omega
      rw [hsub]
      exact ⟨(2 * m + 1) * m, by ring⟩
  have hdiv := Nat.mul_div_cancel' heven
  have heven2 : 2 ∣ 3 * k ^ 2 - k := by
    have h1 : 3 * k ^ 2 - k = 2 * k ^ 2 + k * (k - 1) := by
      cases k with
      | zero => simp
      | succ m =>
        have hle : m + 1 ≤ 3 * (m + 1) ^ 2 := by nlinarith
        simp only [Nat.add_sub_cancel]
        zify [hle]
        ring
    rw [h1]
    exact dvd_add ⟨k ^ 2, rfl⟩ heven
  have hdiv2 := Nat.mul_div_cancel' heven2
  have hk1 : 2 * k ^ 2 + k * (k - 1) = 3 * k ^ 2 - k := by
    cases k with
    | zero => simp
    | succ m =>
      have hle : m + 1 ≤ 3 * (m + 1) ^ 2 := by nlinarith
      simp only [Nat.add_sub_cancel]
      zify [hle]
      ring
  omega

/-- A primary partition of $n$ into distinct parts with Durfee size $k$ satisfies the
pentagonal lower bound $(3k^2 - k)/2 \le n$. -/
theorem card_ge_pentagonal_of_isPrimaryDistinct {n : ℕ} {p : Nat.Partition n}
    (hp : IsPrimaryDistinct p) : (3 * p.durfee ^ 2 - p.durfee) / 2 ≤ n := by
  let μ := YoungDiagram.ofPartition p
  have hcard : μ.card = n := YoungDiagram.card_ofPartition p
  have hd : μ.durfee = p.durfee := Nat.Partition.durfee_ofPartition p
  have h1 := card_eq_durfee_sq_add_sum_mult μ
  rw [hcard, hd] at h1
  have hsub : Finset.Ico 1 p.durfee ⊆ Finset.Icc 1 p.durfee := by
    intro x hx; rw [Finset.mem_Ico] at hx; rw [Finset.mem_Icc]; omega
  have hle1 : ∑ l ∈ Finset.Ico 1 p.durfee, l ≤
      ∑ l ∈ Finset.Ico 1 p.durfee, l * (rightColMult μ l + bottomRowMult μ l) := by
    refine Finset.sum_le_sum fun l hl ↦ ?_
    rw [Finset.mem_Ico] at hl
    have hpos : 0 < rightColMult μ l := by
      rw [rightColMult_def]
      exact List.count_pos_iff.mpr (mem_rightArm_of_isPrimaryDistinct hp hl.1 hl.2)
    calc l = l * 1 := (mul_one l).symm
      _ ≤ l * (rightColMult μ l + bottomRowMult μ l) := Nat.mul_le_mul_left l (by omega)
  have hle2 : ∑ l ∈ Finset.Ico 1 p.durfee, l * (rightColMult μ l + bottomRowMult μ l) ≤
      ∑ l ∈ Finset.Icc 1 p.durfee, l * (rightColMult μ l + bottomRowMult μ l) :=
    Finset.sum_le_sum_of_subset hsub
  rw [sum_Ico_one_eq_tri] at hle1
  have hpent := durfee_sq_add_tri_eq_pentagonal p.durfee
  omega

/-- Lower bound on row lengths of a partition in $D_3$: the $i$-th row has length at least
$3(k - 1 - i) + 1$. -/
theorem d3_rowLen_ge {n : ℕ} {q : Nat.Partition n} (hq : IsDiffAtLeast 3 q)
    {i : ℕ} (hi : i < (YoungDiagram.ofPartition q).rowLens.length) :
    3 * ((YoungDiagram.ofPartition q).rowLens.length - 1 - i) + 1 ≤
      (YoungDiagram.ofPartition q).rowLen i := by
  set ν := YoungDiagram.ofPartition q with hν_def
  have hstep : ∀ d : ℕ, (hd : d < ν.rowLens.length) →
      3 * d + 1 ≤ ν.rowLen (ν.rowLens.length - 1 - d) := by
    intro d
    induction d with
    | zero =>
      intro hd
      have hpos : 0 < ν.rowLens[ν.rowLens.length - 1]'(by omega) :=
        YoungDiagram.pos_of_mem_rowLens ν _ (List.getElem_mem _)
      rw [YoungDiagram.get_rowLens] at hpos
      simp only [Nat.mul_zero, zero_add, Nat.sub_zero]
      omega
    | succ d ih =>
      intro hd
      have hdiff := (isDiffAtLeast_iff 3 q).mp hq (ν.rowLens.length - 1 - (d + 1))
        (by rw [← hν_def]; omega)
      rw [YoungDiagram.get_rowLens, YoungDiagram.get_rowLens, ← hν_def] at hdiff
      have hsub : ν.rowLens.length - 1 - (d + 1) + 1 = ν.rowLens.length - 1 - d := by omega
      rw [hsub] at hdiff
      have hprev := ih (by omega)
      omega
  have h := hstep (ν.rowLens.length - 1 - i) (by omega)
  have hsub : ν.rowLens.length - 1 - (ν.rowLens.length - 1 - i) = i := by omega
  rwa [hsub] at h

private theorem diag_hookLength_of_isPrimary {n : ℕ} {p : Nat.Partition n}
    (hp : IsPrimary p) {i : ℕ} (hi : i < p.durfee) :
    YoungDiagram.hookLength (YoungDiagram.ofPartition p) (i, i) =
      (YoungDiagram.ofPartition p).rowLen i + p.durfee - 2 * i - 1 := by
  set μ := YoungDiagram.ofPartition p
  have hbot : μ.durfeeBottomLeg = ⊥ := (isPrimary_iff p).mp hp
  have hd : μ.durfee = p.durfee := Nat.Partition.durfee_ofPartition p
  have hcol : μ.colLen i = p.durfee := by
    have hc := colLen_eq_durfee_add_bottomLeg_colLen μ (i := i) (by omega)
    have hb0 : μ.durfeeBottomLeg.colLen i = 0 := by
      rw [hbot]
      by_contra hne
      exact YoungDiagram.notMem_bot (0, i)
        (YoungDiagram.mem_iff_lt_colLen.mpr (Nat.pos_of_ne_zero hne))
    omega
  have hrow : p.durfee ≤ μ.rowLen i := by
    have hr := rowLen_eq_durfee_add_rightArm_colLen μ (i := i) (by omega)
    omega
  rw [YoungDiagram.hookLength_def, YoungDiagram.armLength_def, YoungDiagram.legLength_def]
  dsimp only
  rw [hcol]
  omega

private theorem d3ToPrimary_list_sorted {n k : ℕ} {q : Nat.Partition n}
    (hq : IsDiffAtLeast 3 q) (hk : q.parts.card = k) :
    (List.ofFn fun i : Fin k ↦
      (YoungDiagram.ofPartition q).rowLen i.1 + 2 * i.1 + 1 - k).SortedGE := by
  have hlen : (YoungDiagram.ofPartition q).rowLens.length = k := by
    rw [rowLens_length_ofPartition, hk]
  have hdiff := (isDiffAtLeast_iff 3 q).mp hq
  rw [List.sortedGE_iff_pairwise, List.pairwise_iff_getElem]
  intro i j hi hj hij
  simp only [List.length_ofFn] at hi hj
  simp only [List.getElem_ofFn]
  have hstep : ∀ d : ℕ, i + d < k →
      (YoungDiagram.ofPartition q).rowLen (i + d) + 3 * d ≤
        (YoungDiagram.ofPartition q).rowLen i := by
    intro d
    induction d with
    | zero => intro _; simp
    | succ d ih =>
      intro hlt
      have h1 := ih (by omega)
      have h2 := hdiff (i + d) (by omega)
      rw [YoungDiagram.get_rowLens, YoungDiagram.get_rowLens] at h2
      have heq : i + d + 1 = i + (d + 1) := by omega
      rw [heq] at h2
      omega
  have hji := hstep (j - i) (by omega)
  have heq : i + (j - i) = j := by omega
  rw [heq] at hji
  have hlb := d3_rowLen_ge hq (i := j) (by omega)
  rw [hlen] at hlb
  omega

private theorem two_mul_sum_fin_val (k : ℕ) :
    2 * ∑ i : Fin k, (i.1 : ℤ) = (k : ℤ) * ((k : ℤ) - 1) := by
  induction k with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc, mul_add]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih]
    push_cast
    ring

private theorem primaryDistinctToD3_card {n k : ℕ} {p : Nat.Partition n}
    (hp : IsPrimary p) (hk : p.parts.card = k) :
    (YoungDiagram.ofRowLens
      (List.ofFn fun i : Fin k ↦
        YoungDiagram.hookLength (YoungDiagram.ofPartition p) (i.1, i.1))
      (by
        have hd : p.durfee = k := by rw [← parts_card_eq_durfee_of_isPrimary hp, hk]
        rw [List.sortedGE_iff_pairwise, List.pairwise_iff_getElem]
        intro i j hi hj hij
        simp only [List.length_ofFn] at hi hj
        simp only [List.getElem_ofFn]
        rw [diag_hookLength_of_isPrimary hp (i := i) (by omega),
          diag_hookLength_of_isPrimary hp (i := j) (by omega)]
        have hanti := (YoungDiagram.ofPartition p).rowLen_anti i j (le_of_lt hij)
        have hge : p.durfee ≤ (YoungDiagram.ofPartition p).rowLen j := by
          have hr := rowLen_eq_durfee_add_rightArm_colLen (YoungDiagram.ofPartition p)
            (i := j) (by rw [Nat.Partition.durfee_ofPartition]; omega)
          rw [Nat.Partition.durfee_ofPartition] at hr; omega
        omega)).card = n := by
  have hrr : IsRogersRamanujan p → True := fun _ ↦ trivial
  clear hrr
  have hd : p.durfee = k := by rw [← parts_card_eq_durfee_of_isPrimary hp, hk]
  have hlen : (YoungDiagram.ofPartition p).rowLens.length = k := by
    rw [rowLens_length_ofPartition, hk]
  rw [← YoungDiagram.sum_rowLens_eq_card,
    YoungDiagram.rowLens_ofRowLens_eq_self (by
      intro x hx
      rw [List.mem_ofFn] at hx
      obtain ⟨i, rfl⟩ := hx
      exact YoungDiagram.hookLength_pos _ _),
    List.sum_ofFn]
  have hsum_rows : ∑ i : Fin k, (YoungDiagram.ofPartition p).rowLen i.1 = n := by
    have h1 : (YoungDiagram.ofPartition p).rowLens =
        List.ofFn fun i : Fin k ↦ (YoungDiagram.ofPartition p).rowLen i.1 := by
      apply List.ext_getElem
      · rw [hlen, List.length_ofFn]
      · intro i hi1 hi2
        rw [YoungDiagram.get_rowLens, List.getElem_ofFn]
    have h2 := YoungDiagram.sum_rowLens_eq_card (YoungDiagram.ofPartition p)
    rw [h1, List.sum_ofFn, YoungDiagram.card_ofPartition] at h2
    exact h2
  have hterm : ∀ i : Fin k,
      (YoungDiagram.hookLength (YoungDiagram.ofPartition p) (i.1, i.1) : ℤ) =
        ((YoungDiagram.ofPartition p).rowLen i.1 : ℤ) + (k : ℤ) - 2 * (i.1 : ℤ) - 1 := by
    intro i
    rw [diag_hookLength_of_isPrimary hp (i := i.1) (by omega), hd]
    have hr := rowLen_eq_durfee_add_rightArm_colLen (YoungDiagram.ofPartition p)
      (i := i.1) (by rw [Nat.Partition.durfee_ofPartition]; omega)
    rw [Nat.Partition.durfee_ofPartition, hd] at hr
    have := i.2
    omega
  have hz :
      (∑ i : Fin k, (YoungDiagram.hookLength (YoungDiagram.ofPartition p) (i.1, i.1) : ℤ)) =
        (n : ℤ) := by
    simp_rw [hterm]
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
    have hri : ∑ i : Fin k, ((YoungDiagram.ofPartition p).rowLen i.1 : ℤ) = (n : ℤ) := by
      exact_mod_cast hsum_rows
    have hsum2 : 2 * ∑ i : Fin k, (i.1 : ℤ) = (k : ℤ) * ((k : ℤ) - 1) :=
      two_mul_sum_fin_val k
    rw [hri, hsum2]
    ring
  exact_mod_cast hz

private theorem d3ToPrimary_card {n k : ℕ} {q : Nat.Partition n}
    (hq : IsDiffAtLeast 3 q) (hk : q.parts.card = k) :
    (YoungDiagram.ofRowLens
      (List.ofFn fun i : Fin k ↦
        (YoungDiagram.ofPartition q).rowLen i.1 + 2 * i.1 + 1 - k)
      (d3ToPrimary_list_sorted hq hk)).card = n := by
  have hlen : (YoungDiagram.ofPartition q).rowLens.length = k := by
    rw [rowLens_length_ofPartition, hk]
  have hpos : ∀ x ∈ (List.ofFn fun i : Fin k ↦
      (YoungDiagram.ofPartition q).rowLen i.1 + 2 * i.1 + 1 - k), 0 < x := by
    intro x hx
    rw [List.mem_ofFn] at hx
    obtain ⟨i, rfl⟩ := hx
    have hlb := d3_rowLen_ge hq (i := i.1) (by omega)
    rw [hlen] at hlb
    have := i.2
    omega
  rw [← YoungDiagram.sum_rowLens_eq_card, YoungDiagram.rowLens_ofRowLens_eq_self hpos,
    List.sum_ofFn]
  have hsum_rows : ∑ i : Fin k, (YoungDiagram.ofPartition q).rowLen i.1 = n := by
    have h1 : (YoungDiagram.ofPartition q).rowLens =
        List.ofFn fun i : Fin k ↦ (YoungDiagram.ofPartition q).rowLen i.1 := by
      apply List.ext_getElem
      · rw [hlen, List.length_ofFn]
      · intro i hi1 hi2
        rw [YoungDiagram.get_rowLens, List.getElem_ofFn]
    have h2 := YoungDiagram.sum_rowLens_eq_card (YoungDiagram.ofPartition q)
    rw [h1, List.sum_ofFn, YoungDiagram.card_ofPartition] at h2
    exact h2
  have hterm : ∀ i : Fin k,
      (((YoungDiagram.ofPartition q).rowLen i.1 + 2 * i.1 + 1 - k : ℕ) : ℤ) =
        ((YoungDiagram.ofPartition q).rowLen i.1 : ℤ) + 2 * (i.1 : ℤ) + 1 - (k : ℤ) := by
    intro i
    have hlb := d3_rowLen_ge hq (i := i.1) (by omega)
    rw [hlen] at hlb
    have := i.2
    omega
  have hz :
      (∑ i : Fin k, (((YoungDiagram.ofPartition q).rowLen i.1 + 2 * i.1 + 1 - k : ℕ) : ℤ)) =
        (n : ℤ) := by
    simp_rw [hterm]
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
    have hri : ∑ i : Fin k, ((YoungDiagram.ofPartition q).rowLen i.1 : ℤ) = (n : ℤ) := by
      exact_mod_cast hsum_rows
    have hsum2 : 2 * ∑ i : Fin k, (i.1 : ℤ) = (k : ℤ) * ((k : ℤ) - 1) :=
      two_mul_sum_fin_val k
    rw [hri, hsum2]
    ring
  exact_mod_cast hz

private def primaryToD3 (n k : ℕ)
    (p : {p : Nat.Partition n // IsPrimaryDistinct p ∧ p.parts.card = k}) :
    {q : Nat.Partition n // IsDiffAtLeast 3 q ∧ q.parts.card = k} :=
  let L := List.ofFn fun i : Fin k ↦
    YoungDiagram.hookLength (YoungDiagram.ofPartition p.1) (i.1, i.1)
  have hprim : IsPrimary p.1 := ((isPrimaryDistinct_iff p.1).mp p.2.1).1
  let ν := YoungDiagram.ofRowLens L (by
    have hd : p.1.durfee = k := by rw [← parts_card_eq_durfee_of_isPrimary hprim, p.2.2]
    rw [List.sortedGE_iff_pairwise, List.pairwise_iff_getElem]
    intro i j hi hj hij
    simp only [L, List.length_ofFn] at hi hj
    simp only [L, List.getElem_ofFn]
    rw [diag_hookLength_of_isPrimary hprim (i := i) (by omega),
      diag_hookLength_of_isPrimary hprim (i := j) (by omega)]
    have hanti := (YoungDiagram.ofPartition p.1).rowLen_anti i j (le_of_lt hij)
    have hr := rowLen_eq_durfee_add_rightArm_colLen (YoungDiagram.ofPartition p.1)
      (i := j) (by rw [Nat.Partition.durfee_ofPartition]; omega)
    rw [Nat.Partition.durfee_ofPartition] at hr
    omega)
  let q := ν.toPartition (primaryDistinctToD3_card hprim p.2.2)
  ⟨q, by
    have hd : p.1.durfee = k := by rw [← parts_card_eq_durfee_of_isPrimary hprim, p.2.2]
    have hlen : (YoungDiagram.ofPartition p.1).rowLens.length = k := by
      rw [rowLens_length_ofPartition, p.2.2]
    have hdist : p.1 ∈ Nat.Partition.distincts n := ((isPrimaryDistinct_iff p.1).mp p.2.1).2
    have hqL : (YoungDiagram.ofPartition q).rowLens = L := by
      rw [YoungDiagram.ofPartition_toPartition]
      exact YoungDiagram.rowLens_ofRowLens_eq_self (by
        intro x hx; rw [List.mem_ofFn] at hx; obtain ⟨i, rfl⟩ := hx
        exact YoungDiagram.hookLength_pos _ _)
    refine ⟨?_, ?_⟩
    · rw [isDiffAtLeast_iff]
      intro i hi
      rw [hqL] at hi
      simp only [L, List.length_ofFn] at hi
      have hg0 : (YoungDiagram.ofPartition q).rowLens[i]'(by rw [hqL]; simp [L]; omega) =
          YoungDiagram.hookLength (YoungDiagram.ofPartition p.1) (i, i) := by
        simp [hqL, L]
      have hg1 : (YoungDiagram.ofPartition q).rowLens[i + 1]'(by rw [hqL]; simp [L, hi]) =
          YoungDiagram.hookLength (YoungDiagram.ofPartition p.1) (i + 1, i + 1) := by
        simp [hqL, L]
      rw [hg0, hg1, diag_hookLength_of_isPrimary hprim (i := i) (by omega),
        diag_hookLength_of_isPrimary hprim (i := i + 1) (by omega)]
      have hlt := (mem_distincts_iff_strict_rowLen p.1).mp hdist i (by omega)
      have hr := rowLen_eq_durfee_add_rightArm_colLen (YoungDiagram.ofPartition p.1)
        (i := i + 1) (by rw [Nat.Partition.durfee_ofPartition]; omega)
      rw [Nat.Partition.durfee_ofPartition] at hr
      omega
    · rw [← rowLens_length_ofPartition, hqL]
      simp [L]⟩

private theorem rowLens_primaryToD3 (n k : ℕ)
    (p : {p : Nat.Partition n // IsPrimaryDistinct p ∧ p.parts.card = k}) :
    (YoungDiagram.ofPartition (primaryToD3 n k p).1).rowLens =
      List.ofFn fun i : Fin k ↦
        YoungDiagram.hookLength (YoungDiagram.ofPartition p.1) (i.1, i.1) := by
  dsimp only [primaryToD3]
  rw [YoungDiagram.ofPartition_toPartition]
  exact YoungDiagram.rowLens_ofRowLens_eq_self (by
    intro x hx; rw [List.mem_ofFn] at hx; obtain ⟨i, rfl⟩ := hx
    exact YoungDiagram.hookLength_pos _ _)

private def d3ToPrimary (n k : ℕ)
    (q : {q : Nat.Partition n // IsDiffAtLeast 3 q ∧ q.parts.card = k}) :
    {p : Nat.Partition n // IsPrimaryDistinct p ∧ p.parts.card = k} :=
  let B := List.ofFn fun i : Fin k ↦
    (YoungDiagram.ofPartition q.1).rowLen i.1 + 2 * i.1 + 1 - k
  let μ := YoungDiagram.ofRowLens B (d3ToPrimary_list_sorted q.2.1 q.2.2)
  let p := μ.toPartition (d3ToPrimary_card q.2.1 q.2.2)
  ⟨p, by
    have hqlen : (YoungDiagram.ofPartition q.1).rowLens.length = k := by
      rw [rowLens_length_ofPartition, q.2.2]
    have hpL : (YoungDiagram.ofPartition p).rowLens = B := by
      rw [YoungDiagram.ofPartition_toPartition]
      exact YoungDiagram.rowLens_ofRowLens_eq_self (by
        intro x hx; rw [List.mem_ofFn] at hx; obtain ⟨i, rfl⟩ := hx
        have hlb := d3_rowLen_ge q.2.1 (i := i.1) (by omega)
        rw [hqlen] at hlb; have := i.2; omega)
    have hplen : (YoungDiagram.ofPartition p).rowLens.length = k := by
      rw [hpL]; simp [B]
    have hdur : p.durfee = k := by
      rw [Nat.Partition.durfee_def]
      apply le_antisymm
      · by_contra hgt
        push Not at hgt
        have hmem : (k, k) ∈ YoungDiagram.ofPartition p :=
          YoungDiagram.lt_durfee_iff.mp hgt
        have h0 : (k, 0) ∈ YoungDiagram.ofPartition p :=
          (YoungDiagram.ofPartition p).up_left_mem (le_refl _) (Nat.zero_le _) hmem
        rw [YoungDiagram.mem_iff_lt_colLen, ← YoungDiagram.length_rowLens] at h0
        omega
      · rw [YoungDiagram.le_durfee_iff_subset]
        intro i hi j hj
        rw [YoungDiagram.mem_iff_lt_rowLen]
        have h1 : (YoungDiagram.ofPartition p).rowLens[i]'(by omega) =
            (YoungDiagram.ofPartition p).rowLen i := YoungDiagram.get_rowLens
        rw [← h1]
        simp only [hpL, B, List.getElem_ofFn]
        have hlb := d3_rowLen_ge q.2.1 (i := i) (by omega)
        rw [hqlen] at hlb
        omega
    have hprim : IsPrimary p :=
      (isPrimary_iff_rowLens_length_eq_durfee p).mpr (hplen.trans hdur.symm)
    have hdist : p ∈ Nat.Partition.distincts n := by
      rw [mem_distincts_iff_strict_rowLen]
      intro i hi
      rw [hplen] at hi
      have hg0 : (YoungDiagram.ofPartition p).rowLen i =
          (YoungDiagram.ofPartition q.1).rowLen i + 2 * i + 1 - k := by
        have h1 : (YoungDiagram.ofPartition p).rowLens[i]'(by omega) =
            (YoungDiagram.ofPartition p).rowLen i := YoungDiagram.get_rowLens
        rw [← h1]; simp [hpL, B]
      have hg1 : (YoungDiagram.ofPartition p).rowLen (i + 1) =
          (YoungDiagram.ofPartition q.1).rowLen (i + 1) + 2 * (i + 1) + 1 - k := by
        have h1 : (YoungDiagram.ofPartition p).rowLens[i + 1]'(by omega) =
            (YoungDiagram.ofPartition p).rowLen (i + 1) := YoungDiagram.get_rowLens
        rw [← h1]; simp [hpL, B]
      rw [hg0, hg1]
      have hdiff := (isDiffAtLeast_iff 3 q.1).mp q.2.1 i (by omega)
      rw [YoungDiagram.get_rowLens, YoungDiagram.get_rowLens] at hdiff
      have hlb := d3_rowLen_ge q.2.1 (i := i + 1) (by omega)
      rw [hqlen] at hlb
      omega
    refine ⟨(isPrimaryDistinct_iff p).mpr ⟨hprim, hdist⟩, ?_⟩
    rw [← rowLens_length_ofPartition, hplen]⟩

private theorem rowLens_d3ToPrimary (n k : ℕ)
    (q : {q : Nat.Partition n // IsDiffAtLeast 3 q ∧ q.parts.card = k}) :
    (YoungDiagram.ofPartition (d3ToPrimary n k q).1).rowLens =
      List.ofFn fun i : Fin k ↦
        (YoungDiagram.ofPartition q.1).rowLen i.1 + 2 * i.1 + 1 - k := by
  have hqlen : (YoungDiagram.ofPartition q.1).rowLens.length = k := by
    rw [rowLens_length_ofPartition, q.2.2]
  dsimp only [d3ToPrimary]
  rw [YoungDiagram.ofPartition_toPartition]
  exact YoungDiagram.rowLens_ofRowLens_eq_self (by
    intro x hx; rw [List.mem_ofFn] at hx; obtain ⟨i, rfl⟩ := hx
    have hlb := d3_rowLen_ge q.2.1 (i := i.1) (by omega)
    rw [hqlen] at hlb; have := i.2; omega)

/-- Diagonal-hook-length bijection between primary partitions of $n$ into $k$ distinct parts
and partitions of $n$ into $k$ parts differing by at least $3$. -/
def primaryDistinctEquivD3 (n k : ℕ) :
    {p : Nat.Partition n // IsPrimaryDistinct p ∧ p.parts.card = k} ≃
      {q : Nat.Partition n // IsDiffAtLeast 3 q ∧ q.parts.card = k} where
  toFun := primaryToD3 n k
  invFun := d3ToPrimary n k
  left_inv p := by
    apply Subtype.ext
    apply YoungDiagram.ofPartition_injective
    have hprim : IsPrimary p.1 := ((isPrimaryDistinct_iff p.1).mp p.2.1).1
    have hd : p.1.durfee = k := by rw [← parts_card_eq_durfee_of_isPrimary hprim, p.2.2]
    have hRL : (YoungDiagram.ofPartition (d3ToPrimary n k (primaryToD3 n k p)).1).rowLens =
        (YoungDiagram.ofPartition p.1).rowLens := by
      rw [rowLens_d3ToPrimary]
      apply List.ext_getElem
      · rw [List.length_ofFn, rowLens_length_ofPartition, p.2.2]
      · intro i hi1 hi2
        simp only [List.length_ofFn] at hi1
        simp only [List.getElem_ofFn, YoungDiagram.get_rowLens]
        have hget : (YoungDiagram.ofPartition (primaryToD3 n k p).1).rowLen i =
            YoungDiagram.hookLength (YoungDiagram.ofPartition p.1) (i, i) := by
          have hlen : i < (YoungDiagram.ofPartition (primaryToD3 n k p).1).rowLens.length := by
            rw [rowLens_primaryToD3, List.length_ofFn]; exact hi1
          have h1 : (YoungDiagram.ofPartition (primaryToD3 n k p).1).rowLens[i]'(hlen) =
              (YoungDiagram.ofPartition (primaryToD3 n k p).1).rowLen i :=
            YoungDiagram.get_rowLens
          rw [← h1]
          simp only [rowLens_primaryToD3, List.getElem_ofFn]
        rw [hget, diag_hookLength_of_isPrimary hprim (i := i) (by omega), hd]
        have hr := rowLen_eq_durfee_add_rightArm_colLen (YoungDiagram.ofPartition p.1)
          (i := i) (by rw [Nat.Partition.durfee_ofPartition]; omega)
        rw [Nat.Partition.durfee_ofPartition, hd] at hr
        omega
    rw [← YoungDiagram.ofRowLens_to_rowLens_eq_self
        (μ := YoungDiagram.ofPartition (d3ToPrimary n k (primaryToD3 n k p)).1),
      ← YoungDiagram.ofRowLens_to_rowLens_eq_self (μ := YoungDiagram.ofPartition p.1)]
    simp only [hRL]
  right_inv q := by
    apply Subtype.ext
    apply YoungDiagram.ofPartition_injective
    have hqlen : (YoungDiagram.ofPartition q.1).rowLens.length = k := by
      rw [rowLens_length_ofPartition, q.2.2]
    have hRL : (YoungDiagram.ofPartition (primaryToD3 n k (d3ToPrimary n k q)).1).rowLens =
        (YoungDiagram.ofPartition q.1).rowLens := by
      rw [rowLens_primaryToD3]
      apply List.ext_getElem
      · rw [List.length_ofFn, hqlen]
      · intro i hi1 hi2
        have hik : i < k := by simpa only [List.length_ofFn] using hi1
        simp only [List.getElem_ofFn, YoungDiagram.get_rowLens]
        set hp := d3ToPrimary n k q with hhp
        have hprim : IsPrimary hp.1 := ((isPrimaryDistinct_iff hp.1).mp hp.2.1).1
        have hd : hp.1.durfee = k := by rw [← parts_card_eq_durfee_of_isPrimary hprim, hp.2.2]
        rw [diag_hookLength_of_isPrimary hprim (i := i) (by omega), hd]
        have hget : (YoungDiagram.ofPartition hp.1).rowLen i =
            (YoungDiagram.ofPartition q.1).rowLen i + 2 * i + 1 - k := by
          have hlen : i < (YoungDiagram.ofPartition hp.1).rowLens.length := by
            rw [hhp, rowLens_d3ToPrimary, List.length_ofFn]; exact hik
          have h1 : (YoungDiagram.ofPartition hp.1).rowLens[i]'(hlen) =
              (YoungDiagram.ofPartition hp.1).rowLen i := YoungDiagram.get_rowLens
          rw [← h1]
          simp only [hhp, rowLens_d3ToPrimary, List.getElem_ofFn]
        rw [hget]
        have hlb := d3_rowLen_ge q.2.1 (i := i) (by omega)
        rw [hqlen] at hlb
        omega
    rw [← YoungDiagram.ofRowLens_to_rowLens_eq_self
        (μ := YoungDiagram.ofPartition (primaryToD3 n k (d3ToPrimary n k q)).1),
      ← YoungDiagram.ofRowLens_to_rowLens_eq_self (μ := YoungDiagram.ofPartition q.1)]
    simp only [hRL]

/-- Under `primaryDistinctEquivD3`, the presence of a column of length $k$ to the right of the
Durfee square corresponds to the absence of $1$ as a part in the image partition. -/
theorem mem_rightArm_iff_one_notMem_primaryDistinctEquivD3 {n k : ℕ} (hk : 1 ≤ k)
    (p : {p : Nat.Partition n // IsPrimaryDistinct p ∧ p.parts.card = k}) :
    k ∈ (YoungDiagram.ofPartition p.1).durfeeRightArm.rowLens ↔
      1 ∉ (primaryDistinctEquivD3 n k p).1.parts := by
  set μ := YoungDiagram.ofPartition p.1
  set q := (primaryDistinctEquivD3 n k p).1
  have hprim : IsPrimary p.1 := ((isPrimaryDistinct_iff p.1).mp p.2.1).1
  have hd : p.1.durfee = k := by rw [← parts_card_eq_durfee_of_isPrimary hprim, p.2.2]
  have hμd : μ.durfee = k := by rw [Nat.Partition.durfee_ofPartition, hd]
  have hqRL : (YoungDiagram.ofPartition q).rowLens =
      List.ofFn fun i : Fin k ↦ YoungDiagram.hookLength μ (i.1, i.1) :=
    rowLens_primaryToD3 n k p
  have hlast : YoungDiagram.hookLength μ (k - 1, k - 1) =
      1 + μ.durfeeRightArm.rowLens.count k := by
    have hdiag := diag_hookLength_of_isPrimary hprim (i := k - 1) (by omega)
    change YoungDiagram.hookLength μ (k - 1, k - 1) =
      μ.rowLen (k - 1) + p.1.durfee - 2 * (k - 1) - 1 at hdiag
    rw [hdiag, hd]
    have hrow := rowLen_eq_durfee_add_rightArm_colLen μ (i := k - 1) (by omega)
    rw [hμd] at hrow
    have hstep := colLen_sub_colLen_succ μ.durfeeRightArm (k - 1)
    have hsub : k - 1 + 1 = k := by omega
    rw [hsub] at hstep
    have hzero : μ.durfeeRightArm.colLen k = 0 :=
      colLen_eq_zero_of_rowLen_zero_le (μ.durfeeRightArm_rowLen_zero_le.trans_eq hμd)
    omega
  have hmem_iff : 1 ∈ q.parts ↔ 1 ∈ (YoungDiagram.ofPartition q).rowLens := by
    rw [YoungDiagram.rowLens_ofPartition_eq_sort_parts, Multiset.mem_sort]
  rw [hmem_iff, hqRL, List.mem_ofFn]
  have hone : (∃ i : Fin k, YoungDiagram.hookLength μ (i.1, i.1) = 1) ↔
      YoungDiagram.hookLength μ (k - 1, k - 1) = 1 := by
    constructor
    · rintro ⟨i, hi⟩
      by_cases hil : i.1 = k - 1
      · rwa [← hil]
      · have hge := d3_rowLen_ge (primaryDistinctEquivD3 n k p).2.1 (i := i.1)
          (by rw [hqRL, List.length_ofFn]; exact i.2)
        have hget : (YoungDiagram.ofPartition q).rowLen i.1 =
            YoungDiagram.hookLength μ (i.1, i.1) := by
          have h0 : (YoungDiagram.ofPartition q).rowLens[i.1]'(by
              rw [hqRL, List.length_ofFn]; exact i.2) =
              YoungDiagram.hookLength μ (i.1, i.1) := by simp [hqRL]
          rwa [YoungDiagram.get_rowLens] at h0
        rw [hqRL, List.length_ofFn, hget] at hge
        have := i.2
        omega
    · intro h; exact ⟨⟨k - 1, by omega⟩, h⟩
  rw [hone, hlast, ← List.count_pos_iff]
  omega

/-! ### Sliding Bijection and Signature-Weighted Polynomial Identity -/

private def unslideCompleteDiagram (ν : YoungDiagram) : YoungDiagram :=
  YoungDiagram.ofDurfeeDecomp ν.durfee
    (ofPartMult ν.durfee fun l ↦ rightColMult ν l + bottomRowMult ν l)
    ⊥
    (rowLen_zero_ofPartMult_le _ _)
    (by simp)

private theorem durfee_unslideCompleteDiagram (ν : YoungDiagram) :
    (unslideCompleteDiagram ν).durfee = ν.durfee :=
  YoungDiagram.durfee_ofDurfeeDecomp _ _ _ _ _

private theorem bottomLeg_unslideCompleteDiagram (ν : YoungDiagram) :
    (unslideCompleteDiagram ν).durfeeBottomLeg = ⊥ :=
  YoungDiagram.durfeeBottomLeg_ofDurfeeDecomp _ _ _ _ _

private theorem rightColMult_unslideCompleteDiagram (ν : YoungDiagram) {l : ℕ}
    (hl1 : 1 ≤ l) (hl2 : l ≤ ν.durfee) :
    rightColMult (unslideCompleteDiagram ν) l = rightColMult ν l + bottomRowMult ν l := by
  dsimp only [unslideCompleteDiagram]
  rw [rightColMult_def, YoungDiagram.durfeeRightArm_ofDurfeeDecomp, count_rowLens_ofPartMult]
  simp [hl1, hl2]

private theorem card_unslideCompleteDiagram (ν : YoungDiagram) :
    (unslideCompleteDiagram ν).card = ν.card := by
  rw [card_eq_durfee_sq_add_sum_mult, card_eq_durfee_sq_add_sum_mult,
    durfee_unslideCompleteDiagram]
  congr 1
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  rw [Finset.mem_Icc] at hl
  have hB0 : bottomRowMult (unslideCompleteDiagram ν) l = 0 := by
    rw [bottomRowMult_def, bottomLeg_unslideCompleteDiagram, bot_rowLens]; rfl
  rw [rightColMult_unslideCompleteDiagram ν hl.1 hl.2, hB0, add_zero]

/-- Sliding bijection between pairs `(p, S)` (a primary partition `p` into distinct parts and
a subset `S` of column lengths to the right of its Durfee square) and complete basis
partitions of $n$. -/
def completeBasisEquivPrimarySlide (n : ℕ) :
    (Σ p : {p : Nat.Partition n // IsPrimaryDistinct p},
      {S : Finset ℕ // S ⊆ (YoungDiagram.ofPartition p.1).durfeeRightArm.rowLens.toFinset}) ≃
      {q : Nat.Partition n // IsCompleteBasis q} where
  toFun x :=
    let μ := YoungDiagram.ofPartition x.1.1
    let ν := slideDiagram μ x.2.1
    have hcard : ν.card = n := (card_slideDiagram μ x.2.1).trans (YoungDiagram.card_ofPartition _)
    ⟨ν.toPartition hcard, by
      have hprim : IsPrimary x.1.1 := ((isPrimaryDistinct_iff x.1.1).mp x.1.2).1
      have hbot : μ.durfeeBottomLeg = ⊥ := (isPrimary_iff x.1.1).mp hprim
      have hB0 : ∀ l, bottomRowMult μ l = 0 := fun l ↦ by
        rw [bottomRowMult_def, hbot, bot_rowLens]; rfl
      rw [isCompleteBasis_iff, YoungDiagram.ofPartition_toPartition]
      refine ⟨?_, ?_⟩
      · rw [isBasisDiagram_iff_basisChar, basisChar_iff]
        intro l hlR hlB
        have hbd := rowLens_mem_bounds
          (ν.durfeeRightArm_rowLen_zero_le.trans_eq (durfee_slideDiagram μ x.2.1)) hlR
        have h1 : 0 < rightColMult ν l := by rw [rightColMult_def]; exact List.count_pos_iff.mpr hlR
        have h2 : 0 < bottomRowMult ν l := by
          rw [bottomRowMult_def]; exact List.count_pos_iff.mpr hlB
        rw [rightColMult_slideDiagram μ x.2.1 hbd.1 hbd.2] at h1
        rw [bottomRowMult_slideDiagram μ x.2.1 hbd.1 hbd.2, hB0 l] at h2
        split_ifs at h1 h2 <;> omega
      · intro j hj
        rw [durfee_slideDiagram, Finset.mem_Ico] at hj
        have hmem := mem_rightArm_of_isPrimaryDistinct x.1.2 hj.1
          (by rw [← Nat.Partition.durfee_ofPartition]; exact hj.2)
        have hpos : 0 < rightColMult μ j := by
          rw [rightColMult_def]; exact List.count_pos_iff.mpr hmem
        by_cases hS : j ∈ x.2.1
        · right
          rw [← List.count_pos_iff, ← bottomRowMult_def,
            bottomRowMult_slideDiagram μ x.2.1 hj.1 (le_of_lt hj.2), hB0 j]
          simp [hS, hpos]
        · left
          rw [← List.count_pos_iff, ← rightColMult_def,
            rightColMult_slideDiagram μ x.2.1 hj.1 (le_of_lt hj.2)]
          simp [hS, hpos]⟩
  invFun q :=
    let ν := YoungDiagram.ofPartition q.1
    let μ := unslideCompleteDiagram ν
    have hcard : μ.card = n :=
      (card_unslideCompleteDiagram ν).trans (YoungDiagram.card_ofPartition _)
    let p := μ.toPartition hcard
    have hp_prim : IsPrimary p := by
      rw [isPrimary_iff, YoungDiagram.ofPartition_toPartition]
      exact bottomLeg_unslideCompleteDiagram ν
    have hp_dist : IsPrimaryDistinct p := by
      rw [isPrimaryDistinct_iff_isPrimary_and_mem_rightArm]
      refine ⟨hp_prim, fun j hj ↦ ?_⟩
      rw [Nat.Partition.durfee_def, YoungDiagram.ofPartition_toPartition,
        durfee_unslideCompleteDiagram] at hj
      have hcomp := ((isCompleteBasis_iff q.1).mp q.2).2 j hj
      rw [Finset.mem_Ico] at hj
      rw [YoungDiagram.ofPartition_toPartition, ← List.count_pos_iff, ← rightColMult_def,
        rightColMult_unslideCompleteDiagram ν hj.1 (le_of_lt hj.2)]
      rcases hcomp with hR | hB
      · have : 0 < rightColMult ν j := by rw [rightColMult_def]; exact List.count_pos_iff.mpr hR
        omega
      · have : 0 < bottomRowMult ν j := by rw [bottomRowMult_def]; exact List.count_pos_iff.mpr hB
        omega
    ⟨⟨p, hp_dist⟩, ⟨ν.durfeeBottomLeg.rowLens.toFinset, by
      intro l hl
      rw [List.mem_toFinset] at hl ⊢
      have hbd := rowLens_mem_bounds ν.durfeeBottomLeg_rowLen_zero_le hl
      rw [YoungDiagram.ofPartition_toPartition, ← List.count_pos_iff, ← rightColMult_def,
        rightColMult_unslideCompleteDiagram ν hbd.1 hbd.2]
      have : 0 < bottomRowMult ν l := by rw [bottomRowMult_def]; exact List.count_pos_iff.mpr hl
      omega⟩⟩
  left_inv x := by
    obtain ⟨p, S⟩ := x
    let μ := YoungDiagram.ofPartition p.1
    have hprim : IsPrimary p.1 := ((isPrimaryDistinct_iff p.1).mp p.2).1
    have hbot : μ.durfeeBottomLeg = ⊥ := (isPrimary_iff p.1).mp hprim
    have hB0 : ∀ l, bottomRowMult μ l = 0 := fun l ↦ by
      rw [bottomRowMult_def, hbot, bot_rowLens]; rfl
    have hp_eq : (unslideCompleteDiagram (slideDiagram μ S.1)).toPartition
        ((card_unslideCompleteDiagram _).trans ((card_slideDiagram μ S.1).trans
          (YoungDiagram.card_ofPartition p.1))) = p.1 := by
      apply YoungDiagram.ofPartition_injective
      rw [YoungDiagram.ofPartition_toPartition]
      apply eq_of_durfee_mult_eq
      · rw [durfee_unslideCompleteDiagram, durfee_slideDiagram]
      · intro l hl1 hl2
        rw [durfee_unslideCompleteDiagram, durfee_slideDiagram] at hl2
        rw [rightColMult_unslideCompleteDiagram _ hl1 (by rwa [durfee_slideDiagram]),
          rightColMult_slideDiagram μ S.1 hl1 hl2,
          bottomRowMult_slideDiagram μ S.1 hl1 hl2, hB0 l]
        dsimp only [μ]
        split_ifs <;> omega
      · intro l _ _
        rw [bottomRowMult_def, bottomLeg_unslideCompleteDiagram, bot_rowLens, hB0 l]; rfl
    have hS_eq : (slideDiagram μ S.1).durfeeBottomLeg.rowLens.toFinset = S.1 := by
      ext l
      rw [List.mem_toFinset, ← List.count_pos_iff, ← bottomRowMult_def]
      constructor
      · intro hpos
        have hmem : l ∈ (slideDiagram μ S.1).durfeeBottomLeg.rowLens := by
          rw [← List.count_pos_iff, ← bottomRowMult_def]; exact hpos
        have hbd := rowLens_mem_bounds
          ((slideDiagram μ S.1).durfeeBottomLeg_rowLen_zero_le.trans_eq
            (durfee_slideDiagram μ S.1)) hmem
        rw [bottomRowMult_slideDiagram μ S.1 hbd.1 hbd.2, hB0 l] at hpos
        by_contra hnot
        simp [hnot] at hpos
      · intro hl
        have hlR : l ∈ μ.durfeeRightArm.rowLens := List.mem_toFinset.mp (S.2 hl)
        have hbd := rowLens_mem_bounds μ.durfeeRightArm_rowLen_zero_le hlR
        rw [bottomRowMult_slideDiagram μ S.1 hbd.1 hbd.2, hB0 l]
        simp only [hl, ↓reduceIte, zero_add, rightColMult_def]
        exact List.count_pos_iff.mpr hlR
    refine sigma_subtype_ext
      (Q := fun a ↦ (YoungDiagram.ofPartition a).durfeeRightArm.rowLens.toFinset) ?_ ?_
    · dsimp only
      simpa only [YoungDiagram.ofPartition_toPartition] using hp_eq
    · dsimp only
      simpa only [YoungDiagram.ofPartition_toPartition] using hS_eq
  right_inv q := by
    apply Subtype.ext
    apply YoungDiagram.ofPartition_injective
    dsimp only
    rw [YoungDiagram.ofPartition_toPartition, YoungDiagram.ofPartition_toPartition]
    set ν := YoungDiagram.ofPartition q.1
    have hbasis : IsBasisDiagram ν := ((isCompleteBasis_iff q.1).mp q.2).1
    have hB0 : ∀ l, bottomRowMult (unslideCompleteDiagram ν) l = 0 := fun l ↦ by
      rw [bottomRowMult_def, bottomLeg_unslideCompleteDiagram, bot_rowLens]; rfl
    apply eq_of_durfee_mult_eq
    · rw [durfee_slideDiagram, durfee_unslideCompleteDiagram]
    · intro l hl1 hl2
      rw [durfee_slideDiagram, durfee_unslideCompleteDiagram] at hl2
      rw [rightColMult_slideDiagram _ _ hl1 (by rwa [durfee_unslideCompleteDiagram]),
        rightColMult_unslideCompleteDiagram ν hl1 hl2]
      have hdisj := basisChar_mult_zero hbasis l
      by_cases hmem : l ∈ ν.durfeeBottomLeg.rowLens.toFinset
      · simp only [hmem, ↓reduceIte]
        rw [List.mem_toFinset, ← List.count_pos_iff, ← bottomRowMult_def] at hmem
        omega
      · simp only [hmem, ↓reduceIte]
        rw [List.mem_toFinset, ← List.count_pos_iff, ← bottomRowMult_def] at hmem
        omega
    · intro l hl1 hl2
      rw [durfee_slideDiagram, durfee_unslideCompleteDiagram] at hl2
      rw [bottomRowMult_slideDiagram _ _ hl1 (by rwa [durfee_unslideCompleteDiagram]),
        hB0 l, rightColMult_unslideCompleteDiagram ν hl1 hl2]
      have hdisj := basisChar_mult_zero hbasis l
      by_cases hmem : l ∈ ν.durfeeBottomLeg.rowLens.toFinset
      · simp only [hmem, ↓reduceIte, zero_add]
        rw [List.mem_toFinset, ← List.count_pos_iff, ← bottomRowMult_def] at hmem
        omega
      · simp only [hmem, ↓reduceIte, add_zero]
        rw [List.mem_toFinset, ← List.count_pos_iff, ← bottomRowMult_def] at hmem
        omega

/-- The sliding bijection preserves the Durfee square size. -/
theorem durfee_completeBasisEquivPrimarySlide (n : ℕ)
    (x : Σ p : {p : Nat.Partition n // IsPrimaryDistinct p},
      {S : Finset ℕ // S ⊆ (YoungDiagram.ofPartition p.1).durfeeRightArm.rowLens.toFinset}) :
    (completeBasisEquivPrimarySlide n x).1.durfee = x.1.1.durfee := by
  simp only [completeBasisEquivPrimarySlide, Equiv.coe_fn_mk]
  rw [Nat.Partition.durfee_def, YoungDiagram.ofPartition_toPartition,
    durfee_slideDiagram, Nat.Partition.durfee_ofPartition]

/-- Under the sliding bijection, the signature of the complete basis partition equals `S.card`. -/
theorem partSignature_completeBasisEquivPrimarySlide (n : ℕ)
    (x : Σ p : {p : Nat.Partition n // IsPrimaryDistinct p},
      {S : Finset ℕ // S ⊆ (YoungDiagram.ofPartition p.1).durfeeRightArm.rowLens.toFinset}) :
    partSignature (completeBasisEquivPrimarySlide n x).1 = x.2.1.card := by
  have hdiag : IsBasisDiagram (YoungDiagram.ofPartition (completeBasisEquivPrimarySlide n x).1) :=
    ((isCompleteBasis_iff _).mp (completeBasisEquivPrimarySlide n x).2).1
  rw [partSignature_def, signature_eq_bottomDistinctCount hdiag, bottomDistinctCount_def]
  let μ := YoungDiagram.ofPartition x.1.1
  have hprim : IsPrimary x.1.1 := ((isPrimaryDistinct_iff x.1.1).mp x.1.2).1
  have hbot : μ.durfeeBottomLeg = ⊥ := (isPrimary_iff x.1.1).mp hprim
  have hB0 : ∀ l, bottomRowMult μ l = 0 := fun l ↦ by
    rw [bottomRowMult_def, hbot, bot_rowLens]; rfl
  let β := (YoungDiagram.ofPartition (completeBasisEquivPrimarySlide n x).1).durfeeBottomLeg
  have hfin : β.rowLens.toFinset = x.2.1 := by
    simp only [β, completeBasisEquivPrimarySlide, Equiv.coe_fn_mk,
      YoungDiagram.ofPartition_toPartition]
    ext l
    rw [List.mem_toFinset, ← List.count_pos_iff, ← bottomRowMult_def]
    constructor
    · intro hpos
      have hmem : l ∈ (slideDiagram μ x.2.1).durfeeBottomLeg.rowLens := by
        rw [← List.count_pos_iff, ← bottomRowMult_def]; exact hpos
      have hbd := rowLens_mem_bounds
        ((slideDiagram μ x.2.1).durfeeBottomLeg_rowLen_zero_le.trans_eq
          (durfee_slideDiagram μ x.2.1)) hmem
      rw [bottomRowMult_slideDiagram μ x.2.1 hbd.1 hbd.2, hB0 l] at hpos
      by_contra hnot
      simp [hnot] at hpos
    · intro hl
      have hlR : l ∈ μ.durfeeRightArm.rowLens := List.mem_toFinset.mp (x.2.2 hl)
      have hbd := rowLens_mem_bounds μ.durfeeRightArm_rowLen_zero_le hlR
      rw [bottomRowMult_slideDiagram μ x.2.1 hbd.1 hbd.2, hB0 l]
      simp only [hl, ↓reduceIte, zero_add, rightColMult_def]
      exact List.count_pos_iff.mpr hlR
  rw [hfin]

/-- The signature of any partition of `n` is at most `n`. -/
theorem partSignature_le_card {n : ℕ} (p : Nat.Partition n) : partSignature p ≤ n := by
  rw [partSignature_def, signature_def]
  have h1 : (Finset.univ.filter fun i : Fin (YoungDiagram.ofPartition p).durfee ↦
      rankDiff (YoungDiagram.ofPartition p) i < 0).card ≤
      (YoungDiagram.ofPartition p).durfee := by
    calc _ ≤ (Finset.univ : Finset (Fin (YoungDiagram.ofPartition p).durfee)).card :=
          Finset.card_filter_le _ _
      _ = (YoungDiagram.ofPartition p).durfee := Finset.card_fin _
  have h2 : p.durfee ≤ p.durfee ^ 2 := by nlinarith
  have h3 : p.durfee ^ 2 ≤ n := Nat.Partition.durfee_sq_le p
  have hd : (YoungDiagram.ofPartition p).durfee = p.durfee := Nat.Partition.durfee_ofPartition p
  omega

private theorem sum_powerset_pow {R : Type*} [CommSemiring R] (A : Finset ℕ) (z : R) :
    ∑ S ∈ A.powerset, z ^ S.card = (1 + z) ^ A.card := by
  classical
  induction A using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.powerset_insert, Finset.sum_union, Finset.card_insert_of_notMem ha,
      pow_succ, mul_add, mul_one, ih]
    · congr 1
      rw [Finset.sum_image]
      · rw [← ih, Finset.sum_mul]
        refine Finset.sum_congr rfl fun t ht ↦ ?_
        have hnot : a ∉ t := fun hmem ↦ ha (Finset.mem_powerset.mp ht hmem)
        rw [Finset.card_insert_of_notMem hnot, pow_succ]
      · intro x hx y hy hxy
        have hx' : a ∉ x := fun hmem ↦ ha (Finset.mem_powerset.mp hx hmem)
        have hy' : a ∉ y := fun hmem ↦ ha (Finset.mem_powerset.mp hy hmem)
        have := congrArg (fun u ↦ u.erase a) hxy
        simpa [Finset.erase_insert hx', Finset.erase_insert hy'] using this
    · rw [Finset.disjoint_left]
      intro t ht hmem
      rw [Finset.mem_image] at hmem
      obtain ⟨u, _, rfl⟩ := hmem
      exact ha (Finset.mem_powerset.mp ht (Finset.mem_insert_self a u))

private theorem card_rightArm_toFinset_of_isPrimaryDistinct {n : ℕ} {p : Nat.Partition n}
    (hp : IsPrimaryDistinct p) :
    (YoungDiagram.ofPartition p).durfeeRightArm.rowLens.toFinset.card =
      if p.durfee ∈ (YoungDiagram.ofPartition p).durfeeRightArm.rowLens then p.durfee
      else p.durfee - 1 := by
  let μ := YoungDiagram.ofPartition p
  let A := μ.durfeeRightArm.rowLens.toFinset
  have hsub : A ⊆ Finset.Icc 1 p.durfee := by
    intro l hl
    rw [List.mem_toFinset] at hl
    rw [Finset.mem_Icc]
    refine ⟨YoungDiagram.pos_of_mem_rowLens _ l hl, ?_⟩
    obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hl
    rw [YoungDiagram.get_rowLens, ← Nat.Partition.durfee_ofPartition]
    exact (μ.durfeeRightArm.rowLen_anti 0 idx (Nat.zero_le _)).trans
      μ.durfeeRightArm_rowLen_zero_le
  split_ifs with hk
  · have hEq : A = Finset.Icc 1 p.durfee := by
      apply Finset.Subset.antisymm hsub
      intro l hl
      rw [Finset.mem_Icc] at hl
      rw [List.mem_toFinset]
      by_cases hlk : l = p.durfee
      · rwa [hlk]
      · exact mem_rightArm_of_isPrimaryDistinct hp hl.1 (by omega)
    change A.card = p.durfee
    rw [hEq, Nat.card_Icc]
    have hpos : 0 < p.durfee := YoungDiagram.pos_of_mem_rowLens _ _ hk
    omega
  · have hEq : A = Finset.Ico 1 p.durfee := by
      ext l
      rw [Finset.mem_Ico]
      constructor
      · intro hl
        have hIcc := Finset.mem_Icc.mp (hsub hl)
        have hne : l ≠ p.durfee := fun h ↦ hk (h ▸ List.mem_toFinset.mp hl)
        omega
      · intro ⟨h1, h2⟩
        exact List.mem_toFinset.mpr (mem_rightArm_of_isPrimaryDistinct hp h1 h2)
    change A.card = p.durfee - 1
    rw [hEq, Nat.card_Ico]

/-- Signature-weighted sum over complete basis partitions of `n` with Durfee size `k` expressed
as a sum over primary distinct partitions of `n` with Durfee size `k`. -/
theorem sum_completeBasis_z_pow_fixed_durfee {R : Type*} [CommSemiring R]
    (n k : ℕ) (z : R) :
    ∑ q ∈ Finset.univ.filter (fun q : Nat.Partition n ↦ IsCompleteBasis q ∧ q.durfee = k),
        z ^ partSignature q =
      ∑ p ∈ Finset.univ.filter (fun p : Nat.Partition n ↦ IsPrimaryDistinct p ∧ p.durfee = k),
        (1 + z) ^
          (if k ∈ (YoungDiagram.ofPartition p).durfeeRightArm.rowLens then k else k - 1) := by
  classical
  let e := completeBasisEquivPrimarySlide n
  have h1 : ∑ q ∈ Finset.univ.filter (fun q : Nat.Partition n ↦ IsCompleteBasis q ∧ q.durfee = k),
      z ^ partSignature q =
      ∑ q : {q : Nat.Partition n // IsCompleteBasis q},
        if q.1.durfee = k then z ^ partSignature q.1 else 0 := by
    conv_lhs => rw [← Finset.filter_filter, Finset.sum_filter]
    exact Finset.sum_subtype (p := fun q : Nat.Partition n ↦ IsCompleteBasis q)
      (Finset.univ.filter fun q : Nat.Partition n ↦ IsCompleteBasis q) (fun _ ↦ by simp)
      (fun q ↦ if q.durfee = k then z ^ partSignature q else 0)
  rw [h1]
  rw [← Equiv.sum_comp e]
  dsimp only [e]
  simp_rw [durfee_completeBasisEquivPrimarySlide, partSignature_completeBasisEquivPrimarySlide]
  rw [Fintype.sum_sigma]
  have h2 : ∀ p : {p : Nat.Partition n // IsPrimaryDistinct p},
      (∑ S : {S : Finset ℕ //
          S ⊆ (YoungDiagram.ofPartition p.1).durfeeRightArm.rowLens.toFinset},
        if p.1.durfee = k then z ^ S.1.card else 0) =
      if p.1.durfee = k then
        (1 + z) ^ (if k ∈ (YoungDiagram.ofPartition p.1).durfeeRightArm.rowLens then k else k - 1)
      else 0 := by
    intro p
    by_cases hpk : p.1.durfee = k
    · simp only [hpk, ↓reduceIte]
      set A := (YoungDiagram.ofPartition p.1).durfeeRightArm.rowLens.toFinset
      have hpow : ∑ S : {S : Finset ℕ // S ⊆ A}, z ^ S.1.card = ∑ S ∈ A.powerset, z ^ S.card :=
        (Finset.sum_subtype (p := fun S : Finset ℕ ↦ S ⊆ A) A.powerset
          (fun _ ↦ Finset.mem_powerset) (fun S ↦ z ^ S.card)).symm
      rw [hpow, sum_powerset_pow, card_rightArm_toFinset_of_isPrimaryDistinct p.2, hpk]
    · simp [hpk]
  simp_rw [h2]
  have hsub_back :
      (∑ p : {p : Nat.Partition n // IsPrimaryDistinct p},
        if p.1.durfee = k then
          (1 + z) ^ (if k ∈ (YoungDiagram.ofPartition p.1).durfeeRightArm.rowLens then k else k - 1)
        else 0) =
      ∑ p ∈ Finset.univ.filter (fun p : Nat.Partition n ↦ IsPrimaryDistinct p),
        if p.durfee = k then
          (1 + z) ^ (if k ∈ (YoungDiagram.ofPartition p).durfeeRightArm.rowLens then k else k - 1)
        else 0 :=
    (Finset.sum_subtype (p := fun p : Nat.Partition n ↦ IsPrimaryDistinct p)
      (Finset.univ.filter fun p : Nat.Partition n ↦ IsPrimaryDistinct p) (fun _ ↦ by simp)
      (fun p ↦ if p.durfee = k then
        (1 + z) ^ (if k ∈ (YoungDiagram.ofPartition p).durfeeRightArm.rowLens then k else k - 1)
      else 0)).symm
  rw [hsub_back, ← Finset.sum_filter, Finset.filter_filter]

/-- Signature-weighted polynomial identity connecting complete basis partitions of $n$ to
partitions of $n$ whose parts differ by at least $3$. -/
theorem completeBasis_sig_poly {R : Type*} [CommSemiring R] (n : ℕ) (z : R) :
    ∑ j ∈ Finset.range (n + 1), (completeBasisSigCount n j : R) * z ^ j =
      ∑ p ∈ Finset.univ.filter (fun p : Nat.Partition n ↦ IsDiffAtLeast 3 p),
        if 1 ∈ p.parts then (1 + z) ^ (p.parts.card - 1) else (1 + z) ^ p.parts.card := by
  classical
  have hLHS : ∑ j ∈ Finset.range (n + 1), (completeBasisSigCount n j : R) * z ^ j =
      ∑ q ∈ Finset.univ.filter (fun q : Nat.Partition n ↦ IsCompleteBasis q),
        z ^ partSignature q := by
    rw [← Finset.sum_fiberwise_of_maps_to
      (g := partSignature)
      (t := Finset.range (n + 1))
      (fun q _ ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (partSignature_le_card q)))]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [completeBasisSigCount_def, Finset.filter_filter]
    have hconst : ∑ q ∈ Finset.univ.filter (fun q : Nat.Partition n ↦
        IsCompleteBasis q ∧ partSignature q = j), z ^ partSignature q =
        ∑ _q ∈ Finset.univ.filter (fun q : Nat.Partition n ↦
          IsCompleteBasis q ∧ partSignature q = j), z ^ j :=
      Finset.sum_congr rfl fun q hq ↦ by rw [(Finset.mem_filter.mp hq).2.2]
    rw [hconst, Finset.sum_const, nsmul_eq_mul]
  rw [hLHS]
  have hdurfee_le : ∀ p : Nat.Partition n, p.durfee ∈ Finset.range (n + 1) := fun p ↦ by
    have h1 : p.durfee ≤ p.durfee ^ 2 := by nlinarith
    have h2 : p.durfee ^ 2 ≤ n := Nat.Partition.durfee_sq_le p
    exact Finset.mem_range.mpr (by omega)
  have hcard_le : ∀ p : Nat.Partition n, p.parts.card ∈ Finset.range (n + 1) := fun p ↦ by
    have hlen : (YoungDiagram.ofPartition p).rowLens.length = p.parts.card :=
      rowLens_length_ofPartition p
    have hsum : (YoungDiagram.ofPartition p).rowLens.sum = n := by
      rw [YoungDiagram.sum_rowLens_eq_card, YoungDiagram.card_ofPartition]
    have hle : (YoungDiagram.ofPartition p).rowLens.length ≤
        (YoungDiagram.ofPartition p).rowLens.sum := by
      have hall : ∀ x ∈ (YoungDiagram.ofPartition p).rowLens, 1 ≤ x :=
        fun x hx ↦ YoungDiagram.pos_of_mem_rowLens _ x hx
      calc (YoungDiagram.ofPartition p).rowLens.length
          = ((YoungDiagram.ofPartition p).rowLens.map fun _ ↦ 1).sum := by simp
        _ ≤ ((YoungDiagram.ofPartition p).rowLens.map id).sum :=
            List.sum_le_sum hall
        _ = (YoungDiagram.ofPartition p).rowLens.sum := by simp
    exact Finset.mem_range.mpr (by omega)
  rw [← Finset.sum_fiberwise_of_maps_to (g := Nat.Partition.durfee)
    (t := Finset.range (n + 1)) (fun q _ ↦ hdurfee_le q)]
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun p : Nat.Partition n ↦ p.parts.card)
    (t := Finset.range (n + 1)) (fun p _ ↦ hcard_le p)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.filter_filter, Finset.filter_filter, sum_completeBasis_z_pow_fixed_durfee]
  have hprim_card : Finset.univ.filter (fun p : Nat.Partition n ↦
      IsPrimaryDistinct p ∧ p.durfee = k) =
      Finset.univ.filter (fun p : Nat.Partition n ↦
        IsPrimaryDistinct p ∧ p.parts.card = k) := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨hp, hd⟩ ↦
        ⟨hp, by rw [parts_card_eq_durfee_of_isPrimary ((isPrimaryDistinct_iff p).mp hp).1, hd]⟩,
      fun ⟨hp, hc⟩ ↦
        ⟨hp, by rw [← parts_card_eq_durfee_of_isPrimary ((isPrimaryDistinct_iff p).mp hp).1, hc]⟩⟩
  rw [hprim_card]
  have hs1 : ∑ p ∈ Finset.univ.filter (fun p : Nat.Partition n ↦
      IsPrimaryDistinct p ∧ p.parts.card = k),
      (1 + z) ^ (if k ∈ (YoungDiagram.ofPartition p).durfeeRightArm.rowLens then k else k - 1) =
      ∑ p : {p : Nat.Partition n // IsPrimaryDistinct p ∧ p.parts.card = k},
        (1 + z) ^
          (if k ∈ (YoungDiagram.ofPartition p.1).durfeeRightArm.rowLens then k else k - 1) :=
    Finset.sum_subtype
      (p := fun p : Nat.Partition n ↦ IsPrimaryDistinct p ∧ p.parts.card = k)
      (Finset.univ.filter fun p : Nat.Partition n ↦ IsPrimaryDistinct p ∧ p.parts.card = k)
      (fun _ ↦ by simp)
      (fun p ↦ (1 + z) ^
        (if k ∈ (YoungDiagram.ofPartition p).durfeeRightArm.rowLens then k else k - 1))
  have hs2 : ∑ q ∈ Finset.univ.filter (fun q : Nat.Partition n ↦
      IsDiffAtLeast 3 q ∧ q.parts.card = k),
      (if 1 ∈ q.parts then (1 + z) ^ (q.parts.card - 1) else (1 + z) ^ q.parts.card) =
      ∑ q : {q : Nat.Partition n // IsDiffAtLeast 3 q ∧ q.parts.card = k},
        (if 1 ∈ q.1.parts then (1 + z) ^ (q.1.parts.card - 1) else (1 + z) ^ q.1.parts.card) :=
    Finset.sum_subtype
      (p := fun q : Nat.Partition n ↦ IsDiffAtLeast 3 q ∧ q.parts.card = k)
      (Finset.univ.filter fun q : Nat.Partition n ↦ IsDiffAtLeast 3 q ∧ q.parts.card = k)
      (fun _ ↦ by simp)
      (fun q ↦ if 1 ∈ q.parts then (1 + z) ^ (q.parts.card - 1) else (1 + z) ^ q.parts.card)
  rw [hs1, hs2, ← Equiv.sum_comp (primaryDistinctEquivD3 n k)]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  have hqc : (primaryDistinctEquivD3 n k p).1.parts.card = k :=
    (primaryDistinctEquivD3 n k p).2.2
  rw [hqc]
  by_cases hk : k = 0
  · subst hk
    have h0 : (primaryDistinctEquivD3 n 0 p).1.parts = 0 := Multiset.card_eq_zero.mp hqc
    simp [h0]
  · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk
    have hiff := mem_rightArm_iff_one_notMem_primaryDistinctEquivD3 hk1 p
    by_cases h1 : 1 ∈ (primaryDistinctEquivD3 n k p).1.parts
    · have hnot : k ∉ (YoungDiagram.ofPartition p.1).durfeeRightArm.rowLens :=
        fun h ↦ hiff.mp h h1
      simp [h1, hnot]
    · have hmem : k ∈ (YoungDiagram.ofPartition p.1).durfeeRightArm.rowLens := hiff.mpr h1
      simp [h1, hmem]

end Papers.arxiv_2507_14734
