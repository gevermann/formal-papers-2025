module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Junchao Zhang, "Verification Challenges in
   Sparse Matrix Vector Multiplication in High Performance Computing: Part I", arXiv:2510.13427,
   https://arxiv.org/abs/2510.13427v1, DOI: https://doi.org/10.4204/EPTCS.432.11. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_13427.Defs

/-!
# PETSc MPI Block Layouts, `MPI_Exscan` Offsets, and Global-to-Local Partitioning

Formalization of the MPI row/column block distribution, Verification Condition 1
($\sum m = M$, $\sum n = N$), even-distribution characterization (including sharpness for
user-supplied layouts), `MPI_Exscan` prefix sums, `mpibasic.c` displacement recurrence (`disp[]`),
disjoint rank-interval partition, and `VECMPI` vector slicing from Section 4 and Appendix B
(`mpibasic.c`) of Junchao Zhang, *Verification Challenges in Sparse Matrix Vector Multiplication
in High Performance Computing: Part I* (`arXiv:2510.13427v1`, EPTCS 432, 2025, pp. 98–105).

## Main declarations

- **PETSc block distribution & evenness**: `Papers.arxiv_2510_13427.petscBlockSize_of_lt`,
  `Papers.arxiv_2510_13427.petscBlockSize_of_le`,
  `Papers.arxiv_2510_13427.petscBlockSize_sub_le_one`,
  `Papers.arxiv_2510_13427.petscBlockSize_const_iff_mod_eq_zero`,
  `Papers.arxiv_2510_13427.MpiLayout.isEven_petscDefaultLayout_iff`,
  `Papers.arxiv_2510_13427.exists_not_isEven_of_mod_eq_zero`.
- **`MPI_Exscan` offsets & `disp[]` recurrence**:
  `Papers.arxiv_2510_13427.MpiLayout.exscanOffset_zero`,
  `Papers.arxiv_2510_13427.MpiLayout.exscanOffset_succ`,
  `Papers.arxiv_2510_13427.MpiLayout.exscanOffset_add_localSize_le`,
  `Papers.arxiv_2510_13427.MpiLayout.exscanOffset_petscDefaultLayout`,
  `Papers.arxiv_2510_13427.mpiDispRec`,
  `Papers.arxiv_2510_13427.mpiDispRec_eq_exscanOffset`.
- **Global-to-local bijection & vector slicing**:
  `Papers.arxiv_2510_13427.MpiLayout.rankInterval`,
  `Papers.arxiv_2510_13427.MpiLayout.disjoint_rankInterval`,
  `Papers.arxiv_2510_13427.MpiLayout.biUnion_rankInterval`,
  `Papers.arxiv_2510_13427.MpiLayout.globalIndex`,
  `Papers.arxiv_2510_13427.MpiLayout.existsUnique_globalIndex`,
  `Papers.arxiv_2510_13427.MpiLayout.ownerRank`,
  `Papers.arxiv_2510_13427.MpiLayout.localIndex`,
  `Papers.arxiv_2510_13427.MpiLayout.sigmaEquivFin`,
  `Papers.arxiv_2510_13427.distributeVec`.

## Source correspondence

- `main.tex`:
  - Section 4 (lines 169–175, 217–219, 224) & Appendix B (`mpibasic.c`, lines 376–386):
    PETSc block formula, Verification Condition 1, evenness vs `N % size`, and `MPI_Exscan`
    start offsets `rstart`, `cstart` → `petscBlockSize_const_iff_mod_eq_zero`,
    `MpiLayout.isEven_petscDefaultLayout_iff`, `exists_not_isEven_of_mod_eq_zero`,
    `MpiLayout.exscanOffset_zero`, `MpiLayout.exscanOffset_succ`,
    `MpiLayout.exscanOffset_petscDefaultLayout`.
  - Section 4 (lines 179–180) & Appendix B (`mpibasic.c`, lines 401–412, 423–424):
    recursive `disp[]` computation and vector slicing `Xa + cstart`, `Ya + rstart`, `Za + rstart`
    → `mpiDispRec`, `mpiDispRec_eq_exscanOffset`, `MpiLayout.sigmaEquivFin`, `distributeVec`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2510_13427

/-! ### 1. PETSc Block Distribution Properties and Evenness Sharpness -/

/-- Ranks strictly below the remainder `total % size` receive `total / size + 1` elements. -/
@[simp, grind =]
theorem petscBlockSize_of_lt (total size rank : ℕ) (h : rank < total % size) :
    petscBlockSize total size rank = total / size + 1 := by
  simp [petscBlockSize_def, h]

/-- Ranks at or above the remainder `total % size` receive `total / size` elements. -/
@[simp, grind =]
theorem petscBlockSize_of_le (total size rank : ℕ) (h : total % size ≤ rank) :
    petscBlockSize total size rank = total / size := by
  have hnot : ¬ rank < total % size := not_lt_of_ge h
  simp [petscBlockSize_def, hnot]

/-- When `total % size = 0`, every rank receives `total / size` elements. -/
theorem petscBlockSize_of_mod_eq_zero (total size rank : ℕ) (h : total % size = 0) :
    petscBlockSize total size rank = total / size := by
  simp [h]

/-- Lower bound: every rank receives at least `total / size` elements under `petscBlockSize`. -/
theorem div_le_petscBlockSize (total size rank : ℕ) :
    total / size ≤ petscBlockSize total size rank :=
  Nat.le_add_right (total / size) _

/-- Upper bound: every rank receives at most `total / size + 1` elements under `petscBlockSize`. -/
theorem petscBlockSize_le_div_add_one (total size rank : ℕ) :
    petscBlockSize total size rank ≤ total / size + 1 := by
  rw [petscBlockSize_def]; split_ifs <;> omega

/-- Load-balance bound: the difference in block size between any two ranks is at most `1`. -/
theorem petscBlockSize_sub_le_one (total size r₁ r₂ : ℕ) :
    petscBlockSize total size r₁ - petscBlockSize total size r₂ ≤ 1 := by
  have h₁ := petscBlockSize_le_div_add_one total size r₁
  have h₂ := div_le_petscBlockSize total size r₂
  omega

/-- `petscBlockSize total size` is antitone in the rank index. -/
theorem petscBlockSize_anti (total size : ℕ) : Antitone (petscBlockSize total size) := by
  intro r₁ r₂ hle; rw [petscBlockSize_def, petscBlockSize_def]; split_ifs <;> omega

/-- Prefix sum of `petscBlockSize total size` over all `size` ranks in `Finset.range size`. -/
theorem sum_range_petscBlockSize_eq (total size : ℕ) (hsize : 0 < size) :
    ∑ r ∈ Finset.range size, petscBlockSize total size r = total := by
  rw [sum_range_petscBlockSize]
  have hmin : min size (total % size) = total % size :=
    Nat.min_eq_right (le_of_lt (Nat.mod_lt total hsize))
  rw [hmin, Nat.div_add_mod]

/-- Under `petscBlockSize`, every rank `r : Fin size` has local size equal to `N / size` if and
only if `N % size = 0`. -/
theorem forall_petscBlockSize_eq_div_iff_mod_eq_zero (N size : ℕ) (hsize : 0 < size) :
    (∀ r : Fin size, petscBlockSize N size r.val = N / size) ↔ N % size = 0 := by
  refine ⟨fun h ↦ ?_, fun hmod r ↦ petscBlockSize_of_mod_eq_zero N size r.val hmod⟩
  by_contra hmod
  have h0 := h ⟨0, hsize⟩
  rw [petscBlockSize_of_lt N size 0 (Nat.pos_of_ne_zero hmod)] at h0; omega

/-- **Even-Distribution Characterization**: for `0 < size`, all MPI ranks receive equal block size
under `petscBlockSize` if and only if `N % size = 0`. This justifies testing `N % size` to
dispatch between `MPI_Allgather` and `MPI_Allgatherv` under the PETSc default block formula. -/
theorem petscBlockSize_const_iff_mod_eq_zero (N size : ℕ) (hsize : 0 < size) :
    (∀ r₁ r₂ : Fin size, petscBlockSize N size r₁.val = petscBlockSize N size r₂.val) ↔
      N % size = 0 := by
  constructor
  · intro hconst
    by_contra hmod
    have hpos : 0 < N % size := Nat.pos_of_ne_zero hmod
    have heq := hconst ⟨0, hsize⟩ ⟨N % size, Nat.mod_lt N hsize⟩
    rw [petscBlockSize_of_lt N size 0 hpos, petscBlockSize_of_le N size (N % size) le_rfl] at heq
    omega
  · intro hmod r₁ r₂
    rw [petscBlockSize_of_mod_eq_zero N size r₁.val hmod,
      petscBlockSize_of_mod_eq_zero N size r₂.val hmod]

/-- **Sharpness for User-Supplied Layouts (`main.tex` lines 218–219)**: when a user chooses local
sizes arbitrarily (not via `petscBlockSize`), `N % size = 0` does *not* imply `L.IsEven`; one must
explicitly check that all local sizes `n` are equal across ranks. -/
theorem exists_not_isEven_of_mod_eq_zero :
    ∃ L : MpiLayout 2 4, 4 % 2 = 0 ∧ ¬ L.IsEven := by
  refine ⟨⟨![3, 1], by decide⟩, rfl, fun h ↦ ?_⟩
  have h01 := h 0 1
  simp at h01

namespace MpiLayout

variable {size total : ℕ}

/-- Every rank's local size is bounded above by the global dimension `total`. -/
theorem localSize_le_total (L : MpiLayout size total) (r : Fin size) : L.localSize r ≤ total :=
  calc L.localSize r ≤ ∑ k : Fin size, L.localSize k :=
      Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ r)
    _ = total := L.sum_localSize

/-- In an evenly distributed layout, `size * L.localSize r = total` for every rank `r`. -/
theorem IsEven.mul_localSize_eq_total {L : MpiLayout size total} (hL : L.IsEven) (r : Fin size) :
    size * L.localSize r = total := by
  have hsum : ∑ k : Fin size, L.localSize k = ∑ _k : Fin size, L.localSize r :=
    Finset.sum_congr rfl fun k _ ↦ hL k r
  rw [L.sum_localSize, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hsum
  exact hsum.symm

/-- In an evenly distributed layout with `0 < size`, `total % size = 0` and every rank has
`L.localSize r = total / size`. -/
theorem IsEven.localSize_eq_div_and_mod_eq_zero {L : MpiLayout size total} (hL : L.IsEven)
    (r : Fin size) : L.localSize r = total / size ∧ total % size = 0 := by
  have hsize : 0 < size := r.pos
  have hmul := hL.mul_localSize_eq_total r
  refine ⟨?_, ?_⟩
  · calc L.localSize r = (size * L.localSize r) / size := (Nat.mul_div_cancel_left _ hsize).symm
      _ = total / size := by rw [hmul]
  · calc total % size = (size * L.localSize r) % size := by rw [hmul]
      _ = 0 := Nat.mul_mod_right _ _

/-- The default PETSc block layout `petscDefaultLayout size total hsize` is evenly distributed if
and only if `total % size = 0`. -/
@[simp]
theorem isEven_petscDefaultLayout_iff (size total : ℕ) (hsize : 0 < size) :
    (petscDefaultLayout size total hsize).IsEven ↔ total % size = 0 :=
  petscBlockSize_const_iff_mod_eq_zero total size hsize

/-! ### 2. Exclusive Scan (`MPI_Exscan`) Offsets and `disp[]` Recurrence -/

/-- Rank `0` has exclusive scan offset `0` (`if (rank == 0) A.rstart = 0;`). -/
@[simp, grind =]
theorem exscanOffset_zero (L : MpiLayout size total) (hsize : 0 < size) :
    L.exscanOffset ⟨0, hsize⟩ = 0 := by
  rw [exscanOffset_def]
  refine Finset.sum_eq_zero fun k hk ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def] at hk; omega

/-- On `Fin (n + 1)`, `L.exscanOffset 0 = 0`. -/
@[simp]
theorem exscanOffset_zero' {n : ℕ} (L : MpiLayout (n + 1) total) :
    L.exscanOffset 0 = 0 := L.exscanOffset_zero (Nat.succ_pos n)

/-- Step recurrence for `exscanOffset`:
`L.exscanOffset ⟨r + 1, h⟩ = L.exscanOffset ⟨r, _⟩ + L.localSize ⟨r, _⟩`, matching
`disp[i] = disp[i - 1] + recvcounts[i - 1]`. -/
theorem exscanOffset_succ (L : MpiLayout size total) (r : ℕ) (h : r + 1 < size) :
    L.exscanOffset ⟨r + 1, h⟩ =
      L.exscanOffset ⟨r, Nat.lt_of_succ_lt h⟩ + L.localSize ⟨r, Nat.lt_of_succ_lt h⟩ := by
  let r₀ : Fin size := ⟨r, Nat.lt_of_succ_lt h⟩
  let r₁ : Fin size := ⟨r + 1, h⟩
  have hfilter : Finset.univ.filter (fun k : Fin size ↦ k < r₁) =
      insert r₀ (Finset.univ.filter (fun k : Fin size ↦ k < r₀)) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Fin.lt_def, Fin.ext_iff, r₀, r₁]; omega
  have hnot : r₀ ∉ Finset.univ.filter (fun k : Fin size ↦ k < r₀) := by simp
  change L.exscanOffset r₁ = L.exscanOffset r₀ + L.localSize r₀
  rw [exscanOffset_def, exscanOffset_def, hfilter, Finset.sum_insert hnot, add_comm]

/-- Monotonicity of `exscanOffset`. -/
theorem exscanOffset_mono (L : MpiLayout size total) : Monotone L.exscanOffset := by
  intro r₁ r₂ hle
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun k hk ↦ ?_) (fun _ _ _ ↦ Nat.zero_le _)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
  exact lt_of_lt_of_le hk hle

/-- If `r₁ < r₂`, the upper boundary `L.exscanOffset r₁ + L.localSize r₁` of rank `r₁` is at most
the starting offset `L.exscanOffset r₂` of rank `r₂`. -/
theorem exscanOffset_add_localSize_le_of_lt (L : MpiLayout size total) {r₁ r₂ : Fin size}
    (hlt : r₁ < r₂) : L.exscanOffset r₁ + L.localSize r₁ ≤ L.exscanOffset r₂ := by
  have hnot : r₁ ∉ Finset.univ.filter (fun k : Fin size ↦ k < r₁) := by simp
  rw [exscanOffset_def, exscanOffset_def, add_comm, ← Finset.sum_insert hnot]
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun k hk ↦ ?_) (fun _ _ _ ↦ Nat.zero_le _)
  simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
  rcases hk with rfl | hk
  · exact hlt
  · exact lt_trans hk hlt

/-- For every rank `r : Fin size`, `L.exscanOffset r + L.localSize r ≤ total`. -/
theorem exscanOffset_add_localSize_le (L : MpiLayout size total) (r : Fin size) :
    L.exscanOffset r + L.localSize r ≤ total := by
  have hnot : r ∉ Finset.univ.filter (fun k : Fin size ↦ k < r) := by simp
  calc
    L.exscanOffset r + L.localSize r =
        ∑ k ∈ insert r (Finset.univ.filter (fun k : Fin size ↦ k < r)), L.localSize k := by
      rw [exscanOffset_def, add_comm, Finset.sum_insert hnot]
    _ ≤ ∑ k : Fin size, L.localSize k := Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
    _ = total := L.sum_localSize

/-- On the last rank `size - 1` (`0 < size`), `exscanOffset + localSize = total`. -/
theorem exscanOffset_last_add_localSize (L : MpiLayout size total) (hsize : 0 < size) :
    L.exscanOffset ⟨size - 1, Nat.sub_lt hsize Nat.one_pos⟩ +
      L.localSize ⟨size - 1, Nat.sub_lt hsize Nat.one_pos⟩ = total := by
  let rlast : Fin size := ⟨size - 1, Nat.sub_lt hsize Nat.one_pos⟩
  have hnot : rlast ∉ Finset.univ.filter (fun k : Fin size ↦ k < rlast) := by simp
  have huniv :
      insert rlast (Finset.univ.filter (fun k : Fin size ↦ k < rlast)) = Finset.univ := by
    ext k
    simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and, iff_true,
      Fin.ext_iff, Fin.lt_def, rlast]
    have hk := k.isLt; omega
  change L.exscanOffset rlast + L.localSize rlast = total
  rw [exscanOffset_def, add_comm, ← Finset.sum_insert hnot, huniv, L.sum_localSize]

/-- Closed-form expression for `exscanOffset` under `petscDefaultLayout size total hsize`:
`(petscDefaultLayout size total hsize).exscanOffset r =
  r.val * (total / size) + min r.val (total % size)`. -/
theorem exscanOffset_petscDefaultLayout (size total : ℕ) (hsize : 0 < size) (r : Fin size) :
    (petscDefaultLayout size total hsize).exscanOffset r =
      r.val * (total / size) + min r.val (total % size) := by
  obtain ⟨rv, hrv⟩ := r
  induction rv with
  | zero => simp
  | succ k ih =>
    have hk : k < size := Nat.lt_of_succ_lt hrv
    rw [(petscDefaultLayout size total hsize).exscanOffset_succ k hrv, ih hk,
      petscDefaultLayout_localSize, petscBlockSize_def, Nat.succ_mul]
    dsimp only; split_ifs <;> omega

/-- When `total % size = 0`, the `MPI_Exscan` offset under `petscDefaultLayout` simplifies to
`r.val * (total / size)`. -/
@[simp]
theorem exscanOffset_petscDefaultLayout_of_mod_eq_zero (size total : ℕ) (hsize : 0 < size)
    (hmod : total % size = 0) (r : Fin size) :
    (petscDefaultLayout size total hsize).exscanOffset r = r.val * (total / size) := by
  rw [exscanOffset_petscDefaultLayout, hmod, Nat.min_zero, add_zero]

/-- In any evenly distributed layout `L.IsEven`, `L.exscanOffset r = r.val * (total / size)`. -/
theorem IsEven.exscanOffset_eq {L : MpiLayout size total} (hL : L.IsEven) (r : Fin size) :
    L.exscanOffset r = r.val * (total / size) := by
  obtain ⟨rv, hrv⟩ := r
  induction rv with
  | zero => simp
  | succ k ih =>
    have hk : k < size := Nat.lt_of_succ_lt hrv
    rw [L.exscanOffset_succ k hrv, ih hk, (hL.localSize_eq_div_and_mod_eq_zero ⟨k, hk⟩).1]
    dsimp only; ring

/-! ### 3. Global-to-Local Partition Equivalence -/

/-- The contiguous global index interval `[L.exscanOffset r, L.exscanOffset r + L.localSize r)`
owned by MPI rank `r : Fin size`. -/
def rankInterval (L : MpiLayout size total) (r : Fin size) : Finset ℕ :=
  Finset.Ico (L.exscanOffset r) (L.exscanOffset r + L.localSize r)

/-- Definitional unfolding of `MpiLayout.rankInterval`. -/
theorem rankInterval_def (L : MpiLayout size total) (r : Fin size) :
    L.rankInterval r = Finset.Ico (L.exscanOffset r) (L.exscanOffset r + L.localSize r) := rfl

/-- Membership characterization for `MpiLayout.rankInterval`. -/
@[simp, grind =]
theorem mem_rankInterval_iff (L : MpiLayout size total) (r : Fin size) (idx : ℕ) :
    idx ∈ L.rankInterval r ↔
      L.exscanOffset r ≤ idx ∧ idx < L.exscanOffset r + L.localSize r := Finset.mem_Ico

/-- The cardinality of rank `r`'s global index interval equals `L.localSize r`. -/
@[simp]
theorem card_rankInterval (L : MpiLayout size total) (r : Fin size) :
    (L.rankInterval r).card = L.localSize r := by
  rw [rankInterval_def, Nat.card_Ico, Nat.add_sub_cancel_left]

/-- Distinct MPI ranks own disjoint global index intervals. -/
theorem disjoint_rankInterval (L : MpiLayout size total) {r₁ r₂ : Fin size} (hne : r₁ ≠ r₂) :
    Disjoint (L.rankInterval r₁) (L.rankInterval r₂) := by
  rw [Finset.disjoint_left]
  intro idx h₁ h₂
  rw [mem_rankInterval_iff] at h₁ h₂
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hle := L.exscanOffset_add_localSize_le_of_lt hlt; omega
  · have hle := L.exscanOffset_add_localSize_le_of_lt hgt; omega

/-- Every index in `L.rankInterval r` belongs to `Finset.range total`. -/
theorem rankInterval_subset_range (L : MpiLayout size total) (r : Fin size) :
    L.rankInterval r ⊆ Finset.range total := by
  intro idx hidx
  rw [mem_rankInterval_iff] at hidx
  rw [Finset.mem_range]
  exact lt_of_lt_of_le hidx.2 (L.exscanOffset_add_localSize_le r)

/-- **Global-to-Local Interval Partition Theorem**: the disjoint union of the rank intervals
`[L.exscanOffset r, L.exscanOffset r + L.localSize r)` across all `r : Fin size` equals
`Finset.range total`. -/
@[simp]
theorem biUnion_rankInterval (L : MpiLayout size total) :
    Finset.univ.biUnion L.rankInterval = Finset.range total := by
  refine Finset.eq_of_subset_of_card_le
    (s := Finset.univ.biUnion L.rankInterval) (t := Finset.range total) ?_ ?_
  · rw [Finset.biUnion_subset_iff_forall_subset]
    intro r _; exact L.rankInterval_subset_range r
  · rw [Finset.card_biUnion (fun r₁ _ r₂ _ hne ↦ L.disjoint_rankInterval hne), Finset.card_range]
    simp_rw [L.card_rankInterval]; exact L.sum_localSize.ge

/-- Global index `⟨L.exscanOffset r + i.val, _⟩ : Fin total` corresponding to rank `r : Fin size`
and local offset `i : Fin (L.localSize r)`. -/
def globalIndex (L : MpiLayout size total) (r : Fin size) (i : Fin (L.localSize r)) : Fin total :=
  ⟨L.exscanOffset r + i.val,
    lt_of_lt_of_le (Nat.add_lt_add_left i.isLt (L.exscanOffset r))
      (L.exscanOffset_add_localSize_le r)⟩

/-- Value of `MpiLayout.globalIndex`. -/
@[simp, grind =]
theorem globalIndex_val (L : MpiLayout size total) (r : Fin size) (i : Fin (L.localSize r)) :
    (L.globalIndex r i).val = L.exscanOffset r + i.val := rfl

/-- `L.globalIndex r i` belongs to `L.rankInterval r`. -/
theorem globalIndex_mem_rankInterval (L : MpiLayout size total) (r : Fin size)
    (i : Fin (L.localSize r)) : (L.globalIndex r i).val ∈ L.rankInterval r := by
  rw [mem_rankInterval_iff, globalIndex_val]
  exact ⟨Nat.le_add_right _ _, Nat.add_lt_add_left i.isLt _⟩

/-- The bundled map `(p : Σ r : Fin size, Fin (L.localSize r)) ↦ L.globalIndex p.1 p.2` is
injective. -/
theorem sigma_globalIndex_injective (L : MpiLayout size total) :
    Function.Injective (fun p : Σ r : Fin size, Fin (L.localSize r) ↦ L.globalIndex p.1 p.2) := by
  rintro ⟨r₁, i₁⟩ ⟨r₂, i₂⟩ heq
  have hval : (L.globalIndex r₁ i₁).val = (L.globalIndex r₂ i₂).val := congrArg Fin.val heq
  have hr : r₁ = r₂ := by
    by_contra hne
    have hm₁ := L.globalIndex_mem_rankInterval r₁ i₁
    have hm₂ := L.globalIndex_mem_rankInterval r₂ i₂
    rw [hval] at hm₁
    exact Finset.disjoint_left.mp (L.disjoint_rankInterval hne) hm₁ hm₂
  subst hr
  rw [globalIndex_val, globalIndex_val] at hval
  have hi : i₁ = i₂ := Fin.ext (Nat.add_left_cancel hval)
  subst hi; rfl

/-- Every global index `I : Fin total` belongs to a unique rank interval `L.rankInterval r`. -/
theorem existsUnique_mem_rankInterval (L : MpiLayout size total) (I : Fin total) :
    ∃! r : Fin size, I.val ∈ L.rankInterval r := by
  have hmem : I.val ∈ Finset.univ.biUnion L.rankInterval := by
    rw [L.biUnion_rankInterval, Finset.mem_range]; exact I.isLt
  rw [Finset.mem_biUnion] at hmem
  obtain ⟨r, -, hr⟩ := hmem
  refine ⟨r, hr, fun r' hr' ↦ ?_⟩
  by_contra hne
  exact Finset.disjoint_left.mp (L.disjoint_rankInterval hne) hr' hr

/-- Every global index `I : Fin total` arises from a unique pair `(r, i)` of owning MPI rank
`r : Fin size` and local index `i : Fin (L.localSize r)` such that `L.globalIndex r i = I`. -/
theorem existsUnique_globalIndex (L : MpiLayout size total) (I : Fin total) :
    ∃! p : Σ r : Fin size, Fin (L.localSize r), L.globalIndex p.1 p.2 = I := by
  obtain ⟨r, hr, -⟩ := L.existsUnique_mem_rankInterval I
  rw [mem_rankInterval_iff] at hr
  let i : Fin (L.localSize r) := ⟨I.val - L.exscanOffset r, by omega⟩
  have hgi : L.globalIndex r i = I := Fin.ext (by simp [i, Nat.add_sub_of_le hr.1])
  refine ⟨⟨r, i⟩, hgi, fun p hp ↦ L.sigma_globalIndex_injective (hp.trans hgi.symm)⟩

/-- Computable owning MPI rank `r : Fin size` of a global index `I : Fin total`. -/
def ownerRank (L : MpiLayout size total) (I : Fin total) : Fin size :=
  (Finset.univ.filter fun r : Fin size ↦ I.val ∈ L.rankInterval r).max' <| by
    obtain ⟨r, hr, -⟩ := L.existsUnique_mem_rankInterval I
    exact ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ r, hr⟩⟩

/-- `I.val` lies in the rank interval of `L.ownerRank I`. -/
theorem mem_rankInterval_ownerRank (L : MpiLayout size total) (I : Fin total) :
    I.val ∈ L.rankInterval (L.ownerRank I) := by
  unfold ownerRank
  exact (Finset.mem_filter.mp
    (Finset.max'_mem (Finset.univ.filter fun r : Fin size ↦ I.val ∈ L.rankInterval r) _)).2

/-- Characterization of `L.ownerRank I = r`: it holds if and only if
`I.val ∈ L.rankInterval r`. -/
@[simp]
theorem ownerRank_eq_iff (L : MpiLayout size total) (I : Fin total) (r : Fin size) :
    L.ownerRank I = r ↔ L.exscanOffset r ≤ I.val ∧ I.val < L.exscanOffset r + L.localSize r := by
  rw [← mem_rankInterval_iff]
  refine ⟨fun h ↦ h ▸ L.mem_rankInterval_ownerRank I, fun hr ↦ ?_⟩
  obtain ⟨r₀, _, huniq⟩ := L.existsUnique_mem_rankInterval I
  exact (huniq (L.ownerRank I) (L.mem_rankInterval_ownerRank I)).trans (huniq r hr).symm

/-- Computable local index `i : Fin (L.localSize (L.ownerRank I))` of a global index
`I : Fin total` within its owning rank `L.ownerRank I`. -/
def localIndex (L : MpiLayout size total) (I : Fin total) : Fin (L.localSize (L.ownerRank I)) :=
  have h := (L.mem_rankInterval_iff (L.ownerRank I) I.val).mp (L.mem_rankInterval_ownerRank I)
  ⟨I.val - L.exscanOffset (L.ownerRank I), by omega⟩

/-- Value of `L.localIndex I`. -/
@[simp, grind =]
theorem localIndex_val (L : MpiLayout size total) (I : Fin total) :
    (L.localIndex I).val = I.val - L.exscanOffset (L.ownerRank I) := rfl

/-- Reconstructing `globalIndex` from `ownerRank` and `localIndex` recovers `I`. -/
@[simp]
theorem globalIndex_ownerRank_localIndex (L : MpiLayout size total) (I : Fin total) :
    L.globalIndex (L.ownerRank I) (L.localIndex I) = I := by
  have h := (L.mem_rankInterval_iff (L.ownerRank I) I.val).mp (L.mem_rankInterval_ownerRank I)
  ext; simp [Nat.add_sub_of_le h.1]

/-- Evaluating `ownerRank` on `L.globalIndex r i` recovers `r`. -/
@[simp]
theorem ownerRank_globalIndex (L : MpiLayout size total) (r : Fin size)
    (i : Fin (L.localSize r)) : L.ownerRank (L.globalIndex r i) = r := by
  rw [ownerRank_eq_iff, globalIndex_val]
  exact ⟨Nat.le_add_right _ _, Nat.add_lt_add_left i.isLt _⟩

/-- Evaluating `localIndex` on `L.globalIndex r i` recovers `i` up to value equality. -/
theorem localIndex_globalIndex_val (L : MpiLayout size total) (r : Fin size)
    (i : Fin (L.localSize r)) : (L.localIndex (L.globalIndex r i)).val = i.val := by
  rw [localIndex_val, ownerRank_globalIndex, globalIndex_val, Nat.add_sub_cancel_left]

/-- Computable equivalence between rank-indexed local offsets
`(Σ r : Fin size, Fin (L.localSize r))` and global indices `Fin total`. -/
def sigmaEquivFin (L : MpiLayout size total) :
    (Σ r : Fin size, Fin (L.localSize r)) ≃ Fin total where
  toFun p := L.globalIndex p.1 p.2
  invFun I := ⟨L.ownerRank I, L.localIndex I⟩
  left_inv p :=
    L.sigma_globalIndex_injective (L.globalIndex_ownerRank_localIndex (L.globalIndex p.1 p.2))
  right_inv I := L.globalIndex_ownerRank_localIndex I

/-- Forward evaluation of `MpiLayout.sigmaEquivFin`. -/
@[simp]
theorem sigmaEquivFin_apply (L : MpiLayout size total) (r : Fin size) (i : Fin (L.localSize r)) :
    L.sigmaEquivFin ⟨r, i⟩ = L.globalIndex r i := rfl

/-- Inverse evaluation of `MpiLayout.sigmaEquivFin`. -/
@[simp]
theorem sigmaEquivFin_symm_apply (L : MpiLayout size total) (I : Fin total) :
    L.sigmaEquivFin.symm I = ⟨L.ownerRank I, L.localIndex I⟩ := rfl

end MpiLayout

/-- Recursive displacement array computation modeling `mpibasic.c` lines 423–424:
`disp[0] = 0; for (int i = 1; i < size; i++) disp[i] = disp[i - 1] + recvcounts[i - 1];`. -/
def mpiDispRec {size total : ℕ} (L : MpiLayout size total) : ℕ → ℕ
  | 0 => 0
  | i + 1 =>
    if h : i < size then
      mpiDispRec L i + L.localSize ⟨i, h⟩
    else
      mpiDispRec L i

/-- Initial value `disp[0] = 0` of `mpiDispRec`. -/
@[simp, grind =]
theorem mpiDispRec_zero {size total : ℕ} (L : MpiLayout size total) :
    mpiDispRec L 0 = 0 := rfl

/-- The imperative `disp[]` recurrence in `mpibasic.c` lines 423–424 coincides with the
`MPI_Exscan` offset `L.exscanOffset r` on every rank `r : Fin size`. -/
theorem mpiDispRec_eq_exscanOffset {size total : ℕ} (L : MpiLayout size total) (r : Fin size) :
    mpiDispRec L r.val = L.exscanOffset r := by
  obtain ⟨rv, hrv⟩ := r
  induction rv with
  | zero => simp [mpiDispRec]
  | succ k ih =>
    have hk : k < size := Nat.lt_of_succ_lt hrv
    rw [L.exscanOffset_succ k hrv, ← ih hk]
    simp [mpiDispRec, hk]

/-- Distribute a global vector `Xa : Fin N → R` across MPI processes according to layout
`L : MpiLayout size N`, assigning to process `r` the shifted slice `Xa + L.exscanOffset r`
(`x.a = Xa + A.cstart; y.a = Ya + A.rstart; z.a = Za + A.rstart`). -/
def distributeVec {size N : ℕ} {R : Type*} (L : MpiLayout size N) (Xa : Fin N → R)
    (r : Fin size) : MpiVec size L r R where
  a := fun k ↦ Xa (L.globalIndex r k)

/-- Entrywise evaluation of `distributeVec`. -/
@[simp, grind =]
theorem distributeVec_a {size N : ℕ} {R : Type*} (L : MpiLayout size N) (Xa : Fin N → R)
    (r : Fin size) (k : Fin (L.localSize r)) :
    (distributeVec L Xa r).a k = Xa (L.globalIndex r k) := rfl

/-- Local size field of `distributeVec`. -/
@[simp]
theorem distributeVec_n {size N : ℕ} {R : Type*} (L : MpiLayout size N) (Xa : Fin N → R)
    (r : Fin size) : (distributeVec L Xa r).n = L.localSize r := rfl

/-- Global size field of `distributeVec`. -/
@[simp]
theorem distributeVec_globalSize {size N : ℕ} {R : Type*} (L : MpiLayout size N) (Xa : Fin N → R)
    (r : Fin size) : (distributeVec L Xa r).globalSize = N := rfl

end Papers.arxiv_2510_13427
