module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Xin Chen, Jiameng Lyu, Shilin Yuan, Yuan Zhou, "Learning When to Restart: Nonstationary Newsvendor
from Uncensored to Censored Demand", arXiv:2509.18709 (v1), https://arxiv.org/abs/2509.18709.
Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.MeanInequalities
import Mathlib.Data.Finset.Sort

/-!
# Contiguous Horizon Partitions, Variation Splitting, and Summation Bounds

Self-contained discrete interval-partition infrastructure and analytic summation inequalities for
nonstationary horizon decompositions over `[0, T)` (`arXiv:2509.18709v1`).

## Main declarations

- **Contiguous interval partitions**: `IntervalPartition`, `IntervalPartition.partStart`,
  `IntervalPartition.partEnd`, `IntervalPartition.partLen`, `IntervalPartition.partLen_pos`,
  `IntervalPartition.numParts_le`, `IntervalPartition.numParts_pos`,
  `IntervalPartition.sum_partLen`, `IntervalPartition.sum_range_eq_sum_Ico`,
  `IntervalPartition.exists_part_of_lt`, `IntervalPartition.part_unique_of_mem`,
  `IntervalPartition.partIndex`, `IntervalPartition.partIndex_spec`,
  `IntervalPartition.single`, `IntervalPartition.discrete`.
- **Variation, switch, refinement, and epoch-counting**: `exists_variation_partition`,
  `exists_switch_partition`, `refinePartitions`, `range_bounds_refinePartitions`,
  `numParts_refinePartitions_add_one_le`, `numParts_refinePartitions_le`,
  `refinePartitions_sub_left`, `refinePartitions_sub_right`, `numParts_le_of_no_contained_epoch`.
- **Analytic summation and radical bounds**: `sum_inv_sqrt_le_two_sqrt`, `sum_Ico_inv_sqrt_le`,
  `sum_inv_le_one_add_log`, `sum_Ico_inv_le_one_add_log`, `sum_inv_sq_le_two`,
  `sum_sqrt_le_sqrt_mul_sum`, `sum_one_add_log_le_mul_one_add_log_div`,
  `mul_one_add_log_div_mono`, `sqrt_two_mul_v_add_one_mul_T_le`,
  `sqrt_four_mul_v_add_three_mul_T_le`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2509.18709v1`):
- `\label{le:partition_V}`, `\label{alg:partition1}` (lines 2028–2031, 2192–2236):
  `exists_variation_partition`.
- Switch-budget partition and epoch projection (lines 1573–1579, 1920–1938, 2034–2042, 2114–2117):
  `exists_switch_partition`, `refinePartitions`, `numParts_refinePartitions_add_one_le`,
  `refinePartitions_sub_left`, `refinePartitions_sub_right`.
- Epoch-counting claims in `\label{le:censoredlemmaS}` and `\label{le:uncensoredlemmaS}`
  (lines 1754–1854, 2129–2180): `numParts_le_of_no_contained_epoch`.
- Harmonic, inverse-square-root, inverse-square, Cauchy–Schwarz, and Jensen summation bounds
  (lines 1634–1654, 1721–1748, 2100–2126, 2258–2266, 2333–2352, 2415–2418):
  `sum_inv_sqrt_le_two_sqrt` through `sqrt_four_mul_v_add_three_mul_T_le`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2509_18709

/-- A contiguous partition of the discrete time horizon `[0, T)` into `numParts` nonempty
half-open integer intervals `[bounds k.castSucc, bounds k.succ)`. -/
@[ext]
structure IntervalPartition (T : ℕ) where
  /-- Number of intervals in the partition. -/
  numParts : ℕ
  /-- Strictly increasing sequence of `numParts + 1` boundary points from `0` to `T`. -/
  bounds : Fin (numParts + 1) → ℕ
  /-- The initial boundary point is `0`. -/
  bounds_zero : bounds 0 = 0
  /-- The terminal boundary point is `T`. -/
  bounds_last : bounds (Fin.last numParts) = T
  /-- Boundary points are strictly increasing, ensuring every interval is nonempty. -/
  strictMono_bounds : StrictMono bounds

namespace IntervalPartition

section Basic

variable {T : ℕ}

/-- Inclusive left endpoint `P.bounds k.castSucc` of the `k`-th interval. -/
@[expose] def partStart (P : IntervalPartition T) (k : Fin P.numParts) : ℕ :=
  P.bounds k.castSucc

/-- Exclusive right endpoint `P.bounds k.succ` of the `k`-th interval. -/
@[expose] def partEnd (P : IntervalPartition T) (k : Fin P.numParts) : ℕ :=
  P.bounds k.succ

/-- Length `P.partEnd k - P.partStart k` of the `k`-th half-open interval
`[P.partStart k, P.partEnd k)`. -/
@[expose] def partLen (P : IntervalPartition T) (k : Fin P.numParts) : ℕ :=
  P.partEnd k - P.partStart k

theorem partStart_def (P : IntervalPartition T) (k : Fin P.numParts) :
    P.partStart k = P.bounds k.castSucc := rfl

theorem partEnd_def (P : IntervalPartition T) (k : Fin P.numParts) :
    P.partEnd k = P.bounds k.succ := rfl

theorem partLen_def (P : IntervalPartition T) (k : Fin P.numParts) :
    P.partLen k = P.partEnd k - P.partStart k := rfl

/-- Every boundary point of an `IntervalPartition T` is at most `T`. -/
theorem bounds_le (P : IntervalPartition T) (i : Fin (P.numParts + 1)) : P.bounds i ≤ T := by
  simpa [P.bounds_last] using P.strictMono_bounds.monotone (Fin.le_last i)

/-- Strict monotonicity of `bounds` forces `i.val ≤ P.bounds i` for every boundary index `i`. -/
theorem val_le_bounds (P : IntervalPartition T) (i : Fin (P.numParts + 1)) :
    i.val ≤ P.bounds i := by
  obtain ⟨m, hm⟩ := i
  induction m with
  | zero => exact Nat.zero_le _
  | succ m ih =>
    have hm' : m < P.numParts + 1 := Nat.lt_of_succ_lt hm
    exact Nat.succ_le_of_lt (lt_of_le_of_lt (ih hm') (P.strictMono_bounds (by simp)))

/-- Each interval has strictly positive length: `P.partStart k < P.partEnd k`. -/
theorem partStart_lt_partEnd (P : IntervalPartition T) (k : Fin P.numParts) :
    P.partStart k < P.partEnd k :=
  P.strictMono_bounds Fin.castSucc_lt_succ

/-- Left endpoints do not exceed right endpoints: `P.partStart k ≤ P.partEnd k`. -/
theorem partStart_le_partEnd (P : IntervalPartition T) (k : Fin P.numParts) :
    P.partStart k ≤ P.partEnd k :=
  (P.partStart_lt_partEnd k).le

@[simp]
theorem partStart_add_partLen (P : IntervalPartition T) (k : Fin P.numParts) :
    P.partStart k + P.partLen k = P.partEnd k :=
  Nat.add_sub_of_le (P.partStart_le_partEnd k)

/-- Every interval in an `IntervalPartition T` has length at least `1`. -/
theorem partLen_pos (P : IntervalPartition T) (k : Fin P.numParts) : 1 ≤ P.partLen k := by
  have hlt := P.partStart_lt_partEnd k
  rw [partLen_def]
  omega

/-- Every interval start index lies strictly below `T`. -/
theorem partStart_lt (P : IntervalPartition T) (k : Fin P.numParts) : P.partStart k < T :=
  lt_of_lt_of_le (P.partStart_lt_partEnd k) (P.bounds_le k.succ)

/-- Every interval end index is at most `T`. -/
theorem partEnd_le (P : IntervalPartition T) (k : Fin P.numParts) : P.partEnd k ≤ T :=
  P.bounds_le k.succ

/-- Left endpoints of intervals are strictly increasing with the part index. -/
theorem strictMono_partStart (P : IntervalPartition T) : StrictMono P.partStart :=
  fun _ _ hij ↦ P.strictMono_bounds (Fin.castSucc_lt_castSucc_iff.mpr hij)

/-- Right endpoints of intervals are strictly increasing with the part index. -/
theorem strictMono_partEnd (P : IntervalPartition T) : StrictMono P.partEnd :=
  fun _ _ hij ↦ P.strictMono_bounds (Fin.succ_lt_succ_iff.mpr hij)

/-- Earlier intervals end at or before later intervals start. -/
theorem partEnd_le_partStart_of_lt (P : IntervalPartition T) {i j : Fin P.numParts}
    (hij : i < j) : P.partEnd i ≤ P.partStart j :=
  P.strictMono_bounds.monotone (show i.succ ≤ j.castSucc from hij)

/-- Consecutive intervals share a boundary: `P.partEnd i = P.partStart j` when `i + 1 = j`. -/
theorem partEnd_eq_partStart_of_succ (P : IntervalPartition T) {i j : Fin P.numParts}
    (h : i.val + 1 = j.val) : P.partEnd i = P.partStart j :=
  congrArg P.bounds (Fin.ext h)

/-- The number of nonempty intervals partitioning `[0, T)` is at most `T`. -/
theorem numParts_le (P : IntervalPartition T) : P.numParts ≤ T := by
  simpa [P.bounds_last] using P.val_le_bounds (Fin.last P.numParts)

/-- Any partition of a nonempty horizon `[0, T)` (`1 ≤ T`) has at least one interval. -/
theorem numParts_pos (P : IntervalPartition T) (hT : 1 ≤ T) : 1 ≤ P.numParts := by
  by_contra h
  have hzero : P.numParts = 0 := by omega
  have hlast : Fin.last P.numParts = 0 := Fin.ext (by simp [hzero])
  have hT0 : T = 0 := by rw [← P.bounds_last, hlast, P.bounds_zero]
  omega

private lemma sum_sub_fin {n : ℕ} (b : Fin (n + 1) → ℕ) (hb : Monotone b) :
    ∑ k : Fin n, (b k.succ - b k.castSucc) = b (Fin.last n) - b 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    have ih' := ih (b ∘ Fin.castSucc) (hb.comp fun _ _ h ↦ Fin.castSucc_le_castSucc_iff.mpr h)
    simp only [Function.comp_apply, Fin.castSucc_zero] at ih'
    have hcomm : ∀ i : Fin n, i.castSucc.succ = i.succ.castSucc := fun _ ↦ rfl
    simp only [hcomm]
    rw [ih', show (Fin.last n).succ = Fin.last (n + 1) from Fin.ext rfl]
    have h0 : b 0 ≤ b (Fin.castSucc (Fin.last n)) := hb (Fin.zero_le _)
    have h1 : b (Fin.castSucc (Fin.last n)) ≤ b (Fin.last (n + 1)) := hb (Fin.le_last _)
    omega

/-- The lengths of the intervals in `P` sum to the horizon `T`. -/
@[simp]
theorem sum_partLen (P : IntervalPartition T) : ∑ k : Fin P.numParts, P.partLen k = T := by
  change ∑ k : Fin P.numParts, (P.bounds k.succ - P.bounds k.castSucc) = T
  rw [sum_sub_fin P.bounds P.strictMono_bounds.monotone, P.bounds_last, P.bounds_zero,
    Nat.sub_zero]

private lemma sum_Ico_fin {β : Type*} [AddCommMonoid β] {n : ℕ} (b : Fin (n + 1) → ℕ)
    (hb : Monotone b) (g : ℕ → β) :
    ∑ k : Fin n, ∑ t ∈ Finset.Ico (b k.castSucc) (b k.succ), g t =
      ∑ t ∈ Finset.Ico (b 0) (b (Fin.last n)), g t := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    have ih' := ih (b ∘ Fin.castSucc) (hb.comp fun _ _ h ↦ Fin.castSucc_le_castSucc_iff.mpr h)
    simp only [Function.comp_apply, Fin.castSucc_zero] at ih'
    have hcomm : ∀ i : Fin n, i.castSucc.succ = i.succ.castSucc := fun _ ↦ rfl
    simp only [hcomm]
    rw [ih', show (Fin.last n).succ = Fin.last (n + 1) from Fin.ext rfl,
      Finset.sum_Ico_consecutive g (hb (Fin.zero_le _)) (hb (Fin.le_last _))]

/-- Any sum over `Finset.range T` decomposes additively across the intervals of `P`. -/
theorem sum_range_eq_sum_Ico {β : Type*} [AddCommMonoid β] (P : IntervalPartition T)
    (g : ℕ → β) :
    ∑ t ∈ Finset.range T, g t =
      ∑ k : Fin P.numParts, ∑ t ∈ Finset.Ico (P.partStart k) (P.partEnd k), g t := by
  symm
  change ∑ k : Fin P.numParts, ∑ t ∈ Finset.Ico (P.bounds k.castSucc) (P.bounds k.succ), g t =
    ∑ t ∈ Finset.range T, g t
  rw [sum_Ico_fin P.bounds P.strictMono_bounds.monotone g, P.bounds_zero, P.bounds_last,
    Nat.Ico_zero_eq_range]

/-- Every time step `t < T` belongs to `[P.partStart k, P.partEnd k)` for some part `k`. -/
theorem exists_part_of_lt (P : IntervalPartition T) {t : ℕ} (ht : t < T) :
    ∃ k : Fin P.numParts, P.partStart k ≤ t ∧ t < P.partEnd k := by
  let S : Finset (Fin (P.numParts + 1)) := Finset.univ.filter fun i ↦ P.bounds i ≤ t
  have h0S : (0 : Fin (P.numParts + 1)) ∈ S := by simp [S, P.bounds_zero]
  let i : Fin (P.numParts + 1) := S.max' ⟨0, h0S⟩
  have hi_le : P.bounds i ≤ t := (Finset.mem_filter.mp (Finset.max'_mem S ⟨0, h0S⟩)).2
  have hi_ne_last : i ≠ Fin.last P.numParts := fun hEq ↦ by
    rw [hEq, P.bounds_last] at hi_le; omega
  have hi_lt : i.val < P.numParts :=
    lt_of_le_of_ne (Fin.le_last i) fun hval ↦ hi_ne_last (Fin.ext hval)
  refine ⟨⟨i.val, hi_lt⟩, by simpa [partStart_def] using hi_le, ?_⟩
  rw [partEnd_def]
  by_contra hge
  push Not at hge
  have hsucc_le : (⟨i.val, hi_lt⟩ : Fin P.numParts).succ ≤ i :=
    Finset.le_max' S _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hge⟩)
  change i.val + 1 ≤ i.val at hsucc_le
  omega

/-- The interval of `P` containing a given time step `t` is unique. -/
theorem part_unique_of_mem (P : IntervalPartition T) {t : ℕ} {k₁ k₂ : Fin P.numParts}
    (hk₁ : P.partStart k₁ ≤ t ∧ t < P.partEnd k₁)
    (hk₂ : P.partStart k₂ ≤ t ∧ t < P.partEnd k₂) : k₁ = k₂ := by
  rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
  · have hle := P.partEnd_le_partStart_of_lt hlt; omega
  · rfl
  · have hle := P.partEnd_le_partStart_of_lt hgt; omega

/-- Index of the unique interval of `P` containing `t < T`. -/
noncomputable def partIndex (P : IntervalPartition T) {t : ℕ} (ht : t < T) : Fin P.numParts :=
  (P.exists_part_of_lt ht).choose

/-- Defining membership property of `P.partIndex ht`: `t ∈ [P.partStart k, P.partEnd k)`. -/
theorem partIndex_spec (P : IntervalPartition T) {t : ℕ} (ht : t < T) :
    P.partStart (P.partIndex ht) ≤ t ∧ t < P.partEnd (P.partIndex ht) :=
  (P.exists_part_of_lt ht).choose_spec

theorem partStart_partIndex_le (P : IntervalPartition T) {t : ℕ} (ht : t < T) :
    P.partStart (P.partIndex ht) ≤ t :=
  (P.partIndex_spec ht).1

theorem lt_partEnd_partIndex (P : IntervalPartition T) {t : ℕ} (ht : t < T) :
    t < P.partEnd (P.partIndex ht) :=
  (P.partIndex_spec ht).2

/-- Characterization of `P.partIndex ht` by interval membership. -/
theorem partIndex_eq_iff (P : IntervalPartition T) {t : ℕ} (ht : t < T) (k : Fin P.numParts) :
    P.partIndex ht = k ↔ P.partStart k ≤ t ∧ t < P.partEnd k :=
  ⟨fun h ↦ h ▸ P.partIndex_spec ht, fun hk ↦ P.part_unique_of_mem (P.partIndex_spec ht) hk⟩

/-- Single-interval partition `[0, T)` when `1 ≤ T`. -/
@[expose] def single (T : ℕ) (hT : 1 ≤ T) : IntervalPartition T where
  numParts := 1
  bounds := ![0, T]
  bounds_zero := rfl
  bounds_last := rfl
  strictMono_bounds i j hij := by
    fin_cases i <;> fin_cases j <;> simp_all
    omega

@[simp]
theorem numParts_single (T : ℕ) (hT : 1 ≤ T) : (single T hT).numParts = 1 := rfl

/-- Unit-step partition of `[0, T)` into `T` singleton intervals `[k, k + 1)`. -/
@[expose] def discrete (T : ℕ) : IntervalPartition T where
  numParts := T
  bounds i := i.val
  bounds_zero := rfl
  bounds_last := rfl
  strictMono_bounds _ _ hij := hij

@[simp]
theorem numParts_discrete (T : ℕ) : (discrete T).numParts = T := rfl

end Basic

end IntervalPartition

/-! ### Finite Boundary-Set Construction of Interval Partitions -/

private noncomputable def ofBoundaryFinset (T : ℕ) (B : Finset ℕ) (h0 : 0 ∈ B) (hT_mem : T ∈ B)
    (hB_le : ∀ b ∈ B, b ≤ T) : IntervalPartition T where
  numParts := B.card - 1
  bounds i := B.orderEmbOfFin rfl (i.cast (Nat.sub_add_cancel (Finset.one_le_card.mpr ⟨0, h0⟩)))
  bounds_zero := by
    have hpos : 1 ≤ B.card := Finset.one_le_card.mpr ⟨0, h0⟩
    set zeroIdx : Fin B.card := (0 : Fin (B.card - 1 + 1)).cast (Nat.sub_add_cancel hpos)
    have hmem : (0 : ℕ) ∈ Set.range (B.orderEmbOfFin rfl) := by rwa [Finset.range_orderEmbOfFin]
    obtain ⟨j, hj⟩ := hmem
    have hle : B.orderEmbOfFin rfl zeroIdx ≤ B.orderEmbOfFin rfl j :=
      (B.orderEmbOfFin rfl).monotone (by simp [zeroIdx, Fin.le_def])
    exact Nat.eq_zero_of_le_zero (hj ▸ hle)
  bounds_last := by
    have hpos : 1 ≤ B.card := Finset.one_le_card.mpr ⟨0, h0⟩
    set lastIdx : Fin B.card := (Fin.last (B.card - 1)).cast (Nat.sub_add_cancel hpos)
    have hle_T : B.orderEmbOfFin rfl lastIdx ≤ T :=
      hB_le _ (Finset.orderEmbOfFin_mem B rfl lastIdx)
    have hmem : T ∈ Set.range (B.orderEmbOfFin rfl) := by rwa [Finset.range_orderEmbOfFin]
    obtain ⟨j, hj⟩ := hmem
    have hj_le : j ≤ lastIdx := by
      simp only [lastIdx, Fin.le_def, Fin.val_cast, Fin.val_last]
      omega
    exact le_antisymm hle_T (hj ▸ (B.orderEmbOfFin rfl).monotone hj_le)
  strictMono_bounds _ _ hij := (B.orderEmbOfFin rfl).strictMono (by simpa using hij)

private lemma numParts_ofBoundaryFinset_add_one (T : ℕ) (B : Finset ℕ) (h0 : 0 ∈ B)
    (hT_mem : T ∈ B) (hB_le : ∀ b ∈ B, b ≤ T) :
    (ofBoundaryFinset T B h0 hT_mem hB_le).numParts + 1 = B.card :=
  Nat.sub_add_cancel (Finset.one_le_card.mpr ⟨0, h0⟩)

private lemma range_bounds_ofBoundaryFinset (T : ℕ) (B : Finset ℕ) (h0 : 0 ∈ B) (hT_mem : T ∈ B)
    (hB_le : ∀ b ∈ B, b ≤ T) :
    Set.range (ofBoundaryFinset T B h0 hT_mem hB_le).bounds = (B : Set ℕ) := by
  have hpos : 1 ≤ B.card := Finset.one_le_card.mpr ⟨0, h0⟩
  ext x
  constructor
  · rintro ⟨i, rfl⟩
    exact Finset.orderEmbOfFin_mem B rfl (i.cast (Nat.sub_add_cancel hpos))
  · intro hx
    have hx' : x ∈ Set.range (B.orderEmbOfFin rfl) := by rwa [Finset.range_orderEmbOfFin]
    obtain ⟨j, rfl⟩ := hx'
    exact ⟨j.cast (Nat.sub_add_cancel hpos).symm, by simp [ofBoundaryFinset]⟩

private lemma bounds_ofBoundaryFinset_mem (T : ℕ) (B : Finset ℕ) (h0 : 0 ∈ B) (hT_mem : T ∈ B)
    (hB_le : ∀ b ∈ B, b ≤ T) (i : Fin ((ofBoundaryFinset T B h0 hT_mem hB_le).numParts + 1)) :
    (ofBoundaryFinset T B h0 hT_mem hB_le).bounds i ∈ B := by
  have hmem : (ofBoundaryFinset T B h0 hT_mem hB_le).bounds i ∈
      Set.range (ofBoundaryFinset T B h0 hT_mem hB_le).bounds := ⟨i, rfl⟩
  rwa [range_bounds_ofBoundaryFinset T B h0 hT_mem hB_le] at hmem

private lemma notMem_of_partStart_lt_lt_partEnd (T : ℕ) (B : Finset ℕ) (h0 : 0 ∈ B)
    (hT_mem : T ∈ B) (hB_le : ∀ b ∈ B, b ≤ T)
    (k : Fin (ofBoundaryFinset T B h0 hT_mem hB_le).numParts) {x : ℕ}
    (h1 : (ofBoundaryFinset T B h0 hT_mem hB_le).partStart k < x)
    (h2 : x < (ofBoundaryFinset T B h0 hT_mem hB_le).partEnd k) : x ∉ B := by
  let P := ofBoundaryFinset T B h0 hT_mem hB_le
  intro hx
  have hx_range : x ∈ Set.range P.bounds := by rw [range_bounds_ofBoundaryFinset]; exact hx
  obtain ⟨j, rfl⟩ := hx_range
  have hj1 : k.castSucc < j := by
    by_contra hle; push Not at hle; exact (not_le_of_gt h1) (P.strictMono_bounds.monotone hle)
  have hj2 : j < k.succ := by
    by_contra hge; push Not at hge; exact (not_le_of_gt h2) (P.strictMono_bounds.monotone hge)
  change k.val < j.val at hj1
  change j.val < k.val + 1 at hj2
  omega

/-! ### Greedy Variation Partition (Lemma `le:partition_V` and Algorithm `alg:partition1`) -/

private noncomputable def greedyCands (T : ℕ) (v : ℕ → ℝ) (s : ℕ) : Finset ℕ :=
  (Finset.Ioc s T).filter fun e ↦
    ∑ t ∈ Finset.Ioc s (e - 1), v t ≤ 1 / Real.sqrt ((e - s : ℕ) : ℝ)

private lemma succ_mem_greedyCands {T s : ℕ} (hs : s < T) (v : ℕ → ℝ) :
    s + 1 ∈ greedyCands T v s := by simp [greedyCands, hs]

private noncomputable def greedyNext (T : ℕ) (v : ℕ → ℝ) (s : ℕ) (hs : s < T) : ℕ :=
  (greedyCands T v s).max' ⟨s + 1, succ_mem_greedyCands hs v⟩

private lemma greedyNext_mem {T s : ℕ} (hs : s < T) (v : ℕ → ℝ) :
    greedyNext T v s hs ∈ greedyCands T v s :=
  Finset.max'_mem _ _

private lemma lt_greedyNext {T s : ℕ} (hs : s < T) (v : ℕ → ℝ) : s < greedyNext T v s hs :=
  (Finset.mem_Ioc.mp (Finset.mem_filter.mp (greedyNext_mem hs v)).1).1

private lemma greedyNext_le {T s : ℕ} (hs : s < T) (v : ℕ → ℝ) : greedyNext T v s hs ≤ T :=
  (Finset.mem_Ioc.mp (Finset.mem_filter.mp (greedyNext_mem hs v)).1).2

private lemma sum_le_of_greedyNext {T s : ℕ} (hs : s < T) (v : ℕ → ℝ) :
    ∑ t ∈ Finset.Ioc s (greedyNext T v s hs - 1), v t ≤
      1 / Real.sqrt ((greedyNext T v s hs - s : ℕ) : ℝ) :=
  (Finset.mem_filter.mp (greedyNext_mem hs v)).2

private lemma gt_of_greedyNext_lt {T s : ℕ} (hs : s < T) (v : ℕ → ℝ)
    (hlt : greedyNext T v s hs < T) :
    1 / Real.sqrt ((greedyNext T v s hs - s + 1 : ℕ) : ℝ) <
      ∑ t ∈ Finset.Ioc s (greedyNext T v s hs), v t := by
  set e := greedyNext T v s hs
  have hse : s < e := lt_greedyNext hs v
  by_contra hle
  push Not at hle
  have hmem : e + 1 ∈ greedyCands T v s := by
    rw [greedyCands, Finset.mem_filter, Finset.mem_Ioc]
    refine ⟨⟨by omega, by omega⟩, ?_⟩
    have hsub : e + 1 - s = e - s + 1 := by omega
    simpa [hsub] using hle
  have hmax : e + 1 ≤ e := Finset.le_max' (greedyCands T v s) (e + 1) hmem
  omega

private noncomputable def greedyBoundarySet (T : ℕ) (v : ℕ → ℝ) (s : ℕ) : Finset ℕ :=
  if hs : s < T then
    insert s (greedyBoundarySet T v (greedyNext T v s hs))
  else
    {T}
termination_by T - s
decreasing_by exact Nat.sub_lt_sub_left hs (lt_greedyNext hs v)

private lemma greedyBoundarySet_props (T : ℕ) (v : ℕ → ℝ) (s : ℕ) (hs_le : s ≤ T) :
    s ∈ greedyBoundarySet T v s ∧
      T ∈ greedyBoundarySet T v s ∧
      (∀ x ∈ greedyBoundarySet T v s, s ≤ x ∧ x ≤ T) ∧
      (∀ x ∈ greedyBoundarySet T v s, ∀ hx : x < T,
        greedyNext T v x hx ∈ greedyBoundarySet T v s ∧
          ∀ y ∈ greedyBoundarySet T v s, ¬ (x < y ∧ y < greedyNext T v x hx)) := by
  by_cases hs : s < T
  · set e := greedyNext T v s hs
    have hse : s < e := lt_greedyNext hs v
    have hrec := greedyBoundarySet_props T v e (greedyNext_le hs v)
    rw [greedyBoundarySet]
    simp only [hs, ↓reduceDIte]
    refine ⟨Finset.mem_insert_self s _, Finset.mem_insert_of_mem hrec.2.1, ?_, ?_⟩
    · intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hxe
      · exact ⟨le_rfl, hs.le⟩
      · exact ⟨le_trans hse.le (hrec.2.2.1 x hxe).1, (hrec.2.2.1 x hxe).2⟩
    · intro x hx hxT
      rcases Finset.mem_insert.mp hx with rfl | hxe
      · refine ⟨Finset.mem_insert_of_mem hrec.1, fun y hy ⟨hsy, hye⟩ ↦ ?_⟩
        rcases Finset.mem_insert.mp hy with rfl | hye_mem
        · exact lt_irrefl _ hsy
        · exact (not_le_of_gt hye) (hrec.2.2.1 y hye_mem).1
      · refine ⟨Finset.mem_insert_of_mem (hrec.2.2.2 x hxe hxT).1, fun y hy hxy ↦ ?_⟩
        rcases Finset.mem_insert.mp hy with rfl | hye_mem
        · have hex : e ≤ x := (hrec.2.2.1 x hxe).1; omega
        · exact (hrec.2.2.2 x hxe hxT).2 y hye_mem hxy
  · have hsT : s = T := by omega
    subst hsT; rw [greedyBoundarySet]; simp
termination_by T - s
decreasing_by exact Nat.sub_lt_sub_left hs (lt_greedyNext hs v)

/-- **Variation Partition Lemma**: Given a nonnegative per-step variation sequence `v` with total
variation `∑ t ∈ Finset.Ioc 0 (T - 1), v t ≤ V` over `[0, T)` (`1 ≤ T`, `0 ≤ V`), there exists a
contiguous interval partition `P : IntervalPartition T` such that every interval `k` has internal
variation at most `1 / √(P.partLen k)` and `(P.numParts : ℝ) ≤ 2 V^{2/3} T^{1/3} + 1`. -/
theorem exists_variation_partition {T : ℕ} (hT : 1 ≤ T) {v : ℕ → ℝ} (hv : ∀ t, 0 ≤ v t)
    {V : ℝ} (hV : 0 ≤ V) (hsum : ∑ t ∈ Finset.Ioc 0 (T - 1), v t ≤ V) :
    ∃ P : IntervalPartition T,
      (∀ k : Fin P.numParts,
        ∑ t ∈ Finset.Ioc (P.partStart k) (P.partEnd k - 1), v t ≤
          1 / Real.sqrt (P.partLen k : ℝ)) ∧
      (P.numParts : ℝ) ≤ 2 * V ^ ((2 : ℝ) / 3) * (T : ℝ) ^ ((1 : ℝ) / 3) + 1 := by
  obtain ⟨h0B, hTB, hBle_pair, hBnext⟩ := greedyBoundarySet_props T v 0 (Nat.zero_le T)
  have hBle : ∀ b ∈ greedyBoundarySet T v 0, b ≤ T := fun b hb ↦ (hBle_pair b hb).2
  let B := greedyBoundarySet T v 0
  let P := ofBoundaryFinset T B h0B hTB hBle
  have hEnd_eq : ∀ k : Fin P.numParts,
      P.partEnd k = greedyNext T v (P.partStart k) (P.partStart_lt k) := by
    intro k
    have hs_mem : P.partStart k ∈ B := bounds_ofBoundaryFinset_mem T B h0B hTB hBle k.castSucc
    have he_mem : P.partEnd k ∈ B := bounds_ofBoundaryFinset_mem T B h0B hTB hBle k.succ
    obtain ⟨hnext_mem, hno_between⟩ := hBnext (P.partStart k) hs_mem (P.partStart_lt k)
    set e := greedyNext T v (P.partStart k) (P.partStart_lt k)
    rcases lt_trichotomy (P.partEnd k) e with hlt | hEq | hgt
    · exact False.elim (hno_between (P.partEnd k) he_mem ⟨P.partStart_lt_partEnd k, hlt⟩)
    · exact hEq
    · exact False.elim (notMem_of_partStart_lt_lt_partEnd T B h0B hTB hBle k
        (lt_greedyNext (P.partStart_lt k) v) hgt hnext_mem)
  have hpart_bound : ∀ k : Fin P.numParts,
      ∑ t ∈ Finset.Ioc (P.partStart k) (P.partEnd k - 1), v t ≤
        1 / Real.sqrt (P.partLen k : ℝ) := by
    intro k
    have h := sum_le_of_greedyNext (P.partStart_lt k) v
    rw [← hEnd_eq k] at h
    simpa [P.partLen_def] using h
  refine ⟨P, hpart_bound, ?_⟩
  have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast hT
  by_cases hK : P.numParts ≤ 1
  · have hK_real : (P.numParts : ℝ) ≤ 1 := by exact_mod_cast hK
    have hnonneg : 0 ≤ 2 * V ^ ((2 : ℝ) / 3) * (T : ℝ) ^ ((1 : ℝ) / 3) :=
      mul_nonneg (mul_nonneg (by positivity) (Real.rpow_nonneg hV _))
        (Real.rpow_nonneg hT_pos.le _)
    linarith
  · push Not at hK
    set M : ℕ := P.numParts - 1
    have hPM : P.numParts = M + 1 := by omega
    let emb : Fin M → Fin P.numParts := fun j ↦ ⟨j.val, by omega⟩
    let seg : Fin M → Finset ℕ := fun j ↦ Finset.Ioc (P.partStart (emb j)) (P.partEnd (emb j))
    have hseg_disj : (↑(Finset.univ : Finset (Fin M)) : Set (Fin M)).PairwiseDisjoint seg := by
      intro j₁ _ j₂ _ hjne
      change Disjoint (seg j₁) (seg j₂)
      rw [Finset.disjoint_left]
      intro t ht₁ ht₂
      rw [Finset.mem_Ioc] at ht₁ ht₂
      rcases lt_trichotomy j₁ j₂ with hlt | rfl | hgt
      · have hle := P.partEnd_le_partStart_of_lt (show emb j₁ < emb j₂ from hlt); omega
      · exact hjne rfl
      · have hle := P.partEnd_le_partStart_of_lt (show emb j₂ < emb j₁ from hgt); omega
    have hseg_sub : Finset.univ.biUnion seg ⊆ Finset.Ioc 0 (T - 1) := by
      intro t ht
      rw [Finset.mem_biUnion] at ht
      obtain ⟨j, _, htj⟩ := ht
      rw [Finset.mem_Ioc] at htj ⊢
      let lastPart : Fin P.numParts := ⟨M, by omega⟩
      have hend_le : P.partEnd (emb j) ≤ P.partStart lastPart :=
        P.partEnd_le_partStart_of_lt (show emb j < lastPart from j.isLt)
      have hlast_lt : P.partStart lastPart < T := P.partStart_lt lastPart
      omega
    have hsum_lower :
        ∑ j : Fin M, 1 / Real.sqrt ((P.partLen (emb j) + 1 : ℕ) : ℝ) ≤ V := by
      have hstep : ∀ j : Fin M,
          1 / Real.sqrt ((P.partLen (emb j) + 1 : ℕ) : ℝ) ≤ ∑ t ∈ seg j, v t := by
        intro j
        let lastPart : Fin P.numParts := ⟨M, by omega⟩
        have hend_lt : P.partEnd (emb j) < T := lt_of_le_of_lt
          (P.partEnd_le_partStart_of_lt (show emb j < lastPart from j.isLt))
          (P.partStart_lt lastPart)
        rw [hEnd_eq (emb j)] at hend_lt
        have hgt := gt_of_greedyNext_lt (P.partStart_lt (emb j)) v hend_lt
        rw [← hEnd_eq (emb j)] at hgt
        simpa [P.partLen_def, seg] using hgt.le
      calc
        ∑ j : Fin M, 1 / Real.sqrt ((P.partLen (emb j) + 1 : ℕ) : ℝ)
            ≤ ∑ j : Fin M, ∑ t ∈ seg j, v t := Finset.sum_le_sum fun j _ ↦ hstep j
        _ = ∑ t ∈ Finset.univ.biUnion seg, v t := (Finset.sum_biUnion hseg_disj).symm
        _ ≤ ∑ t ∈ Finset.Ioc 0 (T - 1), v t :=
            Finset.sum_le_sum_of_subset_of_nonneg hseg_sub fun t _ _ ↦ hv t
        _ ≤ V := hsum
    have hsum_len : ∑ j : Fin M, ((P.partLen (emb j) + 1 : ℕ) : ℝ) ≤ 8 * (T : ℝ) := by
      have hinj : Function.Injective emb := fun a b h ↦ Fin.ext (by simpa [emb] using h)
      have hlen_nat : ∑ j : Fin M, P.partLen (emb j) ≤ T := by
        calc
          ∑ j : Fin M, P.partLen (emb j)
              = ∑ k ∈ Finset.univ.image emb, P.partLen k :=
                (Finset.sum_image fun _ _ _ _ h ↦ hinj h).symm
          _ ≤ ∑ k : Fin P.numParts, P.partLen k :=
                Finset.sum_le_sum_of_subset (Finset.subset_univ _)
          _ = T := P.sum_partLen
      have hM_le_T : M ≤ T := le_trans (Nat.sub_le _ _) P.numParts_le
      have hnat : ∑ j : Fin M, (P.partLen (emb j) + 1) ≤ 8 * T := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          smul_eq_mul, mul_one]
        omega
      exact_mod_cast hnat
    let f : Fin M → ℝ := fun j ↦ (((P.partLen (emb j) + 1 : ℕ) : ℝ)) ^ (-(1 : ℝ) / 3)
    let g : Fin M → ℝ := fun j ↦ (((P.partLen (emb j) + 1 : ℕ) : ℝ)) ^ ((1 : ℝ) / 3)
    have hpq : ((3 : ℝ) / 2).HolderConjugate 3 := by rw [Real.holderConjugate_iff]; norm_num
    have hholder := Real.inner_le_Lp_mul_Lq (Finset.univ : Finset (Fin M)) f g hpq
    have hfg_one : ∑ j : Fin M, f j * g j = (M : ℝ) := by
      have hterm : ∀ j : Fin M, f j * g j = 1 := fun j ↦ by
        dsimp [f, g]; rw [← Real.rpow_add (by positivity)]; norm_num
      simp [hterm]
    have hf_pow : ∑ j : Fin M, |f j| ^ ((3 : ℝ) / 2) =
        ∑ j : Fin M, 1 / Real.sqrt ((P.partLen (emb j) + 1 : ℕ) : ℝ) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hx : (0 : ℝ) < ((P.partLen (emb j) + 1 : ℕ) : ℝ) := by positivity
      rw [abs_of_nonneg (Real.rpow_nonneg hx.le _), ← Real.rpow_mul hx.le,
        show -(1 : ℝ) / 3 * ((3 : ℝ) / 2) = -((1 : ℝ) / 2) by norm_num,
        Real.rpow_neg hx.le, ← Real.sqrt_eq_rpow, one_div]
    have hg_pow : ∑ j : Fin M, |g j| ^ (3 : ℝ) =
        ∑ j : Fin M, ((P.partLen (emb j) + 1 : ℕ) : ℝ) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hx : (0 : ℝ) < ((P.partLen (emb j) + 1 : ℕ) : ℝ) := by positivity
      rw [abs_of_nonneg (Real.rpow_nonneg hx.le _), ← Real.rpow_mul hx.le]
      norm_num
    rw [hfg_one, hf_pow, hg_pow, show (1 : ℝ) / ((3 : ℝ) / 2) = (2 : ℝ) / 3 by norm_num] at hholder
    have hA_nonneg : 0 ≤ ∑ j : Fin M, 1 / Real.sqrt ((P.partLen (emb j) + 1 : ℕ) : ℝ) :=
      Finset.sum_nonneg fun _ _ ↦ by positivity
    have hB_nonneg : 0 ≤ ∑ j : Fin M, ((P.partLen (emb j) + 1 : ℕ) : ℝ) :=
      Finset.sum_nonneg fun _ _ ↦ by positivity
    have hA_rpow :
        (∑ j : Fin M, 1 / Real.sqrt ((P.partLen (emb j) + 1 : ℕ) : ℝ)) ^ ((2 : ℝ) / 3) ≤
          V ^ ((2 : ℝ) / 3) :=
      Real.rpow_le_rpow hA_nonneg hsum_lower (by positivity)
    have hB_rpow :
        (∑ j : Fin M, ((P.partLen (emb j) + 1 : ℕ) : ℝ)) ^ ((1 : ℝ) / 3) ≤
          2 * (T : ℝ) ^ ((1 : ℝ) / 3) := by
      have h8 : (8 * (T : ℝ)) ^ ((1 : ℝ) / 3) = 2 * (T : ℝ) ^ ((1 : ℝ) / 3) := by
        rw [Real.mul_rpow (by positivity) hT_pos.le, show (8 : ℝ) = (2 : ℝ) ^ (3 : ℝ) by norm_num,
          ← Real.rpow_mul (by positivity)]
        norm_num
      exact h8 ▸ Real.rpow_le_rpow hB_nonneg hsum_len (by positivity)
    have hM_bound : (M : ℝ) ≤ 2 * V ^ ((2 : ℝ) / 3) * (T : ℝ) ^ ((1 : ℝ) / 3) := by
      calc
        (M : ℝ) ≤
            (∑ j : Fin M, 1 / Real.sqrt ((P.partLen (emb j) + 1 : ℕ) : ℝ)) ^ ((2 : ℝ) / 3) *
              (∑ j : Fin M, ((P.partLen (emb j) + 1 : ℕ) : ℝ)) ^ ((1 : ℝ) / 3) := hholder
        _ ≤ V ^ ((2 : ℝ) / 3) * (2 * (T : ℝ) ^ ((1 : ℝ) / 3)) :=
            mul_le_mul hA_rpow hB_rpow (Real.rpow_nonneg hB_nonneg _) (Real.rpow_nonneg hV _)
        _ = 2 * V ^ ((2 : ℝ) / 3) * (T : ℝ) ^ ((1 : ℝ) / 3) := by ring
    have hP_cast : (P.numParts : ℝ) = (M : ℝ) + 1 := by exact_mod_cast hPM
    linarith

/-! ### Switch-Budget Partition -/

/-- **Switch-Budget Partition**: If `f : ℕ → α` switches values at most `S` times across
`Finset.Ioc 0 (T - 1)` (`1 ≤ T`), then `[0, T)` admits a contiguous partition into at most `S + 1`
intervals on each of which `f` is constant. -/
theorem exists_switch_partition {α : Type*} [DecidableEq α] {T S : ℕ} (hT : 1 ≤ T) (f : ℕ → α)
    (hS : (∑ t ∈ Finset.Ioc 0 (T - 1), if f t = f (t - 1) then 0 else 1) ≤ S) :
    ∃ P : IntervalPartition T, P.numParts ≤ S + 1 ∧
      ∀ k : Fin P.numParts, ∀ i j,
        P.partStart k ≤ i → i < P.partEnd k → P.partStart k ≤ j → j < P.partEnd k →
          f i = f j := by
  let sw : Finset ℕ := (Finset.Ioc 0 (T - 1)).filter fun t ↦ f t ≠ f (t - 1)
  have hsw_card : sw.card ≤ S := by
    have hEq : sw.card = ∑ t ∈ Finset.Ioc 0 (T - 1), if f t = f (t - 1) then 0 else 1 := by
      rw [Finset.card_filter]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      by_cases h : f t = f (t - 1) <;> simp [h]
    omega
  let B : Finset ℕ := insert 0 (insert T sw)
  have h0B : 0 ∈ B := Finset.mem_insert_self 0 _
  have hTB : T ∈ B := Finset.mem_insert_of_mem (Finset.mem_insert_self T _)
  have hBle : ∀ b ∈ B, b ≤ T := by
    intro b hb
    rcases Finset.mem_insert.mp hb with rfl | hb'
    · exact Nat.zero_le T
    · rcases Finset.mem_insert.mp hb' with rfl | hbsw
      · exact le_rfl
      · have hIoc := Finset.mem_Ioc.mp (Finset.mem_filter.mp hbsw).1; omega
  have hT_notMem : T ∉ sw := fun hmem ↦ by
    have hIoc := Finset.mem_Ioc.mp (Finset.mem_filter.mp hmem).1; omega
  have h0_notMem : 0 ∉ insert T sw := fun hmem ↦ by
    rcases Finset.mem_insert.mp hmem with h0T | h0sw
    · omega
    · have hIoc := Finset.mem_Ioc.mp (Finset.mem_filter.mp h0sw).1; omega
  have hB_card : B.card = sw.card + 2 := by
    rw [Finset.card_insert_of_notMem h0_notMem, Finset.card_insert_of_notMem hT_notMem]
  let P := ofBoundaryFinset T B h0B hTB hBle
  have hP_card : P.numParts + 1 = B.card := numParts_ofBoundaryFinset_add_one T B h0B hTB hBle
  have hconst_start : ∀ k : Fin P.numParts, ∀ m,
      P.partStart k ≤ m → m < P.partEnd k → f m = f (P.partStart k) := by
    intro k m
    induction m with
    | zero => intro hm _; rw [Nat.eq_zero_of_le_zero hm]
    | succ m ih =>
      intro hm_ge hm_lt
      rcases eq_or_lt_of_le hm_ge with hEq | hlt
      · rw [← hEq]
      · have him : f m = f (P.partStart k) := ih (Nat.le_of_lt_succ hlt) (Nat.lt_of_succ_lt hm_lt)
        have hnotB : m + 1 ∉ B := notMem_of_partStart_lt_lt_partEnd T B h0B hTB hBle k hlt hm_lt
        have hnotsw : m + 1 ∉ sw := fun hmem ↦
          hnotB (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hmem))
        have hm1_lt_T : m + 1 < T := lt_of_lt_of_le hm_lt (P.partEnd_le k)
        have hm1_Ioc : m + 1 ∈ Finset.Ioc 0 (T - 1) := Finset.mem_Ioc.mpr ⟨by omega, by omega⟩
        have hfeq : f (m + 1) = f m := by
          by_contra hne; exact hnotsw (Finset.mem_filter.mpr ⟨hm1_Ioc, hne⟩)
        rw [hfeq, him]
  refine ⟨P, by omega, fun k i j hi1 hi2 hj1 hj2 ↦ ?_⟩
  rw [hconst_start k i hi1 hi2, hconst_start k j hj1 hj2]

/-! ### Common Refinement / Projection of Two Partitions -/

private def boundaryFinset {T : ℕ} (P : IntervalPartition T) : Finset ℕ :=
  Finset.univ.image P.bounds

private lemma zero_mem_boundaryFinset {T : ℕ} (P : IntervalPartition T) : 0 ∈ boundaryFinset P :=
  Finset.mem_image.mpr ⟨0, Finset.mem_univ _, P.bounds_zero⟩

private lemma horizon_mem_boundaryFinset {T : ℕ} (P : IntervalPartition T) : T ∈ boundaryFinset P :=
  Finset.mem_image.mpr ⟨Fin.last P.numParts, Finset.mem_univ _, P.bounds_last⟩

private lemma le_of_mem_boundaryFinset {T : ℕ} (P : IntervalPartition T) {b : ℕ}
    (hb : b ∈ boundaryFinset P) : b ≤ T := by
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hb; exact P.bounds_le i

private lemma card_boundaryFinset {T : ℕ} (P : IntervalPartition T) :
    (boundaryFinset P).card = P.numParts + 1 := by
  rw [boundaryFinset, Finset.card_image_of_injective _ P.strictMono_bounds.injective,
    Finset.card_univ, Fintype.card_fin]

private lemma coe_boundaryFinset {T : ℕ} (P : IntervalPartition T) :
    (boundaryFinset P : Set ℕ) = Set.range P.bounds := by simp [boundaryFinset]

/-- Common refinement of two partitions `P₁ P₂ : IntervalPartition T`, formed by sorting the union
`Set.range P₁.bounds ∪ Set.range P₂.bounds` of their boundary points. -/
noncomputable def refinePartitions {T : ℕ} (P₁ P₂ : IntervalPartition T) : IntervalPartition T :=
  ofBoundaryFinset T (boundaryFinset P₁ ∪ boundaryFinset P₂)
    (Finset.mem_union_left _ (zero_mem_boundaryFinset P₁))
    (Finset.mem_union_left _ (horizon_mem_boundaryFinset P₁))
    (fun _ hb ↦ (Finset.mem_union.mp hb).elim (le_of_mem_boundaryFinset P₁)
      (le_of_mem_boundaryFinset P₂))

@[simp] theorem range_bounds_refinePartitions {T : ℕ} (P₁ P₂ : IntervalPartition T) :
    Set.range (refinePartitions P₁ P₂).bounds = Set.range P₁.bounds ∪ Set.range P₂.bounds := by
  rw [refinePartitions, range_bounds_ofBoundaryFinset, Finset.coe_union, coe_boundaryFinset,
    coe_boundaryFinset]

/-- When `1 ≤ T`, `P₁` and `P₂` share at least the two distinct endpoints `0` and `T`, so their
common refinement satisfies `(refinePartitions P₁ P₂).numParts + 1 ≤ P₁.numParts + P₂.numParts`. -/
theorem numParts_refinePartitions_add_one_le {T : ℕ} (P₁ P₂ : IntervalPartition T) (hT : 1 ≤ T) :
    (refinePartitions P₁ P₂).numParts + 1 ≤ P₁.numParts + P₂.numParts := by
  have hcard_R : (refinePartitions P₁ P₂).numParts + 1 =
      (boundaryFinset P₁ ∪ boundaryFinset P₂).card := by
    rw [refinePartitions]; exact numParts_ofBoundaryFinset_add_one T _ _ _ _
  have hunion := Finset.card_union_add_card_inter (boundaryFinset P₁) (boundaryFinset P₂)
  rw [card_boundaryFinset P₁, card_boundaryFinset P₂] at hunion
  have hsub : ({0, T} : Finset ℕ) ⊆ boundaryFinset P₁ ∩ boundaryFinset P₂ := fun x hx ↦ by
    rcases Finset.mem_insert.mp hx with rfl | hxT
    · exact Finset.mem_inter.mpr ⟨zero_mem_boundaryFinset P₁, zero_mem_boundaryFinset P₂⟩
    · rw [Finset.mem_singleton.mp hxT]
      exact Finset.mem_inter.mpr ⟨horizon_mem_boundaryFinset P₁, horizon_mem_boundaryFinset P₂⟩
  have hinter_ge : 2 ≤ (boundaryFinset P₁ ∩ boundaryFinset P₂).card := by
    rw [← Finset.card_pair (show (0 : ℕ) ≠ T by omega)]; exact Finset.card_le_card hsub
  omega

/-- Upper bound `(refinePartitions P₁ P₂).numParts ≤ P₁.numParts + P₂.numParts - 1` on the number
of intervals in the common refinement. -/
theorem numParts_refinePartitions_le {T : ℕ} (P₁ P₂ : IntervalPartition T) :
    (refinePartitions P₁ P₂).numParts ≤ P₁.numParts + P₂.numParts - 1 := by
  rcases Nat.eq_zero_or_pos T with rfl | hT
  · have h0 := (refinePartitions P₁ P₂).numParts_le; omega
  · have h := numParts_refinePartitions_add_one_le P₁ P₂ hT; omega

private lemma sub_of_subset_boundaryFinset {T : ℕ} (Q : IntervalPartition T) (B : Finset ℕ)
    (h0 : 0 ∈ B) (hT_mem : T ∈ B) (hB_le : ∀ b ∈ B, b ≤ T) (hsub : boundaryFinset Q ⊆ B)
    (m : Fin (ofBoundaryFinset T B h0 hT_mem hB_le).numParts) :
    ∃ k : Fin Q.numParts,
      Q.partStart k ≤ (ofBoundaryFinset T B h0 hT_mem hB_le).partStart m ∧
        (ofBoundaryFinset T B h0 hT_mem hB_le).partEnd m ≤ Q.partEnd k := by
  let R := ofBoundaryFinset T B h0 hT_mem hB_le
  have hspec := Q.partIndex_spec (R.partStart_lt m)
  refine ⟨Q.partIndex (R.partStart_lt m), hspec.1, ?_⟩
  by_contra hgt; push Not at hgt
  exact notMem_of_partStart_lt_lt_partEnd T B h0 hT_mem hB_le m hspec.2 hgt
    (hsub (Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩))

/-- Every interval of `refinePartitions P₁ P₂` is contained in a single interval of `P₁`. -/
theorem refinePartitions_sub_left {T : ℕ} (P₁ P₂ : IntervalPartition T)
    (m : Fin (refinePartitions P₁ P₂).numParts) :
    ∃ k₁ : Fin P₁.numParts,
      P₁.partStart k₁ ≤ (refinePartitions P₁ P₂).partStart m ∧
        (refinePartitions P₁ P₂).partEnd m ≤ P₁.partEnd k₁ :=
  sub_of_subset_boundaryFinset P₁ _ _ _ _ Finset.subset_union_left m

/-- Every interval of `refinePartitions P₁ P₂` is contained in a single interval of `P₂`. -/
theorem refinePartitions_sub_right {T : ℕ} (P₁ P₂ : IntervalPartition T)
    (m : Fin (refinePartitions P₁ P₂).numParts) :
    ∃ k₂ : Fin P₂.numParts,
      P₂.partStart k₂ ≤ (refinePartitions P₁ P₂).partStart m ∧
        (refinePartitions P₁ P₂).partEnd m ≤ P₂.partEnd k₂ :=
  sub_of_subset_boundaryFinset P₂ _ _ _ _ Finset.subset_union_right m

/-! ### Epoch-Crossing Counting Lemma -/

/-- **Epoch-Crossing Counting Lemma**: If no non-final epoch `[E.partStart τ, E.partEnd τ)`
(`τ.val + 1 < E.numParts`) of `E` is contained within a single interval of `P`, then each non-final
epoch crosses at least one boundary of `P`, forcing `E.numParts ≤ P.numParts`. -/
theorem numParts_le_of_no_contained_epoch {T : ℕ} (E P : IntervalPartition T)
    (h : ∀ τ : Fin E.numParts, τ.val + 1 < E.numParts →
      ∀ k : Fin P.numParts, ¬ (P.partStart k ≤ E.partStart τ ∧ E.partEnd τ ≤ P.partEnd k)) :
    E.numParts ≤ P.numParts := by
  let g : Fin E.numParts → Fin P.numParts := fun τ ↦ P.partIndex (E.partStart_lt τ)
  have hg : StrictMono g := by
    intro τ₁ τ₂ hτ
    have hτ₁_lt : τ₁.val + 1 < E.numParts := Nat.lt_of_le_of_lt hτ τ₂.isLt
    have hspec₁ := P.partIndex_spec (E.partStart_lt τ₁)
    have hspec₂ := P.partIndex_spec (E.partStart_lt τ₂)
    have hend_lt : P.partEnd (g τ₁) < E.partEnd τ₁ := by
      by_contra hle; push Not at hle; exact h τ₁ hτ₁_lt (g τ₁) ⟨hspec₁.1, hle⟩
    have hlt_end : P.partEnd (g τ₁) < P.partEnd (g τ₂) :=
      lt_of_lt_of_le (lt_of_lt_of_le hend_lt (E.partEnd_le_partStart_of_lt hτ)) hspec₂.2.le
    by_contra hge
    push Not at hge
    exact (not_le_of_gt hlt_end) (P.strictMono_partEnd.monotone hge)
  simpa using Fintype.card_le_of_injective g hg.injective

/-! ### Reusable Analytic Summation and Radical Inequalities -/

/-- Partial-sum upper bound `∑_{k=0}^{N-1} 1 / √(k + 1) ≤ 2 √N`. -/
theorem sum_inv_sqrt_le_two_sqrt (N : ℕ) :
    ∑ k ∈ Finset.range N, (Real.sqrt ((k + 1 : ℕ) : ℝ))⁻¹ ≤ 2 * Real.sqrt (N : ℝ) := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have hpos : 0 < Real.sqrt ((n + 1 : ℕ) : ℝ) := by positivity
    have hmono : Real.sqrt (n : ℝ) ≤ Real.sqrt ((n + 1 : ℕ) : ℝ) :=
      Real.sqrt_le_sqrt (by exact_mod_cast Nat.le_succ n)
    have hdiff : (Real.sqrt ((n + 1 : ℕ) : ℝ) - Real.sqrt (n : ℝ)) *
        (Real.sqrt ((n + 1 : ℕ) : ℝ) + Real.sqrt (n : ℝ)) = 1 := by
      have hring : (Real.sqrt ((n + 1 : ℕ) : ℝ) - Real.sqrt (n : ℝ)) *
          (Real.sqrt ((n + 1 : ℕ) : ℝ) + Real.sqrt (n : ℝ)) =
            Real.sqrt ((n + 1 : ℕ) : ℝ) ^ 2 - Real.sqrt (n : ℝ) ^ 2 := by ring
      rw [hring, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
      push_cast; ring
    have hprod_le : 1 ≤ (Real.sqrt ((n + 1 : ℕ) : ℝ) - Real.sqrt (n : ℝ)) *
        (2 * Real.sqrt ((n + 1 : ℕ) : ℝ)) := by
      rw [← hdiff]
      exact mul_le_mul_of_nonneg_left (by linarith) (sub_nonneg.mpr hmono)
    have hstep : (Real.sqrt ((n + 1 : ℕ) : ℝ))⁻¹ ≤
        2 * (Real.sqrt ((n + 1 : ℕ) : ℝ) - Real.sqrt (n : ℝ)) := by
      rw [inv_eq_one_div, div_le_iff₀ hpos]; linarith
    linarith

/-- Shifted interval version of `sum_inv_sqrt_le_two_sqrt` over `Finset.Ico s e`. -/
theorem sum_Ico_inv_sqrt_le (s e : ℕ) :
    ∑ t ∈ Finset.Ico s e, (Real.sqrt ((t - s + 1 : ℕ) : ℝ))⁻¹ ≤
      2 * Real.sqrt ((e - s : ℕ) : ℝ) := by
  rw [Finset.sum_Ico_eq_sum_range]
  simp only [Nat.add_sub_cancel_left]
  exact sum_inv_sqrt_le_two_sqrt (e - s)

/-- Harmonic partial-sum bound `∑_{k=0}^{N-1} 1 / (k + 1) ≤ 1 + log N` for `1 ≤ N`. -/
theorem sum_inv_le_one_add_log (N : ℕ) (hN : 1 ≤ N) :
    ∑ k ∈ Finset.range N, (((k + 1 : ℕ) : ℝ))⁻¹ ≤ 1 + Real.log (N : ℝ) := by
  induction N, hN using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    rw [Finset.sum_range_succ]
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
    have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
    have hlog_div := Real.log_le_sub_one_of_pos (div_pos hm_pos hm1_pos)
    rw [Real.log_div hm_pos.ne' hm1_pos.ne'] at hlog_div
    have hdiff : (m : ℝ) / ((m + 1 : ℕ) : ℝ) - 1 = -(((m + 1 : ℕ) : ℝ))⁻¹ := by
      field_simp [hm1_pos.ne']; push_cast; ring
    rw [hdiff] at hlog_div
    linarith

/-- Shifted interval version of `sum_inv_le_one_add_log` over `Finset.Ico s e` when `s < e`. -/
theorem sum_Ico_inv_le_one_add_log {s e : ℕ} (hse : s < e) :
    ∑ t ∈ Finset.Ico s e, (((t - s + 1 : ℕ) : ℝ))⁻¹ ≤ 1 + Real.log ((e - s : ℕ) : ℝ) := by
  rw [Finset.sum_Ico_eq_sum_range]
  simp only [Nat.add_sub_cancel_left]
  exact sum_inv_le_one_add_log (e - s) (by omega)

private lemma sum_inv_sq_succ_le (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), (((k + 1 : ℕ) : ℝ) ^ 2)⁻¹ ≤
      2 - (((n + 1 : ℕ) : ℝ))⁻¹ := by
  induction n with
  | zero => norm_num
  | succ m ih =>
    rw [Finset.sum_range_succ]
    have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
    have hm2_pos : (0 : ℝ) < ((m + 1 + 1 : ℕ) : ℝ) := by positivity
    have hstep : (((m + 1 + 1 : ℕ) : ℝ) ^ 2)⁻¹ ≤
        (((m + 1 : ℕ) : ℝ))⁻¹ - (((m + 1 + 1 : ℕ) : ℝ))⁻¹ := by
      have hdiff : (((m + 1 : ℕ) : ℝ))⁻¹ - (((m + 1 + 1 : ℕ) : ℝ))⁻¹ =
          (((m + 1 : ℕ) : ℝ) * ((m + 1 + 1 : ℕ) : ℝ))⁻¹ := by
        rw [inv_eq_one_div, inv_eq_one_div, inv_eq_one_div,
          div_sub_div _ _ hm1_pos.ne' hm2_pos.ne']
        congr 1; push_cast; ring
      rw [hdiff, inv_le_inv₀ (by positivity) (by positivity)]
      have hle : ((m + 1 : ℕ) : ℝ) ≤ ((m + 1 + 1 : ℕ) : ℝ) := by
        exact_mod_cast Nat.le_succ (m + 1)
      nlinarith
    linarith

/-- Basel-type elementary bound `∑_{k=0}^{N-1} 1 / (k + 1)^2 ≤ 2`. -/
theorem sum_inv_sq_le_two (N : ℕ) :
    ∑ k ∈ Finset.range N, (((k + 1 : ℕ) : ℝ) ^ 2)⁻¹ ≤ 2 := by
  cases N with
  | zero => norm_num
  | succ n =>
    have h := sum_inv_sq_succ_le n
    have hpos : (0 : ℝ) ≤ (((n + 1 : ℕ) : ℝ))⁻¹ := by positivity
    linarith

/-- Cauchy–Schwarz bound `∑_{i ∈ s} √(a_i) ≤ √(|s| ∑_{i ∈ s} a_i)` for nonnegative `a_i`. -/
theorem sum_sqrt_le_sqrt_mul_sum {ι : Type*} (s : Finset ι) (a : ι → ℝ)
    (ha : ∀ i ∈ s, 0 ≤ a i) :
    ∑ i ∈ s, Real.sqrt (a i) ≤ Real.sqrt ((s.card : ℝ) * ∑ i ∈ s, a i) := by
  have hpq : (2 : ℝ).HolderConjugate 2 := by rw [Real.holderConjugate_iff]; norm_num
  have hcs := Real.inner_le_Lp_mul_Lq s (fun _ ↦ (1 : ℝ)) (fun i ↦ Real.sqrt (a i)) hpq
  have h1 : ∑ _i ∈ s, |(1 : ℝ)| ^ (2 : ℝ) = (s.card : ℝ) := by norm_num
  have h2 : ∑ i ∈ s, |Real.sqrt (a i)| ^ (2 : ℝ) = ∑ i ∈ s, a i := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [abs_of_nonneg (Real.sqrt_nonneg _), Real.rpow_two, Real.sq_sqrt (ha i hi)]
  simp only [one_mul, h1, h2] at hcs
  rw [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, ← Real.sqrt_mul (by positivity)] at hcs
  exact hcs

/-- Concavity / Jensen bound `∑_{i ∈ s} (1 + log a_i) ≤ |s| (1 + log ((∑_{i ∈ s} a_i) / |s|))`
for a nonempty finset `s` and strictly positive `a_i`. -/
theorem sum_one_add_log_le_mul_one_add_log_div {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    (a : ι → ℝ) (ha : ∀ i ∈ s, 0 < a i) :
    ∑ i ∈ s, (1 + Real.log (a i)) ≤
      (s.card : ℝ) * (1 + Real.log ((∑ i ∈ s, a i) / (s.card : ℝ))) := by
  have hcard_pos : (0 : ℝ) < (s.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hs
  have hsum_pos : 0 < ∑ i ∈ s, a i := Finset.sum_pos ha hs
  set avg : ℝ := (∑ i ∈ s, a i) / (s.card : ℝ)
  have havg_pos : 0 < avg := div_pos hsum_pos hcard_pos
  have hsum_ub : ∑ i ∈ s, (1 + Real.log (a i)) ≤ ∑ i ∈ s, (Real.log avg + a i / avg) := by
    refine Finset.sum_le_sum fun i hi ↦ ?_
    have hai : 0 < a i := ha i hi
    have hlog := Real.log_le_sub_one_of_pos (div_pos hai havg_pos)
    rw [Real.log_div hai.ne' havg_pos.ne'] at hlog
    linarith
  have hrhs : ∑ i ∈ s, (Real.log avg + a i / avg) = (s.card : ℝ) * (1 + Real.log avg) := by
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.sum_div]
    have hdiv : (∑ i ∈ s, a i) / avg = (s.card : ℝ) := by
      dsimp [avg]; field_simp [hsum_pos.ne', hcard_pos.ne']
    rw [hdiv]; ring
  linarith

/-- Monotonicity of `m ↦ m (1 + log (T / m))` on `(0, T]`. -/
theorem mul_one_add_log_div_mono {T m₁ m₂ : ℝ} (hm₁ : 0 < m₁) (hm : m₁ ≤ m₂) (hm₂ : m₂ ≤ T) :
    m₁ * (1 + Real.log (T / m₁)) ≤ m₂ * (1 + Real.log (T / m₂)) := by
  have hm₂_pos : 0 < m₂ := lt_of_lt_of_le hm₁ hm
  have hT_pos : 0 < T := lt_of_lt_of_le hm₂_pos hm₂
  have hsplit : Real.log (T / m₁) = Real.log (T / m₂) + Real.log (m₂ / m₁) := by
    have hmul : T / m₁ = (T / m₂) * (m₂ / m₁) := by field_simp [hm₁.ne', hm₂_pos.ne']
    rw [hmul, Real.log_mul (div_pos hT_pos hm₂_pos).ne' (div_pos hm₂_pos hm₁).ne']
  have hlog_ub : m₁ * Real.log (m₂ / m₁) ≤ m₂ - m₁ := by
    have hmul := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hm₂_pos hm₁)) hm₁.le
    have hrhs : m₁ * (m₂ / m₁ - 1) = m₂ - m₁ := by field_simp [hm₁.ne']
    linarith
  have hmon : m₁ * Real.log (T / m₂) ≤ m₂ * Real.log (T / m₂) :=
    mul_le_mul_of_nonneg_right hm (Real.log_nonneg ((one_le_div hm₂_pos).mpr hm₂))
  rw [hsplit]
  linarith

private lemma sqrt_linear_v_mul_T_le {c d r V : ℝ} {T : ℕ} (hr : 0 ≤ r) (hc : c ≤ r ^ 2)
    (hd : d ≤ r ^ 2) (hV : 0 ≤ V) (hT : 1 ≤ T) :
    Real.sqrt ((c * V ^ ((2 : ℝ) / 3) * (T : ℝ) ^ ((1 : ℝ) / 3) + d) * (T : ℝ)) ≤
      r * (V ^ ((1 : ℝ) / 3) + 1) * (T : ℝ) ^ ((2 : ℝ) / 3) := by
  have hT_one : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
  have hT_pos : (0 : ℝ) < (T : ℝ) := by linarith
  have hT_nonneg : (0 : ℝ) ≤ (T : ℝ) := hT_pos.le
  have hv1_nonneg : 0 ≤ V ^ ((1 : ℝ) / 3) := Real.rpow_nonneg hV _
  have hv2_nonneg : 0 ≤ V ^ ((2 : ℝ) / 3) := Real.rpow_nonneg hV _
  have ht23_nonneg : 0 ≤ (T : ℝ) ^ ((2 : ℝ) / 3) := Real.rpow_nonneg hT_nonneg _
  have ht43_nonneg : 0 ≤ (T : ℝ) ^ ((4 : ℝ) / 3) := Real.rpow_nonneg hT_nonneg _
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  have hv_sq : (V ^ ((1 : ℝ) / 3)) ^ 2 = V ^ ((2 : ℝ) / 3) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hV]; norm_num
  have ht_sq : ((T : ℝ) ^ ((2 : ℝ) / 3)) ^ 2 = (T : ℝ) ^ ((4 : ℝ) / 3) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hT_nonneg]; norm_num
  have ht_prod : (T : ℝ) ^ ((1 : ℝ) / 3) * (T : ℝ) = (T : ℝ) ^ ((4 : ℝ) / 3) := by
    calc (T : ℝ) ^ ((1 : ℝ) / 3) * (T : ℝ)
        = (T : ℝ) ^ ((1 : ℝ) / 3) * (T : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = (T : ℝ) ^ ((4 : ℝ) / 3) := by rw [← Real.rpow_add hT_pos]; norm_num
  have ht_le : (T : ℝ) ≤ (T : ℝ) ^ ((4 : ℝ) / 3) := by
    calc (T : ℝ) = (T : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ (T : ℝ) ^ ((4 : ℝ) / 3) := Real.rpow_le_rpow_of_exponent_le hT_one (by norm_num)
  have hrhs : (r * (V ^ ((1 : ℝ) / 3) + 1) * (T : ℝ) ^ ((2 : ℝ) / 3)) ^ 2 =
      r ^ 2 * V ^ ((2 : ℝ) / 3) * (T : ℝ) ^ ((4 : ℝ) / 3) +
        2 * r ^ 2 * V ^ ((1 : ℝ) / 3) * (T : ℝ) ^ ((4 : ℝ) / 3) +
        r ^ 2 * (T : ℝ) ^ ((4 : ℝ) / 3) := by
    rw [show (r * (V ^ ((1 : ℝ) / 3) + 1) * (T : ℝ) ^ ((2 : ℝ) / 3)) ^ 2 =
      r ^ 2 * ((V ^ ((1 : ℝ) / 3)) ^ 2 + 2 * V ^ ((1 : ℝ) / 3) + 1) *
        ((T : ℝ) ^ ((2 : ℝ) / 3)) ^ 2 by ring, hv_sq, ht_sq]
    ring
  have hlhs : (c * V ^ ((2 : ℝ) / 3) * (T : ℝ) ^ ((1 : ℝ) / 3) + d) * (T : ℝ) =
      c * V ^ ((2 : ℝ) / 3) * (T : ℝ) ^ ((4 : ℝ) / 3) + d * (T : ℝ) := by
    rw [show (c * V ^ ((2 : ℝ) / 3) * (T : ℝ) ^ ((1 : ℝ) / 3) + d) * (T : ℝ) =
      c * V ^ ((2 : ℝ) / 3) * ((T : ℝ) ^ ((1 : ℝ) / 3) * (T : ℝ)) + d * (T : ℝ) by ring, ht_prod]
  have hc_term : c * V ^ ((2 : ℝ) / 3) * (T : ℝ) ^ ((4 : ℝ) / 3) ≤
      r ^ 2 * V ^ ((2 : ℝ) / 3) * (T : ℝ) ^ ((4 : ℝ) / 3) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc hv2_nonneg) ht43_nonneg
  have hd_term : d * (T : ℝ) ≤ r ^ 2 * (T : ℝ) ^ ((4 : ℝ) / 3) :=
    le_trans (mul_le_mul_of_nonneg_right hd hT_nonneg)
      (mul_le_mul_of_nonneg_left ht_le (sq_nonneg r))
  have hmid : 0 ≤ 2 * r ^ 2 * V ^ ((1 : ℝ) / 3) * (T : ℝ) ^ ((4 : ℝ) / 3) := by positivity
  rw [hrhs, hlhs]
  linarith

/-- Radical simplification bound `√((2 V^{2/3} T^{1/3} + 1) T) ≤ √2 (V^{1/3} + 1) T^{2/3}` for
`0 ≤ V` and `1 ≤ T`. -/
theorem sqrt_two_mul_v_add_one_mul_T_le {V : ℝ} {T : ℕ} (hV : 0 ≤ V) (hT : 1 ≤ T) :
    Real.sqrt ((2 * V ^ ((2 : ℝ) / 3) * (T : ℝ) ^ ((1 : ℝ) / 3) + 1) * (T : ℝ)) ≤
      Real.sqrt 2 * (V ^ ((1 : ℝ) / 3) + 1) * (T : ℝ) ^ ((2 : ℝ) / 3) := by
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by positivity)
  exact sqrt_linear_v_mul_T_le (by positivity) (by linarith) (by linarith) hV hT

/-- Radical simplification bound `√((4 V^{2/3} T^{1/3} + 3) T) ≤ 2 (V^{1/3} + 1) T^{2/3}` for
`0 ≤ V` and `1 ≤ T`. -/
theorem sqrt_four_mul_v_add_three_mul_T_le {V : ℝ} {T : ℕ} (hV : 0 ≤ V) (hT : 1 ≤ T) :
    Real.sqrt ((4 * V ^ ((2 : ℝ) / 3) * (T : ℝ) ^ ((1 : ℝ) / 3) + 3) * (T : ℝ)) ≤
      2 * (V ^ ((1 : ℝ) / 3) + 1) * (T : ℝ) ^ ((2 : ℝ) / 3) :=
  sqrt_linear_v_mul_T_le (by positivity) (by norm_num) (by norm_num) hV hT

end Papers.arxiv_2509_18709

end
