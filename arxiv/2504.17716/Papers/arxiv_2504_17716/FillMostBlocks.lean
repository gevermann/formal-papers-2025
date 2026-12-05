module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Bertram, "Online Metric TSP",
   arXiv:2504.17716, https://arxiv.org/abs/2504.17716. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Topology.MetricSpace.Defs
public import Papers.arxiv_2504_17716.BlockPartition
public import Papers.arxiv_2504_17716.Defs
public import Papers.arxiv_2504_17716.FillMostBlocksCore

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2504_17716.MSTProxy

/-!
# The Four Claims and Lemma `half-alg` for `Fill-Most-Blocks`

Proves all four claims inside the proof of Lemma `half-alg` and Lemma `half-alg` itself for
Christian Bertram, *Online Metric TSP* (`arXiv:2504.17716`, Section 3, `main.tex:253-351`).

## Main results

- `fillMostBlocks_claim_net`: Claim 1 (`main.tex:292-294`).
- `fillMostBlocks_claim_unassigned_block`: Claim 2 (`main.tex:300-302`).
- `fillMostBlocks_claim_gaps`: Claim 3 (`main.tex:315-317`).
- `fillMostBlocks_claim_cost`: Claim 4 (`main.tex:322-324`).
- `fillMostBlocks_spec`: Lemma `half-alg` (`main.tex:253-257`).
-/

public section

namespace Papers.arxiv_2504_17716

/-! ### The Four Claims and Lemma `half-alg` (`main.tex:253-351`) -/

/-- Claim 1 (`main.tex:292-294`): after step 4(b) of `Fill-Most-Blocks` at any arrival step `t`,
the center set `C` is an `r`-net of a subset of known input points containing `x_t`. -/
theorem fillMostBlocks_claim_net {M : Type*} [MetricSpace M] [DecidableEq M] {n : ℕ}
    (hn : 0 < n) (x : Fin (halfCeil n) → M) (k : Fin (halfCeil n)) :
    let s := fmbRun n hn (k.1 + 1) (prefixDistMatrix (distMatrix x) k)
    ∃ S : Finset M, x k ∈ S ∧ IsNet s.radius S (centerFinset x s.centers) := by
  have hinv := fmbRun_inv hn x (k.1 + 1) k.2 k.2
  refine ⟨sliceImage x (fmbRun n hn (k.1 + 1) (prefixDistMatrix (distMatrix x) k)).lastResetStep
    (k.1 + 1), ?_, ?_⟩
  · exact mem_sliceImage.mpr ⟨k, fmbRun_lastResetStep_le hn x k, Nat.lt_succ_self k.1, rfl⟩
  · exact hinv.isNet

/-- Every point `k < halfCeil n` is placed in cell
`fmbPlaceCell n hn k (prefixDistMatrix (distMatrix x) k)` and remains there in the final `fmbRun`
array. -/
theorem fmbRun_arr_at_placeCell {M : Type*} [MetricSpace M] {n : ℕ}
    (hn : 0 < n) (x : Fin (halfCeil n) → M) (k : Fin (halfCeil n)) :
    (fmbRun n hn (halfCeil n) (distMatrix x)).arr
      (fmbPlaceCell n hn k (prefixDistMatrix (distMatrix x) k)) = some k.1 := by
  classical
  have hinv_k := fmbRun_inv hn x (k.1 + 1) k.2 k.2
  have hlast := hinv_k.lastPlaced_lt
  rcases hlast with h0 | ⟨hlt, harr⟩
  · omega
  · have hpref : distMatrix (fun i : Fin (k.1 + 1) ↦ x ⟨i.1, Nat.lt_of_lt_of_le i.2 k.2⟩) =
        prefixDistMatrix (distMatrix x) k := by
      funext i j; rfl
    have hlt' : (fmbRun n hn (k.1 + 1) (prefixDistMatrix (distMatrix x) k)).lastPlaced < n := by
      rw [← hpref]; exact hlt
    rw [fmbPlaceCell_eq_of_lt hn k _ hlt']
    have harr' : (fmbRun n hn (k.1 + 1) (distMatrix fun i : Fin (k.1 + 1) ↦
        x ⟨i.1, Nat.lt_of_lt_of_le i.2 k.2⟩)).arr
        ⟨(fmbRun n hn (k.1 + 1) (prefixDistMatrix (distMatrix x) k)).lastPlaced, hlt'⟩ =
        some k.1 := by
      have hidx_eq :
          (⟨(fmbRun n hn (k.1 + 1) (prefixDistMatrix (distMatrix x) k)).lastPlaced, hlt'⟩ : Fin n) =
            ⟨(fmbRun n hn (k.1 + 1) (distMatrix fun i : Fin (k.1 + 1) ↦
              x ⟨i.1, Nat.lt_of_lt_of_le i.2 k.2⟩)).lastPlaced, hlt⟩ := by
        apply Fin.ext
        exact congrArg (fun M ↦ (fmbRun n hn (k.1 + 1) M).lastPlaced) hpref.symm
      rw [hidx_eq]
      simpa using harr
    exact fmbRun_arr_mono hn x k.2 le_rfl le_rfl _ k.1 harr'

/-- Claim 2 (`main.tex:300-302`): at every step `k < ⌈n/2⌉` of `Fill-Most-Blocks`, an unassigned
non-full block exists and `Fill-Most-Blocks` places `x_k` irrevocably into a previously empty cell;
in particular, placements are injective across all `⌈n/2⌉` steps. -/
theorem fillMostBlocks_claim_unassigned_block {n : ℕ} (hn : 0 < n)
    (D : Fin (halfCeil n) → Fin (halfCeil n) → ℝ) (hD : IsPseudoMetricMatrix D) :
    Function.Injective (fun k : Fin (halfCeil n) ↦ fmbPlaceCell n hn k (prefixDistMatrix D k)) := by
  classical
  obtain ⟨Q, _, x, hx⟩ := exists_metricSpace_of_isPseudoMetricMatrix D hD
  have hmat : distMatrix x = D := funext fun i ↦ funext fun j ↦ hx i j
  subst hmat
  intro k₁ k₂ heq
  have h1 := fmbRun_arr_at_placeCell hn x k₁
  have h2 := fmbRun_arr_at_placeCell hn x k₂
  dsimp only at heq
  rw [heq] at h1
  exact Fin.ext (Option.some.inj (h1.symm.trans h2))

/-- `fillMostBlocksArray` places `x k` at cell
`fmbPlaceCell n hn k (prefixDistMatrix (distMatrix x) k)`. -/
theorem fillMostBlocksArray_at_placeCell {M : Type*} [MetricSpace M] {n : ℕ}
    (hn : 0 < n) (x : Fin (halfCeil n) → M) (k : Fin (halfCeil n)) :
    fillMostBlocksArray n x (fmbPlaceCell n hn k (prefixDistMatrix (distMatrix x) k)) =
      some (x k) := by
  rw [fillMostBlocksArray_of_pos hn x, fmbRun_arr_at_placeCell hn x k]
  simp [k.2]

/-- The occupied count of `fillMostBlocksArray n x` equals `halfCeil n`. -/
theorem fillMostBlocksArray_occupiedCount {M : Type*} [MetricSpace M] (n : ℕ)
    (x : Fin (halfCeil n) → M) :
    occupiedCount (fillMostBlocksArray n x) = halfCeil n := by
  classical
  by_cases hn : 0 < n
  · set s := fmbRun n hn (halfCeil n) (distMatrix x)
    have hinv := fmbRun_inv hn x (halfCeil n) le_rfl le_rfl
    have hbij :
        Finset.univ.filter (fun j : Fin n ↦ (fillMostBlocksArray n x j).isSome) =
          Finset.univ.image (fun k : Fin (halfCeil n) ↦
            fmbPlaceCell n hn k (prefixDistMatrix (distMatrix x) k)) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro hsome
        rw [fillMostBlocksArray_of_pos hn x] at hsome
        cases h : s.arr j with
        | none => simp [s, h] at hsome
        | some idx =>
          have hlt : idx < halfCeil n := hinv.arr_lt j idx h
          refine ⟨⟨idx, hlt⟩, ?_⟩
          have h2 := fmbRun_arr_at_placeCell hn x ⟨idx, hlt⟩
          exact hinv.arr_inj _ j idx h2 h
      · rintro ⟨k, rfl⟩
        rw [fillMostBlocksArray_at_placeCell hn x k]
        rfl
    rw [occupiedCount_eq_card_isSome, hbij, Finset.card_image_of_injective _
      (fillMostBlocks_claim_unassigned_block hn (distMatrix x) (isPseudoMetricMatrix_distMatrix x))]
    simp
  · have hn0 : n = 0 := Nat.eq_zero_of_not_pos hn
    subst hn0
    simp [halfCeil_zero]

/-- Claim 3 (`main.tex:315-317`): at termination of `Fill-Most-Blocks`, the number of gaps
satisfies $G(A) \le 2 \sqrt{n}$. -/
theorem fillMostBlocks_claim_gaps {M : Type*} [MetricSpace M] (n : ℕ)
    (x : Fin (halfCeil n) → M) :
    (gapCount (fillMostBlocksArray n x) : ℝ) ≤ 2 * Real.sqrt n := by
  classical
  by_cases hn : 0 < n
  · set s := fmbRun n hn (halfCeil n) (distMatrix x)
    have hinv : FMBInv hn x (halfCeil n) le_rfl s := fmbRun_inv hn x (halfCeil n) le_rfl le_rfl
    have hA_isSome : ∀ j : Fin n, (fillMostBlocksArray n x j).isSome ↔ (s.arr j).isSome := by
      intro j
      rw [fillMostBlocksArray_of_pos hn x]
      cases h : s.arr j with
      | none => simp
      | some idx =>
        have hlt : idx < halfCeil n := hinv.arr_lt j idx h
        simp [hlt]
    have hA_isNone : ∀ j : Fin n, (fillMostBlocksArray n x j).isNone ↔ ¬(s.arr j).isSome := by
      intro j
      rw [← hA_isSome j]
      cases fillMostBlocksArray n x j <;> simp
    -- Map each gap start `j` to the unique block containing `j`
    let blockOf : Fin n → Fin (fmbN2 n) := fun j ↦ (exists_block_coord hn j).choose
    have hblockOf_spec : ∀ j : Fin n,
        ∃ off < blockLen n (blockOf j), blockStart n (blockOf j) + off = j.1 :=
      fun j ↦ (exists_block_coord hn j).choose_spec
    have hinj :
        Set.InjOn blockOf ↑(Finset.univ.filter (IsGapStart (fillMostBlocksArray n x))) := by
      intro j₁ hj₁ j₂ hj₂ hbeq
      have hg₁ := (Finset.mem_filter.mp hj₁).2
      have hg₂ := (Finset.mem_filter.mp hj₂).2
      obtain ⟨o₁, ho₁_lt, ho₁_eq⟩ := hblockOf_spec j₁
      obtain ⟨o₂, ho₂_lt, ho₂_eq⟩ := hblockOf_spec j₂
      have ho₁_eq_fill : o₁ = s.fill (blockOf j₁) := by
        have hj₁_eq : j₁ = ⟨blockStart n (blockOf j₁) + o₁, blockStart_add_lt _ ho₁_lt⟩ :=
          Fin.ext ho₁_eq.symm
        have hnone₁ : ¬(s.arr j₁).isSome := (hA_isNone j₁).mp hg₁.1
        rw [hj₁_eq, hinv.arr_block_some (blockOf j₁) o₁ ho₁_lt] at hnone₁
        have hge : s.fill (blockOf j₁) ≤ o₁ := Nat.le_of_not_lt hnone₁
        by_contra hne
        have hgt : s.fill (blockOf j₁) < o₁ := lt_of_le_of_ne hge (Ne.symm hne)
        have hpos : 0 < j₁.1 := by omega
        have hprev_some := (hA_isSome _).mp (hg₁.2 hpos)
        have hprev_eq :
            (⟨j₁.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) j₁.2⟩ : Fin n) =
              ⟨blockStart n (blockOf j₁) + (o₁ - 1), blockStart_add_lt _ (by omega)⟩ :=
          Fin.ext (by dsimp; omega)
        rw [hprev_eq, hinv.arr_block_some (blockOf j₁) (o₁ - 1) (by omega)] at hprev_some
        omega
      have ho₂_eq_fill : o₂ = s.fill (blockOf j₂) := by
        have hj₂_eq : j₂ = ⟨blockStart n (blockOf j₂) + o₂, blockStart_add_lt _ ho₂_lt⟩ :=
          Fin.ext ho₂_eq.symm
        have hnone₂ : ¬(s.arr j₂).isSome := (hA_isNone j₂).mp hg₂.1
        rw [hj₂_eq, hinv.arr_block_some (blockOf j₂) o₂ ho₂_lt] at hnone₂
        have hge : s.fill (blockOf j₂) ≤ o₂ := Nat.le_of_not_lt hnone₂
        by_contra hne
        have hgt : s.fill (blockOf j₂) < o₂ := lt_of_le_of_ne hge (Ne.symm hne)
        have hpos : 0 < j₂.1 := by omega
        have hprev_some := (hA_isSome _).mp (hg₂.2 hpos)
        have hprev_eq :
            (⟨j₂.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) j₂.2⟩ : Fin n) =
              ⟨blockStart n (blockOf j₂) + (o₂ - 1), blockStart_add_lt _ (by omega)⟩ :=
          Fin.ext (by dsimp; omega)
        rw [hprev_eq, hinv.arr_block_some (blockOf j₂) (o₂ - 1) (by omega)] at hprev_some
        omega
      apply Fin.ext
      rw [← ho₁_eq, ← ho₂_eq, ho₁_eq_fill, ho₂_eq_fill, hbeq]
    have hcard_le : gapCount (fillMostBlocksArray n x) ≤ fmbN2 n := by
      rw [gapCount_eq_card_gapStart]
      calc
        (Finset.univ.filter (IsGapStart (fillMostBlocksArray n x))).card
          = ((Finset.univ.filter (IsGapStart (fillMostBlocksArray n x))).image blockOf).card :=
              (Finset.card_image_of_injOn hinj).symm
        _ ≤ (Finset.univ : Finset (Fin (fmbN2 n))).card := Finset.card_le_univ _
        _ = fmbN2 n := by simp
    have hsqrt : (Nat.sqrt n : ℝ) ≤ Real.sqrt n := by
      rw [Real.le_sqrt (by positivity) (by positivity), sq]
      exact_mod_cast Nat.sqrt_le n
    have hcast : (gapCount (fillMostBlocksArray n x) : ℝ) ≤ (fmbN2 n : ℝ) := by
      exact_mod_cast hcard_le
    rw [fmbN2_eq_two_mul_fmbN1, fmbN1_eq_sqrt] at hcast
    push_cast at hcast
    linarith
  · have hn0 : n = 0 := Nat.eq_zero_of_not_pos hn
    subst hn0
    simp

/-- Claim 4 (`main.tex:322-324`): at termination of `Fill-Most-Blocks`, the partial array cost
satisfies $c(A) \le 11 \sqrt{n}\,\mathrm{OPT}(X)$. -/
theorem fillMostBlocks_claim_cost {M : Type*} [MetricSpace M] (n : ℕ)
    (x : Fin (halfCeil n) → M) :
    partialCost (fillMostBlocksArray n x) ≤ 11 * Real.sqrt n * optSeq x := by
  classical
  let A := fillMostBlocksArray n x
  have hopt_nn : 0 ≤ optSeq x := optSeq_nonneg x
  by_cases hn4 : n < 4
  · -- For `n ≤ 3`, at most `n` adjacent pairs exist and each costs at most `optSeq x`
    by_cases hn0 : n = 0
    · subst hn0; simp
    · have hn_pos : 0 < n := Nat.pos_of_ne_zero hn0
      have hterm_le : ∀ i : Fin n,
          (if h : i.1 + 1 < n then
            match A i, A ⟨i.1 + 1, h⟩ with
            | some a, some b => dist a b
            | _, _ => 0
          else 0) ≤ optSeq x := by
        intro i
        split_ifs with h
        · rw [show A i = _ from fillMostBlocksArray_of_pos hn_pos x i,
              show A ⟨i.1 + 1, h⟩ = _ from fillMostBlocksArray_of_pos hn_pos x ⟨i.1 + 1, h⟩]
          cases (fmbRun n hn_pos (halfCeil n) (distMatrix x)).arr i with
          | none => exact hopt_nn
          | some idx₁ =>
            cases (fmbRun n hn_pos (halfCeil n) (distMatrix x)).arr ⟨i.1 + 1, h⟩ with
            | none => by_cases h1 : idx₁ < halfCeil n <;> simp [h1, hopt_nn]
            | some idx₂ =>
              by_cases h1 : idx₁ < halfCeil n <;> by_cases h2 : idx₂ < halfCeil n
              · simp only [h1, h2, ↓reduceDIte]; exact dist_le_optSeq x _ _
              · simp [h1, h2, hopt_nn]
              · simp [h1, h2, hopt_nn]
              · simp [h1, h2, hopt_nn]
        · exact hopt_nn
      have hsum : partialCost A ≤ (n : ℝ) * optSeq x := by
        rw [partialCost_eq_sum]
        calc
          _ ≤ ∑ _i : Fin n, optSeq x := Finset.sum_le_sum fun i _ ↦ hterm_le i
          _ = (n : ℝ) * optSeq x := by simp [Finset.sum_const, nsmul_eq_mul]
      have hsq : (n : ℝ) ≤ 11 * Real.sqrt n := by
        have h1 : (1 : ℝ) ≤ Real.sqrt n := by
          rw [Real.le_sqrt (by norm_num) (by positivity)]
          have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_pos
          linarith
        have h3 : (n : ℝ) ≤ 3 := by exact_mod_cast Nat.le_of_lt_succ hn4
        linarith
      nlinarith
  · have hn_ge4 : 4 ≤ n := Nat.le_of_not_lt hn4
    have hn_pos : 0 < n := by omega
    have hN1_ge2 : 2 ≤ fmbN1 n := Nat.le_sqrt.mpr (by omega)
    have hN1_pos : (0 : ℝ) < (fmbN1 n : ℝ) := by positivity
    set s := fmbRun n hn_pos (halfCeil n) (distMatrix x)
    have hinv : FMBInv hn_pos x (halfCeil n) le_rfl s :=
      fmbRun_inv hn_pos x (halfCeil n) le_rfl le_rfl
    let term : Fin n → ℝ := fun i ↦
      if h : i.1 + 1 < n then
        match A i, A ⟨i.1 + 1, h⟩ with
        | some a, some b => dist a b
        | _, _ => 0
      else 0
    have hA_eq : ∀ j : Fin n, A j = match s.arr j with
        | none => none
        | some idx => if h : idx < halfCeil n then some (x ⟨idx, h⟩) else none :=
      fun j ↦ fillMostBlocksArray_of_pos hn_pos x j
    have hterm_nn : ∀ i : Fin n, 0 ≤ term i := by
      intro i; dsimp only [term]
      split_ifs
      · cases A i <;> cases A ⟨i.1 + 1, _⟩ <;> simp [dist_nonneg]
      · exact le_rfl
    have hterm_le_opt : ∀ i : Fin n, term i ≤ optSeq x := by
      intro i; dsimp only [term]
      split_ifs with h
      · rw [hA_eq i, hA_eq ⟨i.1 + 1, h⟩]
        cases s.arr i with
        | none => exact hopt_nn
        | some idx₁ =>
          cases s.arr ⟨i.1 + 1, h⟩ with
          | none =>
            by_cases h1 : idx₁ < halfCeil n <;> simp [h1, hopt_nn]
          | some idx₂ =>
            by_cases h1 : idx₁ < halfCeil n <;> by_cases h2 : idx₂ < halfCeil n
            · simp only [h1, h2, ↓reduceDIte]; exact dist_le_optSeq x _ _
            · simp [h1, h2, hopt_nn]
            · simp [h1, h2, hopt_nn]
            · simp [h1, h2, hopt_nn]
      · exact hopt_nn
    -- Partition occupied adjacent indices `i` into Boundary, SameEpoch, CrossEpoch
    let blockOf : Fin n → Fin (fmbN2 n) := fun j ↦ (exists_block_coord hn_pos j).choose
    have hblockOf_spec : ∀ j : Fin n,
        ∃ off < blockLen n (blockOf j), blockStart n (blockOf j) + off = j.1 :=
      fun j ↦ (exists_block_coord hn_pos j).choose_spec
    let Active : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦
      ∃ h : i.1 + 1 < n, (s.arr i).isSome ∧ (s.arr ⟨i.1 + 1, h⟩).isSome
    have hcost_active : partialCost A = ∑ i ∈ Active, term i := by
      rw [partialCost_eq_sum]
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ ?_
      dsimp only [term]
      split_ifs with h
      · have hnot : ¬((s.arr i).isSome ∧ (s.arr ⟨i.1 + 1, h⟩).isSome) :=
          fun hp ↦ hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h, hp⟩)
        rw [hA_eq i, hA_eq ⟨i.1 + 1, h⟩]
        cases h1 : s.arr i <;> cases h2 : s.arr ⟨i.1 + 1, h⟩
        · simp
        · simp
        · rename_i idx₁; by_cases hlt₁ : idx₁ < halfCeil n <;> simp [hlt₁]
        · exact absurd ⟨by simp [h1], by simp [h2]⟩ hnot
      · rfl
    let S_bdry : Finset (Fin n) := Active.filter fun i ↦ i.1 + 1 = blockEnd n (blockOf i)
    let S_same : Finset (Fin n) := Active.filter fun i ↦
      i.1 + 1 ≠ blockEnd n (blockOf i) ∧
        ∀ h : i.1 + 1 < n, s.cellEpoch i = s.cellEpoch ⟨i.1 + 1, h⟩
    let S_cross : Finset (Fin n) := Active.filter fun i ↦
      i.1 + 1 ≠ blockEnd n (blockOf i) ∧
        ∃ h : i.1 + 1 < n, s.cellEpoch i ≠ s.cellEpoch ⟨i.1 + 1, h⟩
    have hActive_sub : Active ⊆ S_bdry ∪ (S_same ∪ S_cross) := by
      intro i hi
      by_cases hb : i.1 + 1 = blockEnd n (blockOf i)
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hi, hb⟩)
      · obtain ⟨hlt, _, _⟩ := (Finset.mem_filter.mp hi).2
        by_cases he : s.cellEpoch i = s.cellEpoch ⟨i.1 + 1, hlt⟩
        · exact Finset.mem_union_right _ (Finset.mem_union_left _
            (Finset.mem_filter.mpr ⟨hi, hb, fun _ ↦ he⟩))
        · exact Finset.mem_union_right _ (Finset.mem_union_right _
            (Finset.mem_filter.mpr ⟨hi, hb, hlt, he⟩))
    have hsum_union_le : ∀ s₁ s₂ : Finset (Fin n),
        ∑ i ∈ s₁ ∪ s₂, term i ≤ (∑ i ∈ s₁, term i) + ∑ i ∈ s₂, term i := by
      intro s₁ s₂
      have h1 := Finset.sum_union_inter (s₁ := s₁) (s₂ := s₂) (f := term)
      have hnn : 0 ≤ ∑ i ∈ s₁ ∩ s₂, term i := Finset.sum_nonneg fun i _ ↦ hterm_nn i
      linarith
    have hsplit_sum :
        partialCost A ≤
          (∑ i ∈ S_bdry, term i) + (∑ i ∈ S_same, term i) + ∑ i ∈ S_cross, term i := by
      rw [hcost_active]
      have h1 := Finset.sum_le_sum_of_subset_of_nonneg hActive_sub fun i _ _ ↦ hterm_nn i
      have h2 := hsum_union_le S_bdry (S_same ∪ S_cross)
      have h3 := hsum_union_le S_same S_cross
      linarith
    -- Term 1: Boundary pairs inject into `FullBlocks`
    let FullBlocks : Finset (Fin (fmbN2 n)) :=
      Finset.univ.filter fun b ↦ s.fill b = blockLen n b
    let NonEmptyBlocks : Finset (Fin (fmbN2 n)) :=
      Finset.univ.filter fun b ↦ 0 < s.fill b
    have hbdry_sum : ∑ i ∈ S_bdry, term i ≤ (FullBlocks.card : ℝ) * optSeq x := by
      have hinj : Set.InjOn blockOf ↑S_bdry := by
        intro i₁ hi₁ i₂ hi₂ hbeq
        have hb₁ := (Finset.mem_filter.mp hi₁).2
        have hb₂ := (Finset.mem_filter.mp hi₂).2
        rw [hbeq] at hb₁
        apply Fin.ext
        omega
      have himg : S_bdry.image blockOf ⊆ FullBlocks := by
        intro b hb
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hb
        have hact := (Finset.mem_filter.mp hi).1
        have hbd := (Finset.mem_filter.mp hi).2
        obtain ⟨_, hisome, _⟩ := (Finset.mem_filter.mp hact).2
        obtain ⟨off, hoff_lt, hoff_eq⟩ := hblockOf_spec i
        have hi_eq : i = ⟨blockStart n (blockOf i) + off, blockStart_add_lt _ hoff_lt⟩ :=
          Fin.ext hoff_eq.symm
        rw [hi_eq, hinv.arr_block_some (blockOf i) off hoff_lt] at hisome
        have hfull : s.fill (blockOf i) = blockLen n (blockOf i) := by
          have := hinv.fill_le (blockOf i)
          rw [blockEnd_eq_add_blockLen] at hbd
          omega
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfull⟩
      have hcard : S_bdry.card ≤ FullBlocks.card := by
        rw [← Finset.card_image_of_injOn hinj]
        exact Finset.card_le_card himg
      calc
        ∑ i ∈ S_bdry, term i ≤ ∑ _i ∈ S_bdry, optSeq x :=
          Finset.sum_le_sum fun i _ ↦ hterm_le_opt i
        _ = (S_bdry.card : ℝ) * optSeq x := by simp [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (FullBlocks.card : ℝ) * optSeq x :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hopt_nn
    -- Term 2: Same-epoch pairs have card `≤ halfCeil n - 1` and each costs `≤ 8 * optSeq x / N₁`
    have hsame_sum : ∑ i ∈ S_same, term i ≤ 4 * (n : ℝ) / (fmbN1 n : ℝ) * optSeq x := by
      have hterm_same : ∀ i ∈ S_same, term i ≤ 8 * optSeq x / (fmbN1 n : ℝ) := by
        intro i hi
        have hact := (Finset.mem_filter.mp hi).1
        have hnbd := (Finset.mem_filter.mp hi).2.1
        have heq := (Finset.mem_filter.mp hi).2.2
        obtain ⟨hlt, hsome1, hsome2⟩ := (Finset.mem_filter.mp hact).2
        obtain ⟨off, hoff_lt, hoff_eq⟩ := hblockOf_spec i
        have hoff1_lt : off + 1 < blockLen n (blockOf i) := by
          rw [blockEnd_eq_add_blockLen] at hnbd; omega
        have hj1 : i = ⟨blockStart n (blockOf i) + off, blockStart_add_lt _ hoff_lt⟩ :=
          Fin.ext hoff_eq.symm
        have hj2 : (⟨i.1 + 1, hlt⟩ : Fin n) =
            ⟨blockStart n (blockOf i) + (off + 1), blockStart_add_lt _ hoff1_lt⟩ :=
          Fin.ext (by dsimp; omega)
        have hoff1_fill : off + 1 < s.fill (blockOf i) := by
          rw [hj2, hinv.arr_block_some (blockOf i) (off + 1) hoff1_lt] at hsome2
          exact hsome2
        dsimp only [term]
        rw [dite_eq_left_of_eq_true (eq_true hlt), hA_eq i, hA_eq ⟨i.1 + 1, hlt⟩]
        cases h1 : s.arr i with
        | none => simp [h1] at hsome1
        | some i₁ =>
          cases h2 : s.arr ⟨i.1 + 1, hlt⟩ with
          | none => simp [h2] at hsome2
          | some i₂ =>
            have hi₁ : i₁ < halfCeil n := hinv.arr_lt i i₁ h1
            have hi₂ : i₂ < halfCeil n := hinv.arr_lt ⟨i.1 + 1, hlt⟩ i₂ h2
            simp only [hi₁, hi₂, ↓reduceDIte]
            have hepoch_eq :
                s.cellEpoch ⟨blockStart n (blockOf i) + off, blockStart_add_lt _ hoff_lt⟩ =
                  s.cellEpoch ⟨blockStart n (blockOf i) + (off + 1),
                    blockStart_add_lt _ hoff1_lt⟩ := by
              rw [← hj1, ← hj2]
              exact heq hlt
            rw [hj1] at h1
            rw [hj2] at h2
            exact hinv.adj_same_epoch (blockOf i) off hoff1_fill hepoch_eq i₁ i₂ h1 h2
      have hcard_same : S_same.card ≤ halfCeil n - 1 := by
        let Occ : Finset (Fin n) := Finset.univ.filter fun j : Fin n ↦ (s.arr j).isSome
        have hOcc_card : Occ.card = halfCeil n := by
          have : ∀ j : Fin n, (s.arr j).isSome ↔ (A j).isSome := by
            intro j; rw [hA_eq j]
            cases h : s.arr j with
            | none => simp
            | some idx =>
              have hlt : idx < halfCeil n := hinv.arr_lt j idx h
              simp [hlt]
          have heq : Occ = Finset.univ.filter fun j : Fin n ↦ (A j).isSome := by
            ext j; simp [Occ, this j]
          rw [heq, ← occupiedCount_eq_card_isSome]
          exact fillMostBlocksArray_occupiedCount n x
        by_cases hSne : S_same.Nonempty
        · have hOcc_ne : Occ.Nonempty := by
            obtain ⟨i, hi⟩ := hSne
            have hact := (Finset.mem_filter.mp hi).1
            exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, (Finset.mem_filter.mp hact).2.2.1⟩⟩
          let j₀ := Occ.min' hOcc_ne
          have hj₀_mem : j₀ ∈ Occ := Finset.min'_mem Occ hOcc_ne
          let nextFin : Fin n → Fin n := fun i ↦
            if h : i.1 + 1 < n then ⟨i.1 + 1, h⟩ else i
          have hnext_inj : Set.InjOn nextFin ↑S_same := by
            intro i₁ hi₁ i₂ hi₂ heq
            have h1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hi₁).1).2.1
            have h2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hi₂).1).2.1
            simp only [nextFin, h1, h2, ↓reduceDIte] at heq
            exact Fin.ext (by have := congrArg Fin.val heq; dsimp at this; omega)
          have hnext_sub : S_same.image nextFin ⊆ Occ.erase j₀ := by
            intro j hj
            obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
            obtain ⟨hlt, hsome1, hsome2⟩ :=
              (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).2
            simp only [nextFin, hlt, ↓reduceDIte, Finset.mem_erase]
            have hi_occ : i ∈ Occ := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hsome1⟩
            have hj₀_le : j₀ ≤ i := Finset.min'_le Occ i hi_occ
            have hne : (⟨i.1 + 1, hlt⟩ : Fin n) ≠ j₀ := by
              intro heq
              have hv : i.1 + 1 = j₀.1 := congrArg Fin.val heq
              have hle : j₀.1 ≤ i.1 := hj₀_le
              omega
            exact ⟨hne, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsome2⟩⟩
          calc
            S_same.card = (S_same.image nextFin).card := (Finset.card_image_of_injOn hnext_inj).symm
            _ ≤ (Occ.erase j₀).card := Finset.card_le_card hnext_sub
            _ = Occ.card - 1 := Finset.card_erase_of_mem hj₀_mem
            _ = halfCeil n - 1 := by rw [hOcc_card]
        · rw [Finset.not_nonempty_iff_eq_empty.mp hSne]; simp
      have hhalf_le : ((halfCeil n - 1 : ℕ) : ℝ) ≤ (n : ℝ) / 2 := by
        have hnat : 2 * (halfCeil n - 1) ≤ n := two_mul_halfCeil_sub_one_le n
        have hreal : (2 : ℝ) * ((halfCeil n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hnat
        linarith
      calc
        ∑ i ∈ S_same, term i ≤ ∑ _i ∈ S_same, (8 * optSeq x / (fmbN1 n : ℝ)) :=
          Finset.sum_le_sum hterm_same
        _ = (S_same.card : ℝ) * (8 * optSeq x / (fmbN1 n : ℝ)) := by
          simp [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ((halfCeil n - 1 : ℕ) : ℝ) * (8 * optSeq x / (fmbN1 n : ℝ)) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_same) (by positivity)
        _ ≤ ((n : ℝ) / 2) * (8 * optSeq x / (fmbN1 n : ℝ)) :=
          mul_le_mul_of_nonneg_right hhalf_le (by positivity)
        _ = 4 * (n : ℝ) / (fmbN1 n : ℝ) * optSeq x := by ring
    -- Term 3: Cross-epoch pairs contribute at most `3 * optSeq x` per non-empty block
    have hcross_sum : ∑ i ∈ S_cross, term i ≤ 3 * (NonEmptyBlocks.card : ℝ) * optSeq x := by
      -- Group `S_cross` by `blockOf i`
      have hsub_ne : ∀ i ∈ S_cross, blockOf i ∈ NonEmptyBlocks := by
        intro i hi
        have hact := (Finset.mem_filter.mp hi).1
        obtain ⟨_, hsome1, _⟩ := (Finset.mem_filter.mp hact).2
        obtain ⟨off, hoff_lt, hoff_eq⟩ := hblockOf_spec i
        have hi_eq : i = ⟨blockStart n (blockOf i) + off, blockStart_add_lt _ hoff_lt⟩ :=
          Fin.ext hoff_eq.symm
        rw [hi_eq, hinv.arr_block_some (blockOf i) off hoff_lt] at hsome1
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
      have hfiber :
          ∑ i ∈ S_cross, term i =
            ∑ b ∈ NonEmptyBlocks, ∑ i ∈ S_cross.filter (fun i ↦ blockOf i = b), term i := by
        rw [← Finset.sum_fiberwise_of_maps_to hsub_ne]
      rw [hfiber]
      have hper_block : ∀ b ∈ NonEmptyBlocks,
          ∑ i ∈ S_cross.filter (fun i ↦ blockOf i = b), term i ≤ 3 * optSeq x := by
        intro b _
        let Sb := S_cross.filter (fun i ↦ blockOf i = b)
        let ep : Fin n → ℕ := fun i ↦
          if h : i.1 + 1 < n then s.cellEpoch ⟨i.1 + 1, h⟩ else 0
        have hep_lt_gt : ∀ i ∈ Sb,
            ∃ h : i.1 + 1 < n, s.cellEpoch i < s.cellEpoch ⟨i.1 + 1, h⟩ := by
          intro i hi
          have hic := (Finset.mem_filter.mp hi).1
          have hact := (Finset.mem_filter.mp hic).1
          have hnbd := (Finset.mem_filter.mp hic).2.1
          obtain ⟨hlt, _, hsome2⟩ := (Finset.mem_filter.mp hact).2
          obtain ⟨hlt', hne⟩ := (Finset.mem_filter.mp hic).2.2
          obtain ⟨off, hoff_lt, hoff_eq⟩ := hblockOf_spec i
          have hoff1_lt : off + 1 < blockLen n (blockOf i) := by
            rw [blockEnd_eq_add_blockLen] at hnbd; omega
          have hj1 : i = ⟨blockStart n (blockOf i) + off, blockStart_add_lt _ hoff_lt⟩ :=
            Fin.ext hoff_eq.symm
          have hj2 : (⟨i.1 + 1, hlt⟩ : Fin n) =
              ⟨blockStart n (blockOf i) + (off + 1), blockStart_add_lt _ hoff1_lt⟩ :=
            Fin.ext (by dsimp; omega)
          have hoff1_fill : off + 1 < s.fill (blockOf i) := by
            rw [hj2, hinv.arr_block_some (blockOf i) (off + 1) hoff1_lt] at hsome2
            exact hsome2
          have hle := hinv.adj_mono (blockOf i) off hoff1_fill
          rw [← hj1, ← hj2] at hle
          exact ⟨hlt, lt_of_le_of_ne hle hne⟩
        have hep_inj : Set.InjOn ep ↑Sb := by
          intro i₁ hi₁ i₂ hi₂ heq
          by_contra hne_i
          have hlt_case : ∀ a b_idx : Fin n, a ∈ Sb → b_idx ∈ Sb → a.1 < b_idx.1 →
              ep a < ep b_idx := by
            intro a c_idx ha hc hlt_ac
            have hba : blockOf a = b := (Finset.mem_filter.mp ha).2
            have hbc : blockOf c_idx = b := (Finset.mem_filter.mp hc).2
            obtain ⟨ha_lt, _⟩ := hep_lt_gt a ha
            obtain ⟨hc_lt, hc_strict⟩ := hep_lt_gt c_idx hc
            obtain ⟨oa, hoa_lt, hoa_eq⟩ := hblockOf_spec a
            obtain ⟨oc, hoc_lt, hoc_eq⟩ := hblockOf_spec c_idx
            rw [hba] at hoa_lt hoa_eq
            rw [hbc] at hoc_lt hoc_eq
            have hoa1_le_oc : oa + 1 ≤ oc := by omega
            have hoc_fill : oc < s.fill b := by
              have hact := (Finset.mem_filter.mp (Finset.mem_filter.mp hc).1).1
              have hsome := (Finset.mem_filter.mp hact).2.2.1
              have hc_eq : c_idx = ⟨blockStart n b + oc, blockStart_add_lt b hoc_lt⟩ :=
                Fin.ext hoc_eq.symm
              rw [hc_eq, hinv.arr_block_some b oc hoc_lt] at hsome
              exact hsome
            -- By induction on `oc - (oa + 1)`, `cellEpoch (b, oa + 1) ≤ cellEpoch (b, oc)`
            have hmono_chain : ∀ d (hd : oa + 1 + d < s.fill b),
                s.cellEpoch ⟨blockStart n b + (oa + 1),
                  blockStart_add_lt b (by have := hinv.fill_le b; omega)⟩ ≤
                s.cellEpoch ⟨blockStart n b + (oa + 1 + d),
                  blockStart_add_lt b (by have := hinv.fill_le b; omega)⟩ := by
              intro d
              induction d with
              | zero => intro _; exact le_rfl
              | succ r ihr =>
                intro hr
                exact le_trans (ihr (by omega)) (hinv.adj_mono b (oa + 1 + r) hr)
            have hle_mid := hmono_chain (oc - (oa + 1)) (by omega)
            have ha1_eq : (⟨a.1 + 1, ha_lt⟩ : Fin n) =
                ⟨blockStart n b + (oa + 1),
                  blockStart_add_lt b (by have := hinv.fill_le b; omega)⟩ :=
              Fin.ext (by dsimp; omega)
            have hc_eq : c_idx =
                ⟨blockStart n b + (oa + 1 + (oc - (oa + 1))),
                  blockStart_add_lt b (by have := hinv.fill_le b; omega)⟩ :=
              Fin.ext (by dsimp; omega)
            rw [← ha1_eq, ← hc_eq] at hle_mid
            simp only [ep, ha_lt, hc_lt, ↓reduceDIte]
            omega
          rcases lt_or_gt_of_ne (fun h ↦ hne_i (Fin.ext h)) with hlt | hgt
          · exact ne_of_lt (hlt_case i₁ i₂ hi₁ hi₂ hlt) heq
          · exact ne_of_gt (hlt_case i₂ i₁ hi₂ hi₁ hgt) heq
        -- Split `Sb` into `ep i < s.resetCount` and `ep i = s.resetCount`
        let Sb_lt := Sb.filter fun i ↦ ep i < s.resetCount
        let Sb_eq := Sb.filter fun i ↦ ep i = s.resetCount
        have hSb_sub : Sb ⊆ Sb_lt ∪ Sb_eq := by
          intro i hi
          obtain ⟨hlt, _⟩ := hep_lt_gt i hi
          have hsome2 :=
            (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).1).2.2.2
          have hle := hinv.cellEpoch_le ⟨i.1 + 1, hlt⟩ hsome2
          have hep_le : ep i ≤ s.resetCount := by simp only [ep, hlt, ↓reduceDIte]; exact hle
          by_cases he : ep i = s.resetCount
          · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hi, he⟩)
          · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hi, lt_of_le_of_ne hep_le he⟩)
        have hSb_eq_card : Sb_eq.card ≤ 1 := by
          rw [Finset.card_le_one]
          intro a ha b_idx hb
          exact hep_inj (Finset.mem_filter.mp ha).1 (Finset.mem_filter.mp hb).1
            ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm)
        have hSb_eq_sum : ∑ i ∈ Sb_eq, term i ≤ optSeq x := by
          calc
            ∑ i ∈ Sb_eq, term i ≤ ∑ _i ∈ Sb_eq, optSeq x :=
              Finset.sum_le_sum fun i _ ↦ hterm_le_opt i
            _ = (Sb_eq.card : ℝ) * optSeq x := by simp [Finset.sum_const, nsmul_eq_mul]
            _ ≤ 1 * optSeq x :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast hSb_eq_card) hopt_nn
            _ = optSeq x := one_mul _
        have hSb_lt_sum : ∑ i ∈ Sb_lt, term i ≤ 2 * optSeq x := by
          by_cases hR0 : s.resetCount = 0
          · have hempty : Sb_lt = ∅ := by
              rw [Finset.eq_empty_iff_forall_notMem]
              intro i hi; have := (Finset.mem_filter.mp hi).2; omega
            rw [hempty, Finset.sum_empty]; linarith
          · have hRpos : 0 < s.resetCount := Nat.pos_of_ne_zero hR0
            let val : ℕ → ℝ := fun k ↦
              if hk : k < s.resetHistory.length then (s.resetHistory[k]'hk).2 else 0
            have hval_nn : ∀ k, 0 ≤ val k := by
              intro k; dsimp only [val]
              split_ifs with hk
              · rw [(hinv.resetHistory_spec k hk).2]; exact mstWeight_nonneg _
              · exact le_rfl
            have hterm_le_val : ∀ i ∈ Sb_lt, term i ≤ val (ep i) := by
              intro i hi
              have hisb := (Finset.mem_filter.mp hi).1
              have hilt := (Finset.mem_filter.mp hi).2
              obtain ⟨hlt, hstrict⟩ := hep_lt_gt i hisb
              have hk : ep i < s.resetHistory.length := by rw [hinv.resetHistory_len]; exact hilt
              dsimp only [term, val]
              rw [dite_eq_left_of_eq_true (eq_true hlt), dite_eq_left_of_eq_true (eq_true hk),
                  hA_eq i, hA_eq ⟨i.1 + 1, hlt⟩]
              have hsome :=
                (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hisb).1).1).2
              cases h1 : s.arr i with
              | none => simp [h1] at hsome
              | some i₁ =>
                cases h2 : s.arr ⟨i.1 + 1, hlt⟩ with
                | none => simp [h2] at hsome
                | some i₂ =>
                  have hi₁_lt : i₁ < halfCeil n := hinv.arr_lt i i₁ h1
                  have hi₂_lt : i₂ < halfCeil n := hinv.arr_lt ⟨i.1 + 1, hlt⟩ i₂ h2
                  simp only [hi₁_lt, hi₂_lt, ↓reduceDIte]
                  rw [(hinv.resetHistory_spec (ep i) hk).2]
                  have hep_eq : ep i = s.cellEpoch ⟨i.1 + 1, hlt⟩ := by
                    simp only [ep, hlt, ↓reduceDIte]
                  have hi₁_le := hinv.epoch_arrival_le i i₁ h1 (ep i) hk (by omega)
                  have hi₂_le := hinv.epoch_arrival_le ⟨i.1 + 1, hlt⟩ i₂ h2 (ep i) hk (by omega)
                  refine dist_le_mstWeight ?_ ?_
                  · exact mem_sliceImage.mpr ⟨⟨i₁, hi₁_lt⟩, Nat.zero_le _,
                      Nat.lt_succ_of_le hi₁_le, rfl⟩
                  · exact mem_sliceImage.mpr ⟨⟨i₂, hi₂_lt⟩, Nat.zero_le _,
                      Nat.lt_succ_of_le hi₂_le, rfl⟩
            have hep_sub : Sb_lt.image ep ⊆ Finset.range s.resetCount := by
              intro k hk
              obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hk
              exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
            have hinj_lt : Set.InjOn ep ↑Sb_lt :=
              hep_inj.mono (Finset.filter_subset _ _)
            have hgeo : ∑ k ∈ Finset.range s.resetCount, val k ≤ 2 * optSeq x := by
              have hlen : s.resetHistory.length = s.resetCount := hinv.resetHistory_len
              let L : List ℝ := s.resetHistory.map Prod.snd
              have hL_len : L.length = s.resetCount := by simp [L, hlen]
              have hL_nn : ∀ k (hk : k < L.length), 0 ≤ L[k] := by
                intro k hk
                have hk' : k < s.resetHistory.length := by simpa [L] using hk
                simpa [L, List.getElem_map] using
                  (by rw [(hinv.resetHistory_spec k hk').2]; exact mstWeight_nonneg _ :
                    0 ≤ (s.resetHistory[k]'hk').2)
              have hL_dbl : ∀ k (hk : k + 1 < L.length), 2 * L[k] ≤ L[k + 1] := by
                intro k hk
                have hk' : k + 1 < s.resetHistory.length := by simpa [L] using hk
                simpa [L, List.getElem_map] using hinv.resetHistory_doubling k hk'
              have hbound := doubling_sum_le_two_mul_last L hL_nn hL_dbl
                (s.resetCount - 1) (by omega)
              have hsum_eq :
                  ∑ k ∈ Finset.range s.resetCount, val k =
                    ∑ i : Fin (s.resetCount - 1 + 1),
                      L[i.1]'(Nat.lt_of_lt_of_le i.2 (by omega)) := by
                rw [Finset.sum_range]
                have hrc : s.resetCount - 1 + 1 = s.resetCount := Nat.sub_add_cancel hRpos
                refine Finset.sum_equiv (finCongr hrc.symm) (by simp) fun i _ ↦ ?_
                have hi_len : i.1 < s.resetHistory.length := by omega
                simp [val, hi_len, L, List.getElem_map]
              rw [hsum_eq]
              have hlast_le : L[s.resetCount - 1]'(by omega) ≤ optSeq x := by
                have hk' : s.resetCount - 1 < s.resetHistory.length := by omega
                have heqL :
                    L[s.resetCount - 1]'(by omega) = (s.resetHistory[s.resetCount - 1]'hk').2 := by
                  simp [L, List.getElem_map]
                rw [heqL, (hinv.resetHistory_spec _ hk').2, optSeq_eq_optSet_image]
                exact le_trans (mstWeight_le_optSet _)
                  (optSet_mono (sliceImage_subset_image_univ x _ _))
              linarith
            calc
              ∑ i ∈ Sb_lt, term i ≤ ∑ i ∈ Sb_lt, val (ep i) := Finset.sum_le_sum hterm_le_val
              _ = ∑ k ∈ Sb_lt.image ep, val k :=
                    (Finset.sum_image (fun a ha b hb h ↦ hinj_lt ha hb h)).symm
              _ ≤ ∑ k ∈ Finset.range s.resetCount, val k :=
                    Finset.sum_le_sum_of_subset_of_nonneg hep_sub fun k _ _ ↦ hval_nn k
              _ ≤ 2 * optSeq x := hgeo
        have h1 := Finset.sum_le_sum_of_subset_of_nonneg hSb_sub fun i _ _ ↦ hterm_nn i
        have h2 := hsum_union_le Sb_lt Sb_eq
        linarith
      calc
        ∑ b ∈ NonEmptyBlocks, ∑ i ∈ S_cross.filter (fun i ↦ blockOf i = b), term i
          ≤ ∑ _b ∈ NonEmptyBlocks, (3 * optSeq x) := Finset.sum_le_sum hper_block
        _ = 3 * (NonEmptyBlocks.card : ℝ) * optSeq x := by
          simp [Finset.sum_const, nsmul_eq_mul]; ring
    -- Combine Terms 1 + 2 + 3 via the full-block dichotomy (`F ≤ N₁` vs `F ≥ N₁ + 1`)
    have hcoeff_le : FullBlocks.card + 3 * NonEmptyBlocks.card ≤ 7 * fmbN1 n := by
      by_cases hF : FullBlocks.card ≤ fmbN1 n
      · have hNE : NonEmptyBlocks.card ≤ 2 * fmbN1 n := by
          have := Finset.card_le_univ NonEmptyBlocks
          rw [Fintype.card_fin] at this
          exact this
        omega
      · have hFge : fmbN1 n + 1 ≤ FullBlocks.card := by omega
        obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq hFge
        have hS_len : halfCeil n ≤ ∑ b ∈ S, blockLen n b :=
          sum_blockLen_ge_halfCeil hn_ge4 S (le_of_eq hScard.symm)
        have hS_fill : ∑ b ∈ S, blockLen n b = ∑ b ∈ S, s.fill b := by
          refine Finset.sum_congr rfl fun b hb ↦ ?_
          exact ((Finset.mem_filter.mp (hSsub hb)).2).symm
        have hcompl_zero : ∑ b ∈ Finset.univ \ S, s.fill b = 0 := by
          have htot := Finset.sum_sdiff (Finset.subset_univ S) (f := s.fill)
          rw [hinv.sum_fill] at htot
          omega
        have hall_in_S : ∀ b : Fin (fmbN2 n), 0 < s.fill b → b ∈ S := by
          intro b hb
          by_contra hnot
          have hmem : b ∈ Finset.univ \ S := Finset.mem_sdiff.mpr ⟨Finset.mem_univ b, hnot⟩
          have hle : s.fill b ≤ ∑ b' ∈ Finset.univ \ S, s.fill b' :=
            Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hmem
          omega
        have hNE_sub : NonEmptyBlocks ⊆ S := by
          intro b hb; exact hall_in_S b (Finset.mem_filter.mp hb).2
        have hF_sub : FullBlocks ⊆ S := by
          intro b hb
          have hbl : 0 < blockLen n b := by
            have hq : 1 ≤ n / fmbN2 n := by
              refine Nat.div_pos ?_ (fmbN2_pos hn_pos)
              have hsq : fmbN1 n * fmbN1 n ≤ n := by rw [fmbN1_eq_sqrt]; exact Nat.sqrt_le n
              rw [fmbN2_eq_two_mul_fmbN1]
              have h2 : 2 ≤ fmbN1 n := by
                rw [fmbN1_eq_sqrt]; exact Nat.le_sqrt.mpr (by omega)
              nlinarith
            have := div_le_blockLen n b
            omega
          have hpos : 0 < s.fill b := by rw [(Finset.mem_filter.mp hb).2]; exact hbl
          exact hall_in_S b hpos
        have hNE_le : NonEmptyBlocks.card ≤ fmbN1 n + 1 := by
          rw [← hScard]; exact Finset.card_le_card hNE_sub
        have hF_le : FullBlocks.card ≤ fmbN1 n + 1 := by
          rw [← hScard]; exact Finset.card_le_card hF_sub
        omega
    have hcoeff_real :
        (FullBlocks.card : ℝ) + 3 * (NonEmptyBlocks.card : ℝ) ≤ 7 * (fmbN1 n : ℝ) := by
      exact_mod_cast hcoeff_le
    have h7 := seven_sqrt_add_four_div_le hn_ge4
    nlinarith

/-- Lemma `half-alg` (`main.tex:253-257`): `Fill-Most-Blocks(n, A, X)` irrevocably places every
point of an online stream `X` of `⌈n/2⌉` points into distinct empty cells of a size-$n$ array `A`,
achieving $G(A) \le 2\sqrt n$ and $c(A) \le 11\sqrt n\,\mathrm{OPT}(X)$. -/
theorem fillMostBlocks_spec {M : Type*} [MetricSpace M] (n : ℕ)
    (x : Fin (halfCeil n) → M) :
    (∀ (hn : 0 < n),
      Function.Injective (fun k : Fin (halfCeil n) ↦
        fmbPlaceCell n hn k (prefixDistMatrix (distMatrix x) k)) ∧
      ∀ k : Fin (halfCeil n),
        fillMostBlocksArray n x (fmbPlaceCell n hn k (prefixDistMatrix (distMatrix x) k)) =
          some (x k)) ∧
    (gapCount (fillMostBlocksArray n x) : ℝ) ≤ 2 * Real.sqrt n ∧
    partialCost (fillMostBlocksArray n x) ≤ 11 * Real.sqrt n * optSeq x :=
  ⟨fun hn ↦ ⟨fillMostBlocks_claim_unassigned_block hn (distMatrix x)
      (isPseudoMetricMatrix_distMatrix x), fillMostBlocksArray_at_placeCell hn x⟩,
   fillMostBlocks_claim_gaps n x,
   fillMostBlocks_claim_cost n x⟩

end Papers.arxiv_2504_17716
