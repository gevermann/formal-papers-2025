module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Masoud Seddighin, Saeed Seddighin, "Quantum
   Pattern Matching with Wildcards", arXiv:2507.13885, https://arxiv.org/abs/2507.13885.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_13885.Subroutines
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Case 2 Quantum Subroutine for Pattern Matching with Wildcards

This module constructs the Case 2 subroutine (`caseTwoAlg`, `main.tex:243-272`) of
*Quantum Pattern Matching with Wildcards* (Masoud Seddighin, Saeed Seddighin, `arXiv:2507.13885`)
directly in `ValueAlg` (`Cslib.Quantum.runValue`):

- Uses `listFirstMarked2` on the reversed left prefix (`[0, m - d - 1]`, repaired left pivot) and
  right suffix (`[m - 1, n - d - 1]`) of `A`, and `listAllMarked2` on `B`, with `takeSmallest`
  clamping so query complexity remains bounded on all branches.
- Constructs the explicit Lemma 3 check set (`caseTwoCheckSet`, `verifyCheckSetAlg`) and searches
  `α ≤ i ≤ β - m + 1` via `searchSubroutine` to decide `HasWildcardMatch A B` with error `≤ δ` in
  `O(√(m · k) · (log(m / δ) + 2)²)` queries.
-/

public section

namespace Papers.arxiv_2507_13885

open Finset Real Cslib.Quantum Cslib Cslib.BitString

/-! ### Step 2b — Case 2 Algorithm (`main.tex:243-272`) -/

section CaseTwoSubroutine

variable {Alph : Type} [Fintype Alph] [DecidableEq Alph]

/-- Truncate a `Finset (Fin N)` to its `cap` smallest elements so downstream query budgets stay
unconditionally bounded even on failed listing branches. -/
def takeSmallest {N : ℕ} (S : Finset (Fin N)) (cap : ℕ) : Finset (Fin N) :=
  ((S.sort (· ≤ ·)).take cap).toFinset

theorem card_takeSmallest_le {N : ℕ} (S : Finset (Fin N)) (cap : ℕ) :
    (takeSmallest S cap).card ≤ cap := by
  unfold takeSmallest
  exact (List.toFinset_card_le _).trans (List.length_take_le _ _)

theorem takeSmallest_eq_self {N : ℕ} {S : Finset (Fin N)} {cap : ℕ} (h : S.card ≤ cap) :
    takeSmallest S cap = S := by
  unfold takeSmallest
  have hlen : (S.sort (· ≤ ·)).length = S.card := S.length_sort _
  rw [List.take_of_length_le (by omega)]
  ext x
  simp

/-- Construct the explicit classical check set `checkSet ⊆ Fin m` for Lemma 3 from candidate
shifted-matching index lists `LA ⊆ Fin (n - d)` and `LB ⊆ Fin (m - d)` at offset `i`. -/
def caseTwoCheckSet {n m d : ℕ} (hdm : d < m) (i : ℕ)
    (LA : Finset (Fin (n - d))) (LB : Finset (Fin (m - d))) : Finset (Fin m) :=
  let S1 : Finset (Fin m) := (univ : Finset (Fin d)).image fun j => ⟨j.1, by omega⟩
  let S2a : Finset (Fin m) := (LA.filter fun t => i ≤ t.1 ∧ t.1 - i < m - d).attach.image
    fun ⟨t, ht⟩ => ⟨t.1 - i, by have := (mem_filter.mp ht).2; omega⟩
  let S2b : Finset (Fin m) := (LA.filter fun t => i ≤ t.1 ∧ t.1 - i < m - d).attach.image
    fun ⟨t, ht⟩ => ⟨t.1 - i + d, by have := (mem_filter.mp ht).2; omega⟩
  let S3a : Finset (Fin m) := LB.image fun j => ⟨j.1, by omega⟩
  let S3b : Finset (Fin m) := LB.image fun j => ⟨j.1 + d, by omega⟩
  ((S1 ∪ S2a) ∪ S2b) ∪ (S3a ∪ S3b)

theorem card_caseTwoCheckSet_le {n m d : ℕ} (hdm : d < m) (i : ℕ)
    (LA : Finset (Fin (n - d))) (LB : Finset (Fin (m - d))) :
    (caseTwoCheckSet hdm i LA LB).card ≤ d + 2 * LA.card + 2 * LB.card := by
  unfold caseTwoCheckSet
  dsimp only
  have h1 : ((univ : Finset (Fin d)).image fun j : Fin d => (⟨j.1, by omega⟩ : Fin m)).card ≤ d :=
    card_image_le.trans (by simp)
  have h2a : ((LA.filter fun t => i ≤ t.1 ∧ t.1 - i < m - d).attach.image
      fun x => (⟨x.1.1 - i, by have := (mem_filter.mp x.2).2; omega⟩ : Fin m)).card ≤ LA.card :=
    card_image_le.trans (by rw [card_attach]; exact card_filter_le _ _)
  have h2b : ((LA.filter fun t => i ≤ t.1 ∧ t.1 - i < m - d).attach.image
      fun x => (⟨x.1.1 - i + d, by have := (mem_filter.mp x.2).2; omega⟩ : Fin m)).card ≤ LA.card :=
    card_image_le.trans (by rw [card_attach]; exact card_filter_le _ _)
  have h3a : (LB.image fun j : Fin (m - d) => (⟨j.1, by omega⟩ : Fin m)).card ≤ LB.card :=
    card_image_le
  have h3b : (LB.image fun j : Fin (m - d) => (⟨j.1 + d, by omega⟩ : Fin m)).card ≤ LB.card :=
    card_image_le
  refine (card_union_le _ _).trans ?_
  refine (Nat.add_le_add (card_union_le _ _) (card_union_le _ _)).trans ?_
  refine (Nat.add_le_add (Nat.add_le_add_right (card_union_le _ _) _) le_rfl).trans ?_
  omega

/-- Verify whether `A_{i+r}` matches `B_r` for every `r` in a finite check set `C ⊆ Fin m`:
returns `true` with probability `1` when all match, and `≤ δ` when any mismatches, in
`O(√|C| · log(1 / δ))` queries. -/
noncomputable def verifyCheckSetAlg {n m : ℕ} (hm : 0 < m) (i : ℕ) (hi : i + m ≤ n)
    (C : Finset (Fin m)) (δ : ℝ) :
    ValueAlg (Fin n ⊕ Fin m) (Option Alph) (alphBits Alph) (alphEnc Alph) Bool :=
  have : Nonempty (Fin n ⊕ Fin m) := ⟨Sum.inr ⟨0, hm⟩⟩
  let L := C.sort (· ≤ ·)
  if hL : 0 < L.length then
    let mRange := max 10 (4 * (Nat.sqrt L.length + 2))
    have hmRange : 0 < mRange := by unfold mRange; omega
    let hit := groverHitVal2 (enc := alphEnc Alph) hL hmRange
      (fun idx : Fin L.length => Sum.inl ⟨i + (L[idx.1]'idx.2).1, by omega⟩)
      (fun idx : Fin L.length => Sum.inr (L[idx.1]'idx.2))
      (fun _ d₁ d₂ => mismatchBool d₁ d₂)
    (repeatFind hit (·.isSome) (searchReps (2 * δ))).map Option.isNone
  else ValueAlg.pure true

theorem queries_verifyCheckSetAlg {n m : ℕ} (hm : 0 < m) (i : ℕ) (hi : i + m ≤ n)
    (C : Finset (Fin m)) (δ : ℝ) :
    (verifyCheckSetAlg (Alph := Alph) hm i hi C δ).queries ≤
      searchReps (2 * δ) * (4 * max 10 (4 * (Nat.sqrt C.card + 2))) := by
  have : Nonempty (Fin n ⊕ Fin m) := ⟨Sum.inr ⟨0, hm⟩⟩
  unfold verifyCheckSetAlg
  dsimp only
  split_ifs with hL
  · rw [ValueAlg.queries_map]
    refine (queries_repeatFind _ (fun o : Option (Fin (C.sort (· ≤ ·)).length) => o.isSome) _).trans
      ?_
    rw [queries_groverHitVal2, C.length_sort]
  · simp

theorem verifyCheckSetAlg_spec {n m : ℕ} (hm : 0 < m) (i : ℕ) (hi : i + m ≤ n)
    (C : Finset (Fin m)) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2)
    (A : Fin n → Option Alph) (B : Fin m → Option Alph) :
    ((∀ r ∈ C, charMatch (A ⟨i + r.1, by omega⟩) (B r)) →
      (verifyCheckSetAlg (Alph := Alph) hm i hi C δ).prob (inputTable A B) (· = true) = 1) ∧
    ((∃ r ∈ C, ¬ charMatch (A ⟨i + r.1, by omega⟩) (B r)) →
      (verifyCheckSetAlg (Alph := Alph) hm i hi C δ).prob (inputTable A B) (· = true) ≤ δ) := by
  have : Nonempty (Fin n ⊕ Fin m) := ⟨Sum.inr ⟨0, hm⟩⟩
  unfold verifyCheckSetAlg
  dsimp only
  set L := C.sort (· ≤ ·)
  split_ifs with hL
  · set mRange := max 10 (4 * (Nat.sqrt L.length + 2))
    have hmRange : 0 < mRange := by unfold mRange; omega
    let hit : ValueAlg (Fin n ⊕ Fin m) (Option Alph) (alphBits Alph) (alphEnc Alph)
        (Option (Fin L.length)) :=
      groverHitVal2 (enc := alphEnc Alph) hL hmRange
        (fun idx : Fin L.length => Sum.inl ⟨i + (L[idx.1]'idx.2).1, by omega⟩)
        (fun idx : Fin L.length => Sum.inr (L[idx.1]'idx.2))
        (fun _ d₁ d₂ => mismatchBool d₁ d₂)
    set w := weight (fun idx : Fin L.length =>
      mismatchBool (inputTable A B (Sum.inl ⟨i + (L[idx.1]'idx.2).1, by omega⟩))
        (inputTable A B (Sum.inr (L[idx.1]'idx.2))))
    have hprob_eq :
        ((repeatFind hit (·.isSome) (searchReps (2 * δ))).map Option.isNone).prob
          (inputTable A B) (· = true) =
        (1 - avgSinSq mRange (searchAngle L.length w)) ^ searchReps (2 * δ) := by
      rw [ValueAlg.prob_map]
      rw [ValueAlg.prob_congr (repeatFind hit (·.isSome) (searchReps (2 * δ))) (inputTable A B)
        (P := fun o => o.isNone = true) (Q := (· = none)) (fun o => by cases o <;> simp)]
      rw [prob_repeatFind_none, groverHitVal2_prob_some]
    rw [hprob_eq]
    refine ⟨?_, ?_⟩
    · intro hall
      have hw0 : w = 0 := by
        unfold w weight
        rw [card_eq_zero, filter_eq_empty_iff]
        intro idx _
        have hmem : L[idx.1]'idx.2 ∈ C := (C.mem_sort _).mp (List.getElem_mem idx.2)
        simp [inputTable_inl, inputTable_inr, mismatchBool_eq_true_iff, hall _ hmem]
      rw [hw0]; simp [avgSinSq_zero, searchAngle_zero]
    · rintro ⟨r, hrC, hrnot⟩
      have hrL : r ∈ L := (C.mem_sort _).mpr hrC
      obtain ⟨idx_n, hidx_lt, hidx_eq⟩ := List.mem_iff_getElem.mp hrL
      have hw_pos : 1 ≤ w := by
        refine card_pos.mpr ⟨⟨idx_n, hidx_lt⟩, ?_⟩
        simp only [mem_filter, mem_univ, true_and, inputTable_inl, inputTable_inr,
          hidx_eq, mismatchBool_eq_true_iff]
        exact hrnot
      have hmt : 4 * Real.sqrt ((L.length : ℝ) / w) ≤ mRange := by
        have h1 : Real.sqrt ((L.length : ℝ) / w) ≤ Real.sqrt L.length :=
          Real.sqrt_le_sqrt (div_le_self (Nat.cast_nonneg _) (by exact_mod_cast hw_pos))
        have h2 := four_sqrt_div_le_stageRange L.length 1 le_rfl
        simp only [Nat.div_one, Nat.cast_one, div_one] at h2
        exact (mul_le_mul_of_nonneg_left h1 (by norm_num)).trans h2
      have hge := avgSinSq_ge_of_weight_ge hL hw_pos (weight_le_length _) (le_max_left _ _) hmt
      have hle1 : avgSinSq mRange (searchAngle L.length w) ≤ 1 := by
        have hmR' : (0 : ℝ) < mRange := Nat.cast_pos.mpr hmRange
        rw [avgSinSq_eq_div_sum, div_le_one hmR']
        calc ∑ j ∈ range mRange, Real.sin ((2 * ↑j + 1) * searchAngle L.length w) ^ 2
            ≤ ∑ _j ∈ range mRange, (1 : ℝ) := sum_le_sum fun j _ => by
                nlinarith [Real.sin_sq_add_cos_sq ((2 * (j : ℝ) + 1) * searchAngle L.length w),
                  sq_nonneg (Real.cos ((2 * (j : ℝ) + 1) * searchAngle L.length w))]
          _ = mRange := by simp
      have hR_ge : 4 * (Real.log (2 / (2 * δ)) + 1) ≤ (searchReps (2 * δ) : ℝ) :=
        le_searchReps (2 * δ)
      have hlog_pos : 0 < Real.log (2 / (2 * δ)) := by
        refine Real.log_pos ?_; rw [one_lt_div (by positivity)]; linarith
      have hbase : 1 - avgSinSq mRange (searchAngle L.length w) ≤ Real.exp (-(32 / 100 : ℝ)) := by
        linarith [Real.add_one_le_exp (-(32 / 100 : ℝ))]
      calc (1 - avgSinSq mRange (searchAngle L.length w)) ^ searchReps (2 * δ)
          ≤ Real.exp (-(32 / 100 : ℝ)) ^ searchReps (2 * δ) :=
            pow_le_pow_left₀ (by linarith) hbase _
        _ = Real.exp (-((searchReps (2 * δ) : ℝ) * (32 / 100))) := by
            rw [← Real.exp_nat_mul]; congr 1; ring
        _ ≤ Real.exp (-Real.log (2 / (2 * δ))) := Real.exp_le_exp.mpr (by linarith)
        _ = δ := by
            rw [Real.exp_neg, Real.exp_log (by positivity), show (2 : ℝ) / (2 * δ) =
              δ⁻¹ by field_simp,
              inv_inv]
  · -- Empty `C`: trivially all match and no mismatch exists.
    have hCempty : C = ∅ := by
      have hlen : (C.sort (· ≤ ·)).length = C.card := C.length_sort _
      exact card_eq_zero.mp (by omega)
    refine ⟨fun _ => by simp, fun ⟨r, hr, _⟩ => by rw [hCempty] at hr; simp at hr⟩

/-- Stage 4 of `caseTwoAlg`: clamps the three classical shifted-matching lists via `takeSmallest`,
computes `[α_alg, β_alg]`, forms `LA` and `LB`, and searches `i : Fin (n - m + 1)` via
`searchSubroutine` + `verifyCheckSetAlg`. -/
noncomputable def caseTwoStage4Alg {n m d : ℕ} (hmn : m ≤ n) (hdm : d < m) (k : ℕ) (δ : ℝ)
    (resL : Finset (Fin (m - d)) × Fin (m - d + 1))
    (resR : Finset (Fin ((n - d) - (m - 1))) × Fin ((n - d) - (m - 1) + 1))
    (rawLB : Finset (Fin (m - d))) :
    ValueAlg (Fin n ⊕ Fin m) (Option Alph) (alphBits Alph) (alphEnc Alph) Bool :=
  have : Nonempty (Fin n ⊕ Fin m) := ⟨Sum.inr ⟨0, by omega⟩⟩
  let L := 8 * k + 1
  let Mpos := n - m + 1
  have hMpos : 0 < Mpos := Nat.succ_pos _
  let ε_in := innerErrBudget Mpos (δ / 4)
  let SL_rev := takeSmallest resL.1 (2 * L)
  let SR := takeSmallest resR.1 (2 * L)
  let LB := takeSmallest rawLB (6 * k)
  let α_alg : ℕ :=
    let sl := SL_rev.sort (· ≤ ·)
    if h : L ≤ sl.length then (m - d - 1 - (sl[L - 1]'(by omega)).1) + 1 else 0
  let β_alg : ℕ :=
    let sr := SR.sort (· ≤ ·)
    if h : L ≤ sr.length then (m - 1 + (sr[L - 1]'(by omega)).1) - 1 + d else n - 1
  let LA_left : Finset (Fin (n - d)) := SL_rev.image fun j => ⟨m - d - 1 - j.1, by omega⟩
  let LA_mid : Finset (Fin (n - d)) :=
    (univ : Finset (Fin (min (m - 1) (n - d) - (m - d)))).image fun j => ⟨m - d + j.1, by omega⟩
  let LA_right : Finset (Fin (n - d)) := SR.image fun j => ⟨m - 1 + j.1, by omega⟩
  let LA : Finset (Fin (n - d)) := (LA_left ∪ LA_mid) ∪ LA_right
  (searchSubroutine Mpos hMpos (fun i : Fin Mpos =>
    if α_alg ≤ i.1 ∧ i.1 + m - 1 ≤ β_alg then
      verifyCheckSetAlg (show 0 < m by omega) i.1 (by omega)
        (caseTwoCheckSet hdm i.1 LA LB) ε_in
    else ValueAlg.pure false) (δ / 4)).map Option.isSome

theorem queries_caseTwoStage4Alg {n m d : ℕ} (hmn : m ≤ n) (hdm : d < m)
    {k : ℕ} (hk2 : 2 ≤ k) (hdk : d < k) (δ : ℝ)
    (resL : Finset (Fin (m - d)) × Fin (m - d + 1))
    (resR : Finset (Fin ((n - d) - (m - 1))) × Fin ((n - d) - (m - 1) + 1))
    (rawLB : Finset (Fin (m - d))) :
    (caseTwoStage4Alg (Alph := Alph) hmn hdm k δ resL resR rawLB).queries ≤
      searchReps (δ / 4) * (2 * searchAmpBound (n - m + 1)) *
        (searchReps (2 * innerErrBudget (n - m + 1) (δ / 4)) *
          (4 * max 10 (4 * (Nat.sqrt (100 * k) + 2)))) := by
  have : Nonempty (Fin n ⊕ Fin m) := ⟨Sum.inr ⟨0, by omega⟩⟩
  unfold caseTwoStage4Alg
  dsimp only
  set L := 8 * k + 1
  set Mpos := n - m + 1
  have hMpos : 0 < Mpos := Nat.succ_pos _
  set ε_in := innerErrBudget Mpos (δ / 4)
  set SL_rev := takeSmallest resL.1 (2 * L)
  set SR := takeSmallest resR.1 (2 * L)
  set LB := takeSmallest rawLB (6 * k)
  set LA_left : Finset (Fin (n - d)) := SL_rev.image fun j => ⟨m - d - 1 - j.1, by omega⟩
  set LA_mid : Finset (Fin (n - d)) :=
    (univ : Finset (Fin (min (m - 1) (n - d) - (m - d)))).image fun j => ⟨m - d + j.1, by omega⟩
  set LA_right : Finset (Fin (n - d)) := SR.image fun j => ⟨m - 1 + j.1, by omega⟩
  set LA : Finset (Fin (n - d)) := (LA_left ∪ LA_mid) ∪ LA_right
  have hLA_card : LA.card ≤ 37 * k := by
    have h1 : LA_left.card ≤ 2 * L := card_image_le.trans (card_takeSmallest_le _ _)
    have h2 : LA_mid.card ≤ d := by
      have hm : LA_mid.card ≤ min (m - 1) (n - d) - (m - d) := card_image_le.trans (by simp)
      omega
    have h3 : LA_right.card ≤ 2 * L := card_image_le.trans (card_takeSmallest_le _ _)
    have hu1 := card_union_le (LA_left ∪ LA_mid) LA_right
    have hu2 := card_union_le LA_left LA_mid
    dsimp only [LA]
    omega
  have hLB_card : LB.card ≤ 6 * k := card_takeSmallest_le _ _
  have hC_card (i : Fin Mpos) : (caseTwoCheckSet hdm i.1 LA LB).card ≤ 100 * k := by
    have := card_caseTwoCheckSet_le hdm i.1 LA LB
    omega
  rw [ValueAlg.queries_map]
  refine (queries_searchSubroutine Mpos hMpos _ (δ / 4)).trans ?_
  refine Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.sub_le _ _)) ?_
  refine Finset.sup_le fun i _ => ?_
  by_cases hcond :
      (if h : L ≤ (SL_rev.sort (· ≤ ·)).length then
          m - d - 1 - ((SL_rev.sort (· ≤ ·))[L - 1]'(by omega)).1 + 1 else 0) ≤ i.1 ∧
        i.1 + m - 1 ≤ (if h : L ≤ (SR.sort (· ≤ ·)).length then
          m - 1 + ((SR.sort (· ≤ ·))[L - 1]'(by omega)).1 - 1 + d else n - 1)
  · rw [ite_eq_left hcond]
    refine (queries_verifyCheckSetAlg (show 0 < m by omega) i.1 (by omega) _ ε_in).trans ?_
    refine Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ ?_)
    exact max_le_max_left 10
      (Nat.mul_le_mul_left 4 (Nat.add_le_add_right (Nat.sqrt_le_sqrt (hC_card i)) 2))
  · rw [ite_eq_right hcond]; simp

/-- **Full Case 2 Algorithm (`caseTwoAlg`, `main.tex:243-272`)**:
Given `n < 2 * m`, `2 ≤ k < m`, and a shift `1 ≤ d < k` (promised `shiftSum B d ≤ 6 * k`),
lists the left/right shifted-matching indices of `A` and all shifted-matching indices of `B`,
then searches `i ∈ [α, β - m + 1]` using Lemma 3 (`verifyCheckSetAlg`). -/
noncomputable def caseTwoAlg {n m k d : ℕ} (hmn : m ≤ n) (hnm : n < 2 * m)
    (hk2 : 2 ≤ k) (hkm : k < m) (hd1 : 1 ≤ d) (hdk : d < k) (δ : ℝ) :
    ValueAlg (Fin n ⊕ Fin m) (Option Alph) (alphBits Alph) (alphEnc Alph) Bool :=
  have : Nonempty (Fin n ⊕ Fin m) := ⟨Sum.inr ⟨0, by omega⟩⟩
  let L := 8 * k + 1
  have hL : 0 < L := by omega
  -- Step 1: list the largest `8k + 1` elements of `leftShiftSet A m d` by running
  -- `listFirstMarked2` on the reversed window `j ↦ m - d - 1 - j` of length `m - d`.
  have hmd : 0 < m - d := by omega
  let stepLeft := listFirstMarked2 (enc := alphEnc Alph) hmd
    (fun j : Fin (m - d) => Sum.inl ⟨m - d - 1 - j.1, by omega⟩)
    (fun j : Fin (m - d) => Sum.inl ⟨m - d - 1 - j.1 + d, by omega⟩)
    (fun _ d₁ d₂ => shiftPairBool d₁ d₂) L hL (δ / 4)
  -- Step 2: list the smallest `8k + 1` elements of `rightShiftSet A m d` on `[m - 1, n - d)`.
  let rLen := (n - d) - (m - 1)
  let stepRight : ValueAlg (Fin n ⊕ Fin m) (Option Alph) (alphBits Alph) (alphEnc Alph)
      (Finset (Fin rLen) × Fin (rLen + 1)) :=
    if hr : 0 < rLen then
      listFirstMarked2 (enc := alphEnc Alph) hr
        (fun j : Fin rLen => Sum.inl ⟨m - 1 + j.1, by omega⟩)
        (fun j : Fin rLen => Sum.inl ⟨m - 1 + j.1 + d, by omega⟩)
        (fun _ d₁ d₂ => shiftPairBool d₁ d₂) L hL (δ / 4)
    else ValueAlg.pure (∅, ⟨0, Nat.succ_pos _⟩)
  -- Step 3: list all `≤ 6k` shifted-matching `1`-indices of `B`.
  let stepB := listAllMarked2 (enc := alphEnc Alph) hmd
    (fun j : Fin (m - d) => Sum.inr ⟨j.1, by omega⟩)
    (fun j : Fin (m - d) => Sum.inr ⟨j.1 + d, by omega⟩)
    (fun _ d₁ d₂ => shiftPairBool d₁ d₂) (6 * k) (δ / 4)
  -- Step 4: combine classical lists and search `i : Fin (n - m + 1)` via Lemma 3.
  stepLeft.bind fun resL =>
    stepRight.bind fun resR =>
      stepB.bind fun rawLB =>
        caseTwoStage4Alg hmn (show d < m by omega) k δ resL resR rawLB

theorem queries_caseTwoAlg_nat {n m k d : ℕ} [Nonempty (Fin n ⊕ Fin m)]
    (hmn : m ≤ n) (hnm : n < 2 * m)
    (hk2 : 2 ≤ k) (hkm : k < m) (hd1 : 1 ≤ d) (hdk : d < k) (δ : ℝ) :
    (caseTwoAlg (Alph := Alph) hmn hnm hk2 hkm hd1 hdk δ).queries ≤
      (listFirstMarked2 (ι := Fin n ⊕ Fin m) (enc := alphEnc Alph) (show 0 < m - d by omega)
        (fun j : Fin (m - d) => Sum.inl ⟨m - d - 1 - j.1, by omega⟩)
        (fun j : Fin (m - d) => Sum.inl ⟨m - d - 1 - j.1 + d, by omega⟩)
        (fun _ d₁ d₂ => shiftPairBool d₁ d₂) (8 * k + 1) (by omega) (δ / 4)).queries +
      (if hr : 0 < (n - d) - (m - 1) then
        listFirstMarked2 (ι := Fin n ⊕ Fin m) (enc := alphEnc Alph) hr
          (fun j : Fin ((n - d) - (m - 1)) => Sum.inl ⟨m - 1 + j.1, by omega⟩)
          (fun j : Fin ((n - d) - (m - 1)) => Sum.inl ⟨m - 1 + j.1 + d, by omega⟩)
          (fun _ d₁ d₂ => shiftPairBool d₁ d₂) (8 * k + 1) (by omega) (δ / 4)
      else ValueAlg.pure (∅, ⟨0, Nat.succ_pos _⟩)).queries +
      (listAllMarked2 (ι := Fin n ⊕ Fin m) (enc := alphEnc Alph) (show 0 < m - d by omega)
        (fun j : Fin (m - d) => Sum.inr ⟨j.1, by omega⟩)
        (fun j : Fin (m - d) => Sum.inr ⟨j.1 + d, by omega⟩)
        (fun _ d₁ d₂ => shiftPairBool d₁ d₂) (6 * k) (δ / 4)).queries +
      searchReps (δ / 4) * (2 * searchAmpBound (n - m + 1)) *
        (searchReps (2 * innerErrBudget (n - m + 1) (δ / 4)) *
          (4 * max 10 (4 * (Nat.sqrt (100 * k) + 2)))) := by
  unfold caseTwoAlg
  rw [ValueAlg.queries_bind, Nat.add_assoc, Nat.add_assoc]
  refine Nat.add_le_add_left ?_ _
  refine Finset.sup_le fun resL _ => ?_
  rw [ValueAlg.queries_bind]
  refine Nat.add_le_add_left ?_ _
  refine Finset.sup_le fun resR _ => ?_
  rw [ValueAlg.queries_bind]
  refine Nat.add_le_add_left ?_ _
  refine Finset.sup_le fun rawLB _ => ?_
  exact queries_caseTwoStage4Alg hmn (show d < m by omega) hk2 hdk δ resL resR rawLB

omit [Fintype Alph] in
/-- Helper relating a sorted prefix of `S_rev` (reversed `leftShiftSet`) to `caseTwoAlpha`. -/
private theorem caseTwoAlpha_of_rev_prefix {n m d k : ℕ} (A : Fin n → Option Alph)
    (hmn : m ≤ n) (hdm : d < m)
    (S_rev : Finset (Fin (m - d))) (hi_rev : Fin (m - d + 1))
    (hS_eq : S_rev = univ.filter fun j : Fin (m - d) =>
      shiftBit A d ⟨m - d - 1 - j.1, by omega⟩ = true ∧ j.1 < hi_rev.1)
    (hS_cover : hi_rev.1 = m - d ∨ 8 * k + 1 ≤ S_rev.card) :
    let α_alg :=
      let sl := S_rev.sort (· ≤ ·)
      if h : 8 * k + 1 ≤ sl.length then (m - d - 1 - (sl[8 * k]'(by omega)).1) + 1 else 0
    α_alg = caseTwoAlpha A m d k ∧
    ∀ t : Fin (n - d), α_alg ≤ t.1 → t.1 + d < m → shiftBit A d t = true →
      t ∈ S_rev.image (fun j : Fin (m - d) => (⟨m - d - 1 - j.1, by omega⟩ : Fin (n - d))) := by
  intro α_alg
  -- Define order-reversing bijection between `leftShiftSet A m d` and `AllRev`.
  set AllRev := univ.filter fun j : Fin (m - d) =>
    shiftBit A d ⟨m - d - 1 - j.1, by omega⟩ = true
  have hS_sub : S_rev ⊆ AllRev := by
    rw [hS_eq]; intro j hj; simp only [AllRev, mem_filter, mem_univ, true_and] at hj ⊢; exact hj.1
  have hbij : AllRev.card = (leftShiftSet A m d).card := by
    refine Finset.card_bij
      (fun j _ => (⟨m - d - 1 - j.1, by omega⟩ : Fin (n - d))) ?_ ?_ ?_
    · intro j hj
      simp only [AllRev, mem_filter, mem_univ, true_and] at hj
      rw [mem_leftShiftSet]
      exact ⟨by dsimp; omega, hj⟩
    · intro a _ b _ hab
      have hv : m - d - 1 - a.1 = m - d - 1 - b.1 := congrArg Fin.val hab
      exact Fin.ext (by omega)
    · intro t ht
      rw [mem_leftShiftSet] at ht
      refine ⟨⟨m - d - 1 - t.1, by omega⟩, ?_, Fin.ext (by dsimp; omega)⟩
      simp only [AllRev, mem_filter, mem_univ, true_and]
      have hidx : (⟨m - d - 1 - (m - d - 1 - t.1), by omega⟩ : Fin (n - d)) = t :=
        Fin.ext (by dsimp; omega)
      rw [hidx]; exact ht.2
  -- Also `S_rev` is a downward-closed prefix of `AllRev`, so its sorted list is a prefix of
  -- `AllRev.sort`!
  have hprefix_elem : ∀ (p : ℕ) (hp : p < (S_rev.sort (· ≤ ·)).length),
      (S_rev.sort (· ≤ ·))[p]'hp =
        (AllRev.sort (· ≤ ·))[p]'(by
          have h1 := S_rev.length_sort (· ≤ ·)
          have h2 := AllRev.length_sort (· ≤ ·)
          have h3 := card_le_card hS_sub
          omega) := by
    -- Both lists are strictly increasing and `S_rev = AllRev.filter (· < hi_rev)`.
    have hL1_len : (S_rev.sort (· ≤ ·)).length = S_rev.card := S_rev.length_sort _
    have hL2_len : (AllRev.sort (· ≤ ·)).length = AllRev.card := AllRev.length_sort _
    have hL1_s : (S_rev.sort (· ≤ ·)).Pairwise (· < ·) :=
      List.Pairwise.imp₂ (fun _ _ hle hne => lt_of_le_of_ne hle hne)
        (S_rev.pairwise_sort (· ≤ ·)) (S_rev.sort_nodup (· ≤ ·))
    have hL2_s : (AllRev.sort (· ≤ ·)).Pairwise (· < ·) :=
      List.Pairwise.imp₂ (fun _ _ hle hne => lt_of_le_of_ne hle hne)
        (AllRev.pairwise_sort (· ≤ ·)) (AllRev.sort_nodup (· ≤ ·))
    -- Prove by strong induction on `p` that `L1[p] = L2[p]`.
    intro p
    induction p using Nat.strong_induction_on with
    | _ p ih =>
      intro hp
      have hp2 : p < (AllRev.sort (· ≤ ·)).length := by have := card_le_card hS_sub; omega
      have hm1 : (S_rev.sort (· ≤ ·))[p]'hp ∈ AllRev :=
        hS_sub ((S_rev.mem_sort _).mp (List.getElem_mem hp))
      have hm2_all : (AllRev.sort (· ≤ ·))[p]'hp2 ∈ AllRev :=
        (AllRev.mem_sort _).mp (List.getElem_mem hp2)
      -- First show `L2[p] ≤ L1[p]`: `L1[p] = L2[q]` for some `q ≥ p`.
      obtain ⟨q, hq, hq_eq⟩ := List.mem_iff_getElem.mp ((AllRev.mem_sort (· ≤ ·)).mpr hm1)
      have hp_le_q : p ≤ q := by
        by_contra hlt; push Not at hlt
        have heq_q := ih q hlt (by omega)
        have hlt_val : (S_rev.sort (· ≤ ·))[q]'(by omega) < (S_rev.sort (· ≤ ·))[p]'hp :=
          List.pairwise_iff_getElem.mp hL1_s q p (by omega) hp hlt
        rw [heq_q, hq_eq] at hlt_val
        exact lt_irrefl _ hlt_val
      have hle_1 : (AllRev.sort (· ≤ ·))[p]'hp2 ≤ (S_rev.sort (· ≤ ·))[p]'hp := by
        rcases eq_or_lt_of_le hp_le_q with rfl | hlt
        · rw [hq_eq]
        · rw [← hq_eq]
          exact le_of_lt (List.pairwise_iff_getElem.mp hL2_s p q hp2 hq hlt)
      -- Since `L1[p] ∈ S_rev`, `L1[p].1 < hi_rev.1`, so `L2[p].1 ≤ L1[p].1 < hi_rev.1`, hence
      -- `L2[p] ∈ S_rev`!
      have hL1_lt : ((S_rev.sort (· ≤ ·))[p]'hp).1 < hi_rev.1 := by
        set e := (S_rev.sort (· ≤ ·))[p]'hp
        have hm1_S : e ∈ S_rev := (S_rev.mem_sort (· ≤ ·)).mp (List.getElem_mem hp)
        exact (mem_filter.mp (hS_eq ▸ hm1_S)).2.2
      have hm2_S : (AllRev.sort (· ≤ ·))[p]'hp2 ∈ S_rev :=
        hS_eq.symm ▸ mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hm2_all).2,
          lt_of_le_of_lt hle_1 hL1_lt⟩
      obtain ⟨r, hr, hr_eq⟩ := List.mem_iff_getElem.mp ((S_rev.mem_sort (· ≤ ·)).mpr hm2_S)
      have hp_le_r : p ≤ r := by
        by_contra hlt; push Not at hlt
        have heq_r := ih r hlt hr
        have hlt_val : (AllRev.sort (· ≤ ·))[r]'(by omega) < (AllRev.sort (· ≤ ·))[p]'hp2 :=
          List.pairwise_iff_getElem.mp hL2_s r p (by omega) hp2 hlt
        rw [← heq_r, hr_eq] at hlt_val
        exact lt_irrefl _ hlt_val
      have hle_2 : (S_rev.sort (· ≤ ·))[p]'hp ≤ (AllRev.sort (· ≤ ·))[p]'hp2 := by
        rcases eq_or_lt_of_le hp_le_r with rfl | hlt
        · rw [hr_eq]
        · rw [← hr_eq]
          exact le_of_lt (List.pairwise_iff_getElem.mp hL1_s p r hp hr hlt)
      exact le_antisymm hle_2 hle_1
  -- Also relate `AllRev.sort[p]` to `(leftShiftSet A m d).sort[len - 1 - p]`!
  have hrev_eq (p : ℕ) (hp : p < (AllRev.sort (· ≤ ·)).length) :
      m - d - 1 - ((AllRev.sort (· ≤ ·))[p]'hp).1 =
        (((leftShiftSet A m d).sort (· ≤ ·))[
          (leftShiftSet A m d).card - 1 - p]'(by
            rw [(leftShiftSet A m d).length_sort]
            have := AllRev.length_sort (· ≤ ·)
            omega)).1 := by
    -- The map `x ↦ m - d - 1 - x` maps the reversed list `AllRev.sort.reverse` to a strictly
    -- increasing list with the exact same elements as `leftShiftSet A m d`!
    set revMapped : List (Fin (n - d)) :=
      (AllRev.sort (· ≤ ·)).reverse.map fun j => ⟨m - d - 1 - j.1, by omega⟩
    have hsorted_rm : revMapped.Pairwise (· ≤ ·) := by
      have hp_all := AllRev.pairwise_sort (· ≤ ·)
      rw [List.pairwise_map, List.pairwise_reverse]
      exact hp_all.imp fun {a b} hab => by
        change m - d - 1 - b.1 ≤ m - d - 1 - a.1
        have : a.1 ≤ b.1 := hab
        omega
    have hnodup_rm : revMapped.Nodup := by
      rw [List.nodup_map_iff_inj_on (List.nodup_reverse.mpr (AllRev.sort_nodup _))]
      intro a _ b _ hab
      have hv : m - d - 1 - a.1 = m - d - 1 - b.1 := congrArg Fin.val hab
      exact Fin.ext (by omega)
    have hperm : revMapped.Perm ((leftShiftSet A m d).sort (· ≤ ·)) := by
      rw [List.perm_ext_iff_of_nodup hnodup_rm ((leftShiftSet A m d).sort_nodup _)]
      intro t
      rw [(leftShiftSet A m d).mem_sort, List.mem_map]
      constructor
      · rintro ⟨j, hj, rfl⟩
        rw [List.mem_reverse, AllRev.mem_sort] at hj
        simp only [AllRev, mem_filter, mem_univ, true_and] at hj
        rw [mem_leftShiftSet]
        exact ⟨by dsimp; omega, hj⟩
      · intro ht
        rw [mem_leftShiftSet] at ht
        refine ⟨⟨m - d - 1 - t.1, by omega⟩, ?_, Fin.ext (by dsimp; omega)⟩
        rw [List.mem_reverse, AllRev.mem_sort]
        simp only [AllRev, mem_filter, mem_univ, true_and]
        have hidx : (⟨m - d - 1 - (m - d - 1 - t.1), by omega⟩ : Fin (n - d)) = t :=
          Fin.ext (by dsimp; omega)
        rw [hidx]; exact ht.2
    have hlist_eq : revMapped = (leftShiftSet A m d).sort (· ≤ ·) :=
      List.Perm.eq_of_pairwise' hsorted_rm ((leftShiftSet A m d).pairwise_sort _) hperm
    have hlen_all : (AllRev.sort (· ≤ ·)).length = AllRev.card := AllRev.length_sort _
    have hidx_rm : (leftShiftSet A m d).card - 1 - p < revMapped.length := by
      rw [hlist_eq, (leftShiftSet A m d).length_sort]; omega
    -- Extract directly from `revMapped[len - 1 - p]`.
    have hget_rm : (revMapped[(leftShiftSet A m d).card - 1 - p]'hidx_rm).1 =
        m - d - 1 - ((AllRev.sort (· ≤ ·))[p]'hp).1 := by
      simp only [revMapped, List.getElem_map, List.getElem_reverse]
      congr 2
      have hlen_eq : (AllRev.sort (· ≤ ·)).length - 1 - ((leftShiftSet A m d).card - 1 - p) =
        p := by
        omega
      simp only [hlen_eq]
    rw [← hget_rm]
    simp only [hlist_eq]
  -- Now prove both conclusions!
  have hS_len : (S_rev.sort (· ≤ ·)).length = S_rev.card := S_rev.length_sort _
  have hL_len : ((leftShiftSet A m d).sort (· ≤ ·)).length = (leftShiftSet A m d).card :=
    (leftShiftSet A m d).length_sort _
  have hAll_len : (AllRev.sort (· ≤ ·)).length = AllRev.card := AllRev.length_sort _
  by_cases hge : 8 * k + 1 ≤ S_rev.card
  · have hge_L : 8 * k + 1 ≤ (leftShiftSet A m d).card :=
      hge.trans ((card_le_card hS_sub).trans_eq hbij)
    have hα_eq : α_alg = caseTwoAlpha A m d k := by
      dsimp only [α_alg]
      rw [dite_eq_left (by omega), caseTwoAlpha_eq_of_ge A m d k (by omega)]
      congr 1
      rw [hprefix_elem (8 * k) (by omega), hrev_eq (8 * k) (by omega)]
      congr 2
      omega
    refine ⟨hα_eq, ?_⟩
    intro t ht_α htd hbit
    have hj_mem : (⟨m - d - 1 - t.1, by omega⟩ : Fin (m - d)) ∈ AllRev := by
      simp only [AllRev, mem_filter, mem_univ, true_and]
      have hidx : (⟨m - d - 1 - (m - d - 1 - t.1), by omega⟩ : Fin (n - d)) = t :=
        Fin.ext (by dsimp; omega)
      rwa [hidx]
    -- Since `t ≥ α_alg = (m - d - 1 - sl[8k]) + 1`, we have `m - d - 1 - t < sl[8k] < hi_rev`!
    set elem := (S_rev.sort (· ≤ ·))[8 * k]'(by omega)
    have hsl_mem : elem ∈ S_rev := (S_rev.mem_sort _).mp (List.getElem_mem (by omega))
    have hsl_lt : elem.1 < hi_rev.1 := (mem_filter.mp (hS_eq ▸ hsl_mem)).2.2
    have hα_val : α_alg = (m - d - 1 - elem.1) + 1 := by
      dsimp only [α_alg]; rw [dite_eq_left (by omega)]
    have hj_S : (⟨m - d - 1 - t.1, by omega⟩ : Fin (m - d)) ∈ S_rev :=
      hS_eq.symm ▸ mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hj_mem).2, by dsimp; omega⟩
    exact mem_image.mpr ⟨⟨m - d - 1 - t.1, by omega⟩, hj_S, Fin.ext (by dsimp; omega)⟩
  · -- `S_rev.card < 8 * k + 1`: by `hS_cover`, `hi_rev = m - d`, so `S_rev = AllRev`!
    push Not at hge
    have hhi_eq : hi_rev.1 = m - d := by
      rcases hS_cover with h | h
      · exact h
      · omega
    have hS_all : S_rev = AllRev := by
      rw [hS_eq]; ext j; simp [AllRev, hhi_eq]
    have hα_eq : α_alg = caseTwoAlpha A m d k := by
      dsimp only [α_alg]
      rw [dite_eq_right (by omega),
        caseTwoAlpha_eq_zero_of_lt A m d k (by rw [hL_len, ← hbij, ← hS_all]; omega)]
    refine ⟨hα_eq, ?_⟩
    intro t _ htd hbit
    have hj_S : (⟨m - d - 1 - t.1, by omega⟩ : Fin (m - d)) ∈ S_rev := by
      rw [hS_all, mem_filter]
      refine ⟨mem_univ _, ?_⟩
      have hidx : (⟨m - d - 1 - (m - d - 1 - t.1), by omega⟩ : Fin (n - d)) = t :=
        Fin.ext (by dsimp; omega)
      rwa [hidx]
    exact mem_image.mpr ⟨⟨m - d - 1 - t.1, by omega⟩, hj_S, Fin.ext (by dsimp; omega)⟩

omit [Fintype Alph] in
/-- Dual helper relating a sorted prefix of `SR` (shifted `rightShiftSet`) to `caseTwoBeta`. -/
private theorem caseTwoBeta_of_prefix {n m d k : ℕ} (A : Fin n → Option Alph)
    (hmn : m ≤ n) (hdm : d < m)
    (SR : Finset (Fin ((n - d) - (m - 1)))) (hi_r : Fin ((n - d) - (m - 1) + 1))
    (hSR_eq : SR = univ.filter fun j : Fin ((n - d) - (m - 1)) =>
      shiftBit A d ⟨m - 1 + j.1, by omega⟩ = true ∧ j.1 < hi_r.1)
    (hSR_cover : hi_r.1 = (n - d) - (m - 1) ∨ 8 * k + 1 ≤ SR.card) :
    let β_alg :=
      let sr := SR.sort (· ≤ ·)
      if h : 8 * k + 1 ≤ sr.length then (m - 1 + (sr[8 * k]'(by omega)).1) - 1 + d else n - 1
    β_alg = caseTwoBeta A m d k ∧
    ∀ t : Fin (n - d), m - 1 ≤ t.1 → t.1 + d ≤ β_alg → shiftBit A d t = true →
      t ∈ SR.image (fun j : Fin ((n - d) - (m - 1)) => (⟨m - 1 +
        j.1, by omega⟩ : Fin (n - d))) := by
  intro β_alg
  set AllR := univ.filter fun j : Fin ((n - d) - (m - 1)) =>
    shiftBit A d ⟨m - 1 + j.1, by omega⟩ = true
  have hSR_sub : SR ⊆ AllR := by
    rw [hSR_eq]; intro j hj; simp only [AllR, mem_filter, mem_univ, true_and] at hj ⊢; exact hj.1
  have hbij : AllR.card = (rightShiftSet A m d).card := by
    refine Finset.card_bij (fun j _ => (⟨m - 1 + j.1, by omega⟩ : Fin (n - d))) ?_ ?_ ?_
    · intro j hj
      simp only [AllR, mem_filter, mem_univ, true_and] at hj
      rw [mem_rightShiftSet]
      exact ⟨by dsimp; omega, hj⟩
    · intro a _ b _ hab
      have hv : m - 1 + a.1 = m - 1 + b.1 := congrArg Fin.val hab
      exact Fin.ext (by omega)
    · intro t ht
      rw [mem_rightShiftSet] at ht
      refine ⟨⟨t.1 - (m - 1), by omega⟩, ?_, Fin.ext (by dsimp; omega)⟩
      simp only [AllR, mem_filter, mem_univ, true_and]
      have hidx : (⟨m - 1 + (t.1 - (m - 1)), by omega⟩ : Fin (n - d)) = t :=
        Fin.ext (by dsimp; omega)
      rw [hidx]; exact ht.2
  -- `SR.sort` is a prefix of `AllR.sort`!
  have hprefix_elem : ∀ (p : ℕ) (hp : p < (SR.sort (· ≤ ·)).length),
      (SR.sort (· ≤ ·))[p]'hp =
        (AllR.sort (· ≤ ·))[p]'(by
          have h1 := SR.length_sort (· ≤ ·)
          have h2 := AllR.length_sort (· ≤ ·)
          have h3 := card_le_card hSR_sub
          omega) := by
    have hL1_len : (SR.sort (· ≤ ·)).length = SR.card := SR.length_sort _
    have hL2_len : (AllR.sort (· ≤ ·)).length = AllR.card := AllR.length_sort _
    have hL1_s : (SR.sort (· ≤ ·)).Pairwise (· < ·) :=
      List.Pairwise.imp₂ (fun _ _ hle hne => lt_of_le_of_ne hle hne)
        (SR.pairwise_sort (· ≤ ·)) (SR.sort_nodup (· ≤ ·))
    have hL2_s : (AllR.sort (· ≤ ·)).Pairwise (· < ·) :=
      List.Pairwise.imp₂ (fun _ _ hle hne => lt_of_le_of_ne hle hne)
        (AllR.pairwise_sort (· ≤ ·)) (AllR.sort_nodup (· ≤ ·))
    intro p
    induction p using Nat.strong_induction_on with
    | _ p ih =>
      intro hp
      have hp2 : p < (AllR.sort (· ≤ ·)).length := by have := card_le_card hSR_sub; omega
      have hm1 : (SR.sort (· ≤ ·))[p]'hp ∈ AllR :=
        hSR_sub ((SR.mem_sort _).mp (List.getElem_mem hp))
      have hm2_all : (AllR.sort (· ≤ ·))[p]'hp2 ∈ AllR :=
        (AllR.mem_sort _).mp (List.getElem_mem hp2)
      obtain ⟨q, hq, hq_eq⟩ := List.mem_iff_getElem.mp ((AllR.mem_sort (· ≤ ·)).mpr hm1)
      have hp_le_q : p ≤ q := by
        by_contra hlt; push Not at hlt
        have heq_q := ih q hlt (by omega)
        have hlt_val : (SR.sort (· ≤ ·))[q]'(by omega) < (SR.sort (· ≤ ·))[p]'hp :=
          List.pairwise_iff_getElem.mp hL1_s q p (by omega) hp hlt
        rw [heq_q, hq_eq] at hlt_val; exact lt_irrefl _ hlt_val
      have hle_1 : (AllR.sort (· ≤ ·))[p]'hp2 ≤ (SR.sort (· ≤ ·))[p]'hp := by
        rcases eq_or_lt_of_le hp_le_q with rfl | hlt
        · rw [hq_eq]
        · rw [← hq_eq]; exact le_of_lt (List.pairwise_iff_getElem.mp hL2_s p q hp2 hq hlt)
      have hL1_lt : ((SR.sort (· ≤ ·))[p]'hp).1 < hi_r.1 := by
        set e := (SR.sort (· ≤ ·))[p]'hp
        have hm1_S : e ∈ SR := (SR.mem_sort (· ≤ ·)).mp (List.getElem_mem hp)
        exact (mem_filter.mp (hSR_eq ▸ hm1_S)).2.2
      have hm2_S : (AllR.sort (· ≤ ·))[p]'hp2 ∈ SR :=
        hSR_eq.symm ▸ mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hm2_all).2,
          lt_of_le_of_lt hle_1 hL1_lt⟩
      obtain ⟨r, hr, hr_eq⟩ := List.mem_iff_getElem.mp ((SR.mem_sort (· ≤ ·)).mpr hm2_S)
      have hp_le_r : p ≤ r := by
        by_contra hlt; push Not at hlt
        have heq_r := ih r hlt hr
        have hlt_val : (AllR.sort (· ≤ ·))[r]'(by omega) < (AllR.sort (· ≤ ·))[p]'hp2 :=
          List.pairwise_iff_getElem.mp hL2_s r p (by omega) hp2 hlt
        rw [← heq_r, hr_eq] at hlt_val; exact lt_irrefl _ hlt_val
      have hle_2 : (SR.sort (· ≤ ·))[p]'hp ≤ (AllR.sort (· ≤ ·))[p]'hp2 := by
        rcases eq_or_lt_of_le hp_le_r with rfl | hlt
        · rw [hr_eq]
        · rw [← hr_eq]; exact le_of_lt (List.pairwise_iff_getElem.mp hL1_s p r hp hr hlt)
      exact le_antisymm hle_2 hle_1
  -- And `AllR.sort.map (m - 1 + ·) = (rightShiftSet A m d).sort`!
  have hshift_eq :
      (AllR.sort (· ≤ ·)).map
          (fun j : Fin ((n - d) - (m - 1)) => (⟨m - 1 + j.1, by omega⟩ : Fin (n - d))) =
        (rightShiftSet A m d).sort (· ≤ ·) := by
    have hsorted : ((AllR.sort (· ≤ ·)).map fun j : Fin ((n - d) - (m - 1)) =>
        (⟨m - 1 + j.1, by omega⟩ : Fin (n - d))).Pairwise (· ≤ ·) := by
      rw [List.pairwise_map]
      exact (AllR.pairwise_sort _).imp fun {a b} hab => by
        change m - 1 + a.1 ≤ m - 1 + b.1
        have : a.1 ≤ b.1 := hab; omega
    have hperm : ((AllR.sort (· ≤ ·)).map fun j : Fin ((n - d) - (m - 1)) =>
        (⟨m - 1 + j.1, by omega⟩ : Fin (n - d))).Perm ((rightShiftSet A m d).sort (· ≤ ·)) := by
      have hnodup : ((AllR.sort (· ≤ ·)).map fun j : Fin ((n - d) - (m - 1)) =>
          (⟨m - 1 + j.1, by omega⟩ : Fin (n - d))).Nodup := by
        rw [List.nodup_map_iff_inj_on (AllR.sort_nodup _)]
        intro a _ b _ hab
        have hv : m - 1 + a.1 = m - 1 + b.1 := congrArg Fin.val hab
        exact Fin.ext (by omega)
      rw [List.perm_ext_iff_of_nodup hnodup ((rightShiftSet A m d).sort_nodup _)]
      intro t
      rw [(rightShiftSet A m d).mem_sort, List.mem_map]
      constructor
      · rintro ⟨j, hj, rfl⟩
        rw [AllR.mem_sort] at hj
        simp only [AllR, mem_filter, mem_univ, true_and] at hj
        rw [mem_rightShiftSet]
        exact ⟨by dsimp; omega, hj⟩
      · intro ht
        rw [mem_rightShiftSet] at ht
        refine ⟨⟨t.1 - (m - 1), by omega⟩, ?_, Fin.ext (by dsimp; omega)⟩
        rw [AllR.mem_sort]
        simp only [AllR, mem_filter, mem_univ, true_and]
        have hidx : (⟨m - 1 + (t.1 - (m - 1)), by omega⟩ : Fin (n - d)) = t :=
          Fin.ext (by dsimp; omega)
        rw [hidx]; exact ht.2
    exact List.Perm.eq_of_pairwise' hsorted ((rightShiftSet A m d).pairwise_sort _) hperm
  have hSR_len : (SR.sort (· ≤ ·)).length = SR.card := SR.length_sort _
  have hR_len : ((rightShiftSet A m d).sort (· ≤ ·)).length = (rightShiftSet A m d).card :=
    (rightShiftSet A m d).length_sort _
  have hAll_len : (AllR.sort (· ≤ ·)).length = AllR.card := AllR.length_sort _
  by_cases hge : 8 * k + 1 ≤ SR.card
  · have hge_R : 8 * k + 1 ≤ (rightShiftSet A m d).card :=
      hge.trans ((card_le_card hSR_sub).trans_eq hbij)
    have hβ_eq : β_alg = caseTwoBeta A m d k := by
      dsimp only [β_alg]
      rw [dite_eq_left (by omega), caseTwoBeta_eq_of_ge A m d k (by omega)]
      congr 2
      rw [hprefix_elem (8 * k) (by omega)]
      have hget : ((rightShiftSet A m d).sort (· ≤ ·))[8 * k]'(by omega) =
          ⟨m - 1 + ((AllR.sort (· ≤ ·))[8 * k]'(by omega)).1, by omega⟩ := by
        simp only [← hshift_eq, List.getElem_map]
      rw [hget]
    refine ⟨hβ_eq, ?_⟩
    intro t htm htβ hbit
    set elem := (SR.sort (· ≤ ·))[8 * k]'(by omega)
    have hsr_mem : elem ∈ SR := (SR.mem_sort _).mp (List.getElem_mem (by omega))
    have hsr_lt : elem.1 < hi_r.1 := (mem_filter.mp (hSR_eq ▸ hsr_mem)).2.2
    have hβ_val : β_alg = (m - 1 + elem.1) - 1 + d := by
      dsimp only [β_alg]; rw [dite_eq_left (by omega)]
    have hj_SR : (⟨t.1 - (m - 1), by omega⟩ : Fin ((n - d) - (m - 1))) ∈ SR :=
      hSR_eq.symm ▸ mem_filter.mpr ⟨mem_univ _, (by
        have hidx : (⟨m - 1 + (t.1 - (m - 1)), by omega⟩ : Fin (n - d)) = t :=
          Fin.ext (by dsimp; omega)
        rwa [hidx]), by dsimp; omega⟩
    exact mem_image.mpr ⟨⟨t.1 - (m - 1), by omega⟩, hj_SR, Fin.ext (by dsimp; omega)⟩
  · push Not at hge
    have hhi_eq : hi_r.1 = (n - d) - (m - 1) := by
      rcases hSR_cover with h | h
      · exact h
      · omega
    have hSR_all : SR = AllR := by
      rw [hSR_eq]; ext j; simp [AllR, hhi_eq]
    have hβ_eq : β_alg = caseTwoBeta A m d k := by
      dsimp only [β_alg]
      rw [dite_eq_right (by omega),
        caseTwoBeta_eq_sub_one_of_lt A m d k (by rw [hR_len, ← hbij, ← hSR_all]; omega)]
    refine ⟨hβ_eq, ?_⟩
    intro t htm _ hbit
    have hj_SR : (⟨t.1 - (m - 1), by omega⟩ : Fin ((n - d) - (m - 1))) ∈ SR := by
      rw [hSR_all, mem_filter]
      refine ⟨mem_univ _, ?_⟩
      have hidx : (⟨m - 1 + (t.1 - (m - 1)), by omega⟩ : Fin (n - d)) = t :=
        Fin.ext (by dsimp; omega)
      rwa [hidx]
    exact mem_image.mpr ⟨⟨t.1 - (m - 1), by omega⟩, hj_SR, Fin.ext (by dsimp; omega)⟩

/-- Stage 4 correctness given good listing outputs from Steps 1–3. -/
private theorem caseTwoStage4_spec {n m k d : ℕ} (hmn : m ≤ n) (hnm : n < 2 * m)
    (hk2 : 2 ≤ k) (hkm : k < m) (hd1 : 1 ≤ d) (hdk : d < k)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (A : Fin n → Option Alph) (B : Fin m → Option Alph)
    (hwc : totalWildcards A B ≤ k) (hshiftB : shiftSum B d ≤ 6 * k)
    (resL : Finset (Fin (m - d)) × Fin (m - d + 1))
    (hGL : resL.1 = (univ.filter fun j : Fin (m - d) =>
        shiftBit A d ⟨m - d - 1 - j.1, by omega⟩ = true ∧ j.1 < resL.2.1) ∧
      resL.1.card ≤ 2 * (8 * k + 1) ∧ (resL.2.1 = m - d ∨ 8 * k + 1 ≤ resL.1.card))
    (resR : Finset (Fin ((n - d) - (m - 1))) × Fin ((n - d) - (m - 1) + 1))
    (hGR : resR.1 = (univ.filter fun j : Fin ((n - d) - (m - 1)) =>
        shiftBit A d ⟨m - 1 + j.1, by omega⟩ = true ∧ j.1 < resR.2.1) ∧
      resR.1.card ≤ 2 * (8 * k + 1) ∧
      (resR.2.1 = (n - d) - (m - 1) ∨ 8 * k + 1 ≤ resR.1.card))
    (rawLB : Finset (Fin (m - d)))
    (hGB : rawLB = univ.filter fun j : Fin (m - d) => shiftBit B d j = true) :
    (HasWildcardMatch A B →
      1 - δ / 4 ≤
        (caseTwoStage4Alg (Alph := Alph) hmn (show d < m by omega) k δ resL resR rawLB).prob
          (inputTable A B) (· = true)) ∧
    (¬ HasWildcardMatch A B →
      (caseTwoStage4Alg (Alph := Alph) hmn (show d < m by omega) k δ resL resR rawLB).prob
        (inputTable A B) (· = true) ≤ δ / 4) := by
  have : Nonempty (Fin n ⊕ Fin m) := ⟨Sum.inr ⟨0, by omega⟩⟩
  have hdm : d < m := by omega
  set L := 8 * k + 1
  set Mpos := n - m + 1
  have hMpos : 0 < Mpos := Nat.succ_pos _
  set ε_in := innerErrBudget Mpos (δ / 4)
  have hε0 : 0 < ε_in := innerErrBudget_pos Mpos (by positivity)
  have hε1 : ε_in < 1 / 2 :=
    lt_trans (innerErrBudget_lt_quarter Mpos (by linarith)) (by norm_num)
  unfold caseTwoStage4Alg
  dsimp only
  set SL_rev := takeSmallest resL.1 (2 * L)
  set SR := takeSmallest resR.1 (2 * L)
  set LB := takeSmallest rawLB (6 * k)
  set α_alg : ℕ :=
    let sl := SL_rev.sort (· ≤ ·)
    if h : L ≤ sl.length then (m - d - 1 - (sl[L - 1]'(by omega)).1) + 1 else 0
  set β_alg : ℕ :=
    let sr := SR.sort (· ≤ ·)
    if h : L ≤ sr.length then (m - 1 + (sr[L - 1]'(by omega)).1) - 1 + d else n - 1
  set LA_left : Finset (Fin (n - d)) := SL_rev.image fun j => ⟨m - d - 1 - j.1, by omega⟩
  set LA_mid : Finset (Fin (n - d)) :=
    (univ : Finset (Fin (min (m - 1) (n - d) - (m - d)))).image fun j => ⟨m - d + j.1, by omega⟩
  set LA_right : Finset (Fin (n - d)) := SR.image fun j => ⟨m - 1 + j.1, by omega⟩
  set LA : Finset (Fin (n - d)) := (LA_left ∪ LA_mid) ∪ LA_right
  have hSL_eq : SL_rev = resL.1 := takeSmallest_eq_self hGL.2.1
  have hSR_eq : SR = resR.1 := takeSmallest_eq_self hGR.2.1
  have hLB_eq : LB = rawLB := takeSmallest_eq_self (by rw [hGB]; exact hshiftB)
  have hα_props := caseTwoAlpha_of_rev_prefix A hmn hdm SL_rev resL.2
    (hSL_eq ▸ hGL.1) (hSL_eq ▸ hGL.2.2)
  have hβ_props := caseTwoBeta_of_prefix A hmn hdm SR resR.2
    (hSR_eq ▸ hGR.1) (hSR_eq ▸ hGR.2.2)
  have hα_eq : α_alg = caseTwoAlpha A m d k := hα_props.1
  have hβ_eq : β_alg = caseTwoBeta A m d k := hβ_props.1
  have hiff_check (i : Fin Mpos) (hbounds : α_alg ≤ i.1 ∧ i.1 + m - 1 ≤ β_alg) :
      matchesAt A B i.1 (by omega) ↔
        ∀ r ∈ caseTwoCheckSet hdm i.1 LA LB,
          charMatch (A ⟨i.1 + r.1, by omega⟩) (B r) := by
    have hLA_cover : ∀ j : Fin (m - d), shiftBit A d ⟨i.1 + j.1, by omega⟩ = true →
        (⟨i.1 + j.1, by omega⟩ : Fin (n - d)) ∈ LA := by
      intro j hbit
      set t : Fin (n - d) := ⟨i.1 + j.1, by omega⟩
      have ht_val : t.1 = i.1 + j.1 := rfl
      by_cases h1 : t.1 + d < m
      · exact mem_union_left _ (mem_union_left _ (hα_props.2 t (by omega) h1 hbit))
      · by_cases h2 : t.1 < m - 1
        · refine mem_union_left _ (mem_union_right _ ?_)
          exact mem_image.mpr ⟨⟨t.1 - (m - d), by omega⟩, mem_univ _, Fin.ext (by dsimp; omega)⟩
        · exact mem_union_right _ (hβ_props.2 t (by omega) (by omega) hbit)
    have hLB_cover : ∀ j : Fin (m - d), shiftBit B d j = true → j ∈ LB := by
      intro j hj; rw [hLB_eq, hGB]; exact mem_filter.mpr ⟨mem_univ j, hj⟩
    rw [matchesAt_iff_of_supersets A B hd1 hdm.le (by omega) LA LB hLA_cover hLB_cover]
    constructor
    · rintro ⟨h1, h2, h3⟩ r hr
      unfold caseTwoCheckSet at hr
      simp only [mem_union, mem_image, mem_univ, true_and, mem_attach, Subtype.exists,
        mem_filter] at hr
      rcases hr with ((⟨j, rfl⟩ | ⟨t, ⟨htLA, ht1, ht2⟩, rfl⟩) | ⟨t, ⟨htLA, ht1, ht2⟩, rfl⟩) |
        (⟨j, hjLB, rfl⟩ | ⟨j, hjLB, rfl⟩)
      · exact h1 j
      · have hp := (h2 t htLA ht1 ht2).1
        have hidx : (⟨i.1 + (t.1 - i.1), by omega⟩ : Fin n) = ⟨t.1, by omega⟩ :=
          Fin.ext (by dsimp; omega)
        rwa [hidx]
      · have hp := (h2 t htLA ht1 ht2).2
        have hidx : (⟨i.1 + (t.1 - i.1 + d), by omega⟩ : Fin n) = ⟨t.1 + d, by omega⟩ :=
          Fin.ext (by dsimp; omega)
        rwa [hidx]
      · exact (h3 j hjLB).1
      · have hp := (h3 j hjLB).2
        have hidx : (⟨i.1 + (j.1 + d), by omega⟩ : Fin n) = ⟨i.1 + j.1 + d, by omega⟩ :=
          Fin.ext (by dsimp; omega)
        rwa [hidx]
    · intro hall
      refine ⟨?_, ?_, ?_⟩
      · intro j
        exact hall ⟨j.1, by omega⟩ (by
          unfold caseTwoCheckSet
          exact mem_union_left _ (mem_union_left _ (mem_union_left _
            (mem_image.mpr ⟨j, mem_univ _, rfl⟩))))
      · intro t htLA ht1 ht2
        refine ⟨?_, ?_⟩
        · have hr := hall ⟨t.1 - i.1, by omega⟩ (by
            unfold caseTwoCheckSet
            refine mem_union_left _ (mem_union_left _ (mem_union_right _ ?_))
            exact mem_image.mpr ⟨⟨t, mem_filter.mpr ⟨htLA, ht1, ht2⟩⟩, mem_attach _ _, rfl⟩)
          have hidx : (⟨i.1 + (t.1 - i.1), by omega⟩ : Fin n) = ⟨t.1, by omega⟩ :=
            Fin.ext (by dsimp; omega)
          rwa [hidx] at hr
        · have hr := hall ⟨t.1 - i.1 + d, by omega⟩ (by
            unfold caseTwoCheckSet
            refine mem_union_left _ (mem_union_right _ ?_)
            exact mem_image.mpr ⟨⟨t, mem_filter.mpr ⟨htLA, ht1, ht2⟩⟩, mem_attach _ _, rfl⟩)
          have hidx : (⟨i.1 + (t.1 - i.1 + d), by omega⟩ : Fin n) = ⟨t.1 + d, by omega⟩ :=
            Fin.ext (by dsimp; omega)
          rwa [hidx] at hr
      · intro j hjLB
        refine ⟨?_, ?_⟩
        · exact hall ⟨j.1, by omega⟩ (by
            unfold caseTwoCheckSet
            exact mem_union_right _ (mem_union_left _ (mem_image.mpr ⟨j, hjLB, rfl⟩)))
        · have hr := hall ⟨j.1 + d, by omega⟩ (by
            unfold caseTwoCheckSet
            exact mem_union_right _ (mem_union_right _ (mem_image.mpr ⟨j, hjLB, rfl⟩)))
          have hidx : (⟨i.1 + (j.1 + d), by omega⟩ : Fin n) = ⟨i.1 + j.1 + d, by omega⟩ :=
            Fin.ext (by dsimp; omega)
          rwa [hidx] at hr
  let B_pos : Fin Mpos →
      ValueAlg (Fin n ⊕ Fin m) (Option Alph) (alphBits Alph) (alphEnc Alph) Bool :=
    fun i =>
      if α_alg ≤ i.1 ∧ i.1 + m - 1 ≤ β_alg then
        verifyCheckSetAlg (show 0 < m by omega) i.1 (by omega)
          (caseTwoCheckSet hdm i.1 LA LB) ε_in
      else ValueAlg.pure false
  obtain ⟨hbad4, hcomp4⟩ := searchSubroutine_spec hMpos B_pos (δ := δ / 4) (by positivity)
    (by linarith) (inputTable A B)
  refine ⟨?_, ?_⟩
  · intro hmatch
    obtain ⟨i, hi⟩ := (hasWildcardMatch_iff_fin hmn A B).mp hmatch
    have hmb := caseTwo_match_bounds A B hnm hd1 hdm hwc hshiftB (by omega) hi
    have hbounds : α_alg ≤ i.1 ∧ i.1 + m - 1 ≤ β_alg := ⟨hα_eq ▸ hmb.1, hβ_eq ▸ hmb.2.1⟩
    have hgood_i : (1 / 2 : ℝ) ≤ (B_pos i).prob (inputTable A B) (· = true) := by
      dsimp only [B_pos]
      rw [ite_eq_left hbounds, (verifyCheckSetAlg_spec (show 0 < m by omega) i.1 (by omega) _
        hε0 hε1 A B).1 ((hiff_check i hbounds).mp hi)]
      norm_num
    have hnone := hcomp4 ⟨i, hgood_i⟩
    rw [ValueAlg.prob_map]
    have hc := ValueAlg.prob_compl (searchSubroutine Mpos hMpos B_pos (δ / 4))
      (inputTable A B) (· = none)
    have hcongr := ValueAlg.prob_congr (searchSubroutine Mpos hMpos B_pos (δ / 4))
      (inputTable A B) (P := fun o => o.isSome = true) (Q := fun o => ¬ o = none)
      (fun o => by cases o <;> simp)
    linarith
  · intro hnomatch
    rw [ValueAlg.prob_map]
    have hcongr := ValueAlg.prob_congr (searchSubroutine Mpos hMpos B_pos (δ / 4))
      (inputTable A B) (P := fun o => o.isSome = true)
      (Q := fun o => ∃ i, o = some i ∧ True) (fun o => by cases o <;> simp)
    have hle := hbad4 (fun _ => True) ε_in hε0.le fun i _ => by
      dsimp only [B_pos]
      split_ifs with hbounds
      · have hnot_all : ¬ ∀ r ∈ caseTwoCheckSet hdm i.1 LA LB,
            charMatch (A ⟨i.1 + r.1, by omega⟩) (B r) := by
          intro hall
          exact hnomatch ⟨i.1, by omega, (hiff_check i hbounds).mpr hall⟩
        push Not at hnot_all
        exact (verifyCheckSetAlg_spec (show 0 < m by omega) i.1 (by omega) _
          hε0 hε1 A B).2 hnot_all
      · simp [hε0.le]
    linarith [innerErrBudget_mul_le Mpos (show 0 < δ / 4 by positivity)]

/-- **Specification of `caseTwoAlg`**: under Case 2 (`n < 2 * m`, `2 ≤ k < m`, `1 ≤ d < k`,
`totalWildcards A B ≤ k`, `shiftSum B d ≤ 6 * k`), decides `HasWildcardMatch A B` with error at
most `δ`. -/
theorem caseTwoAlg_spec {n m k d : ℕ} (hmn : m ≤ n) (hnm : n < 2 * m)
    (hk2 : 2 ≤ k) (hkm : k < m) (hd1 : 1 ≤ d) (hdk : d < k)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (A : Fin n → Option Alph) (B : Fin m → Option Alph)
    (hwc : totalWildcards A B ≤ k) (hshiftB : shiftSum B d ≤ 6 * k) :
    (HasWildcardMatch A B →
      1 - δ ≤ (caseTwoAlg (Alph := Alph) hmn hnm hk2 hkm hd1 hdk δ).prob
        (inputTable A B) (· = true)) ∧
    (¬ HasWildcardMatch A B →
      (caseTwoAlg (Alph := Alph) hmn hnm hk2 hkm hd1 hdk δ).prob
        (inputTable A B) (· = true) ≤ δ) := by
  have : Nonempty (Fin n ⊕ Fin m) := ⟨Sum.inr ⟨0, by omega⟩⟩
  set L := 8 * k + 1
  have hL : 0 < L := by omega
  have hmd : 0 < m - d := by omega
  let rLen := (n - d) - (m - 1)
  let GoodL : Finset (Fin (m - d)) × Fin (m - d + 1) → Prop := fun (S, hi) =>
    S = (univ.filter fun j : Fin (m - d) =>
      shiftBit A d ⟨m - d - 1 - j.1, by omega⟩ = true ∧ j.1 < hi.1) ∧
    S.card ≤ 2 * L ∧ (hi.1 = m - d ∨ L ≤ S.card)
  let GoodR : Finset (Fin rLen) × Fin (rLen + 1) → Prop := fun (S, hi) =>
    S = (univ.filter fun j : Fin rLen =>
      shiftBit A d ⟨m - 1 + j.1, by omega⟩ = true ∧ j.1 < hi.1) ∧
    S.card ≤ 2 * L ∧ (hi.1 = rLen ∨ L ≤ S.card)
  let GoodB : Finset (Fin (m - d)) → Prop := fun LB =>
    LB = univ.filter fun j : Fin (m - d) => shiftBit B d j = true
  -- Probabilities of GoodL, GoodR, GoodB are each `≥ 1 - δ / 4`.
  have hGoodL : 1 - δ / 4 ≤
      (listFirstMarked2 (enc := alphEnc Alph) hmd
        (fun j : Fin (m - d) => Sum.inl ⟨m - d - 1 - j.1, by omega⟩)
        (fun j : Fin (m - d) => Sum.inl ⟨m - d - 1 - j.1 + d, by omega⟩)
        (fun _ d₁ d₂ => shiftPairBool d₁ d₂) L hL (δ / 4)).prob (inputTable A B) GoodL := by
    have h := listFirstMarked2_spec (ι := Fin n ⊕ Fin m) (enc := alphEnc Alph) hmd
      (fun j : Fin (m - d) => Sum.inl ⟨m - d - 1 - j.1, by omega⟩)
      (fun j : Fin (m - d) => Sum.inl ⟨m - d - 1 - j.1 + d, by omega⟩)
      (fun _ d₁ d₂ => shiftPairBool d₁ d₂) hL (δ := δ / 4) (by positivity) (by linarith)
      (inputTable A B)
    have hmono := ValueAlg.prob_mono
      (listFirstMarked2 (enc := alphEnc Alph) hmd
        (fun j : Fin (m - d) => Sum.inl ⟨m - d - 1 - j.1, by omega⟩)
        (fun j : Fin (m - d) => Sum.inl ⟨m - d - 1 - j.1 + d, by omega⟩)
        (fun _ d₁ d₂ => shiftPairBool d₁ d₂) L hL (δ / 4))
      (inputTable A B)
      (P := fun (S, hi) =>
        S = (univ.filter fun q : Fin (m - d) =>
          shiftPairBool (inputTable A B (Sum.inl ⟨m - d - 1 - q.1, by omega⟩))
            (inputTable A B (Sum.inl ⟨m - d - 1 - q.1 + d, by omega⟩)) = true ∧ q.1 < hi.1) ∧
        S.card ≤ 2 * L ∧ (hi.1 = m - d ∨ L ≤ S.card))
      (Q := GoodL) fun ⟨S, hi⟩ hS => by
      have hfilt : (univ.filter fun q : Fin (m - d) =>
          shiftPairBool (inputTable A B (Sum.inl ⟨m - d - 1 - q.1, by omega⟩))
            (inputTable A B (Sum.inl ⟨m - d - 1 - q.1 + d, by omega⟩)) = true ∧ q.1 < hi.1) =
          (univ.filter fun j : Fin (m - d) =>
            shiftBit A d ⟨m - d - 1 - j.1, by omega⟩ = true ∧ j.1 < hi.1) := by
        ext j
        simp only [mem_filter, mem_univ, true_and, inputTable_inl, shiftPairBool_eq_true_iff,
          shiftBit_eq_true_iff]
      exact ⟨hfilt ▸ hS.1, hS.2.1, hS.2.2⟩
    linarith
  have hGoodR : 1 - δ / 4 ≤
      (if hr : 0 < rLen then
        listFirstMarked2 (enc := alphEnc Alph) hr
          (fun j : Fin rLen => Sum.inl ⟨m - 1 + j.1, by omega⟩)
          (fun j : Fin rLen => Sum.inl ⟨m - 1 + j.1 + d, by omega⟩)
          (fun _ d₁ d₂ => shiftPairBool d₁ d₂) L hL (δ / 4)
      else ValueAlg.pure (∅, ⟨0, Nat.succ_pos _⟩)).prob (inputTable A B) GoodR := by
    split_ifs with hr
    · have h := listFirstMarked2_spec (ι := Fin n ⊕ Fin m) (enc := alphEnc Alph) hr
        (fun j : Fin rLen => Sum.inl ⟨m - 1 + j.1, by omega⟩)
        (fun j : Fin rLen => Sum.inl ⟨m - 1 + j.1 + d, by omega⟩)
        (fun _ d₁ d₂ => shiftPairBool d₁ d₂) hL (δ := δ / 4) (by positivity) (by linarith)
        (inputTable A B)
      have hmono := ValueAlg.prob_mono
        (listFirstMarked2 (enc := alphEnc Alph) hr
          (fun j : Fin rLen => Sum.inl ⟨m - 1 + j.1, by omega⟩)
          (fun j : Fin rLen => Sum.inl ⟨m - 1 + j.1 + d, by omega⟩)
          (fun _ d₁ d₂ => shiftPairBool d₁ d₂) L hL (δ / 4))
        (inputTable A B)
        (P := fun (S, hi) =>
          S = (univ.filter fun q : Fin rLen =>
            shiftPairBool (inputTable A B (Sum.inl ⟨m - 1 + q.1, by omega⟩))
              (inputTable A B (Sum.inl ⟨m - 1 + q.1 + d, by omega⟩)) = true ∧ q.1 < hi.1) ∧
          S.card ≤ 2 * L ∧ (hi.1 = rLen ∨ L ≤ S.card))
        (Q := GoodR) fun ⟨S, hi⟩ hS => by
        have hfilt : (univ.filter fun q : Fin rLen =>
            shiftPairBool (inputTable A B (Sum.inl ⟨m - 1 + q.1, by omega⟩))
              (inputTable A B (Sum.inl ⟨m - 1 + q.1 + d, by omega⟩)) = true ∧ q.1 < hi.1) =
            (univ.filter fun j : Fin rLen =>
              shiftBit A d ⟨m - 1 + j.1, by omega⟩ = true ∧ j.1 < hi.1) := by
          ext j
          simp only [mem_filter, mem_univ, true_and, inputTable_inl, shiftPairBool_eq_true_iff,
            shiftBit_eq_true_iff]
        exact ⟨hfilt ▸ hS.1, hS.2.1, hS.2.2⟩
      linarith
    · have hr0 : rLen = 0 := by omega
      have hg : GoodR (∅, ⟨0, Nat.succ_pos _⟩) := by
        refine ⟨?_, by simp, Or.inl hr0.symm⟩
        ext j; exact (Nat.not_lt_zero j.1 (hr0 ▸ j.2)).elim
      simp only [ValueAlg.prob_pure, hg, ↓reduceIte]; linarith
  have hGoodB : 1 - δ / 4 ≤
      (listAllMarked2 (enc := alphEnc Alph) hmd
        (fun j : Fin (m - d) => Sum.inr ⟨j.1, by omega⟩)
        (fun j : Fin (m - d) => Sum.inr ⟨j.1 + d, by omega⟩)
        (fun _ d₁ d₂ => shiftPairBool d₁ d₂) (6 * k) (δ / 4)).prob (inputTable A B) GoodB := by
    have hfilt : (univ.filter fun j : Fin (m - d) =>
        shiftPairBool (inputTable A B (Sum.inr ⟨j.1, by omega⟩))
          (inputTable A B (Sum.inr ⟨j.1 + d, by omega⟩)) = true) =
        univ.filter fun j : Fin (m - d) => shiftBit B d j = true := by
      ext j
      simp only [mem_filter, mem_univ, true_and, inputTable_inr, shiftPairBool_eq_true_iff,
        shiftBit_eq_true_iff]
    have hcard : (univ.filter fun j : Fin (m - d) =>
        shiftPairBool (inputTable A B (Sum.inr ⟨j.1, by omega⟩))
          (inputTable A B (Sum.inr ⟨j.1 + d, by omega⟩)) = true).card ≤ 6 * k := by
      rw [hfilt]; exact hshiftB
    have h := listAllMarked2_spec (ι := Fin n ⊕ Fin m) (enc := alphEnc Alph) hmd
      (fun j : Fin (m - d) => Sum.inr ⟨j.1, by omega⟩)
      (fun j : Fin (m - d) => Sum.inr ⟨j.1 + d, by omega⟩)
      (fun _ d₁ d₂ => shiftPairBool d₁ d₂) (K := 6 * k) (δ := δ / 4) (by positivity) (by linarith)
      (inputTable A B) hcard
    refine h.trans (ValueAlg.prob_mono _ _ (Q := GoodB) fun LB hLB => ?_)
    dsimp only [GoodB]; rwa [hfilt] at hLB
  -- Combine all 4 stages via `ValueAlg.prob_bind_ge` / `ValueAlg.prob_bind_le`!
  refine ⟨?_, ?_⟩
  · intro hmatch
    unfold caseTwoAlg
    have hb3 (resL) (hGL : GoodL resL) (resR) (hGR : GoodR resR) :=
      ValueAlg.prob_bind_ge _ _ (inputTable A B) GoodB (· = true)
        (ε₁ := δ / 4) (ε₂ := δ / 4) (by positivity) hGoodB
        (fun rawLB hGB => (caseTwoStage4_spec hmn hnm hk2 hkm hd1 hdk hδ0 hδ1 A B hwc hshiftB
          resL hGL resR hGR rawLB hGB).1 hmatch)
    have hb2 (resL) (hGL : GoodL resL) :=
      ValueAlg.prob_bind_ge _ _ (inputTable A B) GoodR (· = true)
        (ε₁ := δ / 4) (ε₂ := δ / 4 + δ / 4) (by positivity) hGoodR (hb3 resL hGL)
    have hb1 := ValueAlg.prob_bind_ge _ _ (inputTable A B) GoodL (· = true)
      (ε₁ := δ / 4) (ε₂ := δ / 4 + (δ / 4 + δ / 4)) (by positivity) hGoodL hb2
    linarith
  · intro hnomatch
    unfold caseTwoAlg
    have hb3 (resL) (hGL : GoodL resL) (resR) (hGR : GoodR resR) :=
      ValueAlg.prob_bind_le _ _ (inputTable A B) GoodB (· = true)
        (ε₁ := δ / 4) (ε₂ := δ / 4) (by positivity) hGoodB
        (fun rawLB hGB => (caseTwoStage4_spec hmn hnm hk2 hkm hd1 hdk hδ0 hδ1 A B hwc hshiftB
          resL hGL resR hGR rawLB hGB).2 hnomatch)
    have hb2 (resL) (hGL : GoodL resL) :=
      ValueAlg.prob_bind_le _ _ (inputTable A B) GoodR (· = true)
        (ε₁ := δ / 4) (ε₂ := δ / 4 + δ / 4) (by positivity) hGoodR (hb3 resL hGL)
    have hb1 := ValueAlg.prob_bind_le _ _ (inputTable A B) GoodL (· = true)
      (ε₁ := δ / 4) (ε₂ := δ / 4 + (δ / 4 + δ / 4)) (by positivity) hGoodL hb2
    linarith

end CaseTwoSubroutine

end Papers.arxiv_2507_13885
