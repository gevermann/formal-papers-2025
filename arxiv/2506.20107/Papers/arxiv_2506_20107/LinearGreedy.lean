module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hiroki Shibata, Yuto Nakashima, Yutaro
   Yamaguchi, Shunsuke Inenaga, "LZBE: an LZ-style compressor supporting $O(\log n)$-time random
   access", arXiv:2506.20107, https://arxiv.org/abs/2506.20107. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2506_20107.Greedy
public import CslibFrontier.Foundations.Data.List.CommonPrefix
public import CslibFrontier.Algorithms.Lean.SuffixArray.Basic
public import CslibFrontier.Algorithms.Lean.SuffixArray.Kasai
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Order.Lattice.Nat

/-!
# Section 4: Linear-Time Computation of the Greedy LZSE Factorization

This module formalizes Section 4 of `arXiv:2506.20107` (`main.tex:377-449`):

* Extended factors `E_i` (`rawExtendedFactor`, `isExtendedActive`, `extendedFactors`,
  `main.tex:384-393`).
* Lemma `lem:extended_factor_distinct` (`extendedFactor_ne_of_add_one_lt`,
  `count_extendedFactors_le_two`, `main.tex:396-407`): every string appears at most twice among
  the active extended factors.
* The leftmost-source extended-factor prefix lemma (`extendedFactor_isPrefix_of_leftmost_copy`,
  `main.tex:409-420`).
* The marked-extended-factor greedy algorithm (`markedGreedyLZSE`, `main.tex:422-444`), its exact
  equivalence with `greedyLZSE` (`markedGreedyLZSE_eq_greedyLZSE`), and its `O(n)` operation
  bound (`markedGreedyOps_le`, `≤ 3 * T.length`).
* The LCP-array range-minimum identity (`lcpLen_eq_finset_inf'_lcpArray`,
  `lcpLen_eq_finset_inf'_kasai`, `main.tex:445-448`) using `CslibFrontier`.
-/

namespace Papers.arxiv_2506_20107

open Cslib.Algorithms.Lean.SuffixArray

public section

variable {α : Type*}

/-! ## Extended Factors (`main.tex:384-420`) -/

section ExtendedFactors

variable [DecidableEq α]

/-- Recursive definition of extended factors `E_i` (`main.tex:388-391`):
`E_i = F_i F_{i+1}` if `F_i ∈ {E_0, ..., E_{i-1}}`, and `E_i = F_i` otherwise. -/
def rawExtendedFactor (F : LZSEFactorization α) (i : ℕ) : List α :=
  let prev := (List.range i).attach.any fun (x : { j // j ∈ List.range i }) ↦
    have : x.1 < i := List.mem_range.mp x.2
    decide (rawExtendedFactor F x.1 = F.factorStr i)
  if prev then F.factorStr i ++ F.factorStr (i + 1) else F.factorStr i
termination_by i

theorem rawExtendedFactor_eq_ite (F : LZSEFactorization α) (i : ℕ) :
    rawExtendedFactor F i =
      if ∃ j < i, rawExtendedFactor F j = F.factorStr i then
        F.factorStr i ++ F.factorStr (i + 1)
      else
        F.factorStr i := by
  rw [rawExtendedFactor]
  by_cases h : ∃ j < i, rawExtendedFactor F j = F.factorStr i
  · have hb : ((List.range i).attach.any fun (x : { j // j ∈ List.range i }) ↦
        decide (rawExtendedFactor F x.1 = F.factorStr i)) = true := by
      rw [List.any_eq_true]
      rcases h with ⟨j, hj, heq⟩
      exact ⟨⟨j, List.mem_range.mpr hj⟩, List.mem_attach _ _, decide_eq_true heq⟩
    simp only [h, hb, ↓reduceIte]
  · have hb : ((List.range i).attach.any fun (x : { j // j ∈ List.range i }) ↦
        decide (rawExtendedFactor F x.1 = F.factorStr i)) = false := by
      rw [Bool.eq_false_iff]
      intro ht
      rw [List.any_eq_true] at ht
      rcases ht with ⟨⟨j, hj⟩, _, heq⟩
      exact h ⟨j, List.mem_range.mp hj, of_decide_eq_true heq⟩
    simp only [h, hb, Bool.false_eq_true, ↓reduceIte]

/-- Active extended-factor indices in `F` (`main.tex:386-393`): all `i < F.size` except that the
last index `i = F.size - 1` is excluded if `F_i ∈ {E_0, ..., E_{i-1}}`. -/
@[expose] def isExtendedActive (F : LZSEFactorization α) (i : ℕ) : Prop :=
  i < F.size ∧ (i + 1 < F.size ∨ ∀ j < i, rawExtendedFactor F j ≠ F.factorStr i)

instance instDecidableIsExtendedActive (F : LZSEFactorization α) (i : ℕ) :
    Decidable (isExtendedActive F i) := by
  have hiff : isExtendedActive F i ↔
      (i < F.size ∧
        (i + 1 < F.size ∨ ∀ j ∈ List.range i, rawExtendedFactor F j ≠ F.factorStr i)) := by
    simp only [isExtendedActive, List.mem_range]
  exact decidable_of_iff _ hiff.symm

/-- The multiset (as a list) of active extended factors `E` of `F` (`main.tex:386-393`). -/
def extendedFactors (F : LZSEFactorization α) : List (List α) :=
  ((List.range F.size).filter (fun i ↦ decide (isExtendedActive F i))).map (rawExtendedFactor F)

theorem rawExtendedFactor_take (F : LZSEFactorization α) (k : ℕ) {i : ℕ}
    (hi : i + 1 < min k F.size) :
    rawExtendedFactor (F.take k) i = rawExtendedFactor F i := by
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    rw [rawExtendedFactor_eq_ite, rawExtendedFactor_eq_ite]
    have hfi : (F.take k).factorStr i = F.factorStr i := F.factorStr_take_of_lt k (by omega)
    have hfi1 : (F.take k).factorStr (i + 1) = F.factorStr (i + 1) :=
      F.factorStr_take_of_lt k hi
    have hiff : (∃ j < i, rawExtendedFactor (F.take k) j = (F.take k).factorStr i) ↔
        (∃ j < i, rawExtendedFactor F j = F.factorStr i) := by
      constructor <;> rintro ⟨j, hj, heq⟩
      · exact ⟨j, hj, by rw [← ih j hj (by omega), heq, hfi]⟩
      · exact ⟨j, hj, by rw [ih j hj (by omega), heq, hfi]⟩
    split_ifs with h1 h2 h2
    · rw [hfi, hfi1]
    · exact (h2 (hiff.mp h1)).elim
    · exact (h1 (hiff.mpr h2)).elim
    · exact hfi

/-- Every active extended factor `E_i` equals a valid factor concatenation `F_i` or `F_i F_{i+1}`
lying strictly inside `F`. -/
theorem rawExtendedFactor_eq_concatRange {F : LZSEFactorization α} {i : ℕ}
    (hact : isExtendedActive F i) :
    ∃ r, i ≤ r ∧ r ≤ i + 1 ∧ r < F.size ∧ rawExtendedFactor F i = F.concatRange i r := by
  rw [rawExtendedFactor_eq_ite]
  split_ifs with h
  · rcases hact with ⟨_, hlt | hno⟩
    · exact ⟨i + 1, Nat.le_succ i, le_rfl, hlt, (F.concatRange_two i).symm⟩
    · rcases h with ⟨j, hj, heq⟩
      exact (hno j hj heq).elim
  · exact ⟨i, le_rfl, Nat.le_succ i, hact.1, (F.concatRange_self i).symm⟩

/-- Lemma `lem:extended_factor_distinct` (key claim, `main.tex:400-406`):
in a greedy LZSE factorization, any two non-consecutive active extended factors are distinct. -/
theorem extendedFactor_ne_of_add_one_lt {F : LZSEFactorization α} (hg : IsGreedyLZSE F)
    {i j : ℕ} (hij : i + 1 < j) (hact : isExtendedActive F j) :
    rawExtendedFactor F i ≠ rawExtendedFactor F j := by
  intro heq
  have hj_lt : j < F.size := hact.1
  have hact_i : isExtendedActive F i := ⟨by omega, Or.inl (by omega)⟩
  rcases rawExtendedFactor_eq_concatRange hact_i with ⟨ri, hiri, hri1, _, hEi⟩
  rw [rawExtendedFactor_eq_ite F j] at heq
  split_ifs at heq with hex
  · rcases hact with ⟨hj, hj1 | hno⟩
    · have hpref : F.concatRange i ri <+: F.expand.drop (F.posL j) := by
        rw [← hEi, heq, ← F.concatRange_two j]
        exact F.concatRange_isPrefix_drop (Nat.le_succ j) hj1
      have hmax := (hg j hj).1 i ri hiri (by omega) hpref
      rw [← hEi, heq, List.length_append] at hmax
      have hpos : 0 < F.factorLen (j + 1) := F.factorLen_pos hj1
      simp only [LZSEFactorization.factorLen_eq_length_factorStr] at hmax hpos
      omega
    · rcases hex with ⟨j', hj', heq'⟩
      exact hno j' hj' heq'
  · exact hex ⟨i, by omega, heq⟩

private theorem list_count_map_eq_length_filter {β γ : Type*} [BEq γ] [LawfulBEq γ] [DecidableEq γ]
    (l : List β) (f : β → γ) (y : γ) :
    (l.map f).count y = (l.filter (fun x ↦ decide (f x = y))).length := by
  induction l with
  | nil => simp
  | cons a as ih =>
    simp only [List.map_cons, List.count_cons, List.filter_cons]
    by_cases h : f a = y
    · simp only [h, beq_self_eq_true, decide_true, ↓reduceIte, List.length_cons, ih]
    · have hb : (f a == y) = false := beq_false_of_ne h
      simp only [hb, h, decide_false, Bool.false_eq_true, ↓reduceIte, Nat.add_zero, ih]

/-- Lemma `lem:extended_factor_distinct` (`main.tex:396-407`):
every string occurs at most twice among the active extended factors `E`. -/
theorem count_extendedFactors_le_two {F : LZSEFactorization α} (hg : IsGreedyLZSE F)
    (w : List α) : (extendedFactors F).count w ≤ 2 := by
  rw [extendedFactors, list_count_map_eq_length_filter]
  set idx := ((List.range F.size).filter (fun i ↦ decide (isExtendedActive F i))).filter
    (fun i ↦ decide (rawExtendedFactor F i = w))
  have hnodup : idx.Nodup := (List.nodup_range.filter _).filter _
  have hmem : ∀ i ∈ idx, isExtendedActive F i ∧ rawExtendedFactor F i = w := by
    intro i hi
    simp only [idx, List.mem_filter, List.mem_range, decide_eq_true_eq] at hi
    exact ⟨hi.1.2, hi.2⟩
  have hclose : ∀ i ∈ idx, ∀ j ∈ idx, i ≤ j → j ≤ i + 1 := by
    intro i hi j hj hij
    by_contra hgt
    push Not at hgt
    have hi' := hmem i hi
    have hj' := hmem j hj
    exact extendedFactor_ne_of_add_one_lt hg (by omega) hj'.1 (hi'.2.trans hj'.2.symm)
  by_contra hgt
  push Not at hgt
  let a := idx[0]'(by omega)
  let b := idx[1]'(by omega)
  let c := idx[2]'(by omega)
  have ha : a ∈ idx := List.getElem_mem _
  have hb : b ∈ idx := List.getElem_mem _
  have hc : c ∈ idx := List.getElem_mem _
  have hab : a ≠ b := fun h ↦ by
    have := (List.nodup_iff_injective_getElem.mp hnodup)
      (a₁ := ⟨0, by omega⟩) (a₂ := ⟨1, by omega⟩) h
    simp at this
  have hac : a ≠ c := fun h ↦ by
    have := (List.nodup_iff_injective_getElem.mp hnodup)
      (a₁ := ⟨0, by omega⟩) (a₂ := ⟨2, by omega⟩) h
    simp at this
  have hbc : b ≠ c := fun h ↦ by
    have := (List.nodup_iff_injective_getElem.mp hnodup)
      (a₁ := ⟨1, by omega⟩) (a₂ := ⟨2, by omega⟩) h
    simp at this
  have hab1 : a ≤ b → b ≤ a + 1 := hclose a ha b hb
  have hba1 : b ≤ a → a ≤ b + 1 := hclose b hb a ha
  have hac1 : a ≤ c → c ≤ a + 1 := hclose a ha c hc
  have hca1 : c ≤ a → a ≤ c + 1 := hclose c hc a ha
  have hbc1 : b ≤ c → c ≤ b + 1 := hclose b hb c hc
  have hcb1 : c ≤ b → b ≤ c + 1 := hclose c hc b hb
  omega

/-- Second Lemma of Section 4 (`main.tex:409-420`):
if `F_k` is a copy factor in a leftmost-greedy LZSE factorization with leftmost source `F_l ⋯ F_r`,
then `E_l` is active in the prefix `F.take k` and `E_l` is a prefix of `F_k`. -/
theorem extendedFactor_isPrefix_of_leftmost_copy {F : LZSEFactorization α}
    (hlg : IsLeftmostGreedyLZSE F) {k l r : ℕ} (hk : k < F.size)
    (hc : F.factors[k]'hk = .copy l r) :
    isExtendedActive (F.take k) l ∧ rawExtendedFactor (F.take k) l <+: F.factorStr k := by
  have hlr : l ≤ r ∧ r < k := by
    have := F.valid k hk
    rwa [hc] at this
  have hsz : (F.take k).size = k := by
    rw [LZSEFactorization.size_take, Nat.min_eq_left (le_of_lt hk)]
  have hfk : F.factorStr k = F.concatRange l r := F.factorStr_copy hk hc
  have hno_earlier_eq : ∀ j < l, rawExtendedFactor (F.take k) j ≠ F.factorStr k := by
    intro j hj heq
    have hact_j : isExtendedActive (F.take k) j :=
      ⟨by rw [hsz]; omega, Or.inl (by rw [hsz]; omega)⟩
    rcases rawExtendedFactor_eq_concatRange hact_j with ⟨rj, hjrj, _, hrj_lt, hEj⟩
    rw [hsz] at hrj_lt
    have hcr : (F.take k).concatRange j rj = F.concatRange j rj :=
      F.concatRange_take k hjrj (by omega)
    have hEq' : F.concatRange j rj = F.factorStr k := by rw [← hcr, ← hEj, heq]
    have hpref : F.concatRange j rj <+: F.expand.drop (F.posL k) := by
      rw [hEq']
      exact F.factorStr_isPrefix_drop hk
    have hlen : (F.concatRange j rj).length = F.factorLen k := by
      rw [hEq']; rfl
    have hle := hlg.2 k hk l r hc j rj hjrj hrj_lt hpref hlen
    omega
  by_cases hlt : l < r
  · have hact : isExtendedActive (F.take k) l :=
      ⟨by rw [hsz]; omega, Or.inl (by rw [hsz]; omega)⟩
    refine ⟨hact, ?_⟩
    rw [rawExtendedFactor_eq_ite]
    have hfl : (F.take k).factorStr l = F.factorStr l := F.factorStr_take_of_lt k (by omega)
    have hfl1 : (F.take k).factorStr (l + 1) = F.factorStr (l + 1) :=
      F.factorStr_take_of_lt k (by omega)
    split_ifs
    · rw [hfl, hfl1, ← F.concatRange_two l, hfk]
      exact F.concatRange_prefix_of_le (Nat.le_succ l) (by omega)
    · rw [hfl, ← F.concatRange_self l, hfk]
      exact F.concatRange_prefix_of_le le_rfl hlr.1
  · have heq_lr : l = r := by omega
    subst heq_lr
    rw [F.concatRange_self] at hfk
    have hfl : (F.take k).factorStr l = F.factorStr l := F.factorStr_take_of_lt k (by omega)
    have hnot : ∀ j < l, rawExtendedFactor (F.take k) j ≠ (F.take k).factorStr l := by
      intro j hj heq
      exact hno_earlier_eq j hj (by rw [heq, hfl, hfk])
    have hact : isExtendedActive (F.take k) l := ⟨by rw [hsz]; omega, Or.inr hnot⟩
    refine ⟨hact, ?_⟩
    rw [rawExtendedFactor_eq_ite]
    split_ifs with hex
    · rcases hex with ⟨j, hj, heq⟩
      exact (hnot j hj heq).elim
    · rw [hfl, hfk]

/-! ## Marked-Extended-Factor Greedy Algorithm (`main.tex:379-381, 422-444`) -/

/-- Compute the largest factor index `r < F.size` with `l ≤ r` such that `F_l ⋯ F_r` is a prefix
of `T.drop p` using one LCP query (`List.lcpLen`) and one `F.rel` lookup (`main.tex:433-436`). -/
def extendFromFactor (F : LZSEFactorization α) (T : List α) (p l : ℕ) : ℕ :=
  let d := min (List.lcpLen (T.drop p) (T.drop (F.posL l))) (p - F.posL l)
  if F.posL l + d = p then F.size - 1
  else (F.rel (F.posL l + d)).1 - 1

theorem extendFromFactor_spec {F : LZSEFactorization α} {T : List α} {p l : ℕ}
    (hpref : F.expand = T.take p) (hp : p ≤ T.length) (hl : l < F.size)
    (hmatch : F.factorStr l <+: T.drop p) :
    let r := extendFromFactor F T p l
    l ≤ r ∧ r < F.size ∧ F.concatRange l r <+: T.drop p ∧
    ∀ r', l ≤ r' → r' < F.size → F.concatRange l r' <+: T.drop p → r' ≤ r := by
  have hp_eq : F.expand.length = p := by rw [hpref, List.length_take, Nat.min_eq_left hp]
  have hposL_lt : F.posL l < p := by
    rw [← hp_eq, ← F.posL_size]
    exact F.posL_strictMono_on hl le_rfl
  have hcr_take : ∀ r', l ≤ r' → r' < F.size →
      F.concatRange l r' = (T.drop (F.posL l)).take (F.posR r' - F.posL l) := by
    intro r' hlr' hr'
    have hposR' : F.posR r' ≤ p := by
      rw [← hp_eq, ← F.posL_size, ← F.posL_succ]
      exact F.posL_mono (Nat.succ_le_of_lt hr')
    rw [F.concatRange_eq_extract hlr' hr', hpref, List.drop_take, List.take_take,
      Nat.min_eq_left (by omega)]
  have hcr_iff : ∀ r', l ≤ r' → r' < F.size →
      (F.concatRange l r' <+: T.drop p ↔
        F.posR r' - F.posL l ≤
          min (List.lcpLen (T.drop p) (T.drop (F.posL l))) (p - F.posL l)) := by
    intro r' hlr' hr'
    have hposR' : F.posR r' ≤ p := by
      rw [← hp_eq, ← F.posL_size, ← F.posL_succ]
      exact F.posL_mono (Nat.succ_le_of_lt hr')
    have hlen_le_r : F.posR r' - F.posL l ≤ p - F.posL l := by omega
    rw [hcr_take r' hlr' hr']
    constructor
    · intro hpr
      refine le_min ?_ hlen_le_r
      rw [List.le_lcpLen_iff]
      have hlen1 : ((T.drop (F.posL l)).take (F.posR r' - F.posL l)).length =
          F.posR r' - F.posL l := by
        rw [List.length_take, List.length_drop]; omega
      have hlen2 : F.posR r' - F.posL l ≤ (T.drop p).length := by
        have := hpr.length_le; omega
      have hlen3 : F.posR r' - F.posL l ≤ (T.drop (F.posL l)).length := by
        rw [List.length_drop]; omega
      refine ⟨hlen2, hlen3, ?_⟩
      rcases hpr with ⟨suf, hsuf⟩
      have ht := congrArg (List.take (F.posR r' - F.posL l)) hsuf
      rw [List.take_left' hlen1] at ht
      exact ht.symm
    · intro hle
      have hlcp : F.posR r' - F.posL l ≤ List.lcpLen (T.drop p) (T.drop (F.posL l)) :=
        le_trans hle (Nat.min_le_left _ _)
      rw [List.le_lcpLen_iff] at hlcp
      rw [← hlcp.2.2]
      exact List.take_prefix _ _
  set d := min (List.lcpLen (T.drop p) (T.drop (F.posL l))) (p - F.posL l)
  have hd_ge : F.factorLen l ≤ d := by
    have h1 := (hcr_iff l le_rfl hl).mp (by simpa only [F.concatRange_self] using hmatch)
    rwa [F.posR_eq_posL_add, Nat.add_sub_cancel_left] at h1
  dsimp only [extendFromFactor]
  split_ifs with hfull
  · refine ⟨by omega, by omega, ?_, fun r' _ hr' _ ↦ by omega⟩
    rw [hcr_iff (F.size - 1) (by omega) (by omega)]
    have hposR_end : F.posR (F.size - 1) = p := by
      rw [← F.posL_succ, show F.size - 1 + 1 = F.size by omega, F.posL_size, hp_eq]
    omega
  · have hlt_p : F.posL l + d < F.expand.length := by rw [hp_eq]; omega
    have hspec := F.rel_spec hlt_p
    set j := (F.rel (F.posL l + d)).1
    set off := (F.rel (F.posL l + d)).2
    have habs : F.posL j + off = F.posL l + d := by
      simpa only [LZSEFactorization.abs_eq_posL_add] using hspec.2.2
    have hposR_j : F.posR j = F.posL j + F.factorLen j := F.posR_eq_posL_add j
    have hj_gt : l < j := by
      by_contra hle
      push Not at hle
      have h1 : F.posR j ≤ F.posR l := by
        rw [← F.posL_succ, ← F.posL_succ]
        exact F.posL_mono (Nat.succ_le_succ hle)
      have h2 := F.posR_eq_posL_add l
      omega
    have hr_posR : F.posR (j - 1) = F.posL j := by
      rw [← F.posL_succ, show j - 1 + 1 = j by omega]
    refine ⟨by omega, by omega, ?_, ?_⟩
    · rw [hcr_iff (j - 1) (by omega) (by omega), hr_posR]
      omega
    · intro r' hlr' hr' hpr'
      rw [hcr_iff r' hlr' hr'] at hpr'
      by_contra hgt
      push Not at hgt
      have h1 : F.posR j ≤ F.posR r' := by
        rw [← F.posL_succ, ← F.posL_succ]
        exact F.posL_mono (Nat.succ_le_succ (by omega))
      omega

/-- All active extended-factor indices `l < F.size` whose extended factor `E_l` is a prefix of
`rem` (exact set of marked loci on the suffix-tree path for `rem`, `main.tex:431-432`). -/
def markedCandidates (F : LZSEFactorization α) (rem : List α) : List ℕ :=
  ((List.range F.size).filter (fun l ↦ decide (isExtendedActive F l))).filter
    (fun l ↦ decide (rawExtendedFactor F l <+: rem))

/-- Key counting bound of Section 4 (`main.tex:441`):
the number of marked extended factors matching a prefix of `rem` is at most `2 * nextLen`,
where `nextLen` is the greedy length of the next factor. -/
theorem length_markedCandidates_le {F : LZSEFactorization α} (hg : IsGreedyLZSE F)
    (rem : List α) {nextLen : ℕ}
    (hnext : ∀ l r, l ≤ r → r < F.size → F.concatRange l r <+: rem →
      (F.concatRange l r).length ≤ nextLen) :
    (markedCandidates F rem).length ≤ 2 * nextLen := by
  set cands := markedCandidates F rem
  have hmem : ∀ l ∈ cands, isExtendedActive F l ∧ rawExtendedFactor F l <+: rem := by
    intro l hl
    simp only [cands, markedCandidates, List.mem_filter, List.mem_range, decide_eq_true_eq] at hl
    exact ⟨hl.1.2, hl.2⟩
  have hlen_bounds : ∀ l ∈ cands, 1 ≤ (rawExtendedFactor F l).length ∧
      (rawExtendedFactor F l).length ≤ nextLen := by
    intro l hl
    rcases hmem l hl with ⟨hact, hpref⟩
    rcases rawExtendedFactor_eq_concatRange hact with ⟨r, hlr, _, hr, hEl⟩
    rw [hEl] at hpref ⊢
    refine ⟨?_, hnext l r hlr hr hpref⟩
    rw [F.length_concatRange hlr]
    have h1 : F.factorLen l ≤ ∑ j ∈ Finset.Icc l r, F.factorLen j :=
      Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_Icc.mpr ⟨le_rfl, hlr⟩)
    have h2 := F.factorLen_pos (lt_of_le_of_lt hlr hr)
    omega
  have hnodup : cands.Nodup := (List.nodup_range.filter _).filter _
  have hsum : cands.length =
      ∑ k ∈ Finset.Icc 1 nextLen,
        (cands.filter (fun l ↦ decide ((rawExtendedFactor F l).length = k))).length := by
    have h1 : cands.toFinset.card =
        ∑ k ∈ Finset.Icc 1 nextLen,
          (cands.toFinset.filter (fun l ↦ (rawExtendedFactor F l).length = k)).card := by
      rw [← Finset.card_biUnion]
      · congr 1
        ext l
        simp only [Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_filter, List.mem_toFinset]
        constructor
        · intro hl
          have hb := hlen_bounds l hl
          exact ⟨(rawExtendedFactor F l).length, hb, hl, rfl⟩
        · rintro ⟨_, _, hl, _⟩; exact hl
      · intro k₁ _ k₂ _ hne
        exact Finset.disjoint_left.mpr fun l hl₁ hl₂ ↦ by
          simp only [Finset.mem_filter] at hl₁ hl₂
          exact hne (hl₁.2.symm.trans hl₂.2)
    rw [← List.toFinset_card_of_nodup hnodup, h1]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← List.toFinset_card_of_nodup (hnodup.filter _)]
    congr 1
    ext l
    simp only [List.mem_toFinset, List.mem_filter, Finset.mem_filter, decide_eq_true_eq]
  rw [hsum]
  calc ∑ k ∈ Finset.Icc 1 nextLen,
        (cands.filter (fun l ↦ decide ((rawExtendedFactor F l).length = k))).length
      ≤ ∑ _k ∈ Finset.Icc 1 nextLen, 2 := by
        refine Finset.sum_le_sum fun k _ ↦ ?_
        have hsub : (cands.filter (fun l ↦ decide ((rawExtendedFactor F l).length = k))).length ≤
            (extendedFactors F).count (rem.take k) := by
          rw [extendedFactors, list_count_map_eq_length_filter]
          have hsub_nd :
              (cands.filter (fun l ↦ decide ((rawExtendedFactor F l).length = k))).Nodup :=
            hnodup.filter _
          have hsup_nd :
              (((List.range F.size).filter (fun i ↦ decide (isExtendedActive F i))).filter
                (fun i ↦ decide (rawExtendedFactor F i = rem.take k))).Nodup :=
            ((List.nodup_range.filter _).filter _)
          rw [← List.toFinset_card_of_nodup hsub_nd, ← List.toFinset_card_of_nodup hsup_nd]
          refine Finset.card_le_card fun l hl ↦ ?_
          simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq] at hl
          rcases hmem l hl.1 with ⟨hact, hpref⟩
          have heq_w : rawExtendedFactor F l = rem.take k := by
            rcases hpref with ⟨suf, hsuf⟩
            have ht := congrArg (List.take k) hsuf
            rw [List.take_left' hl.2] at ht
            exact ht
          simp only [List.mem_toFinset, List.mem_filter, List.mem_range, decide_eq_true_eq]
          exact ⟨⟨hact.1, hact⟩, heq_w⟩
        exact le_trans hsub (count_extendedFactors_le_two hg (rem.take k))
    _ = 2 * nextLen := by
        simp [Nat.card_Icc]
        omega

/-- Select the best leftmost copy `(l, r, len)` solely from the marked candidates `cands`,
using `extendFromFactor` (1 LCP + 1 `rel` lookup per candidate, `main.tex:431-437`). -/
private def bestFromMarked (F : LZSEFactorization α) (T : List α) (p : ℕ) :
    List ℕ → Option (ℕ × ℕ × ℕ)
  | [] => none
  | l :: rest =>
    let r := extendFromFactor F T p l
    let len := F.posR r - F.posL l
    match bestFromMarked F T p rest with
    | none => some (l, r, len)
    | some (l₂, r₂, len₂) =>
      if len₂ > len then some (l₂, r₂, len₂)
      else if len > len₂ then some (l, r, len)
      else if l < l₂ then some (l, r, len)
      else some (l₂, r₂, len₂)

private theorem bestFromMarked_spec (F : LZSEFactorization α) (T : List α) (p : ℕ)
    (hpref : F.expand = T.take p) (hp : p ≤ T.length) :
    ∀ cands : List ℕ,
      (∀ l ∈ cands, l < F.size ∧ F.factorStr l <+: T.drop p) →
      match bestFromMarked F T p cands with
      | none => cands = []
      | some (lB, rB, lenB) =>
          lB ∈ cands ∧ lB ≤ rB ∧ rB < F.size ∧
          F.concatRange lB rB <+: T.drop p ∧
          lenB = (F.concatRange lB rB).length ∧
          (∀ l ∈ cands, ∀ r', l ≤ r' → r' < F.size → F.concatRange l r' <+: T.drop p →
            (F.concatRange l r').length ≤ lenB) ∧
          (∀ l ∈ cands, ∀ r', l ≤ r' → r' < F.size → F.concatRange l r' <+: T.drop p →
            (F.concatRange l r').length = lenB → lB ≤ l) := by
  intro cands
  induction cands with
  | nil => intro _; simp [bestFromMarked]
  | cons l rest ih =>
    intro hvalid
    have hl := hvalid l List.mem_cons_self
    have hrest := ih fun x hx ↦ hvalid x (List.mem_cons_of_mem _ hx)
    have hext := extendFromFactor_spec hpref hp hl.1 hl.2
    set r := extendFromFactor F T p l
    set len := F.posR r - F.posL l
    have hlen_eq : len = (F.concatRange l r).length :=
      (F.concatRange_length_eq_posR_sub_posL hext.1).symm
    have hmax_l : ∀ r', l ≤ r' → r' < F.size → F.concatRange l r' <+: T.drop p →
        (F.concatRange l r').length ≤ len := by
      intro r' hlr' hr' hp'
      have hle := hext.2.2.2 r' hlr' hr' hp'
      rw [hlen_eq, F.length_concatRange hlr', F.length_concatRange hext.1]
      exact Finset.sum_le_sum_of_subset (Finset.Icc_subset_Icc le_rfl hle)
    simp only [bestFromMarked]
    cases hb : bestFromMarked F T p rest with
    | none =>
      rw [hb] at hrest
      subst hrest
      refine ⟨List.mem_cons_self, hext.1, hext.2.1, hext.2.2.1, hlen_eq, ?_, ?_⟩
      · intro l' hl' r' hlr' hr' hp'
        simp only [List.mem_singleton] at hl'
        subst hl'
        exact hmax_l r' hlr' hr' hp'
      · intro l' hl' _ _ _ _ _
        simp only [List.mem_singleton] at hl'
        omega
    | some p₂ =>
      rcases p₂ with ⟨l₂, r₂, len₂⟩
      rw [hb] at hrest
      rcases hrest with ⟨h2mem, h2lr, h2r, h2pr, h2len, h2max, h2left⟩
      dsimp only
      split_ifs with h1 h2 h3
      · refine ⟨List.mem_cons_of_mem _ h2mem, h2lr, h2r, h2pr, h2len, ?_, ?_⟩
        · intro l' hl' r' hlr' hr' hp'
          rcases List.mem_cons.mp hl' with rfl | hm
          · have := hmax_l r' hlr' hr' hp'; dsimp only [r, len] at this; omega
          · exact h2max l' hm r' hlr' hr' hp'
        · intro l' hl' r' hlr' hr' hp' hlen'
          rcases List.mem_cons.mp hl' with rfl | hm
          · have := hmax_l r' hlr' hr' hp'; dsimp only [r, len] at this; omega
          · exact h2left l' hm r' hlr' hr' hp' hlen'
      · refine ⟨List.mem_cons_self, hext.1, hext.2.1, hext.2.2.1, hlen_eq, ?_, ?_⟩
        · intro l' hl' r' hlr' hr' hp'
          rcases List.mem_cons.mp hl' with rfl | hm
          · exact hmax_l r' hlr' hr' hp'
          · have := h2max l' hm r' hlr' hr' hp'; omega
        · intro l' hl' r' hlr' hr' hp' hlen'
          rcases List.mem_cons.mp hl' with rfl | hm
          · exact le_rfl
          · have := h2max l' hm r' hlr' hr' hp'; omega
      · refine ⟨List.mem_cons_self, hext.1, hext.2.1, hext.2.2.1, hlen_eq, ?_, ?_⟩
        · intro l' hl' r' hlr' hr' hp'
          rcases List.mem_cons.mp hl' with rfl | hm
          · exact hmax_l r' hlr' hr' hp'
          · have := h2max l' hm r' hlr' hr' hp'; omega
        · intro l' hl' r' hlr' hr' hp' hlen'
          rcases List.mem_cons.mp hl' with rfl | hm
          · exact le_rfl
          · have := h2left l' hm r' hlr' hr' hp' (by omega); omega
      · refine ⟨List.mem_cons_of_mem _ h2mem, h2lr, h2r, h2pr, h2len, ?_, ?_⟩
        · intro l' hl' r' hlr' hr' hp'
          rcases List.mem_cons.mp hl' with rfl | hm
          · have := hmax_l r' hlr' hr' hp'; dsimp only [r, len] at this; omega
          · exact h2max l' hm r' hlr' hr' hp'
        · intro l' hl' r' hlr' hr' hp' hlen'
          rcases List.mem_cons.mp hl' with rfl | hm
          · omega
          · exact h2left l' hm r' hlr' hr' hp' hlen'

/-- One step of the Section 4 marked-extended-factor greedy algorithm (`main.tex:429-438`),
returning `(F', p', stepOps)` where `stepOps = (markedCandidates F (T.drop p)).length + 1` counts
the candidate evaluations (each 1 NMA/WLA + 1 LCA/LCP + 1 factor-boundary lookup) plus 1 mark
update. -/
def markedGreedyStep (F : LZSEFactorization α) (T : List α) (p : ℕ) (hp : p < T.length) :
    LZSEFactorization α × ℕ × ℕ :=
  let rem := T.drop p
  let cands := markedCandidates F rem
  let ops := cands.length + 1
  match bestFromMarked F T p cands with
  | some (l, r, len) =>
    if hvalid : l ≤ r ∧ r < F.size ∧ 0 < len then
      (F.push (.copy l r) ⟨hvalid.1, hvalid.2.1⟩, p + len, ops)
    else
      (F.push (.char (T[p]'hp)) trivial, p + 1, ops)
  | none =>
    (F.push (.char (T[p]'hp)) trivial, p + 1, ops)

private theorem markedGreedyStep_pos_gt (F : LZSEFactorization α) (T : List α) (p : ℕ)
    (hp : p < T.length) : p < (markedGreedyStep F T p hp).2.1 := by
  unfold markedGreedyStep
  dsimp only
  split
  · split_ifs with hv
    · dsimp only; omega
    · dsimp only; omega
  · dsimp only; omega

private def markedGreedyLoop (F : LZSEFactorization α) (T : List α) (p : ℕ) (accOps : ℕ) :
    LZSEFactorization α × ℕ :=
  if hp : p < T.length then
    let res := markedGreedyStep F T p hp
    markedGreedyLoop res.1 T res.2.1 (accOps + res.2.2)
  else
    (F, accOps)
termination_by T.length - p
decreasing_by
  have hgt := markedGreedyStep_pos_gt F T p hp
  omega

/-- The Section 4 marked-extended-factor greedy LZSE algorithm (`main.tex:422-444`). -/
def markedGreedyLZSE (T : List α) : LZSEFactorization α :=
  (markedGreedyLoop LZSEFactorization.empty T 0 0).1

/-- Total marked-candidate / LCA / WLA / NMA / mark-update operation count of
`markedGreedyLZSE T` (`main.tex:440-443`). -/
def markedGreedyOps (T : List α) : ℕ :=
  (markedGreedyLoop LZSEFactorization.empty T 0 0).2

omit [DecidableEq α] in
private theorem push_eq_of_take_eq {F Fg : LZSEFactorization α} (hsz : Fg.size = F.size + 1)
    (htake : Fg.take F.size = F) (hFlt : F.size < Fg.size) (f : LZSEFactor α) (hf)
    (hlast : Fg.factors[F.size]'hFlt = f) : Fg = F.push f hf := by
  apply LZSEFactorization.ext
  rw [LZSEFactorization.factors_push]
  have hlen1 : Fg.factors.length = F.factors.length + 1 := hsz
  have htk : Fg.factors.take F.factors.length = F.factors := by
    rw [← LZSEFactorization.size_eq_length_factors, ← LZSEFactorization.factors_take, htake]
  apply List.ext_getElem (by simp [hlen1])
  intro i hi1 hi2
  by_cases hlt : i < F.factors.length
  · rw [List.getElem_append_left hlt]
    have := congrArg (fun l ↦ l[i]?) htk
    simp only [List.getElem?_take_of_lt hlt, List.getElem?_eq_getElem hi1,
      List.getElem?_eq_getElem hlt, Option.some.injEq] at this
    exact this
  · have heq : i = F.factors.length := by omega
    subst heq
    simp only [List.getElem_append_right le_rfl, Nat.sub_self, List.getElem_cons_zero]
    exact hlast

private theorem markedGreedyStep_inv (F : LZSEFactorization α) (T : List α) (p : ℕ)
    (hp : p < T.length) (hexp : F.expand = T.take p) (hg : IsLeftmostGreedyPrefix F T) :
    let res := markedGreedyStep F T p hp
    res.1.expand = T.take res.2.1 ∧
    res.2.1 ≤ T.length ∧
    IsLeftmostGreedyPrefix res.1 T ∧
    res.2.2 ≤ 3 * (res.2.1 - p) := by
  have hrem_ne : T.drop p ≠ [] := by
    intro hnil
    have := congrArg List.length hnil
    rw [List.length_drop, List.length_nil] at this
    omega
  have hT_split : F.expand ++ T.drop p = T := by
    rw [hexp, List.take_append_drop]
  have hgreedy := greedyStep_inv F T (T.drop p) hrem_ne hT_split hg
  set Fg := (greedyStep F (T.drop p) hrem_ne).1
  have hFg_size : Fg.size = F.size + 1 := greedyStep_size F (T.drop p) hrem_ne
  have hFg_take : Fg.take F.size = F := greedyStep_take F (T.drop p) hrem_ne
  have hF_size_lt : F.size < Fg.size := by omega
  have hFg_lg : IsLeftmostGreedyLZSE Fg := by
    refine ⟨?_, ?_⟩
    · intro k hk
      have hdrop : Fg.expand.drop (Fg.posL k) <+: T.drop (Fg.posL k) := by
        rw [← hgreedy.1, List.drop_append_of_le_length (by
          rw [← Fg.posL_size]; exact Fg.posL_mono (le_of_lt hk))]
        exact List.prefix_append _ _
      exact ⟨fun l r hlr hr hp' ↦ (hgreedy.2.1 k hk).1 l r hlr hr (hp'.trans hdrop),
             fun c hc l r hlr hr hp' ↦ (hgreedy.2.1 k hk).2 c hc l r hlr hr (hp'.trans hdrop)⟩
    · intro k hk l r hc l' r' hlr' hr' hp' hlen'
      have hdrop : Fg.expand.drop (Fg.posL k) <+: T.drop (Fg.posL k) := by
        rw [← hgreedy.1, List.drop_append_of_le_length (by
          rw [← Fg.posL_size]; exact Fg.posL_mono (le_of_lt hk))]
        exact List.prefix_append _ _
      exact hgreedy.2.2 k hk l r hc l' r' hlr' hr' (hp'.trans hdrop) hlen'
  have hF_greedy : IsGreedyLZSE F := by
    rw [← hFg_take]
    exact hFg_lg.1.take (by omega)
  have hFg_posL : Fg.posL F.size = p := by
    have h1 : Fg.posL F.size = (Fg.take F.size).posL F.size :=
      (Fg.posL_take_of_le F.size (by omega)).symm
    rw [h1, hFg_take, F.posL_size, hexp, List.length_take, Nat.min_eq_left (le_of_lt hp)]
  have hcr_Fg : ∀ l r, l ≤ r → r < F.size → Fg.concatRange l r = F.concatRange l r := by
    intro l r hlr hr
    have h1 := Fg.concatRange_take F.size hlr (by omega)
    rw [hFg_take] at h1
    exact h1.symm
  have hFg_next_bound : ∀ l r, l ≤ r → r < F.size → F.concatRange l r <+: T.drop p →
      (F.concatRange l r).length ≤ Fg.factorLen F.size := by
    intro l r hlr hr hp'
    rw [← hcr_Fg l r hlr hr]
    exact (hgreedy.2.1 F.size hF_size_lt).1 l r hlr hr (by rwa [hcr_Fg l r hlr hr, hFg_posL])
  have hcands_len : (markedCandidates F (T.drop p)).length ≤ 2 * Fg.factorLen F.size :=
    length_markedCandidates_le hF_greedy (T.drop p) hFg_next_bound
  have hcands_valid : ∀ l ∈ markedCandidates F (T.drop p),
      l < F.size ∧ F.factorStr l <+: T.drop p := by
    intro l hl
    simp only [markedCandidates, List.mem_filter, List.mem_range, decide_eq_true_eq] at hl
    refine ⟨hl.1.1, ?_⟩
    rcases rawExtendedFactor_eq_concatRange hl.1.2 with ⟨r, hlr, _, _, hEl⟩
    rw [hEl] at hl
    have hpre : F.factorStr l <+: F.concatRange l r := by
      simpa only [F.concatRange_self] using F.concatRange_prefix_of_le le_rfl hlr
    exact hpre.trans hl.2
  have hbm := bestFromMarked_spec F T p hexp (le_of_lt hp)
    (markedCandidates F (T.drop p)) hcands_valid
  have hFg_last_len_pos : 1 ≤ Fg.factorLen F.size := Fg.factorLen_pos hF_size_lt
  have hFg_next_pos : Fg.expand.length = p + Fg.factorLen F.size := by
    rw [← Fg.posL_size, hFg_size, Fg.posL_succ, Fg.posR_eq_posL_add, hFg_posL]
  have hFg_exp_take : Fg.expand = T.take (p + Fg.factorLen F.size) := by
    rw [← hgreedy.1, ← hFg_next_pos, List.take_left]
  have hFg_pos_le : p + Fg.factorLen F.size ≤ T.length := by
    have := congrArg List.length hgreedy.1
    rw [List.length_append, hFg_next_pos] at this
    omega
  cases hc_last : Fg.factors[F.size]'hF_size_lt with
  | char c =>
    have hno_copy : ∀ l r, l ≤ r → r < F.size → ¬ (F.concatRange l r <+: T.drop p) := by
      intro l r hlr hr hp'
      exact (hgreedy.2.1 F.size hF_size_lt).2 c hc_last l r hlr hr
        (by rwa [hcr_Fg l r hlr hr, hFg_posL])
    have hcands_nil : markedCandidates F (T.drop p) = [] := by
      cases h : markedCandidates F (T.drop p) with
      | nil => rfl
      | cons l _ =>
        have hl := hcands_valid l (by rw [h]; exact List.mem_cons_self)
        exact (hno_copy l l le_rfl hl.1 (by simpa only [F.concatRange_self] using hl.2)).elim
    have hflen1 : Fg.factorLen F.size = 1 := Fg.factorLen_char hF_size_lt hc_last
    have hc_eq : c = T[p]'hp := by
      have h1 : Fg.factorStr F.size = [c] := Fg.factorStr_char hF_size_lt hc_last
      have h2 := Fg.factorStr_eq_extract hF_size_lt
      rw [h1, hFg_exp_take, hFg_posL, hflen1] at h2
      have ht : ((T.take (p + 1)).drop p).take 1 = [T[p]'hp] := by
        rw [List.drop_take, show p + 1 - p = 1 by omega, List.take_take, Nat.min_self]
        cases hd : T.drop p with
        | nil => exact (hrem_ne hd).elim
        | cons x xs =>
          have hx : x = T[p]'hp := by
            have := congrArg (fun l ↦ l[0]?) hd
            simp only [List.getElem?_drop, Nat.add_zero, List.getElem?_eq_getElem hp,
              List.getElem?_cons_zero, Option.some.injEq] at this
            exact this.symm
          simp only [List.take_succ_cons, List.take_zero, hx]
      rw [ht] at h2
      simp only [List.cons.injEq, and_true] at h2
      exact h2
    have hFg_eq_push : Fg = F.push (.char (T[p]'hp)) trivial :=
      push_eq_of_take_eq hFg_size hFg_take hF_size_lt (.char (T[p]'hp)) trivial (hc_eq ▸ hc_last)
    dsimp only [markedGreedyStep]
    rw [hcands_nil]
    simp only [bestFromMarked, List.length_nil, Nat.zero_add]
    rw [← hFg_eq_push]
    refine ⟨by simpa only [hflen1] using hFg_exp_take, by omega, hgreedy.2, by omega⟩
  | copy lg rg =>
    have hlr_g : lg ≤ rg ∧ rg < F.size := by
      have := Fg.valid F.size hF_size_lt
      rwa [hc_last] at this
    have hlg_ext := extendedFactor_isPrefix_of_leftmost_copy hFg_lg hF_size_lt hc_last
    rw [hFg_take] at hlg_ext
    have hfk_pref : Fg.factorStr F.size <+: T.drop p := by
      have h1 := Fg.factorStr_isPrefix_drop hF_size_lt
      rw [hFg_posL] at h1
      have h2 : Fg.expand.drop p <+: T.drop p := by
        have hp_le_exp : p ≤ Fg.expand.length := by omega
        rw [← hgreedy.1, List.drop_append_of_le_length hp_le_exp]
        exact List.prefix_append _ _
      exact h1.trans h2
    have hlg_in : lg ∈ markedCandidates F (T.drop p) := by
      simp only [markedCandidates, List.mem_filter, List.mem_range, decide_eq_true_eq]
      exact ⟨⟨lt_of_le_of_lt hlr_g.1 hlr_g.2, hlg_ext.1⟩, hlg_ext.2.trans hfk_pref⟩
    cases hbm_res : bestFromMarked F T p (markedCandidates F (T.drop p)) with
    | none =>
      rw [hbm_res] at hbm
      rw [hbm] at hlg_in
      exact nomatch hlg_in
    | some pRes =>
      rcases pRes with ⟨lB, rB, lenB⟩
      rw [hbm_res] at hbm
      rcases hbm with ⟨_, hBlr, hBr, hBpref, hBlen, hBmax, hBleft⟩
      have hpref_g : F.concatRange lg rg <+: T.drop p := by
        rw [← hcr_Fg lg rg hlr_g.1 hlr_g.2, ← Fg.factorStr_copy hF_size_lt hc_last]
        exact hfk_pref
      have hlen_g : (F.concatRange lg rg).length = Fg.factorLen F.size := by
        rw [← hcr_Fg lg rg hlr_g.1 hlr_g.2, ← Fg.factorStr_copy hF_size_lt hc_last]; rfl
      have hlen_eq : lenB = Fg.factorLen F.size := by
        have h1 : Fg.factorLen F.size ≤ lenB := by
          rw [← hlen_g]
          exact hBmax lg hlg_in rg hlr_g.1 hlr_g.2 hpref_g
        have h2 : lenB ≤ Fg.factorLen F.size := by
          rw [hBlen]
          exact hFg_next_bound lB rB hBlr hBr hBpref
        exact le_antisymm h2 h1
      have hl_eq : lB = lg := by
        have h1 : lB ≤ lg := hBleft lg hlg_in rg hlr_g.1 hlr_g.2 hpref_g (by omega)
        have h2 : lg ≤ lB :=
          hgreedy.2.2 F.size hF_size_lt lg rg hc_last lB rB hBlr hBr
            (by rwa [hcr_Fg lB rB hBlr hBr, hFg_posL])
            (by rw [hcr_Fg lB rB hBlr hBr, ← hBlen, hlen_eq])
        exact le_antisymm h1 h2
      subst hl_eq
      have hr_eq : rB = rg := by
        have hposR : F.posR rB = F.posR rg := by
          have h1 := F.concatRange_length_eq_posR_sub_posL hBlr
          have h2 := F.concatRange_length_eq_posR_sub_posL hlr_g.1
          have h3 : F.posL lB ≤ F.posR rB := by
            rw [← F.posL_succ]; exact F.posL_mono (by omega)
          have h4 : F.posL lB ≤ F.posR rg := by
            rw [← F.posL_succ]; exact F.posL_mono (by omega)
          omega
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have := F.posL_strictMono_on (Nat.succ_lt_succ hlt) (by omega)
          rw [LZSEFactorization.posL_succ, LZSEFactorization.posL_succ] at this
          omega
        · have := F.posL_strictMono_on (Nat.succ_lt_succ hgt) (by omega)
          rw [LZSEFactorization.posL_succ, LZSEFactorization.posL_succ] at this
          omega
      subst hr_eq
      have hFg_eq_push : Fg = F.push (.copy lB rB) ⟨hBlr, hBr⟩ :=
        push_eq_of_take_eq hFg_size hFg_take hF_size_lt (.copy lB rB) ⟨hBlr, hBr⟩ hc_last
      have hvalid_b : lB ≤ rB ∧ rB < F.size ∧ 0 < lenB := ⟨hBlr, hBr, by omega⟩
      have hstep_eq : markedGreedyStep F T p hp =
          (Fg, p + Fg.factorLen F.size, (markedCandidates F (T.drop p)).length + 1) := by
        unfold markedGreedyStep
        dsimp only
        rw [hbm_res]
        dsimp only
        split_ifs
        rw [← hFg_eq_push, hlen_eq]
      rw [hstep_eq]
      dsimp only
      refine ⟨hFg_exp_take, hFg_pos_le, hgreedy.2, by omega⟩

private theorem markedGreedyLoop_spec (F : LZSEFactorization α) (T : List α) (p accOps : ℕ)
    (hp_le : p ≤ T.length) (hexp : F.expand = T.take p) (hg : IsLeftmostGreedyPrefix F T) :
    let res := markedGreedyLoop F T p accOps
    res.1.expand = T ∧ IsLeftmostGreedyLZSE res.1 ∧
    res.2 ≤ accOps + 3 * (T.length - p) := by
  unfold markedGreedyLoop
  split_ifs with hp
  · have hstep := markedGreedyStep_inv F T p hp hexp hg
    set res := markedGreedyStep F T p hp
    have hgt : p < res.2.1 := markedGreedyStep_pos_gt F T p hp
    have ih := markedGreedyLoop_spec res.1 T res.2.1 (accOps + res.2.2)
      hstep.2.1 hstep.1 hstep.2.2.1
    dsimp only at ih ⊢
    refine ⟨ih.1, ih.2.1, ?_⟩
    have h3 : res.2.2 ≤ 3 * (res.2.1 - p) := hstep.2.2.2
    have h4 : res.2.1 ≤ T.length := hstep.2.1
    have h5 : (markedGreedyLoop res.1 T res.2.1 (accOps + res.2.2)).2 ≤
        accOps + res.2.2 + 3 * (T.length - res.2.1) := ih.2.2
    omega
  · have hp_eq : p = T.length := by omega
    subst hp_eq
    rw [List.take_length] at hexp
    exact ⟨hexp, (isLeftmostGreedyPrefix_iff_of_expand hexp).mp hg, by omega⟩
termination_by T.length - p
decreasing_by
  have hgt := markedGreedyStep_pos_gt F T p hp
  omega

/-- Main Theorem of Section 4 (`main.tex:379-381`, `main.tex:422-444`):
the marked-extended-factor greedy algorithm computes the exact leftmost-greedy LZSE factorization
of `T` in at most `3 * T.length` candidate / LCA / WLA / NMA / mark-update operations. -/
theorem markedGreedyLZSE_eq_greedyLZSE (T : List α) :
    (markedGreedyLZSE T).factors = (greedyLZSE T).factors := by
  have hspec := markedGreedyLoop_spec LZSEFactorization.empty T 0 0 (Nat.zero_le _)
    (by simp) (isLeftmostGreedyPrefix_empty T)
  exact hspec.2.1.factors_eq (isLeftmostGreedyLZSE_greedyLZSE T)
    (hspec.1.trans (greedyLZSE_expand T).symm)

theorem markedGreedyLZSE_expand (T : List α) : (markedGreedyLZSE T).expand = T :=
  (markedGreedyLoop_spec LZSEFactorization.empty T 0 0 (Nat.zero_le _)
    (by simp) (isLeftmostGreedyPrefix_empty T)).1

theorem isLeftmostGreedyLZSE_markedGreedyLZSE (T : List α) :
    IsLeftmostGreedyLZSE (markedGreedyLZSE T) :=
  (markedGreedyLoop_spec LZSEFactorization.empty T 0 0 (Nat.zero_le _)
    (by simp) (isLeftmostGreedyPrefix_empty T)).2.1

theorem markedGreedyOps_le (T : List α) : markedGreedyOps T ≤ 3 * T.length := by
  have hspec := markedGreedyLoop_spec LZSEFactorization.empty T 0 0 (Nat.zero_le _)
    (by simp) (isLeftmostGreedyPrefix_empty T)
  simpa only [markedGreedyOps, Nat.zero_add, Nat.sub_zero] using hspec.2.2

end ExtendedFactors

/-! ## LCP-Array Range-Minimum Identity (`main.tex:445-448`) -/

/-- For a suffix array `sa` of `w` over a linearly ordered alphabet, the longest common prefix of
suffixes at ranks `r₁ < r₂` equals the range minimum of `lcpArray w sa` over `Ioc r₁ r₂`
(used by the practical trie + LCP-RMQ variant in `main.tex:445-448`). -/
theorem lcpLen_eq_finset_inf'_lcpArray [LinearOrder α] (w : List α) (sa : List ℕ)
    (hsa : IsSuffixArray w sa) {r₁ r₂ : ℕ} (h12 : r₁ < r₂) (hr₂ : r₂ < sa.length) :
    List.lcpLen (w.drop (sa[r₁]'(lt_trans h12 hr₂))) (w.drop (sa[r₂]'hr₂)) =
      (Finset.Ioc r₁ r₂).inf' ⟨r₂, Finset.mem_Ioc.mpr ⟨h12, le_rfl⟩⟩
        (fun k ↦ (lcpArray w sa).getD k 0) := by
  have hlen : (lcpArray w sa).length = sa.length := length_lcpArray w sa
  have hgetD : ∀ k (_hk1 : r₁ < k) (_hk2 : k ≤ r₂),
      (lcpArray w sa).getD k 0 =
        List.lcpLen (w.drop (sa[k - 1]'(by omega))) (w.drop (sa[k]'(by omega))) := by
    intro k hk1 hk2
    have hk_lt : k < (lcpArray w sa).length := by rw [hlen]; omega
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk_lt, Option.getD_some]
    exact getElem_lcpArray_of_pos w sa hk_lt (by omega)
  have hle : ∀ k ∈ Finset.Ioc r₁ r₂,
      List.lcpLen (w.drop (sa[r₁]'(lt_trans h12 hr₂))) (w.drop (sa[r₂]'hr₂)) ≤
        (lcpArray w sa).getD k 0 := by
    intro k hk
    rw [Finset.mem_Ioc] at hk
    rw [hgetD k hk.1 hk.2]
    have h1 : w.drop (sa[r₁]'(lt_trans h12 hr₂)) ≤ w.drop (sa[k - 1]'(by omega)) := by
      by_cases heq : r₁ = k - 1
      · subst heq; exact le_rfl
      · exact le_of_lt (hsa.drop_lt_drop (by omega) (by omega))
    have h2 : w.drop (sa[k - 1]'(by omega)) ≤ w.drop (sa[k]'(by omega)) :=
      le_of_lt (hsa.drop_lt_drop (by omega) (by omega))
    have h3 : w.drop (sa[k]'(by omega)) ≤ w.drop (sa[r₂]'hr₂) := by
      by_cases heq : k = r₂
      · subst heq; exact le_rfl
      · exact le_of_lt (hsa.drop_lt_drop (by omega) hr₂)
    calc List.lcpLen (w.drop (sa[r₁]'(lt_trans h12 hr₂))) (w.drop (sa[r₂]'hr₂))
        ≤ List.lcpLen (w.drop (sa[k - 1]'(by omega))) (w.drop (sa[r₂]'hr₂)) :=
          List.lcpLen_le_lcpLen_of_le_of_le_right h1 (le_trans h2 h3)
      _ ≤ List.lcpLen (w.drop (sa[k - 1]'(by omega))) (w.drop (sa[k]'(by omega))) :=
          List.lcpLen_le_lcpLen_of_le_of_le_left h2 h3
  refine le_antisymm (Finset.le_inf' _ _ hle) ?_
  set m := (Finset.Ioc r₁ r₂).inf' ⟨r₂, Finset.mem_Ioc.mpr ⟨h12, le_rfl⟩⟩
    (fun k ↦ (lcpArray w sa).getD k 0)
  rw [List.le_lcpLen_iff]
  have hind : ∀ t (_ht : r₁ + t ≤ r₂),
      m ≤ (w.drop (sa[r₁]'(lt_trans h12 hr₂))).length ∧
      m ≤ (w.drop (sa[r₁ + t]'(by omega))).length ∧
      (w.drop (sa[r₁]'(lt_trans h12 hr₂))).take m =
        (w.drop (sa[r₁ + t]'(by omega))).take m := by
    intro t
    induction t with
    | zero =>
      intro _
      have hm1 : m ≤ (lcpArray w sa).getD (r₁ + 1) 0 :=
        Finset.inf'_le _ (Finset.mem_Ioc.mpr ⟨by omega, by omega⟩)
      rw [hgetD (r₁ + 1) (by omega) (by omega)] at hm1
      have hlen1 := List.lcpLen_le_length_left (w.drop (sa[r₁]'(lt_trans h12 hr₂)))
        (w.drop (sa[r₁ + 1]'(by omega)))
      exact ⟨le_trans hm1 hlen1, le_trans hm1 hlen1, rfl⟩
    | succ t ih =>
      intro ht
      have hprev := ih (by omega)
      have hm_step : m ≤ (lcpArray w sa).getD (r₁ + t + 1) 0 :=
        Finset.inf'_le _ (Finset.mem_Ioc.mpr ⟨by omega, by omega⟩)
      rw [hgetD (r₁ + t + 1) (by omega) (by omega)] at hm_step
      rw [List.le_lcpLen_iff] at hm_step
      exact ⟨hprev.1, hm_step.2.1, hprev.2.2.trans hm_step.2.2⟩
  have hres := hind (r₂ - r₁) (by omega)
  simpa only [show r₁ + (r₂ - r₁) = r₂ by omega] using hres

theorem lcpLen_eq_finset_inf'_kasai [LinearOrder α] (w : List α) (sa : List ℕ)
    (hsa : IsSuffixArray w sa) {r₁ r₂ : ℕ} (h12 : r₁ < r₂) (hr₂ : r₂ < sa.length) :
    List.lcpLen (w.drop (sa[r₁]'(lt_trans h12 hr₂))) (w.drop (sa[r₂]'hr₂)) =
      (Finset.Ioc r₁ r₂).inf' ⟨r₂, Finset.mem_Ioc.mpr ⟨h12, le_rfl⟩⟩
        (fun k ↦ (kasai w sa).getD k 0) := by
  rw [kasai_eq_lcpArray hsa]
  exact lcpLen_eq_finset_inf'_lcpArray w sa hsa h12 hr₂

end

end Papers.arxiv_2506_20107
