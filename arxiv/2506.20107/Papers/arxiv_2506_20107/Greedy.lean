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

public import Papers.arxiv_2506_20107.Defs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Order.Lattice.Nat

/-!
# Greedy LZSE Factorization

This module formalizes prefix truncation of LZSE factorizations, the greedy and leftmost-greedy
LZSE predicates (`IsGreedyLZSE`, `IsLeftmostGreedyLZSE`, `main.tex:209-212`, `main.tex:411`), the
constructive leftmost-greedy parser (`greedyLZSE`), uniqueness of greedy factor strings and sizes,
and the bound `minLZSESize T ≤ greedyLZSESize T`.
-/

namespace Papers.arxiv_2506_20107

public section

variable {α : Type*}

/-! ## Prefix truncation and push helpers for LZSE factorizations -/

namespace LZSEFactorization

/-- Truncate an LZSE factorization to its first `k` factors. -/
@[expose] def take (F : LZSEFactorization α) (k : ℕ) : LZSEFactorization α where
  factors := F.factors.take k
  valid := by
    intro i hi
    rw [List.length_take] at hi
    rw [List.getElem_take]
    exact F.valid i (lt_of_lt_of_le hi (Nat.min_le_right _ _))

theorem factors_take (F : LZSEFactorization α) (k : ℕ) :
    (F.take k).factors = F.factors.take k := rfl

@[simp] theorem size_take (F : LZSEFactorization α) (k : ℕ) :
    (F.take k).size = min k F.size := by
  simp only [size_eq_length_factors, factors_take, List.length_take]

theorem factorStr_take_of_lt (F : LZSEFactorization α) (k : ℕ) {i : ℕ}
    (hi : i < min k F.size) : (F.take k).factorStr i = F.factorStr i := by
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    have hi1 : i < (F.take k).size := by simpa only [size_take] using hi
    have hi2 : i < F.size := lt_of_lt_of_le hi (Nat.min_le_right _ _)
    have hget : (F.take k).factors[i]'hi1 = F.factors[i]'hi2 := by
      simp only [take, List.getElem_take]
    cases hc : F.factors[i]'hi2 with
    | char c =>
      rw [factorStr_char (F.take k) hi1 (by rw [hget, hc]), factorStr_char F hi2 hc]
    | copy l r =>
      have hlr : l ≤ r ∧ r < i := by
        have := F.valid i hi2
        rwa [hc] at this
      rw [factorStr_copy (F.take k) hi1 (by rw [hget, hc]), factorStr_copy F hi2 hc]
      exact concatRange_congr fun j hj1 hj2 ↦ ih j (by omega) (by omega)

theorem factorLen_take_of_lt (F : LZSEFactorization α) (k : ℕ) {i : ℕ}
    (hi : i < min k F.size) : (F.take k).factorLen i = F.factorLen i := by
  simp only [factorLen_eq_length_factorStr, factorStr_take_of_lt F k hi]

theorem concatRange_take (F : LZSEFactorization α) (k : ℕ) {l r : ℕ}
    (hlr : l ≤ r) (hr : r < min k F.size) :
    (F.take k).concatRange l r = F.concatRange l r :=
  concatRange_congr fun _ _ hj2 ↦ factorStr_take_of_lt F k (by omega)

theorem posL_take_of_le (F : LZSEFactorization α) (k : ℕ) {i : ℕ}
    (hi : i ≤ min k F.size) : (F.take k).posL i = F.posL i :=
  posL_congr fun _ hj ↦ factorStr_take_of_lt F k (lt_of_lt_of_le hj hi)

theorem expand_take (F : LZSEFactorization α) {k : ℕ} (hk : k ≤ F.size) :
    (F.take k).expand = F.expand.take (F.posL k) := by
  apply List.ext_getElem
  · rw [← (F.take k).posL_size, size_take, Nat.min_eq_left hk, List.length_take,
      Nat.min_eq_left (by rw [← F.posL_size]; exact F.posL_mono hk)]
    exact F.posL_take_of_le k (by rw [Nat.min_eq_left hk])
  · intro p h1 h2
    have hspec := (F.take k).rel_spec h1
    rcases hrel : (F.take k).rel p with ⟨j, r⟩
    rw [hrel] at hspec
    dsimp only at hspec
    rw [size_take, Nat.min_eq_left hk] at hspec
    have hjlt : j < min k F.size := by omega
    have hfl : (F.take k).factorLen j = F.factorLen j := F.factorLen_take_of_lt k hjlt
    have hpl : (F.take k).posL j = F.posL j := F.posL_take_of_le k (le_of_lt hjlt)
    have hp_eq : F.posL j + r = p := by
      have := hspec.2.2
      rw [abs_eq_posL_add, hpl] at this
      exact this
    have hr2 : r < F.factorLen j := hfl ▸ hspec.2.1
    have hg1 := ((F.take k).getElem_expand_of_pos (by rw [size_take]; exact hjlt) hspec.2.1).2
    have hg2 := (F.getElem_expand_of_pos (lt_of_lt_of_le hspec.1 hk) hr2).2
    rw [List.getElem_take]
    have h1' : (F.take k).expand[p]'h1 = ((F.take k).factorStr j)[r]'hspec.2.1 := by
      simpa only [hpl, hp_eq] using hg1
    have h2' : F.expand[p]'(by rw [List.length_take] at h2; omega) =
        (F.factorStr j)[r]'hr2 := by
      simpa only [hp_eq] using hg2
    rw [h1', h2']
    have hfs : (F.take k).factorStr j = F.factorStr j := F.factorStr_take_of_lt k hjlt
    simp only [hfs]
    rfl

theorem concatRange_length_eq_posR_sub_posL (F : LZSEFactorization α) {l r : ℕ}
    (hlr : l ≤ r) : (F.concatRange l r).length = F.posR r - F.posL l := by
  rw [F.length_concatRange hlr, F.sum_Icc_factorLen hlr]

theorem concatRange_eq_extract (F : LZSEFactorization α) {l r : ℕ}
    (hlr : l ≤ r) (hr : r < F.size) :
    F.concatRange l r = (F.expand.drop (F.posL l)).take (F.posR r - F.posL l) := by
  have hlen := F.concatRange_length_eq_posR_sub_posL hlr
  have hle_exp : F.posR r ≤ F.expand.length := by
    rw [← F.posL_size, ← F.posL_succ]
    exact F.posL_mono (Nat.succ_le_of_lt hr)
  have hpos_le : F.posL l ≤ F.posR r := by
    rw [← F.posL_succ]
    exact F.posL_mono (by omega)
  apply List.ext_getElem
  · rw [hlen, List.length_take, List.length_drop]; omega
  · intro k h1 h2
    rw [List.getElem_take, List.getElem_drop]
    exact (F.getElem_concatRange hlr hr h1).2

theorem factorStr_eq_extract (F : LZSEFactorization α) {i : ℕ} (hi : i < F.size) :
    F.factorStr i = (F.expand.drop (F.posL i)).take (F.factorLen i) := by
  have h1 := F.concatRange_eq_extract (le_refl i) hi
  rw [F.concatRange_self, F.posR_eq_posL_add, Nat.add_sub_cancel_left] at h1
  exact h1

theorem factorStr_isPrefix_drop (F : LZSEFactorization α) {i : ℕ} (hi : i < F.size) :
    F.factorStr i <+: F.expand.drop (F.posL i) := by
  rw [F.factorStr_eq_extract hi]
  exact List.take_prefix _ _

theorem concatRange_isPrefix_drop (F : LZSEFactorization α) {l r : ℕ}
    (hlr : l ≤ r) (hr : r < F.size) :
    F.concatRange l r <+: F.expand.drop (F.posL l) := by
  rw [F.concatRange_eq_extract hlr hr]
  exact List.take_prefix _ _

theorem posL_push_of_le (F : LZSEFactorization α) (f : LZSEFactor α) (hf) {i : ℕ}
    (hi : i ≤ F.size) : (F.push f hf).posL i = F.posL i :=
  posL_congr fun _ hj ↦ F.factorStr_push_lt f hf (lt_of_lt_of_le hj hi)

theorem concatRange_push_of_lt (F : LZSEFactorization α) (f : LZSEFactor α) (hf) {l r : ℕ}
    (hlr : l ≤ r) (hr : r < F.size) :
    (F.push f hf).concatRange l r = F.concatRange l r :=
  concatRange_congr fun _ _ hj2 ↦ F.factorStr_push_lt f hf (by omega)

end LZSEFactorization

/-! ## Greedy and Leftmost-Greedy LZSE Factorizations -/

/-- A valid LZSE factorization `F` is *greedy* (`main.tex:209`) if at every step `k`,
no valid earlier concatenation `F_l ⋯ F_r` matching a prefix of the remaining string is longer
than `F_k`, and a char factor is used only when no valid earlier copy matches. -/
@[expose] def IsGreedyLZSE (F : LZSEFactorization α) : Prop :=
  ∀ k (hk : k < F.size),
    (∀ l r, l ≤ r → r < k →
      F.concatRange l r <+: F.expand.drop (F.posL k) →
      (F.concatRange l r).length ≤ F.factorLen k) ∧
    (∀ c, F.factors[k]'hk = .char c →
      ∀ l r, l ≤ r → r < k → ¬ (F.concatRange l r <+: F.expand.drop (F.posL k)))

/-- A greedy LZSE factorization is *leftmost-greedy* (`main.tex:411`) if every copy factor selects
the leftmost valid starting factor index `l` achieving the greedy match length. -/
@[expose] def IsLeftmostGreedyLZSE (F : LZSEFactorization α) : Prop :=
  IsGreedyLZSE F ∧
  ∀ k (hk : k < F.size) l r, F.factors[k]'hk = .copy l r →
    ∀ l' r', l' ≤ r' → r' < k →
      F.concatRange l' r' <+: F.expand.drop (F.posL k) →
      (F.concatRange l' r').length = F.factorLen k →
      l ≤ l'

theorem IsLeftmostGreedyLZSE.isGreedy {F : LZSEFactorization α}
    (h : IsLeftmostGreedyLZSE F) : IsGreedyLZSE F := h.1

/-- Prefix invariant used by constructive greedy parsers: `F` is a leftmost-greedy prefix of `T`. -/
@[expose] def IsLeftmostGreedyPrefix (F : LZSEFactorization α) (T : List α) : Prop :=
  (∀ k (hk : k < F.size),
    (∀ l r, l ≤ r → r < k →
      F.concatRange l r <+: T.drop (F.posL k) →
      (F.concatRange l r).length ≤ F.factorLen k) ∧
    (∀ c, F.factors[k]'hk = .char c →
      ∀ l r, l ≤ r → r < k → ¬ (F.concatRange l r <+: T.drop (F.posL k)))) ∧
  (∀ k (hk : k < F.size) l r, F.factors[k]'hk = .copy l r →
    ∀ l' r', l' ≤ r' → r' < k →
      F.concatRange l' r' <+: T.drop (F.posL k) →
      (F.concatRange l' r').length = F.factorLen k →
      l ≤ l')

theorem isLeftmostGreedyPrefix_empty (T : List α) :
    IsLeftmostGreedyPrefix LZSEFactorization.empty T :=
  ⟨fun _ hk ↦ (Nat.not_lt_zero _ hk).elim, fun _ hk ↦ (Nat.not_lt_zero _ hk).elim⟩

theorem isLeftmostGreedyPrefix_iff_of_expand {F : LZSEFactorization α} {T : List α}
    (hexp : F.expand = T) : IsLeftmostGreedyPrefix F T ↔ IsLeftmostGreedyLZSE F := by
  subst hexp
  rfl

/-- Uniqueness of factor strings of any greedy LZSE factorization of a string `T`. -/
theorem IsGreedyLZSE.factorStrs_eq {F₁ F₂ : LZSEFactorization α}
    (h₁ : IsGreedyLZSE F₁) (h₂ : IsGreedyLZSE F₂) (hexp : F₁.expand = F₂.expand) :
    F₁.factorStrs = F₂.factorStrs := by
  have hstep : ∀ k, k ≤ F₁.size → k ≤ F₂.size →
      (∀ i < k, F₁.factorStr i = F₂.factorStr i) →
      (k = F₁.size ↔ k = F₂.size) ∧
      (∀ (hk₁ : k < F₁.size) (hk₂ : k < F₂.size), F₁.factorStr k = F₂.factorStr k) := by
    intro k hk₁ hk₂ hprev
    have hpos : F₁.posL k = F₂.posL k := LZSEFactorization.posL_congr hprev
    have hcr : ∀ l r, l ≤ r → r < k → F₁.concatRange l r = F₂.concatRange l r :=
      fun _ _ hlr hr ↦ LZSEFactorization.concatRange_congr fun j _ hj2 ↦ hprev j (by omega)
    constructor
    · constructor <;> intro heq
      · by_contra hne
        have hlt : k < F₂.size := by omega
        have hlen1 : F₁.expand.length = F₁.posL k := by rw [← F₁.posL_size, heq]
        have hlen2 : F₂.posL k < F₂.expand.length := by
          rw [← F₂.posL_size]
          exact F₂.posL_strictMono_on hlt le_rfl
        rw [hexp, hpos] at hlen1
        omega
      · by_contra hne
        have hlt : k < F₁.size := by omega
        have hlen2 : F₂.expand.length = F₂.posL k := by rw [← F₂.posL_size, heq]
        have hlen1 : F₁.posL k < F₁.expand.length := by
          rw [← F₁.posL_size]
          exact F₁.posL_strictMono_on hlt le_rfl
        rw [← hexp, ← hpos] at hlen2
        omega
    · intro hk₁' hk₂'
      have hlen_le₁ : F₁.factorLen k ≤ F₂.factorLen k := by
        cases hc : F₁.factors[k]'hk₁' with
        | char c =>
          have h1 : F₁.factorLen k = 1 := by
            rw [LZSEFactorization.factorLen_eq_length_factorStr, F₁.factorStr_char hk₁' hc]; rfl
          have h2 := F₂.factorLen_pos hk₂'
          omega
        | copy l r =>
          have hlr : l ≤ r ∧ r < k := by
            have := F₁.valid k hk₁'; rwa [hc] at this
          have hpref : F₂.concatRange l r <+: F₂.expand.drop (F₂.posL k) := by
            rw [← hcr l r hlr.1 hlr.2, ← hexp, ← hpos, ← F₁.factorStr_copy hk₁' hc]
            exact F₁.factorStr_isPrefix_drop hk₁'
          have hle := (h₂ k hk₂').1 l r hlr.1 hlr.2 hpref
          rw [← hcr l r hlr.1 hlr.2, ← F₁.factorStr_copy hk₁' hc] at hle
          exact hle
      have hlen_le₂ : F₂.factorLen k ≤ F₁.factorLen k := by
        cases hc : F₂.factors[k]'hk₂' with
        | char c =>
          have h2 : F₂.factorLen k = 1 := by
            rw [LZSEFactorization.factorLen_eq_length_factorStr, F₂.factorStr_char hk₂' hc]; rfl
          have h1 := F₁.factorLen_pos hk₁'
          omega
        | copy l r =>
          have hlr : l ≤ r ∧ r < k := by
            have := F₂.valid k hk₂'; rwa [hc] at this
          have hpref : F₁.concatRange l r <+: F₁.expand.drop (F₁.posL k) := by
            rw [hcr l r hlr.1 hlr.2, hexp, hpos, ← F₂.factorStr_copy hk₂' hc]
            exact F₂.factorStr_isPrefix_drop hk₂'
          have hle := (h₁ k hk₁').1 l r hlr.1 hlr.2 hpref
          rw [hcr l r hlr.1 hlr.2, ← F₂.factorStr_copy hk₂' hc] at hle
          exact hle
      have hlen_eq : F₁.factorLen k = F₂.factorLen k := le_antisymm hlen_le₁ hlen_le₂
      rw [F₁.factorStr_eq_extract hk₁', F₂.factorStr_eq_extract hk₂', hexp, hpos, hlen_eq]
  have hprefix : ∀ k, k ≤ min F₁.size F₂.size → ∀ i < k, F₁.factorStr i = F₂.factorStr i := by
    intro k
    induction k with
    | zero => intro _ i hi; omega
    | succ k ih =>
      intro hk i hi
      have hprev := ih (by omega)
      by_cases hik : i < k
      · exact hprev i hik
      · have heq : i = k := by omega
        subst heq
        exact (hstep i (by omega) (by omega) hprev).2 (by omega) (by omega)
  have hsz : F₁.size = F₂.size := by
    let m := min F₁.size F₂.size
    have hm := (hstep m (Nat.min_le_left _ _) (Nat.min_le_right _ _) (hprefix m le_rfl)).1
    by_cases h : F₁.size ≤ F₂.size
    · have hm1 : m = F₁.size := Nat.min_eq_left h
      exact hm1.symm.trans (hm.mp hm1)
    · have hm2 : m = F₂.size := Nat.min_eq_right (le_of_not_ge h)
      exact (hm.mpr hm2).symm.trans hm2
  exact LZSEFactorization.factorStrs_ext hsz fun i hi ↦
    hprefix (min F₁.size F₂.size) le_rfl i (by omega)

theorem IsGreedyLZSE.size_eq {F₁ F₂ : LZSEFactorization α}
    (h₁ : IsGreedyLZSE F₁) (h₂ : IsGreedyLZSE F₂) (hexp : F₁.expand = F₂.expand) :
    F₁.size = F₂.size := by
  have h := congrArg List.length (h₁.factorStrs_eq h₂ hexp)
  simpa only [LZSEFactorization.length_factorStrs] using h

theorem IsLeftmostGreedyLZSE.factors_eq {F₁ F₂ : LZSEFactorization α}
    (h₁ : IsLeftmostGreedyLZSE F₁) (h₂ : IsLeftmostGreedyLZSE F₂)
    (hexp : F₁.expand = F₂.expand) : F₁.factors = F₂.factors := by
  have hstrs := h₁.1.factorStrs_eq h₂.1 hexp
  have hsz := h₁.1.size_eq h₂.1 hexp
  have hfstr : ∀ i, i < F₁.size → F₁.factorStr i = F₂.factorStr i := by
    intro i hi
    have hi1 : i < F₁.factorStrs.length := by
      simpa only [LZSEFactorization.length_factorStrs] using hi
    have hi2 : i < F₂.factorStrs.length := by
      simpa only [LZSEFactorization.length_factorStrs, ← hsz] using hi
    rw [← F₁.getElem_factorStrs hi1, ← F₂.getElem_factorStrs hi2]
    simp only [hstrs]
  have hpos : ∀ i, i ≤ F₁.size → F₁.posL i = F₂.posL i :=
    fun i hi ↦ LZSEFactorization.posL_congr fun j hj ↦ hfstr j (lt_of_lt_of_le hj hi)
  have hcr : ∀ l r, l ≤ r → r < F₁.size → F₁.concatRange l r = F₂.concatRange l r :=
    fun _ _ hlr hr ↦ LZSEFactorization.concatRange_congr fun j _ hj2 ↦ hfstr j (by omega)
  apply List.ext_getElem hsz
  intro k hk₁ hk₂
  have hfl : F₁.factorLen k = F₂.factorLen k := by
    simp only [LZSEFactorization.factorLen_eq_length_factorStr, hfstr k hk₁]
  cases hc₁ : F₁.factors[k]'hk₁ with
  | char c₁ =>
    cases hc₂ : F₂.factors[k]'hk₂ with
    | char c₂ =>
      have h1 := hfstr k hk₁
      rw [F₁.factorStr_char hk₁ hc₁, F₂.factorStr_char hk₂ hc₂] at h1
      simp only [List.cons.injEq, and_true] at h1
      rw [h1]
    | copy l₂ r₂ =>
      have hlr₂ : l₂ ≤ r₂ ∧ r₂ < k := by have := F₂.valid k hk₂; rwa [hc₂] at this
      have hp : F₁.concatRange l₂ r₂ <+: F₁.expand.drop (F₁.posL k) := by
        rw [hcr l₂ r₂ hlr₂.1 (lt_trans hlr₂.2 hk₁), hexp, hpos k (le_of_lt hk₁),
          ← F₂.factorStr_copy hk₂ hc₂]
        exact F₂.factorStr_isPrefix_drop hk₂
      exact ((h₁.1 k hk₁).2 c₁ hc₁ l₂ r₂ hlr₂.1 hlr₂.2 hp).elim
  | copy l₁ r₁ =>
    have hlr₁ : l₁ ≤ r₁ ∧ r₁ < k := by have := F₁.valid k hk₁; rwa [hc₁] at this
    cases hc₂ : F₂.factors[k]'hk₂ with
    | char c₂ =>
      have hp : F₂.concatRange l₁ r₁ <+: F₂.expand.drop (F₂.posL k) := by
        rw [← hcr l₁ r₁ hlr₁.1 (lt_trans hlr₁.2 hk₁), ← hexp, ← hpos k (le_of_lt hk₁),
          ← F₁.factorStr_copy hk₁ hc₁]
        exact F₁.factorStr_isPrefix_drop hk₁
      exact ((h₂.1 k hk₂).2 c₂ hc₂ l₁ r₁ hlr₁.1 hlr₁.2 hp).elim
    | copy l₂ r₂ =>
      have hlr₂ : l₂ ≤ r₂ ∧ r₂ < k := by have := F₂.valid k hk₂; rwa [hc₂] at this
      have hp₁ : F₁.concatRange l₂ r₂ <+: F₁.expand.drop (F₁.posL k) := by
        rw [hcr l₂ r₂ hlr₂.1 (lt_trans hlr₂.2 hk₁), hexp, hpos k (le_of_lt hk₁),
          ← F₂.factorStr_copy hk₂ hc₂]
        exact F₂.factorStr_isPrefix_drop hk₂
      have hlen₁ : (F₁.concatRange l₂ r₂).length = F₁.factorLen k := by
        rw [hcr l₂ r₂ hlr₂.1 (lt_trans hlr₂.2 hk₁), ← F₂.factorStr_copy hk₂ hc₂]
        exact hfl.symm
      have hl_le₁ : l₁ ≤ l₂ := h₁.2 k hk₁ l₁ r₁ hc₁ l₂ r₂ hlr₂.1 hlr₂.2 hp₁ hlen₁
      have hp₂ : F₂.concatRange l₁ r₁ <+: F₂.expand.drop (F₂.posL k) := by
        rw [← hcr l₁ r₁ hlr₁.1 (lt_trans hlr₁.2 hk₁), ← hexp, ← hpos k (le_of_lt hk₁),
          ← F₁.factorStr_copy hk₁ hc₁]
        exact F₁.factorStr_isPrefix_drop hk₁
      have hlen₂ : (F₂.concatRange l₁ r₁).length = F₂.factorLen k := by
        rw [← hcr l₁ r₁ hlr₁.1 (lt_trans hlr₁.2 hk₁), ← F₁.factorStr_copy hk₁ hc₁]
        exact hfl
      have hl_le₂ : l₂ ≤ l₁ := h₂.2 k hk₂ l₂ r₂ hc₂ l₁ r₁ hlr₁.1 hlr₁.2 hp₂ hlen₂
      have hl_eq : l₁ = l₂ := le_antisymm hl_le₁ hl_le₂
      subst hl_eq
      have hr_eq : r₁ = r₂ := by
        have hposR : F₁.posR r₁ = F₁.posR r₂ := by
          have hlen_a := F₁.concatRange_length_eq_posR_sub_posL hlr₁.1
          have hlen_b := F₁.concatRange_length_eq_posR_sub_posL hlr₂.1
          have hcr_eq : (F₁.concatRange l₁ r₁).length = (F₁.concatRange l₁ r₂).length := by
            rw [← F₁.factorStr_copy hk₁ hc₁, hlen₁]; rfl
          have h1 : F₁.posL l₁ ≤ F₁.posR r₁ := by
            rw [← F₁.posL_succ]; exact F₁.posL_mono (by omega)
          have h2 : F₁.posL l₁ ≤ F₁.posR r₂ := by
            rw [← F₁.posL_succ]; exact F₁.posL_mono (by omega)
          omega
        by_contra hne
        have hk_sz : k < F₁.size := hk₁
        have hr1_le : r₁ + 1 ≤ F₁.size := by omega
        have hr2_le : r₂ + 1 ≤ F₁.size := by omega
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have := F₁.posL_strictMono_on (Nat.succ_lt_succ hlt) hr2_le
          rw [LZSEFactorization.posL_succ, LZSEFactorization.posL_succ] at this
          omega
        · have := F₁.posL_strictMono_on (Nat.succ_lt_succ hgt) hr1_le
          rw [LZSEFactorization.posL_succ, LZSEFactorization.posL_succ] at this
          omega
      rw [hr_eq]

theorem IsGreedyLZSE.take {F : LZSEFactorization α} (h : IsGreedyLZSE F) {k : ℕ}
    (hk : k ≤ F.size) : IsGreedyLZSE (F.take k) := by
  intro i hi
  rw [LZSEFactorization.size_take, Nat.min_eq_left hk] at hi
  have hi' : i < F.size := lt_of_lt_of_le hi hk
  have hpos : (F.take k).posL i = F.posL i := F.posL_take_of_le k (by omega)
  have hflen : (F.take k).factorLen i = F.factorLen i := F.factorLen_take_of_lt k (by omega)
  have hdrop : (F.take k).expand.drop ((F.take k).posL i) <+: F.expand.drop (F.posL i) := by
    rw [F.expand_take hk, hpos, List.drop_take]
    exact List.take_prefix _ _
  constructor
  · intro l r hlr hr hpref
    have hcr : (F.take k).concatRange l r = F.concatRange l r :=
      F.concatRange_take k hlr (by omega)
    rw [hcr, hflen]
    exact (h i hi').1 l r hlr hr (hcr ▸ hpref.trans hdrop)
  · intro c hc l r hlr hr hpref
    have hc' : F.factors[i]'hi' = .char c := by
      simpa only [LZSEFactorization.take, List.getElem_take] using hc
    have hcr : (F.take k).concatRange l r = F.concatRange l r :=
      F.concatRange_take k hlr (by omega)
    exact (h i hi').2 c hc' l r hlr hr (hcr ▸ hpref.trans hdrop)

/-! ## Constructive Leftmost-Greedy LZSE Parser -/

section ConstructiveGreedy

variable [DecidableEq α]

/-- Best copy candidate `(r, len)` from a fixed starting factor `l < F.size` matching a prefix
of `rem`, or `none` if `F_l` is not a prefix of `rem`. -/
private def bestCopyFromAux (F : LZSEFactorization α) (rem : List α) (l : ℕ) :
    ℕ → ℕ → Option (ℕ × ℕ)
  | _, 0 => none
  | r, fuel + 1 =>
    let cand := F.concatRange l r
    if cand <+: rem then
      match bestCopyFromAux F rem l (r + 1) fuel with
      | some res => some res
      | none => some (r, cand.length)
    else
      none

private theorem bestCopyFromAux_spec (F : LZSEFactorization α) (rem : List α) (l : ℕ) :
    ∀ (r fuel : ℕ), l ≤ r → r + fuel = F.size →
      match bestCopyFromAux F rem l r fuel with
      | none => ∀ r', r ≤ r' → r' < F.size → ¬ (F.concatRange l r' <+: rem)
      | some (rBest, len) =>
          r ≤ rBest ∧ rBest < F.size ∧
          F.concatRange l rBest <+: rem ∧
          len = (F.concatRange l rBest).length ∧
          ∀ r', r ≤ r' → r' < F.size → F.concatRange l r' <+: rem →
            (F.concatRange l r').length ≤ len := by
  intro r fuel
  induction fuel generalizing r with
  | zero =>
    intro _ hsz
    simp only [bestCopyFromAux]
    intro r' hr' hlt
    omega
  | succ fuel ih =>
    intro hlr hsz
    simp only [bestCopyFromAux]
    split_ifs with hpref
    · have ih' := ih (r + 1) (by omega) (by omega)
      cases hnext : bestCopyFromAux F rem l (r + 1) fuel with
      | none =>
        rw [hnext] at ih'
        refine ⟨le_rfl, by omega, hpref, rfl, ?_⟩
        intro r' hr' hlt hp'
        by_cases heq : r' = r
        · subst heq; exact le_rfl
        · exact (ih' r' (by omega) hlt hp').elim
      | some res =>
        rcases res with ⟨rBest, len⟩
        rw [hnext] at ih'
        rcases ih' with ⟨h1, h2, h3, h4, h5⟩
        refine ⟨by omega, h2, h3, h4, ?_⟩
        intro r' hr' hlt hp'
        by_cases heq : r' = r
        · subst heq
          rw [h4, F.length_concatRange hlr, F.length_concatRange (by omega)]
          exact Finset.sum_le_sum_of_subset (Finset.Icc_subset_Icc le_rfl (by omega))
        · exact h5 r' (by omega) hlt hp'
    · intro r' hr' hlt hp'
      exact hpref ((F.concatRange_prefix_of_le hlr hr').trans hp')

/-- Pick the best leftmost copy candidate `(l, r, len)` across all `l < F.size`. -/
private def bestCopyAux (F : LZSEFactorization α) (rem : List α) :
    ℕ → ℕ → Option (ℕ × ℕ × ℕ)
  | _, 0 => none
  | l, fuel + 1 =>
    let cur := (bestCopyFromAux F rem l l (F.size - l)).map fun (r, len) ↦ (l, r, len)
    let rest := bestCopyAux F rem (l + 1) fuel
    match cur, rest with
    | none, rest => rest
    | some c, none => some c
    | some (l₁, r₁, len₁), some (l₂, r₂, len₂) =>
      if len₂ > len₁ then some (l₂, r₂, len₂) else some (l₁, r₁, len₁)

private theorem bestCopyAux_spec (F : LZSEFactorization α) (rem : List α) :
    ∀ (l fuel : ℕ), l + fuel = F.size →
      match bestCopyAux F rem l fuel with
      | none => ∀ l' r', l ≤ l' → l' ≤ r' → r' < F.size → ¬ (F.concatRange l' r' <+: rem)
      | some (lB, rB, lenB) =>
          l ≤ lB ∧ lB ≤ rB ∧ rB < F.size ∧
          F.concatRange lB rB <+: rem ∧
          lenB = (F.concatRange lB rB).length ∧
          (∀ l' r', l ≤ l' → l' ≤ r' → r' < F.size → F.concatRange l' r' <+: rem →
            (F.concatRange l' r').length ≤ lenB) ∧
          (∀ l' r', l ≤ l' → l' ≤ r' → r' < F.size → F.concatRange l' r' <+: rem →
            (F.concatRange l' r').length = lenB → lB ≤ l') := by
  intro l fuel
  induction fuel generalizing l with
  | zero =>
    intro hsz
    simp only [bestCopyAux]
    intro l' r' hl' hlr' hr'
    omega
  | succ fuel ih =>
    intro hsz
    have hcur := bestCopyFromAux_spec F rem l l (F.size - l) le_rfl (by omega)
    have hrest := ih (l + 1) (by omega)
    simp only [bestCopyAux]
    cases hc : bestCopyFromAux F rem l l (F.size - l) with
    | none =>
      rw [hc] at hcur
      simp only [Option.map_none]
      cases hr : bestCopyAux F rem (l + 1) fuel with
      | none =>
        rw [hr] at hrest
        intro l' r' hl' hlr' hr'
        by_cases heq : l' = l
        · subst heq; exact hcur r' hlr' hr'
        · exact hrest l' r' (by omega) hlr' hr'
      | some res =>
        rcases res with ⟨l₂, r₂, len₂⟩
        rw [hr] at hrest
        rcases hrest with ⟨h1, h2, h3, h4, h5, h6, h7⟩
        refine ⟨by omega, h2, h3, h4, h5, ?_, ?_⟩
        · intro l' r' hl' hlr' hr' hp'
          by_cases heq : l' = l
          · subst heq; exact (hcur r' hlr' hr' hp').elim
          · exact h6 l' r' (by omega) hlr' hr' hp'
        · intro l' r' hl' hlr' hr' hp' hlen'
          by_cases heq : l' = l
          · subst heq; exact (hcur r' hlr' hr' hp').elim
          · exact h7 l' r' (by omega) hlr' hr' hp' hlen'
    | some p₁ =>
      rcases p₁ with ⟨r₁, len₁⟩
      rw [hc] at hcur
      rcases hcur with ⟨hc1, hc2, hc3, hc4, hc5⟩
      simp only [Option.map_some]
      cases hr : bestCopyAux F rem (l + 1) fuel with
      | none =>
        rw [hr] at hrest
        refine ⟨le_rfl, hc1, hc2, hc3, hc4, ?_, ?_⟩
        · intro l' r' hl' hlr' hr' hp'
          by_cases heq : l' = l
          · subst heq; exact hc5 r' hlr' hr' hp'
          · exact (hrest l' r' (by omega) hlr' hr' hp').elim
        · intro l' r' hl' hlr' hr' hp' _
          omega
      | some p₂ =>
        rcases p₂ with ⟨l₂, r₂, len₂⟩
        rw [hr] at hrest
        rcases hrest with ⟨h1, h2, h3, h4, h5, h6, h7⟩
        dsimp only
        by_cases hgt : len₂ > len₁
        · simp only [hgt, ↓reduceIte]
          refine ⟨by omega, h2, h3, h4, h5, ?_, ?_⟩
          · intro l' r' hl' hlr' hr' hp'
            by_cases heq : l' = l
            · subst heq; have := hc5 r' hlr' hr' hp'; omega
            · exact h6 l' r' (by omega) hlr' hr' hp'
          · intro l' r' hl' hlr' hr' hp' hlen'
            by_cases heq : l' = l
            · subst heq; have := hc5 r' hlr' hr' hp'; omega
            · exact h7 l' r' (by omega) hlr' hr' hp' hlen'
        · simp only [hgt, ↓reduceIte]
          refine ⟨le_rfl, hc1, hc2, hc3, hc4, ?_, ?_⟩
          · intro l' r' hl' hlr' hr' hp'
            by_cases heq : l' = l
            · subst heq; exact hc5 r' hlr' hr' hp'
            · have := h6 l' r' (by omega) hlr' hr' hp'; omega
          · intro l' r' hl' hlr' hr' hp' _
            omega

/-- Append one leftmost-greedy factor for the nonempty suffix `rem` to `F`. -/
def greedyStep (F : LZSEFactorization α) (rem : List α) (hrem : rem ≠ []) :
    LZSEFactorization α × List α :=
  match h : bestCopyAux F rem 0 F.size with
  | some (l, r, len) =>
    have hspec : 0 ≤ l ∧ l ≤ r ∧ r < F.size ∧ F.concatRange l r <+: rem ∧
        len = (F.concatRange l r).length ∧
        (∀ l' r', 0 ≤ l' → l' ≤ r' → r' < F.size → F.concatRange l' r' <+: rem →
          (F.concatRange l' r').length ≤ len) ∧
        (∀ l' r', 0 ≤ l' → l' ≤ r' → r' < F.size → F.concatRange l' r' <+: rem →
          (F.concatRange l' r').length = len → l ≤ l') := by
      have hs := bestCopyAux_spec F rem 0 F.size (Nat.zero_add _)
      rwa [h] at hs
    (F.push (.copy l r) ⟨hspec.2.1, hspec.2.2.1⟩, rem.drop len)
  | none =>
    (F.push (.char (rem.head hrem)) trivial, rem.tail)

theorem greedyStep_size (F : LZSEFactorization α) (rem : List α) (hrem : rem ≠ []) :
    (greedyStep F rem hrem).1.size = F.size + 1 := by
  unfold greedyStep
  split <;> simp

theorem greedyStep_take (F : LZSEFactorization α) (rem : List α) (hrem : rem ≠ []) :
    (greedyStep F rem hrem).1.take F.size = F := by
  apply LZSEFactorization.ext
  unfold greedyStep
  split <;> simp [LZSEFactorization.factors_take, LZSEFactorization.factors_push,
    LZSEFactorization.size_eq_length_factors]

theorem greedyStep_length_lt (F : LZSEFactorization α) (rem : List α) (hrem : rem ≠ []) :
    (greedyStep F rem hrem).2.length < rem.length := by
  unfold greedyStep
  split
  · rename_i l r len h
    have hs := bestCopyAux_spec F rem 0 F.size (Nat.zero_add _)
    rw [h] at hs
    have hpos : 0 < len := by
      rw [hs.2.2.2.2.1, F.length_concatRange hs.2.1]
      have hmem : l ∈ Finset.Icc l r := Finset.mem_Icc.mpr ⟨le_rfl, hs.2.1⟩
      have h1 : F.factorLen l ≤ ∑ j ∈ Finset.Icc l r, F.factorLen j :=
        Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hmem
      have h2 := F.factorLen_pos (lt_of_le_of_lt hs.2.1 hs.2.2.1)
      omega
    have hrem_pos : 0 < rem.length := List.length_pos_of_ne_nil hrem
    rw [List.length_drop]
    omega
  · cases rem with
    | nil => exact (hrem rfl).elim
    | cons c cs => simp

theorem greedyStep_inv (F : LZSEFactorization α) (T : List α) (rem : List α)
    (hrem : rem ≠ []) (hT : F.expand ++ rem = T) (hg : IsLeftmostGreedyPrefix F T) :
    let res := greedyStep F rem hrem
    res.1.expand ++ res.2 = T ∧ IsLeftmostGreedyPrefix res.1 T := by
  have hrem_eq : T.drop (F.posL F.size) = rem := by
    rw [← hT, F.posL_size, List.drop_left]
  unfold greedyStep
  split
  · rename_i l r len h
    have hs := bestCopyAux_spec F rem 0 F.size (Nat.zero_add _)
    rw [h] at hs
    rcases hs with ⟨_, hlr, hr, hpref, hlen, hmax, hleft⟩
    have hvalid : l ≤ r ∧ r < F.size := ⟨hlr, hr⟩
    set F' := F.push (.copy l r) hvalid
    have hexp' : F'.expand ++ rem.drop len = T := by
      rw [F.expand_push (.copy l r) hvalid, F.factorStr_push_last_copy hvalid, List.append_assoc]
      have htake : F.concatRange l r ++ rem.drop len = rem := by
        rcases hpref with ⟨suf, hsuf⟩
        rw [← hsuf, hlen, List.drop_left]
      rw [htake, hT]
    have hfl_last : F'.factorLen F.size = len := by
      rw [LZSEFactorization.factorLen_eq_length_factorStr, F.factorStr_push_last_copy hvalid, hlen]
    refine ⟨hexp', ?_, ?_⟩
    · intro k hk
      rw [LZSEFactorization.size_push] at hk
      by_cases hlt : k < F.size
      · have hpos : F'.posL k = F.posL k := F.posL_push_of_le _ _ (le_of_lt hlt)
        have hflen : F'.factorLen k = F.factorLen k := by
          simp only [LZSEFactorization.factorLen_eq_length_factorStr, F',
            F.factorStr_push_lt _ _ hlt]
        constructor
        · intro l' r' hlr' hr' hp'
          have hcr : F'.concatRange l' r' = F.concatRange l' r' :=
            F.concatRange_push_of_lt _ _ hlr' (lt_trans hr' hlt)
          rw [hcr, hflen]
          exact (hg.1 k hlt).1 l' r' hlr' hr' (by rwa [hcr, hpos] at hp')
        · intro c hc l' r' hlr' hr' hp'
          have hc' : F.factors[k]'hlt = .char c := by
            have hget : F'.factors[k]'(by simp [F']; omega) = F.factors[k]'hlt :=
              F.getElem_factors_push_lt _ _ hlt _
            exact hget.symm.trans hc
          have hcr : F'.concatRange l' r' = F.concatRange l' r' :=
            F.concatRange_push_of_lt _ _ hlr' (lt_trans hr' hlt)
          exact (hg.1 k hlt).2 c hc' l' r' hlr' hr' (by rwa [hcr, hpos] at hp')
      · have heq : k = F.size := by omega
        subst heq
        have hpos : F'.posL F.size = F.posL F.size := F.posL_push_of_le _ _ le_rfl
        constructor
        · intro l' r' hlr' hr' hp'
          have hcr : F'.concatRange l' r' = F.concatRange l' r' :=
            F.concatRange_push_of_lt _ _ hlr' hr'
          rw [hcr, hfl_last]
          exact hmax l' r' (Nat.zero_le _) hlr' hr' (by rwa [hcr, hpos, hrem_eq] at hp')
        · intro c hc
          have hc' : F'.factors[F.size]'(by simp [F']) = .copy l r :=
            F.getElem_factors_push_last _ _ _
          rw [hc'] at hc
          exact nomatch hc
    · intro k hk l₁ r₁ hc l' r' hlr' hr' hp' hlen'
      rw [LZSEFactorization.size_push] at hk
      by_cases hlt : k < F.size
      · have hpos : F'.posL k = F.posL k := F.posL_push_of_le _ _ (le_of_lt hlt)
        have hflen : F'.factorLen k = F.factorLen k := by
          simp only [LZSEFactorization.factorLen_eq_length_factorStr, F',
            F.factorStr_push_lt _ _ hlt]
        have hc' : F.factors[k]'hlt = .copy l₁ r₁ := by
          have hget : F'.factors[k]'(by simp [F']; omega) = F.factors[k]'hlt :=
            F.getElem_factors_push_lt _ _ hlt _
          exact hget.symm.trans hc
        have hcr : F'.concatRange l' r' = F.concatRange l' r' :=
          F.concatRange_push_of_lt _ _ hlr' (lt_trans hr' hlt)
        exact hg.2 k hlt l₁ r₁ hc' l' r' hlr' hr' (by rwa [hcr, hpos] at hp')
          (by rwa [hcr, hflen] at hlen')
      · have heq : k = F.size := by omega
        subst heq
        have hc' : F'.factors[F.size]'(by simp [F']) = .copy l r :=
          F.getElem_factors_push_last _ _ _
        rw [hc'] at hc
        injection hc with hl_eq _
        subst hl_eq
        have hpos : F'.posL F.size = F.posL F.size := F.posL_push_of_le _ _ le_rfl
        have hcr : F'.concatRange l' r' = F.concatRange l' r' :=
          F.concatRange_push_of_lt _ _ hlr' hr'
        exact hleft l' r' (Nat.zero_le _) hlr' hr' (by rwa [hcr, hpos, hrem_eq] at hp')
          (by rwa [hcr, hfl_last] at hlen')
  · rename_i h
    have hs := bestCopyAux_spec F rem 0 F.size (Nat.zero_add _)
    rw [h] at hs
    set F' := F.push (.char (rem.head hrem)) trivial
    have hexp' : F'.expand ++ rem.tail = T := by
      rw [F.expand_push (.char (rem.head hrem)) trivial, F.factorStr_push_last_char,
        List.append_assoc]
      cases rem with
      | nil => exact (hrem rfl).elim
      | cons c cs => simpa only [List.head_cons, List.tail_cons, List.singleton_append] using hT
    refine ⟨hexp', ?_, ?_⟩
    · intro k hk
      rw [LZSEFactorization.size_push] at hk
      by_cases hlt : k < F.size
      · have hpos : F'.posL k = F.posL k := F.posL_push_of_le _ _ (le_of_lt hlt)
        have hflen : F'.factorLen k = F.factorLen k := by
          simp only [LZSEFactorization.factorLen_eq_length_factorStr, F',
            F.factorStr_push_lt _ _ hlt]
        constructor
        · intro l' r' hlr' hr' hp'
          have hcr : F'.concatRange l' r' = F.concatRange l' r' :=
            F.concatRange_push_of_lt _ _ hlr' (lt_trans hr' hlt)
          rw [hcr, hflen]
          exact (hg.1 k hlt).1 l' r' hlr' hr' (by rwa [hcr, hpos] at hp')
        · intro c hc l' r' hlr' hr' hp'
          have hc' : F.factors[k]'hlt = .char c := by
            have hget : F'.factors[k]'(by simp [F']; omega) = F.factors[k]'hlt :=
              F.getElem_factors_push_lt _ _ hlt _
            exact hget.symm.trans hc
          have hcr : F'.concatRange l' r' = F.concatRange l' r' :=
            F.concatRange_push_of_lt _ _ hlr' (lt_trans hr' hlt)
          exact (hg.1 k hlt).2 c hc' l' r' hlr' hr' (by rwa [hcr, hpos] at hp')
      · have heq : k = F.size := by omega
        subst heq
        have hpos : F'.posL F.size = F.posL F.size := F.posL_push_of_le _ _ le_rfl
        constructor
        · intro l' r' hlr' hr' hp'
          have hcr : F'.concatRange l' r' = F.concatRange l' r' :=
            F.concatRange_push_of_lt _ _ hlr' hr'
          exact (hs l' r' (Nat.zero_le _) hlr' hr' (by rwa [hcr, hpos, hrem_eq] at hp')).elim
        · intro _ _ l' r' hlr' hr' hp'
          have hcr : F'.concatRange l' r' = F.concatRange l' r' :=
            F.concatRange_push_of_lt _ _ hlr' hr'
          exact hs l' r' (Nat.zero_le _) hlr' hr' (by rwa [hcr, hpos, hrem_eq] at hp')
    · intro k hk l₁ r₁ hc l' r' hlr' hr' hp' hlen'
      rw [LZSEFactorization.size_push] at hk
      by_cases hlt : k < F.size
      · have hpos : F'.posL k = F.posL k := F.posL_push_of_le _ _ (le_of_lt hlt)
        have hflen : F'.factorLen k = F.factorLen k := by
          simp only [LZSEFactorization.factorLen_eq_length_factorStr, F',
            F.factorStr_push_lt _ _ hlt]
        have hc' : F.factors[k]'hlt = .copy l₁ r₁ := by
          have hget : F'.factors[k]'(by simp [F']; omega) = F.factors[k]'hlt :=
            F.getElem_factors_push_lt _ _ hlt _
          exact hget.symm.trans hc
        have hcr : F'.concatRange l' r' = F.concatRange l' r' :=
          F.concatRange_push_of_lt _ _ hlr' (lt_trans hr' hlt)
        exact hg.2 k hlt l₁ r₁ hc' l' r' hlr' hr' (by rwa [hcr, hpos] at hp')
          (by rwa [hcr, hflen] at hlen')
      · have heq : k = F.size := by omega
        subst heq
        have hc' : F'.factors[F.size]'(by simp [F']) = .char (rem.head hrem) :=
          F.getElem_factors_push_last _ _ _
        rw [hc'] at hc
        exact nomatch hc

/-- Recursive loop for constructing the leftmost-greedy LZSE factorization. -/
private def greedyLZSELoop (F : LZSEFactorization α) (rem : List α) : LZSEFactorization α :=
  if hrem : rem = [] then F
  else
    let res := greedyStep F rem hrem
    greedyLZSELoop res.1 res.2
termination_by rem.length
decreasing_by exact greedyStep_length_lt F rem hrem

private theorem greedyLZSELoop_spec (F : LZSEFactorization α) (T : List α) (rem : List α)
    (hT : F.expand ++ rem = T) (hg : IsLeftmostGreedyPrefix F T) :
    (greedyLZSELoop F rem).expand = T ∧ IsLeftmostGreedyLZSE (greedyLZSELoop F rem) := by
  unfold greedyLZSELoop
  split_ifs with hrem
  · subst hrem
    rw [List.append_nil] at hT
    exact ⟨hT, (isLeftmostGreedyPrefix_iff_of_expand hT).mp hg⟩
  · have hinv := greedyStep_inv F T rem hrem hT hg
    exact greedyLZSELoop_spec (greedyStep F rem hrem).1 T (greedyStep F rem hrem).2 hinv.1 hinv.2
termination_by rem.length
decreasing_by exact greedyStep_length_lt F rem hrem

/-- The canonical leftmost-greedy LZSE factorization of `T` (`main.tex:209`). -/
def greedyLZSE (T : List α) : LZSEFactorization α :=
  greedyLZSELoop LZSEFactorization.empty T

/-- Size `z_se^g(T)` of the greedy LZSE factorization of `T` (`main.tex:212`). -/
def greedyLZSESize (T : List α) : ℕ :=
  (greedyLZSE T).size

theorem greedyLZSE_expand (T : List α) : (greedyLZSE T).expand = T :=
  (greedyLZSELoop_spec LZSEFactorization.empty T T (by simp) (isLeftmostGreedyPrefix_empty T)).1

theorem isLeftmostGreedyLZSE_greedyLZSE (T : List α) : IsLeftmostGreedyLZSE (greedyLZSE T) :=
  (greedyLZSELoop_spec LZSEFactorization.empty T T (by simp) (isLeftmostGreedyPrefix_empty T)).2

theorem isGreedyLZSE_greedyLZSE (T : List α) : IsGreedyLZSE (greedyLZSE T) :=
  (isLeftmostGreedyLZSE_greedyLZSE T).isGreedy

theorem IsGreedyLZSE.size_eq_greedyLZSESize {F : LZSEFactorization α}
    (h : IsGreedyLZSE F) : F.size = greedyLZSESize F.expand :=
  h.size_eq (isGreedyLZSE_greedyLZSE F.expand) (greedyLZSE_expand F.expand).symm

theorem minLZSESize_le_greedyLZSESize (T : List α) : minLZSESize T ≤ greedyLZSESize T :=
  minLZSESize_le (greedyLZSE T) (greedyLZSE_expand T)

end ConstructiveGreedy

end

end Papers.arxiv_2506_20107
