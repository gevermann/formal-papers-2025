module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kenny Barrese, Jennifer Elder, Pamela E.
   Harris, Anthony Simpson, "Enumerating Flat Fubini Rankings", arXiv:2504.06466,
   https://arxiv.org/abs/2504.06466. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_06466.Content
public import Mathlib.Data.Matrix.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Weakly Flattened Fubini Rankings Ending in One and Composition Matrices

This module formalizes Proposition `\ref{prop:end_in_1}` of *Enumerating Flat Fubini Rankings*
(`arXiv:2504.06466`, Section 3.2) together with a sharp repair and a formal counterexample to the
literal published statement:

- **Composition matrices (`nonemptyColWeakCompMatrices`)**: finite set of nonnegative integer
  matrices with fixed row sums and all column sums at least `1`.
- **Counting rankings ending in `1` (`endInOneWeakFlatCount`)**: number of rankings in
  `weakFlatWeakRunsFRk n k` with content `a` and final value `1`.
- **Repaired formula (`endInOneWeakFlatCount_eq_choose_mul_card_matrices`,
  `endInOneWeakFlatCount_one`)**: for `n ≥ 1`, `k ≥ 2`, and Fubini content `a` of length `n`,
  `endInOneWeakFlatCount n k a = (a[0] - 1).choose (k - 1) * |B'_k(a)|` where `B'_k(a)` consists
  of `(n - 1) × (k - 1)` matrices on rows `a_2, ..., a_n`; for `k = 1`, the count is `1` when
  `a[0] = n` and `0` otherwise.
- **Disproof of the literal proposition (`prop_end_in_1_literal_disproof`)**: the published
  statement (`article.tex:571-578`) uses `n × (k - 1)` matrices including row `a_1` and writes
  `k ≤ a_1 ≠ n - k + 1`; this fails at `n = 4, k = 3, a = [3, 0, 0, 1]` (`0 ≠ 6`) and even under
  the repaired range `2 ≤ k ≤ a_1 ≤ n - k + 1` at `n = 6, k = 3, a = [3, 0, 0, 1, 2, 0]`
  (`4 ≠ 22`).

## Source correspondence

Corresponds to `article.tex` (`arXiv:2504.06466`, Section 3.2,
Proposition `\ref{prop:end_in_1}`, lines 571–590, 592–599, 608–610).

## Formalization notes

See `README.md#formalization-notes` for Proposition `\ref{prop:end_in_1}`: the published
statement includes row `a_1` in the `n × (k - 1)` matrix class `B_k(a)` instead of restricting to
the `(n - 1) × (k - 1)` rows `a_2, ..., a_n`, and writes `k ≤ a_1 ≠ n - k + 1` instead of
`2 ≤ k ≤ a_1 ≤ n - k + 1` (with `k = 1` handled separately).
-/

public section

namespace Papers.arxiv_2504_06466

/-! ### Nonempty-column weak-composition matrices -/

section MatrixClass

/-- The finite set of `rows × cols` nonnegative integer matrices whose `i`-th row sums to
`rowSums i` and whose `j`-th column sums to at least `1`. -/
def nonemptyColWeakCompMatrices (rows cols : ℕ) (rowSums : Fin rows → ℕ) :
    Finset (Matrix (Fin rows) (Fin cols) ℕ) :=
  ((Fintype.piFinset fun i : Fin rows ↦
    Combinatorics.weakCompositions cols (rowSums i)).image
      fun f ↦ Matrix.of fun i j ↦ (f i)[j.1]?.getD 0).filter
    fun B ↦ ∀ j : Fin cols, 1 ≤ ∑ i : Fin rows, B i j

theorem nonemptyColWeakCompMatrices_def (rows cols : ℕ) (rowSums : Fin rows → ℕ) :
    nonemptyColWeakCompMatrices rows cols rowSums =
      ((Fintype.piFinset fun i : Fin rows ↦
        Combinatorics.weakCompositions cols (rowSums i)).image
          fun f ↦ Matrix.of fun i j ↦ (f i)[j.1]?.getD 0).filter
        fun B ↦ ∀ j : Fin cols, 1 ≤ ∑ i : Fin rows, B i j := by
  unfold nonemptyColWeakCompMatrices; rfl

@[simp]
theorem mem_nonemptyColWeakCompMatrices {rows cols : ℕ} {rowSums : Fin rows → ℕ}
    {B : Matrix (Fin rows) (Fin cols) ℕ} :
    B ∈ nonemptyColWeakCompMatrices rows cols rowSums ↔
      (∀ i : Fin rows, ∑ j : Fin cols, B i j = rowSums i) ∧
        (∀ j : Fin cols, 1 ≤ ∑ i : Fin rows, B i j) := by
  rw [nonemptyColWeakCompMatrices_def, Finset.mem_filter, Finset.mem_image]
  constructor
  · rintro ⟨⟨f, hf, rfl⟩, hcol⟩
    rw [Fintype.mem_piFinset] at hf
    refine ⟨fun i ↦ ?_, hcol⟩
    obtain ⟨hlen, hsum⟩ := Combinatorics.mem_weakCompositions_iff.mp (hf i)
    have heq : (∑ j : Fin cols, (Matrix.of fun r c ↦ (f r)[c.1]?.getD 0) i j) =
        ∑ j : Fin cols, (f i)[j.1]'(by omega) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [Matrix.of_apply, List.getElem?_eq_getElem (by omega : j.1 < (f i).length)]
    rw [heq, ← List.sum_ofFn]
    have hlist : (List.ofFn fun j : Fin cols ↦ (f i)[j.1]'(by omega)) = f i := by
      apply List.ext_getElem
      · simp [hlen]
      · intro k hk1 hk2
        simp
    rw [hlist, hsum]
  · rintro ⟨hrow, hcol⟩
    refine ⟨⟨fun i ↦ List.ofFn fun j : Fin cols ↦ B i j, ?_, ?_⟩, hcol⟩
    · rw [Fintype.mem_piFinset]
      intro i
      rw [Combinatorics.mem_weakCompositions_iff]
      refine ⟨by simp, ?_⟩
      rw [List.sum_ofFn]
      exact hrow i
    · ext i j
      simp [Matrix.of_apply]

theorem nonemptyColWeakCompMatrices_eq_empty_of_sum_lt {rows cols : ℕ} {rowSums : Fin rows → ℕ}
    (h : ∑ i : Fin rows, rowSums i < cols) :
    nonemptyColWeakCompMatrices rows cols rowSums = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro B hB
  rw [mem_nonemptyColWeakCompMatrices] at hB
  have h1 : cols ≤ ∑ j : Fin cols, ∑ i : Fin rows, B i j := by
    calc cols = ∑ _j : Fin cols, 1 := by simp
      _ ≤ ∑ j : Fin cols, ∑ i : Fin rows, B i j := Finset.sum_le_sum fun j _ ↦ hB.2 j
  have h2 : ∑ j : Fin cols, ∑ i : Fin rows, B i j = ∑ i : Fin rows, rowSums i := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ hB.1 i
  omega

theorem nonemptyColWeakCompMatrices_zero_cols_eq_empty {rows : ℕ} {rowSums : Fin rows → ℕ}
    (h : ∃ i : Fin rows, rowSums i ≠ 0) :
    nonemptyColWeakCompMatrices rows 0 rowSums = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro B hB
  rw [mem_nonemptyColWeakCompMatrices] at hB
  obtain ⟨i, hi⟩ := h
  have h0 := hB.1 i
  simp at h0
  exact hi h0.symm

theorem card_nonemptyColWeakCompMatrices_two_cols {rows : ℕ} {rowSums : Fin rows → ℕ}
    (hsum : 1 ≤ ∑ i : Fin rows, rowSums i) :
    (nonemptyColWeakCompMatrices rows 2 rowSums).card =
      (∏ i : Fin rows, (rowSums i + 1)) - 2 := by
  let V := ∀ i : Fin rows, Fin (rowSums i + 1)
  let zeroVec : V := fun _ ↦ 0
  let rowVec : V := fun i ↦ ⟨rowSums i, Nat.lt_succ_self _⟩
  have hne_vecs : zeroVec ≠ rowVec := by
    intro heq
    have h0 : ∑ i : Fin rows, rowSums i = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      have hi := congrArg Fin.val (congrFun heq i)
      simpa [zeroVec, rowVec] using hi.symm
    omega
  let T : Finset V := (Finset.univ.erase rowVec).erase zeroVec
  have hT_card : T.card = (∏ i : Fin rows, (rowSums i + 1)) - 2 := by
    have h1 : (Finset.univ.erase rowVec : Finset V).card =
        (∏ i : Fin rows, (rowSums i + 1)) - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_pi]
      simp [Fintype.card_fin]
    have hmem0 : zeroVec ∈ (Finset.univ.erase rowVec : Finset V) :=
      Finset.mem_erase.mpr ⟨hne_vecs, Finset.mem_univ _⟩
    rw [Finset.card_erase_of_mem hmem0, h1]
    omega
  rw [← hT_card]
  symm
  refine Finset.card_bij
    (fun (x : V) _ ↦ Matrix.of fun i (j : Fin 2) ↦ if j = 0 then (x i).1 else rowSums i - (x i).1)
    (fun x hx ↦ ?_) (fun x₁ _ x₂ _ heq ↦ ?_) (fun B hB ↦ ?_)
  · simp only [T, Finset.mem_erase, Finset.mem_univ, and_true] at hx
    obtain ⟨hne0, hneR⟩ := hx
    rw [mem_nonemptyColWeakCompMatrices]
    refine ⟨fun i ↦ ?_, fun j ↦ ?_⟩
    · simp only [Fin.sum_univ_two, Matrix.of_apply, ↓reduceIte, Fin.isValue]
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (by decide))]
      have hle : (x i).1 ≤ rowSums i := Nat.lt_succ_iff.mp (x i).isLt
      omega
    · fin_cases j
      · have hex : ∃ i : Fin rows, 0 < (x i).1 := by
          by_contra hnot
          push Not at hnot
          apply hne0
          funext i
          ext
          exact Nat.le_zero.mp (hnot i)
        obtain ⟨i₀, hi₀⟩ := hex
        have hterm : (Matrix.of fun r (c : Fin 2) ↦
            if c = 0 then (x r).1 else rowSums r - (x r).1) i₀ 0 = (x i₀).1 := by
          simp [Matrix.of_apply]
        calc 1 ≤ (x i₀).1 := hi₀
          _ = (Matrix.of fun r (c : Fin 2) ↦
                if c = 0 then (x r).1 else rowSums r - (x r).1) i₀ 0 := hterm.symm
          _ ≤ ∑ i : Fin rows, (Matrix.of fun r (c : Fin 2) ↦
                if c = 0 then (x r).1 else rowSums r - (x r).1) i 0 :=
              Finset.single_le_sum (f := fun i ↦ (Matrix.of fun r (c : Fin 2) ↦
                if c = 0 then (x r).1 else rowSums r - (x r).1) i 0)
                (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i₀)
      · have hex : ∃ i : Fin rows, (x i).1 < rowSums i := by
          by_contra hnot
          push Not at hnot
          apply hneR
          funext i
          ext
          have hle : (x i).1 ≤ rowSums i := Nat.lt_succ_iff.mp (x i).isLt
          have hge := hnot i
          change (x i).1 = rowSums i
          omega
        obtain ⟨i₀, hi₀⟩ := hex
        have hterm : (Matrix.of fun r (c : Fin 2) ↦
            if c = 0 then (x r).1 else rowSums r - (x r).1) i₀ 1 = rowSums i₀ - (x i₀).1 := by
          simp [Matrix.of_apply]
        calc 1 ≤ rowSums i₀ - (x i₀).1 := by omega
          _ = (Matrix.of fun r (c : Fin 2) ↦
                if c = 0 then (x r).1 else rowSums r - (x r).1) i₀ 1 := hterm.symm
          _ ≤ ∑ i : Fin rows, (Matrix.of fun r (c : Fin 2) ↦
                if c = 0 then (x r).1 else rowSums r - (x r).1) i 1 :=
              Finset.single_le_sum (f := fun i ↦ (Matrix.of fun r (c : Fin 2) ↦
                if c = 0 then (x r).1 else rowSums r - (x r).1) i 1)
                (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i₀)
  · funext i
    ext
    have h0 := congrArg (fun M : Matrix (Fin rows) (Fin 2) ℕ ↦ M i 0) heq
    simpa [Matrix.of_apply] using h0
  · rw [mem_nonemptyColWeakCompMatrices] at hB
    obtain ⟨hrow, hcol⟩ := hB
    have hle : ∀ i : Fin rows, B i 0 ≤ rowSums i := fun i ↦ by
      have hr := hrow i
      simp only [Fin.sum_univ_two] at hr
      omega
    let x : V := fun i ↦ ⟨B i 0, Nat.lt_succ_of_le (hle i)⟩
    have hx_mem : x ∈ T := by
      simp only [T, Finset.mem_erase, Finset.mem_univ, and_true]
      refine ⟨fun heq ↦ ?_, fun heq ↦ ?_⟩
      · have hc0 := hcol 0
        have hsum0 : ∑ i : Fin rows, B i 0 = 0 := Finset.sum_eq_zero fun i _ ↦ by
          have := congrArg Fin.val (congrFun heq i)
          simpa [x, zeroVec] using this
        omega
      · have hc1 := hcol 1
        have hsum1 : ∑ i : Fin rows, B i 1 = 0 := Finset.sum_eq_zero fun i _ ↦ by
          have hri := hrow i
          simp only [Fin.sum_univ_two] at hri
          have hval : B i 0 = rowSums i := by
            have := congrArg Fin.val (congrFun heq i)
            simpa [x, rowVec] using this
          omega
        omega
    refine ⟨x, hx_mem, ?_⟩
    ext i j
    fin_cases j
    · simp [x, Matrix.of_apply]
    · have hri := hrow i
      simp only [Fin.sum_univ_two] at hri
      simp only [x, Matrix.of_apply]
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (by decide))]
      change rowSums i - B i 0 = B i 1
      omega

end MatrixClass

/-! ### Weakly flattened rankings ending in `1` and repaired Proposition `\ref{prop:end_in_1}` -/

section EndInOne

/-- Number of weakly flattened Fubini rankings of length `n` with `k` runs of weak ascents,
content `a`, and final entry `1`. -/
def endInOneWeakFlatCount (n k : ℕ) (a : List ℕ) : ℕ :=
  ((weakFlatWeakRunsFRk n k).filter fun r ↦ content r = a ∧ (toWord r).getLast? = some 1).card

theorem endInOneWeakFlatCount_def (n k : ℕ) (a : List ℕ) :
    endInOneWeakFlatCount n k a =
      ((weakFlatWeakRunsFRk n k).filter fun r ↦
        content r = a ∧ (toWord r).getLast? = some 1).card := by
  unfold endInOneWeakFlatCount; rfl

/-- For `n ≥ 1`, a ranking `r : Fin n → Fin n` ends in 1-indexed value `1` iff `r (n - 1) = 0`. -/
theorem getLast?_toWord_eq_some_one_iff {n : ℕ} (hn : 1 ≤ n) (r : Fin n → Fin n) :
    (toWord r).getLast? = some 1 ↔ (r ⟨n - 1, by omega⟩ : ℕ) = 0 := by
  rw [List.getLast?_eq_getElem?]
  have hlt : n - 1 < (toWord r).length := by rw [length_toWord]; omega
  have hlen : (toWord r).length - 1 = n - 1 := by rw [length_toWord]
  rw [hlen, List.getElem?_eq_getElem hlt, getElem_toWord]
  simp only [Option.some.injEq]
  omega

private theorem isFubiniContent_getElem_zero_pos {a : List ℕ} (ha : IsFubiniContent a)
    (hlen : 1 ≤ a.length) : 0 < a[0] := by
  have hfilt := expandReducedContent_filter_pos ha
  have hsum : (a.filter fun x ↦ decide (0 < x)).sum = a.sum := sum_filter_pos_eq_sum a
  have ha_sum := ((isFubiniContent_def a).mp ha).1
  cases h : a.filter fun x ↦ decide (0 < x) with
  | nil =>
    rw [h] at hsum
    simp only [List.sum_nil] at hsum
    omega
  | cons x xs =>
    have hxmem : x ∈ a.filter fun x ↦ decide (0 < x) := by rw [h]; simp
    have hxpos : 0 < x := by simpa using (List.mem_filter.mp hxmem).2
    rw [h, expandReducedContent_cons] at hfilt
    have h0 : a[0]? = some x := by
      have := congrArg (fun l : List ℕ ↦ l[0]?) hfilt
      simpa using this.symm
    rw [List.getElem?_eq_getElem hlen, Option.some.injEq] at h0
    omega

theorem card_posCompositionsOfLength {k m : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m) :
    (Combinatorics.posCompositionsOfLength k m).card = (m - 1).choose (k - 1) := by
  induction m using Nat.strong_induction_on generalizing k with
  | ind m ih =>
    rcases m with _ | m'
    · omega
    · rcases m' with _ | m''
      · rcases eq_or_lt_of_le hk with rfl | hk2
        · simp [Combinatorics.posCompositionsOfLength_one_left]
        · rw [Combinatorics.posCompositionsOfLength_eq_empty_of_lt (by omega)]
          simp [Nat.choose_eq_zero_of_lt (by omega : 0 < k - 1)]
      · rcases k with _ | k'
        · omega
        · rcases k' with _ | k''
          · simp [Combinatorics.posCompositionsOfLength_one_left]
          · let A := (Combinatorics.posCompositionsOfLength (k'' + 1) (m'' + 1)).image
              (List.cons 1)
            let B := (Combinatorics.posCompositionsOfLength (k'' + 2) (m'' + 1)).image
              fun L ↦ match L with | [] => [] | c :: cs => (c + 1) :: cs
            have hAB : Combinatorics.posCompositionsOfLength (k'' + 2) (m'' + 2) = A ∪ B := by
              ext L
              simp only [Combinatorics.mem_posCompositionsOfLength_iff, Finset.mem_union,
                Finset.mem_image, A, B]
              constructor
              · rintro ⟨hlen, hpos, hsum⟩
                rcases L with _ | ⟨c, cs⟩
                · simp at hlen
                · have hc : 1 ≤ c := hpos c (by simp)
                  simp only [List.length_cons, List.sum_cons] at hlen hsum
                  rcases eq_or_lt_of_le hc with rfl | hc2
                  · refine Or.inl ⟨cs, ⟨by omega,
                      fun x hx ↦ hpos x (by simp [hx]), by omega⟩, rfl⟩
                  · refine Or.inr ⟨(c - 1) :: cs, ⟨by simp; omega, fun x hx ↦ ?_,
                      by simp; omega⟩, ?_⟩
                    · rcases List.mem_cons.mp hx with rfl | hx
                      · omega
                      · exact hpos x (by simp [hx])
                    · simp [show c - 1 + 1 = c by omega]
              · rintro (⟨L₀, ⟨hlen, hpos, hsum⟩, rfl⟩ | ⟨L₀, ⟨hlen, hpos, hsum⟩, rfl⟩)
                · refine ⟨by simp [hlen], fun x hx ↦ ?_, by simp [hsum]; omega⟩
                  rcases List.mem_cons.mp hx with rfl | hx
                  · exact le_rfl
                  · exact hpos x hx
                · rcases L₀ with _ | ⟨c, cs⟩
                  · simp at hlen
                  · have hc : 1 ≤ c := hpos c (by simp)
                    simp only [List.length_cons, List.sum_cons] at hlen hsum
                    refine ⟨by simp; omega, fun x hx ↦ ?_, by simp; omega⟩
                    rcases List.mem_cons.mp hx with rfl | hx
                    · omega
                    · exact hpos x (by simp [hx])
            have hdisj : Disjoint A B := by
              rw [Finset.disjoint_left]
              intro L hLA hLB
              simp only [A, B, Finset.mem_image] at hLA hLB
              obtain ⟨L₁, _, rfl⟩ := hLA
              obtain ⟨L₂, hL₂, hEq⟩ := hLB
              rw [Combinatorics.mem_posCompositionsOfLength_iff] at hL₂
              rcases L₂ with _ | ⟨c, cs⟩
              · simp at hL₂
              · have hcpos : 1 ≤ c := hL₂.2.1 c (by simp)
                have hc := (List.cons.inj hEq).1
                omega
            have hA_card : A.card =
                (Combinatorics.posCompositionsOfLength (k'' + 1) (m'' + 1)).card :=
              Finset.card_image_of_injective _ fun _ _ h ↦ (List.cons.inj h).2
            have hB_card : B.card =
                (Combinatorics.posCompositionsOfLength (k'' + 2) (m'' + 1)).card := by
              refine Finset.card_image_of_injOn fun L₁ h₁ L₂ h₂ heq ↦ ?_
              rw [Finset.mem_coe, Combinatorics.mem_posCompositionsOfLength_iff] at h₁ h₂
              rcases L₁ with _ | ⟨c₁, cs₁⟩
              · simp at h₁
              · rcases L₂ with _ | ⟨c₂, cs₂⟩
                · simp at h₂
                · simp only [List.cons.injEq, Nat.add_right_cancel_iff] at heq
                  rw [heq.1, heq.2]
            rw [hAB, Finset.card_union_of_disjoint hdisj, hA_card, hB_card,
              ih (m'' + 1) (by omega) (k := k'' + 1) (by omega) (by omega),
              ih (m'' + 1) (by omega) (k := k'' + 2) (by omega) (by omega)]
            simp only [Nat.add_sub_cancel]
            simpa [add_comm] using (Nat.choose_succ_succ m'' k'').symm

/-- Case `k = 1` of Proposition `\ref{prop:end_in_1}`: a weakly flattened Fubini ranking with a
single run of weak ascents ending in `1` must be the all-`1` word `(1, ..., 1)`. -/
theorem endInOneWeakFlatCount_one {n : ℕ} {a : List ℕ} (hn : 1 ≤ n)
    (ha : IsFubiniContent a) (hlen : a.length = n) :
    endInOneWeakFlatCount n 1 a = if a[0]'(by omega) = n then 1 else 0 := by
  rw [endInOneWeakFlatCount_def]
  let r₀ : Fin n → Fin n := fun _ ↦ ⟨0, hn⟩
  have hr₀_word : toWord r₀ = List.replicate n 1 := by
    apply List.ext_getElem
    · simp
    · intro i hi1 hi2
      simp [r₀]
  have hr₀_mem : r₀ ∈ weakFlatWeakRunsFRk n 1 := by
    rw [mem_weakFlatWeakRunsFRk]
    have hrun : weakAscentRunCount (toWord r₀) = 1 := by
      rw [weakAscentRunCount_eq_one_iff_pairwise_le (by rw [hr₀_word]; simp [show n ≠ 0 by omega]),
        hr₀_word]
      exact List.pairwise_replicate.mpr (Or.inr le_rfl)
    have hflat : IsWeaklyFlattenedWeakAscent (toWord r₀) :=
      (isFlattenedWeakAscent_of_weakAscentRunCount_le_one (by omega)).isWeaklyFlattenedWeakAscent
    have hfub : IsFubiniRanking r₀ := by
      rw [isFubiniRanking_def]
      intro i ⟨p, hp⟩
      have hi0 : i = ⟨0, hn⟩ := by simpa [r₀] using hp.symm
      subst hi0
      simp [r₀]
    exact ⟨hfub, hflat, hrun⟩
  have hr₀_last : (toWord r₀).getLast? = some 1 := by
    rw [getLast?_toWord_eq_some_one_iff hn]
  have hr₀_content : content r₀ = n :: List.replicate (n - 1) 0 := by
    apply List.ext_getElem
    · simp; omega
    · intro i hi1 hi2
      rw [length_content] at hi1
      rw [getElem_content, rankMultiplicity_def]
      rcases i with _ | i'
      · have huniv : (Finset.univ.filter fun p : Fin n ↦ r₀ p = ⟨0, hn⟩) = Finset.univ := by
          ext p; simp [r₀]
        simp [huniv]
      · have hempty :
            (Finset.univ.filter fun p : Fin n ↦ r₀ p = ⟨i' + 1, hi1⟩) = ∅ := by
          ext p; simp [r₀]
        simp [hempty]
  split_ifs with ha0
  · have ha_eq : a = n :: List.replicate (n - 1) 0 := by
      apply List.ext_getElem
      · simp [hlen]; omega
      · intro i hi1 hi2
        rcases i with _ | i'
        · simpa using ha0
        · have hi'_lt : i' < n - 1 := by omega
          have hz := (((isFubiniContent_def a).mp ha).2 0 (by omega) (by rw [ha0]; omega)).2
            (i' + 1) hi1 (by omega) (by rw [ha0]; omega)
          simpa [List.getElem_replicate, hi'_lt] using hz
    have hsingleton :
        ((weakFlatWeakRunsFRk n 1).filter fun r ↦
          content r = a ∧ (toWord r).getLast? = some 1) = {r₀} := by
      ext r
      simp only [Finset.mem_filter, mem_weakFlatWeakRunsFRk, Finset.mem_singleton]
      constructor
      · rintro ⟨⟨_, _, hrun⟩, _, hlast⟩
        have hpw := (weakAscentRunCount_le_one_iff_pairwise_le (toWord r)).mp (by omega)
        have hlast1 : (r ⟨n - 1, by omega⟩ : ℕ) = 0 :=
          (getLast?_toWord_eq_some_one_iff hn r).mp hlast
        funext j
        ext
        have hj_le : (toWord r)[j.1]'(by simp) ≤ (toWord r)[n - 1]'(by simp; omega) := by
          rcases eq_or_lt_of_le (Nat.le_pred_of_lt j.isLt) with hj_eq | hj_lt
          · have hjeq : j = ⟨n - 1, by omega⟩ := Fin.ext hj_eq
            rw [hjeq]
          · exact List.pairwise_iff_getElem.mp hpw j.1 (n - 1) (by simp) (by simp; omega) hj_lt
        rw [getElem_toWord, getElem_toWord] at hj_le
        simp only [Fin.eta] at hj_le
        change (r j : ℕ) + 1 ≤ (r ⟨n - 1, _⟩ : ℕ) + 1 at hj_le
        rw [hlast1] at hj_le
        change (r j : ℕ) = (r₀ j : ℕ)
        simp only [r₀]
        omega
      · rintro rfl
        refine ⟨mem_weakFlatWeakRunsFRk.mp hr₀_mem, by rw [hr₀_content, ha_eq], hr₀_last⟩
    rw [hsingleton, Finset.card_singleton]
  · rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro r hr
    rw [Finset.mem_filter, mem_weakFlatWeakRunsFRk] at hr
    obtain ⟨⟨_, _, hrun⟩, hcont, hlast⟩ := hr
    have hpw := (weakAscentRunCount_le_one_iff_pairwise_le (toWord r)).mp (by omega)
    have hlast1 : (r ⟨n - 1, by omega⟩ : ℕ) = 0 := (getLast?_toWord_eq_some_one_iff hn r).mp hlast
    have hr_eq : r = r₀ := by
      funext j
      ext
      have hj_le : (toWord r)[j.1]'(by simp) ≤ (toWord r)[n - 1]'(by simp; omega) := by
        rcases eq_or_lt_of_le (Nat.le_pred_of_lt j.isLt) with hj_eq | hj_lt
        · have hjeq : j = ⟨n - 1, by omega⟩ := Fin.ext hj_eq
          rw [hjeq]
        · exact List.pairwise_iff_getElem.mp hpw j.1 (n - 1) (by simp) (by simp; omega) hj_lt
      rw [getElem_toWord, getElem_toWord] at hj_le
      simp only [Fin.eta] at hj_le
      change (r j : ℕ) + 1 ≤ (r ⟨n - 1, _⟩ : ℕ) + 1 at hj_le
      rw [hlast1] at hj_le
      change (r j : ℕ) = (r₀ j : ℕ)
      simp only [r₀]
      omega
    subst hr_eq
    have ha0_eq : a[0]'(by omega) = n := by
      have := congrArg (fun l : List ℕ ↦ l[0]?) (hcont.symm.trans hr₀_content)
      rw [List.getElem?_eq_getElem (by omega), List.getElem?_cons_zero,
        Option.some.injEq] at this
      exact this
    exact ha0 ha0_eq

private theorem pairwise_le_of_isChain_le {l : List ℕ} (h : l.IsChain (· ≤ ·)) :
    l.Pairwise (· ≤ ·) :=
  List.isChain_iff_pairwise.mp h

private theorem mem_weakAscentRuns_ne_nil {w u : List ℕ} (hu : u ∈ weakAscentRuns w) :
    u ≠ [] := by
  rw [weakAscentRuns_def] at hu
  exact ne_nil_of_mem_splitByRel (· ≤ ·) hu

private theorem mem_weakAscentRuns_isChain {w u : List ℕ} (hu : u ∈ weakAscentRuns w) :
    u.IsChain (· ≤ ·) := by
  rw [weakAscentRuns_def] at hu
  exact isChain_of_mem_splitByRel (· ≤ ·) hu

private theorem flatten_weakAscentRuns (w : List ℕ) : (weakAscentRuns w).flatten = w := by
  rw [weakAscentRuns_def]
  exact flatten_splitByRel (· ≤ ·) w

private theorem isChain_adj_weakAscentRuns (w : List ℕ) :
    (weakAscentRuns w).IsChain
      (fun u v ↦ ∃ (hu : u ≠ []) (hv : v ≠ []), ¬ u.getLast hu ≤ v.head hv) := by
  rw [weakAscentRuns_def]
  exact isChain_adj_not_rel_splitByRel (· ≤ ·) w

private theorem getLast_congr {α : Type*} {l₁ l₂ : List α} (h : l₁ = l₂)
    (h₁ : l₁ ≠ []) (h₂ : l₂ ≠ []) : l₁.getLast h₁ = l₂.getLast h₂ := by
  subst h; rfl

private theorem head_congr {α : Type*} {l₁ l₂ : List α} (h : l₁ = l₂)
    (h₁ : l₁ ≠ []) (h₂ : l₂ ≠ []) : l₁.head h₁ = l₂.head h₂ := by
  subst h; rfl

private theorem getLast_flatten_eq_of_ne_nil {rs : List (List ℕ)} (hrs : rs ≠ [])
    (hne : ∀ u ∈ rs, u ≠ []) :
    ∃ (hflat : rs.flatten ≠ []) (hlast : rs.getLast hrs ≠ []),
      rs.flatten.getLast hflat = (rs.getLast hrs).getLast hlast := by
  induction rs with
  | nil => exact absurd rfl hrs
  | cons u us ih =>
    cases us with
    | nil =>
      have hu : u ≠ [] := hne u (List.mem_cons_self ..)
      exact ⟨by simpa using hu, hu, by simp⟩
    | cons v vs =>
      have hus : v :: vs ≠ [] := List.cons_ne_nil v vs
      obtain ⟨hflat, hlast, heq⟩ := ih hus fun w hw ↦ hne w (List.mem_cons_of_mem _ hw)
      have hflat' : (u :: v :: vs).flatten ≠ [] := by
        rw [List.flatten_cons]
        exact List.append_ne_nil_of_right_ne_nil u hflat
      have hlast' : (u :: v :: vs).getLast hrs ≠ [] := by
        rw [List.getLast_cons hus]
        exact hlast
      refine ⟨hflat', hlast', ?_⟩
      calc (u :: v :: vs).flatten.getLast hflat'
          = (u ++ (v :: vs).flatten).getLast (List.append_ne_nil_of_right_ne_nil u hflat) :=
            getLast_congr List.flatten_cons _ _
        _ = (v :: vs).flatten.getLast hflat :=
            List.getLast_append_of_ne_nil (List.append_ne_nil_of_right_ne_nil u hflat) hflat
        _ = ((v :: vs).getLast hus).getLast hlast := heq
        _ = ((u :: v :: vs).getLast hrs).getLast hlast' :=
            getLast_congr (List.getLast_cons hus).symm _ _

private theorem filterMap_head?_eq_pmap_head (l : List (List ℕ)) (hl : ∀ u ∈ l, u ≠ []) :
    l.filterMap List.head? = l.pmap List.head hl := by
  induction l with
  | nil => rfl
  | cons u us ih =>
    have hu : u ≠ [] := hl u (List.mem_cons_self ..)
    obtain ⟨a, as, rfl⟩ := List.exists_cons_of_ne_nil hu
    simp [ih fun v hv ↦ hl v (List.mem_cons_of_mem _ hv)]

private theorem getLast_pmap_head (l : List (List ℕ)) (hne : l ≠ []) (hl : ∀ u ∈ l, u ≠ []) :
    (l.pmap List.head hl).getLast (by simp [hne]) =
      (l.getLast hne).head (hl _ (List.getLast_mem hne)) := by
  induction l with
  | nil => exact absurd rfl hne
  | cons u us ih =>
    cases us with
    | nil => simp
    | cons v vs =>
      have hus : v :: vs ≠ [] := List.cons_ne_nil v vs
      have hl' : ∀ z ∈ v :: vs, z ≠ [] := fun z hz ↦ hl z (List.mem_cons_of_mem _ hz)
      calc (List.pmap List.head (u :: v :: vs) hl).getLast (by simp)
          = (u.head (hl u (List.mem_cons_self ..)) ::
              List.pmap List.head (v :: vs) hl').getLast (List.cons_ne_nil _ _) :=
            getLast_congr rfl _ _
        _ = (List.pmap List.head (v :: vs) hl').getLast (by simp) :=
            List.getLast_cons (by simp)
        _ = ((v :: vs).getLast hus).head (hl' _ (List.getLast_mem hus)) := ih hus hl'
        _ = ((u :: v :: vs).getLast hne).head (hl _ (List.getLast_mem hne)) :=
            head_congr (List.getLast_cons hus).symm _ _

private theorem leadingTerms_weakAscent_all_one {n : ℕ} (hn : 1 ≤ n) {r : Fin n → Fin n}
    (hflat : IsWeaklyFlattenedWeakAscent (toWord r))
    (hlast : (toWord r).getLast? = some 1) :
    ∀ u ∈ weakAscentRuns (toWord r), ∃ hu : u ≠ [], u.head hu = 1 := by
  let w := toWord r
  let rs := weakAscentRuns w
  have hrs_ne : rs ≠ [] := by
    dsimp only [rs]
    rw [ne_eq, weakAscentRuns_def, splitByRel_eq_nil_iff]
    intro hw
    have := congrArg List.length hw
    simp [w] at this
    omega
  have hne : ∀ u ∈ rs, u ≠ [] := fun _ hu ↦ mem_weakAscentRuns_ne_nil hu
  have hflat_eq : rs.flatten = w := flatten_weakAscentRuns w
  obtain ⟨hflat_ne, hlast_ne, hlast_eq⟩ := getLast_flatten_eq_of_ne_nil hrs_ne hne
  have hw_last : w.getLast (by rw [← hflat_eq]; exact hflat_ne) = 1 := by
    obtain ⟨ys, hys⟩ := List.getLast?_eq_some_iff.mp hlast
    change (toWord r).getLast _ = 1
    simp [hys]
  have hrl_last : (rs.getLast hrs_ne).getLast hlast_ne = 1 := by
    rw [← hlast_eq]
    simpa [hflat_eq] using hw_last
  have hrl_chain := mem_weakAscentRuns_isChain (List.getLast_mem hrs_ne)
  have hrl_pw := pairwise_le_of_isChain_le hrl_chain
  have hrl_head_le : (rs.getLast hrs_ne).head hlast_ne ≤ 1 := by
    rw [← hrl_last]
    rcases List.exists_cons_of_ne_nil hlast_ne with ⟨a, as, has⟩
    cases as with
    | nil => simp [has]
    | cons b bs =>
      have hmem : (b :: bs).getLast (List.cons_ne_nil b bs) ∈ b :: bs := List.getLast_mem _
      have hrel := List.rel_of_pairwise_cons (by simpa [has] using hrl_pw) hmem
      simpa [has] using hrel
  have hlts_pw : (weakAscentLeadingTerms w).Pairwise (· ≤ ·) :=
    (isWeaklyFlattenedWeakAscent_iff w).mp hflat
  have hlts_last : ∃ hlts : weakAscentLeadingTerms w ≠ [],
      (weakAscentLeadingTerms w).getLast hlts ≤ 1 := by
    have hmap : weakAscentLeadingTerms w = rs.pmap List.head hne := by
      rw [weakAscentLeadingTerms_def, leadingTermsByRel_def, ← weakAscentRuns_def]
      exact filterMap_head?_eq_pmap_head rs hne
    have hlts_ne : weakAscentLeadingTerms w ≠ [] := by
      rw [hmap]; simp [hrs_ne]
    refine ⟨hlts_ne, ?_⟩
    have hgl := getLast_pmap_head rs hrs_ne hne
    simpa [hmap, hgl] using hrl_head_le
  obtain ⟨hlts_ne, hlts_le⟩ := hlts_last
  have hmem_one : ∀ x ∈ weakAscentLeadingTerms w, x = 1 := by
    intro x hx
    have hx_ge : 1 ≤ x := by
      have hx_w := mem_of_mem_leadingTermsByRel (· ≤ ·)
        (by simpa [weakAscentLeadingTerms_def] using hx)
      rw [mem_toWord_iff] at hx_w
      obtain ⟨i, hi⟩ := hx_w
      omega
    have hx_le : x ≤ 1 := by
      obtain ⟨i, hi, hix⟩ := List.mem_iff_getElem.mp hx
      have hlast_idx : (weakAscentLeadingTerms w).getLast hlts_ne =
          (weakAscentLeadingTerms w)[(weakAscentLeadingTerms w).length - 1] :=
        List.getLast_eq_getElem hlts_ne
      rw [← hix]
      rcases eq_or_lt_of_le (Nat.le_pred_of_lt hi) with heq | hlt
      · calc (weakAscentLeadingTerms w)[i]
            = (weakAscentLeadingTerms w)[(weakAscentLeadingTerms w).length - 1] := by congr 1
          _ = (weakAscentLeadingTerms w).getLast hlts_ne := hlast_idx.symm
          _ ≤ 1 := hlts_le
      · calc (weakAscentLeadingTerms w)[i]
            ≤ (weakAscentLeadingTerms w)[(weakAscentLeadingTerms w).length - 1] :=
              List.pairwise_iff_getElem.mp hlts_pw i _ hi (by omega) hlt
          _ = (weakAscentLeadingTerms w).getLast hlts_ne := hlast_idx.symm
          _ ≤ 1 := hlts_le
    omega
  intro u hu
  have hu_ne : u ≠ [] := hne u hu
  refine ⟨hu_ne, hmem_one (u.head hu_ne) ?_⟩
  rw [weakAscentLeadingTerms_def, leadingTermsByRel_def, ← weakAscentRuns_def, List.mem_filterMap]
  refine ⟨u, hu, ?_⟩
  rw [List.head?_eq_some_head hu_ne]

private theorem last_run_all_one_aux {k : ℕ} (hk : 1 ≤ k) (rs : List (List ℕ))
    (hrs_len : rs.length = k) (hne : ∀ u ∈ rs, u ≠ [])
    (hchains : ∀ u ∈ rs, u.IsChain (· ≤ ·)) (hge : ∀ x ∈ rs.flatten, 1 ≤ x)
    (hlast : rs.flatten.getLast? = some 1) :
    ∀ x ∈ rs[k - 1]'(by omega), x = 1 := by
  have hrs_ne : rs ≠ [] := List.ne_nil_of_length_pos (by omega)
  obtain ⟨hflat_ne, hlast_ne, hlast_eq⟩ := getLast_flatten_eq_of_ne_nil hrs_ne hne
  obtain ⟨ys, hys⟩ := List.getLast?_eq_some_iff.mp hlast
  have hw_last : rs.flatten.getLast hflat_ne = 1 := by simp [hys]
  have hgl_eq : rs.getLast hrs_ne = rs[k - 1]'(by omega) := by
    rw [List.getLast_eq_getElem]; congr 1; omega
  have hlast_run_ne : rs[k - 1]'(by omega) ≠ [] := hne _ (List.getElem_mem (by omega))
  have hlast1 : (rs[k - 1]'(by omega)).getLast hlast_run_ne = 1 := by
    have h1 : ∀ (l₁ l₂ : List ℕ) (hl₁ : l₁ ≠ []) (hl₂ : l₂ ≠ []),
        l₁ = l₂ → l₁.getLast hl₁ = l₂.getLast hl₂ := by
      rintro l₁ l₂ hl₁ hl₂ rfl; rfl
    rw [← h1 _ _ hlast_ne hlast_run_ne hgl_eq, ← hlast_eq, hw_last]
  have hpw := pairwise_le_of_isChain_le
    (hchains (rs[k - 1]'(by omega)) (List.getElem_mem (by omega)))
  intro x hx
  have hx_ge : 1 ≤ x := hge x (List.mem_flatten.mpr ⟨rs[k - 1]'(by omega),
    List.getElem_mem (by omega), hx⟩)
  have hx_le : x ≤ 1 := by
    obtain ⟨idx, hidx, hix⟩ := List.mem_iff_getElem.mp hx
    have hlen_pos : 0 < (rs[k - 1]'(by omega)).length := List.length_pos_iff.mpr hlast_run_ne
    have hle_last : (rs[k - 1]'(by omega))[idx] ≤
        (rs[k - 1]'(by omega))[(rs[k - 1]'(by omega)).length - 1]'(by omega) := by
      rcases eq_or_lt_of_le (Nat.le_pred_of_lt hidx) with heq' | hlt'
      · have hidx_eq : idx = (rs[k - 1]'(by omega)).length - 1 := by omega
        simp [hidx_eq]
      · exact List.pairwise_iff_getElem.mp hpw idx _ hidx (by omega) hlt'
    rw [← List.getLast_eq_getElem hlast_run_ne, hlast1] at hle_last
    omega
  omega

private theorem last_run_all_one {n k : ℕ} (hk : 1 ≤ k) {r : Fin n → Fin n}
    (hrun : weakAscentRunCount (toWord r) = k) (hlast : (toWord r).getLast? = some 1) :
    ∀ x ∈ (weakAscentRuns (toWord r))[k - 1]'(by
      rw [← weakAscentRunCount_def]; omega), x = 1 := by
  have hrs_len : (weakAscentRuns (toWord r)).length = k := by
    simpa [weakAscentRunCount_def] using hrun
  exact last_run_all_one_aux hk (weakAscentRuns (toWord r)) hrs_len
    (fun _ hu ↦ mem_weakAscentRuns_ne_nil hu) (fun _ hu ↦ mem_weakAscentRuns_isChain hu)
    (fun x hx ↦ by
      rw [flatten_weakAscentRuns, mem_toWord_iff] at hx
      obtain ⟨q, hq⟩ := hx
      omega)
    (by rw [flatten_weakAscentRuns]; exact hlast)

private theorem sum_map_count_flatten (rs : List (List ℕ)) (x : ℕ) :
    (rs.map fun u ↦ u.count x).sum = rs.flatten.count x := by
  induction rs with
  | nil => simp
  | cons u us ih => simp [List.count_append, ih]

private theorem sum_fin_count_eq_flatten {k : ℕ} (rs : List (List ℕ)) (hk : rs.length = k)
    (x : ℕ) :
    ∑ j : Fin k, (rs[j.1]'(by omega)).count x = rs.flatten.count x := by
  rw [← sum_map_count_flatten rs x]
  have heq : (rs.map fun u ↦ u.count x) =
      List.ofFn fun j : Fin k ↦ (rs[j.1]'(by omega)).count x := by
    apply List.ext_getElem
    · simp [hk]
    · intro i hi1 hi2
      simp
  rw [heq, List.sum_ofFn]

private theorem perm_of_same_counts_in_range {n : ℕ} {l₁ l₂ : List ℕ}
    (h1 : ∀ x ∈ l₁, 1 ≤ x ∧ x ≤ n) (h2 : ∀ x ∈ l₂, 1 ≤ x ∧ x ≤ n)
    (hcnt1 : l₁.count 1 = l₂.count 1)
    (hcnt2 : ∀ i : Fin (n - 1), l₁.count (i.1 + 2) = l₂.count (i.1 + 2)) :
    l₁.Perm l₂ := by
  rw [List.perm_iff_count]
  intro a
  by_cases ha1 : a = 1
  · subst ha1; exact hcnt1
  · by_cases ha_range : 2 ≤ a ∧ a ≤ n
    · have := hcnt2 ⟨a - 2, by omega⟩
      simpa [show a - 2 + 2 = a by omega] using this
    · have hc1 : l₁.count a = 0 := List.count_eq_zero.mpr fun ha ↦ by
        have hb := h1 a ha; omega
      have hc2 : l₂.count a = 0 := List.count_eq_zero.mpr fun ha ↦ by
        have hb := h2 a ha; omega
      omega

private def buildRun {n : ℕ} (m : ℕ) (col : Fin (n - 1) → ℕ) : List ℕ :=
  List.replicate m 1 ++
    (List.finRange (n - 1)).flatMap fun i ↦ List.replicate (col i) (i.1 + 2)

private theorem buildRun_pairwise {n : ℕ} (m : ℕ) (col : Fin (n - 1) → ℕ) :
    (buildRun m col).Pairwise (· ≤ ·) := by
  rw [buildRun, List.pairwise_append]
  refine ⟨List.pairwise_replicate.mpr (Or.inr le_rfl), ?_, ?_⟩
  · suffices hgen : ∀ l : List (Fin (n - 1)), l.Pairwise (· < ·) →
        (l.flatMap fun i ↦ List.replicate (col i) (i.1 + 2)).Pairwise (· ≤ ·) from
      hgen (List.finRange (n - 1)) (List.pairwise_iff_getElem.mpr fun a b ha hb hab ↦ by
        simp [Fin.lt_def, hab])
    intro l hl
    induction l with
    | nil => simp
    | cons i is ih =>
      rw [List.pairwise_cons] at hl
      rw [List.flatMap_cons, List.pairwise_append]
      refine ⟨List.pairwise_replicate.mpr (Or.inr le_rfl), ih hl.2, ?_⟩
      intro x hx y hy
      rw [List.mem_replicate] at hx
      rw [List.mem_flatMap] at hy
      obtain ⟨j, hj, hyj⟩ := hy
      rw [List.mem_replicate] at hyj
      have hij : i < j := hl.1 j hj
      have h1 : x = i.1 + 2 := hx.2
      have h2 : y = j.1 + 2 := hyj.2
      have hij' : i.1 < j.1 := hij
      omega
  · intro x hx y hy
    rw [List.mem_replicate] at hx
    rw [List.mem_flatMap] at hy
    obtain ⟨j, _, hyj⟩ := hy
    rw [List.mem_replicate] at hyj
    omega

private theorem count_flatMap_replicate {m : ℕ} (col : Fin m → ℕ) (x : ℕ) :
    ((List.finRange m).flatMap fun i ↦ List.replicate (col i) (i.1 + 2)).count x =
      if h : 2 ≤ x ∧ x - 2 < m then col ⟨x - 2, h.2⟩ else 0 := by
  have hsum : ∀ (l : List (Fin m)), l.Nodup →
      (l.flatMap fun i ↦ List.replicate (col i) (i.1 + 2)).count x =
        if h : 2 ≤ x ∧ x - 2 < m then
          if (⟨x - 2, h.2⟩ : Fin m) ∈ l then col ⟨x - 2, h.2⟩ else 0
        else 0 := by
    intro l hl
    induction l with
    | nil => simp
    | cons i is ih =>
      rw [List.nodup_cons] at hl
      rw [List.flatMap_cons, List.count_append, List.count_replicate, ih hl.2]
      by_cases hx : 2 ≤ x ∧ x - 2 < m
      · simp only [hx, List.mem_cons]
        by_cases hi : i = ⟨x - 2, hx.2⟩
        · subst hi
          have hnot : (⟨x - 2, hx.2⟩ : Fin m) ∉ is := hl.1
          have hbeq : (x - 2 + 2 == x) = true := by simp; omega
          simp [hbeq, hnot]
        · have hne : i.1 + 2 ≠ x := fun heq ↦ hi (Fin.ext (by dsimp only; omega))
          have hbeq : (i.1 + 2 == x) = false := beq_false_of_ne hne
          simp [hbeq, eq_comm, hi]
      · simp only [hx, ↓reduceDIte, add_zero]
        have hne : i.1 + 2 ≠ x := fun heq ↦ hx ⟨by omega, by omega⟩
        simp [hne]
  have hfin := hsum (List.finRange m) (List.nodup_finRange m)
  simp only [List.mem_finRange, ↓reduceIte] at hfin
  exact hfin

/-- **Repaired Proposition `\ref{prop:end_in_1}`**: for `n ≥ 1`, `k ≥ 2`, and any Fubini content
`a` of length `n`, the number of weakly flattened Fubini rankings of length `n` with `k` runs of
weak ascents, content `a`, and final value `1` equals
`Nat.choose (a[0] - 1) (k - 1)` times the number of `(n - 1) × (k - 1)` nonnegative integer
matrices with row sums `a_2, ..., a_n` and positive column sums. -/
theorem endInOneWeakFlatCount_eq_choose_mul_card_matrices {n k : ℕ} {a : List ℕ}
    (hn : 1 ≤ n) (hk : 2 ≤ k) (ha : IsFubiniContent a) (hlen : a.length = n) :
    endInOneWeakFlatCount n k a =
      (a[0]'(by omega) - 1).choose (k - 1) *
        (nonemptyColWeakCompMatrices (n - 1) (k - 1)
          fun i ↦ a[i.1 + 1]'(by omega)).card := by
  have ha0_pos : 0 < a[0]'(by omega) := isFubiniContent_getElem_zero_pos ha (by omega)
  rw [← card_posCompositionsOfLength (by omega : 1 ≤ k) ha0_pos, ← Finset.card_product,
    endInOneWeakFlatCount_def]
  let S := (weakFlatWeakRunsFRk n k).filter fun r ↦
    content r = a ∧ (toWord r).getLast? = some 1
  let T := Combinatorics.posCompositionsOfLength k (a[0]'(by omega)) ×ˢ
    nonemptyColWeakCompMatrices (n - 1) (k - 1) fun i ↦ a[i.1 + 1]'(by omega)
  change S.card = T.card
  refine Finset.card_bij
    (fun (r : Fin n → Fin n) _ ↦
      let rs := weakAscentRuns (toWord r)
      (rs.map fun u ↦ u.count 1,
       Matrix.of fun (i : Fin (n - 1)) (j : Fin (k - 1)) ↦
         if h : j.1 < rs.length then (rs[j.1]'h).count (i.1 + 2) else 0))
    (fun r hr ↦ ?_) (fun r₁ hr₁ r₂ hr₂ heq ↦ ?_) (fun p hp ↦ ?_)
  · simp only [S, Finset.mem_filter, mem_weakFlatWeakRunsFRk] at hr
    obtain ⟨⟨_, hflat, hrun⟩, hcont, hlast⟩ := hr
    let rs := weakAscentRuns (toWord r)
    have hrs_len : rs.length = k := by simpa [rs, weakAscentRunCount_def] using hrun
    have hheads := leadingTerms_weakAscent_all_one hn hflat hlast
    have hlast_run_all_one : ∀ x ∈ rs[k - 1]'(by omega), x = 1 :=
      last_run_all_one (by omega) hrun hlast
    dsimp only [T]
    rw [Finset.mem_product, Combinatorics.mem_posCompositionsOfLength_iff,
      mem_nonemptyColWeakCompMatrices]
    refine ⟨⟨by simpa [rs] using hrs_len, fun m hm ↦ ?_, ?_⟩, fun i ↦ ?_, fun j ↦ ?_⟩
    · rw [List.mem_map] at hm
      obtain ⟨u, hu, rfl⟩ := hm
      obtain ⟨hu_ne, hu_head⟩ := hheads u hu
      exact List.count_pos_iff.mpr (hu_head ▸ List.head_mem hu_ne)
    · rw [sum_map_count_flatten, flatten_weakAscentRuns]
      have hc : (content r)[0]? = a[0]? := congrArg (fun l : List ℕ ↦ l[0]?) hcont
      rw [content_eq_wordContent, List.getElem?_eq_getElem (by simp; omega),
        getElem_wordContent _ _ _ (by omega), List.getElem?_eq_getElem (by omega),
        Option.some.injEq] at hc
      exact hc
    · have hsum_fin := sum_fin_count_eq_flatten rs hrs_len (i.1 + 2)
      rw [flatten_weakAscentRuns] at hsum_fin
      have hsplit_sum : ∑ j : Fin k, (rs[j.1]'(by omega)).count (i.1 + 2) =
          (∑ j : Fin (k - 1), (rs[j.1]'(by omega)).count (i.1 + 2)) +
            (rs[k - 1]'(by omega)).count (i.1 + 2) := by
        have hfin : ∑ j : Fin k, (rs[j.1]'(by omega)).count (i.1 + 2) =
            ∑ j : Fin ((k - 1) + 1), (rs[j.1]'(by omega)).count (i.1 + 2) :=
          Finset.sum_bij (fun j _ ↦ ⟨j.1, by omega⟩) (fun _ _ ↦ Finset.mem_univ _)
            (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
            (fun j _ ↦ ⟨⟨j.1, by omega⟩, Finset.mem_univ _, rfl⟩) (fun _ _ ↦ rfl)
        rw [hfin, Fin.sum_univ_castSucc]
        simp
      have hzero_last : (rs[k - 1]'(by omega)).count (i.1 + 2) = 0 := by
        rw [List.count_eq_zero]
        intro hmem
        have := hlast_run_all_one _ hmem
        omega
      have hmat_eq : ∑ j : Fin (k - 1), (Matrix.of fun (r' : Fin (n - 1)) (c : Fin (k - 1)) ↦
            if h : c.1 < rs.length then (rs[c.1]'h).count (r'.1 + 2) else 0) i j =
          ∑ j : Fin (k - 1), (rs[j.1]'(by omega)).count (i.1 + 2) := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp [Matrix.of_apply, show j.1 < rs.length by omega]
      rw [hmat_eq]
      have hc : (content r)[i.1 + 1]? = a[i.1 + 1]? :=
        congrArg (fun l : List ℕ ↦ l[i.1 + 1]?) hcont
      rw [content_eq_wordContent, List.getElem?_eq_getElem (by simp; omega),
        getElem_wordContent _ _ _ (by omega), List.getElem?_eq_getElem (by omega),
        Option.some.injEq] at hc
      rw [← hc, ← hsum_fin, hsplit_sum, hzero_last, add_zero]
    · have hsep := isChain_adj_weakAscentRuns (toWord r)
      change rs.IsChain
        (fun u v ↦ ∃ (hu : u ≠ []) (hv : v ≠ []), ¬ u.getLast hu ≤ v.head hv) at hsep
      have hj1 : j.1 + 1 < rs.length := by omega
      have hrel := List.isChain_iff_getElem.mp hsep j.1 hj1
      obtain ⟨hu, hv, hnot⟩ := hrel
      obtain ⟨_, hv_head⟩ := hheads (rs[j.1 + 1]) (List.getElem_mem hj1)
      rw [hv_head] at hnot
      have hgt1 : 1 < (rs[j.1]).getLast hu := by omega
      have hmem_w : (rs[j.1]).getLast hu ∈ toWord r := by
        have hj_rs : j.1 < rs.length := by omega
        have hmem_rs : rs[j.1]'hj_rs ∈ rs := List.getElem_mem hj_rs
        rw [← flatten_weakAscentRuns (toWord r), List.mem_flatten]
        exact ⟨rs[j.1]'hj_rs, hmem_rs, List.getLast_mem hu⟩
      rw [mem_toWord_iff] at hmem_w
      obtain ⟨q, hq⟩ := hmem_w
      have hq_val : (r q : ℕ) + 1 = (rs[j.1]).getLast hu := hq
      let i₀ : Fin (n - 1) := ⟨(r q : ℕ) - 1, by omega⟩
      have hi₀_eq : i₀.1 + 2 = (rs[j.1]).getLast hu := by
        simp only [i₀]; omega
      have hcnt_pos : 1 ≤ (rs[j.1]'(by omega)).count (i₀.1 + 2) := by
        rw [hi₀_eq]
        exact List.count_pos_iff.mpr (List.getLast_mem hu)
      dsimp only
      calc 1 ≤ (Matrix.of fun (r' : Fin (n - 1)) (c : Fin (k - 1)) ↦
                if h : c.1 < rs.length then (rs[c.1]'h).count (r'.1 + 2) else 0) i₀ j := by
              simp [Matrix.of_apply, show j.1 < rs.length by omega, hcnt_pos]
        _ ≤ ∑ i : Fin (n - 1), (Matrix.of fun (r' : Fin (n - 1)) (c : Fin (k - 1)) ↦
                if h : c.1 < rs.length then (rs[c.1]'h).count (r'.1 + 2) else 0) i j :=
              Finset.single_le_sum
                (f := fun i : Fin (n - 1) ↦
                  (Matrix.of fun (r' : Fin (n - 1)) (c : Fin (k - 1)) ↦
                    if h : c.1 < rs.length then (rs[c.1]'h).count (r'.1 + 2) else 0) i j)
                (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i₀)
  · simp only [S, Finset.mem_filter, mem_weakFlatWeakRunsFRk] at hr₁ hr₂
    obtain ⟨⟨_, hflat₁, hrun₁⟩, _, hlast₁⟩ := hr₁
    obtain ⟨⟨_, hflat₂, hrun₂⟩, _, hlast₂⟩ := hr₂
    let rs₁ := weakAscentRuns (toWord r₁)
    let rs₂ := weakAscentRuns (toWord r₂)
    have hrs₁_len : rs₁.length = k := by simpa [rs₁, weakAscentRunCount_def] using hrun₁
    have hrs₂_len : rs₂.length = k := by simpa [rs₂, weakAscentRunCount_def] using hrun₂
    have heq_runs : rs₁ = rs₂ := by
      apply List.ext_getElem
      · rw [hrs₁_len, hrs₂_len]
      · intro j hj1 hj2
        have hc1_eq : (rs₁[j]'hj1).count 1 = (rs₂[j]'hj2).count 1 := by
          have hc := congrArg (fun p : List ℕ × Matrix (Fin (n - 1)) (Fin (k - 1)) ℕ ↦ p.1[j]?)
            heq
          simp only [rs₁, rs₂, List.getElem?_map, List.getElem?_eq_getElem hj1,
            List.getElem?_eq_getElem hj2, Option.map_some, Option.some.injEq] at hc
          exact hc
        have hr1_range : ∀ x ∈ rs₁[j]'hj1, 1 ≤ x ∧ x ≤ n := fun x hx ↦ by
          have hmem : x ∈ toWord r₁ := by
            rw [← flatten_weakAscentRuns (toWord r₁), List.mem_flatten]
            exact ⟨rs₁[j], List.getElem_mem hj1, hx⟩
          rw [mem_toWord_iff] at hmem
          obtain ⟨q, hq⟩ := hmem
          omega
        have hr2_range : ∀ x ∈ rs₂[j]'hj2, 1 ≤ x ∧ x ≤ n := fun x hx ↦ by
          have hmem : x ∈ toWord r₂ := by
            rw [← flatten_weakAscentRuns (toWord r₂), List.mem_flatten]
            exact ⟨rs₂[j], List.getElem_mem hj2, hx⟩
          rw [mem_toWord_iff] at hmem
          obtain ⟨q, hq⟩ := hmem
          omega
        have hc2_eq : ∀ i : Fin (n - 1), (rs₁[j]'hj1).count (i.1 + 2) =
            (rs₂[j]'hj2).count (i.1 + 2) := by
          intro i
          by_cases hj_lt : j < k - 1
          · have hm := congrArg (fun p : List ℕ × Matrix (Fin (n - 1)) (Fin (k - 1)) ℕ ↦
              p.2 i ⟨j, hj_lt⟩) heq
            simpa [Matrix.of_apply, rs₁, rs₂, hrs₁_len, hrs₂_len, show j < k by omega] using hm
          · have hj_last : j = k - 1 := by omega
            subst hj_last
            have hl1 := last_run_all_one (by omega) hrun₁ hlast₁
            have hl2 := last_run_all_one (by omega) hrun₂ hlast₂
            have h1_zero : (rs₁[k - 1]'hj1).count (i.1 + 2) = 0 := by
              rw [List.count_eq_zero]
              intro hmem
              have := hl1 _ hmem
              omega
            have h2_zero : (rs₂[k - 1]'hj2).count (i.1 + 2) = 0 := by
              rw [List.count_eq_zero]
              intro hmem
              have := hl2 _ hmem
              omega
            omega
        have hperm := perm_of_same_counts_in_range hr1_range hr2_range hc1_eq hc2_eq
        have hpw1 := pairwise_le_of_isChain_le
          (mem_weakAscentRuns_isChain (List.getElem_mem hj1))
        have hpw2 := pairwise_le_of_isChain_le
          (mem_weakAscentRuns_isChain (List.getElem_mem hj2))
        exact hperm.eq_of_pairwise (fun _ _ _ _ h12 h21 ↦ le_antisymm h12 h21) hpw1 hpw2
    apply toWord_injective
    rw [← flatten_weakAscentRuns (toWord r₁), ← flatten_weakAscentRuns (toWord r₂)]
    exact congrArg List.flatten heq_runs
  · rcases p with ⟨c, B⟩
    dsimp only [T] at hp
    rw [Finset.mem_product, Combinatorics.mem_posCompositionsOfLength_iff,
      mem_nonemptyColWeakCompMatrices] at hp
    dsimp only at hp
    obtain ⟨⟨hc_len, hc_pos, hc_sum⟩, hB_row, hB_col⟩ := hp
    let rs : List (List ℕ) := List.ofFn fun j : Fin k ↦
      if h : j.1 < k - 1 then buildRun (c[j.1]'(by omega)) (fun i ↦ B i ⟨j.1, h⟩)
      else List.replicate (c[k - 1]'(by omega)) 1
    let w := rs.flatten
    have hrs_len : rs.length = k := by simp [rs]
    have hrs_ne : ∀ u ∈ rs, u ≠ [] := by
      intro u hu
      simp only [rs, List.mem_ofFn] at hu
      obtain ⟨j, rfl⟩ := hu
      split_ifs with hj
      · have hc_j : 1 ≤ c[j.1]'(by omega) := hc_pos _ (List.getElem_mem _)
        intro heq
        have hlen0 := congrArg List.length heq
        simp [buildRun] at hlen0
        omega
      · have hc_last : 1 ≤ c[k - 1]'(by omega) := hc_pos _ (List.getElem_mem _)
        simp [show c[k - 1]'(by omega) ≠ 0 by omega]
    have hrs_chain : ∀ u ∈ rs, u.IsChain (· ≤ ·) := by
      intro u hu
      rw [List.isChain_iff_pairwise]
      simp only [rs, List.mem_ofFn] at hu
      obtain ⟨j, rfl⟩ := hu
      split_ifs with hj
      · exact buildRun_pairwise _ _
      · exact List.pairwise_replicate.mpr (Or.inr le_rfl)
    have hrs_heads : ∀ (j : ℕ) (hj : j < rs.length) (hne : rs[j] ≠ []),
        (rs[j]'hj).head hne = 1 := by
      intro j hj hne
      have hj_k : j < k := by omega
      have hget : rs[j] = if h : j < k - 1 then
          buildRun (c[j]'(by omega)) (fun i ↦ B i ⟨j, h⟩)
          else List.replicate (c[k - 1]'(by omega)) 1 := by
        simp [rs]
      have hhd_eq : (rs[j]'hj).head hne =
          (if h : j < k - 1 then buildRun (c[j]'(by omega)) (fun i ↦ B i ⟨j, h⟩)
          else List.replicate (c[k - 1]'(by omega)) 1).head (by rw [← hget]; exact hne) := by
        congr 1
      rw [hhd_eq]
      split_ifs with hj'
      · have hc_j : 1 ≤ c[j]'(by omega) := hc_pos _ (List.getElem_mem _)
        obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : c[j]'(by omega) ≠ 0)
        simp [buildRun, hm]
      · have hc_last : 1 ≤ c[k - 1]'(by omega) := hc_pos _ (List.getElem_mem _)
        obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : c[k - 1]'(by omega) ≠ 0)
        simp [hm]
    have hrs_sep : rs.IsChain
        (fun u v ↦ ∃ (hu : u ≠ []) (hv : v ≠ []), ¬ u.getLast hu ≤ v.head hv) := by
      rw [List.isChain_iff_getElem]
      intro j hj
      have hj1 : j < k - 1 := by omega
      have hu : rs[j] ≠ [] := hrs_ne _ (List.getElem_mem _)
      have hv : rs[j + 1] ≠ [] := hrs_ne _ (List.getElem_mem _)
      refine ⟨hu, hv, ?_⟩
      rw [hrs_heads (j + 1) hj hv]
      have hcol_j := hB_col ⟨j, hj1⟩
      have hex : ∃ i : Fin (n - 1), 1 ≤ B i ⟨j, hj1⟩ := by
        by_contra hnot
        push Not at hnot
        have hsum0 : ∑ i : Fin (n - 1), B i ⟨j, hj1⟩ = 0 :=
          Finset.sum_eq_zero fun i _ ↦ by have := hnot i; omega
        omega
      obtain ⟨i₀, hi₀⟩ := hex
      have hmem_gt : i₀.1 + 2 ∈ rs[j] := by
        have hget : rs[j] = buildRun (c[j]'(by omega)) (fun i ↦ B i ⟨j, hj1⟩) := by
          simp [rs, hj1]
        rw [hget]
        simp only [buildRun, List.mem_append, List.mem_flatMap, List.mem_finRange,
          List.mem_replicate, true_and]
        exact Or.inr ⟨i₀, by omega, rfl⟩
      have hpw := pairwise_le_of_isChain_le
        (hrs_chain rs[j] (List.getElem_mem (by omega)))
      obtain ⟨idx, hidx, hidx_eq⟩ := List.mem_iff_getElem.mp hmem_gt
      have hlast_lt : (rs[j]).length - 1 < (rs[j]).length :=
        Nat.sub_lt (List.length_pos_iff.mpr hu) Nat.zero_lt_one
      have hle_last : (rs[j])[idx] ≤ (rs[j])[(rs[j]).length - 1]'hlast_lt := by
        rcases eq_or_lt_of_le (Nat.le_pred_of_lt hidx) with heq' | hlt'
        · simp [heq']
        · exact List.pairwise_iff_getElem.mp hpw idx _ hidx hlast_lt hlt'
      rw [← List.getLast_eq_getElem hu] at hle_last
      omega
    have hsplit : weakAscentRuns w = rs := by
      rw [weakAscentRuns_def]
      exact eq_splitByRel_of_spec (· ≤ ·) rs hrs_ne hrs_chain hrs_sep
    have hw_bounds : ∀ x ∈ w, 1 ≤ x ∧ x ≤ n := by
      intro x hx
      rw [List.mem_flatten] at hx
      obtain ⟨u, hu, hxu⟩ := hx
      simp only [rs, List.mem_ofFn] at hu
      obtain ⟨j, rfl⟩ := hu
      split_ifs at hxu with hj
      · simp only [buildRun, List.mem_append, List.mem_replicate, List.mem_flatMap,
          List.mem_finRange, true_and] at hxu
        rcases hxu with ⟨_, rfl⟩ | ⟨i, _, rfl⟩
        · exact ⟨le_rfl, hn⟩
        · exact ⟨by omega, by omega⟩
      · rw [List.mem_replicate] at hxu
        rw [hxu.2]
        exact ⟨le_rfl, hn⟩
    have hcount_one : w.count 1 = a[0]'(by omega) := by
      rw [← sum_fin_count_eq_flatten rs hrs_len 1]
      have hterm : ∑ j : Fin k, (rs[j.1]'(by omega)).count 1 =
          ∑ j : Fin k, c[j.1]'(by omega) := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hget : rs[j.1] = if h : j.1 < k - 1 then
            buildRun (c[j.1]'(by omega)) (fun i ↦ B i ⟨j.1, h⟩)
            else List.replicate (c[k - 1]'(by omega)) 1 := by simp [rs]
        rw [hget]
        split_ifs with hj
        · simp only [buildRun, List.count_append, List.count_replicate, beq_self_eq_true,
            ↓reduceIte]
          have h0 : ((List.finRange (n - 1)).flatMap fun i ↦
              List.replicate (B i ⟨j.1, hj⟩) (i.1 + 2)).count 1 = 0 := by
            rw [count_flatMap_replicate]
            simp
          omega
        · have hj_last : j.1 = k - 1 := by omega
          simp [hj_last]
      rw [hterm]
      have hlist : (List.ofFn fun j : Fin k ↦ c[j.1]'(by omega)) = c := by
        apply List.ext_getElem
        · simp [hc_len]
        · intro m hm1 hm2
          simp
      rw [← List.sum_ofFn, hlist, hc_sum]
    have hcount_gt : ∀ i : Fin (n - 1), w.count (i.1 + 2) = a[i.1 + 1]'(by omega) := by
      intro i
      rw [← sum_fin_count_eq_flatten rs hrs_len (i.1 + 2)]
      have hcast : ∑ j : Fin k, (rs[j.1]'(by omega)).count (i.1 + 2) =
          (∑ j : Fin (k - 1), (rs[j.1]'(by omega)).count (i.1 + 2)) +
            (rs[k - 1]'(by omega)).count (i.1 + 2) := by
        have hfin : ∑ j : Fin k, (rs[j.1]'(by omega)).count (i.1 + 2) =
            ∑ j : Fin ((k - 1) + 1), (rs[j.1]'(by omega)).count (i.1 + 2) :=
          Finset.sum_bij (fun j _ ↦ ⟨j.1, by omega⟩) (fun _ _ ↦ Finset.mem_univ _)
            (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
            (fun j _ ↦ ⟨⟨j.1, by omega⟩, Finset.mem_univ _, rfl⟩) (fun _ _ ↦ rfl)
        rw [hfin, Fin.sum_univ_castSucc]
        simp
      have hlast0 : (rs[k - 1]'(by omega)).count (i.1 + 2) = 0 := by
        have hget : rs[k - 1]'(by omega) = List.replicate (c[k - 1]'(by omega)) 1 := by
          simp [rs]
        rw [hget, List.count_replicate]
        simp
      have hsum_j : ∑ j : Fin (k - 1), (rs[j.1]'(by omega)).count (i.1 + 2) =
          ∑ j : Fin (k - 1), B i j := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hj : j.1 < k - 1 := j.isLt
        have hget : rs[j.1]'(by omega) =
            buildRun (c[j.1]'(by omega)) (fun r' ↦ B r' ⟨j.1, hj⟩) := by
          simp [rs, hj]
        rw [hget]
        simp only [buildRun, List.count_append, List.count_replicate]
        have h1 : (if (1 == i.1 + 2) = true then c[j.1]'(by omega) else 0) = 0 := by simp
        rw [h1, zero_add, count_flatMap_replicate]
        simp [show 2 ≤ i.1 + 2 ∧ i.1 + 2 - 2 < n - 1 by omega]
      rw [hcast, hlast0, add_zero, hsum_j, hB_row i]
    have hwc : wordContent n w = a := by
      apply List.ext_getElem
      · simp [hlen]
      · intro m hm1 hm2
        rw [length_wordContent] at hm1
        rw [getElem_wordContent _ _ m hm1]
        rcases m with _ | m'
        · exact hcount_one
        · exact hcount_gt ⟨m', by omega⟩
    have hw_len : w.length = n := by
      have hsum_w : w.length = (wordContent n w).sum := by
        rw [wordContent_def, List.sum_ofFn]
        have heq_f : ∑ i : Fin n, w.count (i.1 + 1) =
            (w.filter fun x ↦ decide (1 ≤ x ∧ x ≤ n)).length := by
          suffices hgen : ∀ l : List ℕ, ∑ i : Fin n, l.count (i.1 + 1) =
              (l.filter fun x ↦ decide (1 ≤ x ∧ x ≤ n)).length from hgen w
          intro l
          induction l with
          | nil => simp
          | cons y ys ih =>
            have hcnt_step : (∑ i : Fin n, (y :: ys).count (i.1 + 1)) =
                ∑ i : Fin n, (ys.count (i.1 + 1) + if i.1 + 1 = y then 1 else 0) := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [List.count_cons]
              by_cases hiy : i.1 + 1 = y
              · simp [hiy]
              · simp [hiy, Ne.symm hiy]
            rw [hcnt_step, List.filter_cons]
            by_cases hy : 1 ≤ y ∧ y ≤ n
            · simp only [decide_eq_true hy, ↓reduceIte, List.length_cons, ← ih]
              rw [Finset.sum_add_distrib]
              congr 1
              have h1 : (∑ i : Fin n, if i.1 + 1 = y then (1 : ℕ) else 0) =
                  ∑ i : Fin n, if i = ⟨y - 1, by omega⟩ then (1 : ℕ) else 0 := by
                refine Finset.sum_congr rfl fun i _ ↦ ?_
                split_ifs with h1 h2 h3
                · rfl
                · exfalso; exact h2 (Fin.ext (by dsimp only; omega))
                · exfalso; exact h1 (by have := congrArg Fin.val h3; dsimp only at this; omega)
                · rfl
              exact h1.trans (by simp)
            · simp only [decide_eq_false hy, Bool.false_eq_true, ↓reduceIte, ← ih]
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              have hne : i.1 + 1 ≠ y := fun heq ↦ hy ⟨by omega, by omega⟩
              simp [hne]
        have hfilt : (w.filter fun x ↦ decide (1 ≤ x ∧ x ≤ n)) = w :=
          List.filter_eq_self.mpr fun x hx ↦ decide_eq_true (hw_bounds x hx)
        rw [heq_f, hfilt]
      rw [hsum_w, hwc, ((isFubiniContent_def a).mp ha).1, hlen]
    let r₀ : Fin w.length → Fin w.length :=
      ofWord w fun x hx ↦ ⟨(hw_bounds x hx).1, by rw [hw_len]; exact (hw_bounds x hx).2⟩
    let r : Fin n → Fin n := Fin.cast hw_len ∘ r₀ ∘ Fin.cast hw_len.symm
    have hto : toWord r = w := by
      apply List.ext_getElem
      · rw [length_toWord]; exact hw_len.symm
      · intro i hi1 hi2
        rw [getElem_toWord]
        have hmem := hw_bounds w[i] (List.getElem_mem hi2)
        simp only [r, r₀, Function.comp_apply, Fin.val_cast, ofWord_apply]
        omega
    have hcont : content r = a := by
      rw [content_eq_wordContent, hto, hwc]
    have hfub : IsFubiniRanking r :=
      (isFubiniRanking_iff_isFubiniContent r).mpr (by rw [hcont]; exact ha)
    have hr_flat : IsWeaklyFlattenedWeakAscent (toWord r) := by
      rw [isWeaklyFlattenedWeakAscent_iff, hto, weakAscentLeadingTerms_def, leadingTermsByRel_def,
        ← weakAscentRuns_def, hsplit]
      have hfl : (rs.filterMap List.head?).Pairwise (· ≤ ·) := by
        suffices hgen : ∀ l : List (List ℕ), (∀ u ∈ l, u ≠ [] ∧ ∃ hu, u.head hu = 1) →
            (l.filterMap List.head?).Pairwise (· ≤ ·) from
          hgen rs fun u hu ↦ by
            obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hu
            have hu_ne : rs[j] ≠ [] := hrs_ne _ (List.getElem_mem hj)
            exact ⟨hu_ne, hu_ne, hrs_heads j hj hu_ne⟩
        intro l hl
        induction l with
        | nil => simp
        | cons u us ih =>
          obtain ⟨hu_ne, _, hu_hd⟩ := hl u (List.mem_cons_self ..)
          obtain ⟨x, xs, rfl⟩ := List.exists_cons_of_ne_nil hu_ne
          simp only [List.head_cons] at hu_hd
          subst hu_hd
          simp only [List.filterMap_cons, List.head?_cons, List.pairwise_cons]
          refine ⟨fun z hz ↦ ?_, ih fun v hv ↦ hl v (List.mem_cons_of_mem _ hv)⟩
          rw [List.mem_filterMap] at hz
          obtain ⟨v, hv, hv_hd⟩ := hz
          obtain ⟨hv_ne, _, hv_head⟩ := hl v (List.mem_cons_of_mem _ hv)
          rw [List.head?_eq_some_head hv_ne, Option.some.injEq] at hv_hd
          omega
      exact hfl
    have hr_run : weakAscentRunCount (toWord r) = k := by
      rw [weakAscentRunCount_def, hto, hsplit, hrs_len]
    have hr_last : (toWord r).getLast? = some 1 := by
      rw [hto]
      have hrs_ne_list : rs ≠ [] := List.ne_nil_of_length_pos (by omega)
      obtain ⟨hflat_ne, hlast_ne, hlast_eq⟩ := getLast_flatten_eq_of_ne_nil hrs_ne_list hrs_ne
      have hflat_val : rs.flatten.getLast hflat_ne = 1 := by
        rw [hlast_eq]
        have hgl : rs.getLast hrs_ne_list = rs[k - 1]'(by omega) := by
          rw [List.getLast_eq_getElem]; congr 1; omega
        have hget_last : rs[k - 1]'(by omega) = List.replicate (c[k - 1]'(by omega)) 1 := by
          simp [rs]
        have hc_last : 1 ≤ c[k - 1]'(by omega) := hc_pos _ (List.getElem_mem _)
        have hmem_last : (rs.getLast hrs_ne_list).getLast hlast_ne ∈
            List.replicate (c[k - 1]'(by omega)) 1 := by
          rw [← hget_last, ← hgl]
          exact List.getLast_mem _
        exact (List.mem_replicate.mp hmem_last).2
      have hflat_pos : 0 < rs.flatten.length := List.length_pos_iff.mpr hflat_ne
      change rs.flatten.getLast? = some 1
      rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega), Option.some.injEq,
        ← List.getLast_eq_getElem hflat_ne]
      exact hflat_val
    refine ⟨r, by simp [S, hfub, hr_flat, hr_run, hcont, hr_last], ?_⟩
    rw [Prod.ext_iff]
    refine ⟨?_, ?_⟩
    · apply List.ext_getElem
      · simp [hto, hsplit, hrs_len, hc_len]
      · intro j hj1 hj2
        dsimp only at hj1
        simp only [List.length_map, hto, hsplit, hrs_len] at hj1
        rw [hc_len] at hj2
        simp only [List.getElem_map, hto, hsplit]
        have hget : rs[j]'(by omega) = if h : j < k - 1 then
            buildRun (c[j]'(by omega)) (fun i ↦ B i ⟨j, h⟩)
            else List.replicate (c[k - 1]'(by omega)) 1 := by simp [rs]
        rw [hget]
        split_ifs with hj
        · simp only [buildRun, List.count_append, List.count_replicate, beq_self_eq_true,
            ↓reduceIte]
          have h0 : ((List.finRange (n - 1)).flatMap fun i ↦
              List.replicate (B i ⟨j, hj⟩) (i.1 + 2)).count 1 = 0 := by
            rw [count_flatMap_replicate]; simp
          omega
        · have hj_last : j = k - 1 := by omega
          simp [hj_last]
    · ext i j
      simp only [Matrix.of_apply, hto, hsplit, hrs_len, show j.1 < k by omega, ↓reduceDIte]
      have hj : j.1 < k - 1 := j.isLt
      have hget : rs[j.1]'(by omega) = buildRun (c[j.1]'(by omega)) (fun r' ↦ B r' ⟨j.1, hj⟩) := by
        simp [rs, hj]
      rw [hget]
      simp only [buildRun, List.count_append, List.count_replicate]
      have h1 : (if (1 == i.1 + 2) = true then c[j.1]'(by omega) else 0) = 0 := by simp
      rw [h1, zero_add, count_flatMap_replicate]
      simp [show 2 ≤ i.1 + 2 ∧ i.1 + 2 - 2 < n - 1 by omega]

end EndInOne

/-! ### Disproof of the literal statement of Proposition `\ref{prop:end_in_1}` -/

section Disproof

private theorem isFubiniContent_four : IsFubiniContent [3, 0, 0, 1] := by
  have hc : [3, 0, 0, 1] = expandReducedContent [3, 1] := by
    simp [expandReducedContent_cons, expandReducedContent_nil]
  rw [hc]
  exact isFubiniContent_expandReducedContent (by decide)

private theorem isFubiniContent_six : IsFubiniContent [3, 0, 0, 1, 2, 0] := by
  have hc : [3, 0, 0, 1, 2, 0] = expandReducedContent [3, 1, 2] := by
    simp [expandReducedContent_cons, expandReducedContent_nil]
  rw [hc]
  exact isFubiniContent_expandReducedContent (by decide)

theorem prop_end_in_1_literal_lhs_four :
    endInOneWeakFlatCount 4 3 [3, 0, 0, 1] = 0 := by
  rw [endInOneWeakFlatCount_eq_choose_mul_card_matrices (by decide) (by decide)
    isFubiniContent_four (by decide)]
  have hempty :
      nonemptyColWeakCompMatrices 3 2
        (fun i : Fin 3 ↦ [3, 0, 0, 1][i.1 + 1]'(by
          have h4 : [3, 0, 0, 1].length = 4 := rfl
          exact Nat.lt_of_lt_of_eq (Nat.add_lt_add_right i.isLt 1) h4.symm)) = ∅ := by
    refine nonemptyColWeakCompMatrices_eq_empty_of_sum_lt ?_
    decide
  rw [hempty]
  simp

theorem prop_end_in_1_literal_rhs_four :
    ([3, 0, 0, 1][0]! - 1).choose (3 - 1) *
      (nonemptyColWeakCompMatrices 4 (3 - 1) fun i ↦ [3, 0, 0, 1][i.1]).card = 6 := by
  have hcard : (nonemptyColWeakCompMatrices 4 2 fun i ↦ [3, 0, 0, 1][i.1]).card = 6 := by
    rw [card_nonemptyColWeakCompMatrices_two_cols (by decide)]
    decide
  simpa using hcard

theorem prop_end_in_1_literal_lhs_six :
    endInOneWeakFlatCount 6 3 [3, 0, 0, 1, 2, 0] = 4 := by
  rw [endInOneWeakFlatCount_eq_choose_mul_card_matrices (by decide) (by decide)
    isFubiniContent_six (by decide)]
  have hcard :
      (nonemptyColWeakCompMatrices 5 2
        fun i : Fin 5 ↦ [3, 0, 0, 1, 2, 0][i.1 + 1]'(by simp; omega)).card = 4 := by
    rw [card_nonemptyColWeakCompMatrices_two_cols (by decide)]
    decide
  simpa using hcard

theorem prop_end_in_1_literal_rhs_six :
    ([3, 0, 0, 1, 2, 0][0]! - 1).choose (3 - 1) *
      (nonemptyColWeakCompMatrices 6 (3 - 1) fun i ↦ [3, 0, 0, 1, 2, 0][i.1]).card = 22 := by
  have hcard :
      (nonemptyColWeakCompMatrices 6 2 fun i ↦ [3, 0, 0, 1, 2, 0][i.1]).card = 22 := by
    rw [card_nonemptyColWeakCompMatrices_two_cols (by decide)]
    decide
  simpa using hcard

/-- Joint non-vacuity witness showing `{n = 6, k = 3, a = [3, 0, 0, 1, 2, 0]}` satisfies all
hypotheses of Proposition `\ref{prop:end_in_1}` even under the repaired range
`2 ≤ k ≤ a_1 ≤ n - k + 1`. -/
theorem prop_end_in_1_nonvacuity_six :
    let n : ℕ := 6
    let k : ℕ := 3
    let a : List ℕ := [3, 0, 0, 1, 2, 0]
    IsFubiniContent a ∧ a.length = n ∧ 2 ≤ k ∧ k ≤ a[0]! ∧ a[0]! ≤ n - k + 1 ∧
      a[0]! ≠ n - k + 1 := by
  refine ⟨isFubiniContent_six, by decide, by decide, by decide, by decide, by decide⟩

/-- **Disproof of the literal Proposition `\ref{prop:end_in_1}`** (`article.tex:571-578`): the
published statement uses `n × (k - 1)` matrices including row `a_1` instead of `(n - 1) × (k - 1)`
matrices on rows `a_2, ..., a_n` (here refuted at `n = 6, k = 3, a = [3, 0, 0, 1, 2, 0]`, where
`4 ≠ 22`, and also at `n = 4, k = 3, a = [3, 0, 0, 1]`, where `0 ≠ 6`). -/
theorem prop_end_in_1_literal_disproof :
    ¬ (∀ (n k : ℕ) (a : List ℕ),
      1 ≤ n → 1 ≤ k → IsFubiniContent a → a.length = n →
      k ≤ a[0]! → a[0]! ≠ n - k + 1 →
      endInOneWeakFlatCount n k a =
        (a[0]! - 1).choose (k - 1) *
          (nonemptyColWeakCompMatrices n (k - 1) fun i ↦ a[i.1]!).card) := by
  intro h
  have h6 := h 6 3 [3, 0, 0, 1, 2, 0] (by decide) (by decide) isFubiniContent_six (by decide)
    (by decide) (by decide)
  have hfun : (fun i : Fin 6 ↦ [3, 0, 0, 1, 2, 0][i.1]!) =
      (fun i : Fin 6 ↦ [3, 0, 0, 1, 2, 0][i.1]) := by
    funext i
    fin_cases i <;> rfl
  rw [hfun, prop_end_in_1_literal_lhs_six, prop_end_in_1_literal_rhs_six] at h6
  omega

end Disproof

end Papers.arxiv_2504_06466
