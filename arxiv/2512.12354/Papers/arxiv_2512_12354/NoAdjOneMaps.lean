module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Brian Hopkins, Aram Tangboonduangjit,
   "Arndt and Carlitz Compositions", arXiv:2512.12354, https://arxiv.org/abs/2512.12354v1, DOI:
   https://doi.org/10.1016/j.tcs.2026.116156. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2512_12354.Compositions

/-!
# List Maps Between Carlitz--Arndt and No-Adjacent-Ones Compositions

Formalizes the underlying list transformations, invariant preservation, and mutual inversion laws
between Carlitz--Arndt compositions `CA(n)` and compositions without adjacent `1`s
`C_{\widehat{1,1}}(n)` from Section 2 of Brian Hopkins and Aram
Tangboonduangjit, *"Arndt and Carlitz Compositions"*
(`ArndtCarlitz.tex`, `arXiv:2512.12354`), built on
`Papers.arxiv_2512_12354.Compositions`:

- **Left-to-right scan and structural list maps**:
  `Papers.arxiv_2512_12354.noAdjOneLeftStep`,
  `Papers.arxiv_2512_12354.noAdjOneLeftIter`,
  `Papers.arxiv_2512_12354.noAdjOneToCAListAux`,
  `Papers.arxiv_2512_12354.noAdjOneToCAList`, and the right-to-left map
  `Papers.arxiv_2512_12354.caToNoAdjOneList`.
- **Iteration equivalence, invariant preservation, and mutual inversion**:
  `Papers.arxiv_2512_12354.noAdjOneLeftIter_eq_noAdjOneToCAList`, positivity and sum
  preservation (`Papers.arxiv_2512_12354.noAdjOneToCAList_pos`,
  `Papers.arxiv_2512_12354.noAdjOneToCAList_sum`,
  `Papers.arxiv_2512_12354.pairwiseEvenRel_noAdjOneToCAList`,
  `Papers.arxiv_2512_12354.caToNoAdjOneList_pos`,
  `Papers.arxiv_2512_12354.caToNoAdjOneList_sum`,
  `Papers.arxiv_2512_12354.noAdjOneList_caToNoAdjOneList`), and mutual inverse theorems
  `Papers.arxiv_2512_12354.noAdjOneToCAList_caToNoAdjOneList` and
  `Papers.arxiv_2512_12354.caToNoAdjOneList_noAdjOneToCAList`.

## Main declarations

- `Papers.arxiv_2512_12354.noAdjOneLeftStep`,
  `Papers.arxiv_2512_12354.noAdjOneLeftStep_def`,
  `Papers.arxiv_2512_12354.noAdjOneLeftStep_nil`,
  `Papers.arxiv_2512_12354.noAdjOneLeftStep_singleton`.
- `Papers.arxiv_2512_12354.noAdjOneLeftIter`,
  `Papers.arxiv_2512_12354.noAdjOneLeftIter_def`.
- `Papers.arxiv_2512_12354.noAdjOneToCAListAux`,
  `Papers.arxiv_2512_12354.noAdjOneToCAList`,
  `Papers.arxiv_2512_12354.noAdjOneToCAList_def`,
  `Papers.arxiv_2512_12354.noAdjOneToCAList_nil`,
  `Papers.arxiv_2512_12354.noAdjOneToCAList_singleton`.
- `Papers.arxiv_2512_12354.caToNoAdjOneList`,
  `Papers.arxiv_2512_12354.caToNoAdjOneList_def`,
  `Papers.arxiv_2512_12354.caToNoAdjOneList_nil`,
  `Papers.arxiv_2512_12354.caToNoAdjOneList_singleton`.
- `Papers.arxiv_2512_12354.noAdjOneLeftIter_eq_noAdjOneToCAList`,
  `Papers.arxiv_2512_12354.noAdjOneToCAList_pos`,
  `Papers.arxiv_2512_12354.noAdjOneToCAList_sum`,
  `Papers.arxiv_2512_12354.pairwiseEvenRel_noAdjOneToCAList`,
  `Papers.arxiv_2512_12354.caToNoAdjOneList_pos`,
  `Papers.arxiv_2512_12354.caToNoAdjOneList_sum`,
  `Papers.arxiv_2512_12354.noAdjOneList_caToNoAdjOneList`,
  `Papers.arxiv_2512_12354.noAdjOneToCAList_caToNoAdjOneList`,
  `Papers.arxiv_2512_12354.caToNoAdjOneList_noAdjOneToCAList`.

## Source correspondence

Source file: `ArndtCarlitz.tex` (`arXiv:2512.12354`):

- Section 2 (`\label{without-11-bij}` list maps and inversion proofs):
  `Papers.arxiv_2512_12354.noAdjOneLeftStep`, `Papers.arxiv_2512_12354.noAdjOneLeftIter`,
  `Papers.arxiv_2512_12354.noAdjOneToCAList`, `Papers.arxiv_2512_12354.caToNoAdjOneList`,
  `Papers.arxiv_2512_12354.noAdjOneLeftIter_eq_noAdjOneToCAList`,
  `Papers.arxiv_2512_12354.noAdjOneToCAList_pos`,
  `Papers.arxiv_2512_12354.noAdjOneToCAList_sum`,
  `Papers.arxiv_2512_12354.pairwiseEvenRel_noAdjOneToCAList`,
  `Papers.arxiv_2512_12354.caToNoAdjOneList_pos`,
  `Papers.arxiv_2512_12354.caToNoAdjOneList_sum`,
  `Papers.arxiv_2512_12354.noAdjOneList_caToNoAdjOneList`,
  `Papers.arxiv_2512_12354.noAdjOneToCAList_caToNoAdjOneList`,
  `Papers.arxiv_2512_12354.caToNoAdjOneList_noAdjOneToCAList`.

## Formalization Notes

None. (See `Papers.arxiv_2512_12354.NoAdjOneBijection` for the analysis of the left-to-right
forward scan in the proof of `\label{without-11-bij}`.)
-/

@[expose] public section

namespace Papers.arxiv_2512_12354

open scoped Finset

/-! ### Left-to-right scan and structural list maps -/

/-- Single leftmost scan step from `C_{\widehat{1,1}}(n)` toward `CA(n)` replacing the first
odd-positioned equal pair `(k, k, m)` by `(2k - 1, 1, 1)` when `m = 1` and `(2k - 2, 1, 1, m)`
otherwise (with `m = 0` when the pair is trailing). -/
def noAdjOneLeftStep : List ℕ → List ℕ
  | [] => [] | [a] => [a]
  | a :: b :: t =>
    if a ≠ b then a :: b :: noAdjOneLeftStep t
    else match t with | 1 :: r => (2 * a - 1) :: 1 :: 1 :: r | _ => (2 * a - 2) :: 1 :: 1 :: t

theorem noAdjOneLeftStep_def (l : List ℕ) :
    noAdjOneLeftStep l = match l with
      | [] => [] | [a] => [a]
      | a :: b :: t => if a ≠ b then a :: b :: noAdjOneLeftStep t
        else match t with
          | 1 :: r => (2 * a - 1) :: 1 :: 1 :: r | _ => (2 * a - 2) :: 1 :: 1 :: t := by
  cases l with | nil => rfl | cons _ t => cases t <;> rfl

@[simp] theorem noAdjOneLeftStep_nil : noAdjOneLeftStep [] = [] := rfl
@[simp] theorem noAdjOneLeftStep_singleton (a : ℕ) : noAdjOneLeftStep [a] = [a] := rfl

/-- Iterated closure of `noAdjOneLeftStep` running for `d.length` steps. -/
def noAdjOneLeftIter (d : List ℕ) : List ℕ := noAdjOneLeftStep^[d.length] d

theorem noAdjOneLeftIter_def (d : List ℕ) :
    noAdjOneLeftIter d = noAdjOneLeftStep^[d.length] d := rfl

/-- Structural recursive helper implementing `noAdjOneToCAList`; `true` prepends a `1`. -/
def noAdjOneToCAListAux : List ℕ → Bool → List ℕ
  | [], false => [] | [a], false => [a]
  | a :: b :: 1 :: r, false =>
    if a ≠ b then a :: b :: noAdjOneToCAListAux (1 :: r) false
    else (2 * a - 1) :: 1 :: noAdjOneToCAListAux r true
  | a :: b :: t, false =>
    if a ≠ b then a :: b :: noAdjOneToCAListAux t false
    else (2 * a - 2) :: 1 :: noAdjOneToCAListAux t true
  | [], true => [1]
  | b :: 1 :: r, true =>
    if 1 ≠ b then 1 :: b :: noAdjOneToCAListAux (1 :: r) false
    else 1 :: 1 :: noAdjOneToCAListAux r true
  | b :: t, true =>
    if 1 ≠ b then 1 :: b :: noAdjOneToCAListAux t false
    else 0 :: 1 :: noAdjOneToCAListAux t true

/-- Structural recursive map from `C_{\widehat{1,1}}(n)` to `CA(n)`. -/
def noAdjOneToCAList (l : List ℕ) : List ℕ := noAdjOneToCAListAux l false

theorem noAdjOneToCAList_def (l : List ℕ) :
    noAdjOneToCAList l = noAdjOneToCAListAux l false := rfl

@[simp] theorem noAdjOneToCAList_nil : noAdjOneToCAList [] = [] := rfl
@[simp] theorem noAdjOneToCAList_singleton (a : ℕ) : noAdjOneToCAList [a] = [a] := rfl

/-- Structural right-to-left map from `CA(n)` to `C_{\widehat{1,1}}(n)`. -/
def caToNoAdjOneList : List ℕ → List ℕ
  | [] => [] | [a] => [a]
  | p :: 1 :: 1 :: rest =>
    if p % 2 = 1 then match rest with
      | [] => [(p + 1) / 2, (p + 1) / 2, 1]
      | m :: tail => (p + 1) / 2 :: (p + 1) / 2 :: 1 :: m :: caToNoAdjOneList tail
    else match rest with
      | [] => [(p + 2) / 2, (p + 2) / 2]
      | m :: tail => (p + 2) / 2 :: (p + 2) / 2 :: m :: caToNoAdjOneList tail
  | a :: b :: t => a :: b :: caToNoAdjOneList t

theorem caToNoAdjOneList_def (l : List ℕ) :
    caToNoAdjOneList l = match l with
      | [] => [] | [a] => [a]
      | p :: 1 :: 1 :: rest =>
        if p % 2 = 1 then match rest with
          | [] => [(p + 1) / 2, (p + 1) / 2, 1]
          | m :: tail => (p + 1) / 2 :: (p + 1) / 2 :: 1 :: m :: caToNoAdjOneList tail
        else match rest with
          | [] => [(p + 2) / 2, (p + 2) / 2]
          | m :: tail => (p + 2) / 2 :: (p + 2) / 2 :: m :: caToNoAdjOneList tail
      | a :: b :: t => a :: b :: caToNoAdjOneList t := by
  rcases l with _ | ⟨a, _ | ⟨_ | _ | b, _ | ⟨_ | _ | c, _ | ⟨m, tail⟩⟩⟩⟩ <;> rfl

@[simp] theorem caToNoAdjOneList_nil : caToNoAdjOneList [] = [] := rfl
@[simp] theorem caToNoAdjOneList_singleton (a : ℕ) : caToNoAdjOneList [a] = [a] := rfl

private theorem noAdjOneToCAListAux_true (l : List ℕ) :
    noAdjOneToCAListAux l true = noAdjOneToCAList (1 :: l) := by
  rcases l with _ | ⟨_ | _ | b, _ | ⟨_ | _ | c, r⟩⟩ <;>
    simp [noAdjOneToCAList, noAdjOneToCAListAux]

private theorem noAdjOneToCAList_cons_cons_ne {a b : ℕ} (hab : a ≠ b) (t : List ℕ) :
    noAdjOneToCAList (a :: b :: t) = a :: b :: noAdjOneToCAList t := by
  rcases t with _ | ⟨_ | _ | c, r⟩ <;> simp [noAdjOneToCAList, noAdjOneToCAListAux, hab]

private theorem noAdjOneToCAList_cons_cons_one (a : ℕ) (r : List ℕ) :
    noAdjOneToCAList (a :: a :: 1 :: r) = (2 * a - 1) :: 1 :: noAdjOneToCAList (1 :: r) := by
  simp [noAdjOneToCAList, noAdjOneToCAListAux, noAdjOneToCAListAux_true]

private theorem noAdjOneToCAList_cons_cons_nil (a : ℕ) :
    noAdjOneToCAList [a, a] = [2 * a - 2, 1, 1] := by
  simp [noAdjOneToCAList, noAdjOneToCAListAux]

private theorem noAdjOneToCAList_cons_cons_ne_one {x : ℕ} (hx1 : x ≠ 1) (a : ℕ) (r : List ℕ) :
    noAdjOneToCAList (a :: a :: x :: r) = (2 * a - 2) :: 1 :: noAdjOneToCAList (1 :: x :: r) := by
  cases x with
  | zero => simp [noAdjOneToCAList, noAdjOneToCAListAux, noAdjOneToCAListAux_true]
  | succ x => cases x with
    | zero => exact absurd rfl hx1
    | succ x => simp [noAdjOneToCAList, noAdjOneToCAListAux, noAdjOneToCAListAux_true]

/-! ### Iteration equivalence, invariant preservation, and mutual inversion -/

private theorem noAdjOneList_cons_tail {a : ℕ} {t : List ℕ} (h : NoAdjOneList (a :: t)) :
    NoAdjOneList t := by
  cases t with | nil => simp | cons _ _ => rw [noAdjOneList_cons_cons] at h; exact h.2

private theorem noAdjOneList_cons_of_not_one {b : ℕ} {r : List ℕ}
    (h : ¬(b = 1 ∧ r.head? = some 1)) (hr : NoAdjOneList r) : NoAdjOneList (b :: r) := by
  cases r with
  | nil => simp
  | cons x s =>
    simp only [List.head?_cons, Option.some.injEq] at h
    exact (noAdjOneList_cons_cons b x s).mpr ⟨h, hr⟩

private theorem noAdjOneLeftStep_iterate_nil (m : ℕ) : noAdjOneLeftStep^[m] [] = [] := by
  induction m with | zero => rfl | succ m ih => rw [Function.iterate_succ_apply', ih]; rfl

private theorem noAdjOneLeftStep_iterate_singleton (a m : ℕ) :
    noAdjOneLeftStep^[m] [a] = [a] := by
  induction m with | zero => rfl | succ m ih => rw [Function.iterate_succ_apply', ih]; rfl

private theorem noAdjOneLeftStep_iterate_cons_cons {a b : ℕ} (hab : a ≠ b) (m : ℕ) (l : List ℕ) :
    noAdjOneLeftStep^[m] (a :: b :: l) = a :: b :: noAdjOneLeftStep^[m] l := by
  induction m generalizing l with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ← ih]
    simp [noAdjOneLeftStep, hab]

private theorem noAdjOneLeftIter_ge_length :
    ∀ (n : ℕ) (d : List ℕ), d.length ≤ n → (∀ x ∈ d, 1 ≤ x) → NoAdjOneList d →
      ∀ m : ℕ, d.length ≤ m → noAdjOneLeftStep^[m] d = noAdjOneToCAList d
  | _, [], _, _, _, m, _ => noAdjOneLeftStep_iterate_nil m
  | _, [_], _, _, _, m, _ => noAdjOneLeftStep_iterate_singleton _ m
  | n + 1, a :: b :: t, hlen, hpos, hno, m, hm => by
    simp only [List.length_cons] at hlen hm
    by_cases hab : a ≠ b
    · rw [noAdjOneLeftStep_iterate_cons_cons hab,
        noAdjOneLeftIter_ge_length n t (by omega) (fun z hz ↦ hpos z (by simp [hz]))
          (noAdjOneList_cons_tail (noAdjOneList_cons_tail hno)) m (by omega),
        noAdjOneToCAList_cons_cons_ne hab]
    · push Not at hab; subst hab; have hno_bt := noAdjOneList_cons_tail hno
      have ha : 2 ≤ a := by rw [noAdjOneList_cons_cons] at hno; have := hpos a (by simp); omega
      obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ m by omega)
      rw [Function.iterate_succ_apply]
      rcases t with _ | ⟨x, r⟩
      · have hs : noAdjOneLeftStep [a, a] = (2 * a - 2) :: 1 :: [1] := by simp [noAdjOneLeftStep]
        rw [hs, noAdjOneLeftStep_iterate_cons_cons (by omega), noAdjOneLeftStep_iterate_singleton,
          noAdjOneToCAList_cons_cons_nil]
      · by_cases hx1 : x = 1
        · subst hx1
          have hs : noAdjOneLeftStep (a :: a :: 1 :: r) = (2 * a - 1) :: 1 :: 1 :: r := by
            simp [noAdjOneLeftStep]
          rw [hs, noAdjOneLeftStep_iterate_cons_cons (by omega),
            noAdjOneLeftIter_ge_length n (1 :: r) (by simp at hlen ⊢; omega)
              (fun z hz ↦ hpos z (by simp [hz])) (noAdjOneList_cons_tail hno_bt) m'
              (by simp at hm ⊢; omega),
            noAdjOneToCAList_cons_cons_one]
        · have hs : noAdjOneLeftStep (a :: a :: x :: r) = (2 * a - 2) :: 1 :: 1 :: x :: r := by
            simp [noAdjOneLeftStep, hx1]
          have hno1 : NoAdjOneList (1 :: x :: r) :=
            (noAdjOneList_cons_cons 1 x r).mpr ⟨fun h ↦ hx1 h.2, noAdjOneList_cons_tail hno_bt⟩
          have hpos1 : ∀ z ∈ 1 :: x :: r, 1 ≤ z := fun z hz ↦ by
            rcases List.mem_cons.mp hz with rfl | hz'
            · exact le_refl 1
            · exact hpos z (by simp [hz'])
          rw [hs, noAdjOneLeftStep_iterate_cons_cons (by omega),
            noAdjOneLeftIter_ge_length n (1 :: x :: r) (by simp at hlen ⊢; omega)
              hpos1 hno1 m' (by simp at hm ⊢; omega),
            noAdjOneToCAList_cons_cons_ne_one hx1]

/-- For every positive list `d` without adjacent `1`s, iterating `noAdjOneLeftStep` equals
`noAdjOneToCAList d`. -/
theorem noAdjOneLeftIter_eq_noAdjOneToCAList {d : List ℕ} (hpos : ∀ x ∈ d, 1 ≤ x)
    (hno : NoAdjOneList d) : noAdjOneLeftIter d = noAdjOneToCAList d :=
  noAdjOneLeftIter_ge_length d.length d le_rfl hpos hno d.length le_rfl

private theorem noAdjOneToCAList_props :
    ∀ (n : ℕ) (d : List ℕ), d.length ≤ n → (∀ x ∈ d, 1 ≤ x) → NoAdjOneList d →
      (∀ x ∈ noAdjOneToCAList d, 1 ≤ x) ∧ (noAdjOneToCAList d).sum = d.sum ∧
        PairwiseEvenRel (· ≠ ·) (noAdjOneToCAList d)
  | _, [], _, _, _ => by simp
  | _, [a], _, hpos, _ => by simpa [noAdjOneToCAList, noAdjOneToCAListAux] using hpos
  | n + 1, a :: b :: t, hlen, hpos, hno => by
    simp only [List.length_cons] at hlen
    by_cases hab : a ≠ b
    · have ih := noAdjOneToCAList_props n t (by omega)
        (fun z hz ↦ hpos z (by simp [hz])) (noAdjOneList_cons_tail (noAdjOneList_cons_tail hno))
      rw [noAdjOneToCAList_cons_cons_ne hab]
      simp only [List.mem_cons, forall_eq_or_imp, List.sum_cons, pairwiseEvenRel_cons_cons]
      exact ⟨⟨hpos a (by simp), hpos b (by simp), ih.1⟩, by omega, hab, ih.2.2⟩
    · push Not at hab; subst hab; have hno_bt := noAdjOneList_cons_tail hno
      have ha : 2 ≤ a := by rw [noAdjOneList_cons_cons] at hno; have := hpos a (by simp); omega
      rcases t with _ | ⟨x, r⟩
      · rw [noAdjOneToCAList_cons_cons_nil]
        simp only [List.mem_cons, forall_eq_or_imp, List.not_mem_nil, false_implies,
          implies_true, and_true, List.sum_cons, List.sum_nil, pairwiseEvenRel_cons_cons,
          pairwiseEvenRel_singleton, ne_eq]
        exact ⟨⟨by omega, le_refl 1, le_refl 1⟩, by omega, by omega⟩
      · by_cases hx1 : x = 1
        · subst hx1
          have ih := noAdjOneToCAList_props n (1 :: r) (by simp at hlen ⊢; omega)
            (fun z hz ↦ hpos z (by simp [hz])) (noAdjOneList_cons_tail hno_bt)
          rw [noAdjOneToCAList_cons_cons_one]
          simp only [List.mem_cons, forall_eq_or_imp, List.sum_cons, pairwiseEvenRel_cons_cons]
          exact ⟨⟨by omega, le_refl 1, ih.1⟩, by simp at ih ⊢; omega, by omega, ih.2.2⟩
        · have hno1 : NoAdjOneList (1 :: x :: r) :=
            (noAdjOneList_cons_cons 1 x r).mpr ⟨fun h ↦ hx1 h.2, noAdjOneList_cons_tail hno_bt⟩
          have hpos1 : ∀ z ∈ 1 :: x :: r, 1 ≤ z := fun z hz ↦ by
            rcases List.mem_cons.mp hz with rfl | hz'
            · exact le_refl 1
            · exact hpos z (by simp [hz'])
          have ih := noAdjOneToCAList_props n (1 :: x :: r) (by simp at hlen ⊢; omega) hpos1 hno1
          rw [noAdjOneToCAList_cons_cons_ne_one hx1]
          simp only [List.mem_cons, forall_eq_or_imp, List.sum_cons, pairwiseEvenRel_cons_cons]
          exact ⟨⟨by omega, le_refl 1, ih.1⟩, by simp at ih ⊢; omega, by omega, ih.2.2⟩

/-- `noAdjOneToCAList` preserves positivity on `NoAdjOneList` lists. -/
theorem noAdjOneToCAList_pos {d : List ℕ} (hpos : ∀ x ∈ d, 1 ≤ x) (hno : NoAdjOneList d) :
    ∀ x ∈ noAdjOneToCAList d, 1 ≤ x :=
  (noAdjOneToCAList_props d.length d le_rfl hpos hno).1

/-- `noAdjOneToCAList` preserves list sum on positive `NoAdjOneList` lists. -/
theorem noAdjOneToCAList_sum {d : List ℕ} (hpos : ∀ x ∈ d, 1 ≤ x) (hno : NoAdjOneList d) :
    (noAdjOneToCAList d).sum = d.sum :=
  (noAdjOneToCAList_props d.length d le_rfl hpos hno).2.1

/-- `noAdjOneToCAList` outputs satisfy `PairwiseEvenRel (· ≠ ·)` on positive `NoAdjOneList`
lists. -/
theorem pairwiseEvenRel_noAdjOneToCAList {d : List ℕ} (hpos : ∀ x ∈ d, 1 ≤ x)
    (hno : NoAdjOneList d) : PairwiseEvenRel (· ≠ ·) (noAdjOneToCAList d) :=
  (noAdjOneToCAList_props d.length d le_rfl hpos hno).2.2

private theorem caToNoAdjOneList_cons_cons_of_not {a b : ℕ} {t : List ℕ}
    (h11 : ¬(b = 1 ∧ t.head? = some 1)) :
    caToNoAdjOneList (a :: b :: t) = a :: b :: caToNoAdjOneList t := by
  rcases eq_or_ne b 1 with rfl | hb1
  · rcases t with _ | ⟨c, _⟩
    · rfl
    · have hc1 : c ≠ 1 := fun hc ↦ h11 ⟨rfl, by simp [hc]⟩
      simp [caToNoAdjOneList, hc1]
  · rcases t with _ | ⟨_, _⟩ <;> simp [caToNoAdjOneList, hb1]

private theorem head?_eq_some_one_of_caToNoAdjOneList :
    ∀ {c : List ℕ}, (∀ x ∈ c, 1 ≤ x) → PairwiseEvenRel (· ≠ ·) c →
      (caToNoAdjOneList c).head? = some 1 → c.head? = some 1
  | [], _, _, h => by simp at h
  | [_], _, _, h => by simpa [caToNoAdjOneList] using h
  | p :: 1 :: 1 :: rest, hpos, hrel, h => by
    rw [pairwiseEvenRel_cons_cons] at hrel; have hp : 2 ≤ p := by have := hpos p (by simp); omega
    exfalso; by_cases hodd : p % 2 = 1 <;> cases rest <;>
      simp [caToNoAdjOneList, hodd] at h <;> omega
  | p :: b :: t, hpos, hrel, h => by
    rcases eq_or_ne b 1 with rfl | hb1
    · rcases t with _ | ⟨c, tail⟩
      · simpa [caToNoAdjOneList] using h
      · by_cases hc1 : c = 1
        · subst hc1; rw [pairwiseEvenRel_cons_cons] at hrel
          have hp : 2 ≤ p := by have := hpos p (by simp); have := hrel.1; omega
          exfalso; by_cases hodd : p % 2 = 1 <;> cases tail <;>
            simp [caToNoAdjOneList, hodd] at h <;> omega
        · simpa [caToNoAdjOneList, hc1] using h
    · cases t <;> simp [caToNoAdjOneList, hb1] at h <;> simp [h]

private theorem caToNoAdjOneList_props :
    ∀ (n : ℕ) (c : List ℕ), c.length ≤ n → (∀ x ∈ c, 1 ≤ x) → PairwiseEvenRel (· ≠ ·) c →
      (∀ x ∈ caToNoAdjOneList c, 1 ≤ x) ∧ (caToNoAdjOneList c).sum = c.sum ∧
        NoAdjOneList (caToNoAdjOneList c)
  | _, [], _, _, _ => by simp
  | _, [a], _, hpos, _ => by simpa using hpos
  | n + 1, a :: b :: t, hlen, hpos, hrel => by
    simp only [List.length_cons] at hlen; rw [pairwiseEvenRel_cons_cons] at hrel
    have ha := hpos a (by simp); have hb := hpos b (by simp)
    by_cases h11 : b = 1 ∧ t.head? = some 1
    · rcases h11 with ⟨rfl, ht1⟩; rcases t with _ | ⟨c, rest⟩
      · simp at ht1
      · simp only [List.head?_cons, Option.some.injEq] at ht1; subst ht1
        have ha2 : 2 ≤ a := by have := hrel.1; omega
        by_cases hodd : a % 2 = 1
        · cases rest with
          | nil =>
            simp only [caToNoAdjOneList, hodd, ↓reduceIte, List.mem_cons, forall_eq_or_imp,
              List.not_mem_nil, false_implies, implies_true, and_true, List.sum_cons, List.sum_nil,
              noAdjOneList_cons_cons, noAdjOneList_singleton]
            exact ⟨⟨by omega, by omega, le_refl 1⟩, by omega, by omega, by omega⟩
          | cons m tail =>
            have hrel_t : 1 ≠ m ∧ PairwiseEvenRel (· ≠ ·) tail := by
              simpa [pairwiseEvenRel_cons_cons] using hrel.2
            have ih := caToNoAdjOneList_props n tail (by simp at hlen; omega)
              (fun z hz ↦ hpos z (by simp [hz])) hrel_t.2
            have hm_no := noAdjOneList_cons_of_not_one (fun h ↦ hrel_t.1 h.1.symm) ih.2.2
            simp only [caToNoAdjOneList, hodd, ↓reduceIte, List.mem_cons, forall_eq_or_imp,
              List.sum_cons, noAdjOneList_cons_cons]
            exact ⟨⟨by omega, by omega, le_refl 1, hpos m (by simp), ih.1⟩, by omega, by omega,
              by omega, by rintro ⟨_, hm1⟩; exact hrel_t.1 hm1.symm, hm_no⟩
        · cases rest with
          | nil =>
            simp only [caToNoAdjOneList, hodd, ↓reduceIte, List.mem_cons, forall_eq_or_imp,
              List.not_mem_nil, false_implies, implies_true, and_true, List.sum_cons, List.sum_nil,
              noAdjOneList_cons_cons, noAdjOneList_singleton]
            exact ⟨⟨by omega, by omega⟩, by omega, by omega⟩
          | cons m tail =>
            have hrel_t : 1 ≠ m ∧ PairwiseEvenRel (· ≠ ·) tail := by
              simpa [pairwiseEvenRel_cons_cons] using hrel.2
            have ih := caToNoAdjOneList_props n tail (by simp at hlen; omega)
              (fun z hz ↦ hpos z (by simp [hz])) hrel_t.2
            have hm_no := noAdjOneList_cons_of_not_one (fun h ↦ hrel_t.1 h.1.symm) ih.2.2
            simp only [caToNoAdjOneList, hodd, ↓reduceIte, List.mem_cons, forall_eq_or_imp,
              List.sum_cons, noAdjOneList_cons_cons]
            exact ⟨⟨by omega, by omega, hpos m (by simp), ih.1⟩, by omega, by omega, by omega,
              hm_no⟩
    · have ih := caToNoAdjOneList_props n t (by omega)
        (fun z hz ↦ hpos z (by simp [hz])) hrel.2
      have hhead : ¬(b = 1 ∧ (caToNoAdjOneList t).head? = some 1) := fun ⟨hb1, h1⟩ ↦
        h11 ⟨hb1, head?_eq_some_one_of_caToNoAdjOneList
          (fun z hz ↦ hpos z (by simp [hz])) hrel.2 h1⟩
      rw [caToNoAdjOneList_cons_cons_of_not h11]
      simp only [List.mem_cons, forall_eq_or_imp, List.sum_cons, noAdjOneList_cons_cons]
      exact ⟨⟨ha, hb, ih.1⟩, by omega, fun ⟨ha1, hb1⟩ ↦ hrel.1 (ha1.trans hb1.symm),
        noAdjOneList_cons_of_not_one hhead ih.2.2⟩

/-- `caToNoAdjOneList` preserves positivity on `PairwiseEvenRel (· ≠ ·)` lists. -/
theorem caToNoAdjOneList_pos {c : List ℕ} (hpos : ∀ x ∈ c, 1 ≤ x)
    (hrel : PairwiseEvenRel (· ≠ ·) c) : ∀ x ∈ caToNoAdjOneList c, 1 ≤ x :=
  (caToNoAdjOneList_props c.length c le_rfl hpos hrel).1

/-- `caToNoAdjOneList` preserves list sum on positive `PairwiseEvenRel (· ≠ ·)` lists. -/
theorem caToNoAdjOneList_sum {c : List ℕ} (hpos : ∀ x ∈ c, 1 ≤ x)
    (hrel : PairwiseEvenRel (· ≠ ·) c) : (caToNoAdjOneList c).sum = c.sum :=
  (caToNoAdjOneList_props c.length c le_rfl hpos hrel).2.1

/-- `caToNoAdjOneList` outputs satisfy `NoAdjOneList` on positive `PairwiseEvenRel (· ≠ ·)`
lists. -/
theorem noAdjOneList_caToNoAdjOneList {c : List ℕ} (hpos : ∀ x ∈ c, 1 ≤ x)
    (hrel : PairwiseEvenRel (· ≠ ·) c) : NoAdjOneList (caToNoAdjOneList c) :=
  (caToNoAdjOneList_props c.length c le_rfl hpos hrel).2.2

/-- Left inverse on valid `CA(n)` lists: `noAdjOneToCAList (caToNoAdjOneList c) = c`. -/
theorem noAdjOneToCAList_caToNoAdjOneList :
    ∀ (n : ℕ) (c : List ℕ), c.length ≤ n → (∀ x ∈ c, 1 ≤ x) → PairwiseEvenRel (· ≠ ·) c →
      noAdjOneToCAList (caToNoAdjOneList c) = c
  | _, [], _, _, _ => rfl
  | _, [_], _, _, _ => rfl
  | n + 1, a :: b :: t, hlen, hpos, hrel => by
    simp only [List.length_cons] at hlen; rw [pairwiseEvenRel_cons_cons] at hrel
    by_cases h11 : b = 1 ∧ t.head? = some 1
    · rcases h11 with ⟨rfl, ht1⟩; rcases t with _ | ⟨c, rest⟩
      · simp at ht1
      · simp only [List.head?_cons, Option.some.injEq] at ht1; subst ht1
        have ha2 : 2 ≤ a := by have := hpos a (by simp); have := hrel.1; omega
        by_cases hodd : a % 2 = 1
        · cases rest with
          | nil =>
            simp only [caToNoAdjOneList, hodd, ↓reduceIte]
            rw [noAdjOneToCAList_cons_cons_one, noAdjOneToCAList_singleton]
            simp; omega
          | cons m tail =>
            have hrel_t : 1 ≠ m ∧ PairwiseEvenRel (· ≠ ·) tail := by
              simpa [pairwiseEvenRel_cons_cons] using hrel.2
            have ih := noAdjOneToCAList_caToNoAdjOneList n tail
              (by simp only [List.length_cons] at hlen; omega)
              (fun z hz ↦ hpos z (by simp [hz])) hrel_t.2
            simp only [caToNoAdjOneList, hodd, ↓reduceIte]
            rw [noAdjOneToCAList_cons_cons_one, noAdjOneToCAList_cons_cons_ne hrel_t.1, ih]
            simp; omega
        · cases rest with
          | nil =>
            simp only [caToNoAdjOneList, hodd, ↓reduceIte]
            rw [noAdjOneToCAList_cons_cons_nil]; simp; omega
          | cons m tail =>
            have hrel_t : 1 ≠ m ∧ PairwiseEvenRel (· ≠ ·) tail := by
              simpa [pairwiseEvenRel_cons_cons] using hrel.2
            have ih := noAdjOneToCAList_caToNoAdjOneList n tail
              (by simp only [List.length_cons] at hlen; omega)
              (fun z hz ↦ hpos z (by simp [hz])) hrel_t.2
            simp only [caToNoAdjOneList, hodd, ↓reduceIte]
            rw [noAdjOneToCAList_cons_cons_ne_one hrel_t.1.symm,
              noAdjOneToCAList_cons_cons_ne hrel_t.1, ih]
            simp; omega
    · have ih := noAdjOneToCAList_caToNoAdjOneList n t (by omega)
        (fun z hz ↦ hpos z (by simp [hz])) hrel.2
      rw [caToNoAdjOneList_cons_cons_of_not h11, noAdjOneToCAList_cons_cons_ne hrel.1, ih]

private theorem head?_eq_some_one_of_noAdjOneToCAList :
    ∀ (n : ℕ) (d : List ℕ), d.length ≤ n → (∀ x ∈ d, 1 ≤ x) → NoAdjOneList d →
      (noAdjOneToCAList d).head? = some 1 → d.head? = some 1
  | _, [], _, _, _, h => by simp at h
  | _, [_], _, _, _, h => h
  | _ + 1, a :: b :: t, _, hpos, hno, h => by
    by_cases hab : a ≠ b
    · rw [noAdjOneToCAList_cons_cons_ne hab] at h; simpa using h
    · push Not at hab; subst hab
      have ha : 2 ≤ a := by rw [noAdjOneList_cons_cons] at hno; have := hpos a (by simp); omega
      rcases t with _ | ⟨x, r⟩
      · rw [noAdjOneToCAList_cons_cons_nil] at h; simp at h; omega
      · by_cases hx1 : x = 1
        · subst hx1; rw [noAdjOneToCAList_cons_cons_one] at h; simp at h; omega
        · rw [noAdjOneToCAList_cons_cons_ne_one hx1] at h; simp at h; omega

/-- Right inverse on valid `C_{\widehat{1,1}}(n)` lists:
`caToNoAdjOneList (noAdjOneToCAList d) = d`. -/
theorem caToNoAdjOneList_noAdjOneToCAList :
    ∀ (n : ℕ) (d : List ℕ), d.length ≤ n → (∀ x ∈ d, 1 ≤ x) → NoAdjOneList d →
      caToNoAdjOneList (noAdjOneToCAList d) = d
  | _, [], _, _, _ => rfl
  | _, [_], _, _, _ => rfl
  | n + 1, a :: b :: t, hlen, hpos, hno => by
    simp only [List.length_cons] at hlen
    by_cases hab : a ≠ b
    · have ht_no := noAdjOneList_cons_tail (noAdjOneList_cons_tail hno)
      have ih := caToNoAdjOneList_noAdjOneToCAList n t (by omega)
        (fun z hz ↦ hpos z (by simp [hz])) ht_no
      have hnot11 : ¬(b = 1 ∧ (noAdjOneToCAList t).head? = some 1) := by
        rintro ⟨rfl, h1⟩
        have ht1 := head?_eq_some_one_of_noAdjOneToCAList n t (by omega)
          (fun z hz ↦ hpos z (by simp [hz])) ht_no h1
        rcases t with _ | ⟨c, _⟩
        · simp at ht1
        · simp only [List.head?_cons, Option.some.injEq] at ht1; subst ht1
          rw [noAdjOneList_cons_cons] at hno
          exact (noAdjOneList_cons_cons 1 1 _).mp hno.2 |>.1 ⟨rfl, rfl⟩
      rw [noAdjOneToCAList_cons_cons_ne hab, caToNoAdjOneList_cons_cons_of_not hnot11, ih]
    · push Not at hab; subst hab; have hno_bt := noAdjOneList_cons_tail hno
      have ha : 2 ≤ a := by rw [noAdjOneList_cons_cons] at hno; have := hpos a (by simp); omega
      rcases t with _ | ⟨x, r⟩
      · have hodd : ¬(2 * a - 2) % 2 = 1 := by omega
        rw [noAdjOneToCAList_cons_cons_nil]; simp [caToNoAdjOneList, hodd]; omega
      · by_cases hx1 : x = 1
        · subst hx1; have hno_r := noAdjOneList_cons_tail hno_bt
          rcases r with _ | ⟨m, tail⟩
          · have hodd : (2 * a - 1) % 2 = 1 := by omega
            rw [noAdjOneToCAList_cons_cons_one, noAdjOneToCAList_singleton]
            simp [caToNoAdjOneList, hodd]; omega
          · have hno_m : 1 ≠ m ∧ NoAdjOneList tail := by
              have := (noAdjOneList_cons_cons 1 m tail).mp hno_r
              exact ⟨fun h ↦ this.1 ⟨rfl, h.symm⟩, noAdjOneList_cons_tail this.2⟩
            have ih := caToNoAdjOneList_noAdjOneToCAList n tail (by simp at hlen; omega)
              (fun z hz ↦ hpos z (by simp [hz])) hno_m.2
            have hodd : (2 * a - 1) % 2 = 1 := by omega
            rw [noAdjOneToCAList_cons_cons_one, noAdjOneToCAList_cons_cons_ne hno_m.1]
            simp [caToNoAdjOneList, hodd, ih]; omega
        · have ih := caToNoAdjOneList_noAdjOneToCAList n r (by simp at hlen; omega)
            (fun z hz ↦ hpos z (by simp [hz]))
            (noAdjOneList_cons_tail (noAdjOneList_cons_tail hno_bt))
          have hodd : ¬(2 * a - 2) % 2 = 1 := by omega
          rw [noAdjOneToCAList_cons_cons_ne_one hx1, noAdjOneToCAList_cons_cons_ne (Ne.symm hx1)]
          simp [caToNoAdjOneList, hodd, ih]; omega

end Papers.arxiv_2512_12354
