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

public import Papers.arxiv_2504_06466.WeakFlatInsertionGaps

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith

/-!
# Strict-Ascent Gap Insertion and Subset Compositions for Weakly Flattened Rankings

Enumerative recurrence, valid strict-ascent gap invariants, and subset-supported gap compositions
for weakly flattened Fubini rankings with runs of strict ascents (`arXiv:2504.06466`,
Section 5.1), building on the generic gap-insertion machinery in
`Papers.«arxiv-2504.06466».WeakFlatInsertionGaps` and verified under standard Lean axioms:

- **Enumerative recurrence (`wsEnumCount`)**: nested binomial sum counting insertions of each
  positive block of `a = a₁ :: bs` into distinct valid gaps and the trailing position.
- **Valid ascent gaps (`validAscentGap`, `validAscentGaps`)**: characterization of internal
  positions preserving `IsWeaklyFlattenedAscent`, gap-count preservation under insertion
  (`validAscentGaps_insertAtGaps_card`), and downward truncation
  (`isWeaklyFlattenedAscent_filter_le`).
- **Subset-supported gap compositions (`subsetComps`)**: `0/1` compositions supported on `G`
  counted by `Nat.choose G.card m` (`card_subsetComps`), and the disjoint biUnion decomposition
  `validInsertCopies_strict_eq_biUnion`.

## Main declarations

- `Papers.«arxiv-2504.06466».wsEnumCount`, `Papers.«arxiv-2504.06466».wsEnumCount_nil`,
  `Papers.«arxiv-2504.06466».wsEnumCount_cons`.
- `Papers.«arxiv-2504.06466».validAscentGap`, `Papers.«arxiv-2504.06466».validAscentGap_def`,
  `Papers.«arxiv-2504.06466».validAscentGap_iff`,
  `Papers.«arxiv-2504.06466».instDecidablePredValidAscentGap`,
  `Papers.«arxiv-2504.06466».validAscentGaps`,
  `Papers.«arxiv-2504.06466».mem_validAscentGaps_iff`,
  `Papers.«arxiv-2504.06466».validAscentGaps_replicate`,
  `Papers.«arxiv-2504.06466».validAscentGaps_cons_card`.
- `Papers.«arxiv-2504.06466».isWeaklyFlattenedAscent_filter_le`,
  `Papers.«arxiv-2504.06466».isWeaklyFlattenedAscent_insertAtGaps_iff`,
  `Papers.«arxiv-2504.06466».validAscentGaps_insertAtGaps_card`.
- `Papers.«arxiv-2504.06466».subsetComps`, `Papers.«arxiv-2504.06466».mem_subsetComps_iff`,
  `Papers.«arxiv-2504.06466».card_subsetComps`,
  `Papers.«arxiv-2504.06466».validInsertCopies_strict_eq_biUnion`.

## Source correspondence

Corresponds to `article.tex` (`arXiv:2504.06466`, Section 5.1:
gap-insertion invariants and enumerative recurrence supporting Theorem `\ref{wsenum}`).

-/

public section

namespace Papers.arxiv_2504_06466

/-! ### Nested binomial formula for weakly flattened strict-ascent rankings -/

section WeakStrictFormula

/-- Recursive enumerator for weakly flattened Fubini rankings with runs of strict ascents of
reduced content `a₁ :: bs`, parameterized by the number `t` of available insertion positions
(`t = a₁` initially, increasing by `j` trailing copies at each step). -/
def wsEnumCount : ℕ → List ℕ → ℕ
  | _, [] => 1
  | t, b :: bs =>
    ∑ j ∈ Finset.range (b + 1),
      Nat.choose (t - 1) (b - j) * wsEnumCount (t + j) bs

/-- Base value of `wsEnumCount` on the empty tail list. -/
@[simp]
theorem wsEnumCount_nil (t : ℕ) : wsEnumCount t [] = 1 := by
  unfold wsEnumCount; rfl

/-- Step recurrence for `wsEnumCount` on a nonempty tail `b :: bs`. -/
theorem wsEnumCount_cons (t b : ℕ) (bs : List ℕ) :
    wsEnumCount t (b :: bs) =
      ∑ j ∈ Finset.range (b + 1),
        Nat.choose (t - 1) (b - j) * wsEnumCount (t + j) bs := by
  conv_lhs => unfold wsEnumCount

end WeakStrictFormula

/-! ### Valid internal gaps and strict-ascent insertion -/

section StrictGapInsertion

/-- An internal index `p` (`1 ≤ p < w.length`) is a *valid ascent gap* of `w` if inserting a
single fresh strictly larger letter immediately before `w[p]` either preserves an existing strict
run boundary (`w[p] ≤ w[p - 1]`) or creates a new leading term `w[p]` bounded by all subsequent
letters. -/
def validAscentGap (w : List ℕ) (p : ℕ) : Prop :=
  if h : 1 ≤ p ∧ p < w.length then
    w[p]'(h.2) ≤ w[p - 1]'(by omega) ∨
      ∀ q : Fin w.length, p ≤ q.1 → w[p]'(h.2) ≤ w[q.1]
  else False

/-- Definitional characterization of `validAscentGap`. -/
theorem validAscentGap_def (w : List ℕ) (p : ℕ) :
    validAscentGap w p ↔
      if h : 1 ≤ p ∧ p < w.length then
        w[p]'(h.2) ≤ w[p - 1]'(by omega) ∨
          ∀ q : Fin w.length, p ≤ q.1 → w[p]'(h.2) ≤ w[q.1]
      else False := by
  unfold validAscentGap; rfl

/-- Index-bounded characterization of `validAscentGap w p`. -/
theorem validAscentGap_iff {w : List ℕ} {p : ℕ} (hp1 : 1 ≤ p) (hp2 : p < w.length) :
    validAscentGap w p ↔
      w[p] ≤ w[p - 1] ∨ ∀ q (hq : q < w.length), p ≤ q → w[p] ≤ w[q] := by
  rw [validAscentGap_def]
  split_ifs with h
  · exact ⟨fun h' ↦ h'.elim Or.inl fun hq ↦ Or.inr fun q hql hpq ↦ hq ⟨q, hql⟩ hpq,
      fun h' ↦ h'.elim Or.inl fun hq ↦ Or.inr fun q hpq ↦ hq q.1 q.2 hpq⟩
  · exact absurd ⟨hp1, hp2⟩ h

instance instDecidablePredValidAscentGap (w : List ℕ) : DecidablePred (validAscentGap w) :=
  fun p ↦ decidable_of_iff _ (validAscentGap_def w p).symm

/-- The `Finset` of valid internal gap positions `p ∈ {1, ..., w.length - 1}` of `w` for strict
ascent runs. -/
def validAscentGaps (w : List ℕ) : Finset ℕ :=
  (Finset.Ico 1 w.length).filter (validAscentGap w)

/-- Membership characterization for `validAscentGaps w`. -/
theorem mem_validAscentGaps_iff {w : List ℕ} {p : ℕ} :
    p ∈ validAscentGaps w ↔ 1 ≤ p ∧ p < w.length ∧ validAscentGap w p := by
  unfold validAscentGaps
  simp [Finset.mem_filter, Finset.mem_Ico, and_assoc]

/-- Every internal index of a constant word `List.replicate a x` is a valid ascent gap. -/
theorem validAscentGaps_replicate (a x : ℕ) :
    validAscentGaps (List.replicate a x) = Finset.Ico 1 a := by
  ext p
  simp only [mem_validAscentGaps_iff, Finset.mem_Ico, List.length_replicate]
  refine ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h2, ?_⟩⟩
  rw [validAscentGap_iff h1 (by simp [h2])]
  exact Or.inr fun q hq _ ↦ by simp

/-- Recurrence for `(validAscentGaps (x :: xs)).card` when `xs ≠ []`. -/
theorem validAscentGaps_cons_card (x : ℕ) {xs : List ℕ} (hne : xs ≠ []) :
    (validAscentGaps (x :: xs)).card =
      (validAscentGaps xs).card + if validAscentGap (x :: xs) 1 then 1 else 0 := by
  have heq : validAscentGaps (x :: xs) =
      (if validAscentGap (x :: xs) 1 then {1} else ∅) ∪
        (validAscentGaps xs).image (· + 1) := by
    ext p
    simp only [Finset.mem_union, Finset.mem_image, mem_validAscentGaps_iff, List.length_cons]
    constructor
    · rintro ⟨hp1, hp2, hgap⟩
      rcases p with _ | _ | p'
      · omega
      · left; simp [hgap]
      · right
        refine ⟨p' + 1, ⟨by omega, by omega, ?_⟩, rfl⟩
        rw [validAscentGap_iff (by omega) (by omega)] at hgap ⊢
        rcases hgap with hle | hall
        · exact Or.inl hle
        · exact Or.inr fun q hq hpq ↦ hall (q + 1) (by simp; omega) (by omega)
    · intro h
      rcases h with h1 | ⟨q, ⟨hq1, hq2, hgap⟩, rfl⟩
      · split_ifs at h1 with hg
        · simp only [Finset.mem_singleton] at h1; subst h1
          exact ⟨le_rfl, by simp [List.length_pos_iff.mpr hne], hg⟩
        · simp at h1
      · refine ⟨by omega, by omega, ?_⟩
        rcases q with _ | q'
        · omega
        · rw [validAscentGap_iff hq1 hq2] at hgap
          rw [validAscentGap_iff (by omega) (by simp; omega)]
          rcases hgap with hle | hall
          · exact Or.inl hle
          · refine Or.inr fun r hr hqr ↦ ?_
            rcases r with _ | r'
            · omega
            · exact hall r' (by simp at hr; omega) (by omega)
  rw [heq, Finset.card_union_of_disjoint,
    Finset.card_image_of_injective _ (fun _ _ h ↦ by omega)]
  · split_ifs <;> simp [add_comm]
  · rw [Finset.disjoint_left]
    intro p hp1 hp2
    rw [Finset.mem_image] at hp2
    obtain ⟨q, hq, rfl⟩ := hp2
    rw [mem_validAscentGaps_iff] at hq
    split_ifs at hp1
    · simp only [Finset.mem_singleton] at hp1; omega
    · simp at hp1

private theorem isWeaklyFlattenedAscent_iff_indices (w : List ℕ) :
    IsWeaklyFlattenedAscent w ↔
      ∀ i j : Fin w.length, i < j →
        (i.1 = 0 ∨ ∀ h : 0 < i.1, w[i.1] ≤ w[i.1 - 1]'(by omega)) →
        (j.1 = 0 ∨ ∀ h : 0 < j.1, w[j.1] ≤ w[j.1 - 1]'(by omega)) →
          w[i.1] ≤ w[j.1] := by
  rw [isWeaklyFlattenedAscent_iff, ascentLeadingTerms_def,
    leadingTermsByRel_eq_map_filter, pairwise_map_filter_finRange]
  simp only [decide_eq_true_eq, not_lt]

private theorem pairwise_le_segment_of_no_strict_break {w : List ℕ} {r j : ℕ} (hrj : r ≤ j)
    (hj : j < w.length)
    (hno : ∀ s, r < s → (_ : s ≤ j) → ¬ (w[s]'(by omega) ≤ w[s - 1]'(by omega))) :
    w[r]'(by omega) ≤ w[j]'hj := by
  induction j with
  | zero => rcases Nat.eq_zero_of_le_zero hrj with rfl; exact le_rfl
  | succ k ih =>
    rcases eq_or_lt_of_le hrj with rfl | hlt
    · exact le_rfl
    · have h1 := ih (by omega) (by omega) fun s hs1 hs2 ↦ hno s hs1 (by omega)
      have h2 := hno (k + 1) (by omega) le_rfl
      simp only [Nat.add_sub_cancel] at h2
      omega

private theorem le_of_max_start_strict {w : List ℕ} {a b : ℕ} (hab : a ≤ b) (hb : b < w.length)
    (P : ℕ → Prop) (haP : P a)
    (hwr : ∀ r, a ≤ r → (_ : r ≤ b) → P r → w[a]'(by omega) ≤ w[r]'(by omega))
    (hins : ∀ s, a < s → (_ : s ≤ b) → (_ : 0 < s) →
      w[s]'(by omega) ≤ w[s - 1]'(by omega) → P s) :
    w[a]'(by omega) ≤ w[b]'hb := by
  classical
  let S := (Finset.Icc a b).filter P
  have haS : a ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, hab⟩, haP⟩
  let r := S.max' ⟨a, haS⟩
  have hrS := Finset.mem_filter.mp (Finset.max'_mem S ⟨a, haS⟩)
  obtain ⟨har, hrb⟩ := Finset.mem_Icc.mp hrS.1
  have hno : ∀ s, r < s → (_ : s ≤ b) → ¬ (w[s]'(by omega) ≤ w[s - 1]'(by omega)) := by
    intro s hrs hsb hbrk
    have hsS : s ∈ S := Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨by omega, hsb⟩, hins s (by omega) hsb (by omega) hbrk⟩
    have := Finset.le_max' S s hsS; omega
  exact le_trans (hwr r har hrb hrS.2) (pairwise_le_segment_of_no_strict_break hrb hb hno)

private theorem not_isWeaklyFlattenedAscent_of_replicate_ge_two {w : List ℕ} {M : ℕ}
    (hw : ∀ x ∈ w, x < M) {cs : List ℕ} (hlen : cs.length = w.length + 1)
    (_hc0 : cs[0]'(by omega) = 0) {p : ℕ} (hp1 : 1 ≤ p) (hp2 : p < w.length)
    (hcp : 2 ≤ cs[p]'(by omega)) :
    ¬ IsWeaklyFlattenedAscent (insertAtGaps w M cs) := by
  intro hflat
  rw [isWeaklyFlattenedAscent_iff_indices] at hflat
  have hex_sub : ∀ (u : List ℕ) (ds : List ℕ) (_hds : ds.length = u.length + 1)
      (q : ℕ), 1 ≤ q → (hq2 : q < u.length) → (_hdq : 2 ≤ ds[q]'(by omega)) →
      ∃ a b : List ℕ, insertAtGaps u M ds = a ++ M :: M :: u[q] :: b := by
    intro u
    induction u with
    | nil => intro _ _ q _ hq; simp at hq
    | cons x xs ih =>
      intro ds hds q hq1 hq2 hdq
      rcases ds with _ | ⟨c, ds'⟩
      · simp at hds
      · simp only [List.length_cons, Nat.add_right_cancel_iff] at hds
        cases q with
        | zero => omega
        | succ q' =>
          cases q' with
          | zero =>
            cases xs with
            | nil => simp at hq2
            | cons y ys =>
              rcases ds' with _ | ⟨c₁, ds''⟩
              · simp at hds
              · simp only [List.getElem_cons_succ, List.getElem_cons_zero] at hdq
                obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hdq
                rw [insertAtGaps_cons, insertAtGaps_cons]
                refine ⟨List.replicate c M ++ x :: List.replicate k M,
                  insertAtGaps ys M ds'', ?_⟩
                rw [List.replicate_add]
                simp [List.append_assoc]
          | succ q'' =>
            have hq_xs : 1 ≤ q'' + 1 ∧ q'' + 1 < xs.length := by simp at hq2; omega
            obtain ⟨a, b, hab⟩ := ih ds' hds (q'' + 1) hq_xs.1 hq_xs.2 (by simpa using hdq)
            rw [insertAtGaps_cons, hab]
            exact ⟨List.replicate c M ++ x :: a, b, by simp [List.append_assoc]⟩
  obtain ⟨a, b, heq⟩ := hex_sub w cs hlen p hp1 hp2 hcp
  have hlen_ins : (insertAtGaps w M cs).length = a.length + 3 + b.length := by
    have := congrArg List.length heq
    simp only [List.length_append, List.length_cons] at this
    omega
  have hlt1 : a.length + 1 < (insertAtGaps w M cs).length := by omega
  have hlt2 : a.length + 2 < (insertAtGaps w M cs).length := by omega
  have hget0 : (insertAtGaps w M cs)[a.length]'(by omega) = M := by
    have hq := congrArg (fun l : List ℕ ↦ l[a.length]?) heq
    rw [List.getElem?_eq_getElem (by omega),
      List.getElem?_eq_getElem (by simp), List.getElem_append_right (by simp)] at hq
    simpa using hq
  have hget1 : (insertAtGaps w M cs)[a.length + 1]'hlt1 = M := by
    have hq := congrArg (fun l : List ℕ ↦ l[a.length + 1]?) heq
    rw [List.getElem?_eq_getElem hlt1,
      List.getElem?_eq_getElem (by simp), List.getElem_append_right (by simp)] at hq
    simpa using hq
  have hget2 : (insertAtGaps w M cs)[a.length + 2]'hlt2 = w[p] := by
    have hq := congrArg (fun l : List ℕ ↦ l[a.length + 2]?) heq
    rw [List.getElem?_eq_getElem hlt2,
      List.getElem?_eq_getElem (by simp), List.getElem_append_right (by simp)] at hq
    simpa using hq
  have hle := hflat ⟨a.length + 1, hlt1⟩ ⟨a.length + 2, hlt2⟩ (by simp [Fin.lt_def])
    (Or.inr fun _ ↦ by simp [hget0, hget1])
    (Or.inr fun _ ↦ by
      change (insertAtGaps w M cs)[a.length + 2]'hlt2 ≤
        (insertAtGaps w M cs)[a.length + 1]'hlt1
      rw [hget2, hget1]
      exact le_of_lt (hw _ (List.getElem_mem hp2)))
  rw [hget1, hget2] at hle
  have := hw _ (List.getElem_mem hp2)
  omega

private theorem not_isWeaklyFlattenedAscent_of_head_pos {w : List ℕ} (hwne : w ≠ []) {M : ℕ}
    (hw : ∀ x ∈ w, x < M) {cs : List ℕ} (hlen : cs.length = w.length + 1)
    (hc0 : 0 < cs[0]'(by omega)) :
    ¬ IsWeaklyFlattenedAscent (insertAtGaps w M cs) := by
  intro hflat
  rw [isWeaklyFlattenedAscent_iff_indices] at hflat
  obtain ⟨x₀, xs₀, rfl⟩ := List.exists_cons_of_ne_nil hwne
  rcases cs with _ | ⟨c₀, cs'⟩
  · simp at hlen
  · simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
    simp only [List.getElem_cons_zero] at hc0
    rw [insertAtGaps_cons] at hflat
    have hx₀M : x₀ < M := hw x₀ (List.mem_cons_self ..)
    have hlt0 : 0 < (List.replicate c₀ M ++ x₀ :: insertAtGaps xs₀ M cs').length := by simp
    have hlt1 : c₀ < (List.replicate c₀ M ++ x₀ :: insertAtGaps xs₀ M cs').length := by simp
    have hget0 : (List.replicate c₀ M ++ x₀ :: insertAtGaps xs₀ M cs')[0]'hlt0 = M := by
      rw [List.getElem_append_left (by simp; omega), List.getElem_replicate]
    have hget_prev :
        (List.replicate c₀ M ++ x₀ :: insertAtGaps xs₀ M cs')[c₀ - 1]'(by omega) = M := by
      rw [List.getElem_append_left (by simp; omega), List.getElem_replicate]
    have hget1 : (List.replicate c₀ M ++ x₀ :: insertAtGaps xs₀ M cs')[c₀]'hlt1 = x₀ := by
      rw [List.getElem_append_right (by simp)]; simp
    have hle := hflat ⟨0, hlt0⟩ ⟨c₀, hlt1⟩ (by simpa [Fin.lt_def] using hc0) (Or.inl rfl)
      (Or.inr fun _ ↦ by rw [hget1, hget_prev]; exact le_of_lt hx₀M)
    rw [hget0, hget1] at hle
    omega

private theorem leadingTerms_lt_replicate (M m : ℕ) :
    leadingTermsByRel (· < ·) (List.replicate m M) = List.replicate m M := by
  induction m with
  | zero => simp
  | succ k ih =>
    cases k with
    | zero => simp
    | succ k' =>
      rw [List.replicate_succ, List.replicate_succ, leadingTermsByRel_cons_cons,
        ite_eq_right_iff.mpr (fun h ↦ absurd h (lt_irrefl M))]
      simpa [List.replicate_succ] using ih

private def expectedStrictBase : List ℕ → List ℕ → List ℕ
  | [], _ => []
  | [x], _ => [x]
  | x :: y :: xs, c₁ :: cs =>
    if 0 < c₁ then x :: expectedStrictBase (y :: xs) cs
    else if x < y then x :: (expectedStrictBase (y :: xs) cs).tail
    else x :: expectedStrictBase (y :: xs) cs
  | _ :: _ :: _, [] => []

private theorem expectedStrictBase_ne_nil {w cs' : List ℕ} (hwne : w ≠ [])
    (hlen : cs'.length = w.length) :
    expectedStrictBase w cs' ≠ [] := by
  cases w with
  | nil => exact absurd rfl hwne
  | cons x xs =>
    cases xs with
    | nil => simp [expectedStrictBase]
    | cons y ys =>
      cases cs' with
      | nil => simp at hlen
      | cons c₁ cs'' => dsimp [expectedStrictBase]; split_ifs <;> simp

private theorem leadingTerms_insertAtGaps_strict {w : List ℕ} (hwne : w ≠ []) {M : ℕ}
    (hw : ∀ x ∈ w, x < M) {cs' : List ℕ} (hlen : cs'.length = w.length)
    (hc_le : ∀ p, (hp : p < w.length - 1) → cs'[p]'(by omega) ≤ 1) :
    leadingTermsByRel (· < ·) (insertAtGaps w M (0 :: cs')) =
      expectedStrictBase w cs' ++ List.replicate (cs'[w.length - 1]'(by
        have := List.length_pos_iff.mpr hwne; omega) - 1) M := by
  induction w generalizing cs' with
  | nil => exact absurd rfl hwne
  | cons x xs ih =>
    cases xs with
    | nil =>
      rcases List.length_eq_one_iff.mp hlen with ⟨j, rfl⟩
      rw [insertAtGaps_cons, List.replicate_zero, List.nil_append, insertAtGaps_nil]
      simp only [List.length_singleton, Nat.sub_self, List.getElem_cons_zero]
      dsimp only [expectedStrictBase]
      have hxM : x < M := hw x (List.mem_cons_self ..)
      cases j with
      | zero => simp
      | succ j =>
        change leadingTermsByRel (· < ·) (x :: (M :: List.replicate j M)) =
          x :: List.replicate j M
        have hrep : leadingTermsByRel (· < ·) (M :: List.replicate j M) =
            List.replicate (j + 1) M := by
          simpa [List.replicate_succ] using leadingTerms_lt_replicate M (j + 1)
        rw [leadingTermsByRel_cons_cons, ite_eq_left_iff.mpr (fun h ↦ absurd hxM h), hrep]
        simp
    | cons y ys =>
      rcases cs' with _ | ⟨c₁, cs''⟩
      · simp at hlen
      · simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
        have hlen'' : cs''.length = (y :: ys).length := by simp [hlen]
        have hc1_le : c₁ ≤ 1 := hc_le 0 (by simp)
        have ih' := ih (by simp) (fun z hz ↦ hw z (List.mem_cons_of_mem _ hz)) hlen''
          (fun p hp ↦ by simpa using hc_le (p + 1) (by simp at hp ⊢; omega))
        rw [insertAtGaps_cons, List.replicate_zero, List.nil_append] at ih'
        rw [insertAtGaps_cons, List.replicate_zero, List.nil_append, insertAtGaps_cons]
        have hlast_eq : (c₁ :: cs'')[((x :: y :: ys).length - 1)]'(by simp [hlen]) =
            cs''[(y :: ys).length - 1]'(by rw [hlen'']; simp) := by
          simp
        rw [hlast_eq]
        dsimp only [expectedStrictBase]
        cases c₁ with
        | zero =>
          rw [List.replicate_zero, List.nil_append, leadingTermsByRel_cons_cons, ih']
          simp only [lt_self_iff_false, ↓reduceIte]
          have hne_base : expectedStrictBase (y :: ys) cs'' ≠ [] :=
            expectedStrictBase_ne_nil (by simp) hlen''
          split_ifs with hxy
          · rw [List.tail_append_of_ne_nil hne_base]; rfl
          · rfl
        | succ k =>
          have hk0 : k = 0 := by omega
          subst hk0
          rw [List.replicate_one, List.singleton_append]
          have hxM : x < M := hw x (List.mem_cons_self ..)
          have hyM : y < M := hw y (List.mem_cons_of_mem _ (List.mem_cons_self ..))
          change leadingTermsByRel (· < ·) (x :: M :: y :: insertAtGaps ys M cs'') = _
          rw [leadingTermsByRel_cons_cons, ite_eq_left_iff.mpr (fun h ↦ absurd hxM h),
            leadingTermsByRel_cons_cons, ite_eq_right_iff.mpr (fun h ↦ by omega), List.tail_cons]
          have ih'' : leadingTermsByRel (· < ·) (y :: insertAtGaps ys M cs'') =
              expectedStrictBase (y :: ys) cs'' ++
                List.replicate (cs''[(y :: ys).length - 1]'(by rw [hlen'']; simp) - 1) M := ih'
          rw [ih'']
          rfl

private theorem map_filter_finRange_cons {α : Type*} (x : α) (xs : List α)
    (p : Fin (x :: xs).length → Bool) :
    ((List.finRange (x :: xs).length).filter p).map (fun i ↦ (x :: xs)[i.1]) =
      (if p 0 then [x] else []) ++
        ((List.finRange xs.length).filter (fun i ↦ p i.succ)).map (fun i ↦ xs[i.1]) := by
  change ((List.finRange (xs.length + 1)).filter p).map (fun i ↦ (x :: xs)[i.1]) = _
  rw [List.finRange_succ, List.filter_cons]
  split_ifs <;> simp [List.filter_map, Function.comp_def, List.map_map]

private theorem expectedStrictBase_eq_map_filter (w cs' : List ℕ) (hlen : cs'.length = w.length) :
    expectedStrictBase w cs' =
      ((List.finRange w.length).filter fun i : Fin w.length ↦
        decide (i.1 = 0 ∨ ∀ h : 0 < i.1,
          w[i.1] ≤ w[i.1 - 1]'(by omega) ∨ 0 < cs'[i.1 - 1]'(by omega))).map
        fun i ↦ w[i.1] := by
  induction w generalizing cs' with
  | nil => simp [expectedStrictBase]
  | cons x xs ih =>
    cases xs with
    | nil =>
      rcases List.length_eq_one_iff.mp hlen with ⟨j, rfl⟩
      simp [expectedStrictBase]
    | cons y ys =>
      rcases cs' with _ | ⟨c₁, cs''⟩
      · simp at hlen
      · simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
        have ih' := ih cs'' hlen
        conv_rhs => rw [map_filter_finRange_cons, map_filter_finRange_cons]
        conv_lhs => dsimp only [expectedStrictBase]; rw [ih', map_filter_finRange_cons]
        simp only [Fin.val_zero, true_or, decide_true, ↓reduceIte, List.singleton_append,
          Fin.val_succ, Nat.add_eq_zero_iff, one_ne_zero, and_false, Nat.add_sub_cancel,
          false_or, Nat.succ_pos, true_implies, List.getElem_cons_succ, List.getElem_cons_zero]
        by_cases hc₁ : 0 < c₁ <;> by_cases hxy : x < y
        · simp [hc₁]
        · simp [hc₁]
        · simp [hc₁, show ¬ (y ≤ x) by omega]
        · simp [hc₁, show y ≤ x by omega]

/-- Characterization of when inserting `cs` copies of `M > max w` into a nonempty word `w`
preserves `IsWeaklyFlattenedAscent`. -/
theorem isWeaklyFlattenedAscent_insertAtGaps_iff {w : List ℕ} (hwne : w ≠ [])
    {M : ℕ} (hw : ∀ x ∈ w, x < M) {cs : List ℕ} (hlen : cs.length = w.length + 1) :
    IsWeaklyFlattenedAscent (insertAtGaps w M cs) ↔
      IsWeaklyFlattenedAscent w ∧ cs[0]'(by omega) = 0 ∧
        (∀ p, 1 ≤ p → (_ : p < w.length) → cs[p]'(by omega) ≤ 1) ∧
        (∀ p, 1 ≤ p → (_ : p < w.length) → 0 < cs[p]'(by omega) → validAscentGap w p) := by
  rcases cs with _ | ⟨c₀, cs'⟩
  · simp at hlen
  · have hlen' : cs'.length = w.length := by simpa using hlen
    by_cases hc₀ : c₀ = 0
    · subst hc₀
      simp only [List.getElem_cons_zero, true_and]
      by_cases hle1 : ∀ p, 1 ≤ p → (_ : p < w.length) → (0 :: cs')[p]'(by omega) ≤ 1
      · have hle1' : ∀ p, (hp : p < w.length - 1) → cs'[p]'(by omega) ≤ 1 := fun p hp ↦ by
          simpa using hle1 (p + 1) (by omega) (by omega)
        have hlt := leadingTerms_insertAtGaps_strict hwne hw hlen' hle1'
        have hbase_mem : ∀ z ∈ expectedStrictBase w cs', z < M := by
          intro z hz
          rw [expectedStrictBase_eq_map_filter w cs' hlen', List.mem_map] at hz
          obtain ⟨i, _, rfl⟩ := hz
          exact hw _ (List.getElem_mem i.2)
        have hpw_app : (expectedStrictBase w cs' ++ List.replicate
            (cs'[w.length - 1]'(by have := List.length_pos_iff.mpr hwne; omega) - 1) M).Pairwise
            (· ≤ ·) ↔ (expectedStrictBase w cs').Pairwise (· ≤ ·) := by
          rw [List.pairwise_append]
          refine ⟨fun h ↦ h.1, fun h ↦ ⟨h, List.pairwise_replicate.mpr (Or.inr le_rfl),
            fun z hz y hy ↦ ?_⟩⟩
          rw [(List.mem_replicate.mp hy).2]
          exact le_of_lt (hbase_mem z hz)
        rw [isWeaklyFlattenedAscent_iff, ascentLeadingTerms_def, hlt, hpw_app,
          expectedStrictBase_eq_map_filter w cs' hlen', pairwise_map_filter_finRange,
          isWeaklyFlattenedAscent_iff_indices]
        simp only [decide_eq_true_eq]
        constructor
        · intro h
          refine ⟨fun i j hij hi hj ↦ h i j hij
              (hi.elim Or.inl fun h1 ↦ Or.inr fun hh ↦ Or.inl (h1 hh))
              (hj.elim Or.inl fun h1 ↦ Or.inr fun hh ↦ Or.inl (h1 hh)), hle1, ?_⟩
          intro p hp1 hp2 hcpos
          rw [validAscentGap_iff hp1 hp2]
          right
          intro q hq hpq
          have hget_cons : ∀ k, 1 ≤ k → (hk : k < (0 :: cs').length) →
              (0 :: cs')[k]'hk = cs'[k - 1]'(by simp at hk; omega) := fun k hk _ ↦ by
            cases k with | zero => omega | succ _ => rfl
          refine le_of_max_start_strict hpq hq
            (fun s ↦ ∃ hs : s < w.length, s = p ∨ ∃ _ : 0 < s, w[s]'hs ≤ w[s - 1]'(by omega))
            ⟨hp2, Or.inl rfl⟩
            (fun r hpr hrq hrP ↦ ?_)
            (fun s hps hsq hs0 hbrk ↦ ⟨by omega, Or.inr ⟨hs0, hbrk⟩⟩)
          obtain ⟨hr_lt, hrP'⟩ := hrP
          rcases eq_or_lt_of_le hpr with rfl | hpr_lt
          · exact le_rfl
          · have hcpos' : 0 < cs'[p - 1]'(by omega) := by
              simpa only [hget_cons p hp1 (by omega)] using hcpos
            exact h ⟨p, hp2⟩ ⟨r, hr_lt⟩ hpr_lt (Or.inr fun _ ↦ Or.inr hcpos')
              (Or.inr fun _ ↦ Or.inl
                (hrP'.elim (fun heq ↦ absurd heq (ne_of_gt hpr_lt)) (fun ⟨_, hle⟩ ↦ hle)))
        · rintro ⟨hw_flat, _, hgaps⟩ i j hij hi _
          have hget_cons : ∀ k, 1 ≤ k → (hk : k < (0 :: cs').length) →
              (0 :: cs')[k]'hk = cs'[k - 1]'(by simp at hk; omega) := fun k hk _ ↦ by
            cases k with | zero => omega | succ _ => rfl
          have hstart_le : ∀ a : Fin w.length,
              (a.1 = 0 ∨ ∀ h : 0 < a.1, w[a.1] ≤ w[a.1 - 1]'(by omega)) →
              a ≤ j → w[a.1] ≤ w[j.1] := by
            intro a ha haj
            refine le_of_max_start_strict (Fin.le_def.mp haj) j.2
              (fun s ↦ ∃ hs : s < w.length, s = 0 ∨ ∃ _ : 0 < s, w[s]'hs ≤ w[s - 1]'(by omega))
              ⟨a.2, by
                by_cases ha0 : a.1 = 0
                · exact Or.inl ha0
                · exact Or.inr ⟨Nat.pos_of_ne_zero ha0,
                    (ha.resolve_left ha0) (Nat.pos_of_ne_zero ha0)⟩⟩
              (fun r har hrj hrP ↦ ?_)
              (fun s has hsj hs0 hbrk ↦ ⟨by omega, Or.inr ⟨hs0, hbrk⟩⟩)
            obtain ⟨hr_lt, hrP'⟩ := hrP
            rcases eq_or_lt_of_le har with heq | har_lt
            · simp [heq]
            · exact hw_flat a ⟨r, hr_lt⟩ har_lt ha
                (hrP'.elim Or.inl fun ⟨_, h⟩ ↦ Or.inr fun _ ↦ h)
          by_cases hi0 : i.1 = 0
          · exact hstart_le i (Or.inl hi0) (le_of_lt hij)
          · have hi_pos : 0 < i.1 := Nat.pos_of_ne_zero hi0
            rcases (hi.resolve_left hi0) hi_pos with hbrk | hcpos
            · exact hstart_le i (Or.inr fun _ ↦ hbrk) (le_of_lt hij)
            · have hcpos' : 0 < (0 :: cs')[i.1]'(by omega) := by
                rw [hget_cons i.1 hi_pos (by omega)]; exact hcpos
              have hgp := hgaps i.1 hi_pos i.2 hcpos'
              rw [validAscentGap_iff hi_pos i.2] at hgp
              rcases hgp with hbrk | hall
              · exact hstart_le i (Or.inr fun _ ↦ hbrk) (le_of_lt hij)
              · exact hall j.1 j.2 (le_of_lt hij)
      · push Not at hle1
        obtain ⟨p, hp1, hp2, hcp⟩ := hle1
        constructor
        · intro hflat
          exact absurd hflat (not_isWeaklyFlattenedAscent_of_replicate_ge_two hw
            (by simpa using hlen) rfl hp1 hp2 hcp)
        · rintro ⟨_, hbad, _⟩
          have := hbad p hp1 hp2
          omega
    · constructor
      · intro hflat
        exact absurd hflat (not_isWeaklyFlattenedAscent_of_head_pos hwne hw
          (by simpa using hlen) (by simp [Nat.pos_of_ne_zero hc₀]))
      · rintro ⟨_, hc₀_eq, _⟩
        simp only [List.getElem_cons_zero] at hc₀_eq
        exact absurd hc₀_eq hc₀

/-- Valid gap-insertion adds exactly `cs[w.length]` new valid ascent gaps (the trailing copies
of `M`). -/
theorem validAscentGaps_insertAtGaps_card {w : List ℕ} (hwne : w ≠ []) {M : ℕ}
    (hw : ∀ x ∈ w, x < M) {cs : List ℕ} (hlen : cs.length = w.length + 1)
    (hc0 : cs[0]'(by omega) = 0)
    (hcle : ∀ p, 1 ≤ p → (_ : p < w.length) → cs[p]'(by omega) ≤ 1)
    (hgaps : ∀ p, 1 ≤ p → (_ : p < w.length) → 0 < cs[p]'(by omega) → validAscentGap w p) :
    (validAscentGaps (insertAtGaps w M cs)).card =
      (validAscentGaps w).card + cs[w.length]'(by omega) := by
  induction w generalizing cs with
  | nil => exact absurd rfl hwne
  | cons x xs ih =>
    rcases cs with _ | ⟨c₀, cs'⟩
    · simp at hlen
    · simp only [List.getElem_cons_zero] at hc0
      subst hc0
      cases xs with
      | nil =>
        rcases List.length_eq_one_iff.mp (by simpa using hlen : cs'.length = 1) with ⟨j, rfl⟩
        rw [insertAtGaps_cons, List.replicate_zero, List.nil_append, insertAtGaps_nil]
        have hw0 : validAscentGaps [x] = ∅ := by
          ext p; simp [mem_validAscentGaps_iff]; omega
        have hw1 : validAscentGaps (x :: List.replicate j M) = Finset.Ico 1 (1 + j) := by
          ext p
          simp only [mem_validAscentGaps_iff, Finset.mem_Ico, List.length_cons,
            List.length_replicate, Nat.add_comm j 1]
          refine ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h2, ?_⟩⟩
          rw [validAscentGap_iff h1 (by simp [List.length_replicate]; omega)]
          right
          intro q hq hpq
          cases p with
          | zero => omega
          | succ p' =>
            cases q with
            | zero => omega
            | succ q' => simp
        rw [hw0, hw1]; simp
      | cons y ys =>
        rcases cs' with _ | ⟨c₁, cs''⟩
        · simp at hlen
        · simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
          let u := insertAtGaps (y :: ys) M (0 :: cs'')
          have hu_eq : u = y :: insertAtGaps ys M cs'' := by
            dsimp [u]; rw [insertAtGaps_cons, List.replicate_zero, List.nil_append]
          have hu_ne : u ≠ [] := by simp [hu_eq]
          have hu_head : u[0]'(List.length_pos_iff.mpr hu_ne) = y := by simp [hu_eq]
          have hu_perm : u.Perm ((y :: ys) ++ List.replicate (0 :: cs'').sum M) :=
            perm_insertAtGaps (by simp [hlen])
          have hyM : y < M := hw y (List.mem_cons_of_mem _ (List.mem_cons_self ..))
          have hxs : ∀ z ∈ y :: ys, z < M := fun z hz ↦ hw z (List.mem_cons_of_mem _ hz)
          have ih' := ih (cs := 0 :: cs'') (by simp) hxs (by simp [hlen]) rfl
            (fun p hp1 hp2 ↦ by
              rcases p with _ | p'
              · omega
              · simp only [List.length_cons] at hp2
                have h := hcle (p' + 2) (by omega) (by simp; omega)
                simp only [List.getElem_cons_succ] at h ⊢; exact h)
            (fun p hp1 hp2 hc ↦ by
              rcases p with _ | p'
              · omega
              · simp only [List.length_cons] at hp2
                have hg := hgaps (p' + 2) (by omega) (by simp; omega) (by simpa using hc)
                rw [validAscentGap_iff (by omega) (by simp; omega)] at hg
                rw [validAscentGap_iff hp1 (by simp; omega)]
                rcases hg with hle | hall
                · exact Or.inl (by simpa using hle)
                · refine Or.inr fun q hq hpq ↦ ?_
                  simp only [List.length_cons] at hq
                  have hhall := hall (q + 1) (by simp; omega) (by omega)
                  simp only [List.getElem_cons_succ] at hhall; exact hhall)
          have h1_iff :
              validAscentGap (x :: u) 1 ↔ validAscentGap (x :: y :: ys) 1 := by
            rw [validAscentGap_iff le_rfl (by simp [hu_eq]), validAscentGap_iff le_rfl (by simp)]
            simp only [Nat.sub_self, List.getElem_cons_zero, List.getElem_cons_succ, hu_head]
            constructor <;> rintro (hle | hall)
            · exact Or.inl hle
            · right; intro q hq hpq
              rcases q with _ | q'
              · omega
              · simp only [List.length_cons] at hq
                have hq' : q' < (y :: ys).length := by simp; omega
                have hmem : (y :: ys)[q']'hq' ∈ u := hu_perm.mem_iff.mpr
                  (List.mem_append_left _ (List.getElem_mem hq'))
                obtain ⟨k, hk, heq⟩ := List.mem_iff_getElem.mp hmem
                have hhall := hall (k + 1) (by simp; omega) (by omega)
                simp only [List.getElem_cons_succ] at hhall
                simpa [heq, hu_head] using hhall
            · exact Or.inl hle
            · right; intro q hq hpq
              rcases q with _ | q'
              · omega
              · simp only [List.length_cons] at hq
                have hq'' : q' < u.length := by omega
                rcases List.mem_append.mp (hu_perm.mem_iff.mp (List.getElem_mem hq'')) with
                  h1 | h2
                · obtain ⟨k, hk, heq⟩ := List.mem_iff_getElem.mp h1
                  simp only [List.length_cons] at hk
                  have hhall := hall (k + 1) (by simp; omega) (by omega)
                  simp only [List.getElem_cons_succ] at hhall
                  simpa [heq, hu_head] using hhall
                · rw [List.mem_replicate] at h2
                  simpa [hu_head, h2.2] using le_of_lt hyM
          have hgoal : insertAtGaps (x :: y :: ys) M (0 :: c₁ :: cs'') =
              x :: (List.replicate c₁ M ++ u) := by
            rw [insertAtGaps_cons, List.replicate_zero, List.nil_append, insertAtGaps_cons,
              ← hu_eq]
          have hlast_eq : (0 :: c₁ :: cs'')[(x :: y :: ys).length]'(by simp [hlen]) =
              (0 :: cs'')[(y :: ys).length]'(by simp [hlen]) := by
            simp [List.getElem_cons_succ]
          rw [hgoal, validAscentGaps_cons_card x (by simp [hu_ne]), hlast_eq]
          cases c₁ with
          | zero =>
            rw [List.replicate_zero, List.nil_append, ih', validAscentGaps_cons_card x (by simp)]
            simp only [h1_iff]; omega
          | succ k =>
            have hc1_le : k + 1 ≤ 1 := by simpa using hcle 1 le_rfl (by simp)
            have hk0 : k = 0 := by omega
            subst hk0
            rw [List.replicate_one, List.singleton_append]
            have hnot1 : ¬ validAscentGap (x :: M :: u) 1 := by
              rw [validAscentGap_iff le_rfl (by simp)]
              push Not
              refine ⟨hw x (List.mem_cons_self ..), 2, by simp [hu_eq], by omega, ?_⟩
              simpa [hu_head] using hyM
            have hyes1 : validAscentGap (M :: u) 1 := by
              rw [validAscentGap_iff le_rfl (by simp [hu_eq])]
              left; simpa [hu_head] using le_of_lt hyM
            have hgap1 : validAscentGap (x :: y :: ys) 1 := hgaps 1 le_rfl (by simp) (by simp)
            rw [validAscentGaps_cons_card x (by simp), validAscentGaps_cons_card M hu_ne,
              ite_eq_right_iff.mpr (fun h ↦ absurd h hnot1),
              ite_eq_left_iff.mpr (fun h ↦ absurd hyes1 h),
              ite_eq_left_iff.mpr (fun h ↦ absurd hgap1 h), ih']
            omega

end StrictGapInsertion

/-! ### Subset-supported gap compositions and downward truncation -/

section SubsetCompositions

/-- The `Finset` of `0/1` compositions of `m` of length `L` supported on `G`. -/
def subsetComps (L : ℕ) (G : Finset ℕ) (m : ℕ) : Finset (List ℕ) :=
  (G.powersetCard m).image fun S ↦ List.ofFn fun p : Fin L ↦ if p.1 ∈ S then 1 else 0

/-- Membership characterization for `subsetComps L G m` when `G ⊆ Finset.range L`. -/
theorem mem_subsetComps_iff {L : ℕ} {G : Finset ℕ} (hG : G ⊆ Finset.range L)
    {m : ℕ} {cs : List ℕ} :
    cs ∈ subsetComps L G m ↔
      cs.length = L ∧ cs.sum = m ∧
        (∀ p : ℕ, (hp : p < cs.length) → cs[p] ≤ 1) ∧
        (∀ p : ℕ, (hp : p < cs.length) → 0 < cs[p] → p ∈ G) := by
  unfold subsetComps
  rw [Finset.mem_image]
  constructor
  · rintro ⟨S, hS, rfl⟩
    rw [Finset.mem_powersetCard] at hS
    have hsum : (List.ofFn fun p : Fin L ↦ if p.1 ∈ S then 1 else 0).sum = m := by
      rw [List.sum_ofFn]
      have hsub_rng : S ⊆ Finset.range L := hS.1.trans hG
      have hsum_eq : ∑ p : Fin L, (if p.1 ∈ S then 1 else 0) =
          ∑ p ∈ Finset.range L, if p ∈ S then 1 else 0 := by
        rw [← Fin.sum_univ_eq_sum_range (fun p ↦ if p ∈ S then 1 else 0)]
      rw [hsum_eq, ← Finset.sum_filter]
      have hfilt : (Finset.range L).filter (· ∈ S) = S := by
        ext p; simp only [Finset.mem_filter, Finset.mem_range]
        exact ⟨fun h ↦ h.2, fun h ↦ ⟨Finset.mem_range.mp (hsub_rng h), h⟩⟩
      rw [hfilt, Finset.sum_const, smul_eq_mul, mul_one, hS.2]
    refine ⟨List.length_ofFn, hsum, fun p hp ↦ ?_, fun p hp hpos ↦ ?_⟩
    · rw [List.length_ofFn] at hp
      simp only [List.getElem_ofFn]
      split_ifs <;> omega
    · rw [List.length_ofFn] at hp
      simp only [List.getElem_ofFn] at hpos
      split_ifs at hpos with hpS
      · exact hS.1 hpS
      · omega
  · rintro ⟨hlen, hsum, hle1, hmemG⟩
    let S := (Finset.range L).filter fun p ↦ 0 < cs[p]?.getD 0
    have hSG : S ⊆ G := by
      intro p hp
      simp only [S, Finset.mem_filter, Finset.mem_range] at hp
      have hp' : p < cs.length := by omega
      rw [List.getElem?_eq_getElem hp'] at hp
      exact hmemG p hp' (by simpa using hp.2)
    have hcs_eq : List.ofFn (fun p : Fin L ↦ if p.1 ∈ S then 1 else 0) = cs := by
      apply List.ext_getElem
      · simp [hlen]
      · intro p hp1 hp2
        simp only [List.length_ofFn] at hp1
        simp only [List.getElem_ofFn, S, Finset.mem_filter, Finset.mem_range, hp1, true_and,
          List.getElem?_eq_getElem hp2, Option.getD_some]
        have hle := hle1 p hp2
        split_ifs <;> omega
    have hScard : S.card = m := by
      have h1 := congrArg List.sum hcs_eq
      rw [List.sum_ofFn, Fin.sum_univ_eq_sum_range (fun p ↦ if p ∈ S then 1 else 0),
        ← Finset.sum_filter] at h1
      have hfilt : (Finset.range L).filter (· ∈ S) = S := by
        ext p; simp only [Finset.mem_filter, Finset.mem_range]
        exact ⟨fun h ↦ h.2, fun h ↦ ⟨Finset.mem_range.mp (hG (hSG h)), h⟩⟩
      rw [hfilt, Finset.sum_const, smul_eq_mul, mul_one] at h1
      omega
    exact ⟨S, Finset.mem_powersetCard.mpr ⟨hSG, hScard⟩, hcs_eq⟩

/-- Number of subset-supported `0/1` compositions `subsetComps L G m` when `G ⊆ Finset.range L`. -/
theorem card_subsetComps {L : ℕ} {G : Finset ℕ} (hG : G ⊆ Finset.range L) (m : ℕ) :
    (subsetComps L G m).card = Nat.choose G.card m := by
  unfold subsetComps
  rw [Finset.card_image_of_injOn, Finset.card_powersetCard]
  intro S₁ h₁ S₂ h₂ heq
  rw [Finset.mem_coe, Finset.mem_powersetCard] at h₁ h₂
  ext p
  by_cases hp : p < L
  · have hget := congrArg (fun l : List ℕ ↦ l[p]?) heq
    simp only [List.getElem?_ofFn, hp, ↓reduceDIte, Option.some.injEq] at hget
    split_ifs at hget <;> simp_all
  · have hp1 : p ∉ S₁ := fun h ↦ hp (Finset.mem_range.mp (hG (h₁.1 h)))
    have hp2 : p ∉ S₂ := fun h ↦ hp (Finset.mem_range.mp (hG (h₂.1 h)))
    simp [hp1, hp2]

/-- Downward truncation `w.filter (· ≤ K)` preserves `IsWeaklyFlattenedAscent`. -/
theorem isWeaklyFlattenedAscent_filter_le {w : List ℕ} (K : ℕ)
    (hw : IsWeaklyFlattenedAscent w) :
    IsWeaklyFlattenedAscent (w.filter (· ≤ K)) := by
  rw [isWeaklyFlattenedAscent_iff, ascentLeadingTerms_def] at hw ⊢
  exact hw.sublist (leadingTermsByRel_filter_sublist_aux (· < ·) (fun x ↦ decide (x ≤ K))
    (fun a b hb ha ↦ by
      simp only [decide_eq_true_eq, decide_eq_false_iff_not, not_le] at hb ha; omega) w).1

/-- BiUnion decomposition of `(insertCopiesSet w M b).filter IsWeaklyFlattenedAscent` indexed by
the trailing multiplicity `j ∈ {0, ..., b}` and `subsetComps w.length (validAscentGaps w)
(b - j)`. -/
theorem validInsertCopies_strict_eq_biUnion {w : List ℕ} (hwne : w ≠ []) {M b : ℕ}
    (hw : ∀ x ∈ w, x < M) (hwflat : IsWeaklyFlattenedAscent w) :
    (insertCopiesSet w M b).filter IsWeaklyFlattenedAscent =
      (Finset.range (b + 1)).biUnion fun j ↦
        (subsetComps w.length (validAscentGaps w) (b - j)).image
          fun d ↦ insertAtGaps w M (d ++ [j]) := by
  have hsubG : validAscentGaps w ⊆ Finset.range w.length := fun p hp ↦ by
    rw [mem_validAscentGaps_iff] at hp; exact Finset.mem_range.mpr hp.2.1
  ext w'
  simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image,
    mem_subsetComps_iff hsubG, insertCopiesSet_def, Combinatorics.mem_weakCompositions_iff]
  constructor
  · rintro ⟨⟨cs, ⟨hlen, hsum⟩, rfl⟩, hflat⟩
    rw [isWeaklyFlattenedAscent_insertAtGaps_iff hwne hw hlen] at hflat
    obtain ⟨_, hc0, hle1, hgaps⟩ := hflat
    let j := cs[w.length]'(by omega)
    let d := cs.take w.length
    have hj_le : j ≤ b := by
      rw [← hsum]; exact List.le_sum_of_mem (List.getElem_mem (by omega))
    have hcs_eq : d ++ [j] = cs := by
      apply List.ext_getElem
      · simp [d, hlen]
      · intro p hp1 _
        by_cases hpl : p < w.length
        · rw [List.getElem_append_left (by simp [d]; omega), List.getElem_take]
        · have hpeq : p = w.length := by simp [d] at hp1; omega
          subst hpeq
          rw [List.getElem_append_right (by simp [d])]
          simp [d, j, hlen]
    have hd_len : d.length = w.length := by simp [d, hlen]
    have hd_sum : d.sum = b - j := by
      have := congrArg List.sum hcs_eq
      simp only [List.sum_append, List.sum_singleton] at this; omega
    refine ⟨j, by omega, d, ⟨hd_len, hd_sum, fun p hp ↦ ?_, fun p hp hpos ↦ ?_⟩,
      congrArg (insertAtGaps w M) hcs_eq⟩
    · rw [hd_len] at hp
      have hdp : cs[p]'(by omega) = d[p] := by simp [d]
      rw [← hdp]
      by_cases hp0 : p = 0
      · subst hp0; omega
      · exact hle1 p (by omega) hp
    · rw [hd_len] at hp
      have hdp : cs[p]'(by omega) = d[p] := by simp [d]
      rw [← hdp] at hpos
      by_cases hp0 : p = 0
      · subst hp0; omega
      · exact mem_validAscentGaps_iff.mpr ⟨by omega, hp, hgaps p (by omega) hp hpos⟩
  · rintro ⟨j, hj, d, ⟨hd_len, hd_sum, hle1, hmem⟩, rfl⟩
    have hlen : (d ++ [j]).length = w.length + 1 := by simp [hd_len]
    have hsum : (d ++ [j]).sum = b := by simp [hd_sum]; omega
    refine ⟨⟨d ++ [j], ⟨hlen, hsum⟩, rfl⟩, ?_⟩
    rw [isWeaklyFlattenedAscent_insertAtGaps_iff hwne hw hlen]
    have hc0 : (d ++ [j])[0]'(by omega) = 0 := by
      have h0_lt : 0 < d.length := by rw [hd_len]; exact List.length_pos_iff.mpr hwne
      rw [List.getElem_append_left h0_lt]
      by_contra hne0
      have h0g := hmem 0 h0_lt (Nat.pos_of_ne_zero hne0)
      rw [mem_validAscentGaps_iff] at h0g; omega
    refine ⟨hwflat, hc0, fun p hp1 hp2 ↦ ?_, fun p hp1 hp2 hpos ↦ ?_⟩
    · rw [List.getElem_append_left (by omega)]
      exact hle1 p (by omega)
    · rw [List.getElem_append_left (by omega)] at hpos
      exact (mem_validAscentGaps_iff.mp (hmem p (by omega) hpos)).2.2

end SubsetCompositions

end Papers.arxiv_2504_06466
