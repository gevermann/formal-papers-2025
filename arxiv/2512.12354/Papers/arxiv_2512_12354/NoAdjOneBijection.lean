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

public import Papers.arxiv_2512_12354.NoAdjOneMaps
public import Papers.arxiv_2512_12354.CompositionTables

/-!
# Bijection Between Carlitz--Arndt and No-Adjacent-Ones Compositions

Formalizes the combinatorial bijection between `CA(n)` and `C_{\widehat{1,1}}(n)` from Section 2
of Brian Hopkins and Aram Tangboonduangjit, *"Arndt and Carlitz Compositions"*
(`ArndtCarlitz.tex`, `arXiv:2512.12354`), built on
`Papers.arxiv_2512_12354.NoAdjOneMaps` and `Papers.arxiv_2512_12354.CompositionTables`:

- **Bijection and enumeration**: `Papers.arxiv_2512_12354.carlitzArndtEquivNoAdjOne`
  (`CA(n) ≃ C_{\widehat{1,1}}(n)`),
  `Papers.arxiv_2512_12354.carlitzArndtEquivNoAdjOne_apply_blocks`,
  `Papers.arxiv_2512_12354.carlitzArndtEquivNoAdjOne_symm_apply_blocks`, and
  `Papers.arxiv_2512_12354.caCount_eq_noAdjOneCount`.
- **Worked examples and table verification**:
  `Papers.arxiv_2512_12354.noAdjOne_allTwos_example` (`n = 10`),
  `Papers.arxiv_2512_12354.carlitzArndt_noAdjOne_table_n8` (`11` nonidentity pairs and
  `11 + 46 = 57` fixed-point split), and
  `Papers.arxiv_2512_12354.caToNoAdjOneLeftStepPaper` /
  `Papers.arxiv_2512_12354.without11_forward_left_scan_counterexample` documenting the
  left-to-right forward scan from the proof of `\label{without-11-bij}`.

## Main declarations

- `Papers.arxiv_2512_12354.carlitzArndtEquivNoAdjOne`,
  `Papers.arxiv_2512_12354.carlitzArndtEquivNoAdjOne_apply_blocks`,
  `Papers.arxiv_2512_12354.carlitzArndtEquivNoAdjOne_symm_apply_blocks`,
  `Papers.arxiv_2512_12354.caCount_eq_noAdjOneCount`.
- `Papers.arxiv_2512_12354.noAdjOne_allTwos_example`,
  `Papers.arxiv_2512_12354.carlitzArndt_noAdjOne_table_n8`.
- `Papers.arxiv_2512_12354.caToNoAdjOneLeftStepPaper`,
  `Papers.arxiv_2512_12354.caToNoAdjOneLeftStepPaper_def`,
  `Papers.arxiv_2512_12354.caToNoAdjOneLeftStepPaper_nil`,
  `Papers.arxiv_2512_12354.caToNoAdjOneLeftStepPaper_singleton`,
  `Papers.arxiv_2512_12354.without11_forward_left_scan_counterexample`.

## Source correspondence

Source file: `ArndtCarlitz.tex` (`arXiv:2512.12354`):

- Section 2 (`\label{without-11-bij}`, the `n = 10` example following `\label{without-11-bij}`,
  Table `\label{tabcano11bij}`): `Papers.arxiv_2512_12354.carlitzArndtEquivNoAdjOne`,
  `Papers.arxiv_2512_12354.caCount_eq_noAdjOneCount`,
  `Papers.arxiv_2512_12354.noAdjOne_allTwos_example`,
  `Papers.arxiv_2512_12354.caToNoAdjOneLeftStepPaper`,
  `Papers.arxiv_2512_12354.without11_forward_left_scan_counterexample`,
  `Papers.arxiv_2512_12354.carlitzArndt_noAdjOne_table_n8`.

## Formalization Notes

In the proof of `\label{without-11-bij}` (`ArndtCarlitz.tex`, `arXiv:2512.12354`), the forward map
from `CA(n)` to `C_{\widehat{1,1}}(n)` is described as iteratively replacing the leftmost triple
`(c_{2i-1}, c_{2i}, c_{2i+1}) = (a, 1, 1)` at an odd 1-based index and rescanning from left to
right. When `a` is even, replacing `(a, 1, 1)` by `((a + 2)/2, (a + 2)/2)` shortens the list by
`1`, flipping the index parity of all later parts: for example, on
`(2, 1, 1, 2, 2, 1, 1) ∈ CA(10)`, one left-to-right step
(`Papers.arxiv_2512_12354.caToNoAdjOneLeftStepPaper`) produces `(2, 2, 2, 2, 1, 1)`, where the
remaining `(1, 1)` begins at an even 1-based position and no further odd-indexed `(a, 1, 1)` triple
occurs (`Papers.arxiv_2512_12354.without11_forward_left_scan_counterexample`). Processing from
right to left (realized structurally by `Papers.arxiv_2512_12354.caToNoAdjOneList`) avoids
shifting earlier parities and yields the mutual inverse to the left-to-right scan
`Papers.arxiv_2512_12354.noAdjOneLeftIter` / `Papers.arxiv_2512_12354.noAdjOneToCAList`.
-/

@[expose] public section

namespace Papers.arxiv_2512_12354

open scoped Finset
open Combinatorics (length_le_sum_of_forall_pos posCompositions mem_posCompositions_iff)

/-! ### Bijection, worked example, and Table `n = 8` -/

/-- Bijection `CA(n) ≃ C_{\widehat{1,1}}(n)`. -/
def carlitzArndtEquivNoAdjOne (n : ℕ) : CarlitzArndt n ≃ NoAdjOneComposition n where
  toFun c :=
    ⟨⟨caToNoAdjOneList c.1.blocks,
        fun hx ↦ caToNoAdjOneList_pos (fun _ h ↦ c.1.one_le_blocks h)
          ((isCarlitzArndt_iff).mp c.2) _ hx,
        by rw [caToNoAdjOneList_sum (fun _ h ↦ c.1.one_le_blocks h)
          ((isCarlitzArndt_iff).mp c.2), c.1.blocks_sum]⟩,
      (isNoAdjOne_iff).mpr (noAdjOneList_caToNoAdjOneList (fun _ h ↦ c.1.one_le_blocks h)
        ((isCarlitzArndt_iff).mp c.2))⟩
  invFun d :=
    ⟨⟨noAdjOneToCAList d.1.blocks,
        fun hx ↦ noAdjOneToCAList_pos (fun _ h ↦ d.1.one_le_blocks h)
          ((isNoAdjOne_iff).mp d.2) _ hx,
        by rw [noAdjOneToCAList_sum (fun _ h ↦ d.1.one_le_blocks h)
          ((isNoAdjOne_iff).mp d.2), d.1.blocks_sum]⟩,
      (isCarlitzArndt_iff).mpr (pairwiseEvenRel_noAdjOneToCAList (fun _ h ↦ d.1.one_le_blocks h)
        ((isNoAdjOne_iff).mp d.2))⟩
  left_inv c := Subtype.ext (Composition.ext
    (noAdjOneToCAList_caToNoAdjOneList c.1.blocks.length c.1.blocks le_rfl
      (fun _ h ↦ c.1.one_le_blocks h) ((isCarlitzArndt_iff).mp c.2)))
  right_inv d := Subtype.ext (Composition.ext
    (caToNoAdjOneList_noAdjOneToCAList d.1.blocks.length d.1.blocks le_rfl
      (fun _ h ↦ d.1.one_le_blocks h) ((isNoAdjOne_iff).mp d.2)))

@[simp] theorem carlitzArndtEquivNoAdjOne_apply_blocks (n : ℕ) (c : CarlitzArndt n) :
    (carlitzArndtEquivNoAdjOne n c).1.blocks = caToNoAdjOneList c.1.blocks := rfl

@[simp] theorem carlitzArndtEquivNoAdjOne_symm_apply_blocks (n : ℕ) (d : NoAdjOneComposition n) :
    ((carlitzArndtEquivNoAdjOne n).symm d).1.blocks = noAdjOneToCAList d.1.blocks := rfl

/-- Cardinality equality `ca(n) = c_{\widehat{1,1}}(n)`. -/
theorem caCount_eq_noAdjOneCount (n : ℕ) : caCount n = noAdjOneCount n := by
  rw [caCount_def, noAdjOneCount_def, Fintype.card_congr (carlitzArndtEquivNoAdjOne n)]

/-- Verification of the `n = 10` example `[2, 2, 2, 2, 2] ↦ [2, 1, 1, 2, 2, 1, 1]` under both the
stepwise left-to-right scan `noAdjOneLeftStep`/`noAdjOneLeftIter` and `carlitzArndtEquivNoAdjOne`.
-/
theorem noAdjOne_allTwos_example :
    noAdjOneLeftStep [2, 2, 2, 2, 2] = [2, 1, 1, 2, 2, 2] ∧
      noAdjOneLeftStep [2, 1, 1, 2, 2, 2] = [2, 1, 1, 2, 2, 1, 1] ∧
      noAdjOneLeftIter [2, 2, 2, 2, 2] = [2, 1, 1, 2, 2, 1, 1] ∧
      noAdjOneToCAList [2, 2, 2, 2, 2] = [2, 1, 1, 2, 2, 1, 1] ∧
      (∃ (c : CarlitzArndt 10) (d : NoAdjOneComposition 10),
        c.1.blocks = [2, 1, 1, 2, 2, 1, 1] ∧ d.1.blocks = [2, 2, 2, 2, 2] ∧
        carlitzArndtEquivNoAdjOne 10 c = d ∧ (carlitzArndtEquivNoAdjOne 10).symm d = c) := by
  refine ⟨by decide, by decide, by decide, by decide, ?_⟩
  let c : CarlitzArndt 10 :=
    ⟨⟨[2, 1, 1, 2, 2, 1, 1], by decide, by decide⟩, (isCarlitzArndt_iff).mpr (by decide)⟩
  let d : NoAdjOneComposition 10 :=
    ⟨⟨[2, 2, 2, 2, 2], by decide, by decide⟩, (isNoAdjOne_iff).mpr (by decide)⟩
  exact ⟨c, d, rfl, rfl, Subtype.ext (Composition.ext (by decide)),
    Subtype.ext (Composition.ext (by decide))⟩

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

private theorem caToNoAdjOneList_cons_cons_of_not {a b : ℕ} {t : List ℕ}
    (h11 : ¬(b = 1 ∧ t.head? = some 1)) :
    caToNoAdjOneList (a :: b :: t) = a :: b :: caToNoAdjOneList t := by
  rcases b with _ | _ | b'
  · rw [caToNoAdjOneList_def]; rcases t with _ | ⟨_, _⟩ <;> rfl
  · rcases t with _ | ⟨_ | _ | c', _⟩
    · rw [caToNoAdjOneList_def]; rfl
    · rw [caToNoAdjOneList_def]; rfl
    · exact absurd ⟨rfl, rfl⟩ h11
    · rw [caToNoAdjOneList_def]; rfl
  · rw [caToNoAdjOneList_def]; rcases t with _ | ⟨_, _⟩ <;> rfl

private theorem caToNoAdjOneList_eq_self_of_noAdjOne :
    ∀ {K : List ℕ}, NoAdjOneList K → caToNoAdjOneList K = K
  | [], _ => rfl | [_], _ => rfl
  | _ :: b :: t, h => by
    rw [noAdjOneList_cons_cons] at h
    have hnot : ¬(b = 1 ∧ t.head? = some 1) := by
      rintro ⟨rfl, ht1⟩; rcases t with _ | ⟨c, _⟩
      · simp at ht1
      · simp only [List.head?_cons, Option.some.injEq] at ht1; subst ht1
        exact (noAdjOneList_cons_cons 1 1 _).mp h.2 |>.1 ⟨rfl, rfl⟩
    rw [caToNoAdjOneList_cons_cons_of_not hnot,
      caToNoAdjOneList_eq_self_of_noAdjOne (noAdjOneList_cons_tail h.2)]

private theorem caToNoAdjOneList_eq_self_iff {K : List ℕ} (hpos : ∀ x ∈ K, 1 ≤ x)
    (hrel : PairwiseEvenRel (· ≠ ·) K) :
    caToNoAdjOneList K = K ↔ NoAdjOneList K :=
  ⟨fun h ↦ h ▸ noAdjOneList_caToNoAdjOneList hpos hrel, caToNoAdjOneList_eq_self_of_noAdjOne⟩

private theorem exists_split_adjOne_of_ca :
    ∀ {K : List ℕ}, (∀ x ∈ K, 1 ≤ x) → PairwiseEvenRel (· ≠ ·) K → ¬NoAdjOneList K →
      ∃ pfx a sfx, pfx.length % 2 = 0 ∧ PairwiseEvenRel (· ≠ ·) pfx ∧ (∀ x ∈ pfx, 1 ≤ x) ∧
        2 ≤ a ∧ PairwiseEvenRel (· ≠ ·) (1 :: sfx) ∧ (∀ x ∈ sfx, 1 ≤ x) ∧
        K = pfx ++ a :: 1 :: 1 :: sfx
  | [], _, _, hnot => absurd (by simp) hnot
  | [_], _, _, hnot => absurd (by simp) hnot
  | a :: b :: t, hpos, hrel, hnot => by
    rw [pairwiseEvenRel_cons_cons] at hrel; rw [noAdjOneList_cons_cons] at hnot
    by_cases h11 : b = 1 ∧ t.head? = some 1
    · rcases h11 with ⟨rfl, ht1⟩; rcases t with _ | ⟨c, sfx⟩
      · simp at ht1
      · simp only [List.head?_cons, Option.some.injEq] at ht1; subst ht1
        have ha : 2 ≤ a := by have := hrel.1; have := hpos a (by simp); omega
        exact ⟨[], a, sfx, by simp, by simp, by simp, ha,
          hrel.2, fun z hz ↦ hpos z (by simp [hz]), rfl⟩
    · have ht_not : ¬NoAdjOneList t := fun ht ↦ hnot
        ⟨fun ⟨ha1, hb1⟩ ↦ hrel.1 (ha1.trans hb1.symm), noAdjOneList_cons_of_not_one h11 ht⟩
      obtain ⟨pfx, a', sfx, hlen, hp_rel, hp_pos, ha', hs_rel, hs_pos, rfl⟩ :=
        exists_split_adjOne_of_ca (fun z hz ↦ hpos z (by simp [hz])) hrel.2 ht_not
      exact ⟨a :: b :: pfx, a', sfx, by simp; omega,
        (pairwiseEvenRel_cons_cons _ _ _ _).mpr ⟨hrel.1, hp_rel⟩,
        by simp only [List.mem_cons, forall_eq_or_imp]; exact ⟨hpos a (by simp),
          hpos b (by simp), hp_pos⟩,
        ha', hs_rel, hs_pos, rfl⟩

private theorem ca8_split_cases {K : List ℕ} (hpos : ∀ x ∈ K, 1 ≤ x) (hsum : K.sum = 8)
    (hrel : PairwiseEvenRel (· ≠ ·) K) (hnot : ¬NoAdjOneList K) :
    K ∈ [[6, 1, 1], [4, 1, 1, 2], [3, 1, 1, 3], [2, 1, 1, 4], [3, 1, 1, 2, 1], [2, 1, 1, 3, 1],
      [2, 1, 1, 2, 2], [3, 1, 2, 1, 1], [2, 1, 3, 1, 1], [1, 3, 2, 1, 1], [1, 2, 3, 1, 1]] := by
  obtain ⟨pfx, a, sfx, hp_len, hp_rel, hp_pos, ha, hs_rel, hs_pos, rfl⟩ :=
    exists_split_adjOne_of_ca hpos hrel hnot
  simp only [List.sum_append, List.sum_cons] at hsum
  cases pfx with
  | nil =>
    simp only [List.sum_nil, zero_add] at hsum
    rcases sfx with _ | ⟨b, _ | ⟨c, _ | ⟨d, s⟩⟩⟩
    · simp only [List.sum_nil, add_zero] at hsum
      have ha6 : a = 6 := by omega
      subst ha6; simp
    · rw [pairwiseEvenRel_cons_cons] at hs_rel
      have hb := hs_pos b (by simp); simp at hsum
      have : a = 4 ∧ b = 2 ∨ a = 3 ∧ b = 3 ∨ a = 2 ∧ b = 4 := by have := hs_rel.1; omega
      rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
    · rw [pairwiseEvenRel_cons_cons] at hs_rel
      have hb := hs_pos b (by simp); have hc := hs_pos c (by simp); simp at hsum
      have : a = 3 ∧ b = 2 ∧ c = 1 ∨ a = 2 ∧ b = 3 ∧ c = 1 ∨ a = 2 ∧ b = 2 ∧ c = 2 := by
        have := hs_rel.1; omega
      rcases this with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> simp
    · rw [pairwiseEvenRel_cons_cons] at hs_rel; have hcd := hs_rel.2
      rw [pairwiseEvenRel_cons_cons] at hcd
      have hb := hs_pos b (by simp); have hc := hs_pos c (by simp); have hd := hs_pos d (by simp)
      have := length_le_sum_of_forall_pos (K := s) (fun z hz ↦ hs_pos z (by simp [hz]))
      simp at hsum; have := hs_rel.1; have := hcd.1; omega
  | cons p r =>
    rcases r with _ | ⟨q, r'⟩
    · simp at hp_len
    · simp only [List.length_cons] at hp_len; rw [pairwiseEvenRel_cons_cons] at hp_rel
      have hp := hp_pos p (by simp); have hq := hp_pos q (by simp)
      have hr'0 : r' = [] := by
        rcases r' with _ | ⟨u, _ | ⟨w, z⟩⟩
        · rfl
        · simp at hp_len
        · have hu := hp_pos u (by simp); have hw := hp_pos w (by simp)
          have := length_le_sum_of_forall_pos (fun x hx ↦ hp_pos x (by simp [hx])) (K := z)
          simp at hsum; have := hp_rel.1; omega
      subst hr'0
      have hsfx0 : sfx = [] := by
        rcases sfx with _ | ⟨b, _⟩
        · rfl
        · rw [pairwiseEvenRel_cons_cons] at hs_rel
          have hb := hs_pos b (by simp); simp at hsum; have := hp_rel.1; have := hs_rel.1; omega
      subst hsfx0; simp at hsum
      have : (p = 3 ∧ q = 1 ∧ a = 2) ∨ (p = 2 ∧ q = 1 ∧ a = 3) ∨
          (p = 1 ∧ q = 3 ∧ a = 2) ∨ (p = 1 ∧ q = 2 ∧ a = 3) := by
        have := hp_rel.1; omega
      rcases this with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
        simp

private theorem noAdjOneList_cons_ge_two {a : ℕ} (ha : 2 ≤ a) {t : List ℕ}
    (ht : NoAdjOneList t) : NoAdjOneList (a :: t) :=
  noAdjOneList_cons_of_not_one (by rintro ⟨rfl, _⟩; omega) ht

private def noAdjOneStepFwd : List ℕ → List ℕ ⊕ (List ℕ ⊕ List ℕ)
  | 1 :: 2 :: t => Sum.inr (Sum.inr t)
  | 1 :: (b + 3) :: t => Sum.inl (1 :: (b + 2) :: t)
  | 2 :: t => Sum.inr (Sum.inl t)
  | (a + 3) :: t => Sum.inl ((a + 2) :: t)
  | l => Sum.inl l

private def noAdjOneStepBwd : List ℕ ⊕ (List ℕ ⊕ List ℕ) → List ℕ
  | Sum.inl (1 :: (b + 2) :: t) => 1 :: (b + 3) :: t
  | Sum.inl ((a + 2) :: t) => (a + 3) :: t
  | Sum.inl l => l
  | Sum.inr (Sum.inl t) => 2 :: t
  | Sum.inr (Sum.inr t) => 1 :: 2 :: t

private theorem noAdjOneStepFwd_valid {n : ℕ} {l : List ℕ}
    (hpos : ∀ x ∈ l, 1 ≤ x) (hsum : l.sum = n + 3) (hno : NoAdjOneList l) :
    match noAdjOneStepFwd l with
    | Sum.inl r => (∀ x ∈ r, 1 ≤ x) ∧ r.sum = n + 2 ∧ NoAdjOneList r
    | Sum.inr (Sum.inl r) => (∀ x ∈ r, 1 ≤ x) ∧ r.sum = n + 1 ∧ NoAdjOneList r
    | Sum.inr (Sum.inr r) => (∀ x ∈ r, 1 ≤ x) ∧ r.sum = n ∧ NoAdjOneList r := by
  rcases l with _ | ⟨a, t⟩
  · simp at hsum
  · have ha := hpos a (by simp)
    rcases a with _ | _ | _ | a'
    · omega
    · rcases t with _ | ⟨b, r⟩
      · simp at hsum
      · have hb := hpos b (by simp)
        rcases b with _ | _ | _ | b'
        · omega
        · rw [noAdjOneList_cons_cons] at hno; exact absurd ⟨rfl, rfl⟩ hno.1
        · have hr_no := noAdjOneList_cons_tail (noAdjOneList_cons_tail hno)
          simp only [noAdjOneStepFwd]; simp at hsum
          exact ⟨fun z hz ↦ hpos z (by simp [hz]), by omega, hr_no⟩
        · have hr_no := noAdjOneList_cons_tail (noAdjOneList_cons_tail hno)
          simp only [noAdjOneStepFwd]; simp at hsum
          refine ⟨fun z hz ↦ ?_, by simp; omega,
            noAdjOneList_cons_of_not_one (by rintro ⟨_, h⟩; cases r <;> simp at h)
              (noAdjOneList_cons_ge_two (by omega) hr_no)⟩
          rcases List.mem_cons.mp hz with rfl | hz'
          · exact le_refl 1
          · rcases List.mem_cons.mp hz' with rfl | hz''
            · omega
            · exact hpos z (by simp [hz''])
    · have ht_no := noAdjOneList_cons_tail hno
      simp only [noAdjOneStepFwd]; simp at hsum
      exact ⟨fun z hz ↦ hpos z (by simp [hz]), by omega, ht_no⟩
    · have ht_no := noAdjOneList_cons_tail hno
      simp only [noAdjOneStepFwd]; simp at hsum
      refine ⟨fun z hz ↦ ?_, by simp; omega, noAdjOneList_cons_ge_two (by omega) ht_no⟩
      rcases List.mem_cons.mp hz with rfl | hz'
      · omega
      · exact hpos z (by simp [hz'])

private theorem noAdjOneStepBwd_valid {n : ℕ} :
    ∀ {y : List ℕ ⊕ (List ℕ ⊕ List ℕ)},
      (match y with
        | Sum.inl r => (∀ x ∈ r, 1 ≤ x) ∧ r.sum = n + 2 ∧ NoAdjOneList r
        | Sum.inr (Sum.inl r) => (∀ x ∈ r, 1 ≤ x) ∧ r.sum = n + 1 ∧ NoAdjOneList r
        | Sum.inr (Sum.inr r) => (∀ x ∈ r, 1 ≤ x) ∧ r.sum = n ∧ NoAdjOneList r) →
      (∀ x ∈ noAdjOneStepBwd y, 1 ≤ x) ∧ (noAdjOneStepBwd y).sum = n + 3 ∧
        NoAdjOneList (noAdjOneStepBwd y)
  | Sum.inl r, ⟨hpos, hsum, hno⟩ => by
    rcases r with _ | ⟨a, t⟩
    · simp at hsum
    · have ha := hpos a (by simp)
      rcases a with _ | _ | a'
      · omega
      · rcases t with _ | ⟨b, s⟩
        · simp at hsum
        · have hb := hpos b (by simp)
          rcases b with _ | _ | b'
          · omega
          · rw [noAdjOneList_cons_cons] at hno; exact absurd ⟨rfl, rfl⟩ hno.1
          · have hs_no := noAdjOneList_cons_tail (noAdjOneList_cons_tail hno)
            simp only [noAdjOneStepBwd]; simp at hsum
            refine ⟨fun z hz ↦ ?_, by simp; omega,
              noAdjOneList_cons_of_not_one (by rintro ⟨_, h⟩; cases s <;> simp at h)
                (noAdjOneList_cons_ge_two (by omega) hs_no)⟩
            rcases List.mem_cons.mp hz with rfl | hz'
            · exact le_refl 1
            · rcases List.mem_cons.mp hz' with rfl | hz''
              · omega
              · exact hpos z (by simp [hz''])
      · have ht_no := noAdjOneList_cons_tail hno
        simp only [noAdjOneStepBwd]; simp at hsum
        refine ⟨fun z hz ↦ ?_, by simp; omega, noAdjOneList_cons_ge_two (by omega) ht_no⟩
        rcases List.mem_cons.mp hz with rfl | hz'
        · omega
        · exact hpos z (by simp [hz'])
  | Sum.inr (Sum.inl r), ⟨hpos, hsum, hno⟩ => by
    simp only [noAdjOneStepBwd]
    refine ⟨fun z hz ↦ ?_, by simp [hsum]; omega, noAdjOneList_cons_ge_two (by omega) hno⟩
    rcases List.mem_cons.mp hz with rfl | hz'
    · omega
    · exact hpos z hz'
  | Sum.inr (Sum.inr r), ⟨hpos, hsum, hno⟩ => by
    simp only [noAdjOneStepBwd]
    refine ⟨fun z hz ↦ ?_, by simp [hsum]; omega,
      noAdjOneList_cons_of_not_one (by rintro ⟨_, h⟩; cases r <;> simp at h)
        (noAdjOneList_cons_ge_two (by omega) hno)⟩
    rcases List.mem_cons.mp hz with rfl | hz'
    · exact le_refl 1
    · rcases List.mem_cons.mp hz' with rfl | hz''
      · omega
      · exact hpos z hz''

private theorem noAdjOneStepBwd_fwd {n : ℕ} {l : List ℕ}
    (hpos : ∀ x ∈ l, 1 ≤ x) (hsum : l.sum = n + 3) (hno : NoAdjOneList l) :
    noAdjOneStepBwd (noAdjOneStepFwd l) = l := by
  rcases l with _ | ⟨a, t⟩
  · simp at hsum
  · have ha := hpos a (by simp)
    rcases a with _ | _ | _ | a'
    · omega
    · rcases t with _ | ⟨b, r⟩
      · simp at hsum
      · have hb := hpos b (by simp)
        rcases b with _ | _ | _ | b'
        · omega
        · rw [noAdjOneList_cons_cons] at hno; exact absurd ⟨rfl, rfl⟩ hno.1
        · rfl
        · rfl
    · rfl
    · rfl

private theorem noAdjOneStepFwd_bwd {n : ℕ} :
    ∀ {y : List ℕ ⊕ (List ℕ ⊕ List ℕ)},
      (match y with
        | Sum.inl r => (∀ x ∈ r, 1 ≤ x) ∧ r.sum = n + 2 ∧ NoAdjOneList r
        | Sum.inr (Sum.inl r) => (∀ x ∈ r, 1 ≤ x) ∧ r.sum = n + 1 ∧ NoAdjOneList r
        | Sum.inr (Sum.inr r) => (∀ x ∈ r, 1 ≤ x) ∧ r.sum = n ∧ NoAdjOneList r) →
      noAdjOneStepFwd (noAdjOneStepBwd y) = y
  | Sum.inl r, ⟨hpos, hsum, hno⟩ => by
    rcases r with _ | ⟨a, t⟩
    · simp at hsum
    · have ha := hpos a (by simp)
      rcases a with _ | _ | a'
      · omega
      · rcases t with _ | ⟨b, s⟩
        · simp at hsum
        · have hb := hpos b (by simp)
          rcases b with _ | _ | b'
          · omega
          · rw [noAdjOneList_cons_cons] at hno; exact absurd ⟨rfl, rfl⟩ hno.1
          · rfl
      · rfl
  | Sum.inr (Sum.inl _), _ => rfl
  | Sum.inr (Sum.inr _), _ => rfl

private theorem noAdjOneStepFwd_inl_valid {n : ℕ} {l r : List ℕ} (hpos : ∀ x ∈ l, 1 ≤ x)
    (hsum : l.sum = n + 3) (hno : NoAdjOneList l) (hres : noAdjOneStepFwd l = Sum.inl r) :
    (∀ x ∈ r, 1 ≤ x) ∧ r.sum = n + 2 ∧ NoAdjOneList r := by
  have hv := noAdjOneStepFwd_valid hpos hsum hno; rwa [hres] at hv

private theorem noAdjOneStepFwd_inr_inl_valid {n : ℕ} {l r : List ℕ} (hpos : ∀ x ∈ l, 1 ≤ x)
    (hsum : l.sum = n + 3) (hno : NoAdjOneList l)
    (hres : noAdjOneStepFwd l = Sum.inr (Sum.inl r)) :
    (∀ x ∈ r, 1 ≤ x) ∧ r.sum = n + 1 ∧ NoAdjOneList r := by
  have hv := noAdjOneStepFwd_valid hpos hsum hno; rwa [hres] at hv

private theorem noAdjOneStepFwd_inr_inr_valid {n : ℕ} {l r : List ℕ} (hpos : ∀ x ∈ l, 1 ≤ x)
    (hsum : l.sum = n + 3) (hno : NoAdjOneList l)
    (hres : noAdjOneStepFwd l = Sum.inr (Sum.inr r)) :
    (∀ x ∈ r, 1 ≤ x) ∧ r.sum = n ∧ NoAdjOneList r := by
  have hv := noAdjOneStepFwd_valid hpos hsum hno; rwa [hres] at hv

private def noAdjOneStepEvalAux {n : ℕ} (l : List ℕ) (hpos : ∀ x ∈ l, 1 ≤ x)
    (hsum : l.sum = n + 3) (hno : NoAdjOneList l) :
    (x : List ℕ ⊕ (List ℕ ⊕ List ℕ)) → noAdjOneStepFwd l = x →
      NoAdjOneComposition (n + 2) ⊕ (NoAdjOneComposition (n + 1) ⊕ NoAdjOneComposition n)
  | Sum.inl r, h =>
    have hv := noAdjOneStepFwd_inl_valid hpos hsum hno h
    Sum.inl ⟨⟨r, fun hx ↦ hv.1 _ hx, hv.2.1⟩, (isNoAdjOne_iff).mpr hv.2.2⟩
  | Sum.inr (Sum.inl r), h =>
    have hv := noAdjOneStepFwd_inr_inl_valid hpos hsum hno h
    Sum.inr (Sum.inl ⟨⟨r, fun hx ↦ hv.1 _ hx, hv.2.1⟩, (isNoAdjOne_iff).mpr hv.2.2⟩)
  | Sum.inr (Sum.inr r), h =>
    have hv := noAdjOneStepFwd_inr_inr_valid hpos hsum hno h
    Sum.inr (Sum.inr ⟨⟨r, fun hx ↦ hv.1 _ hx, hv.2.1⟩, (isNoAdjOne_iff).mpr hv.2.2⟩)

private theorem noAdjOneStepEvalAux_eq {n : ℕ} (l : List ℕ) (hpos : ∀ x ∈ l, 1 ≤ x)
    (hsum : l.sum = n + 3) (hno : NoAdjOneList l) {x : List ℕ ⊕ (List ℕ ⊕ List ℕ)}
    (hx : noAdjOneStepFwd l = x) :
    noAdjOneStepEvalAux l hpos hsum hno (noAdjOneStepFwd l) rfl =
      noAdjOneStepEvalAux l hpos hsum hno x hx := by
  subst hx; rfl

private theorem noAdjOneStepBwd_evalAux {n : ℕ} (l : List ℕ) (hpos : ∀ x ∈ l, 1 ≤ x)
    (hsum : l.sum = n + 3) (hno : NoAdjOneList l) :
    ∀ (x : List ℕ ⊕ (List ℕ ⊕ List ℕ)) (hx : noAdjOneStepFwd l = x),
      (match noAdjOneStepEvalAux l hpos hsum hno x hx with
        | Sum.inl c => Sum.inl c.1.blocks
        | Sum.inr (Sum.inl c) => Sum.inr (Sum.inl c.1.blocks)
        | Sum.inr (Sum.inr c) => Sum.inr (Sum.inr c.1.blocks)) = x
  | Sum.inl _, _ => rfl
  | Sum.inr (Sum.inl _), _ => rfl
  | Sum.inr (Sum.inr _), _ => rfl

private theorem noAdjOneCount_add_three (n : ℕ) :
    noAdjOneCount (n + 3) = noAdjOneCount (n + 2) + noAdjOneCount (n + 1) + noAdjOneCount n := by
  let e : NoAdjOneComposition (n + 3) ≃
      NoAdjOneComposition (n + 2) ⊕ (NoAdjOneComposition (n + 1) ⊕ NoAdjOneComposition n) :=
    { toFun := fun c ↦ noAdjOneStepEvalAux c.1.blocks (fun _ h ↦ c.1.one_le_blocks h)
        c.1.blocks_sum ((isNoAdjOne_iff).mp c.2) (noAdjOneStepFwd c.1.blocks) rfl
      invFun := fun y ↦
        let yl : List ℕ ⊕ (List ℕ ⊕ List ℕ) := match y with
          | Sum.inl c => Sum.inl c.1.blocks
          | Sum.inr (Sum.inl c) => Sum.inr (Sum.inl c.1.blocks)
          | Sum.inr (Sum.inr c) => Sum.inr (Sum.inr c.1.blocks)
        have hvy : match yl with
            | Sum.inl r => (∀ x ∈ r, 1 ≤ x) ∧ r.sum = n + 2 ∧ NoAdjOneList r
            | Sum.inr (Sum.inl r) => (∀ x ∈ r, 1 ≤ x) ∧ r.sum = n + 1 ∧ NoAdjOneList r
            | Sum.inr (Sum.inr r) => (∀ x ∈ r, 1 ≤ x) ∧ r.sum = n ∧ NoAdjOneList r := by
          rcases y with c | c | c
          · exact ⟨fun _ h ↦ c.1.one_le_blocks h, c.1.blocks_sum, (isNoAdjOne_iff).mp c.2⟩
          · exact ⟨fun _ h ↦ c.1.one_le_blocks h, c.1.blocks_sum, (isNoAdjOne_iff).mp c.2⟩
          · exact ⟨fun _ h ↦ c.1.one_le_blocks h, c.1.blocks_sum, (isNoAdjOne_iff).mp c.2⟩
        have hv := noAdjOneStepBwd_valid hvy
        ⟨⟨noAdjOneStepBwd yl, fun hx ↦ hv.1 _ hx, hv.2.1⟩, (isNoAdjOne_iff).mpr hv.2.2⟩
      left_inv := fun c ↦ Subtype.ext (Composition.ext (by
        dsimp only
        rw [noAdjOneStepBwd_evalAux, noAdjOneStepBwd_fwd (fun _ h ↦ c.1.one_le_blocks h)
          c.1.blocks_sum ((isNoAdjOne_iff).mp c.2)]))
      right_inv := fun y ↦ by
        rcases y with c | c | c
        · have hfb := noAdjOneStepFwd_bwd (n := n) (y := Sum.inl c.1.blocks)
            ⟨fun _ h ↦ c.1.one_le_blocks h, c.1.blocks_sum, (isNoAdjOne_iff).mp c.2⟩
          dsimp only; rw [noAdjOneStepEvalAux_eq _ _ _ _ hfb]; rfl
        · have hfb := noAdjOneStepFwd_bwd (n := n) (y := Sum.inr (Sum.inl c.1.blocks))
            ⟨fun _ h ↦ c.1.one_le_blocks h, c.1.blocks_sum, (isNoAdjOne_iff).mp c.2⟩
          dsimp only; rw [noAdjOneStepEvalAux_eq _ _ _ _ hfb]; rfl
        · have hfb := noAdjOneStepFwd_bwd (n := n) (y := Sum.inr (Sum.inr c.1.blocks))
            ⟨fun _ h ↦ c.1.one_le_blocks h, c.1.blocks_sum, (isNoAdjOne_iff).mp c.2⟩
          dsimp only; rw [noAdjOneStepEvalAux_eq _ _ _ _ hfb]; rfl }
  have hc := Fintype.card_congr e
  simp only [Fintype.card_sum] at hc
  rw [noAdjOneCount_def, noAdjOneCount_def, noAdjOneCount_def, noAdjOneCount_def]
  omega

/-- Verification of the `11` nonidentity pairs and `11 + 46 = 57` split for
`CA(8) ≃ C_{\widehat{1,1}}(8)`. -/
theorem carlitzArndt_noAdjOne_table_n8 :
    let nonIdPairs : List (List ℕ × List ℕ) :=
      [([6, 1, 1], [4, 4]), ([4, 1, 1, 2], [3, 3, 2]), ([3, 1, 1, 3], [2, 2, 1, 3]),
       ([2, 1, 1, 4], [2, 2, 4]), ([3, 1, 1, 2, 1], [2, 2, 1, 2, 1]),
       ([2, 1, 1, 3, 1], [2, 2, 3, 1]), ([2, 1, 1, 2, 2], [2, 2, 2, 2]),
       ([3, 1, 2, 1, 1], [3, 1, 2, 2]), ([2, 1, 3, 1, 1], [2, 1, 2, 2, 1]),
       ([1, 3, 2, 1, 1], [1, 3, 2, 2]), ([1, 2, 3, 1, 1], [1, 2, 2, 2, 1])]
    caCount 8 = 57 ∧ noAdjOneCount 8 = 57 ∧
      ((posCompositions 8).filter fun K ↦ PairwiseEvenRel (· ≠ ·) K ∧ ¬NoAdjOneList K) =
        (nonIdPairs.map Prod.fst).toFinset ∧
      ((posCompositions 8).filter fun K ↦ PairwiseEvenRel (· ≠ ·) K ∧ ¬NoAdjOneList K).card =
        11 ∧
      ((posCompositions 8).filter fun K ↦ PairwiseEvenRel (· ≠ ·) K ∧ NoAdjOneList K).card =
        46 ∧
      ((posCompositions 8).filter fun K ↦
        PairwiseEvenRel (· ≠ ·) K ∧ caToNoAdjOneList K ≠ K).card = 11 ∧
      ((posCompositions 8).filter fun K ↦
        PairwiseEvenRel (· ≠ ·) K ∧ caToNoAdjOneList K = K).card = 46 ∧
      (∀ p ∈ nonIdPairs, ∃ (c : CarlitzArndt 8) (d : NoAdjOneComposition 8),
        c.1.blocks = p.1 ∧ d.1.blocks = p.2 ∧
        carlitzArndtEquivNoAdjOne 8 c = d ∧ (carlitzArndtEquivNoAdjOne 8).symm d = c ∧
        noAdjOneLeftIter p.2 = p.1) := by
  intro nonIdPairs
  have h3 := noAdjOneCount_table.2.2.1; have h4 := noAdjOneCount_table.2.2.2.1
  have h5 := noAdjOneCount_table.2.2.2.2.1
  have h6 : noAdjOneCount 6 = 17 := by rw [noAdjOneCount_add_three 3, h5, h4, h3]
  have h7 : noAdjOneCount 7 = 31 := by rw [noAdjOneCount_add_three 4, h6, h5, h4]
  have hno8 : noAdjOneCount 8 = 57 := by rw [noAdjOneCount_add_three 5, h7, h6, h5]
  have hca8 : caCount 8 = 57 := by rw [caCount_eq_noAdjOneCount, hno8]
  have hpairs : ∀ p ∈ nonIdPairs,
      (∀ x ∈ p.1, 1 ≤ x) ∧ p.1.sum = 8 ∧ PairwiseEvenRel (· ≠ ·) p.1 ∧
      (∀ x ∈ p.2, 1 ≤ x) ∧ p.2.sum = 8 ∧ NoAdjOneList p.2 ∧
      caToNoAdjOneList p.1 = p.2 ∧ noAdjOneToCAList p.2 = p.1 ∧
      noAdjOneLeftIter p.2 = p.1 := by decide
  have hnon_valid : ∀ K ∈ nonIdPairs.map Prod.fst,
      (∀ x ∈ K, 1 ≤ x) ∧ K.sum = 8 ∧ PairwiseEvenRel (· ≠ ·) K ∧ ¬NoAdjOneList K := by decide
  have hfilt1 :
      ((posCompositions 8).filter fun K ↦ PairwiseEvenRel (· ≠ ·) K ∧ ¬NoAdjOneList K) =
        (nonIdPairs.map Prod.fst).toFinset := by
    ext K; simp only [Finset.mem_filter, mem_posCompositions_iff, List.mem_toFinset]
    exact ⟨fun ⟨⟨hp, hs⟩, hr, hn⟩ ↦ ca8_split_cases hp hs hr hn,
      fun hk ↦ let h := hnon_valid K hk; ⟨⟨h.1, h.2.1⟩, h.2.2.1, h.2.2.2⟩⟩
  have hcard1 :
      ((posCompositions 8).filter fun K ↦ PairwiseEvenRel (· ≠ ·) K ∧ ¬NoAdjOneList K).card =
        11 := by rw [hfilt1]; decide
  have hsplit := Finset.card_filter_add_card_filter_not NoAdjOneList
    (s := (posCompositions 8).filter (PairwiseEvenRel (· ≠ ·)))
  simp only [Finset.filter_filter] at hsplit
  have hca_card : ((posCompositions 8).filter (PairwiseEvenRel (· ≠ ·))).card = 57 := by
    rw [← caCount_eq_card_posCompositions_filter, hca8]
  have hcard2 :
      ((posCompositions 8).filter fun K ↦ PairwiseEvenRel (· ≠ ·) K ∧ NoAdjOneList K).card =
        46 := by omega
  have heq_f1 :
      ((posCompositions 8).filter fun K ↦ PairwiseEvenRel (· ≠ ·) K ∧ caToNoAdjOneList K ≠ K) =
        ((posCompositions 8).filter fun K ↦ PairwiseEvenRel (· ≠ ·) K ∧ ¬NoAdjOneList K) := by
    ext K; simp only [Finset.mem_filter, mem_posCompositions_iff]
    exact ⟨fun ⟨⟨hp, hs⟩, hr, h⟩ ↦ ⟨⟨hp, hs⟩, hr, mt (caToNoAdjOneList_eq_self_iff hp hr).mpr h⟩,
      fun ⟨⟨hp, hs⟩, hr, h⟩ ↦ ⟨⟨hp, hs⟩, hr, mt (caToNoAdjOneList_eq_self_iff hp hr).mp h⟩⟩
  have heq_f2 :
      ((posCompositions 8).filter fun K ↦ PairwiseEvenRel (· ≠ ·) K ∧ caToNoAdjOneList K = K) =
        ((posCompositions 8).filter fun K ↦ PairwiseEvenRel (· ≠ ·) K ∧ NoAdjOneList K) := by
    ext K; simp only [Finset.mem_filter, mem_posCompositions_iff]
    exact ⟨fun ⟨⟨hp, hs⟩, hr, h⟩ ↦ ⟨⟨hp, hs⟩, hr, (caToNoAdjOneList_eq_self_iff hp hr).mp h⟩,
      fun ⟨⟨hp, hs⟩, hr, h⟩ ↦ ⟨⟨hp, hs⟩, hr, (caToNoAdjOneList_eq_self_iff hp hr).mpr h⟩⟩
  refine ⟨hca8, hno8, hfilt1, hcard1, hcard2, by rw [heq_f1, hcard1], by rw [heq_f2, hcard2],
    fun p hp ↦ ?_⟩
  have h := hpairs p hp
  exact ⟨⟨⟨p.1, fun hx ↦ h.1 _ hx, h.2.1⟩, (isCarlitzArndt_iff).mpr h.2.2.1⟩,
    ⟨⟨p.2, fun hx ↦ h.2.2.2.1 _ hx, h.2.2.2.2.1⟩, (isNoAdjOne_iff).mpr h.2.2.2.2.2.1⟩,
    rfl, rfl, Subtype.ext (Composition.ext h.2.2.2.2.2.2.1),
    Subtype.ext (Composition.ext h.2.2.2.2.2.2.2.1), h.2.2.2.2.2.2.2.2⟩

/-- One left-to-right scan step as described in the proof of `\label{without-11-bij}`: replaces the
leftmost odd-positioned triple `(a, 1, 1)` by `((a + 2)/2, (a + 2)/2)` if `a` is even or
`((a + 1)/2, (a + 1)/2, 1)` if `a` is odd. -/
def caToNoAdjOneLeftStepPaper : List ℕ → List ℕ
  | [] => []
  | [a] => [a]
  | a :: 1 :: 1 :: rest =>
    if a % 2 = 0 then (a + 2) / 2 :: (a + 2) / 2 :: rest
    else (a + 1) / 2 :: (a + 1) / 2 :: 1 :: rest
  | a :: b :: t => a :: b :: caToNoAdjOneLeftStepPaper t

theorem caToNoAdjOneLeftStepPaper_def (l : List ℕ) :
    caToNoAdjOneLeftStepPaper l = match l with
      | [] => [] | [a] => [a]
      | a :: 1 :: 1 :: rest =>
        if a % 2 = 0 then (a + 2) / 2 :: (a + 2) / 2 :: rest
        else (a + 1) / 2 :: (a + 1) / 2 :: 1 :: rest
      | a :: b :: t => a :: b :: caToNoAdjOneLeftStepPaper t := by
  rcases l with _ | ⟨a, _ | ⟨_ | _ | b, _ | ⟨_ | _ | c, rest⟩⟩⟩ <;> rfl

@[simp] theorem caToNoAdjOneLeftStepPaper_nil : caToNoAdjOneLeftStepPaper [] = [] := rfl
@[simp] theorem caToNoAdjOneLeftStepPaper_singleton (a : ℕ) :
    caToNoAdjOneLeftStepPaper [a] = [a] := rfl

/-- Counterexample showing that iterating the left-to-right forward scan
`caToNoAdjOneLeftStepPaper` from the proof of `\label{without-11-bij}` stabilizes at
`[2, 2, 2, 2, 1, 1]` on the valid composition `[2, 1, 1, 2, 2, 1, 1] : CarlitzArndt 10`, leaving
adjacent `1`s (`¬NoAdjOneList`), whereas the right-to-left map `carlitzArndtEquivNoAdjOne`
produces `[2, 2, 2, 2, 2] : NoAdjOneComposition 10`. -/
theorem without11_forward_left_scan_counterexample :
    ∃ (c : CarlitzArndt 10) (d : NoAdjOneComposition 10),
      c.1.blocks = [2, 1, 1, 2, 2, 1, 1] ∧ d.1.blocks = [2, 2, 2, 2, 2] ∧
      caToNoAdjOneLeftStepPaper c.1.blocks = [2, 2, 2, 2, 1, 1] ∧
      (∀ m : ℕ, 1 ≤ m → caToNoAdjOneLeftStepPaper^[m] c.1.blocks = [2, 2, 2, 2, 1, 1]) ∧
      ¬NoAdjOneList (caToNoAdjOneLeftStepPaper^[c.1.blocks.length] c.1.blocks) ∧
      carlitzArndtEquivNoAdjOne 10 c = d := by
  let c : CarlitzArndt 10 :=
    ⟨⟨[2, 1, 1, 2, 2, 1, 1], by decide, by decide⟩, (isCarlitzArndt_iff).mpr (by decide)⟩
  let d : NoAdjOneComposition 10 :=
    ⟨⟨[2, 2, 2, 2, 2], by decide, by decide⟩, (isNoAdjOne_iff).mpr (by decide)⟩
  have h1 : caToNoAdjOneLeftStepPaper [2, 1, 1, 2, 2, 1, 1] = [2, 2, 2, 2, 1, 1] := by decide
  have hfix : caToNoAdjOneLeftStepPaper [2, 2, 2, 2, 1, 1] = [2, 2, 2, 2, 1, 1] := by decide
  have hiter : ∀ m : ℕ, 1 ≤ m →
      caToNoAdjOneLeftStepPaper^[m] [2, 1, 1, 2, 2, 1, 1] = [2, 2, 2, 2, 1, 1] := by
    intro m hm
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
    induction k with
    | zero => simpa using h1
    | succ k ih =>
      rw [show k + 1 + 1 = (k + 1) + 1 from rfl, Function.iterate_succ_apply',
        ih (by omega), hfix]
  refine ⟨c, d, rfl, rfl, h1, hiter, ?_, Subtype.ext (Composition.ext (by decide))⟩
  rw [hiter c.1.blocks.length (by decide)]
  decide

end Papers.arxiv_2512_12354
