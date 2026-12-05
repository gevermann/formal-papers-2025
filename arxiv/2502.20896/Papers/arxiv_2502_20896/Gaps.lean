module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Dobler, Jakob Roithinger,
   "Layered Graph Drawing with Few Gaps and Few Crossings", arXiv:2502.20896,
   https://arxiv.org/abs/2502.20896. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Algorithms.Lean.TimeM
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Defs
public import Papers.arxiv_2502_20896.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Gaps, Side-Gap Permutations, Optimal Values, and Algorithm Interfaces

Formalization of gaps, side-gap permutations, optimal crossing counts for OSCM, OSCM-SG, and
OSCM-kG (Section 2, `main.tex:192-202`), and algorithm interfaces with dummy-independence
(Definition 1, `main.tex:246-248`) for `arXiv:2502.20896`.

## Main definitions

- `countTrueRuns`, `gapCount`, `IsGapInterval`, `IsSideGapMask`, `IsSideGapPerm`: maximal
  consecutive dummy runs (gaps) and side-gap permutations.
- `HasFeasibleKGaps`, `optOSCM`, `optOSCMSideGap`, `optOSCMKGaps`: feasibility and exact optimal
  crossing counts for OSCM, OSCM-SG, and OSCM-kG.
- `OSCMAlgorithm`, `OSCMSideGapAlgorithm`, `OSCMKGapsAlgorithm`, `IsDummyIndependent`:
  algorithm interfaces using `Cslib.Algorithms.Lean.TimeM`.
-/

public section

namespace Papers.arxiv_2502_20896

open Cslib.Algorithms.Lean

/-! ### Gaps and Side-Gap Permutations -/

/-- Auxiliary counter for maximal consecutive runs of `true` in a Boolean list, tracking whether
the immediately preceding element was `true`. -/
def countTrueRunsAux : Bool → List Bool → ℕ
  | _, [] => 0
  | false, true :: xs => 1 + countTrueRunsAux true xs
  | true, true :: xs => countTrueRunsAux true xs
  | _, false :: xs => countTrueRunsAux false xs

/-- Number of maximal consecutive runs of `true` in a Boolean mask `bs`. -/
def countTrueRuns (bs : List Bool) : ℕ :=
  countTrueRunsAux false bs

@[simp]
theorem countTrueRuns_nil : countTrueRuns [] = 0 := by rfl

theorem countTrueRunsAux_true_le_false (bs : List Bool) :
    countTrueRunsAux true bs ≤ countTrueRunsAux false bs := by
  cases bs with
  | nil => simp [countTrueRunsAux]
  | cons b xs =>
    cases b <;> simp [countTrueRunsAux]

theorem countTrueRunsAux_append_false (b : Bool) (xs ys : List Bool) :
    countTrueRunsAux b (xs ++ false :: ys) = countTrueRunsAux b xs + countTrueRuns ys := by
  induction xs generalizing b with
  | nil => simp [countTrueRuns, countTrueRunsAux]
  | cons a tl ih =>
    cases b <;> cases a <;> simp [countTrueRunsAux, ih, Nat.add_assoc]

/-- Splitting a Boolean mask at any `false` (real node) splits the gap count additively. -/
theorem countTrueRuns_append_false (xs ys : List Bool) :
    countTrueRuns (xs ++ false :: ys) = countTrueRuns xs + countTrueRuns ys :=
  countTrueRunsAux_append_false false xs ys

theorem countTrueRunsAux_append_le (b : Bool) (xs ys : List Bool) :
    countTrueRunsAux b (xs ++ ys) ≤ countTrueRunsAux b xs + countTrueRuns ys := by
  induction xs generalizing b with
  | nil =>
    cases b
    · simp [countTrueRuns, countTrueRunsAux]
    · simpa [countTrueRuns, countTrueRunsAux] using countTrueRunsAux_true_le_false ys
  | cons a tl ih =>
    cases b <;> cases a <;> simp only [List.cons_append, countTrueRunsAux]
    · exact ih false
    · have := ih true
      omega
    · exact ih false
    · exact ih true

/-- Subadditivity of `countTrueRuns` under list concatenation. -/
theorem countTrueRuns_append_le (xs ys : List Bool) :
    countTrueRuns (xs ++ ys) ≤ countTrueRuns xs + countTrueRuns ys :=
  countTrueRunsAux_append_le false xs ys

/-- A nonempty block of `true`s contributes exactly 1 run. -/
theorem countTrueRuns_replicate_true (k : ℕ) :
    countTrueRuns (List.replicate k true) = if k = 0 then 0 else 1 := by
  cases k with
  | zero => simp [countTrueRuns, countTrueRunsAux]
  | succ m =>
    have haux : ∀ n, countTrueRunsAux true (List.replicate n true) = 0 := by
      intro n
      induction n with
      | zero => rfl
      | succ t ih => simpa [List.replicate_succ, countTrueRunsAux] using ih
    simp [List.replicate_succ, countTrueRuns, countTrueRunsAux, haux]

/-- A block of `false`s contributes 0 runs. -/
theorem countTrueRuns_replicate_false (k : ℕ) :
    countTrueRuns (List.replicate k false) = 0 := by
  induction k with
  | zero => rfl
  | succ m ih => simpa [List.replicate_succ, countTrueRuns, countTrueRunsAux] using ih

/-- If `bs` has no `true`, `countTrueRuns bs = 0`. -/
theorem countTrueRuns_eq_zero_of_all_false {bs : List Bool} (h : ∀ b ∈ bs, b = false) :
    countTrueRuns bs = 0 := by
  have heq : bs = List.replicate bs.length false :=
    List.eq_replicate_iff.mpr ⟨rfl, h⟩
  rw [heq, countTrueRuns_replicate_false]

/-- If `bs` contains at least one `true`, `countTrueRuns bs ≥ 1`. -/
theorem one_le_countTrueRuns_of_mem_true {bs : List Bool} (h : true ∈ bs) :
    1 ≤ countTrueRuns bs := by
  suffices ∀ b, (b = false → 1 ≤ countTrueRunsAux b bs) by exact this false rfl
  induction bs with
  | nil => simp at h
  | cons a tl ih =>
    intro b hb
    subst hb
    cases a
    · simp only [countTrueRunsAux]
      have htl : true ∈ tl := by simpa using h
      exact ih htl false rfl
    · simp only [countTrueRunsAux]
      omega

private theorem countTrueRunsAux_eq_card_starts (b : Bool) (bs : List Bool) :
    countTrueRunsAux b bs =
      (Finset.univ.filter (fun i : Fin bs.length ↦
        bs[i.1]'i.2 = true ∧
          (if h : 0 < i.1 then bs[i.1 - 1]'(by omega) = false else b = false))).card := by
  induction bs generalizing b with
  | nil =>
    simp [countTrueRunsAux]
  | cons a tl ih =>
    let P : Fin (a :: tl).length → Prop := fun i ↦
      (a :: tl)[i.1]'i.2 = true ∧
        (if h : 0 < i.1 then (a :: tl)[i.1 - 1]'(by omega) = false else b = false)
    let Q : Fin tl.length → Prop := fun j ↦
      tl[j.1]'j.2 = true ∧
        (if h : 0 < j.1 then tl[j.1 - 1]'(by omega) = false else a = false)
    have hsplit :
        (Finset.univ.filter P).card =
          (if P ⟨0, by simp⟩ then 1 else 0) + (Finset.univ.filter Q).card := by
      have hcard_pos :
          ((Finset.univ.filter P).filter (fun i : Fin (a :: tl).length ↦ 0 < i.1)).card =
          (Finset.univ.filter Q).card := by
        refine Finset.card_bij
          (fun i hi ↦ (⟨i.1 - 1, by
            have hpos : 0 < i.1 := (Finset.mem_filter.mp hi).2
            have hi2 := i.2
            simp only [List.length_cons] at hi2
            omega⟩ : Fin tl.length)) ?_ ?_ ?_
        · intro i hi
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
          rcases hi with ⟨hPi, hpos⟩
          rcases hPi with ⟨h1, h2⟩
          simp only [hpos, ↓reduceDIte] at h2
          rcases i with ⟨iv, hiv⟩
          cases iv with
          | zero => simp at hpos
          | succ k =>
            simp only [Nat.add_sub_cancel, List.getElem_cons_succ] at h1 h2 ⊢
            refine ⟨h1, ?_⟩
            cases k with
            | zero => simpa using h2
            | succ m => simpa using h2
        · intro i₁ hi₁ i₂ hi₂ heq
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi₁ hi₂
          have h1 := hi₁.2
          have h2 := hi₂.2
          have hv : i₁.1 - 1 = i₂.1 - 1 := congrArg Fin.val heq
          ext
          omega
        · intro j hj
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
          refine ⟨⟨j.1 + 1, by simp [j.2]⟩, ?_, by ext; simp⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨⟨?_, ?_⟩, Nat.succ_pos _⟩
          · simpa using hj.1
          · simp only [Nat.succ_pos, ↓reduceDIte, Nat.add_sub_cancel]
            rcases j with ⟨jv, hjv⟩
            cases jv with
            | zero => simpa using hj.2
            | succ m => simpa using hj.2
      have hpart := Finset.card_filter_add_card_filter_not (s := Finset.univ.filter P)
        (fun i : Fin (a :: tl).length ↦ 0 < i.1)
      let z : Fin (a :: tl).length := ⟨0, by simp⟩
      have hcard_zero :
          ((Finset.univ.filter P).filter (fun i : Fin (a :: tl).length ↦ ¬0 < i.1)).card =
          if P z then 1 else 0 := by
        by_cases h0 : P z
        · have heq : (Finset.univ.filter P).filter (fun i : Fin (a :: tl).length ↦ ¬0 < i.1) =
              {z} := by
            ext i
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
            constructor
            · rintro ⟨_, hle⟩
              ext
              dsimp only [z]
              omega
            · rintro rfl
              exact ⟨h0, by simp [z]⟩
          rw [heq, Finset.card_singleton, ite_eq_left_of_eq_true _ _ (eq_true h0)]
        · have heq : (Finset.univ.filter P).filter (fun i : Fin (a :: tl).length ↦ ¬0 < i.1) =
              ∅ := by
            ext i
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
              iff_false, not_and, not_lt, Nat.le_zero]
            intro hPi hi0
            have hi_eq : i = z := Fin.ext hi0
            rw [hi_eq] at hPi
            exact h0 hPi
          rw [heq, Finset.card_empty, ite_eq_right_of_eq_false _ _ (eq_false h0)]
      dsimp only [z] at hcard_zero
      omega
    rw [hsplit, ← ih a]
    cases b <;> cases a <;> simp [P, countTrueRunsAux]

/-- Exact characterization of `countTrueRuns` as the number of run-starting positions:
indices `i` where `bs[i] = true` and either `i = 0` or `bs[i - 1] = false`. -/
theorem countTrueRuns_eq_card_starts (bs : List Bool) :
    countTrueRuns bs =
      (Finset.univ.filter (fun i : Fin bs.length ↦
        bs[i.1]'i.2 = true ∧ (∀ (h : 0 < i.1), bs[i.1 - 1]'(by omega) = false))).card := by
  rw [countTrueRuns, countTrueRunsAux_eq_card_starts false bs]
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  by_cases h : 0 < i.1 <;> simp [h]

/-- Equation lemma: prepending `false` does not change `countTrueRuns`. -/
@[simp]
theorem countTrueRuns_cons_false (tl : List Bool) :
    countTrueRuns (false :: tl) = countTrueRuns tl := by
  rfl

/-- Equation lemma: a single `true` forms `1` run. -/
@[simp]
theorem countTrueRuns_singleton_true : countTrueRuns [true] = 1 := by
  rfl

/-- Equation lemma: `true :: false :: tl` starts a new run before `tl`. -/
@[simp]
theorem countTrueRuns_cons_true_false (tl : List Bool) :
    countTrueRuns (true :: false :: tl) = 1 + countTrueRuns tl := by
  rfl

/-- Equation lemma: consecutive leading `true` entries belong to the same run. -/
@[simp]
theorem countTrueRuns_cons_true_true (tl : List Bool) :
    countTrueRuns (true :: true :: tl) = countTrueRuns (true :: tl) := by
  simp [countTrueRuns, countTrueRunsAux]

/-- A maximal consecutive run `[l, r]` of `true`s (dummy nodes) in a Boolean mask `bs`
(Section 2, `main.tex:194`). -/
def IsGapInterval (bs : List Bool) (l r : ℕ) : Prop :=
  ∃ hlr : l ≤ r,
    ∃ hr : r < bs.length,
      (∀ i (hi : i < bs.length), l ≤ i → i ≤ r → bs[i]'hi = true) ∧
      (∀ (hl : 0 < l), bs[l - 1]'(by omega) = false) ∧
      (∀ (hr' : r + 1 < bs.length), bs[r + 1]'hr' = false)

/-- Characterization of `IsGapInterval`. -/
theorem isGapInterval_iff (bs : List Bool) (l r : ℕ) :
    IsGapInterval bs l r ↔
      ∃ hlr : l ≤ r,
        ∃ hr : r < bs.length,
          (∀ i (hi : i < bs.length), l ≤ i → i ≤ r → bs[i]'hi = true) ∧
          (∀ (hl : 0 < l), bs[l - 1]'(by omega) = false) ∧
          (∀ (hr' : r + 1 < bs.length), bs[r + 1]'hr' = false) :=
  Iff.rfl

/-- A Boolean mask satisfies the side-gap condition if every maximal consecutive run of dummy nodes
contains either the leftmost or rightmost node of the layer (Section 1 `main.tex:143`, Section 2
`main.tex:194`, Section 3 `main.tex:232-236`). -/
def IsSideGapMask (bs : List Bool) : Prop :=
  ∀ l r, IsGapInterval bs l r → l = 0 ∨ r + 1 = bs.length

/-- Characterization of `IsSideGapMask`: no `true` appears strictly between two `false`s. -/
theorem isSideGapMask_iff_no_false_true_false (bs : List Bool) :
    IsSideGapMask bs ↔
      ∀ i j k (hi : i < j) (hj : j < k) (hk : k < bs.length),
        ¬(bs[i]'(by omega) = false ∧ bs[j]'(by omega) = true ∧ bs[k]'hk = false) := by
  constructor
  · intro hsg i j k hi hj hk ⟨hbi, hbj, hbk⟩
    let S_l := (Finset.range (j + 1)).filter
      (fun l ↦ ∀ m (hm : m < bs.length), l ≤ m → m ≤ j → bs[m]'hm = true)
    have hj_mem_l : j ∈ S_l := by
      simp only [S_l, Finset.mem_filter, Finset.mem_range]
      refine ⟨by omega, fun m hm h1 h2 ↦ ?_⟩
      have hm_eq : m = j := by omega
      subst hm_eq
      exact hbj
    let l := S_l.min' ⟨j, hj_mem_l⟩
    have hl_mem : l ∈ S_l := Finset.min'_mem S_l ⟨j, hj_mem_l⟩
    have hl_spec := (Finset.mem_filter.mp hl_mem).2
    have hl_le_j : l ≤ j := by
      have := (Finset.mem_filter.mp hl_mem).1
      rw [Finset.mem_range] at this
      omega
    have hi_lt_l : i < l := by
      by_contra hle
      have htrue := hl_spec i (by omega) (by omega) (by omega)
      rw [hbi] at htrue
      exact Bool.false_ne_true htrue
    have hl_prev : bs[l - 1]'(by omega) = false := by
      by_contra hne
      have htrue : bs[l - 1]'(by omega) = true := Bool.eq_true_of_not_eq_false hne
      have hl1_mem : l - 1 ∈ S_l := by
        simp only [S_l, Finset.mem_filter, Finset.mem_range]
        refine ⟨by omega, fun m hm h1 h2 ↦ ?_⟩
        by_cases hm_eq : m = l - 1
        · subst hm_eq; exact htrue
        · exact hl_spec m hm (by omega) h2
      have := Finset.min'_le S_l (l - 1) hl1_mem
      omega
    let S_r := (Finset.range bs.length).filter
      (fun r ↦ j ≤ r ∧ ∀ m (hm : m < bs.length), j ≤ m → m ≤ r → bs[m]'hm = true)
    have hj_mem_r : j ∈ S_r := by
      simp only [S_r, Finset.mem_filter, Finset.mem_range]
      refine ⟨by omega, le_rfl, fun m hm h1 h2 ↦ ?_⟩
      have hm_eq : m = j := by omega
      subst hm_eq
      exact hbj
    let r := S_r.max' ⟨j, hj_mem_r⟩
    have hr_mem : r ∈ S_r := Finset.max'_mem S_r ⟨j, hj_mem_r⟩
    have hr_lt : r < bs.length := Finset.mem_range.mp (Finset.mem_filter.mp hr_mem).1
    have hj_le_r : j ≤ r := (Finset.mem_filter.mp hr_mem).2.1
    have hr_spec := (Finset.mem_filter.mp hr_mem).2.2
    have hr_lt_k : r < k := by
      by_contra hle
      have htrue := hr_spec k hk (by omega) (by omega)
      rw [hbk] at htrue
      exact Bool.false_ne_true htrue
    have hr_next : ∀ (hr' : r + 1 < bs.length), bs[r + 1]'hr' = false := by
      intro hr'
      by_contra hne
      have htrue : bs[r + 1]'hr' = true := Bool.eq_true_of_not_eq_false hne
      have hr1_mem : r + 1 ∈ S_r := by
        simp only [S_r, Finset.mem_filter, Finset.mem_range]
        refine ⟨hr', by omega, fun m hm h1 h2 ↦ ?_⟩
        by_cases hm_eq : m = r + 1
        · subst hm_eq; exact htrue
        · exact hr_spec m hm h1 (by omega)
      have := Finset.le_max' S_r (r + 1) hr1_mem
      omega
    have hgap : IsGapInterval bs l r := by
      refine ⟨by omega, hr_lt, ?_, ?_, hr_next⟩
      · intro m hm hlm hmr
        by_cases hmj : m ≤ j
        · exact hl_spec m hm hlm hmj
        · exact hr_spec m hm (by omega) hmr
      · intro _
        exact hl_prev
    rcases hsg l r hgap with hl0 | hr_end
    · omega
    · omega
  · intro hno l r ⟨hlr, hr_lt, hall, hprev, hnext⟩
    by_contra hnot
    push Not at hnot
    rcases hnot with ⟨hl0, hr_end⟩
    have hl_pos : 0 < l := Nat.pos_of_ne_zero hl0
    have hr_next_lt : r + 1 < bs.length := by omega
    exact hno (l - 1) l (r + 1) (by omega) (by omega) hr_next_lt
      ⟨hprev hl_pos, hall l (by omega) le_rfl hlr, hnext hr_next_lt⟩

/-- Side-gap masks are precisely those of the form `true^a ++ false^b ++ true^c`. -/
theorem isSideGapMask_iff_exists_replicate (bs : List Bool) :
    IsSideGapMask bs ↔
      ∃ a b c : ℕ,
        bs = List.replicate a true ++ List.replicate b false ++ List.replicate c true := by
  rw [isSideGapMask_iff_no_false_true_false]
  constructor
  · intro hno
    let F := (Finset.range bs.length).filter (fun i ↦ ∃ hi : i < bs.length, bs[i]'hi = false)
    by_cases hF : F.Nonempty
    · let a := F.min' hF
      let r := F.max' hF
      have ha_mem : a ∈ F := Finset.min'_mem F hF
      have hr_mem : r ∈ F := Finset.max'_mem F hF
      have ha_lt : a < bs.length := Finset.mem_range.mp (Finset.mem_filter.mp ha_mem).1
      have hr_lt : r < bs.length := Finset.mem_range.mp (Finset.mem_filter.mp hr_mem).1
      have ha_false : bs[a]'ha_lt = false := by
        rcases (Finset.mem_filter.mp ha_mem).2 with ⟨_, h⟩
        exact h
      have hr_false : bs[r]'hr_lt = false := by
        rcases (Finset.mem_filter.mp hr_mem).2 with ⟨_, h⟩
        exact h
      have ha_le_r : a ≤ r := Finset.min'_le F r hr_mem
      refine ⟨a, r - a + 1, bs.length - (r + 1), ?_⟩
      apply List.ext_getElem
      · simp
        omega
      · intro i hi₁ hi₂
        by_cases hia : i < a
        · have hbi : bs[i]'hi₁ = true := by
            by_contra hne
            have hfalse : bs[i]'hi₁ = false := Bool.eq_false_iff.mpr hne
            have hi_mem : i ∈ F := by
              simp only [F, Finset.mem_filter, Finset.mem_range]
              exact ⟨hi₁, hi₁, hfalse⟩
            have := Finset.min'_le F i hi_mem
            omega
          rw [hbi]
          have : i < (List.replicate a true ++ List.replicate (r - a + 1) false).length := by
            simp; omega
          rw [List.getElem_append_left this, List.getElem_append_left (by simp [hia])]
          simp
        · by_cases hir : i ≤ r
          · have hbi : bs[i]'hi₁ = false := by
              by_cases hia' : i = a
              · subst hia'; exact ha_false
              · by_cases hir' : i = r
                · subst hir'; exact hr_false
                · by_contra hne
                  have htrue : bs[i]'hi₁ = true := Bool.eq_true_of_not_eq_false hne
                  exact hno a i r (by omega) (by omega) hr_lt ⟨ha_false, htrue, hr_false⟩
            rw [hbi]
            have hlt1 : i < (List.replicate a true ++ List.replicate (r - a + 1) false).length := by
              simp; omega
            rw [List.getElem_append_left hlt1, List.getElem_append_right (by simp; omega)]
            simp
          · have hbi : bs[i]'hi₁ = true := by
              by_contra hne
              have hfalse : bs[i]'hi₁ = false := Bool.eq_false_iff.mpr hne
              have hi_mem : i ∈ F := by
                simp only [F, Finset.mem_filter, Finset.mem_range]
                exact ⟨hi₁, hi₁, hfalse⟩
              have := Finset.le_max' F i hi_mem
              omega
            rw [hbi]
            rw [List.getElem_append_right (by simp; omega)]
            simp
    · refine ⟨bs.length, 0, 0, ?_⟩
      apply List.ext_getElem
      · simp
      · intro i hi₁ hi₂
        have hbi : bs[i]'hi₁ = true := by
          by_contra hne
          have hfalse : bs[i]'hi₁ = false := Bool.eq_false_iff.mpr hne
          have hi_mem : i ∈ F := by
            simp only [F, Finset.mem_filter, Finset.mem_range]
            exact ⟨hi₁, hi₁, hfalse⟩
          exact hF ⟨i, hi_mem⟩
        simp [hbi]
  · rintro ⟨a, b, c, rfl⟩ i j k hi hj hk ⟨hbi, hbj, hbk⟩
    have hfalse_bounds : ∀ t (ht : t < (List.replicate a true ++ List.replicate b false ++
        List.replicate c true).length),
        (List.replicate a true ++ List.replicate b false ++ List.replicate c true)[t]'ht = false →
        a ≤ t ∧ t < a + b := by
      intro t ht hval
      by_cases hta : t < a
      · have h1 : t < (List.replicate a true ++ List.replicate b false).length := by simp; omega
        rw [List.getElem_append_left h1, List.getElem_append_left (by simp [hta])] at hval
        simp at hval
      · by_cases htab : t < a + b
        · exact ⟨by omega, htab⟩
        · rw [List.getElem_append_right (by simp; omega)] at hval
          simp at hval
    have hbi_b := hfalse_bounds i (by omega) hbi
    have hbk_b := hfalse_bounds k hk hbk
    have hj_lt : j < (List.replicate a true ++ List.replicate b false).length := by simp; omega
    rw [List.getElem_append_left hj_lt, List.getElem_append_right (by simp; omega)] at hbj
    simp at hbj

/-- Number of gaps `gaps(π₂)` in a layer-2 permutation `π₂` (Section 2, `main.tex:194`). -/
def gapCount {V₂ : Type*} [Fintype V₂] (isDummy : V₂ → Bool) (π₂ : PermList V₂) : ℕ :=
  countTrueRuns (π₂.toList.map isDummy)

/-- Formula for `gapCount` in terms of `countTrueRuns`. -/
theorem gapCount_eq {V₂ : Type*} [Fintype V₂] (isDummy : V₂ → Bool) (π₂ : PermList V₂) :
    gapCount isDummy π₂ = countTrueRuns (π₂.toList.map isDummy) := by
  rfl

/-- Side-gap permutation predicate: every gap of `π₂` is a side gap (Section 2, `main.tex:194`). -/
def IsSideGapPerm {V₂ : Type*} [Fintype V₂] (isDummy : V₂ → Bool) (π₂ : PermList V₂) : Prop :=
  IsSideGapMask (π₂.toList.map isDummy)

/-- Characterization of `IsSideGapPerm` via `IsSideGapMask`. -/
theorem isSideGapPerm_iff_mask {V₂ : Type*} [Fintype V₂] (isDummy : V₂ → Bool)
    (π₂ : PermList V₂) :
    IsSideGapPerm isDummy π₂ ↔ IsSideGapMask (π₂.toList.map isDummy) :=
  Iff.rfl

/-- Swapping two dummy nodes preserves `gapCount`. -/
theorem gapCount_swap_dummy {V₂ : Type*} [Fintype V₂] [DecidableEq V₂]
    (isDummy : V₂ → Bool) (π₂ : PermList V₂) {u v : V₂}
    (hu : isDummy u = true) (hv : isDummy v = true) :
    gapCount isDummy (π₂.swap u v) = gapCount isDummy π₂ := by
  unfold gapCount
  rw [π₂.swap_map_eq_of_eq (hu.trans hv.symm)]

/-- Swapping two dummy nodes preserves `IsSideGapPerm`. -/
theorem isSideGapPerm_swap_dummy {V₂ : Type*} [Fintype V₂] [DecidableEq V₂]
    (isDummy : V₂ → Bool) (π₂ : PermList V₂) {u v : V₂}
    (hu : isDummy u = true) (hv : isDummy v = true) :
    IsSideGapPerm isDummy (π₂.swap u v) ↔ IsSideGapPerm isDummy π₂ := by
  unfold IsSideGapPerm
  rw [π₂.swap_map_eq_of_eq (hu.trans hv.symm)]

/-- A permutation is a side-gap permutation iff it decomposes as `D_L ++ R ++ D_R` with `D_L, D_R`
consisting of dummy nodes and `R` of real nodes (Section 3, `main.tex:232-236`). -/
theorem isSideGapPerm_iff_exists_split {V₂ : Type*} [Fintype V₂]
    (isDummy : V₂ → Bool) (π₂ : PermList V₂) :
    IsSideGapPerm isDummy π₂ ↔
      ∃ D_L R D_R : List V₂,
        π₂.toList = D_L ++ R ++ D_R ∧
        (∀ v ∈ D_L, isDummy v = true) ∧
        (∀ v ∈ R, isDummy v = false) ∧
        (∀ v ∈ D_R, isDummy v = true) := by
  unfold IsSideGapPerm
  rw [isSideGapMask_iff_exists_replicate]
  constructor
  · rintro ⟨a, b, c, hmap⟩
    have hlen : π₂.toList.length = a + b + c := by
      have := congrArg List.length hmap
      simp only [List.length_map, List.length_append, List.length_replicate] at this
      omega
    let D_L := π₂.toList.take a
    let R := (π₂.toList.drop a).take b
    let D_R := π₂.toList.drop (a + b)
    refine ⟨D_L, R, D_R, ?_, ?_, ?_, ?_⟩
    · have h1 : π₂.toList = π₂.toList.take (a + b) ++ π₂.toList.drop (a + b) :=
        (List.take_append_drop (a + b) π₂.toList).symm
      have h2 : π₂.toList.take (a + b) = D_L ++ R := by
        dsimp only [D_L, R]
        rw [← List.take_append_drop a (π₂.toList.take (a + b))]
        congr 1
        · rw [List.take_take, Nat.min_eq_left (Nat.le_add_right a b)]
        · rw [List.drop_take, Nat.add_sub_cancel_left]
      rw [← h2, ← h1]
    · intro v hv
      have hmap_L : D_L.map isDummy = List.replicate a true := by
        dsimp only [D_L]
        rw [List.map_take, hmap, List.append_assoc, List.take_left' (by simp)]
      have hmem : isDummy v ∈ List.replicate a true := by
        rw [← hmap_L]
        exact List.mem_map_of_mem hv
      exact List.eq_of_mem_replicate hmem
    · intro v hv
      have hmap_R : R.map isDummy = List.replicate b false := by
        dsimp only [R]
        rw [List.map_take, List.map_drop, hmap, List.append_assoc,
          List.drop_left' (by simp), List.take_left' (by simp)]
      have hmem : isDummy v ∈ List.replicate b false := by
        rw [← hmap_R]
        exact List.mem_map_of_mem hv
      exact List.eq_of_mem_replicate hmem
    · intro v hv
      have hmap_R : D_R.map isDummy = List.replicate c true := by
        dsimp only [D_R]
        rw [List.map_drop, hmap, List.drop_left' (by simp)]
      have hmem : isDummy v ∈ List.replicate c true := by
        rw [← hmap_R]
        exact List.mem_map_of_mem hv
      exact List.eq_of_mem_replicate hmem
  · rintro ⟨D_L, R, D_R, hsplit, hDL, hR, hDR⟩
    refine ⟨D_L.length, R.length, D_R.length, ?_⟩
    rw [hsplit, List.map_append, List.map_append]
    congr 1
    · congr 1
      · exact List.eq_replicate_iff.mpr ⟨by simp, fun b hb ↦ by
          rcases List.mem_map.mp hb with ⟨v, hv, rfl⟩; exact hDL v hv⟩
      · exact List.eq_replicate_iff.mpr ⟨by simp, fun b hb ↦ by
          rcases List.mem_map.mp hb with ⟨v, hv, rfl⟩; exact hR v hv⟩
    · exact List.eq_replicate_iff.mpr ⟨by simp, fun b hb ↦ by
        rcases List.mem_map.mp hb with ⟨v, hv, rfl⟩; exact hDR v hv⟩

/-- Every side-gap permutation has at most 2 gaps. -/
theorem gapCount_le_two_of_isSideGapPerm {V₂ : Type*} [Fintype V₂]
    (isDummy : V₂ → Bool) {π₂ : PermList V₂} (h : IsSideGapPerm isDummy π₂) :
    gapCount isDummy π₂ ≤ 2 := by
  unfold gapCount
  rcases (isSideGapMask_iff_exists_replicate _).mp h with ⟨a, b, c, hmap⟩
  rw [hmap]
  calc
    countTrueRuns (List.replicate a true ++ List.replicate b false ++ List.replicate c true)
      ≤ countTrueRuns (List.replicate a true ++ List.replicate b false) +
          countTrueRuns (List.replicate c true) := countTrueRuns_append_le _ _
    _ ≤ countTrueRuns (List.replicate a true) + countTrueRuns (List.replicate b false) +
          countTrueRuns (List.replicate c true) := by
        gcongr
        exact countTrueRuns_append_le _ _
    _ ≤ 1 + 0 + 1 := by
        rw [countTrueRuns_replicate_true, countTrueRuns_replicate_false,
          countTrueRuns_replicate_true]
        split_ifs <;> omega
    _ = 2 := by norm_num

/-- Every finite top layer admits a side-gap permutation (placing all dummy nodes on the left). -/
theorem exists_isSideGapPerm {V₂ : Type*} [Fintype V₂] (isDummy : V₂ → Bool) :
    ∃ π₂ : PermList V₂, IsSideGapPerm isDummy π₂ := by
  classical
  obtain ⟨π₀⟩ := (inferInstance : Nonempty (PermList V₂))
  let D := π₀.toList.filter (fun v ↦ isDummy v)
  let R := π₀.toList.filter (fun v ↦ !isDummy v)
  have hnodup : (D ++ R).Nodup := by
    rw [List.nodup_append]
    refine ⟨π₀.nodup.filter _, π₀.nodup.filter _, ?_⟩
    intro a ha b hb heq
    subst heq
    simp only [D, R, List.mem_filter] at ha hb
    rw [ha.2] at hb
    simp at hb
  have hcomp : ∀ v : V₂, v ∈ D ++ R := by
    intro v
    rw [List.mem_append]
    cases hd : isDummy v
    · exact Or.inr (List.mem_filter.mpr ⟨π₀.complete v, by simp [hd]⟩)
    · exact Or.inl (List.mem_filter.mpr ⟨π₀.complete v, by simp [hd]⟩)
  refine ⟨⟨D ++ R, hnodup, hcomp⟩, ?_⟩
  rw [isSideGapPerm_iff_exists_split]
  refine ⟨D, R, [], by simp, ?_, ?_, by simp⟩
  · intro v hv
    exact (List.mem_filter.mp hv).2
  · intro v hv
    have := (List.mem_filter.mp hv).2
    simpa using this

/-- Feasibility of `OSCM-kG`: there exists a permutation of `V₂` with at most `k` gaps. -/
def HasFeasibleKGaps {V₂ : Type*} [Fintype V₂] (isDummy : V₂ → Bool) (k : ℕ) : Prop :=
  ∃ π₂ : PermList V₂, gapCount isDummy π₂ ≤ k

/-- `OSCM-kG` is feasible iff either `k ≥ 1` or there are no dummy nodes. -/
theorem hasFeasibleKGaps_iff {V₂ : Type*} [Fintype V₂] (isDummy : V₂ → Bool) (k : ℕ) :
    HasFeasibleKGaps isDummy k ↔ 1 ≤ k ∨ ∀ v : V₂, isDummy v = false := by
  constructor
  · rintro ⟨π₂, hle⟩
    by_cases hk : 1 ≤ k
    · exact Or.inl hk
    · right
      intro v
      by_contra hne
      have hv : isDummy v = true := Bool.eq_true_of_not_eq_false hne
      have hmem : true ∈ π₂.toList.map isDummy := List.mem_map.mpr ⟨v, π₂.complete v, hv⟩
      have h1 : 1 ≤ gapCount isDummy π₂ := one_le_countTrueRuns_of_mem_true hmem
      omega
  · intro h
    obtain ⟨π₀⟩ := (inferInstance : Nonempty (PermList V₂))
    rcases h with hk | hall
    · let D := π₀.toList.filter (fun v ↦ isDummy v)
      let R := π₀.toList.filter (fun v ↦ !isDummy v)
      have hnodup : (D ++ R).Nodup := by
        rw [List.nodup_append]
        refine ⟨π₀.nodup.filter _, π₀.nodup.filter _, ?_⟩
        intro a ha b hb heq
        subst heq
        simp only [D, R, List.mem_filter] at ha hb
        rw [ha.2] at hb
        simp at hb
      have hcomp : ∀ v : V₂, v ∈ D ++ R := by
        intro v
        rw [List.mem_append]
        cases hd : isDummy v
        · exact Or.inr (List.mem_filter.mpr ⟨π₀.complete v, by simp [hd]⟩)
        · exact Or.inl (List.mem_filter.mpr ⟨π₀.complete v, by simp [hd]⟩)
      refine ⟨⟨D ++ R, hnodup, hcomp⟩, ?_⟩
      unfold gapCount
      rw [List.map_append]
      have hD : D.map isDummy = List.replicate D.length true :=
        List.eq_replicate_iff.mpr ⟨by simp, fun b hb ↦ by
          rcases List.mem_map.mp hb with ⟨v, hv, rfl⟩; exact (List.mem_filter.mp hv).2⟩
      have hR : R.map isDummy = List.replicate R.length false :=
        List.eq_replicate_iff.mpr ⟨by simp, fun b hb ↦ by
          rcases List.mem_map.mp hb with ⟨v, hv, rfl⟩
          have := (List.mem_filter.mp hv).2; simpa using this⟩
      rw [hD, hR]
      calc
        countTrueRuns (List.replicate D.length true ++ List.replicate R.length false)
          ≤ countTrueRuns (List.replicate D.length true) +
              countTrueRuns (List.replicate R.length false) := countTrueRuns_append_le _ _
        _ ≤ 1 + 0 := by
            rw [countTrueRuns_replicate_true, countTrueRuns_replicate_false]
            split_ifs <;> omega
        _ ≤ k := hk
    · refine ⟨π₀, ?_⟩
      unfold gapCount
      have h0 : countTrueRuns (π₀.toList.map isDummy) = 0 :=
        countTrueRuns_eq_zero_of_all_false fun b hb ↦ by
          rcases List.mem_map.mp hb with ⟨v, _, rfl⟩
          exact hall v
      omega

/-! ### Optimal Crossing Counts -/

section OptimalValues

variable {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂] [DecidableEq V₁] [DecidableEq V₂]

/-- Minimum crossing count for classic OSCM (`main.tex:188`). -/
noncomputable def optOSCM (G : TwoLayerGraph V₁ V₂) (π₁ : PermList V₁) : ℕ :=
  (Finset.univ.image (fun π₂ : PermList V₂ ↦ crossings G π₁ π₂)).min'
    (Finset.univ_nonempty.image _)

theorem optOSCM_le (G : TwoLayerGraph V₁ V₂) (π₁ : PermList V₁) (π₂ : PermList V₂) :
    optOSCM G π₁ ≤ crossings G π₁ π₂ :=
  Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ π₂))

theorem exists_optOSCM (G : TwoLayerGraph V₁ V₂) (π₁ : PermList V₁) :
    ∃ π₂ : PermList V₂, crossings G π₁ π₂ = optOSCM G π₁ := by
  have hmem := Finset.min'_mem
    (Finset.univ.image (fun π₂ : PermList V₂ ↦ crossings G π₁ π₂))
    (Finset.univ_nonempty.image _)
  rcases Finset.mem_image.mp hmem with ⟨π₂, _, h⟩
  exact ⟨π₂, h⟩

/-- Minimum crossing count for OSCM-SG (Problem 1, `main.tex:196-198`). -/
noncomputable def optOSCMSideGap (G : TwoLayerGraph V₁ V₂) (isDummy : V₂ → Bool)
    (π₁ : PermList V₁) : ℕ := by
  classical
  have hne : (Finset.univ.filter (fun π₂ : PermList V₂ ↦ IsSideGapPerm isDummy π₂)).Nonempty := by
    rcases exists_isSideGapPerm isDummy with ⟨π₂, hπ₂⟩
    exact ⟨π₂, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hπ₂⟩⟩
  exact ((Finset.univ.filter (fun π₂ : PermList V₂ ↦ IsSideGapPerm isDummy π₂)).image
    (fun π₂ ↦ crossings G π₁ π₂)).min' (hne.image _)

theorem optOSCMSideGap_le (G : TwoLayerGraph V₁ V₂) (isDummy : V₂ → Bool)
    (π₁ : PermList V₁) {π₂ : PermList V₂} (hsg : IsSideGapPerm isDummy π₂) :
    optOSCMSideGap G isDummy π₁ ≤ crossings G π₁ π₂ := by
  classical
  unfold optOSCMSideGap
  apply Finset.min'_le
  exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsg⟩)

theorem exists_optOSCMSideGap (G : TwoLayerGraph V₁ V₂) (isDummy : V₂ → Bool)
    (π₁ : PermList V₁) :
    ∃ π₂ : PermList V₂, IsSideGapPerm isDummy π₂ ∧
      crossings G π₁ π₂ = optOSCMSideGap G isDummy π₁ := by
  classical
  have hne : (Finset.univ.filter (fun π₂ : PermList V₂ ↦ IsSideGapPerm isDummy π₂)).Nonempty := by
    rcases exists_isSideGapPerm isDummy with ⟨π₂, hπ₂⟩
    exact ⟨π₂, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hπ₂⟩⟩
  have hmem := Finset.min'_mem
    ((Finset.univ.filter (fun π₂ : PermList V₂ ↦ IsSideGapPerm isDummy π₂)).image
      (fun π₂ ↦ crossings G π₁ π₂))
    (hne.image _)
  rcases Finset.mem_image.mp hmem with ⟨π₂, hπ₂_mem, hcr⟩
  exact ⟨π₂, (Finset.mem_filter.mp hπ₂_mem).2, hcr⟩

/-- Minimum crossing count for OSCM-kG when feasible (Problem 2, `main.tex:199-201`). -/
noncomputable def optOSCMKGaps (G : TwoLayerGraph V₁ V₂) (isDummy : V₂ → Bool)
    (π₁ : PermList V₁) (k : ℕ) (hfeas : HasFeasibleKGaps isDummy k) : ℕ := by
  have hne : (Finset.univ.filter (fun π₂ : PermList V₂ ↦ gapCount isDummy π₂ ≤ k)).Nonempty := by
    rcases hfeas with ⟨π₂, hle⟩
    exact ⟨π₂, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩⟩
  exact ((Finset.univ.filter (fun π₂ : PermList V₂ ↦ gapCount isDummy π₂ ≤ k)).image
    (fun π₂ ↦ crossings G π₁ π₂)).min' (hne.image _)

theorem optOSCMKGaps_le (G : TwoLayerGraph V₁ V₂) (isDummy : V₂ → Bool)
    (π₁ : PermList V₁) (k : ℕ) (hfeas : HasFeasibleKGaps isDummy k)
    {π₂ : PermList V₂} (hle : gapCount isDummy π₂ ≤ k) :
    optOSCMKGaps G isDummy π₁ k hfeas ≤ crossings G π₁ π₂ := by
  unfold optOSCMKGaps
  apply Finset.min'_le
  exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩)

theorem exists_optOSCMKGaps (G : TwoLayerGraph V₁ V₂) (isDummy : V₂ → Bool)
    (π₁ : PermList V₁) (k : ℕ) (hfeas : HasFeasibleKGaps isDummy k) :
    ∃ π₂ : PermList V₂, gapCount isDummy π₂ ≤ k ∧
      crossings G π₁ π₂ = optOSCMKGaps G isDummy π₁ k hfeas := by
  have hne : (Finset.univ.filter (fun π₂ : PermList V₂ ↦ gapCount isDummy π₂ ≤ k)).Nonempty := by
    rcases hfeas with ⟨π₂, hle⟩
    exact ⟨π₂, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩⟩
  have hmem := Finset.min'_mem
    ((Finset.univ.filter (fun π₂ : PermList V₂ ↦ gapCount isDummy π₂ ≤ k)).image
      (fun π₂ ↦ crossings G π₁ π₂))
    (hne.image _)
  rcases Finset.mem_image.mp hmem with ⟨π₂, hπ₂_mem, hcr⟩
  exact ⟨π₂, (Finset.mem_filter.mp hπ₂_mem).2, hcr⟩

end OptimalValues

/-! ### Algorithm Interfaces, Approximation Ratios, and Dummy-Independence -/

/-- An OSCM algorithm taking a finite two-layer graph `(G, π₁)` and returning a permutation of
`Fin n₂` instrumented with its runtime via `Cslib.Algorithms.Lean.TimeM`. -/
structure OSCMAlgorithm where
  /-- Execute the algorithm on an instance `(G, π₁)`. -/
  run : (n₁ n₂ : ℕ) → TwoLayerGraph (Fin n₁) (Fin n₂) → PermList (Fin n₁) →
    TimeM ℕ (PermList (Fin n₂))

namespace OSCMAlgorithm

/-- `A` has approximation ratio `α` for OSCM on all two-layer (multi)graphs. -/
def HasApproxRatio (A : OSCMAlgorithm) (α : ℝ) : Prop :=
  ∀ (n₁ n₂ : ℕ) (G : TwoLayerGraph (Fin n₁) (Fin n₂)) (π₁ : PermList (Fin n₁))
    (π₂ : PermList (Fin n₂)),
    (crossings G π₁ (A.run n₁ n₂ G π₁).ret : ℝ) ≤ α * (crossings G π₁ π₂ : ℝ)

theorem hasApproxRatio_iff (A : OSCMAlgorithm) (α : ℝ) :
    A.HasApproxRatio α ↔
      ∀ (n₁ n₂ : ℕ) (G : TwoLayerGraph (Fin n₁) (Fin n₂)) (π₁ : PermList (Fin n₁))
        (π₂ : PermList (Fin n₂)),
        (crossings G π₁ (A.run n₁ n₂ G π₁).ret : ℝ) ≤ α * (crossings G π₁ π₂ : ℝ) :=
  Iff.rfl

/-- `A` has approximation ratio `α` for OSCM restricted to simple bipartite graphs. -/
def HasSimpleApproxRatio (A : OSCMAlgorithm) (α : ℝ) : Prop :=
  ∀ (n₁ n₂ : ℕ) (G : TwoLayerGraph (Fin n₁) (Fin n₂)), G.IsSimple →
    ∀ (π₁ : PermList (Fin n₁)) (π₂ : PermList (Fin n₂)),
      (crossings G π₁ (A.run n₁ n₂ G π₁).ret : ℝ) ≤ α * (crossings G π₁ π₂ : ℝ)

theorem hasSimpleApproxRatio_iff (A : OSCMAlgorithm) (α : ℝ) :
    A.HasSimpleApproxRatio α ↔
      ∀ (n₁ n₂ : ℕ) (G : TwoLayerGraph (Fin n₁) (Fin n₂)), G.IsSimple →
        ∀ (π₁ : PermList (Fin n₁)) (π₂ : PermList (Fin n₂)),
          (crossings G π₁ (A.run n₁ n₂ G π₁).ret : ℝ) ≤ α * (crossings G π₁ π₂ : ℝ) :=
  Iff.rfl

/-- `A` runs in time `O(f(n, m))` where `n = n₁ + n₂` and `m = G.numEdges`. -/
def HasRuntime (A : OSCMAlgorithm) (f : ℕ → ℕ → ℕ) : Prop :=
  ∃ C : ℕ, ∀ (n₁ n₂ : ℕ) (G : TwoLayerGraph (Fin n₁) (Fin n₂)) (π₁ : PermList (Fin n₁)),
    (A.run n₁ n₂ G π₁).time ≤ C * f (n₁ + n₂) G.numEdges + C

theorem hasRuntime_iff (A : OSCMAlgorithm) (f : ℕ → ℕ → ℕ) :
    A.HasRuntime f ↔
      ∃ C : ℕ, ∀ (n₁ n₂ : ℕ) (G : TwoLayerGraph (Fin n₁) (Fin n₂)) (π₁ : PermList (Fin n₁)),
        (A.run n₁ n₂ G π₁).time ≤ C * f (n₁ + n₂) G.numEdges + C :=
  Iff.rfl

/-- `A` is *dummy-independent* if adding arbitrary new layer-2 vertices `V'` with arbitrary edges
`E'` never changes the induced relative order of the original vertices `V₂`
(Definition 1, `main.tex:246-248`). -/
def IsDummyIndependent (A : OSCMAlgorithm) : Prop :=
  ∀ (n₁ n₂ n' : ℕ) (G : TwoLayerGraph (Fin n₁) (Fin n₂)) (π₁ : PermList (Fin n₁))
    (E' : Fin n₁ → Fin n' → ℕ) (u v : Fin n₂),
    (A.run n₁ n₂ G π₁).ret.Before u v ↔
      (A.run n₁ (n₂ + n') (G.extendRight E') π₁).ret.Before (Fin.castAdd n' u) (Fin.castAdd n' v)

/-- Characterization of multigraph dummy-independence. -/
theorem isDummyIndependent_iff (A : OSCMAlgorithm) :
    A.IsDummyIndependent ↔
      ∀ (n₁ n₂ n' : ℕ) (G : TwoLayerGraph (Fin n₁) (Fin n₂)) (π₁ : PermList (Fin n₁))
        (E' : Fin n₁ → Fin n' → ℕ) (u v : Fin n₂),
        (A.run n₁ n₂ G π₁).ret.Before u v ↔
          (A.run n₁ (n₂ + n') (G.extendRight E') π₁).ret.Before
            (Fin.castAdd n' u) (Fin.castAdd n' v) :=
  Iff.rfl

/-- Simple-graph dummy-independence: adding new layer-2 vertices with simple edges `E' ≤ 1`
preserves the induced relative order of `V₂`. -/
def IsSimpleDummyIndependent (A : OSCMAlgorithm) : Prop :=
  ∀ (n₁ n₂ n' : ℕ) (G : TwoLayerGraph (Fin n₁) (Fin n₂)), G.IsSimple →
    ∀ (π₁ : PermList (Fin n₁)) (E' : Fin n₁ → Fin n' → ℕ), (∀ u w, E' u w ≤ 1) →
      ∀ (u v : Fin n₂),
        (A.run n₁ n₂ G π₁).ret.Before u v ↔
          (A.run n₁ (n₂ + n') (G.extendRight E') π₁).ret.Before
            (Fin.castAdd n' u) (Fin.castAdd n' v)

/-- Characterization of simple-graph dummy-independence. -/
theorem isSimpleDummyIndependent_iff (A : OSCMAlgorithm) :
    A.IsSimpleDummyIndependent ↔
      ∀ (n₁ n₂ n' : ℕ) (G : TwoLayerGraph (Fin n₁) (Fin n₂)), G.IsSimple →
        ∀ (π₁ : PermList (Fin n₁)) (E' : Fin n₁ → Fin n' → ℕ), (∀ u w, E' u w ≤ 1) →
          ∀ (u v : Fin n₂),
            (A.run n₁ n₂ G π₁).ret.Before u v ↔
              (A.run n₁ (n₂ + n') (G.extendRight E') π₁).ret.Before
                (Fin.castAdd n' u) (Fin.castAdd n' v) :=
  Iff.rfl

/-- Any `α`-approximation algorithm for simple-graph OSCM necessarily has `1 ≤ α` (witnessed by
the complete bipartite graph `K_{2,2}`, which has crossing number 1 under every permutation). -/
theorem one_le_of_hasSimpleApproxRatio {A : OSCMAlgorithm} {α : ℝ}
    (hA : A.HasSimpleApproxRatio α) : 1 ≤ α := by
  let G : TwoLayerGraph (Fin 2) (Fin 2) := ⟨fun _ _ ↦ 1⟩
  have hsimple : G.IsSimple := (TwoLayerGraph.isSimple_iff G).mpr (fun _ _ ↦ le_rfl)
  let π₁ : PermList (Fin 2) := PermList.finRange 2
  have hcr : ∀ π₂ : PermList (Fin 2), crossings G π₁ π₂ = 1 := by
    intro π₂
    have h01 : (0 : Fin 2) ≠ 1 := by decide
    have hvp : ∀ u v : Fin 2, vertexPairCrossings G π₁ u v = 1 := by
      intro u v
      rw [vertexPairCrossings_eq_sum, Fin.sum_univ_two]
      simp [G, π₁, PermList.before_iff_pos_lt]
    rw [crossings_eq_sum, Fin.sum_univ_two]
    simp only [Fin.sum_univ_two, PermList.before_irrefl, ↓reduceIte, zero_add, add_zero, hvp]
    rcases π₂.before_trichotomous h01 with h | h
    · have h' := π₂.before_asymm h
      simp [h, h']
    · have h' := π₂.before_asymm h
      simp [h, h']
  have hbound := hA 2 2 G hsimple π₁ π₁
  rw [hcr, hcr] at hbound
  simpa using hbound

/-- Every multigraph `α`-approximation algorithm is also a simple-graph `α`-approximation. -/
theorem hasSimpleApproxRatio_of_hasApproxRatio {A : OSCMAlgorithm} {α : ℝ}
    (hA : A.HasApproxRatio α) : A.HasSimpleApproxRatio α :=
  fun n₁ n₂ G _ π₁ π₂ ↦ hA n₁ n₂ G π₁ π₂

/-- Any `α`-approximation algorithm for OSCM necessarily has `1 ≤ α`. -/
theorem one_le_of_hasApproxRatio {A : OSCMAlgorithm} {α : ℝ}
    (hA : A.HasApproxRatio α) : 1 ≤ α :=
  one_le_of_hasSimpleApproxRatio (hasSimpleApproxRatio_of_hasApproxRatio hA)

end OSCMAlgorithm

/-- An algorithm for OSCM-SG (Problem 1, `main.tex:196-198`), returning a layer-2 permutation
wrapped in `TimeM ℕ`. -/
structure OSCMSideGapAlgorithm where
  /-- Execute the algorithm on an OSCM-SG instance `(G, isDummy, π₁)`. -/
  run : (n₁ n₂ : ℕ) → TwoLayerGraph (Fin n₁) (Fin n₂) → (Fin n₂ → Bool) → PermList (Fin n₁) →
    TimeM ℕ (PermList (Fin n₂))

namespace OSCMSideGapAlgorithm

/-- `B` is an `α`-approximation for OSCM-SG on all instances with degree-1 dummy nodes. -/
def HasApproxRatio (B : OSCMSideGapAlgorithm) (α : ℝ) : Prop :=
  ∀ (n₁ n₂ : ℕ) (G : TwoLayerGraph (Fin n₁) (Fin n₂)) (isDummy : Fin n₂ → Bool),
    G.HasUnitDummyDegree isDummy →
    ∀ (π₁ : PermList (Fin n₁)),
      IsSideGapPerm isDummy (B.run n₁ n₂ G isDummy π₁).ret ∧
      ∀ (π₂ : PermList (Fin n₂)), IsSideGapPerm isDummy π₂ →
        (crossings G π₁ (B.run n₁ n₂ G isDummy π₁).ret : ℝ) ≤ α * (crossings G π₁ π₂ : ℝ)

theorem hasApproxRatio_iff (B : OSCMSideGapAlgorithm) (α : ℝ) :
    B.HasApproxRatio α ↔
      ∀ (n₁ n₂ : ℕ) (G : TwoLayerGraph (Fin n₁) (Fin n₂)) (isDummy : Fin n₂ → Bool),
        G.HasUnitDummyDegree isDummy →
        ∀ (π₁ : PermList (Fin n₁)),
          IsSideGapPerm isDummy (B.run n₁ n₂ G isDummy π₁).ret ∧
          ∀ (π₂ : PermList (Fin n₂)), IsSideGapPerm isDummy π₂ →
            (crossings G π₁ (B.run n₁ n₂ G isDummy π₁).ret : ℝ) ≤ α * (crossings G π₁ π₂ : ℝ) :=
  Iff.rfl

/-- `B` is an `α`-approximation for OSCM-SG on all simple bipartite graphs with degree-1 dummy
nodes. -/
def HasSimpleApproxRatio (B : OSCMSideGapAlgorithm) (α : ℝ) : Prop :=
  ∀ (n₁ n₂ : ℕ) (G : TwoLayerGraph (Fin n₁) (Fin n₂)) (isDummy : Fin n₂ → Bool),
    G.IsSimple → G.HasUnitDummyDegree isDummy →
    ∀ (π₁ : PermList (Fin n₁)),
      IsSideGapPerm isDummy (B.run n₁ n₂ G isDummy π₁).ret ∧
      ∀ (π₂ : PermList (Fin n₂)), IsSideGapPerm isDummy π₂ →
        (crossings G π₁ (B.run n₁ n₂ G isDummy π₁).ret : ℝ) ≤ α * (crossings G π₁ π₂ : ℝ)

theorem hasSimpleApproxRatio_iff (B : OSCMSideGapAlgorithm) (α : ℝ) :
    B.HasSimpleApproxRatio α ↔
      ∀ (n₁ n₂ : ℕ) (G : TwoLayerGraph (Fin n₁) (Fin n₂)) (isDummy : Fin n₂ → Bool),
        G.IsSimple → G.HasUnitDummyDegree isDummy →
        ∀ (π₁ : PermList (Fin n₁)),
          IsSideGapPerm isDummy (B.run n₁ n₂ G isDummy π₁).ret ∧
          ∀ (π₂ : PermList (Fin n₂)), IsSideGapPerm isDummy π₂ →
            (crossings G π₁ (B.run n₁ n₂ G isDummy π₁).ret : ℝ) ≤ α * (crossings G π₁ π₂ : ℝ) :=
  Iff.rfl

end OSCMSideGapAlgorithm

/-- An algorithm for OSCM-kG (Problem 2, `main.tex:199-201`), returning a layer-2 permutation
wrapped in `TimeM ℕ`. -/
structure OSCMKGapsAlgorithm where
  /-- Execute the algorithm on an OSCM-kG instance `(G, isDummy, π₁, k)`. -/
  run : (n₁ n₂ : ℕ) → TwoLayerGraph (Fin n₁) (Fin n₂) → (Fin n₂ → Bool) → PermList (Fin n₁) →
    ℕ → TimeM ℕ (PermList (Fin n₂))

namespace OSCMKGapsAlgorithm

/-- `B` is an `α`-approximation for OSCM-kG on all feasible instances with degree-1 dummy nodes. -/
def HasApproxRatio (B : OSCMKGapsAlgorithm) (α : ℝ) : Prop :=
  ∀ (n₁ n₂ : ℕ) (G : TwoLayerGraph (Fin n₁) (Fin n₂)) (isDummy : Fin n₂ → Bool),
    G.HasUnitDummyDegree isDummy →
    ∀ (π₁ : PermList (Fin n₁)) (k : ℕ), HasFeasibleKGaps isDummy k →
      gapCount isDummy (B.run n₁ n₂ G isDummy π₁ k).ret ≤ k ∧
      ∀ (π₂ : PermList (Fin n₂)), gapCount isDummy π₂ ≤ k →
        (crossings G π₁ (B.run n₁ n₂ G isDummy π₁ k).ret : ℝ) ≤ α * (crossings G π₁ π₂ : ℝ)

theorem hasApproxRatio_iff (B : OSCMKGapsAlgorithm) (α : ℝ) :
    B.HasApproxRatio α ↔
      ∀ (n₁ n₂ : ℕ) (G : TwoLayerGraph (Fin n₁) (Fin n₂)) (isDummy : Fin n₂ → Bool),
        G.HasUnitDummyDegree isDummy →
        ∀ (π₁ : PermList (Fin n₁)) (k : ℕ), HasFeasibleKGaps isDummy k →
          gapCount isDummy (B.run n₁ n₂ G isDummy π₁ k).ret ≤ k ∧
          ∀ (π₂ : PermList (Fin n₂)), gapCount isDummy π₂ ≤ k →
            (crossings G π₁ (B.run n₁ n₂ G isDummy π₁ k).ret : ℝ) ≤
              α * (crossings G π₁ π₂ : ℝ) :=
  Iff.rfl

end OSCMKGapsAlgorithm

end Papers.arxiv_2502_20896

