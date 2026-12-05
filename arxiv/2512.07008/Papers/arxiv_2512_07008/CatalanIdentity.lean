module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark Shattuck, "Combinatorial proofs of
   totals of some statistics on Catalan words", arXiv:2512.07008,
   https://arxiv.org/abs/2512.07008v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Mark Shattuck,
"Combinatorial proofs of totals of some statistics on Catalan words",
arXiv:2512.07008 (v1), https://arxiv.org/abs/2512.07008v1.
Original paper copyright (c) 2025 Mark Shattuck, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See Papers/arxiv_2512_07008/README.md.
-/

public import Papers.arxiv_2512_07008.PeakBlockRaney

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Ring

/-!
# Combinatorial Proof of the Catalan Number Identity (Eq. `(1)` and Eq. `(6)`)

Formalization of the second half of Section 3 of Mark Shattuck, *"Combinatorial proofs of totals of
some statistics on Catalan words"* (`arXiv:2512.07008v1`, `Comb_proofs.tex`, lines 106–109 and
237–259), proving:

- Insertion decomposition `D_{n,k,j} ≃ D_{n-j,k,0} × {c : Fin (n - j) → ℕ // ∑ c = j}`
  (`dyckWithDDUAndUDUEquivProd`, `card_dyckWithDDUAndUDU`).
- Triple-binomial identity `\eqref{binomiden}` (Eq. `(9)`, `sum_choose_triple_eq`) and
  closed-form count of `D_{n,k}` (`card_dyckWithDDU`).
- Both equivalent forms of the Catalan number identity (`catalan_eq_sum_raney_form` for Eq. `(6)`,
  `catalan_eq_sum_barril_form` and `card_catalanWord_eq_sum_barril_form` for Eq. `(1)`).

## Main declarations

- `Papers.arxiv_2512_07008.oneBlocksTailToList`, `parseOneBlocksTail`, `runSeqToProd`,
  `prodToRunSeq`, `runSeqToEquivProd`, `dyckWithDDUAndUDUEquivProd`, `card_dyckWithDDUAndUDU`.
- `Papers.arxiv_2512_07008.sum_choose_triple_eq`, `card_dyckWithDDU`,
  `catalan_eq_sum_raney_form`, `dvd_mul_choose_barril`, `catalan_eq_sum_barril_form`,
  `card_catalanWord_eq_sum_barril_form`.

## Source correspondence (`arXiv:2512.07008v1`, `Comb_proofs.tex`)

- Section 3 (lines 203–205, 237–259; Eq. `(6)` `\eqref{Cniden2}`, Eq. `(9)` `\eqref{binomiden}`):
  `dyckWithDDUAndUDUEquivProd`, `card_dyckWithDDUAndUDU`, `sum_choose_triple_eq`,
  `card_dyckWithDDU`, `catalan_eq_sum_raney_form`.
- Section 1 & Section 3 (lines 106–109, 202–205; Eq. `(1)` `\eqref{Cniden}`):
  `dvd_mul_choose_barril`, `catalan_eq_sum_barril_form`, `card_catalanWord_eq_sum_barril_form`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Finset Papers.arxiv_2512_07008
open Combinatorics
open DyckStep (U D)

namespace Papers.arxiv_2512_07008

/-! ### Insertion of `j` Copies of `[U, D]` and Enumeration of `D_{n,k,j}` -/

/-- Reconstructs a run-length prefix from `(c_i, r_i)` pairs and trailing `cLast` ones. -/
def oneBlocksTailToList : List (ℕ × ℕ) → ℕ → List ℕ
  | [], cLast => List.replicate cLast 1
  | (c, r) :: ps, cLast => List.replicate c 1 ++ r :: oneBlocksTailToList ps cLast

/-- Splits a run-length prefix at entries `≠ 1` into `(c_i, r_i)` pairs plus trailing ones. -/
def parseOneBlocksTail : List ℕ → List (ℕ × ℕ) × ℕ
  | [] => ([], 0)
  | r :: rs =>
    let res := parseOneBlocksTail rs
    if r = 1 then
      match res.1 with
      | [] => ([], res.2 + 1)
      | (c, r') :: ps => ((c + 1, r') :: ps, res.2)
    else ((0, r) :: res.1, res.2)

/-- Left inverse identity `parseOneBlocksTail (oneBlocksTailToList ps cLast) = (ps, cLast)` when
every second entry in `ps` differs from `1`. -/
theorem parseOneBlocksTail_oneBlocksTailToList (ps : List (ℕ × ℕ)) (cLast : ℕ)
    (hne : ∀ p ∈ ps, p.2 ≠ 1) :
    parseOneBlocksTail (oneBlocksTailToList ps cLast) = (ps, cLast) := by
  induction ps with
  | nil =>
    induction cLast with | zero => rfl | succ cLast ih =>
      change (let res := parseOneBlocksTail (oneBlocksTailToList [] cLast)
        if 1 = 1 then match res.1 with
          | [] => ([], res.2 + 1) | (c, r') :: ps => ((c + 1, r') :: ps, res.2)
        else ((0, 1) :: res.1, res.2)) = ([], cLast + 1)
      rw [ih]; rfl
  | cons p ps ih =>
    rcases p with ⟨c, r⟩
    have hr : r ≠ 1 := hne (c, r) List.mem_cons_self
    have hne' : ∀ q ∈ ps, q.2 ≠ 1 := fun q hq ↦ hne q (List.mem_cons_of_mem _ hq)
    induction c with
    | zero => simp [oneBlocksTailToList, parseOneBlocksTail, hr, ih hne']
    | succ c ihc =>
      have hne_c : ∀ q ∈ (c, r) :: ps, q.2 ≠ 1 := fun q hq ↦ by
        rcases List.mem_cons.mp hq with rfl | hq' <;> [exact hr; exact hne' q hq']
      change (let res := parseOneBlocksTail (oneBlocksTailToList ((c, r) :: ps) cLast)
        if 1 = 1 then match res.1 with
          | [] => ([], res.2 + 1) | (c', r') :: ps' => ((c' + 1, r') :: ps', res.2)
        else ((0, 1) :: res.1, res.2)) = ((c + 1, r) :: ps, cLast)
      rw [ihc hne_c]; rfl

/-- Right inverse identity `oneBlocksTailToList (parseOneBlocksTail rs).1 (parseOneBlocksTail rs).2
= rs`. -/
theorem oneBlocksTailToList_parseOneBlocksTail (rs : List ℕ) :
    oneBlocksTailToList (parseOneBlocksTail rs).1 (parseOneBlocksTail rs).2 = rs := by
  induction rs with | nil => rfl | cons r rs ih =>
    simp only [parseOneBlocksTail]; split_ifs with hr
    · subst hr; cases hp : (parseOneBlocksTail rs).1 with
      | nil => rw [hp] at ih; exact congrArg (1 :: ·) ih
      | cons p ps =>
        rcases p with ⟨c, r'⟩; rw [hp] at ih
        change 1 :: oneBlocksTailToList ((c, r') :: ps) (parseOneBlocksTail rs).2 = 1 :: rs
        exact congrArg (1 :: ·) ih
    · simp [oneBlocksTailToList, ih]

/-- Every second entry produced by `parseOneBlocksTail rs` differs from `1`. -/
theorem snd_ne_one_of_mem_parseOneBlocksTail (rs : List ℕ) :
    ∀ p ∈ (parseOneBlocksTail rs).1, p.2 ≠ 1 := by
  induction rs with | nil => simp [parseOneBlocksTail] | cons r rs ih =>
    simp only [parseOneBlocksTail]; split_ifs with hr
    · cases hp : (parseOneBlocksTail rs).1 with | nil => simp | cons p ps =>
        rcases p with ⟨c, r'⟩; intro q hq; rcases List.mem_cons.mp hq with rfl | hq'
        · exact ih (c, r') (hp ▸ List.mem_cons_self)
        · exact ih q (hp ▸ List.mem_cons_of_mem _ hq')
    · intro q hq; rcases List.mem_cons.mp hq with rfl | hq' <;> [exact hr; exact ih q hq']

/-- Length formula for `oneBlocksTailToList ps cLast`. -/
theorem length_oneBlocksTailToList (ps : List (ℕ × ℕ)) (cLast : ℕ) :
    (oneBlocksTailToList ps cLast).length = (ps.map Prod.fst).sum + ps.length + cLast := by
  induction ps with | nil => simp [oneBlocksTailToList] | cons p ps ih =>
    rcases p with ⟨c, r⟩; simp [oneBlocksTailToList, ih]; omega

/-- Counting entries satisfying `P` (with `¬ P 1`) in `oneBlocksTailToList ps cLast`. -/
theorem countP_oneBlocksTailToList (ps : List (ℕ × ℕ)) (cLast : ℕ)
    (P : ℕ → Prop) [DecidablePred P] (hP1 : ¬ P 1) :
    (oneBlocksTailToList ps cLast).countP (fun x ↦ decide (P x)) =
      (ps.map Prod.snd).countP (fun x ↦ decide (P x)) := by
  induction ps with | nil => simp [oneBlocksTailToList, hP1] | cons q ps ih =>
    rcases q with ⟨c, r⟩
    simp only [oneBlocksTailToList, List.countP_append, List.countP_replicate, hP1, decide_false,
      Bool.false_eq_true, ↓reduceIte, zero_add, List.countP_cons, List.map_cons, ih]

/-- Counting occurrences of `1` in `oneBlocksTailToList ps cLast` when all `p.2 ≠ 1`. -/
theorem count_one_oneBlocksTailToList (ps : List (ℕ × ℕ)) (cLast : ℕ)
    (hne : ∀ p ∈ ps, p.2 ≠ 1) :
    (oneBlocksTailToList ps cLast).count 1 = (ps.map Prod.fst).sum + cLast := by
  induction ps with | nil => simp [oneBlocksTailToList] | cons p ps ih =>
    rcases p with ⟨c, r⟩; have hr : r ≠ 1 := hne (c, r) List.mem_cons_self
    simp [oneBlocksTailToList, hr, ih fun q hq ↦ hne q (List.mem_cons_of_mem _ hq)]; omega

private theorem dyckHeight_replicate_UD (c : ℕ) :
    dyckHeight (List.replicate c [U, D]).flatten = 0 := by
  induction c with | zero => rfl | succ c ih =>
    rw [List.replicate_succ, List.flatten_cons, dyckHeight_append, ih]; rfl

private theorem negDownCount_replicate_UD {h₀ : ℤ} (hh : 0 ≤ h₀) (c : ℕ) :
    negDownCount h₀ (List.replicate c [U, D]).flatten = 0 := by
  induction c with | zero => rfl | succ c ih =>
    rw [List.replicate_succ, List.flatten_cons, negDownCount_append,
      show dyckHeight [U, D] = 0 from rfl, add_zero, ih]
    simp [negDownCount_cons_U, negDownCount_cons_D, show ¬ (h₀ + 1 ≤ 0) by omega]

private theorem runSeqToSteps_replicate_one (c : ℕ) (rs : List ℕ) :
    runSeqToSteps (List.replicate c 1 ++ rs) =
      (List.replicate c [U, D]).flatten ++ runSeqToSteps rs := by
  induction c with | zero => rfl | succ c ih =>
    rw [List.replicate_succ (n := c), List.cons_append, runSeqToSteps_cons, ih,
      List.replicate_succ (n := c), List.flatten_cons]
    simp

/-- Inserting blocks of `1`'s preserves the `IsDyckList` property of `runSeqToSteps`. -/
theorem isDyckList_oneBlocksTailToList_iff (ps : List (ℕ × ℕ)) (cLast rLast : ℕ) :
    IsDyckList (runSeqToSteps (oneBlocksTailToList ps cLast ++ [rLast])) ↔
      IsDyckList (runSeqToSteps (ps.map Prod.snd ++ [rLast])) := by
  suffices h : ∀ (h₀ : ℤ), 0 ≤ h₀ →
      dyckHeight (runSeqToSteps (oneBlocksTailToList ps cLast ++ [rLast])) =
        dyckHeight (runSeqToSteps (ps.map Prod.snd ++ [rLast])) ∧
      (negDownCount h₀ (runSeqToSteps (oneBlocksTailToList ps cLast ++ [rLast])) = 0 ↔
        negDownCount h₀ (runSeqToSteps (ps.map Prod.snd ++ [rLast])) = 0) by
    obtain ⟨hH, hN⟩ := h 0 le_rfl
    rw [isDyckList_iff_negDownCount_eq_zero, isDyckList_iff_negDownCount_eq_zero, hH, hN]
  induction ps with
  | nil =>
    intro h₀ hh
    simp only [oneBlocksTailToList, List.map_nil, List.nil_append, runSeqToSteps_replicate_one,
      dyckHeight_append, dyckHeight_replicate_UD, zero_add, negDownCount_append,
      negDownCount_replicate_UD hh, add_zero]
    exact ⟨trivial, trivial⟩
  | cons p ps ih =>
    rcases p with ⟨c, r⟩; intro h₀ hh
    have hstep_l : runSeqToSteps (oneBlocksTailToList ((c, r) :: ps) cLast ++ [rLast]) =
        (List.replicate c [U, D]).flatten ++
          ((U :: List.replicate r D) ++
            runSeqToSteps (oneBlocksTailToList ps cLast ++ [rLast])) := by
      simp only [oneBlocksTailToList, List.append_assoc, runSeqToSteps_replicate_one]; rfl
    have hstep_r : runSeqToSteps (((c, r) :: ps).map Prod.snd ++ [rLast]) =
        (U :: List.replicate r D) ++ runSeqToSteps (ps.map Prod.snd ++ [rLast]) := rfl
    rw [hstep_l, hstep_r, dyckHeight_append, dyckHeight_append, dyckHeight_append,
      negDownCount_append, negDownCount_replicate_UD hh, negDownCount_append, negDownCount_append]
    simp only [dyckHeight_replicate_UD, zero_add, add_zero]
    by_cases hstep : 0 ≤ h₀ + dyckHeight (U :: List.replicate r D)
    · obtain ⟨ihH, ihN⟩ := ih (h₀ + dyckHeight (U :: List.replicate r D)) hstep
      rw [ihH, Nat.add_eq_zero_iff, Nat.add_eq_zero_iff, ihN]; exact ⟨rfl, Iff.rfl⟩
    · have hpos_neg : negDownCount h₀ (U :: List.replicate r D) ≠ 0 := by
        intro h0
        have := ((negDownCount_eq_zero_iff_of_nonneg hh _).mp h0) (U :: List.replicate r D).length
        rw [List.take_length] at this; omega
      rw [(ih _ le_rfl).1]
      exact ⟨rfl, iff_of_false (fun h ↦ hpos_neg (Nat.eq_zero_of_add_eq_zero h).1)
        (fun h ↦ hpos_neg (Nat.eq_zero_of_add_eq_zero h).1)⟩

/-- Summary invariants for `parseOneBlocksTail rs.1.1.dropLast` on a `D_{n,k,j}` run sequence. -/
theorem parseOneBlocksTail_summary {n k j : ℕ} (hkj : 2 * k + j + 1 ≤ n)
    (rs : {rs : DyckRunSeq n //
      #{i : Fin rs.1.length | 2 ≤ rs.1[i.1] ∧ i.1 + 1 < rs.1.length} = k ∧
      #{i : Fin rs.1.length | rs.1[i.1] = 1 ∧ i.1 + 1 < rs.1.length} = j}) :
    ((parseOneBlocksTail rs.1.1.dropLast).1.map Prod.fst).sum +
        (parseOneBlocksTail rs.1.1.dropLast).2 = j ∧
      (parseOneBlocksTail rs.1.1.dropLast).1.length = n - j - 1 := by
  have hround := oneBlocksTailToList_parseOneBlocksTail rs.1.1.dropLast
  have hne1 := snd_ne_one_of_mem_parseOneBlocksTail rs.1.1.dropLast
  have hudu := rs.2.2
  rw [← countP_eq_card_filter_lt_sub_one rs.1.1 (fun x ↦ x = 1), ← count_eq_countP_eq] at hudu
  have hsum1 : ((parseOneBlocksTail rs.1.1.dropLast).1.map Prod.fst).sum +
      (parseOneBlocksTail rs.1.1.dropLast).2 = j := by
    rw [← count_one_oneBlocksTailToList _ _ hne1, hround, hudu]
  have hplen : (parseOneBlocksTail rs.1.1.dropLast).1.length = n - j - 1 := by
    have hlen_drop : rs.1.1.dropLast.length = n - 1 := by simp [rs.1.2.1]
    rw [← hround, length_oneBlocksTailToList] at hlen_drop; omega
  exact ⟨hsum1, hplen⟩

/-- Relates a `Fin m` sum to the head list `(ps.map Prod.fst).sum` plus tail `cLast`. -/
theorem fin_sum_of_head_tail {m : ℕ} (hm : 1 ≤ m) (c : Fin m → ℕ)
    (ps : List (ℕ × ℕ)) (cLast : ℕ) (hplen : ps.length = m - 1)
    (hhead : ∀ (i : ℕ) (hi : i < m - 1), c ⟨i, by omega⟩ = (ps[i]'(by omega)).1)
    (htail : c ⟨m - 1, by omega⟩ = cLast) :
    ∑ i : Fin m, c i = (ps.map Prod.fst).sum + cLast := by
  obtain ⟨m', hm'⟩ := Nat.exists_eq_add_of_le' hm
  have hcast : ∑ i : Fin (m' + 1), c (Fin.cast hm'.symm i) = (ps.map Prod.fst).sum + cLast := by
    rw [Fin.sum_univ_castSucc]
    have hlist : List.ofFn (fun i : Fin m' ↦ c (Fin.cast hm'.symm i.castSucc)) =
        ps.map Prod.fst :=
      List.ext_getElem (by simp [hplen]; omega) fun i hi1 _ ↦ by
        simp only [List.length_ofFn] at hi1; simp only [List.getElem_ofFn, List.getElem_map]
        exact hhead i (by omega)
    rw [← sum_ofFn_nat, hlist, show Fin.cast hm'.symm (Fin.last m') = ⟨m - 1, by omega⟩ from
      Fin.ext (by simp; omega), htail]
  have hcomp : ∑ i : Fin (m' + 1), c (Fin.cast hm'.symm i) = ∑ i : Fin m, c i :=
    Equiv.sum_comp (finCongr hm'.symm) c
  rwa [hcomp] at hcast

/-- Forward decomposition of a `D_{n,k,j}` run sequence into `(precursor_in_D_{n-j,k,0}, c)`. -/
def runSeqToProd {n k j : ℕ} (hkj : 2 * k + j + 1 ≤ n)
    (rs : {rs : DyckRunSeq n //
      #{i : Fin rs.1.length | 2 ≤ rs.1[i.1] ∧ i.1 + 1 < rs.1.length} = k ∧
      #{i : Fin rs.1.length | rs.1[i.1] = 1 ∧ i.1 + 1 < rs.1.length} = j}) :
    {rs' : DyckRunSeq (n - j) //
      #{i : Fin rs'.1.length | 2 ≤ rs'.1[i.1] ∧ i.1 + 1 < rs'.1.length} = k ∧
      #{i : Fin rs'.1.length | rs'.1[i.1] = 1 ∧ i.1 + 1 < rs'.1.length} = 0} ×
      {c : Fin (n - j) → ℕ // ∑ i, c i = j} :=
  have hne : rs.1.1 ≠ [] := by intro h0; have := rs.1.2.1; rw [h0] at this; simp at this; omega
  have hsp : rs.1.1.dropLast ++ [rs.1.1.getLast hne] = rs.1.1 := List.dropLast_append_getLast hne
  have hround := oneBlocksTailToList_parseOneBlocksTail rs.1.1.dropLast
  have hne1 := snd_ne_one_of_mem_parseOneBlocksTail rs.1.1.dropLast
  have ⟨hsum1, hplen⟩ := parseOneBlocksTail_summary hkj rs
  let rs' : List ℕ := (parseOneBlocksTail rs.1.1.dropLast).1.map Prod.snd ++ [rs.1.1.getLast hne]
  let c : Fin (n - j) → ℕ := fun i ↦
    if h : i.1 < n - j - 1 then ((parseOneBlocksTail rs.1.1.dropLast).1[i.1]'(by omega)).1
    else (parseOneBlocksTail rs.1.1.dropLast).2
  (⟨⟨rs', by simp [rs', hplen]; omega,
     by have hdy := rs.1.2.2; rw [← hsp, ← hround] at hdy
        exact (isDyckList_oneBlocksTailToList_iff _ _ _).mp hdy⟩,
    by have hddu := rs.2.1; rw [← countP_eq_card_filter_lt_sub_one rs.1.1 (fun x ↦ 2 ≤ x)] at hddu
       rw [← countP_eq_card_filter_lt_sub_one rs' (fun x ↦ 2 ≤ x)]; dsimp only [rs']
       rw [List.dropLast_concat, ← countP_oneBlocksTailToList _ _ (fun x ↦ 2 ≤ x) (by decide),
         hround]; exact hddu,
    by rw [← countP_eq_card_filter_lt_sub_one rs' (fun x ↦ x = 1)]; dsimp only [rs']
       rw [List.dropLast_concat]
       exact List.countP_eq_zero.mpr fun x hx ↦ by
         obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
         simp only [decide_eq_true_eq]; exact hne1 p hp⟩,
   ⟨c, (fin_sum_of_head_tail (by omega) c (parseOneBlocksTail rs.1.1.dropLast).1
     (parseOneBlocksTail rs.1.1.dropLast).2 hplen
     (fun i hi ↦ dite_eq_left hi) (dite_eq_right (Nat.lt_irrefl _))).trans hsum1⟩)

/-- Inverse reassembly from `(precursor_in_D_{n-j,k,0}, c)` to a `D_{n,k,j}` run sequence. -/
def prodToRunSeq {n k j : ℕ} (hkj : 2 * k + j + 1 ≤ n)
    (p : {rs' : DyckRunSeq (n - j) //
        #{i : Fin rs'.1.length | 2 ≤ rs'.1[i.1] ∧ i.1 + 1 < rs'.1.length} = k ∧
        #{i : Fin rs'.1.length | rs'.1[i.1] = 1 ∧ i.1 + 1 < rs'.1.length} = 0} ×
      {c : Fin (n - j) → ℕ // ∑ i, c i = j}) :
    {rs : DyckRunSeq n //
      #{i : Fin rs.1.length | 2 ≤ rs.1[i.1] ∧ i.1 + 1 < rs.1.length} = k ∧
      #{i : Fin rs.1.length | rs.1[i.1] = 1 ∧ i.1 + 1 < rs.1.length} = j} :=
  have hne' : p.1.1.1.length = n - j := p.1.1.2.1
  have hne_list : p.1.1.1 ≠ [] := by intro h0; rw [h0] at hne'; simp at hne'; omega
  have hsp' : p.1.1.1.dropLast ++ [p.1.1.1.getLast hne_list] = p.1.1.1 :=
    List.dropLast_append_getLast hne_list
  let ps := List.ofFn fun i : Fin (n - j - 1) ↦ (p.2.1 ⟨i.1, by omega⟩, p.1.1.1[i.1]'(by omega))
  let cLast := p.2.1 ⟨n - j - 1, by omega⟩
  have hpsl : ps.length = n - j - 1 := List.length_ofFn
  have hmap_snd : ps.map Prod.snd = p.1.1.1.dropLast :=
    List.ext_getElem (by simp [ps, hne']) fun i _ _ ↦ by
      simp only [List.getElem_map, List.getElem_ofFn, ps, List.dropLast_eq_take, List.getElem_take]
  have hmap_fst : (ps.map Prod.fst).sum + cLast = j := by
    rw [← fin_sum_of_head_tail (by omega) p.2.1 ps cLast hpsl
      (fun i hi ↦ by simp only [ps, List.getElem_ofFn]) rfl]
    exact p.2.2
  have hne1 : ∀ q ∈ ps, q.2 ≠ 1 := by
    have hudu' := p.1.2.2
    rw [← countP_eq_card_filter_lt_sub_one p.1.1.1 (fun x ↦ x = 1), ← hmap_snd] at hudu'
    intro q hq; have hmem := List.mem_map_of_mem (f := Prod.snd) hq; rintro h1
    have hpos := (List.countP_pos_iff (p := fun x ↦ decide (x = 1))).mpr
      ⟨q.2, hmem, decide_eq_true h1⟩
    omega
  ⟨⟨oneBlocksTailToList ps cLast ++ [p.1.1.1.getLast hne_list],
    by rw [List.length_append, List.length_singleton, length_oneBlocksTailToList, hpsl]; omega,
    by have hdy' := p.1.1.2.2; rw [← hsp', ← hmap_snd] at hdy'
       exact (isDyckList_oneBlocksTailToList_iff ps cLast _).mpr hdy'⟩,
   by have hddu' := p.1.2.1
      rw [← countP_eq_card_filter_lt_sub_one p.1.1.1 (fun x ↦ 2 ≤ x)] at hddu'
      rw [← countP_eq_card_filter_lt_sub_one _ (fun x ↦ 2 ≤ x)]; dsimp only
      rw [List.dropLast_concat, countP_oneBlocksTailToList ps cLast (fun x ↦ 2 ≤ x) (by decide),
        hmap_snd]; exact hddu',
   by rw [← countP_eq_card_filter_lt_sub_one _ (fun x ↦ x = 1)]; dsimp only
      rw [List.dropLast_concat, ← count_eq_countP_eq]
      exact (count_one_oneBlocksTailToList ps cLast hne1).trans hmap_fst⟩

/-- Decomposition equivalence between run sequences of `D_{n,k,j}` and pairs of a precursor run
sequence in `D_{n-j,k,0}` and a weak composition `c : Fin (n - j) → ℕ` summing to `j`. -/
def runSeqToEquivProd {n k j : ℕ} (hkj : 2 * k + j + 1 ≤ n) :
    {rs : DyckRunSeq n //
      #{i : Fin rs.1.length | 2 ≤ rs.1[i.1] ∧ i.1 + 1 < rs.1.length} = k ∧
      #{i : Fin rs.1.length | rs.1[i.1] = 1 ∧ i.1 + 1 < rs.1.length} = j} ≃
      {rs' : DyckRunSeq (n - j) //
        #{i : Fin rs'.1.length | 2 ≤ rs'.1[i.1] ∧ i.1 + 1 < rs'.1.length} = k ∧
        #{i : Fin rs'.1.length | rs'.1[i.1] = 1 ∧ i.1 + 1 < rs'.1.length} = 0} ×
        {c : Fin (n - j) → ℕ // ∑ i, c i = j} where
  toFun := runSeqToProd hkj
  invFun := prodToRunSeq hkj
  left_inv rs := by
    apply Subtype.ext; apply Subtype.ext; dsimp only [prodToRunSeq, runSeqToProd]
    have hne : rs.1.1 ≠ [] := by intro h0; have := rs.1.2.1; rw [h0] at this; simp at this; omega
    have hsp : rs.1.1.dropLast ++ [rs.1.1.getLast hne] = rs.1.1 := List.dropLast_append_getLast hne
    have hround := oneBlocksTailToList_parseOneBlocksTail rs.1.1.dropLast
    have ⟨_, hplen⟩ := parseOneBlocksTail_summary hkj rs
    have hps_eq : List.ofFn (fun i : Fin (n - j - 1) ↦
        (if h : i.1 < n - j - 1 then
          ((parseOneBlocksTail rs.1.1.dropLast).1[i.1]'(by omega)).1 else
          (parseOneBlocksTail rs.1.1.dropLast).2,
         ((parseOneBlocksTail rs.1.1.dropLast).1.map Prod.snd ++
          [rs.1.1.getLast hne])[i.1]'(by simp [hplen]))) =
        (parseOneBlocksTail rs.1.1.dropLast).1 :=
      List.ext_getElem (by simp [hplen]) fun i _ hi2 ↦ by
        have hi2' : i < n - j - 1 := by omega
        simp only [List.getElem_ofFn, dite_eq_left hi2']
        rw [List.getElem_append_left (by simp [hplen]; omega), List.getElem_map]
    have htail : (if h : n - j - 1 < n - j - 1 then
          ((parseOneBlocksTail rs.1.1.dropLast).1[n - j - 1]'(by omega)).1 else
          (parseOneBlocksTail rs.1.1.dropLast).2) = (parseOneBlocksTail rs.1.1.dropLast).2 :=
      dite_eq_right (Nat.lt_irrefl _)
    rw [hps_eq, htail, hround, List.getLast_concat, hsp]
  right_inv p := by
    dsimp only [prodToRunSeq, runSeqToProd]
    have hne' : p.1.1.1.length = n - j := p.1.1.2.1
    have hne_list : p.1.1.1 ≠ [] := by intro h0; rw [h0] at hne'; simp at hne'; omega
    have hsp' : p.1.1.1.dropLast ++ [p.1.1.1.getLast hne_list] = p.1.1.1 :=
      List.dropLast_append_getLast hne_list
    let ps := List.ofFn fun i : Fin (n - j - 1) ↦ (p.2.1 ⟨i.1, by omega⟩, p.1.1.1[i.1]'(by omega))
    let cLast := p.2.1 ⟨n - j - 1, by omega⟩
    have hmap_snd : ps.map Prod.snd = p.1.1.1.dropLast :=
      List.ext_getElem (by simp [ps, hne']) fun i _ _ ↦ by
        simp only [List.getElem_map, List.getElem_ofFn, ps, List.dropLast_eq_take,
          List.getElem_take]
    have hne1 : ∀ q ∈ ps, q.2 ≠ 1 := by
      have hudu' := p.1.2.2
      rw [← countP_eq_card_filter_lt_sub_one p.1.1.1 (fun x ↦ x = 1), ← hmap_snd] at hudu'
      intro q hq; have hmem := List.mem_map_of_mem (f := Prod.snd) hq; rintro h1
      have hpos := (List.countP_pos_iff (p := fun x ↦ decide (x = 1))).mpr
        ⟨q.2, hmem, decide_eq_true h1⟩
      omega
    have hparse : parseOneBlocksTail (oneBlocksTailToList ps cLast) = (ps, cLast) :=
      parseOneBlocksTail_oneBlocksTailToList ps cLast hne1
    ext1
    · apply Subtype.ext; apply Subtype.ext; dsimp only [ps, cLast] at hparse ⊢
      rw [List.dropLast_concat, hparse, List.getLast_concat, hmap_snd, hsp']
    · apply Subtype.ext; funext i; dsimp only
      split_ifs with hilt
      · have h1 : (parseOneBlocksTail (oneBlocksTailToList ps cLast ++
            [p.1.1.1.getLast hne_list]).dropLast).1 = ps :=
          (congrArg (fun l ↦ (parseOneBlocksTail l).1) List.dropLast_concat).trans
            (congrArg Prod.fst hparse)
        have hg := (List.getElem_of_eq h1 (by rw [h1]; simp [ps]; omega)).trans
          (List.getElem_ofFn (h := by simp; omega))
        exact (congrArg Prod.fst hg).trans (congrArg p.2.1 (Fin.ext rfl))
      · have h2 : (parseOneBlocksTail (oneBlocksTailToList ps cLast ++
            [p.1.1.1.getLast hne_list]).dropLast).2 = cLast :=
          (congrArg (fun l ↦ (parseOneBlocksTail l).2) List.dropLast_concat).trans
            (congrArg Prod.snd hparse)
        exact h2.trans (congrArg p.2.1 (Fin.ext (by dsimp only; omega)).symm)

/-- Bijection `D_{n,k,j} ≃ D_{n-j,k,0} × {c : Fin (n - j) → ℕ // ∑ i, c i = j}`
(`2 * k + j + 1 ≤ n`) by inserting `j` copies of `ud` before the `n - j` `u`-steps. -/
def dyckWithDDUAndUDUEquivProd {n k j : ℕ} (hkj : 2 * k + j + 1 ≤ n) :
    DyckWithDDUAndUDU n k j ≃
      DyckWithDDUAndUDU (n - j) k 0 × {c : Fin (n - j) → ℕ // ∑ i, c i = j} :=
  ((dyckWithDDUAndUDUEquivRunSeq n k j).trans (runSeqToEquivProd hkj)).trans
    (Equiv.prodCongrLeft fun _ ↦ (dyckWithDDUAndUDUEquivRunSeq (n - j) k 0).symm)

/-- Enumeration of `D_{n,k,j}` (`2 * k + j + 1 ≤ n`):
`|D_{n,k,j}| = |D_{n-j,k,0}| * (n - 1).choose j`. -/
theorem card_dyckWithDDUAndUDU {n k j : ℕ} (hkj : 2 * k + j + 1 ≤ n) :
    Fintype.card (DyckWithDDUAndUDU n k j) =
      Fintype.card (DyckWithDDUAndUDU (n - j) k 0) * (n - 1).choose j := by
  rw [Fintype.card_congr (dyckWithDDUAndUDUEquivProd hkj), Fintype.card_prod]
  obtain ⟨m', hm'⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ n - j by omega)
  let ePi : (Fin (n - j) → ℕ) ≃ (Fin (m' + 1) → ℕ) :=
    Equiv.arrowCongr (finCongr hm') (Equiv.refl ℕ)
  have heq : Fintype.card {c : Fin (n - j) → ℕ // ∑ i, c i = j} =
      Fintype.card {c : Fin (m' + 1) → ℕ // ∑ i, c i = j} :=
    Fintype.card_congr (ePi.subtypeEquiv fun c ↦ by
      change ∑ i : Fin (n - j), c i = j ↔ ∑ x : Fin (m' + 1), c ((finCongr hm').symm x) = j
      rw [Equiv.sum_comp (finCongr hm').symm c])
  have hjm : j + m' = n - 1 := by omega
  rw [heq, card_weakComp, ← Nat.choose_symm_add, hjm]

/-! ### Triple-Binomial Sum Identity -/

private theorem choose_mul_choose_sub {m a b : ℕ} (_hab : a + b ≤ m) :
    m.choose a * (m - a).choose b = m.choose b * (m - b).choose a := by
  have h1 := Nat.choose_mul (n := m) (k := a + b) (s := a) (Nat.le_add_right a b)
  have h2 := Nat.choose_mul (n := m) (k := a + b) (s := b) (Nat.le_add_left b a)
  have hsym := Nat.choose_symm (Nat.le_add_right a b)
  rw [Nat.add_sub_cancel_left] at h1 hsym
  rw [Nat.add_sub_cancel, Nat.add_comm a b] at h2
  rw [← h1, ← h2, Nat.add_comm b a, hsym]

/-- Triple-binomial sum identity for `2 * k + 1 ≤ n`. -/
theorem sum_choose_triple_eq {n k : ℕ} (hk : 2 * k + 1 ≤ n) :
    ∑ j ∈ Finset.range (n - 2 * k),
        (n - j - 1).choose k * (n - j - k - 1).choose k * (n - 1).choose j =
      (n - 1).choose k * (n - k - 1).choose k * 2 ^ (n - 2 * k - 1) := by
  have hterm : ∀ j ∈ Finset.range (n - 2 * k),
      (n - j - 1).choose k * (n - j - k - 1).choose k * (n - 1).choose j =
        (n - 1).choose k * (n - k - 1).choose k * (n - 2 * k - 1).choose j := by
    intro j hj; have hjlt : j < n - 2 * k := Finset.mem_range.mp hj
    have h1 := choose_mul_choose_sub (m := n - 1) (a := j) (b := k) (by omega)
    have h2 := choose_mul_choose_sub (m := n - k - 1) (a := j) (b := k) (by omega)
    have he1 : n - 1 - j = n - j - 1 := by omega
    have he2 : n - 1 - k = n - k - 1 := by omega
    have he3 : n - k - 1 - j = n - j - k - 1 := by omega
    have he4 : n - k - 1 - k = n - 2 * k - 1 := by omega
    rw [he1, he2] at h1; rw [he3, he4] at h2
    calc
      (n - j - 1).choose k * (n - j - k - 1).choose k * (n - 1).choose j
          = ((n - 1).choose j * (n - j - 1).choose k) * (n - j - k - 1).choose k := by ring
      _ = ((n - 1).choose k * (n - k - 1).choose j) * (n - j - k - 1).choose k := by rw [h1]
      _ = (n - 1).choose k * ((n - k - 1).choose j * (n - j - k - 1).choose k) := by ring
      _ = (n - 1).choose k * ((n - k - 1).choose k * (n - 2 * k - 1).choose j) := by rw [h2]
      _ = (n - 1).choose k * (n - k - 1).choose k * (n - 2 * k - 1).choose j := by ring
  have hrange : Finset.range (n - 2 * k) = Finset.range ((n - 2 * k - 1) + 1) :=
    congrArg Finset.range (by omega)
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, hrange, Nat.sum_range_choose]

/-! ### Main Catalan Number Identities -/

private theorem mul_choose_barril_relation {n m : ℕ} (hn : 1 ≤ n) (hm : 2 * m + 1 ≤ n) :
    n * ((n - 1).choose m * (n - m - 1).choose m) =
      (m + 1) * (n.choose (m + 1) * (n - (m + 1)).choose m) := by
  obtain ⟨n', rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hch1 := Nat.choose_succ_right_eq (n' + 1) m
  have hch2 := Nat.choose_mul_succ_eq n' m
  have hch : (n' + 1).choose (m + 1) * (m + 1) = (n' + 1) * n'.choose m := by linarith
  simp only [Nat.add_sub_cancel]; rw [show n' + 1 - m - 1 = n' - m by omega]
  calc
    (n' + 1) * (n'.choose m * (n' - m).choose m)
        = ((n' + 1) * n'.choose m) * (n' - m).choose m := by ring
    _ = ((n' + 1).choose (m + 1) * (m + 1)) * (n' - m).choose m := by rw [hch]
    _ = (m + 1) * ((n' + 1).choose (m + 1) * (n' + 1 - (m + 1)).choose m) := by
          rw [show n' - m = n' + 1 - (m + 1) by omega]; ring

/-- Closed-form enumeration of `D_{n,k}` for `2 * k + 1 ≤ n`. -/
theorem card_dyckWithDDU {n k : ℕ} (hk : 2 * k + 1 ≤ n) :
    Fintype.card (DyckWithDDU n k) =
      ((n - 1).choose k * (n - k - 1).choose k / (k + 1)) * 2 ^ (n - 2 * k - 1) := by
  have hmul : (k + 1) * Fintype.card (DyckWithDDU n k) =
      (k + 1) * (((n - 1).choose k * (n - k - 1).choose k / (k + 1)) * 2 ^ (n - 2 * k - 1)) := by
    rw [card_dyckWithDDU_eq_sum hk, Finset.mul_sum]
    have hterm : ∀ j ∈ Finset.range (n - 2 * k),
        (k + 1) * Fintype.card (DyckWithDDUAndUDU n k j) =
          (n - j - 1).choose k * (n - j - k - 1).choose k * (n - 1).choose j := by
      intro j hj; have hjlt : j < n - 2 * k := Finset.mem_range.mp hj
      rw [card_dyckWithDDUAndUDU (by omega), ← mul_assoc,
        mul_card_dyckWithDDUAndUDU_zero (by omega)]
    rw [Finset.sum_congr rfl hterm, sum_choose_triple_eq hk, ← mul_assoc,
      Nat.mul_div_cancel' (dvd_mul_choose_raney hk)]
  exact Nat.mul_left_cancel (Nat.succ_pos k) hmul

/-- Shifted Raney-form Catalan number identity for `1 ≤ n`. -/
theorem catalan_eq_sum_raney_form {n : ℕ} (hn : 1 ≤ n) :
    catalan n =
      ∑ k ∈ Finset.range ((n - 1) / 2 + 1),
        ((n - 1).choose k * (n - k - 1).choose k / (k + 1)) * 2 ^ (n - 2 * k - 1) := by
  rw [catalan_eq_sum_card_dyckWithDDU hn]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hklt : k < (n - 1) / 2 + 1 := Finset.mem_range.mp hk
  exact card_dyckWithDDU (by omega)

/-- Exact divisibility `n ∣ n.choose k * (n - k).choose (k - 1)` for `1 ≤ k ≤ (n + 1) / 2`. -/
theorem dvd_mul_choose_barril {n k : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ (n + 1) / 2) :
    n ∣ n.choose k * (n - k).choose (k - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk1
  have hk_raney : 2 * m + 1 ≤ n := by omega
  obtain ⟨q, hq⟩ := dvd_mul_choose_raney hk_raney
  have hrel := mul_choose_barril_relation (by omega : 1 ≤ n) hk_raney
  rw [hq] at hrel
  have heq : n.choose (m + 1) * (n - (m + 1)).choose m = n * q :=
    Nat.mul_left_cancel (Nat.succ_pos m) (by linarith)
  exact ⟨q, by simpa only [Nat.add_sub_cancel] using heq⟩

/-- Binomial-sum identity for `catalan n` (`1 ≤ n`), with exponent written `n + 1 - 2 * k`
(`2 * k ≤ n + 1`) to avoid `ℕ` subtraction underflow when `n` is odd and `k = (n + 1) / 2`. -/
theorem catalan_eq_sum_barril_form {n : ℕ} (hn : 1 ≤ n) :
    catalan n =
      ∑ k ∈ Finset.Icc 1 ((n + 1) / 2),
        (n.choose k * (n - k).choose (k - 1) / n) * 2 ^ (n + 1 - 2 * k) := by
  rw [catalan_eq_sum_raney_form hn]
  have hbound : (n + 1) / 2 = (n - 1) / 2 + 1 := by omega
  rw [hbound, Nat.range_succ_eq_Icc_zero]
  have hshift : ∑ k ∈ Finset.Icc 1 ((n - 1) / 2 + 1),
      (n.choose k * (n - k).choose (k - 1) / n) * 2 ^ (n + 1 - 2 * k) =
      ∑ m ∈ Finset.Icc 0 ((n - 1) / 2),
        (n.choose (m + 1) * (n - (m + 1)).choose m / n) * 2 ^ (n + 1 - 2 * (m + 1)) := by
    refine Finset.sum_bij (fun k _ ↦ k - 1) (fun k hk ↦ ?_) (fun k₁ hk₁ k₂ hk₂ h ↦ ?_)
      (fun m hm ↦ ?_) (fun k hk ↦ ?_)
    · have hk' := Finset.mem_Icc.mp hk; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · have hk₁' := Finset.mem_Icc.mp hk₁; have hk₂' := Finset.mem_Icc.mp hk₂; omega
    · have hm' := Finset.mem_Icc.mp hm
      exact ⟨m + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · have hk' := Finset.mem_Icc.mp hk
      have heq : k - 1 + 1 = k := Nat.sub_add_cancel hk'.1; simp only [heq]
  rw [hshift]; refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hm' := Finset.mem_Icc.mp hm
  have hm2 : m * 2 ≤ n - 1 := (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mp hm'.2
  have hk_raney : 2 * m + 1 ≤ n := by omega
  have hexp : n - 2 * m - 1 = n + 1 - 2 * (m + 1) := by omega
  obtain ⟨q, hq⟩ := dvd_mul_choose_raney hk_raney
  have hrel := mul_choose_barril_relation hn hk_raney; rw [hq] at hrel
  have hq_barril : n.choose (m + 1) * (n - (m + 1)).choose m = n * q :=
    Nat.mul_left_cancel (Nat.succ_pos m) (by linarith)
  rw [hq, Nat.mul_div_cancel_left _ (Nat.succ_pos m), hq_barril, Nat.mul_div_cancel_left _ hn, hexp]

/-- Catalan-word cardinality version of the binomial-sum identity for `1 ≤ n`. -/
theorem card_catalanWord_eq_sum_barril_form {n : ℕ} (hn : 1 ≤ n) :
    Fintype.card (CatalanWord n) =
      ∑ k ∈ Finset.Icc 1 ((n + 1) / 2),
        (n.choose k * (n - k).choose (k - 1) / n) * 2 ^ (n + 1 - 2 * k) := by
  rw [card_catalanWord, catalan_eq_sum_barril_form hn]

end Papers.arxiv_2512_07008
