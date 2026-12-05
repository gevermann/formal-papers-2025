module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Brian Hopkins, James A. Sellers,
   "Overpartitions and Kaur, Rana, and Eyyunni's mex sequences", arXiv:2505.22588,
   https://arxiv.org/abs/2505.22588. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_22588.ClassicalMaps

import TauCeti.Combinatorics.Enumerative.Partition.Basic

/-!
# Combinatorial Bijection Between Mex-Sequence Partitions and Restricted Overpartitions

This module establishes the combinatorial bijection between partitions `P_r^{\mathrm{mex}}(n)`
with mex sequence of length at least `r ≥ 1` and restricted overpartitions `\overline{P}_r(n)`
whose non-overlined parts are strictly greater than `r` and congruent to `r + 1` modulo `2`
(`Theorem \ref{mexseqover}`), together with sharpness at `r = 0`, Examples (a)–(c),
Table `\ref{rex}` (`n = 7`, `r = 2, 3`), and a Case-1 erratum witness for the parity test.

All proofs rely only on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.arxiv_2505_22588.mexToOverpartition`, `Papers.arxiv_2505_22588.overpartitionToMex`,
  `Papers.arxiv_2505_22588.mexSeqOverpartitionEquiv`: explicit bijection
  `P_r^{\mathrm{mex}}(n) ≃ \overline{P}_r(n)` for `1 ≤ r`.
- `Papers.arxiv_2505_22588.restrictedOverpartitionCount_eq_mexPartitionCount`:
  `\overline{p}_r(n) = p_r^{\mathrm{mex}}(n)` for all `r ≥ 1` and `n`.
- `Papers.arxiv_2505_22588.mexPartitionCount_zero_two_ne_restrictedOverpartitionCount`:
  sharpness witness showing `p_0^{\mathrm{mex}}(2) = 2 ≠ 3 = \overline{p}_0(2)`.
- `Papers.arxiv_2505_22588.example_mex_to_overpartition_r2`,
  `Papers.arxiv_2505_22588.example_mex_to_overpartition_r3`,
  `Papers.arxiv_2505_22588.example_overpartition_to_mex_r2`,
  `Papers.arxiv_2505_22588.table_rex_r2`, `Papers.arxiv_2505_22588.table_rex_r3`:
  Examples (a)–(c) and Table `\ref{rex}` (`n = 7`, `r = 2, 3`).
- `Papers.arxiv_2505_22588.paperLiteralSigmaStep`,
  `Papers.arxiv_2505_22588.paperLiteralSigma_counterexample`: Case-1 erratum witness showing
  why the literal `(x - s_next) % 2 = r % 2` recurrence violates `\label{opr}`.

## Source correspondence

Source file: `HS_KaurRanaEyyunni_0526.tex` (`arXiv:2505.22588`):
- Section 2, Theorem (`\label{mexseqover}`, `L237-275`): `mexToOverpartition`,
  `overpartitionToMex`, `mexSeqOverpartitionEquiv`,
  `restrictedOverpartitionCount_eq_mexPartitionCount`.
- Section 2, Examples (a)–(c) (`L279-287`): `example_mex_to_overpartition_r2`,
  `example_mex_to_overpartition_r3`, `example_overpartition_to_mex_r2`.
- Section 2, Table (`\label{rex}`, `L289-299`): `table_rex_r2`, `table_rex_r3`.

## Formalization Notes

In `HS_KaurRanaEyyunni_0526.tex:257` (and `L254, 258-260, 268`), the backwards recurrence checks
`κ_ℓ - σ_{ℓ+1} ≡ r (mod 2)` rather than `≡ r + 1 (mod 2)` and bounds `κ_ℓ - σ_ℓ ≥ r` instead
of `≥ r + 1`. On `(8,7,3,2,1,1)` at `r = 2` (Example (a)) and `(4,1)` at `r = 2`, the literal
rule produces even non-overlined parts (including `2 ≯ 2`), violating Definition `\label{opr}`.
Using `(r + 1) % 2` restores `κ_ℓ - σ_ℓ > r` and `(κ_ℓ - σ_ℓ) % 2 = (r + 1) % 2` and agrees
with Examples (a)–(b) and Table `\ref{rex}`; see `paperLiteralSigmaStep` and
`paperLiteralSigma_counterexample`.
-/

public section

namespace Papers.arxiv_2505_22588

open Nat.Partition

/-! ### Private List, Sigma, and Conjugation Helpers -/

private theorem sigma_sub_both_ext {α : Type*} {f g : α → ℕ}
    {P : ∀ a, Nat.Partition (f a) → Prop} {Q : ∀ a, Nat.Partition (g a) → Prop}
    {x y : Σ a : α, {p : Nat.Partition (f a) // P a p} × {q : Nat.Partition (g a) // Q a q}}
    (h1 : x.1 = y.1) (h2 : x.2.1.1.parts = y.2.1.1.parts) (h3 : x.2.2.1.parts = y.2.2.1.parts) :
    x = y := by
  obtain ⟨a₁, ⟨p₁, _⟩, ⟨q₁, _⟩⟩ := x; obtain ⟨a₂, ⟨p₂, _⟩, ⟨q₂, _⟩⟩ := y
  dsimp at h1 h2 h3; subst h1
  exact congrArg (Sigma.mk a₁)
    (Prod.ext (Subtype.ext (Nat.Partition.ext h2)) (Subtype.ext (Nat.Partition.ext h3)))

private theorem conjugate_parts_eq_of_parts_eq {a b : ℕ}
    {p : Nat.Partition a} {q : Nat.Partition b} (h : p.parts = q.parts) :
    p.conjugate.parts = q.conjugate.parts := by
  have hab : a = b := by rw [← p.parts_sum, ← q.parts_sum, h]
  subst hab; rw [Nat.Partition.ext h]

private theorem largestPart_eq_of_parts_eq {a b : ℕ}
    {p : Nat.Partition a} {q : Nat.Partition b} (h : p.parts = q.parts) :
    p.largestPart = q.largestPart := by
  have hab : a = b := by rw [← p.parts_sum, ← q.parts_sum, h]
  subst hab; rw [Nat.Partition.ext h]

private theorem sort_coe_of_pairwise {l : List ℕ} (h : l.Pairwise (· ≥ ·)) :
    (l : Multiset ℕ).sort (· ≥ ·) = l :=
  List.Perm.eq_of_pairwise (fun a b _ _ h1 h2 ↦ by omega)
    (Multiset.pairwise_sort _ _) h (Multiset.coe_eq_coe.mp (Multiset.sort_eq (l : Multiset ℕ) _))

private theorem getElem?_getD_tail (l : List ℕ) (i : ℕ) :
    l.tail[i]?.getD 0 = l[i + 1]?.getD 0 := by cases l <;> simp

private theorem getElem?_getD_le_of_pairwise_ge {l : List ℕ} (hl : l.Pairwise (· ≥ ·))
    {i j : ℕ} (hij : i ≤ j) : l[j]?.getD 0 ≤ l[i]?.getD 0 := by
  by_cases hj : j < l.length
  · have hi : i < l.length := lt_of_le_of_lt hij hj
    simp only [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj, Option.getD_some]
    rcases eq_or_lt_of_le hij with rfl | hlt
    · exact le_rfl
    · exact (List.pairwise_iff_getElem.mp hl) i j hi hj hlt
  · simp [List.getElem?_eq_none (Nat.le_of_not_lt hj)]

private theorem list_eq_of_pos_of_getElem?_getD_eq {l₁ l₂ : List ℕ}
    (h₁ : ∀ a ∈ l₁, 0 < a) (h₂ : ∀ a ∈ l₂, 0 < a)
    (heq : ∀ i : ℕ, l₁[i]?.getD 0 = l₂[i]?.getD 0) : l₁ = l₂ := by
  have hlen : ∀ (a b : List ℕ), (∀ x ∈ a, 0 < x) →
      (∀ i : ℕ, a[i]?.getD 0 = b[i]?.getD 0) → a.length ≤ b.length := by
    intro a b ha hab
    by_cases h0 : a.length = 0
    · omega
    · have hi : a.length - 1 < a.length := Nat.sub_lt (Nat.pos_of_ne_zero h0) Nat.one_pos
      have hpos : 0 < a[a.length - 1]?.getD 0 := by
        simp [List.getElem?_eq_getElem hi, ha _ (List.getElem_mem hi)]
      rw [hab] at hpos; by_contra hlt
      simp [List.getElem?_eq_none (show b.length ≤ a.length - 1 by omega)] at hpos
  refine List.ext_getElem
    (le_antisymm (hlen l₁ l₂ h₁ heq) (hlen l₂ l₁ h₂ fun i ↦ (heq i).symm)) fun i hi₁ hi₂ ↦ ?_
  simpa [List.getElem?_eq_getElem hi₁, List.getElem?_eq_getElem hi₂] using heq i

private theorem mem_of_mem_takeWhile {p : ℕ → Bool} :
    ∀ {l : List ℕ} {a : ℕ}, a ∈ l.takeWhile p → a ∈ l ∧ p a = true
  | [], _, h => by simp at h
  | x :: xs, a, h => by
    rw [List.takeWhile_cons] at h; split_ifs at h with hx
    · rcases List.mem_cons.mp h with rfl | h'
      · exact ⟨by simp, hx⟩
      · have ih := mem_of_mem_takeWhile h'; exact ⟨by simp [ih.1], ih.2⟩
    · simp at h

private theorem mem_of_mem_dropWhile {p : ℕ → Bool} :
    ∀ {l : List ℕ} {a : ℕ}, a ∈ l.dropWhile p → a ∈ l
  | [], _, h => by simp at h
  | x :: xs, a, h => by
    rw [List.dropWhile_cons] at h; split_ifs at h
    · exact List.mem_cons_of_mem _ (mem_of_mem_dropWhile h)
    · exact h

private theorem takeWhile_eq_nil_of_forall_neg {p : ℕ → Bool} :
    ∀ {l : List ℕ}, (∀ a ∈ l, p a = false) → l.takeWhile p = []
  | [], _ => rfl
  | x :: _, h => by simp [h x (by simp)]

private theorem takeWhile_append_of_pos {p : ℕ → Bool} :
    ∀ (l₁ l₂ : List ℕ), (∀ a ∈ l₁, p a = true) →
      (l₁ ++ l₂).takeWhile p = l₁ ++ l₂.takeWhile p
  | [], _, _ => rfl
  | x :: xs, l₂, h => by
    simp [h x (by simp), takeWhile_append_of_pos xs l₂ fun a ha ↦ h a (by simp [ha])]

private theorem filter_pos_getElem?_getD {l : List ℕ} (hl : l.Pairwise (· ≥ ·)) (i : ℕ) :
    (l.filter (fun a ↦ decide (0 < a)))[i]?.getD 0 = l[i]?.getD 0 := by
  induction l generalizing i with
  | nil => simp
  | cons a l ih =>
    rw [List.pairwise_cons] at hl
    by_cases ha : 0 < a
    · rw [List.filter_cons, ite_eq_left_iff.mpr fun hn ↦ absurd (by simpa using ha) hn]
      cases i with | zero => simp | succ i => simpa using ih hl.2 i
    · have ha0 : a = 0 := by omega
      subst ha0
      have hl0 : ∀ b ∈ l, b = 0 := fun b hb ↦ Nat.eq_zero_of_le_zero (hl.1 b hb)
      have hfil : l.filter (fun x ↦ decide (0 < x)) = [] :=
        List.filter_eq_nil_iff.mpr fun b hb ↦ by simp [hl0 b hb]
      rw [List.filter_cons, ite_eq_right_iff.mpr (by simp), hfil]
      cases i with
      | zero => simp
      | succ i =>
        simp only [List.getElem?_nil, Option.getD_none, List.getElem?_cons_succ]
        cases hget : l[i]? with | none => rfl | some b => simp [hl0 b (List.mem_of_getElem? hget)]

private theorem sum_filter_pos (l : List ℕ) :
    (l.filter (fun a ↦ decide (0 < a))).sum = l.sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.filter_cons]; split_ifs with ha
    · simp [ih]
    · simp only [decide_eq_true_eq, not_lt, Nat.le_zero] at ha; subst ha; simp [ih]

private theorem drop_listPartwiseAdd_length_right (l m : List ℕ) :
    (listPartwiseAdd l m).drop m.length = l.drop m.length := by
  induction m generalizing l with
  | nil => simp
  | cons _ m ih => cases l with | nil => simp | cons _ l => simpa using ih l

private theorem padTake_add_drop_filter_pos (l m : List ℕ) (hl : ∀ a ∈ l, 0 < a) :
    (((List.range m.length).map fun i ↦ l[i]?.getD 0) ++ l.drop m.length).filter
        (fun a ↦ decide (0 < a)) = l := by
  induction m generalizing l with
  | nil =>
    simp only [List.length_nil, List.range_zero, List.map_nil, List.nil_append, List.drop_zero]
    exact List.filter_eq_self.mpr fun a ha ↦ by simpa using hl a ha
  | cons b m ih =>
    cases l with
    | nil =>
      simp only [List.length_cons, List.range_succ_eq_map, List.map_cons, List.getElem?_nil,
        Option.getD_none, List.map_map, Function.comp_def, List.drop_nil, List.append_nil,
        List.filter_cons]
      rw [ite_eq_right_iff.mpr (by simp), List.filter_eq_nil_iff]
      intro a ha; simp only [List.mem_map, List.mem_range] at ha; obtain ⟨_, _, rfl⟩ := ha; simp
    | cons a l =>
      have ha0 : 0 < a := hl a (by simp)
      simp only [List.length_cons, List.range_succ_eq_map, List.map_cons, List.getElem?_cons_zero,
        Option.getD_some, List.map_map, Function.comp_def, List.getElem?_cons_succ,
        List.drop_succ_cons, List.cons_append, List.filter_cons]
      rw [ite_eq_left_iff.mpr fun hn ↦ absurd (by simpa using ha0) hn]
      exact congrArg (a :: ·) (ih l fun x hx ↦ hl x (by simp [hx]))

private theorem zipWith_sub_take_listPartwiseAdd (l m : List ℕ) :
    List.zipWith (· - ·) ((listPartwiseAdd l m).take m.length)
        ((List.range m.length).map fun i ↦ l[i]?.getD 0) = m := by
  induction m generalizing l with
  | nil => simp
  | cons b m ih =>
    cases l with
    | nil =>
      simp only [listPartwiseAdd_nil_left, List.length_cons, List.take_succ_cons,
        List.range_succ_eq_map, List.map_cons, List.getElem?_nil, Option.getD_none,
        List.zipWith_cons_cons, Nat.sub_zero, List.map_map, Function.comp_def]
      exact congrArg (b :: ·) (by simpa using ih [])
    | cons a l =>
      simp only [listPartwiseAdd_cons_cons, List.length_cons, List.take_succ_cons,
        List.range_succ_eq_map, List.map_cons, List.getElem?_cons_zero, Option.getD_some,
        List.zipWith_cons_cons, Nat.add_sub_cancel_left, List.map_map, Function.comp_def,
        List.getElem?_cons_succ]
      exact congrArg (b :: ·) (ih l)

/-! ### Backwards Parity Recurrence `sigmaAux` -/

private def sigmaStep (r x sNext : ℕ) : ℕ :=
  if (x - sNext) % 2 = (r + 1) % 2 then sNext else sNext + 1

private def sigmaAux (r base : ℕ) : List ℕ → ℕ × List ℕ
  | [] => (base, [])
  | x :: xs =>
    let res := sigmaAux r base xs; let sCurr := sigmaStep r x res.1; (sCurr, sCurr :: res.2)

private theorem sigmaAux_length (r base : ℕ) (xs : List ℕ) :
    (sigmaAux r base xs).2.length = xs.length := by
  induction xs with | nil => rfl | cons _ _ ih => simp [sigmaAux, ih]

private theorem sigmaAux_head_bound_and_parity {r base : ℕ} :
    ∀ {xs : List ℕ}, xs.Pairwise (· ≥ ·) → (∀ x ∈ xs, base + r + 1 ≤ x) →
      base ≤ (sigmaAux r base xs).1 ∧
        ∀ x tl, xs = x :: tl →
          (sigmaAux r base xs).1 + r + 1 ≤ x ∧
            (x - (sigmaAux r base xs).1) % 2 = (r + 1) % 2 ∧
            (sigmaAux r base tl).1 ≤ (sigmaAux r base xs).1 ∧
            (sigmaAux r base xs).1 ≤ (sigmaAux r base tl).1 + 1
  | [], _, _ => ⟨le_rfl, fun _ _ h ↦ by cases h⟩
  | x :: tl, hpw, hlb => by
    rw [List.pairwise_cons] at hpw
    have ih := sigmaAux_head_bound_and_parity hpw.2 fun z hz ↦ hlb z (by simp [hz])
    set sNext := (sigmaAux r base tl).1
    have hNext_le : sNext + r + 1 ≤ x := by
      cases tl with
      | nil => simpa [sNext, sigmaAux] using hlb x (by simp)
      | cons y tl' => have hy := ih.2 y tl' rfl; have hyx := hpw.1 y (by simp); omega
    dsimp only [sigmaAux, sigmaStep]; split_ifs with hpar
    · refine ⟨ih.1, fun _ _ h ↦ ?_⟩; cases h; exact ⟨hNext_le, hpar, le_rfl, Nat.le_succ _⟩
    · have hstrict : sNext + r + 2 ≤ x := by
        by_contra! hlt; have heq : x = sNext + r + 1 := by omega
        apply hpar; rw [heq, show sNext + r + 1 - sNext = r + 1 by omega]
      refine ⟨le_trans ih.1 (Nat.le_succ _), fun _ _ h ↦ ?_⟩
      cases h; exact ⟨by omega, by omega, Nat.le_succ _, le_rfl⟩

private theorem sigmaAux_pairwise_and_step {r base : ℕ} :
    ∀ {xs : List ℕ}, xs.Pairwise (· ≥ ·) → (∀ x ∈ xs, base + r + 1 ≤ x) →
      (sigmaAux r base xs).2.Pairwise (· ≥ ·) ∧
        (∀ s ∈ (sigmaAux r base xs).2, base ≤ s) ∧
        (∀ i : ℕ, i < (sigmaAux r base xs).2.length →
          (sigmaAux r base xs).2[i]?.getD 0 ≤
            (if i + 1 < (sigmaAux r base xs).2.length then
              (sigmaAux r base xs).2[i + 1]?.getD 0 else base) + 1) ∧
        (∀ i : ℕ, i < xs.length → (sigmaAux r base xs).2[i]?.getD 0 ≤ xs[i]?.getD 0)
  | [], _, _ => by simp [sigmaAux]
  | x :: tl, hpw, hlb => by
    have hhead := sigmaAux_head_bound_and_parity hpw hlb
    rw [List.pairwise_cons] at hpw
    have ih := sigmaAux_pairwise_and_step hpw.2 fun z hz ↦ hlb z (by simp [hz])
    have hspec := hhead.2 x tl rfl; dsimp only [sigmaAux]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [List.pairwise_cons]; refine ⟨fun s hs ↦ ?_, ih.1⟩
      cases tl with
      | nil => simp [sigmaAux] at hs
      | cons y tl' =>
        dsimp only [sigmaAux] at hs; rcases List.mem_cons.mp hs with rfl | hs'
        · exact hspec.2.2.1
        · have htail_pw := ih.1; dsimp only [sigmaAux] at htail_pw
          rw [List.pairwise_cons] at htail_pw; exact le_trans (htail_pw.1 s hs') hspec.2.2.1
    · intro s hs; rcases List.mem_cons.mp hs with rfl | hs'; exacts [hhead.1, ih.2.1 s hs']
    · intro i hi; cases i with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.getD_some, zero_add]; split_ifs with hlt
        · cases tl with
          | nil => simp [sigmaAux] at hlt
          | cons _ _ => simpa [sigmaAux] using hspec.2.2.2
        · cases tl with
          | nil => simpa [sigmaAux] using hspec.2.2.2
          | cons _ _ => simp only [sigmaAux_length, List.length_cons] at hlt; omega
      | succ i =>
        simp only [List.length_cons] at hi ⊢
        simpa [Nat.succ_lt_succ_iff] using ih.2.2.1 i (Nat.lt_of_succ_lt_succ hi)
    · intro i hi; cases i with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.getD_some]; dsimp [sigmaAux] at hspec; omega
      | succ i =>
        simp only [List.length_cons] at hi; simpa using ih.2.2.2 i (Nat.lt_of_succ_lt_succ hi)

private theorem sigmaAux_diff_props {r base : ℕ} :
    ∀ {xs : List ℕ}, xs.Pairwise (· ≥ ·) → (∀ x ∈ xs, base + r + 1 ≤ x) →
      (∀ y ∈ List.zipWith (· - ·) xs (sigmaAux r base xs).2, r < y ∧ y % 2 = (r + 1) % 2) ∧
        (List.zipWith (· - ·) xs (sigmaAux r base xs).2).Pairwise (· ≥ ·) ∧
        (sigmaAux r base xs).2.sum + (List.zipWith (· - ·) xs (sigmaAux r base xs).2).sum =
          xs.sum ∧
        (∀ i : ℕ, i < xs.length →
          (sigmaAux r base xs).2[i]?.getD 0 +
            (List.zipWith (· - ·) xs (sigmaAux r base xs).2)[i]?.getD 0 = xs[i]?.getD 0)
  | [], _, _ => by simp [sigmaAux]
  | x :: tl, hpw, hlb => by
    have hhead := sigmaAux_head_bound_and_parity hpw hlb
    have hspec := hhead.2 x tl rfl; rw [List.pairwise_cons] at hpw
    have ih := sigmaAux_diff_props hpw.2 fun z hz ↦ hlb z (by simp [hz])
    set sCurr := (sigmaAux r base (x :: tl)).1; set sNext := (sigmaAux r base tl).1
    have hzip : List.zipWith (· - ·) (x :: tl) (sigmaAux r base (x :: tl)).2 =
        (x - sCurr) :: List.zipWith (· - ·) tl (sigmaAux r base tl).2 := rfl
    have hσ : (sigmaAux r base (x :: tl)).2 = sCurr :: (sigmaAux r base tl).2 := rfl
    rw [hzip, hσ]; refine ⟨?_, ?_, ?_, ?_⟩
    · intro y hy; rcases List.mem_cons.mp hy with rfl | hy'
      exacts [⟨by omega, hspec.2.1⟩, ih.1 y hy']
    · rw [List.pairwise_cons]; refine ⟨fun z hz ↦ ?_, ih.2.1⟩
      cases tl with
      | nil => simp at hz
      | cons y tl' =>
        have hyspec := (sigmaAux_head_bound_and_parity hpw.2
          fun w hw ↦ hlb w (by simp [hw])).2 y tl' rfl
        have hyx : y ≤ x := hpw.1 y (by simp)
        have hdiff_le : y - sNext ≤ x - sCurr := by
          by_cases hxy : x = y
          · have hpar_eq : (x - sNext) % 2 = (r + 1) % 2 := hxy ▸ hyspec.2.1
            have hs_eq : sCurr = sNext := by
              change sigmaStep r x sNext = sNext; simp [sigmaStep, hpar_eq]
            omega
          · have hs_ub : sCurr ≤ sNext + 1 := hspec.2.2.2; omega
        have htail_zip : List.zipWith (· - ·) (y :: tl') (sigmaAux r base (y :: tl')).2 =
            (y - sNext) :: List.zipWith (· - ·) tl' (sigmaAux r base tl').2 := rfl
        rw [htail_zip] at hz; rcases List.mem_cons.mp hz with rfl | hz'
        · exact hdiff_le
        · have hzip_pw := ih.2.1; rw [htail_zip, List.pairwise_cons] at hzip_pw
          exact le_trans (hzip_pw.1 z hz') hdiff_le
    · simp only [List.sum_cons]; have hsum := ih.2.2.1; omega
    · intro i hi; cases i with
      | zero => simp only [List.getElem?_cons_zero, Option.getD_some]; omega
      | succ i =>
        simp only [List.length_cons] at hi; simpa using ih.2.2.2 i (Nat.lt_of_succ_lt_succ hi)

private theorem sigmaAux_take_listPartwiseAdd {r : ℕ} :
    ∀ (m l : List ℕ), l.Pairwise (· ≥ ·) →
      (∀ i : ℕ, l[i]?.getD 0 ≤ l[i + 1]?.getD 0 + 1) →
      (∀ b ∈ m, b % 2 = (r + 1) % 2) →
      sigmaAux r (l[m.length]?.getD 0) ((listPartwiseAdd l m).take m.length) =
        (l[0]?.getD 0, (List.range m.length).map fun i ↦ l[i]?.getD 0)
  | [], l, _, _, _ => by simp [sigmaAux]
  | b :: m, l, hl_pw, hl_step, hm_par => by
    have htake : (listPartwiseAdd l (b :: m)).take (b :: m).length =
        (l[0]?.getD 0 + b) :: (listPartwiseAdd l.tail m).take m.length := by
      cases l <;> simp
    have hl_tail_step : ∀ i : ℕ, l.tail[i]?.getD 0 ≤ l.tail[i + 1]?.getD 0 + 1 := fun i ↦ by
      rw [getElem?_getD_tail, getElem?_getD_tail]; exact hl_step (i + 1)
    have hbase : l.tail[m.length]?.getD 0 = l[(b :: m).length]?.getD 0 := by
      rw [getElem?_getD_tail, List.length_cons]
    have ih := sigmaAux_take_listPartwiseAdd m l.tail hl_pw.tail hl_tail_step
      fun c hc ↦ hm_par c (by simp [hc])
    rw [hbase] at ih; rw [htake, sigmaAux, ih]
    have hle : l[1]?.getD 0 ≤ l[0]?.getD 0 := getElem?_getD_le_of_pairwise_ge hl_pw (by omega)
    have hstep0 : l[0]?.getD 0 ≤ l[1]?.getD 0 + 1 := hl_step 0
    have hb_par : b % 2 = (r + 1) % 2 := hm_par b (by simp)
    have hstep_val : sigmaStep r (l[0]?.getD 0 + b) (l.tail[0]?.getD 0) = l[0]?.getD 0 := by
      rw [getElem?_getD_tail]; dsimp only [sigmaStep]
      rcases eq_or_lt_of_le hle with h_eq | h_lt
      · have h_eq' : l[0]?.getD 0 = l[1]?.getD 0 := h_eq.symm
        rw [h_eq', Nat.add_sub_cancel_left, ite_eq_left_iff.mpr fun hn ↦ absurd hb_par hn]
      · have h_succ : l[0]?.getD 0 = l[1]?.getD 0 + 1 := by omega
        have hne : (l[0]?.getD 0 + b - l[1]?.getD 0) % 2 ≠ (r + 1) % 2 := by omega
        rw [ite_eq_right_iff.mpr fun hp ↦ absurd hp hne]; exact h_succ.symm
    rw [hstep_val]; refine Prod.ext rfl ?_
    simp only [List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map,
      Function.comp_def, getElem?_getD_tail]

/-! ### Forward Map `mexToOverpartition` (`P_r^{\mathrm{mex}}(n) → \overline{P}_r(n)`) -/

private theorem prefix_lb_of_mem_mexPartitions {r n : ℕ} {κ : Nat.Partition n}
    (hκ : κ ∈ mexPartitions r n) :
    let m := κ.mex
    let base := m - 1
    let pref := (κ.parts.sort (· ≥ ·)).takeWhile (fun a ↦ decide (m < a))
    ∀ a ∈ pref, base + r + 1 ≤ a := by
  intro m base pref a ha; have hm_pos : 0 < m := mex_pos κ
  obtain ⟨haw, hdec⟩ := mem_of_mem_takeWhile ha; have hgt : m < a := by simpa using hdec
  have hamem : a ∈ κ.parts := (Multiset.mem_sort (· ≥ ·)).mp haw
  have hmex := mem_mexPartitions.mp hκ; rw [hasMexSeqAtLeast_iff] at hmex
  have hge : m + r ≤ a := by
    by_contra! hlt; exact hmex (a - m) (by omega) ((show m + (a - m) = a by omega).symm ▸ hamem)
  omega

private theorem suffix_props {n : ℕ} (κ : Nat.Partition n) :
    let w := κ.parts.sort (· ≥ ·); let m := κ.mex; let base := m - 1
    let suff := w.dropWhile (fun a ↦ decide (m < a))
    suff.Pairwise (· ≥ ·) ∧ (∀ a ∈ suff, 0 < a ∧ a < m) ∧ (∀ t, 0 < t → t < m → t ∈ suff) ∧
      (0 < base → suff[0]?.getD 0 = base) ∧ (base = 0 → suff = []) ∧
      (∀ i : ℕ, suff[i]?.getD 0 ≤ suff[i + 1]?.getD 0 + 1) := by
  intro w m base suff
  have hpw : w.Pairwise (· ≥ ·) := Multiset.pairwise_sort κ.parts (· ≥ ·)
  have hsuff_pw : suff.Pairwise (· ≥ ·) := hpw.sublist (List.dropWhile_sublist _)
  have hsuff_lt : ∀ a ∈ suff, a < m := by
    have hdrop : ∀ l : List ℕ, l.Pairwise (· ≥ ·) →
        ∀ a ∈ l.dropWhile (fun x ↦ decide (m < x)), a ≤ m := by
      intro l hl a ha; induction l with
      | nil => simp at ha
      | cons x xs ih =>
        rw [List.pairwise_cons] at hl; rw [List.dropWhile_cons] at ha; split_ifs at ha with hx
        · exact ih hl.2 ha
        · simp only [decide_eq_true_eq, not_lt] at hx
          rcases List.mem_cons.mp ha with rfl | ha'; exacts [hx, le_trans (hl.1 a ha') hx]
    intro a ha
    have hamem : a ∈ κ.parts := (Multiset.mem_sort (· ≥ ·)).mp (mem_of_mem_dropWhile ha)
    have hne : a ≠ m := fun heq ↦ mex_notMem_parts κ (by subst heq; exact hamem)
    have hle := hdrop w hpw a ha; omega
  have hsuff_pos_lt : ∀ a ∈ suff, 0 < a ∧ a < m := fun a ha ↦
    ⟨κ.parts_pos ((Multiset.mem_sort (· ≥ ·)).mp (mem_of_mem_dropWhile ha)), hsuff_lt a ha⟩
  have hmem_suff : ∀ t, 0 < t → t < m → t ∈ suff := fun t ht0 htm ↦ by
    have htw : t ∈ w := (Multiset.mem_sort (· ≥ ·)).mpr (mem_parts_of_pos_of_lt_mex ht0 htm)
    have hsplit : w.takeWhile (fun a ↦ decide (m < a)) ++ suff = w :=
      List.takeWhile_append_dropWhile
    rw [← hsplit, List.mem_append] at htw; rcases htw with hpref | hsuff_mem
    · have hgt : m < t := by simpa using (mem_of_mem_takeWhile hpref).2
      omega
    · exact hsuff_mem
  have hhead : 0 < base → suff[0]?.getD 0 = base := fun hbase ↦ by
    have hm_pos : 0 < m := mex_pos κ
    have hb_mem : base ∈ suff := hmem_suff base hbase (by omega)
    cases hs : suff with
    | nil => simp [hs] at hb_mem
    | cons a tl =>
      have ha_lt : a < m := (hsuff_pos_lt a (by simp [hs])).2
      have hb_le : base ≤ a := by
        rw [hs, List.mem_cons] at hb_mem; rcases hb_mem with rfl | hb_tl
        exacts [le_rfl, (List.pairwise_cons.mp (hs ▸ hsuff_pw)).1 base hb_tl]
      simp only [List.getElem?_cons_zero, Option.getD_some]; omega
  have hnil : base = 0 → suff = [] := fun hbase ↦ by
    cases hs : suff with
    | nil => rfl
    | cons a _ => have ha := hsuff_pos_lt a (by simp [hs]); omega
  have hstep : ∀ i : ℕ, suff[i]?.getD 0 ≤ suff[i + 1]?.getD 0 + 1 := by
    set q : Nat.Partition suff.sum := partitionOfList suff fun a ha ↦ (hsuff_pos_lt a ha).1
    have hq_sort : q.parts.sort (· ≥ ·) = suff := by
      rw [partitionOfList_parts]; exact sort_coe_of_pairwise hsuff_pw
    have hq_ng : HasNoGaps q := by
      rw [hasNoGaps_iff]; intro a ha t ht0 hta; rw [partitionOfList_parts, Multiset.mem_coe] at ha ⊢
      exact hmem_suff t ht0 (lt_of_le_of_lt hta (hsuff_pos_lt a ha).2)
    intro i; have h := (sort_parts_getD_step_of_hasNoGaps hq_ng i).2
    rw [hq_sort] at h; simpa only [List.getD_eq_getElem?_getD] using h
  exact ⟨hsuff_pw, hsuff_pos_lt, hmem_suff, hhead, hnil, hstep⟩

private theorem mex_decomp_props {r n : ℕ} {κ : Nat.Partition n} (hκ : κ ∈ mexPartitions r n) :
    let w := κ.parts.sort (· ≥ ·); let m := κ.mex; let base := m - 1
    let pref := w.takeWhile (fun a ↦ decide (m < a))
    let suff := w.dropWhile (fun a ↦ decide (m < a)); let σs := (sigmaAux r base pref).2
    let L := (σs ++ suff).filter (fun a ↦ decide (0 < a)); let M := List.zipWith (· - ·) pref σs
    L.Pairwise (· ≥ ·) ∧ (∀ a ∈ L, 0 < a) ∧
      (∀ i : ℕ, L[i]?.getD 0 ≤ L[i + 1]?.getD 0 + 1) ∧ M.Pairwise (· ≥ ·) ∧
      (∀ b ∈ M, r < b ∧ b % 2 = (r + 1) % 2) ∧ L.sum + M.sum = n ∧
      (∀ i : ℕ, L[i]?.getD 0 + M[i]?.getD 0 = w[i]?.getD 0) := by
  intro w m base pref suff σs L M
  have hpw : w.Pairwise (· ≥ ·) := Multiset.pairwise_sort κ.parts (· ≥ ·)
  have hpref_pw : pref.Pairwise (· ≥ ·) := hpw.sublist (List.takeWhile_sublist _)
  have hpref_lb : ∀ a ∈ pref, base + r + 1 ≤ a := prefix_lb_of_mem_mexPartitions hκ
  have hσ_props := sigmaAux_pairwise_and_step hpref_pw hpref_lb
  have hdiff_props := sigmaAux_diff_props hpref_pw hpref_lb
  have hsuff := suffix_props κ; have hlen_σ : σs.length = pref.length := sigmaAux_length r base pref
  have hS_pw : (σs ++ suff).Pairwise (· ≥ ·) := by
    rw [List.pairwise_append]; refine ⟨hσ_props.1, hsuff.1, fun s hs t ht ↦ ?_⟩
    have hs_ge := hσ_props.2.1 s hs; have ht_lt := (hsuff.2.1 t ht).2; omega
  have hS_step : ∀ i : ℕ, (σs ++ suff)[i]?.getD 0 ≤ (σs ++ suff)[i + 1]?.getD 0 + 1 := fun i ↦ by
    by_cases hi1 : i + 1 < σs.length
    · have hi : i < σs.length := by omega
      rw [List.getElem?_append_left hi, List.getElem?_append_left hi1]
      have h' := hσ_props.2.2.1 i (by change i < σs.length; exact hi)
      rwa [ite_eq_left_iff.mpr fun hn ↦ absurd (by change i + 1 < σs.length; exact hi1) hn] at h'
    · by_cases hi : i < σs.length
      · have heq : i + 1 = σs.length := by omega
        rw [List.getElem?_append_left hi, heq, List.getElem?_append_right le_rfl, Nat.sub_self]
        have hlen_i : ¬ i + 1 < (sigmaAux r base pref).2.length := by
          change ¬ i + 1 < σs.length; omega
        have h' := hσ_props.2.2.1 i (by change i < σs.length; exact hi)
        rw [ite_eq_right_iff.mpr fun hlt ↦ absurd hlt hlen_i] at h'
        rcases Nat.eq_zero_or_pos base with h0 | hpos
        · exact h'.trans (by omega)
        · rw [hsuff.2.2.2.1 hpos]; exact h'
      · have hi_ge : σs.length ≤ i := Nat.le_of_not_lt hi
        rw [List.getElem?_append_right hi_ge, List.getElem?_append_right (by omega),
          show i + 1 - σs.length = i - σs.length + 1 by omega]
        exact hsuff.2.2.2.2.2 (i - σs.length)
  have hL_pw : L.Pairwise (· ≥ ·) := hS_pw.filter _
  have hL_pos : ∀ a ∈ L, 0 < a := fun a ha ↦ by simpa using (List.mem_filter.mp ha).2
  have hL_step : ∀ i : ℕ, L[i]?.getD 0 ≤ L[i + 1]?.getD 0 + 1 := fun i ↦ by
    rw [filter_pos_getElem?_getD hS_pw i, filter_pos_getElem?_getD hS_pw (i + 1)]; exact hS_step i
  have hsum : L.sum + M.sum = n := by
    have hL_sum : L.sum = σs.sum + suff.sum := by rw [sum_filter_pos, List.sum_append]
    have hw_sum : pref.sum + suff.sum = n := by
      rw [← List.sum_append, List.takeWhile_append_dropWhile, Nat.Partition.sum_sort_parts]
    have hσM : σs.sum + M.sum = pref.sum := hdiff_props.2.2.1; omega
  have hget : ∀ i : ℕ, L[i]?.getD 0 + M[i]?.getD 0 = w[i]?.getD 0 := fun i ↦ by
    rw [filter_pos_getElem?_getD hS_pw i]
    have hlen_M : M.length = pref.length := by simp [M, List.length_zipWith, hlen_σ]
    rw [show w = pref ++ suff from (List.takeWhile_append_dropWhile).symm]
    by_cases hi : i < pref.length
    · rw [List.getElem?_append_left (hlen_σ ▸ hi), List.getElem?_append_left hi]
      exact hdiff_props.2.2.2 i hi
    · have hi_ge : pref.length ≤ i := Nat.le_of_not_lt hi; have hi_M : M.length ≤ i := by omega
      rw [List.getElem?_append_right (hlen_σ ▸ hi_ge), List.getElem?_append_right hi_ge,
        List.getElem?_eq_none hi_M, Option.getD_none, add_zero, hlen_σ]
  exact ⟨hL_pw, hL_pos, hL_step, hdiff_props.2.1, hdiff_props.1, hsum, hget⟩

/-- Forward map of the combinatorial bijection for `Theorem \ref{mexseqover}` (`1 ≤ r`): sends
each partition `κ ∈ P_r^{\mathrm{mex}}(n)` to a restricted overpartition in `\overline{P}_r(n)`.
When `κ` has no gaps (infinite mex sequence), it maps to `(κ', \varnothing)`; otherwise it applies
the repaired backwards parity recurrence `(x - s_next) % 2 = (r + 1) % 2` above `κ.mex`. -/
noncomputable def mexToOverpartition {r n : ℕ} (hr : 1 ≤ r) :
    {κ // κ ∈ mexPartitions r n} → {x // x ∈ restrictedOverpartitions r n} := fun κ ↦
  let w := κ.1.parts.sort (· ≥ ·); let m := κ.1.mex; let base := m - 1
  let pref := w.takeWhile (fun a ↦ decide (m < a)); let suff := w.dropWhile (fun a ↦ decide (m < a))
  let σs := (sigmaAux r base pref).2
  let L := (σs ++ suff).filter (fun a ↦ decide (0 < a)); let M := List.zipWith (· - ·) pref σs
  have hprops := mex_decomp_props κ.2
  have hM_rest : ∀ b ∈ M, r < b ∧ b % 2 = (r + 1) % 2 := hprops.2.2.2.2.1
  have hsum : L.sum + M.sum = n := hprops.2.2.2.2.2.1
  have hM_pos : ∀ b ∈ M, 0 < b := fun b hb ↦ lt_of_le_of_lt (by omega) (hM_rest b hb).1
  let lam' : Nat.Partition L.sum := partitionOfList L hprops.2.1
  have hlam'_ng : HasNoGaps lam' := by
    refine hasNoGaps_of_sorted_step fun i ↦ ?_
    have hsort : lam'.parts.sort (· ≥ ·) = L := by
      rw [partitionOfList_parts]; exact sort_coe_of_pairwise hprops.1
    rw [hsort]; simpa only [List.getD_eq_getElem?_getD] using hprops.2.2.1 i
  let k : Fin (n + 1) := ⟨L.sum, Nat.lt_succ_of_le (by omega)⟩
  let lam : Nat.Partition k.1 := lam'.conjugate
  have hlam : lam ∈ Nat.Partition.distincts k.1 :=
    hasNoGaps_iff_conjugate_mem_distincts.mp hlam'_ng
  have hMeq : M.sum = n - k.1 := by change M.sum = n - L.sum; omega
  let μ : Nat.Partition (n - k.1) :=
    Equiv.cast (congrArg Nat.Partition hMeq) (partitionOfList M hM_pos)
  have hμ : μ ∈ Nat.Partition.restricted (n - k.1) (fun a ↦ r < a ∧ a % 2 = (r + 1) % 2) := by
    simp only [Nat.Partition.restricted, Finset.mem_filter, Finset.mem_univ, true_and, μ]
    rw [TauCeti.parts_equivCast hMeq, partitionOfList_parts]
    exact fun a ha ↦ hM_rest a (Multiset.mem_coe.mp ha)
  (restrictedOverpartitionsEquiv r n).symm ⟨k, ⟨lam, hlam⟩, ⟨μ, hμ⟩⟩

private theorem mexToOverpartition_equiv_eq {r n : ℕ} (hr : 1 ≤ r)
    (κ : {κ // κ ∈ mexPartitions r n}) :
    let w := κ.1.parts.sort (· ≥ ·); let m := κ.1.mex; let base := m - 1
    let pref := w.takeWhile (fun a ↦ decide (m < a))
    let suff := w.dropWhile (fun a ↦ decide (m < a)); let σs := (sigmaAux r base pref).2
    let L := (σs ++ suff).filter (fun a ↦ decide (0 < a)); let M := List.zipWith (· - ·) pref σs
    let y := restrictedOverpartitionsEquiv r n (mexToOverpartition hr κ)
    y.1.1 = L.sum ∧
      y.2.1.1.parts = (partitionOfList L (mex_decomp_props κ.2).2.1).conjugate.parts ∧
      y.2.2.1.parts = (M : Multiset ℕ) := by
  dsimp only [mexToOverpartition]; rw [(restrictedOverpartitionsEquiv r n).apply_symm_apply]
  refine ⟨rfl, rfl, ?_⟩
  rw [TauCeti.parts_equivCast (by dsimp only; have := (mex_decomp_props κ.2).2.2.2.2.2.1; omega),
    partitionOfList_parts]

/-- On a partition with no gaps (`HasNoGaps κ.1`), `mexToOverpartition` splits `κ` into
`(κ.1.conjugate, default)` under `restrictedOverpartitionsEquiv r n`. -/
theorem mexToOverpartition_of_hasNoGaps {r n : ℕ} (hr : 1 ≤ r)
    {κ : {κ // κ ∈ mexPartitions r n}} (hng : HasNoGaps κ.1) :
    (restrictedOverpartitionsEquiv r n (mexToOverpartition hr κ)).1.1 = n ∧
      (restrictedOverpartitionsEquiv r n (mexToOverpartition hr κ)).2.1.1.parts =
        κ.1.conjugate.parts ∧
      (restrictedOverpartitionsEquiv r n (mexToOverpartition hr κ)).2.2.1.parts = 0 := by
  have htop : ∀ a ∈ κ.1.parts, a < κ.1.mex :=
    mexSeqLen_eq_top_iff.mp (hasNoGaps_iff_mexSeqLen_eq_top.mp hng)
  have hpref : (κ.1.parts.sort (· ≥ ·)).takeWhile (fun a ↦ decide (κ.1.mex < a)) = [] := by
    refine takeWhile_eq_nil_of_forall_neg fun a ha ↦ ?_
    have halt := htop a ((Multiset.mem_sort (· ≥ ·)).mp ha)
    simp only [decide_eq_false_iff_not, not_lt]; exact halt.le
  have hsuff : (κ.1.parts.sort (· ≥ ·)).dropWhile (fun a ↦ decide (κ.1.mex < a)) =
      κ.1.parts.sort (· ≥ ·) := by
    have hsplit : (κ.1.parts.sort (· ≥ ·)).takeWhile (fun a ↦ decide (κ.1.mex < a)) ++
        (κ.1.parts.sort (· ≥ ·)).dropWhile (fun a ↦ decide (κ.1.mex < a)) =
        κ.1.parts.sort (· ≥ ·) := List.takeWhile_append_dropWhile
    simpa [hpref] using hsplit
  have hL :
      ((sigmaAux r (κ.1.mex - 1) ((κ.1.parts.sort (· ≥ ·)).takeWhile
          (fun a ↦ decide (κ.1.mex < a)))).2 ++
        (κ.1.parts.sort (· ≥ ·)).dropWhile (fun a ↦ decide (κ.1.mex < a))).filter
          (fun a ↦ decide (0 < a)) = κ.1.parts.sort (· ≥ ·) := by
    rw [hpref, hsuff, sigmaAux, List.nil_append]
    exact List.filter_eq_self.mpr fun a ha ↦ by
      simpa using κ.1.parts_pos ((Multiset.mem_sort (· ≥ ·)).mp ha)
  have hM :
      List.zipWith (· - ·)
        ((κ.1.parts.sort (· ≥ ·)).takeWhile (fun a ↦ decide (κ.1.mex < a)))
        (sigmaAux r (κ.1.mex - 1) ((κ.1.parts.sort (· ≥ ·)).takeWhile
          (fun a ↦ decide (κ.1.mex < a)))).2 = [] := by simp [hpref, sigmaAux]
  obtain ⟨h1, h2, h3⟩ := mexToOverpartition_equiv_eq hr κ; rw [hL] at h1; rw [hM] at h3
  have hL_parts : (partitionOfList _ (mex_decomp_props κ.2).2.1).parts = κ.1.parts := by
    rw [partitionOfList_parts, hL, Multiset.sort_eq]
  exact ⟨h1.trans (Nat.Partition.sum_sort_parts κ.1),
    h2.trans (conjugate_parts_eq_of_parts_eq hL_parts), h3⟩

/-- On a partition with no gaps (`HasNoGaps κ.1`), `mexToOverpartition` evaluates directly to
`(κ.1.conjugate, κ.1.conjugate.parts.toFinset)`. -/
theorem mexToOverpartition_apply_of_hasNoGaps {r n : ℕ} (hr : 1 ≤ r)
    {κ : {κ // κ ∈ mexPartitions r n}} (hng : HasNoGaps κ.1) :
    (mexToOverpartition hr κ).1 = (κ.1.conjugate, κ.1.conjugate.parts.toFinset) := by
  have h := mexToOverpartition_of_hasNoGaps hr hng; set x := mexToOverpartition hr κ
  have hx_eq : x = (restrictedOverpartitionsEquiv r n).symm (restrictedOverpartitionsEquiv r n x) :=
    ((restrictedOverpartitionsEquiv r n).symm_apply_apply x).symm
  have h1 : x.1.1.parts = κ.1.conjugate.parts := by
    conv_lhs => rw [hx_eq]
    rw [restrictedOverpartitionsEquiv_symm_apply_fst_parts, h.2.1, h.2.2, add_zero]
  have h2 : x.1.2 = κ.1.conjugate.parts.toFinset := by
    conv_lhs => rw [hx_eq]
    rw [restrictedOverpartitionsEquiv_symm_apply_snd, h.2.1]
  exact Prod.ext (Nat.Partition.ext h1) h2

/-- Infinite-mex-sequence form of `mexToOverpartition_apply_of_hasNoGaps`. -/
theorem mexToOverpartition_apply_of_mexSeqLen_eq_top {r n : ℕ} (hr : 1 ≤ r)
    {κ : {κ // κ ∈ mexPartitions r n}} (htop : mexSeqLen κ.1 = ⊤) :
    (mexToOverpartition hr κ).1 = (κ.1.conjugate, κ.1.conjugate.parts.toFinset) :=
  mexToOverpartition_apply_of_hasNoGaps hr (hasNoGaps_iff_mexSeqLen_eq_top.mpr htop)

/-! ### Inverse Map `overpartitionToMex` (`\overline{P}_r(n) → P_r^{\mathrm{mex}}(n)`) -/

private theorem partwiseAdd_conjugate_mex_and_mem {r n : ℕ} (hr : 1 ≤ r)
    (x : {x // x ∈ restrictedOverpartitions r n}) :
    let y := restrictedOverpartitionsEquiv r n x; let lam := y.2.1.1; let μ := y.2.2.1
    let hsum : y.1.1 + (n - y.1.1) = n := Nat.add_sub_of_le (Nat.lt_succ_iff.mp y.1.2)
    let κ : Nat.Partition n :=
      Equiv.cast (congrArg Nat.Partition hsum) (partwiseAdd lam.conjugate μ)
    let L := lam.conjugate.parts.sort (· ≥ ·); let M := μ.parts.sort (· ≥ ·)
    κ.mex = L[M.length]?.getD 0 + 1 ∧ HasMexSeqAtLeast r κ ∧
      (κ.parts.sort (· ≥ ·)).takeWhile (fun a ↦ decide (κ.mex < a)) =
        (listPartwiseAdd L M).take M.length ∧
      (κ.parts.sort (· ≥ ·)).dropWhile (fun a ↦ decide (κ.mex < a)) = L.drop M.length := by
  intro y lam μ hsum κ L M; set m := M.length; set b := L[m]?.getD 0
  have hlam_ng : HasNoGaps lam.conjugate :=
    mem_noGapsPartitions.mp (mem_distincts_iff_conjugate_mem_noGaps.mp y.2.1.2)
  have hL_pw : L.Pairwise (· ≥ ·) := Multiset.pairwise_sort lam.conjugate.parts (· ≥ ·)
  have hM_rest : ∀ c ∈ M, r < c ∧ c % 2 = (r + 1) % 2 := fun c hc ↦ by
    have hμ := y.2.2.2
    simp only [Nat.Partition.restricted, Finset.mem_filter, Finset.mem_univ, true_and] at hμ
    exact hμ c ((Multiset.mem_sort (· ≥ ·)).mp hc)
  have hκ_parts : κ.parts = (partwiseAdd lam.conjugate μ).parts := TauCeti.parts_equivCast hsum _
  have hκ_sort : κ.parts.sort (· ≥ ·) = listPartwiseAdd L M := by
    rw [← sort_parts_partwiseAdd lam.conjugate μ]; exact congrArg (Multiset.sort · (· ≥ ·)) hκ_parts
  have hhead_ge : ∀ i < m, b + r + 1 ≤ (listPartwiseAdd L M)[i]?.getD 0 := fun i hi ↦ by
    have hrc : r < M[i] := (hM_rest M[i] (List.getElem_mem hi)).1
    have hL_le : b ≤ L[i]?.getD 0 := getElem?_getD_le_of_pairwise_ge hL_pw (by omega)
    rw [getElem?_getD_listPartwiseAdd, List.getElem?_eq_getElem hi, Option.getD_some]; omega
  have htail_le : ∀ i, m ≤ i → (listPartwiseAdd L M)[i]?.getD 0 ≤ b := fun i hi ↦ by
    rw [getElem?_getD_listPartwiseAdd, List.getElem?_eq_none hi, Option.getD_none, add_zero]
    exact getElem?_getD_le_of_pairwise_ge hL_pw hi
  have hmiss : ∀ j < r, b + 1 + j ∉ κ.parts := fun j hj hmem ↦ by
    obtain ⟨i, hi, hi_eq⟩ := List.mem_iff_getElem.mp
      (show b + 1 + j ∈ listPartwiseAdd L M by rw [← hκ_sort, Multiset.mem_sort]; exact hmem)
    have hget : (listPartwiseAdd L M)[i]?.getD 0 = b + 1 + j := by
      simp [List.getElem?_eq_getElem hi, hi_eq]
    by_cases him : i < m
    · have := hhead_ge i him; omega
    · have := htail_le i (Nat.le_of_not_lt him); omega
  have hlt_mem : ∀ t, 0 < t → t < b + 1 → t ∈ κ.parts := fun t ht0 htb ↦ by
    have hmem_drop : t ∈ L.drop m := by
      refine mem_drop_of_hasNoGaps hlam_ng m t ht0 ?_
      rw [List.getD_eq_getElem?_getD]; change t ≤ b; omega
    rw [← drop_listPartwiseAdd_length_right L M] at hmem_drop
    rw [← Multiset.mem_sort (· ≥ ·), hκ_sort]; exact List.mem_of_mem_drop hmem_drop
  have hmex : κ.mex = b + 1 :=
    mex_eq_iff_mem.mpr ⟨Nat.succ_pos b, by simpa using hmiss 0 (by omega), hlt_mem⟩
  have hhas : HasMexSeqAtLeast r κ := by rw [hasMexSeqAtLeast_iff, hmex]; exact hmiss
  have htake : (listPartwiseAdd L M).takeWhile (fun a ↦ decide (b + 1 < a)) =
      (listPartwiseAdd L M).take m := by
    have hlen_le : m ≤ (listPartwiseAdd L M).length := by
      rw [length_listPartwiseAdd]; exact le_max_right _ _
    have hsplit : (listPartwiseAdd L M).take m ++ (listPartwiseAdd L M).drop m =
        listPartwiseAdd L M := List.take_append_drop m (listPartwiseAdd L M)
    have hpref_all : ∀ a ∈ (listPartwiseAdd L M).take m, decide (b + 1 < a) = true := fun a ha ↦ by
      obtain ⟨i, hi, hi_eq⟩ := List.mem_iff_getElem.mp ha
      have him : i < m := lt_of_lt_of_le hi (List.length_take_le m (listPartwiseAdd L M))
      have hiK : i < (listPartwiseAdd L M).length := lt_of_lt_of_le him hlen_le
      have hget : (listPartwiseAdd L M)[i]?.getD 0 = a := by
        rw [List.getElem?_eq_getElem hiK, Option.getD_some, ← hi_eq, List.getElem_take]
      have hge := hhead_ge i him; simp only [decide_eq_true_eq]; omega
    have hdrop_nil :
        ((listPartwiseAdd L M).drop m).takeWhile (fun a ↦ decide (b + 1 < a)) = [] := by
      refine takeWhile_eq_nil_of_forall_neg fun a ha ↦ ?_
      obtain ⟨i, hi, hi_eq⟩ := List.mem_iff_getElem.mp ha
      have hiK : m + i < (listPartwiseAdd L M).length := by rw [List.length_drop] at hi; omega
      have hget : (listPartwiseAdd L M)[m + i]?.getD 0 = a := by
        rw [List.getElem?_eq_getElem hiK, Option.getD_some, ← hi_eq, List.getElem_drop]
      have hle := htail_le (m + i) (by omega); simp only [decide_eq_false_iff_not, not_lt]; omega
    conv_lhs => rw [← hsplit]
    rw [takeWhile_append_of_pos _ _ hpref_all, hdrop_nil, List.append_nil]
  have hdrop : (listPartwiseAdd L M).dropWhile (fun a ↦ decide (b + 1 < a)) = L.drop m := by
    have h1 : (listPartwiseAdd L M).takeWhile (fun a ↦ decide (b + 1 < a)) ++
        (listPartwiseAdd L M).dropWhile (fun a ↦ decide (b + 1 < a)) = listPartwiseAdd L M :=
      List.takeWhile_append_dropWhile
    rw [htake] at h1
    rw [List.append_cancel_left (h1.trans (List.take_append_drop m _).symm),
      drop_listPartwiseAdd_length_right]
  rw [hκ_sort, hmex]; exact ⟨rfl, hhas, htake, hdrop⟩

/-- Inverse map of the combinatorial bijection for `Theorem \ref{mexseqover}` (`1 ≤ r`): sends
each restricted overpartition `(λ, μ) ∈ \overline{P}_r(n)` to `λ' ⊕ μ ∈ P_r^{\mathrm{mex}}(n)`. -/
noncomputable def overpartitionToMex {r n : ℕ} (hr : 1 ≤ r) :
    {x // x ∈ restrictedOverpartitions r n} → {κ // κ ∈ mexPartitions r n} := fun x ↦
  let y := restrictedOverpartitionsEquiv r n x
  let hsum : y.1.1 + (n - y.1.1) = n := Nat.add_sub_of_le (Nat.lt_succ_iff.mp y.1.2)
  let κ : Nat.Partition n :=
    Equiv.cast (congrArg Nat.Partition hsum) (partwiseAdd y.2.1.1.conjugate y.2.2.1)
  ⟨κ, mem_mexPartitions.mpr (partwiseAdd_conjugate_mex_and_mem hr x).2.1⟩

@[simp]
theorem overpartitionToMex_apply_parts {r n : ℕ} (hr : 1 ≤ r)
    (x : {x // x ∈ restrictedOverpartitions r n}) :
    (overpartitionToMex hr x).1.parts =
      (partwiseAdd (restrictedOverpartitionsEquiv r n x).2.1.1.conjugate
        (restrictedOverpartitionsEquiv r n x).2.2.1).parts := by
  dsimp [overpartitionToMex]
  exact TauCeti.parts_equivCast
    (Nat.add_sub_of_le (Nat.lt_succ_iff.mp (restrictedOverpartitionsEquiv r n x).1.2)) _

theorem overpartitionToMex_apply_sort_parts {r n : ℕ} (hr : 1 ≤ r)
    (x : {x // x ∈ restrictedOverpartitions r n}) :
    (overpartitionToMex hr x).1.parts.sort (· ≥ ·) =
      listPartwiseAdd
        ((restrictedOverpartitionsEquiv r n x).2.1.1.conjugate.parts.sort (· ≥ ·))
        ((restrictedOverpartitionsEquiv r n x).2.2.1.parts.sort (· ≥ ·)) := by
  rw [← sort_parts_partwiseAdd]
  exact congrArg (Multiset.sort · (· ≥ ·)) (overpartitionToMex_apply_parts hr x)

/-- Formula for `(overpartitionToMex hr x).1.mex` across all cases of `μ.parts.card` relative to
`λ.largestPart`. -/
theorem overpartitionToMex_mex_eq {r n : ℕ} (hr : 1 ≤ r)
    (x : {x // x ∈ restrictedOverpartitions r n}) :
    (overpartitionToMex hr x).1.mex =
      ((restrictedOverpartitionsEquiv r n x).2.1.1.conjugate.parts.sort
        (· ≥ ·))[(restrictedOverpartitionsEquiv r n x).2.2.1.parts.card]?.getD 0 + 1 := by
  simpa [overpartitionToMex, Multiset.length_sort] using
    (partwiseAdd_conjugate_mex_and_mem hr x).1

/-- Case `m = 0` (`μ = 0`) in `overpartitionToMex`: the output is `λ.conjugate`, which has no
gaps (`mexSeqLen = ⊤`) and minimal excludant `λ.parts.card + 1`. -/
theorem overpartitionToMex_of_snd_eq_zero {r n : ℕ} (hr : 1 ≤ r)
    {x : {x // x ∈ restrictedOverpartitions r n}}
    (hm : (restrictedOverpartitionsEquiv r n x).2.2.1.parts = 0) :
    HasNoGaps (overpartitionToMex hr x).1 ∧ mexSeqLen (overpartitionToMex hr x).1 = ⊤ ∧
      (overpartitionToMex hr x).1.parts =
        (restrictedOverpartitionsEquiv r n x).2.1.1.conjugate.parts ∧
      (overpartitionToMex hr x).1.mex =
        (restrictedOverpartitionsEquiv r n x).2.1.1.parts.card + 1 := by
  set y := restrictedOverpartitionsEquiv r n x
  have hκ_parts : (overpartitionToMex hr x).1.parts = y.2.1.1.conjugate.parts := by
    rw [overpartitionToMex_apply_parts, partwiseAdd_def, hm, Multiset.sort_zero,
      listPartwiseAdd_nil_right, Multiset.sort_eq]
  have hng : HasNoGaps (overpartitionToMex hr x).1 := by
    rw [hasNoGaps_iff_conjugate_mem_distincts]
    have hconj := conjugate_parts_eq_of_parts_eq hκ_parts
    simp only [Nat.Partition.distincts, Finset.mem_filter, Finset.mem_univ, true_and, hconj]
    rw [Nat.Partition.conjugate_conjugate]
    have hy := y.2.1.2
    simp only [Nat.Partition.distincts, Finset.mem_filter, Finset.mem_univ, true_and] at hy
    exact hy
  have htop : mexSeqLen (overpartitionToMex hr x).1 = ⊤ := hasNoGaps_iff_mexSeqLen_eq_top.mp hng
  have hmex : (overpartitionToMex hr x).1.mex = y.2.1.1.parts.card + 1 := by
    rw [mex_eq_largestPart_add_one_of_hasNoGaps hng,
      largestPart_eq_of_parts_eq hκ_parts, Nat.Partition.largestPart_conjugate]
  exact ⟨hng, htop, hκ_parts, hmex⟩

/-- Case `m < λ.largestPart` in `overpartitionToMex`: `κ.mex` equals `λ'_{m+1} + 1 > 1`. -/
theorem overpartitionToMex_mex_of_lt_largestPart {r n : ℕ} (hr : 1 ≤ r)
    {x : {x // x ∈ restrictedOverpartitions r n}}
    (hm_lt : (restrictedOverpartitionsEquiv r n x).2.2.1.parts.card <
      (restrictedOverpartitionsEquiv r n x).2.1.1.largestPart) :
    1 < (overpartitionToMex hr x).1.mex ∧
      (overpartitionToMex hr x).1.mex =
        ((restrictedOverpartitionsEquiv r n x).2.1.1.conjugate.parts.sort
          (· ≥ ·))[(restrictedOverpartitionsEquiv r n x).2.2.1.parts.card]?.getD 0 + 1 := by
  set y := restrictedOverpartitionsEquiv r n x
  have hlen : (y.2.1.1.conjugate.parts.sort (· ≥ ·)).length = y.2.1.1.largestPart := by
    rw [Multiset.length_sort, Nat.Partition.card_conjugate_parts]
  have hlt : y.2.2.1.parts.card < (y.2.1.1.conjugate.parts.sort (· ≥ ·)).length := hlen ▸ hm_lt
  have hpos : 0 < (y.2.1.1.conjugate.parts.sort (· ≥ ·))[y.2.2.1.parts.card]?.getD 0 := by
    rw [List.getElem?_eq_getElem hlt, Option.getD_some]
    exact y.2.1.1.conjugate.parts_pos ((Multiset.mem_sort (· ≥ ·)).mp (List.getElem_mem hlt))
  dsimp only [y] at hpos; have h := overpartitionToMex_mex_eq hr x; exact ⟨by omega, h⟩

/-- Case `m ≥ λ.largestPart` in `overpartitionToMex`: `κ.mex = 1`. -/
theorem overpartitionToMex_mex_of_largestPart_le {r n : ℕ} (hr : 1 ≤ r)
    {x : {x // x ∈ restrictedOverpartitions r n}}
    (hm_ge : (restrictedOverpartitionsEquiv r n x).2.1.1.largestPart ≤
      (restrictedOverpartitionsEquiv r n x).2.2.1.parts.card) :
    (overpartitionToMex hr x).1.mex = 1 := by
  set y := restrictedOverpartitionsEquiv r n x
  have hlen : (y.2.1.1.conjugate.parts.sort (· ≥ ·)).length = y.2.1.1.largestPart := by
    rw [Multiset.length_sort, Nat.Partition.card_conjugate_parts]
  have hnone : (y.2.1.1.conjugate.parts.sort (· ≥ ·))[y.2.2.1.parts.card]? = none :=
    List.getElem?_eq_none (hlen.symm ▸ hm_ge)
  rw [overpartitionToMex_mex_eq hr x, hnone, Option.getD_none]

/-! ### Bijection `mexSeqOverpartitionEquiv`, Theorem `\ref{mexseqover}`, and `r = 0` Sharpness -/

private theorem overpartitionToMex_mexToOverpartition {r n : ℕ} (hr : 1 ≤ r)
    (κ : {κ // κ ∈ mexPartitions r n}) :
    overpartitionToMex hr (mexToOverpartition hr κ) = κ := by
  apply Subtype.ext; apply Nat.Partition.sort_parts_injective; dsimp only
  have heq_y := mexToOverpartition_equiv_eq hr κ; rw [overpartitionToMex_apply_sort_parts]
  set y := restrictedOverpartitionsEquiv r n (mexToOverpartition hr κ)
  set w := κ.1.parts.sort (· ≥ ·); set m := κ.1.mex; set base := m - 1
  set pref := w.takeWhile (fun a ↦ decide (m < a)); set suff := w.dropWhile (fun a ↦ decide (m < a))
  set σs := (sigmaAux r base pref).2
  set L := (σs ++ suff).filter (fun a ↦ decide (0 < a)); set M := List.zipWith (· - ·) pref σs
  have hprops := mex_decomp_props κ.2
  have hL_sort : y.2.1.1.conjugate.parts.sort (· ≥ ·) = L := by
    have hconj : y.2.1.1.conjugate.parts = (partitionOfList L hprops.2.1).parts := by
      have h2 := conjugate_parts_eq_of_parts_eq heq_y.2.1
      rwa [Nat.Partition.conjugate_conjugate] at h2
    rw [hconj, partitionOfList_parts]; exact sort_coe_of_pairwise hprops.1
  have hM_sort : y.2.2.1.parts.sort (· ≥ ·) = M := by
    rw [heq_y.2.2]; exact sort_coe_of_pairwise hprops.2.2.2.1
  rw [hL_sort, hM_sort]; refine list_eq_of_pos_of_getElem?_getD_eq ?_ ?_ ?_
  · exact fun _ hc ↦ pos_of_mem_listPartwiseAdd hprops.2.1
      (fun b hb ↦ lt_of_le_of_lt (by omega) (hprops.2.2.2.2.1 b hb).1) hc
  · exact fun _ hc ↦ κ.1.parts_pos ((Multiset.mem_sort (· ≥ ·)).mp hc)
  · intro i; rw [getElem?_getD_listPartwiseAdd]; exact hprops.2.2.2.2.2.2 i

private theorem mexToOverpartition_overpartitionToMex {r n : ℕ} (hr : 1 ≤ r)
    (x : {x // x ∈ restrictedOverpartitions r n}) :
    mexToOverpartition hr (overpartitionToMex hr x) = x := by
  apply (restrictedOverpartitionsEquiv r n).injective
  set y := restrictedOverpartitionsEquiv r n x; set lam := y.2.1.1; set μ := y.2.2.1
  set L := lam.conjugate.parts.sort (· ≥ ·); set M := μ.parts.sort (· ≥ ·)
  have hL_pw : L.Pairwise (· ≥ ·) := Multiset.pairwise_sort lam.conjugate.parts (· ≥ ·)
  have hL_pos : ∀ a ∈ L, 0 < a := fun a ha ↦
    lam.conjugate.parts_pos ((Multiset.mem_sort (· ≥ ·)).mp ha)
  have hlam_ng : HasNoGaps lam.conjugate :=
    mem_noGapsPartitions.mp (mem_distincts_iff_conjugate_mem_noGaps.mp y.2.1.2)
  have hL_step : ∀ i : ℕ, L[i]?.getD 0 ≤ L[i + 1]?.getD 0 + 1 := fun i ↦ by
    simpa only [List.getD_eq_getElem?_getD] using (sort_parts_getD_step_of_hasNoGaps hlam_ng i).2
  have hM_par : ∀ b ∈ M, b % 2 = (r + 1) % 2 := fun b hb ↦ by
    have hμ := y.2.2.2
    simp only [Nat.Partition.restricted, Finset.mem_filter, Finset.mem_univ, true_and] at hμ
    exact (hμ b ((Multiset.mem_sort (· ≥ ·)).mp hb)).2
  have hκ_props := partwiseAdd_conjugate_mex_and_mem hr x
  have hσ_rec := sigmaAux_take_listPartwiseAdd M L hL_pw hL_step hM_par
  have hmex_eq : (overpartitionToMex hr x).1.mex = L[M.length]?.getD 0 + 1 := hκ_props.1
  have hbase_eq : (overpartitionToMex hr x).1.mex - 1 = L[M.length]?.getD 0 := by omega
  set κ' := (overpartitionToMex hr x).1
  have hL_out :
      ((sigmaAux r (κ'.mex - 1) ((κ'.parts.sort (· ≥ ·)).takeWhile
          (fun a ↦ decide (κ'.mex < a)))).2 ++
        (κ'.parts.sort (· ≥ ·)).dropWhile (fun a ↦ decide (κ'.mex < a))).filter
          (fun a ↦ decide (0 < a)) = L := by
    rw [show (κ'.parts.sort (· ≥ ·)).takeWhile (fun a ↦ decide (κ'.mex < a)) =
        (listPartwiseAdd L M).take M.length from hκ_props.2.2.1,
      show (κ'.parts.sort (· ≥ ·)).dropWhile (fun a ↦ decide (κ'.mex < a)) =
        L.drop M.length from hκ_props.2.2.2,
      hbase_eq, hσ_rec, padTake_add_drop_filter_pos L M hL_pos]
  have hM_out :
      List.zipWith (· - ·)
        ((κ'.parts.sort (· ≥ ·)).takeWhile (fun a ↦ decide (κ'.mex < a)))
        (sigmaAux r (κ'.mex - 1) ((κ'.parts.sort (· ≥ ·)).takeWhile
          (fun a ↦ decide (κ'.mex < a)))).2 = M := by
    rw [show (κ'.parts.sort (· ≥ ·)).takeWhile (fun a ↦ decide (κ'.mex < a)) =
        (listPartwiseAdd L M).take M.length from hκ_props.2.2.1,
      hbase_eq, hσ_rec, zipWith_sub_take_listPartwiseAdd L M]
  obtain ⟨hres_k, hres_lam, hres_μ⟩ := mexToOverpartition_equiv_eq hr (overpartitionToMex hr x)
  rw [hL_out] at hres_k; rw [hM_out] at hres_μ
  have hk_eq : (restrictedOverpartitionsEquiv r n
      (mexToOverpartition hr (overpartitionToMex hr x))).1 = y.1 := by
    apply Fin.ext; exact hres_k.trans (Nat.Partition.sum_sort_parts lam.conjugate)
  refine sigma_sub_both_ext hk_eq ?_ (hres_μ.trans (Multiset.sort_eq μ.parts (· ≥ ·)))
  have hpe : (partitionOfList _ (mex_decomp_props (overpartitionToMex hr x).2).2.1).parts =
      lam.conjugate.parts := by rw [partitionOfList_parts, hL_out, Multiset.sort_eq]
  have hconj := conjugate_parts_eq_of_parts_eq hpe
  rw [Nat.Partition.conjugate_conjugate] at hconj; exact hres_lam.trans hconj

/-- **Theorem `\ref{mexseqover}` (`L237-275`)**: explicit bijection between `P_r^{\mathrm{mex}}(n)`
and `\overline{P}_r(n)` for every `r ≥ 1` and `n : ℕ`. -/
noncomputable def mexSeqOverpartitionEquiv {r : ℕ} (hr : 1 ≤ r) (n : ℕ) :
    {κ // κ ∈ mexPartitions r n} ≃ {x // x ∈ restrictedOverpartitions r n} where
  toFun := mexToOverpartition hr
  invFun := overpartitionToMex hr
  left_inv := overpartitionToMex_mexToOverpartition hr
  right_inv := mexToOverpartition_overpartitionToMex hr

@[simp]
theorem mexSeqOverpartitionEquiv_apply {r : ℕ} (hr : 1 ≤ r) (n : ℕ)
    (κ : {κ // κ ∈ mexPartitions r n}) :
    mexSeqOverpartitionEquiv hr n κ = mexToOverpartition hr κ := by
  dsimp [mexSeqOverpartitionEquiv]

@[simp]
theorem mexSeqOverpartitionEquiv_symm_apply {r : ℕ} (hr : 1 ≤ r) (n : ℕ)
    (x : {x // x ∈ restrictedOverpartitions r n}) :
    (mexSeqOverpartitionEquiv hr n).symm x = overpartitionToMex hr x := by
  dsimp [mexSeqOverpartitionEquiv]

/-- **Theorem `\ref{mexseqover}` (`L237-239`)**: for every `r ≥ 1` and `n : ℕ`,
`\overline{p}_r(n) = p_r^{\mathrm{mex}}(n)`. -/
theorem restrictedOverpartitionCount_eq_mexPartitionCount {r : ℕ} (hr : 1 ≤ r) (n : ℕ) :
    restrictedOverpartitionCount r n = mexPartitionCount r n := by
  rw [restrictedOverpartitionCount_def, mexPartitionCount_def, ← Fintype.card_coe,
    ← Fintype.card_coe]
  exact (Fintype.card_congr (mexSeqOverpartitionEquiv hr n)).symm

private theorem sort_parts_cast_partitionOfList {n : ℕ} {w : List ℕ}
    (hw : ∀ a ∈ w, 0 < a) (hsum : w.sum = n) (hpw : w.Pairwise (· ≥ ·)) :
    (Equiv.cast (congrArg Nat.Partition hsum) (partitionOfList w hw)).parts.sort (· ≥ ·) =
      w := by
  rw [TauCeti.parts_equivCast hsum, partitionOfList_parts]; exact sort_coe_of_pairwise hpw

private def decPartListsFuel : ℕ → ℕ → ℕ → List (List ℕ)
  | 0, _, _ => []
  | _ + 1, _, 0 => [[]]
  | _ + 1, 0, _ + 1 => []
  | fuel + 1, m + 1, s + 1 =>
    (if m + 1 ≤ s + 1 then
      (decPartListsFuel fuel (m + 1) (s + 1 - (m + 1))).map ((m + 1) :: ·)
     else []) ++ decPartListsFuel fuel m (s + 1)

private theorem mem_decPartListsFuel :
    ∀ (fuel m s : ℕ), m + s < fuel → ∀ l : List ℕ,
      l ∈ decPartListsFuel fuel m s ↔
        l.Pairwise (· ≥ ·) ∧ (∀ a ∈ l, 0 < a ∧ a ≤ m) ∧ l.sum = s
  | 0, _, _, h, _ => by omega
  | _ + 1, _, 0, _, l => by
    simp only [decPartListsFuel, List.mem_singleton]
    refine ⟨by rintro rfl; simp, fun ⟨_, hpos, hsum⟩ ↦ ?_⟩; cases l with
    | nil => rfl
    | cons a _ => have := (hpos a (by simp)).1; simp at hsum; omega
  | _ + 1, 0, s + 1, _, l => by
    simp only [decPartListsFuel, List.not_mem_nil, false_iff, not_and]
    intro _ hpos hsum; cases l with
    | nil => simp at hsum
    | cons a _ => have := hpos a (by simp); omega
  | fuel + 1, m + 1, s + 1, hfuel, l => by
    have ih1 := mem_decPartListsFuel fuel (m + 1) (s + 1 - (m + 1))
    have ih2 := mem_decPartListsFuel fuel m (s + 1) (by omega)
    simp only [decPartListsFuel, List.mem_append]; constructor
    · rintro (hl | hl)
      · split_ifs at hl with hle
        · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hl
          obtain ⟨ht_pw, ht_pos, ht_sum⟩ := (ih1 (by omega) t).mp ht
          refine ⟨List.pairwise_cons.mpr ⟨fun a ha ↦ (ht_pos a ha).2, ht_pw⟩, ?_, ?_⟩
          · intro a ha; rcases List.mem_cons.mp ha with rfl | ha'
            exacts [⟨Nat.succ_pos m, le_rfl⟩, ht_pos a ha']
          · simp only [List.sum_cons, ht_sum]; omega
        · simp at hl
      · obtain ⟨hl_pw, hl_pos, hl_sum⟩ := (ih2 l).mp hl
        exact ⟨hl_pw, fun a ha ↦ ⟨(hl_pos a ha).1, le_trans (hl_pos a ha).2 (Nat.le_succ m)⟩,
          hl_sum⟩
    · rintro ⟨hl_pw, hl_pos, hl_sum⟩; cases l with
      | nil => simp at hl_sum
      | cons x xs =>
        rw [List.pairwise_cons] at hl_pw
        have hx := hl_pos x (by simp); simp only [List.sum_cons] at hl_sum
        rcases eq_or_lt_of_le hx.2 with hx_eq | hlt
        · left; rw [hx_eq] at hl_sum; have hle : m + 1 ≤ s + 1 := by omega
          rw [ite_eq_left_iff.mpr fun hn ↦ absurd hle hn, hx_eq]
          exact List.mem_map.mpr ⟨xs, (ih1 (by omega) xs).mpr ⟨hl_pw.2,
            fun a ha ↦ hl_pos a (by simp [ha]), by omega⟩, rfl⟩
        · right; refine (ih2 (x :: xs)).mpr ⟨List.pairwise_cons.mpr hl_pw, ?_, by simp [hl_sum]⟩
          intro a ha; rcases List.mem_cons.mp ha with rfl | ha'
          · exact ⟨hx.1, by omega⟩
          · exact ⟨(hl_pos a (by simp [ha'])).1, le_trans (hl_pw.1 a ha') (by omega)⟩

private theorem card_partition_filter_eq (n : ℕ) (P : Nat.Partition n → Prop) [DecidablePred P]
    (p : List ℕ → Bool) (hP : ∀ q : Nat.Partition n, P q ↔ p (q.parts.sort (· ≥ ·)) = true) :
    ((Finset.univ : Finset (Nat.Partition n)).filter P).card =
      (((decPartListsFuel (2 * n + 1) n n).dedup).filter p).length := by
  rw [← List.toFinset_card_of_nodup ((List.nodup_dedup _).filter p),
    ← Finset.card_image_of_injective _ (Nat.Partition.sort_parts_injective (n := n))]
  congr 1; ext w
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, List.mem_toFinset,
    List.mem_filter, List.mem_dedup]; constructor
  · rintro ⟨q, hq, rfl⟩
    exact ⟨(mem_decPartListsFuel (2 * n + 1) n n (by omega) _).mpr ⟨Multiset.pairwise_sort _ _,
      fun a ha ↦ ⟨q.parts_pos ((Multiset.mem_sort _).mp ha),
        q.le_of_mem_parts ((Multiset.mem_sort _).mp ha)⟩, Nat.Partition.sum_sort_parts q⟩,
      (hP q).mp hq⟩
  · rintro ⟨hw, hpw⟩
    obtain ⟨hpw_ge, hpos_le, hsum⟩ := (mem_decPartListsFuel (2 * n + 1) n n (by omega) w).mp hw
    have hpos : ∀ a ∈ w, 0 < a := fun a ha ↦ (hpos_le a ha).1
    let q : Nat.Partition n := Equiv.cast (congrArg Nat.Partition hsum) (partitionOfList w hpos)
    have hq_sort : q.parts.sort (· ≥ ·) = w := sort_parts_cast_partitionOfList hpos hsum hpw_ge
    exact ⟨q, (hP q).mpr (hq_sort ▸ hpw), hq_sort⟩

private theorem sum_range_eq_list_sum (f : ℕ → ℕ) :
    ∀ n : ℕ, ∑ k ∈ Finset.range n, f k = ((List.range n).map f).sum
  | 0 => rfl
  | n + 1 => by
    rw [Finset.sum_range_succ, sum_range_eq_list_sum f n, List.range_succ, List.map_append,
      List.sum_append, List.map_singleton, List.sum_singleton]

private theorem restrictedOverpartitionCount_eq_computable (r n : ℕ) :
    restrictedOverpartitionCount r n =
      ((List.range (n + 1)).map fun k ↦
        ((decPartListsFuel (2 * k + 1) k k).dedup.filter (fun l ↦ decide l.Nodup)).length *
          ((decPartListsFuel (2 * (n - k) + 1) (n - k) (n - k)).dedup.filter
            (fun l ↦ l.all (fun a ↦ decide (r < a) &&
              decide (a % 2 = (r + 1) % 2)))).length).sum := by
  rw [restrictedOverpartitionCount_def, ← Fintype.card_coe,
    Fintype.card_congr (restrictedOverpartitionsEquiv r n), Fintype.card_sigma]
  simp only [Fintype.card_prod, Fintype.card_coe]
  rw [Fin.sum_univ_eq_sum_range (fun k ↦ (Nat.Partition.distincts k).card *
      (Nat.Partition.restricted (n - k) (fun a ↦ r < a ∧ a % 2 = (r + 1) % 2)).card) (n + 1),
    ← sum_range_eq_list_sum]
  refine Finset.sum_congr rfl fun k _ ↦ congrArg₂ (· * ·) ?_ ?_
  · refine card_partition_filter_eq k _ (fun l ↦ decide l.Nodup) fun q ↦ ?_
    simp only [decide_eq_true_eq, ← Multiset.coe_nodup, Multiset.sort_eq]
  · refine card_partition_filter_eq (n - k) _
      (fun l ↦ l.all (fun a ↦ decide (r < a) && decide (a % 2 = (r + 1) % 2))) fun q ↦ ?_
    simp only [List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq, Multiset.mem_sort]

/-- Sharpness of `1 ≤ r` in `Theorem \ref{mexseqover}`: at `r = 0` and `n = 2`,
`p_0^{\mathrm{mex}}(2) = 2 ≠ 3 = \overline{p}_0(2)`. -/
theorem mexPartitionCount_zero_two_ne_restrictedOverpartitionCount :
    mexPartitionCount 0 2 ≠ restrictedOverpartitionCount 0 2 := by
  have hm : mexPartitionCount 0 2 = 2 := by
    rw [mexPartitionCount_def, show mexPartitions 0 2 = Finset.univ by
      ext p; simp [mem_mexPartitions, hasMexSeqAtLeast_iff]]
    rw [← Finset.filter_true (s := (Finset.univ : Finset (Nat.Partition 2))),
      card_partition_filter_eq 2 _ (fun _ ↦ true) (fun _ ↦ by simp)]
    decide
  have hr0 : restrictedOverpartitionCount 0 2 = 3 := by
    rw [restrictedOverpartitionCount_eq_computable]; decide
  omega

/-! ### Examples (a)–(c) (`L279-287`) and Table `\ref{rex}` (`L289-299`) -/

private theorem conjugate_partitionOfList_eq {l m : List ℕ}
    (hl : ∀ a ∈ l, 0 < a) (hm : ∀ a ∈ m, 0 < a) (hsum : l.sum = m.sum)
    (hlmax : ∀ a ∈ l, a ≤ l.sum)
    (hcnt : ∀ a ∈ Finset.Icc 1 l.sum,
      (∑ k ∈ Finset.range l.sum,
        if ((l : Multiset ℕ).filter (k < ·)).card = a then 1 else 0) = m.count a) :
    (partitionOfList l hl).conjugate.parts = (m : Multiset ℕ) := by
  set q : Nat.Partition l.sum :=
    Equiv.cast (congrArg Nat.Partition hsum.symm) (partitionOfList m hm)
  have hq : q.parts = (m : Multiset ℕ) := by
    rw [TauCeti.parts_equivCast hsum.symm, partitionOfList_parts]
  rw [← hq]; refine Nat.Partition.parts_eq_of_count_succ fun k ↦ ?_
  have hcount : ∀ p : Nat.Partition l.sum, ∀ a, 0 < a → p.conjugate.parts.count a =
      ∑ b ∈ Finset.range p.largestPart, if (p.parts.filter (b < ·)).card = a then 1 else 0 := by
    intro p a ha
    have hmap : (p.conjugate.parts.map (fun x ↦ if x = a then 1 else 0)).sum =
        p.conjugate.parts.count a := by
      induction p.conjugate.parts using Multiset.induction with
      | empty => simp
      | cons x s ih =>
        rw [Multiset.map_cons, Multiset.sum_cons, ih, Multiset.count_cons]; split_ifs <;> omega
    rw [← hmap, Nat.Partition.sum_map_conjugate_parts p (fun x ↦ if x = a then 1 else 0)
      (by simp [ha.ne'.symm]) (fun i hi ↦ Nat.Partition.le_largestPart_of_mem hi)]
  rw [hcount _ (k + 1) (Nat.succ_pos k), hq]
  have hzero : ∀ b ∈ Finset.range (partitionOfList l hl).largestPart,
      ((partitionOfList l hl).parts.filter (b < ·)).card = k + 1 → k + 1 ≤ l.sum := fun b _ hc ↦
    calc k + 1 = ((partitionOfList l hl).parts.filter (b < ·)).card := hc.symm
      _ ≤ (partitionOfList l hl).parts.card := Multiset.card_le_card (Multiset.filter_le _ _)
      _ ≤ l.sum := (partitionOfList l hl).card_parts_le
  by_cases hle : k + 1 ≤ l.sum
  · have hrange : (partitionOfList l hl).largestPart ≤ l.sum := by
      rcases Nat.eq_zero_or_pos l.sum with h0 | hpos
      · omega
      · exact hlmax _ (Multiset.mem_coe.mp
          (partitionOfList_parts l hl ▸ Nat.Partition.largestPart_mem_parts hpos _))
    have hsplit := Finset.sum_range_add_sum_Ico
      (fun b ↦ if ((l : Multiset ℕ).filter (b < ·)).card = k + 1 then 1 else 0) hrange
    have hico : ∑ b ∈ Finset.Ico (partitionOfList l hl).largestPart l.sum,
        (if ((l : Multiset ℕ).filter (b < ·)).card = k + 1 then 1 else 0) = 0 := by
      refine Finset.sum_eq_zero fun b hb ↦ ?_; rw [Finset.mem_Ico] at hb
      have hfil : ((l : Multiset ℕ).filter (b < ·)) = 0 := by
        rw [Multiset.filter_eq_nil]; intro x hx
        have hxle : x ≤ (partitionOfList l hl).largestPart := Nat.Partition.le_largestPart_of_mem hx
        omega
      simp [hfil]
    rw [hico, add_zero] at hsplit
    rw [partitionOfList_parts, hsplit, hcnt _ (Finset.mem_Icc.mpr ⟨Nat.succ_pos k, hle⟩),
      Multiset.coe_count]
  · have hl_zero :
        (∑ b ∈ Finset.range (partitionOfList l hl).largestPart,
          if ((partitionOfList l hl).parts.filter (b < ·)).card = k + 1 then 1 else 0) = 0 :=
      Finset.sum_eq_zero fun b hb ↦ ite_eq_right_iff.mpr fun heq ↦ absurd (hzero b hb heq) hle
    have hm_not : k + 1 ∉ m := fun hmem ↦ hle (hsum ▸ List.le_sum_of_mem hmem)
    rw [hl_zero, Multiset.coe_count, List.count_eq_zero.mpr hm_not]

private theorem mem_mexPartitions_of_sort {r n m : ℕ} {κ : Nat.Partition n} {w : List ℕ}
    (hw_sort : κ.parts.sort (· ≥ ·) = w) (hm0 : 0 < m) (hnot : m ∉ w)
    (hmem : ∀ t ∈ Finset.Ico 1 m, t ∈ w) (hmiss : ∀ j ∈ Finset.range r, m + j ∉ w) :
    κ ∈ mexPartitions r n := by
  have hmex : κ.mex = m := mex_eq_iff_mem.mpr ⟨hm0,
    by simpa [← Multiset.mem_sort (· ≥ ·), hw_sort] using hnot, fun t ht0 htm ↦ by
      simpa [← Multiset.mem_sort (· ≥ ·), hw_sort] using hmem t (Finset.mem_Ico.mpr ⟨ht0, htm⟩)⟩
  rw [mem_mexPartitions, hasMexSeqAtLeast_iff, hmex]
  exact fun j hj ↦ by
    simpa [← Multiset.mem_sort (· ≥ ·), hw_sort] using hmiss j (Finset.mem_range.mpr hj)

private theorem mexToOverpartition_of_sort {r n m : ℕ} {hr : 1 ≤ r}
    {κ : Nat.Partition n} {hκ : κ ∈ mexPartitions r n} {w l'_list d_list e_list : List ℕ}
    (hw_sort : κ.parts.sort (· ≥ ·) = w)
    (hl'_pos : ∀ a ∈ l'_list, 0 < a) (hd_pos : ∀ a ∈ d_list, 0 < a)
    (hm0 : 0 < m) (hnot : m ∉ w) (hmem : ∀ t ∈ Finset.Ico 1 m, t ∈ w)
    (hl'_eq :
      ((sigmaAux r (m - 1) (w.takeWhile (fun a ↦ decide (m < a)))).2 ++
        w.dropWhile (fun a ↦ decide (m < a))).filter (fun a ↦ decide (0 < a)) = l'_list)
    (he_eq :
      List.zipWith (· - ·) (w.takeWhile (fun a ↦ decide (m < a)))
        (sigmaAux r (m - 1) (w.takeWhile (fun a ↦ decide (m < a)))).2 = e_list)
    (hsum_ld : l'_list.sum = d_list.sum) (hl'_max : ∀ a ∈ l'_list, a ≤ l'_list.sum)
    (hcnt : ∀ a ∈ Finset.Icc 1 l'_list.sum,
      (∑ k ∈ Finset.range l'_list.sum,
        if ((l'_list : Multiset ℕ).filter (k < ·)).card = a then 1 else 0) = d_list.count a) :
    κ.mex = m ∧
      (mexToOverpartition hr ⟨κ, hκ⟩).1.1.parts = (d_list : Multiset ℕ) + e_list ∧
      (mexToOverpartition hr ⟨κ, hκ⟩).1.2 = d_list.toFinset := by
  have hmex : κ.mex = m := mex_eq_iff_mem.mpr ⟨hm0,
    by simpa [← Multiset.mem_sort (· ≥ ·), hw_sort] using hnot, fun t ht0 htm ↦ by
      simpa [← Multiset.mem_sort (· ≥ ·), hw_sort] using hmem t (Finset.mem_Ico.mpr ⟨ht0, htm⟩)⟩
  have hL_eq : ((sigmaAux r (κ.mex - 1) ((κ.parts.sort (· ≥ ·)).takeWhile
        (fun a ↦ decide (κ.mex < a)))).2 ++
      (κ.parts.sort (· ≥ ·)).dropWhile (fun a ↦ decide (κ.mex < a))).filter
        (fun a ↦ decide (0 < a)) = l'_list := by rw [hw_sort, hmex, hl'_eq]
  have hM_eq : List.zipWith (· - ·) ((κ.parts.sort (· ≥ ·)).takeWhile (fun a ↦ decide (κ.mex < a)))
      (sigmaAux r (κ.mex - 1) ((κ.parts.sort (· ≥ ·)).takeWhile
        (fun a ↦ decide (κ.mex < a)))).2 = e_list := by rw [hw_sort, hmex, he_eq]
  obtain ⟨_, h2, h3⟩ := mexToOverpartition_equiv_eq hr ⟨κ, hκ⟩; rw [hM_eq] at h3
  have hconj := conjugate_partitionOfList_eq hl'_pos hd_pos hsum_ld hl'_max hcnt
  have hpe : (partitionOfList _ (mex_decomp_props hκ).2.1).parts = (l'_list : Multiset ℕ) := by
    rw [partitionOfList_parts, hL_eq]
  have hconj_eq :
      (restrictedOverpartitionsEquiv r n (mexToOverpartition hr ⟨κ, hκ⟩)).2.1.1.parts =
        (d_list : Multiset ℕ) := h2.trans ((conjugate_parts_eq_of_parts_eq hpe).trans hconj)
  have hx_eq : mexToOverpartition hr ⟨κ, hκ⟩ = (restrictedOverpartitionsEquiv r n).symm
      (restrictedOverpartitionsEquiv r n (mexToOverpartition hr ⟨κ, hκ⟩)) :=
    ((restrictedOverpartitionsEquiv r n).symm_apply_apply _).symm
  refine ⟨hmex, ?_, ?_⟩
  · conv_lhs => rw [hx_eq]
    rw [restrictedOverpartitionsEquiv_symm_apply_fst_parts, hconj_eq, h3]
  · conv_lhs => rw [hx_eq]
    rw [restrictedOverpartitionsEquiv_symm_apply_snd, hconj_eq]; simp

private theorem mex_cast_ok (r n m : ℕ)
    (w l'_list d_list e_list : List ℕ) {hw : ∀ a ∈ w, 0 < a} (hsum : w.sum = n)
    {hr₁ hr₂ : 1 ≤ r}
    (hdata :
      w.Pairwise (· ≥ ·) ∧ (∀ a ∈ l'_list, 0 < a) ∧ (∀ a ∈ d_list, 0 < a) ∧
        0 < m ∧ m ∉ w ∧ (∀ t ∈ Finset.Ico 1 m, t ∈ w) ∧
        (∀ j ∈ Finset.range r, m + j ∉ w) ∧ (∀ a ∈ l'_list, a ≤ l'_list.sum) ∧
        (∀ a ∈ Finset.Icc 1 l'_list.sum,
          (∑ k ∈ Finset.range l'_list.sum,
            if ((l'_list : Multiset ℕ).filter (k < ·)).card = a then 1 else 0) =
            d_list.count a) ∧
        ((sigmaAux r (m - 1) (w.takeWhile (fun a ↦ decide (m < a)))).2 ++
          w.dropWhile (fun a ↦ decide (m < a))).filter (fun a ↦ decide (0 < a)) = l'_list ∧
        List.zipWith (· - ·) (w.takeWhile (fun a ↦ decide (m < a)))
          (sigmaAux r (m - 1) (w.takeWhile (fun a ↦ decide (m < a)))).2 = e_list ∧
        l'_list.sum = d_list.sum) :
    let κ : Nat.Partition n :=
      Equiv.cast (congrArg Nat.Partition hsum) (partitionOfList w hw)
    ∃ hκ : κ ∈ mexPartitions r n,
      (mexToOverpartition hr₁ ⟨κ, hκ⟩).1.1.parts = (d_list : Multiset ℕ) + (e_list : Multiset ℕ) ∧
        (mexToOverpartition hr₂ ⟨κ, hκ⟩).1.2 = d_list.toFinset := by
  obtain ⟨hpw, hl'_pos, hd_pos, hm0, hnot, hmem, hmiss, hl'_max, hcnt,
    hl'_eq, he_eq, hsum_ld⟩ := hdata
  obtain rfl : hr₁ = hr₂ := Subsingleton.elim hr₁ hr₂
  have hw_sort := sort_parts_cast_partitionOfList hw hsum hpw
  have hκ := mem_mexPartitions_of_sort hw_sort hm0 hnot hmem hmiss
  have hres := mexToOverpartition_of_sort (hr := hr₁) (hκ := hκ) hw_sort hl'_pos hd_pos hm0
    hnot hmem hl'_eq he_eq hsum_ld hl'_max hcnt
  exact ⟨hκ, hres.2.1, hres.2.2⟩

private theorem exists_mexToOverpartition_ex {r n m len : ℕ}
    {κ : Nat.Partition n} {w l'_list d_list e_list : List ℕ}
    {hr₁ hr₂ : 1 ≤ r} {df : Finset ℕ}
    (hw_sort : κ.parts.sort (· ≥ ·) = w)
    (hdata :
      (∀ a ∈ l'_list, 0 < a) ∧ (∀ a ∈ d_list, 0 < a) ∧ r ≤ len ∧
        0 < m ∧ m ∉ w ∧ (∀ t ∈ Finset.Ico 1 m, t ∈ w) ∧
        (∀ j ∈ Finset.range len, m + j ∉ w) ∧ m + len ∈ w ∧
        (∀ a ∈ l'_list, a ≤ l'_list.sum) ∧
        (∀ a ∈ Finset.Icc 1 l'_list.sum,
          (∑ k ∈ Finset.range l'_list.sum,
            if ((l'_list : Multiset ℕ).filter (k < ·)).card = a then 1 else 0) =
            d_list.count a) ∧
        ((sigmaAux r (m - 1) (w.takeWhile (fun a ↦ decide (m < a)))).2 ++
          w.dropWhile (fun a ↦ decide (m < a))).filter (fun a ↦ decide (0 < a)) = l'_list ∧
        List.zipWith (· - ·) (w.takeWhile (fun a ↦ decide (m < a)))
          (sigmaAux r (m - 1) (w.takeWhile (fun a ↦ decide (m < a)))).2 = e_list ∧
        l'_list.sum = d_list.sum ∧ d_list.toFinset = df) :
    ∃ hκ : κ ∈ mexPartitions r n,
      κ.mex = m ∧ mexSeqLen κ = (len : ℕ∞) ∧
        (mexToOverpartition hr₁ ⟨κ, hκ⟩).1.1.parts = (d_list : Multiset ℕ) + e_list ∧
        (mexToOverpartition hr₂ ⟨κ, hκ⟩).1.2 = df := by
  obtain ⟨hl'_pos, hd_pos, hle, hm0, hnot, hmem, hmiss, hnext, hl'_max, hcnt,
    hl'_eq, he_eq, hsum_ld, hdf⟩ := hdata
  obtain rfl : hr₁ = hr₂ := Subsingleton.elim hr₁ hr₂
  have hmiss_r : ∀ j ∈ Finset.range r, m + j ∉ w := fun j hj ↦
    hmiss j (Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_range.mp hj) hle))
  have hκ := mem_mexPartitions_of_sort hw_sort hm0 hnot hmem hmiss_r
  have hres := mexToOverpartition_of_sort (hr := hr₁) (hκ := hκ) hw_sort hl'_pos hd_pos hm0
    hnot hmem hl'_eq he_eq hsum_ld hl'_max hcnt
  have hlen : mexSeqLen κ = (len : ℕ∞) := by
    rw [mexSeqLen_eq_coe_iff, hres.1]
    refine ⟨fun j hj ↦ ?_, by simpa [← Multiset.mem_sort (· ≥ ·), hw_sort] using hnext⟩
    simpa [← Multiset.mem_sort (· ≥ ·), hw_sort] using hmiss j (Finset.mem_range.mpr hj)
  exact ⟨hκ, hres.1, hlen, hres.2.1, hres.2.2.trans hdf⟩

private theorem exists_overpartitionToMex_ex (r m len : ℕ)
    (lam_list μ_list lam'_list res_list : List ℕ)
    {x : Nat.Partition res_list.sum × Finset ℕ}
    {hr₁ hr₂ hr₃ : 1 ≤ r} {hres_pos : ∀ a ∈ res_list, 0 < a}
    (hx_over : Nat.Partition.IsOverpartition x.1 x.2)
    (hlam_parts : x.2.val = (lam_list : Multiset ℕ))
    (hμ_parts : x.1.parts - x.2.val = (μ_list : Multiset ℕ))
    (hdata :
      (∀ a ∈ lam_list, 0 < a) ∧ (∀ a ∈ lam'_list, 0 < a) ∧
      (∀ a ∈ μ_list, r < a ∧ a % 2 = (r + 1) % 2) ∧
      lam'_list.Pairwise (· ≥ ·) ∧ μ_list.Pairwise (· ≥ ·) ∧ res_list.Pairwise (· ≥ ·) ∧
      lam_list.sum = lam'_list.sum ∧ (∀ a ∈ lam_list, a ≤ lam_list.sum) ∧
      (∀ a ∈ Finset.Icc 1 lam_list.sum,
        (∑ k ∈ Finset.range lam_list.sum,
          if ((lam_list : Multiset ℕ).filter (k < ·)).card = a then 1 else 0) =
          lam'_list.count a) ∧
      listPartwiseAdd lam'_list μ_list = res_list ∧
      0 < m ∧ m ∉ res_list ∧ (∀ t ∈ Finset.Ico 1 m, t ∈ res_list) ∧
      (∀ j ∈ Finset.range len, m + j ∉ res_list) ∧ m + len ∈ res_list) :
    ∃ y : {y // y ∈ restrictedOverpartitions r res_list.sum}, y.1 = x ∧
      (overpartitionToMex hr₁ y).1 = partitionOfList res_list hres_pos ∧
        (overpartitionToMex hr₂ y).1.mex = m ∧
        mexSeqLen (overpartitionToMex hr₃ y).1 = (len : ℕ∞) := by
  obtain ⟨hlam_pos, hlam'_pos, hμ_rest, hlam'_pw, hμ_pw, hres_pw, hsum_ll, hlam_max, hcnt,
    hadd, hm0, hnot, hmem, hmiss, hnext⟩ := hdata
  obtain rfl : hr₁ = hr₂ := Subsingleton.elim hr₁ hr₂
  obtain rfl : hr₁ = hr₃ := Subsingleton.elim hr₁ hr₃
  have hx : x ∈ restrictedOverpartitions r res_list.sum :=
    mem_restrictedOverpartitions.mpr (isRestrictedOverpartition_iff.mpr
      ⟨hx_over, fun a ha ↦ hμ_rest a (Multiset.mem_coe.mp (hμ_parts ▸ ha))⟩)
  have hκ_eq : (overpartitionToMex hr₁ ⟨x, hx⟩).1 = partitionOfList res_list hres_pos := by
    apply Nat.Partition.sort_parts_injective; dsimp only
    have hlam : (restrictedOverpartitionsEquiv r res_list.sum ⟨x, hx⟩).2.1.1.parts =
        (partitionOfList lam_list hlam_pos).parts := by
      rw [restrictedOverpartitionsEquiv_apply_snd_fst_parts, hlam_parts, partitionOfList_parts]
    have hμ : (restrictedOverpartitionsEquiv r res_list.sum ⟨x, hx⟩).2.2.1.parts =
        (μ_list : Multiset ℕ) := by rw [restrictedOverpartitionsEquiv_apply_snd_snd_parts, hμ_parts]
    have hlam_conj : (restrictedOverpartitionsEquiv r res_list.sum ⟨x, hx⟩).2.1.1.conjugate.parts =
        (lam'_list : Multiset ℕ) := by
      rw [conjugate_parts_eq_of_parts_eq hlam]
      exact conjugate_partitionOfList_eq hlam_pos hlam'_pos hsum_ll hlam_max hcnt
    rw [overpartitionToMex_apply_sort_parts, hlam_conj, hμ, sort_coe_of_pairwise hlam'_pw,
      sort_coe_of_pairwise hμ_pw, hadd, partitionOfList_parts, sort_coe_of_pairwise hres_pw]
  have hmex : (overpartitionToMex hr₁ ⟨x, hx⟩).1.mex = m := by
    rw [hκ_eq]; refine mex_eq_iff_mem.mpr ⟨hm0, by simpa [partitionOfList_parts] using hnot, ?_⟩
    exact fun t ht0 htm ↦ by
      simpa [partitionOfList_parts] using hmem t (Finset.mem_Ico.mpr ⟨ht0, htm⟩)
  have hlen : mexSeqLen (overpartitionToMex hr₁ ⟨x, hx⟩).1 = (len : ℕ∞) := by
    rw [mexSeqLen_eq_coe_iff, hmex, hκ_eq]
    refine ⟨fun j hj ↦ ?_, by simpa [partitionOfList_parts] using hnext⟩
    simpa [partitionOfList_parts] using hmiss j (Finset.mem_range.mpr hj)
  exact ⟨⟨x, hx⟩, rfl, hκ_eq, hmex, hlen⟩

/-- Section 2, Example (a) (`L279-281`): `(8, 7, 3, 2, 1, 1)` has `mex = 4`, mex sequence
`(4, 5, 6)` of length `3`, and for `r = 2` maps under `mexToOverpartition` to
`(\overline{6}, \overline{4}, \overline{3}, 3, 3, \overline{2}, \overline{1})`. -/
theorem example_mex_to_overpartition_r2 :
    let κ : Nat.Partition 22 := partitionOfList [8, 7, 3, 2, 1, 1] (by decide)
    ∃ hκ : κ ∈ mexPartitions 2 22,
      κ.mex = 4 ∧
        mexSeqLen κ = 3 ∧
        (mexToOverpartition (by decide) ⟨κ, hκ⟩).1.1.parts =
          ([6, 4, 3, 2, 1] : Multiset ℕ) + ([3, 3] : Multiset ℕ) ∧
        (mexToOverpartition (by decide) ⟨κ, hκ⟩).1.2 = {6, 4, 3, 2, 1} := by
  dsimp only
  apply exists_mexToOverpartition_ex (m := 4) (len := 3) (w := [8, 7, 3, 2, 1, 1])
    (l'_list := [5, 4, 3, 2, 1, 1])
  · rw [partitionOfList_parts]; exact sort_coe_of_pairwise (by decide)
  · decide

/-- Section 2, Example (b) (`L282-283`): for `r = 3`, `(8, 7, 3, 2, 1, 1)` maps under
`mexToOverpartition` to `(\overline{6}, \overline{4}, 4, 4, \overline{3}, \overline{1})`. -/
theorem example_mex_to_overpartition_r3 :
    let κ : Nat.Partition 22 := partitionOfList [8, 7, 3, 2, 1, 1] (by decide)
    ∃ hκ : κ ∈ mexPartitions 3 22,
      (mexToOverpartition (by decide) ⟨κ, hκ⟩).1.1.parts =
          ([6, 4, 3, 1] : Multiset ℕ) + ([4, 4] : Multiset ℕ) ∧
        (mexToOverpartition (by decide) ⟨κ, hκ⟩).1.2 = {6, 4, 3, 1} := by
  dsimp only
  obtain ⟨hκ, _, _, hp, hs⟩ := exists_mexToOverpartition_ex (r := 3) (m := 4) (len := 3)
    (κ := partitionOfList [8, 7, 3, 2, 1, 1] (by decide))
    (w := [8, 7, 3, 2, 1, 1]) (l'_list := [4, 3, 3, 2, 1, 1])
    (d_list := [6, 4, 3, 1]) (e_list := [4, 4]) (hr₁ := by decide) (hr₂ := by decide)
    (df := {6, 4, 3, 1})
    (by rw [partitionOfList_parts]; exact sort_coe_of_pairwise (by decide)) (by decide)
  exact ⟨hκ, hp, hs⟩

/-- Section 2, Example (c) (`L284-286`): for `r = 2`, the restricted overpartition
`(\overline{5}, 5, \overline{3}, 3, 3, \overline{2}, \overline{1})`, i.e.,
`((5, 3, 2, 1), (5, 3, 3))`, maps under `overpartitionToMex` to `(9, 6, 5, 1, 1)` with mex
sequence `(2, 3, 4)` of length `3`. -/
theorem example_overpartition_to_mex_r2 :
    let x : Nat.Partition 22 × Finset ℕ :=
      (partitionOfList [5, 5, 3, 3, 3, 2, 1] (by decide), {5, 3, 2, 1})
    ∃ y : {y // y ∈ restrictedOverpartitions 2 22}, y.1 = x ∧
      (overpartitionToMex (r := 2) (n := 22) (by decide) y).1 =
          partitionOfList [9, 6, 5, 1, 1] (by decide) ∧
        (overpartitionToMex (r := 2) (n := 22) (by decide) y).1.mex = 2 ∧
        mexSeqLen (overpartitionToMex (r := 2) (n := 22) (by decide) y).1 = 3 := by
  dsimp only
  apply exists_overpartitionToMex_ex 2 2 3 [5, 3, 2, 1] [5, 3, 3] [4, 3, 2, 1, 1] [9, 6, 5, 1, 1]
  · rw [Nat.Partition.isOverpartition_iff, partitionOfList_parts]; decide
  · decide
  · rw [partitionOfList_parts]; decide
  · decide

/-- **Table `\ref{rex}` (`r = 2`, `n = 7`, `L289-293`)**: verifies all `10` correspondences
between `P_2^{\mathrm{mex}}(7)` and `\overline{P}_2(7)`, together with
`p_2^{\mathrm{mex}}(7) = \overline{p}_2(7) = 10`. -/
theorem table_rex_r2 :
    let mexOverEq (w d_list e_list : List ℕ) (hw : ∀ a ∈ w, 0 < a) (hsum : w.sum = 7) :
        Prop :=
      let κ : Nat.Partition 7 := Equiv.cast (congrArg Nat.Partition hsum) (partitionOfList w hw)
      ∃ hκ : κ ∈ mexPartitions 2 7,
        (mexToOverpartition (by decide) ⟨κ, hκ⟩).1.1.parts =
            (d_list : Multiset ℕ) + (e_list : Multiset ℕ) ∧
          (mexToOverpartition (by decide) ⟨κ, hκ⟩).1.2 = d_list.toFinset
    mexPartitionCount 2 7 = 10 ∧
      restrictedOverpartitionCount 2 7 = 10 ∧
      mexOverEq [7] [] [7] (by decide) rfl ∧
      mexOverEq [6, 1] [2] [5] (by decide) rfl ∧
      mexOverEq [5, 1, 1] [3, 1] [3] (by decide) rfl ∧
      mexOverEq [4, 3] [1] [3, 3] (by decide) rfl ∧
      mexOverEq [4, 1, 1, 1] [4] [3] (by decide) rfl ∧
      mexOverEq [3, 2, 1, 1] [4, 2, 1] [] (by decide) rfl ∧
      mexOverEq [2, 2, 2, 1] [4, 3] [] (by decide) rfl ∧
      mexOverEq [2, 2, 1, 1, 1] [5, 2] [] (by decide) rfl ∧
      mexOverEq [2, 1, 1, 1, 1, 1] [6, 1] [] (by decide) rfl ∧
      mexOverEq [1, 1, 1, 1, 1, 1, 1] [7] [] (by decide) rfl := by
  dsimp only
  have hcnt : restrictedOverpartitionCount 2 7 = 10 := by
    rw [restrictedOverpartitionCount_eq_computable]; decide
  have hmcnt : mexPartitionCount 2 7 = 10 := by
    rw [← restrictedOverpartitionCount_eq_mexPartitionCount (by decide) 7, hcnt]
  refine ⟨hmcnt, hcnt, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact mex_cast_ok 2 7 1 [7] [] [] [7] rfl (by decide)
  · exact mex_cast_ok 2 7 2 [6, 1] [1, 1] [2] [5] rfl (by decide)
  · exact mex_cast_ok 2 7 2 [5, 1, 1] [2, 1, 1] [3, 1] [3] rfl (by decide)
  · exact mex_cast_ok 2 7 1 [4, 3] [1] [1] [3, 3] rfl (by decide)
  · exact mex_cast_ok 2 7 2 [4, 1, 1, 1] [1, 1, 1, 1] [4] [3] rfl (by decide)
  · exact mex_cast_ok 2 7 4 [3, 2, 1, 1] [3, 2, 1, 1] [4, 2, 1] [] rfl (by decide)
  · exact mex_cast_ok 2 7 3 [2, 2, 2, 1] [2, 2, 2, 1] [4, 3] [] rfl (by decide)
  · exact mex_cast_ok 2 7 3 [2, 2, 1, 1, 1] [2, 2, 1, 1, 1] [5, 2] [] rfl (by decide)
  · exact mex_cast_ok 2 7 3 [2, 1, 1, 1, 1, 1] [2, 1, 1, 1, 1, 1] [6, 1] [] rfl (by decide)
  · exact mex_cast_ok 2 7 2 [1, 1, 1, 1, 1, 1, 1] [1, 1, 1, 1, 1, 1, 1] [7] [] rfl (by decide)

/-- **Table `\ref{rex}` (`r = 3`, `n = 7`, `L294-299`)**: verifies all `8` correspondences
between `P_3^{\mathrm{mex}}(7)` and `\overline{P}_3(7)`, together with
`p_3^{\mathrm{mex}}(7) = \overline{p}_3(7) = 8`. -/
theorem table_rex_r3 :
    let mexOverEq (w d_list e_list : List ℕ) (hw : ∀ a ∈ w, 0 < a) (hsum : w.sum = 7) :
        Prop :=
      let κ : Nat.Partition 7 := Equiv.cast (congrArg Nat.Partition hsum) (partitionOfList w hw)
      ∃ hκ : κ ∈ mexPartitions 3 7,
        (mexToOverpartition (by decide) ⟨κ, hκ⟩).1.1.parts =
            (d_list : Multiset ℕ) + (e_list : Multiset ℕ) ∧
          (mexToOverpartition (by decide) ⟨κ, hκ⟩).1.2 = d_list.toFinset
    mexPartitionCount 3 7 = 8 ∧
      restrictedOverpartitionCount 3 7 = 8 ∧
      mexOverEq [1, 1, 1, 1, 1, 1, 1] [7] [] (by decide) rfl ∧
      mexOverEq [7] [1] [6] (by decide) rfl ∧
      mexOverEq [2, 1, 1, 1, 1, 1] [6, 1] [] (by decide) rfl ∧
      mexOverEq [2, 2, 1, 1, 1] [5, 2] [] (by decide) rfl ∧
      mexOverEq [5, 1, 1] [3] [4] (by decide) rfl ∧
      mexOverEq [2, 2, 2, 1] [4, 3] [] (by decide) rfl ∧
      mexOverEq [6, 1] [2, 1] [4] (by decide) rfl ∧
      mexOverEq [3, 2, 1, 1] [4, 2, 1] [] (by decide) rfl := by
  dsimp only
  have hcnt : restrictedOverpartitionCount 3 7 = 8 := by
    rw [restrictedOverpartitionCount_eq_computable]; decide
  have hmcnt : mexPartitionCount 3 7 = 8 := by
    rw [← restrictedOverpartitionCount_eq_mexPartitionCount (by decide) 7, hcnt]
  refine ⟨hmcnt, hcnt, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact mex_cast_ok 3 7 2 [1, 1, 1, 1, 1, 1, 1] [1, 1, 1, 1, 1, 1, 1] [7] [] rfl (by decide)
  · exact mex_cast_ok 3 7 1 [7] [1] [1] [6] rfl (by decide)
  · exact mex_cast_ok 3 7 3 [2, 1, 1, 1, 1, 1] [2, 1, 1, 1, 1, 1] [6, 1] [] rfl (by decide)
  · exact mex_cast_ok 3 7 3 [2, 2, 1, 1, 1] [2, 2, 1, 1, 1] [5, 2] [] rfl (by decide)
  · exact mex_cast_ok 3 7 2 [5, 1, 1] [1, 1, 1] [3] [4] rfl (by decide)
  · exact mex_cast_ok 3 7 3 [2, 2, 2, 1] [2, 2, 2, 1] [4, 3] [] rfl (by decide)
  · exact mex_cast_ok 3 7 2 [6, 1] [2, 1] [2, 1] [4] rfl (by decide)
  · exact mex_cast_ok 3 7 4 [3, 2, 1, 1] [3, 2, 1, 1] [4, 2, 1] [] rfl (by decide)

/-! ### Case-1 Erratum Witness (`HS_KaurRanaEyyunni_0526.tex:257`, `L254, 258-260, 268`) -/

/-- Literal backwards recurrence step printed in `HS_KaurRanaEyyunni_0526.tex:257`, comparing
`(x - s_next) % 2` against `r % 2` instead of `(r + 1) % 2`. -/
def paperLiteralSigmaStep (r x sNext : ℕ) : ℕ :=
  if (x - sNext) % 2 = r % 2 then sNext else sNext + 1

theorem paperLiteralSigmaStep_def (r x sNext : ℕ) :
    paperLiteralSigmaStep r x sNext = if (x - sNext) % 2 = r % 2 then sNext else sNext + 1 := by
  dsimp [paperLiteralSigmaStep]

@[simp]
theorem paperLiteralSigmaStep_apply (r x sNext : ℕ) :
    paperLiteralSigmaStep r x sNext = if (x - sNext) % 2 = r % 2 then sNext else sNext + 1 := by
  dsimp [paperLiteralSigmaStep]

/-- **Case-1 erratum witness (`HS_KaurRanaEyyunni_0526.tex:257`, `L254, 258-261, 268`)**:
applying the literal line-257 parity test `paperLiteralSigmaStep 2` to Example (a)'s
`κ₁ = (8, 7, 3, 2, 1, 1) ∈ P_2^{\mathrm{mex}}(22)` yields `σ₁ = (4, 3, 3, 2, 1, 1)` with conjugate
`σ₁' = (6, 4, 3, 1)` and non-overlined `(4, 4)`, giving
`(\overline{6}, 4, 4, \overline{4}, \overline{3}, \overline{1}) ∉ \overline{P}_2(22)`, and on
`κ₂ = (4, 1) ∈ P_2^{\mathrm{mex}}(5)` yields `(\overline{2}, 2, \overline{1}) ∉ \overline{P}_2(5)`
(with `2 ≯ 2`). -/
theorem paperLiteralSigma_counterexample :
    let κ₁ : Nat.Partition 22 := partitionOfList [8, 7, 3, 2, 1, 1] (by decide)
    let s₂ := paperLiteralSigmaStep 2 7 3
    let s₁ := paperLiteralSigmaStep 2 8 s₂
    let σ₁ : Nat.Partition 14 := partitionOfList [4, 3, 3, 2, 1, 1] (by decide)
    let ov₁ : Nat.Partition 22 × Finset ℕ :=
      (partitionOfList [6, 4, 4, 4, 3, 1] (by decide), {6, 4, 3, 1})
    let κ₂ : Nat.Partition 5 := partitionOfList [4, 1] (by decide)
    let t₁ := paperLiteralSigmaStep 2 4 1
    let σ₂ : Nat.Partition 3 := partitionOfList [2, 1] (by decide)
    let ov₂ : Nat.Partition 5 × Finset ℕ := (partitionOfList [2, 2, 1] (by decide), {2, 1})
    κ₁ ∈ mexPartitions 2 22 ∧
      s₂ = 3 ∧ 7 - s₂ = 4 ∧ (7 - s₂) % 2 ≠ (2 + 1) % 2 ∧ s₁ = 4 ∧ 8 - s₁ = 4 ∧
      σ₁.parts = ([s₁, s₂, 3, 2, 1, 1] : Multiset ℕ) ∧
      σ₁.conjugate.parts = ([6, 4, 3, 1] : Multiset ℕ) ∧
      ov₁.1.parts = σ₁.conjugate.parts + ([8 - s₁, 7 - s₂] : Multiset ℕ) ∧
      ¬ IsRestrictedOverpartition 2 ov₁ ∧
      κ₂ ∈ mexPartitions 2 5 ∧ t₁ = 2 ∧ 4 - t₁ = 2 ∧ ¬ (2 < 4 - t₁) ∧
      σ₂.parts = ([t₁, 1] : Multiset ℕ) ∧ σ₂.conjugate.parts = ([2, 1] : Multiset ℕ) ∧
      ov₂.1.parts = σ₂.conjugate.parts + ([4 - t₁] : Multiset ℕ) ∧
      ¬ IsRestrictedOverpartition 2 ov₂ := by
  dsimp only
  have hs₂ : paperLiteralSigmaStep 2 7 3 = 3 := by simp [paperLiteralSigmaStep_apply]
  have hs₁ : paperLiteralSigmaStep 2 8 3 = 4 := by simp [paperLiteralSigmaStep_apply]
  have ht₁ : paperLiteralSigmaStep 2 4 1 = 2 := by simp [paperLiteralSigmaStep_apply]
  have hκ₁ : partitionOfList [8, 7, 3, 2, 1, 1] (by decide) ∈ mexPartitions 2 22 :=
    mem_mexPartitions_of_sort (m := 4) (w := [8, 7, 3, 2, 1, 1]) (by
      rw [partitionOfList_parts]; exact sort_coe_of_pairwise (by decide))
      (by decide) (by decide) (by decide) (by decide)
  have hκ₂ : partitionOfList [4, 1] (by decide) ∈ mexPartitions 2 5 :=
    mem_mexPartitions_of_sort (m := 2) (w := [4, 1]) (by
      rw [partitionOfList_parts]; exact sort_coe_of_pairwise (by decide))
      (by decide) (by decide) (by decide) (by decide)
  have hσ₁ : (partitionOfList [4, 3, 3, 2, 1, 1] (by decide) : Nat.Partition 14).conjugate.parts =
      ([6, 4, 3, 1] : Multiset ℕ) :=
    conjugate_partitionOfList_eq (by decide) (by decide) rfl (by decide) (by decide)
  have hσ₂ : (partitionOfList [2, 1] (by decide) : Nat.Partition 3).conjugate.parts =
      ([2, 1] : Multiset ℕ) :=
    conjugate_partitionOfList_eq (by decide) (by decide) rfl (by decide) (by decide)
  refine ⟨hκ₁, hs₂, by rw [hs₂], by rw [hs₂]; decide, by rw [hs₂, hs₁], by rw [hs₂, hs₁],
    by rw [hs₂, hs₁, partitionOfList_parts], hσ₁, ?_, ?_,
    hκ₂, ht₁, by rw [ht₁], by rw [ht₁]; decide, by rw [ht₁, partitionOfList_parts], hσ₂, ?_, ?_⟩
  · rw [hs₂, hs₁]
    exact (Multiset.coe_eq_coe.mpr (show ([6, 4, 4, 4, 3, 1] : List ℕ).Perm
      ([6, 4, 3, 1] ++ [4, 4]) by decide)).trans (congrArg (· + ([4, 4] : Multiset ℕ)) hσ₁.symm)
  · rw [isRestrictedOverpartition_iff]; rintro ⟨_, hbad⟩
    have h4 := hbad 4 (by decide : 4 ∈ (partitionOfList [6, 4, 4, 4, 3, 1] (by decide)).parts -
      ({6, 4, 3, 1} : Finset ℕ).val); omega
  · rw [ht₁]
    exact (Multiset.coe_eq_coe.mpr (show ([2, 2, 1] : List ℕ).Perm
      ([2, 1] ++ [2]) by decide)).trans (congrArg (· + ([2] : Multiset ℕ)) hσ₂.symm)
  · rw [isRestrictedOverpartition_iff]; rintro ⟨_, hbad⟩
    have h2 := hbad 2 (by decide : 2 ∈ (partitionOfList [2, 2, 1] (by decide)).parts -
      ({2, 1} : Finset ℕ).val); omega

end Papers.arxiv_2505_22588
