module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bruce E. Sagan, Chenchen Zhao, "Properties
   of plactic monoid centralizers", arXiv:2512.21401, https://arxiv.org/abs/2512.21401. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Plactic.PPartition
public import PaperLib.Combinatorics.Plactic.TableauEquiv
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Papers.arxiv_2512_21401.Defs

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Papers.arxiv_2512_21401.CoefficientsPart1
import TauCeti.Combinatorics.Young.HookLength.Formula

/-!
# Section 4: Coefficients of `c_{n,m}(1)` and Packed Centralizer Counts

This module completes Section 4 of Sagan--Zhao, *"Properties of plactic monoid centralizers"*
(`arXiv:2512.21401v1`), over canonical `PaperLib.Combinatorics.Plactic`,
`Papers.arxiv_2512_21401.Defs`, and `CoefficientsPart1` carriers. The log-concavity conjecture for
`b_{n,k}` (`ppm.tex:1555-1557`) is stated in `Defs.lean` as `logConcavePackedCentralizerConjecture`
(unfolding to `Plactic.LogConcavePackedCentralizerConjecture`).

## Main declarations

- `centralizerCard_two_eq_choose`: `c_{n,2}(1) = \binom{n}{\lfloor n/2 \rfloor}`.
- `prop_cnm_one_poly`: polynomiality of `c_{n,m}(1)` (Proposition 4.1).
- `thm_cnm_one_coeffs_exists`, `thm_cnm_one_coeffs`: binomial basis (Theorem 4.2).
- `thm_centralizerDistinctCard_one`: `c_{n,m,k}(1) = b_{n,k} \binom{m - 1}{k - 1}` (Theorem 4.3).
- `cor_cnm_one_neweq`: shifted decomposition of `c_{n,m}(1)` (Corollary 4.4).
- `thm_packedCentralizerOneCard_props`, `thm_cnm_one_shifted_coeffs`: Theorem 4.5.

## Source correspondence

- `ppm.tex:1296-1299` (Proposition 4.1): `prop_cnm_one_poly`.
- `ppm.tex:1345-1427` (Theorem 4.2): `thm_cnm_one_coeffs_exists`, `thm_cnm_one_coeffs`,
  `centralizerCard_two_eq_choose` (`[SW25, Corollary 6.3]`).
- `ppm.tex:1446-1469` (Theorem 4.3, Corollary 4.4): `thm_centralizerDistinctCard_one`,
  `cor_cnm_one_neweq`.
- `ppm.tex:1473-1504` (Theorem 4.5): `thm_packedCentralizerOneCard_props`,
  `thm_cnm_one_shifted_coeffs`.
-/

public section

namespace Papers.arxiv_2512_21401

open scoped Nat Polynomial
open Plactic TauCeti

/-! ### Common finite-word helpers and binary centralizer count (`[SW:cpm, Corollary 6.3]`) -/

private theorem prop_C_one_row (w : List ℕ+) :
    w ∈ centralizer [(1 : ℕ+)] ↔ ∀ x ∈ rowOf w 1, x = 1 :=
  (prop_C_one w).out 1 2

private theorem prop_C_one_lwi (w : List ℕ+) :
    w ∈ centralizer [(1 : ℕ+)] ↔ lwi w 1 = lwiEnding w (1 : ℕ+) :=
  (prop_C_one w).out 1 3

private theorem finite_boundedWords (n m : ℕ) :
    Finite {w : List ℕ+ // w.length = n ∧ isWordBounded m w} :=
  Finite.of_injective (β := Fin n → Fin m)
    (fun w i ↦ ⟨(w.1[i.1]'(w.2.1.symm ▸ i.2) : ℕ) - 1, by
      have hi : i.1 < w.1.length := w.2.1.symm ▸ i.2
      have hpos := (w.1[i.1]'hi).pos
      have hle := w.2.2 _ (List.getElem_mem hi); omega⟩)
    fun u v huv ↦ Subtype.ext <| List.ext_getElem (u.2.1.trans v.2.1.symm) fun i hu _ ↦ by
      have hfi := congrArg (fun f : Fin n → Fin m ↦ (f ⟨i, u.2.1 ▸ hu⟩ : ℕ)) huv
      dsimp only at hfi; have hu_pos := u.1[i].pos; have hv_pos := v.1[i].pos
      exact PNat.coe_injective (by omega)

private theorem mem_of_mem_rowOf {w : List ℕ+} {x : ℕ+} (hx : x ∈ rowOf w 1) : x ∈ w := by
  rw [rowOf_one] at hx
  cases htab : insertionTableau w with
  | nil => simp [htab] at hx
  | cons r rs =>
    rw [htab, List.getD_cons_zero] at hx
    exact (flatten_insertionTableau_perm w).subset
      (List.mem_flatten.mpr ⟨r, htab ▸ List.mem_cons_self, hx⟩)

private theorem eq_one_or_two_of_le_two {x : ℕ+} (hx : (x : ℕ) ≤ 2) : x = 1 ∨ x = 2 := by
  have hp := x.pos
  rcases (by omega : (x : ℕ) = 1 ∨ (x : ℕ) = 2) with h | h
  · exact Or.inl (PNat.coe_injective h)
  · exact Or.inr (PNat.coe_injective h)

private theorem isWordBounded_append_singleton {m : ℕ} {w : List ℕ+} {a : ℕ+}
    (hw : isWordBounded m w) (ha : (a : ℕ) ≤ m) : isWordBounded m (w ++ [a]) :=
  isWordBounded_append.mpr
    ⟨hw, fun _ hx ↦ by simp only [List.mem_singleton] at hx; subst hx; exact ha⟩

private theorem getD_zero_eq_headD {α : Type*} (L : List α) (d : α) :
    L.getD 0 d = L.headD d := by cases L <;> rfl

private theorem rowOf_one_append_two_count_two {w : List ℕ+} (hw : isWordBounded 2 w) :
    (rowOf (w ++ [2]) 1).count 2 = (rowOf w 1).count 2 + 1 := by
  rw [rowOf_one, insertionTableau_append_singleton, getD_zero_eq_headD, TauCeti.headD_rowInsert]
  have hle : ∀ z ∈ (insertionTableau w).headD [], z ≤ (2 : ℕ+) := fun z hz ↦ by
    rw [← getD_zero_eq_headD, ← rowOf_one] at hz; exact hw z (mem_of_mem_rowOf hz)
  rw [TauCeti.rowBump_of_forall_le 2 _ hle, rowOf_one, getD_zero_eq_headD, List.count_append,
    List.count_cons_self, List.count_nil]

private theorem rowOf_one_append_one_count_two {w : List ℕ+} (hw : isWordBounded 2 w) :
    (rowOf (w ++ [1]) 1).count 2 = (rowOf w 1).count 2 - 1 := by
  rw [rowOf_one, insertionTableau_append_singleton, getD_zero_eq_headD, TauCeti.headD_rowInsert]
  set r := (insertionTableau w).headD []
  have hrw : r = rowOf w 1 := by rw [rowOf_one, getD_zero_eq_headD]
  by_cases hc : r.count 2 = 0
  · have hle1 : ∀ z ∈ r, z ≤ (1 : ℕ+) := fun z hz ↦
      (eq_one_or_two_of_le_two (hw z (mem_of_mem_rowOf (hrw ▸ hz)))).resolve_right
        (fun h ↦ absurd (h ▸ hz) (List.count_eq_zero.mp hc)) |>.le
    rw [TauCeti.rowBump_of_forall_le 1 r hle1, List.count_append,
      List.count_cons_of_ne (show (1 : ℕ+) ≠ 2 by decide), List.count_nil, Nat.add_zero, ← hrw, hc]
  · have hmem2 : (2 : ℕ+) ∈ r := List.count_pos_iff.mp (Nat.pos_of_ne_zero hc)
    have hne : (TauCeti.rowBump (1 : ℕ+) r).2 ≠ none := by
      rw [ne_eq, TauCeti.rowBump_snd_eq_none_iff]
      exact fun hall ↦ absurd (hall 2 hmem2) (by decide)
    obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.mp hne
    have hy_gt := TauCeti.lt_of_rowBump_snd_eq_some hy
    have hy_le : (y : ℕ) ≤ 2 :=
      hw y (mem_of_mem_rowOf (hrw ▸ TauCeti.mem_of_rowBump_snd_eq_some hy))
    have hy2 : y = 2 := (eq_one_or_two_of_le_two hy_le).resolve_left
      (fun h ↦ by subst h; exact lt_irrefl _ hy_gt)
    have hperm := (TauCeti.rowBump_perm (1 : ℕ+) r).count_eq 2
    rw [hy, hy2, Option.toList_some, List.count_append, List.count_cons_self, List.count_nil,
      List.count_cons_of_ne (show (1 : ℕ+) ≠ 2 by decide)] at hperm
    rw [← hrw]; omega

private noncomputable def binCount (n k : ℕ) : ℕ :=
  Nat.card {w : List ℕ+ // w.length = n ∧ isWordBounded 2 w ∧ (rowOf w 1).count 2 = k}

private theorem finite_binCount_subtype (n k : ℕ) :
    Finite {w : List ℕ+ // w.length = n ∧ isWordBounded 2 w ∧ (rowOf w 1).count 2 = k} :=
  @Finite.of_injective _ {w : List ℕ+ // w.length = n ∧ isWordBounded 2 w}
    (finite_boundedWords n 2) (fun w ↦ ⟨w.1, w.2.1, w.2.2.1⟩)
    fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)

private theorem binCount_zero_zero : binCount 0 0 = 1 := Nat.card_eq_one_iff_exists.mpr
  ⟨⟨[], rfl, isWordBounded_nil 2, by rw [rowOf_one, insertionTableau_nil]; rfl⟩,
   fun w ↦ Subtype.ext (List.length_eq_zero_iff.mp w.2.1)⟩

private theorem binCount_zero_succ (k : ℕ) : binCount 0 (k + 1) = 0 :=
  @Nat.card_of_isEmpty _ ⟨fun w ↦ by
    have hc := w.2.2.2
    rw [List.length_eq_zero_iff.mp w.2.1, rowOf_one, insertionTableau_nil] at hc; simp at hc⟩

private theorem binCount_succ_zero (n : ℕ) :
    binCount (n + 1) 0 = binCount n 0 + binCount n 1 := by
  let A := {w : List ℕ+ // w.length = n + 1 ∧ isWordBounded 2 w ∧ (rowOf w 1).count 2 = 0}
  let B0 := {w : List ℕ+ // w.length = n ∧ isWordBounded 2 w ∧ (rowOf w 1).count 2 = 0}
  let B1 := {w : List ℕ+ // w.length = n ∧ isWordBounded 2 w ∧ (rowOf w 1).count 2 = 1}
  have dropLast_last1 : ∀ (w : A) (hne : w.1 ≠ []), w.1.getLast hne = 1 := fun w hne ↦ by
    rcases eq_one_or_two_of_le_two (w.2.2.1 _ (List.getLast_mem hne)) with h1 | h2
    · exact h1
    · exfalso; have hc := w.2.2.2
      have hbd : isWordBounded 2 w.1.dropLast := fun _ hx ↦ w.2.2.1 _ (List.mem_of_mem_dropLast hx)
      rw [← List.dropLast_append_getLast hne, h2, rowOf_one_append_two_count_two hbd] at hc; omega
  have e : A ≃ B0 ⊕ B1 :=
    { toFun := fun w ↦
        have hne : w.1 ≠ [] := List.ne_nil_of_length_pos (by omega)
        have hbd : isWordBounded 2 w.1.dropLast :=
          fun _ hx ↦ w.2.2.1 _ (List.mem_of_mem_dropLast hx)
        have hc_le : (rowOf w.1.dropLast 1).count 2 ≤ 1 := by
          have hc := w.2.2.2
          rw [← List.dropLast_append_getLast hne, dropLast_last1 w hne,
            rowOf_one_append_one_count_two hbd] at hc; omega
        if h0 : (rowOf w.1.dropLast 1).count 2 = 0 then
          Sum.inl ⟨w.1.dropLast, by simp [w.2.1], hbd, h0⟩
        else Sum.inr ⟨w.1.dropLast, by simp [w.2.1], hbd, by omega⟩
      invFun := fun s ↦ match s with
        | Sum.inl w => ⟨w.1 ++ [1], by simp [w.2.1], isWordBounded_append_singleton w.2.2.1
            (by decide), by rw [rowOf_one_append_one_count_two w.2.2.1, w.2.2.2]⟩
        | Sum.inr w => ⟨w.1 ++ [1], by simp [w.2.1], isWordBounded_append_singleton w.2.2.1
            (by decide), by rw [rowOf_one_append_one_count_two w.2.2.1, w.2.2.2]⟩
      left_inv := fun w ↦ by
        dsimp only; have hne : w.1 ≠ [] := List.ne_nil_of_length_pos (by omega)
        split_ifs <;> exact Subtype.ext <| by
          simpa [← dropLast_last1 w hne] using List.dropLast_append_getLast hne
      right_inv := fun s ↦ by
        rcases s with w | w <;> simp only [List.dropLast_concat]
        · rw [dite_eq_left w.2.2.2]
        · rw [dite_eq_right (by have := w.2.2.2; omega)] }
  rw [binCount, binCount, binCount, Nat.card_congr e,
    @Nat.card_sum _ _ (finite_binCount_subtype n 0) (finite_binCount_subtype n 1)]

private theorem binCount_succ_succ (n k : ℕ) :
    binCount (n + 1) (k + 1) = binCount n k + binCount n (k + 2) := by
  let A := {w : List ℕ+ // w.length = n + 1 ∧ isWordBounded 2 w ∧ (rowOf w 1).count 2 = k + 1}
  let B0 := {w : List ℕ+ // w.length = n ∧ isWordBounded 2 w ∧ (rowOf w 1).count 2 = k}
  let B2 := {w : List ℕ+ // w.length = n ∧ isWordBounded 2 w ∧ (rowOf w 1).count 2 = k + 2}
  have e : A ≃ B0 ⊕ B2 :=
    { toFun := fun w ↦
        have hne : w.1 ≠ [] := List.ne_nil_of_length_pos (by omega)
        have hbd : isWordBounded 2 w.1.dropLast :=
          fun _ hx ↦ w.2.2.1 _ (List.mem_of_mem_dropLast hx)
        if h2 : w.1.getLast hne = 2 then
          Sum.inl ⟨w.1.dropLast, by simp [w.2.1], hbd, by
            have hc := w.2.2.2
            rw [← List.dropLast_append_getLast hne, h2, rowOf_one_append_two_count_two hbd] at hc
            omega⟩
        else
          have h1 := (eq_one_or_two_of_le_two (w.2.2.1 _ (List.getLast_mem hne))).resolve_right h2
          Sum.inr ⟨w.1.dropLast, by simp [w.2.1], hbd, by
            have hc := w.2.2.2
            rw [← List.dropLast_append_getLast hne, h1, rowOf_one_append_one_count_two hbd] at hc
            omega⟩
      invFun := fun s ↦ match s with
        | Sum.inl w => ⟨w.1 ++ [2], by simp [w.2.1], isWordBounded_append_singleton w.2.2.1
            (by decide), by rw [rowOf_one_append_two_count_two w.2.2.1, w.2.2.2]⟩
        | Sum.inr w => ⟨w.1 ++ [1], by simp [w.2.1], isWordBounded_append_singleton w.2.2.1
            (by decide), by rw [rowOf_one_append_one_count_two w.2.2.1, w.2.2.2]; omega⟩
      left_inv := fun w ↦ by
        dsimp only; have hne : w.1 ≠ [] := List.ne_nil_of_length_pos (by omega)
        split_ifs with h2
        · exact Subtype.ext (by simpa [← h2] using List.dropLast_append_getLast hne)
        · have h1 := (eq_one_or_two_of_le_two (w.2.2.1 _ (List.getLast_mem hne))).resolve_right h2
          exact Subtype.ext (by simpa [← h1] using List.dropLast_append_getLast hne)
      right_inv := fun s ↦ by
        rcases s with w | w <;> simp only [List.dropLast_concat]
        · rw [dite_eq_left List.getLast_concat]
        · rw [dite_eq_right (by rw [List.getLast_concat]; decide)] }
  rw [binCount, binCount, binCount, Nat.card_congr e,
    @Nat.card_sum _ _ (finite_binCount_subtype n k) (finite_binCount_subtype n (k + 2))]

private theorem binCount_eq_choose (n k : ℕ) :
    binCount n k = if k ≤ n then n.choose ((n - k) / 2) else 0 := by
  induction n generalizing k with
  | zero => cases k with | zero => simp [binCount_zero_zero] | succ k => simp [binCount_zero_succ]
  | succ n ih =>
    cases k with
    | zero =>
      rw [binCount_succ_zero, ih 0, ih 1, ite_eq_left (Nat.zero_le n)]
      simp only [Nat.zero_le, ↓reduceIte, Nat.sub_zero]
      rcases Nat.even_or_odd n with ⟨q, rfl⟩ | ⟨q, rfl⟩
      · cases q with
        | zero => simp
        | succ q =>
          rw [ite_eq_left (by omega : 1 ≤ q + 1 + (q + 1)),
            show (q + 1 + (q + 1)) / 2 = q + 1 by omega,
            show (q + 1 + (q + 1) - 1) / 2 = q by omega,
            show (q + 1 + (q + 1) + 1) / 2 = q + 1 by omega,
            Nat.add_comm _ ((q + 1 + (q + 1)).choose q), ← Nat.choose_succ_succ]
      · rw [ite_eq_left (by omega : 1 ≤ 2 * q + 1), show (2 * q + 1) / 2 = q by omega,
          show (2 * q + 1 - 1) / 2 = q by omega, show (2 * q + 1 + 1) / 2 = q + 1 by omega]
        nth_rw 2 [← Nat.choose_symm (by omega : q ≤ 2 * q + 1)]
        rw [show 2 * q + 1 - q = q + 1 by omega, ← Nat.choose_succ_succ]
    | succ k =>
      rw [binCount_succ_succ, ih k, ih (k + 2)]
      by_cases hkn : n < k
      · rw [ite_eq_right (by omega : ¬ k ≤ n), ite_eq_right (by omega : ¬ k + 2 ≤ n),
          ite_eq_right (by omega : ¬ k + 1 ≤ n + 1)]
      · rw [ite_eq_left (by omega : k ≤ n), ite_eq_left (by omega : k + 1 ≤ n + 1)]
        by_cases h2 : k + 2 ≤ n
        · rw [ite_eq_left h2, show (n + 1 - (k + 1)) / 2 = (n - k) / 2 by omega,
            ← show (n - (k + 2)) / 2 + 1 = (n - k) / 2 by omega,
            Nat.add_comm (n.choose ((n - (k + 2)) / 2 + 1)), ← Nat.choose_succ_succ]
        · rw [ite_eq_right h2, Nat.add_zero, show (n - k) / 2 = 0 by omega,
            show (n + 1 - (k + 1)) / 2 = 0 by omega, Nat.choose_zero_right, Nat.choose_zero_right]

/-- **Binary centralizer count (`[SW:cpm, Corollary 6.3]`)**: the number of length-`n` words over
`{1, 2}` in `C(1)` equals `\binom{n}{\lfloor n/2 \rfloor}`. -/
theorem centralizerCard_two_eq_choose (n : ℕ) :
    centralizerCard n 2 [(1 : ℕ+)] = n.choose (n / 2) := by
  rw [centralizerCard_def]
  have heq :
      {w : List ℕ+ // w.length = n ∧ (∀ x ∈ w, (x : ℕ) ≤ 2) ∧ w ∈ centralizer [(1 : ℕ+)]} ≃
        {w : List ℕ+ // w.length = n ∧ isWordBounded 2 w ∧ (rowOf w 1).count 2 = 0} :=
    { toFun := fun ⟨w, hlen, hbd, hmem⟩ ↦ ⟨w, hlen, hbd, List.count_eq_zero.mpr fun hm ↦
        absurd ((prop_C_one_row w).mp hmem 2 hm) (by decide)⟩
      invFun := fun ⟨w, hlen, hbd, hc⟩ ↦ ⟨w, hlen, hbd, (prop_C_one_row w).mpr fun x hx ↦
        (eq_one_or_two_of_le_two (hbd x (mem_of_mem_rowOf hx))).resolve_right
          (fun h ↦ absurd (h ▸ hx) (List.count_eq_zero.mp hc))⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [Nat.card_congr heq]; change binCount n 0 = n.choose (n / 2)
  rw [binCount_eq_choose, ite_eq_left (Nat.zero_le n), Nat.sub_zero]

/-! ### Hook partitions, `(P, ω)`-polynomials, and polynomiality (`\label{cnm(1):pro}`) -/

private noncomputable abbrev dropDiagram {n : ℕ} (lam : n.Partition) : YoungDiagram :=
  dropFirstRow (YoungDiagram.ofPartition lam)

private def hookPartition (n k : ℕ) (hk : k < n) : n.Partition where
  parts := (n - k) ::ₘ Multiset.replicate k 1
  parts_pos := fun {i} hi ↦ by
    rcases Multiset.mem_cons.mp hi with rfl | hrep
    · omega
    · rw [Multiset.eq_of_mem_replicate hrep]; exact Nat.one_pos
  parts_sum := by rw [Multiset.sum_cons, Multiset.sum_replicate, smul_eq_mul, mul_one]; omega

private def hookOrIndiscrete (n k : ℕ) : n.Partition :=
  if hk : k < n then hookPartition n k hk else Nat.Partition.indiscrete n

private theorem hookOrIndiscrete_eq {n k : ℕ} (hk : k < n) :
    hookOrIndiscrete n k = hookPartition n k hk := dite_eq_left hk

private theorem sort_replicate_one (k : ℕ) :
    (Multiset.replicate k (1 : ℕ)).sort (· ≥ ·) = List.replicate k 1 := by
  induction k with | zero => simp | succ k ih =>
    rw [Multiset.replicate_succ, Multiset.sort_cons _ _ _ fun _ hb ↦
      (Multiset.mem_replicate.mp hb).2 ▸ le_rfl, ih, List.replicate_succ]

private theorem sort_hookPartition {n k : ℕ} (hk : k < n) :
    (hookPartition n k hk).parts.sort (· ≥ ·) = (n - k) :: List.replicate k 1 := by
  change ((n - k) ::ₘ Multiset.replicate k 1).sort (· ≥ ·) = _
  rw [Multiset.sort_cons _ _ _ fun _ hb ↦ by
    rw [Multiset.eq_of_mem_replicate hb]; exact show (1 : ℕ) ≤ n - k by omega, sort_replicate_one]

private theorem dropDiagram_hookPartition {n k : ℕ} (hk : k < n) :
    dropDiagram (hookPartition n k hk) =
      YoungDiagram.ofPartition (TauCeti.Nat.Partition.ones k) := by
  apply YoungDiagram.rowLen_injective; funext i
  rw [dropDiagram, rowLen_dropFirstRow, YoungDiagram.rowLen_ofPartition,
    YoungDiagram.rowLen_ofPartition, sort_hookPartition hk, TauCeti.Nat.Partition.ones_parts,
    sort_replicate_one, List.getD_cons_succ]

private theorem hookPartition_injective {n k₁ k₂ : ℕ} (h₁ : k₁ < n) (h₂ : k₂ < n)
    (heq : hookPartition n k₁ h₁ = hookPartition n k₂ h₂) : k₁ = k₂ := by
  have hc := congrArg (fun p : n.Partition ↦ (dropDiagram p).card) heq
  rwa [dropDiagram_hookPartition h₁, dropDiagram_hookPartition h₂,
    YoungDiagram.card_ofPartition, YoungDiagram.card_ofPartition] at hc

private theorem hookPartition_zero {n : ℕ} (hn : 0 < n) :
    hookPartition n 0 hn = Nat.Partition.indiscrete n :=
  Nat.Partition.ext <| by
    change (n - 0) ::ₘ Multiset.replicate 0 1 = _
    rw [Nat.Partition.indiscrete_parts hn.ne', Multiset.replicate_zero, Nat.sub_zero]; rfl

private theorem hookPartition_pred {n : ℕ} (hn : 1 ≤ n) :
    hookPartition n (n - 1) (by omega) = TauCeti.Nat.Partition.ones n :=
  Nat.Partition.ext <| by
    change (n - (n - 1)) ::ₘ Multiset.replicate (n - 1) 1 = _
    rw [TauCeti.Nat.Partition.ones_parts, show n - (n - 1) = 1 by omega, ← Multiset.replicate_succ,
      show n - 1 + 1 = n by omega]

private theorem rowLen_dropDiagram_le_one_iff {n : ℕ} (hn : 1 ≤ n) (lam : n.Partition) :
    (dropDiagram lam).rowLen 0 ≤ 1 ↔ ∃ k, ∃ hk : k < n, lam = hookPartition n k hk := by
  constructor
  · intro hle
    have hsum : (lam.parts.sort (· ≥ ·)).sum = n := Nat.Partition.sum_sort_parts lam
    have hne : lam.parts.sort (· ≥ ·) ≠ [] := fun h0 ↦ by rw [h0, List.sum_nil] at hsum; omega
    obtain ⟨a, t, hsort⟩ := List.exists_cons_of_ne_nil hne
    have hsorted : (a :: t).SortedGE :=
      hsort ▸ (Multiset.pairwise_sort lam.parts (· ≥ ·)).sortedGE
    have ht_one : ∀ x ∈ t, x = 1 := fun x hx ↦ by
      have hx_pos := lam.parts_pos
        (by rw [← Multiset.mem_sort (· ≥ ·), hsort]; exact List.mem_cons_of_mem a hx)
      cases t with
      | nil => simp at hx
      | cons b t' =>
        have hb_le : b ≤ 1 := by
          have hr : (dropDiagram lam).rowLen 0 = b := by
            rw [dropDiagram, rowLen_dropFirstRow, YoungDiagram.rowLen_ofPartition, hsort]; rfl
          omega
        have hxb : x ≤ b := (List.mem_cons.mp hx).elim (· ▸ le_rfl)
          (fun hx' ↦ (List.sortedGE_cons.mp (List.sortedGE_cons.mp hsorted).2).1 x hx')
        omega
    have ht_rep : t = List.replicate t.length 1 := List.eq_replicate_iff.mpr ⟨rfl, ht_one⟩
    have ha_pos := lam.parts_pos
      (by rw [← Multiset.mem_sort (· ≥ ·), hsort]; exact List.mem_cons_self)
    rw [hsort, ht_rep, List.sum_cons, List.sum_replicate, smul_eq_mul, mul_one] at hsum
    set k := t.length
    have hk : k < n := by omega
    refine ⟨k, hk, Nat.Partition.ext ?_⟩
    change lam.parts = (n - k) ::ₘ Multiset.replicate k 1
    rw [← Multiset.sort_eq lam.parts (· ≥ ·), hsort, ht_rep, show a = n - k by omega]; rfl
  · rintro ⟨k, hk, rfl⟩
    rw [dropDiagram_hookPartition hk]; exact YoungDiagram.rowLen_ofPartition_ones_le_one k 0

private theorem rowLen_zero_ofPartition_pos {n : ℕ} (hn : 1 ≤ n) (lam : n.Partition) :
    1 ≤ (YoungDiagram.ofPartition lam).rowLen 0 := by
  have hcard : (YoungDiagram.ofPartition lam).card = n := YoungDiagram.card_ofPartition lam
  by_contra h0; have hz : (YoungDiagram.ofPartition lam).rowLen 0 = 0 := by omega
  have hcol : (YoungDiagram.ofPartition lam).colLen 0 = 0 := by
    by_contra hc
    have hmem := YoungDiagram.mem_iff_lt_colLen.mpr (Nat.pos_of_ne_zero hc)
    rw [YoungDiagram.mem_iff_lt_rowLen, hz] at hmem; omega
  rw [YoungDiagram.card_eq_sum_range_rowLen _ hcol.le] at hcard; simp at hcard; omega

private theorem rowLen_zero_ofPartition_eq_one_iff {n : ℕ} (hn : 1 ≤ n) (lam : n.Partition) :
    (YoungDiagram.ofPartition lam).rowLen 0 = 1 ↔ lam = TauCeti.Nat.Partition.ones n := by
  constructor
  · intro h1
    have hdrop1 : (dropDiagram lam).rowLen 0 ≤ 1 := by
      rw [dropDiagram, rowLen_dropFirstRow]
      exact ((YoungDiagram.ofPartition lam).rowLen_anti 0 1 (Nat.zero_le 1)).trans h1.le
    obtain ⟨k, hk, rfl⟩ := (rowLen_dropDiagram_le_one_iff hn lam).mp hdrop1
    have h0 : (YoungDiagram.ofPartition (hookPartition n k hk)).rowLen 0 = n - k := by
      rw [YoungDiagram.rowLen_ofPartition, sort_hookPartition hk]; rfl
    obtain rfl : k = n - 1 := by omega
    exact hookPartition_pred hn
  · rintro rfl
    rw [← hookPartition_pred hn, YoungDiagram.rowLen_ofPartition,
      sort_hookPartition (by omega : n - 1 < n)]
    change n - (n - 1) = 1; omega

private theorem dropDiagram_card_eq_zero_iff {n : ℕ} (hn : 1 ≤ n) (lam : n.Partition) :
    (dropDiagram lam).card = 0 ↔ lam = Nat.Partition.indiscrete n := by
  constructor
  · intro hc
    have h0 : (dropDiagram lam).rowLen 0 = 0 := by
      by_contra hpos
      have hpos_card : 0 < (dropDiagram lam).card := Finset.card_pos.mpr
        ⟨(0, 0), (YoungDiagram.mem_cells _).mpr
          (YoungDiagram.mem_iff_lt_rowLen.mpr (Nat.pos_of_ne_zero hpos))⟩
      omega
    obtain ⟨k, hk, rfl⟩ := (rowLen_dropDiagram_le_one_iff hn lam).mp (by omega)
    rw [dropDiagram_hookPartition hk, YoungDiagram.card_ofPartition] at hc
    subst hc; exact hookPartition_zero (by omega)
  · rintro rfl
    rw [← hookPartition_zero (by omega : 0 < n), dropDiagram_hookPartition (by omega),
      YoungDiagram.card_ofPartition]

private theorem prod_range_sub_eq_factorial (m : ℕ) :
    ∏ i ∈ Finset.range m, (m - i) = m ! := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Finset.prod_range_succ', Nat.sub_zero, Nat.factorial_succ, mul_comm, ← ih]
    congr 1; exact Finset.prod_congr rfl fun i _ ↦ by omega

private theorem standardCount_ofPartition_hookPartition {n k : ℕ} (hk : k < n) :
    TauCeti.standardCount (YoungDiagram.ofPartition (hookPartition n k hk)) = (n - 1).choose k := by
  set μ := YoungDiagram.ofPartition (hookPartition n k hk)
  have hcol0 : μ.colLen 0 = k + 1 := by
    rw [YoungDiagram.colLen_zero_ofPartition]
    change ((n - k) ::ₘ Multiset.replicate k 1).card = k + 1
    rw [Multiset.card_cons, Multiset.card_replicate]
  have hrow0 : μ.rowLen 0 = n - k := by
    rw [YoungDiagram.rowLen_ofPartition, sort_hookPartition hk]; rfl
  have hrow_succ : ∀ i : ℕ, μ.rowLen (i + 1) = if i < k then 1 else 0 := fun i ↦ by
    rw [YoungDiagram.rowLen_ofPartition, sort_hookPartition hk, List.getD_cons_succ]
    by_cases hi : i < k
    · rw [ite_eq_left hi]; simp [hi]
    · rw [ite_eq_right hi, List.getD_eq_default _ _ (by simp; omega)]
  have hcol_succ : ∀ j : ℕ, μ.colLen (j + 1) = if j + 1 < n - k then 1 else 0 := fun j ↦ by
    rw [YoungDiagram.colLen_ofPartition]
    change (((n - k) ::ₘ Multiset.replicate k 1).filter (j + 1 < ·)).card = _
    have hrep : (Multiset.replicate k 1).filter (j + 1 < ·) = 0 :=
      Multiset.filter_eq_nil.mpr fun a ha ↦ by rw [Multiset.eq_of_mem_replicate ha]; omega
    rw [Multiset.filter_cons, hrep]; split_ifs <;> simp
  have hhook00 : YoungDiagram.hookLength μ (0, 0) = n := by
    rw [YoungDiagram.hookLength_def, YoungDiagram.armLength_def, YoungDiagram.legLength_def,
      hrow0, hcol0]; omega
  have hprod : ∏ c ∈ μ.cells, YoungDiagram.hookLength μ c = k ! * ((n - k - 1)! * n) := by
    rw [YoungDiagram.prod_cells_eq_prod_range μ hcol0.le, Finset.prod_range_succ', hrow0]
    conv_lhs => rw [show n - k = (n - k - 1) + 1 by omega]
    rw [Finset.prod_range_succ']
    have htop : ∏ j ∈ Finset.range (n - k - 1), YoungDiagram.hookLength μ (0, j + 1) =
        (n - k - 1)! := by
      rw [← prod_range_sub_eq_factorial (n - k - 1)]
      refine Finset.prod_congr rfl fun j hj ↦ ?_
      rw [Finset.mem_range] at hj
      rw [YoungDiagram.hookLength_def, YoungDiagram.armLength_def, YoungDiagram.legLength_def,
        hrow0, hcol_succ j, ite_eq_left (by omega : j + 1 < n - k)]; omega
    have hleft : ∏ i ∈ Finset.range k,
        (∏ j ∈ Finset.range (μ.rowLen (i + 1)), YoungDiagram.hookLength μ (i + 1, j)) = k ! := by
      rw [← prod_range_sub_eq_factorial k]
      refine Finset.prod_congr rfl fun i hi ↦ ?_
      rw [Finset.mem_range] at hi
      rw [hrow_succ i, ite_eq_left hi, Finset.prod_range_one, YoungDiagram.hookLength_def,
        YoungDiagram.armLength_def, YoungDiagram.legLength_def, hrow_succ i, ite_eq_left hi,
        hcol0]; omega
    rw [htop, hleft, hhook00, mul_comm (k !)]
  have hformula := TauCeti.standardCount_mul_prod_hookLength μ
  rw [hprod, YoungDiagram.card_ofPartition] at hformula
  have hrhs : (n - 1).choose k * (k ! * ((n - k - 1)! * n)) = n ! := by
    rw [show k ! * ((n - k - 1)! * n) = k ! * (n - 1 - k)! * n by
        rw [show n - 1 - k = n - k - 1 by omega]; ring, ← mul_assoc, ← mul_assoc,
      Nat.choose_mul_factorial_mul_factorial (by omega : k ≤ n - 1), mul_comm,
      Nat.mul_factorial_pred (by omega : n ≠ 0)]
  exact Nat.mul_right_cancel
    (Nat.mul_pos (Nat.factorial_pos _) (Nat.mul_pos (Nat.factorial_pos _) (by omega)))
    (hformula.trans hrhs.symm)

private theorem pPartitionPoly_ones (k : ℕ) :
    Order.pPartitionPoly
        (OrderDual ↥(YoungDiagram.ofPartition (TauCeti.Nat.Partition.ones k)).cells)
        (YoungDiagram.rowRightToLeftLabeling
          (YoungDiagram.ofPartition (TauCeti.Nat.Partition.ones k))) =
      Polynomial.C ((k ! : ℚ)⁻¹) * (descPochhammer ℚ k).comp (Polynomial.X + 1) := by
  refine Polynomial.eq_of_infinite_eval_eq _ _
    ((Set.infinite_range_of_injective Nat.cast_injective).mono ?_)
  rintro _ ⟨m, rfl⟩; change (Order.pPartitionPoly _ _).eval (m : ℚ) = _
  rw [Order.pPartitionPoly_eval_nat, ← YoungDiagram.card_boundedSSYT_eq_pPartitionCount,
    YoungDiagram.card_boundedSSYT_ofPartition_ones, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one,
    ← Nat.cast_one (R := ℚ), ← Nat.cast_add,
    Nat.cast_choose_eq_descPochhammer_div ℚ (m + 1) k, div_eq_inv_mul]

private theorem pPartitionPoly_ones_eval_neg_two (k : ℕ) :
    (Order.pPartitionPoly
        (OrderDual ↥(YoungDiagram.ofPartition (TauCeti.Nat.Partition.ones k)).cells)
        (YoungDiagram.rowRightToLeftLabeling
          (YoungDiagram.ofPartition (TauCeti.Nat.Partition.ones k)))).eval (-2 : ℚ) =
      (-1 : ℚ) ^ k := by
  have hneg1 : ∀ r : ℕ, (descPochhammer ℚ r).eval (-1 : ℚ) = (-1 : ℚ) ^ r * (r ! : ℚ) := fun r ↦ by
    induction r with
    | zero => simp
    | succ r ih => rw [descPochhammer_succ_eval, ih, pow_succ, Nat.factorial_succ]; push_cast; ring
  rw [pPartitionPoly_ones, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_comp,
    Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one,
    show (-2 : ℚ) + 1 = -1 by ring, hneg1 k]
  field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)]

private theorem strictAnti_of_descentCount_eq_pred {n : ℕ} (hn : 1 ≤ n)
    {σ : Equiv.Perm (Fin n)} (h : σ.descentCount = n - 1) : ∀ ⦃a b : Fin n⦄, a < b → σ b < σ a := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have hcard : (Finset.univ.filter fun j : Fin m ↦ σ j.succ < σ j.castSucc).card =
      (Finset.univ : Finset (Fin m)).card := by
    rw [← Equiv.Perm.descentCount_succ_eq_card_filter, h, Nat.succ_sub_one, Finset.card_fin]
  have huniv := Finset.eq_of_subset_of_card_le (Finset.subset_univ _) hcard.ge
  have hstep : ∀ j : Fin m, σ j.succ < σ j.castSucc := fun j ↦ by
    have hj := Finset.mem_univ j; rw [← huniv, Finset.mem_filter] at hj; exact hj.2
  have hanti : ∀ (k a : ℕ) (ha : a + k < m + 1), k ≠ 0 → σ ⟨a + k, ha⟩ < σ ⟨a, by omega⟩ := by
    intro k; induction k with
    | zero => intro _ _ h0; exact absurd rfl h0
    | succ k ih =>
      intro a ha _; rcases eq_or_ne k 0 with rfl | hk0
      · exact hstep ⟨a, by omega⟩
      · exact (hstep ⟨a + k, by omega⟩).trans (ih a (by omega) hk0)
  intro a b hab; have hab' : a.1 < b.1 := hab
  have hlt := hanti (b.1 - a.1) a.1 (by omega) (by omega)
  rwa [show (⟨a.1, by omega⟩ : Fin (m + 1)) = a from Fin.ext rfl,
    show (⟨a.1 + (b.1 - a.1), by omega⟩ : Fin (m + 1)) = b from
      Fin.ext (Nat.add_sub_of_le hab.le)] at hlt

private theorem cell0_mem {μ : YoungDiagram} {j : ℕ} (hj : j < μ.rowLen 0) :
    (0, j) ∈ μ.cells :=
  (YoungDiagram.mem_cells _).mpr (YoungDiagram.mem_iff_lt_rowLen.mpr hj)

private theorem card_ge_two_of_two_le_rowLen {μ : YoungDiagram} (hrow : 2 ≤ μ.rowLen 0) :
    2 ≤ μ.card :=
  (Finset.card_pair (show ((0, 0) : ℕ × ℕ) ≠ (0, 1) by decide)).symm.trans_le <|
    Finset.card_le_card fun c hc ↦ (Finset.mem_insert.mp hc).elim
      (· ▸ cell0_mem (by omega)) (fun hc' ↦ Finset.mem_singleton.mp hc' ▸ cell0_mem (by omega))

private theorem descentCount_le_card_sub_two_of_two_le_rowLen {μ : YoungDiagram}
    (hrow : 2 ≤ μ.rowLen 0) {σ : Equiv.Perm (Fin μ.card)}
    (hσ : σ ∈ Order.jordanHolderSet (OrderDual ↥μ.cells) (YoungDiagram.rowRightToLeftLabeling μ)) :
    σ.descentCount ≤ μ.card - 2 := by
  have hcard : 2 ≤ μ.card := card_ge_two_of_two_le_rowLen hrow
  have hle_pred : σ.descentCount ≤ μ.card - 1 := σ.descentCount_le_pred
  by_contra hgt
  have hanti :=
    strictAnti_of_descentCount_eq_pred (by omega) (by omega : σ.descentCount = μ.card - 1)
  have h00 := cell0_mem (by omega : 0 < μ.rowLen 0)
  have h01 := cell0_mem (by omega : 1 < μ.rowLen 0)
  have hdual_lt : OrderDual.toDual (⟨(0, 1), h01⟩ : ↥μ.cells) <
      OrderDual.toDual (⟨(0, 0), h00⟩ : ↥μ.cells) :=
    OrderDual.toDual_lt_toDual.mpr (Prod.lt_iff.mpr (Or.inr ⟨le_rfl, Nat.zero_lt_one⟩))
  have hord1 := (Order.mem_jordanHolderSet.mp hσ) hdual_lt
  have hord2 := YoungDiagram.rowRightToLeftLabeling_row_lt μ Nat.zero_lt_one h00 h01
  set u := σ.symm (YoungDiagram.rowRightToLeftLabeling μ (OrderDual.toDual ⟨(0, 1), h01⟩))
  set v := σ.symm (YoungDiagram.rowRightToLeftLabeling μ (OrderDual.toDual ⟨(0, 0), h00⟩))
  have hvu : σ u < σ v := by simp only [u, v, Equiv.apply_symm_apply]; exact hord2
  exact absurd (hanti hord1) (not_lt_of_gt hvu)

private theorem pPartitionPoly_eval_neg_of_des_le (μ : YoungDiagram) {k : ℕ}
    (hk : 1 ≤ k) (hkc : k ≤ μ.card)
    (hdes : ∀ σ ∈ Order.jordanHolderSet (OrderDual ↥μ.cells)
      (YoungDiagram.rowRightToLeftLabeling μ), σ.descentCount ≤ μ.card - k) :
    (Order.pPartitionPoly (OrderDual ↥μ.cells) (YoungDiagram.rowRightToLeftLabeling μ)).eval
      (-(k : ℚ)) = 0 := by
  rw [Order.pPartitionPoly_def, Polynomial.eval_finsetSum]
  refine Finset.sum_eq_zero fun σ hσ ↦ ?_
  have hd := hdes σ hσ
  rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_comp, Polynomial.eval_add,
    Polynomial.eval_X, Polynomial.eval_C, show -(k : ℚ) + ((μ.card - σ.descentCount : ℕ) : ℚ) =
      ((μ.card - σ.descentCount - k : ℕ) : ℚ) by
        rw [Nat.cast_sub (by omega : k ≤ μ.card - σ.descentCount)]; ring,
    descPochhammer_eval_natCast_of_lt (by omega : μ.card - σ.descentCount - k < μ.card), mul_zero]

private theorem centralizerCard_zero_eq {n : ℕ} (hn : 1 ≤ n) :
    centralizerCard n 0 [(1 : ℕ+)] = 0 := by
  rw [centralizerCard_def]
  exact @Nat.card_of_isEmpty _ ⟨fun w ↦ by
    obtain ⟨x, _, hx⟩ :=
      List.exists_cons_of_ne_nil (List.ne_nil_of_length_pos (by omega : 0 < w.1.length))
    have hle := w.2.2.1 x (hx ▸ List.mem_cons_self); have hp := x.pos; omega⟩

private theorem centralizerCard_one_alphabet_eq (n : ℕ) :
    centralizerCard n 1 [(1 : ℕ+)] = 1 := by
  rw [centralizerCard_def]
  have hw : (wordPow [(1 : ℕ+)] n).length = n ∧ (∀ x ∈ wordPow [(1 : ℕ+)] n, (x : ℕ) ≤ 1) ∧
      wordPow [(1 : ℕ+)] n ∈ centralizer [(1 : ℕ+)] :=
    ⟨by simp [length_wordPow], fun x hx ↦ by
      rw [wordPow_singleton, List.mem_replicate] at hx; rw [hx.2]; exact le_rfl,
      mem_centralizer_wordPow_self [(1 : ℕ+)] n⟩
  refine Nat.card_eq_one_iff_exists.mpr ⟨⟨wordPow [(1 : ℕ+)] n, hw⟩, fun w ↦ Subtype.ext ?_⟩
  dsimp only; rw [wordPow_singleton]
  exact List.eq_replicate_iff.mpr
    ⟨w.2.1, fun x hx ↦ PNat.coe_injective (le_antisymm (w.2.2.1 x hx) x.pos)⟩

private noncomputable def cnmTerm {n : ℕ} (lam : n.Partition) : ℚ[X] :=
  Polynomial.C (TauCeti.standardCount (YoungDiagram.ofPartition lam) : ℚ) *
    (Order.pPartitionPoly (OrderDual ↥(dropDiagram lam).cells)
      (YoungDiagram.rowRightToLeftLabeling (dropDiagram lam))).comp
      (Polynomial.X - Polynomial.C 2)

private noncomputable def cnmOnePoly (n : ℕ) : ℚ[X] := ∑ lam : n.Partition, cnmTerm lam

private noncomputable def colPartitions (n : ℕ) : Finset n.Partition :=
  Finset.univ.filter fun lam : n.Partition ↦ (dropDiagram lam).rowLen 0 ≤ 1

private noncomputable def noncolPartitions (n : ℕ) : Finset n.Partition :=
  Finset.univ.filter fun lam : n.Partition ↦ 2 ≤ (dropDiagram lam).rowLen 0

private theorem sum_univ_split_col {α : Type*} [AddCommMonoid α] (n : ℕ) (f : n.Partition → α) :
    ∑ lam : n.Partition, f lam =
      ∑ lam ∈ noncolPartitions n, f lam + ∑ lam ∈ colPartitions n, f lam := by
  have hsplit : (Finset.univ : Finset n.Partition) = noncolPartitions n ∪ colPartitions n := by
    ext lam; simp only [noncolPartitions, colPartitions, Finset.mem_univ, Finset.mem_union,
      Finset.mem_filter, true_and, true_iff]; omega
  have hdisj : Disjoint (noncolPartitions n) (colPartitions n) := Finset.disjoint_left.mpr
    fun lam h1 h2 ↦ by
      simp only [noncolPartitions, colPartitions, Finset.mem_filter] at h1 h2; omega
  rw [hsplit, Finset.sum_union hdisj]

private theorem sum_colPartitions_eq {α : Type*} [AddCommMonoid α] {n : ℕ} (hn : 1 ≤ n)
    (f : n.Partition → α) :
    ∑ lam ∈ colPartitions n, f lam = ∑ k ∈ Finset.range n, f (hookOrIndiscrete n k) := by
  have himg : colPartitions n = (Finset.range n).image (hookOrIndiscrete n) := by
    ext lam; simp only [colPartitions, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_image, Finset.mem_range, rowLen_dropDiagram_le_one_iff hn lam]
    exact ⟨fun ⟨k, hk, h⟩ ↦ ⟨k, hk, h ▸ hookOrIndiscrete_eq hk⟩,
      fun ⟨k, hk, h⟩ ↦ ⟨k, hk, h ▸ hookOrIndiscrete_eq hk⟩⟩
  rw [himg]
  refine Finset.sum_image fun k₁ hk₁ k₂ hk₂ heq ↦ ?_
  rw [Finset.mem_coe, Finset.mem_range] at hk₁ hk₂
  rw [hookOrIndiscrete_eq hk₁, hookOrIndiscrete_eq hk₂] at heq
  exact hookPartition_injective hk₁ hk₂ heq

private theorem cnmOnePoly_natDegree_and_leadingCoeff {n : ℕ} (hn : 2 ≤ n) :
    (cnmOnePoly n).natDegree = n - 1 ∧ (cnmOnePoly n).leadingCoeff = ((n - 1)! : ℚ)⁻¹ := by
  have hdeg_lt : ∀ lam : n.Partition, lam ≠ TauCeti.Nat.Partition.ones n →
      (cnmTerm lam).natDegree < n - 1 := fun lam hne ↦ by
    have hcard_add : (dropDiagram lam).card + (YoungDiagram.ofPartition lam).rowLen 0 = n := by
      simpa [dropDiagram, YoungDiagram.card_ofPartition] using
        card_dropFirstRow_add (YoungDiagram.ofPartition lam)
    have hrow1 := rowLen_zero_ofPartition_pos (by omega) lam
    have hrow_ne : (YoungDiagram.ofPartition lam).rowLen 0 ≠ 1 :=
      mt (rowLen_zero_ofPartition_eq_one_iff (by omega) lam).mp hne
    have hμ_lt : (dropDiagram lam).card < n - 1 := by omega
    have hcomp_deg : ((Order.pPartitionPoly (OrderDual ↥(dropDiagram lam).cells)
        (YoungDiagram.rowRightToLeftLabeling (dropDiagram lam))).comp
        (Polynomial.X - Polynomial.C 2)).natDegree = (dropDiagram lam).card := by
      rw [Polynomial.natDegree_comp, Order.natDegree_pPartitionPoly,
        Polynomial.natDegree_X_sub_C, mul_one]
    exact (Polynomial.natDegree_C_mul_le _ _).trans_lt (hcomp_deg.symm ▸ hμ_lt)
  have hdrop : dropDiagram (TauCeti.Nat.Partition.ones n) =
      YoungDiagram.ofPartition (TauCeti.Nat.Partition.ones (n - 1)) := by
    have h := dropFirstRow_ofPartition_ones (n - 1); rwa [show n - 1 + 1 = n by omega] at h
  have hstd : TauCeti.standardCount (YoungDiagram.ofPartition (TauCeti.Nat.Partition.ones n)) = 1 :=
    by rw [← hookPartition_pred (by omega : 1 ≤ n),
      standardCount_ofPartition_hookPartition (by omega : n - 1 < n), Nat.choose_self]
  have hcomp_eq : ((descPochhammer ℚ (n - 1)).comp (Polynomial.X + 1)).comp
      (Polynomial.X - Polynomial.C 2) = (descPochhammer ℚ (n - 1)).comp (Polynomial.X - 1) := by
    rw [Polynomial.comp_assoc]; congr 1
    rw [Polynomial.add_comp, Polynomial.X_comp, Polynomial.one_comp, Polynomial.C_ofNat]; ring
  have hQ_eq : cnmTerm (TauCeti.Nat.Partition.ones n) =
      Polynomial.C (((n - 1)! : ℚ)⁻¹) * (descPochhammer ℚ (n - 1)).comp (Polynomial.X - 1) := by
    rw [cnmTerm, hstd, Nat.cast_one, Polynomial.C_1, one_mul, hdrop, pPartitionPoly_ones,
      Polynomial.mul_comp, Polynomial.C_comp, hcomp_eq]
  have hc0 : (((n - 1)! : ℚ)⁻¹) ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
  have hsub1 : Polynomial.X - (1 : ℚ[X]) = Polynomial.X - Polynomial.C 1 := by rw [Polynomial.C_1]
  have hdeg_comp : ((descPochhammer ℚ (n - 1)).comp (Polynomial.X - 1)).natDegree = n - 1 := by
    rw [hsub1, Polynomial.natDegree_comp, descPochhammer_natDegree,
      Polynomial.natDegree_X_sub_C, mul_one]
  have hlc_comp : ((descPochhammer ℚ (n - 1)).comp (Polynomial.X - 1)).leadingCoeff = 1 := by
    have hnd : (Polynomial.X - Polynomial.C (1 : ℚ)).natDegree ≠ 0 := by
      rw [Polynomial.natDegree_X_sub_C]; exact one_ne_zero
    rw [hsub1, Polynomial.leadingCoeff_comp hnd, (monic_descPochhammer ℚ (n - 1)).leadingCoeff,
      (Polynomial.monic_X_sub_C 1).leadingCoeff, one_pow, one_mul]
  have hcoeff_top : (cnmOnePoly n).coeff (n - 1) = ((n - 1)! : ℚ)⁻¹ := by
    rw [cnmOnePoly, Polynomial.finsetSum_coeff, Finset.sum_eq_single (TauCeti.Nat.Partition.ones n)]
    · rw [hQ_eq, Polynomial.coeff_C_mul]; conv_lhs => arg 2; arg 2; rw [← hdeg_comp]
      rw [Polynomial.coeff_natDegree, hlc_comp, mul_one]
    · exact fun lam _ hne ↦ Polynomial.coeff_eq_zero_of_natDegree_lt (hdeg_lt lam hne)
    · exact fun hmem ↦ absurd (Finset.mem_univ _) hmem
  have hcoeff_gt : ∀ k, n - 1 < k → (cnmOnePoly n).coeff k = 0 := fun k hk ↦ by
    rw [cnmOnePoly, Polynomial.finsetSum_coeff]; refine Finset.sum_eq_zero fun lam _ ↦ ?_
    by_cases hlam : lam = TauCeti.Nat.Partition.ones n
    · subst hlam; exact Polynomial.coeff_eq_zero_of_natDegree_lt
        (by rw [hQ_eq, Polynomial.natDegree_C_mul hc0, hdeg_comp]; exact hk)
    · exact Polynomial.coeff_eq_zero_of_natDegree_lt ((hdeg_lt lam hlam).trans hk)
  have hdeg_all : (cnmOnePoly n).natDegree = n - 1 := Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
    (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr hcoeff_gt) (hcoeff_top.symm ▸ hc0)
  exact ⟨hdeg_all, by rw [Polynomial.leadingCoeff, hdeg_all, hcoeff_top]⟩

/-- **Polynomiality of `c_{n,m}(1)` (`ppm.tex:1296-1299`, `\label{cnm(1):pro}`)**: for `n ≥ 2`,
there exists a polynomial `P ∈ ℚ[X]` of degree `n - 1` and leading coefficient `1 / (n - 1)!`
such that `P(m) = c_{n,m}(1)` for all `m ≥ 0`. -/
theorem prop_cnm_one_poly {n : ℕ} (hn : 2 ≤ n) :
    ∃ P : ℚ[X], P.natDegree = n - 1 ∧ P.leadingCoeff = ((n - 1)! : ℚ)⁻¹ ∧
      ∀ m : ℕ, P.eval (m : ℚ) = (centralizerCard n m [(1 : ℕ+)] : ℚ) := by
  obtain ⟨hdeg, hlc⟩ := cnmOnePoly_natDegree_and_leadingCoeff hn
  refine ⟨cnmOnePoly n, hdeg, hlc, fun m ↦ ?_⟩
  rcases Nat.lt_trichotomy m 1 with hm0 | rfl | hm
  · obtain rfl : m = 0 := by omega
    rw [Nat.cast_zero, centralizerCard_zero_eq (by omega), Nat.cast_zero, cnmOnePoly,
      Polynomial.eval_finsetSum, sum_univ_split_col]
    have hnoncol : ∑ lam ∈ noncolPartitions n, (cnmTerm lam).eval 0 = 0 :=
      Finset.sum_eq_zero fun lam hlam ↦ by
        have hrow2 : 2 ≤ (dropDiagram lam).rowLen 0 := (Finset.mem_filter.mp hlam).2
        rw [cnmTerm, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_comp,
          Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, zero_sub,
          show (-2 : ℚ) = -((2 : ℕ) : ℚ) by norm_num,
          pPartitionPoly_eval_neg_of_des_le _ (by decide) (card_ge_two_of_two_le_rowLen hrow2)
            fun σ hσ ↦ descentCount_le_card_sub_two_of_two_le_rowLen hrow2 hσ, mul_zero]
    have hcol : ∑ lam ∈ colPartitions n, (cnmTerm lam).eval 0 = 0 := by
      rw [sum_colPartitions_eq (by omega)]
      have hterm : ∑ k ∈ Finset.range n, (cnmTerm (hookOrIndiscrete n k)).eval 0 =
          ∑ k ∈ Finset.range n, (-1 : ℚ) ^ k * ((n - 1).choose k : ℚ) :=
        Finset.sum_congr rfl fun k hk ↦ by
          have hk' : k < n := Finset.mem_range.mp hk
          rw [hookOrIndiscrete_eq hk', cnmTerm, Polynomial.eval_mul, Polynomial.eval_C,
            Polynomial.eval_comp, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
            zero_sub, standardCount_ofPartition_hookPartition hk', dropDiagram_hookPartition hk',
            pPartitionPoly_ones_eval_neg_two k, mul_comm]
      have hbin := add_pow (-1 : ℚ) (1 : ℚ) (n - 1)
      rw [show (-1 : ℚ) + 1 = 0 by ring, zero_pow (by omega : n - 1 ≠ 0),
        show n - 1 + 1 = n by omega] at hbin
      rw [hterm, hbin]; exact Finset.sum_congr rfl fun k _ ↦ by rw [one_pow, mul_one]
    rw [hnoncol, hcol, zero_add]
  · rw [Nat.cast_one, centralizerCard_one_alphabet_eq, Nat.cast_one, cnmOnePoly,
      Polynomial.eval_finsetSum, Finset.sum_eq_single (Nat.Partition.indiscrete n)]
    · rw [← hookPartition_zero (by omega : 0 < n), cnmTerm, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_comp, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
        standardCount_ofPartition_hookPartition (by omega : 0 < n), Nat.choose_zero_right,
        Nat.cast_one, one_mul, dropDiagram_hookPartition (by omega : 0 < n),
        pPartitionPoly_ones 0, Nat.factorial_zero, Nat.cast_one, inv_one, Polynomial.C_1, one_mul,
        descPochhammer_zero, Polynomial.one_comp, Polynomial.eval_one]
    · intro lam _ hne
      have hpos : 0 < (dropDiagram lam).card := by
        have h0 := mt (dropDiagram_card_eq_zero_iff (by omega) lam).mp hne; omega
      rw [cnmTerm, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_comp,
        Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
        show (1 - 2 : ℚ) = -((1 : ℕ) : ℚ) by norm_num,
        pPartitionPoly_eval_neg_of_des_le _ le_rfl hpos fun σ _ ↦ σ.descentCount_le_pred, mul_zero]
    · exact fun hmem ↦ absurd (Finset.mem_univ _) hmem
  · rw [centralizerCard_one_eq_sum_pPartitionPoly hm, cnmOnePoly, Polynomial.eval_finsetSum]
    refine Finset.sum_congr rfl fun lam _ ↦ ?_
    have hcast : (m : ℚ) - 2 = ((m - 2 : ℕ) : ℚ) := by rw [Nat.cast_sub hm]; simp
    rw [cnmTerm, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_comp,
      Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, hcast]

/-! ### Binomial-basis expansion (`\label{cnm(1):th}`) -/

private theorem sum_range_choose_mul_choose_shift {n m : ℕ} (hn : 2 ≤ n) (hm : 1 ≤ m) :
    ∑ k ∈ Finset.range n, (n - 1).choose k * (m - 1).choose k =
      ∑ i ∈ Finset.Ico 1 n, (n - 2).choose (i - 1) * m.choose i := by
  have hlhs : ∑ k ∈ Finset.range n, (n - 1).choose k * (m - 1).choose k =
      ((m - 1) + (n - 1)).choose (n - 1) := by
    rw [Nat.add_choose_eq, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Nat.succ_eq_add_one,
      show n - 1 + 1 = n by omega]
    exact Finset.sum_congr rfl fun k hk ↦ by
      rw [Nat.choose_symm (by rw [Finset.mem_range] at hk; omega), mul_comm]
  have hrhs : ∑ i ∈ Finset.Ico 1 n, (n - 2).choose (i - 1) * m.choose i =
      (m + (n - 2)).choose (n - 1) := by
    rw [Nat.add_choose_eq, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Nat.succ_eq_add_one,
      show n - 1 + 1 = n by omega]; conv_rhs => rw [show n = (n - 1) + 1 by omega]
    rw [Finset.sum_range_succ']; dsimp only
    rw [Nat.sub_zero, show n - 1 + 1 - 1 = n - 1 by omega, show n - 1 + 1 - 2 = n - 2 by omega,
      Nat.choose_eq_zero_of_lt (by omega : n - 2 < n - 1), mul_zero, add_zero,
      Finset.sum_Ico_eq_sum_range]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj' : j < n - 1 := Finset.mem_range.mp hj
    rw [show 1 + j - 1 = j by omega, show 1 + j = j + 1 by omega,
      show n - 1 - (j + 1) = (n - 2) - j by omega, Nat.choose_symm (by omega : j ≤ n - 2), mul_comm]
  rw [hlhs, hrhs, show (m - 1) + (n - 1) = m + (n - 2) by omega]

private noncomputable def noncolTermCoeff {n : ℕ} (lam : n.Partition) (i : ℕ) : ℕ :=
  TauCeti.standardCount (YoungDiagram.ofPartition lam) *
    ∑ σ ∈ Order.jordanHolderSet (OrderDual ↥(dropDiagram lam).cells)
        (YoungDiagram.rowRightToLeftLabeling (dropDiagram lam)),
      if 2 ≤ i ∧ i ≤ (dropDiagram lam).card then
        ((dropDiagram lam).card - σ.descentCount - 2).choose ((dropDiagram lam).card - i)
      else 0

private noncomputable def aNat (n i : ℕ) : ℕ :=
  (n - 2).choose (i - 1) + ∑ lam ∈ noncolPartitions n, noncolTermCoeff lam i

private theorem noncol_pPartitionCount_eq {n m : ℕ} (hn : 1 ≤ n) (hm : 2 ≤ m) {lam : n.Partition}
    (hlam : lam ∈ noncolPartitions n) :
    Order.pPartitionCount (OrderDual ↥(dropDiagram lam).cells)
        (YoungDiagram.rowRightToLeftLabeling (dropDiagram lam)) (m - 2) =
      ∑ σ ∈ Order.jordanHolderSet (OrderDual ↥(dropDiagram lam).cells)
          (YoungDiagram.rowRightToLeftLabeling (dropDiagram lam)),
        ∑ i ∈ Finset.Ico 1 n,
          (if 2 ≤ i ∧ i ≤ (dropDiagram lam).card then
            ((dropDiagram lam).card - σ.descentCount - 2).choose ((dropDiagram lam).card - i)
          else 0) * m.choose i := by
  have hrow2 : 2 ≤ (dropDiagram lam).rowLen 0 := (Finset.mem_filter.mp hlam).2
  have hμ_le : (dropDiagram lam).card ≤ n - 1 := by
    have hadd : (dropDiagram lam).card + (YoungDiagram.ofPartition lam).rowLen 0 = n := by
      simpa [dropDiagram, YoungDiagram.card_ofPartition] using
        card_dropFirstRow_add (YoungDiagram.ofPartition lam)
    have hpos := rowLen_zero_ofPartition_pos hn lam; omega
  have hμ_ge2 : 2 ≤ (dropDiagram lam).card := card_ge_two_of_two_le_rowLen hrow2
  rw [Order.pPartitionCount_eq_sum_choose]; refine Finset.sum_congr rfl fun σ hσ ↦ ?_
  have hdes := descentCount_le_card_sub_two_of_two_le_rowLen hrow2 hσ
  set p := (dropDiagram lam).card - σ.descentCount - 2
  have hp_le : p ≤ (dropDiagram lam).card - 2 := by omega
  rw [show m - 2 + (dropDiagram lam).card - σ.descentCount = m + p by omega, Nat.add_choose_eq,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  have hsub1 : ∀ i ∈ Finset.range ((dropDiagram lam).card + 1),
      m.choose i * p.choose ((dropDiagram lam).card - i) = (if 2 ≤ i ∧ i ≤ (dropDiagram lam).card
        then p.choose ((dropDiagram lam).card - i) else 0) * m.choose i := fun i hi ↦ by
    rw [Finset.mem_range] at hi; by_cases hi2 : 2 ≤ i
    · rw [ite_eq_left ⟨hi2, by omega⟩, mul_comm]
    · rw [ite_eq_right (by omega : ¬ (2 ≤ i ∧ i ≤ (dropDiagram lam).card)), zero_mul,
        Nat.choose_eq_zero_of_lt (by omega : p < (dropDiagram lam).card - i), mul_zero]
  have hrange_eq : Finset.range ((dropDiagram lam).card + 1) =
      insert 0 (Finset.Ico 1 ((dropDiagram lam).card + 1)) := by
    ext i; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
  rw [Finset.sum_congr rfl hsub1, hrange_eq, Finset.sum_insert (by simp),
    ite_eq_right (by omega : ¬ (2 ≤ (0 : ℕ) ∧ (0 : ℕ) ≤ (dropDiagram lam).card)),
    zero_mul, zero_add]
  refine Finset.sum_subset (Finset.Ico_subset_Ico_right (by omega : (dropDiagram lam).card + 1 ≤ n))
    fun i hi hnot ↦ ?_
  rw [Finset.mem_Ico] at hi hnot
  rw [ite_eq_right (by omega : ¬ (2 ≤ i ∧ i ≤ (dropDiagram lam).card)), zero_mul]

private theorem eq_of_sum_range_mul_choose_eq {n : ℕ} {f g : ℕ → ℚ}
    (h : ∀ m < n, ∑ k ∈ Finset.range n, f k * (m.choose k : ℚ) =
      ∑ k ∈ Finset.range n, g k * (m.choose k : ℚ)) :
    ∀ k < n, f k = g k := by
  intro k hk; induction k using Nat.strong_induction_on with
  | ind m ih =>
    have hdiff : ∑ k ∈ Finset.range n, (f k - g k) * (m.choose k : ℚ) = 0 := by
      simp_rw [sub_mul, Finset.sum_sub_distrib, h m hk, sub_self]
    have hsingle : ∑ k ∈ Finset.range n, (f k - g k) * (m.choose k : ℚ) =
        (f m - g m) * (m.choose m : ℚ) := by
      refine Finset.sum_eq_single m (fun j _ hne ↦ ?_)
        (fun hnot ↦ absurd (Finset.mem_range.mpr hk) hnot)
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · rw [ih j hlt (hlt.trans hk), sub_self, zero_mul]
      · rw [Nat.choose_eq_zero_of_lt hgt, Nat.cast_zero, mul_zero]
    rw [hsingle, Nat.choose_self, Nat.cast_one, mul_one, sub_eq_zero] at hdiff; exact hdiff

/-- **Binomial-basis expansion existence (`ppm.tex:1345-1427`, `\label{cnm(1):th}`)**: for
`n ≥ 2`, there exist coefficients `a_k` supported on `{1, …, n - 1}` with
`c_{n,m}(1) = ∑_{k=0}^{n-1} a_k \binom{m}{k}` for all `m ≥ 0`, satisfying (a)--(e). -/
theorem thm_cnm_one_coeffs_exists {n : ℕ} (hn : 2 ≤ n) :
    ∃ a : ℕ → ℚ,
      (∀ k, n ≤ k → a k = 0) ∧
      (∀ m : ℕ, (centralizerCard n m [(1 : ℕ+)] : ℚ) =
        ∑ k ∈ Finset.range n, a k * (m.choose k : ℚ)) ∧
      a 0 = 0 ∧ a 1 = 1 ∧ a 2 = (n.choose (n / 2) : ℚ) - 2 ∧ a (n - 1) = 1 ∧
      ∀ i, 1 ≤ i → i ≤ n - 1 → ∃ p : ℕ+, a i = (p : ℚ) := by
  let a : ℕ → ℚ := fun k ↦ if 1 ≤ k ∧ k < n then (aNat n k : ℚ) else 0
  have ha_zero : ∀ k, n ≤ k → a k = 0 := fun k hk ↦ ite_eq_right (by omega : ¬ (1 ≤ k ∧ k < n))
  have ha0 : a 0 = 0 := ite_eq_right (by omega : ¬ (1 ≤ (0 : ℕ) ∧ (0 : ℕ) < n))
  have ha1 : a 1 = 1 := by
    dsimp only [a]; rw [ite_eq_left (by omega : 1 ≤ (1 : ℕ) ∧ (1 : ℕ) < n), aNat, Nat.sub_self,
      Nat.choose_zero_right, Finset.sum_eq_zero fun _ _ ↦ by
        rw [noncolTermCoeff, Finset.sum_eq_zero fun _ _ ↦ ite_eq_right (by omega), mul_zero],
      add_zero, Nat.cast_one]
  have ha_sum : ∀ m : ℕ, (centralizerCard n m [(1 : ℕ+)] : ℚ) =
      ∑ k ∈ Finset.range n, a k * (m.choose k : ℚ) := by
    intro m
    rcases Nat.lt_trichotomy m 1 with hm0 | rfl | hm
    · obtain rfl : m = 0 := by omega
      rw [centralizerCard_zero_eq (by omega), Nat.cast_zero]; symm
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · rw [ha0, zero_mul]
      · rw [Nat.choose_eq_zero_of_lt hk, Nat.cast_zero, mul_zero]
    · rw [centralizerCard_one_alphabet_eq, Nat.cast_one]; symm; rw [Finset.sum_eq_single 1]
      · rw [ha1, Nat.choose_self, Nat.cast_one, mul_one]
      · intro k _ _; rcases Nat.eq_zero_or_pos k with rfl | hkpos
        · rw [ha0, zero_mul]
        · rw [Nat.choose_eq_zero_of_lt (by omega : 1 < k), Nat.cast_zero, mul_zero]
      · exact fun hnot ↦ absurd (Finset.mem_range.mpr (by omega : 1 < n)) hnot
    · have hIco : ∑ k ∈ Finset.range n, a k * (m.choose k : ℚ) =
          ∑ i ∈ Finset.Ico 1 n, (aNat n i : ℚ) * (m.choose i : ℚ) := by
        conv_lhs => rw [show n = (n - 1) + 1 by omega]
        rw [Finset.sum_range_succ', ha0, zero_mul, add_zero, Finset.sum_Ico_eq_sum_range]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hj' : j < n - 1 := Finset.mem_range.mp hj; dsimp only [a]
        rw [ite_eq_left (by omega : 1 ≤ j + 1 ∧ j + 1 < n), show 1 + j = j + 1 by omega]
      let term (lam : n.Partition) : ℚ :=
        (TauCeti.standardCount (YoungDiagram.ofPartition lam) : ℚ) *
          (Order.pPartitionPoly (OrderDual ↥(dropDiagram lam).cells)
            (YoungDiagram.rowRightToLeftLabeling (dropDiagram lam))).eval ((m - 2 : ℕ) : ℚ)
      rw [hIco, centralizerCard_one_eq_sum_pPartitionPoly hm]
      change ∑ lam : n.Partition, term lam = _
      rw [sum_univ_split_col]
      have hcol : ∑ lam ∈ colPartitions n, term lam =
          ∑ i ∈ Finset.Ico 1 n, ((n - 2).choose (i - 1) : ℚ) * (m.choose i : ℚ) := by
        rw [sum_colPartitions_eq (by omega)]
        have hcast : ∀ k ∈ Finset.range n, term (hookOrIndiscrete n k) =
            (((n - 1).choose k * (m - 1).choose k : ℕ) : ℚ) := fun k hk ↦ by
          have hk' : k < n := Finset.mem_range.mp hk; dsimp only [term]
          rw [hookOrIndiscrete_eq hk', standardCount_ofPartition_hookPartition hk',
            dropDiagram_hookPartition hk', Order.pPartitionPoly_eval_nat,
            ← YoungDiagram.card_boundedSSYT_eq_pPartitionCount,
            YoungDiagram.card_boundedSSYT_ofPartition_ones, show m - 2 + 1 = m - 1 by omega,
            Nat.cast_mul]
        rw [Finset.sum_congr rfl hcast, ← Nat.cast_sum,
          sum_range_choose_mul_choose_shift hn (by omega), Nat.cast_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by rw [Nat.cast_mul]
      have hnoncol : ∑ lam ∈ noncolPartitions n, term lam = ∑ i ∈ Finset.Ico 1 n,
          (∑ lam ∈ noncolPartitions n, (noncolTermCoeff lam i : ℚ)) * (m.choose i : ℚ) := by
        have hstep1 : ∀ lam ∈ noncolPartitions n, term lam =
            ∑ i ∈ Finset.Ico 1 n, (noncolTermCoeff lam i : ℚ) * (m.choose i : ℚ) :=
          fun lam hlam ↦ by
            dsimp only [term]; rw [Order.pPartitionPoly_eval_nat, ← Nat.cast_mul]
            simp_rw [← Nat.cast_mul]; rw [← Nat.cast_sum]; congr 1
            rw [noncol_pPartitionCount_eq (by omega) hm hlam, Finset.sum_comm, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [noncolTermCoeff, mul_assoc, Finset.sum_mul]
        rw [Finset.sum_congr rfl hstep1, Finset.sum_comm]
        exact Finset.sum_congr rfl fun i _ ↦ by rw [Finset.sum_mul]
      rw [hnoncol, hcol, add_comm, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← add_mul]; congr 1; simp only [aNat, Nat.cast_add, Nat.cast_sum]
  have ha2 : a 2 = (n.choose (n / 2) : ℚ) - 2 := by
    rcases eq_or_lt_of_le hn with rfl | hn3
    · rw [ha_zero 2 le_rfl]; norm_num
    · have hc2 := ha_sum 2; rw [centralizerCard_two_eq_choose] at hc2
      have hsum2 : ∑ k ∈ Finset.range n, a k * ((2 : ℕ).choose k : ℚ) = 2 + a 2 := by
        rw [show n = (n - 3) + 3 by omega, Finset.sum_range_succ', Finset.sum_range_succ',
          Finset.sum_range_succ', Finset.sum_eq_zero fun k _ ↦ by
            rw [Nat.choose_eq_zero_of_lt (by omega : 2 < k + 1 + 1 + 1), Nat.cast_zero, mul_zero],
          zero_add, ha0, ha1]; norm_num; ring
      linarith
  have hapred : a (n - 1) = 1 := by
    obtain ⟨P, hPdeg, hPlc, hPeval⟩ := prop_cnm_one_poly hn
    let Q : ℚ[X] := ∑ k ∈ Finset.range n,
      Polynomial.C (a k) * Polynomial.C ((k ! : ℚ)⁻¹) * descPochhammer ℚ k
    have hQP : Q = P := Polynomial.eq_of_infinite_eval_eq Q P
      ((Set.infinite_range_of_injective Nat.cast_injective).mono <| by
        rintro _ ⟨m, rfl⟩; change Q.eval (m : ℚ) = P.eval (m : ℚ); rw [hPeval m, ha_sum m]
        simp only [Q, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C]
        exact Finset.sum_congr rfl fun k _ ↦ by
          rw [mul_assoc, Nat.cast_choose_eq_descPochhammer_div ℚ m k, div_eq_inv_mul])
    have hQcoeff : Q.coeff (n - 1) = a (n - 1) * ((n - 1)! : ℚ)⁻¹ := by
      rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single (n - 1)]
      · rw [mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul]
        have hdp : (descPochhammer ℚ (n - 1)).coeff (n - 1) = 1 := by
          conv_lhs => arg 2; rw [← descPochhammer_natDegree ℚ (n - 1)]
          rw [Polynomial.coeff_natDegree, (monic_descPochhammer ℚ (n - 1)).leadingCoeff]
        rw [hdp, mul_one]
      · intro k hk _; have hk' : k < n - 1 := by rw [Finset.mem_range] at hk; omega
        rw [mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul,
          Polynomial.coeff_eq_zero_of_natDegree_lt ((descPochhammer_natDegree ℚ k).symm ▸ hk'),
          mul_zero, mul_zero]
      · exact fun hnot ↦ absurd (Finset.mem_range.mpr (by omega : n - 1 < n)) hnot
    have hPcoeff : P.coeff (n - 1) = ((n - 1)! : ℚ)⁻¹ := by
      conv_lhs => rw [← hPdeg]; rw [Polynomial.coeff_natDegree, hPlc]
    exact mul_right_cancel₀ (inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)))
      (by rw [← hQcoeff, hQP, hPcoeff, one_mul])
  exact ⟨a, ha_zero, ha_sum, ha0, ha1, ha2, hapred, fun i hi1 hin ↦
    ⟨⟨aNat n i, Nat.add_pos_left (Nat.choose_pos (by omega)) _⟩, ite_eq_left ⟨hi1, by omega⟩⟩⟩

/-- **Binomial-basis coefficient theorem (`ppm.tex:1345-1427`, `\label{cnm(1):th}`)**: any
sequence `a` supported in `{0, …, n - 1}` satisfying
`c_{n,m}(1) = ∑_{k=0}^{n-1} a_k \binom{m}{k}` for all `m ≥ 0` satisfies (a)--(e). -/
theorem thm_cnm_one_coeffs {n : ℕ} (hn : 2 ≤ n) {a : ℕ → ℚ}
    (ha_zero : ∀ k, n ≤ k → a k = 0)
    (ha : ∀ m : ℕ, (centralizerCard n m [(1 : ℕ+)] : ℚ) =
      ∑ k ∈ Finset.range n, a k * (m.choose k : ℚ)) :
    a 0 = 0 ∧ a 1 = 1 ∧ a 2 = (n.choose (n / 2) : ℚ) - 2 ∧ a (n - 1) = 1 ∧
    ∀ i, 1 ≤ i → i ≤ n - 1 → ∃ p : ℕ+, a i = (p : ℚ) := by
  obtain ⟨a₀, _, ha₀_sum, ha₀0, ha₀1, ha₀2, ha₀pred, ha₀pos⟩ := thm_cnm_one_coeffs_exists hn
  have hagree : ∀ k < n, a k = a₀ k := eq_of_sum_range_mul_choose_eq fun m _ ↦ by
    rw [← ha m, ← ha₀_sum m]
  refine ⟨(hagree 0 (by omega)).trans ha₀0, (hagree 1 (by omega)).trans ha₀1, ?_,
    (hagree (n - 1) (by omega)).trans ha₀pred, fun i hi1 hin ↦ ?_⟩
  · rcases eq_or_lt_of_le hn with rfl | hn3
    · rw [ha_zero 2 le_rfl]; norm_num
    · exact (hagree 2 hn3).trans ha₀2
  · rw [hagree i (by omega)]; exact ha₀pos i hi1 hin

/-! ### Standardization and refined centralizer counts (`ppm.tex:1446-1504`) -/

private theorem one_mem_of_mem_centralizer_one {w : List ℕ+} (hne : w ≠ [])
    (hw : w ∈ centralizer [(1 : ℕ+)]) : (1 : ℕ+) ∈ w := by
  have htab_ne : insertionTableau w ≠ [] := fun h0 ↦ by
    have hperm := flatten_insertionTableau_perm w
    rw [h0, List.flatten_nil, List.perm_comm, List.perm_nil] at hperm; exact hne hperm
  obtain ⟨r, rs, htab⟩ := List.exists_cons_of_ne_nil htab_ne
  have hr_ne : r ≠ [] := fun h0 ↦
    (isTableauRows_insertionTableau w).nil_notMem (htab ▸ h0 ▸ List.mem_cons_self)
  obtain ⟨x, xs, hr⟩ := List.exists_cons_of_ne_nil hr_ne
  have hx_row : x ∈ rowOf w 1 := by
    rw [rowOf_one, htab, List.getD_cons_zero, hr]; exact List.mem_cons_self
  rw [← (prop_C_one_row w).mp hw x hx_row]; exact mem_of_mem_rowOf hx_row

private theorem greeneIncEnding_le_of_equiv {u v : List ℕ+} (e : Fin u.length ≃ Fin v.length)
    (he_lt : ∀ i j : Fin u.length, i < j ↔ e i < e j)
    (he_le : ∀ i j : Fin u.length, i ≤ j ↔ e i ≤ e j)
    (hle : ∀ i j : Fin u.length, i < j → u[i.1] ≤ u[j.1] → v[(e i).1] ≤ v[(e j).1])
    (h1 : ∀ i : Fin u.length, u[i.1] = 1 → v[(e i).1] = 1) :
    greeneIncEnding u 1 ≤ greeneIncEnding v 1 := by
  rw [greeneIncEnding_def]; refine Finset.sup_le fun S hS ↦ ?_
  rw [@Finset.mem_filter _ _ (Classical.decPred _)] at hS
  obtain ⟨hinc, hend⟩ := hS.2; let S' : Finset (Fin v.length) := S.map e.toEmbedding
  rw [← Finset.card_map e.toEmbedding]
  refine le_trans le_rfl (Finset.le_sup
    ((@Finset.mem_filter _ _ (Classical.decPred _)).mpr ⟨Finset.mem_univ S', ?_, ?_⟩))
  · rw [isKIncreasingSubword_iff] at hinc ⊢; obtain ⟨c, hc⟩ := hinc
    refine ⟨fun i ↦ c ⟨e.symm i.1, Finset.mem_map_equiv.mp i.2⟩, fun i j hij hcij ↦ ?_⟩
    have hlt : e.symm i.1 < e.symm j.1 := by
      rw [he_lt, Equiv.apply_symm_apply, Equiv.apply_symm_apply]; exact hij
    have hout := hle (e.symm i.1) (e.symm j.1) hlt
      (hc ⟨e.symm i.1, Finset.mem_map_equiv.mp i.2⟩ ⟨e.symm j.1, Finset.mem_map_equiv.mp j.2⟩
        hlt hcij)
    simp only [Equiv.apply_symm_apply] at hout; exact hout
  · rcases hend with rfl | ⟨m, hm, hwm, hmmax⟩
    · exact Or.inl (by rw [Finset.map_empty])
    · refine Or.inr ⟨e m, Finset.mem_map_equiv.mpr (by simpa using hm), h1 m hwm, fun i hi ↦ ?_⟩
      rw [← Equiv.apply_symm_apply e i, ← he_le]
      exact hmmax (e.symm i) (Finset.mem_map_equiv.mp hi)

private theorem greeneIncEnding_map_of_le_iff {w : List ℕ+} {f : ℕ+ → ℕ+}
    (hf : ∀ a ∈ w, ∀ b ∈ w, a ≤ b ↔ f a ≤ f b) (hf1 : ∀ a ∈ w, f a = 1 ↔ a = 1) :
    greeneIncEnding (w.map f) 1 = greeneIncEnding w 1 := by
  let e : Fin w.length ≃ Fin (w.map f).length := finCongr (List.length_map f).symm
  refine le_antisymm
    (greeneIncEnding_le_of_equiv e.symm (fun _ _ ↦ Iff.rfl) (fun _ _ ↦ Iff.rfl)
      (fun i j _ h ↦ by simp only [List.getElem_map] at h
                        exact (hf _ (List.getElem_mem _) _ (List.getElem_mem _)).mpr h)
      (fun i h ↦ by
        simp only [List.getElem_map] at h; exact (hf1 _ (List.getElem_mem _)).mp h))
    (greeneIncEnding_le_of_equiv e (fun _ _ ↦ Iff.rfl) (fun _ _ ↦ Iff.rfl)
      (fun i j _ h ↦ by simp only [e, finCongr_apply, Fin.val_cast, List.getElem_map]
                        exact (hf _ (List.getElem_mem _) _ (List.getElem_mem _)).mp h)
      (fun i h ↦ by simp only [e, finCongr_apply, Fin.val_cast, List.getElem_map]
                    exact (hf1 _ (List.getElem_mem _)).mpr h))

private theorem mem_centralizer_one_map_iff {w : List ℕ+} {f : ℕ+ → ℕ+}
    (hf : ∀ a ∈ w, ∀ b ∈ w, a ≤ b ↔ f a ≤ f b) (hf1 : ∀ a ∈ w, f a = 1 ↔ a = 1) :
    w.map f ∈ centralizer [(1 : ℕ+)] ↔ w ∈ centralizer [(1 : ℕ+)] := by
  rw [prop_C_one_lwi (w.map f), prop_C_one_lwi w, lwi_def, lwi_def, lwiEnding_def,
    lwiEnding_def, greeneInc_map_of_le_iff hf 1, greeneIncEnding_map_of_le_iff hf hf1]

private theorem pairwise_lt_of_sort (U : Finset ℕ+) : (U.sort (· ≤ ·)).Pairwise (· < ·) :=
  U.sortedLT_sort.pairwise

private theorem getElem_le_iff_of_pairwise_lt {L : List ℕ+} (hL : L.Pairwise (· < ·))
    {i j : ℕ} (hi : i < L.length) (hj : j < L.length) : i ≤ j ↔ L[i] ≤ L[j] := by
  refine ⟨fun hij ↦ (eq_or_lt_of_le hij).elim (· ▸ le_rfl)
    fun hlt ↦ ((List.pairwise_iff_getElem.mp hL) i j hi hj hlt).le, fun hle ↦ ?_⟩
  by_contra hgt
  exact absurd ((List.pairwise_iff_getElem.mp hL) j i hj hi (Nat.lt_of_not_ge hgt))
    (not_lt_of_ge hle)

private theorem head_sort_eq_one {U : Finset ℕ+} (h1 : (1 : ℕ+) ∈ U)
    {hpos : 0 < (U.sort (· ≤ ·)).length} : (U.sort (· ≤ ·))[0]'hpos = 1 := by
  obtain ⟨j, hj, hj_eq⟩ := List.getElem_of_mem ((Finset.mem_sort (· ≤ ·)).mpr h1)
  have h0j := (getElem_le_iff_of_pairwise_lt (pairwise_lt_of_sort U) hpos hj).mp (Nat.zero_le j)
  rw [hj_eq] at h0j; exact le_antisymm h0j one_le

private theorem isPacked_stdWord {w : List ℕ+} : IsPacked (distinctCount w) (stdWord w) := by
  set S := w.toFinset.sort (· ≤ ·)
  have hlen : S.length = distinctCount w := by rw [distinctCount_def, Finset.length_sort]
  rw [isPacked_iff, stdWord_def]; constructor
  · intro y hy; rw [List.mem_map] at hy; obtain ⟨a, ha, rfl⟩ := hy
    have hidx : S.idxOf a < distinctCount w :=
      hlen ▸ List.idxOf_lt_length_of_mem ((Finset.mem_sort (· ≤ ·)).mpr (List.mem_toFinset.mpr ha))
    change (Nat.succPNat (S.idxOf a) : ℕ) ≤ distinctCount w; rw [Nat.succPNat_coe]; omega
  · intro b hb; have hblt : (b : ℕ) - 1 < S.length := by have bp := b.pos; omega
    rw [List.mem_map]; refine ⟨S[(b : ℕ) - 1],
      List.mem_toFinset.mp ((Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem hblt)), ?_⟩
    have hidx : S.idxOf (S.get ⟨(b : ℕ) - 1, hblt⟩) = (b : ℕ) - 1 :=
      List.get_idxOf (w.toFinset.sort_nodup (· ≤ ·)) ⟨(b : ℕ) - 1, hblt⟩
    change Nat.succPNat (S.idxOf (S.get ⟨(b : ℕ) - 1, hblt⟩)) = b
    rw [hidx]; exact PNat.coe_injective (by rw [Nat.succPNat_coe]; have bp := b.pos; omega)

private theorem card_finset_Icc_two_powerset (m r : ℕ) (hm : 1 ≤ m) :
    Nat.card {T : Finset ℕ+ // T.card = r ∧ ∀ x ∈ T, 2 ≤ (x : ℕ) ∧ (x : ℕ) ≤ m} =
      (m - 1).choose r := by
  let f : ↥(Finset.Icc 2 m) ↪ ℕ+ :=
    ⟨fun y ↦ ⟨y.1, Nat.lt_of_lt_of_le (by decide) (Finset.mem_Icc.mp y.2).1⟩,
      fun _ _ h ↦ Subtype.ext (congrArg PNat.val h)⟩
  let S : Finset ℕ+ := (Finset.Icc 2 m).attach.map f
  have hS : S.card = m - 1 := by
    rw [Finset.card_map, Finset.card_attach, Nat.card_Icc]; omega
  have hmemS : ∀ x : ℕ+, x ∈ S ↔ 2 ≤ (x : ℕ) ∧ (x : ℕ) ≤ m := fun x ↦ by
    simp only [S, f, Finset.mem_map, Finset.mem_attach, true_and, Subtype.exists]
    exact ⟨by rintro ⟨y, hy, rfl⟩; exact Finset.mem_Icc.mp hy,
      fun h ↦ ⟨x.1, Finset.mem_Icc.mpr h, PNat.coe_injective rfl⟩⟩
  let e : {T : Finset ℕ+ // T.card = r ∧ ∀ x ∈ T, 2 ≤ (x : ℕ) ∧ (x : ℕ) ≤ m} ≃
      ↥(S.powersetCard r) :=
    { toFun := fun T ↦ ⟨T.1, Finset.mem_powersetCard.mpr
        ⟨fun x hx ↦ (hmemS x).mpr (T.2.2 x hx), T.2.1⟩⟩
      invFun := fun A ↦ ⟨A.1, (Finset.mem_powersetCard.mp A.2).2,
        fun x hx ↦ (hmemS x).mp ((Finset.mem_powersetCard.mp A.2).1 hx)⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe, Finset.card_powersetCard, hS]

private noncomputable def relabelList (T : Finset ℕ+) : List ℕ+ := 1 :: T.sort (· ≤ ·)

private noncomputable def relabelWord (T : Finset ℕ+) (v : List ℕ+) : List ℕ+ :=
  v.map fun y : ℕ+ ↦ (relabelList T).getD (y.val - 1) 1

private theorem relabelList_length (T : Finset ℕ+) {k : ℕ} (hk : 1 ≤ k) (hT : T.card = k - 1) :
    (relabelList T).length = k := by
  simp only [relabelList, List.length_cons, Finset.length_sort, hT]; omega

private theorem relabelList_pairwise_lt (T : Finset ℕ+) (hT : ∀ x ∈ T, 2 ≤ (x : ℕ)) :
    (relabelList T).Pairwise (· < ·) := by
  rw [relabelList, List.pairwise_cons]
  refine ⟨fun b hb ↦ ?_, pairwise_lt_of_sort T⟩
  have hb2 := hT b ((Finset.mem_sort (· ≤ ·)).mp hb); change (1 : ℕ) < (b : ℕ); omega

private theorem relabelWord_toFinset (T : Finset ℕ+) {v : List ℕ+} {k : ℕ}
    (hk : 1 ≤ k) (hT : T.card = k - 1) (hv : IsPacked k v) :
    (relabelWord T v).toFinset = (relabelList T).toFinset := by
  have hlen := relabelList_length T hk hT
  ext z; simp only [relabelWord, List.mem_toFinset, List.mem_map]; constructor
  · rintro ⟨y, hy, rfl⟩
    have hy_le := (isPacked_iff.mp hv).1 y hy; have yp := y.pos
    rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem (by omega)
  · intro hzR; obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hzR
    refine ⟨Nat.succPNat i, (isPacked_iff.mp hv).2 _ (by rw [Nat.succPNat_coe]; omega), ?_⟩
    rw [List.getD_eq_getElem _ _ (by rw [Nat.succPNat_coe]; omega)]; simp [Nat.succPNat_coe]

private theorem relabelWord_mem_centralizer {T : Finset ℕ+} {v : List ℕ+} {k : ℕ}
    (hk : 1 ≤ k) (hT : T.card = k - 1) (hT2 : ∀ x ∈ T, 2 ≤ (x : ℕ))
    (hv : IsPacked k v) (hvc : v ∈ centralizer [(1 : ℕ+)]) :
    relabelWord T v ∈ centralizer [(1 : ℕ+)] := by
  have hlen := relabelList_length T hk hT; have hlt := relabelList_pairwise_lt T hT2
  rw [relabelWord]
  refine (mem_centralizer_one_map_iff (fun a ha b hb ↦ ?_) (fun a ha ↦ ?_)).mpr hvc
  · have ha_le := (isPacked_iff.mp hv).1 a ha; have hb_le := (isPacked_iff.mp hv).1 b hb
    have ap := a.pos; have bp := b.pos
    rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega),
      ← getElem_le_iff_of_pairwise_lt hlt]
    change (a : ℕ) ≤ (b : ℕ) ↔ (a : ℕ) - 1 ≤ (b : ℕ) - 1; omega
  · have ha_le := (isPacked_iff.mp hv).1 a ha; have ap := a.pos
    rw [List.getD_eq_getElem _ _ (by omega)]; constructor
    · intro h1
      have hle0 : (a : ℕ) - 1 ≤ 0 :=
        (getElem_le_iff_of_pairwise_lt hlt (by omega) (by omega)).mpr (by rw [h1]; exact le_rfl)
      exact PNat.coe_injective (by change (a : ℕ) = 1; omega)
    · rintro rfl; rfl

/-- **Refined centralizer enumeration (`ppm.tex:1446-1459`)**: for `n, m, k ≥ 1`,
`c_{n,m,k}(1) = b_{n,k} \binom{m - 1}{k - 1}` via standardization and inverse relabeling. -/
theorem thm_centralizerDistinctCard_one {n m k : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) (hk : 1 ≤ k) :
    centralizerDistinctCard n m k [(1 : ℕ+)] =
      packedCentralizerOneCard n k * (m - 1).choose (k - 1) := by
  let A := {w : List ℕ+ //
    w.length = n ∧ isWordBounded m w ∧ distinctCount w = k ∧ w ∈ centralizer [(1 : ℕ+)]}
  let B := {v : List ℕ+ // v.length = n ∧ IsPacked k v ∧ v ∈ centralizer [(1 : ℕ+)]}
  let C := {T : Finset ℕ+ // T.card = k - 1 ∧ ∀ x ∈ T, 2 ≤ (x : ℕ) ∧ (x : ℕ) ≤ m}
  have toStd : ∀ w : A, IsPacked k (stdWord w.1) ∧ stdWord w.1 ∈ centralizer [(1 : ℕ+)] ∧
      (w.1.toFinset.erase 1).card = k - 1 ∧
      ∀ x ∈ w.1.toFinset.erase 1, 2 ≤ (x : ℕ) ∧ (x : ℕ) ≤ m := fun w ↦ by
    have h1mem := one_mem_of_mem_centralizer_one (List.ne_nil_of_length_pos (by omega)) w.2.2.2.2
    let S := w.1.toFinset.sort (· ≤ ·)
    have hS_lt := pairwise_lt_of_sort w.1.toFinset
    have hS_pos : 0 < S.length := by rw [Finset.length_sort, ← distinctCount_def, w.2.2.2.1]; omega
    have hS0 : S[0]'hS_pos = 1 := head_sort_eq_one (List.mem_toFinset.mpr h1mem)
    have hidx : ∀ a ∈ w.1, S.idxOf a < S.length := fun a ha ↦
      List.idxOf_lt_length_of_mem ((Finset.mem_sort (· ≤ ·)).mpr (List.mem_toFinset.mpr ha))
    have hf_le : ∀ a ∈ w.1, ∀ b ∈ w.1,
        a ≤ b ↔ Nat.succPNat (S.idxOf a) ≤ Nat.succPNat (S.idxOf b) := fun a ha b hb ↦ by
      change a ≤ b ↔ (Nat.succPNat (S.idxOf a) : ℕ) ≤ (Nat.succPNat (S.idxOf b) : ℕ)
      rw [Nat.succPNat_coe, Nat.succPNat_coe, Nat.succ_le_succ_iff,
        getElem_le_iff_of_pairwise_lt hS_lt (hidx a ha) (hidx b hb),
        List.getElem_idxOf (hidx a ha), List.getElem_idxOf (hidx b hb)]
    have hf1 : ∀ a ∈ w.1, Nat.succPNat (S.idxOf a) = 1 ↔ a = 1 := fun a ha ↦ by
      obtain ⟨s0, t, hS_eq⟩ := List.exists_cons_of_ne_nil (List.ne_nil_of_length_pos hS_pos)
      have hs0 : s0 = 1 := by simpa [hS_eq] using hS0
      subst hs0; constructor
      · intro h1; have hc : S.idxOf a + 1 = 1 := congrArg PNat.val h1
        have hget := List.getElem_idxOf (hidx a ha)
        simp only [show S.idxOf a = 0 by omega] at hget; exact hget.symm.trans hS0
      · rintro rfl; rw [hS_eq, List.idxOf_cons_self]; rfl
    have hpk := isPacked_stdWord (w := w.1); rw [w.2.2.2.1] at hpk
    refine ⟨hpk, by rw [stdWord_def]; exact (mem_centralizer_one_map_iff hf_le hf1).mpr w.2.2.2.2,
      by rw [Finset.card_erase_of_mem (List.mem_toFinset.mpr h1mem),
        ← distinctCount_def, w.2.2.2.1],
      fun x hx ↦ ⟨by have := x.pos; have : (x : ℕ) ≠ 1 := fun h ↦
        (Finset.mem_erase.mp hx).1 (PNat.coe_injective h); omega,
        w.2.2.1 x (List.mem_toFinset.mp (Finset.mem_erase.mp hx).2)⟩⟩
  have toRel : ∀ (v : B) (T : C), isWordBounded m (relabelWord T.1 v.1) ∧
      distinctCount (relabelWord T.1 v.1) = k ∧
      relabelWord T.1 v.1 ∈ centralizer [(1 : ℕ+)] := fun v T ↦ by
    have hT2 : ∀ x ∈ T.1, 2 ≤ (x : ℕ) := fun x hx ↦ (T.2.2 x hx).1
    have hlt := relabelList_pairwise_lt T.1 hT2
    have hfin := relabelWord_toFinset T.1 hk T.2.1 v.2.2.1
    refine ⟨fun x hx ↦ ?_, by rw [distinctCount_def, hfin,
      List.toFinset_card_of_nodup hlt.nodup, relabelList_length T.1 hk T.2.1],
      relabelWord_mem_centralizer hk T.2.1 hT2 v.2.2.1 v.2.2.2⟩
    have hxR : x ∈ relabelList T.1 := List.mem_toFinset.mp (hfin ▸ List.mem_toFinset.mpr hx)
    exact (List.mem_cons.mp hxR).elim (· ▸ hm) fun hT ↦ (T.2.2 _ ((Finset.mem_sort _).mp hT)).2
  have e : A ≃ B × C :=
    { toFun := fun w ↦ ⟨⟨stdWord w.1, (length_stdWord w.1).trans w.2.1, (toStd w).1, (toStd w).2.1⟩,
        ⟨w.1.toFinset.erase 1, (toStd w).2.2.1, (toStd w).2.2.2⟩⟩
      invFun := fun ⟨v, T⟩ ↦ ⟨relabelWord T.1 v.1, (List.length_map _).trans v.2.1, (toRel v T).1,
        (toRel v T).2.1, (toRel v T).2.2⟩
      left_inv := fun w ↦ Subtype.ext <| by
        have h1mem :=
          one_mem_of_mem_centralizer_one (List.ne_nil_of_length_pos (by omega)) w.2.2.2.2
        set S := w.1.toFinset.sort (· ≤ ·)
        have hlt := relabelList_pairwise_lt (w.1.toFinset.erase 1) fun x hx ↦ by
          have := x.pos; have : (x : ℕ) ≠ 1 := fun h ↦
            (Finset.mem_erase.mp hx).1 (PNat.coe_injective h); omega
        have hperm : (relabelList (w.1.toFinset.erase 1)).Perm S := by
          refine (List.perm_ext_iff_of_nodup hlt.nodup (w.1.toFinset.sort_nodup _)).mpr fun x ↦ ?_
          simp only [relabelList, List.mem_cons, Finset.mem_sort, Finset.mem_erase,
            List.mem_toFinset]
          exact ⟨fun h ↦ h.elim (· ▸ h1mem) And.right,
            fun hx ↦ if hx1 : x = 1 then Or.inl hx1 else Or.inr ⟨hx1, hx⟩⟩
        have hRS := hperm.eq_of_pairwise' (r := (· ≤ ·))
          (hlt.imp le_of_lt) ((pairwise_lt_of_sort _).imp le_of_lt)
        change relabelWord (w.1.toFinset.erase 1) (stdWord w.1) = w.1
        rw [relabelWord, stdWord_def, List.map_map]
        refine (List.map_congr_left fun a ha ↦ ?_).trans (List.map_id _)
        have hia := List.idxOf_lt_length_of_mem
          ((Finset.mem_sort (· ≤ ·)).mpr (List.mem_toFinset.mpr ha))
        change (relabelList (w.1.toFinset.erase 1)).getD ((Nat.succPNat (S.idxOf a)).val - 1) 1 = a
        rw [Nat.succPNat_coe, Nat.succ_sub_one, hRS, List.getD_eq_getElem _ _ hia,
          List.getElem_idxOf hia]
      right_inv := fun ⟨v, T⟩ ↦ by
        have hT2 : ∀ x ∈ T.1, 2 ≤ (x : ℕ) := fun x hx ↦ (T.2.2 x hx).1
        have hlt := relabelList_pairwise_lt T.1 hT2
        have hlen := relabelList_length T.1 hk T.2.1
        have hfin := relabelWord_toFinset T.1 hk T.2.1 v.2.2.1
        have hsort : (relabelWord T.1 v.1).toFinset.sort (· ≤ ·) = relabelList T.1 := by
          rw [hfin]; exact (List.toFinset_sort (· ≤ ·) hlt.nodup).mpr (hlt.imp le_of_lt)
        refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
        · change stdWord (relabelWord T.1 v.1) = v.1
          rw [stdWord_def, hsort, relabelWord, List.map_map]
          refine (List.map_congr_left fun y hy ↦ ?_).trans (List.map_id _)
          have hylt : (y : ℕ) - 1 < (relabelList T.1).length := by
            have := (isPacked_iff.mp v.2.2.1).1 y hy; have := y.pos; omega
          change Nat.succPNat ((relabelList T.1).idxOf ((relabelList T.1).getD (y.val - 1) 1)) = y
          rw [List.getD_eq_getElem _ _ hylt]
          have hidx := List.get_idxOf hlt.nodup ⟨y.val - 1, hylt⟩
          change Nat.succPNat
            ((relabelList T.1).idxOf ((relabelList T.1).get ⟨y.val - 1, hylt⟩)) = y
          rw [hidx]
          exact PNat.coe_injective (by dsimp only; rw [Nat.succPNat_coe]; have := y.pos; omega)
        · change (relabelWord T.1 v.1).toFinset.erase 1 = T.1; rw [hfin]
          have hR : (relabelList T.1).toFinset = insert (1 : ℕ+) T.1 := by
            ext z; simp only [relabelList, List.toFinset_cons, Finset.mem_insert,
              List.mem_toFinset, Finset.mem_sort]
          rw [hR, Finset.erase_insert fun h1 ↦ by
            have := hT2 1 h1; change 2 ≤ (1 : ℕ) at this; omega] }
  rw [centralizerDistinctCard_def, Nat.card_congr e, Nat.card_prod,
    ← packedCentralizerOneCard_def, card_finset_Icc_two_powerset m (k - 1) hm]

private theorem centralizerCard_eq_sum_distinctCard {n m : ℕ} (hn : 1 ≤ n) (u : List ℕ+) :
    centralizerCard n m u = ∑ k ∈ Finset.Icc 1 n, centralizerDistinctCard n m k u := by
  let A := {w : List ℕ+ // w.length = n ∧ (∀ x ∈ w, (x : ℕ) ≤ m) ∧ w ∈ centralizer u}
  let F (k : Finset.Icc 1 n) :=
    {w : List ℕ+ // w.length = n ∧ isWordBounded m w ∧ distinctCount w = k.1 ∧ w ∈ centralizer u}
  have he : A ≃ Σ k : Finset.Icc 1 n, F k :=
    { toFun := fun w ↦
        have hne := List.ne_nil_of_length_pos (by omega : 0 < w.1.length)
        have hpos : 1 ≤ distinctCount w.1 := distinctCount_def w.1 ▸ Finset.one_le_card.mpr
          ⟨w.1.head hne, List.mem_toFinset.mpr (List.head_mem hne)⟩
        have hle : distinctCount w.1 ≤ n :=
          distinctCount_def w.1 ▸ (List.toFinset_card_le w.1).trans w.2.1.le
        ⟨⟨distinctCount w.1, Finset.mem_Icc.mpr ⟨hpos, hle⟩⟩,
          ⟨w.1, w.2.1, w.2.2.1, rfl, w.2.2.2⟩⟩
      invFun := fun ⟨_, w⟩ ↦ ⟨w.1, w.2.1, w.2.2.1, w.2.2.2.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨⟨_, _⟩, ⟨_, _, _, rfl, _⟩⟩ ↦ rfl }
  have hfin : ∀ k : Finset.Icc 1 n, Finite (F k) := fun _ ↦ @Finite.of_injective _
    {w : List ℕ+ // w.length = n ∧ isWordBounded m w} (finite_boundedWords n m)
    (fun w ↦ ⟨w.1, w.2.1, w.2.2.1⟩) fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)
  rw [centralizerCard_def, Nat.card_congr he, @Nat.card_sigma _ _ _ hfin]
  simp only [F, ← centralizerDistinctCard_def]
  exact Finset.sum_coe_sort (Finset.Icc 1 n) (fun k ↦ centralizerDistinctCard n m k u)

/-- **Shifted binomial decomposition (`ppm.tex:1463-1469`, `\label{cnm(1):neweq}`)**: for
`1 ≤ n ≤ m`, `c_{n,m}(1) = ∑_{k=1}^n b_{n,k} \binom{m - 1}{k - 1}`. -/
theorem cor_cnm_one_neweq {n m : ℕ} (hn : 1 ≤ n) (hm : n ≤ m) :
    centralizerCard n m [(1 : ℕ+)] =
      ∑ k ∈ Finset.Icc 1 n, packedCentralizerOneCard n k * (m - 1).choose (k - 1) := by
  rw [centralizerCard_eq_sum_distinctCard hn [(1 : ℕ+)]]
  exact Finset.sum_congr rfl fun k hk ↦
    thm_centralizerDistinctCard_one hn (hn.trans hm) (Finset.mem_Icc.mp hk).1

private theorem pairwise_gt_decreasingWord (n : ℕ) : (decreasingWord n).Pairwise (· > ·) := by
  induction n with
  | zero => simp [decreasingWord_zero]
  | succ n ih =>
    rw [decreasingWord_succ, List.pairwise_cons]; refine ⟨fun x hx ↦ ?_, ih⟩
    have hle := mem_decreasingWord_iff.mp hx
    change (x : ℕ) < (Nat.succPNat n : ℕ); rw [Nat.succPNat_coe]; omega

/-- **Packed centralizer coefficient properties (`ppm.tex:1473-1504`, `\label{cnm(1):eq2}`)**:
for `n ≥ 1`, `b_{n,k} ≥ 1` for `1 ≤ k ≤ n`, `b_{n,1} = 1`,
`b_{n,2} = \binom{n}{\lfloor n/2 \rfloor} - 1`, and `b_{n,n} = 1`. -/
theorem thm_packedCentralizerOneCard_props {n : ℕ} (hn : 1 ≤ n) :
    (∀ k, 1 ≤ k → k ≤ n → 1 ≤ packedCentralizerOneCard n k) ∧
    packedCentralizerOneCard n 1 = 1 ∧ packedCentralizerOneCard n 2 = n.choose (n / 2) - 1 ∧
    packedCentralizerOneCard n n = 1 := by
  have ha : ∀ k, 1 ≤ k → k ≤ n → 1 ≤ packedCentralizerOneCard n k := fun k hk1 hkn ↦ by
    rw [packedCentralizerOneCard_def]
    let w := decreasingWord k ++ List.replicate (n - k) (1 : ℕ+)
    have hw_len : w.length = n := by simp [w, length_decreasingWord]; omega
    have hw_pack : IsPacked k w := (isPacked_iff).mpr
      ⟨fun x hx ↦ (List.mem_append.mp hx).elim mem_decreasingWord_iff.mp
        (fun hr ↦ by rw [List.eq_of_mem_replicate hr]; exact hk1),
       fun _ ha ↦ List.mem_append_left _ (mem_decreasingWord_iff.mpr ha)⟩
    have hw_mem : w ∈ centralizer [(1 : ℕ+)] := by
      rw [mem_centralizer_iff]
      have h1 : KnuthEquiv ([1] ++ decreasingWord k) (decreasingWord k ++ [1]) := by
        simpa using knuthEquiv_cons_decreasingWord k (x := (1 : ℕ+)) hk1
      have hrep : ([1] : List ℕ+) ++ List.replicate (n - k) 1 = List.replicate (n - k) 1 ++ [1] :=
        by rw [List.singleton_append, ← List.replicate_succ, List.replicate_succ']
      simpa only [w, List.append_assoc, hrep] using h1.append_right (List.replicate (n - k) 1)
    exact @Nat.card_pos _ ⟨⟨w, hw_len, hw_pack, hw_mem⟩⟩ <| @Finite.of_injective
      {v : List ℕ+ // v.length = n ∧ IsPacked k v ∧ v ∈ centralizer [(1 : ℕ+)]}
      {v : List ℕ+ // v.length = n ∧ isWordBounded k v} (finite_boundedWords n k)
      (fun v ↦ ⟨v.1, v.2.1, (isPacked_iff.mp v.2.2.1).1⟩) fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)
  have hb : packedCentralizerOneCard n 1 = 1 := by
    rw [packedCentralizerOneCard_def]; refine Nat.card_eq_one_iff_exists.mpr
      ⟨⟨wordPow [(1 : ℕ+)] n, by simp [length_wordPow], (isPacked_iff).mpr
        (by rw [wordPow_singleton]; exact ⟨fun _ hx ↦ (List.eq_of_mem_replicate hx).symm ▸
          le_rfl, fun a ha ↦ (show a = 1 from PNat.coe_injective (le_antisymm ha a.pos)) ▸
            List.mem_replicate.mpr ⟨by omega, rfl⟩⟩), mem_centralizer_wordPow_self _ n⟩,
      fun v ↦ Subtype.ext <| by
        dsimp only; rw [wordPow_singleton]
        exact List.eq_replicate_iff.mpr ⟨v.2.1, fun x hx ↦
          PNat.coe_injective (le_antisymm ((isPacked_iff.mp v.2.2.1).1 x hx) x.pos)⟩⟩
  have hc : packedCentralizerOneCard n 2 = n.choose (n / 2) - 1 := by
    rcases eq_or_lt_of_le hn with rfl | hn2
    · rw [show packedCentralizerOneCard 1 2 = 0 by
        rw [packedCentralizerOneCard_def]
        exact @Nat.card_of_isEmpty _ ⟨fun v ↦ by
          have hsub : ({(1 : ℕ+), 2} : Finset ℕ+) ⊆ v.1.toFinset := fun x hx ↦
            (Finset.mem_insert.mp hx).elim
              (·.symm ▸ List.mem_toFinset.mpr ((isPacked_iff.mp v.2.2.1).2 1 (by decide)))
              (fun h ↦ (Finset.mem_singleton.mp h).symm ▸
                List.mem_toFinset.mpr ((isPacked_iff.mp v.2.2.1).2 2 (by decide)))
          have := (Finset.card_pair (by decide)).symm.trans_le (Finset.card_le_card hsub)
          have hle := List.toFinset_card_le v.1; rw [v.2.1] at hle; omega⟩]; norm_num
    · have hsum := centralizerCard_eq_sum_distinctCard hn [(1 : ℕ+)] (m := 2)
      rw [centralizerCard_two_eq_choose] at hsum
      have h1 := Finset.sum_congr (s₁ := Finset.Icc 1 n) rfl fun k hk ↦
        thm_centralizerDistinctCard_one hn (by decide : 1 ≤ 2) (Finset.mem_Icc.mp hk).1
      have hIcc : Finset.Icc 1 n = insert 1 (insert 2 (Finset.Icc 3 n)) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have htail :
          ∑ k ∈ Finset.Icc 3 n, packedCentralizerOneCard n k * (2 - 1).choose (k - 1) = 0 :=
        Finset.sum_eq_zero fun k hk ↦ by
          have := (Finset.mem_Icc.mp hk).1; rw [Nat.choose_eq_zero_of_lt (by omega), mul_zero]
      rw [h1, hIcc, Finset.sum_insert (by simp), Finset.sum_insert (by simp),
        htail, add_zero] at hsum
      simp only [Nat.sub_self, Nat.choose_zero_right, mul_one, show 2 - 1 = 1 by decide,
        Nat.choose_self, hb] at hsum; omega
  have hd : packedCentralizerOneCard n n = 1 := by
    rw [packedCentralizerOneCard_def]
    have hdw_pack : IsPacked n (decreasingWord n) := (isPacked_iff).mpr
      ⟨fun _ ↦ mem_decreasingWord_iff.mp, fun _ ↦ mem_decreasingWord_iff.mpr⟩
    have hdw_mem : decreasingWord n ∈ centralizer [(1 : ℕ+)] := by
      rw [mem_centralizer_iff]; simpa using knuthEquiv_cons_decreasingWord n (x := (1 : ℕ+)) hn
    have hnodup_ref : ((List.range n).map Nat.succPNat).Nodup := List.nodup_range.map fun _ _ h ↦ by
      have := congrArg PNat.val h; simp only [Nat.succPNat_coe] at this; omega
    exact Nat.card_eq_one_iff_exists.mpr
      ⟨⟨decreasingWord n, length_decreasingWord n, hdw_pack, hdw_mem⟩, fun v ↦ Subtype.ext <| by
        have hv_perm := isPermWord_iff_length_and_isPacked.mpr ⟨v.2.1, v.2.2.1⟩
        have hv_nodup : v.1.Nodup := hv_perm.nodup_iff.mpr hnodup_ref
        have hend : greeneIncEnding v.1 1 ≤ 1 := by
          rw [greeneIncEnding_def]; refine Finset.sup_le fun S hS ↦ ?_
          rw [@Finset.mem_filter _ _ (Classical.decPred _)] at hS
          rcases hS.2.2 with rfl | ⟨m, hm, hvm, hm_max⟩
          · simp
          · obtain ⟨c, hc⟩ := (isKIncreasingSubword_iff _ _ _).mp hS.2.1
            have hinj := List.nodup_iff_injective_getElem.mp hv_nodup
            have h1 : ∀ r ∈ S, v.1[r.1] = 1 := fun r hr ↦
              (eq_or_lt_of_le (hm_max r hr)).elim (· ▸ hvm) fun hlt ↦ by
                have hle := hc ⟨r, hr⟩ ⟨m, hm⟩ hlt (Subsingleton.elim _ _)
                change v.1[r.1] ≤ v.1[m.1] at hle; rw [hvm] at hle
                exact le_antisymm hle one_le
            exact Finset.card_le_one.mpr fun i hi j hj ↦
              (hinj (a₁ := i) (a₂ := m) ((h1 i hi).trans hvm.symm)).trans
                (hinj (a₁ := j) (a₂ := m) ((h1 j hj).trans hvm.symm)).symm
        have hinc1 : greeneInc v.1 1 ≤ 1 := by
          have heq := (prop_C_one_lwi v.1).mp v.2.2.2
          rw [lwi_def, lwiEnding_def] at heq; exact heq ▸ hend
        have hv_pw : v.1.Pairwise (· > ·) := by
          rw [List.pairwise_iff_getElem]; intro i j hi hj hij; by_contra hle
          have hne : v.1[i] ≠ v.1[j] := fun h ↦ hij.ne <| congrArg Fin.val <|
            List.nodup_iff_injective_getElem.mp hv_nodup (a₁ := ⟨i, hi⟩) (a₂ := ⟨j, hj⟩) h
          have hlt : v.1[i] < v.1[j] := lt_of_le_of_ne (not_lt.mp hle) hne
          have hS : IsKIncreasingSubword v.1 1 ({⟨i, hi⟩, ⟨j, hj⟩} : Finset (Fin v.1.length)) := by
            rw [isKIncreasingSubword_iff]; refine ⟨fun _ ↦ 0, fun a b hab _ ↦ ?_⟩
            rcases Finset.mem_insert.mp a.2 with ha | ha <;>
              rcases Finset.mem_insert.mp b.2 with hb | hb
            · rw [ha, hb] at hab; exact absurd hab (lt_irrefl _)
            · simp only [ha, Finset.mem_singleton.mp hb]; exact hlt.le
            · rw [Finset.mem_singleton.mp ha, hb] at hab; exact absurd hab (not_lt_of_gt hij)
            · rw [Finset.mem_singleton.mp ha, Finset.mem_singleton.mp hb] at hab
              exact absurd hab (lt_irrefl _)
          have := (Finset.card_pair (fun he ↦ hij.ne (congrArg Fin.val he))).symm.trans_le
            (card_le_greeneInc hS); omega
        have hdw_perm : (decreasingWord n).Perm ((List.range n).map Nat.succPNat) := by
          rw [decreasingWord_def]; exact (List.reverse_perm _).map Nat.succPNat
        exact (hv_perm.trans hdw_perm.symm).eq_of_pairwise' (r := (· ≥ ·))
          (hv_pw.imp le_of_lt) ((pairwise_gt_decreasingWord n).imp le_of_lt)⟩
  exact ⟨ha, hb, hc, hd⟩

/-- **Shifted binomial-basis coefficient theorem (`ppm.tex:1473-1504`, `\label{cnm(1):eq2}`)**:
any sequence `b` supported in `{1, …, n}` satisfying
`c_{n,m}(1) = ∑_{k=1}^n b_k \binom{m - 1}{k - 1}` for all `m ≥ n` satisfies (a)--(d). -/
theorem thm_cnm_one_shifted_coeffs {n : ℕ} (hn : 1 ≤ n) {b : ℕ → ℚ}
    (hb_zero : ∀ k, k = 0 ∨ n < k → b k = 0)
    (hb : ∀ m, n ≤ m → (centralizerCard n m [(1 : ℕ+)] : ℚ) =
      ∑ k ∈ Finset.Icc 1 n, b k * ((m - 1).choose (k - 1) : ℚ)) :
    (∀ k, 1 ≤ k → k ≤ n → ∃ p : ℕ+, b k = (p : ℚ)) ∧
    b 1 = 1 ∧ b 2 = (n.choose (n / 2) : ℚ) - 1 ∧ b n = 1 := by
  let polyOf : (ℕ → ℚ) → ℚ[X] := fun f ↦ ∑ k ∈ Finset.Icc 1 n,
    Polynomial.C (f k) * Polynomial.C (((k - 1)! : ℚ)⁻¹) *
      (descPochhammer ℚ (k - 1)).comp (Polynomial.X - Polynomial.C 1)
  have heval_nat : ∀ (f : ℕ → ℚ) (m : ℕ) (hm1 : 1 ≤ m),
      (polyOf f).eval (m : ℚ) = ∑ k ∈ Finset.Icc 1 n, f k * ((m - 1).choose (k - 1) : ℚ) :=
    fun f m hm1 ↦ by
      rw [Polynomial.eval_finsetSum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_C,
        Polynomial.eval_comp, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
        ← Nat.cast_one (R := ℚ), ← Nat.cast_sub hm1, mul_assoc,
        Nat.cast_choose_eq_descPochhammer_div ℚ (m - 1) (k - 1), div_eq_inv_mul]
  have hPQ : polyOf b = polyOf (fun k ↦ (packedCentralizerOneCard n k : ℚ)) := by
    refine Polynomial.eq_of_infinite_eval_eq _ _ ((Set.infinite_range_of_injective
      (show Function.Injective fun t : ℕ ↦ ((n + t : ℕ) : ℚ) from fun _ _ h ↦ by
        have := Nat.cast_injective (R := ℚ) h; omega)).mono ?_)
    rintro _ ⟨t, rfl⟩
    change (polyOf b).eval ((n + t : ℕ) : ℚ) =
      (polyOf fun k ↦ (packedCentralizerOneCard n k : ℚ)).eval ((n + t : ℕ) : ℚ)
    rw [heval_nat _ _ (by omega), heval_nat _ _ (by omega), ← hb (n + t) (by omega),
      cor_cnm_one_neweq hn (by omega : n ≤ n + t), Nat.cast_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [Nat.cast_mul]
  have hagree : ∀ j < n, b (j + 1) = (packedCentralizerOneCard n (j + 1) : ℚ) :=
    eq_of_sum_range_mul_choose_eq fun m _ ↦ by
      have hev := congrArg (Polynomial.eval ((m + 1 : ℕ) : ℚ)) hPQ
      rw [heval_nat _ _ (by omega), heval_nat _ _ (by omega), show Finset.Icc 1 n =
          Finset.Ico 1 (n + 1) by ext; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega,
        Finset.sum_Ico_eq_sum_range, Finset.sum_Ico_eq_sum_range] at hev
      simpa only [show n + 1 - 1 = n by omega, Nat.add_sub_cancel,
        show ∀ j : ℕ, 1 + j = j + 1 by intro; omega] using hev
  obtain ⟨hpos, hb1, hb2, hbn⟩ := thm_packedCentralizerOneCard_props hn
  have hbk : ∀ k, 1 ≤ k → k ≤ n → b k = (packedCentralizerOneCard n k : ℚ) := fun k hk1 hkn ↦ by
    have h := hagree (k - 1) (by omega); rwa [show k - 1 + 1 = k by omega] at h
  refine ⟨fun k hk1 hkn ↦ ⟨⟨packedCentralizerOneCard n k, hpos k hk1 hkn⟩, hbk k hk1 hkn⟩,
    by rw [hbk 1 le_rfl hn, hb1, Nat.cast_one], ?_, by rw [hbk n hn le_rfl, hbn, Nat.cast_one]⟩
  rcases eq_or_lt_of_le hn with rfl | hn2
  · rw [hb_zero 2 (Or.inr (by decide))]; norm_num
  · rw [hbk 2 (by decide) hn2, hb2, Nat.cast_sub (Nat.choose_pos (Nat.div_le_self n 2)),
      Nat.cast_one]

end Papers.arxiv_2512_21401
