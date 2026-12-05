module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitry Fuchs, Alexandre Kirillov,
   "Representations of the group of two-diagonal triangular matrices", arXiv:2507.03769,
   https://arxiv.org/abs/2507.03769v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Combinatorics.Enumerative.Composition
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Fib.Basic

import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.Ring

/-!
# Ordered Partitions, Refinement Intervals, Parity Types, and Sparse Sequences

Combinatorial theory of ordered partitions (`Composition n`) and sparse subsets of `Fin n` used by
Fuchs and Kirillov for representations of two-diagonal upper unitriangular matrices, proved under
standard Lean axioms.

## Main declarations

- `evenPartCount`, `oddPartCount`, `orbitHalfDim`, `evenPartCount_add_oddPartCount`,
  `mod_two_eq_oddPartCount_mod_two`, `two_mul_orbitHalfDim`, `card_composition_even_odd`: block
  parity counts $\mu, \nu$, orbit half-dimension $k = (n - \nu)/2$, and binomial enumeration.
- `CompositionRefines`, `dividerCount`, `compositionInterval`,
  `compositionRefines_iff_exists_subCompositions`, `oddPartCount_mono`, `card_compositionInterval`,
  `oddPartCount_eq_on_interval`: refinement partial order, subdivision, and intervals.
- `IsEvenType`, `IsOddType`, `qEven`, `qOdd`, `qEven_add_qOdd`, `qEven_eq_qOdd_succ`, `qEven_even`,
  `qEven_odd`, `qOdd_even`, `qOdd_odd`, `qEven_eq_two_mul_qOdd_of_even`,
  `qEven_add_one_eq_two_mul_qOdd_of_odd`, `corollary_2_5_odd_disproof`,
  `card_composition_ones_twos`, `card_composition_odd_parts`: parity types and counts.
- `IsSparseSubset`, `card_sparseSubsets`, `sparseMinus`, `sparsePlus`,
  `card_sparseMinus_add_card_sparsePlus`, `subset_sparsePlus`, `sparsePlus_card_pos`: sparse
  subsets of `Fin n`, Fibonacci count $F_{n+2}$, and $I^-, I^+$.

## Source correspondence

Source file: `twodiagonal5new.tex` (`arXiv:2507.03769v1`):
- Sections 2.1–2.2, Lemma 2.2 (lines 170–194): parity counts and `card_composition_even_odd`.
- Section 2.3.1 (lines 205–239): `CompositionRefines` and `compositionInterval`.
- Sections 2.3.2–2.3.3 (lines 240–360): Lemma 2.3, Proposition 2.4, Corollary 2.5, Props. 2.6–2.7.
- Sections 3.3.1–3.3.2, Proposition 3.2 (lines 601–625): `IsSparseSubset`, `sparseMinus`,
  `sparsePlus`.

## Formalization Notes

- In `arXiv:2507.03769v1`, Section 2.3.3, Corollary 2.5 (`twodiagonal5new.tex`, line 323), the odd
  $n$ case is printed as $Q_{\mathrm{even}}(n) = 2 Q_{\mathrm{odd}}(n) + 1$. Proposition 2.4 gives
  $Q_{\mathrm{even}}(n) + 1 = 2 Q_{\mathrm{odd}}(n)$, i.e.,
  $Q_{\mathrm{even}}(n) = 2 Q_{\mathrm{odd}}(n) - 1$ (e.g. $Q_{\mathrm{even}}(3) = 3$ and
  $Q_{\mathrm{odd}}(3) = 2$). Both the repaired identities and `corollary_2_5_odd_disproof` are
  formalized below.
-/

public section

namespace Papers.arxiv_2507_03769

/-! ### Block Parity Counts, Orbit Half-Dimension, and Binomial Enumeration -/

/-- The number $\mu$ of even blocks in an ordered partition `P : Composition n`. -/
def evenPartCount {n : ℕ} (P : Composition n) : ℕ := P.blocks.countP (fun x ↦ decide (Even x))

/-- The number $\nu$ of odd blocks in an ordered partition `P : Composition n`. -/
def oddPartCount {n : ℕ} (P : Composition n) : ℕ := P.blocks.countP (fun x ↦ decide (Odd x))

/-- Unfolding lemma for `evenPartCount`. -/
theorem evenPartCount_def {n : ℕ} (P : Composition n) :
    evenPartCount P = P.blocks.countP (fun x ↦ decide (Even x)) := by rfl

/-- Unfolding lemma for `oddPartCount`. -/
theorem oddPartCount_def {n : ℕ} (P : Composition n) :
    oddPartCount P = P.blocks.countP (fun x ↦ decide (Odd x)) := by rfl

private theorem list_countP_even_add_odd :
    ∀ l : List ℕ, l.countP (fun x ↦ decide (Even x)) + l.countP (fun x ↦ decide (Odd x)) = l.length
  | [] => rfl
  | x :: xs => by
    have ih := list_countP_even_add_odd xs
    rcases Nat.even_or_odd x with hx | hx
    · simp [hx, Nat.not_odd_iff_even.mpr hx, ← ih]; omega
    · simp [hx, Nat.not_even_iff_odd.mpr hx, ← ih]; omega

private theorem list_sum_mod_two_eq_countP_odd_mod_two :
    ∀ l : List ℕ, l.sum % 2 = (l.countP (fun x ↦ decide (Odd x))) % 2
  | [] => rfl
  | x :: xs => by
    have ih := list_sum_mod_two_eq_countP_odd_mod_two xs
    rcases Nat.even_or_odd x with hx | hx
    · have hx0 := Nat.even_iff.mp hx
      simp only [List.sum_cons, List.countP_cons, Nat.not_odd_iff_even.mpr hx, decide_false,
        Bool.false_eq_true, ↓reduceIte, Nat.add_zero]; omega
    · have hx1 := Nat.odd_iff.mp hx
      simp only [List.sum_cons, List.countP_cons, hx, decide_true, ↓reduceIte]; omega

private theorem list_two_mul_even_add_odd_le_sum :
    ∀ l : List ℕ, (∀ x ∈ l, 0 < x) →
      2 * l.countP (fun x ↦ decide (Even x)) + l.countP (fun x ↦ decide (Odd x)) ≤ l.sum
  | [], _ => Nat.le_refl 0
  | x :: xs, hpos => by
    have hx_pos : 0 < x := hpos x List.mem_cons_self
    have ih := list_two_mul_even_add_odd_le_sum xs (fun y hy ↦ hpos y (List.mem_cons_of_mem _ hy))
    rcases Nat.even_or_odd x with hx | hx
    · have hx2 : 2 ≤ x := by rcases hx with ⟨k, rfl⟩; omega
      simp only [List.countP_cons, hx, decide_true, ↓reduceIte, Nat.not_odd_iff_even.mpr hx,
        decide_false, Bool.false_eq_true, Nat.add_zero, List.sum_cons]; omega
    · simp only [List.countP_cons, Nat.not_even_iff_odd.mpr hx, decide_false, Bool.false_eq_true,
        ↓reduceIte, Nat.add_zero, hx, decide_true, List.sum_cons]; omega

/-- Every block of `P` is either even or odd, so `evenPartCount P + oddPartCount P = P.length`. -/
@[simp, grind =] theorem evenPartCount_add_oddPartCount {n : ℕ} (P : Composition n) :
    evenPartCount P + oddPartCount P = P.length := list_countP_even_add_odd P.blocks

/-- The number of even blocks in `P` does not exceed `P.length`. -/
theorem evenPartCount_le_length {n : ℕ} (P : Composition n) : evenPartCount P ≤ P.length := by
  have := evenPartCount_add_oddPartCount P; omega

/-- The number of odd blocks in `P` does not exceed `P.length`. -/
theorem oddPartCount_le_length {n : ℕ} (P : Composition n) : oddPartCount P ≤ P.length := by
  have := evenPartCount_add_oddPartCount P; omega

/-- The number of odd blocks in `P : Composition n` is at most `n`. -/
theorem oddPartCount_le {n : ℕ} (P : Composition n) : oddPartCount P ≤ n :=
  (oddPartCount_le_length P).trans P.length_le

/-- Weighted size bound `2 * evenPartCount P + oddPartCount P ≤ n` for `P : Composition n`. -/
theorem two_mul_evenPartCount_add_oddPartCount_le {n : ℕ} (P : Composition n) :
    2 * evenPartCount P + oddPartCount P ≤ n :=
  (list_two_mul_even_add_odd_le_sum P.blocks (fun _ hx ↦ P.blocks_pos hx)).trans_eq P.blocks_sum

/-- `n` and `oddPartCount P` have the same remainder modulo `2`. -/
theorem mod_two_eq_oddPartCount_mod_two {n : ℕ} (P : Composition n) :
    n % 2 = oddPartCount P % 2 :=
  (congrArg (· % 2) P.blocks_sum.symm).trans (list_sum_mod_two_eq_countP_odd_mod_two P.blocks)

/-- `n - oddPartCount P` is always even. -/
theorem even_sub_oddPartCount {n : ℕ} (P : Composition n) : Even (n - oddPartCount P) := by
  have := oddPartCount_le P; have := mod_two_eq_oddPartCount_mod_two P; rw [Nat.even_iff]; omega

/-- `n + oddPartCount P` is always even. -/
theorem even_add_oddPartCount {n : ℕ} (P : Composition n) : Even (n + oddPartCount P) := by
  have := mod_two_eq_oddPartCount_mod_two P; rw [Nat.even_iff]; omega

/-- The half-dimension $k = (n - \nu) / 2$ of coadjoint orbits attached to `P : Composition n`. -/
def orbitHalfDim {n : ℕ} (P : Composition n) : ℕ := (n - oddPartCount P) / 2

/-- Unfolding lemma for `orbitHalfDim`. -/
theorem orbitHalfDim_def {n : ℕ} (P : Composition n) :
    orbitHalfDim P = (n - oddPartCount P) / 2 := by rfl

/-- Twice `orbitHalfDim P` equals the orbit dimension `n - oddPartCount P`. -/
@[simp, grind =] theorem two_mul_orbitHalfDim {n : ℕ} (P : Composition n) :
    2 * orbitHalfDim P = n - oddPartCount P := by
  have := Nat.even_iff.mp (even_sub_oddPartCount P); rw [orbitHalfDim]; omega

/-- The number of even blocks of `P` is at most `orbitHalfDim P`. -/
theorem evenPartCount_le_orbitHalfDim {n : ℕ} (P : Composition n) :
    evenPartCount P ≤ orbitHalfDim P := by
  have := two_mul_evenPartCount_add_oddPartCount_le P
  have := two_mul_orbitHalfDim P; have := oddPartCount_le P; omega

/-- `orbitHalfDim P` never exceeds `n / 2`. -/
theorem orbitHalfDim_le_div_two {n : ℕ} (P : Composition n) : orbitHalfDim P ≤ n / 2 :=
  Nat.div_le_div_right (Nat.sub_le _ _)

/-- `orbitHalfDim P = k` holds if and only if `2 * k ≤ n` and `oddPartCount P = n - 2 * k`. -/
theorem orbitHalfDim_eq_iff {n k : ℕ} (P : Composition n) :
    orbitHalfDim P = k ↔ 2 * k ≤ n ∧ oddPartCount P = n - 2 * k := by
  have := two_mul_orbitHalfDim P; have := oddPartCount_le P; omega

/-- The all-ones composition has zero even blocks. -/
@[simp] theorem evenPartCount_ones (n : ℕ) : evenPartCount (Composition.ones n) = 0 := by
  simp [evenPartCount]

/-- The all-ones composition of `n` has `n` odd blocks. -/
@[simp] theorem oddPartCount_ones (n : ℕ) : oddPartCount (Composition.ones n) = n := by
  simpa using evenPartCount_add_oddPartCount (Composition.ones n)

/-- The all-ones composition has `orbitHalfDim` equal to `0`. -/
@[simp] theorem orbitHalfDim_ones (n : ℕ) : orbitHalfDim (Composition.ones n) = 0 := by
  simp [orbitHalfDim]

/-- Even block count of `append` is the sum of even block counts. -/
@[simp] theorem evenPartCount_append {m n : ℕ} (P₁ : Composition m) (P₂ : Composition n) :
    evenPartCount (P₁.append P₂) = evenPartCount P₁ + evenPartCount P₂ := by
  simp [evenPartCount, List.countP_append]

/-- Odd block count of `append` is the sum of odd block counts. -/
@[simp] theorem oddPartCount_append {m n : ℕ} (P₁ : Composition m) (P₂ : Composition n) :
    oddPartCount (P₁.append P₂) = oddPartCount P₁ + oddPartCount P₂ := by
  simp [oddPartCount, List.countP_append]

/-- Reversing a composition preserves `evenPartCount`. -/
@[simp] theorem evenPartCount_reverse {n : ℕ} (P : Composition n) :
    evenPartCount P.reverse = evenPartCount P := by simp [evenPartCount]

/-- Reversing a composition preserves `oddPartCount`. -/
@[simp] theorem oddPartCount_reverse {n : ℕ} (P : Composition n) :
    oddPartCount P.reverse = oddPartCount P := by simp [oddPartCount]

private theorem card_internalBoundaries_add_one {n : ℕ} (hn : 1 ≤ n) (P : Composition n) :
    (compositionAsSetEquiv n (compositionEquiv n P)).card + 1 = P.length := by
  let s := compositionAsSetEquiv n (compositionEquiv n P)
  let emb : Fin (n - 1) ↪ Fin (n + 1) :=
    ⟨fun j ↦ ⟨(j : ℕ) + 1, by omega⟩, fun a b h ↦ Fin.ext (by
      have h' : (a : ℕ) + 1 = (b : ℕ) + 1 := Fin.mk.inj h; omega)⟩
  have hbd : P.boundaries = insert 0 (insert (Fin.last n) (s.map emb)) := by
    have heq := (compositionAsSetEquiv n).left_inv (compositionEquiv n P)
    rw [show P.boundaries = ((compositionAsSetEquiv n).symm s).boundaries from
      congrArg CompositionAsSet.boundaries heq.symm]
    ext x
    simp only [compositionAsSetEquiv, Equiv.coe_fn_symm_mk, Set.toFinset_ofPred,
      Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_map,
      Fin.ext_iff, Fin.val_zero, Fin.val_last]
    dsimp only [emb]
    exact ⟨fun | Or.inl h => Or.inl h | Or.inr (Or.inl h) => Or.inr (Or.inl h)
               | Or.inr (Or.inr ⟨j, hj, hxj⟩) => Or.inr (Or.inr ⟨j, hj, hxj.symm⟩),
           fun | Or.inl h => Or.inl h | Or.inr (Or.inl h) => Or.inr (Or.inl h)
               | Or.inr (Or.inr ⟨j, hj, hxj⟩) => Or.inr (Or.inr ⟨j, hj, hxj.symm⟩)⟩
  have h0 : (0 : Fin (n + 1)) ∉ insert (Fin.last n) (s.map emb) := by
    simp only [Finset.mem_insert, Finset.mem_map, Fin.ext_iff, Fin.val_zero, Fin.val_last]
    rintro (h | ⟨j, _, hj⟩)
    · omega
    · change (j : ℕ) + 1 = 0 at hj; omega
  have hlast : Fin.last n ∉ s.map emb := by
    simp only [Finset.mem_map, Fin.ext_iff, Fin.val_last]
    rintro ⟨j, _, hj⟩
    change (j : ℕ) + 1 = n at hj
    have hjlt : (j : ℕ) < n - 1 := j.isLt; omega
  have hcard := congrArg Finset.card hbd
  rw [P.card_boundaries_eq_succ_length, Finset.card_insert_of_notMem h0,
    Finset.card_insert_of_notMem hlast, Finset.card_map] at hcard
  change s.card + 1 = P.length; omega

private theorem card_composition_length_eq {m L : ℕ} (hm : 1 ≤ m) (hL : 1 ≤ L) :
    (Finset.univ.filter (fun Q : Composition m ↦ Q.length = L)).card =
      Nat.choose (m - 1) (L - 1) := by
  let e : Composition m ≃ Finset (Fin (m - 1)) :=
    (compositionEquiv m).trans (compositionAsSetEquiv m)
  have hbij : (Finset.univ.filter (fun Q : Composition m ↦ Q.length = L)).card =
      ((Finset.univ : Finset (Fin (m - 1))).powersetCard (L - 1)).card := by
    refine Finset.card_bij (fun Q _ ↦ e Q) ?_ (fun _ _ _ _ h ↦ e.injective h) ?_
    · intro Q hQ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hQ
      rw [Finset.mem_powersetCard]
      have hcard := card_internalBoundaries_add_one hm Q
      change _ ∧ (compositionAsSetEquiv m (compositionEquiv m Q)).card = L - 1
      exact ⟨Finset.subset_univ _, by omega⟩
    · intro s hs
      rw [Finset.mem_powersetCard] at hs
      refine ⟨e.symm s, ?_, e.apply_symm_apply s⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hcard := card_internalBoundaries_add_one hm (e.symm s)
      have hs' : compositionAsSetEquiv m (compositionEquiv m (e.symm s)) = s :=
        e.apply_symm_apply s
      rw [hs'] at hcard; omega
  rw [hbij, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

private theorem list_two_mul_map_half_succ_sum :
    ∀ l : List ℕ,
      2 * (l.map (fun b ↦ (b + 1) / 2)).sum = l.sum + l.countP (fun b ↦ decide (Odd b))
  | [] => rfl
  | b :: bs => by
    have ih := list_two_mul_map_half_succ_sum bs
    rcases Nat.even_or_odd b with hb | hb
    · have hb0 := Nat.even_iff.mp hb
      simp only [List.map_cons, List.sum_cons, List.countP_cons, Nat.not_odd_iff_even.mpr hb,
        decide_false, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]; omega
    · have hb1 := Nat.odd_iff.mp hb
      simp only [List.map_cons, List.sum_cons, List.countP_cons, hb, decide_true, ↓reduceIte]; omega

/-- If `n + ν` is not even, no composition of `n` has `ν` odd parts. -/
theorem filter_evenPartCount_oddPartCount_eq_empty_of_not_even {n μ ν : ℕ}
    (h : ¬ Even (n + ν)) :
    Finset.univ.filter (fun P : Composition n ↦ evenPartCount P = μ ∧ oddPartCount P = ν) = ∅ := by
  rw [Finset.filter_eq_empty_iff]; intro P _ hP; exact h (hP.2 ▸ even_add_oddPartCount P)

/-- If `n + ν` is not even, the number of compositions of `n` with `μ` even and `ν` odd parts is
zero. -/
theorem card_composition_even_odd_of_not_even {n μ ν : ℕ} (h : ¬ Even (n + ν)) :
    (Finset.univ.filter
      (fun P : Composition n ↦ evenPartCount P = μ ∧ oddPartCount P = ν)).card = 0 := by
  rw [filter_evenPartCount_oddPartCount_eq_empty_of_not_even h, Finset.card_empty]

/-- If `n < 2 * μ + ν`, no composition of `n` has `μ` even and `ν` odd parts. -/
theorem filter_evenPartCount_oddPartCount_eq_empty_of_lt {n μ ν : ℕ} (h : n < 2 * μ + ν) :
    Finset.univ.filter (fun P : Composition n ↦ evenPartCount P = μ ∧ oddPartCount P = ν) = ∅ := by
  rw [Finset.filter_eq_empty_iff]
  intro P _ hP; have := two_mul_evenPartCount_add_oddPartCount_le P; omega

/-- For `1 ≤ n`, no composition of `n` has zero even parts and zero odd parts. -/
theorem card_composition_even_odd_zero_zero {n : ℕ} (hn : 1 ≤ n) :
    (Finset.univ.filter
      (fun P : Composition n ↦ evenPartCount P = 0 ∧ oddPartCount P = 0)).card = 0 := by
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro P _ hP; have := evenPartCount_add_oddPartCount P; have := P.length_pos_of_pos hn; omega

/-- The number of ordered partitions of `n` into `μ` even and `ν` odd positive parts (for
`1 ≤ μ + ν`, `2 * μ + ν ≤ n`, and `Even (n + ν)`) equals
`(μ + ν).choose μ * ((n + ν) / 2 - 1).choose (μ + ν - 1)`. -/
theorem card_composition_even_odd {n μ ν : ℕ} (hμν : 1 ≤ μ + ν) (hle : 2 * μ + ν ≤ n)
    (heven : Even (n + ν)) :
    (Finset.univ.filter
      (fun P : Composition n ↦ evenPartCount P = μ ∧ oddPartCount P = ν)).card =
      Nat.choose (μ + ν) μ * Nat.choose ((n + ν) / 2 - 1) (μ + ν - 1) := by
  let L := μ + ν; let m := (n + ν) / 2
  have hm_pos : 1 ≤ m := by omega
  have h2m : 2 * m = n + ν := by have := Nat.even_iff.mp heven; omega
  let target : Finset (Finset (Fin L) × Composition m) :=
    ((Finset.univ : Finset (Fin L)).powersetCard μ) ×ˢ
      (Finset.univ.filter (fun Q : Composition m ↦ Q.length = L))
  have htarget_card : target.card = Nat.choose L μ * Nat.choose (m - 1) (L - 1) := by
    rw [Finset.card_product, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
      card_composition_length_eq hm_pos hμν]
  rw [← htarget_card]
  refine Finset.card_bij
    (fun P hP ↦
      have hP' : evenPartCount P = μ ∧ oddPartCount P = ν := (Finset.mem_filter.mp hP).2
      have hlen : P.blocks.length = L := by
        change P.length = L; rw [← evenPartCount_add_oddPartCount P, hP'.1, hP'.2]
      (Finset.univ.filter (fun i : Fin L ↦ Even (P.blocks[i.1]'(by omega))),
        { blocks := P.blocks.map (fun b ↦ (b + 1) / 2)
          blocks_pos := fun hx ↦ by
            rcases List.mem_map.mp hx with ⟨b, hb, rfl⟩; have := P.blocks_pos hb; omega
          blocks_sum := by
            have hsum := list_two_mul_map_half_succ_sum P.blocks; rw [P.blocks_sum] at hsum
            have hod : P.blocks.countP (fun b ↦ decide (Odd b)) = ν := hP'.2; omega }))
    ?_ ?_ ?_
  · intro P hP
    have hP' : evenPartCount P = μ ∧ oddPartCount P = ν := (Finset.mem_filter.mp hP).2
    have hlen : P.blocks.length = L := by
      change P.length = L; rw [← evenPartCount_add_oddPartCount P, hP'.1, hP'.2]
    refine Finset.mem_product.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [Composition.length, hlen]⟩⟩
    have hofFn : P.blocks = List.ofFn (fun i : Fin L ↦ P.blocks[i.1]'(by omega)) :=
      List.ext_getElem (by simp [hlen]) (fun _ _ _ ↦ by simp)
    have hc : P.blocks.countP (fun b ↦ decide (Even b)) =
        (Finset.univ.filter (fun i : Fin L ↦ Even (P.blocks[i.1]'(by omega)))).card := by
      conv_lhs => rw [hofFn]
      rw [List.countP_ofFn]; simp only [decide_eq_true_eq]
    exact hc.symm.trans hP'.1
  · intro P₁ hP₁ P₂ hP₂ heq
    have hP₁' := (Finset.mem_filter.mp hP₁).2; have hP₂' := (Finset.mem_filter.mp hP₂).2
    have hlen₁ : P₁.blocks.length = L := by
      change P₁.length = L; rw [← evenPartCount_add_oddPartCount P₁, hP₁'.1, hP₁'.2]
    have hlen₂ : P₂.blocks.length = L := by
      change P₂.length = L; rw [← evenPartCount_add_oddPartCount P₂, hP₂'.1, hP₂'.2]
    have hS := congrArg Prod.fst heq
    have hQ : P₁.blocks.map (fun b ↦ (b + 1) / 2) = P₂.blocks.map (fun b ↦ (b + 1) / 2) :=
      congrArg (fun x ↦ x.2.blocks) heq
    ext1
    refine List.ext_getElem (hlen₁.trans hlen₂.symm) fun i hi₁ hi₂ ↦ ?_
    have hmem_iff : Even (P₁.blocks[i]) ↔ Even (P₂.blocks[i]) := by
      simpa using Finset.ext_iff.mp hS ⟨i, hlen₁ ▸ hi₁⟩
    have hmap_i : (P₁.blocks[i] + 1) / 2 = (P₂.blocks[i] + 1) / 2 := by
      simpa [hi₁, hi₂] using congrArg (fun l ↦ l[i]?) hQ
    rcases Nat.even_or_odd (P₁.blocks[i]) with he₁ | ho₁
    · have := Nat.even_iff.mp he₁; have := Nat.even_iff.mp (hmem_iff.mp he₁); omega
    · have ho₂ : Odd (P₂.blocks[i]) := by
        rw [← Nat.not_even_iff_odd] at ho₁ ⊢; exact fun he₂ ↦ ho₁ (hmem_iff.mpr he₂)
      have := Nat.odd_iff.mp ho₁; have := Nat.odd_iff.mp ho₂; omega
  · rintro ⟨S, Q⟩ hSQ
    rw [Finset.mem_product, Finset.mem_powersetCard, Finset.mem_filter] at hSQ
    dsimp only at hSQ
    rcases hSQ with ⟨⟨hS_sub, hS_card⟩, _, hQ_len⟩
    have hQ_blen : Q.blocks.length = L := hQ_len
    let blk : Fin L → ℕ := fun i ↦
      let q := Q.blocks[i.1]'(by omega)
      if i ∈ S then 2 * q else 2 * q - 1
    have hblk_pos : ∀ x ∈ List.ofFn blk, 0 < x := by
      intro x hx; rw [List.mem_ofFn] at hx; rcases hx with ⟨i, rfl⟩
      have hq : 1 ≤ Q.blocks[i.1]'(by omega) := Q.one_le_blocks' (by omega)
      dsimp [blk]; split_ifs <;> omega
    have hblk_sum : (List.ofFn blk).sum = n := by
      have hsum_Q : ∑ i : Fin L, Q.blocks[i.1]'(by omega) = m := by
        have hofFn : Q.blocks = List.ofFn (fun i : Fin L ↦ Q.blocks[i.1]'(by omega)) :=
          List.ext_getElem (by simp [hQ_blen]) (fun _ _ _ ↦ by simp)
        have hs := Q.blocks_sum; rw [hofFn, List.sum_ofFn] at hs; exact hs
      have hsum2 : (∑ i : Fin L, blk i) + ∑ i : Fin L, (if i ∈ S then 0 else 1) =
          2 * ∑ i : Fin L, Q.blocks[i.1]'(by omega) := by
        rw [← Finset.sum_add_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hq : 1 ≤ Q.blocks[i.1]'(by omega) := Q.one_le_blocks' (by omega)
        dsimp [blk]; split_ifs <;> omega
      have hsdiff : (∑ i : Fin L, if i ∈ S then (0 : ℕ) else 1) = ν := by
        have h1 : (∑ i : Fin L, if i ∈ S then (0 : ℕ) else 1) +
            (∑ i : Fin L, if i ∈ S then (1 : ℕ) else 0) = ∑ _ : Fin L, 1 := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          split_ifs <;> rfl
        simp only [Finset.sum_ite_mem, Finset.univ_inter, hS_card, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at h1
        omega
      rw [List.sum_ofFn]; rw [hsum_Q, hsdiff] at hsum2; omega
    let P : Composition n := ⟨List.ofFn blk, fun hx ↦ hblk_pos _ hx, hblk_sum⟩
    have hS_eq : Finset.univ.filter (fun i : Fin L ↦ Even (blk i)) = S := by
      ext i
      have hq : 1 ≤ Q.blocks[i.1]'(by omega) := Q.one_le_blocks' (by omega)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, blk]
      by_cases hi : i ∈ S
      · simp [hi]
      · have hodd : Odd (2 * Q.blocks[i.1]'(by omega) - 1) := by rw [Nat.odd_iff]; omega
        simp only [hi, ↓reduceIte, iff_false]; exact Nat.not_even_iff_odd.mpr hodd
    have hP_even : evenPartCount P = μ := by
      change (List.ofFn blk).countP (fun b ↦ decide (Even b)) = μ
      rw [List.countP_ofFn]
      simpa [decide_eq_true_eq, hS_eq] using hS_card
    have hP_odd : oddPartCount P = ν := by
      have hlen_P : P.length = L := by simp [P, Composition.length]
      have := evenPartCount_add_oddPartCount P; omega
    refine ⟨P, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hP_even, hP_odd⟩, ?_⟩
    ext1
    · simpa [P] using hS_eq
    · ext1
      refine List.ext_getElem (by simp [P, hQ_blen]) fun i hi₁ hi₂ ↦ ?_
      have hq : 1 ≤ Q.blocks[i]'hi₂ := Q.one_le_blocks' hi₂
      simp only [P, List.getElem_map, List.getElem_ofFn, blk]; split_ifs <;> omega

/-- Under the hypotheses of `card_composition_even_odd`, at least one composition of `n` has `μ`
even blocks and `ν` odd blocks (and `(n + ν) / 2 ≥ 1`, `(n + ν) / 2 - 1 ≥ μ + ν - 1`). -/
theorem card_composition_even_odd_pos {n μ ν : ℕ} (hμν : 1 ≤ μ + ν) (hle : 2 * μ + ν ≤ n)
    (heven : Even (n + ν)) :
    0 < (Finset.univ.filter
      (fun P : Composition n ↦ evenPartCount P = μ ∧ oddPartCount P = ν)).card := by
  rw [card_composition_even_odd hμν hle heven]
  exact Nat.mul_pos (Nat.choose_pos (by omega)) (Nat.choose_pos (by omega))

/-! ### Refinement Partial Order, Block Subdivision, and Intervals -/

/-- An ordered partition `P₁` precedes (`≼`) `P₂` if every boundary of `P₁` is a boundary of
`P₂`. -/
def CompositionRefines {n : ℕ} (P₁ P₂ : Composition n) : Prop :=
  (compositionEquiv n P₁).boundaries ⊆ (compositionEquiv n P₂).boundaries

/-- Unfolding lemma for `CompositionRefines`. -/
theorem compositionRefines_def {n : ℕ} (P₁ P₂ : Composition n) :
    CompositionRefines P₁ P₂ =
      ((compositionEquiv n P₁).boundaries ⊆ (compositionEquiv n P₂).boundaries) := by rfl

/-- `CompositionRefines P₁ P₂` is equivalent to `P₁.boundaries ⊆ P₂.boundaries`. -/
@[simp, grind =]
theorem compositionRefines_iff_boundaries_subset {n : ℕ} {P₁ P₂ : Composition n} :
    CompositionRefines P₁ P₂ ↔ P₁.boundaries ⊆ P₂.boundaries := by rfl

/-- Decidability of `CompositionRefines`. -/
instance instDecidableRelCompositionRefines (n : ℕ) : DecidableRel (@CompositionRefines n) :=
  fun P₁ P₂ ↦ decidable_of_iff (P₁.boundaries ⊆ P₂.boundaries)
    compositionRefines_iff_boundaries_subset.symm

/-- Reflexivity of `CompositionRefines`. -/
@[refl] theorem compositionRefines_refl {n : ℕ} (P : Composition n) : CompositionRefines P P :=
  Finset.Subset.refl _

/-- Antisymmetry of `CompositionRefines`. -/
theorem compositionRefines_antisymm {n : ℕ} {P₁ P₂ : Composition n}
    (h₁ : CompositionRefines P₁ P₂) (h₂ : CompositionRefines P₂ P₁) : P₁ = P₂ :=
  (compositionEquiv n).injective (CompositionAsSet.ext (Finset.Subset.antisymm h₁ h₂))

/-- Transitivity of `CompositionRefines`. -/
@[trans] theorem compositionRefines_trans {n : ℕ} {P₁ P₂ P₃ : Composition n}
    (h₁ : CompositionRefines P₁ P₂) (h₂ : CompositionRefines P₂ P₃) :
    CompositionRefines P₁ P₃ := Finset.Subset.trans h₁ h₂

/-- If `CompositionRefines P₁ P₂`, then `P₁.length ≤ P₂.length`. -/
theorem length_le_of_compositionRefines {n : ℕ} {P₁ P₂ : Composition n}
    (h : CompositionRefines P₁ P₂) : P₁.length ≤ P₂.length := by
  have hcard := Finset.card_le_card (compositionRefines_iff_boundaries_subset.mp h)
  rw [P₁.card_boundaries_eq_succ_length, P₂.card_boundaries_eq_succ_length] at hcard; omega

/-- Internal divider count of `P : Composition n` in `Fin (n - 1)`. -/
def dividerCount {n : ℕ} (P : Composition n) : ℕ :=
  (compositionAsSetEquiv n (compositionEquiv n P)).card

/-- Unfolding lemma for `dividerCount`. -/
theorem dividerCount_def {n : ℕ} (P : Composition n) :
    dividerCount P = (compositionAsSetEquiv n (compositionEquiv n P)).card := by rfl

/-- For `1 ≤ n`, a partition `P` with `m` blocks has `m - 1` dividers. -/
@[simp, grind =]
theorem dividerCount_eq_length_sub_one {n : ℕ} (hn : 1 ≤ n) (P : Composition n) :
    dividerCount P = P.length - 1 := by
  have := card_internalBoundaries_add_one hn P; rw [dividerCount]; omega

/-- `Composition.single n hn` is the minimum element under `CompositionRefines`. -/
theorem single_compositionRefines {n : ℕ} (hn : 0 < n) (P : Composition n) :
    CompositionRefines (Composition.single n hn) P := by
  rw [compositionRefines_iff_boundaries_subset]
  intro x hx
  simp only [Composition.boundaries, Finset.mem_map, Finset.mem_univ, true_and] at hx
  rcases hx with ⟨⟨i, hi⟩, rfl⟩
  have hi2 : i < 2 := by simpa using hi
  rcases i with _ | _ | i
  · change (Composition.single n hn).boundary 0 ∈ P.boundaries
    rw [(Composition.single n hn).boundary_zero]; exact P.toCompositionAsSet.zero_mem
  · change (Composition.single n hn).boundary (Fin.last (Composition.single n hn).length) ∈
      P.boundaries
    rw [(Composition.single n hn).boundary_last]; exact P.toCompositionAsSet.getLast_mem
  · omega

/-- `Composition.ones n` is the maximum element under `CompositionRefines`. -/
theorem compositionRefines_ones {n : ℕ} (P : Composition n) :
    CompositionRefines P (Composition.ones n) := by
  rw [compositionRefines_iff_boundaries_subset]; intro ⟨x, hx⟩ _
  simp only [Composition.boundaries, Finset.mem_map, Finset.mem_univ, true_and]
  refine ⟨⟨x, by simpa using hx⟩, ?_⟩
  ext; simp [Composition.boundary, Nat.min_eq_left (Nat.le_of_lt_succ hx)]

private theorem mem_boundaries_iff_exists_take_sum {n : ℕ} (P : Composition n) (x : Fin (n + 1)) :
    x ∈ P.boundaries ↔ ∃ k ≤ P.length, (P.blocks.take k).sum = x.1 := by
  simp only [Composition.boundaries, Finset.mem_map, Finset.mem_univ, true_and, Fin.ext_iff,
    Composition.boundary, Composition.sizeUpTo]
  exact ⟨fun ⟨⟨k, hk⟩, hkx⟩ ↦ ⟨k, Nat.le_of_lt_succ hk, hkx⟩,
    fun ⟨k, hk, hkx⟩ ↦ ⟨⟨k, Nat.lt_succ_of_le hk⟩, hkx⟩⟩

private theorem list_sum_take_pos_strictMono {l : List ℕ} (hpos : ∀ x ∈ l, 0 < x)
    {i j : ℕ} (hij : i < j) (hj : j ≤ l.length) : (l.take i).sum < (l.take j).sum := by
  have hi : i < l.length := Nat.lt_of_lt_of_le hij hj
  have h1 : (l.take i).sum < (l.take (i + 1)).sum := by
    rw [List.sum_take_succ _ _ hi]; have := hpos l[i] (List.getElem_mem hi); omega
  exact Nat.lt_of_lt_of_le h1 (List.monotone_sum_take l (Nat.succ_le_of_lt hij))

private theorem exists_sublists_of_prefix_sums :
    ∀ (b₁ b₂ : List ℕ), (∀ x ∈ b₂, 0 < x) → b₁.sum = b₂.sum →
      (∀ k ≤ b₁.length, ∃ m ≤ b₂.length, (b₁.take k).sum = (b₂.take m).sum) →
      ∃ L : List (List ℕ), L.map List.sum = b₁ ∧ L.flatten = b₂
  | [], b₂, hpos₂, hsum, _ => by
    rcases b₂ with _ | ⟨y, ys⟩
    · exact ⟨[], rfl, rfl⟩
    · have := hpos₂ y List.mem_cons_self; simp only [List.sum_nil, List.sum_cons] at hsum; omega
  | a :: bs, b₂, hpos₂, hsum, hpref => by
    obtain ⟨m, hm_le, hm_sum⟩ := hpref 1 (by simp)
    simp only [List.take_succ_cons, List.take_zero, List.sum_cons, List.sum_nil,
      Nat.add_zero] at hm_sum
    let u := b₂.take m; let v := b₂.drop m
    have huv : u ++ v = b₂ := List.take_append_drop m b₂
    have hv_pos : ∀ x ∈ v, 0 < x := fun x hx ↦ hpos₂ x (List.mem_of_mem_drop hx)
    have hv_sum : bs.sum = v.sum := by
      have h1 : (u ++ v).sum = b₂.sum := congrArg List.sum huv
      rw [List.sum_append] at h1; simp only [List.sum_cons] at hsum
      have hu_sum : u.sum = a := hm_sum.symm; omega
    have hv_pref : ∀ k ≤ bs.length, ∃ m' ≤ v.length, (bs.take k).sum = (v.take m').sum := by
      intro k hk
      obtain ⟨M, hM_le, hM_sum⟩ := hpref (k + 1) (by simp [hk])
      simp only [List.take_succ_cons, List.sum_cons] at hM_sum
      have hmM : m ≤ M := by
        by_contra hlt; push Not at hlt
        have := list_sum_take_pos_strictMono hpos₂ hlt hm_le; omega
      refine ⟨M - m, by simp [v]; omega, ?_⟩
      have hsplit : b₂.take M = u ++ v.take (M - m) := by
        conv_lhs => rw [show M = m + (M - m) by omega]
        rw [List.take_add]
      have hsum_M : (b₂.take M).sum = u.sum + (v.take (M - m)).sum := by
        rw [hsplit, List.sum_append]
      have hu_sum : u.sum = a := hm_sum.symm; omega
    obtain ⟨L', hL'_sum, hL'_flat⟩ := exists_sublists_of_prefix_sums bs v hv_pos hv_sum hv_pref
    exact ⟨u :: L', by simp [hL'_sum, u, hm_sum.symm], by simp [hL'_flat, huv]⟩

/-- Block-subdivision characterization of `CompositionRefines`: `P₁` precedes `P₂` if and only if
`P₂.blocks` is the flattening of sublists summing respectively to the blocks of `P₁`. -/
theorem compositionRefines_iff_exists_blocks_subdivision {n : ℕ} {P₁ P₂ : Composition n} :
    CompositionRefines P₁ P₂ ↔
      ∃ L : List (List ℕ), L.map List.sum = P₁.blocks ∧ L.flatten = P₂.blocks := by
  constructor
  · intro h
    refine exists_sublists_of_prefix_sums P₁.blocks P₂.blocks (fun _ hx ↦ P₂.blocks_pos hx)
      (P₁.blocks_sum.trans P₂.blocks_sum.symm) fun k hk ↦ ?_
    let x : Fin (n + 1) := ⟨(P₁.blocks.take k).sum, Nat.lt_succ_of_le (P₁.sizeUpTo_le k)⟩
    have hx₁ : x ∈ P₁.boundaries := (mem_boundaries_iff_exists_take_sum P₁ x).mpr ⟨k, hk, rfl⟩
    obtain ⟨m, hm, hsum⟩ := (mem_boundaries_iff_exists_take_sum P₂ x).mp
      (compositionRefines_iff_boundaries_subset.mp h hx₁)
    exact ⟨m, hm, hsum.symm⟩
  · rintro ⟨L, hsum, hflat⟩
    rw [compositionRefines_iff_boundaries_subset]; intro x hx
    obtain ⟨k, hk, hkx⟩ := (mem_boundaries_iff_exists_take_sum P₁ x).mp hx
    let m := (L.take k).flatten.length
    have hsplit : P₂.blocks = (L.take k).flatten ++ (L.drop k).flatten := by
      rw [← hflat, ← List.flatten_append, List.take_append_drop]
    have hm_le : m ≤ P₂.length := by
      change m ≤ P₂.blocks.length; rw [hsplit, List.length_append]; exact Nat.le_add_right _ _
    refine (mem_boundaries_iff_exists_take_sum P₂ x).mpr ⟨m, hm_le, ?_⟩
    rw [hsplit, List.take_left, List.sum_flatten, List.map_take, hsum, hkx]

/-- Typed block-subdivision characterization of `CompositionRefines`: `P₁` precedes `P₂` if and
only if each block `P₁.blocksFun i` admits a `Composition` whose blocks concatenate to
`P₂.blocks`. -/
theorem compositionRefines_iff_exists_subCompositions {n : ℕ} {P₁ P₂ : Composition n} :
    CompositionRefines P₁ P₂ ↔
      ∃ sub : (i : Fin P₁.length) → Composition (P₁.blocksFun i),
        P₂.blocks = (List.ofFn fun i ↦ (sub i).blocks).flatten := by
  rw [compositionRefines_iff_exists_blocks_subdivision]
  constructor
  · rintro ⟨L, hsum, hflat⟩
    have hlen : L.length = P₁.length := by
      simpa [Composition.length] using congrArg List.length hsum
    let sub : (i : Fin P₁.length) → Composition (P₁.blocksFun i) := fun i ↦
      have hiL : i.1 < L.length := by have := i.2; omega
      { blocks := L[i.1]'hiL
        blocks_pos := fun hx ↦ P₂.blocks_pos (by
          rw [← hflat, List.mem_flatten]; exact ⟨L[i.1]'hiL, List.getElem_mem _, hx⟩)
        blocks_sum := by
          have hiP : i.1 < P₁.blocks.length := i.2
          change (L[i.1]'hiL).sum = P₁.blocks[i.1]'hiP
          simpa [hiL, hiP] using congrArg (fun l ↦ l[i.1]?) hsum }
    have hofFn : (List.ofFn fun i ↦ (sub i).blocks) = L :=
      List.ext_getElem (by simp [hlen]) (fun _ _ _ ↦ by simp [sub])
    exact ⟨sub, by rw [hofFn, hflat]⟩
  · rintro ⟨sub, hflat⟩
    refine ⟨List.ofFn fun i ↦ (sub i).blocks, ?_, hflat.symm⟩
    rw [List.map_ofFn, show (List.sum ∘ fun i ↦ (sub i).blocks) = P₁.blocksFun from
      funext fun i ↦ (sub i).blocks_sum, P₁.ofFn_blocksFun]

private theorem list_countP_odd_map_sum_le_flatten :
    ∀ L : List (List ℕ),
      (L.map List.sum).countP (fun x ↦ decide (Odd x)) ≤
        L.flatten.countP (fun x ↦ decide (Odd x))
  | [] => Nat.le_refl 0
  | l :: ls => by
    have ih := list_countP_odd_map_sum_le_flatten ls
    simp only [List.map_cons, List.countP_cons, List.flatten_cons, List.countP_append]
    by_cases ho : Odd l.sum
    · have := list_sum_mod_two_eq_countP_odd_mod_two l; have := Nat.odd_iff.mp ho
      simp only [ho, decide_true, ↓reduceIte]; omega
    · simp only [ho, decide_false, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]; omega

/-- Refining an ordered partition can only increase or preserve the number of odd blocks. -/
theorem oddPartCount_mono {n : ℕ} {P₁ P₂ : Composition n} (h : CompositionRefines P₁ P₂) :
    oddPartCount P₁ ≤ oddPartCount P₂ := by
  obtain ⟨L, hsum, hflat⟩ := compositionRefines_iff_exists_blocks_subdivision.mp h
  rw [oddPartCount, oddPartCount, ← hsum, ← hflat]; exact list_countP_odd_map_sum_le_flatten L

/-- Refining an ordered partition decreases or preserves `orbitHalfDim`. -/
theorem orbitHalfDim_anti {n : ℕ} {P₁ P₂ : Composition n} (h : CompositionRefines P₁ P₂) :
    orbitHalfDim P₂ ≤ orbitHalfDim P₁ :=
  Nat.div_le_div_right (Nat.sub_le_sub_left (oddPartCount_mono h) n)

/-- Concrete witness on `Composition 4` showing that `evenPartCount` is not monotone with respect
to `CompositionRefines`: `[2, 2]` precedes `[2, 1, 1]`, while `evenPartCount` drops from `2` to
`1`. -/
theorem exists_compositionRefines_evenPartCount_gt :
    ∃ P₁ P₂ : Composition 4, CompositionRefines P₁ P₂ ∧ evenPartCount P₂ < evenPartCount P₁ :=
  ⟨⟨[2, 2], by decide, by decide⟩, ⟨[2, 1, 1], by decide, by decide⟩,
    compositionRefines_iff_exists_blocks_subdivision.mpr ⟨[[2], [1, 1]], rfl, rfl⟩, by decide⟩

/-- Closed interval `[P₁, P₂]` in `Composition n` under `CompositionRefines`. -/
def compositionInterval {n : ℕ} (P₁ P₂ : Composition n) : Finset (Composition n) :=
  Finset.univ.filter (fun P ↦ CompositionRefines P₁ P ∧ CompositionRefines P P₂)

/-- Unfolding lemma for `compositionInterval`. -/
theorem compositionInterval_def {n : ℕ} (P₁ P₂ : Composition n) :
    compositionInterval P₁ P₂ =
      Finset.univ.filter (fun P ↦ CompositionRefines P₁ P ∧ CompositionRefines P P₂) := by rfl

/-- Membership characterization for `compositionInterval`. -/
@[simp, grind =]
theorem mem_compositionInterval_iff {n : ℕ} {P₁ P₂ P : Composition n} :
    P ∈ compositionInterval P₁ P₂ ↔ CompositionRefines P₁ P ∧ CompositionRefines P P₂ := by
  simp [compositionInterval]

/-- If `P₁` precedes `P₂`, `(compositionInterval P₁ P₂).card = 2 ^ (P₂.length - P₁.length)`. -/
theorem card_compositionInterval {n : ℕ} {P₁ P₂ : Composition n} (h : CompositionRefines P₁ P₂) :
    (compositionInterval P₁ P₂).card = 2 ^ (P₂.length - P₁.length) := by
  have hsub : P₁.boundaries ⊆ P₂.boundaries := compositionRefines_iff_boundaries_subset.mp h
  have hsdiff_card : (P₂.boundaries \ P₁.boundaries).card = P₂.length - P₁.length := by
    rw [Finset.card_sdiff_of_subset hsub, P₁.card_boundaries_eq_succ_length,
      P₂.card_boundaries_eq_succ_length]; omega
  rw [← hsdiff_card, ← Finset.card_powerset]
  refine Finset.card_bij (fun P _ ↦ P.boundaries \ P₁.boundaries) ?_ ?_ ?_
  · intro P hP; rw [mem_compositionInterval_iff] at hP
    exact Finset.mem_powerset.mpr
      (Finset.sdiff_subset_sdiff (compositionRefines_iff_boundaries_subset.mp hP.2)
        (Finset.Subset.refl _))
  · intro A hA B hB heq; rw [mem_compositionInterval_iff] at hA hB
    have hAB : A.boundaries = B.boundaries := by
      rw [← Finset.union_sdiff_of_subset (compositionRefines_iff_boundaries_subset.mp hA.1),
        ← Finset.union_sdiff_of_subset (compositionRefines_iff_boundaries_subset.mp hB.1), heq]
    exact (compositionEquiv n).injective (CompositionAsSet.ext hAB)
  · intro T hT; rw [Finset.mem_powerset] at hT
    let cSet : CompositionAsSet n :=
      { boundaries := P₁.boundaries ∪ T
        zero_mem := Finset.mem_union_left _ P₁.toCompositionAsSet.zero_mem
        getLast_mem := Finset.mem_union_left _ P₁.toCompositionAsSet.getLast_mem }
    let P : Composition n := (compositionEquiv n).symm cSet
    have hP_bd : P.boundaries = P₁.boundaries ∪ T := cSet.toComposition_boundaries
    have hdisj : Disjoint P₁.boundaries T := Disjoint.mono_right hT disjoint_sdiff_self_right
    refine ⟨P, ?_, by rw [hP_bd, Finset.union_sdiff_cancel_left hdisj]⟩
    rw [mem_compositionInterval_iff, compositionRefines_iff_boundaries_subset,
      compositionRefines_iff_boundaries_subset, hP_bd]
    exact ⟨Finset.subset_union_left, Finset.union_subset hsub (hT.trans Finset.sdiff_subset)⟩

/-- For `0 < n`, `compositionInterval (single n hn) (ones n) = Finset.univ`. -/
@[simp] theorem compositionInterval_single_ones {n : ℕ} (hn : 0 < n) :
    compositionInterval (Composition.single n hn) (Composition.ones n) = Finset.univ := by
  ext P; simp only [mem_compositionInterval_iff, Finset.mem_univ, iff_true]
  exact ⟨single_compositionRefines hn P, compositionRefines_ones P⟩

/-- For `0 < n`, the full interval `[single n hn, ones n]` has cardinality `2 ^ (n - 1)`. -/
theorem card_compositionInterval_single_ones {n : ℕ} (hn : 0 < n) :
    (compositionInterval (Composition.single n hn) (Composition.ones n)).card = 2 ^ (n - 1) := by
  rw [card_compositionInterval (single_compositionRefines hn (Composition.ones n))]; simp

/-- For any `P` in `[P₁, P₂]`, `oddPartCount P₁ ≤ oddPartCount P ≤ oddPartCount P₂`. -/
theorem oddPartCount_bounds_on_interval {n : ℕ} {P₁ P₂ P : Composition n}
    (hP : P ∈ compositionInterval P₁ P₂) :
    oddPartCount P₁ ≤ oddPartCount P ∧ oddPartCount P ≤ oddPartCount P₂ :=
  ⟨oddPartCount_mono (mem_compositionInterval_iff.mp hP).1,
    oddPartCount_mono (mem_compositionInterval_iff.mp hP).2⟩

/-- If `P₁` and `P₂` have the same odd block count, every `P ∈ [P₁, P₂]` has that odd count. -/
theorem oddPartCount_eq_on_interval {n : ℕ} {P₁ P₂ P : Composition n}
    (hodd : oddPartCount P₁ = oddPartCount P₂) (hP : P ∈ compositionInterval P₁ P₂) :
    oddPartCount P = oddPartCount P₁ := by
  have := oddPartCount_bounds_on_interval hP; omega

/-- If `oddPartCount P₁ = oddPartCount P₂`, then `orbitHalfDim` is constant across `[P₁, P₂]`. -/
theorem orbitHalfDim_eq_on_interval {n : ℕ} {P₁ P₂ P : Composition n}
    (hodd : oddPartCount P₁ = oddPartCount P₂) (hP : P ∈ compositionInterval P₁ P₂) :
    orbitHalfDim P = orbitHalfDim P₁ := by
  simp [orbitHalfDim, oddPartCount_eq_on_interval hodd hP]

/-! ### Partitions of Even and Odd Types and Their Enumeration -/

/-- `P : Composition n` has even type if every block equals `1`, or the first block `≠ 1` is
even. -/
def IsEvenType {n : ℕ} (P : Composition n) : Prop :=
  match P.blocks.find? (· != 1) with | none => True | some x => Even x

/-- `P : Composition n` has odd type if every block equals `1`, or the first block `≠ 1` is odd. -/
def IsOddType {n : ℕ} (P : Composition n) : Prop :=
  match P.blocks.find? (· != 1) with | none => True | some x => Odd x

/-- Unfolding lemma for `IsEvenType`. -/
theorem isEvenType_def {n : ℕ} (P : Composition n) :
    IsEvenType P = match P.blocks.find? (· != 1) with | none => True | some x => Even x := by rfl

/-- Unfolding lemma for `IsOddType`. -/
theorem isOddType_def {n : ℕ} (P : Composition n) :
    IsOddType P = match P.blocks.find? (· != 1) with | none => True | some x => Odd x := by rfl

/-- Decidability of `IsEvenType`. -/
instance instDecidablePredIsEvenType (n : ℕ) : DecidablePred (@IsEvenType n) :=
  fun P ↦ decidable_of_iff ((P.blocks.find? (· != 1)).all (fun x ↦ decide (Even x)) = true)
    (by rw [isEvenType_def]; cases P.blocks.find? (· != 1) <;> simp)

/-- Decidability of `IsOddType`. -/
instance instDecidablePredIsOddType (n : ℕ) : DecidablePred (@IsOddType n) :=
  fun P ↦ decidable_of_iff ((P.blocks.find? (· != 1)).all (fun x ↦ decide (Odd x)) = true)
    (by rw [isOddType_def]; cases P.blocks.find? (· != 1) <;> simp)

/-- Every ordered partition belongs to either the even type or the odd type. -/
theorem isEvenType_or_isOddType {n : ℕ} (P : Composition n) : IsEvenType P ∨ IsOddType P := by
  rw [isEvenType_def, isOddType_def]
  cases P.blocks.find? (· != 1) with
  | none => exact Or.inl trivial
  | some x => exact Nat.even_or_odd x

/-- `Composition.ones n` belongs to the even type. -/
@[simp] theorem isEvenType_ones (n : ℕ) : IsEvenType (Composition.ones n) := by
  have hnone : (Composition.ones n).blocks.find? (· != 1) = none := by
    rw [List.find?_eq_none]; intro x hx; simp [List.eq_of_mem_replicate hx]
  rw [isEvenType_def, hnone]; trivial

/-- `Composition.ones n` belongs to the odd type. -/
@[simp] theorem isOddType_ones (n : ℕ) : IsOddType (Composition.ones n) := by
  have hnone : (Composition.ones n).blocks.find? (· != 1) = none := by
    rw [List.find?_eq_none]; intro x hx; simp [List.eq_of_mem_replicate hx]
  rw [isOddType_def, hnone]; trivial

/-- `P` belongs to both even and odd types if and only if `P = Composition.ones n`. -/
@[simp, grind =]
theorem isEvenType_and_isOddType_iff {n : ℕ} (P : Composition n) :
    (IsEvenType P ∧ IsOddType P) ↔ P = Composition.ones n := by
  constructor
  · rintro ⟨he, ho⟩; rw [Composition.eq_ones_iff]
    have hnone : P.blocks.find? (· != 1) = none := by
      cases h : P.blocks.find? (· != 1) with
      | none => rfl
      | some x =>
        rw [isEvenType_def, h] at he; rw [isOddType_def, h] at ho
        exact False.elim (Nat.not_odd_iff_even.mpr he ho)
    intro x hx; simpa using List.find?_eq_none.mp hnone x hx
  · rintro rfl; exact ⟨isEvenType_ones n, isOddType_ones n⟩

/-- Number $Q_{\mathrm{even}}(n)$ of ordered partitions of `n` of even type. -/
def qEven (n : ℕ) : ℕ := (Finset.univ.filter (IsEvenType (n := n))).card

/-- Number $Q_{\mathrm{odd}}(n)$ of ordered partitions of `n` of odd type. -/
def qOdd (n : ℕ) : ℕ := (Finset.univ.filter (IsOddType (n := n))).card

/-- Unfolding lemma for `qEven`. -/
theorem qEven_def (n : ℕ) : qEven n = (Finset.univ.filter (IsEvenType (n := n))).card := by rfl

/-- Unfolding lemma for `qOdd`. -/
theorem qOdd_def (n : ℕ) : qOdd n = (Finset.univ.filter (IsOddType (n := n))).card := by rfl

/-- For `1 ≤ n`, `qEven n + qOdd n = 2 ^ (n - 1) + 1`. -/
theorem qEven_add_qOdd {n : ℕ} (hn : 1 ≤ n) : qEven n + qOdd n = 2 ^ (n - 1) + 1 := by
  rcases n with _ | m; · omega
  let A := Finset.univ.filter (IsEvenType (n := m + 1))
  let B := Finset.univ.filter (IsOddType (n := m + 1))
  have hunion : A ∪ B = Finset.univ := by ext P; simp [A, B, isEvenType_or_isOddType P]
  have hinter : A ∩ B = {Composition.ones (m + 1)} := by
    ext P; simp [A, B, isEvenType_and_isOddType_iff P]
  have hcard := Finset.card_union_add_card_inter A B
  rw [hunion, hinter, Finset.card_univ, composition_card, Finset.card_singleton] at hcard
  exact hcard.symm

/-- For `n = 1`, `qOdd 1 = 1`. -/
@[simp] theorem qOdd_one : qOdd 1 = 1 := by
  have heq : Finset.univ.filter (IsOddType (n := 1)) = {Composition.ones 1} := by
    ext P
    have hP : P = Composition.ones 1 :=
      Composition.eq_ones_iff_le_length.mpr (P.length_pos_of_pos (by omega))
    subst hP; simp
  rw [qOdd, heq, Finset.card_singleton]

/-- For `n = 1`, `qEven 1 = 1`. -/
@[simp] theorem qEven_one : qEven 1 = 1 := by
  have h := qEven_add_qOdd (show 1 ≤ 1 by omega); rw [qOdd_one] at h; omega

private def incFirstNonOne : List ℕ → List ℕ
  | [] => [1]
  | x :: xs => if x = 1 then 1 :: incFirstNonOne xs else (x + 1) :: xs

private def decFirstNonOne : List ℕ → List ℕ
  | [] => []
  | x :: xs => if x = 1 then (if xs = [] then [] else 1 :: decFirstNonOne xs) else (x - 1) :: xs

private theorem incFirstNonOne_ne_nil : ∀ l : List ℕ, incFirstNonOne l ≠ []
  | [] => by simp [incFirstNonOne]
  | _ :: _ => by simp only [incFirstNonOne]; split_ifs <;> simp

private theorem incFirstNonOne_props :
    ∀ {l : List ℕ}, (∀ z ∈ l, 0 < z) →
      (∀ z ∈ incFirstNonOne l, 0 < z) ∧ (incFirstNonOne l).sum = l.sum + 1 ∧
        decFirstNonOne (incFirstNonOne l) = l ∧
        ((match l.find? (· != 1) with | none => True | some x => Even x) →
          (match (incFirstNonOne l).find? (· != 1) with | none => True | some x => Odd x))
  | [], _ => ⟨by simp [incFirstNonOne], rfl, rfl, fun _ ↦ by simp [incFirstNonOne]⟩
  | x :: xs, hpos => by
    obtain ⟨ih_pos, ih_sum, ih_inv, ih_odd⟩ :=
      incFirstNonOne_props (fun y hy ↦ hpos y (List.mem_cons_of_mem _ hy))
    by_cases hx1 : x = 1
    · subst hx1
      refine ⟨fun z hz ↦ ?_,
        by simp only [incFirstNonOne, ↓reduceIte, List.sum_cons, ih_sum]; omega,
        by simp [incFirstNonOne, decFirstNonOne, incFirstNonOne_ne_nil xs, ih_inv], fun hev ↦ ?_⟩
      · simp only [incFirstNonOne, ↓reduceIte, List.mem_cons] at hz
        exact hz.elim (fun h ↦ by omega) (ih_pos z)
      · simp only [incFirstNonOne, ↓reduceIte, List.find?_cons, bne_self_eq_false] at hev ⊢
        exact ih_odd hev
    · have hx_pos : 0 < x := hpos x List.mem_cons_self
      have hx0 : x ≠ 0 := Nat.ne_of_gt hx_pos
      have hne_succ : x + 1 ≠ 1 := by omega
      refine ⟨fun z hz ↦ ?_, by simp only [incFirstNonOne, hx1, ↓reduceIte, List.sum_cons]; omega,
        by simp [incFirstNonOne, decFirstNonOne, hx1, hx0], fun hev ↦ ?_⟩
      · simp only [incFirstNonOne, hx1, ↓reduceIte, List.mem_cons] at hz
        exact hz.elim (fun h ↦ by omega) (fun hm ↦ hpos z (List.mem_cons_of_mem _ hm))
      · simp only [List.find?_cons, bne_iff_ne.mpr hx1] at hev
        simp only [incFirstNonOne, hx1, ↓reduceIte, List.find?_cons, bne_iff_ne.mpr hne_succ]
        exact Even.add_one hev

private theorem decFirstNonOne_props :
    ∀ {l : List ℕ}, l ≠ [] → (∀ z ∈ l, 0 < z) →
      (match l.find? (· != 1) with | none => True | some y => Odd y) →
      (∀ z ∈ decFirstNonOne l, 0 < z) ∧ (decFirstNonOne l).sum + 1 = l.sum ∧
        incFirstNonOne (decFirstNonOne l) = l ∧
        (match (decFirstNonOne l).find? (· != 1) with | none => True | some y => Even y)
  | [], hne, _, _ => absurd rfl hne
  | x :: xs, _, hpos, hodd => by
    by_cases hx1 : x = 1
    · subst hx1
      by_cases hxs : xs = []
      · subst hxs; simp [decFirstNonOne, incFirstNonOne]
      · simp only [List.find?_cons, bne_self_eq_false] at hodd
        obtain ⟨ih_pos, ih_sum, ih_inv, ih_ev⟩ :=
          decFirstNonOne_props hxs (fun y hy ↦ hpos y (List.mem_cons_of_mem _ hy)) hodd
        refine ⟨fun z hz ↦ ?_, by simp only [decFirstNonOne, ↓reduceIte, hxs, List.sum_cons]; omega,
          by simp [decFirstNonOne, hxs, incFirstNonOne, ih_inv], ?_⟩
        · simp only [decFirstNonOne, ↓reduceIte, hxs, List.mem_cons] at hz
          exact hz.elim (fun h ↦ by omega) (ih_pos z)
        · simp only [decFirstNonOne, ↓reduceIte, hxs, List.find?_cons, bne_self_eq_false]
          exact ih_ev
    · have hx_pos : 0 < x := hpos x List.mem_cons_self
      simp only [List.find?_cons, bne_iff_ne.mpr hx1] at hodd
      rcases hodd with ⟨k, rfl⟩
      have hne_pred : 2 * k + 1 - 1 ≠ 1 := by omega
      refine ⟨fun z hz ↦ ?_, by simp only [decFirstNonOne, hx1, ↓reduceIte, List.sum_cons]; omega,
        by simp only [decFirstNonOne, hx1, ↓reduceIte, incFirstNonOne, hne_pred]
           exact congrArg (· :: xs) (by omega),
        by simp only [decFirstNonOne, hx1, ↓reduceIte, List.find?_cons, bne_iff_ne.mpr hne_pred]
           exact ⟨k, by omega⟩⟩
      simp only [decFirstNonOne, hx1, ↓reduceIte, List.mem_cons] at hz
      exact hz.elim (fun h ↦ by omega) (fun hm ↦ hpos z (List.mem_cons_of_mem _ hm))

/-- Explicit equivalence between even-type ordered partitions of `n` and odd-type ordered
partitions of `n + 1`. -/
def evenTypeEquivOddTypeSucc (n : ℕ) :
    {P : Composition n // IsEvenType P} ≃ {Q : Composition (n + 1) // IsOddType Q} where
  toFun P :=
    have hp := incFirstNonOne_props (fun _ hx ↦ P.1.blocks_pos hx)
    ⟨⟨incFirstNonOne P.1.blocks, fun hz ↦ hp.1 _ hz, by rw [hp.2.1, P.1.blocks_sum]⟩, hp.2.2.2 P.2⟩
  invFun Q :=
    have hne : Q.1.blocks ≠ [] := fun h ↦ Nat.succ_ne_zero n (Q.1.blocks_eq_nil.mp h)
    have hp := decFirstNonOne_props hne (fun _ hx ↦ Q.1.blocks_pos hx) Q.2
    ⟨⟨decFirstNonOne Q.1.blocks, fun hz ↦ hp.1 _ hz,
      by have hs := hp.2.1; rw [Q.1.blocks_sum] at hs; omega⟩, hp.2.2.2⟩
  left_inv P := Subtype.ext (Composition.ext
    (incFirstNonOne_props (fun _ hx ↦ P.1.blocks_pos hx)).2.2.1)
  right_inv Q := Subtype.ext (Composition.ext
    (decFirstNonOne_props (fun h ↦ Nat.succ_ne_zero n (Q.1.blocks_eq_nil.mp h))
      (fun _ hx ↦ Q.1.blocks_pos hx) Q.2).2.2.1)

/-- For every `1 ≤ n`, `qEven n = qOdd (n + 1)`. -/
theorem qEven_eq_qOdd_succ {n : ℕ} (hn : 1 ≤ n) : qEven n = qOdd (n + 1) := by
  rcases n with _ | m
  · omega
  · rw [qEven, qOdd]
    let e := evenTypeEquivOddTypeSucc (m + 1)
    refine Finset.card_bij (fun P hP ↦ (e ⟨P, (Finset.mem_filter.mp hP).2⟩).1)
      (fun P hP ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (e ⟨P, (Finset.mem_filter.mp hP).2⟩).2⟩)
      (fun _ _ _ _ heq ↦ congrArg Subtype.val (e.injective (Subtype.ext heq))) fun Q hQ ↦ ?_
    let P := e.symm ⟨Q, (Finset.mem_filter.mp hQ).2⟩
    exact ⟨P.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, P.2⟩,
      congrArg Subtype.val (e.apply_symm_apply ⟨Q, (Finset.mem_filter.mp hQ).2⟩)⟩

private theorem two_pow_mod_three : ∀ n : ℕ, 2 ^ n % 3 = if Even n then 1 else 2
  | 0 => rfl
  | n + 1 => by
    rw [Nat.pow_succ, Nat.mul_mod, two_pow_mod_three n]
    by_cases he : Even n
    · have hne : ¬ Even (n + 1) := by
        rw [Nat.not_even_iff_odd, Nat.odd_add_one, Nat.not_odd_iff_even]; exact he
      simp [he, hne]
    · simp [he, Odd.add_one (Nat.not_even_iff_odd.mp he)]

/-- When `n` is even, `2 ^ n + 2` is divisible by `3`. -/
theorem three_dvd_two_pow_add_two_of_even {n : ℕ} (he : Even n) : 3 ∣ 2 ^ n + 2 := by
  have hm := two_pow_mod_three n; simp only [he, ↓reduceIte] at hm; omega

/-- When `1 ≤ n` and `n` is even, `2 ^ (n - 1) + 1` is divisible by `3`. -/
theorem three_dvd_two_pow_sub_one_add_one_of_even {n : ℕ} (hn : 1 ≤ n) (he : Even n) :
    3 ∣ 2 ^ (n - 1) + 1 := by
  have hm := two_pow_mod_three (n - 1)
  have hne : ¬ Even (n - 1) := by rcases he with ⟨k, rfl⟩; rw [Nat.even_iff]; omega
  simp only [hne, ↓reduceIte] at hm; omega

/-- When `n` is odd, `2 ^ n + 1` is divisible by `3`. -/
theorem three_dvd_two_pow_add_one_of_odd {n : ℕ} (ho : Odd n) : 3 ∣ 2 ^ n + 1 := by
  have hm := two_pow_mod_three n; simp only [Nat.not_even_iff_odd.mpr ho, ↓reduceIte] at hm; omega

/-- When `n` is odd, `2 ^ (n - 1) + 2` is divisible by `3`. -/
theorem three_dvd_two_pow_sub_one_add_two_of_odd {n : ℕ} (ho : Odd n) : 3 ∣ 2 ^ (n - 1) + 2 := by
  have hm := two_pow_mod_three (n - 1)
  have he : Even (n - 1) := by rcases ho with ⟨k, rfl⟩; exact ⟨k, by omega⟩
  simp only [he, ↓reduceIte] at hm; omega

/-- Combined linear formula for `3 * qEven n` and `3 * qOdd n` for `1 ≤ n`. -/
theorem three_mul_qEven_and_qOdd :
    ∀ {n : ℕ}, 1 ≤ n → 3 * qEven n = 2 ^ n + (if Even n then 2 else 1) ∧
      3 * qOdd n = 2 ^ (n - 1) + (if Even n then 1 else 2)
  | 0, hn => by omega
  | 1, _ => by
    have hne : ¬ Even 1 := by decide
    simp [hne]
  | m + 2, _ => by
    obtain ⟨ihE, _⟩ := three_mul_qEven_and_qOdd (show 1 ≤ m + 1 by omega)
    have hshift : qOdd (m + 2) = qEven (m + 1) :=
      (qEven_eq_qOdd_succ (show 1 ≤ m + 1 by omega)).symm
    have hsum : qEven (m + 2) + qOdd (m + 2) = 2 ^ (m + 1) + 1 :=
      qEven_add_qOdd (show 1 ≤ m + 2 by omega)
    have hpar : Even (m + 2) ↔ ¬ Even (m + 1) := by
      rw [Nat.not_even_iff_odd]; exact ⟨fun ⟨k, hk⟩ ↦ ⟨k - 1, by omega⟩, Odd.add_one⟩
    have hOdd_eq : 3 * qOdd (m + 2) = 2 ^ (m + 1) + (if Even (m + 2) then 1 else 2) := by
      rw [hshift, ihE]
      by_cases hm1 : Even (m + 1)
      · have hm2 : ¬ Even (m + 2) := fun h ↦ (hpar.mp h) hm1
        simp [hm1, hm2]
      · have hm2 : Even (m + 2) := hpar.mpr hm1
        simp [hm1, hm2]
    refine ⟨?_, hOdd_eq⟩
    have hpow : 2 ^ (m + 2) = 2 * 2 ^ (m + 1) := by ring
    by_cases hm2 : Even (m + 2) <;> (simp only [hm2, ↓reduceIte] at hOdd_eq ⊢; omega)

/-- Exact linear formula `3 * qEven n = 2 ^ n + (if Even n then 2 else 1)` for `1 ≤ n`. -/
theorem three_mul_qEven {n : ℕ} (hn : 1 ≤ n) :
    3 * qEven n = 2 ^ n + (if Even n then 2 else 1) := (three_mul_qEven_and_qOdd hn).1

/-- Exact linear formula `3 * qOdd n = 2 ^ (n - 1) + (if Even n then 1 else 2)` for `1 ≤ n`. -/
theorem three_mul_qOdd {n : ℕ} (hn : 1 ≤ n) :
    3 * qOdd n = 2 ^ (n - 1) + (if Even n then 1 else 2) := (three_mul_qEven_and_qOdd hn).2

/-- Closed-form count `qEven n = (2 ^ n + 2) / 3` for even `n ≥ 1`. -/
theorem qEven_even {n : ℕ} (hn : 1 ≤ n) (he : Even n) : qEven n = (2 ^ n + 2) / 3 := by
  have h := three_mul_qEven hn; simp only [he, ↓reduceIte] at h; omega

/-- Closed-form count `qEven n = (2 ^ n + 1) / 3` for odd `n`. -/
theorem qEven_odd {n : ℕ} (ho : Odd n) : qEven n = (2 ^ n + 1) / 3 := by
  have hn : 1 ≤ n := by rcases ho with ⟨k, rfl⟩; omega
  have h := three_mul_qEven hn; simp only [Nat.not_even_iff_odd.mpr ho, ↓reduceIte] at h; omega

/-- Closed-form count `qOdd n = (2 ^ (n - 1) + 1) / 3` for even `n ≥ 1`. -/
theorem qOdd_even {n : ℕ} (hn : 1 ≤ n) (he : Even n) : qOdd n = (2 ^ (n - 1) + 1) / 3 := by
  have h := three_mul_qOdd hn; simp only [he, ↓reduceIte] at h; omega

/-- Closed-form count `qOdd n = (2 ^ (n - 1) + 2) / 3` for odd `n`. -/
theorem qOdd_odd {n : ℕ} (ho : Odd n) : qOdd n = (2 ^ (n - 1) + 2) / 3 := by
  have hn : 1 ≤ n := by rcases ho with ⟨k, rfl⟩; omega
  have h := three_mul_qOdd hn; simp only [Nat.not_even_iff_odd.mpr ho, ↓reduceIte] at h; omega

/-- Small-`n` table values of `qEven` and `qOdd` for `n = 1, 2, 3, 4, 5`. -/
theorem qEven_qOdd_small_values :
    (qEven 1 = 1 ∧ qOdd 1 = 1) ∧ (qEven 2 = 2 ∧ qOdd 2 = 1) ∧
    (qEven 3 = 3 ∧ qOdd 3 = 2) ∧ (qEven 4 = 6 ∧ qOdd 4 = 3) ∧ (qEven 5 = 11 ∧ qOdd 5 = 6) :=
  ⟨⟨qEven_one, qOdd_one⟩, ⟨qEven_even (by omega) ⟨1, rfl⟩, qOdd_even (by omega) ⟨1, rfl⟩⟩,
   ⟨qEven_odd ⟨1, rfl⟩, qOdd_odd ⟨1, rfl⟩⟩,
   ⟨qEven_even (by omega) ⟨2, rfl⟩, qOdd_even (by omega) ⟨2, rfl⟩⟩,
   ⟨qEven_odd ⟨2, rfl⟩, qOdd_odd ⟨2, rfl⟩⟩⟩

/-- For even `n ≥ 1`, `qEven n = 2 * qOdd n`. -/
theorem qEven_eq_two_mul_qOdd_of_even {n : ℕ} (hn : 1 ≤ n) (he : Even n) :
    qEven n = 2 * qOdd n := by
  have hE := three_mul_qEven hn; have hO := three_mul_qOdd hn
  simp only [he, ↓reduceIte] at hE hO
  have hpow : 2 ^ n = 2 * 2 ^ (n - 1) := by
    rcases n with _ | m
    · omega
    · simp [Nat.pow_succ]; ring
  omega

/-- Repaired odd-`n` relation: for odd `n`, `qEven n + 1 = 2 * qOdd n`. -/
theorem qEven_add_one_eq_two_mul_qOdd_of_odd {n : ℕ} (ho : Odd n) :
    qEven n + 1 = 2 * qOdd n := by
  have hn : 1 ≤ n := by rcases ho with ⟨k, rfl⟩; omega
  have hE := three_mul_qEven hn; have hO := three_mul_qOdd hn
  simp only [Nat.not_even_iff_odd.mpr ho, ↓reduceIte] at hE hO
  have hpow : 2 ^ n = 2 * 2 ^ (n - 1) := by
    rcases n with _ | m
    · omega
    · simp [Nat.pow_succ]; ring
  omega

/-- Guard lemma: for odd `n`, `1 ≤ 2 * qOdd n`. -/
theorem one_le_two_mul_qOdd_of_odd {n : ℕ} (ho : Odd n) : 1 ≤ 2 * qOdd n := by
  have := qEven_add_one_eq_two_mul_qOdd_of_odd ho; omega

/-- Repaired odd-`n` subtraction form: for odd `n`, `qEven n = 2 * qOdd n - 1`. -/
theorem qEven_eq_two_mul_qOdd_sub_one_of_odd {n : ℕ} (ho : Odd n) :
    qEven n = 2 * qOdd n - 1 := by have := qEven_add_one_eq_two_mul_qOdd_of_odd ho; omega

/-- Disproof of `qEven n = 2 * qOdd n + 1`: it fails for every odd `n`. -/
theorem corollary_2_5_odd_disproof {n : ℕ} (ho : Odd n) : qEven n ≠ 2 * qOdd n + 1 := by
  have := qEven_add_one_eq_two_mul_qOdd_of_odd ho; omega

/-- Concrete counterexample at `n = 3`: `qEven 3 = 3`, `qOdd 3 = 2`, `qEven 3 ≠ 2 * qOdd 3 + 1`. -/
theorem corollary_2_5_odd_disproof_three :
    Odd 3 ∧ qEven 3 = 3 ∧ qOdd 3 = 2 ∧ qEven 3 ≠ 2 * qOdd 3 + 1 :=
  ⟨⟨1, rfl⟩, qEven_odd ⟨1, rfl⟩, qOdd_odd ⟨1, rfl⟩, corollary_2_5_odd_disproof ⟨1, rfl⟩⟩

/-! ### Fibonacci Enumerations of `{1, 2}`-Compositions and Odd-Block Compositions -/

/-- Every composition whose blocks all belong to `{1, 2}` has even type. -/
theorem isEvenType_of_mem_ones_twos {n : ℕ} {P : Composition n}
    (h : ∀ x ∈ P.blocks, x = 1 ∨ x = 2) : IsEvenType P := by
  rw [isEvenType_def]
  cases hfind : P.blocks.find? (· != 1) with
  | none => exact trivial
  | some x =>
    have hb : (x != 1) = true := List.find?_some (p := (· != 1)) hfind
    have hx_ne : x ≠ 1 := bne_iff_ne.mp hb
    rcases h x (List.mem_of_find?_eq_some hfind) with rfl | rfl
    · exact absurd rfl hx_ne
    · exact even_two

private def consBlockEmb (b m : ℕ) (hb : 0 < b) : Composition m ↪ Composition (m + b) where
  toFun Q :=
    { blocks := b :: Q.blocks
      blocks_pos := fun {x} hx ↦
        (List.mem_cons.mp hx).elim (fun h ↦ h ▸ hb) (fun hm ↦ Q.blocks_pos hm)
      blocks_sum := by rw [List.sum_cons, Q.blocks_sum]; omega }
  inj' _ _ h := Composition.ext (List.cons.inj (congrArg Composition.blocks h)).2

/-- The number of ordered partitions of `n` into `1`s and `2`s equals `Nat.fib (n + 1)` for every
`n : ℕ`. -/
theorem card_composition_ones_twos :
    ∀ n : ℕ, (Finset.univ.filter (fun P : Composition n ↦ ∀ x ∈ P.blocks, x = 1 ∨ x = 2)).card =
      Nat.fib (n + 1)
  | 0 => by
    have heq : Finset.univ.filter (fun P : Composition 0 ↦ ∀ x ∈ P.blocks, x = 1 ∨ x = 2) =
        {Composition.ones 0} := by
      ext P; have hP : P = Composition.ones 0 := Composition.ext (by simp); subst hP; simp
    rw [heq, Finset.card_singleton, Nat.fib_one]
  | 1 => by
    have heq : Finset.univ.filter (fun P : Composition 1 ↦ ∀ x ∈ P.blocks, x = 1 ∨ x = 2) =
        {Composition.ones 1} := by
      ext P; have hP : P = Composition.ones 1 :=
        Composition.eq_ones_iff_le_length.mpr (P.length_pos_of_pos (by omega)); subst hP; simp
    rw [heq, Finset.card_singleton, Nat.fib_two]
  | n + 2 => by
    let S (k : ℕ) := Finset.univ.filter (fun P : Composition k ↦ ∀ x ∈ P.blocks, x = 1 ∨ x = 2)
    let e₁ := consBlockEmb 1 (n + 1) (by omega); let e₂ := consBlockEmb 2 n (by omega)
    have hdisj : Disjoint ((S (n + 1)).map e₁) ((S n).map e₂) := by
      rw [Finset.disjoint_left]; intro P h₁ h₂
      rcases Finset.mem_map.mp h₁ with ⟨Q₁, _, rfl⟩
      rcases Finset.mem_map.mp h₂ with ⟨Q₂, _, heq⟩
      have hc : 1 :: Q₁.blocks = 2 :: Q₂.blocks := congrArg Composition.blocks heq.symm
      injection hc with h12 _; omega
    have hunion : S (n + 2) = (S (n + 1)).map e₁ ∪ (S n).map e₂ := by
      ext P
      simp only [S, Finset.mem_union, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro hP
        rcases hb : P.blocks with _ | ⟨b, bs⟩
        · have hs := P.blocks_sum; simp [hb] at hs
        · rcases hP b (hb ▸ List.mem_cons_self) with rfl | rfl
          · left
            have hbs : bs.sum = n + 1 := by
              have hs := P.blocks_sum; rw [hb, List.sum_cons] at hs; omega
            refine ⟨⟨bs, fun hx ↦ P.blocks_pos (hb ▸ List.mem_cons_of_mem _ hx), hbs⟩,
              fun x hx ↦ hP x (hb ▸ List.mem_cons_of_mem _ hx), Composition.ext hb.symm⟩
          · right
            have hbs : bs.sum = n := by
              have hs := P.blocks_sum; rw [hb, List.sum_cons] at hs; omega
            refine ⟨⟨bs, fun hx ↦ P.blocks_pos (hb ▸ List.mem_cons_of_mem _ hx), hbs⟩,
              fun x hx ↦ hP x (hb ▸ List.mem_cons_of_mem _ hx), Composition.ext hb.symm⟩
      · rintro (⟨Q, hQ, rfl⟩ | ⟨Q, hQ, rfl⟩) x hx
        · change x ∈ 1 :: Q.blocks at hx; exact (List.mem_cons.mp hx).elim Or.inl (hQ x)
        · change x ∈ 2 :: Q.blocks at hx; exact (List.mem_cons.mp hx).elim Or.inr (hQ x)
    change (S (n + 2)).card = Nat.fib ((n + 1) + 2)
    rw [hunion, Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_map]
    change (Finset.univ.filter (fun P : Composition (n + 1) ↦ ∀ x ∈ P.blocks, x = 1 ∨ x = 2)).card +
      (Finset.univ.filter (fun P : Composition n ↦ ∀ x ∈ P.blocks, x = 1 ∨ x = 2)).card = _
    rw [card_composition_ones_twos (n + 1), card_composition_ones_twos n, Nat.add_comm,
      ← Nat.fib_add_two]

/-- Every composition whose blocks are all odd has odd type. -/
theorem isOddType_of_forall_odd {n : ℕ} {P : Composition n} (h : ∀ x ∈ P.blocks, Odd x) :
    IsOddType P := by
  rw [isOddType_def]
  cases hfind : P.blocks.find? (· != 1) with
  | none => exact trivial
  | some x => exact h x (List.mem_of_find?_eq_some hfind)

private def addTwoHeadEmb (m : ℕ) : Composition (m + 1) ↪ Composition (m + 3) where
  toFun Q :=
    { blocks := match Q.blocks with | [] => [m + 3] | c :: cs => (c + 2) :: cs
      blocks_pos := fun {x} hx ↦ by
        rcases hb : Q.blocks with _ | ⟨c, cs⟩
        · rw [hb] at hx; simp only [List.mem_singleton] at hx; omega
        · rw [hb] at hx
          exact (List.mem_cons.mp hx).elim (fun h ↦ by omega)
            (fun hm ↦ Q.blocks_pos (hb ▸ List.mem_cons_of_mem _ hm))
      blocks_sum := by
        rcases hb : Q.blocks with _ | ⟨c, cs⟩
        · have hs := Q.blocks_sum; simp [hb] at hs
        · have hs := Q.blocks_sum; rw [hb, List.sum_cons] at hs
          dsimp only; rw [List.sum_cons]; omega }
  inj' Q₁ Q₂ h := by
    have h₁ : Q₁.blocks ≠ [] := fun hn ↦ Nat.succ_ne_zero m (Q₁.blocks_eq_nil.mp hn)
    have h₂ : Q₂.blocks ≠ [] := fun hn ↦ Nat.succ_ne_zero m (Q₂.blocks_eq_nil.mp hn)
    have hc : (match Q₁.blocks with | [] => [m + 3] | c :: cs => (c + 2) :: cs) =
        (match Q₂.blocks with | [] => [m + 3] | c :: cs => (c + 2) :: cs) :=
      congrArg Composition.blocks h
    ext1
    rcases hb₁ : Q₁.blocks with _ | ⟨c₁, cs₁⟩; · exact absurd hb₁ h₁
    rcases hb₂ : Q₂.blocks with _ | ⟨c₂, cs₂⟩; · exact absurd hb₂ h₂
    rw [hb₁, hb₂] at hc; injection hc with hc1 hc2
    rw [show c₁ = c₂ by omega, hc2]

private theorem card_composition_odd_parts_aux :
    ∀ m : ℕ, (Finset.univ.filter (fun P : Composition (m + 1) ↦ ∀ x ∈ P.blocks, Odd x)).card =
      Nat.fib (m + 1)
  | 0 => by
    have heq : Finset.univ.filter (fun P : Composition 1 ↦ ∀ x ∈ P.blocks, Odd x) =
        {Composition.ones 1} := by
      ext P; have hP : P = Composition.ones 1 :=
        Composition.eq_ones_iff_le_length.mpr (P.length_pos_of_pos (by omega)); subst hP; simp
    rw [heq, Finset.card_singleton, Nat.fib_one]
  | 1 => by
    have heq : Finset.univ.filter (fun P : Composition 2 ↦ ∀ x ∈ P.blocks, Odd x) =
        {Composition.ones 2} := by
      ext P; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      refine ⟨fun hodd ↦ Composition.eq_ones_iff.mpr fun x hx ↦ ?_, ?_⟩
      · have := P.blocks_le hx; have := P.one_le_blocks hx; rcases hodd x hx with ⟨k, rfl⟩; omega
      · rintro rfl x hx; rw [List.eq_of_mem_replicate hx]; exact odd_one
    rw [heq, Finset.card_singleton, Nat.fib_two]
  | m + 2 => by
    let S (k : ℕ) := Finset.univ.filter (fun P : Composition k ↦ ∀ x ∈ P.blocks, Odd x)
    let e₁ := consBlockEmb 1 (m + 2) (by omega); let e₂ := addTwoHeadEmb m
    have hdisj : Disjoint ((S (m + 2)).map e₁) ((S (m + 1)).map e₂) := by
      rw [Finset.disjoint_left]; intro P h₁ h₂
      rcases Finset.mem_map.mp h₁ with ⟨Q₁, _, rfl⟩
      rcases Finset.mem_map.mp h₂ with ⟨Q₂, _, heq⟩
      have hne : Q₂.blocks ≠ [] := fun hn ↦ Nat.succ_ne_zero m (Q₂.blocks_eq_nil.mp hn)
      rcases hb₂ : Q₂.blocks with _ | ⟨c, cs⟩; · exact absurd hb₂ hne
      have hc : (match Q₂.blocks with | [] => [m + 3] | c :: cs => (c + 2) :: cs) =
          1 :: Q₁.blocks := congrArg Composition.blocks heq
      rw [hb₂] at hc; injection hc with hc1 _; omega
    have hunion : S (m + 3) = (S (m + 2)).map e₁ ∪ (S (m + 1)).map e₂ := by
      ext P
      simp only [S, Finset.mem_union, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro hP
        rcases hb : P.blocks with _ | ⟨b, bs⟩
        · have hs := P.blocks_sum; simp [hb] at hs
        · by_cases hb1 : b = 1
          · subst hb1; left
            have hbs : bs.sum = m + 2 := by
              have hs := P.blocks_sum; rw [hb, List.sum_cons] at hs; omega
            refine ⟨⟨bs, fun hx ↦ P.blocks_pos (hb ▸ List.mem_cons_of_mem _ hx), hbs⟩,
              fun x hx ↦ hP x (hb ▸ List.mem_cons_of_mem _ hx), Composition.ext hb.symm⟩
          · right
            have ho : Odd b := hP b (hb ▸ List.mem_cons_self)
            have hge3 : 3 ≤ b := by rcases ho with ⟨k, rfl⟩; omega
            let Q : Composition (m + 1) :=
              { blocks := (b - 2) :: bs
                blocks_pos := fun {x} hx ↦
                  (List.mem_cons.mp hx).elim (fun h ↦ by omega)
                    (fun hm ↦ P.blocks_pos (hb ▸ List.mem_cons_of_mem _ hm))
                blocks_sum := by
                  have hs := P.blocks_sum; rw [hb, List.sum_cons] at hs; simp; omega }
            have hQ_eq : e₂ Q = P := Composition.ext (by
              change (b - 2 + 2) :: bs = P.blocks; rw [hb]; congr 1; omega)
            refine ⟨Q, fun x hx ↦ ?_, hQ_eq⟩
            rcases List.mem_cons.mp hx with rfl | hmem
            · rcases ho with ⟨k, rfl⟩; exact ⟨k - 1, by omega⟩
            · exact hP x (hb ▸ List.mem_cons_of_mem _ hmem)
      · rintro (⟨Q, hQ, rfl⟩ | ⟨Q, hQ, rfl⟩) x hx
        · change x ∈ 1 :: Q.blocks at hx
          exact (List.mem_cons.mp hx).elim (fun h ↦ h ▸ odd_one) (hQ x)
        · have hne : Q.blocks ≠ [] := fun hn ↦ Nat.succ_ne_zero m (Q.blocks_eq_nil.mp hn)
          rcases hbQ : Q.blocks with _ | ⟨c, cs⟩; · exact absurd hbQ hne
          change x ∈ (match Q.blocks with | [] => [m + 3] | c :: cs => (c + 2) :: cs) at hx
          rw [hbQ] at hx
          rcases List.mem_cons.mp hx with rfl | hmem
          · rcases hQ c (hbQ ▸ List.mem_cons_self) with ⟨k, rfl⟩; exact ⟨k + 1, by omega⟩
          · exact hQ x (hbQ ▸ List.mem_cons_of_mem _ hmem)
    change (S (m + 3)).card = Nat.fib ((m + 1) + 2)
    rw [hunion, Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_map]
    change (Finset.univ.filter (fun P : Composition (m + 2) ↦ ∀ x ∈ P.blocks, Odd x)).card +
      (Finset.univ.filter (fun P : Composition (m + 1) ↦ ∀ x ∈ P.blocks, Odd x)).card = _
    rw [card_composition_odd_parts_aux (m + 1), card_composition_odd_parts_aux m,
      Nat.add_comm, ← Nat.fib_add_two]

/-- For `1 ≤ n`, the number of ordered partitions of `n` into odd parts equals `Nat.fib n`. -/
theorem card_composition_odd_parts {n : ℕ} (hn : 1 ≤ n) :
    (Finset.univ.filter (fun P : Composition n ↦ ∀ x ∈ P.blocks, Odd x)).card = Nat.fib n := by
  rcases n with _ | m
  · omega
  · exact card_composition_odd_parts_aux m

/-! ### Sparse Subsets of `Fin n`, Neighbor Sets `I⁻` and `I⁺`, and Container Counts -/

/-- A subset `I` of `Fin n` (modeling `{1, ..., n}`) is sparse if `i < j` in `I` implies
`i.1 + 1 < j.1`. -/
def IsSparseSubset (n : ℕ) (I : Finset (Fin n)) : Prop := ∀ i ∈ I, ∀ j ∈ I, i < j → i.1 + 1 < j.1

/-- Unfolding lemma for `IsSparseSubset`. -/
theorem isSparseSubset_def (n : ℕ) (I : Finset (Fin n)) :
    IsSparseSubset n I = (∀ i ∈ I, ∀ j ∈ I, i < j → i.1 + 1 < j.1) := by rfl

/-- Decidability of `IsSparseSubset n`. -/
instance instDecidablePredIsSparseSubset (n : ℕ) : DecidablePred (IsSparseSubset n) :=
  fun I ↦ decidable_of_iff (∀ i ∈ I, ∀ j ∈ I, i < j → i.1 + 1 < j.1) (by rw [isSparseSubset_def])

/-- The empty subset of `Fin n` is sparse. -/
@[simp] theorem isSparseSubset_empty (n : ℕ) : IsSparseSubset n ∅ := fun _ hi ↦ by simp at hi

/-- Every singleton subset of `Fin n` is sparse. -/
@[simp] theorem isSparseSubset_singleton {n : ℕ} (i : Fin n) : IsSparseSubset n {i} := by
  intro a ha b hb hab; simp only [Finset.mem_singleton] at ha hb
  subst ha hb; exact absurd hab (lt_irrefl _)

/-- Any subset of a sparse subset is sparse. -/
theorem IsSparseSubset.subset {n : ℕ} {I J : Finset (Fin n)} (hJ : IsSparseSubset n J)
    (hIJ : I ⊆ J) : IsSparseSubset n I :=
  fun i hi j hj hij ↦ hJ i (hIJ hi) j (hIJ hj) hij

/-- `IsSparseSubset n I` holds iff for every `i ∈ I`, `i + 1 ∉ I`. -/
theorem isSparseSubset_iff_forall_succ_notMem {n : ℕ} {I : Finset (Fin n)} :
    IsSparseSubset n I ↔ ∀ i ∈ I, ∀ h : i.1 + 1 < n, (⟨i.1 + 1, h⟩ : Fin n) ∉ I := by
  constructor
  · intro hI i hi h hmem
    have hlt : i < (⟨i.1 + 1, h⟩ : Fin n) := by change i.1 < i.1 + 1; omega
    have hgap := hI i hi ⟨i.1 + 1, h⟩ hmem hlt; change i.1 + 1 < i.1 + 1 at hgap; omega
  · intro hno i hi j hj hij
    have hij' : i.1 < j.1 := hij
    by_contra hle
    have hj_eq : j.1 = i.1 + 1 := by omega
    have heq : j = ⟨i.1 + 1, hj_eq ▸ j.2⟩ := Fin.ext hj_eq
    rw [heq] at hj; exact hno i hi (hj_eq ▸ j.2) hj

/-- For every `n : ℕ`, the number of sparse subsets of `Fin n` equals `Nat.fib (n + 2)`. -/
theorem card_sparseSubsets :
    ∀ n : ℕ, (Finset.univ.filter (IsSparseSubset n)).card = Nat.fib (n + 2)
  | 0 => by
    have heq : Finset.univ.filter (IsSparseSubset 0) = {∅} := by
      ext I
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      rw [Finset.eq_empty_of_isEmpty I]
      exact ⟨fun _ ↦ rfl, fun _ ↦ isSparseSubset_empty 0⟩
    rw [heq, Finset.card_singleton, Nat.fib_two]
  | 1 => by
    have heq : Finset.univ.filter (IsSparseSubset 1) = Finset.univ := by
      ext I; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      intro i _ j _ hij; have := i.isLt; have := j.isLt; change i.1 < j.1 at hij; omega
    rw [heq, Finset.card_univ, Fintype.card_finset, Fintype.card_fin]; rfl
  | n + 2 => by
    let S (k : ℕ) := Finset.univ.filter (IsSparseSubset k)
    let last : Fin (n + 2) := Fin.last (n + 1)
    let emb : Fin n ↪ Fin (n + 2) := Fin.castLEEmb (by omega)
    let e₀ : Finset (Fin (n + 1)) ↪ Finset (Fin (n + 2)) :=
      ⟨fun J ↦ J.map Fin.castSuccEmb, fun _ _ h ↦ Finset.map_injective Fin.castSuccEmb h⟩
    let e₁ : Finset (Fin n) ↪ Finset (Fin (n + 2)) :=
      ⟨fun K ↦ insert last (K.map emb), fun K₁ K₂ h ↦ by
        ext k
        have hne : emb k ≠ last := fun he ↦ by
          have hv : k.1 = n + 1 := congrArg Fin.val he; have := k.isLt; omega
        simpa [hne] using Finset.ext_iff.mp h (emb k)⟩
    have hdisj : Disjoint ((S (n + 1)).map e₀) ((S n).map e₁) := by
      rw [Finset.disjoint_left]; intro I h₀ h₁
      rcases Finset.mem_map.mp h₀ with ⟨J, _, rfl⟩
      rcases Finset.mem_map.mp h₁ with ⟨K, _, heq⟩
      have hl : last ∈ e₁ K := Finset.mem_insert_self last (K.map emb)
      rw [heq] at hl
      rcases Finset.mem_map.mp hl with ⟨j, _, hj⟩
      have hv : j.1 = n + 1 := congrArg Fin.val hj; have := j.isLt; omega
    have hunion : S (n + 2) = (S (n + 1)).map e₀ ∪ (S n).map e₁ := by
      ext I
      simp only [S, Finset.mem_union, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro hsp
        by_cases hl : last ∈ I
        · right
          let K : Finset (Fin n) := Finset.univ.filter (fun k : Fin n ↦ emb k ∈ I)
          refine ⟨K, fun a ha b hb hab ↦ hsp (emb a) (Finset.mem_filter.mp ha).2 (emb b)
            (Finset.mem_filter.mp hb).2 hab, ?_⟩
          ext x
          change x ∈ insert last (K.map emb) ↔ x ∈ I
          simp only [K, Finset.mem_insert, Finset.mem_map, Finset.mem_filter, Finset.mem_univ,
            true_and]
          by_cases hxl : x = last
          · subst hxl; simp [hl]
          · simp only [hxl, false_or]
            by_cases hxn : x.1 < n
            · have hex : emb ⟨x.1, hxn⟩ = x := Fin.ext rfl
              exact ⟨fun ⟨k, hkI, hkx⟩ ↦ hkx ▸ hkI, fun hxI ↦ ⟨⟨x.1, hxn⟩, hex.symm ▸ hxI, hex⟩⟩
            · have hx_lt : x < last := Fin.lt_last_iff_ne_last.mpr hxl
              have hx_eq : x.1 = n := by
                have := x.isLt; have : x.1 ≠ n + 1 := fun h ↦ hxl (Fin.ext h); omega
              have hnotI : x ∉ I := fun hxI ↦ by
                have hg := hsp x hxI last hl hx_lt; change x.1 + 1 < n + 1 at hg; omega
              simp only [hnotI, iff_false]; rintro ⟨k, _, hkx⟩
              have hv : k.1 = x.1 := congrArg Fin.val hkx; have := k.isLt; omega
        · left
          let J : Finset (Fin (n + 1)) := Finset.univ.filter (fun j : Fin (n + 1) ↦ j.castSucc ∈ I)
          refine ⟨J, fun a ha b hb hab ↦ by
            simpa [Fin.val_castSucc] using hsp a.castSucc (Finset.mem_filter.mp ha).2 b.castSucc
              (Finset.mem_filter.mp hb).2 (Fin.castSucc_lt_castSucc_iff.mpr hab), ?_⟩
          ext x
          change x ∈ J.map Fin.castSuccEmb ↔ x ∈ I
          simp only [J, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
          by_cases hxl : x = last
          · subst hxl; simp only [hl, iff_false]; rintro ⟨j, _, hj⟩
            have hv : j.1 = n + 1 := congrArg Fin.val hj; have := j.isLt; omega
          · have hxlt : x.1 < n + 1 := Fin.lt_last_iff_ne_last.mpr hxl
            exact ⟨fun ⟨j, hjI, hjx⟩ ↦ hjx ▸ hjI, fun hxI ↦ ⟨⟨x.1, hxlt⟩, hxI, Fin.ext rfl⟩⟩
      · rintro (⟨J, hJ, rfl⟩ | ⟨K, hK, rfl⟩) a ha b hb hab
        · rcases Finset.mem_map.mp ha with ⟨a', ha', rfl⟩
          rcases Finset.mem_map.mp hb with ⟨b', hb', rfl⟩
          simpa using hJ a' ha' b' hb' (by simpa using hab)
        · change a ∈ insert last (K.map emb) at ha
          change b ∈ insert last (K.map emb) at hb
          simp only [Finset.mem_insert, Finset.mem_map] at ha hb
          rcases ha with rfl | ⟨a', ha', rfl⟩
          · exact absurd hab (not_lt_of_ge (Fin.le_last b))
          · rcases hb with rfl | ⟨b', hb', rfl⟩
            · have := a'.isLt; change a'.1 + 1 < n + 1; omega
            · exact hK a' ha' b' hb' hab
    change (S (n + 2)).card = Nat.fib ((n + 2) + 2)
    rw [hunion, Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_map]
    change (Finset.univ.filter (IsSparseSubset (n + 1))).card +
      (Finset.univ.filter (IsSparseSubset n)).card = _
    rw [card_sparseSubsets (n + 1), card_sparseSubsets n, Nat.add_comm, ← Nat.fib_add_two]

/-- The neighbor index set `I⁻` of `I ⊆ Fin n`, consisting of all `i : Fin n` with `i - 1 ∈ I` or
`i + 1 ∈ I`. -/
def sparseMinus {n : ℕ} (I : Finset (Fin n)) : Finset (Fin n) :=
  Finset.univ.filter fun i : Fin n ↦
    (∃ h : 0 < i.1, (⟨i.1 - 1, by omega⟩ : Fin n) ∈ I) ∨
      (∃ h : i.1 + 1 < n, (⟨i.1 + 1, h⟩ : Fin n) ∈ I)

/-- The complement `I⁺ = Fin n \ I⁻` of `sparseMinus I` in `Fin n`. -/
def sparsePlus {n : ℕ} (I : Finset (Fin n)) : Finset (Fin n) := Finset.univ \ sparseMinus I

/-- Unfolding lemma for `sparseMinus`. -/
theorem sparseMinus_def {n : ℕ} (I : Finset (Fin n)) :
    sparseMinus I = Finset.univ.filter fun i : Fin n ↦
      (∃ h : 0 < i.1, (⟨i.1 - 1, by omega⟩ : Fin n) ∈ I) ∨
        (∃ h : i.1 + 1 < n, (⟨i.1 + 1, h⟩ : Fin n) ∈ I) := by rfl

/-- Unfolding lemma for `sparsePlus`. -/
theorem sparsePlus_def {n : ℕ} (I : Finset (Fin n)) :
    sparsePlus I = Finset.univ \ sparseMinus I := by rfl

/-- Membership characterization for `sparseMinus I`. -/
@[simp, grind =] theorem mem_sparseMinus_iff {n : ℕ} {I : Finset (Fin n)} {i : Fin n} :
    i ∈ sparseMinus I ↔
      (∃ h : 0 < i.1, (⟨i.1 - 1, by omega⟩ : Fin n) ∈ I) ∨
        (∃ h : i.1 + 1 < n, (⟨i.1 + 1, h⟩ : Fin n) ∈ I) := by simp [sparseMinus]

/-- Membership characterization for `sparsePlus I`. -/
@[simp, grind =] theorem mem_sparsePlus_iff {n : ℕ} {I : Finset (Fin n)} {i : Fin n} :
    i ∈ sparsePlus I ↔ i ∉ sparseMinus I := by simp [sparsePlus]

/-- `sparseMinus ∅` is empty. -/
@[simp] theorem sparseMinus_empty (n : ℕ) : sparseMinus (∅ : Finset (Fin n)) = ∅ := by ext; simp

/-- `sparsePlus ∅` is all of `Fin n`. -/
@[simp] theorem sparsePlus_empty (n : ℕ) : sparsePlus (∅ : Finset (Fin n)) = Finset.univ := by
  ext; simp

/-- `sparseMinus I` and `sparsePlus I` are disjoint. -/
theorem disjoint_sparseMinus_sparsePlus {n : ℕ} (I : Finset (Fin n)) :
    Disjoint (sparseMinus I) (sparsePlus I) := disjoint_sdiff_self_right

/-- `sparseMinus I` and `sparsePlus I` partition `Fin n`. -/
@[simp] theorem sparseMinus_union_sparsePlus {n : ℕ} (I : Finset (Fin n)) :
    sparseMinus I ∪ sparsePlus I = Finset.univ :=
  Finset.union_sdiff_of_subset (Finset.subset_univ _)

/-- The cardinalities of `sparseMinus I` and `sparsePlus I` sum to `n`. -/
@[simp, grind =] theorem card_sparseMinus_add_card_sparsePlus {n : ℕ} (I : Finset (Fin n)) :
    (sparseMinus I).card + (sparsePlus I).card = n := by
  rw [← Finset.card_union_of_disjoint (disjoint_sparseMinus_sparsePlus I),
    sparseMinus_union_sparsePlus, Finset.card_univ, Fintype.card_fin]

/-- Whenever `I` is a sparse subset of `Fin n`, `sparseMinus I` and `I` are disjoint. -/
theorem disjoint_sparseMinus_self {n : ℕ} {I : Finset (Fin n)} (hI : IsSparseSubset n I) :
    Disjoint (sparseMinus I) I := by
  rw [Finset.disjoint_left]; intro i hi_minus hi_mem; rw [mem_sparseMinus_iff] at hi_minus
  rcases hi_minus with ⟨hpos, hpred⟩ | ⟨hlt, hsucc⟩
  · have hlt_i : (⟨i.1 - 1, by omega⟩ : Fin n) < i := by change i.1 - 1 < i.1; omega
    have hg := hI ⟨i.1 - 1, by omega⟩ hpred i hi_mem hlt_i; change (i.1 - 1) + 1 < i.1 at hg; omega
  · have hlt_i : i < (⟨i.1 + 1, hlt⟩ : Fin n) := by change i.1 < i.1 + 1; omega
    have hg := hI i hi_mem ⟨i.1 + 1, hlt⟩ hsucc hlt_i; change i.1 + 1 < i.1 + 1 at hg; omega

/-- Every sparse subset `I` of `Fin n` is contained in `sparsePlus I`. -/
theorem subset_sparsePlus {n : ℕ} {I : Finset (Fin n)} (hI : IsSparseSubset n I) :
    I ⊆ sparsePlus I := fun _ hi ↦
  mem_sparsePlus_iff.mpr (Finset.disjoint_right.mp (disjoint_sparseMinus_self hI) hi)

/-- For a sparse subset `I`, `I.card ≤ (sparsePlus I).card`. -/
theorem card_le_card_sparsePlus {n : ℕ} {I : Finset (Fin n)} (hI : IsSparseSubset n I) :
    I.card ≤ (sparsePlus I).card := Finset.card_le_card (subset_sparsePlus hI)

/-- For `1 ≤ n` and any sparse subset `I` of `Fin n`, `sparsePlus I` is nonempty. -/
theorem sparsePlus_nonempty {n : ℕ} {I : Finset (Fin n)} (hn : 1 ≤ n) (hI : IsSparseSubset n I) :
    (sparsePlus I).Nonempty := by
  by_cases hne : I.Nonempty
  · exact hne.mono (subset_sparsePlus hI)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, sparsePlus_empty]
    exact ⟨⟨0, hn⟩, Finset.mem_univ _⟩

/-- For `1 ≤ n` and any sparse subset `I` of `Fin n`, `1 ≤ (sparsePlus I).card`. -/
theorem sparsePlus_card_pos {n : ℕ} {I : Finset (Fin n)} (hn : 1 ≤ n) (hI : IsSparseSubset n I) :
    1 ≤ (sparsePlus I).card := Finset.card_pos.mpr (sparsePlus_nonempty hn hI)

/-- Witness that `sparsePlus I` need not be sparse even when `I` is sparse: on `Fin 2`, `∅` is
sparse while `sparsePlus ∅ = {0, 1}` is not sparse. -/
theorem exists_sparseSubset_not_isSparseSubset_sparsePlus :
    ∃ I : Finset (Fin 2), IsSparseSubset 2 I ∧ ¬ IsSparseSubset 2 (sparsePlus I) := by
  refine ⟨∅, isSparseSubset_empty 2, ?_⟩
  rw [sparsePlus_empty]; intro h
  have hg := h 0 (Finset.mem_univ _) 1 (Finset.mem_univ _) (by decide)
  change (0 : ℕ) + 1 < 1 at hg; omega

end Papers.arxiv_2507_03769
