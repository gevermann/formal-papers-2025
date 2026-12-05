module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Raju Kumar Gupta, Sourav Sarkar, Samir
   Shukla, "On the Vietoris-Rips Complexes of Integer Lattices", arXiv:2511.04238 (v1),
   https://arxiv.org/abs/2511.04238v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_04238.StepLink

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.NormNum

/-!
# Three-Vertex and Four-Vertex Tuple-Sum Reductions on Step-Link Complexes

Formalization of Lemmas 3.7, 3.8 (`\label{sumofthree}`, including Claim 3.9 `\label{claim1}`),
3.10, and 3.11 for `arXiv:2511.04238 (v1)` (*On the
Vietoris-Rips Complexes of Integer Lattices*), inside `namespace Papers.arxiv_2511_04238`, proved
under standard Lean axioms.

## Source correspondence
- `Rips_Complexes_of_Integer_Lattices.tex` (`arXiv:2511.04238v1`):
  Lemma 3.7, Lemma 3.8, Claim 3.9, Lemma 3.10, and Lemma 3.11.
-/

public section

namespace Papers.arxiv_2511_04238

open Combinatorics.Grid SimpleGraph ContinuousMap

noncomputable section

/-! ### 1. Shrink-Toward-Zero Distance Reduction and Lemma 3.7 (`threevertex`) -/

private lemma sum_triple {α β : Type*} [DecidableEq α] [AddCommMonoid β] (f : α → β)
    {a b c : α} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ∑ l ∈ ({a, b, c} : Finset α), f l = f a + f b + f c := by
  rw [Finset.sum_insert (by simp [hab, hac]), Finset.sum_insert (by simp [hbc]),
    Finset.sum_singleton, add_assoc]

private lemma sum_add_compl_eq_intL1Norm {n : ℕ} (x : Fin n → ℤ) (S : Finset (Fin n)) :
    ∑ t ∈ S, |x t| + ∑ s ∈ Finset.univ \ S, |x s| = (intL1Norm x : ℤ) := by
  rw [add_comm, Finset.sum_sdiff (Finset.subset_univ S), natCast_intL1Norm]

private lemma sum_add_compl_eq_intL1Dist {n : ℕ} (x y : Fin n → ℤ) (S : Finset (Fin n)) :
    ∑ t ∈ S, |x t - y t| + ∑ s ∈ Finset.univ \ S, |x s - y s| = (intL1Dist x y : ℤ) := by
  rw [add_comm, Finset.sum_sdiff (Finset.subset_univ S), natCast_intL1Dist]

private lemma sum_le_intL1Norm_cast {n : ℕ} (x : Fin n → ℤ) (T : Finset (Fin n)) :
    ∑ l ∈ T, |x l| ≤ (intL1Norm x : ℤ) := by
  rw [natCast_intL1Norm]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ T) fun _ _ _ ↦ abs_nonneg _

private lemma mem_stepLinkSet_of_bounds {n m r : ℕ} {δ x : Fin n → ℤ}
    (hbox : ∀ j : Fin n, 0 ≤ x j + δ j ∧ x j + δ j ≤ (m : ℤ))
    (i : Fin n) (hi : 0 < x i) (hgt : ∀ j : Fin n, i < j → x j = 0)
    (hnorm : intL1Norm x ≤ r) : x ∈ stepLinkSet n m δ r :=
  mem_stepLinkSet_iff.mpr
    ⟨mem_gridBoxSet_iff.mpr hbox, antiLexLt_zero_iff.mpr ⟨i, hi, hgt⟩, hnorm⟩

private lemma mem_stepLink_dec {n m r : ℕ} {δ x : Fin n → ℤ} (i : Fin n)
    (h1 : ∀ j : Fin n, 0 ≤ x j + δ j ∧ x j + δ j ≤ (m : ℤ) := by decide)
    (h2 : 0 < x i := by decide) (h3 : ∀ j : Fin n, i < j → x j = 0 := by decide)
    (h4 : intL1Norm x ≤ r := by decide) : x ∈ stepLinkSet n m δ r :=
  mem_stepLinkSet_of_bounds h1 i h2 h3 h4

private lemma intL1Dist_le_of_le_stepLinkComplex_adj {n m r : ℕ} {δ : Fin n → ℤ}
    {Δ : AbstractSimplicialComplex (stepLinkSet n m δ r)} (hΔ : Δ ≤ stepLinkComplex n m δ r)
    {x z : stepLinkSet n m δ r} (hxz : Δ.oneSkeleton.Adj x z) : intL1Dist x.1 z.1 ≤ r := by
  classical
  exact (mem_stepLinkComplex_iff.mp (hΔ (AbstractSimplicialComplex.oneSkeleton_adj.mp hxz).2)).2
    x (Finset.mem_insert_self _ _) z (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))

private lemma eq_of_abs_eq_of_intSgn_ne_neg_one {a b : ℤ} (habs : |a| = |b|)
    (hsgn : intSgn (a * b) ≠ -1) : a = b := by
  have hnot : ¬ ((0 < a ∧ b < 0) ∨ (a < 0 ∧ 0 < b)) :=
    fun h ↦ hsgn (intSgn_mul_eq_neg_one_iff.mpr h)
  simp only [← Int.natCast_natAbs] at habs; omega

private lemma exists_erase_disjoint_of_card_filter_le_one {n : ℕ} {S : Finset (Fin n)}
    (hS : 0 < S.card) {p : Fin n → Prop} [DecidablePred p]
    (hcard : ¬ 2 ≤ (S.filter p).card) : ∃ a ∈ S, ∀ l ∈ S.erase a, ¬ p l := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (by omega : (S.filter p).card ≤ 1) with h0 | h1
  · obtain ⟨a, ha⟩ := Finset.card_pos.mp hS
    exact ⟨a, ha, fun l hl hpl ↦ by
      have hl' : l ∈ S.filter p := Finset.mem_filter.mpr ⟨(Finset.mem_erase.mp hl).2, hpl⟩
      rw [Finset.card_eq_zero.mp h0] at hl'; exact Finset.notMem_empty l hl'⟩
  · obtain ⟨a, ha_eq⟩ := Finset.card_eq_one.mp h1
    have ha : a ∈ S.filter p := ha_eq ▸ Finset.mem_singleton_self a
    exact ⟨a, (Finset.mem_filter.mp ha).1, fun l hl hpl ↦ (Finset.mem_erase.mp hl).1
      (Finset.mem_singleton.mp (ha_eq ▸ Finset.mem_filter.mpr ⟨(Finset.mem_erase.mp hl).2, hpl⟩))⟩

private lemma shrinkTowardZero_mem_ltHalfFloorSet {n m r : ℕ} {δ : Fin n → ℤ}
    (hδ : δ ∈ gridBoxSet n m) {x : stepLinkSet n m δ r} (hx : x ∈ ltHalfFloorSet n m δ r)
    (S : Finset (Fin n)) (hpos : antiLexLt 0 (shrinkTowardZero x.1 S)) :
    (⟨shrinkTowardZero x.1 S, shrinkTowardZero_mem_stepLinkSet hδ x.2 hpos⟩ :
      stepLinkSet n m δ r) ∈ ltHalfFloorSet n m δ r :=
  mem_ltHalfFloorSet_iff.mpr
    ⟨fun l ↦ (abs_shrinkTowardZero_le x.1 S l).trans_lt ((mem_ltHalfFloorSet_iff.mp hx).1 l),
     fun a b hab ↦ (add_le_add (abs_shrinkTowardZero_le x.1 S a)
       (abs_shrinkTowardZero_le x.1 S b)).trans ((mem_ltHalfFloorSet_iff.mp hx).2 a b hab)⟩

private lemma adj_or_eq_of_dom {n m r : ℕ} {δ : Fin n → ℤ}
    {S B : Set (stepLinkSet n m δ r)} {z y : stepLinkSet n m δ r} (hy : y ∈ B)
    (hdom : ∀ w ∈ S, intL1Dist z.1 w.1 ≤ r → intL1Dist w.1 y.1 ≤ r) :
    ∃ y' ∈ B, ∀ w ∈ S, (w = z ∨ (stepLinkComplex n m δ r).oneSkeleton.Adj z w) →
      (w = y' ∨ (stepLinkComplex n m δ r).oneSkeleton.Adj y' w) := by
  refine ⟨y, hy, fun w hw hzw ↦ ?_⟩
  have hzw_dist : intL1Dist z.1 w.1 ≤ r :=
    hzw.elim (fun he ↦ by subst he; simp) (fun ha ↦ (oneSkeleton_stepLinkComplex_adj.mp ha).2)
  have hwy := hdom w hw hzw_dist
  by_cases hwy_eq : w = y
  · exact Or.inl hwy_eq
  · rw [intL1Dist_comm] at hwy
    exact Or.inr (oneSkeleton_stepLinkComplex_adj.mpr ⟨Ne.symm hwy_eq, hwy⟩)

private lemma shrinkTowardZero_coord_good {n : ℕ} (x : Fin n → ℤ) (S : Finset (Fin n))
    {j : Fin n} (hj : j ∈ S) (c : ℤ) :
    (c - shrinkTowardZero x S j).natAbs ≤ (c - x j).natAbs + 1 ∧
      ((|c| < |x j| ∨ intSgn (c * x j) = -1) →
        (c - shrinkTowardZero x S j).natAbs + 1 = (c - x j).natAbs) := by
  simp only [shrinkTowardZero_apply, hj, ↓reduceIte]
  refine ⟨by split_ifs <;> omega, fun hgood ↦ ?_⟩
  rcases hgood with hlt | hsgn
  · simp only [← Int.natCast_natAbs] at hlt; split_ifs <;> omega
  · rcases intSgn_mul_eq_neg_one_iff.mp hsgn with ⟨_, _⟩ | ⟨_, _⟩ <;> split_ifs <;> omega

private lemma eq_shrinkTowardZero_of_abs_sub_one_of_intL1Dist_eq_card {n : ℕ}
    {x y : Fin n → ℤ} {S : Finset (Fin n)} (hy_in : ∀ l ∈ S, |y l| = |x l| - 1)
    (hy_out : ∀ s : Fin n, s ∉ S → y s = x s) (hdist : intL1Dist x y = S.card) :
    y = shrinkTowardZero x S := by
  have hge : ∀ l ∈ S, 1 ≤ (x l - y l).natAbs := fun l hl ↦ by
    have := hy_in l hl; simp only [← Int.natCast_natAbs] at this; omega
  have hsum : ∑ l ∈ S, (x l - y l).natAbs = ∑ _l ∈ S, (1 : ℕ) := by
    have hd : intL1Dist x y = ∑ j : Fin n, (x j - y j).natAbs := by
      rw [intL1Dist_def, intL1Norm_def]; rfl
    have hz : ∑ s ∈ Finset.univ \ S, (x s - y s).natAbs = 0 := Finset.sum_eq_zero fun s hs ↦ by
      rw [hy_out s (Finset.mem_sdiff.mp hs).2, sub_self, Int.natAbs_zero]
    rw [← Finset.sum_sdiff (Finset.subset_univ S), hz, zero_add] at hd
    rw [← hd, hdist, Finset.sum_const, smul_eq_mul, mul_one]
  have heq1 : ∀ l ∈ S, (x l - y l).natAbs = 1 := fun l hl ↦ by
    by_contra hne
    have := Finset.sum_lt_sum hge ⟨l, hl, Nat.lt_of_le_of_ne (hge l hl) (Ne.symm hne)⟩
    omega
  exact funext fun j ↦ if hj : j ∈ S then by
    have h1 := heq1 j hj; have h2 := hy_in j hj; simp only [← Int.natCast_natAbs] at h2
    rw [shrinkTowardZero_apply]; split_ifs <;> omega
  else by rw [hy_out j hj, shrinkTowardZero_apply_of_notMem x hj]

/-- Universal coordinatewise distance bound for `shrinkTowardZero x S`:
`d(z, shrinkTowardZero x S) + 2 * #{l ∈ S | |z l| < |x l| ∨ sgn(z l * x l) = -1} ≤ d(z, x) + #S`.
-/
theorem intL1Dist_shrinkTowardZero_add_two_mul_card_le {n : ℕ} (x z : Fin n → ℤ)
    (S : Finset (Fin n)) :
    intL1Dist z (shrinkTowardZero x S) +
      2 * (S.filter fun l ↦ |z l| < |x l| ∨ intSgn (z l * x l) = -1).card ≤
      intL1Dist z x + S.card := by
  let G : Finset (Fin n) := S.filter fun l ↦ |z l| < |x l| ∨ intSgn (z l * x l) = -1
  have hsum := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦ show
      (z j - shrinkTowardZero x S j).natAbs + (if j ∈ G then 2 else 0) ≤
        (z j - x j).natAbs + (if j ∈ S then 1 else 0) from by
    by_cases hjS : j ∈ S
    · have hc := shrinkTowardZero_coord_good x S hjS (z j)
      by_cases hjG : j ∈ G
      · have := hc.2 (Finset.mem_filter.mp hjG).2; simp only [hjS, hjG, ↓reduceIte]; omega
      · have := hc.1; simp only [hjS, hjG, ↓reduceIte]; omega
    · have hjG : j ∉ G := fun h ↦ hjS (Finset.mem_filter.mp h).1
      simp only [hjS, hjG, ↓reduceIte, shrinkTowardZero_apply_of_notMem x hjS, add_zero, le_rfl]
  simp only [Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const,
    smul_eq_mul, mul_one] at hsum
  rw [intL1Dist_def, intL1Norm_def, intL1Dist_def, intL1Norm_def]
  simp only [Pi.sub_apply]; linarith

private lemma card_filter_triple_ge_two_iff {n : ℕ} {i j k : Fin n} (hij : i ≠ j) (hik : i ≠ k)
    (hjk : j ≠ k) (p : Fin n → Prop) [DecidablePred p] :
    2 ≤ (({i, j, k} : Finset (Fin n)).filter p).card ↔
      (p i ∧ p j) ∨ (p i ∧ p k) ∨ (p j ∧ p k) := by
  have hi : i ∉ ({j, k} : Finset (Fin n)) := by simp [hij, hik]
  have hj : j ∉ ({k} : Finset (Fin n)) := by simp [hjk]
  by_cases hpi : p i <;> by_cases hpj : p j <;> by_cases hpk : p k <;>
    simp [hpi, hpj, hpk, Finset.filter_insert, Finset.filter_singleton, hi, hj, hij, hik]

/-- Shrinking three coordinates toward zero drops distance to `z` by at least `1` when at least
two coordinates decrease in magnitude or have opposite sign. -/
theorem threevertex_shrinkTowardZero {n r : ℕ} {x z : Fin n → ℤ} {S : Finset (Fin n)}
    (hS : S.card = 3) (hdist : intL1Dist x z ≤ r)
    (hgood : 2 ≤ (S.filter fun l ↦ |z l| < |x l| ∨ intSgn (z l * x l) = -1).card) :
    intL1Dist z (shrinkTowardZero x S) ≤ r - 1 := by
  have h := intL1Dist_shrinkTowardZero_add_two_mul_card_le x z S
  rw [intL1Dist_comm] at hdist; rw [hS] at h; omega

private lemma threevertex_aux {n m r : ℕ} {δ : Fin n → ℤ}
    {Δ : AbstractSimplicialComplex (stepLinkSet n m δ r)} (hΔ : Δ ≤ stepLinkComplex n m δ r)
    {x y z : stepLinkSet n m δ r} (hxz : Δ.oneSkeleton.Adj x z) (hdist : intL1Dist x.1 y.1 = 3)
    {i j k : Fin n} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hy_in : ∀ l ∈ ({i, j, k} : Finset (Fin n)), |y.1 l| = |x.1 l| - 1)
    (hy_out : ∀ s : Fin n, s ∉ ({i, j, k} : Finset (Fin n)) → y.1 s = x.1 s)
    (hgood : 2 ≤ (({i, j, k} : Finset (Fin n)).filter
      fun l ↦ |z.1 l| < |x.1 l| ∨ intSgn (z.1 l * x.1 l) = -1).card) :
    intL1Dist z.1 y.1 ≤ r - 1 := by
  have hS : ({i, j, k} : Finset (Fin n)).card = 3 := by simp [hij, hik, hjk]
  rw [eq_shrinkTowardZero_of_abs_sub_one_of_intL1Dist_eq_card hy_in hy_out (hdist.trans hS.symm)]
  exact threevertex_shrinkTowardZero hS (intL1Dist_le_of_le_stepLinkComplex_adj hΔ hxz) hgood

/-- Three-coordinate distance drop (cardinality form, with `d(x, y) = 3`): if `|z l| < |x l|` on
at least two of `{i, j, k}`, then `d(z, y) ≤ r - 1`. -/
theorem threevertex_i_card {n m r : ℕ} {δ : Fin n → ℤ}
    {Δ : AbstractSimplicialComplex (stepLinkSet n m δ r)} (hΔ : Δ ≤ stepLinkComplex n m δ r)
    {x y z : stepLinkSet n m δ r} (hxz : Δ.oneSkeleton.Adj x z)
    (hdist : intL1Dist x.1 y.1 = 3) {i j k : Fin n} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hy_in : ∀ l ∈ ({i, j, k} : Finset (Fin n)), |y.1 l| = |x.1 l| - 1)
    (hy_out : ∀ s : Fin n, s ∉ ({i, j, k} : Finset (Fin n)) → y.1 s = x.1 s)
    (hcard : 2 ≤ (({i, j, k} : Finset (Fin n)).filter fun l ↦ |z.1 l| < |x.1 l|).card) :
    intL1Dist z.1 y.1 ≤ r - 1 :=
  threevertex_aux hΔ hxz hdist hij hik hjk hy_in hy_out
    (hcard.trans (Finset.card_le_card fun l hl ↦ by
      simp only [Finset.mem_filter] at hl ⊢; exact ⟨hl.1, Or.inl hl.2⟩))

/-- Three-coordinate distance drop (disjunctive form, with `d(x, y) = 3`). -/
theorem threevertex_i {n m r : ℕ} {δ : Fin n → ℤ}
    {Δ : AbstractSimplicialComplex (stepLinkSet n m δ r)} (hΔ : Δ ≤ stepLinkComplex n m δ r)
    {x y z : stepLinkSet n m δ r} (hxz : Δ.oneSkeleton.Adj x z)
    (hdist : intL1Dist x.1 y.1 = 3) {i j k : Fin n} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hy_in : ∀ l ∈ ({i, j, k} : Finset (Fin n)), |y.1 l| = |x.1 l| - 1)
    (hy_out : ∀ s : Fin n, s ∉ ({i, j, k} : Finset (Fin n)) → y.1 s = x.1 s)
    (hlt : (|z.1 i| < |x.1 i| ∧ |z.1 j| < |x.1 j|) ∨
      (|z.1 i| < |x.1 i| ∧ |z.1 k| < |x.1 k|) ∨
      (|z.1 j| < |x.1 j| ∧ |z.1 k| < |x.1 k|)) :
    intL1Dist z.1 y.1 ≤ r - 1 :=
  threevertex_i_card hΔ hxz hdist hij hik hjk hy_in hy_out
    ((card_filter_triple_ge_two_iff hij hik hjk _).mpr hlt)

/-- Three-coordinate distance bound under one strict decrease and one opposite sign (with
`d(x, y) = 3`). -/
theorem threevertex_ii {n m r : ℕ} {δ : Fin n → ℤ}
    {Δ : AbstractSimplicialComplex (stepLinkSet n m δ r)} (hΔ : Δ ≤ stepLinkComplex n m δ r)
    {x y z : stepLinkSet n m δ r} (hxz : Δ.oneSkeleton.Adj x z)
    (hdist : intL1Dist x.1 y.1 = 3) {i j k : Fin n} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hy_in : ∀ l ∈ ({i, j, k} : Finset (Fin n)), |y.1 l| = |x.1 l| - 1)
    (hy_out : ∀ s : Fin n, s ∉ ({i, j, k} : Finset (Fin n)) → y.1 s = x.1 s)
    (hzk : |z.1 k| < |x.1 k|)
    (hopp : (|x.1 i| ≤ |z.1 i| ∧ intSgn (z.1 i * x.1 i) = -1) ∨
      (|x.1 j| ≤ |z.1 j| ∧ intSgn (z.1 j * x.1 j) = -1)) :
    intL1Dist z.1 y.1 ≤ r :=
  (threevertex_aux hΔ hxz hdist hij hik hjk hy_in hy_out
    ((card_filter_triple_ge_two_iff hij hik hjk _).mpr <| hopp.elim
      (fun h ↦ Or.inr (Or.inl ⟨Or.inr h.2, Or.inl hzk⟩))
      (fun h ↦ Or.inr (Or.inr ⟨Or.inr h.2, Or.inl hzk⟩)))).trans (Nat.sub_le r 1)

/-- Three-coordinate distance bound under at least two opposite signs (with `d(x, y) = 3`). -/
theorem threevertex_iii {n m r : ℕ} {δ : Fin n → ℤ}
    {Δ : AbstractSimplicialComplex (stepLinkSet n m δ r)} (hΔ : Δ ≤ stepLinkComplex n m δ r)
    {x y z : stepLinkSet n m δ r} (hxz : Δ.oneSkeleton.Adj x z)
    (hdist : intL1Dist x.1 y.1 = 3) {i j k : Fin n} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hy_in : ∀ l ∈ ({i, j, k} : Finset (Fin n)), |y.1 l| = |x.1 l| - 1)
    (hy_out : ∀ s : Fin n, s ∉ ({i, j, k} : Finset (Fin n)) → y.1 s = x.1 s)
    (hcard : 2 ≤ (({i, j, k} : Finset (Fin n)).filter
      fun s ↦ intSgn (z.1 s * x.1 s) = -1).card) :
    intL1Dist z.1 y.1 ≤ r :=
  (threevertex_aux hΔ hxz hdist hij hik hjk hy_in hy_out
    (hcard.trans (Finset.card_le_card fun l hl ↦ by
      simp only [Finset.mem_filter] at hl ⊢; exact ⟨hl.1, Or.inr hl.2⟩))).trans (Nat.sub_le r 1)

/-- Non-vacuous witness of the three-coordinate distance drop at `r = 4` (with `0 ≺ y`). -/
theorem threevertex_r4_nonempty_witness :
    ∃ x y z : stepLinkSet 3 2 0 4,
      (stepLinkComplex 3 2 0 4).oneSkeleton.Adj x z ∧ intL1Dist x.1 y.1 = 3 ∧
      (∀ l ∈ ({0, 1, 2} : Finset (Fin 3)), |y.1 l| = |x.1 l| - 1) ∧
      |z.1 0| < |x.1 0| ∧ |z.1 1| < |x.1 1| ∧ intL1Dist z.1 y.1 ≤ 4 - 1 :=
  ⟨⟨![1, 1, 2], mem_stepLink_dec 2⟩, ⟨![0, 0, 1], mem_stepLink_dec 2⟩,
    ⟨![0, 0, 2], mem_stepLink_dec 2⟩,
    oneSkeleton_stepLinkComplex_adj.mpr ⟨by decide, by decide⟩,
    by decide, by decide, by decide, by decide, by decide⟩

/-- Boundary witness at `r = 2`: no `x, y ∈ stepLinkSet n m δ 2` and distinct `i, j, k` can
satisfy `|y l| = |x l| - 1` for `l ∈ {i, j, k}` (since `‖x‖₁ ≤ 2`). -/
theorem threevertex_r2_vacuous_boundary {n m : ℕ} {δ : Fin n → ℤ}
    (x y : stepLinkSet n m δ 2) {i j k : Fin n} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    ¬ ∀ l ∈ ({i, j, k} : Finset (Fin n)), |y.1 l| = |x.1 l| - 1 := by
  intro hy
  have hge : ∀ l ∈ ({i, j, k} : Finset (Fin n)), 1 ≤ (x.1 l).natAbs := fun l hl ↦ by
    have := hy l hl; simp only [← Int.natCast_natAbs] at this; omega
  have hsum : ∑ l ∈ ({i, j, k} : Finset (Fin n)), (x.1 l).natAbs ≤ intL1Norm x.1 :=
    Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  rw [sum_triple (fun l ↦ (x.1 l).natAbs) hij hik hjk] at hsum
  have := hge i (by simp); have := hge j (by simp); have := hge k (by simp)
  have := (mem_stepLinkSet_iff.mp x.2).2.2; omega

/-- Counterexamples showing all three parts of the three-coordinate distance bound fail without
`d(x, y) = 3`. -/
theorem threevertex_counterexamples :
    (∃ (δ : Fin 4 → ℤ) (x y z : stepLinkSet 4 4 δ 4) (i j k : Fin 4),
      δ ∈ gridBoxSet 4 4 ∧ i ≠ j ∧ i ≠ k ∧ j ≠ k ∧
      (stepLinkComplex 4 4 δ 4).oneSkeleton.Adj x z ∧
      (∀ l ∈ ({i, j, k} : Finset (Fin 4)), |y.1 l| = |x.1 l| - 1) ∧
      (∀ s, s ∉ ({i, j, k} : Finset (Fin 4)) → y.1 s = x.1 s) ∧
      |z.1 i| < |x.1 i| ∧ |z.1 j| < |x.1 j| ∧ ¬ intL1Dist z.1 y.1 ≤ 4 - 1) ∧
    (∃ (δ : Fin 5 → ℤ) (x y z : stepLinkSet 5 6 δ 6) (i j k : Fin 5),
      δ ∈ gridBoxSet 5 6 ∧ i ≠ j ∧ i ≠ k ∧ j ≠ k ∧
      (stepLinkComplex 5 6 δ 6).oneSkeleton.Adj x z ∧
      (∀ l ∈ ({i, j, k} : Finset (Fin 5)), |y.1 l| = |x.1 l| - 1) ∧
      (∀ s, s ∉ ({i, j, k} : Finset (Fin 5)) → y.1 s = x.1 s) ∧
      |z.1 k| < |x.1 k| ∧ |x.1 i| ≤ |z.1 i| ∧ intSgn (z.1 i * x.1 i) = -1 ∧
      ¬ intL1Dist z.1 y.1 ≤ 6) ∧
    (∃ (δ : Fin 5 → ℤ) (x y z : stepLinkSet 5 6 δ 6) (i j k : Fin 5),
      δ ∈ gridBoxSet 5 6 ∧ i ≠ j ∧ i ≠ k ∧ j ≠ k ∧
      (stepLinkComplex 5 6 δ 6).oneSkeleton.Adj x z ∧
      (∀ l ∈ ({i, j, k} : Finset (Fin 5)), |y.1 l| = |x.1 l| - 1) ∧
      (∀ s, s ∉ ({i, j, k} : Finset (Fin 5)) → y.1 s = x.1 s) ∧
      (∀ l ∈ ({i, j, k} : Finset (Fin 5)), |x.1 l| ≤ |z.1 l|) ∧
      2 ≤ (({i, j, k} : Finset (Fin 5)).filter fun s ↦ intSgn (z.1 s * x.1 s) = -1).card ∧
      ¬ intL1Dist z.1 y.1 ≤ 6) :=
  ⟨⟨fun _ ↦ 2, ⟨![-2, 1, 1, 0], mem_stepLink_dec 2⟩, ⟨![1, 0, 0, 0], mem_stepLink_dec 0⟩,
    ⟨![-1, 0, 2, 0], mem_stepLink_dec 2⟩, 0, 1, 2, mem_gridBoxSet_iff.mpr (by decide),
    by decide, by decide, by decide, oneSkeleton_stepLinkComplex_adj.mpr ⟨by decide, by decide⟩,
    by decide, by decide, by decide, by decide, by decide⟩,
   ⟨fun _ ↦ 3, ⟨![-1, 1, 2, 1, 1], mem_stepLink_dec 4⟩, ⟨![0, 0, -1, 1, 1], mem_stepLink_dec 4⟩,
    ⟨![2, 2, 1, 0, 1], mem_stepLink_dec 4⟩, 0, 1, 2, mem_gridBoxSet_iff.mpr (by decide),
    by decide, by decide, by decide, oneSkeleton_stepLinkComplex_adj.mpr ⟨by decide, by decide⟩,
    by decide, by decide, by decide, by decide, by rw [intSgn_mul_eq_neg_one_iff]; decide,
    by decide⟩,
   ⟨fun _ ↦ 3, ⟨![1, 1, 2, -1, 1], mem_stepLink_dec 4⟩, ⟨![0, 0, -1, -1, 1], mem_stepLink_dec 4⟩,
    ⟨![-1, -1, 2, 1, 1], mem_stepLink_dec 4⟩, 0, 1, 2, mem_gridBoxSet_iff.mpr (by decide),
    by decide, by decide, by decide, oneSkeleton_stepLinkComplex_adj.mpr ⟨by decide, by decide⟩,
    by decide, by decide, by decide, by simp only [intSgn_mul_eq_neg_one_iff]; decide, by decide⟩⟩

/-! ### 2. Lemma 3.8 (`sumofthree`): Reducing `ltHalfFloorSet` to `tripleBoundSet` -/

/-- Arithmetic characterization of `ltHalfFloorSet n m δ r \ tripleBoundSet n m δ r`:
any `3`-element subset with coordinate-abs sum `≥ r - 1` forces `r = 4` or `r = 7`, exact sum
`r - 1`, and `|z l| = ⌊r/2⌋ - 1` on all three coordinates. -/
theorem sumofthree_arith {n m r : ℕ} {δ : Fin n → ℤ} {z : stepLinkSet n m δ r}
    (hz : z ∈ ltHalfFloorSet n m δ r) {S : Finset (Fin n)} (hS : S.card = 3)
    (hsum : (r : ℤ) - 1 ≤ ∑ l ∈ S, |z.1 l|) :
    (r = 4 ∨ r = 7) ∧ ∑ l ∈ S, |z.1 l| = (r : ℤ) - 1 ∧
      ∀ l ∈ S, |z.1 l| = (halfFloor r : ℤ) - 1 := by
  obtain ⟨i, j, k, hij, hik, hjk, rfl⟩ := Finset.card_eq_three.mp hS
  obtain ⟨hlt, hpair⟩ := mem_ltHalfFloorSet_iff.mp hz
  have hi := hlt i; have hj := hlt j; have hk := hlt k
  have hij_le := hpair i j hij; have hik_le := hpair i k hik; have hjk_le := hpair j k hjk
  have hf_add := halfFloor_add_halfCeil r
  have hf_le := halfFloor_le_halfCeil r; have hc_le := two_mul_halfCeil_le r
  rw [sum_triple (fun l ↦ |z.1 l|) hij hik hjk] at hsum ⊢
  simp only [← Int.natCast_natAbs] at hi hj hk hij_le hik_le hjk_le hsum ⊢
  refine ⟨by omega, by omega, fun l hl ↦ ?_⟩
  rcases Finset.mem_insert.mp hl with rfl | hl <;>
    [omega; (rcases Finset.mem_insert.mp hl with rfl | hl <;>
      [omega; (rw [Finset.mem_singleton.mp hl]; omega)])]

/-- Outside `r = 4` and `r = 7`, `ltHalfFloorSet` coincides with `tripleBoundSet`. -/
theorem ltHalfFloorSet_eq_tripleBoundSet_of_ne {n m r : ℕ} {δ : Fin n → ℤ}
    (h4 : r ≠ 4) (h7 : r ≠ 7) : ltHalfFloorSet n m δ r = tripleBoundSet n m δ r := by
  refine Set.Subset.antisymm (fun z hz ↦ mem_tripleBoundSet_iff.mpr ⟨hz, fun S hS ↦ ?_⟩)
    (tripleBoundSet_subset_ltHalfFloorSet n m δ r)
  by_contra hnot; push Not at hnot
  rcases (sumofthree_arith hz hS hnot).1 with rfl | rfl <;> contradiction

private lemma intAxisPoint_mem_tripleBoundSet_four {m : ℕ} {δ : Fin 4 → ℤ}
    (hδ : δ ∈ gridBoxSet 4 m) {i : Fin 4} (hi_bound : δ i + 1 ≤ (m : ℤ)) :
    intAxisPoint 4 i 1 ∈ stepLinkSet 4 m δ 4 ∧
      ∀ hmem : intAxisPoint 4 i 1 ∈ stepLinkSet 4 m δ 4,
        (⟨intAxisPoint 4 i 1, hmem⟩ : stepLinkSet 4 m δ 4) ∈ tripleBoundSet 4 m δ 4 := by
  have hmem := mem_stepLinkSet_of_bounds (n := 4) (m := m) (r := 4) (δ := δ)
    (x := intAxisPoint 4 i 1)
    (fun j ↦ by have := mem_gridBoxSet_iff.mp hδ j; simp only [intAxisPoint_apply]
                split_ifs with hji <;> [subst hji; skip] <;> omega)
    i (by simp) (fun j hj ↦ by simp [hj.ne']) (by simp [intL1Norm_intAxisPoint])
  refine ⟨hmem, fun _ ↦ mem_tripleBoundSet_iff.mpr ⟨mem_ltHalfFloorSet_iff.mpr ⟨?_, ?_⟩, ?_⟩⟩
  · intro j; rw [halfFloor_def]; by_cases hji : j = i <;> simp [hji]
  · intro j k _; rw [halfCeil_def]
    by_cases hji : j = i <;> by_cases hki : k = i <;> simp [hji, hki]
  · intro S _; have hle := sum_le_intL1Norm_cast (intAxisPoint 4 i 1) S
    rw [intL1Norm_intAxisPoint] at hle; norm_num at hle ⊢; omega

private lemma dist_intAxisPoint_four_le {m : ℕ} {δ : Fin 4 → ℤ} {w : stepLinkSet 4 m δ 4}
    (hw : w ∈ ltHalfFloorSet 4 m δ 4) {k : Fin 4} (hwk : 0 ≤ w.1 k) :
    intL1Dist (intAxisPoint 4 k 1) w.1 ≤ 4 := by
  have hlt := (mem_ltHalfFloorSet_iff.mp hw).1
  have hf : halfFloor 4 = 2 := by rw [halfFloor_def]
  have hcast : (intL1Dist (intAxisPoint 4 k 1) w.1 : ℤ) ≤ ∑ _j : Fin 4, (1 : ℤ) := by
    rw [natCast_intL1Dist]; refine Finset.sum_le_sum fun j _ ↦ ?_
    have hwj := hlt j; simp only [intAxisPoint_apply, ← Int.natCast_natAbs, hf] at hwj ⊢
    by_cases hjk : j = k
    · subst hjk; simp only [↓reduceIte]; omega
    · simp only [hjk, ↓reduceIte]; omega
  norm_num at hcast; exact_mod_cast hcast

/-- Case `r = 4` (`n = 4`) of the triple-sum reduction when some vertex in `ltHalfFloorSet 4 m δ 4`
has positive last coordinate: `intAxisPoint 4 3 1` lies in `tripleBoundSet 4 m δ 4` and dominates
every vertex of `ltHalfFloorSet 4 m δ 4`. -/
theorem sumofthree_r4_of_exists_last_pos {m : ℕ} {δ : Fin 4 → ℤ} (hδ : δ ∈ gridBoxSet 4 m)
    (hex : ∃ a ∈ ltHalfFloorSet 4 m δ 4, 0 < a.1 3) :
    ∃ y ∈ tripleBoundSet 4 m δ 4,
      y.1 = intAxisPoint 4 3 1 ∧ ∀ w ∈ ltHalfFloorSet 4 m δ 4, intL1Dist y.1 w.1 ≤ 4 := by
  obtain ⟨a, _, ha3⟩ := hex
  have haδ := (mem_gridBoxSet_iff.mp (mem_stepLinkSet_iff.mp a.2).1 3).2
  have hspec := intAxisPoint_mem_tripleBoundSet_four hδ
    (by simp only [Pi.add_apply] at haδ; omega : δ 3 + 1 ≤ (m : ℤ))
  exact ⟨⟨intAxisPoint 4 3 1, hspec.1⟩, hspec.2 hspec.1, rfl, fun w hw ↦
    dist_intAxisPoint_four_le hw
      (last_coord_nonneg_of_antiLexLt_zero (mem_stepLinkSet_iff.mp w.2).2.1 (by decide))⟩

/-- Case `r = 4` (`n = 4`) of the triple-sum reduction when no vertex in `ltHalfFloorSet 4 m δ 4`
has positive last coordinate: `intAxisPoint 4 2 1` lies in `tripleBoundSet 4 m δ 4` and dominates
every vertex of `ltHalfFloorSet 4 m δ 4`. -/
theorem sumofthree_r4_of_not_exists_last_pos {m : ℕ} {δ : Fin 4 → ℤ} (hδ : δ ∈ gridBoxSet 4 m)
    (hno : ¬ ∃ a ∈ ltHalfFloorSet 4 m δ 4, 0 < a.1 3)
    {z : stepLinkSet 4 m δ 4} (hz : z ∈ ltHalfFloorSet 4 m δ 4)
    (hz_not : z ∉ tripleBoundSet 4 m δ 4) :
    ∃ y ∈ tripleBoundSet 4 m δ 4,
      y.1 = intAxisPoint 4 2 1 ∧ ∀ w ∈ ltHalfFloorSet 4 m δ 4, intL1Dist y.1 w.1 ≤ 4 := by
  have hzw0 : ∀ w ∈ ltHalfFloorSet 4 m δ 4, w.1 3 = 0 := fun w hw ↦ le_antisymm
    (not_lt.mp fun hp ↦ hno ⟨w, hw, hp⟩)
    (last_coord_nonneg_of_antiLexLt_zero (mem_stepLinkSet_iff.mp w.2).2.1 (by decide))
  obtain ⟨S, hS, hsum⟩ : ∃ S : Finset (Fin 4), S.card = 3 ∧ (3 : ℤ) ≤ ∑ l ∈ S, |z.1 l| := by
    by_contra hall; push Not at hall
    exact hz_not (mem_tripleBoundSet_iff.mpr ⟨hz, fun S hS ↦ by simpa using hall S hS⟩)
  have hS3 : 3 ∉ S := fun h3 ↦ by
    obtain ⟨a, b, hab, hEq⟩ := Finset.card_eq_two.mp (by rw [Finset.card_erase_of_mem h3, hS])
    have hsum_eq : ∑ l ∈ S, |z.1 l| = |z.1 a| + |z.1 b| := by
      rw [← Finset.add_sum_erase S (fun l ↦ |z.1 l|) h3, hEq, Finset.sum_pair hab,
        hzw0 z hz, abs_zero, zero_add]
    have hceil := (mem_ltHalfFloorSet_iff.mp hz).2 a b hab; rw [halfCeil_def] at hceil; omega
  have hS_eq : S = {0, 1, 2} := Finset.eq_of_subset_of_card_le
    (fun l hl ↦ by have : l ≠ 3 := fun he ↦ hS3 (he ▸ hl); fin_cases l <;> simp_all) (by simp [hS])
  have hz2_abs : |z.1 2| = 1 := by
    have ha := (sumofthree_arith hz hS (by simpa using hsum)).2.2 2 (by simp [hS_eq])
    rw [halfFloor_def] at ha; simpa using ha
  have hz2_pos : 0 < z.1 2 := pos_of_antiLexLt_zero_of_forall_gt_eq_zero
    (mem_stepLinkSet_iff.mp z.2).2.1 (fun h0 ↦ by simp [h0] at hz2_abs)
    (fun j hj ↦ by have : j = 3 := Fin.ext (by omega); subst this; exact hzw0 z hz)
  have hz2_grid := (mem_gridBoxSet_iff.mp (mem_stepLinkSet_iff.mp z.2).1 2).2
  have hspec := intAxisPoint_mem_tripleBoundSet_four hδ
    (by simp only [Pi.add_apply, ← Int.natCast_natAbs] at hz2_grid hz2_abs; omega :
      δ 2 + 1 ≤ (m : ℤ))
  refine ⟨⟨intAxisPoint 4 2 1, hspec.1⟩, hspec.2 hspec.1, rfl, fun w hw ↦
    dist_intAxisPoint_four_le hw ?_⟩
  rcases eq_or_ne (w.1 2) 0 with h0 | hne
  · exact h0.ge
  · exact (pos_of_antiLexLt_zero_of_forall_gt_eq_zero (mem_stepLinkSet_iff.mp w.2).2.1 hne
      fun j hj ↦ by have : j = 3 := Fin.ext (by omega); subst this; exact hzw0 w hw).le

/-- Unified `r = 4` (`n = 4`) domination step for the triple-sum reduction. -/
theorem sumofthree_r4_closedNeighborhood_subset {m : ℕ} {δ : Fin 4 → ℤ}
    (hδ : δ ∈ gridBoxSet 4 m) {z : stepLinkSet 4 m δ 4} (hz : z ∈ ltHalfFloorSet 4 m δ 4)
    (hz_not : z ∉ tripleBoundSet 4 m δ 4) :
    ∃ y ∈ tripleBoundSet 4 m δ 4, ∀ w ∈ ltHalfFloorSet 4 m δ 4, intL1Dist y.1 w.1 ≤ 4 := by
  by_cases hex : ∃ a ∈ ltHalfFloorSet 4 m δ 4, 0 < a.1 3
  · obtain ⟨y, hy, _, hdist⟩ := sumofthree_r4_of_exists_last_pos hδ hex; exact ⟨y, hy, hdist⟩
  · obtain ⟨y, hy, _, hdist⟩ := sumofthree_r4_of_not_exists_last_pos hδ hex hz hz_not
    exact ⟨y, hy, hdist⟩

/-- Domination step in case `r = 7` of the triple-sum reduction: if `z ∈ ltHalfFloorSet` has
distinct `i, j, k` with `|z i| + |z j| + |z k| ≥ 6`, then `|z i| = |z j| = |z k| = 2`,
`shrinkTowardZero z {i, j, k}` lies in `tripleBoundSet n m δ 7`, and dominates `z`. -/
theorem claim_sumofthree_r7_closedNeighborhood_subset {n m : ℕ} {δ : Fin n → ℤ}
    (hδ : δ ∈ gridBoxSet n m) {z : stepLinkSet n m δ 7} (hz : z ∈ ltHalfFloorSet n m δ 7)
    {i j k : Fin n} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hsum : 6 ≤ |z.1 i| + |z.1 j| + |z.1 k|) :
    (|z.1 i| = 2 ∧ |z.1 j| = 2 ∧ |z.1 k| = 2) ∧
      antiLexLt 0 (shrinkTowardZero z.1 {i, j, k}) ∧
      ∃ y ∈ tripleBoundSet n m δ 7, y.1 = shrinkTowardZero z.1 {i, j, k} ∧
        ∀ w ∈ ltHalfFloorSet n m δ 7, intL1Dist z.1 w.1 ≤ 7 → intL1Dist w.1 y.1 ≤ 7 := by
  let S : Finset (Fin n) := {i, j, k}
  have hS : S.card = 3 := by simp [S, hij, hik, hjk]
  have har := sumofthree_arith hz hS (by rw [sum_triple (fun l ↦ |z.1 l|) hij hik hjk]; omega)
  have hf7 : halfFloor 7 = 3 := by rw [halfFloor_def]
  have hz_eq2 : ∀ l ∈ S, |z.1 l| = 2 := fun l hl ↦ by have := har.2.2 l hl; omega
  have hz0 : ∀ l ∈ S, z.1 l ≠ 0 := fun l hl ↦ abs_pos.mp (by have := hz_eq2 l hl; omega)
  obtain ⟨s₀, hs₀_pos, hs₀_gt⟩ := antiLexLt_zero_iff.mp (mem_stepLinkSet_iff.mp z.2).2.1
  have hpos : antiLexLt 0 (shrinkTowardZero z.1 S) := by
    by_cases hs : s₀ ∈ S
    · have h2 := hz_eq2 s₀ hs; rw [abs_of_pos hs₀_pos] at h2
      exact antiLexLt_zero_shrinkTowardZero_of_two_le S (by omega) hs₀_gt
    · exact antiLexLt_zero_shrinkTowardZero_of_notMem hs₀_pos hs hs₀_gt
  have hnorm_lam : intL1Norm (shrinkTowardZero z.1 S) ≤ 4 := by
    rw [intL1Norm_shrinkTowardZero, Finset.filter_true_of_mem hz0, hS]
    have := (mem_stepLinkSet_iff.mp z.2).2.2; omega
  refine ⟨⟨hz_eq2 i (by simp [S]), hz_eq2 j (by simp [S]), hz_eq2 k (by simp [S])⟩,
    hpos, ⟨shrinkTowardZero z.1 S, shrinkTowardZero_mem_stepLinkSet hδ z.2 hpos⟩,
    mem_tripleBoundSet_iff.mpr ⟨shrinkTowardZero_mem_ltHalfFloorSet hδ hz S hpos, fun T _ ↦ by
      have hle := sum_le_intL1Norm_cast (shrinkTowardZero z.1 S) T; dsimp only; omega⟩,
    rfl, fun w hw hzw ↦ ?_⟩
  let G := S.filter fun l ↦ |w.1 l| < |z.1 l| ∨ intSgn (w.1 l * z.1 l) = -1
  by_cases hG2 : 2 ≤ G.card
  · exact (threevertex_shrinkTowardZero hS hzw hG2).trans (Nat.sub_le 7 1)
  · obtain ⟨a, haS, ha_out⟩ :=
      exists_erase_disjoint_of_card_filter_le_one (by omega : 0 < S.card) hG2
    have hw_eq_z : ∀ l ∈ S.erase a, w.1 l = z.1 l := fun l hl ↦ by
      have hlS := (Finset.mem_erase.mp hl).2; have hnot := ha_out l hl; rw [not_or] at hnot
      have hw3 := (mem_ltHalfFloorSet_iff.mp hw).1 l; have hzl := hz_eq2 l hlS
      exact eq_of_abs_eq_of_intSgn_ne_neg_one (by rw [hf7] at hw3; omega) hnot.2
    have ha_lam : |w.1 a - shrinkTowardZero z.1 S a| ≤ |w.1 a| + 1 := by
      have := abs_sub (w.1 a) (shrinkTowardZero z.1 S a)
      have hza := hz_eq2 a haS; have hza0 := hz0 a haS
      have : |shrinkTowardZero z.1 S a| = 1 := by
        rw [abs_shrinkTowardZero_apply, ite_eq_left_iff.mpr fun h ↦ absurd ⟨haS, hza0⟩ h, hza]
        norm_num
      omega
    have h_er_d : ∑ l ∈ S.erase a, |w.1 l - shrinkTowardZero z.1 S l| = 2 := by
      have h1 : ∀ l ∈ S.erase a, |w.1 l - shrinkTowardZero z.1 S l| = 1 := fun l hl ↦ by
        have hlS := (Finset.mem_erase.mp hl).2; have hzl := hz_eq2 l hlS; rw [hw_eq_z l hl]
        simp only [shrinkTowardZero_apply, hlS, ↓reduceIte, ← Int.natCast_natAbs] at hzl ⊢
        split_ifs <;> omega
      rw [Finset.sum_congr rfl h1, Finset.sum_const, Finset.card_erase_of_mem haS, hS]; norm_num
    have h_er_w : ∑ l ∈ S.erase a, |w.1 l| = 4 := by
      rw [Finset.sum_congr rfl fun l hl ↦ hw_eq_z l hl ▸ hz_eq2 l (Finset.mem_erase.mp hl).2,
        Finset.sum_const, Finset.card_erase_of_mem haS, hS]; norm_num
    have hznorm : ∑ l ∈ Finset.univ \ S, |z.1 l| ≤ 1 := by
      have := sum_add_compl_eq_intL1Norm z.1 S
      have : (intL1Norm z.1 : ℤ) ≤ 7 := by exact_mod_cast (mem_stepLinkSet_iff.mp z.2).2.2
      rw [har.2.1] at *; omega
    have hwnorm : |w.1 a| + ∑ l ∈ Finset.univ \ S, |w.1 l| ≤ 3 := by
      have h1 := sum_add_compl_eq_intL1Norm w.1 S
      rw [← Finset.add_sum_erase S (fun l ↦ |w.1 l|) haS, h_er_w] at h1
      have : (intL1Norm w.1 : ℤ) ≤ 7 := by exact_mod_cast (mem_stepLinkSet_iff.mp w.2).2.2
      omega
    have hout_lam : ∑ l ∈ Finset.univ \ S, |w.1 l - shrinkTowardZero z.1 S l| ≤
        ∑ l ∈ Finset.univ \ S, |w.1 l| + ∑ l ∈ Finset.univ \ S, |z.1 l| := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun l hl ↦ by
        rw [shrinkTowardZero_apply_of_notMem z.1 (Finset.mem_sdiff.mp hl).2]
        exact abs_sub (w.1 l) (z.1 l)
    exact_mod_cast (show (intL1Dist w.1 (shrinkTowardZero z.1 S) : ℤ) ≤ 7 by
      rw [← sum_add_compl_eq_intL1Dist w.1 (shrinkTowardZero z.1 S) S,
        ← Finset.add_sum_erase S (fun l ↦ |w.1 l - shrinkTowardZero z.1 S l|) haS, h_er_d]
      omega)

/-- For `4 ≤ n ≤ r`, restricting `stepLinkComplex n m δ r` from `ltHalfFloorSet` to
`tripleBoundSet` preserves homotopy type. -/
theorem homotopyEquiv_ltHalfFloorSet_tripleBoundSet {n m r : ℕ} {δ : Fin n → ℤ}
    (hn : 4 ≤ n) (hnr : n ≤ r) (hδ : δ ∈ gridBoxSet n m) :
    Nonempty (((stepLinkComplex n m δ r).restrict (ltHalfFloorSet n m δ r)).Realization ≃ₕ
      ((stepLinkComplex n m δ r).restrict (tripleBoundSet n m δ r)).Realization) := by
  have : Finite (stepLinkSet n m δ r) := (finite_stepLinkSet n m δ r).to_subtype
  have hflag := isFlag_stepLinkComplex n m δ r
  refine hflag.nonempty_homotopyEquiv_restrict_of_closedNeighborhood_subset
    (tripleBoundSet_subset_ltHalfFloorSet n m δ r)
    (Set.toFinite (ltHalfFloorSet n m δ r \ tripleBoundSet n m δ r)) fun z hz hz_not ↦ ?_
  obtain ⟨S, hS, hsum⟩ : ∃ S : Finset (Fin n), S.card = 3 ∧ (r : ℤ) - 1 ≤ ∑ l ∈ S, |z.1 l| := by
    by_contra hall; push Not at hall
    exact hz_not (mem_tripleBoundSet_iff.mpr ⟨hz, fun S hS ↦ by simpa using hall S hS⟩)
  rcases (sumofthree_arith hz hS hsum).1 with rfl | rfl
  · have hn4 : n = 4 := by omega
    subst hn4
    obtain ⟨y, hy, hdist⟩ := sumofthree_r4_closedNeighborhood_subset hδ hz hz_not
    exact adj_or_eq_of_dom hy fun w hw _ ↦ by rw [intL1Dist_comm]; exact hdist w hw
  · obtain ⟨i, j, k, hij, hik, hjk, hS_eq⟩ := Finset.card_eq_three.mp hS
    have hsum' : 6 ≤ |z.1 i| + |z.1 j| + |z.1 k| := by
      subst hS_eq; rw [sum_triple (fun l ↦ |z.1 l|) hij hik hjk] at hsum; omega
    obtain ⟨_, _, y, hy, _, hdom⟩ :=
      claim_sumofthree_r7_closedNeighborhood_subset hδ hz hij hik hjk hsum'
    exact adj_or_eq_of_dom hy hdom

/-! ### 3. Lemma 3.10 (`fourvertex`) -/

/-- Vector form of four-coordinate distance contraction: shrinking four coordinates toward zero
does not increase distance to `z` when at least two coordinates decrease in magnitude or have
opposite sign. -/
theorem fourvertex_shrinkTowardZero {n r : ℕ} {x z : Fin n → ℤ} {S : Finset (Fin n)}
    (hS : S.card = 4) (hdist : intL1Dist x z ≤ r)
    (hgood : 2 ≤ (S.filter fun t ↦ |z t| < |x t| ∨ intSgn (z t * x t) = -1).card) :
    intL1Dist z (shrinkTowardZero x S) ≤ r := by
  have h := intL1Dist_shrinkTowardZero_add_two_mul_card_le x z S
  rw [intL1Dist_comm] at hdist; rw [hS] at h; omega

private lemma fourvertex_aux {n m r : ℕ} {δ : Fin n → ℤ}
    {Δ : AbstractSimplicialComplex (stepLinkSet n m δ r)} (hΔ : Δ ≤ stepLinkComplex n m δ r)
    {x y z : stepLinkSet n m δ r} (hxz : Δ.oneSkeleton.Adj x z) (hdist : intL1Dist x.1 y.1 = 4)
    {S : Finset (Fin n)} (hS : S.card = 4) (hy_in : ∀ t ∈ S, |y.1 t| = |x.1 t| - 1)
    (hy_out : ∀ s : Fin n, s ∉ S → y.1 s = x.1 s)
    (hgood : 2 ≤ (S.filter fun t ↦ |z.1 t| < |x.1 t| ∨ intSgn (z.1 t * x.1 t) = -1).card) :
    intL1Dist z.1 y.1 ≤ r := by
  rw [eq_shrinkTowardZero_of_abs_sub_one_of_intL1Dist_eq_card hy_in hy_out (hdist.trans hS.symm)]
  exact fourvertex_shrinkTowardZero hS (intL1Dist_le_of_le_stepLinkComplex_adj hΔ hxz) hgood

/-- Four-coordinate distance bound (with `d(x, y) = 4`) when at least two coordinates of `S`
strictly decrease in magnitude. -/
theorem fourvertex_i {n m r : ℕ} {δ : Fin n → ℤ}
    {Δ : AbstractSimplicialComplex (stepLinkSet n m δ r)} (hΔ : Δ ≤ stepLinkComplex n m δ r)
    {x y z : stepLinkSet n m δ r} (hxz : Δ.oneSkeleton.Adj x z)
    (hdist : intL1Dist x.1 y.1 = 4) {S : Finset (Fin n)} (hS : S.card = 4)
    (hy_in : ∀ t ∈ S, |y.1 t| = |x.1 t| - 1) (hy_out : ∀ s : Fin n, s ∉ S → y.1 s = x.1 s)
    (hcard : 2 ≤ (S.filter fun t ↦ |z.1 t| < |x.1 t|).card) : intL1Dist z.1 y.1 ≤ r :=
  fourvertex_aux hΔ hxz hdist hS hy_in hy_out
    (hcard.trans (Finset.card_le_card fun t ht ↦ by
      simp only [Finset.mem_filter] at ht ⊢; exact ⟨ht.1, Or.inl ht.2⟩))

/-- Four-coordinate distance bound (with `d(x, y) = 4`) under one strict magnitude decrease and
one opposite-sign coordinate in `S`. -/
theorem fourvertex_ii {n m r : ℕ} {δ : Fin n → ℤ}
    {Δ : AbstractSimplicialComplex (stepLinkSet n m δ r)} (hΔ : Δ ≤ stepLinkComplex n m δ r)
    {x y z : stepLinkSet n m δ r} (hxz : Δ.oneSkeleton.Adj x z)
    (hdist : intL1Dist x.1 y.1 = 4) {S : Finset (Fin n)} (hS : S.card = 4)
    (hy_in : ∀ t ∈ S, |y.1 t| = |x.1 t| - 1) (hy_out : ∀ s : Fin n, s ∉ S → y.1 s = x.1 s)
    {s t : Fin n} (hs : s ∈ S) (ht : t ∈ S) (hst : t ≠ s) (hzs : |z.1 s| < |x.1 s|)
    (hsgn : intSgn (z.1 t * x.1 t) = -1) :
    intL1Dist z.1 y.1 ≤ r := by
  refine fourvertex_aux hΔ hxz hdist hS hy_in hy_out ?_
  have hsub : {s, t} ⊆ S.filter fun u ↦ |z.1 u| < |x.1 u| ∨ intSgn (z.1 u * x.1 u) = -1 :=
    fun u hu ↦ (Finset.mem_insert.mp hu).elim
      (fun he ↦ he ▸ Finset.mem_filter.mpr ⟨hs, Or.inl hzs⟩)
      (fun he ↦ (Finset.mem_singleton.mp he) ▸ Finset.mem_filter.mpr ⟨ht, Or.inr hsgn⟩)
  simpa only [Finset.card_pair hst.symm] using Finset.card_le_card hsub

/-- Four-coordinate distance bound (with `d(x, y) = 4`) under at least two opposite-sign
coordinates in `S`. -/
theorem fourvertex_iii {n m r : ℕ} {δ : Fin n → ℤ}
    {Δ : AbstractSimplicialComplex (stepLinkSet n m δ r)} (hΔ : Δ ≤ stepLinkComplex n m δ r)
    {x y z : stepLinkSet n m δ r} (hxz : Δ.oneSkeleton.Adj x z)
    (hdist : intL1Dist x.1 y.1 = 4) {S : Finset (Fin n)} (hS : S.card = 4)
    (hy_in : ∀ t ∈ S, |y.1 t| = |x.1 t| - 1) (hy_out : ∀ s : Fin n, s ∉ S → y.1 s = x.1 s)
    (hcard : 2 ≤ (S.filter fun t ↦ intSgn (z.1 t * x.1 t) = -1).card) :
    intL1Dist z.1 y.1 ≤ r :=
  fourvertex_aux hΔ hxz hdist hS hy_in hy_out
    (hcard.trans (Finset.card_le_card fun t ht ↦ by
      simp only [Finset.mem_filter] at ht ⊢; exact ⟨ht.1, Or.inr ht.2⟩))

/-- Non-vacuous witness of the four-coordinate distance bound at `r = 5` (with `0 ≺ y`). -/
theorem fourvertex_r5_nonempty_witness :
    ∃ x y z : stepLinkSet 4 2 0 5,
      (stepLinkComplex 4 2 0 5).oneSkeleton.Adj x z ∧ intL1Dist x.1 y.1 = 4 ∧
      (∀ t ∈ (Finset.univ : Finset (Fin 4)), |y.1 t| = |x.1 t| - 1) ∧
      2 ≤ ((Finset.univ : Finset (Fin 4)).filter fun t ↦ |z.1 t| < |x.1 t|).card ∧
      intL1Dist z.1 y.1 ≤ 5 :=
  ⟨⟨![1, 1, 1, 2], mem_stepLink_dec 3⟩, ⟨![0, 0, 0, 1], mem_stepLink_dec 3⟩,
    ⟨![0, 0, 1, 2], mem_stepLink_dec 3⟩,
    oneSkeleton_stepLinkComplex_adj.mpr ⟨by decide, by decide⟩,
    by decide, by decide, by decide, by decide⟩

/-- Counterexamples showing all three parts of the four-coordinate distance bound fail without
`d(x, y) = 4`. -/
theorem fourvertex_counterexamples :
    (∃ (δ : Fin 4 → ℤ) (x y z : stepLinkSet 4 6 δ 5),
      δ ∈ gridBoxSet 4 6 ∧ (stepLinkComplex 4 6 δ 5).oneSkeleton.Adj x z ∧
      (∀ t ∈ (Finset.univ : Finset (Fin 4)), |y.1 t| = |x.1 t| - 1) ∧
      2 ≤ ((Finset.univ : Finset (Fin 4)).filter fun t ↦ |z.1 t| < |x.1 t|).card ∧
      ¬ intL1Dist z.1 y.1 ≤ 5) ∧
    (∃ (δ : Fin 5 → ℤ) (x y z : stepLinkSet 5 6 δ 7),
      let S : Finset (Fin 5) := {0, 1, 2, 3}
      δ ∈ gridBoxSet 5 6 ∧ (stepLinkComplex 5 6 δ 7).oneSkeleton.Adj x z ∧
      (∀ t ∈ S, |y.1 t| = |x.1 t| - 1) ∧ (∀ s ∉ S, y.1 s = x.1 s) ∧
      |z.1 0| < |x.1 0| ∧ |x.1 3| ≤ |z.1 3| ∧ intSgn (z.1 3 * x.1 3) = -1 ∧
      ¬ intL1Dist z.1 y.1 ≤ 7) ∧
    (∃ (δ : Fin 5 → ℤ) (x y z : stepLinkSet 5 6 δ 7),
      let S : Finset (Fin 5) := {0, 1, 2, 3}
      δ ∈ gridBoxSet 5 6 ∧ (stepLinkComplex 5 6 δ 7).oneSkeleton.Adj x z ∧
      (∀ t ∈ S, |y.1 t| = |x.1 t| - 1) ∧ (∀ s ∉ S, y.1 s = x.1 s) ∧
      (∀ t ∈ S, |x.1 t| ≤ |z.1 t|) ∧
      2 ≤ (S.filter fun t ↦ intSgn (z.1 t * x.1 t) = -1).card ∧
      ¬ intL1Dist z.1 y.1 ≤ 7) :=
  ⟨⟨fun _ ↦ 3, ⟨![-2, 1, 1, 1], mem_stepLink_dec 3⟩, ⟨![1, 0, 0, 0], mem_stepLink_dec 0⟩,
    ⟨![-1, 0, 3, 1], mem_stepLink_dec 3⟩, mem_gridBoxSet_iff.mpr (by decide),
    oneSkeleton_stepLinkComplex_adj.mpr ⟨by decide, by decide⟩, by decide, by decide, by decide⟩,
   ⟨fun _ ↦ 3, ⟨![1, -2, -2, 1, 1], mem_stepLink_dec 4⟩, ⟨![0, 1, 1, 0, 1], mem_stepLink_dec 4⟩,
    ⟨![0, -2, -1, -2, 2], mem_stepLink_dec 4⟩, mem_gridBoxSet_iff.mpr (by decide),
    oneSkeleton_stepLinkComplex_adj.mpr ⟨by decide, by decide⟩, by decide, by decide, by decide,
    by decide, by rw [intSgn_mul_eq_neg_one_iff]; decide, by decide⟩,
   ⟨fun _ ↦ 3, ⟨![1, 1, 2, 2, 1], mem_stepLink_dec 4⟩, ⟨![0, 0, -1, -1, 1], mem_stepLink_dec 4⟩,
    ⟨![-1, -1, 2, 2, 1], mem_stepLink_dec 4⟩, mem_gridBoxSet_iff.mpr (by decide),
    oneSkeleton_stepLinkComplex_adj.mpr ⟨by decide, by decide⟩, by decide, by decide, by decide,
    by simp only [intSgn_mul_eq_neg_one_iff]; decide, by decide⟩⟩

/-! ### 4. Lemma 3.11 (`sumoffour`): Reducing `tripleBoundSet` to `quadBoundSet` -/

/-- Structural characterization of `x ∈ tripleBoundSet n m δ r \ quadBoundSet n m δ r`:
for a `4`-element `S` with `∑ t ∈ S, |x t| ≥ r`, we have `∑ t ∈ S, |x t| = r`, `|x t| ≥ 2` on
`S`, `x s = 0` outside `S`, `8 ≤ r`, and `shrinkTowardZero x S ∈ quadBoundSet n m δ r`. -/
theorem sumoffour_arith {n m r : ℕ} {δ : Fin n → ℤ} (hδ : δ ∈ gridBoxSet n m)
    {x : stepLinkSet n m δ r} (hx : x ∈ tripleBoundSet n m δ r) {S : Finset (Fin n)}
    (hS : S.card = 4) (hsum : (r : ℤ) ≤ ∑ t ∈ S, |x.1 t|) :
    ∑ t ∈ S, |x.1 t| = (r : ℤ) ∧ (∀ t ∈ S, 2 ≤ |x.1 t|) ∧ (∀ s ∉ S, x.1 s = 0) ∧
      8 ≤ r ∧ antiLexLt 0 (shrinkTowardZero x.1 S) ∧
      ∃ y ∈ quadBoundSet n m δ r, y.1 = shrinkTowardZero x.1 S := by
  have hnorm_sum := sum_add_compl_eq_intL1Norm x.1 S
  have hnorm_le : (intL1Norm x.1 : ℤ) ≤ r := by exact_mod_cast (mem_stepLinkSet_iff.mp x.2).2.2
  have hnonneg : 0 ≤ ∑ s ∈ Finset.univ \ S, |x.1 s| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hsum_eq : ∑ t ∈ S, |x.1 t| = (r : ℤ) := by omega
  have hout_sum : ∑ s ∈ Finset.univ \ S, |x.1 s| = 0 := by omega
  have hout : ∀ s ∉ S, x.1 s = 0 := fun s hs ↦ abs_eq_zero.mp
    ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ abs_nonneg _).mp hout_sum
      s (Finset.mem_sdiff.mpr ⟨Finset.mem_univ s, hs⟩))
  have hge2 : ∀ t ∈ S, 2 ≤ |x.1 t| := fun t ht ↦ by
    by_contra hlt; push Not at hlt
    have htri :=
      (mem_tripleBoundSet_iff.mp hx).2 (S.erase t) (by rw [Finset.card_erase_of_mem ht, hS])
    rw [← Finset.add_sum_erase S (fun s ↦ |x.1 s|) ht] at hsum_eq; omega
  have hr8 : 8 ≤ r := by
    have hle := Finset.sum_le_sum (f := fun _ ↦ (2 : ℤ)) fun t ht ↦ hge2 t ht
    rw [Finset.sum_const, hS, nsmul_eq_mul, hsum_eq] at hle; omega
  obtain ⟨s₀, hs₀_pos, hs₀_gt⟩ := antiLexLt_zero_iff.mp (mem_stepLinkSet_iff.mp x.2).2.1
  have hs₀_mem : s₀ ∈ S := by by_contra hnot; exact hs₀_pos.ne' (hout s₀ hnot)
  have hpos : antiLexLt 0 (shrinkTowardZero x.1 S) := antiLexLt_zero_shrinkTowardZero_of_two_le S
    (by have := hge2 s₀ hs₀_mem; rw [abs_of_pos hs₀_pos] at this; exact this) hs₀_gt
  have hx0 : ∀ t ∈ S, x.1 t ≠ 0 := fun t ht ↦ abs_pos.mp (by have := hge2 t ht; omega)
  have hnorm_lam : intL1Norm (shrinkTowardZero x.1 S) ≤ r - 4 := by
    rw [intL1Norm_shrinkTowardZero, Finset.filter_true_of_mem hx0, hS]
    have := (mem_stepLinkSet_iff.mp x.2).2.2; omega
  have hy_bd (T : Finset (Fin n)) : ∑ t ∈ T, |shrinkTowardZero x.1 S t| ≤ (r : ℤ) - 4 :=
    (sum_le_intL1Norm_cast _ T).trans (by omega)
  exact ⟨hsum_eq, hge2, hout, hr8, hpos,
    ⟨shrinkTowardZero x.1 S, shrinkTowardZero_mem_stepLinkSet hδ x.2 hpos⟩,
    mem_quadBoundSet_iff.mpr ⟨mem_tripleBoundSet_iff.mpr
      ⟨shrinkTowardZero_mem_ltHalfFloorSet hδ (mem_tripleBoundSet_iff.mp hx).1 S hpos,
       fun T _ ↦ by have := hy_bd T; dsimp only; omega⟩,
     fun T _ ↦ by have := hy_bd T; dsimp only; omega⟩, rfl⟩

/-- Domination step for the quadruple-sum reduction: `N[x] ⊆ N[shrinkTowardZero x S]` inside
`tripleBoundSet n m δ r`. -/
theorem sumoffour_closedNeighborhood_subset {n m r : ℕ} {δ : Fin n → ℤ}
    (hδ : δ ∈ gridBoxSet n m) {x : stepLinkSet n m δ r} (hx : x ∈ tripleBoundSet n m δ r)
    {S : Finset (Fin n)} (hS : S.card = 4) (hsum : (r : ℤ) ≤ ∑ t ∈ S, |x.1 t|) :
    ∃ y ∈ quadBoundSet n m δ r, y.1 = shrinkTowardZero x.1 S ∧
      ∀ u ∈ tripleBoundSet n m δ r, intL1Dist x.1 u.1 ≤ r → intL1Dist u.1 y.1 ≤ r := by
  obtain ⟨hsum_eq, hge2, hout, _, _, y, hy_quad, hy_eq⟩ := sumoffour_arith hδ hx hS hsum
  refine ⟨y, hy_quad, hy_eq, fun u _ hxu ↦ ?_⟩; rw [hy_eq]
  have hx_pair := (mem_ltHalfFloorSet_iff.mp (mem_tripleBoundSet_iff.mp hx).1).2
  let G := S.filter fun t ↦ |u.1 t| < |x.1 t| ∨ intSgn (u.1 t * x.1 t) = -1
  by_cases hG2 : 2 ≤ G.card
  · exact fourvertex_shrinkTowardZero hS hxu hG2
  · obtain ⟨p, hpS, hp_out⟩ :=
      exists_erase_disjoint_of_card_filter_le_one (by omega : 0 < S.card) hG2
    have h_er_d : ∀ t ∈ S.erase p, |u.1 t - shrinkTowardZero x.1 S t| = |u.1 t| - |x.1 t| + 1 :=
      fun t ht ↦ by
        have htS := (Finset.mem_erase.mp ht).2; have hnot := hp_out t ht; rw [not_or] at hnot
        have h1 := hnot.1; have h3 := hge2 t htS
        have h2 : ¬ ((0 < u.1 t ∧ x.1 t < 0) ∨ (u.1 t < 0 ∧ 0 < x.1 t)) :=
          fun h ↦ hnot.2 (intSgn_mul_eq_neg_one_iff.mpr h)
        simp only [shrinkTowardZero_apply, htS, ↓reduceIte, ← Int.natCast_natAbs] at h1 h3 ⊢
        split_ifs <;> omega
    have hp_d : |u.1 p - shrinkTowardZero x.1 S p| ≤ |u.1 p| + |x.1 p| - 1 := by
      have h3 := hge2 p hpS
      simp only [shrinkTowardZero_apply, hpS, ↓reduceIte, ← Int.natCast_natAbs] at h3 ⊢
      split_ifs <;> omega
    have hout_d : ∑ s ∈ Finset.univ \ S, |u.1 s - shrinkTowardZero x.1 S s| =
        ∑ s ∈ Finset.univ \ S, |u.1 s| := Finset.sum_congr rfl fun s hs ↦ by
      rw [shrinkTowardZero_apply_of_notMem x.1 (Finset.mem_sdiff.mp hs).2,
        hout s (Finset.mem_sdiff.mp hs).2, sub_zero]
    have hu_norm :
        |u.1 p| + ∑ t ∈ S.erase p, |u.1 t| + ∑ s ∈ Finset.univ \ S, |u.1 s| ≤ (r : ℤ) := by
      rw [Finset.add_sum_erase S (fun t ↦ |u.1 t|) hpS, sum_add_compl_eq_intL1Norm u.1 S]
      exact_mod_cast (mem_stepLinkSet_iff.mp u.2).2.2
    have h_er_card : (S.erase p).card = 3 := by rw [Finset.card_erase_of_mem hpS, hS]
    obtain ⟨t₁, t₂, t₃, h12, h13, h23, h_er_eq⟩ := Finset.card_eq_three.mp h_er_card
    have ht₁ : t₁ ∈ S.erase p := h_er_eq ▸ by simp
    have ht₃ : t₃ ∈ S.erase p := h_er_eq ▸ by simp
    have h_sum_x : |x.1 p| + (|x.1 t₁| + |x.1 t₂| + |x.1 t₃|) = (r : ℤ) := by
      rw [← hsum_eq, ← Finset.add_sum_erase S (fun t ↦ |x.1 t|) hpS, h_er_eq,
        sum_triple (fun t ↦ |x.1 t|) h12 h13 h23]
    have h1 := hx_pair p t₃ (Finset.mem_erase.mp ht₃).1.symm
    have h2 := hx_pair p t₁ (Finset.mem_erase.mp ht₁).1.symm
    have h3 := hge2 t₁ (Finset.mem_erase.mp ht₁).2; have h4 := hge2 t₃ (Finset.mem_erase.mp ht₃).2
    have hfc := halfFloor_add_halfCeil r; have hfc_ceil := two_mul_halfCeil_le r
    have h_er_sum : ∑ t ∈ S.erase p, |u.1 t - shrinkTowardZero x.1 S t| =
        ∑ t ∈ S.erase p, |u.1 t| - (|x.1 t₁| + |x.1 t₂| + |x.1 t₃|) + 3 := by
      rw [Finset.sum_congr rfl h_er_d]
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
        h_er_card, nsmul_eq_mul, mul_one]
      rw [h_er_eq, sum_triple (fun t ↦ |x.1 t|) h12 h13 h23]; omega
    exact_mod_cast (show (intL1Dist u.1 (shrinkTowardZero x.1 S) : ℤ) ≤ r by
      rw [← sum_add_compl_eq_intL1Dist u.1 (shrinkTowardZero x.1 S) S, hout_d,
        ← Finset.add_sum_erase S (fun t ↦ |u.1 t - shrinkTowardZero x.1 S t|) hpS, h_er_sum]
      omega)

/-- Restricting `stepLinkComplex n m δ r` from `tripleBoundSet` to `quadBoundSet` preserves
homotopy type. -/
theorem homotopyEquiv_tripleBoundSet_quadBoundSet {n m r : ℕ} {δ : Fin n → ℤ}
    (hδ : δ ∈ gridBoxSet n m) :
    Nonempty (((stepLinkComplex n m δ r).restrict (tripleBoundSet n m δ r)).Realization ≃ₕ
      ((stepLinkComplex n m δ r).restrict (quadBoundSet n m δ r)).Realization) := by
  have : Finite (stepLinkSet n m δ r) := (finite_stepLinkSet n m δ r).to_subtype
  refine (isFlag_stepLinkComplex n m δ r)
    |>.nonempty_homotopyEquiv_restrict_of_closedNeighborhood_subset
    (quadBoundSet_subset_tripleBoundSet n m δ r)
    (Set.toFinite (tripleBoundSet n m δ r \ quadBoundSet n m δ r)) fun x hx hx_not ↦ ?_
  obtain ⟨S, hS, hsum⟩ : ∃ S : Finset (Fin n), S.card = 4 ∧ (r : ℤ) ≤ ∑ t ∈ S, |x.1 t| := by
    by_contra hall; push Not at hall
    exact hx_not (mem_quadBoundSet_iff.mpr ⟨hx, fun S hS ↦ by simpa using hall S hS⟩)
  obtain ⟨y, hy, _, hdom⟩ := sumoffour_closedNeighborhood_subset hδ hx hS hsum
  exact adj_or_eq_of_dom hy hdom

end

end Papers.arxiv_2511_04238
