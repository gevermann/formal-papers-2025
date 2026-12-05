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

public import Papers.arxiv_2511_04238.CoordBounds
public import Papers.arxiv_2511_04238.TupleSums

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.NormNum

/-!
# Strict Half-Floor Bounds and Four-Coordinate Support Reductions

Formalization of strict half-scale reductions (`lessthanfloor`), full triple-sum (`sumofthree`)
and quadruple-sum (`sumoffour`) step-link homotopy equivalences, and strict four-coordinate
support reductions (`sumoffour2`, including claims `claim:fourvertex` and `claim:fourvertex2`)
for `arXiv:2511.04238 (v1)` (*On the Vietoris-Rips Complexes of Integer Lattices*), proved under
standard Lean axioms.

## Main declarations
- Strict half-floor reduction:
  `homotopyEquiv_pairHalfCeilSet_ltHalfFloorSet`,
  `homotopyEquiv_stepLinkComplex_ltHalfFloorSet`,
  `homotopyEquiv_stepLinkComplex_boxVertexAt_ltHalfFloorSet`.
- Full triple-sum and quadruple-sum reductions:
  `homotopyEquiv_stepLinkComplex_tripleBoundSet`,
  `homotopyEquiv_stepLinkComplex_boxVertexAt_tripleBoundSet`,
  `homotopyEquiv_stepLinkComplex_quadBoundSet`,
  `homotopyEquiv_stepLinkComplex_boxVertexAt_quadBoundSet`.
- Strict four-coordinate support reduction:
  `claim_sumoffour2_step1_closedNeighborhood_subset`,
  `claim_sumoffour2_step2_closedNeighborhood_subset`,
  `homotopyEquiv_quadBoundSet_strictQuadSupportSet`,
  `homotopyEquiv_stepLinkComplex_strictQuadSupportSet`,
  `homotopyEquiv_stepLinkComplex_boxVertexAt_strictQuadSupportSet`.

## Source correspondence
- `Rips_Complexes_of_Integer_Lattices.tex` (`arXiv:2511.04238v1`):
  Lemma 3.6 (`\label{lessthanfloor}`, L543–632), Lemma 3.8 (`\label{sumofthree}`, L662–732),
  Lemma 3.11 (`\label{sumoffour}`, L763–800), and Lemma 3.12 (`\label{sumoffour2}`, L804–960,
  including Claim 3.13 `\label{claim:fourvertex}` and Claim 3.14 `\label{claim:fourvertex2}`).
-/

public section

namespace Papers.arxiv_2511_04238

open Set Combinatorics.Grid SimpleGraph TauCeti ContinuousMap
open scoped Topology.Homotopy

noncomputable section

/-! ### 1. Shared Arithmetic and Domination Helpers -/

private lemma finite_sdiff_stepLinkSet {n m r : ℕ} {δ : Fin n → ℤ}
    (B S : Set (stepLinkSet n m δ r)) : (S \ B).Finite := by
  have : Finite (stepLinkSet n m δ r) := (finite_stepLinkSet n m δ r).to_subtype
  exact Set.toFinite (S \ B)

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

private lemma eq_of_abs_eq_of_intSgn_ne_neg_one {a b : ℤ} (habs : |a| = |b|)
    (hsgn : intSgn (a * b) ≠ -1) : a = b := by
  have hnot : ¬ ((0 < a ∧ b < 0) ∨ (a < 0 ∧ 0 < b)) :=
    fun h ↦ hsgn (intSgn_mul_eq_neg_one_iff.mpr h)
  simp only [← Int.natCast_natAbs] at habs; omega

private lemma sum_erase_le_of_stepLinkSet {n m r : ℕ} {δ : Fin n → ℤ}
    (x : stepLinkSet n m δ r) (s : Fin n) :
    ∑ k ∈ Finset.univ.erase s, |x.1 k| ≤ (r : ℤ) - |x.1 s| := by
  have h1 : |x.1 s| + ∑ k ∈ Finset.univ.erase s, |x.1 k| = (intL1Norm x.1 : ℤ) := by
    rw [natCast_intL1Norm, Finset.add_sum_erase Finset.univ (fun k ↦ |x.1 k|) (Finset.mem_univ s)]
  have h2 : (intL1Norm x.1 : ℤ) ≤ (r : ℤ) := by exact_mod_cast (mem_stepLinkSet_iff.mp x.2).2.2
  linarith

private lemma sum_erase_pair_le_of_stepLinkSet {n m r : ℕ} {δ : Fin n → ℤ}
    (x : stepLinkSet n m δ r) {i j : Fin n} (hij : i ≠ j) :
    ∑ k ∈ (Finset.univ.erase i).erase j, |x.1 k| ≤ (r : ℤ) - |x.1 i| - |x.1 j| := by
  have h1 : |x.1 i| + |x.1 j| + ∑ k ∈ (Finset.univ.erase i).erase j, |x.1 k| =
      (intL1Norm x.1 : ℤ) := by
    rw [natCast_intL1Norm,
      ← Finset.add_sum_erase Finset.univ (fun k ↦ |x.1 k|) (Finset.mem_univ i),
      ← Finset.add_sum_erase (Finset.univ.erase i) (fun k ↦ |x.1 k|)
        (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩), add_assoc]
  have h2 : (intL1Norm x.1 : ℤ) ≤ (r : ℤ) := by exact_mod_cast (mem_stepLinkSet_iff.mp x.2).2.2
  linarith

private lemma natCast_intL1Dist_eq_add_erase {n : ℕ} (x y : Fin n → ℤ) (i : Fin n) :
    (intL1Dist x y : ℤ) = |x i - y i| + ∑ k ∈ Finset.univ.erase i, |x k - y k| := by
  rw [natCast_intL1Dist,
    ← Finset.add_sum_erase Finset.univ (fun k ↦ |x k - y k|) (Finset.mem_univ i)]

private lemma natCast_intL1Dist_eq_add_erase_pair {n : ℕ} (x y : Fin n → ℤ) {i j : Fin n}
    (hij : i ≠ j) : (intL1Dist x y : ℤ) = |x i - y i| + |x j - y j| +
      ∑ k ∈ (Finset.univ.erase i).erase j, |x k - y k| := by
  rw [natCast_intL1Dist_eq_add_erase x y i, ← Finset.add_sum_erase (Finset.univ.erase i)
    (fun k ↦ |x k - y k|) (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩), add_assoc]

private lemma sum_add_compl_eq_intL1Norm {n : ℕ} (x : Fin n → ℤ) (S : Finset (Fin n)) :
    ∑ t ∈ S, |x t| + ∑ s ∈ Finset.univ \ S, |x s| = (intL1Norm x : ℤ) := by
  rw [add_comm, Finset.sum_sdiff (Finset.subset_univ S), natCast_intL1Norm]

private lemma sum_add_compl_eq_intL1Dist {n : ℕ} (x y : Fin n → ℤ) (S : Finset (Fin n)) :
    ∑ t ∈ S, |x t - y t| + ∑ s ∈ Finset.univ \ S, |x s - y s| = (intL1Dist x y : ℤ) := by
  rw [add_comm, Finset.sum_sdiff (Finset.subset_univ S), natCast_intL1Dist]

private lemma antiLexLt_zero_shrinkTowardZero_singleton_of_two_le {n : ℕ} {x : Fin n → ℤ}
    (hx : antiLexLt 0 x) {s : Fin n} (hs : 2 ≤ |x s|) :
    antiLexLt 0 (shrinkTowardZero x {s}) := by
  obtain ⟨k, hk_pos, hk_gt⟩ := antiLexLt_zero_iff.mp hx
  rcases lt_trichotomy k s with hks | rfl | hsk
  · exact absurd (hk_gt s hks) (by intro h0; simp [h0] at hs)
  · exact antiLexLt_zero_shrinkTowardZero_of_two_le {k} (by rwa [abs_of_pos hk_pos] at hs) hk_gt
  · exact antiLexLt_zero_shrinkTowardZero_of_notMem hk_pos (Finset.notMem_singleton.mpr hsk.ne')
      hk_gt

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

/-! ### 2. Strict Half-Floor Reduction (`lessthanfloor`) -/

private lemma shrinkTowardZero_mem_ltHalfFloorSet_of_eq_halfFloor {n m r : ℕ} {δ : Fin n → ℤ}
    (hδ : δ ∈ gridBoxSet n m) (hr : 4 ≤ r) {x : stepLinkSet n m δ r}
    (hx : x ∈ pairHalfCeilSet n m δ r) {s : Fin n} (hs : |x.1 s| = (halfFloor r : ℤ))
    {T : Finset (Fin n)} (hsT : s ∈ T) (hpos : antiLexLt 0 (shrinkTowardZero x.1 T)) :
    (⟨shrinkTowardZero x.1 T, shrinkTowardZero_mem_stepLinkSet hδ x.2 hpos⟩ :
      stepLinkSet n m δ r) ∈ ltHalfFloorSet n m δ r := by
  have hfl : 2 ≤ halfFloor r := by rw [halfFloor_def]; omega
  have hcf : halfCeil r ≤ halfFloor r + 1 := by rw [halfFloor_def, halfCeil_def]; omega
  have hxs_ne : x.1 s ≠ 0 := fun h0 ↦ by rw [h0, abs_zero] at hs; omega
  refine mem_ltHalfFloorSet_iff.mpr ⟨fun i ↦ ?_, fun j k hjk ↦
    (add_le_add (abs_shrinkTowardZero_le x.1 T j) (abs_shrinkTowardZero_le x.1 T k)).trans
      ((mem_pairHalfCeilSet_iff.mp hx).2 j k hjk)⟩
  by_cases his : i = s
  · subst his
    rw [abs_shrinkTowardZero_apply, ite_eq_left_iff.mpr fun h ↦ absurd ⟨hsT, hxs_ne⟩ h, hs]; omega
  · have hpair := (mem_pairHalfCeilSet_iff.mp hx).2 s i (Ne.symm his)
    have hle := abs_shrinkTowardZero_le x.1 T i
    dsimp only; omega

private lemma odd_of_eq_halfFloor_and_pos_rest {n m r : ℕ} {δ : Fin n → ℤ}
    {x : stepLinkSet n m δ r} (hx : x ∈ pairHalfCeilSet n m δ r) {s : Fin n}
    (hs : |x.1 s| = (halfFloor r : ℤ)) (hrest : 1 ≤ ∑ k ∈ Finset.univ.erase s, |x.1 k|) :
    halfCeil r = halfFloor r + 1 ∧ 2 * halfFloor r + 1 = r ∧
      ∀ k : Fin n, k ≠ s → |x.1 k| ≤ 1 := by
  have hex : ∃ k ∈ Finset.univ.erase s, 1 ≤ |x.1 k| := by
    by_contra hall; push Not at hall
    have h0 : ∑ k ∈ Finset.univ.erase s, |x.1 k| = 0 := Finset.sum_eq_zero fun k hk ↦ by
      have := hall k hk; have := abs_nonneg (x.1 k); omega
    omega
  obtain ⟨k₀, hk₀, hk₀_ge⟩ := hex
  have hpair := (mem_pairHalfCeilSet_iff.mp hx).2 s k₀ (Finset.ne_of_mem_erase hk₀).symm
  have hcf : halfCeil r = halfFloor r + 1 ∧ 2 * halfFloor r + 1 = r := by
    rw [halfFloor_def] at hs ⊢; rw [halfCeil_def] at hpair ⊢; omega
  refine ⟨hcf.1, hcf.2, fun k hks ↦ ?_⟩
  have hpk := (mem_pairHalfCeilSet_iff.mp hx).2 s k hks.symm
  omega

private lemma lessthanfloor_step1 {n m r : ℕ} {δ : Fin n → ℤ} (hδ : δ ∈ gridBoxSet n m)
    (hr : 4 ≤ r) :
    Nonempty (((stepLinkComplex n m δ r).restrict (pairHalfCeilSet n m δ r)).Realization ≃ₕ
      ((stepLinkComplex n m δ r).restrict
        {x ∈ pairHalfCeilSet n m δ r | ∀ s : Fin n, |x.1 s| = (halfFloor r : ℤ) →
          (halfCeil r : ℤ) - 1 ≤ ∑ k ∈ Finset.univ.erase s, |x.1 k|}).Realization) := by
  let S := pairHalfCeilSet n m δ r
  let B : Set (stepLinkSet n m δ r) :=
    {x ∈ pairHalfCeilSet n m δ r | ∀ s : Fin n, |x.1 s| = (halfFloor r : ℤ) →
      (halfCeil r : ℤ) - 1 ≤ ∑ k ∈ Finset.univ.erase s, |x.1 k|}
  have hBS : B ⊆ S := fun _ hx ↦ hx.1
  refine (isFlag_stepLinkComplex n m δ r)
    |>.nonempty_homotopyEquiv_restrict_of_closedNeighborhood_subset
    hBS (finite_sdiff_stepLinkSet B S) fun x hxS hxB ↦ ?_
  obtain ⟨s, hs, hsum_le⟩ : ∃ s : Fin n, |x.1 s| = (halfFloor r : ℤ) ∧
      ∑ k ∈ Finset.univ.erase s, |x.1 k| ≤ (halfCeil r : ℤ) - 2 := by
    by_contra hall; push Not at hall
    exact hxB ⟨hxS, fun s hs ↦ by have := hall s hs; omega⟩
  have hfl : 2 ≤ halfFloor r := by rw [halfFloor_def]; omega
  have hxs_ne : x.1 s ≠ 0 := fun h0 ↦ by rw [h0, abs_zero] at hs; omega
  have hpos := antiLexLt_zero_shrinkTowardZero_singleton_of_two_le
    (mem_stepLinkSet_iff.mp x.2).2.1 (by omega : 2 ≤ |x.1 s|)
  let y : stepLinkSet n m δ r :=
    ⟨shrinkTowardZero x.1 {s}, shrinkTowardZero_mem_stepLinkSet hδ x.2 hpos⟩
  have hy_lt : y ∈ ltHalfFloorSet n m δ r :=
    shrinkTowardZero_mem_ltHalfFloorSet_of_eq_halfFloor hδ hr hxS hs (Finset.mem_singleton_self s)
      hpos
  have hyB : y ∈ B := ⟨ltHalfFloorSet_subset_pairHalfCeilSet n m δ r hy_lt,
    fun t ht ↦ absurd ht ((mem_ltHalfFloorSet_iff.mp hy_lt).1 t).ne⟩
  refine adj_or_eq_of_dom hyB fun z hzS hxz ↦ ?_
  by_cases hlt : |z.1 s| < |x.1 s|
  · exact (intL1Dist_shrinkTowardZero_singleton_le_sub_one_of_lt hxz hlt).trans (Nat.sub_le r 1)
  · by_cases hsgn : intSgn (z.1 s * x.1 s) = -1
    · exact (intL1Dist_shrinkTowardZero_singleton_le_sub_one_of_opp_sign hxz hsgn).trans
        (Nat.sub_le r 1)
    · have hzs_abs : |z.1 s| = |x.1 s| := le_antisymm
        (((mem_pairHalfCeilSet_iff.mp hzS).1 s).trans hs.symm.le) (not_lt.mp hlt)
      have hzs_eq : z.1 s = x.1 s := eq_of_abs_eq_of_intSgn_ne_neg_one hzs_abs hsgn
      have hself : |z.1 s - y.1 s| = 1 := by
        rw [hzs_eq]; change |x.1 s - shrinkTowardZero x.1 {s} s| = 1
        simp only [shrinkTowardZero_apply, Finset.mem_singleton, ↓reduceIte,
          ← Int.natCast_natAbs] at hs ⊢
        split_ifs <;> omega
      have hrest : ∑ k ∈ Finset.univ.erase s, |z.1 k - y.1 k| ≤
          ∑ k ∈ Finset.univ.erase s, |z.1 k| + ∑ k ∈ Finset.univ.erase s, |x.1 k| := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_le_sum fun k hk ↦ by
          change |z.1 k - shrinkTowardZero x.1 {s} k| ≤ |z.1 k| + |x.1 k|
          rw [shrinkTowardZero_singleton_ne x.1 (Finset.ne_of_mem_erase hk)]
          exact abs_sub (z.1 k) (x.1 k)
      have hz_rest := sum_erase_le_of_stepLinkSet z s
      have hfc := halfFloor_add_halfCeil r
      have hc2 := two_mul_halfCeil_le r
      exact_mod_cast (show (intL1Dist z.1 y.1 : ℤ) ≤ r by
        rw [natCast_intL1Dist_eq_add_erase z.1 y.1 s, hself]; omega)

private lemma lessthanfloor_step2 {n m r : ℕ} {δ : Fin n → ℤ} (hδ : δ ∈ gridBoxSet n m)
    (hr : 4 ≤ r) :
    Nonempty (((stepLinkComplex n m δ r).restrict
        {x ∈ pairHalfCeilSet n m δ r | ∀ s : Fin n, |x.1 s| = (halfFloor r : ℤ) →
          (halfCeil r : ℤ) - 1 ≤ ∑ k ∈ Finset.univ.erase s, |x.1 k|}).Realization ≃ₕ
      ((stepLinkComplex n m δ r).restrict
        {x ∈ pairHalfCeilSet n m δ r | ∀ s : Fin n, |x.1 s| = (halfFloor r : ℤ) →
          (halfCeil r : ℤ) ≤ ∑ k ∈ Finset.univ.erase s, |x.1 k|}).Realization) := by
  let D₁ : Set (stepLinkSet n m δ r) :=
    {x ∈ pairHalfCeilSet n m δ r | ∀ s : Fin n, |x.1 s| = (halfFloor r : ℤ) →
      (halfCeil r : ℤ) - 1 ≤ ∑ k ∈ Finset.univ.erase s, |x.1 k|}
  let D₂ : Set (stepLinkSet n m δ r) :=
    {x ∈ pairHalfCeilSet n m δ r | ∀ s : Fin n, |x.1 s| = (halfFloor r : ℤ) →
      (halfCeil r : ℤ) ≤ ∑ k ∈ Finset.univ.erase s, |x.1 k|}
  have hsub : D₂ ⊆ D₁ := fun _ hx ↦ ⟨hx.1, fun s hs ↦ by have := hx.2 s hs; omega⟩
  refine (isFlag_stepLinkComplex n m δ r)
    |>.nonempty_homotopyEquiv_restrict_of_closedNeighborhood_subset
    hsub (finite_sdiff_stepLinkSet D₂ D₁) fun p hpD₁ hpD₂ ↦ ?_
  obtain ⟨s, hs, hsum_eq⟩ : ∃ s : Fin n, |p.1 s| = (halfFloor r : ℤ) ∧
      ∑ k ∈ Finset.univ.erase s, |p.1 k| = (halfCeil r : ℤ) - 1 := by
    by_contra hall; push Not at hall
    exact hpD₂ ⟨hpD₁.1, fun s hs ↦ by have hge := hpD₁.2 s hs; have hne := hall s hs; omega⟩
  have hceil_ge : 2 ≤ halfCeil r := by rw [halfCeil_def]; omega
  obtain ⟨hcf, hodd, hle1⟩ := odd_of_eq_halfFloor_and_pos_rest hpD₁.1 hs (by omega)
  have hfl : 2 ≤ halfFloor r := by rw [halfFloor_def]; omega
  have hps_ne : p.1 s ≠ 0 := fun h0 ↦ by rw [h0, abs_zero] at hs; omega
  let P : Finset (Fin n) := (Finset.univ.erase s).filter fun k ↦ p.1 k ≠ 0
  have hP_card : (P.card : ℤ) = (halfCeil r : ℤ) - 1 := by
    have hsumP : ∑ k ∈ Finset.univ.erase s, |p.1 k| =
        ∑ k ∈ Finset.univ.erase s, (if p.1 k ≠ 0 then (1 : ℤ) else 0) :=
      Finset.sum_congr rfl fun k hk ↦ by
        have h1 := hle1 k (Finset.ne_of_mem_erase hk)
        by_cases hk0 : p.1 k = 0
        · simp [hk0]
        · have : 1 ≤ |p.1 k| := by simp only [← Int.natCast_natAbs]; omega
          simp [hk0]; omega
    rw [hsumP, Finset.sum_boole] at hsum_eq; exact hsum_eq
  obtain ⟨a, haP, b, hbP, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < P.card)
  let j : Fin n := min a b
  let l : Fin n := max a b
  have hjl : j < l := by
    rcases lt_or_gt_of_ne hab with h | h
    · simpa [j, l, min_eq_left h.le, max_eq_right h.le] using h
    · simpa [j, l, min_eq_right h.le, max_eq_left h.le] using h
  have hjP : j ∈ P := by rcases le_total a b with h | h <;> simp [j, h, haP, hbP]
  have hlP : l ∈ P := by rcases le_total a b with h | h <;> simp [l, h, haP, hbP]
  have hjs : j ≠ s := Finset.ne_of_mem_erase (Finset.mem_filter.mp hjP).1
  have hpj_ne : p.1 j ≠ 0 := (Finset.mem_filter.mp hjP).2
  have hpl_ne : p.1 l ≠ 0 := (Finset.mem_filter.mp hlP).2
  have hpj_abs : |p.1 j| = 1 := by
    have := hle1 j hjs; simp only [← Int.natCast_natAbs] at this ⊢; omega
  have hpos : antiLexLt 0 (shrinkTowardZero p.1 {s, j}) := by
    obtain ⟨i₀, hi₀_pos, hi₀_gt⟩ := antiLexLt_zero_iff.mp (mem_stepLinkSet_iff.mp p.2).2.1
    have hli₀ : l ≤ i₀ := not_lt.mp fun hlt ↦ hpl_ne (hi₀_gt l hlt)
    have hji₀ : j ≠ i₀ := (hjl.trans_le hli₀).ne
    by_cases his : i₀ = s
    · subst his
      exact antiLexLt_zero_shrinkTowardZero_of_two_le {i₀, j}
        (by rw [abs_of_pos hi₀_pos] at hs; omega) hi₀_gt
    · exact antiLexLt_zero_shrinkTowardZero_of_notMem hi₀_pos (by simp [his, hji₀.symm]) hi₀_gt
  let y : stepLinkSet n m δ r :=
    ⟨shrinkTowardZero p.1 {s, j}, shrinkTowardZero_mem_stepLinkSet hδ p.2 hpos⟩
  have hy_lt : y ∈ ltHalfFloorSet n m δ r :=
    shrinkTowardZero_mem_ltHalfFloorSet_of_eq_halfFloor hδ hr hpD₁.1 hs (by simp) hpos
  have hyD₂ : y ∈ D₂ := ⟨ltHalfFloorSet_subset_pairHalfCeilSet n m δ r hy_lt,
    fun t ht ↦ absurd ht ((mem_ltHalfFloorSet_iff.mp hy_lt).1 t).ne⟩
  refine adj_or_eq_of_dom hyD₂ fun q hqD₁ hpq ↦ ?_
  by_cases hlt : |q.1 s| < |p.1 s| ∨ |q.1 j| < |p.1 j|
  · exact intL1Dist_shrinkTowardZero_pair_le_of_lt hjs.symm hps_ne hpj_ne hpq hlt
  · by_cases hsgn : intSgn (q.1 s * p.1 s) = -1 ∨ intSgn (q.1 j * p.1 j) = -1
    · exact intL1Dist_shrinkTowardZero_pair_le_of_opp_sign hjs.symm hps_ne hpj_ne hpq hsgn
    · push Not at hlt hsgn
      have hq_pair := (mem_pairHalfCeilSet_iff.mp hqD₁.1).2 s j hjs.symm
      have hqs_abs : |q.1 s| = |p.1 s| := by omega
      have hqj_abs : |q.1 j| = |p.1 j| := by omega
      have hqs_eq : q.1 s = p.1 s := eq_of_abs_eq_of_intSgn_ne_neg_one hqs_abs hsgn.1
      have hqj_eq : q.1 j = p.1 j := eq_of_abs_eq_of_intSgn_ne_neg_one hqj_abs hsgn.2
      have hself_s : |q.1 s - y.1 s| = 1 := by
        rw [hqs_eq]; change |p.1 s - shrinkTowardZero p.1 {s, j} s| = 1
        simp only [shrinkTowardZero_apply, Finset.mem_insert, true_or, ↓reduceIte,
          ← Int.natCast_natAbs] at hs ⊢
        split_ifs <;> omega
      have hself_j : |q.1 j - y.1 j| = 1 := by
        rw [hqj_eq]; change |p.1 j - shrinkTowardZero p.1 {s, j} j| = 1
        simp only [shrinkTowardZero_apply, Finset.mem_insert, Finset.mem_singleton, or_true,
          ↓reduceIte, ← Int.natCast_natAbs] at hpj_abs ⊢
        split_ifs <;> omega
      have hrest : ∑ k ∈ (Finset.univ.erase s).erase j, |q.1 k - y.1 k| ≤
          ∑ k ∈ (Finset.univ.erase s).erase j, |q.1 k| +
            ∑ k ∈ (Finset.univ.erase s).erase j, |p.1 k| := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_le_sum fun k hk ↦ by
          have hkj := Finset.ne_of_mem_erase hk
          have hks := Finset.ne_of_mem_erase (Finset.mem_erase.mp hk).2
          change |q.1 k - shrinkTowardZero p.1 {s, j} k| ≤ |q.1 k| + |p.1 k|
          rw [shrinkTowardZero_pair_ne p.1 hks hkj]; exact abs_sub (q.1 k) (p.1 k)
      have hq_rest := sum_erase_pair_le_of_stepLinkSet q hjs.symm
      have hp_rest : ∑ k ∈ (Finset.univ.erase s).erase j, |p.1 k| = (halfCeil r : ℤ) - 2 := by
        have := Finset.add_sum_erase (Finset.univ.erase s) (fun k ↦ |p.1 k|)
          (Finset.mem_erase.mpr ⟨hjs, Finset.mem_univ j⟩)
        omega
      exact_mod_cast (show (intL1Dist q.1 y.1 : ℤ) ≤ r by
        rw [natCast_intL1Dist_eq_add_erase_pair q.1 y.1 hjs.symm, hself_s, hself_j]; omega)

private lemma lessthanfloor_step3 {n m r : ℕ} {δ : Fin n → ℤ} (hδ : δ ∈ gridBoxSet n m)
    (hr : 4 ≤ r) :
    Nonempty (((stepLinkComplex n m δ r).restrict
        {x ∈ pairHalfCeilSet n m δ r | ∀ s : Fin n, |x.1 s| = (halfFloor r : ℤ) →
          (halfCeil r : ℤ) ≤ ∑ k ∈ Finset.univ.erase s, |x.1 k|}).Realization ≃ₕ
      ((stepLinkComplex n m δ r).restrict (ltHalfFloorSet n m δ r)).Realization) := by
  let D₂ : Set (stepLinkSet n m δ r) :=
    {x ∈ pairHalfCeilSet n m δ r | ∀ s : Fin n, |x.1 s| = (halfFloor r : ℤ) →
      (halfCeil r : ℤ) ≤ ∑ k ∈ Finset.univ.erase s, |x.1 k|}
  have hsub : ltHalfFloorSet n m δ r ⊆ D₂ := fun _ hx ↦
    ⟨ltHalfFloorSet_subset_pairHalfCeilSet n m δ r hx,
      fun s hs ↦ absurd hs ((mem_ltHalfFloorSet_iff.mp hx).1 s).ne⟩
  refine (isFlag_stepLinkComplex n m δ r)
    |>.nonempty_homotopyEquiv_restrict_of_closedNeighborhood_subset
    hsub (finite_sdiff_stepLinkSet (ltHalfFloorSet n m δ r) D₂) fun w hwD₂ hw_not ↦ ?_
  obtain ⟨l, hl⟩ : ∃ l : Fin n, |w.1 l| = (halfFloor r : ℤ) := by
    by_contra hall; push Not at hall
    exact hw_not (mem_ltHalfFloorSet_iff.mpr
      ⟨fun i ↦ lt_of_le_of_ne ((mem_pairHalfCeilSet_iff.mp hwD₂.1).1 i) (hall i),
        (mem_pairHalfCeilSet_iff.mp hwD₂.1).2⟩)
  have hfc := halfFloor_add_halfCeil r
  have hw_rest : ∑ k ∈ Finset.univ.erase l, |w.1 k| = (halfCeil r : ℤ) := by
    have hge := hwD₂.2 l hl; have hle := sum_erase_le_of_stepLinkSet w l; omega
  have hceil_ge : 2 ≤ halfCeil r := by rw [halfCeil_def]; omega
  obtain ⟨hcf, hodd, _⟩ := odd_of_eq_halfFloor_and_pos_rest hwD₂.1 hl (by omega)
  have hfl : 2 ≤ halfFloor r := by rw [halfFloor_def]; omega
  have hwl_ne : w.1 l ≠ 0 := fun h0 ↦ by rw [h0, abs_zero] at hl; omega
  have hpos := antiLexLt_zero_shrinkTowardZero_singleton_of_two_le
    (mem_stepLinkSet_iff.mp w.2).2.1 (by omega : 2 ≤ |w.1 l|)
  let y : stepLinkSet n m δ r :=
    ⟨shrinkTowardZero w.1 {l}, shrinkTowardZero_mem_stepLinkSet hδ w.2 hpos⟩
  have hy_lt : y ∈ ltHalfFloorSet n m δ r :=
    shrinkTowardZero_mem_ltHalfFloorSet_of_eq_halfFloor hδ hr hwD₂.1 hl
      (Finset.mem_singleton_self l) hpos
  refine adj_or_eq_of_dom hy_lt fun v hvD₂ hwv ↦ ?_
  by_cases hlt : |v.1 l| < |w.1 l|
  · exact (intL1Dist_shrinkTowardZero_singleton_le_sub_one_of_lt hwv hlt).trans (Nat.sub_le r 1)
  · by_cases hsgn : intSgn (v.1 l * w.1 l) = -1
    · exact (intL1Dist_shrinkTowardZero_singleton_le_sub_one_of_opp_sign hwv hsgn).trans
        (Nat.sub_le r 1)
    · have hvl_abs : |v.1 l| = (halfFloor r : ℤ) := le_antisymm
        ((mem_pairHalfCeilSet_iff.mp hvD₂.1).1 l) (by have := not_lt.mp hlt; omega)
      have hvl_eq : v.1 l = w.1 l :=
        eq_of_abs_eq_of_intSgn_ne_neg_one (hvl_abs.trans hl.symm) hsgn
      have hv_rest : ∑ k ∈ Finset.univ.erase l, |v.1 k| = (halfCeil r : ℤ) := by
        have hge := hvD₂.2 l hvl_abs; have hle := sum_erase_le_of_stepLinkSet v l; omega
      have hdvd : (2 : ℤ) ∣ ∑ k ∈ Finset.univ.erase l, (|v.1 k| + |w.1 k| - |v.1 k - w.1 k|) :=
        Finset.dvd_sum fun k _ ↦ by
          have hmod : (|v.1 k| + |w.1 k| - |v.1 k - w.1 k|) % 2 = 0 := by
            simp only [abs, max_def]; split_ifs <;> omega
          exact Int.dvd_of_emod_eq_zero hmod
      have hsum_diff : ∑ k ∈ Finset.univ.erase l, (|v.1 k| + |w.1 k| - |v.1 k - w.1 k|) =
          2 * (halfCeil r : ℤ) - (intL1Dist v.1 w.1 : ℤ) := by
        rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, hv_rest, hw_rest,
          natCast_intL1Dist_eq_add_erase v.1 w.1 l, hvl_eq, sub_self, abs_zero, zero_add]; ring
      rw [hsum_diff] at hdvd
      have hdvd_dist : (2 : ℤ) ∣ (intL1Dist v.1 w.1 : ℤ) := by
        obtain ⟨c, hc⟩ := hdvd; exact ⟨(halfCeil r : ℤ) - c, by omega⟩
      obtain ⟨c, hc⟩ := hdvd_dist
      rw [intL1Dist_comm] at hwv
      have hvw_le : intL1Dist v.1 w.1 ≤ r - 1 := by omega
      have hwy : intL1Dist w.1 y.1 = 1 := intL1Dist_self_shrinkTowardZero_singleton hwl_ne
      exact (intL1Dist_triangle v.1 w.1 y.1).trans (by omega)

/-- For `r ≥ 4` and `δ ∈ gridBoxSet n m`, restricting `stepLinkComplex n m δ r` from
`pairHalfCeilSet` to `ltHalfFloorSet` preserves homotopy type. -/
theorem homotopyEquiv_pairHalfCeilSet_ltHalfFloorSet {n m r : ℕ} {δ : Fin n → ℤ}
    (hδ : δ ∈ gridBoxSet n m) (hr : 4 ≤ r) :
    Nonempty (((stepLinkComplex n m δ r).restrict (pairHalfCeilSet n m δ r)).Realization ≃ₕ
      ((stepLinkComplex n m δ r).restrict (ltHalfFloorSet n m δ r)).Realization) := by
  obtain ⟨e₁⟩ := lessthanfloor_step1 hδ hr
  obtain ⟨e₂⟩ := lessthanfloor_step2 hδ hr
  obtain ⟨e₃⟩ := lessthanfloor_step3 hδ hr
  exact ⟨(e₁.trans e₂).trans e₃⟩

/-- For `r ≥ 4` and `δ ∈ gridBoxSet n m`, `stepLinkComplex n m δ r` is homotopy equivalent to its
restriction to `ltHalfFloorSet n m δ r`. -/
theorem homotopyEquiv_stepLinkComplex_ltHalfFloorSet {n m r : ℕ} {δ : Fin n → ℤ}
    (hδ : δ ∈ gridBoxSet n m) (hr : 4 ≤ r) :
    Nonempty ((stepLinkComplex n m δ r).Realization ≃ₕ
      ((stepLinkComplex n m δ r).restrict (ltHalfFloorSet n m δ r)).Realization) := by
  obtain ⟨e₁⟩ := homotopyEquiv_stepLinkComplex_pairHalfCeilSet (r := r) hδ (by omega)
  obtain ⟨e₂⟩ := homotopyEquiv_pairHalfCeilSet_ltHalfFloorSet hδ hr
  exact ⟨e₁.trans e₂⟩

/-- Corollary of the strict half-floor reduction for `δ = boxVertexAt n m α hα`. -/
theorem homotopyEquiv_stepLinkComplex_boxVertexAt_ltHalfFloorSet {n m r α : ℕ}
    (hα : α < (m + 1) ^ n) (hr : 4 ≤ r) :
    Nonempty ((stepLinkComplex n m (boxVertexAt n m α hα) r).Realization ≃ₕ
      ((stepLinkComplex n m (boxVertexAt n m α hα) r).restrict
        (ltHalfFloorSet n m (boxVertexAt n m α hα) r)).Realization) :=
  homotopyEquiv_stepLinkComplex_ltHalfFloorSet (boxVertexAt_mem_gridBoxSet hα) hr

/-! ### 3. Full Triple-Sum (`sumofthree`) and Quadruple-Sum (`sumoffour`) Reductions -/

/-- For `4 ≤ n ≤ r` and `δ ∈ gridBoxSet n m`, `stepLinkComplex n m δ r` is homotopy equivalent
to its restriction to `tripleBoundSet n m δ r`. -/
theorem homotopyEquiv_stepLinkComplex_tripleBoundSet {n m r : ℕ} {δ : Fin n → ℤ}
    (hn : 4 ≤ n) (hnr : n ≤ r) (hδ : δ ∈ gridBoxSet n m) :
    Nonempty ((stepLinkComplex n m δ r).Realization ≃ₕ
      ((stepLinkComplex n m δ r).restrict (tripleBoundSet n m δ r)).Realization) := by
  obtain ⟨e₁⟩ := homotopyEquiv_stepLinkComplex_ltHalfFloorSet (r := r) hδ (by omega)
  obtain ⟨e₂⟩ := homotopyEquiv_ltHalfFloorSet_tripleBoundSet hn hnr hδ
  exact ⟨e₁.trans e₂⟩

/-- Corollary of the triple-sum reduction for `δ = boxVertexAt n m α hα`. -/
theorem homotopyEquiv_stepLinkComplex_boxVertexAt_tripleBoundSet {n m r α : ℕ}
    (hn : 4 ≤ n) (hnr : n ≤ r) (hα : α < (m + 1) ^ n) :
    Nonempty ((stepLinkComplex n m (boxVertexAt n m α hα) r).Realization ≃ₕ
      ((stepLinkComplex n m (boxVertexAt n m α hα) r).restrict
        (tripleBoundSet n m (boxVertexAt n m α hα) r)).Realization) :=
  homotopyEquiv_stepLinkComplex_tripleBoundSet hn hnr (boxVertexAt_mem_gridBoxSet hα)

/-- For `4 ≤ n ≤ r` and `δ ∈ gridBoxSet n m`, `stepLinkComplex n m δ r` is homotopy equivalent
to its restriction to `quadBoundSet n m δ r`. -/
theorem homotopyEquiv_stepLinkComplex_quadBoundSet {n m r : ℕ} {δ : Fin n → ℤ}
    (hn : 4 ≤ n) (hnr : n ≤ r) (hδ : δ ∈ gridBoxSet n m) :
    Nonempty ((stepLinkComplex n m δ r).Realization ≃ₕ
      ((stepLinkComplex n m δ r).restrict (quadBoundSet n m δ r)).Realization) := by
  obtain ⟨e₁⟩ := homotopyEquiv_stepLinkComplex_tripleBoundSet hn hnr hδ
  obtain ⟨e₂⟩ := homotopyEquiv_tripleBoundSet_quadBoundSet hδ
  exact ⟨e₁.trans e₂⟩

/-- Corollary of the quadruple-sum reduction for `δ = boxVertexAt n m α hα`. -/
theorem homotopyEquiv_stepLinkComplex_boxVertexAt_quadBoundSet {n m r α : ℕ}
    (hn : 4 ≤ n) (hnr : n ≤ r) (hα : α < (m + 1) ^ n) :
    Nonempty ((stepLinkComplex n m (boxVertexAt n m α hα) r).Realization ≃ₕ
      ((stepLinkComplex n m (boxVertexAt n m α hα) r).restrict
        (quadBoundSet n m (boxVertexAt n m α hα) r)).Realization) :=
  homotopyEquiv_stepLinkComplex_quadBoundSet hn hnr (boxVertexAt_mem_gridBoxSet hα)

/-! ### 4. Strict Four-Coordinate Support Reduction (`sumoffour2`) -/

private lemma strictQuadSupportSet_subset_quadBoundSet {n m r : ℕ} {δ : Fin n → ℤ}
    (hr : 10 ≤ r) : strictQuadSupportSet n m δ r ⊆ quadBoundSet n m δ r := by
  intro x hx
  obtain ⟨hx_lt, hx_no⟩ := mem_strictQuadSupportSet_iff.mp hx
  have hx_tri : x ∈ tripleBoundSet n m δ r := by
    rw [← ltHalfFloorSet_eq_tripleBoundSet_of_ne (by omega) (by omega)]; exact hx_lt
  refine mem_quadBoundSet_iff.mpr ⟨hx_tri, fun S hS ↦ ?_⟩
  by_contra hgt; push Not at hgt
  have hnorm_sum := sum_add_compl_eq_intL1Norm x.1 S
  have hnorm_le : (intL1Norm x.1 : ℤ) ≤ r := by exact_mod_cast (mem_stepLinkSet_iff.mp x.2).2.2
  have hnonneg : 0 ≤ ∑ s ∈ Finset.univ \ S, |x.1 s| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hout_sum : ∑ s ∈ Finset.univ \ S, |x.1 s| = 0 := by omega
  have hout : ∀ s ∉ S, x.1 s = 0 := fun s hs ↦ abs_eq_zero.mp
    ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ abs_nonneg _).mp hout_sum s
      (Finset.mem_sdiff.mpr ⟨Finset.mem_univ s, hs⟩))
  exact hx_no ⟨S, hS, by omega, hout⟩

private lemma one_le_abs_of_quad_sum_eq {n m r : ℕ} {δ : Fin n → ℤ}
    {x : stepLinkSet n m δ r} (hx : x ∈ quadBoundSet n m δ r) {S : Finset (Fin n)}
    (hS : S.card = 4) (hsum : ∑ t ∈ S, |x.1 t| = (r : ℤ) - 1) :
    ∀ t ∈ S, 1 ≤ |x.1 t| := fun t ht ↦ by
  by_contra hlt; push Not at hlt
  have ht0 : |x.1 t| = 0 := le_antisymm (by omega) (abs_nonneg _)
  have htri := (mem_tripleBoundSet_iff.mp (mem_quadBoundSet_iff.mp hx).1).2
    (S.erase t) (by rw [Finset.card_erase_of_mem ht, hS])
  rw [← Finset.add_sum_erase S (fun s ↦ |x.1 s|) ht, ht0, zero_add] at hsum; omega

private lemma shrinkTowardZero_mem_strictQuadSupportSet_of_norm_lt {n m r : ℕ} {δ : Fin n → ℤ}
    (hδ : δ ∈ gridBoxSet n m) {x : stepLinkSet n m δ r} (hx : x ∈ ltHalfFloorSet n m δ r)
    {T : Finset (Fin n)} (hpos : antiLexLt 0 (shrinkTowardZero x.1 T))
    (hnorm : intL1Norm (shrinkTowardZero x.1 T) < r - 1) :
    (⟨shrinkTowardZero x.1 T, shrinkTowardZero_mem_stepLinkSet hδ x.2 hpos⟩ :
      stepLinkSet n m δ r) ∈ strictQuadSupportSet n m δ r := by
  refine mem_strictQuadSupportSet_iff.mpr ⟨mem_ltHalfFloorSet_iff.mpr
    ⟨fun i ↦ (abs_shrinkTowardZero_le x.1 T i).trans_lt ((mem_ltHalfFloorSet_iff.mp hx).1 i),
     fun j k hjk ↦ (add_le_add (abs_shrinkTowardZero_le x.1 T j)
       (abs_shrinkTowardZero_le x.1 T k)).trans ((mem_ltHalfFloorSet_iff.mp hx).2 j k hjk)⟩, ?_⟩
  rintro ⟨S, _, hSsum, _⟩
  have hle : ∑ i ∈ S, |shrinkTowardZero x.1 T i| ≤ (intL1Norm (shrinkTowardZero x.1 T) : ℤ) := by
    rw [natCast_intL1Norm]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) fun _ _ _ ↦ abs_nonneg _
  dsimp only at hSsum; omega

private lemma abs_sub_shrinkTowardZero_of_same_sign_ge {n : ℕ} {x u : Fin n → ℤ}
    {T : Finset (Fin n)} {t : Fin n} (htT : t ∈ T) (hxt : 1 ≤ |x t|) (hge : |x t| ≤ |u t|)
    (hsgn : intSgn (u t * x t) ≠ -1) :
    |u t - shrinkTowardZero x T t| = |u t| - |x t| + 1 := by
  have hnot : ¬ ((0 < u t ∧ x t < 0) ∨ (u t < 0 ∧ 0 < x t)) :=
    fun h ↦ hsgn (intSgn_mul_eq_neg_one_iff.mpr h)
  simp only [shrinkTowardZero_apply, htT, ↓reduceIte, ← Int.natCast_natAbs] at hxt hge ⊢
  split_ifs <;> omega

private lemma abs_sub_shrinkTowardZero_le_add_sub_one {n : ℕ} {x u : Fin n → ℤ}
    {T : Finset (Fin n)} {p : Fin n} (hpT : p ∈ T) (hxp : 1 ≤ |x p|) :
    |u p - shrinkTowardZero x T p| ≤ |u p| + |x p| - 1 := by
  simp only [shrinkTowardZero_apply, hpT, ↓reduceIte, ← Int.natCast_natAbs] at hxp ⊢
  split_ifs <;> omega

/-- Step I domination claim for the strict four-coordinate support reduction: if `x ∈ quadBoundSet`
is supported on a `4`-element set `S` with sum `r - 1`, `r ≥ 10`, and `x l ≥ 2` at an upper bound
`l` of `S`, then `shrinkTowardZero x S` lies in `strictQuadSupportSet` and dominates `x` inside
`quadBoundSet`. -/
theorem claim_sumoffour2_step1_closedNeighborhood_subset {n m r : ℕ} {δ : Fin n → ℤ}
    (hδ : δ ∈ gridBoxSet n m) (hr : 10 ≤ r) {x : stepLinkSet n m δ r}
    (hx : x ∈ quadBoundSet n m δ r) {S : Finset (Fin n)} (hS : S.card = 4)
    (hsum : ∑ t ∈ S, |x.1 t| = (r : ℤ) - 1) (hout : ∀ s ∉ S, x.1 s = 0)
    {l : Fin n} (hl_max : ∀ t ∈ S, t ≤ l) (hxl : 2 ≤ x.1 l) :
    antiLexLt 0 (shrinkTowardZero x.1 S) ∧
      ∃ y ∈ strictQuadSupportSet n m δ r, y.1 = shrinkTowardZero x.1 S ∧
        ∀ u ∈ quadBoundSet n m δ r, intL1Dist x.1 u.1 ≤ r → intL1Dist u.1 y.1 ≤ r := by
  have hge1 := one_le_abs_of_quad_sum_eq hx hS hsum
  have hx0 : ∀ t ∈ S, x.1 t ≠ 0 := fun t ht ↦ abs_pos.mp (by have := hge1 t ht; omega)
  have hpos : antiLexLt 0 (shrinkTowardZero x.1 S) :=
    antiLexLt_zero_shrinkTowardZero_of_two_le S hxl fun j hj ↦
      hout j fun hjS ↦ hj.not_ge (hl_max j hjS)
  have hnorm_lam : intL1Norm (shrinkTowardZero x.1 S) < r - 1 := by
    rw [intL1Norm_shrinkTowardZero, Finset.filter_true_of_mem hx0, hS]
    have := (mem_stepLinkSet_iff.mp x.2).2.2; omega
  let y : stepLinkSet n m δ r :=
    ⟨shrinkTowardZero x.1 S, shrinkTowardZero_mem_stepLinkSet hδ x.2 hpos⟩
  have hy_mem : y ∈ strictQuadSupportSet n m δ r :=
    shrinkTowardZero_mem_strictQuadSupportSet_of_norm_lt hδ
      (mem_tripleBoundSet_iff.mp (mem_quadBoundSet_iff.mp hx).1).1 hpos hnorm_lam
  refine ⟨hpos, y, hy_mem, rfl, fun u _ hxu ↦ ?_⟩
  let G := S.filter fun t ↦ |u.1 t| < |x.1 t| ∨ intSgn (u.1 t * x.1 t) = -1
  by_cases hG2 : 2 ≤ G.card
  · exact fourvertex_shrinkTowardZero hS hxu hG2
  · obtain ⟨p, hpS, hp_out⟩ :=
      exists_erase_disjoint_of_card_filter_le_one (by omega : 0 < S.card) hG2
    have h_er_card : (S.erase p).card = 3 := by rw [Finset.card_erase_of_mem hpS, hS]
    have h_er_d : ∑ t ∈ S.erase p, |u.1 t - shrinkTowardZero x.1 S t| =
        ∑ t ∈ S.erase p, |u.1 t| - ∑ t ∈ S.erase p, |x.1 t| + 3 := by
      have hterm : ∀ t ∈ S.erase p, |u.1 t - shrinkTowardZero x.1 S t| =
          |u.1 t| - |x.1 t| + 1 := fun t ht ↦ by
        have htS := (Finset.mem_erase.mp ht).2
        have hnot := hp_out t ht; rw [not_or] at hnot
        exact abs_sub_shrinkTowardZero_of_same_sign_ge htS (hge1 t htS) (not_lt.mp hnot.1) hnot.2
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        Finset.sum_const, h_er_card, nsmul_eq_mul, mul_one]; norm_num
    have hp_d := abs_sub_shrinkTowardZero_le_add_sub_one (u := u.1) hpS (hge1 p hpS)
    have hout_d : ∑ s ∈ Finset.univ \ S, |u.1 s - shrinkTowardZero x.1 S s| =
        ∑ s ∈ Finset.univ \ S, |u.1 s| := Finset.sum_congr rfl fun s hs ↦ by
      rw [shrinkTowardZero_apply_of_notMem x.1 (Finset.mem_sdiff.mp hs).2,
        hout s (Finset.mem_sdiff.mp hs).2, sub_zero]
    have hu_norm :
        |u.1 p| + ∑ t ∈ S.erase p, |u.1 t| + ∑ s ∈ Finset.univ \ S, |u.1 s| ≤ (r : ℤ) := by
      rw [Finset.add_sum_erase S (fun t ↦ |u.1 t|) hpS, sum_add_compl_eq_intL1Norm u.1 S]
      exact_mod_cast (mem_stepLinkSet_iff.mp u.2).2.2
    have hx_split : |x.1 p| + ∑ t ∈ S.erase p, |x.1 t| = (r : ℤ) - 1 := by
      rw [Finset.add_sum_erase S (fun t ↦ |x.1 t|) hpS]; exact hsum
    have hxp_lt := (mem_ltHalfFloorSet_iff.mp
      (mem_tripleBoundSet_iff.mp (mem_quadBoundSet_iff.mp hx).1).1).1 p
    have hx_pair := (mem_ltHalfFloorSet_iff.mp
      (mem_tripleBoundSet_iff.mp (mem_quadBoundSet_iff.mp hx).1).1).2
    have h3pair : 3 * |x.1 p| + ∑ t ∈ S.erase p, |x.1 t| ≤ 3 * (halfCeil r : ℤ) := by
      have hle := Finset.sum_le_sum fun t (ht : t ∈ S.erase p) ↦
        hx_pair p t (Finset.ne_of_mem_erase ht).symm
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.sum_const, h_er_card,
        nsmul_eq_mul, nsmul_eq_mul] at hle
      exact hle
    have hfl_def := halfFloor_def r; have hcl_def := halfCeil_def r
    have h2xp : 2 * |x.1 p| + 3 ≤ (r : ℤ) := by omega
    exact_mod_cast (show (intL1Dist u.1 (shrinkTowardZero x.1 S) : ℤ) ≤ r by
      rw [← sum_add_compl_eq_intL1Dist u.1 (shrinkTowardZero x.1 S) S, hout_d,
        ← Finset.add_sum_erase S (fun t ↦ |u.1 t - shrinkTowardZero x.1 S t|) hpS, h_er_d]
      omega)

/-- Step II domination claim for the strict four-coordinate support reduction: if
`x ∈ quadBoundSet` is supported on a `4`-element set `S` with sum `r - 1`, `r ≥ 10`, and
`x l = 1` at the maximum index `l` of `S`, then `shrinkTowardZero x (S.erase l)` lies in
`strictQuadSupportSet` and dominates `x` inside `quadBoundSet`. -/
theorem claim_sumoffour2_step2_closedNeighborhood_subset {n m r : ℕ} {δ : Fin n → ℤ}
    (hδ : δ ∈ gridBoxSet n m) (hr : 10 ≤ r) {x : stepLinkSet n m δ r}
    (hx : x ∈ quadBoundSet n m δ r) {S : Finset (Fin n)} (hS : S.card = 4)
    (hsum : ∑ t ∈ S, |x.1 t| = (r : ℤ) - 1) (hout : ∀ s ∉ S, x.1 s = 0)
    {l : Fin n} (hlS : l ∈ S) (hl_max : ∀ t ∈ S, t ≤ l) (hxl : x.1 l = 1) :
    antiLexLt 0 (shrinkTowardZero x.1 (S.erase l)) ∧
      ∃ y ∈ strictQuadSupportSet n m δ r, y.1 = shrinkTowardZero x.1 (S.erase l) ∧
        ∀ u ∈ quadBoundSet n m δ r, intL1Dist x.1 u.1 ≤ r → intL1Dist u.1 y.1 ≤ r := by
  let S' := S.erase l
  have hS' : S'.card = 3 := by rw [Finset.card_erase_of_mem hlS, hS]
  have hge1 := one_le_abs_of_quad_sum_eq hx hS hsum
  have hx0 : ∀ t ∈ S', x.1 t ≠ 0 := fun t ht ↦
    abs_pos.mp (by have := hge1 t (Finset.mem_erase.mp ht).2; omega)
  have hpos : antiLexLt 0 (shrinkTowardZero x.1 S') :=
    antiLexLt_zero_shrinkTowardZero_of_notMem (by omega : 0 < x.1 l)
      (Finset.notMem_erase l S) fun j hj ↦ hout j fun hjS ↦ hj.not_ge (hl_max j hjS)
  have hnorm_lam : intL1Norm (shrinkTowardZero x.1 S') < r - 1 := by
    rw [intL1Norm_shrinkTowardZero, Finset.filter_true_of_mem hx0, hS']
    have := (mem_stepLinkSet_iff.mp x.2).2.2; omega
  let y : stepLinkSet n m δ r :=
    ⟨shrinkTowardZero x.1 S', shrinkTowardZero_mem_stepLinkSet hδ x.2 hpos⟩
  have hy_mem : y ∈ strictQuadSupportSet n m δ r :=
    shrinkTowardZero_mem_strictQuadSupportSet_of_norm_lt hδ
      (mem_tripleBoundSet_iff.mp (mem_quadBoundSet_iff.mp hx).1).1 hpos hnorm_lam
  refine ⟨hpos, y, hy_mem, rfl, fun u _ hxu ↦ ?_⟩
  let G := S'.filter fun t ↦ |u.1 t| < |x.1 t| ∨ intSgn (u.1 t * x.1 t) = -1
  by_cases hG2 : 2 ≤ G.card
  · exact (threevertex_shrinkTowardZero hS' hxu hG2).trans (Nat.sub_le r 1)
  · obtain ⟨p, hpS', hp_out⟩ :=
      exists_erase_disjoint_of_card_filter_le_one (by omega : 0 < S'.card) hG2
    have h_er_card : (S'.erase p).card = 2 := by rw [Finset.card_erase_of_mem hpS', hS']
    have h_er_d : ∑ t ∈ S'.erase p, |u.1 t - shrinkTowardZero x.1 S' t| =
        ∑ t ∈ S'.erase p, |u.1 t| - ∑ t ∈ S'.erase p, |x.1 t| + 2 := by
      have hterm : ∀ t ∈ S'.erase p, |u.1 t - shrinkTowardZero x.1 S' t| =
          |u.1 t| - |x.1 t| + 1 := fun t ht ↦ by
        have htS' := (Finset.mem_erase.mp ht).2
        have htS := (Finset.mem_erase.mp htS').2
        have hnot := hp_out t ht; rw [not_or] at hnot
        exact abs_sub_shrinkTowardZero_of_same_sign_ge htS' (hge1 t htS) (not_lt.mp hnot.1) hnot.2
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        Finset.sum_const, h_er_card, nsmul_eq_mul, mul_one]; norm_num
    have hp_d := abs_sub_shrinkTowardZero_le_add_sub_one (u := u.1) hpS'
      (hge1 p (Finset.mem_erase.mp hpS').2)
    have hl_d : |u.1 l - shrinkTowardZero x.1 S' l| ≤ |u.1 l| + 1 := by
      rw [shrinkTowardZero_apply_of_notMem x.1 (Finset.notMem_erase l S), hxl]
      have := abs_sub (u.1 l) (1 : ℤ); norm_num at this; exact this
    have hout_d : ∑ s ∈ Finset.univ \ S, |u.1 s - shrinkTowardZero x.1 S' s| =
        ∑ s ∈ Finset.univ \ S, |u.1 s| := Finset.sum_congr rfl fun s hs ↦ by
      have hsS : s ∉ S := (Finset.mem_sdiff.mp hs).2
      have hsS' : s ∉ S' := fun h ↦ hsS (Finset.mem_erase.mp h).2
      rw [shrinkTowardZero_apply_of_notMem x.1 hsS', hout s hsS, sub_zero]
    have hu_norm :
        |u.1 l| + (|u.1 p| + ∑ t ∈ S'.erase p, |u.1 t|) +
          ∑ s ∈ Finset.univ \ S, |u.1 s| ≤ (r : ℤ) := by
      rw [Finset.add_sum_erase S' (fun t ↦ |u.1 t|) hpS',
        Finset.add_sum_erase S (fun t ↦ |u.1 t|) hlS, sum_add_compl_eq_intL1Norm u.1 S]
      exact_mod_cast (mem_stepLinkSet_iff.mp u.2).2.2
    have hx_split : |x.1 p| + ∑ t ∈ S'.erase p, |x.1 t| = (r : ℤ) - 2 := by
      have h1 : |x.1 l| + ∑ t ∈ S', |x.1 t| = (r : ℤ) - 1 := by
        rw [Finset.add_sum_erase S (fun t ↦ |x.1 t|) hlS]; exact hsum
      rw [Finset.add_sum_erase S' (fun t ↦ |x.1 t|) hpS']
      rw [hxl, abs_one] at h1; omega
    have hxp_lt := (mem_ltHalfFloorSet_iff.mp
      (mem_tripleBoundSet_iff.mp (mem_quadBoundSet_iff.mp hx).1).1).1 p
    have hx_pair := (mem_ltHalfFloorSet_iff.mp
      (mem_tripleBoundSet_iff.mp (mem_quadBoundSet_iff.mp hx).1).1).2
    have h2pair : 2 * |x.1 p| + ∑ t ∈ S'.erase p, |x.1 t| ≤ 2 * (halfCeil r : ℤ) := by
      have hle := Finset.sum_le_sum fun t (ht : t ∈ S'.erase p) ↦
        hx_pair p t (Finset.ne_of_mem_erase ht).symm
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.sum_const, h_er_card,
        nsmul_eq_mul, nsmul_eq_mul] at hle
      exact hle
    have hfl_def := halfFloor_def r; have hcl_def := halfCeil_def r
    have h2xp : 2 * |x.1 p| + 4 ≤ (r : ℤ) := by omega
    exact_mod_cast (show (intL1Dist u.1 (shrinkTowardZero x.1 S') : ℤ) ≤ r by
      rw [← sum_add_compl_eq_intL1Dist u.1 (shrinkTowardZero x.1 S') S, hout_d,
        ← Finset.add_sum_erase S (fun t ↦ |u.1 t - shrinkTowardZero x.1 S' t|) hlS,
        ← Finset.add_sum_erase S' (fun t ↦ |u.1 t - shrinkTowardZero x.1 S' t|) hpS', h_er_d]
      omega)

/-- For `10 ≤ r` and `δ ∈ gridBoxSet n m`, restricting `stepLinkComplex n m δ r` from
`quadBoundSet` to `strictQuadSupportSet` preserves homotopy type. -/
theorem homotopyEquiv_quadBoundSet_strictQuadSupportSet {n m r : ℕ} {δ : Fin n → ℤ}
    (hr : 10 ≤ r) (hδ : δ ∈ gridBoxSet n m) :
    Nonempty (((stepLinkComplex n m δ r).restrict (quadBoundSet n m δ r)).Realization ≃ₕ
      ((stepLinkComplex n m δ r).restrict (strictQuadSupportSet n m δ r)).Realization) := by
  let D₁ := quadBoundSet n m δ r
  let B : Set (stepLinkSet n m δ r) :=
    {z ∈ D₁ | ∃ S : Finset (Fin n), S.card = 4 ∧ ∑ t ∈ S, |z.1 t| = (r : ℤ) - 1 ∧
      (∀ s ∉ S, z.1 s = 0) ∧ ∃ l ∈ S, (∀ t ∈ S, t ≤ l) ∧ 2 ≤ z.1 l}
  let D₂ := D₁ \ B
  have hD₂_sub : D₂ ⊆ D₁ := Set.sdiff_subset
  have hD₃_sub : strictQuadSupportSet n m δ r ⊆ D₂ := fun x hx ↦
    ⟨strictQuadSupportSet_subset_quadBoundSet hr hx,
      fun ⟨_, S, hS, hsum, hout, _⟩ ↦
        (mem_strictQuadSupportSet_iff.mp hx).2 ⟨S, hS, by omega, hout⟩⟩
  have hstep1 : Nonempty (((stepLinkComplex n m δ r).restrict D₁).Realization ≃ₕ
      ((stepLinkComplex n m δ r).restrict D₂).Realization) := by
    refine (isFlag_stepLinkComplex n m δ r)
      |>.nonempty_homotopyEquiv_restrict_of_closedNeighborhood_subset
      hD₂_sub (finite_sdiff_stepLinkSet D₂ D₁) fun x hxD₁ hxD₂ ↦ ?_
    have hxB : x ∈ B := by by_contra hnot; exact hxD₂ ⟨hxD₁, hnot⟩
    obtain ⟨_, S, hS, hsum, hout, l, _, hl_max, hxl⟩ := hxB
    obtain ⟨_, y, hy_strict, _, hdom⟩ :=
      claim_sumoffour2_step1_closedNeighborhood_subset hδ hr hxD₁ hS hsum hout hl_max hxl
    exact adj_or_eq_of_dom (hD₃_sub hy_strict) hdom
  have hstep2 : Nonempty (((stepLinkComplex n m δ r).restrict D₂).Realization ≃ₕ
      ((stepLinkComplex n m δ r).restrict (strictQuadSupportSet n m δ r)).Realization) := by
    refine (isFlag_stepLinkComplex n m δ r)
      |>.nonempty_homotopyEquiv_restrict_of_closedNeighborhood_subset
      hD₃_sub (finite_sdiff_stepLinkSet (strictQuadSupportSet n m δ r) D₂) fun x hxD₂ hx_not ↦ ?_
    have hxD₁ : x ∈ D₁ := hxD₂.1
    have hx_lt : x ∈ ltHalfFloorSet n m δ r :=
      (mem_tripleBoundSet_iff.mp (mem_quadBoundSet_iff.mp hxD₁).1).1
    obtain ⟨S, hS, hsum_ge, hout⟩ : ∃ S : Finset (Fin n), S.card = 4 ∧
        ∑ t ∈ S, |x.1 t| ≥ (r : ℤ) - 1 ∧ ∀ s ∉ S, x.1 s = 0 := by
      by_contra hall; exact hx_not (mem_strictQuadSupportSet_iff.mpr ⟨hx_lt, hall⟩)
    have hsum : ∑ t ∈ S, |x.1 t| = (r : ℤ) - 1 :=
      le_antisymm ((mem_quadBoundSet_iff.mp hxD₁).2 S hS) hsum_ge
    have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
    let l : Fin n := S.max' hSne
    have hlS : l ∈ S := Finset.max'_mem S hSne
    have hl_max : ∀ t ∈ S, t ≤ l := fun t ht ↦ Finset.le_max' S t ht
    have hxl_ne : x.1 l ≠ 0 := abs_pos.mp
      (by have := one_le_abs_of_quad_sum_eq hxD₁ hS hsum l hlS; omega)
    have hxl_pos : 0 < x.1 l := pos_of_antiLexLt_zero_of_forall_gt_eq_zero
      (mem_stepLinkSet_iff.mp x.2).2.1 hxl_ne fun j hj ↦ hout j fun hjS ↦ hj.not_ge (hl_max j hjS)
    have hxl_one : x.1 l = 1 := by
      by_contra hne
      exact hxD₂.2 ⟨hxD₁, S, hS, hsum, hout, l, hlS, hl_max, by omega⟩
    obtain ⟨_, y, hy_strict, _, hdom⟩ :=
      claim_sumoffour2_step2_closedNeighborhood_subset hδ hr hxD₁ hS hsum hout hlS hl_max hxl_one
    exact adj_or_eq_of_dom hy_strict fun u huD₂ hxu ↦ hdom u huD₂.1 hxu
  obtain ⟨e₁⟩ := hstep1; obtain ⟨e₂⟩ := hstep2; exact ⟨e₁.trans e₂⟩

/-- For `5 ≤ n ≤ r`, `10 ≤ r`, and `δ ∈ gridBoxSet n m`, `stepLinkComplex n m δ r` is homotopy
equivalent to its restriction to `strictQuadSupportSet n m δ r`. -/
theorem homotopyEquiv_stepLinkComplex_strictQuadSupportSet {n m r : ℕ} {δ : Fin n → ℤ}
    (hn : 5 ≤ n) (hnr : n ≤ r) (hr : 10 ≤ r) (hδ : δ ∈ gridBoxSet n m) :
    Nonempty ((stepLinkComplex n m δ r).Realization ≃ₕ
      ((stepLinkComplex n m δ r).restrict (strictQuadSupportSet n m δ r)).Realization) := by
  obtain ⟨e₁⟩ := homotopyEquiv_stepLinkComplex_quadBoundSet (by omega) hnr hδ
  obtain ⟨e₂⟩ := homotopyEquiv_quadBoundSet_strictQuadSupportSet hr hδ
  exact ⟨e₁.trans e₂⟩

/-- Corollary of the strict four-coordinate support reduction for `δ = boxVertexAt n m α hα`. -/
theorem homotopyEquiv_stepLinkComplex_boxVertexAt_strictQuadSupportSet {n m r α : ℕ}
    (hn : 5 ≤ n) (hnr : n ≤ r) (hr : 10 ≤ r) (hα : α < (m + 1) ^ n) :
    Nonempty ((stepLinkComplex n m (boxVertexAt n m α hα) r).Realization ≃ₕ
      ((stepLinkComplex n m (boxVertexAt n m α hα) r).restrict
        (strictQuadSupportSet n m (boxVertexAt n m α hα) r)).Realization) :=
  homotopyEquiv_stepLinkComplex_strictQuadSupportSet hn hnr hr (boxVertexAt_mem_gridBoxSet hα)

end

end Papers.arxiv_2511_04238
