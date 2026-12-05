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

/-!
# Coordinate Bounds and Half-Scale Reductions on Step-Link Complexes

Single- and two-coordinate distance contraction lemmas and coordinatewise half-scale domination
reductions on $\Gamma_n^{\alpha, r}$ for `arXiv:2511.04238 (v1)` (*On the Vietoris-Rips
Complexes of Integer Lattices*), proved under standard Lean axioms.

## Main declarations
- Shrink helpers: `abs_shrinkTowardZero_singleton_self`, `shrinkTowardZero_singleton_ne`,
  `intL1Dist_self_shrinkTowardZero_singleton`, `abs_shrinkTowardZero_pair_left`,
  `abs_shrinkTowardZero_pair_right`, `shrinkTowardZero_pair_ne`,
  `intL1Dist_self_shrinkTowardZero_pair`.
- Lemma 3.2: `intL1Dist_shrinkTowardZero_singleton_le_sub_one_of_lt`,
  `intL1Dist_shrinkTowardZero_singleton_le_sub_one_of_opp_sign`, `onevetex_lt`,
  `onevetex_opp_sign`, `lemma_3_2_one_vertex`.
- Lemma 3.3: `homotopyEquiv_stepLinkComplex_leHalfFloorSet`,
  `homotopyEquiv_stepLinkComplex_boxVertexAt_leHalfFloorSet`.
- Lemma 3.4: `intL1Dist_shrinkTowardZero_pair_le_of_lt`,
  `intL1Dist_shrinkTowardZero_pair_le_of_opp_sign`, `twovertex_lt`, `twovertex_opp_sign`,
  `lemma_3_4_two_vertex`.
- Lemma 3.5: `homotopyEquiv_leHalfFloorSet_pairHalfCeilSet`,
  `homotopyEquiv_stepLinkComplex_pairHalfCeilSet`,
  `homotopyEquiv_stepLinkComplex_boxVertexAt_pairHalfCeilSet`.

## Source correspondence
- `Rips_Complexes_of_Integer_Lattices.tex` (`arXiv:2511.04238v1`):
  `\label{onevetex}` (L372–387), `\label{r/2}` (L390–428), `\label{twovertex}` (L430–449),
  `\label{xi+xj}` (L453–534).
-/

public section

namespace Papers.arxiv_2511_04238

open Set Combinatorics.Grid SimpleGraph TauCeti ContinuousMap
open scoped Topology.Homotopy

noncomputable section

/-! ### 1. Coordinate Shrink Helpers and Lemma 3.2 (`onevetex`) -/

/-- At coordinate `i` with `x i ≠ 0`, `|shrinkTowardZero x {i} i| = |x i| - 1`. -/
theorem abs_shrinkTowardZero_singleton_self {n : ℕ} {x : Fin n → ℤ} {i : Fin n}
    (hx : x i ≠ 0) : |shrinkTowardZero x {i} i| = |x i| - 1 := by
  rw [abs_shrinkTowardZero_apply]; simp [hx]

/-- Outside `{i}`, `shrinkTowardZero x {i}` agrees with `x`. -/
theorem shrinkTowardZero_singleton_ne {n : ℕ} (x : Fin n → ℤ) {i j : Fin n} (hij : j ≠ i) :
    shrinkTowardZero x {i} j = x j :=
  shrinkTowardZero_apply_of_notMem x (Finset.notMem_singleton.mpr hij)

/-- When `x i ≠ 0`, `intL1Dist x (shrinkTowardZero x {i}) = 1`. -/
theorem intL1Dist_self_shrinkTowardZero_singleton {n : ℕ} {x : Fin n → ℤ} {i : Fin n}
    (hx : x i ≠ 0) : intL1Dist x (shrinkTowardZero x {i}) = 1 := by
  rw [intL1Dist_shrinkTowardZero_self, Finset.filter_singleton]; simp [hx]

/-- At `i` with `x i ≠ 0`, `|shrinkTowardZero x {i, j} i| = |x i| - 1`. -/
theorem abs_shrinkTowardZero_pair_left {n : ℕ} {x : Fin n → ℤ} {i j : Fin n} (hx : x i ≠ 0) :
    |shrinkTowardZero x {i, j} i| = |x i| - 1 := by
  rw [abs_shrinkTowardZero_apply]; simp [hx]

/-- At `j` with `x j ≠ 0`, `|shrinkTowardZero x {i, j} j| = |x j| - 1`. -/
theorem abs_shrinkTowardZero_pair_right {n : ℕ} {x : Fin n → ℤ} {i j : Fin n} (hx : x j ≠ 0) :
    |shrinkTowardZero x {i, j} j| = |x j| - 1 := by
  rw [abs_shrinkTowardZero_apply]; simp [hx]

/-- Outside `{i, j}`, `shrinkTowardZero x {i, j}` agrees with `x`. -/
theorem shrinkTowardZero_pair_ne {n : ℕ} (x : Fin n → ℤ) {i j k : Fin n} (hki : k ≠ i)
    (hkj : k ≠ j) : shrinkTowardZero x {i, j} k = x k :=
  shrinkTowardZero_apply_of_notMem x (by simp [hki, hkj])

/-- When `i ≠ j`, `x i ≠ 0`, and `x j ≠ 0`, `intL1Dist x (shrinkTowardZero x {i, j}) = 2`. -/
theorem intL1Dist_self_shrinkTowardZero_pair {n : ℕ} {x : Fin n → ℤ} {i j : Fin n} (hij : i ≠ j)
    (hxi : x i ≠ 0) (hxj : x j ≠ 0) : intL1Dist x (shrinkTowardZero x {i, j}) = 2 := by
  rw [intL1Dist_shrinkTowardZero_self, Finset.filter_insert, Finset.filter_singleton]
  simp [hxi, hxj, hij]

private lemma natCast_intL1Dist_eq_add_erase {n : ℕ} (x y : Fin n → ℤ) (i : Fin n) :
    (intL1Dist x y : ℤ) = |x i - y i| + ∑ k ∈ Finset.univ.erase i, |x k - y k| := by
  rw [natCast_intL1Dist,
    ← Finset.add_sum_erase Finset.univ (fun k ↦ |x k - y k|) (Finset.mem_univ i)]

private lemma natCast_intL1Dist_eq_add_erase_pair {n : ℕ} (x y : Fin n → ℤ) {i j : Fin n}
    (hij : i ≠ j) : (intL1Dist x y : ℤ) = |x i - y i| + |x j - y j| +
      ∑ k ∈ (Finset.univ.erase i).erase j, |x k - y k| := by
  rw [natCast_intL1Dist_eq_add_erase x y i, ← Finset.add_sum_erase (Finset.univ.erase i)
    (fun k ↦ |x k - y k|) (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩), add_assoc]

private lemma one_le_abs_sub_of_lt_or_opp {a c : ℤ} (h : |c| < |a| ∨ intSgn (c * a) = -1) :
    1 ≤ |c - a| := by
  rcases h with hlt | hsgn
  · simp only [abs, max_def] at hlt ⊢; split_ifs at hlt ⊢ <;> omega
  · rw [intSgn_mul_eq_neg_one_iff] at hsgn; simp only [abs, max_def]; split_ifs <;> omega

private lemma abs_sub_shrink_eq {a b c : ℤ} (hab : |a - b| = 1) (hb : |b| = |a| - 1)
    (h : |c| < |a| ∨ intSgn (c * a) = -1) : |c - b| = |c - a| - 1 := by
  have h1 := h.imp id intSgn_mul_eq_neg_one_iff.mp
  simp only [abs, max_def] at hab hb h1 ⊢
  rcases h1 with hlt | ⟨hc, ha⟩ | ⟨hc, ha⟩
  · split_ifs at hab hb hlt ⊢ <;> omega
  · split_ifs at hab hb ⊢ <;> omega
  · split_ifs at hab hb ⊢ <;> omega

private lemma intL1Dist_add_one_eq_of_one_coord {n : ℕ} {x y z : Fin n → ℤ} {i : Fin n}
    (hxi : |x i - y i| = 1) (hyi : |y i| = |x i| - 1)
    (hyj : ∀ j : Fin n, j ≠ i → y j = x j)
    (h : |z i| < |x i| ∨ intSgn (z i * x i) = -1) : intL1Dist z y + 1 = intL1Dist z x := by
  have hcast : (intL1Dist z y : ℤ) + 1 = (intL1Dist z x : ℤ) := by
    rw [natCast_intL1Dist_eq_add_erase z y i, natCast_intL1Dist_eq_add_erase z x i]
    have hrest : ∑ k ∈ Finset.univ.erase i, |z k - y k| =
        ∑ k ∈ Finset.univ.erase i, |z k - x k| :=
      Finset.sum_congr rfl fun k hk ↦ by rw [hyj k (Finset.ne_of_mem_erase hk)]
    rw [hrest, abs_sub_shrink_eq hxi hyi h]; have := one_le_abs_sub_of_lt_or_opp h; omega
  omega

private lemma abs_coord_sub_eq_one_of_intL1Dist_eq_one {n : ℕ} {x y : Fin n → ℤ} {i : Fin n}
    (hdist : intL1Dist x y = 1) (hyj : ∀ j : Fin n, j ≠ i → y j = x j) : |x i - y i| = 1 := by
  have hcast := natCast_intL1Dist_eq_add_erase x y i
  have hrest : ∑ k ∈ Finset.univ.erase i, |x k - y k| = 0 :=
    Finset.sum_eq_zero fun k hk ↦ by rw [hyj k (Finset.ne_of_mem_erase hk), sub_self, abs_zero]
  rw [hdist, hrest, add_zero] at hcast; exact hcast.symm

private lemma shrink_singleton_dist_aux {n r : ℕ} {x z : Fin n → ℤ} {i : Fin n}
    (hne : x i ≠ 0) (hxz : intL1Dist x z ≤ r)
    (h : |z i| < |x i| ∨ intSgn (z i * x i) = -1) :
    intL1Dist z (shrinkTowardZero x {i}) ≤ r - 1 := by
  have hxi := abs_coord_sub_eq_one_of_intL1Dist_eq_one
    (intL1Dist_self_shrinkTowardZero_singleton hne) fun _ hj ↦ shrinkTowardZero_singleton_ne x hj
  have heq := intL1Dist_add_one_eq_of_one_coord hxi (abs_shrinkTowardZero_singleton_self hne)
    (fun _ hj ↦ shrinkTowardZero_singleton_ne x hj) h
  rw [intL1Dist_comm x z] at hxz; omega

/-- Vector form of the single-coordinate distance drop for `shrinkTowardZero x {i}` when
`|z i| < |x i|`. -/
theorem intL1Dist_shrinkTowardZero_singleton_le_sub_one_of_lt {n r : ℕ} {x z : Fin n → ℤ}
    {i : Fin n} (hxz : intL1Dist x z ≤ r) (hlt : |z i| < |x i|) :
    intL1Dist z (shrinkTowardZero x {i}) ≤ r - 1 :=
  shrink_singleton_dist_aux (fun h0 ↦ by rw [h0, abs_zero] at hlt; exact (abs_nonneg _).not_gt hlt)
    hxz (Or.inl hlt)

/-- Vector form of the single-coordinate distance drop for `shrinkTowardZero x {i}` under an
opposite-sign coordinate. -/
theorem intL1Dist_shrinkTowardZero_singleton_le_sub_one_of_opp_sign {n r : ℕ} {x z : Fin n → ℤ}
    {i : Fin n} (hxz : intL1Dist x z ≤ r) (hsgn : intSgn (z i * x i) = -1) :
    intL1Dist z (shrinkTowardZero x {i}) ≤ r - 1 :=
  shrink_singleton_dist_aux (fun h0 ↦ by simp [h0] at hsgn) hxz (Or.inr hsgn)

private lemma onevetex_aux {n m r : ℕ} {δ : Fin n → ℤ}
    {Δ : AbstractSimplicialComplex (stepLinkSet n m δ r)}
    (hΔ : Δ ≤ stepLinkComplex n m δ r) {x y z : stepLinkSet n m δ r}
    (hz : Δ.oneSkeleton.Adj x z) {i : Fin n} (hdist : intL1Dist x.1 y.1 = 1)
    (hyi : |y.1 i| = |x.1 i| - 1) (hyj : ∀ j : Fin n, j ≠ i → y.1 j = x.1 j)
    (h : |z.1 i| < |x.1 i| ∨ intSgn (z.1 i * x.1 i) = -1) : intL1Dist z.1 y.1 ≤ r - 1 := by
  have hxz :=
    (oneSkeleton_stepLinkComplex_adj.mp (AbstractSimplicialComplex.oneSkeleton_mono hΔ hz)).2
  have heq := intL1Dist_add_one_eq_of_one_coord
    (abs_coord_sub_eq_one_of_intL1Dist_eq_one hdist hyj) hyi hyj h
  rw [intL1Dist_comm x.1 z.1] at hxz; omega

/-- Single-coordinate distance drop: if `|z_i| < |x_i|` in `Δ ≤ stepLinkComplex n m δ r` with
`z ∈ lk(x, Δ)`, `d(x, y) = 1`, `|y_i| = |x_i| - 1`, and `y_j = x_j` for `j ≠ i`, then
`d(z, y) ≤ r - 1`. -/
theorem onevetex_lt {n m r : ℕ} {δ : Fin n → ℤ}
    {Δ : AbstractSimplicialComplex (stepLinkSet n m δ r)}
    (hΔ : Δ ≤ stepLinkComplex n m δ r) {x y z : stepLinkSet n m δ r}
    (hz : Δ.oneSkeleton.Adj x z) {i : Fin n} (hdist : intL1Dist x.1 y.1 = 1)
    (hyi : |y.1 i| = |x.1 i| - 1) (hyj : ∀ j : Fin n, j ≠ i → y.1 j = x.1 j)
    (hlt : |z.1 i| < |x.1 i|) : intL1Dist z.1 y.1 ≤ r - 1 :=
  onevetex_aux hΔ hz hdist hyi hyj (Or.inl hlt)

/-- Single-coordinate distance drop under an opposite-sign coordinate: if `sgn(z_i x_i) = -1` in
`Δ ≤ stepLinkComplex n m δ r` with `z ∈ lk(x, Δ)`, `d(x, y) = 1`, `|y_i| = |x_i| - 1`, and
`y_j = x_j` for `j ≠ i`, then `d(z, y) ≤ r - 1`. -/
theorem onevetex_opp_sign {n m r : ℕ} {δ : Fin n → ℤ}
    {Δ : AbstractSimplicialComplex (stepLinkSet n m δ r)}
    (hΔ : Δ ≤ stepLinkComplex n m δ r) {x y z : stepLinkSet n m δ r}
    (hz : Δ.oneSkeleton.Adj x z) {i : Fin n} (hdist : intL1Dist x.1 y.1 = 1)
    (hyi : |y.1 i| = |x.1 i| - 1) (hyj : ∀ j : Fin n, j ≠ i → y.1 j = x.1 j)
    (hsgn : intSgn (z.1 i * x.1 i) = -1) :
    intL1Dist z.1 y.1 ≤ r - 1 :=
  onevetex_aux hΔ hz hdist hyi hyj (Or.inr hsgn)

/-- Combined single-coordinate distance drop in `Δ ≤ stepLinkComplex n m δ r`. -/
theorem lemma_3_2_one_vertex {n m r : ℕ} {δ : Fin n → ℤ}
    {Δ : AbstractSimplicialComplex (stepLinkSet n m δ r)}
    (hΔ : Δ ≤ stepLinkComplex n m δ r) {x y z : stepLinkSet n m δ r}
    (hz : Δ.oneSkeleton.Adj x z) {i : Fin n} (hdist : intL1Dist x.1 y.1 = 1)
    (hyi : |y.1 i| = |x.1 i| - 1) (hyj : ∀ j : Fin n, j ≠ i → y.1 j = x.1 j) :
    (|z.1 i| < |x.1 i| → intL1Dist z.1 y.1 ≤ r - 1) ∧
      ((|x.1 i| ≤ |z.1 i| ∧ intSgn (z.1 i * x.1 i) = -1) → intL1Dist z.1 y.1 ≤ r - 1) :=
  ⟨fun hlt ↦ onevetex_lt hΔ hz hdist hyi hyj hlt,
    fun ⟨_, hsgn⟩ ↦ onevetex_opp_sign hΔ hz hdist hyi hyj hsgn⟩

/-! ### 2. Homotopy Reduction to `leHalfFloorSet` (Lemma 3.3, `r/2`) -/

private def restrictUnivHomeomorph {ι : Type*} (K : AbstractSimplicialComplex ι) :
    (K.restrict Set.univ).Realization ≃ₜ K.Realization :=
  (K.restrictRealizationHomeomorph Set.univ).trans
    ((Homeomorph.setCongr (s := {x : K.Realization | (x.1.support : Set ι) ⊆ Set.univ})
      (t := Set.univ) (Set.eq_univ_of_forall fun _ ↦ Set.subset_univ _)).trans
      (Homeomorph.Set.univ K.Realization))

private lemma finite_sdiff_stepLinkSet {n m r : ℕ} {δ : Fin n → ℤ}
    (B S : Set (stepLinkSet n m δ r)) : (S \ B).Finite := by
  have : Finite (stepLinkSet n m δ r) := (finite_stepLinkSet n m δ r).to_subtype
  exact Set.toFinite (S \ B)

private lemma eq_of_abs_eq_of_intSgn_ne_neg_one {a b : ℤ} (hb : b ≠ 0) (habs : |a| = |b|)
    (hsgn : intSgn (a * b) ≠ -1) : a = b := by
  rcases abs_eq_abs.mp habs with rfl | rfl
  · rfl
  · rw [neg_mul] at hsgn
    exact absurd (intSgn_of_neg (neg_lt_zero.mpr (mul_self_pos.mpr hb))) hsgn

private lemma antiLexLt_zero_shrinkTowardZero_singleton_of_two_le {n : ℕ} {x : Fin n → ℤ}
    (hx : antiLexLt 0 x) {s : Fin n} (hs : 2 ≤ |x s|) :
    antiLexLt 0 (shrinkTowardZero x {s}) := by
  obtain ⟨k, hk_pos, hk_gt⟩ := antiLexLt_zero_iff.mp hx
  rcases lt_trichotomy k s with hks | rfl | hsk
  · exact absurd (hk_gt s hks) (by intro h0; simp [h0] at hs)
  · exact antiLexLt_zero_shrinkTowardZero_of_two_le {k} (by rwa [abs_of_pos hk_pos] at hs) hk_gt
  · exact antiLexLt_zero_shrinkTowardZero_of_notMem hk_pos (Finset.notMem_singleton.mpr hsk.ne')
      hk_gt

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
    rw [natCast_intL1Norm, ← Finset.add_sum_erase Finset.univ (fun k ↦ |x.1 k|) (Finset.mem_univ i),
      ← Finset.add_sum_erase (Finset.univ.erase i) (fun k ↦ |x.1 k|)
        (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩), add_assoc]
  have h2 : (intL1Norm x.1 : ℤ) ≤ (r : ℤ) := by exact_mod_cast (mem_stepLinkSet_iff.mp x.2).2.2
  linarith

private lemma intL1Dist_shrink_singleton_of_eq_coord {n : ℕ} {p q : Fin n → ℤ} {s : Fin n}
    (hps : p s ≠ 0) (hqs : q s = p s) : (intL1Dist q (shrinkTowardZero p {s}) : ℤ) ≤
      1 + (∑ k ∈ Finset.univ.erase s, |q k| + ∑ k ∈ Finset.univ.erase s, |p k|) := by
  have hself : |q s - shrinkTowardZero p {s} s| = 1 := by
    rw [hqs]
    exact abs_coord_sub_eq_one_of_intL1Dist_eq_one (intL1Dist_self_shrinkTowardZero_singleton hps)
      fun _ hj ↦ shrinkTowardZero_singleton_ne p hj
  have hsum : ∑ k ∈ Finset.univ.erase s, |q k - shrinkTowardZero p {s} k| ≤
      ∑ k ∈ Finset.univ.erase s, |q k| + ∑ k ∈ Finset.univ.erase s, |p k| := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun k hk ↦ by
      rw [shrinkTowardZero_singleton_ne p (Finset.ne_of_mem_erase hk)]; exact abs_sub _ _
  calc (intL1Dist q (shrinkTowardZero p {s}) : ℤ)
      = |q s - shrinkTowardZero p {s} s| +
          ∑ k ∈ Finset.univ.erase s, |q k - shrinkTowardZero p {s} k| :=
        natCast_intL1Dist_eq_add_erase q _ s
    _ ≤ 1 + (∑ k ∈ Finset.univ.erase s, |q k| + ∑ k ∈ Finset.univ.erase s, |p k|) := by
        rw [hself]; exact add_le_add_right hsum 1

private lemma leHalfFloor_step_dist_le {n m r : ℕ} {δ : Fin n → ℤ}
    {u v : stepLinkSet n m δ r} {s : Fin n} {t : ℕ}
    (hs : |u.1 s| = (halfFloor r : ℤ) + (t : ℤ) + 1)
    (hv_le : |v.1 s| ≤ (halfFloor r : ℤ) + (t : ℤ) + 1)
    (huv : intL1Dist u.1 v.1 ≤ r) : intL1Dist (shrinkTowardZero u.1 {s}) v.1 ≤ r := by
  have hus_ne : u.1 s ≠ 0 := fun h0 ↦ by rw [h0, abs_zero] at hs; omega
  rw [intL1Dist_comm]
  by_cases hcase : |v.1 s| < |u.1 s| ∨ intSgn (v.1 s * u.1 s) = -1
  · exact (shrink_singleton_dist_aux hus_ne huv hcase).trans (Nat.sub_le r 1)
  · push Not at hcase
    have hvs_eq : v.1 s = u.1 s :=
      eq_of_abs_eq_of_intSgn_ne_neg_one hus_ne (le_antisymm (by omega) hcase.1) hcase.2
    have hbound := (intL1Dist_shrink_singleton_of_eq_coord hus_ne hvs_eq).trans
      (add_le_add_right (add_le_add (sum_erase_le_of_stepLinkSet v s)
        (sum_erase_le_of_stepLinkSet u s)) 1)
    have hvs_abs : |v.1 s| = |u.1 s| := congrArg abs hvs_eq
    have hfl_up : (r : ℤ) ≤ 2 * (halfFloor r : ℤ) + 1 := by rw [halfFloor_def]; omega
    have ht0 := Int.natCast_nonneg t
    exact_mod_cast hbound.trans (by omega : 1 + ((r : ℤ) - |v.1 s| + ((r : ℤ) - |u.1 s|)) ≤ r)

/-- For `r ≥ 2` and `δ ∈ gridBoxSet n m`, `stepLinkComplex n m δ r` is homotopy equivalent to its
restriction to `{x | ∀ i, |x_i| ≤ ⌊r/2⌋}`. -/
theorem homotopyEquiv_stepLinkComplex_leHalfFloorSet {n m r : ℕ} {δ : Fin n → ℤ}
    (hδ : δ ∈ gridBoxSet n m) (hr : 2 ≤ r) :
    Nonempty ((stepLinkComplex n m δ r).Realization ≃ₕ
      ((stepLinkComplex n m δ r).restrict (leHalfFloorSet n m δ r)).Realization) := by
  let K := stepLinkComplex n m δ r
  let boundSet (M : ℕ) : Set (stepLinkSet n m δ r) := {x | ∀ i : Fin n, |x.1 i| ≤ (M : ℤ)}
  have hfl : 1 ≤ halfFloor r := by rw [halfFloor_def]; omega
  have hstep : ∀ t : ℕ, Nonempty ((K.restrict (boundSet (halfFloor r + t))).Realization ≃ₕ
      (K.restrict (leHalfFloorSet n m δ r)).Realization) := by
    intro t; induction t with
    | zero =>
      have hEq : boundSet (halfFloor r + 0) = leHalfFloorSet n m δ r := by
        ext x; simp [boundSet, leHalfFloorSet_def]
      rw [hEq]; exact ⟨ContinuousMap.HomotopyEquiv.refl _⟩
    | succ t ih =>
      let S := boundSet (halfFloor r + (t + 1))
      let B := boundSet (halfFloor r + t)
      have hBS : B ⊆ S := fun x hx i ↦ (hx i).trans (by omega)
      have hdom : ∀ u ∈ S, u ∉ B → ∃ lam ∈ B, ∀ v ∈ S,
          (v = u ∨ K.oneSkeleton.Adj u v) → (v = lam ∨ K.oneSkeleton.Adj lam v) := by
        intro u huS huB
        obtain ⟨s, hs⟩ : ∃ s : Fin n, |u.1 s| = (halfFloor r : ℤ) + (t : ℤ) + 1 := by
          by_contra hall; push Not at hall
          exact huB fun i ↦ by have := huS i; have := hall i; omega
        have hus_ge : 2 ≤ |u.1 s| := by omega
        have hus_ne : u.1 s ≠ 0 := fun h0 ↦ by rw [h0, abs_zero] at hus_ge; omega
        have hpos := antiLexLt_zero_shrinkTowardZero_singleton_of_two_le
          (mem_stepLinkSet_iff.mp u.2).2.1 hus_ge
        let lam : stepLinkSet n m δ r :=
          ⟨shrinkTowardZero u.1 {s}, shrinkTowardZero_mem_stepLinkSet hδ u.2 hpos⟩
        have hlamB : lam ∈ B := fun i ↦ by
          by_cases his : i = s
          · subst his; dsimp only [lam]; rw [abs_shrinkTowardZero_singleton_self hus_ne, hs]; omega
          · dsimp only [lam]; rw [shrinkTowardZero_singleton_ne u.1 his]; have hi_le := huS i
            by_contra hlt; push Not at hlt
            have hiu : (halfFloor r : ℤ) + (t : ℤ) + 1 ≤ |u.1 i| := by omega
            have hle_sum : |u.1 i| ≤ ∑ k ∈ Finset.univ.erase s, |u.1 k| :=
              Finset.single_le_sum (f := fun k ↦ |u.1 k|) (fun _ _ ↦ abs_nonneg _)
                (Finset.mem_erase.mpr ⟨his, Finset.mem_univ i⟩)
            have hu1 := sum_erase_le_of_stepLinkSet u s
            have hfl_up : (r : ℤ) ≤ 2 * (halfFloor r : ℤ) + 1 := by rw [halfFloor_def]; omega
            have ht0 := Int.natCast_nonneg t; omega
        refine ⟨lam, hlamB, fun v hvS huv ↦ ?_⟩
        by_cases hv_lam : v = lam
        · exact Or.inl hv_lam
        · refine Or.inr (oneSkeleton_stepLinkComplex_adj.mpr ⟨Ne.symm hv_lam, ?_⟩)
          rcases huv with rfl | hadj
          · rw [intL1Dist_comm, intL1Dist_self_shrinkTowardZero_singleton hus_ne]; omega
          · exact leHalfFloor_step_dist_le hs (by have := hvS s; exact_mod_cast this)
              (oneSkeleton_stepLinkComplex_adj.mp hadj).2
      obtain ⟨e⟩ := (isFlag_stepLinkComplex n m δ
        r).nonempty_homotopyEquiv_restrict_of_closedNeighborhood_subset hBS
        (finite_sdiff_stepLinkSet B S) hdom
      obtain ⟨e₂⟩ := ih; exact ⟨e.trans e₂⟩
  have huniv : boundSet (halfFloor r + (r - halfFloor r)) = Set.univ := by
    ext x; simp only [boundSet, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    intro i; have := natAbs_le_of_mem_stepLinkSet x.2 i
    have hfl_le : halfFloor r ≤ r := by rw [halfFloor_def]; omega
    rw [← Int.natCast_natAbs]; omega
  obtain ⟨e⟩ := hstep (r - halfFloor r); rw [huniv] at e
  exact ⟨(restrictUnivHomeomorph K).symm.toHomotopyEquiv.trans e⟩

/-- Half-floor restriction homotopy equivalence specialized to `δ = boxVertexAt n m α hα`. -/
theorem homotopyEquiv_stepLinkComplex_boxVertexAt_leHalfFloorSet {n m r α : ℕ}
    (hα : α < (m + 1) ^ n) (hr : 2 ≤ r) :
    Nonempty ((stepLinkComplex n m (boxVertexAt n m α hα) r).Realization ≃ₕ
      ((stepLinkComplex n m (boxVertexAt n m α hα) r).restrict
        (leHalfFloorSet n m (boxVertexAt n m α hα) r)).Realization) :=
  homotopyEquiv_stepLinkComplex_leHalfFloorSet (boxVertexAt_mem_gridBoxSet hα) hr

/-! ### 3. Two-Coordinate Distance Contraction (Lemma 3.4, `twovertex`) -/

private lemma abs_coord_sub_pair_eq_one {n : ℕ} {x y : Fin n → ℤ} {i j : Fin n} (hij : i ≠ j)
    (hdist : intL1Dist x y = 2) (hyi : |y i| = |x i| - 1) (hyj : |y j| = |x j| - 1)
    (hyk : ∀ k : Fin n, k ∉ ({i, j} : Finset (Fin n)) → y k = x k) :
    |x i - y i| = 1 ∧ |x j - y j| = 1 := by
  have hcast := natCast_intL1Dist_eq_add_erase_pair x y hij
  have hrest : ∑ k ∈ (Finset.univ.erase i).erase j, |x k - y k| = 0 :=
    Finset.sum_eq_zero fun k hk ↦ by
      have hkj := Finset.ne_of_mem_erase hk
      have hki := Finset.ne_of_mem_erase (Finset.mem_erase.mp hk).2
      rw [hyk k (by simp [hki, hkj]), sub_self, abs_zero]
  rw [hdist, hrest, add_zero] at hcast
  have hi_ge : 1 ≤ |x i - y i| := by simp only [abs, max_def] at hyi ⊢; split_ifs at hyi ⊢ <;> omega
  have hj_ge : 1 ≤ |x j - y j| := by simp only [abs, max_def] at hyj ⊢; split_ifs at hyj ⊢ <;> omega
  omega

private lemma intL1Dist_le_of_two_coords {n : ℕ} {x y z : Fin n → ℤ} {i j : Fin n} (hij : i ≠ j)
    (hxi : |x i - y i| = 1) (hxj : |x j - y j| = 1) (hyi : |y i| = |x i| - 1)
    (hyj : |y j| = |x j| - 1) (hyk : ∀ k : Fin n, k ∉ ({i, j} : Finset (Fin n)) → y k = x k)
    (h : (|z i| < |x i| ∨ |z j| < |x j|) ∨
      (intSgn (z i * x i) = -1 ∨ intSgn (z j * x j) = -1)) : intL1Dist z y ≤ intL1Dist z x := by
  have hdrop : ∀ s t : Fin n, |x s - y s| = 1 → |x t - y t| = 1 → |y s| = |x s| - 1 →
      (|z s| < |x s| ∨ intSgn (z s * x s) = -1) →
      |z s - y s| + |z t - y t| ≤ |z s - x s| + |z t - x t| := fun s t hxs hxt hys hs ↦ by
    have h1 := abs_sub_shrink_eq hxs hys hs
    have h2 : |z t - y t| ≤ |z t - x t| + 1 := by have := abs_sub_le (z t) (x t) (y t); omega
    have := one_le_abs_sub_of_lt_or_opp hs; omega
  have hpair : |z i - y i| + |z j - y j| ≤ |z i - x i| + |z j - x j| := by
    rcases h with (hi | hj) | (hi | hj)
    · exact hdrop i j hxi hxj hyi (Or.inl hi)
    · rw [add_comm |z i - y i|, add_comm |z i - x i|]; exact hdrop j i hxj hxi hyj (Or.inl hj)
    · exact hdrop i j hxi hxj hyi (Or.inr hi)
    · rw [add_comm |z i - y i|, add_comm |z i - x i|]; exact hdrop j i hxj hxi hyj (Or.inr hj)
  have hcast : (intL1Dist z y : ℤ) ≤ (intL1Dist z x : ℤ) := by
    rw [natCast_intL1Dist_eq_add_erase_pair z y hij, natCast_intL1Dist_eq_add_erase_pair z x hij]
    have hrest : ∑ k ∈ (Finset.univ.erase i).erase j, |z k - y k| =
        ∑ k ∈ (Finset.univ.erase i).erase j, |z k - x k| :=
      Finset.sum_congr rfl fun k hk ↦ by
        have hkj := Finset.ne_of_mem_erase hk
        have hki := Finset.ne_of_mem_erase (Finset.mem_erase.mp hk).2
        rw [hyk k (by simp [hki, hkj])]
    exact add_le_add hpair hrest.le
  exact_mod_cast hcast

private lemma shrink_pair_dist_aux {n r : ℕ} {x z : Fin n → ℤ} {i j : Fin n} (hij : i ≠ j)
    (hxi : x i ≠ 0) (hxj : x j ≠ 0) (hxz : intL1Dist x z ≤ r)
    (h : (|z i| < |x i| ∨ |z j| < |x j|) ∨
      (intSgn (z i * x i) = -1 ∨ intSgn (z j * x j) = -1)) :
    intL1Dist z (shrinkTowardZero x {i, j}) ≤ r := by
  have hpair := abs_coord_sub_pair_eq_one hij (intL1Dist_self_shrinkTowardZero_pair hij hxi hxj)
    (abs_shrinkTowardZero_pair_left hxi) (abs_shrinkTowardZero_pair_right hxj)
    fun _ hk ↦ shrinkTowardZero_apply_of_notMem x hk
  have hle := intL1Dist_le_of_two_coords hij hpair.1 hpair.2 (abs_shrinkTowardZero_pair_left hxi)
    (abs_shrinkTowardZero_pair_right hxj) (fun _ hk ↦ shrinkTowardZero_apply_of_notMem x hk) h
  rw [intL1Dist_comm x z] at hxz; exact hle.trans hxz

/-- General vector form of two-coordinate distance contraction under a coordinate magnitude
decrease for `shrinkTowardZero x {i, j}`. -/
theorem intL1Dist_shrinkTowardZero_pair_le_of_lt {n r : ℕ} {x z : Fin n → ℤ} {i j : Fin n}
    (hij : i ≠ j) (hxi : x i ≠ 0) (hxj : x j ≠ 0) (hxz : intL1Dist x z ≤ r)
    (hlt : |z i| < |x i| ∨ |z j| < |x j|) :
    intL1Dist z (shrinkTowardZero x {i, j}) ≤ r :=
  shrink_pair_dist_aux hij hxi hxj hxz (Or.inl hlt)

/-- General vector form of two-coordinate distance contraction under opposite signs for
`shrinkTowardZero x {i, j}`. -/
theorem intL1Dist_shrinkTowardZero_pair_le_of_opp_sign {n r : ℕ} {x z : Fin n → ℤ} {i j : Fin n}
    (hij : i ≠ j) (hxi : x i ≠ 0) (hxj : x j ≠ 0) (hxz : intL1Dist x z ≤ r)
    (hsgn : intSgn (z i * x i) = -1 ∨ intSgn (z j * x j) = -1) :
    intL1Dist z (shrinkTowardZero x {i, j}) ≤ r :=
  shrink_pair_dist_aux hij hxi hxj hxz (Or.inr hsgn)

private lemma twovertex_aux {n m r : ℕ} {δ : Fin n → ℤ}
    {Δ : AbstractSimplicialComplex (stepLinkSet n m δ r)}
    (hΔ : Δ ≤ stepLinkComplex n m δ r) {x y z : stepLinkSet n m δ r}
    (hz : Δ.oneSkeleton.Adj x z) {i j : Fin n} (hij : i ≠ j) (hdist : intL1Dist x.1 y.1 = 2)
    (hyi : |y.1 i| = |x.1 i| - 1) (hyj : |y.1 j| = |x.1 j| - 1)
    (hyk : ∀ k : Fin n, k ∉ ({i, j} : Finset (Fin n)) → y.1 k = x.1 k)
    (h : (|z.1 i| < |x.1 i| ∨ |z.1 j| < |x.1 j|) ∨
      (intSgn (z.1 i * x.1 i) = -1 ∨ intSgn (z.1 j * x.1 j) = -1)) : intL1Dist z.1 y.1 ≤ r := by
  have hxz :=
    (oneSkeleton_stepLinkComplex_adj.mp (AbstractSimplicialComplex.oneSkeleton_mono hΔ hz)).2
  have hpair := abs_coord_sub_pair_eq_one hij hdist hyi hyj hyk
  have hle := intL1Dist_le_of_two_coords hij hpair.1 hpair.2 hyi hyj hyk h
  rw [intL1Dist_comm x.1 z.1] at hxz; exact hle.trans hxz

/-- If `|z_i| < |x_i|` or `|z_j| < |x_j|` in `Δ ≤ stepLinkComplex n m δ r` with
`Δ.oneSkeleton.Adj x z`, `d(x, y) = 2`, `|y_i| = |x_i| - 1`, `|y_j| = |x_j| - 1`, and `y_k = x_k`
for `k ∉ {i, j}`, then `d(z, y) ≤ r`. -/
theorem twovertex_lt {n m r : ℕ} {δ : Fin n → ℤ}
    {Δ : AbstractSimplicialComplex (stepLinkSet n m δ r)}
    (hΔ : Δ ≤ stepLinkComplex n m δ r) {x y z : stepLinkSet n m δ r}
    (hz : Δ.oneSkeleton.Adj x z) {i j : Fin n} (hij : i ≠ j) (hdist : intL1Dist x.1 y.1 = 2)
    (hyi : |y.1 i| = |x.1 i| - 1) (hyj : |y.1 j| = |x.1 j| - 1)
    (hyk : ∀ k : Fin n, k ∉ ({i, j} : Finset (Fin n)) → y.1 k = x.1 k)
    (hlt : |z.1 i| < |x.1 i| ∨ |z.1 j| < |x.1 j|) : intL1Dist z.1 y.1 ≤ r :=
  twovertex_aux hΔ hz hij hdist hyi hyj hyk (Or.inl hlt)

/-- If `(|z_i| ≥ |x_i| ∧ sgn(z_i x_i) = -1)` or `(|z_j| ≥ |x_j| ∧ sgn(z_j x_j) = -1)` in
`Δ ≤ stepLinkComplex n m δ r` with `Δ.oneSkeleton.Adj x z`, `d(x, y) = 2`, `|y_i| = |x_i| - 1`,
`|y_j| = |x_j| - 1`, and `y_k = x_k` for `k ∉ {i, j}`, then `d(z, y) ≤ r`. -/
theorem twovertex_opp_sign {n m r : ℕ} {δ : Fin n → ℤ}
    {Δ : AbstractSimplicialComplex (stepLinkSet n m δ r)}
    (hΔ : Δ ≤ stepLinkComplex n m δ r) {x y z : stepLinkSet n m δ r}
    (hz : Δ.oneSkeleton.Adj x z) {i j : Fin n} (hij : i ≠ j) (hdist : intL1Dist x.1 y.1 = 2)
    (hyi : |y.1 i| = |x.1 i| - 1) (hyj : |y.1 j| = |x.1 j| - 1)
    (hyk : ∀ k : Fin n, k ∉ ({i, j} : Finset (Fin n)) → y.1 k = x.1 k)
    (hsgn : (|x.1 i| ≤ |z.1 i| ∧ intSgn (z.1 i * x.1 i) = -1) ∨
      (|x.1 j| ≤ |z.1 j| ∧ intSgn (z.1 j * x.1 j) = -1)) : intL1Dist z.1 y.1 ≤ r :=
  twovertex_aux hΔ hz hij hdist hyi hyj hyk
    (Or.inr (hsgn.elim (fun h ↦ Or.inl h.2) (fun h ↦ Or.inr h.2)))

/-- Combined two-coordinate distance bound in `Δ ≤ stepLinkComplex n m δ r`. -/
theorem lemma_3_4_two_vertex {n m r : ℕ} {δ : Fin n → ℤ}
    {Δ : AbstractSimplicialComplex (stepLinkSet n m δ r)}
    (hΔ : Δ ≤ stepLinkComplex n m δ r) {x y z : stepLinkSet n m δ r}
    (hz : Δ.oneSkeleton.Adj x z) {i j : Fin n} (hij : i ≠ j) (hdist : intL1Dist x.1 y.1 = 2)
    (hyi : |y.1 i| = |x.1 i| - 1) (hyj : |y.1 j| = |x.1 j| - 1)
    (hyk : ∀ k : Fin n, k ∉ ({i, j} : Finset (Fin n)) → y.1 k = x.1 k) :
    ((|z.1 i| < |x.1 i| ∨ |z.1 j| < |x.1 j|) → intL1Dist z.1 y.1 ≤ r) ∧
      (((|x.1 i| ≤ |z.1 i| ∧ intSgn (z.1 i * x.1 i) = -1) ∨
        (|x.1 j| ≤ |z.1 j| ∧ intSgn (z.1 j * x.1 j) = -1)) → intL1Dist z.1 y.1 ≤ r) :=
  ⟨fun hlt ↦ twovertex_lt hΔ hz hij hdist hyi hyj hyk hlt,
    fun hsgn ↦ twovertex_opp_sign hΔ hz hij hdist hyi hyj hyk hsgn⟩

/-! ### 4. Homotopy Reduction to `pairHalfCeilSet` (Lemma 3.5, `xi+xj`) -/

private lemma lex_rank_lt_of_lt {n : ℕ} {a b i j : Fin n} (ha : a < i) :
    a.1 * n + b.1 < i.1 * n + j.1 :=
  calc a.1 * n + b.1 < a.1 * n + n := Nat.add_lt_add_left b.2 _
    _ = (a.1 + 1) * n := (Nat.succ_mul a.1 n).symm
    _ ≤ i.1 * n := Nat.mul_le_mul_right n ha
    _ ≤ i.1 * n + j.1 := Nat.le_add_right _ _

private lemma lex_rank_lt_sq {n : ℕ} (a b : Fin n) : a.1 * n + b.1 < n * n :=
  calc a.1 * n + b.1 < a.1 * n + n := Nat.add_lt_add_left b.2 _
    _ = (a.1 + 1) * n := (Nat.succ_mul a.1 n).symm
    _ ≤ n * n := Nat.mul_le_mul_right n a.2

private lemma lex_rank_inj {n : ℕ} {a b i j : Fin n}
    (h : a.1 * n + b.1 = i.1 * n + j.1) : a = i ∧ b = j := by
  rcases lt_trichotomy a i with hai | rfl | hia
  · exact absurd h (lex_rank_lt_of_lt hai).ne
  · exact ⟨rfl, Fin.ext (by omega)⟩
  · exact absurd h.symm (lex_rank_lt_of_lt hia).ne

private lemma antiLexLt_zero_shrinkTowardZero_pair_of_case_one {n : ℕ} {x : Fin n → ℤ}
    (hx : antiLexLt 0 x) {i j : Fin n} (hij : i < j)
    (hcase : 2 ≤ x j ∨ ∃ l : Fin n, j < l ∧ 0 < x l) :
    antiLexLt 0 (shrinkTowardZero x {i, j}) := by
  obtain ⟨m, hm_pos, hm_gt⟩ := antiLexLt_zero_iff.mp hx
  rcases hcase with h2 | ⟨l, hjl, hl_pos⟩
  · rcases lt_trichotomy j m with hjm | rfl | hmj
    · exact antiLexLt_zero_shrinkTowardZero_of_notMem hm_pos
        (by simp [Finset.mem_insert, Finset.mem_singleton, (hij.trans hjm).ne', hjm.ne']) hm_gt
    · exact antiLexLt_zero_shrinkTowardZero_of_two_le {i, j} h2 hm_gt
    · exact absurd (hm_gt j hmj) (by omega)
  · have hjm : j < m := by
      by_contra hle; push Not at hle
      rcases lt_or_eq_of_le hle with hmj | rfl
      · exact absurd (hm_gt l (hmj.trans hjl)) hl_pos.ne'
      · exact absurd (hm_gt l hjl) hl_pos.ne'
    exact antiLexLt_zero_shrinkTowardZero_of_notMem hm_pos
      (by simp [Finset.mem_insert, Finset.mem_singleton, (hij.trans hjm).ne', hjm.ne']) hm_gt

private lemma pair_case_one_dist_le {n m r : ℕ} {δ : Fin n → ℤ}
    {p q : stepLinkSet n m δ r} {i j : Fin n} (hij : i < j) {t : ℕ}
    (hsum : |p.1 i| + |p.1 j| = (halfCeil r : ℤ) + (t : ℤ) + 1)
    (hpi_ne : p.1 i ≠ 0) (hpj_ne : p.1 j ≠ 0)
    (hq_sum : |q.1 i| + |q.1 j| ≤ (halfCeil r : ℤ) + (t : ℤ) + 1)
    (hpq : intL1Dist p.1 q.1 ≤ r) : intL1Dist (shrinkTowardZero p.1 {i, j}) q.1 ≤ r := by
  rw [intL1Dist_comm]
  by_cases hlt_sgn : (|q.1 i| < |p.1 i| ∨ |q.1 j| < |p.1 j|) ∨
      (intSgn (q.1 i * p.1 i) = -1 ∨ intSgn (q.1 j * p.1 j) = -1)
  · exact shrink_pair_dist_aux hij.ne hpi_ne hpj_ne hpq hlt_sgn
  · push Not at hlt_sgn
    have hqi_eq : q.1 i = p.1 i :=
      eq_of_abs_eq_of_intSgn_ne_neg_one hpi_ne (by linarith) hlt_sgn.2.1
    have hqj_eq : q.1 j = p.1 j :=
      eq_of_abs_eq_of_intSgn_ne_neg_one hpj_ne (by linarith) hlt_sgn.2.2
    have hpair_d := abs_coord_sub_pair_eq_one hij.ne
      (intL1Dist_self_shrinkTowardZero_pair hij.ne hpi_ne hpj_ne)
      (abs_shrinkTowardZero_pair_left hpi_ne) (abs_shrinkTowardZero_pair_right hpj_ne)
      fun _ ha ↦ shrinkTowardZero_apply_of_notMem p.1 ha
    have hsum_rest : ∑ k ∈ (Finset.univ.erase i).erase j, |q.1 k - shrinkTowardZero p.1 {i, j} k| ≤
        ∑ k ∈ (Finset.univ.erase i).erase j, |q.1 k| +
          ∑ k ∈ (Finset.univ.erase i).erase j, |p.1 k| := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun k hk ↦ by
        rw [shrinkTowardZero_pair_ne p.1 (Finset.ne_of_mem_erase (Finset.mem_erase.mp hk).2)
          (Finset.ne_of_mem_erase hk)]
        exact abs_sub _ _
    have hcalc : (intL1Dist q.1 (shrinkTowardZero p.1 {i, j}) : ℤ) ≤
        1 + 1 + ((r : ℤ) - |q.1 i| - |q.1 j| + ((r : ℤ) - |p.1 i| - |p.1 j|)) := by
      calc (intL1Dist q.1 (shrinkTowardZero p.1 {i, j}) : ℤ)
          = |q.1 i - shrinkTowardZero p.1 {i, j} i| + |q.1 j - shrinkTowardZero p.1 {i, j} j| +
              ∑ k ∈ (Finset.univ.erase i).erase j, |q.1 k - shrinkTowardZero p.1 {i, j} k| :=
            natCast_intL1Dist_eq_add_erase_pair q.1 _ hij.ne
        _ ≤ 1 + 1 + (∑ k ∈ (Finset.univ.erase i).erase j, |q.1 k| +
              ∑ k ∈ (Finset.univ.erase i).erase j, |p.1 k|) := by
            rw [hqi_eq, hqj_eq, hpair_d.1, hpair_d.2]; exact add_le_add_right hsum_rest (1 + 1)
        _ ≤ 1 + 1 + ((r : ℤ) - |q.1 i| - |q.1 j| + ((r : ℤ) - |p.1 i| - |p.1 j|)) :=
            add_le_add_right (add_le_add (sum_erase_pair_le_of_stepLinkSet q hij.ne)
              (sum_erase_pair_le_of_stepLinkSet p hij.ne)) (1 + 1)
    have hqi_abs : |q.1 i| = |p.1 i| := congrArg abs hqi_eq
    have hqj_abs : |q.1 j| = |p.1 j| := congrArg abs hqj_eq
    have hfc := halfFloor_add_halfCeil r; have h2f := two_mul_halfFloor_le r
    have ht0 := Int.natCast_nonneg t
    exact_mod_cast hcalc.trans
      (by omega : 1 + 1 + ((r : ℤ) - |q.1 i| - |q.1 j| + ((r : ℤ) - |p.1 i| - |p.1 j|)) ≤ r)

private lemma pair_case_two_dist_le {n m r : ℕ} {δ : Fin n → ℤ} (hr : 4 ≤ r)
    (heven : 2 * halfFloor r = r) {p q : stepLinkSet n m δ r} {i j : Fin n} (hij : i < j)
    (hpi_abs : |p.1 i| = (halfFloor r : ℤ)) (hpj_one : p.1 j = 1)
    (hp_zero : ∀ a : Fin n, a ≠ i → a ≠ j → p.1 a = 0)
    (hq_le : |q.1 i| ≤ (halfFloor r : ℤ)) (hpq : intL1Dist p.1 q.1 ≤ r) :
    intL1Dist (shrinkTowardZero p.1 {i}) q.1 ≤ r := by
  have hpi_ne : p.1 i ≠ 0 := fun h0 ↦ by rw [h0, abs_zero] at hpi_abs; omega
  rw [intL1Dist_comm]
  by_cases hcase_i : |q.1 i| < |p.1 i| ∨ intSgn (q.1 i * p.1 i) = -1
  · exact (shrink_singleton_dist_aux hpi_ne hpq hcase_i).trans (Nat.sub_le r 1)
  · push Not at hcase_i
    have hqi_eq : q.1 i = p.1 i :=
      eq_of_abs_eq_of_intSgn_ne_neg_one hpi_ne (le_antisymm (by linarith) hcase_i.1) hcase_i.2
    have hp_rest : ∑ k ∈ Finset.univ.erase i, |p.1 k| = 1 := by
      rw [Finset.sum_eq_single j]
      · rw [hpj_one, abs_one]
      · intro a ha haj; rw [hp_zero a (Finset.ne_of_mem_erase ha) haj, abs_zero]
      · intro h; exact absurd (Finset.mem_erase.mpr ⟨hij.ne', Finset.mem_univ j⟩) h
    have hbound := (intL1Dist_shrink_singleton_of_eq_coord hpi_ne hqi_eq).trans
      (add_le_add_right (add_le_add (sum_erase_le_of_stepLinkSet q i) hp_rest.le) 1)
    have hqi_abs : |q.1 i| = |p.1 i| := congrArg abs hqi_eq
    exact_mod_cast hbound.trans (by omega : 1 + ((r : ℤ) - |q.1 i| + 1) ≤ r)

private lemma mem_prefixSet_shrink {n m r : ℕ} {δ : Fin n → ℤ} (hδ : δ ∈ gridBoxSet n m)
    {k : ℕ} {p : stepLinkSet n m δ r}
    (hpP : p ∈ leHalfFloorSet n m δ r ∧
      ∀ a b : Fin n, a < b → a.1 * n + b.1 < k → |p.1 a| + |p.1 b| ≤ (halfCeil r : ℤ))
    (S : Finset (Fin n)) (hpos : antiLexLt 0 (shrinkTowardZero p.1 S)) :
    let lam : stepLinkSet n m δ r :=
      ⟨shrinkTowardZero p.1 S, shrinkTowardZero_mem_stepLinkSet hδ p.2 hpos⟩
    lam ∈ leHalfFloorSet n m δ r ∧
      ∀ a b : Fin n, a < b → a.1 * n + b.1 < k → |lam.1 a| + |lam.1 b| ≤ (halfCeil r : ℤ) :=
  ⟨mem_leHalfFloorSet_iff.mpr fun a ↦ (abs_shrinkTowardZero_le p.1 S a).trans
    (mem_leHalfFloorSet_iff.mp hpP.1 a), fun a b hab hlt ↦
    (add_le_add (abs_shrinkTowardZero_le p.1 S a) (abs_shrinkTowardZero_le p.1 S b)).trans
      (hpP.2 a b hab hlt)⟩

private lemma nonempty_homotopyEquiv_prefixPairSet_step {n m r : ℕ} {δ : Fin n → ℤ}
    (hδ : δ ∈ gridBoxSet n m) (hr : 3 ≤ r) (k : ℕ) {i j : Fin n} (hij : i < j)
    (hijk : i.1 * n + j.1 = k) :
    let K := stepLinkComplex n m δ r
    let Pset := {x ∈ leHalfFloorSet n m δ r |
      ∀ a b : Fin n, a < b → a.1 * n + b.1 < k → |x.1 a| + |x.1 b| ≤ (halfCeil r : ℤ)}
    Nonempty ((K.restrict Pset).Realization ≃ₕ
      (K.restrict {x ∈ Pset | |x.1 i| + |x.1 j| ≤ (halfCeil r : ℤ)}).Realization) := by
  intro K Pset
  let Lset (M : ℕ) : Set (stepLinkSet n m δ r) := {x ∈ Pset | |x.1 i| + |x.1 j| ≤ (M : ℤ)}
  have hstep : ∀ t : ℕ, Nonempty ((K.restrict (Lset (halfCeil r + t))).Realization ≃ₕ
      (K.restrict (Lset (halfCeil r))).Realization) := by
    intro t; induction t with
    | zero => rw [add_zero]; exact ⟨ContinuousMap.HomotopyEquiv.refl _⟩
    | succ t ih =>
      let S := Lset (halfCeil r + (t + 1))
      let B := Lset (halfCeil r + t)
      have hBS : B ⊆ S := fun x ⟨hxP, hxM⟩ ↦ ⟨hxP, hxM.trans (by omega)⟩
      have hdom : ∀ p ∈ S, p ∉ B → ∃ lam ∈ B, ∀ q ∈ S,
          (q = p ∨ K.oneSkeleton.Adj p q) → (q = lam ∨ K.oneSkeleton.Adj lam q) := by
        intro p ⟨hpP, hpS⟩ hpB
        have hsum : |p.1 i| + |p.1 j| = (halfCeil r : ℤ) + (t : ℤ) + 1 := by
          have : ¬ |p.1 i| + |p.1 j| ≤ (halfCeil r : ℤ) + (t : ℤ) := fun h ↦ hpB ⟨hpP, h⟩
          omega
        have hpi_le := mem_leHalfFloorSet_iff.mp hpP.1 i
        have hpj_le := mem_leHalfFloorSet_iff.mp hpP.1 j
        have hfc := halfFloor_add_halfCeil r; have hfl_le_cl := halfFloor_le_halfCeil r
        have hpi_ne : p.1 i ≠ 0 := fun h0 ↦ by rw [h0, abs_zero] at hsum; omega
        have hpj_ne : p.1 j ≠ 0 := fun h0 ↦ by rw [h0, abs_zero] at hsum; omega
        have hp_pos := (mem_stepLinkSet_iff.mp p.2).2.1
        let dom_aux (T : Finset (Fin n)) (hpos : antiLexLt 0 (shrinkTowardZero p.1 T))
            (hT : |shrinkTowardZero p.1 T i| + |shrinkTowardZero p.1 T j| ≤
              ((halfCeil r + t : ℕ) : ℤ))
            (hd_self : intL1Dist (shrinkTowardZero p.1 T) p.1 ≤ r)
            (hd_adj : ∀ q ∈ S, K.oneSkeleton.Adj p q →
              intL1Dist (shrinkTowardZero p.1 T) q.1 ≤ r) :
            ∃ lam ∈ B, ∀ q ∈ S,
              (q = p ∨ K.oneSkeleton.Adj p q) → (q = lam ∨ K.oneSkeleton.Adj lam q) := by
          let lam : stepLinkSet n m δ r :=
            ⟨shrinkTowardZero p.1 T, shrinkTowardZero_mem_stepLinkSet hδ p.2 hpos⟩
          refine ⟨lam, ⟨mem_prefixSet_shrink hδ hpP T hpos, hT⟩, fun q hqS hpq ↦ ?_⟩
          by_cases hq_lam : q = lam
          · exact Or.inl hq_lam
          · refine Or.inr (oneSkeleton_stepLinkComplex_adj.mpr ⟨Ne.symm hq_lam, ?_⟩)
            rcases hpq with rfl | hadj
            · exact hd_self
            · exact hd_adj q hqS hadj
        by_cases hcase1 : 2 ≤ p.1 j ∨ ∃ l : Fin n, j < l ∧ 0 < p.1 l
        · refine dom_aux {i, j} (antiLexLt_zero_shrinkTowardZero_pair_of_case_one hp_pos hij hcase1)
            (by rw [abs_shrinkTowardZero_pair_left hpi_ne, abs_shrinkTowardZero_pair_right hpj_ne]
                omega)
            (by rw [intL1Dist_comm, intL1Dist_self_shrinkTowardZero_pair hij.ne hpi_ne hpj_ne]
                omega)
            fun q hqS hadj ↦ pair_case_one_dist_le hij hsum hpi_ne hpj_ne
              (by have := hqS.2; omega) (oneSkeleton_stepLinkComplex_adj.mp hadj).2
        · push Not at hcase1
          obtain ⟨m₀, hm₀_pos, hm₀_gt⟩ := antiLexLt_zero_iff.mp hp_pos
          have hm₀_eq : m₀ = j := by
            rcases lt_trichotomy m₀ j with hmj | rfl | hjm
            · exact absurd (hm₀_gt j hmj) hpj_ne
            · rfl
            · exact absurd hm₀_pos (hcase1.2 m₀ hjm).not_gt
          subst m₀
          have hpj_one : p.1 j = 1 := by omega
          have heven : halfFloor r = halfCeil r ∧ t = 0 ∧ 2 * halfFloor r = r ∧
              |p.1 i| = (halfFloor r : ℤ) ∧ 4 ≤ r := by rw [hpj_one, abs_one] at hsum; omega
          have hp_zero : ∀ a : Fin n, a ≠ i → a ≠ j → p.1 a = 0 := fun a hai haj ↦ by
            rcases lt_trichotomy a i with hlt | rfl | hgt
            · have := hpP.2 a i hlt (hijk ▸ lex_rank_lt_of_lt hlt)
              exact abs_eq_zero.mp (le_antisymm (by omega) (abs_nonneg _))
            · contradiction
            · rcases lt_trichotomy a j with haj_lt | rfl | hja
              · have := hpP.2 i a hgt (hijk ▸ Nat.add_lt_add_left haj_lt _)
                exact abs_eq_zero.mp (le_antisymm (by omega) (abs_nonneg _))
              · contradiction
              · exact hm₀_gt a hja
          refine dom_aux {i} (antiLexLt_zero_shrinkTowardZero_of_notMem hm₀_pos
              (Finset.notMem_singleton.mpr hij.ne') hm₀_gt)
            (by rw [abs_shrinkTowardZero_singleton_self hpi_ne,
                shrinkTowardZero_singleton_ne p.1 hij.ne']; omega)
            (by rw [intL1Dist_comm, intL1Dist_self_shrinkTowardZero_singleton hpi_ne]; omega)
            fun q hqS hadj ↦ pair_case_two_dist_le heven.2.2.2.2 heven.2.2.1 hij heven.2.2.2.1
              hpj_one hp_zero (mem_leHalfFloorSet_iff.mp hqS.1.1 i)
              (oneSkeleton_stepLinkComplex_adj.mp hadj).2
      obtain ⟨e⟩ := (isFlag_stepLinkComplex n m δ
        r).nonempty_homotopyEquiv_restrict_of_closedNeighborhood_subset hBS
        (finite_sdiff_stepLinkSet B S) hdom
      obtain ⟨e₂⟩ := ih; exact ⟨e.trans e₂⟩
  have huniv : Lset (halfCeil r + (r - halfCeil r)) = Pset := by
    ext x; refine ⟨fun h ↦ h.1, fun hx ↦ ⟨hx, ?_⟩⟩
    have := sum_erase_pair_le_of_stepLinkSet x hij.ne
    have := Finset.sum_nonneg (s := (Finset.univ.erase i).erase j) (f := fun k ↦ |x.1 k|)
      fun _ _ ↦ abs_nonneg _
    have : halfCeil r ≤ r := by rw [halfCeil_def]; omega
    omega
  obtain ⟨e⟩ := hstep (r - halfCeil r); rw [huniv] at e; exact ⟨e⟩

/-- For `r ≥ 3` and `δ ∈ gridBoxSet n m`, restricting `stepLinkComplex n m δ r` from
`leHalfFloorSet` to `pairHalfCeilSet` preserves homotopy type. -/
theorem homotopyEquiv_leHalfFloorSet_pairHalfCeilSet {n m r : ℕ} {δ : Fin n → ℤ}
    (hδ : δ ∈ gridBoxSet n m) (hr : 3 ≤ r) :
    Nonempty (((stepLinkComplex n m δ r).restrict (leHalfFloorSet n m δ r)).Realization ≃ₕ
      ((stepLinkComplex n m δ r).restrict (pairHalfCeilSet n m δ r)).Realization) := by
  let K := stepLinkComplex n m δ r
  let prefixSet (k : ℕ) : Set (stepLinkSet n m δ r) :=
    {x ∈ leHalfFloorSet n m δ r |
      ∀ a b : Fin n, a < b → a.1 * n + b.1 < k → |x.1 a| + |x.1 b| ≤ (halfCeil r : ℤ)}
  have hind : ∀ k : ℕ, Nonempty ((K.restrict (leHalfFloorSet n m δ r)).Realization ≃ₕ
      (K.restrict (prefixSet k)).Realization) := by
    intro k; induction k with
    | zero =>
      have h0 : prefixSet 0 = leHalfFloorSet n m δ r := by ext x; simp [prefixSet]
      rw [h0]; exact ⟨ContinuousMap.HomotopyEquiv.refl _⟩
    | succ k ih =>
      obtain ⟨e₁⟩ := ih
      by_cases hex : ∃ i j : Fin n, i < j ∧ i.1 * n + j.1 = k
      · obtain ⟨i, j, hij, hijk⟩ := hex
        obtain ⟨e₂⟩ := nonempty_homotopyEquiv_prefixPairSet_step hδ hr k hij hijk
        have hsucc : prefixSet (k + 1) =
            {x ∈ prefixSet k | |x.1 i| + |x.1 j| ≤ (halfCeil r : ℤ)} := by
          ext x; refine ⟨fun ⟨hxL, hxb⟩ ↦ ⟨⟨hxL, fun a b hab hlt ↦ hxb a b hab (by omega)⟩,
            hxb i j hij (by omega)⟩, fun ⟨⟨hxL, hxb⟩, hxij⟩ ↦ ⟨hxL, fun a b hab hlt ↦ ?_⟩⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with hlt' | heq
          · exact hxb a b hab hlt'
          · obtain ⟨rfl, rfl⟩ := lex_rank_inj (heq.trans hijk.symm); exact hxij
        rw [hsucc]; exact ⟨e₁.trans e₂⟩
      · push Not at hex
        have hsucc : prefixSet (k + 1) = prefixSet k := by
          ext x; refine ⟨fun ⟨hxL, hxb⟩ ↦ ⟨hxL, fun a b hab hlt ↦ hxb a b hab (by omega)⟩,
            fun ⟨hxL, hxb⟩ ↦ ⟨hxL, fun a b hab hlt ↦
              hxb a b hab (lt_of_le_of_ne (Nat.lt_succ_iff.mp hlt) (hex a b hab))⟩⟩
        rw [hsucc]; exact ⟨e₁⟩
  have hfinal : prefixSet (n * n) = pairHalfCeilSet n m δ r := by
    ext x; simp only [prefixSet, pairHalfCeilSet_def, Set.mem_ofPred_eq, mem_leHalfFloorSet_iff]
    refine and_congr_right fun _ ↦ ⟨fun h a b hab ↦ ?_, fun h a b hab _ ↦ h a b hab.ne⟩
    rcases lt_or_gt_of_ne hab with hlt | hgt
    · exact h a b hlt (lex_rank_lt_sq a b)
    · rw [add_comm]; exact h b a hgt (lex_rank_lt_sq b a)
  have he := hind (n * n); rwa [hfinal] at he

/-- For `r ≥ 3` and `δ ∈ gridBoxSet n m`, `stepLinkComplex n m δ r` is homotopy equivalent to its
restriction to `pairHalfCeilSet n m δ r`. -/
theorem homotopyEquiv_stepLinkComplex_pairHalfCeilSet {n m r : ℕ} {δ : Fin n → ℤ}
    (hδ : δ ∈ gridBoxSet n m) (hr : 3 ≤ r) :
    Nonempty ((stepLinkComplex n m δ r).Realization ≃ₕ
      ((stepLinkComplex n m δ r).restrict (pairHalfCeilSet n m δ r)).Realization) := by
  obtain ⟨e₁⟩ := homotopyEquiv_stepLinkComplex_leHalfFloorSet (r := r) hδ (by omega)
  obtain ⟨e₂⟩ := homotopyEquiv_leHalfFloorSet_pairHalfCeilSet hδ hr
  exact ⟨e₁.trans e₂⟩

/-- Pair-sum restriction homotopy equivalence specialized to `δ = boxVertexAt n m α hα`. -/
theorem homotopyEquiv_stepLinkComplex_boxVertexAt_pairHalfCeilSet {n m r α : ℕ}
    (hα : α < (m + 1) ^ n) (hr : 3 ≤ r) :
    Nonempty ((stepLinkComplex n m (boxVertexAt n m α hα) r).Realization ≃ₕ
      ((stepLinkComplex n m (boxVertexAt n m α hα) r).restrict
        (pairHalfCeilSet n m (boxVertexAt n m α hα) r)).Realization) :=
  homotopyEquiv_stepLinkComplex_pairHalfCeilSet (boxVertexAt_mem_gridBoxSet hα) hr

end

end Papers.arxiv_2511_04238
