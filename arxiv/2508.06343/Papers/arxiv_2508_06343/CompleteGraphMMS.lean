module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Václav Blažej, Michał Dębski, Zbigniew
   Lonc, Marta Piecyk, Paweł Rzążewski, "On Approximate MMS Allocations on Restricted Graph
   Classes", arXiv:2508.06343, https://arxiv.org/abs/2508.06343. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_06343.Defs

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Papers.arxiv_2508_06343.CompleteGraphReductions
import Papers.arxiv_2508_06343.Preliminaries

/-!
# Unconditional `3/4`-MMS Existence on Complete Graphs

This module completes the unconditional proof (under standard Lean axioms) that for every finite
set of goods `V` and every `n ≥ 1` agents with nonnegative additive utilities, the complete graph
`⊤ : SimpleGraph V` admits a `(3 / 4)`-mms-allocation (`exists_threeQuarters_mmsAllocation_top`).

This supplies the `(3 / 4)`-MMS guarantee on complete graphs used in Section 5 (`Split graphs`,
footnote 1 of `arXiv:2508.06343`).

## Proof structure
1. **Piecewise-linear potential function `phi`** (`phi_bag_cover`, `phi_bin_sound`,
   `master_bag_bound`): proves that when none of `R₁, R₂, R₃, R₄` applies, the sum of bag costs
   `max (v k + v (2n - 1 - k)) (3/4 + v (2n))` over `k : Fin n` is bounded above by `v(Fin m)`.
2. **Bag-filling phase** (`fill_single_bag`, `bagFilling_threeQuarters`): assigns all `n` bags
   with value `≥ 3/4` to all `n` agents.
3. **Induction on `n`** (`exists_threeQuarters_mmsAllocation_ordered`,
   `exists_threeQuarters_mmsAllocation_top`): combines reductions `R₁, R₂, R₃, R₄` from
   `CompleteGraphReductions` with bag-filling and lifts from ordered to general instances.
-/

public section

namespace Papers.arxiv_2508_06343

open Finset

section PotentialBagFilling

/-- Piecewise-linear potential function `φ(x, a)` certifying the `3/4`-MMS bag-filling bound
for `0 ≤ x < 1 / 4` and `a ∈ [0, 3 / 4 - x]`. -/
private noncomputable def phi (x a : ℝ) : ℝ :=
  if a ≤ 1 / 4 + x then 0
  else if a ≤ 3 / 8 + x / 2 then a - (1 / 4 + x)
  else if a ≤ 5 / 8 - x / 2 then 1 / 8 - x / 2
  else a - 1 / 2

private lemma phi_nonneg {x a : ℝ} (hx : x < 1 / 4) : 0 ≤ phi x a := by
  dsimp only [phi]
  split_ifs <;> linarith

private lemma phi_le_quarter_sub {x a : ℝ} (hx : x < 1 / 4) (ha : a ≤ 3 / 4 - x) :
    phi x a ≤ 1 / 4 - x := by
  dsimp only [phi]
  split_ifs <;> linarith

private lemma phi_ge_sub_half {x a : ℝ} (hx : x < 1 / 4) : a - 1 / 2 ≤ phi x a := by
  dsimp only [phi]
  split_ifs <;> linarith

private lemma phi_ge_sub_quarter_add {x b : ℝ} (hx : 0 ≤ x) (hb : b ≤ 3 / 8) :
    b - (1 / 4 + x) ≤ phi x b := by
  dsimp only [phi]
  split_ifs <;> linarith

private lemma phi_le_sub_quarter_add_of_pos {x a : ℝ} (hx : x < 1 / 4) (hpos : 0 < phi x a) :
    phi x a ≤ a - (1 / 4 + x) := by
  dsimp only [phi] at hpos ⊢
  split_ifs at hpos ⊢ <;> linarith

private lemma phi_eq_sub_half_of_big {x a : ℝ} (hx : x < 1 / 4) (hbig : 5 / 8 - x / 2 < a) :
    phi x a = a - 1 / 2 := by
  dsimp only [phi]
  split_ifs <;> linarith

private lemma phi_le_med {x a : ℝ} (hx : x < 1 / 4) (hmed : a ≤ 5 / 8 - x / 2) :
    phi x a ≤ 1 / 8 - x / 2 := by
  dsimp only [phi]
  split_ifs <;> linarith

/-- Bag-coverage inequality for the potential `phi`: for `0 ≤ x < 1/4` and `b ≤ 3/8`,
`max (a + b) (3/4 + x) ≤ 3/4 + x + phi x a + phi x b`. -/
private lemma phi_bag_cover {x a b : ℝ} (hx0 : 0 ≤ x) (hx : x < 1 / 4) (hb : b ≤ 3 / 8) :
    max (a + b) (3 / 4 + x) ≤ 3 / 4 + x + phi x a + phi x b := by
  rw [max_le_iff]
  constructor
  · linarith [phi_ge_sub_half (a := a) hx, phi_ge_sub_quarter_add hx0 hb]
  · linarith [phi_nonneg (a := a) hx, phi_nonneg (a := b) hx]

/-- Bin-soundness inequality for the potential `phi`: for any finite subset `Q` of items with
values in `[0, 3/4 - x]`, `3/4 + x + ∑ g ∈ Q, phi x (v g) ≤ max 1 (∑ g ∈ Q, v g)`. -/
private lemma phi_bin_sound {ι : Type*} {x : ℝ} (hx0 : 0 ≤ x) (hx : x < 1 / 4)
    {v : ι → ℝ} {Q : Finset ι} (hQ : ∀ g ∈ Q, 0 ≤ v g ∧ v g ≤ 3 / 4 - x) :
    3 / 4 + x + ∑ g ∈ Q, phi x (v g) ≤ max 1 (∑ g ∈ Q, v g) := by
  classical
  let Qpos : Finset ι := Q.filter fun g ↦ 0 < phi x (v g)
  have hsum_pos : ∑ g ∈ Q, phi x (v g) = ∑ g ∈ Qpos, phi x (v g) := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ Q) fun g hgQ hgnot ↦ ?_
    have hnot : ¬ 0 < phi x (v g) := fun hp ↦ hgnot (Finset.mem_filter.mpr ⟨hgQ, hp⟩)
    exact le_antisymm (not_lt.mp hnot) (phi_nonneg hx)
  rw [hsum_pos]
  have hsum_v_le : ∑ g ∈ Qpos, v g ≤ ∑ g ∈ Q, v g :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ Q) fun g hg _ ↦ (hQ g hg).1
  let Qbig : Finset ι := Qpos.filter fun g ↦ 5 / 8 - x / 2 < v g
  let Qmed : Finset ι := Qpos.filter fun g ↦ ¬ (5 / 8 - x / 2 < v g)
  have hpart_disj : Disjoint Qbig Qmed := Finset.disjoint_filter_filter_not _ _ _
  have hpart_union : Qbig ∪ Qmed = Qpos := Finset.filter_union_filter_not_eq _ _
  have hsplit_phi : ∑ g ∈ Qpos, phi x (v g) =
      ∑ g ∈ Qbig, phi x (v g) + ∑ g ∈ Qmed, phi x (v g) := by
    rw [← hpart_union, Finset.sum_union hpart_disj]
  have hsplit_v : ∑ g ∈ Qpos, v g = ∑ g ∈ Qbig, v g + ∑ g ∈ Qmed, v g := by
    rw [← hpart_union, Finset.sum_union hpart_disj]
  have hbig_bound : ∑ g ∈ Qbig, phi x (v g) =
      (∑ g ∈ Qbig, v g) - (Qbig.card : ℝ) * (1 / 2) := by
    have h1 : ∑ g ∈ Qbig, phi x (v g) = ∑ g ∈ Qbig, (v g - 1 / 2) :=
      Finset.sum_congr rfl fun g hg ↦ phi_eq_sub_half_of_big hx (Finset.mem_filter.mp hg).2
    rw [h1, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
  have hmed_bound : ∑ g ∈ Qmed, phi x (v g) ≤
      (∑ g ∈ Qmed, v g) - (Qmed.card : ℝ) * (1 / 4 + x) := by
    have h1 : ∑ g ∈ Qmed, phi x (v g) ≤ ∑ g ∈ Qmed, (v g - (1 / 4 + x)) :=
      Finset.sum_le_sum fun g hg ↦
        phi_le_sub_quarter_add_of_pos hx (Finset.mem_filter.mp (Finset.mem_filter.mp hg).1).2
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] at h1
    exact h1
  by_cases htot1 : Qpos.card ≤ 1
  · refine le_trans ?_ (le_max_left 1 _)
    have hle : ∑ g ∈ Qpos, phi x (v g) ≤ ∑ _g ∈ Qpos, (1 / 4 - x) :=
      Finset.sum_le_sum fun g hg ↦
        phi_le_quarter_sub hx (hQ g (Finset.mem_filter.mp hg).1).2
    rw [Finset.sum_const, nsmul_eq_mul] at hle
    have hcard_r : (Qpos.card : ℝ) ≤ 1 := by exact_mod_cast htot1
    nlinarith
  · by_cases hb0 : Qbig.card = 0
    · have hbig_empty : Qbig = ∅ := Finset.card_eq_zero.mp hb0
      by_cases hm2 : Qmed.card ≤ 2
      · refine le_trans ?_ (le_max_left 1 _)
        rw [hsplit_phi, hbig_empty, Finset.sum_empty, zero_add]
        have hle : ∑ g ∈ Qmed, phi x (v g) ≤ ∑ _g ∈ Qmed, (1 / 8 - x / 2) :=
          Finset.sum_le_sum fun g hg ↦
            phi_le_med hx (not_lt.mp (Finset.mem_filter.mp hg).2)
        rw [Finset.sum_const, nsmul_eq_mul] at hle
        have hcard_r : (Qmed.card : ℝ) ≤ 2 := by exact_mod_cast hm2
        nlinarith
      · refine le_trans ?_ (le_max_right 1 _)
        have hm3 : (3 : ℝ) ≤ Qmed.card := by exact_mod_cast (show 3 ≤ Qmed.card by omega)
        rw [hsplit_phi, hbig_empty, Finset.sum_empty, zero_add]
        rw [hbig_empty, Finset.sum_empty, zero_add] at hsplit_v
        nlinarith
    · refine le_trans ?_ (le_max_right 1 _)
      by_cases hb1 : Qbig.card = 1
      · have hsum_card : Qbig.card + Qmed.card = Qpos.card := by
          rw [← Finset.card_union_of_disjoint hpart_disj, hpart_union]
        have hm1 : (1 : ℝ) ≤ Qmed.card := by exact_mod_cast (show 1 ≤ Qmed.card by omega)
        have hb1_r : (Qbig.card : ℝ) = 1 := by exact_mod_cast hb1
        nlinarith
      · have hb2 : (2 : ℝ) ≤ Qbig.card := by exact_mod_cast (show 2 ≤ Qbig.card by omega)
        have hm0 : (0 : ℝ) ≤ Qmed.card := Nat.cast_nonneg _
        nlinarith

/-- **Master Bag-Filling Bound**: for a single ordered agent `v : Fin m → ℝ` with `2n + 1 ≤ m`,
`1 ≤ mms^{(n)}(⊤, v)`, and none of `R₁, R₂, R₃, R₄` applicable, the sum of
`max (v k + v (2n - 1 - k)) (3/4 + v (2n))` over `k : Fin n` is at most `v(Fin m)`. -/
private lemma master_bag_bound {m n : ℕ} (hn : 0 < n) (hm : 2 * n + 1 ≤ m)
    {v : Fin m → ℝ} (hv : ∀ g, 0 ≤ v g) (hanti : Antitone v)
    (hmms : 1 ≤ mms (⊤ : SimpleGraph (Fin m)) hn v)
    (hr2 : v ⟨n - 1, by omega⟩ + v ⟨n, by omega⟩ < 3 / 4)
    (hr3 : v ⟨2 * n - 2, by omega⟩ + v ⟨2 * n - 1, by omega⟩ + v ⟨2 * n, by omega⟩ < 3 / 4)
    (hr4 : v ⟨0, by omega⟩ + v ⟨2 * n, by omega⟩ < 3 / 4) :
    let x := v ⟨2 * n, by omega⟩
    ∑ k : Fin n, max (v ⟨k.val, by omega⟩ + v ⟨2 * n - 1 - k.val, by omega⟩) (3 / 4 + x) ≤
      bundleUtility v Finset.univ := by
  classical
  intro x
  have hx0 : 0 ≤ x := hv ⟨2 * n, by omega⟩
  have hx : x < 1 / 4 := by
    have h1 : x ≤ v ⟨2 * n - 2, by omega⟩ := hanti (Fin.mk_le_mk.mpr (by omega))
    have h2 : x ≤ v ⟨2 * n - 1, by omega⟩ := hanti (Fin.mk_le_mk.mpr (by omega))
    linarith
  have hv_top : ∀ g : Fin m, v g ≤ 3 / 4 - x := fun g ↦ by
    have h1 : v g ≤ v ⟨0, by omega⟩ := hanti (Fin.mk_le_mk.mpr (Nat.zero_le g.val))
    linarith
  have hv_bot : ∀ k : Fin n, v ⟨2 * n - 1 - k.val, by omega⟩ ≤ 3 / 8 := by
    intro k
    have h1 : v ⟨n, by omega⟩ ≤ v ⟨n - 1, by omega⟩ := hanti (Fin.mk_le_mk.mpr (by omega))
    have h2 : v ⟨2 * n - 1 - k.val, by omega⟩ ≤ v ⟨n, by omega⟩ :=
      hanti (Fin.mk_le_mk.mpr (by omega))
    linarith
  obtain ⟨P, hP_eq⟩ := exists_mmsPartition (⊤ : SimpleGraph (Fin m)) hn v
    (nonempty_graphPartition_top hn)
  have hP_ge : ∀ r : Fin n, 1 ≤ bundleUtility v (P.bundle r) := fun r ↦
    hmms.trans (hP_eq ▸ minBundleUtility_le hn P.toGraphPacking v r)
  let M0 : Finset (Fin m) := Finset.univ.filter fun g ↦ g.val < 2 * n
  have hstep1 :
      ∑ k : Fin n, max (v ⟨k.val, by omega⟩ + v ⟨2 * n - 1 - k.val, by omega⟩) (3 / 4 + x) ≤
        (n : ℝ) * (3 / 4 + x) + ∑ g ∈ M0, phi x (v g) := by
    have hpair : ∑ k : Fin n, (phi x (v ⟨k.val, by omega⟩) +
        phi x (v ⟨2 * n - 1 - k.val, by omega⟩)) = ∑ g ∈ M0, phi x (v g) := by
      let Mlow : Finset (Fin m) := Finset.univ.filter fun g ↦ g.val < n
      let Mhi : Finset (Fin m) := Finset.univ.filter fun g ↦ n ≤ g.val ∧ g.val < 2 * n
      have hdisj : Disjoint Mlow Mhi := by
        refine Finset.disjoint_left.mpr fun g h1 h2 ↦ ?_
        have a1 := (Finset.mem_filter.mp h1).2
        have a2 := (Finset.mem_filter.mp h2).2.1
        omega
      have hunion : Mlow ∪ Mhi = M0 := by
        ext g
        simp only [Mlow, Mhi, M0, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        omega
      rw [← hunion, Finset.sum_union hdisj, Finset.sum_add_distrib]
      congr 1
      · refine Finset.sum_bij (fun (k : Fin n) _ ↦ (⟨k.val, by omega⟩ : Fin m)) ?_ ?_ ?_ ?_
        · intro k _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.isLt⟩
        · intro a _ b _ h
          have hv' : a.val = b.val := congrArg (fun x : Fin m ↦ x.val) h
          exact Fin.ext hv'
        · intro g hg
          have hlt : g.val < n := (Finset.mem_filter.mp hg).2
          exact ⟨⟨g.val, hlt⟩, Finset.mem_univ _, rfl⟩
        · intro k _; rfl
      · refine Finset.sum_bij (fun (k : Fin n) _ ↦ (⟨2 * n - 1 - k.val, by omega⟩ : Fin m))
            ?_ ?_ ?_ ?_
        · intro k _
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩ <;> dsimp only <;> omega
        · intro a _ b _ h
          have hv' : 2 * n - 1 - a.val = 2 * n - 1 - b.val := congrArg Fin.val h
          exact Fin.ext (by omega)
        · intro g hg
          have hge := (Finset.mem_filter.mp hg).2.1
          have hlt := (Finset.mem_filter.mp hg).2.2
          refine ⟨⟨2 * n - 1 - g.val, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp only; omega)⟩
        · intro k _; rfl
    calc ∑ k : Fin n, max (v ⟨k.val, by omega⟩ + v ⟨2 * n - 1 - k.val, by omega⟩) (3 / 4 + x)
        ≤ ∑ k : Fin n, ((3 / 4 + x) + (phi x (v ⟨k.val, by omega⟩) +
            phi x (v ⟨2 * n - 1 - k.val, by omega⟩))) := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          have hcov := phi_bag_cover hx0 hx (hv_bot k) (a := v ⟨k.val, by omega⟩)
          linarith
      _ = (n : ℝ) * (3 / 4 + x) + ∑ g ∈ M0, phi x (v g) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul, hpair]
  have hstep2 : (n : ℝ) * (3 / 4 + x) + ∑ g ∈ M0, phi x (v g) ≤
      ∑ r : Fin n, bundleUtility v (P.bundle r) := by
    have hsplit_M0 : ∑ g ∈ M0, phi x (v g) = ∑ r : Fin n, ∑ g ∈ P.bundle r ∩ M0, phi x (v g) := by
      rw [← Finset.sum_biUnion]
      · congr 1
        ext g
        simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_inter]
        constructor
        · intro hgM; obtain ⟨r, hr⟩ := P.covers g; exact ⟨r, hr, hgM⟩
        · rintro ⟨_, _, hgM⟩; exact hgM
      · intro r₁ _ r₂ _ hr
        exact (P.pairwiseDisjoint hr).mono Finset.inter_subset_left Finset.inter_subset_left
    rw [hsplit_M0]
    calc (n : ℝ) * (3 / 4 + x) + ∑ r : Fin n, ∑ g ∈ P.bundle r ∩ M0, phi x (v g)
        = ∑ r : Fin n, (3 / 4 + x + ∑ g ∈ P.bundle r ∩ M0, phi x (v g)) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul]
      _ ≤ ∑ r : Fin n, max 1 (∑ g ∈ P.bundle r ∩ M0, v g) :=
          Finset.sum_le_sum fun r _ ↦
            phi_bin_sound hx0 hx fun g _ ↦ ⟨hv g, hv_top g⟩
      _ ≤ ∑ r : Fin n, bundleUtility v (P.bundle r) := by
          refine Finset.sum_le_sum fun r _ ↦ max_le (hP_ge r) ?_
          rw [← bundleUtility_eq_sum]
          exact bundleUtility_mono hv Finset.inter_subset_left
  rw [sum_bundleUtility_partition_eq P v] at hstep2
  exact hstep1.trans hstep2

/-- Single bag-filling step: starting from a base bag `B₀` and a pool `rem` of small items, if
some remaining agent `j ∈ active` has `3 / 4 ≤ v j (B₀ ∪ rem)`, then we can choose `D ⊆ rem` and
an agent `i ∈ active` with `3 / 4 ≤ v i (B₀ ∪ D)` and
`∀ j ∈ active, v j (B₀ ∪ D) ≤ max (v j B₀) (3 / 4 + x j)`. -/
private lemma fill_single_bag {m n : ℕ}
    {v : Fin n → Fin m → ℝ}
    {active : Finset (Fin n)} {B₀ rem : Finset (Fin m)}
    (hdisj : Disjoint B₀ rem)
    {x : Fin n → ℝ} (hsmall : ∀ j ∈ active, ∀ g ∈ rem, v j g ≤ x j)
    (hreach : ∃ j ∈ active, 3 / 4 ≤ bundleUtility (v j) (B₀ ∪ rem)) :
    ∃ (i : Fin n) (_ : i ∈ active) (D : Finset (Fin m)),
      D ⊆ rem ∧
      3 / 4 ≤ bundleUtility (v i) (B₀ ∪ D) ∧
      ∀ j ∈ active, bundleUtility (v j) (B₀ ∪ D) ≤ max (bundleUtility (v j) B₀) (3 / 4 + x j) := by
  classical
  suffices ∀ (c : ℕ) (rem : Finset (Fin m)), rem.card = c →
      Disjoint B₀ rem →
      (∀ j ∈ active, ∀ g ∈ rem, v j g ≤ x j) →
      (∃ j ∈ active, 3 / 4 ≤ bundleUtility (v j) (B₀ ∪ rem)) →
      ∃ (i : Fin n) (_ : i ∈ active) (D : Finset (Fin m)),
        D ⊆ rem ∧
        3 / 4 ≤ bundleUtility (v i) (B₀ ∪ D) ∧
        ∀ j ∈ active, bundleUtility (v j) (B₀ ∪ D) ≤ max (bundleUtility (v j) B₀) (3 / 4 + x j) by
    exact this rem.card rem rfl hdisj hsmall hreach
  intro c
  induction c with
  | zero =>
    intro rem hcard _ _ hreach'
    have hrem_e : rem = ∅ := Finset.card_eq_zero.mp hcard
    subst hrem_e
    obtain ⟨i, hi, hval⟩ := hreach'
    refine ⟨i, hi, ∅, Subset.rfl, hval, fun j _ ↦ ?_⟩
    rw [Finset.union_empty]
    exact le_max_left _ _
  | succ c ih =>
    intro rem hcard hdisj' hsmall' hreach'
    by_cases hnow : ∃ i ∈ active, 3 / 4 ≤ bundleUtility (v i) B₀
    · obtain ⟨i, hi, hval⟩ := hnow
      refine ⟨i, hi, ∅, Finset.empty_subset _, by simpa using hval, fun j _ ↦ ?_⟩
      rw [Finset.union_empty]
      exact le_max_left _ _
    · have hne : rem.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨g, hg⟩ := hne
      let rem' := rem.erase g
      have hrem'_card : rem'.card = c := by rw [Finset.card_erase_of_mem hg, hcard]; omega
      by_cases hsub : ∃ j ∈ active, 3 / 4 ≤ bundleUtility (v j) (B₀ ∪ rem')
      · obtain ⟨i, hi, D, hD_sub, hD_val, hD_bound⟩ := ih rem' hrem'_card
          (hdisj'.mono_right (Finset.erase_subset g rem))
          (fun j hj z hz ↦ hsmall' j hj z (Finset.mem_of_mem_erase hz))
          hsub
        exact ⟨i, hi, D, hD_sub.trans (Finset.erase_subset g rem), hD_val, hD_bound⟩
      · push Not at hsub
        obtain ⟨i, hi, hval⟩ := hreach'
        refine ⟨i, hi, rem, Subset.rfl, hval, fun j hj ↦ ?_⟩
        refine le_trans ?_ (le_max_right _ _)
        have hnot_in : g ∉ B₀ ∪ rem' := by
          simp only [Finset.mem_union, not_or, rem', Finset.mem_erase]
          exact ⟨Finset.disjoint_right.mp hdisj' hg, fun h ↦ h.1 rfl⟩
        have hEq : B₀ ∪ rem = insert g (B₀ ∪ rem') := by
          ext z
          simp only [Finset.mem_union, Finset.mem_insert, rem', Finset.mem_erase]
          by_cases hzg : z = g
          · subst hzg; simp [hg]
          · simp [hzg]
        rw [hEq, bundleUtility_insert _ hnot_in]
        linarith [hsub j hj, hsmall' j hj g hg]

/-- **Bag-Filling Phase**: when `n ≥ 1`, `2n + 1 ≤ m`, utilities are nonnegative & antitone with
`mms ≥ 1`, and none of `R₁, R₂, R₃, R₄` applies, bag-filling on `B_k = {k, 2n - 1 - k}` produces
a `(3 / 4)`-mms-allocation on `⊤ : SimpleGraph (Fin m)`. -/
private lemma bagFilling_threeQuarters {m n : ℕ} (hn : 0 < n) (hm : 2 * n + 1 ≤ m)
    {v : Fin n → Fin m → ℝ} (hv : ∀ i g, 0 ≤ v i g) (hanti : ∀ i, Antitone (v i))
    (hmms : ∀ i : Fin n, 1 ≤ mms (⊤ : SimpleGraph (Fin m)) hn (v i))
    (hr2 : ∀ i : Fin n, v i ⟨n - 1, by omega⟩ + v i ⟨n, by omega⟩ < 3 / 4)
    (hr3 : ∀ i : Fin n,
      v i ⟨2 * n - 2, by omega⟩ + v i ⟨2 * n - 1, by omega⟩ + v i ⟨2 * n, by omega⟩ < 3 / 4)
    (hr4 : ∀ i : Fin n, v i ⟨0, by omega⟩ + v i ⟨2 * n, by omega⟩ < 3 / 4) :
    ∃ A : GraphPartition (⊤ : SimpleGraph (Fin m)) n,
      ∀ i : Fin n, 3 / 4 ≤ bundleUtility (v i) (A.bundle i) := by
  classical
  let initBag (k : Fin n) : Finset (Fin m) := {⟨k.val, by omega⟩, ⟨2 * n - 1 - k.val, by omega⟩}
  have hinit_disj : Pairwise fun k₁ k₂ : Fin n ↦ Disjoint (initBag k₁) (initBag k₂) := by
    intro k₁ k₂ hne
    refine Finset.disjoint_left.mpr fun g hg₁ hg₂ ↦ ?_
    simp only [initBag, Finset.mem_insert, Finset.mem_singleton] at hg₁ hg₂
    have hne_val : k₁.val ≠ k₂.val := Fin.val_ne_of_ne hne
    rcases hg₁ with rfl | rfl <;> rcases hg₂ with h | h <;>
      have hv' := congrArg Fin.val h <;> dsimp only at hv' <;> omega
  have hinit_val : ∀ (i : Fin n) (k : Fin n),
      bundleUtility (v i) (initBag k) =
        v i ⟨k.val, by omega⟩ + v i ⟨2 * n - 1 - k.val, by omega⟩ := by
    intro i k
    have hne : (⟨k.val, by omega⟩ : Fin m) ≠ ⟨2 * n - 1 - k.val, by omega⟩ := by
      intro h; have hv' := congrArg Fin.val h; dsimp only at hv'; omega
    rw [bundleUtility_eq_sum, Finset.sum_pair hne]
  let Rall : Finset (Fin m) := Finset.univ.filter fun g ↦ 2 * n ≤ g.val
  have hinit_disj_R : ∀ k : Fin n, Disjoint (initBag k) Rall := by
    intro k
    refine Finset.disjoint_left.mpr fun g hg1 hg2 ↦ ?_
    have hge := (Finset.mem_filter.mp hg2).2
    simp only [initBag, Finset.mem_insert, Finset.mem_singleton] at hg1
    rcases hg1 with rfl | rfl <;> dsimp only at hge <;> omega
  have hcov_all : Finset.univ.biUnion initBag ∪ Rall = Finset.univ := by
    ext g
    simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and, Rall,
      Finset.mem_filter, iff_true]
    by_cases hlt : g.val < 2 * n
    · left
      by_cases hlt2 : g.val < n
      · exact ⟨⟨g.val, hlt2⟩, by simp [initBag]⟩
      · refine ⟨⟨2 * n - 1 - g.val, by omega⟩, ?_⟩
        simp only [initBag, Finset.mem_insert, Finset.mem_singleton]
        right; ext; dsimp only; omega
    · right; omega
  let x (i : Fin n) : ℝ := v i ⟨2 * n, by omega⟩
  suffices ∀ (k : ℕ) (hk : k ≤ n),
      ∃ (owner : Fin k → Fin n) (D : Fin k → Finset (Fin m)) (rem : Finset (Fin m)),
        Function.Injective owner ∧
        (∀ r : Fin k, D r ⊆ Rall) ∧
        rem ⊆ Rall ∧
        (∀ r : Fin k, Disjoint (D r) rem) ∧
        Pairwise (fun r₁ r₂ : Fin k ↦ Disjoint (D r₁) (D r₂)) ∧
        (Finset.univ.biUnion D ∪ rem = Rall) ∧
        (∀ r : Fin k, 3 / 4 ≤ bundleUtility (v (owner r)) (initBag ⟨r.val, by omega⟩ ∪ D r)) ∧
        (∀ j : Fin n, (∀ r : Fin k, owner r ≠ j) →
          ∀ r : Fin k, bundleUtility (v j) (initBag ⟨r.val, by omega⟩ ∪ D r) ≤
            max (bundleUtility (v j) (initBag ⟨r.val, by omega⟩)) (3 / 4 + x j)) by
    obtain ⟨owner, D, _, hinj, hDR, _, _, hD_disj, _, hsat, _⟩ := this n le_rfl
    have hsurj : Function.Surjective owner := Finite.injective_iff_surjective.mp hinj
    let eOwn : Fin n ≃ Fin n := Equiv.ofBijective owner ⟨hinj, hsurj⟩
    let P : GraphPacking (⊤ : SimpleGraph (Fin m)) n :=
      { bundle := fun i ↦ initBag (eOwn.symm i) ∪ D (eOwn.symm i)
        isBundle := fun _ ↦ isBundle_top _
        pairwiseDisjoint := fun i₁ i₂ hij ↦ by
          have hne : eOwn.symm i₁ ≠ eOwn.symm i₂ := eOwn.symm.injective.ne hij
          refine Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_right.mpr ⟨?_, ?_⟩,
            Finset.disjoint_union_right.mpr ⟨?_, ?_⟩⟩
          · exact hinit_disj hne
          · exact (hinit_disj_R _).mono_right (hDR _)
          · exact ((hinit_disj_R _).mono_right (hDR _)).symm
          · exact hD_disj hne }
    have : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
    obtain ⟨A, hPA⟩ := exists_partition_extending_packing connected_top_of_nonempty hn P
    refine ⟨A, fun i ↦ ?_⟩
    have h1 := hsat (eOwn.symm i)
    have h2 : owner (eOwn.symm i) = i := eOwn.apply_symm_apply i
    rw [h2] at h1
    exact h1.trans (bundleUtility_mono (hv i) (hPA i))
  intro k
  induction k with
  | zero =>
    intro _
    exact ⟨Fin.elim0, Fin.elim0, Rall, fun a ↦ Fin.elim0 a, fun a ↦ Fin.elim0 a, Subset.rfl,
      fun a ↦ Fin.elim0 a, fun a ↦ Fin.elim0 a, by simp, fun a ↦ Fin.elim0 a,
      fun _ _ a ↦ Fin.elim0 a⟩
  | succ k ih =>
    intro hk
    obtain ⟨owner, D, rem, hinj, hDR, hremR, hD_rem, hD_disj, hR_cov, hsat, hbound⟩ :=
      ih (Nat.le_of_succ_le hk)
    let active : Finset (Fin n) := Finset.univ.filter fun j ↦ ∀ r : Fin k, owner r ≠ j
    have hactive_ne : active.Nonempty := by
      have hused_card : (Finset.univ.image owner).card = k := by
        rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
      have hlt : (Finset.univ.image owner).card < (Finset.univ : Finset (Fin n)).card := by
        rw [hused_card, Finset.card_univ, Fintype.card_fin]; omega
      obtain ⟨j, _, hj_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
      refine ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, fun r hr ↦ ?_⟩⟩
      exact hj_not (Finset.mem_image.mpr ⟨r, Finset.mem_univ r, hr⟩)
    let bk : Fin n := ⟨k, hk⟩
    have hreach : ∃ j ∈ active, 3 / 4 ≤ bundleUtility (v j) (initBag bk ∪ rem) := by
      obtain ⟨j, hj⟩ := hactive_ne
      refine ⟨j, hj, ?_⟩
      by_contra hlt
      push Not at hlt
      have hj_free : ∀ r : Fin k, owner r ≠ j := (Finset.mem_filter.mp hj).2
      let partF (s : Fin n) : Finset (Fin m) :=
        if hs : s.val < k then initBag s ∪ D ⟨s.val, hs⟩
        else if s = bk then initBag bk ∪ rem
        else initBag s
      have hpart_disj : Pairwise fun s₁ s₂ : Fin n ↦ Disjoint (partF s₁) (partF s₂) := by
        intro s₁ s₂ hne
        dsimp only [partF]
        by_cases h1 : s₁.val < k <;> by_cases h2 : s₂.val < k
        · rw [dite_eq_left h1, dite_eq_left h2]
          refine Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_right.mpr
            ⟨hinit_disj hne, (hinit_disj_R _).mono_right (hDR _)⟩,
            Finset.disjoint_union_right.mpr
            ⟨((hinit_disj_R _).mono_right (hDR _)).symm,
              hD_disj (fun h ↦ hne (Fin.ext (by have := congrArg Fin.val h; exact this)))⟩⟩
        · rw [dite_eq_left h1, dite_eq_right h2]
          by_cases h2b : s₂ = bk
          · rw [ite_eq_left h2b]
            refine Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_right.mpr
              ⟨hinit_disj (h2b ▸ hne), (hinit_disj_R _).mono_right hremR⟩,
              Finset.disjoint_union_right.mpr
              ⟨((hinit_disj_R _).mono_right (hDR _)).symm, hD_rem _⟩⟩
          · rw [ite_eq_right h2b]
            exact Finset.disjoint_union_left.mpr
              ⟨hinit_disj hne, ((hinit_disj_R _).mono_right (hDR _)).symm⟩
        · rw [dite_eq_right h1, dite_eq_left h2]
          by_cases h1b : s₁ = bk
          · rw [ite_eq_left h1b]
            refine Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_right.mpr
              ⟨hinit_disj (h1b ▸ hne), (hinit_disj_R _).mono_right (hDR _)⟩,
              Finset.disjoint_union_right.mpr
              ⟨((hinit_disj_R _).mono_right hremR).symm, (hD_rem _).symm⟩⟩
          · rw [ite_eq_right h1b]
            exact Finset.disjoint_union_right.mpr
              ⟨hinit_disj hne, (hinit_disj_R _).mono_right (hDR _)⟩
        · rw [dite_eq_right h1, dite_eq_right h2]
          by_cases h1b : s₁ = bk <;> by_cases h2b : s₂ = bk
          · exact absurd (h1b.trans h2b.symm) hne
          · rw [ite_eq_left h1b, ite_eq_right h2b]
            exact Finset.disjoint_union_left.mpr
              ⟨hinit_disj (h1b ▸ hne), ((hinit_disj_R _).mono_right hremR).symm⟩
          · rw [ite_eq_right h1b, ite_eq_left h2b]
            exact Finset.disjoint_union_right.mpr
              ⟨hinit_disj (h2b ▸ hne), (hinit_disj_R _).mono_right hremR⟩
          · rw [ite_eq_right h1b, ite_eq_right h2b]
            exact hinit_disj hne
      have hpart_cov : Finset.univ.biUnion partF = Finset.univ := by
        ext g
        simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
        have hg := hcov_all ▸ Finset.mem_univ g
        rcases Finset.mem_union.mp hg with hg1 | hg2
        · obtain ⟨s, _, hgs⟩ := Finset.mem_biUnion.mp hg1
          refine ⟨s, ?_⟩
          dsimp only [partF]
          by_cases hs1 : s.val < k
          · rw [dite_eq_left hs1]; exact Finset.mem_union_left _ hgs
          · rw [dite_eq_right hs1]
            by_cases hs2 : s = bk
            · rw [ite_eq_left hs2]; exact Finset.mem_union_left _ (hs2 ▸ hgs)
            · rw [ite_eq_right hs2]; exact hgs
        · rw [← hR_cov] at hg2
          rcases Finset.mem_union.mp hg2 with hgD | hgrem
          · obtain ⟨r, _, hgr⟩ := Finset.mem_biUnion.mp hgD
            refine ⟨⟨r.val, by omega⟩, ?_⟩
            dsimp only [partF]
            rw [dite_eq_left r.isLt]
            exact Finset.mem_union_right _ hgr
          · refine ⟨bk, ?_⟩
            dsimp only [partF]
            rw [dite_eq_right (show ¬ bk.val < k by simp [bk]), ite_eq_left rfl]
            exact Finset.mem_union_right _ hgrem
      have htot_eq :
          bundleUtility (v j) Finset.univ = ∑ s : Fin n, bundleUtility (v j) (partF s) := by
        rw [← hpart_cov,
          bundleUtility_biUnion (v j) Finset.univ partF (fun a _ b _ h ↦ hpart_disj h)]
      have hterm_le : ∀ s : Fin n, s ≠ bk →
          bundleUtility (v j) (partF s) ≤ max (bundleUtility (v j) (initBag s)) (3 / 4 + x j) := by
        intro s hsbk
        dsimp only [partF]
        by_cases hs1 : s.val < k
        · rw [dite_eq_left hs1]
          exact hbound j hj_free ⟨s.val, hs1⟩
        · rw [dite_eq_right hs1, ite_eq_right hsbk]
          exact le_max_left _ _
      have hbk_term : bundleUtility (v j) (partF bk) <
          max (bundleUtility (v j) (initBag bk)) (3 / 4 + x j) := by
        have h1 : partF bk = initBag bk ∪ rem := by
          dsimp only [partF]
          rw [dite_eq_right (show ¬ bk.val < k by simp [bk]), ite_eq_left rfl]
        rw [h1]
        have hx0 : 0 ≤ x j := hv j ⟨2 * n, by omega⟩
        calc bundleUtility (v j) (initBag bk ∪ rem) < 3 / 4 := hlt
          _ ≤ 3 / 4 + x j := by linarith
          _ ≤ max (bundleUtility (v j) (initBag bk)) (3 / 4 + x j) := le_max_right _ _
      have hsum_lt : ∑ s : Fin n, bundleUtility (v j) (partF s) <
          ∑ s : Fin n, max (bundleUtility (v j) (initBag s)) (3 / 4 + x j) := by
        refine Finset.sum_lt_sum (fun s _ ↦ ?_) ⟨bk, Finset.mem_univ bk, hbk_term⟩
        by_cases hsbk : s = bk
        · exact hsbk ▸ hbk_term.le
        · exact hterm_le s hsbk
      have hmaster := master_bag_bound hn hm (hv j) (hanti j) (hmms j) (hr2 j) (hr3 j) (hr4 j)
      have hrhs_eq : ∑ s : Fin n, max (bundleUtility (v j) (initBag s)) (3 / 4 + x j) =
          ∑ s : Fin n,
            max (v j ⟨s.val, by omega⟩ + v j ⟨2 * n - 1 - s.val, by omega⟩) (3 / 4 + x j) :=
        Finset.sum_congr rfl fun s _ ↦ by rw [hinit_val j s]
      rw [hrhs_eq] at hsum_lt
      linarith
    have hsmall : ∀ j ∈ active, ∀ g ∈ rem, v j g ≤ x j := fun j _ g hg ↦
      hanti j (Fin.mk_le_mk.mpr (Finset.mem_filter.mp (hremR hg)).2)
    obtain ⟨i_new, hi_act, D_new, hD_new_sub, hD_new_sat, hD_new_bound⟩ :=
      fill_single_bag ((hinit_disj_R bk).mono_right hremR) hsmall hreach
    have hi_fresh : ∀ r : Fin k, owner r ≠ i_new := (Finset.mem_filter.mp hi_act).2
    let owner' : Fin (k + 1) → Fin n := Fin.snoc owner i_new
    let D' : Fin (k + 1) → Finset (Fin m) := Fin.snoc D D_new
    let rem' : Finset (Fin m) := rem \ D_new
    refine ⟨owner', D', rem', ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro a b
      refine Fin.lastCases ?_ (fun a' ↦ ?_) a
      · refine Fin.lastCases (fun _ ↦ rfl) (fun b' hb ↦ ?_) b
        simp only [owner', Fin.snoc_last, Fin.snoc_castSucc] at hb
        exact absurd hb.symm (hi_fresh b')
      · refine Fin.lastCases (fun hb ↦ ?_) (fun b' hb ↦ ?_) b
        · simp only [owner', Fin.snoc_last, Fin.snoc_castSucc] at hb
          exact absurd hb (hi_fresh a')
        · simp only [owner', Fin.snoc_castSucc] at hb
          exact congrArg Fin.castSucc (hinj hb)
    · intro r
      refine Fin.lastCases ?_ (fun r' ↦ ?_) r
      · simp only [D', Fin.snoc_last]; exact hD_new_sub.trans hremR
      · simp only [D', Fin.snoc_castSucc]; exact hDR r'
    · exact Finset.sdiff_subset.trans hremR
    · intro r
      refine Fin.lastCases ?_ (fun r' ↦ ?_) r
      · simp only [D', Fin.snoc_last, rem']; exact Finset.disjoint_sdiff
      · simp only [D', Fin.snoc_castSucc, rem']
        exact (hD_rem r').mono_right Finset.sdiff_subset
    · intro a b
      refine Fin.lastCases ?_ (fun a' ↦ ?_) a
      · refine Fin.lastCases (fun h ↦ absurd rfl h) (fun b' _ ↦ ?_) b
        simp only [D', Fin.snoc_last, Fin.snoc_castSucc]
        exact (hD_rem b').symm.mono_left hD_new_sub
      · refine Fin.lastCases (fun _ ↦ ?_) (fun b' h ↦ ?_) b
        · simp only [D', Fin.snoc_last, Fin.snoc_castSucc]
          exact (hD_rem a').mono_right hD_new_sub
        · simp only [D', Fin.snoc_castSucc]
          exact hD_disj (fun heq ↦ h (congrArg Fin.castSucc heq))
    · ext g
      simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and, rem',
        Finset.mem_sdiff]
      rw [← hR_cov, Finset.mem_union, Finset.mem_biUnion]
      constructor
      · rintro (⟨r, hgr⟩ | ⟨hgrem, _⟩)
        · refine Fin.lastCases ?_ (fun r' ↦ ?_) r hgr
          · intro h; simp only [D', Fin.snoc_last] at h; exact Or.inr (hD_new_sub h)
          · intro h; simp only [D', Fin.snoc_castSucc] at h
            exact Or.inl ⟨r', Finset.mem_univ r', h⟩
        · exact Or.inr hgrem
      · rintro (⟨r', _, hgr'⟩ | hgrem)
        · left; exact ⟨r'.castSucc, by simpa [D'] using hgr'⟩
        · by_cases hgn : g ∈ D_new
          · left; exact ⟨Fin.last k, by simpa [D'] using hgn⟩
          · right; exact ⟨hgrem, hgn⟩
    · intro r
      refine Fin.lastCases ?_ (fun r' ↦ ?_) r
      · simp only [owner', D', Fin.snoc_last, Fin.val_last]
        exact hD_new_sat
      · simp only [owner', D', Fin.snoc_castSucc, Fin.val_castSucc]
        exact hsat r'
    · intro j hj r
      have hj_old : ∀ r' : Fin k, owner r' ≠ j := fun r' ↦ by
        have := hj r'.castSucc; simpa [owner'] using this
      have hj_act : j ∈ active := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj_old⟩
      refine Fin.lastCases ?_ (fun r' ↦ ?_) r
      · simp only [D', Fin.snoc_last, Fin.val_last]
        exact hD_new_bound j hj_act
      · simp only [D', Fin.snoc_castSucc, Fin.val_castSucc]
        exact hbound j hj_old r'

end PotentialBagFilling

section MainTheorem

/-- Ordered-instance `3/4`-MMS existence by induction on the number of agents `n ≥ 1`. -/
private lemma exists_threeQuarters_mmsAllocation_ordered :
    ∀ (n : ℕ) (hn : 0 < n) {m : ℕ} (v : Fin n → Fin m → ℝ),
      (∀ i g, 0 ≤ v i g) → (∀ i, Antitone (v i)) →
      ∃ A : GraphPartition (⊤ : SimpleGraph (Fin m)) n,
        IsApproxMMSAllocation (⊤ : SimpleGraph (Fin m)) hn v (3 / 4) A := by
  classical
  intro n
  induction n with
  | zero => intro hn; omega
  | succ n ih =>
    intro hn m v hv hanti
    by_cases hn0 : n = 0
    · subst hn0
      let A : GraphPartition (⊤ : SimpleGraph (Fin m)) 1 :=
        { bundle := fun _ ↦ Finset.univ
          isBundle := fun _ ↦ isBundle_top _
          pairwiseDisjoint := fun a b hab ↦ absurd (Subsingleton.elim a b) hab
          covers := fun g ↦ ⟨0, Finset.mem_univ g⟩ }
      refine ⟨A, isApproxMMSAllocation_iff.mpr fun i ↦ ?_⟩
      have hmms_le : mms (⊤ : SimpleGraph (Fin m)) hn (v i) ≤ bundleUtility (v i) Finset.univ := by
        have h1 := mul_mms_le_totalUtility (⊤ : SimpleGraph (Fin m)) hn (hv i) ⟨A⟩
        simpa using h1
      have hmms_nn : 0 ≤ mms (⊤ : SimpleGraph (Fin m)) hn (v i) :=
        mms_nonneg (⊤ : SimpleGraph (Fin m)) hn (hv i) ⟨A⟩
      have hAb : A.bundle i = Finset.univ := rfl
      rw [hAb]
      linarith
    · have hn_pos : 0 < n := Nat.pos_of_ne_zero hn0
      have hP_ex : Nonempty (GraphPartition (⊤ : SimpleGraph (Fin m)) (n + 1)) :=
        nonempty_graphPartition_top hn
      have hstep_remove : ∀ (i₀ : Fin (n + 1)) (S : Finset (Fin m)),
          (3 / 4) * mms (⊤ : SimpleGraph (Fin m)) hn (v i₀) ≤ bundleUtility (v i₀) S →
          (∀ j : Fin (n + 1), j ≠ i₀ →
            mms (⊤ : SimpleGraph (Fin m)) hn (v j) ≤
              mms (⊤ : SimpleGraph {g : Fin m // g ∉ S}) hn_pos (fun g ↦ v j g.1)) →
          ∃ A : GraphPartition (⊤ : SimpleGraph (Fin m)) (n + 1),
            IsApproxMMSAllocation (⊤ : SimpleGraph (Fin m)) hn v (3 / 4) A := by
        intro i₀ S hi₀_sat hrem_mms
        let Sc : Finset (Fin m) := Finset.univ.filter fun g ↦ g ∉ S
        let m' := Sc.card
        let emb : Fin m' ↪o Fin m := Sc.orderEmbOfFin rfl
        let eSc : Fin m' ≃ {g : Fin m // g ∉ S} :=
          { toFun := fun k ↦ ⟨emb k, (Finset.mem_filter.mp (Sc.orderEmbOfFin_mem rfl k)).2⟩
            invFun := fun g ↦
              (Sc.orderIsoOfFin rfl).symm ⟨g.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, g.2⟩⟩
            left_inv := fun k ↦ by
              change (Sc.orderIsoOfFin rfl).symm (Sc.orderIsoOfFin rfl k) = k
              exact (Sc.orderIsoOfFin rfl).symm_apply_apply k
            right_inv := fun g ↦ by
              ext
              dsimp only [emb]
              have hval : Sc.orderEmbOfFin rfl ((Sc.orderIsoOfFin rfl).symm
                  ⟨g.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, g.2⟩⟩) =
                ((Sc.orderIsoOfFin rfl) ((Sc.orderIsoOfFin rfl).symm
                  ⟨g.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, g.2⟩⟩)).1 := rfl
              rw [hval, (Sc.orderIsoOfFin rfl).apply_symm_apply] }
        let remAgents : Finset (Fin (n + 1)) := Finset.univ.erase i₀
        have hrem_card : remAgents.card = n := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ, Fintype.card_fin]
          omega
        let eAg : Fin n ≃ remAgents :=
          (Fin.castOrderIso hrem_card.symm).toEquiv.trans remAgents.equivFin.symm
        let v' : Fin n → Fin m' → ℝ := fun a k ↦ v (eAg a).1 (emb k)
        have hv' : ∀ a k, 0 ≤ v' a k := fun a k ↦ hv (eAg a).1 (emb k)
        have hanti' : ∀ a, Antitone (v' a) := fun a k₁ k₂ hle ↦ hanti (eAg a).1 (emb.monotone hle)
        obtain ⟨A', hA'⟩ := ih hn_pos v' hv' hanti'
        have hP_m' : Nonempty (GraphPartition (⊤ : SimpleGraph (Fin m')) n) :=
          nonempty_graphPartition_top hn_pos
        let liftB : Fin (n + 1) → Finset (Fin m) := fun j ↦
          if hj : j = i₀ then S
          else (A'.bundle (eAg.symm ⟨j, Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩⟩)).map
            emb.toEmbedding
        refine ⟨{
          bundle := liftB
          isBundle := fun _ ↦ isBundle_top _
          pairwiseDisjoint := fun j₁ j₂ hj ↦ by
            dsimp only [liftB]
            by_cases h1 : j₁ = i₀ <;> by_cases h2 : j₂ = i₀
            · exact absurd (h1.trans h2.symm) hj
            · rw [dite_eq_left h1, dite_eq_right h2]
              refine Finset.disjoint_right.mpr fun g hg ↦ ?_
              obtain ⟨k, _, rfl⟩ := Finset.mem_map.mp hg
              exact (Finset.mem_filter.mp (Sc.orderEmbOfFin_mem rfl k)).2
            · rw [dite_eq_right h1, dite_eq_left h2]
              refine Finset.disjoint_left.mpr fun g hg ↦ ?_
              obtain ⟨k, _, rfl⟩ := Finset.mem_map.mp hg
              exact (Finset.mem_filter.mp (Sc.orderEmbOfFin_mem rfl k)).2
            · rw [dite_eq_right h1, dite_eq_right h2]
              have hne : eAg.symm ⟨j₁, Finset.mem_erase.mpr ⟨h1, Finset.mem_univ j₁⟩⟩ ≠
                  eAg.symm ⟨j₂, Finset.mem_erase.mpr ⟨h2, Finset.mem_univ j₂⟩⟩ := fun heq ↦
                hj (congrArg Subtype.val (eAg.symm.injective heq))
              exact (Finset.disjoint_map _).mpr (A'.pairwiseDisjoint hne)
          covers := fun g ↦ by
            by_cases hgS : g ∈ S
            · exact ⟨i₀, by simp [liftB, hgS]⟩
            · let k := eSc.symm ⟨g, hgS⟩
              obtain ⟨a, ha⟩ := A'.covers k
              refine ⟨(eAg a).1, ?_⟩
              have hne : (eAg a).1 ≠ i₀ := (Finset.mem_erase.mp (eAg a).2).1
              simp only [liftB, dite_eq_right hne, Finset.mem_map]
              refine ⟨k, ?_, ?_⟩
              · have heq :
                    eAg.symm ⟨(eAg a).1, Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩⟩ = a :=
                  eAg.symm_apply_apply a
                rwa [heq]
              · exact congrArg Subtype.val (eSc.apply_symm_apply ⟨g, hgS⟩)
        }, isApproxMMSAllocation_iff.mpr fun j ↦ ?_⟩
        dsimp only [liftB]
        by_cases hj : j = i₀
        · rw [dite_eq_left hj]
          exact hj ▸ hi₀_sat
        · rw [dite_eq_right hj, bundleUtility_map]
          let a := eAg.symm ⟨j, Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩⟩
          have ha_val : (eAg a).1 = j := congrArg Subtype.val (eAg.apply_symm_apply _)
          have h1 : (3 / 4) * mms (⊤ : SimpleGraph (Fin m')) hn_pos (v' a) ≤
              bundleUtility (v' a) (A'.bundle a) := isApproxMMSAllocation_iff.mp hA' a
          have hv'_eq : v' a = fun k ↦ v j (emb k) := by ext k; simp [v', ha_val]
          have hmms_iso : mms (⊤ : SimpleGraph (Fin m')) hn_pos (v' a) =
              mms (⊤ : SimpleGraph {g : Fin m // g ∉ S}) hn_pos (fun g ↦ v j g.1) := by
            rw [hv'_eq]
            exact mms_congr_iso (completeGraphIso eSc) hn_pos (fun g ↦ v j g.1) hP_m'
          have h2 : mms (⊤ : SimpleGraph (Fin m)) hn (v j) ≤
              mms (⊤ : SimpleGraph (Fin m')) hn_pos (v' a) := by
            rw [hmms_iso]; exact hrem_mms j hj
          rw [hv'_eq] at h1 h2
          calc (3 / 4) * mms (⊤ : SimpleGraph (Fin m)) hn (v j)
              ≤ (3 / 4) * mms (⊤ : SimpleGraph (Fin m')) hn_pos (fun k ↦ v j (emb k)) := by
                linarith
            _ ≤ bundleUtility (fun k ↦ v j (emb k)) (A'.bundle a) := h1
      -- Case 0: Some agent has `mms = 0`.
      by_cases hzero : ∃ i₀ : Fin (n + 1), mms (⊤ : SimpleGraph (Fin m)) hn (v i₀) = 0
      · obtain ⟨i₀, hi₀⟩ := hzero
        refine hstep_remove i₀ ∅ (by rw [hi₀, mul_zero, bundleUtility_empty]) fun j _ ↦ ?_
        have hP_Sc :
            Nonempty (GraphPartition (⊤ : SimpleGraph {g : Fin m // g ∉ (∅ : Finset (Fin m))}) n) :=
          nonempty_graphPartition_top hn_pos
        let eEmpty : {g : Fin m // g ∉ (∅ : Finset (Fin m))} ≃ Fin m :=
          { toFun := Subtype.val
            invFun := fun g ↦ ⟨g, Finset.notMem_empty g⟩
            left_inv := fun _ ↦ rfl
            right_inv := fun _ ↦ rfl }
        have hiso := mms_congr_iso (completeGraphIso eEmpty) hn_pos (v j) hP_Sc
        change mms (⊤ : SimpleGraph {g : Fin m // g ∉ (∅ : Finset (Fin m))}) hn_pos
            (fun g ↦ v j g.1) = mms (⊤ : SimpleGraph (Fin m)) hn_pos (v j) at hiso
        rw [hiso]
        by_cases hm0 : m = 0
        · subst hm0
          have h1 : mms (⊤ : SimpleGraph (Fin 0)) hn (v j) ≤ 0 := by
            have := mul_mms_le_totalUtility (⊤ : SimpleGraph (Fin 0)) hn (hv j) hP_ex
            have htot : bundleUtility (v j) (Finset.univ : Finset (Fin 0)) = 0 := by
              simp [bundleUtility_eq_sum]
            rw [htot] at this
            have hnpos : (0 : ℝ) < (n + 1 : ℕ) := Nat.cast_pos.mpr hn
            nlinarith
          have h2 : 0 ≤ mms (⊤ : SimpleGraph (Fin 0)) hn_pos (v j) :=
            mms_nonneg _ hn_pos (hv j) (nonempty_graphPartition_top hn_pos)
          linarith
        · have : Nonempty (Fin m) := ⟨⟨0, Nat.pos_of_ne_zero hm0⟩⟩
          rw [← pmms_eq_mms_of_connected connected_top_of_nonempty hn (hv j),
              ← pmms_eq_mms_of_connected connected_top_of_nonempty hn_pos (hv j)]
          exact pmms_le_pmms_of_le (⊤ : SimpleGraph (Fin m)) hn_pos (Nat.le_succ n) (v j)
      -- Normalize utilities by `1 / mms_i`.
      push Not at hzero
      have hmms_pos : ∀ i : Fin (n + 1), 0 < mms (⊤ : SimpleGraph (Fin m)) hn (v i) := fun i ↦
        lt_of_le_of_ne (mms_nonneg _ hn (hv i) hP_ex) (Ne.symm (hzero i))
      let w : Fin (n + 1) → Fin m → ℝ := fun i g ↦
        (mms (⊤ : SimpleGraph (Fin m)) hn (v i))⁻¹ * v i g
      have hw : ∀ i g, 0 ≤ w i g := fun i g ↦
        mul_nonneg (inv_nonneg.mpr (hmms_pos i).le) (hv i g)
      have hw_anti : ∀ i, Antitone (w i) := fun i a b hab ↦
        mul_le_mul_of_nonneg_left (hanti i hab) (inv_nonneg.mpr (hmms_pos i).le)
      have hw_mms : ∀ i : Fin (n + 1), mms (⊤ : SimpleGraph (Fin m)) hn (w i) = 1 := fun i ↦ by
        dsimp only [w]
        rw [mms_const_mul _ hn (inv_nonneg.mpr (hmms_pos i).le) (v i) hP_ex]
        exact inv_mul_cancel₀ (ne_of_gt (hmms_pos i))
      have hfrom_w : (∃ A : GraphPartition (⊤ : SimpleGraph (Fin m)) (n + 1),
            ∀ i : Fin (n + 1), 3 / 4 ≤ bundleUtility (w i) (A.bundle i)) →
          ∃ A : GraphPartition (⊤ : SimpleGraph (Fin m)) (n + 1),
            IsApproxMMSAllocation (⊤ : SimpleGraph (Fin m)) hn v (3 / 4) A := by
        rintro ⟨A, hA⟩
        refine ⟨A, isApproxMMSAllocation_iff.mpr fun i ↦ ?_⟩
        have h1 := hA i
        dsimp only [w] at h1
        rw [bundleUtility_const_mul] at h1
        have hpos := hmms_pos i
        have h2 := mul_le_mul_of_nonneg_left h1 hpos.le
        have h3 : mms (⊤ : SimpleGraph (Fin m)) hn (v i) *
            ((mms (⊤ : SimpleGraph (Fin m)) hn (v i))⁻¹ * bundleUtility (v i) (A.bundle i)) =
            bundleUtility (v i) (A.bundle i) := by
          rw [← mul_assoc, mul_inv_cancel₀ (ne_of_gt hpos), one_mul]
        linarith
      have hred_w : ∀ (i₀ : Fin (n + 1)) (S : Finset (Fin m)),
          3 / 4 ≤ bundleUtility (w i₀) S →
          (∀ j : Fin (n + 1), j ≠ i₀ →
            1 ≤ mms (⊤ : SimpleGraph {g : Fin m // g ∉ S}) hn_pos (fun g ↦ w j g.1)) →
          ∃ A : GraphPartition (⊤ : SimpleGraph (Fin m)) (n + 1),
            IsApproxMMSAllocation (⊤ : SimpleGraph (Fin m)) hn v (3 / 4) A := by
        intro i₀ S hi₀ hrem
        have hP_Sc : Nonempty (GraphPartition (⊤ : SimpleGraph {g : Fin m // g ∉ S}) n) :=
          nonempty_graphPartition_top hn_pos
        refine hstep_remove i₀ S ?_ fun j hj ↦ ?_
        · dsimp only [w] at hi₀
          rw [bundleUtility_const_mul] at hi₀
          have hpos := hmms_pos i₀
          have h2 := mul_le_mul_of_nonneg_left hi₀ hpos.le
          have h3 : mms (⊤ : SimpleGraph (Fin m)) hn (v i₀) *
              ((mms (⊤ : SimpleGraph (Fin m)) hn (v i₀))⁻¹ * bundleUtility (v i₀) S) =
              bundleUtility (v i₀) S := by
            rw [← mul_assoc, mul_inv_cancel₀ (ne_of_gt hpos), one_mul]
          linarith
        · have h1 := hrem j hj
          dsimp only [w] at h1
          rw [mms_const_mul _ hn_pos (inv_nonneg.mpr (hmms_pos j).le)
            (fun g : {g : Fin m // g ∉ S} ↦ v j g.1) hP_Sc] at h1
          have hpos := hmms_pos j
          have h2 := mul_le_mul_of_nonneg_left h1 hpos.le
          have h3 : mms (⊤ : SimpleGraph (Fin m)) hn (v j) *
              ((mms (⊤ : SimpleGraph (Fin m)) hn (v j))⁻¹ *
                mms (⊤ : SimpleGraph {g : Fin m // g ∉ S}) hn_pos (fun g ↦ v j g.1)) =
              mms (⊤ : SimpleGraph {g : Fin m // g ∉ S}) hn_pos (fun g ↦ v j g.1) := by
            rw [← mul_assoc, mul_inv_cancel₀ (ne_of_gt hpos), one_mul]
          linarith
      -- Check `R₁`.
      by_cases hr1 : ∃ (i₀ : Fin (n + 1)) (h : 0 < m), 3 / 4 ≤ w i₀ ⟨0, h⟩
      · obtain ⟨i₀, hm0, hi₀⟩ := hr1
        let S₁ : Finset (Fin m) :=
          Finset.univ.filter fun g ↦ (0 * (n + 1) + 1) - 1 ≤ g.val ∧ g.val < 0 * (n + 1) + 1
        have hS₁ : S₁ = {⟨0, hm0⟩} := by
          ext g; simp only [S₁, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
            Fin.ext_iff]; omega
        refine hred_w i₀ S₁ (by rw [hS₁, bundleUtility_singleton]; exact hi₀) fun j _ ↦ ?_
        exact pigeonhole_reduction (k := 1) (by omega) le_rfl (by omega) (by omega)
          (hw j) (hw_anti j) (hw_mms j).ge
      -- Check `R₂`.
      by_cases hr2 : ∃ (i₀ : Fin (n + 1)) (h : (n + 1) + 1 ≤ m),
          3 / 4 ≤ w i₀ ⟨n, by omega⟩ + w i₀ ⟨n + 1, by omega⟩
      · obtain ⟨i₀, hm2, hi₀⟩ := hr2
        let S₂ : Finset (Fin m) :=
          Finset.univ.filter fun g ↦
            (1 * (n + 1) + 1) - 2 ≤ g.val ∧ g.val < 1 * (n + 1) + 1
        have hS₂ : S₂ = {⟨n, by omega⟩, ⟨n + 1, by omega⟩} := by
          ext g
          simp only [S₂, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_singleton, Fin.ext_iff]
          omega
        have hne₂ : (⟨n, by omega⟩ : Fin m) ≠ ⟨n + 1, by omega⟩ := by
          intro h; have hv' := congrArg Fin.val h; dsimp only at hv'; omega
        refine hred_w i₀ S₂
          (by rw [hS₂, bundleUtility_eq_sum, Finset.sum_pair hne₂]; exact hi₀) fun j _ ↦ ?_
        exact pigeonhole_reduction (k := 2) (by omega) (by omega) (by omega) (by omega)
          (hw j) (hw_anti j) (hw_mms j).ge
      push Not at hr1 hr2
      have hm_ge : 2 * (n + 1) + 1 ≤ m :=
        two_mul_add_one_le_of_not_r1_r2 hn (hw ⟨0, hn⟩) (hw_anti ⟨0, hn⟩) (hw_mms ⟨0, hn⟩).ge
          (hr1 ⟨0, hn⟩) (hr2 ⟨0, hn⟩)
      -- Check `R₃`.
      by_cases hr3 : ∃ i₀ : Fin (n + 1),
          3 / 4 ≤ w i₀ ⟨2 * (n + 1) - 2, by omega⟩ + w i₀ ⟨2 * (n + 1) - 1, by omega⟩ +
            w i₀ ⟨2 * (n + 1), by omega⟩
      · obtain ⟨i₀, hi₀⟩ := hr3
        let S₃ : Finset (Fin m) :=
          Finset.univ.filter fun g ↦
            (2 * (n + 1) + 1) - 3 ≤ g.val ∧ g.val < 2 * (n + 1) + 1
        let a₁ : Fin m := ⟨2 * (n + 1) - 2, by omega⟩
        let a₂ : Fin m := ⟨2 * (n + 1) - 1, by omega⟩
        let a₃ : Fin m := ⟨2 * (n + 1), by omega⟩
        have hS₃ : S₃ = {a₁, a₂, a₃} := by
          ext g
          simp only [S₃, a₁, a₂, a₃, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
          omega
        have hS₃_val : bundleUtility (w i₀) S₃ = w i₀ a₁ + w i₀ a₂ + w i₀ a₃ := by
          rw [hS₃, bundleUtility_eq_sum]
          have h12 : a₁ ≠ a₂ := by
            intro h; have := congrArg Fin.val h; dsimp [a₁, a₂] at this; omega
          have h13 : a₁ ≠ a₃ := by
            intro h; have := congrArg Fin.val h; dsimp [a₁, a₃] at this; omega
          have h23 : a₂ ≠ a₃ := by
            intro h; have := congrArg Fin.val h; dsimp [a₂, a₃] at this; omega
          rw [Finset.sum_insert (by simp [h12, h13]), Finset.sum_pair h23]
          ring
        refine hred_w i₀ S₃ (by rw [hS₃_val]; exact hi₀) fun j _ ↦ ?_
        exact pigeonhole_reduction (k := 3) (by omega) (by omega) (by omega) (by omega)
          (hw j) (hw_anti j) (hw_mms j).ge
      push Not at hr3
      -- Check `R₄`.
      by_cases hr4 : ∃ i₀ : Fin (n + 1),
          3 / 4 ≤ w i₀ ⟨0, by omega⟩ + w i₀ ⟨2 * (n + 1), by omega⟩
      · obtain ⟨i₀, hi₀⟩ := hr4
        let S₄ : Finset (Fin m) := {⟨0, by omega⟩, ⟨2 * (n + 1), by omega⟩}
        have hne₄ : (⟨0, by omega⟩ : Fin m) ≠ ⟨2 * (n + 1), by omega⟩ := by
          intro h; have hv' := congrArg Fin.val h; dsimp only at hv'; omega
        refine hred_w i₀ S₄
          (by rw [bundleUtility_eq_sum, Finset.sum_pair hne₄]; exact hi₀) fun j _ ↦ ?_
        have hwj2n : w j ⟨2 * (n + 1), by omega⟩ < 1 / 4 := by
          have h1 : w j ⟨2 * (n + 1), by omega⟩ ≤ w j ⟨2 * (n + 1) - 2, by omega⟩ :=
            hw_anti j (Fin.mk_le_mk.mpr (by omega))
          have h2 : w j ⟨2 * (n + 1), by omega⟩ ≤ w j ⟨2 * (n + 1) - 1, by omega⟩ :=
            hw_anti j (Fin.mk_le_mk.mpr (by omega))
          linarith [hr3 j]
        exact r4_reduction (by omega) hm_ge (hw j) (hr1 j (by omega)) hwj2n (hw_mms j).ge
      push Not at hr4
      exact hfrom_w (bagFilling_threeQuarters hn hm_ge hw hw_anti
        (fun i ↦ (hw_mms i).ge) (fun i ↦ hr2 i (by omega)) hr3 hr4)

/-- **Unconditional `3/4`-MMS Existence on Complete Graphs**: for every finite vertex set `V` and
every `n ≥ 1` agents with nonnegative additive utilities `u : Fin n → V → ℝ`, there exists a
`(3 / 4)`-mms-allocation on `⊤ : SimpleGraph V`. -/
theorem exists_threeQuarters_mmsAllocation_top {V : Type*} [Finite V] {n : ℕ} (hn : 0 < n)
    {u : Fin n → V → ℝ} (hu : ∀ i v, 0 ≤ u i v) :
    ∃ A : GraphPartition (⊤ : SimpleGraph V) n,
      IsApproxMMSAllocation (⊤ : SimpleGraph V) hn u (3 / 4) A :=
  exists_approxMMSAllocation_top_of_ordered
    (fun {_m k} hk w hw hanti ↦ exists_threeQuarters_mmsAllocation_ordered k hk w hw hanti)
    hn hu

end MainTheorem

end Papers.arxiv_2508_06343
