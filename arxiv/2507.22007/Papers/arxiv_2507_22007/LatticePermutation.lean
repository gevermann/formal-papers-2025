module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Michael Dymond and Vojtěch Kaluža, "Extending Bilipschitz Mappings between Separated Nets",
arXiv:2507.22007 (Annales Fennici Mathematici 51(1), 2026, 237-260,
DOI: 10.54330/afm.181562), https://arxiv.org/abs/2507.22007. Original paper copyright (c) 2026
the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2507_22007.Defs

import Papers.arxiv_2507_22007.SimultaneousSwitching
import PaperLib.Topology.MetricSpace.BiLipschitzDistortion
import Mathlib.Data.Finset.Pi
import Mathlib.Data.Int.Interval

/-!
# Bi-Lipschitz Realizations of Bounded-Displacement Lattice Permutations

This module proves that any bounded-displacement permutation `σ` of the scaled lattice
`N⁻¹ ℤ^{d-1}` (`dist (σ u) u ≤ T`) can be realized on a horizontal slice `ℝ^{d-1} × {m}` inside
`ℝ^d` (`d ≥ 2`) by a bijective, globally `2^(6d+10) * N^(2d+1) * T^(2d)`-bi-Lipschitz self-map
`Υ` of `ℝ^d` that equals the identity outside `ℝ^{d-1} × (m - 1/2, m + 1/2)` and preserves the
closed slab `ℝ^{d-1} × [m - 1/2, m + 1/2]`.

The proof first treats the base case `(N = 1, m = 0)` by bounding the vertex degree of the
tube-intersection graph on `ℤ^{d-1}`, coloring it via `SimpleGraph.colorable_of_finite_degree_lt`,
and applying `simultaneous_switching_of_le` three times (vertical lift to distinct coloring
heights, horizontal permutation at those heights, and vertical projection back to height `0`). The
general case reduces to `(1, 0)` by conjugation with `(u, t) ↦ (N u, t - m)`.

## Main declarations

- `Papers.arxiv_2507_22007.specific_applied_permute`: global bi-Lipschitz realization of a
  bounded-displacement permutation of `scaledIntLattice (d - 1) N` on `horizSlice hd0 {m}`.

## Source correspondence

- `ddim_p.tex` (`arXiv:2507.22007`):
  `\label{lemma:_specific_applied_permute}` (`specific_applied_permute`).

## Formalization Notes

None.
-/

public section

open CoarseSpace (euclideanIntLattice mem_euclideanIntLattice_iff)
open Metric Set
open scoped NNReal

namespace Papers.arxiv_2507_22007

section Helpers

private lemma horizProj_convex_comb {d : ℕ} (t : ℝ) (x y : EuclideanSpace ℝ (Fin d)) :
    horizProj ((1 - t) • x + t • y) = (1 - t) • horizProj x + t • horizProj y := by
  ext i
  simp [horizProj_apply]

private lemma lastCoord_convex_comb {d : ℕ} (hd : 0 < d) (t : ℝ)
    (x y : EuclideanSpace ℝ (Fin d)) :
    lastCoord hd ((1 - t) • x + t • y) = (1 - t) * lastCoord hd x + t * lastCoord hd y := by
  simp [lastCoord_def]

private lemma image_eq_of_bijective_eqOn_compl {α : Type*} {f : α → α} {s : Set α}
    (hf : Function.Bijective f) (hfix : ∀ x, x ∉ s → f x = x) : f '' s = s := by
  ext y
  refine ⟨?_, fun hy ↦ ?_⟩
  · rintro ⟨x, hx, rfl⟩
    by_contra hnot
    exact hnot ((hf.injective (hfix (f x) hnot)).symm ▸ hx)
  · obtain ⟨x, rfl⟩ := hf.surjective y
    refine ⟨x, ?_, rfl⟩
    by_contra hx
    rw [hfix x hx] at hy
    exact hx hy

private lemma mem_thickening_vertical_tube {d : ℕ} (hd0 : 0 < d)
    {v : EuclideanSpace ℝ (Fin (d - 1))} {t₁ t₂ h : ℝ}
    (ht₁ : t₁ ∈ Set.Icc (0 : ℝ) (1 / 4)) (ht₂ : t₂ ∈ Set.Icc (0 : ℝ) (1 / 4))
    (hh0 : 0 < h) (hh4 : h ≤ 1 / 4) {p : EuclideanSpace ℝ (Fin d)}
    (hp : p ∈ Metric.thickening (h / 2)
      (segment ℝ (pairLast hd0 v t₁) (pairLast hd0 v t₂))) :
    dist (horizProj p) v < 1 / 2 ∧ lastCoord hd0 p ∈ Set.Ioo (-1 / 2 : ℝ) (1 / 2) := by
  rw [mem_thickening_segment_iff] at hp
  obtain ⟨t, ht, hpq⟩ := hp
  set q : EuclideanSpace ℝ (Fin d) :=
    (1 - t) • pairLast hd0 v t₁ + t • pairLast hd0 v t₂
  have hproj_q : horizProj q = v := by
    dsimp [q]
    rw [horizProj_convex_comb, horizProj_pairLast, horizProj_pairLast, ← add_smul,
      sub_add_cancel, one_smul]
  have hdist_proj : dist (horizProj p) v < 1 / 2 := by
    calc dist (horizProj p) v = dist (horizProj p) (horizProj q) := by rw [hproj_q]
      _ ≤ dist p q := dist_horizProj_le p q
      _ < h / 2 := hpq
      _ < 1 / 2 := by linarith
  have hlast_q : lastCoord hd0 q = (1 - t) * t₁ + t * t₂ := by
    dsimp [q]
    rw [lastCoord_convex_comb, lastCoord_pairLast, lastCoord_pairLast]
  have hlast_q_bounds : 0 ≤ lastCoord hd0 q ∧ lastCoord hd0 q ≤ 1 / 4 := by
    rw [hlast_q]
    have ht10 : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
    refine ⟨add_nonneg (mul_nonneg ht10 ht₁.1) (mul_nonneg ht.1 ht₂.1), ?_⟩
    nlinarith [ht.1, ht10, ht₁.2, ht₂.2]
  have hlast_diff : |lastCoord hd0 p - lastCoord hd0 q| < h / 2 :=
    (abs_lastCoord_sub_le hd0 p q).trans_lt hpq
  have hlast_mem : lastCoord hd0 p ∈ Set.Ioo (-1 / 2 : ℝ) (1 / 2) := by
    rw [abs_lt] at hlast_diff
    refine ⟨by linarith, by linarith⟩
  exact ⟨hdist_proj, hlast_mem⟩

private lemma exists_tube_coloring {d T : ℕ} (hT : 1 ≤ T)
    (σ : EuclideanSpace ℝ (Fin (d - 1)) → EuclideanSpace ℝ (Fin (d - 1)))
    (hσ_dist : ∀ u ∈ euclideanIntLattice (d - 1), dist (σ u) u ≤ T) :
    ∃ col : EuclideanSpace ℝ (Fin (d - 1)) → ℝ,
      (∀ u, 1 ≤ col u ∧ col u ≤ ((2 ^ (3 * (d - 1)) * T ^ (d - 1) : ℕ) : ℝ)) ∧
      (∀ u ∈ euclideanIntLattice (d - 1), ∀ w ∈ euclideanIntLattice (d - 1), u ≠ w →
        ¬ Disjoint (Metric.thickening (1 : ℝ) (segment ℝ u (σ u)))
          (Metric.thickening (1 : ℝ) (segment ℝ w (σ w))) →
        1 ≤ |col u - col w|) := by
  let Kcol : ℕ := 2 ^ (3 * (d - 1)) * T ^ (d - 1)
  let intVec : (Fin (d - 1) → ℤ) → EuclideanSpace ℝ (Fin (d - 1)) :=
    fun z ↦ WithLp.toLp 2 (fun i ↦ (z i : ℝ))
  let G : SimpleGraph (Fin (d - 1) → ℤ) :=
    { Adj := fun z w ↦ z ≠ w ∧
        ¬ Disjoint (Metric.thickening (1 : ℝ) (segment ℝ (intVec z) (σ (intVec z))))
          (Metric.thickening (1 : ℝ) (segment ℝ (intVec w) (σ (intVec w))))
      symm := ⟨fun _ _ ⟨hne, hnd⟩ ↦ ⟨hne.symm, fun h ↦ hnd h.symm⟩⟩
      loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩ }
  have hcol : G.Colorable Kcol := by
    refine G.colorable_of_finite_degree_lt fun z ↦ ?_
    let R : ℤ := 4 * (T : ℤ) - 1
    let box : Finset (Fin (d - 1) → ℤ) :=
      Fintype.piFinset fun i : Fin (d - 1) ↦ Finset.Icc (z i - R) (z i + R)
    refine ⟨box.erase z, ?_, fun w hzw ↦ ?_⟩
    · have hz_mem : z ∈ box := by
        rw [Fintype.mem_piFinset]
        intro i
        rw [Finset.mem_Icc]
        omega
      have hcard_lt : (box.erase z).card < box.card := Finset.card_erase_lt_of_mem hz_mem
      have hinterval_card : ∀ i : Fin (d - 1),
          (Finset.Icc (z i - R) (z i + R)).card = 8 * T - 1 := fun i ↦ by
        rw [Int.card_Icc]
        have hdiff : z i + R + 1 - (z i - R) = ((8 * T - 1 : ℕ) : ℤ) := by
          have hT1 : (1 : ℤ) ≤ T := Int.ofNat_le.mpr hT
          dsimp [R]
          omega
        rw [hdiff, Int.toNat_natCast]
      have hbox_card : box.card = (8 * T - 1) ^ (d - 1) := by
        rw [Fintype.card_piFinset]
        simp only [hinterval_card, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      have hbox_le : box.card ≤ Kcol := by
        rw [hbox_card]
        calc (8 * T - 1) ^ (d - 1) ≤ (8 * T) ^ (d - 1) :=
            Nat.pow_le_pow_left (Nat.sub_le _ 1) (d - 1)
          _ = 8 ^ (d - 1) * T ^ (d - 1) := mul_pow 8 T (d - 1)
          _ = (2 ^ 3) ^ (d - 1) * T ^ (d - 1) := by norm_num
          _ = Kcol := by rw [← pow_mul]
      exact hcard_lt.trans_le hbox_le
    · rw [Finset.mem_erase]
      refine ⟨hzw.1.symm, ?_⟩
      rw [Fintype.mem_piFinset]
      obtain ⟨p, hp1, hp2⟩ := Set.not_disjoint_iff.mp hzw.2
      rw [mem_thickening_segment_iff] at hp1 hp2
      obtain ⟨t₁, ht₁, hpq₁⟩ := hp1
      obtain ⟨t₂, ht₂, hpq₂⟩ := hp2
      set u : EuclideanSpace ℝ (Fin (d - 1)) := intVec z
      set v : EuclideanSpace ℝ (Fin (d - 1)) := intVec w
      set q₁ : EuclideanSpace ℝ (Fin (d - 1)) := (1 - t₁) • u + t₁ • σ u
      set q₂ : EuclideanSpace ℝ (Fin (d - 1)) := (1 - t₂) • v + t₂ • σ v
      have hq₁_sub : q₁ - u = t₁ • (σ u - u) := by
        dsimp [q₁]
        rw [sub_smul, one_smul, smul_sub]
        abel
      have hq₂_sub : q₂ - v = t₂ • (σ v - v) := by
        dsimp [q₂]
        rw [sub_smul, one_smul, smul_sub]
        abel
      have hdist_uq₁ : dist u q₁ ≤ T := by
        rw [dist_comm, dist_eq_norm, hq₁_sub, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht₁.1,
          ← dist_eq_norm]
        calc t₁ * dist (σ u) u ≤ 1 * T :=
            mul_le_mul ht₁.2 (hσ_dist u (fun i ↦ ⟨z i, rfl⟩)) dist_nonneg zero_le_one
          _ = T := one_mul _
      have hdist_vq₂ : dist v q₂ ≤ T := by
        rw [dist_comm, dist_eq_norm, hq₂_sub, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht₂.1,
          ← dist_eq_norm]
        calc t₂ * dist (σ v) v ≤ 1 * T :=
            mul_le_mul ht₂.2 (hσ_dist v (fun i ↦ ⟨w i, rfl⟩)) dist_nonneg zero_le_one
          _ = T := one_mul _
      have hdist_uv : dist u v < 4 * (T : ℝ) := by
        have hT1 : (1 : ℝ) ≤ T := by exact_mod_cast hT
        have htri1 : dist u v ≤ dist u q₁ + dist q₁ p + dist p q₂ + dist q₂ v := by
          linarith [dist_triangle u q₁ v, dist_triangle q₁ p v, dist_triangle p q₂ v]
        rw [dist_comm q₁ p, dist_comm q₂ v] at htri1
        linarith [hpq₁, hpq₂, hdist_uq₁, hdist_vq₂]
      intro i
      rw [Finset.mem_Icc]
      have hcoord_real : |((z i - w i : ℤ) : ℝ)| < ((4 * (T : ℤ) : ℤ) : ℝ) := by
        have hle : |(u - v) i| ≤ dist u v := by
          rw [dist_eq_norm, ← Real.norm_eq_abs]
          exact PiLp.norm_apply_le (u - v) i
        have heq : (u - v) i = ((z i - w i : ℤ) : ℝ) := by
          simp [u, v, intVec]
        rw [← heq]
        exact_mod_cast hle.trans_lt hdist_uv
      have hcoord_int : |z i - w i| < 4 * (T : ℤ) := by exact_mod_cast hcoord_real
      rw [abs_lt] at hcoord_int
      dsimp [R]
      omega
  obtain ⟨C⟩ := hcol
  let zOf : EuclideanSpace ℝ (Fin (d - 1)) → (Fin (d - 1) → ℤ) := fun u i ↦ ⌊u i⌋
  have hzOf_intVec : ∀ u ∈ euclideanIntLattice (d - 1), intVec (zOf u) = u := by
    intro u hu
    ext i
    rcases (mem_euclideanIntLattice_iff.mp hu) i with ⟨k, hk⟩
    simp [zOf, hk, intVec, Int.floor_intCast]
  refine ⟨fun u ↦ ((C (zOf u)).1 : ℝ) + 1, fun u ↦ ?_, fun u hu w hw huw hnd ↦ ?_⟩
  · have hlt : (C (zOf u)).1 < Kcol := (C (zOf u)).2
    have hsucc : (C (zOf u)).1 + 1 ≤ Kcol := Nat.succ_le_of_lt hlt
    have hcast : (((C (zOf u)).1 + 1 : ℕ) : ℝ) ≤ (Kcol : ℝ) := by exact_mod_cast hsucc
    refine ⟨by linarith [Nat.cast_nonneg (α := ℝ) (C (zOf u)).1], ?_⟩
    push_cast at hcast
    exact hcast
  · have hadj : G.Adj (zOf u) (zOf w) := by
      refine ⟨fun h ↦ huw ?_, ?_⟩
      · rw [← hzOf_intVec u hu, ← hzOf_intVec w hw, h]
      · rwa [hzOf_intVec u hu, hzOf_intVec w hw]
    have hne : (C (zOf u)).1 ≠ (C (zOf w)).1 := fun h ↦ C.valid hadj (Fin.ext h)
    have hdiff : ((C (zOf u)).1 : ℝ) + 1 - (((C (zOf w)).1 : ℝ) + 1) =
        ((C (zOf u)).1 : ℝ) - ((C (zOf w)).1 : ℝ) := by ring
    rw [hdiff]
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · have h1 : ((C (zOf u)).1 : ℝ) + 1 ≤ ((C (zOf w)).1 : ℝ) := by exact_mod_cast hlt
      rw [abs_sub_comm, abs_of_nonneg (by linarith)]
      linarith
    · have h1 : ((C (zOf w)).1 : ℝ) + 1 ≤ ((C (zOf u)).1 : ℝ) := by exact_mod_cast hgt
      rw [abs_of_nonneg (by linarith)]
      linarith

end Helpers

section BaseCase

private lemma specific_applied_permute_base {d T : ℕ} (hd : 2 ≤ d) (hT : 1 ≤ T)
    (σ : EuclideanSpace ℝ (Fin (d - 1)) → EuclideanSpace ℝ (Fin (d - 1)))
    (hσ_bij : Set.BijOn σ (euclideanIntLattice (d - 1)) (euclideanIntLattice (d - 1)))
    (hσ_dist : ∀ u ∈ euclideanIntLattice (d - 1), dist (σ u) u ≤ T) :
    ∃ Υ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d),
      BiLipschitzWith (Real.toNNReal (2 ^ (6 * d + 10) * (T : ℝ) ^ (2 * d)))
        (Real.toNNReal (2 ^ (6 * d + 10) * (T : ℝ) ^ (2 * d))) Υ ∧
      Function.Bijective Υ ∧
      (∀ x, lastCoord (by omega : 0 < d) x ∉ Set.Ioo (-1 / 2 : ℝ) (1 / 2) → Υ x = x) ∧
      (∀ u ∈ euclideanIntLattice (d - 1),
        Υ (pairLast (by omega : 0 < d) u 0) = pairLast (by omega : 0 < d) (σ u) 0) := by
  have hd0 : 0 < d := by omega
  obtain ⟨col, hcol_bounds, hcol_adj⟩ := exists_tube_coloring hT σ hσ_dist
  let denom : ℝ := 2 ^ (3 * d - 1) * (T : ℝ) ^ (d - 1)
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hdenom_pos : 0 < denom := by positivity
  have hdenom_eq : denom = 4 * ((2 ^ (3 * (d - 1)) * T ^ (d - 1) : ℕ) : ℝ) := by
    have hexp : 3 * d - 1 = 3 * (d - 1) + 2 := by omega
    dsimp [denom]
    rw [hexp, pow_add]
    push_cast
    ring
  let ht : EuclideanSpace ℝ (Fin (d - 1)) → ℝ := fun u ↦ col u / denom
  have hht_pos : ∀ u, 0 < ht u := fun u ↦ div_pos (by linarith [(hcol_bounds u).1]) hdenom_pos
  have hht_le : ∀ u, ht u ≤ 1 / 4 := fun u ↦ by
    dsimp [ht]
    rw [hdenom_eq, div_le_iff₀ (by linarith [hdenom_eq ▸ hdenom_pos])]
    have hcu := (hcol_bounds u).2
    linarith
  let r2 : ℝ := 1 / (2 ^ (3 * d) * (T : ℝ) ^ (d - 1))
  have hr2_pos : 0 < r2 := by positivity
  have hr2_twice : 2 * r2 = 1 / denom := by
    have hexp : 3 * d = (3 * d - 1) + 1 := by omega
    have hpow : (2 : ℝ) ^ (3 * d) = 2 * (2 : ℝ) ^ (3 * d - 1) := by
      conv_lhs => rw [hexp, pow_add, pow_one]
      ring
    dsimp [r2, denom]
    rw [hpow]
    field_simp
  have hr2_le_ht : ∀ u, 2 * r2 ≤ ht u := fun u ↦ by
    rw [hr2_twice]
    exact div_le_div_of_nonneg_right (hcol_bounds u).1 hdenom_pos.le
  have hr2_le : r2 ≤ 1 / 64 := by
    dsimp [r2]
    refine one_div_le_one_div_of_le (by norm_num) ?_
    have h2 : (64 : ℝ) ≤ (2 : ℝ) ^ (3 * d) := by
      have h6 : 6 ≤ 3 * d := by omega
      calc (64 : ℝ) = (2 : ℝ) ^ 6 := by norm_num
        _ ≤ (2 : ℝ) ^ (3 * d) := pow_le_pow_right₀ (by norm_num) h6
    have hTpow : (1 : ℝ) ≤ (T : ℝ) ^ (d - 1) := one_le_pow₀ (by exact_mod_cast hT)
    nlinarith
  -- Step 1: lift `euclideanIntLattice (d - 1) × {0}` to height `ht u`.
  let X₁ : Set (EuclideanSpace ℝ (Fin d)) :=
    (fun u ↦ pairLast hd0 u 0) '' euclideanIntLattice (d - 1)
  let y₁ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun x ↦ pairLast hd0 (horizProj x) (ht (horizProj x))
  let r₁ : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ ht (horizProj x) / 2
  obtain ⟨Γ₁, hΓ₁_bi, hΓ₁_bij, hΓ₁_swap, hΓ₁_out⟩ :=
    simultaneous_switching_of_le hd X₁ y₁ r₁
      (fun x _ ↦ half_pos (hht_pos (horizProj x)))
      (by
        rintro _ ⟨u, hu, rfl⟩ _ ⟨w, hw, rfl⟩ hne
        have huw : u ≠ w := fun h ↦ hne (by rw [h])
        have hsep : 1 ≤ dist u w := isSeparatedBy_one_intLattice (d - 1) hu hw huw
        rw [Set.disjoint_left]
        intro p hpu hpw
        simp only [y₁, r₁, horizProj_pairLast] at hpu hpw
        have hpu' := (mem_thickening_vertical_tube hd0 ⟨le_rfl, by norm_num⟩
          ⟨(hht_pos u).le, hht_le u⟩ (hht_pos u) (hht_le u) hpu).1
        have hpw' := (mem_thickening_vertical_tube hd0 ⟨le_rfl, by norm_num⟩
          ⟨(hht_pos w).le, hht_le w⟩ (hht_pos w) (hht_le w) hpw).1
        linarith [dist_triangle u (horizProj p) w, dist_comm u (horizProj p)])
      (by
        rintro _ ⟨u, _, rfl⟩ _
        simp only [y₁, r₁, horizProj_pairLast]
        rw [dist_pairLast_same_horiz, sub_zero, abs_of_pos (hht_pos u)]
        have hpos : 0 < ht u := hht_pos u
        field_simp
        rfl)
      (by norm_num : (1 : ℝ) ≤ 16)
      (by
        rintro _ ⟨u, _, rfl⟩ _
        simp only [y₁, r₁, horizProj_pairLast]
        rw [dist_pairLast_same_horiz, sub_zero, abs_of_pos (hht_pos u)]
        have hpos : 0 < ht u := hht_pos u
        field_simp
        norm_num)
  have hΓ₁_fix : ∀ p, lastCoord hd0 p ∉ Set.Ioo (-1 / 2 : ℝ) (1 / 2) → Γ₁ p = p := by
    intro p hp
    refine hΓ₁_out p ?_
    simp only [Set.mem_iUnion, not_exists]
    rintro _ ⟨u, _, rfl⟩ _ hmem
    simp only [y₁, r₁, horizProj_pairLast] at hmem
    exact hp (mem_thickening_vertical_tube hd0 ⟨le_rfl, by norm_num⟩
      ⟨(hht_pos u).le, hht_le u⟩ (hht_pos u) (hht_le u) hmem).2
  -- Step 2: permute horizontally at height `ht u`.
  let X₂ : Set (EuclideanSpace ℝ (Fin d)) :=
    (fun u ↦ pairLast hd0 u (ht u)) '' euclideanIntLattice (d - 1)
  let y₂ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun x ↦ pairLast hd0 (σ (horizProj x)) (lastCoord hd0 x)
  let r₂ : EuclideanSpace ℝ (Fin d) → ℝ := fun _ ↦ r2
  let M₂ : ℝ := 2 ^ (6 * d + 2) * (T : ℝ) ^ (2 * d)
  have hM₂ : 1 ≤ M₂ := by
    have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ (6 * d + 2) := one_le_pow₀ (by norm_num)
    have hTpow : (1 : ℝ) ≤ (T : ℝ) ^ (2 * d) := one_le_pow₀ (by exact_mod_cast hT)
    exact one_le_mul_of_one_le_of_one_le h2 hTpow
  obtain ⟨Γ₂, hΓ₂_bi, hΓ₂_bij, hΓ₂_swap, hΓ₂_out⟩ :=
    simultaneous_switching_of_le hd X₂ y₂ r₂
      (fun _ _ ↦ hr2_pos)
      (by
        rintro _ ⟨u, hu, rfl⟩ _ ⟨w, hw, rfl⟩ hne
        have huw : u ≠ w := fun h ↦ hne (by rw [h])
        rw [Set.disjoint_left]
        intro p hpu hpw
        simp only [y₂, r₂, horizProj_pairLast, lastCoord_pairLast,
          mem_thickening_segment_iff] at hpu hpw
        obtain ⟨t₁, ht₁, hpq₁⟩ := hpu
        obtain ⟨t₂, ht₂, hpq₂⟩ := hpw
        set q₁ := (1 - t₁) • pairLast hd0 u (ht u) + t₁ • pairLast hd0 (σ u) (ht u)
        set q₂ := (1 - t₂) • pairLast hd0 w (ht w) + t₂ • pairLast hd0 (σ w) (ht w)
        by_cases hdisj :
            Disjoint (Metric.thickening (1 : ℝ) (segment ℝ u (σ u)))
              (Metric.thickening (1 : ℝ) (segment ℝ w (σ w)))
        · have hproj_q₁ : horizProj q₁ = (1 - t₁) • u + t₁ • σ u := by
            dsimp [q₁]
            rw [horizProj_convex_comb, horizProj_pairLast, horizProj_pairLast]
          have hproj_q₂ : horizProj q₂ = (1 - t₂) • w + t₂ • σ w := by
            dsimp [q₂]
            rw [horizProj_convex_comb, horizProj_pairLast, horizProj_pairLast]
          have hpu' : horizProj p ∈ Metric.thickening (1 : ℝ) (segment ℝ u (σ u)) := by
            rw [mem_thickening_segment_iff]
            refine ⟨t₁, ht₁, ?_⟩
            rw [← hproj_q₁]
            exact (dist_horizProj_le p q₁).trans_lt (hpq₁.trans_le (by linarith))
          have hpw' : horizProj p ∈ Metric.thickening (1 : ℝ) (segment ℝ w (σ w)) := by
            rw [mem_thickening_segment_iff]
            refine ⟨t₂, ht₂, ?_⟩
            rw [← hproj_q₂]
            exact (dist_horizProj_le p q₂).trans_lt (hpq₂.trans_le (by linarith))
          exact Set.disjoint_left.mp hdisj hpu' hpw'
        · have hadj : 1 ≤ |col u - col w| := hcol_adj u hu w hw huw hdisj
          have hht_diff : 2 * r2 ≤ |ht u - ht w| := by
            rw [hr2_twice]
            have hsub : ht u - ht w = (col u - col w) / denom := by
              dsimp [ht]; ring
            rw [hsub, abs_div, abs_of_pos hdenom_pos]
            exact div_le_div_of_nonneg_right hadj hdenom_pos.le
          have hlast_q₁ : lastCoord hd0 q₁ = ht u := by
            dsimp [q₁]
            rw [lastCoord_convex_comb, lastCoord_pairLast, lastCoord_pairLast]
            ring
          have hlast_q₂ : lastCoord hd0 q₂ = ht w := by
            dsimp [q₂]
            rw [lastCoord_convex_comb, lastCoord_pairLast, lastCoord_pairLast]
            ring
          have h1 : |lastCoord hd0 p - ht u| < r2 :=
            hlast_q₁ ▸ (abs_lastCoord_sub_le hd0 p q₁).trans_lt hpq₁
          have h2 : |lastCoord hd0 p - ht w| < r2 :=
            hlast_q₂ ▸ (abs_lastCoord_sub_le hd0 p q₂).trans_lt hpq₂
          have htri : |ht u - ht w| ≤ |ht u - lastCoord hd0 p| + |lastCoord hd0 p - ht w| :=
            abs_sub_le _ _ _
          rw [abs_sub_comm (ht u) (lastCoord hd0 p)] at htri
          linarith)
      (by
        rintro _ ⟨u, hu, rfl⟩ hne
        simp only [y₂, r₂, horizProj_pairLast, lastCoord_pairLast] at hne ⊢
        have hσu_ne : σ u ≠ u := fun h ↦ hne (by rw [h])
        have hsep : 1 ≤ dist (σ u) u :=
          isSeparatedBy_one_intLattice (d - 1) (hσ_bij.mapsTo hu) hu hσu_ne
        rw [dist_pairLast_same_last]
        calc r2 / dist (σ u) u ≤ r2 / 1 := div_le_div_of_nonneg_left hr2_pos.le zero_lt_one hsep
          _ ≤ 1 / 2 := by linarith)
      hM₂
      (by
        rintro _ ⟨u, hu, rfl⟩ _
        simp only [y₂, r₂, horizProj_pairLast, lastCoord_pairLast]
        rw [dist_pairLast_same_last]
        have hdist_le : dist (σ u) u ≤ T := hσ_dist u hu
        have hpow : 4 * (T : ℝ) ^ 2 / r2 ^ 2 = M₂ := by
          have hexp6 : 6 * d + 2 = 2 + 2 * (3 * d) := by omega
          have hexp2 : 2 * d = 2 + 2 * (d - 1) := by omega
          dsimp [r2, M₂]
          rw [one_div, inv_pow, div_inv_eq_mul, mul_pow, ← pow_mul, ← pow_mul, hexp6, hexp2,
            pow_add, pow_add]
          norm_num
          ring
        calc 4 * dist (σ u) u ^ 2 / r2 ^ 2
            ≤ 4 * (T : ℝ) ^ 2 / r2 ^ 2 := by
              gcongr
          _ = M₂ := hpow)
  have hΓ₂_fix : ∀ p, lastCoord hd0 p ∉ Set.Ioo (-1 / 2 : ℝ) (1 / 2) → Γ₂ p = p := by
    intro p hp
    refine hΓ₂_out p ?_
    simp only [Set.mem_iUnion, not_exists]
    rintro _ ⟨u, _, rfl⟩ _ hmem
    simp only [y₂, r₂, horizProj_pairLast, lastCoord_pairLast, mem_thickening_segment_iff] at hmem
    obtain ⟨t, _, hpq⟩ := hmem
    set q := (1 - t) • pairLast hd0 u (ht u) + t • pairLast hd0 (σ u) (ht u)
    have hlast_q : lastCoord hd0 q = ht u := by
      dsimp [q]
      rw [lastCoord_convex_comb, lastCoord_pairLast, lastCoord_pairLast]
      ring
    have hdiff : |lastCoord hd0 p - ht u| < r2 :=
      hlast_q ▸ (abs_lastCoord_sub_le hd0 p q).trans_lt hpq
    rw [abs_lt] at hdiff
    exact hp ⟨by linarith [hr2_le_ht u], by linarith [hht_le u]⟩
  -- Step 3: project back down to height `0`.
  let X₃ : Set (EuclideanSpace ℝ (Fin d)) :=
    (fun u ↦ pairLast hd0 (σ u) (ht u)) '' euclideanIntLattice (d - 1)
  let y₃ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun x ↦ pairLast hd0 (horizProj x) 0
  let r₃ : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ lastCoord hd0 x / 2
  obtain ⟨Γ₃, hΓ₃_bi, hΓ₃_bij, hΓ₃_swap, hΓ₃_out⟩ :=
    simultaneous_switching_of_le hd X₃ y₃ r₃
      (by rintro _ ⟨u, _, rfl⟩; simp only [r₃, lastCoord_pairLast]; exact half_pos (hht_pos u))
      (by
        rintro _ ⟨u, hu, rfl⟩ _ ⟨w, hw, rfl⟩ hne
        have huw : u ≠ w := fun h ↦ hne (by rw [h])
        have hσne : σ u ≠ σ w := fun h ↦ huw (hσ_bij.injOn hu hw h)
        have hsep : 1 ≤ dist (σ u) (σ w) :=
          isSeparatedBy_one_intLattice (d - 1) (hσ_bij.mapsTo hu) (hσ_bij.mapsTo hw) hσne
        rw [Set.disjoint_left]
        intro p hpu hpw
        simp only [y₃, r₃, horizProj_pairLast, lastCoord_pairLast] at hpu hpw
        have hpu' := (mem_thickening_vertical_tube hd0 ⟨(hht_pos u).le, hht_le u⟩
          ⟨le_rfl, by norm_num⟩ (hht_pos u) (hht_le u) hpu).1
        have hpw' := (mem_thickening_vertical_tube hd0 ⟨(hht_pos w).le, hht_le w⟩
          ⟨le_rfl, by norm_num⟩ (hht_pos w) (hht_le w) hpw).1
        linarith [dist_triangle (σ u) (horizProj p) (σ w), dist_comm (σ u) (horizProj p)])
      (by
        rintro _ ⟨u, _, rfl⟩ _
        simp only [y₃, r₃, horizProj_pairLast, lastCoord_pairLast]
        rw [dist_pairLast_same_horiz, zero_sub, abs_neg, abs_of_pos (hht_pos u)]
        have hpos : 0 < ht u := hht_pos u
        field_simp
        rfl)
      (by norm_num : (1 : ℝ) ≤ 16)
      (by
        rintro _ ⟨u, _, rfl⟩ _
        simp only [y₃, r₃, horizProj_pairLast, lastCoord_pairLast]
        rw [dist_pairLast_same_horiz, zero_sub, abs_neg, abs_of_pos (hht_pos u)]
        have hpos : 0 < ht u := hht_pos u
        field_simp
        norm_num)
  have hΓ₃_fix : ∀ p, lastCoord hd0 p ∉ Set.Ioo (-1 / 2 : ℝ) (1 / 2) → Γ₃ p = p := by
    intro p hp
    refine hΓ₃_out p ?_
    simp only [Set.mem_iUnion, not_exists]
    rintro _ ⟨u, _, rfl⟩ _ hmem
    simp only [y₃, r₃, horizProj_pairLast, lastCoord_pairLast] at hmem
    exact hp (mem_thickening_vertical_tube hd0 ⟨(hht_pos u).le, hht_le u⟩
      ⟨le_rfl, by norm_num⟩ (hht_pos u) (hht_le u) hmem).2
  -- Compose `Υ := Γ₃ ∘ Γ₂ ∘ Γ₁`.
  refine ⟨Γ₃ ∘ Γ₂ ∘ Γ₁, ?_, hΓ₃_bij.comp (hΓ₂_bij.comp hΓ₁_bij), ?_, ?_⟩
  · have hcomp := hΓ₃_bi.comp (hΓ₂_bi.comp hΓ₁_bi)
    have hconst1 : Real.toNNReal 16 * (Real.toNNReal M₂ * Real.toNNReal 16) =
        Real.toNNReal (2 ^ (6 * d + 10) * (T : ℝ) ^ (2 * d)) := by
      rw [← Real.toNNReal_mul (by linarith [hM₂]), ← Real.toNNReal_mul (by norm_num)]
      congr 1
      dsimp [M₂]
      rw [show 6 * d + 10 = 6 * d + 2 + 8 by omega, pow_add]
      norm_num
      ring
    have hconst2 : Real.toNNReal 16 * (Real.toNNReal M₂ * Real.toNNReal 16) =
        Real.toNNReal 16 * Real.toNNReal M₂ * Real.toNNReal 16 := by ring
    rwa [hconst2.symm, hconst1] at hcomp
  · intro x hx
    simp only [Function.comp_apply]
    rw [hΓ₁_fix x hx, hΓ₂_fix x hx, hΓ₃_fix x hx]
  · intro u hu
    simp only [Function.comp_apply]
    have h1 : Γ₁ (pairLast hd0 u 0) = pairLast hd0 u (ht u) := by
      have hx := (hΓ₁_swap (pairLast hd0 u 0) ⟨u, hu, rfl⟩).1
      simpa only [y₁, horizProj_pairLast] using hx
    have h2 : Γ₂ (pairLast hd0 u (ht u)) = pairLast hd0 (σ u) (ht u) := by
      have hx := (hΓ₂_swap (pairLast hd0 u (ht u)) ⟨u, hu, rfl⟩).1
      simpa only [y₂, horizProj_pairLast, lastCoord_pairLast] using hx
    have h3 : Γ₃ (pairLast hd0 (σ u) (ht u)) = pairLast hd0 (σ u) 0 := by
      have hx := (hΓ₃_swap (pairLast hd0 (σ u) (ht u)) ⟨u, hu, rfl⟩).1
      simpa only [y₃, horizProj_pairLast] using hx
    rw [h1, h2, h3]

end BaseCase

section Permute

/-- Realizes any bounded-displacement permutation `σ` of `scaledIntLattice (d - 1) N`
(`dist (σ u) u ≤ T`) on the slice `ℝ^{d-1} × {m}` via a bijective, globally
`(2 ^ (6 * d + 10) * N ^ (2 * d + 1) * T ^ (2 * d))`-bi-Lipschitz self-map `Υ` of `ℝ^d`
that fixes `ℝ^{d-1} × (ℝ \ (m - 1/2, m + 1/2))` and preserves `ℝ^{d-1} × [m - 1/2, m + 1/2]`. -/
theorem specific_applied_permute {d T N : ℕ} (hd : 2 ≤ d) (hT : 1 ≤ T) (hN : 1 ≤ N) (m : ℝ)
    (σ : EuclideanSpace ℝ (Fin (d - 1)) → EuclideanSpace ℝ (Fin (d - 1)))
    (hσ_bij : Set.BijOn σ (scaledIntLattice (d - 1) N) (scaledIntLattice (d - 1) N))
    (hσ_dist : ∀ u ∈ scaledIntLattice (d - 1) N, dist (σ u) u ≤ T) :
    ∃ Υ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d),
      BiLipschitzWith
        (Real.toNNReal (2 ^ (6 * d + 10) * (N : ℝ) ^ (2 * d + 1) * (T : ℝ) ^ (2 * d)))
        (Real.toNNReal (2 ^ (6 * d + 10) * (N : ℝ) ^ (2 * d + 1) * (T : ℝ) ^ (2 * d))) Υ ∧
      Function.Bijective Υ ∧
      (∀ x, lastCoord (by omega : 0 < d) x ∉ Set.Ioo (m - 1 / 2) (m + 1 / 2) → Υ x = x) ∧
      Υ '' horizSlice (by omega : 0 < d) (Set.Icc (m - 1 / 2) (m + 1 / 2)) =
        horizSlice (by omega : 0 < d) (Set.Icc (m - 1 / 2) (m + 1 / 2)) ∧
      (∀ u ∈ scaledIntLattice (d - 1) N,
        Υ (pairLast (by omega : 0 < d) u m) = pairLast (by omega : 0 < d) (σ u) m) := by
  have hd0 : 0 < d := by omega
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hN_ne : (N : ℝ) ≠ 0 := hN_pos.ne'
  have hN_ge : (1 : ℝ) ≤ N := by exact_mod_cast hN
  let σtilde : EuclideanSpace ℝ (Fin (d - 1)) → EuclideanSpace ℝ (Fin (d - 1)) :=
    fun u ↦ (N : ℝ) • σ ((N : ℝ)⁻¹ • u)
  have hsmul_mem : ∀ u ∈ euclideanIntLattice (d - 1), (N : ℝ)⁻¹ • u ∈ scaledIntLattice (d - 1) N :=
    fun u hu ↦ ⟨u, hu, rfl⟩
  have hinv_smul_mem :
      ∀ v ∈ scaledIntLattice (d - 1) N, (N : ℝ) • v ∈ euclideanIntLattice (d - 1) := by
    rintro _ ⟨w, hw, rfl⟩
    rwa [smul_smul, mul_inv_cancel₀ hN_ne, one_smul]
  have hσtilde_bij :
      Set.BijOn σtilde (euclideanIntLattice (d - 1)) (euclideanIntLattice (d - 1)) := by
    refine ⟨fun u hu ↦ hinv_smul_mem _ (hσ_bij.mapsTo (hsmul_mem u hu)), ?_, ?_⟩
    · intro u₁ hu₁ u₂ hu₂ heq
      have h1 : σ ((N : ℝ)⁻¹ • u₁) = σ ((N : ℝ)⁻¹ • u₂) :=
        smul_right_injective _ hN_ne heq
      exact smul_right_injective _ (inv_ne_zero hN_ne)
        (hσ_bij.injOn (hsmul_mem u₁ hu₁) (hsmul_mem u₂ hu₂) h1)
    · intro w hw
      obtain ⟨v, hv_mem, hv_eq⟩ := hσ_bij.surjOn (hsmul_mem w hw)
      refine ⟨(N : ℝ) • v, hinv_smul_mem v hv_mem, ?_⟩
      dsimp [σtilde]
      rw [smul_smul, inv_mul_cancel₀ hN_ne, one_smul, hv_eq, smul_smul, mul_inv_cancel₀ hN_ne,
        one_smul]
  have hσtilde_dist : ∀ u ∈ euclideanIntLattice (d - 1), dist (σtilde u) u ≤ ((N * T : ℕ) : ℝ) := by
    intro u hu
    dsimp [σtilde]
    have hu_eq : (N : ℝ) • ((N : ℝ)⁻¹ • u) = u := by
      rw [smul_smul, mul_inv_cancel₀ hN_ne, one_smul]
    conv_lhs => rhs; rw [← hu_eq]
    rw [dist_smul₀, Real.norm_eq_abs, abs_of_pos hN_pos, Nat.cast_mul]
    exact mul_le_mul_of_nonneg_left (hσ_dist _ (hsmul_mem u hu)) hN_pos.le
  obtain ⟨Υ₀, hΥ₀_bi, hΥ₀_bij, hΥ₀_fix, hΥ₀_lat⟩ :=
    specific_applied_permute_base hd (Nat.mul_pos hN hT) σtilde hσtilde_bij hσtilde_dist
  let ρ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun x ↦ pairLast hd0 ((N : ℝ) • horizProj x) (lastCoord hd0 x - m)
  let ρinv : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun y ↦ pairLast hd0 ((N : ℝ)⁻¹ • horizProj y) (lastCoord hd0 y + m)
  have hρ_left : Function.LeftInverse ρinv ρ := fun x ↦ by
    dsimp [ρ, ρinv]
    rw [horizProj_pairLast, lastCoord_pairLast, inv_smul_smul₀ hN_ne, sub_add_cancel,
      pairLast_horizProj_lastCoord]
  have hρ_right : Function.RightInverse ρinv ρ := fun y ↦ by
    dsimp [ρ, ρinv]
    rw [horizProj_pairLast, lastCoord_pairLast, smul_inv_smul₀ hN_ne, add_sub_cancel_right,
      pairLast_horizProj_lastCoord]
  let eρ : EuclideanSpace ℝ (Fin d) ≃ EuclideanSpace ℝ (Fin d) :=
    ⟨ρ, ρinv, hρ_left, hρ_right⟩
  have hρ_bi : BiLipschitzWith 1 (N : ℝ≥0) ρ := by
    rw [biLipschitzWith_iff_dist]
    intro x y
    have hsq : dist (ρ x) (ρ y) ^ 2 =
        (N : ℝ) ^ 2 * dist (horizProj x) (horizProj y) ^ 2 +
          (lastCoord hd0 x - lastCoord hd0 y) ^ 2 := by
      dsimp [ρ]
      rw [dist_pairLast_sq, dist_smul₀, Real.norm_eq_abs, abs_of_pos hN_pos, mul_pow]
      ring_nf
    have hxy := dist_sq_eq_horizProj_add_lastCoord hd0 x y
    have hN2 : (1 : ℝ) ≤ (N : ℝ) ^ 2 := one_le_pow₀ hN_ge
    have hlow : dist x y ^ 2 ≤ dist (ρ x) (ρ y) ^ 2 := by
      rw [hxy, hsq]
      nlinarith [sq_nonneg (dist (horizProj x) (horizProj y))]
    have hupp : dist (ρ x) (ρ y) ^ 2 ≤ ((N : ℝ) * dist x y) ^ 2 := by
      rw [mul_pow, hxy, hsq]
      nlinarith [sq_nonneg (lastCoord hd0 x - lastCoord hd0 y)]
    refine ⟨?_, ?_⟩
    · norm_num
      nlinarith [dist_nonneg (x := x) (y := y), dist_nonneg (x := ρ x) (y := ρ y)]
    · change dist (ρ x) (ρ y) ≤ (N : ℝ) * dist x y
      nlinarith [dist_nonneg (x := ρ x) (y := ρ y),
        mul_nonneg hN_pos.le (dist_nonneg (x := x) (y := y))]
  have hρinv_bi : BiLipschitzWith (N : ℝ≥0) 1 ρinv := eρ.biLipschitzWith_symm hρ_bi
  let Υ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := ρinv ∘ Υ₀ ∘ ρ
  have hΥ_bi : BiLipschitzWith
      (Real.toNNReal (2 ^ (6 * d + 10) * (N : ℝ) ^ (2 * d + 1) * (T : ℝ) ^ (2 * d)))
      (Real.toNNReal (2 ^ (6 * d + 10) * (N : ℝ) ^ (2 * d + 1) * (T : ℝ) ^ (2 * d))) Υ := by
    have hcomp := hρinv_bi.comp (hΥ₀_bi.comp hρ_bi)
    have hconst : 1 * Real.toNNReal (2 ^ (6 * d + 10) * ((N * T : ℕ) : ℝ) ^ (2 * d)) *
        (N : ℝ≥0) =
        Real.toNNReal (2 ^ (6 * d + 10) * (N : ℝ) ^ (2 * d + 1) * (T : ℝ) ^ (2 * d)) := by
      have hNnn : (N : ℝ≥0) = Real.toNNReal (N : ℝ) := by simp
      rw [one_mul, hNnn, ← Real.toNNReal_mul (by positivity)]
      congr 1
      push_cast
      rw [mul_pow, pow_succ]
      ring
    have hconst' : 1 * (Real.toNNReal (2 ^ (6 * d + 10) * ((N * T : ℕ) : ℝ) ^ (2 * d)) *
        (N : ℝ≥0)) =
        Real.toNNReal (2 ^ (6 * d + 10) * (N : ℝ) ^ (2 * d + 1) * (T : ℝ) ^ (2 * d)) := by
      rw [← mul_assoc, hconst]
    rwa [hconst, hconst'] at hcomp
  have hΥ_bij : Function.Bijective Υ :=
    eρ.symm.bijective.comp (hΥ₀_bij.comp eρ.bijective)
  have hΥ_fix : ∀ x, lastCoord hd0 x ∉ Set.Ioo (m - 1 / 2) (m + 1 / 2) → Υ x = x := by
    intro x hx
    have hρx_out : lastCoord hd0 (ρ x) ∉ Set.Ioo (-1 / 2 : ℝ) (1 / 2) := by
      dsimp [ρ]
      rw [lastCoord_pairLast]
      rintro ⟨h1, h2⟩
      exact hx ⟨by linarith, by linarith⟩
    dsimp [Υ]
    rw [hΥ₀_fix (ρ x) hρx_out]
    exact hρ_left x
  have hΥ_img : Υ '' horizSlice hd0 (Set.Icc (m - 1 / 2) (m + 1 / 2)) =
      horizSlice hd0 (Set.Icc (m - 1 / 2) (m + 1 / 2)) :=
    image_eq_of_bijective_eqOn_compl hΥ_bij fun x hx ↦
      hΥ_fix x fun hmem ↦ hx (Set.Ioo_subset_Icc_self hmem)
  refine ⟨Υ, hΥ_bi, hΥ_bij, hΥ_fix, hΥ_img, fun u hu ↦ ?_⟩
  have hNu : (N : ℝ) • u ∈ euclideanIntLattice (d - 1) := hinv_smul_mem u hu
  have hρ_pt : ρ (pairLast hd0 u m) = pairLast hd0 ((N : ℝ) • u) 0 := by
    dsimp [ρ]
    rw [horizProj_pairLast, lastCoord_pairLast, sub_self]
  have hσt_pt : σtilde ((N : ℝ) • u) = (N : ℝ) • σ u := by
    dsimp [σtilde]
    rw [smul_smul, inv_mul_cancel₀ hN_ne, one_smul]
  dsimp [Υ]
  rw [hρ_pt, hΥ₀_lat ((N : ℝ) • u) hNu, hσt_pt]
  dsimp [ρinv]
  rw [horizProj_pairLast, lastCoord_pairLast, inv_smul_smul₀ hN_ne, zero_add]

end Permute

end Papers.arxiv_2507_22007
