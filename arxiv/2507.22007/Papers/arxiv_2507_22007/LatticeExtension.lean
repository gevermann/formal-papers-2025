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

import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Finset.Pi
import Mathlib.Data.Int.Interval

/-!
# Extending Bi-Lipschitz Mappings from Nets in `ℤ^d` to All of `ℤ^d`

This module proves lattice-ball counting bounds for `euclideanIntLattice d` in
`EuclideanSpace ℝ (Fin d)` and uses them to extend any `L`-bi-Lipschitz mapping on a relatively
dense subset `X ⊆ ℤ^d` to a quantitatively controlled bi-Lipschitz mapping on the full integer
lattice `ℤ^d`.

The extension partitions `ℤ^d` into fibers over nearest witnesses `α y ∈ X` within distance `λ`,
maps each fiber injectively (sending `x ∈ X` to `0`) into a fine scaled lattice `N⁻¹ ℤ^d` inside
`closedBall (f x) (1 / (4 * L))` with `N = 12 * λ * √d * L`, and verifies both upper and lower
distortion bounds across distinct fibers (`dist q p < 4 * λ` vs `4 * λ ≤ dist q p`) and within a
single fiber.

## Main declarations

- `Papers.arxiv_2507_22007.finite_closedBall_inter_intLattice`: every closed Euclidean ball
  meets `euclideanIntLattice d` in a finite set.
- `Papers.arxiv_2507_22007.ncard_closedBall_zero_inter_intLattice_le`: upper bound
  `(2 * (t + 1)) ^ d` on `|closedBall 0 t ∩ euclideanIntLattice d|` for `0 ≤ t`.
- `Papers.arxiv_2507_22007.ncard_closedBall_inter_intLattice_eq`: translation invariance of
  lattice-point counts in closed balls centered at points of `euclideanIntLattice d`.
- `Papers.arxiv_2507_22007.le_ncard_closedBall_zero_inter_intLattice`: lower bound
  `(2 * (t / √d - 1)) ^ d` on `|closedBall 0 t ∩ euclideanIntLattice d|` for `√d ≤ t`.
- `Papers.arxiv_2507_22007.ext_to_lattice`: extension of an `L`-bi-Lipschitz map on a
  `λ`-net `X ⊆ euclideanIntLattice d` (`d ≥ 2`, `L ≥ 1`, `λ ≥ 1`) to a
  `(24 * λ² * L * √d, 4 * λ * L)`-bi-Lipschitz map on `euclideanIntLattice d`.

## Source correspondence

- `ddim_p.tex` (`arXiv:2507.22007`):
  - `\eqref{eq:ball_lattice}`: `ncard_closedBall_zero_inter_intLattice_le`,
    `le_ncard_closedBall_zero_inter_intLattice`.
  - `\label{lemma:ext_to_lattice}`: `ext_to_lattice`.

## Formalization Notes

None.
-/

public section

open CoarseSpace (euclideanIntLattice mem_euclideanIntLattice_iff)
open Metric Set
open scoped NNReal

namespace Papers.arxiv_2507_22007

section LatticeBallCounting

private def intVec {d : ℕ} (z : Fin d → ℤ) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun i ↦ (z i : ℝ))

private lemma intVec_injective (d : ℕ) : Function.Injective (@intVec d) := fun _ _ h ↦
  funext fun i ↦ Int.cast_injective (congrArg (fun x : EuclideanSpace ℝ (Fin d) ↦ x i) h)

private def intBox (d : ℕ) (m : ℤ) : Finset (Fin d → ℤ) :=
  Fintype.piFinset fun _ : Fin d ↦ Finset.Icc (-m) m

private lemma card_intBox (d : ℕ) {m : ℤ} (hm : 0 ≤ m) :
    ((intBox d m).card : ℝ) = (2 * (m : ℝ) + 1) ^ d := by
  have hcard : (Finset.Icc (-m) m).card = (2 * m + 1).toNat := by
    rw [Int.card_Icc]
    exact congrArg Int.toNat (by ring)
  have hcard_real : ((Finset.Icc (-m) m).card : ℝ) = 2 * (m : ℝ) + 1 := by
    rw [hcard]
    have hnonneg : 0 ≤ 2 * m + 1 := by omega
    exact_mod_cast Int.toNat_of_nonneg hnonneg
  rw [intBox, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    Nat.cast_pow, hcard_real]

private lemma closedBall_zero_inter_intLattice_subset_intBox (d : ℕ) (t : ℝ) :
    Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) t ∩ euclideanIntLattice d ⊆
      intVec '' (intBox d ⌊t⌋ : Set (Fin d → ℤ)) := by
  intro y hy
  rcases hy with ⟨hy_ball, hy_lat⟩
  rw [Metric.mem_closedBall, dist_zero_right] at hy_ball
  let z : Fin d → ℤ := fun i ↦ ⌊y i⌋
  have hz_eq : ∀ i : Fin d, (z i : ℝ) = y i := fun i ↦ by
    rcases (mem_euclideanIntLattice_iff.mp hy_lat) i with ⟨k, hk⟩
    simp [z, hk, Int.floor_intCast]
  refine ⟨z, ?_, by ext i; exact hz_eq i⟩
  rw [Finset.mem_coe, intBox, Fintype.mem_piFinset]
  intro i
  have hnorm : |y i| ≤ t := by
    calc |y i| = ‖y i‖ := (Real.norm_eq_abs (y i)).symm
      _ ≤ ‖y‖ := PiLp.norm_apply_le y i
      _ ≤ t := hy_ball
  rw [← hz_eq i, abs_le] at hnorm
  rw [Finset.mem_Icc]
  refine ⟨?_, Int.le_floor.mpr hnorm.2⟩
  have hneg : ((-z i : ℤ) : ℝ) ≤ t := by push_cast; linarith [hnorm.1]
  have hle := Int.le_floor.mpr hneg
  omega

/-- Every closed Euclidean ball intersects `euclideanIntLattice d` in a finite set. -/
theorem finite_closedBall_inter_intLattice (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    (Metric.closedBall x t ∩ euclideanIntLattice d).Finite := by
  let R : ℝ := max (t + ‖x‖) 0
  have hsub : Metric.closedBall x t ∩ euclideanIntLattice d ⊆
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R ∩ euclideanIntLattice d := by
    rintro y ⟨hy_ball, hy_lat⟩
    refine ⟨?_, hy_lat⟩
    rw [Metric.mem_closedBall] at hy_ball ⊢
    exact (dist_triangle y x 0).trans
      ((add_le_add hy_ball (by rw [dist_zero_right])).trans (le_max_left _ _))
  exact (((intBox d ⌊R⌋).finite_toSet.image intVec).subset
    (closedBall_zero_inter_intLattice_subset_intBox d R)).subset hsub

/-- Upper cardinality bound for `euclideanIntLattice d` in `Metric.closedBall 0 t` (`0 ≤ t`). -/
theorem ncard_closedBall_zero_inter_intLattice_le (d : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    ((Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) t ∩ euclideanIntLattice d).ncard : ℝ) ≤
      (2 * (t + 1)) ^ d := by
  have hsub := closedBall_zero_inter_intLattice_subset_intBox d t
  have himg_fin : (intVec '' (intBox d ⌊t⌋ : Set (Fin d → ℤ))).Finite :=
    (intBox d ⌊t⌋).finite_toSet.image intVec
  have hncard : (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) t ∩ euclideanIntLattice d).ncard ≤
      (intBox d ⌊t⌋).card := by
    calc (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) t ∩ euclideanIntLattice d).ncard
      _ ≤ (intVec '' (intBox d ⌊t⌋ : Set (Fin d → ℤ))).ncard :=
        Set.ncard_le_ncard hsub himg_fin
      _ ≤ (intBox d ⌊t⌋ : Set (Fin d → ℤ)).ncard :=
        Set.ncard_image_le (intBox d ⌊t⌋).finite_toSet
      _ = (intBox d ⌊t⌋).card := Set.ncard_coe_finset _
  have hle_box : (((intBox d ⌊t⌋).card : ℕ) : ℝ) ≤ (2 * (t + 1)) ^ d := by
    rw [card_intBox d (Int.floor_nonneg.mpr ht)]
    have hfl : (⌊t⌋ : ℝ) ≤ t := Int.floor_le t
    have hbase : 0 ≤ 2 * (⌊t⌋ : ℝ) + 1 := by
      have hcast : (0 : ℝ) ≤ (⌊t⌋ : ℝ) := by exact_mod_cast Int.floor_nonneg.mpr ht
      linarith
    exact pow_le_pow_left₀ hbase (by linarith) d
  exact (Nat.cast_le.mpr hncard).trans hle_box

/-- Translation invariance of `euclideanIntLattice d` counts inside closed balls centered at lattice
points. -/
theorem ncard_closedBall_inter_intLattice_eq {d : ℕ} {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ euclideanIntLattice d) (t : ℝ) :
    (Metric.closedBall x t ∩ euclideanIntLattice d).ncard =
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) t ∩ euclideanIntLattice d).ncard := by
  have himg : (fun y ↦ y - x) '' (Metric.closedBall x t ∩ euclideanIntLattice d) =
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) t ∩ euclideanIntLattice d := by
    ext z
    simp only [Set.mem_image, Set.mem_inter_iff, Metric.mem_closedBall, dist_zero_right]
    constructor
    · rintro ⟨y, ⟨hy_ball, hy_lat⟩, rfl⟩
      refine ⟨by simpa [dist_eq_norm] using hy_ball,
        mem_euclideanIntLattice_iff.mpr fun i ↦ ?_⟩
      rcases mem_euclideanIntLattice_iff.mp hy_lat i with ⟨m, hm⟩
      rcases mem_euclideanIntLattice_iff.mp hx i with ⟨n, hn⟩
      exact ⟨m - n, by simp [hm, hn]⟩
    · rintro ⟨hz_ball, hz_lat⟩
      refine ⟨z + x, ⟨by simpa [dist_eq_norm] using hz_ball,
        mem_euclideanIntLattice_iff.mpr fun i ↦ ?_⟩, add_sub_cancel_right z x⟩
      rcases mem_euclideanIntLattice_iff.mp hz_lat i with ⟨m, hm⟩
      rcases mem_euclideanIntLattice_iff.mp hx i with ⟨n, hn⟩
      exact ⟨m + n, by simp [hm, hn]⟩
  rw [← himg, Set.ncard_image_of_injective _ sub_left_injective]

/-- Lower cardinality bound for `euclideanIntLattice d` in `Metric.closedBall 0 t` (`√d ≤ t`). -/
theorem le_ncard_closedBall_zero_inter_intLattice (d : ℕ) {t : ℝ} (ht : Real.sqrt d ≤ t) :
    (2 * (t / Real.sqrt d - 1)) ^ d ≤
      ((Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) t ∩ euclideanIntLattice d).ncard : ℝ) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · let S : Set (EuclideanSpace ℝ (Fin 0)) :=
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin 0)) t ∩ euclideanIntLattice 0
    have h0 : (0 : EuclideanSpace ℝ (Fin 0)) ∈ S := by
      refine ⟨Metric.mem_closedBall.mpr ?_, mem_euclideanIntLattice_iff.mpr fun i ↦ Fin.elim0 i⟩
      simpa using ht
    have hfin : S.Finite := finite_closedBall_inter_intLattice 0 0 t
    have hpos : 1 ≤ S.ncard := by
      rw [Set.ncard_eq_toFinset_card S hfin]
      exact Finset.one_le_card.mpr ⟨0, hfin.mem_toFinset.mpr h0⟩
    have h1 : (1 : ℝ) ≤ (S.ncard : ℝ) := by exact_mod_cast hpos
    simpa [S] using h1
  · have hsqrt_pos : 0 < Real.sqrt d := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hd)
    have ht_nonneg : 0 ≤ t := hsqrt_pos.le.trans ht
    let s : ℝ := t / Real.sqrt d
    have hs_ge : 1 ≤ s := (one_le_div hsqrt_pos).mpr ht
    let m : ℤ := ⌊s⌋
    have hm_nonneg : 0 ≤ m := Int.floor_nonneg.mpr (zero_le_one.trans hs_ge)
    have hsub : intVec '' (intBox d m : Set (Fin d → ℤ)) ⊆
        Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) t ∩ euclideanIntLattice d := by
      rintro _ ⟨z, hz, rfl⟩
      refine ⟨?_, fun i ↦ ⟨z i, rfl⟩⟩
      rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq]
      have hsum : ∑ i : Fin d, ‖intVec z i‖ ^ 2 ≤ t ^ 2 := by
        have hcoord : ∀ i : Fin d, ‖intVec z i‖ ^ 2 ≤ s ^ 2 := fun i ↦ by
          simp only [Finset.mem_coe, intBox, Fintype.mem_piFinset, Finset.mem_Icc] at hz
          have hzi : |(z i : ℝ)| ≤ (m : ℝ) :=
            abs_le.mpr ⟨by exact_mod_cast (hz i).1, by exact_mod_cast (hz i).2⟩
          have hm_le : (m : ℝ) ≤ s := Int.floor_le s
          have hnorm_le : ‖intVec z i‖ ≤ s := by
            change |(z i : ℝ)| ≤ s
            exact hzi.trans hm_le
          exact sq_le_sq' (by linarith [norm_nonneg (intVec z i)]) hnorm_le
        calc ∑ i : Fin d, ‖intVec z i‖ ^ 2
          _ ≤ ∑ _i : Fin d, s ^ 2 := Finset.sum_le_sum fun i _ ↦ hcoord i
          _ = (d : ℝ) * s ^ 2 := by simp
          _ = t ^ 2 := by
            dsimp [s]
            rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg d)]
            have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
            field_simp
      calc Real.sqrt (∑ i : Fin d, ‖intVec z i‖ ^ 2)
        _ ≤ Real.sqrt (t ^ 2) := Real.sqrt_le_sqrt hsum
        _ = t := Real.sqrt_sq ht_nonneg
    have hncard : (intBox d m).card ≤
        (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) t ∩ euclideanIntLattice d).ncard := by
      calc (intBox d m).card
        _ = (intBox d m : Set (Fin d → ℤ)).ncard := (Set.ncard_coe_finset _).symm
        _ = (intVec '' (intBox d m : Set (Fin d → ℤ))).ncard :=
          (Set.ncard_image_of_injective _ (intVec_injective d)).symm
        _ ≤ (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) t ∩ euclideanIntLattice d).ncard :=
          Set.ncard_le_ncard hsub (finite_closedBall_inter_intLattice d 0 t)
    have hbox_ge : (2 * (s - 1)) ^ d ≤ ((intBox d m).card : ℝ) := by
      rw [card_intBox d hm_nonneg]
      have hlt : s < (m : ℝ) + 1 := Int.lt_floor_add_one s
      exact pow_le_pow_left₀ (by linarith) (by linarith) d
    exact hbox_ge.trans (Nat.cast_le.mpr hncard)

end LatticeBallCounting

section LatticeExtension

private lemma exists_injOn_map_zero {α : Type*} {A B : Set α} (hA : A.Finite) (hB : B.Finite)
    {a₀ b₀ : α} (ha₀ : a₀ ∈ A) (hb₀ : b₀ ∈ B) (hcard : A.ncard ≤ B.ncard) :
    ∃ g : α → α, g a₀ = b₀ ∧ Set.MapsTo g A B ∧ A.InjOn g := by
  classical
  let A' : Finset α := hA.toFinset.erase a₀
  let B' : Finset α := hB.toFinset.erase b₀
  have hA'_card : A'.card + 1 = hA.toFinset.card :=
    Finset.card_erase_add_one (hA.mem_toFinset.mpr ha₀)
  have hB'_card : B'.card + 1 = hB.toFinset.card :=
    Finset.card_erase_add_one (hB.mem_toFinset.mpr hb₀)
  have hcard_fin : hA.toFinset.card ≤ hB.toFinset.card := by
    rwa [← Set.ncard_eq_toFinset_card A hA, ← Set.ncard_eq_toFinset_card B hB]
  have hAB : A'.card ≤ B'.card := by omega
  let eA := A'.equivFin
  let eB := B'.equivFin
  let g : α → α := fun y ↦
    if hy : y ∈ A' then (eB.symm (Fin.castLE hAB (eA ⟨y, hy⟩))).1 else b₀
  refine ⟨g, ?_, ?_, ?_⟩
  · have ha₀_not : a₀ ∉ A' := Finset.notMem_erase a₀ hA.toFinset
    simp [g, ha₀_not]
  · intro y hyA
    by_cases hy : y ∈ A'
    · have hmem : (eB.symm (Fin.castLE hAB (eA ⟨y, hy⟩))).1 ∈ B' :=
        (eB.symm (Fin.castLE hAB (eA ⟨y, hy⟩))).2
      have hB'sub : B' ⊆ hB.toFinset := Finset.erase_subset b₀ hB.toFinset
      simp only [g, hy, ↓reduceDIte]
      exact hB.mem_toFinset.mp (hB'sub hmem)
    · simp only [g, hy, ↓reduceDIte]
      exact hb₀
  · intro y₁ hy₁ y₂ hy₂ heq
    by_cases hy₁_eq : y₁ = a₀ <;> by_cases hy₂_eq : y₂ = a₀
    · exact hy₁_eq.trans hy₂_eq.symm
    · exfalso
      have hy₁' : y₁ ∉ A' := hy₁_eq ▸ Finset.notMem_erase a₀ hA.toFinset
      have hy₂' : y₂ ∈ A' := Finset.mem_erase.mpr ⟨hy₂_eq, hA.mem_toFinset.mpr hy₂⟩
      have hmem : g y₂ ∈ B' := by
        simp only [g, hy₂', ↓reduceDIte]
        exact (eB.symm (Fin.castLE hAB (eA ⟨y₂, hy₂'⟩))).2
      have hgy₁ : g y₁ = b₀ := by simp [g, hy₁']
      rw [← heq, hgy₁] at hmem
      exact (Finset.notMem_erase b₀ hB.toFinset) hmem
    · exfalso
      have hy₁' : y₁ ∈ A' := Finset.mem_erase.mpr ⟨hy₁_eq, hA.mem_toFinset.mpr hy₁⟩
      have hy₂' : y₂ ∉ A' := hy₂_eq ▸ Finset.notMem_erase a₀ hA.toFinset
      have hmem : g y₁ ∈ B' := by
        simp only [g, hy₁', ↓reduceDIte]
        exact (eB.symm (Fin.castLE hAB (eA ⟨y₁, hy₁'⟩))).2
      have hgy₂ : g y₂ = b₀ := by simp [g, hy₂']
      rw [heq, hgy₂] at hmem
      exact (Finset.notMem_erase b₀ hB.toFinset) hmem
    · have hy₁' : y₁ ∈ A' := Finset.mem_erase.mpr ⟨hy₁_eq, hA.mem_toFinset.mpr hy₁⟩
      have hy₂' : y₂ ∈ A' := Finset.mem_erase.mpr ⟨hy₂_eq, hA.mem_toFinset.mpr hy₂⟩
      simp only [g, hy₁', hy₂', ↓reduceDIte] at heq
      have hsub : eB.symm (Fin.castLE hAB (eA ⟨y₁, hy₁'⟩)) =
          eB.symm (Fin.castLE hAB (eA ⟨y₂, hy₂'⟩)) := Subtype.ext heq
      have hcast := eB.symm.injective hsub
      have hfin : eA ⟨y₁, hy₁'⟩ = eA ⟨y₂, hy₂'⟩ := Fin.castLE_injective hAB hcast
      exact congrArg Subtype.val (eA.injective hfin)

private lemma ext_to_lattice_lower_distinct {d_pq d_α d_f d_F lam L s : ℝ}
    (hL_pos : 0 < L) (hlam : 1 ≤ lam) (hs : 1 ≤ s) (hd_F_nonneg : 0 ≤ d_F)
    (hα_sep : 1 ≤ d_α) (hα_tri_lo : d_pq - 2 * lam ≤ d_α) (hf_lo : d_α ≤ L * d_f)
    (h_tri_f : d_f ≤ d_F + 1 / (2 * L)) :
    d_pq ≤ 24 * lam ^ 2 * L * s * d_F := by
  have hmul_L : L * (d_F + 1 / (2 * L)) = L * d_F + 1 / 2 := by field_simp
  have hα_bound : d_α ≤ 2 * L * d_F := by
    have hcomb : d_α ≤ L * d_F + 1 / 2 := by
      calc d_α ≤ L * d_f := hf_lo
        _ ≤ L * (d_F + 1 / (2 * L)) := mul_le_mul_of_nonneg_left h_tri_f hL_pos.le
        _ = L * d_F + 1 / 2 := hmul_L
    linarith
  have h1_bound : 1 ≤ 2 * L * d_F := hα_sep.trans hα_bound
  have hlam_sq : 1 ≤ lam ^ 2 * s := by nlinarith
  by_cases hbig : 4 * lam ≤ d_pq
  · have hstep1 : d_pq ≤ 2 * (d_pq - 2 * lam) := by linarith
    have hstep2 : d_pq ≤ 4 * L * d_F := by linarith
    have hcoeff : 4 * L ≤ 24 * lam ^ 2 * L * s := by nlinarith
    nlinarith
  · push Not at hbig
    have hstep : d_pq ≤ 8 * lam * L * d_F := by
      calc d_pq
        _ ≤ 4 * lam * 1 := by linarith
        _ ≤ 4 * lam * (2 * L * d_F) := mul_le_mul_of_nonneg_left h1_bound (by linarith)
        _ = 8 * lam * L * d_F := by ring
    have hlam_le_sq : lam ≤ lam ^ 2 * s := by nlinarith
    have hcoeff : 8 * lam * L ≤ 24 * lam ^ 2 * L * s := by nlinarith
    nlinarith

private lemma ext_to_lattice_upper {d_pq d_α d_f d_F lam L : ℝ}
    (hL_ge : 1 ≤ L) (hlam : 1 ≤ lam) (hpq_sep : 1 ≤ d_pq)
    (hα_tri_hi : d_α ≤ d_pq + 2 * lam) (hf_hi : d_f ≤ L * d_α)
    (h_tri_F : d_F ≤ d_f + 1 / (2 * L)) :
    d_F ≤ 4 * lam * L * d_pq := by
  have hL_pos : 0 < L := by linarith
  have hL_mul : L * d_α ≤ L * (d_pq + 2 * lam) := mul_le_mul_of_nonneg_left hα_tri_hi hL_pos.le
  have hinv_le : 1 / (2 * L) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
  have h1_le : 1 ≤ lam * L * d_pq := by
    have h1 : 1 ≤ lam * L := by nlinarith
    nlinarith
  have h2 : L * d_pq ≤ lam * L * d_pq := by nlinarith
  have h3 : 2 * L * lam ≤ 2 * lam * L * d_pq := by nlinarith
  linarith

/-- Any `L`-bi-Lipschitz map (`L ≥ 1`) defined on a `λ`-net `X ⊆ euclideanIntLattice d` (`λ ≥ 1`,
`d ≥ 2`) extends to a `(24 * λ² * L * √d, 4 * λ * L)`-bi-Lipschitz map on all of
`euclideanIntLattice d`. -/
theorem ext_to_lattice {d : ℕ} (hd : 2 ≤ d) {L : ℝ≥0} (hL : 1 ≤ L)
    {X : Set (EuclideanSpace ℝ (Fin d))} (hX : X ⊆ euclideanIntLattice d)
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hf : BiLipschitzOnWith L L f X)
    {lam : ℝ} (hlam : 1 ≤ lam)
    (hcov : Metric.thicken lam X = Set.univ) :
    ∃ F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d),
      BiLipschitzOnWith (Real.toNNReal (24 * lam ^ 2 * L * Real.sqrt d))
        (Real.toNNReal (4 * lam * L)) F (euclideanIntLattice d) ∧
      Set.EqOn F f X := by
  classical
  have hL_ge : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
  have hL_pos : (0 : ℝ) < (L : ℝ) := by linarith
  have hsqrt_ge : 1 ≤ Real.sqrt d := by
    have hd_ge : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (by omega : 1 ≤ d)
    simpa [Real.sqrt_one] using Real.sqrt_le_sqrt hd_ge
  have hsqrt_pos : 0 < Real.sqrt d := by linarith
  have hex_wit : ∀ y : EuclideanSpace ℝ (Fin d), ∃ x ∈ X, dist y x ≤ lam := fun y ↦
    Metric.mem_thicken.mp (hcov ▸ Set.mem_univ y)
  let α : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun y ↦
    if y ∈ X then y else Classical.choose (hex_wit y)
  have hα_mem : ∀ y, α y ∈ X := fun y ↦ by
    dsimp [α]
    split_ifs with hy
    · exact hy
    · exact (Classical.choose_spec (hex_wit y)).1
  have hα_self : ∀ ⦃x⦄, x ∈ X → α x = x := fun x hx ↦ by simp [α, hx]
  have hα_dist : ∀ y, dist y (α y) ≤ lam := fun y ↦ by
    dsimp [α]
    split_ifs with hy
    · simpa using (by linarith : (0 : ℝ) ≤ lam)
    · exact (Classical.choose_spec (hex_wit y)).2
  let N : ℝ := 12 * lam * Real.sqrt d * (L : ℝ)
  have hN_pos : 0 < N := by positivity
  let t : ℝ := N / (4 * (L : ℝ))
  have ht_eq : t = 3 * lam * Real.sqrt d := by dsimp [t, N]; field_simp; norm_num
  have ht_ge : Real.sqrt d ≤ t := by rw [ht_eq]; nlinarith
  let T : Set (EuclideanSpace ℝ (Fin d)) :=
    Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) t ∩ euclideanIntLattice d
  have hT_fin : T.Finite := finite_closedBall_inter_intLattice d 0 t
  have hT_zero : (0 : EuclideanSpace ℝ (Fin d)) ∈ T := by
    refine ⟨Metric.mem_closedBall.mpr ?_, mem_euclideanIntLattice_iff.mpr fun i ↦ ⟨0, by simp⟩⟩
    simpa using hsqrt_pos.le.trans ht_ge
  have hT_lower : (2 * (lam + 1)) ^ d ≤ (T.ncard : ℝ) := by
    have hlow := le_ncard_closedBall_zero_inter_intLattice d ht_ge
    have ht_div : t / Real.sqrt d - 1 = 3 * lam - 1 := by rw [ht_eq]; field_simp
    have hpow : (2 * (lam + 1)) ^ d ≤ (2 * (t / Real.sqrt d - 1)) ^ d := by
      rw [ht_div]; exact pow_le_pow_left₀ (by linarith) (by linarith) d
    exact hpow.trans hlow
  let fib : EuclideanSpace ℝ (Fin d) → Set (EuclideanSpace ℝ (Fin d)) := fun x ↦
    {y ∈ euclideanIntLattice d | α y = x}
  have hfib_sub : ∀ x, fib x ⊆ Metric.closedBall x lam ∩ euclideanIntLattice d := fun x y hy ↦
    ⟨Metric.mem_closedBall.mpr (by simpa [hy.2] using hα_dist y), hy.1⟩
  have hfib_fin : ∀ x, (fib x).Finite := fun x ↦
    (finite_closedBall_inter_intLattice d x lam).subset (hfib_sub x)
  have hfib_le : ∀ x ∈ X, (fib x).ncard ≤ T.ncard := fun x hx ↦ by
    have hn : (fib x).ncard ≤ (Metric.closedBall x lam ∩ euclideanIntLattice d).ncard :=
      Set.ncard_le_ncard (hfib_sub x) (finite_closedBall_inter_intLattice d x lam)
    rw [ncard_closedBall_inter_intLattice_eq (hX hx) lam] at hn
    exact Nat.cast_le.mp <|
      ((Nat.cast_le.mpr hn).trans (ncard_closedBall_zero_inter_intLattice_le d
        (by linarith))).trans hT_lower
  have hex_fib_inj : ∀ x ∈ X,
      ∃ gx : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d),
        gx x = 0 ∧ Set.MapsTo gx (fib x) T ∧ (fib x).InjOn gx := fun x hx ↦
    exists_injOn_map_zero (hfib_fin x) hT_fin ⟨hX hx, hα_self hx⟩ hT_zero (hfib_le x hx)
  let gFiber : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun x y ↦ if hx : x ∈ X then Classical.choose (hex_fib_inj x hx) y else 0
  let g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun y ↦ gFiber (α y) y
  have hg_zero : ∀ ⦃x⦄, x ∈ X → g x = 0 := fun x hx ↦ by
    dsimp [g]; rw [hα_self hx]; simp only [gFiber, hx, ↓reduceDIte]
    exact (Classical.choose_spec (hex_fib_inj x hx)).1
  have hg_maps : ∀ ⦃y⦄, y ∈ euclideanIntLattice d → g y ∈ T := fun y hy ↦ by
    simp only [g, gFiber, hα_mem y, ↓reduceDIte]
    exact (Classical.choose_spec (hex_fib_inj (α y) (hα_mem y))).2.1 ⟨hy, rfl⟩
  have hg_inj : ∀ ⦃p q⦄, p ∈ euclideanIntLattice d → q ∈ euclideanIntLattice d →
      α p = α q → g p = g q → p = q :=
    fun p q hp hq hαeq hgeq ↦ by
      have hspec := Classical.choose_spec (hex_fib_inj (α p) (hα_mem p))
      have hgp : g p = Classical.choose (hex_fib_inj (α p) (hα_mem p)) p := by
        simp only [g, gFiber, hα_mem p, ↓reduceDIte]
      have hgq : g q = Classical.choose (hex_fib_inj (α p) (hα_mem p)) q := by
        have h1 : g q = gFiber (α p) q := congrFun (congrArg gFiber hαeq.symm) q
        simpa only [gFiber, hα_mem p, ↓reduceDIte] using h1
      exact hspec.2.2 ⟨hp, rfl⟩ ⟨hq, hαeq.symm⟩ (by rwa [← hgp, ← hgq])
  let F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun y ↦ f (α y) + N⁻¹ • g y
  refine ⟨F, ?_, fun x hx ↦ by simp [F, hα_self hx, hg_zero hx]⟩
  have hF_ball : ∀ ⦃y⦄, y ∈ euclideanIntLattice d → dist (F y) (f (α y)) ≤ 1 / (4 * (L : ℝ)) :=
    fun y hy ↦ by
      have hgy_norm : ‖g y‖ ≤ t := by
        simpa [Metric.mem_closedBall, dist_zero_right] using (hg_maps hy).1
      calc dist (F y) (f (α y))
        _ = ‖N⁻¹ • g y‖ := by simp [F, dist_eq_norm]
        _ = N⁻¹ * ‖g y‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hN_pos)]
        _ ≤ N⁻¹ * t := mul_le_mul_of_nonneg_left hgy_norm (inv_nonneg.mpr hN_pos.le)
        _ = 1 / (4 * (L : ℝ)) := by dsimp [t]; field_simp
  have hK₁_nonneg : 0 ≤ 24 * lam ^ 2 * (L : ℝ) * Real.sqrt d := by positivity
  have hK₂_nonneg : 0 ≤ 4 * lam * (L : ℝ) := by positivity
  rw [biLipschitzOnWith_iff_dist]
  intro p hp q hq
  rw [Real.coe_toNNReal _ hK₁_nonneg, Real.coe_toNNReal _ hK₂_nonneg]
  by_cases hpq : p = q
  · subst hpq; simp
  · have hpq_sep : 1 ≤ dist p q := isSeparatedBy_one_intLattice d hp hq hpq
    have hα_tri_hi : dist (α p) (α q) ≤ dist p q + 2 * lam := by
      have h1 := dist_triangle (α p) p (α q)
      have h2 := dist_triangle p q (α q)
      rw [dist_comm (α p) p] at h1
      linarith [hα_dist p, hα_dist q]
    have hα_tri_lo : dist p q - 2 * lam ≤ dist (α p) (α q) := by
      have h1 := dist_triangle p (α p) q
      have h2 := dist_triangle (α p) (α q) q
      rw [dist_comm (α q) q] at h2
      linarith [hα_dist p, hα_dist q]
    constructor
    · by_cases hαeq : α p = α q
      · have hgpq_ne : g p ≠ g q := fun h ↦ hpq (hg_inj hp hq hαeq h)
        have hgpq_sep : 1 ≤ dist (g p) (g q) :=
          isSeparatedBy_one_intLattice d (hg_maps hp).2 (hg_maps hq).2 hgpq_ne
        have hdist_F : dist (F p) (F q) = N⁻¹ * dist (g p) (g q) := by
          have hsub : F p - F q = N⁻¹ • (g p - g q) := by
            dsimp [F]; rw [hαeq, smul_sub]; abel
          rw [dist_eq_norm, hsub, norm_smul, Real.norm_eq_abs,
            abs_of_pos (inv_pos.mpr hN_pos), dist_eq_norm]
        have hN_dist : 1 ≤ N * dist (F p) (F q) := by
          rw [hdist_F, ← mul_assoc, mul_inv_cancel₀ hN_pos.ne', one_mul]; exact hgpq_sep
        have hpq_le : dist p q ≤ 2 * lam := by
          calc dist p q
            _ ≤ dist p (α p) + dist (α p) q := dist_triangle _ _ _
            _ = dist p (α p) + dist q (α q) := by rw [hαeq, dist_comm (α q) q]
            _ ≤ lam + lam := add_le_add (hα_dist p) (hα_dist q)
            _ = 2 * lam := by ring
        calc dist p q
          _ ≤ 2 * lam * 1 := by linarith
          _ ≤ 2 * lam * (N * dist (F p) (F q)) :=
            mul_le_mul_of_nonneg_left hN_dist (by linarith)
          _ = 24 * lam ^ 2 * (L : ℝ) * Real.sqrt d * dist (F p) (F q) := by dsimp [N]; ring
      · have h_tri_f : dist (f (α p)) (f (α q)) ≤ dist (F p) (F q) + 1 / (2 * (L : ℝ)) := by
          have h1 := dist_triangle (f (α p)) (F p) (f (α q))
          have h2 := dist_triangle (F p) (F q) (f (α q))
          have h3 : dist (f (α p)) (F p) ≤ 1 / (4 * (L : ℝ)) := by rw [dist_comm]; exact hF_ball hp
          have h4 : dist (F q) (f (α q)) ≤ 1 / (4 * (L : ℝ)) := hF_ball hq
          have hsum : 1 / (4 * (L : ℝ)) + 1 / (4 * (L : ℝ)) = 1 / (2 * (L : ℝ)) := by ring
          linarith
        exact ext_to_lattice_lower_distinct hL_pos hlam hsqrt_ge dist_nonneg
          (isSeparatedBy_one_intLattice d (hX (hα_mem p)) (hX (hα_mem q)) hαeq)
          hα_tri_lo (hf.1.le_mul_dist (hα_mem p) (hα_mem q)) h_tri_f
    · have h_tri_F : dist (F p) (F q) ≤
          dist (f (α p)) (f (α q)) + 1 / (2 * (L : ℝ)) := by
        have h1 := dist_triangle (F p) (f (α p)) (F q)
        have h2 := dist_triangle (f (α p)) (f (α q)) (F q)
        have h3 : dist (F p) (f (α p)) ≤ 1 / (4 * (L : ℝ)) := hF_ball hp
        have h4 : dist (f (α q)) (F q) ≤ 1 / (4 * (L : ℝ)) := by rw [dist_comm]; exact hF_ball hq
        have hsum : 1 / (4 * (L : ℝ)) + 1 / (4 * (L : ℝ)) = 1 / (2 * (L : ℝ)) := by ring
        linarith
      exact ext_to_lattice_upper hL_ge hlam hpq_sep hα_tri_hi
        (biLipschitzOnWith_iff_dist.mp hf (α p) (hα_mem p) (α q) (hα_mem q)).2 h_tri_F

end LatticeExtension

end Papers.arxiv_2507_22007
