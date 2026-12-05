module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Michael Dymond and Vojtěch Kaluža, "Extending Bilipschitz Mappings between Separated Nets",
arXiv:2507.22007 (Annales Fennici Mathematici 51(1), 2026, 237-260,
DOI: 10.54330/afm.181562), https://arxiv.org/abs/2507.22007. Original paper copyright (c) 2026
the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Convex.Segment
public import PaperLib.Topology.MetricSpace.BiLipschitz
public import PaperLib.Topology.MetricSpace.SeparatedSet
public import PaperLib.Topology.Coarse.BoundedGeometry
public import PaperLib.Topology.Coarse.MetricNet

import Mathlib.Algebra.Order.Round
import Mathlib.Analysis.Convex.Topology
import TauCeti.AlgebraicTopology.Singular.InvarianceOfDomain

/-!
# Foundational Definitions for Bilipschitz Extensions between Separated Nets

Shared Euclidean lattice, coordinate-splitting, global bi-Lipschitz surjectivity, segment-tube,
complement-component, and hyperplane-extension conjecture definitions for Dymond and Kaluža's
paper *Extending Bilipschitz Mappings between Separated Nets* (`arXiv:2507.22007`).

## Main declarations

- **Lattices** (on canonical `CoarseSpace.euclideanIntLattice`):
  `isSeparatedBy_one_intLattice`, `exists_mem_intLattice_dist_le`,
  `thicken_intLattice_eq_univ`, `isDiscreteNet_intLattice`, `scaledIntLattice`,
  `mem_scaledIntLattice_iff`, `intLattice_subset_scaledIntLattice`,
  `isSeparatedBy_scaledIntLattice`.
- **Coordinate splitting and slices**: `lastCoord`, `horizProj`, `pairLast`, `dist_pairLast_sq`,
  `dist_sq_eq_horizProj_add_lastCoord`, `dist_horizProj_le`, `abs_lastCoord_sub_le`,
  `dist_le_horizProj_add_lastCoord`, `dist_pairLast_same_horiz`, `dist_pairLast_same_last`,
  `continuous_lastCoord`, `continuous_horizProj`, `continuous_pairLast`,
  `pairLast_mem_intLattice_iff`, `horizSlice`, `isOpen_horizSlice`, `isClosed_horizSlice`,
  `closure_horizSlice_Ioo`, `frontier_horizSlice_Ioo`, `disjoint_intLattice_horizSlice_half`,
  `periodicGrid`.
- **Global bi-Lipschitz maps on `ℝ^d` and segment tubes**:
  `biLipschitzWith_surjective_euclidean`, `biLipschitzWith_toEquivEuclidean`,
  `biLipschitzWith_symm_euclidean`, `biLipschitzWith_toHomeomorphEuclidean`,
  `biLipschitzWith_biLipschitzOnWith_comp`, `biLipschitzOnWith_comp_biLipschitzWith`,
  `equiv_biLipschitzOnWith_symm_iff`, `mem_thickening_segment_iff`,
  `left_mem_thickening_segment`, `right_mem_thickening_segment`.
- **Complement components and conjectures**: `SameComponentIn`,
  `homeomorph_sameComponentIn_image_iff`, `homeomorph_sameComponentIn_compl_image_iff`,
  `sameComponentIn_compl_horizSlice_singleton_iff`, `HasHyperplaneExtensionWith`,
  `HyperplaneExtensionConjecture`, `HasTwoHyperplaneExtensionWith`,
  `TwoHyperplaneExtensionConjecture`.

## Source correspondence

- `ddim_p.tex` (`arXiv:2507.22007`), Section 2 (Notation):
  `CoarseSpace.euclideanIntLattice`, `scaledIntLattice`, `lastCoord`, `horizProj`, `pairLast`,
  `horizSlice`, `periodicGrid`, `mem_thickening_segment_iff`.
- `\label{conj1}`: `HasHyperplaneExtensionWith`, `HyperplaneExtensionConjecture`.
- `\label{conj2}`: `HasTwoHyperplaneExtensionWith`, `TwoHyperplaneExtensionConjecture`.

## Formalization Notes

None.
-/

@[expose] public section

open CoarseSpace (euclideanIntLattice)
open Filter Set
open scoped NNReal Topology

namespace Papers.arxiv_2507_22007

section Lattices

/-- The integer lattice `euclideanIntLattice d` is `1`-separated in `EuclideanSpace ℝ (Fin d)`. -/
theorem isSeparatedBy_one_intLattice (d : ℕ) : Metric.IsSeparatedBy 1 (euclideanIntLattice d) := by
  intro x hx y hy hne
  have hex : ∃ i : Fin d, x i ≠ y i := by
    by_contra hall; push Not at hall; exact hne (by ext i; exact hall i)
  rcases hex with ⟨i, hi⟩; rcases hx i with ⟨m, hm⟩; rcases hy i with ⟨n, hn⟩
  have habs : (1 : ℝ) ≤ |x i - y i| := by
    rw [hm, hn]; exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr fun h ↦ hi (by rw [hm, hn, h]))
  exact habs.trans <| by
    rw [dist_eq_norm]; simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (x - y) i

/-- Every point of `EuclideanSpace ℝ (Fin d)` lies within distance `√d / 2` of
`euclideanIntLattice d`. -/
theorem exists_mem_intLattice_dist_le {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    ∃ y ∈ euclideanIntLattice d, dist x y ≤ Real.sqrt d / 2 := by
  let y : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun i ↦ (round (x i) : ℝ))
  refine ⟨y, fun i ↦ ⟨round (x i), rfl⟩, ?_⟩; rw [EuclideanSpace.dist_eq]
  have hsum : ∑ i : Fin d, dist (x i) (y i) ^ 2 ≤ (d : ℝ) / 4 := by
    calc ∑ i : Fin d, dist (x i) (y i) ^ 2
      _ ≤ ∑ _i : Fin d, ((1 : ℝ) / 2) ^ 2 := Finset.sum_le_sum fun i _ ↦ by
        have habs : dist (x i) (y i) ≤ 1 / 2 := by rw [Real.dist_eq]; exact abs_sub_round (x i)
        nlinarith [dist_nonneg (x := x i) (y := y i)]
      _ = (d : ℝ) / 4 := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  exact (Real.sqrt_le_sqrt hsum).trans_eq <| by
    rw [Real.sqrt_div (Nat.cast_nonneg d), show (4 : ℝ) = 2 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
/-- The closed `(√d / 2)`-thickening of `euclideanIntLattice d` covers `EuclideanSpace ℝ (Fin d)`.
-/
theorem thicken_intLattice_eq_univ (d : ℕ) :
    Metric.thicken (Real.sqrt d / 2) (euclideanIntLattice d) = Set.univ :=
  Set.eq_univ_of_forall fun x ↦ Metric.mem_thicken.mpr (exists_mem_intLattice_dist_le x)
/-- The integer lattice `euclideanIntLattice d` is a discrete net in `EuclideanSpace ℝ (Fin d)`.
-/
theorem isDiscreteNet_intLattice (d : ℕ) : Metric.IsDiscreteNet (euclideanIntLattice d) :=
  ⟨⟨Real.sqrt d / 2 + 1, by positivity, Set.univ_subset_iff.mp <|
    (thicken_intLattice_eq_univ d).symm.subset.trans
      (Metric.thicken_mono_radius (by linarith) (euclideanIntLattice d))⟩,
    (isSeparatedBy_one_intLattice d).isUniformlySeparated zero_lt_one⟩

/-- The scaled integer lattice `N⁻¹ ℤ^d` in `EuclideanSpace ℝ (Fin d)`. -/
noncomputable def scaledIntLattice (d N : ℕ) : Set (EuclideanSpace ℝ (Fin d)) :=
  (fun x ↦ ((N : ℝ)⁻¹) • x) '' euclideanIntLattice d
theorem scaledIntLattice_def (d N : ℕ) :
    scaledIntLattice d N = (fun x ↦ ((N : ℝ)⁻¹) • x) '' euclideanIntLattice d := rfl

/-- Coordinatewise characterization of `scaledIntLattice d N` for `0 < N`. -/
theorem mem_scaledIntLattice_iff {d N : ℕ} (hN : 0 < N) {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ scaledIntLattice d N ↔ ∀ i : Fin d, ∃ n : ℤ, x i = (n : ℝ) / N := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  refine ⟨fun ⟨y, hy, hyx⟩ i ↦ ?_, fun hx ↦ ?_⟩
  · rcases hy i with ⟨n, hn⟩; exact ⟨n, by rw [← hyx]; simp [hn, div_eq_inv_mul]⟩
  · refine ⟨(N : ℝ) • x, fun i ↦ ?_, by simp [smul_smul, inv_mul_cancel₀ hNpos.ne']⟩
    rcases hx i with ⟨n, hn⟩
    exact ⟨n, by change (N : ℝ) * x i = n; rw [hn, mul_div_cancel₀ _ hNpos.ne']⟩

/-- For `0 < N`, the standard integer lattice `ℤ^d` is contained in `N⁻¹ ℤ^d`. -/
theorem intLattice_subset_scaledIntLattice {d N : ℕ} (hN : 0 < N) :
    euclideanIntLattice d ⊆ scaledIntLattice d N := by
  have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  intro x hx; rw [mem_scaledIntLattice_iff hN]; intro i; rcases hx i with ⟨n, hn⟩
  exact ⟨n * N, by push_cast; rw [hn, mul_div_cancel_right₀ _ hNne]⟩

/-- For `0 < N`, the scaled integer lattice `N⁻¹ ℤ^d` is `N⁻¹`-separated. -/
theorem isSeparatedBy_scaledIntLattice {d N : ℕ} (hN : 0 < N) :
    Metric.IsSeparatedBy ((N : ℝ)⁻¹) (scaledIntLattice d N) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩ hne
  have h1 : (1 : ℝ) ≤ dist u v := isSeparatedBy_one_intLattice d hu hv fun h ↦ hne (by rw [h])
  calc (N : ℝ)⁻¹ = (N : ℝ)⁻¹ * 1 := (mul_one _).symm
    _ ≤ (N : ℝ)⁻¹ * dist u v := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hNpos.le)
    _ = dist (((N : ℝ)⁻¹) • u) (((N : ℝ)⁻¹) • v) := by
      rw [dist_smul₀, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hNpos)]

end Lattices

section CoordinateSplitting

/-- The last coordinate of a point `x ∈ EuclideanSpace ℝ (Fin d)` when `0 < d`. -/
def lastCoord {d : ℕ} (hd : 0 < d) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  x ⟨d - 1, Nat.sub_lt hd Nat.zero_lt_one⟩
theorem lastCoord_def {d : ℕ} (hd : 0 < d) (x : EuclideanSpace ℝ (Fin d)) :
    lastCoord hd x = x ⟨d - 1, Nat.sub_lt hd Nat.zero_lt_one⟩ := rfl

/-- The orthogonal projection onto the first `d - 1` coordinates of `EuclideanSpace ℝ (Fin d)`. -/
def horizProj {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin (d - 1)) :=
  WithLp.toLp 2 (fun i : Fin (d - 1) ↦ x ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.sub_le d 1)⟩)
theorem horizProj_def {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    horizProj x =
      WithLp.toLp 2 (fun i : Fin (d - 1) ↦ x ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.sub_le d 1)⟩) := rfl
@[simp] theorem horizProj_apply {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (i : Fin (d - 1)) :
    horizProj x i = x ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.sub_le d 1)⟩ := rfl

/-- Pairs `u ∈ ℝ^{d-1}` with `t ∈ ℝ` to form a point in `EuclideanSpace ℝ (Fin d)` (`0 < d`). -/
def pairLast {d : ℕ} (hd : 0 < d) (u : EuclideanSpace ℝ (Fin (d - 1))) (t : ℝ) :
    EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun i : Fin d ↦ if h : i = ⟨d - 1, Nat.sub_lt hd Nat.zero_lt_one⟩ then t
    else u ⟨i.1, by have hne : i.1 ≠ d - 1 := fun hv ↦ h (Fin.ext hv); omega⟩)
theorem pairLast_def {d : ℕ} (hd : 0 < d) (u : EuclideanSpace ℝ (Fin (d - 1))) (t : ℝ) :
    pairLast hd u t =
      WithLp.toLp 2 (fun i : Fin d ↦ if h : i = ⟨d - 1, Nat.sub_lt hd Nat.zero_lt_one⟩ then t
        else u ⟨i.1, by have hne : i.1 ≠ d - 1 := fun hv ↦ h (Fin.ext hv); omega⟩) := rfl

@[simp] theorem horizProj_pairLast {d : ℕ} (hd : 0 < d) (u : EuclideanSpace ℝ (Fin (d - 1)))
    (t : ℝ) : horizProj (pairLast hd u t) = u := by
  ext i; rw [horizProj_apply, pairLast_def]
  have hne : (⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.sub_le d 1)⟩ : Fin d) ≠
      ⟨d - 1, Nat.sub_lt hd Nat.zero_lt_one⟩ := fun h ↦ by
    have hv : i.1 = d - 1 := congrArg Fin.val h; omega
  change (if h : (⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.sub_le d 1)⟩ : Fin d) =
      ⟨d - 1, Nat.sub_lt hd Nat.zero_lt_one⟩ then t else u ⟨i.1, _⟩) = u i
  rw [dite_eq_right hne]
@[simp] theorem lastCoord_pairLast {d : ℕ} (hd : 0 < d) (u : EuclideanSpace ℝ (Fin (d - 1)))
    (t : ℝ) : lastCoord hd (pairLast hd u t) = t := by
  rw [lastCoord_def, pairLast_def]
  change (if h : (⟨d - 1, Nat.sub_lt hd Nat.zero_lt_one⟩ : Fin d) =
      ⟨d - 1, Nat.sub_lt hd Nat.zero_lt_one⟩ then t else u ⟨d - 1, _⟩) = t
  rw [dite_eq_left rfl]
@[simp] theorem pairLast_horizProj_lastCoord {d : ℕ} (hd : 0 < d) (x : EuclideanSpace ℝ (Fin d)) :
    pairLast hd (horizProj x) (lastCoord hd x) = x := by
  ext i; rw [pairLast_def]
  change (if h : i = ⟨d - 1, Nat.sub_lt hd Nat.zero_lt_one⟩ then lastCoord hd x
    else horizProj x ⟨i.1, _⟩) = x i
  split_ifs with h
  · rw [h, lastCoord_def]
  · rfl
@[simp] theorem pairLast_inj {d : ℕ} (hd : 0 < d) {u₁ u₂ : EuclideanSpace ℝ (Fin (d - 1))}
    {t₁ t₂ : ℝ} : pairLast hd u₁ t₁ = pairLast hd u₂ t₂ ↔ u₁ = u₂ ∧ t₁ = t₂ :=
  ⟨fun h ↦ ⟨by simpa using congrArg horizProj h, by simpa using congrArg (lastCoord hd) h⟩,
    fun ⟨hu, ht⟩ ↦ hu ▸ ht ▸ rfl⟩

/-- The pairing map `(u, t) ↦ pairLast hd u t` is injective. -/
theorem pairLast_injective {d : ℕ} (hd : 0 < d) :
    Function.Injective (Function.uncurry (pairLast hd)) := by
  rintro ⟨u₁, t₁⟩ ⟨u₂, t₂⟩ h; rcases (pairLast_inj hd).mp h with ⟨rfl, rfl⟩; rfl

/-- Pythagorean distance identity for `pairLast`. -/
theorem dist_pairLast_sq {d : ℕ} (hd : 0 < d) (u₁ u₂ : EuclideanSpace ℝ (Fin (d - 1)))
    (t₁ t₂ : ℝ) :
    dist (pairLast hd u₁ t₁) (pairLast hd u₂ t₂) ^ 2 = dist u₁ u₂ ^ 2 + (t₁ - t₂) ^ 2 := by
  rw [EuclideanSpace.dist_sq_eq, EuclideanSpace.dist_sq_eq]
  have hd_eq : d - 1 + 1 = d := Nat.sub_add_cancel hd
  rw [← Equiv.sum_comp (finCongr hd_eq), Fin.sum_univ_castSucc]
  congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hi : finCongr hd_eq i.castSucc = ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.sub_le d 1)⟩ :=
      Fin.ext rfl
    have h1 : pairLast hd u₁ t₁ ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.sub_le d 1)⟩ = u₁ i :=
      congrArg (fun v ↦ v i) (horizProj_pairLast hd u₁ t₁)
    have h2 : pairLast hd u₂ t₂ ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.sub_le d 1)⟩ = u₂ i :=
      congrArg (fun v ↦ v i) (horizProj_pairLast hd u₂ t₂)
    rw [hi, h1, h2]
  · have hlast : finCongr hd_eq (Fin.last (d - 1)) = ⟨d - 1, Nat.sub_lt hd Nat.zero_lt_one⟩ :=
      Fin.ext rfl
    have h1 : pairLast hd u₁ t₁ ⟨d - 1, Nat.sub_lt hd Nat.zero_lt_one⟩ = t₁ :=
      lastCoord_pairLast hd u₁ t₁
    have h2 : pairLast hd u₂ t₂ ⟨d - 1, Nat.sub_lt hd Nat.zero_lt_one⟩ = t₂ :=
      lastCoord_pairLast hd u₂ t₂
    rw [hlast, h1, h2, Real.dist_eq, sq_abs]

/-- Pythagorean decomposition of squared Euclidean distance into horizontal and vertical parts. -/
theorem dist_sq_eq_horizProj_add_lastCoord {d : ℕ} (hd : 0 < d) (x y : EuclideanSpace ℝ (Fin d)) :
    dist x y ^ 2 =
      dist (horizProj x) (horizProj y) ^ 2 + (lastCoord hd x - lastCoord hd y) ^ 2 := by
  conv_lhs => rw [← pairLast_horizProj_lastCoord hd x, ← pairLast_horizProj_lastCoord hd y]
  exact dist_pairLast_sq hd (horizProj x) (horizProj y) (lastCoord hd x) (lastCoord hd y)

/-- Horizontal projection `horizProj` is `1`-Lipschitz. -/
theorem dist_horizProj_le {d : ℕ} (x y : EuclideanSpace ℝ (Fin d)) :
    dist (horizProj x) (horizProj y) ≤ dist x y := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · rw [show horizProj x = horizProj y by ext i; exact Fin.elim0 i, dist_self]; exact dist_nonneg
  · have hsq : dist (horizProj x) (horizProj y) ^ 2 ≤ dist x y ^ 2 := by
      rw [dist_sq_eq_horizProj_add_lastCoord hd]
      nlinarith [sq_nonneg (lastCoord hd x - lastCoord hd y)]
    nlinarith [dist_nonneg (x := horizProj x) (y := horizProj y), dist_nonneg (x := x) (y := y)]

/-- The last-coordinate projection `lastCoord hd` is `1`-Lipschitz. -/
theorem abs_lastCoord_sub_le {d : ℕ} (hd : 0 < d) (x y : EuclideanSpace ℝ (Fin d)) :
    |lastCoord hd x - lastCoord hd y| ≤ dist x y := by
  have hsq : |lastCoord hd x - lastCoord hd y| ^ 2 ≤ dist x y ^ 2 := by
    rw [sq_abs, dist_sq_eq_horizProj_add_lastCoord hd]
    nlinarith [sq_nonneg (dist (horizProj x) (horizProj y))]
  nlinarith [abs_nonneg (lastCoord hd x - lastCoord hd y), dist_nonneg (x := x) (y := y)]

/-- Euclidean distance is bounded above by the sum of horizontal and vertical distances. -/
theorem dist_le_horizProj_add_lastCoord {d : ℕ} (hd : 0 < d) (x y : EuclideanSpace ℝ (Fin d)) :
    dist x y ≤ dist (horizProj x) (horizProj y) + |lastCoord hd x - lastCoord hd y| := by
  have hsq : dist x y ^ 2 ≤
      (dist (horizProj x) (horizProj y) + |lastCoord hd x - lastCoord hd y|) ^ 2 := by
    rw [dist_sq_eq_horizProj_add_lastCoord hd]
    nlinarith [sq_abs (lastCoord hd x - lastCoord hd y),
      dist_nonneg (x := horizProj x) (y := horizProj y),
      abs_nonneg (lastCoord hd x - lastCoord hd y)]
  nlinarith [dist_nonneg (x := x) (y := y), dist_nonneg (x := horizProj x) (y := horizProj y),
    abs_nonneg (lastCoord hd x - lastCoord hd y)]

/-- Distance between points with the same horizontal projection is `|t₁ - t₂|`. -/
theorem dist_pairLast_same_horiz {d : ℕ} (hd : 0 < d) (u : EuclideanSpace ℝ (Fin (d - 1)))
    (t₁ t₂ : ℝ) : dist (pairLast hd u t₁) (pairLast hd u t₂) = |t₁ - t₂| := by
  have hsq : dist (pairLast hd u t₁) (pairLast hd u t₂) ^ 2 = |t₁ - t₂| ^ 2 := by
    rw [dist_pairLast_sq, dist_self, zero_pow two_ne_zero, zero_add, sq_abs]
  nlinarith [dist_nonneg (x := pairLast hd u t₁) (y := pairLast hd u t₂), abs_nonneg (t₁ - t₂)]

/-- Distance between points with the same last coordinate is `dist u₁ u₂`. -/
theorem dist_pairLast_same_last {d : ℕ} (hd : 0 < d) (u₁ u₂ : EuclideanSpace ℝ (Fin (d - 1)))
    (t : ℝ) : dist (pairLast hd u₁ t) (pairLast hd u₂ t) = dist u₁ u₂ := by
  have hsq : dist (pairLast hd u₁ t) (pairLast hd u₂ t) ^ 2 = dist u₁ u₂ ^ 2 := by
    rw [dist_pairLast_sq, sub_self, zero_pow two_ne_zero, add_zero]
  nlinarith [dist_nonneg (x := pairLast hd u₁ t) (y := pairLast hd u₂ t),
    dist_nonneg (x := u₁) (y := u₂)]

/-- The last-coordinate map `lastCoord hd` is continuous. -/
theorem continuous_lastCoord {d : ℕ} (hd : 0 < d) : Continuous (@lastCoord d hd) :=
  (LipschitzWith.of_dist_le_mul (K := 1) fun x y ↦ by
    simpa [Real.dist_eq] using abs_lastCoord_sub_le hd x y).continuous
/-- The horizontal projection `horizProj` is continuous. -/
theorem continuous_horizProj (d : ℕ) : Continuous (@horizProj d) :=
  (LipschitzWith.of_dist_le_mul (K := 1) fun x y ↦ by simpa using dist_horizProj_le x y).continuous
/-- The pairing map `(u, t) ↦ pairLast hd u t` is continuous. -/
theorem continuous_pairLast {d : ℕ} (hd : 0 < d) :
    Continuous (Function.uncurry (@pairLast d hd)) := by
  refine (PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).comp (continuous_pi fun i ↦ ?_)
  by_cases h : i = ⟨d - 1, Nat.sub_lt hd Nat.zero_lt_one⟩
  · simp only [h, ↓reduceDIte]; exact continuous_snd
  · simp only [h, ↓reduceDIte]
    have hlt : i.1 < d - 1 := by have hne : i.1 ≠ d - 1 := fun hv ↦ h (Fin.ext hv); omega
    exact (PiLp.continuous_apply 2 (fun _ : Fin (d - 1) ↦ ℝ) ⟨i.1, hlt⟩).comp continuous_fst

/-- Characterization of integer-lattice membership in split coordinates. -/
theorem pairLast_mem_intLattice_iff {d : ℕ} (hd : 0 < d) (u : EuclideanSpace ℝ (Fin (d - 1)))
    (t : ℝ) :
    pairLast hd u t ∈ euclideanIntLattice d ↔
      u ∈ euclideanIntLattice (d - 1) ∧ ∃ k : ℤ, t = (k : ℝ) := by
  refine ⟨fun h ↦ ⟨fun i ↦ ?_,
    lastCoord_pairLast hd u t ▸ h ⟨d - 1, Nat.sub_lt hd Nat.zero_lt_one⟩⟩, ?_⟩
  · exact congrArg (fun v ↦ v i) (horizProj_pairLast hd u t) ▸
      h ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.sub_le d 1)⟩
  · rintro ⟨hu, k, rfl⟩ i; rw [pairLast_def]
    change ∃ n : ℤ, (if h : i = ⟨d - 1, Nat.sub_lt hd Nat.zero_lt_one⟩ then (k : ℝ)
      else u ⟨i.1, _⟩) = (n : ℝ)
    split_ifs with h
    · exact ⟨k, rfl⟩
    · exact hu _

/-- The horizontal slice `{x ∈ ℝ^d | lastCoord hd x ∈ S}` over a subset `S ⊆ ℝ`. -/
def horizSlice {d : ℕ} (hd : 0 < d) (S : Set ℝ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | lastCoord hd x ∈ S}
theorem horizSlice_def {d : ℕ} (hd : 0 < d) (S : Set ℝ) :
    horizSlice hd S = {x | lastCoord hd x ∈ S} := rfl
@[simp] theorem mem_horizSlice_iff {d : ℕ} (hd : 0 < d) {S : Set ℝ} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ horizSlice hd S ↔ lastCoord hd x ∈ S := Iff.rfl

/-- The horizontal slice over an open subset `S ⊆ ℝ` is open. -/
theorem isOpen_horizSlice {d : ℕ} (hd : 0 < d) {S : Set ℝ} (hS : IsOpen S) :
    IsOpen (horizSlice hd S) := hS.preimage (continuous_lastCoord hd)
/-- The horizontal slice over a closed subset `S ⊆ ℝ` is closed. -/
theorem isClosed_horizSlice {d : ℕ} (hd : 0 < d) {S : Set ℝ} (hS : IsClosed S) :
    IsClosed (horizSlice hd S) := hS.preimage (continuous_lastCoord hd)
/-- For `a < b`, the closure of the open slab `ℝ^{d-1} × (a, b)` is `ℝ^{d-1} × [a, b]`. -/
theorem closure_horizSlice_Ioo {d : ℕ} (hd : 0 < d) {a b : ℝ} (hab : a < b) :
    closure (horizSlice hd (Set.Ioo a b)) = horizSlice hd (Set.Icc a b) := by
  refine Set.Subset.antisymm
    (closure_minimal (fun _ hx ↦ Set.Ioo_subset_Icc_self hx) (isClosed_horizSlice hd isClosed_Icc))
    fun x hx ↦ Metric.mem_closure_iff.mpr fun ε hε ↦ ?_
  obtain ⟨t', ht'mem, ht'dist⟩ := Metric.mem_closure_iff.mp (closure_Ioo hab.ne ▸ hx) ε hε
  refine ⟨pairLast hd (horizProj x) t', by simpa [mem_horizSlice_iff] using ht'mem, ?_⟩
  rw [show dist x (pairLast hd (horizProj x) t') = |lastCoord hd x - t'| by
    rw [← dist_pairLast_same_horiz hd (horizProj x) (lastCoord hd x) t',
      pairLast_horizProj_lastCoord]]
  simpa [Real.dist_eq] using ht'dist
/-- For `a < b`, the frontier of the open slab `ℝ^{d-1} × (a, b)` is `ℝ^{d-1} × {a, b}`. -/
theorem frontier_horizSlice_Ioo {d : ℕ} (hd : 0 < d) {a b : ℝ} (hab : a < b) :
    frontier (horizSlice hd (Set.Ioo a b)) = horizSlice hd {a, b} := by
  rw [frontier, (isOpen_horizSlice hd isOpen_Ioo).interior_eq, closure_horizSlice_Ioo hd hab]
  ext x
  simp only [Set.mem_sdiff, mem_horizSlice_iff, Set.mem_Icc, Set.mem_Ioo, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  refine ⟨fun ⟨⟨hax, hxb⟩, hnot⟩ ↦ ?_, fun h ↦ ?_⟩
  · by_cases ha : lastCoord hd x = a
    · exact Or.inl ha
    · exact Or.inr <| Classical.byContradiction fun hb ↦
        hnot ⟨lt_of_le_of_ne hax (Ne.symm ha), lt_of_le_of_ne hxb hb⟩
  · rcases h with ha | hb
    · exact ⟨⟨ha.ge, ha.le.trans hab.le⟩, fun h' ↦ by linarith [h'.1]⟩
    · exact ⟨⟨hab.le.trans hb.ge, hb.le⟩, fun h' ↦ by linarith [h'.2]⟩
/-- The integer lattice `ℤ^d` is disjoint from the hyperplane `ℝ^{d-1} × {1/2}`. -/
theorem disjoint_intLattice_horizSlice_half {d : ℕ} (hd : 0 < d) :
    Disjoint (euclideanIntLattice d) (horizSlice hd {((1 : ℝ) / 2)}) := by
  refine Set.disjoint_left.mpr fun x hx hhalf ↦ ?_
  rcases hx ⟨d - 1, Nat.sub_lt hd Nat.zero_lt_one⟩ with ⟨n, hn⟩
  have hhalf' : x.ofLp ⟨d - 1, Nat.sub_lt hd Nat.zero_lt_one⟩ = 1 / 2 := hhalf
  have heq : (2 * n : ℤ) = 1 := by exact_mod_cast (by push_cast; linarith : ((2 * n : ℤ) : ℝ) = 1)
  omega
/-- The `T`-periodic half-integer grid `{T k + 1 / 2 | k ∈ ℤ} ⊆ ℝ`. -/
def periodicGrid (T : ℕ) : Set ℝ := {t | ∃ k : ℤ, t = (T : ℝ) * k + 1 / 2}
theorem periodicGrid_def (T : ℕ) : periodicGrid T = {t | ∃ k : ℤ, t = (T : ℝ) * k + 1 / 2} := rfl
@[simp] theorem mem_periodicGrid_iff {T : ℕ} {t : ℝ} :
    t ∈ periodicGrid T ↔ ∃ k : ℤ, t = (T : ℝ) * k + 1 / 2 := Iff.rfl

end CoordinateSplitting

section GlobalBiLipschitz

variable {d : ℕ} {K₁ K₂ : ℝ≥0} {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}

/-- Every globally bi-Lipschitz self-map of `EuclideanSpace ℝ (Fin d)` is surjective: its image is
open by Brouwer's invariance of domain, closed by completeness and uniform inducing, and nonempty,
hence equal to the entire connected space. -/
theorem biLipschitzWith_surjective_euclidean (hF : BiLipschitzWith K₁ K₂ F) :
    Function.Surjective F :=
  Set.range_eq_univ.mp <| IsClopen.eq_univ
    ⟨hF.isUniformInducing.isComplete_range.isClosed,
      (hF.continuous.isOpenEmbedding_of_injective
        (E := EuclideanSpace ℝ (Fin d)) (F := EuclideanSpace ℝ (Fin d))
        hF.injective rfl).isOpen_range⟩
    (Set.range_nonempty F)
/-- Bundles a globally bi-Lipschitz self-map of `EuclideanSpace ℝ (Fin d)` as a bijection. -/
noncomputable def biLipschitzWith_toEquivEuclidean (hF : BiLipschitzWith K₁ K₂ F) :
    EuclideanSpace ℝ (Fin d) ≃ EuclideanSpace ℝ (Fin d) :=
  Equiv.ofBijective F ⟨hF.injective, biLipschitzWith_surjective_euclidean hF⟩
@[simp] theorem biLipschitzWith_toEquivEuclidean_apply (hF : BiLipschitzWith K₁ K₂ F)
    (x : EuclideanSpace ℝ (Fin d)) : biLipschitzWith_toEquivEuclidean hF x = F x := rfl
/-- The inverse of a globally `(K₁, K₂)`-bi-Lipschitz self-map of `EuclideanSpace ℝ (Fin d)` is
`(K₂, K₁)`-bi-Lipschitz. -/
theorem biLipschitzWith_symm_euclidean (hF : BiLipschitzWith K₁ K₂ F) :
    BiLipschitzWith K₂ K₁ (biLipschitzWith_toEquivEuclidean hF).symm :=
  (biLipschitzWith_toEquivEuclidean hF).biLipschitzWith_symm hF
/-- Bundles a globally bi-Lipschitz self-map of `EuclideanSpace ℝ (Fin d)` as a homeomorphism. -/
noncomputable def biLipschitzWith_toHomeomorphEuclidean (hF : BiLipschitzWith K₁ K₂ F) :
    EuclideanSpace ℝ (Fin d) ≃ₜ EuclideanSpace ℝ (Fin d) where
  toEquiv := biLipschitzWith_toEquivEuclidean hF
  continuous_toFun := hF.continuous
  continuous_invFun := (biLipschitzWith_symm_euclidean hF).continuous
@[simp] theorem biLipschitzWith_toHomeomorphEuclidean_apply (hF : BiLipschitzWith K₁ K₂ F)
    (x : EuclideanSpace ℝ (Fin d)) : biLipschitzWith_toHomeomorphEuclidean hF x = F x := rfl
@[simp] theorem biLipschitzWith_toHomeomorphEuclidean_toEquiv
    (hF : BiLipschitzWith K₁ K₂ F) :
    (biLipschitzWith_toHomeomorphEuclidean hF).toEquiv = biLipschitzWith_toEquivEuclidean hF := rfl
@[simp] theorem biLipschitzWith_toHomeomorphEuclidean_symm_apply
    (hF : BiLipschitzWith K₁ K₂ F) (y : EuclideanSpace ℝ (Fin d)) :
    (biLipschitzWith_toHomeomorphEuclidean hF).symm y =
      (biLipschitzWith_toEquivEuclidean hF).symm y := rfl
/-- Left composition of a subset bi-Lipschitz map with a globally bi-Lipschitz map. -/
theorem biLipschitzWith_biLipschitzOnWith_comp {α β γ : Type*} [PseudoEMetricSpace α]
    [PseudoEMetricSpace β] [PseudoEMetricSpace γ] {K₁ K₂ L₁ L₂ : ℝ≥0} {f : α → β} {g : β → γ}
    {s : Set α} (hg : BiLipschitzWith L₁ L₂ g) (hf : BiLipschitzOnWith K₁ K₂ f s) :
    BiLipschitzOnWith (K₁ * L₁) (L₂ * K₂) (g ∘ f) s :=
  hg.biLipschitzOnWith.comp hf (Set.mapsTo_univ f s)
/-- Right composition of a subset bi-Lipschitz map with a globally bi-Lipschitz map. -/
theorem biLipschitzOnWith_comp_biLipschitzWith {α β γ : Type*} [PseudoEMetricSpace α]
    [PseudoEMetricSpace β] [PseudoEMetricSpace γ] {K₁ K₂ L₁ L₂ : ℝ≥0} {f : α → β} {g : β → γ}
    {s : Set α} {t : Set β} (hg : BiLipschitzOnWith L₁ L₂ g t) (hf : BiLipschitzWith K₁ K₂ f)
    (hmaps : Set.MapsTo f s t) : BiLipschitzOnWith (K₁ * L₁) (L₂ * K₂) (g ∘ f) s :=
  hg.comp hf.biLipschitzOnWith hmaps
/-- Inverse symmetry for `BiLipschitzOnWith` along an equivalence `e : α ≃ β`. -/
theorem equiv_biLipschitzOnWith_symm_iff {α β : Type*} [PseudoEMetricSpace α]
    [PseudoEMetricSpace β] {K₁ K₂ : ℝ≥0} (e : α ≃ β) {s : Set α} :
    BiLipschitzOnWith K₂ K₁ e.symm (e '' s) ↔ BiLipschitzOnWith K₁ K₂ e s := by
  refine ⟨fun h ↦ ⟨fun x hx y hy ↦ ?_, fun x hx y hy ↦ ?_⟩, fun h ↦ ⟨?_, ?_⟩⟩
  · simpa using h.2 ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
  · simpa using h.1 ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩; simpa using h.2 hx hy
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩; simpa using h.1 hx hy

end GlobalBiLipschitz

section TubeNeighborhoods

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Parametric characterization of the open `r`-thickening of `segment ℝ x y`. -/
theorem mem_thickening_segment_iff {x y z : E} {r : ℝ} :
    z ∈ Metric.thickening r (segment ℝ x y) ↔
      ∃ t ∈ Set.Icc (0 : ℝ) 1, dist z ((1 - t) • x + t • y) < r := by
  rw [Metric.mem_thickening_iff, segment_eq_image]
  exact ⟨by rintro ⟨_, ⟨t, ht, rfl⟩, hd⟩; exact ⟨t, ht, hd⟩,
    by rintro ⟨t, ht, hd⟩; exact ⟨(1 - t) • x + t • y, ⟨t, ht, rfl⟩, hd⟩⟩
/-- For `0 < r`, the left endpoint `x` belongs to `Metric.thickening r (segment ℝ x y)`. -/
theorem left_mem_thickening_segment {x y : E} {r : ℝ} (hr : 0 < r) :
    x ∈ Metric.thickening r (segment ℝ x y) :=
  Metric.mem_thickening_iff.mpr ⟨x, left_mem_segment ℝ x y, by simpa using hr⟩
/-- For `0 < r`, the right endpoint `y` belongs to `Metric.thickening r (segment ℝ x y)`. -/
theorem right_mem_thickening_segment {x y : E} {r : ℝ} (hr : 0 < r) :
    y ∈ Metric.thickening r (segment ℝ x y) :=
  Metric.mem_thickening_iff.mpr ⟨y, right_mem_segment ℝ x y, by simpa using hr⟩

end TubeNeighborhoods

section Components

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- Two points `x, y` lie in the same connected component of a subset `U` of a topological space. -/
def SameComponentIn (U : Set X) (x y : X) : Prop := x ∈ U ∧ y ∈ U ∧ y ∈ connectedComponentIn U x
theorem sameComponentIn_def (U : Set X) (x y : X) :
    SameComponentIn U x y = (x ∈ U ∧ y ∈ U ∧ y ∈ connectedComponentIn U x) := rfl
theorem sameComponentIn_iff {U : Set X} {x y : X} :
    SameComponentIn U x y ↔ x ∈ U ∧ y ∈ U ∧ y ∈ connectedComponentIn U x := Iff.rfl
/-- Reflexivity of `SameComponentIn` for points of `U`. -/
theorem SameComponentIn.refl {U : Set X} {x : X} (hx : x ∈ U) : SameComponentIn U x x :=
  ⟨hx, hx, mem_connectedComponentIn hx⟩
/-- Symmetry of `SameComponentIn`. -/
theorem SameComponentIn.symm {U : Set X} {x y : X} (h : SameComponentIn U x y) :
    SameComponentIn U y x :=
  ⟨h.2.1, h.1, (connectedComponentIn_eq h.2.2).symm ▸ mem_connectedComponentIn h.1⟩
/-- Transitivity of `SameComponentIn`. -/
theorem SameComponentIn.trans {U : Set X} {x y z : X} (hxy : SameComponentIn U x y)
    (hyz : SameComponentIn U y z) : SameComponentIn U x z :=
  ⟨hxy.1, hyz.2.1, connectedComponentIn_eq hxy.2.2 ▸ hyz.2.2⟩

private theorem sameComponentIn_image_of_continuous {f : X → Y} (hf : Continuous f)
    {U : Set X} {x y : X} (h : SameComponentIn U x y) : SameComponentIn (f '' U) (f x) (f y) :=
  ⟨⟨x, h.1, rfl⟩, ⟨y, h.2.1, rfl⟩,
    (isPreconnected_connectedComponentIn.image f hf.continuousOn).subset_connectedComponentIn
      ⟨x, mem_connectedComponentIn h.1, rfl⟩ (Set.image_mono (connectedComponentIn_subset U x))
      ⟨y, h.2.2, rfl⟩⟩

/-- A homeomorphism preserves and reflects `SameComponentIn` on images of subsets. -/
theorem homeomorph_sameComponentIn_image_iff (e : X ≃ₜ Y) {U : Set X} {x y : X} :
    SameComponentIn (e '' U) (e x) (e y) ↔ SameComponentIn U x y :=
  ⟨fun h ↦ by simpa [Set.image_image] using sameComponentIn_image_of_continuous e.symm.continuous h,
    sameComponentIn_image_of_continuous e.continuous⟩

/-- A homeomorphism preserves and reflects `SameComponentIn` on complements of images. -/
theorem homeomorph_sameComponentIn_compl_image_iff (e : X ≃ₜ Y) {H : Set X} {x y : X} :
    SameComponentIn (e '' H)ᶜ (e x) (e y) ↔ SameComponentIn Hᶜ x y := by
  rw [← Set.image_compl_eq e.bijective]; exact homeomorph_sameComponentIn_image_iff e

private theorem convex_horizSlice_of_convex {d : ℕ} (hd : 0 < d) {S : Set ℝ} (hS : Convex ℝ S) :
    Convex ℝ (horizSlice hd S) := fun _ hx _ hy _ _ ha hb hab ↦ hS hx hy ha hb hab

/-- Two points in `ℝ^d \ (ℝ^{d-1} × {h})` lie in the same connected component if and only if
their last coordinates lie on the same strict side of `h`. -/
theorem sameComponentIn_compl_horizSlice_singleton_iff {d : ℕ} (hd : 0 < d) (h : ℝ)
    (x y : EuclideanSpace ℝ (Fin d)) :
    SameComponentIn (horizSlice hd {h})ᶜ x y ↔
      (lastCoord hd x < h ∧ lastCoord hd y < h) ∨
        (h < lastCoord hd x ∧ h < lastCoord hd y) := by
  let U := (horizSlice hd {h})ᶜ
  let L := horizSlice hd (Set.Iio h)
  let R := horizSlice hd (Set.Ioi h)
  have hL_sub : L ⊆ U := fun _ hz heq ↦ (ne_of_lt hz) heq
  have hR_sub : R ⊆ U := fun _ hz heq ↦ (ne_of_gt hz) heq
  have hdisj : Disjoint L R := Set.disjoint_left.mpr fun _ hzL hzR ↦ lt_asymm hzL hzR
  refine ⟨fun hcomp ↦ ?_, ?_⟩
  · have hsub : connectedComponentIn U x ⊆ L ∪ R :=
      (connectedComponentIn_subset U x).trans fun _ hz ↦ lt_or_gt_of_ne hz
    rcases lt_or_gt_of_ne hcomp.1 with hxL | hxR
    · refine Or.inl ⟨hxL, (lt_or_gt_of_ne hcomp.2.1).resolve_right fun hyR ↦ ?_⟩
      obtain ⟨_, -, hzL, hzR⟩ := isPreconnected_connectedComponentIn L R
        (isOpen_horizSlice hd isOpen_Iio) (isOpen_horizSlice hd isOpen_Ioi) hsub
        ⟨x, mem_connectedComponentIn hcomp.1, hxL⟩ ⟨y, hcomp.2.2, hyR⟩
      exact Set.disjoint_left.mp hdisj hzL hzR
    · refine Or.inr ⟨hxR, (lt_or_gt_of_ne hcomp.2.1).resolve_left fun hyL ↦ ?_⟩
      obtain ⟨_, -, hzL, hzR⟩ := isPreconnected_connectedComponentIn L R
        (isOpen_horizSlice hd isOpen_Iio) (isOpen_horizSlice hd isOpen_Ioi) hsub
        ⟨y, hcomp.2.2, hyL⟩ ⟨x, mem_connectedComponentIn hcomp.1, hxR⟩
      exact Set.disjoint_left.mp hdisj hzL hzR
  · rintro (⟨hxL, hyL⟩ | ⟨hxR, hyR⟩)
    · exact ⟨hL_sub hxL, hL_sub hyL,
        (convex_horizSlice_of_convex hd (convex_Iio h)).isPreconnected.subset_connectedComponentIn
          hxL hL_sub hyL⟩
    · exact ⟨hR_sub hxR, hR_sub hyR,
        (convex_horizSlice_of_convex hd (convex_Ioi h)).isPreconnected.subset_connectedComponentIn
          hxR hR_sub hyR⟩

end Components

section Conjectures

/-- The hyperplane-extension property at dimension `d ≥ 2` for constants `L < K` and `L < J`. -/
def HasHyperplaneExtensionWith (d : ℕ) (hd : 2 ≤ d) (L K J : ℝ≥0) : Prop :=
  L < K ∧ L < J ∧ ∀ f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d),
    BiLipschitzOnWith L L f (euclideanIntLattice d) →
    ∃ G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d), BiLipschitzWith K K G ∧
      (let H := horizSlice (by omega : 0 < d) {((1 : ℝ) / 2)}
       let F := fun x ↦
         @ite _ (x ∈ euclideanIntLattice d) (Classical.propDecidable _) (f x) (G x)
       BiLipschitzOnWith J J F (euclideanIntLattice d ∪ H) ∧
         ∀ x ∈ euclideanIntLattice d, ∀ y ∈ euclideanIntLattice d,
           SameComponentIn Hᶜ x y ↔ SameComponentIn (F '' H)ᶜ (f x) (f y))
theorem hasHyperplaneExtensionWith_def (d : ℕ) (hd : 2 ≤ d) (L K J : ℝ≥0) :
    HasHyperplaneExtensionWith d hd L K J =
      (L < K ∧ L < J ∧ ∀ f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d),
        BiLipschitzOnWith L L f (euclideanIntLattice d) →
        ∃ G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d), BiLipschitzWith K K G ∧
          (let H := horizSlice (by omega : 0 < d) {((1 : ℝ) / 2)}
           let F := fun x ↦
             @ite _ (x ∈ euclideanIntLattice d) (Classical.propDecidable _) (f x) (G x)
           BiLipschitzOnWith J J F (euclideanIntLattice d ∪ H) ∧
             ∀ x ∈ euclideanIntLattice d, ∀ y ∈ euclideanIntLattice d,
               SameComponentIn Hᶜ x y ↔ SameComponentIn (F '' H)ᶜ (f x) (f y))) := rfl
theorem hasHyperplaneExtensionWith_iff {d : ℕ} {hd : 2 ≤ d} {L K J : ℝ≥0} :
    HasHyperplaneExtensionWith d hd L K J ↔
      L < K ∧ L < J ∧ ∀ f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d),
        BiLipschitzOnWith L L f (euclideanIntLattice d) →
        ∃ G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d), BiLipschitzWith K K G ∧
          (let H := horizSlice (by omega : 0 < d) {((1 : ℝ) / 2)}
           let F := fun x ↦
             @ite _ (x ∈ euclideanIntLattice d) (Classical.propDecidable _) (f x) (G x)
           BiLipschitzOnWith J J F (euclideanIntLattice d ∪ H) ∧
             ∀ x ∈ euclideanIntLattice d, ∀ y ∈ euclideanIntLattice d,
               SameComponentIn Hᶜ x y ↔ SameComponentIn (F '' H)ᶜ (f x) (f y)) := Iff.rfl

/-- The hyperplane-extension conjecture of Dymond and Kaluža (`arXiv:2507.22007`): for `d ≥ 2` and
`L ≥ 1` there exist `K > L` and `J > L` depending only on `d, L` yielding a separating
`(K, J)`-bilipschitz hyperplane extension for every `L`-bilipschitz map on `ℤ^d`. -/
def HyperplaneExtensionConjecture (d : ℕ) (hd : 2 ≤ d) : Prop :=
  ∀ L : ℝ≥0, 1 ≤ L → ∃ K J : ℝ≥0, HasHyperplaneExtensionWith d hd L K J
theorem hyperplaneExtensionConjecture_def (d : ℕ) (hd : 2 ≤ d) :
    HyperplaneExtensionConjecture d hd =
      (∀ L : ℝ≥0, 1 ≤ L → ∃ K J : ℝ≥0, HasHyperplaneExtensionWith d hd L K J) := rfl
theorem hyperplaneExtensionConjecture_iff {d : ℕ} {hd : 2 ≤ d} :
    HyperplaneExtensionConjecture d hd ↔
      ∀ L : ℝ≥0, 1 ≤ L → ∃ K J : ℝ≥0, HasHyperplaneExtensionWith d hd L K J := Iff.rfl

/-- The two-hyperplane extension property at dimension `d ≥ 2` for constants `L, M` and `C ≥ 1`. -/
def HasTwoHyperplaneExtensionWith (d : ℕ) (hd : 2 ≤ d) (L M C : ℝ≥0) : Prop :=
  1 ≤ C ∧ ∀ G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d), BiLipschitzWith L L G →
    (let H₀ := horizSlice (by omega : 0 < d) {(0 : ℝ)}
     let H₁ := horizSlice (by omega : 0 < d) {(1 : ℝ)}
     let ψ :=
       fun x ↦ @ite _ (lastCoord (by omega : 0 < d) x = 0) (Classical.propDecidable _) x (G x)
     BiLipschitzOnWith M M ψ (H₀ ∪ H₁) →
     ∃ Ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d),
       BiLipschitzWith C C Ψ ∧ Set.EqOn Ψ ψ (H₀ ∪ H₁))
theorem hasTwoHyperplaneExtensionWith_def (d : ℕ) (hd : 2 ≤ d) (L M C : ℝ≥0) :
    HasTwoHyperplaneExtensionWith d hd L M C =
      (1 ≤ C ∧ ∀ G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d), BiLipschitzWith L L G →
        (let H₀ := horizSlice (by omega : 0 < d) {(0 : ℝ)}
         let H₁ := horizSlice (by omega : 0 < d) {(1 : ℝ)}
         let ψ := fun x ↦
           @ite _ (lastCoord (by omega : 0 < d) x = 0) (Classical.propDecidable _) x (G x)
         BiLipschitzOnWith M M ψ (H₀ ∪ H₁) →
         ∃ Ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d),
           BiLipschitzWith C C Ψ ∧ Set.EqOn Ψ ψ (H₀ ∪ H₁))) := rfl
theorem hasTwoHyperplaneExtensionWith_iff {d : ℕ} {hd : 2 ≤ d} {L M C : ℝ≥0} :
    HasTwoHyperplaneExtensionWith d hd L M C ↔
      1 ≤ C ∧ ∀ G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d), BiLipschitzWith L L G →
        (let H₀ := horizSlice (by omega : 0 < d) {(0 : ℝ)}
         let H₁ := horizSlice (by omega : 0 < d) {(1 : ℝ)}
         let ψ := fun x ↦
           @ite _ (lastCoord (by omega : 0 < d) x = 0) (Classical.propDecidable _) x (G x)
         BiLipschitzOnWith M M ψ (H₀ ∪ H₁) →
         ∃ Ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d),
           BiLipschitzWith C C Ψ ∧ Set.EqOn Ψ ψ (H₀ ∪ H₁)) := Iff.rfl

/-- The two-hyperplane extension conjecture of Dymond and Kaluža (`arXiv:2507.22007`): for `d ≥ 2`
and `L, M ≥ 1` there exists `C ≥ 1` depending only on `d, L, M` extending every `M`-bilipschitz
amalgamation of the identity on `ℝ^{d-1} × {0}` and an `L`-bilipschitz map `G` on `ℝ^{d-1} × {1}`
to a `C`-bilipschitz self-map of `ℝ^d`. -/
def TwoHyperplaneExtensionConjecture (d : ℕ) (hd : 2 ≤ d) : Prop :=
  ∀ L M : ℝ≥0, 1 ≤ L → 1 ≤ M → ∃ C : ℝ≥0, HasTwoHyperplaneExtensionWith d hd L M C
theorem twoHyperplaneExtensionConjecture_def (d : ℕ) (hd : 2 ≤ d) :
    TwoHyperplaneExtensionConjecture d hd =
      (∀ L M : ℝ≥0, 1 ≤ L → 1 ≤ M → ∃ C : ℝ≥0, HasTwoHyperplaneExtensionWith d hd L M C) := rfl
theorem twoHyperplaneExtensionConjecture_iff {d : ℕ} {hd : 2 ≤ d} :
    TwoHyperplaneExtensionConjecture d hd ↔
      ∀ L M : ℝ≥0, 1 ≤ L → 1 ≤ M → ∃ C : ℝ≥0, HasTwoHyperplaneExtensionWith d hd L M C := Iff.rfl

end Conjectures

end Papers.arxiv_2507_22007
