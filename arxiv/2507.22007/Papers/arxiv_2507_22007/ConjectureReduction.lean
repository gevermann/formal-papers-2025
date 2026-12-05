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

import Papers.arxiv_2507_22007.Gluing
import Papers.arxiv_2507_22007.WellSeparating
import Papers.arxiv_2507_22007.ChannelThreading
import Mathlib.Algebra.Order.Floor.Ring

/-!
# Reduction of the Bi-Lipschitz Extension Problem to Hyperplane Conjectures

This module formalizes Theorem `\label{thm:conjectures_imply_full_solution}` from Dymond and
Kaluža (*Extending Bilipschitz Mappings between Separated Nets*, `arXiv:2507.22007`), reducing
global bi-Lipschitz extendability from `ℤ^d` to `ℝ^d` (`d ≥ 2`) to the single-hyperplane and
two-hyperplane extension conjectures (`HyperplaneExtensionConjecture` and
`TwoHyperplaneExtensionConjecture`).

Given quantitative witnesses `HasHyperplaneExtensionWith d hd L K J` and
`HasTwoHyperplaneExtensionWith d hd (K ^ 2) (K ^ 2) C`, we construct shifted single-hyperplane
extensions at vertical period `T = ⌈K √d (1 + J L) / (K - L)⌉`, amalgamate them via
`far_apart_bilipschitz`, separate the resulting slab regions `V i` via `well_separating`, fill
each slab via reflection-rescaling and `HasTwoHyperplaneExtensionWith`, glue across all slabs via
`gluing`, and finish with `bil_ext_equiv_quant`.

## Main declarations

- `Papers.arxiv_2507_22007.conjectures_imply_full_solution_quant`: quantitative reduction under
  the ordering hypothesis `K ≤ J` required by `far_apart_bilipschitz`.
- `Papers.arxiv_2507_22007.conjectures_imply_full_solution_quant_max`: quantitative reduction
  for arbitrary `(K, J)` witnesses of `HasHyperplaneExtensionWith`, replacing `J` with `max K J`.
- `Papers.arxiv_2507_22007.conjectures_imply_full_solution_quant_exists`: existential
  quantitative reduction yielding conjecture constants `(K, J, C)` (`K ≤ J`) meeting the exact
  Theorem `\label{thm:conjectures_imply_full_solution}` bound.
- `Papers.arxiv_2507_22007.conjectures_imply_full_solution`: qualitative equivalence between
  global bi-Lipschitz extension from `ℤ^d` and `HyperplaneExtensionConjecture`, assuming
  `TwoHyperplaneExtensionConjecture`.
- `Papers.arxiv_2507_22007.far_apart_bilipschitz_without_K_le_J_counterexample`: compiling
  counterexample showing the Lemma `\label{lemma:far_apart_bilipschitz}` step invoked in the proof
  of `\label{thm:conjectures_imply_full_solution}` fails when `J < K`.
- `Papers.arxiv_2507_22007.nonvacuous_bil_ext_witness`: non-vacuity witness showing the dilation
  `x ↦ (2 : ℝ) • x` on `ℝ^2` satisfies the periodic-hyperplane hypotheses of `bil_ext_equiv`.

## Source correspondence

- `ddim_p.tex` (`arXiv:2507.22007`):
  - `\label{thm:conjectures_imply_full_solution}`:
    `conjectures_imply_full_solution_quant`, `conjectures_imply_full_solution_quant_max`,
    `conjectures_imply_full_solution_quant_exists`, `conjectures_imply_full_solution`,
    `far_apart_bilipschitz_without_K_le_J_counterexample`.

## Formalization Notes

See `README.md#formalization-notes` (Item 4): `\label{conj1}` (`ddim_p.tex:288`) assumes only
`K > L` and `J > L` without `K ≤ J`, whereas the proof of
`\label{thm:conjectures_imply_full_solution}` (`ddim_p.tex:967–973`) applies
`\label{lemma:far_apart_bilipschitz}` (`ddim_p.tex:918`, which requires `1 ≤ L < K ≤ J`) directly
to `(K, J)`. As verified by `far_apart_bilipschitz_without_K_le_J_counterexample`, that gluing step
can fail when `J < K`; repairing it adds `K ≤ J` (`conjectures_imply_full_solution_quant`),
substitutes `max K J` for arbitrary `(K, J)` (`conjectures_imply_full_solution_quant_max`), or
enlarges `J` to `max K J` existentially (`conjectures_imply_full_solution_quant_exists`).
-/

public section

open CoarseSpace (euclideanIntLattice)
open Filter Function Metric Set Topology
open scoped NNReal

namespace Papers.arxiv_2507_22007

section CoordinateTransforms

private def vertShift {d : ℕ} (hd : 0 < d) (s : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  pairLast hd (horizProj x) (lastCoord hd x + s)

private lemma vertShift_neg_cancel {d : ℕ} (hd : 0 < d) (s : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : vertShift hd (-s) (vertShift hd s x) = x := by
  simp [vertShift]

private lemma vertShift_add_neg_cancel {d : ℕ} (hd : 0 < d) (s : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : vertShift hd s (vertShift hd (-s) x) = x := by
  simp [vertShift]

private lemma lastCoord_vertShift {d : ℕ} (hd : 0 < d) (s : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : lastCoord hd (vertShift hd s x) = lastCoord hd x + s := by
  simp [vertShift]

private lemma vertShift_isometry {d : ℕ} (hd : 0 < d) (s : ℝ) : Isometry (vertShift hd s) :=
  Isometry.of_dist_eq fun x y ↦ by
    have hsq : dist (vertShift hd s x) (vertShift hd s y) ^ 2 = dist x y ^ 2 := by
      dsimp [vertShift]
      rw [dist_pairLast_sq, dist_sq_eq_horizProj_add_lastCoord hd x y]
      ring
    nlinarith [dist_nonneg (x := vertShift hd s x) (y := vertShift hd s y),
      dist_nonneg (x := x) (y := y)]

private def vertShiftHomeo {d : ℕ} (hd : 0 < d) (s : ℝ) :
    EuclideanSpace ℝ (Fin d) ≃ₜ EuclideanSpace ℝ (Fin d) where
  toFun := vertShift hd s
  invFun := vertShift hd (-s)
  left_inv := vertShift_neg_cancel hd s
  right_inv := vertShift_add_neg_cancel hd s
  continuous_toFun := (vertShift_isometry hd s).continuous
  continuous_invFun := (vertShift_isometry hd (-s)).continuous

private lemma vertShift_mem_intLattice_iff {d : ℕ} (hd : 0 < d) (m : ℤ)
    (x : EuclideanSpace ℝ (Fin d)) :
    vertShift hd (m : ℝ) x ∈ euclideanIntLattice d ↔ x ∈ euclideanIntLattice d := by
  have h1 : vertShift hd (m : ℝ) x ∈ euclideanIntLattice d ↔
      horizProj x ∈ euclideanIntLattice (d - 1) ∧ ∃ n : ℤ, lastCoord hd x + (m : ℝ) = (n : ℝ) := by
    simpa [vertShift] using pairLast_mem_intLattice_iff hd (horizProj x) (lastCoord hd x + m)
  have h2 : x ∈ euclideanIntLattice d ↔
      horizProj x ∈ euclideanIntLattice (d - 1) ∧ ∃ n : ℤ, lastCoord hd x = (n : ℝ) := by
    conv_lhs => rw [← pairLast_horizProj_lastCoord hd x]
    exact pairLast_mem_intLattice_iff hd (horizProj x) (lastCoord hd x)
  rw [h1, h2]
  refine and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · rintro ⟨n, hn⟩
    refine ⟨n - m, ?_⟩
    push_cast
    linarith
  · rintro ⟨n, hn⟩
    refine ⟨n + m, ?_⟩
    push_cast
    linarith

private lemma vertShift_image_horizSlice {d : ℕ} (hd : 0 < d) (s c : ℝ) :
    vertShift hd s '' horizSlice hd {c} = horizSlice hd {c + s} := by
  ext y
  refine ⟨?_, ?_⟩
  · rintro ⟨x, hx, rfl⟩
    have hx' : lastCoord hd x = c := hx
    simp only [mem_horizSlice_iff, mem_singleton_iff, lastCoord_vertShift, hx']
  · intro hy
    have hy' : lastCoord hd y = c + s := hy
    refine ⟨vertShift hd (-s) y, ?_, vertShift_add_neg_cancel hd s y⟩
    simp only [mem_horizSlice_iff, mem_singleton_iff, lastCoord_vertShift, hy']
    ring

private noncomputable def slabReflect {d : ℕ} (hd : 0 < d) (T : ℕ) (i : ℤ)
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  pairLast hd ((T : ℝ) • horizProj x) ((T : ℝ) * i + 1 / 2 - (T : ℝ) * lastCoord hd x)

private noncomputable def slabReflectInv {d : ℕ} (hd : 0 < d) (T : ℕ) (i : ℤ)
    (y : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  pairLast hd ((T : ℝ)⁻¹ • horizProj y) (((T : ℝ) * i + 1 / 2 - lastCoord hd y) / (T : ℝ))

private lemma slabReflectInv_slabReflect {d T : ℕ} (hd : 0 < d) (hT : 1 ≤ T) (i : ℤ)
    (x : EuclideanSpace ℝ (Fin d)) :
    slabReflectInv hd T i (slabReflect hd T i x) = x := by
  have hT_ne : (T : ℝ) ≠ 0 := (Nat.cast_pos.mpr hT).ne'
  dsimp [slabReflect, slabReflectInv]
  rw [horizProj_pairLast, lastCoord_pairLast, inv_smul_smul₀ hT_ne]
  have hlast : ((T : ℝ) * i + 1 / 2 - ((T : ℝ) * i + 1 / 2 - (T : ℝ) * lastCoord hd x)) /
      (T : ℝ) = lastCoord hd x := by
    field_simp
    ring
  rw [hlast, pairLast_horizProj_lastCoord]

private lemma slabReflect_slabReflectInv {d T : ℕ} (hd : 0 < d) (hT : 1 ≤ T) (i : ℤ)
    (y : EuclideanSpace ℝ (Fin d)) :
    slabReflect hd T i (slabReflectInv hd T i y) = y := by
  have hT_ne : (T : ℝ) ≠ 0 := (Nat.cast_pos.mpr hT).ne'
  dsimp [slabReflect, slabReflectInv]
  rw [horizProj_pairLast, lastCoord_pairLast, smul_inv_smul₀ hT_ne]
  have hlast : (T : ℝ) * i + 1 / 2 -
      (T : ℝ) * (((T : ℝ) * i + 1 / 2 - lastCoord hd y) / (T : ℝ)) = lastCoord hd y := by
    field_simp
    ring
  rw [hlast, pairLast_horizProj_lastCoord]

private lemma lastCoord_slabReflect {d T : ℕ} (hd : 0 < d) (i : ℤ)
    (x : EuclideanSpace ℝ (Fin d)) :
    lastCoord hd (slabReflect hd T i x) =
      (T : ℝ) * i + 1 / 2 - (T : ℝ) * lastCoord hd x := by
  simp [slabReflect]

private lemma lastCoord_slabReflectInv {d T : ℕ} (hd : 0 < d) (i : ℤ)
    (y : EuclideanSpace ℝ (Fin d)) :
    lastCoord hd (slabReflectInv hd T i y) =
      ((T : ℝ) * i + 1 / 2 - lastCoord hd y) / (T : ℝ) := by
  simp [slabReflectInv]

private lemma dist_slabReflect {d T : ℕ} (hd : 0 < d) (hT : 1 ≤ T) (i : ℤ)
    (x y : EuclideanSpace ℝ (Fin d)) :
    dist (slabReflect hd T i x) (slabReflect hd T i y) = (T : ℝ) * dist x y := by
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  have hsq :
      dist (slabReflect hd T i x) (slabReflect hd T i y) ^ 2 = ((T : ℝ) * dist x y) ^ 2 := by
    dsimp [slabReflect]
    rw [dist_pairLast_sq, dist_smul₀, Real.norm_eq_abs, abs_of_pos hT_pos,
      mul_pow, mul_pow, dist_sq_eq_horizProj_add_lastCoord hd x y]
    ring
  nlinarith [dist_nonneg (x := slabReflect hd T i x) (y := slabReflect hd T i y),
    dist_nonneg (x := x) (y := y), mul_nonneg hT_pos.le (dist_nonneg (x := x) (y := y))]

private lemma dist_slabReflectInv {d T : ℕ} (hd : 0 < d) (hT : 1 ≤ T) (i : ℤ)
    (u v : EuclideanSpace ℝ (Fin d)) :
    dist (slabReflectInv hd T i u) (slabReflectInv hd T i v) = (T : ℝ)⁻¹ * dist u v := by
  have hT_ne : (T : ℝ) ≠ 0 := (Nat.cast_pos.mpr hT).ne'
  have h := dist_slabReflect hd hT i (slabReflectInv hd T i u) (slabReflectInv hd T i v)
  rw [slabReflect_slabReflectInv hd hT i u, slabReflect_slabReflectInv hd hT i v] at h
  calc dist (slabReflectInv hd T i u) (slabReflectInv hd T i v)
    _ = (T : ℝ)⁻¹ * ((T : ℝ) * dist (slabReflectInv hd T i u) (slabReflectInv hd T i v)) := by
      field_simp
    _ = (T : ℝ)⁻¹ * dist u v := by rw [← h]

private lemma biLipschitzOnWith_conj_slabReflect {d T : ℕ} (hd : 0 < d) (hT : 1 ≤ T) (i : ℤ)
    {M₁ M₂ : ℝ≥0} {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {s t : Set (EuclideanSpace ℝ (Fin d))} (hg : BiLipschitzOnWith M₁ M₂ g t)
    (hmaps : Set.MapsTo (slabReflect hd T i) s t) :
    BiLipschitzOnWith M₁ M₂ (slabReflectInv hd T i ∘ g ∘ slabReflect hd T i) s := by
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  have hT_ne : (T : ℝ) ≠ 0 := hT_pos.ne'
  refine biLipschitzOnWith_iff_dist.mpr fun x hx y hy ↦ ?_
  obtain ⟨hlo, hhi⟩ := biLipschitzOnWith_iff_dist.mp hg (slabReflect hd T i x) (hmaps hx)
    (slabReflect hd T i y) (hmaps hy)
  dsimp only [Function.comp_apply]
  rw [dist_slabReflectInv hd hT i]
  constructor
  · calc dist x y = (T : ℝ)⁻¹ * ((T : ℝ) * dist x y) := by field_simp
      _ = (T : ℝ)⁻¹ * dist (slabReflect hd T i x) (slabReflect hd T i y) := by
        rw [dist_slabReflect hd hT i]
      _ ≤ (T : ℝ)⁻¹ * ((M₁ : ℝ) * dist (g (slabReflect hd T i x)) (g (slabReflect hd T i y))) :=
        mul_le_mul_of_nonneg_left hlo (inv_nonneg.mpr hT_pos.le)
      _ = (M₁ : ℝ) *
            ((T : ℝ)⁻¹ * dist (g (slabReflect hd T i x)) (g (slabReflect hd T i y))) := by
        ring
  · calc (T : ℝ)⁻¹ * dist (g (slabReflect hd T i x)) (g (slabReflect hd T i y))
      _ ≤ (T : ℝ)⁻¹ * ((M₂ : ℝ) * dist (slabReflect hd T i x) (slabReflect hd T i y)) :=
        mul_le_mul_of_nonneg_left hhi (inv_nonneg.mpr hT_pos.le)
      _ = (M₂ : ℝ) * ((T : ℝ)⁻¹ * ((T : ℝ) * dist x y)) := by
        rw [dist_slabReflect hd hT i]
        ring
      _ = (M₂ : ℝ) * dist x y := by field_simp

private lemma biLipschitzWith_conj_slabReflect {d T : ℕ} (hd : 0 < d) (hT : 1 ≤ T) (i : ℤ)
    {M₁ M₂ : ℝ≥0} {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hg : BiLipschitzWith M₁ M₂ g) :
    BiLipschitzWith M₁ M₂ (slabReflectInv hd T i ∘ g ∘ slabReflect hd T i) :=
  biLipschitzOnWith_univ.mp
    (biLipschitzOnWith_conj_slabReflect hd hT i hg.biLipschitzOnWith (Set.mapsTo_univ _ _))

private lemma biLipschitzWith_conj_slabReflectInv {d T : ℕ} (hd : 0 < d) (hT : 1 ≤ T) (i : ℤ)
    {M₁ M₂ : ℝ≥0} {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hg : BiLipschitzWith M₁ M₂ g) :
    BiLipschitzWith M₁ M₂ (slabReflect hd T i ∘ g ∘ slabReflectInv hd T i) := by
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  have hT_ne : (T : ℝ) ≠ 0 := hT_pos.ne'
  refine biLipschitzWith_iff_dist.mpr fun x y ↦ ?_
  obtain ⟨hlo, hhi⟩ := biLipschitzWith_iff_dist.mp hg (slabReflectInv hd T i x)
    (slabReflectInv hd T i y)
  dsimp only [Function.comp_apply]
  rw [dist_slabReflect hd hT i]
  constructor
  · calc dist x y = (T : ℝ) * ((T : ℝ)⁻¹ * dist x y) := by field_simp
      _ = (T : ℝ) * dist (slabReflectInv hd T i x) (slabReflectInv hd T i y) := by
        rw [dist_slabReflectInv hd hT i]
      _ ≤ (T : ℝ) * ((M₁ : ℝ) *
            dist (g (slabReflectInv hd T i x)) (g (slabReflectInv hd T i y))) :=
        mul_le_mul_of_nonneg_left hlo hT_pos.le
      _ = (M₁ : ℝ) * ((T : ℝ) *
            dist (g (slabReflectInv hd T i x)) (g (slabReflectInv hd T i y))) := by ring
  · calc (T : ℝ) * dist (g (slabReflectInv hd T i x)) (g (slabReflectInv hd T i y))
      _ ≤ (T : ℝ) * ((M₂ : ℝ) * dist (slabReflectInv hd T i x) (slabReflectInv hd T i y)) :=
        mul_le_mul_of_nonneg_left hhi hT_pos.le
      _ = (M₂ : ℝ) * ((T : ℝ) * ((T : ℝ)⁻¹ * dist x y)) := by
        rw [dist_slabReflectInv hd hT i]
        ring
      _ = (M₂ : ℝ) * dist x y := by field_simp

end CoordinateTransforms

section SlabHelpers

private lemma isConnected_horizSlice_Ioo {d : ℕ} (hd : 0 < d) {a b : ℝ} (hab : a < b) :
    _root_.IsConnected (horizSlice hd (Set.Ioo a b)) := by
  refine ⟨⟨pairLast hd 0 ((a + b) / 2), ?_⟩, ?_⟩
  · simp only [mem_horizSlice_iff, lastCoord_pairLast, Set.mem_Ioo]
    constructor <;> linarith
  · have hconv : Convex ℝ (horizSlice hd (Set.Ioo a b)) := fun x hx y hy c₁ c₂ hc₁ hc₂ hsum ↦ by
      simp only [mem_horizSlice_iff] at hx hy ⊢
      have hlast :
          lastCoord hd (c₁ • x + c₂ • y) = c₁ * lastCoord hd x + c₂ * lastCoord hd y := by
        simp [lastCoord_def]
      rw [hlast]
      exact (convex_Ioo a b) hx hy hc₁ hc₂ hsum
    exact hconv.isPreconnected

private lemma slab_partition_index {d T : ℕ} (hd : 0 < d) (hT : 1 ≤ T)
    (x : EuclideanSpace ℝ (Fin d)) :
    let k : ℤ := ⌊(lastCoord hd x - 1 / 2) / (T : ℝ)⌋ + 1
    lastCoord hd x ∈ Set.Icc ((T : ℝ) * ((k - 1 : ℤ) : ℝ) + 1 / 2) ((T : ℝ) * k + 1 / 2) := by
  intro k
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  have hfl_le : ((k - 1 : ℤ) : ℝ) ≤ (lastCoord hd x - 1 / 2) / (T : ℝ) := by
    have hk1 : k - 1 = ⌊(lastCoord hd x - 1 / 2) / (T : ℝ)⌋ := by omega
    rw [hk1]
    exact Int.floor_le _
  have hlt_fl : (lastCoord hd x - 1 / 2) / (T : ℝ) < (k : ℝ) := by
    dsimp [k]
    push_cast
    exact Int.lt_floor_add_one _
  have hlo : (T : ℝ) * ((k - 1 : ℤ) : ℝ) + 1 / 2 ≤ lastCoord hd x := by
    have hmul := (le_div_iff₀ hT_pos).mp hfl_le
    linarith
  have hhi : lastCoord hd x < (T : ℝ) * (k : ℝ) + 1 / 2 := by
    have hmul := (div_lt_iff₀ hT_pos).mp hlt_fl
    linarith
  exact ⟨hlo, hhi.le⟩

private lemma slab_Ioo_index_eq {d T : ℕ} (hd : 0 < d) (hT : 1 ≤ T) {k : ℤ}
    {x : EuclideanSpace ℝ (Fin d)}
    (hx : lastCoord hd x ∈ Set.Ioo ((T : ℝ) * ((k - 1 : ℤ) : ℝ) + 1 / 2) ((T : ℝ) * k + 1 / 2)) :
    x ∉ horizSlice hd (periodicGrid T) ∧ ⌊(lastCoord hd x - 1 / 2) / (T : ℝ)⌋ + 1 = k := by
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  have h1 : ((k - 1 : ℤ) : ℝ) < (lastCoord hd x - 1 / 2) / (T : ℝ) := by
    rw [lt_div_iff₀ hT_pos]
    linarith [hx.1]
  have h2 : (lastCoord hd x - 1 / 2) / (T : ℝ) < ((k - 1 : ℤ) : ℝ) + 1 := by
    rw [div_lt_iff₀ hT_pos]
    have hcast : ((k - 1 : ℤ) : ℝ) + 1 = (k : ℝ) := by push_cast; ring
    rw [hcast]
    linarith [hx.2]
  have hfl : ⌊(lastCoord hd x - 1 / 2) / (T : ℝ)⌋ = k - 1 :=
    Int.floor_eq_iff.mpr ⟨h1.le, h2⟩
  refine ⟨?_, by omega⟩
  rintro ⟨m, hm⟩
  have hm1 : ((k - 1 : ℤ) : ℝ) < (m : ℝ) := by
    have : (T : ℝ) * ((k - 1 : ℤ) : ℝ) < (T : ℝ) * (m : ℝ) := by linarith [hx.1, hm]
    exact (mul_lt_mul_iff_right₀ hT_pos).mp this
  have hm2 : (m : ℝ) < (k : ℝ) := by
    have : (T : ℝ) * (m : ℝ) < (T : ℝ) * (k : ℝ) := by linarith [hx.2, hm]
    exact (mul_lt_mul_iff_right₀ hT_pos).mp this
  have hm1' : k - 1 < m := by exact_mod_cast hm1
  have hm2' : m < k := by exact_mod_cast hm2
  omega

end SlabHelpers

section MainTheorems

/-- Quantitative reduction of global bi-Lipschitz extension on `ℤ^d` (`d ≥ 2`) to the
single-hyperplane and two-hyperplane extension hypotheses under the ordering hypothesis `K ≤ J`. -/
theorem conjectures_imply_full_solution_quant {d : ℕ} (hd : 2 ≤ d) {L K J C : ℝ≥0} (hL : 1 ≤ L)
    (hconj1 : HasHyperplaneExtensionWith d hd L K J) (hKJ : K ≤ J)
    (hconj2 : HasTwoHyperplaneExtensionWith d hd (K ^ 2) (K ^ 2) C) :
    ∃ P : ℝ≥0, 1 ≤ P ∧
      (P : ℝ) ≤ (d : ℝ) ^ (125 * d) * (J : ℝ) ^ (26 * d) * ((K : ℝ) * (C : ℝ)) ^ (27 * d) *
        ((K : ℝ) * Real.sqrt d * (1 + (J : ℝ) * L) / ((K : ℝ) - L) + 1) ^ (15 * d) ∧
      ∀ f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d),
        BiLipschitzOnWith L L f (euclideanIntLattice d) →
        ∃ F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d),
          BiLipschitzWith P P F ∧ Set.EqOn F f (euclideanIntLattice d) := by
  classical
  have hd0 : 0 < d := by omega
  obtain ⟨hLK, hLJ, hext1⟩ := hasHyperplaneExtensionWith_iff.mp hconj1
  obtain ⟨hC, hext2⟩ := hasTwoHyperplaneExtensionWith_iff.mp hconj2
  have hK1 : 1 ≤ K := hL.trans hLK.le
  have hJ1 : 1 ≤ J := hL.trans hLJ.le
  have hKC1 : 1 ≤ K * C := one_le_mul_of_one_le_of_one_le hK1 hC
  have hKL_pos : (0 : ℝ) < (K : ℝ) - L := sub_pos.mpr hLK
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast lt_of_lt_of_le one_pos hK1
  have hsqrt_pos : (0 : ℝ) < Real.sqrt d := Real.sqrt_pos.mpr (by positivity)
  let ratio : ℝ := (K : ℝ) * Real.sqrt d * (1 + (J : ℝ) * L) / ((K : ℝ) - L)
  have hratio_pos : 0 < ratio := by positivity
  let T : ℕ := Nat.ceil ratio
  have hT_ge1 : 1 ≤ T := Nat.succ_le_of_lt (Nat.ceil_pos.mpr hratio_pos)
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT_ge1
  have hT_ge : ratio ≤ (T : ℝ) := Nat.le_ceil ratio
  have hT_le : (T : ℝ) ≤ ratio + 1 := (Nat.ceil_lt_add_one hratio_pos.le).le
  let P : ℝ≥0 := Real.toNNReal ((d : ℝ) ^ (125 * d) * (J : ℝ) ^ (26 * d) *
    ((K : ℝ) * (C : ℝ)) ^ (27 * d) * (T : ℝ) ^ (15 * d))
  have hP_ge1 : 1 ≤ P := by
    have h1 : (1 : ℝ) ≤ (d : ℝ) ^ (125 * d) * (J : ℝ) ^ (26 * d) *
        ((K : ℝ) * (C : ℝ)) ^ (27 * d) * (T : ℝ) ^ (15 * d) := by
      have hd1 : (1 : ℝ) ≤ (d : ℝ) ^ (125 * d) :=
        one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ d))
      have hJ1' : (1 : ℝ) ≤ (J : ℝ) ^ (26 * d) := one_le_pow₀ (by exact_mod_cast hJ1)
      have hKC1' : (1 : ℝ) ≤ ((K : ℝ) * (C : ℝ)) ^ (27 * d) :=
        one_le_pow₀ (by exact_mod_cast hKC1)
      have hT1' : (1 : ℝ) ≤ (T : ℝ) ^ (15 * d) := one_le_pow₀ (by exact_mod_cast hT_ge1)
      exact one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hd1 hJ1') hKC1') hT1'
    change (1 : ℝ≥0) ≤ Real.toNNReal _
    rw [← Real.toNNReal_one]
    exact Real.toNNReal_le_toNNReal h1
  have hP_le : (P : ℝ) ≤ (d : ℝ) ^ (125 * d) * (J : ℝ) ^ (26 * d) *
      ((K : ℝ) * (C : ℝ)) ^ (27 * d) * (ratio + 1) ^ (15 * d) := by
    have hcoe : (P : ℝ) = (d : ℝ) ^ (125 * d) * (J : ℝ) ^ (26 * d) *
        ((K : ℝ) * (C : ℝ)) ^ (27 * d) * (T : ℝ) ^ (15 * d) :=
      Real.coe_toNNReal _ (by positivity)
    rw [hcoe]
    gcongr
  refine ⟨P, hP_ge1, hP_le, fun f hf ↦ ?_⟩
  let H_half : Set (EuclideanSpace ℝ (Fin d)) := horizSlice hd0 {((1 : ℝ) / 2)}
  let H : ℤ → Set (EuclideanSpace ℝ (Fin d)) :=
    fun i ↦ horizSlice hd0 {(T : ℝ) * i + 1 / 2}
  let sh : ℤ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun i ↦ vertShift hd0 ((T : ℝ) * i)
  let shInv : ℤ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun i ↦ vertShift hd0 (-((T : ℝ) * i))
  have hsh_int : ∀ i x, sh i x ∈ euclideanIntLattice d ↔ x ∈ euclideanIntLattice d := fun i x ↦ by
    simpa [sh] using vertShift_mem_intLattice_iff hd0 ((T : ℤ) * i) x
  have hshInv_int :
      ∀ i x, shInv i x ∈ euclideanIntLattice d ↔ x ∈ euclideanIntLattice d := fun i x ↦ by
    simpa [shInv] using vertShift_mem_intLattice_iff hd0 (-((T : ℤ) * i)) x
  have hsh_left : ∀ i x, shInv i (sh i x) = x := fun i x ↦
    vertShift_neg_cancel hd0 ((T : ℝ) * i) x
  have hsh_right : ∀ i x, sh i (shInv i x) = x := fun i x ↦
    vertShift_add_neg_cancel hd0 ((T : ℝ) * i) x
  have hsh_H : ∀ i : ℤ, ∀ x, x ∈ H_half ↔ sh i x ∈ H i := fun i x ↦ by
    simp only [H_half, H, mem_horizSlice_iff, mem_singleton_iff, sh, lastCoord_vertShift]
    constructor <;> intro h <;> linarith
  have hshInv_H : ∀ i : ℤ, ∀ x, x ∈ H i ↔ shInv i x ∈ H_half := fun i x ↦ by
    simp only [H_half, H, mem_horizSlice_iff, mem_singleton_iff, shInv, lastCoord_vertShift]
    constructor <;> intro h <;> linarith
  have hfi_bi : ∀ i : ℤ, BiLipschitzOnWith L L (f ∘ sh i) (euclideanIntLattice d) := fun i ↦ by
    have hcomp := biLipschitzOnWith_comp_biLipschitzWith hf
      (vertShift_isometry hd0 ((T : ℝ) * i)).biLipschitzWith
      (fun x hx ↦ (hsh_int i x).mpr hx)
    simpa only [one_mul, mul_one] using hcomp
  have hex_i : ∀ i : ℤ, ∃ G₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d),
      BiLipschitzWith K K G₀ ∧
      (let F₀ := fun x ↦ @ite _ (x ∈ euclideanIntLattice d) (Classical.propDecidable _)
        ((f ∘ sh i) x) (G₀ x)
       BiLipschitzOnWith J J F₀ (euclideanIntLattice d ∪ H_half) ∧
       ∀ x ∈ euclideanIntLattice d, ∀ y ∈ euclideanIntLattice d,
         SameComponentIn H_halfᶜ x y ↔ SameComponentIn (F₀ '' H_half)ᶜ ((f ∘ sh i) x)
           ((f ∘ sh i) y)) :=
    fun i ↦ hext1 (f ∘ sh i) (hfi_bi i)
  choose G₀ hG₀_bi hF₀_rest using hex_i
  let F₀ : ℤ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun i x ↦
    @ite _ (x ∈ euclideanIntLattice d) (Classical.propDecidable _) ((f ∘ sh i) x) (G₀ i x)
  have hF₀_bi : ∀ i : ℤ, BiLipschitzOnWith J J (F₀ i) (euclideanIntLattice d ∪ H_half) :=
    fun i ↦ (hF₀_rest i).1
  have hF₀_sep : ∀ i : ℤ, ∀ x ∈ euclideanIntLattice d, ∀ y ∈ euclideanIntLattice d,
      SameComponentIn H_halfᶜ x y ↔
      SameComponentIn (F₀ i '' H_half)ᶜ ((f ∘ sh i) x) ((f ∘ sh i) y) :=
    fun i ↦ (hF₀_rest i).2
  let Gtilde : ℤ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun i ↦ G₀ i ∘ shInv i
  let Ftilde : ℤ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun i ↦ F₀ i ∘ shInv i
  have hGtilde_bi : ∀ i : ℤ, BiLipschitzWith K K (Gtilde i) := fun i ↦ by
    have hcomp := (hG₀_bi i).comp (vertShift_isometry hd0 (-((T : ℝ) * i))).biLipschitzWith
    simpa only [one_mul, mul_one] using hcomp
  have hFtilde_ext : ∀ i : ℤ, Set.EqOn (Ftilde i) f (euclideanIntLattice d) := fun i x hx ↦ by
    have hx_inv : shInv i x ∈ euclideanIntLattice d := (hshInv_int i x).mpr hx
    dsimp only [Ftilde, F₀, Function.comp_apply]
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd hx_inv h)]
    exact congrArg f (hsh_right i x)
  have hFtilde_H : ∀ i : ℤ, Set.EqOn (Ftilde i) (Gtilde i) (H i) := fun i x hx ↦ by
    have hx_half : shInv i x ∈ H_half := (hshInv_H i x).mp hx
    have hx_not_int : shInv i x ∉ euclideanIntLattice d :=
      Set.disjoint_right.mp (disjoint_intLattice_horizSlice_half hd0) hx_half
    dsimp only [Ftilde, F₀, Gtilde, Function.comp_apply]
    exact ite_eq_right_iff.mpr (fun h ↦ absurd h hx_not_int)
  have hFtilde_bi : ∀ i : ℤ, BiLipschitzOnWith J J (Ftilde i) (euclideanIntLattice d ∪ H i) := by
    intro i
    have hmaps : Set.MapsTo (shInv i) (euclideanIntLattice d ∪ H i)
        (euclideanIntLattice d ∪ H_half) := by
      rintro x (hx | hx)
      · exact Or.inl ((hshInv_int i x).mpr hx)
      · exact Or.inr ((hshInv_H i x).mp hx)
    have hcomp := biLipschitzOnWith_comp_biLipschitzWith (hF₀_bi i)
      (vertShift_isometry hd0 (-((T : ℝ) * i))).biLipschitzWith hmaps
    simpa only [one_mul, mul_one] using hcomp
  have hFtilde_slice : ∀ i : ℤ, BiLipschitzOnWith K K (Ftilde i) (H i) := fun i ↦
    (hGtilde_bi i).biLipschitzOnWith.congr (hFtilde_H i).symm
  obtain ⟨Fbar, hFbar_eqOn, hFbar_bi, hFbar_grid⟩ :=
    far_apart_bilipschitz hd hL hLK hKJ hT_ge hf Ftilde hFtilde_bi hFtilde_ext hFtilde_slice
  have hFbar_int : Set.EqOn Fbar f (euclideanIntLattice d) := fun x hx ↦
    (hFbar_eqOn 0 (Or.inl hx)).trans (hFtilde_ext 0 hx)
  have hFbar_Gtilde : ∀ i : ℤ, Set.EqOn Fbar (Gtilde i) (H i) := fun i x hx ↦
    (hFbar_eqOn i (Or.inr hx)).trans (hFtilde_H i hx)
  have hFbar_im_H : ∀ i : ℤ, Fbar '' H i = F₀ i '' H_half := by
    intro i
    ext z
    refine ⟨?_, ?_⟩
    · rintro ⟨x, hx, rfl⟩
      refine ⟨shInv i x, (hshInv_H i x).mp hx, ?_⟩
      exact (hFbar_eqOn i (Or.inr hx)).symm
    · rintro ⟨x, hx, rfl⟩
      refine ⟨sh i x, (hsh_H i x).mp hx, ?_⟩
      have h1 : Fbar (sh i x) = Ftilde i (sh i x) :=
        hFbar_eqOn i (Or.inr ((hsh_H i x).mp hx))
      rw [h1]
      dsimp only [Ftilde, Function.comp_apply]
      rw [hsh_left i x]
  have hcomp_num : ∀ i : ℤ,
      Nat.card (ConnectedComponents ↥(Fbar '' H i)ᶜ) = 2 := fun i ↦ by
    have hsub : H i ⊆ horizSlice hd0 (periodicGrid T) := fun x hx ↦ ⟨i, hx⟩
    exact natCard_connectedComponents_compl_biLipschitzOn_horizSlice hd (hFbar_grid.mono hsub)
  have hsep : ∀ i : ℤ, ∀ x ∈ euclideanIntLattice d, ∀ y ∈ euclideanIntLattice d,
      SameComponentIn (H i)ᶜ x y ↔ SameComponentIn (Fbar '' H i)ᶜ (Fbar x) (Fbar y) := by
    intro i x hx y hy
    let e := vertShiftHomeo hd0 ((T : ℝ) * i)
    have he_img : e '' H_half = H i := by
      change vertShift hd0 ((T : ℝ) * i) '' H_half = H i
      simpa [H_half, H, add_comm] using
        vertShift_image_horizSlice hd0 ((T : ℝ) * i) (1 / 2)
    have hcomp_shift : SameComponentIn H_halfᶜ (shInv i x) (shInv i y) ↔
        SameComponentIn (H i)ᶜ x y := by
      have h := homeomorph_sameComponentIn_compl_image_iff e (H := H_half)
        (x := shInv i x) (y := shInv i y)
      have hex : e (shInv i x) = x := hsh_right i x
      have hey : e (shInv i y) = y := hsh_right i y
      rw [he_img, hex, hey] at h
      exact h.symm
    have hsep_i := hF₀_sep i (shInv i x) ((hshInv_int i x).mpr hx)
      (shInv i y) ((hshInv_int i y).mpr hy)
    have hfx : (f ∘ sh i) (shInv i x) = Fbar x := by
      dsimp only [Function.comp_apply]
      rw [hsh_right i x, hFbar_int hx]
    have hfy : (f ∘ sh i) (shInv i y) = Fbar y := by
      dsimp only [Function.comp_apply]
      rw [hsh_right i y, hFbar_int hy]
    rw [← hcomp_shift, hFbar_im_H i]
    rw [hfx, hfy] at hsep_i
    exact hsep_i
  obtain ⟨V, hV_props, hV_disj, hV_lat⟩ := well_separating hd hT_ge1 hFbar_bi hcomp_num hsep
  let H₀_two : Set (EuclideanSpace ℝ (Fin d)) := horizSlice hd0 {(0 : ℝ)}
  let H₁_two : Set (EuclideanSpace ℝ (Fin d)) := horizSlice hd0 {(1 : ℝ)}
  have hα_H : ∀ i : ℤ, ∀ x ∈ H₀_two ∪ H₁_two,
      (lastCoord hd0 x = 0 → slabReflect hd0 T i x ∈ H i) ∧
      (lastCoord hd0 x ≠ 0 → slabReflect hd0 T i x ∈ H (i - 1)) := by
    intro i x hx
    refine ⟨fun h0 ↦ ?_, fun hne ↦ ?_⟩
    · simp only [H, mem_horizSlice_iff, mem_singleton_iff, lastCoord_slabReflect, h0]
      ring
    · have hx1 : lastCoord hd0 x = 1 := by
        rcases hx with h0 | h1
        · exact absurd h0 hne
        · exact h1
      simp only [H, mem_horizSlice_iff, mem_singleton_iff, lastCoord_slabReflect, hx1]
      push_cast
      ring
  have hαInv_H : ∀ i : ℤ, ∀ y ∈ H (i - 1) ∪ H i,
      (y ∈ H i → lastCoord hd0 (slabReflectInv hd0 T i y) = 0) ∧
      (y ∈ H (i - 1) → lastCoord hd0 (slabReflectInv hd0 T i y) = 1) := by
    intro i y _
    refine ⟨fun hyi ↦ ?_, fun hy1 ↦ ?_⟩
    · have hy' : lastCoord hd0 y = (T : ℝ) * i + 1 / 2 := hyi
      simp only [lastCoord_slabReflectInv, hy']
      ring
    · have hy' : lastCoord hd0 y = (T : ℝ) * ((i - 1 : ℤ) : ℝ) + 1 / 2 := hy1
      have hT_ne : (T : ℝ) ≠ 0 := hT_pos.ne'
      simp only [lastCoord_slabReflectInv, hy']
      push_cast
      field_simp
      ring
  have hΨ_ex : ∀ i : ℤ, ∃ Ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d),
      BiLipschitzWith C C Ψ ∧
      Set.EqOn (Gtilde i ∘ Ψ) Fbar (H (i - 1) ∪ H i) := by
    intro i
    let eGi := biLipschitzWith_toEquivEuclidean (hGtilde_bi i)
    let Gi_inv : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := eGi.symm
    have hGi_inv_bi : BiLipschitzWith K K Gi_inv := biLipschitzWith_symm_euclidean (hGtilde_bi i)
    let G_conj : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
      slabReflectInv hd0 T i ∘ (Gi_inv ∘ Gtilde (i - 1)) ∘ slabReflect hd0 T i
    have hG_conj_bi : BiLipschitzWith (K ^ 2) (K ^ 2) G_conj := by
      have hcomp : BiLipschitzWith (K ^ 2) (K ^ 2) (Gi_inv ∘ Gtilde (i - 1)) := by
        simpa only [sq] using hGi_inv_bi.comp (hGtilde_bi (i - 1))
      exact biLipschitzWith_conj_slabReflect hd0 hT_ge1 i hcomp
    let ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun x ↦
      @ite _ (lastCoord hd0 x = 0) (Classical.propDecidable _) x (G_conj x)
    have hψ_eq :
        Set.EqOn ψ (slabReflectInv hd0 T i ∘ (Gi_inv ∘ Fbar) ∘ slabReflect hd0 T i)
          (H₀_two ∪ H₁_two) := by
      intro x hx
      by_cases h0 : lastCoord hd0 x = 0
      · have hψx : ψ x = x := by
          dsimp only [ψ]
          exact ite_eq_left_iff.mpr (fun h ↦ absurd h0 h)
        have hαx : slabReflect hd0 T i x ∈ H i := (hα_H i x hx).1 h0
        have hF : Fbar (slabReflect hd0 T i x) = Gtilde i (slabReflect hd0 T i x) :=
          hFbar_Gtilde i hαx
        have hGi : Gi_inv (Fbar (slabReflect hd0 T i x)) = slabReflect hd0 T i x := by
          rw [hF]
          exact eGi.symm_apply_apply (slabReflect hd0 T i x)
        dsimp only [Function.comp_apply]
        rw [hψx, hGi, slabReflectInv_slabReflect hd0 hT_ge1 i x]
      · have hψx : ψ x = G_conj x := by
          dsimp only [ψ]
          exact ite_eq_right_iff.mpr (fun h ↦ absurd h h0)
        have hαx : slabReflect hd0 T i x ∈ H (i - 1) := (hα_H i x hx).2 h0
        have hF : Fbar (slabReflect hd0 T i x) = Gtilde (i - 1) (slabReflect hd0 T i x) :=
          hFbar_Gtilde (i - 1) hαx
        dsimp only [G_conj, Function.comp_apply] at hψx ⊢
        rw [hψx, hF]
    have hψ_bi : BiLipschitzOnWith (K ^ 2) (K ^ 2) ψ (H₀_two ∪ H₁_two) := by
      have hcomp_grid : BiLipschitzOnWith (K ^ 2) (K ^ 2) (Gi_inv ∘ Fbar)
          (horizSlice hd0 (periodicGrid T)) := by
        have h := biLipschitzWith_biLipschitzOnWith_comp hGi_inv_bi hFbar_grid
        simpa only [sq] using h
      have hmaps :
          Set.MapsTo (slabReflect hd0 T i) (H₀_two ∪ H₁_two)
            (horizSlice hd0 (periodicGrid T)) := by
        intro x hx
        by_cases h0 : lastCoord hd0 x = 0
        · exact ⟨i, (hα_H i x hx).1 h0⟩
        · exact ⟨i - 1, (hα_H i x hx).2 h0⟩
      exact (biLipschitzOnWith_conj_slabReflect hd0 hT_ge1 i hcomp_grid hmaps).congr hψ_eq.symm
    obtain ⟨Ψ₀, hΨ₀_bi, hΨ₀_eq⟩ := hext2 G_conj hG_conj_bi hψ_bi
    let Ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
      slabReflect hd0 T i ∘ Ψ₀ ∘ slabReflectInv hd0 T i
    refine ⟨Ψ, biLipschitzWith_conj_slabReflectInv hd0 hT_ge1 i hΨ₀_bi, fun y hy ↦ ?_⟩
    have hy_inv_mem : slabReflectInv hd0 T i y ∈ H₀_two ∪ H₁_two := by
      rcases hy with hy1 | hy0
      · exact Or.inr ((hαInv_H i y (Or.inl hy1)).2 hy1)
      · exact Or.inl ((hαInv_H i y (Or.inr hy0)).1 hy0)
    have hΨ₀_val : Ψ₀ (slabReflectInv hd0 T i y) = ψ (slabReflectInv hd0 T i y) :=
      hΨ₀_eq hy_inv_mem
    have hψ_val : ψ (slabReflectInv hd0 T i y) =
        slabReflectInv hd0 T i (Gi_inv (Fbar (slabReflect hd0 T i (slabReflectInv hd0 T i y)))) :=
      hψ_eq hy_inv_mem
    dsimp only [Ψ, Function.comp_apply] at hΨ₀_val hψ_val ⊢
    rw [hΨ₀_val, hψ_val, slabReflect_slabReflectInv hd0 hT_ge1 i y,
      slabReflect_slabReflectInv hd0 hT_ge1 i _]
    exact eGi.apply_symm_apply (Fbar y)
  choose Ψ hΨ_bi hΨ_bdy using hΨ_ex
  let G_piece : ℤ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun i ↦ Gtilde i ∘ Ψ i
  have hG_piece_bi : ∀ i : ℤ, BiLipschitzWith (K * C) (K * C) (G_piece i) := fun i ↦ by
    have h := (hGtilde_bi i).comp (hΨ_bi i)
    rwa [mul_comm C K] at h
  let A : ℤ → Set (EuclideanSpace ℝ (Fin d)) := fun i ↦
    horizSlice hd0 (Set.Ioo ((T : ℝ) * ((i - 1 : ℤ) : ℝ) + 1 / 2) ((T : ℝ) * i + 1 / 2))
  have hA_lt : ∀ i : ℤ, (T : ℝ) * ((i - 1 : ℤ) : ℝ) + 1 / 2 < (T : ℝ) * i + 1 / 2 := fun i ↦ by
    have hcast : ((i - 1 : ℤ) : ℝ) + 1 = (i : ℝ) := by push_cast; ring
    nlinarith
  have hA_open : ∀ i : ℤ, IsOpen (A i) := fun _ ↦ isOpen_horizSlice hd0 isOpen_Ioo
  have hA_cl : ∀ i : ℤ, closure (A i) =
      horizSlice hd0 (Set.Icc ((T : ℝ) * ((i - 1 : ℤ) : ℝ) + 1 / 2) ((T : ℝ) * i + 1 / 2)) :=
    fun i ↦ closure_horizSlice_Ioo hd0 (hA_lt i)
  have hA_fr : ∀ i : ℤ, frontier (A i) = H (i - 1) ∪ H i := fun i ↦ by
    rw [frontier_horizSlice_Ioo hd0 (hA_lt i)]
    ext x
    simp [H, mem_horizSlice_iff]
  have hA_disj : Pairwise fun i j ↦ Disjoint (A i) (A j) := by
    intro i j hij
    rw [Set.disjoint_left]
    intro x hxi hxj
    rcases Int.lt_or_gt_of_ne hij with hlt | hlt
    · have h12 : (i : ℝ) ≤ ((j - 1 : ℤ) : ℝ) := by exact_mod_cast Int.le_sub_one_of_lt hlt
      have hmul : (T : ℝ) * (i : ℝ) ≤ (T : ℝ) * ((j - 1 : ℤ) : ℝ) :=
        mul_le_mul_of_nonneg_left h12 hT_pos.le
      linarith [hxi.2, hxj.1]
    · have h21 : (j : ℝ) ≤ ((i - 1 : ℤ) : ℝ) := by exact_mod_cast Int.le_sub_one_of_lt hlt
      have hmul : (T : ℝ) * (j : ℝ) ≤ (T : ℝ) * ((i - 1 : ℤ) : ℝ) :=
        mul_le_mul_of_nonneg_left h21 hT_pos.le
      linarith [hxj.2, hxi.1]
  have hiUnion_fr : (⋃ i : ℤ, frontier (A i)) = horizSlice hd0 (periodicGrid T) := by
    ext x
    simp only [Set.mem_iUnion, hA_fr, Set.mem_union, H, mem_horizSlice_iff, mem_singleton_iff,
      mem_periodicGrid_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨i, h | h⟩
      · exact ⟨i - 1, h⟩
      · exact ⟨i, h⟩
    · rintro ⟨i, h⟩
      exact ⟨i, Or.inr h⟩
  have hiUnion_cl : (⋃ i : ℤ, closure (A i)) = Set.univ := by
    refine Set.eq_univ_of_forall fun x ↦ Set.mem_iUnion.mpr ?_
    refine ⟨⌊(lastCoord hd0 x - 1 / 2) / (T : ℝ)⌋ + 1, ?_⟩
    rw [hA_cl]
    exact slab_partition_index hd0 hT_ge1 x
  let G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun x ↦
    if x ∈ horizSlice hd0 (periodicGrid T) then Fbar x
    else G_piece (⌊(lastCoord hd0 x - 1 / 2) / (T : ℝ)⌋ + 1) x
  have hG_bdy : Set.EqOn G Fbar (horizSlice hd0 (periodicGrid T)) := fun x hx ↦ by
    dsimp only [G]
    exact ite_eq_left_iff.mpr (fun h ↦ absurd hx h)
  have hG_piece_eq : ∀ i : ℤ, Set.EqOn G (G_piece i) (closure (A i)) := by
    intro i x hx
    by_cases hxi : x ∈ A i
    · obtain ⟨hnot_grid, hidx⟩ := slab_Ioo_index_eq hd0 hT_ge1 hxi
      dsimp only [G]
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hnot_grid), hidx]
    · have hx_fr : x ∈ frontier (A i) := ⟨hx, by rwa [(hA_open i).interior_eq]⟩
      have hx_grid : x ∈ horizSlice hd0 (periodicGrid T) := by
        rw [← hiUnion_fr]
        exact Set.mem_iUnion.mpr ⟨i, hx_fr⟩
      rw [hA_fr i] at hx_fr
      rw [hG_bdy hx_grid]
      exact (hΨ_bdy i hx_fr).symm
  have hG_img_A : ∀ i : ℤ, G '' A i = V i := by
    intro i
    let e := biLipschitzWith_toHomeomorphEuclidean (hG_piece_bi i)
    have himg : G '' A i = e '' A i := by
      refine Set.EqOn.image_eq ?_
      intro x hx
      exact hG_piece_eq i (subset_closure hx)
    rw [himg]
    have hopen_im : IsOpen (e '' A i) := e.isOpen_image.mpr (hA_open i)
    have hconn_im : _root_.IsConnected (e '' A i) :=
      (isConnected_horizSlice_Ioo hd0 (hA_lt i)).image e e.continuous.continuousOn
    have hfr_im : frontier (e '' A i) = Fbar '' horizSlice hd0
        {(T : ℝ) * ((i - 1 : ℤ) : ℝ) + 1 / 2, (T : ℝ) * i + 1 / 2} := by
      rw [← e.image_frontier, hA_fr i]
      have hslice_eq : horizSlice hd0
          {(T : ℝ) * ((i - 1 : ℤ) : ℝ) + 1 / 2, (T : ℝ) * i + 1 / 2} = H (i - 1) ∪ H i := by
        ext x
        simp [H, mem_horizSlice_iff]
      rw [hslice_eq]
      change G_piece i '' (H (i - 1) ∪ H i) = Fbar '' (H (i - 1) ∪ H i)
      exact Set.EqOn.image_eq (hΨ_bdy i)
    exact (hV_props i).2.2.2 (e '' A i) hopen_im hconn_im hfr_im
  have hG_disj_img : Pairwise fun i j ↦ Disjoint (G '' A i) (G '' A j) := by
    intro i j hij
    rw [hG_img_A i, hG_img_A j]
    exact hV_disj hij
  have hG_bdy_bi : BiLipschitzOnWith (K * C) (K * C) G (⋃ i : ℤ, frontier (A i)) := by
    rw [hiUnion_fr]
    have hK_le_KC : K ≤ K * C := le_mul_of_one_le_right' hC
    exact (hFbar_grid.mono_consts hK_le_KC hK_le_KC).congr hG_bdy.symm
  have hG_piece_bi' : ∀ i : ℤ, BiLipschitzOnWith (K * C) (K * C) G (closure (A i)) := fun i ↦
    (hG_piece_bi i).biLipschitzOnWith.congr (hG_piece_eq i).symm
  have hG_bi : BiLipschitzWith (K * C) (K * C) G := by
    have hg := gluing hA_open hA_disj hG_disj_img hG_bdy_bi hG_piece_bi'
    rwa [hiUnion_cl, biLipschitzOnWith_univ] at hg
  have hFtilde_conj : BiLipschitzOnWith J J
      (fun x ↦ @ite _ (x ∈ euclideanIntLattice d) (Classical.propDecidable _) (f x) (G x))
      (euclideanIntLattice d ∪ horizSlice hd0 (periodicGrid T)) := by
    refine hFbar_bi.congr fun x hx ↦ ?_
    by_cases hxL : x ∈ euclideanIntLattice d
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hxL h)]
      exact hFbar_int hxL
    · have hxG : x ∈ horizSlice hd0 (periodicGrid T) := hx.resolve_left hxL
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hxL)]
      exact (hG_bdy hxG).symm
  have hslab : ∀ k : ℤ,
      f '' (euclideanIntLattice d ∩ horizSlice hd0
        (Set.Icc ((T : ℝ) * ((k - 1 : ℤ) : ℝ) + 1 / 2) ((T : ℝ) * k + 1 / 2))) ⊆
      G '' horizSlice hd0
        (Set.Icc ((T : ℝ) * ((k - 1 : ℤ) : ℝ) + 1 / 2) ((T : ℝ) * k + 1 / 2)) := by
    intro k y hy
    rcases hy with ⟨x, hx, rfl⟩
    have hFx_V : Fbar x ∈ V k := hV_lat k ⟨x, hx, rfl⟩
    rw [hFbar_int hx.1, ← hG_img_A k] at hFx_V
    rcases hFx_V with ⟨w, hw, hGw⟩
    exact ⟨w, (hA_cl k) ▸ subset_closure hw, hGw⟩
  obtain ⟨F, hF_bi, -, hF_eq⟩ := bil_ext_equiv_quant hd hT_ge1 hG_bi hFtilde_conj hslab
  refine ⟨F, ?_, hF_eq⟩
  simpa only [P, NNReal.coe_mul] using hF_bi

/-- Quantitative reduction of global bi-Lipschitz extension on `ℤ^d` (`d ≥ 2`) to the
single-hyperplane and two-hyperplane extension hypotheses without assuming `K ≤ J`, replacing `J`
with `max K J`. -/
theorem conjectures_imply_full_solution_quant_max {d : ℕ} (hd : 2 ≤ d) {L K J C : ℝ≥0}
    (hL : 1 ≤ L) (hconj1 : HasHyperplaneExtensionWith d hd L K J)
    (hconj2 : HasTwoHyperplaneExtensionWith d hd (K ^ 2) (K ^ 2) C) :
    ∃ P : ℝ≥0, 1 ≤ P ∧
      (P : ℝ) ≤ (d : ℝ) ^ (125 * d) * max (K : ℝ) (J : ℝ) ^ (26 * d) *
        ((K : ℝ) * (C : ℝ)) ^ (27 * d) *
        ((K : ℝ) * Real.sqrt d * (1 + max (K : ℝ) (J : ℝ) * L) / ((K : ℝ) - L) + 1) ^
          (15 * d) ∧
      ∀ f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d),
        BiLipschitzOnWith L L f (euclideanIntLattice d) →
        ∃ F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d),
          BiLipschitzWith P P F ∧ Set.EqOn F f (euclideanIntLattice d) := by
  obtain ⟨hLK, hLJ, hext1⟩ := hasHyperplaneExtensionWith_iff.mp hconj1
  let J' : ℝ≥0 := max K J
  have hconj1' : HasHyperplaneExtensionWith d hd L K J' := by
    refine hasHyperplaneExtensionWith_iff.mpr ⟨hLK, lt_of_lt_of_le hLJ (le_max_right K J), ?_⟩
    intro f hf
    obtain ⟨G, hG, hF_bi, hsep⟩ := hext1 f hf
    exact ⟨G, hG, hF_bi.mono_consts (le_max_right K J) (le_max_right K J), hsep⟩
  obtain ⟨P, hP1, hP_le, hExt⟩ :=
    conjectures_imply_full_solution_quant hd hL hconj1' (le_max_left K J) hconj2
  refine ⟨P, hP1, ?_, hExt⟩
  simpa only [J', NNReal.coe_max] using hP_le

/-- Existential quantitative form of Theorem `\label{thm:conjectures_imply_full_solution}`:
assuming `HyperplaneExtensionConjecture d hd` and `TwoHyperplaneExtensionConjecture d hd`, for
every `L ≥ 1` there exist valid conjecture constants `K, J, C` (`HasHyperplaneExtensionWith d hd
L K J` and `HasTwoHyperplaneExtensionWith d hd (K ^ 2) (K ^ 2) C`, obtained by enlarging `J` to
`max K J`) and `P ≥ 1` meeting the exact quantitative upper bound of
`\label{thm:conjectures_imply_full_solution}`. -/
theorem conjectures_imply_full_solution_quant_exists {d : ℕ} (hd : 2 ≤ d)
    (hconj1 : HyperplaneExtensionConjecture d hd)
    (hconj2 : TwoHyperplaneExtensionConjecture d hd)
    {L : ℝ≥0} (hL : 1 ≤ L) :
    ∃ K J C P : ℝ≥0,
      HasHyperplaneExtensionWith d hd L K J ∧
      HasTwoHyperplaneExtensionWith d hd (K ^ 2) (K ^ 2) C ∧
      1 ≤ P ∧
      (P : ℝ) ≤ (d : ℝ) ^ (125 * d) * (J : ℝ) ^ (26 * d) * ((K : ℝ) * (C : ℝ)) ^ (27 * d) *
        ((K : ℝ) * Real.sqrt d * (1 + (J : ℝ) * L) / ((K : ℝ) - L) + 1) ^ (15 * d) ∧
      ∀ f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d),
        BiLipschitzOnWith L L f (euclideanIntLattice d) →
        ∃ F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d),
          BiLipschitzWith P P F ∧ Set.EqOn F f (euclideanIntLattice d) := by
  obtain ⟨K, J₀, hKJ₀⟩ := hyperplaneExtensionConjecture_iff.mp hconj1 L hL
  obtain ⟨hLK, hLJ₀, hext1⟩ := hasHyperplaneExtensionWith_iff.mp hKJ₀
  let J : ℝ≥0 := max K J₀
  have hKJ_ext : HasHyperplaneExtensionWith d hd L K J := by
    refine hasHyperplaneExtensionWith_iff.mpr ⟨hLK, lt_of_lt_of_le hLJ₀ (le_max_right K J₀), ?_⟩
    intro f hf
    obtain ⟨G, hG, hF_bi, hsep⟩ := hext1 f hf
    exact ⟨G, hG, hF_bi.mono_consts (le_max_right K J₀) (le_max_right K J₀), hsep⟩
  have hK2 : 1 ≤ K ^ 2 := one_le_pow₀ (hL.trans hLK.le)
  obtain ⟨C, hC⟩ := twoHyperplaneExtensionConjecture_iff.mp hconj2 (K ^ 2) (K ^ 2) hK2 hK2
  obtain ⟨P, hP1, hP_le, hExt⟩ :=
    conjectures_imply_full_solution_quant hd hL hKJ_ext (le_max_left K J₀) hC
  exact ⟨K, J, C, P, hKJ_ext, hC, hP1, hP_le, hExt⟩

/-- Equivalence between global bi-Lipschitz extendability from `ℤ^d` (`d ≥ 2`) and the
single-hyperplane extension conjecture, assuming the two-hyperplane extension conjecture. -/
theorem conjectures_imply_full_solution {d : ℕ} (hd : 2 ≤ d)
    (hconj2 : TwoHyperplaneExtensionConjecture d hd) :
    (∀ L : ℝ≥0, 1 ≤ L → ∃ P : ℝ≥0, 1 ≤ P ∧
      ∀ f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d),
        BiLipschitzOnWith L L f (euclideanIntLattice d) →
        ∃ F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d),
          BiLipschitzWith P P F ∧ Set.EqOn F f (euclideanIntLattice d)) ↔
      HyperplaneExtensionConjecture d hd := by
  classical
  have hd0 : 0 < d := by omega
  constructor
  · intro hfull
    refine hyperplaneExtensionConjecture_iff.mpr fun L hL ↦ ?_
    obtain ⟨P, -, hExt⟩ := hfull L hL
    let K : ℝ≥0 := max P (L + 1)
    have hLK : L < K := lt_of_lt_of_le (lt_add_one L) (le_max_right P (L + 1))
    have hPK : P ≤ K := le_max_left P (L + 1)
    refine ⟨K, K, hasHyperplaneExtensionWith_iff.mpr ⟨hLK, hLK, fun f hf ↦ ?_⟩⟩
    obtain ⟨F, hF_bi, hF_eq⟩ := hExt f hf
    have hF_K : BiLipschitzWith K K F := hF_bi.mono hPK hPK
    refine ⟨F, hF_K, ?_, ?_⟩
    · have hcongr : (euclideanIntLattice d ∪ horizSlice hd0 {((1 : ℝ) / 2)}).EqOn F
          (fun x ↦ @ite _ (x ∈ euclideanIntLattice d)
            (Classical.propDecidable _) (f x) (F x)) := by
        intro x _
        dsimp only
        by_cases hx : x ∈ euclideanIntLattice d
        · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hx h)]
          exact hF_eq hx
        · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hx)]
      exact hF_K.biLipschitzOnWith.congr hcongr
    · intro x hx y hy
      let H := horizSlice hd0 {((1 : ℝ) / 2)}
      let F' := fun z ↦
        @ite _ (z ∈ euclideanIntLattice d) (Classical.propDecidable _) (f z) (F z)
      have hF'_eq : F' = F := by
        funext z
        dsimp only [F']
        by_cases hz : z ∈ euclideanIntLattice d
        · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hz h)]
          exact (hF_eq hz).symm
        · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hz)]
      let e := biLipschitzWith_toHomeomorphEuclidean hF_bi
      have he_img : e '' H = F '' H := rfl
      have hex : e x = F x := rfl
      have hey : e y = F y := rfl
      have hcomp := (homeomorph_sameComponentIn_compl_image_iff e (H := H) (x := x) (y := y)).symm
      rw [he_img, hex, hey, hF_eq hx, hF_eq hy] at hcomp
      change SameComponentIn Hᶜ x y ↔ SameComponentIn (F' '' H)ᶜ (f x) (f y)
      rwa [hF'_eq]
  · intro hconj1 L hL
    obtain ⟨K, J, hKJ⟩ := hyperplaneExtensionConjecture_iff.mp hconj1 L hL
    obtain ⟨hLK, -, -⟩ := hasHyperplaneExtensionWith_iff.mp hKJ
    have hK1 : 1 ≤ K := hL.trans hLK.le
    have hK2 : 1 ≤ K ^ 2 := one_le_pow₀ hK1
    obtain ⟨C, hC⟩ := twoHyperplaneExtensionConjecture_iff.mp hconj2 (K ^ 2) (K ^ 2) hK2 hK2
    obtain ⟨P, hP1, -, hExt⟩ := conjectures_imply_full_solution_quant_max hd hL hKJ hC
    exact ⟨P, hP1, hExt⟩

/-- Intended-domain non-vacuity sanity check: at `d = 2`, the nontrivial `2`-bi-Lipschitz dilation
`x ↦ (2 : ℝ) • x` satisfies the `(ii)` hypotheses of `bil_ext_equiv` with `T = 1`, `M₁ = 2`,
`M₂ = 2`. -/
theorem nonvacuous_bil_ext_witness :
    let f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun x ↦ (2 : ℝ) • x
    BiLipschitzWith 2 2 f ∧
    ¬ Isometry f ∧
    BiLipschitzOnWith 2 2
      (fun x ↦ @ite _ (x ∈ euclideanIntLattice 2) (Classical.propDecidable _) (f x) (f x))
      (euclideanIntLattice 2 ∪ horizSlice (by omega : 0 < 2) (periodicGrid 1)) ∧
    ∀ k : ℤ,
      f '' (euclideanIntLattice 2 ∩ horizSlice (by omega : 0 < 2)
        (Set.Icc ((1 : ℝ) * ((k - 1 : ℤ) : ℝ) + 1 / 2) ((1 : ℝ) * k + 1 / 2))) ⊆
      f '' horizSlice (by omega : 0 < 2)
        (Set.Icc ((1 : ℝ) * ((k - 1 : ℤ) : ℝ) + 1 / 2) ((1 : ℝ) * k + 1 / 2)) := by
  classical
  intro f
  have hbi : BiLipschitzWith 2 2 f := by
    refine biLipschitzWith_iff_dist.mpr fun x y ↦ ?_
    have hdist : dist (f x) (f y) = 2 * dist x y := by
      dsimp only [f]
      rw [dist_smul₀, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    rw [hdist, NNReal.coe_ofNat]
    have hd0 : 0 ≤ dist x y := dist_nonneg
    constructor <;> linarith
  refine ⟨hbi, ?_, ?_, ?_⟩
  · intro hiso
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    have hdist : dist (f e₀) (f 0) = dist e₀ 0 := hiso.dist_eq e₀ 0
    have he₀ : dist e₀ 0 = 1 := by simp [e₀, dist_zero_right]
    have hfe₀ : dist (f e₀) (f 0) = 2 := by
      dsimp only [f]
      rw [smul_zero, dist_zero_right, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      simp [e₀]
    linarith
  · have heq : (euclideanIntLattice 2 ∪ horizSlice (by omega : 0 < 2) (periodicGrid 1)).EqOn f
        (fun x ↦ @ite _ (x ∈ euclideanIntLattice 2)
          (Classical.propDecidable _) (f x) (f x)) := by
      intro x _
      dsimp only
      by_cases hx : x ∈ euclideanIntLattice 2
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hx h)]
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hx)]
    exact hbi.biLipschitzOnWith.congr heq
  · intro k
    exact Set.image_mono Set.inter_subset_right

end MainTheorems

section FarApartCounterexample

private noncomputable def ceH (t : ℝ) : ℝ := t - (1 / 2 : ℝ) * max 0 (min 9 t)

private lemma ceH_sub_bounds {t₁ t₂ : ℝ} (h : t₁ ≤ t₂) :
    (1 / 2 : ℝ) * (t₂ - t₁) ≤ ceH t₂ - ceH t₁ ∧ ceH t₂ - ceH t₁ ≤ t₂ - t₁ := by
  dsimp only [ceH]
  have hmin1 : min 9 t₁ ≤ min 9 t₂ := min_le_min_left 9 h
  have hmax1 : max 0 (min 9 t₁) ≤ max 0 (min 9 t₂) := max_le_max_left 0 hmin1
  have hmin2 : min 9 t₂ - min 9 t₁ ≤ t₂ - t₁ := by
    rcases le_total 9 t₁ with h91 | h19 <;> rcases le_total 9 t₂ with h92 | h29
    · rw [min_eq_left h91, min_eq_left h92]; linarith
    · rw [min_eq_left h91, min_eq_right h29]; linarith
    · rw [min_eq_right h19, min_eq_left h92]; linarith
    · rw [min_eq_right h19, min_eq_right h29]
  have hmax2 : max 0 (min 9 t₂) - max 0 (min 9 t₁) ≤ t₂ - t₁ := by
    rcases le_total 0 (min 9 t₁) with h01 | h10 <;>
      rcases le_total 0 (min 9 t₂) with h02 | h20
    · rw [max_eq_right h01, max_eq_right h02]; exact hmin2
    · rw [max_eq_right h01, max_eq_left h20]; linarith
    · rw [max_eq_left h10, max_eq_right h02]; linarith [hmin2, h10]
    · rw [max_eq_left h10, max_eq_left h20]; linarith
  constructor <;> linarith

private lemma ceH_abs_bounds (t₁ t₂ : ℝ) :
    (1 / 2 : ℝ) * |t₁ - t₂| ≤ |ceH t₁ - ceH t₂| ∧ |ceH t₁ - ceH t₂| ≤ |t₁ - t₂| := by
  rcases le_total t₁ t₂ with h | h
  · obtain ⟨hlo, hhi⟩ := ceH_sub_bounds h
    rw [abs_sub_comm t₁ t₂, abs_of_nonneg (sub_nonneg.mpr h),
      abs_sub_comm (ceH t₁) (ceH t₂), abs_of_nonneg (by linarith)]
    exact ⟨hlo, hhi⟩
  · obtain ⟨hlo, hhi⟩ := ceH_sub_bounds h
    rw [abs_of_nonneg (sub_nonneg.mpr h), abs_of_nonneg (by linarith)]
    exact ⟨hlo, hhi⟩

private noncomputable def ceBump (s : ℝ) : ℝ := max 0 (1 - 4 * |s|)

private lemma ceBump_nonneg (s : ℝ) : 0 ≤ ceBump s := le_max_left _ _

private lemma ceBump_le_one (s : ℝ) : ceBump s ≤ 1 :=
  max_le (by norm_num) (by linarith [abs_nonneg s])

private lemma ceBump_eq_zero_of_ge {s : ℝ} (hs : 1 / 4 ≤ |s|) : ceBump s = 0 :=
  max_eq_left (by linarith)

private lemma ceBump_lip (s₁ s₂ : ℝ) : |ceBump s₁ - ceBump s₂| ≤ 4 * |s₁ - s₂| := by
  have habs : |(|s₁| - |s₂|)| ≤ |s₁ - s₂| := abs_abs_sub_abs_le_abs_sub s₁ s₂
  rw [abs_le] at habs ⊢
  dsimp only [ceBump]
  rcases le_total 0 (1 - 4 * |s₁|) with h1 | h1 <;>
    rcases le_total 0 (1 - 4 * |s₂|) with h2 | h2
  · rw [max_eq_right h1, max_eq_right h2]; constructor <;> linarith
  · rw [max_eq_right h1, max_eq_left h2]; constructor <;> linarith
  · rw [max_eq_left h1, max_eq_right h2]; constructor <;> linarith
  · rw [max_eq_left h1, max_eq_left h2]; constructor <;> linarith [abs_nonneg (s₁ - s₂)]

private lemma dist_fin2_sq (u v : EuclideanSpace ℝ (Fin 2)) :
    dist u v ^ 2 = (u 0 - v 0) ^ 2 + (u 1 - v 1) ^ 2 := by
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
    Fin.sum_univ_two, Real.dist_eq, Real.dist_eq, sq_abs, sq_abs]

private lemma abs_cePert_sub_le (c : ℝ) (x y : EuclideanSpace ℝ (Fin 2)) :
    |ceBump (x 1 - c) * (ceBump (x 0 - 1 / 2) / 5000) -
      ceBump (y 1 - c) * (ceBump (y 0 - 1 / 2) / 5000)| ≤ (8 / 5000 : ℝ) * dist x y := by
  have hx0 : |x 0 - y 0| ≤ dist x y := by
    rw [dist_eq_norm, ← Real.norm_eq_abs]; exact PiLp.norm_apply_le (x - y) 0
  have hx1 : |x 1 - y 1| ≤ dist x y := by
    rw [dist_eq_norm, ← Real.norm_eq_abs]; exact PiLp.norm_apply_le (x - y) 1
  have hsplit : ceBump (x 1 - c) * (ceBump (x 0 - 1 / 2) / 5000) -
      ceBump (y 1 - c) * (ceBump (y 0 - 1 / 2) / 5000) =
      ceBump (x 1 - c) * ((ceBump (x 0 - 1 / 2) - ceBump (y 0 - 1 / 2)) / 5000) +
      (ceBump (x 1 - c) - ceBump (y 1 - c)) * (ceBump (y 0 - 1 / 2) / 5000) := by ring
  rw [hsplit]
  have ht1 : |ceBump (x 1 - c) * ((ceBump (x 0 - 1 / 2) - ceBump (y 0 - 1 / 2)) / 5000)| ≤
      (4 / 5000 : ℝ) * dist x y := by
    rw [abs_mul, abs_of_nonneg (ceBump_nonneg _), abs_div,
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 5000)]
    have hlip : |ceBump (x 0 - 1 / 2) - ceBump (y 0 - 1 / 2)| ≤ 4 * |x 0 - y 0| := by
      simpa using ceBump_lip (x 0 - 1 / 2) (y 0 - 1 / 2)
    have hle1 := ceBump_le_one (x 1 - c)
    have hnn := abs_nonneg (ceBump (x 0 - 1 / 2) - ceBump (y 0 - 1 / 2))
    nlinarith [ceBump_nonneg (x 1 - c)]
  have ht2 : |(ceBump (x 1 - c) - ceBump (y 1 - c)) * (ceBump (y 0 - 1 / 2) / 5000)| ≤
      (4 / 5000 : ℝ) * dist x y := by
    rw [abs_mul, abs_div, abs_of_nonneg (ceBump_nonneg _),
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 5000)]
    have hlip : |ceBump (x 1 - c) - ceBump (y 1 - c)| ≤ 4 * |x 1 - y 1| := by
      simpa using ceBump_lip (x 1 - c) (y 1 - c)
    have hle1 := ceBump_le_one (y 0 - 1 / 2)
    have hnn := abs_nonneg (ceBump (x 1 - c) - ceBump (y 1 - c))
    nlinarith [ceBump_nonneg (y 0 - 1 / 2)]
  exact (abs_add_le _ _).trans (by linarith)

private lemma int_sub_half_ge (m : ℤ) (k : ℤ) :
    (1 / 2 : ℝ) ≤ |(m : ℝ) - ((k : ℝ) + 1 / 2)| := by
  rcases le_or_gt m k with hmk | hkm
  · have hm : (m : ℝ) ≤ (k : ℝ) := by exact_mod_cast hmk
    rw [abs_sub_comm, abs_of_nonneg (by linarith)]
    linarith
  · have hm : (k : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hkm
    rw [abs_of_nonneg (by linarith)]
    linarith

private noncomputable def ceF (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![x 0, ceH (x 1)]

private noncomputable def ceG (i : ℤ) (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  if i = 0 then
    WithLp.toLp 2 ![x 0, ceH (x 1) + ceBump (x 1 - 1 / 2) * (ceBump (x 0 - 1 / 2) / 5000)]
  else if i = 1 then
    WithLp.toLp 2 ![x 0, ceH (x 1) - ceBump (x 1 - 17 / 2) * (ceBump (x 0 - 1 / 2) / 5000)]
  else ceF x

private lemma dist_ceF_bounds (x y : EuclideanSpace ℝ (Fin 2)) :
    (1 / 2 : ℝ) * dist x y ≤ dist (ceF x) (ceF y) ∧ dist (ceF x) (ceF y) ≤ dist x y := by
  obtain ⟨hlo, hhi⟩ := ceH_abs_bounds (x 1) (y 1)
  have hsq_lo : (1 / 4 : ℝ) * (x 1 - y 1) ^ 2 ≤ (ceH (x 1) - ceH (y 1)) ^ 2 := by
    have h1 : ((1 / 2 : ℝ) * |x 1 - y 1|) ^ 2 ≤ |ceH (x 1) - ceH (y 1)| ^ 2 :=
      pow_le_pow_left₀ (by positivity) hlo 2
    rw [mul_pow, sq_abs, sq_abs] at h1
    linarith
  have hsq_hi : (ceH (x 1) - ceH (y 1)) ^ 2 ≤ (x 1 - y 1) ^ 2 := by
    have h1 : |ceH (x 1) - ceH (y 1)| ^ 2 ≤ |x 1 - y 1| ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg _) hhi 2
    simpa [sq_abs] using h1
  have hfx : dist (ceF x) (ceF y) ^ 2 = (x 0 - y 0) ^ 2 + (ceH (x 1) - ceH (y 1)) ^ 2 := by
    simpa [ceF] using dist_fin2_sq (ceF x) (ceF y)
  have hxy : dist x y ^ 2 = (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 := dist_fin2_sq x y
  constructor
  · nlinarith [dist_nonneg (x := x) (y := y), dist_nonneg (x := ceF x) (y := ceF y),
      sq_nonneg (x 0 - y 0)]
  · nlinarith [dist_nonneg (x := x) (y := y), dist_nonneg (x := ceF x) (y := ceF y)]

private lemma biLipschitzWith_ceF : BiLipschitzWith 2 2 ceF := by
  refine biLipschitzWith_iff_dist.mpr fun x y ↦ ?_
  obtain ⟨hlo, hhi⟩ := dist_ceF_bounds x y
  norm_num
  constructor <;> linarith [dist_nonneg (x := x) (y := y)]

private lemma biLipschitzWith_cePert_map (c : ℝ) (sgn : ℝ) (hsgn : |sgn| ≤ 1) :
    BiLipschitzWith 1000 1000
      (fun x : EuclideanSpace ℝ (Fin 2) ↦
        WithLp.toLp 2 ![x 0, ceH (x 1) + sgn * (ceBump (x 1 - c) *
          (ceBump (x 0 - 1 / 2) / 5000))]) := by
  let g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun x ↦ WithLp.toLp 2 ![x 0, ceH (x 1) + sgn * (ceBump (x 1 - c) *
      (ceBump (x 0 - 1 / 2) / 5000))]
  refine biLipschitzWith_iff_dist.mpr fun x y ↦ ?_
  obtain ⟨hflo, hfhi⟩ := dist_ceF_bounds x y
  have hp := abs_cePert_sub_le c x y
  have hdiff : dist (g x - g y) (ceF x - ceF y) ≤ (8 / 5000 : ℝ) * dist x y := by
    have hsq : dist (g x - g y) (ceF x - ceF y) ^ 2 =
        (sgn * (ceBump (x 1 - c) * (ceBump (x 0 - 1 / 2) / 5000) -
          ceBump (y 1 - c) * (ceBump (y 0 - 1 / 2) / 5000))) ^ 2 := by
      rw [dist_fin2_sq]
      simp only [g, ceF, PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      ring
    have habs : |sgn * (ceBump (x 1 - c) * (ceBump (x 0 - 1 / 2) / 5000) -
        ceBump (y 1 - c) * (ceBump (y 0 - 1 / 2) / 5000))| ≤ (8 / 5000 : ℝ) * dist x y := by
      rw [abs_mul]
      calc |sgn| * |ceBump (x 1 - c) * (ceBump (x 0 - 1 / 2) / 5000) -
              ceBump (y 1 - c) * (ceBump (y 0 - 1 / 2) / 5000)|
        _ ≤ 1 * ((8 / 5000 : ℝ) * dist x y) :=
          mul_le_mul hsgn hp (abs_nonneg _) zero_le_one
        _ = (8 / 5000 : ℝ) * dist x y := one_mul _
    have hsq_le : dist (g x - g y) (ceF x - ceF y) ^ 2 ≤ ((8 / 5000 : ℝ) * dist x y) ^ 2 := by
      rw [hsq, ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) habs 2
    nlinarith [dist_nonneg (x := g x - g y) (y := ceF x - ceF y), dist_nonneg (x := x) (y := y)]
  have htri : |dist (g x) (g y) - dist (ceF x) (ceF y)| ≤ (8 / 5000 : ℝ) * dist x y := by
    have h1 : |‖g x - g y‖ - ‖ceF x - ceF y‖| ≤ ‖(g x - g y) - (ceF x - ceF y)‖ :=
      abs_norm_sub_norm_le _ _
    simpa only [dist_eq_norm] using h1.trans (by simpa only [dist_eq_norm] using hdiff)
  rw [abs_le] at htri
  norm_num
  constructor <;> linarith [dist_nonneg (x := x) (y := y)]

private lemma biLipschitzWith_ceG (i : ℤ) : BiLipschitzWith 1000 1000 (ceG i) := by
  by_cases h0 : i = 0
  · subst h0
    have hfun : ceG 0 = fun x ↦ WithLp.toLp 2 ![x 0, ceH (x 1) +
        1 * (ceBump (x 1 - 1 / 2) * (ceBump (x 0 - 1 / 2) / 5000))] := by
      funext x; simp [ceG]
    rw [hfun]; exact biLipschitzWith_cePert_map (1 / 2) 1 (by norm_num)
  · by_cases h1 : i = 1
    · subst h1
      have hfun : ceG 1 = fun x ↦ WithLp.toLp 2 ![x 0, ceH (x 1) +
          (-1) * (ceBump (x 1 - 17 / 2) * (ceBump (x 0 - 1 / 2) / 5000))] := by
        funext x; simp [ceG, sub_eq_add_neg]
      rw [hfun]; exact biLipschitzWith_cePert_map (17 / 2) (-1) (by norm_num)
    · have hfun : ceG i = ceF := by funext x; simp [ceG, h0, h1]
      rw [hfun]; exact biLipschitzWith_ceF.mono (by norm_num) (by norm_num)

private lemma ceG_eqOn_intLattice (i : ℤ) : Set.EqOn (ceG i) ceF (euclideanIntLattice 2) := by
  intro x hx
  rcases hx 1 with ⟨m, hm⟩
  have hm1 : (1 / 2 : ℝ) ≤ |x 1 - 1 / 2| := by
    have h := int_sub_half_ge m 0
    rw [Int.cast_zero, zero_add] at h
    rwa [hm]
  have hm17 : (1 / 2 : ℝ) ≤ |x 1 - 17 / 2| := by
    have h8 : ((8 : ℤ) : ℝ) + 1 / 2 = 17 / 2 := by norm_num
    rw [hm, ← h8]; exact int_sub_half_ge m 8
  have hb0 : ceBump (x 1 - 1 / 2) = 0 := ceBump_eq_zero_of_ge (by linarith)
  have hb1 : ceBump (x 1 - 17 / 2) = 0 := ceBump_eq_zero_of_ge (by linarith)
  dsimp only [ceG, ceF]
  split_ifs
  · rw [hb0]; simp
  · rw [hb1]; simp
  · rfl

private lemma ceG_zero_pair {a b : EuclideanSpace ℝ (Fin 2)} (ha : a ∈ euclideanIntLattice 2)
    (hb1 : b 1 = 1 / 2) :
    dist a b ≤ 2 * dist (ceG 0 a) (ceG 0 b) ∧ dist (ceG 0 a) (ceG 0 b) ≤ 2 * dist a b := by
  have hGa : ceG 0 a = ceF a := ceG_eqOn_intLattice 0 ha
  have hGb : ceG 0 b = WithLp.toLp 2 ![b 0, ceH (1 / 2) + ceBump (b 0 - 1 / 2) / 5000] := by
    have hcz : ceBump (1 / 2 - 1 / 2) = 1 := by norm_num [ceBump]
    dsimp only [ceG]
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), hb1, hcz, one_mul]
  by_cases hbu : 1 / 4 ≤ |b 0 - 1 / 2|
  · have hzero : ceBump (b 0 - 1 / 2) = 0 := ceBump_eq_zero_of_ge hbu
    have hGb' : ceG 0 b = ceF b := by rw [hGb, hzero]; simp [ceF, hb1]
    rw [hGa, hGb']
    obtain ⟨hlo, hhi⟩ := dist_ceF_bounds a b
    constructor <;> linarith [dist_nonneg (x := a) (y := b)]
  · push Not at hbu
    rcases ha 0 with ⟨n, hn⟩
    rcases ha 1 with ⟨m, hm⟩
    have hna : (1 / 4 : ℝ) ≤ |a 0 - b 0| := by
      rw [abs_lt] at hbu
      rcases le_or_gt n 0 with hn0 | hn1
      · have hn' : (n : ℝ) ≤ 0 := by exact_mod_cast hn0
        rw [abs_sub_comm, abs_of_nonneg (by linarith [hn, hn', hbu.1])]; linarith [hn, hn', hbu.1]
      · have hn' : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
        rw [abs_of_nonneg (by linarith [hn, hn', hbu.2])]; linarith [hn, hn', hbu.2]
    have hma : (1 / 2 : ℝ) ≤ |a 1 - b 1| := by
      have h := int_sub_half_ge m 0
      rw [Int.cast_zero, zero_add] at h
      rwa [hm, hb1]
    set δ : ℝ := ceBump (b 0 - 1 / 2) / 5000
    have hδ0 : 0 ≤ δ := div_nonneg (ceBump_nonneg _) (by norm_num)
    have hδ1 : δ ≤ 1 / 5000 := div_le_div_of_nonneg_right (ceBump_le_one _) (by norm_num)
    have habs_le : |a 1 - 1 / 2| ≤ dist a b := by
      rw [← hb1, dist_eq_norm, ← Real.norm_eq_abs]; exact PiLp.norm_apply_le (a - b) 1
    have hdist_ge : (1 / 2 : ℝ) ≤ dist a b := by rw [hb1] at hma; linarith
    have hGsq : dist (ceG 0 a) (ceG 0 b) ^ 2 =
        (a 0 - b 0) ^ 2 + (ceH (a 1) - (ceH (1 / 2) + δ)) ^ 2 := by
      rw [hGa, hGb, dist_fin2_sq]; simp [ceF]
    have habsq : dist a b ^ 2 = (a 0 - b 0) ^ 2 + (a 1 - 1 / 2) ^ 2 := by
      rw [dist_fin2_sq, hb1]
    have hup : dist (ceG 0 a) (ceG 0 b) ≤ 2 * dist a b := by
      have hce := (ceH_abs_bounds (a 1) (1 / 2)).2
      have htri : |ceH (a 1) - (ceH (1 / 2) + δ)| ≤ |a 1 - 1 / 2| + δ := by
        calc |ceH (a 1) - (ceH (1 / 2) + δ)|
          _ = |(ceH (a 1) - ceH (1 / 2)) - δ| := by ring_nf
          _ ≤ |ceH (a 1) - ceH (1 / 2)| + |δ| := abs_sub _ _
          _ ≤ |a 1 - 1 / 2| + δ := by rw [abs_of_nonneg hδ0]; linarith
      have hsq : (ceH (a 1) - (ceH (1 / 2) + δ)) ^ 2 ≤ (|a 1 - 1 / 2| + δ) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) htri 2
      have hsq' : dist (ceG 0 a) (ceG 0 b) ^ 2 ≤ (2 * dist a b) ^ 2 := by
        rw [hGsq]
        nlinarith [sq_abs (a 1 - 1 / 2), habsq, dist_nonneg (x := a) (y := b)]
      nlinarith [dist_nonneg (x := ceG 0 a) (y := ceG 0 b), dist_nonneg (x := a) (y := b)]
    have hlo : dist a b ≤ 2 * dist (ceG 0 a) (ceG 0 b) := by
      have hsq_goal : (1 / 4 : ℝ) * dist a b ^ 2 ≤ dist (ceG 0 a) (ceG 0 b) ^ 2 := by
        rw [hGsq, habsq]
        by_cases hm0 : m ≤ 0
        · have hmR : a 1 ≤ 0 := by rw [hm]; exact_mod_cast hm0
          have hce := (ceH_sub_bounds (by linarith : a 1 ≤ 1 / 2)).1
          nlinarith [sq_nonneg (a 0 - b 0)]
        · by_cases hm9 : m ≤ 9
          · have hm1 : (1 : ℝ) ≤ a 1 := by rw [hm]; exact_mod_cast (by omega : 1 ≤ m)
            have hm9' : a 1 ≤ 9 := by rw [hm]; exact_mod_cast hm9
            have hce := (ceH_sub_bounds (by linarith : (1 / 2 : ℝ) ≤ a 1)).1
            have hna_sq : (1 / 16 : ℝ) ≤ (a 0 - b 0) ^ 2 := by
              rw [← sq_abs]; nlinarith [abs_nonneg (a 0 - b 0)]
            nlinarith
          · have hm10 : (10 : ℝ) ≤ a 1 := by rw [hm]; exact_mod_cast (by omega : 10 ≤ m)
            have hce_m : ceH (a 1) = a 1 - 9 / 2 := by
              dsimp only [ceH]
              rw [min_eq_left (by linarith), max_eq_right (by norm_num)]; ring
            have hce_half : ceH (1 / 2) = 1 / 4 := by norm_num [ceH]
            rw [hce_m, hce_half]
            nlinarith [sq_nonneg (a 0 - b 0)]
      nlinarith [dist_nonneg (x := ceG 0 a) (y := ceG 0 b), dist_nonneg (x := a) (y := b)]
    exact ⟨hlo, hup⟩

private lemma ceG_one_pair {a b : EuclideanSpace ℝ (Fin 2)} (ha : a ∈ euclideanIntLattice 2)
    (hb1 : b 1 = 17 / 2) :
    dist a b ≤ 2 * dist (ceG 1 a) (ceG 1 b) ∧ dist (ceG 1 a) (ceG 1 b) ≤ 2 * dist a b := by
  have hGa : ceG 1 a = ceF a := ceG_eqOn_intLattice 1 ha
  have hGb : ceG 1 b = WithLp.toLp 2 ![b 0, ceH (17 / 2) - ceBump (b 0 - 1 / 2) / 5000] := by
    have hcz : ceBump (17 / 2 - 17 / 2) = 1 := by norm_num [ceBump]
    dsimp only [ceG]
    rw [ite_eq_right_iff.mpr (by omega), ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), hb1, hcz,
      one_mul]
  by_cases hbu : 1 / 4 ≤ |b 0 - 1 / 2|
  · have hzero : ceBump (b 0 - 1 / 2) = 0 := ceBump_eq_zero_of_ge hbu
    have hGb' : ceG 1 b = ceF b := by rw [hGb, hzero]; simp [ceF, hb1]
    rw [hGa, hGb']
    obtain ⟨hlo, hhi⟩ := dist_ceF_bounds a b
    constructor <;> linarith [dist_nonneg (x := a) (y := b)]
  · push Not at hbu
    rcases ha 0 with ⟨n, hn⟩
    rcases ha 1 with ⟨m, hm⟩
    have hna : (1 / 4 : ℝ) ≤ |a 0 - b 0| := by
      rw [abs_lt] at hbu
      rcases le_or_gt n 0 with hn0 | hn1
      · have hn' : (n : ℝ) ≤ 0 := by exact_mod_cast hn0
        rw [abs_sub_comm, abs_of_nonneg (by linarith [hn, hn', hbu.1])]; linarith [hn, hn', hbu.1]
      · have hn' : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
        rw [abs_of_nonneg (by linarith [hn, hn', hbu.2])]; linarith [hn, hn', hbu.2]
    have hma : (1 / 2 : ℝ) ≤ |a 1 - b 1| := by
      have h8 : ((8 : ℤ) : ℝ) + 1 / 2 = 17 / 2 := by norm_num
      rw [hm, hb1, ← h8]; exact int_sub_half_ge m 8
    set δ : ℝ := ceBump (b 0 - 1 / 2) / 5000
    have hδ0 : 0 ≤ δ := div_nonneg (ceBump_nonneg _) (by norm_num)
    have hδ1 : δ ≤ 1 / 5000 := div_le_div_of_nonneg_right (ceBump_le_one _) (by norm_num)
    have habs_le : |a 1 - 17 / 2| ≤ dist a b := by
      rw [← hb1, dist_eq_norm, ← Real.norm_eq_abs]; exact PiLp.norm_apply_le (a - b) 1
    have hdist_ge : (1 / 2 : ℝ) ≤ dist a b := by rw [hb1] at hma; linarith
    have hGsq : dist (ceG 1 a) (ceG 1 b) ^ 2 =
        (a 0 - b 0) ^ 2 + (ceH (a 1) - (ceH (17 / 2) - δ)) ^ 2 := by
      rw [hGa, hGb, dist_fin2_sq]; simp [ceF]
    have habsq : dist a b ^ 2 = (a 0 - b 0) ^ 2 + (a 1 - 17 / 2) ^ 2 := by
      rw [dist_fin2_sq, hb1]
    have hup : dist (ceG 1 a) (ceG 1 b) ≤ 2 * dist a b := by
      have hce := (ceH_abs_bounds (a 1) (17 / 2)).2
      have htri : |ceH (a 1) - (ceH (17 / 2) - δ)| ≤ |a 1 - 17 / 2| + δ := by
        calc |ceH (a 1) - (ceH (17 / 2) - δ)|
          _ = |(ceH (a 1) - ceH (17 / 2)) + δ| := by ring_nf
          _ ≤ |ceH (a 1) - ceH (17 / 2)| + |δ| := abs_add_le _ _
          _ ≤ |a 1 - 17 / 2| + δ := by rw [abs_of_nonneg hδ0]; linarith
      have hsq : (ceH (a 1) - (ceH (17 / 2) - δ)) ^ 2 ≤ (|a 1 - 17 / 2| + δ) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) htri 2
      have hsq' : dist (ceG 1 a) (ceG 1 b) ^ 2 ≤ (2 * dist a b) ^ 2 := by
        rw [hGsq]
        nlinarith [sq_abs (a 1 - 17 / 2), habsq, dist_nonneg (x := a) (y := b)]
      nlinarith [dist_nonneg (x := ceG 1 a) (y := ceG 1 b), dist_nonneg (x := a) (y := b)]
    have hlo : dist a b ≤ 2 * dist (ceG 1 a) (ceG 1 b) := by
      have hsq_goal : (1 / 4 : ℝ) * dist a b ^ 2 ≤ dist (ceG 1 a) (ceG 1 b) ^ 2 := by
        rw [hGsq, habsq]
        by_cases hm9 : 9 ≤ m
        · have hmR : (9 : ℝ) ≤ a 1 := by rw [hm]; exact_mod_cast hm9
          have hce := (ceH_sub_bounds (by linarith : (17 / 2 : ℝ) ≤ a 1)).1
          nlinarith [sq_nonneg (a 0 - b 0)]
        · by_cases hm0 : 0 ≤ m
          · have hm0' : (0 : ℝ) ≤ a 1 := by rw [hm]; exact_mod_cast hm0
            have hm8' : a 1 ≤ 8 := by rw [hm]; exact_mod_cast (by omega : m ≤ 8)
            have hce := (ceH_sub_bounds (by linarith : a 1 ≤ 17 / 2)).1
            have hna_sq : (1 / 16 : ℝ) ≤ (a 0 - b 0) ^ 2 := by
              rw [← sq_abs]; nlinarith [abs_nonneg (a 0 - b 0)]
            nlinarith
          · have hm_neg : a 1 ≤ -1 := by rw [hm]; exact_mod_cast (by omega : m ≤ -1)
            have hce_m : ceH (a 1) = a 1 := by
              dsimp only [ceH]
              rw [min_eq_right (by linarith), max_eq_left (by linarith)]; ring
            have hce_17 : ceH (17 / 2) = 17 / 4 := by norm_num [ceH]
            rw [hce_m, hce_17]
            nlinarith [sq_nonneg (a 0 - b 0)]
      nlinarith [dist_nonneg (x := ceG 1 a) (y := ceG 1 b), dist_nonneg (x := a) (y := b)]
    exact ⟨hlo, hup⟩

private lemma ceG_biLipschitzOn_two (i : ℤ) :
    BiLipschitzOnWith 2 2 (ceG i)
      (euclideanIntLattice 2 ∪ horizSlice (by omega : 0 < 2) {(8 : ℝ) * i + 1 / 2}) := by
  refine biLipschitzOnWith_iff_dist.mpr fun x hx y hy ↦ ?_
  have hpair : ∀ (a b : EuclideanSpace ℝ (Fin 2)),
      a ∈ euclideanIntLattice 2 →
      b ∈ horizSlice (by omega : 0 < 2) {(8 : ℝ) * i + 1 / 2} →
      dist a b ≤ (2 : ℝ) * dist (ceG i a) (ceG i b) ∧
      dist (ceG i a) (ceG i b) ≤ (2 : ℝ) * dist a b := by
    intro a b ha hb
    have hbl : b 1 = 8 * (i : ℝ) + 1 / 2 := hb
    by_cases hi0 : i = 0
    · subst hi0; exact ceG_zero_pair ha (by linarith)
    · by_cases hi1 : i = 1
      · subst hi1; exact ceG_one_pair ha (by linarith)
      · have hGa : ceG i a = ceF a := ceG_eqOn_intLattice i ha
        have hGb : ceG i b = ceF b := by simp [ceG, hi0, hi1]
        rw [hGa, hGb]
        obtain ⟨hlo, hhi⟩ := dist_ceF_bounds a b
        constructor <;> linarith [dist_nonneg (x := a) (y := b)]
  rcases hx with hxL | hxH <;> rcases hy with hyL | hyH
  · rw [ceG_eqOn_intLattice i hxL, ceG_eqOn_intLattice i hyL]
    simpa using biLipschitzWith_iff_dist.mp biLipschitzWith_ceF x y
  · simpa using hpair x y hxL hyH
  · rw [dist_comm x y, dist_comm (ceG i x) (ceG i y)]
    simpa using hpair y x hyL hxH
  · have hx1 : x 1 = 8 * (i : ℝ) + 1 / 2 := hxH
    have hy1 : y 1 = 8 * (i : ℝ) + 1 / 2 := hyH
    have hxy : dist x y ^ 2 = (x 0 - y 0) ^ 2 := by rw [dist_fin2_sq, hx1, hy1]; ring
    have hlip_sq : ((ceBump (x 0 - 1 / 2) - ceBump (y 0 - 1 / 2)) / 5000) ^ 2 ≤
        (x 0 - y 0) ^ 2 := by
      have hlip : |ceBump (x 0 - 1 / 2) - ceBump (y 0 - 1 / 2)| ≤ 4 * |x 0 - y 0| := by
        simpa using ceBump_lip (x 0 - 1 / 2) (y 0 - 1 / 2)
      have h1 : |(ceBump (x 0 - 1 / 2) - ceBump (y 0 - 1 / 2)) / 5000| ≤ |x 0 - y 0| := by
        rw [abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 5000)]
        linarith [abs_nonneg (x 0 - y 0)]
      simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h1 2
    have hGxy : dist (ceG i x) (ceG i y) ^ 2 ≤ 4 * (x 0 - y 0) ^ 2 ∧
        (x 0 - y 0) ^ 2 ≤ dist (ceG i x) (ceG i y) ^ 2 := by
      dsimp only [ceG]
      split_ifs with h0 h1
      · subst h0
        have hx1' : x 1 = 1 / 2 := by linarith
        have hy1' : y 1 = 1 / 2 := by linarith
        have hcz : ceBump (1 / 2 - 1 / 2) = 1 := by norm_num [ceBump]
        rw [dist_fin2_sq]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hx1', hy1', hcz, one_mul]
        have hsub : ceH (1 / 2) + ceBump (x 0 - 1 / 2) / 5000 -
            (ceH (1 / 2) + ceBump (y 0 - 1 / 2) / 5000) =
            (ceBump (x 0 - 1 / 2) - ceBump (y 0 - 1 / 2)) / 5000 := by ring
        rw [hsub]
        constructor <;> nlinarith [sq_nonneg (x 0 - y 0)]
      · subst h1
        have hx1' : x 1 = 17 / 2 := by linarith
        have hy1' : y 1 = 17 / 2 := by linarith
        have hcz : ceBump (17 / 2 - 17 / 2) = 1 := by norm_num [ceBump]
        rw [dist_fin2_sq]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hx1', hy1', hcz, one_mul]
        have hsub : ceH (17 / 2) - ceBump (x 0 - 1 / 2) / 5000 -
            (ceH (17 / 2) - ceBump (y 0 - 1 / 2) / 5000) =
            -((ceBump (x 0 - 1 / 2) - ceBump (y 0 - 1 / 2)) / 5000) := by ring
        rw [hsub, neg_sq]
        constructor <;> nlinarith [sq_nonneg (x 0 - y 0)]
      · rw [dist_fin2_sq]
        simp only [ceF, Matrix.cons_val_zero, Matrix.cons_val_one, hx1, hy1, sub_self,
          ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
        constructor <;> nlinarith [sq_nonneg (x 0 - y 0)]
    norm_num
    constructor <;>
      nlinarith [dist_nonneg (x := x) (y := y), dist_nonneg (x := ceG i x) (y := ceG i y)]

/-- Counterexample showing that Lemma `\label{lemma:far_apart_bilipschitz}` (invoked without
verifying `K ≤ J` in the proof of Theorem `\label{thm:conjectures_imply_full_solution}`,
`ddim_p.tex:967–973`) fails when `J < K`: at `d = 2`, `L = 2`, `J = 20001 / 10000`, `K = 1000`,
and `T = 8`, there exist an `L`-bi-Lipschitz map `f` on `ℤ^2` and global `K`-bi-Lipschitz maps
`G i` agreeing with `f` on `ℤ^2`, `J`-bi-Lipschitz on `ℤ^2 ∪ H i`, and preserving complement
components of `H i`, yet no `J`-bi-Lipschitz amalgamation on
`ℤ^2 ∪ (ℝ × (8 ℤ + 1/2))` exists. -/
theorem far_apart_bilipschitz_without_K_le_J_counterexample :
    let d : ℕ := 2
    let hd0 : 0 < d := by omega
    let L : ℝ≥0 := 2
    let J : ℝ≥0 := ⟨(20001 : ℝ) / 10000, by norm_num⟩
    let K : ℝ≥0 := 1000
    let T : ℕ := 8
    (1 ≤ L ∧ L < K ∧ L < J ∧ J < K) ∧
    (K : ℝ) * Real.sqrt d * (1 + (J : ℝ) * L) / ((K : ℝ) - L) ≤ (T : ℝ) ∧
    ∃ (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
      (G : ℤ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)),
      BiLipschitzOnWith L L f (euclideanIntLattice d) ∧
      (∀ i : ℤ, BiLipschitzWith K K (G i)) ∧
      (∀ i : ℤ, Set.EqOn (G i) f (euclideanIntLattice d)) ∧
      (∀ i : ℤ, BiLipschitzOnWith J J (G i)
        (euclideanIntLattice d ∪ horizSlice hd0 {(T : ℝ) * i + 1 / 2})) ∧
      (∀ i : ℤ, BiLipschitzOnWith K K (G i) (horizSlice hd0 {(T : ℝ) * i + 1 / 2})) ∧
      (∀ i : ℤ, ∀ x ∈ euclideanIntLattice d, ∀ y ∈ euclideanIntLattice d,
        SameComponentIn (horizSlice hd0 {(T : ℝ) * i + 1 / 2})ᶜ x y ↔
        SameComponentIn (G i '' horizSlice hd0 {(T : ℝ) * i + 1 / 2})ᶜ (f x) (f y)) ∧
      ¬ ∃ Fbar : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d),
        (∀ i : ℤ, Set.EqOn Fbar (G i)
          (euclideanIntLattice d ∪ horizSlice hd0 {(T : ℝ) * i + 1 / 2})) ∧
        BiLipschitzOnWith J J Fbar (euclideanIntLattice d ∪ horizSlice hd0 (periodicGrid T)) := by
  intro d hd0 L J K T
  have hJcoe : (J : ℝ) = 20001 / 10000 := rfl
  have hconsts : 1 ≤ L ∧ L < K ∧ L < J ∧ J < K := by
    refine ⟨by norm_num [L], by norm_num [L, K], ?_, ?_⟩
    · exact NNReal.coe_lt_coe.mp (by rw [hJcoe]; norm_num [L])
    · exact NNReal.coe_lt_coe.mp (by rw [hJcoe]; norm_num [K])
  have hT_ge : (K : ℝ) * Real.sqrt d * (1 + (J : ℝ) * L) / ((K : ℝ) - L) ≤ (T : ℝ) := by
    have hKL : (0 : ℝ) < (K : ℝ) - L := by norm_num [K, L]
    rw [div_le_iff₀ hKL]
    have hsq : ((K : ℝ) * Real.sqrt d * (1 + (J : ℝ) * L)) ^ 2 ≤
        ((T : ℝ) * ((K : ℝ) - L)) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num [d] : (0 : ℝ) ≤ d), hJcoe]
      norm_num [d, L, K, T]
    have hnn1 : 0 ≤ (K : ℝ) * Real.sqrt d * (1 + (J : ℝ) * L) := by positivity
    have hnn2 : 0 ≤ (T : ℝ) * ((K : ℝ) - L) := by positivity
    nlinarith
  have h2J : (2 : ℝ≥0) ≤ J := NNReal.coe_le_coe.mp (by rw [hJcoe]; norm_num)
  refine ⟨hconsts, hT_ge, ceF, ceG, biLipschitzWith_ceF.biLipschitzOnWith, biLipschitzWith_ceG,
    ceG_eqOn_intLattice, fun i ↦ (ceG_biLipschitzOn_two i).mono_consts h2J h2J,
    fun i ↦ (biLipschitzWith_ceG i).biLipschitzOnWith, ?_, ?_⟩
  · intro i x hx y hy
    let e := biLipschitzWith_toHomeomorphEuclidean (biLipschitzWith_ceG i)
    have hcomp := (homeomorph_sameComponentIn_compl_image_iff e
      (H := horizSlice hd0 {(T : ℝ) * i + 1 / 2}) (x := x) (y := y)).symm
    have hex : e x = ceF x := ceG_eqOn_intLattice i hx
    have hey : e y = ceF y := ceG_eqOn_intLattice i hy
    have himg : e '' horizSlice hd0 {(T : ℝ) * i + 1 / 2} =
        ceG i '' horizSlice hd0 {(T : ℝ) * i + 1 / 2} := rfl
    rwa [himg, hex, hey] at hcomp
  · rintro ⟨Fbar, hFbar_eq, hFbar_bi⟩
    let p : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 2, 1 / 2]
    let q : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 2, 17 / 2]
    have hpH : p ∈ horizSlice hd0 {(T : ℝ) * (0 : ℤ) + 1 / 2} := by
      change (1 / 2 : ℝ) = (8 : ℝ) * (0 : ℤ) + 1 / 2; norm_num
    have hqH : q ∈ horizSlice hd0 {(T : ℝ) * (1 : ℤ) + 1 / 2} := by
      change (17 / 2 : ℝ) = (8 : ℝ) * (1 : ℤ) + 1 / 2; norm_num
    have hp_mem : p ∈ euclideanIntLattice 2 ∪ horizSlice hd0 (periodicGrid T) :=
      Or.inr ⟨0, hpH⟩
    have hq_mem : q ∈ euclideanIntLattice 2 ∪ horizSlice hd0 (periodicGrid T) :=
      Or.inr ⟨1, hqH⟩
    have hFp : Fbar p = ceG 0 p := hFbar_eq 0 (Or.inr hpH)
    have hFq : Fbar q = ceG 1 q := hFbar_eq 1 (Or.inr hqH)
    have hdpq : dist p q = 8 := by
      have hsq : dist p q ^ 2 = 8 ^ 2 := by rw [dist_fin2_sq]; norm_num [p, q]
      nlinarith [dist_nonneg (x := p) (y := q)]
    have hdF : dist (Fbar p) (Fbar q) = 9999 / 2500 := by
      have hsq : dist (Fbar p) (Fbar q) ^ 2 = (9999 / 2500 : ℝ) ^ 2 := by
        rw [hFp, hFq, dist_fin2_sq]
        norm_num [ceG, p, q, ceH, ceBump]
      nlinarith [dist_nonneg (x := Fbar p) (y := Fbar q)]
    have hlo := (biLipschitzOnWith_iff_dist.mp hFbar_bi p hp_mem q hq_mem).1
    rw [hdpq, hdF, hJcoe] at hlo
    norm_num at hlo

end FarApartCounterexample

end Papers.arxiv_2507_22007
