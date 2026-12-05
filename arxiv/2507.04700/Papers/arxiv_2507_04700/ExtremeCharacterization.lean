module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arpita Mal, "Joint numerical radius of
   Tuples: Extreme points, subdifferential set and Gateaux derivative", arXiv:2507.04700,
   https://arxiv.org/abs/2507.04700v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.NormedSpace.Polyhedral
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2507_04700.ExtremePoints

import Mathlib.Analysis.Convex.StrictConvexBetween
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Characterization of Dual Unit Ball Extreme Points for Smooth, Polyhedral, and 2D Spaces

Formalization of Section 2 (Theorem 2.6 and Corollaries 2.7–2.8) of Arpita Mal, *Joint numerical
radius of Tuples: Extreme points, subdifferential set and Gateaux derivative* (`arXiv:2507.04700`,
lines 190–294), using `unitBallExposed` from `Defs.lean`.

## Main declarations

* `Papers.arxiv_2507_04700.rankOneTupleFunctional_mem_dualUnitBallExt_of_smooth` (Theorem 2.6(i)):
  sufficiency of smoothness of `x` or `x*` (`NormedSpace.IsSmoothAt`) for
  `(α_1 x* ⊗ x, ..., α_d x* ⊗ x) ∈ E_{Z*}`.
* `Papers.arxiv_2507_04700.rankOneTupleFunctional_mem_dualUnitBallExt_of_exposed`
  (Theorem 2.6(ii)): sufficiency of exposedness (`unitBallExposed`) of `x` for
  `(α_1 x* ⊗ x, ..., α_d x* ⊗ x) ∈ E_{Z*}`.
* `Papers.arxiv_2507_04700.dualUnitBallExt_eq_udSet_of_smooth_or_polyhedral_or_finrank_two`
  (Corollary 2.7): exact characterization `E_{Z*} = U_d` when `X` is smooth, `X*` is smooth, `X` is
  polyhedral, or `dim X = 2`.
* `Papers.arxiv_2507_04700.dualUnitBallExt_hilbert`,
  `Papers.arxiv_2507_04700.dualUnitBallExt_hilbert_fin_one` (Corollary 2.8): Hilbert-space and
  `d = 1` characterizations of `E_{Z*}`.
* `Papers.arxiv_2507_04700.dualUnitBallExt_witness`: non-degenerate joint-hypothesis witness
  instantiating `dualUnitBallExt_eq_udSet_of_smooth_or_polyhedral_or_finrank_two` on `ℝ × ℝ` and
  `EuclideanSpace ℂ (Fin 2)` with `d = 2` and `p = 2`.

## Source correspondence

Read against `subdiff.tex` (Section 2, lines 190–294):
* Lines 190, 246–247: `unitBallExposed` (defined in `Defs.lean`).
* Lines 192–245 (`\label{th-05}` (i)): `rankOneTupleFunctional_mem_dualUnitBallExt_of_smooth`.
* Lines 192–197, 246–258 (`\label{th-05}` (ii)):
  `rankOneTupleFunctional_mem_dualUnitBallExt_of_exposed`.
* Lines 261–275:
  `dualUnitBallExt_eq_udSet_of_smooth_or_polyhedral_or_finrank_two`.
* Lines 279–284: `dualUnitBallExt_hilbert`, `dualUnitBallExt_hilbert_fin_one`.

## Formalization Notes

None in this module; see `Papers/arxiv_2507_04700/README.md` (`## Formalization Notes`) for
discrepancies in Section 3.
-/

namespace Papers.arxiv_2507_04700

public section

open Filter Set Topology
open scoped NNReal InnerProductSpace

section ExposedPoints

variable {𝕜 : Type*} [RCLike 𝕜]

private lemma eq_of_mem_extremePoints_of_sum_smul_eq {E : Type*} [AddCommGroup E] [Module ℝ E]
    {K : Set E} (hK : Convex ℝ K) {e : E} (he : e ∈ K.extremePoints ℝ)
    {ι : Type*} (s : Finset ι) {w : ι → ℝ} {z : ι → E}
    (hw_nn : ∀ i ∈ s, 0 ≤ w i) (hw_sum : ∑ i ∈ s, w i = 1) (hz_mem : ∀ i ∈ s, z i ∈ K)
    (hcomb : ∑ i ∈ s, w i • z i = e) {j : ι} (hj : j ∈ s) (hwj : w j ≠ 0) :
    z j = e := by
  classical
  have hwj_pos : 0 < w j := lt_of_le_of_ne (hw_nn j hj) (Ne.symm hwj)
  have hwj_le : w j ≤ 1 := by
    rw [← hw_sum]
    exact Finset.single_le_sum hw_nn hj
  rcases eq_or_lt_of_le hwj_le with hwj_eq | hwj_lt
  · have hrest : ∀ i ∈ s, i ≠ j → w i = 0 := by
      intro i hi hij
      have hsub : ∑ k ∈ s.erase j, w k = 0 := by
        have := Finset.add_sum_erase s w hj
        linarith
      exact (Finset.sum_eq_zero_iff_of_nonneg fun k hk ↦
        hw_nn k (Finset.mem_of_mem_erase hk)).mp hsub i (Finset.mem_erase.mpr ⟨hij, hi⟩)
    rw [← hcomb, ← Finset.add_sum_erase s (fun i ↦ w i • z i) hj, hwj_eq, one_smul]
    have hzero : ∑ i ∈ s.erase j, w i • z i = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by
        rw [hrest i (Finset.mem_of_mem_erase hi) (Finset.ne_of_mem_erase hi), zero_smul]
    rw [hzero, add_zero]
  · let r : ℝ := 1 - w j
    have hr_pos : 0 < r := sub_pos.mpr hwj_lt
    let y : E := ∑ i ∈ s.erase j, (w i / r) • z i
    have hy_mem : y ∈ K := by
      refine hK.sum_mem (fun i hi ↦ div_nonneg (hw_nn i (Finset.mem_of_mem_erase hi)) hr_pos.le)
        ?_ (fun i hi ↦ hz_mem i (Finset.mem_of_mem_erase hi))
      rw [← Finset.sum_div, ← Finset.add_sum_erase s w hj] at *
      have hsum_er : ∑ i ∈ s.erase j, w i = r := by linarith
      rw [hsum_er, div_self hr_pos.ne']
    have he_open : e ∈ openSegment ℝ y (z j) := by
      rw [openSegment_eq_image]
      refine ⟨w j, ⟨hwj_pos, hwj_lt⟩, ?_⟩
      have hsmul_y : r • y = ∑ i ∈ s.erase j, w i • z i := by
        simp only [y, Finset.smul_sum, smul_smul, mul_div_cancel₀ _ hr_pos.ne']
      calc (1 - w j) • y + w j • z j = r • y + w j • z j := rfl
        _ = ∑ i ∈ s.erase j, w i • z i + w j • z j := by rw [hsmul_y]
        _ = w j • z j + ∑ i ∈ s.erase j, w i • z i := add_comm _ _
        _ = ∑ i ∈ s, w i • z i := Finset.add_sum_erase s (fun i ↦ w i • z i) hj
        _ = e := hcomb
    exact (mem_extremePoints_iff_left.mp he).2 (z j) (hz_mem j hj) y hy_mem
      (openSegment_symm ℝ y (z j) ▸ he_open)

private lemma eq_smul_of_lpNorm_eq_one_of_inner_eq {d : ℕ} {p : ℝ}
    (hp : 1 < p) {α α' : Fin d → 𝕜} (hα : lpNorm (Real.conjExponent p) α = 1)
    (hα' : lpNorm (Real.conjExponent p) α' = 1)
    (hinner : ‖∑ i : Fin d, α' i * dualLpConjVec p α i‖ = 1) :
    ∃ μ : 𝕜, ‖μ‖ = 1 ∧ α' = μ • α := by
  have hq : 1 < Real.conjExponent p := one_lt_conjExponent hp
  have hq0 : 0 < Real.conjExponent p := by linarith
  have hconj := Real.HolderConjugate.conjExponent hp
  let β : Fin d → 𝕜 := dualLpConjVec p α
  have hβ_lp : lpNorm p β = 1 := lpNorm_dualLpConjVec_eq_one hp hα
  have hαβ : ∑ i : Fin d, α i * β i = 1 := sum_mul_dualLpConjVec_eq_one hp hα
  let ω : 𝕜 := ∑ i : Fin d, α' i * β i
  have hω : ‖ω‖ = 1 := hinner
  let γ : Fin d → 𝕜 := star ω • α'
  have hγ_lp : lpNorm (Real.conjExponent p) γ = 1 := by
    rw [lpNorm_smul hq0, norm_star, hω, one_mul, hα']
  have hγβ : ∑ i : Fin d, γ i * β i = 1 := by
    have hsum : ∑ i : Fin d, γ i * β i = star ω * ω := by
      simp only [γ, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, ω]
    rw [hsum, RCLike.star_def, RCLike.conj_mul, hω]
    norm_num
  have hsum_lp : lpNorm (Real.conjExponent p) (γ + α) = 2 := by
    refine le_antisymm ?_ ?_
    · calc lpNorm (Real.conjExponent p) (γ + α) ≤
      lpNorm (Real.conjExponent p) γ + lpNorm (Real.conjExponent p) α :=
            lpNorm_add_le hq.le γ α
        _ = 1 + 1 := by rw [hγ_lp, hα]
        _ = 2 := by norm_num
    · have h2 : (2 : 𝕜) = ∑ i : Fin d, (γ + α) i * β i := by
        simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, hγβ, hαβ]
        norm_num
      have h1 : ‖(2 : 𝕜)‖ ≤ ∑ i : Fin d, ‖(γ + α) i‖ * ‖β i‖ := by
        rw [h2]
        simpa [norm_mul] using
          norm_sum_le (Finset.univ : Finset (Fin d)) (fun i ↦ (γ + α) i * β i)
      have hholder : ∑ i : Fin d, ‖(γ + α) i‖ * ‖β i‖ ≤
          lpNorm (Real.conjExponent p) (γ + α) * lpNorm p β := by
        simpa [lpNorm_def, one_div] using
          Real.inner_le_Lp_mul_Lq (Finset.univ : Finset (Fin d))
            (fun i ↦ ‖(γ + α) i‖) (fun i ↦ ‖β i‖) hconj.symm
      rw [(by norm_num : ‖(2 : 𝕜)‖ = 2)] at h1
      rw [hβ_lp, mul_one] at hholder
      exact h1.trans hholder
  have hsum_pow : ∑ i : Fin d, ‖γ i + α i‖ ^ Real.conjExponent p =
    (2 : ℝ) ^ Real.conjExponent p := by
    simpa [Pi.add_apply, hsum_lp] using (lpNorm_rpow hq0 (γ + α)).symm
  have hconv : StrictConvexOn ℝ (Set.Ici (0 : ℝ)) (fun t : ℝ ↦ t ^ Real.conjExponent p) :=
    strictConvexOn_rpow hq
  have hterm_le : ∀ i : Fin d, ‖γ i + α i‖ ^ Real.conjExponent p ≤
      (2 : ℝ) ^ (Real.conjExponent p - 1) * (‖γ i‖ ^ Real.conjExponent p +
        ‖α i‖ ^ Real.conjExponent p) := fun i ↦ by
    have htri : ‖γ i + α i‖ ≤ ‖γ i‖ + ‖α i‖ := norm_add_le _ _
    have hpow1 : ‖γ i + α i‖ ^ Real.conjExponent p ≤ (‖γ i‖ + ‖α i‖) ^ Real.conjExponent p :=
      Real.rpow_le_rpow (norm_nonneg _) htri hq0.le
    have hmid := hconv.convexOn.2 (Set.mem_Ici.mpr (norm_nonneg (γ i)))
      (Set.mem_Ici.mpr (norm_nonneg (α i)))
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    simp only [smul_eq_mul] at hmid
    have hscale : (‖γ i‖ + ‖α i‖) ^ Real.conjExponent p =
        (2 : ℝ) ^ Real.conjExponent p * ((1 / 2 : ℝ) * ‖γ i‖ +
          (1 / 2 : ℝ) * ‖α i‖) ^ Real.conjExponent p := by
      have hlin : ‖γ i‖ + ‖α i‖ = 2 * ((1 / 2 : ℝ) * ‖γ i‖ + (1 / 2 : ℝ) * ‖α i‖) := by ring
      rw [hlin, Real.mul_rpow (by norm_num) (by positivity)]
    have h2split : (2 : ℝ) ^ Real.conjExponent p * ((1 / 2 : ℝ) * ‖γ i‖ ^ Real.conjExponent p +
        (1 / 2 : ℝ) * ‖α i‖ ^ Real.conjExponent p) =
        (2 : ℝ) ^ (Real.conjExponent p - 1) * (‖γ i‖ ^ Real.conjExponent p +
          ‖α i‖ ^ Real.conjExponent p) := by
      have h2eq : (2 : ℝ) ^ Real.conjExponent p =
        (2 : ℝ) ^ (Real.conjExponent p - 1) * (2 : ℝ) ^ (1 : ℝ) := by
        rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
        ring_nf
      rw [h2eq, Real.rpow_one]
      ring
    calc ‖γ i + α i‖ ^ Real.conjExponent p ≤ (‖γ i‖ + ‖α i‖) ^ Real.conjExponent p := hpow1
      _ ≤ (2 : ℝ) ^ Real.conjExponent p * ((1 / 2 : ℝ) * ‖γ i‖ ^ Real.conjExponent p +
            (1 / 2 : ℝ) * ‖α i‖ ^ Real.conjExponent p) := by
          rw [hscale]
          exact mul_le_mul_of_nonneg_left hmid (Real.rpow_nonneg (by norm_num) _)
      _ = (2 : ℝ) ^ (Real.conjExponent p - 1) * (‖γ i‖ ^ Real.conjExponent p +
        ‖α i‖ ^ Real.conjExponent p) := h2split
  have hsum_rhs : ∑ i : Fin d, (2 : ℝ) ^ (Real.conjExponent p - 1) *
      (‖γ i‖ ^ Real.conjExponent p + ‖α i‖ ^ Real.conjExponent p) =
        (2 : ℝ) ^ Real.conjExponent p := by
    rw [← Finset.mul_sum, Finset.sum_add_distrib, ← lpNorm_rpow hq0 γ, ← lpNorm_rpow hq0 α,
      hγ_lp, hα, Real.one_rpow]
    have h2eq : (2 : ℝ) ^ Real.conjExponent p =
      (2 : ℝ) ^ (Real.conjExponent p - 1) * (2 : ℝ) ^ (1 : ℝ) := by
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      ring_nf
    rw [h2eq, Real.rpow_one]
    ring
  have hterm_eq : ∀ i ∈ (Finset.univ : Finset (Fin d)), ‖γ i + α i‖ ^ Real.conjExponent p =
      (2 : ℝ) ^ (Real.conjExponent p - 1) * (‖γ i‖ ^ Real.conjExponent p +
        ‖α i‖ ^ Real.conjExponent p) :=
    (Finset.sum_eq_sum_iff_of_le fun i _ ↦ hterm_le i).mp (hsum_pow.trans hsum_rhs.symm)
  have hγ_eq_α : γ = α := by
    ext i
    have hi_eq := hterm_eq i (Finset.mem_univ i)
    have hnorm_eq : ‖γ i‖ = ‖α i‖ := by
      by_contra hne_norm
      have hstrict := hconv.2 (Set.mem_Ici.mpr (norm_nonneg (γ i)))
        (Set.mem_Ici.mpr (norm_nonneg (α i))) hne_norm
        (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
      simp only [smul_eq_mul] at hstrict
      have htri : ‖γ i + α i‖ ≤ ‖γ i‖ + ‖α i‖ := norm_add_le _ _
      have hpow1 : ‖γ i + α i‖ ^ Real.conjExponent p ≤ (‖γ i‖ + ‖α i‖) ^ Real.conjExponent p :=
        Real.rpow_le_rpow (norm_nonneg _) htri hq0.le
      have hscale : (‖γ i‖ + ‖α i‖) ^ Real.conjExponent p =
          (2 : ℝ) ^ Real.conjExponent p * ((1 / 2 : ℝ) * ‖γ i‖ +
            (1 / 2 : ℝ) * ‖α i‖) ^ Real.conjExponent p := by
        have hlin : ‖γ i‖ + ‖α i‖ = 2 * ((1 / 2 : ℝ) * ‖γ i‖ + (1 / 2 : ℝ) * ‖α i‖) := by ring
        rw [hlin, Real.mul_rpow (by norm_num) (by positivity)]
      have h2split : (2 : ℝ) ^ Real.conjExponent p * ((1 / 2 : ℝ) * ‖γ i‖ ^ Real.conjExponent p +
          (1 / 2 : ℝ) * ‖α i‖ ^ Real.conjExponent p) =
          (2 : ℝ) ^ (Real.conjExponent p - 1) * (‖γ i‖ ^ Real.conjExponent p +
            ‖α i‖ ^ Real.conjExponent p) := by
        have h2eq : (2 : ℝ) ^ Real.conjExponent p =
          (2 : ℝ) ^ (Real.conjExponent p - 1) * (2 : ℝ) ^ (1 : ℝ) := by
          rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
          ring_nf
        rw [h2eq, Real.rpow_one]
        ring
      have hlt : ‖γ i + α i‖ ^ Real.conjExponent p <
          (2 : ℝ) ^ (Real.conjExponent p - 1) * (‖γ i‖ ^ Real.conjExponent p +
            ‖α i‖ ^ Real.conjExponent p) := by
        calc ‖γ i + α i‖ ^ Real.conjExponent p ≤ (‖γ i‖ + ‖α i‖) ^ Real.conjExponent p := hpow1
          _ = (2 : ℝ) ^ Real.conjExponent p * ((1 / 2 : ℝ) * ‖γ i‖ +
            (1 / 2 : ℝ) * ‖α i‖) ^ Real.conjExponent p :=
                hscale
          _ < (2 : ℝ) ^ Real.conjExponent p * ((1 / 2 : ℝ) * ‖γ i‖ ^ Real.conjExponent p +
                (1 / 2 : ℝ) * ‖α i‖ ^ Real.conjExponent p) :=
                mul_lt_mul_of_pos_left hstrict (Real.rpow_pos_of_pos (by norm_num) _)
          _ = (2 : ℝ) ^ (Real.conjExponent p - 1) * (‖γ i‖ ^ Real.conjExponent p +
            ‖α i‖ ^ Real.conjExponent p) := h2split
      linarith
    have hsum_norm : ‖γ i + α i‖ = 2 * ‖α i‖ := by
      have hpow_eq : ‖γ i + α i‖ ^ Real.conjExponent p = (2 * ‖α i‖) ^ Real.conjExponent p := by
        rw [hi_eq, hnorm_eq, Real.mul_rpow (by norm_num) (norm_nonneg _)]
        have h2eq : (2 : ℝ) ^ Real.conjExponent p =
          (2 : ℝ) ^ (Real.conjExponent p - 1) * (2 : ℝ) ^ (1 : ℝ) := by
          rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
          ring_nf
        rw [h2eq, Real.rpow_one]
        ring
      have h1 : ‖γ i + α i‖ = (‖γ i + α i‖ ^ Real.conjExponent p) ^ (1 / Real.conjExponent p) := by
        rw [← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hq0.ne', Real.rpow_one]
      have h2 : 2 * ‖α i‖ = ((2 * ‖α i‖) ^ Real.conjExponent p) ^ (1 / Real.conjExponent p) := by
        rw [← Real.rpow_mul (by positivity), mul_one_div_cancel hq0.ne', Real.rpow_one]
      rw [h1, hpow_eq, ← h2]
    have hpar := parallelogram_law_with_norm 𝕜 (γ i) (α i)
    rw [hsum_norm, hnorm_eq] at hpar
    have hdiff_sq : ‖γ i - α i‖ ^ 2 = 0 := by nlinarith [norm_nonneg (γ i - α i)]
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hdiff_sq))
  refine ⟨ω, hω, ?_⟩
  ext i
  have h1 : ω * γ i = ω * α i := congrArg (ω * ·) (congrFun hγ_eq_α i)
  have hω_mul : ω * star ω = 1 := by
    rw [RCLike.star_def, RCLike.mul_conj, hω]
    norm_num
  dsimp [γ] at h1
  rw [← RCLike.star_def, ← mul_assoc, hω_mul, one_mul] at h1
  simpa [Pi.smul_apply, smul_eq_mul] using h1

@[instance_reducible]
private noncomputable def compHomNormedSpace (X : Type*)
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] : NormedSpace ℝ X where
  toModule := Module.compHom X (algebraMap ℝ 𝕜)
  norm_smul_le r x := by
    change ‖algebraMap ℝ 𝕜 r • x‖ ≤ ‖r‖ * ‖x‖
    rw [norm_smul, RCLike.norm_ofReal, Real.norm_eq_abs]

private lemma rankOneTupleFunctional_mem_dualUnitBallExt_of_supporting_functional
    {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [NormedSpace.IsNumericalRadiusNorm 𝕜 X] [FiniteDimensional 𝕜 X]
    {d : ℕ} {p : ℝ} [Fact (1 < p)]
    {x : X} {xStar : StrongDual 𝕜 X} (hxx : (x, xStar) ∈ piSet 𝕜 X)
    (hx_ext : x ∈ unitBallExt 𝕜 X) (hxStar_ext : xStar ∈ dualUnitBallExt 𝕜 X)
    {α : Fin d → 𝕜} (hα : lpNorm (Real.conjExponent p) α = 1)
    {uStar : StrongDual 𝕜 X} (huStar_norm : ‖uStar‖ = 1) (huStar_x : uStar x = 1)
    (huniq :
      (∀ (y : X) (yStar : StrongDual 𝕜 X) (hyy : (y, yStar) ∈ piSet 𝕜 X)
        (α' : Fin d → 𝕜), lpNorm (Real.conjExponent p) α' = 1 →
        rankOneTupleFunctional (p := p) 𝕜 α' hyy
          ⟨fun i ↦ dualLpConjVec p α i • uStar.smulRight x⟩ = 1 →
        α' = α ∧ ∃ lam : 𝕜, ‖lam‖ = 1 ∧ y = lam • x) ∨
      (∀ (y : X) (yStar : StrongDual 𝕜 X) (hyy : (y, yStar) ∈ piSet 𝕜 X)
        (α' : Fin d → 𝕜), lpNorm (Real.conjExponent p) α' = 1 →
        rankOneTupleFunctional (p := p) 𝕜 α' hyy
          ⟨fun i ↦ dualLpConjVec p α i • uStar.smulRight x⟩ = 1 →
        α' = α ∧ ∃ lam : 𝕜, ‖lam‖ = 1 ∧ yStar = star lam • xStar)) :
    rankOneTupleFunctional (p := p) 𝕜 α hxx ∈
      dualUnitBallExt 𝕜 (JointNumRadTuple 𝕜 X d p) := by
  have hp : 1 < p := Fact.out
  have hp0 : 0 < p := by linarith
  have hq0 : 0 < Real.conjExponent p := by linarith [one_lt_conjExponent hp]
  let _ : NormedSpace ℝ X := compHomNormedSpace (𝕜 := 𝕜) X
  rw [unitBallExt_def] at hx_ext
  obtain ⟨hx_norm, hxStar_norm, hxx1⟩ := (mem_piSet_iff 𝕜 X).mp hxx
  have : Nontrivial X := ⟨⟨x, 0, fun h ↦ by simp [h] at hx_norm⟩⟩
  have hq_ne : α ≠ 0 := by
    rintro rfl
    rw [lpNorm_zero hq0] at hα
    exact zero_ne_one hα
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hq_ne
  have : NeZero d := ⟨by
    rintro rfl
    exact Fin.elim0 i₀⟩
  let T₀ : X →L[𝕜] X := uStar.smulRight x
  let β : Fin d → 𝕜 := dualLpConjVec p α
  let T : JointNumRadTuple 𝕜 X d p := ⟨fun i ↦ β i • T₀⟩
  have hβ_lp : lpNorm p β = 1 := lpNorm_dualLpConjVec_eq_one hp hα
  have hT_norm : ‖T‖ ≤ 1 := by
    rw [JointNumRadTuple.norm_def, jointNumericalRadius_le_iff 𝕜 hp0 _ zero_le_one]
    rintro ⟨z, zStar⟩ hzz
    obtain ⟨hz, hzStar, _⟩ := (mem_piSet_iff 𝕜 X).mp hzz
    have hcoord : ∀ i : Fin d, ‖zStar (T.toTuple i z)‖ ≤ ‖β i‖ := fun i ↦ by
      simp only [T, T₀, smul_apply, ContinuousLinearMap.smulRight_apply, map_smul, smul_eq_mul,
        norm_mul]
      have hu_le : ‖uStar z‖ ≤ 1 := by
        calc ‖uStar z‖ ≤ ‖uStar‖ * ‖z‖ := uStar.le_opNorm z
          _ = 1 * 1 := by rw [huStar_norm, hz]
          _ = 1 := one_mul 1
      have hz_le : ‖zStar x‖ ≤ 1 := by
        calc ‖zStar x‖ ≤ ‖zStar‖ * ‖x‖ := zStar.le_opNorm x
          _ = 1 * 1 := by rw [hzStar, hx_norm]
          _ = 1 := one_mul 1
      calc ‖β i‖ * (‖uStar z‖ * ‖zStar x‖) ≤ ‖β i‖ * (1 * 1) :=
            mul_le_mul_of_nonneg_left (mul_le_mul hu_le hz_le (norm_nonneg _) zero_le_one)
              (norm_nonneg _)
        _ = ‖β i‖ := by rw [mul_one (1 : ℝ), mul_one]
    have hmono : lpNorm p (fun i : Fin d ↦ zStar (T.toTuple i z)) ≤ lpNorm p β := by
      rw [lpNorm_def, lpNorm_def]
      exact Real.rpow_le_rpow
        (Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (norm_nonneg (zStar (T.toTuple i z))) p)
        (Finset.sum_le_sum fun i _ ↦
          Real.rpow_le_rpow (norm_nonneg (zStar (T.toTuple i z))) (hcoord i) hp0.le)
        (one_div_nonneg.mpr hp0.le)
    exact hmono.trans_eq hβ_lp
  let f := rankOneTupleFunctional (p := p) 𝕜 α hxx
  have hf_T : f T = 1 := by
    simp only [f, rankOneTupleFunctional_apply, T, T₀, smul_apply,
      ContinuousLinearMap.smulRight_apply, huStar_x, one_smul, map_smul, smul_eq_mul, hxx1,
      mul_one]
    exact sum_mul_dualLpConjVec_eq_one hp hα
  have hf_norm : ‖f‖ = 1 := norm_rankOneTupleFunctional_eq_one 𝕜 hα hxx
  rw [dualUnitBallExt_def, mem_extremePoints_iff_left]
  refine ⟨by rw [mem_closedBall_zero_iff, hf_norm], fun g₁ hg₁ g₂ hg₂ hopen ↦ ?_⟩
  rw [openSegment_eq_image] at hopen
  obtain ⟨t, ht, hcomb⟩ := hopen
  rw [closedBall_dual_eq_convexHull_udSet, mem_convexHull_iff_exists_fintype] at hg₁ hg₂
  obtain ⟨ι₁, _, w₁, z₁, hw₁_nn, hw₁_sum, hz₁_mem, hg₁_eq⟩ := hg₁
  obtain ⟨ι₂, _, w₂, z₂, hw₂_nn, hw₂_sum, hz₂_mem, hg₂_eq⟩ := hg₂
  classical
  have h1_val : g₁ T = 1 ∧ g₂ T = 1 := by
    have hg₁_le : ‖g₁ T‖ ≤ 1 := by
      calc ‖g₁ T‖ ≤ ‖g₁‖ * ‖T‖ := g₁.le_opNorm T
        _ ≤ 1 * 1 := mul_le_mul (by
              rw [← hg₁_eq]
              calc ‖∑ j, w₁ j • z₁ j‖ ≤ ∑ j, ‖w₁ j • z₁ j‖ := norm_sum_le _ _
                _ = ∑ j, w₁ j * 1 := Finset.sum_congr rfl fun j _ ↦ by
                      rw [norm_smul, Real.norm_of_nonneg (hw₁_nn j),
                        norm_eq_one_of_mem_udSet (hz₁_mem j)]
                _ = 1 := by simp [hw₁_sum]) hT_norm (norm_nonneg T) zero_le_one
        _ = 1 := one_mul 1
    have hg₂_le : ‖g₂ T‖ ≤ 1 := by
      calc ‖g₂ T‖ ≤ ‖g₂‖ * ‖T‖ := g₂.le_opNorm T
        _ ≤ 1 * 1 := mul_le_mul (by
              rw [← hg₂_eq]
              calc ‖∑ j, w₂ j • z₂ j‖ ≤ ∑ j, ‖w₂ j • z₂ j‖ := norm_sum_le _ _
                _ = ∑ j, w₂ j * 1 := Finset.sum_congr rfl fun j _ ↦ by
                      rw [norm_smul, Real.norm_of_nonneg (hw₂_nn j),
                        norm_eq_one_of_mem_udSet (hz₂_mem j)]
                _ = 1 := by simp [hw₂_sum]) hT_norm (norm_nonneg T) zero_le_one
        _ = 1 := one_mul 1
    have hcombo_T : ((1 - t : ℝ) : 𝕜) * g₁ T + (t : 𝕜) * g₂ T = 1 := by
      have happ := DFunLike.congr_fun hcomb T
      change ((1 - t : ℝ) • g₁ + t • g₂) T = f T at happ
      simpa [add_apply, smul_apply, RCLike.real_smul_eq_coe_mul, hf_T] using happ
    exact eq_one_of_rclike_convex_comb ht hg₁_le hg₂_le hcombo_T
  have hterm_T_one : ∀ {ι : Type} [Fintype ι] (w : ι → ℝ)
      (z : ι → StrongDual 𝕜 (JointNumRadTuple 𝕜 X d p)),
      (∀ k, 0 ≤ w k) → (∑ k, w k = 1) → (∀ k, z k ∈ udSet 𝕜 X d p) →
      (∑ k, w k • z k T = 1) → ∀ k, w k ≠ 0 → z k T = 1 := by
    intro ι _ w z hw_nn hw_sum hz_mem hsum_T k hwk
    have hre_sum : ∑ m : ι, w m * RCLike.re (z m T) = 1 := by
      have := congrArg RCLike.re hsum_T
      simpa [smul_apply, RCLike.real_smul_eq_coe_mul] using this
    have hre_le : ∀ m : ι, RCLike.re (z m T) ≤ 1 := fun m ↦ by
      refine (RCLike.re_le_norm (z m T)).trans ?_
      calc ‖z m T‖ ≤ ‖z m‖ * ‖T‖ := (z m).le_opNorm T
        _ ≤ 1 * 1 := mul_le_mul (norm_eq_one_of_mem_udSet (hz_mem m)).le hT_norm
              (norm_nonneg T) zero_le_one
        _ = 1 := one_mul 1
    have h0 : ∑ m : ι, w m * (1 - RCLike.re (z m T)) = 0 := by
      simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib, hw_sum, hre_sum, sub_self]
    have hterm0 := (Finset.sum_eq_zero_iff_of_nonneg fun m _ ↦
      mul_nonneg (hw_nn m) (sub_nonneg.mpr (hre_le m))).mp h0 k (Finset.mem_univ k)
    have hre1 : RCLike.re (z k T) = 1 := by
      have : 1 - RCLike.re (z k T) = 0 := (mul_eq_zero.mp hterm0).resolve_left hwk
      linarith
    have hzn1 : ‖z k T‖ ≤ 1 := by
      calc ‖z k T‖ ≤ ‖z k‖ * ‖T‖ := (z k).le_opNorm T
        _ ≤ 1 * 1 := mul_le_mul (norm_eq_one_of_mem_udSet (hz_mem k)).le hT_norm
              (norm_nonneg T) zero_le_one
        _ = 1 := one_mul 1
    exact unit_of_norm_le_one_of_re_eq_one hzn1 hre1
  have hg₁_sum_T : ∑ j : ι₁, w₁ j • z₁ j T = 1 := by
    have := congrArg (fun φ : StrongDual 𝕜 (JointNumRadTuple 𝕜 X d p) ↦ φ T) hg₁_eq
    simpa [sum_apply, h1_val.1] using this
  have hg₂_sum_T : ∑ k : ι₂, w₂ k • z₂ k T = 1 := by
    have := congrArg (fun φ : StrongDual 𝕜 (JointNumRadTuple 𝕜 X d p) ↦ φ T) hg₂_eq
    simpa [sum_apply, h1_val.2] using this
  have hz₁_T := hterm_T_one w₁ z₁ hw₁_nn hw₁_sum hz₁_mem hg₁_sum_T
  have hz₂_T := hterm_T_one w₂ z₂ hw₂_nn hw₂_sum hz₂_mem hg₂_sum_T
  simp_rw [udSet_def] at hz₁_mem hz₂_mem
  choose α₁ y₁ yStar₁ hyy₁ hα₁ _ _ hz₁_repr using hz₁_mem
  choose α₂ y₂ yStar₂ hyy₂ hα₂ _ _ hz₂_repr using hz₂_mem
  have hz₁_eq : ∀ j : ι₁, w₁ j ≠ 0 → z₁ j = f := by
    rcases huniq with huniq_y | huniq_yStar
    · have hex₁ : ∀ j : ι₁, w₁ j ≠ 0 →
          α₁ j = α ∧ ∃ lam : 𝕜, ‖lam‖ = 1 ∧ y₁ j = lam • x := fun j hwj ↦
        huniq_y (y₁ j) (yStar₁ j) (hyy₁ j) (α₁ j) (hα₁ j) (hz₁_repr j ▸ hz₁_T j hwj)
      have hex₂ : ∀ k : ι₂, w₂ k ≠ 0 →
          α₂ k = α ∧ ∃ lam : 𝕜, ‖lam‖ = 1 ∧ y₂ k = lam • x := fun k hwk ↦
        huniq_y (y₂ k) (yStar₂ k) (hyy₂ k) (α₂ k) (hα₂ k) (hz₂_repr k ▸ hz₂_T k hwk)
      let lam₁ : ι₁ → 𝕜 := fun j ↦ if hw : w₁ j = 0 then 1 else (hex₁ j hw).2.choose
      let lam₂ : ι₂ → 𝕜 := fun k ↦ if hw : w₂ k = 0 then 1 else (hex₂ k hw).2.choose
      have hlam₁_spec : ∀ j : ι₁, w₁ j ≠ 0 → ‖lam₁ j‖ = 1 ∧ y₁ j = lam₁ j • x := by
        intro j hwj
        simp only [lam₁, hwj, ↓reduceDIte]
        exact (hex₁ j hwj).2.choose_spec
      have hlam₂_spec : ∀ k : ι₂, w₂ k ≠ 0 → ‖lam₂ k‖ = 1 ∧ y₂ k = lam₂ k • x := by
        intro k hwk
        simp only [lam₂, hwk, ↓reduceDIte]
        exact (hex₂ k hwk).2.choose_spec
      let ψ₁ : ι₁ → StrongDual 𝕜 X := fun j ↦
        if w₁ j = 0 then xStar else lam₁ j • yStar₁ j
      let ψ₂ : ι₂ → StrongDual 𝕜 X := fun k ↦
        if w₂ k = 0 then xStar else lam₂ k • yStar₂ k
      have hψ₁_ball : ∀ j : ι₁, ψ₁ j ∈ Metric.closedBall (0 : StrongDual 𝕜 X) 1 := by
        intro j
        rw [mem_closedBall_zero_iff]
        by_cases hw : w₁ j = 0
        · simp [ψ₁, hw, hxStar_norm]
        · simp only [ψ₁, hw, ↓reduceIte, norm_smul, (hlam₁_spec j hw).1,
            ((mem_piSet_iff 𝕜 X).mp (hyy₁ j)).2.1, mul_one, le_rfl]
      have hψ₂_ball : ∀ k : ι₂, ψ₂ k ∈ Metric.closedBall (0 : StrongDual 𝕜 X) 1 := by
        intro k
        rw [mem_closedBall_zero_iff]
        by_cases hw : w₂ k = 0
        · simp [ψ₂, hw, hxStar_norm]
        · simp only [ψ₂, hw, ↓reduceIte, norm_smul, (hlam₂_spec k hw).1,
            ((mem_piSet_iff 𝕜 X).mp (hyy₂ k)).2.1, mul_one, le_rfl]
      have hxStar_combo :
          ((1 - t : ℝ) : 𝕜) • (∑ j : ι₁, w₁ j • ψ₁ j) +
            (t : 𝕜) • (∑ k : ι₂, w₂ k • ψ₂ k) = xStar := by
        ext w
        let T_w : JointNumRadTuple 𝕜 X d p := ⟨Pi.single i₀ (xStar.smulRight w)⟩
        have happ := DFunLike.congr_fun hcomb T_w
        change ((1 - t : ℝ) • g₁ + t • g₂) T_w = f T_w at happ
        rw [← hg₁_eq, ← hg₂_eq] at happ
        have hf_Tw : f T_w = α i₀ * xStar w := by
          simp only [f, rankOneTupleFunctional_apply, T_w, Pi.single_apply]
          rw [Finset.sum_eq_single i₀]
          · simp [ContinuousLinearMap.smulRight_apply, hxx1]
          · intro i _ hi; simp [hi]
          · intro hmem; exact absurd (Finset.mem_univ i₀) hmem
        have hg₁_Tw : (∑ j : ι₁, w₁ j • z₁ j) T_w =
            α i₀ * (∑ j : ι₁, w₁ j • ψ₁ j) w := by
          simp only [sum_apply, smul_apply, RCLike.real_smul_eq_coe_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          by_cases hw : w₁ j = 0
          · simp [hw]
          · rw [hz₁_repr j, rankOneTupleFunctional_apply]
            have hsingle : ∑ i : Fin d, α₁ j i * yStar₁ j (T_w.toTuple i (y₁ j)) =
                α i₀ * (lam₁ j * yStar₁ j w) := by
              rw [Finset.sum_eq_single i₀]
              · simp only [T_w, Pi.single_apply, ↓reduceIte, (hex₁ j hw).1,
                  (hlam₁_spec j hw).2, ContinuousLinearMap.smulRight_apply, map_smul,
                  smul_eq_mul, hxx1, one_mul]
              · intro i _ hi; simp [T_w, hi]
              · intro hmem; exact absurd (Finset.mem_univ i₀) hmem
            rw [hsingle]
            simp only [ψ₁, hw, ↓reduceIte, smul_apply, smul_eq_mul]
            ring
        have hg₂_Tw : (∑ k : ι₂, w₂ k • z₂ k) T_w =
            α i₀ * (∑ k : ι₂, w₂ k • ψ₂ k) w := by
          simp only [sum_apply, smul_apply, RCLike.real_smul_eq_coe_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          by_cases hw : w₂ k = 0
          · simp [hw]
          · rw [hz₂_repr k, rankOneTupleFunctional_apply]
            have hsingle : ∑ i : Fin d, α₂ k i * yStar₂ k (T_w.toTuple i (y₂ k)) =
                α i₀ * (lam₂ k * yStar₂ k w) := by
              rw [Finset.sum_eq_single i₀]
              · simp only [T_w, Pi.single_apply, ↓reduceIte, (hex₂ k hw).1,
                  (hlam₂_spec k hw).2, ContinuousLinearMap.smulRight_apply, map_smul,
                  smul_eq_mul, hxx1, one_mul]
              · intro i _ hi; simp [T_w, hi]
              · intro hmem; exact absurd (Finset.mem_univ i₀) hmem
            rw [hsingle]
            simp only [ψ₂, hw, ↓reduceIte, smul_apply, smul_eq_mul]
            ring
        simp only [add_apply, smul_apply, RCLike.real_smul_eq_coe_mul, hf_Tw, hg₁_Tw,
          hg₂_Tw] at happ
        have hfac : α i₀ * (((1 - t : ℝ) : 𝕜) * (∑ j : ι₁, w₁ j • ψ₁ j) w +
            (t : 𝕜) * (∑ k : ι₂, w₂ k • ψ₂ k) w) = α i₀ * xStar w := by
          calc α i₀ * (((1 - t : ℝ) : 𝕜) * (∑ j : ι₁, w₁ j • ψ₁ j) w +
                (t : 𝕜) * (∑ k : ι₂, w₂ k • ψ₂ k) w)
              = ((1 - t : ℝ) : 𝕜) * (α i₀ * (∑ j : ι₁, w₁ j • ψ₁ j) w) +
                  (t : 𝕜) * (α i₀ * (∑ k : ι₂, w₂ k • ψ₂ k) w) := by ring
            _ = α i₀ * xStar w := happ
        exact mul_left_cancel₀ hi₀ hfac
      have hxStar_ext' : xStar ∈ (Metric.closedBall (0 : StrongDual 𝕜 X) 1).extremePoints ℝ := by
        rw [dualUnitBallExt_def] at hxStar_ext
        have hmod : Module.compHom (StrongDual 𝕜 X) (algebraMap ℝ 𝕜) =
            (inferInstance : Module ℝ (StrongDual 𝕜 X)) := by
          ext r φ z
          change (algebraMap ℝ 𝕜 r • φ) z = (r • φ) z
          simp [RCLike.real_smul_eq_coe_mul]
        rwa [hmod] at hxStar_ext
      have hsum₁_eq : ∑ j : ι₁, w₁ j • ψ₁ j = xStar := by
        have hconv_ball : Convex ℝ (Metric.closedBall (0 : StrongDual 𝕜 X) 1) :=
          convex_closedBall _ _
        have h1_ball : ∑ j : ι₁, w₁ j • ψ₁ j ∈ Metric.closedBall (0 : StrongDual 𝕜 X) 1 :=
          hconv_ball.sum_mem (fun j _ ↦ hw₁_nn j) hw₁_sum (fun j _ ↦ hψ₁_ball j)
        have h2_ball : ∑ k : ι₂, w₂ k • ψ₂ k ∈ Metric.closedBall (0 : StrongDual 𝕜 X) 1 :=
          hconv_ball.sum_mem (fun k _ ↦ hw₂_nn k) hw₂_sum (fun k _ ↦ hψ₂_ball k)
        have hopen_xStar : xStar ∈ openSegment ℝ (∑ j : ι₁, w₁ j • ψ₁ j)
            (∑ k : ι₂, w₂ k • ψ₂ k) := by
          rw [openSegment_eq_image]
          refine ⟨t, ht, ?_⟩
          ext w
          simpa [add_apply, smul_apply, RCLike.real_smul_eq_coe_mul] using
            DFunLike.congr_fun hxStar_combo w
        exact (mem_extremePoints_iff_left.mp hxStar_ext').2 _ h1_ball _ h2_ball hopen_xStar
      intro j hwj
      have hψj : ψ₁ j = xStar :=
        eq_of_mem_extremePoints_of_sum_smul_eq (convex_closedBall _ _) hxStar_ext'
          Finset.univ (fun m _ ↦ hw₁_nn m) hw₁_sum (fun m _ ↦ hψ₁_ball m) hsum₁_eq
          (Finset.mem_univ j) hwj
      simp only [ψ₁, hwj, ↓reduceIte] at hψj
      have hyStar_eq : yStar₁ j = star (lam₁ j) • xStar := by
        have hmul := congrArg (star (lam₁ j) • ·) hψj
        have h1 : star (lam₁ j) * lam₁ j = 1 := by
          rw [RCLike.star_def, RCLike.conj_mul, (hlam₁_spec j hwj).1]
          norm_num
        rwa [smul_smul, h1, one_smul] at hmul
      rw [hz₁_repr j]
      ext T'
      simp only [f, rankOneTupleFunctional_apply, (hex₁ j hwj).1, hyStar_eq,
        (hlam₁_spec j hwj).2, smul_apply, map_smul, smul_eq_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have h1 : lam₁ j * star (lam₁ j) = 1 := by
        rw [RCLike.star_def, RCLike.mul_conj, (hlam₁_spec j hwj).1]
        norm_num
      calc α i * (lam₁ j * (star (lam₁ j) * xStar (T'.toTuple i x)))
          = α i * ((lam₁ j * star (lam₁ j)) * xStar (T'.toTuple i x)) := by ring
        _ = α i * xStar (T'.toTuple i x) := by rw [h1, one_mul]
    · have hex₁ : ∀ j : ι₁, w₁ j ≠ 0 →
          α₁ j = α ∧ ∃ lam : 𝕜, ‖lam‖ = 1 ∧ yStar₁ j = star lam • xStar := fun j hwj ↦
        huniq_yStar (y₁ j) (yStar₁ j) (hyy₁ j) (α₁ j) (hα₁ j) (hz₁_repr j ▸ hz₁_T j hwj)
      have hex₂ : ∀ k : ι₂, w₂ k ≠ 0 →
          α₂ k = α ∧ ∃ lam : 𝕜, ‖lam‖ = 1 ∧ yStar₂ k = star lam • xStar := fun k hwk ↦
        huniq_yStar (y₂ k) (yStar₂ k) (hyy₂ k) (α₂ k) (hα₂ k) (hz₂_repr k ▸ hz₂_T k hwk)
      let lam₁ : ι₁ → 𝕜 := fun j ↦ if hw : w₁ j = 0 then 1 else (hex₁ j hw).2.choose
      let lam₂ : ι₂ → 𝕜 := fun k ↦ if hw : w₂ k = 0 then 1 else (hex₂ k hw).2.choose
      have hlam₁_spec : ∀ j : ι₁, w₁ j ≠ 0 → ‖lam₁ j‖ = 1 ∧ yStar₁ j = star (lam₁ j) • xStar := by
        intro j hwj
        simp only [lam₁, hwj, ↓reduceDIte]
        exact (hex₁ j hwj).2.choose_spec
      have hlam₂_spec : ∀ k : ι₂, w₂ k ≠ 0 → ‖lam₂ k‖ = 1 ∧ yStar₂ k = star (lam₂ k) • xStar := by
        intro k hwk
        simp only [lam₂, hwk, ↓reduceDIte]
        exact (hex₂ k hwk).2.choose_spec
      let u₁ : ι₁ → X := fun j ↦ if w₁ j = 0 then x else star (lam₁ j) • y₁ j
      let u₂ : ι₂ → X := fun k ↦ if w₂ k = 0 then x else star (lam₂ k) • y₂ k
      have hu₁_ball : ∀ j : ι₁, u₁ j ∈ Metric.closedBall (0 : X) 1 := by
        intro j
        rw [mem_closedBall_zero_iff]
        by_cases hw : w₁ j = 0
        · simp [u₁, hw, hx_norm]
        · simp only [u₁, hw, ↓reduceIte, norm_smul, norm_star, (hlam₁_spec j hw).1,
            ((mem_piSet_iff 𝕜 X).mp (hyy₁ j)).1, mul_one, le_rfl]
      have hu₂_ball : ∀ k : ι₂, u₂ k ∈ Metric.closedBall (0 : X) 1 := by
        intro k
        rw [mem_closedBall_zero_iff]
        by_cases hw : w₂ k = 0
        · simp [u₂, hw, hx_norm]
        · simp only [u₂, hw, ↓reduceIte, norm_smul, norm_star, (hlam₂_spec k hw).1,
            ((mem_piSet_iff 𝕜 X).mp (hyy₂ k)).1, mul_one, le_rfl]
      have hx_combo :
          ((1 - t : ℝ) : 𝕜) • (∑ j : ι₁, w₁ j • u₁ j) +
            (t : 𝕜) • (∑ k : ι₂, w₂ k • u₂ k) = x := by
        by_contra hne
        have hsub_ne :
            ((1 - t : ℝ) : 𝕜) • (∑ j : ι₁, w₁ j • u₁ j) +
              (t : 𝕜) • (∑ k : ι₂, w₂ k • u₂ k) - x ≠ 0 := sub_ne_zero.mpr hne
        obtain ⟨yStar, _, hyStar⟩ := exists_dual_vector 𝕜 _ (norm_ne_zero_iff.mpr hsub_ne)
        let T_y : JointNumRadTuple 𝕜 X d p := ⟨Pi.single i₀ (yStar.smulRight x)⟩
        have happ := DFunLike.congr_fun hcomb T_y
        change ((1 - t : ℝ) • g₁ + t • g₂) T_y = f T_y at happ
        rw [← hg₁_eq, ← hg₂_eq] at happ
        have hf_Ty : f T_y = α i₀ * yStar x := by
          simp only [f, rankOneTupleFunctional_apply, T_y, Pi.single_apply]
          rw [Finset.sum_eq_single i₀]
          · simp [ContinuousLinearMap.smulRight_apply, hxx1]
          · intro i _ hi; simp [hi]
          · intro hmem; exact absurd (Finset.mem_univ i₀) hmem
        have hyStar_rsmul : ∀ (r : ℝ) (v : X), yStar (r • v) = (r : 𝕜) * yStar v :=
          fun r v ↦ yStar.map_smul (algebraMap ℝ 𝕜 r) v
        have hg₁_Ty : (∑ j : ι₁, w₁ j • z₁ j) T_y =
            α i₀ * yStar (∑ j : ι₁, w₁ j • u₁ j) := by
          simp only [sum_apply, smul_apply, RCLike.real_smul_eq_coe_mul, map_sum,
            hyStar_rsmul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          by_cases hw : w₁ j = 0
          · simp [hw]
          · rw [hz₁_repr j, rankOneTupleFunctional_apply]
            have hsingle : ∑ i : Fin d, α₁ j i * yStar₁ j (T_y.toTuple i (y₁ j)) =
                α i₀ * (star (lam₁ j) * yStar (y₁ j)) := by
              rw [Finset.sum_eq_single i₀]
              · simp only [T_y, Pi.single_apply, ↓reduceIte, (hex₁ j hw).1,
                  (hlam₁_spec j hw).2, ContinuousLinearMap.smulRight_apply, smul_apply,
                  map_smul, smul_eq_mul, hxx1, mul_one]
                ring
              · intro i _ hi; simp [T_y, hi]
              · intro hmem; exact absurd (Finset.mem_univ i₀) hmem
            rw [hsingle]
            simp only [u₁, hw, ↓reduceIte, map_smul, smul_eq_mul]
            ring
        have hg₂_Ty : (∑ k : ι₂, w₂ k • z₂ k) T_y =
            α i₀ * yStar (∑ k : ι₂, w₂ k • u₂ k) := by
          simp only [sum_apply, smul_apply, RCLike.real_smul_eq_coe_mul, map_sum,
            hyStar_rsmul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          by_cases hw : w₂ k = 0
          · simp [hw]
          · rw [hz₂_repr k, rankOneTupleFunctional_apply]
            have hsingle : ∑ i : Fin d, α₂ k i * yStar₂ k (T_y.toTuple i (y₂ k)) =
                α i₀ * (star (lam₂ k) * yStar (y₂ k)) := by
              rw [Finset.sum_eq_single i₀]
              · simp only [T_y, Pi.single_apply, ↓reduceIte, (hex₂ k hw).1,
                  (hlam₂_spec k hw).2, ContinuousLinearMap.smulRight_apply, smul_apply,
                  map_smul, smul_eq_mul, hxx1, mul_one]
                ring
              · intro i _ hi; simp [T_y, hi]
              · intro hmem; exact absurd (Finset.mem_univ i₀) hmem
            rw [hsingle]
            simp only [u₂, hw, ↓reduceIte, map_smul, smul_eq_mul]
            ring
        simp only [add_apply, smul_apply, RCLike.real_smul_eq_coe_mul,
          hf_Ty, hg₁_Ty, hg₂_Ty] at happ
        have hfac : α i₀ * (((1 - t : ℝ) : 𝕜) * yStar (∑ j : ι₁, w₁ j • u₁ j) +
            (t : 𝕜) * yStar (∑ k : ι₂, w₂ k • u₂ k)) = α i₀ * yStar x := by
          calc α i₀ * (((1 - t : ℝ) : 𝕜) * yStar (∑ j : ι₁, w₁ j • u₁ j) +
                (t : 𝕜) * yStar (∑ k : ι₂, w₂ k • u₂ k))
              = ((1 - t : ℝ) : 𝕜) * (α i₀ * yStar (∑ j : ι₁, w₁ j • u₁ j)) +
                  (t : 𝕜) * (α i₀ * yStar (∑ k : ι₂, w₂ k • u₂ k)) := by ring
            _ = α i₀ * yStar x := happ
        have hy_eq := mul_left_cancel₀ hi₀ hfac
        have hsub0 : yStar (((1 - t : ℝ) : 𝕜) • (∑ j : ι₁, w₁ j • u₁ j) +
            (t : 𝕜) • (∑ k : ι₂, w₂ k • u₂ k) - x) = 0 := by
          rw [map_sub, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, hy_eq, sub_self]
        rw [hyStar] at hsub0
        exact (norm_ne_zero_iff.mpr hsub_ne) (RCLike.ofReal_eq_zero.mp hsub0)
      have hsum₁_eq : ∑ j : ι₁, w₁ j • u₁ j = x := by
        have hconv_ball : Convex ℝ (Metric.closedBall (0 : X) 1) := convex_closedBall _ _
        have h1_ball : ∑ j : ι₁, w₁ j • u₁ j ∈ Metric.closedBall (0 : X) 1 :=
          hconv_ball.sum_mem (fun j _ ↦ hw₁_nn j) hw₁_sum (fun j _ ↦ hu₁_ball j)
        have h2_ball : ∑ k : ι₂, w₂ k • u₂ k ∈ Metric.closedBall (0 : X) 1 :=
          hconv_ball.sum_mem (fun k _ ↦ hw₂_nn k) hw₂_sum (fun k _ ↦ hu₂_ball k)
        have hopen_x : x ∈ openSegment ℝ (∑ j : ι₁, w₁ j • u₁ j) (∑ k : ι₂, w₂ k • u₂ k) := by
          rw [openSegment_eq_image]
          exact ⟨t, ht, hx_combo⟩
        exact (mem_extremePoints_iff_left.mp hx_ext).2 _ h1_ball _ h2_ball hopen_x
      intro j hwj
      have huj : u₁ j = x :=
        eq_of_mem_extremePoints_of_sum_smul_eq (convex_closedBall _ _) hx_ext
          Finset.univ (fun m _ ↦ hw₁_nn m) hw₁_sum (fun m _ ↦ hu₁_ball m) hsum₁_eq
          (Finset.mem_univ j) hwj
      simp only [u₁, hwj, ↓reduceIte] at huj
      have hy_eq : y₁ j = lam₁ j • x := by
        have hmul := congrArg (lam₁ j • ·) huj
        have h1 : lam₁ j * star (lam₁ j) = 1 := by
          rw [RCLike.star_def, RCLike.mul_conj, (hlam₁_spec j hwj).1]
          norm_num
        rwa [smul_smul, h1, one_smul] at hmul
      rw [hz₁_repr j]
      ext T'
      simp only [f, rankOneTupleFunctional_apply, (hex₁ j hwj).1, (hlam₁_spec j hwj).2,
        hy_eq, smul_apply, map_smul, smul_eq_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have h1 : lam₁ j * star (lam₁ j) = 1 := by
        rw [RCLike.star_def, RCLike.mul_conj, (hlam₁_spec j hwj).1]
        norm_num
      calc α i * (lam₁ j * (star (lam₁ j) * xStar (T'.toTuple i x)))
          = α i * ((lam₁ j * star (lam₁ j)) * xStar (T'.toTuple i x)) := by ring
        _ = α i * xStar (T'.toTuple i x) := by rw [h1, one_mul]
  rw [← hg₁_eq]
  calc ∑ j : ι₁, w₁ j • z₁ j = ∑ j : ι₁, w₁ j • f := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rcases eq_or_ne (w₁ j) 0 with hw0 | hwne
        · simp [hw0]
        · rw [hz₁_eq j hwne]
    _ = (∑ j : ι₁, w₁ j) • f := (Finset.sum_smul (s := Finset.univ) (f := w₁) (x := f)).symm
    _ = f := by rw [hw₁_sum, one_smul]

private lemma product_three_unit_eq_one {a b c : 𝕜}
    (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) (hc : ‖c‖ ≤ 1) (hprod : a * (b * c) = 1) :
    ‖a‖ = 1 ∧ ‖b‖ = 1 ∧ ‖c‖ = 1 := by
  have hn : ‖a‖ * ‖b‖ * ‖c‖ = 1 := by
    simpa [norm_mul, mul_assoc] using congrArg norm hprod
  have hab : ‖a‖ * ‖b‖ ≤ 1 := by nlinarith [norm_nonneg a, norm_nonneg b]
  have hbc : ‖b‖ * ‖c‖ ≤ 1 := by nlinarith [norm_nonneg b, norm_nonneg c]
  have hac : ‖a‖ * ‖c‖ ≤ 1 := by nlinarith [norm_nonneg a, norm_nonneg c]
  refine ⟨le_antisymm ha ?_, le_antisymm hb ?_, le_antisymm hc ?_⟩
  · nlinarith [norm_nonneg a, norm_nonneg b, norm_nonneg c, hbc]
  · nlinarith [norm_nonneg a, norm_nonneg b, norm_nonneg c, hac]
  · nlinarith [norm_nonneg a, norm_nonneg b, norm_nonneg c, hab]

private lemma inner_alpha_le_one {d : ℕ} {p : ℝ} (hp : 1 < p)
    {α α' : Fin d →
      𝕜} (hα : lpNorm (Real.conjExponent p) α = 1) (hα' : lpNorm (Real.conjExponent p) α' = 1) :
    ‖∑ i : Fin d, α' i * dualLpConjVec p α i‖ ≤ 1 := by
  have hconj := Real.HolderConjugate.conjExponent hp
  let β : Fin d → 𝕜 := dualLpConjVec p α
  have hβ_lp : lpNorm p β = 1 := lpNorm_dualLpConjVec_eq_one hp hα
  have h1 : ‖∑ i : Fin d, α' i * β i‖ ≤ ∑ i : Fin d, ‖α' i‖ * ‖β i‖ := by
    simpa [norm_mul] using norm_sum_le (Finset.univ : Finset (Fin d)) (fun i ↦ α' i * β i)
  have hholder : ∑ i : Fin d, ‖α' i‖ * ‖β i‖ ≤ lpNorm (Real.conjExponent p) α' * lpNorm p β := by
    simpa [lpNorm_def, one_div] using
      Real.inner_le_Lp_mul_Lq (Finset.univ : Finset (Fin d))
        (fun i ↦ ‖α' i‖) (fun i ↦ ‖β i‖) hconj.symm
  rw [hα', hβ_lp, one_mul] at hholder
  exact h1.trans hholder

/-- **Theorem 2.6(i)**: If `dim X < ∞`, `(x, x*) ∈ Π`, `x ∈ E_X`, `x* ∈ E_{X*}`,
and either `x` or `x*` is smooth, then `(α_1 x* ⊗ x, ..., α_d x* ⊗ x) ∈ E_{Z*}` for all
`α ∈ S_{ℓ_q^d}`. -/
theorem rankOneTupleFunctional_mem_dualUnitBallExt_of_smooth
    {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [NormedSpace.IsNumericalRadiusNorm 𝕜 X] [FiniteDimensional 𝕜 X]
    {d : ℕ} {p : ℝ} [Fact (1 < p)]
    {x : X} {xStar : StrongDual 𝕜 X} (hxx : (x, xStar) ∈ piSet 𝕜 X)
    (hx_ext : x ∈ unitBallExt 𝕜 X) (hxStar_ext : xStar ∈ dualUnitBallExt 𝕜 X)
    (hsmooth : NormedSpace.IsSmoothAt 𝕜 x ∨ NormedSpace.IsSmoothAt 𝕜 xStar)
    {α : Fin d → 𝕜} (hα : lpNorm (Real.conjExponent p) α = 1) :
    rankOneTupleFunctional (p := p) 𝕜 α hxx ∈
      dualUnitBallExt 𝕜 (JointNumRadTuple 𝕜 X d p) := by
  have hp : 1 < p := Fact.out
  obtain ⟨hx_norm, hxStar_norm, hxx1⟩ := (mem_piSet_iff 𝕜 X).mp hxx
  refine rankOneTupleFunctional_mem_dualUnitBallExt_of_supporting_functional
    hxx hx_ext hxStar_ext hα hxStar_norm hxx1 ?_
  have hstep : ∀ (y : X) (yStar : StrongDual 𝕜 X) (hyy : (y, yStar) ∈ piSet 𝕜 X)
      (α' : Fin d → 𝕜) (hα' : lpNorm (Real.conjExponent p) α' = 1),
      rankOneTupleFunctional (p := p) 𝕜 α' hyy
        ⟨fun i ↦ dualLpConjVec p α i • xStar.smulRight x⟩ = 1 →
      ∃ μ : 𝕜, ‖μ‖ = 1 ∧ α' = μ • α ∧ ‖yStar x‖ = 1 ∧ ‖xStar y‖ = 1 ∧
        yStar x * (xStar y * μ) = 1 := by
    intro y yStar hyy α' hα' hT1
    obtain ⟨hy_norm, hyStar_norm, _⟩ := (mem_piSet_iff 𝕜 X).mp hyy
    let β : Fin d → 𝕜 := dualLpConjVec p α
    rw [rankOneTupleFunctional_apply] at hT1
    simp only [smul_apply, ContinuousLinearMap.smulRight_apply, map_smul, smul_eq_mul] at hT1
    have hT_expand : yStar x * (xStar y * ∑ i : Fin d, α' i * β i) = 1 := by
      calc yStar x * (xStar y * ∑ i : Fin d, α' i * β i)
          = ∑ i : Fin d, α' i * (β i * (xStar y * yStar x)) := by
              simp only [Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ ↦ by ring
        _ = 1 := hT1
    have hyx_le : ‖yStar x‖ ≤ 1 := by
      calc ‖yStar x‖ ≤ ‖yStar‖ * ‖x‖ := yStar.le_opNorm x
        _ = 1 * 1 := by rw [hyStar_norm, hx_norm]
        _ = 1 := one_mul 1
    have hxy_le : ‖xStar y‖ ≤ 1 := by
      calc ‖xStar y‖ ≤ ‖xStar‖ * ‖y‖ := xStar.le_opNorm y
        _ = 1 * 1 := by rw [hxStar_norm, hy_norm]
        _ = 1 := one_mul 1
    obtain ⟨hyx1, hxy1, hinner1⟩ := product_three_unit_eq_one hyx_le hxy_le
      (inner_alpha_le_one hp hα hα') hT_expand
    obtain ⟨μ, hμ_norm, rfl⟩ := eq_smul_of_lpNorm_eq_one_of_inner_eq hp hα hα' hinner1
    have hαβ : ∑ i : Fin d, α i * β i = 1 := sum_mul_dualLpConjVec_eq_one hp hα
    have hsum_smul : ∑ i : Fin d, (μ • α) i * β i = μ := by
      simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, hαβ, mul_one]
    rw [hsum_smul] at hT_expand
    exact ⟨μ, hμ_norm, rfl, hyx1, hxy1, hT_expand⟩
  rcases hsmooth with hx_sm | hxStar_sm
  · refine Or.inr fun y yStar hyy α' hα' hT1 ↦ ?_
    obtain ⟨hy_norm, hyStar_norm, hyy1⟩ := (mem_piSet_iff 𝕜 X).mp hyy
    obtain ⟨μ, _, hα_eq, hyx1, _, hprod⟩ := hstep y yStar hyy α' hα' hT1
    have hx_sub := (NormedSpace.isSmoothAt_def.mp hx_sm).2
    have hx_dual : xStar ∈ TauCeti.dualitySet 𝕜 x :=
      ((mem_piSet_iff_dualitySet 𝕜 X).mp hxx).2
    have hscaled_dual : star (yStar x) • yStar ∈ TauCeti.dualitySet 𝕜 x := by
      rw [TauCeti.mem_dualitySet_iff]
      refine ⟨?_, ?_⟩
      · simp only [smul_apply, smul_eq_mul, hx_norm, RCLike.ofReal_one, one_pow]
        rw [RCLike.star_def, RCLike.conj_mul, hyx1]
        simp
      · rw [norm_smul, norm_star, hyx1, one_mul, hyStar_norm, hx_norm]
    have hyStar_eq : yStar = yStar x • xStar := by
      have heq := hx_sub hscaled_dual hx_dual
      have hmul := congrArg (yStar x • ·) heq
      have h1 : yStar x * star (yStar x) = 1 := by
        rw [RCLike.star_def, RCLike.mul_conj, hyx1]
        simp
      rwa [smul_smul, h1, one_smul] at hmul
    have h1 : yStar x * xStar y = 1 := by
      have happ := DFunLike.congr_fun hyStar_eq y
      rw [smul_apply, smul_eq_mul, hyy1] at happ
      exact happ.symm
    have hμ_one : μ = 1 := by
      rw [← mul_assoc] at hprod
      rwa [h1, one_mul] at hprod
    refine ⟨by rw [hα_eq, hμ_one, one_smul], star (yStar x), ?_, ?_⟩
    · rw [norm_star, hyx1]
    · calc yStar = yStar x • xStar := hyStar_eq
        _ = star (star (yStar x)) • xStar := by rw [star_star]
  · refine Or.inl fun y yStar hyy α' hα' hT1 ↦ ?_
    obtain ⟨hy_norm, _, hyy1⟩ := (mem_piSet_iff 𝕜 X).mp hyy
    obtain ⟨μ, _, hα_eq, _, hxy1, hprod⟩ := hstep y yStar hyy α' hα' hT1
    have hxStar_sub := (NormedSpace.isSmoothAt_def.mp hxStar_sm).2
    let ι := NormedSpace.inclusionInDoubleDualLi 𝕜 (E := X)
    have hιx : ι x ∈ TauCeti.dualitySet 𝕜 xStar := by
      rw [TauCeti.mem_dualitySet_iff]
      refine ⟨?_, ?_⟩
      · change xStar x = (‖xStar‖ : 𝕜) ^ 2
        simp [hxx1, hxStar_norm]
      · change ‖ι x‖ = ‖xStar‖
        rw [ι.norm_map, hx_norm, hxStar_norm]
    have hιy : star (xStar y) • ι y ∈ TauCeti.dualitySet 𝕜 xStar := by
      rw [TauCeti.mem_dualitySet_iff]
      refine ⟨?_, ?_⟩
      · change star (xStar y) * xStar y = (‖xStar‖ : 𝕜) ^ 2
        rw [RCLike.star_def, RCLike.conj_mul, hxy1, hxStar_norm]
      · change ‖star (xStar y) • ι y‖ = ‖xStar‖
        rw [norm_smul, norm_star, hxy1, one_mul, ι.norm_map, hy_norm, hxStar_norm]
    have hy_eq : y = xStar y • x := by
      have heq := hxStar_sub hιy hιx
      have hmul := congrArg (xStar y • ·) heq
      have h1 : xStar y * star (xStar y) = 1 := by
        rw [RCLike.star_def, RCLike.mul_conj, hxy1]
        simp
      rw [smul_smul, h1, one_smul, ← map_smul] at hmul
      exact ι.injective hmul
    have h1 : xStar y * yStar x = 1 := by
      have happ := congrArg yStar hy_eq
      rw [map_smul, smul_eq_mul, hyy1] at happ
      exact happ.symm
    have hμ_one : μ = 1 := by
      have : (xStar y * yStar x) * μ = 1 := by
        calc (xStar y * yStar x) * μ = yStar x * (xStar y * μ) := by ring
          _ = 1 := hprod
      rwa [h1, one_mul] at this
    exact ⟨by rw [hα_eq, hμ_one, one_smul], xStar y, hxy1, hy_eq⟩

/-- **Theorem 2.6(ii)**: If `dim X < ∞`, `(x, x*) ∈ Π`, `x ∈ E_X`, `x* ∈ E_{X*}`,
and `x` is an exposed point of `B_X`, then `(α_1 x* ⊗ x, ..., α_d x* ⊗ x) ∈ E_{Z*}` for all
`α ∈ S_{ℓ_q^d}`. -/
theorem rankOneTupleFunctional_mem_dualUnitBallExt_of_exposed
    {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [NormedSpace.IsNumericalRadiusNorm 𝕜 X] [FiniteDimensional 𝕜 X]
    {d : ℕ} {p : ℝ} [Fact (1 < p)]
    {x : X} {xStar : StrongDual 𝕜 X} (hxx : (x, xStar) ∈ piSet 𝕜 X)
    (hx_ext : x ∈ unitBallExt 𝕜 X) (hxStar_ext : xStar ∈ dualUnitBallExt 𝕜 X)
    (hexp : x ∈ unitBallExposed 𝕜 X)
    {α : Fin d → 𝕜} (hα : lpNorm (Real.conjExponent p) α = 1) :
    rankOneTupleFunctional (p := p) 𝕜 α hxx ∈
      dualUnitBallExt 𝕜 (JointNumRadTuple 𝕜 X d p) := by
  have hp : 1 < p := Fact.out
  obtain ⟨hx_norm, _, _⟩ := (mem_piSet_iff 𝕜 X).mp hxx
  have : Nontrivial X := ⟨⟨x, 0, fun h ↦ by simp [h] at hx_norm⟩⟩
  obtain ⟨_, uStar, huStar_norm, huStar_x, huStar_exp⟩ := (mem_unitBallExposed_iff 𝕜 X).mp hexp
  refine rankOneTupleFunctional_mem_dualUnitBallExt_of_supporting_functional
    hxx hx_ext hxStar_ext hα huStar_norm huStar_x (Or.inl fun y yStar hyy α' hα' hT1 ↦ ?_)
  obtain ⟨hy_norm, hyStar_norm, hyy1⟩ := (mem_piSet_iff 𝕜 X).mp hyy
  let β : Fin d → 𝕜 := dualLpConjVec p α
  rw [rankOneTupleFunctional_apply] at hT1
  simp only [smul_apply, ContinuousLinearMap.smulRight_apply, map_smul, smul_eq_mul] at hT1
  have hT_expand : yStar x * (uStar y * ∑ i : Fin d, α' i * β i) = 1 := by
    calc yStar x * (uStar y * ∑ i : Fin d, α' i * β i)
        = ∑ i : Fin d, α' i * (β i * (uStar y * yStar x)) := by
            simp only [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ ↦ by ring
      _ = 1 := hT1
  have hyx_le : ‖yStar x‖ ≤ 1 := by
    calc ‖yStar x‖ ≤ ‖yStar‖ * ‖x‖ := yStar.le_opNorm x
      _ = 1 * 1 := by rw [hyStar_norm, hx_norm]
      _ = 1 := one_mul 1
  have huy_le : ‖uStar y‖ ≤ 1 := by
    calc ‖uStar y‖ ≤ ‖uStar‖ * ‖y‖ := uStar.le_opNorm y
      _ = 1 * 1 := by rw [huStar_norm, hy_norm]
      _ = 1 := one_mul 1
  obtain ⟨_, huy1, hinner1⟩ := product_three_unit_eq_one hyx_le huy_le
    (inner_alpha_le_one hp hα hα') hT_expand
  obtain ⟨μ, _, rfl⟩ := eq_smul_of_lpNorm_eq_one_of_inner_eq hp hα hα' hinner1
  have hαβ : ∑ i : Fin d, α i * β i = 1 := sum_mul_dualLpConjVec_eq_one hp hα
  have hsum_smul : ∑ i : Fin d, (μ • α) i * β i = μ := by
    simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, hαβ, mul_one]
  rw [hsum_smul] at hT_expand
  have hrot_mem : star (uStar y) • y ∈ Metric.closedBall (0 : X) 1 := by
    rw [mem_closedBall_zero_iff, norm_smul, norm_star, huy1, one_mul, hy_norm]
  have hrot_val : uStar (star (uStar y) • y) = 1 := by
    rw [map_smul, smul_eq_mul, RCLike.star_def, RCLike.conj_mul, huy1]
    simp
  have hrot_eq : star (uStar y) • y = x := huStar_exp _ hrot_mem hrot_val
  have hy_eq : y = uStar y • x := by
    have hmul := congrArg (uStar y • ·) hrot_eq
    have h1 : uStar y * star (uStar y) = 1 := by
      rw [RCLike.star_def, RCLike.mul_conj, huy1]
      simp
    rwa [smul_smul, h1, one_smul] at hmul
  have h1 : uStar y * yStar x = 1 := by
    have happ := congrArg yStar hy_eq
    rw [map_smul, smul_eq_mul, hyy1] at happ
    exact happ.symm
  have hμ_one : μ = 1 := by
    have : (uStar y * yStar x) * μ = 1 := by
      calc (uStar y * yStar x) * μ = yStar x * (uStar y * μ) := by ring
        _ = 1 := hT_expand
    rwa [h1, one_mul] at this
  exact ⟨by rw [hμ_one, one_smul], uStar y, huy1, hy_eq⟩

private lemma mem_unitBallExposed_of_isPolyhedral {X : Type*} [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] [FiniteDimensional 𝕜 X] [Nontrivial X]
    (hpoly : @NormedSpace.IsPolyhedral X _ (compHomNormedSpace (𝕜 := 𝕜) X))
    {x : X} (hx_ext : x ∈ unitBallExt 𝕜 X) :
    x ∈ unitBallExposed 𝕜 X := by
  let _ : NormedSpace ℝ X := compHomNormedSpace (𝕜 := 𝕜) X
  have : IsScalarTower ℝ 𝕜 X := ⟨fun r c v ↦ by
    rw [Algebra.smul_def, mul_smul]
    rfl⟩
  have : FiniteDimensional ℝ X := Module.Finite.trans 𝕜 X
  have : ProperSpace X := FiniteDimensional.proper 𝕜 X
  rw [unitBallExt_def] at hx_ext
  have hx_sph : x ∈ Metric.sphere (0 : X) 1 :=
    extremePoints_closedBall_subset_sphere hx_ext
  have hx_norm : ‖x‖ = 1 := mem_sphere_zero_iff_norm.mp hx_sph
  let E_set : Set X := (Metric.closedBall (0 : X) 1).extremePoints ℝ
  have hE_fin : E_set.Finite := NormedSpace.isPolyhedral_iff.mp hpoly
  let F_set : Set X := E_set \ {x}
  let K : Set X := convexHull ℝ F_set
  have hK_conv : Convex ℝ K := convex_convexHull ℝ F_set
  have hK_closed : IsClosed K := (hE_fin.sdiff.isCompact_convexHull (𝕜 := ℝ)).isClosed
  have hx_not_K : x ∉ K := by
    intro hxK
    rw [mem_convexHull_iff_exists_fintype] at hxK
    obtain ⟨ι, _, w, z, hw_nn, hw_sum, hz_mem, hcomb⟩ := hxK
    classical
    have hex_w : ∃ j : ι, w j ≠ 0 := by
      by_contra hall
      push Not at hall
      simp [hall] at hw_sum
    obtain ⟨j₀, hwj₀⟩ := hex_w
    have hzj₀ : z j₀ = x :=
      eq_of_mem_extremePoints_of_sum_smul_eq (convex_closedBall (0 : X) 1) hx_ext
        Finset.univ (fun i _ ↦ hw_nn i) hw_sum
        (fun i _ ↦ extremePoints_subset (hz_mem i).1) hcomb (Finset.mem_univ j₀) hwj₀
    exact (hz_mem j₀).2 (mem_singleton_iff.mpr hzj₀)
  obtain ⟨L, u, hLu, hux⟩ := geometric_hahn_banach_closed_point hK_conv hK_closed hx_not_K
  have hneg_ext : -x ∈ E_set := by
    rw [mem_extremePoints_iff_left]
    refine ⟨by simp [hx_norm], fun u₁ hu₁ u₂ hu₂ hopen ↦ ?_⟩
    have hopen_neg : x ∈ openSegment ℝ (-u₁) (-u₂) := by
      rw [openSegment_eq_image] at hopen ⊢
      obtain ⟨t, ht, hcomb⟩ := hopen
      dsimp only at hcomb
      refine ⟨t, ht, ?_⟩
      calc (1 - t) • (-u₁) + t • (-u₂) = -((1 - t) • u₁ + t • u₂) := by module
        _ = -(-x) := by rw [hcomb]
        _ = x := neg_neg x
    have hu₁_eq := (mem_extremePoints_iff_left.mp hx_ext).2 (-u₁) (by simpa using hu₁)
      (-u₂) (by simpa using hu₂) hopen_neg
    exact neg_injective (hu₁_eq.trans (neg_neg x).symm)
  have hneg_ne : -x ≠ x := by
    intro hneg
    have h2 : (2 : ℝ) • x = 0 := by
      calc (2 : ℝ) • x = x + x := two_smul ℝ x
        _ = -x + x := by nth_rw 1 [← hneg]
        _ = 0 := neg_add_cancel x
    have hx0 : x = 0 := (smul_eq_zero.mp h2).resolve_left (by norm_num)
    simp [hx0] at hx_norm
  have hneg_K : -x ∈ K := subset_convexHull ℝ F_set ⟨hneg_ext, mem_singleton_iff.not.mpr hneg_ne⟩
  have hLx_pos : 0 < L x := by
    have hneg_lt : L (-x) < L x := (hLu (-x) hneg_K).trans hux
    rw [map_neg] at hneg_lt
    linarith
  let L₀ : StrongDual ℝ X := (L x)⁻¹ • L
  have hL₀_x : L₀ x = 1 := by
    simp [L₀, inv_mul_cancel₀ hLx_pos.ne']
  have hL₀_F : ∀ y ∈ F_set, L₀ y < 1 := by
    intro y hy
    have hlt : L y < L x := (hLu y (subset_convexHull ℝ F_set hy)).trans hux
    change (L x)⁻¹ * L y < 1
    rwa [inv_mul_lt_iff₀ hLx_pos, mul_one]
  have hL₀_ball : ∀ z ∈ Metric.closedBall (0 : X) 1, L₀ z ≤ 1 := by
    intro z hz
    have hkm : Metric.closedBall (0 : X) 1 = convexHull ℝ E_set :=
      (Convex.convexHull_extremePoints (isCompact_closedBall (0 : X) 1)
        (convex_closedBall (0 : X) 1)).symm
    rw [hkm, mem_convexHull_iff_exists_fintype] at hz
    obtain ⟨ι, _, w, e, hw_nn, hw_sum, he_mem, rfl⟩ := hz
    calc L₀ (∑ i : ι, w i • e i) = ∑ i : ι, w i * L₀ (e i) := by
          simp [map_sum, map_smul, smul_eq_mul]
      _ ≤ ∑ i : ι, w i * 1 := by
          refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left ?_ (hw_nn i)
          by_cases hxi : e i = x
          · rw [hxi, hL₀_x]
          · exact (hL₀_F (e i) ⟨he_mem i, mem_singleton_iff.not.mpr hxi⟩).le
      _ = 1 := by simp [hw_sum]
  have hL₀_norm : ‖L₀‖ = 1 := by
    refine le_antisymm ?_ ?_
    · refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z ↦ ?_
      rw [one_mul, Real.norm_eq_abs, abs_le]
      rcases eq_or_ne z 0 with rfl | hz0
      · simp
      · have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
        have hunit : ‖z‖⁻¹ • z ∈ Metric.closedBall (0 : X) 1 := by
          rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hz_pos.le),
            inv_mul_cancel₀ hz_pos.ne']
        have hnunit : ‖z‖⁻¹ • (-z) ∈ Metric.closedBall (0 : X) 1 := by
          rw [mem_closedBall_zero_iff, norm_smul, norm_neg,
            Real.norm_of_nonneg (inv_nonneg.mpr hz_pos.le), inv_mul_cancel₀ hz_pos.ne']
        have h1 := hL₀_ball _ hunit
        have h2 := hL₀_ball _ hnunit
        simp only [map_smul, map_neg, smul_eq_mul] at h1 h2
        rw [inv_mul_le_iff₀ hz_pos, mul_one] at h1 h2
        exact ⟨by linarith, h1⟩
    · have hop := L₀.le_opNorm x
      rw [hL₀_x, hx_norm, mul_one, Real.norm_of_nonneg zero_le_one] at hop
      exact hop
  let uStar : StrongDual 𝕜 X := L₀.extendRCLike
  have huStar_norm : ‖uStar‖ = 1 := by
    change ‖StrongDual.extendRCLikeₗᵢ (𝕜 := 𝕜) L₀‖ = 1
    rw [LinearIsometryEquiv.norm_map, hL₀_norm]
  have huStar_x : uStar x = 1 := by
    refine unit_of_norm_le_one_of_re_eq_one ?_ ?_
    · calc ‖uStar x‖ ≤ ‖uStar‖ * ‖x‖ := uStar.le_opNorm x
        _ = 1 * 1 := by rw [huStar_norm, hx_norm]
        _ = 1 := one_mul 1
    · simp [uStar, hL₀_x]
  refine (mem_unitBallExposed_iff 𝕜 X).mpr ⟨hx_norm, uStar, huStar_norm, huStar_x,
    fun z hz hzu ↦ ?_⟩
  have hL₀_z : L₀ z = 1 := by
    have hre := congrArg RCLike.re hzu
    simpa [uStar] using hre
  have hkm : Metric.closedBall (0 : X) 1 = convexHull ℝ E_set :=
    (Convex.convexHull_extremePoints (isCompact_closedBall (0 : X) 1)
      (convex_closedBall (0 : X) 1)).symm
  rw [hkm, mem_convexHull_iff_exists_fintype] at hz
  obtain ⟨ι, _, w, e, hw_nn, hw_sum, he_mem, rfl⟩ := hz
  classical
  have hsum_zero : ∑ i : ι, w i * (1 - L₀ (e i)) = 0 := by
    have hsum1 : ∑ i : ι, w i * L₀ (e i) = 1 := by
      simpa [map_sum, map_smul, smul_eq_mul] using hL₀_z
    simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib, hw_sum, hsum1, sub_self]
  have he_le : ∀ i : ι, L₀ (e i) ≤ 1 := fun i ↦
    hL₀_ball (e i) (extremePoints_subset (he_mem i))
  calc ∑ i : ι, w i • e i = ∑ i : ι, w i • x := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rcases eq_or_ne (w i) 0 with hwi | hwi
        · simp [hwi]
        · have hterm0 := (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦
            mul_nonneg (hw_nn k) (sub_nonneg.mpr (he_le k))).mp hsum_zero i (Finset.mem_univ i)
          have hL_ei : L₀ (e i) = 1 := by
            have : 1 - L₀ (e i) = 0 := (mul_eq_zero.mp hterm0).resolve_left hwi
            linarith
          have hei_x : e i = x := by
            by_contra hne
            linarith [hL₀_F (e i) ⟨he_mem i, mem_singleton_iff.not.mpr hne⟩]
          rw [hei_x]
    _ = (∑ i : ι, w i) • x := (Finset.sum_smul (s := Finset.univ) (f := w) (x := x)).symm
    _ = x := by rw [hw_sum, one_smul]

private lemma mem_unitBallExposed_of_finrank_eq_two {X : Type*} [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] [FiniteDimensional 𝕜 X] (hdim : Module.finrank 𝕜 X = 2)
    {x : X} (hx_norm : ‖x‖ = 1) (hnotsm : ¬ (TauCeti.dualitySet 𝕜 x).Subsingleton) :
    x ∈ unitBallExposed 𝕜 X := by
  have : Nontrivial X := ⟨⟨x, 0, fun h ↦ by simp [h] at hx_norm⟩⟩
  rw [Set.Subsingleton] at hnotsm
  push Not at hnotsm
  obtain ⟨f₁, hf₁, f₂, hf₂, hf₁₂⟩ := hnotsm
  obtain ⟨hf₁x, hf₁n⟩ := TauCeti.mem_dualitySet_iff.mp hf₁
  obtain ⟨hf₂x, hf₂n⟩ := TauCeti.mem_dualitySet_iff.mp hf₂
  rw [hx_norm, RCLike.ofReal_one, one_pow] at hf₁x hf₂x
  rw [hx_norm] at hf₁n hf₂n
  have hli : LinearIndependent 𝕜 ![f₁, f₂] := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hx_eval : g 0 + g 1 = 0 := by
      have happ := DFunLike.congr_fun hg x
      simpa [Fin.sum_univ_two, add_apply, smul_apply, smul_eq_mul, hf₁x, hf₂x] using happ
    have hg1 : g 1 = -g 0 := eq_neg_of_add_eq_zero_right hx_eval
    have hdiff : g 0 • (f₁ - f₂) = 0 := by
      have h2 : g 0 • f₁ + g 1 • f₂ = 0 := by simpa [Fin.sum_univ_two] using hg
      rw [hg1, neg_smul, ← sub_eq_add_neg, ← smul_sub] at h2
      exact h2
    have hg0 : g 0 = 0 := (smul_eq_zero.mp hdiff).resolve_right (sub_ne_zero.mpr hf₁₂)
    intro i
    fin_cases i
    · exact hg0
    · simp [hg1, hg0]
  have hspan_top : Submodule.span 𝕜 (Set.range ![f₁, f₂]) = ⊤ := by
    let e : StrongDual 𝕜 X ≃ₗ[𝕜] Module.Dual 𝕜 X :=
      { toLinearMap := ContinuousLinearMap.coeLM 𝕜
        invFun := fun f ↦ ⟨f, f.continuous_of_finiteDimensional⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    refine Submodule.eq_top_of_finrank_eq ?_
    rw [finrank_span_eq_card hli, Fintype.card_fin, e.finrank_eq, Subspace.dual_finrank_eq, hdim]
  let uStar : StrongDual 𝕜 X := ((1 / 2 : ℝ) : 𝕜) • f₁ + ((1 / 2 : ℝ) : 𝕜) • f₂
  have huStar_x : uStar x = 1 := by
    simp only [uStar, add_apply, smul_apply, smul_eq_mul, hf₁x, hf₂x, mul_one]
    rw [← RCLike.ofReal_add]
    norm_num
  have huStar_norm : ‖uStar‖ = 1 := by
    refine le_antisymm ?_ ?_
    · calc ‖uStar‖ ≤ ‖((1 / 2 : ℝ) : 𝕜) • f₁‖ + ‖((1 / 2 : ℝ) : 𝕜) • f₂‖ := norm_add_le _ _
        _ = (1 / 2 : ℝ) * ‖f₁‖ + (1 / 2 : ℝ) * ‖f₂‖ := by simp [norm_smul]
        _ = 1 := by rw [hf₁n, hf₂n]; norm_num
    · have hop := uStar.le_opNorm x
      rw [huStar_x, norm_one, hx_norm, mul_one] at hop
      exact hop
  refine (mem_unitBallExposed_iff 𝕜 X).mpr ⟨hx_norm, uStar, huStar_norm, huStar_x,
    fun z hz hzu ↦ ?_⟩
  rw [mem_closedBall_zero_iff] at hz
  have hf₁z_le : ‖f₁ z‖ ≤ 1 := by
    calc ‖f₁ z‖ ≤ ‖f₁‖ * ‖z‖ := f₁.le_opNorm z
      _ ≤ 1 * 1 := mul_le_mul hf₁n.le hz (norm_nonneg z) zero_le_one
      _ = 1 := one_mul 1
  have hf₂z_le : ‖f₂ z‖ ≤ 1 := by
    calc ‖f₂ z‖ ≤ ‖f₂‖ * ‖z‖ := f₂.le_opNorm z
      _ ≤ 1 * 1 := mul_le_mul hf₂n.le hz (norm_nonneg z) zero_le_one
      _ = 1 := one_mul 1
  have hcombo : ((1 - (1 / 2 : ℝ) : ℝ) : 𝕜) * f₁ z + ((1 / 2 : ℝ) : 𝕜) * f₂ z = 1 := by
    have hhalf : (1 - (1 / 2 : ℝ) : ℝ) = (1 / 2 : ℝ) := by norm_num
    rw [hhalf]
    simpa [uStar, add_apply, smul_apply, smul_eq_mul] using hzu
  obtain ⟨hf₁z, hf₂z⟩ :=
    eq_one_of_rclike_convex_comb ⟨by norm_num, by norm_num⟩ hf₁z_le hf₂z_le hcombo
  by_contra hne
  have hsub_ne : z - x ≠ 0 := sub_ne_zero.mpr hne
  obtain ⟨φ, _, hφ⟩ := exists_dual_vector 𝕜 (z - x) (norm_ne_zero_iff.mpr hsub_ne)
  have hφ_mem : φ ∈ Submodule.span 𝕜 (Set.range ![f₁, f₂]) := by
    rw [hspan_top]
    exact Submodule.mem_top
  have hrange : Set.range ![f₁, f₂] = {f₁, f₂} := by
    ext ψ
    simp [or_comm]
  rw [hrange, Submodule.mem_span_pair] at hφ_mem
  obtain ⟨a, b, rfl⟩ := hφ_mem
  have happ : (a • f₁ + b • f₂) (z - x) = 0 := by
    simp [add_apply, smul_apply, map_sub, hf₁z, hf₁x, hf₂z, hf₂x]
  rw [hφ] at happ
  exact (norm_ne_zero_iff.mpr hsub_ne) (RCLike.ofReal_eq_zero.mp happ)

/-- **Corollary 2.7**: When `dim X < ∞` (`[FiniteDimensional 𝕜 X]`,
`[Nontrivial X]`, `[NeZero d]`), `E_{Z*} = U_d` whenever at least one of the following holds:
(i) `X` is smooth; (ii) `X*` is smooth; (iii) `X` is polyhedral; (iv) `dim X = 2`. -/
theorem dualUnitBallExt_eq_udSet_of_smooth_or_polyhedral_or_finrank_two
    {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [NormedSpace ℝ X] [IsScalarTower ℝ 𝕜 X]
    [NormedSpace.IsNumericalRadiusNorm 𝕜 X] [FiniteDimensional 𝕜 X] [Nontrivial X]
    {d : ℕ} [NeZero d] {p : ℝ} [Fact (1 < p)]
    (hcond : NormedSpace.IsSmoothNorm X ∨ NormedSpace.IsSmoothNorm (StrongDual 𝕜 X) ∨
      NormedSpace.IsPolyhedral X ∨ Module.finrank 𝕜 X = 2) :
    dualUnitBallExt 𝕜 (JointNumRadTuple 𝕜 X d p) = udSet 𝕜 X d p := by
  refine le_antisymm dualUnitBallExt_subset_udSet ?_
  rintro _ hf
  rw [udSet_def] at hf
  rcases hf with ⟨α, x, xStar, hxx, hα, hx_ext, hxStar_ext, rfl⟩
  obtain ⟨hx_norm, hxStar_norm, _⟩ := (mem_piSet_iff 𝕜 X).mp hxx
  have hx_ne : x ≠ 0 := by
    intro h
    simp [h] at hx_norm
  have hxStar_ne : xStar ≠ 0 := by
    intro h
    simp [h] at hxStar_norm
  rcases hcond with hX_sm | hXStar_sm | hpoly | hdim2
  · have : NormedSpace.IsSmoothNorm X := hX_sm
    exact rankOneTupleFunctional_mem_dualUnitBallExt_of_smooth hxx hx_ext hxStar_ext
      (Or.inl (NormedSpace.IsSmoothNorm.isSmoothAt hx_ne)) hα
  · have : NormedSpace.IsSmoothNorm (StrongDual 𝕜 X) := hXStar_sm
    exact rankOneTupleFunctional_mem_dualUnitBallExt_of_smooth hxx hx_ext hxStar_ext
      (Or.inr (NormedSpace.IsSmoothNorm.isSmoothAt hxStar_ne)) hα
  · have hmod : (inferInstance : Module ℝ X) = Module.compHom X (algebraMap ℝ 𝕜) := by
      ext r v
      change r • v = algebraMap ℝ 𝕜 r • v
      exact (algebraMap_smul 𝕜 r v).symm
    have hns : (inferInstance : NormedSpace ℝ X) = compHomNormedSpace (𝕜 := 𝕜) X := by
      cases ‹NormedSpace ℝ X›
      congr
    exact rankOneTupleFunctional_mem_dualUnitBallExt_of_exposed hxx hx_ext hxStar_ext
      (mem_unitBallExposed_of_isPolyhedral (hns ▸ hpoly) hx_ext) hα
  · by_cases hsm : (TauCeti.dualitySet 𝕜 x).Subsingleton
    · exact rankOneTupleFunctional_mem_dualUnitBallExt_of_smooth hxx hx_ext hxStar_ext
        (Or.inl (NormedSpace.isSmoothAt_def.mpr ⟨hx_ne, hsm⟩)) hα
    · exact rankOneTupleFunctional_mem_dualUnitBallExt_of_exposed hxx hx_ext hxStar_ext
        (mem_unitBallExposed_of_finrank_eq_two hdim2 hx_norm hsm) hα

/-- **Corollary 2.8 (`\label{cor-11}`, Hilbert space case)**: For a finite-dimensional inner
product space `H`, `E_{Z*} = { (α_1 x ⊗ x, ..., α_d x ⊗ x) | α ∈ S_{ℓ_q^d}, x ∈ S_H }`. -/
theorem dualUnitBallExt_hilbert {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] [NormedSpace.IsNumericalRadiusNorm 𝕜 H]
    [FiniteDimensional 𝕜 H] [Nontrivial H]
    {d : ℕ} [NeZero d] {p : ℝ} [Fact (1 < p)] :
    dualUnitBallExt 𝕜 (JointNumRadTuple 𝕜 H d p) =
      {f | ∃ (α : Fin d → 𝕜) (x : H) (hx : ‖x‖ = 1), lpNorm (Real.conjExponent p) α = 1 ∧
        f = rankOneTupleFunctional 𝕜 α ((mem_piSet_innerProductSpace_iff 𝕜).mpr ⟨hx, rfl⟩)} := by
  let _ : NormedSpace ℝ H := compHomNormedSpace (𝕜 := 𝕜) H
  have : IsScalarTower ℝ 𝕜 H := ⟨fun r c v ↦ by
    rw [Algebra.smul_def, mul_smul]
    rfl⟩
  have hH_sm : NormedSpace.IsSmoothNorm H := NormedSpace.isSmoothNorm_of_innerProductSpace 𝕜
  rw [dualUnitBallExt_eq_udSet_of_smooth_or_polyhedral_or_finrank_two (Or.inl hH_sm)]
  ext f
  rw [udSet_def]
  simp only [mem_ofPred_eq]
  constructor
  · rintro ⟨α, x, xStar, hxx, hα, _, _, rfl⟩
    obtain ⟨hx, rfl⟩ := (mem_piSet_innerProductSpace_iff 𝕜).mp hxx
    exact ⟨α, x, hx, hα, rfl⟩
  · rintro ⟨α, x, hx, hα, rfl⟩
    have hx_ext : x ∈ unitBallExt 𝕜 H := by
      rw [unitBallExt_def]
      refine ⟨by simp [hx], fun u hu v hv hopen ↦ ?_⟩
      rcases hopen with ⟨a, b, ha, hb, hab, hcomb⟩
      have hb_eq : b = 1 - a := by linarith
      subst hb_eq
      rw [mem_closedBall_zero_iff] at hu hv
      have hcomb' : ((1 - (1 - a) : ℝ) : 𝕜) • u + ((1 - a : ℝ) : 𝕜) • v = x := by
        change ((a : ℝ) : 𝕜) • u + ((1 - a : ℝ) : 𝕜) • v = x at hcomb
        simpa [sub_sub_cancel] using hcomb
      let t : ℝ := 1 - a
      have ht : t ∈ Set.Ioo (0 : ℝ) 1 := ⟨hb, by linarith⟩
      change ((1 - t : ℝ) : 𝕜) • u + (t : 𝕜) • v = x at hcomb'
      have h1 : (1 : ℝ) ≤ (1 - t) * ‖u‖ + t * ‖v‖ := by
        calc (1 : ℝ) = ‖x‖ := hx.symm
          _ = ‖((1 - t : ℝ) : 𝕜) • u + (t : 𝕜) • v‖ := congrArg norm hcomb'.symm
          _ ≤ ‖((1 - t : ℝ) : 𝕜) • u‖ + ‖(t : 𝕜) • v‖ := norm_add_le _ _
          _ = (1 - t) * ‖u‖ + t * ‖v‖ := by
              rw [norm_smul, norm_smul, RCLike.norm_ofReal, RCLike.norm_ofReal,
                abs_of_nonneg (sub_nonneg.mpr ht.2.le), abs_of_nonneg ht.1.le]
      have hu_norm : ‖u‖ = 1 := by nlinarith [ht.1, ht.2, norm_nonneg u, norm_nonneg v]
      have hv_norm : ‖v‖ = 1 := by nlinarith [ht.1, ht.2, norm_nonneg u, norm_nonneg v]
      have hsum_norm : ‖u + v‖ = 2 := by
        have htri : ‖u + v‖ ≤ 2 := by linarith [norm_add_le u v]
        have hre_ge : 2 ≤ RCLike.re ⟪u + v, x⟫_𝕜 := by
          have hx_u : RCLike.re ⟪u, x⟫_𝕜 = 1 := by
            have hre1 : (1 - t) * RCLike.re ⟪u, x⟫_𝕜 + t * RCLike.re ⟪v, x⟫_𝕜 = 1 := by
              have hinner_x : ⟪((1 - t : ℝ) : 𝕜) • u + (t : 𝕜) • v, x⟫_𝕜 = 1 := by
                rw [hcomb', inner_self_eq_norm_sq_to_K, hx, RCLike.ofReal_one, one_pow]
              have := congrArg RCLike.re hinner_x
              rw [inner_add_left, inner_smul_left, inner_smul_left, RCLike.conj_ofReal,
                RCLike.conj_ofReal, map_add, RCLike.re_ofReal_mul, RCLike.re_ofReal_mul] at this
              simpa using this
            have hle_u : RCLike.re ⟪u, x⟫_𝕜 ≤ 1 := by
              calc RCLike.re ⟪u, x⟫_𝕜 ≤ ‖⟪u, x⟫_𝕜‖ := RCLike.re_le_norm _
                _ ≤ ‖u‖ * ‖x‖ := norm_inner_le_norm u x
                _ = 1 := by rw [hu_norm, hx, mul_one]
            have hle_v : RCLike.re ⟪v, x⟫_𝕜 ≤ 1 := by
              calc RCLike.re ⟪v, x⟫_𝕜 ≤ ‖⟪v, x⟫_𝕜‖ := RCLike.re_le_norm _
                _ ≤ ‖v‖ * ‖x‖ := norm_inner_le_norm v x
                _ = 1 := by rw [hv_norm, hx, mul_one]
            nlinarith [ht.1, ht.2]
          have hx_v : RCLike.re ⟪v, x⟫_𝕜 = 1 := by
            have hre1 : (1 - t) * RCLike.re ⟪u, x⟫_𝕜 + t * RCLike.re ⟪v, x⟫_𝕜 = 1 := by
              have hinner_x : ⟪((1 - t : ℝ) : 𝕜) • u + (t : 𝕜) • v, x⟫_𝕜 = 1 := by
                rw [hcomb', inner_self_eq_norm_sq_to_K, hx, RCLike.ofReal_one, one_pow]
              have := congrArg RCLike.re hinner_x
              rw [inner_add_left, inner_smul_left, inner_smul_left, RCLike.conj_ofReal,
                RCLike.conj_ofReal, map_add, RCLike.re_ofReal_mul, RCLike.re_ofReal_mul] at this
              simpa using this
            have hle_u : RCLike.re ⟪u, x⟫_𝕜 ≤ 1 := by
              calc RCLike.re ⟪u, x⟫_𝕜 ≤ ‖⟪u, x⟫_𝕜‖ := RCLike.re_le_norm _
                _ ≤ ‖u‖ * ‖x‖ := norm_inner_le_norm u x
                _ = 1 := by rw [hu_norm, hx, mul_one]
            have hle_v : RCLike.re ⟪v, x⟫_𝕜 ≤ 1 := by
              calc RCLike.re ⟪v, x⟫_𝕜 ≤ ‖⟪v, x⟫_𝕜‖ := RCLike.re_le_norm _
                _ ≤ ‖v‖ * ‖x‖ := norm_inner_le_norm v x
                _ = 1 := by rw [hv_norm, hx, mul_one]
            nlinarith [ht.1, ht.2]
          rw [inner_add_left, map_add, hx_u, hx_v]
          norm_num
        have hle_norm : RCLike.re ⟪u + v, x⟫_𝕜 ≤ ‖u + v‖ := by
          calc RCLike.re ⟪u + v, x⟫_𝕜 ≤ ‖⟪u + v, x⟫_𝕜‖ := RCLike.re_le_norm _
            _ ≤ ‖u + v‖ * ‖x‖ := norm_inner_le_norm _ _
            _ = ‖u + v‖ := by rw [hx, mul_one]
        linarith
      have hpar := parallelogram_law_with_norm 𝕜 u v
      rw [hsum_norm, hu_norm, hv_norm] at hpar
      have huv_eq : u = v := by
        have hsq : ‖u - v‖ ^ 2 = 0 := by nlinarith [norm_nonneg (u - v)]
        exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq))
      subst huv_eq
      have hx_u : x = u := by
        rw [← add_smul, ← RCLike.ofReal_add, sub_add_cancel, RCLike.ofReal_one, one_smul] at hcomb'
        exact hcomb'.symm
      exact hx_u.symm
    have hxStar_ext : innerSL 𝕜 x ∈ dualUnitBallExt 𝕜 H := by
      rw [dualUnitBallExt_def, mem_extremePoints_iff_left]
      refine ⟨by simp [hx], fun uStar huStar vStar hvStar hopen ↦ ?_⟩
      rw [openSegment_eq_image] at hopen
      obtain ⟨t, ht, hcomb⟩ := hopen
      rw [mem_closedBall_zero_iff] at huStar hvStar
      have hu_x : ‖uStar x‖ ≤ 1 := by
        calc ‖uStar x‖ ≤ ‖uStar‖ * ‖x‖ := uStar.le_opNorm x
          _ ≤ 1 * 1 := mul_le_mul huStar hx.le (norm_nonneg x) zero_le_one
          _ = 1 := one_mul 1
      have hv_x : ‖vStar x‖ ≤ 1 := by
        calc ‖vStar x‖ ≤ ‖vStar‖ * ‖x‖ := vStar.le_opNorm x
          _ ≤ 1 * 1 := mul_le_mul hvStar hx.le (norm_nonneg x) zero_le_one
          _ = 1 := one_mul 1
      have hcombo : ((1 - t : ℝ) : 𝕜) * uStar x + (t : 𝕜) * vStar x = 1 := by
        have happ := DFunLike.congr_fun hcomb x
        simpa [add_apply, smul_apply, RCLike.real_smul_eq_coe_mul, innerSL_apply_apply,
          inner_self_eq_norm_sq_to_K, hx] using happ
      obtain ⟨hu1, hv1⟩ := eq_one_of_rclike_convex_comb ht hu_x hv_x hcombo
      have hu_norm : ‖uStar‖ = 1 := by
        refine le_antisymm huStar ?_
        have hop := uStar.le_opNorm x
        rw [hu1, norm_one, hx, mul_one] at hop
        exact hop
      exact ((mem_piSet_innerProductSpace_iff 𝕜).mp ((mem_piSet_iff 𝕜 H).mpr ⟨hx, hu_norm, hu1⟩)).2
    exact ⟨α, x, innerSL 𝕜 x, (mem_piSet_innerProductSpace_iff 𝕜).mpr ⟨hx, rfl⟩,
      hα, hx_ext, hxStar_ext, rfl⟩

/-- **Corollary 2.8 (`\label{cor-11}`, `d = 1` Hilbert space case)**: For a finite-dimensional inner
product space `H` and `d = 1`, `E_{Z*} = { α x ⊗ x | |α| = 1, x ∈ S_H }`. -/
theorem dualUnitBallExt_hilbert_fin_one {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] [NormedSpace.IsNumericalRadiusNorm 𝕜 H]
    [FiniteDimensional 𝕜 H] [Nontrivial H]
    {p : ℝ} [Fact (1 < p)] :
    dualUnitBallExt 𝕜 (JointNumRadTuple 𝕜 H 1 p) =
      {f | ∃ (c : 𝕜) (x : H) (hx : ‖x‖ = 1), ‖c‖ = 1 ∧
        f = rankOneTupleFunctional 𝕜 (fun _ : Fin 1 ↦ c)
          ((mem_piSet_innerProductSpace_iff 𝕜).mpr ⟨hx, rfl⟩)} := by
  have hp : 1 < p := Fact.out
  have hq0 : 0 < Real.conjExponent p := by linarith [one_lt_conjExponent hp]
  rw [dualUnitBallExt_hilbert]
  ext f
  simp only [mem_ofPred_eq]
  constructor
  · rintro ⟨α, x, hx, hα, rfl⟩
    refine ⟨α 0, x, hx, ?_, ?_⟩
    · have hlp1 : lpNorm (Real.conjExponent p) α = ‖α 0‖ := by
        rw [lpNorm_def, Fin.sum_univ_one, ← Real.rpow_mul (norm_nonneg _),
          mul_one_div_cancel hq0.ne', Real.rpow_one]
      rwa [hlp1] at hα
    · congr 1
      ext i
      rw [Fin.eq_zero i]
  · rintro ⟨c, x, hx, hc, rfl⟩
    refine ⟨fun _ ↦ c, x, hx, ?_, rfl⟩
    rw [lpNorm_def, Fin.sum_univ_one, hc, Real.one_rpow, Real.one_rpow]

/-- Non-degenerate joint-hypothesis witness instantiating
`dualUnitBallExt_eq_udSet_of_smooth_or_polyhedral_or_finrank_two` for `d = 2` and `p = 2` on both
`ℝ × ℝ` (polyhedral) and `EuclideanSpace ℂ (Fin 2)` (smooth inner product space). -/
theorem dualUnitBallExt_witness :
    let _ : Fact (1 < (2 : ℝ)) := ⟨by norm_num⟩
    dualUnitBallExt ℝ (JointNumRadTuple ℝ (ℝ × ℝ) 2 2) = udSet ℝ (ℝ × ℝ) 2 2 ∧
      dualUnitBallExt ℂ (JointNumRadTuple ℂ (EuclideanSpace ℂ (Fin 2)) 2 2) =
        udSet ℂ (EuclideanSpace ℂ (Fin 2)) 2 2 := by
  intro _
  refine ⟨?_, ?_⟩
  · exact dualUnitBallExt_eq_udSet_of_smooth_or_polyhedral_or_finrank_two
      (Or.inr (Or.inr (Or.inl NormedSpace.isPolyhedral_prod_real)))
  · exact dualUnitBallExt_eq_udSet_of_smooth_or_polyhedral_or_finrank_two
      (Or.inl (NormedSpace.isSmoothNorm_of_innerProductSpace ℂ))

end ExposedPoints

end

end Papers.arxiv_2507_04700
