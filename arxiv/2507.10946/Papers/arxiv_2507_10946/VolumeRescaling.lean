module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alina Ene, Huy Le Nguyen, Ta Duy Nguyen,
   Adrian Vladu, "Solving Linear Programs with Differential Privacy", arXiv:2507.10946,
   https://arxiv.org/abs/2507.10946. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_10946.Defs
public import Mathlib.Probability.Distributions.Gaussian.Multivariate

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.MeasureTheory.Constructions.HaarToSphere
import TauCeti.Probability.Distributions.Gaussian.Basic
import TauCeti.Probability.Distributions.Gaussian.Density
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Volume Rescaling and Hoberg–Rothvoss Direction Lemma

This module formalizes the geometric volume bounds and random halfspace direction lemma from
Section 3.3 of Alina Ene, Huy Le Nguyen, Ta Duy Nguyen, and Adrian Vladu,
*Solving Linear Programs with Differential Privacy* (`arXiv:2507.10946`):

* **Initial volume lower bound** (Lemma `lem:initital-volume`, Lemma 3 of Soheili–Peña 2013,
  `main.tex:582-585`): `initial_volume_lower_bound` and `initial_volume_half_lower_bound`,
  proving `vol(𝒫 ∩ ℬ) ≥ (ρ₀ / (1 + ρ₀))^d vol(ℬ) ≥ (ρ₀ / 2)^d vol(ℬ)`.
* **Rescaling volume increase** (Lemma `lem:increase-volume`, Lemma 4 of Soheili–Peña /
  Hoberg–Rothvoss, `main.tex:590-593`):
  - `increase_volume_counterexample_no_abs`: counterexample showing that the one-sided hypothesis
    `‖c‖⁻¹ max_{x ∈ 𝒫 ∩ ℬ} ⟪c, x⟫ ≤ 2 / (3 √d)` without absolute value fails (`d = 2`,
    `𝒫 = {x | x₁ ≤ 0}`, `c = e₁`).
  - `increase_volume`: repaired theorem under `‖c‖⁻¹ |⟪c, x⟫| ≤ 2 / (3 √d)` for all
    `x ∈ 𝒫 ∩ ℬ`, proving `vol(F_c(𝒫) ∩ ℬ) ≥ 1.02 · vol(𝒫 ∩ ℬ)`.
* **Hoberg–Rothvoss Lemma 6** (`lem:rothvoss-6`, `main.tex:757-762`):
  `hoberg_rothvoss_lemma6` proving that for unit rows `aᵢ`, weights `λᵢ ≥ 0` with `∑ λᵢ = 1`,
  and `g ~ N(0, I_d)`, the halfspace sum `∑_{⟪aᵢ, g⟫ ≥ 0} λᵢ aᵢ` has norm at least
  `1 / (4 √(π d))` (and hence at least `1 / (4 √π d)`) with probability at least `5 · 10⁻³`.
-/

open MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ENNReal RealInnerProductSpace NNReal

public section

namespace Papers.arxiv_2507_10946

/-! ### Lemma `lem:initital-volume` (Soheili–Peña Lemma 3) -/

/-- **Lemma `lem:initital-volume`** (Soheili–Peña 2013, Lemma 3, `main.tex:582-585`): if a
homogeneous LP `A` in `ℝᵈ` has margin `ρ₀ > 0` (`HasMargin A ρ₀`), then the inscribed ball of
radius `ρ₀ / (1 + ρ₀)` lies in `𝒫 ∩ ℬ`, giving
`vol(𝒫 ∩ ℬ) ≥ (ρ₀ / (1 + ρ₀))^d · vol(ℬ)`. -/
theorem initial_volume_lower_bound {d : ℕ} {A : HomogeneousLP d} {ρ₀ : ℝ}
    (hρ : 0 < ρ₀) (hM : HasMargin A ρ₀) :
    ENNReal.ofReal ((ρ₀ / (1 + ρ₀)) ^ d) * volume (unitBall d) ≤
      volume (feasibleCone A ∩ unitBall d) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have hsub : unitBall 0 ⊆ feasibleCone A ∩ unitBall 0 := by
      intro x hx
      refine ⟨mem_feasibleCone_iff.mpr fun a _ ↦ ?_, hx⟩
      have hx0 : x = 0 := Subsingleton.elim x 0
      simp [hx0]
    simpa using measure_mono hsub
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) :=
    ⟨⟨0, EuclideanSpace.single ⟨0, hd⟩ 1, by
      intro h
      have := congr_fun (congr_arg WithLp.ofLp h) ⟨0, hd⟩
      simp at this⟩⟩
  obtain ⟨x, hxB, hxM⟩ := hasMargin_iff.mp hM
  set r : ℝ := ρ₀ / (1 + ρ₀)
  have hr : 0 < r := div_pos hρ (by linarith)
  set z : EuclideanSpace ℝ (Fin d) := (1 + ρ₀)⁻¹ • x
  have hsub : Metric.closedBall z r ⊆ feasibleCone A ∩ unitBall d := by
    intro y hy
    rw [Metric.mem_closedBall, dist_eq_norm] at hy
    refine ⟨mem_feasibleCone_iff.mpr fun a ha ↦ ?_, ?_⟩
    · rw [← inner_normalizeVec_nonneg_iff]
      have hdecomp : y = z + (y - z) := by abel
      rw [hdecomp, inner_add_right]
      have h1 : r ≤ ⟪normalizeVec a, z⟫ := by
        rw [real_inner_smul_right, inv_mul_eq_div]
        exact div_le_div_of_nonneg_right (hxM a ha) (by linarith)
      have h2 : -r ≤ ⟪normalizeVec a, y - z⟫ := by
        have hcs := abs_real_inner_le_norm (normalizeVec a) (y - z)
        have hbd : ‖normalizeVec a‖ * ‖y - z‖ ≤ r := by
          calc ‖normalizeVec a‖ * ‖y - z‖ ≤ 1 * r :=
                mul_le_mul (norm_normalizeVec_le_one a) hy (norm_nonneg _) zero_le_one
            _ = r := one_mul r
        linarith [(abs_le.mp (hcs.trans hbd)).1]
      linarith
    · rw [mem_unitBall_iff]
      calc ‖y‖ = ‖z + (y - z)‖ := by congr 1; abel
        _ ≤ ‖z‖ + ‖y - z‖ := norm_add_le _ _
        _ ≤ (1 + ρ₀)⁻¹ * 1 + r := by
            gcongr
            rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (by linarith))]
            exact mul_le_mul_of_nonneg_left (mem_unitBall_iff.mp hxB) (inv_pos.mpr (by linarith)).le
        _ = 1 := by
            dsimp only [r]
            have hne : (1 : ℝ) + ρ₀ ≠ 0 := by linarith
            field_simp
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = d := finrank_euclideanSpace_fin
  have hunit : unitBall d = Metric.closedBall 0 1 := by
    ext y; rw [mem_unitBall_iff, Metric.mem_closedBall, dist_zero_right]
  calc ENNReal.ofReal (r ^ d) * volume (unitBall d)
      = ENNReal.ofReal (r ^ Module.finrank ℝ (EuclideanSpace ℝ (Fin d))) *
          volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) := by
        rw [hfin, hunit, Measure.addHaar_closedBall_eq_addHaar_ball]
    _ = volume (Metric.ball z r) :=
        (Measure.addHaar_ball (μ := volume) z hr.le).symm
    _ = volume (Metric.closedBall z r) :=
        (Measure.addHaar_closedBall_eq_addHaar_ball volume z r).symm
    _ ≤ volume (feasibleCone A ∩ unitBall d) := measure_mono hsub

/-- Corollary of `initial_volume_lower_bound` when `0 < ρ₀ ≤ 1`:
`vol(𝒫 ∩ ℬ) ≥ (ρ₀ / 2)^d · vol(ℬ)`. -/
theorem initial_volume_half_lower_bound {d : ℕ} {A : HomogeneousLP d} {ρ₀ : ℝ}
    (hρ : 0 < ρ₀) (hρ1 : ρ₀ ≤ 1) (hM : HasMargin A ρ₀) :
    ENNReal.ofReal ((ρ₀ / 2) ^ d) * volume (unitBall d) ≤
      volume (feasibleCone A ∩ unitBall d) := by
  refine le_trans ?_ (initial_volume_lower_bound hρ hM)
  gcongr
  linarith

/-! ### Lemma `lem:increase-volume` (Soheili–Peña / Hoberg–Rothvoss Lemma 4) -/

/-- Determinant of `stretchMap c` (`x ↦ x + ⟪c̄, x⟫ c̄`) is `2` whenever `c ≠ 0`. -/
theorem det_stretchMap {d : ℕ} {c : EuclideanSpace ℝ (Fin d)} (hc : c ≠ 0) :
    LinearMap.det (stretchMap c) = 2 := by
  have hd : 0 < d := by
    by_contra h
    have hd0 : d = 0 := by omega
    subst hd0
    exact hc (Subsingleton.elim c 0)
  set u : EuclideanSpace ℝ (Fin d) := normalizeVec c
  have hu : ‖u‖ = 1 := norm_normalizeVec_of_ne_zero hc
  have hu_ortho : Orthonormal ℝ (fun _ : Fin 1 ↦ u) := by
    rw [orthonormal_iff_ite]
    intro i j
    have hij : i = j := Subsingleton.elim i j
    subst hij
    simp [hu]
  set K : Submodule ℝ (EuclideanSpace ℝ (Fin d)) := Submodule.span ℝ {u}
  have hdimK : Module.finrank ℝ K = 1 :=
    finrank_span_singleton (norm_ne_zero_iff.mp (by rw [hu]; norm_num))
  have hdimKperp : Module.finrank ℝ (Kᗮ : Submodule ℝ (EuclideanSpace ℝ (Fin d))) = d - 1 := by
    have hadd := Submodule.finrank_add_finrank_orthogonal K
    rw [hdimK, finrank_euclideanSpace_fin] at hadd
    omega
  let bperp : OrthonormalBasis (Fin (d - 1)) ℝ (Kᗮ : Submodule ℝ (EuclideanSpace ℝ (Fin d))) :=
    stdOrthonormalBasis ℝ (Kᗮ : Submodule ℝ (EuclideanSpace ℝ (Fin d))) |>.reindex
      (Fintype.equivOfCardEq (by simp [hdimKperp]))
  let v : Fin d → EuclideanSpace ℝ (Fin d) := fun i ↦
    if h : i.1 = 0 then u else (bperp ⟨i.1 - 1, by omega⟩ : EuclideanSpace ℝ (Fin d))
  have hv_ortho : Orthonormal ℝ v := by
    rw [orthonormal_iff_ite]
    intro i j
    by_cases hi : i.1 = 0 <;> by_cases hj : j.1 = 0
    · have hij : i = j := Fin.ext (by omega)
      subst hij
      simp [v, hi, hu]
    · have hij : i ≠ j := fun h ↦ hj (h ▸ hi)
      simp only [v, hi, hj, ↓reduceDIte, hij, ↓reduceIte]
      have hmem : (bperp ⟨j.1 - 1, by omega⟩ : EuclideanSpace ℝ (Fin d)) ∈ Kᗮ :=
        (bperp ⟨j.1 - 1, by omega⟩).2
      exact hmem u (Submodule.subset_span (Set.mem_singleton u))
    · have hij : i ≠ j := fun h ↦ hi (h ▸ hj)
      simp only [v, hi, hj, ↓reduceDIte, hij, ↓reduceIte]
      have hmem : (bperp ⟨i.1 - 1, by omega⟩ : EuclideanSpace ℝ (Fin d)) ∈ Kᗮ :=
        (bperp ⟨i.1 - 1, by omega⟩).2
      rw [real_inner_comm]
      exact hmem u (Submodule.subset_span (Set.mem_singleton u))
    · simp only [v, hi, hj, ↓reduceDIte]
      have hb := bperp.orthonormal
      rw [orthonormal_iff_ite] at hb
      have hidx : (⟨i.1 - 1, by omega⟩ : Fin (d - 1)) = ⟨j.1 - 1, by omega⟩ ↔ i = j := by
        constructor
        · intro h
          have hv' : i.1 - 1 = j.1 - 1 := congrArg Fin.val h
          exact Fin.ext (by omega)
        · intro h; subst h; rfl
      simpa [hidx] using hb ⟨i.1 - 1, by omega⟩ ⟨j.1 - 1, by omega⟩
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  let B : Module.Basis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)) :=
    basisOfOrthonormalOfCardEqFinrank hv_ortho (by simp)
  rw [← LinearMap.det_toMatrix B]
  have hmat : LinearMap.toMatrix B B (stretchMap c) =
      Matrix.diagonal (fun i : Fin d ↦ if i.1 = 0 then (2 : ℝ) else 1) := by
    ext i j
    rw [LinearMap.toMatrix_apply, Matrix.diagonal_apply]
    have hBj : B j = v j := by
      dsimp only [B]
      rw [coe_basisOfOrthonormalOfCardEqFinrank]
    rw [hBj]
    by_cases hj : j.1 = 0
    · have hst : stretchMap c (v j) = (2 : ℝ) • B j := by
        rw [hBj]
        simp only [v, hj, ↓reduceDIte]
        rw [stretchMap_apply]
        have hu1 : ⟪u, u⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hu, one_pow]
        dsimp only [u] at hu1 ⊢
        rw [hu1, one_smul, two_smul]
      rw [hst, map_smul, B.repr_self, Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul]
      by_cases hij : i = j
      · subst hij; simp [hj]
      · simp [hij, Ne.symm hij]
    · have hst : stretchMap c (v j) = B j := by
        rw [hBj]
        simp only [v, hj, ↓reduceDIte]
        rw [stretchMap_apply]
        have hmem : (bperp ⟨j.1 - 1, by omega⟩ : EuclideanSpace ℝ (Fin d)) ∈ Kᗮ :=
          (bperp ⟨j.1 - 1, by omega⟩).2
        have hzero : ⟪u, (bperp ⟨j.1 - 1, by omega⟩ : EuclideanSpace ℝ (Fin d))⟫ = 0 :=
          hmem u (Submodule.subset_span (Set.mem_singleton u))
        dsimp only [u] at hzero
        rw [hzero, zero_smul, add_zero]
      rw [hst, B.repr_self, Finsupp.single_apply]
      by_cases hij : i = j
      · subst hij; simp [hj]
      · simp [hij, Ne.symm hij]
  rw [hmat, Matrix.det_diagonal]
  rw [Finset.prod_eq_single (⟨0, hd⟩ : Fin d)]
  · simp
  · intro b _ hb
    have hval : b.1 ≠ 0 := fun h ↦ hb (Fin.ext h)
    simp [hval]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Numerical inequality `1.02 ≤ 2 * exp (-2 / 3)` used in Lemma `lem:increase-volume`. -/
private theorem one_point_zero_two_le_two_mul_exp_neg_two_thirds :
    (102 / 100 : ℝ) ≤ 2 * Real.exp (-(2 / 3 : ℝ)) := by
  have he1 : Real.exp 1 < 272 / 100 := by
    have := Real.exp_one_lt_d9
    linarith
  have he2 : Real.exp 2 < (272 / 100 : ℝ) ^ 2 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add, ← sq]
    exact sq_lt_sq' (by linarith [Real.exp_pos 1]) he1
  have hcube : Real.exp (2 / 3 : ℝ) ^ 3 < (200 / 102 : ℝ) ^ 3 := by
    have h3 : Real.exp (2 / 3 : ℝ) ^ 3 = Real.exp 2 := by
      rw [← Real.exp_nat_mul]; congr 1; norm_num
    rw [h3]
    calc Real.exp 2 < (272 / 100 : ℝ) ^ 2 := he2
      _ < (200 / 102 : ℝ) ^ 3 := by norm_num
  have hlt : Real.exp (2 / 3 : ℝ) < 200 / 102 := by
    by_contra hge
    push Not at hge
    have hpow : (200 / 102 : ℝ) ^ 3 ≤ Real.exp (2 / 3 : ℝ) ^ 3 :=
      pow_le_pow_left₀ (by norm_num) hge 3
    linarith
  rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _)]
  linarith

/-- **Lemma `lem:increase-volume` (repaired)** (Lemma 4 of Soheili–Peña / Hoberg–Rothvoss,
`main.tex:590-593`): if `c ≠ 0` and `‖c‖⁻¹ |⟪c, x⟫| ≤ 2 / (3 √d)` for every `x ∈ 𝒫 ∩ ℬ`,
then `vol(F_c(𝒫) ∩ ℬ) ≥ 1.02 · vol(𝒫 ∩ ℬ)`. -/
theorem increase_volume {d : ℕ} (hd : 0 < d) {A : HomogeneousLP d}
    {c : EuclideanSpace ℝ (Fin d)} (hc : c ≠ 0)
    (hbound : ∀ x ∈ feasibleCone A ∩ unitBall d,
      ‖c‖⁻¹ * |⟪c, x⟫| ≤ 2 / (3 * Real.sqrt d)) :
    ENNReal.ofReal (102 / 100 : ℝ) * volume (feasibleCone A ∩ unitBall d) ≤
      volume ((stretchMap c '' feasibleCone A) ∩ unitBall d) := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  set s : ℝ := 1 + 4 / (3 * (d : ℝ))
  have hs_pos : 0 < s := by positivity
  set r : ℝ := (Real.sqrt s)⁻¹
  have hr_pos : 0 < r := inv_pos.mpr (Real.sqrt_pos.mpr hs_pos)
  let L : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d) := r • stretchMap c
  have hsub : L '' (feasibleCone A ∩ unitBall d) ⊆
      (stretchMap c '' feasibleCone A) ∩ unitBall d := by
    rintro _ ⟨x, ⟨hxP, hxB⟩, rfl⟩
    refine ⟨⟨r • x, smul_mem_feasibleCone hxP hr_pos.le, ?_⟩, ?_⟩
    · simp [L, map_smul]
    · rw [mem_unitBall_iff]
      have h1 : ‖normalizeVec c‖ = 1 := norm_normalizeVec_of_ne_zero hc
      have hsq : ‖stretchMap c x‖ ^ 2 = ‖x‖ ^ 2 + 3 * ⟪normalizeVec c, x⟫ ^ 2 := by
        rw [stretchMap_apply, norm_add_sq_real, norm_smul, Real.norm_eq_abs, h1, mul_one, sq_abs,
            real_inner_smul_right, real_inner_comm x (normalizeVec c)]
        ring
      have hinner_abs : |⟪normalizeVec c, x⟫| ≤ 2 / (3 * Real.sqrt d) := by
        rw [inner_normalizeVec, abs_mul, abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hc))]
        exact hbound x ⟨hxP, hxB⟩
      have hinner_sq : ⟪normalizeVec c, x⟫ ^ 2 ≤ 4 / (9 * (d : ℝ)) := by
        calc ⟪normalizeVec c, x⟫ ^ 2 = |⟪normalizeVec c, x⟫| ^ 2 := (sq_abs _).symm
          _ ≤ (2 / (3 * Real.sqrt d)) ^ 2 :=
              pow_le_pow_left₀ (abs_nonneg _) hinner_abs 2
          _ = 4 / (9 * (d : ℝ)) := by
              rw [div_pow, mul_pow, Real.sq_sqrt hd_pos.le]
              ring
      have hxsq : ‖x‖ ^ 2 ≤ 1 := by
        have := mem_unitBall_iff.mp hxB
        nlinarith [norm_nonneg x]
      have h3 : 3 * (4 / (9 * (d : ℝ))) = 4 / (3 * (d : ℝ)) := by field_simp; ring
      have hst_sq : ‖stretchMap c x‖ ^ 2 ≤ s := by
        rw [hsq]; dsimp only [s]; linarith
      have hLsq : ‖L x‖ ^ 2 ≤ 1 := by
        simp only [L, LinearMap.smul_apply, norm_smul, Real.norm_eq_abs, abs_of_pos hr_pos,
            mul_pow]
        dsimp only [r]
        rw [inv_pow, Real.sq_sqrt hs_pos.le, inv_mul_eq_div, div_le_one hs_pos]
        exact hst_sq
      nlinarith [norm_nonneg (L x)]
  have hdet : LinearMap.det L = r ^ d * 2 := by
    simp only [L, LinearMap.det_smul, finrank_euclideanSpace_fin, det_stretchMap hc]
  have hfactor : (102 / 100 : ℝ) ≤ r ^ d * 2 := by
    have h1 : s ≤ Real.exp (4 / (3 * (d : ℝ))) := by
      dsimp only [s]
      linarith [Real.add_one_le_exp (4 / (3 * (d : ℝ)))]
    have hpow : Real.sqrt s ^ d ≤ Real.exp (2 / 3 : ℝ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hs_pos.le]
      calc s ^ ((1 / 2 : ℝ) * d)
          ≤ Real.exp (4 / (3 * (d : ℝ))) ^ ((1 / 2 : ℝ) * d) :=
            Real.rpow_le_rpow hs_pos.le h1 (by positivity)
        _ = Real.exp (4 / (3 * (d : ℝ)) * ((1 / 2 : ℝ) * d)) := (Real.exp_mul _ _).symm
        _ = Real.exp (2 / 3 : ℝ) := by
            congr 1; field_simp; ring
    have hinv : Real.exp (-(2 / 3 : ℝ)) ≤ r ^ d := by
      dsimp only [r]
      rw [inv_pow, Real.exp_neg]
      exact inv_anti₀ (pow_pos (Real.sqrt_pos.mpr hs_pos) d) hpow
    calc (102 / 100 : ℝ) ≤ 2 * Real.exp (-(2 / 3 : ℝ)) :=
          one_point_zero_two_le_two_mul_exp_neg_two_thirds
      _ ≤ r ^ d * 2 := by linarith
  calc ENNReal.ofReal (102 / 100 : ℝ) * volume (feasibleCone A ∩ unitBall d)
      ≤ ENNReal.ofReal |LinearMap.det L| * volume (feasibleCone A ∩ unitBall d) := by
        gcongr
        rw [hdet, abs_of_pos (by positivity)]
        exact hfactor
    _ = volume (L '' (feasibleCone A ∩ unitBall d)) :=
        (Measure.addHaar_image_linearMap volume L _).symm
    _ ≤ volume ((stretchMap c '' feasibleCone A) ∩ unitBall d) := measure_mono hsub

/-- Counterexample to the literal unsigned statement of Lemma `lem:increase-volume`
(`main.tex:590-593`): in dimension `d = 2`, taking the single constraint `-e₁` (so
`𝒫 = {x | x₁ ≤ 0}`) and `c = e₁`, we have `‖c‖⁻¹ ⟪c, x⟫ ≤ 0 ≤ 2 / (3 √2)` for all `x ∈ 𝒫 ∩ ℬ`,
yet `F_c(𝒫) = 𝒫` and `0 < vol(𝒫 ∩ ℬ) < ∞`, so `vol(F_c(𝒫) ∩ ℬ) < 1.02 · vol(𝒫 ∩ ℬ)`. -/
theorem increase_volume_counterexample_no_abs :
    ∃ (A : HomogeneousLP 2) (c : EuclideanSpace ℝ (Fin 2)),
      c ≠ 0 ∧
      (∀ x ∈ feasibleCone A ∩ unitBall 2, ‖c‖⁻¹ * ⟪c, x⟫ ≤ 2 / (3 * Real.sqrt 2)) ∧
      0 < volume (feasibleCone A ∩ unitBall 2) ∧
      volume ((stretchMap c '' feasibleCone A) ∩ unitBall 2) <
        ENNReal.ofReal (102 / 100 : ℝ) * volume (feasibleCone A ∩ unitBall 2) := by
  let e0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
  let A : HomogeneousLP 2 := [-e0]
  have he0_norm : ‖e0‖ = 1 := by simp [e0, EuclideanSpace.single, PiLp.norm_single]
  have he0_ne : e0 ≠ 0 := by
    intro h; rw [h, norm_zero] at he0_norm; norm_num at he0_norm
  have hinner_e0 : ∀ x, ⟪normalizeVec e0, x⟫ = ⟪e0, x⟫ := fun x ↦ by
    rw [inner_normalizeVec, he0_norm, inv_one, one_mul]
  have hinner_e0_self : ⟪e0, e0⟫ = 1 := by rw [real_inner_self_eq_norm_sq, he0_norm, one_pow]
  have hP : feasibleCone A = {x : EuclideanSpace ℝ (Fin 2) | ⟪e0, x⟫ ≤ 0} := by
    ext x
    rw [mem_feasibleCone_iff]
    simp only [A, List.mem_singleton, forall_eq, inner_neg_left, Left.nonneg_neg_iff,
      Set.mem_ofPred_eq]
  have hF : stretchMap e0 '' feasibleCone A = feasibleCone A := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      rw [hP] at hx ⊢
      have hx' : ⟪e0, x⟫ ≤ 0 := hx
      change ⟪e0, stretchMap e0 x⟫ ≤ 0
      rw [stretchMap_apply, inner_add_right, real_inner_smul_right, hinner_e0,
          real_inner_comm (normalizeVec e0) e0, hinner_e0, hinner_e0_self]
      linarith
    · intro hy
      refine ⟨rescaleMap e0 y, ?_, stretchMap_rescaleMap he0_ne y⟩
      rw [hP] at hy ⊢
      have hy' : ⟪e0, y⟫ ≤ 0 := hy
      change ⟪e0, rescaleMap e0 y⟫ ≤ 0
      rw [rescaleMap_apply, inner_sub_right, real_inner_smul_right, hinner_e0,
          real_inner_comm (normalizeVec e0) e0, hinner_e0, hinner_e0_self]
      linarith
  have hunit2 : unitBall 2 = Metric.closedBall 0 1 := by
    ext y; rw [mem_unitBall_iff, Metric.mem_closedBall, dist_zero_right]
  have hpos : 0 < volume (feasibleCone A ∩ unitBall 2) := by
    have hM : HasMargin A (1 : ℝ) := hasMargin_iff.mpr ⟨-e0,
      by rw [mem_unitBall_iff, norm_neg, he0_norm],
      fun a ha ↦ by
        simp only [A, List.mem_singleton] at ha
        subst ha
        rw [inner_normalizeVec, norm_neg, he0_norm, inv_one, one_mul, inner_neg_left,
            inner_neg_right, neg_neg, hinner_e0_self]⟩
    have hlb := initial_volume_lower_bound (d := 2) (A := A) (ρ₀ := 1) zero_lt_one hM
    have hball_pos : (0 : ℝ≥0∞) < volume (unitBall 2) := by
      rw [hunit2, Measure.addHaar_closedBall_eq_addHaar_ball]
      exact Metric.measure_ball_pos volume 0 zero_lt_one
    have hc_pos : (0 : ℝ≥0∞) < ENNReal.ofReal ((1 / (1 + 1 : ℝ)) ^ 2) :=
      ENNReal.ofReal_pos.mpr (by positivity)
    exact lt_of_lt_of_le (ENNReal.mul_pos hc_pos.ne' hball_pos.ne') hlb
  have hfin : volume (feasibleCone A ∩ unitBall 2) ≠ ⊤ := by
    refine ne_top_of_le_ne_top ?_ (measure_mono Set.inter_subset_right)
    rw [hunit2]
    exact measure_closedBall_lt_top.ne
  refine ⟨A, e0, he0_ne, ?_, hpos, ?_⟩
  · intro x hx
    rw [hP] at hx
    have hx0 : ⟪e0, x⟫ ≤ 0 := hx.1
    rw [he0_norm, inv_one, one_mul]
    exact hx0.trans (by positivity)
  · rw [hF]
    conv_lhs => rw [← mul_one (volume (feasibleCone A ∩ unitBall 2))]
    rw [mul_comm (ENNReal.ofReal (102 / 100 : ℝ))]
    refine ENNReal.mul_lt_mul_right hpos.ne' hfin ?_
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by norm_num)

/-! ### Lemma `lem:rothvoss-6` (Hoberg–Rothvoss Lemma 6) -/

/-- Radial-angular factorization for `stdGaussian`: if `φ` is positively homogeneous of degree 0,
then `∫ φ(x) ψ(‖x‖) dγ = (∫ φ(x) dγ) * (∫ ψ(‖x‖) dγ)`. -/
theorem integral_mul_stdGaussian_of_homog {d : ℕ} (hd : 0 < d)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} {ψ : ℝ → ℝ}
    (hφ_homog : ∀ (x : EuclideanSpace ℝ (Fin d)) (r : ℝ), 0 < r → φ (r • x) = φ x)
    (h1 : Integrable (fun x ↦ φ x * ψ ‖x‖) (stdGaussian (EuclideanSpace ℝ (Fin d))))
    (h2 : Integrable φ (stdGaussian (EuclideanSpace ℝ (Fin d))))
    (h3 : Integrable (fun x ↦ ψ ‖x‖) (stdGaussian (EuclideanSpace ℝ (Fin d)))) :
    ∫ x, φ x * ψ ‖x‖ ∂stdGaussian (EuclideanSpace ℝ (Fin d)) =
      (∫ x, φ x ∂stdGaussian (EuclideanSpace ℝ (Fin d))) *
      (∫ x, ψ ‖x‖ ∂stdGaussian (EuclideanSpace ℝ (Fin d))) := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) :=
    ⟨⟨0, EuclideanSpace.single ⟨0, hd⟩ 1, by
      intro h; have := congr_fun (congr_arg WithLp.ofLp h) ⟨0, hd⟩; simp at this⟩⟩
  let dens : ℝ → ℝ := fun r ↦ (2 * Real.pi) ^ (-(d : ℝ) / 2) * Real.exp (-(r ^ 2) / 2)
  have hdens_nonneg : ∀ r : ℝ, 0 ≤ dens r := fun r ↦
    mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.exp_pos _).le
  have hstd : stdGaussian (EuclideanSpace ℝ (Fin d)) =
      volume.withDensity (fun x ↦ ENNReal.ofReal (dens ‖x‖)) := by
    simpa [dens, Fintype.card_fin] using stdGaussian_eq_withDensity (ι := Fin d)
  have hfactor : ∀ (f : EuclideanSpace ℝ (Fin d) → ℝ) (g : ℝ → ℝ),
      (∀ x (r : ℝ), 0 < r → f (r • x) = f x) →
      Integrable (fun x ↦ f x * g ‖x‖) (stdGaussian (EuclideanSpace ℝ (Fin d))) →
      ∫ x, f x * g ‖x‖ ∂stdGaussian (EuclideanSpace ℝ (Fin d)) =
        (∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1, f u ∂volume.toSphere) *
        (∫ r in Set.Ioi (0 : ℝ), r ^ (d - 1) * (dens r * g r)) := by
    intro f g hf_homog hfg
    rw [hstd] at hfg ⊢
    have hint_vol : Integrable (fun x ↦ dens ‖x‖ * (f x * g ‖x‖)) volume := by
      have hmeas : Measurable fun x : EuclideanSpace ℝ (Fin d) ↦ ENNReal.ofReal (dens ‖x‖) := by
        dsimp only [dens]; fun_prop
      have hlt : ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin d))),
          ENNReal.ofReal (dens ‖x‖) < ⊤ :=
        ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top
      have hiff := (integrable_withDensity_iff hmeas hlt).mp hfg
      refine hiff.congr (ae_of_all _ fun x ↦ ?_)
      dsimp only
      rw [ENNReal.toReal_ofReal (hdens_nonneg _), mul_comm]
    have hint_eq : ∫ x, f x * g ‖x‖ ∂volume.withDensity (fun x ↦ ENNReal.ofReal (dens ‖x‖)) =
        ∫ x, dens ‖x‖ * (f x * g ‖x‖) ∂volume := by
      rw [integral_withDensity_eq_integral_toReal_smul (by dsimp only [dens]; fun_prop)
          (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      dsimp only
      rw [ENNReal.toReal_ofReal (hdens_nonneg _), smul_eq_mul]
    rw [hint_eq, TauCeti.integral_eq_integral_toSphere_integral_Ioi _ hint_vol,
        finrank_euclideanSpace_fin]
    have hinner : ∀ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
        (∫ r in Set.Ioi (0 : ℝ),
          r ^ (d - 1) • (dens ‖r • (u : EuclideanSpace ℝ (Fin d))‖ *
            (f (r • (u : EuclideanSpace ℝ (Fin d))) *
              g ‖r • (u : EuclideanSpace ℝ (Fin d))‖))) =
        f u * ∫ r in Set.Ioi (0 : ℝ), r ^ (d - 1) * (dens r * g r) := by
      intro u
      have hu1 : ‖(u : EuclideanSpace ℝ (Fin d))‖ = 1 := mem_sphere_zero_iff_norm.mp u.2
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
      have hnorm : ‖r • (u : EuclideanSpace ℝ (Fin d))‖ = r := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr, hu1, mul_one]
      rw [hnorm, hf_homog u r hr, smul_eq_mul]
      ring
    simp_rw [hinner]
    exact integral_mul_const _ _
  have h1' := hfactor φ ψ hφ_homog h1
  have h2' := hfactor φ (fun _ ↦ 1) hφ_homog (by simpa using h2)
  have h3' := hfactor (fun _ ↦ 1) ψ (fun _ _ _ ↦ rfl) (by simpa using h3)
  have h0' := hfactor (fun _ ↦ 1) (fun _ ↦ 1) (fun _ _ _ ↦ rfl) (by simp)
  have hprob :
      ∫ _ : EuclideanSpace ℝ (Fin d), (1 : ℝ) ∂stdGaussian (EuclideanSpace ℝ (Fin d)) = 1 := by
    simp
  simp only [mul_one, one_mul] at h2' h3' h0'
  rw [hprob] at h0'
  rw [h1', h2', h3']
  calc (∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1, φ u ∂volume.toSphere) *
          (∫ r in Set.Ioi (0 : ℝ), r ^ (d - 1) * (dens r * ψ r))
      = (∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1, φ u ∂volume.toSphere) *
          (∫ r in Set.Ioi (0 : ℝ), r ^ (d - 1) * (dens r * ψ r)) * 1 := (mul_one _).symm
    _ = (∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1, φ u ∂volume.toSphere) *
          (∫ r in Set.Ioi (0 : ℝ), r ^ (d - 1) * (dens r * ψ r)) *
          ((∫ _ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1, (1 : ℝ) ∂volume.toSphere) *
            (∫ r in Set.Ioi (0 : ℝ), r ^ (d - 1) * dens r)) := by rw [← h0']
    _ = ((∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1, φ u ∂volume.toSphere) *
          (∫ r in Set.Ioi (0 : ℝ), r ^ (d - 1) * dens r)) *
        ((∫ _ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1, (1 : ℝ) ∂volume.toSphere) *
          (∫ r in Set.Ioi (0 : ℝ), r ^ (d - 1) * (dens r * ψ r))) := by ring

/-- First half-moment of a standard 1D Gaussian: `∫ max 0 z d(N(0,1)) = 1 / √(2 π)`. -/
private theorem integral_max_zero_gaussianReal_zero_one :
    ∫ z : ℝ, max 0 z ∂gaussianReal 0 1 = (Real.sqrt (2 * Real.pi))⁻¹ := by
  rw [gaussianReal_of_var_ne_zero 0 one_ne_zero,
      integral_withDensity_eq_integral_toReal_smul (measurable_gaussianPDF 0 1)
        (ae_of_all _ fun x ↦ by rw [gaussianPDF]; exact ENNReal.ofReal_lt_top)]
  have heq : (fun z : ℝ ↦ (gaussianPDF 0 1 z).toReal • max 0 z) =
      Set.indicator (Set.Ioi (0 : ℝ)) (fun z : ℝ ↦ (Real.sqrt (2 * Real.pi))⁻¹ *
        (z * Real.exp (-(z ^ 2 / 2)))) := by
    ext z
    by_cases hz : 0 < z
    · rw [Set.indicator_of_mem (Set.mem_Ioi.mpr hz), smul_eq_mul, max_eq_right hz.le,
          gaussianPDF, ENNReal.toReal_ofReal (gaussianPDFReal_nonneg 0 1 z),
          gaussianPDFReal_zero_one]
      ring
    · push Not at hz
      simp only [Set.indicator_of_notMem (Set.mem_Ioi.not.mpr (not_lt.mpr hz)),
        smul_eq_mul, max_eq_left hz, mul_zero]
  rw [heq, integral_indicator measurableSet_Ioi, integral_const_mul]
  have hIoi : ∫ z in Set.Ioi (0 : ℝ), z * Real.exp (-(z ^ 2 / 2)) = 1 := by
    have hderiv : ∀ x ∈ Set.Ici (0 : ℝ),
        HasDerivAt (fun t : ℝ ↦ -Real.exp (-(t ^ 2 / 2))) (x * Real.exp (-(x ^ 2 / 2))) x := by
      intro x _
      have h1 : HasDerivAt (fun t : ℝ ↦ -(t ^ 2 / 2)) (-x) x := by
        have := ((hasDerivAt_pow 2 x).div_const 2).neg
        convert this using 1; ring
      have h2 := (h1.exp).neg
      convert h2 using 1; ring
    have htend : Filter.Tendsto (fun t : ℝ ↦ -Real.exp (-(t ^ 2 / 2))) Filter.atTop (nhds 0) := by
      have hsq : Filter.Tendsto (fun t : ℝ ↦ -(t ^ 2 / 2)) Filter.atTop Filter.atBot := by
        have h1 : Filter.Tendsto (fun t : ℝ ↦ t ^ 2 / 2) Filter.atTop Filter.atTop :=
          (Filter.tendsto_pow_atTop (by norm_num : 2 ≠ 0)).atTop_div_const two_pos
        exact Filter.tendsto_neg_atTop_atBot.comp h1
      simpa using (Real.tendsto_exp_atBot.comp hsq).neg
    have hint : IntegrableOn (fun z : ℝ ↦ z * Real.exp (-(z ^ 2 / 2))) (Set.Ioi 0) := by
      have hbd : ∀ z : ℝ, 0 ≤ z → ‖z * Real.exp (-(z ^ 2 / 2))‖ ≤ Real.exp (-(z / 2) + 1 / 2) := by
        intro z hz
        rw [Real.norm_of_nonneg (mul_nonneg hz (Real.exp_pos _).le)]
        have hle : z ≤ Real.exp (z ^ 2 / 2 - z / 2 + 1 / 2) := by
          have hq : z ≤ (z ^ 2 / 2 - z / 2 + 1 / 2) + 1 := by
            nlinarith [sq_nonneg (z - 3 / 2)]
          linarith [Real.add_one_le_exp (z ^ 2 / 2 - z / 2 + 1 / 2)]
        calc z * Real.exp (-(z ^ 2 / 2))
            ≤ Real.exp (z ^ 2 / 2 - z / 2 + 1 / 2) * Real.exp (-(z ^ 2 / 2)) :=
              mul_le_mul_of_nonneg_right hle (Real.exp_pos _).le
          _ = Real.exp (-(z / 2) + 1 / 2) := by rw [← Real.exp_add]; congr 1; ring
      have hint_exp : IntegrableOn (fun z : ℝ ↦ Real.exp (-(z / 2) + 1 / 2)) (Set.Ioi 0) := by
        have hconst : (fun z : ℝ ↦ Real.exp (-(z / 2) + 1 / 2)) =
            fun z ↦ Real.exp (1 / 2) * Real.exp (-(1 / 2 : ℝ) * z) := by
          ext z; rw [← Real.exp_add]; congr 1; ring
        rw [hconst]
        exact (integrableOn_exp_mul_Ioi (by norm_num : -(1 / 2 : ℝ) < 0) 0).const_mul _
      exact hint_exp.mono' (by fun_prop) (ae_restrict_of_forall_mem measurableSet_Ioi fun z hz ↦
        hbd z (le_of_lt hz))
    have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint htend
    simpa using hftc
  rw [hIoi, mul_one]

/-- Second half-moment of a standard 1D Gaussian: `∫ (max 0 z)^2 d(N(0,1)) = 1 / 2`. -/
private theorem integral_max_zero_sq_gaussianReal_zero_one :
    ∫ z : ℝ, (max 0 z) ^ 2 ∂gaussianReal 0 1 = 1 / 2 := by
  have hvar : ∫ z : ℝ, z ^ 2 ∂gaussianReal 0 1 = 1 := by
    have hv := variance_id_gaussianReal (μ := 0) (v := 1)
    rw [variance_eq_integral measurable_id.aemeasurable] at hv
    simpa using hv
  have hsym : ∫ z : ℝ, (max 0 (-z)) ^ 2 ∂gaussianReal 0 1 =
      ∫ z : ℝ, (max 0 z) ^ 2 ∂gaussianReal 0 1 := by
    have hneg : (gaussianReal (0 : ℝ) 1).map (fun z : ℝ ↦ -z) = gaussianReal 0 1 := by
      have h := gaussianReal_map_neg (μ := (0 : ℝ)) (v := (1 : ℝ≥0))
      simpa using h
    conv_rhs => rw [← hneg]
    rw [integral_map measurable_neg.aemeasurable (by fun_prop)]
  have hsum : ∀ z : ℝ, (max 0 z) ^ 2 + (max 0 (-z)) ^ 2 = z ^ 2 := by
    intro z
    rcases le_total 0 z with hz | hz
    · rw [max_eq_right hz, max_eq_left (by linarith)]; ring
    · rw [max_eq_left hz, max_eq_right (by linarith)]; ring
  have hint : Integrable (fun z : ℝ ↦ (max 0 z) ^ 2) (gaussianReal 0 1) := by
    have hz2 : Integrable (fun z : ℝ ↦ z ^ 2) (gaussianReal 0 1) := by
      have hm := memLp_id_gaussianReal (μ := 0) (v := 1) 2
      simpa using hm.integrable_sq
    refine hz2.mono' (by fun_prop) (ae_of_all _ fun z ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have := hsum z
    nlinarith [sq_nonneg (max 0 (-z))]
  have hint_neg : Integrable (fun z : ℝ ↦ (max 0 (-z)) ^ 2) (gaussianReal 0 1) := by
    have hneg : (gaussianReal (0 : ℝ) 1).map (fun z : ℝ ↦ -z) = gaussianReal 0 1 := by
      have h := gaussianReal_map_neg (μ := (0 : ℝ)) (v := (1 : ℝ≥0))
      simpa using h
    have := (integrable_map_measure (by fun_prop) measurable_neg.aemeasurable).mp (hneg.symm ▸ hint)
    exact this
  have hadd : (∫ z : ℝ, (max 0 z) ^ 2 ∂gaussianReal 0 1) +
      (∫ z : ℝ, (max 0 (-z)) ^ 2 ∂gaussianReal 0 1) = 1 := by
    rw [← integral_add hint hint_neg]
    simpa [hsum] using hvar
  linarith

/-- Second moment of Euclidean norm under `stdGaussian`: `∫ ‖g‖² dγ = d`. -/
theorem integral_norm_sq_stdGaussian (d : ℕ) :
    ∫ g : EuclideanSpace ℝ (Fin d), ‖g‖ ^ 2 ∂stdGaussian (EuclideanSpace ℝ (Fin d)) = d := by
  have hstd : stdGaussian (EuclideanSpace ℝ (Fin d)) =
      (Measure.pi fun _ : Fin d ↦ gaussianReal 0 1).map (WithLp.toLp 2) :=
    (map_pi_eq_stdGaussian (ι := Fin d)).symm
  have hnormsq_meas : AEStronglyMeasurable (fun g : EuclideanSpace ℝ (Fin d) ↦ ‖g‖ ^ 2)
      ((Measure.pi fun _ : Fin d ↦ gaussianReal 0 1).map (WithLp.toLp 2)) :=
    (continuous_norm.pow 2).aestronglyMeasurable
  rw [hstd, integral_map (PiLp.continuous_toLp 2 _).measurable.aemeasurable hnormsq_meas]
  have hsq : ∀ y : Fin d → ℝ, ‖WithLp.toLp 2 y‖ ^ 2 = ∑ i : Fin d, y i ^ 2 := by
    intro y
    rw [EuclideanSpace.norm_sq_eq]
    simp [Real.norm_eq_abs, sq_abs]
  simp_rw [hsq]
  have hint_coord : ∀ i : Fin d,
      Integrable (fun y : Fin d → ℝ ↦ y i ^ 2) (Measure.pi fun _ : Fin d ↦ gaussianReal 0 1) := by
    intro i
    have hmp := measurePreserving_eval (fun _ : Fin d ↦ gaussianReal 0 1) i
    have hz2 : Integrable (fun z : ℝ ↦ z ^ 2)
        ((Measure.pi fun _ : Fin d ↦ gaussianReal 0 1).map (Function.eval i)) := by
      rw [hmp.map_eq]
      have hm := (memLp_id_gaussianReal (μ := 0) (v := 1) 2).integrable_sq
      simpa using hm
    exact (integrable_map_measure (continuous_id.pow 2).aestronglyMeasurable
      hmp.measurable.aemeasurable).mp hz2
  rw [integral_finsetSum _ fun i _ ↦ hint_coord i]
  have heval : ∀ i : Fin d,
      ∫ y : Fin d → ℝ, y i ^ 2 ∂Measure.pi (fun _ : Fin d ↦ gaussianReal 0 1) = 1 := by
    intro i
    have hmp := measurePreserving_eval (fun _ : Fin d ↦ gaussianReal 0 1) i
    have hsq_m : AEStronglyMeasurable (fun z : ℝ ↦ z ^ 2)
        ((Measure.pi fun _ : Fin d ↦ gaussianReal 0 1).map (Function.eval i)) :=
      (continuous_id.pow 2).aestronglyMeasurable
    have hint_eq : ∫ y : Fin d → ℝ, y i ^ 2 ∂Measure.pi (fun _ : Fin d ↦ gaussianReal 0 1) =
        ∫ z : ℝ, z ^ 2 ∂gaussianReal 0 1 := by
      conv_rhs => rw [← hmp.map_eq]
      rw [integral_map hmp.measurable.aemeasurable hsq_m]
    rw [hint_eq]
    have hv := variance_id_gaussianReal (μ := 0) (v := 1)
    rw [variance_eq_integral measurable_id.aemeasurable] at hv
    simpa using hv
  simp [heval]

/-- Paley–Zygmund inequality for a measurable nonnegative `L²` random variable `W`:
for `0 ≤ θ ≤ 1`, `(1 - θ)² (E[W])² ≤ E[W²] · P(W ≥ θ E[W])`. -/
theorem paley_zygmund {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {W : Ω → ℝ} (hW_meas : Measurable W) (hW_nn : ∀ ω, 0 ≤ W ω) (hW_int : Integrable W P)
    (hW2_int : Integrable (fun ω ↦ W ω ^ 2) P) {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    (1 - θ) ^ 2 * (∫ ω, W ω ∂P) ^ 2 ≤
      (∫ ω, W ω ^ 2 ∂P) * P.real {ω | θ * (∫ ω', W ω' ∂P) ≤ W ω} := by
  set μ := ∫ ω, W ω ∂P
  have hμ_nn : 0 ≤ μ := integral_nonneg hW_nn
  set E : Set Ω := {ω | θ * μ ≤ W ω}
  have hE : MeasurableSet E := measurableSet_le measurable_const hW_meas
  have hint_ind : Integrable (E.indicator W) P := hW_int.indicator hE
  have hsplit : (1 - θ) * μ ≤ ∫ ω, E.indicator W ω ∂P := by
    have hle : ∀ ω, W ω ≤ θ * μ + E.indicator W ω := by
      intro ω
      by_cases hω : ω ∈ E
      · rw [Set.indicator_of_mem hω]; linarith [mul_nonneg hθ0 hμ_nn]
      · rw [Set.indicator_of_notMem hω, add_zero]
        have : W ω < θ * μ := not_le.mp hω
        linarith
    have h1 : μ ≤ ∫ ω, (θ * μ + E.indicator W ω) ∂P :=
      integral_mono hW_int ((integrable_const _).add hint_ind) hle
    rw [integral_add (integrable_const _) hint_ind, integral_const, probReal_univ, one_smul] at h1
    linarith
  -- Direct quadratic discriminant proof of Cauchy–Schwarz: for all t : ℝ, E[(W - t 1_E)²] ≥ 0
  have hcs : (∫ ω, E.indicator W ω ∂P) ^ 2 ≤ (∫ ω, W ω ^ 2 ∂P) * P.real E := by
    set A : ℝ := ∫ ω, W ω ^ 2 ∂P
    set B : ℝ := ∫ ω, E.indicator W ω ∂P
    set C : ℝ := P.real E
    have hI_int : Integrable (E.indicator (1 : Ω → ℝ)) P :=
      (integrable_const (1 : ℝ)).indicator hE
    have hI_val : ∫ ω, E.indicator (1 : Ω → ℝ) ω ∂P = C := by
      rw [integral_indicator_one hE]
    have hquad : ∀ t : ℝ, 0 ≤ A - 2 * t * B + t ^ 2 * C := by
      intro t
      have hnn : ∀ ω, 0 ≤ (W ω - t * E.indicator (1 : Ω → ℝ) ω) ^ 2 :=
        fun ω ↦ sq_nonneg _
      have hexp : ∀ ω, (W ω - t * E.indicator (1 : Ω → ℝ) ω) ^ 2 =
          W ω ^ 2 - (2 * t) * E.indicator W ω + t ^ 2 * E.indicator (1 : Ω → ℝ) ω := by
        intro ω
        by_cases hω : ω ∈ E <;> simp [Set.indicator, hω]; ring
      have h0 : 0 ≤ ∫ ω, (W ω ^ 2 - (2 * t) * E.indicator W ω +
          t ^ 2 * E.indicator (1 : Ω → ℝ) ω) ∂P := by
        refine integral_nonneg fun ω ↦ ?_
        rw [← hexp ω]; exact hnn ω
      have hint1 : Integrable (fun ω ↦ (2 * t) * E.indicator W ω) P := hint_ind.const_mul _
      have hint2 : Integrable (fun ω ↦ t ^ 2 * E.indicator (1 : Ω → ℝ) ω) P :=
        hI_int.const_mul _
      have hint_sub : Integrable (fun ω ↦ W ω ^ 2 - (2 * t) * E.indicator W ω) P :=
        hW2_int.sub hint1
      rw [integral_add hint_sub hint2, integral_sub hW2_int hint1,
          integral_const_mul, integral_const_mul, hI_val] at h0
      exact h0
    rcases eq_or_lt_of_le (show 0 ≤ C from measureReal_nonneg) with hC0 | hCpos
    · have hB0 : B = 0 := by
        by_contra hBne
        have := hquad ((A + 1) / (2 * B))
        rw [← hC0, mul_zero, add_zero] at this
        have hcalc : 2 * ((A + 1) / (2 * B)) * B = A + 1 := by field_simp
        linarith
      rw [hB0, ← hC0]; norm_num
    · have := hquad (B / C)
      have hcalc : A - 2 * (B / C) * B + (B / C) ^ 2 * C = A - B ^ 2 / C := by
        field_simp; ring
      rw [hcalc] at this
      have hdiv : B ^ 2 / C ≤ A := by linarith
      exact (div_le_iff₀ hCpos).mp hdiv
  have h1 : 0 ≤ (1 - θ) * μ := mul_nonneg (sub_nonneg.mpr hθ1) hμ_nn
  calc (1 - θ) ^ 2 * μ ^ 2 = ((1 - θ) * μ) ^ 2 := by ring
    _ ≤ (∫ ω, E.indicator W ω ∂P) ^ 2 := pow_le_pow_left₀ h1 hsplit 2
    _ ≤ (∫ ω, W ω ^ 2 ∂P) * P.real E := hcs

/-- The random halfspace convex combination `v(g) = ∑_{⟪aᵢ, g⟫ ≥ 0} λᵢ aᵢ` from Hoberg–Rothvoss
Lemma 6 (`lem:rothvoss-6`, `main.tex:757-762`). -/
@[expose] noncomputable def halfspaceCombination {d n : ℕ}
    (a : Fin n → EuclideanSpace ℝ (Fin d))
    (lam : Fin n → ℝ) (g : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) := by
  classical
  exact ∑ i : Fin n, if 0 ≤ ⟪a i, g⟫ then lam i • a i else 0

/-- **Lemma `lem:rothvoss-6`** (Hoberg–Rothvoss 2017, Lemma 6, `main.tex:757-762`):
for `d ≥ 1`, weights `lam i ≥ 0` summing to `1`, and unit vectors `‖a i‖ = 1`, with probability
at least `5 · 10⁻³` under `g ~ N(0, I_d)`,
`‖∑_{⟪aᵢ, g⟫ ≥ 0} λᵢ aᵢ‖ ≥ 1 / (4 √(π d))`. -/
theorem hoberg_rothvoss_lemma6 {d n : ℕ} (hd : 0 < d)
    (a : Fin n → EuclideanSpace ℝ (Fin d)) (lam : Fin n → ℝ)
    (hlam_nn : ∀ i, 0 ≤ lam i) (hlam_sum : ∑ i : Fin n, lam i = 1)
    (ha_unit : ∀ i, ‖a i‖ = 1) :
    (5 / 1000 : ℝ) ≤ (stdGaussian (EuclideanSpace ℝ (Fin d))).real
      {g | (4 * Real.sqrt (Real.pi * d))⁻¹ ≤ ‖halfspaceCombination a lam g‖} := by
  classical
  set γ : Measure (EuclideanSpace ℝ (Fin d)) := stdGaussian (EuclideanSpace ℝ (Fin d))
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  let v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := halfspaceCombination a lam
  have hv_meas : Measurable v := by
    refine Finset.measurable_sum Finset.univ fun i _ ↦ ?_
    have hset : MeasurableSet {g : EuclideanSpace ℝ (Fin d) | 0 ≤ ⟪a i, g⟫} :=
      measurableSet_le measurable_const (continuous_const.inner continuous_id).measurable
    exact Measurable.ite hset measurable_const measurable_const
  have hv_norm_le : ∀ g, ‖v g‖ ≤ 1 := by
    intro g
    calc ‖v g‖ ≤ ∑ i : Fin n, ‖if 0 ≤ ⟪a i, g⟫ then lam i • a i else 0‖ := norm_sum_le _ _
      _ ≤ ∑ i : Fin n, lam i := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          split_ifs
          · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hlam_nn i), ha_unit i, mul_one]
          · simp [hlam_nn i]
      _ = 1 := hlam_sum
  have hv_homog : ∀ g (r : ℝ), 0 < r → v (r • g) = v g := by
    intro g r hr
    simp only [v, halfspaceCombination]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hiff : 0 ≤ ⟪a i, r • g⟫ ↔ 0 ≤ ⟪a i, g⟫ := by
      rw [real_inner_smul_right]
      exact mul_nonneg_iff_of_pos_left hr
    simp [hiff]
  have hinner_v : ∀ g, ⟪v g, g⟫ = ∑ i : Fin n, lam i * max 0 ⟪a i, g⟫ := by
    intro g
    simp only [v, halfspaceCombination, sum_inner]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases h : 0 ≤ ⟪a i, g⟫
    · simp [h, real_inner_smul_left]
    · push Not at h
      simp [not_le.mpr h, max_eq_left h.le]
  let W : EuclideanSpace ℝ (Fin d) → ℝ := fun g ↦ ‖g‖⁻¹ * ⟪v g, g⟫
  have hW_meas : Measurable W :=
    (continuous_norm.measurable.inv).mul
      ((continuous_fst.inner continuous_snd).measurable.comp (hv_meas.prodMk measurable_id))
  have hW_nn : ∀ g, 0 ≤ W g := by
    intro g
    simp only [W, hinner_v]
    refine mul_nonneg (inv_nonneg.mpr (norm_nonneg g)) ?_
    exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (hlam_nn i) (le_max_left _ _)
  have hW_le_norm : ∀ g, W g ≤ ‖v g‖ := by
    intro g
    by_cases hg : g = 0
    · simp [W, hg]
    · have hpos : 0 < ‖g‖ := norm_pos_iff.mpr hg
      calc W g = ‖g‖⁻¹ * ⟪v g, g⟫ := rfl
        _ ≤ ‖g‖⁻¹ * (‖v g‖ * ‖g‖) :=
            mul_le_mul_of_nonneg_left (real_inner_le_norm _ _) (inv_nonneg.mpr hpos.le)
        _ = ‖v g‖ := by field_simp
  have hW_le_one : ∀ g, W g ≤ 1 := fun g ↦ (hW_le_norm g).trans (hv_norm_le g)
  have hW_homog : ∀ g (r : ℝ), 0 < r → W (r • g) = W g := by
    intro g r hr
    simp only [W, hv_homog g r hr, norm_smul, Real.norm_eq_abs, abs_of_pos hr,
      mul_inv, real_inner_smul_right]
    have hrne : r ≠ 0 := hr.ne'
    field_simp
  have hW_mul_norm : ∀ g, W g * ‖g‖ = ⟪v g, g⟫ := by
    intro g
    by_cases hg : g = 0
    · simp [W, hg]
    · simp only [W]
      have hne : ‖g‖ ≠ 0 := norm_ne_zero_iff.mpr hg
      field_simp
  -- Integrability of `‖g‖`, `‖g‖²`, `W`, `W²`, `W * ‖g‖`, `W² * ‖g‖²`
  have hint_norm_sq : Integrable (fun g : EuclideanSpace ℝ (Fin d) ↦ ‖g‖ ^ 2) γ := by
    have hstd : γ = (Measure.pi fun _ : Fin d ↦ gaussianReal 0 1).map (WithLp.toLp 2) :=
      (map_pi_eq_stdGaussian (ι := Fin d)).symm
    have hmeas_sq : AEStronglyMeasurable (fun g : EuclideanSpace ℝ (Fin d) ↦ ‖g‖ ^ 2)
        ((Measure.pi fun _ : Fin d ↦ gaussianReal 0 1).map (WithLp.toLp 2)) :=
      (continuous_norm.pow 2).aestronglyMeasurable
    rw [hstd, integrable_map_measure hmeas_sq (PiLp.continuous_toLp 2 _).measurable.aemeasurable]
    change Integrable (fun y : Fin d → ℝ ↦ ‖WithLp.toLp 2 y‖ ^ 2) _
    have hsq : (fun y : Fin d → ℝ ↦ ‖WithLp.toLp 2 y‖ ^ 2) = fun y ↦ ∑ i : Fin d, y i ^ 2 := by
      ext y; rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs, sq_abs]
    rw [hsq]
    refine integrable_finsetSum _ fun i _ ↦ ?_
    have hmp := measurePreserving_eval (fun _ : Fin d ↦ gaussianReal 0 1) i
    have hz2 : Integrable (fun z : ℝ ↦ z ^ 2)
        ((Measure.pi fun _ : Fin d ↦ gaussianReal 0 1).map (Function.eval i)) := by
      rw [hmp.map_eq]
      have hm := (memLp_id_gaussianReal (μ := 0) (v := 1) 2).integrable_sq
      simpa using hm
    exact (integrable_map_measure (continuous_id.pow 2).aestronglyMeasurable
      hmp.measurable.aemeasurable).mp hz2
  have hint_norm : Integrable (fun g : EuclideanSpace ℝ (Fin d) ↦ ‖g‖) γ := by
    refine ((integrable_const (1 : ℝ)).add hint_norm_sq).mono' continuous_norm.aestronglyMeasurable
      (ae_of_all _ fun g ↦ ?_)
    rw [Real.norm_of_nonneg (norm_nonneg g)]
    dsimp only [Pi.add_apply]
    nlinarith [sq_nonneg (‖g‖ - 1)]
  have hint_W : Integrable W γ :=
    (integrable_const (1 : ℝ)).mono' hW_meas.aestronglyMeasurable
      (ae_of_all _ fun g ↦ by rw [Real.norm_of_nonneg (hW_nn g)]; exact hW_le_one g)
  have hint_W2 : Integrable (fun g ↦ W g ^ 2) γ :=
    (integrable_const (1 : ℝ)).mono' (hW_meas.pow_const 2).aestronglyMeasurable
      (ae_of_all _ fun g ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        nlinarith [hW_nn g, hW_le_one g])
  have hint_W_norm : Integrable (fun g ↦ W g * ‖g‖) γ :=
    hint_norm.mono' (hW_meas.mul continuous_norm.measurable).aestronglyMeasurable
      (ae_of_all _ fun g ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (hW_nn g) (norm_nonneg g))]
        exact mul_le_of_le_one_left (norm_nonneg g) (hW_le_one g))
  have hint_W2_norm2 : Integrable (fun g ↦ W g ^ 2 * ‖g‖ ^ 2) γ :=
    hint_norm_sq.mono'
      ((hW_meas.pow_const 2).mul (continuous_norm.pow 2).measurable).aestronglyMeasurable
      (ae_of_all _ fun g ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
        have h1 : W g ^ 2 ≤ 1 := by nlinarith [hW_nn g, hW_le_one g]
        exact mul_le_of_le_one_left (sq_nonneg _) h1)
  -- Compute law of `⟪a i, g⟫` under `stdGaussian`
  have hlaw_ai : ∀ i : Fin n,
      γ.map (fun g : EuclideanSpace ℝ (Fin d) ↦ ⟪a i, g⟫) = gaussianReal 0 1 := by
    intro i
    have hm_ai : Measurable (fun g : EuclideanSpace ℝ (Fin d) ↦ ⟪a i, g⟫) :=
      (continuous_const.inner continuous_id).measurable
    have : IsProbabilityMeasure (γ.map (fun g : EuclideanSpace ℝ (Fin d) ↦ ⟪a i, g⟫)) :=
      (Measure.isProbabilityMeasure_map_iff hm_ai.aemeasurable).mpr inferInstance
    refine Measure.ext_of_charFun ?_
    ext t
    have hcexp : AEStronglyMeasurable (fun x : ℝ ↦ Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I))
        (γ.map (fun g : EuclideanSpace ℝ (Fin d) ↦ ⟪a i, g⟫)) := by fun_prop
    rw [charFun_apply_real, charFun_gaussianReal, integral_map hm_ai.aemeasurable hcexp]
    have hcf := charFun_stdGaussian (E := EuclideanSpace ℝ (Fin d)) (t • a i)
    rw [charFun_apply] at hcf
    have hEq : (fun g : EuclideanSpace ℝ (Fin d) ↦
        Complex.exp ((t : ℂ) * (⟪a i, g⟫ : ℂ) * Complex.I)) =
        (fun g ↦ Complex.exp (⟪g, t • a i⟫ * Complex.I)) := by
      ext g; congr 1
      rw [real_inner_comm, real_inner_smul_right]; push_cast; ring
    rw [hEq]
    convert hcf using 2
    · have hnorm : ‖t • a i‖ ^ 2 = t ^ 2 := by
        rw [norm_smul, Real.norm_eq_abs, ha_unit i, mul_one, sq_abs]
      conv_rhs => rw [← Complex.ofReal_pow, hnorm]
      push_cast; ring
  -- Step 1: E[W * ‖g‖] = 1 / √(2 π)
  have hE1 : ∫ g, W g * ‖g‖ ∂γ = (Real.sqrt (2 * Real.pi))⁻¹ := by
    simp_rw [hW_mul_norm, hinner_v]
    have hint_i : ∀ i : Fin n, Integrable (fun g ↦ lam i * max 0 ⟪a i, g⟫) γ := by
      intro i
      refine Integrable.const_mul ?_ _
      refine hint_norm.mono' (by fun_prop) (ae_of_all _ fun g ↦ ?_)
      rw [Real.norm_of_nonneg (le_max_left _ _)]
      refine max_le (norm_nonneg g) ?_
      calc ⟪a i, g⟫ ≤ ‖a i‖ * ‖g‖ := real_inner_le_norm _ _
        _ = ‖g‖ := by rw [ha_unit i, one_mul]
    rw [integral_finsetSum _ fun i _ ↦ hint_i i]
    have hterm : ∀ i : Fin n, ∫ g, lam i * max 0 ⟪a i, g⟫ ∂γ =
        lam i * (Real.sqrt (2 * Real.pi))⁻¹ := by
      intro i
      rw [integral_const_mul]
      congr 1
      have hm_ai : Measurable (fun g : EuclideanSpace ℝ (Fin d) ↦ ⟪a i, g⟫) :=
        (continuous_const.inner continuous_id).measurable
      have hmax_m : AEStronglyMeasurable (fun z : ℝ ↦ max 0 z)
          (γ.map (fun g : EuclideanSpace ℝ (Fin d) ↦ ⟪a i, g⟫)) :=
        (continuous_const.max continuous_id).aestronglyMeasurable
      rw [← integral_max_zero_gaussianReal_zero_one, ← hlaw_ai i,
          integral_map hm_ai.aemeasurable hmax_m]
    simp_rw [hterm, ← Finset.sum_mul, hlam_sum, one_mul]
  -- Step 2: E[‖g‖] ≤ √d (by Cauchy-Schwarz / Jensen)
  have hEnorm_le : ∫ g, ‖g‖ ∂γ ≤ Real.sqrt d := by
    have hquad : ∀ t : ℝ, 0 ≤ (d : ℝ) - 2 * t * (∫ g, ‖g‖ ∂γ) + t ^ 2 := by
      intro t
      have h0 : 0 ≤ ∫ g, (‖g‖ ^ 2 - 2 * t * ‖g‖ + t ^ 2) ∂γ := by
        refine integral_nonneg fun g ↦ ?_
        have : ‖g‖ ^ 2 - 2 * t * ‖g‖ + t ^ 2 = (‖g‖ - t) ^ 2 := by ring
        rw [this]; exact sq_nonneg _
      have hint_lin : Integrable (fun g : EuclideanSpace ℝ (Fin d) ↦ 2 * t * ‖g‖) γ :=
        hint_norm.const_mul _
      have hint_sub : Integrable (fun g : EuclideanSpace ℝ (Fin d) ↦ ‖g‖ ^ 2 - 2 * t * ‖g‖) γ :=
        hint_norm_sq.sub hint_lin
      rw [integral_add hint_sub (integrable_const _),
          integral_sub hint_norm_sq hint_lin,
          integral_const_mul, integral_const, probReal_univ, one_smul,
          integral_norm_sq_stdGaussian] at h0
      exact h0
    have hdisc := hquad (∫ g, ‖g‖ ∂γ)
    have hsq : (∫ g, ‖g‖ ∂γ) ^ 2 ≤ d := by nlinarith
    calc ∫ g, ‖g‖ ∂γ ≤ Real.sqrt ((∫ g, ‖g‖ ∂γ) ^ 2) := by
          rw [Real.sqrt_sq (integral_nonneg fun _ ↦ norm_nonneg _)]
      _ ≤ Real.sqrt d := Real.sqrt_le_sqrt hsq
  have hEnorm_pos : 0 < ∫ g, ‖g‖ ∂γ := by
    have hfact := integral_mul_stdGaussian_of_homog (ψ := id) hd hW_homog
      hint_W_norm hint_W hint_norm
    simp only [id_eq] at hfact
    rw [hE1] at hfact
    have hpos1 : (0 : ℝ) < (Real.sqrt (2 * Real.pi))⁻¹ :=
      inv_pos.mpr (Real.sqrt_pos.mpr (by positivity))
    have hnn1 : 0 ≤ ∫ g, W g ∂γ := integral_nonneg hW_nn
    have hnn2 : 0 ≤ ∫ g, ‖g‖ ∂γ := integral_nonneg fun _ ↦ norm_nonneg _
    by_contra hle
    have h0 : ∫ g, ‖g‖ ∂γ = 0 := le_antisymm (not_lt.mp hle) hnn2
    rw [h0, mul_zero] at hfact
    linarith
  -- Step 3: E[W] ≥ 1 / √(2 π d)
  have hEW_ge : (Real.sqrt (2 * Real.pi * d))⁻¹ ≤ ∫ g, W g ∂γ := by
    have hfact := integral_mul_stdGaussian_of_homog (ψ := id) hd hW_homog
      hint_W_norm hint_W hint_norm
    simp only [id_eq] at hfact
    rw [hE1] at hfact
    have hmul : (Real.sqrt (2 * Real.pi))⁻¹ ≤ (∫ g, W g ∂γ) * Real.sqrt d := by
      rw [hfact]
      exact mul_le_mul_of_nonneg_left hEnorm_le (integral_nonneg hW_nn)
    rw [Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2 * Real.pi), mul_inv,
        ← div_eq_mul_inv, div_le_iff₀ (Real.sqrt_pos.mpr hd_pos)]
    exact hmul
  -- Step 4: E[W² * ‖g‖²] ≤ 1 / 2 (by Jensen on x ↦ x²)
  have hE2_le : ∫ g, W g ^ 2 * ‖g‖ ^ 2 ∂γ ≤ 1 / 2 := by
    have hpt : ∀ g, W g ^ 2 * ‖g‖ ^ 2 ≤ ∑ i : Fin n, lam i * (max 0 ⟪a i, g⟫) ^ 2 := by
      intro g
      rw [show W g ^ 2 * ‖g‖ ^ 2 = (W g * ‖g‖) ^ 2 by ring, hW_mul_norm, hinner_v]
      have hconv := (convexOn_pow 2).map_sum_le
        (t := Finset.univ) (w := lam) (p := fun i ↦ max 0 ⟪a i, g⟫)
        (fun i _ ↦ hlam_nn i) hlam_sum (fun i _ ↦ le_max_left _ _)
      simpa only [smul_eq_mul] using hconv
    have hint_i2 : ∀ i : Fin n, Integrable (fun g ↦ lam i * (max 0 ⟪a i, g⟫) ^ 2) γ := by
      intro i
      refine Integrable.const_mul ?_ _
      refine hint_norm_sq.mono' (by fun_prop) (ae_of_all _ fun g ↦ ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      have hle : max 0 ⟪a i, g⟫ ≤ ‖g‖ := max_le (norm_nonneg g) (by
        calc ⟪a i, g⟫ ≤ ‖a i‖ * ‖g‖ := real_inner_le_norm _ _
          _ = ‖g‖ := by rw [ha_unit i, one_mul])
      exact pow_le_pow_left₀ (le_max_left _ _) hle 2
    calc ∫ g, W g ^ 2 * ‖g‖ ^ 2 ∂γ
        ≤ ∫ g, ∑ i : Fin n, lam i * (max 0 ⟪a i, g⟫) ^ 2 ∂γ :=
          integral_mono hint_W2_norm2 (integrable_finsetSum _ fun i _ ↦ hint_i2 i) hpt
      _ = ∑ i : Fin n, lam i * ∫ g, (max 0 ⟪a i, g⟫) ^ 2 ∂γ := by
          rw [integral_finsetSum _ fun i _ ↦ hint_i2 i]
          exact Finset.sum_congr rfl fun i _ ↦ integral_const_mul _ _
      _ = ∑ i : Fin n, lam i * (1 / 2 : ℝ) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          congr 1
          have hm_ai : Measurable (fun g : EuclideanSpace ℝ (Fin d) ↦ ⟪a i, g⟫) :=
            (continuous_const.inner continuous_id).measurable
          have hmax2_m : AEStronglyMeasurable (fun z : ℝ ↦ (max 0 z) ^ 2)
              (γ.map (fun g : EuclideanSpace ℝ (Fin d) ↦ ⟪a i, g⟫)) :=
            ((continuous_const.max continuous_id).pow 2).aestronglyMeasurable
          rw [← integral_max_zero_sq_gaussianReal_zero_one, ← hlaw_ai i,
              integral_map hm_ai.aemeasurable hmax2_m]
      _ = 1 / 2 := by rw [← Finset.sum_mul, hlam_sum, one_mul]
  -- Step 5: E[W²] ≤ 1 / (2 d)
  have hEW2_le : ∫ g, W g ^ 2 ∂γ ≤ 1 / (2 * (d : ℝ)) := by
    have hW2_homog : ∀ g (r : ℝ), 0 < r → W (r • g) ^ 2 = W g ^ 2 :=
      fun g r hr ↦ by rw [hW_homog g r hr]
    have hfact2 := integral_mul_stdGaussian_of_homog hd hW2_homog (ψ := fun r ↦ r ^ 2)
      hint_W2_norm2 hint_W2 hint_norm_sq
    rw [integral_norm_sq_stdGaussian] at hfact2
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < 2 * d)]
    linarith
  -- Step 6: Paley–Zygmund with θ = 1 / (2 √2)
  set θ : ℝ := (2 * Real.sqrt 2)⁻¹
  have hθ0 : 0 ≤ θ := by positivity
  have hθ1 : θ ≤ 1 := by
    dsimp only [θ]
    rw [inv_le_one_iff₀]
    right
    have hsq2 : (1 : ℝ) ≤ Real.sqrt 2 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt one_le_two
    linarith
  have hpz := paley_zygmund (P := γ) hW_meas hW_nn hint_W hint_W2 hθ0 hθ1
  have hthresh : (4 * Real.sqrt (Real.pi * d))⁻¹ ≤ θ * ∫ g, W g ∂γ := by
    calc (4 * Real.sqrt (Real.pi * d))⁻¹
        = θ * (Real.sqrt (2 * Real.pi * d))⁻¹ := by
          dsimp only [θ]
          rw [← mul_inv, mul_assoc, ← Real.sqrt_mul zero_le_two,
              show (2 : ℝ) * (2 * Real.pi * d) = 4 * (Real.pi * d) by ring,
              Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
              show Real.sqrt 4 = 2 by
                rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]]
          ring
      _ ≤ θ * ∫ g, W g ∂γ := mul_le_mul_of_nonneg_left hEW_ge hθ0
  have hsub : {g | θ * (∫ g', W g' ∂γ) ≤ W g} ⊆
      {g | (4 * Real.sqrt (Real.pi * d))⁻¹ ≤ ‖v g‖} := by
    intro g hg
    exact (hthresh.trans hg).trans (hW_le_norm g)
  have hEW2_pos : 0 < ∫ g, W g ^ 2 ∂γ := by
    by_contra hle
    have h0 : ∫ g, W g ^ 2 ∂γ = 0 :=
      le_antisymm (not_lt.mp hle) (integral_nonneg fun _ ↦ sq_nonneg _)
    rw [h0, zero_mul] at hpz
    have hpos_lhs : 0 < (1 - θ) ^ 2 * (∫ g, W g ∂γ) ^ 2 := by
      have h1 : 0 < 1 - θ := by
        dsimp only [θ]
        have hsq2 : (1 : ℝ) < 2 * Real.sqrt 2 := by
          have : (1 : ℝ) ≤ Real.sqrt 2 := by
            rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt one_le_two
          linarith
        have : (2 * Real.sqrt 2)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hsq2
        linarith
      have h2 : 0 < ∫ g, W g ∂γ :=
        lt_of_lt_of_le (inv_pos.mpr (Real.sqrt_pos.mpr (by positivity))) hEW_ge
      positivity
    linarith
  have hprob_ge : (1 - θ) ^ 2 / Real.pi ≤ γ.real {g | θ * (∫ g', W g' ∂γ) ≤ W g} := by
    have hEW_sq : (2 * Real.pi * d)⁻¹ ≤ (∫ g, W g ∂γ) ^ 2 := by
      calc (2 * Real.pi * d)⁻¹ = ((Real.sqrt (2 * Real.pi * d))⁻¹) ^ 2 := by
            rw [inv_pow, Real.sq_sqrt (by positivity)]
        _ ≤ (∫ g, W g ∂γ) ^ 2 := pow_le_pow_left₀ (by positivity) hEW_ge 2
    have h1 : (1 - θ) ^ 2 * (2 * Real.pi * d)⁻¹ ≤
        (1 / (2 * (d : ℝ))) * γ.real {g | θ * (∫ g', W g' ∂γ) ≤ W g} := by
      calc (1 - θ) ^ 2 * (2 * Real.pi * d)⁻¹
          ≤ (1 - θ) ^ 2 * (∫ g, W g ∂γ) ^ 2 :=
            mul_le_mul_of_nonneg_left hEW_sq (sq_nonneg _)
        _ ≤ (∫ g, W g ^ 2 ∂γ) * γ.real {g | θ * (∫ g', W g' ∂γ) ≤ W g} := hpz
        _ ≤ (1 / (2 * (d : ℝ))) * γ.real {g | θ * (∫ g', W g' ∂γ) ≤ W g} :=
            mul_le_mul_of_nonneg_right hEW2_le measureReal_nonneg
    have hident : (1 - θ) ^ 2 * (2 * Real.pi * d)⁻¹ =
        (1 / (2 * (d : ℝ))) * ((1 - θ) ^ 2 / Real.pi) := by
      have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
      have hdne : (d : ℝ) ≠ 0 := hd_pos.ne'
      field_simp
    rw [hident] at h1
    exact le_of_mul_le_mul_left h1 (by positivity)
  have hconst : (5 / 1000 : ℝ) ≤ (1 - θ) ^ 2 / Real.pi := by
    have hθ_le : θ ≤ 1 / 2 := by
      dsimp only [θ]
      rw [inv_le_comm₀ (by positivity) (by norm_num : (0 : ℝ) < 1 / 2)]
      have hsq2 : (1 : ℝ) ≤ Real.sqrt 2 := by
        rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt one_le_two
      linarith
    have hpi_le : Real.pi < 4 := Real.pi_lt_four
    have hnum : (1 / 4 : ℝ) ≤ (1 - θ) ^ 2 := by nlinarith
    calc (5 / 1000 : ℝ) ≤ (1 / 4 : ℝ) / 4 := by norm_num
      _ ≤ (1 - θ) ^ 2 / Real.pi := by
          rw [div_le_div_iff₀ (by norm_num) Real.pi_pos]
          nlinarith
  exact hconst.trans (hprob_ge.trans (measureReal_mono hsub))

/-- Literal printed corollary of Lemma `lem:rothvoss-6` (`main.tex:761`) with `4 √π d` in the
denominator (implied by `hoberg_rothvoss_lemma6` since `√d ≤ d` for `d ≥ 1`). -/
theorem hoberg_rothvoss_lemma6_literal {d n : ℕ} (hd : 0 < d)
    (a : Fin n → EuclideanSpace ℝ (Fin d)) (lam : Fin n → ℝ)
    (hlam_nn : ∀ i, 0 ≤ lam i) (hlam_sum : ∑ i : Fin n, lam i = 1)
    (ha_unit : ∀ i, ‖a i‖ = 1) :
    (5 / 1000 : ℝ) ≤ (stdGaussian (EuclideanSpace ℝ (Fin d))).real
      {g | (4 * Real.sqrt Real.pi * d)⁻¹ ≤ ‖halfspaceCombination a lam g‖} := by
  refine (hoberg_rothvoss_lemma6 hd a lam hlam_nn hlam_sum ha_unit).trans (measureReal_mono ?_)
  intro g hg
  have hd1 : (1 : ℝ) ≤ d := Nat.one_le_cast.mpr hd
  have hsqd : Real.sqrt d ≤ d := by
    calc Real.sqrt d ≤ Real.sqrt ((d : ℝ) ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
      _ = d := Real.sqrt_sq (by linarith)
  have hle : (4 * Real.sqrt Real.pi * d)⁻¹ ≤ (4 * Real.sqrt (Real.pi * d))⁻¹ := by
    rw [inv_le_inv₀ (by positivity) (by positivity), Real.sqrt_mul Real.pi_pos.le]
    nlinarith [Real.sqrt_pos.mpr Real.pi_pos]
  exact hle.trans hg

end Papers.arxiv_2507_10946
