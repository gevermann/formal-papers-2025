module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. V. Gryshchuk, S. A. Plaksa, "A
   hypercomplex method for solving piecewise continuous biharmonic problem in domains with
   corner points", arXiv:2504.17351, https://arxiv.org/abs/2504.17351. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Segment
public import Papers.arxiv_2504_17351.BiharmonicProblem
public import Papers.arxiv_2504_17351.ConformalQuotients

import Mathlib.Analysis.Complex.Arg
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.OpenMapping
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Cardioid Cusp Counterexample and Genuine Re-Entrant Corner Domain Witness

This module formalizes two domain-level results for S. V. Gryshchuk and S. A. Plaksa, "A
hypercomplex method for solving piecewise continuous biharmonic problem in domains with corner
points" (`arXiv:2504.17351`), proved under standard Lean axioms:
1. **Disproof of Remark 1 (`main.tex:1797`)**: `cardioidMap Z = (Z + 1) ^ 2` is continuous and
   injective on `closedBall 0 1` and holomorphic on `ball 0 1` (`cardioidMap_conformal_props`),
   yet `not_remark1_cardioid_hypotheses` refutes Conditions (a)–(b) of Lemma 10 / Theorem 1 for
   every corner family `X`, boundary derivative, and exponent tuple `β`.
2. **Genuine Re-Entrant Corner Domain Witness (`β 0 = 1 / 2`)**: `sectorPowerMap Z =
   (1 + Z) ^ (3 / 2)` maps `ball 0 1` conformally onto a bounded domain with a non-smooth
   re-entrant `3π / 2`-corner at `0 = sectorPowerMap (-1)`, and with `sectorPowerDeriv` and
   `sqrtCapModulus` jointly inhabits Sections 1–2, Section 3.2, Lemmas 10–11, Theorem 1,
   `IsBiharmonicBVP`, and `IsOneThreeProblem` (`sectorPower_satisfies_hypotheses`).

## Main declarations and source correspondence
* Remark 1 (`main.tex:1797`, **Erratum 4**), `\label{BikhIntToInequaliS}`:
  `cardioidMap`, `cardioidMap_conformal_props`, `not_remark1_cardioid_condition_b_of_le_one`,
  `not_remark1_cardioid_hypotheses` (opposite arcs near `-1` map onto `[0, +∞)`, so
  `d(S, \overline{S})` decays quadratically rather than as `(2s)^{\beta_j}`).
* Sections 1–2, Section 3.2,
  `\label{Th-main}`: `sectorPowerMap`, `sectorPowerDeriv`, `sqrtCapModulus`,
  `sqrtCapModulus_pos`, `monotoneOn_sqrtCapModulus`, `isSubadditiveOnPos_sqrtCapModulus`,
  `sqrtCapModulus_le_one`, `bddAbove_sqrtCapModulus`, `tendsto_sqrtCapModulus_zero`,
  `intervalIntegrable_sqrtCapModulus_div`, `integral_sqrtCapModulus_div_lt`,
  `sectorPowerMap_conformal_props`, `frontier_image_sectorPowerMap_ball`,
  `derivExt_sectorPowerMap_eq`, `norm_derivExt_sectorPowerMap_le`,
  `norm_conformalQuot_sectorPowerMap_ge`, `norm_derivExt_sectorPowerMap_sub_le`,
  `sectorPower_satisfies_hypotheses`.
-/

public section
noncomputable section
namespace Papers.arxiv_2504_17351

open Complex Complex.BiharmonicAlgebra Filter MeasureTheory Metric Set Topology
open scoped Real

/-! ### Section 1: Disproof of Remark 1's Cardioid Example (`main.tex:1797`) -/

section CardioidCounterexample

/-- The conformal cardioid map `σ(Z) = (Z + 1)^2` considered in Remark 1 (`main.tex:1797`). -/
def cardioidMap (Z : ℂ) : ℂ := (Z + 1) ^ 2
/-- Unapplied definitional unfolding for `cardioidMap`. -/
theorem cardioidMap_def : cardioidMap = fun Z ↦ (Z + 1) ^ 2 := by rfl
@[simp, grind =] theorem cardioidMap_apply (Z : ℂ) : cardioidMap Z = (Z + 1) ^ 2 := by rfl

private lemma hasDerivAt_cardioidMap (Z : ℂ) : HasDerivAt cardioidMap (2 * (Z + 1)) Z := by
  rw [cardioidMap_def]
  exact (HasDerivAt.pow (f := fun w : ℂ ↦ w + 1)
    ((hasDerivAt_id Z).add_const (1 : ℂ)) 2).congr_deriv (by norm_num)

private lemma re_sq_add_im_sq_le_one {Z : ℂ} (hZ : Z ∈ closedBall (0 : ℂ) 1) :
    Z.re ^ 2 + Z.im ^ 2 ≤ 1 := by
  have h1 : ‖Z‖ ≤ 1 := mem_closedBall_zero_iff.mp hZ
  have h2 : Complex.normSq Z ≤ 1 ^ 2 := by
    rw [Complex.normSq_eq_norm_sq]; exact sq_le_sq' (by linarith [norm_nonneg Z]) h1
  simpa [Complex.normSq_apply, sq] using h2

/-- `cardioidMap` is continuous on `closedBall 0 1`, complex differentiable on `ball 0 1`, and
injective on `closedBall 0 1` (mapping `-1` to the cusp at `0` with vanishing derivative). -/
theorem cardioidMap_conformal_props :
    ContinuousOn cardioidMap (closedBall (0 : ℂ) 1) ∧
      DifferentiableOn ℂ cardioidMap (ball (0 : ℂ) 1) ∧
      Set.InjOn cardioidMap (closedBall (0 : ℂ) 1) := by
  refine ⟨?_, fun Z _ ↦ (hasDerivAt_cardioidMap Z).differentiableAt.differentiableWithinAt, ?_⟩
  · rw [cardioidMap_def]; exact ((continuous_id.add continuous_const).pow 2).continuousOn
  · intro Z₁ hZ₁ Z₂ hZ₂ heq
    simp only [cardioidMap_apply] at heq
    rcases mul_eq_zero.mp (show (Z₁ - Z₂) * (Z₁ + Z₂ + 2) = 0 by linear_combination heq) with
      hsub | hsum
    · exact sub_eq_zero.mp hsub
    · have hre : Z₁.re + Z₂.re + 2 = 0 := by simpa [add_assoc] using congrArg Complex.re hsum
      have hn₁ := re_sq_add_im_sq_le_one hZ₁
      have hn₂ := re_sq_add_im_sq_le_one hZ₂
      have hsq : (Z₁.re + 1) ^ 2 + Z₁.im ^ 2 + (Z₂.re + 1) ^ 2 + Z₂.im ^ 2 ≤ 0 := by nlinarith
      have h₁ : Z₁.re = -1 ∧ Z₁.im = 0 :=
        ⟨by nlinarith [sq_nonneg (Z₁.re + 1), sq_nonneg Z₁.im,
              sq_nonneg (Z₂.re + 1), sq_nonneg Z₂.im],
         by nlinarith [sq_nonneg (Z₁.re + 1), sq_nonneg Z₁.im,
              sq_nonneg (Z₂.re + 1), sq_nonneg Z₂.im]⟩
      have h₂ : Z₂.re = -1 ∧ Z₂.im = 0 :=
        ⟨by nlinarith [sq_nonneg (Z₁.re + 1), sq_nonneg Z₁.im,
              sq_nonneg (Z₂.re + 1), sq_nonneg Z₂.im],
         by nlinarith [sq_nonneg (Z₁.re + 1), sq_nonneg Z₁.im,
              sq_nonneg (Z₂.re + 1), sq_nonneg Z₂.im]⟩
      exact Complex.ext (h₁.1.trans h₂.1.symm) (h₁.2.trans h₂.2.symm)

private lemma prod_le_prod_nonneg {ι : Type*} (s : Finset ι) {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) : ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact mul_le_mul (hfg a (Finset.mem_insert_self a s))
      (ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hfg i (Finset.mem_insert_of_mem hi)))
      (Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
      ((hf a (Finset.mem_insert_self a s)).trans (hfg a (Finset.mem_insert_self a s)))

private lemma neg_one_mem_cornerSet_cardioidMap {m : ℕ} {X : Fin m → ℂ} {σ'Γ : ℂ → ℂ}
    (hσ'Γ_deriv : ∀ T ∈ sphere (0 : ℂ) 1 \ cornerSet X,
      HasDerivWithinAt cardioidMap (σ'Γ T) (sphere (0 : ℂ) 1 \ cornerSet X) T)
    (hσ'Γ_ne : ∀ T ∈ sphere (0 : ℂ) 1 \ cornerSet X, σ'Γ T ≠ 0) : (-1 : ℂ) ∈ cornerSet X := by
  by_contra hnot
  have hmem : (-1 : ℂ) ∈ sphere (0 : ℂ) 1 \ cornerSet X := ⟨by simp, hnot⟩
  have hcpi : circleMap (0 : ℂ) 1 Real.pi = -1 := by simp [circleMap]
  have h1 : HasDerivWithinAt cardioidMap (σ'Γ (-1)) (sphere (0 : ℂ) 1) (circleMap 0 1 Real.pi) :=
    hcpi.symm ▸ (hasDerivWithinAt_sphere_sdiff_iff hnot).mp (hσ'Γ_deriv (-1) hmem)
  have h2 : HasDerivWithinAt cardioidMap 0 (sphere (0 : ℂ) 1) (circleMap 0 1 Real.pi) :=
    hcpi.symm ▸ (by simpa using (hasDerivAt_cardioidMap (-1)).hasDerivWithinAt)
  have hd1 : HasDerivAt (fun t : ℝ ↦ cardioidMap (circleMap 0 1 t))
      ((-1 : ℂ) * Complex.I * σ'Γ (-1)) Real.pi := by
    simpa [Function.comp_def, smul_eq_mul, hcpi] using
      h1.scomp_hasDerivAt Real.pi (hasDerivAt_circleMap 0 1 Real.pi)
        (circleMap_mem_sphere 0 zero_le_one)
  have hd2 : HasDerivAt (fun t : ℝ ↦ cardioidMap (circleMap 0 1 t)) 0 Real.pi := by
    simpa [Function.comp_def, smul_eq_mul] using
      h2.scomp_hasDerivAt Real.pi (hasDerivAt_circleMap 0 1 Real.pi)
        (circleMap_mem_sphere 0 zero_le_one)
  have hne_coeff : (-1 : ℂ) * Complex.I ≠ 0 := mul_ne_zero (by norm_num) Complex.I_ne_zero
  exact hσ'Γ_ne (-1) hmem ((mul_eq_zero.mp (hd1.unique hd2)).resolve_left hne_coeff)

private lemma cardioid_exponent_le_one {m : ℕ} {X : Fin m → ℂ} {σ'Γ : ℂ → ℂ}
    {β : Fin m → ℝ} {r₀ c₁ : ℝ} {j : Fin m}
    (hX : ∀ k, X k ∈ sphere (0 : ℂ) 1) (hj : X j = -1)
    (hr₀_pos : 0 < r₀) (hr₀_lt : r₀ < mathcalR0 X / 4)
    (h_cond_a : ∀ Z ∈ closedBall (0 : ℂ) 1 \ cornerSet X,
      ‖Complex.derivExt cardioidMap σ'Γ Z‖ ≤ c₁ * ∏ k, ‖Z - X k‖ ^ (β k)) : β j ≤ 1 := by
  by_contra! hβj
  let K : ℝ := ∏ k : Fin m, max (max ((3 * r₀) ^ (β k)) (2 ^ (β k))) 1
  have hK_pos : 0 < K := Finset.prod_pos fun _ _ ↦ lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let δ : ℝ := min (1 / 2) (r₀ / 2)
  have hδ_pos : 0 < δ := lt_min (by positivity) (half_pos hr₀_pos)
  have hbd : ∀ t ∈ Ioo (0 : ℝ) δ, 2 ≤ max c₁ 1 * K * t ^ (β j - 1) := by
    intro t ⟨ht_pos, ht_lt⟩
    have ht_half : t < 1 / 2 := ht_lt.trans_le (min_le_left _ _)
    have ht_r0 : t < r₀ / 2 := ht_lt.trans_le (min_le_right _ _)
    let Z : ℂ := ((-1 + t : ℝ) : ℂ)
    have hZ_norm : ‖Z‖ = 1 - t := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_neg (by linarith)]; ring
    have hZ_ball : Z ∈ ball (0 : ℂ) 1 := by rw [mem_ball_zero_iff, hZ_norm]; linarith
    have hZ_not_corner : Z ∉ cornerSet X := fun ⟨k, hk⟩ ↦ by
      linarith [mem_sphere_zero_iff_norm.mp (hX k), hk ▸ hZ_norm]
    have hnorm_deriv : ‖Complex.derivExt cardioidMap σ'Γ Z‖ = 2 * t := by
      rw [Complex.derivExt_of_mem_ball hZ_ball, (hasDerivAt_cardioidMap Z).deriv,
        show (2 : ℂ) * (Z + 1) = ((2 * t : ℝ) : ℂ) by dsimp [Z]; push_cast; ring,
        Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have hZj : ‖Z - X j‖ = t := by
      rw [hj, show Z - (-1 : ℂ) = (t : ℂ) by dsimp [Z]; push_cast; ring,
        Complex.norm_real, Real.norm_of_nonneg ht_pos.le]
    have hprod_other : ∏ k ∈ Finset.univ.erase j, ‖Z - X k‖ ^ (β k) ≤ K := by
      refine (prod_le_prod_nonneg (g := fun k ↦ max (max ((3 * r₀) ^ (β k)) (2 ^ (β k))) 1) _
        (fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _) fun k hk ↦ ?_).trans ?_
      · have hdist := mathcalR0_le_dist X (Finset.mem_erase.mp hk).1.symm
        have htri : ‖X j - X k‖ ≤ ‖Z - X j‖ + ‖Z - X k‖ := by
          rw [show X j - X k = (Z - X k) - (Z - X j) by ring, add_comm]; exact norm_sub_le _ _
        have hlow : 3 * r₀ ≤ ‖Z - X k‖ := by linarith
        have hup : ‖Z - X k‖ ≤ 2 :=
          (norm_sub_le _ _).trans (by linarith [mem_sphere_zero_iff_norm.mp (hX k)])
        rcases le_total 0 (β k) with hβ0 | hβ0
        · exact ((Real.rpow_le_rpow (by positivity) hup hβ0).trans
            (le_max_right _ _)).trans (le_max_left _ _)
        · exact ((Real.rpow_le_rpow_of_nonpos (by positivity) hlow hβ0).trans
            (le_max_left _ _)).trans (le_max_left _ _)
      · dsimp only [K]
        rw [← Finset.prod_erase_mul Finset.univ
          (fun k ↦ max (max ((3 * r₀) ^ (β k)) (2 ^ (β k))) 1) (Finset.mem_univ j)]
        exact le_mul_of_one_le_right
          (Finset.prod_nonneg fun _ _ ↦ zero_le_one.trans (le_max_right _ _)) (le_max_right _ _)
    have ha := h_cond_a Z ⟨ball_subset_closedBall hZ_ball, hZ_not_corner⟩
    rw [hnorm_deriv, ← Finset.mul_prod_erase Finset.univ
      (fun k ↦ ‖Z - X k‖ ^ (β k)) (Finset.mem_univ j), hZj] at ha
    have hpow_split : t ^ (β j) = t ^ (β j - 1) * t := by
      calc t ^ (β j) = t ^ ((β j - 1) + 1) := by congr 1; ring
        _ = t ^ (β j - 1) * t := Real.rpow_add_one ht_pos.ne' (β j - 1)
    have ha' : 2 * t ≤ max c₁ 1 * K * (t ^ (β j - 1) * t) := by
      calc 2 * t ≤ c₁ * (t ^ (β j) * ∏ k ∈ Finset.univ.erase j, ‖Z - X k‖ ^ (β k)) := ha
        _ ≤ max c₁ 1 * (t ^ (β j) * K) := mul_le_mul (le_max_left c₁ 1)
            (mul_le_mul_of_nonneg_left hprod_other (Real.rpow_nonneg ht_pos.le _))
            (mul_nonneg (Real.rpow_nonneg ht_pos.le _)
              (Finset.prod_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _))
            (zero_le_one.trans (le_max_right c₁ 1))
        _ = max c₁ 1 * K * (t ^ (β j - 1) * t) := by rw [← hpow_split]; ring
    nlinarith
  have hp : 0 < β j - 1 := sub_pos.mpr hβj
  have hlim : Tendsto (fun t : ℝ ↦ max c₁ 1 * K * t ^ (β j - 1)) (𝓝[>] 0) (𝓝 0) := by
    have hc : ContinuousAt (fun t : ℝ ↦ max c₁ 1 * K * t ^ (β j - 1)) 0 :=
      continuousAt_const.mul (continuousAt_id.rpow_const (Or.inr hp.le))
    simpa [Real.zero_rpow hp.ne'] using hc.tendsto.mono_left nhdsWithin_le_nhds
  linarith [le_of_tendsto_of_tendsto tendsto_const_nhds hlim (by
    filter_upwards [Ioo_mem_nhdsGT hδ_pos] with t ht using hbd t ht)]

/-- Whenever `-1 = X j` has exponent `β j ≤ 1` (in particular for every `β j ∈ Ioc (-1) 1`),
`cardioidMap` violates Condition (b) (`\eqref{IneQLow}`) of Lemma 10 near `X j`. -/
theorem not_remark1_cardioid_condition_b_of_le_one {m : ℕ} {X : Fin m → ℂ} {β : Fin m → ℝ}
    {r₀ c₂ : ℝ} {j : Fin m} (hj : X j = -1) (hβj : β j ≤ 1)
    (hr₀_pos : 0 < r₀) (hr₀_lt : r₀ < mathcalR0 X / 4) (hc₂_pos : 0 < c₂) :
    ¬ (∀ Z ∈ closedDiskAt (closedBall (0 : ℂ) 1) r₀ (X j) \ cornerSet X,
        ∀ S ∈ closedDiskAt (sphere (0 : ℂ) 1) (2 * r₀) (X j) \ cornerSet X, S ≠ Z →
          c₂ * (‖S - X j‖ + ‖Z - X j‖) ^ (β j) ≤ ‖conformalQuot cardioidMap S Z‖) := by
  intro h_cond_b
  let s : ℝ := min (1 / 4) (min (r₀ / 2) c₂)
  have hs_pos : 0 < s := lt_min (by positivity) (lt_min (half_pos hr₀_pos) hc₂_pos)
  have hs_quarter : s ≤ 1 / 4 := min_le_left _ _
  have hs_r0 : s ≤ r₀ / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hs_c2 : s ≤ c₂ := (min_le_right _ _).trans (min_le_right _ _)
  have hrad_pos : 0 < 1 - s ^ 2 / 4 := by nlinarith
  let y : ℝ := s * Real.sqrt (1 - s ^ 2 / 4)
  have hy_pos : 0 < y := mul_pos hs_pos (Real.sqrt_pos.mpr hrad_pos)
  have hy_sq : y ^ 2 = s ^ 2 * (1 - s ^ 2 / 4) := by
    dsimp [y]; rw [mul_pow, Real.sq_sqrt hrad_pos.le]
  let S : ℂ := ⟨-1 + s ^ 2 / 2, y⟩
  let Z : ℂ := ⟨-1 + s ^ 2 / 2, -y⟩
  have hS_sph : S ∈ sphere (0 : ℂ) 1 := by
    rw [mem_sphere_zero_iff_norm, ← sq_eq_sq₀ (norm_nonneg S) zero_le_one,
      ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; dsimp [S]; nlinarith [hy_sq]
  have hZ_sph : Z ∈ sphere (0 : ℂ) 1 := by
    rw [mem_sphere_zero_iff_norm, ← sq_eq_sq₀ (norm_nonneg Z) zero_le_one,
      ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; dsimp [Z]; nlinarith [hy_sq]
  have hS_dist : ‖S - X j‖ = s := by
    rw [hj, ← sq_eq_sq₀ (norm_nonneg _) hs_pos.le, ← Complex.normSq_eq_norm_sq,
      Complex.normSq_apply, show (S - (-1 : ℂ)).re = s ^ 2 / 2 by simp [S],
      show (S - (-1 : ℂ)).im = y by simp [S] ]; linear_combination hy_sq
  have hZ_dist : ‖Z - X j‖ = s := by
    rw [hj, ← sq_eq_sq₀ (norm_nonneg _) hs_pos.le, ← Complex.normSq_eq_norm_sq,
      Complex.normSq_apply, show (Z - (-1 : ℂ)).re = s ^ 2 / 2 by simp [Z],
      show (Z - (-1 : ℂ)).im = -y by simp [Z] ]; linear_combination hy_sq
  have hnot_corner : ∀ p : ℂ, ‖p - X j‖ = s → p ∉ cornerSet X := by
    rintro p hp ⟨k, rfl⟩
    rcases eq_or_ne k j with rfl | hkj
    · simp at hp; linarith
    · linarith [mathcalR0_le_dist X hkj]
  have hZ_mem : Z ∈ closedDiskAt (closedBall (0 : ℂ) 1) r₀ (X j) \ cornerSet X :=
    ⟨⟨sphere_subset_closedBall hZ_sph, by linarith [hZ_dist]⟩, hnot_corner Z hZ_dist⟩
  have hS_mem : S ∈ closedDiskAt (sphere (0 : ℂ) 1) (2 * r₀) (X j) \ cornerSet X :=
    ⟨⟨hS_sph, by linarith [hS_dist]⟩, hnot_corner S hS_dist⟩
  have hSZ : S ≠ Z := fun heq ↦ by
    have him := congrArg Complex.im heq; dsimp [S, Z] at him; linarith
  have hquot : conformalQuot cardioidMap S Z = ((s ^ 2 : ℝ) : ℂ) := by
    rw [conformalQuot_apply, cardioidMap_apply, cardioidMap_apply,
      show (S + 1) ^ 2 - (Z + 1) ^ 2 = (S - Z) * (S + Z + 2) by ring,
      mul_div_cancel_left₀ _ (sub_ne_zero.mpr hSZ)]
    exact Complex.ext
      (by simp only [S, Z, Complex.add_re, Complex.ofReal_re, Complex.re_ofNat]; ring)
      (by simp only [S, Z, Complex.add_im, Complex.ofReal_im, Complex.im_ofNat]; ring)
  have hnorm_quot : ‖conformalQuot cardioidMap S Z‖ = s ^ 2 := by
    rw [hquot, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg s)]
  have hrpow : 2 * s ≤ (2 * s) ^ (β j) := by
    simpa using Real.rpow_le_rpow_of_exponent_ge (x := 2 * s) (by positivity) (by linarith) hβj
  have hb := h_cond_b Z hZ_mem S hS_mem hSZ
  rw [hS_dist, hZ_dist, show s + s = 2 * s by ring, hnorm_quot] at hb
  nlinarith [(mul_le_mul_of_nonneg_left hrpow hc₂_pos.le).trans hb]

/-- **Erratum 4 (`Remark 1`, `main.tex:1797`)**: the cardioid conformal map
`cardioidMap Z = (Z + 1) ^ 2` does not satisfy Conditions (a) (`\eqref{InEqTilConDeCorP}`) and (b)
(`\eqref{IneQLow}`) of Lemma 10 / Theorem 1 for any corner family `X`, boundary derivative `σ'Γ`,
exponent tuple `β : Fin m → ℝ` (even without restricting `β j` to `(-1, 1]`), and positive
parameters `r₀ < mathcalR0 X / 4` and `c₂ > 0`. -/
theorem not_remark1_cardioid_hypotheses :
    ¬ ∃ (m : ℕ) (X : Fin m → ℂ) (σ'Γ : ℂ → ℂ) (β : Fin m → ℝ) (r₀ c₁ c₂ : ℝ),
      0 < m ∧ (∀ j, X j ∈ sphere (0 : ℂ) 1) ∧ Function.Injective X ∧
      (∀ T ∈ sphere (0 : ℂ) 1 \ cornerSet X,
        HasDerivWithinAt cardioidMap (σ'Γ T) (sphere (0 : ℂ) 1 \ cornerSet X) T) ∧
      (∀ T ∈ sphere (0 : ℂ) 1 \ cornerSet X, σ'Γ T ≠ 0) ∧
      0 < r₀ ∧ r₀ < mathcalR0 X / 4 ∧ 0 < c₂ ∧
      (∀ Z ∈ closedBall (0 : ℂ) 1 \ cornerSet X,
        ‖Complex.derivExt cardioidMap σ'Γ Z‖ ≤ c₁ * ∏ j, ‖Z - X j‖ ^ (β j)) ∧
      (∀ j : Fin m,
        ∀ Z ∈ closedDiskAt (closedBall (0 : ℂ) 1) r₀ (X j) \ cornerSet X,
        ∀ S ∈ closedDiskAt (sphere (0 : ℂ) 1) (2 * r₀) (X j) \ cornerSet X, S ≠ Z →
          c₂ * (‖S - X j‖ + ‖Z - X j‖) ^ (β j) ≤ ‖conformalQuot cardioidMap S Z‖) := by
  rintro ⟨m, X, σ'Γ, β, r₀, c₁, c₂, h⟩
  obtain ⟨j, hj⟩ := neg_one_mem_cornerSet_cardioidMap h.2.2.2.1 h.2.2.2.2.1
  exact not_remark1_cardioid_condition_b_of_le_one hj
    (cardioid_exponent_le_one h.2.1 hj h.2.2.2.2.2.1 h.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.1)
    h.2.2.2.2.2.1 h.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.1 (h.2.2.2.2.2.2.2.2.2 j)

end CardioidCounterexample

/-! ### Section 2: Genuine Re-Entrant Corner Domain Witness (`β 0 = 1 / 2`) -/

section SectorPowerWitness

/-- Conformal map `σ(Z) = (1 + Z) ^ (3 / 2)` mapping `ball 0 1` onto a bounded domain with a
non-smooth re-entrant corner of interior angle `3π / 2` (`β₀ = 1 / 2`) at `0 = σ(-1)`. -/
def sectorPowerMap (Z : ℂ) : ℂ := (1 + Z) ^ ((3 / 2 : ℝ) : ℂ)
/-- Unapplied definitional unfolding for `sectorPowerMap`. -/
theorem sectorPowerMap_def : sectorPowerMap = fun Z ↦ (1 + Z) ^ ((3 / 2 : ℝ) : ℂ) := by rfl
@[simp, grind =]
theorem sectorPowerMap_apply (Z : ℂ) : sectorPowerMap Z = (1 + Z) ^ ((3 / 2 : ℝ) : ℂ) := by rfl

/-- Complex and boundary derivative `(3 / 2) * (1 + Z) ^ (1 / 2)` of `sectorPowerMap` on
`closedBall 0 1 \ {-1}`. -/
def sectorPowerDeriv (Z : ℂ) : ℂ := (3 / 2 : ℂ) * (1 + Z) ^ ((1 / 2 : ℝ) : ℂ)
/-- Unapplied definitional unfolding for `sectorPowerDeriv`. -/
theorem sectorPowerDeriv_def :
    sectorPowerDeriv = fun Z ↦ (3 / 2 : ℂ) * (1 + Z) ^ ((1 / 2 : ℝ) : ℂ) := by rfl
@[simp, grind =] theorem sectorPowerDeriv_apply (Z : ℂ) :
    sectorPowerDeriv Z = (3 / 2 : ℂ) * (1 + Z) ^ ((1 / 2 : ℝ) : ℂ) := by rfl

/-- Capped square-root modulus `ω(η) = √(min η 1)` satisfying both Dini (`\eqref{dini}`) and
strict Bari–Stechkin (`\eqref{dini-om1Pr}`) hypotheses. -/
def sqrtCapModulus (η : ℝ) : ℝ := Real.sqrt (min η 1)
/-- Unapplied definitional unfolding for `sqrtCapModulus`. -/
theorem sqrtCapModulus_def : sqrtCapModulus = fun η ↦ Real.sqrt (min η 1) := by rfl
@[simp, grind =] theorem sqrtCapModulus_apply (η : ℝ) :
    sqrtCapModulus η = Real.sqrt (min η 1) := by rfl

/-- `sqrtCapModulus` is strictly positive on `(0, ∞)`. -/
theorem sqrtCapModulus_pos {η : ℝ} (hη : 0 < η) : 0 < sqrtCapModulus η := by
  rw [sqrtCapModulus_apply]; exact Real.sqrt_pos.mpr (lt_min hη zero_lt_one)
/-- `sqrtCapModulus` is monotone on `(0, ∞)`. -/
theorem monotoneOn_sqrtCapModulus : MonotoneOn sqrtCapModulus (Ioi 0) := fun _ _ _ _ hxy ↦ by
  rw [sqrtCapModulus_apply, sqrtCapModulus_apply]; exact Real.sqrt_le_sqrt (min_le_min_right 1 hxy)

/-- `sqrtCapModulus` is subadditive on `(0, ∞)`. -/
theorem isSubadditiveOnPos_sqrtCapModulus : IsSubadditiveOnPos sqrtCapModulus := by
  rw [isSubadditiveOnPos_def]; intro η₁ hη₁ η₂ hη₂; simp only [sqrtCapModulus_apply]
  have hmin : min (η₁ + η₂) 1 ≤ min η₁ 1 + min η₂ 1 := by
    rcases le_total η₁ 1 with h1 | h1 <;> rcases le_total η₂ 1 with h2 | h2
    · rw [min_eq_left h1, min_eq_left h2]; exact min_le_left _ _
    · rw [min_eq_right h2]; linarith [min_le_right (η₁ + η₂) 1, lt_min hη₁ zero_lt_one]
    · rw [min_eq_right h1]; linarith [min_le_right (η₁ + η₂) 1, lt_min hη₂ zero_lt_one]
    · rw [min_eq_right h1, min_eq_right h2]; linarith [min_le_right (η₁ + η₂) 1]
  have hu : 0 ≤ min η₁ 1 := (lt_min hη₁ zero_lt_one).le
  have hv : 0 ≤ min η₂ 1 := (lt_min hη₂ zero_lt_one).le
  refine (Real.sqrt_le_sqrt hmin).trans ?_
  rw [← Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
  exact Real.sqrt_le_sqrt <| by
    nlinarith [Real.sq_sqrt hu, Real.sq_sqrt hv,
      mul_nonneg (Real.sqrt_nonneg (min η₁ 1)) (Real.sqrt_nonneg (min η₂ 1))]

/-- `sqrtCapModulus η ≤ 1` for all `η : ℝ`. -/
theorem sqrtCapModulus_le_one (η : ℝ) : sqrtCapModulus η ≤ 1 := by
  rw [sqrtCapModulus_apply]; exact Real.sqrt_le_one.mpr (min_le_right η 1)
/-- `sqrtCapModulus` is bounded above on `(0, ∞)`. -/
theorem bddAbove_sqrtCapModulus : BddAbove (sqrtCapModulus '' Ioi 0) :=
  ⟨1, by rintro _ ⟨η, _, rfl⟩; exact sqrtCapModulus_le_one η⟩
/-- `sqrtCapModulus η → 0` as `η → 0⁺`. -/
theorem tendsto_sqrtCapModulus_zero : Tendsto sqrtCapModulus (𝓝[>] 0) (𝓝 0) := by
  have hc : Continuous sqrtCapModulus := by
    rw [sqrtCapModulus_def]; exact Real.continuous_sqrt.comp (continuous_id.min continuous_const)
  simpa [sqrtCapModulus_apply] using (hc.tendsto 0).mono_left nhdsWithin_le_nhds

private lemma sqrtCapModulus_div_eq_rpow {η : ℝ} (hη : η ∈ Ioc 0 1) :
    sqrtCapModulus η / η = η ^ (-(1 / 2 : ℝ)) := by
  rw [sqrtCapModulus_apply, min_eq_left hη.2, Real.sqrt_eq_rpow]
  calc η ^ (1 / 2 : ℝ) / η = η ^ (1 / 2 : ℝ) / η ^ (1 : ℝ) := by rw [Real.rpow_one]
    _ = η ^ ((1 / 2 : ℝ) - 1) := (Real.rpow_sub hη.1 (1 / 2) 1).symm
    _ = η ^ (-(1 / 2 : ℝ)) := by norm_num

/-- `sqrtCapModulus` satisfies the Dini integrability condition `\eqref{dini}` on `[0, 2]`. -/
theorem intervalIntegrable_sqrtCapModulus_div :
    IntervalIntegrable (fun η ↦ sqrtCapModulus η / η) volume 0 2 := by
  refine ((intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1) (r := -(1 / 2 : ℝ))
    (by norm_num)).congr fun η hη ↦ ?_).trans (ContinuousOn.intervalIntegrable ?_)
  · rw [uIoc_of_le zero_le_one] at hη; exact (sqrtCapModulus_div_eq_rpow hη).symm
  · rw [uIcc_of_le one_le_two, sqrtCapModulus_def]
    exact ((Real.continuous_sqrt.comp (continuous_id.min continuous_const)).continuousOn).div
      continuousOn_id fun η hη ↦ by linarith [hη.1]

/-- `sqrtCapModulus` satisfies the strict Bari–Stechkin estimate `\eqref{dini-om1Pr}` on `(0, 1)`
(and in particular on `(0, 1 / 16)`). -/
theorem integral_sqrtCapModulus_div_lt {ε : ℝ} (hε : ε ∈ Ioo 0 1) :
    ∫ η in (0 : ℝ)..ε, sqrtCapModulus η / η < 3 * sqrtCapModulus ε := by
  have heq : ∫ η in (0 : ℝ)..ε, sqrtCapModulus η / η = ∫ η in (0 : ℝ)..ε, η ^ (-(1 / 2 : ℝ)) := by
    refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun η hη ↦ ?_)
    rw [uIoc_of_le hε.1.le] at hη; exact sqrtCapModulus_div_eq_rpow ⟨hη.1, hη.2.trans hε.2.le⟩
  rw [heq, integral_rpow (Or.inl (by norm_num)), show -(1 / 2 : ℝ) + 1 = 1 / 2 by norm_num,
    Real.zero_rpow (by norm_num), sub_zero, ← Real.sqrt_eq_rpow,
    sqrtCapModulus_apply, min_eq_left hε.2.le]
  linarith [Real.sqrt_pos.mpr hε.1]

private lemma one_add_re_nonneg_of_mem_closedBall {Z : ℂ} (hZ : Z ∈ closedBall (0 : ℂ) 1) :
    0 ≤ (1 + Z).re := by
  have h1 : |Z.re| ≤ 1 := (Complex.abs_re_le_norm Z).trans (mem_closedBall_zero_iff.mp hZ)
  simp only [Complex.add_re, Complex.one_re]; linarith [(abs_le.mp h1).1]

private lemma one_add_re_pos_of_mem_closedBall_ne_neg_one {Z : ℂ}
    (hZ : Z ∈ closedBall (0 : ℂ) 1) (hne : Z ≠ -1) : 0 < (1 + Z).re := by
  refine lt_of_le_of_ne (one_add_re_nonneg_of_mem_closedBall hZ) fun heq ↦ hne ?_
  have hre : Z.re = -1 := by simp only [Complex.add_re, Complex.one_re] at heq; linarith
  have hnsq := re_sq_add_im_sq_le_one hZ
  exact Complex.ext (by simpa using hre) (by simpa using (by nlinarith [sq_nonneg Z.im] : Z.im = 0))

private lemma cpow_half_props {w : ℂ} (hw : 0 < w.re) :
    let a := w ^ ((1 / 2 : ℝ) : ℂ)
    a ^ 2 = w ∧ a ^ 3 = w ^ ((3 / 2 : ℝ) : ℂ) ∧ ‖a‖ ^ 2 = ‖w‖ ∧ ‖a‖ = Real.sqrt ‖w‖ ∧
      0 < a.re ∧ |a.im| ≤ a.re ∧ (Real.sqrt 2 / 2) * ‖a‖ ≤ a.re := by
  intro a
  have hw_ne : w ≠ 0 := fun h ↦ by simp [h] at hw
  have ha_sq : a ^ 2 = w := by
    rw [sq, ← Complex.cpow_add _ _ hw_ne,
      show ((1 / 2 : ℝ) : ℂ) + ((1 / 2 : ℝ) : ℂ) = 1 by push_cast; norm_num, Complex.cpow_one]
  have ha_cube : a ^ 3 = w ^ ((3 / 2 : ℝ) : ℂ) := by
    calc a ^ 3 = w ^ (1 : ℂ) * w ^ ((1 / 2 : ℝ) : ℂ) := by
          rw [show a ^ 3 = a ^ 2 * a by ring, ha_sq, Complex.cpow_one]
      _ = w ^ ((3 / 2 : ℝ) : ℂ) := by
          rw [← Complex.cpow_add _ _ hw_ne]; congr 1; push_cast; norm_num
  have ha_nsq : ‖a‖ ^ 2 = ‖w‖ := by rw [← norm_pow, ha_sq]
  have ha_norm : ‖a‖ = Real.sqrt ‖w‖ := by rw [← ha_nsq, Real.sqrt_sq (norm_nonneg a)]
  have ha_re_nn : 0 ≤ a.re := by
    dsimp [a]; rw [Complex.cpow_def_of_ne_zero hw_ne, Complex.exp_re,
      show (Complex.log w * ((1 / 2 : ℝ) : ℂ)).im = w.arg / 2 by simp [Complex.log_im]; ring]
    exact mul_nonneg (Real.exp_pos _).le (Real.cos_nonneg_of_mem_Icc
      ⟨by linarith [Complex.neg_pi_lt_arg w], by linarith [Complex.arg_le_pi w]⟩)
  have hw_re : w.re = a.re ^ 2 - a.im ^ 2 := by rw [← ha_sq, sq, Complex.mul_re]; ring
  have ha_re_pos : 0 < a.re := by nlinarith [sq_nonneg a.im]
  have ha_im_le : |a.im| ≤ a.re := abs_le.mpr ⟨by nlinarith, by nlinarith⟩
  have ha_cone : (Real.sqrt 2 / 2) * ‖a‖ ≤ a.re := by
    have hnorm_re_im : ‖a‖ ^ 2 = a.re ^ 2 + a.im ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    have hsq_le : ((Real.sqrt 2 / 2) * ‖a‖) ^ 2 ≤ a.re ^ 2 := by
      rw [mul_pow, div_pow, Real.sq_sqrt zero_le_two, hnorm_re_im]; nlinarith
    nlinarith [Real.sqrt_nonneg 2, norm_nonneg a]
  exact ⟨ha_sq, ha_cube, ha_nsq, ha_norm, ha_re_pos, ha_im_le, ha_cone⟩

private lemma cubic_factor_norm_ge {a b : ℂ} (ha_im : |a.im| ≤ a.re) (hb_im : |b.im| ≤ b.re)
    (ha_re : (Real.sqrt 2 / 2) * ‖a‖ ≤ a.re) (hb_re : (Real.sqrt 2 / 2) * ‖b‖ ≤ b.re)
    (hab : 0 < ‖a‖ + ‖b‖) :
    (Real.sqrt 2 / 4) * (‖a‖ ^ 2 + ‖b‖ ^ 2) ≤ ‖a ^ 2 + a * b + b ^ 2‖ := by
  have hid : ((a ^ 2 + a * b + b ^ 2) * starRingEnd ℂ (a + b)).re =
      a.re * (a.re ^ 2 + a.im ^ 2) + b.re * (b.re ^ 2 + b.im ^ 2) +
        2 * (a.re + b.re) * (a.re * b.re + a.im * b.im) := by simp [sq]; ring
  have ha_nn : 0 ≤ a.re := (abs_nonneg a.im).trans ha_im
  have hb_nn : 0 ≤ b.re := (abs_nonneg b.im).trans hb_im
  have hdot : 0 ≤ a.re * b.re + a.im * b.im := by
    have h1 : |a.im * b.im| ≤ a.re * b.re := by
      rw [abs_mul]; exact mul_le_mul ha_im hb_im (abs_nonneg _) ha_nn
    linarith [(abs_le.mp h1).1]
  have ha_nsq : a.re ^ 2 + a.im ^ 2 = ‖a‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  have hb_nsq : b.re ^ 2 + b.im ^ 2 = ‖b‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  have hcub : (1 / 2) * (‖a‖ + ‖b‖) * (‖a‖ ^ 2 + ‖b‖ ^ 2) ≤ ‖a‖ ^ 3 + ‖b‖ ^ 3 := by
    nlinarith [sq_nonneg (‖a‖ - ‖b‖), norm_nonneg a, norm_nonneg b]
  have ha_cub : (Real.sqrt 2 / 2) * ‖a‖ ^ 3 ≤ a.re * ‖a‖ ^ 2 := by
    simpa [pow_succ, mul_assoc] using mul_le_mul_of_nonneg_right ha_re (sq_nonneg ‖a‖)
  have hb_cub : (Real.sqrt 2 / 2) * ‖b‖ ^ 3 ≤ b.re * ‖b‖ ^ 2 := by
    simpa [pow_succ, mul_assoc] using mul_le_mul_of_nonneg_right hb_re (sq_nonneg ‖b‖)
  have hre_low : (Real.sqrt 2 / 4) * (‖a‖ + ‖b‖) * (‖a‖ ^ 2 + ‖b‖ ^ 2) ≤
      ((a ^ 2 + a * b + b ^ 2) * starRingEnd ℂ (a + b)).re := by
    rw [hid, ha_nsq, hb_nsq]
    have hmix : 0 ≤ 2 * (a.re + b.re) * (a.re * b.re + a.im * b.im) :=
      mul_nonneg (by linarith) hdot
    have hsum_cub : (Real.sqrt 2 / 4) * (‖a‖ + ‖b‖) * (‖a‖ ^ 2 + ‖b‖ ^ 2) ≤
        (Real.sqrt 2 / 2) * (‖a‖ ^ 3 + ‖b‖ ^ 3) := by
      rw [show (Real.sqrt 2 / 4) * (‖a‖ + ‖b‖) * (‖a‖ ^ 2 + ‖b‖ ^ 2) =
        (Real.sqrt 2 / 2) * ((1 / 2) * (‖a‖ + ‖b‖) * (‖a‖ ^ 2 + ‖b‖ ^ 2)) by ring]
      exact mul_le_mul_of_nonneg_left hcub (by positivity)
    linarith
  have hre_up : ((a ^ 2 + a * b + b ^ 2) * starRingEnd ℂ (a + b)).re ≤
      ‖a ^ 2 + a * b + b ^ 2‖ * (‖a‖ + ‖b‖) := (Complex.re_le_norm _).trans <| by
    rw [norm_mul, Complex.norm_conj]
    exact mul_le_mul_of_nonneg_left (norm_add_le a b) (by positivity)
  exact le_of_mul_le_mul_right (by linarith) hab

private lemma hasDerivAt_sectorPowerMap {Z : ℂ} (hre : 0 < (1 + Z).re) :
    HasDerivAt sectorPowerMap (sectorPowerDeriv Z) Z := by
  rw [sectorPowerMap_def, sectorPowerDeriv_apply]
  refine (((hasDerivAt_id Z).const_add (1 : ℂ)).cpow_const (c := ((3 / 2 : ℝ) : ℂ))
    (Complex.mem_slitPlane_iff.mpr (Or.inl hre))).congr_deriv ?_
  rw [id_eq, show ((3 / 2 : ℝ) : ℂ) - 1 = ((1 / 2 : ℝ) : ℂ) by push_cast; norm_num,
    show ((3 / 2 : ℝ) : ℂ) = (3 / 2 : ℂ) by push_cast; norm_num, mul_one]

/-- `sectorPowerMap` is continuous on `closedBall 0 1`, complex differentiable on `ball 0 1`, and
injective on `closedBall 0 1`. -/
theorem sectorPowerMap_conformal_props :
    ContinuousOn sectorPowerMap (closedBall (0 : ℂ) 1) ∧
      DifferentiableOn ℂ sectorPowerMap (ball (0 : ℂ) 1) ∧
      Set.InjOn sectorPowerMap (closedBall (0 : ℂ) 1) := by
  refine ⟨fun Z hZ ↦ ?_, fun Z hZ ↦ ?_, fun Z₁ hZ₁ Z₂ hZ₂ heq ↦ ?_⟩
  · rw [sectorPowerMap_def]
    exact ((Complex.continuousAt_cpow_const_of_re_pos
      (Or.inl (one_add_re_nonneg_of_mem_closedBall hZ)) (by simp)).comp
      (continuousAt_const.add continuousAt_id)).continuousWithinAt
  · exact (hasDerivAt_sectorPowerMap (one_add_re_pos_of_mem_closedBall_ne_neg_one
      (ball_subset_closedBall hZ) (by rintro rfl; simp at hZ))
      ).differentiableAt.differentiableWithinAt
  · have hzero : ∀ Z ∈ closedBall (0 : ℂ) 1, sectorPowerMap Z = 0 ↔ Z = -1 := fun Z hZ ↦
      ⟨fun hz0 ↦ by
        by_contra hne
        have hp := cpow_half_props (one_add_re_pos_of_mem_closedBall_ne_neg_one hZ hne)
        have ha0 : (1 + Z) ^ ((1 / 2 : ℝ) : ℂ) = 0 := by simpa using hp.2.1.trans hz0
        have hre0 : ((1 + Z) ^ ((1 / 2 : ℝ) : ℂ)).re = 0 := by rw [ha0, Complex.zero_re]
        linarith [hp.2.2.2.2.1],
       by
        rintro rfl; rw [sectorPowerMap_apply, add_neg_cancel]
        exact Complex.zero_cpow (by norm_num)⟩
    by_cases h₁ : Z₁ = -1
    · subst h₁; exact ((hzero Z₂ hZ₂).mp (heq.symm.trans ((hzero (-1) hZ₁).mpr rfl))).symm
    · have h₂ : Z₂ ≠ -1 := fun h₂ ↦ h₁ ((hzero Z₁ hZ₁).mp (heq.trans ((hzero Z₂ hZ₂).mpr h₂)))
      have hp₁ := cpow_half_props (one_add_re_pos_of_mem_closedBall_ne_neg_one hZ₁ h₁)
      have hp₂ := cpow_half_props (one_add_re_pos_of_mem_closedBall_ne_neg_one hZ₂ h₂)
      set a := (1 + Z₁) ^ ((1 / 2 : ℝ) : ℂ); set b := (1 + Z₂) ^ ((1 / 2 : ℝ) : ℂ)
      have hfac : (a - b) * (a ^ 2 + a * b + b ^ 2) = 0 := by
        linear_combination hp₁.2.1.trans (heq.trans hp₂.2.1.symm)
      have ha_pos : 0 < ‖a‖ := by
        rw [hp₁.2.2.2.1]; exact Real.sqrt_pos.mpr (norm_pos_iff.mpr fun h0 ↦ by
          have := one_add_re_pos_of_mem_closedBall_ne_neg_one hZ₁ h₁; simp [h0] at this)
      have hquad_pos : 0 < ‖a ^ 2 + a * b + b ^ 2‖ := lt_of_lt_of_le
        (by positivity : 0 < (Real.sqrt 2 / 4) * (‖a‖ ^ 2 + ‖b‖ ^ 2))
        (cubic_factor_norm_ge hp₁.2.2.2.2.2.1 hp₂.2.2.2.2.2.1
          hp₁.2.2.2.2.2.2 hp₂.2.2.2.2.2.2 (by linarith [norm_nonneg b]))
      have hab_eq : a = b :=
        sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_right (norm_pos_iff.mp hquad_pos))
      exact add_left_cancel (hp₁.1.symm.trans ((congrArg (· ^ 2) hab_eq).trans hp₂.1))

/-- The conformal image `sectorPowerMap '' ball 0 1` is an open planar domain, and its topological
frontier coincides with `sectorPowerMap '' sphere 0 1` (containing the corner `0 = σ(-1)`). -/
theorem frontier_image_sectorPowerMap_ball :
    IsOpen (sectorPowerMap '' ball (0 : ℂ) 1) ∧
      frontier (sectorPowerMap '' ball (0 : ℂ) 1) = sectorPowerMap '' sphere (0 : ℂ) 1 := by
  obtain ⟨hcont, hdiff, hinj⟩ := sectorPowerMap_conformal_props
  have hopen : IsOpen (sectorPowerMap '' ball (0 : ℂ) 1) := by
    rcases (hdiff.analyticOnNhd isOpen_ball).is_constant_or_isOpen
      (convex_ball (0 : ℂ) 1).isPreconnected with ⟨w, hw⟩ | hmap
    · have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := by simp
      have hhalf : (1 / 2 : ℂ) ∈ ball (0 : ℂ) 1 := by norm_num [mem_ball_zero_iff]
      exact absurd (hinj (ball_subset_closedBall h0) (ball_subset_closedBall hhalf)
        ((hw 0 h0).trans (hw (1 / 2) hhalf).symm)) (by norm_num)
    · exact hmap _ Subset.rfl isOpen_ball
  refine ⟨hopen, ?_⟩
  have hclos : closure (sectorPowerMap '' ball (0 : ℂ) 1) =
      sectorPowerMap '' closedBall (0 : ℂ) 1 := by
    refine Subset.antisymm (closure_minimal (image_mono ball_subset_closedBall)
      ((isCompact_closedBall (0 : ℂ) 1).image_of_continuousOn hcont).isClosed) ?_
    rintro _ ⟨Z, hZ, rfl⟩
    exact ((hcont Z hZ).mono ball_subset_closedBall).mem_closure_image
      (by rwa [closure_ball (0 : ℂ) one_ne_zero])
  change closure (sectorPowerMap '' ball (0 : ℂ) 1) \
      interior (sectorPowerMap '' ball (0 : ℂ) 1) = _
  rw [hopen.interior_eq, hclos, ← ball_union_sphere (x := (0 : ℂ)) (ε := 1), image_union]
  ext w; simp only [Set.mem_sdiff, mem_union, mem_image]; refine ⟨?_, ?_⟩
  · rintro ⟨hw | ⟨z, hz_sph, rfl⟩, hnot⟩
    · exact False.elim (hnot hw)
    · exact ⟨z, hz_sph, rfl⟩
  · rintro ⟨z, hz_sph, rfl⟩
    refine ⟨Or.inr ⟨z, hz_sph, rfl⟩, fun ⟨u, hu_ball, heq⟩ ↦ ?_⟩
    rw [hinj (ball_subset_closedBall hu_ball) (sphere_subset_closedBall hz_sph) heq] at hu_ball
    linarith [mem_ball_zero_iff.mp hu_ball, mem_sphere_zero_iff_norm.mp hz_sph]

/-- On `closedBall 0 1 \ {-1}`, `Complex.derivExt sectorPowerMap sectorPowerDeriv` agrees
identically with `sectorPowerDeriv`. -/
theorem derivExt_sectorPowerMap_eq {Z : ℂ}
    (hZ : Z ∈ closedBall (0 : ℂ) 1 \ cornerSet (fun _ : Fin 1 ↦ (-1 : ℂ))) :
    Complex.derivExt sectorPowerMap sectorPowerDeriv Z = sectorPowerDeriv Z := by
  by_cases hball : Z ∈ ball (0 : ℂ) 1
  · rw [Complex.derivExt_of_mem_ball hball]
    exact (hasDerivAt_sectorPowerMap (one_add_re_pos_of_mem_closedBall_ne_neg_one hZ.1
      fun h ↦ hZ.2 ⟨0, h.symm⟩)).deriv
  · exact Complex.derivExt_of_notMem_ball hball

/-- Condition (a) (`\eqref{InEqTilConDeCorP}`) for `sectorPowerMap` with exponent `β 0 = 1 / 2`
and constant `3 / 2`. -/
theorem norm_derivExt_sectorPowerMap_le {Z : ℂ}
    (hZ : Z ∈ closedBall (0 : ℂ) 1 \ cornerSet (fun _ : Fin 1 ↦ (-1 : ℂ))) :
    ‖Complex.derivExt sectorPowerMap sectorPowerDeriv Z‖ ≤
      (3 / 2 : ℝ) * ∏ j : Fin 1, ‖Z - (fun _ : Fin 1 ↦ (-1 : ℂ)) j‖ ^ (1 / 2 : ℝ) := by
  have hp := cpow_half_props
    (one_add_re_pos_of_mem_closedBall_ne_neg_one hZ.1 fun h ↦ hZ.2 ⟨0, h.symm⟩)
  rw [derivExt_sectorPowerMap_eq hZ, sectorPowerDeriv_apply, norm_mul,
    show ‖(3 / 2 : ℂ)‖ = (3 / 2 : ℝ) by norm_num, hp.2.2.2.1, Fin.prod_univ_one,
    Real.sqrt_eq_rpow, show 1 + Z = Z - (-1 : ℂ) by ring]

/-- Condition (b) (`\eqref{IneQLow}`) for `sectorPowerMap`: global lower bound with `β 0 = 1 / 2`
and constant `1 / 4` for all distinct `S, Z ∈ closedBall 0 1 \ {-1}`. -/
theorem norm_conformalQuot_sectorPowerMap_ge {S Z : ℂ}
    (hS : S ∈ closedBall (0 : ℂ) 1 \ cornerSet (fun _ : Fin 1 ↦ (-1 : ℂ)))
    (hZ : Z ∈ closedBall (0 : ℂ) 1 \ cornerSet (fun _ : Fin 1 ↦ (-1 : ℂ))) (hSZ : S ≠ Z) :
    (1 / 4 : ℝ) * (‖S - (-1 : ℂ)‖ + ‖Z - (-1 : ℂ)‖) ^ (1 / 2 : ℝ) ≤
      ‖conformalQuot sectorPowerMap S Z‖ := by
  have hSne : S ≠ -1 := fun h ↦ hS.2 ⟨0, h.symm⟩
  have hZne : Z ≠ -1 := fun h ↦ hZ.2 ⟨0, h.symm⟩
  have hpS := cpow_half_props (one_add_re_pos_of_mem_closedBall_ne_neg_one hS.1 hSne)
  have hpZ := cpow_half_props (one_add_re_pos_of_mem_closedBall_ne_neg_one hZ.1 hZne)
  set a := (1 + S) ^ ((1 / 2 : ℝ) : ℂ); set b := (1 + Z) ^ ((1 / 2 : ℝ) : ℂ)
  have hab_ne : a ≠ b := fun heq ↦ hSZ (add_left_cancel
    (hpS.1.symm.trans ((congrArg (· ^ 2) heq).trans hpZ.1)))
  have ha_pos : 0 < ‖a‖ := by
    rw [hpS.2.2.2.1]; exact Real.sqrt_pos.mpr (norm_pos_iff.mpr fun h0 ↦ by
      have := one_add_re_pos_of_mem_closedBall_ne_neg_one hS.1 hSne; simp [h0] at this)
  have hab_sum_pos : 0 < ‖a + b‖ := lt_of_lt_of_le
    (by simp only [Complex.add_re]; linarith [hpS.2.2.2.2.1, hpZ.2.2.2.2.1])
    (Complex.re_le_norm (a + b))
  have hquot_eq : conformalQuot sectorPowerMap S Z = (a ^ 2 + a * b + b ^ 2) / (a + b) := by
    rw [conformalQuot_apply, sectorPowerMap_apply, sectorPowerMap_apply, ← hpS.2.1, ← hpZ.2.1,
      show S - Z = a ^ 2 - b ^ 2 by rw [hpS.1, hpZ.1]; ring,
      show a ^ 3 - b ^ 3 = (a - b) * (a ^ 2 + a * b + b ^ 2) by ring,
      show a ^ 2 - b ^ 2 = (a - b) * (a + b) by ring,
      mul_div_mul_left _ _ (sub_ne_zero.mpr hab_ne)]
  have hnum_low := cubic_factor_norm_ge hpS.2.2.2.2.2.1 hpZ.2.2.2.2.2.1
    hpS.2.2.2.2.2.2 hpZ.2.2.2.2.2.2 (by linarith [norm_nonneg b])
  let D : ℝ := ‖S - (-1 : ℂ)‖ + ‖Z - (-1 : ℂ)‖
  have hD_eq : ‖a‖ ^ 2 + ‖b‖ ^ 2 = D := by
    rw [hpS.2.2.1, hpZ.2.2.1, show 1 + S = S - (-1 : ℂ) by ring, show 1 + Z = Z - (-1 : ℂ) by ring]
  have hD_pos : 0 < D := by rw [← hD_eq]; positivity
  have hden_up : ‖a + b‖ ≤ Real.sqrt 2 * Real.sqrt D := by
    refine (norm_add_le a b).trans (le_of_sq_le_sq ?_ (by positivity))
    rw [mul_pow, Real.sq_sqrt zero_le_two, Real.sq_sqrt hD_pos.le, ← hD_eq]
    nlinarith [sq_nonneg (‖a‖ - ‖b‖)]
  rw [hquot_eq, norm_div, ← Real.sqrt_eq_rpow,
    ← (show ((Real.sqrt 2 / 4) * D) / (Real.sqrt 2 * Real.sqrt D) = (1 / 4 : ℝ) * Real.sqrt D by
      rw [div_eq_iff (by positivity)]
      linear_combination -(Real.sqrt 2 / 4) * Real.mul_self_sqrt hD_pos.le)]
  exact div_le_div₀ (norm_nonneg _) (hD_eq ▸ hnum_low) hab_sum_pos hden_up

/-- Local derivative modulus estimate (`\eqref{ots-SiDerLoc1}` and `\eqref{ots-SiDerLoc}`) for
`sectorPowerMap` with `ω₁ = ω₁' = sqrtCapModulus`, exponent `β 0 = 1 / 2`, and constant `3`. -/
theorem norm_derivExt_sectorPowerMap_sub_le {Z₀ Z : ℂ}
    (hZ₀ : Z₀ ∈ sphere (0 : ℂ) 1 \ cornerSet (fun _ : Fin 1 ↦ (-1 : ℂ)))
    (hZ : Z ∈ closedDiskAt (closedBall (0 : ℂ) 1)
      (mathcalR (fun _ : Fin 1 ↦ (-1 : ℂ)) Z₀ / 2) Z₀) :
    ‖Complex.derivExt sectorPowerMap sectorPowerDeriv Z -
        Complex.derivExt sectorPowerMap sectorPowerDeriv Z₀‖ ≤
      3 * (sqrtCapModulus ‖Z - Z₀‖ /
          sqrtCapModulus (mathcalR (fun _ : Fin 1 ↦ (-1 : ℂ)) Z₀ / 2)) *
        ∏ j : Fin 1, ‖Z - (fun _ : Fin 1 ↦ (-1 : ℂ)) j‖ ^ (1 / 2 : ℝ) := by
  let X : Fin 1 → ℂ := fun _ ↦ -1
  have hZ₀_ne : Z₀ ≠ -1 := fun h ↦ hZ₀.2 ⟨0, h.symm⟩
  have hR_eq : mathcalR X Z₀ = ‖1 + Z₀‖ := by
    refine le_antisymm
      (by simpa [X, sub_neg_eq_add, add_comm] using mathcalR_le_norm_sub X Z₀ 0) ?_
    by_contra! hlt
    exact (lt_mathcalR_of_mem_sdiff_cornerNbhd zero_lt_one (E := univ) (r := mathcalR X Z₀)
      ⟨mem_univ Z₀, fun hmem ↦ by
        obtain ⟨k, _, hk⟩ := mem_cornerNbhd_iff.mp hmem
        rw [Fin.eq_zero k, show Z₀ - X 0 = 1 + Z₀ by dsimp [X]; ring] at hk; linarith⟩).false
  have h1Z₀_pos : 0 < ‖1 + Z₀‖ := norm_pos_iff.mpr fun h0 ↦ by
    have := one_add_re_pos_of_mem_closedBall_ne_neg_one (sphere_subset_closedBall hZ₀.1) hZ₀_ne
    simp [h0] at this
  have h1Z₀_le_2 : ‖1 + Z₀‖ ≤ 2 :=
    (norm_add_le 1 Z₀).trans (by norm_num [mem_sphere_zero_iff_norm.mp hZ₀.1])
  have hdist_le : ‖Z - Z₀‖ ≤ ‖1 + Z₀‖ / 2 := hR_eq ▸ hZ.2
  have h1Z_ge : ‖1 + Z₀‖ / 2 ≤ ‖1 + Z‖ := by
    have htri : ‖1 + Z₀‖ ≤ ‖1 + Z‖ + ‖Z - Z₀‖ := by
      rw [show (1 : ℂ) + Z₀ = (1 + Z) - (Z - Z₀) by ring]; exact norm_sub_le _ _
    linarith
  have hZ_ne : Z ≠ -1 := by rintro rfl; simp at h1Z_ge; linarith
  have hZ_sdiff : Z ∈ closedBall (0 : ℂ) 1 \ cornerSet X := ⟨hZ.1, fun ⟨_, hk⟩ ↦ hZ_ne hk.symm⟩
  have hZ₀_sdiff : Z₀ ∈ closedBall (0 : ℂ) 1 \ cornerSet X :=
    ⟨sphere_subset_closedBall hZ₀.1, hZ₀.2⟩
  rw [derivExt_sectorPowerMap_eq hZ_sdiff, derivExt_sectorPowerMap_eq hZ₀_sdiff,
    sectorPowerDeriv_apply, sectorPowerDeriv_apply]
  have hp := cpow_half_props (one_add_re_pos_of_mem_closedBall_ne_neg_one hZ.1 hZ_ne)
  have hp₀ := cpow_half_props (one_add_re_pos_of_mem_closedBall_ne_neg_one hZ₀_sdiff.1 hZ₀_ne)
  set a := (1 + Z) ^ ((1 / 2 : ℝ) : ℂ); set a₀ := (1 + Z₀) ^ ((1 / 2 : ℝ) : ℂ)
  have hmod_den : sqrtCapModulus (mathcalR X Z₀ / 2) = Real.sqrt (‖1 + Z₀‖ / 2) := by
    rw [hR_eq, sqrtCapModulus_apply, min_eq_left (by linarith)]
  have hmod_den_pos : 0 < sqrtCapModulus (mathcalR X Z₀ / 2) :=
    sqrtCapModulus_pos (by rw [hR_eq]; positivity)
  have ha_sum_ge : sqrtCapModulus (mathcalR X Z₀ / 2) ≤ ‖a + a₀‖ := by
    rw [hmod_den]
    have h1 : Real.sqrt (‖1 + Z₀‖ / 2) = (Real.sqrt 2 / 2) * ‖a₀‖ := by
      rw [hp₀.2.2.2.1]; symm
      rw [← Real.sqrt_sq (by positivity : 0 ≤ (Real.sqrt 2 / 2) * Real.sqrt ‖1 + Z₀‖)]
      congr 1; rw [mul_pow, div_pow, Real.sq_sqrt zero_le_two, Real.sq_sqrt h1Z₀_pos.le]; ring
    have hre : (Real.sqrt 2 / 2) * ‖a₀‖ ≤ (a + a₀).re := by
      simp only [Complex.add_re]; linarith [hp.2.2.2.2.1, hp₀.2.2.2.2.2.2]
    exact (h1 ▸ hre).trans (Complex.re_le_norm (a + a₀))
  have ha_sum_pos : 0 < ‖a + a₀‖ := lt_of_lt_of_le hmod_den_pos ha_sum_ge
  have hdiff_eq : (3 / 2 : ℂ) * a - (3 / 2 : ℂ) * a₀ = (3 / 2 : ℂ) * ((Z - Z₀) / (a + a₀)) := by
    have hsq_sub : (a - a₀) * (a + a₀) = Z - Z₀ := by linear_combination hp.1 - hp₀.1
    rw [← mul_sub, eq_div_of_mul_eq (norm_pos_iff.mp ha_sum_pos) hsq_sub]
  rw [hdiff_eq, norm_mul, show ‖(3 / 2 : ℂ)‖ = (3 / 2 : ℝ) by norm_num, norm_div,
    Fin.prod_univ_one, ← Real.sqrt_eq_rpow, show Z - (-1 : ℂ) = 1 + Z by ring,
    show sqrtCapModulus ‖Z - Z₀‖ = Real.sqrt ‖Z - Z₀‖ by
      rw [sqrtCapModulus_apply, min_eq_left (by linarith)] ]
  have hnum_split : ‖Z - Z₀‖ ≤ Real.sqrt ‖Z - Z₀‖ * Real.sqrt ‖1 + Z‖ := by
    calc ‖Z - Z₀‖ = Real.sqrt ‖Z - Z₀‖ * Real.sqrt ‖Z - Z₀‖ :=
          (Real.mul_self_sqrt (norm_nonneg _)).symm
      _ ≤ Real.sqrt ‖Z - Z₀‖ * Real.sqrt ‖1 + Z‖ :=
          mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hdist_le.trans h1Z_ge))
            (Real.sqrt_nonneg _)
  have hquot_le : ‖Z - Z₀‖ / ‖a + a₀‖ ≤
      (Real.sqrt ‖Z - Z₀‖ / sqrtCapModulus (mathcalR X Z₀ / 2)) * Real.sqrt ‖1 + Z‖ := by
    rw [div_mul_eq_mul_div]
    exact div_le_div₀ (by positivity) hnum_split hmod_den_pos ha_sum_ge
  have hnn : 0 ≤ (Real.sqrt ‖Z - Z₀‖ / sqrtCapModulus (mathcalR X Z₀ / 2)) *
      Real.sqrt ‖1 + Z‖ := by positivity
  linarith [mul_le_mul_of_nonneg_left hquot_le (by positivity : (0 : ℝ) ≤ 3 / 2)]

private lemma closedDiskAt_sphere_union_segment_subset {Z₀ : ℂ} (hZ₀ : Z₀ ∈ sphere (0 : ℂ) 1)
    (r : ℝ) : closedDiskAt (sphere (0 : ℂ) 1 ∪ segment ℝ (0 : ℂ) Z₀) r Z₀ ⊆
      closedDiskAt (closedBall (0 : ℂ) 1) r Z₀ := by
  rintro Z ⟨hsph | hseg, hZ_dist⟩
  · exact ⟨sphere_subset_closedBall hsph, hZ_dist⟩
  · rw [segment_eq_image] at hseg; obtain ⟨t, ht, rfl⟩ := hseg; dsimp only; refine ⟨?_, hZ_dist⟩
    rw [mem_closedBall_zero_iff, smul_zero, zero_add, norm_smul, Real.norm_of_nonneg ht.1,
      mem_sphere_zero_iff_norm.mp hZ₀, mul_one]; exact ht.2

/-- **Genuine Re-Entrant Corner Domain Witness**: on the conformal domain
`D = sectorPowerMap '' ball 0 1` with re-entrant `3π / 2`-corner at `zCorner 0 = 0 = σ(-1)`
(corner preimage `X 0 = -1`, genuine non-zero conformal exponent `β 0 = 1 / 2`, cutoff
`r₀ = 1 / 8`, modulus `ω₁ = ω₁' = sqrtCapModulus`, boundary gradient data `u₁ z = 2 * z.re`,
`u₃ z = 2 * z.im`, and growth exponent `α 0 = 1 / 3`), all standing and local hypotheses of
Sections 1–2, Section 3.2, Lemma 10, Lemma 11, and Theorem 1 hold jointly, and `z ↦ ‖z‖ ^ 2`
and `ζ ↦ (2 : ℝ) • ζ` inhabit `IsBiharmonicBVP` and `IsOneThreeProblem` on `D`. -/
theorem sectorPower_satisfies_hypotheses :
    let X : Fin 1 → ℂ := fun _ ↦ -1; let zCorner : Fin 1 → ℂ := fun _ ↦ 0
    let β : Fin 1 → ℝ := fun _ ↦ 1 / 2; let α : Fin 1 → ℝ := fun _ ↦ 1 / 3
    let r₀ : ℝ := 1 / 8; let D : Set ℂ := sectorPowerMap '' ball (0 : ℂ) 1
    let u₁ : ℂ → ℝ := fun z ↦ 2 * z.re; let u₃ : ℂ → ℝ := fun z ↦ 2 * z.im
    (∀ j, X j ∈ sphere (0 : ℂ) 1) ∧ Function.Injective X ∧ (∀ j, zCorner j = sectorPowerMap (X j)) ∧
    frontier D = sectorPowerMap '' sphere (0 : ℂ) 1 ∧ (∀ j, zCorner j ∈ frontier D) ∧
    0 < r₀ ∧ r₀ < mathcalR0 X / 4 ∧ (∀ j, β j ∈ Ioc (-1 : ℝ) 1) ∧ β 0 = 1 / 2 ∧
    (∀ j, α j ∈ Ioo (0 : ℝ) 1) ∧ (∀ j, (β j + 1) * α j ∈ Ioo (0 : ℝ) 1) ∧
    ContinuousOn sectorPowerMap (closedBall (0 : ℂ) 1) ∧
    DifferentiableOn ℂ sectorPowerMap (ball (0 : ℂ) 1) ∧
    Set.InjOn sectorPowerMap (closedBall (0 : ℂ) 1) ∧
    (∀ T ∈ sphere (0 : ℂ) 1 \ cornerSet X,
      HasDerivWithinAt sectorPowerMap (sectorPowerDeriv T) (sphere (0 : ℂ) 1 \ cornerSet X) T) ∧
    ContinuousOn sectorPowerDeriv (sphere (0 : ℂ) 1 \ cornerSet X) ∧
    (∀ T ∈ sphere (0 : ℂ) 1 \ cornerSet X, sectorPowerDeriv T ≠ 0) ∧
    Tendsto (fun Z ↦ ‖Complex.derivExt sectorPowerMap sectorPowerDeriv Z‖)
      (𝓝[closedBall (0 : ℂ) 1 \ cornerSet X] (-1)) (𝓝 0) ∧
    (∀ Z ∈ closedBall (0 : ℂ) 1 \ cornerSet X,
      ‖Complex.derivExt sectorPowerMap sectorPowerDeriv Z‖ ≤
        (3 / 2 : ℝ) * ∏ j, ‖Z - X j‖ ^ (β j)) ∧
    (∀ η > 0, 0 < sqrtCapModulus η) ∧ MonotoneOn sqrtCapModulus (Ioi 0) ∧
    IsSubadditiveOnPos sqrtCapModulus ∧ BddAbove (sqrtCapModulus '' Ioi 0) ∧
    Tendsto sqrtCapModulus (𝓝[>] 0) (𝓝 0) ∧
    IntervalIntegrable (fun η ↦ sqrtCapModulus η / η) volume 0 2 ∧
    (∀ ε ∈ Ioo 0 (r₀ / 2), ∫ η in (0 : ℝ)..ε, sqrtCapModulus η / η < 3 * sqrtCapModulus ε) ∧
    (∀ Z₀ ∈ cornerNbhd (sphere (0 : ℂ) 1) r₀ X \ cornerSet X,
      ∀ Z ∈ closedDiskAt (sphere (0 : ℂ) 1 ∪ segment ℝ (0 : ℂ) Z₀) (mathcalR X Z₀ / 2) Z₀,
        ‖Complex.derivExt sectorPowerMap sectorPowerDeriv Z -
            Complex.derivExt sectorPowerMap sectorPowerDeriv Z₀‖ ≤
          3 * (sqrtCapModulus ‖Z - Z₀‖ / sqrtCapModulus (mathcalR X Z₀ / 2)) *
            ∏ j, ‖Z - X j‖ ^ (β j)) ∧
    (∀ Z₀ ∈ sphere (0 : ℂ) 1 \ cornerNbhd (sphere (0 : ℂ) 1) r₀ X,
      ∀ Z ∈ closedDiskAt (sphere (0 : ℂ) 1 ∪ segment ℝ (0 : ℂ) Z₀) (mathcalR X Z₀ / 2) Z₀,
        ‖Complex.derivExt sectorPowerMap sectorPowerDeriv Z -
            Complex.derivExt sectorPowerMap sectorPowerDeriv Z₀‖ ≤
          3 * (sqrtCapModulus ‖Z - Z₀‖ / sqrtCapModulus (mathcalR X Z₀ / 2)) *
            ∏ j, ‖Z - X j‖ ^ (β j)) ∧
    (∀ j : Fin 1, ∀ Z ∈ closedDiskAt (closedBall (0 : ℂ) 1) r₀ (X j) \ cornerSet X,
      ∀ S ∈ closedDiskAt (sphere (0 : ℂ) 1) (2 * r₀) (X j) \ cornerSet X, S ≠ Z →
        (1 / 4 : ℝ) * (‖S - X j‖ + ‖Z - X j‖) ^ (β j) ≤ ‖conformalQuot sectorPowerMap S Z‖) ∧
    ContinuousOn u₁ (frontier D \ Set.range zCorner) ∧
    ContinuousOn u₃ (frontier D \ Set.range zCorner) ∧
    (∃ C > 0, ∀ z ∈ frontier D \ Set.range zCorner,
      |u₁ z| ≤ C * ∏ j, ‖z - zCorner j‖ ^ (-(α j)) ∧
      |u₃ z| ≤ C * ∏ j, ‖z - zCorner j‖ ^ (-(α j))) ∧
    IsOneThreeProblem D zCorner u₁ u₃ α (fun ζ ↦ (2 : ℝ) • ζ) ∧
    IsBiharmonicBVP D zCorner u₁ u₃ α (fun z ↦ ‖z‖ ^ 2) := by
  intro X zCorner β α r₀ D u₁ u₃
  obtain ⟨hcont, hdiff, hinj⟩ := sectorPowerMap_conformal_props
  obtain ⟨hD_open, hD_front⟩ := frontier_image_sectorPowerMap_ball
  have hX_sph : ∀ j, X j ∈ sphere (0 : ℂ) 1 := fun _ ↦ by simp [X]
  have hzC_eq : ∀ j, zCorner j = sectorPowerMap (X j) := fun _ ↦ by
    dsimp [zCorner, X]; rw [sectorPowerMap_apply, add_neg_cancel, Complex.zero_cpow (by norm_num)]
  have hR0 : mathcalR0 X = 1 := mathcalR0_of_le_one X le_rfl
  have hderiv_sph : ∀ T ∈ sphere (0 : ℂ) 1 \ cornerSet X,
      HasDerivWithinAt sectorPowerMap (sectorPowerDeriv T) (sphere (0 : ℂ) 1 \ cornerSet X) T :=
    fun T hT ↦ (hasDerivAt_sectorPowerMap (one_add_re_pos_of_mem_closedBall_ne_neg_one
      (sphere_subset_closedBall hT.1) fun h ↦ hT.2 ⟨0, h.symm⟩)).hasDerivWithinAt
  have hcont_deriv : ContinuousOn sectorPowerDeriv (sphere (0 : ℂ) 1 \ cornerSet X) := by
    rw [sectorPowerDeriv_def]
    exact continuousOn_const.mul ((continuousOn_const.add continuousOn_id).cpow_const fun T hT ↦
      Complex.mem_slitPlane_iff.mpr (Or.inl (one_add_re_pos_of_mem_closedBall_ne_neg_one
        (sphere_subset_closedBall hT.1) fun h ↦ hT.2 ⟨0, h.symm⟩)))
  have hne_deriv : ∀ T ∈ sphere (0 : ℂ) 1 \ cornerSet X, sectorPowerDeriv T ≠ 0 := fun T hT ↦ by
    have hp := cpow_half_props (one_add_re_pos_of_mem_closedBall_ne_neg_one
      (sphere_subset_closedBall hT.1) fun h ↦ hT.2 ⟨0, h.symm⟩)
    rw [sectorPowerDeriv_apply]; refine mul_ne_zero (by norm_num) fun ha0 ↦ ?_
    have hre0 : ((1 + T) ^ ((1 / 2 : ℝ) : ℂ)).re = 0 := by rw [ha0, Complex.zero_re]
    linarith [hp.2.2.2.2.1]
  have htend_zero : Tendsto (fun Z ↦ ‖Complex.derivExt sectorPowerMap sectorPowerDeriv Z‖)
      (𝓝[closedBall (0 : ℂ) 1 \ cornerSet X] (-1)) (𝓝 0) := by
    have hc : ContinuousAt (fun Z : ℂ ↦ (3 / 2 : ℝ) * ‖Z - (-1 : ℂ)‖ ^ (1 / 2 : ℝ)) (-1) :=
      continuousAt_const.mul
        (((continuousAt_id.sub continuousAt_const).norm).rpow_const (Or.inr (by positivity)))
    refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
      (by simpa using hc.tendsto.mono_left nhdsWithin_le_nhds)
    filter_upwards [self_mem_nhdsWithin] with Z hZ
    simpa [Fin.prod_univ_one] using norm_derivExt_sectorPowerMap_le hZ
  have hD_bdd : ∀ z ∈ closure D, ‖z‖ ≤ 8 := by
    refine fun z hz ↦ mem_closedBall_zero_iff.mp (closure_minimal ?_ isClosed_closedBall hz)
    rintro _ ⟨Z, hZ, rfl⟩; rw [mem_closedBall_zero_iff]
    have hp := cpow_half_props (one_add_re_pos_of_mem_closedBall_ne_neg_one
      (ball_subset_closedBall hZ) (by rintro rfl; simp at hZ))
    rw [sectorPowerMap_apply, ← hp.2.1, norm_pow, hp.2.2.2.1]
    have h1Z : ‖1 + Z‖ ≤ 4 := by
      have htri := norm_add_le (1 : ℂ) Z; norm_num at htri; linarith [mem_ball_zero_iff.mp hZ]
    have hs2 : Real.sqrt ‖1 + Z‖ ≤ 2 :=
      (Real.sqrt_le_sqrt h1Z).trans (Real.sqrt_le_iff.mpr ⟨by positivity, by norm_num⟩)
    exact (pow_le_pow_left₀ (Real.sqrt_nonneg _) hs2 3).trans (by norm_num)
  have hu_bd : ∃ C > 0, ∀ z ∈ frontier D \ Set.range zCorner,
      |u₁ z| ≤ C * ∏ j, ‖z - zCorner j‖ ^ (-(α j)) ∧
      |u₃ z| ≤ C * ∏ j, ‖z - zCorner j‖ ^ (-(α j)) := by
    refine ⟨16 * (8 : ℝ) ^ (1 / 3 : ℝ), by positivity, fun z hz ↦ ?_⟩
    have hz_norm : ‖z‖ ≤ 8 := hD_bdd z (frontier_subset_closure hz.1)
    have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr fun h0 ↦ hz.2 ⟨0, by dsimp [zCorner]; exact h0.symm⟩
    have h16 : 16 ≤ 16 * (8 : ℝ) ^ (1 / 3 : ℝ) * ‖z‖ ^ (-(1 / 3 : ℝ)) := by
      have hid8 : (8 : ℝ) ^ (1 / 3 : ℝ) * (8 : ℝ) ^ (-(1 / 3 : ℝ)) = 1 := by
        rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 8), add_neg_cancel, Real.rpow_zero]
      calc (16 : ℝ) = 16 * (8 : ℝ) ^ (1 / 3 : ℝ) * (8 : ℝ) ^ (-(1 / 3 : ℝ)) := by
            rw [mul_assoc, hid8, mul_one]
        _ ≤ 16 * (8 : ℝ) ^ (1 / 3 : ℝ) * ‖z‖ ^ (-(1 / 3 : ℝ)) :=
            mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_nonpos hz_pos hz_norm (by norm_num)) (by positivity)
    rw [show ∏ j, ‖z - zCorner j‖ ^ (-(α j)) = ‖z‖ ^ (-(1 / 3 : ℝ)) by simp [zCorner, α]]
    have hre_bd : |u₁ z| ≤ 16 := by
      dsimp [u₁]; rw [abs_mul, abs_of_pos two_pos]
      linarith [(Complex.abs_re_le_norm z).trans hz_norm]
    have him_bd : |u₃ z| ≤ 16 := by
      dsimp [u₃]; rw [abs_mul, abs_of_pos two_pos]
      linarith [(Complex.abs_im_le_norm z).trans hz_norm]
    exact ⟨hre_bd.trans h16, him_bd.trans h16⟩
  have h13 : IsOneThreeProblem D zCorner u₁ u₃ α (fun ζ ↦ (2 : ℝ) • ζ) := by
    refine ⟨(isMonogenicOn_id _).real_smul 2, fun z₀ _ ↦ ?_, fun j ↦ ?_⟩
    · simp_rw [show ∀ z : ℂ, comp1 ((2 : ℝ) • ofPlane z) = 2 * z.re from
          fun _ ↦ by simp [comp1_def],
        show ∀ z : ℂ, comp3 ((2 : ℝ) • ofPlane z) = 2 * z.im from
          fun _ ↦ by simp [comp3_def]]
      exact ⟨(continuous_const.mul Complex.continuous_re).continuousAt.tendsto.mono_left
          nhdsWithin_le_nhds,
        (continuous_const.mul Complex.continuous_im).continuousAt.tendsto.mono_left
          nhdsWithin_le_nhds⟩
    · refine ⟨2, by norm_num, 1, one_pos, fun z hz hlt ↦ ?_⟩
      have hzj : zCorner j = 0 := rfl
      rw [hzj, sub_zero] at hlt ⊢
      have hpos : 0 < ‖z‖ := norm_pos_iff.mpr fun h0 ↦ hz.2 ⟨j, by rw [hzj, h0]⟩
      have hrpow : 1 ≤ ‖z‖ ^ (-(1 / 3 : ℝ)) := by
        rw [Real.rpow_neg hpos.le, one_le_inv₀ (Real.rpow_pos_of_pos hpos _)]
        exact Real.rpow_le_one hpos.le hlt.le (by norm_num)
      rw [show comp1 ((2 : ℝ) • ofPlane z) = 2 * z.re by simp [comp1_def],
        show comp3 ((2 : ℝ) • ofPlane z) = 2 * z.im by simp [comp3_def],
        abs_mul, abs_mul, abs_of_pos two_pos]
      exact ⟨by nlinarith [(Complex.abs_re_le_norm z).trans hlt.le],
        by nlinarith [(Complex.abs_im_le_norm z).trans hlt.le]⟩
  have hbvp : IsBiharmonicBVP D zCorner u₁ u₃ α (fun z ↦ ‖z‖ ^ 2) := by
    have hb := isBiharmonicBVP_comp1_of_hasBiharmonicDerivAt (D := D) (Φ₁ := fun x ↦ x ^ 2)
      hD_open h13 fun ζ _ ↦ by
        have hp : HasBiharmonicDerivAt (fun x : BiharmonicAlgebra ↦ x ^ 2)
            (((2 : ℕ) : BiharmonicAlgebra) * id ζ ^ (2 - 1) * (1 : BiharmonicAlgebra)) ζ :=
          (hasBiharmonicDerivAt_id ζ).pow 2
        rw [show (2 - 1 : ℕ) = 1 from rfl, pow_one, mul_one, Nat.cast_ofNat] at hp
        rwa [show (2 : BiharmonicAlgebra) * id ζ = (2 : ℝ) • ζ by
          rw [id_eq, two_mul, two_smul]] at hp
    rwa [show (fun z : ℂ ↦ comp1 (ofPlane z ^ 2)) = fun z ↦ ‖z‖ ^ 2 from funext comp1_ofPlane_sq]
      at hb
  refine ⟨hX_sph, fun i j _ ↦ Subsingleton.elim i j, hzC_eq, hD_front,
    fun j ↦ by rw [hD_front, hzC_eq j]; exact mem_image_of_mem _ (hX_sph j),
    by norm_num [r₀], by rw [hR0]; norm_num [r₀], fun _ ↦ ⟨by norm_num [β], by norm_num [β]⟩, rfl,
    fun _ ↦ ⟨by norm_num [α], by norm_num [α]⟩, fun _ ↦ ⟨by norm_num [β, α], by norm_num [β, α]⟩,
    hcont, hdiff, hinj, hderiv_sph, hcont_deriv, hne_deriv, htend_zero,
    fun Z hZ ↦ norm_derivExt_sectorPowerMap_le hZ, fun _ hη ↦ sqrtCapModulus_pos hη,
    monotoneOn_sqrtCapModulus, isSubadditiveOnPos_sqrtCapModulus, bddAbove_sqrtCapModulus,
    tendsto_sqrtCapModulus_zero, intervalIntegrable_sqrtCapModulus_div,
    fun ε hε ↦ integral_sqrtCapModulus_div_lt ⟨hε.1, hε.2.trans (by norm_num [r₀])⟩,
    fun Z₀ hZ₀ Z hZ ↦ by
      obtain ⟨_, hZ₀_sph, _⟩ := mem_cornerNbhd_iff.mp hZ₀.1
      exact norm_derivExt_sectorPowerMap_sub_le ⟨hZ₀_sph, hZ₀.2⟩
        (closedDiskAt_sphere_union_segment_subset hZ₀_sph _ hZ),
    fun Z₀ hZ₀ Z hZ ↦ norm_derivExt_sectorPowerMap_sub_le
      ⟨hZ₀.1, fun ⟨j, hj⟩ ↦ hZ₀.2 (mem_cornerNbhd_iff.mpr
        ⟨j, hZ₀.1, by dsimp [X] at hj ⊢; rw [← hj, sub_self, norm_zero]; positivity⟩)⟩
      (closedDiskAt_sphere_union_segment_subset hZ₀.1 _ hZ),
    fun j Z hZ S hS hSZ ↦ by
      rw [Fin.eq_zero j]
      exact norm_conformalQuot_sectorPowerMap_ge ⟨sphere_subset_closedBall hS.1.1, hS.2⟩
        ⟨hZ.1.1, hZ.2⟩ hSZ,
    (continuous_const.mul Complex.continuous_re).continuousOn,
    (continuous_const.mul Complex.continuous_im).continuousOn, hu_bd, h13, hbvp⟩

end SectorPowerWitness
end Papers.arxiv_2504_17351
