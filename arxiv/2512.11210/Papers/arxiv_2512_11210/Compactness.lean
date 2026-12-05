module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David M. Ambrose, Milton C. Lopes Filho,
   Anna L. Mazzucato, Helena J. Nussenzveig Lopes, "Pseudomeasure distributions for
   nonseparable, nonlocal mean field games", arXiv:2512.11210 (v1),
   https://arxiv.org/abs/2512.11210v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_11210.Assumptions

import all Papers.arxiv_2512_11210.Assumptions
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.ContinuousMap.Compact
import TauCeti.Topology.ContinuousMap.Ascoli

/-!
# Equicontinuity, Space-Time Synthesis, and Diagonal Arzelà–Ascoli Extraction

This module develops the compactness infrastructure used in Section 5 of
`arXiv:2512.11210v1` under standard Lean axioms: spatial Lipschitz estimates for Fourier series on
$\mathbb{T}^d$, continuous space-time synthesis of $\mathcal{PM}^\alpha$ elements on
$\mathbb{T}^d \times [\sigma, T]$ for $\sigma > 0$, uniform Lipschitz equicontinuity of bounded
mild solutions $(v^n, m^n)$ on $\mathbb{T}^d \times [0, T]$ and $\mathbb{T}^d \times [\sigma, T]$,
and simultaneous Arzelà–Ascoli diagonal subsequence extraction.

## Main declarations

* `Papers.arxiv_2512_11210.SpaceTimePseudomeasure.toContinuousMapOnIcc`: continuous space-time
  synthesis on $\mathbb{T}^d \times [\sigma, T]$ ($\sigma > 0$).
* `Papers.arxiv_2512_11210.abs_mildSolution_v_sub_le`,
  `Papers.arxiv_2512_11210.abs_mildSolution_m_sub_le`: uniform Lipschitz equicontinuity of
  mild solutions $(v, m)$ on $\mathbb{T}^d \times [0, T]$ and $\mathbb{T}^d \times [\sigma, T]$.
* `Papers.arxiv_2512_11210.exists_subseq_uniform_limit_mildSolution`: common subsequence yielding
  uniform convergence of $v^n$ on $\mathbb{T}^d \times [0, T]$ and of $m^n$ on
  $\mathbb{T}^d \times [\sigma_j, T]$ for all $\sigma_j = T / (j + 2)$.

## Source correspondence

* Section `convergenceSection`, proof of Theorem `Main3` (`PM-MFG-v6.tex`, lines 991--1061) of
  `arXiv:2512.11210v1`.

## Formalization Notes

None.
-/

public section
noncomputable section

open MeasureTheory Complex Filter Topology Set
open scoped Real ENNReal NNReal ComplexConjugate

namespace Papers.arxiv_2512_11210

/-! ### 1. Spatial and Temporal Lipschitz Estimates on Fourier Modes -/

private lemma norm_exp_ofReal_mul_I_sub_one_le (θ : ℝ) :
    ‖Complex.exp (Complex.I * (θ : ℂ)) - 1‖ ≤ |θ| := by
  let f : ℝ → ℂ := fun s ↦ Complex.exp (Complex.I * (s : ℂ))
  have hf_deriv (s : ℝ) : HasDerivAt f (Complex.I * Complex.exp (Complex.I * (s : ℂ))) s := by
    have hmul : HasDerivAt (fun x : ℝ ↦ Complex.I * (x : ℂ)) Complex.I s := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := s)).const_mul Complex.I
    simpa [f, Function.comp_def, mul_comm] using
      (Complex.hasDerivAt_exp (Complex.I * (s : ℂ))).scomp s hmul
  have hf_diff : ∀ s ∈ (Set.univ : Set ℝ), DifferentiableAt ℝ f s := fun s _ ↦
    (hf_deriv s).differentiableAt
  have hf_bound : ∀ s ∈ (Set.univ : Set ℝ), ‖deriv f s‖ ≤ 1 := fun s _ ↦ by
    rw [(hf_deriv s).deriv, norm_mul, Complex.norm_I, one_mul, mul_comm,
      Complex.norm_exp_ofReal_mul_I]
  have hmv := Convex.norm_image_sub_le_of_norm_deriv_le hf_diff hf_bound convex_univ
    (Set.mem_univ 0) (Set.mem_univ θ)
  simpa [f, Real.norm_eq_abs] using hmv

private lemma absCircle_exists_rep_norm {p : ℝ} (u : AddCircle p) :
    ∃ r : ℝ, (r : AddCircle p) = u ∧ |r| = ‖u‖ := by
  induction u using QuotientAddGroup.induction_on with | H x =>
  let m : ℤ := round (p⁻¹ * x)
  refine ⟨x - (m : ℝ) * p, ?_, ?_⟩
  · have hm : (((m : ℝ) * p : ℝ) : AddCircle p) = 0 := by
      have hsm : ((m : ℝ) * p : ℝ) = m • p := (zsmul_eq_mul p m).symm
      rw [hsm, QuotientAddGroup.mk_zsmul]
      simp [AddCircle.coe_period]
    rw [AddCircle.coe_sub, hm, sub_zero]
  · rw [AddCircle.norm_eq p (x := x)]

private lemma norm_torusFourier_sub_le {d : ℕ} (k : Fin d → ℤ) (x y : Torus d) :
    ‖torusFourier k x - torusFourier k y‖ ≤ Real.sqrt d * freqNorm k * dist x y := by
  have hex : ∀ j : Fin d, ∃ r : ℝ, (r : AddCircle (2 * Real.pi)) = x j - y j ∧
      |r| = dist (x j) (y j) := fun j ↦ by
    obtain ⟨r, hr, hnorm⟩ := absCircle_exists_rep_norm (x j - y j)
    exact ⟨r, hr, by rw [hnorm, dist_eq_norm]⟩
  choose r hr_eq hr_abs using hex
  have hxy : x - y = fun j ↦ (r j : AddCircle (2 * Real.pi)) := funext fun j ↦ (hr_eq j).symm
  have hfac : torusFourier k x - torusFourier k y =
      torusFourier k y * (torusFourier k (x - y) - 1) := by
    have hadd : x = (x - y) + y := (sub_add_cancel x y).symm
    conv_lhs => rw [hadd, torusFourier_apply_add]
    ring
  rw [hfac, norm_mul, norm_torusFourier_apply, one_mul, hxy, torusFourier_coe_apply]
  have hsum_cast : (∑ i : Fin d, (k i : ℂ) * (r i : ℂ)) =
      ((∑ i : Fin d, (k i : ℝ) * r i : ℝ) : ℂ) := by push_cast; rfl
  rw [hsum_cast]
  refine (norm_exp_ofReal_mul_I_sub_one_le _).trans ?_
  calc |∑ i : Fin d, (k i : ℝ) * r i|
      ≤ ∑ i : Fin d, |(k i : ℝ) * r i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin d, |(k i : ℝ)| * dist x y := Finset.sum_le_sum fun i _ ↦ by
        rw [abs_mul, hr_abs i]
        exact mul_le_mul_of_nonneg_left (dist_le_pi_dist x y i) (abs_nonneg _)
    _ = (∑ i : Fin d, |(k i : ℝ)|) * dist x y := (Finset.sum_mul _ _ _).symm
    _ ≤ (Real.sqrt d * freqNorm k) * dist x y :=
        mul_le_mul_of_nonneg_right (sum_abs_coord_le k) dist_nonneg
    _ = Real.sqrt d * freqNorm k * dist x y := rfl

private lemma abs_real_exp_neg_mul_sub_le {c σ t₁ t₂ : ℝ} (hc : 0 ≤ c) (ht₁ : σ ≤ t₁)
    (ht₂ : σ ≤ t₂) :
    |Real.exp (-c * t₁) - Real.exp (-c * t₂)| ≤ c * Real.exp (-c * σ) * |t₁ - t₂| := by
  let f : ℝ → ℝ := fun s ↦ Real.exp (-c * s)
  have hf_deriv (s : ℝ) : HasDerivAt f (-c * Real.exp (-c * s)) s := by
    have hd := (Real.hasDerivAt_exp (-c * s)).comp s ((hasDerivAt_id s).const_mul (-c))
    simpa [f, Function.comp_def, mul_one, mul_comm] using hd
  have hf_diff : ∀ s ∈ Set.Ici σ, DifferentiableAt ℝ f s := fun s _ ↦
    (hf_deriv s).differentiableAt
  have hf_bound : ∀ s ∈ Set.Ici σ, ‖deriv f s‖ ≤ c * Real.exp (-c * σ) := fun s hs ↦ by
    rw [(hf_deriv s).deriv, Real.norm_eq_abs, abs_mul, abs_neg, abs_of_nonneg hc,
      abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by nlinarith [Set.mem_Ici.1 hs])) hc
  have hmv := Convex.norm_image_sub_le_of_norm_deriv_le hf_diff hf_bound (convex_Ici σ)
    (Set.mem_Ici.2 ht₂) (Set.mem_Ici.2 ht₁)
  simpa [f, Real.norm_eq_abs] using hmv

private lemma abs_spaceTimeWiener_spatial_sub_le {d : ℕ} {T β : ℝ} (hβ : 0 < β)
    (u : SpaceTimeWiener d T β) (x y : Torus d) (t : Set.Icc (0 : ℝ) T) :
    |u (x, t) - u (y, t)| ≤ (Real.sqrt d / β) * ‖u‖ * dist x y := by
  have hsum : Summable fun k : Fin d → ℤ ↦ ‖torusFourierCoeff (u.slice t) k‖ :=
    (u.slice t).summable_norm_fourierCoeff hβ.le
  have hinv_x := torusFourier_inversion (f := (u.slice t).toContinuousMap) hsum x
  have hinv_y := torusFourier_inversion (f := (u.slice t).toContinuousMap) hsum y
  simp only [WienerSpace.coe_toContinuousMap] at hinv_x hinv_y
  have hsum_x : Summable fun k : Fin d → ℤ ↦
      torusFourierCoeff (u.slice t) k * torusFourier k x :=
    Summable.of_norm (by simpa [norm_mul, norm_torusFourier_apply] using hsum)
  have hsum_y : Summable fun k : Fin d → ℤ ↦
      torusFourierCoeff (u.slice t) k * torusFourier k y :=
    Summable.of_norm (by simpa [norm_mul, norm_torusFourier_apply] using hsum)
  have hdiff : ((u (x, t) - u (y, t) : ℝ) : ℂ) =
      ∑' k : Fin d → ℤ,
        torusFourierCoeff (u.slice t) k * (torusFourier k x - torusFourier k y) := by
    rw [Complex.ofReal_sub, ← SpaceTimeWiener.slice_apply u t x,
      ← SpaceTimeWiener.slice_apply u t y, hinv_x, hinv_y, ← hsum_x.tsum_sub hsum_y]
    congr 1 with k; rw [mul_sub]
  have hterm_le (k : Fin d → ℤ) :
      ‖torusFourierCoeff (u.slice t) k * (torusFourier k x - torusFourier k y)‖ ≤
        (Real.sqrt d / β) * dist x y *
          (Real.exp (β * freqNorm k) * ‖spaceTimeFourierCoeff u.toContinuousMap k‖) := by
    have hlin : β * freqNorm k ≤ Real.exp (β * freqNorm k) := by
      linarith [Real.add_one_le_exp (β * freqNorm k)]
    have hfk : freqNorm k ≤ β⁻¹ * Real.exp (β * freqNorm k) := by
      rw [le_inv_mul_iff₀ hβ]; exact hlin
    rw [norm_mul]
    calc ‖torusFourierCoeff (u.slice t) k‖ * ‖torusFourier k x - torusFourier k y‖
        ≤ ‖spaceTimeFourierCoeff u.toContinuousMap k‖ *
            (Real.sqrt d * freqNorm k * dist x y) := by
          rw [SpaceTimeWiener.torusFourierCoeff_slice]
          exact mul_le_mul ((spaceTimeFourierCoeff u.toContinuousMap k).norm_coe_le_norm t)
            (norm_torusFourier_sub_le k x y) (norm_nonneg _) (norm_nonneg _)
      _ ≤ ‖spaceTimeFourierCoeff u.toContinuousMap k‖ *
            (Real.sqrt d * (β⁻¹ * Real.exp (β * freqNorm k)) * dist x y) := by
          refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hfk (Real.sqrt_nonneg d)) dist_nonneg
      _ = (Real.sqrt d / β) * dist x y *
            (Real.exp (β * freqNorm k) * ‖spaceTimeFourierCoeff u.toContinuousMap k‖) := by
          rw [div_eq_mul_inv]; ring
  have hmaj : Summable fun k : Fin d → ℤ ↦
      (Real.sqrt d / β) * dist x y *
        (Real.exp (β * freqNorm k) * ‖spaceTimeFourierCoeff u.toContinuousMap k‖) :=
    u.summable_fourierCoeff.mul_left ((Real.sqrt d / β) * dist x y)
  have hterm_sum : Summable fun k : Fin d → ℤ ↦
      ‖torusFourierCoeff (u.slice t) k * (torusFourier k x - torusFourier k y)‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_le hmaj
  rw [← Real.norm_eq_abs, ← Complex.norm_real, hdiff]
  refine (norm_tsum_le_tsum_norm hterm_sum).trans ((hterm_sum.tsum_le_tsum hterm_le hmaj).trans_eq
    ?_)
  rw [u.summable_fourierCoeff.tsum_mul_left, ← SpaceTimeWiener.norm_def]; ring

/-! ### 2. Uniform Lipschitz Equicontinuity of $v$ on $\mathbb{T}^d \times [0, T]$ -/

private lemma abs_backwardHeatGrad_time_sub_le {d : ℕ} {T β : ℝ} (hT : 0 ≤ T) (hβ : 0 < β)
    (g : WienerC1Space d β) (i : Fin d) (x : Torus d) (t₁ t₂ : Set.Icc (0 : ℝ) T) :
    |backwardHeatGrad hT hβ.le g i (x, t₁) - backwardHeatGrad hT hβ.le g i (x, t₂)| ≤
      (2 / β ^ 2) * ‖g‖ * |(t₁ : ℝ) - (t₂ : ℝ)| := by
  let u := backwardHeatGrad hT hβ.le g i
  have hsum : Summable fun k : Fin d → ℤ ↦ ‖torusFourierCoeff (u.slice t₁) k‖ :=
    (u.slice t₁).summable_norm_fourierCoeff hβ.le
  have hsum₂ : Summable fun k : Fin d → ℤ ↦ ‖torusFourierCoeff (u.slice t₂) k‖ :=
    (u.slice t₂).summable_norm_fourierCoeff hβ.le
  have hsum₁' : Summable fun k : Fin d → ℤ ↦ torusFourierCoeff (u.slice t₁) k * torusFourier k x :=
    Summable.of_norm (by simpa [norm_mul, norm_torusFourier_apply] using hsum)
  have hsum₂' : Summable fun k : Fin d → ℤ ↦ torusFourierCoeff (u.slice t₂) k * torusFourier k x :=
    Summable.of_norm (by simpa [norm_mul, norm_torusFourier_apply] using hsum₂)
  have hdiff : ((u (x, t₁) - u (x, t₂) : ℝ) : ℂ) = ∑' k : Fin d → ℤ,
      ((Real.exp (-freqNorm k ^ 2 * (T - (t₁ : ℝ))) -
          Real.exp (-freqNorm k ^ 2 * (T - (t₂ : ℝ))) : ℝ) : ℂ) *
        torusFourierCoeff (spatialPartial hβ.le i g) k * torusFourier k x := by
    have hinv₁ := torusFourier_inversion (f := (u.slice t₁).toContinuousMap) hsum x
    have hinv₂ := torusFourier_inversion (f := (u.slice t₂).toContinuousMap) hsum₂ x
    simp only [WienerSpace.coe_toContinuousMap] at hinv₁ hinv₂
    rw [Complex.ofReal_sub, ← SpaceTimeWiener.slice_apply u t₁ x,
      ← SpaceTimeWiener.slice_apply u t₂ x, hinv₁, hinv₂, ← hsum₁'.tsum_sub hsum₂']
    congr 1 with k
    rw [SpaceTimeWiener.torusFourierCoeff_slice, SpaceTimeWiener.torusFourierCoeff_slice]
    simp only [u, backwardHeatGrad_apply, backwardHeatVecWiener_apply,
      spaceTimeFourierCoeff_backwardHeatWiener_apply, spatialGrad_apply, Complex.ofReal_sub]
    ring
  have hterm_le (k : Fin d → ℤ) :
      ‖((Real.exp (-freqNorm k ^ 2 * (T - (t₁ : ℝ))) -
            Real.exp (-freqNorm k ^ 2 * (T - (t₂ : ℝ))) : ℝ) : ℂ) *
          torusFourierCoeff (spatialPartial hβ.le i g) k * torusFourier k x‖ ≤
        (2 / β ^ 2) * |(t₁ : ℝ) - (t₂ : ℝ)| *
          (Real.exp (β * freqNorm k) * ‖torusFourierCoeff (spatialPartial hβ.le i g) k‖) := by
    rw [norm_mul, norm_mul, norm_torusFourier_apply, mul_one, Complex.norm_real, Real.norm_eq_abs]
    have hexp_diff :
        |Real.exp (-freqNorm k ^ 2 * (T - (t₁ : ℝ))) -
          Real.exp (-freqNorm k ^ 2 * (T - (t₂ : ℝ)))| ≤
          freqNorm k ^ 2 * |(t₁ : ℝ) - (t₂ : ℝ)| := by
      have h1 := abs_real_exp_neg_mul_sub_le (sq_nonneg (freqNorm k))
        (sub_nonneg.2 t₁.2.2) (sub_nonneg.2 t₂.2.2)
      rw [mul_zero, Real.exp_zero, mul_one,
        show (T - (t₁ : ℝ)) - (T - (t₂ : ℝ)) = -((t₁ : ℝ) - (t₂ : ℝ)) by ring, abs_neg] at h1
      exact h1
    have hsq_exp : freqNorm k ^ 2 ≤ (2 / β ^ 2) * Real.exp (β * freqNorm k) := by
      have hp2 := Real.pow_div_factorial_le_exp (β * freqNorm k)
        (mul_nonneg hβ.le (freqNorm_nonneg k)) 2
      rw [mul_pow, Nat.factorial_two, Nat.cast_ofNat, div_le_iff₀ (by norm_num : (0 : ℝ) < 2)]
        at hp2
      rw [div_mul_eq_mul_div, le_div_iff₀ (sq_pos_of_pos hβ)]; linarith only [hp2]
    calc |Real.exp (-freqNorm k ^ 2 * (T - (t₁ : ℝ))) -
            Real.exp (-freqNorm k ^ 2 * (T - (t₂ : ℝ)))| *
            ‖torusFourierCoeff (spatialPartial hβ.le i g) k‖
        ≤ (freqNorm k ^ 2 * |(t₁ : ℝ) - (t₂ : ℝ)|) *
            ‖torusFourierCoeff (spatialPartial hβ.le i g) k‖ :=
          mul_le_mul_of_nonneg_right hexp_diff (norm_nonneg _)
      _ ≤ ((2 / β ^ 2) * Real.exp (β * freqNorm k) * |(t₁ : ℝ) - (t₂ : ℝ)|) *
            ‖torusFourierCoeff (spatialPartial hβ.le i g) k‖ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hsq_exp (abs_nonneg _))
            (norm_nonneg _)
      _ = (2 / β ^ 2) * |(t₁ : ℝ) - (t₂ : ℝ)| *
            (Real.exp (β * freqNorm k) * ‖torusFourierCoeff (spatialPartial hβ.le i g) k‖) := by
          ring
  have hmaj : Summable fun k : Fin d → ℤ ↦
      (2 / β ^ 2) * |(t₁ : ℝ) - (t₂ : ℝ)| *
        (Real.exp (β * freqNorm k) * ‖torusFourierCoeff (spatialPartial hβ.le i g) k‖) :=
    (spatialPartial hβ.le i g).summable_exp_mul_fourierCoeff.mul_left
      ((2 / β ^ 2) * |(t₁ : ℝ) - (t₂ : ℝ)|)
  have hterm_sum := Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_le hmaj
  rw [← Real.norm_eq_abs, ← Complex.norm_real, hdiff]
  refine (norm_tsum_le_tsum_norm hterm_sum).trans ((hterm_sum.tsum_le_tsum hterm_le hmaj).trans ?_)
  rw [(spatialPartial hβ.le i g).summable_exp_mul_fourierCoeff.tsum_mul_left,
    ← WienerSpace.norm_def]
  calc (2 / β ^ 2) * |(t₁ : ℝ) - (t₂ : ℝ)| * ‖spatialPartial hβ.le i g‖
      ≤ (2 / β ^ 2) * |(t₁ : ℝ) - (t₂ : ℝ)| * ‖g‖ :=
        mul_le_mul_of_nonneg_left (norm_spatialPartial_le hβ.le i g) (by positivity)
    _ = (2 / β ^ 2) * ‖g‖ * |(t₁ : ℝ) - (t₂ : ℝ)| := by ring

private lemma norm_duhamelMinus_coeff_sub_le {d : ℕ} {T α : ℝ} (hT : 0 ≤ T) (hα0 : 0 ≤ α)
    (h : SpaceTimeWiener d T (α * T)) (i : Fin d) (k : Fin d → ℤ)
    {t₁ t₂ : Set.Icc (0 : ℝ) T} (ht : (t₁ : ℝ) ≤ (t₂ : ℝ)) :
    ‖spaceTimeFourierCoeff (duhamelMinus hT hα0 h i).toContinuousMap k t₁ -
        spaceTimeFourierCoeff (duhamelMinus hT hα0 h i).toContinuousMap k t₂‖ ≤
      2 * freqNorm k * ‖spaceTimeFourierCoeff h.toContinuousMap k‖ * ((t₂ : ℝ) - (t₁ : ℝ)) := by
  by_cases hk : k = 0
  · subst hk; simp only [spaceTimeFourierCoeff_duhamelMinus_zero, ContinuousMap.zero_apply,
      sub_self, norm_zero, freqNorm_zero, mul_zero, zero_mul, le_refl]
  · have hk_pos : 0 < freqNorm k := zero_lt_one.trans_le (one_le_freqNorm_of_ne_zero hk)
    have hsq_pos : 0 < freqNorm k ^ 2 := sq_pos_of_pos hk_pos
    let F : ℝ → ℝ → ℂ := fun t s ↦
      (Real.exp (-freqNorm k ^ 2 * (s - t)) : ℂ) *
        (Complex.I * (k i : ℂ) * spaceTimeFourierCoeff h.toContinuousMap k (clampIcc hT s))
    have hF_int (t a b : ℝ) : IntervalIntegrable (F t) volume a b :=
      ((Complex.continuous_ofReal.comp (Real.continuous_exp.comp
        (continuous_const.mul (continuous_id.sub continuous_const)))).mul
        (continuous_const.mul ((spaceTimeFourierCoeff h.toContinuousMap k).continuous.comp
          (continuous_clampIcc hT)))).intervalIntegrable a b
    have hF_bound (t s : ℝ) (hts : t ≤ s) :
        ‖F t s‖ ≤ freqNorm k * ‖spaceTimeFourierCoeff h.toContinuousMap k‖ := by
      dsimp only [F]; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _),
        norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_intCast]
      have hexp : Real.exp (-freqNorm k ^ 2 * (s - t)) ≤ 1 :=
        Real.exp_le_one_iff.2 (by nlinarith [sq_nonneg (freqNorm k), sub_nonneg.2 hts])
      calc Real.exp (-freqNorm k ^ 2 * (s - t)) *
            (|(k i : ℝ)| * ‖spaceTimeFourierCoeff h.toContinuousMap k (clampIcc hT s)‖)
          ≤ 1 * (freqNorm k * ‖spaceTimeFourierCoeff h.toContinuousMap k‖) :=
            mul_le_mul hexp (mul_le_mul (abs_coord_le_freqNorm k i)
              ((spaceTimeFourierCoeff h.toContinuousMap k).norm_coe_le_norm _) (norm_nonneg _)
              (freqNorm_nonneg k)) (by positivity) zero_le_one
        _ = freqNorm k * ‖spaceTimeFourierCoeff h.toContinuousMap k‖ := one_mul _
    rw [spaceTimeFourierCoeff_duhamelMinus_apply, spaceTimeFourierCoeff_duhamelMinus_apply]
    change ‖-(∫ s in (t₁ : ℝ)..T, F (t₁ : ℝ) s) - -(∫ s in (t₂ : ℝ)..T, F (t₂ : ℝ) s)‖ ≤ _
    have hsplit : (∫ s in (t₁ : ℝ)..T, F (t₁ : ℝ) s) =
        (∫ s in (t₁ : ℝ)..(t₂ : ℝ), F (t₁ : ℝ) s) + ∫ s in (t₂ : ℝ)..T, F (t₁ : ℝ) s :=
      (intervalIntegral.integral_add_adjacent_intervals (hF_int _ _ _) (hF_int _ _ _)).symm
    rw [neg_sub_neg, hsplit, sub_add_eq_sub_sub_swap]
    have hdiff_int : (∫ s in (t₂ : ℝ)..T, F (t₂ : ℝ) s) - ∫ s in (t₂ : ℝ)..T, F (t₁ : ℝ) s =
        ∫ s in (t₂ : ℝ)..T, (F (t₂ : ℝ) s - F (t₁ : ℝ) s) :=
      (intervalIntegral.integral_sub (hF_int _ _ _) (hF_int _ _ _)).symm
    have h1 : ‖∫ s in (t₁ : ℝ)..(t₂ : ℝ), F (t₁ : ℝ) s‖ ≤
        freqNorm k * ‖spaceTimeFourierCoeff h.toContinuousMap k‖ * ((t₂ : ℝ) - (t₁ : ℝ)) := by
      have hm := intervalIntegral.norm_integral_le_of_norm_le ht
        (Filter.Eventually.of_forall fun s hs ↦ hF_bound (t₁ : ℝ) s hs.1.le)
        (intervalIntegrable_const (μ := volume))
      exact hm.trans_eq (by rw [intervalIntegral.integral_const, smul_eq_mul]; ring)
    let M₁ : ℝ := freqNorm k * ‖spaceTimeFourierCoeff h.toContinuousMap k‖
    have h2 : ‖∫ s in (t₂ : ℝ)..T, (F (t₂ : ℝ) s - F (t₁ : ℝ) s)‖ ≤
        M₁ * ((t₂ : ℝ) - (t₁ : ℝ)) := by
      let g : ℝ → ℝ := fun s ↦ M₁ * (freqNorm k ^ 2 * ((t₂ : ℝ) - (t₁ : ℝ))) *
        Real.exp (-freqNorm k ^ 2 * (s - (t₂ : ℝ)))
      have hg_int : IntervalIntegrable g volume (t₂ : ℝ) T :=
        (continuous_const.mul (Real.continuous_exp.comp
          (continuous_const.mul (continuous_id.sub continuous_const)))).intervalIntegrable _ _
      have hint : ‖∫ s in (t₂ : ℝ)..T, (F (t₂ : ℝ) s - F (t₁ : ℝ) s)‖ ≤
          ∫ s in (t₂ : ℝ)..T, g s :=
        intervalIntegral.norm_integral_le_of_norm_le t₂.2.2
          (Filter.Eventually.of_forall fun s _hs ↦ ?_) hg_int
      · have heval : ∫ s in (t₂ : ℝ)..T, g s =
            M₁ * ((t₂ : ℝ) - (t₁ : ℝ)) *
              (1 - Real.exp (-freqNorm k ^ 2 * (T - (t₂ : ℝ)))) := by
          have hpt : g = fun s ↦
              (M₁ * (freqNorm k ^ 2 * ((t₂ : ℝ) - (t₁ : ℝ))) *
                Real.exp (freqNorm k ^ 2 * (t₂ : ℝ))) • Real.exp ((-freqNorm k ^ 2) * s) := by
            ext s; dsimp only [g]
            have hexp : Real.exp (-freqNorm k ^ 2 * (s - (t₂ : ℝ))) =
                Real.exp (freqNorm k ^ 2 * (t₂ : ℝ)) * Real.exp ((-freqNorm k ^ 2) * s) := by
              rw [← Real.exp_add]; exact congrArg Real.exp (by ring)
            rw [smul_eq_mul, hexp]; ring
          have hexp_int : ∫ s in (t₂ : ℝ)..T, Real.exp ((-freqNorm k ^ 2) * s) =
              (Real.exp (-freqNorm k ^ 2 * T) - Real.exp (-freqNorm k ^ 2 * (t₂ : ℝ))) /
                -freqNorm k ^ 2 := by
            have hderiv : ∀ s ∈ Set.uIcc (t₂ : ℝ) T,
                HasDerivAt (fun x ↦ Real.exp ((-freqNorm k ^ 2) * x) / -freqNorm k ^ 2)
                  (Real.exp ((-freqNorm k ^ 2) * s)) s := fun s _ ↦ by
              have hd := ((Real.hasDerivAt_exp ((-freqNorm k ^ 2) * s)).comp s
                ((hasDerivAt_id s).const_mul (-freqNorm k ^ 2))).div_const (-freqNorm k ^ 2)
              exact hd.congr_deriv (by field_simp [hsq_pos.ne'])
            have hi : IntervalIntegrable (fun s ↦ Real.exp ((-freqNorm k ^ 2) * s))
                volume (t₂ : ℝ) T :=
              (Real.continuous_exp.comp
                (continuous_const.mul continuous_id)).intervalIntegrable _ _
            rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hi, sub_div]
          rw [hpt, intervalIntegral.integral_smul, hexp_int, smul_eq_mul]
          have hexp_prod : Real.exp (freqNorm k ^ 2 * (t₂ : ℝ)) *
              (Real.exp (-freqNorm k ^ 2 * T) - Real.exp (-freqNorm k ^ 2 * (t₂ : ℝ))) =
              -(1 - Real.exp (-freqNorm k ^ 2 * (T - (t₂ : ℝ)))) := by
            have ha : freqNorm k ^ 2 * (t₂ : ℝ) + -freqNorm k ^ 2 * T =
                -freqNorm k ^ 2 * (T - (t₂ : ℝ)) := by ring
            have hb : freqNorm k ^ 2 * (t₂ : ℝ) + -freqNorm k ^ 2 * (t₂ : ℝ) = 0 := by ring
            rw [mul_sub, ← Real.exp_add, ha, ← Real.exp_add, hb, Real.exp_zero]; ring
          calc M₁ * (freqNorm k ^ 2 * ((t₂ : ℝ) - (t₁ : ℝ))) *
                Real.exp (freqNorm k ^ 2 * (t₂ : ℝ)) *
                  ((Real.exp (-freqNorm k ^ 2 * T) - Real.exp (-freqNorm k ^ 2 * (t₂ : ℝ))) /
                    -freqNorm k ^ 2)
              = (M₁ * ((t₂ : ℝ) - (t₁ : ℝ))) * (freqNorm k ^ 2 / -freqNorm k ^ 2) *
                  (Real.exp (freqNorm k ^ 2 * (t₂ : ℝ)) *
                    (Real.exp (-freqNorm k ^ 2 * T) - Real.exp (-freqNorm k ^ 2 * (t₂ : ℝ)))) := by
                  ring
            _ = M₁ * ((t₂ : ℝ) - (t₁ : ℝ)) * (1 - Real.exp (-freqNorm k ^ 2 * (T - (t₂ : ℝ)))) := by
                  rw [div_neg, div_self hsq_pos.ne', hexp_prod]; ring
        refine (hint.trans_eq heval).trans ?_
        have hle1 : 1 - Real.exp (-freqNorm k ^ 2 * (T - (t₂ : ℝ))) ≤ 1 := by
          linarith [Real.exp_pos (-freqNorm k ^ 2 * (T - (t₂ : ℝ)))]
        exact (mul_le_mul_of_nonneg_left hle1 (by positivity)).trans_eq (mul_one _)
      · dsimp only [F, g]
        have hfac : (Real.exp (-freqNorm k ^ 2 * (s - (t₂ : ℝ))) : ℂ) *
              (Complex.I * (k i : ℂ) * spaceTimeFourierCoeff h.toContinuousMap k (clampIcc hT s)) -
            (Real.exp (-freqNorm k ^ 2 * (s - (t₁ : ℝ))) : ℂ) *
              (Complex.I * (k i : ℂ) *
                spaceTimeFourierCoeff h.toContinuousMap k (clampIcc hT s)) =
            ((Real.exp (-freqNorm k ^ 2 * (s - (t₂ : ℝ))) -
              Real.exp (-freqNorm k ^ 2 * (s - (t₁ : ℝ))) : ℝ) : ℂ) *
              (Complex.I * (k i : ℂ) *
                spaceTimeFourierCoeff h.toContinuousMap k (clampIcc hT s)) := by
          push_cast; ring
        rw [hfac, norm_mul, Complex.norm_real, Real.norm_eq_abs]
        have hexp_fac :
            |Real.exp (-freqNorm k ^ 2 * (s - (t₂ : ℝ))) -
              Real.exp (-freqNorm k ^ 2 * (s - (t₁ : ℝ)))| ≤
              (freqNorm k ^ 2 * ((t₂ : ℝ) - (t₁ : ℝ))) *
                Real.exp (-freqNorm k ^ 2 * (s - (t₂ : ℝ))) := by
          rw [abs_sub_comm]
          have hadd : -freqNorm k ^ 2 * (s - (t₁ : ℝ)) =
              -freqNorm k ^ 2 * (s - (t₂ : ℝ)) + -freqNorm k ^ 2 * ((t₂ : ℝ) - (t₁ : ℝ)) := by
            ring
          have he : Real.exp (-freqNorm k ^ 2 * (s - (t₁ : ℝ))) -
              Real.exp (-freqNorm k ^ 2 * (s - (t₂ : ℝ))) =
              Real.exp (-freqNorm k ^ 2 * (s - (t₂ : ℝ))) *
                (Real.exp (-freqNorm k ^ 2 * ((t₂ : ℝ) - (t₁ : ℝ))) - 1) := by
            rw [hadd, Real.exp_add]; ring
          have h1m : |Real.exp (-freqNorm k ^ 2 * ((t₂ : ℝ) - (t₁ : ℝ))) - 1| ≤
              freqNorm k ^ 2 * ((t₂ : ℝ) - (t₁ : ℝ)) := by
            rw [show -freqNorm k ^ 2 * ((t₂ : ℝ) - (t₁ : ℝ)) =
              -(freqNorm k ^ 2 * ((t₂ : ℝ) - (t₁ : ℝ))) by ring]
            have hle1 : Real.exp (-(freqNorm k ^ 2 * ((t₂ : ℝ) - (t₁ : ℝ)))) ≤ 1 :=
              Real.exp_le_one_iff.2 (by nlinarith [sq_nonneg (freqNorm k), sub_nonneg.2 ht])
            have hge := Real.one_sub_le_exp_neg (freqNorm k ^ 2 * ((t₂ : ℝ) - (t₁ : ℝ)))
            rw [abs_of_nonpos (sub_nonpos.2 hle1)]
            linarith
          rw [he, abs_mul, abs_of_pos (Real.exp_pos _)]
          exact (mul_le_mul_of_nonneg_left h1m (Real.exp_nonneg _)).trans_eq (mul_comm _ _)
        have hfc : ‖Complex.I * (k i : ℂ) *
            spaceTimeFourierCoeff h.toContinuousMap k (clampIcc hT s)‖ ≤ M₁ := by
          rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_intCast]
          exact mul_le_mul (abs_coord_le_freqNorm k i)
            ((spaceTimeFourierCoeff h.toContinuousMap k).norm_coe_le_norm _) (norm_nonneg _)
            (freqNorm_nonneg k)
        calc ‖Real.exp (-freqNorm k ^ 2 * (s - (t₂ : ℝ))) -
              Real.exp (-freqNorm k ^ 2 * (s - (t₁ : ℝ)))‖ *
              ‖Complex.I * (k i : ℂ) *
                spaceTimeFourierCoeff h.toContinuousMap k (clampIcc hT s)‖
            ≤ ((freqNorm k ^ 2 * ((t₂ : ℝ) - (t₁ : ℝ))) *
                Real.exp (-freqNorm k ^ 2 * (s - (t₂ : ℝ)))) * M₁ :=
              mul_le_mul (by simpa [Real.norm_eq_abs] using hexp_fac) hfc (norm_nonneg _)
                (by positivity)
          _ = M₁ * (freqNorm k ^ 2 * ((t₂ : ℝ) - (t₁ : ℝ))) *
                Real.exp (-freqNorm k ^ 2 * (s - (t₂ : ℝ))) := by ring
    rw [hdiff_int]
    refine (norm_sub_le _ _).trans ((add_le_add h2 h1).trans_eq ?_)
    dsimp only [M₁]; ring

private lemma abs_duhamelMinus_time_sub_le {d : ℕ} {T α : ℝ} (hT : 0 < T) (hα : 0 < α)
    (h : SpaceTimeWiener d T (α * T)) (i : Fin d) (x : Torus d)
    (t₁ t₂ : Set.Icc (0 : ℝ) T) :
    |duhamelMinus hT.le hα.le h i (x, t₁) - duhamelMinus hT.le hα.le h i (x, t₂)| ≤
      (2 / (α * T)) * ‖h‖ * |(t₁ : ℝ) - (t₂ : ℝ)| := by
  have hβ : 0 < α * T := mul_pos hα hT
  wlog ht : (t₁ : ℝ) ≤ (t₂ : ℝ) generalizing t₁ t₂
  · rw [abs_sub_comm (duhamelMinus hT.le hα.le h i (x, t₁)), abs_sub_comm (t₁ : ℝ)]
    exact this t₂ t₁ (le_of_not_ge ht)
  let u := duhamelMinus hT.le hα.le h i
  have hsum : Summable fun k : Fin d → ℤ ↦ ‖torusFourierCoeff (u.slice t₁) k‖ :=
    (u.slice t₁).summable_norm_fourierCoeff hβ.le
  have hsum₂ : Summable fun k : Fin d → ℤ ↦ ‖torusFourierCoeff (u.slice t₂) k‖ :=
    (u.slice t₂).summable_norm_fourierCoeff hβ.le
  have hsum₁' : Summable fun k : Fin d → ℤ ↦ torusFourierCoeff (u.slice t₁) k * torusFourier k x :=
    Summable.of_norm (by simpa [norm_mul, norm_torusFourier_apply] using hsum)
  have hsum₂' : Summable fun k : Fin d → ℤ ↦ torusFourierCoeff (u.slice t₂) k * torusFourier k x :=
    Summable.of_norm (by simpa [norm_mul, norm_torusFourier_apply] using hsum₂)
  have hdiff : ((u (x, t₁) - u (x, t₂) : ℝ) : ℂ) = ∑' k : Fin d → ℤ,
      (spaceTimeFourierCoeff u.toContinuousMap k t₁ -
        spaceTimeFourierCoeff u.toContinuousMap k t₂) * torusFourier k x := by
    have hinv₁ := torusFourier_inversion (f := (u.slice t₁).toContinuousMap) hsum x
    have hinv₂ := torusFourier_inversion (f := (u.slice t₂).toContinuousMap) hsum₂ x
    simp only [WienerSpace.coe_toContinuousMap] at hinv₁ hinv₂
    rw [Complex.ofReal_sub, ← SpaceTimeWiener.slice_apply u t₁ x,
      ← SpaceTimeWiener.slice_apply u t₂ x, hinv₁, hinv₂, ← hsum₁'.tsum_sub hsum₂']
    congr 1 with k
    rw [SpaceTimeWiener.torusFourierCoeff_slice, SpaceTimeWiener.torusFourierCoeff_slice, sub_mul]
  have hterm_le (k : Fin d → ℤ) :
      ‖(spaceTimeFourierCoeff u.toContinuousMap k t₁ -
          spaceTimeFourierCoeff u.toContinuousMap k t₂) * torusFourier k x‖ ≤
        (2 / (α * T)) * |(t₁ : ℝ) - (t₂ : ℝ)| *
          (Real.exp (α * T * freqNorm k) * ‖spaceTimeFourierCoeff h.toContinuousMap k‖) := by
    rw [norm_mul, norm_torusFourier_apply, mul_one]
    have hfk : freqNorm k ≤ (α * T)⁻¹ * Real.exp (α * T * freqNorm k) := by
      rw [le_inv_mul_iff₀ hβ]; linarith [Real.add_one_le_exp (α * T * freqNorm k)]
    calc ‖spaceTimeFourierCoeff u.toContinuousMap k t₁ -
            spaceTimeFourierCoeff u.toContinuousMap k t₂‖
        ≤ 2 * freqNorm k * ‖spaceTimeFourierCoeff h.toContinuousMap k‖ * ((t₂ : ℝ) - (t₁ : ℝ)) :=
          norm_duhamelMinus_coeff_sub_le hT.le hα.le h i k ht
      _ ≤ 2 * ((α * T)⁻¹ * Real.exp (α * T * freqNorm k)) *
            ‖spaceTimeFourierCoeff h.toContinuousMap k‖ * |(t₁ : ℝ) - (t₂ : ℝ)| := by
          rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 ht)]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hfk zero_le_two) (norm_nonneg _)) (sub_nonneg.2 ht)
      _ = (2 / (α * T)) * |(t₁ : ℝ) - (t₂ : ℝ)| *
            (Real.exp (α * T * freqNorm k) * ‖spaceTimeFourierCoeff h.toContinuousMap k‖) := by
          rw [div_eq_mul_inv]; ring
  have hmaj : Summable fun k : Fin d → ℤ ↦
      (2 / (α * T)) * |(t₁ : ℝ) - (t₂ : ℝ)| *
        (Real.exp (α * T * freqNorm k) * ‖spaceTimeFourierCoeff h.toContinuousMap k‖) :=
    h.summable_fourierCoeff.mul_left ((2 / (α * T)) * |(t₁ : ℝ) - (t₂ : ℝ)|)
  have hterm_sum := Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_le hmaj
  rw [← Real.norm_eq_abs, ← Complex.norm_real, hdiff]
  refine (norm_tsum_le_tsum_norm hterm_sum).trans ((hterm_sum.tsum_le_tsum hterm_le hmaj).trans_eq
    ?_)
  rw [h.summable_fourierCoeff.tsum_mul_left, ← SpaceTimeWiener.norm_def]; ring

/-- Uniform space-time Lipschitz bound for the velocity component `v` of any mild solution bounded
by `(Mᵥ, M)` (`0 < T`, `0 < α < 1`). The Lipschitz constant depends only on the model parameters
and `(Mᵥ, M)`. -/
theorem abs_mildSolution_v_sub_le {d : ℕ} {T α : ℝ} (hT : 0 < T) (hα0 : 0 < α) (hα1 : α < 1)
    {f₁ f₂ g₁ : VecSpaceTimeWiener d T (α * T) → SpaceTimeWiener d T (α * T)}
    {g₂ : VecSpaceTimeWiener d T (α * T) → VecSpaceTimeWiener d T (α * T)}
    {cf₁ pf₁ cf₁' pf₁' cg₁ pg₁ cg₁' pg₁' : ℝ}
    (hf₁ : IsPowerLipschitz f₁ cf₁ pf₁ cf₁' pf₁') (hg₁ : IsPowerLipschitz g₁ cg₁ pg₁ cg₁' pg₁')
    {G : PseudomeasureSpace d (α * T) → WienerC1Space d (α * T)}
    {Ψ₁ Ψ₂ : ℝ → ℝ} {cG cTildeG : ℝ} (hG : PayoffAssumption G Ψ₁ Ψ₂ cG cTildeG)
    {m₀ : PseudomeasureSpace d 0} {v : VecSpaceTimeWiener d T (α * T)}
    {m : SpaceTimePseudomeasure d T α} {Mᵥ M : ℝ}
    (hsol : IsMildSolution hT.le hα0.le hα1 f₁ g₁ f₂ g₂ G m₀ v m)
    (hv : ‖v‖ ≤ Mᵥ) (hm : ‖m‖ ≤ M) (i : Fin d) (p q : Torus d × Set.Icc (0 : ℝ) T) :
    |v i p - v i q| ≤
      ((Real.sqrt d / (α * T)) * Mᵥ +
        ((2 / (α * T) ^ 2) * (cG * M * Ψ₁ M) +
          (2 / (α * T)) * (cf₁ * cg₁ * Mᵥ ^ (pf₁ + pg₁) * M))) * dist p q := by
  have hMᵥ : 0 ≤ Mᵥ := (norm_nonneg v).trans hv
  have hM : 0 ≤ M := (norm_nonneg m).trans hm
  have hβ : 0 < α * T := mul_pos hα0 hT
  rcases isPowerLipschitz_iff.1 hf₁ with ⟨hcf₁, hpf₁, _, _, _, _⟩
  rcases isPowerLipschitz_iff.1 hg₁ with ⟨hcg₁, hpg₁, _, _, _, _⟩
  rcases payoffAssumption_iff.1 hG with ⟨⟨_, hΨ₁_mono, hΨ₁_nonneg⟩, _, hcG, _, hG_growth, _⟩
  have hG_bound : ‖G (m.sliceTerminal hT.le)‖ ≤ cG * M * Ψ₁ M := by
    have hmT := (m.norm_sliceTerminal_le hT.le).trans hm
    exact (hG_growth _).trans <| mul_le_mul (mul_le_mul_of_nonneg_left hmT hcG)
      (hΨ₁_mono (norm_nonneg _) hM hmT) (hΨ₁_nonneg _ (norm_nonneg _)) (mul_nonneg hcG hM)
  have hH₁_bound : ‖nonlocalHamiltonian1 hT.le hα0.le f₁ g₁ v m‖ ≤
      cf₁ * cg₁ * Mᵥ ^ (pf₁ + pg₁) * M :=
    (norm_nonlocalHamiltonian1_le hT.le hα0.le hf₁ hg₁ v m).trans <| mul_le_mul
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg v) hv (add_nonneg hpf₁ hpg₁))
        (mul_nonneg hcf₁ hcg₁)) hm (norm_nonneg m) (by positivity)
  have hspace : |v i (p.1, p.2) - v i (q.1, p.2)| ≤ (Real.sqrt d / (α * T)) * Mᵥ * dist p.1 q.1 :=
    (abs_spaceTimeWiener_spatial_sub_le hβ (v i) p.1 q.1 p.2).trans <|
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        ((VecSpaceTimeWiener.norm_apply_le v i).trans hv) (by positivity)) dist_nonneg
  have htime : |v i (q.1, p.2) - v i (q.1, q.2)| ≤
      ((2 / (α * T) ^ 2) * (cG * M * Ψ₁ M) +
        (2 / (α * T)) * (cf₁ * cg₁ * Mᵥ ^ (pf₁ + pg₁) * M)) * |(p.2 : ℝ) - (q.2 : ℝ)| := by
    have hv_eq : v i = backwardHeatGrad hT.le hβ.le (G (m.sliceTerminal hT.le)) i +
        duhamelMinus hT.le hα0.le (nonlocalHamiltonian1 hT.le hα0.le f₁ g₁ v m) i := by
      have h1 := congrArg (fun w : VecSpaceTimeWiener d T (α * T) ↦ w i) hsol.1
      rwa [mfgMap1_def, hsol.terminalDist_eq_sliceTerminal, PiLp.add_apply] at h1
    rw [hv_eq, SpaceTimeWiener.add_apply, SpaceTimeWiener.add_apply]
    have hsplit : (backwardHeatGrad hT.le hβ.le (G (m.sliceTerminal hT.le)) i (q.1, p.2) +
          duhamelMinus hT.le hα0.le (nonlocalHamiltonian1 hT.le hα0.le f₁ g₁ v m) i (q.1, p.2)) -
        (backwardHeatGrad hT.le hβ.le (G (m.sliceTerminal hT.le)) i (q.1, q.2) +
          duhamelMinus hT.le hα0.le (nonlocalHamiltonian1 hT.le hα0.le f₁ g₁ v m) i (q.1, q.2)) =
        (backwardHeatGrad hT.le hβ.le (G (m.sliceTerminal hT.le)) i (q.1, p.2) -
          backwardHeatGrad hT.le hβ.le (G (m.sliceTerminal hT.le)) i (q.1, q.2)) +
        (duhamelMinus hT.le hα0.le (nonlocalHamiltonian1 hT.le hα0.le f₁ g₁ v m) i (q.1, p.2) -
          duhamelMinus hT.le hα0.le (nonlocalHamiltonian1 hT.le hα0.le f₁ g₁ v m) i (q.1, q.2)) :=
      by ring
    rw [hsplit]
    have h1 := (abs_backwardHeatGrad_time_sub_le hT.le hβ (G (m.sliceTerminal hT.le)) i q.1
      p.2 q.2).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hG_bound (by positivity)) (abs_nonneg _))
    have h2 := (abs_duhamelMinus_time_sub_le hT hα0 (nonlocalHamiltonian1 hT.le hα0.le f₁ g₁ v m)
      i q.1 p.2 q.2).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hH₁_bound (by positivity)) (abs_nonneg _))
    exact (abs_add_le _ _).trans ((add_le_add h1 h2).trans_eq (by ring))
  have hdist1 : dist p.1 q.1 ≤ dist p q := le_max_left _ _
  have hdist2 : |(p.2 : ℝ) - (q.2 : ℝ)| ≤ dist p q := by
    rw [← Real.dist_eq, ← Subtype.dist_eq]; exact le_max_right _ _
  calc |v i p - v i q|
      = |(v i (p.1, p.2) - v i (q.1, p.2)) + (v i (q.1, p.2) - v i (q.1, q.2))| :=
        congrArg abs (by ring)
    _ ≤ |v i (p.1, p.2) - v i (q.1, p.2)| + |v i (q.1, p.2) - v i (q.1, q.2)| := abs_add_le _ _
    _ ≤ (Real.sqrt d / (α * T)) * Mᵥ * dist p.1 q.1 +
        ((2 / (α * T) ^ 2) * (cG * M * Ψ₁ M) +
          (2 / (α * T)) * (cf₁ * cg₁ * Mᵥ ^ (pf₁ + pg₁) * M)) * |(p.2 : ℝ) - (q.2 : ℝ)| :=
        add_le_add hspace htime
    _ ≤ (Real.sqrt d / (α * T)) * Mᵥ * dist p q +
        ((2 / (α * T) ^ 2) * (cG * M * Ψ₁ M) +
          (2 / (α * T)) * (cf₁ * cg₁ * Mᵥ ^ (pf₁ + pg₁) * M)) * dist p q :=
        add_le_add (mul_le_mul_of_nonneg_left hdist1 (by positivity))
          (mul_le_mul_of_nonneg_left hdist2
            (add_nonneg (mul_nonneg (by positivity) (mul_nonneg (mul_nonneg hcG hM)
              (hΨ₁_nonneg M hM))) (by positivity)))
    _ = _ := by ring

/-! ### 3. Space-Time Synthesis and Uniform Equicontinuity of $m$ on $[\sigma, T]$ -/

namespace SpaceTimePseudomeasure

private lemma abs_coeff_le_on_Icc {d : ℕ} {T α σ : ℝ} (hα : 0 < α) (_hσ : 0 < σ)
    (m : SpaceTimePseudomeasure d T α) (k : Fin d → ℤ) (t : Set.Icc (0 : ℝ) T)
    (ht : σ ≤ (t : ℝ)) :
    ‖m.coeff k t‖ ≤ ‖m‖ * Real.exp (-(α * σ) * freqNorm k) := by
  have hexp : Real.exp (-(α * (t : ℝ)) * freqNorm k) ≤ Real.exp (-(α * σ) * freqNorm k) :=
    Real.exp_le_exp.2
      (mul_le_mul_of_nonneg_right (neg_le_neg (mul_le_mul_of_nonneg_left ht hα.le))
        (freqNorm_nonneg k))
  calc ‖m.coeff k t‖
      = Real.exp (-(α * (t : ℝ)) * freqNorm k) *
          (Real.exp (α * (t : ℝ) * freqNorm k) * ‖m.coeff k t‖) := by
        rw [← mul_assoc, ← Real.exp_add]
        have h0 : -(α * (t : ℝ)) * freqNorm k + α * (t : ℝ) * freqNorm k = 0 := by ring
        rw [h0, Real.exp_zero, one_mul]
    _ ≤ Real.exp (-(α * (t : ℝ)) * freqNorm k) * ‖m‖ :=
        mul_le_mul_of_nonneg_left (m.exp_mul_norm_coeff_le_norm k t) (Real.exp_nonneg _)
    _ ≤ Real.exp (-(α * σ) * freqNorm k) * ‖m‖ :=
        mul_le_mul_of_nonneg_right hexp (norm_nonneg m)
    _ = ‖m‖ * Real.exp (-(α * σ) * freqNorm k) := mul_comm _ _

/-- Continuous function synthesized on $\mathbb{T}^d \times [\sigma, T]$ ($\sigma > 0$,
$\alpha > 0$) from $m \in \mathcal{PM}^\alpha$. -/
def toContinuousMapOnIcc {d : ℕ} {T α σ : ℝ} (hα : 0 < α) (hσ : 0 < σ) (_hσT : σ ≤ T)
    (m : SpaceTimePseudomeasure d T α) : C(Torus d × Set.Icc σ T, ℝ) where
  toFun p :=
    (∑' k : Fin d → ℤ,
      m.coeff k ⟨p.2.1, hσ.le.trans p.2.2.1, p.2.2.2⟩ * torusFourier k p.1).re
  continuous_toFun := by
    refine Complex.continuous_re.comp <| continuous_tsum (fun k ↦ ?_)
      ((summable_exp_neg_mul_freqNorm (mul_pos hα hσ)).mul_left ‖m‖) fun k p ↦ ?_
    · exact ((m.coeff k).continuous.comp
        ((continuous_subtype_val.comp continuous_snd).subtype_mk fun p ↦
          ⟨hσ.le.trans p.2.2.1, p.2.2.2⟩)).mul
        ((torusFourier k).continuous.comp continuous_fst)
    · rw [norm_mul, norm_torusFourier_apply, mul_one]
      exact abs_coeff_le_on_Icc hα hσ m k ⟨p.2.1, hσ.le.trans p.2.2.1, p.2.2.2⟩ p.2.2.1

@[simp]
theorem toContinuousMapOnIcc_apply {d : ℕ} {T α σ : ℝ} (hα : 0 < α) (hσ : 0 < σ)
    (hσT : σ ≤ T) (m : SpaceTimePseudomeasure d T α) (x : Torus d) (t : Set.Icc σ T) :
    m.toContinuousMapOnIcc hα hσ hσT (x, t) =
      (m.slice ⟨t.1, hσ.le.trans t.2.1, t.2.2⟩).toContinuousMapOfPos
        (mul_pos hα (lt_of_lt_of_le hσ t.2.1)) x := by
  let t' : Set.Icc (0 : ℝ) T := ⟨t.1, hσ.le.trans t.2.1, t.2.2⟩
  have ht' : 0 < α * (t' : ℝ) := mul_pos hα (lt_of_lt_of_le hσ t.2.1)
  have hsum : Summable fun k : Fin d → ℤ ↦
      ‖torusFourierCoeff ((m.slice t').toContinuousMapOfPos ht') k‖ := by
    simpa [PseudomeasureSpace.torusFourierCoeff_toContinuousMapOfPos] using
      ((m.slice t').toWienerSpace ht' ht').summable_norm_fourierCoeff le_rfl
  have heq : (m.slice t').toContinuousMapOfPos ht' x =
      (∑' k : Fin d → ℤ, m.coeff k t' * torusFourier k x).re := by
    have hinv := torusFourier_inversion_re (f := (m.slice t').toContinuousMapOfPos ht') hsum x
    simpa [PseudomeasureSpace.torusFourierCoeff_toContinuousMapOfPos, slice_coeff] using hinv
  exact heq.symm

theorem norm_toContinuousMapOnIcc_le {d : ℕ} {T α σ : ℝ} (hα : 0 < α) (hσ : 0 < σ)
    (hσT : σ ≤ T) (m : SpaceTimePseudomeasure d T α) :
    ‖m.toContinuousMapOnIcc hα hσ hσT‖ ≤
      ‖m‖ * ∑' k : Fin d → ℤ, Real.exp (-(α * σ) * freqNorm k) := by
  refine (ContinuousMap.norm_le _ (mul_nonneg (norm_nonneg m)
    (tsum_nonneg fun _ ↦ Real.exp_nonneg _))).2 fun ⟨x, t⟩ ↦ ?_
  rw [toContinuousMapOnIcc_apply]
  let t' : Set.Icc (0 : ℝ) T := ⟨t.1, hσ.le.trans t.2.1, t.2.2⟩
  have h1 :=
    ((m.slice t').toContinuousMapOfPos (mul_pos hα (lt_of_lt_of_le hσ t.2.1))).norm_coe_le_norm x
  refine h1.trans ((PseudomeasureSpace.norm_toContinuousMapOfPos_le _ _).trans ?_)
  refine mul_le_mul (m.norm_slice_le t') ?_ (tsum_nonneg fun _ ↦ Real.exp_nonneg _)
    (norm_nonneg m)
  exact (summable_exp_neg_mul_freqNorm (mul_pos hα (lt_of_lt_of_le hσ t.2.1))).tsum_le_tsum
    (fun k ↦ Real.exp_le_exp.2
      (mul_le_mul_of_nonneg_right (neg_le_neg (mul_le_mul_of_nonneg_left t.2.1 hα.le))
        (freqNorm_nonneg k)))
    (summable_exp_neg_mul_freqNorm (mul_pos hα hσ))

end SpaceTimePseudomeasure

private lemma abs_m_spatial_sub_le {d : ℕ} {T α σ : ℝ} (hα : 0 < α) (hσ : 0 < σ) (hσT : σ ≤ T)
    (m : SpaceTimePseudomeasure d T α) (x y : Torus d) (t : Set.Icc σ T) :
    |m.toContinuousMapOnIcc hα hσ hσT (x, t) - m.toContinuousMapOnIcc hα hσ hσT (y, t)| ≤
      (Real.sqrt d * ‖m‖ *
        ∑' k : Fin d → ℤ, (1 + freqNorm k) * Real.exp (-(α * σ) * freqNorm k)) * dist x y := by
  let t' : Set.Icc (0 : ℝ) T := ⟨t.1, hσ.le.trans t.2.1, t.2.2⟩
  have hsum_coeff : Summable fun k : Fin d → ℤ ↦ ‖m.coeff k t'‖ := by
    have ht0 : 0 < α * (t' : ℝ) := mul_pos hα (lt_of_lt_of_le hσ t.2.1)
    simpa [PseudomeasureSpace.torusFourierCoeff_toContinuousMapOfPos] using
      ((m.slice t').toWienerSpace ht0 ht0).summable_norm_fourierCoeff le_rfl
  have hsum_x : Summable fun k : Fin d → ℤ ↦ m.coeff k t' * torusFourier k x :=
    Summable.of_norm (by simpa [norm_mul, norm_torusFourier_apply] using hsum_coeff)
  have hsum_y : Summable fun k : Fin d → ℤ ↦ m.coeff k t' * torusFourier k y :=
    Summable.of_norm (by simpa [norm_mul, norm_torusFourier_apply] using hsum_coeff)
  have hcoe_x : (m.toContinuousMapOnIcc hα hσ hσT (x, t) : ℂ) =
      ∑' k : Fin d → ℤ, m.coeff k t' * torusFourier k x := by
    rw [SpaceTimePseudomeasure.toContinuousMapOnIcc_apply]
    have hinv := torusFourier_inversion
      (f := (m.slice t').toContinuousMapOfPos (mul_pos hα (lt_of_lt_of_le hσ t.2.1)))
      (by simpa [PseudomeasureSpace.torusFourierCoeff_toContinuousMapOfPos] using hsum_coeff) x
    simpa [PseudomeasureSpace.torusFourierCoeff_toContinuousMapOfPos] using hinv
  have hcoe_y : (m.toContinuousMapOnIcc hα hσ hσT (y, t) : ℂ) =
      ∑' k : Fin d → ℤ, m.coeff k t' * torusFourier k y := by
    rw [SpaceTimePseudomeasure.toContinuousMapOnIcc_apply]
    have hinv := torusFourier_inversion
      (f := (m.slice t').toContinuousMapOfPos (mul_pos hα (lt_of_lt_of_le hσ t.2.1)))
      (by simpa [PseudomeasureSpace.torusFourierCoeff_toContinuousMapOfPos] using hsum_coeff) y
    simpa [PseudomeasureSpace.torusFourierCoeff_toContinuousMapOfPos] using hinv
  have hdiff : ((m.toContinuousMapOnIcc hα hσ hσT (x, t) -
      m.toContinuousMapOnIcc hα hσ hσT (y, t) : ℝ) : ℂ) =
      ∑' k : Fin d → ℤ, m.coeff k t' * (torusFourier k x - torusFourier k y) := by
    rw [Complex.ofReal_sub, hcoe_x, hcoe_y, ← hsum_x.tsum_sub hsum_y]
    congr 1 with k; rw [mul_sub]
  have hmaj_base : Summable fun k : Fin d → ℤ ↦
      (1 + freqNorm k) ^ 1 * Real.exp (-(α * σ) * freqNorm k) :=
    summable_one_add_freqNorm_pow_mul_exp (d := d) 1 (mul_pos hα hσ)
  have hmaj_sum := hmaj_base.mul_left (Real.sqrt d * ‖m‖ * dist x y)
  have hterm_le (k : Fin d → ℤ) :
      ‖m.coeff k t' * (torusFourier k x - torusFourier k y)‖ ≤
        (Real.sqrt d * ‖m‖ * dist x y) *
          ((1 + freqNorm k) ^ 1 * Real.exp (-(α * σ) * freqNorm k)) := by
    rw [norm_mul, pow_one]
    have hc := SpaceTimePseudomeasure.abs_coeff_le_on_Icc hα hσ m k t' t.2.1
    have hf : freqNorm k ≤ 1 + freqNorm k := le_add_of_nonneg_left zero_le_one
    calc ‖m.coeff k t'‖ * ‖torusFourier k x - torusFourier k y‖
        ≤ (‖m‖ * Real.exp (-(α * σ) * freqNorm k)) *
            (Real.sqrt d * freqNorm k * dist x y) :=
          mul_le_mul hc (norm_torusFourier_sub_le k x y) (norm_nonneg _) (by positivity)
      _ ≤ (‖m‖ * Real.exp (-(α * σ) * freqNorm k)) *
            (Real.sqrt d * (1 + freqNorm k) * dist x y) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hf (Real.sqrt_nonneg d)) dist_nonneg) (by positivity)
      _ = (Real.sqrt d * ‖m‖ * dist x y) *
            ((1 + freqNorm k) * Real.exp (-(α * σ) * freqNorm k)) := by ring
  have hterm_sum := Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_le hmaj_sum
  rw [← Real.norm_eq_abs, ← Complex.norm_real, hdiff]
  refine (norm_tsum_le_tsum_norm hterm_sum).trans
    ((hterm_sum.tsum_le_tsum hterm_le hmaj_sum).trans_eq ?_)
  rw [hmaj_base.tsum_mul_left]; simp only [pow_one]; ring

private lemma integral_exp_mul {c a b : ℝ} (hc : c ≠ 0) :
    ∫ s in a..b, Real.exp (c * s) = (Real.exp (c * b) - Real.exp (c * a)) / c := by
  have hderiv : ∀ s ∈ Set.uIcc a b,
      HasDerivAt (fun x ↦ Real.exp (c * x) / c) (Real.exp (c * s)) s := fun s _ ↦ by
    have hd := ((Real.hasDerivAt_exp (c * s)).comp s ((hasDerivAt_id s).const_mul c)).div_const c
    simpa [mul_one, mul_div_cancel_right₀ _ hc] using hd
  have hint : IntervalIntegrable (fun s ↦ Real.exp (c * s)) volume a b :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable a b
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint, sub_div]

private lemma continuous_sum_finset {X ι : Type*} [TopologicalSpace X] (s : Finset ι)
    {f : ι → X → ℂ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous fun x ↦ ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s has ih =>
    simp_rw [Finset.sum_insert has]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private def duhamelPlusIntegrand' {d : ℕ} {T α : ℝ} (hT : 0 ≤ T) (hα0 : 0 ≤ α)
    (f : VecSpaceTimeWiener d T (α * T)) (g : SpaceTimePseudomeasure d T α)
    (k : Fin d → ℤ) (s : ℝ) : ℂ :=
  ∑ n : Fin d, Complex.I * (k n : ℂ) *
    (mulWienerPseudomeasure hT hα0 le_rfl (f n) g).coeff k (clampIcc hT s)

private lemma continuous_duhamelPlusIntegrand' {d : ℕ} {T α : ℝ} (hT : 0 ≤ T) (hα0 : 0 ≤ α)
    (f : VecSpaceTimeWiener d T (α * T)) (g : SpaceTimePseudomeasure d T α) (k : Fin d → ℤ) :
    Continuous (duhamelPlusIntegrand' hT hα0 f g k) :=
  continuous_sum_finset Finset.univ fun n _ ↦ continuous_const.mul
    (((mulWienerPseudomeasure hT hα0 le_rfl (f n) g).coeff k).continuous.comp
      (continuous_clampIcc hT))

private lemma norm_duhamelPlusIntegrand'_le {d : ℕ} {T α : ℝ} (hT : 0 ≤ T) (hα0 : 0 ≤ α)
    (f : VecSpaceTimeWiener d T (α * T)) (g : SpaceTimePseudomeasure d T α)
    (k : Fin d → ℤ) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T) :
    ‖duhamelPlusIntegrand' hT hα0 f g k s‖ ≤
      freqNorm k * Real.exp (-α * s * freqNorm k) * ‖f‖ * ‖g‖ := by
  rw [duhamelPlusIntegrand', clampIcc_of_mem hT hs]
  calc ‖∑ n : Fin d, Complex.I * (k n : ℂ) *
        (mulWienerPseudomeasure hT hα0 le_rfl (f n) g).coeff k ⟨s, hs⟩‖
      ≤ ∑ n : Fin d, ‖Complex.I * (k n : ℂ) *
          (mulWienerPseudomeasure hT hα0 le_rfl (f n) g).coeff k ⟨s, hs⟩‖ := norm_sum_le _ _
    _ ≤ ∑ n : Fin d, freqNorm k * (Real.exp (-α * s * freqNorm k) * (‖f n‖ * ‖g‖)) := by
        refine Finset.sum_le_sum fun n _ ↦ ?_
        rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_intCast]
        have hpm := ((mulWienerPseudomeasure hT hα0 le_rfl (f n) g).exp_mul_norm_coeff_le_norm k
          ⟨s, hs⟩).trans (norm_mulWienerPseudomeasure_le hT hα0 le_rfl (f n) g)
        have hcoeff : ‖(mulWienerPseudomeasure hT hα0 le_rfl (f n) g).coeff k ⟨s, hs⟩‖ ≤
            Real.exp (-α * s * freqNorm k) * (‖f n‖ * ‖g‖) := by
          have hm := mul_le_mul_of_nonneg_left hpm (Real.exp_nonneg (-α * s * freqNorm k))
          have hexp1 : Real.exp (-α * s * freqNorm k) *
              (Real.exp (α * s * freqNorm k) *
                ‖(mulWienerPseudomeasure hT hα0 le_rfl (f n) g).coeff k ⟨s, hs⟩‖) =
              ‖(mulWienerPseudomeasure hT hα0 le_rfl (f n) g).coeff k ⟨s, hs⟩‖ := by
            rw [← mul_assoc, ← Real.exp_add]
            have h0 : -α * s * freqNorm k + α * s * freqNorm k = 0 := by ring
            rw [h0, Real.exp_zero, one_mul]
          rwa [hexp1] at hm
        exact mul_le_mul (abs_coord_le_freqNorm k n) hcoeff (norm_nonneg _) (freqNorm_nonneg k)
    _ = freqNorm k * Real.exp (-α * s * freqNorm k) * ‖f‖ * ‖g‖ := by
        simp_rw [← mul_assoc, mul_assoc _ ‖f _‖ ‖g‖, ← Finset.mul_sum, ← Finset.sum_mul,
          ← VecSpaceTimeWiener.norm_eq_sum]
        ring

private lemma norm_duhamelPlus_coeff_sub_le {d : ℕ} {T α σ : ℝ} (hT : 0 ≤ T) (hα0 : 0 < α)
    (hα1 : α < 1) (_hσ : 0 < σ) (f : VecSpaceTimeWiener d T (α * T))
    (g : SpaceTimePseudomeasure d T α) (k : Fin d → ℤ)
    {t₁ t₂ : Set.Icc (0 : ℝ) T} (htσ : σ ≤ (t₁ : ℝ)) (ht : (t₁ : ℝ) ≤ (t₂ : ℝ)) :
    ‖(duhamelPlus hT hα0.le hα1 f g).coeff k t₂ -
        (duhamelPlus hT hα0.le hα1 f g).coeff k t₁‖ ≤
      ((1 + 1 / (1 - α)) * (1 + freqNorm k) ^ 2 * Real.exp (-(α * σ) * freqNorm k) *
        ‖f‖ * ‖g‖) * ((t₂ : ℝ) - (t₁ : ℝ)) := by
  by_cases hk : k = 0
  · subst hk; simp only [duhamelPlus_coeff_zero, ContinuousMap.zero_apply, sub_self, norm_zero]
    exact mul_nonneg (by positivity) (sub_nonneg.2 ht)
  · have hk1 : 1 ≤ freqNorm k := one_le_freqNorm_of_ne_zero hk
    have hk_pos : 0 < freqNorm k := zero_lt_one.trans_le hk1
    have h1a : 0 < 1 - α := sub_pos.2 hα1
    have hka_pos : 0 < freqNorm k - α := sub_pos.2 (hα1.trans_le hk1)
    let c : ℝ := freqNorm k ^ 2 - α * freqNorm k
    have hc_eq : c = freqNorm k * (freqNorm k - α) := by dsimp only [c]; ring
    have hc_pos : 0 < c := by rw [hc_eq]; exact mul_pos hk_pos hka_pos
    let F : ℝ → ℝ → ℂ := fun t s ↦
      (Real.exp (-freqNorm k ^ 2 * (t - s)) : ℂ) *
        duhamelPlusIntegrand' hT hα0.le f g k s
    have hF_int (t a b : ℝ) : IntervalIntegrable (F t) volume a b :=
      ((Complex.continuous_ofReal.comp (Real.continuous_exp.comp
        (continuous_const.mul (continuous_const.sub continuous_id)))).mul
        (continuous_duhamelPlusIntegrand' hT hα0.le f g k)).intervalIntegrable a b
    have hcoeff_eq (t : Set.Icc (0 : ℝ) T) :
        (duhamelPlus hT hα0.le hα1 f g).coeff k t = ∫ s in (0 : ℝ)..(t : ℝ), F (t : ℝ) s := by
      rw [duhamelPlus_coeff]; rfl
    rw [hcoeff_eq, hcoeff_eq]
    have hsplit : (∫ s in (0 : ℝ)..(t₂ : ℝ), F (t₂ : ℝ) s) =
        (∫ s in (0 : ℝ)..(t₁ : ℝ), F (t₂ : ℝ) s) + ∫ s in (t₁ : ℝ)..(t₂ : ℝ), F (t₂ : ℝ) s :=
      (intervalIntegral.integral_add_adjacent_intervals (hF_int _ _ _) (hF_int _ _ _)).symm
    rw [hsplit, add_sub_right_comm]
    have hdiff_int : (∫ s in (0 : ℝ)..(t₁ : ℝ), F (t₂ : ℝ) s) -
        ∫ s in (0 : ℝ)..(t₁ : ℝ), F (t₁ : ℝ) s =
        ∫ s in (0 : ℝ)..(t₁ : ℝ), (F (t₂ : ℝ) s - F (t₁ : ℝ) s) :=
      (intervalIntegral.integral_sub (hF_int _ _ _) (hF_int _ _ _)).symm
    have hpiece2 : ‖∫ s in (t₁ : ℝ)..(t₂ : ℝ), F (t₂ : ℝ) s‖ ≤
        (freqNorm k * Real.exp (-(α * σ) * freqNorm k) * ‖f‖ * ‖g‖) * ((t₂ : ℝ) - (t₁ : ℝ)) := by
      let B₂ : ℝ := freqNorm k * Real.exp (-(α * σ) * freqNorm k) * ‖f‖ * ‖g‖
      have hint2 : ‖∫ s in (t₁ : ℝ)..(t₂ : ℝ), F (t₂ : ℝ) s‖ ≤ ∫ _s in (t₁ : ℝ)..(t₂ : ℝ), B₂ :=
        intervalIntegral.norm_integral_le_of_norm_le ht
          (Filter.Eventually.of_forall fun s hs ↦ ?_)
          (intervalIntegrable_const (μ := volume) (c := B₂))
      · refine hint2.trans_eq ?_
        rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
      · have hs_mem : s ∈ Set.Icc (0 : ℝ) T := ⟨t₁.2.1.trans hs.1.le, hs.2.trans t₂.2.2⟩
        dsimp only [F, B₂]
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _)]
        have hexp1 : Real.exp (-freqNorm k ^ 2 * ((t₂ : ℝ) - s)) ≤ 1 :=
          Real.exp_le_one_iff.2 (by nlinarith [sq_nonneg (freqNorm k), sub_nonneg.2 hs.2])
        have hexp2 : Real.exp (-α * s * freqNorm k) ≤ Real.exp (-(α * σ) * freqNorm k) :=
          Real.exp_le_exp.2 (by
            have hle : α * σ ≤ α * s := mul_le_mul_of_nonneg_left (htσ.trans hs.1.le) hα0.le
            nlinarith [freqNorm_nonneg k])
        exact (mul_le_mul hexp1 ((norm_duhamelPlusIntegrand'_le hT hα0.le f g k hs_mem).trans
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp2
            (freqNorm_nonneg k)) (norm_nonneg f)) (norm_nonneg g))) (norm_nonneg _)
          zero_le_one).trans_eq (one_mul _)
    let C₁ : ℝ := Real.exp (-freqNorm k ^ 2 * (t₁ : ℝ)) *
      (freqNorm k ^ 2 * ((t₂ : ℝ) - (t₁ : ℝ))) * (freqNorm k * ‖f‖ * ‖g‖)
    have hpiece1 : ‖∫ s in (0 : ℝ)..(t₁ : ℝ), (F (t₂ : ℝ) s - F (t₁ : ℝ) s)‖ ≤
        ((1 / (1 - α)) * freqNorm k ^ 2 * Real.exp (-(α * σ) * freqNorm k) * ‖f‖ * ‖g‖) *
          ((t₂ : ℝ) - (t₁ : ℝ)) := by
      have hmaj_int : IntervalIntegrable (fun s : ℝ ↦ C₁ * Real.exp (c * s)) volume 0 (t₁ : ℝ) :=
        (continuous_const.mul (Real.continuous_exp.comp
          (continuous_const.mul continuous_id))).intervalIntegrable 0 (t₁ : ℝ)
      have hint : ‖∫ s in (0 : ℝ)..(t₁ : ℝ), (F (t₂ : ℝ) s - F (t₁ : ℝ) s)‖ ≤
          ∫ s in (0 : ℝ)..(t₁ : ℝ), C₁ * Real.exp (c * s) :=
        intervalIntegral.norm_integral_le_of_norm_le t₁.2.1
          (Filter.Eventually.of_forall fun s hs ↦ ?_) hmaj_int
      · have heval : ∫ s in (0 : ℝ)..(t₁ : ℝ), C₁ * Real.exp (c * s) =
            C₁ * ((Real.exp (c * (t₁ : ℝ)) - 1) / c) := by
          have hpt : (fun s : ℝ ↦ C₁ * Real.exp (c * s)) = fun s ↦ C₁ • Real.exp (c * s) :=
            funext fun _ ↦ (smul_eq_mul _ _).symm
          rw [hpt, intervalIntegral.integral_smul, integral_exp_mul hc_pos.ne', mul_zero,
            Real.exp_zero, smul_eq_mul]
        refine (hint.trans_eq heval).trans ?_
        have hexp_prod : Real.exp (-freqNorm k ^ 2 * (t₁ : ℝ)) *
            (Real.exp (c * (t₁ : ℝ)) - 1) =
            Real.exp (-α * (t₁ : ℝ) * freqNorm k) * (1 - Real.exp (-c * (t₁ : ℝ))) := by
          have h1 : -freqNorm k ^ 2 * (t₁ : ℝ) + c * (t₁ : ℝ) = -α * (t₁ : ℝ) * freqNorm k := by
            dsimp only [c]; ring
          have h2 : -α * (t₁ : ℝ) * freqNorm k + -c * (t₁ : ℝ) = -freqNorm k ^ 2 * (t₁ : ℝ) := by
            dsimp only [c]; ring
          rw [mul_sub, ← Real.exp_add, h1, mul_one, mul_sub, mul_one, ← Real.exp_add, h2]
        have hcalc : C₁ * ((Real.exp (c * (t₁ : ℝ)) - 1) / c) =
            ((1 - Real.exp (-c * (t₁ : ℝ))) / (freqNorm k - α)) *
              (freqNorm k ^ 2 * Real.exp (-α * (t₁ : ℝ) * freqNorm k) * ‖f‖ * ‖g‖) *
              ((t₂ : ℝ) - (t₁ : ℝ)) := by
          dsimp only [C₁]
          calc Real.exp (-freqNorm k ^ 2 * (t₁ : ℝ)) * (freqNorm k ^ 2 * ((t₂ : ℝ) - (t₁ : ℝ))) *
                (freqNorm k * ‖f‖ * ‖g‖) * ((Real.exp (c * (t₁ : ℝ)) - 1) / c)
              = (Real.exp (-freqNorm k ^ 2 * (t₁ : ℝ)) * (Real.exp (c * (t₁ : ℝ)) - 1)) *
                  (freqNorm k / c) * (freqNorm k ^ 2 * ‖f‖ * ‖g‖ * ((t₂ : ℝ) - (t₁ : ℝ))) := by
                  ring
            _ = (Real.exp (-α * (t₁ : ℝ) * freqNorm k) * (1 - Real.exp (-c * (t₁ : ℝ)))) *
                  (1 / (freqNorm k - α)) *
                  (freqNorm k ^ 2 * ‖f‖ * ‖g‖ * ((t₂ : ℝ) - (t₁ : ℝ))) := by
                  rw [hexp_prod, hc_eq, div_mul_eq_div_div, div_self hk_pos.ne']
            _ = _ := by ring
        rw [hcalc]
        have hfrac : (1 - Real.exp (-c * (t₁ : ℝ))) / (freqNorm k - α) ≤ 1 / (1 - α) := by
          have hnum : 1 - Real.exp (-c * (t₁ : ℝ)) ≤ 1 := by
            linarith [Real.exp_pos (-c * (t₁ : ℝ))]
          exact (div_le_div_of_nonneg_right hnum hka_pos.le).trans
            (one_div_le_one_div_of_le h1a (sub_le_sub_right hk1 α))
        have hexp_σ : Real.exp (-α * (t₁ : ℝ) * freqNorm k) ≤ Real.exp (-(α * σ) * freqNorm k) :=
          Real.exp_le_exp.2 (by
            have hle : α * σ ≤ α * (t₁ : ℝ) := mul_le_mul_of_nonneg_left htσ hα0.le
            nlinarith [freqNorm_nonneg k])
        calc ((1 - Real.exp (-c * (t₁ : ℝ))) / (freqNorm k - α)) *
              (freqNorm k ^ 2 * Real.exp (-α * (t₁ : ℝ) * freqNorm k) * ‖f‖ * ‖g‖) *
              ((t₂ : ℝ) - (t₁ : ℝ))
            ≤ (1 / (1 - α)) *
                (freqNorm k ^ 2 * Real.exp (-(α * σ) * freqNorm k) * ‖f‖ * ‖g‖) *
                ((t₂ : ℝ) - (t₁ : ℝ)) :=
              mul_le_mul_of_nonneg_right (mul_le_mul hfrac (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp_σ (sq_nonneg _))
                  (norm_nonneg f)) (norm_nonneg g)) (by positivity) (one_div_nonneg.2 h1a.le))
                (sub_nonneg.2 ht)
          _ = ((1 / (1 - α)) * freqNorm k ^ 2 * Real.exp (-(α * σ) * freqNorm k) * ‖f‖ * ‖g‖) *
                ((t₂ : ℝ) - (t₁ : ℝ)) := by ring
      · have hs_mem : s ∈ Set.Icc (0 : ℝ) T := ⟨hs.1.le, hs.2.trans t₁.2.2⟩
        dsimp only [F, C₁]
        have hfac : (Real.exp (-freqNorm k ^ 2 * ((t₂ : ℝ) - s)) : ℂ) *
              duhamelPlusIntegrand' hT hα0.le f g k s -
            (Real.exp (-freqNorm k ^ 2 * ((t₁ : ℝ) - s)) : ℂ) *
              duhamelPlusIntegrand' hT hα0.le f g k s =
            ((Real.exp (-freqNorm k ^ 2 * ((t₂ : ℝ) - s)) -
              Real.exp (-freqNorm k ^ 2 * ((t₁ : ℝ) - s)) : ℝ) : ℂ) *
              duhamelPlusIntegrand' hT hα0.le f g k s := by push_cast; ring
        rw [hfac, norm_mul, Complex.norm_real, Real.norm_eq_abs]
        have hexp_fac :
            |Real.exp (-freqNorm k ^ 2 * ((t₂ : ℝ) - s)) -
              Real.exp (-freqNorm k ^ 2 * ((t₁ : ℝ) - s))| ≤
              Real.exp (-freqNorm k ^ 2 * (t₁ : ℝ)) * Real.exp (freqNorm k ^ 2 * s) *
                (freqNorm k ^ 2 * ((t₂ : ℝ) - (t₁ : ℝ))) := by
          have hadd : -freqNorm k ^ 2 * ((t₂ : ℝ) - s) =
              -freqNorm k ^ 2 * ((t₁ : ℝ) - s) + -freqNorm k ^ 2 * ((t₂ : ℝ) - (t₁ : ℝ)) := by
            ring
          have he : Real.exp (-freqNorm k ^ 2 * ((t₂ : ℝ) - s)) -
              Real.exp (-freqNorm k ^ 2 * ((t₁ : ℝ) - s)) =
              Real.exp (-freqNorm k ^ 2 * ((t₁ : ℝ) - s)) *
                (Real.exp (-freqNorm k ^ 2 * ((t₂ : ℝ) - (t₁ : ℝ))) - 1) := by
            rw [hadd, Real.exp_add]; ring
          have h1m : |Real.exp (-freqNorm k ^ 2 * ((t₂ : ℝ) - (t₁ : ℝ))) - 1| ≤
              freqNorm k ^ 2 * ((t₂ : ℝ) - (t₁ : ℝ)) := by
            rw [show -freqNorm k ^ 2 * ((t₂ : ℝ) - (t₁ : ℝ)) =
              -(freqNorm k ^ 2 * ((t₂ : ℝ) - (t₁ : ℝ))) by ring]
            have hle1 : Real.exp (-(freqNorm k ^ 2 * ((t₂ : ℝ) - (t₁ : ℝ)))) ≤ 1 :=
              Real.exp_le_one_iff.2 (by nlinarith [sq_nonneg (freqNorm k), sub_nonneg.2 ht])
            have hge := Real.one_sub_le_exp_neg (freqNorm k ^ 2 * ((t₂ : ℝ) - (t₁ : ℝ)))
            rw [abs_of_nonpos (sub_nonpos.2 hle1)]
            linarith
          have hsplit_exp : Real.exp (-freqNorm k ^ 2 * ((t₁ : ℝ) - s)) =
              Real.exp (-freqNorm k ^ 2 * (t₁ : ℝ)) * Real.exp (freqNorm k ^ 2 * s) := by
            rw [← Real.exp_add]; congr 1; ring
          rw [he, abs_mul, abs_of_pos (Real.exp_pos _), hsplit_exp]
          exact mul_le_mul_of_nonneg_left h1m (by positivity)
        have hI := norm_duhamelPlusIntegrand'_le hT hα0.le f g k hs_mem
        calc |Real.exp (-freqNorm k ^ 2 * ((t₂ : ℝ) - s)) -
              Real.exp (-freqNorm k ^ 2 * ((t₁ : ℝ) - s))| *
              ‖duhamelPlusIntegrand' hT hα0.le f g k s‖
            ≤ (Real.exp (-freqNorm k ^ 2 * (t₁ : ℝ)) * Real.exp (freqNorm k ^ 2 * s) *
                (freqNorm k ^ 2 * ((t₂ : ℝ) - (t₁ : ℝ)))) *
                (freqNorm k * Real.exp (-α * s * freqNorm k) * ‖f‖ * ‖g‖) :=
              mul_le_mul hexp_fac hI (norm_nonneg _) (by positivity)
          _ = Real.exp (-freqNorm k ^ 2 * (t₁ : ℝ)) * (freqNorm k ^ 2 * ((t₂ : ℝ) - (t₁ : ℝ))) *
                (freqNorm k * ‖f‖ * ‖g‖) *
                (Real.exp (freqNorm k ^ 2 * s) * Real.exp (-α * s * freqNorm k)) := by ring
          _ = Real.exp (-freqNorm k ^ 2 * (t₁ : ℝ)) * (freqNorm k ^ 2 * ((t₂ : ℝ) - (t₁ : ℝ))) *
                (freqNorm k * ‖f‖ * ‖g‖) * Real.exp (c * s) := by
              rw [← Real.exp_add]; congr 2; dsimp only [c]; ring
    have hsum_coef : freqNorm k * Real.exp (-(α * σ) * freqNorm k) * ‖f‖ * ‖g‖ +
        (1 / (1 - α)) * freqNorm k ^ 2 * Real.exp (-(α * σ) * freqNorm k) * ‖f‖ * ‖g‖ ≤
        (1 + 1 / (1 - α)) * (1 + freqNorm k) ^ 2 * Real.exp (-(α * σ) * freqNorm k) *
          ‖f‖ * ‖g‖ := by
      have hf1 : freqNorm k ≤ (1 + freqNorm k) ^ 2 := by nlinarith [freqNorm_nonneg k]
      have hf2 : freqNorm k ^ 2 ≤ (1 + freqNorm k) ^ 2 :=
        pow_le_pow_left₀ (freqNorm_nonneg k) (le_add_of_nonneg_left zero_le_one) 2
      have hnonneg : 0 ≤ Real.exp (-(α * σ) * freqNorm k) * ‖f‖ * ‖g‖ := by positivity
      calc freqNorm k * Real.exp (-(α * σ) * freqNorm k) * ‖f‖ * ‖g‖ +
            (1 / (1 - α)) * freqNorm k ^ 2 * Real.exp (-(α * σ) * freqNorm k) * ‖f‖ * ‖g‖
          = (freqNorm k + (1 / (1 - α)) * freqNorm k ^ 2) *
              (Real.exp (-(α * σ) * freqNorm k) * ‖f‖ * ‖g‖) := by ring
        _ ≤ ((1 + freqNorm k) ^ 2 + (1 / (1 - α)) * (1 + freqNorm k) ^ 2) *
              (Real.exp (-(α * σ) * freqNorm k) * ‖f‖ * ‖g‖) :=
            mul_le_mul_of_nonneg_right
              (add_le_add hf1 (mul_le_mul_of_nonneg_left hf2 (by positivity))) hnonneg
        _ = _ := by ring
    rw [hdiff_int]
    refine (norm_add_le _ _).trans ((add_le_add hpiece1 hpiece2).trans ?_)
    calc ((1 / (1 - α)) * freqNorm k ^ 2 * Real.exp (-(α * σ) * freqNorm k) * ‖f‖ * ‖g‖) *
            ((t₂ : ℝ) - (t₁ : ℝ)) +
          (freqNorm k * Real.exp (-(α * σ) * freqNorm k) * ‖f‖ * ‖g‖) *
            ((t₂ : ℝ) - (t₁ : ℝ))
        = (freqNorm k * Real.exp (-(α * σ) * freqNorm k) * ‖f‖ * ‖g‖ +
            (1 / (1 - α)) * freqNorm k ^ 2 * Real.exp (-(α * σ) * freqNorm k) * ‖f‖ * ‖g‖) *
            ((t₂ : ℝ) - (t₁ : ℝ)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hsum_coef (sub_nonneg.2 ht)

private lemma abs_mildSolution_m_time_sub_le {d : ℕ} {T α σ : ℝ} (hT : 0 < T) (hα0 : 0 < α)
    (hα1 : α < 1) (hσ : 0 < σ) (hσT : σ ≤ T)
    {f₁ f₂ g₁ : VecSpaceTimeWiener d T (α * T) → SpaceTimeWiener d T (α * T)}
    {g₂ : VecSpaceTimeWiener d T (α * T) → VecSpaceTimeWiener d T (α * T)}
    {cf₂ pf₂ cf₂' pf₂' cg₂ pg₂ cg₂' pg₂' : ℝ}
    (hf₂ : IsPowerLipschitz f₂ cf₂ pf₂ cf₂' pf₂') (hg₂ : IsPowerLipschitz g₂ cg₂ pg₂ cg₂' pg₂')
    {G : PseudomeasureSpace d (α * T) → WienerC1Space d (α * T)}
    {m₀ : PseudomeasureSpace d 0} {v : VecSpaceTimeWiener d T (α * T)}
    {m : SpaceTimePseudomeasure d T α} {Mᵥ M : ℝ}
    (hsol : IsMildSolution hT.le hα0.le hα1 f₁ g₁ f₂ g₂ G m₀ v m)
    (hv : ‖v‖ ≤ Mᵥ) (hm : ‖m‖ ≤ M) (x : Torus d) (t₁ t₂ : Set.Icc σ T) :
    |m.toContinuousMapOnIcc hα0 hσ hσT (x, t₁) - m.toContinuousMapOnIcc hα0 hσ hσT (x, t₂)| ≤
      (M * (∑' k : Fin d → ℤ, (1 + freqNorm k) ^ 2 * Real.exp (-σ * freqNorm k)) +
        (1 + 1 / (1 - α)) * (cf₂ * cg₂ * Mᵥ ^ (pf₂ + pg₂) * M) * M *
          (∑' k : Fin d → ℤ, (1 + freqNorm k) ^ 2 * Real.exp (-(α * σ) * freqNorm k))) *
        |(t₁ : ℝ) - (t₂ : ℝ)| := by
  wlog ht : (t₁ : ℝ) ≤ (t₂ : ℝ) generalizing t₁ t₂
  · rw [abs_sub_comm (m.toContinuousMapOnIcc hα0 hσ hσT (x, t₁)), abs_sub_comm (t₁ : ℝ)]
    exact this t₂ t₁ (le_of_not_ge ht)
  have hMᵥ : 0 ≤ Mᵥ := (norm_nonneg v).trans hv
  have hM : 0 ≤ M := (norm_nonneg m).trans hm
  have hpow_nonneg : 0 ≤ Mᵥ ^ (pf₂ + pg₂) := Real.rpow_nonneg hMᵥ _
  have h1a : 0 ≤ 1 + 1 / (1 - α) :=
    add_nonneg zero_le_one (one_div_nonneg.2 (sub_nonneg.2 hα1.le))
  rcases isPowerLipschitz_iff.1 hf₂ with ⟨hcf₂, hpf₂, _, _, _, _⟩
  rcases isPowerLipschitz_iff.1 hg₂ with ⟨hcg₂, hpg₂, _, _, _, _⟩
  have hcomm : m.toContinuousMapOnIcc hα0 hσ hσT (x, t₁) -
      m.toContinuousMapOnIcc hα0 hσ hσT (x, t₂) =
      -(m.toContinuousMapOnIcc hα0 hσ hσT (x, t₂) -
        m.toContinuousMapOnIcc hα0 hσ hσT (x, t₁)) := by ring
  rw [hcomm, abs_neg]
  let t₁' : Set.Icc (0 : ℝ) T := ⟨t₁.1, hσ.le.trans t₁.2.1, t₁.2.2⟩
  let t₂' : Set.Icc (0 : ℝ) T := ⟨t₂.1, hσ.le.trans t₂.2.1, t₂.2.2⟩
  have hm_eq : m = forwardHeatPM hT.le hα0.le hα1.le m₀ +
      duhamelPlus hT.le hα0.le hα1 (nonlocalHamiltonian2 hT.le hα0.le f₂ g₂ v m) m := by
    simpa [mfgMap2_def] using hsol.2
  have hm₀_norm : ‖m₀‖ ≤ M := by
    have hz := hsol.sliceZero_eq
    rw [← hz]; exact (m.norm_sliceZero_le hT.le).trans hm
  have hH₂_norm : ‖nonlocalHamiltonian2 hT.le hα0.le f₂ g₂ v m‖ ≤
      cf₂ * cg₂ * Mᵥ ^ (pf₂ + pg₂) * M :=
    (norm_nonlocalHamiltonian2_le hT.le hα0.le hf₂ hg₂ v m).trans <| mul_le_mul
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg v) hv (add_nonneg hpf₂ hpg₂))
        (mul_nonneg hcf₂ hcg₂)) hm (norm_nonneg m)
      (mul_nonneg (mul_nonneg hcf₂ hcg₂) hpow_nonneg)
  have hsum₁ : Summable fun k : Fin d → ℤ ↦ ‖m.coeff k t₁'‖ := by
    simpa [PseudomeasureSpace.torusFourierCoeff_toContinuousMapOfPos] using
      ((m.slice t₁').toWienerSpace (mul_pos hα0 (lt_of_lt_of_le hσ t₁.2.1))
        (mul_pos hα0 (lt_of_lt_of_le hσ t₁.2.1))).summable_norm_fourierCoeff le_rfl
  have hsum₂ : Summable fun k : Fin d → ℤ ↦ ‖m.coeff k t₂'‖ := by
    simpa [PseudomeasureSpace.torusFourierCoeff_toContinuousMapOfPos] using
      ((m.slice t₂').toWienerSpace (mul_pos hα0 (lt_of_lt_of_le hσ t₂.2.1))
        (mul_pos hα0 (lt_of_lt_of_le hσ t₂.2.1))).summable_norm_fourierCoeff le_rfl
  have hs₁ : Summable fun k : Fin d → ℤ ↦ m.coeff k t₁' * torusFourier k x :=
    Summable.of_norm (by simpa [norm_mul, norm_torusFourier_apply] using hsum₁)
  have hs₂ : Summable fun k : Fin d → ℤ ↦ m.coeff k t₂' * torusFourier k x :=
    Summable.of_norm (by simpa [norm_mul, norm_torusFourier_apply] using hsum₂)
  have hcoe₁ : (m.toContinuousMapOnIcc hα0 hσ hσT (x, t₁) : ℂ) =
      ∑' k : Fin d → ℤ, m.coeff k t₁' * torusFourier k x := by
    rw [SpaceTimePseudomeasure.toContinuousMapOnIcc_apply]
    simpa [PseudomeasureSpace.torusFourierCoeff_toContinuousMapOfPos] using
      torusFourier_inversion
        (f := (m.slice t₁').toContinuousMapOfPos (mul_pos hα0 (lt_of_lt_of_le hσ t₁.2.1)))
        (by simpa [PseudomeasureSpace.torusFourierCoeff_toContinuousMapOfPos] using hsum₁) x
  have hcoe₂ : (m.toContinuousMapOnIcc hα0 hσ hσT (x, t₂) : ℂ) =
      ∑' k : Fin d → ℤ, m.coeff k t₂' * torusFourier k x := by
    rw [SpaceTimePseudomeasure.toContinuousMapOnIcc_apply]
    simpa [PseudomeasureSpace.torusFourierCoeff_toContinuousMapOfPos] using
      torusFourier_inversion
        (f := (m.slice t₂').toContinuousMapOfPos (mul_pos hα0 (lt_of_lt_of_le hσ t₂.2.1)))
        (by simpa [PseudomeasureSpace.torusFourierCoeff_toContinuousMapOfPos] using hsum₂) x
  have hdiff : ((m.toContinuousMapOnIcc hα0 hσ hσT (x, t₂) -
      m.toContinuousMapOnIcc hα0 hσ hσT (x, t₁) : ℝ) : ℂ) =
      ∑' k : Fin d → ℤ, (m.coeff k t₂' - m.coeff k t₁') * torusFourier k x := by
    rw [Complex.ofReal_sub, hcoe₂, hcoe₁, ← hs₂.tsum_sub hs₁]
    congr 1 with k; rw [sub_mul]
  let a₁ : (Fin d → ℤ) → ℝ := fun k ↦
    M * |(t₁ : ℝ) - (t₂ : ℝ)| * ((1 + freqNorm k) ^ 2 * Real.exp (-σ * freqNorm k))
  let a₂ : (Fin d → ℤ) → ℝ := fun k ↦
    ((1 + 1 / (1 - α)) * (cf₂ * cg₂ * Mᵥ ^ (pf₂ + pg₂) * M) * M * |(t₁ : ℝ) - (t₂ : ℝ)|) *
      ((1 + freqNorm k) ^ 2 * Real.exp (-(α * σ) * freqNorm k))
  have ha₁_base : Summable fun k : Fin d → ℤ ↦
      (1 + freqNorm k) ^ 2 * Real.exp (-σ * freqNorm k) :=
    summable_one_add_freqNorm_pow_mul_exp (d := d) 2 hσ
  have ha₂_base : Summable fun k : Fin d → ℤ ↦
      (1 + freqNorm k) ^ 2 * Real.exp (-(α * σ) * freqNorm k) :=
    summable_one_add_freqNorm_pow_mul_exp (d := d) 2 (mul_pos hα0 hσ)
  have ha₁_sum : Summable a₁ := ha₁_base.mul_left (M * |(t₁ : ℝ) - (t₂ : ℝ)|)
  have ha₂_sum : Summable a₂ :=
    ha₂_base.mul_left
      ((1 + 1 / (1 - α)) * (cf₂ * cg₂ * Mᵥ ^ (pf₂ + pg₂) * M) * M * |(t₁ : ℝ) - (t₂ : ℝ)|)
  have hterm_le (k : Fin d → ℤ) :
      ‖(m.coeff k t₂' - m.coeff k t₁') * torusFourier k x‖ ≤ a₁ k + a₂ k := by
    rw [norm_mul, norm_torusFourier_apply, mul_one]
    have hsplit_c : m.coeff k t₂' - m.coeff k t₁' =
        ((forwardHeatPM hT.le hα0.le hα1.le m₀).coeff k t₂' -
          (forwardHeatPM hT.le hα0.le hα1.le m₀).coeff k t₁') +
        ((duhamelPlus hT.le hα0.le hα1 (nonlocalHamiltonian2 hT.le hα0.le f₂ g₂ v m) m).coeff
            k t₂' -
          (duhamelPlus hT.le hα0.le hα1 (nonlocalHamiltonian2 hT.le hα0.le f₂ g₂ v m) m).coeff
            k t₁') := by
      conv_lhs => rw [hm_eq]; simp only [SpaceTimePseudomeasure.add_coeff, ContinuousMap.add_apply]
      ring
    have hterm1 : ‖(forwardHeatPM hT.le hα0.le hα1.le m₀).coeff k t₂' -
        (forwardHeatPM hT.le hα0.le hα1.le m₀).coeff k t₁'‖ ≤ a₁ k := by
      rw [forwardHeatPM_coeff, forwardHeatPM_coeff, ← sub_mul, norm_mul, ← Complex.ofReal_sub,
        Complex.norm_real, Real.norm_eq_abs]
      have hm₀k : ‖m₀.coeff k‖ ≤ M := (m₀.norm_coeff_le_norm le_rfl k).trans hm₀_norm
      by_cases hk : k = 0
      · subst hk; simp only [freqNorm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
          zero_pow, neg_zero, zero_mul, Real.exp_zero, sub_self, abs_zero, zero_mul]
        exact mul_nonneg (mul_nonneg hM (abs_nonneg _))
          (mul_nonneg (sq_nonneg _) (Real.exp_nonneg _))
      · have hk1 : 1 ≤ freqNorm k := one_le_freqNorm_of_ne_zero hk
        have hfk_sq : freqNorm k ≤ freqNorm k ^ 2 := by nlinarith [hk1]
        have hexp_diff := abs_real_exp_neg_mul_sub_le (sq_nonneg (freqNorm k)) t₂.2.1 t₁.2.1
        have hexp_cmp : Real.exp (-freqNorm k ^ 2 * σ) ≤ Real.exp (-σ * freqNorm k) :=
          Real.exp_le_exp.2 (by nlinarith [hfk_sq, hσ.le])
        have hsq : freqNorm k ^ 2 ≤ (1 + freqNorm k) ^ 2 :=
          pow_le_pow_left₀ (freqNorm_nonneg k) (le_add_of_nonneg_left zero_le_one) 2
        calc |Real.exp (-freqNorm k ^ 2 * (t₂ : ℝ)) - Real.exp (-freqNorm k ^ 2 * (t₁ : ℝ))| *
              ‖m₀.coeff k‖
            ≤ (freqNorm k ^ 2 * Real.exp (-freqNorm k ^ 2 * σ) * |(t₂ : ℝ) - (t₁ : ℝ)|) * M :=
              mul_le_mul hexp_diff hm₀k (norm_nonneg _)
                (mul_nonneg (mul_nonneg (sq_nonneg _) (Real.exp_nonneg _)) (abs_nonneg _))
          _ ≤ ((1 + freqNorm k) ^ 2 * Real.exp (-σ * freqNorm k) * |(t₁ : ℝ) - (t₂ : ℝ)|) *
                M := by
              rw [abs_sub_comm (t₂ : ℝ)]
              exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
                (mul_le_mul hsq hexp_cmp (Real.exp_nonneg _) (sq_nonneg _)) (abs_nonneg _)) hM
          _ = a₁ k := by dsimp only [a₁]; ring
    have hterm2 : ‖(duhamelPlus hT.le hα0.le hα1
          (nonlocalHamiltonian2 hT.le hα0.le f₂ g₂ v m) m).coeff k t₂' -
        (duhamelPlus hT.le hα0.le hα1
          (nonlocalHamiltonian2 hT.le hα0.le f₂ g₂ v m) m).coeff k t₁'‖ ≤ a₂ k := by
      have hd := norm_duhamelPlus_coeff_sub_le hT.le hα0 hα1 hσ
        (nonlocalHamiltonian2 hT.le hα0.le f₂ g₂ v m) m k (t₁ := t₁') (t₂ := t₂') t₁.2.1 ht
      refine hd.trans ?_
      rw [← abs_of_nonneg (sub_nonneg.2 ht), abs_sub_comm (t₂ : ℝ)]
      have hcoef : (1 + 1 / (1 - α)) * (1 + freqNorm k) ^ 2 * Real.exp (-(α * σ) * freqNorm k) *
          ‖nonlocalHamiltonian2 hT.le hα0.le f₂ g₂ v m‖ * ‖m‖ ≤
          ((1 + 1 / (1 - α)) * (cf₂ * cg₂ * Mᵥ ^ (pf₂ + pg₂) * M) * M) *
            ((1 + freqNorm k) ^ 2 * Real.exp (-(α * σ) * freqNorm k)) := by
        calc _ = ((1 + 1 / (1 - α)) * ‖nonlocalHamiltonian2 hT.le hα0.le f₂ g₂ v m‖ * ‖m‖) *
              ((1 + freqNorm k) ^ 2 * Real.exp (-(α * σ) * freqNorm k)) := by ring
          _ ≤ ((1 + 1 / (1 - α)) * (cf₂ * cg₂ * Mᵥ ^ (pf₂ + pg₂) * M) * M) *
              ((1 + freqNorm k) ^ 2 * Real.exp (-(α * σ) * freqNorm k)) :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul (mul_le_mul_of_nonneg_left hH₂_norm h1a) hm (norm_nonneg m)
                  (mul_nonneg h1a (mul_nonneg (mul_nonneg (mul_nonneg hcf₂ hcg₂) hpow_nonneg) hM)))
                (mul_nonneg (sq_nonneg _) (Real.exp_nonneg _))
      exact (mul_le_mul_of_nonneg_right hcoef (abs_nonneg _)).trans_eq (by dsimp only [a₂]; ring)
    rw [hsplit_c]; exact (norm_add_le _ _).trans (add_le_add hterm1 hterm2)
  have hterm_sum := Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_le (ha₁_sum.add ha₂_sum)
  rw [← Real.norm_eq_abs, ← Complex.norm_real, hdiff]
  refine (norm_tsum_le_tsum_norm hterm_sum).trans
    ((hterm_sum.tsum_le_tsum hterm_le (ha₁_sum.add ha₂_sum)).trans_eq ?_)
  rw [ha₁_sum.tsum_add ha₂_sum]
  dsimp only [a₁, a₂]
  rw [ha₁_base.tsum_mul_left, ha₂_base.tsum_mul_left]
  ring

/-- Uniform space-time Lipschitz bound for the synthesized density of `m` on
$\mathbb{T}^d \times [\sigma, T]$ (`0 < σ ≤ T`, `0 < α < 1`) for any mild solution bounded by
`(Mᵥ, M)`. -/
theorem abs_mildSolution_m_sub_le {d : ℕ} {T α σ : ℝ} (hT : 0 < T) (hα0 : 0 < α) (hα1 : α < 1)
    (hσ : 0 < σ) (hσT : σ ≤ T)
    {f₁ f₂ g₁ : VecSpaceTimeWiener d T (α * T) → SpaceTimeWiener d T (α * T)}
    {g₂ : VecSpaceTimeWiener d T (α * T) → VecSpaceTimeWiener d T (α * T)}
    {cf₂ pf₂ cf₂' pf₂' cg₂ pg₂ cg₂' pg₂' : ℝ}
    (hf₂ : IsPowerLipschitz f₂ cf₂ pf₂ cf₂' pf₂') (hg₂ : IsPowerLipschitz g₂ cg₂ pg₂ cg₂' pg₂')
    {G : PseudomeasureSpace d (α * T) → WienerC1Space d (α * T)}
    {m₀ : PseudomeasureSpace d 0} {v : VecSpaceTimeWiener d T (α * T)}
    {m : SpaceTimePseudomeasure d T α} {Mᵥ M : ℝ}
    (hsol : IsMildSolution hT.le hα0.le hα1 f₁ g₁ f₂ g₂ G m₀ v m)
    (hv : ‖v‖ ≤ Mᵥ) (hm : ‖m‖ ≤ M) (p q : Torus d × Set.Icc σ T) :
    |m.toContinuousMapOnIcc hα0 hσ hσT p - m.toContinuousMapOnIcc hα0 hσ hσT q| ≤
      (Real.sqrt d * M *
          (∑' k : Fin d → ℤ, (1 + freqNorm k) * Real.exp (-(α * σ) * freqNorm k)) +
        (M * (∑' k : Fin d → ℤ, (1 + freqNorm k) ^ 2 * Real.exp (-σ * freqNorm k)) +
          (1 + 1 / (1 - α)) * (cf₂ * cg₂ * Mᵥ ^ (pf₂ + pg₂) * M) * M *
            (∑' k : Fin d → ℤ, (1 + freqNorm k) ^ 2 * Real.exp (-(α * σ) * freqNorm k)))) *
        dist p q := by
  have hMᵥ : 0 ≤ Mᵥ := (norm_nonneg v).trans hv
  have hM : 0 ≤ M := (norm_nonneg m).trans hm
  have hpow_nonneg : 0 ≤ Mᵥ ^ (pf₂ + pg₂) := Real.rpow_nonneg hMᵥ _
  have h1a : 0 ≤ 1 + 1 / (1 - α) :=
    add_nonneg zero_le_one (one_div_nonneg.2 (sub_nonneg.2 hα1.le))
  rcases isPowerLipschitz_iff.1 hf₂ with ⟨hcf₂, _, _, _, _, _⟩
  rcases isPowerLipschitz_iff.1 hg₂ with ⟨hcg₂, _, _, _, _, _⟩
  have hspace :
      |m.toContinuousMapOnIcc hα0 hσ hσT (p.1, p.2) -
          m.toContinuousMapOnIcc hα0 hσ hσT (q.1, p.2)| ≤
        (Real.sqrt d * M *
          ∑' k : Fin d → ℤ, (1 + freqNorm k) * Real.exp (-(α * σ) * freqNorm k)) *
          dist p.1 q.1 :=
    (abs_m_spatial_sub_le hα0 hσ hσT m p.1 q.1 p.2).trans <|
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hm (Real.sqrt_nonneg d))
        (tsum_nonneg fun k ↦
          mul_nonneg (add_nonneg zero_le_one (freqNorm_nonneg k)) (Real.exp_nonneg _))) dist_nonneg
  have htime := abs_mildSolution_m_time_sub_le hT hα0 hα1 hσ hσT hf₂ hg₂ hsol hv hm q.1 p.2 q.2
  have hdist1 : dist p.1 q.1 ≤ dist p q := le_max_left _ _
  have hdist2 : |(p.2 : ℝ) - (q.2 : ℝ)| ≤ dist p q := by
    rw [← Real.dist_eq, ← Subtype.dist_eq]; exact le_max_right _ _
  calc |m.toContinuousMapOnIcc hα0 hσ hσT p - m.toContinuousMapOnIcc hα0 hσ hσT q|
      = |(m.toContinuousMapOnIcc hα0 hσ hσT (p.1, p.2) -
            m.toContinuousMapOnIcc hα0 hσ hσT (q.1, p.2)) +
          (m.toContinuousMapOnIcc hα0 hσ hσT (q.1, p.2) -
            m.toContinuousMapOnIcc hα0 hσ hσT (q.1, q.2))| := congrArg abs (by ring)
    _ ≤ |m.toContinuousMapOnIcc hα0 hσ hσT (p.1, p.2) -
          m.toContinuousMapOnIcc hα0 hσ hσT (q.1, p.2)| +
        |m.toContinuousMapOnIcc hα0 hσ hσT (q.1, p.2) -
          m.toContinuousMapOnIcc hα0 hσ hσT (q.1, q.2)| := abs_add_le _ _
    _ ≤ (Real.sqrt d * M *
          ∑' k : Fin d → ℤ, (1 + freqNorm k) * Real.exp (-(α * σ) * freqNorm k)) * dist p.1 q.1 +
        (M * (∑' k : Fin d → ℤ, (1 + freqNorm k) ^ 2 * Real.exp (-σ * freqNorm k)) +
          (1 + 1 / (1 - α)) * (cf₂ * cg₂ * Mᵥ ^ (pf₂ + pg₂) * M) * M *
            (∑' k : Fin d → ℤ, (1 + freqNorm k) ^ 2 * Real.exp (-(α * σ) * freqNorm k))) *
          |(p.2 : ℝ) - (q.2 : ℝ)| := add_le_add hspace htime
    _ ≤ (Real.sqrt d * M *
          ∑' k : Fin d → ℤ, (1 + freqNorm k) * Real.exp (-(α * σ) * freqNorm k)) * dist p q +
        (M * (∑' k : Fin d → ℤ, (1 + freqNorm k) ^ 2 * Real.exp (-σ * freqNorm k)) +
          (1 + 1 / (1 - α)) * (cf₂ * cg₂ * Mᵥ ^ (pf₂ + pg₂) * M) * M *
            (∑' k : Fin d → ℤ, (1 + freqNorm k) ^ 2 * Real.exp (-(α * σ) * freqNorm k))) *
          dist p q :=
        add_le_add
          (mul_le_mul_of_nonneg_left hdist1 (mul_nonneg (mul_nonneg (Real.sqrt_nonneg d) hM)
            (tsum_nonneg fun k ↦
              mul_nonneg (add_nonneg zero_le_one (freqNorm_nonneg k)) (Real.exp_nonneg _))))
          (mul_le_mul_of_nonneg_left hdist2 (add_nonneg (mul_nonneg hM
            (tsum_nonneg fun _ ↦ mul_nonneg (sq_nonneg _) (Real.exp_nonneg _)))
            (mul_nonneg (mul_nonneg (mul_nonneg h1a
              (mul_nonneg (mul_nonneg (mul_nonneg hcf₂ hcg₂) hpow_nonneg) hM)) hM)
              (tsum_nonneg fun _ ↦ mul_nonneg (sq_nonneg _) (Real.exp_nonneg _)))))
    _ = _ := by ring

/-! ### 4. Arzelà–Ascoli and Simultaneous Diagonal Subsequence Extraction -/

private lemma equicontinuous_of_uniform_lipschitz {X ι : Type*} [PseudoMetricSpace X]
    (F : ι → C(X, ℝ)) {L : ℝ} (hL : 0 ≤ L)
    (hlip : ∀ i (p q : X), |F i p - F i q| ≤ L * dist p q) :
    Equicontinuous fun i : ι ↦ ⇑(F i) := by
  intro p
  rw [Metric.equicontinuousAt_iff]
  intro ε hε
  refine ⟨ε / (L + 1), div_pos hε (by linarith), fun q hq i ↦ ?_⟩
  rw [Real.dist_eq, abs_sub_comm]
  have h1 : |F i q - F i p| ≤ L * dist q p := hlip i q p
  have h2 : L * dist q p < ε := by
    calc L * dist q p ≤ L * (ε / (L + 1)) := mul_le_mul_of_nonneg_left hq.le hL
      _ < (L + 1) * (ε / (L + 1)) :=
          mul_lt_mul_of_pos_right (lt_add_one L) (div_pos hε (by linarith))
      _ = ε := mul_div_cancel₀ ε (by linarith : L + 1 ≠ 0)
  exact h1.trans_lt h2

private lemma exists_subseq_compact_continuousMap {X : Type*} [PseudoMetricSpace X]
    (f : ℕ → C(X, ℝ)) {B L : ℝ} (_hB : 0 ≤ B) (hL : 0 ≤ L)
    (hbdd : ∀ n (p : X), |f n p| ≤ B) (hlip : ∀ n (p q : X), |f n p - f n q| ≤ L * dist p q) :
    IsCompact (closure (Set.range f)) ∧ ∀ n, f n ∈ closure (Set.range f) := by
  refine ⟨ArzelaAscoli.isCompact_closure_range_of_equicontinuous
    (equicontinuous_of_uniform_lipschitz f hL hlip) fun p ↦ ⟨Set.Icc (-B) B, isCompact_Icc,
      fun n ↦ abs_le.1 (hbdd n p)⟩, fun n ↦ subset_closure (Set.mem_range_self n)⟩

private lemma exists_strictMono_subseq_diag {X : ℕ → Type*} [∀ j, TopologicalSpace (X j)]
    [∀ j, FirstCountableTopology (X j)] {s : ∀ j, Set (X j)} (hs : ∀ j, IsCompact (s j))
    (u : ∀ j, ℕ → X j) (hu : ∀ j n, u j n ∈ s j) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ j, ∃ a ∈ s j, Tendsto (fun k ↦ u j (φ k)) atTop (𝓝 a) := by
  let S (j : ℕ) := Σ' (φ : ℕ → ℕ) (a : X j),
    StrictMono φ ∧ a ∈ s j ∧ Tendsto (fun k ↦ u j (φ k)) atTop (𝓝 a)
  let step : ∀ j : ℕ, S j := fun j ↦ Nat.recOn j
    (by
      choose a ha ψ hψ hlim using (hs 0).tendsto_subseq (hu 0)
      exact ⟨ψ, a, hψ, ha, hlim⟩)
    fun j prev ↦ by
      choose a ha ψ hψ hlim using (hs (j + 1)).tendsto_subseq fun k ↦ hu (j + 1) (prev.1 k)
      exact ⟨prev.1 ∘ ψ, a, prev.2.2.1.comp hψ, ha, hlim⟩
  let φ : ℕ → ℕ := fun k ↦ (step k).1 k
  have hstep_rel (j : ℕ) : ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ (step (j + 1)).1 = (step j).1 ∘ ψ := by
    dsimp only [step]
    set hsub := (hs (j + 1)).tendsto_subseq fun k ↦ hu (j + 1) ((step j).1 k)
    refine ⟨Classical.choose hsub.choose_spec.2,
      (Classical.choose_spec hsub.choose_spec.2).1, rfl⟩
  have hcomp_le : ∀ j m : ℕ, j ≤ m →
      ∃ ρ : ℕ → ℕ, StrictMono ρ ∧ (step m).1 = (step j).1 ∘ ρ := by
    intro j m hjm
    induction hjm with
    | refl => exact ⟨id, strictMono_id, rfl⟩
    | step _ ih =>
      obtain ⟨ρ, hρ, hfe⟩ := ih
      obtain ⟨ψ, hψ, hsucc⟩ := hstep_rel _
      exact ⟨ρ ∘ ψ, hρ.comp hψ, by rw [hsucc, hfe, Function.comp_assoc]⟩
  have hφ_mono : StrictMono φ := strictMono_nat_of_lt_succ fun k ↦ by
    obtain ⟨ψ, hψ, hsucc⟩ := hstep_rel k
    dsimp only [φ]; rw [hsucc, Function.comp_apply]
    exact (step k).2.2.1 (lt_of_le_of_lt (hψ.id_le k) (hψ (Nat.lt_succ_self k)))
  refine ⟨φ, hφ_mono, fun j ↦ ⟨(step j).2.1, (step j).2.2.2.1, ?_⟩⟩
  have hlim_j := (step j).2.2.2.2
  rw [tendsto_atTop_nhds] at hlim_j ⊢
  intro U haU hU
  obtain ⟨N, hN⟩ := hlim_j U haU hU
  refine ⟨max j N, fun k hk ↦ ?_⟩
  obtain ⟨ρ, hρ, hfe⟩ := hcomp_le j k ((le_max_left j N).trans hk)
  dsimp only [φ]; rw [hfe, Function.comp_apply]
  exact hN (ρ k) (((le_max_right j N).trans hk).trans (hρ.id_le k))

/-- Simultaneous Arzelà–Ascoli diagonal subsequence extraction for uniformly bounded sequences of
mild solutions `(vSeq, mSeq)` on `Torus d × [0, T]` and `Torus d × [T / (j + 2), T]`. -/
theorem exists_subseq_uniform_limit_mildSolution {d : ℕ} {T α : ℝ}
    (hT : 0 < T) (hα0 : 0 < α) (hα1 : α < 1)
    {f₁ f₂ g₁ : VecSpaceTimeWiener d T (α * T) → SpaceTimeWiener d T (α * T)}
    {g₂ : VecSpaceTimeWiener d T (α * T) → VecSpaceTimeWiener d T (α * T)}
    {cf₁ pf₁ cf₁' pf₁' cg₁ pg₁ cg₁' pg₁' cf₂ pf₂ cf₂' pf₂' cg₂ pg₂ cg₂' pg₂' : ℝ}
    (hf₁ : IsPowerLipschitz f₁ cf₁ pf₁ cf₁' pf₁') (hg₁ : IsPowerLipschitz g₁ cg₁ pg₁ cg₁' pg₁')
    (hf₂ : IsPowerLipschitz f₂ cf₂ pf₂ cf₂' pf₂') (hg₂ : IsPowerLipschitz g₂ cg₂ pg₂ cg₂' pg₂')
    {G : PseudomeasureSpace d (α * T) → WienerC1Space d (α * T)}
    {Ψ₁ Ψ₂ : ℝ → ℝ} {cG cTildeG : ℝ} (hG : PayoffAssumption G Ψ₁ Ψ₂ cG cTildeG)
    {m₀Seq : ℕ → PseudomeasureSpace d 0}
    {vSeq : ℕ → VecSpaceTimeWiener d T (α * T)}
    {mSeq : ℕ → SpaceTimePseudomeasure d T α} {Mᵥ M : ℝ}
    (hsol : ∀ n, IsMildSolution hT.le hα0.le hα1 f₁ g₁ f₂ g₂ G (m₀Seq n) (vSeq n) (mSeq n))
    (hv : ∀ n, ‖vSeq n‖ ≤ Mᵥ) (hm : ∀ n, ‖mSeq n‖ ≤ M) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      (∃ vLim : Fin d → C(Torus d × Set.Icc (0 : ℝ) T, ℝ), ∀ i : Fin d,
        Tendsto (fun k ↦ (vSeq (φ k) i).toContinuousMap) atTop (𝓝 (vLim i))) ∧
      (∀ j : ℕ,
        let σ := T / ((j : ℝ) + 2)
        have hσ : 0 < σ := div_pos hT (by positivity)
        have hσT : σ ≤ T := div_le_self hT.le (by linarith)
        ∃ mLim : C(Torus d × Set.Icc σ T, ℝ),
          Tendsto (fun k ↦ (mSeq (φ k)).toContinuousMapOnIcc hα0 hσ hσT) atTop (𝓝 mLim)) := by
  have hMᵥ : 0 ≤ Mᵥ := (norm_nonneg (vSeq 0)).trans (hv 0)
  have hM : 0 ≤ M := (norm_nonneg (mSeq 0)).trans (hm 0)
  have hβ : 0 < α * T := mul_pos hα0 hT
  rcases isPowerLipschitz_iff.1 hf₁ with ⟨hcf₁, _, _, _, _, _⟩
  rcases isPowerLipschitz_iff.1 hg₁ with ⟨hcg₁, _, _, _, _, _⟩
  rcases isPowerLipschitz_iff.1 hf₂ with ⟨hcf₂, hpf₂, _, _, _, _⟩
  rcases isPowerLipschitz_iff.1 hg₂ with ⟨hcg₂, hpg₂, _, _, _, _⟩
  rcases payoffAssumption_iff.1 hG with ⟨⟨_, _, hΨ₁_nonneg⟩, _, hcG, _, _, _⟩
  have hpow1_nonneg : 0 ≤ Mᵥ ^ (pf₁ + pg₁) := Real.rpow_nonneg hMᵥ _
  have hpow2_nonneg : 0 ≤ Mᵥ ^ (pf₂ + pg₂) := Real.rpow_nonneg hMᵥ _
  have h1a : 0 ≤ 1 + 1 / (1 - α) :=
    add_nonneg zero_le_one (one_div_nonneg.2 (sub_nonneg.2 hα1.le))
  let Lv : ℝ := (Real.sqrt d / (α * T)) * Mᵥ +
    ((2 / (α * T) ^ 2) * (cG * M * Ψ₁ M) +
      (2 / (α * T)) * (cf₁ * cg₁ * Mᵥ ^ (pf₁ + pg₁) * M))
  have hLv0 : 0 ≤ Lv := add_nonneg (mul_nonneg (div_nonneg (Real.sqrt_nonneg d) hβ.le) hMᵥ)
    (add_nonneg (mul_nonneg (div_nonneg zero_le_two (sq_nonneg _))
      (mul_nonneg (mul_nonneg hcG hM) (hΨ₁_nonneg M hM)))
      (mul_nonneg (div_nonneg zero_le_two hβ.le)
        (mul_nonneg (mul_nonneg (mul_nonneg hcf₁ hcg₁) hpow1_nonneg) hM)))
  have hv_comp : ∀ i : Fin d,
      IsCompact (closure (Set.range fun n ↦ (vSeq n i).toContinuousMap)) ∧
        ∀ n, (vSeq n i).toContinuousMap ∈
          closure (Set.range fun n ↦ (vSeq n i).toContinuousMap) := fun i ↦
    exists_subseq_compact_continuousMap (fun n ↦ (vSeq n i).toContinuousMap) hMᵥ hLv0
      (fun n p ↦ (SpaceTimeWiener.abs_apply_le_norm hβ.le (vSeq n i) p).trans
        ((VecSpaceTimeWiener.norm_apply_le (vSeq n) i).trans (hv n)))
      (fun n p q ↦ abs_mildSolution_v_sub_le hT hα0 hα1 hf₁ hg₁ hG (hsol n) (hv n) (hm n) i p q)
  let sV : Set (Fin d → C(Torus d × Set.Icc (0 : ℝ) T, ℝ)) :=
    Set.univ.pi fun i ↦ closure (Set.range fun n ↦ (vSeq n i).toContinuousMap)
  have hsV : IsCompact sV := isCompact_univ_pi fun i ↦ (hv_comp i).1
  have huV (n : ℕ) : (fun i ↦ (vSeq n i).toContinuousMap) ∈ sV := fun i _ ↦ (hv_comp i).2 n
  obtain ⟨vLim, _, φ₀, hφ₀_mono, hv_lim⟩ := hsV.tendsto_subseq huV
  let σFn : ℕ → ℝ := fun j ↦ T / ((j : ℝ) + 2)
  have hσPos (j : ℕ) : 0 < σFn j := div_pos hT (by positivity)
  have hσLe (j : ℕ) : σFn j ≤ T := div_le_self hT.le (by linarith)
  let Bm (j : ℕ) : ℝ := M * ∑' k : Fin d → ℤ, Real.exp (-(α * σFn j) * freqNorm k)
  let Lm (j : ℕ) : ℝ :=
    Real.sqrt d * M *
        (∑' k : Fin d → ℤ, (1 + freqNorm k) * Real.exp (-(α * σFn j) * freqNorm k)) +
      (M * (∑' k : Fin d → ℤ, (1 + freqNorm k) ^ 2 * Real.exp (-σFn j * freqNorm k)) +
        (1 + 1 / (1 - α)) * (cf₂ * cg₂ * Mᵥ ^ (pf₂ + pg₂) * M) * M *
          (∑' k : Fin d → ℤ, (1 + freqNorm k) ^ 2 * Real.exp (-(α * σFn j) * freqNorm k)))
  have hBm0 (j : ℕ) : 0 ≤ Bm j := mul_nonneg hM (tsum_nonneg fun _ ↦ Real.exp_nonneg _)
  have hLm0 (j : ℕ) : 0 ≤ Lm j :=
    add_nonneg
      (mul_nonneg (mul_nonneg (Real.sqrt_nonneg d) hM)
        (tsum_nonneg fun k ↦
          mul_nonneg (add_nonneg zero_le_one (freqNorm_nonneg k)) (Real.exp_nonneg _)))
      (add_nonneg
        (mul_nonneg hM
          (tsum_nonneg fun _ ↦ mul_nonneg (sq_nonneg _) (Real.exp_nonneg _)))
        (mul_nonneg
          (mul_nonneg
            (mul_nonneg h1a (mul_nonneg (mul_nonneg (mul_nonneg hcf₂ hcg₂) hpow2_nonneg) hM)) hM)
          (tsum_nonneg fun _ ↦ mul_nonneg (sq_nonneg _) (Real.exp_nonneg _))))
  have hm_comp (j : ℕ) :
      IsCompact (closure (Set.range fun n ↦
        (mSeq n).toContinuousMapOnIcc hα0 (hσPos j) (hσLe j))) ∧
        ∀ n, (mSeq n).toContinuousMapOnIcc hα0 (hσPos j) (hσLe j) ∈
          closure (Set.range fun n ↦
            (mSeq n).toContinuousMapOnIcc hα0 (hσPos j) (hσLe j)) :=
    exists_subseq_compact_continuousMap
      (fun n ↦ (mSeq n).toContinuousMapOnIcc hα0 (hσPos j) (hσLe j)) (hBm0 j) (hLm0 j)
      (fun n p ↦ ((mSeq n).toContinuousMapOnIcc hα0 (hσPos j) (hσLe j)).norm_coe_le_norm p |>.trans
        (((mSeq n).norm_toContinuousMapOnIcc_le hα0 (hσPos j) (hσLe j)).trans
          (mul_le_mul_of_nonneg_right (hm n) (tsum_nonneg fun _ ↦ Real.exp_nonneg _))))
      (fun n p q ↦ abs_mildSolution_m_sub_le hT hα0 hα1 (hσPos j) (hσLe j) hf₂ hg₂
        (hsol n) (hv n) (hm n) p q)
  let sM (j : ℕ) : Set (C(Torus d × Set.Icc (σFn j) T, ℝ)) :=
    closure (Set.range fun n ↦ (mSeq n).toContinuousMapOnIcc hα0 (hσPos j) (hσLe j))
  let uM (j k : ℕ) : C(Torus d × Set.Icc (σFn j) T, ℝ) :=
    (mSeq (φ₀ k)).toContinuousMapOnIcc hα0 (hσPos j) (hσLe j)
  have huM (j k : ℕ) : uM j k ∈ sM j := (hm_comp j).2 (φ₀ k)
  obtain ⟨ψ, hψ_mono, hdiag⟩ :=
    exists_strictMono_subseq_diag (fun j ↦ (hm_comp j).1) uM huM
  refine ⟨φ₀ ∘ ψ, hφ₀_mono.comp hψ_mono,
    ⟨vLim, fun i ↦ ((continuous_apply i).continuousAt.tendsto.comp hv_lim).comp
      hψ_mono.tendsto_atTop⟩,
    fun j ↦ ?_⟩
  obtain ⟨mLim, _, hm_lim⟩ := hdiag j
  exact ⟨mLim, hm_lim⟩

end Papers.arxiv_2512_11210
