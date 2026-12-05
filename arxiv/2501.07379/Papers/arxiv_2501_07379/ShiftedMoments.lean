module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manh Hong Duong, Fabian Spill, Blaine van
   Rensburg, "Eco-evolutionary dynamics of a trait-structured predator-prey model",
   arXiv:2501.07379, https://arxiv.org/abs/2501.07379. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_07379.Defs
public import Papers.arxiv_2501_07379.MortalityInterpolations
public import Papers.arxiv_2501_07379.ReproductionMoments

import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Papers.arxiv_2501_07379.MomentEquations
import TauCeti.MeasureTheory.Integral.Exp.Decay

/-!
# Shifted Coordinate Identities, Polynomial Growth, and Taylor Remainder Estimates

This module formalizes the environmental shift coordinate `Q(y, t) = q(y + X t, t)`, translation
invariance of moments and mortality integrals, polynomial growth of shifted mortalities,
integrability and continuity of mortality-weighted integrals, and second-order Taylor remainder
bounds in `arXiv:2501.07379` (*Eco-evolutionary dynamics of trait-structured, sexually reproducing
interacting populations with time-dependent birth and mortality rates*, by Manh Hong Duong,
Fabian Spill, and Blaine van Rensburg). All proofs hold under standard Lean axioms.

## Main results

* `integrable_traitDist`, `integrable_pow_abs_mul_traitDist`, `traitDist_nonneg`: basic
  integrability and nonnegativity of the normalized trait density `traitDist n`.
* `integral_mortality_shift_mul`, `integral_sub_mean_pow_mul_mortality_shift`,
  `integral_mul_mortality_shift_sub`: translation identities between original and shifted
  coordinates.
* `shiftedDist_nonneg`, `integrable_pow_abs_mul_shiftedDist`, `integrable_shiftedDist`,
  `integral_shiftedDist_eq_one`, `shiftedDist_moment_identities`: integrability, normalization,
  and centered moment identities for `shiftedDist`.
* `continuousOn_shiftedMortality`, `mortality_abs_le_poly`, `exists_poly_bound_shiftedMortality`:
  space-time continuity and polynomial growth bounds for shifted mortalities under `(H0)–(H3)`.
* `integrable_sub_pow_mul_mortality_shiftedDist`,
  `integrable_pow_sub_mean_mul_taylorRemainder2_shiftedDist`,
  `integrable_pow_mul_shiftedMortality_traitDist`, `integral_mortality_mul_shiftedDist_eq`,
  `abs_integral_sub_pow_mul_taylorRemainder2_le`: mortality-weighted integrability and Taylor
  remainder moment estimates.
* `continuousOn_integral_Icc_right`, `continuousOn_integral_poly_mortality_traitDist_Icc`,
  `continuousOn_deriv_shiftedMean_Icc`, `continuousOn_Ici_of_Icc`: continuity helpers for Duhamel
  and remainder integrals.
-/

public section

namespace Papers.arxiv_2501_07379

open Filter MeasureTheory Set
open scoped Topology

private lemma abs_pow_le_one_add_abs_pow {x : ℝ} {j N : ℕ} (hj : j ≤ N) :
    |x| ^ j ≤ 1 + |x| ^ N := by
  rcases le_or_gt |x| 1 with hx | hx
  · linarith [pow_le_one₀ (n := j) (abs_nonneg x) hx, pow_nonneg (abs_nonneg x) N]
  · linarith [pow_le_pow_right₀ hx.le hj]

private lemma pow_add_le_two_pow_mul_local {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (n : ℕ) :
    (a + b) ^ n ≤ (2 : ℝ) ^ n * (a ^ n + b ^ n) := by
  have hpow : ∀ {u v : ℝ}, 0 ≤ u → u ≤ v → (u + v) ^ n ≤ (2 : ℝ) ^ n * (u ^ n + v ^ n) := by
    intro u v hu huv
    calc (u + v) ^ n ≤ (2 * v) ^ n :=
          pow_le_pow_left₀ (add_nonneg hu (hu.trans huv)) (by linarith) n
      _ = (2 : ℝ) ^ n * v ^ n := mul_pow 2 v n
      _ ≤ (2 : ℝ) ^ n * (u ^ n + v ^ n) := by gcongr; linarith [pow_nonneg hu n]
  rcases le_total a b with h | h
  · exact hpow ha h
  · simpa [add_comm] using hpow hb h

private lemma integrable_poly2_mul_exp_local {β : ℝ} (hβ : 0 < β) (d N : ℕ) :
    Integrable (fun x : ℝ ↦ (1 + |x| ^ d) * (1 + |x| ^ N) * Real.exp (-β * |x|)) := by
  have hexp : ∀ k : ℕ, Integrable (fun x : ℝ ↦ |x| ^ k * Real.exp (-β * |x|)) := fun k ↦
    integrable_abs_pow_mul_of_exp_decay (C := 1) (by fun_prop)
      (fun _ ↦ Real.exp_nonneg _) hβ (fun x ↦ by simp) k
  refine (((hexp 0).add (hexp d)).add ((hexp N).add (hexp (d + N)))).congr
    (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only [Pi.add_apply]; rw [pow_zero, pow_add]; ring

/-- Integrability of `traitDist n · t` at `t ≥ 0`. -/
theorem integrable_traitDist {ε κ : ℝ} {r : ℝ → ℝ} {mTilde : ℝ → ℝ → ℝ}
    {n₀ : ℝ → ℝ} {n : ℝ → ℝ → ℝ}
    (hsol : IsSingleSpeciesSolution ε κ r mTilde n₀ n) {t : ℝ} (ht : 0 ≤ t) :
    Integrable (fun x ↦ traitDist n x t) := by
  simp_rw [traitDist_apply]; exact (hsol.integrable ht).div_const _

/-- Polynomial moment integrability `|x| ^ k * traitDist n x t` at `t ≥ 0`. -/
theorem integrable_pow_abs_mul_traitDist {ε κ : ℝ} {r : ℝ → ℝ} {mTilde : ℝ → ℝ → ℝ}
    {n₀ : ℝ → ℝ} {n : ℝ → ℝ → ℝ}
    (hsol : IsSingleSpeciesSolution ε κ r mTilde n₀ n) (k : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    Integrable (fun x ↦ |x| ^ k * traitDist n x t) := by
  simp_rw [traitDist_apply, ← mul_div_assoc]; exact (hsol.integrable_pow_abs_mul k ht).div_const _

/-- Nonnegativity of `traitDist n x t` for `t ≥ 0`. -/
theorem traitDist_nonneg {ε κ : ℝ} {r : ℝ → ℝ} {mTilde : ℝ → ℝ → ℝ}
    {n₀ : ℝ → ℝ} {n : ℝ → ℝ → ℝ}
    (hsol : IsSingleSpeciesSolution ε κ r mTilde n₀ n) {t : ℝ} (ht : 0 ≤ t) (x : ℝ) :
    0 ≤ traitDist n x t := by
  rcases isSingleSpeciesSolution_iff.mp hsol with ⟨_, hn_nn, hpop_pos, _, _, _, _, _⟩
  rw [traitDist_apply]; exact div_nonneg (hn_nn x t ht) (hpop_pos t ht).le

/-- Integral translation identity `∫ m(x - X(t), t) q(x, t) dx = ∫ m(y, t) Q(y, t) dy`. -/
theorem integral_mortality_shift_mul (m : ℝ → ℝ → ℝ) (X : ℝ → ℝ) (q : ℝ → ℝ → ℝ) (t : ℝ) :
    (∫ x, m (x - X t) t * q x t) = ∫ y, m y t * shiftedDist q X y t := by
  have heq : (fun y ↦ m ((y + X t) - X t) t * q (y + X t) t) =
      fun y ↦ m y t * shiftedDist q X y t := by
    ext y; rw [shiftedDist_apply, add_sub_cancel_right]
  rw [← heq]
  exact (MeasureTheory.integral_add_right_eq_self (fun x ↦ m (x - X t) t * q x t) (X t)).symm

/-- Integral translation identity for centered polynomial moments weighted by shifted
mortality. -/
theorem integral_sub_mean_pow_mul_mortality_shift (m : ℝ → ℝ → ℝ) (X : ℝ → ℝ)
    (q : ℝ → ℝ → ℝ) (k : ℕ) (t : ℝ) :
    (∫ x, (x - meanTrait q t) ^ k * m (x - X t) t * q x t) =
      ∫ y, (y - shiftedMean q X t) ^ k * m y t * shiftedDist q X y t := by
  have heq :
      (fun y ↦ ((y + X t) - meanTrait q t) ^ k * m ((y + X t) - X t) t * q (y + X t) t) =
        fun y ↦ (y - shiftedMean q X t) ^ k * m y t * shiftedDist q X y t := by
    ext y; rw [shiftedMean_apply, shiftedDist_apply, add_sub_cancel_right]; ring_nf
  rw [← heq]
  exact (MeasureTheory.integral_add_right_eq_self
    (fun x ↦ (x - meanTrait q t) ^ k * m (x - X t) t * q x t) (X t)).symm

/-- Nonnegativity of the shifted trait distribution `shiftedDist (traitDist n) X y t`. -/
theorem shiftedDist_nonneg {ε κ : ℝ} {r : ℝ → ℝ} {mTilde : ℝ → ℝ → ℝ}
    {n₀ : ℝ → ℝ} {n : ℝ → ℝ → ℝ}
    (hsol : IsSingleSpeciesSolution ε κ r mTilde n₀ n) (X : ℝ → ℝ)
    {t : ℝ} (ht : 0 ≤ t) (y : ℝ) :
    0 ≤ shiftedDist (traitDist n) X y t := by
  rw [shiftedDist_apply]; exact traitDist_nonneg hsol ht (y + X t)

/-- Polynomial moment integrability for `shiftedDist (traitDist n) X · t` at `t ≥ 0`. -/
theorem integrable_pow_abs_mul_shiftedDist {ε κ : ℝ} {r : ℝ → ℝ} {mTilde : ℝ → ℝ → ℝ}
    {n₀ : ℝ → ℝ} {n : ℝ → ℝ → ℝ}
    (hsol : IsSingleSpeciesSolution ε κ r mTilde n₀ n) (X : ℝ → ℝ)
    (k : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    Integrable (fun y ↦ |y| ^ k * shiftedDist (traitDist n) X y t) := by
  have hsub : Integrable (fun x ↦ |x - X t| ^ k * traitDist n x t) :=
    integrable_abs_sub_pow_mul_of_le (integrable_traitDist hsol ht)
      (integrable_pow_abs_mul_traitDist hsol k ht) (X t) le_rfl
  simpa [shiftedDist_apply, add_sub_cancel_right] using hsub.comp_add_right (X t)

/-- Integrability of `shiftedDist (traitDist n) X · t` at `t ≥ 0`. -/
theorem integrable_shiftedDist {ε κ : ℝ} {r : ℝ → ℝ} {mTilde : ℝ → ℝ → ℝ}
    {n₀ : ℝ → ℝ} {n : ℝ → ℝ → ℝ}
    (hsol : IsSingleSpeciesSolution ε κ r mTilde n₀ n) (X : ℝ → ℝ)
    {t : ℝ} (ht : 0 ≤ t) :
    Integrable (fun y ↦ shiftedDist (traitDist n) X y t) := by
  simpa using integrable_pow_abs_mul_shiftedDist hsol X 0 ht

/-- Unit mass normalization of `shiftedDist (traitDist n) X · t` at `t ≥ 0`. -/
theorem integral_shiftedDist_eq_one {ε κ : ℝ} {r : ℝ → ℝ} {mTilde : ℝ → ℝ → ℝ}
    {n₀ : ℝ → ℝ} {n : ℝ → ℝ → ℝ}
    (hsol : IsSingleSpeciesSolution ε κ r mTilde n₀ n) (X : ℝ → ℝ)
    {t : ℝ} (ht : 0 ≤ t) :
    ∫ y, shiftedDist (traitDist n) X y t = 1 := by
  simp_rw [shiftedDist_apply]
  rw [MeasureTheory.integral_add_right_eq_self (fun x ↦ traitDist n x t) (X t)]
  exact hsol.integral_traitDist_eq_one ht

/-- Joint space-time continuity of `fun x t ↦ m (x - X t) t` on `ℝ × [0, T]`. -/
theorem continuousOn_shiftedMortality {T : ℝ} {m : ℝ → ℝ → ℝ} {X : ℝ → ℝ}
    (hreg : HasMortalityRegularity m) (hX : ContinuousOn X (Icc 0 T)) :
    ContinuousOn (Function.uncurry fun x t ↦ m (x - X t) t) (univ ×ˢ Icc 0 T) := by
  have hcomp : ContinuousOn (fun q : ℝ × ℝ ↦ (q.1 - X q.2, q.2)) (univ ×ˢ Icc 0 T) :=
    ((continuousOn_fst : ContinuousOn Prod.fst (univ ×ˢ Icc 0 T)).sub
      (hX.comp (continuousOn_snd : ContinuousOn Prod.snd (univ ×ˢ Icc 0 T))
        fun (_ : ℝ × ℝ) h ↦ h.2)).prodMk continuous_snd.continuousOn
  exact (hasMortalityRegularity_iff.mp hreg).2.1.comp hcomp fun _ hp ↦ ⟨trivial, hp.2.1⟩

/-- Uniform global polynomial bound `|m x t| ≤ C * (1 + |x| ^ (p + 2))` under mortality regularity,
nonnegativity, local convexity, birth dominance, and third-derivative polynomial growth. -/
theorem mortality_abs_le_poly {L A₀ r_L A_m : ℝ} {p : ℕ} {r : ℝ → ℝ} {m : ℝ → ℝ → ℝ}
    (hreg : HasMortalityRegularity m) (hH0 : IsMortalityNonneg m)
    (hH1 : IsMortalityLocallyConvex L A₀ m) (hH2 : IsBirthDominating L r_L r m)
    (hH3 : HasThirdDerivPolyGrowth p A_m m) {t : ℝ} (ht : 0 ≤ t) (x : ℝ) :
    |m x t| ≤ (r_L + 2 * mortalityD1Bound L r_L A_m p) * (1 + |x| ^ (p + 2)) := by
  have hrL := (isBirthDominating_iff.mp hH2).1
  have hd1_nn : 0 ≤ mortalityD1Bound L r_L A_m p :=
    (mortalityD1Bound_pos (isMortalityLocallyConvex_iff.mp hH1).1 hrL
      (hasThirdDerivPolyGrowth_iff.mp hH3).2.1).le
  have hm_le := mortality_le_poly hreg hH0 hH1 hH2 hH3 ht x
  have hsq : |x| ^ 2 ≤ 1 + |x| ^ (p + 2) := abs_pow_le_one_add_abs_pow (by omega)
  have hpow_nn : 0 ≤ |x| ^ (p + 2) := pow_nonneg (abs_nonneg x) _
  rw [abs_of_nonneg ((isMortalityNonneg_iff.mp hH0).1 x t ht)]; nlinarith

private lemma mortality_abs_le_poly_add {L A₀ r_L A_m : ℝ} {p : ℕ} {r : ℝ → ℝ}
    {m : ℝ → ℝ → ℝ} (hreg : HasMortalityRegularity m) (hH0 : IsMortalityNonneg m)
    (hH1 : IsMortalityLocallyConvex L A₀ m) (hH2 : IsBirthDominating L r_L r m)
    (hH3 : HasThirdDerivPolyGrowth p A_m m) {t B : ℝ} (ht : 0 ≤ t) (hB : 0 ≤ B)
    {z u : ℝ} (hzu : |z| ≤ |u| + B) :
    |m z t| ≤ (r_L + 2 * mortalityD1Bound L r_L A_m p) * (2 : ℝ) ^ (p + 2) *
      (1 + B ^ (p + 2)) * (1 + |u| ^ (p + 2)) := by
  have hrL := (isBirthDominating_iff.mp hH2).1
  let C₀ := r_L + 2 * mortalityD1Bound L r_L A_m p
  have hC₀_nn : 0 ≤ C₀ := by
    have := (mortalityD1Bound_pos (p := p) (isMortalityLocallyConvex_iff.mp hH1).1 hrL
      (hasThirdDerivPolyGrowth_iff.mp hH3).2.1).le
    dsimp [C₀]; linarith
  have hpow : |z| ^ (p + 2) ≤ (2 : ℝ) ^ (p + 2) * (|u| ^ (p + 2) + B ^ (p + 2)) :=
    (pow_le_pow_left₀ (abs_nonneg _) hzu (p + 2)).trans
      (pow_add_le_two_pow_mul_local (abs_nonneg u) hB (p + 2))
  have h1_le : (1 : ℝ) ≤ (2 : ℝ) ^ (p + 2) := one_le_pow₀ (by norm_num)
  have hsum : 1 + (|u| ^ (p + 2) + B ^ (p + 2)) ≤ (1 + B ^ (p + 2)) * (1 + |u| ^ (p + 2)) := by
    nlinarith [pow_nonneg (abs_nonneg u) (p + 2), pow_nonneg hB (p + 2)]
  calc |m z t| ≤ C₀ * (1 + |z| ^ (p + 2)) := mortality_abs_le_poly hreg hH0 hH1 hH2 hH3 ht z
    _ ≤ C₀ * ((2 : ℝ) ^ (p + 2) * (1 + (|u| ^ (p + 2) + B ^ (p + 2)))) :=
        mul_le_mul_of_nonneg_left (by nlinarith) hC₀_nn
    _ ≤ C₀ * ((2 : ℝ) ^ (p + 2) * ((1 + B ^ (p + 2)) * (1 + |u| ^ (p + 2)))) := by gcongr
    _ = _ := by ring

/-- Uniform polynomial growth bound on `[0, T]` for `fun x t ↦ m (x - X t) t`. -/
theorem exists_poly_bound_shiftedMortality {T L A₀ r_L A_m : ℝ} (hT : 0 ≤ T)
    {p : ℕ} {r : ℝ → ℝ} {m : ℝ → ℝ → ℝ} {X : ℝ → ℝ}
    (hreg : HasMortalityRegularity m) (hH0 : IsMortalityNonneg m)
    (hH1 : IsMortalityLocallyConvex L A₀ m) (hH2 : IsBirthDominating L r_L r m)
    (hH3 : HasThirdDerivPolyGrowth p A_m m) (hX : ContinuousOn X (Icc 0 T)) :
    ∃ M ≥ 0, ∃ N : ℕ, ∀ s ∈ Icc 0 T, ∀ x, |m (x - X s) s| ≤ M * (1 + |x| ^ N) := by
  obtain ⟨s₀, _, hX_max⟩ := isCompact_Icc.exists_isMaxOn ⟨0, le_rfl, hT⟩ hX.norm
  have hrL := (isBirthDominating_iff.mp hH2).1
  have hC₀_nn : 0 ≤ r_L + 2 * mortalityD1Bound L r_L A_m p := by
    have := (mortalityD1Bound_pos (p := p) (isMortalityLocallyConvex_iff.mp hH1).1 hrL
      (hasThirdDerivPolyGrowth_iff.mp hH3).2.1).le
    linarith
  refine ⟨_, by positivity, p + 2, fun s hs x ↦
    mortality_abs_le_poly_add hreg hH0 hH1 hH2 hH3 hs.1 (abs_nonneg (X s₀)) ?_⟩
  have hX_s : |X s| ≤ |X s₀| := by simpa [Real.norm_eq_abs] using hX_max hs
  exact (by simpa [sub_eq_add_neg] using abs_add_le x (-X s) : |x - X s| ≤ |x| + |X s|).trans
    (by linarith)

/-- Integrability of `(y - c) ^ k * m y t * shiftedDist (traitDist n) X y t` at `t ≥ 0`. -/
theorem integrable_sub_pow_mul_mortality_shiftedDist
    {ε κ L A₀ r_L A_m : ℝ} {p : ℕ} {r : ℝ → ℝ} {m : ℝ → ℝ → ℝ} {X : ℝ → ℝ}
    {n₀ : ℝ → ℝ} {n : ℝ → ℝ → ℝ}
    (hsol : IsSingleSpeciesSolution ε κ r (fun x s ↦ m (x - X s) s) n₀ n)
    (hreg : HasMortalityRegularity m) (hH0 : IsMortalityNonneg m)
    (hH1 : IsMortalityLocallyConvex L A₀ m) (hH2 : IsBirthDominating L r_L r m)
    (hH3 : HasThirdDerivPolyGrowth p A_m m) {t : ℝ} (ht : 0 ≤ t) (c : ℝ) (k : ℕ) :
    Integrable (fun y ↦ (y - c) ^ k * m y t * shiftedDist (traitDist n) X y t) := by
  let Q := fun y ↦ shiftedDist (traitDist n) X y t
  have hQ_int := integrable_shiftedDist hsol X ht
  have hQ_pow := integrable_pow_abs_mul_shiftedDist hsol X (k + p + 2) ht
  have hQ_sub := integrable_abs_sub_pow_mul_of_le hQ_int hQ_pow c (j := k + p + 2) le_rfl
  have hQ_k := integrable_abs_sub_pow_mul_of_le hQ_int hQ_pow c (j := k) (by omega)
  have hm_c : Continuous (fun y ↦ m y t) := ((hasMortalityRegularity_iff.mp hreg).1 t ht).continuous
  have hmeas : AEStronglyMeasurable (fun y ↦ (y - c) ^ k * m y t * Q y) volume :=
    ((((continuous_id.sub continuous_const).pow k).mul hm_c).aestronglyMeasurable).mul
      hQ_int.aestronglyMeasurable
  let C₁ := (r_L + 2 * mortalityD1Bound L r_L A_m p) * (2 : ℝ) ^ (p + 2) * (1 + |c| ^ (p + 2))
  refine ((hQ_k.add hQ_sub).const_mul C₁).mono' hmeas (Filter.Eventually.of_forall fun y ↦ ?_)
  have hm_sub := mortality_abs_le_poly_add hreg hH0 hH1 hH2 hH3 ht (abs_nonneg c)
    (by simpa [sub_add_cancel] using abs_add_le (y - c) c : |y| ≤ |y - c| + |c|)
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow,
    abs_of_nonneg (shiftedDist_nonneg hsol X ht y)]
  calc |y - c| ^ k * |m y t| * Q y
      ≤ |y - c| ^ k * (C₁ * (1 + |y - c| ^ (p + 2))) * Q y := by
        gcongr; exact shiftedDist_nonneg hsol X ht y
    _ = C₁ * (|y - c| ^ k * Q y + |y - c| ^ (k + p + 2) * Q y) := by
        rw [show |y - c| ^ k * (C₁ * (1 + |y - c| ^ (p + 2))) * Q y =
          C₁ * (|y - c| ^ k * Q y + (|y - c| ^ k * |y - c| ^ (p + 2)) * Q y) by ring,
          ← pow_add, add_assoc]

/-- Integrability of `(y - M₁tilde) ^ (k + 2) * taylorRemainder2 (m · t) M₁tilde y * Q(y, t)`. -/
theorem integrable_pow_sub_mean_mul_taylorRemainder2_shiftedDist
    {ε κ L A₀ r_L A_m : ℝ} {p : ℕ} {r : ℝ → ℝ} {m : ℝ → ℝ → ℝ} {X : ℝ → ℝ}
    {n₀ : ℝ → ℝ} {n : ℝ → ℝ → ℝ}
    (hsol : IsSingleSpeciesSolution ε κ r (fun x s ↦ m (x - X s) s) n₀ n)
    (hreg : HasMortalityRegularity m) (hH0 : IsMortalityNonneg m)
    (hH1 : IsMortalityLocallyConvex L A₀ m) (hH2 : IsBirthDominating L r_L r m)
    (hH3 : HasThirdDerivPolyGrowth p A_m m) {t : ℝ} (ht : 0 ≤ t) (k : ℕ) :
    let q := traitDist n
    let M₁tilde := shiftedMean q X t
    Integrable (fun y ↦
      (y - M₁tilde) ^ (k + 2) * taylorRemainder2 (fun z ↦ m z t) M₁tilde y *
        shiftedDist q X y t) := by
  intro q M₁tilde
  let f : ℝ → ℝ := fun z ↦ m z t
  have hf2 : ContDiff ℝ 2 f := ((hasMortalityRegularity_iff.mp hreg).1 t ht).of_le (by norm_num)
  have hQ_int := integrable_shiftedDist hsol X ht
  have hQ_k := integrable_sub_pow_mul_of_le hQ_int
    (integrable_pow_abs_mul_shiftedDist hsol X k ht) M₁tilde le_rfl
  have hQ_k1 := integrable_sub_pow_mul_of_le hQ_int
    (integrable_pow_abs_mul_shiftedDist hsol X (k + 1) ht) M₁tilde le_rfl
  have hQ_mk := integrable_sub_pow_mul_mortality_shiftedDist hsol hreg hH0 hH1 hH2 hH3 ht M₁tilde k
  have heq :
      (fun y ↦ (y - M₁tilde) ^ (k + 2) * taylorRemainder2 f M₁tilde y * shiftedDist q X y t) =
        fun y ↦ (y - M₁tilde) ^ k * m y t * shiftedDist q X y t -
          f M₁tilde * ((y - M₁tilde) ^ k * shiftedDist q X y t) -
          deriv f M₁tilde * ((y - M₁tilde) ^ (k + 1) * shiftedDist q X y t) := by
    ext y
    have htay := eq_add_mul_deriv_add_sq_mul_taylorRemainder2 hf2 M₁tilde y
    rw [pow_add _ k 2, mul_assoc ((y - M₁tilde) ^ k),
      show (y - M₁tilde) ^ 2 * taylorRemainder2 f M₁tilde y =
        f y - f M₁tilde - (y - M₁tilde) * deriv f M₁tilde by linarith, pow_succ]
    ring
  rw [heq]; exact (hQ_mk.sub (hQ_k.const_mul _)).sub (hQ_k1.const_mul _)

/-- Integrability of `x ^ k * m (x - X t) t * traitDist n x t` at `t ≥ 0`. -/
theorem integrable_pow_mul_shiftedMortality_traitDist
    {ε κ L A₀ r_L A_m : ℝ} {p : ℕ} {r : ℝ → ℝ} {m : ℝ → ℝ → ℝ} {X : ℝ → ℝ}
    {n₀ : ℝ → ℝ} {n : ℝ → ℝ → ℝ}
    (hsol : IsSingleSpeciesSolution ε κ r (fun x s ↦ m (x - X s) s) n₀ n)
    (hreg : HasMortalityRegularity m) (hH0 : IsMortalityNonneg m)
    (hH1 : IsMortalityLocallyConvex L A₀ m) (hH2 : IsBirthDominating L r_L r m)
    (hH3 : HasThirdDerivPolyGrowth p A_m m) {t : ℝ} (ht : 0 ≤ t) (k : ℕ) :
    Integrable (fun x ↦ x ^ k * m (x - X t) t * traitDist n x t) := by
  have h := (integrable_sub_pow_mul_mortality_shiftedDist
    hsol hreg hH0 hH1 hH2 hH3 ht (-X t) k).comp_sub_right (X t)
  refine h.congr (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only; rw [shiftedDist_apply, sub_neg_eq_add, sub_add_cancel]

/-- Translation equivalence for the first-moment mortality drift difference. -/
theorem integral_mul_mortality_shift_sub
    {ε κ L A₀ r_L A_m : ℝ} {p : ℕ} {r : ℝ → ℝ} {m : ℝ → ℝ → ℝ} {X : ℝ → ℝ}
    {n₀ : ℝ → ℝ} {n : ℝ → ℝ → ℝ}
    (hsol : IsSingleSpeciesSolution ε κ r (fun x s ↦ m (x - X s) s) n₀ n)
    (hreg : HasMortalityRegularity m) (hH0 : IsMortalityNonneg m)
    (hH1 : IsMortalityLocallyConvex L A₀ m) (hH2 : IsBirthDominating L r_L r m)
    (hH3 : HasThirdDerivPolyGrowth p A_m m) {t : ℝ} (ht : 0 ≤ t) :
    let q := traitDist n
    (∫ x, x * m (x - X t) t * q x t) - (∫ y, m (y - X t) t * q y t) * meanTrait q t =
      (∫ y, y * m y t * shiftedDist q X y t) -
        (∫ y, m y t * shiftedDist q X y t) * shiftedMean q X t := by
  intro q
  have h1 : Integrable (fun y ↦ y * m y t * shiftedDist q X y t) := by
    simpa only [sub_zero, pow_one] using
      integrable_sub_pow_mul_mortality_shiftedDist hsol hreg hH0 hH1 hH2 hH3 ht 0 1
  have h0 : Integrable (fun y ↦ m y t * shiftedDist q X y t) := by
    simpa only [sub_zero, pow_zero, one_mul] using
      integrable_sub_pow_mul_mortality_shiftedDist hsol hreg hH0 hH1 hH2 hH3 ht 0 0
  have h0_shift : Integrable (fun x ↦ m (x - X t) t * q x t) := by
    simpa only [pow_zero, one_mul] using
      integrable_pow_mul_shiftedMortality_traitDist hsol hreg hH0 hH1 hH2 hH3 ht 0
  have h1_shift : Integrable (fun x ↦ x * m (x - X t) t * q x t) := by
    simpa only [pow_one] using
      integrable_pow_mul_shiftedMortality_traitDist hsol hreg hH0 hH1 hH2 hH3 ht 1
  rw [show (∫ x, x * m (x - X t) t * q x t) - (∫ y, m (y - X t) t * q y t) * meanTrait q t =
        ∫ x, (x - meanTrait q t) ^ 1 * m (x - X t) t * q x t by
      rw [show (fun x ↦ (x - meanTrait q t) ^ 1 * m (x - X t) t * q x t) =
        fun x ↦ x * m (x - X t) t * q x t - meanTrait q t * (m (x - X t) t * q x t) by ext; ring,
        integral_sub h1_shift (h0_shift.const_mul _), integral_const_mul]; ring,
    show (∫ y, y * m y t * shiftedDist q X y t) -
          (∫ y, m y t * shiftedDist q X y t) * shiftedMean q X t =
        ∫ y, (y - shiftedMean q X t) ^ 1 * m y t * shiftedDist q X y t by
      rw [show (fun y ↦ (y - shiftedMean q X t) ^ 1 * m y t * shiftedDist q X y t) =
        fun y ↦ y * m y t * shiftedDist q X y t - shiftedMean q X t * (m y t * shiftedDist q X y t)
        by ext; ring, integral_sub h1 (h0.const_mul _), integral_const_mul]; ring]
  exact integral_sub_mean_pow_mul_mortality_shift m X q 1 t

/-- Low-order moment identities for `Q(y, t) = shiftedDist (traitDist n) X y t`. -/
theorem shiftedDist_moment_identities
    {ε κ : ℝ} {r : ℝ → ℝ} {mTilde : ℝ → ℝ → ℝ} {n₀ : ℝ → ℝ} {n : ℝ → ℝ → ℝ}
    (hsol : IsSingleSpeciesSolution ε κ r mTilde n₀ n) (X : ℝ → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    let q := traitDist n
    let M₁tilde := shiftedMean q X t
    let Q := fun y ↦ shiftedDist q X y t
    (∫ y, Q y = 1) ∧ (∫ y, y * Q y = M₁tilde) ∧
      (∫ y, (y - M₁tilde) * Q y = 0) ∧ (∫ y, (y - M₁tilde) ^ 2 * Q y = centralMoment q 2 t) ∧
      (∫ y, (y - M₁tilde) ^ 3 * Q y = centralMoment q 3 t) ∧
      (∫ y, y * (y - M₁tilde) * Q y = centralMoment q 2 t) := by
  intro q M₁tilde Q
  have hQ_int := integrable_shiftedDist hsol X ht
  have hQ1 : Integrable (fun y ↦ y * Q y) := by
    simpa only [sub_zero, pow_one] using integrable_sub_pow_mul_of_le hQ_int
      (integrable_pow_abs_mul_shiftedDist hsol X 1 ht) 0 (j := 1) le_rfl
  have hQ_sub1 : Integrable (fun y ↦ (y - M₁tilde) * Q y) := by
    simpa only [pow_one] using integrable_sub_pow_mul_of_le hQ_int
      (integrable_pow_abs_mul_shiftedDist hsol X 1 ht) M₁tilde (j := 1) le_rfl
  have hQ_sub2 := integrable_sub_pow_mul_of_le hQ_int
    (integrable_pow_abs_mul_shiftedDist hsol X 2 ht) M₁tilde (j := 2) le_rfl
  have hsum : ∫ y, Q y = 1 := integral_shiftedDist_eq_one hsol X ht
  have hxq : Integrable (fun x ↦ x * q x t) := by
    simpa only [sub_zero, pow_one] using integrable_sub_pow_mul_of_le (integrable_traitDist hsol ht)
      (integrable_pow_abs_mul_traitDist hsol 1 ht) 0 (j := 1) le_rfl
  have hmean : ∫ y, y * Q y = M₁tilde :=
    shiftedMean_eq_integral X (hsol.integral_traitDist_eq_one ht) hxq
  have hc1 : ∫ y, (y - M₁tilde) * Q y = 0 := by
    rw [show (fun y ↦ (y - M₁tilde) * Q y) = fun y ↦ y * Q y - M₁tilde * Q y by ext; ring,
      integral_sub hQ1 (hQ_int.const_mul _), integral_const_mul, hmean, hsum]; ring
  have hc2 : ∫ y, (y - M₁tilde) ^ 2 * Q y = centralMoment q 2 t := centralMoment_shifted_eq q X 2 t
  have hyc : ∫ y, y * (y - M₁tilde) * Q y = centralMoment q 2 t := by
    rw [show (fun y ↦ y * (y - M₁tilde) * Q y) =
      fun y ↦ (y - M₁tilde) ^ 2 * Q y + M₁tilde * ((y - M₁tilde) * Q y) by ext; ring,
      integral_add hQ_sub2 (hQ_sub1.const_mul _), integral_const_mul, hc2, hc1]; ring
  exact ⟨hsum, hmean, hc1, hc2, centralMoment_shifted_eq q X 3 t, hyc⟩

/-- Second-order Taylor expansion of `∫ m(y, t) Q(y, t) dy` around `M̃₁(t)`. -/
theorem integral_mortality_mul_shiftedDist_eq
    {ε κ L A₀ r_L A_m : ℝ} {p : ℕ} {r : ℝ → ℝ} {m : ℝ → ℝ → ℝ} {X : ℝ → ℝ}
    {n₀ : ℝ → ℝ} {n : ℝ → ℝ → ℝ}
    (hsol : IsSingleSpeciesSolution ε κ r (fun x s ↦ m (x - X s) s) n₀ n)
    (hreg : HasMortalityRegularity m) (hH0 : IsMortalityNonneg m)
    (hH1 : IsMortalityLocallyConvex L A₀ m) (hH2 : IsBirthDominating L r_L r m)
    (hH3 : HasThirdDerivPolyGrowth p A_m m) {t : ℝ} (ht : 0 ≤ t) :
    let q := traitDist n
    let M₁tilde := shiftedMean q X t
    (∫ y, m y t * shiftedDist q X y t) = m M₁tilde t +
      ∫ y, (y - M₁tilde) ^ 2 * taylorRemainder2 (fun z ↦ m z t) M₁tilde y *
        shiftedDist q X y t := by
  intro q M₁tilde
  let Q := fun y ↦ shiftedDist q X y t
  let f : ℝ → ℝ := fun z ↦ m z t
  have hf2 : ContDiff ℝ 2 f := ((hasMortalityRegularity_iff.mp hreg).1 t ht).of_le (by norm_num)
  obtain ⟨hQ_sum, _, hQ_c1, _, _, _⟩ := shiftedDist_moment_identities hsol X ht
  have hQ_int := integrable_shiftedDist hsol X ht
  have h1 : Integrable (fun y ↦ f M₁tilde * Q y) := hQ_int.const_mul _
  have hQ_sub1 : Integrable (fun y ↦ (y - M₁tilde) * Q y) := by
    simpa only [pow_one] using integrable_sub_pow_mul_of_le hQ_int
      (integrable_pow_abs_mul_shiftedDist hsol X 1 ht) M₁tilde (j := 1) le_rfl
  have h2 : Integrable (fun y ↦ deriv f M₁tilde * ((y - M₁tilde) * Q y)) := hQ_sub1.const_mul _
  have h12 : Integrable (fun y ↦ f M₁tilde * Q y + deriv f M₁tilde * ((y - M₁tilde) * Q y)) :=
    h1.add h2
  have hQ_r0 : Integrable (fun y ↦ (y - M₁tilde) ^ 2 * taylorRemainder2 f M₁tilde y * Q y) := by
    simpa only [zero_add] using integrable_pow_sub_mean_mul_taylorRemainder2_shiftedDist
      hsol hreg hH0 hH1 hH2 hH3 ht 0
  rw [show (fun y ↦ m y t * Q y) = fun y ↦ f M₁tilde * Q y +
      deriv f M₁tilde * ((y - M₁tilde) * Q y) +
      (y - M₁tilde) ^ 2 * taylorRemainder2 f M₁tilde y * Q y by
      ext y; change f y * Q y = _
      rw [eq_add_mul_deriv_add_sq_mul_taylorRemainder2 hf2 M₁tilde y]; ring,
    integral_add h12 hQ_r0, integral_add h1 h2, integral_const_mul, integral_const_mul,
    hQ_sum, hQ_c1, mul_one, mul_zero, add_zero]

/-- Continuity of `s ↦ ∫ τ in s..t, f τ` on `[0, t]` when `f` is continuous on `[0, t]`. -/
theorem continuousOn_integral_Icc_right {t : ℝ} (ht : 0 ≤ t) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc 0 t)) :
    ContinuousOn (fun s ↦ ∫ τ in s..t, f τ) (Icc 0 t) := by
  let clamp : ℝ → ℝ := fun x ↦ max 0 (min t x)
  have hclamp_cont : Continuous clamp := continuous_const.max (continuous_const.min continuous_id)
  have hclamp_eq : ∀ x ∈ Icc 0 t, clamp x = x := fun x hx ↦
    (max_eq_right (by simpa [min_eq_right hx.2] using hx.1)).trans (min_eq_right hx.2)
  let A : ℝ → ℝ := fun s ↦ ∫ τ in (0 : ℝ)..s, f (clamp τ)
  have hA_cont : Continuous A := continuous_iff_continuousAt.mpr fun s ↦
    ((hf.comp_continuous hclamp_cont fun x ↦
      ⟨le_max_left 0 _, max_le ht (min_le_left t x)⟩).integral_hasStrictDerivAt
        0 s).hasDerivAt.continuousAt
  refine ((continuousOn_const (c := A t)).sub hA_cont.continuousOn).congr fun s hs ↦ ?_
  have hA_eq : ∀ u ∈ Icc 0 t, A u = ∫ τ in (0 : ℝ)..u, f τ := fun u hu ↦
    intervalIntegral.integral_congr fun τ hτ ↦ by
      rw [uIcc_of_le hu.1] at hτ; exact congrArg f (hclamp_eq τ ⟨hτ.1, hτ.2.trans hu.2⟩)
  dsimp only [Pi.sub_apply]; rw [hA_eq t ⟨ht, le_rfl⟩, hA_eq s hs]
  linarith [intervalIntegral.integral_add_adjacent_intervals
    ((hf.mono (Icc_subset_Icc_right hs.2)).intervalIntegrable_of_Icc (μ := volume) hs.1)
    ((hf.mono (Icc_subset_Icc_left hs.1)).intervalIntegrable_of_Icc (μ := volume) hs.2)]

/-- Continuity on `[0, T]` of `t ↦ ∫ x, φ x * m (x - X t) t * traitDist n x t` for any continuous
polynomially growing observable `φ`. -/
theorem continuousOn_integral_poly_mortality_traitDist_Icc
    {ε κ T L A₀ r_L A_m : ℝ} {p : ℕ} {r : ℝ → ℝ} {m : ℝ → ℝ → ℝ} {X : ℝ → ℝ}
    {n₀ : ℝ → ℝ} {n : ℝ → ℝ → ℝ} (hT : 0 ≤ T)
    (hsol : IsSingleSpeciesSolution ε κ r (fun x s ↦ m (x - X s) s) n₀ n)
    (hreg : HasMortalityRegularity m) (hH0 : IsMortalityNonneg m)
    (hH1 : IsMortalityLocallyConvex L A₀ m) (hH2 : IsBirthDominating L r_L r m)
    (hH3 : HasThirdDerivPolyGrowth p A_m m) (hX : ContinuousOn X (Icc 0 T))
    {φ : ℝ → ℝ} (hφ_cont : Continuous φ)
    {C_φ : ℝ} {d : ℕ} (hCφ : 0 ≤ C_φ) (hφ_poly : ∀ x, |φ x| ≤ C_φ * (1 + |x| ^ d)) :
    ContinuousOn (fun t ↦ ∫ x, φ x * m (x - X t) t * traitDist n x t) (Icc 0 T) := by
  have hsol_all := hsol
  rcases isSingleSpeciesSolution_iff.mp hsol with
    ⟨_, hn_nn, hpop_pos, hn_cont, hn_uncurry, _, ⟨β, hβ, htail⟩, _⟩
  rcases htail T hT with ⟨C, hC, hbound⟩
  rcases exists_poly_bound_shiftedMortality hT hreg hH0 hH1 hH2 hH3 hX with ⟨M, hM, N, hm_bd⟩
  have hm_uc := continuousOn_shiftedMortality hreg hX
  have hnum_cont : ContinuousOn (fun t ↦ ∫ x, φ x * m (x - X t) t * n x t) (Icc 0 T) := by
    rw [continuousOn_iff_continuous_domRestrict]
    let dom : ℝ → ℝ := fun x ↦
      C_φ * M * C * ((1 + |x| ^ d) * (1 + |x| ^ N) * Real.exp (-β * |x|))
    refine continuous_of_dominated
      (fun s ↦ ((hφ_cont.mul (hm_uc.comp_continuous (continuous_id.prodMk continuous_const)
        fun x ↦ ⟨trivial, s.2⟩)).mul (hn_cont s.1 s.2.1)).aestronglyMeasurable)
      (fun s ↦ Filter.Eventually.of_forall fun x ↦ ?_)
      ((integrable_poly2_mul_exp_local hβ d N).const_mul (C_φ * M * C))
      (Filter.Eventually.of_forall fun x ↦ ?_)
    · rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (hn_nn x s.1 s.2.1)]
      calc |φ x| * |m (x - X s.1) s.1| * n x s.1
          ≤ (C_φ * (1 + |x| ^ d)) * (M * (1 + |x| ^ N)) * (C * Real.exp (-β * |x|)) :=
            mul_le_mul (mul_le_mul (hφ_poly x) (hm_bd s.1 s.2 x) (abs_nonneg _) (by positivity))
              (hbound s.1 s.2 x) (hn_nn x s.1 s.2.1) (by positivity)
        _ = dom x := by dsimp [dom]; ring
    · exact (continuous_const.mul (hm_uc.comp_continuous (continuous_const.prodMk
        continuous_subtype_val) fun s ↦ ⟨trivial, s.2⟩)).mul
        (hn_uncurry.comp_continuous (continuous_const.prodMk continuous_subtype_val)
          fun s ↦ ⟨trivial, s.2.1⟩)
  have hdiv := hnum_cont.div ((continuousOn_popSize hsol_all).mono Icc_subset_Ici_self)
    fun s hs ↦ (hpop_pos s hs.1).ne'
  refine hdiv.congr fun t _ ↦ ?_
  dsimp only [Pi.div_apply]; simp_rw [traitDist_apply, ← mul_div_assoc]; rw [integral_div]

/-- Continuity on `[0, T]` of `t ↦ deriv (fun x ↦ m x t) (shiftedMean (traitDist n) X t)`. -/
theorem continuousOn_deriv_shiftedMean_Icc
    {ε κ T : ℝ} {r : ℝ → ℝ} {m : ℝ → ℝ → ℝ} {X : ℝ → ℝ} {n₀ : ℝ → ℝ} {n : ℝ → ℝ → ℝ}
    (hsol : IsSingleSpeciesSolution ε κ r (fun x s ↦ m (x - X s) s) n₀ n)
    (hreg : HasMortalityRegularity m) (hX : ContinuousOn X (Icc 0 T)) :
    ContinuousOn (fun t ↦ deriv (fun x ↦ m x t) (shiftedMean (traitDist n) X t)) (Icc 0 T) := by
  have hm_sh : ContinuousOn (fun t ↦ shiftedMean (traitDist n) X t) (Icc 0 T) :=
    (((continuousOn_meanTrait hsol).mono Icc_subset_Ici_self).sub hX).congr fun _ _ ↦ by
      dsimp only [Pi.sub_apply]; rw [shiftedMean_apply]
  exact (hasMortalityRegularity_iff.mp hreg).2.2.comp (hm_sh.prodMk continuousOn_id)
    fun t ht ↦ ⟨trivial, ht.1⟩

/-- Continuity on `[0, ∞)` deduced from continuity on every compact `[0, T]`. -/
theorem continuousOn_Ici_of_Icc {f : ℝ → ℝ}
    (hf : ∀ T ≥ 0, ContinuousOn f (Icc 0 T)) : ContinuousOn f (Ici 0) := by
  intro t ht
  have ht0 : 0 ≤ t := ht
  refine ((hf (t + 1) (by linarith)) t ⟨ht0, by linarith⟩).mono_of_mem_nhdsWithin
    (mem_nhdsWithin.mpr ⟨Iio (t + 1), isOpen_Iio, mem_Iio.mpr (by linarith),
      fun _ hs ↦ ⟨hs.2, hs.1.le⟩⟩)

/-- Moment bound for `(y - M₁tilde) ^ (k + 2) * taylorRemainder2 (m · t) M₁tilde y` integrated
against `shiftedDist`. -/
theorem abs_integral_sub_pow_mul_taylorRemainder2_le
    {ε κ L A₀ r_L A_m : ℝ} {p : ℕ} {r : ℝ → ℝ} {m : ℝ → ℝ → ℝ} {X : ℝ → ℝ}
    {n₀ : ℝ → ℝ} {n : ℝ → ℝ → ℝ}
    (hsol : IsSingleSpeciesSolution ε κ r (fun x s ↦ m (x - X s) s) n₀ n)
    (hreg : HasMortalityRegularity m) (hH0 : IsMortalityNonneg m)
    (hH1 : IsMortalityLocallyConvex L A₀ m) (hH2 : IsBirthDominating L r_L r m)
    (hH3 : HasThirdDerivPolyGrowth p A_m m) {t : ℝ} (ht : 0 ≤ t) (k : ℕ) :
    let q := traitDist n
    let M₁tilde := shiftedMean q X t
    |∫ y, (y - M₁tilde) ^ (k + 2) * taylorRemainder2 (fun z ↦ m z t) M₁tilde y *
        shiftedDist q X y t| ≤
      mortalityRem2Bound L r_L A_m p *
        ((1 + |M₁tilde| ^ p) * absCentralMoment q (k + 2) t +
          absCentralMoment q (k + 2 + p) t) := by
  intro q M₁tilde
  let Q := fun y ↦ shiftedDist q X y t
  let C_rem := mortalityRem2Bound L r_L A_m p
  have hint_lhs := integrable_pow_sub_mean_mul_taylorRemainder2_shiftedDist
    hsol hreg hH0 hH1 hH2 hH3 ht k
  have hQ_int := integrable_shiftedDist hsol X ht
  have hQ_kp2 := integrable_pow_abs_mul_shiftedDist hsol X (k + 2 + p) ht
  have hQ_k2 := integrable_abs_sub_pow_mul_of_le hQ_int hQ_kp2 M₁tilde (j := k + 2) (by omega)
  have hQ_k2p := integrable_abs_sub_pow_mul_of_le hQ_int hQ_kp2 M₁tilde (j := k + 2 + p) le_rfl
  have hint_rhs : Integrable (fun y ↦
      C_rem * ((1 + |M₁tilde| ^ p) * (|y - M₁tilde| ^ (k + 2) * Q y) +
        |y - M₁tilde| ^ (k + 2 + p) * Q y)) :=
    ((hQ_k2.const_mul _).add hQ_k2p).const_mul C_rem
  have hpt : ∀ y : ℝ,
      ‖(y - M₁tilde) ^ (k + 2) * taylorRemainder2 (fun z ↦ m z t) M₁tilde y * Q y‖ ≤
        C_rem * ((1 + |M₁tilde| ^ p) * (|y - M₁tilde| ^ (k + 2) * Q y) +
          |y - M₁tilde| ^ (k + 2 + p) * Q y) := by
    intro y
    have hQ_nn : 0 ≤ Q y := shiftedDist_nonneg hsol X ht y
    have hrem := abs_taylorRemainder2_mortality_le hreg hH0 hH1 hH2 hH3 ht M₁tilde y
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_of_nonneg hQ_nn]
    calc |y - M₁tilde| ^ (k + 2) * |taylorRemainder2 (fun z ↦ m z t) M₁tilde y| * Q y
        ≤ |y - M₁tilde| ^ (k + 2) *
            (C_rem * (1 + |M₁tilde| ^ p + |y - M₁tilde| ^ p)) * Q y := by gcongr
      _ = C_rem * ((1 + |M₁tilde| ^ p) * (|y - M₁tilde| ^ (k + 2) * Q y) +
            (|y - M₁tilde| ^ (k + 2) * |y - M₁tilde| ^ p) * Q y) := by ring
      _ = _ := by rw [← pow_add]
  have hnorm_le := (norm_integral_le_integral_norm _).trans
    (integral_mono hint_lhs.norm hint_rhs hpt)
  rw [integral_const_mul, integral_add (hQ_k2.const_mul _) hQ_k2p, integral_const_mul] at hnorm_le
  have hshift_mom : ∀ j : ℕ, (∫ y, |y - M₁tilde| ^ j * Q y) = absCentralMoment q j t := by
    intro j
    have heq : (fun y ↦ |y - M₁tilde| ^ j * Q y) =
        fun y ↦ |(y + X t) - meanTrait q t| ^ j * q (y + X t) t := by
      ext y; dsimp only [Q, M₁tilde]; rw [shiftedMean_apply, shiftedDist_apply]; ring_nf
    rw [heq, MeasureTheory.integral_add_right_eq_self
      (fun x ↦ |x - meanTrait q t| ^ j * q x t) (X t), absCentralMoment_apply]
  rw [hshift_mom (k + 2), hshift_mom (k + 2 + p)] at hnorm_le
  dsimp only [C_rem, M₁tilde, q] at hnorm_le
  rw [Real.norm_eq_abs] at hnorm_le
  exact hnorm_le

end Papers.arxiv_2501_07379
