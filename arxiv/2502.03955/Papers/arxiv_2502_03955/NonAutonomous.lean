module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rod Halburd, Risto Korhonen, Yan Liu,
   Techheang Meng, "On the extension of analytic solutions of first-order difference equations",
   arXiv:2502.03955, https://arxiv.org/abs/2502.03955, DOI:
   https://doi.org/10.1016/j.jmaa.2025.130336. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_03955.NonAutonomousBig
public import Papers.arxiv_2502_03955.StripBanach
public import TauCeti.Analysis.Complex.RiemannSurface.RationalFunction

import all Papers.arxiv_2502_03955.NonAutonomousBig
import all Papers.arxiv_2502_03955.StripBanach
import Mathlib.Analysis.Analytic.Composition
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import TauCeti.Analysis.Complex.UniformLimit

/-!
# Right-Strip Non-Autonomous Equations (`‖lam‖ < 1`) and Hyperbolic Autonomous Theorems

Formalization of the right-strip non-autonomous contraction (`0 < ‖lam‖ < 1`) and the hyperbolic
autonomous rational first-order difference equation theorems (`1 < ‖R'(γ)‖` and `0 < ‖R'(γ)‖ < 1`)
from `arXiv:2502.03955v1`, proved under standard Lean axioms (and re-exporting
`NonAutonomousBig` for the `1 < ‖lam‖` non-autonomous theorems `nonAuto_neg_existsUnique_of_bound`
and `th2_2`):

- `nonAuto_pos_existsUnique_of_bound`: generalized right-strip forward-telescoping contraction on
  `posStrip ρ' σ` for `0 < ‖lam‖ < 1`, `0 < ν ≤ 1`, and `0 ≤ M`.
- `th2_3`: repaired Theorem 2.3 (`HalburdKLM.tex:201-211`, `1093-1119`) on `posStrip ρ' σ`
  (`ρ' ≥ ρ`), obtained by specializing `M = 1`.
- `auto_lambdabig` and `auto_lambdasmall`: Theorems 1.2 and 1.3 (`HalburdKLM.tex:115-133`),
  obtained by shifting `R(γ + u) - γ` around a hyperbolic fixed point `γ` with `ν = 1`.
- `nonAuto_autonomous_nonvacuity`: concrete non-vacuity sanity check on quadratic rational maps
  with multipliers `λ = 2` and `λ = 1 / 2`.
-/

public section

namespace Papers.arxiv_2502_03955

open Complex Filter Metric Set Topology
open scoped BoundedContinuousFunction Manifold NNReal OnePoint Polynomial

section RightStrip

private noncomputable def posPre (lam : ℂ) (k : ℕ) (z : ℂ) : ℂ := -lam ^ (-(z + (k : ℂ) + 1))
private def posShift (k : ℕ) (z : ℂ) : ℂ := z + (k : ℂ)

private noncomputable def posTerm (lam : ℂ) (p q : ℕ)
    (a b : ℕ → TauCeti.RiemannSurface.MeromorphicFunction ℂ) (w : ℂ → ℂ) (z : ℂ) (k : ℕ) : ℂ :=
  posPre lam k z * nonAutoG lam p q a b (posShift k z) (lam ^ (posShift k z) * w (posShift k z))

private noncomputable def posKTot (lam : ℂ) (M σ : ℝ) (p q : ℕ) (α : ℂ) : ℝ :=
  let C_arg := Real.exp (Real.pi * σ)
  let C_clip :=
    4 * ((3 / 2 : ℝ) * ((p : ℝ) ^ 2 + ‖lam‖ * q * (q + 1)) + ((p : ℝ) + ‖lam‖ * q) * q)
  let K_r := C_arg * (‖α‖ + 1)
  let K_den := (q : ℝ) * M * K_r
  let K_self := 2 * ((p : ℝ) + ‖lam‖ * q) * M * ‖lam‖⁻¹ * C_arg ^ 3 * (‖α‖ + 1) ^ 2
  let K_lip := ‖lam‖⁻¹ * C_arg ^ 3 * (‖α‖ + 1) * C_clip * M
  K_r + 2 * K_den + 2 * (K_self / (1 - ‖lam‖)) + 2 * (K_lip / (1 - ‖lam‖)) + 1

private lemma posStrip_ball_solution {lam : ℂ} (hlam0 : lam ≠ 0) (hlam1 : ‖lam‖ < 1)
    {ν M σ : ℝ} (hν0 : 0 < ν) (hν1 : ν ≤ 1) (hM : 0 ≤ M)
    {p q : ℕ} {a b : ℕ → TauCeti.RiemannSurface.MeromorphicFunction ℂ}
    {ρ_c ρ : ℝ} (hρ : ρ_c ≤ ρ) (hρ_pos : 0 < ρ)
    (hcoeff : ∀ z ∈ posStrip ρ_c σ,
      (∀ j ∈ Finset.Icc 2 p, a j z ≠ ∞ ∧ ‖(a j).finitePart z‖ ≤ M * ν ^ ‖z‖) ∧
      (∀ k ∈ Finset.Icc 1 q, b k z ≠ ∞ ∧ ‖(b k).finitePart z‖ ≤ M * ν ^ ‖z‖))
    (α : ℂ) (hK : posKTot lam M σ p q α * ‖lam‖ ^ ρ ≤ 1) :
    ∃ w : ℂ → ℂ,
      AnalyticOnNhd ℂ w (posStrip ρ σ) ∧
      (∀ z ∈ posStrip ρ σ, ‖w z - α‖ ≤ 1) ∧
      (∀ z ∈ posStrip ρ σ,
        1 + ∑ k ∈ Finset.Icc 1 q, (b k).finitePart z * (lam ^ z * w z) ^ k ≠ 0) ∧
      (∀ z ∈ posStrip ρ σ,
        lam ^ (z + 1) * w (z + 1) = nonAutoStep lam p q a b z (lam ^ z * w z)) ∧
      Tendsto w (stripPosFilter σ) (𝓝 α) ∧
      (∀ w' : ℂ → ℂ, AnalyticOnNhd ℂ w' (posStrip ρ σ) →
        (∀ z ∈ posStrip ρ σ, ‖w' z - α‖ ≤ 1) →
        (∀ z ∈ posStrip ρ σ,
          lam ^ (z + 1) * w' (z + 1) = nonAutoStep lam p q a b z (lam ^ z * w' z)) →
        Tendsto w' (stripPosFilter σ) (𝓝 α) →
        Set.EqOn w' w (posStrip ρ σ)) := by
  dsimp only [posKTot] at hK
  set C_arg := Real.exp (Real.pi * σ)
  set C_clip :=
    4 * ((3 / 2 : ℝ) * ((p : ℝ) ^ 2 + ‖lam‖ * q * (q + 1)) + ((p : ℝ) + ‖lam‖ * q) * q)
  set K_r := C_arg * (‖α‖ + 1)
  set K_den := (q : ℝ) * M * K_r
  set K_self := 2 * ((p : ℝ) + ‖lam‖ * q) * M * ‖lam‖⁻¹ * C_arg ^ 3 * (‖α‖ + 1) ^ 2
  set K_lip := ‖lam‖⁻¹ * C_arg ^ 3 * (‖α‖ + 1) * C_clip * M
  have hlam_pos : 0 < ‖lam‖ := norm_pos_iff.mpr hlam0
  have hpow_nn : 0 ≤ ‖lam‖ ^ ρ := Real.rpow_nonneg hlam_pos.le _
  have hKr_nn : 0 ≤ K_r := by positivity
  have hKden_nn : 0 ≤ K_den := by positivity
  have hKself_nn : 0 ≤ K_self := by positivity
  have hKlip_nn : 0 ≤ K_lip := by positivity
  have hself_div : 0 ≤ K_self / (1 - ‖lam‖) := div_nonneg hKself_nn (by linarith)
  have hlip_div : 0 ≤ K_lip / (1 - ‖lam‖) := div_nonneg hKlip_nn (by linarith)
  have hKr_le : K_r * ‖lam‖ ^ ρ ≤ 1 :=
    (mul_le_mul_of_nonneg_right (by linarith) hpow_nn).trans hK
  have hKden_le : 2 * K_den * ‖lam‖ ^ ρ ≤ 1 :=
    (mul_le_mul_of_nonneg_right (by linarith) hpow_nn).trans hK
  have hKself_half : K_self * (1 - ‖lam‖)⁻¹ * ‖lam‖ ^ ρ ≤ 1 / 2 := by
    rw [← div_eq_mul_inv]
    linarith [(mul_le_mul_of_nonneg_right (by linarith : 2 * (K_self / (1 - ‖lam‖)) ≤ _)
      hpow_nn).trans hK]
  have hKlip_half : K_lip * (1 - ‖lam‖)⁻¹ * ‖lam‖ ^ ρ ≤ 1 / 2 := by
    rw [← div_eq_mul_inv]
    linarith [(mul_le_mul_of_nonneg_right (by linarith : 2 * (K_lip / (1 - ‖lam‖)) ≤ _)
      hpow_nn).trans hK]
  have hpow_le : ∀ {ζ : ℂ}, ζ ∈ posStrip ρ σ → ‖lam‖ ^ ζ.re ≤ ‖lam‖ ^ ρ := fun hζ ↦
    Real.rpow_le_rpow_of_exponent_ge hlam_pos hlam1.le (mem_posStrip_iff.mp hζ).1.le
  have hcan : ∀ ζ : ℂ, ‖lam‖ ^ (-ζ.re) * ‖lam‖ ^ ζ.re = 1 := fun ζ ↦ by
    rw [← Real.rpow_add hlam_pos, neg_add_cancel, Real.rpow_zero]
  have hpoint : ∀ {ζ : ℂ}, ζ ∈ posStrip ρ σ → ∀ {w : ℂ → ℂ}, ‖w ζ - α‖ ≤ 1 →
      ‖lam ^ ζ * w ζ‖ ≤ K_r * ‖lam‖ ^ ζ.re ∧ K_r * ‖lam‖ ^ ζ.re ≤ 1 ∧
      (q : ℝ) * M * (K_r * ‖lam‖ ^ ζ.re) ≤ 1 / 2 ∧
      (∀ j ∈ Finset.Icc 2 p, ‖(a j).finitePart ζ‖ ≤ M) ∧
      (∀ k ∈ Finset.Icc 1 q, ‖(b k).finitePart ζ‖ ≤ M) := by
    intro ζ hζ w hw
    have hw_norm : ‖w ζ‖ ≤ ‖α‖ + 1 := by
      have h1 := norm_add_le (w ζ - α) α; rw [sub_add_cancel] at h1; linarith
    have hu_le : ‖lam ^ ζ * w ζ‖ ≤ K_r * ‖lam‖ ^ ζ.re := by
      rw [norm_mul]
      exact (mul_le_mul (norm_cpow_strip_le hlam0 (mem_posStrip_iff.mp hζ).2) hw_norm
        (norm_nonneg _) (by positivity)).trans_eq (by dsimp [K_r]; ring)
    have hr1 : K_r * ‖lam‖ ^ ζ.re ≤ 1 :=
      (mul_le_mul_of_nonneg_left (hpow_le hζ) hKr_nn).trans hKr_le
    have hq_den : (q : ℝ) * M * (K_r * ‖lam‖ ^ ζ.re) ≤ 1 / 2 := by
      rw [show (q : ℝ) * M * (K_r * ‖lam‖ ^ ζ.re) = K_den * ‖lam‖ ^ ζ.re by dsimp [K_den]; ring]
      exact (mul_le_mul_of_nonneg_left (hpow_le hζ) hKden_nn).trans (by linarith [hKden_le])
    have hζc : ζ ∈ posStrip ρ_c σ := posStrip_mono hρ le_rfl hζ
    have hnu : M * ν ^ ‖ζ‖ ≤ M :=
      (mul_le_mul_of_nonneg_left (Real.rpow_le_one hν0.le hν1 (norm_nonneg ζ)) hM).trans_eq
        (mul_one M)
    exact ⟨hu_le, hr1, hq_den, fun j hj ↦ ((hcoeff ζ hζc).1 j hj).2.trans hnu,
      fun k hk ↦ ((hcoeff ζ hζc).2 k hk).2.trans hnu⟩
  have hself_pt : ∀ {ζ : ℂ}, ζ ∈ posStrip ρ σ → ∀ {w : ℂ → ℂ}, ‖w ζ - α‖ ≤ 1 →
      1 + ∑ k ∈ Finset.Icc 1 q, (b k).finitePart ζ * (lam ^ ζ * w ζ) ^ k ≠ 0 ∧
      ‖lam ^ (-(ζ + 1)) * nonAutoG lam p q a b ζ (lam ^ ζ * w ζ)‖ ≤ K_self * ‖lam‖ ^ ζ.re := by
    intro ζ hζ w hw
    obtain ⟨hu_le, hr1, hq_den, ha, hb⟩ := hpoint hζ hw
    have hden_ge := norm_den_ge_half hM (by positivity) hr1 hu_le hb hq_den
    have hG := nonAutoG_norm_le lam p q a b ζ (lam ^ ζ * w ζ) hM (by positivity) hr1 hu_le ha hb
      hq_den
    refine ⟨norm_pos_iff.mp (by linarith), ?_⟩
    rw [norm_mul]
    calc
      ‖lam ^ (-(ζ + 1))‖ * ‖nonAutoG lam p q a b ζ (lam ^ ζ * w ζ)‖
          ≤ (‖lam‖⁻¹ * C_arg * ‖lam‖ ^ (-ζ.re)) *
            (2 * ((p : ℝ) + ‖lam‖ * q) * M * (K_r * ‖lam‖ ^ ζ.re) ^ 2) :=
        mul_le_mul (norm_cpow_shift_neg_le hlam0 (mem_posStrip_iff.mp hζ).2) hG
          (norm_nonneg _) (by positivity)
      _ = 2 * ((p : ℝ) + ‖lam‖ * q) * M * ‖lam‖⁻¹ * C_arg * K_r ^ 2 *
          (‖lam‖ ^ (-ζ.re) * ‖lam‖ ^ ζ.re) * ‖lam‖ ^ ζ.re := by ring
      _ = K_self * ‖lam‖ ^ ζ.re := by rw [hcan, mul_one]; dsimp [K_self, K_r]; ring
  have hc_sum : Summable (fun k : ℕ ↦ ‖lam‖ ^ k) := summable_geometric_of_lt_one hlam_pos.le hlam1
  have htsum_c : ∑' k : ℕ, ‖lam‖ ^ k = (1 - ‖lam‖)⁻¹ :=
    tsum_geometric_of_lt_one hlam_pos.le hlam1
  have hpow_split : ∀ z : ℂ, ∀ k : ℕ, ‖lam‖ ^ (z + (k : ℂ)).re = ‖lam‖ ^ z.re * ‖lam‖ ^ k :=
    fun z k ↦ by
      simp only [Complex.add_re, Complex.natCast_re]
      rw [Real.rpow_add hlam_pos, Real.rpow_natCast]
  have hself_term : ∀ (w : ℂ → ℂ), (∀ z ∈ posStrip ρ σ, ‖w z - α‖ ≤ 1) →
      ∀ z ∈ posStrip ρ σ, ∀ k : ℕ,
        ‖posTerm lam p q a b w z k‖ ≤ K_self * ‖lam‖ ^ z.re * ‖lam‖ ^ k := by
    intro w hw z hz k
    have hζ := add_nat_mem_posStrip hz k
    dsimp only [posTerm, posPre]
    rw [neg_mul, norm_neg]
    exact ((hself_pt hζ (hw _ hζ)).2).trans_eq (by rw [hpow_split z k]; ring)
  obtain ⟨w, hw_an, hw_b, hw_fix, hw_est, hw_uniq_raw⟩ := strip_series_ball_solution
    (pre := posPre lam) (shift := posShift) (decay := fun z ↦ z.re) (ρ := ρ)
    (isOpen_posStrip ρ σ)
    (fun k ↦ (analyticOnNhd_const_cpow hlam0 fun _ _ ↦
      ((analyticAt_id.add analyticAt_const).add analyticAt_const).neg).neg)
    (fun k _ _ ↦ analyticAt_id.add analyticAt_const)
    (fun k _ hz ↦ add_nat_mem_posStrip hz k)
    hlam0
    (fun j hj ↦ analyticOnNhd_finitePart_of_ne_infty (isOpen_posStrip ρ σ) fun z hz ↦
      ((hcoeff z (posStrip_mono hρ le_rfl hz)).1 j hj).1)
    (fun k hk ↦ analyticOnNhd_finitePart_of_ne_infty (isOpen_posStrip ρ σ) fun z hz ↦
      ((hcoeff z (posStrip_mono hρ le_rfl hz)).2 k hk).1)
    hlam_pos hlam1 hKself_nn hKlip_nn (fun _ ↦ pow_nonneg hlam_pos.le _) hc_sum
    (fun _ hz ↦ (mem_posStrip_iff.mp hz).1.le)
    (by rwa [htsum_c]) (by rwa [htsum_c]) α
    (fun z hz w hw ↦ (hself_pt hz hw).1)
    hself_term
    (fun w₁ w₂ d hd hw₁ hw₂ hdiff z hz k ↦ by
      have hζ := add_nat_mem_posStrip hz k
      obtain ⟨hu₁, hr1, hq_den, ha, hb⟩ := hpoint hζ (hw₁ _ hζ)
      obtain ⟨hu₂, _, _, _, _⟩ := hpoint hζ (hw₂ _ hζ)
      have hGsub := nonAutoG_sub_norm_le lam p q a b (posShift k z)
        (lam ^ (posShift k z) * w₁ (posShift k z)) (lam ^ (posShift k z) * w₂ (posShift k z))
        hM (by positivity) hr1 hu₁ hu₂ ha hb hq_den
      have hudiff : ‖lam ^ (posShift k z) * w₁ (posShift k z) -
          lam ^ (posShift k z) * w₂ (posShift k z)‖ ≤ C_arg * ‖lam‖ ^ (posShift k z).re * d := by
        rw [← mul_sub, norm_mul]
        exact mul_le_mul (norm_cpow_strip_le hlam0 (mem_posStrip_iff.mp hζ).2) (hdiff _ hζ)
          (norm_nonneg _) (by positivity)
      change ‖posPre lam k z * nonAutoG lam p q a b (posShift k z) _ -
          posPre lam k z * nonAutoG lam p q a b (posShift k z) _‖ ≤ _
      dsimp only [posPre]
      rw [← mul_sub, neg_mul, norm_neg, norm_mul]
      calc
        ‖lam ^ (-(posShift k z + 1))‖ * ‖nonAutoG lam p q a b (posShift k z) _ -
            nonAutoG lam p q a b (posShift k z) _‖
            ≤ (‖lam‖⁻¹ * C_arg * ‖lam‖ ^ (-(posShift k z).re)) *
              (C_clip * M * (K_r * ‖lam‖ ^ (posShift k z).re) *
                (C_arg * ‖lam‖ ^ (posShift k z).re * d)) :=
          mul_le_mul (norm_cpow_shift_neg_le hlam0 (mem_posStrip_iff.mp hζ).2)
            (hGsub.trans (mul_le_mul_of_nonneg_left hudiff (by positivity)))
            (norm_nonneg _) (by positivity)
        _ = ‖lam‖⁻¹ * C_arg ^ 2 * K_r * C_clip * M *
            (‖lam‖ ^ (-(posShift k z).re) * ‖lam‖ ^ (posShift k z).re) *
            ‖lam‖ ^ (posShift k z).re * d := by ring
        _ = K_lip * ‖lam‖ ^ z.re * d * ‖lam‖ ^ k := by
          rw [hcan, mul_one]; dsimp only [posShift]
          rw [hpow_split z k]; dsimp [K_lip, K_r]; ring)
  refine ⟨w, hw_an, hw_b, fun z hz ↦ (hself_pt hz (hw_b z hz)).1, fun z hz ↦ ?_, ?_, ?_⟩
  · have hz1 : z + 1 ∈ posStrip ρ σ := by simpa using add_nat_mem_posStrip hz 1
    have hsum : Summable (posTerm lam p q a b w z) :=
      .of_norm (.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
        (hself_term w hw_b z hz) (hc_sum.mul_left _))
    have hshift : ∀ k : ℕ, posTerm lam p q a b w z (k + 1) = posTerm lam p q a b w (z + 1) k :=
      fun k ↦ by
        simp only [posTerm, posPre, posShift, Nat.cast_add, Nat.cast_one]
        have h1 : z + ((k : ℂ) + 1) = z + 1 + (k : ℂ) := by ring
        rw [h1]
    have hw_step :
        w (z + 1) = lam ^ (-(z + 1)) * nonAutoG lam p q a b z (lam ^ z * w z) + w z := by
      have h0 : posTerm lam p q a b w z 0 =
          -lam ^ (-(z + 1)) * nonAutoG lam p q a b z (lam ^ z * w z) := by
        simp [posTerm, posPre, posShift]
      have hfix1 : α + ∑' k : ℕ, posTerm lam p q a b w (z + 1) k = w (z + 1) :=
        (hw_fix (z + 1) hz1).symm
      have hsplit : w z =
          -lam ^ (-(z + 1)) * nonAutoG lam p q a b z (lam ^ z * w z) + w (z + 1) := by
        calc
          w z = α + ∑' k : ℕ, posTerm lam p q a b w z k := hw_fix z hz
          _ = α + (posTerm lam p q a b w z 0 + ∑' k : ℕ, posTerm lam p q a b w (z + 1) k) := by
            rw [hsum.tsum_eq_zero_add, tsum_congr hshift]
          _ = posTerm lam p q a b w z 0 +
              (α + ∑' k : ℕ, posTerm lam p q a b w (z + 1) k) := by ring
          _ = -lam ^ (-(z + 1)) * nonAutoG lam p q a b z (lam ^ z * w z) + w (z + 1) := by
            rw [h0, hfix1]
      linear_combination -hsplit
    calc
      lam ^ (z + 1) * w (z + 1)
          = (lam ^ (z + 1) * lam ^ (-(z + 1))) * nonAutoG lam p q a b z (lam ^ z * w z) +
            (lam ^ (z + 1) * w z) := by rw [hw_step]; ring
      _ = nonAutoG lam p q a b z (lam ^ z * w z) + lam * (lam ^ z * w z) := by
        have h1 : lam ^ (z + 1) * lam ^ (-(z + 1)) = 1 := by
          rw [← Complex.cpow_add _ _ hlam0, add_neg_cancel, Complex.cpow_zero]
        have h2 : lam ^ (z + 1) = lam * lam ^ z := by
          rw [add_comm z 1, Complex.cpow_add 1 z hlam0, Complex.cpow_one]
        rw [h1, one_mul, h2]; ring
      _ = nonAutoStep lam p q a b z (lam ^ z * w z) := by
        rw [add_comm]
        exact add_nonAutoG_eq_nonAutoStep lam p q a b z (lam ^ z * w z)
          (hself_pt hz (hw_b z hz)).1
  · rw [tendsto_stripPosFilter_iff]
    intro s hs
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hs
    have hlim : Tendsto (fun x : ℝ ↦ (K_self * (∑' k, ‖lam‖ ^ k)) * ‖lam‖ ^ x)
        atTop (𝓝 ((K_self * (∑' k, ‖lam‖ ^ k)) * 0)) :=
      tendsto_const_nhds.mul (tendsto_rpow_atTop_of_base_lt_one ‖lam‖ (by linarith) hlam1)
    rw [mul_zero] at hlim
    obtain ⟨R, hR⟩ := eventually_atTop.mp (hlim.eventually (gt_mem_nhds hε))
    refine ⟨max R ρ, lt_of_lt_of_le hρ_pos (le_max_right R ρ), fun z hz ↦ ?_⟩
    have hzU := posStrip_mono (le_max_right R ρ) le_rfl hz
    have hzR : R ≤ z.re := le_trans (le_max_left R ρ) (mem_posStrip_iff.mp hz).1.le
    exact hball ((dist_eq_norm _ _).trans_lt ((hw_est z hzU).trans_lt (hR z.re hzR)))
  · intro w' hw'_an hw'_b hw'_eq hw'_lim
    refine hw_uniq_raw w' hw'_an hw'_b fun z hz ↦ ?_
    have hstep_k : ∀ k : ℕ, w' (z + (k : ℂ)) - w' (z + ((k + 1 : ℕ) : ℂ)) =
        posTerm lam p q a b w' z k := fun k ↦ by
      have hζ := add_nat_mem_posStrip hz k
      have hstep := hw'_eq _ hζ
      have hden := (hself_pt hζ (hw'_b _ hζ)).1
      rw [← add_nonAutoG_eq_nonAutoStep lam p q a b _ _ hden] at hstep
      have hmul := congrArg (fun t : ℂ ↦ lam ^ (-(z + (k : ℂ) + 1)) * t) hstep
      have h1 : lam ^ (-(z + (k : ℂ) + 1)) * (lam ^ (z + (k : ℂ) + 1) * w' (z + (k : ℂ) + 1)) =
          w' (z + (k : ℂ) + 1) := by
        rw [← mul_assoc, ← Complex.cpow_add _ _ hlam0, neg_add_cancel, Complex.cpow_zero, one_mul]
      have h2 : lam ^ (-(z + (k : ℂ) + 1)) * (lam * (lam ^ (z + (k : ℂ)) * w' (z + (k : ℂ)))) =
          w' (z + (k : ℂ)) := by
        have hexp : -(z + (k : ℂ) + 1) + (1 + (z + (k : ℂ))) = 0 := by ring
        calc
          lam ^ (-(z + (k : ℂ) + 1)) * (lam * (lam ^ (z + (k : ℂ)) * w' (z + (k : ℂ))))
              = (lam ^ (-(z + (k : ℂ) + 1)) * (lam ^ (1 : ℂ) * lam ^ (z + (k : ℂ)))) *
                w' (z + (k : ℂ)) := by rw [Complex.cpow_one]; ring
          _ = lam ^ (-(z + (k : ℂ) + 1) + (1 + (z + (k : ℂ)))) * w' (z + (k : ℂ)) := by
            rw [← Complex.cpow_add _ _ hlam0, ← Complex.cpow_add _ _ hlam0]
          _ = w' (z + (k : ℂ)) := by rw [hexp, Complex.cpow_zero, one_mul]
      rw [mul_add, h1, h2] at hmul
      dsimp only [posTerm, posPre, posShift]
      have hzk : z + ((k + 1 : ℕ) : ℂ) = z + (k : ℂ) + 1 := by push_cast; ring
      rw [hzk, neg_mul]
      linear_combination -hmul
    have hsum_N : ∀ N : ℕ, w' z - w' (z + (N : ℂ)) =
        ∑ k ∈ Finset.range N, posTerm lam p q a b w' z k := fun N ↦ by
      have htele := Finset.sum_range_sub' (fun k : ℕ ↦ w' (z + (k : ℂ))) N
      simp only [Nat.cast_zero, add_zero] at htele
      exact htele.symm.trans (Finset.sum_congr rfl fun k _ ↦ hstep_k k)
    have hs : Summable (posTerm lam p q a b w' z) :=
      .of_norm (.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
        (hself_term w' hw'_b z hz) (hc_sum.mul_left _))
    have hlim_lhs : Tendsto (fun N : ℕ ↦ w' z - w' (z + (N : ℂ))) atTop (𝓝 (w' z - α)) :=
      tendsto_const_nhds.sub (hw'_lim.comp (tendsto_add_natCast_stripPosFilter z
        (mem_posStrip_iff.mp hz).2))
    have heq : w' z - α = ∑' k : ℕ, posTerm lam p q a b w' z k :=
      tendsto_nhds_unique (hlim_lhs.congr hsum_N) hs.hasSum.tendsto_sum_nat
    change w' z = α + ∑' k : ℕ, posTerm lam p q a b w' z k
    exact (sub_eq_iff_eq_add.mp heq).trans (add_comm _ _)

/-- Generalized right-strip existence and uniqueness for the non-autonomous difference equation
`(2.1)` (`0 < ‖lam‖ < 1`, `0 < ν ≤ 1`, `0 ≤ M`) on `posStrip ρ' σ` (`D̂(ρ', σ)`). -/
theorem nonAuto_pos_existsUnique_of_bound (lam : ℂ) (hlam0 : lam ≠ 0) (hlam1 : ‖lam‖ < 1)
    (ν : ℝ) (hν0 : 0 < ν) (hν1 : ν ≤ 1) (M : ℝ) (hM : 0 ≤ M) (p q : ℕ)
    (a b : ℕ → TauCeti.RiemannSurface.MeromorphicFunction ℂ)
    (σ : ℝ) (hσ : 0 < σ) (ρ : ℝ)
    (hcoeff : ∀ z ∈ posStrip ρ σ,
      (∀ j ∈ Finset.Icc 2 p, a j z ≠ ∞ ∧ ‖(a j).finitePart z‖ ≤ M * ν ^ ‖z‖) ∧
      (∀ k ∈ Finset.Icc 1 q, b k z ≠ ∞ ∧ ‖(b k).finitePart z‖ ≤ M * ν ^ ‖z‖))
    (α : ℂ) :
    ∃ ρ' ≥ ρ, 0 < ρ' ∧ ∃ y : ℂ → ℂ,
      AnalyticOnNhd ℂ y (posStrip ρ' σ) ∧
      (∀ z ∈ posStrip ρ' σ, 1 + ∑ k ∈ Finset.Icc 1 q, (b k).finitePart z * y z ^ k ≠ 0) ∧
      (∀ z ∈ posStrip ρ' σ, y (z + 1) = nonAutoStep lam p q a b z (y z)) ∧
      Tendsto (fun z ↦ y z * lam ^ (-z)) (stripPosFilter σ) (𝓝 α) ∧
      (∀ (ρ'' : ℝ) (y' : ℂ → ℂ), ρ' ≤ ρ'' →
        AnalyticOnNhd ℂ y' (posStrip ρ'' σ) →
        (∀ z ∈ posStrip ρ'' σ, y' (z + 1) = nonAutoStep lam p q a b z (y' z)) →
        Tendsto (fun z ↦ y' z * lam ^ (-z)) (stripPosFilter σ) (𝓝 α) →
        Set.EqOn y' y (posStrip ρ'' σ)) := by
  have hlam_pos : 0 < ‖lam‖ := norm_pos_iff.mpr hlam0
  obtain ⟨ρ', hρ'_ge, hK⟩ := exists_rpow_mul_le (K := posKTot lam M σ p q α) ρ hlam_pos hlam1
  have hρ_le : ρ ≤ ρ' := (le_max_left ρ 1).trans hρ'_ge
  have hρ'_pos : 0 < ρ' := lt_of_lt_of_le zero_lt_one ((le_max_right ρ 1).trans hρ'_ge)
  obtain ⟨w, hw_an, hw_b, hw_den, hw_step, hw_lim, _⟩ :=
    posStrip_ball_solution hlam0 hlam1 hν0 hν1 hM hρ_le hρ'_pos hcoeff α hK
  let y : ℂ → ℂ := fun z ↦ lam ^ z * w z
  have hcan : ∀ z : ℂ, y z * lam ^ (-z) = w z := fun z ↦ by
    dsimp [y]
    rw [mul_comm (lam ^ z), mul_assoc, ← Complex.cpow_add _ _ hlam0, add_neg_cancel,
      Complex.cpow_zero, mul_one]
  refine ⟨ρ', hρ_le, hρ'_pos, y,
    (analyticOnNhd_const_cpow hlam0 fun _ _ ↦ analyticAt_id).mul hw_an,
    hw_den, hw_step, by simpa [hcan] using hw_lim, fun ρ'' y' hρ'' hy'_an hy'_eq hy'_lim ↦ ?_⟩
  have hev : ∀ᶠ z in stripPosFilter σ, ‖y' z * lam ^ (-z) - α‖ ≤ 1 := by
    simpa [Metric.mem_closedBall, dist_eq_norm] using
      hy'_lim.eventually (Metric.closedBall_mem_nhds α zero_lt_one)
  obtain ⟨ρ₁, _, hρ₁⟩ := eventually_stripPosFilter_iff.mp hev
  let R := max (max ρ' ρ'') ρ₁
  have hR_ρ' : ρ' ≤ R := (le_max_left _ _).trans (le_max_left _ _)
  have hR_ρ'' : ρ'' ≤ R := (le_max_right _ _).trans (le_max_left _ _)
  have hR_ρ₁ : ρ₁ ≤ R := le_max_right _ _
  have hR_pos : 0 < R := lt_of_lt_of_le hρ'_pos hR_ρ'
  have hKtot_nn : 0 ≤ posKTot lam M σ p q α := by
    dsimp only [posKTot]
    have h1 : 0 < 1 - ‖lam‖ := by linarith
    positivity
  have hKR : posKTot lam M σ p q α * ‖lam‖ ^ R ≤ 1 :=
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hlam_pos hlam1.le hR_ρ')
      hKtot_nn).trans hK
  obtain ⟨wR, _, _, _, _, _, hwR_uniq⟩ :=
    posStrip_ball_solution hlam0 hlam1 hν0 hν1 hM (hρ_le.trans hR_ρ') hR_pos hcoeff α hKR
  have hcan' : ∀ (g : ℂ → ℂ) (z : ℂ), lam ^ z * (g z * lam ^ (-z)) = g z := fun g z ↦ by
    rw [mul_left_comm, ← Complex.cpow_add _ _ hlam0, add_neg_cancel, Complex.cpow_zero, mul_one]
  have heq₁ := hwR_uniq (fun z ↦ y' z * lam ^ (-z))
    ((hy'_an.mono (posStrip_mono hR_ρ'' le_rfl)).mul
      (analyticOnNhd_const_cpow hlam0 fun _ _ ↦ analyticAt_id.neg))
    (fun z hz ↦ hρ₁ z (posStrip_mono hR_ρ₁ le_rfl hz))
    (fun z hz ↦ by rw [hcan' y', hcan' y']; exact hy'_eq z (posStrip_mono hR_ρ'' le_rfl hz))
    hy'_lim
  have heq₂ := hwR_uniq w (hw_an.mono (posStrip_mono hR_ρ' le_rfl))
    (fun z hz ↦ hw_b z (posStrip_mono hR_ρ' le_rfl hz))
    (fun z hz ↦ hw_step z (posStrip_mono hR_ρ' le_rfl hz)) hw_lim
  obtain ⟨z₀, hz₀⟩ := nonempty_posStrip (ρ := R) hσ
  refine hy'_an.eqOn_of_preconnected_of_eventuallyEq
    (((analyticOnNhd_const_cpow hlam0 fun _ _ ↦ analyticAt_id).mul hw_an).mono
      (posStrip_mono hρ'' le_rfl))
    (isPreconnected_posStrip ρ'' σ) (posStrip_mono hR_ρ'' le_rfl hz₀) ?_
  filter_upwards [(isOpen_posStrip R σ).mem_nhds hz₀] with z hz
  rw [← hcan' y' z]
  exact congrArg (lam ^ z * ·) ((heq₁ hz).trans (heq₂ hz).symm)

/-- Repaired Theorem 2.3 (`HalburdKLM.tex:201-211`, `1093-1119`): for `0 < ν < ‖lam‖ < 1`, if
the meromorphic coefficients `a_j, b_k` satisfy `‖a_j(z)‖ ≤ ν ^ ‖z‖` and `‖b_k(z)‖ ≤ ν ^ ‖z‖` on
the right half-strip `posStrip ρ σ` (`D̂(ρ, σ)`), then for every `α : ℂ` there exists `ρ' ≥ ρ`
such that equation `(2.1)` has a unique analytic solution on `posStrip ρ' σ` satisfying
`y(z) * lam ^ (-z) → α` along `stripPosFilter σ`. -/
theorem th2_3 (lam : ℂ) (ν : ℝ) (hν0 : 0 < ν) (hν : ν < ‖lam‖) (hlam1 : ‖lam‖ < 1)
    (p q : ℕ) (a b : ℕ → TauCeti.RiemannSurface.MeromorphicFunction ℂ)
    (σ : ℝ) (hσ : 0 < σ) (ρ : ℝ)
    (hcoeff : ∀ z ∈ posStrip ρ σ,
      (∀ j ∈ Finset.Icc 2 p, a j z ≠ ∞ ∧ ‖(a j).finitePart z‖ ≤ ν ^ ‖z‖) ∧
      (∀ k ∈ Finset.Icc 1 q, b k z ≠ ∞ ∧ ‖(b k).finitePart z‖ ≤ ν ^ ‖z‖))
    (α : ℂ) :
    ∃ ρ' ≥ ρ, 0 < ρ' ∧ ∃ y : ℂ → ℂ,
      AnalyticOnNhd ℂ y (posStrip ρ' σ) ∧
      (∀ z ∈ posStrip ρ' σ, 1 + ∑ k ∈ Finset.Icc 1 q, (b k).finitePart z * y z ^ k ≠ 0) ∧
      (∀ z ∈ posStrip ρ' σ, y (z + 1) = nonAutoStep lam p q a b z (y z)) ∧
      Tendsto (fun z ↦ y z * lam ^ (-z)) (stripPosFilter σ) (𝓝 α) ∧
      (∀ (ρ'' : ℝ) (y' : ℂ → ℂ), ρ' ≤ ρ'' →
        AnalyticOnNhd ℂ y' (posStrip ρ'' σ) →
        (∀ z ∈ posStrip ρ'' σ, y' (z + 1) = nonAutoStep lam p q a b z (y' z)) →
        Tendsto (fun z ↦ y' z * lam ^ (-z)) (stripPosFilter σ) (𝓝 α) →
        Set.EqOn y' y (posStrip ρ'' σ)) :=
  nonAuto_pos_existsUnique_of_bound lam (norm_pos_iff.mp (by linarith)) hlam1 ν hν0 (by linarith)
    1 zero_le_one p q a b σ hσ ρ (by simpa only [one_mul] using hcoeff) α

end RightStrip

section AutonomousSpecializations

private lemma poly_eval_split_ge2 {P : ℂ[X]} (h0 : P.eval 0 = 0) (u : ℂ) :
    P.eval u = P.coeff 1 * u + ∑ j ∈ Finset.Icc 2 P.natDegree, P.coeff j * u ^ j := by
  rw [Polynomial.eval_eq_sum_range]
  have hc0 : P.coeff 0 = 0 := by simpa [Polynomial.coeff_zero_eq_eval_zero] using h0
  rcases Nat.eq_zero_or_pos P.natDegree with hd | hd
  · rw [hd, Finset.sum_range_one, hc0, Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
    simp
  · rw [Finset.sum_range_succ', pow_zero, mul_one, hc0, add_zero]
    rw [show P.natDegree = (P.natDegree - 1) + 1 by omega, Finset.sum_range_succ',
      zero_add, pow_one, add_comm]
    congr 1
    refine Finset.sum_bij (fun i _ ↦ i + 2) ?_ ?_ ?_ ?_
    · intro i hi; exact Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hi; omega⟩
    · intro i₁ _ i₂ _ h; omega
    · intro j hj
      obtain ⟨hj2, hjd⟩ := Finset.mem_Icc.mp hj
      exact ⟨j - 2, Finset.mem_range.mpr (by omega), by omega⟩
    · intro i _; ring_nf

private lemma poly_eval_split_ge1 (Q : ℂ[X]) (u : ℂ) :
    Q.eval u = Q.eval 0 + ∑ k ∈ Finset.Icc 1 Q.natDegree, Q.coeff k * u ^ k := by
  rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ', pow_zero, mul_one,
    Polynomial.coeff_zero_eq_eval_zero, add_comm]
  congr 1
  refine Finset.sum_bij (fun i _ ↦ i + 1) ?_ ?_ ?_ ?_
  · intro i hi; exact Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hi; omega⟩
  · intro i₁ _ i₂ _ h; omega
  · intro j hj
    obtain ⟨hj1, hjd⟩ := Finset.mem_Icc.mp hj
    exact ⟨j - 1, Finset.mem_range.mpr (by omega), by omega⟩
  · intro i _; rfl

private lemma ratShift_deriv_eq {R : RatFunc ℂ} {γ : ℂ} (hden : R.denom.eval γ ≠ 0)
    (hfix : R.eval (RingHom.id ℂ) γ = γ) :
    deriv (ValueDistribution.evalRatFunc R) γ =
      (ratShiftPolyNum R γ).coeff 1 / (ratShiftPolyDen R γ).eval 0 := by
  set P := ratShiftPolyNum R γ
  set Q := ratShiftPolyDen R γ
  have hQ0 : Q.eval 0 ≠ 0 := ratShiftPolyDen_eval_zero R hden
  have hP0 : P.eval 0 = 0 := ratShiftPolyNum_eval_zero R hfix hden
  have hF : HasDerivAt (fun u : ℂ ↦ ValueDistribution.evalRatFunc R (γ + u) - γ)
      (deriv (ValueDistribution.evalRatFunc R) γ) 0 := by
    have h1 : HasDerivAt (ValueDistribution.evalRatFunc R)
        (deriv (ValueDistribution.evalRatFunc R) γ) (γ + 0) := by
      simpa using (analyticAt_evalRatFunc hden).differentiableAt.hasDerivAt
    have h2 : HasDerivAt (fun u : ℂ ↦ γ + u) 1 0 := by
      simpa using (hasDerivAt_id (0 : ℂ)).const_add γ
    simpa [Function.comp_def] using (h1.comp 0 h2).sub_const γ
  have hPQ : HasDerivAt (fun u : ℂ ↦ P.eval u / Q.eval u) (P.coeff 1 / Q.eval 0) 0 := by
    have hd := ((P.hasStrictDerivAt 0).fun_div (Q.hasStrictDerivAt 0) hQ0).hasDerivAt
    refine hd.congr_deriv ?_
    have hPd : P.derivative.eval 0 = P.coeff 1 := by
      rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_derivative]; simp
    rw [hP0, hPd, zero_mul, sub_zero]
    field_simp [hQ0]
  have hev : (fun u : ℂ ↦ ValueDistribution.evalRatFunc R (γ + u) - γ) =ᶠ[𝓝 0]
      fun u ↦ P.eval u / Q.eval u := by
    filter_upwards [Q.continuous.continuousAt.eventually_ne hQ0] with u hu
    rcases evalRatFunc_add_sub R γ u with h | h
    · exact h
    · exact absurd h hu
  exact (hF.congr_of_eventuallyEq hev.symm).unique hPQ

private noncomputable def ratShiftCoeffA (R : RatFunc ℂ) (γ : ℂ) (j : ℕ) :
    TauCeti.RiemannSurface.MeromorphicFunction ℂ :=
  algebraMap ℂ _ ((ratShiftPolyNum R γ).coeff j / (ratShiftPolyDen R γ).eval 0)

private noncomputable def ratShiftCoeffB (R : RatFunc ℂ) (γ : ℂ) (k : ℕ) :
    TauCeti.RiemannSurface.MeromorphicFunction ℂ :=
  algebraMap ℂ _ ((ratShiftPolyDen R γ).coeff k / (ratShiftPolyDen R γ).eval 0)

private lemma ratShift_nonAuto_data (R : RatFunc ℂ) {γ : ℂ} (hden : R.denom.eval γ ≠ 0)
    (hfix : R.eval (RingHom.id ℂ) γ = γ) :
    ∃ M : ℝ, 0 ≤ M ∧
      (∀ z : ℂ,
        (∀ j ∈ Finset.Icc 2 (ratShiftPolyNum R γ).natDegree,
          ratShiftCoeffA R γ j z ≠ ∞ ∧ ‖(ratShiftCoeffA R γ j).finitePart z‖ ≤ M) ∧
        (∀ k ∈ Finset.Icc 1 (ratShiftPolyDen R γ).natDegree,
          ratShiftCoeffB R γ k z ≠ ∞ ∧ ‖(ratShiftCoeffB R γ k).finitePart z‖ ≤ M)) ∧
      (∀ z u : ℂ, 1 + ∑ k ∈ Finset.Icc 1 (ratShiftPolyDen R γ).natDegree,
        (ratShiftCoeffB R γ k).finitePart z * u ^ k =
        R.denom.eval (γ + u) / (ratShiftPolyDen R γ).eval 0) ∧
      (∀ z u : ℂ, R.denom.eval (γ + u) ≠ 0 →
        nonAutoStep (deriv (ValueDistribution.evalRatFunc R) γ)
          (ratShiftPolyNum R γ).natDegree (ratShiftPolyDen R γ).natDegree
          (ratShiftCoeffA R γ) (ratShiftCoeffB R γ) z u =
          ValueDistribution.evalRatFunc R (γ + u) - γ) := by
  set P := ratShiftPolyNum R γ
  set Q := ratShiftPolyDen R γ
  set c₀ := Q.eval 0
  have hc₀ : c₀ ≠ 0 := ratShiftPolyDen_eval_zero R hden
  have hlam : deriv (ValueDistribution.evalRatFunc R) γ = P.coeff 1 / c₀ :=
    ratShift_deriv_eq hden hfix
  let M : ℝ := (∑ j ∈ Finset.Icc 2 P.natDegree, ‖P.coeff j / c₀‖) +
    (∑ k ∈ Finset.Icc 1 Q.natDegree, ‖Q.coeff k / c₀‖)
  have ha_ne : ∀ (j : ℕ) (z : ℂ), ratShiftCoeffA R γ j z ≠ ∞ := fun j z ↦ by
    dsimp only [ratShiftCoeffA]
    rw [congrFun (TauCeti.RiemannSurface.MeromorphicFunction.coe_algebraMap (P.coeff j / c₀)) z]
    exact OnePoint.coe_ne_infty _
  have hb_ne : ∀ (k : ℕ) (z : ℂ), ratShiftCoeffB R γ k z ≠ ∞ := fun k z ↦ by
    dsimp only [ratShiftCoeffB]
    rw [congrFun (TauCeti.RiemannSurface.MeromorphicFunction.coe_algebraMap (Q.coeff k / c₀)) z]
    exact OnePoint.coe_ne_infty _
  have ha_fp : ∀ (j : ℕ) (z : ℂ), (ratShiftCoeffA R γ j).finitePart z = P.coeff j / c₀ :=
    fun j z ↦ congrFun (TauCeti.RiemannSurface.MeromorphicFunction.finitePart_algebraMap
      (P.coeff j / c₀)) z
  have hb_fp : ∀ (k : ℕ) (z : ℂ), (ratShiftCoeffB R γ k).finitePart z = Q.coeff k / c₀ :=
    fun k z ↦ congrFun (TauCeti.RiemannSurface.MeromorphicFunction.finitePart_algebraMap
      (Q.coeff k / c₀)) z
  have hQ_eq : ∀ z u : ℂ, 1 + ∑ k ∈ Finset.Icc 1 Q.natDegree,
      (ratShiftCoeffB R γ k).finitePart z * u ^ k = R.denom.eval (γ + u) / c₀ := fun z u ↦ by
    simp_rw [hb_fp]
    have hQe : Q.eval u = R.denom.eval (γ + u) := by
      simp [Q, ratShiftPolyDen_eq, add_comm]
    rw [← hQe, poly_eval_split_ge1 Q u, add_div, div_self hc₀, Finset.sum_div]
    congr 1; exact Finset.sum_congr rfl fun k _ ↦ by ring
  refine ⟨M, by positivity, fun z ↦ ⟨fun j hj ↦ ?_, fun k hk ↦ ?_⟩, hQ_eq, fun z u hu ↦ ?_⟩
  · refine ⟨ha_ne j z, ?_⟩
    rw [ha_fp]
    have h1 : ‖P.coeff j / c₀‖ ≤ ∑ i ∈ Finset.Icc 2 P.natDegree, ‖P.coeff i / c₀‖ :=
      Finset.single_le_sum (f := fun i ↦ ‖P.coeff i / c₀‖) (fun _ _ ↦ norm_nonneg _) hj
    exact h1.trans (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _))
  · refine ⟨hb_ne k z, ?_⟩
    rw [hb_fp]
    have h1 : ‖Q.coeff k / c₀‖ ≤ ∑ i ∈ Finset.Icc 1 Q.natDegree, ‖Q.coeff i / c₀‖ :=
      Finset.single_le_sum (f := fun i ↦ ‖Q.coeff i / c₀‖) (fun _ _ ↦ norm_nonneg _) hk
    exact h1.trans (le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _))
  · have hP_eq : deriv (ValueDistribution.evalRatFunc R) γ * u +
        ∑ j ∈ Finset.Icc 2 P.natDegree, (ratShiftCoeffA R γ j).finitePart z * u ^ j =
        P.eval u / c₀ := by
      simp_rw [ha_fp, hlam]
      rw [poly_eval_split_ge2 (ratShiftPolyNum_eval_zero R hfix hden) u, add_div, Finset.sum_div]
      congr 1; · ring
      · exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [nonAutoStep_eq, hP_eq, hQ_eq, div_div_div_cancel_right₀ hc₀]
    rcases evalRatFunc_add_sub R γ u with h | h
    · rw [h, ratShiftPolyDen_eq]; simp [P, add_comm]
    · exact absurd (by simpa [ratShiftPolyDen_eq, add_comm] using h) hu

private lemma tendsto_cpow_zero_stripNegFilter {lam : ℂ} (hlam : 1 < ‖lam‖) :
    Tendsto (fun z : ℂ ↦ lam ^ z) (stripNegFilter 1) (𝓝 0) := by
  have hlam0 : lam ≠ 0 := norm_pos_iff.mp (by linarith)
  have hinv_nn : 0 ≤ ‖lam‖⁻¹ := inv_nonneg.mpr (norm_nonneg lam)
  rw [tendsto_stripNegFilter_iff]
  intro s hs
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hs
  have hlim : Tendsto (fun x : ℝ ↦ Real.exp (Real.pi * 1) * (‖lam‖⁻¹) ^ x)
      atTop (𝓝 (Real.exp (Real.pi * 1) * 0)) :=
    tendsto_const_nhds.mul
      (tendsto_rpow_atTop_of_base_lt_one _ (by linarith) (inv_lt_one_of_one_lt₀ hlam))
  rw [mul_zero] at hlim
  obtain ⟨R₀, hR₀⟩ := eventually_atTop.mp (hlim.eventually (gt_mem_nhds hε))
  refine ⟨max R₀ 1, by positivity, fun z hz ↦ hball ?_⟩
  rw [Metric.mem_ball, dist_zero_right]
  have hpow : ‖lam‖ ^ z.re = (‖lam‖⁻¹) ^ (-z.re) := by
    rw [Real.inv_rpow (norm_nonneg lam), Real.rpow_neg (norm_nonneg lam) z.re, inv_inv]
  refine (norm_cpow_strip_le hlam0 (mem_negStrip_iff.mp hz).2).trans_lt ?_
  rw [hpow]
  exact hR₀ (-z.re) (by rw [mem_negStrip_iff] at hz; linarith [le_max_left R₀ 1, hz.1])

private lemma nonAuto_merom_eval_coe {lam : ℂ} {p q : ℕ}
    {a b : ℕ → TauCeti.RiemannSurface.MeromorphicFunction ℂ}
    {u : TauCeti.RiemannSurface.MeromorphicFunction ℂ} {z : ℂ} {v : ℂ}
    (hu : u z = (v : OnePoint ℂ))
    (ha : ∀ j ∈ Finset.Icc 2 p, a j z ≠ ∞)
    (hb : ∀ k ∈ Finset.Icc 1 q, b k z ≠ ∞)
    (hden : 1 + ∑ k ∈ Finset.Icc 1 q, (b k).finitePart z * v ^ k ≠ 0) :
    ((algebraMap ℂ (TauCeti.RiemannSurface.MeromorphicFunction ℂ) lam * u +
        ∑ j ∈ Finset.Icc 2 p, a j * u ^ j) /
      (1 + ∑ k ∈ Finset.Icc 1 q, b k * u ^ k)) z =
      ((nonAutoStep lam p q a b z v : ℂ) : OnePoint ℂ) := by
  have hnum : (algebraMap ℂ (TauCeti.RiemannSurface.MeromorphicFunction ℂ) lam * u +
      ∑ j ∈ Finset.Icc 2 p, a j * u ^ j) z =
      ((lam * v + ∑ j ∈ Finset.Icc 2 p, (a j).finitePart z * v ^ j : ℂ) : OnePoint ℂ) :=
    TauCeti.RiemannSurface.MeromorphicFunction.add_apply_of_eq_coe
      (TauCeti.RiemannSurface.MeromorphicFunction.mul_apply_of_eq_coe
        (congrFun (TauCeti.RiemannSurface.MeromorphicFunction.coe_algebraMap lam) z) hu)
      (TauCeti.RiemannSurface.MeromorphicFunction.sum_apply_of_eq_coe fun j hj ↦
        TauCeti.RiemannSurface.MeromorphicFunction.mul_apply_of_eq_coe
          (TauCeti.RiemannSurface.MeromorphicFunction.coe_finitePart (ha j hj)).symm
          (TauCeti.RiemannSurface.MeromorphicFunction.pow_apply_of_eq_coe hu j))
  have hden_v : (1 + ∑ k ∈ Finset.Icc 1 q, b k * u ^ k) z =
      ((1 + ∑ k ∈ Finset.Icc 1 q, (b k).finitePart z * v ^ k : ℂ) : OnePoint ℂ) :=
    TauCeti.RiemannSurface.MeromorphicFunction.add_apply_of_eq_coe
      (congrFun TauCeti.RiemannSurface.MeromorphicFunction.coe_one z)
      (TauCeti.RiemannSurface.MeromorphicFunction.sum_apply_of_eq_coe fun k hk ↦
        TauCeti.RiemannSurface.MeromorphicFunction.mul_apply_of_eq_coe
          (TauCeti.RiemannSurface.MeromorphicFunction.coe_finitePart (hb k hk)).symm
          (TauCeti.RiemannSurface.MeromorphicFunction.pow_apply_of_eq_coe hu k))
  rw [div_eq_mul_inv, TauCeti.RiemannSurface.MeromorphicFunction.mul_apply_of_eq_coe hnum
    (TauCeti.RiemannSurface.MeromorphicFunction.inv_apply_of_eq_coe hden_v hden),
    ← div_eq_mul_inv, ← nonAutoStep_eq]

/-- Theorem 1.2 (`HalburdKLM.tex:115-120`): for a rational function `R` with a repelling fixed
point `γ` (`1 < ‖R'(γ)‖`) and any `α : ℂ`, the autonomous difference equation
`y(z + 1) = ratFuncEquiv R (y z)` has a unique global meromorphic solution on `ℂ` satisfying
`(y(z) - γ) * R'(γ) ^ (-z) → α` along `stripNegFilter σ` for every `σ > 0`. -/
theorem auto_lambdabig (R : RatFunc ℂ) (γ : ℂ) (hden : R.denom.eval γ ≠ 0)
    (hfix : R.eval (RingHom.id ℂ) γ = γ)
    (hlam : 1 < ‖deriv (ValueDistribution.evalRatFunc R) γ‖) (α : ℂ) :
    ∃! y : TauCeti.RiemannSurface.MeromorphicFunction ℂ,
      (∀ z : ℂ, y (z + 1) = TauCeti.RiemannSurface.MeromorphicFunction.ratFuncEquiv R (y z)) ∧
      ∀ σ > 0, Tendsto (fun z ↦ (y.finitePart z - γ) *
        (deriv (ValueDistribution.evalRatFunc R) γ) ^ (-z)) (stripNegFilter σ) (𝓝 α) := by
  set lam := deriv (ValueDistribution.evalRatFunc R) γ
  let a := ratShiftCoeffA R γ
  let b := ratShiftCoeffB R γ
  let p := (ratShiftPolyNum R γ).natDegree
  let q := (ratShiftPolyDen R γ).natDegree
  have hlam0 : lam ≠ 0 := norm_pos_iff.mp (by linarith)
  have hc₀ : (ratShiftPolyDen R γ).eval 0 ≠ 0 := ratShiftPolyDen_eval_zero R hden
  obtain ⟨M, hM, hcoeff0, hQ_eq, hstep_eq⟩ := ratShift_nonAuto_data R hden hfix
  have hcoeff : ∀ σ > 0, ∃ ρ > 0, ∀ z ∈ negStrip ρ σ,
      (∀ j ∈ Finset.Icc 2 p, a j z ≠ ∞ ∧ ‖(a j).finitePart z‖ ≤ M * (1 : ℝ) ^ ‖z‖) ∧
      (∀ k ∈ Finset.Icc 1 q, b k z ≠ ∞ ∧ ‖(b k).finitePart z‖ ≤ M * (1 : ℝ) ^ ‖z‖) :=
    fun _ _ ↦ ⟨1, zero_lt_one, fun z _ ↦ by
      simp only [Real.one_rpow, mul_one]; exact hcoeff0 z⟩
  obtain ⟨u, ⟨hu_den, hu_eq, hu_lim⟩, hu_uniq⟩ :=
    nonAuto_neg_existsUnique_of_bound lam hlam 1 zero_lt_one hlam M hM p q a b
      hcoeff α
  let y : TauCeti.RiemannSurface.MeromorphicFunction ℂ := u + algebraMap ℂ _ γ
  have hy_lim : ∀ σ > 0,
      Tendsto (fun z ↦ (y.finitePart z - γ) * lam ^ (-z)) (stripNegFilter σ) (𝓝 α) := by
    intro σ hσ
    obtain ⟨ρ₁, _, hρ₁⟩ := mem_stripNegFilter_ne_infty_of_tendsto hlam0 (γ := 0)
      (by simpa using hu_lim σ hσ)
    refine (hu_lim σ hσ).congr' ?_
    rw [Filter.EventuallyEq, eventually_stripNegFilter_iff]
    refine ⟨ρ₁, by linarith [hσ], fun z hz ↦ ?_⟩
    have hyz : y z = ((u.finitePart z + γ : ℂ) : OnePoint ℂ) :=
      TauCeti.RiemannSurface.MeromorphicFunction.add_apply_of_eq_coe
        (TauCeti.RiemannSurface.MeromorphicFunction.coe_finitePart (hρ₁ z hz).1).symm
        (congrFun (TauCeti.RiemannSurface.MeromorphicFunction.coe_algebraMap γ) z)
    rw [TauCeti.RiemannSurface.MeromorphicFunction.finitePart_of_eq_coe hyz, add_sub_cancel_right]
  have hy_eq_pt : ∀ z : ℂ,
      y (z + 1) = TauCeti.RiemannSurface.MeromorphicFunction.ratFuncEquiv R (y z) := by
    obtain ⟨ρ₁, _, hρ₁⟩ := mem_stripNegFilter_ne_infty_of_tendsto hlam0 (γ := 0)
      (by simpa using hu_lim 1 zero_lt_one)
    have hden_ev : ∀ᶠ z in stripNegFilter 1, R.denom.eval (γ + u.finitePart z) ≠ 0 := by
      have hu0 : Tendsto u.finitePart (stripNegFilter 1) (𝓝 0) := by
        have hprod := (hu_lim 1 zero_lt_one).mul (tendsto_cpow_zero_stripNegFilter hlam)
        rw [mul_zero] at hprod
        refine hprod.congr fun z ↦ ?_
        rw [mul_assoc, ← Complex.cpow_add _ _ hlam0, neg_add_cancel, Complex.cpow_zero, mul_one]
      have hcont : ContinuousAt (fun v : ℂ ↦ R.denom.eval (γ + v)) 0 :=
        R.denom.continuous.continuousAt.comp (continuousAt_const.add continuousAt_id)
      exact hu0.eventually (hcont.eventually_ne (by simpa using hden))
    obtain ⟨ρ₂, _, hρ₂⟩ := eventually_stripNegFilter_iff.mp hden_ev
    let R₀ := max (ρ₁ + 1) ρ₂
    let gFun : ℂ → OnePoint ℂ :=
      (⇑(TauCeti.RiemannSurface.MeromorphicFunction.ratFuncEquiv R)) ∘ ⇑y
    have hg_ne_inf : gFun ≠ fun _ ↦ ∞ := by
      obtain ⟨z₀, hz₀⟩ := nonempty_negStrip (ρ := R₀) (σ := 1) zero_lt_one
      intro h
      have hz₁ : z₀ ∈ negStrip ρ₁ 1 :=
        negStrip_mono (le_trans (by linarith) (le_max_left _ _)) le_rfl hz₀
      have hz₂ : z₀ ∈ negStrip ρ₂ 1 := negStrip_mono (le_max_right _ _) le_rfl hz₀
      have hyz : y z₀ = ((γ + u.finitePart z₀ : ℂ) : OnePoint ℂ) := by
        rw [add_comm γ]
        exact TauCeti.RiemannSurface.MeromorphicFunction.add_apply_of_eq_coe
          (TauCeti.RiemannSurface.MeromorphicFunction.coe_finitePart (hρ₁ z₀ hz₁).1).symm
          (congrFun (TauCeti.RiemannSurface.MeromorphicFunction.coe_algebraMap γ) z₀)
      have h1 := congrFun h z₀
      change TauCeti.RiemannSurface.MeromorphicFunction.ratFuncEquiv R (y z₀) = ∞ at h1
      rw [hyz, TauCeti.RiemannSurface.MeromorphicFunction.ratFuncEquiv_apply_coe R (hρ₂ z₀ hz₂)]
        at h1
      exact OnePoint.coe_ne_infty _ h1
    let g : TauCeti.RiemannSurface.MeromorphicFunction ℂ :=
      ⟨gFun, (TauCeti.RiemannSurface.MeromorphicFunction.ratFuncEquiv R).mdifferentiable.comp
        y.mdifferentiable, hg_ne_inf⟩
    have heq : TauCeti.RiemannSurface.MeromorphicFunction.shiftAlgEquiv 1 y = g := by
      refine meromorphicFunction_eq_of_eqOn_open (isOpen_negStrip R₀ 1)
        (nonempty_negStrip zero_lt_one) fun z hz ↦ ?_
      have hz₁ : z ∈ negStrip ρ₁ 1 :=
        negStrip_mono (le_trans (by linarith) (le_max_left _ _)) le_rfl hz
      have hz₁1 : z + 1 ∈ negStrip ρ₁ 1 := by
        rw [mem_negStrip_iff] at hz ⊢
        simp only [Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im, add_zero]
        exact ⟨by linarith [hz.1, le_max_left (ρ₁ + 1) ρ₂], hz.2⟩
      have hz₂ : z ∈ negStrip ρ₂ 1 := negStrip_mono (le_max_right _ _) le_rfl hz
      have hu_coe : u z = (u.finitePart z : OnePoint ℂ) :=
        (TauCeti.RiemannSurface.MeromorphicFunction.coe_finitePart (hρ₁ z hz₁).1).symm
      have hyz : y z = ((γ + u.finitePart z : ℂ) : OnePoint ℂ) := by
        rw [add_comm γ]
        exact TauCeti.RiemannSurface.MeromorphicFunction.add_apply_of_eq_coe hu_coe
          (congrFun (TauCeti.RiemannSurface.MeromorphicFunction.coe_algebraMap γ) z)
      have hyz1 : y (z + 1) = ((u.finitePart (z + 1) + γ : ℂ) : OnePoint ℂ) :=
        TauCeti.RiemannSurface.MeromorphicFunction.add_apply_of_eq_coe
          (TauCeti.RiemannSurface.MeromorphicFunction.coe_finitePart (hρ₁ (z + 1) hz₁1).1).symm
          (congrFun (TauCeti.RiemannSurface.MeromorphicFunction.coe_algebraMap γ) (z + 1))
      have hden_u :
          1 + ∑ k ∈ Finset.Icc 1 q, (b k).finitePart z * u.finitePart z ^ k ≠ 0 := by
        rw [hQ_eq]; exact div_ne_zero (hρ₂ z hz₂) hc₀
      have hpt := DFunLike.congr_fun hu_eq z
      rw [TauCeti.RiemannSurface.MeromorphicFunction.shiftAlgEquiv_apply_apply,
        ← TauCeti.RiemannSurface.MeromorphicFunction.coe_finitePart (hρ₁ (z + 1) hz₁1).1,
        nonAuto_merom_eval_coe hu_coe (fun j hj ↦ ((hcoeff0 z).1 j hj).1)
          (fun k hk ↦ ((hcoeff0 z).2 k hk).1) hden_u,
        hstep_eq z _ (hρ₂ z hz₂)] at hpt
      have hu_step := OnePoint.coe_injective hpt
      rw [TauCeti.RiemannSurface.MeromorphicFunction.shiftAlgEquiv_apply_apply, hyz1]
      change _ = TauCeti.RiemannSurface.MeromorphicFunction.ratFuncEquiv R (y z)
      rw [hyz, TauCeti.RiemannSurface.MeromorphicFunction.ratFuncEquiv_apply_coe R (hρ₂ z hz₂),
        hu_step, sub_add_cancel, ValueDistribution.evalRatFunc_def]
      simp [RatFunc.eval, Polynomial.eval₂_id]
    intro z
    have hz := DFunLike.congr_fun heq z
    rwa [TauCeti.RiemannSurface.MeromorphicFunction.shiftAlgEquiv_apply_apply] at hz
  refine ⟨y, ⟨hy_eq_pt, hy_lim⟩, fun y' ⟨hy'_eq, hy'_lim⟩ ↦ ?_⟩
  let u' : TauCeti.RiemannSurface.MeromorphicFunction ℂ := y' - algebraMap ℂ _ γ
  have hu'_lim : ∀ σ > 0,
      Tendsto (fun z ↦ u'.finitePart z * lam ^ (-z)) (stripNegFilter σ) (𝓝 α) := by
    intro σ hσ
    obtain ⟨ρ₁, hρ₁_pos, hρ₁⟩ := mem_stripNegFilter_ne_infty_of_tendsto hlam0 (hy'_lim σ hσ)
    refine (hy'_lim σ hσ).congr' ?_
    rw [Filter.EventuallyEq, eventually_stripNegFilter_iff]
    refine ⟨ρ₁, hρ₁_pos, fun z hz ↦ ?_⟩
    have huz : u' z = ((y'.finitePart z - γ : ℂ) : OnePoint ℂ) :=
      TauCeti.RiemannSurface.MeromorphicFunction.sub_apply_of_eq_coe
        (TauCeti.RiemannSurface.MeromorphicFunction.coe_finitePart (hρ₁ z hz).1).symm
        (congrFun (TauCeti.RiemannSurface.MeromorphicFunction.coe_algebraMap γ) z)
    rw [TauCeti.RiemannSurface.MeromorphicFunction.finitePart_of_eq_coe huz]
  obtain ⟨ρ₁, _, hρ₁⟩ := mem_stripNegFilter_ne_infty_of_tendsto hlam0 (hy'_lim 1 zero_lt_one)
  have hu'_zero : Tendsto (fun z ↦ y'.finitePart z - γ) (stripNegFilter 1) (𝓝 0) := by
    have hprod := (hy'_lim 1 zero_lt_one).mul (tendsto_cpow_zero_stripNegFilter hlam)
    rw [mul_zero] at hprod
    refine hprod.congr fun z ↦ ?_
    rw [mul_assoc, ← Complex.cpow_add _ _ hlam0, neg_add_cancel, Complex.cpow_zero, mul_one]
  have hden_ev' : ∀ᶠ z in stripNegFilter 1, R.denom.eval (y'.finitePart z) ≠ 0 := by
    have hcont : ContinuousAt (fun v : ℂ ↦ R.denom.eval (γ + v)) 0 :=
      R.denom.continuous.continuousAt.comp (continuousAt_const.add continuousAt_id)
    exact (hu'_zero.eventually (hcont.eventually_ne (by simpa using hden))).mono fun z hz ↦ by
      simpa [add_sub_cancel] using hz
  obtain ⟨ρ₂, _, hρ₂⟩ := eventually_stripNegFilter_iff.mp hden_ev'
  let R₀ := max (ρ₁ + 1) ρ₂
  have hu'_eq : TauCeti.RiemannSurface.MeromorphicFunction.shiftAlgEquiv 1 u' =
      (algebraMap ℂ (TauCeti.RiemannSurface.MeromorphicFunction ℂ) lam * u' +
        ∑ j ∈ Finset.Icc 2 p, a j * u' ^ j) /
      (1 + ∑ k ∈ Finset.Icc 1 q, b k * u' ^ k) := by
    refine meromorphicFunction_eq_of_eqOn_open (isOpen_negStrip R₀ 1)
      (nonempty_negStrip zero_lt_one) fun z hz ↦ ?_
    have hz₁ : z ∈ negStrip ρ₁ 1 :=
      negStrip_mono (le_trans (by linarith) (le_max_left _ _)) le_rfl hz
    have hz₁1 : z + 1 ∈ negStrip ρ₁ 1 := by
      rw [mem_negStrip_iff] at hz ⊢
      simp only [Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im, add_zero]
      exact ⟨by linarith [hz.1, le_max_left (ρ₁ + 1) ρ₂], hz.2⟩
    have hz₂ : z ∈ negStrip ρ₂ 1 := negStrip_mono (le_max_right _ _) le_rfl hz
    have huz : u' z = ((y'.finitePart z - γ : ℂ) : OnePoint ℂ) :=
      TauCeti.RiemannSurface.MeromorphicFunction.sub_apply_of_eq_coe
        (TauCeti.RiemannSurface.MeromorphicFunction.coe_finitePart (hρ₁ z hz₁).1).symm
        (congrFun (TauCeti.RiemannSurface.MeromorphicFunction.coe_algebraMap γ) z)
    have huz1 : u' (z + 1) = ((y'.finitePart (z + 1) - γ : ℂ) : OnePoint ℂ) :=
      TauCeti.RiemannSurface.MeromorphicFunction.sub_apply_of_eq_coe
        (TauCeti.RiemannSurface.MeromorphicFunction.coe_finitePart (hρ₁ (z + 1) hz₁1).1).symm
        (congrFun (TauCeti.RiemannSurface.MeromorphicFunction.coe_algebraMap γ) (z + 1))
    have hy'1 : y'.finitePart (z + 1) = ValueDistribution.evalRatFunc R (y'.finitePart z) := by
      have h1 := hy'_eq z
      rw [← TauCeti.RiemannSurface.MeromorphicFunction.coe_finitePart (hρ₁ z hz₁).1,
        ← TauCeti.RiemannSurface.MeromorphicFunction.coe_finitePart (hρ₁ (z + 1) hz₁1).1,
        TauCeti.RiemannSurface.MeromorphicFunction.ratFuncEquiv_apply_coe R (hρ₂ z hz₂)] at h1
      rw [OnePoint.coe_injective h1, ValueDistribution.evalRatFunc_def]
      simp [RatFunc.eval, Polynomial.eval₂_id]
    have hden_u' : 1 + ∑ k ∈ Finset.Icc 1 q,
        (b k).finitePart z * (y'.finitePart z - γ) ^ k ≠ 0 := by
      rw [hQ_eq, add_sub_cancel]; exact div_ne_zero (hρ₂ z hz₂) hc₀
    rw [TauCeti.RiemannSurface.MeromorphicFunction.shiftAlgEquiv_apply_apply, huz1,
      nonAuto_merom_eval_coe huz (fun j hj ↦ ((hcoeff0 z).1 j hj).1)
        (fun k hk ↦ ((hcoeff0 z).2 k hk).1) hden_u',
      hstep_eq z _ (by simpa [add_sub_cancel] using hρ₂ z hz₂), add_sub_cancel, hy'1]
  have hu'_eq_u : u' = u :=
    nonAuto_neg_eq_of_tendsto_strip lam hlam 1 zero_lt_one hlam M hM p q a b
      hcoeff α 1 zero_lt_one hu'_eq hu_eq (hu'_lim 1 zero_lt_one) (hu_lim 1 zero_lt_one)
  have : y' - algebraMap ℂ _ γ = u := hu'_eq_u
  linear_combination this

/-- Theorem 1.3 (`HalburdKLM.tex:124-133`): for a rational function `R` with an attracting fixed
point `γ` (`0 < ‖R'(γ)‖ < 1`), any `α : ℂ`, and any `σ > 0`, there exists `ρ > 0` such that
`y(z + 1) = ValueDistribution.evalRatFunc R (y z)` has a unique analytic solution on
`posStrip ρ σ` (`D̂(ρ, σ)`) satisfying `(y(z) - γ) * R'(γ) ^ (-z) → α` along
`stripPosFilter σ`. -/
theorem auto_lambdasmall (R : RatFunc ℂ) (γ : ℂ) (hden : R.denom.eval γ ≠ 0)
    (hfix : R.eval (RingHom.id ℂ) γ = γ)
    (hlam0 : deriv (ValueDistribution.evalRatFunc R) γ ≠ 0)
    (hlam1 : ‖deriv (ValueDistribution.evalRatFunc R) γ‖ < 1)
    (α : ℂ) (σ : ℝ) (hσ : 0 < σ) :
    ∃ ρ > 0, ∃ y : ℂ → ℂ,
      AnalyticOnNhd ℂ y (posStrip ρ σ) ∧
      (∀ z ∈ posStrip ρ σ,
        R.denom.eval (y z) ≠ 0 ∧ y (z + 1) = ValueDistribution.evalRatFunc R (y z)) ∧
      Tendsto (fun z ↦ (y z - γ) * (deriv (ValueDistribution.evalRatFunc R) γ) ^ (-z))
        (stripPosFilter σ) (𝓝 α) ∧
      (∀ (ρ' : ℝ) (y' : ℂ → ℂ), ρ ≤ ρ' →
        AnalyticOnNhd ℂ y' (posStrip ρ' σ) →
        (∀ z ∈ posStrip ρ' σ,
          R.denom.eval (y' z) ≠ 0 ∧ y' (z + 1) = ValueDistribution.evalRatFunc R (y' z)) →
        Tendsto (fun z ↦ (y' z - γ) * (deriv (ValueDistribution.evalRatFunc R) γ) ^ (-z))
          (stripPosFilter σ) (𝓝 α) →
        Set.EqOn y' y (posStrip ρ' σ)) := by
  obtain ⟨M, hM, hcoeff0, hQ_eq, hstep_eq⟩ := ratShift_nonAuto_data R hden hfix
  obtain ⟨ρ, _, hρ_pos, u, hu_an, hu_den, hu_eq, hu_lim, hu_uniq⟩ :=
    nonAuto_pos_existsUnique_of_bound (deriv (ValueDistribution.evalRatFunc R) γ)
      hlam0 hlam1 1 zero_lt_one le_rfl M hM
      (ratShiftPolyNum R γ).natDegree (ratShiftPolyDen R γ).natDegree
      (ratShiftCoeffA R γ) (ratShiftCoeffB R γ) σ hσ 1
      (fun z _ ↦ by simp only [Real.one_rpow, mul_one]; exact hcoeff0 z) α
  let y : ℂ → ℂ := fun z ↦ γ + u z
  refine ⟨ρ, hρ_pos, y, analyticOnNhd_const.add hu_an, fun z hz ↦ ?_,
    by simpa [y] using hu_lim, fun ρ' y' hρ' hy'_an hy'_eq hy'_lim ↦ ?_⟩
  · have hden_z : R.denom.eval (γ + u z) ≠ 0 := by
      intro h0
      apply hu_den z hz
      rw [hQ_eq, h0, zero_div]
    refine ⟨hden_z, ?_⟩
    dsimp [y]
    rw [hu_eq z hz, hstep_eq z (u z) hden_z, add_sub_cancel]
  · have hu'_eq := hu_uniq ρ' (fun z ↦ y' z - γ) hρ' (hy'_an.sub analyticOnNhd_const)
      (fun z hz ↦ by
        have h1 := hy'_eq z hz
        rw [hstep_eq z _ (by simpa [add_sub_cancel] using h1.1), add_sub_cancel, h1.2])
      hy'_lim
    intro z hz
    have h1 := hu'_eq hz
    dsimp [y]
    linear_combination h1

end AutonomousSpecializations

section NonVacuity

/-- Concrete non-vacuity witness for `auto_lambdabig` (`R(X) = 2 X + X ^ 2`, `γ = 0`, `λ = 2`)
and `auto_lambdasmall` (`R(X) = (1 / 2) X + X ^ 2`, `γ = 0`, `λ = 1 / 2`). -/
theorem nonAuto_autonomous_nonvacuity :
    (∃! y : TauCeti.RiemannSurface.MeromorphicFunction ℂ,
      (∀ z : ℂ, y (z + 1) = TauCeti.RiemannSurface.MeromorphicFunction.ratFuncEquiv
        (RatFunc.C 2 * RatFunc.X + RatFunc.X ^ 2) (y z)) ∧
      ∀ σ > 0, Tendsto (fun z ↦ (y.finitePart z - 0) * (2 : ℂ) ^ (-z))
        (stripNegFilter σ) (𝓝 1)) ∧
    (∃ ρ > 0, ∃ y : ℂ → ℂ,
      AnalyticOnNhd ℂ y (posStrip ρ 1) ∧
      (∀ z ∈ posStrip ρ 1, y (z + 1) = (1 / 2 : ℂ) * y z + y z ^ 2) ∧
      Tendsto (fun z ↦ (y z - 0) * ((1 / 2 : ℂ)) ^ (-z)) (stripPosFilter 1) (𝓝 1)) := by
  have hpoly : ∀ c : ℂ,
      let R : RatFunc ℂ := RatFunc.C c * RatFunc.X + RatFunc.X ^ 2
      R.denom.eval 0 ≠ 0 ∧ R.eval (RingHom.id ℂ) 0 = 0 ∧
      (∀ w : ℂ, ValueDistribution.evalRatFunc R w = c * w + w ^ 2) ∧
      deriv (ValueDistribution.evalRatFunc R) 0 = c := fun c ↦ by
    set R : RatFunc ℂ := RatFunc.C c * RatFunc.X + RatFunc.X ^ 2
    have hR : R =
        algebraMap ℂ[X] (RatFunc ℂ) (Polynomial.C c * Polynomial.X + Polynomial.X ^ 2) := by
      simp [R, map_add, map_mul, map_pow, RatFunc.algebraMap_C, RatFunc.algebraMap_X]
    have hnum : R.num = Polynomial.C c * Polynomial.X + Polynomial.X ^ 2 := by
      rw [hR, RatFunc.num_algebraMap]
    have hden : R.denom = 1 := by rw [hR, RatFunc.denom_algebraMap]
    have hev : ∀ w : ℂ, ValueDistribution.evalRatFunc R w = c * w + w ^ 2 := fun w ↦ by
      simp [ValueDistribution.evalRatFunc_def, hnum, hden]
    have hder : deriv (ValueDistribution.evalRatFunc R) 0 = c := by
      have hf : ValueDistribution.evalRatFunc R = fun w : ℂ ↦ c * w + w ^ 2 := funext hev
      rw [hf]
      have hd : HasDerivAt (fun w : ℂ ↦ c * w + w ^ 2) (c * 1 + 2 * 0 ^ (2 - 1)) 0 :=
        ((hasDerivAt_id (0 : ℂ)).const_mul c).add (hasDerivAt_pow 2 (0 : ℂ))
      simpa using hd.deriv
    exact ⟨by simp [hden], by simp [RatFunc.eval, hnum, hden], hev, hder⟩
  obtain ⟨hd1, hf1, _, hder1⟩ := hpoly 2
  obtain ⟨hd2, hf2, hev2, hder2⟩ := hpoly (1 / 2)
  refine ⟨?_, ?_⟩
  · have h := auto_lambdabig (RatFunc.C 2 * RatFunc.X + RatFunc.X ^ 2) 0 hd1 hf1
      (by rw [hder1]; norm_num) 1
    simpa [hder1] using h
  · obtain ⟨ρ, hρ, y, hy_an, hy_eq, hy_lim, _⟩ :=
      auto_lambdasmall (RatFunc.C (1 / 2) * RatFunc.X + RatFunc.X ^ 2) 0 hd2 hf2
        (by rw [hder2]; norm_num) (by rw [hder2]; norm_num) 1 1 zero_lt_one
    rw [hder2] at hy_lim
    exact ⟨ρ, hρ, y, hy_an, fun z hz ↦ (hy_eq z hz).2.trans (hev2 (y z)), hy_lim⟩

end NonVacuity

end Papers.arxiv_2502_03955
