module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Felipe Gonçalves, João Paulo Ferreira,
   "On a Sharp Fourier Extension Inequality on the Circle with Lacunary Spectrum",
   arXiv:2510.20934, https://arxiv.org/abs/2510.20934v1, DOI: https://doi.org/10.1112/mtk.70139.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_20934.BesselCert
public import Papers.arxiv_2510_20934.QuadratureTail

import PaperLib.Analysis.SpecialFunctions.BesselCardinal.PlancherelSeries
import PaperLib.Analysis.SpecialFunctions.BesselCardinal.ZeroBounds
import PaperLib.Analysis.SpecialFunctions.BesselMcMahon
import PaperLib.Analysis.SpecialFunctions.BesselSextic.PointwiseBounds
import PaperLib.Analysis.SpecialFunctions.HankelRemainder
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Quantitative McMahon Bounds and Grozev–Rahman Quadrature Tail Bounds

This module proves the explicit quantitative McMahon zero-offset bound for `j_{1, r}` (`r ≥ 10`),
the 102-node coarse Grozev–Rahman remainder bound (`max(k, m, n) ≤ 64`), and the 576-node mod-3
Hankel asymptotic remainder bounds (`max(k, m, n) ≤ 4`) under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2510_20934.abs_besselJNatZero_one_sub_mcmahon_le`.
- `Papers.arxiv_2510_20934.sexticNodeTerm`,
  `Papers.arxiv_2510_20934.besselSexticDiag_le_sum102_add_coarse`.
- `Papers.arxiv_2510_20934.besselSexticDiag_zero_ge_sum576_add`,
  `Papers.arxiv_2510_20934.tailHi576`,
  `Papers.arxiv_2510_20934.besselSexticDiag_le_sum576_add`.

## Source correspondence

Supports Lemma 7 and Lemma 8 of
`SFE.tex` (`arXiv:2510.20934v1`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2510_20934

open Filter Set
open scoped Nat Topology Real

/-! ### 1. Quantitative McMahon offset for `j_{1, r}` (`r ≥ 10`) -/

/-- Quantitative McMahon offset bound: for `10 ≤ r`,
`|besselJNatZero 1 r - (r + 1 / 4) * π| ≤ 2 / (5 * besselJNatZero 1 r)`. -/
theorem abs_besselJNatZero_one_sub_mcmahon_le {r : ℕ} (hr : 10 ≤ r) :
    |Real.besselJNatZero 1 r - ((r : ℝ) + 1 / 4) * π| ≤
      2 / (5 * Real.besselJNatZero 1 r) := by
  set j : ℝ := Real.besselJNatZero 1 r
  set θ : ℝ := j - ((r : ℝ) + 1 / 4) * π
  have hj_lo : (r : ℝ) * π ≤ j := Real.pi_mul_le_besselJNatZero_one r
  have hj_hi : j < ((r : ℝ) + 1) * π := besselJNatZero_one_lt_succ_mul_pi r
  have hj_gt30 : 30 < j := by
    have : (10 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    nlinarith [Real.pi_gt_three]
  have hj_pos : 0 < j := by linarith
  have hθ_range : -(π / 4) ≤ θ ∧ θ < 3 * π / 4 := ⟨by dsimp [θ]; linarith, by dsimp [θ]; linarith⟩
  have hw := Real.abs_besselJ_sub_hankelCosApprox_le (ν := 1) (N := 1)
    (by norm_num) (by norm_num) hj_pos (x := j)
  rw [Real.besselJ_one_besselJNatZero, zero_sub, abs_neg] at hw
  have hc2 : |Real.hankelCoeff 1 (2 * 1)| = 15 / 128 := by
    rw [show (2 * 1 : ℕ) = 1 + 1 from rfl, Real.hankelCoeff_succ, Real.hankelCoeff_one]; norm_num
  have hpow : j ^ (-((2 * 1 : ℕ) : ℝ)) = (j ^ 2)⁻¹ := by
    rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, mul_one, Real.rpow_neg hj_pos.le,
      ← Real.rpow_natCast]; norm_num
  rw [hc2, hpow] at hw
  have hscale : √(π * j / 2) * √(2 / (π * j)) = 1 := by
    rw [← Real.sqrt_mul (by positivity),
      show π * j / 2 * (2 / (π * j)) = 1 by field_simp [Real.pi_ne_zero, hj_pos.ne'], Real.sqrt_one]
  have hev : Real.hankelEvenPoly 1 1 j = 1 := by
    rw [Real.hankelEvenPoly_succ, Real.hankelEvenPoly_zero, Real.hankelCoeff_zero]; simp
  have hod : Real.hankelOddPoly 1 1 j = (3 / 8 : ℝ) * j⁻¹ := by
    rw [Real.hankelOddPoly_succ, Real.hankelOddPoly_zero, Real.hankelCoeff_one]; norm_num
  have hmul := mul_le_mul_of_nonneg_left hw (Real.sqrt_nonneg (π * j / 2))
  have hlhs : √(π * j / 2) * |Real.hankelCosApprox 1 1 j| =
      |Real.cos (Real.hankelPhase 1 j) -
        Real.sin (Real.hankelPhase 1 j) * ((3 / 8 : ℝ) * j⁻¹)| := by
    rw [← abs_of_nonneg (Real.sqrt_nonneg (π * j / 2)), ← abs_mul, Real.hankelCosApprox_def,
      hev, hod, mul_one, ← mul_assoc, hscale, one_mul]
  have hrhs : √(π * j / 2) * (√(2 / (π * j)) * (15 / 128 : ℝ) * (j ^ 2)⁻¹) =
      (15 / 128 : ℝ) / j ^ 2 := by
    rw [← mul_assoc, ← mul_assoc, hscale, one_mul]; ring
  rw [hlhs, hrhs] at hmul
  have hsin_le : |Real.sin (Real.hankelPhase 1 j) * ((3 / 8 : ℝ) * j⁻¹)| ≤ (3 / 8 : ℝ) / j := by
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 8),
      abs_of_pos (inv_pos.mpr hj_pos), div_eq_mul_inv, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_left (by norm_num) (Real.abs_sin_le_one _)) (inv_nonneg.mpr hj_pos.le)
  have hcos_le : |Real.cos (Real.hankelPhase 1 j)| ≤ (379 / 1000 : ℝ) / j := by
    have htri : |Real.cos (Real.hankelPhase 1 j)| ≤
        (3 / 8 : ℝ) / j + (15 / 128 : ℝ) / j ^ 2 := by
      calc |Real.cos (Real.hankelPhase 1 j)|
          = |(Real.cos (Real.hankelPhase 1 j) -
              Real.sin (Real.hankelPhase 1 j) * ((3 / 8 : ℝ) * j⁻¹)) +
              Real.sin (Real.hankelPhase 1 j) * ((3 / 8 : ℝ) * j⁻¹)| := by ring_nf
        _ ≤ _ := abs_add_le _ _
        _ ≤ (15 / 128 : ℝ) / j ^ 2 + (3 / 8 : ℝ) / j := add_le_add hmul hsin_le
        _ = (3 / 8 : ℝ) / j + (15 / 128 : ℝ) / j ^ 2 := add_comm _ _
    refine htri.trans ?_
    rw [div_add_div _ _ hj_pos.ne' (pow_ne_zero 2 hj_pos.ne'),
      div_le_div_iff₀ (mul_pos hj_pos (sq_pos_of_pos hj_pos)) hj_pos]
    nlinarith [sq_pos_of_pos hj_pos]
  have hcos_eq_sin : |Real.cos (Real.hankelPhase 1 j)| = |Real.sin θ| := by
    have hph : Real.hankelPhase 1 j = (θ - π / 2) + (r : ℝ) * π := by
      dsimp [θ]; rw [Real.hankelPhase_def]; ring
    rw [hph, Real.cos_add_nat_mul_pi, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      Real.cos_sub_pi_div_two]
  rw [hcos_eq_sin] at hcos_le
  have hsin_lt_half : |Real.sin θ| < 1 / 2 :=
    hcos_le.trans_lt ((div_lt_iff₀ hj_pos).mpr (by linarith))
  have hθ_lt_six : |θ| < π / 6 := by
    by_contra! hge
    have hsin_abs : |Real.sin θ| = Real.sin |θ| := by
      rcases le_total 0 θ with h | h
      · rw [abs_of_nonneg h, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi h
          (by linarith [hθ_range.2, Real.pi_pos]))]
      · rw [abs_of_nonpos h, ← abs_neg (Real.sin θ), ← Real.sin_neg]
        exact abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (neg_nonneg.mpr h)
          (by linarith [hθ_range.1, Real.pi_pos]))
    have hge_half : (1 / 2 : ℝ) ≤ Real.sin |θ| := by
      by_cases hhalf : |θ| ≤ π / 2
      · rw [← Real.sin_pi_div_six]
        exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) hhalf hge
      · push Not at hhalf
        have habs_lt : |θ| < 3 * π / 4 := abs_lt.mpr ⟨by linarith [Real.pi_pos], hθ_range.2⟩
        rw [← Real.sin_pi_sub |θ|, ← Real.sin_pi_div_six]
        refine Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) (by linarith) ?_
        linarith [Real.pi_pos]
    linarith [hsin_abs ▸ hge_half]
  have hsin_lower : (95 / 100 : ℝ) * |θ| ≤ |Real.sin θ| := by
    rcases eq_or_lt_of_le (abs_nonneg θ) with h0 | hpos
    · simp [← h0]
    · have hsin_abs : |Real.sin θ| = Real.sin |θ| := by
        rcases le_total 0 θ with h | h
        · rw [abs_of_nonneg h, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi h
            (by linarith [Real.pi_pos]))]
        · rw [abs_of_nonpos h, ← abs_neg (Real.sin θ), ← Real.sin_neg]
          exact abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (neg_nonneg.mpr h)
            (by linarith [Real.pi_pos]))
      rw [hsin_abs]
      have hcube := Real.sin_gt_sub_cube hpos
      have hθ2 : |θ| ^ 2 ≤ (3.15 / 6 : ℝ) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg θ) (hθ_lt_six.le.trans (by linarith [Real.pi_lt_d2])) 2
      have hθ3 : |θ| ^ 3 ≤ (3.15 / 6 : ℝ) ^ 2 * |θ| := by
        rw [show |θ| ^ 3 = |θ| ^ 2 * |θ| by ring]
        exact mul_le_mul_of_nonneg_right hθ2 hpos.le
      linarith
  have hcomb := (le_div_iff₀ hj_pos).mp (hsin_lower.trans hcos_le)
  rw [le_div_iff₀ (by positivity)]
  linarith

/-! ### 2. Quadrature tail infrastructure -/

/-- Quadrature summand at nonnegative zero index `r : ℕ`. -/
noncomputable def sexticNodeTerm (k m n r : ℕ) : ℝ :=
  Real.besselJ (k : ℝ) (Real.besselJNatZero 1 r / 3) ^ 2 *
    Real.besselJ (m : ℝ) (Real.besselJNatZero 1 r / 3) ^ 2 *
    Real.besselJ (n : ℝ) (Real.besselJNatZero 1 r / 3) ^ 2 /
    Real.besselJ 0 (Real.besselJNatZero 1 r) ^ 2

lemma sexticNodeTerm_def (k m n r : ℕ) :
    sexticNodeTerm k m n r =
      Real.besselJ (k : ℝ) (Real.besselJNatZero 1 r / 3) ^ 2 *
        Real.besselJ (m : ℝ) (Real.besselJNatZero 1 r / 3) ^ 2 *
        Real.besselJ (n : ℝ) (Real.besselJNatZero 1 r / 3) ^ 2 /
        Real.besselJ 0 (Real.besselJNatZero 1 r) ^ 2 := rfl

private lemma sexticNodeTerm_nonneg (k m n r : ℕ) : 0 ≤ sexticNodeTerm k m n r := by
  dsimp [sexticNodeTerm]; positivity

private lemma besselSexticDiag_sub_sum_range_eq_tsum (k m n R : ℕ) :
    Real.besselSexticDiag (k : ℤ) (m : ℤ) (n : ℤ) -
        (2 / 9 : ℝ) * ∑ r ∈ Finset.range R, sexticNodeTerm k m n r =
      (2 / 9 : ℝ) * ∑' s : ℕ, sexticNodeTerm k m n (s + R) := by
  rw [besselSexticDiag_natCast_eq_tsum]
  have hsum : Summable (sexticNodeTerm k m n) :=
    Real.summable_besselJ_sextic_besselJNatZero_one k m n
  have hsplit := (Summable.sum_add_tsum_nat_add R hsum).symm
  change (2 / 9 : ℝ) * ∑' r : ℕ, sexticNodeTerm k m n r -
      (2 / 9 : ℝ) * ∑ r ∈ Finset.range R, sexticNodeTerm k m n r =
    (2 / 9 : ℝ) * ∑' s : ℕ, sexticNodeTerm k m n (s + R)
  rw [hsplit]; ring

private lemma hasSum_tele_from (A : ℝ) (hA : 0 < A) :
    HasSum (fun s : ℕ ↦ 1 / ((s : ℝ) + A) - 1 / ((s : ℝ) + (A + 1))) (1 / A) := by
  refine (hasSum_iff_tendsto_nat_of_nonneg ?_ (1 / A)).mpr ?_
  · intro s
    exact sub_nonneg.mpr (one_div_le_one_div_of_le (by positivity) (by linarith))
  · have hsum_eq : ∀ N : ℕ,
        ∑ s ∈ Finset.range N, (1 / ((s : ℝ) + A) - 1 / ((s : ℝ) + (A + 1))) =
          1 / A - 1 / ((N : ℝ) + A) := by
      intro N
      induction N with
      | zero => simp
      | succ N ih => rw [Finset.sum_range_succ, ih]; push_cast; ring
    simp_rw [hsum_eq]
    have htend : Tendsto (fun N : ℕ ↦ 1 / ((N : ℝ) + A)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa using tendsto_const_nhds.sub htend

private lemma inv_besselJ_zero_sq_le_sharp {r : ℕ} (hr : 1 ≤ r) :
    1 / Real.besselJ 0 (Real.besselJNatZero 1 r) ^ 2 ≤
      (π / 2) * Real.besselJNatZero 1 r * (1 + 1 / (2 * Real.besselJNatZero 1 r ^ 2)) := by
  set j := Real.besselJNatZero 1 r
  have hj_pos : 0 < j := Real.besselJNatZero_pos 1 hr
  have hJ0_pos : 0 < Real.besselJ 0 j ^ 2 :=
    sq_pos_of_ne_zero (Real.besselJ_zero_besselJNatZero_one_ne_zero r)
  have h := Real.besselJ_zero_sq_ge_at_besselJ_one_zero hj_pos (Real.besselJ_one_besselJNatZero r)
  rw [div_le_iff₀ hJ0_pos]
  have hm := (div_le_iff₀ (by positivity)).mp h
  have hm2 := mul_le_mul_of_nonneg_left hm (show (0 : ℝ) ≤ π / 2 by positivity)
  have hid : (π / 2) * (2 / π) = (1 : ℝ) := by field_simp [Real.pi_ne_zero]
  linarith

private lemma inv_besselJ_zero_sq_ge_sharp {r : ℕ} (hr : 1 ≤ r) :
    (π / 2) * Real.besselJNatZero 1 r ≤ 1 / Real.besselJ 0 (Real.besselJNatZero 1 r) ^ 2 := by
  set j := Real.besselJNatZero 1 r
  have hj_pos : 0 < j := Real.besselJNatZero_pos 1 hr
  have hJ0_pos : 0 < Real.besselJ 0 j ^ 2 :=
    sq_pos_of_ne_zero (Real.besselJ_zero_besselJNatZero_one_ne_zero r)
  rw [le_div_iff₀ hJ0_pos]
  have hm :=
    (le_div_iff₀ (mul_pos Real.pi_pos hj_pos)).mp (Real.besselJ_zero_sq_le_two_div_pi_mul hj_pos)
  linarith

private lemma tsum_mod_three_eq {f : ℕ → ℝ} (hf : Summable f) :
    (∑' s : ℕ, f s) = ∑' idx : ℕ, (f (3 * idx) + f (3 * idx + 1) + f (3 * idx + 2)) := by
  let e : ℕ × Fin 3 ≃ ℕ :=
    { toFun := fun p ↦ 3 * p.1 + p.2.1
      invFun := fun s ↦ (s / 3, ⟨s % 3, Nat.mod_lt s (by omega)⟩)
      left_inv := fun ⟨idx, u, hu⟩ ↦ by ext <;> dsimp <;> omega
      right_inv := fun s ↦ by dsimp; omega }
  rw [← e.tsum_eq f]
  change (∑' p : ℕ × Fin 3, (f ∘ e) p) = _
  rw [Summable.tsum_prod' (hf.comp_injective e.injective) (fun _ ↦ (hasSum_fintype _).summable)]
  refine tsum_congr fun idx ↦ ?_
  rw [tsum_fintype, Fin.sum_univ_three]
  simp only [Function.comp_apply, e, Equiv.coe_fn_mk, Fin.val_zero, Fin.val_one, Fin.val_two,
    Nat.add_zero]

/-! ### 3. 102-node coarse tail bound -/

/-- **102-node coarse tail bound**: for `k, m, n ≤ 35`, the remainder after `r = 0..101` is at most
`30 / 10100`; for `k, m, n ≤ 64`, it is at most `49 / 10100`. -/
theorem besselSexticDiag_le_sum102_add_coarse {k m n : ℕ} (hk : k ≤ 64) (hm : m ≤ 64)
    (hn : n ≤ 64) :
    Real.besselSexticDiag (k : ℤ) (m : ℤ) (n : ℤ) ≤
      (2 / 9 : ℝ) * (∑ r ∈ Finset.range 102, sexticNodeTerm k m n r) +
        (if max k (max m n) ≤ 35 then (30 / 10100 : ℝ) else (49 / 10100 : ℝ)) := by
  rw [← sub_le_iff_le_add', besselSexticDiag_sub_sum_range_eq_tsum k m n 102, ← tsum_mul_left]
  set M : ℕ := max k (max m n)
  set C : ℝ := if M ≤ 35 then 30 / 100 else 49 / 100
  have hC_pos : 0 < C := by dsimp [C]; split_ifs <;> norm_num
  have hsum := ((summable_nat_add_iff 102).mpr
    (Real.summable_besselJ_sextic_besselJNatZero_one k m n)).mul_left (2 / 9 : ℝ)
  have htele := (hasSum_tele_from 101 (by norm_num)).mul_left C
  have hterm : ∀ s : ℕ, (2 / 9 : ℝ) * sexticNodeTerm k m n (s + 102) ≤
      C * (1 / ((s : ℝ) + 101) - 1 / ((s : ℝ) + (101 + 1))) := by
    intro s
    set r : ℕ := s + 102
    set j : ℝ := Real.besselJNatZero 1 r
    set t : ℝ := j / 3
    have hr1 : 1 ≤ r := by omega
    have hj_ge : (r : ℝ) * π ≤ j := Real.pi_mul_le_besselJNatZero_one r
    have hr_ge : (102 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (by omega : 102 ≤ r)
    have hj_gt : 320.4 < j := by nlinarith [Real.pi_gt_d4]
    have hj_pos : 0 < j := by linarith
    have ht_gt : 106.8 < t := by dsimp [t]; linarith
    have ht_pos : 0 < t := by linarith
    set c : ℝ := if M ≤ 35 then 94 / 100 else 80 / 100
    have hc_pos : 0 < c := by dsimp [c]; split_ifs <;> norm_num
    have hbessel (p : ℕ) (hp : p ≤ M) : Real.besselJ (p : ℝ) t ^ 2 ≤ 6 / (c * π * j) := by
      have hpM : (p : ℝ) ≤ (M : ℝ) := by exact_mod_cast hp
      have hM64 : (M : ℝ) ≤ 64 := by exact_mod_cast max_le hk (max_le hm hn)
      have hpt : (p : ℝ) < t := by linarith
      have hsub : (c * t) ^ 2 ≤ t ^ 2 - (p : ℝ) ^ 2 := by
        dsimp [c]; split_ifs with h35
        · have : (M : ℝ) ≤ 35 := by exact_mod_cast h35
          have : (p : ℝ) ^ 2 ≤ 35 ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) p]
          nlinarith
        · have : (p : ℝ) ^ 2 ≤ 64 ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) p]
          nlinarith
      have hrt : c * t ≤ √(t ^ 2 - (p : ℝ) ^ 2) := by
        rw [← Real.sqrt_sq (by positivity : 0 ≤ c * t)]
        exact Real.sqrt_le_sqrt hsub
      exact (Real.besselJ_natCast_sq_le_two_div_pi_mul_sqrt_sub_all p ht_pos hpt).trans
        ((div_le_div_of_nonneg_left zero_le_two (by positivity)
          (mul_le_mul_of_nonneg_left hrt Real.pi_pos.le)).trans_eq
          (by dsimp [t]; field_simp [Real.pi_ne_zero, hj_pos.ne']; ring))
    have hprod3 : Real.besselJ (k : ℝ) t ^ 2 * Real.besselJ (m : ℝ) t ^ 2 *
        Real.besselJ (n : ℝ) t ^ 2 ≤ (6 / (c * π * j)) ^ 3 := by
      have h1 := hbessel k (le_max_left _ _)
      have h2 := hbessel m ((le_max_left _ _).trans (le_max_right _ _))
      have h3 := hbessel n ((le_max_right _ _).trans (le_max_right _ _))
      exact (mul_le_mul (mul_le_mul h1 h2 (sq_nonneg _) (by positivity)) h3
        (sq_nonneg _) (by positivity)).trans_eq (by ring)
    have hinv : 1 / Real.besselJ 0 j ^ 2 ≤ (π / 2) * j * (10001 / 10000) := by
      refine (inv_besselJ_zero_sq_le_sharp hr1).trans ?_
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have : 1 / (2 * j ^ 2) ≤ (1 / 10000 : ℝ) :=
        one_div_le_one_div_of_le (by norm_num) (by nlinarith)
      linarith
    have h1 : (2 / 9 : ℝ) * sexticNodeTerm k m n r ≤
        (24 * (10001 / 10000)) / (c ^ 3 * π ^ 2 * j ^ 2) := by
      rw [sexticNodeTerm_def, show Real.besselJNatZero 1 r / 3 = t from rfl,
        show Real.besselJNatZero 1 r = j from rfl,
        div_eq_mul_one_div (Real.besselJ (k : ℝ) t ^ 2 * _ * _)]
      have hm := mul_le_mul_of_nonneg_left
        (mul_le_mul hprod3 hinv (div_nonneg zero_le_one (sq_nonneg _)) (by positivity))
        (by norm_num : (0 : ℝ) ≤ 2 / 9)
      refine hm.trans_eq ?_
      rw [div_pow, mul_pow, mul_pow]
      field_simp [Real.pi_ne_zero, hc_pos.ne', hj_pos.ne']; ring
    have hj_sq : (r : ℝ) ^ 2 * π ^ 2 ≤ j ^ 2 := by
      simpa [mul_pow] using pow_le_pow_left₀ (by positivity) hj_ge 2
    have h2 : (24 * (10001 / 10000)) / (c ^ 3 * π ^ 2 * j ^ 2) ≤ C / (r : ℝ) ^ 2 := by
      have hpi4 : (3.1415 : ℝ) ^ 4 < π ^ 4 :=
        pow_lt_pow_left₀ Real.pi_gt_d4 (by norm_num) (by norm_num)
      have hcoef : 24 * (10001 / 10000) ≤ C * c ^ 3 * π ^ 4 := by
        dsimp [C, c]; split_ifs <;> nlinarith
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have : C * (c ^ 3 * π ^ 2 * ((r : ℝ) ^ 2 * π ^ 2)) ≤ C * (c ^ 3 * π ^ 2 * j ^ 2) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hj_sq (by positivity)) hC_pos.le
      nlinarith [sq_pos_of_pos (by linarith : (0 : ℝ) < r)]
    have h3 : 1 / (r : ℝ) ^ 2 ≤ 1 / ((s : ℝ) + 101) - 1 / ((s : ℝ) + (101 + 1)) := by
      have hr_cast : (r : ℝ) = (s : ℝ) + 102 := by dsimp [r]; push_cast; ring
      rw [hr_cast, show 1 / ((s : ℝ) + 101) - 1 / ((s : ℝ) + (101 + 1)) =
          1 / (((s : ℝ) + 101) * ((s : ℝ) + 102)) by field_simp; ring]
      exact one_div_le_one_div_of_le (by positivity) (by nlinarith [Nat.cast_nonneg (α := ℝ) s])
    calc (2 / 9 : ℝ) * sexticNodeTerm k m n r ≤ C / (r : ℝ) ^ 2 := h1.trans h2
      _ = C * (1 / (r : ℝ) ^ 2) := by ring
      _ ≤ C * (1 / ((s : ℝ) + 101) - 1 / ((s : ℝ) + (101 + 1))) :=
          mul_le_mul_of_nonneg_left h3 hC_pos.le
  have hle := hsum.tsum_le_tsum hterm htele.summable
  rw [htele.tsum_eq] at hle
  refine hle.trans_eq ?_
  dsimp [C, M]; split_ifs <;> norm_num

/-! ### 4. 576-node mod-3 Hankel asymptotic tail bounds (`k, m, n ≤ 4`) -/

/-- Leading mod-3 squared cosine value `cos((2 s - 1) π / 6 - p π / 2)^2`. -/
noncomputable def mod3CosSq (p s : ℕ) : ℝ :=
  match p % 2, s % 3 with
  | 0, 0 => 3 / 4
  | 0, 1 => 3 / 4
  | 0, _ => 0
  | _, 0 => 1 / 4
  | _, 1 => 1 / 4
  | _, _ => 1

/-- Error numerator `B_p` for `|(π t / 2) J_p(t)^2 - mod3CosSq p s| ≤ B_p / 600` (`q ≥ 192`). -/
noncomputable def mod3ErrB (p : ℕ) : ℝ :=
  match p with
  | 0 => 1 / 2
  | 1 => 1
  | 2 => 5
  | 3 => 10
  | _ => 17

private lemma abs_cos_sub_nat_mul_pi' (θ : ℝ) (m : ℕ) :
    |Real.cos (θ - (m : ℝ) * π)| = |Real.cos θ| := by
  have h : θ = (θ - (m : ℝ) * π) + (m : ℝ) * π := by ring
  nth_rw 2 [h]
  rw [Real.cos_add_nat_mul_pi, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]

private lemma cos_sq_mod3_phase (p q s : ℕ) (hs : s < 3) :
    Real.cos ((q : ℝ) * π + (4 * (s : ℝ) + 1) * π / 12 - (p : ℝ) * π / 2 - π / 4) ^ 2 =
      mod3CosSq p s := by
  have harg : (q : ℝ) * π + (4 * (s : ℝ) + 1) * π / 12 - (p : ℝ) * π / 2 - π / 4 =
      ((2 * (s : ℝ) - 1) * π / 6 - (p : ℝ) * π / 2) + (q : ℝ) * π := by ring
  rw [harg, Real.cos_add_nat_mul_pi, mul_pow, ← pow_mul, mul_comm q 2, pow_mul, neg_one_sq,
    one_pow, one_mul]
  rcases Nat.even_or_odd p with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have hp_mod : (m + m) % 2 = 0 := by omega
    have hsub : (2 * (s : ℝ) - 1) * π / 6 - ((m + m : ℕ) : ℝ) * π / 2 =
        (2 * (s : ℝ) - 1) * π / 6 - (m : ℝ) * π := by push_cast; ring
    rw [hsub, ← sq_abs, abs_cos_sub_nat_mul_pi', sq_abs]
    interval_cases s
    · simp only [mod3CosSq, hp_mod]
      rw [show (2 * ((0 : ℕ) : ℝ) - 1) * π / 6 = -(π / 6) by push_cast; ring, Real.cos_neg,
        Real.cos_pi_div_six, div_pow, Real.sq_sqrt (by norm_num)]; norm_num
    · simp only [mod3CosSq, hp_mod]
      rw [show (2 * ((1 : ℕ) : ℝ) - 1) * π / 6 = π / 6 by push_cast; ring, Real.cos_pi_div_six,
        div_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    · simp only [mod3CosSq, hp_mod]
      rw [show (2 * ((2 : ℕ) : ℝ) - 1) * π / 6 = π / 2 by push_cast; ring, Real.cos_pi_div_two]
      norm_num
  · have hp_mod : (2 * m + 1) % 2 = 1 := by omega
    have hsub : (2 * (s : ℝ) - 1) * π / 6 - ((2 * m + 1 : ℕ) : ℝ) * π / 2 =
        ((2 * (s : ℝ) - 1) * π / 6 - π / 2) - (m : ℝ) * π := by push_cast; ring
    rw [hsub, ← sq_abs, abs_cos_sub_nat_mul_pi', sq_abs, Real.cos_sub_pi_div_two]
    interval_cases s
    · simp only [mod3CosSq, hp_mod]
      rw [show (2 * ((0 : ℕ) : ℝ) - 1) * π / 6 = -(π / 6) by push_cast; ring, Real.sin_neg,
        Real.sin_pi_div_six]; norm_num
    · simp only [mod3CosSq, hp_mod]
      rw [show (2 * ((1 : ℕ) : ℝ) - 1) * π / 6 = π / 6 by push_cast; ring, Real.sin_pi_div_six]
      norm_num
    · simp only [mod3CosSq, hp_mod]
      rw [show (2 * ((2 : ℕ) : ℝ) - 1) * π / 6 = π / 2 by push_cast; ring, Real.sin_pi_div_two]
      norm_num

private noncomputable def mod3LinErr (p : ℕ) : ℝ :=
  match p with
  | 0 => 1 / 2500
  | 1 => 1 / 1400
  | 2 => 1 / 300
  | 3 => 1 / 130
  | _ => 1 / 74

private lemma abs_scaled_besselJ_sq_sub_mod3CosSq_le {p q s : ℕ} (hp : p ≤ 4) (hq : 192 ≤ q)
    (hs : s < 3) :
    let t : ℝ := Real.besselJNatZero 1 (3 * q + s) / 3
    |(π * t / 2) * Real.besselJ (p : ℝ) t ^ 2 - mod3CosSq p s| ≤ mod3ErrB p / 600 := by
  intro t
  set r : ℕ := 3 * q + s
  set j : ℝ := Real.besselJNatZero 1 r
  have hr10 : 10 ≤ r := by omega
  have hj_ge : (r : ℝ) * π ≤ j := Real.pi_mul_le_besselJNatZero_one r
  have hr_ge : (576 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (by omega : 576 ≤ r)
  have hj_gt : 1809 < j := by nlinarith [Real.pi_gt_d4]
  have ht_gt : 603 < t := by dsimp [t, j]; linarith
  have ht_pos : 0 < t := by linarith
  have hw := Real.abs_besselJ_sub_hankelCosApprox_le (ν := (p : ℝ)) (N := 2)
    (by linarith [Nat.cast_nonneg (α := ℝ) p])
    (by
      have : (p : ℝ) ≤ 4 := by exact_mod_cast hp
      push_cast; linarith [show (2 : ℝ) * 2 = 4 by norm_num]) ht_pos
  have hscale : √(π * t / 2) * √(2 / (π * t)) = 1 := by
    rw [← Real.sqrt_mul (by positivity),
      show π * t / 2 * (2 / (π * t)) = 1 by field_simp [Real.pi_ne_zero, ht_pos.ne'], Real.sqrt_one]
  have hmul := mul_le_mul_of_nonneg_left hw (Real.sqrt_nonneg (π * t / 2))
  have hpow4 : t ^ (-((2 * 2 : ℕ) : ℝ)) = (t ^ 4)⁻¹ := by
    rw [Real.rpow_neg ht_pos.le, ← Real.rpow_natCast]
  rw [hpow4] at hmul
  have hlhs : √(π * t / 2) * |Real.besselJ (p : ℝ) t - Real.hankelCosApprox (p : ℝ) 2 t| =
      |√(π * t / 2) * Real.besselJ (p : ℝ) t -
        (Real.cos (Real.hankelPhase (p : ℝ) t) * Real.hankelEvenPoly (p : ℝ) 2 t -
         Real.sin (Real.hankelPhase (p : ℝ) t) * Real.hankelOddPoly (p : ℝ) 2 t)| := by
    nth_rw 1 [← abs_of_nonneg (Real.sqrt_nonneg (π * t / 2))]
    rw [← abs_mul, mul_sub, Real.hankelCosApprox_def, ← mul_assoc, hscale, one_mul]
  have hrhs : √(π * t / 2) * (√(2 / (π * t)) * |Real.hankelCoeff (p : ℝ) (2 * 2)| * (t ^ 4)⁻¹) =
      |Real.hankelCoeff (p : ℝ) 4| / t ^ 4 := by
    rw [← mul_assoc, ← mul_assoc, hscale, one_mul, div_eq_mul_inv]
  rw [hlhs, hrhs] at hmul
  have hev : Real.hankelEvenPoly (p : ℝ) 2 t = 1 - Real.hankelCoeff (p : ℝ) 2 / t ^ 2 := by
    rw [Real.hankelEvenPoly_succ, Real.hankelEvenPoly_succ, Real.hankelEvenPoly_zero,
      Real.hankelCoeff_zero]; simp [div_eq_mul_inv]; ring
  have hod : Real.hankelOddPoly (p : ℝ) 2 t =
      Real.hankelCoeff (p : ℝ) 1 / t - Real.hankelCoeff (p : ℝ) 3 / t ^ 3 := by
    rw [Real.hankelOddPoly_succ, Real.hankelOddPoly_succ, Real.hankelOddPoly_zero]
    simp [div_eq_mul_inv]; ring
  have hpoly_err :
      |(Real.cos (Real.hankelPhase (p : ℝ) t) * Real.hankelEvenPoly (p : ℝ) 2 t -
        Real.sin (Real.hankelPhase (p : ℝ) t) * Real.hankelOddPoly (p : ℝ) 2 t) -
        Real.cos (Real.hankelPhase (p : ℝ) t)| ≤
      |Real.hankelCoeff (p : ℝ) 1| / t + |Real.hankelCoeff (p : ℝ) 2| / t ^ 2 +
        |Real.hankelCoeff (p : ℝ) 3| / t ^ 3 := by
    rw [hev, hod, show (Real.cos (Real.hankelPhase (p : ℝ) t) *
        (1 - Real.hankelCoeff (p : ℝ) 2 / t ^ 2) -
        Real.sin (Real.hankelPhase (p : ℝ) t) *
          (Real.hankelCoeff (p : ℝ) 1 / t - Real.hankelCoeff (p : ℝ) 3 / t ^ 3)) -
        Real.cos (Real.hankelPhase (p : ℝ) t) =
      -(Real.sin (Real.hankelPhase (p : ℝ) t) * (Real.hankelCoeff (p : ℝ) 1 / t)) -
        Real.cos (Real.hankelPhase (p : ℝ) t) * (Real.hankelCoeff (p : ℝ) 2 / t ^ 2) +
        Real.sin (Real.hankelPhase (p : ℝ) t) * (Real.hankelCoeff (p : ℝ) 3 / t ^ 3) by ring]
    have hs1 : |-(Real.sin (Real.hankelPhase (p : ℝ) t) * (Real.hankelCoeff (p : ℝ) 1 / t))| ≤
        |Real.hankelCoeff (p : ℝ) 1| / t := by
      rw [abs_neg, abs_mul, abs_div, abs_of_pos ht_pos]
      exact mul_le_of_le_one_left (by positivity) (Real.abs_sin_le_one _)
    have hc2 : |Real.cos (Real.hankelPhase (p : ℝ) t) * (Real.hankelCoeff (p : ℝ) 2 / t ^ 2)| ≤
        |Real.hankelCoeff (p : ℝ) 2| / t ^ 2 := by
      rw [abs_mul, abs_div, abs_of_pos (sq_pos_of_pos ht_pos)]
      exact mul_le_of_le_one_left (by positivity) (Real.abs_cos_le_one _)
    have hs3 : |Real.sin (Real.hankelPhase (p : ℝ) t) * (Real.hankelCoeff (p : ℝ) 3 / t ^ 3)| ≤
        |Real.hankelCoeff (p : ℝ) 3| / t ^ 3 := by
      rw [abs_mul, abs_div, abs_of_pos (pow_pos ht_pos 3)]
      exact mul_le_of_le_one_left (by positivity) (Real.abs_sin_le_one _)
    have h12 := (abs_sub _ _).trans (add_le_add hs1 hc2)
    have h123 := (abs_add_le _ _).trans (add_le_add h12 hs3)
    exact h123
  set α : ℝ := (q : ℝ) * π + (4 * (s : ℝ) + 1) * π / 12 - (p : ℝ) * π / 2 - π / 4
  have hcos_mc : |Real.cos (Real.hankelPhase (p : ℝ) t) - Real.cos α| ≤ 2 / (45 * 600) := by
    refine (Real.abs_cos_sub_cos_le _ _).trans ?_
    have hph : Real.hankelPhase (p : ℝ) t - α = (j - ((r : ℝ) + 1 / 4) * π) / 3 := by
      dsimp [α, t, r]; rw [Real.hankelPhase_def]; push_cast; ring
    rw [hph, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
    have h1 := abs_besselJNatZero_one_sub_mcmahon_le hr10
    have h2 : 2 / (5 * j) ≤ 2 / (5 * 1800) :=
      div_le_div_of_nonneg_left zero_le_two (by norm_num) (by linarith)
    linarith
  set A : ℝ := √(π * t / 2) * Real.besselJ (p : ℝ) t
  set B0 : ℝ := Real.cos α
  have hAB_raw : |A - B0| ≤
      |Real.hankelCoeff (p : ℝ) 1| / 600 + |Real.hankelCoeff (p : ℝ) 2| / 600 ^ 2 +
        |Real.hankelCoeff (p : ℝ) 3| / 600 ^ 3 + |Real.hankelCoeff (p : ℝ) 4| / 600 ^ 4 +
        2 / (45 * 600) := by
    set M1 := Real.cos (Real.hankelPhase (p : ℝ) t) * Real.hankelEvenPoly (p : ℝ) 2 t -
      Real.sin (Real.hankelPhase (p : ℝ) t) * Real.hankelOddPoly (p : ℝ) 2 t
    set M2 := Real.cos (Real.hankelPhase (p : ℝ) t)
    have htri : |A - B0| ≤ |A - M1| + |M1 - M2| + |M2 - B0| := by
      calc |A - B0| = |(A - M1 + (M1 - M2)) + (M2 - B0)| := by ring_nf
        _ ≤ |A - M1 + (M1 - M2)| + |M2 - B0| := abs_add_le _ _
        _ ≤ (|A - M1| + |M1 - M2|) + |M2 - B0| := by gcongr; exact abs_add_le _ _
    have hd1 : |Real.hankelCoeff (p : ℝ) 1| / t ≤ |Real.hankelCoeff (p : ℝ) 1| / 600 :=
      div_le_div_of_nonneg_left (abs_nonneg _) (by norm_num) (by linarith)
    have hd2 : |Real.hankelCoeff (p : ℝ) 2| / t ^ 2 ≤ |Real.hankelCoeff (p : ℝ) 2| / 600 ^ 2 :=
      div_le_div_of_nonneg_left (abs_nonneg _) (by norm_num)
        (pow_le_pow_left₀ (by norm_num) (by linarith) 2)
    have hd3 : |Real.hankelCoeff (p : ℝ) 3| / t ^ 3 ≤ |Real.hankelCoeff (p : ℝ) 3| / 600 ^ 3 :=
      div_le_div_of_nonneg_left (abs_nonneg _) (by norm_num)
        (pow_le_pow_left₀ (by norm_num) (by linarith) 3)
    have hd4 : |Real.hankelCoeff (p : ℝ) 4| / t ^ 4 ≤ |Real.hankelCoeff (p : ℝ) 4| / 600 ^ 4 :=
      div_le_div_of_nonneg_left (abs_nonneg _) (by norm_num)
        (pow_le_pow_left₀ (by norm_num) (by linarith) 4)
    linarith [htri, hmul, hpoly_err, hcos_mc]
  have hAB : |A - B0| ≤ mod3LinErr p := by
    refine hAB_raw.trans ?_
    interval_cases p <;>
      simp only [Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, Real.hankelCoeff_succ,
        Real.hankelCoeff_zero, mod3LinErr] <;> norm_num
  have hA2 : A ^ 2 = (π * t / 2) * Real.besselJ (p : ℝ) t ^ 2 := by
    dsimp [A]; rw [mul_pow, Real.sq_sqrt (by positivity)]
  have hB2 : B0 ^ 2 = mod3CosSq p s := cos_sq_mod3_phase p q s hs
  rw [← hA2, ← hB2, show A ^ 2 - B0 ^ 2 = (A - B0) * (A + B0) by ring, abs_mul]
  have hB_abs : |B0| ≤ 1 := Real.abs_cos_le_one α
  have hsum_abs : |A + B0| ≤ 2 + mod3LinErr p := by
    calc |A + B0| = |(A - B0) + 2 * B0| := by ring_nf
      _ ≤ |A - B0| + |2 * B0| := abs_add_le _ _
      _ = |A - B0| + 2 * |B0| := by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      _ ≤ mod3LinErr p + 2 * 1 := add_le_add hAB (mul_le_mul_of_nonneg_left hB_abs zero_le_two)
      _ = 2 + mod3LinErr p := by ring
  have hprod_le : |A - B0| * |A + B0| ≤ mod3LinErr p * (2 + mod3LinErr p) :=
    mul_le_mul hAB hsum_abs (abs_nonneg _) (le_trans (abs_nonneg _) hAB)
  refine hprod_le.trans ?_
  interval_cases p <;> simp only [mod3LinErr, mod3ErrB] <;> norm_num

/-- **576-node mod-3 lower tail bound for `(0, 0, 0)`**. -/
theorem besselSexticDiag_zero_ge_sum576_add :
    (2 / 9 : ℝ) * (∑ r ∈ Finset.range 576, sexticNodeTerm 0 0 0 r) + (118 / 1000000 : ℝ) ≤
      Real.besselSexticDiag 0 0 0 := by
  rw [← le_sub_iff_add_le']
  have htsum := besselSexticDiag_sub_sum_range_eq_tsum 0 0 0 576
  simp only [Nat.cast_zero] at htsum
  rw [htsum, ← tsum_mul_left]
  let f : ℕ → ℝ := fun s ↦ (2 / 9 : ℝ) * sexticNodeTerm 0 0 0 (s + 576)
  have hf_sum : Summable f := ((summable_nat_add_iff 576).mpr
    (Real.summable_besselJ_sextic_besselJNatZero_one 0 0 0)).mul_left (2 / 9 : ℝ)
  rw [tsum_mod_three_eq hf_sum]
  set u0 : ℝ := 899 / 1200 -- 3 / 4 - (1 / 2) / 600
  set C_lo : ℝ := (8 / (3 * (3.1416 : ℝ) ^ 4)) * (2 * u0 ^ 3)
  have hC_pos : 0 < C_lo := by dsimp [C_lo, u0]; positivity
  have htele := (hasSum_tele_from 193 (by norm_num)).mul_left C_lo
  have hblock_sum : Summable (fun m : ℕ ↦ f (3 * m) + f (3 * m + 1) + f (3 * m + 2)) :=
    ((hf_sum.comp_injective fun _ _ h ↦ by omega).add
      (hf_sum.comp_injective fun _ _ h ↦ by omega)).add
      (hf_sum.comp_injective fun _ _ h ↦ by omega)
  have hterm : ∀ m : ℕ,
      C_lo * (1 / ((m : ℝ) + 193) - 1 / ((m : ℝ) + (193 + 1))) ≤
        f (3 * m) + f (3 * m + 1) + f (3 * m + 2) := by
    intro m
    set q : ℕ := m + 192
    have hq : 192 ≤ q := by omega
    have hs_lo (u : ℕ) (hu : u < 2) :
        ((8 / (3 * (3.1416 : ℝ) ^ 4)) * u0 ^ 3) / ((q : ℝ) + 1) ^ 2 ≤ f (3 * m + u) := by
      have hidx : (3 * m + u) + 576 = 3 * q + u := by omega
      dsimp only [f]; rw [hidx]
      set j := Real.besselJNatZero 1 (3 * q + u)
      set t := j / 3
      have hj_hi : j < ((3 * q + u : ℕ) : ℝ) * π + π := by
        simpa [add_mul] using besselJNatZero_one_lt_succ_mul_pi (3 * q + u)
      have ht_hi : t < ((q : ℝ) + 1) * π := by
        dsimp [t]
        have hu_le : ((3 * q + u : ℕ) : ℝ) ≤ ((3 * q + 2 : ℕ) : ℝ) := by
          exact_mod_cast (show 3 * q + u ≤ 3 * q + 2 by omega)
        have hmul_le := mul_le_mul_of_nonneg_right hu_le Real.pi_pos.le
        push_cast at hj_hi hmul_le
        linarith
      have ht_pos : 0 < t := by
        dsimp [t]
        have hj_lo := Real.pi_mul_le_besselJNatZero_one (3 * q + u)
        have : (0 : ℝ) < ((3 * q + u : ℕ) : ℝ) * π :=
          mul_pos (Nat.cast_pos.mpr (by omega)) Real.pi_pos
        linarith
      have hbd : |(π * t / 2) * Real.besselJ ((0 : ℕ) : ℝ) t ^ 2 - mod3CosSq 0 u| ≤
          mod3ErrB 0 / 600 :=
        abs_scaled_besselJ_sq_sub_mod3CosSq_le (p := 0) (q := q) (s := u)
          (by omega) hq (by omega)
      have hc2 : mod3CosSq 0 u = 3 / 4 := by interval_cases u <;> rfl
      rw [Nat.cast_zero, hc2, mod3ErrB] at hbd
      have hJ_lo : u0 * (2 / (π * t)) ≤ Real.besselJ 0 t ^ 2 := by
        have h1 : u0 ≤ (π * t / 2) * Real.besselJ 0 t ^ 2 := by
          dsimp [u0]; linarith [(abs_le.mp hbd).1]
        exact (mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ 2 / (π * t))).trans_eq
          (by field_simp [Real.pi_ne_zero, ht_pos.ne'])
      have hinv := inv_besselJ_zero_sq_ge_sharp (r := 3 * q + u) (by omega)
      have hnode : (u0 * (2 / (π * t))) ^ 3 * ((π / 2) * (3 * t)) ≤
          sexticNodeTerm 0 0 0 (3 * q + u) := by
        rw [sexticNodeTerm_def, Nat.cast_zero,
          show Real.besselJNatZero 1 (3 * q + u) / 3 = t from rfl,
          show Real.besselJNatZero 1 (3 * q + u) = 3 * t by dsimp [t]; ring,
          div_eq_mul_one_div (Real.besselJ 0 t ^ 2 * _ * _),
          show Real.besselJ 0 t ^ 2 * Real.besselJ 0 t ^ 2 * Real.besselJ 0 t ^ 2 =
            (Real.besselJ 0 t ^ 2) ^ 3 by ring]
        exact mul_le_mul (pow_le_pow_left₀ (by dsimp [u0]; positivity) hJ_lo 3)
          (by simpa [show 3 * t = j by dsimp [t]; ring] using hinv)
          (by positivity) (by positivity)
      have hm29 := (mul_le_mul_of_nonneg_left hnode (by norm_num : (0 : ℝ) ≤ 2 / 9))
      have hsimp : (2 / 9 : ℝ) * ((u0 * (2 / (π * t))) ^ 3 * ((π / 2) * (3 * t))) =
          ((8 / (3 * π ^ 2)) * u0 ^ 3) / t ^ 2 := by
        field_simp [Real.pi_ne_zero, ht_pos.ne']; ring
      rw [hsimp] at hm29
      refine le_trans ?_ hm29
      have ht_sq : t ^ 2 ≤ ((q : ℝ) + 1) ^ 2 * (3.1416 : ℝ) ^ 2 := by
        have h1 : t ≤ ((q : ℝ) + 1) * 3.1416 :=
          ht_hi.le.trans (mul_le_mul_of_nonneg_left Real.pi_lt_d4.le (by positivity))
        exact (pow_le_pow_left₀ ht_pos.le h1 2).trans_eq (mul_pow _ _ 2)
      have hpi2 : π ^ 2 ≤ (3.1416 : ℝ) ^ 2 :=
        pow_le_pow_left₀ Real.pi_pos.le Real.pi_lt_d4.le 2
      have hprod_den : π ^ 2 * t ^ 2 ≤ (3.1416 : ℝ) ^ 4 * ((q : ℝ) + 1) ^ 2 := by
        calc π ^ 2 * t ^ 2 ≤ (3.1416 : ℝ) ^ 2 * (((q : ℝ) + 1) ^ 2 * (3.1416 : ℝ) ^ 2) :=
              mul_le_mul hpi2 ht_sq (sq_nonneg t) (by positivity)
          _ = (3.1416 : ℝ) ^ 4 * ((q : ℝ) + 1) ^ 2 := by ring
      rw [div_mul_eq_mul_div, div_div, mul_assoc (3 : ℝ),
        div_mul_eq_mul_div, div_div, mul_assoc (3 : ℝ)]
      exact div_le_div_of_nonneg_left (by dsimp [u0]; positivity) (by positivity)
        (mul_le_mul_of_nonneg_left hprod_den (by norm_num))
    have h0 := hs_lo 0 (by omega)
    rw [Nat.add_zero] at h0
    have h1 := hs_lo 1 (by omega)
    have h2 : 0 ≤ f (3 * m + 2) := mul_nonneg (by norm_num) (sexticNodeTerm_nonneg 0 0 0 _)
    have htele_step : 1 / ((m : ℝ) + 193) - 1 / ((m : ℝ) + (193 + 1)) ≤
        1 / ((q : ℝ) + 1) ^ 2 := by
      have hq_eq : (q : ℝ) + 1 = (m : ℝ) + 193 := by dsimp [q]; push_cast; ring
      rw [hq_eq, show 1 / ((m : ℝ) + 193) - 1 / ((m : ℝ) + (193 + 1)) =
          1 / (((m : ℝ) + 193) * ((m : ℝ) + 194)) by field_simp; ring]
      have hsq_le : ((m : ℝ) + 193) ^ 2 ≤ ((m : ℝ) + 193) * ((m : ℝ) + 194) := by
        rw [sq]
        exact mul_le_mul_of_nonneg_left (by linarith) (by positivity : (0 : ℝ) ≤ (m : ℝ) + 193)
      exact one_div_le_one_div_of_le (by positivity) hsq_le
    have hm_tele := mul_le_mul_of_nonneg_left htele_step hC_pos.le
    have hsum2 : C_lo * (1 / ((q : ℝ) + 1) ^ 2) =
        ((8 / (3 * (3.1416 : ℝ) ^ 4)) * u0 ^ 3) / ((q : ℝ) + 1) ^ 2 +
        ((8 / (3 * (3.1416 : ℝ) ^ 4)) * u0 ^ 3) / ((q : ℝ) + 1) ^ 2 := by
      dsimp only [C_lo]; ring
    linarith
  have hge := htele.summable.tsum_le_tsum hterm hblock_sum
  rw [htele.tsum_eq] at hge
  refine le_trans ?_ hge
  dsimp only [C_lo, u0]
  norm_num

/-- Closed rational upper bound on the `r ≥ 576` (`q ≥ 192`) tail of `besselSexticDiag k m n` for
`k, m, n ≤ 4`. -/
noncomputable def tailHi576 (k m n : ℕ) : ℝ :=
  (1 + 1 / (2 * (1800 : ℝ) ^ 2)) * (8 / (3 * (3.1415 : ℝ) ^ 4)) *
    (((mod3CosSq k 0 + mod3ErrB k / 600) * (mod3CosSq m 0 + mod3ErrB m / 600) *
        (mod3CosSq n 0 + mod3ErrB n / 600)) +
     ((mod3CosSq k 1 + mod3ErrB k / 600) * (mod3CosSq m 1 + mod3ErrB m / 600) *
        (mod3CosSq n 1 + mod3ErrB n / 600)) +
     ((mod3CosSq k 2 + mod3ErrB k / 600) * (mod3CosSq m 2 + mod3ErrB m / 600) *
        (mod3CosSq n 2 + mod3ErrB n / 600))) * (1 / 191)

/-- **576-node mod-3 upper tail bound**: for all `k, m, n ≤ 4`,
`besselSexticDiag k m n ≤ (2 / 9) * ∑_{r < 576} sexticNodeTerm k m n r + tailHi576 k m n`. -/
theorem besselSexticDiag_le_sum576_add {k m n : ℕ} (hk : k ≤ 4) (hm : m ≤ 4) (hn : n ≤ 4) :
    Real.besselSexticDiag (k : ℤ) (m : ℤ) (n : ℤ) ≤
      (2 / 9 : ℝ) * (∑ r ∈ Finset.range 576, sexticNodeTerm k m n r) + tailHi576 k m n := by
  rw [← sub_le_iff_le_add', besselSexticDiag_sub_sum_range_eq_tsum k m n 576, ← tsum_mul_left]
  let f : ℕ → ℝ := fun s ↦ (2 / 9 : ℝ) * sexticNodeTerm k m n (s + 576)
  have hf_sum : Summable f := ((summable_nat_add_iff 576).mpr
    (Real.summable_besselJ_sextic_besselJNatZero_one k m n)).mul_left (2 / 9 : ℝ)
  rw [tsum_mod_three_eq hf_sum]
  let U (p u : ℕ) : ℝ := mod3CosSq p u + mod3ErrB p / 600
  have hU_nn (p u : ℕ) : 0 ≤ U p u := by
    have h1 : 0 ≤ mod3CosSq p u := by
      dsimp [mod3CosSq]; split <;> norm_num
    have h2 : 0 ≤ mod3ErrB p := by
      dsimp [mod3ErrB]; split <;> norm_num
    dsimp [U]; positivity
  set C_hi : ℝ := (1 + 1 / (2 * (1800 : ℝ) ^ 2)) * (8 / (3 * (3.1415 : ℝ) ^ 4)) *
    (U k 0 * U m 0 * U n 0 + U k 1 * U m 1 * U n 1 + U k 2 * U m 2 * U n 2)
  have hC_nn : 0 ≤ C_hi := by
    dsimp [C_hi]
    exact mul_nonneg (mul_nonneg (by norm_num) (by norm_num))
      (add_nonneg (add_nonneg
        (mul_nonneg (mul_nonneg (hU_nn k 0) (hU_nn m 0)) (hU_nn n 0))
        (mul_nonneg (mul_nonneg (hU_nn k 1) (hU_nn m 1)) (hU_nn n 1)))
        (mul_nonneg (mul_nonneg (hU_nn k 2) (hU_nn m 2)) (hU_nn n 2)))
  have htele := (hasSum_tele_from 191 (by norm_num)).mul_left C_hi
  have hblock_sum : Summable (fun idx : ℕ ↦ f (3 * idx) + f (3 * idx + 1) + f (3 * idx + 2)) :=
    ((hf_sum.comp_injective fun _ _ h ↦ by omega).add
      (hf_sum.comp_injective fun _ _ h ↦ by omega)).add
      (hf_sum.comp_injective fun _ _ h ↦ by omega)
  have hterm : ∀ idx : ℕ,
      f (3 * idx) + f (3 * idx + 1) + f (3 * idx + 2) ≤
        C_hi * (1 / ((idx : ℝ) + 191) - 1 / ((idx : ℝ) + (191 + 1))) := by
    intro idx
    set q : ℕ := idx + 192
    have hq : 192 ≤ q := by omega
    have hs_hi (u : ℕ) (hu : u < 3) :
        f (3 * idx + u) ≤
          ((1 + 1 / (2 * (1800 : ℝ) ^ 2)) * (8 / (3 * (3.1415 : ℝ) ^ 4)) *
            (U k u * U m u * U n u)) / (q : ℝ) ^ 2 := by
      have hidx : (3 * idx + u) + 576 = 3 * q + u := by omega
      dsimp only [f]; rw [hidx]
      set j := Real.besselJNatZero 1 (3 * q + u)
      set t := j / 3
      have hj_lo : ((3 * q + u : ℕ) : ℝ) * π ≤ j := Real.pi_mul_le_besselJNatZero_one (3 * q + u)
      have ht_lo : (q : ℝ) * π ≤ t := by
        dsimp [t]
        have hqu : ((3 * q : ℕ) : ℝ) ≤ ((3 * q + u : ℕ) : ℝ) := by
          exact_mod_cast (show 3 * q ≤ 3 * q + u by omega)
        have hm := mul_le_mul_of_nonneg_right hqu Real.pi_pos.le
        have hj_lo' := hj_lo
        push_cast at hj_lo' hm
        linarith
      have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
      have ht_pos : 0 < t := lt_of_lt_of_le (mul_pos hq_pos Real.pi_pos) ht_lo
      have hj_gt : 1800 < j := by
        have h576 : (576 : ℝ) ≤ ((3 * q + u : ℕ) : ℝ) := by
          exact_mod_cast (show 576 ≤ 3 * q + u by omega)
        have h1 : (576 : ℝ) * 3.1415 < ((3 * q + u : ℕ) : ℝ) * π :=
          mul_lt_mul_of_pos_of_nonneg h576 Real.pi_gt_d4 (by positivity) Real.pi_pos.le
        linarith [show (1800 : ℝ) < 576 * 3.1415 by norm_num]
      have hJ_hi (p : ℕ) (hp : p ≤ 4) :
          Real.besselJ (p : ℝ) t ^ 2 ≤ U p u * (2 / (π * t)) := by
        have hbd := abs_scaled_besselJ_sq_sub_mod3CosSq_le hp hq hu
        have hbd' : |(π * t / 2) * Real.besselJ (p : ℝ) t ^ 2 - mod3CosSq p u| ≤
            mod3ErrB p / 600 := hbd
        have h1 : (π * t / 2) * Real.besselJ (p : ℝ) t ^ 2 ≤ U p u := by
          dsimp [U]; linarith [(abs_le.mp hbd').2]
        exact (show Real.besselJ (p : ℝ) t ^ 2 =
            ((π * t / 2) * Real.besselJ (p : ℝ) t ^ 2) * (2 / (π * t)) by
          field_simp [Real.pi_ne_zero, ht_pos.ne']).trans_le
          (mul_le_mul_of_nonneg_right h1 (by positivity))
      have hprod3 : Real.besselJ (k : ℝ) t ^ 2 * Real.besselJ (m : ℝ) t ^ 2 *
          Real.besselJ (n : ℝ) t ^ 2 ≤ (U k u * U m u * U n u) * (2 / (π * t)) ^ 3 := by
        have h1 := hJ_hi k hk; have h2 := hJ_hi m hm; have h3 := hJ_hi n hn
        have hUm := hU_nn m u; have hUk := hU_nn k u; have hUn := hU_nn n u
        exact (mul_le_mul (mul_le_mul h1 h2 (sq_nonneg _) (by positivity)) h3
          (sq_nonneg _) (by positivity)).trans_eq (by ring)
      have hinv : 1 / Real.besselJ 0 j ^ 2 ≤
          (π / 2) * (3 * t) * (1 + 1 / (2 * (1800 : ℝ) ^ 2)) := by
        refine (inv_besselJ_zero_sq_le_sharp (r := 3 * q + u) (by omega)).trans ?_
        rw [show 3 * t = j by dsimp [t]; ring]
        have hj2 : 2 * (1800 : ℝ) ^ 2 ≤ 2 * j ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) hj_gt.le 2) zero_le_two
        exact mul_le_mul_of_nonneg_left (add_le_add_right
          (one_div_le_one_div_of_le (by norm_num) hj2) 1) (by positivity)
      have hU_prod_nn : 0 ≤ U k u * U m u * U n u :=
        mul_nonneg (mul_nonneg (hU_nn k u) (hU_nn m u)) (hU_nn n u)
      have hnode : (2 / 9 : ℝ) * sexticNodeTerm k m n (3 * q + u) ≤
          ((1 + 1 / (2 * (1800 : ℝ) ^ 2)) * (8 / (3 * π ^ 2)) *
            (U k u * U m u * U n u)) / t ^ 2 := by
        rw [sexticNodeTerm_def,
          show Real.besselJNatZero 1 (3 * q + u) / 3 = t from rfl,
          show Real.besselJNatZero 1 (3 * q + u) = j from rfl,
          div_eq_mul_one_div (Real.besselJ (k : ℝ) t ^ 2 * _ * _)]
        have hm := mul_le_mul_of_nonneg_left
          (mul_le_mul hprod3 hinv (div_nonneg zero_le_one (sq_nonneg _))
            (mul_nonneg hU_prod_nn (by positivity))) (by norm_num : (0 : ℝ) ≤ 2 / 9)
        refine hm.trans_eq ?_
        rw [div_pow, mul_pow]
        field_simp [Real.pi_ne_zero, ht_pos.ne']; ring
      refine hnode.trans ?_
      have ht_sq : (q : ℝ) ^ 2 * (3.1415 : ℝ) ^ 2 ≤ t ^ 2 := by
        have h1 : (q : ℝ) * 3.1415 ≤ t :=
          (mul_le_mul_of_nonneg_left Real.pi_gt_d4.le hq_pos.le).trans ht_lo
        exact (mul_pow (q : ℝ) 3.1415 2).symm.trans_le (pow_le_pow_left₀ (by positivity) h1 2)
      have hpi2 : (3.1415 : ℝ) ^ 2 ≤ π ^ 2 :=
        pow_le_pow_left₀ (by norm_num) Real.pi_gt_d4.le 2
      have hden_ge : (3.1415 : ℝ) ^ 4 * (q : ℝ) ^ 2 ≤ π ^ 2 * t ^ 2 := by
        calc (3.1415 : ℝ) ^ 4 * (q : ℝ) ^ 2
            = (3.1415 : ℝ) ^ 2 * ((q : ℝ) ^ 2 * (3.1415 : ℝ) ^ 2) := by ring
          _ ≤ π ^ 2 * t ^ 2 := mul_le_mul hpi2 ht_sq (by positivity) (by positivity)
      have hnum_nn : 0 ≤ (1 + 1 / (2 * (1800 : ℝ) ^ 2)) * 8 * (U k u * U m u * U n u) :=
        mul_nonneg (by norm_num) hU_prod_nn
      rw [← mul_div_assoc (1 + 1 / (2 * (1800 : ℝ) ^ 2)),
        div_mul_eq_mul_div, div_div, mul_assoc (3 : ℝ),
        ← mul_div_assoc (1 + 1 / (2 * (1800 : ℝ) ^ 2)),
        div_mul_eq_mul_div, div_div, mul_assoc (3 : ℝ)]
      exact div_le_div_of_nonneg_left hnum_nn (by positivity)
        (mul_le_mul_of_nonneg_left hden_ge (by norm_num))
    have h0 := hs_hi 0 (by omega)
    rw [Nat.add_zero] at h0
    have h1 := hs_hi 1 (by omega)
    have h2 := hs_hi 2 (by omega)
    have htele_step : 1 / (q : ℝ) ^ 2 ≤
        1 / ((idx : ℝ) + 191) - 1 / ((idx : ℝ) + (191 + 1)) := by
      have hq_eq : (q : ℝ) = (idx : ℝ) + 192 := by dsimp [q]; push_cast; ring
      rw [hq_eq, show 1 / ((idx : ℝ) + 191) - 1 / ((idx : ℝ) + (191 + 1)) =
          1 / (((idx : ℝ) + 191) * ((idx : ℝ) + 192)) by field_simp; ring]
      have hprod_le : ((idx : ℝ) + 191) * ((idx : ℝ) + 192) ≤ ((idx : ℝ) + 192) ^ 2 := by
        rw [sq]
        exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      exact one_div_le_one_div_of_le (by positivity) hprod_le
    have hm_tele := mul_le_mul_of_nonneg_left htele_step hC_nn
    have hsum3 : C_hi * (1 / (q : ℝ) ^ 2) =
        ((1 + 1 / (2 * (1800 : ℝ) ^ 2)) * (8 / (3 * (3.1415 : ℝ) ^ 4)) *
          (U k 0 * U m 0 * U n 0)) / (q : ℝ) ^ 2 +
        ((1 + 1 / (2 * (1800 : ℝ) ^ 2)) * (8 / (3 * (3.1415 : ℝ) ^ 4)) *
          (U k 1 * U m 1 * U n 1)) / (q : ℝ) ^ 2 +
        ((1 + 1 / (2 * (1800 : ℝ) ^ 2)) * (8 / (3 * (3.1415 : ℝ) ^ 4)) *
          (U k 2 * U m 2 * U n 2)) / (q : ℝ) ^ 2 := by
      dsimp only [C_hi]; ring
    linarith
  have hle := hblock_sum.tsum_le_tsum hterm htele.summable
  rw [htele.tsum_eq] at hle
  exact hle.trans_eq (by dsimp [tailHi576, C_hi, U])

end Papers.arxiv_2510_20934
