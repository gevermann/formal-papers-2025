module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: André F. B. Menezes, Andrew C. Parnell,
   Keefe Murphy, "Finite mixture representations of zero-and-$N$-inflated distributions for
   count-compositional data", arXiv:2501.13879 (v2), https://arxiv.org/abs/2501.13879, DOI:
   https://doi.org/10.1016/j.jmva.2025.105492. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import PaperLib.Statistics.Nonparametric.GammaKernel.Basic

import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic

/-!
# Gauss's Multiplication Formula and Hamura's $C(\alpha)$ Factor

This module establishes Gauss's multiplication formula for the Gamma function via Bohr--Mollerup
log-convexity and Stirling asymptotics, and defines and analyzes Hamura's auxiliary factor
$C(\alpha) = (t \alpha)^{t \alpha - 1/2} / (\Gamma(t \alpha) e^{t \alpha})$ from
`arXiv:2501.13879v2`, verified under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2501_13879.prod_range_gamma_add_div` — Gauss's multiplication formula for
  $\prod_{k=0}^{t-1} \Gamma(a + k / t)$ via Bohr--Mollerup log-convexity and Stirling limits.
* `Papers.arxiv_2501_13879.hamuraCFactor`,
  `Papers.arxiv_2501_13879.hamuraCFactor_eq_stirlingRatio_div_sqrt`,
  `Papers.arxiv_2501_13879.measurable_hamuraCFactor`,
  `Papers.arxiv_2501_13879.exists_pos_hamuraCFactor_le`,
  `Papers.arxiv_2501_13879.hamuraCFactor_bounded_Ioi`, and
  `Papers.arxiv_2501_13879.tendsto_hamuraCFactor_atTop` — Hamura's factor $C(\alpha)$, its
  Stirling ratio identity, Borel measurability, uniform boundedness, and large-$\alpha$ limit.

## Source correspondence

* Gauss's multiplication formula and Hamura's $C(\alpha)$ factor used in Supp. Mat. S.B
  (`00__main_arXiv.tex` L1582–1615).
-/

public section

noncomputable section

namespace Papers.arxiv_2501_13879

open Filter ProbabilityTheory Set
open scoped Topology

/-! ### Gauss multiplication formula via Bohr-Mollerup and Stirling asymptotics -/

private lemma stirlingRatio_eq_of_pos {z : ℝ} (hz : 0 < z) :
    stirlingRatio z =
      Real.sqrt (2 * Real.pi) * z ^ (z - 1 / 2) / (Real.Gamma z * Real.exp z) := by
  rw [stirlingRatio_apply, ite_eq_left_iff.mpr fun hc ↦ (hc hz).elim, Real.Gamma_add_one hz.ne',
    Real.exp_neg]
  have hpow : z ^ (z + 1 / 2) = z ^ (z - 1 / 2) * z := by
    rw [show z + 1 / 2 = (z - 1 / 2) + 1 by ring, Real.rpow_add_one hz.ne']
  rw [hpow]
  have hG : Real.Gamma z ≠ 0 := (Real.Gamma_pos_of_pos hz).ne'
  have hexp : Real.exp z ≠ 0 := (Real.exp_pos z).ne'
  field_simp [hz.ne']

private lemma gamma_eq_stirlingRatio_of_pos {z : ℝ} (hz : 0 < z) :
    Real.Gamma z =
      Real.sqrt (2 * Real.pi) * Real.exp (-z) * z ^ (z - 1 / 2) / stirlingRatio z := by
  rw [stirlingRatio_eq_of_pos hz, Real.exp_neg]
  have hsr : stirlingRatio z ≠ 0 := (stirlingRatio_pos hz).ne'
  have hG : Real.Gamma z ≠ 0 := (Real.Gamma_pos_of_pos hz).ne'
  have hexp : Real.exp z ≠ 0 := (Real.exp_pos z).ne'
  have hzpow : z ^ (z - 1 / 2) ≠ 0 := (Real.rpow_pos_of_pos hz _).ne'
  have hsq : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  field_simp

private def gaussMulAux (t : ℕ) (s : ℝ) : ℝ :=
  (t : ℝ) ^ s * ∏ k ∈ Finset.range t, Real.Gamma ((s + (k : ℝ)) / t)

private def gaussMulNorm (t : ℕ) (s : ℝ) : ℝ :=
  gaussMulAux t s / gaussMulAux t 1

private lemma gaussMulAux_pos {t : ℕ} (ht : 1 ≤ t) {s : ℝ} (hs : 0 < s) :
    0 < gaussMulAux t s := by
  have ht_pos : (0 : ℝ) < t := by exact_mod_cast ht
  refine mul_pos (Real.rpow_pos_of_pos ht_pos s) (Finset.prod_pos fun k _ ↦ ?_)
  exact Real.Gamma_pos_of_pos (div_pos (by positivity) ht_pos)

private lemma gaussMulNorm_pos {t : ℕ} (ht : 1 ≤ t) {s : ℝ} (hs : 0 < s) :
    0 < gaussMulNorm t s :=
  div_pos (gaussMulAux_pos ht hs) (gaussMulAux_pos ht zero_lt_one)

private lemma gaussMulNorm_one {t : ℕ} (ht : 1 ≤ t) : gaussMulNorm t 1 = 1 :=
  div_self (gaussMulAux_pos ht zero_lt_one).ne'

private lemma gaussMulAux_add_one {t : ℕ} (ht : 1 ≤ t) {y : ℝ} (hy : 0 < y) :
    gaussMulAux t (y + 1) = y * gaussMulAux t y := by
  have ht_pos : (0 : ℝ) < t := by exact_mod_cast ht
  have ht_ne : (t : ℝ) ≠ 0 := ht_pos.ne'
  have ht1 : t = (t - 1) + 1 := by omega
  have hprod : (∏ k ∈ Finset.range t, Real.Gamma ((y + 1 + (k : ℝ)) / t)) =
      (y / t) * ∏ k ∈ Finset.range t, Real.Gamma ((y + (k : ℝ)) / t) := by
    have hrange : Finset.range t = Finset.range ((t - 1) + 1) := congrArg Finset.range ht1
    rw [hrange, Finset.prod_range_succ, Finset.prod_range_succ']
    have hshift : (∏ k ∈ Finset.range (t - 1), Real.Gamma ((y + 1 + (k : ℝ)) / t)) =
        ∏ k ∈ Finset.range (t - 1), Real.Gamma ((y + ((k + 1 : ℕ) : ℝ)) / t) := by
      refine Finset.prod_congr rfl fun k _ ↦ ?_
      congr 2; push_cast; ring
    have hlast : (y + 1 + ((t - 1 : ℕ) : ℝ)) / t = y / t + 1 := by
      have hcast : ((t - 1 : ℕ) : ℝ) + 1 = (t : ℝ) := by
        exact_mod_cast show (t - 1) + 1 = t by omega
      calc (y + 1 + ((t - 1 : ℕ) : ℝ)) / t
          = (y + (((t - 1 : ℕ) : ℝ) + 1)) / t := by ring
        _ = (y + (t : ℝ)) / t := by rw [hcast]
        _ = y / t + 1 := by field_simp
    have hGlast : Real.Gamma (y / t + 1) = (y / t) * Real.Gamma (y / t) :=
      Real.Gamma_add_one (div_pos hy ht_pos).ne'
    rw [hshift, hlast, hGlast]
    simp only [Nat.cast_zero, add_zero]
    ring
  rw [gaussMulAux, hprod, Real.rpow_add_one ht_ne]
  calc (t : ℝ) ^ y * (t : ℝ) * ((y / t) * ∏ k ∈ Finset.range t, Real.Gamma ((y + (k : ℝ)) / t))
      = y * ((t : ℝ) ^ y * ∏ k ∈ Finset.range t, Real.Gamma ((y + (k : ℝ)) / t)) := by
        field_simp
    _ = y * gaussMulAux t y := rfl

private lemma gaussMulNorm_add_one {t : ℕ} (ht : 1 ≤ t) {y : ℝ} (hy : 0 < y) :
    gaussMulNorm t (y + 1) = y * gaussMulNorm t y := by
  rw [gaussMulNorm, gaussMulAux_add_one ht hy, mul_div_assoc]; rfl

private lemma convexOn_log_gaussMulNorm {t : ℕ} (ht : 1 ≤ t) :
    ConvexOn ℝ (Ioi (0 : ℝ)) (Real.log ∘ gaussMulNorm t) := by
  have ht_pos : (0 : ℝ) < t := by exact_mod_cast ht
  have hlog_eq : EqOn (Real.log ∘ gaussMulNorm t)
      (fun s ↦ Real.log t • s +
        (∑ k ∈ Finset.range t, Real.log (Real.Gamma ((s + (k : ℝ)) / t))) -
        Real.log (gaussMulAux t 1))
      (Ioi (0 : ℝ)) := by
    intro s hs
    have hs_pos : 0 < s := hs
    have hprod_ne : (∏ k ∈ Finset.range t, Real.Gamma ((s + (k : ℝ)) / t)) ≠ 0 :=
      (Finset.prod_pos fun k _ ↦
        Real.Gamma_pos_of_pos (div_pos (by positivity) ht_pos)).ne'
    have hG_ne : ∀ k ∈ Finset.range t, Real.Gamma ((s + (k : ℝ)) / t) ≠ 0 := fun k _ ↦
      (Real.Gamma_pos_of_pos (div_pos (by positivity) ht_pos)).ne'
    simp only [Function.comp_apply, gaussMulNorm, smul_eq_mul]
    rw [Real.log_div (gaussMulAux_pos ht hs_pos).ne' (gaussMulAux_pos ht zero_lt_one).ne',
      gaussMulAux, Real.log_mul (Real.rpow_pos_of_pos ht_pos s).ne' hprod_ne,
      Real.log_rpow ht_pos, Real.log_prod hG_ne]
    ring
  have hterm : ∀ k ∈ Finset.range t,
      ConvexOn ℝ (Ioi (0 : ℝ)) (fun s ↦ Real.log (Real.Gamma ((s + (k : ℝ)) / t))) := by
    intro k _
    let L : ℝ →ᵃ[ℝ] ℝ :=
      (DistribSMul.toLinearMap ℝ ℝ ((t : ℝ)⁻¹)).toAffineMap +
        AffineMap.const ℝ ℝ ((k : ℝ) / (t : ℝ))
    have hsub : Ioi (0 : ℝ) ⊆ L ⁻¹' Ioi (0 : ℝ) := by
      intro s hs
      have hs0 : 0 < s := hs
      change 0 < (t : ℝ)⁻¹ * s + (k : ℝ) / (t : ℝ)
      positivity
    have hcomp := (Real.convexOn_log_Gamma.comp_affineMap L).subset hsub (convex_Ioi (0 : ℝ))
    refine hcomp.congr fun s _ ↦ ?_
    simp only [Function.comp_apply, FunLike.coe_add, Pi.add_apply, LinearMap.coe_toAffineMap,
      DistribSMul.toLinearMap_apply, smul_eq_mul, AffineMap.const_apply, L]
    congr 2; field_simp
  have hsum : ConvexOn ℝ (Ioi (0 : ℝ))
      (fun s ↦ ∑ k ∈ Finset.range t, Real.log (Real.Gamma ((s + (k : ℝ)) / t))) := by
    have hind : ∀ S : Finset ℕ, (∀ k ∈ S,
        ConvexOn ℝ (Ioi (0 : ℝ)) (fun s ↦ Real.log (Real.Gamma ((s + (k : ℝ)) / t)))) →
        ConvexOn ℝ (Ioi (0 : ℝ))
          (fun s ↦ ∑ k ∈ S, Real.log (Real.Gamma ((s + (k : ℝ)) / t))) := by
      intro S hS
      induction S using Finset.induction_on with
      | empty =>
        simpa using convexOn_const (0 : ℝ) (convex_Ioi (0 : ℝ))
      | @insert a S ha ih =>
        have ha_conv := hS a (Finset.mem_insert_self a S)
        have hS_conv := ih fun k hk ↦ hS k (Finset.mem_insert_of_mem hk)
        have hfun : (fun s ↦ ∑ k ∈ insert a S, Real.log (Real.Gamma ((s + (k : ℝ)) / t))) =
            (fun s ↦ Real.log (Real.Gamma ((s + (a : ℝ)) / t)) +
              ∑ k ∈ S, Real.log (Real.Gamma ((s + (k : ℝ)) / t))) := by
          ext s; exact Finset.sum_insert ha
        rw [hfun]
        exact ha_conv.add hS_conv
    exact hind (Finset.range t) hterm
  have hlin : ConvexOn ℝ (Ioi (0 : ℝ)) (fun s : ℝ ↦ Real.log t • s) :=
    (convexOn_id (convex_Ioi (0 : ℝ))).smul (Real.log_nonneg (by exact_mod_cast ht))
  exact ((hlin.add hsum).add_const (-Real.log (gaussMulAux t 1))).congr fun s hs ↦ by
    simp only [Pi.add_apply]
    rw [← sub_eq_add_neg]
    exact (hlog_eq hs).symm

private lemma gaussMulAux_eq_one_mul_gamma {t : ℕ} (ht : 1 ≤ t) {s : ℝ} (hs : 0 < s) :
    gaussMulAux t s = gaussMulAux t 1 * Real.Gamma s := by
  have hnorm : gaussMulNorm t s = Real.Gamma s :=
    Real.eq_Gamma_of_log_convex (convexOn_log_gaussMulNorm ht)
      (fun {y} hy ↦ gaussMulNorm_add_one ht hy)
      (fun {y} hy ↦ gaussMulNorm_pos ht hy) (gaussMulNorm_one ht) hs
  rw [gaussMulNorm, div_eq_iff (gaussMulAux_pos ht zero_lt_one).ne'] at hnorm
  linarith [mul_comm (Real.Gamma s) (gaussMulAux t 1)]

private lemma sum_range_nat_cast_div (t : ℕ) (ht : 1 ≤ t) :
    (∑ k ∈ Finset.range t, (k : ℝ) / (t : ℝ)) = ((t : ℝ) - 1) / 2 := by
  have ht_pos : (0 : ℝ) < t := by exact_mod_cast ht
  have hnat : (∑ k ∈ Finset.range t, k) * 2 = t * (t - 1) := Finset.sum_range_id_mul_two t
  have hreal : (∑ k ∈ Finset.range t, (k : ℝ)) * 2 = (t : ℝ) * ((t : ℝ) - 1) := by
    have h1 : ((t - 1 : ℕ) : ℝ) = (t : ℝ) - 1 := by rw [Nat.cast_sub ht, Nat.cast_one]
    exact_mod_cast (by simpa [h1] using congrArg (Nat.cast (R := ℝ)) hnat :
      (∑ k ∈ Finset.range t, (k : ℝ)) * 2 = (t : ℝ) * ((t : ℝ) - 1))
  rw [← Finset.sum_div]
  field_simp [ht_pos.ne']
  linarith

private lemma gaussMulAux_one_eq_stirling_expr {t : ℕ} (ht : 1 ≤ t) {x : ℝ} (hx : 0 < x) :
    gaussMulAux t 1 =
      (2 * Real.pi) ^ (((t : ℝ) - 1) / 2) * (t : ℝ) ^ (1 / 2 : ℝ) *
        (stirlingRatio ((t : ℝ) * x) / ∏ k ∈ Finset.range t, stirlingRatio (x + (k : ℝ) / t)) *
        Real.exp (-(((t : ℝ) - 1) / 2)) *
        ∏ k ∈ Finset.range t,
          ((1 + ((k : ℝ) / t) / x) ^ x * (1 + ((k : ℝ) / t) / x) ^ ((k : ℝ) / t - 1 / 2)) := by
  have ht_pos : (0 : ℝ) < t := by exact_mod_cast ht
  have htx_pos : 0 < (t : ℝ) * x := mul_pos ht_pos hx
  have h1 := gaussMulAux_eq_one_mul_gamma ht htx_pos
  have hgauss : gaussMulAux t 1 =
      (t : ℝ) ^ ((t : ℝ) * x) *
        (∏ k ∈ Finset.range t, Real.Gamma (x + (k : ℝ) / t)) / Real.Gamma ((t : ℝ) * x) := by
    have harg : ∀ k ∈ Finset.range t,
        Real.Gamma (((t : ℝ) * x + (k : ℝ)) / t) = Real.Gamma (x + (k : ℝ) / t) := by
      intro k _; congr 1; field_simp [ht_pos.ne']
    rw [gaussMulAux, Finset.prod_congr rfl harg] at h1
    rw [h1, mul_div_cancel_right₀ _ (Real.Gamma_pos_of_pos htx_pos).ne']
  rw [hgauss]
  have hG_num : (∏ k ∈ Finset.range t, Real.Gamma (x + (k : ℝ) / t)) =
      (Real.sqrt (2 * Real.pi)) ^ t *
        Real.exp (-∑ k ∈ Finset.range t, (x + (k : ℝ) / t)) *
        (∏ k ∈ Finset.range t, (x + (k : ℝ) / t) ^ (x + (k : ℝ) / t - 1 / 2)) /
        (∏ k ∈ Finset.range t, stirlingRatio (x + (k : ℝ) / t)) := by
    have hfac : ∀ k ∈ Finset.range t,
        Real.Gamma (x + (k : ℝ) / t) =
          (Real.sqrt (2 * Real.pi) * Real.exp (-(x + (k : ℝ) / t)) *
            (x + (k : ℝ) / t) ^ (x + (k : ℝ) / t - 1 / 2)) /
            stirlingRatio (x + (k : ℝ) / t) := fun k _ ↦
      gamma_eq_stirlingRatio_of_pos (by positivity)
    rw [Finset.prod_congr rfl hfac, Finset.prod_div_distrib, Finset.prod_mul_distrib,
      Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range,
      ← Real.exp_sum, Finset.sum_neg_distrib]
  have hG_den : Real.Gamma ((t : ℝ) * x) =
      Real.sqrt (2 * Real.pi) * Real.exp (-((t : ℝ) * x)) *
        ((t : ℝ) * x) ^ ((t : ℝ) * x - 1 / 2) / stirlingRatio ((t : ℝ) * x) :=
    gamma_eq_stirlingRatio_of_pos htx_pos
  have h2pi_sqrt : (Real.sqrt (2 * Real.pi)) ^ t / Real.sqrt (2 * Real.pi) =
      (2 * Real.pi) ^ (((t : ℝ) - 1) / 2) := by
    have ht1 : t = (t - 1) + 1 := by omega
    conv_lhs => rw [ht1, pow_succ]
    rw [mul_div_cancel_right₀ _ (Real.sqrt_pos.mpr (by positivity)).ne',
      Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
      Nat.cast_sub ht, Nat.cast_one]
    congr 1; ring
  have hsum_exp : ∑ k ∈ Finset.range t, (x + (k : ℝ) / t) =
      (t : ℝ) * x + ((t : ℝ) - 1) / 2 := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      sum_range_nat_cast_div t ht]
  have hexp_ratio : Real.exp (-∑ k ∈ Finset.range t, (x + (k : ℝ) / t)) /
      Real.exp (-((t : ℝ) * x)) = Real.exp (-(((t : ℝ) - 1) / 2)) := by
    rw [hsum_exp, ← Real.exp_sub]
    congr 1; ring
  have htx_pow : ((t : ℝ) * x) ^ ((t : ℝ) * x - 1 / 2) =
      (t : ℝ) ^ ((t : ℝ) * x - 1 / 2) * x ^ ((t : ℝ) * x - 1 / 2) :=
    Real.mul_rpow ht_pos.le hx.le
  have ht_ratio : (t : ℝ) ^ ((t : ℝ) * x) / (t : ℝ) ^ ((t : ℝ) * x - 1 / 2) =
      (t : ℝ) ^ (1 / 2 : ℝ) := by
    rw [← Real.rpow_sub ht_pos]; congr 1; ring
  have hsum_pow : ∑ k ∈ Finset.range t, (x + (k : ℝ) / t - 1 / 2) = (t : ℝ) * x - 1 / 2 := by
    have hsplit : (∑ k ∈ Finset.range t, (x + (k : ℝ) / t - 1 / 2)) =
        (∑ k ∈ Finset.range t, (x + (k : ℝ) / t)) - ∑ _k ∈ Finset.range t, (1 / 2 : ℝ) := by
      simp only [Finset.sum_sub_distrib]
    rw [hsplit, hsum_exp, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    ring
  have hx_prod : (∏ k ∈ Finset.range t, x ^ (x + (k : ℝ) / t - 1 / 2)) =
      x ^ ((t : ℝ) * x - 1 / 2) := by
    have hind : ∀ S : Finset ℕ,
        (∏ k ∈ S, x ^ (x + (k : ℝ) / t - 1 / 2)) =
          x ^ ∑ k ∈ S, (x + (k : ℝ) / t - 1 / 2) := by
      intro S
      induction S using Finset.induction_on with
      | empty => simp
      | @insert a S ha ih =>
        rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, Real.rpow_add hx]
    rw [hind (Finset.range t), hsum_pow]
  have hprod_one_add :
      (∏ k ∈ Finset.range t, (x + (k : ℝ) / t) ^ (x + (k : ℝ) / t - 1 / 2)) /
        x ^ ((t : ℝ) * x - 1 / 2) =
      ∏ k ∈ Finset.range t,
        ((1 + ((k : ℝ) / t) / x) ^ x * (1 + ((k : ℝ) / t) / x) ^ ((k : ℝ) / t - 1 / 2)) := by
    rw [← hx_prod, ← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    have hbase : 0 < 1 + ((k : ℝ) / t) / x := by positivity
    rw [← Real.div_rpow (by positivity) hx.le,
      show (x + (k : ℝ) / t) / x = 1 + ((k : ℝ) / t) / x by field_simp,
      ← Real.rpow_add hbase]
    congr 1; ring
  have hsr_prod_ne : (∏ k ∈ Finset.range t, stirlingRatio (x + (k : ℝ) / t)) ≠ 0 :=
    (Finset.prod_pos fun k _ ↦ stirlingRatio_pos (by positivity)).ne'
  have hsr_tx_ne : stirlingRatio ((t : ℝ) * x) ≠ 0 := (stirlingRatio_pos htx_pos).ne'
  have hsq_ne : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have hexp_tx_ne : Real.exp (-((t : ℝ) * x)) ≠ 0 := (Real.exp_pos _).ne'
  have ht_pow_ne : (t : ℝ) ^ ((t : ℝ) * x - 1 / 2) ≠ 0 := (Real.rpow_pos_of_pos ht_pos _).ne'
  have hx_pow_ne : x ^ ((t : ℝ) * x - 1 / 2) ≠ 0 := (Real.rpow_pos_of_pos hx _).ne'
  rw [hG_num, hG_den, htx_pow]
  calc (t : ℝ) ^ ((t : ℝ) * x) *
        ((Real.sqrt (2 * Real.pi)) ^ t *
          Real.exp (-∑ k ∈ Finset.range t, (x + (k : ℝ) / t)) *
          (∏ k ∈ Finset.range t, (x + (k : ℝ) / t) ^ (x + (k : ℝ) / t - 1 / 2)) /
          (∏ k ∈ Finset.range t, stirlingRatio (x + (k : ℝ) / t))) /
        (Real.sqrt (2 * Real.pi) * Real.exp (-((t : ℝ) * x)) *
          ((t : ℝ) ^ ((t : ℝ) * x - 1 / 2) * x ^ ((t : ℝ) * x - 1 / 2)) /
          stirlingRatio ((t : ℝ) * x))
      = ((Real.sqrt (2 * Real.pi)) ^ t / Real.sqrt (2 * Real.pi)) *
          ((t : ℝ) ^ ((t : ℝ) * x) / (t : ℝ) ^ ((t : ℝ) * x - 1 / 2)) *
          (stirlingRatio ((t : ℝ) * x) /
            ∏ k ∈ Finset.range t, stirlingRatio (x + (k : ℝ) / t)) *
          (Real.exp (-∑ k ∈ Finset.range t, (x + (k : ℝ) / t)) /
            Real.exp (-((t : ℝ) * x))) *
          ((∏ k ∈ Finset.range t, (x + (k : ℝ) / t) ^ (x + (k : ℝ) / t - 1 / 2)) /
            x ^ ((t : ℝ) * x - 1 / 2)) := by field_simp
    _ = (2 * Real.pi) ^ (((t : ℝ) - 1) / 2) * (t : ℝ) ^ (1 / 2 : ℝ) *
          (stirlingRatio ((t : ℝ) * x) /
            ∏ k ∈ Finset.range t, stirlingRatio (x + (k : ℝ) / t)) *
          Real.exp (-(((t : ℝ) - 1) / 2)) *
          ∏ k ∈ Finset.range t,
            ((1 + ((k : ℝ) / t) / x) ^ x *
              (1 + ((k : ℝ) / t) / x) ^ ((k : ℝ) / t - 1 / 2)) := by
        rw [h2pi_sqrt, ht_ratio, hexp_ratio, hprod_one_add]

private lemma gaussMulAux_one {t : ℕ} (ht : 1 ≤ t) :
    gaussMulAux t 1 = (2 * Real.pi) ^ (((t : ℝ) - 1) / 2) * (t : ℝ) ^ (1 / 2 : ℝ) := by
  have ht_pos : (0 : ℝ) < t := by exact_mod_cast ht
  have hS_tx : Tendsto (fun x : ℝ ↦ stirlingRatio ((t : ℝ) * x)) atTop (𝓝 1) :=
    tendsto_stirlingRatio_atTop.comp (tendsto_id.const_mul_atTop ht_pos)
  have hS_prod : Tendsto (fun x : ℝ ↦ ∏ k ∈ Finset.range t, stirlingRatio (x + (k : ℝ) / t))
      atTop (𝓝 1) := by
    have h1 : Tendsto (fun x : ℝ ↦ ∏ k ∈ Finset.range t, stirlingRatio (x + (k : ℝ) / t))
        atTop (𝓝 (∏ _k ∈ Finset.range t, (1 : ℝ))) :=
      tendsto_finsetProd (Finset.range t) fun k _ ↦
        tendsto_stirlingRatio_atTop.comp
          (tendsto_atTop_add_const_right atTop ((k : ℝ) / t) tendsto_id)
    simpa only [Finset.prod_const_one] using h1
  have hS_rat : Tendsto (fun x : ℝ ↦
      stirlingRatio ((t : ℝ) * x) / ∏ k ∈ Finset.range t, stirlingRatio (x + (k : ℝ) / t))
      atTop (𝓝 1) := by
    simpa only [Pi.div_def, div_one] using hS_tx.div hS_prod one_ne_zero
  have hpow_prod : Tendsto (fun x : ℝ ↦ ∏ k ∈ Finset.range t,
      ((1 + ((k : ℝ) / t) / x) ^ x * (1 + ((k : ℝ) / t) / x) ^ ((k : ℝ) / t - 1 / 2)))
      atTop (𝓝 (Real.exp (((t : ℝ) - 1) / 2))) := by
    have hlim_k : ∀ k ∈ Finset.range t, Tendsto (fun x : ℝ ↦
        (1 + ((k : ℝ) / t) / x) ^ x * (1 + ((k : ℝ) / t) / x) ^ ((k : ℝ) / t - 1 / 2))
        atTop (𝓝 (Real.exp ((k : ℝ) / t))) := by
      intro k _
      have hA : Tendsto (fun x : ℝ ↦ (1 + ((k : ℝ) / t) / x) ^ x)
          atTop (𝓝 (Real.exp ((k : ℝ) / t))) :=
        Real.tendsto_one_add_div_rpow_exp ((k : ℝ) / t)
      have hbase : Tendsto (fun x : ℝ ↦ 1 + ((k : ℝ) / t) / x) atTop (𝓝 1) := by
        simpa only [Pi.add_apply, Pi.div_apply, id_eq, add_zero] using
          (tendsto_const_nhds (x := (1 : ℝ))).add
            ((tendsto_const_nhds (x := (k : ℝ) / t)).div_atTop tendsto_id)
      have hB : Tendsto (fun x : ℝ ↦ (1 + ((k : ℝ) / t) / x) ^ ((k : ℝ) / t - 1 / 2))
          atTop (𝓝 1) := by
        simpa only [Function.comp_def, Real.one_rpow] using
          ((Real.continuousAt_rpow_const 1 ((k : ℝ) / t - 1 / 2)
            (Or.inl one_ne_zero)).tendsto.comp hbase)
      simpa only [Pi.mul_apply, mul_one] using hA.mul hB
    have hprod := tendsto_finsetProd (Finset.range t) hlim_k
    rwa [← Real.exp_sum, sum_range_nat_cast_div t ht] at hprod
  have hfull : Tendsto (fun x : ℝ ↦
      (2 * Real.pi) ^ (((t : ℝ) - 1) / 2) * (t : ℝ) ^ (1 / 2 : ℝ) *
        (stirlingRatio ((t : ℝ) * x) / ∏ k ∈ Finset.range t, stirlingRatio (x + (k : ℝ) / t)) *
        Real.exp (-(((t : ℝ) - 1) / 2)) *
        ∏ k ∈ Finset.range t,
          ((1 + ((k : ℝ) / t) / x) ^ x * (1 + ((k : ℝ) / t) / x) ^ ((k : ℝ) / t - 1 / 2)))
      atTop (𝓝 ((2 * Real.pi) ^ (((t : ℝ) - 1) / 2) * (t : ℝ) ^ (1 / 2 : ℝ))) := by
    have htarget :
        (2 * Real.pi) ^ (((t : ℝ) - 1) / 2) * (t : ℝ) ^ (1 / 2 : ℝ) * 1 *
          Real.exp (-(((t : ℝ) - 1) / 2)) * Real.exp (((t : ℝ) - 1) / 2) =
        (2 * Real.pi) ^ (((t : ℝ) - 1) / 2) * (t : ℝ) ^ (1 / 2 : ℝ) := by
      rw [mul_one, mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
    simpa only [htarget] using
      (((tendsto_const_nhds (x :=
        (2 * Real.pi) ^ (((t : ℝ) - 1) / 2) * (t : ℝ) ^ (1 / 2 : ℝ))).mul hS_rat).mul
      (tendsto_const_nhds (x := Real.exp (-(((t : ℝ) - 1) / 2))))).mul hpow_prod
  have hcon : Tendsto (fun _ : ℝ ↦ gaussMulAux t 1) atTop
      (𝓝 ((2 * Real.pi) ^ (((t : ℝ) - 1) / 2) * (t : ℝ) ^ (1 / 2 : ℝ))) := by
    refine hfull.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    exact (gaussMulAux_one_eq_stirling_expr ht hx).symm
  exact tendsto_nhds_unique tendsto_const_nhds hcon

/-- **Gauss's multiplication formula** for the Gamma function: for every `t ≥ 1` and `a > 0`,
$\prod_{k=0}^{t-1} \Gamma(a + k / t) = (2\pi)^{(t - 1) / 2} t^{1 / 2 - t a} \Gamma(t a)$. -/
theorem prod_range_gamma_add_div {t : ℕ} (ht : 1 ≤ t) {a : ℝ} (ha : 0 < a) :
    ∏ k ∈ Finset.range t, Real.Gamma (a + (k : ℝ) / t) =
      (2 * Real.pi) ^ (((t : ℝ) - 1) / 2) * (t : ℝ) ^ (1 / 2 - (t : ℝ) * a) *
        Real.Gamma ((t : ℝ) * a) := by
  have ht_pos : (0 : ℝ) < t := by exact_mod_cast ht
  have hta_pos : 0 < (t : ℝ) * a := mul_pos ht_pos ha
  have h1 := gaussMulAux_eq_one_mul_gamma ht hta_pos
  rw [gaussMulAux, gaussMulAux_one ht] at h1
  have harg : ∀ k ∈ Finset.range t,
      Real.Gamma (((t : ℝ) * a + (k : ℝ)) / t) = Real.Gamma (a + (k : ℝ) / t) := by
    intro k _; congr 1; field_simp [ht_pos.ne']
  rw [Finset.prod_congr rfl harg] at h1
  have hdiv : ∏ k ∈ Finset.range t, Real.Gamma (a + (k : ℝ) / t) =
      (2 * Real.pi) ^ (((t : ℝ) - 1) / 2) *
        ((t : ℝ) ^ (1 / 2 : ℝ) / (t : ℝ) ^ ((t : ℝ) * a)) * Real.Gamma ((t : ℝ) * a) := by
    have ht_pow_ne : (t : ℝ) ^ ((t : ℝ) * a) ≠ 0 := (Real.rpow_pos_of_pos ht_pos _).ne'
    calc ∏ k ∈ Finset.range t, Real.Gamma (a + (k : ℝ) / t)
        = ((t : ℝ) ^ ((t : ℝ) * a) *
            ∏ k ∈ Finset.range t, Real.Gamma (a + (k : ℝ) / t)) /
            (t : ℝ) ^ ((t : ℝ) * a) := by
          rw [mul_div_cancel_left₀ _ ht_pow_ne]
      _ = (2 * Real.pi) ^ (((t : ℝ) - 1) / 2) * (t : ℝ) ^ (1 / 2 : ℝ) *
            Real.Gamma ((t : ℝ) * a) / (t : ℝ) ^ ((t : ℝ) * a) := by rw [h1]
      _ = (2 * Real.pi) ^ (((t : ℝ) - 1) / 2) *
            ((t : ℝ) ^ (1 / 2 : ℝ) / (t : ℝ) ^ ((t : ℝ) * a)) *
            Real.Gamma ((t : ℝ) * a) := by ring
  rwa [← Real.rpow_sub ht_pos] at hdiv

/-! ### Hamura's $C(\alpha)$ factor, Stirling identity, boundedness, and limit -/

/-- Hamura's auxiliary factor $C(\alpha) = (t \alpha)^{t \alpha - 1 / 2} / (\Gamma(t \alpha)
e^{t \alpha})$ for $t \ge 1$ and $\alpha > 0$ (and $0$ otherwise). -/
def hamuraCFactor (t : ℕ) (α : ℝ) : ℝ :=
  if 1 ≤ t ∧ 0 < α then
    ((t : ℝ) * α) ^ ((t : ℝ) * α - 1 / 2) /
      (Real.Gamma ((t : ℝ) * α) * Real.exp ((t : ℝ) * α))
  else 0

/-- Definitional unfolding of `hamuraCFactor`. -/
theorem hamuraCFactor_def (t : ℕ) :
    hamuraCFactor t = fun α ↦
      if 1 ≤ t ∧ 0 < α then
        ((t : ℝ) * α) ^ ((t : ℝ) * α - 1 / 2) /
          (Real.Gamma ((t : ℝ) * α) * Real.exp ((t : ℝ) * α))
      else 0 :=
  (rfl)

/-- Pointwise evaluation of `hamuraCFactor`. -/
@[simp, grind =]
theorem hamuraCFactor_apply (t : ℕ) (α : ℝ) :
    hamuraCFactor t α =
      if 1 ≤ t ∧ 0 < α then
        ((t : ℝ) * α) ^ ((t : ℝ) * α - 1 / 2) /
          (Real.Gamma ((t : ℝ) * α) * Real.exp ((t : ℝ) * α))
      else 0 :=
  (rfl)

/-- `hamuraCFactor t α` vanishes outside `1 ≤ t ∧ 0 < α`. -/
theorem hamuraCFactor_of_not {t : ℕ} {α : ℝ} (h : ¬(1 ≤ t ∧ 0 < α)) :
    hamuraCFactor t α = 0 := by
  simp [h]

/-- `hamuraCFactor t α` is strictly positive whenever `1 ≤ t` and `0 < α`. -/
theorem hamuraCFactor_pos {t : ℕ} (ht : 1 ≤ t) {α : ℝ} (hα : 0 < α) :
    0 < hamuraCFactor t α := by
  have ht_pos : (0 : ℝ) < t := by exact_mod_cast ht
  have hz : 0 < (t : ℝ) * α := mul_pos ht_pos hα
  rw [hamuraCFactor_apply, ite_eq_left_iff.mpr fun hc ↦ (hc ⟨ht, hα⟩).elim]
  exact div_pos (Real.rpow_pos_of_pos hz _)
    (mul_pos (Real.Gamma_pos_of_pos hz) (Real.exp_pos _))

/-- `hamuraCFactor t α` is nonnegative everywhere. -/
theorem hamuraCFactor_nonneg (t : ℕ) (α : ℝ) : 0 ≤ hamuraCFactor t α := by
  by_cases h : 1 ≤ t ∧ 0 < α
  · exact (hamuraCFactor_pos h.1 h.2).le
  · simp [h]

/-- Exact expression of Hamura's $C(\alpha)$ factor in terms of `stirlingRatio`:
$C(\alpha) = S(t \alpha) / \sqrt{2 \pi}$. -/
theorem hamuraCFactor_eq_stirlingRatio_div_sqrt {t : ℕ} (ht : 1 ≤ t) {α : ℝ} (hα : 0 < α) :
    hamuraCFactor t α = stirlingRatio ((t : ℝ) * α) / Real.sqrt (2 * Real.pi) := by
  have ht_pos : (0 : ℝ) < t := by exact_mod_cast ht
  have hz : 0 < (t : ℝ) * α := mul_pos ht_pos hα
  rw [hamuraCFactor_apply, ite_eq_left_iff.mpr fun hc ↦ (hc ⟨ht, hα⟩).elim,
    stirlingRatio_eq_of_pos hz]
  have hsq : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  field_simp

/-- Borel measurability of `hamuraCFactor t` for every `t : ℕ`. -/
@[fun_prop]
theorem measurable_hamuraCFactor (t : ℕ) : Measurable (hamuraCFactor t) := by
  by_cases ht : 1 ≤ t
  · have heq : hamuraCFactor t = (Ioi (0 : ℝ)).indicator
        (fun α ↦ ((t : ℝ) * α) ^ ((t : ℝ) * α - 1 / 2) /
          (Real.Gamma ((t : ℝ) * α) * Real.exp ((t : ℝ) * α))) := by
      ext α
      by_cases hα : 0 < α <;> simp [ht, hα]
    rw [heq]
    have hmul : Measurable (fun α : ℝ ↦ (t : ℝ) * α) := measurable_const.mul measurable_id
    have hG : Measurable (fun α : ℝ ↦ Real.Gamma ((t : ℝ) * α)) := Real.measurable_Gamma.comp hmul
    refine Measurable.indicator (Measurable.div (hmul.pow (hmul.sub_const _))
      (hG.mul hmul.exp)) measurableSet_Ioi
  · have heq : hamuraCFactor t = fun _ ↦ 0 := by
      ext α; simp [ht]
    rw [heq]
    exact measurable_const

/-- Uniform positive upper bound on `hamuraCFactor t α` across all `t : ℕ` and `α : ℝ`,
obtained via `Real.exists_isMinOn_Gamma_Ioi` on $(0, 1/t]$ and
`exp_neg_two_div_le_stirlingRatio_le` on $[1/t, \infty)$. -/
theorem exists_pos_hamuraCFactor_le :
    ∃ B > 0, ∀ (t : ℕ) (α : ℝ), hamuraCFactor t α ≤ B := by
  obtain ⟨x_min, hx_mem, hx_min⟩ := Real.exists_isMinOn_Gamma_Ioi
  have hx_pos : 0 < x_min := zero_lt_one.trans hx_mem.1
  have hGmin_pos : 0 < Real.Gamma x_min := Real.Gamma_pos_of_pos hx_pos
  let B : ℝ := max (Real.Gamma x_min)⁻¹ (Real.exp 2 / Real.sqrt (2 * Real.pi))
  have hB_pos : 0 < B := lt_max_of_lt_left (inv_pos.mpr hGmin_pos)
  refine ⟨B, hB_pos, fun t α ↦ ?_⟩
  by_cases hcond : 1 ≤ t ∧ 0 < α
  · rcases hcond with ⟨ht, hα⟩
    have ht_pos : (0 : ℝ) < t := by exact_mod_cast ht
    have hz_pos : 0 < (t : ℝ) * α := mul_pos ht_pos hα
    by_cases hz1 : (t : ℝ) * α ≤ 1
    · have hrec : Real.Gamma ((t : ℝ) * α + 1) = ((t : ℝ) * α) * Real.Gamma ((t : ℝ) * α) :=
        Real.Gamma_add_one hz_pos.ne'
      have hG_eq : Real.Gamma ((t : ℝ) * α) = Real.Gamma ((t : ℝ) * α + 1) / ((t : ℝ) * α) := by
        rw [hrec, mul_div_cancel_left₀ _ hz_pos.ne']
      have hpow_le : ((t : ℝ) * α) ^ ((t : ℝ) * α + 1 / 2) ≤ 1 :=
        Real.rpow_le_one hz_pos.le hz1 (by positivity)
      have hG_ge : Real.Gamma x_min ≤ Real.Gamma ((t : ℝ) * α + 1) :=
        hx_min (add_pos hz_pos zero_lt_one)
      have hexp_ge : 1 ≤ Real.exp ((t : ℝ) * α) := Real.one_le_exp hz_pos.le
      have hden_ge : Real.Gamma x_min ≤ Real.Gamma ((t : ℝ) * α + 1) * Real.exp ((t : ℝ) * α) := by
        nlinarith [hGmin_pos, hexp_ge]
      have hC_eq : hamuraCFactor t α =
          ((t : ℝ) * α) ^ ((t : ℝ) * α + 1 / 2) /
            (Real.Gamma ((t : ℝ) * α + 1) * Real.exp ((t : ℝ) * α)) := by
        rw [hamuraCFactor_apply, ite_eq_left_iff.mpr fun hc ↦ (hc ⟨ht, hα⟩).elim, hG_eq]
        have hpow_eq : ((t : ℝ) * α) ^ ((t : ℝ) * α + 1 / 2) =
            ((t : ℝ) * α) ^ ((t : ℝ) * α - 1 / 2) * ((t : ℝ) * α) := by
          rw [show (t : ℝ) * α + 1 / 2 = ((t : ℝ) * α - 1 / 2) + 1 by ring,
            Real.rpow_add_one hz_pos.ne']
        rw [hpow_eq]
        have hG1_ne : Real.Gamma ((t : ℝ) * α + 1) ≠ 0 :=
          (Real.Gamma_pos_of_pos (by positivity)).ne'
        have hexp_ne : Real.exp ((t : ℝ) * α) ≠ 0 := (Real.exp_pos _).ne'
        field_simp [hz_pos.ne']
      rw [hC_eq]
      calc ((t : ℝ) * α) ^ ((t : ℝ) * α + 1 / 2) /
              (Real.Gamma ((t : ℝ) * α + 1) * Real.exp ((t : ℝ) * α))
          ≤ 1 / Real.Gamma x_min :=
            div_le_div₀ zero_le_one hpow_le hGmin_pos hden_ge
        _ = (Real.Gamma x_min)⁻¹ := one_div _
        _ ≤ B := le_max_left _ _
    · have hz_ge : 1 ≤ (t : ℝ) * α := (lt_of_not_ge hz1).le
      have hst : stirlingRatio ((t : ℝ) * α) ≤ Real.exp (2 / ((t : ℝ) * α)) :=
        (exp_neg_two_div_le_stirlingRatio_le hz_pos).2
      have h2div : 2 / ((t : ℝ) * α) ≤ 2 := by
        rw [div_le_iff₀ hz_pos]; linarith
      rw [hamuraCFactor_eq_stirlingRatio_div_sqrt ht hα]
      calc stirlingRatio ((t : ℝ) * α) / Real.sqrt (2 * Real.pi)
          ≤ Real.exp (2 / ((t : ℝ) * α)) / Real.sqrt (2 * Real.pi) :=
            div_le_div_of_nonneg_right hst (Real.sqrt_nonneg _)
        _ ≤ Real.exp 2 / Real.sqrt (2 * Real.pi) :=
            div_le_div_of_nonneg_right (Real.exp_le_exp.mpr h2div) (Real.sqrt_nonneg _)
        _ ≤ B := le_max_right _ _
  · rw [hamuraCFactor_of_not hcond]
    exact hB_pos.le

/-- Uniform boundedness of `hamuraCFactor t` on $(0, \infty)$. -/
theorem hamuraCFactor_bounded_Ioi (t : ℕ) :
    ∃ B > 0, ∀ α > 0, hamuraCFactor t α ≤ B := by
  obtain ⟨B, hB, hle⟩ := exists_pos_hamuraCFactor_le
  exact ⟨B, hB, fun α _ ↦ hle t α⟩

/-- Asymptotic limit of Hamura's factor: $\lim_{\alpha \to \infty} C(\alpha) = (2 \pi)^{-1 / 2}$. -/
theorem tendsto_hamuraCFactor_atTop {t : ℕ} (ht : 1 ≤ t) :
    Tendsto (hamuraCFactor t) atTop (𝓝 (Real.sqrt (2 * Real.pi))⁻¹) := by
  have ht_pos : (0 : ℝ) < t := by exact_mod_cast ht
  have hS : Tendsto (fun α : ℝ ↦ stirlingRatio ((t : ℝ) * α) / Real.sqrt (2 * Real.pi))
      atTop (𝓝 (Real.sqrt (2 * Real.pi))⁻¹) := by
    have h1 := (tendsto_stirlingRatio_atTop.comp
      (tendsto_id.const_mul_atTop ht_pos)).div_const (Real.sqrt (2 * Real.pi))
    simpa only [Function.comp_def, id_eq, one_div] using h1
  refine hS.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with α hα
  exact (hamuraCFactor_eq_stirlingRatio_div_sqrt ht hα).symm

end Papers.arxiv_2501_13879
