module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Offer Kopelevitch, "The Ginibre Ensemble
   Conditioned on an Overcrowding Event", arXiv:2511.12654, https://arxiv.org/abs/2511.12654.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_12654.BulkRegionsKernel

/-!
# Exterior Kernel Mode-by-Mode Comparison (`K^{J₀}` vs `K_N`)

This module formalizes the exterior kernel comparison bound
`outerSubsetKernel_ground_sub_ginibreKernel_le` for Section 4 (`Ginibre regions`, Part 2) of
Offer Kopelevitch, *The Ginibre Ensemble Conditioned on an Overcrowding Event*
(`arXiv:2511.12654`), proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).
-/

open MeasureTheory Set
open scoped BigOperators ENNReal Pointwise Real Topology

namespace Papers.arxiv_2511_12654

public section

private lemma prod_ginibreBasis_norm {N j : ℕ} (z w : ℂ) :
    ‖ginibreBasis N j z‖ * ‖ginibreBasis N j w‖ =
      ((N : ℝ) / Real.pi) * (((N : ℝ) * (‖z‖ * ‖w‖)) ^ j / (j.factorial : ℝ)) *
        Real.exp (-((N : ℝ) / 2) * (‖z‖ ^ 2 + ‖w‖ ^ 2)) := by
  refine (sq_eq_sq₀ (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (by positivity)).mp ?_
  rw [mul_pow, norm_sq_ginibreBasis, norm_sq_ginibreBasis]
  have hexp : Real.exp (-(N : ℝ) * ‖z‖ ^ 2) * Real.exp (-(N : ℝ) * ‖w‖ ^ 2) =
      Real.exp ((2 : ℕ) * (-((N : ℝ) / 2) * (‖z‖ ^ 2 + ‖w‖ ^ 2))) := by
    rw [← Real.exp_add]; congr 1; push_cast; ring
  calc ((N : ℝ) / Real.pi * (((N : ℝ) * ‖z‖ ^ 2) ^ j / (j.factorial : ℝ) *
          Real.exp (-(N : ℝ) * ‖z‖ ^ 2))) *
        ((N : ℝ) / Real.pi * (((N : ℝ) * ‖w‖ ^ 2) ^ j / (j.factorial : ℝ) *
          Real.exp (-(N : ℝ) * ‖w‖ ^ 2)))
      = ((N : ℝ) ^ 2 / Real.pi ^ 2) *
          (((N : ℝ) ^ (2 * j) * (‖z‖ ^ (2 * j) * ‖w‖ ^ (2 * j))) / (j.factorial : ℝ) ^ 2) *
          (Real.exp (-(N : ℝ) * ‖z‖ ^ 2) * Real.exp (-(N : ℝ) * ‖w‖ ^ 2)) := by
        simp only [mul_pow, ← pow_mul]; ring
    _ = _ := by
        rw [hexp, Real.exp_nat_mul]
        simp only [mul_pow, div_pow, ← pow_mul, mul_comm j 2]

private lemma regularizedUpperGamma_mono_nat_loc {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) {z : ℝ}
    (hz : 0 < z) :
    Real.regularizedUpperGamma a z ≤ Real.regularizedUpperGamma b z := by
  induction hab with
  | refl => exact le_rfl
  | @step m hm ih => exact ih.trans (incomplete_gamma_monotone (ha.trans hm) hz).le

private lemma ceil_add_le_nat {x : ℝ} {k N : ℕ} (h : Nat.ceil x + k ≤ N) : x ≤ (N : ℝ) :=
  (Nat.le_ceil x).trans (Nat.cast_le.mpr (by omega))

private lemma sub_one_sub_log_pos_loc {x : ℝ} (hx : 0 < x) (hx1 : x ≠ 1) :
    0 < x - 1 - Real.log x := by
  have hlt := Real.add_one_lt_exp (Real.log_ne_zero.mpr ⟨hx.ne', hx1, by linarith⟩)
  rw [Real.exp_log hx] at hlt; linarith

private lemma pow_mul_exp_neg_antitone {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) {j : ℕ}
    (hj : (j : ℝ) ≤ a) : b ^ j * Real.exp (-b) ≤ a ^ j * Real.exp (-a) := by
  have hb : 0 < b := ha.trans_le hab
  have h1 : b / a ≤ Real.exp ((b - a) / a) := by
    rw [show b / a = 1 + (b - a) / a by field_simp [ha.ne']; ring, add_comm]
    exact Real.add_one_le_exp _
  have h2 : (b / a) ^ j ≤ Real.exp ((j : ℝ) * ((b - a) / a)) :=
    (pow_le_pow_left₀ (div_nonneg hb.le ha.le) h1 j).trans_eq (Real.exp_nat_mul _ j).symm
  have h3 : (j : ℝ) * ((b - a) / a) ≤ b - a := by
    rw [mul_div_assoc', div_le_iff₀ ha]
    exact (mul_le_mul_of_nonneg_right hj (sub_nonneg.mpr hab)).trans_eq (mul_comm _ _)
  have h4 : b ^ j ≤ a ^ j * Real.exp (b - a) := by
    have h23 := h2.trans (Real.exp_le_exp.mpr h3)
    rw [div_pow] at h23; exact ((div_le_iff₀ (pow_pos ha j)).mp h23).trans_eq (mul_comm _ _)
  calc b ^ j * Real.exp (-b) ≤ (a ^ j * Real.exp (b - a)) * Real.exp (-b) :=
        mul_le_mul_of_nonneg_right h4 (Real.exp_nonneg _)
    _ = a ^ j * Real.exp (-a) := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring

private lemma norm_inv_sub_one_le {Q : ℝ} (hQ0 : 0 < Q) (hQ1 : Q ≤ 1) :
    ‖Complex.ofReal (Q⁻¹ - 1)‖ ≤ Q⁻¹ := by
  rw [Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr ((one_le_inv₀ hQ0).mpr hQ1))]
  linarith

private lemma sum_norm_prod_ginibreBasis_le {N : ℕ} (S : Finset ℕ) (hS : ∀ j ∈ S, j < N)
    (z w : ℂ) :
    ∑ j ∈ S, ‖ginibreBasis N j z‖ * ‖ginibreBasis N j w‖ ≤ (N : ℝ) / Real.pi := by
  let S_fin : Finset (Fin N) := Finset.univ.filter (fun j : Fin N ↦ j.1 ∈ S)
  have hS_sum : ∑ j ∈ S, ‖ginibreBasis N j z‖ * ‖ginibreBasis N j w‖ =
      ∑ j ∈ S_fin, ‖ginibreBasis N j.1 z‖ * ‖ginibreBasis N j.1 w‖ := by
    symm
    exact Finset.sum_nbij (fun j : Fin N ↦ j.1) (fun _ hj ↦ (Finset.mem_filter.mp hj).2)
      (fun _ _ _ _ h ↦ Fin.ext h)
      (fun j hj ↦ ⟨⟨j, hS j hj⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩, rfl⟩)
      (fun _ _ ↦ rfl)
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq S_fin
    (fun j ↦ ‖ginibreBasis N j.1 z‖) (fun j ↦ ‖ginibreBasis N j.1 w‖)
  have hprod_le : (∑ j ∈ S_fin, ‖ginibreBasis N j.1 z‖ ^ 2) *
      (∑ j ∈ S_fin, ‖ginibreBasis N j.1 w‖ ^ 2) ≤ ((N : ℝ) / Real.pi) ^ 2 := by
    rw [sq]
    exact mul_le_mul (sum_norm_sq_ginibreBasis_le S_fin z) (sum_norm_sq_ginibreBasis_le S_fin w)
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (by positivity)
  rw [hS_sum]
  exact (Real.le_sqrt_of_sq_le (hcs.trans hprod_le)).trans_eq
    (Real.sqrt_sq (div_nonneg (Nat.cast_nonneg N) Real.pi_nonneg))

private lemma outer_zone1_term_bound {R ε : ℝ} (hR0 : 0 < R) (hε : 0 < ε)
    {N j : ℕ} (hN : 0 < N) (hj : (j : ℝ) ≤ (N : ℝ) * R ^ 2)
    {z w : ℂ} (hz : R + ε < ‖z‖) (hw : R + ε < ‖w‖) :
    let η₂ : ℝ := (1 + ε / R) ^ 2 - 1 - 2 * Real.log (1 + ε / R)
    ‖Complex.ofReal ((Real.regularizedUpperGamma ((j : ℝ) + 1) ((N : ℝ) * R ^ 2))⁻¹ - 1) *
        (ginibreBasis N j z * starRingEnd ℂ (ginibreBasis N j w))‖ ≤
      ((N : ℝ) / Real.pi) * Real.exp (-(R ^ 2 * η₂) * (N : ℝ)) := by
  intro η₂
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hR2 : 0 < R ^ 2 := sq_pos_of_pos hR0
  have hNR2_pos : 0 < (N : ℝ) * R ^ 2 := mul_pos hN_pos hR2
  let Q : ℝ := Real.regularizedUpperGamma ((j : ℝ) + 1) ((N : ℝ) * R ^ 2)
  have hQ_pos : 0 < Q := Real.regularizedUpperGamma_pos (by positivity) _
  have hnorm_fac : ‖Complex.ofReal (Q⁻¹ - 1)‖ ≤ Q⁻¹ :=
    norm_inv_sub_one_le hQ_pos (Real.regularizedUpperGamma_le_one _ _)
  have hQ_ge :
      Real.exp (-((N : ℝ) * R ^ 2)) * (((N : ℝ) * R ^ 2) ^ j / (j.factorial : ℝ)) ≤ Q := by
    have hser := series_rep_of_incomplete (n := j + 1) (by omega) hNR2_pos
    rw [show Q = Real.regularizedUpperGamma ((j + 1 : ℕ) : ℝ) ((N : ℝ) * R ^ 2) by
      dsimp [Q]; push_cast; rfl, hser]
    exact mul_le_mul_of_nonneg_left
      (Finset.single_le_sum (f := fun k ↦ ((N : ℝ) * R ^ 2) ^ k / (k.factorial : ℝ))
        (fun _ _ ↦ by positivity) (Finset.mem_range.mpr (Nat.lt_succ_self j))) (Real.exp_nonneg _)
  have hinvQ_le :
      Q⁻¹ ≤ Real.exp ((N : ℝ) * R ^ 2) * (j.factorial : ℝ) / ((N : ℝ) * R ^ 2) ^ j := by
    refine (inv_anti₀ (by positivity) hQ_ge).trans_eq ?_
    rw [mul_inv, ← Real.exp_neg, neg_neg, inv_div]; ring
  have hfac_ne : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
  let u : ℝ := ‖z‖ / R
  let v : ℝ := ‖w‖ / R
  have ha_gt : 1 < 1 + ε / R := by linarith [div_pos hε hR0]
  have hu_gt : 1 + ε / R < u := by
    dsimp [u]; rw [lt_div_iff₀ hR0]
    linarith [show (1 + ε / R) * R = R + ε by field_simp [hR0.ne']]
  have hv_gt : 1 + ε / R < v := by
    dsimp [v]; rw [lt_div_iff₀ hR0]
    linarith [show (1 + ε / R) * R = R + ε by field_simp [hR0.ne']]
  have hu1 : 1 < u := ha_gt.trans hu_gt
  have hv1 : 1 < v := ha_gt.trans hv_gt
  have huv_pow : (u * v) ^ j ≤ Real.exp ((N : ℝ) * R ^ 2 * Real.log (u * v)) := by
    rw [← Real.rpow_natCast (u * v) j, Real.rpow_def_of_pos (by positivity)]
    exact Real.exp_le_exp.mpr ((mul_le_mul_of_nonneg_right hj
      (Real.log_nonneg (one_le_mul_of_one_le_of_one_le hu1.le hv1.le))).trans_eq' (mul_comm _ _))
  have hquad_mono : ∀ {t : ℝ}, 1 + ε / R < t → η₂ ≤ t ^ 2 - 1 - 2 * Real.log t := by
    intro t ht
    let a : ℝ := 1 + ε / R
    let b : ℝ := t / a
    have ha_pos : 0 < a := zero_lt_one.trans ha_gt
    have hb_gt : 1 < b := (one_lt_div ha_pos).mpr ht
    have ht_eq : t = a * b := by dsimp [b]; field_simp [ha_pos.ne']
    have hlog_t : Real.log t = Real.log a + Real.log b := by
      rw [ht_eq, Real.log_mul ha_pos.ne' (zero_lt_one.trans hb_gt).ne']
    have hlog_b2 : 2 * Real.log b ≤ b ^ 2 - 1 := by
      have h := Real.log_le_sub_one_of_pos (by positivity : 0 < b ^ 2)
      rw [Real.log_pow] at h; push_cast at h; linarith
    have h1 : 0 ≤ (a ^ 2 - 1) * (b ^ 2 - 1) := by
      have ha2 : 1 ≤ a ^ 2 := by nlinarith
      have hb2 : 1 ≤ b ^ 2 := by nlinarith
      nlinarith
    have hcalc : t ^ 2 - 1 - 2 * Real.log t - η₂ =
        (a ^ 2 - 1) * (b ^ 2 - 1) + (b ^ 2 - 1 - 2 * Real.log b) := by
      dsimp [η₂, a]; rw [hlog_t, ht_eq]; ring
    linarith
  have hexp_main : Real.exp ((N : ℝ) * R ^ 2 * Real.log (u * v)) *
      (Real.exp ((N : ℝ) * R ^ 2) * Real.exp (-((N : ℝ) / 2) * (‖z‖ ^ 2 + ‖w‖ ^ 2))) ≤
      Real.exp (-(R ^ 2 * η₂) * (N : ℝ)) := by
    rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
    have hzw : ‖z‖ ^ 2 + ‖w‖ ^ 2 = R ^ 2 * (u ^ 2 + v ^ 2) := by
      dsimp [u, v]; field_simp [hR0.ne']
    have hlog_uv : Real.log (u * v) = Real.log u + Real.log v :=
      Real.log_mul (zero_lt_one.trans hu1).ne' (zero_lt_one.trans hv1).ne'
    have hu_bd := hquad_mono hu_gt
    have hv_bd := hquad_mono hv_gt
    rw [hzw, hlog_uv, show (N : ℝ) * R ^ 2 * (Real.log u + Real.log v) +
        ((N : ℝ) * R ^ 2 + -((N : ℝ) / 2) * (R ^ 2 * (u ^ 2 + v ^ 2))) =
      -((N : ℝ) * R ^ 2 / 2) *
        ((u ^ 2 - 1 - 2 * Real.log u) + (v ^ 2 - 1 - 2 * Real.log v)) by ring]
    nlinarith [mul_nonneg hN_pos.le hR2.le]
  have halg : (Real.exp ((N : ℝ) * R ^ 2) * (j.factorial : ℝ) / ((N : ℝ) * R ^ 2) ^ j) *
      (((N : ℝ) / Real.pi) * (((N : ℝ) * (‖z‖ * ‖w‖)) ^ j / (j.factorial : ℝ)) *
        Real.exp (-((N : ℝ) / 2) * (‖z‖ ^ 2 + ‖w‖ ^ 2))) =
      ((N : ℝ) / Real.pi) * ((u * v) ^ j * (Real.exp ((N : ℝ) * R ^ 2) *
        Real.exp (-((N : ℝ) / 2) * (‖z‖ ^ 2 + ‖w‖ ^ 2)))) := by
    have hpow_uv : (u * v) ^ j = (‖z‖ * ‖w‖) ^ j / (R ^ 2) ^ j := by
      dsimp [u, v]
      rw [mul_pow, div_pow, div_pow, div_mul_div_comm, ← mul_pow, ← sq, ← pow_mul, mul_comm j 2,
        pow_mul]
    rw [hpow_uv, mul_pow, mul_pow]; field_simp [hN_pos.ne', hR0.ne', hfac_ne]
  rw [norm_mul, norm_mul, starRingEnd_apply, norm_star, prod_ginibreBasis_norm]
  calc ‖Complex.ofReal (Q⁻¹ - 1)‖ * (((N : ℝ) / Real.pi) *
        (((N : ℝ) * (‖z‖ * ‖w‖)) ^ j / (j.factorial : ℝ)) *
          Real.exp (-((N : ℝ) / 2) * (‖z‖ ^ 2 + ‖w‖ ^ 2)))
      ≤ (Real.exp ((N : ℝ) * R ^ 2) * (j.factorial : ℝ) / ((N : ℝ) * R ^ 2) ^ j) *
          (((N : ℝ) / Real.pi) * (((N : ℝ) * (‖z‖ * ‖w‖)) ^ j / (j.factorial : ℝ)) *
            Real.exp (-((N : ℝ) / 2) * (‖z‖ ^ 2 + ‖w‖ ^ 2))) :=
        mul_le_mul_of_nonneg_right (hnorm_fac.trans hinvQ_le) (by positivity)
    _ = ((N : ℝ) / Real.pi) * ((u * v) ^ j * (Real.exp ((N : ℝ) * R ^ 2) *
          Real.exp (-((N : ℝ) / 2) * (‖z‖ ^ 2 + ‖w‖ ^ 2)))) := halg
    _ ≤ ((N : ℝ) / Real.pi) * (Real.exp ((N : ℝ) * R ^ 2 * Real.log (u * v)) *
          (Real.exp ((N : ℝ) * R ^ 2) *
            Real.exp (-((N : ℝ) / 2) * (‖z‖ ^ 2 + ‖w‖ ^ 2)))) := by gcongr
    _ ≤ ((N : ℝ) / Real.pi) * Real.exp (-(R ^ 2 * η₂) * (N : ℝ)) := by gcongr

private lemma outer_zone2_basis_sq_le {R ε r_mid : ℝ} (hr0 : 0 < r_mid)
    (hr_lt : r_mid < (R + ε) ^ 2) {N j : ℕ} (hN : 0 < N) (hj : (j : ℝ) ≤ (N : ℝ) * r_mid)
    {x : ℂ} (hx : R + ε < ‖x‖) (hRε : 0 < R + ε) :
    let ψ_m : ℝ := (R + ε) ^ 2 / r_mid - 1 - Real.log ((R + ε) ^ 2 / r_mid)
    ‖ginibreBasis N j x‖ ^ 2 ≤ ((N : ℝ) / Real.pi) * Real.exp (-(r_mid * ψ_m) * (N : ℝ)) := by
  intro ψ_m
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hmono_x := pow_mul_exp_neg_antitone (by positivity : 0 < (N : ℝ) * (R + ε) ^ 2)
    (by gcongr : (N : ℝ) * (R + ε) ^ 2 ≤ (N : ℝ) * ‖x‖ ^ 2)
    (hj.trans (mul_le_mul_of_nonneg_left hr_lt.le hN_pos.le))
  let u : ℝ := (R + ε) ^ 2 / r_mid
  have hu_gt : 1 < u := (one_lt_div hr0).mpr hr_lt
  have hu_pow : u ^ j ≤ Real.exp ((N : ℝ) * r_mid * Real.log u) := by
    rw [← Real.rpow_natCast u j, Real.rpow_def_of_pos (zero_lt_one.trans hu_gt), Real.exp_le_exp]
    exact (mul_le_mul_of_nonneg_left hj (Real.log_pos hu_gt).le).trans_eq (by ring)
  have hfac_exp := Real.pow_div_factorial_le_exp ((N : ℝ) * r_mid) (by positivity) j
  have hsplit : ((N : ℝ) * (R + ε) ^ 2) ^ j = u ^ j * ((N : ℝ) * r_mid) ^ j := by
    rw [← mul_pow]; congr 1; dsimp [u]; field_simp [hr0.ne']
  rw [norm_sq_ginibreBasis, show -(N : ℝ) * ‖x‖ ^ 2 = -((N : ℝ) * ‖x‖ ^ 2) by ring]
  calc ((N : ℝ) / Real.pi) *
        ((((N : ℝ) * ‖x‖ ^ 2) ^ j / (j.factorial : ℝ)) * Real.exp (-((N : ℝ) * ‖x‖ ^ 2)))
      = ((N : ℝ) / Real.pi) / (j.factorial : ℝ) *
          (((N : ℝ) * ‖x‖ ^ 2) ^ j * Real.exp (-((N : ℝ) * ‖x‖ ^ 2))) := by ring
    _ ≤ ((N : ℝ) / Real.pi) / (j.factorial : ℝ) *
          (((N : ℝ) * (R + ε) ^ 2) ^ j * Real.exp (-((N : ℝ) * (R + ε) ^ 2))) := by gcongr
    _ = ((N : ℝ) / Real.pi) * Real.exp (-((N : ℝ) * (R + ε) ^ 2)) * u ^ j *
          (((N : ℝ) * r_mid) ^ j / (j.factorial : ℝ)) := by rw [hsplit]; ring
    _ ≤ ((N : ℝ) / Real.pi) * Real.exp (-((N : ℝ) * (R + ε) ^ 2)) *
          Real.exp ((N : ℝ) * r_mid * Real.log u) * Real.exp ((N : ℝ) * r_mid) := by gcongr
    _ = ((N : ℝ) / Real.pi) * Real.exp (-(r_mid * ψ_m) * (N : ℝ)) := by
          rw [mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add]
          congr 2; dsimp [ψ_m, u]; field_simp [hr0.ne']; ring

private lemma outer_zone2_term_bound {R ε r_mid : ℝ} (hR0 : 0 < R) (hR1 : R < 1)
    (hr0 : 0 < r_mid) (hr_lt : r_mid < (R + ε) ^ 2) (hRε : 0 < R + ε)
    {N j : ℕ} (hN : 0 < N) (hNR2 : 1 ≤ (N : ℝ) * R ^ 2)
    (hj_gt : Nat.floor ((N : ℝ) * R ^ 2) < j) (hj_le : j ≤ Nat.floor ((N : ℝ) * r_mid))
    {z w : ℂ} (hz : R + ε < ‖z‖) (hw : R + ε < ‖w‖) :
    let ψ_m : ℝ := (R + ε) ^ 2 / r_mid - 1 - Real.log ((R + ε) ^ 2 / r_mid)
    ‖Complex.ofReal ((Real.regularizedUpperGamma ((j : ℝ) + 1) ((N : ℝ) * R ^ 2))⁻¹ - 1) *
        (ginibreBasis N j z * starRingEnd ℂ (ginibreBasis N j w))‖ ≤
      (Real.sqrt (2 * Real.pi) * Real.exp 2 / Real.pi) * (N : ℝ) ^ 2 *
        Real.exp (-(r_mid * ψ_m) * (N : ℝ)) := by
  intro ψ_m
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hNR2_pos : 0 < (N : ℝ) * R ^ 2 := by positivity
  have hQ_floor := regularizedUpperGamma_floor_ge hR0 hR1.le hNR2
  let Q : ℝ := Real.regularizedUpperGamma ((j : ℝ) + 1) ((N : ℝ) * R ^ 2)
  have hQ_pos : 0 < Q := Real.regularizedUpperGamma_pos (by positivity) _
  have hQ_ge : Real.exp (-2) / (Real.sqrt (2 * Real.pi) * Real.sqrt (N : ℝ)) ≤ Q := by
    refine hQ_floor.trans ?_
    rw [show Q = Real.regularizedUpperGamma ((j + 1 : ℕ) : ℝ) ((N : ℝ) * R ^ 2) by
      dsimp [Q]; push_cast; rfl]
    exact regularizedUpperGamma_mono_nat_loc (by omega) (by omega) hNR2_pos
  have hinvQ_le : Q⁻¹ ≤ Real.sqrt (2 * Real.pi) * Real.exp 2 * (N : ℝ) := by
    have h1N : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.mpr hN
    have hsqrt_le : Real.sqrt (N : ℝ) ≤ (N : ℝ) :=
      Real.sqrt_le_iff.mpr ⟨hN_pos.le, by nlinarith⟩
    calc Q⁻¹ ≤ (Real.exp (-2) / (Real.sqrt (2 * Real.pi) * Real.sqrt (N : ℝ)))⁻¹ :=
          inv_anti₀ (by positivity) hQ_ge
      _ = Real.sqrt (2 * Real.pi) * Real.exp 2 * Real.sqrt (N : ℝ) := by
          rw [inv_div, Real.exp_neg]; field_simp [(Real.exp_pos 2).ne']
      _ ≤ Real.sqrt (2 * Real.pi) * Real.exp 2 * (N : ℝ) := by gcongr
  have hnorm_fac := norm_inv_sub_one_le hQ_pos (Real.regularizedUpperGamma_le_one _ _)
  have hj_rmid : (j : ℝ) ≤ (N : ℝ) * r_mid :=
    (Nat.cast_le.mpr hj_le).trans (Nat.floor_le (by positivity))
  have hzw_sq : (‖ginibreBasis N j z‖ * ‖ginibreBasis N j w‖) ^ 2 ≤
      (((N : ℝ) / Real.pi) * Real.exp (-(r_mid * ψ_m) * (N : ℝ))) ^ 2 := by
    rw [mul_pow]
    conv_rhs => rw [sq]
    exact mul_le_mul
      (outer_zone2_basis_sq_le hr0 hr_lt hN hj_rmid hz hRε)
      (outer_zone2_basis_sq_le hr0 hr_lt hN hj_rmid hw hRε)
      (sq_nonneg _) (mul_nonneg (div_nonneg hN_pos.le Real.pi_nonneg) (Real.exp_nonneg _))
  have hzw_prod : ‖ginibreBasis N j z‖ * ‖ginibreBasis N j w‖ ≤
      ((N : ℝ) / Real.pi) * Real.exp (-(r_mid * ψ_m) * (N : ℝ)) :=
    le_of_pow_le_pow_left₀ (by norm_num) (by positivity) hzw_sq
  rw [norm_mul, norm_mul, starRingEnd_apply, norm_star]
  exact (mul_le_mul (hnorm_fac.trans hinvQ_le) hzw_prod (by positivity) (by positivity)).trans_eq
    (by ring)

private lemma outer_zone3_Q_tail {R r_mid : ℝ} (hR0 : 0 < R) (_hR1 : R < 1)
    (hR2_lt : R ^ 2 < r_mid) (hr_lt1 : r_mid < 1) :
    ∃ C_l > 0, ∃ η₃ > 0, ∃ N₃ : ℕ, ∀ N ≥ N₃,
      ∀ j ∈ Finset.range N, Nat.floor ((N : ℝ) * r_mid) < j →
        1 - Real.regularizedUpperGamma ((j : ℝ) + 1) ((N : ℝ) * R ^ 2) ≤
          C_l * Real.exp (-η₃ * (N : ℝ)) := by
  have hR2_pos : 0 < R ^ 2 := sq_pos_of_pos hR0
  have hr_pos : 0 < r_mid := hR2_pos.trans hR2_lt
  obtain ⟨C_low, hC_low, A₀, hA₀, hasymp⟩ :=
    incomplete_gamma_lower_asymp hR2_pos (by nlinarith : R ^ 2 < 1)
  let lam_max : ℝ := R ^ 2 / r_mid
  have hlam_max_pos : 0 < lam_max := div_pos hR2_pos hr_pos
  have hlam_max_lt1 : lam_max < 1 := (div_lt_one hr_pos).mpr hR2_lt
  let ψ_low : ℝ := lam_max - 1 - Real.log lam_max
  have hψ_low : 0 < ψ_low := sub_one_sub_log_pos_loc hlam_max_pos hlam_max_lt1.ne
  let C_l : ℝ := 1 + 2 * C_low
  let η₃ : ℝ := r_mid * ψ_low
  let N_A : ℕ := Nat.ceil (A₀ / r_mid) + 1
  let N_sq : ℕ := Nat.ceil (1 / ((1 - lam_max) ^ 2 * r_mid)) + 1
  refine ⟨C_l, by positivity, η₃, mul_pos hr_pos hψ_low, max N_A N_sq, fun N hN j hj hj_gt ↦ ?_⟩
  have hNA : N_A ≤ N := (le_max_left _ _).trans hN
  have hNsq : N_sq ≤ N := (le_max_right _ _).trans hN
  have hj_lt_N : j < N := Finset.mem_range.mp hj
  let a : ℝ := (j : ℝ) + 1
  have ha_ge_Nr : (N : ℝ) * r_mid ≤ a := by
    have h1 : (N : ℝ) * r_mid < (Nat.floor ((N : ℝ) * r_mid) + 1 : ℝ) := Nat.lt_floor_add_one _
    have h2 : ((Nat.floor ((N : ℝ) * r_mid) + 1 : ℕ) : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr hj_gt
    push_cast at h2; dsimp [a]; linarith
  have ha_le_N : a ≤ (N : ℝ) := by dsimp [a]; exact_mod_cast (by omega : j + 1 ≤ N)
  have ha_ge_A₀ : A₀ ≤ a :=
    ((div_le_iff₀ hr_pos).mp (ceil_add_le_nat (by dsimp [N_A] at hNA; omega))).trans ha_ge_Nr
  have ha_ge1 : 1 ≤ a := hA₀.trans ha_ge_A₀
  have ha_pos : 0 < a := zero_lt_one.trans_le ha_ge1
  let lam : ℝ := (N : ℝ) * R ^ 2 / a
  have hlam_ge : R ^ 2 ≤ lam := by
    dsimp [lam]; rw [le_div_iff₀ ha_pos]; linarith [mul_le_mul_of_nonneg_right ha_le_N hR2_pos.le]
  have hlam_le_max : lam ≤ lam_max := by
    dsimp [lam, lam_max]; rw [div_le_div_iff₀ ha_pos hr_pos]
    exact (mul_le_mul_of_nonneg_left ha_ge_Nr hR2_pos.le).trans_eq' (by ring)
  have hlam_pos : 0 < lam := hR2_pos.trans_le hlam_ge
  have hlam_lt1 : lam < 1 := hlam_le_max.trans_lt hlam_max_lt1
  have hprod : 1 ≤ (1 - lam) * Real.sqrt a := by
    have h1 : 1 / ((1 - lam_max) ^ 2 * r_mid) ≤ (N : ℝ) :=
      ceil_add_le_nat (by dsimp [N_sq] at hNsq; omega)
    have h2 : 1 ≤ (1 - lam_max) ^ 2 * ((N : ℝ) * r_mid) := by
      linarith [(div_le_iff₀ (by positivity : 0 < (1 - lam_max) ^ 2 * r_mid)).mp h1]
    have hsq : 1 ≤ ((1 - lam) * Real.sqrt a) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt ha_pos.le]
      have hsub : 1 - lam_max ≤ 1 - lam := by linarith
      exact h2.trans (mul_le_mul (pow_le_pow_left₀ (sub_pos.mpr hlam_max_lt1).le hsub 2)
        ha_ge_Nr (by positivity) (by positivity))
    nlinarith [mul_nonneg (sub_pos.mpr hlam_lt1).le (Real.sqrt_nonneg a)]
  have hQ_bd := hasymp ha_ge_A₀ ⟨hlam_pos, hlam_lt1⟩ hlam_ge hprod
  rw [show lam * a = (N : ℝ) * R ^ 2 from div_mul_cancel₀ _ ha_pos.ne'] at hQ_bd
  have hden_ge1 : 1 ≤ Real.sqrt (2 * Real.pi) * (1 - lam) * Real.sqrt a := by
    have h2pi : 1 ≤ Real.sqrt (2 * Real.pi) := Real.one_le_sqrt.mpr (by linarith [Real.two_le_pi])
    nlinarith [mul_le_mul h2pi hprod zero_le_one (by positivity)]
  have hη_le2 : 1 / a + 1 / (a * (1 - lam) ^ 2) ≤ 2 := by
    have h1 : 1 / a ≤ 1 := (div_le_one ha_pos).mpr ha_ge1
    have h2 : 1 ≤ a * (1 - lam) ^ 2 := by
      have hsq : 1 ≤ ((1 - lam) * Real.sqrt a) ^ 2 := by nlinarith
      rw [mul_pow, Real.sq_sqrt ha_pos.le] at hsq; linarith
    linarith [(div_le_one (by positivity : 0 < a * (1 - lam) ^ 2)).mpr h2]
  have hψ_mono : ψ_low ≤ lam - 1 - Real.log lam := by
    have hlog1 := Real.log_le_sub_one_of_pos (div_pos hlam_pos hlam_max_pos)
    rw [Real.log_div hlam_pos.ne' hlam_max_pos.ne'] at hlog1
    have hdiv_ge : lam_max - lam ≤ (lam_max - lam) / lam_max := by
      rw [le_div_iff₀ hlam_max_pos]; nlinarith [sub_nonneg.mpr hlam_le_max]
    have hlin : lam / lam_max - 1 = -((lam_max - lam) / lam_max) := by
      field_simp [hlam_max_pos.ne']; ring
    dsimp [ψ_low]; linarith
  have hexp_le : Real.exp (-a * (lam - 1 - Real.log lam)) ≤ Real.exp (-η₃ * (N : ℝ)) := by
    refine Real.exp_le_exp.mpr ?_
    have hmul : η₃ * (N : ℝ) ≤ a * (lam - 1 - Real.log lam) :=
      ((mul_le_mul ha_ge_Nr hψ_mono hψ_low.le ha_pos.le).trans_eq' (by dsimp [η₃]; ring))
    linarith
  let M_a : ℝ := Real.exp (-a * (lam - 1 - Real.log lam)) /
    (Real.sqrt (2 * Real.pi) * (1 - lam) * Real.sqrt a)
  have hM_a_le : M_a ≤ Real.exp (-η₃ * (N : ℝ)) :=
    (div_le_self (Real.exp_nonneg _) hden_ge1).trans hexp_le
  have hbd := (abs_le.mp hQ_bd).2
  have h_fac : 1 + C_low * (1 / a + 1 / (a * (1 - lam) ^ 2)) ≤ C_l := by
    dsimp [C_l]; nlinarith [hη_le2]
  change 1 - Real.regularizedUpperGamma a ((N : ℝ) * R ^ 2) ≤ C_l * Real.exp (-η₃ * (N : ℝ))
  calc 1 - Real.regularizedUpperGamma a ((N : ℝ) * R ^ 2)
      ≤ M_a * (1 + C_low * (1 / a + 1 / (a * (1 - lam) ^ 2))) := by dsimp [M_a]; linarith
    _ ≤ M_a * C_l := mul_le_mul_of_nonneg_left h_fac (by positivity)
    _ ≤ Real.exp (-η₃ * (N : ℝ)) * C_l := mul_le_mul_of_nonneg_right hM_a_le (by positivity)
    _ = C_l * Real.exp (-η₃ * (N : ℝ)) := mul_comm _ _

private lemma outer_zone3_term_bound {R C_l η₃ : ℝ} (hC_l : 0 < C_l)
    {N j : ℕ} {z w : ℂ}
    (h1Q_le : 1 - Real.regularizedUpperGamma ((j : ℝ) + 1) ((N : ℝ) * R ^ 2) ≤
      C_l * Real.exp (-η₃ * (N : ℝ)))
    (hlog : Real.log (2 * C_l) ≤ η₃ * (N : ℝ)) :
    ‖Complex.ofReal ((Real.regularizedUpperGamma ((j : ℝ) + 1) ((N : ℝ) * R ^ 2))⁻¹ - 1) *
        (ginibreBasis N j z * starRingEnd ℂ (ginibreBasis N j w))‖ ≤
      2 * C_l * Real.exp (-η₃ * (N : ℝ)) * (‖ginibreBasis N j z‖ * ‖ginibreBasis N j w‖) := by
  let Q : ℝ := Real.regularizedUpperGamma ((j : ℝ) + 1) ((N : ℝ) * R ^ 2)
  change 1 - Q ≤ C_l * Real.exp (-η₃ * (N : ℝ)) at h1Q_le
  have h1Q_half : 1 - Q ≤ 1 / 2 := by
    refine h1Q_le.trans ?_
    have h2C_le : 2 * C_l ≤ Real.exp (η₃ * (N : ℝ)) :=
      (Real.log_le_iff_le_exp (by positivity)).mp hlog
    have hexp_pos : Real.exp (η₃ * (N : ℝ)) ≠ 0 := (Real.exp_pos _).ne'
    rw [show Real.exp (-η₃ * (N : ℝ)) = (Real.exp (η₃ * (N : ℝ)))⁻¹ by
      rw [← Real.exp_neg]; congr 1; ring]
    calc C_l * (Real.exp (η₃ * (N : ℝ)))⁻¹
        = (1 / 2) * (2 * C_l) * (Real.exp (η₃ * (N : ℝ)))⁻¹ := by ring
      _ ≤ (1 / 2) * Real.exp (η₃ * (N : ℝ)) * (Real.exp (η₃ * (N : ℝ)))⁻¹ := by gcongr
      _ = 1 / 2 := by rw [mul_assoc, mul_inv_cancel₀ hexp_pos, mul_one]
  have hQ_pos : 0 < Q := Real.regularizedUpperGamma_pos (by positivity) _
  have hQ_le1 : Q ≤ 1 := Real.regularizedUpperGamma_le_one _ _
  have hQ_ge_half : 1 / 2 ≤ Q := by linarith
  have hnorm_fac : ‖Complex.ofReal (Q⁻¹ - 1)‖ ≤ 2 * C_l * Real.exp (-η₃ * (N : ℝ)) := by
    rw [Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr ((one_le_inv₀ hQ_pos).mpr hQ_le1)),
      show Q⁻¹ - 1 = (1 - Q) / Q by field_simp [hQ_pos.ne']]
    calc (1 - Q) / Q ≤ (1 - Q) / (1 / 2) :=
          div_le_div_of_nonneg_left (sub_nonneg.mpr hQ_le1) (by norm_num) hQ_ge_half
      _ = 2 * (1 - Q) := by ring
      _ ≤ 2 * (C_l * Real.exp (-η₃ * (N : ℝ))) := mul_le_mul_of_nonneg_left h1Q_le zero_le_two
      _ = 2 * C_l * Real.exp (-η₃ * (N : ℝ)) := by ring
  rw [norm_mul, norm_mul, starRingEnd_apply, norm_star]
  exact mul_le_mul_of_nonneg_right hnorm_fac (mul_nonneg (norm_nonneg _) (norm_nonneg _))

private lemma outerSubsetKernel_ground_sub_eq {N : ℕ} (hN : 0 < N) {R c : ℝ} (hR : 0 < R)
    (hm : overcrowdingCount c N ≤ N) {z w : ℂ} (hz : R < ‖z‖) (hw : R < ‖w‖) :
    ginibreOuterSubsetKernel N R (groundSubset hm).1 z w - ginibreKernel N z w =
      (∑ j ∈ Finset.Ico (N - overcrowdingCount c N) N,
        Complex.ofReal ((Real.regularizedUpperGamma ((j : ℝ) + 1) ((N : ℝ) * R ^ 2))⁻¹ - 1) *
          (ginibreBasis N j z * starRingEnd ℂ (ginibreBasis N j w))) -
      ∑ j ∈ Finset.range (N - overcrowdingCount c N),
        ginibreBasis N j z * starRingEnd ℂ (ginibreBasis N j w) := by
  let m := overcrowdingCount c N
  have hJ₀_eq : ginibreOuterSubsetKernel N R (groundSubset hm).1 z w =
      ∑ j ∈ Finset.Ico (N - m) N,
        ginibreOuterMode N j R z * starRingEnd ℂ (ginibreOuterMode N j R w) := by
    rw [ginibreOuterSubsetKernel_def, ite_eq_left_iff.mpr (fun h ↦ absurd ⟨hz, hw⟩ h),
      groundSubset_val_eq_filter hm]
    exact Finset.sum_nbij (fun j : Fin N ↦ j.1)
      (fun j hj ↦ Finset.mem_Ico.mpr ⟨(Finset.mem_filter.mp hj).2, j.2⟩)
      (fun _ _ _ _ h ↦ Fin.ext h)
      (fun j hj ↦ ⟨⟨j, (Finset.mem_Ico.mp hj).2⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_Ico.mp hj).1⟩, rfl⟩)
      (fun _ _ ↦ rfl)
  rw [hJ₀_eq, ginibreKernel_def, ← Finset.sum_range_add_sum_Ico _ (Nat.sub_le N m)]
  have hcongr : (∑ j ∈ Finset.Ico (N - m) N,
        ginibreOuterMode N j R z * starRingEnd ℂ (ginibreOuterMode N j R w)) -
      (∑ j ∈ Finset.Ico (N - m) N, ginibreBasis N j z * starRingEnd ℂ (ginibreBasis N j w)) =
      ∑ j ∈ Finset.Ico (N - m) N,
        Complex.ofReal ((Real.regularizedUpperGamma ((j : ℝ) + 1) ((N : ℝ) * R ^ 2))⁻¹ - 1) *
          (ginibreBasis N j z * starRingEnd ℂ (ginibreBasis N j w)) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [ginibreOuterMode_eq_smul_ginibreBasis hN j hR,
      ginibreOuterMode_eq_smul_ginibreBasis hN j hR, map_mul, Complex.conj_ofReal]
    have hQ_pos := Real.regularizedUpperGamma_pos (by positivity : (0 : ℝ) < (j : ℝ) + 1)
      ((N : ℝ) * R ^ 2)
    have hsq : Complex.ofReal (Real.sqrt
          (Real.regularizedUpperGamma ((j : ℝ) + 1) ((N : ℝ) * R ^ 2)))⁻¹ *
        Complex.ofReal (Real.sqrt
          (Real.regularizedUpperGamma ((j : ℝ) + 1) ((N : ℝ) * R ^ 2)))⁻¹ =
        Complex.ofReal (Real.regularizedUpperGamma ((j : ℝ) + 1) ((N : ℝ) * R ^ 2))⁻¹ := by
      rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt hQ_pos.le]
    calc (Complex.ofReal _ * ginibreBasis N j z) *
          (Complex.ofReal _ * starRingEnd ℂ (ginibreBasis N j w)) -
          ginibreBasis N j z * starRingEnd ℂ (ginibreBasis N j w)
        = (Complex.ofReal _ * Complex.ofReal _ - 1) *
            (ginibreBasis N j z * starRingEnd ℂ (ginibreBasis N j w)) := by ring
      _ = Complex.ofReal ((Real.regularizedUpperGamma _ _)⁻¹ - 1) *
            (ginibreBasis N j z * starRingEnd ℂ (ginibreBasis N j w)) := by
          rw [hsq, ← Complex.ofReal_one, ← Complex.ofReal_sub]
  rw [← hcongr]; ring

private lemma outer_low_sum_bound {η₁ η₀ : ℝ} (hη₀ : 0 < η₀) (hη₀_le : η₀ ≤ η₁)
    {N m : ℕ} {z w : ℂ}
    (hlow : ‖∑ j ∈ Finset.range (N - m), ginibreBasis N j z * starRingEnd ℂ (ginibreBasis N j w)‖ ≤
      ((N : ℝ) / Real.pi) * Real.exp (-η₁ * (N : ℝ))) :
    ‖∑ j ∈ Finset.range (N - m), ginibreBasis N j z * starRingEnd ℂ (ginibreBasis N j w)‖ ≤
      ((1 / Real.pi) * (1 / (η₀ / 2))) * Real.exp (-(η₀ / 2) * (N : ℝ)) := by
  have hpow1 := pow_mul_exp_neg_le_factorial_mul_exp_half hη₀ 1 N
  simp only [pow_one, Nat.factorial_one, Nat.cast_one] at hpow1
  have hexp : Real.exp (-η₁ * (N : ℝ)) ≤ Real.exp (-η₀ * (N : ℝ)) :=
    Real.exp_le_exp.mpr (by nlinarith)
  calc ‖∑ j ∈ Finset.range (N - m), ginibreBasis N j z * starRingEnd ℂ (ginibreBasis N j w)‖
      ≤ ((N : ℝ) / Real.pi) * Real.exp (-η₁ * (N : ℝ)) := hlow
    _ ≤ ((N : ℝ) / Real.pi) * Real.exp (-η₀ * (N : ℝ)) :=
        mul_le_mul_of_nonneg_left hexp (div_nonneg (Nat.cast_nonneg N) Real.pi_nonneg)
    _ = (1 / Real.pi) * ((N : ℝ) * Real.exp (-η₀ * (N : ℝ))) := by ring
    _ ≤ (1 / Real.pi) * ((1 / (η₀ / 2)) * Real.exp (-(η₀ / 2) * (N : ℝ))) :=
        mul_le_mul_of_nonneg_left hpow1 (by positivity)
    _ = ((1 / Real.pi) * (1 / (η₀ / 2))) * Real.exp (-(η₀ / 2) * (N : ℝ)) := by ring

private lemma outer_zone1_sum_bound {R ε η₀ : ℝ} (hR0 : 0 < R) (hε : 0 < ε) (hη₀ : 0 < η₀)
    (hη₀_le : η₀ ≤ R ^ 2 * ((1 + ε / R) ^ 2 - 1 - 2 * Real.log (1 + ε / R)))
    {N : ℕ} (hN : 0 < N) (S₁ : Finset ℕ) (hS₁_card : (S₁.card : ℝ) ≤ (N : ℝ))
    (hS₁_mem : ∀ j ∈ S₁, (j : ℝ) ≤ (N : ℝ) * R ^ 2) {z w : ℂ}
    (hz : R + ε < ‖z‖) (hw : R + ε < ‖w‖) :
    ‖∑ j ∈ S₁, Complex.ofReal
        ((Real.regularizedUpperGamma ((j : ℝ) + 1) ((N : ℝ) * R ^ 2))⁻¹ - 1) *
        (ginibreBasis N j z * starRingEnd ℂ (ginibreBasis N j w))‖ ≤
      ((1 / Real.pi) * (2 / (η₀ / 2) ^ 2)) * Real.exp (-(η₀ / 2) * (N : ℝ)) := by
  set η₂ : ℝ := (1 + ε / R) ^ 2 - 1 - 2 * Real.log (1 + ε / R)
  have hpow2 := pow_mul_exp_neg_le_factorial_mul_exp_half hη₀ 2 N
  simp only [Nat.factorial_two, Nat.cast_ofNat] at hpow2
  have hexp : Real.exp (-(R ^ 2 * η₂) * (N : ℝ)) ≤ Real.exp (-η₀ * (N : ℝ)) :=
    Real.exp_le_exp.mpr (by nlinarith)
  calc ‖∑ j ∈ S₁, Complex.ofReal
        ((Real.regularizedUpperGamma ((j : ℝ) + 1) ((N : ℝ) * R ^ 2))⁻¹ - 1) *
        (ginibreBasis N j z * starRingEnd ℂ (ginibreBasis N j w))‖
      ≤ ∑ j ∈ S₁, ‖Complex.ofReal
          ((Real.regularizedUpperGamma ((j : ℝ) + 1) ((N : ℝ) * R ^ 2))⁻¹ - 1) *
          (ginibreBasis N j z * starRingEnd ℂ (ginibreBasis N j w))‖ := norm_sum_le _ _
    _ ≤ ∑ _j ∈ S₁, ((N : ℝ) / Real.pi) * Real.exp (-(R ^ 2 * η₂) * (N : ℝ)) :=
        Finset.sum_le_sum fun j hj ↦
          outer_zone1_term_bound hR0 hε hN (hS₁_mem j hj) hz hw
    _ = (S₁.card : ℝ) * (((N : ℝ) / Real.pi) * Real.exp (-(R ^ 2 * η₂) * (N : ℝ))) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (N : ℝ) * (((N : ℝ) / Real.pi) * Real.exp (-η₀ * (N : ℝ))) :=
        mul_le_mul hS₁_card
          (mul_le_mul_of_nonneg_left hexp (div_nonneg (Nat.cast_nonneg N) Real.pi_nonneg))
          (by positivity) (Nat.cast_nonneg N)
    _ = (1 / Real.pi) * ((N : ℝ) ^ 2 * Real.exp (-η₀ * (N : ℝ))) := by ring
    _ ≤ (1 / Real.pi) * ((2 / (η₀ / 2) ^ 2) * Real.exp (-(η₀ / 2) * (N : ℝ))) :=
        mul_le_mul_of_nonneg_left hpow2 (by positivity)
    _ = ((1 / Real.pi) * (2 / (η₀ / 2) ^ 2)) * Real.exp (-(η₀ / 2) * (N : ℝ)) := by ring

private lemma outer_zone2_sum_bound {R ε r_mid η₀ : ℝ} (hR0 : 0 < R) (hR1 : R < 1)
    (hr0 : 0 < r_mid) (hr_lt : r_mid < (R + ε) ^ 2) (hRε : 0 < R + ε) (hη₀ : 0 < η₀)
    (hη₀_le : η₀ ≤ r_mid * ((R + ε) ^ 2 / r_mid - 1 - Real.log ((R + ε) ^ 2 / r_mid)))
    {N : ℕ} (hN : 0 < N) (hNR2 : 1 ≤ (N : ℝ) * R ^ 2) (S₂ : Finset ℕ)
    (hS₂_card : (S₂.card : ℝ) ≤ (N : ℝ))
    (hS₂_mem : ∀ j ∈ S₂, Nat.floor ((N : ℝ) * R ^ 2) < j ∧ j ≤ Nat.floor ((N : ℝ) * r_mid))
    {z w : ℂ} (hz : R + ε < ‖z‖) (hw : R + ε < ‖w‖) :
    ‖∑ j ∈ S₂, Complex.ofReal
        ((Real.regularizedUpperGamma ((j : ℝ) + 1) ((N : ℝ) * R ^ 2))⁻¹ - 1) *
        (ginibreBasis N j z * starRingEnd ℂ (ginibreBasis N j w))‖ ≤
      ((Real.sqrt (2 * Real.pi) * Real.exp 2 / Real.pi) * (6 / (η₀ / 2) ^ 3)) *
        Real.exp (-(η₀ / 2) * (N : ℝ)) := by
  set ψ_m : ℝ := (R + ε) ^ 2 / r_mid - 1 - Real.log ((R + ε) ^ 2 / r_mid)
  have hpow3 := pow_mul_exp_neg_le_factorial_mul_exp_half hη₀ 3 N
  rw [show ((3 : ℕ).factorial : ℝ) = 6 by norm_num] at hpow3
  have hexp : Real.exp (-(r_mid * ψ_m) * (N : ℝ)) ≤ Real.exp (-η₀ * (N : ℝ)) :=
    Real.exp_le_exp.mpr (by nlinarith)
  have hpref_nn : 0 ≤ Real.sqrt (2 * Real.pi) * Real.exp 2 / Real.pi := by positivity
  calc ‖∑ j ∈ S₂, Complex.ofReal
        ((Real.regularizedUpperGamma ((j : ℝ) + 1) ((N : ℝ) * R ^ 2))⁻¹ - 1) *
        (ginibreBasis N j z * starRingEnd ℂ (ginibreBasis N j w))‖
      ≤ ∑ j ∈ S₂, ‖Complex.ofReal
          ((Real.regularizedUpperGamma ((j : ℝ) + 1) ((N : ℝ) * R ^ 2))⁻¹ - 1) *
          (ginibreBasis N j z * starRingEnd ℂ (ginibreBasis N j w))‖ := norm_sum_le _ _
    _ ≤ ∑ _j ∈ S₂, (Real.sqrt (2 * Real.pi) * Real.exp 2 / Real.pi) * (N : ℝ) ^ 2 *
          Real.exp (-(r_mid * ψ_m) * (N : ℝ)) :=
        Finset.sum_le_sum fun j hj ↦
          outer_zone2_term_bound hR0 hR1 hr0 hr_lt hRε hN hNR2
            (hS₂_mem j hj).1 (hS₂_mem j hj).2 hz hw
    _ = (S₂.card : ℝ) * ((Real.sqrt (2 * Real.pi) * Real.exp 2 / Real.pi) * (N : ℝ) ^ 2 *
          Real.exp (-(r_mid * ψ_m) * (N : ℝ))) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (N : ℝ) * ((Real.sqrt (2 * Real.pi) * Real.exp 2 / Real.pi) * (N : ℝ) ^ 2 *
          Real.exp (-η₀ * (N : ℝ))) :=
        mul_le_mul hS₂_card (mul_le_mul_of_nonneg_left hexp (by positivity))
          (by positivity) (Nat.cast_nonneg N)
    _ = (Real.sqrt (2 * Real.pi) * Real.exp 2 / Real.pi) *
          ((N : ℝ) ^ 3 * Real.exp (-η₀ * (N : ℝ))) := by ring
    _ ≤ (Real.sqrt (2 * Real.pi) * Real.exp 2 / Real.pi) *
          ((6 / (η₀ / 2) ^ 3) * Real.exp (-(η₀ / 2) * (N : ℝ))) :=
        mul_le_mul_of_nonneg_left hpow3 hpref_nn
    _ = ((Real.sqrt (2 * Real.pi) * Real.exp 2 / Real.pi) * (6 / (η₀ / 2) ^ 3)) *
          Real.exp (-(η₀ / 2) * (N : ℝ)) := by ring

private lemma outer_zone3_sum_bound {R C_l η₃ η₀ : ℝ} (hC_l : 0 < C_l) (hη₀ : 0 < η₀)
    (hη₀_le : η₀ ≤ η₃) {N : ℕ} (hlog : Real.log (2 * C_l) ≤ η₃ * (N : ℝ))
    (S₃ : Finset ℕ) (hS₃_mem : ∀ j ∈ S₃, j < N)
    (hzone3 : ∀ j ∈ S₃,
      1 - Real.regularizedUpperGamma ((j : ℝ) + 1) ((N : ℝ) * R ^ 2) ≤
        C_l * Real.exp (-η₃ * (N : ℝ)))
    (z w : ℂ) :
    ‖∑ j ∈ S₃, Complex.ofReal
        ((Real.regularizedUpperGamma ((j : ℝ) + 1) ((N : ℝ) * R ^ 2))⁻¹ - 1) *
        (ginibreBasis N j z * starRingEnd ℂ (ginibreBasis N j w))‖ ≤
      ((2 * C_l / Real.pi) * (1 / (η₀ / 2))) * Real.exp (-(η₀ / 2) * (N : ℝ)) := by
  have hpow1 := pow_mul_exp_neg_le_factorial_mul_exp_half hη₀ 1 N
  simp only [pow_one, Nat.factorial_one, Nat.cast_one] at hpow1
  have hsum_cs := sum_norm_prod_ginibreBasis_le S₃ hS₃_mem z w
  have hexp : Real.exp (-η₃ * (N : ℝ)) ≤ Real.exp (-η₀ * (N : ℝ)) :=
    Real.exp_le_exp.mpr (by nlinarith)
  calc ‖∑ j ∈ S₃, Complex.ofReal
        ((Real.regularizedUpperGamma ((j : ℝ) + 1) ((N : ℝ) * R ^ 2))⁻¹ - 1) *
        (ginibreBasis N j z * starRingEnd ℂ (ginibreBasis N j w))‖
      ≤ ∑ j ∈ S₃, ‖Complex.ofReal
          ((Real.regularizedUpperGamma ((j : ℝ) + 1) ((N : ℝ) * R ^ 2))⁻¹ - 1) *
          (ginibreBasis N j z * starRingEnd ℂ (ginibreBasis N j w))‖ := norm_sum_le _ _
    _ ≤ ∑ j ∈ S₃, 2 * C_l * Real.exp (-η₃ * (N : ℝ)) *
          (‖ginibreBasis N j z‖ * ‖ginibreBasis N j w‖) :=
        Finset.sum_le_sum fun j hj ↦ outer_zone3_term_bound hC_l (hzone3 j hj) hlog
    _ = 2 * C_l * Real.exp (-η₃ * (N : ℝ)) *
          ∑ j ∈ S₃, ‖ginibreBasis N j z‖ * ‖ginibreBasis N j w‖ := (Finset.mul_sum _ _ _).symm
    _ ≤ 2 * C_l * Real.exp (-η₀ * (N : ℝ)) * ((N : ℝ) / Real.pi) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hexp (by positivity)) hsum_cs
          (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _)) (by positivity)
    _ = (2 * C_l / Real.pi) * ((N : ℝ) * Real.exp (-η₀ * (N : ℝ))) := by ring
    _ ≤ (2 * C_l / Real.pi) * ((1 / (η₀ / 2)) * Real.exp (-(η₀ / 2) * (N : ℝ))) :=
        mul_le_mul_of_nonneg_left hpow1 (by positivity)
    _ = ((2 * C_l / Real.pi) * (1 / (η₀ / 2))) * Real.exp (-(η₀ / 2) * (N : ℝ)) := by ring

/-- Exponential mode-by-mode kernel comparison outside the disk `{|z|, |w| > R + ε}`:
for `0 < R < 1`, `1 - R^2 < c ≤ 1`, and `0 < ε`, the difference between
`ginibreOuterSubsetKernel N R (groundSubset hm).1 z w` and `ginibreKernel N z w` decays
exponentially in `N`. -/
theorem outerSubsetKernel_ground_sub_ginibreKernel_le {R c ε : ℝ} (hR0 : 0 < R) (hR1 : R < 1)
    (hc0 : 1 - R ^ 2 < c) (hc1 : c ≤ 1) (hε : 0 < ε) :
    ∃ C > 0, ∃ η > 0, ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ (hm : overcrowdingCount c N ≤ N),
      ∀ z w : ℂ, R + ε < ‖z‖ → R + ε < ‖w‖ →
        ‖ginibreOuterSubsetKernel N R (groundSubset hm).1 z w - ginibreKernel N z w‖ ≤
          C * Real.exp (-η * (N : ℝ)) := by
  obtain ⟨η₁, hη₁, hlow⟩ := outer_low_modes_decay hR0 hc0 hc1 hε
  have hRε_pos : 0 < R + ε := by linarith
  have hR2_pos : 0 < R ^ 2 := sq_pos_of_pos hR0
  have hR2_lt1 : R ^ 2 < 1 := by nlinarith
  have hR2_lt_Rε2 : R ^ 2 < (R + ε) ^ 2 := by nlinarith
  set η₂ : ℝ := (1 + ε / R) ^ 2 - 1 - 2 * Real.log (1 + ε / R)
  have hη₂ : 0 < η₂ := by
    have h1 : 1 < (1 + ε / R) ^ 2 := by nlinarith [div_pos hε hR0]
    have h := sub_one_sub_log_pos_loc (by positivity : 0 < (1 + ε / R) ^ 2) h1.ne'
    rw [Real.log_pow] at h; push_cast at h; dsimp [η₂]; linarith
  set r_mid : ℝ := (R ^ 2 + min 1 ((R + ε) ^ 2)) / 2
  have hR2_lt_rmid : R ^ 2 < r_mid := by dsimp [r_mid]; linarith [lt_min hR2_lt1 hR2_lt_Rε2]
  have hrmid_lt1 : r_mid < 1 := by dsimp [r_mid]; linarith [min_le_left 1 ((R + ε) ^ 2)]
  have hrmid_lt_Rε2 : r_mid < (R + ε) ^ 2 := by
    dsimp [r_mid]; linarith [min_le_right 1 ((R + ε) ^ 2)]
  have hrmid_pos : 0 < r_mid := hR2_pos.trans hR2_lt_rmid
  set u_m : ℝ := (R + ε) ^ 2 / r_mid
  have hu_m : 1 < u_m := (one_lt_div hrmid_pos).mpr hrmid_lt_Rε2
  set ψ_m : ℝ := u_m - 1 - Real.log u_m
  have hψ_m : 0 < ψ_m := sub_one_sub_log_pos_loc (zero_lt_one.trans hu_m) hu_m.ne'
  obtain ⟨C_l, hC_l, η₃, hη₃, N₃, hzone3⟩ := outer_zone3_Q_tail hR0 hR1 hR2_lt_rmid hrmid_lt1
  set η₀ : ℝ := min η₁ (min (R ^ 2 * η₂) (min (r_mid * ψ_m) η₃))
  have hη₀ : 0 < η₀ :=
    lt_min hη₁ (lt_min (mul_pos hR2_pos hη₂) (lt_min (mul_pos hrmid_pos hψ_m) hη₃))
  set C_low : ℝ := (1 / Real.pi) * (1 / (η₀ / 2))
  set C_z1 : ℝ := (1 / Real.pi) * (2 / (η₀ / 2) ^ 2)
  set C_z2 : ℝ := (Real.sqrt (2 * Real.pi) * Real.exp 2 / Real.pi) * (6 / (η₀ / 2) ^ 3)
  set C_z3 : ℝ := (2 * C_l / Real.pi) * (1 / (η₀ / 2))
  set N_R2 : ℕ := Nat.ceil (1 / R ^ 2) + 1
  set N_half : ℕ := Nat.ceil (Real.log (2 * C_l) / η₃) + 1
  refine ⟨C_low + C_z1 + C_z2 + C_z3, by positivity, η₀ / 2, half_pos hη₀,
    max N₃ (max N_R2 N_half), fun N hN hm z w hz hw ↦ ?_⟩
  have hN3 : N₃ ≤ N := (le_max_left _ _).trans hN
  have hNR2_N : N_R2 ≤ N := (le_max_left _ _).trans ((le_max_right _ _).trans hN)
  have hNhalf : N_half ≤ N := (le_max_right _ _).trans ((le_max_right _ _).trans hN)
  have hN_pos_nat : 0 < N := by dsimp [N_R2] at hNR2_N; omega
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos_nat
  have hNR2 : 1 ≤ (N : ℝ) * R ^ 2 :=
    (div_le_iff₀ hR2_pos).mp (ceil_add_le_nat (by dsimp [N_R2] at hNR2_N; omega))
  set m : ℕ := overcrowdingCount c N
  set nR2 : ℕ := Nat.floor ((N : ℝ) * R ^ 2)
  set nrm : ℕ := Nat.floor ((N : ℝ) * r_mid)
  set S₁ : Finset ℕ := (Finset.Ico (N - m) N).filter (fun j ↦ j ≤ nR2)
  set S₂ : Finset ℕ := (Finset.Ico (N - m) N).filter (fun j ↦ nR2 < j ∧ j ≤ nrm)
  set S₃ : Finset ℕ := (Finset.Ico (N - m) N).filter (fun j ↦ nrm < j)
  have hS_split : ∀ g : ℕ → ℂ,
      ∑ j ∈ Finset.Ico (N - m) N, g j = (∑ j ∈ S₁, g j) + (∑ j ∈ S₂, g j) + ∑ j ∈ S₃, g j := by
    intro g
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.Ico (N - m) N) (fun j ↦ j ≤ nR2)]
    have hnot : (Finset.Ico (N - m) N).filter (fun j ↦ ¬(j ≤ nR2)) =
        (Finset.Ico (N - m) N).filter (fun j ↦ nR2 < j) := by
      ext j; simp only [Finset.mem_filter, not_le]
    rw [hnot, ← Finset.sum_filter_add_sum_filter_not
      ((Finset.Ico (N - m) N).filter (fun j ↦ nR2 < j)) (fun j ↦ j ≤ nrm)]
    have hS₂_eq : ((Finset.Ico (N - m) N).filter (fun j ↦ nR2 < j)).filter (fun j ↦ j ≤ nrm) =
        S₂ := by ext j; simp only [Finset.mem_filter, S₂, and_assoc]
    have hS₃_eq : ((Finset.Ico (N - m) N).filter (fun j ↦ nR2 < j)).filter
        (fun j ↦ ¬(j ≤ nrm)) = S₃ := by
      have hn : nR2 ≤ nrm := Nat.floor_mono (mul_le_mul_of_nonneg_left hR2_lt_rmid.le hN_pos.le)
      ext j; simp only [Finset.mem_filter, not_le, S₃]
      exact ⟨fun ⟨⟨hj, _⟩, h⟩ ↦ ⟨hj, h⟩, fun ⟨hj, h⟩ ↦ ⟨⟨hj, lt_of_le_of_lt hn h⟩, h⟩⟩
    rw [hS₂_eq, hS₃_eq]; ring
  have hcard_le : ∀ (P : ℕ → Prop) [DecidablePred P],
      (((Finset.Ico (N - m) N).filter P).card : ℝ) ≤ (N : ℝ) := fun P _ ↦ by
    exact_mod_cast (Finset.card_le_card (Finset.filter_subset _ _)).trans
      (by rw [Nat.card_Ico]; omega)
  have hlow_bd := outer_low_sum_bound hη₀
    (min_le_left η₁ (min (R ^ 2 * η₂) (min (r_mid * ψ_m) η₃)))
    (hlow hN_pos_nat z w hz hw)
  have hS1_bd := outer_zone1_sum_bound hR0 hε hη₀
    ((min_le_right _ _).trans (min_le_left _ _)) hN_pos_nat S₁ (hcard_le _)
    (fun j hj ↦ (Nat.cast_le.mpr (Finset.mem_filter.mp hj).2).trans (Nat.floor_le (by positivity)))
    hz hw
  have hS2_bd := outer_zone2_sum_bound hR0 hR1 hrmid_pos hrmid_lt_Rε2 hRε_pos hη₀
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    hN_pos_nat hNR2 S₂ (hcard_le _) (fun j hj ↦ (Finset.mem_filter.mp hj).2) hz hw
  have hlog : Real.log (2 * C_l) ≤ η₃ * (N : ℝ) :=
    ((div_le_iff₀ hη₃).mp (ceil_add_le_nat (by dsimp [N_half] at hNhalf; omega))).trans_eq
      (mul_comm _ _)
  have hS3_bd := outer_zone3_sum_bound hC_l hη₀
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))) hlog S₃
    (fun j hj ↦ (Finset.mem_Ico.mp (Finset.mem_filter.mp hj).1).2)
    (fun j hj ↦ hzone3 N hN3 j
      (Finset.mem_range.mpr (Finset.mem_Ico.mp (Finset.mem_filter.mp hj).1).2)
      (Finset.mem_filter.mp hj).2)
    z w
  rw [outerSubsetKernel_ground_sub_eq hN_pos_nat hR0 hm (by linarith) (by linarith), hS_split]
  have htri :
      ‖(∑ j ∈ S₁, Complex.ofReal
            ((Real.regularizedUpperGamma ((j : ℝ) + 1) ((N : ℝ) * R ^ 2))⁻¹ - 1) *
            (ginibreBasis N j z * starRingEnd ℂ (ginibreBasis N j w))) +
          (∑ j ∈ S₂, Complex.ofReal
            ((Real.regularizedUpperGamma ((j : ℝ) + 1) ((N : ℝ) * R ^ 2))⁻¹ - 1) *
            (ginibreBasis N j z * starRingEnd ℂ (ginibreBasis N j w))) +
          (∑ j ∈ S₃, Complex.ofReal
            ((Real.regularizedUpperGamma ((j : ℝ) + 1) ((N : ℝ) * R ^ 2))⁻¹ - 1) *
            (ginibreBasis N j z * starRingEnd ℂ (ginibreBasis N j w))) -
          ∑ j ∈ Finset.range (N - m), ginibreBasis N j z * starRingEnd ℂ (ginibreBasis N j w)‖ ≤
        (C_z1 * Real.exp (-(η₀ / 2) * (N : ℝ)) + C_z2 * Real.exp (-(η₀ / 2) * (N : ℝ)) +
          C_z3 * Real.exp (-(η₀ / 2) * (N : ℝ))) + C_low * Real.exp (-(η₀ / 2) * (N : ℝ)) :=
    (norm_sub_le _ _).trans (add_le_add
      ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add hS1_bd hS2_bd))
        hS3_bd))
      hlow_bd)
  refine htri.trans_eq ?_
  simp only [← add_mul]
  congr 1
  ring

end

end Papers.arxiv_2511_12654
