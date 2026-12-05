module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergey Sergeev, "On algebraic structures
   underlying the rational Kashiwara-Miwa-type models", arXiv:2508.12537 (v1),
   https://arxiv.org/abs/2508.12537v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_12537.FockWeights
public import Papers.arxiv_2508_12537.FockCG
import PaperLib.Analysis.QCalculus.VeryWellPoised
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Fock Space Star-Triangle Relation, Partition Function, and Intertwiners (Sections 4.4–4.5)

Formalization of Sections 4.4 (Star-Triangle relation `mystst`, scalar factor `R_{x,y,-q/(xy)}`,
and thermodynamic partition function $z_x$) and 4.5 (Fock-space modified intertwining relations
`Cl012`/`Cl022`, modified 3-$j$ intertwiner $\hat{S}$, and canonical Fock $\check{S}$
$\varphi$-integral reduction) of Sergey Sergeev, *On algebraic structures underlying the rational
Kashiwara-Miwa-type models* (`arXiv:2508.12537v1`), under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2508_12537

open Complex TauCeti QCalculus Filter Topology
open scoped TensorProduct

private lemma norm_sq_lt_one {q : ℂ} (hq : ‖q‖ < 1) : ‖q ^ 2‖ < 1 := by
  rw [norm_pow]; nlinarith [norm_nonneg q]

private lemma norm_mul_lt_one {a b : ℂ} (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) : ‖a * b‖ < 1 := by
  rw [norm_mul]; nlinarith [norm_nonneg a, norm_nonneg b]

/-! ### Section 4.4: Scalar Factor $\kappa_x$, $R_{x,y,-q/(xy)}$, and Star-Triangle Relation -/

/-- Scalar factor $\kappa_x = (x; q)_\infty / (-q / x; q)_\infty$ entering $R_{x,y,-q/(xy)}$. -/
noncomputable def fockKappa (q x : ℂ) : ℂ :=
  qPochhammerInf x q / qPochhammerInf (-q / x) q

theorem fockKappa_def (q x : ℂ) :
    fockKappa q x = qPochhammerInf x q / qPochhammerInf (-q / x) q := by rfl

theorem fockKappa_ne_zero {q x : ℂ} (hq : ‖q‖ < 1) (hx_lo : ‖q‖ < ‖x‖) (hx_hi : ‖x‖ < 1) :
    fockKappa q x ≠ 0 := by
  have hxpos : 0 < ‖x‖ := lt_of_le_of_lt (norm_nonneg _) hx_lo
  have hqx : ‖-q / x‖ < 1 := by rw [norm_div, norm_neg, div_lt_one hxpos]; exact hx_lo
  rw [fockKappa_def]
  exact div_ne_zero (qPochhammerInf_ne_zero_of_norm_lt_one hq hx_hi)
    (qPochhammerInf_ne_zero_of_norm_lt_one hq hqx)

theorem fockKappa_crossing {q x : ℂ} (hq : ‖q‖ < 1) (hq0 : q ≠ 0)
    (hx_lo : ‖q‖ < ‖x‖) (hx_hi : ‖x‖ < 1) :
    fockKappa q x * fockKappa q (-q / x) = 1 := by
  have hxpos : 0 < ‖x‖ := lt_of_le_of_lt (norm_nonneg _) hx_lo
  have hx0 : x ≠ 0 := norm_pos_iff.mp hxpos
  have hqx : ‖-q / x‖ < 1 := by rw [norm_div, norm_neg, div_lt_one hxpos]; exact hx_lo
  have h1 : qPochhammerInf x q ≠ 0 := qPochhammerInf_ne_zero_of_norm_lt_one hq hx_hi
  have h2 : qPochhammerInf (-q / x) q ≠ 0 := qPochhammerInf_ne_zero_of_norm_lt_one hq hqx
  rw [fockKappa_def, fockKappa_def, show -q / (-q / x) = x by field_simp [hq0, hx0]]
  rw [div_mul_div_comm, mul_comm (qPochhammerInf x q), div_self (mul_ne_zero h2 h1)]

/-- Star-Triangle scalar factor
$R_{x,y,-q/(xy)} = N_F \, \kappa_x \, \kappa_y \, \kappa_{-q/(xy)}$. -/
noncomputable def fockSTRFactor (qh x y : ℂ) : ℂ :=
  normFock qh * fockKappa (qh ^ 2) x * fockKappa (qh ^ 2) y *
    fockKappa (qh ^ 2) (-(qh ^ 2) / (x * y))

theorem fockSTRFactor_def (qh x y : ℂ) :
    fockSTRFactor qh x y =
      normFock qh * fockKappa (qh ^ 2) x * fockKappa (qh ^ 2) y *
        fockKappa (qh ^ 2) (-(qh ^ 2) / (x * y)) := by rfl

private lemma fockSTR_summable_shift {qh x y : ℂ} (hqh : ‖qh‖ < 1) (hqh0 : qh ≠ 0)
    (hx_lo : ‖qh ^ 2‖ < ‖x‖) (hx_hi : ‖x‖ < 1) (hy_lo : ‖qh ^ 2‖ < ‖y‖) (hy_hi : ‖y‖ < 1)
    (_hxy_lo : ‖qh ^ 2‖ < ‖x * y‖) (a b c sx sy sz : ℤ) (r : ℂ) (hrlo : ‖qh ^ 2‖ ≤ ‖r‖)
    (hrhi : ‖r‖ ≤ ‖qh ^ 2‖⁻¹) :
    Summable (fun k : ℤ => r ^ k * fockV qh x a (k + sx) *
      fockV qh (-(qh ^ 2) / (x * y)) (k + sz) c * fockV qh y b (k + sy)) := by
  set q := qh ^ 2; set z := -q / (x * y)
  have hq : ‖q‖ < 1 := norm_sq_lt_one hqh; have hq0 : q ≠ 0 := pow_ne_zero 2 hqh0
  have hx0 : x ≠ 0 := norm_pos_iff.mp (lt_of_le_of_lt (norm_nonneg _) hx_lo)
  have hy0 : y ≠ 0 := norm_pos_iff.mp (lt_of_le_of_lt (norm_nonneg _) hy_lo)
  have hqpos : 0 < ‖q‖ := norm_pos_iff.mpr hq0
  have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx0; have hypos : 0 < ‖y‖ := norm_pos_iff.mpr hy0
  have hxy_hi : ‖x * y‖ < 1 := norm_mul_lt_one hx_hi hy_hi
  have hz_lo : ‖q‖ < ‖z‖ := by
    rw [show z = -q / (x * y) from rfl, norm_div, norm_neg,
      lt_div_iff₀ (norm_pos_iff.mpr (mul_ne_zero hx0 hy0))]
    exact mul_lt_of_lt_one_right hqpos hxy_hi
  obtain ⟨Cx, hCx, hVx⟩ := fockV_decay_int hqh hqh0 hx_lo a sx
  obtain ⟨Cy, hCy, hVy⟩ := fockV_decay_int hqh hqh0 hy_lo b sy
  obtain ⟨Cz, hCz, hVz⟩ := fockV_decay_int hqh hqh0 hz_lo c sz
  have hbd : ∀ k : ℤ, ‖r ^ k * fockV qh x a (k + sx) * fockV qh z (k + sz) c *
      fockV qh y b (k + sy)‖ ≤ Cx * Cz * Cy * ‖q‖ ^ k.natAbs := fun k => by
    have hrk : ‖r ^ k‖ ≤ ‖q‖⁻¹ ^ k.natAbs := by
      rw [norm_zpow]
      rcases le_or_gt 0 k with hk | hk
      · lift k to ℕ using hk; rw [zpow_natCast, Int.natAbs_natCast]
        exact pow_le_pow_left₀ (norm_nonneg _) hrhi k
      · have hkn : k = -((k.natAbs : ℕ) : ℤ) := by omega
        calc ‖r‖ ^ k = (‖r‖ ^ k.natAbs)⁻¹ := by conv_lhs => rw [hkn]; rw [zpow_neg, zpow_natCast]
          _ ≤ (‖q‖ ^ k.natAbs)⁻¹ :=
            inv_anti₀ (pow_pos hqpos k.natAbs) (pow_le_pow_left₀ hqpos.le hrlo k.natAbs)
          _ = ‖q‖⁻¹ ^ k.natAbs := (inv_pow ‖q‖ k.natAbs).symm
    rw [norm_mul, norm_mul, norm_mul, fockV_symm qh z (k + sz) c]
    have h1 := mul_le_mul (mul_le_mul (mul_le_mul hrk (hVx k) (norm_nonneg _) (by positivity))
      (hVz k) (norm_nonneg _) (by positivity)) (hVy k) (norm_nonneg _) (by positivity)
    refine h1.trans_eq ?_
    have hz_norm : ‖z‖ = ‖q‖ / (‖x‖ * ‖y‖) := by
      rw [show z = -q / (x * y) from rfl, norm_div, norm_neg, norm_mul]
    rw [hz_norm, show ‖qh ^ 2‖ = ‖q‖ from rfl, div_pow, div_pow, div_pow, div_pow, mul_pow, inv_pow]
    field_simp [pow_ne_zero k.natAbs hqpos.ne', pow_ne_zero k.natAbs hxpos.ne',
      pow_ne_zero k.natAbs hypos.ne']
  have hdom_nat : Summable (fun n : ℕ => Cx * Cz * Cy * ‖q‖ ^ n) :=
    (summable_geometric_of_lt_one (norm_nonneg _) hq).mul_left _
  have hdom : Summable (fun k : ℤ => Cx * Cz * Cy * ‖q‖ ^ k.natAbs) :=
    summable_int_of_nat_neg (hdom_nat.congr fun n => by simp)
      ((hdom_nat.comp_injective Nat.succ_injective).congr fun n => by
        dsimp only [Function.comp_apply]; congr 2)
  exact (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hbd hdom).of_norm

private lemma fockSTR_summable_int {qh x y : ℂ} (hqh : ‖qh‖ < 1) (hqh0 : qh ≠ 0)
    (hx_lo : ‖qh ^ 2‖ < ‖x‖) (hx_hi : ‖x‖ < 1) (hy_lo : ‖qh ^ 2‖ < ‖y‖) (hy_hi : ‖y‖ < 1)
    (hxy_lo : ‖qh ^ 2‖ < ‖x * y‖) (a b c : ℤ) :
    Summable (fun k : ℤ => fockV qh x a k * fockS qh k *
      fockV qh (-(qh ^ 2) / (x * y)) k c * fockV qh y b k) := by
  set q := qh ^ 2; have hq : ‖q‖ < 1 := norm_sq_lt_one hqh
  have hq0 : q ≠ 0 := pow_ne_zero 2 hqh0; have hqpos : 0 < ‖q‖ := norm_pos_iff.mpr hq0
  have hq_le_qi : ‖q‖ ≤ ‖q‖⁻¹ := le_trans hq.le ((one_le_inv₀ hqpos).mpr hq.le)
  have h1 : Summable (fun k : ℤ => (-q) ^ k * fockV qh x a (k + 0) *
      fockV qh (-q / (x * y)) (k + 0) c * fockV qh y b (k + 0)) :=
    fockSTR_summable_shift hqh hqh0 hx_lo hx_hi hy_lo hy_hi hxy_lo a b c 0 0 0 (-q)
      (by change ‖q‖ ≤ ‖-q‖; rw [norm_neg]) (by change ‖-q‖ ≤ ‖q‖⁻¹; rw [norm_neg]; exact hq_le_qi)
  have h2 : Summable (fun k : ℤ => (-q⁻¹) ^ k * fockV qh x a (k + 0) *
      fockV qh (-q / (x * y)) (k + 0) c * fockV qh y b (k + 0)) :=
    fockSTR_summable_shift hqh hqh0 hx_lo hx_hi hy_lo hy_hi hxy_lo a b c 0 0 0 (-q⁻¹)
      (by change ‖q‖ ≤ ‖-q⁻¹‖; rw [norm_neg, norm_inv]; exact hq_le_qi)
      (by change ‖-q⁻¹‖ ≤ ‖q‖⁻¹; rw [norm_neg, norm_inv])
  refine ((h1.mul_left qh).sub (h2.mul_left qh⁻¹)).congr fun k => ?_
  simp only [add_zero, fockS_def, qBracket_def]
  have hp1 : qh ^ (2 * k + 1) = qh * q ^ k := by
    change _ = qh * (qh ^ 2) ^ k; rw [← zpow_natCast qh 2, ← zpow_mul, zpow_add_one₀ hqh0]; ring
  have hp2 : (qh ^ (2 * k + 1))⁻¹ = qh⁻¹ * (q⁻¹) ^ k := by rw [hp1, mul_inv, inv_zpow]
  rw [hp2, hp1, show (-q) ^ k = (-1 : ℂ) ^ k * q ^ k by rw [neg_eq_neg_one_mul, mul_zpow],
    show (-q⁻¹) ^ k = (-1 : ℂ) ^ k * (q⁻¹) ^ k by rw [neg_eq_neg_one_mul, mul_zpow]]; ring

private lemma fockSTR_base_zero {qh x y : ℂ} (hqh : ‖qh‖ < 1) (hqh0 : qh ≠ 0)
    (hx_lo : ‖qh ^ 2‖ < ‖x‖) (hx_hi : ‖x‖ < 1) (hy_lo : ‖qh ^ 2‖ < ‖y‖) (hy_hi : ‖y‖ < 1)
    (hxy_lo : ‖qh ^ 2‖ < ‖x * y‖) :
    (∑' m : ℕ, fockV qh x 0 m * fockS qh m * fockV qh (-(qh ^ 2) / (x * y)) m 0 *
        fockV qh y 0 m) =
      fockSTRFactor qh x y * fockV qh (-(qh ^ 2) / y) 0 0 *
        fockV qh (x * y) 0 0 * fockV qh (-(qh ^ 2) / x) 0 0 := by
  set q := qh ^ 2; set z := -q / (x * y)
  have hq : ‖q‖ < 1 := norm_sq_lt_one hqh; have hq0 : q ≠ 0 := pow_ne_zero 2 hqh0
  have hx0 : x ≠ 0 := norm_pos_iff.mp (lt_of_le_of_lt (norm_nonneg _) hx_lo)
  have hy0 : y ≠ 0 := norm_pos_iff.mp (lt_of_le_of_lt (norm_nonneg _) hy_lo)
  have hz0 : z ≠ 0 := div_ne_zero (neg_ne_zero.mpr hq0) (mul_ne_zero hx0 hy0)
  have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx0; have hypos : 0 < ‖y‖ := norm_pos_iff.mpr hy0
  have hxy_hi : ‖x * y‖ < 1 := norm_mul_lt_one hx_hi hy_hi
  have hqx_lt : ‖q / x‖ < 1 := by rw [norm_div, div_lt_one hxpos]; exact hx_lo
  have hqy_lt : ‖q / y‖ < 1 := by rw [norm_div, div_lt_one hypos]; exact hy_lo
  have hqxy_lt : ‖q / (x * y)‖ < 1 := by
    rw [norm_div, div_lt_one (norm_pos_iff.mpr (mul_ne_zero hx0 hy0))]; exact hxy_lo
  have hq2x_lt : ‖q ^ 2 / x‖ < 1 := by
    rw [sq, mul_div_assoc]; exact norm_mul_lt_one hq hqx_lt
  have hq2y_lt : ‖q ^ 2 / y‖ < 1 := by
    rw [sq, mul_div_assoc]; exact norm_mul_lt_one hq hqy_lt
  have hq2z_eq : q ^ 2 / z = -q * x * y := by dsimp only [z]; field_simp [hq0, hx0, hy0]
  have hq2z_lt : ‖q ^ 2 / z‖ < 1 := by
    rw [hq2z_eq, show -q * x * y = (-q) * (x * y) by ring]
    exact norm_mul_lt_one (by rw [norm_neg]; exact hq) hxy_hi
  have hqne1 : q ≠ 1 := fun h => by rw [h, norm_one] at hq; exact lt_irrefl 1 hq
  have h65 := QCalculus.tsum_sixPhiFive (a := q) (b := x) (c := y) (d := z) (q := q)
    hqne1 hq hx0 hy0 hz0
    (by rw [show q * q / (x * y * z) = -q by dsimp only [z]; field_simp [hq0, hx0, hy0], norm_neg]
        exact hq)
    (by rw [show q * q / x = q ^ 2 / x by ring]
        exact qPochhammerInf_ne_zero_of_norm_lt_one hq hq2x_lt)
    (by rw [show q * q / y = q ^ 2 / y by ring]
        exact qPochhammerInf_ne_zero_of_norm_lt_one hq hq2y_lt)
    (by rw [show q * q / z = q ^ 2 / z by ring]
        exact qPochhammerInf_ne_zero_of_norm_lt_one hq hq2z_lt)
  have hterm : ∀ m : ℕ, fockV qh x 0 m * fockS qh m * fockV qh z m 0 * fockV qh y 0 m =
      (fockV qh x 0 0 * fockS qh 0 * fockV qh z 0 0 * fockV qh y 0 0) *
      (((1 - q * q ^ (2 * m)) / (1 - q)) * qPochhammer q q m * qPochhammer x q m *
        qPochhammer y q m * qPochhammer z q m /
        (qPochhammer q q m * qPochhammer (q * q / x) q m * qPochhammer (q * q / y) q m *
          qPochhammer (q * q / z) q m) * (q * q / (x * y * z)) ^ m) := fun m => by
    rw [fockV_symm qh z m 0,
      fockV_zero_nat_ratio hqh hqh0 hx0 (qPochhammerInf_ne_zero_of_norm_lt_one hq hq2x_lt) m,
      fockV_zero_nat_ratio hqh hqh0 hy0 (qPochhammerInf_ne_zero_of_norm_lt_one hq hq2y_lt) m,
      fockV_zero_nat_ratio hqh hqh0 hz0 (qPochhammerInf_ne_zero_of_norm_lt_one hq hq2z_lt) m,
      fockS_nat_ratio hqh hqh0 m]
    have hqqm : qPochhammer q q m ≠ 0 := by
      intro h; have hi := qPochhammerInf_eq_qPochhammer_mul hq q m
      rw [h, zero_mul] at hi; exact qPochhammerInf_ne_zero_of_norm_lt_one hq hq hi
    have hpow : (-q / x) ^ m * ((-1 : ℂ) * q⁻¹) ^ m * (-q / z) ^ m * (-q / y) ^ m =
        (q * q / (x * y * z)) ^ m := by
      rw [← mul_pow, ← mul_pow, ← mul_pow]; congr 1
      dsimp only [z]; field_simp [hq0, hx0, hy0]
    have hsq_eq : q * q = q ^ 2 := (sq q).symm
    rw [← hpow, hsq_eq]
    change fockV qh x 0 0 * ((-q / x) ^ m * (qPochhammer x q m / qPochhammer (q ^ 2 / x) q m)) *
        (fockS qh 0 * ((-1 * q⁻¹) ^ m * ((1 - q * q ^ (2 * m)) / (1 - q)))) *
        (fockV qh z 0 0 * ((-q / z) ^ m * (qPochhammer z q m / qPochhammer (q ^ 2 / z) q m))) *
        (fockV qh y 0 0 * ((-q / y) ^ m * (qPochhammer y q m / qPochhammer (q ^ 2 / y) q m))) = _
    set Qx := qPochhammer (q ^ 2 / x) q m; set Qy := qPochhammer (q ^ 2 / y) q m
    set Qz := qPochhammer (q ^ 2 / z) q m; set Pq := qPochhammer q q m
    set r1 := (-q / x) ^ m; set r2 := (-1 * q⁻¹) ^ m; set r3 := (-q / z) ^ m
    set r4 := (-q / y) ^ m; set s1 := (1 - q * q ^ (2 * m)) / (1 - q)
    have hcan : s1 * Pq * qPochhammer x q m * qPochhammer y q m * qPochhammer z q m /
        (Pq * Qx * Qy * Qz) =
        s1 * qPochhammer x q m * qPochhammer y q m * qPochhammer z q m / (Qx * Qy * Qz) := by
      rw [show s1 * Pq * qPochhammer x q m * qPochhammer y q m * qPochhammer z q m =
          Pq * (s1 * qPochhammer x q m * qPochhammer y q m * qPochhammer z q m) by ring,
        show Pq * Qx * Qy * Qz = Pq * (Qx * Qy * Qz) by ring, mul_div_mul_left _ _ hqqm]
    rw [hcan]; ring
  simp_rw [hterm, tsum_mul_left, h65]
  have hS0 : fockS qh 0 * qPochhammerInf (q * q) q / qPochhammerInf (-q) q = normFock qh := by
    rw [fockS_def, qBracket_def, normFock_def, bigTheta4Const_eq_div hq]
    simp only [mul_zero, zero_add, zpow_zero, one_mul, zpow_one]
    have hshift : (1 - q) * qPochhammerInf (q * q) q = qPochhammerInf q q :=
      (qPochhammerInf_eq_mul_shift hq q).symm
    have hbr : qh - qh⁻¹ = -qh⁻¹ * (1 - q) := by
      change _ = -qh⁻¹ * (1 - qh ^ 2); field_simp [hqh0]; ring
    rw [hbr, mul_assoc, hshift]; ring
  rw [fockV_zero_zero hqh hx0 (qPochhammerInf_ne_zero_of_norm_lt_one hq hqx_lt),
    fockV_zero_zero hqh hy0 (qPochhammerInf_ne_zero_of_norm_lt_one hq hqy_lt),
    fockV_zero_zero hqh hz0 (by
      rw [show q / z = -(x * y) by dsimp only [z]; field_simp [hq0, hx0, hy0]]
      exact qPochhammerInf_ne_zero_of_norm_lt_one hq (by rw [norm_neg]; exact hxy_hi)),
    fockV_zero_zero hqh (div_ne_zero (neg_ne_zero.mpr hq0) hy0) (by
      rw [show q / (-q / y) = -y by field_simp [hq0, hy0]]
      exact qPochhammerInf_ne_zero_of_norm_lt_one hq (by rw [norm_neg]; exact hy_hi)),
    fockV_zero_zero hqh (mul_ne_zero hx0 hy0)
      (qPochhammerInf_ne_zero_of_norm_lt_one hq hqxy_lt),
    fockV_zero_zero hqh (div_ne_zero (neg_ne_zero.mpr hq0) hx0) (by
      rw [show q / (-q / x) = -x by field_simp [hq0, hx0]]
      exact qPochhammerInf_ne_zero_of_norm_lt_one hq (by rw [norm_neg]; exact hx_hi)),
    fockSTRFactor_def, fockKappa_def, fockKappa_def, fockKappa_def]
  have he1 : q * q / (x * y * z) = -q := by dsimp only [z]; field_simp [hq0, hx0, hy0]
  have he2 : q * q / (x * y) = q ^ 2 / (x * y) := by ring
  have he3 : q * q / (x * z) = -q * y := by dsimp only [z]; field_simp [hq0, hx0, hy0]
  have he4 : q * q / (y * z) = -q * x := by dsimp only [z]; field_simp [hq0, hx0, hy0]
  have he5 : q * q / x = q ^ 2 / x := by ring
  have he6 : q * q / y = q ^ 2 / y := by ring
  have he7 : q * q / z = q ^ 2 / z := by ring
  have he8 : -q / z = x * y := by dsimp only [z]; field_simp [hq0, hx0, hy0]
  have he9 : q ^ 2 / (-q / y) = -q * y := by field_simp [hq0, hy0]
  have he10 : -q / (-q / y) = y := by field_simp [hq0, hy0]
  have he11 : q ^ 2 / (-q / x) = -q * x := by field_simp [hq0, hx0]
  have he12 : -q / (-q / x) = x := by field_simp [hq0, hx0]
  change ((normFock qh)⁻¹ * (qPochhammerInf (q ^ 2 / x) q / qPochhammerInf (-q / x) q) *
        fockS qh 0 *
        ((normFock qh)⁻¹ * (qPochhammerInf (q ^ 2 / z) q / qPochhammerInf (-q / z) q)) *
        ((normFock qh)⁻¹ * (qPochhammerInf (q ^ 2 / y) q / qPochhammerInf (-q / y) q))) *
      (qPochhammerInf (q * q) q * qPochhammerInf (q * q / (x * y)) q *
        qPochhammerInf (q * q / (x * z)) q * qPochhammerInf (q * q / (y * z)) q /
        (qPochhammerInf (q * q / x) q * qPochhammerInf (q * q / y) q *
          qPochhammerInf (q * q / z) q * qPochhammerInf (q * q / (x * y * z)) q)) =
    normFock qh * (qPochhammerInf x q / qPochhammerInf (-q / x) q) *
      (qPochhammerInf y q / qPochhammerInf (-q / y) q) *
      (qPochhammerInf z q / qPochhammerInf (-q / z) q) *
      ((normFock qh)⁻¹ * (qPochhammerInf (q ^ 2 / (-q / y)) q / qPochhammerInf (-q / (-q / y)) q)) *
      ((normFock qh)⁻¹ * (qPochhammerInf (q ^ 2 / (x * y)) q / qPochhammerInf z q)) *
      ((normFock qh)⁻¹ * (qPochhammerInf (q ^ 2 / (-q / x)) q / qPochhammerInf (-q / (-q / x)) q))
  rw [he1, he2, he3, he4, he5, he6, he7, he8, he9, he10, he11, he12]
  have hn1 : qPochhammerInf (q ^ 2 / x) q ≠ 0 := qPochhammerInf_ne_zero_of_norm_lt_one hq hq2x_lt
  have hn2 : qPochhammerInf (q ^ 2 / y) q ≠ 0 := qPochhammerInf_ne_zero_of_norm_lt_one hq hq2y_lt
  have hn3 : qPochhammerInf (q ^ 2 / z) q ≠ 0 := qPochhammerInf_ne_zero_of_norm_lt_one hq hq2z_lt
  have hn4 : qPochhammerInf (-q / x) q ≠ 0 :=
    qPochhammerInf_ne_zero_of_norm_lt_one hq (by rw [neg_div, norm_neg]; exact hqx_lt)
  have hn5 : qPochhammerInf (-q / y) q ≠ 0 :=
    qPochhammerInf_ne_zero_of_norm_lt_one hq (by rw [neg_div, norm_neg]; exact hqy_lt)
  have hn6 : qPochhammerInf (x * y) q ≠ 0 := qPochhammerInf_ne_zero_of_norm_lt_one hq hxy_hi
  have hn7 : qPochhammerInf (-q) q ≠ 0 :=
    qPochhammerInf_ne_zero_of_norm_lt_one hq (by rw [norm_neg]; exact hq)
  have hn8 : qPochhammerInf x q ≠ 0 := qPochhammerInf_ne_zero_of_norm_lt_one hq hx_hi
  have hn9 : qPochhammerInf y q ≠ 0 := qPochhammerInf_ne_zero_of_norm_lt_one hq hy_hi
  have hn10 : qPochhammerInf z q ≠ 0 := by
    refine qPochhammerInf_ne_zero_of_norm_lt_one hq ?_
    dsimp only [z]; rw [neg_div, norm_neg]; exact hqxy_lt
  have hNF : normFock qh ≠ 0 := normFock_ne_zero hqh hqh0
  have hS0' : fockS qh 0 * qPochhammerInf (q * q) q = normFock qh * qPochhammerInf (-q) q := by
    rw [← hS0]; field_simp [hn7]
  set P1 := qPochhammerInf (q ^ 2 / x) q; set P2 := qPochhammerInf (q ^ 2 / y) q
  set P3 := qPochhammerInf (q ^ 2 / z) q; set P4 := qPochhammerInf (-q / x) q
  set P5 := qPochhammerInf (-q / y) q; set P6 := qPochhammerInf (x * y) q
  set P7 := qPochhammerInf (-q) q; set P8 := qPochhammerInf x q
  set P9 := qPochhammerInf y q; set P10 := qPochhammerInf z q
  set Q1 := qPochhammerInf (q * q) q; set Q2 := qPochhammerInf (q ^ 2 / (x * y)) q
  set Q3 := qPochhammerInf (-q * y) q; set Q4 := qPochhammerInf (-q * x) q
  field_simp [hn1, hn2, hn3, hn4, hn5, hn6, hn7, hn8, hn9, hn10, hNF]
  linear_combination Q2 * Q3 * Q4 * hS0'

private lemma fockV_req_pair {qh w : ℂ} (hqh : ‖qh‖ < 1) (hqh0 : qh ≠ 0) (hw : w ≠ 0) (m n : ℤ) :
    ((qh ^ (2 * m + 1) - qh ^ (2 * n + 1) * (qh ^ 2 / w)) * fockV qh w (m - 1) n =
      (qh ^ (2 * n + 1) - qh ^ (2 * m + 1) * (qh ^ 2 / w)) * fockV qh w m (n - 1)) ∧
    ((1 - qh ^ (2 * m + 1) * qh ^ (2 * n + 1) * (qh ^ 2 / w)) * fockV qh w m (n + 1) =
      (qh ^ (2 * m + 1) * qh ^ (2 * n + 1) - qh ^ 2 / w) * fockV qh w (m - 1) n) := by
  have hreq := fockV_satisfiesVReq hqh hqh0 (Units.mk0 w hw) 1
  have h1 := hreq.req1 m n; have h2 := hreq.req2 m n
  simp only [Units.val_mk0, Units.val_one, mul_one, div_one, neg_neg, one_mul, neg_mul] at h1 h2
  exact ⟨h1, neg_inj.mp h2⟩

private lemma fockV_intertwine_tri {qh w : ℂ} (hqh : ‖qh‖ < 1) (hqh0 : qh ≠ 0)
    (hlo : ‖qh ^ 2‖ < ‖w‖) (hhi : ‖w‖ < 1) (m n : ℤ) :
    let q := qh ^ 2; let ξ : ℤ → ℂ := fun k => qh ^ (2 * k + 1)
    ((qBracket (ξ m))⁻¹ * (fockV qh w (m + 1) n - fockV qh w (m - 1) n) =
      (qBracket (ξ n))⁻¹ * (fockV qh w m (n + 1) - fockV qh w m (n - 1))) ∧
    (w * (qBracket (ξ m))⁻¹ * ((ξ m)⁻¹ * fockV qh w (m + 1) n - ξ m * fockV qh w (m - 1) n) =
      q * (qBracket (ξ n))⁻¹ * (ξ n * fockV qh w m (n + 1) - (ξ n)⁻¹ * fockV qh w m (n - 1))) ∧
    (q * (qBracket (ξ m))⁻¹ * (ξ m * fockV qh w (m + 1) n - (ξ m)⁻¹ * fockV qh w (m - 1) n) =
      w * (qBracket (ξ n))⁻¹ * ((ξ n)⁻¹ * fockV qh w m (n + 1) - ξ n * fockV qh w m (n - 1))) := by
  intro q ξ
  have hq0 : q ≠ 0 := pow_ne_zero 2 hqh0
  have hw0 : w ≠ 0 := norm_pos_iff.mp (lt_of_le_of_lt (norm_nonneg _) hlo)
  have hI := fockV_vIntertwines hqh hqh0 hlo hhi
  refine ⟨?_, ?_, ?_⟩
  · have h := hI.k0 m n
    simp only [Units.val_mk0, inv_one, one_mul, neg_mul, inv_neg, sub_neg_eq_add] at h
    linear_combination h
  · have h := hI.em m n
    simp only [Units.val_mk0, Units.val_one, inv_one, one_mul, mul_one, neg_mul, inv_neg,
      sub_neg_eq_add] at h
    have hqq : q * q⁻¹ = 1 := mul_inv_cancel₀ hq0
    linear_combination q * h - w * (qBracket (ξ m))⁻¹ *
      ((ξ m)⁻¹ * fockV qh w (m + 1) n - ξ m * fockV qh w (m - 1) n) * hqq
  · have h := hI.ep m n
    simp only [Units.val_mk0, Units.val_one, inv_one, one_mul, mul_one, neg_mul, inv_neg,
      sub_neg_eq_add] at h
    have hww : w * w⁻¹ = 1 := mul_inv_cancel₀ hw0
    linear_combination (-w) * h - q * (qBracket (ξ m))⁻¹ *
      (ξ m * fockV qh w (m + 1) n - (ξ m)⁻¹ * fockV qh w (m - 1) n) * hww

private lemma tsum_sbp_quad {F G : ℤ → ℂ} {c1 c2 c3 c4 r1 r2 r3 r4 : ℂ}
    (hr1 : r1 ≠ 0) (hr2 : r2 ≠ 0) (hr3 : r3 ≠ 0) (hr4 : r4 ≠ 0)
    (hs1 : Summable fun k : ℤ => r1 ^ k * F (k + 1) * G k)
    (hs2 : Summable fun k : ℤ => r2 ^ k * F (k + 1) * G k)
    (hs3 : Summable fun k : ℤ => r3 ^ k * F (k - 1) * G k)
    (hs4 : Summable fun k : ℤ => r4 ^ k * F (k - 1) * G k)
    (ht1 : Summable fun k : ℤ => r1 ^ k * F k * G (k - 1))
    (ht2 : Summable fun k : ℤ => r2 ^ k * F k * G (k - 1))
    (ht3 : Summable fun k : ℤ => r3 ^ k * F k * G (k + 1))
    (ht4 : Summable fun k : ℤ => r4 ^ k * F k * G (k + 1)) :
    (∑' k : ℤ, (c1 * (r1 ^ k * F (k + 1) * G k) + c2 * (r2 ^ k * F (k + 1) * G k) -
        c3 * (r3 ^ k * F (k - 1) * G k) - c4 * (r4 ^ k * F (k - 1) * G k))) =
      ∑' k : ℤ, ((c1 * r1⁻¹) * (r1 ^ k * F k * G (k - 1)) +
        (c2 * r2⁻¹) * (r2 ^ k * F k * G (k - 1)) -
        (c3 * r3) * (r3 ^ k * F k * G (k + 1)) -
        (c4 * r4) * (r4 ^ k * F k * G (k + 1))) := by
  have hs12 := (hs1.mul_left c1).add (hs2.mul_left c2)
  have ht12 := (ht1.mul_left (c1 * r1⁻¹)).add (ht2.mul_left (c2 * r2⁻¹))
  rw [(hs12.sub (hs3.mul_left c3)).tsum_sub (hs4.mul_left c4), hs12.tsum_sub (hs3.mul_left c3),
    (hs1.mul_left c1).tsum_add (hs2.mul_left c2),
    (ht12.sub (ht3.mul_left (c3 * r3))).tsum_sub (ht4.mul_left (c4 * r4)),
    ht12.tsum_sub (ht3.mul_left (c3 * r3)),
    (ht1.mul_left (c1 * r1⁻¹)).tsum_add (ht2.mul_left (c2 * r2⁻¹)),
    tsum_mul_left, tsum_mul_left, tsum_mul_left, tsum_mul_left, tsum_mul_left, tsum_mul_left,
    tsum_mul_left, tsum_mul_left, (tsum_shift_sbp (F := F) (G := G) hr1).1,
    (tsum_shift_sbp (F := F) (G := G) hr2).1, (tsum_shift_sbp (F := F) (G := G) hr3).2,
    (tsum_shift_sbp (F := F) (G := G) hr4).2]
  ring

private lemma fockSTR_lhs_diffeq {qh x y : ℂ} (hqh : ‖qh‖ < 1) (hqh0 : qh ≠ 0)
    (hx_lo : ‖qh ^ 2‖ < ‖x‖) (hx_hi : ‖x‖ < 1) (hy_lo : ‖qh ^ 2‖ < ‖y‖) (hy_hi : ‖y‖ < 1)
    (hxy_lo : ‖qh ^ 2‖ < ‖x * y‖) (a b c : ℤ) :
    let q := qh ^ 2
    let ξ : ℤ → ℂ := fun k => qh ^ (2 * k + 1)
    let L : ℤ → ℤ → ℤ → ℂ := fun i j l =>
      ∑' m : ℕ, fockV qh x i m * fockS qh m * fockV qh (-q / (x * y)) m l * fockV qh y j m
    x * (qBracket (ξ a))⁻¹ *
        (((ξ a)⁻¹ + q * y * ξ c) * L (a + 1) b (c + 1) -
          (ξ a + q * y * ξ c) * L (a - 1) b (c + 1)) =
      q * (qBracket (ξ b))⁻¹ *
        ((ξ c + x * ξ b) * L a (b + 1) c - (ξ c + x * (ξ b)⁻¹) * L a (b - 1) c) ∧
    (qBracket (ξ a))⁻¹ *
        ((1 + q * y * ξ c * ξ a) * L (a + 1) b (c + 1) -
          (1 + q * y * ξ c * (ξ a)⁻¹) * L (a - 1) b (c + 1)) =
      y * (qBracket (ξ b))⁻¹ *
        ((x + ξ c * (ξ b)⁻¹) * L a (b + 1) c - (x + ξ c * ξ b) * L a (b - 1) c) := by
  intro q ξ L
  have hq : ‖q‖ < 1 := norm_sq_lt_one hqh; have hq0 : q ≠ 0 := pow_ne_zero 2 hqh0
  have hx0 : x ≠ 0 := norm_pos_iff.mp (lt_of_le_of_lt (norm_nonneg _) hx_lo)
  have hy0 : y ≠ 0 := norm_pos_iff.mp (lt_of_le_of_lt (norm_nonneg _) hy_lo)
  have hz0 : -q / (x * y) ≠ 0 := div_ne_zero (neg_ne_zero.mpr hq0) (mul_ne_zero hx0 hy0)
  have hqpos : 0 < ‖q‖ := norm_pos_iff.mpr hq0
  have h2L : ∀ i j l, (2 : ℂ) * L i j l =
      ∑' k : ℤ, fockV qh x i k * fockS qh k * fockV qh (-q / (x * y)) k l * fockV qh y j k :=
    fun i j l => (tsum_int_eq_two_mul_nat
      (fockSTR_summable_int hqh hqh0 hx_lo hx_hi hy_lo hy_hi hxy_lo i j l) fun k => by
        rw [fockV_reflect_right, fockS_reflect, fockV_reflect_left, fockV_reflect_right]).symm
  have hIx := fockV_vIntertwines hqh hqh0 hx_lo hx_hi
  have hIy := fockV_vIntertwines hqh hqh0 hy_lo hy_hi
  have hξ_step : ∀ k : ℤ, ξ (k + 1) = q * ξ k := fun k => by
    dsimp only [ξ, q]; rw [← zpow_natCast qh 2, ← zpow_add₀ hqh0]; congr 1; ring
  have hξ_ne : ∀ k : ℤ, ξ k ≠ 0 := fun k => zpow_ne_zero _ hqh0
  have hS_br : ∀ k : ℤ, fockS qh k * (qBracket (ξ k))⁻¹ = (-1 : ℂ) ^ k := fun k => by
    rw [fockS_def, mul_assoc, mul_inv_cancel₀ (qBracket_qh_ne_zero hqh hqh0 k), mul_one]
  have hA1 : ∀ k : ℤ, (ξ k + q * x * y * ξ c) * fockV qh (-q / (x * y)) (k - 1) (c + 1) =
      (q * ξ c + x * y * ξ k) * fockV qh (-q / (x * y)) k c := fun k => by
    have h := (fockV_req_pair hqh hqh0 hz0 k (c + 1)).1
    rw [show q / (-q / (x * y)) = -(x * y) by field_simp [hq0, hx0, hy0],
      show qh ^ (2 * (c + 1) + 1) = q * ξ c from hξ_step c] at h
    convert h using 2 <;> ring
  have hA2 : ∀ k : ℤ, (1 + q * x * y * ξ c * ξ k) * fockV qh (-q / (x * y)) (k + 1) (c + 1) =
      (q * ξ c * ξ k + x * y) * fockV qh (-q / (x * y)) k c := fun k => by
    have h := (fockV_req_pair hqh hqh0 hz0 (c + 1) k).2
    rw [show q / (-q / (x * y)) = -(x * y) by field_simp [hq0, hx0, hy0],
      show qh ^ (2 * (c + 1) + 1) = q * ξ c from hξ_step c,
      show c + 1 - 1 = c by ring, fockV_symm qh (-q / (x * y)) (c + 1) (k + 1),
      fockV_symm qh (-q / (x * y)) c k] at h
    convert h using 2 <;> ring
  have hq_le_qi : ‖q‖ ≤ ‖q‖⁻¹ := le_trans hq.le ((one_le_inv₀ hqpos).mpr hq.le)
  have hS : ∀ (sx s : ℤ) (r : ℂ), ‖q‖ ≤ ‖r‖ → ‖r‖ ≤ ‖q‖⁻¹ →
      Summable (fun k : ℤ => r ^ k * fockV qh x a (k + sx) *
        (fockV qh (-q / (x * y)) (k + s) (c + 1) * fockV qh y b (k + s))) :=
    fun sx s r h1 h2 => (fockSTR_summable_shift hqh hqh0 hx_lo hx_hi hy_lo hy_hi hxy_lo
      a b (c + 1) sx s s r h1 h2).congr fun k => by ring
  have hS_sub : ∀ (sx s : ℤ) (r : ℂ), ‖q‖ ≤ ‖r‖ → ‖r‖ ≤ ‖q‖⁻¹ →
      Summable (fun k : ℤ => r ^ k * fockV qh x a (k - sx) *
        (fockV qh (-q / (x * y)) (k - s) (c + 1) * fockV qh y b (k - s))) :=
    fun sx s r h1 h2 => (hS (-sx) (-s) r h1 h2).congr fun k => by simp [sub_eq_add_neg]
  have hr_q : ‖q‖ ≤ ‖-q‖ ∧ ‖-q‖ ≤ ‖q‖⁻¹ := ⟨by rw [norm_neg], by rw [norm_neg]; exact hq_le_qi⟩
  have hr_qi : ‖q‖ ≤ ‖-q⁻¹‖ ∧ ‖-q⁻¹‖ ≤ ‖q‖⁻¹ :=
    ⟨by rw [norm_neg, norm_inv]; exact hq_le_qi, by rw [norm_neg, norm_inv]⟩
  have hr_1 : ‖q‖ ≤ ‖(-1 : ℂ)‖ ∧ ‖(-1 : ℂ)‖ ≤ ‖q‖⁻¹ :=
    ⟨by simpa using hq.le, by simpa using (one_le_inv₀ hqpos).mpr hq.le⟩
  have hξk_q : ∀ k : ℤ, (-1 : ℂ) ^ k * ξ k = qh * (-q) ^ k := fun k => by
    dsimp only [ξ, q]
    rw [show (-q) ^ k = (-1 : ℂ) ^ k * (qh ^ 2) ^ k by rw [neg_eq_neg_one_mul, mul_zpow],
      ← zpow_natCast qh 2, ← zpow_mul, mul_left_comm, mul_comm qh, ← zpow_add_one₀ hqh0]
    congr 2
  have hξki_q : ∀ k : ℤ, (-1 : ℂ) ^ k * (ξ k)⁻¹ = qh⁻¹ * (-q⁻¹) ^ k := fun k => by
    dsimp only [ξ, q]
    rw [show (-q⁻¹) ^ k = (-1 : ℂ) ^ k * ((qh ^ 2)⁻¹) ^ k by rw [neg_eq_neg_one_mul, mul_zpow],
      inv_zpow, ← zpow_neg, ← zpow_natCast qh 2, ← zpow_mul, ← zpow_neg,
      mul_left_comm, ← zpow_neg_one, ← zpow_add₀ hqh0]
    congr 2; ring
  have hVx_k0 : ∀ k, (qBracket (ξ a))⁻¹ * (fockV qh x (a + 1) k - fockV qh x (a - 1) k) =
      (qBracket (ξ k))⁻¹ * (fockV qh x a (k + 1) - fockV qh x a (k - 1)) :=
    fun k => (fockV_intertwine_tri hqh hqh0 hx_lo hx_hi a k).1
  have hVx_em : ∀ k, x * (qBracket (ξ a))⁻¹ *
        ((ξ a)⁻¹ * fockV qh x (a + 1) k - ξ a * fockV qh x (a - 1) k) =
      q * (qBracket (ξ k))⁻¹ *
        (ξ k * fockV qh x a (k + 1) - (ξ k)⁻¹ * fockV qh x a (k - 1)) :=
    fun k => (fockV_intertwine_tri hqh hqh0 hx_lo hx_hi a k).2.1
  have hVx_ep : ∀ k, q * (qBracket (ξ a))⁻¹ *
        (ξ a * fockV qh x (a + 1) k - (ξ a)⁻¹ * fockV qh x (a - 1) k) =
      x * (qBracket (ξ k))⁻¹ *
        ((ξ k)⁻¹ * fockV qh x a (k + 1) - ξ k * fockV qh x a (k - 1)) :=
    fun k => (fockV_intertwine_tri hqh hqh0 hx_lo hx_hi a k).2.2
  have hVy_k0 : ∀ k, (qBracket (ξ b))⁻¹ * (fockV qh y (b + 1) k - fockV qh y (b - 1) k) =
      (qBracket (ξ k))⁻¹ * (fockV qh y b (k + 1) - fockV qh y b (k - 1)) :=
    fun k => (fockV_intertwine_tri hqh hqh0 hy_lo hy_hi b k).1
  have hVy_em : ∀ k, y * (qBracket (ξ b))⁻¹ *
        ((ξ b)⁻¹ * fockV qh y (b + 1) k - ξ b * fockV qh y (b - 1) k) =
      q * (qBracket (ξ k))⁻¹ *
        (ξ k * fockV qh y b (k + 1) - (ξ k)⁻¹ * fockV qh y b (k - 1)) :=
    fun k => (fockV_intertwine_tri hqh hqh0 hy_lo hy_hi b k).2.1
  have hVy_ep : ∀ k, q * (qBracket (ξ b))⁻¹ *
        (ξ b * fockV qh y (b + 1) k - (ξ b)⁻¹ * fockV qh y (b - 1) k) =
      y * (qBracket (ξ k))⁻¹ *
        ((ξ k)⁻¹ * fockV qh y b (k + 1) - ξ k * fockV qh y b (k - 1)) :=
    fun k => (fockV_intertwine_tri hqh hqh0 hy_lo hy_hi b k).2.2
  have hInt1 := fockSTR_summable_int hqh hqh0 hx_lo hx_hi hy_lo hy_hi hxy_lo (a + 1) b (c + 1)
  have hInt2 := fockSTR_summable_int hqh hqh0 hx_lo hx_hi hy_lo hy_hi hxy_lo (a - 1) b (c + 1)
  have hInt3 := fockSTR_summable_int hqh hqh0 hx_lo hx_hi hy_lo hy_hi hxy_lo a (b + 1) c
  have hInt4 := fockSTR_summable_int hqh hqh0 hx_lo hx_hi hy_lo hy_hi hxy_lo a (b - 1) c
  have hnq : -q ≠ 0 := neg_ne_zero.mpr hq0
  have hnqi : -q⁻¹ ≠ 0 := neg_ne_zero.mpr (inv_ne_zero hq0)
  have hn1 : (-1 : ℂ) ≠ 0 := neg_ne_zero.mpr one_ne_zero
  let G : ℤ → ℂ := fun k => fockV qh (-q / (x * y)) k (c + 1) * fockV qh y b k
  constructor
  · apply mul_left_cancel₀ (two_ne_zero : (2 : ℂ) ≠ 0)
    have hL : (2 : ℂ) * (x * (qBracket (ξ a))⁻¹ * (((ξ a)⁻¹ + q * y * ξ c) * L (a + 1) b (c + 1) -
          (ξ a + q * y * ξ c) * L (a - 1) b (c + 1))) =
        ∑' k : ℤ, ((q * qh) * ((-q) ^ k * fockV qh x a (k + 1) * G k) +
          (q * x * y * ξ c) * ((-1 : ℂ) ^ k * fockV qh x a (k + 1) * G k) -
          (q * qh⁻¹) * ((-q⁻¹) ^ k * fockV qh x a (k - 1) * G k) -
          (q * x * y * ξ c) * ((-1 : ℂ) ^ k * fockV qh x a (k - 1) * G k)) := by
      rw [show (2 : ℂ) * (x * (qBracket (ξ a))⁻¹ * (((ξ a)⁻¹ + q * y * ξ c) * L (a + 1) b (c + 1) -
            (ξ a + q * y * ξ c) * L (a - 1) b (c + 1))) =
          (x * (qBracket (ξ a))⁻¹ * ((ξ a)⁻¹ + q * y * ξ c)) * (2 * L (a + 1) b (c + 1)) -
          (x * (qBracket (ξ a))⁻¹ * (ξ a + q * y * ξ c)) * (2 * L (a - 1) b (c + 1)) by ring,
        h2L, h2L, ← tsum_mul_left, ← tsum_mul_left,
        ← (hInt1.mul_left _).tsum_sub (hInt2.mul_left _)]
      refine tsum_congr fun k => ?_
      have hc : x * (qBracket (ξ a))⁻¹ * ((ξ a)⁻¹ + q * y * ξ c) * fockV qh x (a + 1) k -
          x * (qBracket (ξ a))⁻¹ * (ξ a + q * y * ξ c) * fockV qh x (a - 1) k =
          q * (qBracket (ξ k))⁻¹ * ((ξ k + x * y * ξ c) * fockV qh x a (k + 1) -
            ((ξ k)⁻¹ + x * y * ξ c) * fockV qh x a (k - 1)) := by
        linear_combination hVx_em k + q * x * y * ξ c * hVx_k0 k
      dsimp only [G]
      calc _ = (x * (qBracket (ξ a))⁻¹ * ((ξ a)⁻¹ + q * y * ξ c) * fockV qh x (a + 1) k -
            x * (qBracket (ξ a))⁻¹ * (ξ a + q * y * ξ c) * fockV qh x (a - 1) k) *
            fockS qh k * fockV qh (-q / (x * y)) k (c + 1) * fockV qh y b k := by ring
        _ = q * (fockS qh k * (qBracket (ξ k))⁻¹) *
            ((ξ k + x * y * ξ c) * fockV qh x a (k + 1) -
              ((ξ k)⁻¹ + x * y * ξ c) * fockV qh x a (k - 1)) *
            fockV qh (-q / (x * y)) k (c + 1) * fockV qh y b k := by rw [hc]; ring
        _ = _ := by
          rw [hS_br k]
          linear_combination q * fockV qh x a (k + 1) * fockV qh (-q / (x * y)) k (c + 1) *
            fockV qh y b k * hξk_q k - q * fockV qh x a (k - 1) *
            fockV qh (-q / (x * y)) k (c + 1) * fockV qh y b k * hξki_q k
    have hR : (2 : ℂ) * (q * (qBracket (ξ b))⁻¹ *
          ((ξ c + x * ξ b) * L a (b + 1) c - (ξ c + x * (ξ b)⁻¹) * L a (b - 1) c)) =
        ∑' k : ℤ, ((q * ξ c) * ((-1 : ℂ) ^ k * fockV qh x a k *
            (fockV qh (-q / (x * y)) k c * fockV qh y b (k + 1))) +
          (x * y * qh⁻¹) * ((-q⁻¹) ^ k * fockV qh x a k *
            (fockV qh (-q / (x * y)) k c * fockV qh y b (k + 1))) -
          (q * ξ c) * ((-1 : ℂ) ^ k * fockV qh x a k *
            (fockV qh (-q / (x * y)) k c * fockV qh y b (k - 1))) -
          (x * y * qh) * ((-q) ^ k * fockV qh x a k *
            (fockV qh (-q / (x * y)) k c * fockV qh y b (k - 1)))) := by
      rw [show (2 : ℂ) * (q * (qBracket (ξ b))⁻¹ *
            ((ξ c + x * ξ b) * L a (b + 1) c - (ξ c + x * (ξ b)⁻¹) * L a (b - 1) c)) =
          (q * (qBracket (ξ b))⁻¹ * (ξ c + x * ξ b)) * (2 * L a (b + 1) c) -
          (q * (qBracket (ξ b))⁻¹ * (ξ c + x * (ξ b)⁻¹)) * (2 * L a (b - 1) c) by ring,
        h2L, h2L, ← tsum_mul_left, ← tsum_mul_left,
        ← (hInt3.mul_left _).tsum_sub (hInt4.mul_left _)]
      refine tsum_congr fun k => ?_
      have hc : q * (qBracket (ξ b))⁻¹ * (ξ c + x * ξ b) * fockV qh y (b + 1) k -
          q * (qBracket (ξ b))⁻¹ * (ξ c + x * (ξ b)⁻¹) * fockV qh y (b - 1) k =
          (qBracket (ξ k))⁻¹ * ((q * ξ c + x * y * (ξ k)⁻¹) * fockV qh y b (k + 1) -
            (q * ξ c + x * y * ξ k) * fockV qh y b (k - 1)) := by
        linear_combination q * ξ c * hVy_k0 k + x * hVy_ep k
      calc _ = fockV qh x a k * fockS qh k * fockV qh (-q / (x * y)) k c *
            (q * (qBracket (ξ b))⁻¹ * (ξ c + x * ξ b) * fockV qh y (b + 1) k -
              q * (qBracket (ξ b))⁻¹ * (ξ c + x * (ξ b)⁻¹) * fockV qh y (b - 1) k) := by ring
        _ = (fockS qh k * (qBracket (ξ k))⁻¹) * fockV qh x a k * fockV qh (-q / (x * y)) k c *
            ((q * ξ c + x * y * (ξ k)⁻¹) * fockV qh y b (k + 1) -
              (q * ξ c + x * y * ξ k) * fockV qh y b (k - 1)) := by rw [hc]; ring
        _ = _ := by
          rw [hS_br k]
          linear_combination x * y * fockV qh x a k * fockV qh (-q / (x * y)) k c *
            fockV qh y b (k + 1) * hξki_q k - x * y * fockV qh x a k *
            fockV qh (-q / (x * y)) k c * fockV qh y b (k - 1) * hξk_q k
    rw [hL, hR, tsum_sbp_quad (F := fockV qh x a) (G := G) hnq hn1 hnqi hn1
      (by simpa [G] using hS 1 0 (-q) hr_q.1 hr_q.2)
      (by simpa [G] using hS 1 0 (-1) hr_1.1 hr_1.2)
      (by simpa [G] using hS_sub 1 0 (-q⁻¹) hr_qi.1 hr_qi.2)
      (by simpa [G] using hS_sub 1 0 (-1) hr_1.1 hr_1.2)
      (by simpa [G] using hS_sub 0 1 (-q) hr_q.1 hr_q.2)
      (by simpa [G] using hS_sub 0 1 (-1) hr_1.1 hr_1.2)
      (by simpa [G] using hS 0 1 (-q⁻¹) hr_qi.1 hr_qi.2)
      (by simpa [G] using hS 0 1 (-1) hr_1.1 hr_1.2)]
    refine tsum_congr fun k => ?_
    dsimp only [G]
    have hA2' : ((ξ k)⁻¹ + q * x * y * ξ c) * fockV qh (-q / (x * y)) (k + 1) (c + 1) =
        (q * ξ c + x * y * (ξ k)⁻¹) * fockV qh (-q / (x * y)) k c :=
      mul_left_cancel₀ (hξ_ne k) (by
        have hi : ξ k * (ξ k)⁻¹ = 1 := mul_inv_cancel₀ (hξ_ne k)
        linear_combination hA2 k + (fockV qh (-q / (x * y)) (k + 1) (c + 1) -
          x * y * fockV qh (-q / (x * y)) k c) * hi)
    have h1 : q * qh * (-q)⁻¹ = -qh := by field_simp [hq0]
    have h2 : q * x * y * ξ c * (-1 : ℂ)⁻¹ = -(q * x * y * ξ c) := by norm_num
    have h3 : q * qh⁻¹ * (-q⁻¹) = -qh⁻¹ := by field_simp [hq0]
    rw [h1, h2, h3]
    linear_combination (-1 : ℂ) ^ k * fockV qh x a k * fockV qh y b (k + 1) * hA2' -
      (-1 : ℂ) ^ k * fockV qh x a k * fockV qh y b (k - 1) * hA1 k -
      fockV qh x a k * (fockV qh (-q / (x * y)) (k + 1) (c + 1) -
        x * y * fockV qh (-q / (x * y)) k c) * fockV qh y b (k + 1) * hξki_q k +
      fockV qh x a k * (fockV qh (-q / (x * y)) (k - 1) (c + 1) -
        x * y * fockV qh (-q / (x * y)) k c) * fockV qh y b (k - 1) * hξk_q k
  · apply mul_left_cancel₀ (two_ne_zero : (2 : ℂ) ≠ 0)
    have hL : (2 : ℂ) * ((qBracket (ξ a))⁻¹ * ((1 + q * y * ξ c * ξ a) * L (a + 1) b (c + 1) -
          (1 + q * y * ξ c * (ξ a)⁻¹) * L (a - 1) b (c + 1))) =
        ∑' k : ℤ, ((1 : ℂ) * ((-1 : ℂ) ^ k * fockV qh x a (k + 1) * G k) +
          (x * y * ξ c * qh⁻¹) * ((-q⁻¹) ^ k * fockV qh x a (k + 1) * G k) -
          (1 : ℂ) * ((-1 : ℂ) ^ k * fockV qh x a (k - 1) * G k) -
          (x * y * ξ c * qh) * ((-q) ^ k * fockV qh x a (k - 1) * G k)) := by
      rw [show (2 : ℂ) * ((qBracket (ξ a))⁻¹ * ((1 + q * y * ξ c * ξ a) * L (a + 1) b (c + 1) -
            (1 + q * y * ξ c * (ξ a)⁻¹) * L (a - 1) b (c + 1))) =
          ((qBracket (ξ a))⁻¹ * (1 + q * y * ξ c * ξ a)) * (2 * L (a + 1) b (c + 1)) -
          ((qBracket (ξ a))⁻¹ * (1 + q * y * ξ c * (ξ a)⁻¹)) * (2 * L (a - 1) b (c + 1)) by ring,
        h2L, h2L, ← tsum_mul_left, ← tsum_mul_left,
        ← (hInt1.mul_left _).tsum_sub (hInt2.mul_left _)]
      refine tsum_congr fun k => ?_
      have hc : (qBracket (ξ a))⁻¹ * (1 + q * y * ξ c * ξ a) * fockV qh x (a + 1) k -
          (qBracket (ξ a))⁻¹ * (1 + q * y * ξ c * (ξ a)⁻¹) * fockV qh x (a - 1) k =
          (qBracket (ξ k))⁻¹ * ((1 + x * y * ξ c * (ξ k)⁻¹) * fockV qh x a (k + 1) -
            (1 + x * y * ξ c * ξ k) * fockV qh x a (k - 1)) := by
        linear_combination hVx_k0 k + y * ξ c * hVx_ep k
      dsimp only [G]
      calc _ = ((qBracket (ξ a))⁻¹ * (1 + q * y * ξ c * ξ a) * fockV qh x (a + 1) k -
            (qBracket (ξ a))⁻¹ * (1 + q * y * ξ c * (ξ a)⁻¹) * fockV qh x (a - 1) k) *
            fockS qh k * fockV qh (-q / (x * y)) k (c + 1) * fockV qh y b k := by ring
        _ = (fockS qh k * (qBracket (ξ k))⁻¹) *
            ((1 + x * y * ξ c * (ξ k)⁻¹) * fockV qh x a (k + 1) -
              (1 + x * y * ξ c * ξ k) * fockV qh x a (k - 1)) *
            fockV qh (-q / (x * y)) k (c + 1) * fockV qh y b k := by rw [hc]; ring
        _ = _ := by
          rw [hS_br k]
          linear_combination x * y * ξ c * fockV qh x a (k + 1) *
            fockV qh (-q / (x * y)) k (c + 1) * fockV qh y b k * hξki_q k -
            x * y * ξ c * fockV qh x a (k - 1) * fockV qh (-q / (x * y)) k (c + 1) *
            fockV qh y b k * hξk_q k
    have hR : (2 : ℂ) * (y * (qBracket (ξ b))⁻¹ *
          ((x + ξ c * (ξ b)⁻¹) * L a (b + 1) c - (x + ξ c * ξ b) * L a (b - 1) c)) =
        ∑' k : ℤ, ((x * y) * ((-1 : ℂ) ^ k * fockV qh x a k *
            (fockV qh (-q / (x * y)) k c * fockV qh y b (k + 1))) +
          (q * ξ c * qh) * ((-q) ^ k * fockV qh x a k *
            (fockV qh (-q / (x * y)) k c * fockV qh y b (k + 1))) -
          (x * y) * ((-1 : ℂ) ^ k * fockV qh x a k *
            (fockV qh (-q / (x * y)) k c * fockV qh y b (k - 1))) -
          (q * ξ c * qh⁻¹) * ((-q⁻¹) ^ k * fockV qh x a k *
            (fockV qh (-q / (x * y)) k c * fockV qh y b (k - 1)))) := by
      rw [show (2 : ℂ) * (y * (qBracket (ξ b))⁻¹ *
            ((x + ξ c * (ξ b)⁻¹) * L a (b + 1) c - (x + ξ c * ξ b) * L a (b - 1) c)) =
          (y * (qBracket (ξ b))⁻¹ * (x + ξ c * (ξ b)⁻¹)) * (2 * L a (b + 1) c) -
          (y * (qBracket (ξ b))⁻¹ * (x + ξ c * ξ b)) * (2 * L a (b - 1) c) by ring,
        h2L, h2L, ← tsum_mul_left, ← tsum_mul_left,
        ← (hInt3.mul_left _).tsum_sub (hInt4.mul_left _)]
      refine tsum_congr fun k => ?_
      have hc : y * (qBracket (ξ b))⁻¹ * (x + ξ c * (ξ b)⁻¹) * fockV qh y (b + 1) k -
          y * (qBracket (ξ b))⁻¹ * (x + ξ c * ξ b) * fockV qh y (b - 1) k =
          (qBracket (ξ k))⁻¹ * ((x * y + q * ξ c * ξ k) * fockV qh y b (k + 1) -
            (x * y + q * ξ c * (ξ k)⁻¹) * fockV qh y b (k - 1)) := by
        linear_combination x * y * hVy_k0 k + ξ c * hVy_em k
      calc _ = fockV qh x a k * fockS qh k * fockV qh (-q / (x * y)) k c *
            (y * (qBracket (ξ b))⁻¹ * (x + ξ c * (ξ b)⁻¹) * fockV qh y (b + 1) k -
              y * (qBracket (ξ b))⁻¹ * (x + ξ c * ξ b) * fockV qh y (b - 1) k) := by ring
        _ = (fockS qh k * (qBracket (ξ k))⁻¹) * fockV qh x a k * fockV qh (-q / (x * y)) k c *
            ((x * y + q * ξ c * ξ k) * fockV qh y b (k + 1) -
              (x * y + q * ξ c * (ξ k)⁻¹) * fockV qh y b (k - 1)) := by rw [hc]; ring
        _ = _ := by
          rw [hS_br k]
          linear_combination q * ξ c * fockV qh x a k * fockV qh (-q / (x * y)) k c *
            fockV qh y b (k + 1) * hξk_q k - q * ξ c * fockV qh x a k *
            fockV qh (-q / (x * y)) k c * fockV qh y b (k - 1) * hξki_q k
    rw [hL, hR, tsum_sbp_quad (F := fockV qh x a) (G := G) hn1 hnqi hn1 hnq
      (by simpa [G] using hS 1 0 (-1) hr_1.1 hr_1.2)
      (by simpa [G] using hS 1 0 (-q⁻¹) hr_qi.1 hr_qi.2)
      (by simpa [G] using hS_sub 1 0 (-1) hr_1.1 hr_1.2)
      (by simpa [G] using hS_sub 1 0 (-q) hr_q.1 hr_q.2)
      (by simpa [G] using hS_sub 0 1 (-1) hr_1.1 hr_1.2)
      (by simpa [G] using hS_sub 0 1 (-q⁻¹) hr_qi.1 hr_qi.2)
      (by simpa [G] using hS 0 1 (-1) hr_1.1 hr_1.2)
      (by simpa [G] using hS 0 1 (-q) hr_q.1 hr_q.2)]
    refine tsum_congr fun k => ?_
    dsimp only [G]
    have hA1' : (1 + q * x * y * ξ c * (ξ k)⁻¹) * fockV qh (-q / (x * y)) (k - 1) (c + 1) =
        (q * ξ c * (ξ k)⁻¹ + x * y) * fockV qh (-q / (x * y)) k c :=
      mul_left_cancel₀ (hξ_ne k) (by
        have hi : ξ k * (ξ k)⁻¹ = 1 := mul_inv_cancel₀ (hξ_ne k)
        linear_combination hA1 k + q * ξ c * (x * y * fockV qh (-q / (x * y)) (k - 1) (c + 1) -
          fockV qh (-q / (x * y)) k c) * hi)
    have h1 : (1 : ℂ) * (-1 : ℂ)⁻¹ = -1 := by norm_num
    have h2 : x * y * ξ c * qh⁻¹ * (-q⁻¹)⁻¹ = -(q * x * y * ξ c * qh⁻¹) := by field_simp [hq0]
    rw [h1, h2]
    linear_combination (-1 : ℂ) ^ k * fockV qh x a k * fockV qh y b (k + 1) * hA2 k -
      (-1 : ℂ) ^ k * fockV qh x a k * fockV qh y b (k - 1) * hA1' -
      q * ξ c * fockV qh x a k * (x * y * fockV qh (-q / (x * y)) (k + 1) (c + 1) -
        fockV qh (-q / (x * y)) k c) * fockV qh y b (k + 1) * hξk_q k +
      q * ξ c * fockV qh x a k * (x * y * fockV qh (-q / (x * y)) (k - 1) (c + 1) -
        fockV qh (-q / (x * y)) k c) * fockV qh y b (k - 1) * hξki_q k

private lemma fockSTR_rhs_diffeq {qh x y : ℂ} (hqh : ‖qh‖ < 1) (hqh0 : qh ≠ 0)
    (hx_lo : ‖qh ^ 2‖ < ‖x‖) (hx_hi : ‖x‖ < 1) (hy_lo : ‖qh ^ 2‖ < ‖y‖) (hy_hi : ‖y‖ < 1)
    (hxy_lo : ‖qh ^ 2‖ < ‖x * y‖) (a b c : ℤ) :
    let q := qh ^ 2
    let ξ : ℤ → ℂ := fun k => qh ^ (2 * k + 1)
    let R : ℤ → ℤ → ℤ → ℂ := fun i j l =>
      fockSTRFactor qh x y * fockV qh (-q / y) i l * fockV qh (x * y) i j * fockV qh (-q / x) j l
    x * (qBracket (ξ a))⁻¹ *
        (((ξ a)⁻¹ + q * y * ξ c) * R (a + 1) b (c + 1) -
          (ξ a + q * y * ξ c) * R (a - 1) b (c + 1)) =
      q * (qBracket (ξ b))⁻¹ *
        ((ξ c + x * ξ b) * R a (b + 1) c - (ξ c + x * (ξ b)⁻¹) * R a (b - 1) c) ∧
    (qBracket (ξ a))⁻¹ *
        ((1 + q * y * ξ c * ξ a) * R (a + 1) b (c + 1) -
          (1 + q * y * ξ c * (ξ a)⁻¹) * R (a - 1) b (c + 1)) =
      y * (qBracket (ξ b))⁻¹ *
        ((x + ξ c * (ξ b)⁻¹) * R a (b + 1) c - (x + ξ c * ξ b) * R a (b - 1) c) := by
  intro q ξ R
  have hq0 : q ≠ 0 := pow_ne_zero 2 hqh0
  have hx0 : x ≠ 0 := norm_pos_iff.mp (lt_of_le_of_lt (norm_nonneg _) hx_lo)
  have hy0 : y ≠ 0 := norm_pos_iff.mp (lt_of_le_of_lt (norm_nonneg _) hy_lo)
  have hxy_hi : ‖x * y‖ < 1 := norm_mul_lt_one hx_hi hy_hi
  have hIxy := fockV_vIntertwines hqh hqh0 hxy_lo hxy_hi
  have hξ_step : ∀ k : ℤ, ξ (k + 1) = q * ξ k := fun k => by
    dsimp only [ξ, q]; rw [← zpow_natCast qh 2, ← zpow_add₀ hqh0]; congr 1; ring
  have hξ_ne : ∀ k : ℤ, ξ k ≠ 0 := fun k => zpow_ne_zero _ hqh0
  have hY1 : (ξ a + q * y * ξ c) * fockV qh (-q / y) (a - 1) (c + 1) =
      (q * ξ c + y * ξ a) * fockV qh (-q / y) a c := by
    have h := (fockV_req_pair hqh hqh0 (div_ne_zero (neg_ne_zero.mpr hq0) hy0) a (c + 1)).1
    rw [show q / (-q / y) = -y by field_simp [hq0, hy0],
      show qh ^ (2 * (c + 1) + 1) = q * ξ c from hξ_step c] at h
    convert h using 2 <;> ring
  have hY2 : (1 + q * y * ξ c * ξ a) * fockV qh (-q / y) (a + 1) (c + 1) =
      (q * ξ c * ξ a + y) * fockV qh (-q / y) a c := by
    have h := (fockV_req_pair hqh hqh0 (div_ne_zero (neg_ne_zero.mpr hq0) hy0) (c + 1) a).2
    rw [show q / (-q / y) = -y by field_simp [hq0, hy0],
      show qh ^ (2 * (c + 1) + 1) = q * ξ c from hξ_step c,
      show c + 1 - 1 = c by ring, fockV_symm qh (-q / y) (c + 1) (a + 1),
      fockV_symm qh (-q / y) c a] at h
    convert h using 2 <;> ring
  have hY1' : (1 + q * y * ξ c * (ξ a)⁻¹) * fockV qh (-q / y) (a - 1) (c + 1) =
      (q * ξ c * (ξ a)⁻¹ + y) * fockV qh (-q / y) a c :=
    mul_left_cancel₀ (hξ_ne a) (by
      have hi : ξ a * (ξ a)⁻¹ = 1 := mul_inv_cancel₀ (hξ_ne a)
      linear_combination hY1 + q * ξ c * (y * fockV qh (-q / y) (a - 1) (c + 1) -
        fockV qh (-q / y) a c) * hi)
  have hY2' : ((ξ a)⁻¹ + q * y * ξ c) * fockV qh (-q / y) (a + 1) (c + 1) =
      (q * ξ c + y * (ξ a)⁻¹) * fockV qh (-q / y) a c :=
    mul_left_cancel₀ (hξ_ne a) (by
      have hi : ξ a * (ξ a)⁻¹ = 1 := mul_inv_cancel₀ (hξ_ne a)
      linear_combination hY2 + (fockV qh (-q / y) (a + 1) (c + 1) -
        y * fockV qh (-q / y) a c) * hi)
  have hX1 : (ξ b + x * ξ c) * fockV qh (-q / x) b (c + 1) =
      (ξ c + x * ξ b) * fockV qh (-q / x) (b + 1) c := by
    have h := (fockV_req_pair hqh hqh0 (div_ne_zero (neg_ne_zero.mpr hq0) hx0) (b + 1) (c + 1)).1
    rw [show q / (-q / x) = -x by field_simp [hq0, hx0],
      show qh ^ (2 * (b + 1) + 1) = q * ξ b from hξ_step b,
      show qh ^ (2 * (c + 1) + 1) = q * ξ c from hξ_step c,
      show b + 1 - 1 = b by ring, show c + 1 - 1 = c by ring] at h
    exact mul_left_cancel₀ hq0 (by linear_combination h)
  have hX2 : (1 + x * ξ c * ξ b) * fockV qh (-q / x) b (c + 1) =
      (x + ξ c * ξ b) * fockV qh (-q / x) (b - 1) c := by
    have h := (fockV_req_pair hqh hqh0 (div_ne_zero (neg_ne_zero.mpr hq0) hx0) b c).2
    rw [show q / (-q / x) = -x by field_simp [hq0, hx0]] at h
    convert h using 2 <;> ring
  have hX1' : (1 + x * ξ c * (ξ b)⁻¹) * fockV qh (-q / x) b (c + 1) =
      (x + ξ c * (ξ b)⁻¹) * fockV qh (-q / x) (b + 1) c :=
    mul_left_cancel₀ (hξ_ne b) (by
      have hi : ξ b * (ξ b)⁻¹ = 1 := mul_inv_cancel₀ (hξ_ne b)
      linear_combination hX1 + ξ c * (x * fockV qh (-q / x) b (c + 1) -
        fockV qh (-q / x) (b + 1) c) * hi)
  have hX2' : ((ξ b)⁻¹ + x * ξ c) * fockV qh (-q / x) b (c + 1) =
      (ξ c + x * (ξ b)⁻¹) * fockV qh (-q / x) (b - 1) c :=
    mul_left_cancel₀ (hξ_ne b) (by
      have hi : ξ b * (ξ b)⁻¹ = 1 := mul_inv_cancel₀ (hξ_ne b)
      linear_combination hX2 + (fockV qh (-q / x) b (c + 1) -
        x * fockV qh (-q / x) (b - 1) c) * hi)
  have hP_k0 : (qBracket (ξ a))⁻¹ * (fockV qh (x * y) (a + 1) b - fockV qh (x * y) (a - 1) b) =
      (qBracket (ξ b))⁻¹ * (fockV qh (x * y) a (b + 1) - fockV qh (x * y) a (b - 1)) :=
    (fockV_intertwine_tri hqh hqh0 hxy_lo hxy_hi a b).1
  have hP_em : x * y * (qBracket (ξ a))⁻¹ *
        ((ξ a)⁻¹ * fockV qh (x * y) (a + 1) b - ξ a * fockV qh (x * y) (a - 1) b) =
      q * (qBracket (ξ b))⁻¹ *
        (ξ b * fockV qh (x * y) a (b + 1) - (ξ b)⁻¹ * fockV qh (x * y) a (b - 1)) :=
    (fockV_intertwine_tri hqh hqh0 hxy_lo hxy_hi a b).2.1
  have hP_ep : q * (qBracket (ξ a))⁻¹ *
        (ξ a * fockV qh (x * y) (a + 1) b - (ξ a)⁻¹ * fockV qh (x * y) (a - 1) b) =
      x * y * (qBracket (ξ b))⁻¹ *
        ((ξ b)⁻¹ * fockV qh (x * y) a (b + 1) - ξ b * fockV qh (x * y) a (b - 1)) :=
    (fockV_intertwine_tri hqh hqh0 hxy_lo hxy_hi a b).2.2
  dsimp only [R]
  constructor
  · linear_combination
      fockSTRFactor qh x y * x * (qBracket (ξ a))⁻¹ * fockV qh (x * y) (a + 1) b *
        fockV qh (-q / x) b (c + 1) * hY2' -
      fockSTRFactor qh x y * x * (qBracket (ξ a))⁻¹ * fockV qh (x * y) (a - 1) b *
        fockV qh (-q / x) b (c + 1) * hY1 +
      fockSTRFactor qh x y * fockV qh (-q / y) a c * fockV qh (-q / x) b (c + 1) *
        (x * q * ξ c * hP_k0 + hP_em) +
      fockSTRFactor qh x y * fockV qh (-q / y) a c * q * (qBracket (ξ b))⁻¹ *
        fockV qh (x * y) a (b + 1) * hX1 -
      fockSTRFactor qh x y * fockV qh (-q / y) a c * q * (qBracket (ξ b))⁻¹ *
        fockV qh (x * y) a (b - 1) * hX2'
  · linear_combination
      fockSTRFactor qh x y * (qBracket (ξ a))⁻¹ * fockV qh (x * y) (a + 1) b *
        fockV qh (-q / x) b (c + 1) * hY2 -
      fockSTRFactor qh x y * (qBracket (ξ a))⁻¹ * fockV qh (x * y) (a - 1) b *
        fockV qh (-q / x) b (c + 1) * hY1' +
      fockSTRFactor qh x y * fockV qh (-q / y) a c * fockV qh (-q / x) b (c + 1) *
        (y * hP_k0 + ξ c * hP_ep) +
      fockSTRFactor qh x y * fockV qh (-q / y) a c * y * (qBracket (ξ b))⁻¹ *
        fockV qh (x * y) a (b + 1) * hX1' -
      fockSTRFactor qh x y * fockV qh (-q / y) a c * y * (qBracket (ξ b))⁻¹ *
        fockV qh (x * y) a (b - 1) * hX2

private lemma fockSTR_zero_of_homog {qh x y : ℂ} (hqh : ‖qh‖ < 1) (hqh0 : qh ≠ 0)
    (hx_lo : ‖qh ^ 2‖ < ‖x‖) (hy_lo : ‖qh ^ 2‖ < ‖y‖) (hy_hi : ‖y‖ < 1) (a c : ℤ)
    {u v : ℂ}
    (h1 : x * (qBracket (qh ^ (2 * a + 1)))⁻¹ *
        (((qh ^ (2 * a + 1))⁻¹ + qh ^ 2 * y * qh ^ (2 * c + 1)) * u -
          (qh ^ (2 * a + 1) + qh ^ 2 * y * qh ^ (2 * c + 1)) * v) = 0)
    (h2 : (qBracket (qh ^ (2 * a + 1)))⁻¹ *
        ((1 + qh ^ 2 * y * qh ^ (2 * c + 1) * qh ^ (2 * a + 1)) * u -
          (1 + qh ^ 2 * y * qh ^ (2 * c + 1) * (qh ^ (2 * a + 1))⁻¹) * v) = 0) :
    u = 0 ∧ v = 0 := by
  set q := qh ^ 2; set ξa := qh ^ (2 * a + 1); set ξc := qh ^ (2 * c + 1)
  have hq0 : q ≠ 0 := pow_ne_zero 2 hqh0
  have hx0 : x ≠ 0 := norm_pos_iff.mp (lt_of_le_of_lt (norm_nonneg _) hx_lo)
  have hy0 : y ≠ 0 := norm_pos_iff.mp (lt_of_le_of_lt (norm_nonneg _) hy_lo)
  have hypos : 0 < ‖y‖ := norm_pos_iff.mpr hy0; have hqpos : 0 < ‖q‖ := norm_pos_iff.mpr hq0
  have hba : qBracket ξa ≠ 0 := qBracket_qh_ne_zero hqh hqh0 a
  have hξa : ξa ≠ 0 := zpow_ne_zero _ hqh0
  have h1' : (ξa⁻¹ + q * y * ξc) * u - (ξa + q * y * ξc) * v = 0 :=
    mul_left_cancel₀ (mul_ne_zero hx0 (inv_ne_zero hba)) (by simpa [mul_assoc] using h1)
  have h2' : (1 + q * y * ξc * ξa) * u - (1 + q * y * ξc * ξa⁻¹) * v = 0 :=
    mul_left_cancel₀ (inv_ne_zero hba) (by simpa using h2)
  have hw_lo : ‖q‖ < ‖-q / y‖ := by
    rw [norm_div, norm_neg, lt_div_iff₀ hypos]; exact mul_lt_of_lt_one_right hqpos hy_hi
  have hw_hi : ‖-q / y‖ < 1 := by rw [norm_div, norm_neg, div_lt_one hypos]; exact hy_lo
  have ⟨hd1, hd2⟩ := annulus_hd hqh hqh0 hw_lo hw_hi
  have hξc1 : qh ^ (2 * (c + 1) + 1) = q * ξc := by
    dsimp only [ξc, q]; rw [← zpow_natCast qh 2, ← zpow_add₀ hqh0]; congr 1; ring
  have hqy : q / (-q / y) = -y := by field_simp [hq0, hy0]
  have hf1 : 1 + q * y * ξc * ξa ≠ 0 := by
    have h := hd2 (c + 1) a; rw [hξc1, hqy] at h
    convert h using 1; ring
  have hf2 : 1 + q * y * ξc * ξa⁻¹ ≠ 0 := by
    have h := hd1 (c + 1) a; rw [hξc1, hqy] at h
    intro hz; apply h
    have hi : ξa * ξa⁻¹ = 1 := mul_inv_cancel₀ hξa
    linear_combination ξa * hz - q * y * ξc * hi
  have hdet : -(ξa⁻¹ + q * y * ξc) * (1 + q * y * ξc * ξa⁻¹) +
      (ξa + q * y * ξc) * (1 + q * y * ξc * ξa) =
      qBracket ξa * (1 + q * y * ξc * ξa) * (1 + q * y * ξc * ξa⁻¹) := by
    rw [qBracket_def]; field_simp [hξa]; ring
  have hdet_ne : qBracket ξa * (1 + q * y * ξc * ξa) * (1 + q * y * ξc * ξa⁻¹) ≠ 0 :=
    mul_ne_zero (mul_ne_zero hba hf1) hf2
  have hu : qBracket ξa * (1 + q * y * ξc * ξa) * (1 + q * y * ξc * ξa⁻¹) * u = 0 := by
    rw [← hdet]
    linear_combination -(1 + q * y * ξc * ξa⁻¹) * h1' + (ξa + q * y * ξc) * h2'
  have hv : qBracket ξa * (1 + q * y * ξc * ξa) * (1 + q * y * ξc * ξa⁻¹) * v = 0 := by
    rw [← hdet]
    linear_combination -(1 + q * y * ξc * ξa) * h1' + (ξa⁻¹ + q * y * ξc) * h2'
  exact ⟨(mul_eq_zero.mp hu).resolve_left hdet_ne, (mul_eq_zero.mp hv).resolve_left hdet_ne⟩

/-- **Fock Star-Triangle relation** (`mystst`, eqs. 4.43–4.44) for all integers $m_a, m_b, m_c$:
$$\sum_{m=0}^\infty V_x(m_a, m) S_m V_{-q/(xy)}(m, m_c) V_y(m_b, m) =
R_{x,y,-q/(xy)} V_{-q/y}(m_a, m_c) V_{xy}(m_a, m_b) V_{-q/x}(m_b, m_c).$$ -/
theorem fock_star_triangle {qh x y : ℂ} (hqh : ‖qh‖ < 1) (hqh0 : qh ≠ 0)
    (hx_lo : ‖qh ^ 2‖ < ‖x‖) (hx_hi : ‖x‖ < 1) (hy_lo : ‖qh ^ 2‖ < ‖y‖) (hy_hi : ‖y‖ < 1)
    (hxy_lo : ‖qh ^ 2‖ < ‖x * y‖) (m_a m_b m_c : ℤ) :
    (∑' m : ℕ, fockV qh x m_a m * fockS qh m * fockV qh (-(qh ^ 2) / (x * y)) m m_c *
        fockV qh y m_b m) =
      fockSTRFactor qh x y * fockV qh (-(qh ^ 2) / y) m_a m_c *
        fockV qh (x * y) m_a m_b * fockV qh (-(qh ^ 2) / x) m_b m_c := by
  set q := qh ^ 2
  set ξ : ℤ → ℂ := fun k => qh ^ (2 * k + 1)
  set D : ℤ → ℤ → ℤ → ℂ := fun a b c =>
    (∑' m : ℕ, fockV qh x a m * fockS qh m * fockV qh (-q / (x * y)) m c * fockV qh y b m) -
      fockSTRFactor qh x y * fockV qh (-q / y) a c * fockV qh (x * y) a b * fockV qh (-q / x) b c
  suffices hD : D m_a m_b m_c = 0 from sub_eq_zero.mp hD
  have hq : ‖q‖ < 1 := norm_sq_lt_one hqh; have hq0 : q ≠ 0 := pow_ne_zero 2 hqh0
  have hD000 : D 0 0 0 = 0 :=
    sub_eq_zero.mpr (fockSTR_base_zero hqh hqh0 hx_lo hx_hi hy_lo hy_hi hxy_lo)
  have hRefA : ∀ a b c, D (-1 - a) b c = D a b c := fun a b c => by
    dsimp only [D]; simp only [fockV_reflect_left]
  have hRefB : ∀ a b c, D a (-1 - b) c = D a b c := fun a b c => by
    dsimp only [D]; simp only [fockV_reflect_left, fockV_reflect_right]
  have hRefC : ∀ a b c, D a b (-1 - c) = D a b c := fun a b c => by
    dsimp only [D]; simp only [fockV_reflect_right]
  have hEq : ∀ a b c,
      x * (qBracket (ξ a))⁻¹ * (((ξ a)⁻¹ + q * y * ξ c) * D (a + 1) b (c + 1) -
          (ξ a + q * y * ξ c) * D (a - 1) b (c + 1)) =
        q * (qBracket (ξ b))⁻¹ * ((ξ c + x * ξ b) * D a (b + 1) c -
          (ξ c + x * (ξ b)⁻¹) * D a (b - 1) c) ∧
      (qBracket (ξ a))⁻¹ * ((1 + q * y * ξ c * ξ a) * D (a + 1) b (c + 1) -
          (1 + q * y * ξ c * (ξ a)⁻¹) * D (a - 1) b (c + 1)) =
        y * (qBracket (ξ b))⁻¹ * ((x + ξ c * (ξ b)⁻¹) * D a (b + 1) c -
          (x + ξ c * ξ b) * D a (b - 1) c) := fun a b c => by
    have ⟨hL1, hL2⟩ := fockSTR_lhs_diffeq hqh hqh0 hx_lo hx_hi hy_lo hy_hi hxy_lo a b c
    have ⟨hR1, hR2⟩ := fockSTR_rhs_diffeq hqh hqh0 hx_lo hx_hi hy_lo hy_hi hxy_lo a b c
    exact ⟨by dsimp only [D]; linear_combination hL1 - hR1,
      by dsimp only [D]; linear_combination hL2 - hR2⟩
  have hStep1_nat : ∀ n : ℕ, D 0 n 0 = 0 := fun n => by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      rcases n with _ | k
      · exact hD000
      · have hDk : D 0 k 0 = 0 := ih k (Nat.lt_succ_self k)
        have hDkm1 : D 0 ((k : ℤ) - 1) 0 = 0 := by
          rcases k with _ | j
          · rw [show ((0 : ℕ) : ℤ) - 1 = -1 - 0 by ring, hRefB]; exact hD000
          · rw [show ((j + 1 : ℕ) : ℤ) - 1 = j by push_cast; ring]; exact ih j (by omega)
        have ⟨e1, e2⟩ := hEq 0 k (-1)
        rw [show (0 : ℤ) - 1 = -1 - 0 by ring, show (-1 : ℤ) + 1 = 0 by ring, hRefA, hDk,
          show (-1 : ℤ) = -1 - 0 by ring, hRefC 0 ((k : ℤ) + 1) 0, hRefC 0 ((k : ℤ) - 1) 0,
          hDkm1] at e1 e2
        simp only [zero_add, mul_zero, sub_zero] at e1 e2
        have hξ0 : ξ 0 = qh := by simp [ξ]
        have hξm1 : ξ (-1) = qh⁻¹ := by
          dsimp only [ξ]; rw [show 2 * (-1 : ℤ) + 1 = -1 by ring, zpow_neg_one]
        rw [hξ0, hξm1] at e1 e2
        have hξk : ξ k ≠ 0 := zpow_ne_zero _ hqh0
        have hb0 : qBracket qh ≠ 0 := by simpa [ξ] using qBracket_qh_ne_zero hqh hqh0 0
        have hbk : qBracket (ξ k) ≠ 0 := qBracket_qh_ne_zero hqh hqh0 k
        have h1y : 1 + q * y ≠ 0 := fun h => by
          have : ‖q * y‖ = 1 := by
            rw [← norm_neg, show -(q * y) = 1 by linear_combination -h, norm_one]
          linarith [norm_mul_lt_one hq hy_hi]
        have hxk : x + qh⁻¹ * (ξ k)⁻¹ ≠ 0 := fun h => by
          have heq : ‖x‖ = ‖qh⁻¹ * (ξ k)⁻¹‖ := by
            rw [← norm_neg, show -x = qh⁻¹ * (ξ k)⁻¹ by linear_combination -h]
          have hnorm : ‖qh⁻¹ * (ξ k)⁻¹‖ = ‖q‖⁻¹ ^ (k + 1) := by
            dsimp only [ξ, q]; rw [norm_mul, norm_inv, norm_inv, norm_zpow, norm_pow, inv_pow,
              show 2 * (k : ℤ) + 1 = ((2 * k + 1 : ℕ) : ℤ) by push_cast; ring, zpow_natCast,
              ← mul_inv, ← pow_succ', ← pow_mul, show 2 * (k + 1) = (2 * k + 1) + 1 by ring]
          have hge : 1 ≤ ‖q‖⁻¹ ^ (k + 1) :=
            one_le_pow₀ ((one_le_inv₀ (norm_pos_iff.mpr hq0)).mpr hq.le)
          linarith
        have hxyk : x * y - q * qh * ξ k ≠ 0 := fun h => by
          have heq : ‖x * y‖ = ‖q * qh * ξ k‖ := by rw [sub_eq_zero.mp h]
          have hnorm : ‖q * qh * ξ k‖ = ‖q‖ ^ (k + 2) := by
            dsimp only [ξ, q]; rw [norm_mul, norm_mul, norm_pow, norm_zpow,
              show 2 * (k : ℤ) + 1 = ((2 * k + 1 : ℕ) : ℤ) by push_cast; ring, zpow_natCast,
              ← pow_mul, ← pow_succ, ← pow_add]; congr 1; ring
          have hle : ‖q‖ ^ (k + 2) ≤ ‖q‖ := by
            calc ‖q‖ ^ (k + 2) ≤ ‖q‖ ^ 1 := pow_le_pow_of_le_one (norm_nonneg _) hq.le (by omega)
              _ = ‖q‖ := pow_one _
          linarith
        have hdet_eq : (x * (qBracket qh)⁻¹ * (qh⁻¹ + q * y * qh⁻¹)) *
              (y * (qBracket (ξ k))⁻¹ * (x + qh⁻¹ * (ξ k)⁻¹)) -
            ((qBracket qh)⁻¹ * (1 + q * y * qh⁻¹ * qh)) *
              (q * (qBracket (ξ k))⁻¹ * (qh⁻¹ + x * ξ k)) =
            (qBracket qh)⁻¹ * (qBracket (ξ k))⁻¹ * qh⁻¹ * (1 + q * y) *
              (x + qh⁻¹ * (ξ k)⁻¹) * (x * y - q * qh * ξ k) := by
          field_simp [hqh0, hξk, hb0, hbk]
          rw [show q = qh ^ 2 from rfl]; ring
        have hdet_ne : (qBracket qh)⁻¹ * (qBracket (ξ k))⁻¹ * qh⁻¹ * (1 + q * y) *
            (x + qh⁻¹ * (ξ k)⁻¹) * (x * y - q * qh * ξ k) ≠ 0 :=
          mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (inv_ne_zero hb0)
            (inv_ne_zero hbk)) (inv_ne_zero hqh0)) h1y) hxk) hxyk
        have h0 : (qBracket qh)⁻¹ * (qBracket (ξ k))⁻¹ * qh⁻¹ * (1 + q * y) *
            (x + qh⁻¹ * (ξ k)⁻¹) * (x * y - q * qh * ξ k) * D 0 ((k : ℤ) + 1) 0 = 0 := by
          rw [← hdet_eq]
          linear_combination ((qBracket qh)⁻¹ * (1 + q * y * qh⁻¹ * qh)) * e1 -
            (x * (qBracket qh)⁻¹ * (qh⁻¹ + q * y * qh⁻¹)) * e2
        simpa [Nat.cast_add, Nat.cast_one] using (mul_eq_zero.mp h0).resolve_left hdet_ne
  have hStep1 : ∀ b : ℤ, D 0 b 0 = 0 := fun b => by
    rcases le_or_gt 0 b with hb | hb
    · lift b to ℕ using hb; exact hStep1_nat b
    · rw [← hRefB]; lift -1 - b to ℕ using (by omega) with n; exact hStep1_nat n
  have hStep2_nat : ∀ c : ℕ, ∀ b : ℤ, D 0 b c = 0 := fun c => by
    induction c with
    | zero => exact hStep1
    | succ c ih =>
      intro b
      have ⟨e1, e2⟩ := hEq 0 b c
      rw [ih (b + 1), ih (b - 1)] at e1 e2
      simp only [mul_zero, sub_self] at e1 e2
      have ⟨_, hv⟩ := fockSTR_zero_of_homog hqh hqh0 hx_lo hy_lo hy_hi 0 c e1 e2
      rw [show (0 : ℤ) - 1 = -1 - 0 by ring, hRefA] at hv
      simpa [Nat.cast_add, Nat.cast_one] using hv
  have hStep2 : ∀ b c : ℤ, D 0 b c = 0 := fun b c => by
    rcases le_or_gt 0 c with hc | hc
    · lift c to ℕ using hc; exact hStep2_nat c b
    · rw [← hRefC]; lift -1 - c to ℕ using (by omega) with n; exact hStep2_nat n b
  have hStep3_nat : ∀ a : ℕ, ∀ b c : ℤ, D a b c = 0 := fun a => by
    induction a with
    | zero => exact hStep2
    | succ a ih =>
      intro b c
      have ⟨e1, e2⟩ := hEq a b (c - 1)
      rw [ih (b + 1) (c - 1), ih (b - 1) (c - 1), sub_add_cancel] at e1 e2
      simp only [mul_zero, sub_self] at e1 e2
      have ⟨hu, _⟩ := fockSTR_zero_of_homog hqh hqh0 hx_lo hy_lo hy_hi a (c - 1) e1 e2
      simpa [Nat.cast_add, Nat.cast_one] using hu
  rcases le_or_gt 0 m_a with ha | ha
  · lift m_a to ℕ using ha; exact hStep3_nat m_a m_b m_c
  · rw [← hRefA]; lift -1 - m_a to ℕ using (by omega) with n; exact hStep3_nat n m_b m_c

/-- Fock Star-Triangle relation (`mystst`, eqs. 4.43–4.44) specialised to $m_a, m_b, m_c \in
\mathbb{N}$. -/
theorem fock_star_triangle_nat {qh x y : ℂ} (hqh : ‖qh‖ < 1) (hqh0 : qh ≠ 0)
    (hx_lo : ‖qh ^ 2‖ < ‖x‖) (hx_hi : ‖x‖ < 1) (hy_lo : ‖qh ^ 2‖ < ‖y‖) (hy_hi : ‖y‖ < 1)
    (hxy_lo : ‖qh ^ 2‖ < ‖x * y‖) (m_a m_b m_c : ℕ) :
    (∑' m : ℕ, fockV qh x m_a m * fockS qh m * fockV qh (-(qh ^ 2) / (x * y)) m m_c *
        fockV qh y m_b m) =
      fockSTRFactor qh x y * fockV qh (-(qh ^ 2) / y) m_a m_c *
        fockV qh (x * y) m_a m_b * fockV qh (-(qh ^ 2) / x) m_b m_c :=
  fock_star_triangle hqh hqh0 hx_lo hx_hi hy_lo hy_hi hxy_lo m_a m_b m_c

/-! ### Section 4.4b: Thermodynamic Partition Function $z_x$ (eqs. 4.45–4.47) -/

/-- Logarithmic partition function $\log z_x = \sum_{n=1}^\infty
\frac{x^n - (q^2/x)^n}{n(1-q^n)(1+(-q)^n)}$ (eq. 4.47). -/
noncomputable def fockLogZ (q x : ℂ) : ℂ :=
  ∑' n : ℕ, (x ^ (n + 1) - (q ^ 2 / x) ^ (n + 1)) /
    ((n + 1 : ℂ) * (1 - q ^ (n + 1)) * (1 + (-q) ^ (n + 1)))

theorem fockLogZ_def (q x : ℂ) :
    fockLogZ q x = ∑' n : ℕ, (x ^ (n + 1) - (q ^ 2 / x) ^ (n + 1)) /
      ((n + 1 : ℂ) * (1 - q ^ (n + 1)) * (1 + (-q) ^ (n + 1))) := by rfl

/-- Partition function factor $z_x = \exp(\log z_x)$ (eqs. 4.46–4.47). -/
noncomputable def fockZ (q x : ℂ) : ℂ :=
  Complex.exp (fockLogZ q x)

theorem fockZ_def (q x : ℂ) : fockZ q x = Complex.exp (fockLogZ q x) := by rfl

/-- Summability of the series defining $\log z_x$ on the annulus
$\|q\| < 1$, $\|x\| < 1$, $\|q^2 / x\| < 1$. -/
theorem fockLogZ_summable {q x : ℂ} (hq : ‖q‖ < 1) (hx : ‖x‖ < 1) (hinv : ‖q ^ 2 / x‖ < 1) :
    Summable (fun n : ℕ => (x ^ (n + 1) - (q ^ 2 / x) ^ (n + 1)) /
      ((n + 1 : ℂ) * (1 - q ^ (n + 1)) * (1 + (-q) ^ (n + 1)))) := by
  have h1q : 0 < 1 - ‖q‖ := sub_pos.mpr hq
  have hdom : Summable (fun n : ℕ => ((‖x‖ / (1 - ‖q‖) ^ 2) * ‖x‖ ^ n +
      (‖q ^ 2 / x‖ / (1 - ‖q‖) ^ 2) * ‖q ^ 2 / x‖ ^ n)) :=
    ((summable_geometric_of_lt_one (norm_nonneg _) hx).mul_left _).add
      ((summable_geometric_of_lt_one (norm_nonneg _) hinv).mul_left _)
  refine (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) hdom).of_norm
  have hqpow : ‖q ^ (n + 1)‖ ≤ ‖q‖ := by
    rw [norm_pow]; exact le_trans (pow_le_pow_of_le_one (norm_nonneg _) hq.le (Nat.succ_pos n))
      (by simp)
  have hd1 : 1 - ‖q‖ ≤ ‖1 - q ^ (n + 1)‖ := by
    have := norm_sub_norm_le (1 : ℂ) (q ^ (n + 1)); rw [norm_one] at this; linarith
  have hd2 : 1 - ‖q‖ ≤ ‖1 + (-q) ^ (n + 1)‖ := by
    have := norm_sub_norm_le (1 : ℂ) (-((-q) ^ (n + 1)))
    rw [sub_neg_eq_add, norm_one, norm_neg, norm_pow, norm_neg, ← norm_pow] at this; linarith
  have hdn : (1 : ℝ) ≤ ‖(n + 1 : ℂ)‖ := by
    rw [show (n + 1 : ℂ) = ((n + 1 : ℕ) : ℂ) by push_cast; rfl, Complex.norm_natCast]
    exact_mod_cast Nat.succ_pos n
  have hden : (1 - ‖q‖) ^ 2 ≤ ‖(n + 1 : ℂ) * (1 - q ^ (n + 1)) * (1 + (-q) ^ (n + 1))‖ := by
    rw [norm_mul, norm_mul, sq]
    calc (1 - ‖q‖) * (1 - ‖q‖) = 1 * (1 - ‖q‖) * (1 - ‖q‖) := by ring
      _ ≤ ‖(n + 1 : ℂ)‖ * ‖1 - q ^ (n + 1)‖ * ‖1 + (-q) ^ (n + 1)‖ :=
        mul_le_mul (mul_le_mul hdn hd1 (by positivity) (by positivity)) hd2 (by positivity)
          (by positivity)
  rw [norm_div]
  refine le_trans (div_le_div₀ (by positivity) (norm_sub_le _ _) (by positivity) hden) ?_
  rw [norm_pow, norm_pow, pow_succ', pow_succ']; ring_nf; rfl

theorem fockLogZ_inversion {q x : ℂ} (hq0 : q ≠ 0) (hx0 : x ≠ 0) :
    fockLogZ q x + fockLogZ q (q ^ 2 / x) = 0 := by
  have hq2x : q ^ 2 / (q ^ 2 / x) = x := by field_simp [hq0, hx0]
  have hneg : fockLogZ q (q ^ 2 / x) = -fockLogZ q x := by
    rw [fockLogZ_def, fockLogZ_def, ← tsum_neg]
    refine tsum_congr fun n => ?_
    rw [hq2x, ← neg_div, neg_sub]
  rw [hneg, add_neg_cancel]

/-- Inversion relation $z_x \, z_{q^2/x} = 1$ for the partition function $z_x$. -/
theorem fockZ_inversion {q x : ℂ} (hq0 : q ≠ 0) (hx0 : x ≠ 0) :
    fockZ q x * fockZ q (q ^ 2 / x) = 1 := by
  rw [fockZ_def, fockZ_def, ← Complex.exp_add, fockLogZ_inversion hq0 hx0, Complex.exp_zero]

private lemma norm_log_term_le {q w : ℂ} (hq : ‖q‖ < 1) (m n : ℕ) :
    ‖(w * q ^ m) ^ (n + 1) / (n + 1 : ℂ)‖ ≤ (‖q‖ ^ m * ‖w‖) * ‖w‖ ^ n := by
  have hdn : (1 : ℝ) ≤ ‖(n + 1 : ℂ)‖ := by
    rw [show (n + 1 : ℂ) = ((n + 1 : ℕ) : ℂ) by push_cast; rfl, Complex.norm_natCast]
    exact_mod_cast Nat.succ_pos n
  rw [norm_div, norm_pow, norm_mul, norm_pow, mul_pow, ← pow_mul, pow_succ']
  have hqp : ‖q‖ ^ (m * (n + 1)) ≤ ‖q‖ ^ m :=
    pow_le_pow_of_le_one (norm_nonneg _) hq.le (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
  refine le_trans (div_le_self (by positivity) hdn) ?_
  calc ‖w‖ * ‖w‖ ^ n * ‖q‖ ^ (m * (n + 1)) ≤ ‖w‖ * ‖w‖ ^ n * ‖q‖ ^ m :=
        mul_le_mul_of_nonneg_left hqp (by positivity)
    _ = (‖q‖ ^ m * ‖w‖) * ‖w‖ ^ n := by ring

private lemma tsum_log_comm {q w : ℂ} (hq : ‖q‖ < 1) (hw : ‖w‖ < 1) :
    (∑' n : ℕ, w ^ (n + 1) / ((n + 1 : ℂ) * (1 - q ^ (n + 1)))) =
      ∑' m : ℕ, ∑' n : ℕ, (w * q ^ m) ^ (n + 1) / (n + 1 : ℂ) := by
  have hsum_dbl : Summable (fun p : ℕ × ℕ => (w * q ^ p.1) ^ (p.2 + 1) / (p.2 + 1 : ℂ)) := by
    have hdom : Summable (fun p : ℕ × ℕ => ‖q‖ ^ p.1 * (‖w‖ * ‖w‖ ^ p.2)) :=
      (summable_geometric_of_lt_one (norm_nonneg _) hq).mul_of_nonneg
        ((summable_geometric_of_lt_one (norm_nonneg _) hw).mul_left ‖w‖)
        (fun _ => by positivity) (fun _ => by positivity)
    refine (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun p => ?_) hdom).of_norm
    exact (norm_log_term_le hq p.1 p.2).trans_eq (by ring)
  have h1 : ∀ m : ℕ, Summable (fun n : ℕ => (w * q ^ m) ^ (n + 1) / (n + 1 : ℂ)) := fun m =>
    (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (norm_log_term_le hq m)
      ((summable_geometric_of_lt_one (norm_nonneg _) hw).mul_left _)).of_norm
  have h2 : ∀ n : ℕ, Summable (fun m : ℕ => (w * q ^ m) ^ (n + 1) / (n + 1 : ℂ)) := fun n =>
    (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun m => norm_log_term_le hq m n)
      (((summable_geometric_of_lt_one (norm_nonneg _) hq).mul_right ‖w‖).mul_right
        (‖w‖ ^ n))).of_norm
  rw [← Summable.tsum_comm' hsum_dbl h1 h2]
  refine tsum_congr fun n => ?_
  have hq_n : ‖q ^ (n + 1)‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hq (Nat.succ_ne_zero n)
  have hgeo := tsum_geometric_of_norm_lt_one hq_n
  calc w ^ (n + 1) / ((n + 1 : ℂ) * (1 - q ^ (n + 1)))
      = (w ^ (n + 1) / (n + 1 : ℂ)) * (1 - q ^ (n + 1))⁻¹ := by
        rw [div_mul_eq_div_div, div_eq_mul_inv]
    _ = (w ^ (n + 1) / (n + 1 : ℂ)) * ∑' m : ℕ, (q ^ (n + 1)) ^ m := by rw [hgeo]
    _ = ∑' m : ℕ, (w ^ (n + 1) / (n + 1 : ℂ)) * (q ^ (n + 1)) ^ m := tsum_mul_left.symm
    _ = ∑' m : ℕ, (w * q ^ m) ^ (n + 1) / (n + 1 : ℂ) := tsum_congr fun m => by
        rw [mul_pow, ← pow_mul, mul_comm (n + 1) m, pow_mul]; ring

private lemma exp_neg_tsum_eq_qPochhammerInf {q w : ℂ} (hq : ‖q‖ < 1) (hw : ‖w‖ < 1) :
    Complex.exp (-(∑' n : ℕ, w ^ (n + 1) / ((n + 1 : ℂ) * (1 - q ^ (n + 1))))) =
      qPochhammerInf w q := by
  have hrow : ∀ m : ℕ, Complex.exp (-(∑' n : ℕ, (w * q ^ m) ^ (n + 1) / (n + 1 : ℂ))) =
      1 - w * q ^ m := fun m => by
    have hm : ‖w * q ^ m‖ < 1 := by
      rw [norm_mul, norm_pow]
      have hp : ‖q‖ ^ m ≤ 1 := pow_le_one₀ (norm_nonneg _) hq.le
      nlinarith [norm_nonneg w, pow_nonneg (norm_nonneg q) m]
    have hts := (Complex.hasSum_taylorSeries_neg_log' hm).tsum_eq
    have hne : 1 - w * q ^ m ≠ 0 := fun h => by
      have : ‖w * q ^ m‖ = 1 := by rw [← sub_eq_zero.mp h, norm_one]
      linarith
    rw [hts, neg_neg, Complex.exp_log hne]
  have hpart : ∀ N : ℕ, Complex.exp (-(∑ m ∈ Finset.range N,
      ∑' n : ℕ, (w * q ^ m) ^ (n + 1) / (n + 1 : ℂ))) = qPochhammer w q N := fun N => by
    induction N with
    | zero => simp [qPochhammer_zero]
    | succ N ih =>
      rw [Finset.sum_range_succ, neg_add, Complex.exp_add, ih, hrow N, qPochhammer_succ]
  have hsum_row : Summable (fun m : ℕ => ∑' n : ℕ, (w * q ^ m) ^ (n + 1) / (n + 1 : ℂ)) := by
    have hdom_m : Summable (fun m : ℕ => (‖w‖ * (1 - ‖w‖)⁻¹) * ‖q‖ ^ m) :=
      (summable_geometric_of_lt_one (norm_nonneg _) hq).mul_left _
    refine (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun m => ?_) hdom_m).of_norm
    have hdom_n : Summable (fun n : ℕ => (‖q‖ ^ m * ‖w‖) * ‖w‖ ^ n) :=
      (summable_geometric_of_lt_one (norm_nonneg _) hw).mul_left _
    have hsn : Summable (fun n : ℕ => ‖(w * q ^ m) ^ (n + 1) / (n + 1 : ℂ)‖) :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (norm_log_term_le hq m) hdom_n
    refine le_trans (norm_tsum_le_tsum_norm hsn) ?_
    refine le_trans (Summable.tsum_le_tsum (norm_log_term_le hq m) hsn hdom_n) ?_
    rw [tsum_mul_left, tsum_geometric_of_lt_one (norm_nonneg _) hw]; ring_nf; rfl
  have htend1 : Tendsto (fun N : ℕ => Complex.exp (-(∑ m ∈ Finset.range N,
      ∑' n : ℕ, (w * q ^ m) ^ (n + 1) / (n + 1 : ℂ)))) atTop
      (𝓝 (Complex.exp (-(∑' m : ℕ, ∑' n : ℕ, (w * q ^ m) ^ (n + 1) / (n + 1 : ℂ))))) :=
    (Complex.continuous_exp.tendsto _).comp hsum_row.hasSum.tendsto_sum_nat.neg
  have htend2 : Tendsto (fun N : ℕ => qPochhammer w q N) atTop (𝓝 (qPochhammerInf w q)) :=
    TauCeti.tendsto_qPochhammer hq w
  rw [tsum_log_comm hq hw]
  exact tendsto_nhds_unique (htend1.congr hpart) htend2

/-- Crossing functional equation $\kappa_x \, z_x = z_{-q/x}$ relating $z_x$ to $\kappa_x$
on the annulus $\|q\| < \|x\| < 1$. -/
theorem fockZ_crossing {q x : ℂ} (hq : ‖q‖ < 1) (hx_lo : ‖q‖ < ‖x‖) (hx_hi : ‖x‖ < 1) :
    fockKappa q x * fockZ q x = fockZ q (-q / x) := by
  have hxpos : 0 < ‖x‖ := lt_of_le_of_lt (norm_nonneg _) hx_lo
  have hx0 : x ≠ 0 := norm_pos_iff.mp hxpos
  have hqx_lt : ‖-q / x‖ < 1 := by rw [norm_div, norm_neg, div_lt_one hxpos]; exact hx_lo
  have hq2x_lt : ‖q ^ 2 / x‖ < 1 := by
    rw [sq, mul_div_assoc]; exact norm_mul_lt_one hq (by simpa [neg_div, norm_neg] using hqx_lt)
  have hq2_qx_lt : ‖q ^ 2 / (-q / x)‖ < 1 := by
    by_cases hq0 : q = 0
    · simp [hq0]
    · rw [show q ^ 2 / (-q / x) = -(q * x) by field_simp [hq0, hx0], norm_neg]
      exact norm_mul_lt_one hq hx_hi
  have hS1 := fockLogZ_summable hq hx_hi hq2x_lt
  have hS2 := fockLogZ_summable hq hqx_lt hq2_qx_lt
  have hsum_u : ∀ w : ℂ, ‖w‖ < 1 →
      Summable (fun n : ℕ => w ^ (n + 1) / ((n + 1 : ℂ) * (1 - q ^ (n + 1)))) := fun w hw => by
    have h1q : 0 < 1 - ‖q‖ := sub_pos.mpr hq
    refine (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_)
      ((summable_geometric_of_lt_one (norm_nonneg _) hw).mul_left (‖w‖ / (1 - ‖q‖)))).of_norm
    have hqp : ‖q ^ (n + 1)‖ ≤ ‖q‖ := by
      rw [norm_pow]; exact le_trans (pow_le_pow_of_le_one (norm_nonneg _) hq.le (Nat.succ_pos n))
        (by simp)
    have hd1 : 1 - ‖q‖ ≤ ‖1 - q ^ (n + 1)‖ := by
      have := norm_sub_norm_le (1 : ℂ) (q ^ (n + 1)); rw [norm_one] at this; linarith
    have hdn : (1 : ℝ) ≤ ‖(n + 1 : ℂ)‖ := by
      rw [show (n + 1 : ℂ) = ((n + 1 : ℕ) : ℂ) by push_cast; rfl, Complex.norm_natCast]
      exact_mod_cast Nat.succ_pos n
    have hden : 1 - ‖q‖ ≤ ‖(n + 1 : ℂ) * (1 - q ^ (n + 1))‖ := by
      rw [norm_mul]; simpa using mul_le_mul hdn hd1 (by positivity) (by positivity)
    rw [norm_div, norm_pow, pow_succ']
    exact (div_le_div₀ (by positivity) (le_refl _) h1q hden).trans_eq (by ring)
  have hdiff : fockLogZ q x - fockLogZ q (-q / x) =
      (∑' n : ℕ, x ^ (n + 1) / ((n + 1 : ℂ) * (1 - q ^ (n + 1)))) -
      (∑' n : ℕ, (-q / x) ^ (n + 1) / ((n + 1 : ℂ) * (1 - q ^ (n + 1)))) := by
    rw [fockLogZ_def, fockLogZ_def, ← hS1.tsum_sub hS2,
      ← (hsum_u x hx_hi).tsum_sub (hsum_u (-q / x) hqx_lt)]
    refine tsum_congr fun n => ?_
    have h1p : 1 + (-q) ^ (n + 1) ≠ 0 := fun h => by
      have hlt : ‖q‖ ^ (n + 1) < 1 := pow_lt_one₀ (norm_nonneg q) hq (Nat.succ_ne_zero n)
      have heq : ‖(-q) ^ (n + 1)‖ = 1 := by
        rw [← norm_neg, show -((-q) ^ (n + 1)) = 1 by linear_combination -h, norm_one]
      rw [norm_pow, norm_neg] at heq; linarith
    have h1m : 1 - q ^ (n + 1) ≠ 0 := fun h => by
      have hlt : ‖q‖ ^ (n + 1) < 1 := pow_lt_one₀ (norm_nonneg q) hq (Nat.succ_ne_zero n)
      have heq : ‖q ^ (n + 1)‖ = 1 := by rw [← sub_eq_zero.mp h, norm_one]
      rw [norm_pow] at heq; linarith
    have hn0 : (n + 1 : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    have hnum : (x ^ (n + 1) - (q ^ 2 / x) ^ (n + 1)) -
        ((-q / x) ^ (n + 1) - (q ^ 2 / (-q / x)) ^ (n + 1)) =
        (x ^ (n + 1) - (-q / x) ^ (n + 1)) * (1 + (-q) ^ (n + 1)) := by
      have h1 : (q ^ 2 / x) ^ (n + 1) = (-q / x) ^ (n + 1) * (-q) ^ (n + 1) := by
        rw [← mul_pow]; congr 1; ring
      have h2 : (q ^ 2 / (-q / x)) ^ (n + 1) = x ^ (n + 1) * (-q) ^ (n + 1) := by
        by_cases hq0 : q = 0
        · simp [hq0, zero_pow (Nat.succ_ne_zero n)]
        · rw [← mul_pow]; congr 1; field_simp [hq0, hx0]
      rw [h1, h2]; ring
    rw [← sub_div, ← sub_div, hnum]
    field_simp [h1p, h1m, hn0]
  have hexp : fockZ q x / fockZ q (-q / x) = (fockKappa q x)⁻¹ := by
    rw [fockZ_def, fockZ_def, ← Complex.exp_sub, hdiff, fockKappa_def, inv_div,
      ← exp_neg_tsum_eq_qPochhammerInf hq hx_hi, ← exp_neg_tsum_eq_qPochhammerInf hq hqx_lt,
      ← Complex.exp_sub]; congr 1; ring
  have hk_ne : fockKappa q x ≠ 0 := fockKappa_ne_zero hq hx_lo hx_hi
  set z2 := fockZ q (-q / x)
  have hz2 : z2 ≠ 0 := by dsimp only [z2]; rw [fockZ_def]; exact Complex.exp_ne_zero _
  field_simp [hk_ne, hz2] at hexp
  linear_combination hexp

/-- Thermodynamic partition function per edge $\langle V_x \rangle = (\kappa_x / N_F) z_x$
(eq. 4.46). -/
noncomputable def fockEdgePartFn (qh x : ℂ) : ℂ :=
  (fockKappa (qh ^ 2) x / normFock qh) * fockZ (qh ^ 2) x

theorem fockEdgePartFn_def (qh x : ℂ) :
    fockEdgePartFn qh x = (fockKappa (qh ^ 2) x / normFock qh) * fockZ (qh ^ 2) x := by rfl

/-- Thermodynamic Star-Triangle partition-function balance for $\langle S \rangle = N_F$ and
$\langle V_x \rangle = (\kappa_x / N_F) z_x$ (eqs. 4.45–4.46). -/
theorem fockEdgePartFn_str_balance {qh x y : ℂ} (hqh : ‖qh‖ < 1) (hqh0 : qh ≠ 0)
    (hx_lo : ‖qh ^ 2‖ < ‖x‖) (hx_hi : ‖x‖ < 1) (hy_lo : ‖qh ^ 2‖ < ‖y‖) (hy_hi : ‖y‖ < 1)
    (hxy_lo : ‖qh ^ 2‖ < ‖x * y‖) :
    normFock qh * fockEdgePartFn qh x * fockEdgePartFn qh y *
        fockEdgePartFn qh (-(qh ^ 2) / (x * y)) =
      fockSTRFactor qh x y * fockEdgePartFn qh (-(qh ^ 2) / y) *
        fockEdgePartFn qh (x * y) * fockEdgePartFn qh (-(qh ^ 2) / x) := by
  set q := qh ^ 2
  have hq : ‖q‖ < 1 := norm_sq_lt_one hqh; have hq0 : q ≠ 0 := pow_ne_zero 2 hqh0
  have hx0 : x ≠ 0 := norm_pos_iff.mp (lt_of_le_of_lt (norm_nonneg _) hx_lo)
  have hy0 : y ≠ 0 := norm_pos_iff.mp (lt_of_le_of_lt (norm_nonneg _) hy_lo)
  have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx0; have hypos : 0 < ‖y‖ := norm_pos_iff.mpr hy0
  have hqpos : 0 < ‖q‖ := norm_pos_iff.mpr hq0
  have hxy_hi : ‖x * y‖ < 1 := norm_mul_lt_one hx_hi hy_hi
  have hqx_lo : ‖q‖ < ‖-q / x‖ := by
    rw [norm_div, norm_neg, lt_div_iff₀ hxpos]; exact mul_lt_of_lt_one_right hqpos hx_hi
  have hqx_hi : ‖-q / x‖ < 1 := by rw [norm_div, norm_neg, div_lt_one hxpos]; exact hx_lo
  have hqy_lo : ‖q‖ < ‖-q / y‖ := by
    rw [norm_div, norm_neg, lt_div_iff₀ hypos]; exact mul_lt_of_lt_one_right hqpos hy_hi
  have hqy_hi : ‖-q / y‖ < 1 := by rw [norm_div, norm_neg, div_lt_one hypos]; exact hy_lo
  have hc1 : fockKappa q (-q / x) * fockZ q (-q / x) = fockZ q x := by
    simpa [show -q / (-q / x) = x by field_simp [hq0, hx0]] using fockZ_crossing hq hqx_lo hqx_hi
  have hc2 : fockKappa q (-q / y) * fockZ q (-q / y) = fockZ q y := by
    simpa [show -q / (-q / y) = y by field_simp [hq0, hy0]] using fockZ_crossing hq hqy_lo hqy_hi
  have hc3 : fockKappa q (x * y) * fockZ q (x * y) = fockZ q (-q / (x * y)) :=
    fockZ_crossing hq hxy_lo hxy_hi
  simp only [fockEdgePartFn_def, fockSTRFactor_def]
  change normFock qh * (fockKappa q x / normFock qh * fockZ q x) *
      (fockKappa q y / normFock qh * fockZ q y) *
      (fockKappa q (-q / (x * y)) / normFock qh * fockZ q (-q / (x * y))) =
    normFock qh * fockKappa q x * fockKappa q y * fockKappa q (-q / (x * y)) *
      (fockKappa q (-q / y) / normFock qh * fockZ q (-q / y)) *
      (fockKappa q (x * y) / normFock qh * fockZ q (x * y)) *
      (fockKappa q (-q / x) / normFock qh * fockZ q (-q / x))
  have hNF : normFock qh ≠ 0 := normFock_ne_zero hqh hqh0
  set zx := fockZ q x; set zy := fockZ q y; set zz := fockZ q (-q / (x * y))
  set k1 := fockKappa q (-q / x); set k2 := fockKappa q (-q / y); set k3 := fockKappa q (x * y)
  set z1 := fockZ q (-q / x); set z2 := fockZ q (-q / y); set z3 := fockZ q (x * y)
  field_simp [hNF]
  rw [← hc1, ← hc2, ← hc3]; ring

/-! ### Section 4.5: Fock Space Intertwining Operators (`Cl012`, `Cl022`, $\hat{S}$, $\check{S}$) -/

section Section45

variable {K : Type*} [Field K] {q : Kˣ}
variable {M M₁ M₂ : Type*} [AddCommGroup M] [Module K M]
variable [AddCommGroup M₁] [Module K M₁] [AddCommGroup M₂] [Module K M₂]

/-- Modified Fock Clebsch–Gordan projection intertwining relation (`Cl012`, eq. 4.48). -/
theorem fockCl012_intertwines (t : GenQOscillator.RepTuple q (Module.End K M))
    (t₁ : GenQOscillator.RepTuple q (Module.End K M₁))
    (t₂ : GenQOscillator.RepTuple q (Module.End K M₂))
    (ω₁ ω₂ ω : Kˣ) (state : Kˣ → M) (state₁ : Kˣ → M₁) (state₂ : Kˣ → M₂)
    (cgProj : M →ₗ[K] M₁ ⊗[K] M₂) (hcg : ∀ ζ, cgProj (state ζ) = doubleState state₁ state₂ ζ)
    (h : VFormAction t ω (ω₁ * ω₂⁻¹) state (fun _ => 1))
    (h₁ : VFormAction t₁ ω₁ (ω * ω₂⁻¹) state₁ (fun _ => 1))
    (h₂ : VFormAction t₂ ω₂ (ω₁ * ω⁻¹) state₂ (fun _ => 1))
    (ξ : Kˣ) (hξ : qBracket (ξ : K) ≠ 0) :
    (TensorProduct.map t₁.em t₂.k + TensorProduct.map t₁.k t₂.ep) (cgProj (state ξ)) =
      cgProj (t.k (state ξ)) ∧
    (TensorProduct.map t₁.kp t₂.em + TensorProduct.map t₁.ep t₂.kp) (cgProj (state ξ)) =
      cgProj (t.kp (state ξ)) ∧
    (TensorProduct.map t₁.ep t₂.ep - TensorProduct.map t₁.kp t₂.k) (cgProj (state ξ)) =
      cgProj (t.ep (state ξ)) ∧
    (TensorProduct.map t₁.em t₂.em - TensorProduct.map t₁.k t₂.kp) (cgProj (state ξ)) =
      cgProj (t.em (state ξ)) :=
  cgProj_intertwines_on_state t t₁ t₂ ω₁ ω₂ ω state state₁ state₂ cgProj hcg h h₁ h₂ ξ hξ

/-- Matrix elements $\langle m_1 | \otimes \langle m_2 | \mathcal{C} | m \rangle =
\delta_{m_1, m}\delta_{m_2, m} / S_m^2$ (`Cl012`, second line). -/
theorem fockCl012_matrix_element {ι : Type*} [DecidableEq ι]
    (state : ι → M) (state₁ : ι → M₁) (state₂ : ι → M₂)
    (costate₁ : ι → (M₁ →ₗ[K] K)) (costate₂ : ι → (M₂ →ₗ[K] K))
    (Sfn : ι → K) (cgProj : M →ₗ[K] M₁ ⊗[K] M₂)
    (hcg : ∀ m, cgProj (state m) = state₁ m ⊗ₜ[K] state₂ m)
    (hp1 : ∀ m₁ m, costate₁ m₁ (state₁ m) = if m₁ = m then (Sfn m)⁻¹ else 0)
    (hp2 : ∀ m₂ m, costate₂ m₂ (state₂ m) = if m₂ = m then (Sfn m)⁻¹ else 0)
    (m₁ m₂ m : ι) :
    dualTensor (costate₁ m₁) (costate₂ m₂) (cgProj (state m)) =
      if m₁ = m ∧ m₂ = m then ((Sfn m) ^ 2)⁻¹ else 0 := by
  rw [hcg, dualTensor_tmul, hp1, hp2]
  by_cases h1 : m₁ = m <;> by_cases h2 : m₂ = m <;> simp [h1, h2, sq]

/-- Modified Fock dual Clebsch–Gordan intertwining relation (`Cl022`, eq. 4.49) for $B_m = -1$
and the $-q$ spectral shifts (with the exact $-q\omega_2/\omega_1$ parameter matching lines
1431 and 1438 of the paper). -/
theorem fockCl022_intertwines (t : GenQOscillator.RepTuple q (Module.End K M))
    (t₂ : GenQOscillator.RepTuple q (Module.End K M₂))
    (t₁ : GenQOscillator.RepTuple q (Module.End K M₁))
    (ω₁ ω₂ ω : Kˣ) (costate : Kˣ → (M →ₗ[K] K))
    (costate₂ : Kˣ → (M₂ →ₗ[K] K)) (costate₁ : Kˣ → (M₁ →ₗ[K] K))
    (cgDual : M₂ ⊗[K] M₁ →ₗ[K] M)
    (hcg : ∀ ζ w, costate ζ (cgDual w) = dualTensor (costate₂ ζ) (costate₁ ζ) w)
    (h : DualVFormAction t ω (-q * (ω₂ * ω₁⁻¹)) costate (fun _ => -1))
    (h₂ : DualVFormAction t₂ ω₂ (-q * (ω * ω₁⁻¹)) costate₂ (fun _ => -1))
    (h₁ : DualVFormAction t₁ ω₁ (-q * (ω₂ * ω⁻¹)) costate₁ (fun _ => -1))
    (ξ : Kˣ) (hξ : qBracket (ξ : K) ≠ 0) (x : M₂) (y : M₁) :
    costate ξ (cgDual ((TensorProduct.map t₂.em t₁.k +
        TensorProduct.map t₂.k t₁.ep) (x ⊗ₜ[K] y))) = costate ξ (t.k (cgDual (x ⊗ₜ[K] y))) ∧
    costate ξ (cgDual ((TensorProduct.map t₂.kp t₁.em +
        TensorProduct.map t₂.ep t₁.kp) (x ⊗ₜ[K] y))) = costate ξ (t.kp (cgDual (x ⊗ₜ[K] y))) ∧
    costate ξ (cgDual ((TensorProduct.map t₂.ep t₁.ep -
        TensorProduct.map t₂.kp t₁.k) (x ⊗ₜ[K] y))) = costate ξ (t.ep (cgDual (x ⊗ₜ[K] y))) ∧
    costate ξ (cgDual ((TensorProduct.map t₂.em t₁.em -
        TensorProduct.map t₂.k t₁.kp) (x ⊗ₜ[K] y))) = costate ξ (t.em (cgDual (x ⊗ₜ[K] y))) := by
  have hd : qBracket (ξ : K) = (ξ : K) - (ξ : K)⁻¹ := qBracket_def _
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp only [LinearMap.add_apply, LinearMap.sub_apply, TensorProduct.map_tmul, hcg, map_add,
      map_sub, dualTensor_tmul, h₂.k_apply ξ hξ, h₂.kp_apply ξ hξ, h₂.ep_apply ξ hξ,
      h₂.em_apply ξ hξ, h₁.k_apply ξ hξ, h₁.kp_apply ξ hξ, h₁.ep_apply ξ hξ, h₁.em_apply ξ hξ,
      h.k_apply ξ hξ, h.kp_apply ξ hξ, h.ep_apply ξ hξ, h.em_apply ξ hξ,
      Units.val_mul, Units.val_neg, Units.val_inv_eq_inv_val] <;>
    (field_simp [hξ, q.ne_zero, ω₁.ne_zero, ω₂.ne_zero, ω.ne_zero, ξ.ne_zero];
      rw [hd]; field_simp [ξ.ne_zero]; ring)

/-- Matrix elements $\langle m | \mathcal{C}^* | m_1 \rangle \otimes | m_2 \rangle =
\delta_{m, m_1}\delta_{m, m_2} / S_m^2$ (`Cl022`, second line). -/
theorem fockCl022_matrix_element {ι : Type*} [DecidableEq ι]
    (costate : ι → (M →ₗ[K] K)) (costate₂ : ι → (M₂ →ₗ[K] K)) (costate₁ : ι → (M₁ →ₗ[K] K))
    (state₂ : ι → M₂) (state₁ : ι → M₁) (Sfn : ι → K) (cgDual : M₂ ⊗[K] M₁ →ₗ[K] M)
    (hcg : ∀ m w, costate m (cgDual w) = dualTensor (costate₂ m) (costate₁ m) w)
    (hp2 : ∀ m m₁, costate₂ m (state₂ m₁) = if m = m₁ then (Sfn m)⁻¹ else 0)
    (hp1 : ∀ m m₂, costate₁ m (state₁ m₂) = if m = m₂ then (Sfn m)⁻¹ else 0)
    (m m₁ m₂ : ι) :
    costate m (cgDual (state₂ m₁ ⊗ₜ[K] state₁ m₂)) =
      if m = m₁ ∧ m = m₂ then ((Sfn m) ^ 2)⁻¹ else 0 := by
  rw [hcg, dualTensor_tmul, hp2, hp1]
  by_cases h1 : m = m₁ <;> by_cases h2 : m = m₂ <;> simp [h1, h2, sq]

/-- Modified Fock 3-$j$ intertwiner $\hat{S}$ (eq. 4.50, L1437) solving `SLL-2` with the exact
$-q$ dual spectral shifts and $\omega/\omega_2$ matching `Cl012`/`Cl022`. -/
theorem fockThreeJIntertwiner_intertwines {Ω : Type*} (s : Finset Ω) (q ω₁ μ₁ ω₂ μ₂ : Kˣ)
    (ωVal : Ω → Kˣ)
    (Δ₁₂ : Kˣ → Kˣ → Kˣ → Kˣ → Module.End K (M₁ ⊗[K] M₂))
    (Δ₂₁ : Kˣ → Kˣ → Kˣ → Kˣ → Module.End K (M₂ ⊗[K] M₁)) (π : Kˣ → Kˣ → Module.End K M)
    (V₁L : Ω → Module.End K M₁) (V₂L : Ω → Module.End K M₂) (γ : Ω → M →ₗ[K] M₁ ⊗[K] M₂)
    (Vm : Ω → Module.End K M) (γs : Ω → M₂ ⊗[K] M₁ →ₗ[K] M)
    (V₂R : Ω → Module.End K M₂) (V₁R : Ω → Module.End K M₁)
    (hVL : ∀ ω ∈ s, Δ₁₂ ω₁ μ₁ ω₂ μ₂ ∘ₗ TensorProduct.map (V₁L ω) (V₂L ω) =
      TensorProduct.map (V₁L ω) (V₂L ω) ∘ₗ Δ₁₂ ω₁ (ωVal ω * ω₂⁻¹) ω₂ (ω₁ * (ωVal ω)⁻¹))
    (hCl1 : ∀ ω ∈ s, Δ₁₂ ω₁ (ωVal ω * ω₂⁻¹) ω₂ (ω₁ * (ωVal ω)⁻¹) ∘ₗ γ ω =
      γ ω ∘ₗ π (ωVal ω) (ω₁ * ω₂⁻¹))
    (hVm : ∀ ω ∈ s, π (ωVal ω) (ω₁ * ω₂⁻¹) ∘ₗ Vm ω =
      Vm ω ∘ₗ π (ωVal ω) (-q * (ω₂ * ω₁⁻¹)))
    (hCl2 : ∀ ω ∈ s, π (ωVal ω) (-q * (ω₂ * ω₁⁻¹)) ∘ₗ γs ω =
      γs ω ∘ₗ Δ₂₁ ω₂ (-q * (ωVal ω * ω₁⁻¹)) ω₁ (-q * (ω₂ * (ωVal ω)⁻¹)))
    (hVR : ∀ ω ∈ s, Δ₂₁ ω₂ (-q * (ωVal ω * ω₁⁻¹)) ω₁ (-q * (ω₂ * (ωVal ω)⁻¹)) ∘ₗ
        TensorProduct.map (V₂R ω) (V₁R ω) =
      TensorProduct.map (V₂R ω) (V₁R ω) ∘ₗ Δ₂₁ ω₂ μ₂ ω₁ μ₁) :
    Δ₁₂ ω₁ μ₁ ω₂ μ₂ ∘ₗ threeJIntertwiner s V₁L V₂L γ Vm γs V₂R V₁R =
      threeJIntertwiner s V₁L V₂L γ Vm γs V₂R V₁R ∘ₗ Δ₂₁ ω₂ μ₂ ω₁ μ₁ :=
  threeJIntertwiner_intertwines s (-q) ω₁ μ₁ ω₂ μ₂ ωVal Δ₁₂ Δ₂₁ π V₁L V₂L γ Vm γs V₂R V₁R
    hVL hCl1 hVm hCl2 hVR

end Section45

/-- Integrand of the canonical Fock-space intertwiner $\check{S}$ at $\omega = e^{i\varphi}$
(Section 4.5, eq. 4.51). -/
noncomputable def fockSCheckIntegrand (qh lam₁ lam₂ ω₁ ω₂ : ℂ) (a b a' b' c : ℕ) (φ : ℝ) : ℂ :=
  fockCGKet qh lam₁ lam₂ ω₁ ω₂ (Complex.exp (Complex.I * φ)) a b c *
    fockCGBra qh lam₂ lam₁ ω₂ ω₁ (Complex.exp (Complex.I * φ)) c a' b'

theorem fockSCheckIntegrand_def (qh lam₁ lam₂ ω₁ ω₂ : ℂ) (a b a' b' c : ℕ) (φ : ℝ) :
    fockSCheckIntegrand qh lam₁ lam₂ ω₁ ω₂ a b a' b' c φ =
      fockCGKet qh lam₁ lam₂ ω₁ ω₂ (Complex.exp (Complex.I * φ)) a b c *
        fockCGBra qh lam₂ lam₁ ω₂ ω₁ (Complex.exp (Complex.I * φ)) c a' b' := by rfl

/-- Exact $\varphi$-integral reduction of the canonical Fock intertwiner $\check{S}$ (Section 4.5,
eq. 4.51): integrating over $\varphi \in [0, 2\pi]$ yields the charge-conservation Kronecker delta
$\delta_{a + b', b + a'}$ times the $\omega = 1$ Clebsch–Gordan product. -/
theorem fockSCheck_phi_integral {qh lam₁ lam₂ ω₁ ω₂ : ℂ}
    (hl1 : lam₁ ≠ 0) (hl2 : lam₂ ≠ 0) (hω1 : ω₁ ≠ 0) (hω2 : ω₂ ≠ 0) (a b a' b' c : ℕ) :
    ((2 * Real.pi : ℂ)⁻¹ *
      ∫ φ in (0 : ℝ)..(2 * Real.pi), fockSCheckIntegrand qh lam₁ lam₂ ω₁ ω₂ a b a' b' c φ) =
      if a + b' = b + a' then
        fockCGKet qh lam₁ lam₂ ω₁ ω₂ 1 a b c * fockCGBra qh lam₂ lam₁ ω₂ ω₁ 1 c a' b'
      else 0 := by
  have hfac : ∀ φ : ℝ, fockSCheckIntegrand qh lam₁ lam₂ ω₁ ω₂ a b a' b' c φ =
      Complex.exp (((((a : ℤ) + b') - (b + a') : ℤ) : ℂ) * Complex.I * φ) *
        (fockCGKet qh lam₁ lam₂ ω₁ ω₂ 1 a b c * fockCGBra qh lam₂ lam₁ ω₂ ω₁ 1 c a' b') :=
    fun φ => by
      have hz : Complex.exp (Complex.I * φ) ≠ 0 := Complex.exp_ne_zero _
      have hket : fockCGKet qh lam₁ lam₂ ω₁ ω₂ (Complex.exp (Complex.I * φ)) a b c =
          Complex.exp (Complex.I * φ) ^ a * (Complex.exp (Complex.I * φ))⁻¹ ^ b *
            fockCGKet qh lam₁ lam₂ ω₁ ω₂ 1 a b c := by
        rw [fockCGKet_def, fockCGKet_def]
        have h1 : (lam₁⁻¹ * (Complex.exp (Complex.I * φ) / ω₂)) ^ a =
            Complex.exp (Complex.I * φ) ^ a * (lam₁⁻¹ * (1 / ω₂)) ^ a := by
          rw [← mul_pow]; congr 1; field_simp [hl1, hω2, hz]
        have h2 : (lam₂⁻¹ * (ω₁ / Complex.exp (Complex.I * φ))) ^ b =
            (Complex.exp (Complex.I * φ))⁻¹ ^ b * (lam₂⁻¹ * (ω₁ / 1)) ^ b := by
          rw [← mul_pow]; congr 1; field_simp [hl2, hω1, hz]
        rw [h1, h2]; ring
      have hbra : fockCGBra qh lam₂ lam₁ ω₂ ω₁ (Complex.exp (Complex.I * φ)) c a' b' =
          (Complex.exp (Complex.I * φ))⁻¹ ^ a' * Complex.exp (Complex.I * φ) ^ b' *
            fockCGBra qh lam₂ lam₁ ω₂ ω₁ 1 c a' b' := by
        rw [fockCGBra_def, fockCGBra_def]
        have h1 : (lam₂⁻¹ * (Complex.exp (Complex.I * φ) / ω₁))⁻¹ ^ a' =
            (Complex.exp (Complex.I * φ))⁻¹ ^ a' * (lam₂⁻¹ * (1 / ω₁))⁻¹ ^ a' := by
          rw [← mul_pow]; congr 1; field_simp [hl2, hω1, hz]
        have h2 : (lam₁⁻¹ * (ω₂ / Complex.exp (Complex.I * φ)))⁻¹ ^ b' =
            Complex.exp (Complex.I * φ) ^ b' * (lam₁⁻¹ * (ω₂ / 1))⁻¹ ^ b' := by
          rw [← mul_pow]; congr 1; field_simp [hl1, hω2, hz]
        rw [h1, h2]; ring
      rw [fockSCheckIntegrand_def, hket, hbra]
      have hprod : Complex.exp (Complex.I * φ) ^ a * (Complex.exp (Complex.I * φ))⁻¹ ^ b *
          ((Complex.exp (Complex.I * φ))⁻¹ ^ a' * Complex.exp (Complex.I * φ) ^ b') =
          Complex.exp (((((a : ℤ) + b') - (b + a') : ℤ) : ℂ) * Complex.I * φ) := by
        rw [← Complex.exp_neg, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul,
          ← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add, ← Complex.exp_add,
          ← Complex.exp_add]
        congr 1; push_cast; ring
      rw [← hprod]; ring
  simp_rw [hfac, intervalIntegral.integral_mul_const]
  have h2pi_ne : (2 * Real.pi : ℂ) ≠ 0 := by
    exact_mod_cast mul_ne_zero two_ne_zero Real.pi_ne_zero
  split_ifs with hcharge
  · have h0 : (((a : ℤ) + b') - (b + a') : ℤ) = 0 := by omega
    rw [h0]
    simp only [Int.cast_zero, zero_mul, Complex.exp_zero, intervalIntegral.integral_const,
      sub_zero, Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_ofNat]
    rw [mul_one, ← mul_assoc, inv_mul_cancel₀ h2pi_ne, one_mul]
  · have hne : (((((a : ℤ) + b') - (b + a') : ℤ) : ℂ) * Complex.I) ≠ 0 :=
      mul_ne_zero (Int.cast_ne_zero.mpr (by omega)) Complex.I_ne_zero
    rw [integral_exp_mul_complex hne, Complex.ofReal_zero, mul_zero, Complex.exp_zero]
    have h2pi : Complex.exp (((((a : ℤ) + b') - (b + a') : ℤ) : ℂ) * Complex.I *
        (2 * Real.pi : ℝ)) = 1 := by
      rw [show (((((a : ℤ) + b') - (b + a') : ℤ) : ℂ) * Complex.I * (2 * Real.pi : ℝ)) =
        ((((a : ℤ) + b') - (b + a') : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring]
      exact Complex.exp_int_mul_two_pi_mul_I (((a : ℤ) + b') - (b + a'))
    rw [h2pi, sub_self, zero_div, zero_mul, mul_zero]

/-! ### Unconditional Non-Vacuity Witness -/

/-- Unconditional joint non-vacuity witness in the physical regime $0 < -q < x, y < 1$: at
$q^{1/2} = i/2$ ($q = -1/4$), $x = y = 3/4$, all convergence hypotheses of `fock_star_triangle`,
`fock_sum`, `fockZ_inversion`, and `fockZ_crossing` hold simultaneously. -/
theorem fockSTR_nonvacuous :
    let qh : ℂ := Complex.I / 2
    let x : ℂ := 3 / 4
    let y : ℂ := 3 / 4
    ‖qh‖ < 1 ∧ qh ≠ 0 ∧ ‖qh ^ 2‖ < ‖x‖ ∧ ‖x‖ < 1 ∧ ‖qh ^ 2‖ < ‖y‖ ∧ ‖y‖ < 1 ∧
      ‖qh ^ 2‖ < ‖x * y‖ ∧
    (∀ m_a m_b m_c : ℕ,
      (∑' m : ℕ, fockV qh x m_a m * fockS qh m * fockV qh (-(qh ^ 2) / (x * y)) m m_c *
          fockV qh y m_b m) =
        fockSTRFactor qh x y * fockV qh (-(qh ^ 2) / y) m_a m_c *
          fockV qh (x * y) m_a m_b * fockV qh (-(qh ^ 2) / x) m_b m_c) ∧
    (∀ m m' : ℕ,
      (∑' m'' : ℕ, fockV qh x m m'' * fockS qh m'' * fockV qh y m'' m') =
        fockV qh (x * y) m m') ∧
    fockZ (qh ^ 2) x * fockZ (qh ^ 2) ((qh ^ 2) ^ 2 / x) = 1 ∧
    fockKappa (qh ^ 2) x * fockZ (qh ^ 2) x = fockZ (qh ^ 2) (-(qh ^ 2) / x) := by
  intro qh x y
  have hqh_norm : ‖qh‖ = 1 / 2 := by
    dsimp only [qh]; rw [norm_div, Complex.norm_I, show (2 : ℂ) = (2 : ℝ) by norm_num,
      Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
  have hqh : ‖qh‖ < 1 := by linarith
  have hqh0 : qh ≠ 0 := norm_pos_iff.mp (by linarith)
  have hq_norm : ‖qh ^ 2‖ = 1 / 4 := by rw [norm_pow, hqh_norm]; norm_num
  have hx_norm : ‖x‖ = 3 / 4 := by
    dsimp only [x]; rw [show (3 / 4 : ℂ) = ((3 / 4 : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
  have hy_norm : ‖y‖ = 3 / 4 := hx_norm
  have hxy_norm : ‖x * y‖ = 9 / 16 := by rw [norm_mul, hx_norm]; norm_num
  have hx_lo : ‖qh ^ 2‖ < ‖x‖ := by linarith
  have hx_hi : ‖x‖ < 1 := by linarith
  have hy_lo : ‖qh ^ 2‖ < ‖y‖ := by linarith
  have hy_hi : ‖y‖ < 1 := by linarith
  have hxy_lo : ‖qh ^ 2‖ < ‖x * y‖ := by rw [hq_norm, hxy_norm]; norm_num
  refine ⟨hqh, hqh0, hx_lo, hx_hi, hy_lo, hy_hi, hxy_lo,
    fun a b c => fock_star_triangle_nat hqh hqh0 hx_lo hx_hi hy_lo hy_hi hxy_lo a b c,
    fun m m' => fock_sum hqh hqh0 hx_lo hx_hi hy_lo hy_hi hxy_lo m m',
    fockZ_inversion (pow_ne_zero 2 hqh0) (norm_pos_iff.mp (by linarith)),
    fockZ_crossing (norm_sq_lt_one hqh) hx_lo hx_hi⟩

end Papers.arxiv_2508_12537
