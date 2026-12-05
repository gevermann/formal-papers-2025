module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Perrine Jouteur, "Symmetries of the
   q-deformed real projective line", arXiv:2503.02122 (v2), https://arxiv.org/abs/2503.02122.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_02122.QRealSymmetries
public import TauCeti.RingTheory.PowerSeries.Radius
public import Mathlib.Analysis.Real.Pi.Irrational

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

/-!
# Analytic Power Series, $[1/\pi]_q$, Rational One-Sided Convergence, and Injectivity

Formalizes the analytic power-series framework (`qRealPowerSeries`), integer-shift invariance of
the convergence radius (`radius_qReal_int_add`), the $[1/\pi]_q$ inversion formula and first 31
coefficients of Section 4.1 (lines 1329–1342), rational one-sided convergence (Section 4.1, lines
1347–1353), and injectivity of the right and left quantization maps
$Q^\sharp, Q^\flat : \mathbb{R} \to \mathbb{Z}[[q]][q^{-1}]$ (Proposition `\ref{injective}`,
Section 1.1 lines 294–307 & Section 4.2 lines 1355–1380). The unproved `\begin{ex}` remark
asserting $R([1/\pi]_q) = R([\pi]_q)$ (line 1330) is not formalized as a theorem since general
inversion invariance of $R([x]_q)$ fails and resolving equality for $\pi$ requires unproved
asymptotic bounds on $\pi$'s infinite continued fraction.

## Main declarations

* `qRealPowerSeries`, `radius_qReal_int_add`, `qReal_inv_pi_formula`.
* `invPiCoeffs`, `inv_pi_rat_bounds`, `qReal_inv_pi_coeff`, `qReal_inv_pi_coeffs_explicit`.
* `right_rat_convergence_right`, `left_rat_convergence_left`.
* `rightQuantMap`, `leftQuantMap`, `rightQuantMap_injective`, `leftQuantMap_injective`.

## Source correspondence

* Section 1.1 (`\label{injective}`, lines 294–307), Section 4.1 (lines 1329–1353), and
  Section 4.2 (lines 1355–1380) of `arXiv:2503.02122v2`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2503_02122

open Filter Topology HahnSeries
open scoped LaurentSeries MatrixGroups OnePoint Polynomial LaurentPolynomial RatFunc NNReal
  ENNReal

/-! ### 1. Analytic Power Series, Shift-Invariance of Radius, and `[1/π]_q` Formula -/

/-- Nonnegative-degree part of `[x]_q` viewed as a complex formal power series in `PowerSeries ℂ`.
-/
noncomputable def qRealPowerSeries (x : ℝ) : PowerSeries ℂ :=
  PowerSeries.mk fun n : ℕ ↦ ((qReal x).coeff (n : ℤ) : ℂ)

theorem qRealPowerSeries_def (x : ℝ) :
    qRealPowerSeries x = PowerSeries.mk fun n : ℕ ↦ ((qReal x).coeff (n : ℤ) : ℂ) := by
  rfl

@[simp, grind =]
theorem coeff_qRealPowerSeries (x : ℝ) (n : ℕ) :
    (qRealPowerSeries x).coeff n = ((qReal x).coeff (n : ℤ) : ℂ) := by
  rw [qRealPowerSeries_def, PowerSeries.coeff_mk]

private lemma coeff_qIntLaurent_eq_zero_of_ge (k : ℤ) {z : ℤ} (hz : max k 0 ≤ z) :
    (LaurentPolynomial.toLaurentSeries (qIntLaurent k)).coeff z = 0 := by
  by_cases hk : 0 ≤ k
  · obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le hk
    rw [hm, coeff_toLaurentSeries_qIntLaurent_nat]
    exact ite_eq_right_iff.mpr fun h ↦ absurd h.2 (by omega)
  · obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ -k)
    have hkm : k = -(m : ℤ) := by omega
    rw [hkm, coeff_toLaurentSeries_qIntLaurent_neg]
    exact ite_eq_right_iff.mpr fun h ↦ absurd h.2 (by omega)

private lemma radius_qReal_le_int_add (k : ℤ) (x : ℝ) :
    (qRealPowerSeries x).radius ≤ (qRealPowerSeries ((k : ℝ) + x)).radius := by
  rw [PowerSeries.radius_def]
  refine iSup₂_le fun r hr ↦ ?_
  by_cases hr0 : r = 0
  · simp [hr0]
  · have hr_pos : (0 : ℝ) < (r : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hr0)
    refine PowerSeries.le_radius_of_isRestricted (r := (r : ℝ)) ?_ |>.trans' ?_
    · rw [PowerSeries.isRestricted_iff'] at hr ⊢
      let N : ℕ := k.natAbs + 1
      have htail : ∀ n : ℕ, N ≤ n →
          (qReal ((k : ℝ) + x)).coeff (n : ℤ) =
            (qReal x).coeff (((n : ℤ) - k).toNat : ℤ) := by
        intro n hn
        rw [qReal_int_add, HahnSeries.coeff_add,
          coeff_qIntLaurent_eq_zero_of_ge k (by omega), add_zero]
        have hs := HahnSeries.coeff_single_mul_add (r := (1 : ℤ)) (x := qReal x)
          (a := (n : ℤ) - k) (b := k)
        rw [sub_add_cancel, one_mul] at hs
        rw [hs, Int.toNat_of_nonneg (by omega)]
      by_cases hk0 : 0 ≤ k
      · let m : ℕ := k.toNat
        have hm : (m : ℤ) = k := Int.toNat_of_nonneg hk0
        have hshift : Tendsto (fun n : ℕ ↦ ‖(qRealPowerSeries x).coeff (n - m)‖ *
            (r : ℝ) ^ (n - m) * (r : ℝ) ^ m) atTop (𝓝 0) := by
          have hcomp := hr.comp (tendsto_sub_atTop_nat m)
          simpa [zero_mul] using hcomp.mul_const ((r : ℝ) ^ m)
        refine hshift.congr' ?_
        filter_upwards [Filter.eventually_ge_atTop N] with n hn
        have hsub : (n - m : ℕ) = ((n : ℤ) - k).toNat := by omega
        have hpow : (r : ℝ) ^ (n - m) * (r : ℝ) ^ m = (r : ℝ) ^ n := by
          rw [← pow_add, Nat.sub_add_cancel (by omega : m ≤ n)]
        rw [coeff_qRealPowerSeries, coeff_qRealPowerSeries, htail n hn, ← hsub, mul_assoc, hpow]
      · let m : ℕ := (-k).toNat
        have hm : (m : ℤ) = -k := Int.toNat_of_nonneg (by omega)
        have hshift : Tendsto (fun n : ℕ ↦ ‖(qRealPowerSeries x).coeff (n + m)‖ *
            (r : ℝ) ^ (n + m) * ((r : ℝ)⁻¹ ^ m)) atTop (𝓝 0) := by
          have hcomp := hr.comp (tendsto_add_atTop_nat m)
          simpa [zero_mul] using hcomp.mul_const ((r : ℝ)⁻¹ ^ m)
        refine hshift.congr' ?_
        filter_upwards [Filter.eventually_ge_atTop N] with n hn
        have hadd : n + m = ((n : ℤ) - k).toNat := by omega
        have hpow : (r : ℝ) ^ (n + m) * ((r : ℝ)⁻¹ ^ m) = (r : ℝ) ^ n := by
          rw [pow_add, mul_assoc, ← mul_pow, mul_inv_cancel₀ hr_pos.ne', one_pow, mul_one]
        rw [coeff_qRealPowerSeries, coeff_qRealPowerSeries, htail n hn, ← hadd, mul_assoc, hpow]
    · rw [NNReal.eNorm_eq]

/-- Adding an integer leaves the complex convergence radius of `[x]_q` invariant. -/
theorem radius_qReal_int_add (k : ℤ) (x : ℝ) :
    (qRealPowerSeries ((k : ℝ) + x)).radius = (qRealPowerSeries x).radius := by
  refine le_antisymm ?_ (radius_qReal_le_int_add k x)
  have h := radius_qReal_le_int_add (-k) ((k : ℝ) + x)
  simpa [Int.cast_neg, neg_add_cancel_left] using h

private lemma orderTop_qReal_nonneg_of_pos {x : ℝ} (hx : Irrational x) (hx0 : 0 < x) :
    (0 : WithTop ℤ) ≤ (qReal x).orderTop := by
  by_cases hx1 : 1 ≤ x
  · rw [(orderTop_qReal_of_one_le hx hx1).2.2.2.1]
  · have hlt : x < 1 := not_le.mp hx1
    rw [(orderTop_qReal_of_mem_Ioo hx hx0 hlt).2.2.1]
    have hfl : (0 : ℤ) ≤ ⌊1 / x⌋ :=
      Int.floor_nonneg.mpr (one_div_nonneg.mpr hx0.le)
    exact_mod_cast hfl

private lemma coe_qRealPowerSeries_of_pos {x : ℝ} (hx : Irrational x) (hx0 : 0 < x) :
    ∃ F : PowerSeries ℤ, ((F : PowerSeries ℤ) : LaurentSeries ℤ) = qReal x ∧
      F.map (Int.castRingHom ℂ) = qRealPowerSeries x := by
  obtain ⟨F, hF⟩ := powerSeries_of_orderTop_nonneg (orderTop_qReal_nonneg_of_pos hx hx0)
  refine ⟨F, hF, ?_⟩
  ext n
  rw [PowerSeries.coeff_map, eq_intCast, coeff_qRealPowerSeries, ← hF,
    HahnSeries.ofPowerSeries_apply_coeff]

private lemma powerSeries_inv_eq_of_pos {x : ℝ} (hx : Irrational x) (hx0 : 0 < x) :
    (PowerSeries.X * qRealPowerSeries x + 1 - PowerSeries.X) * qRealPowerSeries (x⁻¹) =
      (PowerSeries.X - 1) * qRealPowerSeries x + 1 := by
  obtain ⟨Fx, hFx, hFxC⟩ := coe_qRealPowerSeries_of_pos hx hx0
  obtain ⟨Fy, hFy, hFyC⟩ := coe_qRealPowerSeries_of_pos hx.inv (inv_pos.mpr hx0)
  have hinv := (qReal_inv hx).2
  rw [← hFx, ← hFy, ← HahnSeries.ofPowerSeries_X, ← add_sub_assoc] at hinv
  have hps : (PowerSeries.X * Fx + 1 - PowerSeries.X) * Fy = (PowerSeries.X - 1) * Fx + 1 := by
    apply HahnSeries.ofPowerSeries_injective (Γ := ℤ) (R := ℤ)
    simpa [map_mul, map_add, map_sub, map_one] using hinv
  have hmap := congrArg (PowerSeries.map (Int.castRingHom ℂ)) hps
  simpa [map_mul, map_add, map_sub, map_one, PowerSeries.map_X, hFxC, hFyC] using hmap

/-- Explicit rational-function, integer-Laurent-series, and complex power-series inversion
formulas for `[1/π]_q` in terms of `[π]_q` (Section 4.1, lines 1329–1333). -/
theorem qReal_inv_pi_formula :
    intLaurentToRat (qReal Real.pi⁻¹) =
      ((HahnSeries.single (1 : ℤ) (1 : ℚ) - 1) * intLaurentToRat (qReal Real.pi) + 1) /
        (HahnSeries.single (1 : ℤ) (1 : ℚ) * intLaurentToRat (qReal Real.pi) +
          (1 - HahnSeries.single (1 : ℤ) (1 : ℚ))) ∧
    (HahnSeries.single (1 : ℤ) (1 : ℤ) * qReal Real.pi +
        (1 - HahnSeries.single (1 : ℤ) (1 : ℤ))) * qReal Real.pi⁻¹ =
      (HahnSeries.single (1 : ℤ) (1 : ℤ) - 1) * qReal Real.pi + 1 ∧
    (PowerSeries.X * qRealPowerSeries Real.pi + 1 - PowerSeries.X) *
        qRealPowerSeries Real.pi⁻¹ =
      (PowerSeries.X - 1) * qRealPowerSeries Real.pi + 1 :=
  ⟨(qReal_inv irrational_pi).1, (qReal_inv irrational_pi).2,
    powerSeries_inv_eq_of_pos irrational_pi Real.pi_pos⟩

/-! ### 2. Example `[1/π]_q` First 30 Terms (Section 4.1, lines 1334–1342) -/

/-- The first 31 coefficients (degrees `0..30`) of `[1/π]_q`. -/
def invPiCoeffs : List ℤ :=
  [0, 0, 0, 1, 0, -1, -1, 1, 2, 0, -4, -1, 5, 5, -6, -11, 3, 20, 6, -28, -26, 31, 58, -17,
   -103, -28, 146, 131, -165, -299, 94]

/-- Rational continued-fraction bracket `33215 / 104348 < 1 / π < 33102 / 103993`. -/
theorem inv_pi_rat_bounds :
    (33215 / 104348 : ℝ) < Real.pi⁻¹ ∧ Real.pi⁻¹ < 33102 / 103993 := by
  have hpi_hi : Real.pi < (104348 / 33215 : ℝ) :=
    Real.pi_lt_d20.trans (by norm_num)
  have hpi_lo : (103993 / 33102 : ℝ) < Real.pi :=
    lt_trans (by norm_num) Real.pi_gt_d20
  constructor
  · rw [show (33215 / 104348 : ℝ) = (104348 / 33215 : ℝ)⁻¹ by norm_num]
    exact (inv_lt_inv₀ (by norm_num) Real.pi_pos).mpr hpi_hi
  · rw [show (33102 / 103993 : ℝ) = (103993 / 33102 : ℝ)⁻¹ by norm_num]
    exact (inv_lt_inv₀ Real.pi_pos (by norm_num)).mpr hpi_lo

private lemma gaussStep_bounds {y : ℝ} {d : ℕ} (hd : 1 ≤ d) {lo hi : ℝ}
    (hlo : (1 : ℝ) / ((d : ℝ) + 1) ≤ lo) (hhi : hi ≤ 1 / (d : ℝ))
    (hyl : lo < y) (hyu : y < hi) :
    GenContFract.gaussDigit y = (d : ℤ) ∧
      1 / hi - (d : ℝ) < GenContFract.gaussMap y ∧
      GenContFract.gaussMap y < 1 / lo - (d : ℝ) := by
  have hlo_pos : 0 < lo := lt_of_lt_of_le (by positivity) hlo
  have hy_mem : y ∈ Set.Ioo (1 / (((d : ℤ) : ℝ) + 1)) (1 / ((d : ℤ) : ℝ)) :=
    ⟨by simpa using hlo.trans_lt hyl, by simpa using hyu.trans_le hhi⟩
  have hg := GenContFract.genGaussMap_eq_on_Ioo (α := (1 : ℝ)) zero_lt_one
    (by omega : (1 : ℤ) ≤ d) hy_mem
  have hm_eq : GenContFract.gaussMap y = 1 / y - (d : ℝ) := by
    simpa [GenContFract.gaussMap_def] using hg.2
  refine ⟨by rw [GenContFract.gaussDigit_def, hg.1], ?_, ?_⟩
  · rw [hm_eq]; linarith [one_div_lt_one_div_of_lt (hlo_pos.trans hyl) hyu]
  · rw [hm_eq]; linarith [one_div_lt_one_div_of_lt hlo_pos hyl]

private lemma inv_pi_mem_Ico : Real.pi⁻¹ ∈ Set.Ico (0 : ℝ) 1 := by
  obtain ⟨hlo, hhi⟩ := inv_pi_rat_bounds
  exact ⟨le_of_lt (lt_trans (by norm_num) hlo), lt_trans hhi (by norm_num)⟩

private lemma cfDigit_inv_pi_first_five :
    GenContFract.cfDigit Real.pi⁻¹ 1 = 3 ∧
      GenContFract.cfDigit Real.pi⁻¹ 2 = 7 ∧
      GenContFract.cfDigit Real.pi⁻¹ 3 = 15 ∧
      GenContFract.cfDigit Real.pi⁻¹ 4 = 1 ∧
      GenContFract.cfDigit Real.pi⁻¹ 5 = 292 := by
  obtain ⟨h0l, h0u⟩ := inv_pi_rat_bounds
  have hs0 := gaussStep_bounds (d := 3) (by decide) (by norm_num) (by norm_num) h0l h0u
  have hs1 := gaussStep_bounds (d := 7) (by decide) (lo := 4687 / 33102) (hi := 4703 / 33215)
    (by norm_num) (by norm_num) (lt_of_eq_of_lt (by norm_num) hs0.2.1)
    (lt_of_lt_of_eq hs0.2.2 (by norm_num))
  have hs2 := gaussStep_bounds (d := 15) (by decide) (lo := 294 / 4703) (hi := 293 / 4687)
    (by norm_num) (by norm_num) (lt_of_eq_of_lt (by norm_num) hs1.2.1)
    (lt_of_lt_of_eq hs1.2.2 (by norm_num))
  have hs3 := gaussStep_bounds (d := 1) (by decide) (lo := 292 / 293) (hi := 293 / 294)
    (by norm_num) (by norm_num) (lt_of_eq_of_lt (by norm_num) hs2.2.1)
    (lt_of_lt_of_eq hs2.2.2 (by norm_num))
  have hs4 := gaussStep_bounds (d := 292) (by decide) (lo := 1 / 293) (hi := 1 / 292)
    (by norm_num) (by norm_num) (lt_of_eq_of_lt (by norm_num) hs3.2.1)
    (lt_of_lt_of_eq hs3.2.2 (by norm_num))
  have hd (k d : ℕ) (h : GenContFract.gaussDigit (GenContFract.gaussMap^[k] Real.pi⁻¹) = d) :
      GenContFract.cfDigit Real.pi⁻¹ (k + 1) = d := by
    have hc := GenContFract.cfDigit_succ_cast_int inv_pi_mem_Ico k
    rw [h] at hc; exact Int.ofNat.inj hc
  exact ⟨hd 0 3 hs0.1, hd 1 7 hs1.1, hd 2 15 hs2.1, hd 3 1 hs3.1, hd 4 292 hs4.1⟩

private lemma orderTop_qReal_inv_pi_sub_r5 :
    let r₅ := GenContFract.evalCF (([0, 3, 7, 15, 1, 292] : List ℤ).map (Int.cast : ℤ → ℚ))
    (31 : WithTop ℤ) ≤ (qReal Real.pi⁻¹ - rightQIntLaurent r₅).orderTop := by
  intro r₅
  set a := GenContFract.cfDigit Real.pi⁻¹
  have hmem := inv_pi_mem_Ico
  have hpi_irr : Irrational Real.pi⁻¹ := irrational_pi.inv
  have ha : ∀ i, 1 ≤ i → 1 ≤ a i :=
    (GenContFract.irrational_iff_forall_one_le_cfDigit hmem).mp hpi_irr
  have h5 := cfDigit_inv_pi_first_five
  have hpeq : (0 :: (List.range (2 * 3 - 1)).map fun i ↦ (a (i + 1) : ℤ)) =
      ([0, 3, 7, 15, 1, 292] : List ℤ) := by
    rw [show 2 * 3 - 1 = 5 by decide]
    simp only [List.range_succ, List.range_zero, List.nil_append, List.map_cons,
      List.map_nil, List.cons_append, a, h5.1, h5.2.1, h5.2.2.1, h5.2.2.2.1, h5.2.2.2.2]
    decide
  have hp_pos : IsPosCF ([0, 3, 7, 15, 1, 292] : List ℤ) := by
    rw [isPosCF_cons_iff]; simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro z (rfl | rfl | rfl | rfl | rfl) <;> decide
  have hp_ev : Even ([0, 3, 7, 15, 1, 292] : List ℤ).length := ⟨3, by decide⟩
  have hfl0 : ⌊Real.pi⁻¹⌋ = 0 :=
    Int.floor_eq_iff.mpr ⟨by simpa using hmem.1, by simpa using hmem.2⟩
  have hqr_unit : qReal Real.pi⁻¹ = qRealUnit Real.pi⁻¹ := by
    rw [qReal_of_irrational hpi_irr, hfl0, Int.cast_zero, sub_zero,
      HahnSeries.single_zero_mul_eq_smul, one_smul, qIntLaurent_def, qIntZ_zero, map_zero,
      add_zero]
  rw [hqr_unit]
  have htail := (tendsto_laurentDist_iff_orderTop_sub _ _).mp
    (tendsto_qRealUnit (inv_pos.mpr Real.pi_pos) hmem.2 hpi_irr)
  obtain ⟨m₀, hm₀⟩ := Filter.eventually_atTop.mp (htail 31)
  let m := max m₀ 4
  have hbr : GenContFract.finEvalInt 0 a (2 * 3) < (finEvalRat 0 a (2 * m) : ℝ) ∧
      (finEvalRat 0 a (2 * m) : ℝ) < GenContFract.finEvalInt 0 a (2 * 3 + 1) := by
    rw [cast_finEvalRat]
    exact ⟨GenContFract.strictMono_finEvalInt_even 0 ha (by omega),
      GenContFract.finEvalInt_even_lt_odd 0 ha m 3⟩
  obtain ⟨t, ht_ne, ht_pos, hrt⟩ :=
    exists_append_of_between_finEvalInt hmem.1 hmem.2 hpi_irr (by omega : 1 ≤ 3) hbr.1 hbr.2
  rw [hpeq] at hrt
  have hcas := prefix_cassini_orderTop hp_pos hp_ev (by decide) rfl ht_ne ht_pos
  rw [← hrt] at hcas
  have hsum : (31 : WithTop ℤ) ≤
      ((([0, 3, 7, 15, 1, 292] : List ℤ).tail.sum - 1 : ℤ) : WithTop ℤ) :=
    WithTop.coe_le_coe.mpr (by decide)
  have heq : qRealUnit Real.pi⁻¹ - rightQIntLaurent r₅ =
      (rightQIntLaurent (finEvalRat 0 a (2 * m)) - rightQIntLaurent r₅) -
        (rightQIntLaurent (finEvalRat 0 a (2 * m)) - qRealUnit Real.pi⁻¹) := by ring
  rw [heq, sub_eq_add_neg]
  refine le_trans (le_min (hsum.trans hcas.1) ?_) HahnSeries.min_orderTop_le_orderTop_add
  rw [orderTop_neg_eq]; exact hm₀ m (le_max_left _ _)

private lemma orderTop_coe_powerSeries_mul_X_pow (k : ℕ) (Q : PowerSeries ℤ) :
    ((k : ℤ) : WithTop ℤ) ≤
      (((PowerSeries.X ^ k * Q : PowerSeries ℤ) : LaurentSeries ℤ)).orderTop := by
  rw [PowerSeries.coe_mul, PowerSeries.coe_pow, PowerSeries.coe_X]
  refine le_trans ?_ HahnSeries.orderTop_add_le_mul
  have hXk : ((k : ℤ) : WithTop ℤ) ≤ ((HahnSeries.single (1 : ℤ) (1 : ℤ)) ^ k).orderTop := by
    rw [HahnSeries.single_pow, nsmul_eq_mul, mul_one, one_pow,
      HahnSeries.orderTop_single one_ne_zero]
  simpa using add_le_add hXk (orderTop_coe_powerSeries_nonneg Q)

private lemma evalCF_lt_one_of_zero_cons_cons {a b : ℤ} {rest : List ℤ}
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hrest : ∀ z ∈ rest, 1 ≤ z) :
    GenContFract.evalCF ((0 :: a :: b :: rest).map (Int.cast : ℤ → ℚ)) < 1 := by
  have hpos : 0 < GenContFract.evalCF ((b :: rest).map (Int.cast : ℤ → ℚ)) :=
    GenContFract.evalCF_pos_of_pos (by simp) fun q hq ↦ by
      rcases List.mem_cons.mp hq with rfl | hz'
      · omega
      · have := hrest q hz'; omega
  have hgt1 : 1 < GenContFract.evalCF ((a :: b :: rest).map (Int.cast : ℤ → ℚ)) := by
    simp only [List.map_cons, GenContFract.evalCF_cons_cons] at hpos ⊢
    have haq : (1 : ℚ) ≤ a := by exact_mod_cast ha
    linarith [inv_pos.mpr hpos]
  rw [show GenContFract.evalCF ((0 :: a :: b :: rest).map (Int.cast : ℤ → ℚ)) =
      (GenContFract.evalCF ((a :: b :: rest).map (Int.cast : ℤ → ℚ)))⁻¹ by
    simp [GenContFract.evalCF_cons_cons]]
  exact inv_lt_one_of_one_lt₀ hgt1

private lemma rightQIntLaurent_evalCF_of_zero_head_lt_one {rest : List ℤ}
    (hl : IsPosCF (0 :: rest))
    (hlt : GenContFract.evalCF ((0 :: rest).map (Int.cast : ℤ → ℚ)) < 1) :
    rightQIntLaurent (GenContFract.evalCF ((0 :: rest).map (Int.cast : ℤ → ℚ))) =
      (((posCFNumSharp (0 :: rest) : PowerSeries ℤ) *
        invPowerSeriesOfEvalZeroOne (posCFDenSharp (0 :: rest)) : PowerSeries ℤ) :
        LaurentSeries ℤ) := by
  have hv0 : (posCFDenSharp (0 :: rest)).eval 0 = 1 :=
    (posCF_sharp_eval_zero_of_zero_head_lt_one hl hlt).2
  apply intLaurentToRat_injective
  rw [intLaurentToRat_rightQIntLaurent, rightQRatVal_posCF hl, PowerSeries.coe_mul, map_mul,
    ← polyToLaurentZ_apply, intLaurentToRat_polyToLaurentZ, intLaurentToRat_invPowerSeries hv0,
    ← map_mul, div_eq_mul_inv]

private lemma orderTop_r5_sub_r6 :
    let r₅ := GenContFract.evalCF (([0, 3, 7, 15, 1, 292] : List ℤ).map (Int.cast : ℤ → ℚ))
    let r₆ := GenContFract.evalCF (([0, 3, 7, 15, 1, 6] : List ℤ).map (Int.cast : ℤ → ℚ))
    (31 : WithTop ℤ) ≤ (rightQIntLaurent r₅ - rightQIntLaurent r₆).orderTop := by
  intro r₅ r₆
  let p₄ : List ℤ := [0, 3, 7, 15]
  let l₅ : List ℤ := p₄ ++ [1, 292]
  let l₆ : List ℤ := p₄ ++ [1, 6]
  have hp4_pos : IsPosCF p₄ := by
    dsimp only [p₄]; rw [isPosCF_cons_iff]; simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro z (rfl | rfl | rfl) <;> decide
  have hl5_pos : IsPosCF l₅ := by
    rw [show l₅ = 0 :: [3, 7, 15, 1, 292] from rfl, isPosCF_cons_iff]
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro z (rfl | rfl | rfl | rfl | rfl) <;> decide
  have hl6_pos : IsPosCF l₆ := by
    rw [show l₆ = 0 :: [3, 7, 15, 1, 6] from rfl, isPosCF_cons_iff]
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro z (rfl | rfl | rfl | rfl | rfl) <;> decide
  have hr5_lt1 : r₅ < 1 := evalCF_lt_one_of_zero_cons_cons (by decide) (by decide) fun z hz ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl <;> decide
  have hr6_lt1 : r₆ < 1 := evalCF_lt_one_of_zero_cons_cons (by decide) (by decide) fun z hz ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl <;> decide
  have hv5_0 : (posCFDenSharp l₅).eval 0 = 1 :=
    (posCF_sharp_eval_zero_of_zero_head_lt_one hl5_pos hr5_lt1).2
  have hv6_0 : (posCFDenSharp l₆).eval 0 = 1 :=
    (posCF_sharp_eval_zero_of_zero_head_lt_one hl6_pos hr6_lt1).2
  have hcas4 := posCF_sharp_cassini hp4_pos ⟨2, by decide⟩
  rw [show (p₄.map Int.natAbs).sum - 1 = 24 by decide] at hcas4
  have hodd_cas : posCFNumSharp (p₄ ++ [1]) * posCFDenSharp p₄ -
      posCFDenSharp (p₄ ++ [1]) * posCFNumSharp p₄ = -(Polynomial.X ^ 24 : ℤ[X]) := by
    rw [posCF_odd_sharp_num ⟨2, by decide⟩ (by decide),
      posCF_odd_sharp_den ⟨2, by decide⟩ (by decide)]
    linear_combination -hcas4
  have hcross : posCFNumSharp l₅ * posCFDenSharp l₆ - posCFDenSharp l₅ * posCFNumSharp l₆ =
      Polynomial.X ^ 31 * (-(polyQRight 292 - Polynomial.X ^ 286 * polyQRight 6)) := by
    dsimp only [l₅, l₆]
    rw [posCF_even_sharp_num ⟨2, by decide⟩ (by decide) 1 292,
      posCF_even_sharp_den ⟨2, by decide⟩ (by decide) 1 292,
      posCF_even_sharp_num ⟨2, by decide⟩ (by decide) 1 6,
      posCF_even_sharp_den ⟨2, by decide⟩ (by decide) 1 6]
    rw [show (1 : ℤ).toNat + (292 : ℤ).toNat = 293 by decide,
      show (1 : ℤ).toNat + (6 : ℤ).toNat = 7 by decide,
      show (292 : ℤ).toNat = 292 by decide, show (6 : ℤ).toNat = 6 by decide]
    have h293 : (Polynomial.X : ℤ[X]) ^ 293 = Polynomial.X ^ 7 * Polynomial.X ^ 286 := by
      rw [← pow_add]
    have h31 : (Polynomial.X : ℤ[X]) ^ 31 = Polynomial.X ^ 7 * Polynomial.X ^ 24 := by
      rw [← pow_add]
    calc _ = (polyQRight 292 * Polynomial.X ^ 7 - polyQRight 6 * Polynomial.X ^ 293) *
            (posCFNumSharp (p₄ ++ [1]) * posCFDenSharp p₄ -
              posCFDenSharp (p₄ ++ [1]) * posCFNumSharp p₄) := by ring
      _ = (Polynomial.X ^ 7 * (polyQRight 292 - Polynomial.X ^ 286 * polyQRight 6)) *
            -(Polynomial.X ^ 24) := by rw [h293, hodd_cas]; ring
      _ = Polynomial.X ^ 31 * (-(polyQRight 292 - Polynomial.X ^ 286 * polyQRight 6)) := by
          rw [h31]; ring
  let inv5 := invPowerSeriesOfEvalZeroOne (posCFDenSharp l₅)
  let inv6 := invPowerSeriesOfEvalZeroOne (posCFDenSharp l₆)
  have hdiff_eq : rightQIntLaurent r₅ - rightQIntLaurent r₆ =
      ((PowerSeries.X ^ 31 *
        (((-(polyQRight 292 - Polynomial.X ^ 286 * polyQRight 6) : ℤ[X]) : PowerSeries ℤ) *
          inv5 * inv6) : PowerSeries ℤ) : LaurentSeries ℤ) := by
    rw [rightQIntLaurent_evalCF_of_zero_head_lt_one (rest := [3, 7, 15, 1, 292]) hl5_pos hr5_lt1,
      rightQIntLaurent_evalCF_of_zero_head_lt_one (rest := [3, 7, 15, 1, 6]) hl6_pos hr6_lt1,
      ← PowerSeries.coe_sub]
    congr 1
    have hps_cross : ((posCFNumSharp l₅ : PowerSeries ℤ) * (posCFDenSharp l₆ : PowerSeries ℤ) -
        (posCFDenSharp l₅ : PowerSeries ℤ) * (posCFNumSharp l₆ : PowerSeries ℤ)) =
        PowerSeries.X ^ 31 *
          (((-(polyQRight 292 - Polynomial.X ^ 286 * polyQRight 6) : ℤ[X]) : PowerSeries ℤ)) := by
      simpa using congrArg (Polynomial.coeToPowerSeries.ringHom : ℤ[X] →+* PowerSeries ℤ) hcross
    calc (posCFNumSharp l₅ : PowerSeries ℤ) * inv5 - (posCFNumSharp l₆ : PowerSeries ℤ) * inv6
        = (posCFNumSharp l₅ : PowerSeries ℤ) * inv5 *
            ((posCFDenSharp l₆ : PowerSeries ℤ) * inv6) -
            (posCFNumSharp l₆ : PowerSeries ℤ) * inv6 *
              ((posCFDenSharp l₅ : PowerSeries ℤ) * inv5) := by
          rw [mul_invPowerSeriesOfEvalZeroOne hv5_0, mul_invPowerSeriesOfEvalZeroOne hv6_0,
            mul_one, mul_one]
      _ = ((posCFNumSharp l₅ : PowerSeries ℤ) * (posCFDenSharp l₆ : PowerSeries ℤ) -
            (posCFDenSharp l₅ : PowerSeries ℤ) * (posCFNumSharp l₆ : PowerSeries ℤ)) *
            inv5 * inv6 := by ring
      _ = _ := by rw [hps_cross]; ring
  rw [hdiff_eq]; exact orderTop_coe_powerSeries_mul_X_pow 31 _

private def listAdd : List ℤ → List ℤ → List ℤ
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys => (x + y) :: listAdd xs ys

private def listMul : List ℤ → List ℤ → List ℤ
  | [], _ => []
  | x :: xs, ys => listAdd (ys.map (x * ·)) (0 :: listMul xs ys)

private def listSharpPairAux (u₂ v₂ u₁ v₁ : List ℤ) :
    List ℤ → List ℤ × List ℤ × List ℤ × List ℤ
  | [] => (u₂, v₂, u₁, v₁)
  | [a] =>
    let q := List.replicate a.toNat 1
    (listAdd (0 :: listMul q u₂) u₁, listAdd (0 :: listMul q v₂) v₁, u₂, v₂)
  | a :: b :: rest =>
    let qa := List.replicate a.toNat 1
    let qb := List.replicate b.toNat 1
    let u₃ := listAdd (0 :: listMul qa u₂) u₁
    let v₃ := listAdd (0 :: listMul qa v₂) v₁
    let u₄ := listAdd (listMul qb u₃) (List.replicate (a.toNat + b.toNat) 0 ++ u₂)
    let v₄ := listAdd (listMul qb v₃) (List.replicate (a.toNat + b.toNat) 0 ++ v₂)
    listSharpPairAux u₄ v₄ u₃ v₃ rest

private def listSharpPair : List ℤ → List ℤ × List ℤ
  | [] => ([1], [])
  | [a₁] => (List.replicate a₁.toNat 1, [1])
  | a₁ :: a₂ :: rest =>
    let u₁ := List.replicate a₁.toNat 1
    let u₂ := listAdd (listMul (List.replicate a₂.toNat 1) u₁)
      (List.replicate (a₁.toNat + a₂.toNat - 1) 0 ++ [1])
    let v₂ := listMul (List.replicate a₂.toNat 1) [1]
    let q := listSharpPairAux u₂ v₂ u₁ [1] rest
    (q.1, q.2.1)

private noncomputable def listToPoly : List ℤ → ℤ[X]
  | [] => 0
  | x :: xs => Polynomial.C x + Polynomial.X * listToPoly xs

private lemma listToPoly_coeff (l : List ℤ) (k : ℕ) :
    (listToPoly l).coeff k = l.getD k 0 := by
  induction l generalizing k with
  | nil => simp [listToPoly]
  | cons x xs ih =>
    cases k with
    | zero => simp [listToPoly]
    | succ k =>
      rw [listToPoly, Polynomial.coeff_add, Polynomial.coeff_C_succ, zero_add,
        Polynomial.coeff_X_mul, ih]
      rfl

private lemma listToPoly_add (xs ys : List ℤ) :
    listToPoly (listAdd xs ys) = listToPoly xs + listToPoly ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp [listAdd, listToPoly]
  | cons x xs ih =>
    cases ys with
    | nil => simp [listAdd, listToPoly]
    | cons y ys => simp only [listAdd, listToPoly, ih, map_add]; ring

private lemma listToPoly_map_mul (c : ℤ) (ys : List ℤ) :
    listToPoly (ys.map (c * ·)) = Polynomial.C c * listToPoly ys := by
  induction ys with
  | nil => simp [listToPoly]
  | cons y ys ih => simp only [List.map_cons, listToPoly, ih, map_mul]; ring

private lemma listToPoly_mul (xs ys : List ℤ) :
    listToPoly (listMul xs ys) = listToPoly xs * listToPoly ys := by
  induction xs with
  | nil => simp [listMul, listToPoly]
  | cons x xs ih =>
    simp only [listMul, listToPoly_add, listToPoly_map_mul, listToPoly, map_zero, ih]; ring

private lemma listToPoly_replicate_zero_append (k : ℕ) (xs : List ℤ) :
    listToPoly (List.replicate k 0 ++ xs) = Polynomial.X ^ k * listToPoly xs := by
  induction k with
  | zero => simp
  | succ k ih =>
    simp only [List.replicate_succ, List.cons_append, listToPoly, map_zero, zero_add, ih,
      pow_succ']
    ring

private lemma listToPoly_qRight (n : ℕ) :
    listToPoly (List.replicate n 1) = polyQRight n := by
  induction n with
  | zero => simp [listToPoly]
  | succ n ih => simp only [List.replicate_succ, listToPoly, ih, map_one, polyQRight_succ']

private lemma listSharpPairAux_toPoly (u₂ v₂ u₁ v₁ : List ℤ) (rest : List ℤ) :
    let q := listSharpPairAux u₂ v₂ u₁ v₁ rest
    let p :=
      posCFSharpPairAux (listToPoly u₂) (listToPoly v₂) (listToPoly u₁) (listToPoly v₁) rest
    (listToPoly q.1, listToPoly q.2.1, listToPoly q.2.2.1, listToPoly q.2.2.2) = p := by
  match rest with
  | [] => simp [listSharpPairAux, posCFSharpPairAux_nil]
  | [a] =>
    simp only [listSharpPairAux, posCFSharpPairAux_singleton, listToPoly_add, listToPoly_mul,
      listToPoly_qRight, listToPoly, map_zero, zero_add]
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext rfl rfl)) <;> ring
  | a :: b :: tl =>
    simp only [listSharpPairAux, posCFSharpPairAux_cons_cons]
    let qa : List ℤ := List.replicate a.toNat 1
    let qb : List ℤ := List.replicate b.toNat 1
    let u₃ := listAdd (0 :: listMul qa u₂) u₁
    let v₃ := listAdd (0 :: listMul qa v₂) v₁
    let u₄ := listAdd (listMul qb u₃) (List.replicate (a.toNat + b.toNat) 0 ++ u₂)
    let v₄ := listAdd (listMul qb v₃) (List.replicate (a.toNat + b.toNat) 0 ++ v₂)
    have h1 : listToPoly u₃ =
        Polynomial.X * polyQRight a.toNat * listToPoly u₂ + listToPoly u₁ := by
      simp [u₃, qa, listToPoly_add, listToPoly, listToPoly_mul, listToPoly_qRight]; ring
    have h2 : listToPoly v₃ =
        Polynomial.X * polyQRight a.toNat * listToPoly v₂ + listToPoly v₁ := by
      simp [v₃, qa, listToPoly_add, listToPoly, listToPoly_mul, listToPoly_qRight]; ring
    have h3 : listToPoly u₄ = polyQRight b.toNat * (Polynomial.X * polyQRight a.toNat *
        listToPoly u₂ + listToPoly u₁) + Polynomial.X ^ (a.toNat + b.toNat) * listToPoly u₂ := by
      rw [listToPoly_add, listToPoly_mul, listToPoly_qRight, h1, listToPoly_replicate_zero_append]
    have h4 : listToPoly v₄ = polyQRight b.toNat * (Polynomial.X * polyQRight a.toNat *
        listToPoly v₂ + listToPoly v₁) + Polynomial.X ^ (a.toNat + b.toNat) * listToPoly v₂ := by
      rw [listToPoly_add, listToPoly_mul, listToPoly_qRight, h2, listToPoly_replicate_zero_append]
    have ih := listSharpPairAux_toPoly u₄ v₄ u₃ v₃ tl
    dsimp only at ih ⊢; rwa [h1, h2, h3, h4] at ih

private lemma listSharpPair_toPoly (a₁ a₂ : ℤ) (ha₁ : 0 ≤ a₁) (rest : List ℤ) :
    (listToPoly (listSharpPair (a₁ :: a₂ :: rest)).1,
      listToPoly (listSharpPair (a₁ :: a₂ :: rest)).2) =
      posCFSharpPair (a₁ :: a₂ :: rest) := by
  simp only [listSharpPair, posCFSharpPair_cons_cons, posCFSharpHead_nonneg ha₁]
  let u₁ : List ℤ := List.replicate a₁.toNat 1
  let u₂ : List ℤ := listAdd (listMul (List.replicate a₂.toNat 1) u₁)
    (List.replicate (a₁.toNat + a₂.toNat - 1) 0 ++ [1])
  let v₂ : List ℤ := listMul (List.replicate a₂.toNat 1) [1]
  have hu1 : listToPoly u₁ = polyQRight a₁.toNat := listToPoly_qRight _
  have hv1 : listToPoly [1] = 1 := by simp [listToPoly]
  have hu2 : listToPoly u₂ =
      polyQRight a₂.toNat * polyQRight a₁.toNat + Polynomial.X ^ (a₁.toNat + a₂.toNat - 1) := by
    rw [listToPoly_add, listToPoly_mul, listToPoly_qRight, hu1,
      listToPoly_replicate_zero_append, hv1, mul_one]
  have hv2 : listToPoly v₂ = polyQRight a₂.toNat * 1 := by
    rw [listToPoly_mul, listToPoly_qRight, hv1]
  have haux := listSharpPairAux_toPoly u₂ v₂ u₁ [1] rest
  dsimp only at haux ⊢; rw [hu2, hv2, hu1, hv1] at haux
  exact Prod.ext (congrArg (fun p ↦ p.1) haux) (congrArg (fun p ↦ p.2.1) haux)

/-- **Example (lines 1334–1342)**: exact first 31 coefficients (`0 ≤ k ≤ 30`) of `[1/π]_q` and
vanishing of all negative-degree coefficients. -/
theorem qReal_inv_pi_coeff (k : ℕ) (hk : k ≤ 30) :
    (qReal Real.pi⁻¹).coeff (k : ℤ) = invPiCoeffs[k]! := by
  let l₆ : List ℤ := [0, 3, 7, 15, 1, 6]
  let r₅ := GenContFract.evalCF (([0, 3, 7, 15, 1, 292] : List ℤ).map (Int.cast : ℤ → ℚ))
  let r₆ := GenContFract.evalCF (l₆.map (Int.cast : ℤ → ℚ))
  have h31 : (31 : WithTop ℤ) ≤ (qReal Real.pi⁻¹ - rightQIntLaurent r₆).orderTop := by
    have hdiff : qReal Real.pi⁻¹ - rightQIntLaurent r₆ = (qReal Real.pi⁻¹ - rightQIntLaurent r₅) +
        (rightQIntLaurent r₅ - rightQIntLaurent r₆) := by ring
    rw [hdiff]
    exact le_trans (le_min orderTop_qReal_inv_pi_sub_r5 orderTop_r5_sub_r6)
      HahnSeries.min_orderTop_le_orderTop_add
  have hagree : (qReal Real.pi⁻¹).coeff (k : ℤ) = (rightQIntLaurent r₆).coeff (k : ℤ) := by
    have h0 := (HahnSeries.le_orderTop_iff_forall.mp h31) (k : ℤ)
      (WithTop.coe_lt_coe.mpr (by omega : (k : ℤ) < 31))
    rwa [HahnSeries.coeff_sub, sub_eq_zero] at h0
  have hl6_pos : IsPosCF l₆ := by
    dsimp only [l₆]; rw [isPosCF_cons_iff]; simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro z (rfl | rfl | rfl | rfl | rfl) <;> decide
  have hr6_lt1 : r₆ < 1 := evalCF_lt_one_of_zero_cons_cons (by decide) (by decide) fun z hz ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl <;> decide
  have hv6_0 : (posCFDenSharp l₆).eval 0 = 1 :=
    (posCF_sharp_eval_zero_of_zero_head_lt_one hl6_pos hr6_lt1).2
  let P₃₀ : ℤ[X] := listToPoly invPiCoeffs
  have hpair := listSharpPair_toPoly 0 3 le_rfl [7, 15, 1, 6]
  have hu6_eq : posCFNumSharp l₆ = listToPoly (listSharpPair l₆).1 := by
    simpa [posCFNumSharp_def] using (congrArg Prod.fst hpair).symm
  have hv6_eq : posCFDenSharp l₆ = listToPoly (listSharpPair l₆).2 := by
    simpa [posCFDenSharp_def] using (congrArg Prod.snd hpair).symm
  have hzero_list : ∀ j : Fin 31,
      (listSharpPair l₆).1.getD j.1 0 - (listMul invPiCoeffs (listSharpPair l₆).2).getD j.1 0 =
        0 := by decide
  have hzero_poly : ∀ j : ℕ, j < 31 →
      (posCFNumSharp l₆ - P₃₀ * posCFDenSharp l₆).coeff j = 0 := fun j hj ↦ by
    rw [Polynomial.coeff_sub, hu6_eq, hv6_eq, ← listToPoly_mul, listToPoly_coeff,
      listToPoly_coeff]
    exact hzero_list ⟨j, hj⟩
  have hord_diff : (31 : WithTop ℤ) ≤
      (((posCFNumSharp l₆ - P₃₀ * posCFDenSharp l₆ : ℤ[X]) : PowerSeries ℤ) :
        LaurentSeries ℤ).orderTop := by
    rw [HahnSeries.le_orderTop_iff_forall]
    intro z hz
    have hz' : z < 31 := WithTop.coe_lt_coe.mp hz
    rw [← polyToLaurentZ_apply, coeff_polyToLaurentZ]
    split_ifs with hneg <;> [rfl; exact hzero_poly z.toNat (by omega)]
  have hdiff_r6 : rightQIntLaurent r₆ - ((P₃₀ : PowerSeries ℤ) : LaurentSeries ℤ) =
      ((((posCFNumSharp l₆ - P₃₀ * posCFDenSharp l₆ : ℤ[X]) : PowerSeries ℤ) *
        invPowerSeriesOfEvalZeroOne (posCFDenSharp l₆) : PowerSeries ℤ) : LaurentSeries ℤ) := by
    rw [rightQIntLaurent_evalCF_of_zero_head_lt_one (rest := [3, 7, 15, 1, 6]) hl6_pos hr6_lt1,
      ← PowerSeries.coe_sub]
    congr 1
    calc (posCFNumSharp l₆ : PowerSeries ℤ) * invPowerSeriesOfEvalZeroOne (posCFDenSharp l₆) -
          (P₃₀ : PowerSeries ℤ)
        = (posCFNumSharp l₆ : PowerSeries ℤ) * invPowerSeriesOfEvalZeroOne (posCFDenSharp l₆) -
            (P₃₀ : PowerSeries ℤ) * ((posCFDenSharp l₆ : PowerSeries ℤ) *
              invPowerSeriesOfEvalZeroOne (posCFDenSharp l₆)) := by
          rw [mul_invPowerSeriesOfEvalZeroOne hv6_0, mul_one]
      _ = ((posCFNumSharp l₆ - P₃₀ * posCFDenSharp l₆ : ℤ[X]) : PowerSeries ℤ) *
            invPowerSeriesOfEvalZeroOne (posCFDenSharp l₆) := by
          simp [Polynomial.coe_sub, Polynomial.coe_mul]; ring
  have hord_r6 : (31 : WithTop ℤ) ≤
      (rightQIntLaurent r₆ - ((P₃₀ : PowerSeries ℤ) : LaurentSeries ℤ)).orderTop := by
    rw [hdiff_r6, PowerSeries.coe_mul]
    refine le_trans ?_ HahnSeries.orderTop_add_le_mul
    simpa using add_le_add hord_diff (orderTop_coe_powerSeries_nonneg _)
  have h0_r6 := (HahnSeries.le_orderTop_iff_forall.mp hord_r6) (k : ℤ)
    (WithTop.coe_lt_coe.mpr (by omega : (k : ℤ) < 31))
  rw [HahnSeries.coeff_sub, sub_eq_zero] at h0_r6
  rw [hagree, h0_r6, ← polyToLaurentZ_apply, coeff_polyToLaurentZ,
    ite_eq_right_iff.mpr (by omega), Int.toNat_natCast, listToPoly_coeff]
  have hlen : invPiCoeffs.length = 31 := by decide
  rw [List.getD_eq_getElem?_getD, getElem!_def]
  simp [List.getElem?_eq_getElem (by omega : k < invPiCoeffs.length)]

theorem qReal_inv_pi_coeff_neg {k : ℤ} (hk : k < 0) :
    (qReal Real.pi⁻¹).coeff k = 0 := by
  have hc := (orderTop_qReal_of_mem_Ioo irrational_pi.inv (inv_pos.mpr Real.pi_pos)
    inv_pi_mem_Ico.2).1
  have hfl : ⌊1 / Real.pi⁻¹⌋ = 3 := by
    simpa [one_div, inv_inv] using Real.floor_pi_eq_three
  exact hc k (by omega)

/-- Explicit 31-term expansion of `[1/π]_q` up to `O(q^{31})` (Section 4.1, lines 1334–1342). -/
theorem qReal_inv_pi_coeffs_explicit :
    (qReal Real.pi⁻¹).coeff 0 = 0 ∧ (qReal Real.pi⁻¹).coeff 1 = 0 ∧
      (qReal Real.pi⁻¹).coeff 2 = 0 ∧ (qReal Real.pi⁻¹).coeff 3 = 1 ∧
      (qReal Real.pi⁻¹).coeff 4 = 0 ∧ (qReal Real.pi⁻¹).coeff 5 = -1 ∧
      (qReal Real.pi⁻¹).coeff 6 = -1 ∧ (qReal Real.pi⁻¹).coeff 7 = 1 ∧
      (qReal Real.pi⁻¹).coeff 8 = 2 ∧ (qReal Real.pi⁻¹).coeff 9 = 0 ∧
      (qReal Real.pi⁻¹).coeff 10 = -4 ∧ (qReal Real.pi⁻¹).coeff 11 = -1 ∧
      (qReal Real.pi⁻¹).coeff 12 = 5 ∧ (qReal Real.pi⁻¹).coeff 13 = 5 ∧
      (qReal Real.pi⁻¹).coeff 14 = -6 ∧ (qReal Real.pi⁻¹).coeff 15 = -11 ∧
      (qReal Real.pi⁻¹).coeff 16 = 3 ∧ (qReal Real.pi⁻¹).coeff 17 = 20 ∧
      (qReal Real.pi⁻¹).coeff 18 = 6 ∧ (qReal Real.pi⁻¹).coeff 19 = -28 ∧
      (qReal Real.pi⁻¹).coeff 20 = -26 ∧ (qReal Real.pi⁻¹).coeff 21 = 31 ∧
      (qReal Real.pi⁻¹).coeff 22 = 58 ∧ (qReal Real.pi⁻¹).coeff 23 = -17 ∧
      (qReal Real.pi⁻¹).coeff 24 = -103 ∧ (qReal Real.pi⁻¹).coeff 25 = -28 ∧
      (qReal Real.pi⁻¹).coeff 26 = 146 ∧ (qReal Real.pi⁻¹).coeff 27 = 131 ∧
      (qReal Real.pi⁻¹).coeff 28 = -165 ∧ (qReal Real.pi⁻¹).coeff 29 = -299 ∧
      (qReal Real.pi⁻¹).coeff 30 = 94 := by
  refine ⟨qReal_inv_pi_coeff 0 (by decide), qReal_inv_pi_coeff 1 (by decide),
    qReal_inv_pi_coeff 2 (by decide), qReal_inv_pi_coeff 3 (by decide),
    qReal_inv_pi_coeff 4 (by decide), qReal_inv_pi_coeff 5 (by decide),
    qReal_inv_pi_coeff 6 (by decide), qReal_inv_pi_coeff 7 (by decide),
    qReal_inv_pi_coeff 8 (by decide), qReal_inv_pi_coeff 9 (by decide),
    qReal_inv_pi_coeff 10 (by decide), qReal_inv_pi_coeff 11 (by decide),
    qReal_inv_pi_coeff 12 (by decide), qReal_inv_pi_coeff 13 (by decide),
    qReal_inv_pi_coeff 14 (by decide), qReal_inv_pi_coeff 15 (by decide),
    qReal_inv_pi_coeff 16 (by decide), qReal_inv_pi_coeff 17 (by decide),
    qReal_inv_pi_coeff 18 (by decide), qReal_inv_pi_coeff 19 (by decide),
    qReal_inv_pi_coeff 20 (by decide), qReal_inv_pi_coeff 21 (by decide),
    qReal_inv_pi_coeff 22 (by decide), qReal_inv_pi_coeff 23 (by decide),
    qReal_inv_pi_coeff 24 (by decide), qReal_inv_pi_coeff 25 (by decide),
    qReal_inv_pi_coeff 26 (by decide), qReal_inv_pi_coeff 27 (by decide),
    qReal_inv_pi_coeff 28 (by decide), qReal_inv_pi_coeff 29 (by decide),
    qReal_inv_pi_coeff 30 (by decide)⟩

/-! ### 3. Rational One-Sided Convergence (Section 4.1, lines 1347–1353) -/

private lemma posCFSharpPairAux_dvd (P : ℤ[X]) :
    ∀ (rest : List ℤ) (u₂ v₂ u₁ v₁ : ℤ[X]), P ∣ u₂ → P ∣ u₁ →
      P ∣ (posCFSharpPairAux u₂ v₂ u₁ v₁ rest).1 ∧
        P ∣ (posCFSharpPairAux u₂ v₂ u₁ v₁ rest).2.2.1
  | [], _, _, _, _, hu₂, hu₁ => by rw [posCFSharpPairAux_nil]; exact ⟨hu₂, hu₁⟩
  | [a], _, _, _, _, hu₂, hu₁ => by
    rw [posCFSharpPairAux_singleton]; exact ⟨dvd_add (dvd_mul_of_dvd_right hu₂ _) hu₁, hu₂⟩
  | a :: b :: tl, _, _, _, _, hu₂, hu₁ => by
    rw [posCFSharpPairAux_cons_cons]
    have hu₃ := dvd_add (dvd_mul_of_dvd_right hu₂ (Polynomial.X * polyQRight a.toNat)) hu₁
    exact posCFSharpPairAux_dvd P tl _ _ _ _
      (dvd_add (dvd_mul_of_dvd_right hu₃ _) (dvd_mul_of_dvd_right hu₂ _)) hu₃

private lemma evalCF_ge_one_of_pos :
    ∀ {a : ℤ} {tl : List ℤ}, 1 ≤ a → (∀ z ∈ tl, 1 ≤ z) →
      (1 : ℚ) ≤ GenContFract.evalCF ((a :: tl).map (Int.cast : ℤ → ℚ))
  | a, [], ha, _ => by simpa using (by exact_mod_cast ha : (1 : ℚ) ≤ a)
  | a, b :: cs, ha, htl => by
    have hpos : 0 < GenContFract.evalCF ((b :: cs).map (Int.cast : ℤ → ℚ)) :=
      GenContFract.evalCF_pos_of_pos (List.cons_ne_nil b cs) fun q hq ↦ by
        rcases List.mem_cons.mp hq with rfl | hq'
        · have := htl q List.mem_cons_self; omega
        · have := htl q (List.mem_cons_of_mem b hq'); omega
    have haq : (1 : ℚ) ≤ a := by exact_mod_cast ha
    simp only [List.map_cons, GenContFract.evalCF_cons_cons] at hpos ⊢
    linarith [inv_pos.mpr hpos]

private lemma leftQIntLaurent_evalCF_of_even_zero_head {a₁ : ℤ} {rest : List ℤ}
    (hl : IsPosCF (0 :: a₁ :: rest)) (hev : Even (0 :: a₁ :: rest).length) :
    leftQIntLaurent ((GenContFract.evalCF ((0 :: a₁ :: rest).map (Int.cast : ℤ → ℚ)) : ℚ) :
        OnePoint ℚ) =
      (((posCFNumFlat (0 :: a₁ :: rest) : PowerSeries ℤ) *
        invPowerSeriesOfEvalZeroOne (posCFDenFlat (0 :: a₁ :: rest)) : PowerSeries ℤ) :
        LaurentSeries ℤ) := by
  have hv_sharp : (posCFDenSharp (0 :: a₁ :: rest)).eval 0 = 1 :=
    (posCF_sharp_eval_zero hl).1 le_rfl
  have hv_dl : (posCFDenSharp (0 :: a₁ :: rest).dropLast).eval 0 = 1 :=
    (posCF_sharp_eval_zero (isPosCF_dropLast hl (by simp))).1 (by cases rest <;> simp)
  have hv0 : (posCFDenFlat (0 :: a₁ :: rest)).eval 0 = 1 := by
    rw [posCF_bbl_den hev (by simp), Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_X,
      hv_sharp, hv_dl]
    ring
  apply intLaurentToRat_injective
  rw [intLaurentToRat_leftQIntLaurent, leftQRatVal_posCF hl, PowerSeries.coe_mul, map_mul,
    ← polyToLaurentZ_apply, intLaurentToRat_polyToLaurentZ, intLaurentToRat_invPowerSeries hv0,
    ← map_mul, div_eq_mul_inv]

private lemma orderTop_right_left_of_pos_lt_inv_succ {N : ℕ} {r : ℚ}
    (hr0 : 0 < r) (hrN : r < 1 / ((N : ℚ) + 1)) :
    (N : WithTop ℤ) ≤ (rightQIntLaurent r).orderTop ∧
      (N : WithTop ℤ) ≤ (leftQIntLaurent (r : OnePoint ℚ)).orderTop := by
  have hr1 : r < 1 := lt_of_lt_of_le hrN
    (div_le_one_of_le₀ (by exact_mod_cast (by omega : 1 ≤ N + 1)) (by positivity))
  have hl_pos := isPosCF_evenRegularCF r
  have hl_ev := evenRegularCF_even r
  have hl_len := evenRegularCF_length_ge_two r
  have hl_eval := evalCF_evenRegularCF r
  obtain ⟨a₀, tl₀, h0⟩ := List.exists_cons_of_ne_nil (isPosCF_ne_nil hl_pos)
  have htl0_ne : tl₀ ≠ [] := fun hnil ↦ by rw [h0, hnil] at hl_len; simp at hl_len
  obtain ⟨a₁, rest, h1⟩ := List.exists_cons_of_ne_nil htl0_ne
  have hl_eq : evenRegularCF r = a₀ :: a₁ :: rest := by rw [h0, h1]
  have ha₁ : 1 ≤ a₁ := (isPosCF_cons_iff.mp (hl_eq ▸ hl_pos)) a₁ List.mem_cons_self
  have hrest : ∀ z ∈ rest, 1 ≤ z := fun z hz ↦
    (isPosCF_cons_iff.mp (hl_eq ▸ hl_pos)) z (List.mem_cons_of_mem a₁ hz)
  set t : ℚ := GenContFract.evalCF ((a₁ :: rest).map (Int.cast : ℤ → ℚ))
  have ht1 : 1 ≤ t := evalCF_ge_one_of_pos ha₁ hrest
  have ht_le : t ≤ (a₁ : ℚ) + 1 := by
    cases rest with
    | nil => simp [t]
    | cons b cs =>
      have hinv := inv_le_one_of_one_le₀ (evalCF_ge_one_of_pos (hrest b List.mem_cons_self)
        fun z hz ↦ hrest z (List.mem_cons_of_mem b hz))
      simp only [t, List.map_cons, GenContFract.evalCF_cons_cons] at hinv ⊢
      linarith
  have hr_cf : r = (a₀ : ℚ) + t⁻¹ := by
    rw [← hl_eval, hl_eq]; simp [t, GenContFract.evalCF_cons_cons]
  have ha₀ : a₀ = 0 := by
    have h1 : a₀ < 1 := Int.cast_lt (R := ℚ).mp (by
      push_cast; linarith [inv_pos.mpr (by linarith : 0 < t)])
    have h2 : -1 < a₀ := Int.cast_lt (R := ℚ).mp (by
      push_cast; linarith [inv_le_one_of_one_le₀ ht1])
    omega
  subst ha₀
  have hr_inv : r⁻¹ = t := by rw [hr_cf, Int.cast_zero, zero_add, inv_inv]
  have hN_lt : (N : ℚ) + 1 < r⁻¹ := by simpa [one_div] using one_div_lt_one_div_of_lt hr0 hrN
  have hNa1 : N + 1 ≤ a₁.toNat := by
    have hltz : (N : ℤ) < a₁ := Int.cast_lt (R := ℚ).mp (by push_cast; linarith)
    omega
  let P : ℤ[X] := Polynomial.X ^ N
  let u₂ : ℤ[X] := polyQRight a₁.toNat * (posCFSharpHead 0).1 +
    Polynomial.X ^ ((0 : ℤ).toNat + a₁.toNat - 1)
  have hdvd2 : P ∣ u₂ := by
    have hu2 : u₂ = Polynomial.X ^ (a₁.toNat - 1) := by
      simp [u₂, posCFSharpHead_nonneg (le_refl 0), polyQRight_zero]
    rw [hu2]; exact pow_dvd_pow Polynomial.X (by omega)
  have hdvd1 : P ∣ (posCFSharpHead 0).1 := by
    simp [posCFSharpHead_nonneg (le_refl 0), polyQRight_zero]
  have haux := posCFSharpPairAux_dvd P rest u₂ (polyQRight a₁.toNat * (posCFSharpHead 0).2)
    (posCFSharpHead 0).1 (posCFSharpHead 0).2 hdvd2 hdvd1
  have hsharp_dvd : P ∣ posCFNumSharp (evenRegularCF r) := by
    rw [hl_eq, posCFNumSharp_cons_cons]; exact haux.1
  have hdl_dvd : P ∣ posCFNumSharp (evenRegularCF r).dropLast := by
    rw [hl_eq]
    have hprev := congrArg Prod.fst (posCFSharpPair_prev_eq_dropLast 0 a₁ rest)
    dsimp only at hprev
    rw [posCFNumSharp_def, ← hprev]; exact haux.2
  have hflat_dvd : P ∣ posCFNumFlat (evenRegularCF r) := by
    rw [posCF_bbl_num hl_ev hl_len]
    exact dvd_add (dvd_mul_of_dvd_right hsharp_dvd _) (dvd_mul_of_dvd_right hdl_dvd _)
  obtain ⟨Ws, hWs⟩ := hsharp_dvd
  obtain ⟨Wf, hWf⟩ := hflat_dvd
  have hr_eq : rightQIntLaurent r = ((PowerSeries.X ^ N * ((Ws : PowerSeries ℤ) *
      invPowerSeriesOfEvalZeroOne (posCFDenSharp (0 :: a₁ :: rest))) : PowerSeries ℤ) :
        LaurentSeries ℤ) := by
    have h1 := rightQIntLaurent_evalCF_of_zero_head_lt_one (hl_eq ▸ hl_pos)
      (by rwa [← hl_eq, hl_eval])
    rw [← hl_eq, hl_eval] at h1
    rw [h1, ← hl_eq, hWs]; simp [P, Polynomial.coe_mul, Polynomial.coe_pow, mul_assoc]
  have hl_eq_laur : leftQIntLaurent (r : OnePoint ℚ) = ((PowerSeries.X ^ N *
      ((Wf : PowerSeries ℤ) * invPowerSeriesOfEvalZeroOne (posCFDenFlat (0 :: a₁ :: rest))) :
        PowerSeries ℤ) : LaurentSeries ℤ) := by
    have h1 := leftQIntLaurent_evalCF_of_even_zero_head (hl_eq ▸ hl_pos) (hl_eq ▸ hl_ev)
    rw [← hl_eq, hl_eval] at h1
    rw [h1, ← hl_eq, hWf]; simp [P, Polynomial.coe_mul, Polynomial.coe_pow, mul_assoc]
  exact ⟨hr_eq ▸ orderTop_coe_powerSeries_mul_X_pow N _,
    hl_eq_laur ▸ orderTop_coe_powerSeries_mul_X_pow N _⟩

private lemma pgl2qLaurentPerm_tendsto_laurentDist {ι : Type*} {l : Filter ι}
    (M : PGL(2, ℤ)) {f : ι → LaurentSeries ℤ} {f₀ : LaurentSeries ℤ}
    {g : ι → LaurentSeries ℤ} {g₀ : LaurentSeries ℤ}
    (ht : Tendsto (fun i ↦ laurentDist (f i) f₀) l (𝓝 0))
    (heq_i : ∀ᶠ i in l,
      pgl2qLaurentPerm M
        ((intLaurentToRat (f i) : LaurentSeries ℚ) : OnePoint (LaurentSeries ℚ)) =
        ((intLaurentToRat (g i) : LaurentSeries ℚ) : OnePoint (LaurentSeries ℚ)))
    (heq_0 :
      pgl2qLaurentPerm M
        ((intLaurentToRat f₀ : LaurentSeries ℚ) : OnePoint (LaurentSeries ℚ)) =
        ((intLaurentToRat g₀ : LaurentSeries ℚ) : OnePoint (LaurentSeries ℚ))) :
    Tendsto (fun i ↦ laurentDist (g i) g₀) l (𝓝 0) := by
  induction hp : pgl2qHom M using Matrix.ProjGenLinGroup.induction_on with | mk G =>
  let a : LaurentSeries ℚ := (toRatFunc (G 0 0) : LaurentSeries ℚ)
  let b : LaurentSeries ℚ := (toRatFunc (G 0 1) : LaurentSeries ℚ)
  let c : LaurentSeries ℚ := (toRatFunc (G 1 0) : LaurentSeries ℚ)
  let d : LaurentSeries ℚ := (toRatFunc (G 1 1) : LaurentSeries ℚ)
  have hact (u v : LaurentSeries ℤ) (huv :
      pgl2qLaurentPerm M ((intLaurentToRat u : LaurentSeries ℚ) :
        OnePoint (LaurentSeries ℚ)) =
        ((intLaurentToRat v : LaurentSeries ℚ) : OnePoint (LaurentSeries ℚ))) :
      c * intLaurentToRat u + d ≠ 0 ∧
        intLaurentToRat v = (a * intLaurentToRat u + b) / (c * intLaurentToRat u + d) := by
    rw [pgl2qLaurentPerm_smul, hp, pglLambdaToLaurentRat_mk, OnePoint.pglMk_smul,
      OnePoint.smul_some_eq_ite] at huv
    simp only [Matrix.GeneralLinearGroup.map_apply, RingHom.comp_apply] at huv
    change (if c * intLaurentToRat u + d = 0 then (∞ : OnePoint (LaurentSeries ℚ)) else
        (((a * intLaurentToRat u + b) / (c * intLaurentToRat u + d) : LaurentSeries ℚ) :
          OnePoint (LaurentSeries ℚ))) =
      ((intLaurentToRat v : LaurentSeries ℚ) : OnePoint (LaurentSeries ℚ)) at huv
    by_cases hden : c * intLaurentToRat u + d = 0
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hden h] at huv
      exact absurd huv.symm (OnePoint.coe_ne_infty _)
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hden, OnePoint.coe_eq_coe] at huv
      exact ⟨hden, huv.symm⟩
  obtain ⟨hden0, hg₀_eq⟩ := hact f₀ g₀ heq_0
  let mob : LaurentSeries ℚ → LaurentSeries ℚ := fun z ↦ (a * z + b) / (c * z + d)
  have hmob : ContinuousAt mob (intLaurentToRat f₀) := ContinuousAt.div
    (((continuousAt_const (y := a)).mul continuousAt_id).add (continuousAt_const (y := b)))
    (((continuousAt_const (y := c)).mul continuousAt_id).add (continuousAt_const (y := d)))
    hden0
  have hcomp : Tendsto (fun i ↦ mob (intLaurentToRat (f i))) l (𝓝 (intLaurentToRat g₀)) := by
    rw [← hg₀_eq.symm]
    exact hmob.tendsto.comp ((tendsto_laurentDist_iff_tendsto_rat f f₀).mp ht)
  exact (tendsto_laurentDist_iff_tendsto_rat g g₀).mpr
    (hcomp.congr' (heq_i.mono fun i hi ↦ (hact (f i) (g i) hi).2.symm))

private lemma right_rat_convergence_zero_right {x_n : ℕ → ℚ}
    (ht : Tendsto (fun n ↦ (x_n n : ℝ)) atTop (𝓝 0))
    (hpos : ∀ᶠ n in atTop, (0 : ℚ) < x_n n) :
    Tendsto (fun n ↦ laurentDist (rightQIntLaurent (x_n n)) (rightQIntLaurent 0)) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ laurentDist (leftQIntLaurent (x_n n : OnePoint ℚ)) (rightQIntLaurent 0))
        atTop (𝓝 0) := by
  rw [tendsto_laurentDist_iff_orderTop_sub, tendsto_laurentDist_iff_orderTop_sub]
  have hfor : ∀ D : ℤ, ∀ᶠ n in atTop,
      (D : WithTop ℤ) ≤ (rightQIntLaurent (x_n n) - rightQIntLaurent 0).orderTop ∧
      (D : WithTop ℤ) ≤
        (leftQIntLaurent (x_n n : OnePoint ℚ) - rightQIntLaurent 0).orderTop := by
    intro D
    let N : ℕ := D.toNat
    have hDN : (D : WithTop ℤ) ≤ (N : WithTop ℤ) := WithTop.coe_le_coe.mpr (by omega)
    have hnear : ∀ᶠ n in atTop, |(x_n n : ℝ) - 0| < 1 / ((N : ℝ) + 1) :=
      Metric.tendsto_nhds.mp ht (1 / ((N : ℝ) + 1)) (by positivity)
    filter_upwards [hpos, hnear] with n hn_pos hn_near
    rw [sub_zero] at hn_near
    have hlt_rat : x_n n < 1 / ((N : ℚ) + 1) := by
      rw [← Rat.cast_lt (K := ℝ)]; push_cast; exact (abs_lt.mp hn_near).2
    obtain ⟨hR, hL⟩ := orderTop_right_left_of_pos_lt_inv_succ hn_pos hlt_rat
    simp_rw [rightQIntLaurent_zero, sub_zero]
    exact ⟨hDN.trans hR, hDN.trans hL⟩
  exact ⟨fun D ↦ (hfor D).mono fun _ h ↦ h.1, fun D ↦ (hfor D).mono fun _ h ↦ h.2⟩

private lemma left_rat_convergence_zero_left {x_n : ℕ → ℚ}
    (ht : Tendsto (fun n ↦ (x_n n : ℝ)) atTop (𝓝 0))
    (hneg : ∀ᶠ n in atTop, x_n n < (0 : ℚ)) :
    Tendsto (fun n ↦ laurentDist (rightQIntLaurent (x_n n))
        (leftQIntLaurent ((0 : ℚ) : OnePoint ℚ))) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ laurentDist (leftQIntLaurent (x_n n : OnePoint ℚ))
        (leftQIntLaurent ((0 : ℚ) : OnePoint ℚ))) atTop (𝓝 0) := by
  let u_n : ℕ → ℚ := fun n ↦ -(x_n n)
  obtain ⟨huR, huL⟩ := right_rat_convergence_zero_right
    (by simpa [u_n, neg_zero] using ht.neg) (hneg.mono fun n hn ↦ neg_pos.mpr hn)
  have hR (u : ℚ) : pgl2qLaurentPerm ModularGroup.pglN
      ((intLaurentToRat (rightQIntLaurent u) : LaurentSeries ℚ) : OnePoint (LaurentSeries ℚ)) =
      ((intLaurentToRat (leftQIntLaurent ((-u : ℚ) : OnePoint ℚ)) : LaurentSeries ℚ) :
        OnePoint (LaurentSeries ℚ)) := by
    have hp := pgl2qPerm_rightQRat_of_det_eq_neg_one ModularGroup.pglDet_pglN (u : OnePoint ℚ)
    rw [ModularGroup.pgl2zToPGL2_pglN_smul_coe] at hp
    have hc := congrArg coeRatFuncOnePoint hp
    rwa [coeRatFuncOnePoint_pgl2qPerm, coeRatFuncOnePoint_rightQRat,
      coeRatFuncOnePoint_leftQRat] at hc
  have hL (u : ℚ) : pgl2qLaurentPerm ModularGroup.pglN
      ((intLaurentToRat (leftQIntLaurent (u : OnePoint ℚ)) : LaurentSeries ℚ) :
        OnePoint (LaurentSeries ℚ)) =
      ((intLaurentToRat (rightQIntLaurent (-u)) : LaurentSeries ℚ) :
        OnePoint (LaurentSeries ℚ)) := by
    have hp := pgl2qPerm_leftQRat_of_det_eq_neg_one ModularGroup.pglDet_pglN (u : OnePoint ℚ)
    rw [ModularGroup.pgl2zToPGL2_pglN_smul_coe] at hp
    have hc := congrArg coeRatFuncOnePoint hp
    rwa [coeRatFuncOnePoint_pgl2qPerm, coeRatFuncOnePoint_leftQRat,
      coeRatFuncOnePoint_rightQRat] at hc
  have h0 : pgl2qLaurentPerm ModularGroup.pglN
      ((intLaurentToRat (rightQIntLaurent 0) : LaurentSeries ℚ) : OnePoint (LaurentSeries ℚ)) =
      ((intLaurentToRat (leftQIntLaurent ((0 : ℚ) : OnePoint ℚ)) : LaurentSeries ℚ) :
        OnePoint (LaurentSeries ℚ)) := by simpa using hR 0
  exact ⟨pgl2qLaurentPerm_tendsto_laurentDist ModularGroup.pglN huL
      (Eventually.of_forall fun n ↦ by simpa [u_n, neg_neg] using hL (u_n n)) h0,
    pgl2qLaurentPerm_tendsto_laurentDist ModularGroup.pglN huR
      (Eventually.of_forall fun n ↦ by simpa [u_n, neg_neg] using hR (u_n n)) h0⟩

private lemma exists_sl2z_smul_zero_eq (x : ℚ) :
    ∃ M : SL(2, ℤ), 0 < M 1 1 ∧
      ModularGroup.psl2zToPSL2 ℚ (M : PSL(2, ℤ)) • ((0 : ℚ) : OnePoint ℚ) = (x : OnePoint ℚ) := by
  obtain ⟨A, hA⟩ := ModularGroup.exists_psl2z_smul_infty_eq (x : OnePoint ℚ)
  have hS0 : ModularGroup.psl2zToPSL2 ℚ (ModularGroup.S : PSL(2, ℤ)) • ((0 : ℚ) : OnePoint ℚ) =
      (∞ : OnePoint ℚ) := by
    rw [ModularGroup.psl2zToPSL2_mk, OnePoint.pslMk_smul, OnePoint.smul_some_eq_ite]
    simp [Matrix.SpecialLinearGroup.coe_GL_coe_matrix, ModularGroup.coe_S]
  let γ : PSL(2, ℤ) := A * (ModularGroup.S : PSL(2, ℤ))
  have hγ : ModularGroup.psl2zToPSL2 ℚ γ • ((0 : ℚ) : OnePoint ℚ) = (x : OnePoint ℚ) := by
    simp only [γ, map_mul, mul_smul, hS0]; exact hA
  obtain ⟨M₀, hM₀⟩ := QuotientGroup.mk_surjective γ
  have hM₀_smul : ModularGroup.psl2zToPSL2 ℚ (M₀ : PSL(2, ℤ)) • ((0 : ℚ) : OnePoint ℚ) =
      (x : OnePoint ℚ) := by rwa [hM₀]
  have hsm := hM₀_smul
  rw [ModularGroup.psl2zToPSL2_mk,
    Matrix.ProjectiveSpecialLinearGroup.mk_smul_zero_eq_coe_iff] at hsm
  rcases lt_trichotomy (M₀ 1 1) 0 with hlt | h0 | hgt
  · refine ⟨-M₀, ?_, ?_⟩
    · have h : ((-M₀ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) 1 1 = -(M₀ 1 1) := by simp
      rw [h]; omega
    · rwa [Matrix.ProjectiveSpecialLinearGroup.mk_eq_mk_iff.mpr (Or.inr (neg_neg M₀).symm)]
  · exact absurd (by simp [h0]) hsm.1
  · exact ⟨M₀, hgt, hM₀_smul⟩

private lemma sl2z_transport_preimage {M : SL(2, ℤ)} (hpos : 0 < M 1 1) {x : ℚ}
    (hMx : ModularGroup.psl2zToPSL2 ℚ (M : PSL(2, ℤ)) • ((0 : ℚ) : OnePoint ℚ) = (x : OnePoint ℚ))
    {x_n : ℕ → ℚ} (ht : Tendsto (fun n ↦ (x_n n : ℝ)) atTop (𝓝 (x : ℝ))) :
    let y : ℕ → ℚ := fun n ↦
      ((M 1 1 : ℚ) * x_n n - (M 0 1 : ℚ)) / (-(M 1 0 : ℚ) * x_n n + (M 0 0 : ℚ))
    (∀ᶠ n in atTop, 0 < -(M 1 0 : ℚ) * x_n n + (M 0 0 : ℚ)) ∧
      Tendsto (fun n ↦ (y n : ℝ)) atTop (𝓝 0) ∧
      (∀ᶠ n in atTop,
        ModularGroup.psl2zToPSL2 ℚ (M : PSL(2, ℤ)) • ((y n : ℚ) : OnePoint ℚ) =
          (x_n n : OnePoint ℚ)) ∧
      (∀ n, 0 < -(M 1 0 : ℚ) * x_n n + (M 0 0 : ℚ) →
        (x < x_n n → 0 < y n) ∧ (x_n n < x → y n < 0)) := by
  intro y
  have hMx' := hMx
  rw [ModularGroup.psl2zToPSL2_mk,
    Matrix.ProjectiveSpecialLinearGroup.mk_smul_zero_eq_coe_iff] at hMx'
  have hb_eq : (M 0 1 : ℚ) = x * (M 1 1 : ℚ) := by simpa using hMx'.2
  have hdet_q : (M 0 0 : ℚ) * (M 1 1 : ℚ) - (M 0 1 : ℚ) * (M 1 0 : ℚ) = 1 := by
    exact_mod_cast (by have hd := M.det_coe; rwa [Matrix.det_fin_two] at hd :
      M 0 0 * M 1 1 - M 0 1 * M 1 0 = 1)
  have hd_pos_q : (0 : ℚ) < (M 1 1 : ℚ) := by exact_mod_cast hpos
  have hd_pos_r : (0 : ℝ) < (M 1 1 : ℝ) := by exact_mod_cast hpos
  have hden_at_x : -(M 1 0 : ℚ) * x + (M 0 0 : ℚ) = ((M 1 1 : ℚ))⁻¹ :=
    eq_inv_of_mul_eq_one_left (by linear_combination (M 1 0 : ℚ) * hb_eq + hdet_q)
  have hden_tend : Tendsto (fun n ↦ -(M 1 0 : ℝ) * (x_n n : ℝ) + (M 0 0 : ℝ)) atTop
      (𝓝 ((M 1 1 : ℝ))⁻¹) := by
    have hden_r : -(M 1 0 : ℝ) * (x : ℝ) + (M 0 0 : ℝ) = ((M 1 1 : ℝ))⁻¹ := by
      simpa using congrArg (Rat.cast : ℚ → ℝ) hden_at_x
    rw [← hden_r]; exact (ht.const_mul (-(M 1 0 : ℝ))).add_const (M 0 0 : ℝ)
  have hden_pos : ∀ᶠ n in atTop, 0 < -(M 1 0 : ℚ) * x_n n + (M 0 0 : ℚ) :=
    (hden_tend.eventually (Ioi_mem_nhds (inv_pos.mpr hd_pos_r))).mono fun n hn ↦ by
      exact_mod_cast hn
  have hy_tend : Tendsto (fun n ↦ (y n : ℝ)) atTop (𝓝 0) := by
    have h0_r : (M 1 1 : ℝ) * (x : ℝ) - (M 0 1 : ℝ) = 0 := by
      have h : (M 0 1 : ℝ) = (x : ℝ) * (M 1 1 : ℝ) := by exact_mod_cast hb_eq
      linarith
    have hnum := (ht.const_mul (M 1 1 : ℝ)).sub_const (M 0 1 : ℝ)
    rw [h0_r] at hnum
    have hdiv := hnum.div hden_tend (inv_ne_zero hd_pos_r.ne')
    rw [zero_div] at hdiv
    exact hdiv.congr fun n ↦ by push_cast [y]; rfl
  have hsmul_y : ∀ᶠ n in atTop,
      ModularGroup.psl2zToPSL2 ℚ (M : PSL(2, ℤ)) • ((y n : ℚ) : OnePoint ℚ) =
        (x_n n : OnePoint ℚ) := by
    filter_upwards [hden_pos] with n hn
    rw [ModularGroup.psl2zToPSL2_mk, OnePoint.pslMk_smul, OnePoint.smul_some_eq_ite]
    have hcoe_map (i j : Fin 2) : ((Matrix.SpecialLinearGroup.map (Int.castRingHom ℚ) M :
        SL(2, ℚ)) : Matrix (Fin 2) (Fin 2) ℚ) i j = (M i j : ℚ) := by
      rw [Matrix.SpecialLinearGroup.map_apply_coe, Matrix.map_apply, eq_intCast]
    simp only [Matrix.SpecialLinearGroup.coe_GL_coe_matrix, hcoe_map]
    have hd_ne : -(M 1 0 : ℚ) * x_n n + (M 0 0 : ℚ) ≠ 0 := hn.ne'
    have hden_y : (M 1 0 : ℚ) * y n + (M 1 1 : ℚ) = 1 / (-(M 1 0 : ℚ) * x_n n + (M 0 0 : ℚ)) := by
      dsimp only [y]; rw [mul_div_assoc', div_add' _ _ _ hd_ne, div_eq_div_iff hd_ne hd_ne]
      linear_combination (-(M 1 0 : ℚ) * x_n n + (M 0 0 : ℚ)) * hdet_q
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h (hden_y ▸ one_div_ne_zero hd_ne),
      OnePoint.coe_eq_coe, hden_y, div_div_eq_mul_div, div_one]
    dsimp only [y]; rw [mul_div_assoc', div_add' _ _ _ hd_ne, div_mul_cancel₀ _ hd_ne]
    linear_combination x_n n * hdet_q
  refine ⟨hden_pos, hy_tend, hsmul_y, fun n hn ↦ ?_⟩
  have hnum_eq : (M 1 1 : ℚ) * x_n n - (M 0 1 : ℚ) = (M 1 1 : ℚ) * (x_n n - x) := by
    rw [hb_eq]; ring
  dsimp only [y]; rw [hnum_eq]
  exact ⟨fun hx ↦ div_pos (mul_pos hd_pos_q (sub_pos.mpr hx)) hn,
    fun hx ↦ div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hd_pos_q (sub_neg.mpr hx)) hn⟩

private lemma pgl_toPGL_perm_right (γ : PSL(2, ℤ)) {u v : ℚ}
    (huv : ModularGroup.psl2zToPSL2 ℚ γ • (u : OnePoint ℚ) = (v : OnePoint ℚ)) :
    pgl2qLaurentPerm (Matrix.ProjectiveSpecialLinearGroup.toPGL γ)
        ((intLaurentToRat (rightQIntLaurent u) : LaurentSeries ℚ) : OnePoint (LaurentSeries ℚ)) =
      ((intLaurentToRat (rightQIntLaurent v) : LaurentSeries ℚ) :
        OnePoint (LaurentSeries ℚ)) := by
  have hp := psl2qPerm_rightQRat γ (u : OnePoint ℚ)
  rw [huv, psl2qPerm_apply] at hp
  have hc := congrArg coeRatFuncOnePoint hp
  rwa [coeRatFuncOnePoint_pgl2qPerm, coeRatFuncOnePoint_rightQRat,
    coeRatFuncOnePoint_rightQRat] at hc

private lemma pgl_toPGL_perm_left (γ : PSL(2, ℤ)) {u v : ℚ}
    (huv : ModularGroup.psl2zToPSL2 ℚ γ • (u : OnePoint ℚ) = (v : OnePoint ℚ)) :
    pgl2qLaurentPerm (Matrix.ProjectiveSpecialLinearGroup.toPGL γ)
        ((intLaurentToRat (leftQIntLaurent (u : OnePoint ℚ)) : LaurentSeries ℚ) :
          OnePoint (LaurentSeries ℚ)) =
      ((intLaurentToRat (leftQIntLaurent (v : OnePoint ℚ)) : LaurentSeries ℚ) :
        OnePoint (LaurentSeries ℚ)) := by
  have hp := psl2qPerm_leftQRat γ (u : OnePoint ℚ)
  rw [huv, psl2qPerm_apply] at hp
  have hc := congrArg coeRatFuncOnePoint hp
  rwa [coeRatFuncOnePoint_pgl2qPerm, coeRatFuncOnePoint_leftQRat,
    coeRatFuncOnePoint_leftQRat] at hc

/-- **Proposition (lines 1347–1353), part (i)**: if `x_n → x` in `ℝ` with `x < x_n` eventually,
then both `[x_n]^♯` and `[x_n]^♭` converge to `[x]^♯` in `LaurentSeries ℤ`. -/
theorem right_rat_convergence_right (x : ℚ) {x_n : ℕ → ℚ}
    (ht : Tendsto (fun n ↦ (x_n n : ℝ)) atTop (𝓝 (x : ℝ)))
    (hright : ∀ᶠ n in atTop, x < x_n n) :
    Tendsto (fun n ↦ laurentDist (rightQIntLaurent (x_n n)) (rightQIntLaurent x)) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ laurentDist (leftQIntLaurent (x_n n : OnePoint ℚ)) (rightQIntLaurent x))
        atTop (𝓝 0) := by
  obtain ⟨M, hpos, hMx⟩ := exists_sl2z_smul_zero_eq x
  obtain ⟨hden_pos, hy_tend, hsmul_y, hsign⟩ := sl2z_transport_preimage hpos hMx ht
  obtain ⟨hyR, hyL⟩ := right_rat_convergence_zero_right hy_tend
    (by filter_upwards [hden_pos, hright] with n hn hx; exact (hsign n hn).1 hx)
  exact ⟨pgl2qLaurentPerm_tendsto_laurentDist _ hyR
      (hsmul_y.mono fun n hn ↦ pgl_toPGL_perm_right (M : PSL(2, ℤ)) hn)
      (pgl_toPGL_perm_right (M : PSL(2, ℤ)) hMx),
    pgl2qLaurentPerm_tendsto_laurentDist _ hyL
      (hsmul_y.mono fun n hn ↦ pgl_toPGL_perm_left (M : PSL(2, ℤ)) hn)
      (pgl_toPGL_perm_right (M : PSL(2, ℤ)) hMx)⟩

/-- **Proposition (lines 1347–1353), part (ii)**: if `x_n → x` in `ℝ` with `x_n < x` eventually,
then both `[x_n]^♯` and `[x_n]^♭` converge to `[x]^♭` in `LaurentSeries ℤ`. -/
theorem left_rat_convergence_left (x : ℚ) {x_n : ℕ → ℚ}
    (ht : Tendsto (fun n ↦ (x_n n : ℝ)) atTop (𝓝 (x : ℝ)))
    (hleft : ∀ᶠ n in atTop, x_n n < x) :
    Tendsto (fun n ↦ laurentDist (rightQIntLaurent (x_n n)) (leftQIntLaurent (x : OnePoint ℚ)))
        atTop (𝓝 0) ∧
      Tendsto (fun n ↦ laurentDist (leftQIntLaurent (x_n n : OnePoint ℚ))
        (leftQIntLaurent (x : OnePoint ℚ))) atTop (𝓝 0) := by
  obtain ⟨M, hpos, hMx⟩ := exists_sl2z_smul_zero_eq x
  obtain ⟨hden_pos, hy_tend, hsmul_y, hsign⟩ := sl2z_transport_preimage hpos hMx ht
  obtain ⟨hyR, hyL⟩ := left_rat_convergence_zero_left hy_tend
    (by filter_upwards [hden_pos, hleft] with n hn hx; exact (hsign n hn).2 hx)
  exact ⟨pgl2qLaurentPerm_tendsto_laurentDist _ hyR
      (hsmul_y.mono fun n hn ↦ pgl_toPGL_perm_right (M : PSL(2, ℤ)) hn)
      (pgl_toPGL_perm_left (M : PSL(2, ℤ)) hMx),
    pgl2qLaurentPerm_tendsto_laurentDist _ hyL
      (hsmul_y.mono fun n hn ↦ pgl_toPGL_perm_left (M : PSL(2, ℤ)) hn)
      (pgl_toPGL_perm_left (M : PSL(2, ℤ)) hMx)⟩

/-! ### 4. Injectivity of `Q^\sharp` and `Q^\flat` (Proposition `\ref{injective}`, Sec 1.1 & 4.2)
-/

/-- The right quantization map `Q^\sharp : ℝ → ℤ[[q]][q⁻¹]`, sending `r ∈ ℚ` to `[r]^\sharp` and
irrational `x` to `[x]_q`. -/
noncomputable def rightQuantMap (x : ℝ) : LaurentSeries ℤ := qReal x

theorem rightQuantMap_def (x : ℝ) : rightQuantMap x = qReal x := by rfl

theorem rightQuantMap_ratCast (r : ℚ) : rightQuantMap (r : ℝ) = rightQIntLaurent r :=
  qReal_ratCast r

theorem rightQuantMap_of_irrational {x : ℝ} (_hx : Irrational x) :
    rightQuantMap x = qReal x := by rfl

/-- The left quantization map `Q^\flat : ℝ → ℤ[[q]][q⁻¹]`, sending `r ∈ ℚ` to `[r]^\flat` and
irrational `x` to `[x]_q`. -/
noncomputable def leftQuantMap (x : ℝ) : LaurentSeries ℤ :=
  @dite (LaurentSeries ℤ) (∃ r : ℚ, (r : ℝ) = x) (Classical.propDecidable _)
    (fun h ↦ leftQIntLaurent (h.choose : OnePoint ℚ)) (fun _ ↦ qReal x)

theorem leftQuantMap_def (x : ℝ) :
    leftQuantMap x = @dite (LaurentSeries ℤ) (∃ r : ℚ, (r : ℝ) = x) (Classical.propDecidable _)
      (fun h ↦ leftQIntLaurent (h.choose : OnePoint ℚ)) (fun _ ↦ qReal x) := by rfl

theorem leftQuantMap_ratCast (r : ℚ) :
    leftQuantMap (r : ℝ) = leftQIntLaurent (r : OnePoint ℚ) := by
  classical
  rw [leftQuantMap_def]
  split_ifs with h
  · congr 2; exact Rat.cast_injective h.choose_spec
  · exact absurd ⟨r, rfl⟩ h

theorem leftQuantMap_of_irrational {x : ℝ} (hx : Irrational x) :
    leftQuantMap x = qReal x := by
  classical
  rw [leftQuantMap_def]
  exact dite_eq_right_iff.mpr fun ⟨r, hr⟩ ↦ absurd ⟨r, hr⟩ hx

private noncomputable def gaussShift (x : ℝ) : ℝ := (x - (⌊x⌋ : ℝ))⁻¹

private lemma irrational_iterate_gaussShift {x : ℝ} (hx : Irrational x) :
    ∀ n : ℕ, Irrational (gaussShift^[n] x)
  | 0 => hx
  | n + 1 => by
    rw [Function.iterate_succ_apply']
    exact ((irrational_iterate_gaussShift hx n).sub_intCast ⌊gaussShift^[n] x⌋).inv

private lemma pgl_gaussStep_smul_real {x : ℝ} (hx : Irrational x) :
    ModularGroup.pgl2zToPGL2 ℝ (ModularGroup.pglJ * ModularGroup.pglT ^ (-⌊x⌋)) •
      (x : OnePoint ℝ) = (gaussShift x : OnePoint ℝ) := by
  rw [map_mul, mul_smul]
  have hT : ModularGroup.pgl2zToPGL2 ℝ (ModularGroup.pglT ^ (-⌊x⌋)) • (x : OnePoint ℝ) =
      ((x - (⌊x⌋ : ℝ) : ℝ) : OnePoint ℝ) := by
    rw [ModularGroup.pglT_def, ← map_zpow, ← ModularGroup.toPGL_psl2zToPSL2,
      Matrix.ProjectiveSpecialLinearGroup.toPGL_smul, ← QuotientGroup.mk_zpow,
      ModularGroup.psl2zToPSL2_mk, OnePoint.pslMk_smul, OnePoint.smul_some_eq_ite]
    have hk_coe : (Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) (ModularGroup.T ^ (-⌊x⌋)) :
        Matrix (Fin 2) (Fin 2) ℝ) = !![1, (-⌊x⌋ : ℝ); 0, 1] := by
      ext i j
      rw [Matrix.SpecialLinearGroup.map_apply_coe, Matrix.map_apply, ModularGroup.coe_T_zpow]
      fin_cases i <;> fin_cases j <;> simp
    rw [Matrix.SpecialLinearGroup.coe_GL_coe_matrix, hk_coe]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, zero_mul, zero_add,
      one_ne_zero, ↓reduceIte, one_mul, div_one, OnePoint.coe_eq_coe]
    ring
  have hne : Int.fract x ≠ 0 := by rw [Int.fract]; exact (hx.sub_intCast ⌊x⌋).ne_zero
  rw [hT, ModularGroup.pglJ_def, ModularGroup.pglS_def, ModularGroup.pglN_def,
    Matrix.ProjectiveSpecialLinearGroup.toPGL_mk, ← map_mul, ModularGroup.pgl2zToPGL2_mk,
    OnePoint.pglMk_smul, OnePoint.smul_some_eq_ite]
  simp [gaussShift, hne, Matrix.SpecialLinearGroup.coe_GL_coe_matrix, ModularGroup.coe_S,
    Matrix.mul_apply, Fin.sum_univ_two, div_eq_inv_mul]

private lemma fract_iterate_gaussShift (x : ℝ) :
    ∀ k : ℕ, Int.fract (gaussShift^[k] x) = GenContFract.gaussMap^[k] (Int.fract x)
  | 0 => rfl
  | k + 1 => by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      ← fract_iterate_gaussShift x k, GenContFract.gaussMap_eq_fract_inv]
    rfl

private lemma qReal_injective_of_irrational {x x' : ℝ} (hx : Irrational x) (hx' : Irrational x')
    (heq : qReal x = qReal x') : x = x' := by
  have hstep : ∀ n : ℕ, qReal (gaussShift^[n] x) = qReal (gaussShift^[n] x') := by
    intro n; induction n with
    | zero => exact heq
    | succ n ih =>
      have hxn := irrational_iterate_gaussShift hx n
      have hx'n := irrational_iterate_gaussShift hx' n
      have hfl : ⌊gaussShift^[n] x⌋ = ⌊gaussShift^[n] x'⌋ := by
        rw [← coeffFloor_qReal hxn, ← coeffFloor_qReal hx'n, ih]
      let M : PGL(2, ℤ) := ModularGroup.pglJ * ModularGroup.pglT ^ (-⌊gaussShift^[n] x⌋)
      have hsm1 : ModularGroup.pgl2zToPGL2 ℝ M • (gaussShift^[n] x : OnePoint ℝ) =
          (gaussShift^[n + 1] x : OnePoint ℝ) := by
        rw [Function.iterate_succ_apply']; exact pgl_gaussStep_smul_real hxn
      have hsm2 : ModularGroup.pgl2zToPGL2 ℝ M • (gaussShift^[n] x' : OnePoint ℝ) =
          (gaussShift^[n + 1] x' : OnePoint ℝ) := by
        dsimp only [M]; rw [Function.iterate_succ_apply', hfl]; exact pgl_gaussStep_smul_real hx'n
      obtain ⟨y₁, _, hy₁, hp₁⟩ := pgl2qLaurentPerm_qReal M hxn
      obtain ⟨y₂, _, hy₂, hp₂⟩ := pgl2qLaurentPerm_qReal M hx'n
      rw [OnePoint.coe_eq_coe.mp (hy₁.symm.trans hsm1)] at hp₁
      rw [OnePoint.coe_eq_coe.mp (hy₂.symm.trans hsm2)] at hp₂
      exact intLaurentToRat_injective (OnePoint.coe_eq_coe.mp (by rw [← hp₁, ← hp₂, ih]))
  have hfloors (n : ℕ) : ⌊gaussShift^[n] x⌋ = ⌊gaussShift^[n] x'⌋ := by
    rw [← coeffFloor_qReal (irrational_iterate_gaussShift hx n),
      ← coeffFloor_qReal (irrational_iterate_gaussShift hx' n), hstep n]
  have hfl0 : ⌊x⌋ = ⌊x'⌋ := hfloors 0
  have hmem : Int.fract x ∈ Set.Ico (0 : ℝ) 1 := ⟨Int.fract_nonneg x, Int.fract_lt_one x⟩
  have hmem' : Int.fract x' ∈ Set.Ico (0 : ℝ) 1 := ⟨Int.fract_nonneg x', Int.fract_lt_one x'⟩
  have hdigits : GenContFract.cfDigit (Int.fract x) = GenContFract.cfDigit (Int.fract x') := by
    ext n; cases n with
    | zero => simp [GenContFract.cfDigit_zero]
    | succ k =>
      have hd1 : (GenContFract.cfDigit (Int.fract x) (k + 1) : ℤ) = ⌊gaussShift^[k + 1] x⌋ := by
        rw [GenContFract.cfDigit_succ_cast_int hmem k, GenContFract.gaussDigit_eq_floor_inv,
          ← fract_iterate_gaussShift x k, Function.iterate_succ_apply']; rfl
      have hd2 : (GenContFract.cfDigit (Int.fract x') (k + 1) : ℤ) =
          ⌊gaussShift^[k + 1] x'⌋ := by
        rw [GenContFract.cfDigit_succ_cast_int hmem' k, GenContFract.gaussDigit_eq_floor_inv,
          ← fract_iterate_gaussShift x' k, Function.iterate_succ_apply']; rfl
      exact Int.natCast_inj.mp (by rw [hd1, hd2, hfloors (k + 1)])
  have hfx_eq := GenContFract.eq_infEvalInt_of_one_le_cfDigit hmem
    ((GenContFract.irrational_iff_forall_one_le_cfDigit hmem).mp
      (by rw [Int.fract]; exact hx.sub_intCast ⌊x⌋))
  have hfx'_eq := GenContFract.eq_infEvalInt_of_one_le_cfDigit hmem'
    ((GenContFract.irrational_iff_forall_one_le_cfDigit hmem').mp
      (by rw [Int.fract]; exact hx'.sub_intCast ⌊x'⌋))
  rw [← Int.floor_add_fract x, ← Int.floor_add_fract x', hfl0, hfx_eq, hfx'_eq, hdigits]

/-- **Proposition `\ref{injective}` (part 1, Sec 1.1 L294–307 & Sec 4.2 L1355–1380)**: the right
quantization map `Q^\sharp : ℝ → ℤ[[q]][q⁻¹]` is injective. -/
theorem rightQuantMap_injective : Function.Injective rightQuantMap := by
  intro x x' h
  rw [rightQuantMap_def, rightQuantMap_def] at h
  by_cases hx : Irrational x <;> by_cases hx' : Irrational x'
  · exact qReal_injective_of_irrational hx hx' h
  · obtain ⟨r', rfl⟩ := not_not.mp hx'
    rw [qReal_ratCast] at h; exact absurd h (qReal_ne_qRat r' hx).1
  · obtain ⟨r, rfl⟩ := not_not.mp hx
    rw [qReal_ratCast] at h; exact absurd h.symm (qReal_ne_qRat r hx').1
  · obtain ⟨r, rfl⟩ := not_not.mp hx
    obtain ⟨r', rfl⟩ := not_not.mp hx'
    rw [qReal_ratCast, qReal_ratCast] at h
    have hr := congrArg intLaurentToRat h
    rw [intLaurentToRat_rightQIntLaurent, intLaurentToRat_rightQIntLaurent] at hr
    exact congrArg Rat.cast (rightQRatVal_injective (by exact_mod_cast hr))

/-- **Proposition `\ref{injective}` (part 2, Sec 1.1 L294–307 & Sec 4.2 L1355–1380)**: the left
quantization map `Q^\flat : ℝ → ℤ[[q]][q⁻¹]` is injective. -/
theorem leftQuantMap_injective : Function.Injective leftQuantMap := by
  intro x x' h
  by_cases hx : Irrational x <;> by_cases hx' : Irrational x'
  · rw [leftQuantMap_of_irrational hx, leftQuantMap_of_irrational hx'] at h
    exact qReal_injective_of_irrational hx hx' h
  · obtain ⟨r', rfl⟩ := not_not.mp hx'
    rw [leftQuantMap_of_irrational hx, leftQuantMap_ratCast] at h
    exact absurd h (qReal_ne_qRat r' hx).2
  · obtain ⟨r, rfl⟩ := not_not.mp hx
    rw [leftQuantMap_ratCast, leftQuantMap_of_irrational hx'] at h
    exact absurd h.symm (qReal_ne_qRat r hx').2
  · obtain ⟨r, rfl⟩ := not_not.mp hx
    obtain ⟨r', rfl⟩ := not_not.mp hx'
    rw [leftQuantMap_ratCast, leftQuantMap_ratCast] at h
    have hr := congrArg intLaurentToRat h
    rw [intLaurentToRat_leftQIntLaurent, intLaurentToRat_leftQIntLaurent] at hr
    have hlv : leftQRatVal (r : OnePoint ℚ) = leftQRatVal (r' : OnePoint ℚ) := by
      exact_mod_cast hr
    rw [OnePoint.coe_eq_coe.mp (leftQRatVal_injective hlv)]

end Papers.arxiv_2503_02122
