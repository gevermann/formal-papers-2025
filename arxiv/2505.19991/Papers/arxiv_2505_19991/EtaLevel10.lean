module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tewodros Amdeberhan, Mircea Merca, "From
   crank to congruences", arXiv:2505.19991, https://arxiv.org/abs/2505.19991. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.QSeries.JacobiTripleProduct
public import Mathlib.Combinatorics.Enumerative.Pentagonal.PowerSeries
public import Mathlib.RingTheory.PowerSeries.Inverse

import PaperLib.NumberTheory.QSeries.TwoDissection
import Mathlib.NumberTheory.ModularForms.Basic
import Papers.arxiv_2505_19991.EtaEngine
import Papers.arxiv_2505_19991.EtaModularity
import Papers.arxiv_2505_19991.EtaTrunc
import Papers.arxiv_2505_19991.QuintupleFoundations
import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Basic
import TauCeti.NumberTheory.ModularForms.QExpansion.Basic
import TauCeti.RingTheory.PowerSeries.Trunc

/-!
# Level-10 Eta-Quotient and 5-Dissection Identities

This module proves the four formal level-10 `R⟦X⟧` identities over any commutative ring `R`
via the modular-form Sturm bound (`EtaEngine`) and kernel-verified series truncations (`EtaTrunc`)
for Tewodros Amdeberhan and Mircea Merca, *From crank to congruences* (`arXiv:2505.19991v1`),
proved in Lean with standard Lean axioms:

1. `eta_identity_level_ten`: $f_2^4 f_5^2 f_{10} - X f_1^2 f_{10}^5 = f_1 f_2 f_5^5$ (Theorem 3).
2. `dissect_five_four_crank_core`:
   $\mathrm{dissect}_5(4, f_1^3 / f_2^2) f_2^4 = 5 f_1^2 f_5 f_{10}^2$ (Theorem 1 core).
3. `dissect_five_four_partition`: Ramanujan's $\mathrm{dissect}_5(4, f_1^{-1}) f_1^6 = 5 f_5^5$.
4. `dissect_five_four_f1_sq_f2`: $\mathrm{dissect}_5(4, f_1^2 f_2) f_2^2 f_5^2 = f_1^4 f_{10}^3$
   (Section 7 `Corollary 10` (d)--(e) core).

## Main declarations

* `Papers.arxiv_2505_19991.eta_identity_level_ten`,
  `Papers.arxiv_2505_19991.dissect_five_four_crank_core`,
  `Papers.arxiv_2505_19991.dissect_five_four_partition`,
  `Papers.arxiv_2505_19991.dissect_five_four_f1_sq_f2`.

## Source correspondence

`main.tex` (`arXiv:2505.19991v1`):
* Section 1, lines 122--137 and Section 2, lines 318--404: `dissect_five_four_partition`,
  `dissect_five_four_crank_core`.
* Section 1, lines 180--186 and Section 3, lines 406--416: `eta_identity_level_ten`.
* Section 7, lines 654--656: `dissect_five_four_f1_sq_f2`.
-/

public section

namespace Papers.arxiv_2505_19991

open Matrix Matrix.SpecialLinearGroup ModularForm CongruenceSubgroup
open UpperHalfPlane hiding I
open scoped BigOperators MatrixGroups ModularForm PowerSeries

private lemma newman10 {r : Fin 4 → ℤ} {k : ℤ} (hk : ∑ i : Fin 4, r i = 2 * k)
    (hmul : (24 : ℤ) ∣ ∑ i : Fin 4, (d10Vec i : ℤ) * r i)
    (hdiv : (24 : ℤ) ∣ ∑ i : Fin 4, ((10 / d10Vec i : ℕ) : ℤ) * r i) :
    ModularForm.IsNewmanEtaQuotient (etaExp d10Vec r) 10 k :=
  isNewmanEtaQuotient_of_etaExp (by decide) d10Vec d10Vec_injective d10Vec_dvd r k hk hmul hdiv

private lemma lig10 {r : Fin 4 → ℤ}
    (hlig : ∀ c : Fin 11, c.val ∣ 10 →
      (0 : ℤ) ≤ ∑ i : Fin 4, ((10 / d10Vec i * Nat.gcd (d10Vec i) c.val ^ 2 : ℕ) : ℤ) * r i) :
    ∀ c ∈ (10 : ℕ).divisors, 0 ≤ ModularForm.ligozatCuspOrder (etaExp d10Vec r) 10 c :=
  ligozatCuspOrder_nonneg_of_etaExp (by decide) d10Vec d10Vec_injective d10Vec_dvd r hlig

private lemma sumMul10 {r : Fin 4 → ℤ} {s : ℕ}
    (hs : ∑ i : Fin 4, (d10Vec i : ℤ) * r i = 24 * (s : ℤ)) :
    ∑ d ∈ (10 : ℕ).divisors, (d : ℤ) * etaExp d10Vec r d = 24 * (s : ℤ) :=
  (sum_mul_etaExp (by decide) d10Vec d10Vec_injective d10Vec_dvd r).trans hs

private lemma disc10 {r : Fin 4 → ℤ} {k D : ℤ}
    (hD : (-1 : ℤ) ^ k.natAbs *
      ∏ i : Fin 4, (if r i % 2 = 1 then (d10Vec i : ℤ) else 1) = D) :
    ModularForm.etaQuotientDisc (etaExp d10Vec r) 10 k = D :=
  (etaQuotientDisc_etaExp (by decide) d10Vec d10Vec_injective d10Vec_dvd r k).trans hD

private lemma etaQuotientSeries_d10_nonneg (a b c e : ℕ) :
    ModularForm.etaQuotientSeries
        (etaExp d10Vec ![(a : ℤ), (b : ℤ), (c : ℤ), (e : ℤ)]) 10 0 =
      PowerSeries.pentagonalSeries ℤ ^ a *
        PowerSeries.expand 2 (by decide) (PowerSeries.pentagonalSeries ℤ) ^ b *
        PowerSeries.expand 5 (by decide) (PowerSeries.pentagonalSeries ℤ) ^ c *
        PowerSeries.expand 10 (by decide) (PowerSeries.pentagonalSeries ℤ) ^ e := by
  have he : ∀ (i : Fin 4) (hi : 0 < d10Vec i) (m : ℕ) (hm : m = d10Vec i),
      PowerSeries.expand (d10Vec i) hi.ne' (PowerSeries.pentagonalSeries ℤ) =
        PowerSeries.expand m (hm ▸ hi).ne' (PowerSeries.pentagonalSeries ℤ) := by
    intro i hi m hm; subst hm; rfl
  rw [etaQuotientSeries_eval (by decide) d10Vec d10Vec_injective d10Vec_dvd _ 0,
    pow_zero, one_mul, Fin.prod_univ_four,
    he 0 (by decide) 1 rfl, he 1 (by decide) 2 rfl,
    he 2 (by decide) 5 rfl, he 3 (by decide) 10 rfl]
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, Nat.cast_nonneg, ↓reduceIte,
    Int.toNat_natCast, PowerSeries.expand_one, AlgHom.id_apply]

private lemma dissect_five_zero_X_mul (R : Type*) [CommRing R] (F : R⟦X⟧) :
    PowerSeries.dissect 5 0 (PowerSeries.X * F) = PowerSeries.X * PowerSeries.dissect 5 4 F := by
  ext n
  cases n with
  | zero =>
    rw [PowerSeries.coeff_dissect, mul_zero, zero_add, PowerSeries.coeff_zero_X_mul,
      PowerSeries.coeff_zero_X_mul]
  | succ m =>
    rw [PowerSeries.coeff_dissect, add_zero, show 5 * (m + 1) = (5 * m + 4) + 1 by omega,
      PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_dissect]

private def qT3_1_7 : List ℤ := [0, 1, -3, -3, 14, 0, -16]
private def qT3_2_7 : List ℤ := [0, 0, 1, -5, 6, 5, -8]
private def qT3_3_7 : List ℤ := [0, 1, -4, 2, 8, -5, -8]

private def qCrank35 : List ℤ := [
  0, 1, -3, 2, -1, 5, -6, 6, -7, 7, -15, 12, -2, 12, -18, 10, -9, 16, -21, 20, -5, 12, -36, 22,
  -14, 25, -36, 20, -6, 30, -30, 32, -23, 24, -48]

private def qPart35 : List ℤ := [
  0, 1, 1, 2, 3, 5, 2, 6, 5, 7, 5, 12, 6, 12, 6, 10, 11, 16, 7, 20, 15, 12, 12, 22, 10, 25, 12,
  20, 18, 30, 10, 32, 21, 24, 16]

private def qF1SqF2_35 : List ℤ := [
  0, 1, -2, -2, 4, 1, 4, -6, -8, 7, -2, 12, -8, -12, 12, -2, 16, -16, -14, 20, 4, 12, -24, -22,
  16, 1, 24, -20, -24, 30, 4, 32, -32, -24, 32]

/-- Cleared-denominator formal level-$10$ eta-quotient identity (`Theorem 3` of
`arXiv:2505.19991` / `main.tex` line 184):
$f_2^4 f_5^2 f_{10} - X f_1^2 f_{10}^5 = f_1 f_2 f_5^5$ in `R⟦X⟧`. -/
theorem eta_identity_level_ten (R : Type*) [CommRing R] :
    PowerSeries.expand 2 (by decide) (PowerSeries.pentagonalSeries R) ^ 4 *
        PowerSeries.expand 5 (by decide) (PowerSeries.pentagonalSeries R) ^ 2 *
        PowerSeries.expand 10 (by decide) (PowerSeries.pentagonalSeries R) -
      PowerSeries.X * PowerSeries.pentagonalSeries R ^ 2 *
        PowerSeries.expand 10 (by decide) (PowerSeries.pentagonalSeries R) ^ 5 =
      PowerSeries.pentagonalSeries R *
        PowerSeries.expand 2 (by decide) (PowerSeries.pentagonalSeries R) *
        PowerSeries.expand 5 (by decide) (PowerSeries.pentagonalSeries R) ^ 5 := by
  have hz : PowerSeries.expand 2 (by decide) (PowerSeries.pentagonalSeries ℤ) ^ 4 *
        PowerSeries.expand 5 (by decide) (PowerSeries.pentagonalSeries ℤ) ^ 2 *
        PowerSeries.expand 10 (by decide) (PowerSeries.pentagonalSeries ℤ) -
      PowerSeries.X * PowerSeries.pentagonalSeries ℤ ^ 2 *
        PowerSeries.expand 10 (by decide) (PowerSeries.pentagonalSeries ℤ) ^ 5 =
      PowerSeries.pentagonalSeries ℤ *
        PowerSeries.expand 2 (by decide) (PowerSeries.pentagonalSeries ℤ) *
        PowerSeries.expand 5 (by decide) (PowerSeries.pentagonalSeries ℤ) ^ 5 := by
    let u₁ : Fin 4 → ℤ := ![3, 3, 1, 1]
    let u₂ : Fin 4 → ℤ := ![5, -1, -1, 5]
    let u₃ : Fin 4 → ℤ := ![4, 0, 4, 0]
    let f₁ := etaQuotFormGamma0_10 u₁ 4 (newman10 (by decide) (by decide) (by decide))
      ⟨10, disc10 (by decide)⟩ (lig10 (by decide))
    let f₂ := etaQuotFormGamma0_10 u₂ 4 (newman10 (by decide) (by decide) (by decide))
      ⟨10, disc10 (by decide)⟩ (lig10 (by decide))
    let f₃ := etaQuotFormGamma0_10 u₃ 4 (newman10 (by decide) (by decide) (by decide))
      ⟨1, disc10 (by decide)⟩ (lig10 (by decide))
    have h1mem : (1 : ℝ) ∈ ((Gamma0 10).map (mapGL ℝ)).strictPeriods := by
      rw [Subgroup.strictPeriods_eq_zmultiples_one_of_T_mem (T_mem_Gamma0 10)]
      exact AddSubgroup.mem_zmultiples 1
    have hw1 : ((Gamma0 10).map (mapGL ℝ)).strictWidthInfty = 1 :=
      Subgroup.strictWidthInfty_eq_one_of_T_mem (T_mem_Gamma0 10)
    have hq1 : qExpansion 1 f₁ = PowerSeries.map (Int.castRingHom ℂ)
        (ModularForm.etaQuotientSeries (etaExp d10Vec u₁) 10 1) :=
      etaQuot_qExpansion_intCast (etaExp d10Vec u₁) 10 1 (sumMul10 (by decide)) 4 f₁ rfl
    have hq2 : qExpansion 1 f₂ = PowerSeries.map (Int.castRingHom ℂ)
        (ModularForm.etaQuotientSeries (etaExp d10Vec u₂) 10 2) :=
      etaQuot_qExpansion_intCast (etaExp d10Vec u₂) 10 2 (sumMul10 (by decide)) 4 f₂ rfl
    have hq3 : qExpansion 1 f₃ = PowerSeries.map (Int.castRingHom ℂ)
        (ModularForm.etaQuotientSeries (etaExp d10Vec u₃) 10 1) :=
      etaQuot_qExpansion_intCast (etaExp d10Vec u₃) 10 1 (sumMul10 (by decide)) 4 f₃ rfl
    have hqL : qExpansion 1 ⇑(f₁ - f₂) = PowerSeries.map (Int.castRingHom ℂ)
        (ModularForm.etaQuotientSeries (etaExp d10Vec u₁) 10 1 -
          ModularForm.etaQuotientSeries (etaExp d10Vec u₂) 10 2) := by
      rw [FunLike.coe_sub, ModularForm.qExpansion_sub one_pos h1mem f₁ f₂, hq1, hq2, map_sub]
    have ht1 := trunc_etaQuotientSeries_of_clear (by decide : 7 ≤ 300) (by decide)
      d10Vec d10Vec_injective d10Vec_dvd u₁ 1 qT3_1_7 (by decide)
    have ht2 := trunc_etaQuotientSeries_of_clear (by decide : 7 ≤ 300) (by decide)
      d10Vec d10Vec_injective d10Vec_dvd u₂ 2 qT3_2_7 (by decide)
    have ht3 := trunc_etaQuotientSeries_of_clear (by decide : 7 ≤ 300) (by decide)
      d10Vec d10Vec_injective d10Vec_dvd u₃ 1 qT3_3_7 (by decide)
    have htrunc : PowerSeries.trunc 7
          (ModularForm.etaQuotientSeries (etaExp d10Vec u₁) 10 1 -
            ModularForm.etaQuotientSeries (etaExp d10Vec u₂) 10 2) =
        PowerSeries.trunc 7 (ModularForm.etaQuotientSeries (etaExp d10Vec u₃) 10 1) := by
      rw [trunc_sub_eq_lSub ht1 ht2, ht3, show lSub 7 qT3_1_7 qT3_2_7 = qT3_3_7 by decide]
    have hB : ((4 : ℤ) * (Gamma0 10).index).toNat / 12 < 7 := by
      rw [index_Gamma0_10]; decide
    have hmain := eq_of_qExpansion_intCast_trunc_SL2Z hw1 (f₁ - f₂) f₃ hqL hq3 h1mem 7 hB htrunc
    rw [etaQuotientSeries_eq_X_pow_mul _ 10 1, etaQuotientSeries_eq_X_pow_mul _ 10 2,
      etaQuotientSeries_eq_X_pow_mul _ 10 1] at hmain
    have hX : PowerSeries.X *
          (ModularForm.etaQuotientSeries (etaExp d10Vec u₁) 10 0 -
            PowerSeries.X * ModularForm.etaQuotientSeries (etaExp d10Vec u₂) 10 0) =
        PowerSeries.X * ModularForm.etaQuotientSeries (etaExp d10Vec u₃) 10 0 := by
      simpa only [pow_one, pow_two, mul_sub, mul_assoc] using hmain
    have hcan := X_mul_left_cancel hX
    have hmul := congrArg
      (· * ModularForm.etaQuotientSeries (etaExp d10Vec ![-3, 1, 1, 0]) 10 0) hcan
    change (_ - _) * _ = _ * _ at hmul
    rw [sub_mul, ← etaQuotientSeries_add, ← etaExp_add,
      mul_assoc PowerSeries.X, ← etaQuotientSeries_add, ← etaExp_add,
      ← etaQuotientSeries_add, ← etaExp_add, zero_add] at hmul
    have hv1 : u₁ + ![-3, 1, 1, 0] =
        ![((0 : ℕ) : ℤ), ((4 : ℕ) : ℤ), ((2 : ℕ) : ℤ), ((1 : ℕ) : ℤ)] := by decide
    have hv2 : u₂ + ![-3, 1, 1, 0] =
        ![((2 : ℕ) : ℤ), ((0 : ℕ) : ℤ), ((0 : ℕ) : ℤ), ((5 : ℕ) : ℤ)] := by decide
    have hv3 : u₃ + ![-3, 1, 1, 0] =
        ![((1 : ℕ) : ℤ), ((1 : ℕ) : ℤ), ((5 : ℕ) : ℤ), ((0 : ℕ) : ℤ)] := by decide
    rw [hv1, hv2, hv3, etaQuotientSeries_d10_nonneg, etaQuotientSeries_d10_nonneg,
      etaQuotientSeries_d10_nonneg] at hmul
    simp only [pow_zero, one_mul, mul_one, pow_one] at hmul
    rw [← hmul]; ring
  have hm := congrArg (PowerSeries.map (Int.castRingHom R)) hz
  simpa only [map_sub, map_mul, map_pow, PowerSeries.map_X, PowerSeries.map_expand,
    PowerSeries.map_pentagonalSeries] using hm

/-- Core $5$-dissection identity for the crank parity series (`Theorem 1` of `arXiv:2505.19991` /
`main.tex` line 135): in `R⟦X⟧`,
$\mathrm{dissect}_5(4, f_1^3 / f_2^2) \cdot f_2^4 = 5 f_1^2 f_5 f_{10}^2$. -/
theorem dissect_five_four_crank_core (R : Type*) [CommRing R] :
    PowerSeries.dissect 5 4
        (PowerSeries.pentagonalSeries R ^ 3 *
          PowerSeries.invOfUnit
            (PowerSeries.expand 2 (by decide) (PowerSeries.pentagonalSeries R) ^ 2) 1) *
        PowerSeries.expand 2 (by decide) (PowerSeries.pentagonalSeries R) ^ 4 =
      5 * (PowerSeries.pentagonalSeries R ^ 2 *
        PowerSeries.expand 5 (by decide) (PowerSeries.pentagonalSeries R) *
        PowerSeries.expand 10 (by decide) (PowerSeries.pentagonalSeries R) ^ 2) := by
  have hz : PowerSeries.dissect 5 4
        (PowerSeries.pentagonalSeries ℤ ^ 3 *
          PowerSeries.invOfUnit
            (PowerSeries.expand 2 (by decide) (PowerSeries.pentagonalSeries ℤ) ^ 2) 1) *
        PowerSeries.expand 2 (by decide) (PowerSeries.pentagonalSeries ℤ) ^ 4 =
      5 * (PowerSeries.pentagonalSeries ℤ ^ 2 *
        PowerSeries.expand 5 (by decide) (PowerSeries.pentagonalSeries ℤ) *
        PowerSeries.expand 10 (by decide) (PowerSeries.pentagonalSeries ℤ) ^ 2) := by
    let r : Fin 4 → ℤ := ![3, -2, 1, 2]
    have hN : ModularForm.IsNewmanEtaQuotient (etaExp d10Vec r) 10 2 :=
      newman10 (by decide) (by decide) (by decide)
    have hdisc : ModularForm.etaQuotientDisc (etaExp d10Vec r) 10 2 = 5 * ((1 : ℕ) : ℤ) ^ 2 :=
      disc10 (by decide)
    have hlig : ∀ c ∈ (10 : ℕ).divisors,
        0 ≤ ModularForm.ligozatCuspOrder (etaExp d10Vec r) 10 c := lig10 (by decide)
    let uForm := etaQuotU5FormGammaChi5 r 2 hN 1 one_ne_zero (by decide) hdisc hlig
    let rForm := etaQuotFormGammaChi5 r 2 hN 1 one_ne_zero (by decide) hdisc hlig
    let sForm : ModularForm (GammaChi5.map (mapGL ℝ)) 2 := (5 : ℤ) • rForm
    have hqL : qExpansion 1 uForm = PowerSeries.map (Int.castRingHom ℂ)
        (PowerSeries.dissect 5 0 (ModularForm.etaQuotientSeries (etaExp d10Vec r) 10 1)) :=
      etaQuotU5_qExpansion_intCast r 2 hN 1 one_ne_zero (by decide) hdisc hlig 1
        (sumMul10 (by decide))
    have hqR : qExpansion 1 sForm = PowerSeries.map (Int.castRingHom ℂ)
        (((5 : ℤ) : ℤ⟦X⟧) * ModularForm.etaQuotientSeries (etaExp d10Vec r) 10 1) := by
      dsimp only [sForm]
      rw [ModularForm.qExpansion_zsmul one_pos one_mem_strictPeriods_GammaChi5 5 rForm,
        etaQuot_qExpansion_intCast (etaExp d10Vec r) 10 1 (sumMul10 (by decide)) 2 rForm rfl,
        ← map_zsmul (PowerSeries.map (Int.castRingHom ℂ)) (5 : ℤ), zsmul_eq_mul]
    have ht35 := trunc_etaQuotientSeries_of_clear (by decide : 35 ≤ 300) (by decide)
      d10Vec d10Vec_injective d10Vec_dvd r 1 qCrank35 (by decide)
    have htL := trunc_dissect_eq_lDissect (B := 7) (m := 5) (r := 0) (by decide) ht35
    have htR := trunc_smul_eq_lSmul (B := 7) 5 (trunc_le (by decide : 7 ≤ 35) ht35)
    have htrunc : PowerSeries.trunc 7
          (PowerSeries.dissect 5 0 (ModularForm.etaQuotientSeries (etaExp d10Vec r) 10 1)) =
        PowerSeries.trunc 7
          (((5 : ℤ) : ℤ⟦X⟧) * ModularForm.etaQuotientSeries (etaExp d10Vec r) 10 1) := by
      rw [htL, htR, show lDissect 7 5 0 qCrank35 = lSmul 7 5 qCrank35 by decide]
    have hB : ((2 : ℤ) * GammaChi5.index).toNat / 12 < 7 := by
      rw [index_GammaChi5]; decide
    have hmain := eq_of_qExpansion_intCast_trunc_SL2Z strictWidthInfty_GammaChi5 uForm sForm
      hqL hqR one_mem_strictPeriods_GammaChi5 7 hB htrunc
    rw [etaQuotientSeries_eq_X_pow_mul _ 10 1, pow_one, dissect_five_zero_X_mul,
      show ((5 : ℤ) : ℤ⟦X⟧) = 5 from Int.cast_ofNat 5, mul_left_comm (5 : ℤ⟦X⟧)] at hmain
    have hdis := X_mul_left_cancel hmain
    let f₁ := PowerSeries.pentagonalSeries ℤ
    let f₂ := PowerSeries.expand 2 (by decide) (PowerSeries.pentagonalSeries ℤ)
    let f₅ := PowerSeries.expand 5 (by decide) (PowerSeries.pentagonalSeries ℤ)
    let f₁₀ := PowerSeries.expand 10 (by decide) (PowerSeries.pentagonalSeries ℤ)
    have hf₂_unit : IsUnit (f₂ ^ 2) :=
      (PowerSeries.isUnit_expand_pentagonalSeries ℤ (by decide)).pow 2
    have hsplit : ModularForm.etaQuotientSeries (etaExp d10Vec r) 10 0 =
        (f₁ ^ 3 * PowerSeries.invOfUnit (f₂ ^ 2) 1) *
          PowerSeries.expand 5 (by decide) (f₁ * f₂ ^ 2) := by
      refine hf₂_unit.mul_right_cancel ?_
      have hLHS : ModularForm.etaQuotientSeries (etaExp d10Vec r) 10 0 * f₂ ^ 2 =
          f₁ ^ 3 * f₅ * f₁₀ ^ 2 := by
        have hf2 : f₂ ^ 2 =
            ModularForm.etaQuotientSeries
              (etaExp d10Vec ![((0 : ℕ) : ℤ), ((2 : ℕ) : ℤ), ((0 : ℕ) : ℤ), ((0 : ℕ) : ℤ)])
              10 0 := by
          rw [etaQuotientSeries_d10_nonneg]; simp [f₂]
        rw [hf2, ← etaQuotientSeries_add, ← etaExp_add, zero_add,
          show r + ![((0 : ℕ) : ℤ), ((2 : ℕ) : ℤ), ((0 : ℕ) : ℤ), ((0 : ℕ) : ℤ)] =
            ![((3 : ℕ) : ℤ), ((0 : ℕ) : ℤ), ((1 : ℕ) : ℤ), ((2 : ℕ) : ℤ)] by decide,
          etaQuotientSeries_d10_nonneg]
        ring
      have hf2cc : PowerSeries.constantCoeff (f₂ ^ 2) = 1 := by
        rw [map_pow, PowerSeries.constantCoeff_expand, PowerSeries.constantCoeff_pentagonalSeries,
          one_pow]
      have hRHS : (f₁ ^ 3 * PowerSeries.invOfUnit (f₂ ^ 2) 1) *
            PowerSeries.expand 5 (by decide) (f₁ * f₂ ^ 2) * f₂ ^ 2 =
          f₁ ^ 3 * f₅ * f₁₀ ^ 2 := by
        rw [mul_right_comm _ (PowerSeries.expand 5 (by decide) (f₁ * f₂ ^ 2)) (f₂ ^ 2),
          mul_assoc (f₁ ^ 3), PowerSeries.invOfUnit_mul _ 1 hf2cc, mul_one,
          map_mul, map_pow, ← PowerSeries.expand_mul]
        change f₁ ^ 3 * (f₅ * f₁₀ ^ 2) = _; ring
      exact hLHS.trans hRHS.symm
    have hdis2 : PowerSeries.dissect 5 4 (f₁ ^ 3 * PowerSeries.invOfUnit (f₂ ^ 2) 1) *
          (f₁ * f₂ ^ 2) =
        5 * ModularForm.etaQuotientSeries (etaExp d10Vec r) 10 0 := by
      have hdm := congrArg (PowerSeries.dissect 5 4) hsplit
      rw [PowerSeries.dissect_mul_expand (by decide) (by decide)] at hdm
      exact hdm.symm.trans hdis
    have hmul2 := congrArg
      (· * ModularForm.etaQuotientSeries
        (etaExp d10Vec ![((0 : ℕ) : ℤ), ((2 : ℕ) : ℤ), ((0 : ℕ) : ℤ), ((0 : ℕ) : ℤ)]) 10 0)
      hdis2
    have hrf2 : ModularForm.etaQuotientSeries
          (etaExp d10Vec ![((0 : ℕ) : ℤ), ((2 : ℕ) : ℤ), ((0 : ℕ) : ℤ), ((0 : ℕ) : ℤ)]) 10 0 =
        f₂ ^ 2 := by
      rw [etaQuotientSeries_d10_nonneg]; simp [f₂]
    have hRHS2 : 5 * ModularForm.etaQuotientSeries (etaExp d10Vec r) 10 0 *
          ModularForm.etaQuotientSeries
            (etaExp d10Vec ![((0 : ℕ) : ℤ), ((2 : ℕ) : ℤ), ((0 : ℕ) : ℤ), ((0 : ℕ) : ℤ)])
            10 0 =
        (5 * (f₁ ^ 2 * f₅ * f₁₀ ^ 2)) * f₁ := by
      rw [mul_assoc (5 : ℤ⟦X⟧), ← etaQuotientSeries_add, ← etaExp_add, zero_add,
        show r + ![((0 : ℕ) : ℤ), ((2 : ℕ) : ℤ), ((0 : ℕ) : ℤ), ((0 : ℕ) : ℤ)] =
          ![((3 : ℕ) : ℤ), ((0 : ℕ) : ℤ), ((1 : ℕ) : ℤ), ((2 : ℕ) : ℤ)] by decide,
        etaQuotientSeries_d10_nonneg]
      ring
    rw [hRHS2] at hmul2
    conv_lhs at hmul2 => rw [hrf2]
    have hLHS2 : PowerSeries.dissect 5 4 (f₁ ^ 3 * PowerSeries.invOfUnit (f₂ ^ 2) 1) *
          (f₁ * f₂ ^ 2) * f₂ ^ 2 =
        (PowerSeries.dissect 5 4 (f₁ ^ 3 * PowerSeries.invOfUnit (f₂ ^ 2) 1) * f₂ ^ 4) * f₁ := by
      ring
    rw [hLHS2] at hmul2
    exact (PowerSeries.isUnit_pentagonalSeries ℤ).mul_right_cancel hmul2
  have hm := congrArg (PowerSeries.map (Int.castRingHom R)) hz
  have hcc2 : PowerSeries.constantCoeff
      (PowerSeries.expand 2 (by decide) (PowerSeries.pentagonalSeries ℤ) ^ 2) = 1 := by
    rw [map_pow, PowerSeries.constantCoeff_expand, PowerSeries.constantCoeff_pentagonalSeries,
      one_pow]
  simpa only [map_mul, map_pow, map_ofNat, ← PowerSeries.dissect_map, map_invOfUnit_one _ hcc2,
    PowerSeries.map_expand, PowerSeries.map_pentagonalSeries] using hm

/-- Ramanujan's $p(5n+4)$ generating-function identity (`main.tex` line 125) in `R⟦X⟧`:
$\mathrm{dissect}_5(4, f_1^{-1}) \cdot f_1^6 = 5 f_5^5$. -/
theorem dissect_five_four_partition (R : Type*) [CommRing R] :
    PowerSeries.dissect 5 4 (PowerSeries.invOfUnit (PowerSeries.pentagonalSeries R) 1) *
        PowerSeries.pentagonalSeries R ^ 6 =
      5 * PowerSeries.expand 5 (by decide) (PowerSeries.pentagonalSeries R) ^ 5 := by
  have hz : PowerSeries.dissect 5 4 (PowerSeries.invOfUnit (PowerSeries.pentagonalSeries ℤ) 1) *
        PowerSeries.pentagonalSeries ℤ ^ 6 =
      5 * PowerSeries.expand 5 (by decide) (PowerSeries.pentagonalSeries ℤ) ^ 5 := by
    let r : Fin 4 → ℤ := ![-1, 0, 5, 0]
    have hN : ModularForm.IsNewmanEtaQuotient (etaExp d10Vec r) 10 2 :=
      newman10 (by decide) (by decide) (by decide)
    have hdisc : ModularForm.etaQuotientDisc (etaExp d10Vec r) 10 2 = 5 * ((1 : ℕ) : ℤ) ^ 2 :=
      disc10 (by decide)
    have hlig : ∀ c ∈ (10 : ℕ).divisors,
        0 ≤ ModularForm.ligozatCuspOrder (etaExp d10Vec r) 10 c := lig10 (by decide)
    let uForm := etaQuotU5FormGammaChi5 r 2 hN 1 one_ne_zero (by decide) hdisc hlig
    let rForm := etaQuotFormGammaChi5 r 2 hN 1 one_ne_zero (by decide) hdisc hlig
    let sForm : ModularForm (GammaChi5.map (mapGL ℝ)) 2 := (5 : ℤ) • rForm
    have hqL : qExpansion 1 uForm = PowerSeries.map (Int.castRingHom ℂ)
        (PowerSeries.dissect 5 0 (ModularForm.etaQuotientSeries (etaExp d10Vec r) 10 1)) :=
      etaQuotU5_qExpansion_intCast r 2 hN 1 one_ne_zero (by decide) hdisc hlig 1
        (sumMul10 (by decide))
    have hqR : qExpansion 1 sForm = PowerSeries.map (Int.castRingHom ℂ)
        (((5 : ℤ) : ℤ⟦X⟧) * ModularForm.etaQuotientSeries (etaExp d10Vec r) 10 1) := by
      dsimp only [sForm]
      rw [ModularForm.qExpansion_zsmul one_pos one_mem_strictPeriods_GammaChi5 5 rForm,
        etaQuot_qExpansion_intCast (etaExp d10Vec r) 10 1 (sumMul10 (by decide)) 2 rForm rfl,
        ← map_zsmul (PowerSeries.map (Int.castRingHom ℂ)) (5 : ℤ), zsmul_eq_mul]
    have ht35 := trunc_etaQuotientSeries_of_clear (by decide : 35 ≤ 300) (by decide)
      d10Vec d10Vec_injective d10Vec_dvd r 1 qPart35 (by decide)
    have htL := trunc_dissect_eq_lDissect (B := 7) (m := 5) (r := 0) (by decide) ht35
    have htR := trunc_smul_eq_lSmul (B := 7) 5 (trunc_le (by decide : 7 ≤ 35) ht35)
    have htrunc : PowerSeries.trunc 7
          (PowerSeries.dissect 5 0 (ModularForm.etaQuotientSeries (etaExp d10Vec r) 10 1)) =
        PowerSeries.trunc 7
          (((5 : ℤ) : ℤ⟦X⟧) * ModularForm.etaQuotientSeries (etaExp d10Vec r) 10 1) := by
      rw [htL, htR, show lDissect 7 5 0 qPart35 = lSmul 7 5 qPart35 by decide]
    have hB : ((2 : ℤ) * GammaChi5.index).toNat / 12 < 7 := by
      rw [index_GammaChi5]; decide
    have hmain := eq_of_qExpansion_intCast_trunc_SL2Z strictWidthInfty_GammaChi5 uForm sForm
      hqL hqR one_mem_strictPeriods_GammaChi5 7 hB htrunc
    rw [etaQuotientSeries_eq_X_pow_mul _ 10 1, pow_one, dissect_five_zero_X_mul,
      show ((5 : ℤ) : ℤ⟦X⟧) = 5 from Int.cast_ofNat 5, mul_left_comm (5 : ℤ⟦X⟧)] at hmain
    have hdis := X_mul_left_cancel hmain
    let f₁ := PowerSeries.pentagonalSeries ℤ
    let f₅ := PowerSeries.expand 5 (by decide) (PowerSeries.pentagonalSeries ℤ)
    have hf₁_unit : IsUnit f₁ := PowerSeries.isUnit_pentagonalSeries ℤ
    have hsplit : ModularForm.etaQuotientSeries (etaExp d10Vec r) 10 0 =
        PowerSeries.invOfUnit f₁ 1 * PowerSeries.expand 5 (by decide) (f₁ ^ 5) := by
      refine hf₁_unit.mul_right_cancel ?_
      have hLHS : ModularForm.etaQuotientSeries (etaExp d10Vec r) 10 0 * f₁ = f₅ ^ 5 := by
        have hf1 : f₁ =
            ModularForm.etaQuotientSeries
              (etaExp d10Vec ![((1 : ℕ) : ℤ), ((0 : ℕ) : ℤ), ((0 : ℕ) : ℤ), ((0 : ℕ) : ℤ)])
              10 0 := by
          rw [etaQuotientSeries_d10_nonneg]; simp [f₁]
        rw [hf1, ← etaQuotientSeries_add, ← etaExp_add, zero_add,
          show r + ![((1 : ℕ) : ℤ), ((0 : ℕ) : ℤ), ((0 : ℕ) : ℤ), ((0 : ℕ) : ℤ)] =
            ![((0 : ℕ) : ℤ), ((0 : ℕ) : ℤ), ((5 : ℕ) : ℤ), ((0 : ℕ) : ℤ)] by decide,
          etaQuotientSeries_d10_nonneg]
        simp [f₅]
      have hRHS : PowerSeries.invOfUnit f₁ 1 * PowerSeries.expand 5 (by decide) (f₁ ^ 5) * f₁ =
          f₅ ^ 5 := by
        rw [mul_right_comm _ (PowerSeries.expand 5 (by decide) (f₁ ^ 5)) f₁,
          PowerSeries.invOfUnit_mul _ 1 (PowerSeries.constantCoeff_pentagonalSeries ℤ), one_mul,
          map_pow]
      exact hLHS.trans hRHS.symm
    have hdis2 : PowerSeries.dissect 5 4 (PowerSeries.invOfUnit f₁ 1) * f₁ ^ 5 =
        5 * ModularForm.etaQuotientSeries (etaExp d10Vec r) 10 0 := by
      have hdm := congrArg (PowerSeries.dissect 5 4) hsplit
      rw [PowerSeries.dissect_mul_expand (by decide) (by decide)] at hdm
      exact hdm.symm.trans hdis
    have hmul := congrArg (· * f₁) hdis2
    have hf1 : f₁ =
        ModularForm.etaQuotientSeries
          (etaExp d10Vec ![((1 : ℕ) : ℤ), ((0 : ℕ) : ℤ), ((0 : ℕ) : ℤ), ((0 : ℕ) : ℤ)]) 10 0 := by
      rw [etaQuotientSeries_d10_nonneg]; simp [f₁]
    have hRHS2 : 5 * ModularForm.etaQuotientSeries (etaExp d10Vec r) 10 0 * f₁ = 5 * f₅ ^ 5 := by
      rw [hf1, mul_assoc (5 : ℤ⟦X⟧), ← etaQuotientSeries_add, ← etaExp_add, zero_add,
        show r + ![((1 : ℕ) : ℤ), ((0 : ℕ) : ℤ), ((0 : ℕ) : ℤ), ((0 : ℕ) : ℤ)] =
          ![((0 : ℕ) : ℤ), ((0 : ℕ) : ℤ), ((5 : ℕ) : ℤ), ((0 : ℕ) : ℤ)] by decide,
        etaQuotientSeries_d10_nonneg]
      simp [f₅]
    rw [hRHS2, show PowerSeries.dissect 5 4 (PowerSeries.invOfUnit f₁ 1) * f₁ ^ 5 * f₁ =
      PowerSeries.dissect 5 4 (PowerSeries.invOfUnit f₁ 1) * f₁ ^ 6 by ring] at hmul
    exact hmul
  have hm := congrArg (PowerSeries.map (Int.castRingHom R)) hz
  simpa only [map_mul, map_pow, map_ofNat, ← PowerSeries.dissect_map,
    map_invOfUnit_one _ (PowerSeries.constantCoeff_pentagonalSeries ℤ),
    PowerSeries.map_expand, PowerSeries.map_pentagonalSeries] using hm

/-- Level-$10$ $U_5$ eigenform identity for $f_1^2 f_2$ (used in `Corollary 10` (d)--(e) of
`arXiv:2505.19991` / `main.tex` lines 654--655): in `R⟦X⟧`,
$\mathrm{dissect}_5(4, f_1^2 f_2) \cdot f_2^2 f_5^2 = f_1^4 f_{10}^3$. -/
theorem dissect_five_four_f1_sq_f2 (R : Type*) [CommRing R] :
    PowerSeries.dissect 5 4
        (PowerSeries.pentagonalSeries R ^ 2 *
          PowerSeries.expand 2 (by decide) (PowerSeries.pentagonalSeries R)) *
        (PowerSeries.expand 2 (by decide) (PowerSeries.pentagonalSeries R) ^ 2 *
          PowerSeries.expand 5 (by decide) (PowerSeries.pentagonalSeries R) ^ 2) =
      PowerSeries.pentagonalSeries R ^ 4 *
        PowerSeries.expand 10 (by decide) (PowerSeries.pentagonalSeries R) ^ 3 := by
  have hz : PowerSeries.dissect 5 4
        (PowerSeries.pentagonalSeries ℤ ^ 2 *
          PowerSeries.expand 2 (by decide) (PowerSeries.pentagonalSeries ℤ)) *
        (PowerSeries.expand 2 (by decide) (PowerSeries.pentagonalSeries ℤ) ^ 2 *
          PowerSeries.expand 5 (by decide) (PowerSeries.pentagonalSeries ℤ) ^ 2) =
      PowerSeries.pentagonalSeries ℤ ^ 4 *
        PowerSeries.expand 10 (by decide) (PowerSeries.pentagonalSeries ℤ) ^ 3 := by
    let r : Fin 4 → ℤ := ![2, 1, -2, 3]
    have hN : ModularForm.IsNewmanEtaQuotient (etaExp d10Vec r) 10 2 :=
      newman10 (by decide) (by decide) (by decide)
    have hdisc : ModularForm.etaQuotientDisc (etaExp d10Vec r) 10 2 = 5 * ((2 : ℕ) : ℤ) ^ 2 :=
      disc10 (by decide)
    have hlig : ∀ c ∈ (10 : ℕ).divisors,
        0 ≤ ModularForm.ligozatCuspOrder (etaExp d10Vec r) 10 c := lig10 (by decide)
    let uForm := etaQuotU5FormGammaChi5 r 2 hN 2 (by decide) (by decide) hdisc hlig
    let rForm := etaQuotFormGammaChi5 r 2 hN 2 (by decide) (by decide) hdisc hlig
    have hqL : qExpansion 1 uForm = PowerSeries.map (Int.castRingHom ℂ)
        (PowerSeries.dissect 5 0 (ModularForm.etaQuotientSeries (etaExp d10Vec r) 10 1)) :=
      etaQuotU5_qExpansion_intCast r 2 hN 2 (by decide) (by decide) hdisc hlig 1
        (sumMul10 (by decide))
    have hqR : qExpansion 1 rForm = PowerSeries.map (Int.castRingHom ℂ)
        (ModularForm.etaQuotientSeries (etaExp d10Vec r) 10 1) :=
      etaQuot_qExpansion_intCast (etaExp d10Vec r) 10 1 (sumMul10 (by decide)) 2 rForm rfl
    have ht35 := trunc_etaQuotientSeries_of_clear (by decide : 35 ≤ 300) (by decide)
      d10Vec d10Vec_injective d10Vec_dvd r 1 qF1SqF2_35 (by decide)
    have htL := trunc_dissect_eq_lDissect (B := 7) (m := 5) (r := 0) (by decide) ht35
    have htR := trunc_le (by decide : 7 ≤ 35) ht35
    have htrunc : PowerSeries.trunc 7
          (PowerSeries.dissect 5 0 (ModularForm.etaQuotientSeries (etaExp d10Vec r) 10 1)) =
        PowerSeries.trunc 7 (ModularForm.etaQuotientSeries (etaExp d10Vec r) 10 1) := by
      rw [htL, htR]
      exact trunc_seriesOfList_eq_of_eq_on_fin (by decide)
    have hB : ((2 : ℤ) * GammaChi5.index).toNat / 12 < 7 := by
      rw [index_GammaChi5]; decide
    have hmain := eq_of_qExpansion_intCast_trunc_SL2Z strictWidthInfty_GammaChi5 uForm rForm
      hqL hqR one_mem_strictPeriods_GammaChi5 7 hB htrunc
    rw [etaQuotientSeries_eq_X_pow_mul _ 10 1, pow_one, dissect_five_zero_X_mul] at hmain
    have hdis := X_mul_left_cancel hmain
    let f₁ := PowerSeries.pentagonalSeries ℤ
    let f₂ := PowerSeries.expand 2 (by decide) (PowerSeries.pentagonalSeries ℤ)
    let f₅ := PowerSeries.expand 5 (by decide) (PowerSeries.pentagonalSeries ℤ)
    let f₁₀ := PowerSeries.expand 10 (by decide) (PowerSeries.pentagonalSeries ℤ)
    have hf₅_unit : IsUnit (f₅ ^ 2) :=
      (PowerSeries.isUnit_expand_pentagonalSeries ℤ (by decide)).pow 2
    have hsplit : ModularForm.etaQuotientSeries (etaExp d10Vec r) 10 0 =
        (f₁ ^ 2 * f₂) *
          PowerSeries.expand 5 (by decide) (PowerSeries.invOfUnit (f₁ ^ 2) 1 * f₂ ^ 3) := by
      refine hf₅_unit.mul_right_cancel ?_
      have hLHS : ModularForm.etaQuotientSeries (etaExp d10Vec r) 10 0 * f₅ ^ 2 =
          f₁ ^ 2 * f₂ * f₁₀ ^ 3 := by
        have hf5 : f₅ ^ 2 =
            ModularForm.etaQuotientSeries
              (etaExp d10Vec ![((0 : ℕ) : ℤ), ((0 : ℕ) : ℤ), ((2 : ℕ) : ℤ), ((0 : ℕ) : ℤ)])
              10 0 := by
          rw [etaQuotientSeries_d10_nonneg]; simp [f₅]
        rw [hf5, ← etaQuotientSeries_add, ← etaExp_add, zero_add,
          show r + ![((0 : ℕ) : ℤ), ((0 : ℕ) : ℤ), ((2 : ℕ) : ℤ), ((0 : ℕ) : ℤ)] =
            ![((2 : ℕ) : ℤ), ((1 : ℕ) : ℤ), ((0 : ℕ) : ℤ), ((3 : ℕ) : ℤ)] by decide,
          etaQuotientSeries_d10_nonneg]
        ring
      have hf1cc : PowerSeries.constantCoeff (f₁ ^ 2) = 1 := by
        rw [map_pow, PowerSeries.constantCoeff_pentagonalSeries, one_pow]
      have hRHS : (f₁ ^ 2 * f₂) *
            PowerSeries.expand 5 (by decide) (PowerSeries.invOfUnit (f₁ ^ 2) 1 * f₂ ^ 3) * f₅ ^ 2 =
          f₁ ^ 2 * f₂ * f₁₀ ^ 3 := by
        rw [mul_assoc (f₁ ^ 2 * f₂), map_mul, map_pow, ← PowerSeries.expand_mul,
          show (PowerSeries.expand 5 (by decide) (PowerSeries.invOfUnit (f₁ ^ 2) 1)) *
            PowerSeries.expand 10 (by decide) f₁ ^ 3 * f₅ ^ 2 =
            (PowerSeries.expand 5 (by decide) (PowerSeries.invOfUnit (f₁ ^ 2) 1) * f₅ ^ 2) *
              f₁₀ ^ 3 by change _ * f₁₀ ^ 3 * f₅ ^ 2 = _; ring,
          show f₅ ^ 2 = PowerSeries.expand 5 (by decide) (f₁ ^ 2) by simp [f₅, f₁],
          ← map_mul, PowerSeries.invOfUnit_mul _ 1 hf1cc, map_one, one_mul]
      exact hLHS.trans hRHS.symm
    have hdis2 : PowerSeries.dissect 5 4 (f₁ ^ 2 * f₂) *
          (PowerSeries.invOfUnit (f₁ ^ 2) 1 * f₂ ^ 3) =
        ModularForm.etaQuotientSeries (etaExp d10Vec r) 10 0 := by
      have hdm := congrArg (PowerSeries.dissect 5 4) hsplit
      rw [PowerSeries.dissect_mul_expand (by decide) (by decide)] at hdm
      exact hdm.symm.trans hdis
    have hmul := congrArg
      (· * ModularForm.etaQuotientSeries
        (etaExp d10Vec ![((2 : ℕ) : ℤ), ((0 : ℕ) : ℤ), ((2 : ℕ) : ℤ), ((0 : ℕ) : ℤ)]) 10 0)
      hdis2
    have hf₁_mul : ModularForm.etaQuotientSeries
          (etaExp d10Vec ![((2 : ℕ) : ℤ), ((0 : ℕ) : ℤ), ((2 : ℕ) : ℤ), ((0 : ℕ) : ℤ)]) 10 0 =
        f₁ ^ 2 * f₅ ^ 2 := by
      rw [etaQuotientSeries_d10_nonneg]; simp [f₁, f₅]
    have hf1cc : PowerSeries.constantCoeff (f₁ ^ 2) = 1 := by
      rw [map_pow, PowerSeries.constantCoeff_pentagonalSeries, one_pow]
    have hLHS : PowerSeries.dissect 5 4 (f₁ ^ 2 * f₂) *
          (PowerSeries.invOfUnit (f₁ ^ 2) 1 * f₂ ^ 3) * (f₁ ^ 2 * f₅ ^ 2) =
        (PowerSeries.dissect 5 4 (f₁ ^ 2 * f₂) * (f₂ ^ 2 * f₅ ^ 2)) * f₂ := by
      calc _ = PowerSeries.dissect 5 4 (f₁ ^ 2 * f₂) *
            ((PowerSeries.invOfUnit (f₁ ^ 2) 1 * f₁ ^ 2) * (f₂ ^ 2 * f₅ ^ 2)) * f₂ := by ring
        _ = (PowerSeries.dissect 5 4 (f₁ ^ 2 * f₂) * (f₂ ^ 2 * f₅ ^ 2)) * f₂ := by
          rw [PowerSeries.invOfUnit_mul _ 1 hf1cc, one_mul]
    have hRHS : ModularForm.etaQuotientSeries (etaExp d10Vec r) 10 0 * (f₁ ^ 2 * f₅ ^ 2) =
        (f₁ ^ 4 * f₁₀ ^ 3) * f₂ := by
      rw [← hf₁_mul, ← etaQuotientSeries_add, ← etaExp_add, zero_add,
        show r + ![((2 : ℕ) : ℤ), ((0 : ℕ) : ℤ), ((2 : ℕ) : ℤ), ((0 : ℕ) : ℤ)] =
          ![((4 : ℕ) : ℤ), ((1 : ℕ) : ℤ), ((0 : ℕ) : ℤ), ((3 : ℕ) : ℤ)] by decide,
        etaQuotientSeries_d10_nonneg]
      ring
    rw [hf₁_mul, hLHS, hRHS] at hmul
    exact (PowerSeries.isUnit_expand_pentagonalSeries ℤ (by decide)).mul_right_cancel hmul
  have hm := congrArg (PowerSeries.map (Int.castRingHom R)) hz
  simpa only [map_mul, map_pow, ← PowerSeries.dissect_map, PowerSeries.map_expand,
    PowerSeries.map_pentagonalSeries] using hm

end Papers.arxiv_2505_19991
