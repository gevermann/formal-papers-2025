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
# Level-14 Eta-Quotient and 7-Dissection Identities

This module proves the two formal level-14 `R⟦X⟧` identities over any commutative ring `R` via
the modular-form Sturm bound (`EtaEngine`) and sparse truncation certificates (`EtaTrunc`) for
Tewodros Amdeberhan and Mircea Merca, *From crank to congruences* (`arXiv:2505.19991v1`), proved
in Lean with standard Lean axioms:

1. `eta_identity_level_fourteen`:
   $f_2^8 f_7^4 - 7 X f_1^3 f_2 f_7^7 f_{14} + 7 X^3 f_1^4 f_{14}^8 = f_1^7 f_2 f_7^3 f_{14}$
   (Theorem 8).
2. `dissect_seven_two_seqA`: cleared-denominator generating-function identity for $a(7n+2)$
   (Theorem 6 core).

## Main declarations

* `Papers.arxiv_2505_19991.eta_identity_level_fourteen`,
  `Papers.arxiv_2505_19991.dissect_seven_two_seqA`.

## Source correspondence

`main.tex` (`arXiv:2505.19991v1`):
* Section 1, lines 265--282 and Section 5, lines 522--606: `dissect_seven_two_seqA`.
* Section 1, lines 297--304 and Section 6, lines 609--625: `eta_identity_level_fourteen`.
-/

public section

namespace Papers.arxiv_2505_19991

open Matrix Matrix.SpecialLinearGroup ModularForm CongruenceSubgroup
open UpperHalfPlane hiding I
open scoped BigOperators MatrixGroups ModularForm PowerSeries

private lemma newman14 {r : Fin 4 → ℤ} {k : ℤ} (hk : ∑ i : Fin 4, r i = 2 * k)
    (hmul : (24 : ℤ) ∣ ∑ i : Fin 4, (d14Vec i : ℤ) * r i)
    (hdiv : (24 : ℤ) ∣ ∑ i : Fin 4, ((14 / d14Vec i : ℕ) : ℤ) * r i) :
    ModularForm.IsNewmanEtaQuotient (etaExp d14Vec r) 14 k :=
  isNewmanEtaQuotient_of_etaExp (by decide) d14Vec d14Vec_injective d14Vec_dvd r k hk hmul hdiv

private lemma lig14 {r : Fin 4 → ℤ}
    (hlig : ∀ c : Fin 15, c.val ∣ 14 →
      (0 : ℤ) ≤ ∑ i : Fin 4, ((14 / d14Vec i * Nat.gcd (d14Vec i) c.val ^ 2 : ℕ) : ℤ) * r i) :
    ∀ c ∈ (14 : ℕ).divisors, 0 ≤ ModularForm.ligozatCuspOrder (etaExp d14Vec r) 14 c :=
  ligozatCuspOrder_nonneg_of_etaExp (by decide) d14Vec d14Vec_injective d14Vec_dvd r hlig

private lemma sumMul14 {r : Fin 4 → ℤ} {s : ℕ}
    (hs : ∑ i : Fin 4, (d14Vec i : ℤ) * r i = 24 * (s : ℤ)) :
    ∑ d ∈ (14 : ℕ).divisors, (d : ℤ) * etaExp d14Vec r d = 24 * (s : ℤ) :=
  (sum_mul_etaExp (by decide) d14Vec d14Vec_injective d14Vec_dvd r).trans hs

private lemma disc14 {r : Fin 4 → ℤ} {k D : ℤ}
    (hD : (-1 : ℤ) ^ k.natAbs *
      ∏ i : Fin 4, (if r i % 2 = 1 then (d14Vec i : ℤ) else 1) = D) :
    ModularForm.etaQuotientDisc (etaExp d14Vec r) 14 k = D :=
  (etaQuotientDisc_etaExp (by decide) d14Vec d14Vec_injective d14Vec_dvd r k).trans hD

private lemma etaQuotientSeries_d14_nonneg (a b c e : ℕ) :
    ModularForm.etaQuotientSeries
        (etaExp d14Vec ![(a : ℤ), (b : ℤ), (c : ℤ), (e : ℤ)]) 14 0 =
      PowerSeries.pentagonalSeries ℤ ^ a *
        PowerSeries.expand 2 (by decide) (PowerSeries.pentagonalSeries ℤ) ^ b *
        PowerSeries.expand 7 (by decide) (PowerSeries.pentagonalSeries ℤ) ^ c *
        PowerSeries.expand 14 (by decide) (PowerSeries.pentagonalSeries ℤ) ^ e := by
  have he : ∀ (i : Fin 4) (hi : 0 < d14Vec i) (m : ℕ) (hm : m = d14Vec i),
      PowerSeries.expand (d14Vec i) hi.ne' (PowerSeries.pentagonalSeries ℤ) =
        PowerSeries.expand m (hm ▸ hi).ne' (PowerSeries.pentagonalSeries ℤ) := by
    intro i hi m hm; subst hm; rfl
  rw [etaQuotientSeries_eval (by decide) d14Vec d14Vec_injective d14Vec_dvd _ 0,
    pow_zero, one_mul, Fin.prod_univ_four,
    he 0 (by decide) 1 rfl, he 1 (by decide) 2 rfl,
    he 2 (by decide) 7 rfl, he 3 (by decide) 14 rfl]
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, Nat.cast_nonneg, ↓reduceIte,
    Int.toNat_natCast, PowerSeries.expand_one, AlgHom.id_apply]

private lemma dissect_seven_zero_X_pow_five_mul (R : Type*) [CommRing R] (F : R⟦X⟧) :
    PowerSeries.dissect 7 0 (PowerSeries.X ^ 5 * F) =
      PowerSeries.X * PowerSeries.dissect 7 2 F := by
  ext n
  cases n with
  | zero =>
    rw [PowerSeries.coeff_dissect, mul_zero, zero_add, PowerSeries.coeff_X_pow_mul',
      PowerSeries.coeff_zero_X_mul]
    simp
  | succ m =>
    rw [PowerSeries.coeff_dissect, add_zero, PowerSeries.coeff_succ_X_mul,
      PowerSeries.coeff_dissect, PowerSeries.coeff_X_pow_mul']
    have hle : 5 ≤ 7 * (m + 1) := by omega
    rw [ite_eq_left hle, show 7 * (m + 1) - 5 = 7 * m + 2 by omega]

private def qT8_1_9 : List ℤ := [0, 1, 2, -1, -2, -1, -6, 0, -2]
private def qT8_2_9 : List ℤ := [0, 0, 1, -1, 0, -1, 1, -1, 1]
private def qT8_3_9 : List ℤ := [0, 0, 0, 0, 1, -2, 1, -2, 4]
private def qT8_4_9 : List ℤ := [0, 1, -5, 6, 5, -8, -6, -7, 19]

private def qSeqA119 : List ℤ := [
  0, 0, 0, 0, 0, 1, 3, 7, 16, 32, 61, 112, 184, 297, 469, 704, 1040, 1494, 2080, 2894, 3944,
  5257, 6976, 9104, 11744, 15072, 19059, 23858, 29736, 36672, 44896, 54722, 66192, 79476, 95188,
  113316, 134016, 158208, 185583, 216448, 252448, 292762, 337743, 389616, 446976, 511071, 584192,
  664394, 752896, 853188, 962848, 1083200, 1218648, 1366016, 1526030, 1706038, 1900976, 2111072,
  2346944, 2599594, 2871424, 3175827, 3500928, 3848565, 4236048, 4647904, 5087710, 5575920,
  6093792, 6642240, 7250705, 7895440, 8574352, 9327752, 10120384, 10953666, 11877208, 12845826,
  13860256, 14982480, 16156416, 17384608, 18737966, 20152076, 21624120, 23244864, 24938112,
  26690460, 28623520, 30632556, 32709117, 35001358, 37375232, 39823680, 42520276, 45305600,
  48180224, 51340502, 54598642, 57950000, 61629312, 65428919, 69318784, 73595164, 77988832,
  82479586, 87430528, 92500016, 97674224, 103367040, 109185570, 115127404, 121658768, 128320160,
  135103904, 142559074, 150171904, 157891851, 166390337]

private def sp2_119 : List (ℕ × ℤ) := [
  (0, 1), (2, -1), (4, -1), (10, 1), (14, 1), (24, -1), (30, -1), (44, 1), (52, 1), (70, -1),
  (80, -1), (102, 1), (114, 1)]

private def spCube_119 : List (ℕ × ℤ) := [
  (0, 1), (1, -3), (3, 5), (6, -7), (10, 9), (15, -11), (21, 13), (28, -15), (36, 17), (45, -19),
  (55, 21), (66, -23), (78, 25), (91, -27), (105, 29)]

private def qF2_119 : List ℤ := [
  1, 0, -1, 0, -1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0,
  -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0]

private def sp14_17 : Fin 4 → List (ℕ × ℤ)
  | 0 => [(0, 1), (1, -1), (2, -1), (5, 1), (7, 1), (12, -1), (15, -1)]
  | 1 => [(0, 1), (2, -1), (4, -1), (10, 1), (14, 1)]
  | 2 => [(0, 1), (7, -1), (14, -1)]
  | 3 => [(0, 1), (14, -1)]

private lemma hsp14_17 (i : Fin 4) : lOfSparse 17 (sp14_17 i) = lPent (d14Vec i) 17 := by
  fin_cases i <;> decide

private lemma trunc_etaQuotientSeries_17_sp (r : Fin 4 → ℤ) (s : ℕ) (target : List ℤ)
    (hcheck :
      lMulSparsePowSp 17 (sp14_17 0) (if r 0 < 0 then (-r 0).toNat else 0)
        (lMulSparsePowSp 17 (sp14_17 1) (if r 1 < 0 then (-r 1).toNat else 0)
          (lMulSparsePowSp 17 (sp14_17 2) (if r 2 < 0 then (-r 2).toNat else 0)
            (lMulSparsePowSp 17 (sp14_17 3) (if r 3 < 0 then (-r 3).toNat else 0) target))) =
      lShift 17 s
        (lMulSparsePowSp 17 (sp14_17 0) (if 0 ≤ r 0 then (r 0).toNat else 0)
          (lMulSparsePowSp 17 (sp14_17 1) (if 0 ≤ r 1 then (r 1).toNat else 0)
            (lMulSparsePowSp 17 (sp14_17 2) (if 0 ≤ r 2 then (r 2).toNat else 0)
              (lMulSparsePowSp 17 (sp14_17 3) (if 0 ≤ r 3 then (r 3).toNat else 0)
                (lOne 17)))))) :
    PowerSeries.trunc 17 (ModularForm.etaQuotientSeries (etaExp d14Vec r) 14 s) =
      PowerSeries.trunc 17 (seriesOfList target) :=
  trunc_etaQuotientSeries_of_clear_sp (by decide : 17 ≤ 300) (by decide)
    d14Vec d14Vec_injective d14Vec_dvd sp14_17 hsp14_17 r s target hcheck

private lemma trunc_etaQuotientSeries_17_add0 {a b r : Fin 4 → ℤ} {la lb target : List ℤ}
    (hr : a + b = r)
    (ha : PowerSeries.trunc 17 (ModularForm.etaQuotientSeries (etaExp d14Vec a) 14 0) =
      PowerSeries.trunc 17 (seriesOfList la))
    (hb : PowerSeries.trunc 17 (ModularForm.etaQuotientSeries (etaExp d14Vec b) 14 0) =
      PowerSeries.trunc 17 (seriesOfList lb))
    (hmul : lMul 17 la lb = target) :
    PowerSeries.trunc 17 (ModularForm.etaQuotientSeries (etaExp d14Vec r) 14 0) =
      PowerSeries.trunc 17 (seriesOfList target) := by
  rw [← hr, etaExp_add, show (0 : ℕ) = 0 + 0 from rfl, etaQuotientSeries_add, ← hmul]
  exact trunc_mul_eq_lMul ha hb

private lemma trunc_etaQuotientSeries_17_mul {a b r : Fin 4 → ℤ} (s : ℕ)
    {la lb target : List ℤ}
    (hr : a + b = r)
    (ha : PowerSeries.trunc 17 (ModularForm.etaQuotientSeries (etaExp d14Vec a) 14 0) =
      PowerSeries.trunc 17 (seriesOfList la))
    (hb : PowerSeries.trunc 17 (ModularForm.etaQuotientSeries (etaExp d14Vec b) 14 0) =
      PowerSeries.trunc 17 (seriesOfList lb))
    (hsh : lShift 17 s (lMul 17 la lb) = target) :
    PowerSeries.trunc 17 (ModularForm.etaQuotientSeries (etaExp d14Vec r) 14 s) =
      PowerSeries.trunc 17 (seriesOfList target) := by
  rw [etaQuotientSeries_eq_X_pow_mul, ← hr, etaExp_add, show (0 : ℕ) = 0 + 0 from rfl,
    etaQuotientSeries_add, ← hsh]
  exact trunc_shift_eq_lShift (s := s) (trunc_mul_eq_lMul ha hb)

private lemma trunc_seven_mul_eq_of_dissect {B : ℕ} {F G : ℤ⟦X⟧}
    (h : ∀ r : Fin 7, PowerSeries.trunc B (PowerSeries.dissect 7 r.val F) =
      PowerSeries.trunc B (PowerSeries.dissect 7 r.val G)) :
    PowerSeries.trunc (7 * B) F = PowerSeries.trunc (7 * B) G := by
  rw [PowerSeries.trunc_eq_trunc_iff]
  intro n hn
  have hdiv : n / 7 < B := Nat.div_lt_of_lt_mul hn
  have hmod : n % 7 < 7 := Nat.mod_lt n (by decide)
  have hcoeff := PowerSeries.coeff_eq_of_trunc_eq (h ⟨n % 7, hmod⟩) hdiv
  rw [PowerSeries.coeff_dissect, PowerSeries.coeff_dissect, Nat.div_add_mod] at hcoeff
  exact hcoeff

private lemma dissect_seven_X_pow_add_expand (s t r : ℕ) (hs : s < 7) (ht : t < 7) (hr : r < 7)
    (A : ℤ⟦X⟧) :
    PowerSeries.dissect 7 r (PowerSeries.X ^ (s + t) * PowerSeries.expand 7 (by decide) A) =
      if s + t = r then A
      else if s + t = r + 7 then PowerSeries.X * A
      else 0 := by
  split_ifs with h1 h2
  · rw [h1, PowerSeries.dissect_X_pow_mul, PowerSeries.dissect_expand_zero]
  · rw [h2, pow_add, mul_assoc,
      show PowerSeries.X ^ 7 * PowerSeries.expand 7 (by decide) A =
        PowerSeries.expand 7 (by decide) (PowerSeries.X * A) by
        rw [map_mul, PowerSeries.expand_X],
      PowerSeries.dissect_X_pow_mul, PowerSeries.dissect_expand_zero]
  · ext n
    rw [PowerSeries.coeff_dissect, map_zero, PowerSeries.coeff_X_pow_mul']
    split_ifs with hle
    · refine PowerSeries.coeff_expand_of_not_dvd 7 (by decide) A fun ⟨q, hq⟩ ↦ ?_
      omega
    · rfl

private lemma dissect_seven_sum {ι : Type*} (s : Finset ι) (r : ℕ) (f : ι → ℤ⟦X⟧) :
    PowerSeries.dissect 7 r (∑ i ∈ s, f i) = ∑ i ∈ s, PowerSeries.dissect 7 r (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [PowerSeries.dissect_zero]
  | insert a t ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha,
      PowerSeries.dissect_add, ih]

private lemma dissect_seven_mul (F G : ℤ⟦X⟧) (r : Fin 7) :
    PowerSeries.dissect 7 r.val (F * G) =
      ∑ s : Fin 7,
        if s.val ≤ r.val then
          PowerSeries.dissect 7 s.val F * PowerSeries.dissect 7 (r.val - s.val) G
        else
          PowerSeries.X *
            (PowerSeries.dissect 7 s.val F * PowerSeries.dissect 7 (r.val + 7 - s.val) G) := by
  have hF : F = ∑ s : Fin 7, PowerSeries.X ^ s.val *
      PowerSeries.expand 7 (by decide) (PowerSeries.dissect 7 s.val F) := by
    rw [Fin.sum_univ_eq_sum_range (fun s : ℕ ↦ PowerSeries.X ^ s *
        PowerSeries.expand 7 (by decide) (PowerSeries.dissect 7 s F)) 7]
    exact PowerSeries.eq_sum_expand_dissect (by decide : 7 ≠ 0) F
  have hG : G = ∑ t : Fin 7, PowerSeries.X ^ t.val *
      PowerSeries.expand 7 (by decide) (PowerSeries.dissect 7 t.val G) := by
    rw [Fin.sum_univ_eq_sum_range (fun t : ℕ ↦ PowerSeries.X ^ t *
        PowerSeries.expand 7 (by decide) (PowerSeries.dissect 7 t G)) 7]
    exact PowerSeries.eq_sum_expand_dissect (by decide : 7 ≠ 0) G
  conv_lhs => rw [hF, hG, Finset.sum_mul]
  rw [dissect_seven_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [Finset.mul_sum, dissect_seven_sum]
  have hterm : ∀ t : Fin 7,
      PowerSeries.dissect 7 r.val
        (PowerSeries.X ^ s.val * PowerSeries.expand 7 (by decide) (PowerSeries.dissect 7 s.val F) *
          (PowerSeries.X ^ t.val *
            PowerSeries.expand 7 (by decide) (PowerSeries.dissect 7 t.val G))) =
        if s.val + t.val = r.val then PowerSeries.dissect 7 s.val F * PowerSeries.dissect 7 t.val G
        else if s.val + t.val = r.val + 7 then
          PowerSeries.X * (PowerSeries.dissect 7 s.val F * PowerSeries.dissect 7 t.val G)
        else 0 := fun t ↦ by
    rw [show PowerSeries.X ^ s.val *
        PowerSeries.expand 7 (by decide) (PowerSeries.dissect 7 s.val F) *
        (PowerSeries.X ^ t.val *
          PowerSeries.expand 7 (by decide) (PowerSeries.dissect 7 t.val G)) =
        PowerSeries.X ^ (s.val + t.val) *
          PowerSeries.expand 7 (by decide)
            (PowerSeries.dissect 7 s.val F * PowerSeries.dissect 7 t.val G) by
        rw [pow_add, map_mul]; ring]
    exact dissect_seven_X_pow_add_expand s.val t.val r.val s.isLt t.isLt r.isLt _
  simp_rw [hterm]
  by_cases hsr : s.val ≤ r.val
  · rw [ite_eq_left hsr]
    let t₀ : Fin 7 := ⟨r.val - s.val, by omega⟩
    refine (Finset.sum_eq_single t₀ (fun t _ hne ↦ ?_)
      (fun hnot ↦ absurd (Finset.mem_univ t₀) hnot)).trans ?_
    · have hneq : t.val ≠ r.val - s.val := fun h ↦ hne (Fin.ext h)
      rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    · dsimp only [t₀]; rw [ite_eq_left (by omega)]
  · rw [ite_eq_right hsr]
    let t₀ : Fin 7 := ⟨r.val + 7 - s.val, by omega⟩
    refine (Finset.sum_eq_single t₀ (fun t _ hne ↦ ?_)
      (fun hnot ↦ absurd (Finset.mem_univ t₀) hnot)).trans ?_
    · have hneq : t.val ≠ r.val + 7 - s.val := fun h ↦ hne (Fin.ext h)
      rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    · dsimp only [t₀]; rw [ite_eq_right (by omega), ite_eq_left (by omega)]

private def lDissectMul7Term (B : ℕ) (f g : Fin 7 → List ℤ) (r s : Fin 7) : List ℤ :=
  if hsr : s.val ≤ r.val then lMul B (f s) (g ⟨r.val - s.val, by omega⟩)
  else lShift B 1 (lMul B (f s) (g ⟨r.val + 7 - s.val, by omega⟩))

private def lDissectMul7' (B : ℕ) (f g : Fin 7 → List ℤ) (r : Fin 7) : List ℤ :=
  (List.finRange 7).foldl (fun acc s ↦ lAdd B acc (lDissectMul7Term B f g r s))
    (lSmul B 0 (lOne B))

private lemma trunc_dissect_seven_mul' {B : ℕ} {F G : ℤ⟦X⟧} {f g : Fin 7 → List ℤ}
    (hf : ∀ s : Fin 7, PowerSeries.trunc B (PowerSeries.dissect 7 s.val F) =
      PowerSeries.trunc B (seriesOfList (f s)))
    (hg : ∀ t : Fin 7, PowerSeries.trunc B (PowerSeries.dissect 7 t.val G) =
      PowerSeries.trunc B (seriesOfList (g t))) (r : Fin 7) :
    PowerSeries.trunc B (PowerSeries.dissect 7 r.val (F * G)) =
      PowerSeries.trunc B (seriesOfList (lDissectMul7' B f g r)) := by
  let term : Fin 7 → ℤ⟦X⟧ := fun s ↦
    if s.val ≤ r.val then
      PowerSeries.dissect 7 s.val F * PowerSeries.dissect 7 (r.val - s.val) G
    else
      PowerSeries.X *
        (PowerSeries.dissect 7 s.val F * PowerSeries.dissect 7 (r.val + 7 - s.val) G)
  have hterm : ∀ s : Fin 7, PowerSeries.trunc B (term s) =
      PowerSeries.trunc B (seriesOfList (lDissectMul7Term B f g r s)) := fun s ↦ by
    dsimp only [term, lDissectMul7Term]
    split_ifs with hsr
    · exact trunc_mul_eq_lMul (hf s) (hg ⟨r.val - s.val, by omega⟩)
    · have hm := trunc_mul_eq_lMul (hf s) (hg ⟨r.val + 7 - s.val, by omega⟩)
      simpa only [pow_one] using trunc_shift_eq_lShift (s := 1) hm
  have hfold : ∀ (l : List (Fin 7)) (A : ℤ⟦X⟧) (acc : List ℤ),
      PowerSeries.trunc B A = PowerSeries.trunc B (seriesOfList acc) →
      PowerSeries.trunc B (A + (l.map term).sum) =
        PowerSeries.trunc B (seriesOfList (l.foldl
          (fun a s ↦ lAdd B a (lDissectMul7Term B f g r s)) acc)) := by
    intro l
    induction l with
    | nil => intro A acc hA; simpa using hA
    | cons hd tl ih =>
      intro A acc hA
      simp only [List.map_cons, List.sum_cons, List.foldl_cons]
      rw [← add_assoc]
      exact ih (A + term hd) (lAdd B acc (lDissectMul7Term B f g r hd))
        (trunc_add_eq_lAdd hA (hterm hd))
  have hrep : PowerSeries.trunc B (0 : ℤ⟦X⟧) =
      PowerSeries.trunc B (seriesOfList (lSmul B 0 (lOne B))) := by
    have h0 := trunc_smul_eq_lSmul (B := B) 0 (trunc_one_eq_lOne B)
    rwa [Int.cast_zero, zero_mul] at h0
  have hfin7 : (List.finRange 7 : List (Fin 7)) = [0, 1, 2, 3, 4, 5, 6] := by decide
  have hr7 : (Finset.univ : Finset (Fin 7)) = {0, 1, 2, 3, 4, 5, 6} := by decide
  have hfin : ((List.finRange 7).map term).sum = ∑ s : Fin 7, term s := by
    rw [hfin7, hr7]
    simp only [Finset.mem_insert, Finset.mem_singleton, Fin.reduceEq, or_self, not_false_eq_true,
      Finset.sum_insert, Finset.sum_singleton, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, add_zero]
  have hres := hfold (List.finRange 7) 0 (lSmul B 0 (lOne B)) hrep
  rw [zero_add, hfin, ← dissect_seven_mul F G r] at hres
  exact hres

private lemma dissect_seven_X_pow_five_mul (G : ℤ⟦X⟧) (r : Fin 7) :
    PowerSeries.dissect 7 r.val (PowerSeries.X ^ 5 * G) =
      if 5 ≤ r.val then PowerSeries.dissect 7 (r.val - 5) G
      else PowerSeries.X * PowerSeries.dissect 7 (r.val + 2) G := by
  ext n
  split_ifs with h
  · rw [PowerSeries.coeff_dissect, PowerSeries.coeff_dissect, PowerSeries.coeff_X_pow_mul',
      ite_eq_left (by omega), show 7 * n + r.val - 5 = 7 * n + (r.val - 5) by omega]
  · cases n with
    | zero =>
      rw [PowerSeries.coeff_dissect, mul_zero, zero_add, PowerSeries.coeff_zero_X_mul,
        PowerSeries.coeff_X_pow_mul', ite_eq_right (by omega)]
    | succ m =>
      rw [PowerSeries.coeff_dissect, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_dissect,
        PowerSeries.coeff_X_pow_mul', ite_eq_left (by omega),
        show 7 * (m + 1) + r.val - 5 = 7 * m + (r.val + 2) by omega]

private def qF1_13_F2_2_17 : List ℤ := [
  1, -13, 63, -104, -196, 1001, -804, -2067, 3498, 1274, -2234, -6188, -665, 19850, -7904, -5523,
  -7217]

private def qC0_m2 : List ℤ := [
  1, 2, 5, 10, 20, 36, 65, 110, 185, 300, 481, 752, 1165, 1770, 2665, 3956, 5822]
private def qC0_m3 : List ℤ := [
  1, 3, 9, 22, 51, 108, 221, 429, 810, 1479, 2640, 4599, 7868, 13209, 21843, 35581, 57222]
private def qC0_p3 : List ℤ := [
  1, -3, 0, 5, 0, 0, -7, 0, 0, 0, 9, 0, 0, 0, 0, -11, 0]
private def qC0_p4 : List ℤ := [
  1, -4, 2, 8, -5, -4, -10, 8, 9, 0, 14, -16, -10, -4, 0, -8, 14]
private def qC1_p2 : List ℤ := [
  1, 0, -2, 0, -1, 0, 2, 0, 1, 0, 2, 0, -2, 0, 0, 0, -2]
private def qC1_p3 : List ℤ := [
  1, 0, -3, 0, 0, 0, 5, 0, 0, 0, 0, 0, -7, 0, 0, 0, 0]
private def qC1_p4 : List ℤ := [
  1, 0, -4, 0, 2, 0, 8, 0, -5, 0, -4, 0, -10, 0, 8, 0, 9]
private def qC2_m2 : List ℤ := [
  1, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 5, 0, 0]
private def qC2_m1 : List ℤ := [
  1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 2, 0, 0]
private def qC2_p2 : List ℤ := [
  1, 0, 0, 0, 0, 0, 0, -2, 0, 0, 0, 0, 0, 0, -1, 0, 0]
private def qC2_p3 : List ℤ := [
  1, 0, 0, 0, 0, 0, 0, -3, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def qC3_m2 : List ℤ := [
  1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0]
private def qC3_m1 : List ℤ := [
  1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0]
private def qC3_p2 : List ℤ := [
  1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2, 0, 0]
private def qC3_p3 : List ℤ := [
  1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -3, 0, 0]

private def qC0_m5 : List ℤ := [
  1, 5, 20, 65, 190, 506, 1265, 2990, 6765, 14725, 31027, 63505, 126730, 247170, 472295, 885723,
  1633000]
private def qC0_m6 : List ℤ := [
  1, 6, 27, 98, 315, 918, 2492, 6372, 15525, 36280, 81816, 178794, 380051, 788004, 1597725,
  3174210, 6190182]
private def qC0_m7 : List ℤ := [
  1, 7, 35, 140, 490, 1547, 4522, 12405, 32305, 80465, 192899, 447146, 1006145, 2204475, 4715510,
  9869132, 20247710]
private def qC0_m8 : List ℤ := [
  1, 8, 44, 192, 726, 2464, 7704, 22528, 62337, 164560, 417140, 1020416, 2418710, 5573568,
  12520744, 27484160, 59068372]
private def qC0_m9 : List ℤ := [
  1, 9, 54, 255, 1035, 3753, 12483, 38709, 113265, 315445, 841842, 2164185, 5382276, 12994290,
  30543210, 70066809, 157199805]
private def qC0_m10 : List ℤ := [
  1, 10, 65, 330, 1430, 5512, 19415, 63570, 195910, 573430, 1605340, 4322110, 11240645, 28341730,
  69488650, 166096270, 387890625]
private def qC0_m11 : List ℤ := [
  1, 11, 77, 418, 1925, 7854, 29183, 100529, 325193, 997150, 2919411, 8207563, 22259237, 58454165,
  149104450, 370410700, 898202998]
private def qC0_p6 : List ℤ := [
  1, -6, 9, 10, -30, 0, 11, 42, 0, -70, 18, -54, 49, 90, 0, -22, -60]
private def qC0_p7 : List ℤ := [
  1, -7, 14, 7, -49, 21, 35, 41, -49, -133, 98, -21, 126, 112, -176, -105, -126]
private def qC0_p13 : List ℤ := [
  1, -13, 65, -130, -65, 728, -871, -715, 1560, 845, 78, -6513, 2730, 8605, -4355, 2483, -13299]
private def qC1_p5 : List ℤ := [
  1, 0, -5, 0, 5, 0, 10, 0, -15, 0, -6, 0, -5, 0, 25, 0, 15]
private def qC1_p6 : List ℤ := [
  1, 0, -6, 0, 9, 0, 10, 0, -30, 0, 0, 0, 11, 0, 42, 0, 0]
private def qC1_p9 : List ℤ := [
  1, 0, -9, 0, 27, 0, -12, 0, -90, 0, 135, 0, 54, 0, -99, 0, -189]
private def qC1_p10 : List ℤ := [
  1, 0, -10, 0, 35, 0, -30, 0, -105, 0, 238, 0, 0, 0, -260, 0, -165]
private def qC1_p11 : List ℤ := [
  1, 0, -11, 0, 44, 0, -55, 0, -110, 0, 374, 0, -143, 0, -462, 0, 55]
private def qC1_p12 : List ℤ := [
  1, 0, -12, 0, 54, 0, -88, 0, -99, 0, 540, 0, -418, 0, -648, 0, 594]
private def qC1_p13 : List ℤ := [
  1, 0, -13, 0, 65, 0, -130, 0, -65, 0, 728, 0, -871, 0, -715, 0, 1560]
private def qC1_p17 : List ℤ := [
  1, 0, -17, 0, 119, 0, -408, 0, 476, 0, 1309, 0, -5236, 0, 4233, 0, 8602]
private def qC1_p18 : List ℤ := [
  1, 0, -18, 0, 135, 0, -510, 0, 765, 0, 1242, 0, -7038, 0, 8280, 0, 9180]
private def qC1_p19 : List ℤ := [
  1, 0, -19, 0, 152, 0, -627, 0, 1140, 0, 988, 0, -9063, 0, 14212, 0, 7410]
private def qC2_m4 : List ℤ := [
  1, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 14, 0, 0]
private def qC2_m5 : List ℤ := [
  1, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 20, 0, 0]
private def qC2_p4 : List ℤ := [
  1, 0, 0, 0, 0, 0, 0, -4, 0, 0, 0, 0, 0, 0, 2, 0, 0]
private def qC2_p6 : List ℤ := [
  1, 0, 0, 0, 0, 0, 0, -6, 0, 0, 0, 0, 0, 0, 9, 0, 0]
private def qC2_p9 : List ℤ := [
  1, 0, 0, 0, 0, 0, 0, -9, 0, 0, 0, 0, 0, 0, 27, 0, 0]
private def qC2_p13 : List ℤ := [
  1, 0, 0, 0, 0, 0, 0, -13, 0, 0, 0, 0, 0, 0, 65, 0, 0]
private def qC2_p16 : List ℤ := [
  1, 0, 0, 0, 0, 0, 0, -16, 0, 0, 0, 0, 0, 0, 104, 0, 0]
private def qC2_p20 : List ℤ := [
  1, 0, 0, 0, 0, 0, 0, -20, 0, 0, 0, 0, 0, 0, 170, 0, 0]
private def qC2_p23 : List ℤ := [
  1, 0, 0, 0, 0, 0, 0, -23, 0, 0, 0, 0, 0, 0, 230, 0, 0]
private def qC3_m4 : List ℤ := [
  1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0]
private def qC3_m5 : List ℤ := [
  1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0]
private def qC3_m6 : List ℤ := [
  1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0]
private def qC3_m11 : List ℤ := [
  1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 11, 0, 0]
private def qC3_p6 : List ℤ := [
  1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -6, 0, 0]
private def qC3_p8 : List ℤ := [
  1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -8, 0, 0]
private def qC3_p9 : List ℤ := [
  1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -9, 0, 0]
private def qC3_p10 : List ℤ := [
  1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -10, 0, 0]
private def qC3_p15 : List ℤ := [
  1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -15, 0, 0]
private def qC3_p17 : List ℤ := [
  1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -17, 0, 0]

private lemma trunc_etaQuotientSeries_17_join4 {a b c e : ℤ} {la lb lc le : List ℤ}
    (s : ℕ) (target : List ℤ)
    (ha : PowerSeries.trunc 17
        (ModularForm.etaQuotientSeries (etaExp d14Vec ![a, 0, 0, 0]) 14 0) =
      PowerSeries.trunc 17 (seriesOfList la))
    (hb : PowerSeries.trunc 17
        (ModularForm.etaQuotientSeries (etaExp d14Vec ![0, b, 0, 0]) 14 0) =
      PowerSeries.trunc 17 (seriesOfList lb))
    (hc : PowerSeries.trunc 17
        (ModularForm.etaQuotientSeries (etaExp d14Vec ![0, 0, c, 0]) 14 0) =
      PowerSeries.trunc 17 (seriesOfList lc))
    (he : PowerSeries.trunc 17
        (ModularForm.etaQuotientSeries (etaExp d14Vec ![0, 0, 0, e]) 14 0) =
      PowerSeries.trunc 17 (seriesOfList le))
    (hsh : lShift 17 s (lMul 17 (lMul 17 la lb) (lMul 17 lc le)) = target) :
    PowerSeries.trunc 17 (ModularForm.etaQuotientSeries (etaExp d14Vec ![a, b, c, e]) 14 s) =
      PowerSeries.trunc 17 (seriesOfList target) := by
  have hab : PowerSeries.trunc 17
      (ModularForm.etaQuotientSeries (etaExp d14Vec ![a, b, 0, 0]) 14 0) =
      PowerSeries.trunc 17 (seriesOfList (lMul 17 la lb)) := by
    refine trunc_etaQuotientSeries_17_add0 ?_ ha hb rfl
    ext i; fin_cases i <;> simp
  have hce : PowerSeries.trunc 17
      (ModularForm.etaQuotientSeries (etaExp d14Vec ![0, 0, c, e]) 14 0) =
      PowerSeries.trunc 17 (seriesOfList (lMul 17 lc le)) := by
    refine trunc_etaQuotientSeries_17_add0 ?_ hc he rfl
    ext i; fin_cases i <;> simp
  refine trunc_etaQuotientSeries_17_mul s ?_ hab hce hsh
  ext i; fin_cases i <;> simp

private def lF2Sq7List : Fin 7 → List ℤ
  | 0 => [1, 0, 0, 0, 3, 0, 0, 0, -2, 0, -2, 0, 0, 0, 0, 0, 2]
  | 1 => [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2, 0]
  | 2 => [-2, 0, -2, 0, -2, 0, 0, 0, 2, 0, 2, 0, 0, 0, 2, 0, 0]
  | 3 => [0, 2, 0, 0, 0, -2, 0, 2, 0, 2, 0, -4, 0, 0, 0, 0, 0]
  | 4 => [-1, 0, -2, 0, 2, 0, -2, 0, 1, 0, 0, 0, 1, 0, 2, 0, 0]
  | 5 => [0, -2, 0, 2, 0, -2, 0, 2, 0, -2, 0, 0, 0, 2, 0, 2, 0]
  | 6 => [2, 0, 1, 0, 0, 0, -1, 0, 2, 0, -2, 0, -2, 0, 1, 0, -2]

private def qR2_17 : List ℤ := [
  1, -2, 0, 0, 2, 0, 0, -2, 4, -2, 0, -4, 0, 0, 0, 0, 6]

private def qThm6U1_17 : List ℤ := [
  0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 5, 11, 20, 37, 56, 83, 136]

private def qThm6U2_17 : List ℤ := [
  0, 0, 0, 0, 0, 0, 0, 1, 6, 17, 38, 80, 148, 257, 440, 703, 1086]

private def qThm6U3_17 : List ℤ := [
  0, 0, 0, 0, 0, 0, 1, 9, 37, 102, 236, 489, 906, 1582, 2672, 4280, 6649]

private def qThm6U4_17 : List ℤ := [
  0, 0, 0, 0, 0, 1, 7, 24, 63, 149, 315, 617, 1154, 2025, 3392, 5519, 8643]

private def qThm6U5_17 : List ℤ := [
  0, 0, 0, 0, 1, 10, 47, 150, 395, 922, 1940, 3798, 7045, 12358, 20752, 33700, 52835]

private def qThm6U6_17 : List ℤ := [
  0, 0, 0, 1, 8, 32, 96, 252, 592, 1280, 2608, 4994, 9080, 15872, 26656, 43272, 68272]

private def qThm6U7_17 : List ℤ := [
  0, 0, 1, 11, 58, 209, 614, 1584, 3685, 7929, 16034, 30607, 55636, 97069, 162944, 264531, 417113]

private def qThm6U8_17 : List ℤ := [
  0, 1, 9, 41, 138, 398, 1023, 2408, 5302, 10969, 21495, 40286, 72418, 125402, 210112, 341004,
  537894]

/-- Cleared-denominator formal level-$14$ eta-quotient identity (`Theorem 8` of
`arXiv:2505.19991` / `main.tex` lines 299--303): in `R⟦X⟧`,
$f_2^8 f_7^4 - 7 X f_1^3 f_2 f_7^7 f_{14} + 7 X^3 f_1^4 f_{14}^8 = f_1^7 f_2 f_7^3 f_{14}$. -/
theorem eta_identity_level_fourteen (R : Type*) [CommRing R] :
    PowerSeries.expand 2 (by decide) (PowerSeries.pentagonalSeries R) ^ 8 *
        PowerSeries.expand 7 (by decide) (PowerSeries.pentagonalSeries R) ^ 4 -
      7 * PowerSeries.X * PowerSeries.pentagonalSeries R ^ 3 *
        PowerSeries.expand 2 (by decide) (PowerSeries.pentagonalSeries R) *
        PowerSeries.expand 7 (by decide) (PowerSeries.pentagonalSeries R) ^ 7 *
        PowerSeries.expand 14 (by decide) (PowerSeries.pentagonalSeries R) +
      7 * PowerSeries.X ^ 3 * PowerSeries.pentagonalSeries R ^ 4 *
        PowerSeries.expand 14 (by decide) (PowerSeries.pentagonalSeries R) ^ 8 =
      PowerSeries.pentagonalSeries R ^ 7 *
        PowerSeries.expand 2 (by decide) (PowerSeries.pentagonalSeries R) *
        PowerSeries.expand 7 (by decide) (PowerSeries.pentagonalSeries R) ^ 3 *
        PowerSeries.expand 14 (by decide) (PowerSeries.pentagonalSeries R) := by
  have hz : PowerSeries.expand 2 (by decide) (PowerSeries.pentagonalSeries ℤ) ^ 8 *
        PowerSeries.expand 7 (by decide) (PowerSeries.pentagonalSeries ℤ) ^ 4 -
      7 * PowerSeries.X * PowerSeries.pentagonalSeries ℤ ^ 3 *
        PowerSeries.expand 2 (by decide) (PowerSeries.pentagonalSeries ℤ) *
        PowerSeries.expand 7 (by decide) (PowerSeries.pentagonalSeries ℤ) ^ 7 *
        PowerSeries.expand 14 (by decide) (PowerSeries.pentagonalSeries ℤ) +
      7 * PowerSeries.X ^ 3 * PowerSeries.pentagonalSeries ℤ ^ 4 *
        PowerSeries.expand 14 (by decide) (PowerSeries.pentagonalSeries ℤ) ^ 8 =
      PowerSeries.pentagonalSeries ℤ ^ 7 *
        PowerSeries.expand 2 (by decide) (PowerSeries.pentagonalSeries ℤ) *
        PowerSeries.expand 7 (by decide) (PowerSeries.pentagonalSeries ℤ) ^ 3 *
        PowerSeries.expand 14 (by decide) (PowerSeries.pentagonalSeries ℤ) := by
    let u₁ : Fin 4 → ℤ := ![-2, 6, 6, -2]
    let u₂ : Fin 4 → ℤ := ![1, -1, 9, -1]
    let u₃ : Fin 4 → ℤ := ![2, -2, 2, 6]
    let u₄ : Fin 4 → ℤ := ![5, -1, 5, -1]
    let f₁ := etaQuotFormGamma0_14 u₁ 4 (newman14 (by decide) (by decide) (by decide))
      ⟨1, disc14 (by decide)⟩ (lig14 (by decide))
    let f₂ := etaQuotFormGamma0_14 u₂ 4 (newman14 (by decide) (by decide) (by decide))
      ⟨14, disc14 (by decide)⟩ (lig14 (by decide))
    let f₃ := etaQuotFormGamma0_14 u₃ 4 (newman14 (by decide) (by decide) (by decide))
      ⟨1, disc14 (by decide)⟩ (lig14 (by decide))
    let f₄ := etaQuotFormGamma0_14 u₄ 4 (newman14 (by decide) (by decide) (by decide))
      ⟨14, disc14 (by decide)⟩ (lig14 (by decide))
    have h1mem : (1 : ℝ) ∈ ((Gamma0 14).map (mapGL ℝ)).strictPeriods := by
      rw [Subgroup.strictPeriods_eq_zmultiples_one_of_T_mem (T_mem_Gamma0 14)]
      exact AddSubgroup.mem_zmultiples 1
    have hw1 : ((Gamma0 14).map (mapGL ℝ)).strictWidthInfty = 1 :=
      Subgroup.strictWidthInfty_eq_one_of_T_mem (T_mem_Gamma0 14)
    have hq1 : qExpansion 1 f₁ = PowerSeries.map (Int.castRingHom ℂ)
        (ModularForm.etaQuotientSeries (etaExp d14Vec u₁) 14 1) :=
      etaQuot_qExpansion_intCast (etaExp d14Vec u₁) 14 1 (sumMul14 (by decide)) 4 f₁ rfl
    have hq2 : qExpansion 1 f₂ = PowerSeries.map (Int.castRingHom ℂ)
        (ModularForm.etaQuotientSeries (etaExp d14Vec u₂) 14 2) :=
      etaQuot_qExpansion_intCast (etaExp d14Vec u₂) 14 2 (sumMul14 (by decide)) 4 f₂ rfl
    have hq3 : qExpansion 1 f₃ = PowerSeries.map (Int.castRingHom ℂ)
        (ModularForm.etaQuotientSeries (etaExp d14Vec u₃) 14 4) :=
      etaQuot_qExpansion_intCast (etaExp d14Vec u₃) 14 4 (sumMul14 (by decide)) 4 f₃ rfl
    have hq4 : qExpansion 1 f₄ = PowerSeries.map (Int.castRingHom ℂ)
        (ModularForm.etaQuotientSeries (etaExp d14Vec u₄) 14 1) :=
      etaQuot_qExpansion_intCast (etaExp d14Vec u₄) 14 1 (sumMul14 (by decide)) 4 f₄ rfl
    have hqL : qExpansion 1 ⇑(f₁ - (7 : ℤ) • f₂ + (7 : ℤ) • f₃) =
        PowerSeries.map (Int.castRingHom ℂ)
          (ModularForm.etaQuotientSeries (etaExp d14Vec u₁) 14 1 -
            ((7 : ℤ) : ℤ⟦X⟧) * ModularForm.etaQuotientSeries (etaExp d14Vec u₂) 14 2 +
            ((7 : ℤ) : ℤ⟦X⟧) * ModularForm.etaQuotientSeries (etaExp d14Vec u₃) 14 4) := by
      rw [FunLike.coe_add,
        ModularForm.qExpansion_add one_pos h1mem (f₁ - (7 : ℤ) • f₂) ((7 : ℤ) • f₃),
        FunLike.coe_sub, ModularForm.qExpansion_sub one_pos h1mem f₁ ((7 : ℤ) • f₂),
        ModularForm.qExpansion_zsmul one_pos h1mem 7 f₂,
        ModularForm.qExpansion_zsmul one_pos h1mem 7 f₃, hq1, hq2, hq3]
      simp only [← map_zsmul (PowerSeries.map (Int.castRingHom ℂ)), zsmul_eq_mul, map_add,
        map_sub]
    have ht1 := trunc_etaQuotientSeries_of_clear (by decide : 9 ≤ 300) (by decide)
      d14Vec d14Vec_injective d14Vec_dvd u₁ 1 qT8_1_9 (by decide)
    have ht2 := trunc_etaQuotientSeries_of_clear (by decide : 9 ≤ 300) (by decide)
      d14Vec d14Vec_injective d14Vec_dvd u₂ 2 qT8_2_9 (by decide)
    have ht3 := trunc_etaQuotientSeries_of_clear (by decide : 9 ≤ 300) (by decide)
      d14Vec d14Vec_injective d14Vec_dvd u₃ 4 qT8_3_9 (by decide)
    have ht4 := trunc_etaQuotientSeries_of_clear (by decide : 9 ≤ 300) (by decide)
      d14Vec d14Vec_injective d14Vec_dvd u₄ 1 qT8_4_9 (by decide)
    have htrunc : PowerSeries.trunc 9
          (ModularForm.etaQuotientSeries (etaExp d14Vec u₁) 14 1 -
            ((7 : ℤ) : ℤ⟦X⟧) * ModularForm.etaQuotientSeries (etaExp d14Vec u₂) 14 2 +
            ((7 : ℤ) : ℤ⟦X⟧) * ModularForm.etaQuotientSeries (etaExp d14Vec u₃) 14 4) =
        PowerSeries.trunc 9 (ModularForm.etaQuotientSeries (etaExp d14Vec u₄) 14 1) := by
      rw [trunc_add_eq_lAdd (trunc_sub_eq_lSub ht1 (trunc_smul_eq_lSmul 7 ht2))
        (trunc_smul_eq_lSmul 7 ht3), ht4,
        show lAdd 9 (lSub 9 qT8_1_9 (lSmul 9 7 qT8_2_9)) (lSmul 9 7 qT8_3_9) = qT8_4_9 by decide]
    have hB : ((4 : ℤ) * (Gamma0 14).index).toNat / 12 < 9 := by
      rw [index_Gamma0_14]; decide
    have hmain := eq_of_qExpansion_intCast_trunc_SL2Z hw1 (f₁ - (7 : ℤ) • f₂ + (7 : ℤ) • f₃) f₄
      hqL hq4 h1mem 9 hB htrunc
    rw [etaQuotientSeries_eq_X_pow_mul _ 14 1, etaQuotientSeries_eq_X_pow_mul _ 14 2,
      etaQuotientSeries_eq_X_pow_mul _ 14 4, etaQuotientSeries_eq_X_pow_mul _ 14 1] at hmain
    have hX : PowerSeries.X *
          (ModularForm.etaQuotientSeries (etaExp d14Vec u₁) 14 0 -
            7 * PowerSeries.X * ModularForm.etaQuotientSeries (etaExp d14Vec u₂) 14 0 +
            7 * PowerSeries.X ^ 3 * ModularForm.etaQuotientSeries (etaExp d14Vec u₃) 14 0) =
        PowerSeries.X * ModularForm.etaQuotientSeries (etaExp d14Vec u₄) 14 0 := by
      simpa only [pow_one, show ((7 : ℤ) : ℤ⟦X⟧) = 7 from Int.cast_ofNat 7,
        show (PowerSeries.X : ℤ⟦X⟧) ^ 2 = PowerSeries.X * PowerSeries.X by ring,
        show (PowerSeries.X : ℤ⟦X⟧) ^ 4 = PowerSeries.X * PowerSeries.X ^ 3 by ring,
        mul_add, mul_sub, mul_assoc, mul_left_comm (7 : ℤ⟦X⟧)] using hmain
    have hcan := X_mul_left_cancel hX
    have hmul := congrArg
      (· * ModularForm.etaQuotientSeries (etaExp d14Vec ![2, 2, -2, 2]) 14 0) hcan
    change (_ - _ + _) * _ = _ * _ at hmul
    rw [add_mul, sub_mul, ← etaQuotientSeries_add, ← etaExp_add,
      show 7 * PowerSeries.X * ModularForm.etaQuotientSeries (etaExp d14Vec u₂) 14 0 *
        ModularForm.etaQuotientSeries (etaExp d14Vec ![2, 2, -2, 2]) 14 0 =
        7 * PowerSeries.X *
          (ModularForm.etaQuotientSeries (etaExp d14Vec u₂) 14 0 *
            ModularForm.etaQuotientSeries (etaExp d14Vec ![2, 2, -2, 2]) 14 0) by ring,
      show 7 * PowerSeries.X ^ 3 * ModularForm.etaQuotientSeries (etaExp d14Vec u₃) 14 0 *
        ModularForm.etaQuotientSeries (etaExp d14Vec ![2, 2, -2, 2]) 14 0 =
        7 * PowerSeries.X ^ 3 *
          (ModularForm.etaQuotientSeries (etaExp d14Vec u₃) 14 0 *
            ModularForm.etaQuotientSeries (etaExp d14Vec ![2, 2, -2, 2]) 14 0) by ring,
      ← etaQuotientSeries_add, ← etaExp_add, ← etaQuotientSeries_add, ← etaExp_add,
      ← etaQuotientSeries_add, ← etaExp_add] at hmul
    simp only [zero_add] at hmul
    have hv1 : u₁ + ![2, 2, -2, 2] =
        ![((0 : ℕ) : ℤ), ((8 : ℕ) : ℤ), ((4 : ℕ) : ℤ), ((0 : ℕ) : ℤ)] := by decide
    have hv2 : u₂ + ![2, 2, -2, 2] =
        ![((3 : ℕ) : ℤ), ((1 : ℕ) : ℤ), ((7 : ℕ) : ℤ), ((1 : ℕ) : ℤ)] := by decide
    have hv3 : u₃ + ![2, 2, -2, 2] =
        ![((4 : ℕ) : ℤ), ((0 : ℕ) : ℤ), ((0 : ℕ) : ℤ), ((8 : ℕ) : ℤ)] := by decide
    have hv4 : u₄ + ![2, 2, -2, 2] =
        ![((7 : ℕ) : ℤ), ((1 : ℕ) : ℤ), ((3 : ℕ) : ℤ), ((1 : ℕ) : ℤ)] := by decide
    rw [hv1, hv2, hv3, hv4, etaQuotientSeries_d14_nonneg, etaQuotientSeries_d14_nonneg,
      etaQuotientSeries_d14_nonneg, etaQuotientSeries_d14_nonneg] at hmul
    simp only [pow_zero, one_mul, mul_one, pow_one] at hmul
    rw [← hmul]; ring
  have hm := congrArg (PowerSeries.map (Int.castRingHom R)) hz
  simpa only [map_add, map_sub, map_mul, map_pow, map_ofNat, PowerSeries.map_X,
    PowerSeries.map_expand, PowerSeries.map_pentagonalSeries] using hm

private lemma thm6_hc0 :
    PowerSeries.trunc 17 (ModularForm.etaQuotientSeries (etaExp d14Vec ![0, 0, 0, 0]) 14 0) =
      PowerSeries.trunc 17 (seriesOfList (lOne 17)) :=
  trunc_etaQuotientSeries_17_sp ![0, 0, 0, 0] 0 (lOne 17) (by decide)

private lemma thm6_hc0_p3 :
    PowerSeries.trunc 17 (ModularForm.etaQuotientSeries (etaExp d14Vec ![3, 0, 0, 0]) 14 0) =
      PowerSeries.trunc 17 (seriesOfList qC0_p3) :=
  trunc_etaQuotientSeries_17_sp ![3, 0, 0, 0] 0 qC0_p3 (by decide)

private lemma thm6_hc0_p4 :
    PowerSeries.trunc 17 (ModularForm.etaQuotientSeries (etaExp d14Vec ![4, 0, 0, 0]) 14 0) =
      PowerSeries.trunc 17 (seriesOfList qC0_p4) :=
  trunc_etaQuotientSeries_17_sp ![4, 0, 0, 0] 0 qC0_p4 (by decide)

private lemma thm6_hc1_p2 :
    PowerSeries.trunc 17 (ModularForm.etaQuotientSeries (etaExp d14Vec ![0, 2, 0, 0]) 14 0) =
      PowerSeries.trunc 17 (seriesOfList qC1_p2) :=
  trunc_etaQuotientSeries_17_sp ![0, 2, 0, 0] 0 qC1_p2 (by decide)

private lemma thm6_hc0_p13 :
    PowerSeries.trunc 17 (ModularForm.etaQuotientSeries (etaExp d14Vec ![13, 0, 0, 0]) 14 0) =
      PowerSeries.trunc 17 (seriesOfList qC0_p13) := by
  have h6 := trunc_etaQuotientSeries_17_add0 (r := ![6, 0, 0, 0]) (target := qC0_p6)
    (by decide) thm6_hc0_p3 thm6_hc0_p3 (by decide)
  have h7 := trunc_etaQuotientSeries_17_add0 (r := ![7, 0, 0, 0]) (target := qC0_p7)
    (by decide) thm6_hc0_p3 thm6_hc0_p4 (by decide)
  exact trunc_etaQuotientSeries_17_add0 (r := ![13, 0, 0, 0]) (target := qC0_p13)
    (by decide) h6 h7 (by decide)

private lemma thm6_ht_r1 :
    PowerSeries.trunc 119
        (ModularForm.etaQuotientSeries (etaExp d14Vec ![-3, 2, 13, 2]) 14 5) =
      PowerSeries.trunc 119 (seriesOfList qSeqA119) := by
  let f₁ := PowerSeries.pentagonalSeries ℤ
  let f₂ := PowerSeries.expand 2 (by decide) (PowerSeries.pentagonalSeries ℤ)
  have hcube : PowerSeries.trunc 119 (f₁ ^ 3) =
      PowerSeries.trunc 119 (seriesOfList (lOfSparse 119 spCube_119)) :=
    trunc_pent_cube_eq_lOfSparse (by decide : 119 ≤ 210) spCube_119 (by decide)
  let lCube7 : Fin 7 → List ℤ := fun s ↦ lDissect 17 7 s.val (lOfSparse 119 spCube_119)
  have hcube7 : ∀ s : Fin 7, PowerSeries.trunc 17 (PowerSeries.dissect 7 s.val (f₁ ^ 3)) =
      PowerSeries.trunc 17 (seriesOfList (lCube7 s)) := fun s ↦
    trunc_dissect_eq_lDissect (B := 17) (m := 7) (r := s.val) s.isLt hcube
  let lSeqA7 : Fin 7 → List ℤ := fun t ↦ lDissect 17 7 t.val qSeqA119
  have hseq7 : ∀ t : Fin 7,
      PowerSeries.trunc 17 (PowerSeries.dissect 7 t.val (seriesOfList qSeqA119)) =
        PowerSeries.trunc 17 (seriesOfList (lSeqA7 t)) := fun t ↦
    trunc_dissect_eq_lDissect (B := 17) (m := 7) (r := t.val) t.isLt rfl
  have hL7 : ∀ r : Fin 7,
      PowerSeries.trunc 17 (PowerSeries.dissect 7 r.val (f₁ ^ 3 * seriesOfList qSeqA119)) =
        PowerSeries.trunc 17 (seriesOfList (lDissectMul7' 17 lCube7 lSeqA7 r)) := fun r ↦
    trunc_dissect_seven_mul' hcube7 hseq7 r
  have hp13_2_raw := trunc_etaQuotientSeries_17_join4 0 qF1_13_F2_2_17
    thm6_hc0_p13 thm6_hc1_p2 thm6_hc0 thm6_hc0 (by decide)
  have hp13_2 : PowerSeries.trunc 17 (f₁ ^ 13 * f₂ ^ 2) =
      PowerSeries.trunc 17 (seriesOfList qF1_13_F2_2_17) := by
    have hf13 := etaQuotientSeries_d14_nonneg 13 2 0 0
    change ModularForm.etaQuotientSeries (etaExp d14Vec ![13, 2, 0, 0]) 14 0 =
      f₁ ^ 13 * f₂ ^ 2 * PowerSeries.expand 7 (by decide) f₁ ^ 0 *
        PowerSeries.expand 14 (by decide) f₁ ^ 0 at hf13
    simp only [pow_zero, mul_one] at hf13
    rw [hf13] at hp13_2_raw
    exact hp13_2_raw
  have hf2_1 : PowerSeries.trunc 119 f₂ = PowerSeries.trunc 119 (seriesOfList qF2_119) := by
    have hsp2 := trunc_pent_eq_lOfSparse (d := 2) (B := 119) (by decide) (by decide)
      sp2_119 (by decide)
    rwa [show lOfSparse 119 sp2_119 = qF2_119 by decide] at hsp2
  let lF2_7 : Fin 7 → List ℤ := fun s ↦ lDissect 17 7 s.val qF2_119
  have hf2_7 : ∀ s : Fin 7, PowerSeries.trunc 17 (PowerSeries.dissect 7 s.val f₂) =
      PowerSeries.trunc 17 (seriesOfList (lF2_7 s)) := fun s ↦
    trunc_dissect_eq_lDissect (B := 17) (m := 7) (r := s.val) s.isLt hf2_1
  have hf2_sq_7 : ∀ r : Fin 7, PowerSeries.trunc 17 (PowerSeries.dissect 7 r.val (f₂ ^ 2)) =
      PowerSeries.trunc 17 (seriesOfList (lF2Sq7List r)) := fun r ↦ by
    rw [sq, trunc_dissect_seven_mul' hf2_7 hf2_7 r]
    congr 2; fin_cases r <;> decide
  let lR7 : Fin 7 → List ℤ := fun r ↦
    lMul 17 qF1_13_F2_2_17
      (if hr : 5 ≤ r.val then lF2Sq7List ⟨r.val - 5, by omega⟩
       else lShift 17 1 (lF2Sq7List ⟨r.val + 2, by omega⟩))
  have hR7 : ∀ r : Fin 7,
      PowerSeries.trunc 17
        (PowerSeries.dissect 7 r.val
          (PowerSeries.X ^ 5 *
            (PowerSeries.expand 7 (by decide) (f₁ ^ 13 * f₂ ^ 2) * f₂ ^ 2))) =
        PowerSeries.trunc 17 (seriesOfList (lR7 r)) := fun r ↦ by
    rw [mul_left_comm (PowerSeries.X ^ 5),
      PowerSeries.dissect_expand_mul (by decide) r.isLt, dissect_seven_X_pow_five_mul]
    dsimp only [lR7]
    split_ifs with hr
    · exact trunc_mul_eq_lMul hp13_2 (hf2_sq_7 ⟨r.val - 5, by omega⟩)
    · have hsh := trunc_shift_eq_lShift (s := 1) (hf2_sq_7 ⟨r.val + 2, by omega⟩)
      rw [pow_one] at hsh
      exact trunc_mul_eq_lMul hp13_2 hsh
  have hDN : f₁ ^ 3 * ModularForm.etaQuotientSeries (etaExp d14Vec ![-3, 2, 13, 2]) 14 0 =
      PowerSeries.expand 7 (by decide) (f₁ ^ 13 * f₂ ^ 2) * f₂ ^ 2 := by
    have hf1 : f₁ ^ 3 =
        ModularForm.etaQuotientSeries
          (etaExp d14Vec ![((3 : ℕ) : ℤ), ((0 : ℕ) : ℤ), ((0 : ℕ) : ℤ), ((0 : ℕ) : ℤ)])
          14 0 := by
      rw [etaQuotientSeries_d14_nonneg]; simp [f₁]
    rw [hf1, ← etaQuotientSeries_add, ← etaExp_add, zero_add,
      show ![((3 : ℕ) : ℤ), ((0 : ℕ) : ℤ), ((0 : ℕ) : ℤ), ((0 : ℕ) : ℤ)] + ![-3, 2, 13, 2] =
        ![((0 : ℕ) : ℤ), ((2 : ℕ) : ℤ), ((13 : ℕ) : ℤ), ((2 : ℕ) : ℤ)] by decide,
      etaQuotientSeries_d14_nonneg]
    simp only [pow_zero, one_mul, map_mul, map_pow]
    rw [expand_expand_eq (by decide) (by decide) (PowerSeries.pentagonalSeries ℤ)]
    dsimp only [f₁, f₂]; ring
  have hEq : PowerSeries.trunc 119 (f₁ ^ 3 * seriesOfList qSeqA119) =
      PowerSeries.trunc 119
        (f₁ ^ 3 * ModularForm.etaQuotientSeries (etaExp d14Vec ![-3, 2, 13, 2]) 14 5) := by
    rw [etaQuotientSeries_eq_X_pow_mul _ 14 5, mul_left_comm (f₁ ^ 3), hDN]
    refine trunc_seven_mul_eq_of_dissect (B := 17) fun r ↦ ?_
    rw [hL7 r, hR7 r]
    congr 2
    fin_cases r <;> decide
  obtain ⟨u3, hu3⟩ := (PowerSeries.isUnit_pentagonalSeries ℤ).pow 3
  have hu := PowerSeries.trunc_mul_eq_of_trunc_eq
    (rfl : PowerSeries.trunc 119 (↑u3⁻¹ : ℤ⟦X⟧) = PowerSeries.trunc 119 (↑u3⁻¹ : ℤ⟦X⟧)) hEq
  change PowerSeries.trunc 119 ((↑u3⁻¹ : ℤ⟦X⟧) * (f₁ ^ 3 * seriesOfList qSeqA119)) =
    PowerSeries.trunc 119
      ((↑u3⁻¹ : ℤ⟦X⟧) *
        (f₁ ^ 3 * ModularForm.etaQuotientSeries (etaExp d14Vec ![-3, 2, 13, 2]) 14 5)) at hu
  rw [← hu3, ← mul_assoc, ← mul_assoc, Units.inv_mul, one_mul, one_mul] at hu
  exact hu.symm

private lemma thm6_hc0_m2 :
    PowerSeries.trunc 17 (ModularForm.etaQuotientSeries (etaExp d14Vec ![-2, 0, 0, 0]) 14 0) =
      PowerSeries.trunc 17 (seriesOfList qC0_m2) :=
  trunc_etaQuotientSeries_17_sp ![-2, 0, 0, 0] 0 qC0_m2 (by decide)

private lemma thm6_hc0_m3 :
    PowerSeries.trunc 17 (ModularForm.etaQuotientSeries (etaExp d14Vec ![-3, 0, 0, 0]) 14 0) =
      PowerSeries.trunc 17 (seriesOfList qC0_m3) :=
  trunc_etaQuotientSeries_17_sp ![-3, 0, 0, 0] 0 qC0_m3 (by decide)

private lemma thm6_hc0_m5 :
    PowerSeries.trunc 17 (ModularForm.etaQuotientSeries (etaExp d14Vec ![-5, 0, 0, 0]) 14 0) =
      PowerSeries.trunc 17 (seriesOfList qC0_m5) :=
  trunc_etaQuotientSeries_17_add0 (r := ![-5, 0, 0, 0]) (target := qC0_m5)
    (by decide) thm6_hc0_m2 thm6_hc0_m3 (by decide)

private lemma thm6_hc0_m6 :
    PowerSeries.trunc 17 (ModularForm.etaQuotientSeries (etaExp d14Vec ![-6, 0, 0, 0]) 14 0) =
      PowerSeries.trunc 17 (seriesOfList qC0_m6) :=
  trunc_etaQuotientSeries_17_add0 (r := ![-6, 0, 0, 0]) (target := qC0_m6)
    (by decide) thm6_hc0_m3 thm6_hc0_m3 (by decide)

private lemma thm6_hc0_m9 :
    PowerSeries.trunc 17 (ModularForm.etaQuotientSeries (etaExp d14Vec ![-9, 0, 0, 0]) 14 0) =
      PowerSeries.trunc 17 (seriesOfList qC0_m9) :=
  trunc_etaQuotientSeries_17_add0 (r := ![-9, 0, 0, 0]) (target := qC0_m9)
    (by decide) thm6_hc0_m6 thm6_hc0_m3 (by decide)

private lemma thm6_hc1_p3 :
    PowerSeries.trunc 17 (ModularForm.etaQuotientSeries (etaExp d14Vec ![0, 3, 0, 0]) 14 0) =
      PowerSeries.trunc 17 (seriesOfList qC1_p3) :=
  trunc_etaQuotientSeries_17_sp ![0, 3, 0, 0] 0 qC1_p3 (by decide)

private lemma thm6_hc1_p4 :
    PowerSeries.trunc 17 (ModularForm.etaQuotientSeries (etaExp d14Vec ![0, 4, 0, 0]) 14 0) =
      PowerSeries.trunc 17 (seriesOfList qC1_p4) :=
  trunc_etaQuotientSeries_17_sp ![0, 4, 0, 0] 0 qC1_p4 (by decide)

private lemma thm6_hc1_p5 :
    PowerSeries.trunc 17 (ModularForm.etaQuotientSeries (etaExp d14Vec ![0, 5, 0, 0]) 14 0) =
      PowerSeries.trunc 17 (seriesOfList qC1_p5) :=
  trunc_etaQuotientSeries_17_add0 (r := ![0, 5, 0, 0]) (target := qC1_p5)
    (by decide) thm6_hc1_p2 thm6_hc1_p3 (by decide)

private lemma thm6_hc1_p6 :
    PowerSeries.trunc 17 (ModularForm.etaQuotientSeries (etaExp d14Vec ![0, 6, 0, 0]) 14 0) =
      PowerSeries.trunc 17 (seriesOfList qC1_p6) :=
  trunc_etaQuotientSeries_17_add0 (r := ![0, 6, 0, 0]) (target := qC1_p6)
    (by decide) thm6_hc1_p3 thm6_hc1_p3 (by decide)

private lemma thm6_hc1_p9 :
    PowerSeries.trunc 17 (ModularForm.etaQuotientSeries (etaExp d14Vec ![0, 9, 0, 0]) 14 0) =
      PowerSeries.trunc 17 (seriesOfList qC1_p9) :=
  trunc_etaQuotientSeries_17_add0 (r := ![0, 9, 0, 0]) (target := qC1_p9)
    (by decide) thm6_hc1_p5 thm6_hc1_p4 (by decide)

private lemma thm6_hc1_p11 :
    PowerSeries.trunc 17 (ModularForm.etaQuotientSeries (etaExp d14Vec ![0, 11, 0, 0]) 14 0) =
      PowerSeries.trunc 17 (seriesOfList qC1_p11) :=
  trunc_etaQuotientSeries_17_add0 (r := ![0, 11, 0, 0]) (target := qC1_p11)
    (by decide) thm6_hc1_p5 thm6_hc1_p6 (by decide)

private lemma thm6_hc1_p12 :
    PowerSeries.trunc 17 (ModularForm.etaQuotientSeries (etaExp d14Vec ![0, 12, 0, 0]) 14 0) =
      PowerSeries.trunc 17 (seriesOfList qC1_p12) :=
  trunc_etaQuotientSeries_17_add0 (r := ![0, 12, 0, 0]) (target := qC1_p12)
    (by decide) thm6_hc1_p6 thm6_hc1_p6 (by decide)

private lemma thm6_hc1_p13 :
    PowerSeries.trunc 17 (ModularForm.etaQuotientSeries (etaExp d14Vec ![0, 13, 0, 0]) 14 0) =
      PowerSeries.trunc 17 (seriesOfList qC1_p13) :=
  trunc_etaQuotientSeries_17_add0 (r := ![0, 13, 0, 0]) (target := qC1_p13)
    (by decide) thm6_hc1_p9 thm6_hc1_p4 (by decide)

private lemma thm6_hc2_m2 :
    PowerSeries.trunc 17 (ModularForm.etaQuotientSeries (etaExp d14Vec ![0, 0, -2, 0]) 14 0) =
      PowerSeries.trunc 17 (seriesOfList qC2_m2) :=
  trunc_etaQuotientSeries_17_sp ![0, 0, -2, 0] 0 qC2_m2 (by decide)

private lemma thm6_hc2_m1 :
    PowerSeries.trunc 17 (ModularForm.etaQuotientSeries (etaExp d14Vec ![0, 0, -1, 0]) 14 0) =
      PowerSeries.trunc 17 (seriesOfList qC2_m1) :=
  trunc_etaQuotientSeries_17_sp ![0, 0, -1, 0] 0 qC2_m1 (by decide)

private lemma thm6_hc2_p2 :
    PowerSeries.trunc 17 (ModularForm.etaQuotientSeries (etaExp d14Vec ![0, 0, 2, 0]) 14 0) =
      PowerSeries.trunc 17 (seriesOfList qC2_p2) :=
  trunc_etaQuotientSeries_17_sp ![0, 0, 2, 0] 0 qC2_p2 (by decide)

private lemma thm6_hc2_p3 :
    PowerSeries.trunc 17 (ModularForm.etaQuotientSeries (etaExp d14Vec ![0, 0, 3, 0]) 14 0) =
      PowerSeries.trunc 17 (seriesOfList qC2_p3) :=
  trunc_etaQuotientSeries_17_sp ![0, 0, 3, 0] 0 qC2_p3 (by decide)

private lemma thm6_hc2_p4 :
    PowerSeries.trunc 17 (ModularForm.etaQuotientSeries (etaExp d14Vec ![0, 0, 4, 0]) 14 0) =
      PowerSeries.trunc 17 (seriesOfList qC2_p4) :=
  trunc_etaQuotientSeries_17_add0 (r := ![0, 0, 4, 0]) (target := qC2_p4)
    (by decide) thm6_hc2_p2 thm6_hc2_p2 (by decide)

private lemma thm6_hc2_p6 :
    PowerSeries.trunc 17 (ModularForm.etaQuotientSeries (etaExp d14Vec ![0, 0, 6, 0]) 14 0) =
      PowerSeries.trunc 17 (seriesOfList qC2_p6) :=
  trunc_etaQuotientSeries_17_add0 (r := ![0, 0, 6, 0]) (target := qC2_p6)
    (by decide) thm6_hc2_p3 thm6_hc2_p3 (by decide)

private lemma thm6_hc2_p9 :
    PowerSeries.trunc 17 (ModularForm.etaQuotientSeries (etaExp d14Vec ![0, 0, 9, 0]) 14 0) =
      PowerSeries.trunc 17 (seriesOfList qC2_p9) :=
  trunc_etaQuotientSeries_17_add0 (r := ![0, 0, 9, 0]) (target := qC2_p9)
    (by decide) thm6_hc2_p6 thm6_hc2_p3 (by decide)

private lemma thm6_hc2_p13 :
    PowerSeries.trunc 17 (ModularForm.etaQuotientSeries (etaExp d14Vec ![0, 0, 13, 0]) 14 0) =
      PowerSeries.trunc 17 (seriesOfList qC2_p13) :=
  trunc_etaQuotientSeries_17_add0 (r := ![0, 0, 13, 0]) (target := qC2_p13)
    (by decide) thm6_hc2_p9 thm6_hc2_p4 (by decide)

private lemma thm6_hc3_m2 :
    PowerSeries.trunc 17 (ModularForm.etaQuotientSeries (etaExp d14Vec ![0, 0, 0, -2]) 14 0) =
      PowerSeries.trunc 17 (seriesOfList qC3_m2) :=
  trunc_etaQuotientSeries_17_sp ![0, 0, 0, -2] 0 qC3_m2 (by decide)

private lemma thm6_hc3_m1 :
    PowerSeries.trunc 17 (ModularForm.etaQuotientSeries (etaExp d14Vec ![0, 0, 0, -1]) 14 0) =
      PowerSeries.trunc 17 (seriesOfList qC3_m1) :=
  trunc_etaQuotientSeries_17_sp ![0, 0, 0, -1] 0 qC3_m1 (by decide)

private lemma thm6_hc3_p2 :
    PowerSeries.trunc 17 (ModularForm.etaQuotientSeries (etaExp d14Vec ![0, 0, 0, 2]) 14 0) =
      PowerSeries.trunc 17 (seriesOfList qC3_p2) :=
  trunc_etaQuotientSeries_17_sp ![0, 0, 0, 2] 0 qC3_p2 (by decide)

private lemma thm6_hc3_p3 :
    PowerSeries.trunc 17 (ModularForm.etaQuotientSeries (etaExp d14Vec ![0, 0, 0, 3]) 14 0) =
      PowerSeries.trunc 17 (seriesOfList qC3_p3) :=
  trunc_etaQuotientSeries_17_sp ![0, 0, 0, 3] 0 qC3_p3 (by decide)

private lemma thm6_hc3_m4 :
    PowerSeries.trunc 17 (ModularForm.etaQuotientSeries (etaExp d14Vec ![0, 0, 0, -4]) 14 0) =
      PowerSeries.trunc 17 (seriesOfList qC3_m4) :=
  trunc_etaQuotientSeries_17_add0 (r := ![0, 0, 0, -4]) (target := qC3_m4)
    (by decide) thm6_hc3_m2 thm6_hc3_m2 (by decide)

private lemma thm6_hc3_m5 :
    PowerSeries.trunc 17 (ModularForm.etaQuotientSeries (etaExp d14Vec ![0, 0, 0, -5]) 14 0) =
      PowerSeries.trunc 17 (seriesOfList qC3_m5) :=
  trunc_etaQuotientSeries_17_add0 (r := ![0, 0, 0, -5]) (target := qC3_m5)
    (by decide) thm6_hc3_m4 thm6_hc3_m1 (by decide)

private lemma thm6_hc3_p6 :
    PowerSeries.trunc 17 (ModularForm.etaQuotientSeries (etaExp d14Vec ![0, 0, 0, 6]) 14 0) =
      PowerSeries.trunc 17 (seriesOfList qC3_p6) :=
  trunc_etaQuotientSeries_17_add0 (r := ![0, 0, 0, 6]) (target := qC3_p6)
    (by decide) thm6_hc3_p3 thm6_hc3_p3 (by decide)

private lemma thm6_hc3_p9 :
    PowerSeries.trunc 17 (ModularForm.etaQuotientSeries (etaExp d14Vec ![0, 0, 0, 9]) 14 0) =
      PowerSeries.trunc 17 (seriesOfList qC3_p9) :=
  trunc_etaQuotientSeries_17_add0 (r := ![0, 0, 0, 9]) (target := qC3_p9)
    (by decide) thm6_hc3_p6 thm6_hc3_p3 (by decide)

private lemma thm6_htu1 :
    PowerSeries.trunc 17
        (ModularForm.etaQuotientSeries (etaExp d14Vec ![-5, 9, -5, 17]) 14 9) =
      PowerSeries.trunc 17 (seriesOfList qThm6U1_17) := by
  have hc2_m4 := trunc_etaQuotientSeries_17_add0 (r := ![0, 0, -4, 0]) (target := qC2_m4)
    (by decide) thm6_hc2_m2 thm6_hc2_m2 (by decide)
  have hc2_m5 := trunc_etaQuotientSeries_17_add0 (r := ![0, 0, -5, 0]) (target := qC2_m5)
    (by decide) hc2_m4 thm6_hc2_m1 (by decide)
  have hc3_p15 := trunc_etaQuotientSeries_17_add0 (r := ![0, 0, 0, 15]) (target := qC3_p15)
    (by decide) thm6_hc3_p9 thm6_hc3_p6 (by decide)
  have hc3_p17 := trunc_etaQuotientSeries_17_add0 (r := ![0, 0, 0, 17]) (target := qC3_p17)
    (by decide) hc3_p15 thm6_hc3_p2 (by decide)
  exact trunc_etaQuotientSeries_17_join4 9 qThm6U1_17
    thm6_hc0_m5 thm6_hc1_p9 hc2_m5 hc3_p17 (by decide)

private lemma thm6_htu2 :
    PowerSeries.trunc 17
        (ModularForm.etaQuotientSeries (etaExp d14Vec ![-6, 10, 2, 10]) 14 7) =
      PowerSeries.trunc 17 (seriesOfList qThm6U2_17) := by
  have hc1_p10 := trunc_etaQuotientSeries_17_add0 (r := ![0, 10, 0, 0]) (target := qC1_p10)
    (by decide) thm6_hc1_p5 thm6_hc1_p5 (by decide)
  have hc3_p8 := trunc_etaQuotientSeries_17_add0 (r := ![0, 0, 0, 8]) (target := qC3_p8)
    (by decide) thm6_hc3_p6 thm6_hc3_p2 (by decide)
  have hc3_p10 := trunc_etaQuotientSeries_17_add0 (r := ![0, 0, 0, 10]) (target := qC3_p10)
    (by decide) hc3_p8 thm6_hc3_p2 (by decide)
  exact trunc_etaQuotientSeries_17_join4 7 qThm6U2_17
    thm6_hc0_m6 hc1_p10 thm6_hc2_p2 hc3_p10 (by decide)

private lemma thm6_htu3 :
    PowerSeries.trunc 17
        (ModularForm.etaQuotientSeries (etaExp d14Vec ![-9, 17, -1, 9]) 14 6) =
      PowerSeries.trunc 17 (seriesOfList qThm6U3_17) := by
  have hc1_p17 := trunc_etaQuotientSeries_17_add0 (r := ![0, 17, 0, 0]) (target := qC1_p17)
    (by decide) thm6_hc1_p11 thm6_hc1_p6 (by decide)
  exact trunc_etaQuotientSeries_17_join4 6 qThm6U3_17
    thm6_hc0_m9 hc1_p17 thm6_hc2_m1 thm6_hc3_p9 (by decide)

private lemma thm6_htu4 :
    PowerSeries.trunc 17
        (ModularForm.etaQuotientSeries (etaExp d14Vec ![-7, 11, 9, 3]) 14 5) =
      PowerSeries.trunc 17 (seriesOfList qThm6U4_17) := by
  have hc0_m7 := trunc_etaQuotientSeries_17_add0 (r := ![-7, 0, 0, 0]) (target := qC0_m7)
    (by decide) thm6_hc0_m5 thm6_hc0_m2 (by decide)
  exact trunc_etaQuotientSeries_17_join4 5 qThm6U4_17
    hc0_m7 thm6_hc1_p11 thm6_hc2_p9 thm6_hc3_p3 (by decide)

private lemma thm6_htu5 :
    PowerSeries.trunc 17
        (ModularForm.etaQuotientSeries (etaExp d14Vec ![-10, 18, 6, 2]) 14 4) =
      PowerSeries.trunc 17 (seriesOfList qThm6U5_17) := by
  have hc0_m10 := trunc_etaQuotientSeries_17_add0 (r := ![-10, 0, 0, 0]) (target := qC0_m10)
    (by decide) thm6_hc0_m5 thm6_hc0_m5 (by decide)
  have hc1_p18 := trunc_etaQuotientSeries_17_add0 (r := ![0, 18, 0, 0]) (target := qC1_p18)
    (by decide) thm6_hc1_p12 thm6_hc1_p6 (by decide)
  exact trunc_etaQuotientSeries_17_join4 4 qThm6U5_17
    hc0_m10 hc1_p18 thm6_hc2_p6 thm6_hc3_p2 (by decide)

private lemma thm6_htu6 :
    PowerSeries.trunc 17
        (ModularForm.etaQuotientSeries (etaExp d14Vec ![-8, 12, 16, -4]) 14 3) =
      PowerSeries.trunc 17 (seriesOfList qThm6U6_17) := by
  have hc0_m8 := trunc_etaQuotientSeries_17_add0 (r := ![-8, 0, 0, 0]) (target := qC0_m8)
    (by decide) thm6_hc0_m5 thm6_hc0_m3 (by decide)
  have hc2_p16 := trunc_etaQuotientSeries_17_add0 (r := ![0, 0, 16, 0]) (target := qC2_p16)
    (by decide) thm6_hc2_p13 thm6_hc2_p3 (by decide)
  exact trunc_etaQuotientSeries_17_join4 3 qThm6U6_17
    hc0_m8 thm6_hc1_p12 hc2_p16 thm6_hc3_m4 (by decide)

private lemma thm6_htu7 :
    PowerSeries.trunc 17
        (ModularForm.etaQuotientSeries (etaExp d14Vec ![-11, 19, 13, -5]) 14 2) =
      PowerSeries.trunc 17 (seriesOfList qThm6U7_17) := by
  have hc0_m11 := trunc_etaQuotientSeries_17_add0 (r := ![-11, 0, 0, 0]) (target := qC0_m11)
    (by decide) thm6_hc0_m6 thm6_hc0_m5 (by decide)
  have hc1_p19 := trunc_etaQuotientSeries_17_add0 (r := ![0, 19, 0, 0]) (target := qC1_p19)
    (by decide) thm6_hc1_p13 thm6_hc1_p6 (by decide)
  exact trunc_etaQuotientSeries_17_join4 2 qThm6U7_17
    hc0_m11 hc1_p19 thm6_hc2_p13 thm6_hc3_m5 (by decide)

private lemma thm6_htu8 :
    PowerSeries.trunc 17
        (ModularForm.etaQuotientSeries (etaExp d14Vec ![-9, 13, 23, -11]) 14 1) =
      PowerSeries.trunc 17 (seriesOfList qThm6U8_17) := by
  have hc2_p20 := trunc_etaQuotientSeries_17_add0 (r := ![0, 0, 20, 0]) (target := qC2_p20)
    (by decide) (trunc_etaQuotientSeries_17_add0 (r := ![0, 0, 16, 0]) (target := qC2_p16)
      (by decide) thm6_hc2_p13 thm6_hc2_p3 (by decide)) thm6_hc2_p4 (by decide)
  have hc2_p23 := trunc_etaQuotientSeries_17_add0 (r := ![0, 0, 23, 0]) (target := qC2_p23)
    (by decide) hc2_p20 thm6_hc2_p3 (by decide)
  have hc3_m6 := trunc_etaQuotientSeries_17_add0 (r := ![0, 0, 0, -6]) (target := qC3_m6)
    (by decide) thm6_hc3_m4 thm6_hc3_m2 (by decide)
  have hc3_m11 := trunc_etaQuotientSeries_17_add0 (r := ![0, 0, 0, -11]) (target := qC3_m11)
    (by decide) thm6_hc3_m5 hc3_m6 (by decide)
  exact trunc_etaQuotientSeries_17_join4 1 qThm6U8_17
    thm6_hc0_m9 thm6_hc1_p13 hc2_p23 hc3_m11 (by decide)

private lemma dissect_seven_two_seqA_int :
    PowerSeries.dissect 7 2
        (PowerSeries.invOfUnit (PowerSeries.pentagonalSeries ℤ ^ 3) 1 *
          PowerSeries.expand 2 (by decide) (PowerSeries.pentagonalSeries ℤ) ^ 2) *
        (PowerSeries.pentagonalSeries ℤ ^ 26 *
          PowerSeries.expand 7 (by decide) (PowerSeries.pentagonalSeries ℤ) ^ 7 *
          PowerSeries.expand 14 (by decide) (PowerSeries.pentagonalSeries ℤ) ^ 10) =
      7 *
        (1024 * PowerSeries.X ^ 8 * PowerSeries.pentagonalSeries ℤ ^ 6 *
            PowerSeries.expand 2 (by decide) (PowerSeries.pentagonalSeries ℤ) ^ 8 *
            PowerSeries.expand 14 (by decide) (PowerSeries.pentagonalSeries ℤ) ^ 28 +
          1344 * PowerSeries.X ^ 6 * PowerSeries.pentagonalSeries ℤ ^ 5 *
            PowerSeries.expand 2 (by decide) (PowerSeries.pentagonalSeries ℤ) ^ 9 *
            PowerSeries.expand 7 (by decide) (PowerSeries.pentagonalSeries ℤ) ^ 7 *
            PowerSeries.expand 14 (by decide) (PowerSeries.pentagonalSeries ℤ) ^ 21 -
          1024 * PowerSeries.X ^ 5 * PowerSeries.pentagonalSeries ℤ ^ 2 *
            PowerSeries.expand 2 (by decide) (PowerSeries.pentagonalSeries ℤ) ^ 16 *
            PowerSeries.expand 7 (by decide) (PowerSeries.pentagonalSeries ℤ) ^ 4 *
            PowerSeries.expand 14 (by decide) (PowerSeries.pentagonalSeries ℤ) ^ 20 +
          72 * PowerSeries.X ^ 4 * PowerSeries.pentagonalSeries ℤ ^ 4 *
            PowerSeries.expand 2 (by decide) (PowerSeries.pentagonalSeries ℤ) ^ 10 *
            PowerSeries.expand 7 (by decide) (PowerSeries.pentagonalSeries ℤ) ^ 14 *
            PowerSeries.expand 14 (by decide) (PowerSeries.pentagonalSeries ℤ) ^ 14 -
          320 * PowerSeries.X ^ 3 * PowerSeries.pentagonalSeries ℤ *
            PowerSeries.expand 2 (by decide) (PowerSeries.pentagonalSeries ℤ) ^ 17 *
            PowerSeries.expand 7 (by decide) (PowerSeries.pentagonalSeries ℤ) ^ 11 *
            PowerSeries.expand 14 (by decide) (PowerSeries.pentagonalSeries ℤ) ^ 13 -
          40 * PowerSeries.X ^ 2 * PowerSeries.pentagonalSeries ℤ ^ 3 *
            PowerSeries.expand 2 (by decide) (PowerSeries.pentagonalSeries ℤ) ^ 11 *
            PowerSeries.expand 7 (by decide) (PowerSeries.pentagonalSeries ℤ) ^ 21 *
            PowerSeries.expand 14 (by decide) (PowerSeries.pentagonalSeries ℤ) ^ 7 +
          56 * PowerSeries.X *
            PowerSeries.expand 2 (by decide) (PowerSeries.pentagonalSeries ℤ) ^ 18 *
            PowerSeries.expand 7 (by decide) (PowerSeries.pentagonalSeries ℤ) ^ 18 *
            PowerSeries.expand 14 (by decide) (PowerSeries.pentagonalSeries ℤ) ^ 6 +
          PowerSeries.pentagonalSeries ℤ ^ 2 *
            PowerSeries.expand 2 (by decide) (PowerSeries.pentagonalSeries ℤ) ^ 12 *
            PowerSeries.expand 7 (by decide) (PowerSeries.pentagonalSeries ℤ) ^ 28) := by
  let r₁ : Fin 4 → ℤ := ![-3, 2, 13, 2]
  let r₂ : Fin 4 → ℤ := ![2, -1, 2, -1]
  let u₁ : Fin 4 → ℤ := ![-5, 9, -5, 17]
  let u₂ : Fin 4 → ℤ := ![-6, 10, 2, 10]
  let u₃ : Fin 4 → ℤ := ![-9, 17, -1, 9]
  let u₄ : Fin 4 → ℤ := ![-7, 11, 9, 3]
  let u₅ : Fin 4 → ℤ := ![-10, 18, 6, 2]
  let u₆ : Fin 4 → ℤ := ![-8, 12, 16, -4]
  let u₇ : Fin 4 → ℤ := ![-11, 19, 13, -5]
  let u₈ : Fin 4 → ℤ := ![-9, 13, 23, -11]
  let lhsForm := etaQuotU7MulFormGamma0_14 r₁ r₂ 7 1
    (newman14 (by decide) (by decide) (by decide))
    (newman14 (by decide) (by decide) (by decide))
    1 2 one_ne_zero (by decide) (by decide) (by decide)
    (disc14 (by decide)) (disc14 (by decide)) (lig14 (by decide)) (lig14 (by decide))
  let g₁ := etaQuotFormGamma0_14 u₁ 8 (newman14 (by decide) (by decide) (by decide))
    ⟨14, disc14 (by decide)⟩ (lig14 (by decide))
  let g₂ := etaQuotFormGamma0_14 u₂ 8 (newman14 (by decide) (by decide) (by decide))
    ⟨1, disc14 (by decide)⟩ (lig14 (by decide))
  let g₃ := etaQuotFormGamma0_14 u₃ 8 (newman14 (by decide) (by decide) (by decide))
    ⟨14, disc14 (by decide)⟩ (lig14 (by decide))
  let g₄ := etaQuotFormGamma0_14 u₄ 8 (newman14 (by decide) (by decide) (by decide))
    ⟨14, disc14 (by decide)⟩ (lig14 (by decide))
  let g₅ := etaQuotFormGamma0_14 u₅ 8 (newman14 (by decide) (by decide) (by decide))
    ⟨1, disc14 (by decide)⟩ (lig14 (by decide))
  let g₆ := etaQuotFormGamma0_14 u₆ 8 (newman14 (by decide) (by decide) (by decide))
    ⟨1, disc14 (by decide)⟩ (lig14 (by decide))
  let g₇ := etaQuotFormGamma0_14 u₇ 8 (newman14 (by decide) (by decide) (by decide))
    ⟨14, disc14 (by decide)⟩ (lig14 (by decide))
  let g₈ := etaQuotFormGamma0_14 u₈ 8 (newman14 (by decide) (by decide) (by decide))
    ⟨14, disc14 (by decide)⟩ (lig14 (by decide))
  let rhsForm : ModularForm ((Gamma0 14).map (mapGL ℝ)) 8 :=
    (7168 : ℤ) • g₁ + (9408 : ℤ) • g₂ + (-7168 : ℤ) • g₃ + (504 : ℤ) • g₄ +
      (-2240 : ℤ) • g₅ + (-280 : ℤ) • g₆ + (392 : ℤ) • g₇ + (7 : ℤ) • g₈
  have h1mem : (1 : ℝ) ∈ ((Gamma0 14).map (mapGL ℝ)).strictPeriods := by
    rw [Subgroup.strictPeriods_eq_zmultiples_one_of_T_mem (T_mem_Gamma0 14)]
    exact AddSubgroup.mem_zmultiples 1
  have hw1 : ((Gamma0 14).map (mapGL ℝ)).strictWidthInfty = 1 :=
    Subgroup.strictWidthInfty_eq_one_of_T_mem (T_mem_Gamma0 14)
  have hqL : qExpansion 1 lhsForm = PowerSeries.map (Int.castRingHom ℂ)
      (PowerSeries.dissect 7 0 (ModularForm.etaQuotientSeries (etaExp d14Vec r₁) 14 5) *
        ModularForm.etaQuotientSeries (etaExp d14Vec r₂) 14 0) :=
    etaQuotU7Mul_qExpansion_intCast r₁ r₂ 7 1
      (newman14 (by decide) (by decide) (by decide))
      (newman14 (by decide) (by decide) (by decide))
      1 2 one_ne_zero (by decide) (by decide) (by decide)
      (disc14 (by decide)) (disc14 (by decide)) (lig14 (by decide)) (lig14 (by decide))
      5 0 (sumMul14 (by decide)) (sumMul14 (by decide))
  let rhsSeries : ℤ⟦X⟧ :=
    ((7168 : ℤ) : ℤ⟦X⟧) * ModularForm.etaQuotientSeries (etaExp d14Vec u₁) 14 9 +
    ((9408 : ℤ) : ℤ⟦X⟧) * ModularForm.etaQuotientSeries (etaExp d14Vec u₂) 14 7 +
    ((-7168 : ℤ) : ℤ⟦X⟧) * ModularForm.etaQuotientSeries (etaExp d14Vec u₃) 14 6 +
    ((504 : ℤ) : ℤ⟦X⟧) * ModularForm.etaQuotientSeries (etaExp d14Vec u₄) 14 5 +
    ((-2240 : ℤ) : ℤ⟦X⟧) * ModularForm.etaQuotientSeries (etaExp d14Vec u₅) 14 4 +
    ((-280 : ℤ) : ℤ⟦X⟧) * ModularForm.etaQuotientSeries (etaExp d14Vec u₆) 14 3 +
    ((392 : ℤ) : ℤ⟦X⟧) * ModularForm.etaQuotientSeries (etaExp d14Vec u₇) 14 2 +
    ((7 : ℤ) : ℤ⟦X⟧) * ModularForm.etaQuotientSeries (etaExp d14Vec u₈) 14 1
  have hqR : qExpansion 1 rhsForm = PowerSeries.map (Int.castRingHom ℂ) rhsSeries := by
    have hg1 : qExpansion 1 g₁ = PowerSeries.map (Int.castRingHom ℂ)
        (ModularForm.etaQuotientSeries (etaExp d14Vec u₁) 14 9) :=
      etaQuot_qExpansion_intCast (etaExp d14Vec u₁) 14 9 (sumMul14 (by decide)) 8 g₁ rfl
    have hg2 : qExpansion 1 g₂ = PowerSeries.map (Int.castRingHom ℂ)
        (ModularForm.etaQuotientSeries (etaExp d14Vec u₂) 14 7) :=
      etaQuot_qExpansion_intCast (etaExp d14Vec u₂) 14 7 (sumMul14 (by decide)) 8 g₂ rfl
    have hg3 : qExpansion 1 g₃ = PowerSeries.map (Int.castRingHom ℂ)
        (ModularForm.etaQuotientSeries (etaExp d14Vec u₃) 14 6) :=
      etaQuot_qExpansion_intCast (etaExp d14Vec u₃) 14 6 (sumMul14 (by decide)) 8 g₃ rfl
    have hg4 : qExpansion 1 g₄ = PowerSeries.map (Int.castRingHom ℂ)
        (ModularForm.etaQuotientSeries (etaExp d14Vec u₄) 14 5) :=
      etaQuot_qExpansion_intCast (etaExp d14Vec u₄) 14 5 (sumMul14 (by decide)) 8 g₄ rfl
    have hg5 : qExpansion 1 g₅ = PowerSeries.map (Int.castRingHom ℂ)
        (ModularForm.etaQuotientSeries (etaExp d14Vec u₅) 14 4) :=
      etaQuot_qExpansion_intCast (etaExp d14Vec u₅) 14 4 (sumMul14 (by decide)) 8 g₅ rfl
    have hg6 : qExpansion 1 g₆ = PowerSeries.map (Int.castRingHom ℂ)
        (ModularForm.etaQuotientSeries (etaExp d14Vec u₆) 14 3) :=
      etaQuot_qExpansion_intCast (etaExp d14Vec u₆) 14 3 (sumMul14 (by decide)) 8 g₆ rfl
    have hg7 : qExpansion 1 g₇ = PowerSeries.map (Int.castRingHom ℂ)
        (ModularForm.etaQuotientSeries (etaExp d14Vec u₇) 14 2) :=
      etaQuot_qExpansion_intCast (etaExp d14Vec u₇) 14 2 (sumMul14 (by decide)) 8 g₇ rfl
    have hg8 : qExpansion 1 g₈ = PowerSeries.map (Int.castRingHom ℂ)
        (ModularForm.etaQuotientSeries (etaExp d14Vec u₈) 14 1) :=
      etaQuot_qExpansion_intCast (etaExp d14Vec u₈) 14 1 (sumMul14 (by decide)) 8 g₈ rfl
    dsimp only [rhsForm, rhsSeries]
    rw [FunLike.coe_add, ModularForm.qExpansion_add one_pos h1mem _ ((7 : ℤ) • g₈),
      FunLike.coe_add, ModularForm.qExpansion_add one_pos h1mem _ ((392 : ℤ) • g₇),
      FunLike.coe_add, ModularForm.qExpansion_add one_pos h1mem _ ((-280 : ℤ) • g₆),
      FunLike.coe_add, ModularForm.qExpansion_add one_pos h1mem _ ((-2240 : ℤ) • g₅),
      FunLike.coe_add, ModularForm.qExpansion_add one_pos h1mem _ ((504 : ℤ) • g₄),
      FunLike.coe_add, ModularForm.qExpansion_add one_pos h1mem _ ((-7168 : ℤ) • g₃),
      FunLike.coe_add, ModularForm.qExpansion_add one_pos h1mem _ ((9408 : ℤ) • g₂),
      ModularForm.qExpansion_zsmul one_pos h1mem 7168 g₁,
      ModularForm.qExpansion_zsmul one_pos h1mem 9408 g₂,
      ModularForm.qExpansion_zsmul one_pos h1mem (-7168) g₃,
      ModularForm.qExpansion_zsmul one_pos h1mem 504 g₄,
      ModularForm.qExpansion_zsmul one_pos h1mem (-2240) g₅,
      ModularForm.qExpansion_zsmul one_pos h1mem (-280) g₆,
      ModularForm.qExpansion_zsmul one_pos h1mem 392 g₇,
      ModularForm.qExpansion_zsmul one_pos h1mem 7 g₈,
      hg1, hg2, hg3, hg4, hg5, hg6, hg7, hg8]
    simp only [← map_zsmul (PowerSeries.map (Int.castRingHom ℂ)), zsmul_eq_mul, map_add]
  let f₁ := PowerSeries.pentagonalSeries ℤ
  let f₂ := PowerSeries.expand 2 (by decide) (PowerSeries.pentagonalSeries ℤ)
  let f₇ := PowerSeries.expand 7 (by decide) (PowerSeries.pentagonalSeries ℤ)
  let f₁₄ := PowerSeries.expand 14 (by decide) (PowerSeries.pentagonalSeries ℤ)
  have ht_r2 := trunc_etaQuotientSeries_17_sp r₂ 0 qR2_17 (by decide)
  have htL := trunc_mul_eq_lMul
    (trunc_dissect_eq_lDissect (B := 17) (m := 7) (r := 0) (by decide) thm6_ht_r1) ht_r2
  have htR : PowerSeries.trunc 17 rhsSeries = PowerSeries.trunc 17
      (seriesOfList
        (lAdd 17
          (lAdd 17
            (lAdd 17
              (lAdd 17
                (lAdd 17
                  (lAdd 17
                    (lAdd 17 (lSmul 17 7168 qThm6U1_17) (lSmul 17 9408 qThm6U2_17))
                    (lSmul 17 (-7168) qThm6U3_17))
                  (lSmul 17 504 qThm6U4_17))
                (lSmul 17 (-2240) qThm6U5_17))
              (lSmul 17 (-280) qThm6U6_17))
            (lSmul 17 392 qThm6U7_17))
          (lSmul 17 7 qThm6U8_17))) :=
    trunc_add_eq_lAdd
      (trunc_add_eq_lAdd
        (trunc_add_eq_lAdd
          (trunc_add_eq_lAdd
            (trunc_add_eq_lAdd
              (trunc_add_eq_lAdd
                (trunc_add_eq_lAdd
                  (trunc_smul_eq_lSmul 7168 thm6_htu1) (trunc_smul_eq_lSmul 9408 thm6_htu2))
                (trunc_smul_eq_lSmul (-7168) thm6_htu3))
              (trunc_smul_eq_lSmul 504 thm6_htu4))
            (trunc_smul_eq_lSmul (-2240) thm6_htu5))
          (trunc_smul_eq_lSmul (-280) thm6_htu6))
        (trunc_smul_eq_lSmul 392 thm6_htu7))
      (trunc_smul_eq_lSmul 7 thm6_htu8)
  have htrunc : PowerSeries.trunc 17
        (PowerSeries.dissect 7 0 (ModularForm.etaQuotientSeries (etaExp d14Vec r₁) 14 5) *
          ModularForm.etaQuotientSeries (etaExp d14Vec r₂) 14 0) =
      PowerSeries.trunc 17 rhsSeries := by
    rw [htL, htR]
    exact congrArg (PowerSeries.trunc 17 ∘ seriesOfList) (by decide)
  have hB : ((8 : ℤ) * (Gamma0 14).index).toNat / 12 < 17 := by
    rw [index_Gamma0_14]; decide
  have hmain := eq_of_qExpansion_intCast_trunc_SL2Z hw1 lhsForm rhsForm hqL hqR h1mem 17 hB htrunc
  rw [etaQuotientSeries_eq_X_pow_mul _ 14 5, dissect_seven_zero_X_pow_five_mul] at hmain
  have hX : PowerSeries.X *
        (PowerSeries.dissect 7 2 (ModularForm.etaQuotientSeries (etaExp d14Vec r₁) 14 0) *
          ModularForm.etaQuotientSeries (etaExp d14Vec r₂) 14 0) =
      PowerSeries.X *
        (7 *
          (1024 * PowerSeries.X ^ 8 * ModularForm.etaQuotientSeries (etaExp d14Vec u₁) 14 0 +
            1344 * PowerSeries.X ^ 6 * ModularForm.etaQuotientSeries (etaExp d14Vec u₂) 14 0 -
            1024 * PowerSeries.X ^ 5 * ModularForm.etaQuotientSeries (etaExp d14Vec u₃) 14 0 +
            72 * PowerSeries.X ^ 4 * ModularForm.etaQuotientSeries (etaExp d14Vec u₄) 14 0 -
            320 * PowerSeries.X ^ 3 * ModularForm.etaQuotientSeries (etaExp d14Vec u₅) 14 0 -
            40 * PowerSeries.X ^ 2 * ModularForm.etaQuotientSeries (etaExp d14Vec u₆) 14 0 +
            56 * PowerSeries.X * ModularForm.etaQuotientSeries (etaExp d14Vec u₇) 14 0 +
            ModularForm.etaQuotientSeries (etaExp d14Vec u₈) 14 0)) := by
    dsimp only [rhsSeries] at hmain
    calc PowerSeries.X *
          (PowerSeries.dissect 7 2 (ModularForm.etaQuotientSeries (etaExp d14Vec r₁) 14 0) *
            ModularForm.etaQuotientSeries (etaExp d14Vec r₂) 14 0)
        = PowerSeries.X *
            PowerSeries.dissect 7 2 (ModularForm.etaQuotientSeries (etaExp d14Vec r₁) 14 0) *
            ModularForm.etaQuotientSeries (etaExp d14Vec r₂) 14 0 := (mul_assoc ..).symm
      _ = rhsSeries := hmain
      _ = _ := by
        dsimp only [rhsSeries]
        rw [etaQuotientSeries_eq_X_pow_mul (etaExp d14Vec u₁) 14 9,
          etaQuotientSeries_eq_X_pow_mul (etaExp d14Vec u₂) 14 7,
          etaQuotientSeries_eq_X_pow_mul (etaExp d14Vec u₃) 14 6,
          etaQuotientSeries_eq_X_pow_mul (etaExp d14Vec u₄) 14 5,
          etaQuotientSeries_eq_X_pow_mul (etaExp d14Vec u₅) 14 4,
          etaQuotientSeries_eq_X_pow_mul (etaExp d14Vec u₆) 14 3,
          etaQuotientSeries_eq_X_pow_mul (etaExp d14Vec u₇) 14 2,
          etaQuotientSeries_eq_X_pow_mul (etaExp d14Vec u₈) 14 1]
        simp only [show ((7168 : ℤ) : ℤ⟦X⟧) = 7168 from Int.cast_ofNat 7168,
          show ((9408 : ℤ) : ℤ⟦X⟧) = 9408 from Int.cast_ofNat 9408,
          show ((-7168 : ℤ) : ℤ⟦X⟧) = -7168 by norm_num,
          show ((504 : ℤ) : ℤ⟦X⟧) = 504 from Int.cast_ofNat 504,
          show ((-2240 : ℤ) : ℤ⟦X⟧) = -2240 by norm_num,
          show ((-280 : ℤ) : ℤ⟦X⟧) = -280 by norm_num,
          show ((392 : ℤ) : ℤ⟦X⟧) = 392 from Int.cast_ofNat 392,
          show ((7 : ℤ) : ℤ⟦X⟧) = 7 from Int.cast_ofNat 7,
          show (PowerSeries.X : ℤ⟦X⟧) ^ 9 = PowerSeries.X * PowerSeries.X ^ 8 by ring,
          show (PowerSeries.X : ℤ⟦X⟧) ^ 7 = PowerSeries.X * PowerSeries.X ^ 6 by ring,
          show (PowerSeries.X : ℤ⟦X⟧) ^ 6 = PowerSeries.X * PowerSeries.X ^ 5 by ring,
          show (PowerSeries.X : ℤ⟦X⟧) ^ 5 = PowerSeries.X * PowerSeries.X ^ 4 by ring,
          show (PowerSeries.X : ℤ⟦X⟧) ^ 4 = PowerSeries.X * PowerSeries.X ^ 3 by ring,
          show (PowerSeries.X : ℤ⟦X⟧) ^ 3 = PowerSeries.X * PowerSeries.X ^ 2 by ring,
          show (PowerSeries.X : ℤ⟦X⟧) ^ 2 = PowerSeries.X * PowerSeries.X by ring,
          pow_one]
        ring
  have hcan := X_mul_left_cancel hX
  have hf₁_unit : IsUnit (f₁ ^ 3) := (PowerSeries.isUnit_pentagonalSeries ℤ).pow 3
  have hsplit : ModularForm.etaQuotientSeries (etaExp d14Vec r₁) 14 0 =
      (PowerSeries.invOfUnit (f₁ ^ 3) 1 * f₂ ^ 2) *
        PowerSeries.expand 7 (by decide) (f₁ ^ 13 * f₂ ^ 2) := by
    refine hf₁_unit.mul_right_cancel ?_
    have hLHS : ModularForm.etaQuotientSeries (etaExp d14Vec r₁) 14 0 * f₁ ^ 3 =
        f₂ ^ 2 * f₇ ^ 13 * f₁₄ ^ 2 := by
      have hf1 : f₁ ^ 3 =
          ModularForm.etaQuotientSeries
            (etaExp d14Vec ![((3 : ℕ) : ℤ), ((0 : ℕ) : ℤ), ((0 : ℕ) : ℤ), ((0 : ℕ) : ℤ)])
            14 0 := by
        rw [etaQuotientSeries_d14_nonneg]; simp [f₁]
      rw [hf1, ← etaQuotientSeries_add, ← etaExp_add, zero_add,
        show r₁ + ![((3 : ℕ) : ℤ), ((0 : ℕ) : ℤ), ((0 : ℕ) : ℤ), ((0 : ℕ) : ℤ)] =
          ![((0 : ℕ) : ℤ), ((2 : ℕ) : ℤ), ((13 : ℕ) : ℤ), ((2 : ℕ) : ℤ)] by decide,
        etaQuotientSeries_d14_nonneg]
      ring
    have hf1cc : PowerSeries.constantCoeff (f₁ ^ 3) = 1 := by
      rw [map_pow, PowerSeries.constantCoeff_pentagonalSeries, one_pow]
    have hRHS : (PowerSeries.invOfUnit (f₁ ^ 3) 1 * f₂ ^ 2) *
          PowerSeries.expand 7 (by decide) (f₁ ^ 13 * f₂ ^ 2) * f₁ ^ 3 =
        f₂ ^ 2 * f₇ ^ 13 * f₁₄ ^ 2 := by
      rw [mul_right_comm _ (PowerSeries.expand 7 (by decide) (f₁ ^ 13 * f₂ ^ 2)) (f₁ ^ 3),
        mul_right_comm (PowerSeries.invOfUnit (f₁ ^ 3) 1) (f₂ ^ 2) (f₁ ^ 3),
        PowerSeries.invOfUnit_mul _ 1 hf1cc, one_mul, map_mul, map_pow, map_pow,
        ← PowerSeries.expand_mul]
      change f₂ ^ 2 * (f₇ ^ 13 * f₁₄ ^ 2) = _; ring
    exact hLHS.trans hRHS.symm
  rw [hsplit, PowerSeries.dissect_mul_expand (by decide) (by decide)] at hcan
  let w : Fin 4 → ℤ := ![11, -1, 5, 11]
  have hmul := congrArg
    (· * ModularForm.etaQuotientSeries (etaExp d14Vec w) 14 0) hcan
  have hmL : PowerSeries.dissect 7 2 (PowerSeries.invOfUnit (f₁ ^ 3) 1 * f₂ ^ 2) *
        (f₁ ^ 13 * f₂ ^ 2) * ModularForm.etaQuotientSeries (etaExp d14Vec r₂) 14 0 *
        ModularForm.etaQuotientSeries (etaExp d14Vec w) 14 0 =
      PowerSeries.dissect 7 2 (PowerSeries.invOfUnit (f₁ ^ 3) 1 * f₂ ^ 2) *
        (f₁ ^ 26 * f₇ ^ 7 * f₁₄ ^ 10) := by
    have hf13 : f₁ ^ 13 * f₂ ^ 2 =
        ModularForm.etaQuotientSeries
          (etaExp d14Vec ![((13 : ℕ) : ℤ), ((2 : ℕ) : ℤ), ((0 : ℕ) : ℤ), ((0 : ℕ) : ℤ)])
          14 0 := by
      rw [etaQuotientSeries_d14_nonneg]; simp [f₁, f₂]
    have hprod : ModularForm.etaQuotientSeries
          (etaExp d14Vec ![((13 : ℕ) : ℤ), ((2 : ℕ) : ℤ), ((0 : ℕ) : ℤ), ((0 : ℕ) : ℤ)]) 14 0 *
        ModularForm.etaQuotientSeries (etaExp d14Vec r₂) 14 0 *
        ModularForm.etaQuotientSeries (etaExp d14Vec w) 14 0 =
        f₁ ^ 26 * f₇ ^ 7 * f₁₄ ^ 10 := by
      rw [← etaQuotientSeries_add, ← etaExp_add, zero_add,
        ← etaQuotientSeries_add, ← etaExp_add, zero_add,
        show (![((13 : ℕ) : ℤ), ((2 : ℕ) : ℤ), ((0 : ℕ) : ℤ), ((0 : ℕ) : ℤ)] + r₂) + w =
          ![((26 : ℕ) : ℤ), ((0 : ℕ) : ℤ), ((7 : ℕ) : ℤ), ((10 : ℕ) : ℤ)] by decide,
        etaQuotientSeries_d14_nonneg]
      simp [f₁, f₇, f₁₄]
    calc PowerSeries.dissect 7 2 (PowerSeries.invOfUnit (f₁ ^ 3) 1 * f₂ ^ 2) *
          (f₁ ^ 13 * f₂ ^ 2) * ModularForm.etaQuotientSeries (etaExp d14Vec r₂) 14 0 *
          ModularForm.etaQuotientSeries (etaExp d14Vec w) 14 0
        = PowerSeries.dissect 7 2 (PowerSeries.invOfUnit (f₁ ^ 3) 1 * f₂ ^ 2) *
            (ModularForm.etaQuotientSeries
              (etaExp d14Vec ![((13 : ℕ) : ℤ), ((2 : ℕ) : ℤ), ((0 : ℕ) : ℤ), ((0 : ℕ) : ℤ)])
              14 0 *
              ModularForm.etaQuotientSeries (etaExp d14Vec r₂) 14 0 *
              ModularForm.etaQuotientSeries (etaExp d14Vec w) 14 0) := by
          rw [← hf13]; ring
      _ = PowerSeries.dissect 7 2 (PowerSeries.invOfUnit (f₁ ^ 3) 1 * f₂ ^ 2) *
            (f₁ ^ 26 * f₇ ^ 7 * f₁₄ ^ 10) := by rw [hprod]
  have hw_term : ∀ (c : ℤ⟦X⟧) (s : ℕ) (u : Fin 4 → ℤ) (a b k e : ℕ),
      u + w = ![(a : ℤ), (b : ℤ), (k : ℤ), (e : ℤ)] →
      c * PowerSeries.X ^ s * ModularForm.etaQuotientSeries (etaExp d14Vec u) 14 0 *
        ModularForm.etaQuotientSeries (etaExp d14Vec w) 14 0 =
        c * PowerSeries.X ^ s * f₁ ^ a * f₂ ^ b * f₇ ^ k * f₁₄ ^ e := by
    intro c s u a b k e hu
    rw [mul_assoc (c * PowerSeries.X ^ s), ← etaQuotientSeries_add, ← etaExp_add, zero_add, hu,
      etaQuotientSeries_d14_nonneg]
    dsimp only [f₁, f₂, f₇, f₁₄]; ring
  have hw8 : ModularForm.etaQuotientSeries (etaExp d14Vec u₈) 14 0 *
        ModularForm.etaQuotientSeries (etaExp d14Vec w) 14 0 =
      f₁ ^ 2 * f₂ ^ 12 * f₇ ^ 28 := by
    rw [← etaQuotientSeries_add, ← etaExp_add, zero_add,
      show u₈ + w = ![((2 : ℕ) : ℤ), ((12 : ℕ) : ℤ), ((28 : ℕ) : ℤ), ((0 : ℕ) : ℤ)] by decide,
      etaQuotientSeries_d14_nonneg]
    simp only [pow_zero, mul_one]; rfl
  have hw7 : 56 * PowerSeries.X * ModularForm.etaQuotientSeries (etaExp d14Vec u₇) 14 0 *
        ModularForm.etaQuotientSeries (etaExp d14Vec w) 14 0 =
      56 * PowerSeries.X * f₂ ^ 18 * f₇ ^ 18 * f₁₄ ^ 6 := by
    simpa only [pow_zero, pow_one, mul_one, one_mul] using hw_term 56 1 u₇ 0 18 18 6 (by decide)
  have hmR : 7 *
        (1024 * PowerSeries.X ^ 8 * ModularForm.etaQuotientSeries (etaExp d14Vec u₁) 14 0 +
          1344 * PowerSeries.X ^ 6 * ModularForm.etaQuotientSeries (etaExp d14Vec u₂) 14 0 -
          1024 * PowerSeries.X ^ 5 * ModularForm.etaQuotientSeries (etaExp d14Vec u₃) 14 0 +
          72 * PowerSeries.X ^ 4 * ModularForm.etaQuotientSeries (etaExp d14Vec u₄) 14 0 -
          320 * PowerSeries.X ^ 3 * ModularForm.etaQuotientSeries (etaExp d14Vec u₅) 14 0 -
          40 * PowerSeries.X ^ 2 * ModularForm.etaQuotientSeries (etaExp d14Vec u₆) 14 0 +
          56 * PowerSeries.X * ModularForm.etaQuotientSeries (etaExp d14Vec u₇) 14 0 +
          ModularForm.etaQuotientSeries (etaExp d14Vec u₈) 14 0) *
        ModularForm.etaQuotientSeries (etaExp d14Vec w) 14 0 =
      7 *
        (1024 * PowerSeries.X ^ 8 * f₁ ^ 6 * f₂ ^ 8 * f₁₄ ^ 28 +
          1344 * PowerSeries.X ^ 6 * f₁ ^ 5 * f₂ ^ 9 * f₇ ^ 7 * f₁₄ ^ 21 -
          1024 * PowerSeries.X ^ 5 * f₁ ^ 2 * f₂ ^ 16 * f₇ ^ 4 * f₁₄ ^ 20 +
          72 * PowerSeries.X ^ 4 * f₁ ^ 4 * f₂ ^ 10 * f₇ ^ 14 * f₁₄ ^ 14 -
          320 * PowerSeries.X ^ 3 * f₁ * f₂ ^ 17 * f₇ ^ 11 * f₁₄ ^ 13 -
          40 * PowerSeries.X ^ 2 * f₁ ^ 3 * f₂ ^ 11 * f₇ ^ 21 * f₁₄ ^ 7 +
          56 * PowerSeries.X * f₂ ^ 18 * f₇ ^ 18 * f₁₄ ^ 6 +
          f₁ ^ 2 * f₂ ^ 12 * f₇ ^ 28) := by
    rw [mul_assoc (7 : ℤ⟦X⟧), add_mul, add_mul, sub_mul, sub_mul, add_mul, sub_mul, add_mul,
      hw_term 1024 8 u₁ 6 8 0 28 (by decide), hw_term 1344 6 u₂ 5 9 7 21 (by decide),
      hw_term 1024 5 u₃ 2 16 4 20 (by decide), hw_term 72 4 u₄ 4 10 14 14 (by decide),
      hw_term 320 3 u₅ 1 17 11 13 (by decide), hw_term 40 2 u₆ 3 11 21 7 (by decide),
      hw7, hw8]
    simp only [pow_zero, pow_one, mul_one]
  rw [hmL, hmR] at hmul
  exact hmul

/-- Cleared-denominator formal generating-function identity for $a(7n+2)$ (`Theorem 6` of
`arXiv:2505.19991` / `main.tex` lines 267--277) in `R⟦X⟧`. -/
theorem dissect_seven_two_seqA (R : Type*) [CommRing R] :
    PowerSeries.dissect 7 2
        (PowerSeries.invOfUnit (PowerSeries.pentagonalSeries R ^ 3) 1 *
          PowerSeries.expand 2 (by decide) (PowerSeries.pentagonalSeries R) ^ 2) *
        (PowerSeries.pentagonalSeries R ^ 26 *
          PowerSeries.expand 7 (by decide) (PowerSeries.pentagonalSeries R) ^ 7 *
          PowerSeries.expand 14 (by decide) (PowerSeries.pentagonalSeries R) ^ 10) =
      7 *
        (1024 * PowerSeries.X ^ 8 * PowerSeries.pentagonalSeries R ^ 6 *
            PowerSeries.expand 2 (by decide) (PowerSeries.pentagonalSeries R) ^ 8 *
            PowerSeries.expand 14 (by decide) (PowerSeries.pentagonalSeries R) ^ 28 +
          1344 * PowerSeries.X ^ 6 * PowerSeries.pentagonalSeries R ^ 5 *
            PowerSeries.expand 2 (by decide) (PowerSeries.pentagonalSeries R) ^ 9 *
            PowerSeries.expand 7 (by decide) (PowerSeries.pentagonalSeries R) ^ 7 *
            PowerSeries.expand 14 (by decide) (PowerSeries.pentagonalSeries R) ^ 21 -
          1024 * PowerSeries.X ^ 5 * PowerSeries.pentagonalSeries R ^ 2 *
            PowerSeries.expand 2 (by decide) (PowerSeries.pentagonalSeries R) ^ 16 *
            PowerSeries.expand 7 (by decide) (PowerSeries.pentagonalSeries R) ^ 4 *
            PowerSeries.expand 14 (by decide) (PowerSeries.pentagonalSeries R) ^ 20 +
          72 * PowerSeries.X ^ 4 * PowerSeries.pentagonalSeries R ^ 4 *
            PowerSeries.expand 2 (by decide) (PowerSeries.pentagonalSeries R) ^ 10 *
            PowerSeries.expand 7 (by decide) (PowerSeries.pentagonalSeries R) ^ 14 *
            PowerSeries.expand 14 (by decide) (PowerSeries.pentagonalSeries R) ^ 14 -
          320 * PowerSeries.X ^ 3 * PowerSeries.pentagonalSeries R *
            PowerSeries.expand 2 (by decide) (PowerSeries.pentagonalSeries R) ^ 17 *
            PowerSeries.expand 7 (by decide) (PowerSeries.pentagonalSeries R) ^ 11 *
            PowerSeries.expand 14 (by decide) (PowerSeries.pentagonalSeries R) ^ 13 -
          40 * PowerSeries.X ^ 2 * PowerSeries.pentagonalSeries R ^ 3 *
            PowerSeries.expand 2 (by decide) (PowerSeries.pentagonalSeries R) ^ 11 *
            PowerSeries.expand 7 (by decide) (PowerSeries.pentagonalSeries R) ^ 21 *
            PowerSeries.expand 14 (by decide) (PowerSeries.pentagonalSeries R) ^ 7 +
          56 * PowerSeries.X *
            PowerSeries.expand 2 (by decide) (PowerSeries.pentagonalSeries R) ^ 18 *
            PowerSeries.expand 7 (by decide) (PowerSeries.pentagonalSeries R) ^ 18 *
            PowerSeries.expand 14 (by decide) (PowerSeries.pentagonalSeries R) ^ 6 +
          PowerSeries.pentagonalSeries R ^ 2 *
            PowerSeries.expand 2 (by decide) (PowerSeries.pentagonalSeries R) ^ 12 *
            PowerSeries.expand 7 (by decide) (PowerSeries.pentagonalSeries R) ^ 28) := by
  have hm := congrArg (PowerSeries.map (Int.castRingHom R)) dissect_seven_two_seqA_int
  have hf1cc : PowerSeries.constantCoeff (PowerSeries.pentagonalSeries ℤ ^ 3) = 1 := by
    rw [map_pow, PowerSeries.constantCoeff_pentagonalSeries, one_pow]
  rw [map_mul, ← PowerSeries.dissect_map, map_mul, map_invOfUnit_one _ hf1cc] at hm
  simp only [map_add, map_sub, map_mul, map_pow, map_ofNat, PowerSeries.map_X,
    PowerSeries.map_expand, PowerSeries.map_pentagonalSeries] at hm
  exact hm

end Papers.arxiv_2505_19991
