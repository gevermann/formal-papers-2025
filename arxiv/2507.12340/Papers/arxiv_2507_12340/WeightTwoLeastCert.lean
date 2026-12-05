module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Erick Ross, "Dimension sequences of modular
   forms", arXiv:2507.12340 (v1), https://arxiv.org/abs/2507.12340, DOI:
   https://doi.org/10.1007/s40993-025-00659-1. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.ExplicitPrimeAbundancy.PrimeCertEngine
public import Papers.arxiv_2507_12340.NewspaceInvariantsCert
import Mathlib.Data.Nat.Factorization.Basic

/-!
# Weight-Two Newspace Dimension Coverage Certificate Below $67846$

Formalizes the constructive coverage half of the weight-$2$ newspace omission theorem
(`arXiv:2507.12340v1`, `main.tex`, lines 125, 370): every natural
number `0 ≤ m < 67846` equals `newCuspDimNat N 1 = Module.finrank ℂ (cuspFormsNewGamma0 N 2)` for
some level `N ≥ 1`.

## Main declarations

- `Papers.arxiv_2507_12340.exists_newCuspDimNat_weight_two_eq`
- `Papers.arxiv_2507_12340.exists_finrank_cuspFormsNewGamma0_weight_two_eq`

## Source correspondence

- Weight-two coverage up to `67845` (`arXiv:2507.12340v1`, lines 125, 370):
  `Papers.arxiv_2507_12340.exists_newCuspDimNat_weight_two_eq`,
  `Papers.arxiv_2507_12340.exists_finrank_cuspFormsNewGamma0_weight_two_eq`.
-/

public section

namespace Papers.arxiv_2507_12340

open ModularForm PaperLib.ModularForm

private lemma nat_beq_false_iff {a b : ℕ} : Nat.beq a b = false ↔ a ≠ b := by
  rw [Bool.eq_false_iff, ne_eq, Nat.beq_eq]

/-! ### 1. Primorial-`887` primality certificate for primes `< 907^2` -/

section Primality887

private def primorial887 : ℕ :=
  ExplicitPrimeAbundancy.bigNat5
    39169714497218269431095130947561967435960269058312086297124216378468556401
    875673289422977602743393018989252206069946262429068548750377847406362785661
    230847712883579282943383335594105218408472162260618301649599660338380871739
    304422828302182366939708610198584427426892521757483148943645233594796791296
    895074253280745956118906986594589785240514227036841641736224221103083496110

private theorem primorial887_eq :
    primorial887 = ExplicitPrimeAbundancy.primorial863 * (877 * 881 * 883 * 887) := rfl

private def b0Wt2 : ℕ := 5431526412865007455
private def b1Wt2 : ℕ := 7145393598349078859

private def b2Wt2 : ℕ :=
  ExplicitPrimeAbundancy.bigNat5
    0 0
    6165128350128895377070135330241729519
    346066476787929605772117822159446570153035631309516294602507442156250624716
    570413246597016704178841686533633152491263541257173641819045749779329493873

private def b3Wt2 : ℕ :=
  ExplicitPrimeAbundancy.bigNat5
    0 0 0
    27284059052137315898158605344637856164424426820729603156456979968300274235
    442000760027538916862871012352135753889876471412631110591680750830766636601

private theorem primorial887_eq_blocks :
    primorial887 = 6 * b0Wt2 * b1Wt2 * b2Wt2 * b3Wt2 := by
  decide +kernel

private def isPrimeBetween863And907 (p : ℕ) : Bool :=
  Nat.beq p 877 || Nat.beq p 881 || Nat.beq p 883 || Nat.beq p 887

private def coprime5To887 (p : ℕ) : Bool :=
  Nat.beq (Nat.gcd p b0Wt2) 1 &&
  Nat.beq (Nat.gcd p b1Wt2) 1 &&
  Nat.beq (Nat.gcd p b2Wt2) 1 &&
  Nat.beq (Nat.gcd p b3Wt2) 1

private def fastIsPrimeWt2 (p : ℕ) : Bool :=
  cond (Nat.ble 888 p)
    (Nat.ble p 822648 && coprime5To887 p)
    (cond (Nat.ble p 876)
      (ExplicitPrimeAbundancy.isPrimeSmall p)
      (isPrimeBetween863And907 p))

private theorem checkRange_sound :
    ∀ (fuel lo hi : ℕ) (f : ℕ → Bool),
      ExplicitPrimeAbundancy.checkRange fuel lo hi f = true →
        ∀ n, lo ≤ n → n < hi → f n = true
  | 0, lo, hi, _, h, n, h1, h2 => by
      simp only [ExplicitPrimeAbundancy.checkRange, decide_eq_true_eq] at h; omega
  | k + 1, lo, hi, f, h, n, h1, h2 => by
      simp only [ExplicitPrimeAbundancy.checkRange] at h
      split_ifs at h with hle heq
      · omega
      · have hne : lo + 1 = hi := by simpa using heq
        have : n = lo := by omega
        subst this; exact h
      · simp only [Bool.and_eq_true] at h
        by_cases hlt : n < (lo + hi) / 2
        · exact checkRange_sound k lo ((lo + hi) / 2) f h.1 n h1 hlt
        · exact checkRange_sound k ((lo + hi) / 2) hi f h.2 n (by omega) h2

private theorem check_primes_between_877_907 :
    ExplicitPrimeAbundancy.checkRange 6 877 907
      (fun n ↦ !isPrimeBool n || isPrimeBetween863And907 n) = true := by
  decide +kernel

private lemma prime_between_877_907 {n : ℕ} (h1 : 877 ≤ n) (h2 : n < 907) (hp : n.Prime) :
    n = 877 ∨ n = 881 ∨ n = 883 ∨ n = 887 := by
  have h := checkRange_sound 6 877 907 _ check_primes_between_877_907 n h1 h2
  rw [isPrimeBool_eq_true_iff.mpr hp] at h
  simp only [Bool.not_true, Bool.false_or, isPrimeBetween863And907,
    Bool.or_eq_true, Nat.beq_eq, or_assoc] at h
  exact h

private lemma prime_of_coprime_primorial887 {q : ℕ} (hlo : 887 < q) (hhi : q < 907 * 907)
    (hcop : Nat.Coprime q primorial887) : q.Prime := by
  by_contra hnp
  set d := q.minFac
  have hd : d.Prime := Nat.minFac_prime (by omega)
  have hd_dvd_q : d ∣ q := Nat.minFac_dvd q
  have hsq : d * d ≤ q := by
    simpa [sq] using Nat.minFac_sq_le_self (by omega : 0 < q) hnp
  have hd_lt : d < 907 := by nlinarith
  have hd_dvd_P : d ∣ primorial887 := by
    by_cases h877 : d < 877
    · exact (ExplicitPrimeAbundancy.prime_dvd_primorial863 hd h877).trans
        ⟨_, primorial887_eq⟩
    · have htail : 877 * 881 * 883 * 887 ∣ primorial887 :=
        ⟨ExplicitPrimeAbundancy.primorial863, by rw [primorial887_eq]; ring⟩
      rcases prime_between_877_907 (by omega) hd_lt hd with h | h | h | h <;> rw [h]
      · exact dvd_trans (by decide : 877 ∣ 877 * 881 * 883 * 887) htail
      · exact dvd_trans (by decide : 881 ∣ 877 * 881 * 883 * 887) htail
      · exact dvd_trans (by decide : 883 ∣ 877 * 881 * 883 * 887) htail
      · exact dvd_trans (by decide : 887 ∣ 877 * 881 * 883 * 887) htail
  have hd_one : d ∣ 1 := by
    have := Nat.dvd_gcd hd_dvd_q hd_dvd_P
    rwa [hcop.gcd_eq_one] at this
  exact hd.not_dvd_one hd_one

private lemma prime_of_fastIsPrimeWt2 {p : ℕ}
    (hmod : p % 12 = 1 ∨ p % 12 = 5 ∨ p % 12 = 7 ∨ p % 12 = 11)
    (hp : fastIsPrimeWt2 p = true) : p.Prime := by
  simp only [fastIsPrimeWt2] at hp
  cases h888 : Nat.ble 888 p <;> rw [h888] at hp
  · simp only [Bool.cond_false] at hp
    have hle887 : p ≤ 887 := by
      rw [Bool.eq_false_iff, ne_eq, Nat.ble_eq] at h888; omega
    cases h876 : Nat.ble p 876 <;> rw [h876] at hp
    · simp only [Bool.cond_false] at hp
      simp only [isPrimeBetween863And907, Bool.or_eq_true, Nat.beq_eq] at hp
      rcases hp with ((rfl | rfl) | rfl) | rfl <;>
        exact isPrimeBool_eq_true_iff.mp (by decide)
    · simp only [Bool.cond_true] at hp
      have hlt877 : p < 877 := by have := Nat.ble_eq.mp h876; omega
      exact (ExplicitPrimeAbundancy.isPrimeSmall_iff hlt877).mp hp
  · simp only [Bool.cond_true, Bool.and_eq_true, Nat.ble_eq, coprime5To887, Nat.beq_eq] at hp
    obtain ⟨hle, ⟨⟨⟨hb0, hb1⟩, hb2⟩, hb3⟩⟩ := hp
    have hp888 : 888 ≤ p := Nat.ble_eq.mp h888
    have hcop2 : Nat.Coprime p 2 :=
      ((by decide : Nat.Prime 2).coprime_iff_not_dvd.mpr fun ⟨k, hk⟩ ↦ by omega).symm
    have hcop3 : Nat.Coprime p 3 :=
      ((by decide : Nat.Prime 3).coprime_iff_not_dvd.mpr fun ⟨k, hk⟩ ↦ by omega).symm
    have hcop6 : Nat.Coprime p 6 := hcop2.mul_right hcop3
    have hcop : Nat.Coprime p primorial887 := by
      rw [primorial887_eq_blocks]
      exact (((hcop6.mul_right hb0).mul_right hb1).mul_right hb2).mul_right hb3
    exact prime_of_coprime_primorial887 (by omega) (by omega) hcop

end Primality887

/-! ### 2. Factor-list invariant evaluator and exception `m = 27722` -/

section FactorEvaluator

private def evalFactorsFrom (prev : ℕ) :
    List (ℕ × ℕ) → Option (ℕ × ℕ × ℕ × Bool × ℕ × Bool × ℕ × Bool × ℕ)
  | [] => some (1, 1, 1, false, 1, false, 1, false, 1)
  | (p, r) :: rest =>
    if Nat.ble (prev + 1) p && Nat.ble 1 r && isPrimeBool p then
      match evalFactorsFrom p rest with
      | some (n, psi, cusp, se2, ae2, se3, ae3, smu, amu) =>
        some (p ^ r * n, psiPP p r * psi, cuspPP p r * cusp,
          bne (e2Sign p r) se2, e2Mag p r * ae2,
          bne (e3Sign p r) se3, e3Mag p r * ae3,
          bne (muSign r) smu, muMag r * amu)
      | none => none
    else none

private lemma evalFactorsFrom_sound :
    ∀ (prev : ℕ) (fs : List (ℕ × ℕ)) {n psi cusp : ℕ}
      {se2 : Bool} {ae2 : ℕ} {se3 : Bool} {ae3 : ℕ} {smu : Bool} {amu : ℕ},
      evalFactorsFrom prev fs = some (n, psi, cusp, se2, ae2, se3, ae3, smu, amu) →
      1 ≤ n ∧ (∀ q ∈ n.primeFactors, prev < q) ∧
        gamma0PsiNew n = psi ∧ gamma0CuspNew n = cusp ∧
        gamma0Elliptic2New n = sToInt se2 ae2 ∧
        gamma0Elliptic3New n = sToInt se3 ae3 ∧
        ArithmeticFunction.moebius n = sToInt smu amu
  | _, [], _, _, _, _, _, _, _, _, _, h => by
    simp only [evalFactorsFrom, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := h
    exact ⟨le_rfl, fun q hq ↦ by simp at hq, gamma0PsiNew_one, gamma0CuspNew_one,
      gamma0Elliptic2New_one, gamma0Elliptic3New_one, ArithmeticFunction.moebius_apply_one⟩
  | prev, (p, r) :: rest, n, psi, cusp, se2, ae2, se3, ae3, smu, amu, h => by
    simp only [evalFactorsFrom] at h
    split_ifs at h with hc
    simp only [Bool.and_eq_true, Nat.ble_eq] at hc
    obtain ⟨⟨hprev, hr⟩, hp_bool⟩ := hc
    have hp : p.Prime := isPrimeBool_eq_true_iff.mp hp_bool
    cases hev : evalFactorsFrom p rest with
    | none => simp [hev] at h
    | some v =>
      simp only [hev, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := h
      obtain ⟨hn1, hgt, h1, h2, h3, h4, h5⟩ := evalFactorsFrom_sound p rest hev
      have hnd : ¬ p ∣ v.1 := fun hdvd ↦ by
        have := hgt p (Nat.mem_primeFactors.mpr ⟨hp, hdvd, by omega⟩)
        omega
      have hcop : Nat.Coprime (p ^ r) v.1 := (hp.coprime_iff_not_dvd.mpr hnd).pow_left r
      obtain ⟨p1, p2, p3, p4, p5⟩ := prime_pow_invariants hp hr
      refine ⟨Nat.mul_pos (Nat.pow_pos hp.pos) hn1, fun q hq ↦ ?_,
        by rw [gamma0PsiNew_mul_of_coprime hcop, p1, h1],
        by rw [gamma0CuspNew_mul_of_coprime hcop, p2, h2],
        by rw [gamma0Elliptic2New_mul_of_coprime hcop, p3, h3, sToInt_mul],
        by rw [gamma0Elliptic3New_mul_of_coprime hcop, p4, h4, sToInt_mul],
        by rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop,
          p5, h5, sToInt_mul]⟩
      have hq_pr := Nat.prime_of_mem_primeFactors hq
      have hq_dvd := Nat.dvd_of_mem_primeFactors hq
      rcases hq_pr.dvd_mul.mp hq_dvd with hd1 | hd2
      · have hqp : q = p := Nat.prime_dvd_prime_iff_eq hq_pr hp |>.mp (hq_pr.dvd_of_dvd_pow hd1)
        omega
      · have := hgt q (Nat.mem_primeFactors.mpr ⟨hq_pr, hd2, by omega⟩)
        omega

private def checkException27722 : Bool :=
  match evalFactorsFrom 0 [(2, 1), (3, 1), (7, 1), (167, 2)] with
  | some (_, psi, cusp, se2, ae2, se3, ae3, smu, amu) =>
    !(checkSmallLeaf 1 27722 psi cusp se2 ae2 se3 ae3 smu amu)
  | none => false

private theorem checkException27722_ok : checkException27722 = true := by decide +kernel

private lemma exists_newCuspDimNat_27722 :
    ∃ N : ℕ, 1 ≤ N ∧ newCuspDimNat N 1 = 27722 := by
  have h := checkException27722_ok
  simp only [checkException27722] at h
  cases hev : evalFactorsFrom 0 [(2, 1), (3, 1), (7, 1), (167, 2)] with
  | none => simp [hev] at h
  | some v =>
    simp only [hev, Bool.not_eq_true'] at h
    obtain ⟨hN1, _, h1, h2, h3, h4, h5⟩ := evalFactorsFrom_sound 0 _ hev
    have h12 := twelve_mul_newCuspDimNat_eq v.1 1 hN1 le_rfl
    simp only [↓reduceIte] at h12
    rw [h1, h2, h3, h4, h5] at h12
    have heq := checkSmallLeaf_eq_false le_rfl h
    simp only [↓reduceIte] at heq
    exact ⟨v.1, hN1, by omega⟩

end FactorEvaluator

/-! ### 3. Multiplier table verification and `tryClass` soundness -/

section MultiplierCoverage

private structure MultRow where
  a : ℕ
  psi : ℕ
  add1 : ℕ
  sub1 : ℕ
  add5 : ℕ
  sub5 : ℕ
  add7 : ℕ
  sub7 : ℕ
  add11 : ℕ
  sub11 : ℕ

private def multSpecs : List (List (ℕ × ℕ) × MultRow) :=
  [([], ⟨1, 1, 12, 0, 4, 0, 6, 0, 0, 2⟩),
   ([(2, 1)], ⟨2, 1, 0, 12, 4, 0, 0, 6, 10, 0⟩),
   ([(2, 2)], ⟨4, 1, 0, 0, 0, 8, 6, 0, 0, 2⟩),
   ([(3, 1)], ⟨3, 2, 0, 12, 0, 4, 0, 0, 8, 0⟩),
   ([(2, 2), (3, 1)], ⟨12, 2, 0, 0, 8, 0, 0, 12, 0, 4⟩),
   ([(2, 3)], ⟨8, 3, 0, 0, 0, 0, 0, 6, 0, 6⟩),
   ([(3, 2)], ⟨9, 5, 0, 0, 8, 0, 0, 6, 2, 0⟩),
   ([(2, 2), (5, 1)], ⟨20, 4, 0, 0, 16, 0, 0, 0, 16, 0⟩),
   ([(5, 1)], ⟨5, 4, 0, 12, 4, 0, 0, 12, 4, 0⟩),
   ([(2, 1), (3, 1)], ⟨6, 2, 12, 0, 0, 4, 0, 0, 0, 16⟩),
   ([(2, 2), (7, 1)], ⟨28, 6, 0, 0, 0, 0, 0, 12, 0, 12⟩),
   ([(2, 1), (5, 1)], ⟨10, 4, 12, 0, 0, 20, 12, 0, 0, 20⟩),
   ([(2, 2), (11, 1)], ⟨44, 10, 0, 0, 16, 0, 0, 12, 4, 0⟩),
   ([(2, 2), (3, 1), (5, 1)], ⟨60, 8, 0, 0, 0, 16, 0, 0, 0, 16⟩),
   ([(7, 1)], ⟨7, 6, 0, 12, 0, 12, 0, 0, 0, 0⟩),
   ([(2, 1), (3, 2)], ⟨18, 5, 0, 0, 0, 16, 6, 0, 0, 10⟩),
   ([(3, 3)], ⟨27, 16, 0, 0, 0, 8, 0, 0, 0, 8⟩),
   ([(13, 1)], ⟨13, 12, 0, 12, 0, 12, 0, 12, 0, 12⟩),
   ([(3, 2), (5, 1)], ⟨45, 20, 0, 0, 0, 16, 0, 0, 0, 16⟩),
   ([(11, 1)], ⟨11, 10, 0, 12, 4, 0, 0, 0, 16, 0⟩),
   ([(2, 3), (3, 1)], ⟨24, 6, 0, 0, 0, 0, 12, 0, 12, 0⟩),
   ([(2, 1), (13, 1)], ⟨26, 12, 12, 0, 12, 0, 12, 0, 12, 0⟩),
   ([(2, 5)], ⟨32, 12, 0, 0, 0, 0, 0, 0, 0, 0⟩),
   ([(2, 2), (29, 1)], ⟨116, 28, 0, 0, 16, 0, 0, 0, 16, 0⟩),
   ([(3, 1), (5, 1)], ⟨15, 8, 12, 0, 0, 4, 12, 0, 0, 4⟩),
   ([(2, 6)], ⟨64, 24, 0, 0, 0, 0, 0, 0, 0, 0⟩),
   ([(3, 2), (11, 1)], ⟨99, 50, 0, 0, 0, 16, 12, 0, 0, 4⟩),
   ([(3, 2), (13, 1)], ⟨117, 60, 0, 0, 0, 0, 0, 0, 0, 0⟩),
   ([(2, 2), (3, 2)], ⟨36, 5, 0, 0, 8, 0, 6, 0, 14, 0⟩),
   ([(3, 2), (23, 1)], ⟨207, 110, 0, 0, 0, 16, 12, 0, 0, 4⟩),
   ([(2, 2), (31, 1)], ⟨124, 30, 0, 0, 0, 0, 0, 12, 0, 12⟩),
   ([(2, 2), (3, 1), (137, 1)], ⟨1644, 272, 0, 0, 0, 16, 0, 0, 0, 16⟩),
   ([(3, 1), (5, 2)], ⟨75, 38, 0, 0, 8, 0, 0, 12, 0, 4⟩)]

private def multRows : List MultRow := multSpecs.map Prod.snd

private def checkClassSpec (se2 : Bool) (ae2 : ℕ) (se3 : Bool) (ae3 : ℕ)
    (smu : Bool) (amu n2Mag n3Mag addC subC : ℕ) : Bool :=
  let z : ℤ := sToInt (!se2) (3 * ae2 * n2Mag) +
    sToInt (!se3) (4 * ae3 * n3Mag) + sToInt smu (12 * amu)
  decide ((addC : ℤ) - (subC : ℤ) = z)

private def checkMultSpec (fs : List (ℕ × ℕ)) (r : MultRow) : Bool :=
  match evalFactorsFrom 0 fs with
  | some (a, psi, _, se2, ae2, se3, ae3, smu, amu) =>
    Nat.beq r.a a && Nat.beq r.psi psi && Nat.ble 1 psi &&
    checkClassSpec se2 ae2 se3 ae3 smu amu 0 0 r.add1 r.sub1 &&
    checkClassSpec se2 ae2 se3 ae3 smu amu 0 2 r.add5 r.sub5 &&
    checkClassSpec se2 ae2 se3 ae3 smu amu 2 0 r.add7 r.sub7 &&
    checkClassSpec se2 ae2 se3 ae3 smu amu 2 2 r.add11 r.sub11
  | none => false

private theorem multSpecs_ok :
    multSpecs.all (fun x ↦ checkMultSpec x.1 x.2) = true := by
  decide +kernel

private lemma prime_mod_twelve_elliptic_wt2 {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    (p % 12 = 1 ∧ gamma0Elliptic2New p = sToInt true 0 ∧ gamma0Elliptic3New p = sToInt true 0) ∨
    (p % 12 = 5 ∧ gamma0Elliptic2New p = sToInt true 0 ∧ gamma0Elliptic3New p = sToInt true 2) ∨
    (p % 12 = 7 ∧ gamma0Elliptic2New p = sToInt true 2 ∧ gamma0Elliptic3New p = sToInt true 0) ∨
    (p % 12 = 11 ∧ gamma0Elliptic2New p = sToInt true 2 ∧
      gamma0Elliptic3New p = sToInt true 2) := by
  have hp2 : p % 2 ≠ 0 := fun h ↦ by
    rcases hp.eq_one_or_self_of_dvd 2 (Nat.dvd_iff_mod_eq_zero.mpr h) <;> omega
  have hp3 : p % 3 ≠ 0 := fun h ↦ by
    rcases hp.eq_one_or_self_of_dvd 3 (Nat.dvd_iff_mod_eq_zero.mpr h) <;> omega
  have he2 := gamma0Elliptic2New_prime_pow hp le_rfl
  have he3 := gamma0Elliptic3New_prime_pow hp le_rfl
  simp only [pow_one, true_or, ↓reduceIte] at he2 he3
  simp only [sToInt_def, Bool.cond_true]
  rcases (by omega : p % 12 = 1 ∨ p % 12 = 5 ∨ p % 12 = 7 ∨ p % 12 = 11) with h | h | h | h
  · exact Or.inl ⟨h, by rw [he2]; omega, by rw [he3]; omega⟩
  · exact Or.inr (Or.inl ⟨h, by rw [he2]; omega, by rw [he3]; omega⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨h, by rw [he2]; omega, by rw [he3]; omega⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨h, by rw [he2]; omega, by rw [he3]; omega⟩))

private def tryClass (m a psi mod12 addC subC : ℕ) : Bool :=
  let lhs := 12 * m + addC
  cond (Nat.ble subC lhs)
    (let diff := lhs - subC
     cond (Nat.beq (diff % psi) 0)
       (let p := diff / psi + 1
        Nat.ble 5 p && Nat.beq (p % 12) mod12 && !(Nat.beq (a % p) 0) && fastIsPrimeWt2 p)
       false)
    false

private def tryRow (m : ℕ) (r : MultRow) : Bool :=
  tryClass m r.a r.psi 1 r.add1 r.sub1 ||
  tryClass m r.a r.psi 5 r.add5 r.sub5 ||
  tryClass m r.a r.psi 7 r.add7 r.sub7 ||
  tryClass m r.a r.psi 11 r.add11 r.sub11

private def anyRow (m : ℕ) : List MultRow → Bool
  | [] => false
  | r :: rs => tryRow m r || anyRow m rs

private def checkM (m : ℕ) : Bool :=
  Nat.beq m 27722 || anyRow m multRows

private lemma tryClass_sound {m a psi mod12 addC subC n2Mag n3Mag : ℕ}
    {se2 : Bool} {ae2 : ℕ} {se3 : Bool} {ae3 : ℕ} {smu : Bool} {amu : ℕ}
    (ha1 : 1 ≤ a) (hpsi : gamma0PsiNew a = psi)
    (he2 : gamma0Elliptic2New a = sToInt se2 ae2)
    (he3 : gamma0Elliptic3New a = sToInt se3 ae3)
    (hmu : ArithmeticFunction.moebius a = sToInt smu amu)
    (hmod : mod12 = 1 ∨ mod12 = 5 ∨ mod12 = 7 ∨ mod12 = 11)
    (hc : checkClassSpec se2 ae2 se3 ae3 smu amu n2Mag n3Mag addC subC = true)
    (hell : ∀ {p : ℕ}, p.Prime → 5 ≤ p → p % 12 = mod12 →
      gamma0Elliptic2New p = sToInt true n2Mag ∧ gamma0Elliptic3New p = sToInt true n3Mag)
    (htry : tryClass m a psi mod12 addC subC = true) :
    ∃ N : ℕ, 1 ≤ N ∧ newCuspDimNat N 1 = m := by
  simp only [tryClass] at htry
  cases hsub : Nat.ble subC (12 * m + addC) <;> rw [hsub] at htry
  · simp at htry
  · simp only [Bool.cond_true] at htry
    set diff := (12 * m + addC) - subC
    cases hdiv : Nat.beq (diff % psi) 0 <;> rw [hdiv] at htry
    · simp at htry
    · simp only [Bool.cond_true, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq,
        Bool.not_eq_true', nat_beq_false_iff] at htry
      obtain ⟨⟨⟨hp5, hpmod⟩, handvd⟩, hfp⟩ := htry
      set p := diff / psi + 1
      have hp_mod_or : p % 12 = 1 ∨ p % 12 = 5 ∨ p % 12 = 7 ∨ p % 12 = 11 := by
        rcases hmod with rfl | rfl | rfl | rfl <;> simp [hpmod]
      have hp : p.Prime := prime_of_fastIsPrimeWt2 hp_mod_or hfp
      have hcop : Nat.Coprime a p := (hp.coprime_iff_not_dvd.mpr
        (fun hd ↦ handvd (Nat.mod_eq_zero_of_dvd hd))).symm
      have hap1 : 1 ≤ a * p := Nat.mul_pos ha1 hp.pos
      have ⟨hp_e2, hp_e3⟩ := hell hp hp5 hpmod
      have hcusp_p : gamma0CuspNew p = 0 := by
        simpa using gamma0CuspNew_prime_pow hp le_rfl
      have hpsi_p : gamma0PsiNew p = p - 1 := by
        simpa using gamma0PsiNew_prime_pow hp le_rfl
      have hmu_p : ArithmeticFunction.moebius p = sToInt true 1 :=
        ArithmeticFunction.moebius_apply_prime hp
      have h12 := twelve_mul_newCuspDimNat_eq (a * p) 1 hap1 le_rfl
      simp only [↓reduceIte] at h12
      rw [gamma0PsiNew_mul_of_coprime hcop, gamma0CuspNew_mul_of_coprime hcop,
        gamma0Elliptic2New_mul_of_coprime hcop, gamma0Elliptic3New_mul_of_coprime hcop,
        ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop,
        hpsi, hpsi_p, hcusp_p, mul_zero, he2, he3, hmu, hp_e2, hp_e3, hmu_p,
        ← sToInt_mul, ← sToInt_mul, ← sToInt_mul] at h12
      have hmul_eq : psi * (p - 1) = diff := by
        have hq : p - 1 = diff / psi := by omega
        rw [hq]
        exact Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero (Nat.beq_eq.mp hdiv))
      have hle_sub : subC ≤ 12 * m + addC := Nat.ble_eq.mp hsub
      have hint_diff : (psi : ℤ) * ((p : ℤ) - 1) =
          12 * (m : ℤ) + ((addC : ℤ) - (subC : ℤ)) := by
        have hcast := congrArg (Nat.cast (R := ℤ)) hmul_eq
        dsimp only [diff] at hcast
        push_cast [Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_sub hle_sub] at hcast
        linarith
      simp only [checkClassSpec, decide_eq_true_eq] at hc
      have hc2_val : c2Int12 1 = sToInt true 3 := rfl
      have hc3_val : c3Int12 1 = sToInt true 4 := rfl
      rw [hc2_val, hc3_val, ← sToInt_mul, ← sToInt_mul] at h12
      have hs_e2 : sToInt (bne true (bne se2 true)) (3 * (ae2 * n2Mag)) =
          -sToInt (!se2) (3 * ae2 * n2Mag) := by
        cases se2 <;> simp [sToInt_def, mul_assoc]
      have hs_e3 : sToInt (bne true (bne se3 true)) (4 * (ae3 * n3Mag)) =
          -sToInt (!se3) (4 * ae3 * n3Mag) := by
        cases se3 <;> simp [sToInt_def, mul_assoc]
      have hs_mu : 12 * sToInt (bne smu true) (amu * 1) = -sToInt smu (12 * amu) := by
        cases smu <;> simp [sToInt_def]
      rw [hs_e2, hs_e3, hs_mu] at h12
      push_cast [Nat.cast_sub (by omega : 1 ≤ p)] at h12
      refine ⟨a * p, hap1, ?_⟩
      have h12z : (12 : ℤ) * (newCuspDimNat (a * p) 1 : ℤ) = 12 * (m : ℤ) := by
        linarith
      omega

private lemma tryRow_sound {m : ℕ} {fs : List (ℕ × ℕ)} {r : MultRow}
    (hspec : checkMultSpec fs r = true) (htry : tryRow m r = true) :
    ∃ N : ℕ, 1 ≤ N ∧ newCuspDimNat N 1 = m := by
  simp only [checkMultSpec] at hspec
  cases hev : evalFactorsFrom 0 fs with
  | none => simp [hev] at hspec
  | some v =>
    simp only [hev, Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq] at hspec
    obtain ⟨⟨⟨⟨⟨⟨ha_eq, hpsi_eq⟩, _⟩, hc1⟩, hc5⟩, hc7⟩, hc11⟩ := hspec
    obtain ⟨ha1, _, hpsi, _, he2, he3, hmu⟩ := evalFactorsFrom_sound 0 fs hev
    simp only [tryRow, Bool.or_eq_true] at htry
    rw [ha_eq, hpsi_eq] at htry
    rcases htry with ((t1 | t5) | t7) | t11
    · refine tryClass_sound ha1 hpsi he2 he3 hmu (Or.inl rfl) hc1 (fun hp hp5 hm ↦ ?_) t1
      rcases prime_mod_twelve_elliptic_wt2 hp hp5 with
        ⟨_, h⟩ | ⟨h5, _⟩ | ⟨h7, _⟩ | ⟨h11, _⟩ <;> [exact h; omega; omega; omega]
    · refine tryClass_sound ha1 hpsi he2 he3 hmu (Or.inr (Or.inl rfl)) hc5
        (fun hp hp5 hm ↦ ?_) t5
      rcases prime_mod_twelve_elliptic_wt2 hp hp5 with
        ⟨h1, _⟩ | ⟨_, h⟩ | ⟨h7, _⟩ | ⟨h11, _⟩ <;> [omega; exact h; omega; omega]
    · refine tryClass_sound ha1 hpsi he2 he3 hmu (Or.inr (Or.inr (Or.inl rfl))) hc7
        (fun hp hp5 hm ↦ ?_) t7
      rcases prime_mod_twelve_elliptic_wt2 hp hp5 with
        ⟨h1, _⟩ | ⟨h5, _⟩ | ⟨_, h⟩ | ⟨h11, _⟩ <;> [omega; omega; exact h; omega]
    · refine tryClass_sound ha1 hpsi he2 he3 hmu (Or.inr (Or.inr (Or.inr rfl))) hc11
        (fun hp hp5 hm ↦ ?_) t11
      rcases prime_mod_twelve_elliptic_wt2 hp hp5 with
        ⟨h1, _⟩ | ⟨h5, _⟩ | ⟨h7, _⟩ | ⟨_, h⟩ <;> [omega; omega; omega; exact h]

private lemma anyRow_sound {m : ℕ} :
    ∀ rs : List MultRow, (∀ r ∈ rs, ∃ fs, checkMultSpec fs r = true) →
      anyRow m rs = true → ∃ N : ℕ, 1 ≤ N ∧ newCuspDimNat N 1 = m
  | [], _, h => by simp [anyRow] at h
  | r :: rs, hall, h => by
    simp only [anyRow, Bool.or_eq_true] at h
    rcases h with hr | hrs
    · obtain ⟨fs, hfs⟩ := hall r List.mem_cons_self
      exact tryRow_sound hfs hr
    · exact anyRow_sound rs (fun s hs ↦ hall s (List.mem_cons_of_mem r hs)) hrs

private lemma checkM_sound {m : ℕ} (hm : checkM m = true) :
    ∃ N : ℕ, 1 ≤ N ∧ newCuspDimNat N 1 = m := by
  simp only [checkM, Bool.or_eq_true, Nat.beq_eq] at hm
  rcases hm with rfl | hrows
  · exact exists_newCuspDimNat_27722
  · refine anyRow_sound multRows (fun r hr ↦ ?_) hrows
    obtain ⟨⟨fs, r'⟩, hmem, rfl⟩ := List.mem_map.mp hr
    exact ⟨fs, List.all_eq_true.mp multSpecs_ok (fs, r') hmem⟩

end MultiplierCoverage

/-! ### 4. Chunked kernel certificate covering `0 ≤ m < 67846` -/

section ChunkedCertificate

private def unroll16 (f : ℕ → Bool) (m : ℕ) : Bool :=
  f m && f (m + 1) && f (m + 2) && f (m + 3) &&
  f (m + 4) && f (m + 5) && f (m + 6) && f (m + 7) &&
  f (m + 8) && f (m + 9) && f (m + 10) && f (m + 11) &&
  f (m + 12) && f (m + 13) && f (m + 14) && f (m + 15)

private lemma unroll16_sound {f : ℕ → Bool} {b : ℕ} (h : unroll16 f (16 * b) = true) :
    ∀ m, 16 * b ≤ m → m < 16 * (b + 1) → f m = true := by
  simp only [unroll16, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩,
    h11⟩, h12⟩, h13⟩, h14⟩, h15⟩ := h
  intro m hm1 hm2
  rcases (by omega : m = 16 * b ∨ m = 16 * b + 1 ∨ m = 16 * b + 2 ∨ m = 16 * b + 3 ∨
    m = 16 * b + 4 ∨ m = 16 * b + 5 ∨ m = 16 * b + 6 ∨ m = 16 * b + 7 ∨
    m = 16 * b + 8 ∨ m = 16 * b + 9 ∨ m = 16 * b + 10 ∨ m = 16 * b + 11 ∨
    m = 16 * b + 12 ∨ m = 16 * b + 13 ∨ m = 16 * b + 14 ∨ m = 16 * b + 15) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption

private lemma check16_range {fuel lo hi : ℕ}
    (h : ExplicitPrimeAbundancy.checkRange fuel lo hi (fun b ↦ unroll16 checkM (16 * b)) = true) :
    ∀ m, 16 * lo ≤ m → m < 16 * hi → checkM m = true := by
  intro m hm1 hm2
  have hb := checkRange_sound fuel lo hi _ h (m / 16) (by omega) (by omega)
  exact unroll16_sound hb m (by omega) (by omega)

private theorem chunk0 :
    ExplicitPrimeAbundancy.checkRange 11 0 530 (fun b ↦ unroll16 checkM (16 * b)) = true := by
  decide +kernel

private theorem chunk1 :
    ExplicitPrimeAbundancy.checkRange 11 530 1060
      (fun b ↦ unroll16 checkM (16 * b)) = true := by
  decide +kernel

private theorem chunk2 :
    ExplicitPrimeAbundancy.checkRange 11 1060 1590
      (fun b ↦ unroll16 checkM (16 * b)) = true := by
  decide +kernel

private theorem chunk3 :
    ExplicitPrimeAbundancy.checkRange 11 1590 2120
      (fun b ↦ unroll16 checkM (16 * b)) = true := by
  decide +kernel

private theorem chunk4 :
    ExplicitPrimeAbundancy.checkRange 11 2120 2650
      (fun b ↦ unroll16 checkM (16 * b)) = true := by
  decide +kernel

private theorem chunk5 :
    ExplicitPrimeAbundancy.checkRange 11 2650 3180
      (fun b ↦ unroll16 checkM (16 * b)) = true := by
  decide +kernel

private theorem chunk6 :
    ExplicitPrimeAbundancy.checkRange 11 3180 3710
      (fun b ↦ unroll16 checkM (16 * b)) = true := by
  decide +kernel

private theorem chunk7 :
    ExplicitPrimeAbundancy.checkRange 11 3710 4240
      (fun b ↦ unroll16 checkM (16 * b)) = true := by
  decide +kernel

private theorem chunkTail :
    checkM 67840 && checkM 67841 && checkM 67842 && checkM 67843 &&
      checkM 67844 && checkM 67845 = true := by
  decide +kernel

private lemma checkM_lt_67846 {m : ℕ} (hm : m < 67846) : checkM m = true := by
  by_cases h0 : m < 8480
  · exact check16_range chunk0 m (by omega) h0
  · by_cases h1 : m < 16960
    · exact check16_range chunk1 m (by omega) h1
    · by_cases h2 : m < 25440
      · exact check16_range chunk2 m (by omega) h2
      · by_cases h3 : m < 33920
        · exact check16_range chunk3 m (by omega) h3
        · by_cases h4 : m < 42400
          · exact check16_range chunk4 m (by omega) h4
          · by_cases h5 : m < 50880
            · exact check16_range chunk5 m (by omega) h5
            · by_cases h6 : m < 59360
              · exact check16_range chunk6 m (by omega) h6
              · by_cases h7 : m < 67840
                · exact check16_range chunk7 m (by omega) h7
                · have ht := chunkTail
                  simp only [Bool.and_eq_true] at ht
                  rcases (by omega : m = 67840 ∨ m = 67841 ∨ m = 67842 ∨ m = 67843 ∨
                    m = 67844 ∨ m = 67845) with rfl | rfl | rfl | rfl | rfl | rfl
                  · exact ht.1.1.1.1.1
                  · exact ht.1.1.1.1.2
                  · exact ht.1.1.1.2
                  · exact ht.1.1.2
                  · exact ht.1.2
                  · exact ht.2

end ChunkedCertificate

/-! ### 5. Main coverage theorems for weight $2$ -/

/-- Every natural number `m < 67846` equals `newCuspDimNat N 1` for some level `N ≥ 1`
(`arXiv:2507.12340v1`, lines 125, 370). -/
theorem exists_newCuspDimNat_weight_two_eq (m : ℕ) (hm : m < 67846) :
    ∃ N : ℕ, 1 ≤ N ∧ newCuspDimNat N 1 = m :=
  checkM_sound (checkM_lt_67846 hm)

/-- Every natural number `m < 67846` is realized as
$\dim_{\mathbb{C}} S_2^{\mathrm{new}}(\Gamma_0(N))$ for some level `N ≥ 1`
(`arXiv:2507.12340v1`, lines 125, 370). -/
theorem exists_finrank_cuspFormsNewGamma0_weight_two_eq (m : ℕ) (hm : m < 67846) :
    ∃ N : ℕ, 1 ≤ N ∧ Module.finrank ℂ (cuspFormsNewGamma0 N (2 * (1 : ℤ))) = m := by
  obtain ⟨N, hN, hdim⟩ := exists_newCuspDimNat_weight_two_eq m hm
  exact ⟨N, hN, (finrank_cuspFormsNewGamma0_eq_newCuspDimNat hN le_rfl).trans hdim⟩

end Papers.arxiv_2507_12340
