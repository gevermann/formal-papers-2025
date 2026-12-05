module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sudipa Das, Sushant Kala, Arunabha
   Mukhopadhyay, Anwesh Ray, "On the distribution of shapes of pure quartic number fields",
   arXiv:2506.23766, https://arxiv.org/abs/2506.23766, DOI:
   https://doi.org/10.1017/S0013091526101515. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.FieldTheory.KummerPolynomial
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.Algebra.Squarefree.Basic
public import Mathlib.Data.Matrix.Basic
public import TauCeti.Algebra.Polynomial.SpecificDegree

import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.Algebra.Order.Star.Int
import Mathlib.Data.Int.GCD
import Mathlib.Data.Rat.Lemmas
import Mathlib.LinearAlgebra.Basis.SMul
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.RingTheory.Trace.Defs
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import TauCeti.Algebra.Squarefree

/-!
# Normal Forms, Pure Quartic Fields, and Funakura Bases

This file introduces the Funakura normal form for fourth-power-free integers `m = a * b^2 * c^3`,
the five congruence types `QuarticType` (`I..V`), the irreducibility of `X^4 - m` over `ℚ`,
the canonical pure quartic field `PureQuarticField m := AdjoinRoot (X^4 - C (m : ℚ))`, its
standard generators `α, β, γ`, the change-of-basis matrices `C_*` (and lower-right `3 × 3` blocks
`C₃_*`), the Funakura integral basis vectors `B_*`, and the discriminant exponents `r_*`.

## Main declarations

* `Papers.arxiv_2506_23766.QuarticType`: the five Funakura congruence types `I, II, III, IV, V`.
* `Papers.arxiv_2506_23766.IsTripleNorm`: squarefree pairwise coprime `(a, b, c)` with
  `b > 0`, `c > 0`, `a ≠ 0`, `¬ (a = 1 ∧ c = 1)`, `a * b^2 * c^3 ≠ -4`.
* `Papers.arxiv_2506_23766.IsFunakuraNormal`: Funakura's normal form `(i)–(v)` (`c` odd and
  `a` odd → `c ≤ |a|`).
* `Papers.arxiv_2506_23766.IsLargeACNormal`: the paper's `(i')–(iv')` normal form (`c ≤ |a|`).
* `Papers.arxiv_2506_23766.quarticPoly`: the pure quartic polynomial `X^4 - C (m : ℚ)`.
* `Papers.arxiv_2506_23766.PureQuarticField`: `AdjoinRoot (quarticPoly m)`.
* `Papers.arxiv_2506_23766.quarticTypeOf`: classification of `m : ℤ` into `QuarticType`.
* `Papers.arxiv_2506_23766.changeMatrix`: the `4 × 4` change-of-basis matrices `C_I..C_V`.
* `Papers.arxiv_2506_23766.changeMatrixThree`: the `3 × 3` lower-right blocks `C_{*,3}`.
* `Papers.arxiv_2506_23766.funakuraBasisVec`: the Funakura basis vectors `B_*`.
* `Papers.arxiv_2506_23766.discTwoExp`: the discriminant `2`-exponent `r_* ∈ {2, 4, 8}`.

## Source correspondence

* Section 1.2 & Section 3 of `Apr_14.tex` (`arXiv:2506.23766`).
-/

public section

open Polynomial

namespace Papers.arxiv_2506_23766

/-- The five Funakura congruence families for pure quartic fields `ℚ(m^{1/4})`. -/
inductive QuarticType : Type
  | I
  | II
  | III
  | IV
  | V
  deriving DecidableEq, Repr

/-- Enumerator equivalence for `QuarticType` (`Fin 5`). -/
def quarticTypeEquivFin : QuarticType ≃ Fin 5 where
  toFun
    | .I   => 0
    | .II  => 1
    | .III => 2
    | .IV  => 3
    | .V   => 4
  invFun
    | ⟨0, _⟩ => .I
    | ⟨1, _⟩ => .II
    | ⟨2, _⟩ => .III
    | ⟨3, _⟩ => .IV
    | ⟨4, _⟩ => .V
  left_inv t := by cases t <;> rfl
  right_inv i := by fin_cases i <;> rfl

instance instFintypeQuarticType : Fintype QuarticType :=
  Fintype.ofEquiv (Fin 5) quarticTypeEquivFin.symm

/-- The normal-form integer `m = a * b ^ 2 * c ^ 3`. -/
def tripleValue (a b c : ℤ) : ℤ := a * b ^ 2 * c ^ 3

theorem tripleValue_def (a b c : ℤ) : tripleValue a b c = a * b ^ 2 * c ^ 3 := by
  rfl

/-- Core normal-form conditions on `(a, b, c)`: pairwise coprime squarefree integers with
`b > 0`, `c > 0`, `a ≠ 0`, `¬ (a = 1 ∧ c = 1)` (non-square `m`), and `a * b^2 * c^3 ≠ -4`. -/
def IsTripleNorm (a b c : ℤ) : Prop :=
  Squarefree a ∧ Squarefree b ∧ Squarefree c ∧
    IsCoprime a b ∧ IsCoprime b c ∧ IsCoprime c a ∧
    0 < b ∧ 0 < c ∧ a ≠ 0 ∧ ¬ (a = 1 ∧ c = 1) ∧ tripleValue a b c ≠ -4

@[simp]
theorem isTripleNorm_iff (a b c : ℤ) :
    IsTripleNorm a b c ↔
      Squarefree a ∧ Squarefree b ∧ Squarefree c ∧
        IsCoprime a b ∧ IsCoprime b c ∧ IsCoprime c a ∧
        0 < b ∧ 0 < c ∧ a ≠ 0 ∧ ¬ (a = 1 ∧ c = 1) ∧ tripleValue a b c ≠ -4 :=
  Iff.rfl

/-- Funakura's normal form `(i)–(v)` from Section 3 of the paper: `(a, b, c)` satisfies
`IsTripleNorm`, `c` is odd (`8 ∤ m`), `a ≠ 1`, and if `a` is odd then `c ≤ a.natAbs`. -/
def IsFunakuraNormal (a b c : ℤ) : Prop :=
  IsTripleNorm a b c ∧ a ≠ 1 ∧ Odd c ∧ (Odd a → c.natAbs ≤ a.natAbs)

@[simp]
theorem isFunakuraNormal_iff (a b c : ℤ) :
    IsFunakuraNormal a b c ↔
      IsTripleNorm a b c ∧ a ≠ 1 ∧ Odd c ∧ (Odd a → c.natAbs ≤ a.natAbs) :=
  Iff.rfl

/-- The paper's Section 4 normal form `(i')–(iv')` requiring `a ≠ 1` and `c ≤ |a|`. -/
def IsLargeACNormal (a b c : ℤ) : Prop :=
  IsTripleNorm a b c ∧ a ≠ 1 ∧ c.natAbs ≤ a.natAbs

@[simp]
theorem isLargeACNormal_iff (a b c : ℤ) :
    IsLargeACNormal a b c ↔ IsTripleNorm a b c ∧ a ≠ 1 ∧ c.natAbs ≤ a.natAbs :=
  Iff.rfl

/-- Every triple in `IsFunakuraNormal` satisfies `8 ∤ a * b^2 * c^3`. -/
theorem not_eight_dvd_of_isFunakuraNormal {a b c : ℤ} (h : IsFunakuraNormal a b c) :
    ¬ (8 : ℤ) ∣ tripleValue a b c := by
  rcases h with ⟨⟨hsa, hsb, _, hab, _, _, _, _, _, _, _⟩, _, hc_odd, _⟩
  intro ⟨k, hk⟩
  have h4a : ¬ (4 : ℤ) ∣ a := TauCeti.Int.not_four_dvd_of_squarefree hsa
  have h4b : ¬ (4 : ℤ) ∣ b := TauCeti.Int.not_four_dvd_of_squarefree hsb
  rw [tripleValue_def] at hk
  have hc2 : ¬ (2 : ℤ) ∣ c := fun ⟨t, ht⟩ ↦ by
    obtain ⟨s, hs⟩ := hc_odd
    omega
  have hb4 : b % 4 ≠ 0 := fun h ↦ h4b (Int.dvd_of_emod_eq_zero h)
  have ha4 : a % 4 ≠ 0 := fun h ↦ h4a (Int.dvd_of_emod_eq_zero h)
  have hc_mod2 : c % 2 = 1 := by omega
  by_cases ha2 : (2 : ℤ) ∣ a
  · have hb2 : ¬ (2 : ℤ) ∣ b := fun hb2 ↦ by
      have hu : IsUnit (2 : ℤ) := hab.isUnit_of_dvd' ha2 hb2
      have : (2 : ℤ) = 1 ∨ (2 : ℤ) = -1 := Int.isUnit_iff.mp hu
      omega
    have ha2' : a = 2 * (a / 2) := by omega
    have hb2' : b = 2 * (b / 2) + 1 := by omega
    have hc2' : c = 2 * (c / 2) + 1 := by omega
    have hex : (a * b ^ 2 * c ^ 3) % 4 = 2 := by
      rw [ha2', hb2', hc2']
      ring_nf
      omega
    omega
  · have ha_odd : a % 2 = 1 := by omega
    rcases (by omega : b % 4 = 1 ∨ b % 4 = 2 ∨ b % 4 = 3) with hb | hb | hb
    · have ha1 : a = 2 * (a / 2) + 1 := by omega
      have hb1 : b = 2 * (b / 2) + 1 := by omega
      have hc1 : c = 2 * (c / 2) + 1 := by omega
      have hmod2 : (a * b ^ 2 * c ^ 3) % 2 = 1 := by
        rw [ha1, hb1, hc1]
        ring_nf
        omega
      omega
    · obtain ⟨b1, rfl⟩ : ∃ b1 : ℤ, b = 2 * b1 := ⟨b / 2, by omega⟩
      have ha1 : a = 2 * (a / 2) + 1 := by omega
      have hb1 : b1 = 2 * (b1 / 2) + 1 := by omega
      have hc1 : c = 2 * (c / 2) + 1 := by omega
      have hex : (a * (2 * b1) ^ 2 * c ^ 3) % 8 = 4 := by
        rw [ha1, hb1, hc1]
        ring_nf
        omega
      omega
    · have ha1 : a = 2 * (a / 2) + 1 := by omega
      have hb1 : b = 2 * (b / 2) + 1 := by omega
      have hc1 : c = 2 * (c / 2) + 1 := by omega
      have hmod2 : (a * b ^ 2 * c ^ 3) % 2 = 1 := by
        rw [ha1, hb1, hc1]
        ring_nf
        omega
      omega

/-- Equivalence between `(i')–(iv')` with `8 ∤ m` and Funakura normal form with `c ≤ |a|`. -/
theorem isLargeACNormal_and_not_eight_dvd_iff (a b c : ℤ) :
    (IsLargeACNormal a b c ∧ ¬ (8 : ℤ) ∣ tripleValue a b c) ↔
      (IsFunakuraNormal a b c ∧ c.natAbs ≤ a.natAbs) := by
  constructor
  · rintro ⟨⟨hT, ha1, hle⟩, h8⟩
    refine ⟨⟨hT, ha1, ?_, fun _ ↦ hle⟩, hle⟩
    by_contra hnc
    rw [Int.not_odd_iff_even] at hnc
    obtain ⟨k, hk⟩ := hnc
    apply h8
    refine ⟨a * b ^ 2 * k ^ 3, ?_⟩
    rw [tripleValue_def, hk]
    ring
  · rintro ⟨hF, hle⟩
    exact ⟨⟨hF.1, hF.2.1, hle⟩, not_eight_dvd_of_isFunakuraNormal hF⟩

/-- The residue-mod-32 classification of `m : ℤ` into the five Funakura types (totalized to `I`
when `8 ∣ m`, which is excluded for normal-form triples). -/
def quarticTypeOf (m : ℤ) : QuarticType :=
  if m % 8 = 1 then .I
  else if m % 4 = 2 ∨ m % 4 = 3 then .II
  else if m % 16 = 4 ∨ m % 8 = 5 then .III
  else if m % 32 = 12 then .IV
  else if m % 32 = 28 then .V
  else .I

theorem quarticTypeOf_def (m : ℤ) :
    quarticTypeOf m =
      if m % 8 = 1 then .I
      else if m % 4 = 2 ∨ m % 4 = 3 then .II
      else if m % 16 = 4 ∨ m % 8 = 5 then .III
      else if m % 32 = 12 then .IV
      else if m % 32 = 28 then .V
      else .I := by
  rfl

/-- When `8 ∤ m`, `quarticTypeOf m` partitions `ℤ` exhaustively into the 5 congruence classes. -/
theorem quarticTypeOf_eq_iff_of_not_eight_dvd {m : ℤ} (hm : ¬ (8 : ℤ) ∣ m) :
    (quarticTypeOf m = .I ↔ m % 8 = 1) ∧
    (quarticTypeOf m = .II ↔ m % 4 = 2 ∨ m % 4 = 3) ∧
    (quarticTypeOf m = .III ↔ m % 16 = 4 ∨ m % 8 = 5) ∧
    (quarticTypeOf m = .IV ↔ m % 32 = 12) ∧
    (quarticTypeOf m = .V ↔ m % 32 = 28) := by
  have hm8 : m % 8 ≠ 0 := fun h ↦ hm (Int.dvd_of_emod_eq_zero h)
  rw [quarticTypeOf_def]
  have hm32 : 0 ≤ m % 32 ∧ m % 32 < 32 :=
    ⟨Int.emod_nonneg _ (by decide), Int.emod_lt_of_pos _ (by decide)⟩
  split_ifs <;> refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp_all <;> omega

/-- The discriminant `2`-exponent `r_* ∈ {2, 4, 8}` associated to each `QuarticType`. -/
def discTwoExp : QuarticType → ℕ
  | .I   => 2
  | .II  => 8
  | .III => 4
  | .IV  => 4
  | .V   => 2

@[simp] theorem discTwoExp_I : discTwoExp .I = 2 := by rfl
@[simp] theorem discTwoExp_II : discTwoExp .II = 8 := by rfl
@[simp] theorem discTwoExp_III : discTwoExp .III = 4 := by rfl
@[simp] theorem discTwoExp_IV : discTwoExp .IV = 4 := by rfl
@[simp] theorem discTwoExp_V : discTwoExp .V = 2 := by rfl

/-- The pure quartic polynomial `X ^ 4 - C (m : ℚ)` over `ℚ`. -/
noncomputable def quarticPoly (m : ℤ) : ℚ[X] := X ^ 4 - C (m : ℚ)

theorem quarticPoly_def (m : ℤ) : quarticPoly m = X ^ 4 - C (m : ℚ) := by rfl

theorem quarticPoly_monic (m : ℤ) : (quarticPoly m).Monic := by
  rw [quarticPoly_def]
  exact monic_X_pow_sub_C (m : ℚ) (by decide)

theorem quarticPoly_natDegree (m : ℤ) : (quarticPoly m).natDegree = 4 := by
  rw [quarticPoly_def]
  exact natDegree_X_pow_sub_C (n := 4) (a := (m : ℚ))

private lemma not_dvd_of_squarefree_of_prime_pow_dvd {p : ℤ} (hp : Prime p) {n : ℤ}
    (hsn : Squarefree n) (h4 : p ^ 2 ∣ n) : False :=
  hp.not_isUnit (hsn p (by simpa [sq] using h4))

private lemma sq_and_neg_four_pow_four_aux {a b c : ℤ} (hT : IsTripleNorm a b c) :
    (∀ z : ℤ, z ^ 2 ≠ tripleValue a b c) ∧
      (∀ k : ℤ, tripleValue a b c ≠ -4 * k ^ 4) := by
  rcases hT with ⟨hsa, hsb, hsc, hab, hbc, hca, hb, hc, ha0, ha1c1, hm4⟩
  refine ⟨?_, ?_⟩
  · intro z hz
    rw [tripleValue_def] at hz
    have haz : a ∣ z := (hsa.dvd_pow_iff_dvd two_ne_zero).mp ⟨b ^ 2 * c ^ 3, by
      rw [hz]; ring⟩
    obtain ⟨u, rfl⟩ := haz
    have ha_unit : IsUnit a := by
      have hbc2 : b ^ 2 * c ^ 3 = a * u ^ 2 := by
        apply mul_left_cancel₀ ha0
        linear_combination -hz
      have hcop : IsCoprime a (b ^ 2 * c ^ 3) :=
        hab.pow_right.mul_right hca.symm.pow_right
      exact hcop.isUnit_of_dvd' dvd_rfl ⟨u ^ 2, hbc2⟩
    have hcz : c ∣ a * u := (hsc.dvd_pow_iff_dvd two_ne_zero).mp ⟨a * b ^ 2 * c ^ 2, by
      rw [hz]; ring⟩
    obtain ⟨v, hv⟩ := hcz
    have hc_unit : IsUnit c := by
      have h1 : a * b ^ 2 * c ^ 2 = c * v ^ 2 := by
        apply mul_left_cancel₀ (by omega : c ≠ 0)
        calc
          c * (a * b ^ 2 * c ^ 2) = (a * u) ^ 2 := by linear_combination -hz
          _ = (c * v) ^ 2 := by rw [hv]
          _ = c * (c * v ^ 2) := by ring
      have hc_dvd_ab2 : c ∣ a * b ^ 2 := by
        have hv2 : v ^ 2 = c * (a * b ^ 2) := by
          apply mul_left_cancel₀ (by omega : c ≠ 0)
          linear_combination -h1
        have hcv : c ∣ v := (hsc.dvd_pow_iff_dvd two_ne_zero).mp ⟨a * b ^ 2, hv2⟩
        obtain ⟨w, rfl⟩ := hcv
        have hc2_dvd : a * b ^ 2 = c * w ^ 2 := by
          apply mul_left_cancel₀ (pow_ne_zero 2 (by omega : c ≠ 0))
          calc
            c ^ 2 * (a * b ^ 2) = a * b ^ 2 * c ^ 2 := by ring
            _ = c * (c * w) ^ 2 := h1
            _ = c ^ 2 * (c * w ^ 2) := by ring
        exact ⟨w ^ 2, hc2_dvd⟩
      have hcop : IsCoprime c (a * b ^ 2) := hca.mul_right hbc.symm.pow_right
      exact hcop.isUnit_of_dvd' dvd_rfl hc_dvd_ab2
    have hc1 : c = 1 := by
      rcases Int.isUnit_iff.mp hc_unit with h | h <;> omega
    rcases Int.isUnit_iff.mp ha_unit with rfl | rfl
    · exact ha1c1 ⟨rfl, hc1⟩
    · rw [hc1] at hz
      nlinarith
  · intro k hk
    rw [tripleValue_def] at hk
    have hk0 : k ≠ 0 := by
      rintro rfl
      have h0 : a * b ^ 2 * c ^ 3 = 0 := by simpa using hk
      rcases mul_eq_zero.mp h0 with h | h
      · rcases mul_eq_zero.mp h with h1 | h1
        · exact ha0 h1
        · have : b = 0 := by
            by_contra hb0
            exact pow_ne_zero 2 hb0 h1
          omega
      · have : c = 0 := by
          by_contra hc0
          exact pow_ne_zero 3 hc0 h
        omega
    have h4_eq : -4 * k ^ 4 = a * b ^ 2 * c ^ 3 := hk.symm
    have hk_unit : IsUnit k := by
      by_contra hnu
      have hnat : k.natAbs ≠ 1 := fun h ↦ hnu (Int.isUnit_iff_natAbs_eq.mpr h)
      have hk_nat_pos : 0 < k.natAbs := Int.natAbs_pos.mpr hk0
      have hk_gt : 1 < k.natAbs := by omega
      let p : ℕ := k.natAbs.minFac
      have hp : p.Prime := Nat.minFac_prime (by omega)
      have hpk : (p : ℤ) ∣ k := Int.natCast_dvd.mpr k.natAbs.minFac_dvd
      have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
      have hp4 : (p : ℤ) ^ 4 ∣ a * b ^ 2 * c ^ 3 := by
        rw [← h4_eq]
        exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hpk 4) (-4)
      have hp_not_a : ¬ (p : ℤ) ∣ a := fun hpa ↦ by
        have hpb : ¬ (p : ℤ) ∣ b := fun hpb ↦ hpZ.not_isUnit (hab.isUnit_of_dvd' hpa hpb)
        have hpc : ¬ (p : ℤ) ∣ c := fun hpc ↦ hpZ.not_isUnit (hca.isUnit_of_dvd' hpc hpa)
        have hcop : IsCoprime ((p : ℤ) ^ 4) (b ^ 2 * c ^ 3) :=
          IsCoprime.pow_left
            ((hpZ.coprime_iff_not_dvd.mpr hpb).pow_right.mul_right
              ((hpZ.coprime_iff_not_dvd.mpr hpc).pow_right))
        have hp4a : (p : ℤ) ^ 4 ∣ a := hcop.dvd_of_dvd_mul_right (by simpa [mul_assoc] using hp4)
        exact not_dvd_of_squarefree_of_prime_pow_dvd hpZ hsa
          (dvd_trans ⟨(p : ℤ) ^ 2, by ring⟩ hp4a)
      have hp_not_b : ¬ (p : ℤ) ∣ b := fun hpb ↦ by
        have hpc : ¬ (p : ℤ) ∣ c := fun hpc ↦ hpZ.not_isUnit (hbc.isUnit_of_dvd' hpb hpc)
        have hcop : IsCoprime ((p : ℤ) ^ 4) (a * c ^ 3) :=
          IsCoprime.pow_left
            ((hpZ.coprime_iff_not_dvd.mpr hp_not_a).mul_right
              ((hpZ.coprime_iff_not_dvd.mpr hpc).pow_right))
        have hp4b : (p : ℤ) ^ 4 ∣ b ^ 2 := hcop.dvd_of_dvd_mul_right (by
          convert hp4 using 1; ring)
        have hpb2 : (p : ℤ) ^ 2 ∣ b := by
          have : (p : ℤ) ∣ b := hpZ.dvd_of_dvd_pow (dvd_trans ⟨(p : ℤ) ^ 3, by ring⟩ hp4b)
          obtain ⟨b1, rfl⟩ := this
          have h2 : (p : ℤ) ^ 2 ∣ b1 ^ 2 := by
            apply (mul_dvd_mul_iff_left (pow_ne_zero 2 hpZ.ne_zero)).mp
            obtain ⟨t, ht⟩ := hp4b
            exact ⟨t, by linear_combination ht⟩
          have : (p : ℤ) ∣ b1 := hpZ.dvd_of_dvd_pow (dvd_trans ⟨(p : ℤ), by ring⟩ h2)
          obtain ⟨b2, rfl⟩ := this
          exact ⟨b2, by ring⟩
        exact not_dvd_of_squarefree_of_prime_pow_dvd hpZ hsb hpb2
      have hcop : IsCoprime ((p : ℤ) ^ 4) (a * b ^ 2) :=
        IsCoprime.pow_left
          ((hpZ.coprime_iff_not_dvd.mpr hp_not_a).mul_right
            ((hpZ.coprime_iff_not_dvd.mpr hp_not_b).pow_right))
      have hp4c : (p : ℤ) ^ 4 ∣ c ^ 3 := hcop.dvd_of_dvd_mul_left hp4
      have hpc2 : (p : ℤ) ^ 2 ∣ c := by
        have hpc : (p : ℤ) ∣ c := hpZ.dvd_of_dvd_pow (dvd_trans ⟨(p : ℤ) ^ 3, by ring⟩ hp4c)
        obtain ⟨c1, rfl⟩ := hpc
        have h3 : (p : ℤ) ∣ c1 ^ 3 := by
          apply (mul_dvd_mul_iff_left (pow_ne_zero 3 hpZ.ne_zero)).mp
          obtain ⟨t, ht⟩ := hp4c
          exact ⟨t, by linear_combination ht⟩
        obtain ⟨c2, rfl⟩ := hpZ.dvd_of_dvd_pow h3
        exact ⟨c2, by ring⟩
      exact not_dvd_of_squarefree_of_prime_pow_dvd hpZ hsc hpc2
    have hk4 : k ^ 4 = 1 := by
      rcases Int.isUnit_iff.mp hk_unit with rfl | rfl <;> norm_num
    rw [hk4, mul_one] at h4_eq
    exact hm4 h4_eq.symm

/-- For every triple satisfying `IsTripleNorm a b c`, `X ^ 4 - m` is irreducible over `ℚ`. -/
theorem irreducible_quarticPoly_of_isTripleNorm {a b c : ℤ} (hT : IsTripleNorm a b c) :
    Irreducible (quarticPoly (tripleValue a b c)) := by
  have ⟨hnsq, hn4⟩ := sq_and_neg_four_pow_four_aux hT
  let pZ : ℤ[X] := X ^ 4 - C (tripleValue a b c)
  have hpZ_monic : pZ.Monic := monic_X_pow_sub_C _ (by decide)
  have hpZ_prim : pZ.IsPrimitive := hpZ_monic.isPrimitive
  have hpZ_map : pZ.map (Int.castRingHom ℚ) = quarticPoly (tripleValue a b c) := by
    simp [pZ, quarticPoly_def]
  rw [← hpZ_map, ← (Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast hpZ_prim)]
  have hpZ_deg : pZ.natDegree ∈ Finset.Icc 1 5 := by
    have : pZ.natDegree = 4 := natDegree_X_pow_sub_C (n := 4) (a := tripleValue a b c)
    rw [this]; decide
  refine hpZ_monic.irreducible_of_degree_le_five_of_not_isRoot_of_not_quadratic_dvd hpZ_deg ?_ ?_
  · intro x hx
    simp only [pZ, IsRoot.def, eval_sub, eval_pow, eval_X, eval_C] at hx
    exact hnsq (x ^ 2) (by linear_combination hx)
  · intro u v hdvd
    have heq : (X ^ 4 - C (tripleValue a b c) : ℤ[X]) =
        X ^ 4 + C 0 * X ^ 2 + C 0 * X + C (-tripleValue a b c) := by
      simp [sub_eq_add_neg]
    rw [show pZ = X ^ 4 + C 0 * X ^ 2 + C 0 * X + C (-tripleValue a b c) from heq,
      X_sq_add_C_mul_X_add_C_dvd_X_pow_four_add_iff] at hdvd
    rcases hdvd with ⟨hu, hv⟩
    have hu' : u * (u ^ 2 - 2 * v) = 0 := by linear_combination -hu
    rcases mul_eq_zero.mp hu' with rfl | h2v
    · exact hnsq v (by linear_combination hv)
    · have hu2 : u ^ 2 = 2 * v := by linear_combination h2v
      have h2u : (2 : ℤ) ∣ u := Int.prime_two.dvd_of_dvd_pow (n := 2) ⟨v, hu2⟩
      obtain ⟨k, rfl⟩ := h2u
      have hv' : v = 2 * k ^ 2 := by
        apply mul_left_cancel₀ (by decide : (2 : ℤ) ≠ 0)
        linear_combination -hu2
      rw [hv'] at hv
      exact hn4 k (by linear_combination -hv)

/-- The pure quartic field `K_m = ℚ(m^{1/4})` realized as `AdjoinRoot (X^4 - m)`. -/
abbrev PureQuarticField (m : ℤ) : Type := AdjoinRoot (quarticPoly m)

/-- `PureQuarticField (tripleValue a b c)` is a field whenever `IsTripleNorm a b c`. -/
lemma fact_irreducible_quarticPoly_of_isTripleNorm {a b c : ℤ} (hT : IsTripleNorm a b c) :
    Fact (Irreducible (quarticPoly (tripleValue a b c))) :=
  ⟨irreducible_quarticPoly_of_isTripleNorm hT⟩

/-- `NumberField (PureQuarticField m)` whenever `Fact (Irreducible (quarticPoly m))`. -/
lemma numberField_pureQuarticField (m : ℤ) [Fact (Irreducible (quarticPoly m))] :
    NumberField (PureQuarticField m) where
  to_finiteDimensional := by
    have hneq : quarticPoly m ≠ 0 := (quarticPoly_monic m).ne_zero
    exact (AdjoinRoot.powerBasis hneq).finite

/-- The canonical fourth root `β_m = root (X^4 - m)` in `PureQuarticField m`. -/
noncomputable def betaGen (m : ℤ) : PureQuarticField m := AdjoinRoot.root (quarticPoly m)

/-- The square generator `α = β_m^2 / (b c)` in `PureQuarticField m`. -/
noncomputable def alphaGen (b c : ℤ) (m : ℤ) : PureQuarticField m :=
  betaGen m ^ 2 * AdjoinRoot.of (quarticPoly m) ((b : ℚ) * (c : ℚ))⁻¹

/-- The cubic generator `γ = β_m^3 / (b c^2)` in `PureQuarticField m`. -/
noncomputable def gammaGen (b c : ℤ) (m : ℤ) : PureQuarticField m :=
  betaGen m ^ 3 * AdjoinRoot.of (quarticPoly m) ((b : ℚ) * (c : ℚ) ^ 2)⁻¹

theorem betaGen_def (m : ℤ) : betaGen m = AdjoinRoot.root (quarticPoly m) := by rfl

theorem alphaGen_def (b c m : ℤ) :
    alphaGen b c m = betaGen m ^ 2 * AdjoinRoot.of (quarticPoly m) ((b : ℚ) * (c : ℚ))⁻¹ := by
  rfl

theorem gammaGen_def (b c m : ℤ) :
    gammaGen b c m =
      betaGen m ^ 3 * AdjoinRoot.of (quarticPoly m) ((b : ℚ) * (c : ℚ) ^ 2)⁻¹ := by
  rfl

/-- Defining relation `β_m^4 = m` in `PureQuarticField m`. -/
@[simp]
theorem betaGen_pow_four (m : ℤ) : betaGen m ^ 4 = ((m : ℚ) : PureQuarticField m) := by
  have h := AdjoinRoot.eval₂_root (quarticPoly m)
  simp only [quarticPoly_def, eval₂_sub, eval₂_X_pow, eval₂_C] at h
  rw [betaGen_def]
  exact sub_eq_zero.mp h

/-- The `4 × 4` change-of-basis matrix `C_*` from `B_II = (1, α, β, γ)` to `B_*` over `ℚ`. -/
@[expose] noncomputable def changeMatrix (t : QuarticType) (a b : ℤ) : Matrix (Fin 4) (Fin 4) ℚ :=
  match t with
  | .I => Matrix.of ![![1, 0, 0, 0], ![1 / 2, 1 / 2, 0, 0], ![0, 0, 1, 0],
      ![(a * b : ℚ) / 4, 1 / 4, (b : ℚ) / 4, 1 / 4]]
  | .II => 1
  | .III => Matrix.of ![![1, 0, 0, 0], ![1 / 2, 1 / 2, 0, 0], ![0, 0, 1, 0],
      ![0, 0, 1 / 2, 1 / 2]]
  | .IV => Matrix.of ![![1, 0, 0, 0], ![0, 1, 0, 0], ![1 / 2, 1 / 2, 1 / 2, 0],
      ![0, 0, 1 / 2, 1 / 2]]
  | .V => Matrix.of ![![1, 0, 0, 0], ![0, 1, 0, 0], ![1 / 2, 1 / 2, 1 / 2, 0],
      ![0, 1 / 2, (b : ℚ) / 8, 1 / 4]]

/-- Definitional equation for `changeMatrix`. -/
theorem changeMatrix_def (t : QuarticType) (a b : ℤ) :
    changeMatrix t a b =
      match t with
      | .I => Matrix.of ![![1, 0, 0, 0], ![1 / 2, 1 / 2, 0, 0], ![0, 0, 1, 0],
          ![(a * b : ℚ) / 4, 1 / 4, (b : ℚ) / 4, 1 / 4]]
      | .II => 1
      | .III => Matrix.of ![![1, 0, 0, 0], ![1 / 2, 1 / 2, 0, 0], ![0, 0, 1, 0],
          ![0, 0, 1 / 2, 1 / 2]]
      | .IV => Matrix.of ![![1, 0, 0, 0], ![0, 1, 0, 0], ![1 / 2, 1 / 2, 1 / 2, 0],
          ![0, 0, 1 / 2, 1 / 2]]
      | .V => Matrix.of ![![1, 0, 0, 0], ![0, 1, 0, 0], ![1 / 2, 1 / 2, 1 / 2, 0],
          ![0, 1 / 2, (b : ℚ) / 8, 1 / 4]] :=
  rfl

@[simp]
theorem changeMatrix_I (a b : ℤ) :
    changeMatrix .I a b = Matrix.of ![![1, 0, 0, 0], ![1 / 2, 1 / 2, 0, 0], ![0, 0, 1, 0],
      ![(a * b : ℚ) / 4, 1 / 4, (b : ℚ) / 4, 1 / 4]] :=
  rfl

@[simp]
theorem changeMatrix_II (a b : ℤ) : changeMatrix .II a b = 1 :=
  rfl

@[simp]
theorem changeMatrix_III (a b : ℤ) :
    changeMatrix .III a b = Matrix.of ![![1, 0, 0, 0], ![1 / 2, 1 / 2, 0, 0], ![0, 0, 1, 0],
      ![0, 0, 1 / 2, 1 / 2]] :=
  rfl

@[simp]
theorem changeMatrix_IV (a b : ℤ) :
    changeMatrix .IV a b = Matrix.of ![![1, 0, 0, 0], ![0, 1, 0, 0], ![1 / 2, 1 / 2, 1 / 2, 0],
      ![0, 0, 1 / 2, 1 / 2]] :=
  rfl

@[simp]
theorem changeMatrix_V (a b : ℤ) :
    changeMatrix .V a b = Matrix.of ![![1, 0, 0, 0], ![0, 1, 0, 0], ![1 / 2, 1 / 2, 1 / 2, 0],
      ![0, 1 / 2, (b : ℚ) / 8, 1 / 4]] :=
  rfl

/-- The lower-right `3 × 3` trace-zero block `C_{*,3}` of `changeMatrix t a b`. -/
@[expose] noncomputable def changeMatrixThree (t : QuarticType) (b : ℤ) :
    Matrix (Fin 3) (Fin 3) ℚ :=
  Matrix.of fun i j ↦ changeMatrix t 0 b i.succ j.succ

/-- Definitional equation for `changeMatrixThree`. -/
theorem changeMatrixThree_def (t : QuarticType) (b : ℤ) :
    changeMatrixThree t b = Matrix.of fun i j ↦ changeMatrix t 0 b i.succ j.succ :=
  rfl

/-- Entrywise evaluation of `changeMatrixThree`. -/
@[simp]
theorem changeMatrixThree_apply (t : QuarticType) (b : ℤ) (i j : Fin 3) :
    changeMatrixThree t b i j = changeMatrix t 0 b i.succ j.succ :=
  rfl

/-- Determinant of `changeMatrix t a b` equals `2 ^ (-s)` (`1/8, 1, 1/4, 1/4, 1/8`). -/
theorem det_changeMatrix (t : QuarticType) (a b : ℤ) :
    (changeMatrix t a b).det =
      match t with
      | .I   => 1 / 8
      | .II  => 1
      | .III => 1 / 4
      | .IV  => 1 / 4
      | .V   => 1 / 8 := by
  cases t
  · simp [changeMatrix, Matrix.det_succ_row_zero, Fin.sum_univ_four, Fin.sum_univ_three]; ring
  · simp [changeMatrix]
  · simp [changeMatrix, Matrix.det_succ_row_zero, Fin.sum_univ_four, Fin.sum_univ_three]; ring
  · simp [changeMatrix, Matrix.det_succ_row_zero, Fin.sum_univ_four, Fin.sum_univ_three]; ring
  · simp [changeMatrix, Matrix.det_succ_row_zero, Fin.sum_univ_four, Fin.sum_univ_three]; ring

/-- Invertibility (`det ≠ 0`) of `changeMatrix t a b` for all `t, a, b`. -/
theorem det_changeMatrix_ne_zero (t : QuarticType) (a b : ℤ) :
    (changeMatrix t a b).det ≠ 0 := by
  rw [det_changeMatrix]
  cases t <;> norm_num

/-- Determinant of `changeMatrixThree t b` equals the determinant of `changeMatrix t a b`. -/
theorem det_changeMatrixThree (t : QuarticType) (b : ℤ) :
    (changeMatrixThree t b).det =
      match t with
      | .I   => 1 / 8
      | .II  => 1
      | .III => 1 / 4
      | .IV  => 1 / 4
      | .V   => 1 / 8 := by
  cases t <;>
    simp [changeMatrixThree, changeMatrix, Matrix.det_fin_three] <;>
    ring

/-- The Type II vector `(1, α, β, γ)` in `PureQuarticField (tripleValue a b c)`. -/
@[expose] noncomputable def basisIIVec (a b c : ℤ) :
    Fin 4 → PureQuarticField (tripleValue a b c) :=
  ![1, alphaGen b c (tripleValue a b c), betaGen (tripleValue a b c),
    gammaGen b c (tripleValue a b c)]

/-- Definitional equation for `basisIIVec`. -/
theorem basisIIVec_def (a b c : ℤ) :
    basisIIVec a b c =
      ![1, alphaGen b c (tripleValue a b c), betaGen (tripleValue a b c),
        gammaGen b c (tripleValue a b c)] :=
  rfl

@[simp]
theorem basisIIVec_zero (a b c : ℤ) : basisIIVec a b c 0 = 1 :=
  rfl

@[simp]
theorem basisIIVec_one (a b c : ℤ) :
    basisIIVec a b c 1 = alphaGen b c (tripleValue a b c) :=
  rfl

@[simp]
theorem basisIIVec_two (a b c : ℤ) :
    basisIIVec a b c 2 = betaGen (tripleValue a b c) :=
  rfl

@[simp]
theorem basisIIVec_three (a b c : ℤ) :
    basisIIVec a b c 3 = gammaGen b c (tripleValue a b c) :=
  rfl

/-- The Funakura integral basis vector `B_* = C_* · (1, α, β, γ)` in `PureQuarticField`. -/
noncomputable def funakuraBasisVec (t : QuarticType) (a b c : ℤ) :
    Fin 4 → PureQuarticField (tripleValue a b c) :=
  fun i ↦ ∑ j : Fin 4,
    AdjoinRoot.of (quarticPoly (tripleValue a b c)) (changeMatrix t a b i j) *
      basisIIVec a b c j

theorem funakuraBasisVec_def (t : QuarticType) (a b c : ℤ) (i : Fin 4) :
    funakuraBasisVec t a b c i =
      ∑ j : Fin 4,
        AdjoinRoot.of (quarticPoly (tripleValue a b c)) (changeMatrix t a b i j) *
          basisIIVec a b c j := by
  rfl

/-- First Funakura basis element is always `1`. -/
@[simp]
theorem funakuraBasisVec_zero (t : QuarticType) (a b c : ℤ) :
    funakuraBasisVec t a b c 0 = 1 := by
  cases t <;>
    simp [funakuraBasisVec_def, changeMatrix, basisIIVec, Fin.sum_univ_four]

/-- `alphaGen` squared equals `a * c` in `PureQuarticField (tripleValue a b c)`. -/
@[simp]
theorem alphaGen_sq {a b c : ℤ} (hb : b ≠ 0) (hc : c ≠ 0) :
    alphaGen b c (tripleValue a b c) ^ 2 =
      ((a * c : ℚ) : PureQuarticField (tripleValue a b c)) := by
  have hbc : (b : ℚ) * (c : ℚ) ≠ 0 :=
    mul_ne_zero (Int.cast_ne_zero.mpr hb) (Int.cast_ne_zero.mpr hc)
  rw [alphaGen_def]
  calc
    (betaGen (tripleValue a b c) ^ 2 *
        AdjoinRoot.of (quarticPoly (tripleValue a b c)) ((b : ℚ) * (c : ℚ))⁻¹) ^ 2
        = betaGen (tripleValue a b c) ^ 4 *
            AdjoinRoot.of (quarticPoly (tripleValue a b c)) (((b : ℚ) * (c : ℚ))⁻¹ ^ 2) := by
          rw [mul_pow, ← pow_mul, map_pow]
    _ = ((tripleValue a b c : ℚ) : PureQuarticField (tripleValue a b c)) *
          AdjoinRoot.of (quarticPoly (tripleValue a b c)) (((b : ℚ) * (c : ℚ))⁻¹ ^ 2) := by
          rw [betaGen_pow_four]
    _ = AdjoinRoot.of (quarticPoly (tripleValue a b c))
          ((tripleValue a b c : ℚ) * ((b : ℚ) * (c : ℚ))⁻¹ ^ 2) := by
          rw [← map_mul]
    _ = ((a * c : ℚ) : PureQuarticField (tripleValue a b c)) := by
          congr 1
          rw [tripleValue_def]
          push_cast
          field_simp [hbc]

/-- Product `alphaGen * betaGen = c * gammaGen`. -/
@[simp]
theorem alphaGen_mul_betaGen {a b c : ℤ} (hc : c ≠ 0) :
    alphaGen b c (tripleValue a b c) * betaGen (tripleValue a b c) =
      ((c : ℚ) : PureQuarticField (tripleValue a b c)) *
        gammaGen b c (tripleValue a b c) := by
  have hcQ : (c : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hc
  rw [alphaGen_def, gammaGen_def]
  have hr : ((c : ℚ) * ((b : ℚ) * (c : ℚ) ^ 2)⁻¹ : ℚ) = ((b : ℚ) * (c : ℚ))⁻¹ := by
    field_simp [hcQ]
  calc
    betaGen (tripleValue a b c) ^ 2 *
        AdjoinRoot.of (quarticPoly (tripleValue a b c)) ((b : ℚ) * (c : ℚ))⁻¹ *
        betaGen (tripleValue a b c)
        = betaGen (tripleValue a b c) ^ 3 *
            AdjoinRoot.of (quarticPoly (tripleValue a b c)) ((b : ℚ) * (c : ℚ))⁻¹ := by ring
    _ = betaGen (tripleValue a b c) ^ 3 *
            AdjoinRoot.of (quarticPoly (tripleValue a b c))
              ((c : ℚ) * ((b : ℚ) * (c : ℚ) ^ 2)⁻¹) := by rw [hr]
    _ = ((c : ℚ) : PureQuarticField (tripleValue a b c)) *
          (betaGen (tripleValue a b c) ^ 3 *
            AdjoinRoot.of (quarticPoly (tripleValue a b c)) ((b : ℚ) * (c : ℚ) ^ 2)⁻¹) := by
          rw [map_mul]
          ring

/-- Product `alphaGen * gammaGen = a * betaGen`. -/
@[simp]
theorem alphaGen_mul_gammaGen {a b c : ℤ} (hb : b ≠ 0) (hc : c ≠ 0) :
    alphaGen b c (tripleValue a b c) * gammaGen b c (tripleValue a b c) =
      ((a : ℚ) : PureQuarticField (tripleValue a b c)) * betaGen (tripleValue a b c) := by
  have hbQ : (b : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hb
  have hcQ : (c : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hc
  rw [alphaGen_def, gammaGen_def]
  calc
    (betaGen (tripleValue a b c) ^ 2 *
        AdjoinRoot.of (quarticPoly (tripleValue a b c)) ((b : ℚ) * (c : ℚ))⁻¹) *
        (betaGen (tripleValue a b c) ^ 3 *
          AdjoinRoot.of (quarticPoly (tripleValue a b c)) ((b : ℚ) * (c : ℚ) ^ 2)⁻¹)
        = betaGen (tripleValue a b c) ^ 4 * betaGen (tripleValue a b c) *
            (AdjoinRoot.of (quarticPoly (tripleValue a b c)) ((b : ℚ) * (c : ℚ))⁻¹ *
              AdjoinRoot.of (quarticPoly (tripleValue a b c)) ((b : ℚ) * (c : ℚ) ^ 2)⁻¹) := by
          ring
    _ = AdjoinRoot.of (quarticPoly (tripleValue a b c))
          ((tripleValue a b c : ℚ) * (((b : ℚ) * (c : ℚ))⁻¹ * ((b : ℚ) * (c : ℚ) ^ 2)⁻¹)) *
          betaGen (tripleValue a b c) := by
          rw [betaGen_pow_four, mul_right_comm, ← map_mul, ← map_mul]
    _ = ((a : ℚ) : PureQuarticField (tripleValue a b c)) * betaGen (tripleValue a b c) := by
          congr 2
          rw [tripleValue_def]
          push_cast
          field_simp [hbQ, hcQ]

/-- Square relation `betaGen^2 = b * c * alphaGen`. -/
@[simp]
theorem betaGen_sq_eq {a b c : ℤ} (hb : b ≠ 0) (hc : c ≠ 0) :
    betaGen (tripleValue a b c) ^ 2 =
      ((b * c : ℚ) : PureQuarticField (tripleValue a b c)) *
        alphaGen b c (tripleValue a b c) := by
  have hbc : (b : ℚ) * (c : ℚ) ≠ 0 :=
    mul_ne_zero (Int.cast_ne_zero.mpr hb) (Int.cast_ne_zero.mpr hc)
  rw [alphaGen_def]
  calc
    betaGen (tripleValue a b c) ^ 2
        = betaGen (tripleValue a b c) ^ 2 *
            AdjoinRoot.of (quarticPoly (tripleValue a b c))
              (((b : ℚ) * (c : ℚ)) * ((b : ℚ) * (c : ℚ))⁻¹) := by
          rw [mul_inv_cancel₀ hbc, map_one, mul_one]
    _ = AdjoinRoot.of (quarticPoly (tripleValue a b c)) ((b * c : ℚ)) *
          (betaGen (tripleValue a b c) ^ 2 *
            AdjoinRoot.of (quarticPoly (tripleValue a b c)) ((b : ℚ) * (c : ℚ))⁻¹) := by
          rw [map_mul]
          ring

/-- Product `betaGen * gammaGen = a * b * c`. -/
@[simp]
theorem betaGen_mul_gammaGen {a b c : ℤ} (hb : b ≠ 0) (hc : c ≠ 0) :
    betaGen (tripleValue a b c) * gammaGen b c (tripleValue a b c) =
      ((a * b * c : ℚ) : PureQuarticField (tripleValue a b c)) := by
  have hbQ : (b : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hb
  have hcQ : (c : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hc
  rw [gammaGen_def]
  calc
    betaGen (tripleValue a b c) *
        (betaGen (tripleValue a b c) ^ 3 *
          AdjoinRoot.of (quarticPoly (tripleValue a b c)) ((b : ℚ) * (c : ℚ) ^ 2)⁻¹)
        = betaGen (tripleValue a b c) ^ 4 *
            AdjoinRoot.of (quarticPoly (tripleValue a b c)) ((b : ℚ) * (c : ℚ) ^ 2)⁻¹ := by ring
    _ = AdjoinRoot.of (quarticPoly (tripleValue a b c))
          ((tripleValue a b c : ℚ) * ((b : ℚ) * (c : ℚ) ^ 2)⁻¹) := by
          rw [betaGen_pow_four, ← map_mul]
    _ = ((a * b * c : ℚ) : PureQuarticField (tripleValue a b c)) := by
          congr 1
          rw [tripleValue_def]
          push_cast
          field_simp [hbQ, hcQ]

/-- Square relation `gammaGen^2 = a * b * alphaGen`. -/
@[simp]
theorem gammaGen_sq {a b c : ℤ} (hb : b ≠ 0) (hc : c ≠ 0) :
    gammaGen b c (tripleValue a b c) ^ 2 =
      ((a * b : ℚ) : PureQuarticField (tripleValue a b c)) *
        alphaGen b c (tripleValue a b c) := by
  have hbQ : (b : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hb
  have hcQ : (c : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hc
  rw [gammaGen_def, alphaGen_def]
  calc
    (betaGen (tripleValue a b c) ^ 3 *
        AdjoinRoot.of (quarticPoly (tripleValue a b c)) ((b : ℚ) * (c : ℚ) ^ 2)⁻¹) ^ 2
        = betaGen (tripleValue a b c) ^ 4 * betaGen (tripleValue a b c) ^ 2 *
            AdjoinRoot.of (quarticPoly (tripleValue a b c)) (((b : ℚ) * (c : ℚ) ^ 2)⁻¹ ^ 2) := by
          rw [mul_pow, ← pow_mul, map_pow]; ring
    _ = AdjoinRoot.of (quarticPoly (tripleValue a b c))
            ((tripleValue a b c : ℚ) * ((b : ℚ) * (c : ℚ) ^ 2)⁻¹ ^ 2) *
          betaGen (tripleValue a b c) ^ 2 := by
          rw [betaGen_pow_four, mul_right_comm, ← map_mul]
    _ = betaGen (tripleValue a b c) ^ 2 *
          AdjoinRoot.of (quarticPoly (tripleValue a b c))
            ((a * b : ℚ) * ((b : ℚ) * (c : ℚ))⁻¹) := by
          rw [mul_comm (AdjoinRoot.of _ _)]
          congr 2
          rw [tripleValue_def]
          push_cast
          field_simp [hbQ, hcQ]
    _ = ((a * b : ℚ) : PureQuarticField (tripleValue a b c)) *
          (betaGen (tripleValue a b c) ^ 2 *
            AdjoinRoot.of (quarticPoly (tripleValue a b c)) ((b : ℚ) * (c : ℚ))⁻¹) := by
          rw [map_mul]; ring

/-- Diagonal scaling and permutation from the power basis `(1, β, β^2, β^3)` to `(1, α, β, γ)`. -/
noncomputable def basisIIBasis {a b c : ℤ} (hb : b ≠ 0) (hc : c ≠ 0) :
    Module.Basis (Fin 4) ℚ (PureQuarticField (tripleValue a b c)) :=
  let pb := AdjoinRoot.powerBasis (quarticPoly_monic (tripleValue a b c)).ne_zero
  let e : Fin pb.dim ≃ Fin 4 := finCongr (quarticPoly_natDegree (tripleValue a b c))
  let swap : Fin 4 ≃ Fin 4 :=
    { toFun := ![0, 2, 1, 3]
      invFun := ![0, 2, 1, 3]
      left_inv := fun i ↦ by fin_cases i <;> rfl
      right_inv := fun i ↦ by fin_cases i <;> rfl }
  let w : Fin 4 → ℚ := ![1, ((b : ℚ) * (c : ℚ))⁻¹, 1, ((b : ℚ) * (c : ℚ) ^ 2)⁻¹]
  ((pb.basis.reindex e).reindex swap).isUnitSMul (w := w) (fun i ↦ by
    have hbQ : (b : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hb
    have hcQ : (c : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hc
    fin_cases i
    · exact isUnit_one
    · exact Ne.isUnit (inv_ne_zero (mul_ne_zero hbQ hcQ))
    · exact isUnit_one
    · exact Ne.isUnit (inv_ne_zero (mul_ne_zero hbQ (pow_ne_zero 2 hcQ))))

/-- Evaluation of `basisIIBasis` equals `basisIIVec`. -/
@[simp]
theorem basisIIBasis_apply {a b c : ℤ} (hb : b ≠ 0) (hc : c ≠ 0) (i : Fin 4) :
    basisIIBasis (a := a) hb hc i = basisIIVec a b c i := by
  have hr : ∀ k : Fin 4,
      (AdjoinRoot.powerBasis (quarticPoly_monic (tripleValue a b c)).ne_zero).basis
        ((finCongr (quarticPoly_natDegree (tripleValue a b c))).symm k) =
        betaGen (tripleValue a b c) ^ (k : ℕ) := fun k ↦ by
    rw [PowerBasis.coe_basis]
    rfl
  fin_cases i
  · simp only [basisIIBasis, Module.Basis.isUnitSMul_apply, Module.Basis.reindex_apply, basisIIVec]
    erw [hr ⟨0, by decide⟩]
    simp
  · simp only [basisIIBasis, Module.Basis.isUnitSMul_apply, Module.Basis.reindex_apply,
      basisIIVec, alphaGen_def]
    erw [hr ⟨2, by decide⟩]
    rw [Algebra.smul_def, mul_comm]
    rfl
  · simp only [basisIIBasis, Module.Basis.isUnitSMul_apply, Module.Basis.reindex_apply,
      basisIIVec, betaGen_def]
    erw [hr ⟨1, by decide⟩]
    simp; rfl
  · simp only [basisIIBasis, Module.Basis.isUnitSMul_apply, Module.Basis.reindex_apply,
      basisIIVec, gammaGen_def]
    erw [hr ⟨3, by decide⟩]
    rw [Algebra.smul_def, mul_comm]
    rfl

/-- `Module.finrank ℚ (PureQuarticField (tripleValue a b c)) = 4`. -/
theorem finrank_pureQuarticField {a b c : ℤ} (hb : b ≠ 0) (hc : c ≠ 0) :
    Module.finrank ℚ (PureQuarticField (tripleValue a b c)) = 4 := by
  simpa using Module.finrank_eq_card_basis (basisIIBasis (a := a) hb hc)

/-- Trace of each basis element `1, α, β, γ` over `ℚ` (`4, 0, 0, 0`). -/
@[simp]
theorem trace_basisIIVec {a b c : ℤ} (hb : b ≠ 0) (hc : c ≠ 0) (i : Fin 4) :
    Algebra.trace ℚ (PureQuarticField (tripleValue a b c)) (basisIIVec a b c i) =
      if i = 0 then 4 else 0 := by
  let B := basisIIBasis (a := a) hb hc
  rw [← basisIIBasis_apply hb hc i, Algebra.trace_eq_matrix_trace B (B i), Matrix.trace]
  simp only [Matrix.diag_apply, Algebra.leftMulMatrix_eq_repr_mul, Fin.sum_univ_four]
  have hB : ∀ j : Fin 4, B j = basisIIVec a b c j := basisIIBasis_apply hb hc
  have h0 : B 0 = 1 := by rw [hB 0]; rfl
  have h1 : B 1 = alphaGen b c (tripleValue a b c) := by rw [hB 1]; rfl
  have h2 : B 2 = betaGen (tripleValue a b c) := by rw [hB 2]; rfl
  have h3 : B 3 = gammaGen b c (tripleValue a b c) := by rw [hB 3]; rfl
  have hrep : ∀ j k : Fin 4, (B.repr (B j)) k = if j = k then 1 else 0 := fun j k ↦ by
    rw [B.repr_self]
    simp [Finsupp.single_apply]
  have hrep_smul : ∀ (q : ℚ) (j k : Fin 4),
      (B.repr (AdjoinRoot.of (quarticPoly (tripleValue a b c)) q * B j)) k =
        if j = k then q else 0 := fun q j k ↦ by
    rw [← AdjoinRoot.algebraMap_eq, ← Algebra.smul_def, map_smul, Finsupp.coe_smul,
      Pi.smul_apply, hrep j k, smul_eq_mul]
    split_ifs <;> simp
  have hrep_rat : ∀ (q : ℚ) (k : Fin 4),
      (B.repr (AdjoinRoot.of (quarticPoly (tripleValue a b c)) q)) k =
        if (0 : Fin 4) = k then q else 0 := fun q k ↦ by
    simpa [h0] using hrep_smul q 0 k
  fin_cases i <;> dsimp
  · rw [h0, one_mul, one_mul, one_mul, one_mul, ← h0, hrep 0 0, hrep 1 1, hrep 2 2, hrep 3 3]
    norm_num
  · rw [h1, h0, h2, h3]
    have h10 : alphaGen b c (tripleValue a b c) * 1 = B 1 := by rw [mul_one, ← h1]
    have h11 : alphaGen b c (tripleValue a b c) * alphaGen b c (tripleValue a b c) =
        AdjoinRoot.of (quarticPoly (tripleValue a b c)) ((a * c : ℚ)) := by
      rw [← sq, alphaGen_sq hb hc]
    have h12 : alphaGen b c (tripleValue a b c) * betaGen (tripleValue a b c) =
        AdjoinRoot.of (quarticPoly (tripleValue a b c)) (c : ℚ) * B 3 := by
      rw [alphaGen_mul_betaGen hc, h3]
    have h13 : alphaGen b c (tripleValue a b c) * gammaGen b c (tripleValue a b c) =
        AdjoinRoot.of (quarticPoly (tripleValue a b c)) (a : ℚ) * B 2 := by
      rw [alphaGen_mul_gammaGen hb hc, h2]
    rw [h10, h11, h12, h13, hrep 1 0, hrep_rat _ 1, hrep_smul _ 3 2, hrep_smul _ 2 3]
    norm_num
  · rw [h2, h0, h1, h3]
    have h20 : betaGen (tripleValue a b c) * 1 = B 2 := by rw [mul_one, ← h2]
    have h21 : betaGen (tripleValue a b c) * alphaGen b c (tripleValue a b c) =
        AdjoinRoot.of (quarticPoly (tripleValue a b c)) (c : ℚ) * B 3 := by
      rw [mul_comm, alphaGen_mul_betaGen hc, h3]
    have h22 : betaGen (tripleValue a b c) * betaGen (tripleValue a b c) =
        AdjoinRoot.of (quarticPoly (tripleValue a b c)) ((b * c : ℚ)) * B 1 := by
      rw [← sq, betaGen_sq_eq hb hc, h1]
    have h23 : betaGen (tripleValue a b c) * gammaGen b c (tripleValue a b c) =
        AdjoinRoot.of (quarticPoly (tripleValue a b c)) ((a * b * c : ℚ)) := by
      rw [betaGen_mul_gammaGen hb hc]
    rw [h20, h21, h22, h23, hrep 2 0, hrep_smul _ 3 1, hrep_smul _ 1 2, hrep_rat _ 3]
    norm_num
  · rw [h3, h0, h1, h2]
    have h30 : gammaGen b c (tripleValue a b c) * 1 = B 3 := by rw [mul_one, ← h3]
    have h31 : gammaGen b c (tripleValue a b c) * alphaGen b c (tripleValue a b c) =
        AdjoinRoot.of (quarticPoly (tripleValue a b c)) (a : ℚ) * B 2 := by
      rw [mul_comm, alphaGen_mul_gammaGen hb hc, h2]
    have h32 : gammaGen b c (tripleValue a b c) * betaGen (tripleValue a b c) =
        AdjoinRoot.of (quarticPoly (tripleValue a b c)) ((a * b * c : ℚ)) := by
      rw [mul_comm, betaGen_mul_gammaGen hb hc]
    have h33 : gammaGen b c (tripleValue a b c) * gammaGen b c (tripleValue a b c) =
        AdjoinRoot.of (quarticPoly (tripleValue a b c)) ((a * b : ℚ)) * B 1 := by
      rw [← sq, gammaGen_sq hb hc, h1]
    rw [h30, h31, h32, h33, hrep 3 0, hrep_smul _ 2 1, hrep_rat _ 2, hrep_smul _ 1 3]
    norm_num

end Papers.arxiv_2506_23766
