module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mrinal Kanti Bose, Abhay Kumar Singh,
   "Weight distributions of two classes of linear codes with few weights derived from Weil
   sums", arXiv:2510.25578 (v2), https://arxiv.org/abs/2510.25578. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_25578.CodeDuCounts
public import PaperLib.InformationTheory.Coding.PlotkinGriesmer
public import TauCeti.InformationTheory.Coding.MinimumDistance.Basic
public import TauCeti.InformationTheory.Coding.Weight.Enumerator

import Mathlib.FieldTheory.Finite.Basic
import Papers.arxiv_2510_25578.Partitions
import Papers.arxiv_2510_25578.RootTrace

/-!
# Base Helpers for `C_{D_u}` Weight Distributions and Griesmer Optimality

Provides arithmetic bounds, `ℝ` table bridge lemmas, code length, kernel triviality, dimension
(`finrank_tracePairCode_definingSetD1`), and weight-distribution/enumerator assembly helpers for
`Papers.arxiv_2510_25578.CodeDu`.

## Source correspondence

* `main.tex`: Section 3.
-/

public section

namespace Papers.arxiv_2510_25578

open Finset

/-! ### 1. Arithmetic Bounds, Power Identities, and `ℝ` Table Bridges -/

section ArithmeticAndRealTables

lemma pow_pred_le_pow {ℓ k : ℕ} (hℓ : ℓ.Prime) (hk : 0 < k) : ℓ ≤ ℓ ^ k :=
  (pow_one ℓ).symm.le.trans (Nat.pow_le_pow_right hℓ.pos hk)

private lemma pow_pred_eq_mul_du {ℓ k : ℕ} (hk : 0 < k) : ℓ ^ k = ℓ * ℓ ^ (k - 1) := by
  rw [← pow_succ', Nat.sub_add_cancel hk]

lemma pow_two_eTot_sub_one_eq_mul {p ℓ k : ℕ} (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2) (hk : 0 < k) :
    p ^ (2 * eTot ℓ k - 1) = p * p ^ (2 * eTot ℓ k - 2) := by
  have := two_le_eTot hℓ hℓ2 hk; rw [← pow_succ']; congr 1; omega

lemma pow_two_eTot_sub_one_eq_mul_pow {p ℓ k : ℕ} (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2)
    (hk : 0 < k) : p ^ (2 * eTot ℓ k - 1) = p ^ (eTot ℓ k - 1) * p ^ eTot ℓ k := by
  have := two_le_eTot hℓ hℓ2 hk; rw [← pow_add]; congr 1; omega

private lemma pow_eTot_sub_one_sq {p ℓ k : ℕ} (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2) (hk : 0 < k) :
    p ^ (eTot ℓ k - 1) * p ^ (eTot ℓ k - 1) = p ^ (2 * eTot ℓ k - 2) := by
  have := two_le_eTot hℓ hℓ2 hk; rw [← pow_add]; congr 1; omega

private lemma pow_eHalf_mul_sub_one {p ℓ k : ℕ} (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2) (hk : 0 < k) :
    p ^ eHalf ℓ k * p ^ (eHalf ℓ k - 1) = p ^ (eTot ℓ k - 1) := by
  have := eHalf_pos hℓ hℓ2 hk; have := two_mul_eHalf hℓ hℓ2 hk; rw [← pow_add]; congr 1; omega

lemma pow_two_sub_pow_pred {p ℓ k : ℕ} (hp : p.Prime) (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2)
    (hk : 0 < k) :
    p ^ (2 * eTot ℓ k - 2) * (p - 1) + p ^ (2 * eTot ℓ k - 2) = p ^ (2 * eTot ℓ k - 1) := by
  rw [pow_two_eTot_sub_one_eq_mul hℓ hℓ2 hk, Nat.mul_sub, mul_one, mul_comm p]
  exact Nat.sub_add_cancel (Nat.le_mul_of_pos_right _ hp.pos)

lemma two_mul_ell_mul_expN_lt {p ℓ k : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hℓ : ℓ.Prime)
    (hℓ2 : ℓ ≠ 2) (hpℓ : p ≠ ℓ) (hk : 0 < k) (hord : orderOf (p : ZMod (2 * ℓ ^ k)) = eTot ℓ k) :
    2 * ℓ * expN p ℓ k < p ^ eTot ℓ k := by
  have h1 := two_mul_pow_mul_expN hp hp2 hℓ hℓ2 hpℓ hk hord
  have hle : 2 * ℓ * expN p ℓ k ≤ 2 * ℓ ^ k * expN p ℓ k := by
    rw [mul_assoc 2 ℓ, mul_assoc 2 (ℓ ^ k)]
    exact Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right _ (pow_pred_le_pow hℓ hk))
  have := Nat.one_le_pow (eTot ℓ k) p hp.pos; omega

private lemma mul_expN_lt {p ℓ k c : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2)
    (hpℓ : p ≠ ℓ) (hk : 0 < k) (hord : orderOf (p : ZMod (2 * ℓ ^ k)) = eTot ℓ k) (hcℓ : c ≤ ℓ) :
    c * expN p ℓ k < p ^ eTot ℓ k := by
  have h1 := two_mul_ell_mul_expN_lt hp hp2 hℓ hℓ2 hpℓ hk hord
  have := Nat.mul_le_mul_right (expN p ℓ k) hcℓ; rw [mul_assoc 2 ℓ] at h1; omega

lemma two_mul_ell_sub_one_expN_lt {p ℓ k : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hℓ : ℓ.Prime)
    (hℓ2 : ℓ ≠ 2) (hpℓ : p ≠ ℓ) (hk : 0 < k) (hord : orderOf (p : ZMod (2 * ℓ ^ k)) = eTot ℓ k) :
    (ℓ - 1) * (2 * expN p ℓ k) < p ^ eTot ℓ k := by
  have h1 := two_mul_ell_mul_expN_lt hp hp2 hℓ hℓ2 hpℓ hk hord
  have : (ℓ - 1) * (2 * expN p ℓ k) ≤ 2 * ℓ * expN p ℓ k :=
    (Nat.mul_le_mul_right _ (Nat.sub_le ℓ 1)).trans_eq (by ring)
  omega

lemma two_mul_ell_sParam_le {p ℓ k : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hℓ : ℓ.Prime)
    (hℓ2 : ℓ ≠ 2) (hpℓ : p ≠ ℓ) (hk : 0 < k) (hord : orderOf (p : ZMod (2 * ℓ ^ k)) = eTot ℓ k) :
    2 * ℓ * sParam p ℓ k ≤ p ^ eHalf ℓ k + 1 := by
  have h := two_mul_pow_mul_sParam hp hp2 hℓ hℓ2 hpℓ hk hord
  have : 2 * ℓ * sParam p ℓ k ≤ 2 * ℓ ^ k * sParam p ℓ k := by
    rw [mul_assoc 2 ℓ, mul_assoc 2 (ℓ ^ k)]
    exact Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right _ (pow_pred_le_pow hℓ hk))
  omega

lemma two_mul_ell_sub_one_sParam_lt {p ℓ k : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2) (hpℓ : p ≠ ℓ) (hk : 0 < k)
    (hord : orderOf (p : ZMod (2 * ℓ ^ k)) = eTot ℓ k) :
    (ℓ - 1) * (2 * sParam p ℓ k) < p ^ eHalf ℓ k := by
  have h := two_mul_ell_sParam_le hp hp2 hℓ hℓ2 hpℓ hk hord
  have hs := sParam_pos hp hp2 hℓ hℓ2 hpℓ hk hord
  have hmul : (ℓ - 1) * (2 * sParam p ℓ k) + 2 * sParam p ℓ k = 2 * ℓ * sParam p ℓ k := by
    zify [hℓ.one_lt.le]; ring
  omega

lemma two_mul_ell_sParam_lt_of_two_le_k {p ℓ k : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2) (hpℓ : p ≠ ℓ) (hk2 : 2 ≤ k)
    (hord : orderOf (p : ZMod (2 * ℓ ^ k)) = eTot ℓ k) : 2 * ℓ * sParam p ℓ k < p ^ eHalf ℓ k := by
  have h := two_mul_pow_mul_sParam hp hp2 hℓ hℓ2 hpℓ (by omega) hord
  have hs := sParam_pos hp hp2 hℓ hℓ2 hpℓ (by omega) hord
  have hpow : 3 ≤ ℓ ^ (k - 1) :=
    (by have := hℓ.two_le; omega : 3 ≤ ℓ).trans (pow_pred_le_pow hℓ (by omega))
  rw [pow_pred_eq_mul_du (by omega : 0 < k)] at h
  have hmul : 3 * (2 * ℓ * sParam p ℓ k) ≤ p ^ eHalf ℓ k + 1 :=
    (Nat.mul_le_mul_right _ hpow).trans_eq (by rw [← h]; ring)
  have hpos : 0 < 2 * ℓ * sParam p ℓ k := Nat.mul_pos (Nat.mul_pos two_pos hℓ.pos) hs; omega

private lemma ell_mul_sParam_lt {p ℓ k : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hℓ : ℓ.Prime)
    (hℓ2 : ℓ ≠ 2) (hpℓ : p ≠ ℓ) (hk : 0 < k) (hord : orderOf (p : ZMod (2 * ℓ ^ k)) = eTot ℓ k) :
    ℓ * sParam p ℓ k < p ^ eHalf ℓ k := by
  have h : 2 * (ℓ * sParam p ℓ k) ≤ p ^ eHalf ℓ k + 1 := by
    simpa only [mul_assoc] using two_mul_ell_sParam_le hp hp2 hℓ hℓ2 hpℓ hk hord
  have := hp.two_le
  have h3 : 3 ≤ p ^ eHalf ℓ k := (by omega : 3 ≤ p).trans
    ((pow_one p).symm.le.trans (Nat.pow_le_pow_right hp.pos (eHalf_pos hℓ hℓ2 hk)))
  omega

lemma mod_eq_one_data {p ℓ k : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hℓ : ℓ.Prime)
    (hℓ2 : ℓ ≠ 2) (hk : 0 < k) (hmod : ℓ % p = 1) : 4 ≤ eTot ℓ k ∧ 2 * p + 1 ≤ ℓ := by
  have := hp.two_le; have := hℓ.two_le
  have hℓ_odd : ℓ % 2 = 1 := Nat.odd_iff.mp (hℓ.odd_of_ne_two hℓ2)
  have hdvd_p : p ∣ ℓ - 1 := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub hℓ.one_lt.le, Nat.cast_one,
      ← ZMod.natCast_mod, hmod, Nat.cast_one, sub_self]
  have hcop : Nat.Coprime 2 p := Nat.prime_two.coprime_iff_not_dvd.mpr fun h ↦
    hp2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h).symm
  have hle := Nat.le_of_dvd (by omega)
    (hcop.mul_dvd_of_dvd_of_dvd (Nat.dvd_of_mod_eq_zero (by omega)) hdvd_p)
  rw [eTot_eq hℓ hk]
  exact ⟨Nat.le_trans (by omega : 4 ≤ ℓ - 1)
    (Nat.le_mul_of_pos_right _ (Nat.one_le_pow _ _ hℓ.pos)), by omega⟩

lemma two_le_k_data {ℓ k : ℕ} (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2) (hk2 : 2 ≤ k) :
    4 ≤ eTot ℓ k := by
  have := hℓ.two_le; rw [eTot_eq hℓ (by omega)]
  exact Nat.le_trans (by decide : 4 ≤ 2 * 3)
    (Nat.mul_le_mul (by omega) ((by omega : 3 ≤ ℓ).trans (pow_pred_le_pow hℓ (by omega))))

lemma case5_params {p ℓ k : ℕ} [Fact p.Prime] (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2)
    (hpℓ : p ≠ ℓ) (hk : 0 < k) {u : ZMod p}
    (hu5 : (u = (eTot ℓ k : ZMod p) ∧ (eTot ℓ k : ZMod p) = ((ℓ ^ (k - 1) : ℕ) : ZMod p)) ∨
      (u = -(eTot ℓ k : ZMod p) ∧ -(eTot ℓ k : ZMod p) = -((ℓ ^ (k - 1) : ℕ) : ZMod p))) :
    (eTot ℓ k : ZMod p) = ((ℓ ^ (k - 1) : ℕ) : ZMod p) ∧ p + 2 ≤ ℓ ∧ 4 ≤ eTot ℓ k := by
  have hp : p.Prime := Fact.out
  have heq : (eTot ℓ k : ZMod p) = ((ℓ ^ (k - 1) : ℕ) : ZMod p) := by
    rcases hu5 with ⟨_, h⟩ | ⟨_, h⟩ <;> [exact h; exact neg_inj.mp h]
  have hpow_ne : ((ℓ ^ (k - 1) : ℕ) : ZMod p) ≠ 0 := fun h0 ↦ by
    rw [ZMod.natCast_eq_zero_iff] at h0
    exact hpℓ ((Nat.prime_dvd_prime_iff_eq hp hℓ).mp (hp.dvd_of_dvd_pow h0))
  have h1' : ((ℓ : ZMod p) - 1) * ((ℓ ^ (k - 1) : ℕ) : ZMod p) =
      1 * ((ℓ ^ (k - 1) : ℕ) : ZMod p) := by
    simpa [eTot_eq hℓ hk, Nat.cast_sub hℓ.one_lt.le] using heq
  have hℓ_mod2 : (ℓ : ZMod p) = 2 := by
    have hsub1 : (ℓ : ZMod p) - 1 = 1 := mul_right_cancel₀ hpow_ne h1'; linear_combination hsub1
  have hℓ3 : ℓ ≠ 3 := fun h ↦ one_ne_zero
    (by subst h; linear_combination hℓ_mod2 : (1 : ZMod p) = 0)
  have hℓ4 : ℓ ≠ 4 := fun h ↦ absurd (h ▸ hℓ) (by decide)
  have := hℓ.two_le
  have hdvd : p ∣ ℓ - 2 := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub (by omega : 2 ≤ ℓ), Nat.cast_ofNat]
    linear_combination hℓ_mod2
  have hle := Nat.le_of_dvd (by omega) hdvd; refine ⟨heq, by omega, ?_⟩
  rw [eTot_eq hℓ hk]
  exact Nat.le_trans (by decide : 4 ≤ 4 * 1)
    (Nat.mul_le_mul (by omega) (Nat.one_le_pow _ _ hℓ.pos))

private lemma real_sqrt_pow_eTot_real (p ℓ k : ℕ) (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2) (hk : 0 < k) :
    Real.sqrt ((p : ℝ) ^ eTot ℓ k) = (p : ℝ) ^ eHalf ℓ k := by
  rw [show (p : ℝ) ^ eTot ℓ k = ((p : ℝ) ^ eHalf ℓ k) ^ 2 by
    rw [← pow_mul, mul_comm, two_mul_eHalf hℓ hℓ2 hk], Real.sqrt_sq (by positivity)]

private lemma expN_eq_div_real {p ℓ k : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hℓ : ℓ.Prime)
    (hℓ2 : ℓ ≠ 2) (hpℓ : p ≠ ℓ) (hk : 0 < k) (hord : orderOf (p : ZMod (2 * ℓ ^ k)) = eTot ℓ k) :
    (expN p ℓ k : ℝ) = ((p : ℝ) ^ eTot ℓ k - 1) / (2 * (ℓ : ℝ) ^ k) := by
  have hne : (2 : ℝ) * (ℓ : ℝ) ^ k ≠ 0 := by positivity [hℓ.pos]
  have hcast : (2 : ℝ) * (ℓ : ℝ) ^ k * expN p ℓ k = (p : ℝ) ^ eTot ℓ k - 1 := by
    exact_mod_cast (by rw [two_mul_pow_mul_expN hp hp2 hℓ hℓ2 hpℓ hk hord,
      Nat.cast_sub (Nat.one_le_pow _ _ hp.pos), Nat.cast_pow, Nat.cast_one] :
      ((2 * ℓ ^ k * expN p ℓ k : ℕ) : ℝ) = (p : ℝ) ^ eTot ℓ k - 1)
  rw [eq_div_iff hne]; linear_combination hcast

private lemma sParam_eq_sqrt_div_real {p ℓ k : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hℓ : ℓ.Prime)
    (hℓ2 : ℓ ≠ 2) (hpℓ : p ≠ ℓ) (hk : 0 < k) (hord : orderOf (p : ZMod (2 * ℓ ^ k)) = eTot ℓ k) :
    (sParam p ℓ k : ℝ) = (Real.sqrt ((p : ℝ) ^ eTot ℓ k) + 1) / (2 * (ℓ : ℝ) ^ k) := by
  rw [real_sqrt_pow_eTot_real p ℓ k hℓ hℓ2 hk]
  have hne : (2 : ℝ) * (ℓ : ℝ) ^ k ≠ 0 := by positivity [hℓ.pos]
  have hcast : (2 : ℝ) * (ℓ : ℝ) ^ k * sParam p ℓ k = (p : ℝ) ^ eHalf ℓ k + 1 := by
    exact_mod_cast two_mul_pow_mul_sParam hp hp2 hℓ hℓ2 hpℓ hk hord
  rw [eq_div_iff hne]; linear_combination hcast

lemma pow_eTot_sub_one_mul_pow_eHalf_le {p ℓ k : ℕ} (hp : p.Prime) (hℓ : ℓ.Prime)
    (hℓ2 : ℓ ≠ 2) (hk : 0 < k) : p ^ (eTot ℓ k - 1) * p ^ eHalf ℓ k ≤ p ^ (2 * eTot ℓ k - 2) := by
  have := two_le_eTot hℓ hℓ2 hk; have := eHalf_pos hℓ hℓ2 hk; have := two_mul_eHalf hℓ hℓ2 hk
  rw [← pow_add]; exact Nat.pow_le_pow_right hp.pos (by omega)

private lemma pow_eTot_sub_one_mul_pow_eHalf_lt_of_four_le {p ℓ k : ℕ} (hp : p.Prime)
    (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2) (hk : 0 < k) (he4 : 4 ≤ eTot ℓ k) :
    p ^ (eTot ℓ k - 1) * p ^ eHalf ℓ k < p ^ (2 * eTot ℓ k - 2) := by
  have := two_mul_eHalf hℓ hℓ2 hk; rw [← pow_add]; exact Nat.pow_lt_pow_right hp.one_lt (by omega)

end ArithmeticAndRealTables

/-! ### 2. Code Length, Trivial Kernel, and Dimension (`Le8` and `Th1`) -/

section KernelAndDimension

private lemma ite_lt {P : Prop} {d : Decidable P} {a b bound : ℕ}
    (ha : a < bound) (hb : b < bound) : @ite ℕ P d a b < bound := by split <;> assumption

private lemma ite_le {P : Prop} {d : Decidable P} {a b bound : ℕ}
    (ha : a ≤ bound) (hb : b ≤ bound) : @ite ℕ P d a b ≤ bound := by split <;> assumption

/-- Strict positivity $|D_u| > 0$ under the standing primitive-root hypotheses. -/
theorem card_definingSetD1_pos {p ℓ k : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (hℓ : ℓ.Prime)
    (hℓ2 : ℓ ≠ 2) (hpℓ : p ≠ ℓ) (hk : 0 < k)
    (hord : orderOf (p : ZMod (2 * ℓ ^ k)) = eTot ℓ k) {Fq : Type*} [Field Fq] [Fintype Fq]
    [DecidableEq Fq] [Algebra (ZMod p) Fq] (hcard : Fintype.card Fq = p ^ eTot ℓ k)
    (u : ZMod p) : 0 < (definingSetD1 p ℓ k (Fq := Fq) u).card :=
  definingSetD1_card_pos_of_ord hp2 hℓ hℓ2 hpℓ hk hord hcard u

/-- Unconditionally across all $u \in \mathbb{F}_p$ and $(\gamma, \delta) \neq (0, 0)$,
$N_{\gamma,\delta}^{(1)} < |D_u|$. -/
theorem countCodewordZero1_lt_card {p ℓ k : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (hℓ : ℓ.Prime)
    (hℓ2 : ℓ ≠ 2) (hpℓ : p ≠ ℓ) (hk : 0 < k)
    (hord : orderOf (p : ZMod (2 * ℓ ^ k)) = eTot ℓ k) {Fq : Type*} [Field Fq] [Fintype Fq]
    [DecidableEq Fq] [Algebra (ZMod p) Fq] (hcard : Fintype.card Fq = p ^ eTot ℓ k)
    (u : ZMod p) {γ δ : Fq} (hgd : (γ, δ) ≠ (0, 0)) :
    countCodewordZero1 p ℓ k u γ δ < (definingSetD1 p ℓ k (Fq := Fq) u).card := by
  have : CharP Fq p := (Algebra.charP_iff (ZMod p) Fq p).mp inferInstance
  have hp : p.Prime := Fact.out; have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have he := two_le_eTot hℓ hℓ2 hk; have hpe1_pos : 0 < p ^ (eTot ℓ k - 1) := Nat.pow_pos hp.pos
  have hpow_er := pow_eTot_sub_one_mul_pow_eHalf_le hp hℓ hℓ2 hk
  have hpe1_lt : p ^ (eTot ℓ k - 1) < p ^ (2 * eTot ℓ k - 2) :=
    Nat.pow_lt_pow_right hp.one_lt (by omega)
  have h3A : 3 * p ^ (2 * eTot ℓ k - 2) ≤ p ^ (2 * eTot ℓ k - 1) := by
    rw [pow_two_eTot_sub_one_eq_mul hℓ hℓ2 hk]; exact Nat.mul_le_mul_right _ hp3
  obtain ⟨α, hα_gen⟩ := IsCyclic.exists_generator (α := Fqˣ)
  have hα : Subgroup.zpowers α = ⊤ := eq_top_iff.mpr fun x _ ↦ hα_gen x
  rw [card_definingSetD1_of_ord hp2 hℓ hℓ2 hpℓ hk hord hcard u]
  by_cases hu : u = 0
  · subst hu
    have h2ℓs_le : p ^ (eTot ℓ k - 1) * (2 * ℓ * sParam p ℓ k) ≤
        p ^ (2 * eTot ℓ k - 2) + p ^ (eTot ℓ k - 1) :=
      (Nat.mul_le_mul_left _ (two_mul_ell_sParam_le hp hp2 hℓ hℓ2 hpℓ hk hord)).trans
        (by rw [mul_add, mul_one]; exact Nat.add_le_add_right hpow_er _)
    have h2ℓ1s_lt : p ^ (eTot ℓ k - 1) * (ℓ - 1) * (2 * sParam p ℓ k) <
        p ^ (2 * eTot ℓ k - 2) := by
      rw [mul_assoc]
      exact ((Nat.mul_lt_mul_left hpe1_pos).mpr
        (two_mul_ell_sub_one_sParam_lt hp hp2 hℓ hℓ2 hpℓ hk hord)).trans_le hpow_er
    have hNpos := expN_pos hp hp2 hℓ hℓ2 hpℓ hk hord
    have hℓ3 : 3 ≤ ℓ := by have := hℓ.two_le; omega
    have hpos1 : 0 < p ^ (eTot ℓ k - 1) * (ℓ - 1) * (2 * expN p ℓ k) :=
      Nat.mul_pos (Nat.mul_pos hpe1_pos (by omega)) (Nat.mul_pos two_pos hNpos)
    have hpos2 : 0 < p ^ (eTot ℓ k - 1) * (2 * ℓ * expN p ℓ k) :=
      Nat.mul_pos hpe1_pos (Nat.mul_pos (Nat.mul_pos two_pos hℓ.pos) hNpos)
    simp only [↓reduceIte, countCodewordZero1_zero_nat hp2 hℓ hℓ2 hpℓ hk hord hcard hα hgd]
    (repeat' apply ite_lt) <;> omega
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hu)]
    have hZ := countCodewordZero1_ne_zero_nat hp2 hℓ hℓ2 hpℓ hk hord hcard hα hu hgd
    dsimp only at hZ; rw [hZ]
    have h2N := two_mul_ell_mul_expN_lt hp hp2 hℓ hℓ2 hpℓ hk hord; rw [mul_assoc 2 ℓ] at h2N
    have hb2 : p ^ (eTot ℓ k - 1) * ℓ * expN p ℓ k < p ^ (2 * eTot ℓ k - 1) := by
      rw [pow_two_eTot_sub_one_eq_mul_pow hℓ hℓ2 hk, mul_assoc]
      exact Nat.mul_lt_mul_of_pos_left (by omega) hpe1_pos
    have hb1 : p ^ (eTot ℓ k - 1) * expN p ℓ k ≤ p ^ (eTot ℓ k - 1) * ℓ * expN p ℓ k := by
      rw [mul_assoc]; exact Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ hℓ.pos)
    have hb3 : p ^ (eTot ℓ k - 1) * (ℓ - 1) * expN p ℓ k ≤
        p ^ (eTot ℓ k - 1) * ℓ * expN p ℓ k :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
    have h2pe : 2 * p ^ (2 * eTot ℓ k - 2) < p ^ (2 * eTot ℓ k - 1) := by omega
    apply ite_lt _ (by omega); apply ite_lt
    · (repeat' apply ite_lt) <;> omega
    · refine lt_of_le_of_lt ?_ h2pe; (repeat' apply ite_le) <;> omega

/-- Positive Hamming weight of `tracePairMap p (definingSetD1 p ℓ k u) (γ, δ)` for every
$(\gamma, \delta) \neq (0, 0)$. -/
theorem hammingNorm_tracePairMap_definingSetD1_pos {p ℓ k : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2) (hpℓ : p ≠ ℓ) (hk : 0 < k)
    (hord : orderOf (p : ZMod (2 * ℓ ^ k)) = eTot ℓ k) {Fq : Type*} [Field Fq] [Fintype Fq]
    [DecidableEq Fq] [Algebra (ZMod p) Fq] (hcard : Fintype.card Fq = p ^ eTot ℓ k)
    (u : ZMod p) {γ δ : Fq} (hgd : (γ, δ) ≠ (0, 0)) :
    0 < hammingNorm (tracePairMap p (definingSetD1 p ℓ k (Fq := Fq) u) (γ, δ)) := by
  rw [hammingNorm_tracePairMap_eq_card_sub, ← countCodewordZero1_def]
  exact Nat.sub_pos_of_lt (countCodewordZero1_lt_card hp2 hℓ hℓ2 hpℓ hk hord hcard u hgd)

/-- Kernel triviality of `tracePairMap p (definingSetD1 p ℓ k u)` for all $u \in \mathbb{F}_p$. -/
theorem tracePairMap_definingSetD1_ne_zero {p ℓ k : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2) (hpℓ : p ≠ ℓ) (hk : 0 < k)
    (hord : orderOf (p : ZMod (2 * ℓ ^ k)) = eTot ℓ k) {Fq : Type*} [Field Fq] [Fintype Fq]
    [DecidableEq Fq] [Algebra (ZMod p) Fq] (hcard : Fintype.card Fq = p ^ eTot ℓ k)
    (u : ZMod p) {γ δ : Fq} (hgd : (γ, δ) ≠ (0, 0)) :
    tracePairMap p (definingSetD1 p ℓ k (Fq := Fq) u) (γ, δ) ≠ 0 :=
  hammingNorm_pos_iff.mp
    (hammingNorm_tracePairMap_definingSetD1_pos hp2 hℓ hℓ2 hpℓ hk hord hcard u hgd)

/-- Dimension of $\mathcal{C}_{D_u}$ over $\mathbb{F}_p$: $\dim = 2e$, unconditionally. -/
theorem finrank_tracePairCode_definingSetD1 {p ℓ k : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2) (hpℓ : p ≠ ℓ) (hk : 0 < k)
    (hord : orderOf (p : ZMod (2 * ℓ ^ k)) = eTot ℓ k) {Fq : Type*} [Field Fq] [Fintype Fq]
    [DecidableEq Fq] [Algebra (ZMod p) Fq] (hcard : Fintype.card Fq = p ^ eTot ℓ k)
    (u : ZMod p) :
    Module.finrank (ZMod p) (tracePairCode p (definingSetD1 p ℓ k (Fq := Fq) u)) = 2 * eTot ℓ k :=
  finrank_tracePairCode_eq hcard (definingSetD1 p ℓ k (Fq := Fq) u) fun _ _ hgd ↦
    tracePairMap_definingSetD1_ne_zero hp2 hℓ hℓ2 hpℓ hk hord hcard u hgd

end KernelAndDimension

/-! ### 3. Shared Partition-Fiber and Weight-Enumerator Helpers -/

section WeightHelpers

lemma ite_true_eq {α : Sort*} {P : Prop} [Decidable P] {a b : α} (h : P) :
    (if P then a else b) = a := ite_eq_left_iff.mpr fun hn ↦ absurd h hn

lemma ite_false_eq {α : Sort*} {P : Prop} [Decidable P] {a b : α} (h : ¬ P) :
    (if P then a else b) = b := ite_eq_right_iff.mpr fun hp ↦ absurd hp h

lemma prod_ne_zero_of_zmod {p : ℕ} [Fact p.Prime] {Fq : Type*} [Field Fq]
    [Algebra (ZMod p) Fq] {γ : Fq} (δ : Fq)
    (hγ : ∃ g : ZMod p, g ≠ 0 ∧ algebraMap (ZMod p) Fq g = γ) : (γ, δ) ≠ (0, 0) := by
  rintro h; rcases hγ with ⟨g, hg, hgγ⟩
  exact hg
    ((map_eq_zero_iff _ (algebraMap (ZMod p) Fq).injective).mp (hgγ.trans (congrArg Prod.fst h)))

lemma card_coe_definingSetD1_zero {p ℓ k : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2) (hpℓ : p ≠ ℓ) (hk : 0 < k)
    (hord : orderOf (p : ZMod (2 * ℓ ^ k)) = eTot ℓ k) {Fq : Type*} [Field Fq] [Fintype Fq]
    [DecidableEq Fq] [Algebra (ZMod p) Fq] (hcard : Fintype.card Fq = p ^ eTot ℓ k) :
    Fintype.card ↥(definingSetD1 p ℓ k (Fq := Fq) 0) = p ^ (2 * eTot ℓ k - 1) - 1 := by
  rw [Fintype.card_coe, card_definingSetD1_of_ord hp2 hℓ hℓ2 hpℓ hk hord hcard 0]; simp

lemma card_coe_definingSetD1_ne_zero {p ℓ k : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2) (hpℓ : p ≠ ℓ) (hk : 0 < k)
    (hord : orderOf (p : ZMod (2 * ℓ ^ k)) = eTot ℓ k) {Fq : Type*} [Field Fq] [Fintype Fq]
    [DecidableEq Fq] [Algebra (ZMod p) Fq] (hcard : Fintype.card Fq = p ^ eTot ℓ k)
    {u : ZMod p} (hu : u ≠ 0) :
    Fintype.card ↥(definingSetD1 p ℓ k (Fq := Fq) u) = p ^ (2 * eTot ℓ k - 1) := by
  rw [Fintype.card_coe, card_definingSetD1_of_ord hp2 hℓ hℓ2 hpℓ hk hord hcard u, ite_false_eq hu]

private lemma card_zmod_nonzero_image (p : ℕ) [Fact p.Prime] {Fq : Type*} [Field Fq]
    [Fintype Fq] [DecidableEq Fq] [Algebra (ZMod p) Fq] :
    #{γ : Fq | ∃ g : ZMod p, g ≠ 0 ∧ algebraMap (ZMod p) Fq g = γ} = p - 1 := by
  classical
  rw [show (#{γ : Fq | ∃ g : ZMod p, g ≠ 0 ∧ algebraMap (ZMod p) Fq g = γ}) =
      ((Finset.univ.erase (0 : ZMod p)).image (algebraMap (ZMod p) Fq)).card by
        congr 1; ext; simp,
    Finset.card_image_of_injective _ (algebraMap (ZMod p) Fq).injective,
    Finset.card_erase_of_mem (Finset.mem_univ (0 : ZMod p)), Finset.card_univ, ZMod.card]

private lemma card_prod_zmod_nonzero (p : ℕ) [Fact p.Prime] {Fq : Type*} [Field Fq]
    [Fintype Fq] [Algebra (ZMod p) Fq] (Q : Fq → Prop) [DecidablePred Q]
    [DecidablePred fun γ : Fq ↦ ∃ g : ZMod p, g ≠ 0 ∧ algebraMap (ZMod p) Fq g = γ] :
    #{gd : Fq × Fq | (∃ g : ZMod p, g ≠ 0 ∧ algebraMap (ZMod p) Fq g = gd.1) ∧ Q gd.2} =
      (p - 1) * #{d : Fq | Q d} := by
  classical
  have h1 := card_zmod_nonzero_image p (Fq := Fq)
  have h2 : (#{γ : Fq | ∃ g : ZMod p, g ≠ 0 ∧ algebraMap (ZMod p) Fq g = γ} : ℕ) = p - 1 := by
    convert h1
  rw [← h2, ← Finset.card_product]
  convert congrArg Finset.card (show Finset.univ.filter (fun gd : Fq × Fq ↦
      (∃ g : ZMod p, g ≠ 0 ∧ algebraMap (ZMod p) Fq g = gd.1) ∧ Q gd.2) =
    (Finset.univ.filter fun γ : Fq ↦ ∃ g : ZMod p, g ≠ 0 ∧ algebraMap (ZMod p) Fq g = γ) ×ˢ
      Finset.univ.filter Q by ext ⟨_, _⟩; simp)

private lemma card_not_mem_zmod_nonzero {p ℓ k : ℕ} [hp : Fact p.Prime] {Fq : Type*} [Field Fq]
    [Fintype Fq] [DecidableEq Fq] [Algebra (ZMod p) Fq]
    (hcard : Fintype.card Fq = p ^ eTot ℓ k) :
    #{gd : Fq × Fq |
        gd ≠ (0, 0) ∧ ¬ ∃ g : ZMod p, g ≠ 0 ∧ algebraMap (ZMod p) Fq g = gd.1} =
      (p ^ eTot ℓ k - 1) + (p ^ eTot ℓ k - p) * p ^ eTot ℓ k := by
  classical
  let P1 : Fq × Fq → Prop := fun gd ↦
    gd ≠ (0, 0) ∧ ¬ ∃ g : ZMod p, g ≠ 0 ∧ algebraMap (ZMod p) Fq g = gd.1
  have hpart := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fq × Fq))) P1
  have hcompl : Finset.univ.filter (fun gd ↦ ¬ P1 gd) = insert (0, 0) (Finset.univ.filter
      fun gd : Fq × Fq ↦ (∃ g : ZMod p, g ≠ 0 ∧ algebraMap (ZMod p) Fq g = gd.1) ∧ True) := by
    ext ⟨γ, δ⟩; simp [P1, or_iff_not_imp_left]
  have hnot : ((0 : Fq), (0 : Fq)) ∉ Finset.univ.filter (fun gd : Fq × Fq ↦
      (∃ g : ZMod p, g ≠ 0 ∧ algebraMap (ZMod p) Fq g = gd.1) ∧ True) := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_true]
    rintro ⟨g, hg, h⟩; exact hg ((map_eq_zero_iff _ (algebraMap (ZMod p) Fq).injective).mp h)
  rw [hcompl, Finset.card_insert_of_notMem hnot, card_prod_zmod_nonzero p (fun _ : Fq ↦ True),
    show #{d : Fq | True} = p ^ eTot ℓ k by simp [hcard], Finset.card_univ, Fintype.card_prod,
    hcard] at hpart
  have := hp.out.two_le; have hp1 : 1 ≤ p ^ eTot ℓ k := Nat.one_le_pow _ _ hp.out.pos
  rcases eq_or_ne (eTot ℓ k) 0 with he0 | he0
  · simp [he0] at hpart; omega
  · have hp_le : p ≤ p ^ eTot ℓ k := by
      simpa using Nat.pow_le_pow_right hp.out.pos (Nat.pos_of_ne_zero he0)
    zify [hp1, hp.out.pos, hp_le] at hpart ⊢; linear_combination hpart

private lemma weightDistribution_of_five_pieces {p ℓ k : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2) (hpℓ : p ≠ ℓ) (hk : 0 < k)
    (hord : orderOf (p : ZMod (2 * ℓ ^ k)) = eTot ℓ k) {Fq : Type*} [Field Fq] [Fintype Fq]
    [DecidableEq Fq] [Algebra (ZMod p) Fq] (hcard : Fintype.card Fq = p ^ eTot ℓ k)
    (u : ZMod p) {α : Fqˣ} (hα : Subgroup.zpowers α = ⊤) (Q : Finset ℕ) (hQ : Q ⊆ PSet ℓ k)
    (w₁ w₂ w₃ w₄ : ℕ)
    (hw₁ : ∀ γ δ : Fq, (∃ g : ZMod p, g ≠ 0 ∧ algebraMap (ZMod p) Fq g = γ) → δ = 0 →
      hammingNorm (tracePairMap p (definingSetD1 p ℓ k (Fq := Fq) u) (γ, δ)) = w₁)
    (hw₂ : ∀ γ δ : Fq, (∃ g : ZMod p, g ≠ 0 ∧ algebraMap (ZMod p) Fq g = γ) → δ ≠ 0 →
      negIndMod ℓ k α δ ∈ Q →
      hammingNorm (tracePairMap p (definingSetD1 p ℓ k (Fq := Fq) u) (γ, δ)) = w₂)
    (hw₃ : ∀ γ δ : Fq, (∃ g : ZMod p, g ≠ 0 ∧ algebraMap (ZMod p) Fq g = γ) → δ ≠ 0 →
      negIndMod ℓ k α δ ∉ Q →
      hammingNorm (tracePairMap p (definingSetD1 p ℓ k (Fq := Fq) u) (γ, δ)) = w₃)
    (hw₄ : ∀ γ δ : Fq, (γ, δ) ≠ (0, 0) →
      (¬ ∃ g : ZMod p, g ≠ 0 ∧ algebraMap (ZMod p) Fq g = γ) →
      hammingNorm (tracePairMap p (definingSetD1 p ℓ k (Fq := Fq) u) (γ, δ)) = w₄) (w : ℕ) :
    (tracePairCode p (definingSetD1 p ℓ k (Fq := Fq) u) :
        Set (↥(definingSetD1 p ℓ k (Fq := Fq) u) → ZMod p)).weightDistribution w =
      (if w = 0 then 1 else 0) + (if w = w₁ then p - 1 else 0) +
        (if w = w₂ then (p - 1) * (Q.card * expN p ℓ k) else 0) +
        (if w = w₃ then (p - 1) * ((PSet ℓ k \ Q).card * expN p ℓ k) else 0) +
        (if w = w₄ then (p ^ eTot ℓ k - 1) + (p ^ eTot ℓ k - p) * p ^ eTot ℓ k else 0) := by
  classical
  rw [weightDistribution_tracePairCode_eq _ (fun _ _ hgd ↦
    tracePairMap_definingSetD1_ne_zero hp2 hℓ hℓ2 hpℓ hk hord hcard u hgd) w, Finset.card_filter]
  have heq_if (a : ℕ) : (if a = w then 1 else 0) = (if w = a then 1 else 0) := by
    by_cases h : a = w <;> simp [h, Ne.symm]
  have hpw : ∀ gd : Fq × Fq,
      (if hammingNorm (tracePairMap p (definingSetD1 p ℓ k (Fq := Fq) u) gd) = w then 1 else 0) =
      (if gd = (0, 0) then (if w = 0 then 1 else 0) else 0) +
      (if (∃ g : ZMod p, g ≠ 0 ∧ algebraMap (ZMod p) Fq g = gd.1) ∧ gd.2 = 0 then
        (if w = w₁ then 1 else 0) else 0) +
      (if (∃ g : ZMod p, g ≠ 0 ∧ algebraMap (ZMod p) Fq g = gd.1) ∧ gd.2 ≠ 0 ∧
        negIndMod ℓ k α gd.2 ∈ Q then (if w = w₂ then 1 else 0) else 0) +
      (if (∃ g : ZMod p, g ≠ 0 ∧ algebraMap (ZMod p) Fq g = gd.1) ∧ gd.2 ≠ 0 ∧
        negIndMod ℓ k α gd.2 ∉ Q then (if w = w₃ then 1 else 0) else 0) +
      (if gd ≠ (0, 0) ∧ ¬ ∃ g : ZMod p, g ≠ 0 ∧ algebraMap (ZMod p) Fq g = gd.1 then
        (if w = w₄ then 1 else 0) else 0) := by
    rintro ⟨γ, δ⟩; by_cases hgd : (γ, δ) = (0, 0)
    · have h0 : ¬ ∃ g : ZMod p, g ≠ 0 ∧ algebraMap (ZMod p) Fq g = γ :=
        fun hγ ↦ prod_ne_zero_of_zmod δ hγ hgd
      have hwt : hammingNorm (tracePairMap p (definingSetD1 p ℓ k (Fq := Fq) u) (γ, δ)) = 0 := by
        rw [hgd]; change hammingNorm (tracePairMap p _ 0) = 0; rw [map_zero, hammingNorm_zero]
      rw [hwt, heq_if]; simp [hgd, h0]
    · by_cases hγ : ∃ g : ZMod p, g ≠ 0 ∧ algebraMap (ZMod p) Fq g = γ
      · by_cases hδ : δ = 0
        · have hγ0 : γ ≠ 0 := fun h ↦ prod_ne_zero_of_zmod δ hγ (Prod.ext h hδ)
          rw [hw₁ γ δ hγ hδ, heq_if]; simp [hγ, hδ, hγ0]
        · by_cases hmem : negIndMod ℓ k α δ ∈ Q
          · rw [hw₂ γ δ hγ hδ hmem, heq_if]; simp [hgd, hγ, hδ, hmem]
          · rw [hw₃ γ δ hγ hδ hmem, heq_if]; simp [hgd, hγ, hδ, hmem]
      · rw [hw₄ γ δ hgd hγ, heq_if]; simp [hgd, hγ]
  have hsum_ite (P : Fq × Fq → Prop) [DecidablePred P] (t : Prop) [Decidable t] :
      (∑ gd : Fq × Fq, if P gd then (if t then 1 else 0) else 0) =
        if t then #{gd : Fq × Fq | P gd} else 0 := by
    rw [Finset.card_filter]; by_cases ht : t <;> simp [ht]
  rw [Finset.sum_congr rfl fun gd _ ↦ hpw gd]; simp only [Finset.sum_add_distrib, hsum_ite]
  have h0 : #{gd : Fq × Fq | gd = (0, 0)} = 1 := by
    rw [show (Finset.univ.filter fun gd : Fq × Fq ↦ gd = (0, 0)) = {(0, 0)} by ext; simp,
      Finset.card_singleton]
  have h1 : #{gd : Fq × Fq |
      (∃ g : ZMod p, g ≠ 0 ∧ algebraMap (ZMod p) Fq g = gd.1) ∧ gd.2 = 0} = p - 1 := by
    rw [card_prod_zmod_nonzero p (· = 0),
      show (Finset.univ.filter fun d : Fq ↦ d = 0) = {0} by ext; simp, Finset.card_singleton,
      mul_one]
  have h2 : #{gd : Fq × Fq | (∃ g : ZMod p, g ≠ 0 ∧ algebraMap (ZMod p) Fq g = gd.1) ∧
      gd.2 ≠ 0 ∧ negIndMod ℓ k α gd.2 ∈ Q} = (p - 1) * (Q.card * expN p ℓ k) := by
    rw [card_prod_zmod_nonzero p (fun d : Fq ↦ d ≠ 0 ∧ negIndMod ℓ k α d ∈ Q),
      card_filter_negIndMod_mem Fact.out hp2 hℓ hℓ2 hpℓ hk hord hcard hα hQ]
  have h3 : #{gd : Fq × Fq | (∃ g : ZMod p, g ≠ 0 ∧ algebraMap (ZMod p) Fq g = gd.1) ∧
      gd.2 ≠ 0 ∧ negIndMod ℓ k α gd.2 ∉ Q} =
      (p - 1) * ((PSet ℓ k \ Q).card * expN p ℓ k) := by
    have hfilt : (Finset.univ.filter fun d : Fq ↦ d ≠ 0 ∧ negIndMod ℓ k α d ∉ Q) =
        Finset.univ.filter fun d : Fq ↦ d ≠ 0 ∧ negIndMod ℓ k α d ∈ PSet ℓ k \ Q := by
      ext d; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff]
      exact ⟨fun ⟨hd, hnQ⟩ ↦ ⟨hd, negIndMod_mem_PSet hℓ α d, hnQ⟩, fun ⟨hd, h⟩ ↦ ⟨hd, h.2⟩⟩
    rw [card_prod_zmod_nonzero p (fun d : Fq ↦ d ≠ 0 ∧ negIndMod ℓ k α d ∉ Q), hfilt,
      card_filter_negIndMod_mem Fact.out hp2 hℓ hℓ2 hpℓ hk hord hcard hα Finset.sdiff_subset]
  rw [h0, h1, h2, h3, card_not_mem_zmod_nonzero hcard]

lemma weightDistribution_of_two_weights {p ℓ k : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2) (hpℓ : p ≠ ℓ) (hk : 0 < k)
    (hord : orderOf (p : ZMod (2 * ℓ ^ k)) = eTot ℓ k) {Fq : Type*} [Field Fq] [Fintype Fq]
    [DecidableEq Fq] [Algebra (ZMod p) Fq] (hcard : Fintype.card Fq = p ^ eTot ℓ k)
    (u : ZMod p) (w₁ w₂ : ℕ)
    (hw₁ : ∀ γ δ : Fq, (∃ g : ZMod p, g ≠ 0 ∧ algebraMap (ZMod p) Fq g = γ) → δ = 0 →
      hammingNorm (tracePairMap p (definingSetD1 p ℓ k (Fq := Fq) u) (γ, δ)) = w₁)
    (hw₂ : ∀ γ δ : Fq, (γ, δ) ≠ (0, 0) →
      ¬ ((∃ g : ZMod p, g ≠ 0 ∧ algebraMap (ZMod p) Fq g = γ) ∧ δ = 0) →
      hammingNorm (tracePairMap p (definingSetD1 p ℓ k (Fq := Fq) u) (γ, δ)) = w₂) (w : ℕ) :
    (tracePairCode p (definingSetD1 p ℓ k (Fq := Fq) u) :
        Set (↥(definingSetD1 p ℓ k (Fq := Fq) u) → ZMod p)).weightDistribution w =
      (if w = 0 then 1 else 0) + (if w = w₁ then p - 1 else 0) +
        (if w = w₂ then p ^ (2 * eTot ℓ k) - p else 0) := by
  have hp : p.Prime := Fact.out
  obtain ⟨α, hα_gen⟩ := IsCyclic.exists_generator (α := Fqˣ)
  have h5 := weightDistribution_of_five_pieces hp2 hℓ hℓ2 hpℓ hk hord hcard u
    (eq_top_iff.mpr fun x _ ↦ hα_gen x) ∅ (Finset.empty_subset _) w₁ w₂ w₂ w₂ hw₁
    (fun _ _ _ _ h ↦ False.elim (Finset.notMem_empty _ h))
    (fun γ δ _ hδ _ ↦ hw₂ γ δ (fun h ↦ hδ (congrArg Prod.snd h)) (fun h ↦ hδ h.2))
    (fun γ δ hgd hγ ↦ hw₂ γ δ hgd (fun h ↦ hγ h.1)) w
  rw [h5, Finset.card_empty, zero_mul, mul_zero, Finset.sdiff_empty, card_PSet,
    two_mul_pow_mul_expN hp hp2 hℓ hℓ2 hpℓ hk hord]
  by_cases hw : w = w₂
  · simp only [hw, ↓reduceIte, add_zero]
    have hq1 : 1 ≤ p ^ eTot ℓ k := Nat.one_le_pow _ _ hp.pos
    have hpq : p ≤ p ^ eTot ℓ k := by simpa using Nat.pow_le_pow_right hp.pos (eTot_pos hℓ hk)
    have hq2 : p ^ (2 * eTot ℓ k) = (p ^ eTot ℓ k) ^ 2 := by rw [← pow_mul, mul_comm]
    have hpq2 : p ≤ (p ^ eTot ℓ k) ^ 2 := hq2 ▸ hpq.trans (Nat.pow_le_pow_right hp.pos (by omega))
    rw [hq2]; zify [hp.pos, hq1, hpq, hpq2]; ring
  · simp [hw]

private lemma sum_weightDistribution_of_four {ι R M : Type*} [Fintype ι] [Zero R] [DecidableEq R]
    [AddCommMonoid M] (C : Set (ι → R)) (f : ℕ → ℕ → M) (hf0 : ∀ w, f w 0 = 0)
    (hfadd : ∀ w a b, f w (a + b) = f w a + f w b) (w₁ w₂ w₃ w₄ f₁ f₂ f₃ f₄ : ℕ)
    (hw : ∀ w : ℕ, C.weightDistribution w =
      (if w = 0 then 1 else 0) + (if w = w₁ then f₁ else 0) + (if w = w₂ then f₂ else 0) +
        (if w = w₃ then f₃ else 0) + (if w = w₄ then f₄ else 0)) :
    ∑ w ∈ Finset.range (Fintype.card ι + 1), f w (C.weightDistribution w) =
      f 0 1 + f w₁ f₁ + f w₂ f₂ + f w₃ f₃ + f w₄ f₄ := by
  have hterm {wi fi : ℕ} (hwi : fi ≠ 0 → wi ≤ Fintype.card ι) :
      ∑ w ∈ Finset.range (Fintype.card ι + 1), f w (if w = wi then fi else 0) = f wi fi := by
    by_cases hfi : fi = 0
    · simp [hfi, hf0]
    · have hm : wi ∈ Finset.range (Fintype.card ι + 1) := Finset.mem_range.mpr (by omega)
      rw [Finset.sum_eq_single wi (fun _ _ h ↦ by simp [h, hf0]) (fun h ↦ absurd hm h)]; simp
  have hle (wi fi : ℕ) (h : fi ≤ C.weightDistribution wi) (hfi : fi ≠ 0) :
      wi ≤ Fintype.card ι := by
    by_contra! hgt; have := Set.weightDistribution_eq_zero_of_card_lt (C := C) hgt; omega
  simp_rw [hw, hfadd, Finset.sum_add_distrib]
  rw [hterm (fun _ ↦ Nat.zero_le _),
    hterm (hle w₁ f₁ (by rw [hw]; simp only [↓reduceIte]; omega)),
    hterm (hle w₂ f₂ (by rw [hw]; simp only [↓reduceIte]; omega)),
    hterm (hle w₃ f₃ (by rw [hw]; simp only [↓reduceIte]; omega)),
    hterm (hle w₄ f₄ (by rw [hw]; simp only [↓reduceIte]; omega))]

lemma weightPolynomial_of_four {ι R : Type*} [Fintype ι] [Zero R] [DecidableEq R]
    (C : Set (ι → R)) (w₁ w₂ w₃ w₄ f₁ f₂ f₃ f₄ : ℕ)
    (hw : ∀ w : ℕ, C.weightDistribution w =
      (if w = 0 then 1 else 0) + (if w = w₁ then f₁ else 0) + (if w = w₂ then f₂ else 0) +
        (if w = w₃ then f₃ else 0) + (if w = w₄ then f₄ else 0)) :
    C.weightPolynomial = 1 + f₁ • Polynomial.X ^ w₁ + f₂ • Polynomial.X ^ w₂ +
      f₃ • Polynomial.X ^ w₃ + f₄ • Polynomial.X ^ w₄ := by
  rw [Set.weightPolynomial_def, sum_weightDistribution_of_four C
    (fun w c ↦ Polynomial.monomial w (c : ℤ)) (fun _ ↦ by simp) (fun _ _ _ ↦ by simp [map_add])
    w₁ w₂ w₃ w₄ f₁ f₂ f₃ f₄ hw]
  simp [← Polynomial.C_mul_X_pow_eq_monomial, nsmul_eq_mul]

lemma weightEnumerator_of_four {ι R : Type*} [Fintype ι] [Zero R] [DecidableEq R]
    (C : Set (ι → R)) (w₁ w₂ w₃ w₄ f₁ f₂ f₃ f₄ : ℕ)
    (hw : ∀ w : ℕ, C.weightDistribution w =
      (if w = 0 then 1 else 0) + (if w = w₁ then f₁ else 0) + (if w = w₂ then f₂ else 0) +
        (if w = w₃ then f₃ else 0) + (if w = w₄ then f₄ else 0)) :
    C.weightEnumerator =
      MvPolynomial.X 0 ^ Fintype.card ι +
        f₁ • (MvPolynomial.X 0 ^ (Fintype.card ι - w₁) * MvPolynomial.X 1 ^ w₁) +
        f₂ • (MvPolynomial.X 0 ^ (Fintype.card ι - w₂) * MvPolynomial.X 1 ^ w₂) +
        f₃ • (MvPolynomial.X 0 ^ (Fintype.card ι - w₃) * MvPolynomial.X 1 ^ w₃) +
        f₄ • (MvPolynomial.X 0 ^ (Fintype.card ι - w₄) * MvPolynomial.X 1 ^ w₄) := by
  rw [Set.weightEnumerator_def, sum_weightDistribution_of_four C
    (fun w c ↦ MvPolynomial.C (c : ℤ) * MvPolynomial.X (0 : Fin 2) ^ (Fintype.card ι - w) *
      MvPolynomial.X (1 : Fin 2) ^ w) (fun _ ↦ by simp)
    (fun _ _ _ ↦ by simp [map_add, add_mul]) w₁ w₂ w₃ w₄ f₁ f₂ f₃ f₄ hw]
  simp [mul_assoc, nsmul_eq_mul, map_natCast]

lemma weightPolynomial_of_two {ι R : Type*} [Fintype ι] [Zero R] [DecidableEq R]
    (C : Set (ι → R)) (w₁ w₂ f₁ f₂ : ℕ)
    (hw : ∀ w : ℕ, C.weightDistribution w =
      (if w = 0 then 1 else 0) + (if w = w₁ then f₁ else 0) + (if w = w₂ then f₂ else 0)) :
    C.weightPolynomial = 1 + f₁ • Polynomial.X ^ w₁ + f₂ • Polynomial.X ^ w₂ := by
  simpa using weightPolynomial_of_four C w₁ w₂ 0 0 f₁ f₂ 0 0 (fun w ↦ by simp [hw w])

lemma weightEnumerator_of_two {ι R : Type*} [Fintype ι] [Zero R] [DecidableEq R]
    (C : Set (ι → R)) (w₁ w₂ f₁ f₂ : ℕ)
    (hw : ∀ w : ℕ, C.weightDistribution w =
      (if w = 0 then 1 else 0) + (if w = w₁ then f₁ else 0) + (if w = w₂ then f₂ else 0)) :
    C.weightEnumerator =
      MvPolynomial.X 0 ^ Fintype.card ι +
        f₁ • (MvPolynomial.X 0 ^ (Fintype.card ι - w₁) * MvPolynomial.X 1 ^ w₁) +
        f₂ • (MvPolynomial.X 0 ^ (Fintype.card ι - w₂) * MvPolynomial.X 1 ^ w₂) := by
  simpa using weightEnumerator_of_four C w₁ w₂ 0 0 f₁ f₂ 0 0 (fun w ↦ by simp [hw w])

lemma card_nonzero_weights_of_four {ι R : Type*} [Fintype ι] [Zero R] [DecidableEq R]
    (C : Set (ι → R)) (n w₁ w₂ w₃ w₄ f₁ f₂ f₃ f₄ : ℕ)
    (hw : ∀ w : ℕ, C.weightDistribution w =
      (if w = 0 then 1 else 0) + (if w = w₁ then f₁ else 0) + (if w = w₂ then f₂ else 0) +
        (if w = w₃ then f₃ else 0) + (if w = w₄ then f₄ else 0))
    (h1 : 0 < w₁ ∧ w₁ ≤ n ∧ 0 < f₁) (h2 : 0 < w₂ ∧ w₂ ≤ n ∧ 0 < f₂)
    (h4 : 0 < w₄ ∧ w₄ ≤ n ∧ 0 < f₄) (hne12 : w₁ ≠ w₂) (hne14 : w₁ ≠ w₄) (hne24 : w₂ ≠ w₄)
    (h3 : 0 < f₃ → 0 < w₃ ∧ w₃ ≤ n ∧ w₁ ≠ w₃ ∧ w₂ ≠ w₃ ∧ w₃ ≠ w₄) :
    #{w ∈ Finset.Icc 1 n | C.weightDistribution w ≠ 0} = if 0 < f₃ then 4 else 3 := by
  have hm {wi fi : ℕ} (hwi : 0 < wi ∧ wi ≤ n ∧ 0 < fi) (hle : fi ≤ C.weightDistribution wi) :
      wi ∈ (Finset.Icc 1 n).filter (C.weightDistribution · ≠ 0) :=
    Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hwi.1, hwi.2.1⟩, by omega⟩
  have h1m := hm h1 (by rw [hw]; simp only [↓reduceIte]; omega)
  have h2m := hm h2 (by rw [hw]; simp only [↓reduceIte]; omega)
  have h4m := hm h4 (by rw [hw]; simp only [↓reduceIte]; omega)
  have hmem : ∀ w, w ∈ (Finset.Icc 1 n).filter (C.weightDistribution · ≠ 0) ↔
      w = w₁ ∨ w = w₂ ∨ (0 < f₃ ∧ w = w₃) ∨ w = w₄ := fun w ↦ by
    refine ⟨fun h ↦ ?_, ?_⟩
    · obtain ⟨hI, hne⟩ := Finset.mem_filter.mp h
      rw [Finset.mem_Icc] at hI; rw [hw w, ite_false_eq (by omega), zero_add] at hne
      by_contra hn; push Not at hn
      rcases hn with ⟨hn1, hn2, hn3, hn4⟩
      have : (if w = w₃ then f₃ else 0) = 0 := by
        split_ifs with heq <;> [exact Nat.eq_zero_of_not_pos (hn3 · heq); rfl]
      simp [hn1, hn2, this, hn4] at hne
    · rintro (rfl | rfl | ⟨hf3, rfl⟩ | rfl)
      · exact h1m
      · exact h2m
      · exact hm ⟨(h3 hf3).1, (h3 hf3).2.1, hf3⟩ (by rw [hw]; simp only [↓reduceIte]; omega)
      · exact h4m
  split_ifs with hf3
  · have hset : (Finset.Icc 1 n).filter (C.weightDistribution · ≠ 0) = {w₁, w₂, w₃, w₄} := by
      ext w; simp [hmem w, hf3]
    obtain ⟨_, _, h13, h23, h34⟩ := h3 hf3
    rw [hset, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_singleton] <;>
        simp [hne12, h13, hne14, h23, hne24, h34]
  · have hset : (Finset.Icc 1 n).filter (C.weightDistribution · ≠ 0) = {w₁, w₂, w₄} := by
      ext w; simp [hmem w, hf3]
    rw [hset, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton] <;>
      simp [hne12, hne14, hne24]

lemma card_nonzero_weights_of_two {ι R : Type*} [Fintype ι] [Zero R] [DecidableEq R]
    (C : Set (ι → R)) (n w₁ w₂ f₁ f₂ : ℕ)
    (hw : ∀ w : ℕ, C.weightDistribution w =
      (if w = 0 then 1 else 0) + (if w = w₁ then f₁ else 0) + (if w = w₂ then f₂ else 0))
    (h1 : 0 < w₁ ∧ w₁ ≤ n ∧ 0 < f₁) (h2 : 0 < w₂ ∧ w₂ ≤ n ∧ 0 < f₂) (hne : w₁ ≠ w₂) :
    #{w ∈ Finset.Icc 1 n | C.weightDistribution w ≠ 0} = 2 := by
  have hfilt : (Finset.Icc 1 n).filter (fun w ↦ C.weightDistribution w ≠ 0) = {w₁, w₂} := by
    ext w; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨fun ⟨⟨_, _⟩, hne'⟩ ↦ ?_, ?_⟩
    · rw [hw w, ite_false_eq (by omega), zero_add] at hne'
      by_contra hn; simp at hn; simp [hn] at hne'
    · rintro (rfl | rfl) <;>
        [exact ⟨⟨h1.1, h1.2.1⟩, by rw [hw]; simp [h1.1.ne', h1.2.2.ne']⟩;
         exact ⟨⟨h2.1, h2.2.1⟩, by rw [hw]; simp [h2.1.ne', h2.2.2.ne']⟩]
  rw [hfilt, Finset.card_pair hne]

private lemma three_pow_gt_add_two (m : ℕ) (hm : 2 ≤ m) : 2 * m + 4 < 3 ^ m := by
  induction m, hm using Nat.le_induction with
  | base => decide | succ _ _ ih => rw [pow_succ']; omega

private lemma four_mul_add_six_lt_three_pow (m : ℕ) (hm : 4 ≤ m) : 4 * m + 6 < 3 ^ m := by
  induction m, hm using Nat.le_induction with
  | base => decide | succ _ _ ih => rw [pow_succ']; omega

private lemma two_mul_sq_lt_three_pow (m : ℕ) (hm : 3 ≤ m) : 2 * m ^ 2 < 3 ^ (2 * m - 1) := by
  induction m, hm using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    have hn2 : 3 * n ≤ n ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right n hn
    have hp : 3 ^ (2 * (n + 1) - 1) = 9 * 3 ^ (2 * n - 1) := by
      rw [show 2 * (n + 1) - 1 = (2 * n - 1) + 2 by omega, pow_add]; ring
    rw [hp]; linarith

private lemma six_mul_lt_five_pow (m : ℕ) (hm : 3 ≤ m) : 6 * m < 5 ^ (m - 1) := by
  induction m, hm using Nat.le_induction with
  | base => decide | succ n _ ih => rw [show n + 1 - 1 = (n - 1) + 1 by omega, pow_succ']; omega

private lemma ne_neg_of_sq_eq {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {u t : ZMod p} (hu : u ≠ 0)
    (hut : u ^ 2 = t ^ 2) : t ≠ -t := fun h ↦ by
  have h2ne : ((2 : ℕ) : ZMod p) ≠ 0 := fun h0 ↦ by
    rw [ZMod.natCast_eq_zero_iff] at h0
    exact hp2 ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).mp h0)
  have ht0 : t = 0 := (mul_eq_zero.mp
    (by linear_combination h : ((2 : ℕ) : ZMod p) * t = 0)).resolve_left h2ne
  rw [ht0, zero_pow two_ne_zero, sq_eq_zero_iff] at hut; exact hu hut

private lemma not_dvd_expN {p ℓ k : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2)
    (hpℓ : p ≠ ℓ) (hk : 0 < k) (hord : orderOf (p : ZMod (2 * ℓ ^ k)) = eTot ℓ k) :
    ¬ p ∣ expN p ℓ k := fun h ↦ by
  have h2 : p ∣ 2 * ℓ ^ k * expN p ℓ k := dvd_mul_of_dvd_right h _
  rw [two_mul_pow_mul_expN hp hp2 hℓ hℓ2 hpℓ hk hord] at h2
  exact hp.not_dvd_one ((Nat.dvd_add_right h2).mp (by
    rw [Nat.sub_add_cancel (Nat.one_le_pow _ _ hp.pos)]; exact dvd_pow_self p (eTot_pos hℓ hk).ne'))

private lemma not_dvd_sParam {p ℓ k : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hℓ : ℓ.Prime)
    (hℓ2 : ℓ ≠ 2) (hpℓ : p ≠ ℓ) (hk : 0 < k) (hord : orderOf (p : ZMod (2 * ℓ ^ k)) = eTot ℓ k) :
    ¬ p ∣ sParam p ℓ k := fun h ↦ by
  have h2 : p ∣ 2 * ℓ ^ k * sParam p ℓ k := dvd_mul_of_dvd_right h _
  rw [two_mul_pow_mul_sParam hp hp2 hℓ hℓ2 hpℓ hk hord, add_comm] at h2
  exact hp.not_dvd_one ((Nat.dvd_add_left (dvd_pow_self p (eHalf_pos hℓ hℓ2 hk).ne')).mp h2)

private lemma eHalf_eq_div_two_mul {ℓ k : ℕ} (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2) (hk : 0 < k) :
    eHalf ℓ k = ((ℓ - 1) / 2) * ℓ ^ (k - 1) := by
  have hℓ_odd : ℓ % 2 = 1 := Nat.odd_iff.mp (hℓ.odd_of_ne_two hℓ2)
  have h2 : ℓ - 1 = 2 * ((ℓ - 1) / 2) := by omega
  rw [eHalf_def, eTot_eq hℓ hk]; nth_rw 1 [h2]; rw [mul_assoc, Nat.mul_div_cancel_left _ two_pos]

private lemma pow_eHalf_sub_one_gt_sub_one_of_mod_one {p ℓ k : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2) (hk : 0 < k) (hmod : ℓ % p = 1) : ℓ - 1 < p ^ (eHalf ℓ k - 1) := by
  obtain ⟨_, h2p1⟩ := mod_eq_one_data hp hp2 hℓ hℓ2 hk hmod
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  calc ℓ - 1 < 2 * ((ℓ - 1) / 2 - 1) + 4 := by omega
    _ < 3 ^ ((ℓ - 1) / 2 - 1) := three_pow_gt_add_two _ (by omega)
    _ ≤ p ^ ((ℓ - 1) / 2 - 1) := Nat.pow_le_pow_left hp3 _
    _ ≤ p ^ (eHalf ℓ k - 1) := Nat.pow_le_pow_right hp.pos (eHalf_eq_div_two_mul hℓ hℓ2 hk ▸
        Nat.sub_le_sub_right (Nat.le_mul_of_pos_right _ (Nat.one_le_pow _ _ hℓ.pos)) 1)

private lemma two_mul_pow_lt_pow_eHalf_sub_one {p ℓ k : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2) (hpℓ : p ≠ ℓ) (hk : 0 < k)
    (hnot : ¬ (k = 1 ∧ (ℓ = 5 ∨ ℓ = 7))) (he4 : 4 ≤ eTot ℓ k) :
    2 * ℓ ^ k < p ^ (eHalf ℓ k - 1) := by
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have heh_eq := eHalf_eq_div_two_mul hℓ hℓ2 hk
  have hℓ_odd : ℓ % 2 = 1 := Nat.odd_iff.mp (hℓ.odd_of_ne_two hℓ2)
  by_cases hk1 : k = 1
  · subst hk1
    have hℓ3 : ℓ ≠ 3 := fun h ↦ by
      have : eTot 3 1 = 2 := by rw [eTot_eq (h ▸ hℓ) hk]; decide
      rw [h, this] at he4; omega
    have hℓ5 : ℓ ≠ 5 := fun h ↦ hnot ⟨rfl, Or.inl h⟩
    have hℓ7 : ℓ ≠ 7 := fun h ↦ hnot ⟨rfl, Or.inr h⟩
    have hℓ9 : ℓ ≠ 9 := fun h ↦ absurd (h ▸ hℓ) (by decide)
    have hℓ11 : 11 ≤ ℓ := by have := hℓ.two_le; omega
    have heh1 : eHalf ℓ 1 - 1 = (ℓ - 3) / 2 := by rw [heh_eq]; simp; omega
    rw [pow_one, heh1]
    calc 2 * ℓ ≤ 4 * ((ℓ - 3) / 2) + 6 := by omega
      _ < 3 ^ ((ℓ - 3) / 2) := four_mul_add_six_lt_three_pow _ (by omega)
      _ ≤ p ^ ((ℓ - 3) / 2) := Nat.pow_le_pow_left hp3 _
  · have hk2 : 2 ≤ k := by omega
    have hℓ_le := pow_pred_le_pow hℓ (by omega : 0 < k - 1)
    have hm3 : 3 ≤ ℓ ^ (k - 1) := (by have := hℓ.two_le; omega : 3 ≤ ℓ).trans hℓ_le
    rw [pow_pred_eq_mul_du hk]
    rcases eq_or_ne ℓ 3 with rfl | hℓ3
    · have hp5 : 5 ≤ p := by have : p ≠ 4 := fun h ↦ absurd (h ▸ hp) (by decide); omega
      rw [show eHalf 3 k = 3 ^ (k - 1) by simp [heh_eq]]
      exact (six_mul_lt_five_pow _ hm3).trans_le' (by ring_nf; rfl) |>.trans_le
        (Nat.pow_le_pow_left hp5 _)
    · have := hℓ.two_le; have : ℓ ≠ 4 := fun h ↦ absurd (h ▸ hℓ) (by decide)
      have hle : 2 * ℓ ^ (k - 1) - 1 ≤ eHalf ℓ k - 1 := heh_eq ▸
        Nat.sub_le_sub_right (Nat.mul_le_mul_right _ (by omega : 2 ≤ (ℓ - 1) / 2)) 1
      calc 2 * (ℓ * ℓ ^ (k - 1)) ≤ 2 * (ℓ ^ (k - 1)) ^ 2 := by
            rw [sq]; exact Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right _ hℓ_le)
        _ < 3 ^ (2 * ℓ ^ (k - 1) - 1) := two_mul_sq_lt_three_pow _ hm3
        _ ≤ p ^ (2 * ℓ ^ (k - 1) - 1) := Nat.pow_le_pow_left hp3 _
        _ ≤ p ^ (eHalf ℓ k - 1) := Nat.pow_le_pow_right hp.pos hle

private lemma neg_one_pow_mul_sq {p : ℕ} (s : ℕ) (u : ZMod p) :
    ((-1 : ZMod p) ^ s * u) ^ 2 = u ^ 2 := by
  rw [mul_pow, ← pow_mul, mul_comm _ 2, pow_mul, neg_one_sq, one_pow, one_mul]

lemma u'_cases_of_sq_eq {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (s : ℕ) {u t : ZMod p}
    (hu : u ≠ 0) (hut : u ^ 2 = t ^ 2) : ((-1 : ZMod p) ^ s * u) ^ 2 = u ^ 2 ∧ t ≠ -t ∧
      ((-1 : ZMod p) ^ s * u = t ∨ (-1 : ZMod p) ^ s * u = -t) :=
  ⟨neg_one_pow_mul_sq s u, ne_neg_of_sq_eq hp2 hu hut,
    sq_eq_sq_iff_eq_or_eq_neg.mp ((neg_one_pow_mul_sq s u).trans hut)⟩

private lemma case12_eq_s_iff {p ℓ k c d : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hℓ : ℓ.Prime)
    (hℓ2 : ℓ ≠ 2) (hpℓ : p ≠ ℓ) (hk : 0 < k) (hord : orderOf (p : ZMod (2 * ℓ ^ k)) = eTot ℓ k)
    (hcs : p ^ (eTot ℓ k - 1) * c * (2 * sParam p ℓ k) ≤
      p ^ (2 * eTot ℓ k - 2) * (p - 1) + d * (p ^ (eTot ℓ k - 1) * p ^ eHalf ℓ k))
    (heq : p ^ (eTot ℓ k - 1) * c * (2 * expN p ℓ k) = p ^ (2 * eTot ℓ k - 2) * (p - 1) +
      d * (p ^ (eTot ℓ k - 1) * p ^ eHalf ℓ k) - p ^ (eTot ℓ k - 1) * c * (2 * sParam p ℓ k)) :
    c * (2 * sParam p ℓ k) = p ^ (eHalf ℓ k - 1) * (p - 1) + d := by
  apply Nat.eq_of_mul_eq_mul_left (Nat.pow_pos hp.pos (n := eHalf ℓ k))
  apply Nat.eq_of_mul_eq_mul_left (Nat.pow_pos hp.pos (n := eTot ℓ k - 1))
  have hz1 : (p : ℤ) ^ (eTot ℓ k - 1) * (p : ℤ) ^ (eTot ℓ k - 1) =
      (p : ℤ) ^ (2 * eTot ℓ k - 2) := by exact_mod_cast pow_eTot_sub_one_sq hℓ hℓ2 hk
  have hz2 : (p : ℤ) ^ eHalf ℓ k * (p : ℤ) ^ (eHalf ℓ k - 1) = (p : ℤ) ^ (eTot ℓ k - 1) := by
    exact_mod_cast pow_eHalf_mul_sub_one hℓ hℓ2 hk
  have h3 := expN_eq_sub_one_mul_sParam hp hp2 hℓ hℓ2 hpℓ hk hord
  zify [hcs, Nat.one_le_pow (eHalf ℓ k) p hp.pos, hp.pos] at heq h3 ⊢
  linear_combination heq - (p : ℤ) ^ (eTot ℓ k - 1) * (c : ℤ) * 2 * h3 -
    ((p : ℤ) - 1) * hz1 - (p : ℤ) ^ (eTot ℓ k - 1) * ((p : ℤ) - 1) * hz2

private lemma case12_eq14_iff {p ℓ k c : ℕ} (hp : p.Prime) (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2)
    (hk : 0 < k)
    (heq : p ^ (eTot ℓ k - 1) * c * (2 * expN p ℓ k) = p ^ (2 * eTot ℓ k - 2) * (p - 1)) :
    c * (2 * expN p ℓ k) = p ^ (eTot ℓ k - 1) * (p - 1) := by
  apply Nat.eq_of_mul_eq_mul_left (Nat.pow_pos hp.pos (n := eTot ℓ k - 1))
  have hz1 : (p : ℤ) ^ (eTot ℓ k - 1) * (p : ℤ) ^ (eTot ℓ k - 1) =
      (p : ℤ) ^ (2 * eTot ℓ k - 2) := by exact_mod_cast pow_eTot_sub_one_sq hℓ hℓ2 hk
  zify [hp.pos] at heq ⊢; linear_combination heq - ((p : ℤ) - 1) * hz1

private lemma case456_eq_s_iff {p ℓ k c d : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hℓ : ℓ.Prime)
    (hℓ2 : ℓ ≠ 2) (hpℓ : p ≠ ℓ) (hk : 0 < k) (hord : orderOf (p : ZMod (2 * ℓ ^ k)) = eTot ℓ k)
    (hN : p ^ (eTot ℓ k - 1) * (c * expN p ℓ k) ≤ p ^ (2 * eTot ℓ k - 1))
    (hpr : d * (p ^ (eTot ℓ k - 1) * p ^ eHalf ℓ k) ≤ p ^ (2 * eTot ℓ k - 2) * (p - 1))
    (heq : p ^ (2 * eTot ℓ k - 1) - p ^ (eTot ℓ k - 1) * (c * expN p ℓ k) = p ^ (2 * eTot ℓ k - 2)
      * (p - 1) - d * (p ^ (eTot ℓ k - 1) * p ^ eHalf ℓ k) +
      p ^ (eTot ℓ k - 1) * (c * sParam p ℓ k)) :
    c * sParam p ℓ k = p ^ (eHalf ℓ k - 1) + d := by
  apply Nat.eq_of_mul_eq_mul_left (Nat.pow_pos hp.pos (n := eHalf ℓ k))
  apply Nat.eq_of_mul_eq_mul_left (Nat.pow_pos hp.pos (n := eTot ℓ k - 1))
  have hA := pow_two_sub_pow_pred hp hℓ hℓ2 hk
  have hz1 : (p : ℤ) ^ (eTot ℓ k - 1) * (p : ℤ) ^ (eTot ℓ k - 1) =
      (p : ℤ) ^ (2 * eTot ℓ k - 2) := by exact_mod_cast pow_eTot_sub_one_sq hℓ hℓ2 hk
  have hz2 : (p : ℤ) ^ eHalf ℓ k * (p : ℤ) ^ (eHalf ℓ k - 1) = (p : ℤ) ^ (eTot ℓ k - 1) := by
    exact_mod_cast pow_eHalf_mul_sub_one hℓ hℓ2 hk
  have h3 := expN_eq_sub_one_mul_sParam hp hp2 hℓ hℓ2 hpℓ hk hord
  zify [hN, hpr, Nat.one_le_pow (eHalf ℓ k) p hp.pos, hp.pos] at hA heq h3 ⊢
  linear_combination -hA - heq - (p : ℤ) ^ (eTot ℓ k - 1) * (c : ℤ) * h3 - hz1 -
    (p : ℤ) ^ (eTot ℓ k - 1) * hz2

private lemma case456_eq14_iff {p ℓ k c : ℕ} (hp : p.Prime) (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2)
    (hk : 0 < k) (hN : p ^ (eTot ℓ k - 1) * (c * expN p ℓ k) ≤ p ^ (2 * eTot ℓ k - 1))
    (heq : p ^ (2 * eTot ℓ k - 1) - p ^ (eTot ℓ k - 1) * (c * expN p ℓ k) =
      p ^ (2 * eTot ℓ k - 2) * (p - 1)) : c * expN p ℓ k = p ^ (eTot ℓ k - 1) := by
  apply Nat.eq_of_mul_eq_mul_left (Nat.pow_pos hp.pos (n := eTot ℓ k - 1))
  have hA := pow_two_sub_pow_pred hp hℓ hℓ2 hk
  have hz1 : (p : ℤ) ^ (eTot ℓ k - 1) * (p : ℤ) ^ (eTot ℓ k - 1) =
      (p : ℤ) ^ (2 * eTot ℓ k - 2) := by exact_mod_cast pow_eTot_sub_one_sq hℓ hℓ2 hk
  zify [hN, hp.pos] at hA heq ⊢; linear_combination -hA - heq - hz1

lemma table12_weights_real_aux {p ℓ k c : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hℓ : ℓ.Prime)
    (hℓ2 : ℓ ≠ 2) (hpℓ : p ≠ ℓ) (hk : 0 < k) (hord : orderOf (p : ZMod (2 * ℓ ^ k)) = eTot ℓ k)
    (hcs : p ^ (eTot ℓ k - 1) * c * (2 * sParam p ℓ k) ≤ p ^ (2 * eTot ℓ k - 2) * (p - 1)) :
    ((p ^ (eTot ℓ k - 1) * c * (2 * expN p ℓ k) : ℕ) : ℝ) =
        (p : ℝ) ^ (eTot ℓ k - 1) * (c : ℝ) * (((p : ℝ) ^ eTot ℓ k - 1) / (ℓ : ℝ) ^ k) ∧
      ((p ^ (2 * eTot ℓ k - 2) * (p - 1) + p ^ (eTot ℓ k - 1) * p ^ eHalf ℓ k -
          p ^ (eTot ℓ k - 1) * c * (2 * sParam p ℓ k) : ℕ) : ℝ) =
        (p : ℝ) ^ (2 * eTot ℓ k - 2) * ((p : ℝ) - 1) + (p : ℝ) ^ (eTot ℓ k - 1) *
          (Real.sqrt ((p : ℝ) ^ eTot ℓ k) -
            (c : ℝ) * ((Real.sqrt ((p : ℝ) ^ eTot ℓ k) + 1) / (ℓ : ℝ) ^ k)) ∧
      ((p ^ (2 * eTot ℓ k - 2) * (p - 1) - p ^ (eTot ℓ k - 1) * c * (2 * sParam p ℓ k) : ℕ) : ℝ) =
        (p : ℝ) ^ (2 * eTot ℓ k - 2) * ((p : ℝ) - 1) - (p : ℝ) ^ (eTot ℓ k - 1) * (c : ℝ) *
          ((Real.sqrt ((p : ℝ) ^ eTot ℓ k) + 1) / (ℓ : ℝ) ^ k) ∧
      ((p ^ (2 * eTot ℓ k - 2) * (p - 1) : ℕ) : ℝ) =
        (p : ℝ) ^ (2 * eTot ℓ k - 2) * ((p : ℝ) - 1) := by
  have hcp : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by rw [Nat.cast_sub hp.one_lt.le, Nat.cast_one]
  have hne : (ℓ : ℝ) ^ k ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr hℓ.ne_zero)
  have hs := sParam_eq_sqrt_div_real hp hp2 hℓ hℓ2 hpℓ hk hord
  have hr := real_sqrt_pow_eTot_real p ℓ k hℓ hℓ2 hk
  exact ⟨by push_cast; rw [expN_eq_div_real hp hp2 hℓ hℓ2 hpℓ hk hord]; field_simp [hne],
    by rw [Nat.cast_sub (hcs.trans (Nat.le_add_right _ _))]; push_cast [hcp]; rw [hs, hr]
       field_simp [hne]; ring,
    by rw [Nat.cast_sub hcs]; push_cast [hcp]; rw [hs, hr]; field_simp [hne],
    by push_cast [hcp]; rfl⟩

lemma weightDistribution_case0_aux {p ℓ k c : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2) (hpℓ : p ≠ ℓ) (hk : 0 < k)
    (hord : orderOf (p : ZMod (2 * ℓ ^ k)) = eTot ℓ k) {Fq : Type*} [Field Fq] [Fintype Fq]
    [DecidableEq Fq] [Algebra (ZMod p) Fq] (hcard : Fintype.card Fq = p ^ eTot ℓ k)
    (Q : Finset ℕ) (hQ : Q ⊆ PSet ℓ k) (hc1 : 1 ≤ c) (hcN : c * (2 * expN p ℓ k) < p ^ eTot ℓ k)
    (hcs : p ^ (eTot ℓ k - 1) * c * (2 * sParam p ℓ k) ≤ p ^ (2 * eTot ℓ k - 2) * (p - 1))
    (hc0 : ∀ [CharP Fq p] (α : Fqˣ), Subgroup.zpowers α = ⊤ → ∀ γ : Fq,
      (∃ g : ZMod p, g ≠ 0 ∧ algebraMap (ZMod p) Fq g = γ) → countCodewordZero1 p ℓ k 0 γ 0 =
        p ^ (2 * eTot ℓ k - 1) - (1 + p ^ (eTot ℓ k - 1) * c * (2 * expN p ℓ k)))
    (hc1d : ∀ [CharP Fq p] (α : Fqˣ), Subgroup.zpowers α = ⊤ → ∀ γ δ : Fq,
      (∃ g : ZMod p, g ≠ 0 ∧ algebraMap (ZMod p) Fq g = γ) → δ ≠ 0 →
      countCodewordZero1 p ℓ k 0 γ δ = if negIndMod ℓ k α δ ∈ Q then
          p ^ (2 * eTot ℓ k - 2) + p ^ (eTot ℓ k - 1) * c * (2 * sParam p ℓ k) -
            (1 + p ^ (eTot ℓ k - 1) * p ^ eHalf ℓ k)
        else p ^ (2 * eTot ℓ k - 2) + p ^ (eTot ℓ k - 1) * c * (2 * sParam p ℓ k) - 1) (w : ℕ) :
    (tracePairCode p (definingSetD1 p ℓ k (Fq := Fq) 0) :
        Set (↥(definingSetD1 p ℓ k (Fq := Fq) 0) → ZMod p)).weightDistribution w =
      (if w = 0 then 1 else 0) +
        (if w = p ^ (eTot ℓ k - 1) * c * (2 * expN p ℓ k) then p - 1 else 0) +
        (if w = p ^ (2 * eTot ℓ k - 2) * (p - 1) + p ^ (eTot ℓ k - 1) * p ^ eHalf ℓ k -
            p ^ (eTot ℓ k - 1) * c * (2 * sParam p ℓ k) then
          (p - 1) * (Q.card * expN p ℓ k) else 0) +
        (if w = p ^ (2 * eTot ℓ k - 2) * (p - 1) - p ^ (eTot ℓ k - 1) * c * (2 * sParam p ℓ k)
          then (p - 1) * ((PSet ℓ k \ Q).card * expN p ℓ k) else 0) +
        (if w = p ^ (2 * eTot ℓ k - 2) * (p - 1) then
          (p ^ eTot ℓ k - 1) + (p ^ eTot ℓ k - p) * p ^ eTot ℓ k else 0) := by
  have : CharP Fq p := (Algebra.charP_iff (ZMod p) Fq p).mp inferInstance
  obtain ⟨α, hα_gen⟩ := IsCyclic.exists_generator (α := Fqˣ)
  have hα : Subgroup.zpowers α = ⊤ := eq_top_iff.mpr fun x _ ↦ hα_gen x
  have hp : p.Prime := Fact.out; have hpe1_pos : 0 < p ^ (eTot ℓ k - 1) := Nat.pow_pos hp.pos
  have hA := pow_two_sub_pow_pred hp hℓ hℓ2 hk
  have hpr := pow_eTot_sub_one_mul_pow_eHalf_le hp hℓ hℓ2 hk
  have hbN : p ^ (eTot ℓ k - 1) * c * (2 * expN p ℓ k) < p ^ (2 * eTot ℓ k - 1) := by
    rw [pow_two_eTot_sub_one_eq_mul_pow hℓ hℓ2 hk, mul_assoc]
    exact Nat.mul_lt_mul_of_pos_left hcN hpe1_pos
  have hbs1 : 1 ≤ p ^ (eTot ℓ k - 1) * c * (2 * sParam p ℓ k) := Nat.mul_pos
    (Nat.mul_pos hpe1_pos hc1) (Nat.mul_pos two_pos (sParam_pos hp hp2 hℓ hℓ2 hpℓ hk hord))
  have hwt (γ δ : Fq) : hammingNorm (tracePairMap p (definingSetD1 p ℓ k (Fq := Fq) 0) (γ, δ)) =
      p ^ (2 * eTot ℓ k - 1) - 1 - countCodewordZero1 p ℓ k 0 γ δ := by
    rw [hammingNorm_tracePairMap_eq_card_sub, ← countCodewordZero1_def,
      card_definingSetD1_of_ord hp2 hℓ hℓ2 hpℓ hk hord hcard 0]; simp only [↓reduceIte]
  refine weightDistribution_of_five_pieces hp2 hℓ hℓ2 hpℓ hk hord hcard 0 hα Q hQ _ _ _ _
    (fun γ δ hγ hδ ↦ by rw [hwt, hδ, hc0 α hα γ hγ]; omega)
    (fun γ δ hγ hδ hmem ↦ by rw [hwt, hc1d α hα γ δ hγ hδ, ite_true_eq hmem]; omega)
    (fun γ δ hγ hδ hmem ↦ by rw [hwt, hc1d α hα γ δ hγ hδ, ite_false_eq hmem]; omega)
    (fun γ δ hgd hγ ↦ by
      have h1 : 1 ≤ p ^ (2 * eTot ℓ k - 2) := Nat.one_le_pow _ _ hp.pos
      have hZ := countCodewordZero1_zero_nat hp2 hℓ hℓ2 hpℓ hk hord hcard hα hgd
      rw [hwt, hZ, ite_false_eq hγ, ite_false_eq hγ, ite_self]; omega) w

lemma card_nonzero_weights_case12_aux {ι R : Type*} [Fintype ι] [Zero R] [DecidableEq R]
    (C : Set (ι → R)) {p ℓ k c f₂ f₃ : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hℓ : ℓ.Prime)
    (hℓ2 : ℓ ≠ 2) (hpℓ : p ≠ ℓ) (hk : 0 < k) (hord : orderOf (p : ZMod (2 * ℓ ^ k)) = eTot ℓ k)
    (he4 : 4 ≤ eTot ℓ k) (hc1 : 1 ≤ c) (h2N : c * (2 * expN p ℓ k) < p ^ eTot ℓ k)
    (h2s : c * (2 * sParam p ℓ k) < p ^ eHalf ℓ k)
    (hc_case : (c = ℓ - 1 ∧ ℓ % p = 1) ∨ (c = ℓ ∧ 2 ≤ k)) (hf₂ : 0 < f₂) (hf₃ : 0 < f₃)
    (hw : ∀ w : ℕ, C.weightDistribution w = (if w = 0 then 1 else 0) +
        (if w = p ^ (eTot ℓ k - 1) * c * (2 * expN p ℓ k) then p - 1 else 0) +
        (if w = p ^ (2 * eTot ℓ k - 2) * (p - 1) + p ^ (eTot ℓ k - 1) * p ^ eHalf ℓ k -
            p ^ (eTot ℓ k - 1) * c * (2 * sParam p ℓ k) then f₂ else 0) +
        (if w = p ^ (2 * eTot ℓ k - 2) * (p - 1) -
            p ^ (eTot ℓ k - 1) * c * (2 * sParam p ℓ k) then f₃ else 0) +
        (if w = p ^ (2 * eTot ℓ k - 2) * (p - 1) then
          (p ^ eTot ℓ k - 1) + (p ^ eTot ℓ k - p) * p ^ eTot ℓ k else 0)) :
    #{w ∈ Finset.Icc 1 (p ^ (2 * eTot ℓ k - 1) - 1) | C.weightDistribution w ≠ 0} = 4 := by
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have hr2 : 2 ≤ eHalf ℓ k := by have := two_mul_eHalf hℓ hℓ2 hk; omega
  have hpe1_pos : 0 < p ^ (eTot ℓ k - 1) := Nat.pow_pos hp.pos
  have hpow_er_lt := pow_eTot_sub_one_mul_pow_eHalf_lt_of_four_le hp hℓ hℓ2 hk he4
  have hA := pow_two_sub_pow_pred hp hℓ hℓ2 hk
  have hbs : p ^ (eTot ℓ k - 1) * c * (2 * sParam p ℓ k) < p ^ (eTot ℓ k - 1) * p ^ eHalf ℓ k := by
    rw [mul_assoc]; exact Nat.mul_lt_mul_of_pos_left h2s hpe1_pos
  have hbs_pos : 0 < p ^ (eTot ℓ k - 1) * c * (2 * sParam p ℓ k) := Nat.mul_pos
    (Nat.mul_pos hpe1_pos hc1) (Nat.mul_pos two_pos (sParam_pos hp hp2 hℓ hℓ2 hpℓ hk hord))
  have hw1_pos : 0 < p ^ (eTot ℓ k - 1) * c * (2 * expN p ℓ k) := Nat.mul_pos
    (Nat.mul_pos hpe1_pos hc1) (Nat.mul_pos two_pos (expN_pos hp hp2 hℓ hℓ2 hpℓ hk hord))
  have hw1_lt : p ^ (eTot ℓ k - 1) * c * (2 * expN p ℓ k) < p ^ (2 * eTot ℓ k - 1) := by
    rw [pow_two_eTot_sub_one_eq_mul_pow hℓ hℓ2 hk, mul_assoc]
    exact Nat.mul_lt_mul_of_pos_left h2N hpe1_pos
  have hpe_gt : p < p ^ eTot ℓ k :=
    lt_of_eq_of_lt (pow_one p).symm (Nat.pow_lt_pow_right hp.one_lt (by omega))
  have hcop2 : Nat.Coprime p 2 := hp.coprime_iff_not_dvd.mpr fun hd ↦
    hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hd)
  have hndvd_c : ∀ m, eHalf ℓ k - 1 ≤ m → ¬ p ^ m ∣ c := fun m hm hd ↦ by
    have hd1 : p ^ (eHalf ℓ k - 1) ∣ c := (Nat.pow_dvd_pow p hm).trans hd
    rcases hc_case with ⟨rfl, hmod⟩ | ⟨hcℓ, _⟩
    · have := pow_eHalf_sub_one_gt_sub_one_of_mod_one hp hp2 hℓ hℓ2 hk hmod
      have := Nat.le_of_dvd hc1 hd1; omega
    · rw [hcℓ] at hd1
      exact hpℓ ((Nat.prime_dvd_prime_iff_eq hp hℓ).mp
        ((pow_one p ▸ Nat.pow_dvd_pow p (by omega : 1 ≤ eHalf ℓ k - 1)).trans hd1))
  have hne12 : p ^ (eTot ℓ k - 1) * c * (2 * expN p ℓ k) ≠
      p ^ (2 * eTot ℓ k - 2) * (p - 1) + p ^ (eTot ℓ k - 1) * p ^ eHalf ℓ k -
        p ^ (eTot ℓ k - 1) * c * (2 * sParam p ℓ k) := fun heq ↦ by
    have hc := case12_eq_s_iff (d := 1) hp hp2 hℓ hℓ2 hpℓ hk hord
      (by simpa using hbs.le.trans (Nat.le_add_left _ _)) (by simpa using heq)
    rcases hc_case with ⟨rfl, hmod⟩ | ⟨hcℓ, _⟩
    · have hdvd_p : p ∣ ℓ - 1 := by
        rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub hℓ.one_lt.le, Nat.cast_one,
          ← ZMod.natCast_mod, hmod, Nat.cast_one, sub_self]
      exact hp.not_dvd_one ((Nat.dvd_add_right (dvd_mul_of_dvd_left
        (dvd_pow_self p (by omega)) _)).mp (hc ▸ dvd_mul_of_dvd_left hdvd_p _))
    · rw [hcℓ] at hc
      have h1 := two_mul_pow_mul_sParam hp hp2 hℓ hℓ2 hpℓ hk hord; rw [pow_pred_eq_mul_du hk] at h1
      have hlk1 : 3 ≤ ℓ ^ (k - 1) :=
        (by have := hℓ.two_le; omega : 3 ≤ ℓ).trans (pow_pred_le_pow hℓ (by omega))
      have hmul : 3 * (p ^ (eHalf ℓ k - 1) * (p - 1) + 1) ≤ p ^ eHalf ℓ k + 1 :=
        hc ▸ (Nat.mul_le_mul_right _ hlk1).trans_eq (by rw [← h1]; ring)
      have hpr_mul : p ^ eHalf ℓ k = p * p ^ (eHalf ℓ k - 1) := by
        rw [← pow_succ', Nat.sub_add_cancel (by omega)]
      have hp_pos : 1 ≤ p ^ (eHalf ℓ k - 1) := Nat.one_le_pow _ _ hp.pos
      have hmul2 : p ^ eHalf ℓ k + p ^ (eHalf ℓ k - 1) ≤ 3 * (p ^ (eHalf ℓ k - 1) * (p - 1)) := by
        calc p ^ eHalf ℓ k + p ^ (eHalf ℓ k - 1) = (p + 1) * p ^ (eHalf ℓ k - 1) := by
              rw [hpr_mul]; ring
          _ ≤ 3 * (p - 1) * p ^ (eHalf ℓ k - 1) := Nat.mul_le_mul_right _ (by omega)
          _ = 3 * (p ^ (eHalf ℓ k - 1) * (p - 1)) := by ring
      omega
  have hne13 : p ^ (eTot ℓ k - 1) * c * (2 * expN p ℓ k) ≠ p ^ (2 * eTot ℓ k - 2) * (p - 1) -
      p ^ (eTot ℓ k - 1) * c * (2 * sParam p ℓ k) := fun heq ↦ hndvd_c (eHalf ℓ k - 1) le_rfl
    (((hp.coprime_iff_not_dvd.mpr fun h ↦ not_dvd_sParam hp hp2 hℓ hℓ2 hpℓ hk hord
      (hcop2.dvd_of_dvd_mul_left h)).pow_left _).dvd_of_dvd_mul_right ⟨p - 1,
      case12_eq_s_iff (d := 0) hp hp2 hℓ hℓ2 hpℓ hk hord
        (by simpa using hbs.le.trans (hpow_er_lt.le.trans (Nat.le_mul_of_pos_right _ (by omega))))
        (by simpa using heq)⟩)
  have hne14 : p ^ (eTot ℓ k - 1) * c * (2 * expN p ℓ k) ≠ p ^ (2 * eTot ℓ k - 2) * (p - 1) :=
    fun heq ↦ hndvd_c (eTot ℓ k - 1) (by have := two_mul_eHalf hℓ hℓ2 hk; omega)
      (((hp.coprime_iff_not_dvd.mpr fun h ↦ not_dvd_expN hp hp2 hℓ hℓ2 hpℓ hk hord
        (hcop2.dvd_of_dvd_mul_left h)).pow_left _).dvd_of_dvd_mul_right
        ⟨p - 1, case12_eq14_iff hp hℓ hℓ2 hk heq⟩)
  have hlt_er : p ^ (eTot ℓ k - 1) * p ^ eHalf ℓ k < p ^ (2 * eTot ℓ k - 2) * (p - 1) :=
    lt_of_lt_of_le hpow_er_lt (Nat.le_mul_of_pos_right _ (by omega))
  exact (card_nonzero_weights_of_four _ _ _ _ _ _ _ _ _ _ hw ⟨hw1_pos, by omega, by omega⟩
    ⟨by omega, by omega, hf₂⟩ ⟨by omega, by omega, by omega⟩ hne12 hne14 (by omega)
    (fun _ ↦ ⟨by omega, by omega, hne13, by omega, by omega⟩)).trans (ite_true_eq hf₃)

lemma table456_weights_real_aux {p ℓ k c : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hℓ : ℓ.Prime)
    (hℓ2 : ℓ ≠ 2) (hpℓ : p ≠ ℓ) (hk : 0 < k) (hord : orderOf (p : ZMod (2 * ℓ ^ k)) = eTot ℓ k)
    (hcℓ : c ≤ ℓ) :
    ((p ^ (2 * eTot ℓ k - 1) - p ^ (eTot ℓ k - 1) * (c * expN p ℓ k) : ℕ) : ℝ) =
        (p : ℝ) ^ (2 * eTot ℓ k - 1) -
          (p : ℝ) ^ (eTot ℓ k - 1) * (c : ℝ) * (((p : ℝ) ^ eTot ℓ k - 1) / (2 * (ℓ : ℝ) ^ k)) ∧
      ((p ^ (2 * eTot ℓ k - 2) * (p - 1) - p ^ (eTot ℓ k - 1) * p ^ eHalf ℓ k +
          p ^ (eTot ℓ k - 1) * (c * sParam p ℓ k) : ℕ) : ℝ) =
        (p : ℝ) ^ (2 * eTot ℓ k - 2) * ((p : ℝ) - 1) -
          (p : ℝ) ^ (eTot ℓ k - 1) * Real.sqrt ((p : ℝ) ^ eTot ℓ k) + (p : ℝ) ^ (eTot ℓ k - 1) *
            (c : ℝ) * ((Real.sqrt ((p : ℝ) ^ eTot ℓ k) + 1) / (2 * (ℓ : ℝ) ^ k)) ∧
      ((p ^ (2 * eTot ℓ k - 2) * (p - 1) + p ^ (eTot ℓ k - 1) * (c * sParam p ℓ k) : ℕ) : ℝ) =
        (p : ℝ) ^ (2 * eTot ℓ k - 2) * ((p : ℝ) - 1) + (p : ℝ) ^ (eTot ℓ k - 1) * (c : ℝ) *
          ((Real.sqrt ((p : ℝ) ^ eTot ℓ k) + 1) / (2 * (ℓ : ℝ) ^ k)) ∧
      ((p ^ (2 * eTot ℓ k - 2) * (p - 1) : ℕ) : ℝ) =
        (p : ℝ) ^ (2 * eTot ℓ k - 2) * ((p : ℝ) - 1) := by
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have hle_w1 : p ^ (eTot ℓ k - 1) * (c * expN p ℓ k) ≤ p ^ (2 * eTot ℓ k - 1) := by
    rw [pow_two_eTot_sub_one_eq_mul_pow hℓ hℓ2 hk]
    exact (Nat.mul_lt_mul_of_pos_left (mul_expN_lt hp hp2 hℓ hℓ2 hpℓ hk hord hcℓ)
      (Nat.pow_pos hp.pos)).le
  have hpr_le : p ^ (eTot ℓ k - 1) * p ^ eHalf ℓ k ≤ p ^ (2 * eTot ℓ k - 2) * (p - 1) :=
    (pow_eTot_sub_one_mul_pow_eHalf_le hp hℓ hℓ2 hk).trans (Nat.le_mul_of_pos_right _ (by omega))
  have hcp : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by rw [Nat.cast_sub hp.one_lt.le, Nat.cast_one]
  have hs := sParam_eq_sqrt_div_real hp hp2 hℓ hℓ2 hpℓ hk hord
  have hr := real_sqrt_pow_eTot_real p ℓ k hℓ hℓ2 hk
  exact ⟨by
      rw [Nat.cast_sub hle_w1]; push_cast
      rw [expN_eq_div_real hp hp2 hℓ hℓ2 hpℓ hk hord]; ring,
    by rw [Nat.cast_add, Nat.cast_sub hpr_le]; push_cast [hcp]; rw [hs, hr]; ring,
    by push_cast [hcp]; rw [hs, hr]; ring, by push_cast [hcp]; rfl⟩

lemma weightDistribution_case456_aux {p ℓ k c : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2) (hpℓ : p ≠ ℓ) (hk : 0 < k)
    (hord : orderOf (p : ZMod (2 * ℓ ^ k)) = eTot ℓ k) {Fq : Type*} [Field Fq] [Fintype Fq]
    [DecidableEq Fq] [Algebra (ZMod p) Fq] (hcard : Fintype.card Fq = p ^ eTot ℓ k)
    {u : ZMod p} (hu : u ≠ 0) (Q : Finset ℕ) (hQ : Q ⊆ PSet ℓ k) (hQcard : Q.card = c)
    (hcℓ : c ≤ ℓ)
    (hc0 : ∀ [CharP Fq p] (γ : Fq), (∃ g : ZMod p, g ≠ 0 ∧ algebraMap (ZMod p) Fq g = γ) →
      countCodewordZero1 p ℓ k u γ 0 = p ^ (eTot ℓ k - 1) * (c * expN p ℓ k))
    (hc1d : ∀ [CharP Fq p] (α : Fqˣ), Subgroup.zpowers α = ⊤ → ∀ γ δ : Fq,
      (∃ g : ZMod p, g ≠ 0 ∧ algebraMap (ZMod p) Fq g = γ) → δ ≠ 0 →
      countCodewordZero1 p ℓ k u γ δ = if negIndMod ℓ k α δ ∈ Q then
          p ^ (2 * eTot ℓ k - 2) + p ^ (eTot ℓ k - 1) * p ^ eHalf ℓ k -
            p ^ (eTot ℓ k - 1) * (c * sParam p ℓ k)
        else p ^ (2 * eTot ℓ k - 2) - p ^ (eTot ℓ k - 1) * (c * sParam p ℓ k)) (w : ℕ) :
    (tracePairCode p (definingSetD1 p ℓ k (Fq := Fq) u) :
        Set (↥(definingSetD1 p ℓ k (Fq := Fq) u) → ZMod p)).weightDistribution w =
      (if w = 0 then 1 else 0) +
        (if w = p ^ (2 * eTot ℓ k - 1) - p ^ (eTot ℓ k - 1) * (c * expN p ℓ k) then p - 1 else 0) +
        (if w = p ^ (2 * eTot ℓ k - 2) * (p - 1) - p ^ (eTot ℓ k - 1) * p ^ eHalf ℓ k +
            p ^ (eTot ℓ k - 1) * (c * sParam p ℓ k) then (p - 1) * (c * expN p ℓ k) else 0) +
        (if w = p ^ (2 * eTot ℓ k - 2) * (p - 1) + p ^ (eTot ℓ k - 1) * (c * sParam p ℓ k) then
          (p - 1) * ((2 * ℓ ^ k - c) * expN p ℓ k) else 0) +
        (if w = p ^ (2 * eTot ℓ k - 2) * (p - 1) then
          (p ^ eTot ℓ k - 1) + (p ^ eTot ℓ k - p) * p ^ eTot ℓ k else 0) := by
  have : CharP Fq p := (Algebra.charP_iff (ZMod p) Fq p).mp inferInstance
  obtain ⟨α, hα_gen⟩ := IsCyclic.exists_generator (α := Fqˣ)
  have hα : Subgroup.zpowers α = ⊤ := eq_top_iff.mpr fun x _ ↦ hα_gen x
  have hp : p.Prime := Fact.out; have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have hA := pow_two_sub_pow_pred hp hℓ hℓ2 hk
  have hcs_lt : p ^ (eTot ℓ k - 1) * (c * sParam p ℓ k) ≤ p ^ (eTot ℓ k - 1) * p ^ eHalf ℓ k :=
    Nat.mul_le_mul_left _ (Nat.le_trans (Nat.mul_le_mul_right _ hcℓ)
      (ell_mul_sParam_lt hp hp2 hℓ hℓ2 hpℓ hk hord).le)
  have hpr := pow_eTot_sub_one_mul_pow_eHalf_le hp hℓ hℓ2 hk
  have hCB : p ^ (eTot ℓ k - 1) * p ^ eHalf ℓ k ≤ p ^ (2 * eTot ℓ k - 2) * (p - 1) :=
    hpr.trans (Nat.le_mul_of_pos_right _ (by omega))
  have hScard : (PSet ℓ k \ Q).card = 2 * ℓ ^ k - c := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hQ, card_PSet, hQcard]
  have hwt (γ δ : Fq) : hammingNorm (tracePairMap p (definingSetD1 p ℓ k (Fq := Fq) u) (γ, δ)) =
      p ^ (2 * eTot ℓ k - 1) - countCodewordZero1 p ℓ k u γ δ := by
    rw [hammingNorm_tracePairMap_eq_card_sub, ← countCodewordZero1_def,
      card_definingSetD1_of_ord hp2 hℓ hℓ2 hpℓ hk hord hcard u, ite_false_eq hu]
  have h5 := weightDistribution_of_five_pieces hp2 hℓ hℓ2 hpℓ hk hord hcard u hα Q hQ
    (p ^ (2 * eTot ℓ k - 1) - p ^ (eTot ℓ k - 1) * (c * expN p ℓ k))
    (p ^ (2 * eTot ℓ k - 2) * (p - 1) - p ^ (eTot ℓ k - 1) * p ^ eHalf ℓ k +
      p ^ (eTot ℓ k - 1) * (c * sParam p ℓ k))
    (p ^ (2 * eTot ℓ k - 2) * (p - 1) + p ^ (eTot ℓ k - 1) * (c * sParam p ℓ k))
    (p ^ (2 * eTot ℓ k - 2) * (p - 1))
    (fun γ δ hγ hδ ↦ by rw [hwt, hδ, hc0 γ hγ])
    (fun γ δ hγ hδ hmem ↦ by rw [hwt, hc1d α hα γ δ hγ hδ, ite_true_eq hmem]; omega)
    (fun γ δ hγ hδ hmem ↦ by rw [hwt, hc1d α hα γ δ hγ hδ, ite_false_eq hmem]; omega)
    (fun γ δ hgd hγ ↦ by
      have hZ := countCodewordZero1_ne_zero_nat hp2 hℓ hℓ2 hpℓ hk hord hcard hα hu hgd
      dsimp only at hZ; rw [hwt, hZ, ite_false_eq hγ]; omega) w
  rwa [hQcard, hScard] at h5

lemma card_nonzero_weights_case456_aux {ι R : Type*} [Fintype ι] [Zero R] [DecidableEq R]
    (C : Set (ι → R)) {p ℓ k c f₂ f₃ : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hℓ : ℓ.Prime)
    (hℓ2 : ℓ ≠ 2) (hpℓ : p ≠ ℓ) (hk : 0 < k) (hord : orderOf (p : ZMod (2 * ℓ ^ k)) = eTot ℓ k)
    (he4 : 4 ≤ eTot ℓ k) (hc1 : 1 ≤ c) (hcℓ : c ≤ ℓ) (hc_mem : c = 1 ∨ c = ℓ ∨ c = ℓ - 1)
    (hnot : ¬ (p = 3 ∧ ℓ = 5 ∧ k = 1 ∧ c = 4)) (hf₂ : 0 < f₂) (hf₃ : 0 < f₃)
    (hw : ∀ w : ℕ, C.weightDistribution w = (if w = 0 then 1 else 0) +
        (if w = p ^ (2 * eTot ℓ k - 1) - p ^ (eTot ℓ k - 1) * (c * expN p ℓ k) then p - 1 else 0) +
        (if w = p ^ (2 * eTot ℓ k - 2) * (p - 1) - p ^ (eTot ℓ k - 1) * p ^ eHalf ℓ k +
            p ^ (eTot ℓ k - 1) * (c * sParam p ℓ k) then f₂ else 0) +
        (if w = p ^ (2 * eTot ℓ k - 2) * (p - 1) + p ^ (eTot ℓ k - 1) * (c * sParam p ℓ k) then
          f₃ else 0) +
        (if w = p ^ (2 * eTot ℓ k - 2) * (p - 1) then
          (p ^ eTot ℓ k - 1) + (p ^ eTot ℓ k - p) * p ^ eTot ℓ k else 0)) :
    #{w ∈ Finset.Icc 1 (p ^ (2 * eTot ℓ k - 1)) | C.weightDistribution w ≠ 0} = 4 := by
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have hr2 : 2 ≤ eHalf ℓ k := by have := two_mul_eHalf hℓ hℓ2 hk; omega
  have hpe1 : 0 < p ^ (eTot ℓ k - 1) := Nat.pow_pos hp.pos
  have hpow_er_lt := pow_eTot_sub_one_mul_pow_eHalf_lt_of_four_le hp hℓ hℓ2 hk he4
  have hA := pow_two_sub_pow_pred hp hℓ hℓ2 hk
  have hw1_lt : p ^ (eTot ℓ k - 1) * (c * expN p ℓ k) < p ^ (2 * eTot ℓ k - 1) := by
    rw [pow_two_eTot_sub_one_eq_mul_pow hℓ hℓ2 hk]
    exact Nat.mul_lt_mul_of_pos_left (mul_expN_lt hp hp2 hℓ hℓ2 hpℓ hk hord hcℓ) hpe1
  have hcs_mul : p ^ (eTot ℓ k - 1) * (c * sParam p ℓ k) < p ^ (eTot ℓ k - 1) * p ^ eHalf ℓ k :=
    Nat.mul_lt_mul_of_pos_left (lt_of_le_of_lt (Nat.mul_le_mul_right _ hcℓ)
      (ell_mul_sParam_lt hp hp2 hℓ hℓ2 hpℓ hk hord)) hpe1
  have hpe_gt : p < p ^ eTot ℓ k :=
    lt_of_eq_of_lt (pow_one p).symm (Nat.pow_lt_pow_right hp.one_lt (by omega))
  have hℓ_pow := pow_pred_le_pow hℓ hk
  have hndvd_c : ∀ m, eHalf ℓ k - 1 ≤ m → ¬ p ^ m ∣ c := fun m hm hd ↦ by
    have hd1 : p ^ (eHalf ℓ k - 1) ∣ c := (Nat.pow_dvd_pow p hm).trans hd
    have hle := Nat.le_of_dvd hc1 hd1
    by_cases h57 : k = 1 ∧ (ℓ = 5 ∨ ℓ = 7)
    · rcases h57 with ⟨rfl, rfl | rfl⟩
      · have hr2' : eHalf 5 1 = 2 := by rw [eHalf_def, eTot_eq hℓ hk]; decide
        rw [hr2', show (2 - 1 : ℕ) = 1 by decide, pow_one] at hd1 hle
        rcases hc_mem with rfl | rfl | rfl <;> [omega;
          exact hpℓ ((Nat.prime_dvd_prime_iff_eq hp hℓ).mp hd1);
          exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp
            (hp.dvd_of_dvd_pow (show p ∣ 2 ^ 2 from hd1)))]
      · have hr3' : eHalf 7 1 = 3 := by rw [eHalf_def, eTot_eq hℓ hk]; decide
        have := Nat.pow_le_pow_left hp3 2
        rw [hr3', show (3 - 1 : ℕ) = 2 by decide] at hle; omega
    · have := two_mul_pow_lt_pow_eHalf_sub_one hp hp2 hℓ hℓ2 hpℓ hk h57 he4; omega
  have hne12 : p ^ (2 * eTot ℓ k - 1) - p ^ (eTot ℓ k - 1) * (c * expN p ℓ k) ≠
      p ^ (2 * eTot ℓ k - 2) * (p - 1) - p ^ (eTot ℓ k - 1) * p ^ eHalf ℓ k +
        p ^ (eTot ℓ k - 1) * (c * sParam p ℓ k) := fun heq ↦ by
    have hc_eq := case456_eq_s_iff (d := 1) hp hp2 hℓ hℓ2 hpℓ hk hord hw1_lt.le
      (by simpa only [one_mul] using hpow_er_lt.le.trans (Nat.le_mul_of_pos_right _ (by omega)))
      (by simpa using heq)
    have h2s := two_mul_pow_mul_sParam hp hp2 hℓ hℓ2 hpℓ hk hord
    have hpr_mul : p ^ eHalf ℓ k = p * p ^ (eHalf ℓ k - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel (by omega)]
    have hc_lt : c < 2 * ℓ ^ k := by omega
    have h1 : c * (p * p ^ (eHalf ℓ k - 1) + 1) = 2 * ℓ ^ k * (p ^ (eHalf ℓ k - 1) + 1) := by
      rw [← hpr_mul, ← h2s, ← hc_eq]; ring
    have hcp_gt : 2 * ℓ ^ k < c * p := by
      by_contra! hle
      have := Nat.mul_le_mul_right (p ^ (eHalf ℓ k - 1)) hle; zify at h1 this; nlinarith
    have hmul : p ^ (eHalf ℓ k - 1) * (c * p - 2 * ℓ ^ k) = 2 * ℓ ^ k - c := by
      zify [hc_lt.le, hcp_gt.le]
      have h1z : (c : ℤ) * (p * (p : ℤ) ^ (eHalf ℓ k - 1) + 1) =
          2 * (ℓ : ℤ) ^ k * ((p : ℤ) ^ (eHalf ℓ k - 1) + 1) := by exact_mod_cast h1
      linear_combination h1z
    have hle_pow : p ^ (eHalf ℓ k - 1) ≤ 2 * ℓ ^ k - c :=
      (Nat.le_mul_of_pos_right _ (by omega : 1 ≤ c * p - 2 * ℓ ^ k)).trans hmul.le
    by_cases h57 : k = 1 ∧ (ℓ = 5 ∨ ℓ = 7)
    · rcases h57 with ⟨rfl, rfl | rfl⟩
      · have hr2' : eHalf 5 1 = 2 := by rw [eHalf_def, eTot_eq hℓ hk]; decide
        rw [hr2', pow_one] at hmul; rw [pow_one] at hcp_gt
        have hdvd : p ∣ 10 - c := ⟨c * p - 10, hmul.symm⟩
        rcases hc_mem with rfl | rfl | rfl <;> [
          (have := Nat.le_of_dvd (by omega) hdvd; omega);
          exact hpℓ ((Nat.prime_dvd_prime_iff_eq hp hℓ).mp hdvd);
          exact hnot ⟨(Nat.prime_dvd_prime_iff_eq hp (by decide)).mp ((hp.dvd_mul.mp
            (hdvd : p ∣ 2 * 3)).resolve_left fun h2 ↦
              hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h2)), rfl, rfl, rfl⟩]
      · have hr3' : eHalf 7 1 = 3 := by rw [eHalf_def, eTot_eq hℓ hk]; decide
        rw [hr3', show (3 - 1 : ℕ) = 2 by decide, pow_one] at hle_pow; rw [pow_one] at hcp_gt
        have hp9 : 9 ≤ p ^ 2 := by simpa using Nat.pow_le_pow_left hp3 2
        rcases hc_mem with rfl | rfl | rfl
        · have : 225 ≤ p ^ 2 := by simpa using Nat.pow_le_pow_left (by omega : 15 ≤ p) 2
          omega
        · omega
        · omega
    · have := two_mul_pow_lt_pow_eHalf_sub_one hp hp2 hℓ hℓ2 hpℓ hk h57 he4; omega
  have hne13 : p ^ (2 * eTot ℓ k - 1) - p ^ (eTot ℓ k - 1) * (c * expN p ℓ k) ≠
      p ^ (2 * eTot ℓ k - 2) * (p - 1) + p ^ (eTot ℓ k - 1) * (c * sParam p ℓ k) :=
    fun heq ↦ hndvd_c (eHalf ℓ k - 1) le_rfl (((hp.coprime_iff_not_dvd.mpr
      (not_dvd_sParam hp hp2 hℓ hℓ2 hpℓ hk hord)).pow_left _).dvd_of_dvd_mul_right ⟨1, by
        simpa using case456_eq_s_iff (d := 0) hp hp2 hℓ hℓ2 hpℓ hk hord hw1_lt.le (by simp)
          (by simpa using heq)⟩)
  have hne14 : p ^ (2 * eTot ℓ k - 1) - p ^ (eTot ℓ k - 1) * (c * expN p ℓ k) ≠
      p ^ (2 * eTot ℓ k - 2) * (p - 1) := fun heq ↦
    hndvd_c (eTot ℓ k - 1) (by have := two_mul_eHalf hℓ hℓ2 hk; omega)
      (((hp.coprime_iff_not_dvd.mpr (not_dvd_expN hp hp2 hℓ hℓ2 hpℓ hk hord)).pow_left
        _).dvd_of_dvd_mul_right ⟨1, by simpa using case456_eq14_iff hp hℓ hℓ2 hk hw1_lt.le heq⟩)
  have hlt_er : p ^ (eTot ℓ k - 1) * p ^ eHalf ℓ k < p ^ (2 * eTot ℓ k - 2) * (p - 1) :=
    lt_of_lt_of_le hpow_er_lt (Nat.le_mul_of_pos_right _ (by omega))
  have hpos_cs : 0 < p ^ (eTot ℓ k - 1) * (c * sParam p ℓ k) :=
    Nat.mul_pos hpe1 (Nat.mul_pos hc1 (sParam_pos hp hp2 hℓ hℓ2 hpℓ hk hord))
  exact (card_nonzero_weights_of_four _ _ _ _ _ _ _ _ _ _ hw ⟨by omega, by omega, by omega⟩
    ⟨by omega, by omega, hf₂⟩ ⟨by omega, by omega, by omega⟩ hne12 hne14 (by omega)
    (fun _ ↦ ⟨by omega, by omega, hne13, by omega, by omega⟩)).trans (ite_true_eq hf₃)

end WeightHelpers

end Papers.arxiv_2510_25578
