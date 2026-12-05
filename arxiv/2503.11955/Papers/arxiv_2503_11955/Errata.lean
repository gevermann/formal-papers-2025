module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: G. Shibukawa, S. Tsuchimi, "A
   generalization of Zwegers' multivariable $\mu$-function", arXiv:2503.11955,
   https://arxiv.org/abs/2503.11955v1. Original paper copyright (c) 2025 G. Shibukawa and
   S. Tsuchimi, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2503_11955.ModularTransformations

import PaperLib.Analysis.MacdonaldPolynomialsAt.QPochhammer
import PaperLib.NumberTheory.ModularForms.MordellIntegral
import PaperLib.NumberTheory.ModularForms.WeierstrassZeta
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import TauCeti.Analysis.SpecialFunctions.Elliptic.Period.Pair

/-!
# Explicit Counterexamples for Source Discrepancies in `arXiv:2503.11955v1`

Compiling genuine-carrier disproofs and explicit counterexample witnesses (under standard Lean
axioms) for all five verified errata in G. Shibukawa and S. Tsuchimi, *"A generalization of
Zwegers' multivariable $\mu$-function"* (`arXiv:2503.11955v1`).

## Main declarations

* Erratum 1 (Definition 2, `main.tex:403`): `multiGenMuLiteral`, `multiGenMuLiteral_def`,
  `multiMu_half_half_I_mul_theta_re`, `multiGenMuLiteral_half_half_I_mul_theta_re_pos`,
  `erratum_def2_literal_eq_1_17_false`.
* Erratum 2 (eq. (1.16), `main.tex:412`): `erratum_eq_1_16_witness`,
  `erratum_eq_1_16_even_u1_eq_v_false`, `erratum_eq_1_16_literal_false`.
* Erratum 3 (Theorem 1 eq. (1.20), `main.tex:470`): `erratum_thm1_1_20_literal_false`.
* Erratum 4 (Lemma 2 eq. (2.20), `main.tex:1000`): `erratum_lem2_2_20_literal_false`.
* Erratum 5 (Corollary 6 eq. (4.12), `main.tex:1888`): `erratum_cor6_4_12_literal_false`.

## Source correspondence

* `main.tex` (`arXiv:2503.11955v1`):
  - Definition 2 (`L403`), eq. (1.16) (`L412`), Theorem 1 eq. (1.20) (`L470`),
    Lemma 2 eq. (2.20) (`L1000`), and Corollary 6 eq. (4.12) (`L1888`).
-/

namespace Papers.arxiv_2503_11955

open Complex Filter MeasureTheory Set Topology
open scoped UpperHalfPlane Real

public section

/-! ### Shared Lattice, Numeric, $q$-Pochhammer, and Bilateral-Series Helpers -/

private lemma real_not_int_of_Ioo {r : ℝ} (h0 : 0 < r) (h1 : r < 1) (n : ℤ) : r ≠ (n : ℝ) := by
  intro h
  rcases le_or_gt n 0 with hn | hn
  · have : (n : ℝ) ≤ 0 := Int.cast_nonpos.mpr hn; linarith
  · have : (1 : ℝ) ≤ (n : ℝ) := Int.cast_one_le_of_pos hn; linarith

private lemma real_not_int_of_neg_Ioo {r : ℝ} (h0 : -1 < r) (h1 : r < 0) (n : ℤ) :
    r ≠ (n : ℝ) := by
  intro h
  rcases le_or_gt n (-1) with hn | hn
  · have : (n : ℝ) ≤ -1 := by exact_mod_cast hn
    linarith
  · have : (0 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : (0 : ℤ) ≤ n)
    linarith

private lemma notMem_lattice_I_of_re {z : ℂ} (hz : ∀ n : ℤ, z.re ≠ (n : ℝ)) :
    z ∉ UpperHalfPlane.I.periodPair.lattice := by
  intro hmem
  obtain ⟨m, n, hmn⟩ := PeriodPair.mem_lattice.mp hmem
  simp only [UpperHalfPlane.periodPair_ω₁, UpperHalfPlane.periodPair_ω₂,
    UpperHalfPlane.coe_I] at hmn
  have hre : (n : ℝ) = z.re := by simpa [Complex.add_re, Complex.mul_re] using congrArg re hmn
  exact hz n hre.symm

private lemma real_notMem_lattice {τ : ℍ} (r : ℝ) (hr : ∀ n : ℤ, r ≠ (n : ℝ)) :
    (r : ℂ) ∉ τ.periodPair.lattice := by
  intro hmem
  obtain ⟨m, n, hmn⟩ := PeriodPair.mem_lattice.mp hmem
  simp only [UpperHalfPlane.periodPair_ω₁, UpperHalfPlane.periodPair_ω₂] at hmn
  have him : (m : ℝ) * τ.im = 0 := by
    simpa [Complex.add_im, Complex.mul_im] using congrArg im hmn
  have hm0 : m = 0 := Int.cast_eq_zero.mp ((mul_eq_zero.mp him).resolve_right τ.im_ne_zero)
  subst hm0
  have hre : (n : ℝ) = r := by simpa using congrArg re hmn
  exact hr n hre.symm

private lemma half_notMem_lattice (τ : ℍ) : (1 / 2 : ℂ) ∉ τ.periodPair.lattice := by
  simpa using real_notMem_lattice (1 / 2) (real_not_int_of_Ioo (by norm_num) (by norm_num))

private lemma quarter_notMem_lattice (τ : ℍ) : (1 / 4 : ℂ) ∉ τ.periodPair.lattice := by
  simpa using real_notMem_lattice (1 / 4) (real_not_int_of_Ioo (by norm_num) (by norm_num))

private lemma neg_quarter_notMem_lattice (τ : ℍ) : -(1 / 4 : ℂ) ∉ τ.periodPair.lattice := by
  have h : -(1 / 4 : ℂ) = (((-1 / 4 : ℝ) : ℂ)) := by push_cast; ring
  rw [h]
  exact real_notMem_lattice (-1 / 4) (real_not_int_of_neg_Ioo (by norm_num) (by norm_num))

private lemma sixth_notMem_lattice (τ : ℍ) : (1 / 6 : ℂ) ∉ τ.periodPair.lattice := by
  simpa using real_notMem_lattice (1 / 6) (real_not_int_of_Ioo (by norm_num) (by norm_num))

private lemma qParam_I_eq : qParam UpperHalfPlane.I = (Real.exp (-2 * π) : ℂ) := by
  rw [qParam_def, UpperHalfPlane.coe_I, Complex.ofReal_exp]
  congr 1; push_cast; linear_combination (2 * (π : ℂ)) * Complex.I_sq

private lemma exp_one_gt_2718 : (2.718 : ℝ) < Real.exp 1 := by
  linarith [Real.exp_one_gt_d9]

private lemma exp_pi_gt_20 : (20 : ℝ) < Real.exp π := by
  have h1 : (20 : ℝ) < (2.718 : ℝ) ^ 3 := by norm_num
  have h2 : (2.718 : ℝ) ^ 3 < Real.exp 1 ^ 3 := by gcongr; exact exp_one_gt_2718
  have h3 : Real.exp 1 ^ 3 = Real.exp 3 := by rw [← Real.exp_nat_mul]; norm_num
  exact h1.trans (h2.trans (h3.trans_lt (Real.exp_lt_exp.mpr Real.pi_gt_three)))

private lemma exp_neg_two_pi_lt : Real.exp (-2 * π) < 1 / 400 := by
  have h400 : (400 : ℝ) < Real.exp (2 * π) := by
    rw [show (2 : ℝ) * π = π + π by ring, Real.exp_add]
    nlinarith [exp_pi_gt_20]
  rw [show -2 * π = -(2 * π) by ring, Real.exp_neg, inv_lt_comm₀ (Real.exp_pos _) (by norm_num)]
  linarith

private lemma exp_pi_div_four_lt_three : Real.exp (π / 4) < 3 := by
  have hlt : π / 4 < 1 := by linarith [Real.pi_lt_four]
  exact (Real.exp_lt_exp.mpr hlt).trans (by linarith [Real.exp_one_lt_d9])

private lemma exp_neg_pi_div_four_lt_half : Real.exp (-π / 4) < 1 / 2 := by
  have h16 : (2 : ℝ) ^ 4 < Real.exp π := by linarith [exp_pi_gt_20]
  have hpow : (2 : ℝ) ^ 4 < (Real.exp (π / 4)) ^ 4 := by
    rw [← Real.exp_nat_mul, show ((4 : ℕ) : ℝ) * (π / 4) = π by ring]
    exact h16
  have h2 : (2 : ℝ) < Real.exp (π / 4) := by
    by_contra hle; push Not at hle
    have := pow_le_pow_left₀ (Real.exp_pos _).le hle 4
    linarith
  rw [show -π / 4 = -(π / 4) by ring, Real.exp_neg, inv_lt_comm₀ (Real.exp_pos _) (by norm_num)]
  linarith

private lemma qPochhammerInf_ofReal_eq (a : ℝ) {q : ℝ} (hq : |q| < 1) :
    ((TauCeti.qPochhammerInf a q : ℝ) : ℂ) = TauCeti.qPochhammerInf (a : ℂ) (q : ℂ) := by
  have hqR : ‖q‖ < 1 := by simpa [Real.norm_eq_abs] using hq
  have hqC : ‖(q : ℂ)‖ < 1 := by simpa [Complex.norm_real] using hqR
  have h1 : Tendsto (fun m : ℕ ↦ ((TauCeti.qPochhammer a q m : ℝ) : ℂ)) atTop
      (𝓝 ((TauCeti.qPochhammerInf a q : ℝ) : ℂ)) :=
    (Complex.continuous_ofReal.tendsto _).comp (TauCeti.tendsto_qPochhammer hqR a)
  have h2 : Tendsto (fun m : ℕ ↦ TauCeti.qPochhammer (a : ℂ) (q : ℂ) m) atTop
      (𝓝 (TauCeti.qPochhammerInf (a : ℂ) (q : ℂ))) :=
    TauCeti.tendsto_qPochhammer hqC (a : ℂ)
  have h1' : Tendsto (fun m : ℕ ↦ TauCeti.qPochhammer (a : ℂ) (q : ℂ) m) atTop
      (𝓝 ((TauCeti.qPochhammerInf a q : ℝ) : ℂ)) :=
    h1.congr fun m ↦ (TauCeti.map_qPochhammer Complex.ofRealHom a q m)
  exact tendsto_nhds_unique h1' h2

private lemma one_add_le_qPochhammerInf_neg {c q : ℝ} (hc : 0 ≤ c) (hq0 : 0 ≤ q) (hq1 : q < 1) :
    1 + c ≤ TauCeti.qPochhammerInf (-c) q := by
  have hq : ‖q‖ < 1 := by rw [Real.norm_of_nonneg hq0]; exact hq1
  refine ge_of_tendsto (TauCeti.tendsto_qPochhammer hq (-c))
    (Filter.eventually_atTop.mpr ⟨1, fun m hm ↦ ?_⟩)
  cases m with
  | zero => omega
  | succ k =>
    rw [TauCeti.qPochhammer_succ_left, sub_neg_eq_add]
    have hge1 : 1 ≤ TauCeti.qPochhammer (-c * q) q k := by
      rw [TauCeti.qPochhammer_def]
      induction Finset.range k using Finset.induction_on with
      | empty => simp
      | @insert j s hj ih =>
        rw [Finset.prod_insert hj]
        have hterm : 1 ≤ 1 - -c * q * q ^ j := by
          have : 0 ≤ c * q * q ^ j := by positivity
          linarith
        nlinarith
    nlinarith

private lemma tsum_int_split {E : Type*} [NormedAddCommGroup E] [CompleteSpace E] {f : ℤ → E}
    (hf : Summable f) :
    ∑' n : ℤ, f n = (∑' k : ℕ, f (k : ℤ)) + ∑' k : ℕ, f (-((k : ℤ) + 1)) := by
  have h1 : Summable fun k : ℕ ↦ f (k : ℤ) := hf.comp_injective Nat.cast_injective
  have h2 : Summable fun k : ℕ ↦ f (-((k : ℤ) + 1)) :=
    hf.comp_injective (fun a b hab ↦ by omega)
  exact tsum_of_nat_of_neg_add_one h1 h2

private lemma nat_tri_ge (k : ℕ) : k ≤ k * (k + 1) / 2 := by
  have : 2 * k ≤ k * (k + 1) := by
    calc 2 * k = k * 2 := by ring
      _ ≤ k * (k + 1) := by
          rcases k with _ | k
          · simp
          · exact Nat.mul_le_mul_left _ (by omega)
  omega

private lemma int_neg_succ_tri (k : ℕ) :
    (-((k : ℤ) + 1)) * (-((k : ℤ) + 1) + 1) / 2 = ((k * (k + 1) / 2 : ℕ) : ℤ) := by
  have h1 : (-((k : ℤ) + 1)) * (-((k : ℤ) + 1) + 1) = ((k * (k + 1) : ℕ) : ℤ) := by
    push_cast; ring
  rw [h1]; exact_mod_cast rfl

private lemma tsum_pow_tri_tail_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    ∑' k : ℕ, r ^ ((k + 1) * (k + 2) / 2) ≤ r / (1 - r) := by
  have hgeom : Summable fun k : ℕ ↦ r * r ^ k := (summable_geometric_of_lt_one hr0 hr1).mul_left r
  have hle : ∀ k : ℕ, r ^ ((k + 1) * (k + 2) / 2) ≤ r * r ^ k := fun k ↦ by
    rw [← pow_succ']
    exact pow_le_pow_of_le_one hr0 hr1.le (nat_tri_ge (k + 1))
  have hs : Summable fun k : ℕ ↦ r ^ ((k + 1) * (k + 2) / 2) :=
    Summable.of_nonneg_of_le (fun _ ↦ pow_nonneg hr0 _) hle hgeom
  calc ∑' k : ℕ, r ^ ((k + 1) * (k + 2) / 2)
      ≤ ∑' k : ℕ, r * r ^ k := hs.tsum_le_tsum hle hgeom
    _ = r / (1 - r) := by rw [tsum_mul_left, tsum_geometric_of_lt_one hr0 hr1, div_eq_mul_inv]

/-- Shared lower bound for the bilateral series
$\sum_{n \in \mathbb{Z}} \frac{i}{1 + q_0^n} s^n q_0^{n(n+1)/2}$ with $q_0 = e^{-2\pi}$ and
$|s| = 1$, used in Errata 2 and 3. -/
private lemma norm_multiMu_half_unit_gt (s : ℂ) (hs : ‖s‖ = 1) :
    (2 / 5 : ℝ) <
      ‖∑' n : ℤ, (I / (1 + (Real.exp (-2 * π) : ℂ) ^ n)) *
        s ^ n * (Real.exp (-2 * π) : ℂ) ^ (n * (n + 1) / 2)‖ := by
  set q₀ : ℝ := Real.exp (-2 * π)
  have hq0 : 0 < q₀ := Real.exp_pos _
  have hq1 : q₀ < 1 / 400 := exp_neg_two_pi_lt
  have hq_lt1 : q₀ < 1 := by linarith
  let f : ℤ → ℂ := fun n ↦ (I / (1 + (q₀ : ℂ) ^ n)) * s ^ n * (q₀ : ℂ) ^ (n * (n + 1) / 2)
  have hnorm_f : ∀ n : ℤ, ‖f n‖ = q₀ ^ (n * (n + 1) / 2) / (1 + q₀ ^ n) := fun n ↦ by
    have hpos : 0 < 1 + q₀ ^ n := by positivity
    have hden : ((1 + q₀ ^ n : ℝ) : ℂ) = 1 + (q₀ : ℂ) ^ n := by push_cast; rfl
    have hnum : ((q₀ ^ (n * (n + 1) / 2) : ℝ) : ℂ) = (q₀ : ℂ) ^ (n * (n + 1) / 2) := by
      push_cast; rfl
    dsimp only [f]
    rw [← hden, ← hnum, norm_mul, norm_mul, norm_div, norm_I, norm_zpow, hs, one_zpow, mul_one,
      Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (zpow_nonneg hq0.le _),
      Real.norm_of_nonneg hpos.le, one_div, mul_comm, div_eq_mul_inv]
  have hf_norm_le : ∀ n : ℤ, ‖f n‖ ≤ q₀ ^ (n * (n + 1) / 2) := fun n ↦ by
    rw [hnorm_f]
    exact div_le_self (zpow_nonneg hq0.le _) (by linarith [zpow_pos hq0 n])
  have hf_sum_pos : Summable fun k : ℕ ↦ f (k : ℤ) := by
    refine Summable.of_norm_bounded (summable_geometric_of_lt_one hq0.le hq_lt1) fun k ↦ ?_
    refine (hf_norm_le k).trans ?_
    have htri : (k : ℤ) * ((k : ℤ) + 1) / 2 = ((k * (k + 1) / 2 : ℕ) : ℤ) := by
      exact_mod_cast rfl
    rw [htri, zpow_natCast]
    exact pow_le_pow_of_le_one hq0.le hq_lt1.le (nat_tri_ge k)
  have hf_sum_neg : Summable fun k : ℕ ↦ f (-((k : ℤ) + 1)) := by
    refine Summable.of_norm_bounded (summable_geometric_of_lt_one hq0.le hq_lt1) fun k ↦ ?_
    refine (hf_norm_le _).trans ?_
    rw [int_neg_succ_tri, zpow_natCast]
    exact pow_le_pow_of_le_one hq0.le hq_lt1.le (nat_tri_ge k)
  have hf_sum : Summable f := Summable.of_nat_of_neg_add_one hf_sum_pos hf_sum_neg
  have hsplit := tsum_int_split hf_sum
  rw [hf_sum_pos.tsum_eq_zero_add, hf_sum_neg.tsum_eq_zero_add] at hsplit
  have hf0 : f 0 = I / 2 := by simp [f]; ring
  have hfm1 : ‖f (-1)‖ ≤ q₀ := by
    rw [hnorm_f (-1), show (-1 : ℤ) * (-1 + 1) / 2 = 0 by norm_num, zpow_zero, zpow_neg_one]
    rw [div_le_iff₀ (by positivity)]
    have : q₀ * q₀⁻¹ = 1 := mul_inv_cancel₀ hq0.ne'
    nlinarith
  have hpos_tail : ‖∑' k : ℕ, f ((k + 1 : ℕ) : ℤ)‖ ≤ q₀ / (1 - q₀) := by
    have hgeom : Summable fun k : ℕ ↦ q₀ ^ ((k + 1) * (k + 2) / 2) :=
      Summable.of_nonneg_of_le (fun _ ↦ pow_nonneg hq0.le _)
        (fun k ↦ pow_le_pow_of_le_one hq0.le hq_lt1.le (nat_tri_ge (k + 1)))
        ((summable_geometric_of_lt_one hq0.le hq_lt1).mul_left q₀ |>.congr fun k ↦ by
          rw [← pow_succ'])
    refine (norm_tsum_le_tsum_norm (hf_sum_pos.comp_injective Nat.succ_injective).norm).trans ?_
    refine (Summable.tsum_le_tsum (fun k ↦ ?_) (hf_sum_pos.comp_injective Nat.succ_injective).norm
      hgeom).trans (tsum_pow_tri_tail_le hq0.le hq_lt1)
    refine (hf_norm_le _).trans_eq ?_
    have : ((k + 1 : ℕ) : ℤ) * (((k + 1 : ℕ) : ℤ) + 1) / 2 =
        (((k + 1) * (k + 2) / 2 : ℕ) : ℤ) := by exact_mod_cast rfl
    rw [this, zpow_natCast]
  have hneg_tail : ‖∑' k : ℕ, f (-(((k + 1 : ℕ) : ℤ) + 1))‖ ≤ q₀ / (1 - q₀) := by
    have hgeom : Summable fun k : ℕ ↦ q₀ ^ ((k + 1) * (k + 2) / 2) :=
      Summable.of_nonneg_of_le (fun _ ↦ pow_nonneg hq0.le _)
        (fun k ↦ pow_le_pow_of_le_one hq0.le hq_lt1.le (nat_tri_ge (k + 1)))
        ((summable_geometric_of_lt_one hq0.le hq_lt1).mul_left q₀ |>.congr fun k ↦ by
          rw [← pow_succ'])
    refine (norm_tsum_le_tsum_norm (hf_sum_neg.comp_injective Nat.succ_injective).norm).trans ?_
    refine (Summable.tsum_le_tsum (fun k ↦ ?_) (hf_sum_neg.comp_injective Nat.succ_injective).norm
      hgeom).trans (tsum_pow_tri_tail_le hq0.le hq_lt1)
    refine (hf_norm_le _).trans_eq ?_
    rw [int_neg_succ_tri (k + 1), zpow_natCast]
  have hrem : ‖(∑' k : ℕ, f ((k + 1 : ℕ) : ℤ)) +
      (f (-1) + ∑' k : ℕ, f (-(((k + 1 : ℕ) : ℤ) + 1)))‖ ≤ 1 / 100 := by
    have hqdiv : q₀ / (1 - q₀) ≤ 1 / 399 := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
    have h1 := norm_add_le (∑' k : ℕ, f ((k + 1 : ℕ) : ℤ))
      (f (-1) + ∑' k : ℕ, f (-(((k + 1 : ℕ) : ℤ) + 1)))
    have h2 := norm_add_le (f (-1)) (∑' k : ℕ, f (-(((k + 1 : ℕ) : ℤ) + 1)))
    linarith
  have hrewrite : ∑' n : ℤ, f n = f 0 + ((∑' k : ℕ, f ((k + 1 : ℕ) : ℤ)) +
      (f (-1) + ∑' k : ℕ, f (-(((k + 1 : ℕ) : ℤ) + 1)))) := by
    simpa [add_assoc] using hsplit
  rw [show (∑' n : ℤ, (I / (1 + (q₀ : ℂ) ^ n)) * s ^ n * (q₀ : ℂ) ^ (n * (n + 1) / 2)) =
      ∑' n : ℤ, f n from rfl, hrewrite]
  let rem : ℂ := (∑' k : ℕ, f ((k + 1 : ℕ) : ℤ)) +
    (f (-1) + ∑' k : ℕ, f (-(((k + 1 : ℕ) : ℤ) + 1)))
  have htri : ‖f 0‖ - ‖rem‖ ≤ ‖f 0 + rem‖ := by
    have h1 := norm_sub_norm_le (f 0) (-rem)
    rwa [sub_neg_eq_add, norm_neg] at h1
  have hf0_norm : ‖f 0‖ = 1 / 2 := by
    rw [hf0, norm_div, norm_I, norm_ofNat]
  have hrem' : ‖rem‖ ≤ 1 / 100 := hrem
  change (2 / 5 : ℝ) < ‖f 0 + rem‖
  linarith

/-! ### Erratum 1: Definition 2 (`main.tex:403`) vs. eq. (1.17) (`main.tex:419`) -/

/-- Literal Definition 2 (`main.tex:403`) with the misprinted numerator exponent
$e^{\pi i u_0 + \alpha \tau}$ instead of $e^{2\pi i (u_0 + \alpha \tau)}$. -/
noncomputable def multiGenMuLiteral {N : ℕ} (u : Fin (N + 1) → ℂ) (α : ℂ) (τ : ℍ) : ℂ :=
  cexp (π * I * (α - 1) * sumVec u) *
    ∑' n : Fin N → ℤ,
      (TauCeti.qPochhammerInf (cexp (π * I * u 0 + α * (τ : ℂ)) * qParam τ ^ intSum n)
          (qParam τ) /
        (cexp (-π * I * u 0) *
          TauCeti.qPochhammerInf (xCoord (u 0) * qParam τ ^ intSum n) (qParam τ))) *
        ∏ j : Fin N, ((-1 : ℂ) ^ (n j) * cexp (-2 * π * I * (n j : ℂ) * u (Fin.succ j)) *
          qParam τ ^ ((n j) * (n j + 1) / 2) / τ.jacobiOddTheta (u (Fin.succ j)))

lemma multiGenMuLiteral_def {N : ℕ} (u : Fin (N + 1) → ℂ) (α : ℂ) (τ : ℍ) :
    multiGenMuLiteral u α τ = cexp (π * I * (α - 1) * sumVec u) *
      ∑' n : Fin N → ℤ,
        (TauCeti.qPochhammerInf (cexp (π * I * u 0 + α * (τ : ℂ)) * qParam τ ^ intSum n)
            (qParam τ) /
          (cexp (-π * I * u 0) *
            TauCeti.qPochhammerInf (xCoord (u 0) * qParam τ ^ intSum n) (qParam τ))) *
          ∏ j : Fin N, ((-1 : ℂ) ^ (n j) * cexp (-2 * π * I * (n j : ℂ) * u (Fin.succ j)) *
            qParam τ ^ ((n j) * (n j + 1) / 2) / τ.jacobiOddTheta (u (Fin.succ j))) := by
  rw [multiGenMuLiteral]

/-- Witness evaluation for Erratum 1: at $N = 1$, $u = (1/2, 1/2)$, $\tau = i$, every summand of
$\mu_1(1/2, 1/2; i) \vartheta(1/2; i)$ is purely imaginary, so its real part vanishes. -/
theorem multiMu_half_half_I_mul_theta_re :
    (multiMu ![(1 / 2 : ℂ), 1 / 2] UpperHalfPlane.I *
      UpperHalfPlane.I.jacobiOddTheta (1 / 2)).re = 0 := by
  have hθ : UpperHalfPlane.I.jacobiOddTheta (1 / 2) ≠ 0 :=
    mt (UpperHalfPlane.jacobiOddTheta_eq_zero_iff _ _).mp (half_notMem_lattice UpperHalfPlane.I)
  rw [multiMu_def, ← tsum_mul_right]
  let e : ℤ ≃ (Fin 1 → ℤ) := (Equiv.funUnique (Fin 1) ℤ).symm
  rw [← e.tsum_eq]
  have hsimp : (fun n : ℤ ↦
      (cexp (π * I * ![(1 / 2 : ℂ), 1 / 2] 0) /
          (1 - xCoord (![(1 / 2 : ℂ), 1 / 2] 0) * qParam UpperHalfPlane.I ^ intSum (e n))) *
        (∏ j : Fin 1, ((-1 : ℂ) ^ (e n j) *
          cexp (-2 * π * I * (e n j : ℂ) * ![(1 / 2 : ℂ), 1 / 2] (Fin.succ j)) *
          qParam UpperHalfPlane.I ^ ((e n j) * (e n j + 1) / 2) /
          UpperHalfPlane.I.jacobiOddTheta (![(1 / 2 : ℂ), 1 / 2] (Fin.succ j)))) *
        UpperHalfPlane.I.jacobiOddTheta (1 / 2)) =
      fun n : ℤ ↦ I * (((Real.exp (-2 * π)) ^ (n * (n + 1) / 2) /
        (1 + (Real.exp (-2 * π)) ^ n) : ℝ) : ℂ) := by
    ext n
    simp only [e, intSum_def, Fin.sum_univ_one, Fin.prod_univ_one, Equiv.funUnique_symm_apply,
      Matrix.cons_val_zero, Fin.succ_zero_eq_one, Matrix.cons_val_one]
    change (cexp (π * I * (1 / 2 : ℂ)) / (1 - xCoord (1 / 2 : ℂ) * qParam UpperHalfPlane.I ^ n)) *
        ((-1 : ℂ) ^ n * cexp (-2 * π * I * (n : ℂ) * (1 / 2 : ℂ)) *
          qParam UpperHalfPlane.I ^ (n * (n + 1) / 2) / UpperHalfPlane.I.jacobiOddTheta (1 / 2)) *
        UpperHalfPlane.I.jacobiOddTheta (1 / 2) = _
    have h1 : cexp (π * I * (1 / 2 : ℂ)) = I := by
      rw [show π * I * (1 / 2 : ℂ) = (π / 2 : ℝ) * I by push_cast; ring, Complex.exp_mul_I]
      simp [Complex.cos_pi_div_two, Complex.sin_pi_div_two]
    have h2 : xCoord (1 / 2 : ℂ) = -1 := by
      rw [xCoord_def, show 2 * π * I * (1 / 2 : ℂ) = π * I by ring, Complex.exp_pi_mul_I]
    have h3 : (-1 : ℂ) ^ n * cexp (-2 * π * I * (n : ℂ) * (1 / 2 : ℂ)) = 1 := by
      rw [show -2 * π * I * (n : ℂ) * (1 / 2 : ℂ) = (n : ℂ) * (-(π * I)) by ring,
        Complex.exp_int_mul, Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one,
        ← mul_zpow]; norm_num
    rw [h1, h2, qParam_I_eq, neg_one_mul, sub_neg_eq_add]
    have hdiv : ∀ a b : ℂ, a * (b / UpperHalfPlane.I.jacobiOddTheta (1 / 2)) *
        UpperHalfPlane.I.jacobiOddTheta (1 / 2) = a * b := fun a b ↦ by field_simp [hθ]
    rw [hdiv, h3]; push_cast; ring
  have hs' : Summable fun n : ℤ ↦
      I * (((Real.exp (-2 * π)) ^ (n * (n + 1) / 2) / (1 + (Real.exp (-2 * π)) ^ n) : ℝ) : ℂ) :=
    (e.summable_iff.mpr ((summable_multiMu ![(1 / 2 : ℂ), 1 / 2] UpperHalfPlane.I).mul_right
      (UpperHalfPlane.I.jacobiOddTheta (1 / 2)))).congr (fun n ↦ congrFun hsimp n)
  rw [congrArg tsum hsimp, ← Complex.reCLM_apply, Complex.reCLM.map_tsum hs']
  simp only [Complex.reCLM_apply, Complex.mul_re, Complex.I_re, Complex.I_im, zero_mul,
    Complex.ofReal_re, Complex.ofReal_im, one_mul, sub_zero, tsum_zero]

/-- Witness evaluation for Erratum 1: at $N = 1$, $u = (1/2, 1/2)$, $\alpha = 1$, $\tau = i$,
the literal Definition 2 expression multiplied by $\vartheta(1/2; i)$ has strictly positive real
part. -/
theorem multiGenMuLiteral_half_half_I_mul_theta_re_pos :
    0 < (multiGenMuLiteral ![(1 / 2 : ℂ), 1 / 2] 1 UpperHalfPlane.I *
      UpperHalfPlane.I.jacobiOddTheta (1 / 2)).re := by
  set q₀ : ℝ := Real.exp (-2 * π)
  have hq0 : 0 < q₀ := Real.exp_pos _
  have hq1 : q₀ < 1 / 400 := exp_neg_two_pi_lt
  have hq_lt1 : q₀ < 1 := by linarith
  have hqC : ‖(q₀ : ℂ)‖ < 1 := by
    simpa [Complex.norm_real, Real.norm_of_nonneg hq0.le] using hq_lt1
  have hθ : UpperHalfPlane.I.jacobiOddTheta (1 / 2) ≠ 0 :=
    mt (UpperHalfPlane.jacobiOddTheta_eq_zero_iff _ _).mp (half_notMem_lattice UpperHalfPlane.I)
  set w : ℂ := cexp (π * I * (1 / 2 : ℂ) + I)
  have hw_eq : w = -(Real.sin 1 : ℂ) + I * (Real.cos 1 : ℂ) := by
    have hpi : cexp (π * I * (1 / 2 : ℂ)) = I := by
      rw [show π * I * (1 / 2 : ℂ) = (π / 2 : ℝ) * I by push_cast; ring, Complex.exp_mul_I]
      simp [Complex.cos_pi_div_two, Complex.sin_pi_div_two]
    have h1 : cexp (((1 : ℝ) : ℂ) * I) = (Real.cos 1 : ℂ) + (Real.sin 1 : ℂ) * I := by
      rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    rw [show w = cexp (π * I * (1 / 2 : ℂ)) * cexp (((1 : ℝ) : ℂ) * I) by
      simp [w, Complex.exp_add], hpi, h1]
    ring_nf; rw [Complex.I_sq]; ring
  have hnorm_w : ‖w‖ = 1 := by
    rw [show w = cexp (((π / 2 + 1 : ℝ) : ℂ) * I) by
      simp [w]; congr 1; ring, Complex.norm_exp_ofReal_mul_I]
  let T : ℤ → ℂ := fun n ↦
    I * (TauCeti.qPochhammerInf (w * (q₀ : ℂ) ^ n) (q₀ : ℂ) /
      TauCeti.qPochhammerInf (-((q₀ : ℂ) ^ n)) (q₀ : ℂ)) *
      (q₀ : ℂ) ^ (n * (n + 1) / 2)
  have hden_ge : ∀ c : ℝ, 0 ≤ c →
      1 + c ≤ ‖TauCeti.qPochhammerInf (-(c : ℂ)) (q₀ : ℂ)‖ := fun c hc ↦ by
    have hreal : TauCeti.qPochhammerInf (-(c : ℂ)) (q₀ : ℂ) =
        ((TauCeti.qPochhammerInf (-c) q₀ : ℝ) : ℂ) := by
      rw [← Complex.ofReal_neg, qPochhammerInf_ofReal_eq (-c)
        (by rw [abs_of_pos hq0]; exact hq_lt1)]
    have hge := one_add_le_qPochhammerInf_neg hc hq0.le hq_lt1
    rw [hreal, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    exact hge
  have hexp_q : Real.exp (q₀ / (1 - q₀)) ≤ 1 + 1 / 199 := by
    have hqdiv : q₀ / (1 - q₀) ≤ 1 / 399 := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
    have h1 : Real.exp (q₀ / (1 - q₀)) ≤ Real.exp (1 / 399) := Real.exp_le_exp.mpr hqdiv
    have h3 : Real.exp (1 / 399 : ℝ) ≤ 1 + 1 / 199 := by
      have hb := Real.exp_bound (x := (1 / 399 : ℝ)) (n := 2) (by norm_num) (by norm_num)
      rw [Finset.sum_range_succ, Finset.sum_range_one] at hb
      norm_num at hb
      linarith [(abs_le.mp hb).2]
    linarith
  have hP_diff : ∀ a : ℂ, ‖a‖ ≤ 1 →
      ‖(∏' m : ℕ, (1 - (q₀ : ℂ) ^ (m + 1) * a)) - 1‖ ≤ 1 / 199 := fun a ha ↦ by
    have h := TauCeti.norm_tprod_one_sub_pow_mul_sub_one_le hqC a
    rw [Complex.norm_real, Real.norm_of_nonneg hq0.le] at h
    have hle : q₀ * ‖a‖ / (1 - q₀) ≤ q₀ / (1 - q₀) :=
      div_le_div_of_nonneg_right (mul_le_of_le_one_right hq0.le ha) (by linarith)
    linarith [h, Real.exp_le_exp.mpr hle, hexp_q]
  have hT_pos_norm : ∀ k : ℕ, 1 ≤ k → ‖T k‖ ≤ 2 * q₀ ^ k := fun k hk ↦ by
    have hnum : ‖TauCeti.qPochhammerInf (w * (q₀ : ℂ) ^ k) (q₀ : ℂ)‖ ≤ 2 := by
      have hb := TauCeti.norm_qPochhammerInf_le hqC (w * (q₀ : ℂ) ^ k)
      rw [Complex.norm_real, Real.norm_of_nonneg hq0.le, norm_mul, hnorm_w, one_mul, norm_pow,
        Complex.norm_real, Real.norm_of_nonneg hq0.le] at hb
      have hqk : q₀ ^ k ≤ q₀ := by
        simpa using pow_le_pow_of_le_one hq0.le hq_lt1.le hk
      have h1 : ‖(1 : ℂ) - w * (q₀ : ℂ) ^ k‖ ≤ 1 + q₀ := by
        refine (norm_sub_le _ _).trans ?_
        rw [norm_one, norm_mul, hnorm_w, one_mul, norm_pow, Complex.norm_real,
          Real.norm_of_nonneg hq0.le]; linarith
      have h2 : Real.exp (q₀ * q₀ ^ k / (1 - q₀)) ≤ 1 + 1 / 199 := by
        have : q₀ * q₀ ^ k / (1 - q₀) ≤ q₀ / (1 - q₀) :=
          div_le_div_of_nonneg_right (mul_le_of_le_one_right hq0.le (by linarith)) (by linarith)
        exact (Real.exp_le_exp.mpr this).trans hexp_q
      have h3 : (1 + q₀) * (1 + 1 / 199 : ℝ) ≤ 2 := by nlinarith
      exact hb.trans ((mul_le_mul h1 h2 (Real.exp_nonneg _) (by positivity)).trans h3)
    have hden : 1 ≤ ‖TauCeti.qPochhammerInf (-((q₀ : ℂ) ^ k)) (q₀ : ℂ)‖ := by
      have := hden_ge (q₀ ^ k) (pow_nonneg hq0.le k)
      push_cast at this; linarith [pow_nonneg hq0.le k]
    have htri : (k : ℤ) * ((k : ℤ) + 1) / 2 = ((k * (k + 1) / 2 : ℕ) : ℤ) := by
      exact_mod_cast rfl
    simp only [T, zpow_natCast, norm_mul, norm_I, one_mul, norm_div, htri, norm_pow,
      Complex.norm_real, Real.norm_of_nonneg hq0.le]
    have hqpow : q₀ ^ (k * (k + 1) / 2) ≤ q₀ ^ k :=
      pow_le_pow_of_le_one hq0.le hq_lt1.le (nat_tri_ge k)
    have hdiv : ‖TauCeti.qPochhammerInf (w * (q₀ : ℂ) ^ k) (q₀ : ℂ)‖ /
        ‖TauCeti.qPochhammerInf (-((q₀ : ℂ) ^ k)) (q₀ : ℂ)‖ ≤ 2 := by
      rw [div_le_iff₀ (by linarith)]; linarith
    exact mul_le_mul hdiv hqpow (pow_nonneg hq0.le _) (by norm_num)
  have hT0_norm : ‖T 0‖ ≤ 2 := by
    have hnum : ‖TauCeti.qPochhammerInf w (q₀ : ℂ)‖ ≤ 4 := by
      have hb := TauCeti.norm_qPochhammerInf_le hqC w
      rw [Complex.norm_real, Real.norm_of_nonneg hq0.le, hnorm_w, mul_one] at hb
      have h1 : ‖(1 : ℂ) - w‖ ≤ 2 := by
        refine (norm_sub_le _ _).trans ?_; rw [norm_one, hnorm_w]; norm_num
      exact hb.trans ((mul_le_mul h1 hexp_q (Real.exp_nonneg _) (by norm_num)).trans
        (by norm_num))
    have hden : 2 ≤ ‖TauCeti.qPochhammerInf (-1 : ℂ) (q₀ : ℂ)‖ := by
      have := hden_ge 1 zero_le_one
      norm_num at this; exact this
    simp only [T, zpow_zero, mul_one, norm_mul, norm_I, one_mul, norm_div]
    rw [show (0 : ℤ) * (0 + 1) / 2 = 0 by norm_num, zpow_zero, norm_one, mul_one]
    rw [div_le_iff₀ (by linarith)]; linarith
  have hT_neg_norm : ∀ k : ℕ, ‖T (-((k : ℤ) + 1))‖ ≤ 2 * q₀ ^ k := fun k ↦ by
    set m : ℕ := k + 1
    have hqpow : (q₀ : ℂ) ^ (-((k : ℤ) + 1)) = ((q₀ : ℂ) ^ m)⁻¹ := by
      rw [show -((k : ℤ) + 1) = -(m : ℤ) by push_cast [m]; ring, zpow_neg, zpow_natCast]
    have hqm0 : (q₀ : ℂ) ^ m ≠ 0 := pow_ne_zero m (Complex.ofReal_ne_zero.mpr hq0.ne')
    have hnum := TauCeti.qPochhammerInf_eq_qPochhammer_mul hqC (w * ((q₀ : ℂ) ^ m)⁻¹) m
    have hden := TauCeti.qPochhammerInf_eq_qPochhammer_mul hqC (-((q₀ : ℂ) ^ m)⁻¹) m
    rw [show w * ((q₀ : ℂ) ^ m)⁻¹ * (q₀ : ℂ) ^ m = w by field_simp [hqm0]] at hnum
    rw [show -((q₀ : ℂ) ^ m)⁻¹ * (q₀ : ℂ) ^ m = -1 by field_simp [hqm0]] at hden
    have hratio : ‖TauCeti.qPochhammer (w * ((q₀ : ℂ) ^ m)⁻¹) (q₀ : ℂ) m /
        TauCeti.qPochhammer (-((q₀ : ℂ) ^ m)⁻¹) (q₀ : ℂ) m‖ ≤ 1 := by
      rw [TauCeti.qPochhammer_def, TauCeti.qPochhammer_def, ← Finset.prod_div_distrib, norm_prod]
      refine Finset.prod_le_one₀ (fun _ _ ↦ norm_nonneg _) fun r hr ↦ ?_
      have hrm : r < m := Finset.mem_range.mp hr
      have hfac : ((q₀ : ℂ) ^ m)⁻¹ * (q₀ : ℂ) ^ r = ((q₀ : ℂ) ^ (m - r))⁻¹ := by
        rw [show (q₀ : ℂ) ^ m = (q₀ : ℂ) ^ (m - r) * (q₀ : ℂ) ^ r by
          rw [← pow_add, Nat.sub_add_cancel hrm.le], mul_inv, mul_assoc,
          inv_mul_cancel₀ (pow_ne_zero r (Complex.ofReal_ne_zero.mpr hq0.ne')), mul_one]
      have hqr0 : (q₀ : ℂ) ^ (m - r) ≠ 0 := pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hq0.ne')
      rw [mul_assoc w, hfac, neg_mul, hfac, sub_neg_eq_add]
      have hclr : (1 - w * ((q₀ : ℂ) ^ (m - r))⁻¹) / (1 + ((q₀ : ℂ) ^ (m - r))⁻¹) =
          ((q₀ : ℂ) ^ (m - r) - w) / ((q₀ : ℂ) ^ (m - r) + 1) := by
        field_simp [hqr0]
      rw [hclr, norm_div, show (q₀ : ℂ) ^ (m - r) + 1 = ((q₀ ^ (m - r) + 1 : ℝ) : ℂ) by
          push_cast; rfl,
        Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      rw [div_le_one (by positivity)]
      refine (norm_sub_le _ _).trans ?_
      rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg hq0.le, hnorm_w]
    have hTeq : T (-((k : ℤ) + 1)) =
        (TauCeti.qPochhammer (w * ((q₀ : ℂ) ^ m)⁻¹) (q₀ : ℂ) m /
          TauCeti.qPochhammer (-((q₀ : ℂ) ^ m)⁻¹) (q₀ : ℂ) m) *
          T 0 * (q₀ : ℂ) ^ (k * (k + 1) / 2) := by
      simp only [T, hqpow, hnum, hden, int_neg_succ_tri, zpow_natCast, zpow_zero, mul_one,
        show (0 : ℤ) * (0 + 1) / 2 = 0 by norm_num]
      ring
    rw [hTeq, norm_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hq0.le]
    have hqle : q₀ ^ (k * (k + 1) / 2) ≤ q₀ ^ k :=
      pow_le_pow_of_le_one hq0.le hq_lt1.le (nat_tri_ge k)
    have h1 : ‖TauCeti.qPochhammer (w * ((q₀ : ℂ) ^ m)⁻¹) (q₀ : ℂ) m /
        TauCeti.qPochhammer (-((q₀ : ℂ) ^ m)⁻¹) (q₀ : ℂ) m‖ * ‖T 0‖ ≤ 2 := by
      nlinarith [norm_nonneg (T 0)]
    exact mul_le_mul h1 hqle (pow_nonneg hq0.le _) (by norm_num)
  have hT_sum_pos : Summable fun k : ℕ ↦ T (k : ℤ) := by
    refine Summable.of_norm_bounded_eventually_nat
      (f := fun k : ℕ ↦ T (k : ℤ)) (g := fun k : ℕ ↦ 2 * q₀ ^ k)
      ((summable_geometric_of_lt_one hq0.le hq_lt1).mul_left 2) ?_
    refine Filter.eventually_atTop.mpr ⟨1, fun k hk ↦ ?_⟩
    exact hT_pos_norm k hk
  have hT_sum_neg : Summable fun k : ℕ ↦ T (-((k : ℤ) + 1)) :=
    Summable.of_norm_bounded ((summable_geometric_of_lt_one hq0.le hq_lt1).mul_left 2) hT_neg_norm
  have hT_sum : Summable T := Summable.of_nat_of_neg_add_one hT_sum_pos hT_sum_neg
  have hrew : multiGenMuLiteral ![(1 / 2 : ℂ), 1 / 2] 1 UpperHalfPlane.I *
      UpperHalfPlane.I.jacobiOddTheta (1 / 2) = ∑' n : ℤ, T n := by
    rw [multiGenMuLiteral_def, sub_self, mul_zero, zero_mul, Complex.exp_zero, one_mul,
      ← tsum_mul_right]
    let e : ℤ ≃ (Fin 1 → ℤ) := (Equiv.funUnique (Fin 1) ℤ).symm
    rw [← e.tsum_eq]
    refine tsum_congr fun n ↦ ?_
    simp only [e, T, intSum_def, Fin.sum_univ_one, Fin.prod_univ_one, Equiv.funUnique_symm_apply,
      Matrix.cons_val_zero, Fin.succ_zero_eq_one, Matrix.cons_val_one, one_mul,
      UpperHalfPlane.coe_I]
    change (TauCeti.qPochhammerInf (w * qParam UpperHalfPlane.I ^ n) (qParam UpperHalfPlane.I) /
          (cexp (-π * I * (1 / 2 : ℂ)) *
            TauCeti.qPochhammerInf (xCoord (1 / 2 : ℂ) * qParam UpperHalfPlane.I ^ n)
              (qParam UpperHalfPlane.I))) *
        ((-1 : ℂ) ^ n * cexp (-2 * π * I * (n : ℂ) * (1 / 2 : ℂ)) *
          qParam UpperHalfPlane.I ^ (n * (n + 1) / 2) / UpperHalfPlane.I.jacobiOddTheta (1 / 2)) *
        UpperHalfPlane.I.jacobiOddTheta (1 / 2) = _
    have h1 : cexp (-π * I * (1 / 2 : ℂ)) = -I := by
      rw [show -π * I * (1 / 2 : ℂ) = (-(π / 2) : ℝ) * I by push_cast; ring, Complex.exp_mul_I]
      simp [Complex.cos_pi_div_two, Complex.sin_pi_div_two]
    have h2 : xCoord (1 / 2 : ℂ) = -1 := by
      rw [xCoord_def, show 2 * π * I * (1 / 2 : ℂ) = π * I by ring, Complex.exp_pi_mul_I]
    have h3 : (-1 : ℂ) ^ n * cexp (-2 * π * I * (n : ℂ) * (1 / 2 : ℂ)) = 1 := by
      rw [show -2 * π * I * (n : ℂ) * (1 / 2 : ℂ) = (n : ℂ) * (-(π * I)) by ring,
        Complex.exp_int_mul, Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one,
        ← mul_zpow]; norm_num
    rw [h1, h2, qParam_I_eq, neg_one_mul]
    have hdiv : ∀ a b : ℂ, a * (b / UpperHalfPlane.I.jacobiOddTheta (1 / 2)) *
        UpperHalfPlane.I.jacobiOddTheta (1 / 2) = a * b := fun a b ↦ by field_simp [hθ]
    rw [hdiv, h3, one_mul, div_mul_eq_div_div, div_neg, Complex.div_I]
    ring
  rw [hrew, tsum_int_split hT_sum, hT_sum_pos.tsum_eq_zero_add, hT_sum_neg.tsum_eq_zero_add]
  set Pw : ℂ := ∏' m : ℕ, (1 - (q₀ : ℂ) ^ (m + 1) * w)
  set Pm : ℂ := ∏' m : ℕ, (1 - (q₀ : ℂ) ^ (m + 1) * (-1 : ℂ))
  have hPw : ‖Pw - 1‖ ≤ 1 / 199 := hP_diff w (by rw [hnorm_w])
  have hPm : ‖Pm - 1‖ ≤ 1 / 199 := hP_diff (-1) (by simp)
  have hPm_norm : 1 / 2 ≤ ‖Pm‖ := by
    have := norm_sub_norm_le (1 : ℂ) Pm
    rw [norm_one, norm_sub_rev] at this; linarith
  have hPm0 : Pm ≠ 0 := by intro h; rw [h, norm_zero] at hPm_norm; linarith
  have hT0_eq : T 0 = (I * (1 - w) / 2) * (Pw / Pm) := by
    simp only [T, zpow_zero, mul_one, show (0 : ℤ) * (0 + 1) / 2 = 0 by norm_num,
      TauCeti.qPochhammerInf_def]
    have h2 : (1 - (-1 : ℂ)) = 2 := by norm_num
    change I * (((1 - w) * Pw) / ((1 - (-1 : ℂ)) * Pm)) = _
    rw [h2]; ring
  have hTm1_eq : T (-1) = ((q₀ - w) / (q₀ + 1)) * T 0 := by
    have hqC0 : (q₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq0.ne'
    have h1 := TauCeti.qPochhammerInf_eq_mul_shift hqC (w * (q₀ : ℂ)⁻¹)
    have h2 := TauCeti.qPochhammerInf_eq_mul_shift hqC (-(q₀ : ℂ)⁻¹)
    rw [show w * (q₀ : ℂ)⁻¹ * (q₀ : ℂ) = w by field_simp [hqC0]] at h1
    rw [show -(q₀ : ℂ)⁻¹ * (q₀ : ℂ) = -1 by field_simp [hqC0]] at h2
    simp only [T, zpow_neg_one, zpow_zero, mul_one, show (-1 : ℤ) * (-1 + 1) / 2 = 0 by norm_num,
      show (0 : ℤ) * (0 + 1) / 2 = 0 by norm_num, h1, h2]
    have hclr : (1 - w * (q₀ : ℂ)⁻¹) / (1 - -(q₀ : ℂ)⁻¹) = ((q₀ : ℂ) - w) / ((q₀ : ℂ) + 1) := by
      field_simp [hqC0]; ring
    rw [mul_div_mul_comm, hclr]; ring
  set A : ℂ := I * (1 - w) ^ 2 / 2
  have hA_re : 1 / 2 < A.re := by
    have hA_eq : A.re = Real.cos 1 * (1 + Real.sin 1) := by
      dsimp only [A]; rw [hw_eq]
      simp only [sq, Complex.div_ofNat_re, Complex.mul_re, Complex.mul_im, Complex.I_re,
        Complex.I_im, Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im,
        Complex.neg_re, Complex.neg_im, Complex.add_re, Complex.add_im, Complex.ofReal_re,
        Complex.ofReal_im]
      ring
    have hcos : 1 / 2 < Real.cos 1 := by
      rw [← Real.cos_pi_div_three]
      exact Real.strictAntiOn_cos (by constructor <;> linarith [Real.pi_pos, Real.pi_gt_three])
        (by constructor <;> linarith [Real.pi_pos, Real.pi_gt_three])
        (by linarith [Real.pi_gt_three])
    have hsin : 0 < Real.sin 1 := Real.sin_pos_of_pos_of_lt_pi zero_lt_one
      (by linarith [Real.pi_gt_three])
    nlinarith
  have hmain_diff : ‖(T 0 + T (-1)) - A‖ ≤ 1 / 10 := by
    have h1w : ‖1 - w‖ ≤ 2 := by
      refine (norm_sub_le _ _).trans ?_; rw [norm_one, hnorm_w]; norm_num
    have hR1 : ‖Pw / Pm - 1‖ ≤ 1 / 40 := by
      rw [div_sub_one hPm0, norm_div]
      have htop : ‖Pw - Pm‖ ≤ 2 / 199 := by
        calc ‖Pw - Pm‖ = ‖(Pw - 1) - (Pm - 1)‖ := by ring_nf
          _ ≤ ‖Pw - 1‖ + ‖Pm - 1‖ := norm_sub_le _ _
          _ ≤ 2 / 199 := by linarith
      rw [div_le_iff₀ (by linarith)]; linarith
    have hR2 : ‖((q₀ : ℂ) - w) / ((q₀ : ℂ) + 1) - (-w)‖ ≤ 1 / 200 := by
      have hqp : (q₀ : ℂ) + 1 ≠ 0 := by
        rw [show (q₀ : ℂ) + 1 = ((q₀ + 1 : ℝ) : ℂ) by push_cast; rfl]
        exact Complex.ofReal_ne_zero.mpr (by linarith)
      rw [show ((q₀ : ℂ) - w) / ((q₀ : ℂ) + 1) - (-w) = (q₀ : ℂ) * (1 + w) / ((q₀ : ℂ) + 1) by
        field_simp [hqp]; ring, norm_div, norm_mul,
        show (q₀ : ℂ) + 1 = ((q₀ + 1 : ℝ) : ℂ) by push_cast; rfl,
        Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hq0.le,
        Real.norm_of_nonneg (by linarith)]
      have h1pw : ‖1 + w‖ ≤ 2 := (norm_add_le _ _).trans (by rw [norm_one, hnorm_w]; norm_num)
      rw [div_le_iff₀ (by linarith)]; nlinarith
    have hPwPm : ‖Pw / Pm‖ ≤ 2 := by
      have := norm_sub_norm_le (Pw / Pm) 1; rw [norm_one] at this; linarith
    have hid : (T 0 + T (-1)) - A =
        (I * (1 - w) / 2) * (1 - w) * (Pw / Pm - 1) +
        (I * (1 - w) / 2) * (Pw / Pm) * (((q₀ : ℂ) - w) / ((q₀ : ℂ) + 1) - (-w)) := by
      rw [hTm1_eq, hT0_eq]; dsimp only [A]; ring
    rw [hid]
    have h1 : ‖I * (1 - w) / 2‖ ≤ 1 := by
      rw [norm_div, norm_mul, norm_I, one_mul, norm_ofNat]; linarith
    calc ‖(I * (1 - w) / 2) * (1 - w) * (Pw / Pm - 1) +
            (I * (1 - w) / 2) * (Pw / Pm) * (((q₀ : ℂ) - w) / ((q₀ : ℂ) + 1) - (-w))‖
        ≤ ‖I * (1 - w) / 2‖ * ‖1 - w‖ * ‖Pw / Pm - 1‖ +
            ‖I * (1 - w) / 2‖ * ‖Pw / Pm‖ * ‖((q₀ : ℂ) - w) / ((q₀ : ℂ) + 1) - (-w)‖ := by
          refine (norm_add_le _ _).trans (add_le_add ?_ ?_) <;> simp only [norm_mul, le_rfl]
      _ ≤ 1 * 2 * (1 / 40) + 1 * 2 * (1 / 200) := by gcongr
      _ ≤ 1 / 10 := by norm_num
  have htail_pos : ‖∑' k : ℕ, T ((k + 1 : ℕ) : ℤ)‖ ≤ 2 * (q₀ / (1 - q₀)) := by
    have hgeom : Summable fun k : ℕ ↦ 2 * (q₀ * q₀ ^ k) :=
      ((summable_geometric_of_lt_one hq0.le hq_lt1).mul_left q₀).mul_left 2
    refine (norm_tsum_le_tsum_norm (hT_sum_pos.comp_injective Nat.succ_injective).norm).trans ?_
    refine (Summable.tsum_le_tsum (fun k ↦ ?_) (hT_sum_pos.comp_injective Nat.succ_injective).norm
      hgeom).trans_eq ?_
    · simpa [pow_succ'] using hT_pos_norm (k + 1) (Nat.succ_pos k)
    · rw [tsum_mul_left, tsum_mul_left, tsum_geometric_of_lt_one hq0.le hq_lt1, div_eq_mul_inv]
  have htail_neg : ‖∑' k : ℕ, T (-(((k + 1 : ℕ) : ℤ) + 1))‖ ≤ 2 * (q₀ / (1 - q₀)) := by
    have hgeom : Summable fun k : ℕ ↦ 2 * (q₀ * q₀ ^ k) :=
      ((summable_geometric_of_lt_one hq0.le hq_lt1).mul_left q₀).mul_left 2
    refine (norm_tsum_le_tsum_norm (hT_sum_neg.comp_injective Nat.succ_injective).norm).trans ?_
    refine (Summable.tsum_le_tsum (fun k ↦ ?_) (hT_sum_neg.comp_injective Nat.succ_injective).norm
      hgeom).trans_eq ?_
    · simpa [pow_succ'] using hT_neg_norm (k + 1)
    · rw [tsum_mul_left, tsum_mul_left, tsum_geometric_of_lt_one hq0.le hq_lt1, div_eq_mul_inv]
  have hqdiv : q₀ / (1 - q₀) ≤ 1 / 399 := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
  have hre_main : 2 / 5 < (T 0 + T (-1)).re := by
    have hre_le := Complex.abs_re_le_norm ((T 0 + T (-1)) - A)
    rw [Complex.sub_re] at hre_le
    linarith [(abs_le.mp hre_le).1]
  have hre_p : -(1 / 100 : ℝ) ≤ (∑' k : ℕ, T ((k + 1 : ℕ) : ℤ)).re := by
    have := (abs_le.mp (Complex.abs_re_le_norm (∑' k : ℕ, T ((k + 1 : ℕ) : ℤ)))).1; linarith
  have hre_n : -(1 / 100 : ℝ) ≤ (∑' k : ℕ, T (-(((k + 1 : ℕ) : ℤ) + 1))).re := by
    have := (abs_le.mp (Complex.abs_re_le_norm (∑' k : ℕ, T (-(((k + 1 : ℕ) : ℤ) + 1))))).1
    linarith
  have hgoal_eq : ((T ((0 : ℕ) : ℤ) + ∑' k : ℕ, T (((k + 1 : ℕ) : ℤ))) +
      (T (-(((0 : ℕ) : ℤ) + 1)) + ∑' k : ℕ, T (-(((k + 1 : ℕ) : ℤ) + 1)))).re =
      (T 0 + T (-1)).re + (∑' k : ℕ, T ((k + 1 : ℕ) : ℤ)).re +
        (∑' k : ℕ, T (-(((k + 1 : ℕ) : ℤ) + 1))).re := by
    simp only [Complex.add_re]
    rw [show ((0 : ℕ) : ℤ) = 0 from rfl, show (-((0 : ℤ) + 1)) = -1 by norm_num]
    ring
  rw [hgoal_eq]
  linarith [hre_main, hre_p, hre_n]

/-- Disproof of Erratum 1: literal Definition 2 (`main.tex:403`) violates eq. (1.17)
$\hat{\mu}_N(u; 1; \tau) = \mu_N(u; \tau)$ (`main.tex:419`) on the paper's domain. -/
theorem erratum_def2_literal_eq_1_17_false :
    ¬ (∀ (N : ℕ) (u : Fin (N + 1) → ℂ) (τ : ℍ),
      (∀ j : Fin (N + 1), u j ∉ τ.periodPair.lattice) →
      multiGenMuLiteral u 1 τ = multiMu u τ) := by
  intro h
  have hu : ∀ j : Fin 2, ![(1 / 2 : ℂ), 1 / 2] j ∉ UpperHalfPlane.I.periodPair.lattice := by
    intro j; fin_cases j <;> exact half_notMem_lattice UpperHalfPlane.I
  have heq := congrArg (fun z ↦ (z * UpperHalfPlane.I.jacobiOddTheta (1 / 2)).re)
    (h 1 ![(1 / 2 : ℂ), 1 / 2] UpperHalfPlane.I hu)
  rw [multiMu_half_half_I_mul_theta_re] at heq
  linarith [multiGenMuLiteral_half_half_I_mul_theta_re_pos]

/-! ### Erratum 2: Equation `(1.16)` (`main.tex:412`) -/

private lemma norm_jacobiOddTheta_I_neg_quarter_le :
    ‖UpperHalfPlane.I.jacobiOddTheta (-(1 / 4 : ℂ))‖ ≤ 101 / 100 := by
  set q₀ : ℝ := Real.exp (-2 * π)
  have hq0 : 0 < q₀ := Real.exp_pos _
  have hq1 : q₀ < 1 / 400 := exp_neg_two_pi_lt
  have hq_lt1 : q₀ < 1 := by linarith
  have hsum := UpperHalfPlane.hasSum_jacobiOddTheta UpperHalfPlane.I (-(1 / 4 : ℂ))
  let g : ℤ → ℂ := fun n ↦
    cexp (π * I * ((n : ℂ) + 1 / 2) ^ 2 * (UpperHalfPlane.I : ℂ) +
      2 * π * I * ((n : ℂ) + 1 / 2) * (-(1 / 4 : ℂ) + 1 / 2))
  have hnorm_g : ∀ n : ℤ, ‖g n‖ = Real.exp (-π * ((n : ℝ) + 1 / 2) ^ 2) := fun n ↦ by
    dsimp only [g]
    rw [UpperHalfPlane.coe_I, Complex.norm_exp]
    congr 1
    simp [sq, Complex.add_re, Complex.mul_re, Complex.mul_im]
  have hbound_nat : ∀ k : ℕ, Real.exp (-π * ((k : ℝ) + 1 / 2) ^ 2) ≤
      Real.exp (-π / 4) * q₀ ^ k := fun k ↦ by
    rw [show q₀ ^ k = Real.exp (-2 * π * (k : ℝ)) by
      dsimp only [q₀]; rw [← Real.exp_nat_mul]; ring_nf, ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have hk : (k : ℝ) ≤ (k : ℝ) ^ 2 := by
      rcases k with _ | k
      · simp
      · have : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
        nlinarith
    nlinarith [Real.pi_pos]
  have hg_pos : Summable fun k : ℕ ↦ ‖g (k : ℤ)‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      (fun k ↦ by simpa [hnorm_g] using hbound_nat k)
      ((summable_geometric_of_lt_one hq0.le hq_lt1).mul_left (Real.exp (-π / 4)))
  have hg_neg : Summable fun k : ℕ ↦ ‖g (-((k : ℤ) + 1))‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ by
      rw [hnorm_g]; push_cast
      rw [show (-((k : ℝ) + 1) + 1 / 2) ^ 2 = ((k : ℝ) + 1 / 2) ^ 2 by ring]
      exact hbound_nat k)
      ((summable_geometric_of_lt_one hq0.le hq_lt1).mul_left (Real.exp (-π / 4)))
  have hg_norm : Summable fun n : ℤ ↦ ‖g n‖ :=
    Summable.of_nat_of_neg_add_one hg_pos hg_neg
  rw [← hsum.tsum_eq]
  have h1 : ‖∑' n : ℤ, g n‖ ≤ ∑' n : ℤ, ‖g n‖ := norm_tsum_le_tsum_norm hg_norm
  rw [tsum_int_split hg_norm] at h1
  have hsum_ge := (summable_geometric_of_lt_one hq0.le hq_lt1).mul_left (Real.exp (-π / 4))
  have hp : ∑' k : ℕ, ‖g (k : ℤ)‖ ≤ Real.exp (-π / 4) / (1 - q₀) := by
    calc ∑' k : ℕ, ‖g (k : ℤ)‖
        ≤ ∑' k : ℕ, Real.exp (-π / 4) * q₀ ^ k :=
          hg_pos.tsum_le_tsum (fun k ↦ by simpa [hnorm_g] using hbound_nat k) hsum_ge
      _ = Real.exp (-π / 4) / (1 - q₀) := by
          rw [tsum_mul_left, tsum_geometric_of_lt_one hq0.le hq_lt1, div_eq_mul_inv]
          ring
  have hn : ∑' k : ℕ, ‖g (-((k : ℤ) + 1))‖ ≤ Real.exp (-π / 4) / (1 - q₀) := by
    calc ∑' k : ℕ, ‖g (-((k : ℤ) + 1))‖
        ≤ ∑' k : ℕ, Real.exp (-π / 4) * q₀ ^ k :=
          hg_neg.tsum_le_tsum (fun k ↦ by
            rw [hnorm_g]; push_cast
            rw [show (-((k : ℝ) + 1) + 1 / 2) ^ 2 = ((k : ℝ) + 1 / 2) ^ 2 by ring]
            exact hbound_nat k) hsum_ge
      _ = Real.exp (-π / 4) / (1 - q₀) := by
          rw [tsum_mul_left, tsum_geometric_of_lt_one hq0.le hq_lt1, div_eq_mul_inv]
          ring
  have h2 : 2 * (Real.exp (-π / 4) / (1 - q₀)) ≤ 101 / 100 := by
    have hhalf := exp_neg_pi_div_four_lt_half
    have hdiv : Real.exp (-π / 4) / (1 - q₀) ≤ (1 / 2) / (399 / 400) :=
      div_le_div₀ (by norm_num) hhalf.le (by norm_num) (by linarith)
    linarith
  have hgoal : ‖∑' n : ℤ, g n‖ ≤ 101 / 100 := by linarith
  simpa [g] using hgoal

private lemma multiMu_half_quarter_mul_theta_eq (ε : ℂ) (hε : ε = 1 ∨ ε = -1) :
    multiMu ![(1 / 2 : ℂ), ε / 4] UpperHalfPlane.I *
        UpperHalfPlane.I.jacobiOddTheta (ε / 4) =
      ∑' n : ℤ, (I / (1 + (Real.exp (-2 * π) : ℂ) ^ n)) *
        (ε * I) ^ n * (Real.exp (-2 * π) : ℂ) ^ (n * (n + 1) / 2) := by
  have hθ : UpperHalfPlane.I.jacobiOddTheta (ε / 4) ≠ 0 := by
    refine mt (UpperHalfPlane.jacobiOddTheta_eq_zero_iff _ _).mp ?_
    rcases hε with rfl | rfl
    · simpa using quarter_notMem_lattice UpperHalfPlane.I
    · rw [show (-1 : ℂ) / 4 = -(1 / 4 : ℂ) by ring]
      exact neg_quarter_notMem_lattice UpperHalfPlane.I
  rw [multiMu_def, ← tsum_mul_right]
  let e : ℤ ≃ (Fin 1 → ℤ) := (Equiv.funUnique (Fin 1) ℤ).symm
  rw [← e.tsum_eq]
  refine tsum_congr fun n ↦ ?_
  simp only [e, intSum_def, Fin.sum_univ_one, Fin.prod_univ_one, Equiv.funUnique_symm_apply,
    Matrix.cons_val_zero, Fin.succ_zero_eq_one, Matrix.cons_val_one]
  change (cexp (π * I * (1 / 2 : ℂ)) / (1 - xCoord (1 / 2 : ℂ) * qParam UpperHalfPlane.I ^ n)) *
      ((-1 : ℂ) ^ n * cexp (-2 * π * I * (n : ℂ) * (ε / 4)) *
        qParam UpperHalfPlane.I ^ (n * (n + 1) / 2) / UpperHalfPlane.I.jacobiOddTheta (ε / 4)) *
      UpperHalfPlane.I.jacobiOddTheta (ε / 4) = _
  have h1 : cexp (π * I * (1 / 2 : ℂ)) = I := by
    rw [show π * I * (1 / 2 : ℂ) = (π / 2 : ℝ) * I by push_cast; ring, Complex.exp_mul_I]
    simp [Complex.cos_pi_div_two, Complex.sin_pi_div_two]
  have h2 : xCoord (1 / 2 : ℂ) = -1 := by
    rw [xCoord_def, show 2 * π * I * (1 / 2 : ℂ) = π * I by ring, Complex.exp_pi_mul_I]
  have h3 : (-1 : ℂ) ^ n * cexp (-2 * π * I * (n : ℂ) * (ε / 4)) = (ε * I) ^ n := by
    have hstep : cexp (-2 * π * I * (n : ℂ) * (ε / 4)) = (-(ε * I)) ^ n := by
      rcases hε with rfl | rfl
      · rw [show -2 * π * I * (n : ℂ) * (1 / 4 : ℂ) = (n : ℂ) * ((-(π / 2) : ℝ) * I) by
            push_cast; ring, Complex.exp_int_mul, Complex.exp_mul_I]
        simp [Complex.cos_pi_div_two, Complex.sin_pi_div_two]
      · rw [show -2 * π * I * (n : ℂ) * (-1 / 4 : ℂ) = (n : ℂ) * ((π / 2 : ℝ) * I) by
            push_cast; ring, Complex.exp_int_mul, Complex.exp_mul_I]
        simp [Complex.cos_pi_div_two, Complex.sin_pi_div_two]
    rw [hstep, ← mul_zpow]; ring_nf
  rw [h1, h2, qParam_I_eq, neg_one_mul, sub_neg_eq_add]
  have hdiv : ∀ a b : ℂ, a * (b / UpperHalfPlane.I.jacobiOddTheta (ε / 4)) *
      UpperHalfPlane.I.jacobiOddTheta (ε / 4) = a * b := fun a b ↦ by
    field_simp [hθ]
  rw [hdiv, h3]; ring

/-- Explicit counterexample witness for Erratum 2 (eq. (1.16), `main.tex:412`), showing the
literal relation fails at $u_0 = 1/2$, $v = 1/4$, $\alpha = 1$, $\tau = i$ even after setting
$u_1 = v$. -/
theorem erratum_eq_1_16_witness :
    -cexp (π * I * (1 : ℂ) * ((1 : ℂ) - 1) * (UpperHalfPlane.I : ℂ)) *
        multiGenMu ![(1 / 2 : ℂ) - 1 * (UpperHalfPlane.I : ℂ), -(1 / 4 : ℂ)] 1 UpperHalfPlane.I ≠
      genMu (1 / 2) (1 / 4) 1 UpperHalfPlane.I := by
  intro heq
  have hu0 : (1 / 2 : ℂ) - (UpperHalfPlane.I : ℂ) ∉ UpperHalfPlane.I.periodPair.lattice :=
    notMem_lattice_I_of_re (by
      simpa [UpperHalfPlane.coe_I] using
        real_not_int_of_Ioo (r := 1 / 2) (by norm_num) (by norm_num))
  have hv_neg : -(1 / 4 : ℂ) ∉ UpperHalfPlane.I.periodPair.lattice :=
    neg_quarter_notMem_lattice UpperHalfPlane.I
  have htau_v : (UpperHalfPlane.I : ℂ) - (1 / 4 : ℂ) ∉ UpperHalfPlane.I.periodPair.lattice := by
    refine notMem_lattice_I_of_re ?_
    have hre : ((UpperHalfPlane.I : ℂ) - (1 / 4 : ℂ)).re = (-1 / 4 : ℝ) := by
      simp [UpperHalfPlane.coe_I]; norm_num
    rw [hre]
    exact real_not_int_of_neg_Ioo (by norm_num) (by norm_num)
  have hfin := multiGenMu_fin_one (1 / 2 : ℂ) (1 / 4 : ℂ) 1 UpperHalfPlane.I
  rw [← hfin] at heq
  simp only [sub_self, mul_zero, zero_mul, Complex.exp_zero, one_mul, neg_mul, neg_inj] at heq
  rw [multiGenMu_one _ UpperHalfPlane.I hu0, multiGenMu_one _ UpperHalfPlane.I hu0] at heq
  have hsub := multiMu_add_sub_tau ![(1 / 2 : ℂ) - (UpperHalfPlane.I : ℂ),
      (UpperHalfPlane.I : ℂ) - (1 / 4 : ℂ)] UpperHalfPlane.I
    (fun j ↦ by fin_cases j <;> assumption) (show (0 : Fin 2) ≠ 1 by decide)
  have hupd_sub : Function.update (Function.update
      ![(1 / 2 : ℂ) - (UpperHalfPlane.I : ℂ), (UpperHalfPlane.I : ℂ) - (1 / 4 : ℂ)] 0
      (![(1 / 2 : ℂ) - (UpperHalfPlane.I : ℂ), (UpperHalfPlane.I : ℂ) - (1 / 4 : ℂ)] 0 +
        (UpperHalfPlane.I : ℂ))) 1
      (![(1 / 2 : ℂ) - (UpperHalfPlane.I : ℂ), (UpperHalfPlane.I : ℂ) - (1 / 4 : ℂ)] 1 -
        (UpperHalfPlane.I : ℂ)) =
      ![(1 / 2 : ℂ), -(1 / 4 : ℂ)] := by
    ext j; fin_cases j <;> simp
  rw [hupd_sub] at hsub
  have hEq : multiMu ![(1 / 2 : ℂ) - (UpperHalfPlane.I : ℂ), -(1 / 4 : ℂ)] UpperHalfPlane.I =
      multiMu ![(1 / 2 : ℂ), -(1 / 4 : ℂ)] UpperHalfPlane.I := heq.trans hsub.symm
  have hshift := multiMu_add_N_tau (N := 1)
    ![(1 / 2 : ℂ) - (UpperHalfPlane.I : ℂ), -(1 / 4 : ℂ)] UpperHalfPlane.I hu0
    (fun j ↦ by fin_cases j; exact hv_neg)
  have hupd_shift : Function.update ![(1 / 2 : ℂ) - (UpperHalfPlane.I : ℂ), -(1 / 4 : ℂ)] 0
      (![(1 / 2 : ℂ) - (UpperHalfPlane.I : ℂ), -(1 / 4 : ℂ)] 0 +
        ((1 : ℕ) : ℂ) * (UpperHalfPlane.I : ℂ)) =
      ![(1 / 2 : ℂ), -(1 / 4 : ℂ)] := by
    ext j; fin_cases j <;> simp
  have hsum : sumVec ![(1 / 2 : ℂ) - (UpperHalfPlane.I : ℂ), -(1 / 4 : ℂ)] =
      (1 / 4 : ℂ) - (UpperHalfPlane.I : ℂ) := by
    rw [sumVec_def, Fin.sum_univ_two]; simp; ring
  rw [hupd_shift, hEq, hsum] at hshift
  have hcoeff1 : (-1 : ℂ) ^ 1 * cexp (2 * π * I * ((1 / 4 : ℂ) - (UpperHalfPlane.I : ℂ))) *
      cexp (π * I * ((1 : ℕ) : ℂ) * (UpperHalfPlane.I : ℂ)) = -I * (Real.exp π : ℂ) := by
    rw [UpperHalfPlane.coe_I, mul_assoc ((-1 : ℂ) ^ 1), ← Complex.exp_add, Complex.ofReal_exp]
    have hsplit : 2 * π * I * ((1 / 4 : ℂ) - I) + π * I * ((1 : ℕ) : ℂ) * I =
        (π / 2 : ℝ) * I + (π : ℂ) := by
      push_cast; linear_combination -((π : ℂ)) * Complex.I_sq
    rw [hsplit, Complex.exp_add, Complex.exp_mul_I]
    simp [Complex.cos_pi_div_two, Complex.sin_pi_div_two]
  have hcoeff2 : I ^ 1 * cexp (π * I * ((1 / 4 : ℂ) - (UpperHalfPlane.I : ℂ))) *
      cexp (3 * π * I * ((1 : ℕ) : ℂ) * (UpperHalfPlane.I : ℂ) / 4) =
      I * cexp (π * I / 4 + (π / 4 : ℝ)) := by
    rw [UpperHalfPlane.coe_I, pow_one, mul_assoc, ← Complex.exp_add]
    congr 2; push_cast; linear_combination -(π / 4 : ℂ) * Complex.I_sq
  rw [hcoeff1, hcoeff2] at hshift
  have hlin : (1 + I * (Real.exp π : ℂ)) *
      multiMu ![(1 / 2 : ℂ), -(1 / 4 : ℂ)] UpperHalfPlane.I =
      I * cexp (π * I / 4 + (π / 4 : ℝ)) := by
    linear_combination hshift
  have hnorm_eq := congrArg norm hlin
  rw [norm_mul, norm_mul, norm_I, one_mul, Complex.norm_exp] at hnorm_eq
  have hre_rhs : (π * I / 4 + ((π / 4 : ℝ) : ℂ)).re = π / 4 := by
    simp [Complex.add_re, Complex.div_ofNat_re, Complex.mul_re]
  rw [hre_rhs] at hnorm_eq
  have hnorm_lhs : Real.exp π ≤ ‖(1 : ℂ) + I * (Real.exp π : ℂ)‖ := by
    have him := Complex.abs_im_le_norm ((1 : ℂ) + I * (Real.exp π : ℂ))
    simp only [Complex.add_im, Complex.one_im, zero_add, Complex.mul_im, Complex.I_re,
      Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, one_mul,
      abs_of_pos (Real.exp_pos π)] at him
    exact him
  have hupper : ‖multiMu ![(1 / 2 : ℂ), -(1 / 4 : ℂ)] UpperHalfPlane.I‖ < 3 / 20 := by
    have h20 : (20 : ℝ) < ‖(1 : ℂ) + I * (Real.exp π : ℂ)‖ := exp_pi_gt_20.trans_le hnorm_lhs
    have hlt3 := exp_pi_div_four_lt_three
    nlinarith [norm_nonneg (multiMu ![(1 / 2 : ℂ), -(1 / 4 : ℂ)] UpperHalfPlane.I)]
  have hlower_prod : (2 / 5 : ℝ) <
      ‖multiMu ![(1 / 2 : ℂ), -(1 / 4 : ℂ)] UpperHalfPlane.I *
        UpperHalfPlane.I.jacobiOddTheta (-(1 / 4 : ℂ))‖ := by
    have hprod := multiMu_half_quarter_mul_theta_eq (-1) (Or.inr rfl)
    rw [show (-1 : ℂ) / 4 = -(1 / 4 : ℂ) by ring] at hprod
    rw [hprod]
    exact norm_multiMu_half_unit_gt ((-1 : ℂ) * I) (by simp)
  rw [norm_mul] at hlower_prod
  have hθ_le := norm_jacobiOddTheta_I_neg_quarter_le
  nlinarith [norm_nonneg (multiMu ![(1 / 2 : ℂ), -(1 / 4 : ℂ)] UpperHalfPlane.I),
    norm_nonneg (UpperHalfPlane.I.jacobiOddTheta (-(1 / 4 : ℂ)))]

/-- Disproof of Erratum 2 (stronger form): even after replacing the misprinted `u₁` by `v`,
literal eq. (1.16) (`main.tex:412`) with second argument `-v` instead of `τ - v` is false. -/
theorem erratum_eq_1_16_even_u1_eq_v_false :
    ¬ (∀ (u₀ v α : ℂ) (τ : ℍ),
      u₀ - α * (τ : ℂ) ∉ τ.periodPair.lattice →
      v ∉ τ.periodPair.lattice →
      -cexp (π * I * α * (α - 1) * (τ : ℂ)) *
          multiGenMu ![u₀ - α * (τ : ℂ), -v] α τ =
        genMu u₀ v α τ) := by
  intro h
  have hu0 : (1 / 2 : ℂ) - (1 : ℂ) * (UpperHalfPlane.I : ℂ) ∉
      UpperHalfPlane.I.periodPair.lattice :=
    notMem_lattice_I_of_re (by
      simpa [UpperHalfPlane.coe_I] using
        real_not_int_of_Ioo (r := 1 / 2) (by norm_num) (by norm_num))
  exact erratum_eq_1_16_witness
    (h (1 / 2) (1 / 4) 1 UpperHalfPlane.I hu0 (quarter_notMem_lattice UpperHalfPlane.I))

/-- Disproof of Erratum 2 (literal form): eq. (1.16) (`main.tex:412`) as printed with independent
`u₁` and second argument `-v` is false on the paper's domain. -/
theorem erratum_eq_1_16_literal_false :
    ¬ (∀ (u₀ v u₁ α : ℂ) (τ : ℍ),
      u₀ - α * (τ : ℂ) ∉ τ.periodPair.lattice →
      u₁ ∉ τ.periodPair.lattice →
      v ∉ τ.periodPair.lattice →
      -cexp (π * I * α * (α - 1) * (τ : ℂ)) *
          multiGenMu ![u₀ - α * (τ : ℂ), -v] α τ =
        genMu u₀ u₁ α τ) :=
  fun h ↦ erratum_eq_1_16_even_u1_eq_v_false fun u₀ v α τ hu hv ↦ h u₀ v v α τ hu hv hv

/-! ### Erratum 3: Theorem 1 eq. `(1.20)` (`main.tex:470`) -/

/-- Disproof of Erratum 3: literal Theorem 1 eq. (1.20) (`main.tex:470`), omitting $(-1)^{N+1}$
on both $X_N$ terms and omitting $X_N$ on the final term, fails at $N = 1$, $\alpha = 1$,
$\tau = i$, $u = (1/2, 1/4)$. -/
theorem erratum_thm1_1_20_literal_false :
    ¬ (∀ (N : ℕ) (u : Fin (N + 1) → ℂ) (α : ℂ) (τ : ℍ),
      (∀ j : Fin (N + 1), u j ∉ τ.periodPair.lattice) →
      multiGenMu (Function.update u 0 (u 0 + ((N : ℂ) + 1) * (τ : ℂ))) α τ -
          cexp (π * I * α * (τ : ℂ)) *
            multiGenMu (Function.update u 0 (u 0 + (N : ℂ) * (τ : ℂ))) α τ +
          cexp (π * I * ((N : ℂ) + 2) * α * (τ : ℂ)) *
            cexp (2 * π * I * sumVec u) *
            multiGenMu (Function.update u 0 (u 0 + (τ : ℂ))) α τ -
          cexp (π * I * ((N : ℂ) + 1) * α * (τ : ℂ)) * multiGenMu u α τ = 0) := by
  intro h
  let u : Fin 2 → ℂ := ![(1 / 2 : ℂ), 1 / 4]
  have hu : ∀ j : Fin 2, u j ∉ UpperHalfPlane.I.periodPair.lattice := by
    intro j; fin_cases j
    · exact half_notMem_lattice UpperHalfPlane.I
    · exact quarter_notMem_lattice UpperHalfPlane.I
  have hlit := h 1 u 1 UpperHalfPlane.I hu
  have hrep := multiGenMu_qdiff_u0 u 1 UpperHalfPlane.I hu
  simp only [Nat.cast_one, show (-1 : ℂ) ^ (1 + 1) = 1 by norm_num, one_mul] at hlit hrep
  have hdiff : cexp (π * I * (1 + 1) * 1 * (UpperHalfPlane.I : ℂ)) *
      (cexp (2 * π * I * sumVec u) - 1) * multiGenMu u 1 UpperHalfPlane.I = 0 := by
    linear_combination hlit - hrep
  have hexp_ne : cexp (π * I * (1 + 1) * 1 * (UpperHalfPlane.I : ℂ)) ≠ 0 := Complex.exp_ne_zero _
  have hX_ne : cexp (2 * π * I * sumVec u) - 1 ≠ 0 := by
    have hsum : sumVec u = 3 / 4 := by rw [sumVec_def, Fin.sum_univ_two]; simp [u]; norm_num
    rw [hsum, show 2 * π * I * (3 / 4 : ℂ) = π * I + (π / 2 : ℝ) * I by push_cast; ring,
      Complex.exp_add, Complex.exp_pi_mul_I, Complex.exp_mul_I]
    simp only [one_mul, neg_mul]
    intro h0
    have hre := congrArg Complex.re h0
    simp at hre
  have hmu_ne : multiGenMu u 1 UpperHalfPlane.I ≠ 0 := by
    rw [multiGenMu_one u UpperHalfPlane.I (hu 0)]
    intro h0
    have hprod := multiMu_half_quarter_mul_theta_eq 1 (Or.inl rfl)
    rw [show (1 : ℂ) / 4 = 1 / 4 from rfl] at hprod
    have hgt := norm_multiMu_half_unit_gt ((1 : ℂ) * I) (by simp)
    rw [← hprod, show ![(1 / 2 : ℂ), 1 / 4] = u from rfl, h0, zero_mul, norm_zero] at hgt
    linarith
  exact mul_ne_zero (mul_ne_zero hexp_ne hX_ne) hmu_ne hdiff

/-! ### Erratum 4: Lemma 2 eq. `(2.20)` (`main.tex:1000`) -/

/-- Disproof of Erratum 4: literal Lemma 2 eq. (2.20) (`main.tex:1000`), with constant term `+ 1`
instead of `+ q`, fails at $x_0 = 1$, $x_1 = 1$, $a = 0$, $q = 1/2$. -/
theorem erratum_lem2_2_20_literal_false :
    ¬ (∀ (x₀ x₁ a q : ℂ), ‖q‖ < 1 → q ≠ 0 → (∀ k : ℤ, -x₀ * q ^ k ≠ 1) → x₁ ≠ 0 →
      (1 - a * q) * fMulti ![x₀, x₁] (a * q ^ 2) q -
          (1 + (1 - a + a ^ 2 * x₀ * x₁) * q) * fMulti ![x₀, x₁] (a * q) q +
          fMulti ![x₀, x₁] a q = 0) := by
  intro h
  have hq : ‖(1 / 2 : ℂ)‖ < 1 := by norm_num
  have hq0 : (1 / 2 : ℂ) ≠ 0 := by norm_num
  have hx0 : ∀ k : ℤ, -(1 : ℂ) * (1 / 2 : ℂ) ^ k ≠ 1 := fun k hk ↦ by
    have hre := congrArg Complex.re hk
    rw [show -(1 : ℂ) * (1 / 2 : ℂ) ^ k = ((-((1 / 2 : ℝ) ^ k) : ℝ) : ℂ) by push_cast; ring,
      Complex.ofReal_re, Complex.one_re] at hre
    linarith [zpow_pos (by norm_num : (0 : ℝ) < 1 / 2) k]
  have hlit := h 1 1 0 (1 / 2) hq hq0 hx0 one_ne_zero
  have hrep := fMulti_one_qdiff_6 1 1 0 hq hq0 hx0 one_ne_zero
  have hzero : fMulti ![(1 : ℂ), 1] 0 (1 / 2) = 0 := by
    have : (1 - (1 / 2 : ℂ)) * fMulti ![(1 : ℂ), 1] 0 (1 / 2) = 0 := by
      linear_combination hlit - hrep
    exact (mul_eq_zero.mp this).resolve_left (by norm_num)
  have hθR_sum : Summable fun n : ℤ ↦ (1 : ℝ) ^ n * (1 / 2 : ℝ) ^ (n * (n - 1) / 2) :=
    QCalculus.summable_qThetaSeries (by norm_num : ‖(1 / 2 : ℝ)‖ < 1) one_ne_zero
  have hθR_pos : 0 < QCalculus.qThetaSeries (1 / 2 : ℝ) 1 := by
    rw [QCalculus.qThetaSeries_def]
    have h0 : (0 : ℝ) < (1 : ℝ) ^ (0 : ℤ) * (1 / 2 : ℝ) ^ ((0 : ℤ) * (0 - 1) / 2) := by norm_num
    exact h0.trans_le (hθR_sum.le_tsum (0 : ℤ) fun n _ ↦ by positivity)
  have hθC_eq : QCalculus.qThetaSeries (1 / 2 : ℂ) 1 =
      ((QCalculus.qThetaSeries (1 / 2 : ℝ) 1 : ℝ) : ℂ) := by
    rw [QCalculus.qThetaSeries_def, QCalculus.qThetaSeries_def, Complex.ofReal_tsum]
    refine tsum_congr fun n ↦ ?_; push_cast; rfl
  let t : ℤ → ℝ := fun n ↦
    (TauCeti.qPochhammerInf (-((1 / 2 : ℝ) ^ n)) (1 / 2 : ℝ))⁻¹ *
      ((1 / 2 : ℝ) ^ (n * (n + 1) / 2) / QCalculus.qThetaSeries (1 / 2 : ℝ) 1)
  have ht_pos : ∀ n : ℤ, 0 < t n := fun n ↦ by
    have hpoch : 0 < TauCeti.qPochhammerInf (-((1 / 2 : ℝ) ^ n)) (1 / 2 : ℝ) := by
      have := one_add_le_qPochhammerInf_neg (zpow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) n)
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
      linarith [zpow_pos (by norm_num : (0 : ℝ) < 1 / 2) n]
    dsimp only [t]; positivity
  have hterm_eq : ∀ n : ℤ,
      (TauCeti.qPochhammerInf (-(0 : ℂ) * ![(1 : ℂ), 1] 0 * (1 / 2 : ℂ) ^ n) (1 / 2 : ℂ) /
          TauCeti.qPochhammerInf (-![(1 : ℂ), 1] 0 * (1 / 2 : ℂ) ^ n) (1 / 2 : ℂ)) *
        (![(1 : ℂ), 1] (Fin.succ 0) ^ (-n) * (1 / 2 : ℂ) ^ (n * (n + 1) / 2) /
          QCalculus.qThetaSeries (1 / 2 : ℂ) (![(1 : ℂ), 1] (Fin.succ 0))) = (t n : ℂ) :=
    fun n ↦ by
      have hpochC : ((TauCeti.qPochhammerInf (-((1 / 2 : ℝ) ^ n)) (1 / 2 : ℝ) : ℝ) : ℂ) =
          TauCeti.qPochhammerInf (-((1 / 2 : ℂ) ^ n)) (1 / 2 : ℂ) := by
        have h := qPochhammerInf_ofReal_eq (-((1 / 2 : ℝ) ^ n)) (q := 1 / 2) (by norm_num)
        push_cast at h; exact h
      simp only [Matrix.cons_val_zero, Fin.succ_zero_eq_one, Matrix.cons_val_one, neg_zero,
        zero_mul, TauCeti.qPochhammerInf_zero_left, one_zpow, one_mul, neg_one_mul, ← hpochC,
        hθC_eq, t]
      push_cast; ring
  have hf_eq : fMulti ![(1 : ℂ), 1] 0 (1 / 2) = ∑' n : ℤ, (t n : ℂ) := by
    rw [fMulti_def]
    let e : ℤ ≃ (Fin 1 → ℤ) := (Equiv.funUnique (Fin 1) ℤ).symm
    rw [← e.tsum_eq]
    refine tsum_congr fun n ↦ ?_
    simpa [e, intSum_def, Fin.sum_univ_one, Fin.prod_univ_one] using hterm_eq n
  have hs_C : Summable fun n : ℤ ↦ (t n : ℂ) := by
    let e : ℤ ≃ (Fin 1 → ℤ) := (Equiv.funUnique (Fin 1) ℤ).symm
    refine (e.summable_iff.mpr (summable_fMulti (N := 1) (x := ![(1 : ℂ), 1]) (a := 0)
      (q := 1 / 2) hq hq0 hx0 (fun j ↦ by fin_cases j; exact one_ne_zero))).congr fun n ↦ ?_
    simpa [e, intSum_def, Fin.sum_univ_one, Fin.prod_univ_one] using hterm_eq n
  have hs_R : Summable t := by
    have := Complex.reCLM.summable hs_C
    simpa using this
  have hre_pos : 0 < (fMulti ![(1 : ℂ), 1] 0 (1 / 2)).re := by
    rw [hf_eq, ← Complex.ofReal_tsum, Complex.ofReal_re]
    exact (ht_pos 0).trans_le (hs_R.le_tsum 0 fun n _ ↦ (ht_pos n).le)
  rw [hzero, Complex.zero_re] at hre_pos
  exact lt_irrefl 0 hre_pos

/-! ### Erratum 5: Corollary 6 eq. `(4.12)` (`main.tex:1888`) -/

private noncomputable def mordellTwoISymm (w x : ℝ) : ℝ :=
  Real.exp (-2 * π * x ^ 2) * Real.cosh (2 * π * w * x) / Real.cosh (π * x)

private lemma mordellTwoISymm_integrable (w : ℝ) : Integrable (mordellTwoISymm w) volume := by
  let τ' : ℍ := ⟨2 * I, by simp⟩
  let g : ℝ → ℝ := fun x ↦ Real.exp (-2 * π * x ^ 2 - 2 * π * w * x) / Real.cosh (π * x)
  have hint : Integrable g volume := by
    refine ((ModularForm.integrable_mordellIntegrand (w : ℂ) τ').re).congr
      (ae_of_all _ fun x ↦ ?_)
    dsimp only [RCLike.re, g]
    rw [ModularForm.mordellIntegrand_def]
    have hexp : π * I * (x : ℂ) ^ 2 * (τ' : ℂ) - 2 * π * (x : ℂ) * (w : ℂ) =
        ((-2 * π * x ^ 2 - 2 * π * w * x : ℝ) : ℂ) := by
      dsimp [τ']; push_cast; linear_combination (2 * (π : ℂ) * (x : ℂ) ^ 2) * Complex.I_sq
    rw [hexp, ← Complex.ofReal_exp, ← Complex.ofReal_div]
    rfl
  refine ((hint.add hint.comp_neg).div_const 2).congr (ae_of_all _ fun x ↦ ?_)
  dsimp only [Pi.add_apply, g, mordellTwoISymm]
  rw [neg_sq, mul_neg, sub_neg_eq_add, show π * -x = -(π * x) by ring, Real.cosh_neg,
    Real.cosh_eq (2 * π * w * x), ← add_div, sub_eq_add_neg, Real.exp_add, Real.exp_add]
  ring

private lemma mordellIntegral_twoI_real_eq (w : ℝ) :
    ModularForm.mordellIntegral (w : ℂ) ⟨2 * I, by simp⟩ =
      ((∫ x : ℝ, mordellTwoISymm w x : ℝ) : ℂ) := by
  let τ' : ℍ := ⟨2 * I, by simp⟩
  let g : ℝ → ℝ := fun x ↦ Real.exp (-2 * π * x ^ 2 - 2 * π * w * x) / Real.cosh (π * x)
  have hint_eq : ∀ x : ℝ, ModularForm.mordellIntegrand (w : ℂ) τ' x = (g x : ℂ) := fun x ↦ by
    rw [ModularForm.mordellIntegrand_def]
    dsimp only [τ', g]
    rw [Complex.ofReal_div, Complex.ofReal_exp]
    congr 2; push_cast; linear_combination (2 * (π : ℂ) * (x : ℂ) ^ 2) * Complex.I_sq
  have hg_int : Integrable g volume :=
    ((ModularForm.integrable_mordellIntegrand (w : ℂ) τ').re).congr (ae_of_all _ fun x ↦ by
      simp [hint_eq])
  have hsym : ∫ x : ℝ, g x = ∫ x : ℝ, mordellTwoISymm w x := by
    have h2 : 2 * (∫ x : ℝ, g x) = ∫ x : ℝ, (g x + g (-x)) := by
      have hadd := integral_add hg_int hg_int.comp_neg
      have hneg : ∫ x : ℝ, g (-x) = ∫ x : ℝ, g x := integral_neg_eq_self g volume
      linarith
    have hpt : ∀ x : ℝ, g x + g (-x) = 2 * mordellTwoISymm w x := fun x ↦ by
      dsimp only [g, mordellTwoISymm]
      rw [neg_sq, mul_neg, sub_neg_eq_add, show π * -x = -(π * x) by ring, Real.cosh_neg,
        Real.cosh_eq (2 * π * w * x), ← add_div, sub_eq_add_neg, Real.exp_add, Real.exp_add]
      ring
    simp_rw [hpt, integral_const_mul] at h2
    linarith
  rw [ModularForm.mordellIntegral_def]
  have hreal_int : (∫ x : ℝ, cexp (π * I * (x : ℂ) ^ 2 * (τ' : ℂ) - 2 * π * (x : ℂ) * (w : ℂ)) /
      (Real.cosh (π * x) : ℂ)) = ((∫ x : ℝ, g x : ℝ) : ℂ) := by
    have h2 : (∫ x : ℝ, cexp (π * I * (x : ℂ) ^ 2 * (τ' : ℂ) - 2 * π * (x : ℂ) * (w : ℂ)) /
        (Real.cosh (π * x) : ℂ)) = ∫ x : ℝ, (g x : ℂ) :=
      integral_congr_ae (ae_of_all _ fun x ↦ by
        simpa [ModularForm.mordellIntegrand_def] using hint_eq x)
    exact h2.trans (integral_ofReal (f := g) (μ := volume))
  rw [hreal_int, hsym]

/-- Disproof of Erratum 5: literal Corollary 6 eq. (4.12) (`main.tex:1888`), with prefactor
$i^{-1/2 - N} / (2\sqrt{2m})$ instead of $i^{1/2 - N} / (2\sqrt{2m})$, fails at $N = 2$, $m = 1$,
$\tau = 1/4 + i$, $u = (1/6, 1/6, 1/6)$. -/
theorem erratum_cor6_4_12_literal_false :
    ¬ (∀ (N : ℕ) (hN : 0 < N), Even N → ∀ (m : ℕ), 0 < m →
      ∀ (u : Fin (N + 1) → ℂ) (τ : ℍ),
      (∀ j : Fin (N + 1), u j ∉ τ.periodPair.lattice) →
      multiMu u τ =
        -(cexp (2 * π * I * (m : ℂ) * sumVec u ^ 2 / (2 * (m : ℂ) * (N : ℂ) * (τ : ℂ) - 1)) /
            (-(2 : ℂ) * (m : ℂ) * (N : ℂ) * (τ : ℂ) + 1) ^ (1 / 2 : ℂ)) *
          multiMu (fun j ↦ u j / (2 * (m : ℂ) * (N : ℂ) * (τ : ℂ) - 1))
            (sl2_congr_smul (2 * (m : ℤ) * (N : ℤ)) τ) +
        ((I : ℂ) ^ (-(1 / 2 : ℂ) - (N : ℂ)) / (2 * (Real.sqrt (2 * m) : ℂ))) *
          ∑ j ∈ Finset.Icc 1 (2 * m),
            cexp (π * I * (2 * (j : ℂ) - 1) ^ 2 / (8 * (m : ℂ))) *
            ModularForm.mordellIntegral (sumVec u + (2 * (j : ℂ) - 1) / (4 * (m : ℂ)) - 1 / 2)
              ⟨(N : ℂ) * (τ : ℂ) - 1 / (2 * (m : ℂ)),
                by simpa [Complex.sub_im, Complex.mul_im] using
                  mul_pos (Nat.cast_pos.mpr hN) τ.im_pos⟩) := by
  intro h
  let τ₀ : ℍ := ⟨1 / 4 + I, by simp⟩
  let u : Fin 3 → ℂ := ![(1 / 6 : ℂ), 1 / 6, 1 / 6]
  have hu : ∀ j : Fin 3, u j ∉ τ₀.periodPair.lattice := fun j ↦ by
    fin_cases j <;> exact sixth_notMem_lattice τ₀
  have hlit := h 2 two_pos even_two 1 one_pos u τ₀ hu
  have hrep := multiMu_congr_even two_pos even_two one_pos u τ₀ hu
  have hτ'_pos : 0 < ((2 : ℂ) * (τ₀ : ℂ) - 1 / (2 * (1 : ℕ))).im := by
    simpa [Complex.sub_im, Complex.mul_im] using mul_pos (Nat.cast_pos.mpr two_pos) τ₀.im_pos
  have hdiff : (((I : ℂ) ^ (-(1 / 2 : ℂ) - (2 : ℕ)) - (I : ℂ) ^ ((1 / 2 : ℂ) - (2 : ℕ))) /
      (2 * (Real.sqrt (2 * (1 : ℕ)) : ℂ))) *
      ∑ j ∈ Finset.Icc (1 : ℕ) (2 * 1),
        cexp (π * I * (2 * (j : ℂ) - 1) ^ 2 / (8 * (1 : ℕ))) *
        ModularForm.mordellIntegral (sumVec u + (2 * (j : ℂ) - 1) / (4 * (1 : ℕ)) - 1 / 2)
          ⟨(2 : ℂ) * (τ₀ : ℂ) - 1 / (2 * (1 : ℕ)), hτ'_pos⟩ = 0 := by
    have hlit' : multiMu u τ₀ =
        -(cexp (2 * π * I * (1 : ℂ) * sumVec u ^ 2 /
            (2 * (1 : ℂ) * (2 : ℂ) * (τ₀ : ℂ) - 1)) /
            (-(2 : ℂ) * (1 : ℂ) * (2 : ℂ) * (τ₀ : ℂ) + 1) ^ (1 / 2 : ℂ)) *
          multiMu (fun j ↦ u j / (2 * (1 : ℂ) * (2 : ℂ) * (τ₀ : ℂ) - 1))
            (sl2_congr_smul (2 * (1 : ℤ) * (2 : ℤ)) τ₀) +
        ((I : ℂ) ^ (-(1 / 2 : ℂ) - (2 : ℕ)) / (2 * (Real.sqrt (2 * (1 : ℕ)) : ℂ))) *
          ∑ j ∈ Finset.Icc (1 : ℕ) (2 * 1),
            cexp (π * I * (2 * (j : ℂ) - 1) ^ 2 / (8 * (1 : ℕ))) *
            ModularForm.mordellIntegral (sumVec u + (2 * (j : ℂ) - 1) / (4 * (1 : ℕ)) - 1 / 2)
              ⟨(2 : ℂ) * (τ₀ : ℂ) - 1 / (2 * (1 : ℕ)), hτ'_pos⟩ := by
      simpa using hlit
    have hrep' : multiMu u τ₀ =
        -(cexp (2 * π * I * (1 : ℂ) * sumVec u ^ 2 /
            (2 * (1 : ℂ) * (2 : ℂ) * (τ₀ : ℂ) - 1)) /
            (-(2 : ℂ) * (1 : ℂ) * (2 : ℂ) * (τ₀ : ℂ) + 1) ^ (1 / 2 : ℂ)) *
          multiMu (fun j ↦ u j / (2 * (1 : ℂ) * (2 : ℂ) * (τ₀ : ℂ) - 1))
            (sl2_congr_smul (2 * (1 : ℤ) * (2 : ℤ)) τ₀) +
        ((I : ℂ) ^ ((1 / 2 : ℂ) - (2 : ℕ)) / (2 * (Real.sqrt (2 * (1 : ℕ)) : ℂ))) *
          ∑ j ∈ Finset.Icc (1 : ℕ) (2 * 1),
            cexp (π * I * (2 * (j : ℂ) - 1) ^ 2 / (8 * (1 : ℕ))) *
            ModularForm.mordellIntegral (sumVec u + (2 * (j : ℂ) - 1) / (4 * (1 : ℕ)) - 1 / 2)
              ⟨(2 : ℂ) * (τ₀ : ℂ) - 1 / (2 * (1 : ℕ)), hτ'_pos⟩ := by
      simpa using hrep
    linear_combination hrep' - hlit'
  have hpref_ne : ((I : ℂ) ^ (-(1 / 2 : ℂ) - (2 : ℕ)) - (I : ℂ) ^ ((1 / 2 : ℂ) - (2 : ℕ))) /
      (2 * (Real.sqrt (2 * (1 : ℕ)) : ℂ)) ≠ 0 := by
    refine div_ne_zero ?_ ?_
    · rw [I_cpow_eq, I_cpow_eq]
      have hstep : cexp (π * I * (-(1 / 2 : ℂ) - (2 : ℕ)) / 2) =
          -I * cexp (π * I * ((1 / 2 : ℂ) - (2 : ℕ)) / 2) := by
        have hmI : (-I : ℂ) = cexp ((-(π / 2) : ℝ) * I) := by
          rw [Complex.exp_mul_I]; simp [Complex.cos_pi_div_two, Complex.sin_pi_div_two]
        rw [hmI, ← Complex.exp_add]; congr 1; push_cast; ring
      rw [hstep, show -I * cexp (π * I * ((1 / 2 : ℂ) - (2 : ℕ)) / 2) -
          cexp (π * I * ((1 / 2 : ℂ) - (2 : ℕ)) / 2) =
          (-I - 1) * cexp (π * I * ((1 / 2 : ℂ) - (2 : ℕ)) / 2) by ring]
      refine mul_ne_zero (fun h0 ↦ ?_) (Complex.exp_ne_zero _)
      have := congrArg Complex.re h0; simp at this
    · refine mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr ?_)
      norm_num
  have hsum_zero := (mul_eq_zero.mp hdiff).resolve_left hpref_ne
  let τ' : ℍ := ⟨2 * I, by simp⟩
  have hτ'_eq : (⟨(2 : ℂ) * (τ₀ : ℂ) - 1 / (2 * (1 : ℕ)), hτ'_pos⟩ : ℍ) = τ' := by
    apply UpperHalfPlane.ext; dsimp [τ₀, τ']; ring
  have hsumVec : sumVec u = 1 / 2 := by
    rw [sumVec_def, Fin.sum_univ_three]; simp [u]; norm_num
  have hIcc : Finset.Icc (1 : ℕ) (2 * 1) = {1, 2} := by decide
  rw [hτ'_eq, hsumVec, hIcc, Finset.sum_pair (by decide : (1 : ℕ) ≠ 2)] at hsum_zero
  have hexp2 : cexp (π * I * (2 * ((2 : ℕ) : ℂ) - 1) ^ 2 / (8 * ((1 : ℕ) : ℂ))) =
      -cexp (π * I * (2 * ((1 : ℕ) : ℂ) - 1) ^ 2 / (8 * ((1 : ℕ) : ℂ))) := by
    rw [show π * I * (2 * ((2 : ℕ) : ℂ) - 1) ^ 2 / (8 * ((1 : ℕ) : ℂ)) =
        π * I + π * I * (2 * ((1 : ℕ) : ℂ) - 1) ^ 2 / (8 * ((1 : ℕ) : ℂ)) by
      push_cast; ring, Complex.exp_add, Complex.exp_pi_mul_I]; ring
  rw [hexp2] at hsum_zero
  have harg1 : (1 / 2 : ℂ) + (2 * ((1 : ℕ) : ℂ) - 1) / (4 * ((1 : ℕ) : ℂ)) - 1 / 2 =
      ((1 / 4 : ℝ) : ℂ) := by push_cast; ring
  have harg2 : (1 / 2 : ℂ) + (2 * ((2 : ℕ) : ℂ) - 1) / (4 * ((1 : ℕ) : ℂ)) - 1 / 2 =
      ((3 / 4 : ℝ) : ℂ) := by push_cast; ring
  rw [harg1, harg2] at hsum_zero
  have hmeq : ModularForm.mordellIntegral ((3 / 4 : ℝ) : ℂ) τ' -
      ModularForm.mordellIntegral ((1 / 4 : ℝ) : ℂ) τ' = 0 := by
    have hfac : cexp (π * I * (2 * ((1 : ℕ) : ℂ) - 1) ^ 2 / (8 * ((1 : ℕ) : ℂ))) *
        (ModularForm.mordellIntegral ((1 / 4 : ℝ) : ℂ) τ' -
          ModularForm.mordellIntegral ((3 / 4 : ℝ) : ℂ) τ') = 0 := by
      linear_combination hsum_zero
    have h0 := (mul_eq_zero.mp hfac).resolve_left (Complex.exp_ne_zero _)
    linear_combination -h0
  have hf1_int := mordellTwoISymm_integrable (1 / 4)
  have hf3_int := mordellTwoISymm_integrable (3 / 4)
  have hdiff_int : 0 < ∫ x : ℝ, (mordellTwoISymm (3 / 4) x - mordellTwoISymm (1 / 4) x) := by
    have hc : ∀ w : ℝ, Continuous (mordellTwoISymm w) := fun w ↦
      Continuous.div (by fun_prop) (by fun_prop) fun x ↦ (Real.cosh_pos _).ne'
    refine MeasureTheory.integral_pos_of_integrable_nonneg_ne_zero ((hc (3 / 4)).sub (hc (1 / 4)))
      (hf3_int.sub hf1_int) (fun x ↦ ?_) (x := (1 : ℝ)) ?_
    · dsimp only [mordellTwoISymm]; rw [← sub_div, ← mul_sub]
      refine div_nonneg (mul_nonneg (Real.exp_pos _).le (sub_nonneg.mpr ?_)) (Real.cosh_pos _).le
      rw [← Real.cosh_abs (2 * π * (1 / 4 : ℝ) * x), ← Real.cosh_abs (2 * π * (3 / 4 : ℝ) * x)]
      refine Real.cosh_le_cosh.mpr ?_
      rw [abs_of_nonneg (abs_nonneg _), abs_of_nonneg (abs_nonneg _)]
      have h1 : |2 * π * (1 / 4 : ℝ) * x| = (2 * π * (1 / 4 : ℝ)) * |x| := by
        rw [abs_mul, abs_of_pos (by positivity)]
      have h3 : |2 * π * (3 / 4 : ℝ) * x| = (2 * π * (3 / 4 : ℝ)) * |x| := by
        rw [abs_mul, abs_of_pos (by positivity)]
      rw [h1, h3]
      nlinarith [Real.pi_pos, abs_nonneg x]
    · dsimp only [mordellTwoISymm]; rw [← sub_div, ← mul_sub]
      refine ne_of_gt (div_pos (mul_pos (Real.exp_pos _) (sub_pos.mpr ?_)) (Real.cosh_pos _))
      have h1 : 2 * π * (1 / 4 : ℝ) * (1 : ℝ) = π / 2 := by ring
      have h3 : 2 * π * (3 / 4 : ℝ) * (1 : ℝ) = 3 * π / 2 := by ring
      rw [h1, h3, ← Real.cosh_abs (π / 2), ← Real.cosh_abs (3 * π / 2)]
      refine Real.cosh_lt_cosh.mpr ?_
      rw [abs_of_nonneg (abs_nonneg _), abs_of_nonneg (abs_nonneg _),
        abs_of_pos (by positivity), abs_of_pos (by positivity)]
      linarith [Real.pi_pos]
  have hre0 := congrArg Complex.re hmeq
  rw [Complex.sub_re, mordellIntegral_twoI_real_eq (3 / 4), mordellIntegral_twoI_real_eq (1 / 4),
    Complex.ofReal_re, Complex.ofReal_re, Complex.zero_re, ← integral_sub hf3_int hf1_int] at hre0
  linarith

end

end Papers.arxiv_2503_11955
