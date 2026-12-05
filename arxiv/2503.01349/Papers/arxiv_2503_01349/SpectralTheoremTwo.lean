module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kurt Girstmair, "Hecke's inverse cotangent
   numbers", arXiv:2503.01349, https://arxiv.org/abs/2503.01349, DOI:
   https://doi.org/10.1007/s00605-026-02178-2. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2503_01349.CharacterCoordinates
public import TauCeti.NumberTheory.DirichletCharacter.GeneralizedBernoulli

import Mathlib.Analysis.PSeries
import Mathlib.NumberTheory.DirichletCharacter.GaussSum
import Mathlib.NumberTheory.LSeries.DirichletContinuation
import TauCeti.NumberTheory.DirichletCharacter.Basic
import TauCeti.NumberTheory.DirichletCharacter.Conductor
import TauCeti.NumberTheory.DirichletCharacter.Even
import TauCeti.NumberTheory.DirichletCharacter.GaussSum
import TauCeti.NumberTheory.DirichletCharacter.LFunction.Cotangent
import TauCeti.NumberTheory.DirichletCharacter.LValues

/-!
# Character Coordinates of Cotangent Numbers and Theorem 2

Formalization of Section 6 (Part 2) of Kurt Girstmair's *"Hecke's inverse cotangent numbers"*
(`arXiv:2503.01349`, `main.tex`:805–832, 854–863): primitive generalized Bernoulli numbers
$B_{\chi_f}^{(r)}$, the explicit character-coordinate formula `(6.14)` for $\mathrm{ct}_1^{(r)}$,
nonvanishing of Euler factors and $B_{\chi_f}^{(r)}$ on $\mathcal{X}^{(r)}$, Theorem 2
(`\label{t2}`) expressing $\widehat{\mathrm{ct}}_1^{(r)}$ via Gauss sums and generalized Bernoulli
numbers, and Remark 1 for odd prime moduli $p \ge 3$ and odd weights $r$.

## Main declarations

* `Papers.«arxiv-2503.01349».charGeneralizedBernoulli`,
  `Papers.«arxiv-2503.01349».charGeneralizedBernoulli_def`,
  `Papers.«arxiv-2503.01349».charGeneralizedBernoulli_eq_sum_Icc`,
  `Papers.«arxiv-2503.01349».charGeneralizedBernoulli_inv`: primitive generalized Bernoulli
  numbers $B_{\chi_f}^{(r)} = f_\chi^{r-1} \sum_{j=1}^{f_\chi} \chi_f(j) B_r(j / f_\chi)$.
* `Papers.«arxiv-2503.01349».inv_primitiveCharacter_apply_natCast`,
  `Papers.«arxiv-2503.01349».charCoord_cotangentNum_one_of_mem_parityChars`,
  `Papers.«arxiv-2503.01349».charCoord_cotangentNum_one`: Eq. `(6.14)` evaluating
  $y(\chi \mid \mathrm{ct}_1^{(r)})$.
* `Papers.«arxiv-2503.01349».eulerFactor_ne_zero`,
  `Papers.«arxiv-2503.01349».charGeneralizedBernoulli_ne_zero`,
  `Papers.«arxiv-2503.01349».charGeneralizedBernoulli_inv_ne_zero`: nonvanishing of Euler factors
  and $B_{\chi_f}^{(r)}$ for $\chi \in \mathcal{X}^{(r)}$.
* `Papers.«arxiv-2503.01349».invCotangentNum_one_eq_sum_parityChars`: Theorem 2 (`\label{t2}`).
* `Papers.«arxiv-2503.01349».conductor_eq_of_prime_of_odd`,
  `Papers.«arxiv-2503.01349».invCotangentNum_one_prime_odd`,
  `Papers.«arxiv-2503.01349».invCotangentNum_one_prime_odd_ne_paper_formula`,
  `Papers.«arxiv-2503.01349».invCotangentNum_one_prime_odd_paper_counterexample`: Remark 1
  specialization at prime $p \ge 3$ and odd $r$, repaired formula, and counterexample to the
  unscaled display formula for odd $r \ge 3$.

## Source correspondence

* `main.tex` (`arXiv:2503.01349`):
  - Lines 815–819: `charGeneralizedBernoulli`, `charGeneralizedBernoulli_eq_sum_Icc`.
  - Lines 805–814, Eq. `(6.14)` (`\label{6.14}`): `charCoord_cotangentNum_one_of_mem_parityChars`,
    `charCoord_cotangentNum_one`.
  - Lines 823–831, Theorem 2 (`t2`): `invCotangentNum_one_eq_sum_parityChars`.
  - Lines 854–859, Remark 1: `conductor_eq_of_prime_of_odd`, `invCotangentNum_one_prime_odd`,
    `invCotangentNum_one_prime_odd_ne_paper_formula`,
    `invCotangentNum_one_prime_odd_paper_counterexample` (see `README.md#formalization-notes`).
-/

public section

open Complex Filter Finset IntermediateField
open scoped Topology ArithmeticFunction.Moebius Cyclotomic Nat Real LSeries.notation

namespace Papers.arxiv_2503_01349

/-! ### Primitive Generalized Bernoulli Numbers $B_{\chi_f}^{(r)}$ (`main.tex`:815–819) -/

/-- The generalized Bernoulli number $B_{\chi_f}^{(r)}$ attached to the primitive character
$\chi_f$ of a Dirichlet character $\chi \bmod n$. -/
noncomputable def charGeneralizedBernoulli {n : ℕ} [NeZero n] (χ : DirichletCharacter ℂ n)
    (r : ℕ) : ℂ :=
  have : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  χ.primitiveCharacter.generalizedBernoulli r

/-- Definitional unfolding of `charGeneralizedBernoulli`. -/
theorem charGeneralizedBernoulli_def {n : ℕ} [NeZero n] (χ : DirichletCharacter ℂ n) (r : ℕ) :
    charGeneralizedBernoulli χ r =
      (have : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
       χ.primitiveCharacter.generalizedBernoulli r) := by rfl

private lemma modRep_natCast_val_Icc {m j : ℕ} (h1 : 1 ≤ j) (hm : j ≤ m) :
    modRep m (j : ZMod m).val = j := by
  rw [modRep_def]; by_cases hjm : j = m
  · simp [hjm]
  · have hj0 : (j : ZMod m) ≠ 0 := fun h0 ↦ by
      have := Nat.le_of_dvd h1 ((ZMod.natCast_eq_zero_iff j m).mp h0); omega
    simp [hj0, Int.cast_natCast, ZMod.val_natCast_of_lt (lt_of_le_of_ne hm hjm)]

/-- Finite-sum representation
$B_{\chi_f}^{(r)} = f_\chi^{r-1} \sum_{j=1}^{f_\chi} \chi_f(j) B_r(j / f_\chi)$ for $r \ge 1$. -/
theorem charGeneralizedBernoulli_eq_sum_Icc {n r : ℕ} [NeZero n] (hr : 1 ≤ r)
    (χ : DirichletCharacter ℂ n) :
    charGeneralizedBernoulli χ r =
      (χ.conductor : ℂ) ^ (r - 1) * ∑ j ∈ Finset.Icc 1 χ.conductor,
        χ.primitiveCharacter (j : ZMod χ.conductor) *
          (((Polynomial.bernoulli r).eval ((j : ℚ) / (χ.conductor : ℚ)) : ℚ) : ℂ) := by
  have : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  rw [charGeneralizedBernoulli_def, DirichletCharacter.generalizedBernoulli_def]
  have hpow : algebraMap ℚ ℂ ((χ.conductor : ℚ) ^ ((r : ℤ) - 1)) =
      (χ.conductor : ℂ) ^ (r - 1) := by
    rw [show (r : ℤ) - 1 = ((r - 1 : ℕ) : ℤ) by omega, zpow_natCast, eq_ratCast]; push_cast; rfl
  rw [hpow]; congr 1
  let rep (a : ZMod χ.conductor) : ℕ := modRep χ.conductor a.val
  have hcast (a : ZMod χ.conductor) : (rep a : ZMod χ.conductor) = a := by
    rw [natCast_modRep_zmod, Int.cast_natCast, ZMod.natCast_zmod_val]
  refine Finset.sum_nbij' rep (fun j ↦ (j : ZMod χ.conductor))
    (fun _ _ ↦ Finset.mem_Icc.mpr (modRep_mem_Icc _)) (fun _ _ ↦ Finset.mem_univ _)
    (fun a _ ↦ hcast a)
    (fun j hj ↦ modRep_natCast_val_Icc (Finset.mem_Icc.mp hj).1 (Finset.mem_Icc.mp hj).2)
    (fun a _ ↦ ?_)
  have hrep : (if a = 0 then χ.conductor else a.val) = rep a := by
    dsimp only [rep]; rw [modRep_def, Int.cast_natCast, ZMod.natCast_zmod_val]
  rw [hcast, hrep, eq_ratCast]

private lemma inv_primitiveCharacter_congr {n : ℕ} [NeZero n] (χ : DirichletCharacter ℂ n)
    {α : Type*} (F : ∀ {f : ℕ} [NeZero f], DirichletCharacter ℂ f → α) :
    (have : NeZero χ⁻¹.conductor := ⟨χ⁻¹.conductor_ne_zero⟩; F χ⁻¹.primitiveCharacter) =
      (have : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩; F χ.primitiveCharacter⁻¹) := by
  have step : ∀ {f : ℕ} (_ : f = χ.conductor) (hf : NeZero f) (hd : f ∣ n)
      (ψ : DirichletCharacter ℂ f),
      DirichletCharacter.changeLevel hd ψ =
        DirichletCharacter.changeLevel χ.conductor_dvd_level χ.primitiveCharacter⁻¹ →
      @F f hf ψ = @F χ.conductor ⟨χ.conductor_ne_zero⟩ χ.primitiveCharacter⁻¹ := by
    rintro f rfl hf hd ψ hψ
    have hsub : hf = ⟨χ.conductor_ne_zero⟩ := Subsingleton.elim _ _; subst hsub
    exact congrArg (@F χ.conductor ⟨χ.conductor_ne_zero⟩)
      (DirichletCharacter.changeLevel_injective hd hψ)
  exact step χ.conductor_inv ⟨χ⁻¹.conductor_ne_zero⟩ χ⁻¹.conductor_dvd_level
    χ⁻¹.primitiveCharacter (by
      rw [DirichletCharacter.changeLevel_primitiveCharacter, map_inv,
        DirichletCharacter.changeLevel_primitiveCharacter])

/-- Compatibility of `charGeneralizedBernoulli` with character inversion:
$B_{(\overline{\chi})_f}^{(r)} = B_{\overline{\chi_f}}^{(r)}$. -/
theorem charGeneralizedBernoulli_inv {n : ℕ} [NeZero n] (χ : DirichletCharacter ℂ n) (r : ℕ) :
    charGeneralizedBernoulli χ⁻¹ r =
      (have : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
       χ.primitiveCharacter⁻¹.generalizedBernoulli r) :=
  inv_primitiveCharacter_congr χ (fun ψ ↦ ψ.generalizedBernoulli r)

/-- Evaluation of the primitive character of $\chi^{-1}$ at a natural number agrees with
$\chi_f^{-1}$ on $\mathbb{Z}/f_\chi\mathbb{Z}$. -/
theorem inv_primitiveCharacter_apply_natCast {n : ℕ} [NeZero n] (χ : DirichletCharacter ℂ n)
    (m : ℕ) :
    χ⁻¹.primitiveCharacter (m : ZMod χ⁻¹.conductor) =
      χ.primitiveCharacter⁻¹ (m : ZMod χ.conductor) :=
  inv_primitiveCharacter_congr χ (fun {f} _ ψ ↦ ψ (m : ZMod f))

private lemma inv_primitiveCharacter_inv_apply_natCast {n : ℕ} [NeZero n]
    (χ : DirichletCharacter ℂ n) (m : ℕ) :
    χ⁻¹.primitiveCharacter⁻¹ (m : ZMod χ⁻¹.conductor) =
      χ.primitiveCharacter (m : ZMod χ.conductor) := by
  simpa only [inv_inv] using inv_primitiveCharacter_congr χ (fun {f} _ ψ ↦ ψ⁻¹ (m : ZMod f))

/-! ### Character Coordinates of $\mathrm{ct}_1^{(r)}$ — Eq. `(6.14)` (`main.tex`:805–814) -/

private lemma charGaussSum_inv_eq_stdAddChar {n : ℕ} [NeZero n] (χ : DirichletCharacter ℂ n) :
    charGaussSum χ⁻¹ =
      (have : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
       χ.primitiveCharacter (-1) * gaussSum χ.primitiveCharacter⁻¹ ZMod.stdAddChar) := by
  have : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  rw [charGaussSum_def,
    inv_primitiveCharacter_congr χ (fun ψ ↦ gaussSum ψ (ZMod.stdAddChar.mulShift (-1)))]
  simpa only [inv_inv] using gaussSum_mulShift_of_isPrimitive ZMod.stdAddChar
    χ.primitiveCharacter_isPrimitive.inv (-1)

private lemma gaussSum_primitiveCharacter_mul_charGaussSum_inv {n : ℕ} [NeZero n]
    (χ : DirichletCharacter ℂ n) :
    (have : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
     gaussSum χ.primitiveCharacter ZMod.stdAddChar) * charGaussSum χ⁻¹ = (χ.conductor : ℂ) := by
  have : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  rw [charGaussSum_inv_eq_stdAddChar]
  have hprod := DirichletCharacter.gaussSum_mul_gaussSum_inv_eq_neg_one_mul_card_of_isPrimitive
    χ.primitiveCharacter_isPrimitive (ZMod.isPrimitive_stdAddChar χ.conductor)
  rw [ZMod.card] at hprod
  have hsq : χ.primitiveCharacter (-1) * χ.primitiveCharacter (-1) = 1 := by
    rw [← map_mul, neg_one_mul, neg_neg, map_one]
  linear_combination χ.primitiveCharacter (-1) * hprod + (χ.conductor : ℂ) * hsq

private lemma sum_units_mul_eq_sum_zmod {n : ℕ} [NeZero n] (ψ : DirichletCharacter ℂ n)
    (g : ZMod n → ℂ) :
    ∑ u : (ZMod n)ˣ, ψ (u : ZMod n) * g (u : ZMod n) = ∑ a : ZMod n, ψ a * g a := by
  classical
  symm
  have hnon : ∑ a ∈ Finset.univ.filter (fun a : ZMod n ↦ ¬ IsUnit a), ψ a * g a = 0 :=
    Finset.sum_eq_zero fun a ha ↦ by
      rw [MulChar.map_nonunit ψ (Finset.mem_filter.mp ha).2, zero_mul]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun a : ZMod n ↦ IsUnit a),
    hnon, add_zero]
  exact Finset.sum_bij (fun a ha ↦ (Finset.mem_filter.mp ha).2.unit) (fun _ _ ↦ Finset.mem_univ _)
    (fun a ha b hb hab ↦ by
      rw [← (Finset.mem_filter.mp ha).2.unit_spec, ← (Finset.mem_filter.mp hb).2.unit_spec, hab])
    (fun u _ ↦ ⟨(u : ZMod n), Finset.mem_filter.mpr ⟨Finset.mem_univ _, u.isUnit⟩, by ext; simp⟩)
    (fun _ _ ↦ by simp)

private lemma charCoord_cotangentNum_one_mul_gaussSum {n r : ℕ} [NeZero n] (hn : 3 ≤ n)
    (hr : 1 ≤ r) (χ : DirichletCharacter ℂ n) :
    charCoord χ ⟨cotangentNum n r 1,
        cotangentNum_mem_cycField hn hr (not_dvd_of_isCoprime hn isCoprime_one_left)⟩ *
      charGaussSum χ⁻¹ =
      ∑ u : (ZMod n)ˣ, χ⁻¹ (u : ZMod n) * cotangentNum n r ((u : ZMod n).val : ℤ) := by
  rw [charCoord_mul_charGaussSum_inv]
  refine Finset.sum_congr rfl fun u _ ↦ congrArg (χ⁻¹ (u : ZMod n) * ·) ?_
  rw [galAutUnit_eq_galAut,
    galAut_cotangentNum hn hr _ (not_dvd_of_isCoprime hn isCoprime_one_left), mul_one]

private lemma euler_prod_rewrite {n r f : ℕ} (ψ : DirichletCharacter ℂ f) :
    ∏ p ∈ n.primeFactors, (1 - ψ p * (p : ℂ) ^ (-(r : ℂ))) =
      ∏ p ∈ n.primeFactors, (1 - ψ (p : ZMod f) / (p : ℂ) ^ r) :=
  Finset.prod_congr rfl fun p _ ↦ by rw [Complex.cpow_neg, Complex.cpow_natCast, ← div_eq_mul_inv]

private lemma summable_one_div_natAbs_pow {r : ℕ} (hr : 2 ≤ r) :
    Summable (fun d : ℤ ↦ (1 : ℝ) / (d.natAbs : ℝ) ^ r) := by
  have h1 : Summable (fun k : ℕ ↦ (1 : ℝ) / (k : ℝ) ^ r) := by
    simpa [one_div] using Real.summable_nat_pow_inv.mpr (by omega : 1 < r)
  exact summable_int_iff_summable_nat_and_neg.mpr
    ⟨h1.congr fun _ ↦ rfl, h1.congr fun _ ↦ by simp⟩

private lemma tsum_char_zpow_neg_eq_two_mul_LFunction {m r : ℕ} [NeZero m] (hr : 2 ≤ r)
    {ψ : DirichletCharacter ℂ m} (hψ : ψ (-1) = (-1 : ℂ) ^ r) :
    (∑' d : ℤ, ψ (d : ZMod m) * (d : ℂ) ^ (-(r : ℤ))) = 2 * ψ.LFunction r := by
  let term (d : ℤ) : ℂ := ψ (d : ZMod m) * (d : ℂ) ^ (-(r : ℤ))
  have hsum : Summable term := by
    refine Summable.of_norm_bounded (summable_one_div_natAbs_pow hr) fun d ↦ ?_
    dsimp [term]; rw [norm_mul, zpow_neg, zpow_natCast, norm_inv, norm_pow, Complex.norm_intCast,
      Nat.cast_natAbs, Int.cast_abs, one_div]
    exact mul_le_of_le_one_left (by positivity) (ψ.norm_le_one _)
  have ⟨hpos, hneg⟩ := summable_int_iff_summable_nat_and_neg.mp hsum
  change ∑' d : ℤ, term d = _; rw [hpos.tsum_of_nat_of_neg hneg]
  have hzero : term 0 = 0 := by
    dsimp [term]; rw [Int.cast_zero, Int.cast_zero, zpow_neg, zpow_natCast,
      zero_pow (by omega : r ≠ 0), inv_zero, mul_zero]
  have hLS : ψ.LFunction r = L (ψ ·) r :=
    ψ.LFunction_eq_LSeries (by simp only [Complex.natCast_re]; exact_mod_cast (by omega : 1 < r))
  have hnat : (∑' k : ℕ, term k) = L (ψ ·) r := by
    refine tsum_congr fun k ↦ ?_; dsimp [term]
    rcases eq_or_ne k 0 with rfl | hk
    · simp [LSeries.term, zero_pow (by omega : r ≠ 0)]
    · rw [Int.cast_natCast, Int.cast_natCast, LSeries.term_of_ne_zero hk, zpow_neg, zpow_natCast,
        Complex.cpow_natCast, div_eq_mul_inv]
  have hneg_nat : (∑' k : ℕ, term (-(k : ℤ))) = L (ψ ·) r := by
    rw [← hnat]; refine tsum_congr fun k ↦ ?_; dsimp [term]
    rcases eq_or_ne k 0 with rfl | hk
    · simp
    · have hcast_z : (Int.cast (-(k : ℤ)) : ZMod m) = (-1 : ZMod m) * ((k : ℤ) : ZMod m) := by
        rw [Int.cast_neg, neg_one_mul]
      have hpow_neg : (Int.cast (-(k : ℤ)) : ℂ) ^ (-(r : ℤ)) =
          (-1 : ℂ) ^ r * ((k : ℤ) : ℂ) ^ (-(r : ℤ)) := by
        rw [Int.cast_neg, zpow_neg, zpow_natCast, zpow_neg, zpow_natCast, neg_eq_neg_one_mul,
          mul_pow, mul_inv, ← inv_pow, inv_neg, inv_one]
      have hsq : (-1 : ℂ) ^ r * (-1 : ℂ) ^ r = 1 := by rw [← mul_pow]; norm_num
      rw [hcast_z, map_mul, hψ, hpow_neg]
      linear_combination (ψ ((k : ℤ) : ZMod m) * ((k : ℤ) : ℂ) ^ (-(r : ℤ))) * hsq
  rw [hzero, sub_zero, hnat, hneg_nat, hLS, two_mul]

private lemma charCoord_cotangentNum_one_weight_one {n : ℕ} [NeZero n] (hn : 3 ≤ n)
    {χ : DirichletCharacter ℂ n} (hχ : χ ∈ parityChars n 1) :
    charCoord χ ⟨cotangentNum n 1 1,
        cotangentNum_mem_cycField hn le_rfl (not_dvd_of_isCoprime hn isCoprime_one_left)⟩ =
      (2 * (n : ℂ) / (χ.conductor : ℂ)) ^ 1 *
        (∏ p ∈ n.primeFactors,
          (1 - χ.primitiveCharacter⁻¹ (p : ZMod χ.conductor) / (p : ℂ) ^ 1)) *
        charGeneralizedBernoulli χ 1 / (1 : ℂ) := by
  have : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hfC : (χ.conductor : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr χ.conductor_ne_zero
  have hpiC : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hpar_inv : χ⁻¹ (-1) = (-1 : ℂ) ^ 1 :=
    mem_parityChars_iff.mp (inv_mem_parityChars_iff.mpr hχ)
  have hpar_prim : χ.primitiveCharacter (-1) = -1 := by
    simpa only [Int.cast_neg, Int.cast_one, mem_parityChars_iff.mp hχ, pow_one] using
      DirichletCharacter.primitiveCharacter_apply_of_isCoprime χ (isCoprime_neg_one n)
  have hodd_inv : χ⁻¹.Odd := by simpa [DirichletCharacter.Odd] using hpar_inv
  have hodd_prim_inv : χ.primitiveCharacter⁻¹.Odd := by
    rw [DirichletCharacter.Odd, MulChar.inv_apply_eq_inv', hpar_prim]; norm_num
  have hprim_ne_one : χ.primitiveCharacter ≠ 1 := fun h1 ↦ by
    have hneg1 : χ.primitiveCharacter (-1) = 1 := by rw [h1]; exact MulChar.one_apply isUnit_one.neg
    norm_num [hneg1] at hpar_prim
  have hchange_inv : χ⁻¹ =
      DirichletCharacter.changeLevel χ.conductor_dvd_level χ.primitiveCharacter⁻¹ := by
    conv_lhs => rw [← χ.changeLevel_primitiveCharacter]
    exact (map_inv (DirichletCharacter.changeLevel χ.conductor_dvd_level)
      χ.primitiveCharacter).symm
  have hsum_n : (∑ u : (ZMod n)ˣ, χ⁻¹ (u : ZMod n) * cotangentNum n 1 ((u : ZMod n).val : ℤ)) =
      2 * Complex.I * (n : ℂ) / (Real.pi : ℂ) * χ⁻¹.LFunction 1 := by
    have hu_eq (u : (ZMod n)ˣ) : cotangentNum n 1 ((u : ZMod n).val : ℤ) =
        Complex.I * Complex.cot ((Real.pi : ℂ) * (((u : ZMod n).val : ℂ) / (n : ℂ))) := by
      rw [cotangentNum_eq_complex (by omega)
        (not_dvd_of_isCoprime hn (ZMod.val_coe_unit_coprime u).isCoprime),
        pow_one, Nat.sub_self, iteratedDeriv_zero, Int.cast_natCast, mul_div_assoc]
    simp_rw [hu_eq]
    rw [sum_units_mul_eq_sum_zmod χ⁻¹
      (fun a : ZMod n ↦ Complex.I * Complex.cot ((Real.pi : ℂ) * ((a.val : ℂ) / (n : ℂ))))]
    have hL1 := DirichletCharacter.two_mul_LFunction_one_eq_sum_mul_cot χ⁻¹ hodd_inv
    calc ∑ a : ZMod n, χ⁻¹ a * (Complex.I * Complex.cot ((Real.pi : ℂ) * ((a.val : ℂ) / (n : ℂ))))
        = Complex.I * (n : ℂ) / (Real.pi : ℂ) *
            ∑ a : ZMod n, χ⁻¹ a / (n : ℂ) *
              ((Real.pi : ℂ) * Complex.cot ((Real.pi : ℂ) * ((a.val : ℂ) / (n : ℂ)))) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun a _ ↦ by field_simp [hnC, hpiC]
      _ = 2 * Complex.I * (n : ℂ) / (Real.pi : ℂ) * χ⁻¹.LFunction 1 := by rw [← hL1]; ring
  have hL_f : 2 * χ.primitiveCharacter⁻¹.LFunction 1 =
      2 * (Real.pi : ℂ) * Complex.I / (χ.conductor : ℂ) *
        gaussSum χ.primitiveCharacter⁻¹ ZMod.stdAddChar * charGeneralizedBernoulli χ 1 := by
    rw [DirichletCharacter.two_mul_LFunction_one_eq_sum_mul_cot χ.primitiveCharacter⁻¹
      hodd_prim_inv]
    have hcot := χ.primitiveCharacter_isPrimitive.sum_inv_mul_pi_mul_cot
      (dvd_refl χ.conductor) hprim_ne_one
    have hcot' : (∑ a : ZMod χ.conductor, χ.primitiveCharacter⁻¹ a / (χ.conductor : ℂ) *
          ((Real.pi : ℂ) *
            Complex.cot ((Real.pi : ℂ) * ((a.val : ℂ) / (χ.conductor : ℂ))))) =
        ((χ.conductor : ℂ))⁻¹ *
          ∑ j : ZMod χ.conductor, χ.primitiveCharacter⁻¹ (j.val : ZMod χ.conductor) *
            ((Real.pi : ℂ) *
              Complex.cot ((Real.pi : ℂ) * ((j.val : ℂ) / (χ.conductor : ℂ)))) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [ZMod.natCast_zmod_val, div_eq_mul_inv]; ring
    rw [hcot', hcot, charGeneralizedBernoulli_def]; field_simp [hfC]
  have hL_change : χ⁻¹.LFunction 1 = χ.primitiveCharacter⁻¹.LFunction 1 *
      ∏ p ∈ n.primeFactors,
        (1 - χ.primitiveCharacter⁻¹ (p : ZMod χ.conductor) / (p : ℂ) ^ 1) := by
    rw [hchange_inv, DirichletCharacter.LFunction_changeLevel χ.conductor_dvd_level
      χ.primitiveCharacter⁻¹ (.inl (inv_ne_one.mpr hprim_ne_one))]
    refine congrArg (_ * ·) (Finset.prod_congr rfl fun p _ ↦ ?_)
    rw [Complex.cpow_neg, Complex.cpow_one, pow_one, div_eq_mul_inv]
  have htau : charGaussSum χ⁻¹ = -gaussSum χ.primitiveCharacter⁻¹ ZMod.stdAddChar := by
    rw [charGaussSum_inv_eq_stdAddChar, hpar_prim, neg_one_mul]
  have hL_f' : χ.primitiveCharacter⁻¹.LFunction 1 =
      (Real.pi : ℂ) * Complex.I / (χ.conductor : ℂ) *
        gaussSum χ.primitiveCharacter⁻¹ ZMod.stdAddChar * charGeneralizedBernoulli χ 1 := by
    linear_combination (1 / 2 : ℂ) * hL_f
  have hmain := (charCoord_cotangentNum_one_mul_gaussSum hn le_rfl χ).trans hsum_n
  rw [hL_change] at hmain
  apply mul_right_cancel₀ (charGaussSum_ne_zero χ⁻¹)
  rw [hmain, htau, hL_f', pow_one, div_one]
  field_simp [hpiC, hfC]; ring_nf; simp only [Complex.I_sq]; ring

private lemma charCoord_cotangentNum_one_of_two_le {n r : ℕ} [NeZero n] (hn : 3 ≤ n) (hr2 : 2 ≤ r)
    {χ : DirichletCharacter ℂ n} (hχ : χ ∈ parityChars n r) :
    charCoord χ ⟨cotangentNum n r 1,
        cotangentNum_mem_cycField hn (by omega) (not_dvd_of_isCoprime hn isCoprime_one_left)⟩ =
      (2 * (n : ℂ) / (χ.conductor : ℂ)) ^ r *
        (∏ p ∈ n.primeFactors,
          (1 - χ.primitiveCharacter⁻¹ (p : ZMod χ.conductor) / (p : ℂ) ^ r)) *
        charGeneralizedBernoulli χ r / (r : ℂ) := by
  have : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  have hr : 1 ≤ r := by omega
  have hfC : (χ.conductor : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr χ.conductor_ne_zero
  have hpiC : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hrC : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hpar_inv : χ⁻¹ (-1) = (-1 : ℂ) ^ r :=
    mem_parityChars_iff.mp (inv_mem_parityChars_iff.mpr hχ)
  have hpar_prim : χ.primitiveCharacter (-1) = (-1 : ℂ) ^ r := by
    simpa only [Int.cast_neg, Int.cast_one, mem_parityChars_iff.mp hχ] using
      DirichletCharacter.primitiveCharacter_apply_of_isCoprime χ (isCoprime_neg_one n)
  have hpar_prim_inv : χ.primitiveCharacter⁻¹ (-1) = (-1 : ℂ) ^ r := by
    rw [MulChar.inv_apply_eq_inv', hpar_prim, ← inv_pow, inv_neg, inv_one]
  have hchange_inv : χ⁻¹ =
      DirichletCharacter.changeLevel χ.conductor_dvd_level χ.primitiveCharacter⁻¹ := by
    conv_lhs => rw [← χ.changeLevel_primitiveCharacter]
    exact (map_inv (DirichletCharacter.changeLevel χ.conductor_dvd_level)
      χ.primitiveCharacter).symm
  let K : ℂ := Complex.I ^ r * (-1 : ℂ) ^ (r - 1) * ((r - 1)! : ℂ) * ((n : ℂ) / (Real.pi : ℂ)) ^ r
  let P : ℂ := ∏ p ∈ n.primeFactors,
    (1 - χ.primitiveCharacter⁻¹ (p : ZMod χ.conductor) / (p : ℂ) ^ r)
  have hsum_r : (∑ u : (ZMod n)ˣ, χ⁻¹ (u : ZMod n) * cotangentNum n r ((u : ZMod n).val : ℤ)) =
      K * ∑' m : ℤ, χ⁻¹ (m : ZMod n) * (m : ℂ) ^ (-(r : ℤ)) := by
    have hu_eq (u : (ZMod n)ˣ) : cotangentNum n r ((u : ZMod n).val : ℤ) =
        K * ∑' m : ℤ, if (m : ZMod n) = (u : ZMod n) then (m : ℂ) ^ (-(r : ℤ)) else 0 := by
      have hndvd := not_dvd_of_isCoprime hn (ZMod.val_coe_unit_coprime u).isCoprime
      rw [cotangentNum_eq_complex (by omega) hndvd,
        Complex.iteratedDeriv_cot_pi_mul_div_eq_tsum (by omega : 1 ≤ r - 1) (by omega) hndvd,
        Nat.sub_add_cancel hr, ← mul_assoc, ← mul_assoc, ← mul_assoc]
      congr 1; refine tsum_congr fun m ↦ ?_
      have hiff : (m ≡ ((u : ZMod n).val : ℤ) [ZMOD n]) ↔ ((m : ZMod n) = (u : ZMod n)) := by
        rw [← ZMod.intCast_eq_intCast_iff, Int.cast_natCast, ZMod.natCast_zmod_val]
      simp only [hiff, one_div, zpow_neg, zpow_natCast]
    simp_rw [hu_eq, mul_left_comm (χ⁻¹ _), ← Finset.mul_sum]; congr 1
    have hsumm (u : (ZMod n)ˣ) : Summable (fun m : ℤ ↦
        χ⁻¹ (u : ZMod n) * (if (m : ZMod n) = (u : ZMod n) then (m : ℂ) ^ (-(r : ℤ)) else 0)) := by
      refine Summable.of_norm_bounded (summable_one_div_natAbs_pow hr2) fun m ↦ ?_
      rw [norm_mul]; split_ifs
      · rw [zpow_neg, zpow_natCast, norm_inv, norm_pow, Complex.norm_intCast,
          Nat.cast_natAbs, Int.cast_abs, one_div]
        exact mul_le_of_le_one_left (by positivity) (χ⁻¹.norm_le_one _)
      · rw [norm_zero, mul_zero]; positivity
    simp_rw [show ∀ u : (ZMod n)ˣ, χ⁻¹ (u : ZMod n) *
        (∑' m : ℤ, if (m : ZMod n) = (u : ZMod n) then (m : ℂ) ^ (-(r : ℤ)) else 0) =
        ∑' m : ℤ, χ⁻¹ (u : ZMod n) *
          (if (m : ZMod n) = (u : ZMod n) then (m : ℂ) ^ (-(r : ℤ)) else 0) from
      fun _ ↦ tsum_mul_left.symm]
    rw [← Summable.tsum_finsetSum fun u _ ↦ hsumm u]; refine tsum_congr fun m ↦ ?_
    by_cases hm : IsUnit (m : ZMod n)
    · rw [Finset.sum_eq_single hm.unit (fun u _ hu ↦ by
          split_ifs with heq
          · exact absurd (Units.ext (hm.unit_spec.symm.trans heq)) hu.symm
          · exact mul_zero _)
        (fun h ↦ absurd (Finset.mem_univ hm.unit) h)]; simp
    · rw [MulChar.map_nonunit χ⁻¹ hm, zero_mul]; refine Finset.sum_eq_zero fun u _ ↦ ?_
      split_ifs with heq
      · exact absurd (heq ▸ u.isUnit) hm
      · exact mul_zero _
  have htsum_rel : (∑' m : ℤ, χ⁻¹ (m : ZMod n) * (m : ℂ) ^ (-(r : ℤ))) =
      P * ∑' m : ℤ, χ.primitiveCharacter⁻¹ (m : ZMod χ.conductor) * (m : ℂ) ^ (-(r : ℤ)) := by
    dsimp [P]
    rw [tsum_char_zpow_neg_eq_two_mul_LFunction hr2 hpar_inv,
      tsum_char_zpow_neg_eq_two_mul_LFunction hr2 hpar_prim_inv, hchange_inv,
      DirichletCharacter.LFunction_changeLevel χ.conductor_dvd_level χ.primitiveCharacter⁻¹
        (.inr (by exact_mod_cast (by omega : r ≠ 1))), euler_prod_rewrite]; ring
  have hbern := DirichletCharacter.gaussSum_mul_tsum_inv_pow_eq_generalizedBernoulli
    χ.primitiveCharacter χ.primitiveCharacter_isPrimitive hr2
  have hcoord := (charCoord_cotangentNum_one_mul_gaussSum hn hr χ).trans hsum_r
  rw [htsum_rel] at hcoord
  have hmul_g := congrArg (gaussSum χ.primitiveCharacter ZMod.stdAddChar * ·) hcoord
  rw [mul_left_comm (gaussSum χ.primitiveCharacter ZMod.stdAddChar) (charCoord χ _),
    gaussSum_primitiveCharacter_mul_charGaussSum_inv] at hmul_g
  have hrhs_g : gaussSum χ.primitiveCharacter ZMod.stdAddChar *
      (K * (P * ∑' m : ℤ, χ.primitiveCharacter⁻¹ (m : ZMod χ.conductor) * (m : ℂ) ^ (-(r : ℤ)))) =
      K * P * (-(2 * (Real.pi : ℂ) * Complex.I) ^ r /
        ((r ! : ℂ) * (χ.conductor : ℂ) ^ (r - 1)) * charGeneralizedBernoulli χ r) := by
    rw [charGeneralizedBernoulli_def]; linear_combination (K * P) * hbern
  rw [hrhs_g] at hmul_g
  have hsign_i : Complex.I ^ r * (-1 : ℂ) ^ (r - 1) * -(2 * (Real.pi : ℂ) * Complex.I) ^ r =
      (2 : ℂ) ^ r * (Real.pi : ℂ) ^ r := by
    have hneg_pow : (-1 : ℂ) ^ (r - 1) * (-1 : ℂ) = (-1 : ℂ) ^ r := by
      conv_rhs => rw [← Nat.sub_add_cancel hr, pow_succ]
    have hI_pow : Complex.I ^ r * Complex.I ^ r = (-1 : ℂ) ^ r := by
      rw [← mul_pow, Complex.I_mul_I]
    have hsq : (-1 : ℂ) ^ r * (-1 : ℂ) ^ r = 1 := by rw [← mul_pow]; norm_num
    calc Complex.I ^ r * (-1 : ℂ) ^ (r - 1) * -(2 * (Real.pi : ℂ) * Complex.I) ^ r
        = ((-1 : ℂ) ^ (r - 1) * (-1 : ℂ)) * (Complex.I ^ r * Complex.I ^ r) *
            ((2 : ℂ) ^ r * (Real.pi : ℂ) ^ r) := by rw [mul_pow, mul_pow]; ring
      _ = (2 : ℂ) ^ r * (Real.pi : ℂ) ^ r := by rw [hneg_pow, hI_pow, hsq, one_mul]
  have hfac : (r ! : ℂ) = (r : ℂ) * ((r - 1)! : ℂ) := by
    conv_lhs => rw [← Nat.sub_add_cancel hr, Nat.factorial_succ]
    rw [Nat.sub_add_cancel hr]; push_cast; rfl
  have hpow_f : (χ.conductor : ℂ) ^ r = (χ.conductor : ℂ) ^ (r - 1) * (χ.conductor : ℂ) := by
    conv_lhs => rw [← Nat.sub_add_cancel hr, pow_succ]
  have hfac_ne : ((r - 1)! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hpi_pow_ne : (Real.pi : ℂ) ^ r ≠ 0 := pow_ne_zero _ hpiC
  have hf_pow_ne : (χ.conductor : ℂ) ^ (r - 1) ≠ 0 := pow_ne_zero _ hfC
  apply mul_right_cancel₀ hfC
  rw [hmul_g]; dsimp [K]; change _ = (2 * (n : ℂ) / (χ.conductor : ℂ)) ^ r * P *
    charGeneralizedBernoulli χ r / (r : ℂ) * (χ.conductor : ℂ)
  rw [div_pow, mul_pow, div_pow, hfac, hpow_f]
  field_simp [hpi_pow_ne, hf_pow_ne, hfC, hrC, hfac_ne]
  linear_combination (n : ℂ) ^ r * P * charGeneralizedBernoulli χ r * hsign_i

/-- For $n \ge 3$, $r \ge 1$, and $\chi \in \mathcal{X}^{(r)}$,
$y(\chi \mid \mathrm{ct}_1^{(r)}) =
(2n / f_\chi)^r \prod_{p \mid n} (1 - \overline{\chi}_f(p) / p^r)\,B_{\chi_f}^{(r)} / r$. -/
theorem charCoord_cotangentNum_one_of_mem_parityChars {n r : ℕ} [NeZero n] (hn : 3 ≤ n)
    (hr : 1 ≤ r) {χ : DirichletCharacter ℂ n} (hχ : χ ∈ parityChars n r) :
    charCoord χ ⟨cotangentNum n r 1,
        cotangentNum_mem_cycField hn hr (not_dvd_of_isCoprime hn isCoprime_one_left)⟩ =
      (2 * (n : ℂ) / (χ.conductor : ℂ)) ^ r *
        (∏ p ∈ n.primeFactors,
          (1 - χ.primitiveCharacter⁻¹ (p : ZMod χ.conductor) / (p : ℂ) ^ r)) *
        charGeneralizedBernoulli χ r / (r : ℂ) := by
  rcases eq_or_ne r 1 with rfl | hr1
  · rw [Nat.cast_one]; exact charCoord_cotangentNum_one_weight_one hn hχ
  · exact charCoord_cotangentNum_one_of_two_le hn (by omega) hχ

/-- Piecewise character-coordinate formula for $\mathrm{ct}_1^{(r)}$ over all Dirichlet characters
$\chi \bmod n$ ($n \ge 3$, $r \ge 1$). -/
theorem charCoord_cotangentNum_one {n r : ℕ} [NeZero n] (hn : 3 ≤ n) (hr : 1 ≤ r)
    (χ : DirichletCharacter ℂ n) :
    charCoord χ ⟨cotangentNum n r 1,
        cotangentNum_mem_cycField hn hr (not_dvd_of_isCoprime hn isCoprime_one_left)⟩ =
      if χ ∈ parityChars n r then
        (2 * (n : ℂ) / (χ.conductor : ℂ)) ^ r *
          (∏ p ∈ n.primeFactors,
            (1 - χ.primitiveCharacter⁻¹ (p : ZMod χ.conductor) / (p : ℂ) ^ r)) *
          charGeneralizedBernoulli χ r / (r : ℂ)
      else 0 := by
  split_ifs with hχ
  · exact charCoord_cotangentNum_one_of_mem_parityChars hn hr hχ
  · exact charCoord_eq_zero_of_not_mem_parityChars
      (star_cotangentNum hn hr (not_dvd_of_isCoprime hn isCoprime_one_left)) hχ

/-! ### Explicit Nonvanishing Guards for Euler Factors and $B_{\chi_f}^{(r)}$ -/

/-- Every Euler factor $1 - \psi(p) / p^r$ at a prime divisor $p \mid n$ with $r \ge 1$ is
nonzero. -/
theorem eulerFactor_ne_zero {n m r p : ℕ} (hp : p ∈ n.primeFactors) (hr : 1 ≤ r)
    (ψ : DirichletCharacter ℂ m) :
    1 - ψ (p : ZMod m) / (p : ℂ) ^ r ≠ 0 := by
  have hpr : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpr.two_le
  have hpow2 : (2 : ℝ) ≤ (p : ℝ) ^ r := calc
    (2 : ℝ) = (2 : ℝ) ^ 1 := (pow_one 2).symm
    _ ≤ (2 : ℝ) ^ r := pow_right_mono₀ (by norm_num) hr
    _ ≤ (p : ℝ) ^ r := pow_le_pow_left₀ (by norm_num) hp2 r
  have hnorm : ‖ψ (p : ZMod m) / (p : ℂ) ^ r‖ < 1 := by
    rw [norm_div, norm_pow, Complex.norm_natCast]
    calc ‖ψ (p : ZMod m)‖ / (p : ℝ) ^ r
        ≤ 1 / (p : ℝ) ^ r := by gcongr; exact ψ.norm_le_one _
      _ ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hpow2
      _ < 1 := by norm_num
  intro h0
  have heq : ψ (p : ZMod m) / (p : ℂ) ^ r = 1 := (sub_eq_zero.mp h0).symm
  rw [heq, norm_one] at hnorm; exact lt_irrefl 1 hnorm

/-- Nonvanishing of $B_{\chi_f}^{(r)}$ for every $\chi \in \mathcal{X}^{(r)}$ ($n \ge 3$,
$r \ge 1$). -/
theorem charGeneralizedBernoulli_ne_zero {n r : ℕ} [NeZero n] (hn : 3 ≤ n) (hr : 1 ≤ r)
    {χ : DirichletCharacter ℂ n} (hχ : χ ∈ parityChars n r) :
    charGeneralizedBernoulli χ r ≠ 0 := by
  have hne := charCoord_cotangentNum_one_ne_zero hn hr hχ
  rw [charCoord_cotangentNum_one_of_mem_parityChars hn hr hχ] at hne
  exact fun h0 ↦ hne (by rw [h0, mul_zero, zero_div])

/-- Nonvanishing of $B_{\overline{\chi}_f}^{(r)}$ for every $\chi \in \mathcal{X}^{(r)}$ ($n \ge 3$,
$r \ge 1$). -/
theorem charGeneralizedBernoulli_inv_ne_zero {n r : ℕ} [NeZero n] (hn : 3 ≤ n) (hr : 1 ≤ r)
    {χ : DirichletCharacter ℂ n} (hχ : χ ∈ parityChars n r) :
    charGeneralizedBernoulli χ⁻¹ r ≠ 0 :=
  charGeneralizedBernoulli_ne_zero hn hr (inv_mem_parityChars_iff.mpr hχ)

/-! ### Theorem 2 (`\label{t2}`, `main.tex`:823–831) -/

/-- For all integers $n \ge 3$ and $r \ge 1$,
$\widehat{\mathrm{ct}}_1^{(r)} = (-1)^r \frac{2^{2-r} r}{\varphi(n) n^r}
\sum_{\chi \in \mathcal{X}^{(r)}} f_\chi^{r-1} \prod_{p \mid n} (1 - \chi_f(p) / p^r)^{-1}
\frac{\tau(\overline{\chi}_f)}{B_{\overline{\chi}_f}^{(r)}}$. -/
theorem invCotangentNum_one_eq_sum_parityChars {n r : ℕ} [NeZero n] (hn : 3 ≤ n) (hr : 1 ≤ r) :
    invCotangentNum n r 1 =
      (-1 : ℂ) ^ r * ((2 : ℂ) ^ (2 - (r : ℤ)) * (r : ℂ) / ((n.totient : ℂ) * (n : ℂ) ^ r)) *
        ∑ χ ∈ parityChars n r,
          (χ.conductor : ℂ) ^ (r - 1) *
            (∏ p ∈ n.primeFactors,
              (1 - χ.primitiveCharacter (p : ZMod χ.conductor) / (p : ℂ) ^ r)⁻¹) *
            (charGaussSum χ⁻¹ / charGeneralizedBernoulli χ⁻¹ r) := by
  let ctHat1 : cycField n := ⟨invCotangentNum n r 1,
    invCotangentNum_mem_cycField hn hr isCoprime_one_left⟩
  have hrec := reconstruction_formula ctHat1
  change invCotangentNum n r 1 = _ at hrec
  rw [hrec, ← Finset.sum_subset (Finset.subset_univ (parityChars n r)) fun χ _ hχ ↦ by
    rw [charCoord_eq_zero_of_not_mem_parityChars
      (star_invCotangentNum hn hr isCoprime_one_left) hχ, zero_mul]]
  have h2zpow : (2 : ℂ) ^ (2 - (r : ℤ)) = 4 / (2 : ℂ) ^ r := by
    rw [zpow_sub₀ (two_ne_zero' ℂ), show (2 : ℂ) ^ (2 : ℤ) = 4 by norm_num, zpow_natCast]
  rw [h2zpow, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun χ hχ ↦ ?_
  have hfC : (χ.conductor : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr χ.conductor_ne_zero
  have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hrC : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have htotC : (n.totient : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr (by omega)).ne'
  have h612 := charCoord_invCotangentNum_one_eq hn hr hχ
  have h614 := charCoord_cotangentNum_one_of_mem_parityChars hn hr (inv_mem_parityChars_iff.mpr hχ)
  have hprod_eq : (∏ p ∈ n.primeFactors,
        (1 - χ⁻¹.primitiveCharacter⁻¹ (p : ZMod χ⁻¹.conductor) / (p : ℂ) ^ r)) =
      ∏ p ∈ n.primeFactors, (1 - χ.primitiveCharacter (p : ZMod χ.conductor) / (p : ℂ) ^ r) :=
    Finset.prod_congr rfl fun p _ ↦ by rw [inv_primitiveCharacter_inv_apply_natCast]
  rw [hprod_eq, χ.conductor_inv] at h614
  change (n.totient : ℂ)⁻¹ * (charCoord χ ctHat1 * charGaussSum χ⁻¹) = _
  rw [h612, h614]
  have hpow_f : (χ.conductor : ℂ) ^ r = (χ.conductor : ℂ) ^ (r - 1) * (χ.conductor : ℂ) := by
    conv_lhs => rw [← Nat.sub_add_cancel hr, pow_succ]
  rw [div_pow, mul_pow, hpow_f, Finset.prod_inv_distrib]
  have hP_ne : (∏ p ∈ n.primeFactors,
      (1 - χ.primitiveCharacter (p : ZMod χ.conductor) / (p : ℂ) ^ r)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun p hp ↦ eulerFactor_ne_zero hp hr χ.primitiveCharacter
  field_simp [htotC, hfC, pow_ne_zero r (two_ne_zero' ℂ), pow_ne_zero r hnC,
    pow_ne_zero (r - 1) hfC, hrC, charGeneralizedBernoulli_inv_ne_zero hn hr hχ, hP_ne]

/-! ### Section 6 Remark 1 (`main.tex`:854–859) — Prime Modulus and Odd Weight -/

/-- For a prime $p$ and odd $r$, every Dirichlet character $\chi \in \mathcal{X}^{(r)}$ modulo $p$
has conductor $p$ and is primitive. -/
theorem conductor_eq_of_prime_of_odd {p r : ℕ} [NeZero p] (hp : p.Prime) (hr : Odd r)
    {χ : DirichletCharacter ℂ p} (hχ : χ ∈ parityChars p r) :
    χ.conductor = p ∧ χ.IsPrimitive := by
  have hpar : χ (-1) = -1 := by rw [mem_parityChars_iff.mp hχ, Odd.neg_one_pow hr]
  have hne1 : χ ≠ 1 := fun h1 ↦ by
    rw [h1, MulChar.one_apply isUnit_one.neg] at hpar; norm_num at hpar
  rcases hp.eq_one_or_self_of_dvd χ.conductor χ.conductor_dvd_level with hf1 | hfp
  · exfalso
    have : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
    have hprim1 : χ.primitiveCharacter = 1 :=
      (χ.primitiveCharacter_isPrimitive.eq_one_iff).mpr hf1
    exact hne1 (by rw [← χ.changeLevel_primitiveCharacter, hprim1, map_one])
  · exact ⟨hfp, hfp⟩

/-- For an odd prime $p \ge 3$ and odd $r$,
$\widehat{\mathrm{ct}}_1^{(r)} = -\frac{2^{2-r} r}{(p - 1) p}
\sum_{\chi \in \mathcal{X}^{(r)}} \frac{\tau(\chi_f)}{B_{\chi_f}^{(r)}}$. -/
theorem invCotangentNum_one_prime_odd {p r : ℕ} [NeZero p] (hp : p.Prime) (hp3 : 3 ≤ p)
    (hr : Odd r) :
    invCotangentNum p r 1 =
      -((2 : ℂ) ^ (2 - (r : ℤ)) * (r : ℂ) / (((p - 1 : ℕ) : ℂ) * (p : ℂ))) *
        ∑ χ ∈ parityChars p r, charGaussSum χ / charGeneralizedBernoulli χ r := by
  have hr1 : 1 ≤ r := by obtain ⟨k, rfl⟩ := hr; omega
  rw [invCotangentNum_one_eq_sum_parityChars hp3 hr1, Odd.neg_one_pow hr, Nat.totient_prime hp]
  have hpC : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hp1C : ((p - 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsum_simp : (∑ χ ∈ parityChars p r,
        (χ.conductor : ℂ) ^ (r - 1) *
          (∏ q ∈ p.primeFactors,
            (1 - χ.primitiveCharacter (q : ZMod χ.conductor) / (q : ℂ) ^ r)⁻¹) *
          (charGaussSum χ⁻¹ / charGeneralizedBernoulli χ⁻¹ r)) =
      (p : ℂ) ^ (r - 1) *
        ∑ χ ∈ parityChars p r, charGaussSum χ⁻¹ / charGeneralizedBernoulli χ⁻¹ r := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun χ hχ ↦ ?_
    have hf : χ.conductor = p := (conductor_eq_of_prime_of_odd hp hr hχ).1
    have hprod1 : (∏ q ∈ p.primeFactors,
        (1 - χ.primitiveCharacter (q : ZMod χ.conductor) / (q : ℂ) ^ r)⁻¹) = 1 := by
      rw [hp.primeFactors, Finset.prod_singleton]
      have hnu : ¬ IsUnit (p : ZMod χ.conductor) := by
        rw [hf, ZMod.natCast_self]
        have : Nontrivial (ZMod p) := ZMod.nontrivial_iff.mpr (by omega)
        exact not_isUnit_zero
      rw [MulChar.map_nonunit χ.primitiveCharacter hnu, zero_div, sub_zero, inv_one]
    rw [hprod1, hf, mul_one]
  have hreindex : (∑ χ ∈ parityChars p r, charGaussSum χ⁻¹ / charGeneralizedBernoulli χ⁻¹ r) =
      ∑ χ ∈ parityChars p r, charGaussSum χ / charGeneralizedBernoulli χ r :=
    Finset.sum_bij (fun χ _ ↦ χ⁻¹) (fun _ hχ ↦ inv_mem_parityChars_iff.mpr hχ)
      (fun _ _ _ _ h ↦ inv_injective h)
      (fun χ hχ ↦ ⟨χ⁻¹, inv_mem_parityChars_iff.mpr hχ, inv_inv χ⟩) (fun _ _ ↦ rfl)
  rw [hsum_simp, hreindex]
  have hpow_p : (p : ℂ) ^ r = (p : ℂ) ^ (r - 1) * (p : ℂ) := by
    conv_lhs => rw [← Nat.sub_add_cancel hr1, pow_succ]
  rw [hpow_p]; field_simp [hpC, hp1C, pow_ne_zero (r - 1) hpC]

/-- For every odd prime $p \ge 3$ and odd $r \ge 3$, $\widehat{\mathrm{ct}}_1^{(r)}$ differs from
the unscaled prime-modulus sum $-\frac{2^{2-r}}{(p - 1) p} \sum_{\chi \in \mathcal{X}^{(r)}}
\frac{\tau(\chi_f)}{B_{\chi_f}^{(r)}}$ omitting the factor $r$. -/
theorem invCotangentNum_one_prime_odd_ne_paper_formula {p r : ℕ} [NeZero p] (hp : p.Prime)
    (hp3 : 3 ≤ p) (hr : Odd r) (hr3 : 3 ≤ r) :
    invCotangentNum p r 1 ≠
      -((2 : ℂ) ^ (2 - (r : ℤ)) / (((p - 1 : ℕ) : ℂ) * (p : ℂ))) *
        ∑ χ ∈ parityChars p r, charGaussSum χ / charGeneralizedBernoulli χ r := by
  have hct_ne : invCotangentNum p r 1 ≠ 0 := by
    simpa using (linearIndependent_invCotangentNum hp3 (by omega : 1 ≤ r)).ne_zero
      (⟨1, one_mem_halfResidues hp3⟩ : halfResidues p)
  have htrue := invCotangentNum_one_prime_odd hp hp3 hr
  intro hfalse
  let R : ℂ := -((2 : ℂ) ^ (2 - (r : ℤ)) / (((p - 1 : ℕ) : ℂ) * (p : ℂ))) *
    ∑ χ ∈ parityChars p r, charGaussSum χ / charGeneralizedBernoulli χ r
  have hscale : invCotangentNum p r 1 = (r : ℂ) * R := by rw [htrue]; dsimp [R]; ring
  have hzero : ((r : ℂ) - 1) * R = 0 := by linear_combination hfalse - hscale
  have hr_sub_ne : (r : ℂ) - 1 ≠ 0 := fun h ↦ by
    have : r = 1 := by exact_mod_cast (sub_eq_zero.mp h)
    omega
  exact hct_ne (by rw [hscale, (mul_eq_zero.mp hzero).resolve_left hr_sub_ne, mul_zero])

/-- Concrete instance at $p = 5$, $r = 3$ satisfying $5$ prime, $3 \le 5$, $3$ odd, the scaled
formula with factor $3$, and disproving the unscaled sum omitting the factor $3$. -/
theorem invCotangentNum_one_prime_odd_paper_counterexample :
    Nat.Prime 5 ∧ 3 ≤ 5 ∧ Odd 3 ∧
      invCotangentNum 5 3 1 =
        -((2 : ℂ) ^ (2 - (3 : ℤ)) * (3 : ℂ) / (((5 - 1 : ℕ) : ℂ) * (5 : ℂ))) *
          ∑ χ ∈ parityChars 5 3, charGaussSum χ / charGeneralizedBernoulli χ 3 ∧
      invCotangentNum 5 3 1 ≠
        -((2 : ℂ) ^ (2 - (3 : ℤ)) / (((5 - 1 : ℕ) : ℂ) * (5 : ℂ))) *
          ∑ χ ∈ parityChars 5 3, charGaussSum χ / charGeneralizedBernoulli χ 3 := by
  have hp5 : Nat.Prime 5 := by decide
  have hp3 : 3 ≤ 5 := by omega
  have hr3 : Odd 3 := ⟨1, rfl⟩
  exact ⟨hp5, hp3, hr3, invCotangentNum_one_prime_odd hp5 hp3 hr3,
    invCotangentNum_one_prime_odd_ne_paper_formula hp5 hp3 hr3 le_rfl⟩

end Papers.arxiv_2503_01349
