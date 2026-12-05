module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rusiru Gambheera, Daniel Vallières,
   "Iwasawa theory for branched $\mathbb{Z}_{p}$-towers of finite graphs and Ihara zeta and
   $L$-functions", arXiv:2508.07373, https://arxiv.org/abs/2508.07373v1. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.RingTheory.Iwasawa.PowerSeriesInvariants
public import Mathlib.Data.Nat.Totient
public import Mathlib.NumberTheory.Padics.Complex
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
public import Mathlib.RingTheory.PowerSeries.Evaluation
public import Mathlib.RingTheory.PowerSeries.Trunc
public import TauCeti.NumberTheory.Padics.Complex.Basic

import Mathlib.Analysis.Normed.Group.Ultra
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import TauCeti.Analysis.Normed.Field.RootsOfUnity
import TauCeti.NumberTheory.Padics.PadicIntegers

/-!
# The $p$-adic Valuation and Power Series Evaluation at $p$-Power Roots of Unity

Formalizes Section 2.5 of Gambheera and Vallières (`arXiv:2508.07373v1`) under standard Lean
axioms, constructing the normalized additive valuation `ord_p : ℂ_[p] → WithTop ℝ`, asymptotic
valuation formulas for polynomial evaluations at `p^n`, convergent evaluation of integral power
series `P ∈ ℤ_[p]⟦T⟧` at `ζ - 1` for `p`-power roots of unity `ζ ∈ ℂ_[p]`, and asymptotic
cyclotomic valuation-sum formulas in terms of the Iwasawa invariants `μ(P)` and `λ(P)`.

## Main declarations

* `padicOrd`, `padicOrd_zero`, `padicOrd_of_ne_zero`, `padicOrd_eq_top_iff`,
  `padicOrd_eq_coe_iff`, `padicOrd_mul`, `padicOrd_pow`, `padicOrd_prod`, `padicOrd_p`,
  `min_le_padicOrd_add`, `padicOrd_add_of_lt`, `padicOrd_sub_one_of_isPrimitiveRoot`: additive
  `p`-adic valuation on `ℂ_[p]` normalized by `ord_p(p) = 1` and its valuation on `ζ - 1` for
  primitive `p^j`-th roots of unity (`j ≥ 1`).
* `useful_r_t_padicComplex`, `useful_r_t`: asymptotic valuation `ord_p(P(p^n)) = λ n + ord_p(a_λ)`
  for nonzero polynomials over `ℂ_[p]` and `PadicAlgCl p`.
* `mem_padicComplexInt_of_pow_eq_one`, `isTopologicallyNilpotent_sub_one_of_pow`,
  `evalPadicSeries`, `evalPadicSeriesHom`, `evalAtRootSubOne`, `hasSum_evalAtRootSubOne`,
  `tendsto_trunc_evalAtRootSubOne`: convergent evaluation of `P ∈ ℤ_[p]⟦T⟧` at `ζ - 1` when
  `ζ ^ (p ^ n) = 1`.
* `padicOrd_evalAtRootSubOne_of_totient_gt_lambda`: single-root valuation formula
  `ord_p(P(ζ - 1)) = μ(P) + λ(P) / φ(p^j)` when `1 ≤ j` and `λ(P) < φ(p^j)`.
* `useful_p_s_from`, `useful_p_s`: sharp repaired asymptotic formulas for sums of
  `ord_p(P(ζ - 1))` over `p`-power roots of unity.
* `useful_p_s_counterexample_X`, `useful_p_s_counterexample_cyclotomic`: counterexamples to the
  unguarded statement of Lemma 2.13 when `P(ζ - 1) = 0` at `j = 0` or `j = 1`.

## Source correspondence

* Section 2.5: `padicOrd`, `padicOrd_sub_one_of_isPrimitiveRoot`,
  `evalPadicSeries`, `evalAtRootSubOne`.
* Lemma 2.12: `useful_r_t_padicComplex`, `useful_r_t`.
* Equation `(2.13)`:
  `padicOrd_evalAtRootSubOne_of_totient_gt_lambda`.
* Lemma 2.13: `useful_p_s_from`, `useful_p_s`, together with
  `useful_p_s_counterexample_X` and `useful_p_s_counterexample_cyclotomic`.

## Formalization Notes

In `arXiv:2508.07373v1`, Lemma 2.13 states that for every nonzero
`P(T) ∈ ℤ_p⟦T⟧` there exists `ν ∈ ℤ` such that for sufficiently large `n`,
`∑_{j=0}^n ∑_{ord(ζ) = p^j} ord_p(P(ζ - 1)) = μ(P) p^n + λ(P) n + ν`. While `(2.13)` ensures
`P(ζ - 1) ≠ 0` whenever `j ≥ 1` and `λ(P) < φ(p^j)`, finitely many low-level roots (`j = 0`, i.e.
`ζ = 1`, or `1 ≤ j` with `φ(p^j) ≤ λ(P)`) can satisfy `P(ζ - 1) = 0` (`ord_p(0) = ∞`), as shown
by `P(T) = T` (`useful_p_s_counterexample_X`) and `P(T) = Φ_p(1 + T)`
(`useful_p_s_counterexample_cyclotomic`). Adding the nonvanishing hypothesis `P(ζ - 1) ≠ 0` on
the summed levels yields the sharp repaired statements `useful_p_s_from` (starting at any
`j₀ ≥ 1`) and `useful_p_s` (starting at `j = 0`), with `ν ∈ ℤ` proved via cyclotomic resultant
integrality (`sum_padicOrd_primitiveRoots_eq_int`).
-/

public section

namespace Papers.arxiv_2508_07373

noncomputable section

open Finset

private lemma natTrailingDegree_map_eq_of_injective {R S : Type*} [Semiring R] [Semiring S]
    {P : Polynomial R} {ι : R →+* S} (hinj : Function.Injective ι) :
    (P.map ι).natTrailingDegree = P.natTrailingDegree := by
  by_cases hP : P = 0
  · subst hP; simp
  have hPm : P.map ι ≠ 0 :=
    fun hm ↦ hP <| Polynomial.map_injective ι hinj (hm.trans (Polynomial.map_zero ι).symm)
  refine le_antisymm ?_ ?_
  · refine Polynomial.natTrailingDegree_le_of_ne_zero ?_; rw [Polynomial.coeff_map]
    exact fun hc ↦ Polynomial.coeff_natTrailingDegree_ne_zero.mpr hP
      (hinj (hc.trans (map_zero _).symm))
  · refine Polynomial.le_natTrailingDegree hPm fun m hm ↦ ?_
    rw [Polynomial.coeff_map, Polynomial.coeff_eq_zero_of_lt_natTrailingDegree hm, map_zero]

private lemma finset_sum_eq_top_of_mem {ι : Type*} (s : Finset ι) (f : ι → WithTop ℝ)
    {i : ι} (hi : i ∈ s) (htop : f i = ⊤) : ∑ x ∈ s, f x = ⊤ := by
  classical
  rw [← Finset.add_sum_erase s f hi, htop, WithTop.top_add]

/-! ### The $p$-adic Valuation and Power Series Evaluation -/

section PadicValuation

variable (p : ℕ) [Fact p.Prime]

/-- The `p`-adic additive valuation `ord_p : ℂ_[p] → WithTop ℝ`, normalized by `ord_p(p) = 1`. -/
def padicOrd (x : ℂ_[p]) : WithTop ℝ := by
  classical
  exact if x = 0 then ⊤ else ↑(-Real.log ‖x‖ / Real.log p)

/-- The additive valuation `padicOrd p` sends `0` to `⊤`. -/
@[simp]
theorem padicOrd_zero : padicOrd p 0 = ⊤ := by
  unfold padicOrd
  split_ifs with h
  · rfl
  · exact absurd rfl h

/-- Explicit log-norm formula `ord_p(x) = -log ‖x‖ / log p` for nonzero `x : ℂ_[p]`. -/
theorem padicOrd_of_ne_zero {x : ℂ_[p]} (hx : x ≠ 0) :
    padicOrd p x = ↑(-Real.log ‖x‖ / Real.log p) := by
  unfold padicOrd
  split_ifs with h
  · exact absurd h hx
  · rfl

/-- `padicOrd p x = ⊤` if and only if `x = 0`. -/
@[simp]
theorem padicOrd_eq_top_iff {x : ℂ_[p]} : padicOrd p x = ⊤ ↔ x = 0 := by
  by_cases h : x = 0
  · subst h; simp
  · rw [padicOrd_of_ne_zero p h]
    exact ⟨fun ht ↦ absurd ht WithTop.coe_ne_top, fun hx ↦ absurd hx h⟩

/-- Characterization of finite valuation `padicOrd p x = r` via `‖x‖ = p ^ (-r)`. -/
theorem padicOrd_eq_coe_iff {x : ℂ_[p]} {r : ℝ} :
    padicOrd p x = ↑r ↔ x ≠ 0 ∧ ‖x‖ = (p : ℝ) ^ (-r) := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hlogp : 0 < Real.log p := Real.log_pos hp1
  by_cases hx : x = 0
  · subst hx; simp [WithTop.coe_ne_top.symm]
  · rw [padicOrd_of_ne_zero p hx, WithTop.coe_eq_coe, div_eq_iff hlogp.ne',
      neg_eq_iff_eq_neg, ← neg_mul, ← Real.log_rpow (zero_lt_one.trans hp1),
      Real.log_injOn_pos.eq_iff (Set.mem_Ioi.mpr (norm_pos_iff.mpr hx))
        (Set.mem_Ioi.mpr (Real.rpow_pos_of_pos (zero_lt_one.trans hp1) (-r)))]
    exact ⟨fun h ↦ ⟨hx, h⟩, fun h ↦ h.2⟩

/-- Order reversal between `padicOrd p` and the `p`-adic norm on `ℂ_[p]`. -/
theorem padicOrd_le_iff_norm_le {x y : ℂ_[p]} : padicOrd p x ≤ padicOrd p y ↔ ‖y‖ ≤ ‖x‖ := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hlogp : 0 < Real.log p := Real.log_pos hp1
  by_cases hx : x = 0
  · subst hx; simp
  by_cases hy : y = 0
  · subst hy; simp
  rw [padicOrd_of_ne_zero p hx, padicOrd_of_ne_zero p hy, WithTop.coe_le_coe,
    div_le_div_iff_of_pos_right hlogp, neg_le_neg_iff,
    Real.log_le_log_iff (norm_pos_iff.mpr hy) (norm_pos_iff.mpr hx)]

/-- Strict order reversal between `padicOrd p` and the `p`-adic norm on `ℂ_[p]`. -/
theorem padicOrd_lt_iff_norm_lt {x y : ℂ_[p]} : padicOrd p x < padicOrd p y ↔ ‖y‖ < ‖x‖ := by
  simpa only [not_le] using (padicOrd_le_iff_norm_le p (x := y) (y := x)).not

/-- The additive valuation of `1` in `ℂ_[p]` is `0`. -/
@[simp]
theorem padicOrd_one : padicOrd p 1 = 0 := by
  rw [← WithTop.coe_zero, padicOrd_eq_coe_iff]; exact ⟨one_ne_zero, by simp⟩

/-- Negation preserves `padicOrd p`. -/
@[simp]
theorem padicOrd_neg (x : ℂ_[p]) : padicOrd p (-x) = padicOrd p x := by
  by_cases hx : x = 0
  · subst hx; simp
  · rw [padicOrd_of_ne_zero p hx, padicOrd_of_ne_zero p (neg_ne_zero.mpr hx), norm_neg]

/-- Additivity of `padicOrd p` on products `ord_p(x * y) = ord_p(x) + ord_p(y)`. -/
theorem padicOrd_mul (x y : ℂ_[p]) : padicOrd p (x * y) = padicOrd p x + padicOrd p y := by
  by_cases hx : x = 0
  · subst hx; simp
  by_cases hy : y = 0
  · subst hy; simp
  rw [padicOrd_of_ne_zero p (mul_ne_zero hx hy), padicOrd_of_ne_zero p hx,
    padicOrd_of_ne_zero p hy, ← WithTop.coe_add, WithTop.coe_eq_coe, norm_mul,
    Real.log_mul (norm_ne_zero_iff.mpr hx) (norm_ne_zero_iff.mpr hy)]
  ring

/-- Valuation of powers `ord_p(x ^ n) = n • ord_p(x)`. -/
theorem padicOrd_pow (x : ℂ_[p]) (n : ℕ) : padicOrd p (x ^ n) = n • padicOrd p x := by
  induction n with | zero => simp | succ n ih => rw [pow_succ, padicOrd_mul, ih, succ_nsmul]

/-- Valuation of finite products `ord_p(∏ i ∈ s, f i) = ∑ i ∈ s, ord_p(f i)`. -/
theorem padicOrd_prod {ι : Type*} (s : Finset ι) (f : ι → ℂ_[p]) :
    padicOrd p (∏ i ∈ s, f i) = ∑ i ∈ s, padicOrd p (f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert i s hi ih => rw [Finset.prod_insert hi, Finset.sum_insert hi, padicOrd_mul, ih]

/-- Normalization `ord_p(p) = 1` in `ℂ_[p]`. -/
@[simp]
theorem padicOrd_p : padicOrd p (p : ℂ_[p]) = 1 := by
  rw [← WithTop.coe_one, padicOrd_eq_coe_iff]
  exact ⟨Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero, by simp [Real.rpow_neg_one]⟩

/-- Compatibility of `padicOrd p` with `Padic.valuation` on nonzero elements of `ℚ_[p]`. -/
theorem padicOrd_ratPadic_of_ne_zero {x : ℚ_[p]} (hx : x ≠ 0) :
    padicOrd p (algebraMap ℚ_[p] ℂ_[p] x) = ↑(x.valuation : ℝ) := by
  rw [padicOrd_eq_coe_iff]
  refine ⟨by simpa using hx, ?_⟩
  rw [norm_algebraMap', Padic.norm_eq_zpow_neg_valuation hx, ← Real.rpow_intCast, Int.cast_neg]

/-- Compatibility of `padicOrd p` with `PadicInt.valuation` along `integralCoefficientMap p`. -/
theorem padicOrd_integralCoefficientMap_of_ne_zero {x : ℤ_[p]} (hx : x ≠ 0) :
    padicOrd p ((PadicComplex.integralCoefficientMap p x : 𝓞_ℂ_[p]) : ℂ_[p]) =
      ↑(x.valuation : ℝ) := by
  rw [PadicComplex.integralCoefficientMap_coe,
    padicOrd_ratPadic_of_ne_zero p (PadicInt.coe_ne_zero.mpr hx), PadicInt.valuation_coe,
    Int.cast_natCast]

/-- Compatibility of `padicOrd p` with `padicValNat p` on nonzero natural numbers. -/
theorem padicOrd_natCast_of_ne_zero {n : ℕ} (hn : n ≠ 0) :
    padicOrd p (n : ℂ_[p]) = ↑(padicValNat p n : ℝ) := by
  have hmap : (n : ℂ_[p]) = algebraMap ℚ_[p] ℂ_[p] (n : ℚ_[p]) := (map_natCast _ n).symm
  rw [hmap, padicOrd_ratPadic_of_ne_zero p (Nat.cast_ne_zero.mpr hn), Padic.valuation_natCast,
    Nat.padicValNat_def, Int.cast_natCast]

/-- Compatibility of `padicOrd p` with `padicValInt p` on nonzero integers. -/
theorem padicOrd_intCast_of_ne_zero {z : ℤ} (hz : z ≠ 0) :
    padicOrd p (z : ℂ_[p]) = ↑(padicValInt p z : ℝ) := by
  have hmap : (z : ℂ_[p]) = algebraMap ℚ_[p] ℂ_[p] (z : ℚ_[p]) := (map_intCast _ z).symm
  rw [hmap, padicOrd_ratPadic_of_ne_zero p (Int.cast_ne_zero.mpr hz), Padic.valuation_intCast,
    Int.cast_natCast]

/-- Ultrametric inequality `min(ord_p x, ord_p y) ≤ ord_p(x + y)` on `ℂ_[p]`. -/
theorem min_le_padicOrd_add (x y : ℂ_[p]) :
    min (padicOrd p x) (padicOrd p y) ≤ padicOrd p (x + y) := by
  rcases le_total (padicOrd p x) (padicOrd p y) with h | h
  · rw [min_eq_left h, padicOrd_le_iff_norm_le]
    exact (PadicComplex.isNonarchimedean p x y).trans
      (max_le le_rfl ((padicOrd_le_iff_norm_le p).mp h))
  · rw [min_eq_right h, padicOrd_le_iff_norm_le]
    exact (PadicComplex.isNonarchimedean p x y).trans
      (max_le ((padicOrd_le_iff_norm_le p).mp h) le_rfl)

/-- Strict ultrametric equality `ord_p(x + y) = ord_p(x)` whenever `ord_p(x) < ord_p(y)`. -/
theorem padicOrd_add_of_lt {x y : ℂ_[p]} (h : padicOrd p x < padicOrd p y) :
    padicOrd p (x + y) = padicOrd p x := by
  have hnorm : ‖y‖ < ‖x‖ := (padicOrd_lt_iff_norm_lt p).mp h
  have hne : x + y ≠ 0 := fun h0 ↦ by
    have heq := eq_neg_of_add_eq_zero_left h0; rw [heq, norm_neg] at hnorm; exact hnorm.false
  have hadd : ‖x + y‖ = ‖x‖ := by
    rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hnorm.ne', max_eq_left hnorm.le]
  have hx : x ≠ 0 := norm_pos_iff.mp ((norm_nonneg y).trans_lt hnorm)
  rw [padicOrd_of_ne_zero p hne, padicOrd_of_ne_zero p hx, hadd]

private theorem padicOrd_sum_eq_of_lt {ι : Type*} (s : Finset ι) (f : ι → ℂ_[p])
    {i₀ : ι} (hi₀ : i₀ ∈ s) (hlt : ∀ i ∈ s, i ≠ i₀ → padicOrd p (f i₀) < padicOrd p (f i)) :
    padicOrd p (∑ i ∈ s, f i) = padicOrd p (f i₀) := by
  classical
  by_cases h0 : f i₀ = 0
  · have hs : s = {i₀} := by
      ext i; refine ⟨fun hi ↦ ?_, fun hi ↦ by simpa [Finset.mem_singleton.mp hi] using hi₀⟩
      by_contra hne
      have ht := hlt i hi (by simpa [Finset.mem_singleton] using hne)
      rw [h0, padicOrd_zero] at ht; exact not_top_lt ht
    subst hs; simp
  · rw [← Finset.add_sum_erase s f hi₀]
    refine padicOrd_add_of_lt p ?_; rw [padicOrd_lt_iff_norm_lt]
    rcases (s.erase i₀).eq_empty_or_nonempty with hemp | hne
    · rw [hemp, Finset.sum_empty, norm_zero]; exact norm_pos_iff.mpr h0
    · obtain ⟨j, hj, hle⟩ := IsUltrametricDist.exists_norm_finsetSum_le_of_nonempty hne f
      exact hle.trans_lt ((padicOrd_lt_iff_norm_lt p).mp
        (hlt j (Finset.mem_of_mem_erase hj) (Finset.ne_of_mem_erase hj)))

/-- For any `j ≥ 1` and primitive `p^j`-th root of unity `ζ ∈ ℂ_[p]`,
`ord_p(ζ - 1) = 1 / φ(p^j)`. -/
theorem padicOrd_sub_one_of_isPrimitiveRoot {j : ℕ} (hj : 1 ≤ j) {ζ : ℂ_[p]}
    (hζ : IsPrimitiveRoot ζ (p ^ j)) :
    padicOrd p (ζ - 1) = ↑(1 / (Nat.totient (p ^ j) : ℝ)) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hj
  have : NeZero (p ^ (k + 1)) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  have hne : ζ - 1 ≠ 0 := sub_ne_zero.mpr (hζ.ne_one (one_lt_pow₀ (Fact.out : p.Prime).one_lt
    (Nat.succ_ne_zero k)))
  have hpow : ‖ζ - 1‖ ^ (p ^ (k + 1)).totient = (p : ℝ)⁻¹ := by
    rw [hζ.norm_sub_one_pow_totient, Polynomial.eval_one_cyclotomic_prime_pow, PadicComplex.norm_p]
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hlogp : Real.log p ≠ 0 := (Real.log_pos hp1).ne'
  have htot : ((p ^ (k + 1)).totient : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr (pow_pos (Fact.out : p.Prime).pos _)).ne'
  have hlog := congrArg Real.log hpow
  rw [Real.log_pow, Real.log_inv] at hlog
  rw [padicOrd_of_ne_zero p hne, WithTop.coe_eq_coe]
  field_simp [hlogp, htot]; linarith

/-- For any nonzero polynomial `P` over `ℂ_[p]` with trailing degree `λ`, the evaluation
`P(p^n)` is nonzero and satisfies `ord_p(P(p^n)) = λ n + ord_p(a_λ)` for all sufficiently large
`n`. -/
theorem useful_r_t_padicComplex {P : Polynomial ℂ_[p]} (hP : P ≠ 0) :
    ∃ N₀ : ℕ, ∀ n ≥ N₀, P.eval ((p : ℂ_[p]) ^ n) ≠ 0 ∧
      padicOrd p (P.eval ((p : ℂ_[p]) ^ n)) =
        ↑((P.natTrailingDegree : ℝ) * (n : ℝ)) + padicOrd p (P.coeff P.natTrailingDegree) := by
  classical
  set t := P.natTrailingDegree
  have hat : P.coeff t ≠ 0 := Polynomial.coeff_natTrailingDegree_ne_zero.mpr hP
  let r (j : ℕ) : ℝ := -Real.log ‖P.coeff j‖ / Real.log p
  have hr_eq {j : ℕ} (hj : P.coeff j ≠ 0) : padicOrd p (P.coeff j) = ↑(r j) :=
    padicOrd_of_ne_zero p hj
  let S := Finset.Ioc t P.natDegree
  obtain ⟨N₀, hN₀⟩ : ∃ N₀ : ℕ, ∀ j ∈ S, P.coeff j ≠ 0 → r t - r j < (N₀ : ℝ) := by
    by_cases hS : S.Nonempty
    · obtain ⟨N₀, hN₀⟩ := exists_nat_gt (S.sup' hS fun j ↦ r t - r j)
      exact ⟨N₀, fun j hj _ ↦ (Finset.le_sup' (fun j ↦ r t - r j) hj).trans_lt hN₀⟩
    · exact ⟨0, fun j hj _ ↦ absurd ⟨j, hj⟩ hS⟩
  refine ⟨N₀, fun n hn ↦ ?_⟩
  have hsub : Finset.Icc t P.natDegree ⊆ Finset.range (P.natDegree + 1) :=
    fun j hj ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Icc.mp hj).2)
  have heval : P.eval ((p : ℂ_[p]) ^ n) =
      ∑ j ∈ Finset.Icc t P.natDegree, P.coeff j * ((p : ℂ_[p]) ^ n) ^ j := by
    rw [Polynomial.eval_eq_sum_range, ← Finset.sum_subset hsub]
    intro j hj hjnot
    rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hjnot
    rcases hjnot with hlt | hgt
    · rw [Polynomial.coeff_eq_zero_of_lt_natTrailingDegree hlt, zero_mul]
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt, zero_mul]
  have htmem : t ∈ Finset.Icc t P.natDegree :=
    Finset.mem_Icc.mpr ⟨le_rfl, P.natTrailingDegree_le_natDegree⟩
  have hterm (j : ℕ) (hj : P.coeff j ≠ 0) :
      padicOrd p (P.coeff j * ((p : ℂ_[p]) ^ n) ^ j) = ↑(r j + (j : ℝ) * (n : ℝ)) := by
    rw [padicOrd_mul, padicOrd_pow, padicOrd_pow, padicOrd_p, hr_eq hj, ← WithTop.coe_one,
      ← WithTop.coe_nsmul, ← WithTop.coe_nsmul, ← WithTop.coe_add, nsmul_one, nsmul_eq_mul]
  have hsum : padicOrd p (P.eval ((p : ℂ_[p]) ^ n)) =
      padicOrd p (P.coeff t * ((p : ℂ_[p]) ^ n) ^ t) := by
    rw [heval]
    refine padicOrd_sum_eq_of_lt p (Finset.Icc t P.natDegree) _ htmem fun j hj hne ↦ ?_
    have hjS : j ∈ S := Finset.mem_Ioc.mpr ⟨lt_of_le_of_ne (Finset.mem_Icc.mp hj).1 hne.symm,
      (Finset.mem_Icc.mp hj).2⟩
    by_cases hj0 : P.coeff j = 0
    · rw [hj0, zero_mul, padicOrd_zero, hterm t hat]; exact WithTop.coe_lt_top _
    · rw [hterm t hat, hterm j hj0, WithTop.coe_lt_coe]
      have hdiff : (1 : ℝ) ≤ (j : ℝ) - (t : ℝ) := by
        have hle : ((1 + t : ℕ) : ℝ) ≤ (j : ℝ) := by
          have hjt : t + 1 ≤ j := (Finset.mem_Ioc.mp hjS).1
          exact_mod_cast (by omega : 1 + t ≤ j)
        push_cast at hle; linarith
      have hn' : r t - r j < (n : ℝ) := (hN₀ j hjS hj0).trans_le (Nat.cast_le.mpr hn)
      nlinarith
  have hpow : padicOrd p (P.coeff t * ((p : ℂ_[p]) ^ n) ^ t) =
      ↑((t : ℝ) * (n : ℝ)) + padicOrd p (P.coeff t) := by
    rw [hterm t hat, hr_eq hat, ← WithTop.coe_add, add_comm]
  have htop : padicOrd p (P.eval ((p : ℂ_[p]) ^ n)) ≠ ⊤ := by
    rw [hsum, hpow, hr_eq hat, ← WithTop.coe_add]; exact WithTop.coe_ne_top
  exact ⟨(padicOrd_eq_top_iff p).not.mp htop, hsum.trans hpow⟩

/-- For any nonzero polynomial `P` over the algebraic closure `PadicAlgCl p` with trailing degree
`λ`, the evaluation `P(p^n)` is nonzero and satisfies `ord_p(P(p^n)) = λ n + ord_p(a_λ)` for all
sufficiently large `n`. -/
theorem useful_r_t {P : Polynomial (PadicAlgCl p)} (hP : P ≠ 0) :
    ∃ N₀ : ℕ, ∀ n ≥ N₀, P.eval ((p : PadicAlgCl p) ^ n) ≠ 0 ∧
      padicOrd p (algebraMap (PadicAlgCl p) ℂ_[p] (P.eval ((p : PadicAlgCl p) ^ n))) =
        ↑((P.natTrailingDegree : ℝ) * (n : ℝ)) +
          padicOrd p (algebraMap (PadicAlgCl p) ℂ_[p] (P.coeff P.natTrailingDegree)) := by
  let ι : PadicAlgCl p →+* ℂ_[p] := algebraMap (PadicAlgCl p) ℂ_[p]
  have hinj : Function.Injective ι := UniformSpace.Completion.coe_injective (PadicAlgCl p)
  have hPmap : P.map ι ≠ 0 :=
    fun hm ↦ hP <| Polynomial.map_injective ι hinj (hm.trans (Polynomial.map_zero ι).symm)
  obtain ⟨N₀, hN₀⟩ := useful_r_t_padicComplex p hPmap
  have htd : (P.map ι).natTrailingDegree = P.natTrailingDegree :=
    natTrailingDegree_map_eq_of_injective hinj
  refine ⟨N₀, fun n hn ↦ ?_⟩
  obtain ⟨hne, hval⟩ := hN₀ n hn
  have hev : ι (P.eval ((p : PadicAlgCl p) ^ n)) = (P.map ι).eval ((p : ℂ_[p]) ^ n) := by
    rw [Polynomial.eval_map, show ((p : ℂ_[p]) ^ n) = ι ((p : PadicAlgCl p) ^ n) by simp,
      Polynomial.eval₂_at_apply]
  exact ⟨fun hz ↦ hne (by rw [← hev, hz, map_zero]),
    by rw [hev, hval, htd, Polynomial.coeff_map]⟩

/-- Any `p`-power root of unity `ζ ∈ ℂ_[p]` lies in the valuation ring `𝓞_ℂ_[p]`. -/
theorem mem_padicComplexInt_of_pow_eq_one {ζ : ℂ_[p]} (h : ∃ n : ℕ, ζ ^ p ^ n = 1) :
    ζ ∈ 𝓞_ℂ_[p] := by
  obtain ⟨n, hn⟩ := h
  have hfin : IsOfFinOrder ζ :=
    isOfFinOrder_iff_pow_eq_one.mpr ⟨p ^ n, pow_pos (Fact.out : p.Prime).pos _, hn⟩
  rw [PadicComplexInt, Valuation.mem_valuationSubring_iff, ← NNReal.coe_le_coe,
    PadicComplex.valuation_coe, hfin.norm_eq_one]; norm_num

/-- If `z ∈ 𝓞_ℂ_[p]` satisfies `z ^ (p ^ n) = 1`, then `z - 1` is topologically nilpotent in
`𝓞_ℂ_[p]`. -/
theorem isTopologicallyNilpotent_sub_one_of_pow {z : 𝓞_ℂ_[p]} {n : ℕ} (hz : z ^ p ^ n = 1) :
    IsTopologicallyNilpotent (z - 1) := by
  have hsub (k : ℕ) : (IsLocalRing.residue 𝓞_ℂ_[p] (z - 1)) ^ (p ^ k) =
      (IsLocalRing.residue 𝓞_ℂ_[p] z) ^ (p ^ k) - 1 := by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, pow_mul, ih, sub_pow_char, one_pow, ← pow_mul, ← pow_succ]
  have hres : IsLocalRing.residue 𝓞_ℂ_[p] (z - 1) = 0 := by
    apply eq_zero_of_pow_eq_zero (n := p ^ n)
    rw [hsub n, ← map_pow, hz, map_one, sub_self]
  have hv := (Valuation.mem_maximalIdeal_iff ℂ_[p] (PadicComplex.valued p).v).1
    ((IsLocalRing.residue_eq_zero_iff (z - 1)).1 hres)
  have hn : ‖((z - 1 : 𝓞_ℂ_[p]) : ℂ_[p])‖ < 1 := by
    rw [← PadicComplex.valuation_coe]; exact_mod_cast hv
  exact tendsto_subtype_rng.mpr (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hn)

/-- Evaluation of an integral power series `P ∈ ℤ_[p]⟦T⟧` at `z ∈ 𝓞_ℂ_[p]`, coerced to `ℂ_[p]`. -/
@[expose] def evalPadicSeries (P : PowerSeries ℤ_[p]) (z : 𝓞_ℂ_[p]) : ℂ_[p] :=
  ((PowerSeries.eval₂ (PadicComplex.integralCoefficientMap p) z P : 𝓞_ℂ_[p]) : ℂ_[p])

/-- Definitional expansion of `evalPadicSeries p P z`. -/
theorem evalPadicSeries_def (P : PowerSeries ℤ_[p]) (z : 𝓞_ℂ_[p]) :
    evalPadicSeries p P z =
      ((PowerSeries.eval₂ (PadicComplex.integralCoefficientMap p) z P : 𝓞_ℂ_[p]) : ℂ_[p]) :=
  rfl

/-- Ring homomorphism `ℤ_[p]⟦T⟧ →+* ℂ_[p]` evaluating power series at a topologically nilpotent
element `z ∈ 𝓞_ℂ_[p]`. -/
def evalPadicSeriesHom (z : 𝓞_ℂ_[p]) (hz : IsTopologicallyNilpotent z) :
    PowerSeries ℤ_[p] →+* ℂ_[p] :=
  (Subring.subtype _).comp
    (PowerSeries.eval₂Hom (PadicComplex.continuous_integralCoefficientMap p) hz)

/-- Pointwise evaluation of `evalPadicSeriesHom p z hz` at `P` equals `evalPadicSeries p P z`. -/
@[simp]
theorem evalPadicSeriesHom_apply (z : 𝓞_ℂ_[p]) (hz : IsTopologicallyNilpotent z)
    (P : PowerSeries ℤ_[p]) :
    evalPadicSeriesHom p z hz P = evalPadicSeries p P z := by
  simp [evalPadicSeriesHom, evalPadicSeries, PowerSeries.coe_eval₂Hom]

/-- Underlying function of `evalPadicSeriesHom p z hz` equals `evalPadicSeries p · z`. -/
theorem coe_evalPadicSeriesHom (z : 𝓞_ℂ_[p]) (hz : IsTopologicallyNilpotent z) :
    ⇑(evalPadicSeriesHom p z hz) = fun P ↦ evalPadicSeries p P z :=
  funext (evalPadicSeriesHom_apply p z hz)

/-- Evaluation `P(ζ - 1) ∈ ℂ_[p]` of `P ∈ ℤ_[p]⟦T⟧` when `ζ ^ (p ^ n) = 1` for some `n : ℕ`
(defaulting to `0` outside `p`-power roots of unity). -/
def evalAtRootSubOne (P : PowerSeries ℤ_[p]) (ζ : ℂ_[p]) : ℂ_[p] := by
  classical
  exact if h : ∃ n : ℕ, ζ ^ p ^ n = 1 then
    evalPadicSeries p P (⟨ζ, mem_padicComplexInt_of_pow_eq_one p h⟩ - 1) else 0

/-- When `ζ ^ (p ^ n) = 1`, `evalAtRootSubOne p P ζ` agrees with the continuous ring homomorphism
`evalPadicSeriesHom` at `ζ - 1`. -/
theorem evalAtRootSubOne_eq_evalPadicSeriesHom {n : ℕ} {ζ : ℂ_[p]} (hζ : ζ ^ p ^ n = 1)
    (P : PowerSeries ℤ_[p]) :
    evalAtRootSubOne p P ζ =
      evalPadicSeriesHom p (⟨ζ, mem_padicComplexInt_of_pow_eq_one p ⟨n, hζ⟩⟩ - 1)
        (isTopologicallyNilpotent_sub_one_of_pow p (n := n)
          (Subtype.ext (by simpa using hζ))) P := by
  unfold evalAtRootSubOne
  split_ifs with h
  · rw [evalPadicSeriesHom_apply]
  · exact absurd ⟨n, hζ⟩ h

/-- Multiplicativity `(P * Q)(ζ - 1) = P(ζ - 1) * Q(ζ - 1)` for `p`-power roots of unity `ζ`. -/
theorem evalAtRootSubOne_mul {n : ℕ} {ζ : ℂ_[p]} (hζ : ζ ^ p ^ n = 1)
    (P Q : PowerSeries ℤ_[p]) :
    evalAtRootSubOne p (P * Q) ζ = evalAtRootSubOne p P ζ * evalAtRootSubOne p Q ζ := by
  simp only [evalAtRootSubOne_eq_evalPadicSeriesHom p hζ, map_mul]

/-- Evaluation of `1 ∈ ℤ_[p]⟦T⟧` at `ζ - 1` equals `1` when `ζ ^ (p ^ n) = 1`. -/
theorem evalAtRootSubOne_one {n : ℕ} {ζ : ℂ_[p]} (hζ : ζ ^ p ^ n = 1) :
    evalAtRootSubOne p 1 ζ = 1 := by
  simp only [evalAtRootSubOne_eq_evalPadicSeriesHom p hζ, map_one]

/-- Evaluation of a constant power series `PowerSeries.C a` at `ζ - 1` when `ζ ^ (p ^ n) = 1`. -/
theorem evalAtRootSubOne_C {n : ℕ} {ζ : ℂ_[p]} (hζ : ζ ^ p ^ n = 1) (a : ℤ_[p]) :
    evalAtRootSubOne p (PowerSeries.C a) ζ = (PadicComplex.integralCoefficientMap p a : ℂ_[p]) := by
  rw [evalAtRootSubOne_eq_evalPadicSeriesHom p hζ, evalPadicSeriesHom_apply, evalPadicSeries_def,
    PowerSeries.eval₂_C]

/-- Evaluation of the indeterminate `PowerSeries.X` at `ζ - 1` equals `ζ - 1` when
`ζ ^ (p ^ n) = 1`. -/
theorem evalAtRootSubOne_X {n : ℕ} {ζ : ℂ_[p]} (hζ : ζ ^ p ^ n = 1) :
    evalAtRootSubOne p PowerSeries.X ζ = ζ - 1 := by
  rw [evalAtRootSubOne_eq_evalPadicSeriesHom p hζ, evalPadicSeriesHom_apply, evalPadicSeries_def,
    PowerSeries.eval₂_X]; rfl

/-- Evaluation of a polynomial `(f : PowerSeries ℤ_[p])` at `ζ - 1` agrees with polynomial
evaluation `f.eval₂` at `ζ - 1`. -/
theorem evalAtRootSubOne_coe_polynomial {n : ℕ} {ζ : ℂ_[p]} (hζ : ζ ^ p ^ n = 1)
    (f : Polynomial ℤ_[p]) :
    evalAtRootSubOne p (f : PowerSeries ℤ_[p]) ζ =
      f.eval₂ ((Subring.subtype _).comp (PadicComplex.integralCoefficientMap p)) (ζ - 1) := by
  rw [evalAtRootSubOne_eq_evalPadicSeriesHom p hζ, evalPadicSeriesHom_apply, evalPadicSeries_def,
    PowerSeries.eval₂_coe]
  change (Subring.subtype (𝓞_ℂ_[p]).toSubring)
    (Polynomial.eval₂ (PadicComplex.integralCoefficientMap p)
      ((⟨ζ, mem_padicComplexInt_of_pow_eq_one p ⟨n, hζ⟩⟩ : 𝓞_ℂ_[p]) - 1) f) = _
  rw [Polynomial.hom_eval₂]; rfl

/-- Evaluating `P ∈ ℤ_[p]⟦T⟧` at `ζ = 1` returns its constant coefficient `P(0)` in `ℂ_[p]`. -/
@[simp]
theorem evalAtRootSubOne_at_one (P : PowerSeries ℤ_[p]) :
    evalAtRootSubOne p P 1 =
      (PadicComplex.integralCoefficientMap p (PowerSeries.constantCoeff P) : ℂ_[p]) := by
  have h1 : (1 : ℂ_[p]) ^ p ^ 0 = 1 := by simp
  rw [evalAtRootSubOne_eq_evalPadicSeriesHom p h1, evalPadicSeriesHom_apply, evalPadicSeries_def]
  have h0 : (⟨(1 : ℂ_[p]), mem_padicComplexInt_of_pow_eq_one p ⟨0, h1⟩⟩ - 1 : 𝓞_ℂ_[p]) = 0 :=
    Subtype.ext (sub_self 1)
  rw [h0]
  have hz0 : IsTopologicallyNilpotent (0 : 𝓞_ℂ_[p]) := by
    simpa [h0] using isTopologicallyNilpotent_sub_one_of_pow p
      (z := ⟨1, mem_padicComplexInt_of_pow_eq_one p ⟨0, h1⟩⟩) (n := 0) (Subtype.ext (by simp))
  have hhas := PowerSeries.hasSum_eval₂ (PadicComplex.continuous_integralCoefficientMap p) hz0 P
  have heq : (fun d : ℕ ↦
      PadicComplex.integralCoefficientMap p (PowerSeries.coeff d P) * (0 : 𝓞_ℂ_[p]) ^ d) =
      fun d : ℕ ↦
        if d = 0 then PadicComplex.integralCoefficientMap p (PowerSeries.constantCoeff P)
        else 0 := by ext d; cases d <;> simp
  rw [heq] at hhas
  exact congrArg Subtype.val (hhas.unique (hasSum_ite_eq 0 _))

/-- Summability of `∑_{k ≥ 0} a_k (ζ - 1)^k` to `evalAtRootSubOne p P ζ` in `ℂ_[p]` when
`ζ ^ (p ^ n) = 1`. -/
theorem hasSum_evalAtRootSubOne {n : ℕ} {ζ : ℂ_[p]} (hζ : ζ ^ p ^ n = 1)
    (P : PowerSeries ℤ_[p]) :
    HasSum (fun k : ℕ ↦
      (PadicComplex.integralCoefficientMap p (PowerSeries.coeff k P) : ℂ_[p]) * (ζ - 1) ^ k)
      (evalAtRootSubOne p P ζ) := by
  rw [evalAtRootSubOne_eq_evalPadicSeriesHom p hζ, evalPadicSeriesHom_apply, evalPadicSeries_def]
  have hz : IsTopologicallyNilpotent
      (⟨ζ, mem_padicComplexInt_of_pow_eq_one p ⟨n, hζ⟩⟩ - 1 : 𝓞_ℂ_[p]) :=
    isTopologicallyNilpotent_sub_one_of_pow p (n := n) (Subtype.ext (by simpa using hζ))
  simpa [Function.comp_def] using
    (PowerSeries.hasSum_eval₂ (PadicComplex.continuous_integralCoefficientMap p) hz P).map
      ((PadicComplexInt p).subtype.toAddMonoidHom) continuous_subtype_val

/-- Partial-sum polynomial truncations `(P.trunc N)(ζ - 1)` converge to `evalAtRootSubOne p P ζ`
as `N → ∞`. -/
theorem tendsto_trunc_evalAtRootSubOne {n : ℕ} {ζ : ℂ_[p]} (hζ : ζ ^ p ^ n = 1)
    (P : PowerSeries ℤ_[p]) :
    Filter.Tendsto (fun N : ℕ ↦ (P.trunc N).eval₂
      ((Subring.subtype _).comp (PadicComplex.integralCoefficientMap p)) (ζ - 1))
      Filter.atTop (nhds (evalAtRootSubOne p P ζ)) := by
  simpa [PowerSeries.eval₂_trunc_eq_sum_range, ← PadicComplex.integralCoefficientMap_coe] using
    (hasSum_evalAtRootSubOne p hζ P).tendsto_sum_nat

/-- If `P ∈ ℤ_[p]⟦T⟧` is nonzero, `1 ≤ j`, `ζ ∈ ℂ_[p]` is a primitive `p^j`-th root of unity,
and `λ(P) < φ(p^j)`, then `P(ζ - 1) ≠ 0` and `ord_p(P(ζ - 1)) = μ(P) + λ(P) / φ(p^j)`. -/
theorem padicOrd_evalAtRootSubOne_of_totient_gt_lambda {P : PowerSeries ℤ_[p]} (hP : P ≠ 0)
    {j : ℕ} (hj : 1 ≤ j) {ζ : ℂ_[p]} (hζ : IsPrimitiveRoot ζ (p ^ j))
    (hlam : TauCeti.Iwasawa.seriesLambda ℤ_[p] P < (p ^ j).totient) :
    evalAtRootSubOne p P ζ ≠ 0 ∧
      padicOrd p (evalAtRootSubOne p P ζ) =
        ↑((TauCeti.Iwasawa.seriesMu ℤ_[p] P : ℝ) +
          (TauCeti.Iwasawa.seriesLambda ℤ_[p] P : ℝ) / ((p ^ j).totient : ℝ)) := by
  obtain ⟨m, R, hm_eq, hR_mu, hfac⟩ := PowerSeries.exists_eq_C_pow_mul PadicInt.irreducible_p hP
  have hm : m = TauCeti.Iwasawa.seriesMu ℤ_[p] P := Nat.cast_inj (R := ℕ∞) |>.mp
    (hm_eq.symm.trans (TauCeti.Iwasawa.coe_seriesMu_eq_powerSeries_muInvariant hP).symm)
  have hlamR : R.lambdaInvariant = TauCeti.Iwasawa.seriesLambda ℤ_[p] P := by
    rw [TauCeti.Iwasawa.seriesLambda_eq_powerSeries_lambdaInvariant, hfac,
      PowerSeries.lambdaInvariant_C_mul (pow_ne_zero _ (NeZero.ne _))]
  set lam := TauCeti.Iwasawa.seriesLambda ℤ_[p] P
  set f : ℕ → ℂ_[p] := fun k ↦
    (PadicComplex.integralCoefficientMap p (PowerSeries.coeff k R) : ℂ_[p]) * (ζ - 1) ^ k
  have hlam_unit : IsUnit (PowerSeries.coeff lam R) := by
    have hv := R.addVal_coeff_lambdaInvariant
    rwa [hR_mu, hlamR, IsDiscreteValuationRing.addVal_eq_zero_iff] at hv
  have hlam_norm :
      ‖(PadicComplex.integralCoefficientMap p (PowerSeries.coeff lam R) : ℂ_[p])‖ = 1 := by
    rw [PadicComplex.integralCoefficientMap_coe, norm_algebraMap', PadicInt.norm_coe,
      PadicInt.isUnit_iff.mp hlam_unit]
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have htot_pos : (0 : ℝ) < (p ^ j).totient :=
    Nat.cast_pos.mpr (Nat.totient_pos.mpr (pow_pos (Fact.out : p.Prime).pos _))
  have hζ_sub_ord : padicOrd p (ζ - 1) = ↑(1 / ((p ^ j).totient : ℝ)) :=
    padicOrd_sub_one_of_isPrimitiveRoot p hj hζ
  have hζ_sub_ne : ζ - 1 ≠ 0 :=
    (padicOrd_eq_top_iff p).not.mp (by rw [hζ_sub_ord]; exact WithTop.coe_ne_top)
  have hflam_ne : f lam ≠ 0 :=
    mul_ne_zero (norm_pos_iff.mp (by rw [hlam_norm]; exact zero_lt_one)) (pow_ne_zero _ hζ_sub_ne)
  have hflam_norm : ‖f lam‖ = ‖ζ - 1‖ ^ lam := by
    dsimp [f]; rw [norm_mul, hlam_norm, one_mul, norm_pow]
  have hζ_sub_lt : ‖ζ - 1‖ < 1 := by
    rw [((padicOrd_eq_coe_iff p).mp hζ_sub_ord).2]
    exact Real.rpow_lt_one_of_one_lt_of_neg hp1 (neg_lt_zero.mpr (div_pos one_pos htot_pos))
  have hfk_lt (k : ℕ) (hk : k ≠ lam) : ‖f k‖ < ‖f lam‖ := by
    rcases lt_or_gt_of_ne hk with hlt | hgt
    · have hadd : 0 < IsDiscreteValuationRing.addVal ℤ_[p] (PowerSeries.coeff k R) := by
        rw [← hR_mu]; exact PowerSeries.muInvariant_lt_addVal_coeff (hlamR ▸ hlt)
      obtain ⟨c, hc⟩ := (PadicInt.norm_lt_one_iff_dvd _).mp
        (PadicInt.not_isUnit_iff.mp ((IsDiscreteValuationRing.addVal_eq_zero_iff).not.mp hadd.ne'))
      have hcnorm : ‖(PadicComplex.integralCoefficientMap p (PowerSeries.coeff k R) : ℂ_[p])‖ ≤
          (p : ℝ)⁻¹ := by
        rw [hc, map_mul, Subring.coe_mul, norm_mul,
          show (PadicComplex.integralCoefficientMap p (p : ℤ_[p]) : ℂ_[p]) = (p : ℂ_[p]) by simp,
          PadicComplex.norm_p]
        have hcle : ‖(PadicComplex.integralCoefficientMap p c : ℂ_[p])‖ ≤ 1 := by
          rw [PadicComplex.integralCoefficientMap_coe, norm_algebraMap', PadicInt.norm_coe]
          exact c.norm_le_one
        exact mul_le_of_le_one_right (inv_nonneg.mpr (by positivity)) hcle
      have hfk_le : ‖f k‖ ≤ (p : ℝ)⁻¹ := by
        dsimp [f]; rw [norm_mul]
        exact (mul_le_of_le_one_right (by positivity)
          (by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hζ_sub_lt.le)).trans hcnorm
      have hp_inv_lt : (p : ℝ)⁻¹ < ‖f lam‖ := by
        rw [hflam_norm, ((padicOrd_eq_coe_iff p).mp hζ_sub_ord).2, ← Real.rpow_natCast,
          ← Real.rpow_mul (zero_lt_one.trans hp1).le, ← Real.rpow_neg_one]
        apply Real.rpow_lt_rpow_of_exponent_lt hp1
        rw [neg_mul, neg_lt_neg_iff, div_mul_eq_mul_div, one_mul, div_lt_one htot_pos]
        exact_mod_cast hlam
      exact hfk_le.trans_lt hp_inv_lt
    · have hcle :
          ‖(PadicComplex.integralCoefficientMap p (PowerSeries.coeff k R) : ℂ_[p])‖ ≤ 1 := by
        rw [PadicComplex.integralCoefficientMap_coe, norm_algebraMap', PadicInt.norm_coe]
        exact (PowerSeries.coeff k R).norm_le_one
      dsimp [f]; rw [norm_mul, norm_pow, hflam_norm]
      exact (mul_le_of_le_one_left (pow_nonneg (norm_nonneg _) _) hcle).trans_lt
        (pow_lt_pow_right_of_lt_one₀ (norm_pos_iff.mpr hζ_sub_ne) hζ_sub_lt hgt)
  have hpart (N : ℕ) (hN : lam < N) : ‖∑ k ∈ Finset.range N, f k‖ = ‖f lam‖ := by
    rw [← Finset.add_sum_erase (Finset.range N) f (Finset.mem_range.mpr hN)]
    have htail_lt : ‖∑ k ∈ (Finset.range N).erase lam, f k‖ < ‖f lam‖ := by
      rcases ((Finset.range N).erase lam).eq_empty_or_nonempty with hemp | hne
      · rw [hemp, Finset.sum_empty, norm_zero]; exact norm_pos_iff.mpr hflam_ne
      · obtain ⟨k, hk, hle⟩ := IsUltrametricDist.exists_norm_finsetSum_le_of_nonempty hne f
        exact hle.trans_lt (hfk_lt k (Finset.ne_of_mem_erase hk))
    rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm htail_lt.ne', max_eq_left htail_lt.le]
  have hRnorm : ‖evalAtRootSubOne p R ζ‖ = ‖f lam‖ := tendsto_nhds_unique
    ((hasSum_evalAtRootSubOne p hζ.pow_eq_one R).tendsto_sum_nat.norm)
    (tendsto_const_nhds.congr'
      (Filter.eventually_atTop.mpr ⟨lam + 1, fun N hN ↦ (hpart N hN).symm⟩))
  have hRne : evalAtRootSubOne p R ζ ≠ 0 := norm_pos_iff.mp (hRnorm ▸ norm_pos_iff.mpr hflam_ne)
  have hRord : padicOrd p (evalAtRootSubOne p R ζ) = ↑((lam : ℝ) / ((p ^ j).totient : ℝ)) := by
    rw [show padicOrd p (evalAtRootSubOne p R ζ) = padicOrd p (f lam) from by
        rw [padicOrd_of_ne_zero p hRne, padicOrd_of_ne_zero p hflam_ne, hRnorm]]
    dsimp [f]
    rw [padicOrd_mul, (padicOrd_eq_coe_iff p).mpr ⟨norm_pos_iff.mp
        (by rw [hlam_norm]; exact zero_lt_one), by rw [hlam_norm, neg_zero, Real.rpow_zero]⟩,
      WithTop.coe_zero, zero_add, padicOrd_pow, hζ_sub_ord, ← WithTop.coe_nsmul, nsmul_eq_mul,
      mul_one_div]
  have hPeq : evalAtRootSubOne p P ζ = (p : ℂ_[p]) ^ m * evalAtRootSubOne p R ζ := by
    rw [hfac, evalAtRootSubOne_mul p hζ.pow_eq_one, evalAtRootSubOne_C p hζ.pow_eq_one]
    congr 1; simp
  refine ⟨?_, ?_⟩
  · rw [hPeq]
    exact mul_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)) hRne
  · rw [hPeq, padicOrd_mul, padicOrd_pow, padicOrd_p, hRord, ← WithTop.coe_one,
      ← WithTop.coe_nsmul, ← WithTop.coe_add, nsmul_one, hm]

private lemma sum_padicOrd_primitiveRoots_eq_int {P : PowerSeries ℤ_[p]} {j : ℕ} (_hj : 1 ≤ j)
    (hne : ∀ ζ ∈ primitiveRoots (p ^ j) ℂ_[p], evalAtRootSubOne p P ζ ≠ 0) :
    ∃ c : ℤ, ∑ ζ ∈ primitiveRoots (p ^ j) ℂ_[p], padicOrd p (evalAtRootSubOne p P ζ) =
      ↑(c : ℝ) := by
  classical
  let φ : ℤ_[p] →+* ℂ_[p] := (Subring.subtype _).comp (PadicComplex.integralCoefficientMap p)
  have hφ_cont : Continuous φ :=
    continuous_subtype_val.comp (PadicComplex.continuous_integralCoefficientMap p)
  let Q : ℕ → Polynomial ℤ_[p] := fun N ↦ (P.trunc N).comp (Polynomial.X - 1)
  have hdeg_le (N : ℕ) : ((Q N).map φ).natDegree ≤ N := by
    refine (Polynomial.natDegree_map_le).trans (Polynomial.natDegree_comp_le.trans ?_)
    have ht : (P.trunc N).natDegree ≤ N := by
      cases N with
      | zero => simp
      | succ k => exact (PowerSeries.natDegree_trunc_lt P k).le
    have hX1 : (Polynomial.X - 1 : Polynomial ℤ_[p]).natDegree = 1 := by
      simpa using Polynomial.natDegree_X_sub_C (1 : ℤ_[p])
    rw [hX1, mul_one]; exact ht
  let r : ℕ → ℤ_[p] := fun N ↦
    Polynomial.resultant (Polynomial.cyclotomic (p ^ j) ℤ_[p]) (Q N)
      (Polynomial.cyclotomic (p ^ j) ℤ_[p]).natDegree N
  have hr_eq (N : ℕ) : φ (r N) =
      ∏ ζ ∈ primitiveRoots (p ^ j) ℂ_[p], (P.trunc N).eval₂ φ (ζ - 1) := by
    have : NeZero ((p ^ j : ℕ) : ℂ_[p]) :=
      ⟨Nat.cast_ne_zero.mpr (pow_ne_zero j (Fact.out : p.Prime).ne_zero)⟩
    have hcyc_deg : (Polynomial.cyclotomic (p ^ j) ℤ_[p]).natDegree =
        (Polynomial.cyclotomic (p ^ j) ℂ_[p]).natDegree := by
      rw [← Polynomial.map_cyclotomic (p ^ j) φ, Polynomial.natDegree_map_eq_of_injective
        (Subtype.coe_injective.comp (PadicComplex.integralCoefficientMap_injective p))]
    have hres := Polynomial.resultant_map_map (Polynomial.cyclotomic (p ^ j) ℤ_[p]) (Q N)
      (Polynomial.cyclotomic (p ^ j) ℤ_[p]).natDegree N φ
    rw [Polynomial.map_cyclotomic, hcyc_deg] at hres
    change φ ((Polynomial.cyclotomic (p ^ j) ℤ_[p]).resultant (Q N)
      (Polynomial.cyclotomic (p ^ j) ℤ_[p]).natDegree N) = _
    rw [hcyc_deg, ← hres,
      Polynomial.resultant_eq_prod_eval _ _ N (hdeg_le N) (IsAlgClosed.splits _),
      (Polynomial.cyclotomic.monic (p ^ j) ℂ_[p]).leadingCoeff, one_pow, one_mul,
      Polynomial.cyclotomic.roots_eq_primitiveRoots_val]
    change ∏ ζ ∈ primitiveRoots (p ^ j) ℂ_[p], ((Q N).map φ).eval ζ = _
    refine Finset.prod_congr rfl fun ζ _ ↦ ?_
    simp only [Q, Polynomial.map_comp, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_one,
      Polynomial.eval_comp, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_one,
      Polynomial.eval_map]
  have htend_prod : Filter.Tendsto (fun N : ℕ ↦ φ (r N)) Filter.atTop
      (nhds (∏ ζ ∈ primitiveRoots (p ^ j) ℂ_[p], evalAtRootSubOne p P ζ)) := by
    simp_rw [hr_eq]; refine tendsto_finsetProd _ fun ζ hζ ↦ ?_
    exact tendsto_trunc_evalAtRootSubOne p
      ((mem_primitiveRoots (pow_pos (Fact.out : p.Prime).pos j)).mp hζ).pow_eq_one P
  have hcl : IsClosed (Set.range φ) := (isCompact_range hφ_cont).isClosed
  obtain ⟨c, hc⟩ := hcl.mem_of_tendsto htend_prod (Filter.Eventually.of_forall fun N ↦ ⟨r N, rfl⟩)
  have hcne : c ≠ 0 := fun hc0 ↦ by
    rw [hc0, map_zero] at hc
    obtain ⟨ζ, _, hzero⟩ := Finset.prod_eq_zero_iff.mp hc.symm; exact hne ζ ‹_› hzero
  refine ⟨(c.valuation : ℤ), ?_⟩
  rw [← padicOrd_prod, ← hc]
  exact_mod_cast padicOrd_integralCoefficientMap_of_ne_zero p hcne

private lemma totient_prime_pow_gt_of_gt {k j : ℕ} (hj : k + 1 ≤ j) : k < (p ^ j).totient := by
  rw [Nat.totient_prime_pow (Fact.out : p.Prime) (by omega)]
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have h3 : 2 ^ k ≤ p ^ (j - 1) :=
    (Nat.pow_le_pow_right (by positivity) (by omega : k ≤ j - 1)).trans
      (Nat.pow_le_pow_left hp2 (j - 1))
  exact (Nat.lt_two_pow_self.trans_le h3).trans_le (Nat.le_mul_of_pos_right _ (by omega))

/-- For any nonzero `P ∈ ℤ_[p]⟦T⟧` and lower cutoff `j₀ ≥ 1` such that `P(ζ - 1) ≠ 0` at all
primitive `p^j`-th roots of unity with `j ≥ j₀`, there exists `ν ∈ ℤ` such that for all
sufficiently large `n`,
`∑_{j = j₀}^n ∑_{ζ ∈ μ_{p^j}^*} ord_p(P(ζ - 1)) = μ(P) p^n + λ(P) n + ν`. -/
theorem useful_p_s_from {P : PowerSeries ℤ_[p]} (hP : P ≠ 0) {j₀ : ℕ} (hj₀ : 1 ≤ j₀)
    (hne : ∀ j ≥ j₀, ∀ ζ ∈ primitiveRoots (p ^ j) ℂ_[p], evalAtRootSubOne p P ζ ≠ 0) :
    ∃ ν : ℤ, ∃ N₀ : ℕ, ∀ n ≥ N₀,
      ∑ j ∈ Finset.Icc j₀ n, ∑ ζ ∈ primitiveRoots (p ^ j) ℂ_[p],
        padicOrd p (evalAtRootSubOne p P ζ) =
          ↑((TauCeti.Iwasawa.seriesMu ℤ_[p] P : ℤ) * (p ^ n : ℤ) +
            (TauCeti.Iwasawa.seriesLambda ℤ_[p] P : ℤ) * (n : ℤ) + ν : ℝ) := by
  classical
  set μ := TauCeti.Iwasawa.seriesMu ℤ_[p] P
  set lam := TauCeti.Iwasawa.seriesLambda ℤ_[p] P
  set N₀ := max j₀ (lam + 1)
  have hhead_ex : ∀ j ∈ Finset.Ico j₀ N₀, ∃ c : ℤ,
      ∑ ζ ∈ primitiveRoots (p ^ j) ℂ_[p], padicOrd p (evalAtRootSubOne p P ζ) = ↑(c : ℝ) :=
    fun j hj ↦ sum_padicOrd_primitiveRoots_eq_int p (hj₀.trans (Finset.mem_Ico.mp hj).1)
      (hne j (Finset.mem_Ico.mp hj).1)
  choose c hc using hhead_ex
  let C₀ : ℤ := ∑ j : {j : ℕ // j ∈ Finset.Ico j₀ N₀}, c j.1 j.2
  have hhead : ∑ j ∈ Finset.Ico j₀ N₀, ∑ ζ ∈ primitiveRoots (p ^ j) ℂ_[p],
      padicOrd p (evalAtRootSubOne p P ζ) = ↑(C₀ : ℝ) := by
    have h1 : ∑ j ∈ (Finset.Ico j₀ N₀).attach, ∑ ζ ∈ primitiveRoots (p ^ j.1) ℂ_[p],
        padicOrd p (evalAtRootSubOne p P ζ) =
        ∑ j ∈ (Finset.Ico j₀ N₀).attach, ((c j.1 j.2 : ℝ) : WithTop ℝ) :=
      Finset.sum_congr rfl fun j _ ↦ hc j.1 j.2
    rw [Finset.sum_attach (Finset.Ico j₀ N₀) fun j ↦
      ∑ ζ ∈ primitiveRoots (p ^ j) ℂ_[p], padicOrd p (evalAtRootSubOne p P ζ)] at h1
    rw [h1, ← WithTop.coe_sum]; simp [C₀]
  let totLow : ℤ := ∑ j ∈ Finset.range N₀, ((p ^ j).totient : ℤ)
  let ν : ℤ := C₀ - (μ : ℤ) * totLow - (lam : ℤ) * ((N₀ : ℤ) - 1)
  refine ⟨ν, N₀, fun n hn ↦ ?_⟩
  have hsplit : Finset.Icc j₀ n = Finset.Ico j₀ N₀ ∪ Finset.Icc N₀ n := by
    ext j; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ico]; omega
  have hdisj : Disjoint (Finset.Ico j₀ N₀) (Finset.Icc N₀ n) :=
    Finset.disjoint_left.mpr fun j h1 h2 ↦
      by simp only [Finset.mem_Ico, Finset.mem_Icc] at h1 h2; omega
  rw [hsplit, Finset.sum_union hdisj, hhead]
  have htail_term : ∀ j ∈ Finset.Icc N₀ n,
      ∑ ζ ∈ primitiveRoots (p ^ j) ℂ_[p], padicOrd p (evalAtRootSubOne p P ζ) =
        ↑(((p ^ j).totient : ℤ) * (μ : ℤ) + (lam : ℤ) : ℝ) := by
    intro j hj
    have hjN : N₀ ≤ j := (Finset.mem_Icc.mp hj).1
    have hlamj : lam < (p ^ j).totient :=
      totient_prime_pow_gt_of_gt p ((le_max_right _ _).trans hjN)
    have hr : ∀ ζ ∈ primitiveRoots (p ^ j) ℂ_[p],
        padicOrd p (evalAtRootSubOne p P ζ) = ↑((μ : ℝ) + (lam : ℝ) / ((p ^ j).totient : ℝ)) :=
      fun ζ hζ ↦ (padicOrd_evalAtRootSubOne_of_totient_gt_lambda p hP
        (hj₀.trans ((le_max_left _ _).trans hjN))
        ((mem_primitiveRoots (pow_pos (Fact.out : p.Prime).pos j)).mp hζ) hlamj).2
    rw [Finset.sum_congr rfl hr, Finset.sum_const]
    have : NeZero ((p ^ j : ℕ) : ℂ_[p]) :=
      ⟨Nat.cast_ne_zero.mpr (pow_ne_zero j (Fact.out : p.Prime).ne_zero)⟩
    have _ : HasEnoughRootsOfUnity ℂ_[p] (p ^ j) := inferInstance
    obtain ⟨ζ₀, hζ₀⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot ℂ_[p] (p ^ j)
    rw [hζ₀.card_primitiveRoots, ← WithTop.coe_nsmul, nsmul_eq_mul]
    have htot_ne : ((p ^ j).totient : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr (pow_pos (Fact.out : p.Prime).pos j)).ne'
    congr 1; push_cast; field_simp [htot_ne]
  rw [Finset.sum_congr rfl htail_term, ← WithTop.coe_sum, ← WithTop.coe_add]
  have hsum_tot_all : ∑ j ∈ Finset.range (n + 1), ((p ^ j).totient : ℤ) = (p ^ n : ℤ) := by
    have hnat : ∑ j ∈ Finset.range (n + 1), (p ^ j).totient = p ^ n := by
      rw [← Nat.sum_totient (p ^ n), Nat.divisors_prime_pow (Fact.out : p.Prime), Finset.sum_map]
      rfl
    exact_mod_cast hnat
  have hrange_split : Finset.range (n + 1) = Finset.range N₀ ∪ Finset.Icc N₀ n := by
    ext j; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Icc]; omega
  have hrange_disj : Disjoint (Finset.range N₀) (Finset.Icc N₀ n) :=
    Finset.disjoint_left.mpr fun j h1 h2 ↦
      by simp only [Finset.mem_range, Finset.mem_Icc] at h1 h2; omega
  have hsum_tot : ∑ j ∈ Finset.Icc N₀ n, ((p ^ j).totient : ℤ) = (p ^ n : ℤ) - totLow := by
    rw [hrange_split, Finset.sum_union hrange_disj] at hsum_tot_all; linarith
  have htail_z : (∑ j ∈ Finset.Icc N₀ n, (((p ^ j).totient : ℤ) * (μ : ℤ) + (lam : ℤ))) =
      (μ : ℤ) * (p ^ n : ℤ) - (μ : ℤ) * totLow + (lam : ℤ) * ((n : ℤ) - ((N₀ : ℤ) - 1)) := by
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, hsum_tot, Finset.sum_const, Nat.card_Icc,
      nsmul_eq_mul, show ((n + 1 - N₀ : ℕ) : ℤ) = (n : ℤ) - ((N₀ : ℤ) - 1) by omega]
    ring
  congr 1
  have htail_r : (∑ j ∈ Finset.Icc N₀ n, (((p ^ j).totient : ℝ) * (μ : ℝ) + (lam : ℝ))) =
      (((μ : ℤ) * (p ^ n : ℤ) - (μ : ℤ) * totLow +
        (lam : ℤ) * ((n : ℤ) - ((N₀ : ℤ) - 1)) : ℤ) : ℝ) := by exact_mod_cast htail_z
  push_cast at htail_r ⊢; rw [htail_r]; push_cast [ν]; ring

/-- For any nonzero `P ∈ ℤ_[p]⟦T⟧` that does not vanish at `ζ - 1` for any `p`-power root of
unity `ζ ∈ ℂ_[p]`, there exists `ν ∈ ℤ` such that for all sufficiently large `n`,
`∑_{j = 0}^n ∑_{ζ ∈ μ_{p^j}^*} ord_p(P(ζ - 1)) = μ(P) p^n + λ(P) n + ν`. -/
theorem useful_p_s {P : PowerSeries ℤ_[p]} (hP : P ≠ 0)
    (hne : ∀ j : ℕ, ∀ ζ ∈ primitiveRoots (p ^ j) ℂ_[p], evalAtRootSubOne p P ζ ≠ 0) :
    ∃ ν : ℤ, ∃ N₀ : ℕ, ∀ n ≥ N₀,
      ∑ j ∈ Finset.range (n + 1), ∑ ζ ∈ primitiveRoots (p ^ j) ℂ_[p],
        padicOrd p (evalAtRootSubOne p P ζ) =
          ↑((TauCeti.Iwasawa.seriesMu ℤ_[p] P : ℤ) * (p ^ n : ℤ) +
            (TauCeti.Iwasawa.seriesLambda ℤ_[p] P : ℤ) * (n : ℤ) + ν : ℝ) := by
  obtain ⟨ν₁, N₀, hN₀⟩ := useful_p_s_from p hP le_rfl fun j _ ↦ hne j
  have hcc : P.constantCoeff ≠ 0 := fun h0 ↦
    hne 0 1 (by simp [IsPrimitiveRoot.primitiveRoots_one])
      (by rw [evalAtRootSubOne_at_one, h0, map_zero, ZeroMemClass.coe_zero])
  refine ⟨ν₁ + (P.constantCoeff.valuation : ℤ), max N₀ 1, fun n hn ↦ ?_⟩
  have hsplit : Finset.range (n + 1) = insert 0 (Finset.Icc 1 n) := by
    ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
  rw [hsplit, Finset.sum_insert (by simp), hN₀ n ((le_max_left _ _).trans hn)]
  have hj0 : ∑ ζ ∈ primitiveRoots (p ^ 0) ℂ_[p], padicOrd p (evalAtRootSubOne p P ζ) =
      ↑((P.constantCoeff.valuation : ℤ) : ℝ) := by
    rw [pow_zero, IsPrimitiveRoot.primitiveRoots_one, Finset.sum_singleton,
      evalAtRootSubOne_at_one, padicOrd_integralCoefficientMap_of_ne_zero p hcc, Int.cast_natCast]
  rw [hj0, ← WithTop.coe_add]; congr 1; push_cast; ring

/-- The nonzero series `P(T) = T` in `ℤ_[p]⟦T⟧` vanishes at `ζ - 1 = 0` (`j = 0`), forcing the
full cyclotomic valuation sum over `0 ≤ j ≤ n` to equal `⊤` for every `n : ℕ`. -/
theorem useful_p_s_counterexample_X :
    (PowerSeries.X : PowerSeries ℤ_[p]) ≠ 0 ∧
      ∀ n : ℕ, ∀ ν : ℤ,
        ∑ j ∈ Finset.range (n + 1), ∑ ζ ∈ primitiveRoots (p ^ j) ℂ_[p],
          padicOrd p (evalAtRootSubOne p (PowerSeries.X : PowerSeries ℤ_[p]) ζ) ≠
            ↑((TauCeti.Iwasawa.seriesMu ℤ_[p] (PowerSeries.X : PowerSeries ℤ_[p]) : ℤ) *
                (p ^ n : ℤ) +
              (TauCeti.Iwasawa.seriesLambda ℤ_[p] (PowerSeries.X : PowerSeries ℤ_[p]) : ℤ) *
                (n : ℤ) + ν : ℝ) := by
  refine ⟨PowerSeries.X_ne_zero, fun n ν heq ↦ ?_⟩
  have htop : ∑ j ∈ Finset.range (n + 1), ∑ ζ ∈ primitiveRoots (p ^ j) ℂ_[p],
      padicOrd p (evalAtRootSubOne p (PowerSeries.X : PowerSeries ℤ_[p]) ζ) = ⊤ := by
    refine finset_sum_eq_top_of_mem (Finset.range (n + 1)) _
      (Finset.mem_range.mpr (Nat.succ_pos n)) ?_
    refine finset_sum_eq_top_of_mem (primitiveRoots (p ^ 0) ℂ_[p]) _ (i := (1 : ℂ_[p])) ?_ ?_
    · rw [pow_zero, IsPrimitiveRoot.primitiveRoots_one]; exact Finset.mem_singleton_self 1
    · rw [evalAtRootSubOne_X p (by simp : (1 : ℂ_[p]) ^ p ^ 0 = 1), sub_self, padicOrd_zero]
  exact WithTop.coe_ne_top (heq.symm.trans htop)

/-- The series `P(T) = Φ_p(1 + T)` in `ℤ_[p]⟦T⟧` has nonzero constant term `P(0) = p`, yet
vanishes at every primitive `p`-th root of unity (`j = 1`), forcing the cyclotomic valuation sum
over `0 ≤ j ≤ n` to equal `⊤` for every `n ≥ 1`. -/
theorem useful_p_s_counterexample_cyclotomic :
    let P : PowerSeries ℤ_[p] :=
      (((Polynomial.cyclotomic p ℤ_[p]).comp (1 + Polynomial.X) : Polynomial ℤ_[p]) :
        PowerSeries ℤ_[p])
    P ≠ 0 ∧ PowerSeries.constantCoeff P ≠ 0 ∧
      ∀ n ≥ 1, ∀ ν : ℤ,
        ∑ j ∈ Finset.range (n + 1), ∑ ζ ∈ primitiveRoots (p ^ j) ℂ_[p],
          padicOrd p (evalAtRootSubOne p P ζ) ≠
            ↑((TauCeti.Iwasawa.seriesMu ℤ_[p] P : ℤ) * (p ^ n : ℤ) +
              (TauCeti.Iwasawa.seriesLambda ℤ_[p] P : ℤ) * (n : ℤ) + ν : ℝ) := by
  intro P
  have hcc : PowerSeries.constantCoeff P = p := by
    change PowerSeries.constantCoeff (((Polynomial.cyclotomic p ℤ_[p]).comp
      (1 + Polynomial.X) : Polynomial ℤ_[p]) : PowerSeries ℤ_[p]) = p
    rw [Polynomial.constantCoeff_coe, Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_comp,
      Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_X, add_zero,
      Polynomial.eval_one_cyclotomic_prime]
  have hcc_ne : PowerSeries.constantCoeff P ≠ 0 := by
    rw [hcc]; exact Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hP_ne : P ≠ 0 := fun h0 ↦ hcc_ne (by rw [h0, map_zero])
  refine ⟨hP_ne, hcc_ne, fun n hn ν heq ↦ ?_⟩
  have : NeZero ((p : ℕ) : ℂ_[p]) := ⟨Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero⟩
  have _ : HasEnoughRootsOfUnity ℂ_[p] p := inferInstance
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot ℂ_[p] p
  have hζ_mem : ζ ∈ primitiveRoots (p ^ 1) ℂ_[p] := by
    rw [pow_one, mem_primitiveRoots (Fact.out : p.Prime).pos]; exact hζ
  have hval : evalAtRootSubOne p P ζ = 0 := by
    have hpow : ζ ^ p ^ 1 = 1 := by rw [pow_one]; exact hζ.pow_eq_one
    dsimp [P]
    rw [evalAtRootSubOne_coe_polynomial p hpow, Polynomial.eval₂_comp, Polynomial.eval₂_add,
      Polynomial.eval₂_one, Polynomial.eval₂_X, add_sub_cancel, Polynomial.eval₂_eq_eval_map,
      Polynomial.map_cyclotomic, ← Polynomial.IsRoot.def]
    exact hζ.isRoot_cyclotomic (Fact.out : p.Prime).pos
  have htop : ∑ j ∈ Finset.range (n + 1), ∑ ξ ∈ primitiveRoots (p ^ j) ℂ_[p],
      padicOrd p (evalAtRootSubOne p P ξ) = ⊤ :=
    finset_sum_eq_top_of_mem (Finset.range (n + 1)) _ (Finset.mem_range.mpr (by omega))
      (finset_sum_eq_top_of_mem (primitiveRoots (p ^ 1) ℂ_[p]) _ hζ_mem
        (by rw [hval, padicOrd_zero]))
  exact WithTop.coe_ne_top (heq.symm.trans htop)

end PadicValuation

end

end Papers.arxiv_2508_07373
