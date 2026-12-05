module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Archit Agarwal, Subhash Chand Bhoria,
   Pramod Eyyunni, Bibekananda Maji, Tanay Wakhare, "A divisor generating $q$-series and
   cumulants arising from random graphs", arXiv:2501.15869, https://arxiv.org/abs/2501.15869.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Moments.Cumulant
public import Mathlib.Analysis.Calculus.LogDeriv
public import Mathlib.Combinatorics.Enumerative.Bell
public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.RingTheory.PowerSeries.Exp
public import Papers.arxiv_2501_15869.DivisorQSeries

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.LogDerivUniformlyOn
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Normed.Module.MultipliableUniformlyOn
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Probability.Moments.MGFAnalytic
import Mathlib.Probability.ProbabilityMassFunction.Integrals

/-!
# Complete Exponential Bell Polynomials, Moment–Cumulant Identities, and Uchimura's Distribution

Formalization of complete exponential Bell polynomials, the general moment–cumulant relation,
and Uchimura's probability distribution (`ABEMW1.tex`, lines 161–193):
1. **Complete Bell polynomials (`Combinatorics.completeBellPoly`)**: recursion, $Y_1$–$Y_5$,
   Dilcher inversions, `Multiset.bell` and factorial-quotient partition formulas, and
   $[X^m]\exp(\sum_{j\ge 1} u_j X^j / j!) = Y_m(u)/m!$.
2. **Moment–cumulant Bell relation**: `ProbabilityTheory.moment_eq_completeBellPoly_cumulant`
   and `ProbabilityTheory.cumulant_five_eq_moment`.
3. **Complex PGF (`QSeries.uchimuraComplexPGF`)**: holomorphy, nonvanishing, `logDeriv`, iterated
   derivatives at $0$, and $M_m(q) = Y_m(K_1(q), \dots, K_m(q))$ ($\lVert q \rVert < 1$, $m \ge 1$).
4. **Uchimura's random variable (`QSeries.uchimuraPMF`, `QSeries.uchimuraMeasure`)**: law,
   exponential integrability, MGF, cumulants $K_m(q)$, variance $K_2(q)$, and moments $M_m(q)$.

## Main declarations

* `Combinatorics.completeBellPoly`, `completeBellPoly_def`, `completeBellPoly_zero`,
  `completeBellPoly_succ`, `completeBellPoly_one`–`completeBellPoly_five`, `map_completeBellPoly`,
  `completeBellPoly_congr`, `completeBellPoly_inv_one`–`completeBellPoly_inv_five`,
  `completeBellPoly_eq_sum_partition`, `completeBellPoly_eq_sum_partition_ratSmul`,
  `completeBellPoly_eq_sum_partition_div_factorial`,
  `coeff_exp_subst_eq_ratSmul_completeBellPoly`, `coeff_exp_eq_completeBellPoly_div_factorial`.
* `ProbabilityTheory.moment_eq_completeBellPoly_cumulant`,
  `ProbabilityTheory.cumulant_five_eq_moment`.
* `QSeries.uchimuraComplexPGF`, `uchimuraComplexPGF_def`, `uchimuraComplexPGF_zero`,
  `uchimuraComplexPGF_ofReal`, `uchimuraComplexPGF_ne_zero`, `differentiableOn_uchimuraComplexPGF`,
  `logDeriv_uchimuraComplexPGF`, `iteratedDeriv_logDeriv_uchimuraComplexPGF`,
  `iteratedDeriv_uchimuraComplexPGF_zero`,
  `iteratedDeriv_uchimuraComplexPGF_zero_eq_completeBellPoly`,
  `uchimuraMomentSeries_eq_completeBellPoly`, `uchimuraMomentSeriesReal_eq_completeBellPoly`.
* `QSeries.uchimuraPMF`, `uchimuraPMF_apply`, `uchimuraMeasure`, `uchimuraMeasure_def`,
  `isProbabilityMeasure_uchimuraMeasure`, `zero_mem_interior_integrableExpSet_uchimuraMeasure`,
  `mgf_uchimuraMeasure`, `mgf_uchimuraMeasure_eq_div`, `cumulant_uchimuraMeasure`,
  `variance_uchimuraMeasure`, `moment_uchimuraMeasure`, `uchimura_cumulant_one_half_witness`.

## Source correspondence

* `ABEMW1.tex`: `\eqref{define Bell polynomial}`
  (`completeBellPoly`, `completeBellPoly_eq_sum_partition*`, `coeff_exp_*`),
  `\eqref{Uchimura's gen}` (`uchimuraMomentSeries*_eq_completeBellPoly`, `moment_uchimuraMeasure`),
  `\eqref{mth cumulant}`, `\eqref{variance by uchimura}` (`cumulant_uchimuraMeasure`,
  `iteratedDeriv_logDeriv_uchimuraComplexPGF`, `variance_uchimuraMeasure`), and Dilcher inversions
  (`completeBellPoly_inv_one`–`completeBellPoly_inv_five`, `cumulant_five_eq_moment`).
-/

@[expose] public section

open scoped ENNReal NNReal BigOperators Topology

namespace Papers.arxiv_2501_15869

/-! ### Part 1: Complete exponential Bell polynomials -/
namespace Combinatorics
section CommSemiring
variable {R : Type*} [CommSemiring R]

/-- The $m$-th complete exponential Bell polynomial $Y_m(u_1, \dots, u_m)$ over a commutative
semiring $R$, defined by $Y_0(u) = 1$ and
$Y_{m+1}(u) = \sum_{j=0}^{m} \binom{m}{j} u_{j+1} Y_{m-j}(u)$. -/
def completeBellPoly : ℕ → (ℕ → R) → R
  | 0, _ => 1
  | m + 1, u =>
    ∑ j ∈ Finset.range (m + 1), (m.choose j : R) * u (j + 1) * completeBellPoly (m - j) u
  termination_by m => m
  decreasing_by omega

/-- Base value of `Combinatorics.completeBellPoly` at degree $0$: $Y_0(u) = 1$. -/
@[simp, grind =]
theorem completeBellPoly_zero (u : ℕ → R) : completeBellPoly 0 u = 1 := by rw [completeBellPoly]
/-- Recursive step for `Combinatorics.completeBellPoly`:
$Y_{m+1}(u) = \sum_{j=0}^{m} \binom{m}{j} u_{j+1} Y_{m-j}(u)$. -/
theorem completeBellPoly_succ (m : ℕ) (u : ℕ → R) :
    completeBellPoly (m + 1) u =
      ∑ j ∈ Finset.range (m + 1), (m.choose j : R) * u (j + 1) * completeBellPoly (m - j) u := by
  conv_lhs => rw [completeBellPoly]
/-- Explicit pattern-matching unfolding of `Combinatorics.completeBellPoly`. -/
theorem completeBellPoly_def (m : ℕ) (u : ℕ → R) :
    completeBellPoly m u = match m with
      | 0 => 1
      | k + 1 => ∑ j ∈ Finset.range (k + 1),
          (k.choose j : R) * u (j + 1) * completeBellPoly (k - j) u := by
  cases m with | zero => exact completeBellPoly_zero u | succ k => exact completeBellPoly_succ k u
/-- First complete Bell polynomial: $Y_1(u) = u_1$. -/
@[simp, grind =]
theorem completeBellPoly_one (u : ℕ → R) : completeBellPoly 1 u = u 1 := by
  rw [completeBellPoly_succ, Finset.sum_range_one]; simp
/-- Second complete Bell polynomial: $Y_2(u) = u_2 + u_1^2$. -/
theorem completeBellPoly_two (u : ℕ → R) : completeBellPoly 2 u = u 2 + u 1 ^ 2 := by
  rw [completeBellPoly_succ, Finset.sum_range_succ, Finset.sum_range_one]
  simp [completeBellPoly_one]; ring
/-- Third complete Bell polynomial: $Y_3(u) = u_3 + 3 u_2 u_1 + u_1^3$. -/
theorem completeBellPoly_three (u : ℕ → R) :
    completeBellPoly 3 u = u 3 + 3 * u 2 * u 1 + u 1 ^ 3 := by
  rw [completeBellPoly_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [Nat.choose_zero_right, Nat.cast_one, Nat.sub_zero, Nat.choose_one_right,
    Nat.cast_ofNat, show 2 - 1 = 1 from rfl, Nat.choose_self, Nat.sub_self,
    completeBellPoly_zero, completeBellPoly_one, completeBellPoly_two]; ring

/-- Fourth complete Bell polynomial:
$Y_4(u) = u_4 + 4 u_3 u_1 + 3 u_2^2 + 6 u_2 u_1^2 + u_1^4$. -/
theorem completeBellPoly_four (u : ℕ → R) :
    completeBellPoly 4 u = u 4 + 4 * u 3 * u 1 + 3 * u 2 ^ 2 + 6 * u 2 * u 1 ^ 2 + u 1 ^ 4 := by
  rw [completeBellPoly_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one, show (Nat.choose 3 1 : R) = 3 by norm_num,
    show (Nat.choose 3 2 : R) = 3 by norm_num]
  simp only [Nat.choose_zero_right, Nat.cast_one, Nat.sub_zero, show 3 - 1 = 2 from rfl,
    show 3 - 2 = 1 from rfl, Nat.choose_self, Nat.sub_self, completeBellPoly_zero,
    completeBellPoly_one, completeBellPoly_two, completeBellPoly_three]; ring

/-- Fifth complete Bell polynomial:
$Y_5(u) = u_5 + 5 u_4 u_1 + 10 u_3 u_2 + 10 u_3 u_1^2 + 15 u_2^2 u_1 + 10 u_2 u_1^3 + u_1^5$. -/
theorem completeBellPoly_five (u : ℕ → R) :
    completeBellPoly 5 u = u 5 + 5 * u 4 * u 1 + 10 * u 3 * u 2 + 10 * u 3 * u 1 ^ 2 +
      15 * u 2 ^ 2 * u 1 + 10 * u 2 * u 1 ^ 3 + u 1 ^ 5 := by
  rw [completeBellPoly_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_one,
    show (Nat.choose 4 1 : R) = 4 by rw [show Nat.choose 4 1 = 4 by decide]; norm_num,
    show (Nat.choose 4 2 : R) = 6 by rw [show Nat.choose 4 2 = 6 by decide]; norm_num,
    show (Nat.choose 4 3 : R) = 4 by rw [show Nat.choose 4 3 = 4 by decide]; norm_num]
  simp only [Nat.choose_zero_right, Nat.cast_one, Nat.sub_zero, show 4 - 1 = 3 from rfl,
    show 4 - 2 = 2 from rfl, show 4 - 3 = 1 from rfl, Nat.choose_self, Nat.sub_self,
    completeBellPoly_zero, completeBellPoly_one, completeBellPoly_two, completeBellPoly_three,
    completeBellPoly_four]; ring

/-- Ring homomorphisms commute with `Combinatorics.completeBellPoly`. -/
theorem map_completeBellPoly {S : Type*} [CommSemiring S] (f : R →+* S) (m : ℕ) (u : ℕ → R) :
    f (completeBellPoly m u) = completeBellPoly m (fun j ↦ f (u j)) := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    cases m with
    | zero => simp
    | succ k =>
      rw [completeBellPoly_succ, completeBellPoly_succ, map_sum]
      exact Finset.sum_congr rfl fun j hj ↦ by
        rw [map_mul, map_mul, map_natCast, ih (k - j) (by have := Finset.mem_range.mp hj; omega)]
/-- Support congruence: $Y_m(u)$ depends only on $u_1, \dots, u_m$. -/
theorem completeBellPoly_congr {m : ℕ} {u v : ℕ → R} (h : ∀ j, 1 ≤ j → j ≤ m → u j = v j) :
    completeBellPoly m u = completeBellPoly m v := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    cases m with
    | zero => simp
    | succ k =>
      rw [completeBellPoly_succ, completeBellPoly_succ]
      exact Finset.sum_congr rfl fun j hj ↦ by
        have hjk := Finset.mem_range.mp hj
        rw [h (j + 1) (Nat.succ_pos j) (by omega),
          ih (k - j) (by omega) fun r hr1 hr2 ↦ h r hr1 (by omega)]
private def bellSigmaEquiv (n : ℕ) :
    (Σ j : Fin n.succ, {p : (n + 1).Partition // (j + 1 : ℕ) ∈ p.parts}) ≃
      Σ p : (n + 1).Partition, p.parts.toFinset where
  toFun x := ⟨x.2.1, ⟨x.1 + 1, Multiset.mem_toFinset.mpr x.2.2⟩⟩
  invFun x := ⟨⟨x.2.1 - 1, Nat.lt_succ_of_le (Nat.sub_le_of_le_add <|
    (Nat.Partition.le_of_mem_parts (Multiset.mem_toFinset.mp x.2.2)).trans (by omega))⟩,
    ⟨x.1, by simpa [Nat.sub_add_cancel (x.1.parts_pos (Multiset.mem_toFinset.mp x.2.2))]
      using Multiset.mem_toFinset.mp x.2.2⟩⟩
  left_inv x := by cases x; simp
  right_inv x := by
    rcases x with ⟨p, ⟨a, ha⟩⟩
    simp [Nat.sub_add_cancel (p.parts_pos (Multiset.mem_toFinset.mp ha))]
/-- **Partition-sum representation of complete exponential Bell polynomials**:
$Y_m(u) = \sum_{p \vdash m} \mathrm{bell}(p) \prod_{r \in p} u_r$. -/
theorem completeBellPoly_eq_sum_partition (m : ℕ) (u : ℕ → R) :
    completeBellPoly m u = ∑ p : Nat.Partition m, (p.parts.bell : R) * (p.parts.map u).prod := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    cases m with
    | zero => simp
    | succ n =>
      rw [completeBellPoly_succ]
      calc ∑ j ∈ Finset.range (n + 1),
              (n.choose j : R) * u (j + 1) * completeBellPoly (n - j) u
          = ∑ j ∈ Finset.range (n + 1), ∑ q : (n - j).Partition,
              (n.choose j : R) * (q.parts.bell : R) * (u (j + 1) * (q.parts.map u).prod) :=
            Finset.sum_congr rfl fun j hj ↦ by
              rw [ih (n - j) (by have := Finset.mem_range.mp hj; omega), Finset.mul_sum]
              exact Finset.sum_congr rfl fun _ _ ↦ by ring
        _ = ∑ j ∈ Finset.range (n + 1),
              ∑ p : {p : (n + 1).Partition // (j + 1 : ℕ) ∈ p.parts}, (n.choose j : R) *
                ((p.1.parts.erase (j + 1)).bell : R) * (p.1.parts.map u).prod :=
            Finset.sum_congr rfl fun j hj ↦ by
              have hjle := Finset.mem_range.mp hj; symm
              refine (show n + 1 - (j + 1) = n - j by omega) ▸ (Fintype.sum_equiv
                (Nat.Partition.partitionWithPartEquiv (Nat.succ_pos j) hjle) _ _ fun p ↦ ?_)
              have hprod : (p.1.parts.map u).prod =
                  u (j + 1) * ((p.1.parts.erase (j + 1)).map u).prod := by
                conv_lhs => rw [← Multiset.cons_erase p.2, Multiset.map_cons, Multiset.prod_cons]
              rw [Nat.Partition.partitionWithPartEquiv_apply_parts (Nat.succ_pos j) hjle p, ← hprod]
        _ = ∑ x : Σ p : (n + 1).Partition, p.parts.toFinset, (n.choose (x.2.1 - 1) : R) *
              ((x.1.parts.erase x.2.1).bell : R) * (x.1.parts.map u).prod := by
            rw [Finset.sum_range, ← Fintype.sum_sigma']
            exact Fintype.sum_equiv (bellSigmaEquiv n) _ _ fun _ ↦ by simp [bellSigmaEquiv]
        _ = ∑ p : (n + 1).Partition, (p.parts.bell : R) * (p.parts.map u).prod := by
            rw [Fintype.sum_sigma]
            refine Finset.sum_congr rfl fun p _ ↦ ?_; dsimp only
            rw [Finset.sum_coe_sort p.parts.toFinset (fun a ↦ (n.choose (a - 1) : R) *
              ((p.parts.erase a).bell : R) * (p.parts.map u).prod), ← Finset.sum_mul,
              Nat.bell_eq_sum_erase p, Nat.cast_sum]; simp only [Nat.cast_mul]
end CommSemiring

section CommRing

variable {R : Type*} [CommRing R]

/-- First-order inversion: $u_1 = Y_1(u)$. -/
theorem completeBellPoly_inv_one (u : ℕ → R) : u 1 = completeBellPoly 1 u :=
  (completeBellPoly_one u).symm
/-- Second-order inversion: $u_2 = Y_2(u) - Y_1(u)^2$. -/
theorem completeBellPoly_inv_two (u : ℕ → R) :
    u 2 = completeBellPoly 2 u - completeBellPoly 1 u ^ 2 := by
  rw [completeBellPoly_two, completeBellPoly_one]; ring
/-- Third-order inversion: $u_3 = Y_3(u) - 3 Y_2(u) Y_1(u) + 2 Y_1(u)^3$. -/
theorem completeBellPoly_inv_three (u : ℕ → R) :
    u 3 = completeBellPoly 3 u - 3 * completeBellPoly 2 u * completeBellPoly 1 u +
      2 * completeBellPoly 1 u ^ 3 := by
  rw [completeBellPoly_three, completeBellPoly_two, completeBellPoly_one]; ring
/-- Fourth-order inversion:
$u_4 = Y_4(u) - 4 Y_3(u) Y_1(u) - 3 Y_2(u)^2 + 12 Y_2(u) Y_1(u)^2 - 6 Y_1(u)^4$. -/
theorem completeBellPoly_inv_four (u : ℕ → R) :
    u 4 = completeBellPoly 4 u - 4 * completeBellPoly 3 u * completeBellPoly 1 u -
      3 * completeBellPoly 2 u ^ 2 + 12 * completeBellPoly 2 u * completeBellPoly 1 u ^ 2 -
      6 * completeBellPoly 1 u ^ 4 := by
  rw [completeBellPoly_four, completeBellPoly_three, completeBellPoly_two,
    completeBellPoly_one]; ring
/-- Fifth-order inversion: $u_5 = Y_5(u) - 5 Y_4(u) Y_1(u) - 10 Y_3(u) Y_2(u) +
20 Y_3(u) Y_1(u)^2 + 30 Y_2(u)^2 Y_1(u) - 60 Y_2(u) Y_1(u)^3 + 24 Y_1(u)^5$. -/
theorem completeBellPoly_inv_five (u : ℕ → R) :
    u 5 = completeBellPoly 5 u - 5 * completeBellPoly 4 u * completeBellPoly 1 u -
      10 * completeBellPoly 3 u * completeBellPoly 2 u +
      20 * completeBellPoly 3 u * completeBellPoly 1 u ^ 2 +
      30 * completeBellPoly 2 u ^ 2 * completeBellPoly 1 u -
      60 * completeBellPoly 2 u * completeBellPoly 1 u ^ 3 + 24 * completeBellPoly 1 u ^ 5 := by
  rw [completeBellPoly_five, completeBellPoly_four, completeBellPoly_three, completeBellPoly_two,
    completeBellPoly_one]; ring

private lemma partition_prod_Icc_eq_map_prod {S : Type*} [CommMonoid S]
    {m : ℕ} (p : Nat.Partition m) (f : ℕ → S) :
    (p.parts.map f).prod = ∏ r ∈ Finset.Icc 1 m, f r ^ p.parts.count r := by
  have hsub : p.parts.toFinset ⊆ Finset.Icc 1 m := fun r hr ↦
    Finset.mem_Icc.mpr ⟨p.parts_pos (Multiset.mem_toFinset.mp hr),
      p.le_of_mem_parts (Multiset.mem_toFinset.mp hr)⟩
  rw [Finset.prod_multiset_map_count]
  exact Finset.prod_subset hsub fun r _ hrnot ↦ by
    rw [Multiset.count_eq_zero.mpr (Multiset.mem_toFinset.not.mp hrnot), pow_zero]
private lemma partition_bell_eq_rat {m : ℕ} (p : Nat.Partition m) :
    (p.parts.bell : ℚ) =
      ((m.factorial : ℚ) / ∏ r ∈ Finset.Icc 1 m, ((p.parts.count r).factorial : ℚ)) *
        ∏ r ∈ Finset.Icc 1 m, (1 / (r.factorial : ℚ)) ^ p.parts.count r := by
  have hmul := Multiset.bell_mul_eq p.parts; rw [p.parts_sum] at hmul
  have hsub : p.parts.toFinset ⊆ Finset.Icc 1 m := fun r hr ↦
    Finset.mem_Icc.mpr ⟨p.parts_pos (Multiset.mem_toFinset.mp hr),
      p.le_of_mem_parts (Multiset.mem_toFinset.mp hr)⟩
  have hcnt : (∏ j ∈ p.parts.toFinset.erase 0, (p.parts.count j).factorial) =
      ∏ r ∈ Finset.Icc 1 m, (p.parts.count r).factorial := by
    rw [Finset.erase_eq_of_notMem fun h ↦ (p.parts_pos (Multiset.mem_toFinset.mp h)).ne' rfl]
    exact Finset.prod_subset hsub fun r _ hrnot ↦ by
      rw [Multiset.count_eq_zero.mpr (Multiset.mem_toFinset.not.mp hrnot), Nat.factorial_zero]
  rw [hcnt, partition_prod_Icc_eq_map_prod p Nat.factorial] at hmul
  have hC : ∏ r ∈ Finset.Icc 1 m, (r.factorial : ℚ) ^ p.parts.count r ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun _ _ ↦ pow_ne_zero _ (by positivity)
  have hB : ∏ r ∈ Finset.Icc 1 m, ((p.parts.count r).factorial : ℚ) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun _ _ ↦ by positivity
  rw [eq_div_of_mul_eq (mul_ne_zero hC hB) (show (p.parts.bell : ℚ) *
      ((∏ r ∈ Finset.Icc 1 m, (r.factorial : ℚ) ^ p.parts.count r) *
        ∏ r ∈ Finset.Icc 1 m, ((p.parts.count r).factorial : ℚ)) = (m.factorial : ℚ) from
      by exact_mod_cast (by simpa [mul_assoc] using hmul))]
  simp only [one_div, inv_pow, Finset.prod_inv_distrib]; field_simp [hC, hB]
/-- Factorial-quotient partition formula for `Combinatorics.completeBellPoly` over any commutative
$\mathbb{Q}$-algebra $R$. -/
theorem completeBellPoly_eq_sum_partition_ratSmul [Algebra ℚ R] (m : ℕ) (u : ℕ → R) :
    completeBellPoly m u =
      ∑ p : Nat.Partition m,
        algebraMap ℚ R
          ((m.factorial : ℚ) / ∏ r ∈ Finset.Icc 1 m, ((p.parts.count r).factorial : ℚ)) *
          ∏ r ∈ Finset.Icc 1 m,
            (algebraMap ℚ R (1 / (r.factorial : ℚ)) * u r) ^ p.parts.count r := by
  rw [completeBellPoly_eq_sum_partition]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [show (p.parts.bell : R) = algebraMap ℚ R (p.parts.bell : ℚ) by simp,
    partition_bell_eq_rat p, map_mul, map_prod, partition_prod_Icc_eq_map_prod p u,
    mul_assoc, ← Finset.prod_mul_distrib]
  exact congrArg _ (Finset.prod_congr rfl fun r _ ↦ by rw [map_pow, ← mul_pow])

/-- Exponential generating series identity for `Combinatorics.completeBellPoly` over any commutative
$\mathbb{Q}$-algebra $R$:
$[X^m] \exp\!\left(\sum_{j=1}^{\infty} u_j \frac{X^j}{j!}\right) = \frac{1}{m!} Y_m(u)$. -/
theorem coeff_exp_subst_eq_ratSmul_completeBellPoly [Algebra ℚ R] (m : ℕ) (u : ℕ → R) :
    PowerSeries.coeff m ((PowerSeries.exp R).subst
        (PowerSeries.mk fun j ↦ if j = 0 then 0 else (j.factorial : ℚ)⁻¹ • u j)) =
      (m.factorial : ℚ)⁻¹ • completeBellPoly m u := by
  let g : PowerSeries R := PowerSeries.mk fun j ↦ if j = 0 then 0 else (j.factorial : ℚ)⁻¹ • u j
  have hg0 : PowerSeries.constantCoeff g = 0 := by simp [g]
  have hsub : PowerSeries.HasSubst g := PowerSeries.HasSubst.of_constantCoeff_zero' hg0
  let F : PowerSeries R := (PowerSeries.exp R).subst g
  have hF0 : PowerSeries.constantCoeff F = 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_subst' hsub,
      finsum_eq_single _ 0]
    · simp
    · intro d hd; rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_pow, hg0, zero_pow hd,
        smul_zero]
  have hderiv : PowerSeries.derivative F = F * PowerSeries.derivative g := by
    rw [PowerSeries.derivative_subst hsub, PowerSeries.derivative_exp]
  have ha : ∀ k : ℕ, (k.factorial : R) * PowerSeries.coeff k F = completeBellPoly k u := fun k ↦ by
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      cases k with
      | zero => simp [PowerSeries.coeff_zero_eq_constantCoeff, hF0]
      | succ n =>
        rw [show ((n + 1).factorial : R) * PowerSeries.coeff (n + 1) F =
            (n.factorial : R) * PowerSeries.coeff n (F * PowerSeries.derivative g) by
          rw [← hderiv, PowerSeries.coeff_derivative, Nat.factorial_succ, Nat.cast_mul,
            Nat.cast_add_one]; ring,
          PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
          ← Finset.sum_range_reflect, Finset.mul_sum, completeBellPoly_succ]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hjn := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        have hdg : PowerSeries.coeff j (PowerSeries.derivative g) =
            algebraMap ℚ R (j.factorial : ℚ)⁻¹ * u (j + 1) := by
          rw [PowerSeries.coeff_derivative]; simp only [g, PowerSeries.coeff_mk,
            Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Algebra.smul_def]
          rw [mul_assoc, mul_comm (u (j + 1)), ← mul_assoc,
            show (j : R) + 1 = algebraMap ℚ R ((j : ℚ) + 1) by simp, ← map_mul,
            show ((j + 1).factorial : ℚ)⁻¹ * ((j : ℚ) + 1) = (j.factorial : ℚ)⁻¹ by
              rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add_one]; field_simp]
        have hjc : (j.factorial : R) * algebraMap ℚ R (j.factorial : ℚ)⁻¹ = 1 := by
          rw [show (j.factorial : R) = algebraMap ℚ R (j.factorial : ℚ) by simp, ← map_mul,
            mul_inv_cancel₀ (by positivity), map_one]
        rw [show n + 1 - 1 - j = n - j from rfl, Nat.sub_sub_self hjn, hdg,
          show (n.factorial : R) = (n.choose j : R) * (j.factorial : R) * ((n - j).factorial : R)
            by rw [← Nat.cast_mul, ← Nat.cast_mul, Nat.choose_mul_factorial_mul_factorial hjn],
          ← ih (n - j) (by omega)]
        calc (n.choose j : R) * (j.factorial : R) * ((n - j).factorial : R) *
              (PowerSeries.coeff (n - j) F * (algebraMap ℚ R (j.factorial : ℚ)⁻¹ * u (j + 1)))
            = (n.choose j : R) * ((j.factorial : R) * algebraMap ℚ R (j.factorial : ℚ)⁻¹) *
                u (j + 1) * (((n - j).factorial : R) * PowerSeries.coeff (n - j) F) := by ring
          _ = _ := by rw [hjc, mul_one]
  rw [← show (m.factorial : ℚ)⁻¹ • ((m.factorial : R) * PowerSeries.coeff m F) =
      PowerSeries.coeff m F by
    rw [Algebra.smul_def, ← mul_assoc, show (m.factorial : R) = algebraMap ℚ R (m.factorial : ℚ) by
      simp, ← map_mul, inv_mul_cancel₀ (by positivity), map_one, one_mul], ha m]

end CommRing
section Field
variable {R : Type*} [Field R] [Algebra ℚ R]
/-- Factorial-quotient partition formula over any field $R$ with `Algebra ℚ R`:
$Y_m(u) = \sum_{p \vdash m} \frac{m!}{k_1! \cdots k_m!} \prod_{r=1}^m (u_r / r!)^{k_r}$. -/
theorem completeBellPoly_eq_sum_partition_div_factorial (m : ℕ) (u : ℕ → R) :
    completeBellPoly m u =
      ∑ p : Nat.Partition m,
        ((m.factorial : R) / ∏ r ∈ Finset.Icc 1 m, ((p.parts.count r).factorial : R)) *
          ∏ r ∈ Finset.Icc 1 m, (u r / (r.factorial : R)) ^ p.parts.count r := by
  rw [completeBellPoly_eq_sum_partition_ratSmul m u]
  refine Finset.sum_congr rfl fun p _ ↦ ?_; congr 1
  · rw [map_div₀, map_natCast, map_prod]
    exact congrArg _ (Finset.prod_congr rfl fun r _ ↦ map_natCast _ _)
  · exact Finset.prod_congr rfl fun r _ ↦ by
      rw [map_div₀, map_one, map_natCast, one_div_mul_eq_div]
/-- Exponential generating series identity over a field $R$ with `Algebra ℚ R`:
$[X^m] \exp\!\left(\sum_{j=1}^{\infty} \frac{u_j}{j!} X^j\right) = \frac{Y_m(u)}{m!}$. -/
theorem coeff_exp_eq_completeBellPoly_div_factorial (m : ℕ) (u : ℕ → R) :
    PowerSeries.coeff m ((PowerSeries.exp R).subst
        (PowerSeries.mk fun j ↦ if j = 0 then 0 else u j / (j.factorial : R))) =
      completeBellPoly m u / (m.factorial : R) := by
  rw [show (PowerSeries.mk fun j ↦ if j = 0 then 0 else u j / (j.factorial : R)) =
      PowerSeries.mk fun j ↦ if j = 0 then 0 else (j.factorial : ℚ)⁻¹ • u j from by
    ext j; simp only [PowerSeries.coeff_mk]
    split_ifs with hj <;> [rfl; rw [Algebra.smul_def, map_inv₀, map_natCast, inv_mul_eq_div]],
    coeff_exp_subst_eq_ratSmul_completeBellPoly m u, Algebra.smul_def, map_inv₀, map_natCast,
    inv_mul_eq_div]
end Field
end Combinatorics

/-! ### Part 2: General moment–cumulant Bell relation and fifth cumulant -/
namespace ProbabilityTheory
open Combinatorics MeasureTheory _root_.ProbabilityTheory
variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → ℝ}
/-- **General moment–cumulant Bell relation**: on any probability space, if
$0 \in \mathrm{int}(\mathcal{D}_{X,\mu})$, then for every $m \in \mathbb{N}$,
$m_m(X; \mu) = Y_m(\kappa_1(X; \mu), \dots, \kappa_m(X; \mu))$. -/
theorem moment_eq_completeBellPoly_cumulant
    (hX : 0 ∈ interior (integrableExpSet X μ)) (m : ℕ) :
    moment X m μ = completeBellPoly m (fun j ↦ cumulant X j μ) := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    cases m with
    | zero => simp [moment_def]
    | succ n =>
      rw [moment_succ_eq_sum_moment_mul_cumulant hX n, completeBellPoly_succ]
      exact Finset.sum_congr rfl fun j hj ↦ by
        rw [ih (n - j) (by have := Finset.mem_range.mp hj; omega)]; ring
/-- **Fifth cumulant in raw moments**:
$\kappa_5(X; \mu) = m_5 - 5 m_4 m_1 - 10 m_3 m_2 + 20 m_3 m_1^2 + 30 m_2^2 m_1 -
60 m_2 m_1^3 + 24 m_1^5$ whenever $0 \in \mathrm{int}(\mathcal{D}_{X,\mu})$. -/
theorem cumulant_five_eq_moment (hX : 0 ∈ interior (integrableExpSet X μ)) :
    cumulant X 5 μ =
      moment X 5 μ - 5 * moment X 4 μ * moment X 1 μ - 10 * moment X 3 μ * moment X 2 μ +
        20 * moment X 3 μ * moment X 1 μ ^ 2 + 30 * moment X 2 μ ^ 2 * moment X 1 μ -
        60 * moment X 2 μ * moment X 1 μ ^ 3 + 24 * moment X 1 μ ^ 5 := by
  have hinv := completeBellPoly_inv_five (fun j ↦ cumulant X j μ)
  simp_rw [← moment_eq_completeBellPoly_cumulant hX] at hinv; exact hinv
end ProbabilityTheory

/-! ### Part 3: Complex PGF logarithmic derivative and iterated derivatives -/
namespace QSeries
section ComplexPGF
/-- Uchimura's complex probability generating function
$G(e^z, q) = (q; q)_\infty / (e^z q; q)_\infty$. -/
noncomputable def uchimuraComplexPGF (q z : ℂ) : ℂ :=
  TauCeti.qPochhammerInf q q / TauCeti.qPochhammerInf (Complex.exp z * q) q
/-- Explicit quotient definition of `QSeries.uchimuraComplexPGF`. -/
theorem uchimuraComplexPGF_def (q z : ℂ) : uchimuraComplexPGF q z =
    TauCeti.qPochhammerInf q q / TauCeti.qPochhammerInf (Complex.exp z * q) q := rfl
/-- Normalization at $z = 0$: `uchimuraComplexPGF q 0 = 1` for $\lVert q \rVert < 1$. -/
@[simp, grind =]
theorem uchimuraComplexPGF_zero {q : ℂ} (hq : ‖q‖ < 1) : uchimuraComplexPGF q 0 = 1 := by
  rw [uchimuraComplexPGF_def, Complex.exp_zero, one_mul,
    div_self (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hq)]

private lemma ofReal_tprod_complex (f : ℕ → ℝ) :
    ((∏' n : ℕ, f n : ℝ) : ℂ) = ∏' n : ℕ, (f n : ℂ) := by
  by_cases hf : Multipliable f
  · exact ((hf.hasProd.map Complex.ofRealHom Complex.continuous_ofReal).tprod_eq).symm
  · have hg : ¬ Multipliable fun n : ℕ ↦ (f n : ℂ) := fun ⟨L, hL⟩ ↦ by
      have hre := (Complex.continuous_re.tendsto L).comp hL
      rw [show Complex.re ∘ (fun s : Finset ℕ ↦ ∏ n ∈ s, (f n : ℂ)) =
          fun s ↦ ∏ n ∈ s, f n from funext fun _ ↦ by
        simp only [Function.comp_def, ← Complex.ofReal_prod, Complex.ofReal_re]] at hre
      exact hf ⟨L.re, hre⟩
    rw [tprod_eq_one_of_not_multipliable hf, tprod_eq_one_of_not_multipliable hg,
      Complex.ofReal_one]
private lemma qPochhammerInf_ofReal_eq (a q : ℝ) :
    ((TauCeti.qPochhammerInf a q : ℝ) : ℂ) = TauCeti.qPochhammerInf (a : ℂ) (q : ℂ) := by
  rw [TauCeti.qPochhammerInf_def, TauCeti.qPochhammerInf_def]; push_cast; rw [ofReal_tprod_complex]
  exact congrArg _ (tprod_congr fun n ↦ by push_cast; rfl)
/-- Real-axis compatibility of `QSeries.uchimuraComplexPGF`. -/
theorem uchimuraComplexPGF_ofReal (q t : ℝ) :
    uchimuraComplexPGF (q : ℂ) (t : ℂ) =
      ((TauCeti.qPochhammerInf q q / TauCeti.qPochhammerInf (Real.exp t * q) q : ℝ) : ℂ) := by
  rw [uchimuraComplexPGF_def]; push_cast
  rw [← Complex.ofReal_exp, ← Complex.ofReal_mul, ← qPochhammerInf_ofReal_eq,
    ← qPochhammerInf_ofReal_eq]
private lemma norm_exp_mul_lt_one {q z : ℂ} {r : ℝ} (hqr : ‖q‖ * Real.exp r < 1)
    (hz : z ∈ Metric.ball (0 : ℂ) r) : ‖Complex.exp z * q‖ < 1 := by
  rw [norm_mul, Complex.norm_exp, mul_comm]
  exact (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    ((Complex.re_le_norm z).trans_lt (by simpa [dist_zero_right] using hz)).le)
    (norm_nonneg q)).trans_lt hqr
/-- Nonvanishing of `QSeries.uchimuraComplexPGF q` on `Metric.ball 0 r` whenever
$\lVert q \rVert < 1$ and $\lVert q \rVert e^r < 1$. -/
theorem uchimuraComplexPGF_ne_zero {q : ℂ} (hq : ‖q‖ < 1) {r : ℝ}
    (hqr : ‖q‖ * Real.exp r < 1) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) r) :
    uchimuraComplexPGF q z ≠ 0 :=
  div_ne_zero (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hq)
    (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq (norm_exp_mul_lt_one hqr hz))
/-- Holomorphy of `QSeries.uchimuraComplexPGF q` on `Metric.ball 0 r` whenever
$\lVert q \rVert < 1$ and $\lVert q \rVert e^r < 1$. -/
theorem differentiableOn_uchimuraComplexPGF {q : ℂ} (hq : ‖q‖ < 1) {r : ℝ}
    (hqr : ‖q‖ * Real.exp r < 1) :
    DifferentiableOn ℂ (uchimuraComplexPGF q) (Metric.ball (0 : ℂ) r) := by
  rw [show uchimuraComplexPGF q = fun z ↦
      TauCeti.qPochhammerInf q q / TauCeti.qPochhammerInf (Complex.exp z * q) q from
    funext (uchimuraComplexPGF_def q)]
  exact (differentiableOn_const _).div
    (((TauCeti.differentiable_qPochhammerInf_left hq).comp
      (Complex.differentiable_exp.mul_const q)).differentiableOn)
    fun z hz ↦ TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq (norm_exp_mul_lt_one hqr hz)
private lemma qPochhammerInf_exp_mul_eq_tprod {q : ℂ} (hq : ‖q‖ < 1) (z : ℂ) :
    TauCeti.qPochhammerInf (Complex.exp z * q) q =
      ∏' n : ℕ, (1 - q ^ (n + 1) * Complex.exp z) := by
  rw [TauCeti.qPochhammerInf_def]
  have hmult : Multipliable fun n : ℕ ↦ 1 - q ^ (n + 1 + 1) * Complex.exp z :=
    (TauCeti.multipliable_one_sub_pow_mul hq (q * Complex.exp z)).congr fun _ ↦ by ring
  rw [tprod_eq_zero_mul' (f := fun n : ℕ ↦ 1 - q ^ (n + 1) * Complex.exp z) hmult]
  congr 1; · simp only [zero_add, pow_one]; ring
  · exact tprod_congr fun _ ↦ by ring
private lemma summable_norm_succ_pow_mul_real_geometric {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1)
    (j : ℕ) : Summable fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) ^ j * a ^ (k + 1) :=
  (summable_nat_add_iff (f := fun k : ℕ ↦ (k : ℝ) ^ j * a ^ k) 1).mpr
    (summable_pow_mul_geometric_of_norm_lt_one j (by simpa [Real.norm_of_nonneg ha0] using ha1))

/-- **Logarithmic derivative of Uchimura's complex PGF**: for $\lVert q \rVert < 1$,
$\lVert q \rVert e^r < 1$, and $z \in B(0, r)$,
$\frac{d}{dz}\log G(e^z, q) = \sum_{k=1}^{\infty} \frac{q^k}{1 - q^k} e^{k z}$. -/
theorem logDeriv_uchimuraComplexPGF {q : ℂ} (hq : ‖q‖ < 1) {r : ℝ}
    (hqr : ‖q‖ * Real.exp r < 1) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) r) :
    logDeriv (uchimuraComplexPGF q) z =
      ∑' k : ℕ, q ^ (k + 1) / (1 - q ^ (k + 1)) * Complex.exp ((k + 1 : ℕ) * z) := by
  let f : ℕ → ℂ → ℂ := fun n w ↦ 1 - q ^ (n + 1) * Complex.exp w
  have hden_eq : (fun w ↦ TauCeti.qPochhammerInf (Complex.exp w * q) q) =
      fun w ↦ ∏' n : ℕ, f n w := funext (qPochhammerInf_exp_mul_eq_tprod hq)
  have hden_ne : TauCeti.qPochhammerInf (Complex.exp z * q) q ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq (norm_exp_mul_lt_one hqr hz)
  have hxz : ‖q‖ * ‖Complex.exp z‖ < 1 := by
    rw [mul_comm, ← norm_mul]; exact norm_exp_mul_lt_one hqr hz
  have hpow_le : ∀ n : ℕ, ‖q ^ (n + 1) * Complex.exp z‖ ≤ ‖q‖ * ‖Complex.exp z‖ := fun n ↦ by
    rw [norm_mul, norm_pow]
    exact mul_le_mul_of_nonneg_right
      (pow_le_of_le_one (norm_nonneg q) hq.le n.succ_ne_zero) (norm_nonneg _)
  have hf_logDeriv : ∀ n : ℕ,
      logDeriv (f n) z = -(q ^ (n + 1) * Complex.exp z / (1 - q ^ (n + 1) * Complex.exp z)) :=
    fun n ↦ by
      have hd : HasDerivAt (f n) (-q ^ (n + 1) * Complex.exp z) z := by
        simpa [f] using ((Complex.hasDerivAt_exp z).const_mul (q ^ (n + 1))).const_sub 1
      rw [logDeriv_apply, hd.deriv]; simp [f, neg_div]
  have hbound : ∀ n : ℕ, ‖q‖ ^ (n + 1) * ‖Complex.exp z‖ /
      (1 - ‖q‖ ^ (n + 1) * ‖Complex.exp z‖) ≤
      ‖Complex.exp z‖ / (1 - ‖q‖ * ‖Complex.exp z‖) * ‖q‖ ^ (n + 1) := fun n ↦ by
    calc ‖q‖ ^ (n + 1) * ‖Complex.exp z‖ / (1 - ‖q‖ ^ (n + 1) * ‖Complex.exp z‖)
        ≤ ‖q‖ ^ (n + 1) * ‖Complex.exp z‖ / (1 - ‖q‖ * ‖Complex.exp z‖) :=
          div_le_div_of_nonneg_left (by positivity) (sub_pos.mpr hxz)
            (sub_le_sub_left (by simpa [norm_mul, norm_pow] using hpow_le n) 1)
      _ = ‖Complex.exp z‖ / (1 - ‖q‖ * ‖Complex.exp z‖) * ‖q‖ ^ (n + 1) := by ring
  have hmult_loc : MultipliableLocallyUniformlyOn f (Metric.ball (0 : ℂ) r) := by
    rw [show f = fun n w ↦ 1 + (-q ^ (n + 1) * Complex.exp w) by ext n w; simp [f, sub_eq_add_neg]]
    exact Summable.multipliableLocallyUniformlyOn_nat_one_add
      (u := fun n ↦ Real.exp r * ‖q‖ ^ (n + 1)) Metric.isOpen_ball
      ((summable_geometric_of_lt_one (norm_nonneg q) hq).comp_injective
        Nat.succ_injective |>.mul_left (Real.exp r))
      (Filter.Eventually.of_forall fun n w hw ↦ by
        rw [norm_mul, norm_neg, norm_pow, Complex.norm_exp, mul_comm]
        exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
          ((Complex.re_le_norm w).trans_lt (by simpa [dist_zero_right] using hw)).le)
          (pow_nonneg (norm_nonneg q) _)) (fun _ ↦ by fun_prop)
  have htprod_log : logDeriv (uchimuraComplexPGF q) z =
      ∑' n : ℕ, q ^ (n + 1) * Complex.exp z / (1 - q ^ (n + 1) * Complex.exp z) := by
    have hnum_ne : (fun _ : ℂ ↦ TauCeti.qPochhammerInf q q) z ≠ 0 :=
      TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hq
    have hden_diff :
        DifferentiableAt ℂ (fun w ↦ TauCeti.qPochhammerInf (Complex.exp w * q) q) z :=
      ((TauCeti.differentiable_qPochhammerInf_left hq).comp
        (Complex.differentiable_exp.mul_const q)) z
    have hlog_neg : logDeriv (uchimuraComplexPGF q) z = - logDeriv (fun w ↦ ∏' n : ℕ, f n w) z := by
      rw [show uchimuraComplexPGF q = fun w ↦
          TauCeti.qPochhammerInf q q / TauCeti.qPochhammerInf (Complex.exp w * q) q from
          funext (uchimuraComplexPGF_def q),
        logDeriv_fun_div z hnum_ne hden_ne (differentiableAt_const _) hden_diff,
        logDeriv_const, Pi.zero_apply, zero_sub, hden_eq]
    have hsum_log : Summable fun n : ℕ ↦ logDeriv (f n) z := by
      refine Summable.of_norm_bounded ((summable_geometric_of_lt_one (norm_nonneg q)
        hq).comp_injective Nat.succ_injective |>.mul_left
        (‖Complex.exp z‖ / (1 - ‖q‖ * ‖Complex.exp z‖))) fun n ↦ ?_
      rw [hf_logDeriv, norm_neg, norm_div, norm_mul, norm_pow]
      exact (div_le_div_of_nonneg_left (by positivity)
        (sub_pos.mpr (by simpa [norm_mul, norm_pow] using (hpow_le n).trans_lt hxz))
        (by simpa [norm_mul, norm_pow] using
          norm_sub_norm_le 1 (q ^ (n + 1) * Complex.exp z))).trans (hbound n)
    rw [hlog_neg, logDeriv_tprod_eq_tsum Metric.isOpen_ball hz (fun n h ↦ by
        have hle := (hpow_le n).trans_lt hxz; rw [← sub_eq_zero.mp h, norm_one] at hle
        exact lt_irrefl 1 hle) (fun _ ↦ by fun_prop) hsum_log hmult_loc
      (by rw [← congrFun hden_eq z]; exact hden_ne)]
    simp_rw [hf_logDeriv, tsum_neg, neg_neg]
  rw [htprod_log]
  let G : ℕ → ℕ → ℂ := fun n k ↦ (q ^ (n + 1) * Complex.exp z) ^ (k + 1)
  have hG : Summable (Function.uncurry G) := by
    refine Summable.of_norm ((summable_prod_of_nonneg fun _ ↦ norm_nonneg _).2 ⟨fun n ↦
      ((summable_geometric_of_lt_one (norm_nonneg _) ((hpow_le n).trans_lt hxz)).comp_injective
        Nat.succ_injective).congr fun k ↦ by simp [G, norm_pow], ?_⟩)
    refine Summable.of_nonneg_of_le (fun _ ↦ tsum_nonneg fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      ((summable_geometric_of_lt_one (norm_nonneg q) hq).comp_injective
        Nat.succ_injective |>.mul_left (‖Complex.exp z‖ / (1 - ‖q‖ * ‖Complex.exp z‖)))
    dsimp only [Function.uncurry]
    rw [show (fun k : ℕ ↦ ‖G n k‖) =
        fun k ↦ ‖q ^ (n + 1) * Complex.exp z‖ * ‖q ^ (n + 1) * Complex.exp z‖ ^ k by
      ext k; simp [G, norm_pow, pow_succ'], tsum_mul_left,
      tsum_geometric_of_lt_one (norm_nonneg _) ((hpow_le n).trans_lt hxz), norm_mul, norm_pow,
      div_eq_mul_inv]
    exact hbound n
  rw [show (∑' n : ℕ, q ^ (n + 1) * Complex.exp z / (1 - q ^ (n + 1) * Complex.exp z)) =
      ∑' n : ℕ, ∑' k : ℕ, G n k from tsum_congr fun n ↦ by
    rw [show (fun k : ℕ ↦ G n k) =
        fun k ↦ (q ^ (n + 1) * Complex.exp z) * (q ^ (n + 1) * Complex.exp z) ^ k by
      ext k; simp [G, pow_succ'], tsum_mul_left,
      tsum_geometric_of_norm_lt_one ((hpow_le n).trans_lt hxz), div_eq_mul_inv], ← hG.tsum_comm]
  refine tsum_congr fun k ↦ ?_
  have hlt : ‖q ^ (k + 1)‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq k.succ_ne_zero
  rw [show (fun n : ℕ ↦ G n k) =
      fun n ↦ (q ^ (k + 1) * Complex.exp ((k + 1 : ℕ) * z)) * (q ^ (k + 1)) ^ n by
    ext n; dsimp only [G]
    rw [mul_pow, ← Complex.exp_nat_mul, ← pow_mul, ← pow_mul, mul_comm (n + 1) (k + 1),
      Nat.mul_succ, pow_add]; ring, tsum_mul_left, tsum_geometric_of_norm_lt_one hlt]; ring
private lemma summable_exp_bound {c : ℕ → ℂ} {C a r : ℝ} (ha0 : 0 ≤ a) (har : a * Real.exp r < 1)
    (hc : ∀ k : ℕ, ‖c k‖ ≤ C * a ^ (k + 1)) (j : ℕ) :
    Summable fun k : ℕ ↦ ‖c k‖ * ((k + 1 : ℕ) : ℝ) ^ j * Real.exp ((k + 1 : ℕ) * r) := by
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_)
    ((summable_norm_succ_pow_mul_real_geometric (mul_nonneg ha0 (Real.exp_pos r).le) har
      j).mul_left C)
  calc ‖c k‖ * ((k + 1 : ℕ) : ℝ) ^ j * Real.exp ((k + 1 : ℕ) * r)
      ≤ (C * a ^ (k + 1)) * ((k + 1 : ℕ) : ℝ) ^ j * Real.exp ((k + 1 : ℕ) * r) := by
        gcongr; exact hc k
    _ = C * (((k + 1 : ℕ) : ℝ) ^ j * (a * Real.exp r) ^ (k + 1)) := by
        rw [mul_pow, ← Real.exp_nat_mul]; ring
private lemma iteratedDeriv_tsum_mul_exp {c : ℕ → ℂ} {r : ℝ}
    (hc : ∀ j : ℕ,
      Summable fun k : ℕ ↦ ‖c k‖ * ((k + 1 : ℕ) : ℝ) ^ j * Real.exp ((k + 1 : ℕ) * r))
    (n : ℕ) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) r) :
    iteratedDeriv n (fun w : ℂ ↦ ∑' k : ℕ, c k * Complex.exp ((k + 1 : ℕ) * w)) z =
      ∑' k : ℕ, c k * ((k + 1 : ℕ) : ℂ) ^ n * Complex.exp ((k + 1 : ℕ) * z) := by
  induction n generalizing z with
  | zero => simp
  | succ n ih =>
    have hev : iteratedDeriv n (fun w : ℂ ↦ ∑' k : ℕ, c k * Complex.exp ((k + 1 : ℕ) * w))
        =ᶠ[𝓝 z] fun w : ℂ ↦
          ∑' k : ℕ, c k * ((k + 1 : ℕ) : ℂ) ^ n * Complex.exp ((k + 1 : ℕ) * w) :=
      Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hz) fun _ hw ↦ ih hw
    rw [iteratedDeriv_succ, hev.deriv_eq, ← (Complex.hasSum_deriv_of_summable_norm (hc n)
      (F := fun k w ↦ c k * ((k + 1 : ℕ) : ℂ) ^ n * Complex.exp ((k + 1 : ℕ) * w))
      (fun _ ↦ by fun_prop) Metric.isOpen_ball (fun k w hw ↦ by
        rw [norm_mul, norm_mul, norm_pow, Complex.norm_natCast, Complex.norm_exp, Complex.mul_re,
          Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero]
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
          ((Complex.re_le_norm w).trans_lt (by simpa [dist_zero_right] using hw)).le
          (Nat.cast_nonneg _))) (by positivity)) hz).tsum_eq]
    refine tsum_congr fun k ↦ HasDerivAt.deriv ?_
    have hlin : HasDerivAt (fun w : ℂ ↦ ((k + 1 : ℕ) : ℂ) * w) ((k + 1 : ℕ) : ℂ) z := by
      simpa only [mul_one] using (hasDerivAt_id' z).const_mul ((k + 1 : ℕ) : ℂ)
    refine (((Complex.hasDerivAt_exp (((k + 1 : ℕ) : ℂ) * z)).comp z hlin).const_mul
      (c k * ((k + 1 : ℕ) : ℂ) ^ n)).congr_deriv ?_
    rw [pow_succ']; ring
private lemma exists_pos_norm_mul_exp_lt_one {q : ℂ} (hq : ‖q‖ < 1) :
    ∃ r : ℝ, 0 < r ∧ ‖q‖ * Real.exp r < 1 := by
  have htend : Filter.Tendsto (fun r : ℝ ↦ ‖q‖ * Real.exp r) (𝓝 0) (𝓝 ‖q‖) := by
    simpa using tendsto_const_nhds.mul (Real.continuous_exp.tendsto 0)
  rcases Metric.nhds_basis_ball.eventually_iff.mp (htend.eventually (gt_mem_nhds hq)) with
    ⟨δ, hδ0, hδ⟩
  refine ⟨δ / 2, half_pos hδ0, hδ ?_⟩
  rw [Metric.mem_ball, dist_zero_right, Real.norm_of_nonneg (half_pos hδ0).le]
  exact half_lt_self hδ0
/-- **Iterated derivatives of `logDeriv (uchimuraComplexPGF q)` at $0$**:
for $\lVert q \rVert < 1$, $r > 0$, $\lVert q \rVert e^r < 1$, and $m \ge 1$,
$(\log G(e^z, q))^{(m)}(0) = K_m(q)$. -/
theorem iteratedDeriv_logDeriv_uchimuraComplexPGF {q : ℂ} (hq : ‖q‖ < 1) {r : ℝ} (hr : 0 < r)
    (hqr : ‖q‖ * Real.exp r < 1) {m : ℕ} (hm : 1 ≤ m) :
    iteratedDeriv (m - 1) (logDeriv (uchimuraComplexPGF q)) 0 = divisorGenSeries m q := by
  have hev : logDeriv (uchimuraComplexPGF q) =ᶠ[𝓝 (0 : ℂ)]
      fun w : ℂ ↦ ∑' k : ℕ, q ^ (k + 1) / (1 - q ^ (k + 1)) * Complex.exp ((k + 1 : ℕ) * w) :=
    Filter.eventually_of_mem (Metric.ball_mem_nhds (0 : ℂ) hr)
      fun _ hw ↦ logDeriv_uchimuraComplexPGF hq hqr hw
  have h1q : 0 < 1 - ‖q‖ := sub_pos.mpr hq
  have hc : ∀ j : ℕ, Summable fun k : ℕ ↦ ‖q ^ (k + 1) / (1 - q ^ (k + 1))‖ *
      ((k + 1 : ℕ) : ℝ) ^ j * Real.exp ((k + 1 : ℕ) * r) :=
    summable_exp_bound (norm_nonneg q) hqr fun k ↦ by
      have hpow : ‖q ^ (k + 1)‖ ≤ ‖q‖ := by
        rw [norm_pow]; exact pow_le_of_le_one (norm_nonneg q) hq.le k.succ_ne_zero
      rw [norm_div, norm_pow, div_eq_mul_inv, mul_comm (1 - ‖q‖)⁻¹]
      exact mul_le_mul_of_nonneg_left (inv_anti₀ h1q ((sub_le_sub_left hpow 1).trans
        (by simpa using norm_sub_norm_le 1 (q ^ (k + 1))))) (pow_nonneg (norm_nonneg q) _)
  rw [hev.iteratedDeriv_eq (m - 1), iteratedDeriv_tsum_mul_exp hc (m - 1) (Metric.mem_ball_self hr),
    ← tsum_divisorGenSeries_lambert hm hq]
  exact tsum_congr fun k ↦ by simp only [mul_zero, Complex.exp_zero, mul_one]; ring
private lemma differentiableOn_logDeriv_uchimuraComplexPGF {q : ℂ} (hq : ‖q‖ < 1) {r : ℝ}
    (hqr : ‖q‖ * Real.exp r < 1) :
    DifferentiableOn ℂ (logDeriv (uchimuraComplexPGF q)) (Metric.ball (0 : ℂ) r) := by
  have hd := differentiableOn_uchimuraComplexPGF hq hqr
  rw [show logDeriv (uchimuraComplexPGF q) = fun z ↦
      deriv (uchimuraComplexPGF q) z / uchimuraComplexPGF q z from funext (logDeriv_apply _)]
  exact (hd.deriv Metric.isOpen_ball).div hd fun z hz ↦ uchimuraComplexPGF_ne_zero hq hqr hz
/-- **Iterated derivatives of Uchimura's complex PGF at $0$ recover Uchimura moment series**:
for $\lVert q \rVert < 1$ and $m \ge 1$, $G^{(m)}(1, q) = M_m(q)$. -/
theorem iteratedDeriv_uchimuraComplexPGF_zero {q : ℂ} (hq : ‖q‖ < 1) {m : ℕ} (hm : 1 ≤ m) :
    iteratedDeriv m (uchimuraComplexPGF q) 0 = uchimuraMomentSeries m q := by
  obtain ⟨r, hr, hqr⟩ := exists_pos_norm_mul_exp_lt_one hq
  let b : ℕ → ℂ := fun n ↦ q ^ (n + 1) * TauCeti.qPochhammerInf (q ^ (n + 2)) q
  have hexp : uchimuraComplexPGF q =ᶠ[𝓝 (0 : ℂ)]
      fun w : ℂ ↦ TauCeti.qPochhammerInf q q + ∑' n : ℕ, b n * Complex.exp ((n + 1 : ℕ) * w) :=
    Filter.eventually_of_mem (Metric.ball_mem_nhds (0 : ℂ) hr) fun w hw ↦ by
      have hxw := norm_exp_mul_lt_one hqr hw
      rw [uchimuraComplexPGF_def, ← tsum_uchimura_pgf hq hxw,
        (summable_uchimuraPGFTerm hq hxw).tsum_eq_zero_add]
      simp only [pow_zero, one_mul, zero_add, pow_one]
      exact congrArg _ (tsum_congr fun n ↦ by rw [← Complex.exp_nat_mul]; simp only [b]; ring)
  have hc : ∀ j : ℕ,
      Summable fun n : ℕ ↦ ‖b n‖ * ((n + 1 : ℕ) : ℝ) ^ j * Real.exp ((n + 1 : ℕ) * r) :=
    summable_exp_bound (C := 2 * Real.exp (‖q‖ / (1 - ‖q‖))) (norm_nonneg q) hqr fun n ↦ by
      rw [show b n = q ^ (n + 1) * TauCeti.qPochhammerInf (q ^ (n + 2)) q from rfl, norm_mul,
        norm_pow, mul_comm (2 * Real.exp _)]
      exact mul_le_mul_of_nonneg_left (norm_qPochhammerInf_pow_le hq (n + 1))
        (pow_nonneg (norm_nonneg q) _)
  have hdiff_s : DifferentiableOn ℂ
      (fun w : ℂ ↦ ∑' n : ℕ, b n * Complex.exp ((n + 1 : ℕ) * w)) (Metric.ball (0 : ℂ) r) :=
    Complex.differentiableOn_tsum_of_summable_norm (hc 0) (fun _ ↦ by fun_prop)
      Metric.isOpen_ball fun n w hw ↦ by
        rw [norm_mul, Complex.norm_exp, Complex.mul_re, Complex.natCast_re, Complex.natCast_im,
          zero_mul, sub_zero, pow_zero, mul_one]
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
          ((Complex.re_le_norm w).trans_lt (by simpa [dist_zero_right] using hw)).le
          (Nat.cast_nonneg _))) (norm_nonneg _)
  rw [hexp.iteratedDeriv_eq m, iteratedDeriv_fun_add contDiffAt_const
      ((hdiff_s.contDiffOn Metric.isOpen_ball).contDiffAt (Metric.ball_mem_nhds 0 hr)),
    iteratedDeriv_const, ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega)), zero_add,
    iteratedDeriv_tsum_mul_exp hc m (Metric.mem_ball_self hr), uchimuraMomentSeries_def]
  exact tsum_congr fun n ↦ by simp only [mul_zero, Complex.exp_zero, mul_one, b]; ring
/-- **Bell polynomial recursion for Uchimura's complex PGF**: for $\lVert q \rVert < 1$ and all
$m \in \mathbb{N}$, $G^{(m)}(1, q) = Y_m(K_1(q), \dots, K_m(q))$. -/
theorem iteratedDeriv_uchimuraComplexPGF_zero_eq_completeBellPoly {q : ℂ} (hq : ‖q‖ < 1) (m : ℕ) :
    iteratedDeriv m (uchimuraComplexPGF q) 0 =
      Combinatorics.completeBellPoly m (fun j ↦ divisorGenSeries j q) := by
  obtain ⟨r, hr, hqr⟩ := exists_pos_norm_mul_exp_lt_one hq
  have hdF := differentiableOn_uchimuraComplexPGF hq hqr
  have hdL := differentiableOn_logDeriv_uchimuraComplexPGF hq hqr
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    cases m with
    | zero => simp [uchimuraComplexPGF_zero hq]
    | succ n =>
      have hev : deriv (uchimuraComplexPGF q) =ᶠ[𝓝 (0 : ℂ)]
          fun z ↦ uchimuraComplexPGF q z * logDeriv (uchimuraComplexPGF q) z :=
        Filter.eventually_of_mem (Metric.ball_mem_nhds (0 : ℂ) hr) fun z hz ↦ by
          dsimp only; rw [logDeriv_apply, mul_div_cancel₀ _ (uchimuraComplexPGF_ne_zero hq hqr hz)]
      rw [iteratedDeriv_succ', hev.iteratedDeriv_eq n, iteratedDeriv_fun_mul
          ((hdF.contDiffOn Metric.isOpen_ball).contDiffAt (Metric.ball_mem_nhds 0 hr))
          ((hdL.contDiffOn Metric.isOpen_ball).contDiffAt (Metric.ball_mem_nhds 0 hr)),
        ← Finset.sum_range_reflect, Combinatorics.completeBellPoly_succ]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjn := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [show n + 1 - 1 - j = n - j from rfl, Nat.sub_sub_self hjn, Nat.choose_symm hjn,
        show iteratedDeriv j (logDeriv (uchimuraComplexPGF q)) 0 = divisorGenSeries (j + 1) q by
          simpa using iteratedDeriv_logDeriv_uchimuraComplexPGF hq hr hqr (Nat.succ_pos j),
        ih (n - j) (by omega)]; ring
/-- **Uchimura's Bell polynomial identity (complex form)**: for all
$q \in \mathbb{C}$ with $\lVert q \rVert < 1$ and $m \ge 1$,
$M_m(q) = Y_m(K_1(q), \dots, K_m(q))$. -/
theorem uchimuraMomentSeries_eq_completeBellPoly {q : ℂ} (hq : ‖q‖ < 1) {m : ℕ} (hm : 1 ≤ m) :
    uchimuraMomentSeries m q = Combinatorics.completeBellPoly m (fun j ↦ divisorGenSeries j q) := by
  rw [← iteratedDeriv_uchimuraComplexPGF_zero hq hm,
    iteratedDeriv_uchimuraComplexPGF_zero_eq_completeBellPoly hq m]
/-- **Uchimura's Bell polynomial identity (real form)**: for all
$q \in \mathbb{R}$ with $\lVert q \rVert < 1$ and $m \ge 1$,
$M_m(q) = Y_m(K_1(q), \dots, K_m(q))$. -/
theorem uchimuraMomentSeriesReal_eq_completeBellPoly {q : ℝ} (hq : ‖q‖ < 1) {m : ℕ} (hm : 1 ≤ m) :
    uchimuraMomentSeriesReal m q =
      Combinatorics.completeBellPoly m (fun j ↦ divisorGenSeriesReal j q) := by
  apply Complex.ofReal_injective
  have hqc : ‖(q : ℂ)‖ < 1 := by simpa only [Complex.norm_real] using hq
  rw [← uchimuraMomentSeries_ofReal m q, uchimuraMomentSeries_eq_completeBellPoly hqc hm]
  simp_rw [divisorGenSeries_ofReal]
  exact (Combinatorics.map_completeBellPoly Complex.ofRealHom m
    (fun j ↦ divisorGenSeriesReal j q)).symm
end ComplexPGF

/-! ### Part 4: Uchimura's random variable, MGF, cumulants, variance, and moments -/

section UchimuraRandomVariable

open MeasureTheory _root_.ProbabilityTheory

/-- Uchimura's probability mass function on $\mathbb{N}$ for $0 \le q < 1$, assigning probability
$\mathrm{Pr}(X = n) = q^n (q^{n+1}; q)_\infty$. -/
noncomputable def uchimuraPMF (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q < 1) : PMF ℕ :=
  ⟨fun n : ℕ ↦ ENNReal.ofReal (q ^ n * TauCeti.qPochhammerInf (q ^ (n + 1)) q), by
    have hnn :
        HasSum (fun n : ℕ ↦ (q ^ n * TauCeti.qPochhammerInf (q ^ (n + 1)) q).toNNReal) 1 := by
      simpa only [Real.toNNReal_one] using
        (hasSum_uchimura_prob_eq_one (by rwa [Real.norm_of_nonneg hq0])).toNNReal
          (fun n ↦ mul_nonneg (pow_nonneg hq0 n) (qPochhammerInf_pow_succ_pos hq0 hq1 n).le)
    simpa only [ENNReal.ofReal, ENNReal.coe_one] using ENNReal.hasSum_coe.mpr hnn⟩

/-- Evaluation of `QSeries.uchimuraPMF` at $n \in \mathbb{N}$. -/
@[simp, grind =]
theorem uchimuraPMF_apply (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q < 1) (n : ℕ) :
    uchimuraPMF q hq0 hq1 n = ENNReal.ofReal (q ^ n * TauCeti.qPochhammerInf (q ^ (n + 1)) q) :=
  rfl
private lemma uchimuraPMF_toReal (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q < 1) (n : ℕ) :
    (uchimuraPMF q hq0 hq1 n).toReal = q ^ n * TauCeti.qPochhammerInf (q ^ (n + 1)) q := by
  rw [uchimuraPMF_apply, ENNReal.toReal_ofReal
    (mul_nonneg (pow_nonneg hq0 n) (qPochhammerInf_pow_succ_pos hq0 hq1 n).le)]
/-- Uchimura's probability measure on $\mathbb{N}$ for $0 \le q < 1$. -/
noncomputable def uchimuraMeasure (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q < 1) : Measure ℕ :=
  (uchimuraPMF q hq0 hq1).toMeasure
/-- Definitional unfolding of `QSeries.uchimuraMeasure`. -/
theorem uchimuraMeasure_def (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q < 1) :
    uchimuraMeasure q hq0 hq1 = (uchimuraPMF q hq0 hq1).toMeasure := rfl
instance isProbabilityMeasure_uchimuraMeasure (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q < 1) :
    IsProbabilityMeasure (uchimuraMeasure q hq0 hq1) :=
  PMF.toMeasure.isProbabilityMeasure _
private lemma uchimuraMeasure_eq_sum_dirac (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q < 1) :
    uchimuraMeasure q hq0 hq1 =
      Measure.sum (fun n : ℕ ↦ uchimuraPMF q hq0 hq1 n • Measure.dirac n) := by
  rw [uchimuraMeasure_def]; ext s hs
  rw [PMF.toMeasure_apply _ hs, Measure.sum_apply _ hs]
  exact tsum_congr fun n ↦ by
    rw [smul_apply, Measure.dirac_apply' _ hs, smul_eq_mul]; by_cases hn : n ∈ s <;> simp [hn]
private lemma integrable_uchimuraMeasure_iff {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1)
    {E : Type*} [NormedAddCommGroup E] {f : ℕ → E} :
    Integrable f (uchimuraMeasure q hq0 hq1) ↔
      Summable fun n : ℕ ↦ q ^ n * TauCeti.qPochhammerInf (q ^ (n + 1)) q * ‖f n‖ := by
  rw [uchimuraMeasure_eq_sum_dirac,
    integrable_sum_dirac_iff (fun n ↦ (uchimuraPMF _ _ _).apply_ne_top n)]
  simp only [uchimuraPMF_toReal]
/-- Exponential integrability of `Nat.cast` under `QSeries.uchimuraMeasure` when $e^t q < 1$. -/
theorem integrable_exp_mul_uchimuraMeasure {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) {t : ℝ}
    (ht : Real.exp t * q < 1) :
    Integrable (fun n : ℕ ↦ Real.exp (t * (n : ℝ))) (uchimuraMeasure q hq0 hq1) := by
  rw [integrable_uchimuraMeasure_iff]
  have hq : ‖q‖ < 1 := by rwa [Real.norm_of_nonneg hq0]
  have hxq : ‖Real.exp t * q‖ < 1 := by
    rwa [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos t).le hq0)]
  refine (summable_norm_uchimuraPGFTerm hq hxq).congr fun n ↦ ?_
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_nat_mul, mul_comm (n : ℝ) t,
    Real.norm_of_nonneg (mul_nonneg (mul_nonneg (Real.exp_pos _).le (pow_nonneg hq0 n))
      (qPochhammerInf_pow_succ_pos hq0 hq1 n).le)]; ring
/-- The origin lies in the interior of the exponential-integrability domain of `Nat.cast` under
`QSeries.uchimuraMeasure`. -/
theorem zero_mem_interior_integrableExpSet_uchimuraMeasure {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    (0 : ℝ) ∈ interior (integrableExpSet Nat.cast (uchimuraMeasure q hq0 hq1)) :=
  interior_maximal (fun _ ht ↦ integrable_exp_mul_uchimuraMeasure hq0 hq1 ht)
    (isOpen_lt (Real.continuous_exp.mul continuous_const) continuous_const) (by simpa using hq1)
/-- **Moment-generating function of Uchimura's distribution** (via complex PGF): for
$0 \le q < 1$ and $e^t q < 1$, $\mathbb{E}[e^{t X}] = \mathrm{Re}\, G(e^t, q)$. -/
theorem mgf_uchimuraMeasure {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) {t : ℝ}
    (ht : Real.exp t * q < 1) :
    mgf Nat.cast (uchimuraMeasure q hq0 hq1) t = (uchimuraComplexPGF (q : ℂ) (t : ℂ)).re := by
  have hint := integrable_exp_mul_uchimuraMeasure hq0 hq1 ht
  rw [mgf, uchimuraMeasure_def, PMF.integral_eq_tsum _ _ hint]
  have hq : ‖q‖ < 1 := by rwa [Real.norm_of_nonneg hq0]
  have hxq : ‖Real.exp t * q‖ < 1 := by
    rwa [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos t).le hq0)]
  rw [uchimuraComplexPGF_ofReal, Complex.ofReal_re, ← tsum_uchimura_pgf (x := Real.exp t) hq hxq]
  exact tsum_congr fun n ↦ by
    rw [uchimuraPMF_toReal, smul_eq_mul, ← Real.exp_nat_mul, mul_comm (n : ℝ) t]; ring
/-- **Moment-generating function of Uchimura's distribution** (as a $q$-Pochhammer quotient):
for $0 \le q < 1$ and $e^t q < 1$,
$\mathbb{E}[e^{t X}] = (q; q)_\infty / (e^t q; q)_\infty$. -/
theorem mgf_uchimuraMeasure_eq_div {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) {t : ℝ}
    (ht : Real.exp t * q < 1) :
    mgf Nat.cast (uchimuraMeasure q hq0 hq1) t =
      TauCeti.qPochhammerInf q q / TauCeti.qPochhammerInf (Real.exp t * q) q := by
  rw [mgf_uchimuraMeasure hq0 hq1 ht, uchimuraComplexPGF_ofReal, Complex.ofReal_re]
private lemma iteratedDeriv_comp_ofReal_re {f : ℂ → ℂ} {r : ℝ}
    (hf : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) r)) :
    ∀ (n : ℕ) {t : ℝ}, t ∈ Metric.ball (0 : ℝ) r →
      iteratedDeriv n (fun s : ℝ ↦ (f (s : ℂ)).re) t = (iteratedDeriv n f (t : ℂ)).re
  | 0, _, _ => rfl
  | n + 1, t, ht => by
    have hev : iteratedDeriv n (fun s : ℝ ↦ (f (s : ℂ)).re) =ᶠ[𝓝 t]
        fun s : ℝ ↦ (iteratedDeriv n f (s : ℂ)).re :=
      Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds ht) fun _ hs ↦
        iteratedDeriv_comp_ofReal_re hf n hs
    have hd_n : DifferentiableOn ℂ (iteratedDeriv n f) (Metric.ball (0 : ℂ) r) := by
      rw [iteratedDeriv_eq_iterate]; clear hev ht t
      induction n with
      | zero => exact hf
      | succ _ ih => rw [Function.iterate_succ_apply']; exact ih.deriv Metric.isOpen_ball
    rw [iteratedDeriv_succ, hev.deriv_eq, (show HasDerivAt (iteratedDeriv n f)
      (iteratedDeriv (n + 1) f (t : ℂ)) (t : ℂ) from by
        rw [iteratedDeriv_succ]
        exact (hd_n.differentiableAt (Metric.isOpen_ball.mem_nhds
          (by simpa using ht))).hasDerivAt).real_of_complex.deriv]
/-- **Uchimura's cumulant theorem**: for $0 \le q < 1$ and $m \ge 1$,
the $m$-th cumulant of Uchimura's distribution equals the divisor generating series $K_m(q)$. -/
theorem cumulant_uchimuraMeasure {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) {m : ℕ} (hm : 1 ≤ m) :
    cumulant Nat.cast m (uchimuraMeasure q hq0 hq1) = divisorGenSeriesReal m q := by
  have hqc : ‖(q : ℂ)‖ < 1 := by simpa [Real.norm_of_nonneg hq0] using hq1
  obtain ⟨r, hr, hqr⟩ := exists_pos_norm_mul_exp_lt_one hqc
  have hsr : ∀ s ∈ Metric.ball (0 : ℝ) r, Real.exp s * q < 1 := fun s hs ↦ by
    have hs' : s < r := (le_abs_self s).trans_lt (by simpa [Real.norm_eq_abs] using hs)
    simpa [Real.norm_of_nonneg hq0, mul_comm] using
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hs'.le) (norm_nonneg (q : ℂ))).trans_lt hqr
  have hev_dcgf : deriv (cgf Nat.cast (uchimuraMeasure q hq0 hq1)) =ᶠ[𝓝 (0 : ℝ)]
      fun s : ℝ ↦ (logDeriv (uchimuraComplexPGF (q : ℂ)) (s : ℂ)).re :=
    Filter.eventually_of_mem (Metric.ball_mem_nhds (0 : ℝ) hr) fun s hs ↦ by
      have hmem : s ∈ interior (integrableExpSet Nat.cast (uchimuraMeasure q hq0 hq1)) :=
        interior_maximal (fun _ hu ↦ integrable_exp_mul_uchimuraMeasure hq0 hq1 hu)
          (isOpen_lt (Real.continuous_exp.mul continuous_const) continuous_const) (hsr s hs)
      have hmgf_eq : mgf Nat.cast (uchimuraMeasure q hq0 hq1) =ᶠ[𝓝 s]
          fun u : ℝ ↦ (uchimuraComplexPGF (q : ℂ) (u : ℂ)).re :=
        Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hs) fun _ hu ↦
          mgf_uchimuraMeasure hq0 hq1 (hsr _ hu)
      rw [show cgf Nat.cast (uchimuraMeasure q hq0 hq1) =
          fun u ↦ Real.log (mgf Nat.cast (uchimuraMeasure q hq0 hq1) u) from rfl,
        deriv.log (differentiableAt_mgf hmem)
          (mgf_pos (integrable_exp_mul_uchimuraMeasure hq0 hq1 (hsr s hs))).ne',
        hmgf_eq.deriv_eq, mgf_uchimuraMeasure hq0 hq1 (hsr s hs),
        (((differentiableOn_uchimuraComplexPGF hqc hqr).differentiableAt
          (Metric.isOpen_ball.mem_nhds (by simpa using hs))).hasDerivAt.real_of_complex).deriv]
      dsimp only; rw [logDeriv_apply, uchimuraComplexPGF_ofReal q s, Complex.ofReal_re,
        Complex.div_ofReal_re]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  have hlog_k := iteratedDeriv_logDeriv_uchimuraComplexPGF hqc hr hqr hm
  rw [Nat.succ_sub_one] at hlog_k
  rw [cumulant_def, iteratedDeriv_succ', hev_dcgf.iteratedDeriv_eq k,
    iteratedDeriv_comp_ofReal_re (differentiableOn_logDeriv_uchimuraComplexPGF hqc hqr) k
      (Metric.mem_ball_self hr), Complex.ofReal_zero, hlog_k, divisorGenSeries_ofReal,
    Complex.ofReal_re]
/-- **Variance of Uchimura's distribution**: for $0 \le q < 1$,
$\mathrm{Var}(X) = \sum_{n=1}^\infty \sigma(n) q^n = K_2(q)$. -/
theorem variance_uchimuraMeasure {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    variance Nat.cast (uchimuraMeasure q hq0 hq1) = divisorGenSeriesReal 2 q := by
  rw [← cumulant_two_eq_variance (zero_mem_interior_integrableExpSet_uchimuraMeasure hq0 hq1),
    cumulant_uchimuraMeasure hq0 hq1 (by decide)]
/-- **Moments of Uchimura's distribution**: for $0 \le q < 1$ and
$m \ge 1$, $\mathbb{E}(X^m) = M_m(q)$. -/
theorem moment_uchimuraMeasure {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) {m : ℕ} (hm : 1 ≤ m) :
    moment Nat.cast m (uchimuraMeasure q hq0 hq1) = uchimuraMomentSeriesReal m q := by
  have hint := integrable_pow_of_zero_mem_interior_integrableExpSet
    (zero_mem_interior_integrableExpSet_uchimuraMeasure hq0 hq1) m
  rw [moment_def]; simp only [Pi.pow_apply]; rw [uchimuraMeasure_def, PMF.integral_eq_tsum _ _ hint]
  have hsum : Summable fun n : ℕ ↦ (uchimuraPMF q hq0 hq1 n).toReal • ((n : ℝ) ^ m) := by
    rw [integrable_uchimuraMeasure_iff] at hint
    exact hint.congr fun n ↦ by
      rw [uchimuraPMF_toReal, smul_eq_mul, Real.norm_of_nonneg (pow_nonneg (Nat.cast_nonneg n) m)]
  rw [hsum.tsum_eq_zero_add, Nat.cast_zero, zero_pow (by omega), smul_zero, zero_add,
    uchimuraMomentSeriesReal_def]
  exact tsum_congr fun n ↦ by rw [uchimuraPMF_toReal, smul_eq_mul]; ring
end UchimuraRandomVariable

/-! ### Part 5: Non-vacuity witness -/
section Witnesses
/-- Concrete non-vacuity witness at $q = 1 / 2$ for Uchimura's random variable, cumulants,
variance, and Bell polynomial moment identity. -/
theorem uchimura_cumulant_one_half_witness :
    let μ := uchimuraMeasure (1 / 2) (by norm_num) (by norm_num)
    (0 : ℝ) ∈ interior (_root_.ProbabilityTheory.integrableExpSet Nat.cast μ) ∧
    _root_.ProbabilityTheory.cumulant Nat.cast 1 μ = divisorGenSeriesReal 1 (1 / 2) ∧
    _root_.ProbabilityTheory.variance Nat.cast μ = divisorGenSeriesReal 2 (1 / 2) ∧
    _root_.ProbabilityTheory.moment Nat.cast 2 μ =
      Combinatorics.completeBellPoly 2 (fun j ↦ divisorGenSeriesReal j (1 / 2)) :=
  ⟨zero_mem_interior_integrableExpSet_uchimuraMeasure (by norm_num) (by norm_num),
    cumulant_uchimuraMeasure (by norm_num) (by norm_num) (by decide),
    variance_uchimuraMeasure (by norm_num) (by norm_num),
    (moment_uchimuraMeasure (by norm_num) (by norm_num) (by decide)).trans
      (uchimuraMomentSeriesReal_eq_completeBellPoly (by norm_num) (by decide))⟩
end Witnesses
end QSeries

end Papers.arxiv_2501_15869
