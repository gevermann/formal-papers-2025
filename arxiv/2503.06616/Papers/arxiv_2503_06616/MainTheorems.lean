module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pengxiang Xue, Yuankui Ma, Taekyun Kim, Dae
   San Kim, Wenpeng Zhang, "Probabilistic degenerate poly-Bell polynomials associated with
   random variables", arXiv:2503.06616, https://arxiv.org/abs/2503.06616. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Bernoulli
public import Papers.arxiv_2503_06616.ProbabilisticVariable

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Probability.Independence.Integration
import TauCeti.Analysis.Analytic.TaylorSeries
import TauCeti.RingTheory.Polynomial.Pochhammer

/-!
# Main Theorems for Probabilistic Degenerate Poly-Bell Polynomials

Formalization of Theorems 2.1--2.5 (the explicit probabilistic Stirling, independent-sum,
Carlitz-inversion, and differential-difference identities) and the companion Remark 2.4 identities
for general random variables and Gamma random variables from Section 2 of `arXiv:2503.06616v1`.

## Main declarations

- `Papers.arxiv_2503_06616.probDegPolyBellPoly_one_eq_sum`,
  `Papers.arxiv_2503_06616.probDegPolyBellNum_one_eq_sum` (Theorem 2.1):
  $\mathrm{Bel}_{m, \lambda}^{(1, Y)}(x) =
  \sum_{n=1}^m (1)_{n, \lambda} {m \brace n}_{Y, \lambda} x^n$ for $m \ge 1$, and its $x = 1$
  specialization.
- `Papers.arxiv_2503_06616.probDegPolyBellPoly_eq_sum` (Theorem 2.2):
  $\mathrm{Bel}_{n, \lambda}^{(k, Y)}(x) =
  \sum_{l=1}^n \frac{(1)_{l, \lambda}}{l^{k - 1}} {n \brace l}_{Y, \lambda} x^l$ for $n \ge 1$.
- `Papers.arxiv_2503_06616.probDegStirlingSecond_eq_sum_indep`,
  `Papers.arxiv_2503_06616.probDegPolyBellPoly_eq_sum_indep`,
  `Papers.arxiv_2503_06616.descPochhammer_mul_sum_choose_degDescFactorial_indep_eq_zero`
  (Theorem 2.3): independent-copy partial-sum representation and vanishing for $l \ge n + 1$.
- `Papers.arxiv_2503_06616.sum_choose_degDescFactorial_indep_eq_zero`,
  `Papers.arxiv_2503_06616.sum_choose_moment_indep_eq_zero`,
  `Papers.arxiv_2503_06616.sum_choose_rising_factorial_eq_zero` (Remark 2.4).
- `Papers.arxiv_2503_06616.sum_carlitzStirlingFirst_mul_probDegPolyBellPoly` (Theorem 2.4):
  $\sum_{l=1}^n S_{1, \lambda}(n, l)\, \mathrm{Bel}_{l, \lambda}^{(k, Y)}(x) =
  \sum_{j=1}^n \sum_{l=1}^j \frac{(1)_{l, \lambda}}{l^{k-1}} {j \brace l}_Y S_1(n, j) x^l$
  (repaired statement replacing $S_1(n, l)$ with $S_1(n, j)$).
- `Papers.arxiv_2503_06616.sum_choose_probDegPolyBellPoly_mul_expect_eq` (Theorem 2.5):
  derivative recurrence identity for $\mathrm{Bel}_{n, \lambda}^{(k, Y)}(x)$.
- `Papers.arxiv_2503_06616.counterexample_theorem21_source_zero`,
  `Papers.arxiv_2503_06616.counterexample_theorem24_source_typo`: counterexamples witnessing
  the source discrepancies in Theorems 2.1 and 2.4 under the paper's standing assumptions.

## Source correspondence

Formalizes Theorems 2.1, 2.2, 2.3, 2.4 (repaired), 2.5, and Remark 2.4 in Section 2 of
`main.tex` (`arXiv:2503.06616v1`).

## Formalization Notes

1. Theorem 2.1 (`main.tex` lines 236 and 242, `arXiv:2503.06616v1`): the source statement writes
   "For $m \in \mathbb{Z}$" and $\mathrm{Bel}_{n, \lambda}^{(1, Y)} =
   \sum_{n=1}^m (1)_{n, \lambda} {m \brace n}_{Y, \lambda}$, whereas the domain is $m \ge 1$ (at
   $m = 0$ the left-hand side is $1$ while the right-hand empty sum is $0$) and the left-hand
   subscript $n$ is a misprint for $m$. Formalized for $m \neq 0$ (`m ≥ 1`) with corrected
   subscript $m$, alongside `counterexample_theorem21_source_zero`.
2. Theorem 2.4 (`main.tex` lines 314, 315, and 321, `arXiv:2503.06616v1`): the source writes
   $\sum_{j=1}^n \sum_{l=1}^j \frac{(1)_{l, \lambda}}{l^{k - 1}} {j \brace l}_Y S_1(n, l) x^l$
   with $S_1(n, l)$ instead of $S_1(n, j)$, whereas expanding $\frac{1}{j!} (\log(1+t))^j$ on
   line 313 of equation (22) yields $S_1(n, j)$. Formalized with $S_1(n, j)$, alongside
   `counterexample_theorem24_source_typo`.
-/

@[expose] public section

namespace Papers.arxiv_2503_06616

open Filter MeasureTheory ProbabilityTheory
open scoped PowerSeries Topology

private lemma integrable_finset_sum_poly {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_poly {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, (∑ i ∈ s, f i x) ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [integral_add (hf a (Finset.mem_insert_self a s))
      (integrable_finset_sum_poly s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma measurable_degenerateDescFactorial (lam : ℝ) (n : ℕ) :
    Measurable fun x : ℝ ↦ degenerateDescFactorial lam x n := by
  simp_rw [degenerateDescFactorial_def]
  exact Finset.measurable_prod _ fun k _ ↦ measurable_id'.sub measurable_const

section ExplicitFormulas

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- Explicit probabilistic Stirling expansion of `probDegPolyBellPoly` for $n \ge 1$:
$\mathrm{Bel}_{n, \lambda}^{(k, Y)}(x) =
\sum_{l=1}^n \frac{(1)_{l, \lambda}}{l^{k - 1}} {n \brace l}_{Y, \lambda} x^l$. -/
theorem probDegPolyBellPoly_eq_sum (k : ℤ) (Y : Ω → ℝ)
    (μ : Measure Ω) [IsProbabilityMeasure μ] (lam x : ℝ) {n : ℕ} (hn : n ≠ 0) :
    probDegPolyBellPoly k Y μ lam x n =
      ∑ l ∈ Finset.Icc 1 n,
        degenerateDescFactorial lam 1 l / (l : ℝ) ^ (k - 1) *
          probDegStirlingSecond Y μ lam n l * x ^ l := by
  let u : ℝ⟦X⟧ := PowerSeries.C x * (degExpMomentSeries Y μ lam - 1)
  have hu0 : PowerSeries.constantCoeff u = 0 := by simp [u]
  have hu : PowerSeries.HasSubst u := PowerSeries.HasSubst.of_constantCoeff_zero' hu0
  have hpow : ∀ l : ℕ, PowerSeries.coeff n (u ^ l) =
      x ^ l * ((l.factorial : ℝ) * ((n.factorial : ℝ)⁻¹ * probDegStirlingSecond Y μ lam n l)) := by
    intro l
    have hl0 : (l.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero l)
    have hu_pow : u ^ l = PowerSeries.C (x ^ l) *
        (PowerSeries.C (l.factorial : ℝ) *
          ((l.factorial : ℝ)⁻¹ • (degExpMomentSeries Y μ lam - 1) ^ l)) := by
      rw [PowerSeries.smul_eq_C_mul, ← mul_assoc (PowerSeries.C (l.factorial : ℝ)),
        ← map_mul, mul_inv_cancel₀ hl0, map_one, one_mul, map_pow]
      exact mul_pow _ _ _
    rw [hu_pow, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul,
      inv_factorial_smul_degExpMomentSeries_sub_one_pow, PowerSeries.coeff_mk]
  have hfin : (fun l : ℕ ↦ PowerSeries.coeff l (degPolyExpSeries ℝ k lam) •
        PowerSeries.coeff n (u ^ l)).support ⊆ (Finset.Icc 1 n : Set ℕ) := by
    intro l hl
    rw [Function.mem_support] at hl
    rw [Finset.mem_coe, Finset.mem_Icc]
    rcases eq_or_ne l 0 with rfl | hl0
    · exact False.elim (hl (by simp))
    · refine ⟨Nat.one_le_iff_ne_zero.mpr hl0, ?_⟩
      by_contra hln
      have hgt : n < l := by omega
      exact hl (by simp [hpow l, probDegStirlingSecond_eq_zero_of_lt lam hgt])
  have hn0 : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  rw [probDegPolyBellPoly_def, ite_eq_right hn, show PowerSeries.C x *
      (degExpMomentSeries Y μ lam - 1) = u from rfl, PowerSeries.coeff_subst' hu,
    finsum_eq_sum_of_support_subset _ hfin, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  have hl1 : 1 ≤ l := (Finset.mem_Icc.mp hl).1
  have hl0 : l ≠ 0 := by omega
  have hlr : (l : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hl0
  have hpred : ((l - 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hfac_nat : l.factorial = l * (l - 1).factorial := by
    cases l with
    | zero => contradiction
    | succ l' => simp [Nat.factorial_succ]
  rw [smul_eq_mul, coeff_degPolyExpSeries, ite_eq_right hl0, hpow l, eq_ratCast]
  simp only [Rat.cast_div, Rat.cast_one, Rat.cast_mul, Rat.cast_natCast, Rat.cast_zpow]
  have hfac_div : (1 / (((l - 1).factorial : ℝ) * (l : ℝ) ^ k)) * (l.factorial : ℝ) =
      1 / (l : ℝ) ^ (k - 1) := by
    rw [hfac_nat, Nat.cast_mul, zpow_sub₀ hlr, zpow_one]
    field_simp [hlr, hpred]
  calc (n.factorial : ℝ) *
        ((1 / (((l - 1).factorial : ℝ) * (l : ℝ) ^ k) * degenerateDescFactorial lam 1 l) *
          (x ^ l * ((l.factorial : ℝ) * ((n.factorial : ℝ)⁻¹ * probDegStirlingSecond Y μ lam n l))))
      = ((n.factorial : ℝ) * (n.factorial : ℝ)⁻¹) *
          ((1 / (((l - 1).factorial : ℝ) * (l : ℝ) ^ k) * (l.factorial : ℝ)) *
            degenerateDescFactorial lam 1 l * probDegStirlingSecond Y μ lam n l * x ^ l) := by ring
    _ = degenerateDescFactorial lam 1 l / (l : ℝ) ^ (k - 1) *
          probDegStirlingSecond Y μ lam n l * x ^ l := by
        rw [mul_inv_cancel₀ hn0, one_mul, hfac_div]; ring

/-- Specialization $k = 1$ of the probabilistic Stirling expansion: for $m \ge 1$,
$\mathrm{Bel}_{m, \lambda}^{(1, Y)}(x) =
\sum_{n=1}^m (1)_{n, \lambda} {m \brace n}_{Y, \lambda} x^n$. -/
theorem probDegPolyBellPoly_one_eq_sum (Y : Ω → ℝ) (μ : Measure Ω)
    [IsProbabilityMeasure μ] (lam x : ℝ) {m : ℕ} (hm : m ≠ 0) :
    probDegPolyBellPoly 1 Y μ lam x m =
      ∑ n ∈ Finset.Icc 1 m,
        degenerateDescFactorial lam 1 n * probDegStirlingSecond Y μ lam m n * x ^ n := by
  simpa using probDegPolyBellPoly_eq_sum 1 Y μ lam x hm

/-- Value at $x = 1$ of the $k = 1$ probabilistic Stirling expansion: for $m \ge 1$,
$\mathrm{Bel}_{m, \lambda}^{(1, Y)} =
\sum_{n=1}^m (1)_{n, \lambda} {m \brace n}_{Y, \lambda}$. -/
theorem probDegPolyBellNum_one_eq_sum (Y : Ω → ℝ) (μ : Measure Ω)
    [IsProbabilityMeasure μ] (lam : ℝ) {m : ℕ} (hm : m ≠ 0) :
    probDegPolyBellNum 1 Y μ lam m =
      ∑ n ∈ Finset.Icc 1 m,
        degenerateDescFactorial lam 1 n * probDegStirlingSecond Y μ lam m n := by
  simpa [probDegPolyBellNum_def] using probDegPolyBellPoly_one_eq_sum Y μ lam 1 hm

private lemma integrable_degenerateDescFactorial_of_moments {μ : Measure Ω} {Z : Ω → ℝ}
    (hMom : ∀ m : ℕ, Integrable (fun ω ↦ Z ω ^ m) μ) (lam : ℝ) (n : ℕ) :
    Integrable (fun ω ↦ degenerateDescFactorial lam (Z ω) n) μ := by
  have hfun : (fun ω ↦ degenerateDescFactorial lam (Z ω) n) =
      fun ω ↦ ∑ m ∈ Finset.range (n + 1), degenerateStirlingFirst lam n m * Z ω ^ m := by
    ext ω
    exact degenerateDescFactorial_eq_sum_degenerateStirlingFirst lam (Z ω) n
  rw [hfun]
  exact integrable_finset_sum_poly _ fun m _ ↦ (hMom m).const_mul _

private lemma integrable_sum_pow_of_moments {μ : Measure Ω} [IsProbabilityMeasure μ] {ι : Type*}
    {Z : ι → Ω → ℝ}
    (hMom : ∀ i, ∀ m : ℕ, Integrable (fun ω ↦ Z i ω ^ m) μ)
    (hAem : ∀ i, AEMeasurable (Z i) μ) (s : Finset ι) (m : ℕ) :
    Integrable (fun ω ↦ (∑ i ∈ s, Z i ω) ^ m) μ := by
  classical
  have hS_aem : AEMeasurable (fun ω ↦ ∑ i ∈ s, Z i ω) μ := by
    have h1 := Finset.aemeasurable_sum s fun i _ ↦ hAem i
    convert h1 using 1
    ext ω
    simp [Finset.sum_apply]
  have hsum_mem : ∀ t : Finset ι, Integrable (fun ω ↦ (∑ i ∈ t, |Z i ω|) ^ m) μ := by
    intro t
    induction t using Finset.induction_on with
    | empty => simp
    | insert l t hlt iht =>
      simp_rw [Finset.sum_insert hlt]
      have hadd : ∀ ω, (|Z l ω| + ∑ i ∈ t, |Z i ω|) ^ m ≤
          (2 : ℝ) ^ m * (|Z l ω| ^ m + (∑ i ∈ t, |Z i ω|) ^ m) := fun ω ↦ by
        have ha : 0 ≤ |Z l ω| := abs_nonneg _
        have hb : 0 ≤ ∑ i ∈ t, |Z i ω| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
        have hm1 : |Z l ω| + ∑ i ∈ t, |Z i ω| ≤ 2 * max (|Z l ω|) (∑ i ∈ t, |Z i ω|) := by
          linarith [le_max_left (|Z l ω|) (∑ i ∈ t, |Z i ω|),
            le_max_right (|Z l ω|) (∑ i ∈ t, |Z i ω|)]
        have hm2 : (|Z l ω| + ∑ i ∈ t, |Z i ω|) ^ m ≤
            (2 * max (|Z l ω|) (∑ i ∈ t, |Z i ω|)) ^ m :=
          pow_le_pow_left₀ (add_nonneg ha hb) hm1 m
        rw [mul_pow] at hm2
        rcases le_total (|Z l ω|) (∑ i ∈ t, |Z i ω|) with hle | hle
        · rw [max_eq_right hle] at hm2
          exact hm2.trans (mul_le_mul_of_nonneg_left
            (le_add_of_nonneg_left (pow_nonneg ha m)) (by positivity))
        · rw [max_eq_left hle] at hm2
          exact hm2.trans (mul_le_mul_of_nonneg_left
            (le_add_of_nonneg_right (pow_nonneg hb m)) (by positivity))
      have hint_a : Integrable (fun ω ↦ |Z l ω| ^ m) μ := by
        simpa [abs_pow] using (hMom l m).abs
      have haes_sum : AEStronglyMeasurable
          (fun ω ↦ (|Z l ω| + ∑ i ∈ t, |Z i ω|) ^ m) μ := by
        have hl : AEMeasurable (fun ω ↦ |Z l ω|) μ := (hAem l).norm
        have ht_m : AEMeasurable (fun ω ↦ ∑ i ∈ t, |Z i ω|) μ := by
          have h1 := Finset.aemeasurable_sum t fun i _ ↦ (hAem i).norm
          convert h1 using 1
          ext ω
          simp [Finset.sum_apply]
        exact ((hl.add ht_m).pow_const m).aestronglyMeasurable
      exact ((hint_a.add iht).const_mul ((2 : ℝ) ^ m)).mono haes_sum
        (ae_of_all _ fun ω ↦ by
          have hnn : 0 ≤ (|Z l ω| + ∑ i ∈ t, |Z i ω|) ^ m :=
            pow_nonneg (add_nonneg (abs_nonneg _) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)) m
          have hnn2 : 0 ≤ (2 : ℝ) ^ m * (|Z l ω| ^ m + (∑ i ∈ t, |Z i ω|) ^ m) :=
            mul_nonneg (by positivity)
              (add_nonneg (pow_nonneg (abs_nonneg _) m)
                (pow_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) m))
          change ‖(|Z l ω| + ∑ i ∈ t, |Z i ω|) ^ m‖ ≤
              ‖(2 : ℝ) ^ m * (|Z l ω| ^ m + (∑ i ∈ t, |Z i ω|) ^ m)‖
          rw [Real.norm_of_nonneg hnn, Real.norm_of_nonneg hnn2]
          exact hadd ω)
  refine (hsum_mem s).mono (hS_aem.aestronglyMeasurable.pow m) (ae_of_all _ fun ω ↦ ?_)
  rw [Real.norm_eq_abs, abs_pow,
    Real.norm_of_nonneg (pow_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) m)]
  exact pow_le_pow_left₀ (abs_nonneg _) (Finset.abs_sum_le_sum_abs _ _) m

/-- Multiplication identity for formal degenerate exponential moment series of independent random
variables: $(E[e_\lambda^Y(X)])^j = E[e_\lambda^{S_j}(X)]$. -/
theorem degExpMomentSeries_pow_indep {Y : Ω → ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ι : Type*} {Z : ι → Ω → ℝ} (hIndep : iIndepFun Z μ)
    (hIdent : ∀ j, IdentDistrib (Z j) Y μ μ)
    (hY : 0 ∈ interior (integrableExpSet Y μ))
    (idx : ℕ → ι) (hInj : Function.Injective idx) (lam : ℝ) (j : ℕ) :
    (degExpMomentSeries Y μ lam) ^ j =
      degExpMomentSeries (fun ω ↦ ∑ i ∈ Finset.range j, Z (idx i) ω) μ lam := by
  have hMomZ : ∀ i, ∀ m : ℕ, Integrable (fun ω ↦ Z i ω ^ m) μ := fun i m ↦
    ((hIdent i).symm.pow.integrable_snd
      (integrable_pow_of_mem_interior_integrableExpSet hY m))
  induction j with
  | zero =>
    simpa using (degExpMomentSeries_const (μ := μ) lam 0).symm
  | succ j ih =>
    have hZ_split : (fun ω ↦ ∑ i ∈ Finset.range (j + 1), Z (idx i) ω) =
        (fun ω ↦ ∑ i ∈ Finset.range j, Z (idx i) ω) + Z (idx j) := by
      ext ω
      simp [Finset.sum_range_succ]
    have h_indep_pair : IndepFun (fun ω ↦ ∑ i ∈ Finset.range j, Z (idx i) ω) (Z (idx j)) μ := by
      have h' := (hIndep.precomp hInj).indepFun_finsetSum_of_notMem₀
        (fun i ↦ (hIdent (idx i)).aemeasurable_fst) (Finset.notMem_range_self (n := j))
      convert h' using 1
      ext ω
      simp [Finset.sum_apply]
    have hS_aem : AEMeasurable (fun ω ↦ ∑ i ∈ Finset.range j, Z (idx i) ω) μ := by
      have h1 := Finset.aemeasurable_sum (Finset.range j) fun l _ ↦
        (hIdent (idx l)).aemeasurable_fst
      convert h1 using 1
      ext ω
      simp [Finset.sum_apply]
    have hS_mom : ∀ m : ℕ, Integrable (fun ω ↦ (∑ i ∈ Finset.range j, Z (idx i) ω) ^ m) μ :=
      fun m ↦ integrable_sum_pow_of_moments (fun l k ↦ hMomZ (idx l) k)
        (fun l ↦ (hIdent (idx l)).aemeasurable_fst) (Finset.range j) m
    have hZ_deg : degExpMomentSeries (Z (idx j)) μ lam = degExpMomentSeries Y μ lam := by
      ext m
      rw [coeff_degExpMomentSeries, coeff_degExpMomentSeries]
      congr 1
      exact ((hIdent (idx j)).comp (measurable_degenerateDescFactorial lam m)).integral_eq
    rw [pow_succ, ih, ← hZ_deg, hZ_split]
    ext m
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      coeff_degExpMomentSeries]
    have hadd_deg :
        (fun ω ↦ degenerateDescFactorial lam
            ((∑ i ∈ Finset.range j, Z (idx i) ω) + Z (idx j) ω) m) =
          fun ω ↦ ∑ r ∈ Finset.range (m + 1),
            (m.choose r : ℝ) *
              degenerateDescFactorial lam (∑ i ∈ Finset.range j, Z (idx i) ω) r *
              degenerateDescFactorial lam (Z (idx j) ω) (m - r) := by
      ext ω
      exact degenerateDescFactorial_add lam _ _ m
    have hterm_int : ∀ r ∈ Finset.range (m + 1),
        Integrable (fun ω ↦ (m.choose r : ℝ) *
          degenerateDescFactorial lam (∑ i ∈ Finset.range j, Z (idx i) ω) r *
          degenerateDescFactorial lam (Z (idx j) ω) (m - r)) μ := by
      intro r hr
      have hind : IndepFun
          (fun ω ↦ degenerateDescFactorial lam (∑ i ∈ Finset.range j, Z (idx i) ω) r)
          (fun ω ↦ degenerateDescFactorial lam (Z (idx j) ω) (m - r)) μ :=
        h_indep_pair.comp (measurable_degenerateDescFactorial lam r)
          (measurable_degenerateDescFactorial lam (m - r))
      have hmul := ProbabilityTheory.IndepFun.integrable_mul hind
        (integrable_degenerateDescFactorial_of_moments hS_mom lam r)
        (integrable_degenerateDescFactorial_of_moments (hMomZ (idx j)) lam (m - r))
      exact (hmul.const_mul (m.choose r : ℝ)).congr (ae_of_all _ fun ω ↦ by
        simp only [Pi.mul_apply]; ring)
    have hlhs :
        ∑ r ∈ Finset.range (m + 1),
            PowerSeries.coeff r
                (degExpMomentSeries (fun ω ↦ ∑ i ∈ Finset.range j, Z (idx i) ω) μ lam) *
              PowerSeries.coeff (m - r) (degExpMomentSeries (Z (idx j)) μ lam) =
          ∑ r ∈ Finset.range (m + 1),
            ((r.factorial : ℝ)⁻¹ *
                ∫ ω, degenerateDescFactorial lam (∑ i ∈ Finset.range j, Z (idx i) ω) r ∂μ) *
              (((m - r).factorial : ℝ)⁻¹ *
                ∫ ω, degenerateDescFactorial lam (Z (idx j) ω) (m - r) ∂μ) := by
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [coeff_degExpMomentSeries, coeff_degExpMomentSeries]
    have hrhs :
        ∫ ω, degenerateDescFactorial lam
            (((fun ω ↦ ∑ i ∈ Finset.range j, Z (idx i) ω) + Z (idx j)) ω) m ∂μ =
          ∫ ω, degenerateDescFactorial lam
            ((∑ i ∈ Finset.range j, Z (idx i) ω) + Z (idx j) ω) m ∂μ := rfl
    rw [hlhs, hrhs, hadd_deg, integral_finset_sum_poly _ hterm_int, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    have hr_le : r ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    have hind : IndepFun
        (fun ω ↦ degenerateDescFactorial lam (∑ i ∈ Finset.range j, Z (idx i) ω) r)
        (fun ω ↦ degenerateDescFactorial lam (Z (idx j) ω) (m - r)) μ :=
      h_indep_pair.comp (measurable_degenerateDescFactorial lam r)
        (measurable_degenerateDescFactorial lam (m - r))
    have hind_eval :
        ∫ ω, degenerateDescFactorial lam (∑ i ∈ Finset.range j, Z (idx i) ω) r *
            degenerateDescFactorial lam (Z (idx j) ω) (m - r) ∂μ =
          (∫ ω, degenerateDescFactorial lam (∑ i ∈ Finset.range j, Z (idx i) ω) r ∂μ) *
            (∫ ω, degenerateDescFactorial lam (Z (idx j) ω) (m - r) ∂μ) :=
      ProbabilityTheory.IndepFun.integral_fun_mul_eq_mul_integral hind
        ((measurable_degenerateDescFactorial lam r).comp_aemeasurable hS_aem).aestronglyMeasurable
        ((measurable_degenerateDescFactorial lam (m - r)).comp_aemeasurable
          (hIdent (idx j)).aemeasurable_fst).aestronglyMeasurable
    have hmul_eq :
        ∫ ω, (m.choose r : ℝ) *
            degenerateDescFactorial lam (∑ i ∈ Finset.range j, Z (idx i) ω) r *
            degenerateDescFactorial lam (Z (idx j) ω) (m - r) ∂μ =
          (m.choose r : ℝ) *
            ((∫ ω, degenerateDescFactorial lam (∑ i ∈ Finset.range j, Z (idx i) ω) r ∂μ) *
              (∫ ω, degenerateDescFactorial lam (Z (idx j) ω) (m - r) ∂μ)) := by
      simp_rw [mul_assoc]
      rw [integral_const_mul, hind_eval]
    rw [hmul_eq]
    have hfac_nat : m.choose r * r.factorial * (m - r).factorial = m.factorial :=
      Nat.choose_mul_factorial_mul_factorial hr_le
    have hfac_r : (m.choose r : ℝ) * (r.factorial : ℝ) * ((m - r).factorial : ℝ) =
        (m.factorial : ℝ) := by exact_mod_cast hfac_nat
    have hr0 : (r.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)
    have hmr0 : ((m - r).factorial : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m - r))
    have hm0 : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    have hchoose : (m.factorial : ℝ)⁻¹ * (m.choose r : ℝ) =
        (r.factorial : ℝ)⁻¹ * ((m - r).factorial : ℝ)⁻¹ := by
      field_simp [hm0, hr0, hmr0]
      linarith [hfac_r]
    calc ((r.factorial : ℝ)⁻¹ *
            ∫ ω, degenerateDescFactorial lam (∑ i ∈ Finset.range j, Z (idx i) ω) r ∂μ) *
          (((m - r).factorial : ℝ)⁻¹ *
            ∫ ω, degenerateDescFactorial lam (Z (idx j) ω) (m - r) ∂μ)
        = ((r.factorial : ℝ)⁻¹ * ((m - r).factorial : ℝ)⁻¹) *
            ((∫ ω, degenerateDescFactorial lam (∑ i ∈ Finset.range j, Z (idx i) ω) r ∂μ) *
              (∫ ω, degenerateDescFactorial lam (Z (idx j) ω) (m - r) ∂μ)) := by ring
      _ = (m.factorial : ℝ)⁻¹ * ((m.choose r : ℝ) *
            ((∫ ω, degenerateDescFactorial lam (∑ i ∈ Finset.range j, Z (idx i) ω) r ∂μ) *
              (∫ ω, degenerateDescFactorial lam (Z (idx j) ω) (m - r) ∂μ))) := by
          rw [← hchoose]; ring

/-- Independent-copy partial-sum formula for `probDegStirlingSecond`:
${n \brace l}_{Y, \lambda} = \frac{1}{l!} \sum_{m=0}^l \binom{l}{m} (-1)^{l - m}
E[(S_m)_{n, \lambda}]$. -/
theorem probDegStirlingSecond_eq_sum_indep {Y : Ω → ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ι : Type*} {Z : ι → Ω → ℝ} (hIndep : iIndepFun Z μ)
    (hIdent : ∀ j, IdentDistrib (Z j) Y μ μ)
    (hY : 0 ∈ interior (integrableExpSet Y μ))
    (idx : ℕ → ι) (hInj : Function.Injective idx)
    (lam : ℝ) (n l : ℕ) :
    probDegStirlingSecond Y μ lam n l =
      (l.factorial : ℝ)⁻¹ * ∑ m ∈ Finset.range (l + 1),
        (l.choose m : ℝ) * (-1 : ℝ) ^ (l - m) *
          ∫ ω, degenerateDescFactorial lam (∑ i ∈ Finset.range m, Z (idx i) ω) n ∂μ := by
  rw [probDegStirlingSecond_def, PowerSeries.coeff_smul, smul_eq_mul, sub_eq_add_neg, add_pow,
    map_sum, mul_comm (n.factorial : ℝ) ((l.factorial : ℝ)⁻¹ * _), mul_assoc, Finset.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [show (-1 : ℝ⟦X⟧) ^ (l - m) = PowerSeries.C ((-1 : ℝ) ^ (l - m)) by simp,
    show (l.choose m : ℝ⟦X⟧) = PowerSeries.C (l.choose m : ℝ) by simp,
    degExpMomentSeries_pow_indep hIndep hIdent hY idx hInj lam m, mul_assoc, ← map_mul,
    mul_comm (degExpMomentSeries _ μ lam), PowerSeries.coeff_C_mul, coeff_degExpMomentSeries]
  have hn0 : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  field_simp [hn0]

/-- Independent-copy partial-sum representation of `probDegPolyBellPoly` for $n \ge 1$ and
independent copies $(Y_j)$ of $Y$ with partial sums $S_m = \sum_{i=0}^{m-1} Y_i$:
$\mathrm{Bel}_{n, \lambda}^{(k, Y)}(x) = \sum_{l=1}^n \left(\frac{(1)_{l, \lambda}}{(l - 1)!\,
l^k} \sum_{m=0}^l \binom{l}{m} (-1)^{l - m} E[(S_m)_{n, \lambda}]\right) x^l$. -/
theorem probDegPolyBellPoly_eq_sum_indep {Y : Ω → ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ι : Type*} {Z : ι → Ω → ℝ} (hIndep : iIndepFun Z μ)
    (hIdent : ∀ j, IdentDistrib (Z j) Y μ μ)
    (hY : 0 ∈ interior (integrableExpSet Y μ))
    (idx : ℕ → ι) (hInj : Function.Injective idx)
    (k : ℤ) (lam x : ℝ) {n : ℕ} (hn : n ≠ 0) :
    probDegPolyBellPoly k Y μ lam x n =
      ∑ l ∈ Finset.Icc 1 n,
        (degenerateDescFactorial lam 1 l / (((l - 1).factorial : ℝ) * (l : ℝ) ^ k) *
          ∑ m ∈ Finset.range (l + 1),
            (l.choose m : ℝ) * (-1 : ℝ) ^ (l - m) *
              ∫ ω, degenerateDescFactorial lam (∑ i ∈ Finset.range m, Z (idx i) ω) n ∂μ) *
          x ^ l := by
  rw [probDegPolyBellPoly_eq_sum k Y μ lam x hn]
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  have hl1 : 1 ≤ l := (Finset.mem_Icc.mp hl).1
  have hl0 : l ≠ 0 := by omega
  have hlr : (l : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hl0
  have hfac_nat : l.factorial = l * (l - 1).factorial := by
    cases l with
    | zero => contradiction
    | succ l' => simp [Nat.factorial_succ]
  rw [probDegStirlingSecond_eq_sum_indep hIndep hIdent hY idx hInj lam n l, hfac_nat, Nat.cast_mul,
    zpow_sub₀ hlr, zpow_one]
  have hpred : ((l - 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  field_simp [hlr, hpred]

/-- Above-diagonal vanishing weighted by $(1)_{l, \lambda}$: for $l \ge n + 1$,
$(1)_{l, \lambda} \sum_{m=0}^l \binom{l}{m} (-1)^{l - m} E[(S_m)_{n, \lambda}] = 0$. -/
theorem descPochhammer_mul_sum_choose_degDescFactorial_indep_eq_zero
    {Y : Ω → ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ι : Type*} {Z : ι → Ω → ℝ} (hIndep : iIndepFun Z μ)
    (hIdent : ∀ j, IdentDistrib (Z j) Y μ μ)
    (hY : 0 ∈ interior (integrableExpSet Y μ))
    (idx : ℕ → ι) (hInj : Function.Injective idx)
    (lam : ℝ) {n l : ℕ} (hl : n + 1 ≤ l) :
    degenerateDescFactorial lam 1 l *
        ∑ m ∈ Finset.range (l + 1),
          (l.choose m : ℝ) * (-1 : ℝ) ^ (l - m) *
            ∫ ω, degenerateDescFactorial lam (∑ i ∈ Finset.range m, Z (idx i) ω) n ∂μ = 0 := by
  have h0 := probDegStirlingSecond_eq_zero_of_lt (Y := Y) (μ := μ) lam (by omega : n < l)
  rw [probDegStirlingSecond_eq_sum_indep hIndep hIdent hY idx hInj lam n l] at h0
  have hl0 : (l.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero l)
  have hsum0 := (mul_eq_zero.mp h0).resolve_left (inv_ne_zero hl0)
  rw [hsum0, mul_zero]

/-- Vanishing of the alternating binomial difference of degenerate falling factorial moments: when
$\lambda \notin \{1, 1/2, \dots, 1/(l-1)\}$ and $l \ge n + 1$,
$\sum_{m=0}^l \binom{l}{m} (-1)^{l - m} E[(S_m)_{n, \lambda}] = 0$. -/
theorem sum_choose_degDescFactorial_indep_eq_zero
    {Y : Ω → ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ] {ι : Type*}
    {Z : ι → Ω → ℝ} (hIndep : iIndepFun Z μ)
    (hIdent : ∀ j, IdentDistrib (Z j) Y μ μ)
    (hY : 0 ∈ interior (integrableExpSet Y μ))
    (idx : ℕ → ι) (hInj : Function.Injective idx)
    (lam : ℝ) {n l : ℕ} (hl : n + 1 ≤ l)
    (hlam : ∀ j ∈ Finset.Ico 1 l, lam ≠ 1 / (j : ℝ)) :
    ∑ m ∈ Finset.range (l + 1),
        (l.choose m : ℝ) * (-1 : ℝ) ^ (l - m) *
          ∫ ω, degenerateDescFactorial lam (∑ i ∈ Finset.range m, Z (idx i) ω) n ∂μ = 0 := by
  have hprod : degenerateDescFactorial lam 1 l ≠ 0 := by
    rw [degenerateDescFactorial_def, Finset.prod_ne_zero_iff]
    intro j hj
    rcases eq_or_ne j 0 with rfl | hj0
    · norm_num
    · have hjIco : j ∈ Finset.Ico 1 l := Finset.mem_Ico.mpr ⟨Nat.one_le_iff_ne_zero.mpr hj0,
        Finset.mem_range.mp hj⟩
      have hlj := hlam j hjIco
      intro heq
      apply hlj
      have hjr : (j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hj0
      have hmul : (j : ℝ) * lam = 1 := by linarith
      exact (eq_div_iff hjr).mpr (by linarith)
  exact (mul_eq_zero.mp (descPochhammer_mul_sum_choose_degDescFactorial_indep_eq_zero
    hIndep hIdent hY idx hInj lam hl)).resolve_left hprod

/-- Unconditional ($\lambda = 0$) vanishing of the alternating binomial difference of raw moments of
independent-copy partial sums: for $l \ge n + 1$,
$\sum_{m=0}^l \binom{l}{m} (-1)^{l - m} E[S_m^n] = 0$. -/
theorem sum_choose_moment_indep_eq_zero
    {Y : Ω → ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ] {ι : Type*}
    {Z : ι → Ω → ℝ} (hIndep : iIndepFun Z μ)
    (hIdent : ∀ j, IdentDistrib (Z j) Y μ μ)
    (hY : 0 ∈ interior (integrableExpSet Y μ))
    (idx : ℕ → ι) (hInj : Function.Injective idx)
    {n l : ℕ} (hl : n + 1 ≤ l) :
    ∑ m ∈ Finset.range (l + 1),
        (l.choose m : ℝ) * (-1 : ℝ) ^ (l - m) *
          moment (fun ω ↦ ∑ i ∈ Finset.range m, Z (idx i) ω) n μ = 0 := by
  have h := sum_choose_degDescFactorial_indep_eq_zero hIndep hIdent hY idx hInj 0 hl
    (fun j hj ↦ by have := (Finset.mem_Ico.mp hj).1; positivity)
  simpa [moment_def] using h

/-- Polynomial vanishing of the alternating binomial difference of shifted falling factorials: for
any $\alpha \in \mathbb{R}$ and $l \ge n + 1$,
$\sum_{m=0}^l \binom{l}{m} (-1)^{l - m} (\alpha m + n - 1)_n = 0$. -/
theorem sum_choose_rising_factorial_eq_zero (alpha : ℝ) {n l : ℕ} (hl : n + 1 ≤ l) :
    ∑ m ∈ Finset.range (l + 1),
        (l.choose m : ℝ) * (-1 : ℝ) ^ (l - m) *
          (descPochhammer ℝ n).eval (alpha * m + n - 1) = 0 := by
  let P : Polynomial ℝ := (descPochhammer ℝ n).comp (Polynomial.C alpha * Polynomial.X +
    Polynomial.C ((n : ℝ) - 1))
  have hdeg : P.natDegree < l := by
    have hd1 : (descPochhammer ℝ n).natDegree = n := descPochhammer_natDegree ℝ n
    have hd2 : (Polynomial.C alpha * Polynomial.X + Polynomial.C ((n : ℝ) - 1)).natDegree ≤ 1 := by
      refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
      · exact (Polynomial.natDegree_mul_le).trans (by simp)
      · exact (Polynomial.natDegree_C ((n : ℝ) - 1)).le.trans (Nat.zero_le 1)
    have hcomp := Polynomial.natDegree_comp_le (p := descPochhammer ℝ n)
      (q := Polynomial.C alpha * Polynomial.X + Polynomial.C ((n : ℝ) - 1))
    have hd_prod : P.natDegree ≤ n * 1 :=
      hcomp.trans (by rw [hd1]; exact Nat.mul_le_mul_left n hd2)
    omega
  have hvanish : ∀ (Q : Polynomial ℝ), Q.natDegree < l →
      ∑ m ∈ Finset.range (l + 1),
        (l.choose m : ℝ) * (-1 : ℝ) ^ (l - m) * Q.eval (m : ℝ) = 0 := by
    intro Q hQ
    have hcoeff : ∑ m ∈ Finset.range (l + 1),
        (l.choose m : ℝ) * (-1 : ℝ) ^ (l - m) * Q.eval (m : ℝ) =
        ∑ k ∈ Finset.range (Q.natDegree + 1), Q.coeff k *
          ∑ m ∈ Finset.range (l + 1), (l.choose m : ℝ) * (-1 : ℝ) ^ (l - m) * (m : ℝ) ^ k := by
      simp_rw [Polynomial.eval_eq_sum_range, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      ring
    rw [hcoeff]
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hkl : k < l := lt_of_le_of_lt (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)) hQ
    have hpow : ∑ m ∈ Finset.range (l + 1),
        (l.choose m : ℝ) * (-1 : ℝ) ^ (l - m) * (m : ℝ) ^ k = 0 := by
      have hst : ∀ m : ℕ, (m : ℝ) ^ k =
          ∑ j ∈ Finset.range (k + 1),
            (k.stirlingSecond j : ℝ) * (descPochhammer ℝ j).eval (m : ℝ) :=
        fun m ↦ TauCeti.pow_eq_sum_stirlingSecond_mul_descPochhammer_eval k (m : ℝ)
      have hmul : ∀ m ∈ Finset.range (l + 1),
          (l.choose m : ℝ) * (-1 : ℝ) ^ (l - m) * (m : ℝ) ^ k =
          ∑ j ∈ Finset.range (k + 1),
            (l.choose m : ℝ) * (-1 : ℝ) ^ (l - m) *
              ((k.stirlingSecond j : ℝ) * (descPochhammer ℝ j).eval (m : ℝ)) := by
        intro m _
        rw [hst m, Finset.mul_sum]
      rw [Finset.sum_congr rfl hmul, Finset.sum_comm]
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hjl : j < l := lt_of_le_of_lt (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) hkl
      have hdesc : ∀ m : ℕ, (descPochhammer ℝ j).eval (m : ℝ) =
          (j.factorial : ℝ) * (m.choose j : ℝ) := fun m ↦ by
        rw [descPochhammer_eval_eq_descFactorial]
        have hnat := Nat.descFactorial_eq_factorial_mul_choose m j
        exact_mod_cast hnat
      have hbin : ∑ m ∈ Finset.range (l + 1),
          (l.choose m : ℝ) * (-1 : ℝ) ^ (l - m) * ((k.stirlingSecond j : ℝ) *
            ((j.factorial : ℝ) * (m.choose j : ℝ))) =
          (k.stirlingSecond j : ℝ) * (j.factorial : ℝ) * ((l.choose j : ℝ) *
            ∑ m ∈ Finset.range (l - j + 1), ((l - j).choose m : ℝ) * (-1 : ℝ) ^ (l - j - m)) := by
        have hsub : ∑ m ∈ Finset.range (l + 1),
            (l.choose m : ℝ) * (-1 : ℝ) ^ (l - m) * ((k.stirlingSecond j : ℝ) *
              ((j.factorial : ℝ) * (m.choose j : ℝ))) =
            (k.stirlingSecond j : ℝ) * (j.factorial : ℝ) *
              ∑ m ∈ Finset.Icc j l, (l.choose m : ℝ) * (m.choose j : ℝ) * (-1 : ℝ) ^ (l - m) := by
          have hIcc : ∑ m ∈ Finset.Icc j l,
                (l.choose m : ℝ) * (-1 : ℝ) ^ (l - m) * ((k.stirlingSecond j : ℝ) *
                  ((j.factorial : ℝ) * (m.choose j : ℝ))) =
              ∑ m ∈ Finset.range (l + 1),
                (l.choose m : ℝ) * (-1 : ℝ) ^ (l - m) * ((k.stirlingSecond j : ℝ) *
                  ((j.factorial : ℝ) * (m.choose j : ℝ))) := by
            refine Finset.sum_subset (fun m hm ↦ ?_) fun m hm hnot ↦ ?_
            · rw [Finset.mem_Icc] at hm; exact Finset.mem_range.mpr (by omega)
            · have hmj : m < j := by
                rw [Finset.mem_range] at hm
                rw [Finset.mem_Icc, not_and] at hnot
                omega
              simp [Nat.choose_eq_zero_of_lt hmj]
          rw [← hIcc, Finset.mul_sum]
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          ring
        rw [hsub]
        congr 1
        rw [Finset.mul_sum]
        refine Finset.sum_bij (s := Finset.Icc j l) (t := Finset.range (l - j + 1))
          (f := fun m : ℕ ↦ (l.choose m : ℝ) * (m.choose j : ℝ) * (-1 : ℝ) ^ (l - m))
          (g := fun m : ℕ ↦ (l.choose j : ℝ) * (((l - j).choose m : ℝ) * (-1 : ℝ) ^ (l - j - m)))
          (fun m _ ↦ m - j)
          (fun m hm ↦ Finset.mem_range.mpr (by
            have := Finset.mem_Icc.mp hm; omega))
          (fun m₁ hm₁ m₂ hm₂ h ↦ by
            have h1 := Finset.mem_Icc.mp hm₁
            have h2 := Finset.mem_Icc.mp hm₂
            omega)
          (fun m hm ↦ ⟨m + j, Finset.mem_Icc.mpr ⟨Nat.le_add_left j m, by
            have := Finset.mem_range.mp hm; omega⟩, Nat.add_sub_cancel m j⟩)
          (fun m hm ↦ ?_)
        have hj_le : j ≤ m := (Finset.mem_Icc.mp hm).1
        have hch : l.choose m * m.choose j = l.choose j * (l - j).choose (m - j) :=
          Nat.choose_mul hj_le
        have hch_r : ((l.choose m : ℝ) * (m.choose j : ℝ)) =
            (l.choose j : ℝ) * ((l - j).choose (m - j) : ℝ) := by
          exact_mod_cast hch
        rw [show l - j - (m - j) = l - m by omega, hch_r]
        ring
      simp_rw [hdesc]
      rw [hbin]
      have hadd := add_pow (1 : ℝ) (-1 : ℝ) (l - j)
      have hlj0 : l - j ≠ 0 := by omega
      rw [add_neg_cancel, zero_pow hlj0] at hadd
      have hsum0 : ∑ m ∈ Finset.range (l - j + 1),
          ((l - j).choose m : ℝ) * (-1 : ℝ) ^ (l - j - m) = 0 := by
        simpa [one_pow, one_mul, mul_comm ((-1 : ℝ) ^ _)] using hadd.symm
      rw [hsum0, mul_zero, mul_zero]
    rw [hpow, mul_zero]
  simpa [P, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_X, add_sub_assoc] using hvanish P hdeg

/-- Carlitz-inversion identity for `probDegPolyBellPoly`: for all $n \in \mathbb{N}$,
$\sum_{l=1}^n S_{1, \lambda}(n, l)\, \mathrm{Bel}_{l, \lambda}^{(k, Y)}(x) =
\sum_{j=1}^n \sum_{l=1}^j \frac{(1)_{l, \lambda}}{l^{k - 1}} {j \brace l}_Y S_1(n, j) x^l$. -/
theorem sum_carlitzStirlingFirst_mul_probDegPolyBellPoly
    (k : ℤ) (Y : Ω → ℝ) (μ : Measure Ω) [IsProbabilityMeasure μ] (lam x : ℝ)
    (hY : 0 ∈ interior (integrableExpSet Y μ)) (n : ℕ) :
    ∑ l ∈ Finset.Icc 1 n, carlitzStirlingFirst lam n l * probDegPolyBellPoly k Y μ lam x l =
      ∑ j ∈ Finset.Icc 1 n, ∑ l ∈ Finset.Icc 1 j,
        degenerateDescFactorial lam 1 l / (l : ℝ) ^ (k - 1) *
          probStirlingSecond Y μ j l * (Nat.signedStirlingFirst n j : ℝ) * x ^ l := by
  let S : ℝ⟦X⟧ :=
    PowerSeries.subst (paperDegLog ℝ lam)
      ((degPolyExpSeries ℝ k lam).subst (PowerSeries.C x * (degExpMomentSeries Y μ lam - 1)))
  have hp_deg : PowerSeries.HasSubst (paperDegLog ℝ lam) :=
    PowerSeries.HasSubst.of_constantCoeff_zero' (constantCoeff_paperDegLog lam)
  have h1 : PowerSeries.coeff n S =
      (n.factorial : ℝ)⁻¹ * ∑ l ∈ Finset.Icc 1 n,
        carlitzStirlingFirst lam n l * probDegPolyBellPoly k Y μ lam x l := by
    dsimp only [S]
    rw [subst_degPolyExpSeries_degExpMomentSeries_sub_one k Y μ lam x,
      PowerSeries.coeff_subst' hp_deg]
    have hpow_l : ∀ l : ℕ, PowerSeries.coeff n ((paperDegLog ℝ lam) ^ l) =
        (l.factorial : ℝ) * ((n.factorial : ℝ)⁻¹ * carlitzStirlingFirst lam n l) := fun l ↦ by
      rw [paperDegLog_pow_eq_factorial_smul_carlitzStirlingFirstPow, PowerSeries.coeff_smul,
        coeff_carlitzStirlingFirstPow, smul_eq_mul, eq_ratCast]
      simp [Rat.cast_natCast]
    have hfin : (fun l : ℕ ↦
        PowerSeries.coeff l (PowerSeries.mk fun m ↦
          if m = 0 then 0 else (m.factorial : ℝ)⁻¹ * probDegPolyBellPoly k Y μ lam x m) •
          PowerSeries.coeff n ((paperDegLog ℝ lam) ^ l)).support ⊆
        (Finset.Icc 1 n : Set ℕ) := by
      intro l hl
      rw [Function.mem_support] at hl
      rw [Finset.mem_coe, Finset.mem_Icc]
      rcases eq_or_ne l 0 with rfl | hl0
      · exact False.elim (hl (by simp))
      · refine ⟨Nat.one_le_iff_ne_zero.mpr hl0, ?_⟩
        by_contra hln
        have hgt : n < l := by omega
        exact hl (by simp [hpow_l l, carlitzStirlingFirst_eq_zero_of_lt lam hgt])
    rw [finsum_eq_sum_of_support_subset _ hfin, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    have hl1 : 1 ≤ l := (Finset.mem_Icc.mp hl).1
    have hl0 : l ≠ 0 := by omega
    have hlf : (l.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero l)
    rw [smul_eq_mul, PowerSeries.coeff_mk, ite_eq_right hl0, hpow_l l]
    field_simp [hlf]
  have hdeg_log_sub : (degExpMomentSeries Y μ lam).subst (paperDegLog ℝ lam) =
      (mgfPowerSeries Y μ).subst (PowerSeries.log ℝ) := by
    have hdeg_ts : degExpMomentSeries Y μ lam =
        (mgfPowerSeries Y μ).subst (PowerSeries.degLog lam) := by
      have hMomY : ∀ m : ℕ, Integrable (fun ω ↦ Y ω ^ m) μ := fun m ↦
        integrable_pow_of_mem_interior_integrableExpSet hY m
      ext m
      rw [coeff_degExpMomentSeries_eq_sum_degenerateStirlingFirst hMomY lam m]
      have hsub : PowerSeries.HasSubst (PowerSeries.degLog lam) :=
        PowerSeries.HasSubst.of_constantCoeff_zero' (by simp)
      rw [PowerSeries.coeff_subst' hsub]
      have hfin : (fun d : ℕ ↦ PowerSeries.coeff d (mgfPowerSeries Y μ) •
            PowerSeries.coeff m ((PowerSeries.degLog lam) ^ d)).support ⊆
          (Finset.range (m + 1) : Set ℕ) := by
        intro d hd
        rw [Function.mem_support] at hd
        rw [Finset.mem_coe, Finset.mem_range]
        by_contra hdm
        have hgt : m < d := by omega
        have hpow0 : PowerSeries.coeff m ((PowerSeries.degLog lam) ^ d) = 0 := by
          rw [degLog_pow_eq_factorial_smul_degStirlingFirstPow, PowerSeries.coeff_smul,
            coeff_degStirlingFirstPow, degenerateStirlingFirst_eq_zero_of_lt lam hgt, mul_zero,
            smul_zero]
        exact hd (by simp [hpow0])
      rw [finsum_eq_sum_of_support_subset _ hfin, Finset.mul_sum]
      refine Finset.sum_congr rfl fun d _ ↦ ?_
      rw [smul_eq_mul, coeff_mgfPowerSeries, degLog_pow_eq_factorial_smul_degStirlingFirstPow,
        PowerSeries.coeff_smul, coeff_degStirlingFirstPow, smul_eq_mul, eq_ratCast]
      push_cast
      have hd0 : (d.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d)
      have hm0 : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
      field_simp [hd0, hm0]
    rw [hdeg_ts, PowerSeries.subst_comp_subst_apply
        (PowerSeries.HasSubst.of_constantCoeff_zero' (by simp)) hp_deg,
      subst_degLog_paperDegLog]
  have hS_alt : S = (degPolyExpSeries ℝ k lam).subst
      (PowerSeries.C x * ((mgfPowerSeries Y μ).subst (PowerSeries.log ℝ) - 1)) := by
    dsimp only [S]
    have hu0 : PowerSeries.constantCoeff (PowerSeries.C x * (degExpMomentSeries Y μ lam - 1)) =
        0 := by simp
    rw [PowerSeries.subst_comp_subst_apply (PowerSeries.HasSubst.of_constantCoeff_zero' hu0) hp_deg,
      PowerSeries.subst_mul hp_deg, PowerSeries.subst_C, PowerSeries.subst_sub hp_deg,
      ← PowerSeries.coe_substAlgHom hp_deg, map_one, PowerSeries.coe_substAlgHom hp_deg,
      hdeg_log_sub]
    rfl
  have h2 : PowerSeries.coeff n S =
      (n.factorial : ℝ)⁻¹ * ∑ j ∈ Finset.Icc 1 n, ∑ l ∈ Finset.Icc 1 j,
        degenerateDescFactorial lam 1 l / (l : ℝ) ^ (k - 1) *
          probStirlingSecond Y μ j l * (Nat.signedStirlingFirst n j : ℝ) * x ^ l := by
    rw [hS_alt]
    let v : ℝ⟦X⟧ := PowerSeries.C x * ((mgfPowerSeries Y μ).subst (PowerSeries.log ℝ) - 1)
    have hv0 : PowerSeries.constantCoeff v = 0 := by
      rw [map_mul, map_sub, PowerSeries.constantCoeff_C]
      have hlog_sub : PowerSeries.constantCoeff ((mgfPowerSeries Y μ).subst (PowerSeries.log ℝ)) =
          1 := by
        change MvPowerSeries.constantCoeff ((mgfPowerSeries Y μ).subst (PowerSeries.log ℝ)) = 1
        rw [PowerSeries.constantCoeff_subst PowerSeries.HasSubst.log, finsum_eq_single _ 0]
        · simp [moment_def]
        · intro d hd
          obtain ⟨d', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd
          have hlog0 : MvPowerSeries.constantCoeff (PowerSeries.log ℝ) = 0 := by
            change PowerSeries.constantCoeff (PowerSeries.log ℝ) = 0
            simp
          rw [map_pow, hlog0, zero_pow (Nat.succ_ne_zero d'), smul_zero]
      rw [hlog_sub, map_one, sub_self, mul_zero]
    have hv : PowerSeries.HasSubst v := PowerSeries.HasSubst.of_constantCoeff_zero' hv0
    have hv_pow : ∀ l : ℕ, PowerSeries.coeff n (v ^ l) =
        x ^ l * (l.factorial : ℝ) * ∑ j ∈ Finset.range (n + 1),
          ((j.factorial : ℝ)⁻¹ * probStirlingSecond Y μ j l) *
            ((j.factorial : ℝ) * ((n.factorial : ℝ)⁻¹ * (Nat.signedStirlingFirst n j : ℝ))) := by
      intro l
      have hsub_log :
          ((l.factorial : ℝ)⁻¹ • ((mgfPowerSeries Y μ).subst (PowerSeries.log ℝ) - 1) ^ l) =
            ((l.factorial : ℝ)⁻¹ • (mgfPowerSeries Y μ - 1) ^ l).subst (PowerSeries.log ℝ) := by
        rw [PowerSeries.subst_smul PowerSeries.HasSubst.log,
          PowerSeries.subst_pow PowerSeries.HasSubst.log,
          PowerSeries.subst_sub PowerSeries.HasSubst.log,
          ← PowerSeries.coe_substAlgHom PowerSeries.HasSubst.log, map_one,
          PowerSeries.coe_substAlgHom PowerSeries.HasSubst.log]
      have h_inner : PowerSeries.coeff n
          (((mgfPowerSeries Y μ).subst (PowerSeries.log ℝ) - 1) ^ l) =
          (l.factorial : ℝ) * PowerSeries.coeff n
            (((l.factorial : ℝ)⁻¹ • (mgfPowerSeries Y μ - 1) ^ l).subst (PowerSeries.log ℝ)) := by
        have hl0 : (l.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero l)
        rw [← hsub_log, PowerSeries.coeff_smul, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hl0,
          one_mul]
      rw [show v ^ l = PowerSeries.C (x ^ l) *
          ((mgfPowerSeries Y μ).subst (PowerSeries.log ℝ) - 1) ^ l by
        simp [v, mul_pow, ← map_pow], PowerSeries.coeff_C_mul, h_inner,
        inv_factorial_smul_mgfPowerSeries_sub_one_pow,
        PowerSeries.coeff_subst' PowerSeries.HasSubst.log]
      have hpow_j : ∀ j : ℕ, PowerSeries.coeff n ((PowerSeries.log ℝ) ^ j) =
          (j.factorial : ℝ) * ((n.factorial : ℝ)⁻¹ * (Nat.signedStirlingFirst n j : ℝ)) := by
        intro j
        rw [PowerSeries.log_pow_eq_factorial_smul_stirlingFirstPow, PowerSeries.coeff_smul,
          PowerSeries.coeff_stirlingFirstPow, smul_eq_mul, eq_ratCast, Rat.cast_div,
          Rat.cast_intCast, Rat.cast_natCast, div_eq_inv_mul,
          mul_comm _ (Nat.signedStirlingFirst n j : ℝ)]
      have hfin_j : (fun j : ℕ ↦
          PowerSeries.coeff j (PowerSeries.mk fun m ↦
            (m.factorial : ℝ)⁻¹ * probStirlingSecond Y μ m l) •
            PowerSeries.coeff n ((PowerSeries.log ℝ) ^ j)).support ⊆
          (Finset.range (n + 1) : Set ℕ) := by
        intro j hj
        rw [Function.mem_support] at hj
        rw [Finset.mem_coe, Finset.mem_range]
        by_contra hjn
        have hgt : n < j := by omega
        exact hj (by simp [hpow_j j, Nat.signedStirlingFirst_eq_zero_of_lt hgt])
      rw [finsum_eq_sum_of_support_subset _ hfin_j, ← mul_assoc]
      refine congrArg (fun z ↦ x ^ l * (l.factorial : ℝ) * z) ?_
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [smul_eq_mul, PowerSeries.coeff_mk, hpow_j j]
    have hfin_l : (fun l : ℕ ↦ PowerSeries.coeff l (degPolyExpSeries ℝ k lam) •
          PowerSeries.coeff n (v ^ l)).support ⊆ (Finset.Icc 1 n : Set ℕ) := by
      intro l hl
      rw [Function.mem_support] at hl
      rw [Finset.mem_coe, Finset.mem_Icc]
      rcases eq_or_ne l 0 with rfl | hl0
      · exact False.elim (hl (by simp))
      · refine ⟨Nat.one_le_iff_ne_zero.mpr hl0, ?_⟩
        by_contra hln
        have hgt : n < l := by omega
        have hzero : PowerSeries.coeff n (v ^ l) = 0 := by
          rw [hv_pow l]
          have hsum0 : ∑ j ∈ Finset.range (n + 1),
              ((j.factorial : ℝ)⁻¹ * probStirlingSecond Y μ j l) *
                ((j.factorial : ℝ) *
                  ((n.factorial : ℝ)⁻¹ * (Nat.signedStirlingFirst n j : ℝ))) = 0 := by
            refine Finset.sum_eq_zero fun j hj ↦ ?_
            have hjl : j < l := lt_of_lt_of_le (Finset.mem_range.mp hj) (by omega)
            rw [probStirlingSecond_eq_zero_of_lt hjl, mul_zero, zero_mul]
          rw [hsum0, mul_zero]
        exact hl (by simp [hzero])
    change PowerSeries.coeff n ((degPolyExpSeries ℝ k lam).subst v) = _
    rw [PowerSeries.coeff_subst' hv, finsum_eq_sum_of_support_subset _ hfin_l]
    have hsimp_inner : ∀ l ∈ Finset.Icc 1 n,
        PowerSeries.coeff l (degPolyExpSeries ℝ k lam) • PowerSeries.coeff n (v ^ l) =
          ∑ j ∈ Finset.Icc 1 n,
            (n.factorial : ℝ)⁻¹ * (degenerateDescFactorial lam 1 l / (l : ℝ) ^ (k - 1) *
              probStirlingSecond Y μ j l * (Nat.signedStirlingFirst n j : ℝ) * x ^ l) := by
      intro l hl
      have hl1 : 1 ≤ l := (Finset.mem_Icc.mp hl).1
      have hl0 : l ≠ 0 := by omega
      have hlr : (l : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hl0
      have hpred : ((l - 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hfac_nat : l.factorial = l * (l - 1).factorial := by
        cases l with
        | zero => contradiction
        | succ l' => simp [Nat.factorial_succ]
      rw [smul_eq_mul, coeff_degPolyExpSeries, ite_eq_right hl0, hv_pow l, eq_ratCast]
      simp only [Rat.cast_div, Rat.cast_one, Rat.cast_mul, Rat.cast_natCast, Rat.cast_zpow]
      have hfac_div : (1 / (((l - 1).factorial : ℝ) * (l : ℝ) ^ k)) * (l.factorial : ℝ) =
          1 / (l : ℝ) ^ (k - 1) := by
        rw [hfac_nat, Nat.cast_mul, zpow_sub₀ hlr, zpow_one]
        field_simp [hlr, hpred]
      have hshift : ∑ j ∈ Finset.range (n + 1),
          ((j.factorial : ℝ)⁻¹ * probStirlingSecond Y μ j l) *
            ((j.factorial : ℝ) * ((n.factorial : ℝ)⁻¹ * (Nat.signedStirlingFirst n j : ℝ))) =
          ∑ j ∈ Finset.Icc 1 n,
            probStirlingSecond Y μ j l *
              ((n.factorial : ℝ)⁻¹ * (Nat.signedStirlingFirst n j : ℝ)) := by
        rw [Finset.sum_range_succ']
        have hzero_term : ((0 : ℕ).factorial : ℝ)⁻¹ * probStirlingSecond Y μ 0 l *
            (((0 : ℕ).factorial : ℝ) *
              ((n.factorial : ℝ)⁻¹ * (Nat.signedStirlingFirst n 0 : ℝ))) = 0 := by
          obtain ⟨l', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hl0
          rw [probStirlingSecond_zero_succ]
          simp
        rw [hzero_term, add_zero]
        refine Finset.sum_bij (fun j _ ↦ j + 1)
          (fun j hj ↦ Finset.mem_Icc.mpr ⟨by omega, Finset.mem_range.mp hj⟩)
          (fun j₁ _ j₂ _ h ↦ by omega)
          (fun j hj ↦ ⟨j - 1, Finset.mem_range.mpr (by
            have := Finset.mem_Icc.mp hj; omega), by
            have := Finset.mem_Icc.mp hj; omega⟩)
          (fun j _ ↦ ?_)
        have hjf : ((j + 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        field_simp [hjf]
      rw [hshift, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      calc (1 / (((l - 1).factorial : ℝ) * (l : ℝ) ^ k) * degenerateDescFactorial lam 1 l) *
            (x ^ l * (l.factorial : ℝ) *
              (probStirlingSecond Y μ j l *
                ((n.factorial : ℝ)⁻¹ * (Nat.signedStirlingFirst n j : ℝ))))
          = ((1 / (((l - 1).factorial : ℝ) * (l : ℝ) ^ k)) * (l.factorial : ℝ)) *
              degenerateDescFactorial lam 1 l * probStirlingSecond Y μ j l *
              (n.factorial : ℝ)⁻¹ * (Nat.signedStirlingFirst n j : ℝ) * x ^ l := by ring
        _ = (n.factorial : ℝ)⁻¹ * (degenerateDescFactorial lam 1 l / (l : ℝ) ^ (k - 1) *
              probStirlingSecond Y μ j l * (Nat.signedStirlingFirst n j : ℝ) * x ^ l) := by
            rw [hfac_div]; ring
    rw [Finset.sum_congr rfl hsimp_inner, Finset.sum_comm]
    have hpull : ∑ j ∈ Finset.Icc 1 n, ∑ l ∈ Finset.Icc 1 n,
          (n.factorial : ℝ)⁻¹ * (degenerateDescFactorial lam 1 l / (l : ℝ) ^ (k - 1) *
            probStirlingSecond Y μ j l * (Nat.signedStirlingFirst n j : ℝ) * x ^ l) =
        (n.factorial : ℝ)⁻¹ * ∑ j ∈ Finset.Icc 1 n, ∑ l ∈ Finset.Icc 1 n,
          degenerateDescFactorial lam 1 l / (l : ℝ) ^ (k - 1) *
            probStirlingSecond Y μ j l * (Nat.signedStirlingFirst n j : ℝ) * x ^ l := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.mul_sum]
    rw [hpull]
    congr 1
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjIcc : Finset.Icc 1 j ⊆ Finset.Icc 1 n :=
      Finset.Icc_subset_Icc_right (Finset.mem_Icc.mp hj).2
    refine (Finset.sum_subset hjIcc fun l hl hnot ↦ ?_).symm
    have hjl : j < l := by
      rw [Finset.mem_Icc] at hl hnot
      omega
    rw [probStirlingSecond_eq_zero_of_lt hjl, mul_zero, zero_mul, zero_mul]
  have hn0 : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have heq := h1.symm.trans h2
  exact mul_left_cancel₀ (inv_ne_zero hn0) heq

/-- Counterexample on a Bernoulli($1/2$) distribution with $\lambda = 2 \neq 0$ showing that the
un-repaired $m \in \mathbb{Z}$ and $n$-subscript displays fail at $m = 0$ (and at $m = 1, n = 2$ for
the $x = 1$ specialization) under all standing assumptions. -/
theorem counterexample_theorem21_source_zero :
    let μ : Measure ℝ := bernoulliMeasure (1 : ℝ) 0 ⟨1 / 2, by norm_num, by norm_num⟩
    let Y : ℝ → ℝ := id
    let lam : ℝ := 2
    lam ≠ 0 ∧ IsProbabilityMeasure μ ∧ 0 ∈ interior (integrableExpSet Y μ) ∧
      probDegPolyBellPoly 1 Y μ lam 1 0 ≠
        ∑ n ∈ Finset.Icc 1 0,
          degenerateDescFactorial lam 1 n * probDegStirlingSecond Y μ lam 0 n * (1 : ℝ) ^ n ∧
      probDegPolyBellNum 1 Y μ lam 2 ≠
        ∑ n ∈ Finset.Icc 1 1,
          degenerateDescFactorial lam 1 n * probDegStirlingSecond Y μ lam 1 n := by
  intro μ Y lam
  have hY : 0 ∈ interior (integrableExpSet Y μ) := by
    have hexp : integrableExpSet Y μ = Set.univ := by
      ext t
      simp [integrableExpSet, μ, integrable_bernoulliMeasure]
    simp [hexp]
  refine ⟨by norm_num, inferInstance, hY, by simp, ?_⟩
  have hE1 : PowerSeries.coeff 1 (degExpMomentSeries Y μ lam - 1) = 1 / 2 := by
    rw [map_sub, coeff_degExpMomentSeries, PowerSeries.coeff_one, ite_eq_right (by decide),
      sub_zero, Nat.factorial_one, Nat.cast_one, inv_one, one_mul]
    simp_rw [degenerateDescFactorial_one]
    dsimp only [Y, μ]
    rw [integral_bernoulliMeasure]
    norm_num
  have hE2 : PowerSeries.coeff 2 (degExpMomentSeries Y μ lam - 1) = -(1 / 4 : ℝ) := by
    rw [map_sub, coeff_degExpMomentSeries, PowerSeries.coeff_one, ite_eq_right (by decide),
      sub_zero]
    have hint : ∫ y, degenerateDescFactorial lam (Y y) 2 ∂μ = -(1 / 2 : ℝ) := by
      simp_rw [degenerateDescFactorial_two]
      dsimp only [Y, μ, lam]
      rw [integral_bernoulliMeasure]
      norm_num
    rw [hint]
    norm_num [Nat.factorial]
  have hs11 : probDegStirlingSecond Y μ lam 1 1 = 1 / 2 := by
    rw [probDegStirlingSecond_def, pow_one, PowerSeries.coeff_smul, hE1]
    norm_num
  have hs21 : probDegStirlingSecond Y μ lam 2 1 = -(1 / 2 : ℝ) := by
    rw [probDegStirlingSecond_def, pow_one, PowerSeries.coeff_smul, hE2]
    norm_num [Nat.factorial]
  have hs22 : probDegStirlingSecond Y μ lam 2 2 = 1 / 4 := by
    rw [probDegStirlingSecond_def, PowerSeries.coeff_smul, pow_two, PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    have hE0 : PowerSeries.coeff 0 (degExpMomentSeries Y μ lam - 1) = 0 := by
      rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_sub,
        constantCoeff_degExpMomentSeries, map_one, sub_self]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      Nat.sub_zero, Nat.reduceSub, Nat.sub_self, hE0, hE1, zero_mul, mul_zero, add_zero]
    norm_num [Nat.factorial]
  rw [probDegPolyBellNum_one_eq_sum Y μ lam (by decide : (2 : ℕ) ≠ 0),
    Finset.sum_Icc_succ_top (by decide : 1 ≤ 2), Finset.Icc_self, Finset.sum_singleton,
    Finset.sum_singleton, degenerateDescFactorial_one, degenerateDescFactorial_two, hs11, hs21,
    hs22]
  norm_num [lam]

/-- Counterexample on a Bernoulli($1/2$) distribution with $\lambda = 2 \neq 0$ showing that the
un-repaired identity with $S_1(n, l)$ instead of $S_1(n, j)$ fails at $k = 1, n = 2, x = 1$
under all standing assumptions. -/
theorem counterexample_theorem24_source_typo :
    let μ : Measure ℝ := bernoulliMeasure (1 : ℝ) 0 ⟨1 / 2, by norm_num, by norm_num⟩
    let Y : ℝ → ℝ := id
    let lam : ℝ := 2
    lam ≠ 0 ∧ IsProbabilityMeasure μ ∧ 0 ∈ interior (integrableExpSet Y μ) ∧
      (∑ l ∈ Finset.Icc 1 2, carlitzStirlingFirst lam 2 l *
          probDegPolyBellPoly 1 Y μ lam 1 l) ≠
        ∑ j ∈ Finset.Icc 1 2, ∑ l ∈ Finset.Icc 1 j,
          degenerateDescFactorial lam 1 l / (l : ℝ) ^ ((1 : ℤ) - 1) *
            probStirlingSecond Y μ j l * (Nat.signedStirlingFirst 2 l : ℝ) * (1 : ℝ) ^ l := by
  intro μ Y lam
  have hY : 0 ∈ interior (integrableExpSet Y μ) := by
    have hexp : integrableExpSet Y μ = Set.univ := by
      ext t
      simp [integrableExpSet, μ, integrable_bernoulliMeasure]
    simp [hexp]
  refine ⟨by norm_num, inferInstance, hY, ?_⟩
  rw [sum_carlitzStirlingFirst_mul_probDegPolyBellPoly 1 Y μ lam 1 hY 2]
  have hp21 : probStirlingSecond Y μ 2 1 = 1 / 2 := by
    rw [probStirlingSecond_def, pow_one, PowerSeries.coeff_smul, map_sub, coeff_mgfPowerSeries,
      PowerSeries.coeff_one, ite_eq_right (by decide), sub_zero, moment_def]
    dsimp only [Y, μ]
    rw [integral_bernoulliMeasure]
    norm_num [Nat.factorial]
  have hs21 : Nat.signedStirlingFirst 2 1 = -1 := by
    rw [Nat.signedStirlingFirst_def]
    norm_num [Nat.stirlingFirst]
  have hs22 : Nat.signedStirlingFirst 2 2 = 1 := by
    rw [Nat.signedStirlingFirst_def]
    norm_num [Nat.stirlingFirst]
  simp only [Finset.sum_Icc_succ_top (by decide : 1 ≤ 2), Finset.Icc_self, Finset.sum_singleton,
    one_pow, mul_one, degenerateDescFactorial_one, hp21, hs21, hs22, Int.cast_one, Int.cast_neg]
  norm_num

/-- Differential-difference identity for `probDegPolyBellPoly`: for all $n \in \mathbb{N}$,
$\sum_{m=1}^n \binom{n}{m} \mathrm{Bel}_{m, \lambda}^{(k - 1, Y)}(x) E[Y (Y - \lambda)_{n - m,
\lambda}] = \sum_{m=0}^{n - 1} \binom{n}{m} \mathrm{Bel}_{m + 1, \lambda}^{(k, Y)}(x) E[(Y)_{n
- m, \lambda}]$. -/
theorem sum_choose_probDegPolyBellPoly_mul_expect_eq
    (k : ℤ) (Y : Ω → ℝ) (μ : Measure Ω) [IsProbabilityMeasure μ] (lam x : ℝ) (n : ℕ) :
    ∑ m ∈ Finset.Icc 1 n, (n.choose m : ℝ) * probDegPolyBellPoly (k - 1) Y μ lam x m *
        ∫ ω, Y ω * degenerateDescFactorial lam (Y ω - lam) (n - m) ∂μ =
      ∑ m ∈ Finset.range n, (n.choose m : ℝ) * probDegPolyBellPoly k Y μ lam x (m + 1) *
        ∫ ω, degenerateDescFactorial lam (Y ω) (n - m) ∂μ := by
  let E_ps : ℝ⟦X⟧ := degExpMomentSeries Y μ lam - 1
  let F_ps : ℝ⟦X⟧ := (degPolyExpSeries ℝ k lam).subst (PowerSeries.C x * E_ps)
  let G_ps : ℝ⟦X⟧ := (degPolyExpSeries ℝ (k - 1) lam).subst (PowerSeries.C x * E_ps)
  let H_ps : ℝ⟦X⟧ := d⁄dX (degExpMomentSeries Y μ lam)
  have hE0 : PowerSeries.constantCoeff E_ps = 0 := by simp [E_ps]
  have hu0 : PowerSeries.constantCoeff (PowerSeries.C x * E_ps) = 0 := by simp [E_ps]
  have hu : PowerSeries.HasSubst (PowerSeries.C x * E_ps) :=
    PowerSeries.HasSubst.of_constantCoeff_zero' hu0
  have hderiv_ps : d⁄dX E_ps = H_ps := by
    simp [E_ps, H_ps, map_sub]
  have hchain : d⁄dX F_ps =
      ((d⁄dX (degPolyExpSeries ℝ k lam)).subst (PowerSeries.C x * E_ps)) *
        (PowerSeries.C x * H_ps) := by
    have h1 := PowerSeries.derivative_subst (f := degPolyExpSeries ℝ k lam) hu
    have hdx : d⁄dX (PowerSeries.C x * E_ps) = PowerSeries.C x * H_ps := by
      rw [← PowerSeries.smul_eq_C_mul, Derivation.map_smul, PowerSeries.smul_eq_C_mul, hderiv_ps]
    simpa [F_ps, hdx, smul_eq_mul] using h1
  have hode : E_ps * d⁄dX F_ps = G_ps * H_ps := by
    calc E_ps * d⁄dX F_ps
        = ((PowerSeries.C x * E_ps) *
            ((d⁄dX (degPolyExpSeries ℝ k lam)).subst (PowerSeries.C x * E_ps))) * H_ps := by
          rw [hchain]; ring
      _ = (((PowerSeries.X * d⁄dX (degPolyExpSeries ℝ k lam)).subst (PowerSeries.C x * E_ps))) *
            H_ps := by
          rw [PowerSeries.subst_mul hu, PowerSeries.subst_X hu]
      _ = G_ps * H_ps := by
          rw [X_mul_derivative_degPolyExpSeries]
  have hH_coeff : ∀ l : ℕ, PowerSeries.coeff l H_ps =
      (l.factorial : ℝ)⁻¹ * ∫ ω, Y ω * degenerateDescFactorial lam (Y ω - lam) l ∂μ := by
    intro l
    rw [PowerSeries.coeff_derivative, coeff_degExpMomentSeries]
    have hfun : (fun ω ↦ degenerateDescFactorial lam (Y ω) (l + 1)) =
        fun ω ↦ Y ω * degenerateDescFactorial lam (Y ω - lam) l := by
      ext ω
      rw [degenerateDescFactorial_def, Finset.prod_range_succ', Nat.cast_zero, zero_mul, sub_zero,
        degenerateDescFactorial_def]
      rw [mul_comm _ (Y ω)]
      congr 1
      refine Finset.prod_congr rfl fun (j : ℕ) _ ↦ ?_
      change Y ω - ((j + 1 : ℕ) : ℝ) * lam = Y ω - lam - (j : ℝ) * lam
      push_cast
      ring
    rw [hfun, Nat.factorial_succ]
    push_cast
    have hl0 : (l.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero l)
    have hl1 : ((l : ℝ) + 1) ≠ 0 := by positivity
    field_simp [hl0, hl1]
  have hlhs_coeff : PowerSeries.coeff n (G_ps * H_ps) =
      (n.factorial : ℝ)⁻¹ * ∑ m ∈ Finset.Icc 1 n,
        (n.choose m : ℝ) * probDegPolyBellPoly (k - 1) Y μ lam x m *
          ∫ ω, Y ω * degenerateDescFactorial lam (Y ω - lam) (n - m) ∂μ := by
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    have hshift : ∑ m ∈ Finset.range (n + 1),
        PowerSeries.coeff m G_ps * PowerSeries.coeff (n - m) H_ps =
        ∑ m ∈ Finset.Icc 1 n, PowerSeries.coeff m G_ps * PowerSeries.coeff (n - m) H_ps := by
      rw [Finset.sum_range_succ']
      have hG0 : PowerSeries.coeff 0 G_ps = 0 := by
        dsimp [G_ps]
        rw [subst_degPolyExpSeries_degExpMomentSeries_sub_one, PowerSeries.coeff_mk,
          ite_eq_left rfl]
      rw [hG0, zero_mul, add_zero]
      refine Finset.sum_bij (fun m _ ↦ m + 1)
        (fun m hm ↦ Finset.mem_Icc.mpr ⟨by omega, Finset.mem_range.mp hm⟩)
        (fun m₁ _ m₂ _ h ↦ by omega)
        (fun m hm ↦ ⟨m - 1, Finset.mem_range.mpr (by
          have := Finset.mem_Icc.mp hm; omega), by
          have := Finset.mem_Icc.mp hm; omega⟩)
        (fun m _ ↦ rfl)
    rw [hshift, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
    have hmn : m ≤ n := (Finset.mem_Icc.mp hm).2
    have hm0 : m ≠ 0 := by omega
    dsimp [G_ps]
    rw [subst_degPolyExpSeries_degExpMomentSeries_sub_one, PowerSeries.coeff_mk,
      ite_eq_right hm0, hH_coeff (n - m)]
    have hfac_nat : n.choose m * m.factorial * (n - m).factorial = n.factorial :=
      Nat.choose_mul_factorial_mul_factorial hmn
    have hfac_r : (n.choose m : ℝ) * (m.factorial : ℝ) * ((n - m).factorial : ℝ) =
        (n.factorial : ℝ) := by exact_mod_cast hfac_nat
    have hmf : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    have hnmf : ((n - m).factorial : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - m))
    have hnf : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    field_simp [hmf, hnmf, hnf]
    rw [mul_assoc, ← hfac_r]
    ring
  have hrhs_coeff : PowerSeries.coeff n (E_ps * d⁄dX F_ps) =
      (n.factorial : ℝ)⁻¹ * ∑ m ∈ Finset.range n,
        (n.choose m : ℝ) * probDegPolyBellPoly k Y μ lam x (m + 1) *
          ∫ ω, degenerateDescFactorial lam (Y ω) (n - m) ∂μ := by
    rw [mul_comm, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.sum_range_succ]
    have hEn0 : PowerSeries.coeff (n - n) E_ps = 0 := by
      rw [Nat.sub_self, PowerSeries.coeff_zero_eq_constantCoeff_apply, hE0]
    rw [hEn0, mul_zero, add_zero, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hmn : m < n := Finset.mem_range.mp hm
    have hm_le : m ≤ n := hmn.le
    have hnm0 : n - m ≠ 0 := by omega
    have hF_m : PowerSeries.coeff m (d⁄dX F_ps) =
        (m.factorial : ℝ)⁻¹ * probDegPolyBellPoly k Y μ lam x (m + 1) := by
      dsimp [F_ps]
      rw [PowerSeries.coeff_derivative, subst_degPolyExpSeries_degExpMomentSeries_sub_one,
        PowerSeries.coeff_mk, ite_eq_right (Nat.succ_ne_zero m), Nat.factorial_succ]
      push_cast
      have hmf : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
      have hm1 : ((m : ℝ) + 1) ≠ 0 := by positivity
      field_simp [hmf, hm1]
    have hE_nm : PowerSeries.coeff (n - m) E_ps =
        ((n - m).factorial : ℝ)⁻¹ * ∫ ω, degenerateDescFactorial lam (Y ω) (n - m) ∂μ := by
      dsimp [E_ps]
      rw [map_sub, coeff_degExpMomentSeries, PowerSeries.coeff_one, ite_eq_right hnm0, sub_zero]
    rw [hF_m, hE_nm]
    have hfac_nat : n.choose m * m.factorial * (n - m).factorial = n.factorial :=
      Nat.choose_mul_factorial_mul_factorial hm_le
    have hfac_r : (n.choose m : ℝ) * (m.factorial : ℝ) * ((n - m).factorial : ℝ) =
        (n.factorial : ℝ) := by exact_mod_cast hfac_nat
    have hmf : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    have hnmf : ((n - m).factorial : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - m))
    have hnf : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    field_simp [hmf, hnmf, hnf]
    rw [mul_assoc, ← hfac_r]
    ring
  have heq := congrArg (PowerSeries.coeff n) hode
  rw [hrhs_coeff, hlhs_coeff] at heq
  have hnf : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  exact (mul_left_cancel₀ (inv_ne_zero hnf) heq).symm

end ExplicitFormulas

end Papers.arxiv_2503_06616
