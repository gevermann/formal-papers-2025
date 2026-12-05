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

public import Mathlib.Probability.Distributions.Gamma
public import Papers.arxiv_2503_06616.MainTheorems

import TauCeti.Analysis.Analytic.OfScalars
import TauCeti.Probability.Distributions.Gamma.Basic
import TauCeti.Probability.Distributions.Gamma.Sum

/-!
# Limits, Degenerate Logarithm, Analytic Generating Functions, and Gamma Identities

Formalization of the classical $\lambda \to 0$ limits, Carlitz degenerate logarithm identities,
analytic generating-series expansions near $t = 0$, pushforward distribution transfer (`HasLaw`),
and the Gamma computations from Remark 2.4 in Sections 1 and 2 of `arXiv:2503.06616v1`.

## Main declarations

- `Papers.arxiv_2503_06616.tendsto_degenerateStirlingSecond_zero`,
  `Papers.arxiv_2503_06616.tendsto_carlitzStirlingFirst_zero`: $\lambda \to 0$ limits of
  ${n \brace k}_\lambda$ and $S_{1, \lambda}(n, k)$.
- `Papers.arxiv_2503_06616.carlitzStirlingFirst_one_right`,
  `Papers.arxiv_2503_06616.coeff_paperDegLog_of_ne_zero`,
  `Papers.arxiv_2503_06616.paperRealDegLog`,
  `Papers.arxiv_2503_06616.hasSum_paperRealDegLog`,
  `Papers.arxiv_2503_06616.degenerateExp_paperRealDegLog`,
  `Papers.arxiv_2503_06616.paperRealDegLog_degenerateExp`: real degenerate logarithm
  $\log_\lambda(u) = \frac{u^\lambda - 1}{\lambda}$, its Taylor series on $(-1, 1)$, and its
  compositional inversion with $e_\lambda$.
- `Papers.arxiv_2503_06616.degExpMomentSeries_eq_mgfPowerSeries_subst_degLog`,
  `Papers.arxiv_2503_06616.taylorSeries_mgf_sub_one_pow_zero`,
  `Papers.arxiv_2503_06616.eventually_hasSum_probStirlingSecond`,
  `Papers.arxiv_2503_06616.taylorSeries_exp_mgf_sub_one_zero`,
  `Papers.arxiv_2503_06616.eventually_hasSum_probBellPoly`,
  `Papers.arxiv_2503_06616.taylorSeries_degExpMoment_sub_one_pow_zero`,
  `Papers.arxiv_2503_06616.eventually_hasSum_probDegStirlingSecond`,
  `Papers.arxiv_2503_06616.taylorSeries_exp_degExpMoment_sub_one_zero`,
  `Papers.arxiv_2503_06616.eventually_hasSum_probDegBellPoly`,
  `Papers.arxiv_2503_06616.eventually_hasSum_probDegPolyBellPoly`: formal composition and
  convergent neighborhood generating-series identities for eqs. (6), (7), (12), and (17).
- `Papers.arxiv_2503_06616.integrableExpSet_eq_of_hasLaw`,
  `Papers.arxiv_2503_06616.mgf_eq_of_hasLaw`,
  `Papers.arxiv_2503_06616.moment_eq_of_hasLaw`,
  `Papers.arxiv_2503_06616.degExpMoment_eq_of_hasLaw`,
  `Papers.arxiv_2503_06616.degExpMomentSeries_eq_of_hasLaw`: `HasLaw` distribution invariance.
- `Papers.arxiv_2503_06616.integrableExpSet_gammaMeasure`,
  `Papers.arxiv_2503_06616.mgf_gammaMeasure`,
  `Papers.arxiv_2503_06616.moment_gammaMeasure`,
  `Papers.arxiv_2503_06616.mgf_sum_gammaMeasure`,
  `Papers.arxiv_2503_06616.moment_sum_gammaMeasure`,
  `Papers.arxiv_2503_06616.hasSum_moment_sum_gammaMeasure`,
  `Papers.arxiv_2503_06616.sum_choose_rising_factorial_eq_zero_of_gamma`: Gamma MGF, moment, and
  alternating-difference formulas from Remark 2.4.

## Source correspondence

Formalizes the $\lambda \to 0$ limits and degenerate logarithm identities from Section 1 (eqs.
(6)--(7), (10)--(12), (17)) and the Gamma MGF/moment identities of Remark 2.4 (eq. (20-3)) in
`main.tex` (`arXiv:2503.06616v1`).
-/

@[expose] public section

namespace Papers.arxiv_2503_06616

open Finset Filter MeasureTheory ProbabilityTheory
open scoped PowerSeries Topology

/-! ### Limits and real degenerate logarithm -/

section LimitsAndDegLog

/-- Classical limit $\lim_{\lambda \to 0} {n \brace k}_\lambda = {n \brace k}$. -/
theorem tendsto_degenerateStirlingSecond_zero (n k : ℕ) :
    Tendsto (fun lam : ℝ ↦ degenerateStirlingSecond lam n k)
      (𝓝 0) (𝓝 (n.stirlingSecond k : ℝ)) := by
  have hcont : Continuous fun lam : ℝ ↦ degenerateStirlingSecond lam n k := by
    simp_rw [degenerateStirlingSecond_def, degenerateStirlingFirst_def]
    fun_prop
  simpa [degenerateStirlingSecond_zero_left] using hcont.tendsto 0

/-- Classical limit $\lim_{\lambda \to 0} S_{1, \lambda}(n, k) = S_1(n, k)$. -/
theorem tendsto_carlitzStirlingFirst_zero (n k : ℕ) :
    Tendsto (fun lam : ℝ ↦ carlitzStirlingFirst lam n k)
      (𝓝 0) (𝓝 (Nat.signedStirlingFirst n k : ℝ)) := by
  have hcont : Continuous fun lam : ℝ ↦ carlitzStirlingFirst lam n k := by
    simp_rw [carlitzStirlingFirst_def]
    fun_prop
  simpa [carlitzStirlingFirst_zero_left] using hcont.tendsto 0

/-- First-column evaluation $S_{1, \lambda}(n, 1) = \lambda^{n - 1} (1)_{n, 1/\lambda}$ for
nonzero $\lambda$ and $n \ge 1$ over any field $A$. -/
theorem carlitzStirlingFirst_one_right {A : Type*} [Field A] {lam : A} (hlam : lam ≠ 0)
    {n : ℕ} (hn : n ≠ 0) :
    carlitzStirlingFirst lam n 1 = lam ^ (n - 1) * degenerateDescFactorial lam⁻¹ 1 n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  have hmul : lam * carlitzStirlingFirst lam (m + 1) 1 =
      lam * (lam ^ m * degenerateDescFactorial lam⁻¹ 1 (m + 1)) := by
    have hlhs : lam * carlitzStirlingFirst lam (m + 1) 1 =
        (descPochhammer A (m + 1)).eval lam := by
      have hL : lam * carlitzStirlingFirst lam (m + 1) 1 =
          ∑ k ∈ Finset.range (m + 1),
            (Nat.signedStirlingFirst (m + 1) (k + 1) : A) * lam ^ (k + 1) := by
        rw [carlitzStirlingFirst_def, Finset.sum_range_succ', Nat.stirlingSecond_zero_succ,
          Nat.cast_zero, mul_zero, add_zero, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Nat.stirlingSecond_one_right, Nat.cast_one, mul_one, Nat.add_sub_cancel, pow_succ']
        ring
      have hR : (descPochhammer A (m + 1)).eval lam =
          ∑ k ∈ Finset.range (m + 1),
            (Nat.signedStirlingFirst (m + 1) (k + 1) : A) * lam ^ (k + 1) := by
        rw [descPochhammer_eq_sum_signedStirlingFirst, Polynomial.eval_finsetSum,
          Finset.sum_range_succ']
        simp [zsmul_eq_mul]
      exact hL.trans hR.symm
    have hrhs : lam * (lam ^ m * degenerateDescFactorial lam⁻¹ 1 (m + 1)) =
        (descPochhammer A (m + 1)).eval lam := by
      rw [← mul_assoc, ← pow_succ', pow_mul_degenerateDescFactorial, mul_inv_cancel₀ hlam,
        mul_one, degenerateDescFactorial_one_left]
    exact hlhs.trans hrhs.symm
  simpa using mul_left_cancel₀ hlam hmul

/-- First-column coefficient formula for `paperDegLog` when $\lambda \neq 0$ and $n \ge 1$. -/
theorem coeff_paperDegLog_of_ne_zero {R : Type*} [Field R] [Algebra ℚ R] {lam : R}
    (hlam : lam ≠ 0) {n : ℕ} (hn : n ≠ 0) :
    PowerSeries.coeff n (paperDegLog R lam) =
      algebraMap ℚ R (1 / (n.factorial : ℚ)) *
        (lam ^ (n - 1) * degenerateDescFactorial lam⁻¹ 1 n) := by
  rw [paperDegLog_def, coeff_carlitzStirlingFirstPow, carlitzStirlingFirst_one_right hlam hn]

/-- The real degenerate logarithm $\log_\lambda(u) = \frac{u^\lambda - 1}{\lambda}$ for
$\lambda \neq 0$, extended continuously at $\lambda = 0$ by $\log_0(u) = \log u$. -/
noncomputable def paperRealDegLog (lam u : ℝ) : ℝ :=
  if lam = 0 then Real.log u else (u ^ lam - 1) / lam

/-- Unfolding identity for `paperRealDegLog`. -/
theorem paperRealDegLog_def (lam u : ℝ) :
    paperRealDegLog lam u = if lam = 0 then Real.log u else (u ^ lam - 1) / lam :=
  rfl

@[simp, grind =] theorem paperRealDegLog_zero_left (u : ℝ) :
    paperRealDegLog 0 u = Real.log u := by
  simp [paperRealDegLog_def]

/-- Evaluation formula $\log_\lambda(u) = \frac{u^\lambda - 1}{\lambda}$ for $\lambda \neq 0$. -/
theorem paperRealDegLog_of_ne_zero {lam : ℝ} (hlam : lam ≠ 0) (u : ℝ) :
    paperRealDegLog lam u = (u ^ lam - 1) / lam := by
  simp [paperRealDegLog_def, hlam]

@[simp, grind =] theorem paperRealDegLog_one_right (lam : ℝ) :
    paperRealDegLog lam 1 = 0 := by
  by_cases hlam : lam = 0 <;> simp [paperRealDegLog_def, hlam]

/-- Convergent Taylor expansion
$\sum_{n=1}^{\infty} S_{1, \lambda}(n, 1) \frac{t^n}{n!} = \log_\lambda(1 + t)$ for $|t| < 1$. -/
theorem hasSum_paperRealDegLog (lam : ℝ) {t : ℝ} (ht : |t| < 1) :
    HasSum (fun n : ℕ ↦ carlitzStirlingFirst lam n 1 * (t ^ n / (n.factorial : ℝ)))
      (paperRealDegLog lam (1 + t)) := by
  by_cases hlam : lam = 0
  · subst hlam
    simpa [paperRealDegLog_zero_left, Nat.factorial_one, div_eq_mul_inv, mul_assoc] using
      Real.hasSum_signedStirlingFirst_div_factorial 1 ht
  · have hbin := ((Real.hasSum_choose_mul_pow lam ht).sub (hasSum_ite_eq 0 (1 : ℝ))).div_const lam
    rw [paperRealDegLog_of_ne_zero hlam]
    refine hbin.congr_fun fun n ↦ ?_
    cases n with
    | zero => simp
    | succ n =>
      have hdesc : ((n + 1).factorial : ℝ) * Ring.choose lam (n + 1) =
          (descPochhammer ℝ (n + 1)).eval lam := by
        rw [← nsmul_eq_mul, ← Ring.descPochhammer_eq_factorial_smul_choose]
        induction (n + 1) with
        | zero => simp
        | succ k ih =>
          rw [descPochhammer_succ_right, descPochhammer_succ_right, Polynomial.smeval_mul,
            Polynomial.eval_mul, ih, Polynomial.smeval_sub, Polynomial.smeval_X,
            Polynomial.smeval_natCast]; simp
      have hcar : (descPochhammer ℝ (n + 1)).eval lam =
          lam * carlitzStirlingFirst lam (n + 1) 1 := by
        rw [carlitzStirlingFirst_one_right hlam (Nat.succ_ne_zero n), Nat.succ_sub_one,
          ← mul_assoc, ← pow_succ', pow_mul_degenerateDescFactorial, mul_inv_cancel₀ hlam,
          mul_one, degenerateDescFactorial_one_left]
      have hn0 : ((n + 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hch : Ring.choose lam (n + 1) =
          lam * carlitzStirlingFirst lam (n + 1) 1 / ((n + 1).factorial : ℝ) := by
        rw [← hcar, ← hdesc]
        field_simp [hn0]
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, sub_zero]
      rw [hch]
      field_simp [hlam, hn0]

/-- Convergent series
$\sum_{n=1}^{\infty} \lambda^{n - 1} (1)_{n, 1/\lambda} \frac{t^n}{n!} =
\frac{(1 + t)^\lambda - 1}{\lambda}$ for $\lambda \neq 0$ and $|t| < 1$. -/
theorem hasSum_paperRealDegLog_of_ne_zero {lam : ℝ} (hlam : lam ≠ 0) {t : ℝ} (ht : |t| < 1) :
    HasSum (fun n : ℕ ↦ if n = 0 then 0 else
        lam ^ (n - 1) * degenerateDescFactorial lam⁻¹ 1 n * (t ^ n / (n.factorial : ℝ)))
      (((1 + t) ^ lam - 1) / lam) := by
  rw [← paperRealDegLog_of_ne_zero hlam]
  refine (hasSum_paperRealDegLog lam ht).congr_fun fun n ↦ ?_
  cases n with
  | zero => simp
  | succ n =>
    simp [carlitzStirlingFirst_one_right hlam (Nat.succ_ne_zero n)]

/-- Right compositional inversion $e_\lambda(\log_\lambda(1 + t)) = 1 + t$ for $1 + t > 0$. -/
theorem degenerateExp_paperRealDegLog (lam : ℝ) {t : ℝ} (ht : 0 < 1 + t) :
    Real.degenerateExp lam 1 (paperRealDegLog lam (1 + t)) = 1 + t := by
  by_cases hlam : lam = 0
  · subst hlam
    simp [Real.exp_log ht]
  · rw [Real.degenerateExp_of_ne_zero hlam, paperRealDegLog_of_ne_zero hlam]
    have hsimp : 1 + lam * (((1 + t) ^ lam - 1) / lam) = (1 + t) ^ lam := by
      field_simp [hlam]; ring
    rw [hsimp, ← Real.rpow_mul ht.le, mul_one_div_cancel hlam, Real.rpow_one]

/-- Left compositional inversion $\log_\lambda(e_\lambda(1 + t)) = 1 + t$ when $\lambda = 0$ or
$1 + \lambda (1 + t) > 0$. -/
theorem paperRealDegLog_degenerateExp (lam : ℝ) {t : ℝ} (ht : lam = 0 ∨ 0 < 1 + lam * (1 + t)) :
    paperRealDegLog lam (Real.degenerateExp lam 1 (1 + t)) = 1 + t := by
  by_cases hlam : lam = 0
  · subst hlam
    simp
  · have hpos : 0 < 1 + lam * (1 + t) := ht.resolve_left hlam
    rw [Real.degenerateExp_of_ne_zero hlam, paperRealDegLog_of_ne_zero hlam,
      ← Real.rpow_mul hpos.le, one_div_mul_cancel hlam, Real.rpow_one]
    field_simp [hlam]; ring

end LimitsAndDegLog

/-! ### Analytic generating-series expansions near the origin -/

section AnalyticGeneratingSeries

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {Y : Ω → ℝ} {μ : Measure Ω}

private lemma hasFPowerSeriesAt_of_taylorSeries_eq' {f : ℝ → ℝ} (hf : AnalyticAt ℝ f 0) :
    HasFPowerSeriesAt f (FormalMultilinearSeries.ofScalars ℝ
      fun n ↦ PowerSeries.coeff n (TauCeti.taylorSeries f 0)) 0 := by
  convert hf.hasFPowerSeriesAt using 2
  ext n
  rw [hf.hasFPowerSeriesAt.coeff_taylorSeries, FormalMultilinearSeries.coeff_ofScalars]

private lemma coeff_pow_eq_sum_composition' {q : ℝ⟦X⟧}
    (hq0 : PowerSeries.constantCoeff q = 0) (d n : ℕ) :
    PowerSeries.coeff n (q ^ d) =
      ∑ c ∈ Finset.univ.filter (fun c : Composition n ↦ c.length = d),
        ∏ i : Fin c.length, PowerSeries.coeff (c.blocksFun i) q := by
  induction d generalizing n with
  | zero =>
    cases n with
    | zero =>
      simp only [pow_zero, PowerSeries.coeff_one, ↓reduceIte]
      have hu : Finset.univ.filter (fun c : Composition 0 ↦ c.length = 0) =
          {⟨[], by simp, by simp⟩} := by
        ext c
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        exact ⟨fun h ↦ Composition.ext (List.eq_nil_of_length_eq_zero h),
          fun h ↦ by subst h; rfl⟩
      rw [hu, Finset.sum_singleton]
      simp
    | succ n =>
      simp only [pow_zero, PowerSeries.coeff_one, Nat.succ_ne_zero, ↓reduceIte]
      refine (Finset.sum_eq_zero fun c hc ↦ ?_).symm
      have hs := c.blocks_sum
      rw [List.eq_nil_of_length_eq_zero (Finset.mem_filter.mp hc).2] at hs
      simp at hs
  | succ d ih =>
    rw [pow_succ, PowerSeries.coeff_mul]
    have hterm : ∑ x ∈ Finset.antidiagonal n,
        PowerSeries.coeff x.1 (q ^ d) * PowerSeries.coeff x.2 q =
        ∑ x ∈ (Finset.antidiagonal n).filter (fun x ↦ 0 < x.2),
          PowerSeries.coeff x.1 (q ^ d) * PowerSeries.coeff x.2 q := by
      refine (Finset.sum_subset (Finset.filter_subset _ _) fun x hx hnot ↦ ?_).symm
      have hx0 : x.2 = 0 := by
        simpa only [Finset.mem_filter, hx, true_and, not_lt, Nat.le_zero] using hnot
      rw [hx0, PowerSeries.coeff_zero_eq_constantCoeff_apply, hq0, mul_zero]
    rw [hterm]
    simp_rw [ih, Finset.sum_mul, Finset.sum_sigma']
    refine Finset.sum_bij
      (fun s hs ↦
        { blocks := s.2.blocks ++ [s.1.2]
          blocks_pos := fun {i} hi ↦ by
            rcases List.mem_append.mp hi with h1 | h2
            · exact s.2.blocks_pos h1
            · rw [List.mem_singleton.mp h2]
              exact (Finset.mem_filter.mp (Finset.mem_sigma.mp hs).1).2
          blocks_sum := by
            rw [List.sum_append, List.sum_singleton, s.2.blocks_sum]
            exact Finset.mem_antidiagonal.mp
              (Finset.mem_filter.mp (Finset.mem_sigma.mp hs).1).1 })
      (fun s hs ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        change (s.2.blocks ++ [s.1.2]).length = d + 1
        rw [List.length_append, List.length_singleton]
        exact congrArg (· + 1) (Finset.mem_filter.mp (Finset.mem_sigma.mp hs).2).2)
      (fun s₁ hs₁ s₂ hs₂ heq ↦ by
        have hb : s₁.2.blocks ++ [s₁.1.2] = s₂.2.blocks ++ [s₂.1.2] :=
          congrArg Composition.blocks heq
        have hb1 : s₁.2.blocks = s₂.2.blocks := List.append_inj_left' hb rfl
        have hs12 : s₁.1.2 = s₂.1.2 := List.singleton_inj.mp (List.append_inj_right' hb rfl)
        have hsum1 := Finset.mem_antidiagonal.mp (Finset.mem_filter.mp
          (Finset.mem_sigma.mp hs₁).1).1
        have hsum2 := Finset.mem_antidiagonal.mp (Finset.mem_filter.mp
          (Finset.mem_sigma.mp hs₂).1).1
        have hfst : s₁.1 = s₂.1 := Prod.ext (by omega) hs12
        cases s₁; cases s₂; dsimp only at hfst hb1; subst hfst
        exact congrArg _ (Composition.ext hb1)) ?_ ?_
    · intro c hc
      have hlen : c.length = d + 1 := (Finset.mem_filter.mp hc).2
      have hne : c.blocks ≠ [] := fun hnil ↦ by simp [Composition.length, hnil] at hlen
      let a := c.blocks.dropLast
      let b := c.blocks.getLast hne
      have hblocks : c.blocks = a ++ [b] := (List.dropLast_append_getLast hne).symm
      have hasum : a.sum + b = n := by simpa [hblocks, List.sum_append] using c.blocks_sum
      refine ⟨⟨(a.sum, b),
          ⟨a, fun hi ↦ c.blocks_pos (hblocks ▸ List.mem_append_left _ hi), rfl⟩⟩, ?_,
        Composition.ext hblocks.symm⟩
      refine Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_antidiagonal.mpr hasum,
        c.blocks_pos (List.getLast_mem hne)⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
      have hl := congrArg List.length hblocks
      simp only [List.length_append, List.length_singleton] at hl
      change a.length = d
      change c.blocks.length = d + 1 at hlen
      omega
    · intro s _
      have h1 (m : List ℕ) : (∏ i : Fin m.length, PowerSeries.coeff (m.get i) q) =
          (m.map fun k ↦ PowerSeries.coeff k q).prod := by
        rw [← List.prod_ofFn]
        congr 1
        exact List.ext_getElem (by simp) fun _ _ _ ↦ by simp
      have hprod : (∏ i : Fin (s.2.blocks ++ [s.1.2]).length,
            PowerSeries.coeff ((s.2.blocks ++ [s.1.2]).get i) q) =
          (∏ i : Fin s.2.blocks.length, PowerSeries.coeff (s.2.blocks.get i) q) *
            PowerSeries.coeff s.1.2 q := by
        rw [h1, h1, List.map_append, List.prod_append, List.map_singleton, List.prod_singleton]
      simpa [Composition.blocksFun, Composition.length] using hprod.symm

private lemma coeff_subst_eq_sum_range'' (p : ℝ⟦X⟧) {q : ℝ⟦X⟧}
    (hq0 : PowerSeries.constantCoeff q = 0) (n : ℕ) :
    PowerSeries.coeff n (p.subst q) =
      ∑ d ∈ Finset.range (n + 1), PowerSeries.coeff d p * PowerSeries.coeff n (q ^ d) := by
  have hsub : PowerSeries.HasSubst q := PowerSeries.HasSubst.of_constantCoeff_zero' hq0
  rw [PowerSeries.coeff_subst' hsub]
  refine finsum_eq_sum_of_support_subset _ fun d hd ↦ ?_
  rw [Function.mem_support] at hd
  rw [Finset.mem_coe, Finset.mem_range]
  by_contra hnd
  have hlt : n < d := by omega
  have hc0 : PowerSeries.coeff n (q ^ d) = 0 :=
    PowerSeries.coeff_of_lt_order n
      (lt_of_lt_of_le (Nat.cast_lt.mpr hlt)
        (PowerSeries.le_order_pow_of_constantCoeff_eq_zero d hq0))
  exact hd (by simp [hc0])

private lemma taylorSeries_comp_zero' {g u : ℝ → ℝ} (hg : AnalyticAt ℝ g 0)
    (hu : AnalyticAt ℝ u 0) (hu0 : u 0 = 0) :
    TauCeti.taylorSeries (g ∘ u) 0 =
      (TauCeti.taylorSeries g 0).subst (TauCeti.taylorSeries u 0) := by
  let p := TauCeti.taylorSeries g 0
  let q := TauCeti.taylorSeries u 0
  have hq := hasFPowerSeriesAt_of_taylorSeries_eq' hu
  have hq0 : PowerSeries.constantCoeff q = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, hq.coeff_taylorSeries,
      FormalMultilinearSeries.coeff, hq.coeff_zero, hu0]
  have hp : HasFPowerSeriesAt g
      (FormalMultilinearSeries.ofScalars ℝ fun n ↦ PowerSeries.coeff n p) (u 0) :=
    hu0.symm ▸ hasFPowerSeriesAt_of_taylorSeries_eq' hg
  have hcomp := hp.comp hq
  rw [FormalMultilinearSeries.ofScalars_comp_ofScalars] at hcomp
  ext n
  rw [hcomp.coeff_taylorSeries, FormalMultilinearSeries.coeff_ofScalars]
  change ∑ c : Composition n, PowerSeries.coeff c.length p *
      ∏ i : Fin c.length, PowerSeries.coeff (c.blocksFun i) q = PowerSeries.coeff n (p.subst q)
  rw [coeff_subst_eq_sum_range'' p hq0 n,
    ← Finset.sum_fiberwise_of_maps_to (g := fun c : Composition n ↦ c.length)
      (t := Finset.range (n + 1))
      (fun c _ ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le c.length_le))]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  have hcongr : ∑ c ∈ Finset.univ.filter (fun c : Composition n ↦ c.length = d),
      PowerSeries.coeff c.length p * ∏ i : Fin c.length, PowerSeries.coeff (c.blocksFun i) q =
      ∑ c ∈ Finset.univ.filter (fun c : Composition n ↦ c.length = d),
        PowerSeries.coeff d p * ∏ i : Fin c.length, PowerSeries.coeff (c.blocksFun i) q :=
    Finset.sum_congr rfl fun c hc ↦ congrArg (fun k ↦ PowerSeries.coeff k p * _)
      (Finset.mem_filter.mp hc).2
  rw [hcongr, ← Finset.mul_sum, coeff_pow_eq_sum_composition' hq0 d n]

private lemma taylorSeries_real_exp_zero :
    TauCeti.taylorSeries Real.exp 0 = PowerSeries.exp ℝ := by
  have hexp : HasFPowerSeriesAt Real.exp (NormedSpace.expSeries ℝ ℝ) 0 := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.exp_hasFPowerSeriesAt_zero
  ext n
  rw [hexp.coeff_taylorSeries, PowerSeries.coeff_exp, eq_ratCast]
  change (NormedSpace.expSeries ℝ ℝ n) (fun _ ↦ 1) = _
  rw [NormedSpace.expSeries_apply_eq]
  simp

private lemma eventually_hasSum_of_analyticAt_zero {f : ℝ → ℝ} (hf : AnalyticAt ℝ f 0)
    {a : ℕ → ℝ} (ha : TauCeti.taylorSeries f 0 = PowerSeries.mk fun n ↦ (n.factorial : ℝ)⁻¹ * a n) :
    ∀ᶠ t : ℝ in 𝓝 0, HasSum (fun n : ℕ ↦ a n * (t ^ n / (n.factorial : ℝ))) (f t) := by
  obtain ⟨p, r, hball⟩ := hf
  filter_upwards [Metric.eball_mem_nhds (0 : ℝ) hball.r_pos] with t ht
  have hsum := hball.hasSum_sub ht
  refine hsum.congr_fun fun n ↦ ?_
  rw [FormalMultilinearSeries.apply_eq_pow_smul_coeff, sub_zero, smul_eq_mul,
    ← hball.hasFPowerSeriesAt.coeff_taylorSeries, ha, PowerSeries.coeff_mk]
  ring

/-- Formal composition formula $E[e_\lambda^Y(X)] = M_Y(L_\lambda(X))$ whenever
$0 \in \mathrm{int}(\mathcal{D}_{Y, \mu})$. -/
theorem degExpMomentSeries_eq_mgfPowerSeries_subst_degLog
    (hY : 0 ∈ interior (integrableExpSet Y μ)) (lam : ℝ) :
    degExpMomentSeries Y μ lam = (mgfPowerSeries Y μ).subst (PowerSeries.degLog lam) := by
  have hMomY : ∀ m : ℕ, Integrable (fun ω ↦ Y ω ^ m) μ := fun m ↦
    integrable_pow_of_mem_interior_integrableExpSet hY m
  ext n
  rw [coeff_degExpMomentSeries_eq_sum_degenerateStirlingFirst hMomY lam n]
  have hsub : PowerSeries.HasSubst (PowerSeries.degLog lam) :=
    PowerSeries.HasSubst.of_constantCoeff_zero' (by simp)
  rw [PowerSeries.coeff_subst' hsub]
  have hfin : (fun d : ℕ ↦ PowerSeries.coeff d (mgfPowerSeries Y μ) •
        PowerSeries.coeff n ((PowerSeries.degLog lam) ^ d)).support ⊆
      (Finset.range (n + 1) : Set ℕ) := by
    intro m hm
    rw [Function.mem_support] at hm
    rw [Finset.mem_coe, Finset.mem_range]
    by_contra hnm
    have hgt : n < m := by omega
    have hpow0 : PowerSeries.coeff n ((PowerSeries.degLog lam) ^ m) = 0 := by
      rw [degLog_pow_eq_factorial_smul_degStirlingFirstPow, PowerSeries.coeff_smul,
        coeff_degStirlingFirstPow, degenerateStirlingFirst_eq_zero_of_lt lam hgt, mul_zero,
        smul_zero]
    exact hm (by simp [hpow0])
  rw [finsum_eq_sum_of_support_subset _ hfin, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [smul_eq_mul, coeff_mgfPowerSeries, degLog_pow_eq_factorial_smul_degStirlingFirstPow,
    PowerSeries.coeff_smul, coeff_degStirlingFirstPow, smul_eq_mul, eq_ratCast]
  push_cast
  have hm0 : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  have hn0 : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  field_simp [hm0, hn0]

private lemma taylorSeries_mgf_sub_one_zero (hY : 0 ∈ interior (integrableExpSet Y μ)) :
    TauCeti.taylorSeries (fun t ↦ mgf Y μ t - 1) 0 = mgfPowerSeries Y μ - 1 := by
  change TauCeti.taylorSeries (mgf Y μ + fun _ ↦ (-1 : ℝ)) 0 = _
  rw [TauCeti.taylorSeries_add (analyticAt_mgf hY) analyticAt_const,
    taylorSeries_mgf_zero hY, TauCeti.taylorSeries_const, map_neg, map_one, sub_eq_add_neg]

private lemma taylorSeries_degExpMoment_sub_one_zero (hY : 0 ∈ interior (integrableExpSet Y μ))
    (lam : ℝ) :
    TauCeti.taylorSeries (fun t ↦ degExpMoment Y μ lam t - 1) 0 =
      degExpMomentSeries Y μ lam - 1 := by
  change TauCeti.taylorSeries (degExpMoment Y μ lam + fun _ ↦ (-1 : ℝ)) 0 = _
  rw [TauCeti.taylorSeries_add (analyticAt_degExpMoment_zero hY lam) analyticAt_const,
    taylorSeries_degExpMoment_zero hY lam, TauCeti.taylorSeries_const, map_neg, map_one,
    sub_eq_add_neg]

/-- Taylor series at $0$ of $t \mapsto \frac{1}{k!} (M_Y(t) - 1)^k$ equals
$\sum_{n=0}^{\infty} {n \brace k}_Y \frac{X^n}{n!}$. -/
theorem taylorSeries_mgf_sub_one_pow_zero (hY : 0 ∈ interior (integrableExpSet Y μ)) (k : ℕ) :
    TauCeti.taylorSeries (fun t ↦ (k.factorial : ℝ)⁻¹ * (mgf Y μ t - 1) ^ k) 0 =
      PowerSeries.mk fun n ↦ (n.factorial : ℝ)⁻¹ * probStirlingSecond Y μ n k := by
  have han : AnalyticAt ℝ (fun t ↦ mgf Y μ t - 1) 0 := (analyticAt_mgf hY).sub analyticAt_const
  change TauCeti.taylorSeries ((fun _ : ℝ ↦ (k.factorial : ℝ)⁻¹) *
      (fun t ↦ mgf Y μ t - 1) ^ k) 0 = _
  rw [TauCeti.taylorSeries_mul analyticAt_const (han.pow k), TauCeti.taylorSeries_const,
    TauCeti.taylorSeries_pow han k, taylorSeries_mgf_sub_one_zero hY, ← PowerSeries.smul_eq_C_mul,
    inv_factorial_smul_mgfPowerSeries_sub_one_pow]

/-- Convergent neighborhood expansion
$\sum_{n=0}^{\infty} {n \brace k}_Y \frac{t^n}{n!} = \frac{1}{k!} (M_Y(t) - 1)^k$ near $t = 0$. -/
theorem eventually_hasSum_probStirlingSecond (hY : 0 ∈ interior (integrableExpSet Y μ)) (k : ℕ) :
    ∀ᶠ t : ℝ in 𝓝 0,
      HasSum (fun n : ℕ ↦ probStirlingSecond Y μ n k * (t ^ n / (n.factorial : ℝ)))
        ((k.factorial : ℝ)⁻¹ * (mgf Y μ t - 1) ^ k) :=
  eventually_hasSum_of_analyticAt_zero
    (analyticAt_const.mul (((analyticAt_mgf hY).sub analyticAt_const).pow k))
    (taylorSeries_mgf_sub_one_pow_zero hY k)

/-- Taylor series at $0$ of $t \mapsto \exp\bigl(x (M_Y(t) - 1)\bigr)$ equals
$\sum_{n=0}^{\infty} \phi_n^Y(x) \frac{X^n}{n!}$. -/
theorem taylorSeries_exp_mgf_sub_one_zero [IsProbabilityMeasure μ]
    (hY : 0 ∈ interior (integrableExpSet Y μ)) (x : ℝ) :
    TauCeti.taylorSeries (fun t ↦ Real.exp (x * (mgf Y μ t - 1))) 0 =
      PowerSeries.mk fun n ↦ (n.factorial : ℝ)⁻¹ * probBellPoly Y μ x n := by
  let u : ℝ → ℝ := fun t ↦ x * (mgf Y μ t - 1)
  have hsub_an : AnalyticAt ℝ (fun t ↦ mgf Y μ t - 1) 0 :=
    (analyticAt_mgf hY).sub analyticAt_const
  have hu : AnalyticAt ℝ u 0 := analyticAt_const.mul hsub_an
  have hu0 : u 0 = 0 := by simp [u]
  have hts_u : TauCeti.taylorSeries u 0 = PowerSeries.C x * (mgfPowerSeries Y μ - 1) := by
    have hmul := TauCeti.taylorSeries_mul
      (analyticAt_const (𝕜 := ℝ) (v := x) (x := (0 : ℝ))) hsub_an
    have hu_eq : (fun _ : ℝ ↦ x) * (fun t ↦ mgf Y μ t - 1) = u := rfl
    rw [hu_eq, TauCeti.taylorSeries_const, taylorSeries_mgf_sub_one_zero hY] at hmul
    exact hmul
  change TauCeti.taylorSeries (Real.exp ∘ u) 0 = _
  rw [taylorSeries_comp_zero' analyticAt_rexp hu hu0, taylorSeries_real_exp_zero, hts_u]
  ext n
  rw [PowerSeries.coeff_mk, probBellPoly_def, ← mul_assoc,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)), one_mul]

/-- Convergent neighborhood expansion
$\sum_{n=0}^{\infty} \phi_n^Y(x) \frac{t^n}{n!} = \exp\bigl(x (M_Y(t) - 1)\bigr)$ near $t = 0$. -/
theorem eventually_hasSum_probBellPoly [IsProbabilityMeasure μ]
    (hY : 0 ∈ interior (integrableExpSet Y μ)) (x : ℝ) :
    ∀ᶠ t : ℝ in 𝓝 0,
      HasSum (fun n : ℕ ↦ probBellPoly Y μ x n * (t ^ n / (n.factorial : ℝ)))
        (Real.exp (x * (mgf Y μ t - 1))) :=
  eventually_hasSum_of_analyticAt_zero
    ((analyticAt_const.mul ((analyticAt_mgf hY).sub analyticAt_const)).rexp)
    (taylorSeries_exp_mgf_sub_one_zero hY x)

/-- Taylor series at $0$ of $t \mapsto \frac{1}{k!} (E[e_\lambda^Y(t)] - 1)^k$ equals
$\sum_{n=0}^{\infty} {n \brace k}_{Y, \lambda} \frac{X^n}{n!}$. -/
theorem taylorSeries_degExpMoment_sub_one_pow_zero
    (hY : 0 ∈ interior (integrableExpSet Y μ)) (lam : ℝ) (k : ℕ) :
    TauCeti.taylorSeries (fun t ↦ (k.factorial : ℝ)⁻¹ * (degExpMoment Y μ lam t - 1) ^ k) 0 =
      PowerSeries.mk fun n ↦ (n.factorial : ℝ)⁻¹ * probDegStirlingSecond Y μ lam n k := by
  have han : AnalyticAt ℝ (fun t ↦ degExpMoment Y μ lam t - 1) 0 :=
    (analyticAt_degExpMoment_zero hY lam).sub analyticAt_const
  change TauCeti.taylorSeries ((fun _ : ℝ ↦ (k.factorial : ℝ)⁻¹) *
      (fun t ↦ degExpMoment Y μ lam t - 1) ^ k) 0 = _
  rw [TauCeti.taylorSeries_mul analyticAt_const (han.pow k), TauCeti.taylorSeries_const,
    TauCeti.taylorSeries_pow han k, taylorSeries_degExpMoment_sub_one_zero hY lam,
    ← PowerSeries.smul_eq_C_mul, inv_factorial_smul_degExpMomentSeries_sub_one_pow]

/-- Convergent neighborhood expansion
$\sum_{n=0}^{\infty} {n \brace k}_{Y, \lambda} \frac{t^n}{n!} =
\frac{1}{k!} (E[e_\lambda^Y(t)] - 1)^k$ near $t = 0$. -/
theorem eventually_hasSum_probDegStirlingSecond
    (hY : 0 ∈ interior (integrableExpSet Y μ)) (lam : ℝ) (k : ℕ) :
    ∀ᶠ t : ℝ in 𝓝 0,
      HasSum (fun n : ℕ ↦ probDegStirlingSecond Y μ lam n k * (t ^ n / (n.factorial : ℝ)))
        ((k.factorial : ℝ)⁻¹ * (degExpMoment Y μ lam t - 1) ^ k) :=
  eventually_hasSum_of_analyticAt_zero
    (analyticAt_const.mul (((analyticAt_degExpMoment_zero hY lam).sub analyticAt_const).pow k))
    (taylorSeries_degExpMoment_sub_one_pow_zero hY lam k)

/-- Taylor series at $0$ of $t \mapsto \exp\bigl(x (E[e_\lambda^Y(t)] - 1)\bigr)$ equals
$\sum_{n=0}^{\infty} \phi_{n, \lambda}^Y(x) \frac{X^n}{n!}$. -/
theorem taylorSeries_exp_degExpMoment_sub_one_zero [IsProbabilityMeasure μ]
    (hY : 0 ∈ interior (integrableExpSet Y μ)) (lam x : ℝ) :
    TauCeti.taylorSeries (fun t ↦ Real.exp (x * (degExpMoment Y μ lam t - 1))) 0 =
      PowerSeries.mk fun n ↦ (n.factorial : ℝ)⁻¹ * probDegBellPoly Y μ lam x n := by
  let u : ℝ → ℝ := fun t ↦ x * (degExpMoment Y μ lam t - 1)
  have hsub_an : AnalyticAt ℝ (fun t ↦ degExpMoment Y μ lam t - 1) 0 :=
    (analyticAt_degExpMoment_zero hY lam).sub analyticAt_const
  have hu : AnalyticAt ℝ u 0 := analyticAt_const.mul hsub_an
  have hu0 : u 0 = 0 := by simp [u]
  have hts_u : TauCeti.taylorSeries u 0 =
      PowerSeries.C x * (degExpMomentSeries Y μ lam - 1) := by
    have hmul := TauCeti.taylorSeries_mul
      (analyticAt_const (𝕜 := ℝ) (v := x) (x := (0 : ℝ))) hsub_an
    have hu_eq : (fun _ : ℝ ↦ x) * (fun t ↦ degExpMoment Y μ lam t - 1) = u := rfl
    rw [hu_eq, TauCeti.taylorSeries_const, taylorSeries_degExpMoment_sub_one_zero hY lam] at hmul
    exact hmul
  change TauCeti.taylorSeries (Real.exp ∘ u) 0 = _
  rw [taylorSeries_comp_zero' analyticAt_rexp hu hu0, taylorSeries_real_exp_zero, hts_u,
    subst_exp_degExpMomentSeries_sub_one]

/-- Convergent neighborhood expansion
$\sum_{n=0}^{\infty} \phi_{n, \lambda}^Y(x) \frac{t^n}{n!} =
\exp\bigl(x (E[e_\lambda^Y(t)] - 1)\bigr)$ near $t = 0$. -/
theorem eventually_hasSum_probDegBellPoly [IsProbabilityMeasure μ]
    (hY : 0 ∈ interior (integrableExpSet Y μ)) (lam x : ℝ) :
    ∀ᶠ t : ℝ in 𝓝 0,
      HasSum (fun n : ℕ ↦ probDegBellPoly Y μ lam x n * (t ^ n / (n.factorial : ℝ)))
        (Real.exp (x * (degExpMoment Y μ lam t - 1))) :=
  eventually_hasSum_of_analyticAt_zero
    ((analyticAt_const.mul ((analyticAt_degExpMoment_zero hY lam).sub analyticAt_const)).rexp)
    (taylorSeries_exp_degExpMoment_sub_one_zero hY lam x)

/-- Convergent neighborhood expansion
$\sum_{n=1}^{\infty} \mathrm{Bel}_{n, \lambda}^{(k, Y)}(x) \frac{t^n}{n!} =
\mathrm{Ei}_{k, \lambda}\bigl(x (E[e_\lambda^Y(t)] - 1)\bigr)$ near $t = 0$. -/
theorem eventually_hasSum_probDegPolyBellPoly [IsProbabilityMeasure μ]
    (hY : 0 ∈ interior (integrableExpSet Y μ)) (k : ℤ) (lam x : ℝ) :
    ∀ᶠ t : ℝ in 𝓝 0,
      HasSum (fun n : ℕ ↦ if n = 0 then 0 else probDegPolyBellPoly k Y μ lam x n *
          (t ^ n / (n.factorial : ℝ)))
        (degPolyExp k lam (x * (degExpMoment Y μ lam t - 1))) := by
  have hts : TauCeti.taylorSeries
      (fun t ↦ degPolyExp k lam (x * (degExpMoment Y μ lam t - 1))) 0 =
      PowerSeries.mk fun n ↦ (n.factorial : ℝ)⁻¹ *
        (if n = 0 then 0 else probDegPolyBellPoly k Y μ lam x n) := by
    rw [taylorSeries_degPolyExp_degExpMoment_zero hY k lam x]
    ext n
    cases n <;> simp
  have hev := eventually_hasSum_of_analyticAt_zero
    (analyticAt_degPolyExp_degExpMoment_zero hY k lam x) hts
  refine hev.mono fun t ht ↦ ht.congr_fun fun n ↦ ?_
  cases n <;> simp

end AnalyticGeneratingSeries

/-! ### Distribution transfer and Gamma identities -/

section LawTransfer

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {Y : Ω → ℝ} {μ : Measure Ω} {ν : Measure ℝ}

/-- Transfer of `integrableExpSet` under `HasLaw Y ν μ`. -/
theorem integrableExpSet_eq_of_hasLaw (hY : HasLaw Y ν μ) :
    integrableExpSet Y μ = integrableExpSet id ν := by
  ext t
  simp only [integrableExpSet, Set.mem_ofPred_eq, id_eq]
  have hf : AEStronglyMeasurable (fun x : ℝ ↦ Real.exp (t * x)) (μ.map Y) :=
    (measurable_const_mul t).exp.aestronglyMeasurable
  rw [← hY.map_eq]
  exact (integrable_map_measure hf hY.aemeasurable).symm

/-- Transfer of `mgf` under `HasLaw Y ν μ`. -/
theorem mgf_eq_of_hasLaw (hY : HasLaw Y ν μ) : mgf Y μ = mgf id ν := by
  rw [← mgf_id_map hY.aemeasurable, hY.map_eq]

/-- Transfer of `moment` under `HasLaw Y ν μ`. -/
theorem moment_eq_of_hasLaw (hY : HasLaw Y ν μ) (n : ℕ) : moment Y n μ = moment id n ν := by
  rw [moment_def, moment_def]
  exact hY.integral_comp (f := fun y : ℝ ↦ y ^ n) (by fun_prop)

/-- Transfer of `degExpMoment` under `HasLaw Y ν μ`. -/
theorem degExpMoment_eq_of_hasLaw (hY : HasLaw Y ν μ) (lam t : ℝ) :
    degExpMoment Y μ lam t = degExpMoment id ν lam t := by
  rw [degExpMoment_eq_map hY.aemeasurable, hY.map_eq, degExpMoment_def]
  rfl

/-- Transfer of `degExpMomentSeries` under `HasLaw Y ν μ`. -/
theorem degExpMomentSeries_eq_of_hasLaw (hY : HasLaw Y ν μ) (lam : ℝ) :
    degExpMomentSeries Y μ lam = degExpMomentSeries id ν lam := by
  ext n
  rw [coeff_degExpMomentSeries, coeff_degExpMomentSeries]
  congr 1
  have hm : Measurable fun y : ℝ ↦ degenerateDescFactorial lam y n := by
    simp_rw [degenerateDescFactorial_def]
    exact Finset.measurable_prod _ fun _ _ ↦ measurable_id'.sub measurable_const
  exact hY.integral_comp hm.aestronglyMeasurable

end LawTransfer

section GammaRemark24

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {Y : Ω → ℝ} {μ : Measure Ω} {alpha beta : ℝ}

/-- Exponential integrability domain of a Gamma($\alpha, \beta$) random variable is
$(-\infty, \beta)$. -/
theorem integrableExpSet_gammaMeasure (halpha : 0 < alpha) (hbeta : 0 < beta)
    (hY : HasLaw Y (gammaMeasure alpha beta) μ) :
    integrableExpSet Y μ = Set.Iio beta := by
  rw [integrableExpSet_eq_of_hasLaw hY,
    TauCeti.Probability.integrableExpSet_id_gammaMeasure halpha hbeta]

/-- Moment-generating function of a Gamma($\alpha, \beta$) random variable:
$E[e^{Yt}] = \left(\frac{\beta}{\beta - t}\right)^\alpha$ for $t < \beta$. -/
theorem mgf_gammaMeasure (halpha : 0 < alpha) (hbeta : 0 < beta)
    (hY : HasLaw Y (gammaMeasure alpha beta) μ) {t : ℝ} (ht : t < beta) :
    mgf Y μ t = (beta / (beta - t)) ^ alpha := by
  rw [mgf_eq_of_hasLaw hY, TauCeti.Probability.mgf_id_gammaMeasure halpha hbeta ht]
  have hbt : 0 < beta - t := sub_pos.mpr ht
  have h1 : 1 - t / beta = (beta / (beta - t))⁻¹ := by
    field_simp [hbeta.ne', hbt.ne']
  rw [h1, Real.inv_rpow (by positivity), Real.rpow_neg (by positivity), inv_inv]

/-- $n$-th raw moment of a Gamma($\alpha, \beta$) random variable:
$E[Y^n] = \frac{(\alpha + n - 1)_n}{\beta^n}$. -/
theorem moment_gammaMeasure (halpha : 0 < alpha) (hbeta : 0 < beta)
    (hY : HasLaw Y (gammaMeasure alpha beta) μ) (n : ℕ) :
    moment Y n μ = (descPochhammer ℝ n).eval (alpha + n - 1) / beta ^ n := by
  rw [moment_eq_of_hasLaw hY, moment_def]
  change ∫ y, y ^ n ∂gammaMeasure alpha beta = _
  rw [TauCeti.Probability.integral_pow_gammaMeasure halpha hbeta n]
  have hgamma : Real.Gamma (alpha + n) =
      (descPochhammer ℝ n).eval (alpha + n - 1) * Real.Gamma alpha := by
    induction n with
    | zero => simp
    | succ n ih =>
      have han : alpha + (n : ℝ) ≠ 0 := by positivity
      have h1 : alpha + (n : ℝ) + 1 - 1 = alpha + (n : ℝ) := by ring
      rw [Nat.cast_succ, ← add_assoc, Real.Gamma_add_one han, ih, descPochhammer_succ_left,
        Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_comp, Polynomial.eval_sub,
        Polynomial.eval_X, Polynomial.eval_one, h1]
      ring
  rw [hgamma, mul_comm (Real.Gamma alpha) (beta ^ n),
    mul_div_mul_right _ _ (Real.Gamma_pos_of_pos halpha).ne']

/-- Moment-generating function of the partial sum $S_m = \sum_{i=0}^{m-1} Y_i$ of independent
Gamma($\alpha, \beta$) random variables:
$E[e^{S_m t}] = \left(\frac{\beta}{\beta - t}\right)^{\alpha m}$ for $t < \beta$. -/
theorem mgf_sum_gammaMeasure (halpha : 0 < alpha) (hbeta : 0 < beta)
    (hY : HasLaw Y (gammaMeasure alpha beta) μ)
    {ι : Type*} {Z : ι → Ω → ℝ} (hIndep : iIndepFun Z μ)
    (hIdent : ∀ j, IdentDistrib (Z j) Y μ μ) (idx : ℕ → ι) (hInj : Function.Injective idx)
    (m : ℕ) {t : ℝ} (ht : t < beta) :
    mgf (fun ω ↦ ∑ i ∈ Finset.range m, Z (idx i) ω) μ t =
      (beta / (beta - t)) ^ (alpha * m) := by
  have : IsProbabilityMeasure (gammaMeasure alpha beta) :=
    ProbabilityTheory.isProbabilityMeasure_gammaMeasure halpha hbeta
  have : IsProbabilityMeasure μ := hY.isProbabilityMeasure
  cases m with
  | zero => simp
  | succ m =>
    have hlaw_z : ∀ i ∈ Finset.range (m + 1),
        HasLaw ((fun j ↦ Z (idx j)) i) (gammaMeasure alpha beta) μ := fun i _ ↦
      ⟨(hIdent (idx i)).aemeasurable_fst, by rw [(hIdent (idx i)).map_eq, hY.map_eq]⟩
    have hsum_law := ProbabilityTheory.iIndepFun.hasLaw_sum_gammaMeasure (hIndep.precomp hInj) hbeta
      (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero m)) (fun _ _ ↦ halpha) hlaw_z
    have hlaw : HasLaw (fun ω ↦ ∑ i ∈ Finset.range (m + 1), Z (idx i) ω)
        (gammaMeasure (alpha * ((m + 1 : ℕ) : ℝ)) beta) μ := by
      simpa [nsmul_eq_mul, mul_comm] using hsum_law
    exact mgf_gammaMeasure (mul_pos halpha (by positivity)) hbeta hlaw ht

/-- $n$-th raw moment of the partial sum $S_m$ of independent Gamma($\alpha, \beta$) copies:
$E[S_m^n] = \frac{(\alpha m + n - 1)_n}{\beta^n}$. -/
theorem moment_sum_gammaMeasure (halpha : 0 < alpha) (hbeta : 0 < beta)
    (hY : HasLaw Y (gammaMeasure alpha beta) μ)
    {ι : Type*} {Z : ι → Ω → ℝ} (hIndep : iIndepFun Z μ)
    (hIdent : ∀ j, IdentDistrib (Z j) Y μ μ) (idx : ℕ → ι) (hInj : Function.Injective idx)
    (m n : ℕ) :
    moment (fun ω ↦ ∑ i ∈ Finset.range m, Z (idx i) ω) n μ =
      (descPochhammer ℝ n).eval (alpha * m + n - 1) / beta ^ n := by
  have : IsProbabilityMeasure (gammaMeasure alpha beta) :=
    ProbabilityTheory.isProbabilityMeasure_gammaMeasure halpha hbeta
  have : IsProbabilityMeasure μ := hY.isProbabilityMeasure
  cases m with
  | zero =>
    cases n with
    | zero => simp [moment_def]
    | succ n =>
      have hroot : (descPochhammer ℝ (n + 1)).eval ((n : ℝ)) = 0 := by
        rw [descPochhammer_succ_right, Polynomial.eval_mul, Polynomial.eval_sub,
          Polynomial.eval_X, Polynomial.eval_natCast, sub_self, mul_zero]
      simp only [Finset.range_zero, Finset.sum_empty, Nat.cast_zero, mul_zero, zero_add,
        Nat.cast_succ, add_sub_cancel_right]
      rw [hroot, zero_div]
      simp [moment_def]
  | succ m =>
    have hlaw_z : ∀ i ∈ Finset.range (m + 1),
        HasLaw ((fun j ↦ Z (idx j)) i) (gammaMeasure alpha beta) μ := fun i _ ↦
      ⟨(hIdent (idx i)).aemeasurable_fst, by rw [(hIdent (idx i)).map_eq, hY.map_eq]⟩
    have hsum_law := ProbabilityTheory.iIndepFun.hasLaw_sum_gammaMeasure (hIndep.precomp hInj) hbeta
      (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero m)) (fun _ _ ↦ halpha) hlaw_z
    have hlaw : HasLaw (fun ω ↦ ∑ i ∈ Finset.range (m + 1), Z (idx i) ω)
        (gammaMeasure (alpha * ((m + 1 : ℕ) : ℝ)) beta) μ := by
      simpa [nsmul_eq_mul, mul_comm] using hsum_law
    exact moment_gammaMeasure (mul_pos halpha (by positivity)) hbeta hlaw n

private lemma descPochhammer_eval_neg (c : ℝ) (n : ℕ) :
    (descPochhammer ℝ n).eval (-c) = (-1 : ℝ) ^ n * (descPochhammer ℝ n).eval (c + n - 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hlhs : (descPochhammer ℝ (n + 1)).eval (-c) =
        (-c - (n : ℝ)) * (descPochhammer ℝ n).eval (-c) := by
      rw [descPochhammer_succ_right, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
        Polynomial.eval_natCast]
      ring
    have hrhs : (descPochhammer ℝ (n + 1)).eval (c + ((n + 1 : ℕ) : ℝ) - 1) =
        (c + (n : ℝ)) * (descPochhammer ℝ n).eval (c + (n : ℝ) - 1) := by
      rw [descPochhammer_succ_left, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_comp,
        Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_one]
      push_cast
      have h1 : c + ((n : ℝ) + 1) - 1 = c + (n : ℝ) := by ring
      rw [h1]
    rw [hlhs, ih, hrhs, pow_succ']
    ring

/-- Convergent generating series identity for independent Gamma partial sums:
$\sum_{n=0}^{\infty} \frac{(\alpha m + n - 1)_n}{\beta^n} \frac{t^n}{n!} =
\left(\frac{\beta}{\beta - t}\right)^{\alpha m}$ for $|t| < \beta$. -/
theorem hasSum_moment_sum_gammaMeasure (alpha : ℝ) {beta : ℝ} (hbeta : 0 < beta) (m : ℕ)
    {t : ℝ} (ht : |t| < beta) :
    HasSum (fun n : ℕ ↦ (descPochhammer ℝ n).eval (alpha * m + n - 1) / beta ^ n *
        (t ^ n / (n.factorial : ℝ)))
      ((beta / (beta - t)) ^ (alpha * m)) := by
  have harg : |-(t / beta)| < 1 := by
    rw [abs_neg, abs_div, abs_of_pos hbeta]
    exact (div_lt_one hbeta).mpr ht
  have hbin := Real.hasSum_choose_mul_pow (-(alpha * m)) harg
  have hbt : 0 < beta - t := by linarith [(abs_lt.mp ht).2]
  have hlim : (1 + -(t / beta)) ^ (-(alpha * m)) = (beta / (beta - t)) ^ (alpha * m) := by
    have h1 : 1 + -(t / beta) = (beta / (beta - t))⁻¹ := by
      field_simp [hbeta.ne', hbt.ne']; ring
    rw [h1, Real.inv_rpow (by positivity), Real.rpow_neg (by positivity), inv_inv]
  rw [hlim] at hbin
  refine hbin.congr_fun fun n ↦ ?_
  have hch : (n.factorial : ℝ) * Ring.choose (-(alpha * m)) n =
      (descPochhammer ℝ n).eval (-(alpha * m)) := by
    rw [← nsmul_eq_mul, ← Ring.descPochhammer_eq_factorial_smul_choose]
    induction n with
    | zero => simp
    | succ k ih =>
      rw [descPochhammer_succ_right, descPochhammer_succ_right, Polynomial.smeval_mul,
        Polynomial.eval_mul, ih, Polynomial.smeval_sub, Polynomial.smeval_X,
        Polynomial.smeval_natCast]; simp
  rw [descPochhammer_eval_neg] at hch
  have hn0 : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hneg : Ring.choose (-(alpha * m)) n =
      (-1 : ℝ) ^ n * (descPochhammer ℝ n).eval (alpha * m + n - 1) / (n.factorial : ℝ) := by
    rw [← hch]; field_simp [hn0]
  rw [hneg, neg_eq_neg_one_mul (t / beta), mul_pow, div_pow]
  have hsq : (-1 : ℝ) ^ n * (-1 : ℝ) ^ n = 1 := by rw [← mul_pow]; simp
  calc (descPochhammer ℝ n).eval (alpha * m + n - 1) / beta ^ n * (t ^ n / (n.factorial : ℝ))
      = ((-1 : ℝ) ^ n * (-1 : ℝ) ^ n) *
          ((descPochhammer ℝ n).eval (alpha * m + n - 1) / (n.factorial : ℝ) *
            (t ^ n / beta ^ n)) := by rw [hsq]; ring
    _ = (-1 : ℝ) ^ n * (descPochhammer ℝ n).eval (alpha * m + n - 1) / (n.factorial : ℝ) *
          ((-1 : ℝ) ^ n * (t ^ n / beta ^ n)) := by ring

/-- Probabilistic derivation of the alternating shifted-falling-factorial identity from
Gamma($\alpha, \beta$) partial sums for $\alpha > 0$ and $l \ge n + 1$. -/
theorem sum_choose_rising_factorial_eq_zero_of_gamma {alpha beta : ℝ} (halpha : 0 < alpha)
    (hbeta : 0 < beta) (hY : HasLaw Y (gammaMeasure alpha beta) μ)
    {ι : Type*} {Z : ι → Ω → ℝ} (hIndep : iIndepFun Z μ)
    (hIdent : ∀ j, IdentDistrib (Z j) Y μ μ) (idx : ℕ → ι) (hInj : Function.Injective idx)
    {n l : ℕ} (hl : n + 1 ≤ l) :
    ∑ m ∈ Finset.range (l + 1),
        (l.choose m : ℝ) * (-1 : ℝ) ^ (l - m) *
          (descPochhammer ℝ n).eval (alpha * m + n - 1) = 0 := by
  have : IsProbabilityMeasure (gammaMeasure alpha beta) :=
    ProbabilityTheory.isProbabilityMeasure_gammaMeasure halpha hbeta
  have : IsProbabilityMeasure μ := hY.isProbabilityMeasure
  have hY0 : 0 ∈ interior (integrableExpSet Y μ) := by
    rw [integrableExpSet_gammaMeasure halpha hbeta hY, interior_Iio]
    exact hbeta
  have hmom := sum_choose_moment_indep_eq_zero hIndep hIdent hY0 idx hInj hl
  simp_rw [moment_sum_gammaMeasure halpha hbeta hY hIndep hIdent idx hInj] at hmom
  have hfac : ∑ m ∈ Finset.range (l + 1),
      (l.choose m : ℝ) * (-1 : ℝ) ^ (l - m) *
        ((descPochhammer ℝ n).eval (alpha * m + n - 1) / beta ^ n) =
      (beta ^ n)⁻¹ * ∑ m ∈ Finset.range (l + 1),
        (l.choose m : ℝ) * (-1 : ℝ) ^ (l - m) *
          (descPochhammer ℝ n).eval (alpha * m + n - 1) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    ring
  rw [hfac] at hmom
  exact (mul_eq_zero.mp hmom).resolve_left (inv_ne_zero (pow_ne_zero n hbeta.ne'))

end GammaRemark24

end Papers.arxiv_2503_06616
