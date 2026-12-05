module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Funani Sinethemba, Ndiweni Odilo, Nkonkobe
   Sithembele, "Higher Order r-Dowling polynomials", arXiv:2510.20684,
   https://arxiv.org/abs/2510.20684. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_20684.GeneratingFunctions

import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Generalized Bell Polynomials: Non-Degenerate and Degenerate Recurrences and Integral Formula

Recurrences, binomial expansion identities, and Cesàro-type integral representations for the
non-degenerate generalized Bell polynomials $B_n(x, 0, m, r)$ and the degenerate generalized Bell
polynomials $B_n(x, \alpha, m, r)$ in *Higher Order $r$-Dowling polynomials* (`arXiv:2510.20684`),
proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2510_20684.genBell_nondeg_succ_shift`,
  `Papers.arxiv_2510_20684.genBell_nondeg_succ_shift_int`,
  `Papers.arxiv_2510_20684.genBell_nondeg_succ_shift_nat`: non-degenerate shift recurrence
  $B_{n+1}(x, 0, m, r) = r B_n(x, 0, m, r) + x B_n(x, 0, m, m + r)$.
- `Papers.arxiv_2510_20684.genBell_nondeg_eq_sum_zero`: binomial expansion
  $B_n(x, 0, m, r) = \sum_{k=0}^n \binom{n}{k} B_k(x, 0, m, 0) r^{n - k}$.
- `Papers.arxiv_2510_20684.genBell_nondeg_succ_rec`: non-degenerate Corcino recurrence
  $B_{n+1}(x, 0, m, r) = r B_n(x, 0, m, r) + x \sum_{k=0}^n \binom{n}{k} m^k B_{n-k}(x, 0, m, r)$.
- `Papers.arxiv_2510_20684.genBell_nondeg_integral_eq`,
  `Papers.arxiv_2510_20684.genBell_nondeg_integral_eq_nat`: repaired integral representation
  of $B_n(x, 0, m, r)$ via Cesàro's integral and divided differences.
- `Papers.arxiv_2510_20684.genBell_nondeg_integral_erratum_counterexample`: explicit
  counterexample at $(n, m, x, r) = (1, 1, 1, 1)$ to the misprinted integral integrand.
- `Papers.arxiv_2510_20684.genBell_deg_succ_rec`,
  `Papers.arxiv_2510_20684.genBell_deg_succ_shift`,
  `Papers.arxiv_2510_20684.genBell_deg_succ_split`,
  `Papers.arxiv_2510_20684.genBell_deg_eq_sum_zero`: degenerate recurrences and binomial
  shift identities for $B_n(x, \alpha, m, r)$.
- `Papers.arxiv_2510_20684.genBell_deg_succ_split_erratum_counterexample`: explicit
  counterexample at $(n, x, \alpha, m, r) = (1, 1, 1, 1, 1)$ to the misprinted degenerate split
  identity.

## Source correspondence

Source file: `Dowling.tex` (`arXiv:2510.20684`):
- Section 2.1 (`Dowling.tex:245-292`): `genBell_nondeg_succ_shift`, `genBell_nondeg_eq_sum_zero`,
  `genBell_nondeg_succ_rec`, `genBell_nondeg_integral_eq`,
  `genBell_nondeg_integral_erratum_counterexample`.
- Section 2.2 (`Dowling.tex:327-370`, noting $S_n(x, \alpha, m, r) = B_n(x, \alpha, m, r)$ and
  $B_{n-j}(x, \alpha, m) = B_{n-j}(x, \alpha, m, 0)$): `genBell_deg_succ_rec`,
  `genBell_deg_succ_shift`, `genBell_deg_succ_split`,
  `genBell_deg_succ_split_erratum_counterexample`, `genBell_deg_eq_sum_zero`.

## Formalization Notes

- `Dowling.tex:282, 291` prints $\exp(\exp(xmi\theta / m))$ instead of
  $\exp((x / m)\exp(m e^{i\theta}))$ inside the integral representation of $B_n(x, 0, m, r)$.
  At $(n, m, x, r) = (1, 1, 1, 1)$ the printed formula evaluates to $2 / e \ne 2 = B_1(1, 0, 1, 1)$.
- `Dowling.tex:353, 361` prints $(m + r \mid \alpha)_j B_{n-j}(x, m, \alpha)$ in place of
  $(m + r - \alpha)_{j, \alpha} B_{n-j}(x, \alpha, m, 0)$. At $(n, x, \alpha, m, r) =
  (1, 1, 1, 1, 1)$ the first substitution yields $4 \ne 3$ and both together yield $5 \ne 3$.
-/

public section

namespace Papers.arxiv_2510_20684

open Finset

/-! ### Non-degenerate generalized Bell polynomials -/

section NonDegenerate

/-- Non-degenerate shift recurrence for generalized Bell polynomials over any commutative ring:
$B_{n+1}(x, 0, m, r) = r B_n(x, 0, m, r) + x B_n(x, 0, m, m + r)$. -/
theorem genBell_nondeg_succ_shift {A : Type*} [CommRing A] (x m r : A) (n : ℕ) :
    genBell x 0 m r (n + 1) =
      r * genBell x 0 m r n + x * genBell x 0 m (m + r) n := by
  simpa only [sub_zero] using genBell_succ_shift x (0 : A) m r n

/-- Integer specialization of the non-degenerate shift recurrence for generalized Bell
polynomials. -/
theorem genBell_nondeg_succ_shift_int (x m r : ℤ) (n : ℕ) :
    genBell x 0 m r (n + 1) =
      r * genBell x 0 m r n + x * genBell x 0 m (m + r) n :=
  genBell_nondeg_succ_shift x m r n

/-- Natural-number specialization (embedded in $\mathbb{Z}$) of the non-degenerate shift
recurrence for generalized Bell polynomials. -/
theorem genBell_nondeg_succ_shift_nat (x m r n : ℕ) :
    genBell (x : ℤ) 0 (m : ℤ) (r : ℤ) (n + 1) =
      (r : ℤ) * genBell (x : ℤ) 0 (m : ℤ) (r : ℤ) n +
        (x : ℤ) * genBell (x : ℤ) 0 (m : ℤ) ((m + r : ℕ) : ℤ) n := by
  simpa only [Nat.cast_add] using genBell_nondeg_succ_shift (x : ℤ) (m : ℤ) (r : ℤ) n

/-- Binomial expansion of non-degenerate generalized Bell polynomials in powers of $r$:
$B_n(x, 0, m, r) = \sum_{k=0}^n \binom{n}{k} B_k(x, 0, m, 0) r^{n - k}$. -/
theorem genBell_nondeg_eq_sum_zero {A : Type*} [CommRing A] (x m r : A) (n : ℕ) :
    genBell x 0 m r n =
      ∑ k ∈ Finset.range (n + 1),
        (n.choose k : A) * genBell x 0 m 0 k * r ^ (n - k) := by
  have h := genBell_add_r x (0 : A) m r (0 : A) n
  simp only [add_zero, degenerateDescFactorial_zero_left] at h
  rw [h, ← Finset.sum_range_reflect (fun k ↦ (n.choose k : A) * r ^ k * genBell x 0 m 0 (n - k))
    (n + 1)]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have href : n + 1 - 1 - k = n - k := by omega
  rw [href, Nat.choose_symm hkn, Nat.sub_sub_self hkn]
  ring

/-- Non-degenerate binomial recurrence for generalized Bell polynomials:
$B_{n+1}(x, 0, m, r) = r B_n(x, 0, m, r) + x \sum_{k=0}^n \binom{n}{k} m^k B_{n-k}(x, 0, m, r)$. -/
theorem genBell_nondeg_succ_rec {A : Type*} [CommRing A] (x m r : A) (n : ℕ) :
    genBell x 0 m r (n + 1) =
      r * genBell x 0 m r n +
        x * ∑ k ∈ Finset.range (n + 1),
          (n.choose k : A) * m ^ k * genBell x 0 m r (n - k) := by
  simpa only [mul_zero, sub_zero, degenerateDescFactorial_zero_left] using
    genBell_succ_rec x (0 : A) m r n

private lemma intervalIntegral_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ) (a b : ℝ)
    (hf : ∀ i ∈ s, Continuous (f i)) :
    (∫ θ in a..b, ∑ i ∈ s, f i θ) = ∑ i ∈ s, ∫ θ in a..b, f i θ := by
  classical
  have hcont : ∀ t : Finset ι, (∀ i ∈ t, Continuous (f i)) → Continuous fun θ ↦ ∑ i ∈ t, f i θ :=
    fun t ht ↦ by
      induction t using Finset.induction_on with
      | empty => simpa using continuous_const
      | insert i t hi iht =>
        simp_rw [Finset.sum_insert hi]
        exact (ht i (Finset.mem_insert_self i t)).add
          (iht fun j hj ↦ ht j (Finset.mem_insert_of_mem hj))
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have hfi : IntervalIntegrable (f i) MeasureTheory.volume a b :=
      (hf i (Finset.mem_insert_self i s)).intervalIntegrable a b
    have hfs : IntervalIntegrable (fun θ ↦ ∑ j ∈ s, f j θ) MeasureTheory.volume a b :=
      (hcont s fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)).intervalIntegrable a b
    simp_rw [Finset.sum_insert hi]
    rw [intervalIntegral.integral_add hfi hfs, ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)]

private lemma norm_exp_real_mul_exp_I_le (c θ : ℝ) :
    ‖Complex.exp ((c : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ≤ Real.exp |c| := by
  rw [Complex.norm_exp]
  refine Real.exp_le_exp.mpr ?_
  calc ((c : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)).re
      ≤ ‖(c : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖ := Complex.re_le_norm _
    _ = |c| := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp_ofReal_mul_I,
          mul_one]

/-- Repaired integral representation for non-degenerate generalized Bell polynomials:
for $n \ge 1$ and real $m \ne 0, x, r$,
$B_n(x, 0, m, r) = \frac{2 n!}{\pi e^{x/m}} \mathrm{Im} \int_0^\pi
\exp\bigl(\frac{x}{m} e^{m e^{i\theta}} + r e^{i\theta}\bigr) \sin(n\theta)\,d\theta$. -/
theorem genBell_nondeg_integral_eq (x m r : ℝ) {n : ℕ} (hn : 1 ≤ n) (hm : m ≠ 0) :
    genBell x 0 m r n =
      (2 * (n.factorial : ℝ) / (Real.pi * Real.exp (x / m))) *
        (∫ θ in (0 : ℝ)..Real.pi,
          Complex.exp (((x / m : ℝ) : ℂ) *
              Complex.exp ((m : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) +
            (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
            (Real.sin ((n : ℝ) * θ) : ℂ)).im := by
  let w : ℝ → ℂ := fun θ ↦
    ((x / m : ℝ) : ℂ) * (Complex.exp ((m : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) - 1)
  let tail : ℝ → ℂ := fun θ ↦
    Complex.exp ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) * (Real.sin ((n : ℝ) * θ) : ℂ)
  let h : ℝ → ℂ := fun θ ↦ Complex.exp (w θ) * tail θ
  let f : ℝ → ℂ := fun θ ↦
    Complex.exp (((x / m : ℝ) : ℂ) *
        Complex.exp ((m : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) +
      (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) * (Real.sin ((n : ℝ) * θ) : ℂ)
  have hf_eq : ∀ θ : ℝ, f θ = (Real.exp (x / m) : ℂ) * h θ := fun θ ↦ by
    have hexp_split :
        ((x / m : ℝ) : ℂ) * Complex.exp ((m : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) +
            (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) =
          ((x / m : ℝ) : ℂ) + (w θ + (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) := by
      dsimp only [w]
      ring
    dsimp only [f, h, tail]
    rw [hexp_split, Complex.exp_add, Complex.exp_add, Complex.ofReal_exp]
    ring
  have hh_cont : Continuous h := by fun_prop
  have hh_int : IntervalIntegrable h MeasureTheory.volume 0 Real.pi :=
    hh_cont.intervalIntegrable 0 Real.pi
  have hf_int_eq : (∫ θ in (0 : ℝ)..Real.pi, f θ).im =
      Real.exp (x / m) * (∫ θ in (0 : ℝ)..Real.pi, h θ).im := by
    have hint_eq : (∫ θ in (0 : ℝ)..Real.pi, f θ) =
        (Real.exp (x / m) : ℂ) * ∫ θ in (0 : ℝ)..Real.pi, h θ := by
      rw [intervalIntegral.integral_congr fun θ _ ↦ hf_eq θ,
        intervalIntegral.integral_const_mul]
    rw [hint_eq, Complex.im_ofReal_mul]
  have him_comm : (∫ θ in (0 : ℝ)..Real.pi, h θ).im =
      ∫ θ in (0 : ℝ)..Real.pi, (h θ).im := by
    simpa [Complex.imCLM_apply] using (Complex.imCLM.intervalIntegral_comp_comm hh_int).symm
  let g : ℕ → ℝ → ℝ := fun k θ ↦ (w θ ^ k / (k.factorial : ℂ) * tail θ).im
  have hsum_pt : ∀ θ : ℝ, ∑' k : ℕ, g k θ = (h θ).im := fun θ ↦ by
    have hexp_sum := (NormedSpace.expSeries_div_hasSum_exp (w θ)).mul_right (tail θ)
    rw [← Complex.exp_eq_exp_ℂ] at hexp_sum
    have him_sum := Complex.imCLM.hasSum hexp_sum
    simp only [Complex.imCLM_apply] at him_sum
    exact him_sum.tsum_eq
  let μ : MeasureTheory.Measure ℝ := MeasureTheory.volume.restrict (Set.Ioc 0 Real.pi)
  have hg_int : ∀ k : ℕ, MeasureTheory.Integrable (g k) μ := fun k ↦ by
    have hc : Continuous (g k) := by fun_prop
    exact (hc.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
  let M : ℝ := |x / m| * (Real.exp |m| + 1)
  have hg_bound : ∀ k : ℕ,
      ∫ θ, ‖g k θ‖ ∂μ ≤ Real.pi * ((M ^ k / (k.factorial : ℝ)) * Real.exp |r|) := fun k ↦ by
    let B : ℝ := (M ^ k / (k.factorial : ℝ)) * Real.exp |r|
    have hconst : MeasureTheory.Integrable (fun _ : ℝ ↦ B) μ :=
      ((continuous_const : Continuous (fun _ : ℝ ↦ B)).integrableOn_Icc
        (a := 0) (b := Real.pi)).mono_set Set.Ioc_subset_Icc_self
    have hle : ∀ θ : ℝ, ‖g k θ‖ ≤ B := fun θ ↦ by
      have hw_norm : ‖w θ‖ ≤ M := by
        dsimp only [w, M]
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        calc ‖Complex.exp ((m : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) - 1‖
            ≤ ‖Complex.exp ((m : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ + ‖(1 : ℂ)‖ :=
              norm_sub_le _ _
          _ ≤ Real.exp |m| + 1 := by
              rw [norm_one]
              linarith [norm_exp_real_mul_exp_I_le m θ]
      have htail_norm : ‖tail θ‖ ≤ Real.exp |r| := by
        dsimp only [tail]
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        calc ‖Complex.exp ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ *
                |Real.sin ((n : ℝ) * θ)|
            ≤ Real.exp |r| * 1 :=
              mul_le_mul (norm_exp_real_mul_exp_I_le r θ) (Real.abs_sin_le_one _)
                (abs_nonneg _) (Real.exp_pos |r|).le
          _ = Real.exp |r| := mul_one _
      have him_le : ‖g k θ‖ ≤ ‖w θ ^ k / (k.factorial : ℂ) * tail θ‖ := by
        rw [Real.norm_eq_abs]
        exact Complex.abs_im_le_norm _
      have hprod_le : ‖w θ ^ k / (k.factorial : ℂ) * tail θ‖ ≤ B := by
        rw [norm_mul, norm_div, norm_pow, Complex.norm_natCast]
        have hdiv_le : ‖w θ‖ ^ k / (k.factorial : ℝ) ≤ M ^ k / (k.factorial : ℝ) :=
          div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hw_norm k)
            (Nat.cast_nonneg _)
        exact mul_le_mul hdiv_le htail_norm (norm_nonneg _)
          (div_nonneg (pow_nonneg (by positivity) k) (Nat.cast_nonneg _))
      exact him_le.trans hprod_le
    have hint_le : ∫ θ, ‖g k θ‖ ∂μ ≤ ∫ _ : ℝ, B ∂μ :=
      MeasureTheory.integral_mono (hg_int k).norm hconst hle
    have hmeas : ∫ _ : ℝ, B ∂μ = Real.pi * B := by
      rw [MeasureTheory.integral_const, MeasureTheory.measureReal_restrict_apply_univ,
        Real.volume_real_Ioc_of_le Real.pi_pos.le, sub_zero, smul_eq_mul]
    linarith
  have hg_summable : Summable fun k : ℕ ↦ ∫ θ, ‖g k θ‖ ∂μ := by
    refine Summable.of_nonneg_of_le (fun k ↦ MeasureTheory.integral_nonneg fun _ ↦ norm_nonneg _)
      hg_bound (((Real.summable_pow_div_factorial M).mul_right (Real.exp |r|)).mul_left Real.pi)
  have htsum_int := MeasureTheory.integral_tsum_of_summable_integral_norm hg_int hg_summable
  have hterm_int : ∀ k : ℕ, (∫ θ, g k θ ∂μ) =
      (Real.pi / (2 * (n.factorial : ℝ))) * (genStirling (0 : ℝ) m r n k * x ^ k) := fun k ↦ by
    let c : ℕ → ℝ := fun j ↦
      ((x / m) ^ k / (k.factorial : ℝ)) * ((-1 : ℝ) ^ (k - j) * (k.choose j : ℝ))
    have hg_expand : ∀ θ : ℝ, g k θ = ∑ j ∈ Finset.range (k + 1), c j *
        (Complex.exp ((((j : ℝ) * m + r : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
          (Real.sin ((n : ℝ) * θ) : ℂ)).im := fun θ ↦ by
      have hpow : (Complex.exp ((m : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) - 1) ^ k =
          ∑ j ∈ Finset.range (k + 1),
            (Complex.exp ((m : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) ^ j *
              (-1 : ℂ) ^ (k - j) * (k.choose j : ℂ) := by
        rw [sub_eq_add_neg, add_pow]
      have hterm_c : ∀ j ∈ Finset.range (k + 1),
          (((x / m : ℝ) : ℂ) ^ k / (k.factorial : ℂ)) *
              ((Complex.exp ((m : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) ^ j *
                (-1 : ℂ) ^ (k - j) * (k.choose j : ℂ)) * tail θ =
            (c j : ℂ) *
              (Complex.exp ((((j : ℝ) * m + r : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
                (Real.sin ((n : ℝ) * θ) : ℂ)) := fun j _ ↦ by
        have hexp_j : (Complex.exp ((m : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) ^ j *
            Complex.exp ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) =
            Complex.exp ((((j : ℝ) * m + r : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) := by
          rw [← Complex.exp_nat_mul, ← Complex.exp_add]
          congr 1
          push_cast
          ring
        have hc_cast : (c j : ℂ) =
            (((x / m : ℝ) : ℂ) ^ k / (k.factorial : ℂ)) *
              ((-1 : ℂ) ^ (k - j) * (k.choose j : ℂ)) := by
          dsimp only [c]
          push_cast
          rfl
        dsimp only [tail]
        calc (((x / m : ℝ) : ℂ) ^ k / (k.factorial : ℂ)) *
              ((Complex.exp ((m : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) ^ j *
                (-1 : ℂ) ^ (k - j) * (k.choose j : ℂ)) *
              (Complex.exp ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
                (Real.sin ((n : ℝ) * θ) : ℂ))
            = ((((x / m : ℝ) : ℂ) ^ k / (k.factorial : ℂ)) *
                ((-1 : ℂ) ^ (k - j) * (k.choose j : ℂ))) *
                (((Complex.exp ((m : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) ^ j *
                  Complex.exp ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) *
                  (Real.sin ((n : ℝ) * θ) : ℂ)) := by ring
          _ = (c j : ℂ) *
                (Complex.exp ((((j : ℝ) * m + r : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
                  (Real.sin ((n : ℝ) * θ) : ℂ)) := by rw [← hc_cast, hexp_j]
      have hw_expand : w θ ^ k / (k.factorial : ℂ) * tail θ =
          ∑ j ∈ Finset.range (k + 1), (c j : ℂ) *
            (Complex.exp ((((j : ℝ) * m + r : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
              (Real.sin ((n : ℝ) * θ) : ℂ)) := by
        dsimp only [w]
        rw [mul_pow, mul_div_right_comm, hpow, Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl hterm_c
      dsimp only [g]
      rw [hw_expand, Complex.im_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Complex.im_ofReal_mul]
    have hcont_j : ∀ j ∈ Finset.range (k + 1), Continuous (fun θ : ℝ ↦ c j *
        (Complex.exp ((((j : ℝ) * m + r : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
          (Real.sin ((n : ℝ) * θ) : ℂ)).im) := fun j _ ↦ by fun_prop
    have hmu_eq : (∫ θ, g k θ ∂μ) = ∫ θ in (0 : ℝ)..Real.pi, g k θ :=
      (intervalIntegral.integral_of_le Real.pi_pos.le).symm
    rw [hmu_eq, intervalIntegral.integral_congr fun θ _ ↦ hg_expand θ,
      intervalIntegral_finset_sum (Finset.range (k + 1)) _ 0 Real.pi hcont_j]
    have heval_j : ∀ j ∈ Finset.range (k + 1),
        (∫ θ in (0 : ℝ)..Real.pi, c j *
          (Complex.exp ((((j : ℝ) * m + r : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
            (Real.sin ((n : ℝ) * θ) : ℂ)).im) =
          c j * (Real.pi / 2 * (((j : ℝ) * m + r) ^ n / (n.factorial : ℝ))) := fun j _ ↦ by
      let φ : ℝ → ℂ := fun θ ↦
        Complex.exp ((((j : ℝ) * m + r : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
          (Real.sin ((n : ℝ) * θ) : ℂ)
      have hφ_int : IntervalIntegrable φ MeasureTheory.volume 0 Real.pi :=
        (by fun_prop : Continuous φ).intervalIntegrable 0 Real.pi
      have him_φ : (∫ θ in (0 : ℝ)..Real.pi, (φ θ).im) =
          (∫ θ in (0 : ℝ)..Real.pi, φ θ).im := by
        simpa [Complex.imCLM_apply] using Complex.imCLM.intervalIntegral_comp_comm hφ_int
      rw [intervalIntegral.integral_const_mul, him_φ,
        cesaro_integral_eq ((j : ℝ) * m + r) hn]
    rw [Finset.sum_congr rfl heval_j]
    have hsum_dd :
        (∑ j ∈ Finset.range (k + 1),
            c j * (Real.pi / 2 * (((j : ℝ) * m + r) ^ n / (n.factorial : ℝ)))) =
          (Real.pi / (2 * (n.factorial : ℝ))) * ((x / m) ^ k / (k.factorial : ℝ)) *
            ∑ j ∈ Finset.range (k + 1),
              (-1 : ℝ) ^ (k - j) * (k.choose j : ℝ) * ((j : ℝ) * m + r) ^ n := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp only [c]
      ring
    have hpow_st := pow_mul_factorial_mul_genStirling (0 : ℝ) m r n k
    simp only [degenerateDescFactorial_zero_left] at hpow_st
    rw [hsum_dd, ← hpow_st]
    have hk_ne : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have hmk_ne : m ^ k ≠ 0 := pow_ne_zero k hm
    calc (Real.pi / (2 * (n.factorial : ℝ))) * ((x / m) ^ k / (k.factorial : ℝ)) *
          (m ^ k * (k.factorial : ℝ) * genStirling (0 : ℝ) m r n k)
        = (Real.pi / (2 * (n.factorial : ℝ))) *
            (((x / m) ^ k * m ^ k) * ((k.factorial : ℝ) / (k.factorial : ℝ)) *
              genStirling (0 : ℝ) m r n k) := by ring
      _ = (Real.pi / (2 * (n.factorial : ℝ))) * (genStirling (0 : ℝ) m r n k * x ^ k) := by
          rw [div_pow, div_mul_cancel₀ _ hmk_ne, div_self hk_ne, mul_one]; ring
  have htsum_eq : (∫ θ in (0 : ℝ)..Real.pi, (h θ).im) =
      (Real.pi / (2 * (n.factorial : ℝ))) * genBell x 0 m r n := by
    rw [intervalIntegral.integral_of_le Real.pi_pos.le]
    have hh_eq_tsum : (∫ θ in Set.Ioc 0 Real.pi, (h θ).im) = ∫ θ, (∑' k : ℕ, g k θ) ∂μ :=
      MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun θ _ ↦ (hsum_pt θ).symm
    rw [hh_eq_tsum, ← htsum_int]
    simp_rw [hterm_int]
    have hfin_sum :
        ∑' k : ℕ, (Real.pi / (2 * (n.factorial : ℝ))) * (genStirling (0 : ℝ) m r n k * x ^ k) =
          ∑ k ∈ Finset.range (n + 1),
            (Real.pi / (2 * (n.factorial : ℝ))) * (genStirling (0 : ℝ) m r n k * x ^ k) := by
      refine tsum_eq_sum fun k hk ↦ ?_
      rw [Finset.mem_range, not_lt] at hk
      rw [genStirling_eq_zero_of_lt (0 : ℝ) m r hk, zero_mul, mul_zero]
    rw [hfin_sum, ← Finset.mul_sum, ← genBell_def]
  rw [hf_int_eq, him_comm, htsum_eq]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hnfac : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hexp : Real.exp (x / m) ≠ 0 := Real.exp_ne_zero _
  field_simp

/-- Natural-number specialization of the repaired integral representation for non-degenerate
generalized Bell polynomials (`m, n ≥ 1`). -/
theorem genBell_nondeg_integral_eq_nat (x m : ℕ) (r : ℝ) {n : ℕ}
    (hn : 1 ≤ n) (hm : 1 ≤ m) :
    genBell (x : ℝ) 0 (m : ℝ) r n =
      (2 * (n.factorial : ℝ) / (Real.pi * Real.exp ((x : ℝ) / (m : ℝ)))) *
        (∫ θ in (0 : ℝ)..Real.pi,
          Complex.exp ((((x : ℝ) / (m : ℝ) : ℝ) : ℂ) *
              Complex.exp ((m : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) +
            (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
            (Real.sin ((n : ℝ) * θ) : ℂ)).im := by
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simpa using genBell_nondeg_integral_eq (x : ℝ) (m : ℝ) r hn hm0

/-- Erratum counterexample for the misprinted integral integrand $\exp(\exp(xmi\theta / m))$
in the non-degenerate integral formula: at $(n, m, x, r) = (1, 1, 1, 1)$ the printed integral
evaluates to $2 / e \ne 2 = B_1(1, 0, 1, 1)$. -/
theorem genBell_nondeg_integral_erratum_counterexample :
    (2 * ((1 : ℕ).factorial : ℝ) / (Real.pi * Real.exp ((1 : ℝ) / 1))) *
        (∫ θ in (0 : ℝ)..Real.pi,
          Complex.exp (Complex.exp ((1 : ℂ) * 1 * Complex.I * (θ : ℂ) / 1)) *
            Complex.exp ((1 : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
            (Real.sin ((1 : ℝ) * θ) : ℂ)).im = 2 / Real.exp 1 ∧
      genBell (1 : ℝ) 0 1 1 1 = 2 ∧
      2 / Real.exp 1 ≠ genBell (1 : ℝ) 0 1 1 1 := by
  have hbell : genBell (1 : ℝ) 0 1 1 1 = 2 := by
    rw [genBell_one]; norm_num
  have hint_eq :
      (∫ θ in (0 : ℝ)..Real.pi,
        Complex.exp (Complex.exp ((1 : ℂ) * 1 * Complex.I * (θ : ℂ) / 1)) *
          Complex.exp ((1 : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
          (Real.sin ((1 : ℝ) * θ) : ℂ)) =
        ∫ θ in (0 : ℝ)..Real.pi,
          Complex.exp (((2 : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
            (Real.sin ((1 : ℕ) * θ) : ℂ) := by
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    have hexp : Complex.exp (Complex.exp ((1 : ℂ) * 1 * Complex.I * (θ : ℂ) / 1)) *
        Complex.exp ((1 : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) =
        Complex.exp (((2 : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) := by
      rw [← Complex.exp_add]
      congr 1
      simp only [one_mul, div_one, mul_comm Complex.I (θ : ℂ)]
      push_cast
      ring
    rw [hexp]
    simp
  have hval :
      (2 * ((1 : ℕ).factorial : ℝ) / (Real.pi * Real.exp ((1 : ℝ) / 1))) *
        (∫ θ in (0 : ℝ)..Real.pi,
          Complex.exp (Complex.exp ((1 : ℂ) * 1 * Complex.I * (θ : ℂ) / 1)) *
            Complex.exp ((1 : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
            (Real.sin ((1 : ℝ) * θ) : ℂ)).im = 2 / Real.exp 1 := by
    rw [hint_eq, cesaro_integral_eq (2 : ℝ) (le_refl 1)]
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    simp only [Nat.factorial_one, Nat.cast_one, mul_one, div_one, pow_one]
    field_simp
  have hne : 2 / Real.exp 1 ≠ genBell (1 : ℝ) 0 1 1 1 := by
    rw [hbell]
    have hexp_gt : (1 : ℝ) < Real.exp 1 := Real.one_lt_exp_iff.mpr one_pos
    have hlt : 2 / Real.exp 1 < 2 := div_lt_self (by norm_num) hexp_gt
    exact hlt.ne
  exact ⟨hval, hbell, hne⟩

end NonDegenerate

/-! ### Degenerate generalized Bell polynomials -/

section Degenerate

/-- Degenerate binomial recurrence for generalized Bell polynomials over any commutative ring:
$B_{n+1}(x, \alpha, m, r) = (r - \alpha n) B_n(x, \alpha, m, r) +
x \sum_{k=0}^n \binom{n}{k} (m)_{k, \alpha} B_{n-k}(x, \alpha, m, r)$. -/
theorem genBell_deg_succ_rec {A : Type*} [CommRing A] (x α m r : A) (n : ℕ) :
    genBell x α m r (n + 1) =
      (r - α * (n : A)) * genBell x α m r n +
        x * ∑ k ∈ Finset.range (n + 1),
          (n.choose k : A) * degenerateDescFactorial α m k * genBell x α m r (n - k) := by
  rw [genBell_succ_rec, mul_comm α (n : A)]

/-- Degenerate shifted-parameter recurrence for generalized Bell polynomials over any commutative
ring: $B_{n+1}(x, \alpha, m, r) =
r B_n(x, \alpha, m, r - \alpha) + x B_n(x, \alpha, m, m + r - \alpha)$. -/
theorem genBell_deg_succ_shift {A : Type*} [CommRing A] (x α m r : A) (n : ℕ) :
    genBell x α m r (n + 1) =
      r * genBell x α m (r - α) n + x * genBell x α m (m + r - α) n :=
  genBell_succ_shift x α m r n

/-- Repaired degenerate split recurrence for generalized Bell polynomials over any commutative
ring: $B_{n+1}(x, \alpha, m, r) = r B_n(x, \alpha, m, r - \alpha) +
x \sum_{j=0}^n \binom{n}{j} (m + r - \alpha)_{j, \alpha} B_{n-j}(x, \alpha, m, 0)$. -/
theorem genBell_deg_succ_split {A : Type*} [CommRing A] (x α m r : A) (n : ℕ) :
    genBell x α m r (n + 1) =
      r * genBell x α m (r - α) n +
        x * ∑ j ∈ Finset.range (n + 1),
          (n.choose j : A) * degenerateDescFactorial α (m + r - α) j *
            genBell x α m 0 (n - j) :=
  genBell_succ_split x α m r n

/-- Erratum counterexample for the misprinted degenerate split recurrence at
$(n, x, \alpha, m, r) = (1, 1, 1, 1, 1)$: the true value is $3$, replacing
$(m + r - \alpha)_{j, \alpha}$ by $(m + r)_{j, \alpha}$ gives $4 \ne 3$, and additionally
replacing $B_{n-j}(x, \alpha, m, 0)$ by $B_{n-j}(x, 0, m, \alpha)$ gives $5 \ne 3$. -/
theorem genBell_deg_succ_split_erratum_counterexample :
    genBell (1 : ℤ) 1 1 1 2 = 3 ∧
      (1 : ℤ) * genBell (1 : ℤ) 1 1 (1 - 1) 1 +
          1 * ∑ j ∈ Finset.range 2,
            ((1 : ℕ).choose j : ℤ) * degenerateDescFactorial (1 : ℤ) (1 + 1) j *
              genBell (1 : ℤ) 1 1 0 (1 - j) = 4 ∧
      ((4 : ℤ) ≠ 3) ∧
      (1 : ℤ) * genBell (1 : ℤ) 1 1 (1 - 1) 1 +
          1 * ∑ j ∈ Finset.range 2,
            ((1 : ℕ).choose j : ℤ) * degenerateDescFactorial (1 : ℤ) (1 + 1) j *
              genBell (1 : ℤ) 0 1 1 (1 - j) = 5 ∧
      ((5 : ℤ) ≠ 3) := by
  have hactual : genBell (1 : ℤ) 1 1 1 2 = 3 := by
    simp only [genBell_def, Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
      genStirling_succ_succ, genStirling_succ_zero, genStirling_zero_succ, genStirling_zero_zero,
      one_pow]
    norm_num
  have herr1 :
      (1 : ℤ) * genBell (1 : ℤ) 1 1 (1 - 1) 1 +
          1 * ∑ j ∈ Finset.range 2,
            ((1 : ℕ).choose j : ℤ) * degenerateDescFactorial (1 : ℤ) (1 + 1) j *
              genBell (1 : ℤ) 1 1 0 (1 - j) = 4 := by
    simp [Finset.sum_range_succ, degenerateDescFactorial_def]
  have herr2 :
      (1 : ℤ) * genBell (1 : ℤ) 1 1 (1 - 1) 1 +
          1 * ∑ j ∈ Finset.range 2,
            ((1 : ℕ).choose j : ℤ) * degenerateDescFactorial (1 : ℤ) (1 + 1) j *
              genBell (1 : ℤ) 0 1 1 (1 - j) = 5 := by
    simp [Finset.sum_range_succ, degenerateDescFactorial_def]
  exact ⟨hactual, herr1, by decide, herr2, by decide⟩

/-- Binomial expansion of degenerate generalized Bell polynomials in degenerate falling
factorials of $r$:
$B_n(x, \alpha, m, r) = \sum_{j=0}^n \binom{n}{j} (r)_{j, \alpha} B_{n-j}(x, \alpha, m, 0)$. -/
theorem genBell_deg_eq_sum_zero {A : Type*} [CommRing A] (x α m r : A) (n : ℕ) :
    genBell x α m r n =
      ∑ j ∈ Finset.range (n + 1),
        (n.choose j : A) * degenerateDescFactorial α r j * genBell x α m 0 (n - j) := by
  simpa only [add_zero] using genBell_add_r x α m r 0 n

end Degenerate

end Papers.arxiv_2510_20684
