module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tamás Erdélyi,
   "The sequence of partial sums of a unimodular power series is not ultraflat",
   arXiv:2504.19336 (v1), https://arxiv.org/abs/2504.19336.
   Original paper copyright (c) 2025 Tamás Erdélyi, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the
   original author is implied. See README.md.
-/

public import PaperLib.Analysis.Polynomial.BernsteinFactors.Asymptotics
public import Papers.arxiv_2504_19336.Flatness

/-!
# Non-Ultraflatness of Partial Sums of Unimodular Power Series (Theorem 2.1)

This module completes the formalization of Section 2 of Tamás Erdélyi,
*"The sequence of partial sums of a unimodular power series is not ultraflat"*
(`arXiv:2504.19336v1`).

All declarations live inside `namespace Papers.«arxiv-2504.19336»`:
1. **Lemma 2.2 (The Bernstein Factors)**:
   - `bernstein_factors_l2_rpow_tendsto` and `bernstein_factors_l2_rpow`: for any real $q > 0$ and
     any ultraflat sequence $(P_n)$ of Kahane polynomials $P_n \in \mathcal{K}_n$,
     $\frac{\int_0^{2\pi} |P_n'(e^{it})|^q\,\mathrm{d}t}{\int_0^{2\pi}
     |P_n(e^{it})|^q\,\mathrm{d}t} = \frac{n^q}{q + 1} + o_{n,q} n^q$ with $o_{n,q} \to 0$.
   - `bernstein_factors_sup_tendsto` and `bernstein_factors_sup`:
     $\frac{\max_{0 \le t \le 2\pi} |P_n'(e^{it})|}{\max_{0 \le t \le 2\pi} |P_n(e^{it})|}
     = n + o_n n$ with $o_n \to 0$.
2. **Lower Bound (2.3) and Main Result (Theorem 2.1)**:
   - `exists_mem_Ico_three_quarters_le_norm_sum_eval_unimodularPartialSum`: if $(P_n)$ is an
     ultraflat sequence of partial sums $P_n(z) = \sum_{j=0}^n a_j z^j$ with $|a_j| = 1$, then for
     every sufficiently large $n$ there exists $t_n \in [0, 2\pi)$ such that
     $\bigl|\sum_{k=0}^n P_k(e^{it_n})\bigr| = |Q_{n+1}'(e^{-it_n})| \ge \frac{3}{4}(n + 2)^{3/2}$.
   - `not_isUltraflatKahaneSeq_unimodularPartialSum` and
     `not_isUltraflat_unimodularPartialSum` (**Theorem 2.1**): for every sequence
     $(a_j)_{j=0}^\infty$ in $\mathbb{C}$ with $|a_j| = 1$, the partial sum sequence
     $P_n(z) = \sum_{j=0}^n a_j z^j$ is NOT an ultraflat sequence of unimodular polynomials.
   - `not_isUltraflatKahaneSeq_unimodularPartialSum_one` and
     `not_isUltraflatKahaneSeq_unimodularPartialSum_neg_one_pow`: intended-domain non-vacuity
     instantiations on explicit unimodular coefficient sequences.

## Main declarations

- `Papers.«arxiv-2504.19336».bernstein_factors_l2_rpow_tendsto`,
  `Papers.«arxiv-2504.19336».bernstein_factors_l2_rpow`,
  `Papers.«arxiv-2504.19336».bernstein_factors_sup_tendsto`,
  `Papers.«arxiv-2504.19336».bernstein_factors_sup`.
- `Papers.«arxiv-2504.19336».exists_mem_Ico_three_quarters_le_norm_sum_eval_unimodularPartialSum`,
  `Papers.«arxiv-2504.19336».not_isUltraflatKahaneSeq_unimodularPartialSum`,
  `Papers.«arxiv-2504.19336».not_isUltraflat_unimodularPartialSum`.
- `Papers.«arxiv-2504.19336».not_isUltraflatKahaneSeq_unimodularPartialSum_one`,
  `Papers.«arxiv-2504.19336».not_isUltraflatKahaneSeq_unimodularPartialSum_neg_one_pow`.

## Source correspondence

- `main.tex` (`arXiv:2504.19336v1`):
  - Section 2, Lemma 2.2 (The Bernstein Factors, lines 131–140):
    `bernstein_factors_l2_rpow_tendsto`, `bernstein_factors_l2_rpow`,
    `bernstein_factors_sup_tendsto`, `bernstein_factors_sup`.
  - Section 2, Proof of Theorem 2.1, lower bound (2.3) (lines 161–164):
    `exists_mem_Ico_three_quarters_le_norm_sum_eval_unimodularPartialSum`.
  - Section 2, Theorem 2.1 (lines 119–123):
    `not_isUltraflatKahaneSeq_unimodularPartialSum`, `not_isUltraflat_unimodularPartialSum`.

-/

@[expose] public section

noncomputable section

open scoped Polynomial Real Topology

namespace Papers.arxiv_2504_19336

open Polynomial

/-! ### Section 2: Lemma 2.2 (The Bernstein Factors) -/

section LemmaBernsteinFactors

/-- Normalized $L^q$ Bernstein ratio limit for ultraflat sequences of Kahane polynomials:
$\frac{1}{n^q} \frac{\int_0^{2\pi} |P_n'(e^{it})|^q\,\mathrm{d}t}
{\int_0^{2\pi} |P_n(e^{it})|^q\,\mathrm{d}t} \to \frac{1}{q + 1}$ for every $q > 0$. -/
theorem bernstein_factors_l2_rpow_tendsto {q : ℝ} (hq : 0 < q) {P : ℕ → ℂ[X]}
    (hP : IsUltraflatKahaneSeq P) :
    Filter.Tendsto
      (fun n : ℕ ↦
        ((∫ t in (0 : ℝ)..(2 * Real.pi),
            ‖(P n).derivative.eval (Complex.exp (t * Complex.I))‖ ^ q) /
          (∫ t in (0 : ℝ)..(2 * Real.pi),
            ‖(P n).eval (Complex.exp (t * Complex.I))‖ ^ q)) / (n : ℝ) ^ q)
      Filter.atTop (nhds (1 / (q + 1))) := by
  have h := tendsto_div_integral_norm_derivative_rpow_of_isUltraflat_kahane
    hP.mem_kahanePolynomials hP.isUltraflat hq
  refine h.congr fun n ↦ ?_
  ring

/-- Asymptotic $L^q$ Bernstein factor formula for ultraflat Kahane sequences: for every real
$q > 0$ and every ultraflat sequence $(P_n)$ of Kahane polynomials $P_n \in \mathcal{K}_n$,
$\frac{\int_0^{2\pi} |P_n'(e^{it})|^q\,\mathrm{d}t}{\int_0^{2\pi} |P_n(e^{it})|^q\,\mathrm{d}t}
= \frac{n^q}{q + 1} + o_{n,q} n^q$ with $o_{n,q} \to 0$ as $n \to \infty$. -/
theorem bernstein_factors_l2_rpow {q : ℝ} (hq : 0 < q) {P : ℕ → ℂ[X]}
    (hP : IsUltraflatKahaneSeq P) :
    ∃ o : ℕ → ℝ, Filter.Tendsto o Filter.atTop (nhds 0) ∧
      ∀ n : ℕ,
        (∫ t in (0 : ℝ)..(2 * Real.pi),
            ‖(P n).derivative.eval (Complex.exp (t * Complex.I))‖ ^ q) /
          (∫ t in (0 : ℝ)..(2 * Real.pi),
            ‖(P n).eval (Complex.exp (t * Complex.I))‖ ^ q) =
        (n : ℝ) ^ q / (q + 1) + o n * (n : ℝ) ^ q := by
  let o : ℕ → ℝ := fun n ↦
    ((∫ t in (0 : ℝ)..(2 * Real.pi),
        ‖(P n).derivative.eval (Complex.exp (t * Complex.I))‖ ^ q) /
      (∫ t in (0 : ℝ)..(2 * Real.pi),
        ‖(P n).eval (Complex.exp (t * Complex.I))‖ ^ q)) / (n : ℝ) ^ q - 1 / (q + 1)
  refine ⟨o, ?_, fun n ↦ ?_⟩
  · simpa only [o, sub_self] using (bernstein_factors_l2_rpow_tendsto hq hP).sub_const (1 / (q + 1))
  · rcases n with _ | n
    · have hdeg0 : (P 0).natDegree = 0 :=
        (mem_kahanePolynomials_iff.mp (hP.mem_kahanePolynomials 0)).natDegree_eq
      have hderiv0 : (P 0).derivative = 0 := by
        rw [eq_C_of_natDegree_eq_zero hdeg0, derivative_C]
      simp [hderiv0, Real.zero_rpow hq.ne']
    · have hn_pos : (0 : ℝ) < (n + 1 : ℕ) := Nat.cast_pos.mpr (Nat.succ_pos n)
      have hnq_ne : ((n + 1 : ℕ) : ℝ) ^ q ≠ 0 := (Real.rpow_pos_of_pos hn_pos q).ne'
      set I₁ : ℝ := ∫ t in (0 : ℝ)..(2 * Real.pi),
        ‖(P (n + 1)).derivative.eval (Complex.exp (t * Complex.I))‖ ^ q
      set I₂ : ℝ := ∫ t in (0 : ℝ)..(2 * Real.pi),
        ‖(P (n + 1)).eval (Complex.exp (t * Complex.I))‖ ^ q
      change I₁ / I₂ = ((n + 1 : ℕ) : ℝ) ^ q / (q + 1) + o (n + 1) * ((n + 1 : ℕ) : ℝ) ^ q
      have ho : o (n + 1) = (I₁ / I₂) / ((n + 1 : ℕ) : ℝ) ^ q - 1 / (q + 1) := rfl
      rw [ho]
      field_simp [hnq_ne, (by linarith : q + 1 ≠ 0)]
      ring

/-- Normalized uniform Bernstein ratio limit on $[0, 2\pi]$ for ultraflat sequences of Kahane
polynomials:
$\frac{1}{n} \frac{\max_{0 \le t \le 2\pi} |P_n'(e^{it})|}
{\max_{0 \le t \le 2\pi} |P_n(e^{it})|} \to 1$ as $n \to \infty$. -/
theorem bernstein_factors_sup_tendsto {P : ℕ → ℂ[X]} (hP : IsUltraflatKahaneSeq P) :
    Filter.Tendsto
      (fun n : ℕ ↦
        (sSup ((fun t : ℝ ↦ ‖(P n).derivative.eval (Complex.exp (t * Complex.I))‖) ''
            Set.Icc 0 (2 * Real.pi)) /
          sSup ((fun t : ℝ ↦ ‖(P n).eval (Complex.exp (t * Complex.I))‖) ''
            Set.Icc 0 (2 * Real.pi))) / (n : ℝ))
      Filter.atTop (nhds 1) := by
  have h := tendsto_circleSupNorm_derivative_div_of_isUltraflat_kahane
    hP.mem_kahanePolynomials hP.isUltraflat
  refine h.congr fun n ↦ ?_
  rw [sSup_norm_eval_exp_Icc_eq_circleSupNorm, sSup_norm_eval_exp_Icc_eq_circleSupNorm,
    div_div, mul_comm]

/-- Asymptotic uniform Bernstein factor formula for ultraflat Kahane sequences: for every ultraflat
sequence $(P_n)$ of Kahane polynomials $P_n \in \mathcal{K}_n$,
$\frac{\max_{0 \le t \le 2\pi} |P_n'(e^{it})|}{\max_{0 \le t \le 2\pi} |P_n(e^{it})|}
= n + o_n n$ with $o_n \to 0$ as $n \to \infty$. -/
theorem bernstein_factors_sup {P : ℕ → ℂ[X]} (hP : IsUltraflatKahaneSeq P) :
    ∃ o : ℕ → ℝ, Filter.Tendsto o Filter.atTop (nhds 0) ∧
      ∀ n : ℕ,
        sSup ((fun t : ℝ ↦ ‖(P n).derivative.eval (Complex.exp (t * Complex.I))‖) ''
            Set.Icc 0 (2 * Real.pi)) /
          sSup ((fun t : ℝ ↦ ‖(P n).eval (Complex.exp (t * Complex.I))‖) ''
            Set.Icc 0 (2 * Real.pi)) =
        (n : ℝ) + o n * (n : ℝ) := by
  let o : ℕ → ℝ := fun n ↦
    (sSup ((fun t : ℝ ↦ ‖(P n).derivative.eval (Complex.exp (t * Complex.I))‖) ''
        Set.Icc 0 (2 * Real.pi)) /
      sSup ((fun t : ℝ ↦ ‖(P n).eval (Complex.exp (t * Complex.I))‖) ''
        Set.Icc 0 (2 * Real.pi))) / (n : ℝ) - 1
  refine ⟨o, ?_, fun n ↦ ?_⟩
  · simpa only [o, sub_self] using (bernstein_factors_sup_tendsto hP).sub_const 1
  · rcases n with _ | n
    · have hdeg0 : (P 0).natDegree = 0 :=
        (mem_kahanePolynomials_iff.mp (hP.mem_kahanePolynomials 0)).natDegree_eq
      have hderiv0 : (P 0).derivative = 0 := by
        rw [eq_C_of_natDegree_eq_zero hdeg0, derivative_C]
      simp [hderiv0, Real.two_pi_pos.le]
    · have hn_ne : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
      set S₁ : ℝ := sSup ((fun t : ℝ ↦
        ‖(P (n + 1)).derivative.eval (Complex.exp (t * Complex.I))‖) '' Set.Icc 0 (2 * Real.pi))
      set S₂ : ℝ := sSup ((fun t : ℝ ↦
        ‖(P (n + 1)).eval (Complex.exp (t * Complex.I))‖) '' Set.Icc 0 (2 * Real.pi))
      change S₁ / S₂ = ((n + 1 : ℕ) : ℝ) + o (n + 1) * ((n + 1 : ℕ) : ℝ)
      have ho : o (n + 1) = (S₁ / S₂) / ((n + 1 : ℕ) : ℝ) - 1 := rfl
      rw [ho]
      field_simp [hn_ne]
      ring

end LemmaBernsteinFactors

/-! ### Section 2: Lower Bound (2.3) and Theorem 2.1 -/

section MainTheorem

private lemma exists_mem_Ico_exp_neg_eq_exp {s : ℝ} (hs : s ∈ Set.Icc 0 (2 * Real.pi)) :
    ∃ t ∈ Set.Ico 0 (2 * Real.pi),
      Complex.exp ((-t : ℝ) * Complex.I) = Complex.exp (s * Complex.I) := by
  rcases eq_or_lt_of_le hs.1 with rfl | hs_pos
  · exact ⟨0, ⟨le_rfl, Real.two_pi_pos⟩, by simp⟩
  · refine ⟨2 * Real.pi - s, ⟨by linarith [hs.2], by linarith⟩, ?_⟩
    have hexp : ((- (2 * Real.pi - s) : ℝ) : ℂ) * Complex.I =
        (s : ℂ) * Complex.I + -(2 * Real.pi * Complex.I) := by
      push_cast; ring
    rw [hexp, Complex.exp_add, Complex.exp_neg, Complex.exp_two_pi_mul_I, inv_one, mul_one]

/-- Asymptotic three-quarters lower bound on summed unimodular partial sums: if $(a_j)_{j=0}^\infty$
is a unimodular sequence in $\mathbb{C}$ whose partial sums $P_n(z) = \sum_{j=0}^n a_j z^j$ form an
ultraflat Kahane sequence, then for every sufficiently large $n$ there exists $t_n \in [0, 2\pi)$
such that
$\bigl|\sum_{k=0}^n P_k(e^{it_n})\bigr| = |Q_{n+1}'(e^{-it_n})| \ge \frac{3}{4}(n + 2)^{3/2}$. -/
theorem exists_mem_Ico_three_quarters_le_norm_sum_eval_unimodularPartialSum {a : ℕ → ℂ}
    (ha : ∀ j : ℕ, ‖a j‖ = 1) (hP : IsUltraflatKahaneSeq (unimodularPartialSum a)) :
    ∀ᶠ n : ℕ in Filter.atTop, ∃ t ∈ Set.Ico 0 (2 * Real.pi),
      (3 / 4 : ℝ) * ((n : ℝ) + 2) ^ ((3 : ℝ) / 2) ≤
        ‖∑ k ∈ Finset.range (n + 1),
          (unimodularPartialSum a k).eval (Complex.exp (t * Complex.I))‖ := by
  have hQ : IsUltraflatKahaneSeq (associatedReciprocalSeq a) := hP.associatedReciprocalSeq ha
  have hsup_Q := (bernstein_factors_sup_tendsto hQ).comp (Filter.tendsto_add_atTop_nat 1)
  have hdev_Q :
      Filter.Tendsto
        (fun n : ℕ ↦
          sSup ((fun s : ℝ ↦
            ‖(associatedReciprocalSeq a (n + 1)).eval (Complex.exp (s * Complex.I))‖) ''
            Set.Icc 0 (2 * Real.pi)) / √((n : ℝ) + 2))
        Filter.atTop (nhds 1) := by
    have ht := hQ.isUltraflat.tendsto_circleSupNorm_div_l2Norm.comp (Filter.tendsto_add_atTop_nat 1)
    refine ht.congr fun n ↦ ?_
    dsimp only [Function.comp_apply]
    have hKn := mem_kahanePolynomials_iff.mp (hQ.mem_kahanePolynomials (n + 1))
    rw [sSup_norm_eval_exp_Icc_eq_circleSupNorm, hKn.l2Norm_eq_sqrt]
    push_cast
    ring_nf
  have hrat_n : Filter.Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) / ((n : ℝ) + 2))
      Filter.atTop (nhds 1) := by
    have hsub : Filter.Tendsto (fun n : ℕ ↦ (1 : ℝ) - 1 / ((n : ℝ) + 2))
        Filter.atTop (nhds 1) := by
      have h0 : Filter.Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 2)) Filter.atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa using tendsto_const_nhds.sub h0
    refine hsub.congr fun n ↦ ?_
    have hn2 : (n : ℝ) + 2 ≠ 0 := by positivity
    field_simp [hn2]; ring
  have hprod :
      Filter.Tendsto
        (fun n : ℕ ↦
          sSup ((fun s : ℝ ↦
            ‖(associatedReciprocalSeq a (n + 1)).derivative.eval (Complex.exp (s * Complex.I))‖) ''
            Set.Icc 0 (2 * Real.pi)) /
          (((n : ℝ) + 2) * √((n : ℝ) + 2)))
        Filter.atTop (nhds 1) := by
    have hm := (hsup_Q.mul hdev_Q).mul hrat_n
    rw [one_mul, one_mul] at hm
    refine hm.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with n _
    have hn1_ne : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hn2_ne : (n : ℝ) + 2 ≠ 0 := by positivity
    have hs2_ne : √((n : ℝ) + 2) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    have hKn := mem_kahanePolynomials_iff.mp (hQ.mem_kahanePolynomials (n + 1))
    set S₁ : ℝ := sSup ((fun s : ℝ ↦
      ‖(associatedReciprocalSeq a (n + 1)).derivative.eval (Complex.exp (s * Complex.I))‖) ''
      Set.Icc 0 (2 * Real.pi))
    set S₂ : ℝ := sSup ((fun s : ℝ ↦
      ‖(associatedReciprocalSeq a (n + 1)).eval (Complex.exp (s * Complex.I))‖) ''
      Set.Icc 0 (2 * Real.pi))
    have hsup_pos : 0 < S₂ := by
      change 0 < sSup ((fun s : ℝ ↦
        ‖(associatedReciprocalSeq a (n + 1)).eval (Complex.exp (s * Complex.I))‖) ''
        Set.Icc 0 (2 * Real.pi))
      rw [sSup_norm_eval_exp_Icc_eq_circleSupNorm]
      exact lt_of_lt_of_le (Real.sqrt_pos.mpr (by positivity)) hKn.sqrt_le_circleSupNorm
    dsimp only [Function.comp_apply]
    change (S₁ / S₂ / ((n + 1 : ℕ) : ℝ)) * (S₂ / √((n : ℝ) + 2)) *
        (((n : ℝ) + 1) / ((n : ℝ) + 2)) =
      S₁ / (((n : ℝ) + 2) * √((n : ℝ) + 2))
    push_cast
    field_simp [hn1_ne, hn2_ne, hs2_ne, hsup_pos.ne']
  have hev := hprod.eventually (Ioi_mem_nhds (by norm_num : (3 / 4 : ℝ) < 1))
  filter_upwards [hev] with n hn
  have hn2_pos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
  have hs2_pos : 0 < √((n : ℝ) + 2) := Real.sqrt_pos.mpr hn2_pos
  have hrpow_eq : ((n : ℝ) + 2) ^ ((3 : ℝ) / 2) = ((n : ℝ) + 2) * √((n : ℝ) + 2) := by
    rw [show ((3 : ℝ) / 2) = 1 + (1 : ℝ) / 2 by norm_num, Real.rpow_add hn2_pos, Real.rpow_one,
      ← Real.sqrt_eq_rpow]
  have hsup_ge :
      (3 / 4 : ℝ) * ((n : ℝ) + 2) ^ ((3 : ℝ) / 2) ≤
        sSup ((fun s : ℝ ↦
          ‖(associatedReciprocalSeq a (n + 1)).derivative.eval (Complex.exp (s * Complex.I))‖) ''
          Set.Icc 0 (2 * Real.pi)) := by
    rw [hrpow_eq]
    exact (lt_div_iff₀ (mul_pos hn2_pos hs2_pos)).mp hn |>.le
  obtain ⟨⟨s, hs_mem, hs_eq⟩, _⟩ :=
    isGreatest_norm_eval_exp_Icc (associatedReciprocalSeq a (n + 1)).derivative
  obtain ⟨t, ht_mem, ht_exp⟩ := exists_mem_Ico_exp_neg_eq_exp hs_mem
  refine ⟨t, ht_mem, ?_⟩
  dsimp only at hs_eq
  rw [norm_sum_eval_unimodularPartialSum_exp_eq, ht_exp, hs_eq]
  exact hsup_ge

/-- Non-ultraflatness of partial sums of unimodular power series: if $(a_j)_{j=0}^\infty$ is a
sequence of complex numbers with $|a_j| = 1$ for every $j \in \mathbb{N}$ and
$P_n(z) = \sum_{j=0}^n a_j z^j$ ($n = 0, 1, 2, \dots$), then $(P_n)_{n \ge 0}$ is not an ultraflat
sequence of unimodular polynomials. -/
theorem not_isUltraflatKahaneSeq_unimodularPartialSum {a : ℕ → ℂ} (ha : ∀ j : ℕ, ‖a j‖ = 1) :
    ¬ IsUltraflatKahaneSeq (unimodularPartialSum a) := by
  intro hP
  obtain ⟨ε, hε⟩ := hP
  have hcesaro_t :
      Filter.Tendsto (fun n : ℕ ↦ (2 / 3 : ℝ) * (1 + cesaroFlatError ε n))
        Filter.atTop (nhds (2 / 3)) := by
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).add
      (tendsto_cesaroFlatError_zero hε.2.1)).const_mul (2 / 3 : ℝ)
  have hupp_ev := hcesaro_t.eventually (Iio_mem_nhds (by norm_num : (2 / 3 : ℝ) < 3 / 4))
  have hlow_ev := exists_mem_Ico_three_quarters_le_norm_sum_eval_unimodularPartialSum ha ⟨ε, hε⟩
  obtain ⟨n, hupp, t, _, hlow⟩ := (hupp_ev.and hlow_ev).exists
  have hrpow_pos : (0 : ℝ) < ((n : ℝ) + 2) ^ ((3 : ℝ) / 2) :=
    Real.rpow_pos_of_pos (by positivity) _
  have hcesaro_bound := norm_sum_eval_unimodularPartialSum_exp_le hε n t
  have hstrict :
      (2 / 3 : ℝ) * (1 + cesaroFlatError ε n) * ((n : ℝ) + 2) ^ ((3 : ℝ) / 2) <
        (3 / 4 : ℝ) * ((n : ℝ) + 2) ^ ((3 : ℝ) / 2) :=
    mul_lt_mul_of_pos_right hupp hrpow_pos
  linarith

/-- Non-ultraflatness of unimodular partial sums in terms of `Polynomial.IsUltraflat`: for every
sequence $(a_j)_{j=0}^\infty$ in $\mathbb{C}$ with $|a_j| = 1$, the partial sum sequence
$P_n(z) = \sum_{j=0}^n a_j z^j$ is not ultraflat. -/
theorem not_isUltraflat_unimodularPartialSum {a : ℕ → ℂ} (ha : ∀ j : ℕ, ‖a j‖ = 1) :
    ¬ IsUltraflat (unimodularPartialSum a) := fun hU ↦
  not_isUltraflatKahaneSeq_unimodularPartialSum ha
    (isUltraflatKahaneSeq_iff_isUltraflat.mpr ⟨mem_kahanePolynomials_unimodularPartialSum ha, hU⟩)

/-! ### Intended-Domain Non-Vacuity Instantiations -/

/-- Non-vacuity specialization of `not_isUltraflatKahaneSeq_unimodularPartialSum` to the constant
unimodular sequence $a_j = 1$. -/
theorem not_isUltraflatKahaneSeq_unimodularPartialSum_one :
    ¬ IsUltraflatKahaneSeq (unimodularPartialSum fun _ : ℕ ↦ (1 : ℂ)) :=
  not_isUltraflatKahaneSeq_unimodularPartialSum fun _ ↦ norm_one

/-- Non-vacuity specialization of `not_isUltraflatKahaneSeq_unimodularPartialSum` to the
alternating unimodular sequence $a_j = (-1)^j$. -/
theorem not_isUltraflatKahaneSeq_unimodularPartialSum_neg_one_pow :
    ¬ IsUltraflatKahaneSeq (unimodularPartialSum fun j : ℕ ↦ (-1 : ℂ) ^ j) :=
  not_isUltraflatKahaneSeq_unimodularPartialSum fun j ↦ by simp

end MainTheorem

end Papers.arxiv_2504_19336

end
