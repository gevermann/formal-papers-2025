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

public import Mathlib.Algebra.Order.Antidiag.Pi
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Data.Nat.Choose.Multinomial
public import Papers.arxiv_2510_20684.HigherDowlingPartitions

import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Data.Fin.Tuple.NatAntidiagonal

/-!
# Higher-Order Non-Degenerate $r$-Dowling Polynomials: Identities and Integral Representation

Recurrences, multinomial and binomial expansions, formal exponential generating functions,
parameter-shift formulas, classical Stirling and complete homogeneous symmetric expansions, and
Cesàro integral representations for the higher-order non-degenerate $r$-Dowling polynomials
$D^{\lambda, x}_{m, r}(n) = D^{\lambda, x}_{m, r}(n; 0)$ in *Higher Order $r$-Dowling polynomials*
(`arXiv:2510.20684`), together with explicit counterexamples for every misprinted identity, proved
under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2510_20684.higherDowling_nondeg_succ_rec`,
  `Papers.arxiv_2510_20684.higherDowling_nondeg_succ_shift`,
  `Papers.arxiv_2510_20684.higherDowling_nondeg_succ_split`: binomial, parameter-shift, and
  merged-unit recurrences for $D^{\lambda, x}_{m, r}(n + 1)$.
- `Papers.arxiv_2510_20684.higherDowling_nondeg_eq_sum_multinomial`: multinomial convolution of
  $D^{\lambda, x}_{m, r}(n)$ across $\lambda + 1$ sections.
- `Papers.arxiv_2510_20684.higherDowling_nondeg_eq_sum_genBell_zero`,
  `Papers.arxiv_2510_20684.higherDowling_thm4_erratum_counterexample`: repaired binomial
  expansion in $B_i(\lambda x, 0, m, 0)$ and counterexample to the $\lambda^i B_i(x, 0, m, 0)$
  misprint.
- `Papers.arxiv_2510_20684.higherDowling_nondeg_eq_sum_genStirling`,
  `Papers.arxiv_2510_20684.higherDowling_nondeg_eq_sum_rWhitney`,
  `Papers.arxiv_2510_20684.higherDowlingEGF_nondeg_eq`,
  `Papers.arxiv_2510_20684.higherDowlingEGF_nondeg_eq_div`: $r$-Whitney polynomial expansion and
  formal exponential generating function $\exp\bigl(r X + \frac{\lambda x}{m}(e^{m X} - 1)\bigr)$.
- `Papers.arxiv_2510_20684.higherDowling_nondeg_shift_r`,
  `Papers.arxiv_2510_20684.higherDowling_shift_r_erratum_counterexample`: repaired
  distinguished-parameter shift $(r - s)^{n - j}$ and counterexample to the $\lambda^{n - j}$
  misprint.
- `Papers.arxiv_2510_20684.higherDowling_nondeg_succ_rec_rev`,
  `Papers.arxiv_2510_20684.higherDowling_succ_r_lam_erratum_counterexample`: repaired re-indexed
  binomial recurrence and counterexample to the $r \lambda$ prefix misprint.
- `Papers.arxiv_2510_20684.rWhitney_eq_sum_stirlingSecond`,
  `Papers.arxiv_2510_20684.higherDowling_nondeg_eq_sum_stirlingSecond`,
  `Papers.arxiv_2510_20684.higherDowling_stirling_erratum_counterexample`: expansion in Stirling
  numbers of the second kind and counterexamples to $r^{n - i}$ and $x^i$.
- `Papers.arxiv_2510_20684.rWhitney_eq_sum_piAntidiag`,
  `Papers.arxiv_2510_20684.higherDowling_nondeg_eq_sum_completeHomogeneous`,
  `Papers.arxiv_2510_20684.higherDowling_completeHomogeneous_erratum_counterexample`: complete
  homogeneous symmetric polynomial expansion and counterexample to $x^k$.
- `Papers.arxiv_2510_20684.higherDowling_nondeg_integral_eq`,
  `Papers.arxiv_2510_20684.higherDowling_nondeg_integral_eq_nat`,
  `Papers.arxiv_2510_20684.higherDowling_nondeg_integral_erratum_counterexample`: repaired
  Cesàro integral representation for $n \ge 1, m \ne 0$ and counterexamples to the misprinted
  integrand and $n = 0$.

## Source correspondence

Source file: `Dowling.tex` (`arXiv:2510.20684`), Section 3.1:
- `Dowling.tex:388-392` (`\label{thm-1}`, eq. `\label{equation:6}`):
  `higherDowling_nondeg_succ_rec`.
- `Dowling.tex:402-407` (`\label{Thrm2}`, eq. `\label{equation:10}`):
  `higherDowling_nondeg_succ_shift`.
- `Dowling.tex:416-420` (`\label{Thrm3}`, eq. `\label{equation:10.1}`):
  `higherDowling_nondeg_succ_split`.
- `Dowling.tex:429-433` (eq. `\label{equation:13}`):
  `higherDowling_nondeg_eq_sum_multinomial`, `higherDowling_nondeg_eq_sum_multinomial_rDowling`.
- `Dowling.tex:438-442`:
  `higherDowling_nondeg_eq_sum_genBell_zero`, `higherDowling_thm4_erratum_counterexample`.
- `Dowling.tex:448-452` (`\label{Dowling Th3}`, eq. `\label{equation:7}`):
  `higherDowling_nondeg_eq_sum_genStirling`, `higherDowling_nondeg_eq_sum_rWhitney`.
- `Dowling.tex:456-458`:
  `higherDowlingEGF_nondeg_eq`, `higherDowlingEGF_nondeg_eq_div`.
- `Dowling.tex:464-469`: `higherDowling_nondeg_shift_r`,
  `higherDowling_shift_r_erratum_counterexample`.
- `Dowling.tex:474-479`: `higherDowling_nondeg_succ_rec_rev`,
  `higherDowling_succ_r_lam_erratum_counterexample`.
- `Dowling.tex:488-492`: `rWhitney_eq_sum_stirlingSecond`,
  `higherDowling_nondeg_eq_sum_stirlingSecond`, `higherDowling_stirling_erratum_counterexample`.
- `Dowling.tex:497-501`: `rWhitney_eq_sum_piAntidiag`,
  `higherDowling_nondeg_eq_sum_completeHomogeneous`,
  `higherDowling_completeHomogeneous_erratum_counterexample`.
- `Dowling.tex:507-511`: `higherDowling_nondeg_integral_eq`,
  `higherDowling_nondeg_integral_eq_nat`, `higherDowling_nondeg_integral_erratum_counterexample`.

## Formalization Notes

- `Dowling.tex:440` prints $B_i(0, m, 0, x) \lambda^i$ instead of
  $B_i(\lambda x, 0, m, 0)$; at $(n, \lambda, x, m, r) = (2, 2, 1, 1, 1)$ the printed sum is
  $13 \ne 11 = D^{2, 1}_{1, 1}(2)$.
- `Dowling.tex:467` prints an extraneous $\lambda^{n - j}$ factor multiplying $(r - s)^{n - j}$;
  at $(n, \lambda, x, m, r, s) = (1, 2, 1, 1, 2, 1)$ the printed sum is
  $5 \ne 4 = D^{2, 1}_{1, 2}(1)$.
- `Dowling.tex:477` prints $r \lambda D^{\lambda, x}_{m, r}(n)$ instead of
  $r D^{\lambda, x}_{m, r}(n)$; at $(n, \lambda, x, m, r) = (1, 2, 1, 1, 1)$ the printed right-hand
  side is $14 \ne 11 = D^{2, 1}_{1, 1}(2)$.
- `Dowling.tex:490` prints $r^{n - i}$ instead of $r^{n - s}$ and $x^i$ instead of $(\lambda x)^i$;
  at $(n, \lambda, x, m, r) = (2, 1, 1, 1, 2)$ the printed sum gives
  $11 \ne 10 = D^{1, 1}_{1, 2}(2)$ and at $(1, 2, 1, 1, 1)$ it gives $2 \ne 3 = D^{2, 1}_{1, 1}(1)$.
- `Dowling.tex:499` omits $\lambda$, printing $x^k$ instead of $(\lambda x)^k$; at
  $(n, \lambda, x, m, r) = (1, 2, 1, 1, 1)$ the printed sum gives $2 \ne 3 = D^{2, 1}_{1, 1}(1)$.
- `Dowling.tex:507-510` states $n \ge 0$ (where $n = 0$ gives $0 \ne 1$) and prints
  $\exp(\exp(x \lambda m i \theta) / m)$ instead of
  $\exp((\lambda x / m) \exp(m e^{i\theta}))$; at $(n, \lambda, x, m, r) = (1, 1, 1, 1, 1)$ the
  printed formula evaluates to $2 / e \ne 2 = D^{1, 1}_{1, 1}(1)$.
-/

public section

namespace Papers.arxiv_2510_20684

open Finset PowerSeries

/-! ### Non-degenerate higher-order $r$-Dowling recurrences (`Dowling.tex:388-427`) -/

section Recurrences

variable {A : Type*} [CommRing A]

/-- Symmetry of `higherDowling` in the order parameter `lam` and polynomial indeterminate `x`:
$D^{x, \lambda}_{m, r}(n; \alpha) = D^{\lambda, x}_{m, r}(n; \alpha)$. -/
theorem higherDowling_comm_lam_x (lam x α m r : A) (n : ℕ) :
    higherDowling x lam α m r n = higherDowling lam x α m r n := by
  rw [higherDowling_eq_genBell, higherDowling_eq_genBell, mul_comm]

/-- Non-degenerate binomial recurrence for higher-order $r$-Dowling polynomials:
$D^{\lambda, x}_{m, r}(n + 1) = r D^{\lambda, x}_{m, r}(n) +
x \lambda \sum_{i=0}^n \binom{n}{i} m^i D^{\lambda, x}_{m, r}(n - i)$. -/
theorem higherDowling_nondeg_succ_rec (lam x m r : A) (n : ℕ) :
    higherDowling lam x 0 m r (n + 1) =
      r * higherDowling lam x 0 m r n +
        x * lam * ∑ i ∈ Finset.range (n + 1),
          (n.choose i : A) * m ^ i * higherDowling lam x 0 m r (n - i) := by
  simp only [higherDowling_eq_genBell]
  rw [genBell_nondeg_succ_rec, mul_comm x lam]

/-- Non-degenerate shift recurrence for higher-order $r$-Dowling polynomials:
$D^{\lambda, x}_{m, r}(n + 1) = r D^{\lambda, x}_{m, r}(n) +
x \lambda D^{\lambda, x}_{m, m + r}(n)$. -/
theorem higherDowling_nondeg_succ_shift (lam x m r : A) (n : ℕ) :
    higherDowling lam x 0 m r (n + 1) =
      r * higherDowling lam x 0 m r n + x * lam * higherDowling lam x 0 m (m + r) n := by
  simp only [higherDowling_eq_genBell]
  rw [genBell_nondeg_succ_shift, mul_comm x lam]

/-- Non-degenerate split recurrence for higher-order $r$-Dowling polynomials:
$D^{\lambda, x}_{m, r}(n + 1) = r D^{\lambda, x}_{m, r}(n) +
\lambda x \sum_{i=0}^n \binom{n}{i} (m + r)^i D^{\lambda, x}_{m, 0}(n - i)$. -/
theorem higherDowling_nondeg_succ_split (lam x m r : A) (n : ℕ) :
    higherDowling lam x 0 m r (n + 1) =
      r * higherDowling lam x 0 m r n +
        lam * x * ∑ i ∈ Finset.range (n + 1),
          (n.choose i : A) * (m + r) ^ i * higherDowling lam x 0 m 0 (n - i) := by
  simp only [higherDowling_eq_genBell]
  simpa only [sub_zero, degenerateDescFactorial_zero_left] using
    genBell_succ_split (lam * x) (0 : A) m r n

end Recurrences

/-! ### Multinomial expansion across $\lambda + 1$ sections (`Dowling.tex:429-436`) -/

section MultinomialExpansion

private lemma sum_piAntidiag_fin_succ {M : Type*} [AddCommMonoid M] (k n : ℕ)
    (F : (Fin (k + 2) → ℕ) → M) :
    (∑ e ∈ Finset.piAntidiag (Finset.univ : Finset (Fin (k + 2))) n, F e) =
      ∑ s ∈ Finset.range (n + 1),
        ∑ e' ∈ Finset.piAntidiag (Finset.univ : Finset (Fin (k + 1))) s,
          F (Fin.snoc e' (n - s)) := by
  symm
  rw [← Finset.sum_sigma (Finset.range (n + 1))
    (fun s ↦ Finset.piAntidiag (Finset.univ : Finset (Fin (k + 1))) s)
    (fun p ↦ F (Fin.snoc p.2 (n - p.1)))]
  refine Finset.sum_bij (fun p _ ↦ Fin.snoc p.2 (n - p.1)) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro p hp
    rcases Finset.mem_sigma.mp hp with ⟨hs, he'⟩
    have hsn : p.1 ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
    have hsum' : ∑ j : Fin (k + 1), p.2 j = p.1 := (Finset.mem_piAntidiag.mp he').1
    refine Finset.mem_piAntidiag.mpr ⟨?_, fun j _ ↦ Finset.mem_univ j⟩
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.snoc_castSucc, Fin.snoc_last, hsum']
    omega
  · intro p₁ hp₁ p₂ hp₂ h
    have he : p₁.2 = p₂.2 := funext fun j ↦ by
      have hj := congrFun h (Fin.castSucc j)
      simpa only [Fin.snoc_castSucc] using hj
    have hs₁ : ∑ j : Fin (k + 1), p₁.2 j = p₁.1 :=
      (Finset.mem_piAntidiag.mp (Finset.mem_sigma.mp hp₁).2).1
    have hs₂ : ∑ j : Fin (k + 1), p₂.2 j = p₂.1 :=
      (Finset.mem_piAntidiag.mp (Finset.mem_sigma.mp hp₂).2).1
    have hs : p₁.1 = p₂.1 := by rw [← hs₁, he, hs₂]
    exact Sigma.ext hs (heq_of_eq he)
  · intro e he
    have he_sum : ∑ j : Fin (k + 2), e j = n := (Finset.mem_piAntidiag.mp he).1
    let e' : Fin (k + 1) → ℕ := Fin.init e
    let s : ℕ := ∑ j : Fin (k + 1), e' j
    have hlast_eq : s + e (Fin.last (k + 1)) = n := by
      simpa only [s, e', Fin.init, Fin.sum_univ_castSucc] using he_sum
    have hs_mem : s ∈ Finset.range (n + 1) := Finset.mem_range.mpr (by omega)
    have he'_mem : e' ∈ Finset.piAntidiag (Finset.univ : Finset (Fin (k + 1))) s :=
      Finset.mem_piAntidiag.mpr ⟨rfl, fun j _ ↦ Finset.mem_univ j⟩
    refine ⟨⟨s, e'⟩, Finset.mem_sigma.mpr ⟨hs_mem, he'_mem⟩, ?_⟩
    have hsub : n - s = e (Fin.last (k + 1)) := by omega
    rw [hsub]
    exact Fin.snoc_init_self e

private lemma multinomial_univ_snoc (k n s : ℕ) (e' : Fin (k + 1) → ℕ)
    (hs : ∑ j : Fin (k + 1), e' j = s) (hsn : s ≤ n) :
    Nat.multinomial (Finset.univ : Finset (Fin (k + 2)))
        (Fin.snoc (α := fun _ ↦ ℕ) e' (n - s)) =
      n.choose s * Nat.multinomial (Finset.univ : Finset (Fin (k + 1))) e' := by
  have hpos : 0 < ∏ j : Fin (k + 2), Nat.factorial (Fin.snoc (α := fun _ ↦ ℕ) e' (n - s) j) :=
    Finset.prod_pos fun _ _ ↦ Nat.factorial_pos _
  apply Nat.eq_of_mul_eq_mul_left hpos
  have hsum : ∑ j : Fin (k + 2), Fin.snoc (α := fun _ ↦ ℕ) e' (n - s) j = n := by
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.snoc_castSucc, Fin.snoc_last, hs]
    omega
  rw [Nat.multinomial_spec, hsum, Fin.prod_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.snoc_last]
  have hspec' := Nat.multinomial_spec (Finset.univ : Finset (Fin (k + 1))) e'
  rw [hs] at hspec'
  have hchoose := Nat.choose_mul_factorial_mul_factorial hsn
  symm
  calc ((∏ i : Fin (k + 1), (e' i).factorial) * (n - s).factorial) *
          (n.choose s * Nat.multinomial Finset.univ e')
      = n.choose s * ((∏ i : Fin (k + 1), (e' i).factorial) *
          Nat.multinomial Finset.univ e') * (n - s).factorial := by ring
    _ = n.choose s * s.factorial * (n - s).factorial := by rw [hspec']
    _ = n.factorial := hchoose

private lemma genBell_nondeg_add_x_algebra {R : Type*} [CommRing R] [Algebra ℚ R]
    (x y m r : R) (n : ℕ) :
    genBell (x + y) 0 m r n =
      ∑ k ∈ Finset.range (n + 1),
        (n.choose k : R) * genBell x 0 m r k * genBell y 0 m 0 (n - k) := by
  have hc := congrArg (coeff n) (rDowlingEGF_add_x m r x y)
  rw [coeff_rDowlingEGF, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at hc
  simp only [coeff_rDowlingEGF, rDowling_eq_genBell, Algebra.smul_def] at hc
  have hmul := congrArg ((n.factorial : R) * ·) hc
  have hfac_inv : (n.factorial : R) * algebraMap ℚ R (n.factorial : ℚ)⁻¹ = 1 := by
    rw [← map_natCast (algebraMap ℚ R) n.factorial, ← map_mul,
      mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)), map_one]
  have hlhs : (n.factorial : R) *
      (algebraMap ℚ R (n.factorial : ℚ)⁻¹ * genBell (x + y) 0 m r n) =
      genBell (x + y) 0 m r n := by
    rw [← mul_assoc, hfac_inv, one_mul]
  rw [hlhs, Finset.mul_sum] at hmul
  rw [hmul]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hch_q : (n.factorial : ℚ) * ((k.factorial : ℚ)⁻¹ * ((n - k).factorial : ℚ)⁻¹) =
      (n.choose k : ℚ) := by
    have hnat : (n.choose k : ℚ) * (k.factorial : ℚ) * ((n - k).factorial : ℚ) =
        (n.factorial : ℚ) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkn
    have hk0 : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have hnk0 : ((n - k).factorial : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - k))
    rw [← hnat]
    field_simp
  have hch_r : (n.factorial : R) * algebraMap ℚ R (k.factorial : ℚ)⁻¹ *
      algebraMap ℚ R ((n - k).factorial : ℚ)⁻¹ = (n.choose k : R) := by
    calc (n.factorial : R) * algebraMap ℚ R (k.factorial : ℚ)⁻¹ *
            algebraMap ℚ R ((n - k).factorial : ℚ)⁻¹
        = algebraMap ℚ R ((n.factorial : ℚ) *
            ((k.factorial : ℚ)⁻¹ * ((n - k).factorial : ℚ)⁻¹)) := by
            rw [map_mul, map_mul, map_natCast, mul_assoc]
      _ = (n.choose k : R) := by rw [hch_q, map_natCast]
  calc (n.factorial : R) *
        (algebraMap ℚ R (k.factorial : ℚ)⁻¹ * genBell x 0 m r k *
          (algebraMap ℚ R ((n - k).factorial : ℚ)⁻¹ * genBell y 0 m 0 (n - k)))
      = ((n.factorial : R) * algebraMap ℚ R (k.factorial : ℚ)⁻¹ *
          algebraMap ℚ R ((n - k).factorial : ℚ)⁻¹) *
          genBell x 0 m r k * genBell y 0 m 0 (n - k) := by ring
    _ = (n.choose k : R) * genBell x 0 m r k * genBell y 0 m 0 (n - k) := by rw [hch_r]

/-- Additive convolution in $x$ for non-degenerate generalized Bell polynomials over any
commutative ring:
$B_n(x + y, 0, m, r) = \sum_{k=0}^n \binom{n}{k} B_k(x, 0, m, r) B_{n - k}(y, 0, m, 0)$. -/
theorem genBell_nondeg_add_x {A : Type*} [CommRing A] (x y m r : A) (n : ℕ) :
    genBell (x + y) 0 m r n =
      ∑ k ∈ Finset.range (n + 1),
        (n.choose k : A) * genBell x 0 m r k * genBell y 0 m 0 (n - k) := by
  let ι : MvPolynomial (Fin 4) ℤ →+* MvPolynomial (Fin 4) ℚ :=
    MvPolynomial.map (Int.castRingHom ℚ)
  have hinj : Function.Injective ι := MvPolynomial.map_injective _ Int.cast_injective
  let x₀ : MvPolynomial (Fin 4) ℤ := MvPolynomial.X 0
  let x₁ : MvPolynomial (Fin 4) ℤ := MvPolynomial.X 1
  let x₂ : MvPolynomial (Fin 4) ℤ := MvPolynomial.X 2
  let x₃ : MvPolynomial (Fin 4) ℤ := MvPolynomial.X 3
  have hQ := genBell_nondeg_add_x_algebra (ι x₀) (ι x₁) (ι x₂) (ι x₃) n
  have hZ : genBell (x₀ + x₁) 0 x₂ x₃ n =
      ∑ k ∈ Finset.range (n + 1),
        (n.choose k : MvPolynomial (Fin 4) ℤ) * genBell x₀ 0 x₂ x₃ k *
          genBell x₁ 0 x₂ 0 (n - k) := by
    apply hinj
    simpa only [map_add, map_zero, map_mul, map_sum, map_natCast, RingHom.map_genBell] using hQ
  let φ : MvPolynomial (Fin 4) ℤ →+* A := MvPolynomial.eval₂Hom (Int.castRingHom A) ![x, y, m, r]
  have hφ := congrArg φ hZ
  have h0 : φ x₀ = x := MvPolynomial.eval₂Hom_X' _ _ 0
  have h1 : φ x₁ = y := MvPolynomial.eval₂Hom_X' _ _ 1
  have h2 : φ x₂ = m := MvPolynomial.eval₂Hom_X' _ _ 2
  have h3 : φ x₃ = r := MvPolynomial.eval₂Hom_X' _ _ 3
  simpa only [map_add, map_zero, map_mul, map_sum, map_natCast, RingHom.map_genBell,
    h0, h1, h2, h3] using hφ

/-- Multinomial expansion of $D^{\lambda, x}_{m, r}(n)$ across $\lambda + 1$ sections over any
commutative ring:
$D^{\lambda, x}_{m, r}(n) = \sum_{e_0 + \dots + e_\lambda = n} \binom{n}{e_0, \dots, e_\lambda}
r^{e_0} \prod_{j=1}^\lambda B_{e_j}(x, 0, m, 0)$. -/
theorem higherDowling_nondeg_eq_sum_multinomial {A : Type*} [CommRing A] (lam : ℕ) (x m r : A)
    (n : ℕ) :
    higherDowling (lam : A) x 0 m r n =
      ∑ e ∈ Finset.piAntidiag (Finset.univ : Finset (Fin (lam + 1))) n,
        (Nat.multinomial Finset.univ e : A) * r ^ e 0 *
          ∏ j : Fin lam, genBell x 0 m 0 (e j.succ) := by
  induction lam generalizing n with
  | zero =>
    rw [Nat.cast_zero, higherDowling_eq_genBell, zero_mul, genBell_zero_x,
      degenerateDescFactorial_zero_left, Finset.piAntidiag_univ_fin_eq_antidiagonalTuple,
      Finset.Nat.antidiagonalTuple_one, Finset.sum_singleton]
    have huniv1 : (Finset.univ : Finset (Fin 1)) = {0} := by
      ext i
      simp [Fin.eq_zero i]
    rw [huniv1, Nat.multinomial_singleton, Nat.cast_one, one_mul, Finset.univ_eq_empty,
      Finset.prod_empty, mul_one]
    rfl
  | succ lam ih =>
    rw [higherDowling_eq_genBell, Nat.cast_add, Nat.cast_one, add_mul, one_mul,
      genBell_nondeg_add_x, sum_piAntidiag_fin_succ]
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    have hsn : s ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
    rw [← higherDowling_eq_genBell, ih s, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun e' he' ↦ ?_
    have hs_eq : ∑ j : Fin (lam + 1), e' j = s := (Finset.mem_piAntidiag.mp he').1
    have hmult := multinomial_univ_snoc lam n s e' hs_eq hsn
    have h0 : Fin.snoc (α := fun _ ↦ ℕ) e' (n - s) 0 = e' 0 := by
      change Fin.snoc (α := fun _ ↦ ℕ) e' (n - s) (Fin.castSucc 0) = e' 0
      exact Fin.snoc_castSucc _ _ _
    have hprod : (∏ j : Fin (lam + 1),
          genBell x 0 m 0 (Fin.snoc (α := fun _ ↦ ℕ) e' (n - s) j.succ)) =
        (∏ j : Fin lam, genBell x 0 m 0 (e' j.succ)) * genBell x 0 m 0 (n - s) := by
      rw [Fin.prod_univ_castSucc]
      congr 1
      · refine Finset.prod_congr rfl fun j _ ↦ ?_
        rw [Fin.succ_castSucc, Fin.snoc_castSucc]
      · rw [Fin.succ_last, Fin.snoc_last]
    rw [hmult, h0, hprod, Nat.cast_mul]
    ring

/-- Multinomial expansion of $D^{\lambda, x}_{m, r}(n)$ written in terms of `rDowling m 0 x`. -/
theorem higherDowling_nondeg_eq_sum_multinomial_rDowling {A : Type*} [CommRing A] (lam : ℕ)
    (x m r : A) (n : ℕ) :
    higherDowling (lam : A) x 0 m r n =
      ∑ e ∈ Finset.piAntidiag (Finset.univ : Finset (Fin (lam + 1))) n,
        (Nat.multinomial Finset.univ e : A) * r ^ e 0 *
          ∏ j : Fin lam, rDowling m 0 x (e j.succ) := by
  simp_rw [rDowling_eq_genBell]
  exact higherDowling_nondeg_eq_sum_multinomial lam x m r n

end MultinomialExpansion

/-! ### Binomial $r = 0$ reduction, $r$-Whitney sum, and formal EGF (`Dowling.tex:438-462`) -/

section BinomialAndEGF

/-- Repaired binomial reduction of $D^{\lambda, x}_{m, r}(n)$ to $B_i(\lambda x, 0, m, 0)$:
$D^{\lambda, x}_{m, r}(n) = \sum_{i=0}^n \binom{n}{i} B_i(\lambda x, 0, m, 0) r^{n - i}$. -/
theorem higherDowling_nondeg_eq_sum_genBell_zero {A : Type*} [CommRing A] (lam x m r : A)
    (n : ℕ) :
    higherDowling lam x 0 m r n =
      ∑ i ∈ Finset.range (n + 1), (n.choose i : A) * genBell (lam * x) 0 m 0 i * r ^ (n - i) := by
  rw [higherDowling_eq_genBell, genBell_nondeg_eq_sum_zero]

/-- Equivalent binomial reduction of $D^{\lambda, x}_{m, r}(n)$ in terms of
$D^{\lambda, x}_{m, 0}(i)$. -/
theorem higherDowling_nondeg_eq_sum_zero {A : Type*} [CommRing A] (lam x m r : A) (n : ℕ) :
    higherDowling lam x 0 m r n =
      ∑ i ∈ Finset.range (n + 1),
        (n.choose i : A) * higherDowling lam x 0 m 0 i * r ^ (n - i) := by
  simp_rw [higherDowling_eq_genBell]
  exact genBell_nondeg_eq_sum_zero (lam * x) m r n

/-- Counterexample to the misprinted identity $\sum_{i=0}^n \binom{n}{i} B_i(x, 0, m, 0) \lambda^i
r^{n - i}$ under the standing hypotheses $n, \lambda, r \ge 0$ and $m, x \ge 1$: at
$(n, \lambda, x, m, r) = (2, 2, 1, 1, 1)$, $D^{2, 1}_{1, 1}(2) = 11$ whereas the printed sum
evaluates to $13$. -/
theorem higherDowling_thm4_erratum_counterexample :
    higherDowling (2 : ℤ) 1 0 1 1 2 = 11 ∧
      (∑ i ∈ Finset.range 3,
        (Nat.choose 2 i : ℤ) * genBell (1 : ℤ) 0 1 0 i * (2 : ℤ) ^ i * (1 : ℤ) ^ (2 - i)) = 13 ∧
      (∑ i ∈ Finset.range 3,
        (Nat.choose 2 i : ℤ) * genBell (1 : ℤ) 0 1 0 i * (2 : ℤ) ^ i * (1 : ℤ) ^ (2 - i)) ≠
        higherDowling (2 : ℤ) 1 0 1 1 2 := by
  simp [Finset.sum_range_succ, higherDowling_nondeg_succ_shift, genBell_nondeg_succ_shift]

/-- Polynomial expansion of $D^{\lambda, x}_{m, r}(n)$ in generalized Stirling numbers
$S(n, i; 0, m, r)$:
$D^{\lambda, x}_{m, r}(n) = \sum_{i=0}^n (\lambda x)^i S(n, i; 0, m, r)$. -/
theorem higherDowling_nondeg_eq_sum_genStirling {A : Type*} [CommRing A] (lam x m r : A)
    (n : ℕ) :
    higherDowling lam x 0 m r n =
      ∑ i ∈ Finset.range (n + 1), (lam * x) ^ i * genStirling 0 m r n i :=
  higherDowling_def lam x 0 m r n

/-- Polynomial expansion of $D^{\lambda, x}_{m, r}(n)$ in $r$-Whitney numbers $W_{m, r}(n, i)$:
$D^{\lambda, x}_{m, r}(n) = \sum_{i=0}^n (\lambda x)^i W_{m, r}(n, i)$. -/
theorem higherDowling_nondeg_eq_sum_rWhitney {A : Type*} [CommRing A] (lam x m r : A) (n : ℕ) :
    higherDowling lam x 0 m r n =
      ∑ i ∈ Finset.range (n + 1), (lam * x) ^ i * rWhitney m r n i := by
  simp [higherDowling_def, rWhitney_def]

/-- Formal exponential generating function of $D^{\lambda, x}_{m, r}(n)$ over any commutative
$\mathbb{Q}$-algebra $R$:
$\sum_{n=0}^\infty D^{\lambda, x}_{m, r}(n) \frac{X^n}{n!} =
\exp\bigl(r X + \lambda x \frac{e^{m X} - 1}{m}\bigr)$. -/
theorem higherDowlingEGF_nondeg_eq {R : Type*} [CommRing R] [Algebra ℚ R] (lam x m r : R) :
    higherDowlingEGF lam x 0 m r =
      (exp R).subst (C r * X + C (lam * x) * degExpSubOneDiv 0 m) := by
  rw [higherDowlingEGF_eq_genBellEGF, ← rDowlingEGF_eq_genBellEGF, rDowlingEGF_eq_subst]

/-- Explicit division form of the formal exponential generating function of
$D^{\lambda, x}_{m, r}(n)$ over a characteristic-zero field when $m \ne 0$:
$\sum_{n=0}^\infty D^{\lambda, x}_{m, r}(n) \frac{X^n}{n!} =
\exp\bigl(r X + \frac{\lambda x}{m} (e^{m X} - 1)\bigr)$. -/
theorem higherDowlingEGF_nondeg_eq_div {K : Type*} [Field K] [CharZero K] (lam x m r : K)
    (hm : m ≠ 0) :
    higherDowlingEGF lam x 0 m r =
      (exp K).subst (C r * X + C (lam * x / m) * (rescale m (exp K) - 1)) := by
  rw [higherDowlingEGF_eq_genBellEGF, ← rDowlingEGF_eq_genBellEGF, rDowlingEGF_eq_div m r _ hm]

end BinomialAndEGF

/-! ### Gyimesi--Nyul generalizations and Stirling / symmetric expansions (`Dowling.tex:463-505`) -/

section GyimesiNyulGeneralizations

/-- Repaired distinguished-parameter shift identity for $D^{\lambda, x}_{m, r}(n)$ over any
commutative ring:
$D^{\lambda, x}_{m, r}(n) = \sum_{j=0}^n \binom{n}{j} (r - s)^{n - j} D^{\lambda, x}_{m, s}(j)$. -/
theorem higherDowling_nondeg_shift_r {A : Type*} [CommRing A] (lam x m r s : A) (n : ℕ) :
    higherDowling lam x 0 m r n =
      ∑ j ∈ Finset.range (n + 1),
        (n.choose j : A) * (r - s) ^ (n - j) * higherDowling lam x 0 m s j := by
  simp only [higherDowling_eq_genBell]
  have h := genBell_add_r (lam * x) (0 : A) m (r - s) s n
  simp only [sub_add_cancel, degenerateDescFactorial_zero_left] at h
  rw [h, ← Finset.sum_range_reflect
    (fun k ↦ (n.choose k : A) * (r - s) ^ k * genBell (lam * x) 0 m s (n - k)) (n + 1)]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have href : n + 1 - 1 - j = n - j := by omega
  rw [href, Nat.choose_symm hjn, Nat.sub_sub_self hjn]

/-- Counterexample to the misprinted $\lambda^{n - j}$ factor in
$\sum_{j=0}^n \binom{n}{j} \lambda^{n - j} (r - s)^{n - j} D^{\lambda, x}_{m, s}(j)$ under the
standing hypotheses $n, \lambda, r \ge 0$ and $m, x \ge 1$: at
$(n, \lambda, x, m, r, s) = (1, 2, 1, 1, 2, 1)$, $D^{2, 1}_{1, 2}(1) = 4$ whereas the printed sum
evaluates to $5$. -/
theorem higherDowling_shift_r_erratum_counterexample :
    higherDowling (2 : ℤ) 1 0 1 2 1 = 4 ∧
      (∑ j ∈ Finset.range 2,
        (Nat.choose 1 j : ℤ) * (2 : ℤ) ^ (1 - j) * (2 - 1 : ℤ) ^ (1 - j) *
          higherDowling (2 : ℤ) 1 0 1 1 j) = 5 ∧
      (∑ j ∈ Finset.range 2,
        (Nat.choose 1 j : ℤ) * (2 : ℤ) ^ (1 - j) * (2 - 1 : ℤ) ^ (1 - j) *
          higherDowling (2 : ℤ) 1 0 1 1 j) ≠ higherDowling (2 : ℤ) 1 0 1 2 1 := by
  simp [Finset.sum_range_succ]

/-- Repaired re-indexed binomial recurrence for $D^{\lambda, x}_{m, r}(n + 1)$ over any commutative
ring:
$D^{\lambda, x}_{m, r}(n + 1) = r D^{\lambda, x}_{m, r}(n) +
x \lambda \sum_{j=0}^n \binom{n}{j} D^{\lambda, x}_{m, r}(j) m^{n - j}$. -/
theorem higherDowling_nondeg_succ_rec_rev {A : Type*} [CommRing A] (lam x m r : A) (n : ℕ) :
    higherDowling lam x 0 m r (n + 1) =
      r * higherDowling lam x 0 m r n +
        x * lam * ∑ j ∈ Finset.range (n + 1),
          (n.choose j : A) * higherDowling lam x 0 m r j * m ^ (n - j) := by
  rw [higherDowling_nondeg_succ_rec]
  congr 2
  rw [← Finset.sum_range_reflect
    (fun i ↦ (n.choose i : A) * m ^ i * higherDowling lam x 0 m r (n - i)) (n + 1)]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have href : n + 1 - 1 - j = n - j := by omega
  rw [href, Nat.choose_symm hjn, Nat.sub_sub_self hjn]
  ring

/-- Counterexample to the misprinted $r \lambda D^{\lambda, x}_{m, r}(n)$ term in the re-indexed
recurrence under the standing hypotheses $n, \lambda, r \ge 0$ and $m, x \ge 1$: at
$(n, \lambda, x, m, r) = (1, 2, 1, 1, 1)$, $D^{2, 1}_{1, 1}(2) = 11$ whereas the printed right-hand
side evaluates to $14$. -/
theorem higherDowling_succ_r_lam_erratum_counterexample :
    higherDowling (2 : ℤ) 1 0 1 1 2 = 11 ∧
      (1 : ℤ) * 2 * higherDowling (2 : ℤ) 1 0 1 1 1 +
          1 * 2 * ∑ j ∈ Finset.range 2,
            (Nat.choose 1 j : ℤ) * higherDowling (2 : ℤ) 1 0 1 1 j * (1 : ℤ) ^ (1 - j) = 14 ∧
      (1 : ℤ) * 2 * higherDowling (2 : ℤ) 1 0 1 1 1 +
          1 * 2 * ∑ j ∈ Finset.range 2,
            (Nat.choose 1 j : ℤ) * higherDowling (2 : ℤ) 1 0 1 1 j * (1 : ℤ) ^ (1 - j) ≠
        higherDowling (2 : ℤ) 1 0 1 1 2 := by
  simp [Finset.sum_range_succ, higherDowling_nondeg_succ_shift]

/-- Zero-$r$ specialization of $r$-Whitney numbers:
$W_{m, 0}(n, k) = m^{n - k} S(n, k)$ over any commutative ring $A$. -/
theorem rWhitney_zero_r {A : Type*} [CommRing A] (m : A) (n k : ℕ) :
    rWhitney m 0 n k = m ^ (n - k) * (Nat.stirlingSecond n k : A) := by
  induction n generalizing k with
  | zero => cases k <;> simp
  | succ n ih =>
    cases k with
    | zero => simp [zero_pow (Nat.succ_ne_zero n)]
    | succ k =>
      rw [rWhitney_succ_succ, add_zero, ih k, ih (k + 1), Nat.stirlingSecond_succ_succ]
      by_cases hkn : k + 1 ≤ n
      · have hsub : n - k = n - (k + 1) + 1 := by omega
        rw [Nat.succ_sub_succ_eq_sub, hsub, pow_succ]
        push_cast
        ring
      · have hlt : n < k + 1 := by omega
        simp [Nat.succ_sub_succ_eq_sub, Nat.stirlingSecond_eq_zero_of_lt hlt]

/-- Additive shift identity in $r$ for $r$-Whitney numbers over any commutative ring $A$:
$W_{m, t + r}(n, k) = \sum_{s=0}^n \binom{n}{s} t^{n - s} W_{m, r}(s, k)$. -/
theorem rWhitney_add_r {A : Type*} [CommRing A] (m t r : A) (n k : ℕ) :
    rWhitney m (t + r) n k =
      ∑ s ∈ Finset.range (n + 1), (n.choose s : A) * t ^ (n - s) * rWhitney m r s k := by
  induction n generalizing k with
  | zero => cases k <;> simp
  | succ n ih =>
    cases k with
    | zero =>
      simp only [rWhitney_zero_right]
      rw [show t + r = r + t from add_comm t r, add_pow]
      refine Finset.sum_congr rfl fun s _ ↦ by ring
    | succ k =>
      rw [Finset.sum_range_succ']
      simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, rWhitney_zero_succ, mul_zero,
        add_zero, Nat.succ_sub_succ_eq_sub, Nat.choose_succ_succ, Nat.cast_add]
      have hsplit : (∑ s ∈ Finset.range (n + 1),
          ((n.choose s : A) + (n.choose (s + 1) : A)) * t ^ (n - s) *
            rWhitney m r (s + 1) (k + 1)) =
          (∑ s ∈ Finset.range (n + 1),
            (n.choose s : A) * t ^ (n - s) * rWhitney m r (s + 1) (k + 1)) +
          ∑ s ∈ Finset.range (n + 1),
            (n.choose (s + 1) : A) * t ^ (n - s) * rWhitney m r (s + 1) (k + 1) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun s _ ↦ by ring
      rw [hsplit]
      have hsum1 : (∑ s ∈ Finset.range (n + 1),
          (n.choose s : A) * t ^ (n - s) * rWhitney m r (s + 1) (k + 1)) =
          rWhitney m (t + r) n k +
            (((k + 1 : ℕ) : A) * m + r) * rWhitney m (t + r) n (k + 1) := by
        simp_rw [rWhitney_succ_succ]
        have hd : (∑ s ∈ Finset.range (n + 1),
            (n.choose s : A) * t ^ (n - s) *
              (rWhitney m r s k + (((k + 1 : ℕ) : A) * m + r) * rWhitney m r s (k + 1))) =
            (∑ s ∈ Finset.range (n + 1), (n.choose s : A) * t ^ (n - s) * rWhitney m r s k) +
            (((k + 1 : ℕ) : A) * m + r) *
              ∑ s ∈ Finset.range (n + 1),
                (n.choose s : A) * t ^ (n - s) * rWhitney m r s (k + 1) := by
          rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun s _ ↦ by ring
        rw [hd, ← ih k, ← ih (k + 1)]
      have hsum2 : (∑ s ∈ Finset.range (n + 1),
          (n.choose (s + 1) : A) * t ^ (n - s) * rWhitney m r (s + 1) (k + 1)) =
          t * rWhitney m (t + r) n (k + 1) := by
        rw [Finset.sum_range_succ, Nat.choose_eq_zero_of_lt (Nat.lt_succ_self n), Nat.cast_zero,
          zero_mul, zero_mul, add_zero, ih (k + 1), Finset.sum_range_succ']
        simp only [rWhitney_zero_succ, mul_zero, add_zero]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun s hs ↦ ?_
        have hsn : s + 1 ≤ n := Finset.mem_range.mp hs
        have hpow : n - s = (n - (s + 1)) + 1 := by omega
        rw [hpow, pow_succ]
        ring
      rw [hsum1, hsum2, rWhitney_succ_succ]
      ring

/-- Expansion of $r$-Whitney numbers in classical Stirling numbers of the second kind over any
commutative ring:
$W_{m, r}(n, i) = \sum_{s=i}^n \binom{n}{s} r^{n - s} m^{s - i} S(s, i)$. -/
theorem rWhitney_eq_sum_stirlingSecond {A : Type*} [CommRing A] (m r : A) (n i : ℕ) :
    rWhitney m r n i =
      ∑ s ∈ Finset.Ico i (n + 1),
        (n.choose s : A) * r ^ (n - s) * m ^ (s - i) * (Nat.stirlingSecond s i : A) := by
  by_cases hin : i ≤ n
  · have h := rWhitney_add_r m r (0 : A) n i
    rw [add_zero] at h
    simp_rw [rWhitney_zero_r] at h
    rw [h, Finset.range_eq_Ico,
      ← Finset.sum_Ico_consecutive _ (Nat.zero_le i) (Nat.le_succ_of_le hin)]
    have hlow : (∑ s ∈ Finset.Ico 0 i,
        (n.choose s : A) * r ^ (n - s) * (m ^ (s - i) * (Nat.stirlingSecond s i : A))) = 0 :=
      Finset.sum_eq_zero fun s hs ↦ by
        rw [Nat.stirlingSecond_eq_zero_of_lt (Finset.mem_Ico.mp hs).2, Nat.cast_zero, mul_zero,
          mul_zero]
    rw [hlow, zero_add]
    exact Finset.sum_congr rfl fun s _ ↦ by ring
  · have hlt : n < i := by omega
    rw [rWhitney_eq_zero_of_lt m r hlt, Finset.Ico_eq_empty (by omega), Finset.sum_empty]

/-- Repaired Stirling-number expansion of $D^{\lambda, x}_{m, r}(n)$ over any commutative ring:
$D^{\lambda, x}_{m, r}(n) = \sum_{i=0}^n \Bigl(\sum_{s=i}^n \binom{n}{s} r^{n - s} m^{s - i}
S(s, i)\Bigr) (\lambda x)^i$. -/
theorem higherDowling_nondeg_eq_sum_stirlingSecond {A : Type*} [CommRing A] (lam x m r : A)
    (n : ℕ) :
    higherDowling lam x 0 m r n =
      ∑ i ∈ Finset.range (n + 1),
        (∑ s ∈ Finset.Ico i (n + 1),
          (n.choose s : A) * r ^ (n - s) * m ^ (s - i) * (Nat.stirlingSecond s i : A)) *
          (lam * x) ^ i := by
  rw [higherDowling_nondeg_eq_sum_rWhitney]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [rWhitney_eq_sum_stirlingSecond, mul_comm]

/-- Counterexample demonstrating both misprints in the printed Stirling expansion
$\sum_{i=0}^n \bigl[\sum_{s=i}^n \binom{n}{s} r^{n - i} m^{s - i} S(s, i)\bigr] x^i$ under the
standing hypotheses $n, \lambda, r \ge 0$ and $m, x \ge 1$:
1. At $(n, \lambda, x, m, r) = (2, 1, 1, 1, 2)$ ($\lambda = 1$, isolating $r^{n - i}$ vs
   $r^{n - s}$), $D^{1, 1}_{1, 2}(2) = 10$ whereas the printed sum evaluates to $11$.
2. At $(n, \lambda, x, m, r) = (1, 2, 1, 1, 1)$ (isolating $x^i$ vs $(\lambda x)^i$),
   $D^{2, 1}_{1, 1}(1) = 3$ whereas the printed sum evaluates to $2$. -/
theorem higherDowling_stirling_erratum_counterexample :
    (higherDowling (1 : ℤ) 1 0 1 2 2 = 10 ∧
      (∑ i ∈ Finset.range 3,
        (∑ s ∈ Finset.Ico i 3,
          (Nat.choose 2 s : ℤ) * (2 : ℤ) ^ (2 - i) * (1 : ℤ) ^ (s - i) *
            (Nat.stirlingSecond s i : ℤ)) * (1 : ℤ) ^ i) = 11 ∧
      (∑ i ∈ Finset.range 3,
        (∑ s ∈ Finset.Ico i 3,
          (Nat.choose 2 s : ℤ) * (2 : ℤ) ^ (2 - i) * (1 : ℤ) ^ (s - i) *
            (Nat.stirlingSecond s i : ℤ)) * (1 : ℤ) ^ i) ≠
        higherDowling (1 : ℤ) 1 0 1 2 2) ∧
    (higherDowling (2 : ℤ) 1 0 1 1 1 = 3 ∧
      (∑ i ∈ Finset.range 2,
        (∑ s ∈ Finset.Ico i 2,
          (Nat.choose 1 s : ℤ) * (1 : ℤ) ^ (1 - i) * (1 : ℤ) ^ (s - i) *
            (Nat.stirlingSecond s i : ℤ)) * (1 : ℤ) ^ i) = 2 ∧
      (∑ i ∈ Finset.range 2,
        (∑ s ∈ Finset.Ico i 2,
          (Nat.choose 1 s : ℤ) * (1 : ℤ) ^ (1 - i) * (1 : ℤ) ^ (s - i) *
            (Nat.stirlingSecond s i : ℤ)) * (1 : ℤ) ^ i) ≠
        higherDowling (2 : ℤ) 1 0 1 1 1) := by
  simp only [higherDowling_nondeg_succ_shift, higherDowling_one]
  decide

private lemma rWhitney_add_eq_sum_piAntidiag {A : Type*} [CommRing A] (m r : A) (k d : ℕ) :
    rWhitney m r (k + d) k =
      ∑ e ∈ Finset.piAntidiag (Finset.univ : Finset (Fin (k + 1))) d,
        ∏ j : Fin (k + 1), (r + (j.1 : A) * m) ^ e j := by
  induction k generalizing d with
  | zero =>
    rw [zero_add, rWhitney_zero_right, Finset.piAntidiag_univ_fin_eq_antidiagonalTuple,
      Finset.Nat.antidiagonalTuple_one, Finset.sum_singleton, Fin.prod_univ_one]
    simp
  | succ k ihk =>
    induction d with
    | zero =>
      rw [add_zero, rWhitney_self, Finset.piAntidiag_zero, Finset.sum_singleton]
      simp
    | succ d ihd =>
      have hprod_snoc : ∀ c : ℕ, ∀ e' : Fin (k + 1) → ℕ,
          (∏ j : Fin (k + 2),
            (r + (j.1 : A) * m) ^ Fin.snoc (α := fun _ ↦ ℕ) e' c j) =
            (∏ j : Fin (k + 1), (r + (j.1 : A) * m) ^ e' j) *
              (r + ((k + 1 : ℕ) : A) * m) ^ c := fun c e' ↦ by
        rw [Fin.prod_univ_castSucc]
        simp only [Fin.val_castSucc, Fin.snoc_castSucc, Fin.val_last, Fin.snoc_last]
      rw [show (k + 1) + (d + 1) = (k + d + 1) + 1 by omega, rWhitney_succ_succ,
        show k + d + 1 = k + (d + 1) by omega, ihk (d + 1),
        show k + (d + 1) = (k + 1) + d by omega, ihd,
        sum_piAntidiag_fin_succ, sum_piAntidiag_fin_succ]
      simp_rw [hprod_snoc, ← Finset.sum_mul]
      rw [Finset.sum_range_succ _ (d + 1), Nat.sub_self, pow_zero, mul_one, add_comm]
      congr 1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun s hs ↦ ?_
      have hsd : s ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
      have hsub : d + 1 - s = (d - s) + 1 := by omega
      rw [hsub, pow_succ]
      ring

/-- Complete homogeneous symmetric polynomial expansion of $r$-Whitney numbers for $k \le n$:
$W_{m, r}(n, k) = \sum_{e_0 + \dots + e_k = n - k} \prod_{j=0}^k (r + j m)^{e_j}$. -/
theorem rWhitney_eq_sum_piAntidiag {A : Type*} [CommRing A] (m r : A) {n k : ℕ} (hkn : k ≤ n) :
    rWhitney m r n k =
      ∑ e ∈ Finset.piAntidiag (Finset.univ : Finset (Fin (k + 1))) (n - k),
        ∏ j : Fin (k + 1), (r + (j.1 : A) * m) ^ e j := by
  have h := rWhitney_add_eq_sum_piAntidiag m r k (n - k)
  rwa [Nat.add_sub_of_le hkn] at h

/-- Repaired complete homogeneous symmetric expansion of $D^{\lambda, x}_{m, r}(n)$ over any
commutative ring:
$D^{\lambda, x}_{m, r}(n) = \sum_{k=0}^n \Bigl(\sum_{e_0 + \dots + e_k = n - k}
\prod_{j=0}^k (r + j m)^{e_j}\Bigr) (\lambda x)^k$. -/
theorem higherDowling_nondeg_eq_sum_completeHomogeneous {A : Type*} [CommRing A]
    (lam x m r : A) (n : ℕ) :
    higherDowling lam x 0 m r n =
      ∑ k ∈ Finset.range (n + 1),
        (∑ e ∈ Finset.piAntidiag (Finset.univ : Finset (Fin (k + 1))) (n - k),
          ∏ j : Fin (k + 1), (r + (j.1 : A) * m) ^ e j) * (lam * x) ^ k := by
  rw [higherDowling_nondeg_eq_sum_rWhitney]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [rWhitney_eq_sum_piAntidiag m r hkn, mul_comm]

/-- Counterexample to the omitted $\lambda$ factor in the printed expansion
$\sum_{k=0}^n \bigl[\sum_{e_0 + \dots + e_k = n - k} \prod_{j=0}^k (r + j m)^{e_j}\bigr] x^k$ under
the standing hypotheses $n, \lambda, r \ge 0$ and $m, x \ge 1$: at
$(n, \lambda, x, m, r) = (1, 2, 1, 1, 1)$, $D^{2, 1}_{1, 1}(1) = 3$ whereas the printed sum
evaluates to $2$. -/
theorem higherDowling_completeHomogeneous_erratum_counterexample :
    higherDowling (2 : ℤ) 1 0 1 1 1 = 3 ∧
      (∑ k ∈ Finset.range 2,
        (∑ e ∈ Finset.piAntidiag (Finset.univ : Finset (Fin (k + 1))) (1 - k),
          ∏ j : Fin (k + 1), ((1 : ℤ) + (j.1 : ℤ) * 1) ^ e j) * (1 : ℤ) ^ k) = 2 ∧
      (∑ k ∈ Finset.range 2,
        (∑ e ∈ Finset.piAntidiag (Finset.univ : Finset (Fin (k + 1))) (1 - k),
          ∏ j : Fin (k + 1), ((1 : ℤ) + (j.1 : ℤ) * 1) ^ e j) * (1 : ℤ) ^ k) ≠
        higherDowling (2 : ℤ) 1 0 1 1 1 := by
  simp only [higherDowling_one]
  decide

end GyimesiNyulGeneralizations

/-! ### Cesàro integral representation (`Dowling.tex:507-522`) -/

section IntegralRepresentation

/-- Repaired Cesàro integral representation for non-degenerate higher-order $r$-Dowling
polynomials: for $n \ge 1$ and real $\lambda, x, r, m$ with $m \ne 0$,
$D^{\lambda, x}_{m, r}(n) = \frac{2 n!}{\pi e^{\lambda x / m}} \mathrm{Im} \int_0^\pi
\exp\bigl(\frac{\lambda x}{m} e^{m e^{i\theta}} + r e^{i\theta}\bigr) \sin(n\theta)\,d\theta$. -/
theorem higherDowling_nondeg_integral_eq (lam x m r : ℝ) {n : ℕ} (hn : 1 ≤ n) (hm : m ≠ 0) :
    higherDowling lam x 0 m r n =
      (2 * (n.factorial : ℝ) / (Real.pi * Real.exp (lam * x / m))) *
        (∫ θ in (0 : ℝ)..Real.pi,
          Complex.exp (((lam * x / m : ℝ) : ℂ) *
              Complex.exp ((m : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) +
            (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
            (Real.sin ((n : ℝ) * θ) : ℂ)).im := by
  rw [higherDowling_eq_genBell, genBell_nondeg_integral_eq (lam * x) m r hn hm]

/-- Natural-number specialization of the repaired Cesàro integral representation for
$D^{\lambda, x}_{m, r}(n)$ when $n \ge 1$ and $m \ge 1$. -/
theorem higherDowling_nondeg_integral_eq_nat (lam x m r : ℕ) {n : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) :
    higherDowling (lam : ℝ) (x : ℝ) 0 (m : ℝ) (r : ℝ) n =
      (2 * (n.factorial : ℝ) / (Real.pi * Real.exp ((lam : ℝ) * (x : ℝ) / (m : ℝ)))) *
        (∫ θ in (0 : ℝ)..Real.pi,
          Complex.exp ((((lam : ℝ) * (x : ℝ) / (m : ℝ) : ℝ) : ℂ) *
              Complex.exp ((m : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) +
            (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
            (Real.sin ((n : ℝ) * θ) : ℂ)).im :=
  higherDowling_nondeg_integral_eq (lam : ℝ) (x : ℝ) (m : ℝ) (r : ℝ) hn
    (Nat.cast_ne_zero.mpr (by omega))

/-- Counterexample demonstrating both discrepancies in the printed integral formula
$\frac{2 n!}{\pi e^{x \lambda / m}} \mathrm{Im} \int_0^\pi e^{e^{x \lambda m i \theta} / m}
e^{r e^{i\theta}} \sin(n\theta)\,d\theta$:
1. At $(n, \lambda, x, m, r) = (1, 1, 1, 1, 1)$ (all parameters $\ge 1$), the printed formula
   evaluates to $2 / e \ne 2 = D^{1, 1}_{1, 1}(1)$.
2. At $(n, \lambda, x, m, r) = (0, 1, 1, 1, 1)$ ($n = 0$ is permitted by $n \ge 0$), $\sin(0) = 0$
   forces the integral expression to vanish whereas $D^{1, 1}_{1, 1}(0) = 1$. -/
theorem higherDowling_nondeg_integral_erratum_counterexample :
    ((2 * ((1 : ℕ).factorial : ℝ) / (Real.pi * Real.exp ((1 : ℝ) * 1 / 1))) *
        (∫ θ in (0 : ℝ)..Real.pi,
          Complex.exp (Complex.exp ((1 : ℂ) * 1 * 1 * Complex.I * (θ : ℂ)) / 1) *
            Complex.exp ((1 : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
            (Real.sin ((1 : ℝ) * θ) : ℂ)).im = 2 / Real.exp 1 ∧
      higherDowling (1 : ℝ) 1 0 1 1 1 = 2 ∧
      2 / Real.exp 1 ≠ higherDowling (1 : ℝ) 1 0 1 1 1) ∧
    ((2 * ((0 : ℕ).factorial : ℝ) / (Real.pi * Real.exp ((1 : ℝ) * 1 / 1))) *
        (∫ θ in (0 : ℝ)..Real.pi,
          Complex.exp (Complex.exp ((1 : ℂ) * 1 * 1 * Complex.I * (θ : ℂ)) / 1) *
            Complex.exp ((1 : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
            (Real.sin ((0 : ℝ) * θ) : ℂ)).im = 0 ∧
      higherDowling (1 : ℝ) 1 0 1 1 0 = 1) := by
  have hd1 : higherDowling (1 : ℝ) 1 0 1 1 1 = 2 := by
    rw [higherDowling_one]
    norm_num
  have hint1 :
      (∫ θ in (0 : ℝ)..Real.pi,
        Complex.exp (Complex.exp ((1 : ℂ) * 1 * 1 * Complex.I * (θ : ℂ)) / 1) *
          Complex.exp ((1 : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
          (Real.sin ((1 : ℝ) * θ) : ℂ)) =
        ∫ θ in (0 : ℝ)..Real.pi,
          Complex.exp (((2 : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
            (Real.sin ((1 : ℕ) * θ) : ℂ) := by
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    have hexp : Complex.exp (Complex.exp ((1 : ℂ) * 1 * 1 * Complex.I * (θ : ℂ)) / 1) *
        Complex.exp ((1 : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) =
        Complex.exp (((2 : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) := by
      rw [← Complex.exp_add]
      congr 1
      simp only [one_mul, div_one, mul_comm Complex.I (θ : ℂ)]
      push_cast
      ring
    rw [hexp]
    simp
  have hval1 :
      (2 * ((1 : ℕ).factorial : ℝ) / (Real.pi * Real.exp ((1 : ℝ) * 1 / 1))) *
        (∫ θ in (0 : ℝ)..Real.pi,
          Complex.exp (Complex.exp ((1 : ℂ) * 1 * 1 * Complex.I * (θ : ℂ)) / 1) *
            Complex.exp ((1 : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
            (Real.sin ((1 : ℝ) * θ) : ℂ)).im = 2 / Real.exp 1 := by
    rw [hint1, cesaro_integral_eq (2 : ℝ) (le_refl 1)]
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    simp only [Nat.factorial_one, Nat.cast_one, mul_one, div_one, pow_one]
    field_simp
  have hne1 : 2 / Real.exp 1 ≠ higherDowling (1 : ℝ) 1 0 1 1 1 := by
    rw [hd1]
    exact (div_lt_self (by norm_num) (Real.one_lt_exp_iff.mpr one_pos)).ne
  have hval0 :
      (2 * ((0 : ℕ).factorial : ℝ) / (Real.pi * Real.exp ((1 : ℝ) * 1 / 1))) *
        (∫ θ in (0 : ℝ)..Real.pi,
          Complex.exp (Complex.exp ((1 : ℂ) * 1 * 1 * Complex.I * (θ : ℂ)) / 1) *
            Complex.exp ((1 : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
            (Real.sin ((0 : ℝ) * θ) : ℂ)).im = 0 := by
    simp
  exact ⟨⟨hval1, hd1, hne1⟩, ⟨hval0, higherDowling_zero _ _ _ _ _⟩⟩

end IntegralRepresentation

end Papers.arxiv_2510_20684
