module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Erick Ross, "Dimension sequences of modular
   forms", arXiv:2507.12340 (v1), https://arxiv.org/abs/2507.12340, DOI:
   https://doi.org/10.1007/s40993-025-00659-1. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_12340.DimensionFormulas
public import Papers.arxiv_2507_12340.PeriodicDensity

/-!
# Periodic Decompositions, Covering Equivalences, and Multiset Densities of Dimension Sequences

Formalizes the linear-plus-$12$-periodic decompositions of full-space, newspace, and sign-pattern
cusp-form dimension sequences, $2^{\omega(N)}$ slope-divisibility at squarefree levels, finite
window covering criteria (specializing Lemma 4.1), and explicit multiset density
formulas (Lemma 5.1) from Sections 4 and 5 of Erick Ross, *Dimension
sequences of modular forms* (`arXiv:2507.12340v1`, `main.tex`).

## Main declarations

- **Linear-plus-$12$-periodic decompositions and $2^{\omega(N)}$ divisibility**:
  `Papers.arxiv_2507_12340.shimuraCuspDimRat_eq_linear_add_periodic`,
  `Papers.arxiv_2507_12340.martinNewCuspDimRat_eq_linear_add_periodic`,
  `Papers.arxiv_2507_12340.fastSignPatternDimRat_eq_linear_add_periodic`,
  `Papers.arxiv_2507_12340.fastNewSignPatternDimRat_eq_linear_add_periodic`,
  `Papers.arxiv_2507_12340.two_pow_primeFactors_card_dvd_two_mul_gamma0Psi`,
  `Papers.arxiv_2507_12340.two_pow_primeFactors_card_dvd_two_mul_gamma0PsiNew`,
  `Papers.arxiv_2507_12340.fastSignPatternDimRat_eq_reduced_linear_add_periodic`,
  `Papers.arxiv_2507_12340.fastNewSignPatternDimRat_eq_reduced_linear_add_periodic`.
- **Computable finite-window covering equivalences**:
  `Papers.arxiv_2507_12340.forall_exists_finrank_cuspForm_gamma0_iff_all_any`,
  `Papers.arxiv_2507_12340.forall_exists_finrank_cuspFormsNewGamma0_iff_all_any`,
  `Papers.arxiv_2507_12340.forall_exists_finrank_cuspFormsSignPattern_iff_all_any`,
  `Papers.arxiv_2507_12340.forall_exists_finrank_cuspFormsNewSignPattern_iff_all_any`.
- **Multiset densities (Lemma 5.1)**:
  `Papers.arxiv_2507_12340.hasMultisetDensity_finrank_cuspForm_gamma0`,
  `Papers.arxiv_2507_12340.hasMultisetDensity_finrank_cuspFormsNewGamma0`,
  `Papers.arxiv_2507_12340.hasMultisetDensity_finrank_cuspFormsSignPattern`,
  `Papers.arxiv_2507_12340.hasMultisetDensity_finrank_cuspFormsNewSignPattern`.

## Source correspondence

- Lemma 5.1 and Equation (5.1)
  (`arXiv:2507.12340v1`, lines 438–462):
  `Papers.arxiv_2507_12340.hasMultisetDensity_finrank_cuspFormsSignPattern`,
  `Papers.arxiv_2507_12340.hasMultisetDensity_finrank_cuspFormsNewSignPattern`,
  `Papers.arxiv_2507_12340.hasMultisetDensity_finrank_cuspForm_gamma0`,
  `Papers.arxiv_2507_12340.hasMultisetDensity_finrank_cuspFormsNewGamma0`,
  `Papers.arxiv_2507_12340.fastSignPatternDimRat_eq_linear_add_periodic`.
-/

public section

namespace Papers.arxiv_2507_12340

open CongruenceSubgroup Matrix Matrix.SpecialLinearGroup ModularForm PaperLib.ModularForm
  UpperHalfPlane
open scoped MatrixGroups ModularForm

private lemma cuspDimCoeff2_add_twelve (k : ℕ) : cuspDimCoeff2 (k + 12) = cuspDimCoeff2 k := by
  have h : k + 12 = k + 2 + 2 + 2 + 2 + 2 + 2 := rfl
  rw [h]; simp only [cuspDimCoeff2_add_two]

private lemma cuspDimCoeff3_add_twelve (k : ℕ) : cuspDimCoeff3 (k + 12) = cuspDimCoeff3 k := by
  have h : k + 12 = k + 3 + 3 + 3 + 3 := rfl
  rw [h]; simp only [cuspDimCoeff3_add_three]

/-- Explicit $12$-periodic rational remainder for `shimuraCuspDimRat N k` ($k \ge 2$). -/
def shimuraCuspDimPeriodicRem (N k : ℕ) : ℚ :=
  -(gamma0Psi N : ℚ) / 12 - (1 / 2 : ℚ) * (gamma0CuspCount N : ℚ) +
    cuspDimCoeff2 k * (gamma0Elliptic2Count N : ℚ) +
    cuspDimCoeff3 k * (gamma0Elliptic3Count N : ℚ)

/-- Defining equation for `shimuraCuspDimPeriodicRem`. -/
theorem shimuraCuspDimPeriodicRem_def (N k : ℕ) :
    shimuraCuspDimPeriodicRem N k =
      -(gamma0Psi N : ℚ) / 12 - (1 / 2 : ℚ) * (gamma0CuspCount N : ℚ) +
        cuspDimCoeff2 k * (gamma0Elliptic2Count N : ℚ) +
        cuspDimCoeff3 k * (gamma0Elliptic3Count N : ℚ) := by
  rfl

/-- $12$-periodicity of `shimuraCuspDimPeriodicRem N k` in $k$. -/
theorem shimuraCuspDimPeriodicRem_add_twelve (N k : ℕ) :
    shimuraCuspDimPeriodicRem N (k + 12) = shimuraCuspDimPeriodicRem N k := by
  rw [shimuraCuspDimPeriodicRem_def, shimuraCuspDimPeriodicRem_def,
    cuspDimCoeff2_add_twelve, cuspDimCoeff3_add_twelve]

/-- Linear-plus-$12$-periodic decomposition of `shimuraCuspDimRat N k` for $k \ge 2$ with
$a = 2\psi(N)$ and $b = 1$. -/
theorem shimuraCuspDimRat_eq_linear_add_periodic {N k : ℕ} (hk : 2 ≤ k) :
    shimuraCuspDimRat N k =
      (((2 * gamma0Psi N : ℕ) : ℚ) / (12 * ((1 : ℕ) : ℚ))) * (k : ℚ) +
        shimuraCuspDimPeriodicRem N k := by
  rw [shimuraCuspDimRat_def, shimuraCuspDimPeriodicRem_def, ite_eq_right (by omega)]
  push_cast; ring

/-- Explicit $12$-periodic rational remainder for `martinNewCuspDimRat N k` ($k \ge 2$). -/
def martinNewCuspDimPeriodicRem (N k : ℕ) : ℚ :=
  -(gamma0PsiNew N : ℚ) / 12 - (1 / 2 : ℚ) * (gamma0CuspNew N : ℚ) +
    cuspDimCoeff2 k * (gamma0Elliptic2New N : ℚ) +
    cuspDimCoeff3 k * (gamma0Elliptic3New N : ℚ)

/-- Defining equation for `martinNewCuspDimPeriodicRem`. -/
theorem martinNewCuspDimPeriodicRem_def (N k : ℕ) :
    martinNewCuspDimPeriodicRem N k =
      -(gamma0PsiNew N : ℚ) / 12 - (1 / 2 : ℚ) * (gamma0CuspNew N : ℚ) +
        cuspDimCoeff2 k * (gamma0Elliptic2New N : ℚ) +
        cuspDimCoeff3 k * (gamma0Elliptic3New N : ℚ) := by
  rfl

/-- $12$-periodicity of `martinNewCuspDimPeriodicRem N k` in $k$. -/
theorem martinNewCuspDimPeriodicRem_add_twelve (N k : ℕ) :
    martinNewCuspDimPeriodicRem N (k + 12) = martinNewCuspDimPeriodicRem N k := by
  rw [martinNewCuspDimPeriodicRem_def, martinNewCuspDimPeriodicRem_def,
    cuspDimCoeff2_add_twelve, cuspDimCoeff3_add_twelve]

/-- Linear-plus-$12$-periodic decomposition of `martinNewCuspDimRat N k` for $k \ge 2$ with
$a = 2\psi'(N)$ and $b = 1$. -/
theorem martinNewCuspDimRat_eq_linear_add_periodic {N k : ℕ} (hk : 2 ≤ k) :
    martinNewCuspDimRat N k =
      (((2 * gamma0PsiNew N : ℕ) : ℚ) / (12 * ((1 : ℕ) : ℚ))) * (k : ℚ) +
        martinNewCuspDimPeriodicRem N k := by
  rw [martinNewCuspDimRat_def, martinNewCuspDimPeriodicRem_def, ite_eq_right (by omega)]
  push_cast; ring

/-- Explicit $12$-periodic rational remainder for `fastSignPatternDimRat N σ k` ($k \ge 2$). -/
def fastSignPatternDimPeriodicRem (N : ℕ) (σ : ℕ → ℤ) (k : ℕ) : ℚ :=
  ((2 : ℚ) ^ N.primeFactors.card)⁻¹ *
    (shimuraCuspDimPeriodicRem N k +
      ∑ d ∈ N.divisors.erase 1, (σ d : ℚ) * fastAtkinLehnerCuspTraceRat N d k)

/-- Defining equation for `fastSignPatternDimPeriodicRem`. -/
theorem fastSignPatternDimPeriodicRem_def (N : ℕ) (σ : ℕ → ℤ) (k : ℕ) :
    fastSignPatternDimPeriodicRem N σ k =
      ((2 : ℚ) ^ N.primeFactors.card)⁻¹ *
        (shimuraCuspDimPeriodicRem N k +
          ∑ d ∈ N.divisors.erase 1, (σ d : ℚ) * fastAtkinLehnerCuspTraceRat N d k) := by
  rfl

/-- $12$-periodicity of `fastSignPatternDimPeriodicRem N σ k` for $k \ge 2$. -/
theorem fastSignPatternDimPeriodicRem_add_twelve (N : ℕ) (σ : ℕ → ℤ) {k : ℕ} (hk : 2 ≤ k) :
    fastSignPatternDimPeriodicRem N σ (k + 12) = fastSignPatternDimPeriodicRem N σ k := by
  rw [fastSignPatternDimPeriodicRem_def, fastSignPatternDimPeriodicRem_def,
    shimuraCuspDimPeriodicRem_add_twelve]
  congr 2; exact Finset.sum_congr rfl fun d _ ↦ by rw [fastAtkinLehnerCuspTraceRat_add_twelve hk]

/-- Linear-plus-$12$-periodic decomposition (Equation (5.1)) of
`fastSignPatternDimRat N σ k` for $k \ge 2$ with $a = 2\psi(N)$ and $b = 2^{\omega(N)}$. -/
theorem fastSignPatternDimRat_eq_linear_add_periodic {N : ℕ} (σ : ℕ → ℤ) {k : ℕ} (hk : 2 ≤ k) :
    fastSignPatternDimRat N σ k =
      (((2 * gamma0Psi N : ℕ) : ℚ) / (12 * ((2 ^ N.primeFactors.card : ℕ) : ℚ))) * (k : ℚ) +
        fastSignPatternDimPeriodicRem N σ k := by
  rw [fastSignPatternDimRat_def, shimuraCuspDimRat_eq_linear_add_periodic hk,
    fastSignPatternDimPeriodicRem_def]
  push_cast
  have hpow : (2 : ℚ) ^ N.primeFactors.card ≠ 0 := by positivity
  field_simp [hpow]; ring

/-- Explicit $12$-periodic rational remainder for `fastNewSignPatternDimRat N σ k` ($k \ge 2$). -/
def fastNewSignPatternDimPeriodicRem (N : ℕ) (σ : ℕ → ℤ) (k : ℕ) : ℚ :=
  ((2 : ℚ) ^ N.primeFactors.card)⁻¹ *
    (martinNewCuspDimPeriodicRem N k +
      ∑ d ∈ N.divisors.erase 1, (σ d : ℚ) * fastAtkinLehnerNewTraceRat N d k)

/-- Defining equation for `fastNewSignPatternDimPeriodicRem`. -/
theorem fastNewSignPatternDimPeriodicRem_def (N : ℕ) (σ : ℕ → ℤ) (k : ℕ) :
    fastNewSignPatternDimPeriodicRem N σ k =
      ((2 : ℚ) ^ N.primeFactors.card)⁻¹ *
        (martinNewCuspDimPeriodicRem N k +
          ∑ d ∈ N.divisors.erase 1, (σ d : ℚ) * fastAtkinLehnerNewTraceRat N d k) := by
  rfl

/-- $12$-periodicity of `fastNewSignPatternDimPeriodicRem N σ k` for $k \ge 2$. -/
theorem fastNewSignPatternDimPeriodicRem_add_twelve (N : ℕ) (σ : ℕ → ℤ) {k : ℕ} (hk : 2 ≤ k) :
    fastNewSignPatternDimPeriodicRem N σ (k + 12) = fastNewSignPatternDimPeriodicRem N σ k := by
  rw [fastNewSignPatternDimPeriodicRem_def, fastNewSignPatternDimPeriodicRem_def,
    martinNewCuspDimPeriodicRem_add_twelve]
  congr 2
  exact Finset.sum_congr rfl fun d hd ↦ by
    rw [fastAtkinLehnerNewTraceRat_add_twelve (Finset.ne_of_mem_erase hd) hk]

/-- Linear-plus-$12$-periodic decomposition of `fastNewSignPatternDimRat N σ k` for $k \ge 2$
with $a = 2\psi'(N)$ and $b = 2^{\omega(N)}$. -/
theorem fastNewSignPatternDimRat_eq_linear_add_periodic {N : ℕ} (σ : ℕ → ℤ) {k : ℕ} (hk : 2 ≤ k) :
    fastNewSignPatternDimRat N σ k =
      (((2 * gamma0PsiNew N : ℕ) : ℚ) / (12 * ((2 ^ N.primeFactors.card : ℕ) : ℚ))) * (k : ℚ) +
        fastNewSignPatternDimPeriodicRem N σ k := by
  rw [fastNewSignPatternDimRat_def, martinNewCuspDimRat_eq_linear_add_periodic hk,
    fastNewSignPatternDimPeriodicRem_def]
  push_cast
  have hpow : (2 : ℚ) ^ N.primeFactors.card ≠ 0 := by positivity
  field_simp [hpow]; ring

private lemma two_pow_card_dvd_two_mul_prod {s : Finset ℕ} {f : ℕ → ℕ}
    (hf : ∀ p ∈ s, p ≠ 2 → 2 ∣ f p) :
    2 ^ s.card ∣ 2 * ∏ p ∈ s, f p := by
  by_cases h2 : 2 ∈ s
  · have hcard : s.card = (s.erase 2).card + 1 := (Finset.card_erase_add_one h2).symm
    rw [hcard, pow_succ', ← Finset.mul_prod_erase s f h2]
    refine mul_dvd_mul_left 2 (dvd_mul_of_dvd_right ?_ (f 2))
    rw [← Finset.prod_const]
    exact Finset.prod_dvd_prod_of_dvd _ _ fun p hp ↦
      hf p (Finset.mem_of_mem_erase hp) (Finset.ne_of_mem_erase hp)
  · refine dvd_mul_of_dvd_right ?_ 2
    rw [← Finset.prod_const]
    exact Finset.prod_dvd_prod_of_dvd _ _ fun p hp ↦ hf p hp (ne_of_mem_of_not_mem hp h2)

private lemma factorization_eq_one_of_mem_primeFactors {N p : ℕ} (hsq : Squarefree N)
    (hp : p ∈ N.primeFactors) : N.factorization p = 1 := by
  have hpos := (Nat.prime_of_mem_primeFactors hp).factorization_pos_of_dvd hsq.ne_zero
    (Nat.dvd_of_mem_primeFactors hp)
  have hle := (Nat.squarefree_iff_factorization_le_one hsq.ne_zero).mp hsq p
  omega

/-- For every squarefree level $N$, $2^{\omega(N)}$ divides $2\psi(N)$. -/
theorem two_pow_primeFactors_card_dvd_two_mul_gamma0Psi {N : ℕ} (hsq : Squarefree N) :
    2 ^ N.primeFactors.card ∣ 2 * gamma0Psi N := by
  rw [gamma0Psi_def, ite_eq_right hsq.ne_zero]
  refine two_pow_card_dvd_two_mul_prod fun p hp hp2 ↦ ?_
  have hp_prime := Nat.prime_of_mem_primeFactors hp
  have hodd : p % 2 = 1 := Nat.odd_iff.mp (hp_prime.odd_of_ne_two hp2)
  rw [factorization_eq_one_of_mem_primeFactors hsq hp, Nat.sub_self, pow_zero, mul_one]
  omega

/-- For every squarefree level $N$, $2^{\omega(N)}$ divides $2\psi'(N)$. -/
theorem two_pow_primeFactors_card_dvd_two_mul_gamma0PsiNew {N : ℕ} (hsq : Squarefree N) :
    2 ^ N.primeFactors.card ∣ 2 * gamma0PsiNew N := by
  rw [gamma0PsiNew_def, ite_eq_right hsq.ne_zero]
  refine two_pow_card_dvd_two_mul_prod fun p hp hp2 ↦ ?_
  have hp_prime := Nat.prime_of_mem_primeFactors hp
  have hp_ge2 : 2 ≤ p := hp_prime.two_le
  have hodd : p % 2 = 1 := Nat.odd_iff.mp (hp_prime.odd_of_ne_two hp2)
  dsimp only
  rw [factorization_eq_one_of_mem_primeFactors hsq hp, ite_eq_left rfl]
  omega

/-- Positivity of the reduced slope numerator $2\psi(N) / 2^{\omega(N)}$ for squarefree $N$. -/
theorem reduced_gamma0Psi_slope_pos {N : ℕ} (hsq : Squarefree N) :
    1 ≤ 2 * gamma0Psi N / 2 ^ N.primeFactors.card :=
  Nat.div_pos (Nat.le_of_dvd
    (by have := gamma0Psi_pos (Nat.one_le_iff_ne_zero.mpr hsq.ne_zero); omega)
    (two_pow_primeFactors_card_dvd_two_mul_gamma0Psi hsq)) (by positivity)

/-- Positivity of the reduced slope numerator $2\psi'(N) / 2^{\omega(N)}$ for squarefree $N$. -/
theorem reduced_gamma0PsiNew_slope_pos {N : ℕ} (hsq : Squarefree N) :
    1 ≤ 2 * gamma0PsiNew N / 2 ^ N.primeFactors.card :=
  Nat.div_pos (Nat.le_of_dvd
    (by have := gamma0PsiNew_pos (Nat.one_le_iff_ne_zero.mpr hsq.ne_zero); omega)
    (two_pow_primeFactors_card_dvd_two_mul_gamma0PsiNew hsq)) (by positivity)

/-- Reduced-slope ($b = 1$, $a = 2\psi(N) / 2^{\omega(N)}$) linear-plus-$12$-periodic
decomposition of `fastSignPatternDimRat N σ k` for squarefree $N$ and $k \ge 2$. -/
theorem fastSignPatternDimRat_eq_reduced_linear_add_periodic {N : ℕ} (hsq : Squarefree N)
    (σ : ℕ → ℤ) {k : ℕ} (hk : 2 ≤ k) :
    fastSignPatternDimRat N σ k =
      (((2 * gamma0Psi N / 2 ^ N.primeFactors.card : ℕ) : ℚ) / (12 * ((1 : ℕ) : ℚ))) * (k : ℚ) +
        fastSignPatternDimPeriodicRem N σ k := by
  rw [fastSignPatternDimRat_eq_linear_add_periodic σ hk,
    Nat.cast_div (two_pow_primeFactors_card_dvd_two_mul_gamma0Psi hsq) (by positivity),
    Nat.cast_one, mul_one, div_div, mul_comm ((2 ^ N.primeFactors.card : ℕ) : ℚ) 12]

/-- Reduced-slope ($b = 1$, $a = 2\psi'(N) / 2^{\omega(N)}$) linear-plus-$12$-periodic
decomposition of `fastNewSignPatternDimRat N σ k` for squarefree $N$ and $k \ge 2$. -/
theorem fastNewSignPatternDimRat_eq_reduced_linear_add_periodic {N : ℕ} (hsq : Squarefree N)
    (σ : ℕ → ℤ) {k : ℕ} (hk : 2 ≤ k) :
    fastNewSignPatternDimRat N σ k =
      (((2 * gamma0PsiNew N / 2 ^ N.primeFactors.card : ℕ) : ℚ) / (12 * ((1 : ℕ) : ℚ))) * (k : ℚ) +
        fastNewSignPatternDimPeriodicRem N σ k := by
  rw [fastNewSignPatternDimRat_eq_linear_add_periodic σ hk,
    Nat.cast_div (two_pow_primeFactors_card_dvd_two_mul_gamma0PsiNew hsq) (by positivity),
    Nat.cast_one, mul_one, div_div, mul_comm ((2 ^ N.primeFactors.card : ℕ) : ℚ) 12]

private lemma forall_exists_congr_ici_one {α β : ℕ → ℕ} (h : ∀ k ≥ 1, α k = β k) :
    (∀ n : ℕ, ∃ k : ℕ, 1 ≤ k ∧ α k = n) ↔ ∀ n : ℕ, ∃ k ≥ 1, β k = n :=
  forall_congr' fun _ ↦ exists_congr fun k ↦ and_congr_right fun hk ↦ by rw [h k hk]

/-- Computable finite-window covering equivalence (Lemma 4.1 with $b = 1$,
$a = 2\psi(N)$) for $\{\dim_{\mathbb{C}} S_{2k}(\Gamma_0(N))\}_{k \ge 1}$ ($N \ge 1$). -/
theorem forall_exists_finrank_cuspForm_gamma0_iff_all_any {N : ℕ} (hN : 1 ≤ N) :
    (∀ n : ℕ, ∃ k : ℕ, 1 ≤ k ∧
      Module.finrank ℂ (CuspForm ((Gamma0 N).map (mapGL ℝ)) (2 * (k : ℤ))) = n) ↔
      ((List.range (2 * (2 * gamma0Psi N))).all fun n ↦
        (List.range' 1 25).any fun k ↦ cuspDimNat N k == n) = true :=
  (forall_exists_congr_ici_one fun _ hk ↦ finrank_cuspForm_gamma0_eq_cuspDimNat hN hk).trans <|
    forall_exists_eq_iff_all_any_of_linear_add_periodic_rat
      (by have := gamma0Psi_pos hN; omega) le_rfl
      (fun k _ ↦ shimuraCuspDimPeriodicRem_add_twelve N k)
      (fun _ hk ↦ (cuspDimNat_cast_rat hN (by omega)).trans
        (shimuraCuspDimRat_eq_linear_add_periodic hk))

/-- Computable finite-window covering equivalence (Lemma 4.1 with $b = 1$,
$a = 2\psi'(N)$) for $\{\dim_{\mathbb{C}} S_{2k}^{\mathrm{new}}(\Gamma_0(N))\}_{k \ge 1}$
($N \ge 1$). -/
theorem forall_exists_finrank_cuspFormsNewGamma0_iff_all_any {N : ℕ} (hN : 1 ≤ N) :
    (∀ n : ℕ, ∃ k : ℕ, 1 ≤ k ∧
      Module.finrank ℂ (cuspFormsNewGamma0 N (2 * (k : ℤ))) = n) ↔
      ((List.range (2 * (2 * gamma0PsiNew N))).all fun n ↦
        (List.range' 1 25).any fun k ↦ newCuspDimNat N k == n) = true :=
  (forall_exists_congr_ici_one fun _ hk ↦ finrank_cuspFormsNewGamma0_eq_newCuspDimNat hN hk).trans
    <| forall_exists_eq_iff_all_any_of_linear_add_periodic_rat
      (by have := gamma0PsiNew_pos hN; omega) le_rfl
      (fun k _ ↦ martinNewCuspDimPeriodicRem_add_twelve N k)
      (fun _ hk ↦ (newCuspDimNat_cast_rat hN (by omega)).trans
        (martinNewCuspDimRat_eq_linear_add_periodic hk))

/-- Computable finite-window covering equivalence (Lemma 4.1 with reduced slope
$b = 1$, $a = 2\psi(N) / 2^{\omega(N)}$) for
$\{\dim_{\mathbb{C}} S_{2k}^\sigma(\Gamma_0(N))\}_{k \ge 1}$ ($N$ squarefree). -/
theorem forall_exists_finrank_cuspFormsSignPattern_iff_all_any {N : ℕ} (hsq : Squarefree N)
    (σ : AtkinLehnerSignPattern N) :
    (∀ n : ℕ, ∃ k : ℕ, 1 ≤ k ∧
      Module.finrank ℂ (cuspFormsSignPattern hsq σ (2 * (k : ℤ))) = n) ↔
      ((List.range (2 * (2 * gamma0Psi N / 2 ^ N.primeFactors.card))).all fun n ↦
        (List.range' 1 25).any fun k ↦ fastSignPatternDimNat N σ k == n) = true := by
  refine (forall_exists_congr_ici_one fun _ hk ↦
    finrank_cuspFormsSignPattern_eq_fastSignPatternDimNat hsq σ hk).trans
    (forall_exists_eq_iff_all_any_of_linear_add_periodic_rat
      (reduced_gamma0Psi_slope_pos hsq) le_rfl
      (fun _ hk ↦ fastSignPatternDimPeriodicRem_add_twelve N σ hk) fun _ hk ↦ ?_)
  rw [← finrank_cuspFormsSignPattern_eq_fastSignPatternDimNat hsq σ (by omega),
    finrank_cuspFormsSignPattern_eq_fastSignPatternDimRat hsq σ (by omega),
    fastSignPatternDimRat_eq_reduced_linear_add_periodic hsq σ hk]

/-- Computable finite-window covering equivalence (Lemma 4.1 with reduced slope
$b = 1$, $a = 2\psi'(N) / 2^{\omega(N)}$) for
$\{\dim_{\mathbb{C}} S_{2k}^{\mathrm{new}, \sigma}(\Gamma_0(N))\}_{k \ge 1}$ ($N$ squarefree). -/
theorem forall_exists_finrank_cuspFormsNewSignPattern_iff_all_any {N : ℕ} (hsq : Squarefree N)
    (σ : AtkinLehnerSignPattern N) :
    (∀ n : ℕ, ∃ k : ℕ, 1 ≤ k ∧
      Module.finrank ℂ (cuspFormsNewSignPattern hsq σ (2 * (k : ℤ))) = n) ↔
      ((List.range (2 * (2 * gamma0PsiNew N / 2 ^ N.primeFactors.card))).all fun n ↦
        (List.range' 1 25).any fun k ↦ fastNewSignPatternDimNat N σ k == n) = true := by
  refine (forall_exists_congr_ici_one fun _ hk ↦
    finrank_cuspFormsNewSignPattern_eq_fastNewSignPatternDimNat hsq σ hk).trans
    (forall_exists_eq_iff_all_any_of_linear_add_periodic_rat
      (reduced_gamma0PsiNew_slope_pos hsq) le_rfl
      (fun _ hk ↦ fastNewSignPatternDimPeriodicRem_add_twelve N σ hk) fun _ hk ↦ ?_)
  rw [← finrank_cuspFormsNewSignPattern_eq_fastNewSignPatternDimNat hsq σ (by omega),
    finrank_cuspFormsNewSignPattern_eq_fastNewSignPatternDimRat hsq σ (by omega),
    fastNewSignPatternDimRat_eq_reduced_linear_add_periodic hsq σ hk]

private lemma twelve_mul_div_two_mul_eq (b a : ℕ) :
    ((12 * (b : ℝ)) / ((2 * a : ℕ) : ℝ)) = (6 * (b : ℝ)) / (a : ℝ) := by
  push_cast
  rw [show (12 : ℝ) * (b : ℝ) = 2 * (6 * (b : ℝ)) by ring, mul_div_mul_left _ _ two_ne_zero]

/-- Multiset density of $\{\dim_{\mathbb{C}} S_{2k}(\Gamma_0(N))\}_{k \ge 1}$ ($N \ge 1$):
$\rho = 6 / \psi(N)$. -/
theorem hasMultisetDensity_finrank_cuspForm_gamma0 {N : ℕ} (hN : 1 ≤ N) :
    HasMultisetDensity
      (fun k ↦ Module.finrank ℂ (CuspForm ((Gamma0 N).map (mapGL ℝ)) (2 * (k : ℤ))))
      (6 / (gamma0Psi N : ℝ)) := by
  have hd := hasMultisetDensity_of_linear_add_periodic_rat
    (by have := gamma0Psi_pos hN; omega) (b := 1) le_rfl
    (fun k _ ↦ shimuraCuspDimPeriodicRem_add_twelve N k) fun _ hk ↦
      (finrank_cuspForm_gamma0_rat_eq_shimuraCuspDimRat hN (by omega)).trans
        (shimuraCuspDimRat_eq_linear_add_periodic hk)
  have heq : ((12 * ((1 : ℕ) : ℝ)) / ((2 * gamma0Psi N : ℕ) : ℝ)) = 6 / (gamma0Psi N : ℝ) := by
    simpa using twelve_mul_div_two_mul_eq 1 (gamma0Psi N)
  exact heq ▸ hd

/-- Multiset density of $\{\dim_{\mathbb{C}} S_{2k}^{\mathrm{new}}(\Gamma_0(N))\}_{k \ge 1}$
($N \ge 1$): $\rho = 6 / \psi'(N)$. -/
theorem hasMultisetDensity_finrank_cuspFormsNewGamma0 {N : ℕ} (hN : 1 ≤ N) :
    HasMultisetDensity
      (fun k ↦ Module.finrank ℂ (cuspFormsNewGamma0 N (2 * (k : ℤ))))
      (6 / (gamma0PsiNew N : ℝ)) := by
  have hd := hasMultisetDensity_of_linear_add_periodic_rat
    (by have := gamma0PsiNew_pos hN; omega) (b := 1) le_rfl
    (fun k _ ↦ martinNewCuspDimPeriodicRem_add_twelve N k) fun _ hk ↦
      (finrank_cuspFormsNewGamma0_eq_martinNewCuspDimRat hN (by omega)).trans
        (martinNewCuspDimRat_eq_linear_add_periodic hk)
  have heq : ((12 * ((1 : ℕ) : ℝ)) / ((2 * gamma0PsiNew N : ℕ) : ℝ)) =
      6 / (gamma0PsiNew N : ℝ) := by
    simpa using twelve_mul_div_two_mul_eq 1 (gamma0PsiNew N)
  exact heq ▸ hd

/-- Multiset density of the sign-pattern dimension sequence (Lemma 5.1):
for squarefree $N$ and sign pattern $\sigma$,
$\rho(\{\dim_{\mathbb{C}} S_{2k}^\sigma(\Gamma_0(N))\}_{k \ge 1}) =
6 \cdot 2^{\omega(N)} / \psi(N)$. -/
theorem hasMultisetDensity_finrank_cuspFormsSignPattern {N : ℕ} (hsq : Squarefree N)
    (σ : AtkinLehnerSignPattern N) :
    HasMultisetDensity
      (fun k ↦ Module.finrank ℂ (cuspFormsSignPattern hsq σ (2 * (k : ℤ))))
      ((6 * (2 : ℝ) ^ N.primeFactors.card) / (gamma0Psi N : ℝ)) := by
  have hN1 : 1 ≤ N := Nat.one_le_iff_ne_zero.mpr hsq.ne_zero
  have hd := hasMultisetDensity_of_linear_add_periodic_rat
    (by have := gamma0Psi_pos hN1; omega) (b := 2 ^ N.primeFactors.card) Nat.one_le_two_pow
    (fun _ hk ↦ fastSignPatternDimPeriodicRem_add_twelve N σ hk) fun _ hk ↦
      (finrank_cuspFormsSignPattern_eq_fastSignPatternDimRat hsq σ (by omega)).trans
        (fastSignPatternDimRat_eq_linear_add_periodic σ hk)
  have heq : ((12 * ((2 ^ N.primeFactors.card : ℕ) : ℝ)) / ((2 * gamma0Psi N : ℕ) : ℝ)) =
      (6 * (2 : ℝ) ^ N.primeFactors.card) / (gamma0Psi N : ℝ) := by
    simpa using twelve_mul_div_two_mul_eq (2 ^ N.primeFactors.card) (gamma0Psi N)
  exact heq ▸ hd

/-- Multiset density of the newspace sign-pattern dimension sequence
(Lemma 5.1): for squarefree $N$ and sign pattern $\sigma$,
$\rho(\{\dim_{\mathbb{C}} S_{2k}^{\mathrm{new}, \sigma}(\Gamma_0(N))\}_{k \ge 1}) =
6 \cdot 2^{\omega(N)} / \psi'(N)$. -/
theorem hasMultisetDensity_finrank_cuspFormsNewSignPattern {N : ℕ} (hsq : Squarefree N)
    (σ : AtkinLehnerSignPattern N) :
    HasMultisetDensity
      (fun k ↦ Module.finrank ℂ (cuspFormsNewSignPattern hsq σ (2 * (k : ℤ))))
      ((6 * (2 : ℝ) ^ N.primeFactors.card) / (gamma0PsiNew N : ℝ)) := by
  have hN1 : 1 ≤ N := Nat.one_le_iff_ne_zero.mpr hsq.ne_zero
  have hd := hasMultisetDensity_of_linear_add_periodic_rat
    (by have := gamma0PsiNew_pos hN1; omega) (b := 2 ^ N.primeFactors.card) Nat.one_le_two_pow
    (fun _ hk ↦ fastNewSignPatternDimPeriodicRem_add_twelve N σ hk) fun _ hk ↦
      (finrank_cuspFormsNewSignPattern_eq_fastNewSignPatternDimRat hsq σ (by omega)).trans
        (fastNewSignPatternDimRat_eq_linear_add_periodic σ hk)
  have heq : ((12 * ((2 ^ N.primeFactors.card : ℕ) : ℝ)) / ((2 * gamma0PsiNew N : ℕ) : ℝ)) =
      (6 * (2 : ℝ) ^ N.primeFactors.card) / (gamma0PsiNew N : ℝ) := by
    simpa using twelve_mul_div_two_mul_eq (2 ^ N.primeFactors.card) (gamma0PsiNew N)
  exact heq ▸ hd

end Papers.arxiv_2507_12340
