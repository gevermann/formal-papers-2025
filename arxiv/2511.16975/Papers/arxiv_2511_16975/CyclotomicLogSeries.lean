module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hartosh Singh Bal, "Constancy of an
   Infinite Cyclotomic Product via Ramanujan Sums", arXiv:2511.16975 (v2),
   https://arxiv.org/abs/2511.16975v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.ArithmeticFunction.RamanujanSum
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import Mathlib.Topology.Defs.Filter

import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Data.Nat.Totient
import Mathlib.RingTheory.RootsOfUnity.Basic

/-!
# Reciprocal Cyclotomic Polynomials, Logarithmic Series, and Infinite Cyclotomic Products

This module establishes the foundational complex-analytic and algebraic identities for the
reciprocal cyclotomic polynomials
$$\hat{\Phi}_n(z) := \prod_{\substack{1 \le k \le n \\ \gcd(k, n) = 1}} (1 - z e^{2\pi i k / n})$$
and the infinite cyclotomic product
$$P(z) = -\prod_{n=1}^{\infty} \Phi_n(z)^{-1/n}$$
on the open unit disk $|z| < 1$.

## Main declarations

- `Papers.arxiv_2511_16975.phiHat`, `phiHat_def`, `phiHat_zero`, `phiHat_one`,
  `phiHat_ofReal_pos`: the reciprocal cyclotomic polynomial $\hat{\Phi}_n(z)$ and its evaluations.
- `Papers.arxiv_2511_16975.cyclotomic_eval_eq_prod_sub_exp`,
  `Papers.arxiv_2511_16975.cyclotomic_eval_one_eq_neg_phiHat`,
  `Papers.arxiv_2511_16975.cyclotomic_eval_eq_phiHat_of_two_le`: evaluation of
  `Polynomial.cyclotomic n ℂ` at $z \in \mathbb{C}$, showing $\Phi_1(z) = -\hat{\Phi}_1(z)$ and
  $\Phi_n(z) = \hat{\Phi}_n(z)$ for all $n \ge 2$.
- `Papers.arxiv_2511_16975.logPhiHat`, `logPhiHat_def`, `logPhiHat_zero`, `exp_logPhiHat`,
  `logPhiHat_one`, `logPhiHat_ofReal_eq_log`, `logPhiHat_ofReal_eq_log_cyclotomic`,
  `hasSum_ramanujanSum_div_mul_pow`, `exp_neg_tsum_ramanujanSum_div_mul_pow`: canonical holomorphic
  logarithm $\log \hat{\Phi}_n(z) = -\sum_{m \ge 1} \frac{c_n(m)}{m} z^m$ on $|z| < 1$.
- `Papers.arxiv_2511_16975.phiHatRpow`, `phiHatRpow_eq_exp_mul_logPhiHat`,
  `cyclotomicProductTerm`, `cyclotomicPartialProduct`, `cyclotomicProduct`: canonical holomorphic
  branch powers $\hat{\Phi}_n(z)^{-\alpha}$, partial products $P_N(z)$, and ordered infinite
  product $P(z) = \lim_{N \to \infty} P_N(z)$.

## Source correspondence

- `arxivupdate__1_.tex` (`arXiv:2511.16975v2`):
  - Section 1 (`\label{thm:main}`, lines 84–90): `cyclotomicProductTerm`, `cyclotomicProduct`.
  - Section 2 (definition of $\hat{\Phi}_n$, root-pairing identity, and logarithmic expansion,
    lines 100–178): `phiHat`, `cyclotomic_eval_eq_prod_sub_exp`,
    `cyclotomic_eval_one_eq_neg_phiHat`, `cyclotomic_eval_eq_phiHat_of_two_le`,
    `hasSum_ramanujanSum_div_mul_pow`, `exp_neg_tsum_ramanujanSum_div_mul_pow`, `phiHatRpow`.
  - Section 2, Remark 2.1 (partial products $P_N(z)$, lines 217–230): `cyclotomicPartialProduct`.

## Formalization notes

None.
-/

public section

open Finset Filter Complex Polynomial
open scoped ArithmeticFunction Topology

namespace Papers.arxiv_2511_16975

/-! ### Primitive roots and reciprocal cyclotomic polynomials -/

/-- The primitive `n`-th root of unity `exp(2πi / n)` in `ℂ`. -/
noncomputable def primRootExp (n : ℕ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I / (n : ℂ))

/-- Multiplicative order characterization of `primRootExp n` for `n ≥ 1`. -/
theorem isPrimitiveRoot_primRootExp {n : ℕ} (hn : 1 ≤ n) :
    IsPrimitiveRoot (primRootExp n) n := by
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [IsPrimitiveRoot.iff_def]
  refine ⟨?_, fun l hl ↦ ?_⟩
  · simp only [primRootExp, ← Complex.exp_nat_mul]
    have harg : (n : ℂ) * (2 * Real.pi * Complex.I / (n : ℂ)) =
        (1 : ℤ) * (2 * Real.pi * Complex.I) := by
      field_simp [hn0]; simp
    rw [harg, Complex.exp_int_mul_two_pi_mul_I]
  · simp only [primRootExp, ← Complex.exp_nat_mul, Complex.exp_eq_one_iff] at hl
    obtain ⟨q, hq⟩ := hl
    have h2pi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
      simp [Real.pi_ne_zero, Complex.I_ne_zero]
    have hln : (l : ℂ) = (q : ℂ) * (n : ℂ) := by
      have h1 : (2 * Real.pi * Complex.I) * ((l : ℂ) / (n : ℂ)) =
          (2 * Real.pi * Complex.I) * (q : ℂ) := by
        calc (2 * Real.pi * Complex.I) * ((l : ℂ) / (n : ℂ))
            = (l : ℂ) * (2 * Real.pi * Complex.I / (n : ℂ)) := by ring
          _ = (q : ℂ) * (2 * Real.pi * Complex.I) := hq
          _ = (2 * Real.pi * Complex.I) * (q : ℂ) := by ring
      exact (div_eq_iff hn0).mp (mul_left_cancel₀ h2pi h1)
    have hlnZ : (l : ℤ) = q * (n : ℤ) := by exact_mod_cast hln
    exact Int.natCast_dvd_natCast.mp ⟨q, by linarith⟩

/-- The `k`-th power of `primRootExp n` equals `exp(2πi k / n)`. -/
theorem primRootExp_pow (n k : ℕ) :
    primRootExp n ^ k = Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / (n : ℂ)) := by
  simp only [primRootExp, ← Complex.exp_nat_mul]
  congr 1
  ring

/-- The finset of primitive residues `{1 ≤ k ≤ n | gcd(k, n) = 1}` has cardinality `φ(n)`. -/
theorem card_coprime_Icc {n : ℕ} (hn : 1 ≤ n) :
    ((Finset.Icc 1 n).filter (fun k ↦ Nat.Coprime k n)).card = Nat.totient n := by
  rcases eq_or_lt_of_le hn with rfl | hn2
  · decide
  · have hset : (Finset.Icc 1 n).filter (fun k ↦ Nat.Coprime k n) =
        (Finset.range n).filter (fun k ↦ Nat.Coprime k n) := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_range]
      constructor
      · rintro ⟨⟨hk1, hkn⟩, hcop⟩
        rcases eq_or_lt_of_le hkn with rfl | hlt
        · rw [Nat.coprime_self] at hcop; omega
        · exact ⟨hlt, hcop⟩
      · rintro ⟨hkn, hcop⟩
        rcases Nat.eq_zero_or_pos k with rfl | hkpos
        · rw [Nat.coprime_zero_left] at hcop; omega
        · exact ⟨⟨hkpos, by omega⟩, hcop⟩
    rw [hset, Nat.totient_eq_card_coprime]
    congr 1
    ext k
    simp [Nat.coprime_comm]

private theorem primRootExp_pow_injOn {n : ℕ} (hn : 1 ≤ n) :
    Set.InjOn (fun k : ℕ ↦ primRootExp n ^ k)
      ((Finset.Icc 1 n).filter (fun k ↦ Nat.Coprime k n)) := by
  have hζ := isPrimitiveRoot_primRootExp hn
  have hζne : primRootExp n ≠ 0 := hζ.ne_zero (by omega)
  suffices hle : ∀ k₁ ∈ (Finset.Icc 1 n).filter (fun k ↦ Nat.Coprime k n),
      ∀ k₂ ∈ (Finset.Icc 1 n).filter (fun k ↦ Nat.Coprime k n),
        k₁ ≤ k₂ → primRootExp n ^ k₁ = primRootExp n ^ k₂ → k₁ = k₂ by
    intro k₁ hk₁ k₂ hk₂ heq
    rcases le_total k₁ k₂ with h12 | h21
    · exact hle k₁ hk₁ k₂ hk₂ h12 heq
    · exact (hle k₂ hk₂ k₁ hk₁ h21 heq.symm).symm
  intro k₁ hk₁ k₂ hk₂ h12 heq
  rw [Finset.mem_filter, Finset.mem_Icc] at hk₁ hk₂
  have hdiff : primRootExp n ^ (k₂ - k₁) = 1 := by
    apply mul_left_cancel₀ (pow_ne_zero k₁ hζne)
    rw [← pow_add, Nat.add_sub_of_le h12, ← heq, mul_one]
  have hdvd : n ∣ k₂ - k₁ := hζ.dvd_of_pow_eq_one (k₂ - k₁) hdiff
  have hlt : k₂ - k₁ < n := by omega
  have h0 : k₂ - k₁ = 0 := Nat.eq_zero_of_dvd_of_lt hdvd hlt
  omega

/-- Bijection between `{1 ≤ k ≤ n | gcd(k, n) = 1}` and `primitiveRoots n ℂ` for `n ≥ 1`. -/
theorem primitiveRoots_eq_image_coprime_Icc {n : ℕ} (hn : 1 ≤ n) :
    primitiveRoots n ℂ =
      ((Finset.Icc 1 n).filter (fun k ↦ Nat.Coprime k n)).image (fun k ↦ primRootExp n ^ k) := by
  have hζ := isPrimitiveRoot_primRootExp hn
  have hn0 : 0 < n := by omega
  have hsub :
      ((Finset.Icc 1 n).filter (fun k ↦ Nat.Coprime k n)).image (fun k ↦ primRootExp n ^ k) ⊆
        primitiveRoots n ℂ := by
    intro w hw
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hw
    rw [mem_primitiveRoots hn0]
    exact hζ.pow_of_coprime k (Finset.mem_filter.mp hk).2
  refine (Finset.eq_of_subset_of_card_le hsub ?_).symm
  rw [Finset.card_image_of_injOn (primRootExp_pow_injOn hn), card_coprime_Icc hn,
    hζ.card_primitiveRoots]

/-- Evaluation of the `n`-th cyclotomic polynomial as a product over primitive roots of unity
for `n ≥ 1`. -/
theorem cyclotomic_eval_eq_prod_sub_exp {n : ℕ} (hn : 1 ≤ n) (z : ℂ) :
    (Polynomial.cyclotomic n ℂ).eval z =
      ∏ k ∈ (Finset.Icc 1 n).filter (fun k ↦ Nat.Coprime k n),
        (z - Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / (n : ℂ))) := by
  have hζ := isPrimitiveRoot_primRootExp hn
  rw [Polynomial.cyclotomic_eq_prod_X_sub_primitiveRoots hζ, Polynomial.eval_prod,
    primitiveRoots_eq_image_coprime_Icc hn, Finset.prod_image (primRootExp_pow_injOn hn)]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  simp [primRootExp_pow]

/-- The reciprocal cyclotomic polynomial
`Φ̂_n(z) := ∏_{1 ≤ k ≤ n, gcd(k, n) = 1} (1 - z e^{2πi k / n})`. -/
noncomputable def phiHat (n : ℕ) (z : ℂ) : ℂ :=
  ∏ k ∈ (Finset.Icc 1 n).filter (fun k ↦ Nat.Coprime k n),
    (1 - z * Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / (n : ℂ)))

/-- Definitional formula for `phiHat`. -/
theorem phiHat_def (n : ℕ) (z : ℂ) :
    phiHat n z =
      ∏ k ∈ (Finset.Icc 1 n).filter (fun k ↦ Nat.Coprime k n),
        (1 - z * Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / (n : ℂ))) := by rfl

/-- At `z = 0`, `Φ̂_n(0) = 1` for every `n : ℕ`. -/
@[simp, grind =] theorem phiHat_zero (n : ℕ) : phiHat n 0 = 1 := by
  simp [phiHat]

/-- For `n = 1`, `Φ̂_1(z) = 1 - z`. -/
@[simp, grind =] theorem phiHat_one (z : ℂ) : phiHat 1 z = 1 - z := by
  simp [phiHat]

/-- For `n = 2`, `Φ̂_2(z) = 1 + z`. -/
@[simp, grind =] theorem phiHat_two (z : ℂ) : phiHat 2 z = 1 + z := by
  have hfilt : (Finset.Icc 1 2).filter (fun k ↦ Nat.Coprime k 2) = {1} := by decide
  rw [phiHat_def, hfilt, Finset.prod_singleton]
  have hexp : Complex.exp (2 * Real.pi * Complex.I * ((1 : ℕ) : ℂ) / ((2 : ℕ) : ℂ)) = -1 := by
    have harg : 2 * Real.pi * Complex.I * ((1 : ℕ) : ℂ) / ((2 : ℕ) : ℂ) =
        Real.pi * Complex.I := by
      push_cast; ring
    rw [harg, Complex.exp_pi_mul_I]
  rw [hexp]
  ring

/-- For `n = 1`, `Φ_1(z) = z - 1 = -Φ̂_1(z)`. -/
theorem cyclotomic_eval_one_eq_neg_phiHat (z : ℂ) :
    (Polynomial.cyclotomic 1 ℂ).eval z = -phiHat 1 z := by
  simp only [Polynomial.cyclotomic_one, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_one,
    phiHat_one]
  ring

private theorem neg_primRootExp_pow_eq {n k : ℕ} (hn : 1 ≤ n) (hk : k ≤ n) :
    primRootExp n ^ (n - k) = (primRootExp n ^ k)⁻¹ := by
  have hζ := isPrimitiveRoot_primRootExp hn
  have hne : primRootExp n ≠ 0 := hζ.ne_zero (by omega)
  apply mul_left_cancel₀ (pow_ne_zero k hne)
  rw [← pow_add, Nat.add_sub_of_le hk, hζ.pow_eq_one, mul_inv_cancel₀ (pow_ne_zero k hne)]

/-- For every `n ≥ 2`, `Φ_n(z) = Φ̂_n(z)`. -/
theorem cyclotomic_eval_eq_phiHat_of_two_le {n : ℕ} (hn : 2 ≤ n) (z : ℂ) :
    (Polynomial.cyclotomic n ℂ).eval z = phiHat n z := by
  rcases eq_or_lt_of_le hn with rfl | hn3
  · simp only [Polynomial.cyclotomic_two, Polynomial.eval_add, Polynomial.eval_X,
      Polynomial.eval_one, phiHat_two]
    ring
  · have hn1 : 1 ≤ n := by omega
    have hζ := isPrimitiveRoot_primRootExp hn1
    have hζne : primRootExp n ≠ 0 := hζ.ne_zero (by omega)
    let S := (Finset.Icc 1 n).filter (fun k ↦ Nat.Coprime k n)
    have hbij_inv : ∀ k ∈ S, n - k ∈ S := by
      intro k hk
      rw [Finset.mem_filter, Finset.mem_Icc] at hk ⊢
      rcases eq_or_lt_of_le hk.1.2 with rfl | hklt
      · rw [Nat.coprime_self] at hk; omega
      · refine ⟨⟨by omega, by omega⟩, ?_⟩
        exact (Nat.coprime_self_sub_left hk.1.2).mpr hk.2
    have hpair : (∏ k ∈ S, primRootExp n ^ k) ^ 2 = 1 := by
      have hself : ∏ k ∈ S, primRootExp n ^ k = ∏ k ∈ S, primRootExp n ^ (n - k) := by
        refine Finset.prod_bij (fun k _ ↦ n - k) hbij_inv
          (fun k₁ hk₁ k₂ hk₂ h ↦ by
            rw [Finset.mem_filter, Finset.mem_Icc] at hk₁ hk₂; omega)
          (fun k hk ↦ ⟨n - k, hbij_inv k hk, by
            rw [Finset.mem_filter, Finset.mem_Icc] at hk; omega⟩)
          (fun k hk ↦ by
            rw [Nat.sub_sub_self (Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1).2])
      calc (∏ k ∈ S, primRootExp n ^ k) ^ 2
          = (∏ k ∈ S, primRootExp n ^ k) * (∏ k ∈ S, primRootExp n ^ (n - k)) := by
            rw [sq, ← hself]
        _ = ∏ k ∈ S, (primRootExp n ^ k * primRootExp n ^ (n - k)) := by
            rw [← Finset.prod_mul_distrib]
        _ = ∏ k ∈ S, primRootExp n ^ n := by
            refine Finset.prod_congr rfl fun k hk ↦ ?_
            rw [← pow_add, Nat.add_sub_of_le (Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1).2]
        _ = 1 := by simp [hζ.pow_eq_one]
    have hprod_ne_neg1 : ∏ k ∈ S, primRootExp n ^ k ≠ -1 := by
      intro hneg1
      have hdet : ∏ k ∈ S, Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / (n : ℂ)) = -1 := by
        simpa only [primRootExp_pow] using hneg1
      have hexp_sum : ∏ k ∈ S, Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / (n : ℂ)) =
          Complex.exp (2 * Real.pi * Complex.I * ((∑ k ∈ S, k : ℕ) : ℂ) / (n : ℂ)) := by
        rw [← Complex.exp_sum]
        congr 1
        push_cast
        simp only [Finset.mul_sum, Finset.sum_div]
      have hsum_k : 2 * ∑ k ∈ S, k = S.card * n := by
        have hdouble : (∑ k ∈ S, k) + (∑ k ∈ S, (n - k)) = ∑ _k ∈ S, n := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun k hk ↦ ?_
          exact Nat.add_sub_of_le (Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1).2
        have hinv_sum : ∑ k ∈ S, (n - k) = ∑ k ∈ S, k := by
          refine Finset.sum_bij (fun k _ ↦ n - k) hbij_inv
            (fun k₁ hk₁ k₂ hk₂ h ↦ by
              rw [Finset.mem_filter, Finset.mem_Icc] at hk₁ hk₂; omega)
            (fun k hk ↦ ⟨n - k, hbij_inv k hk, by
              rw [Finset.mem_filter, Finset.mem_Icc] at hk; omega⟩)
            (fun _ _ ↦ rfl)
        rw [hinv_sum, Finset.sum_const, smul_eq_mul] at hdouble
        omega
      have heven_tot : Even S.card := by
        change Even ((Finset.Icc 1 n).filter (fun k ↦ Nat.Coprime k n)).card
        rw [card_coprime_Icc hn1]
        exact Nat.totient_even hn3
      obtain ⟨m, hm⟩ := heven_tot
      have hsum_eq : ∑ k ∈ S, k = m * n := by
        have h2 : 2 * ∑ k ∈ S, k = 2 * (m * n) := by
          calc 2 * ∑ k ∈ S, k = S.card * n := hsum_k
            _ = (m + m) * n := by rw [hm]
            _ = 2 * (m * n) := by ring
        omega
      have harg_int : 2 * Real.pi * Complex.I * ((∑ k ∈ S, k : ℕ) : ℂ) / (n : ℂ) =
          (m : ℤ) * (2 * Real.pi * Complex.I) := by
        have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        rw [hsum_eq, Nat.cast_mul, Int.cast_natCast]
        field_simp [hn0]
      rw [hexp_sum, harg_int, Complex.exp_int_mul_two_pi_mul_I] at hdet
      norm_num at hdet
    have hprod_one : ∏ k ∈ S, primRootExp n ^ k = 1 := by
      rcases sq_eq_one_iff.mp hpair with h1 | h2
      · exact h1
      · exact absurd h2 hprod_ne_neg1
    have heven_card : Even S.card := by
      change Even ((Finset.Icc 1 n).filter (fun k ↦ Nat.Coprime k n)).card
      rw [card_coprime_Icc hn1]
      exact Nat.totient_even hn3
    rw [cyclotomic_eval_eq_prod_sub_exp hn1, phiHat_def]
    have hfactor : ∀ k ∈ S,
        z - Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / (n : ℂ)) =
          (-(primRootExp n ^ k)) * (1 - z * (primRootExp n ^ k)⁻¹) := by
      intro k _
      rw [← primRootExp_pow]
      have hne : primRootExp n ^ k ≠ 0 := pow_ne_zero k hζne
      field_simp [hne]
      ring
    rw [Finset.prod_congr rfl hfactor, Finset.prod_mul_distrib, Finset.prod_neg,
      heven_card.neg_one_pow, one_mul, hprod_one, one_mul]
    refine Finset.prod_bij (fun k _ ↦ n - k) hbij_inv
      (fun k₁ hk₁ k₂ hk₂ h ↦ by
        rw [Finset.mem_filter, Finset.mem_Icc] at hk₁ hk₂; omega)
      (fun k hk ↦ ⟨n - k, hbij_inv k hk, by
        rw [Finset.mem_filter, Finset.mem_Icc] at hk; omega⟩)
      (fun k hk ↦ ?_)
    rw [← primRootExp_pow,
      neg_primRootExp_pow_eq hn1 (Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1).2]

/-! ### Logarithmic power-series expansion on the unit disk -/

private lemma norm_exp_two_pi_I_mul_div_eq_one (k n : ℕ) :
    ‖Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / (n : ℂ))‖ = 1 := by
  rw [Complex.norm_exp]
  have harg : 2 * Real.pi * Complex.I * (k : ℂ) / (n : ℂ) =
      ((2 * Real.pi * (k : ℝ) / (n : ℝ) : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [harg, Complex.mul_I_re, Complex.ofReal_im, neg_zero, Real.exp_zero]

/-- For every `n : ℕ` and `‖z‖ < 1`, `Φ̂_n(z) ≠ 0`. -/
theorem phiHat_ne_zero {n : ℕ} {z : ℂ} (hz : ‖z‖ < 1) : phiHat n z ≠ 0 := by
  rw [phiHat_def, Finset.prod_ne_zero_iff]
  intro k _ h0
  have h1 : z * Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / (n : ℂ)) = 1 :=
    (sub_eq_zero.mp h0).symm
  have hnorm := congrArg norm h1
  rw [norm_mul, norm_exp_two_pi_I_mul_div_eq_one, mul_one, norm_one] at hnorm
  linarith

private theorem hasSum_log_one_sub_mul_exp (n k : ℕ) {z : ℂ} (hz : ‖z‖ < 1) :
    HasSum (fun m : ℕ ↦
        Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * ((m + 1 : ℕ) : ℂ) / (n : ℂ)) *
          (-(z ^ (m + 1) / ((m + 1 : ℕ) : ℂ))))
      (Complex.log (1 - z * Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / (n : ℂ)))) := by
  have hw : ‖z * Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / (n : ℂ))‖ < 1 := by
    rw [norm_mul, norm_exp_two_pi_I_mul_div_eq_one, mul_one]
    exact hz
  have hlog := (Complex.hasSum_taylorSeries_neg_log' hw).neg
  rw [neg_neg] at hlog
  refine hlog.congr_fun fun m ↦ ?_
  simp only [mul_pow, ← Complex.exp_nat_mul]
  have harg : (m + 1 : ℕ) * (2 * Real.pi * Complex.I * (k : ℂ) / (n : ℂ)) =
      2 * Real.pi * Complex.I * (k : ℂ) * ((m + 1 : ℕ) : ℂ) / (n : ℂ) := by
    push_cast; ring
  have hcast : ((m + 1 : ℕ) : ℂ) = (m : ℂ) + 1 := Nat.cast_succ m
  rw [harg, hcast]
  ring

/-- On `‖z‖ < 1`, the sum of `log(1 - z e^{2πi k / n})` over primitive residues equals
`-∑_{m ≥ 1} (c_n(m) / m) z^m`. -/
theorem hasSum_ramanujanSum_div_mul_pow {n : ℕ} (hn : 1 ≤ n) {z : ℂ} (hz : ‖z‖ < 1) :
    HasSum (fun m : ℕ ↦
        -((ArithmeticFunction.ramanujanSum (m + 1) n : ℂ) / ((m + 1 : ℕ) : ℂ)) * z ^ (m + 1))
      (∑ k ∈ (Finset.Icc 1 n).filter (fun k ↦ Nat.Coprime k n),
        Complex.log (1 - z * Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / (n : ℂ)))) := by
  suffices hfin : ∀ s : Finset ℕ,
      HasSum (fun m : ℕ ↦
          ∑ k ∈ s,
            Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * ((m + 1 : ℕ) : ℂ) / (n : ℂ)) *
              (-(z ^ (m + 1) / ((m + 1 : ℕ) : ℂ))))
        (∑ k ∈ s,
          Complex.log (1 - z * Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / (n : ℂ)))) by
    refine (hfin ((Finset.Icc 1 n).filter (fun k ↦ Nat.Coprime k n))).congr_fun fun m ↦ ?_
    rw [← Finset.sum_mul, ← ArithmeticFunction.ramanujanSum_eq_sum_exp hn (m + 1)]
    ring
  intro s
  induction s using Finset.induction_on with
  | empty => simp [hasSum_zero]
  | @insert k s hk ih =>
    simp only [Finset.sum_insert hk]
    exact (hasSum_log_one_sub_mul_exp n k hz).add ih

/-- Exponential inversion of the logarithmic series: for `n ≥ 1` and `‖z‖ < 1`,
`exp(-∑_{m ≥ 1} (c_n(m) / m) z^m) = Φ̂_n(z)`. -/
theorem exp_neg_tsum_ramanujanSum_div_mul_pow {n : ℕ} (hn : 1 ≤ n) {z : ℂ} (hz : ‖z‖ < 1) :
    Complex.exp (-∑' m : ℕ,
        ((ArithmeticFunction.ramanujanSum (m + 1) n : ℂ) / ((m + 1 : ℕ) : ℂ)) * z ^ (m + 1)) =
      phiHat n z := by
  have hsum := hasSum_ramanujanSum_div_mul_pow hn hz
  have htsum : -∑' m : ℕ,
      ((ArithmeticFunction.ramanujanSum (m + 1) n : ℂ) / ((m + 1 : ℕ) : ℂ)) * z ^ (m + 1) =
      ∑' m : ℕ,
        -((ArithmeticFunction.ramanujanSum (m + 1) n : ℂ) / ((m + 1 : ℕ) : ℂ)) * z ^ (m + 1) := by
    rw [← tsum_neg]
    refine tsum_congr fun m ↦ by ring
  rw [htsum, hsum.tsum_eq, Complex.exp_sum, phiHat_def]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  refine Complex.exp_log ?_
  intro h0
  have h1 : z * Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / (n : ℂ)) = 1 :=
    (sub_eq_zero.mp h0).symm
  have hnorm := congrArg norm h1
  rw [norm_mul, norm_exp_two_pi_I_mul_div_eq_one, mul_one, norm_one] at hnorm
  linarith

/-- For `n = 1` and `‖z‖ < 1`, `-∑_{m ≥ 1} (c_1(m) / m) z^m = log(1 - z)`. -/
theorem neg_tsum_ramanujanSum_one_eq_log {z : ℂ} (hz : ‖z‖ < 1) :
    (-∑' m : ℕ,
        ((ArithmeticFunction.ramanujanSum (m + 1) 1 : ℂ) / ((m + 1 : ℕ) : ℂ)) * z ^ (m + 1)) =
      Complex.log (1 - z) := by
  have hsum := hasSum_ramanujanSum_div_mul_pow le_rfl hz
  have htsum : -∑' m : ℕ,
      ((ArithmeticFunction.ramanujanSum (m + 1) 1 : ℂ) / ((m + 1 : ℕ) : ℂ)) * z ^ (m + 1) =
      ∑' m : ℕ,
        -((ArithmeticFunction.ramanujanSum (m + 1) 1 : ℂ) / ((m + 1 : ℕ) : ℂ)) * z ^ (m + 1) := by
    rw [← tsum_neg]
    refine tsum_congr fun m ↦ by ring
  rw [htsum, hsum.tsum_eq]
  simp

/-- Canonical holomorphic branch of `log Φ̂_n(z)` on `|z| < 1`, given by
`-∑_{m=1}^∞ (c_n(m) / m) z^m` (vanishing at `z = 0`). -/
noncomputable def logPhiHat (n : ℕ) (z : ℂ) : ℂ :=
  -∑' m : ℕ,
    ((ArithmeticFunction.ramanujanSum (m + 1) n : ℂ) / ((m + 1 : ℕ) : ℂ)) * z ^ (m + 1)

/-- Definitional formula for `logPhiHat`. -/
theorem logPhiHat_def (n : ℕ) (z : ℂ) :
    logPhiHat n z =
      -∑' m : ℕ,
        ((ArithmeticFunction.ramanujanSum (m + 1) n : ℂ) / ((m + 1 : ℕ) : ℂ)) * z ^ (m + 1) :=
  by rfl

/-- At `z = 0`, `logPhiHat n 0 = 0` for every `n : ℕ`. -/
@[simp] theorem logPhiHat_zero (n : ℕ) : logPhiHat n 0 = 0 := by
  simp [logPhiHat]

/-- Exponential inversion of `logPhiHat` on `‖z‖ < 1`: `exp(logPhiHat n z) = Φ̂_n(z)`. -/
theorem exp_logPhiHat {n : ℕ} (hn : 1 ≤ n) {z : ℂ} (hz : ‖z‖ < 1) :
    Complex.exp (logPhiHat n z) = phiHat n z :=
  exp_neg_tsum_ramanujanSum_div_mul_pow hn hz

/-- For `n = 1` and `‖z‖ < 1`, `logPhiHat 1 z = Complex.log (1 - z)`. -/
theorem logPhiHat_one {z : ℂ} (hz : ‖z‖ < 1) :
    logPhiHat 1 z = Complex.log (1 - z) :=
  neg_tsum_ramanujanSum_one_eq_log hz

/-- For `n ≥ 1` and real `x ∈ (-1, 1)`, `Φ̂_n(x)` is real and strictly positive. -/
theorem phiHat_ofReal_pos {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx : x ∈ Set.Ioo (-1 : ℝ) 1) :
    0 < (phiHat n (x : ℂ)).re ∧ (phiHat n (x : ℂ)).im = 0 := by
  rcases eq_or_lt_of_le hn with rfl | hn2
  · simp only [phiHat_one, Complex.sub_re, Complex.one_re, Complex.ofReal_re, Complex.sub_im,
      Complex.one_im, Complex.ofReal_im, sub_zero]
    exact ⟨by linarith [hx.2], trivial⟩
  · let P : Polynomial ℝ := Polynomial.cyclotomic n ℝ
    have heval : ∀ t : ℝ, phiHat n (t : ℂ) = ((P.eval t : ℝ) : ℂ) := by
      intro t
      rw [← cyclotomic_eval_eq_phiHat_of_two_le hn2,
        ← Polynomial.map_cyclotomic n (algebraMap ℝ ℂ), Polynomial.eval_map]
      simpa [P] using (Polynomial.hom_eval₂ P (RingHom.id ℝ) (algebraMap ℝ ℂ) t).symm
    have h0 : P.eval 0 = 1 := by
      have h := heval 0
      rw [Complex.ofReal_zero, phiHat_zero] at h
      exact Complex.ofReal_injective h.symm
    have hne : ∀ t ∈ Set.Ioo (-1 : ℝ) 1, P.eval t ≠ 0 := by
      intro t ht h0t
      have ht_norm : ‖(t : ℂ)‖ < 1 := by
        simpa [Complex.norm_real, Real.norm_eq_abs] using abs_lt.mpr ht
      apply phiHat_ne_zero ht_norm
      rw [heval t, h0t, Complex.ofReal_zero]
    have hpos : 0 < P.eval x := by
      by_contra! hle
      have hlt : P.eval x < 0 := lt_of_le_of_ne hle (hne x hx)
      rcases le_total 0 x with h0x | hx0
      · obtain ⟨t, ht_mem, ht_eq⟩ :=
          intermediate_value_Icc' h0x P.continuous.continuousOn ⟨hlt.le, by linarith⟩
        exact hne t ⟨by linarith [ht_mem.1], lt_of_le_of_lt ht_mem.2 hx.2⟩ ht_eq
      · obtain ⟨t, ht_mem, ht_eq⟩ :=
          intermediate_value_Icc hx0 P.continuous.continuousOn ⟨hlt.le, by linarith⟩
        exact hne t ⟨lt_of_lt_of_le hx.1 ht_mem.1, by linarith [ht_mem.2]⟩ ht_eq
    rw [heval x, Complex.ofReal_re, Complex.ofReal_im]
    exact ⟨hpos, rfl⟩

/-- For `n ≥ 1` and real `x ∈ (-1, 1)`, `logPhiHat n x` agrees with the principal complex
logarithm `Complex.log (Φ̂_n(x))`. -/
theorem logPhiHat_ofReal_eq_log {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx : x ∈ Set.Ioo (-1 : ℝ) 1) :
    logPhiHat n (x : ℂ) = Complex.log (phiHat n (x : ℂ)) := by
  have hx_norm : ‖(x : ℂ)‖ < 1 := by
    simpa [Complex.norm_real, Real.norm_eq_abs] using abs_lt.mpr hx
  have him : (logPhiHat n (x : ℂ)).im = 0 := by
    have hreal :
        (∑' m : ℕ,
          ((ArithmeticFunction.ramanujanSum (m + 1) n : ℂ) / ((m + 1 : ℕ) : ℂ)) *
            (x : ℂ) ^ (m + 1)) =
        ((∑' m : ℕ,
          ((ArithmeticFunction.ramanujanSum (m + 1) n : ℝ) / ((m + 1 : ℕ) : ℝ)) *
            x ^ (m + 1) : ℝ) : ℂ) := by
      rw [Complex.ofReal_tsum]
      exact tsum_congr fun m ↦ by push_cast; rfl
    rw [logPhiHat_def, hreal, Complex.neg_im, Complex.ofReal_im, neg_zero]
  rw [← exp_logPhiHat hn hx_norm, Complex.log_exp
    (by rw [him]; linarith [Real.pi_pos]) (by rw [him]; exact Real.pi_pos.le)]

/-- For `n ≥ 2` and real `x ∈ (-1, 1)`, `logPhiHat n x = Complex.log (Φ_n(x))`. -/
theorem logPhiHat_ofReal_eq_log_cyclotomic {n : ℕ} (hn : 2 ≤ n) {x : ℝ}
    (hx : x ∈ Set.Ioo (-1 : ℝ) 1) :
    logPhiHat n (x : ℂ) = Complex.log ((Polynomial.cyclotomic n ℂ).eval (x : ℂ)) := by
  rw [cyclotomic_eval_eq_phiHat_of_two_le hn, logPhiHat_ofReal_eq_log (by omega) hx]

/-! ### Canonical holomorphic branch powers and the infinite cyclotomic product -/

/-- Canonical holomorphic branch of `Φ̂_n(z)^α` on the open unit disk `|z| < 1`, defined by
`exp(-α ∑_{m ≥ 1} (c_n(m) / m) z^m)` so that `phiHatRpow n α 0 = 1`. -/
noncomputable def phiHatRpow (n : ℕ) (α : ℝ) (z : ℂ) : ℂ :=
  Complex.exp (-(α : ℂ) * ∑' m : ℕ,
    ((ArithmeticFunction.ramanujanSum (m + 1) n : ℂ) / ((m + 1 : ℕ) : ℂ)) * z ^ (m + 1))

/-- Definitional unfolding of `phiHatRpow`. -/
theorem phiHatRpow_def (n : ℕ) (α : ℝ) (z : ℂ) :
    phiHatRpow n α z =
      Complex.exp (-(α : ℂ) * ∑' m : ℕ,
        ((ArithmeticFunction.ramanujanSum (m + 1) n : ℂ) / ((m + 1 : ℕ) : ℂ)) * z ^ (m + 1)) :=
  by rfl

/-- At `z = 0`, `Φ̂_n(0)^α = 1`. -/
@[simp, grind =] theorem phiHatRpow_zero (n : ℕ) (α : ℝ) : phiHatRpow n α 0 = 1 := by
  simp [phiHatRpow]

/-- Expression of `phiHatRpow` via `logPhiHat`: `phiHatRpow n α z = exp(α * logPhiHat n z)`. -/
theorem phiHatRpow_eq_exp_mul_logPhiHat (n : ℕ) (α : ℝ) (z : ℂ) :
    phiHatRpow n α z = Complex.exp ((α : ℂ) * logPhiHat n z) := by
  rw [phiHatRpow_def, logPhiHat_def]
  congr 1
  ring

/-- At `α = 1`, `phiHatRpow n 1 z = Φ̂_n(z)` on `‖z‖ < 1`. -/
theorem phiHatRpow_one {n : ℕ} (hn : 1 ≤ n) {z : ℂ} (hz : ‖z‖ < 1) :
    phiHatRpow n 1 z = phiHat n z := by
  rw [phiHatRpow_eq_exp_mul_logPhiHat, Complex.ofReal_one, one_mul, exp_logPhiHat hn hz]

/-- At `α = -1`, `phiHatRpow n (-1) z = (Φ̂_n(z))⁻¹` on `‖z‖ < 1`. -/
theorem phiHatRpow_neg_one {n : ℕ} (hn : 1 ≤ n) {z : ℂ} (hz : ‖z‖ < 1) :
    phiHatRpow n (-1) z = (phiHat n z)⁻¹ := by
  rw [phiHatRpow_eq_exp_mul_logPhiHat, Complex.ofReal_neg, Complex.ofReal_one, neg_one_mul,
    Complex.exp_neg, exp_logPhiHat hn hz]

/-- Raising `phiHatRpow n (-(1 / n)) z` to the `n`-th power recovers `(Φ̂_n(z))⁻¹` on `‖z‖ < 1`. -/
theorem phiHatRpow_neg_inv_pow {n : ℕ} (hn : 1 ≤ n) {z : ℂ} (hz : ‖z‖ < 1) :
    phiHatRpow n (-(1 / (n : ℝ))) z ^ n = (phiHat n z)⁻¹ := by
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [phiHatRpow_eq_exp_mul_logPhiHat, ← Complex.exp_nat_mul]
  have harg : (n : ℂ) * (((-(1 / (n : ℝ)) : ℝ) : ℂ) * logPhiHat n z) = -logPhiHat n z := by
    push_cast
    field_simp [hn0]
  rw [harg, Complex.exp_neg, exp_logPhiHat hn hz]

/-- For `n = 1` and `‖z‖ < 1`, `phiHatRpow 1 α z = (1 - z) ^ (α : ℂ)`. -/
theorem phiHatRpow_one_eq_cpow (α : ℝ) {z : ℂ} (hz : ‖z‖ < 1) :
    phiHatRpow 1 α z = (1 - z) ^ (α : ℂ) := by
  have h1z : 1 - z ≠ 0 := by
    rintro h0; have := sub_eq_zero.mp h0; subst this; simp at hz
  rw [phiHatRpow_eq_exp_mul_logPhiHat, logPhiHat_one hz, Complex.cpow_def_of_ne_zero h1z, mul_comm]

/-- For `n ≥ 1`, real `α : ℝ`, and real `x ∈ (-1, 1)`, `phiHatRpow n α x` coincides with
the principal complex power `(Φ̂_n(x)) ^ (α : ℂ)`. -/
theorem phiHatRpow_ofReal_eq_cpow {n : ℕ} (hn : 1 ≤ n) (α : ℝ) {x : ℝ}
    (hx : x ∈ Set.Ioo (-1 : ℝ) 1) :
    phiHatRpow n α (x : ℂ) = (phiHat n (x : ℂ)) ^ (α : ℂ) := by
  have hx_norm : ‖(x : ℂ)‖ < 1 := by
    simpa [Complex.norm_real, Real.norm_eq_abs] using abs_lt.mpr hx
  have hne : phiHat n (x : ℂ) ≠ 0 := phiHat_ne_zero hx_norm
  rw [phiHatRpow_eq_exp_mul_logPhiHat, logPhiHat_ofReal_eq_log hn hx,
    Complex.cpow_def_of_ne_zero hne, mul_comm]

/-- For `n ≥ 2`, real `α : ℝ`, and real `x ∈ (-1, 1)`,
`phiHatRpow n α x = (Φ_n(x)) ^ (α : ℂ)`. -/
theorem phiHatRpow_ofReal_eq_cyclotomic_cpow {n : ℕ} (hn : 2 ≤ n) (α : ℝ) {x : ℝ}
    (hx : x ∈ Set.Ioo (-1 : ℝ) 1) :
    phiHatRpow n α (x : ℂ) = ((Polynomial.cyclotomic n ℂ).eval (x : ℂ)) ^ (α : ℂ) := by
  rw [cyclotomic_eval_eq_phiHat_of_two_le hn, phiHatRpow_ofReal_eq_cpow (by omega) α hx]

/-- Summability of `(c_n(m) / m) z^m` over `m ≥ 1` for `n ≥ 1` and `‖z‖ < 1`. -/
theorem summable_ramanujanSum_div_mul_pow {n : ℕ} (hn : 1 ≤ n) {z : ℂ} (hz : ‖z‖ < 1) :
    Summable (fun m : ℕ ↦
      ((ArithmeticFunction.ramanujanSum (m + 1) n : ℂ) / ((m + 1 : ℕ) : ℂ)) * z ^ (m + 1)) := by
  have h := (hasSum_ramanujanSum_div_mul_pow hn hz).summable.neg
  refine h.congr fun m ↦ ?_
  ring

/-- The `n`-th factor `Φ_n(z)^{-1/n}` in the infinite cyclotomic product (`n ≥ 1`):
for `n = 1`, `Φ_1(z)^{-1} = (z - 1)⁻¹ = -Φ̂_1(z)^{-1}`, while for `n ≥ 2`,
`Φ_n(z)^{-1/n} = Φ̂_n(z)^{-1/n}`. -/
noncomputable def cyclotomicProductTerm (n : ℕ) (z : ℂ) : ℂ :=
  if n = 1 then ((Polynomial.cyclotomic 1 ℂ).eval z)⁻¹ else phiHatRpow n (-(1 / (n : ℝ))) z

/-- For `n = 1` and `‖z‖ < 1`, `cyclotomicProductTerm 1 z = -phiHatRpow 1 (-1) z`. -/
theorem cyclotomicProductTerm_one {z : ℂ} (hz : ‖z‖ < 1) :
    cyclotomicProductTerm 1 z = -phiHatRpow 1 (-1) z := by
  simp only [cyclotomicProductTerm, ↓reduceIte]
  rw [cyclotomic_eval_one_eq_neg_phiHat, inv_neg, phiHatRpow_neg_one le_rfl hz]

/-- For `n ≥ 2`, `cyclotomicProductTerm n z = phiHatRpow n (-(1 / n)) z`. -/
theorem cyclotomicProductTerm_of_two_le {n : ℕ} (hn : 2 ≤ n) (z : ℂ) :
    cyclotomicProductTerm n z = phiHatRpow n (-(1 / (n : ℝ))) z := by
  rw [cyclotomicProductTerm, ite_eq_right (by omega)]

/-- For every `n ≥ 1` and `‖z‖ < 1`, `(cyclotomicProductTerm n z) ^ n = (Φ_n(z))⁻¹`. -/
theorem cyclotomicProductTerm_pow {n : ℕ} (hn : 1 ≤ n) {z : ℂ} (hz : ‖z‖ < 1) :
    cyclotomicProductTerm n z ^ n = ((Polynomial.cyclotomic n ℂ).eval z)⁻¹ := by
  rcases eq_or_lt_of_le hn with rfl | hn2
  · simp [cyclotomicProductTerm]
  · rw [cyclotomicProductTerm_of_two_le hn2, phiHatRpow_neg_inv_pow hn hz,
      cyclotomic_eval_eq_phiHat_of_two_le hn2]

/-- The `N`-th partial product `P_N(z) = -∏_{n=1}^N Φ_n(z)^{-1/n}` (`N ≥ 1`). -/
noncomputable def cyclotomicPartialProduct (N : ℕ) (z : ℂ) : ℂ :=
  -(∏ n ∈ Finset.Icc 1 N, cyclotomicProductTerm n z)

/-- Definitional formula for `cyclotomicPartialProduct`. -/
theorem cyclotomicPartialProduct_def (N : ℕ) (z : ℂ) :
    cyclotomicPartialProduct N z = -(∏ n ∈ Finset.Icc 1 N, cyclotomicProductTerm n z) := by rfl

/-- The infinite cyclotomic product `P(z) = -∏_{n=1}^∞ Φ_n(z)^{-1/n}` on `|z| < 1`,
defined as the limit `lim_{N → ∞} P_N(z)` of the partial products. -/
noncomputable def cyclotomicProduct (z : ℂ) : ℂ :=
  Filter.limUnder Filter.atTop (fun N : ℕ ↦ cyclotomicPartialProduct N z)

/-- Definitional formula for `cyclotomicProduct`. -/
theorem cyclotomicProduct_def (z : ℂ) :
    cyclotomicProduct z =
      Filter.limUnder Filter.atTop (fun N : ℕ ↦ cyclotomicPartialProduct N z) := by rfl

/-- For `N ≥ 1` and `‖z‖ < 1`, `P_N(z) = exp(∑_{n=1}^N (1 / n) ∑_{m ≥ 1} (c_n(m) / m) z^m)`. -/
theorem cyclotomicPartialProduct_eq_exp {N : ℕ} (hN : 1 ≤ N) {z : ℂ} (hz : ‖z‖ < 1) :
    cyclotomicPartialProduct N z =
      Complex.exp (∑ n ∈ Finset.Icc 1 N, (1 / (n : ℂ)) *
        ∑' m : ℕ,
          ((ArithmeticFunction.ramanujanSum (m + 1) n : ℂ) / ((m + 1 : ℕ) : ℂ)) * z ^ (m + 1)) := by
  have hsplit : Finset.Icc 1 N = insert 1 (Finset.Icc 2 N) := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have hnotmem : (1 : ℕ) ∉ Finset.Icc 2 N := by simp
  rw [cyclotomicPartialProduct_def, hsplit, Finset.prod_insert hnotmem,
    cyclotomicProductTerm_one hz, neg_mul, neg_neg, Finset.sum_insert hnotmem, Complex.exp_add]
  congr 1
  · simp only [phiHatRpow_def, Complex.ofReal_neg, Complex.ofReal_one, neg_neg, one_mul,
      Nat.cast_one, div_one]
  · rw [Complex.exp_sum]
    refine Finset.prod_congr rfl fun n hn ↦ ?_
    have hn2 : 2 ≤ n := (Finset.mem_Icc.mp hn).1
    rw [cyclotomicProductTerm_of_two_le hn2, phiHatRpow_def]
    congr 1
    push_cast
    ring

end Papers.arxiv_2511_16975
