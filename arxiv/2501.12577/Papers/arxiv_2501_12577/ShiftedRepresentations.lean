module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Achariya Nilsrakoo, Weerayuth Nilsrakoo,
   "On the Integral Representations of the $k$-Pell and $k$-Pell-Lucas Numbers",
   arXiv:2501.12577, https://arxiv.org/abs/2501.12577. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_12577.IntegralRepresentations

/-!
# Integral Representations for $P_{k,\ell n+r}$ and $Q_{k,\ell n+r}$

This module formalizes Theorems 3.8 and 3.11 and Corollaries 3.9, 3.10, 3.12, and 3.13 of
Achariya Nilsrakoo and Weerayuth Nilsrakoo, *On the Integral Representations of the $k$-Pell and
$k$-Pell-Lucas Numbers* (`arXiv:2501.12577`, Thai Journal of Mathematics 23 No. 1 (2025) 9-19).

## Main declarations

* `Papers.arxiv_2501_12577.kPell_mul_add_eq_integral`: Theorem 3.8, integral representation of
  $P_{k,\ell n+r}$.
* `Papers.arxiv_2501_12577.pell_mul_add_eq_integral`: Corollary 3.9 ($k = 1$ specialization
  to Pell numbers $P_{\ell n+r}$).
* `Papers.arxiv_2501_12577.fib_mul_add_eq_integral`: Corollary 3.10 ($k = 4$ specialization to
  Fibonacci numbers $F_{\ell n+r}$).
* `Papers.arxiv_2501_12577.kPellLucas_mul_add_eq_integral`: Theorem 3.11, integral
  representation of $Q_{k,\ell n+r}$.
* `Papers.arxiv_2501_12577.pellLucas_mul_add_eq_integral`: Corollary 3.12 ($k = 1$
  specialization to Pell-Lucas numbers $Q_{\ell n+r}$).
* `Papers.arxiv_2501_12577.lucas_mul_add_eq_integral`: Corollary 3.13 ($k = 4$ specialization
  to Lucas numbers $L_{\ell n+r}$).

## Source correspondence

* `main.tex` (`arXiv:2501.12577`):
  * `\label{C-k-Pell-Theorem2}` (Theorem 3.8, lines 384-389): `kPell_mul_add_eq_integral`.
  * Corollary 3.9 (lines 402-406): `pell_mul_add_eq_integral`.
  * Corollary 3.10 (lines 408-412): `fib_mul_add_eq_integral`.
  * `\label{C-k-Pell-Lucas-Theorem2}` (Theorem 3.11, lines 413-418):
    `kPellLucas_mul_add_eq_integral`.
  * Corollary 3.12 (lines 425-429): `pellLucas_mul_add_eq_integral`.
  * Corollary 3.13 (lines 431-435): `lucas_mul_add_eq_integral`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2501_12577

private lemma integral_affine_mul_zpow_neg_one' (a b : ℝ) (hb : b ≠ 0) :
    ∫ x in (-1 : ℝ)..1, (a + b * x) * (a + b * x) ^ (-1 : ℤ) = 2 := by
  have hne : ∀ x : ℝ, x ≠ -a / b → a + b * x ≠ 0 := by
    intro x hx h0
    apply hx
    rw [eq_div_iff hb]
    linarith
  have hae : ∀ᵐ x ∂MeasureTheory.volume,
      x ∈ Set.uIoc (-1 : ℝ) 1 → (a + b * x) * (a + b * x) ^ (-1 : ℤ) = 1 := by
    have hcompl : ∀ᵐ x ∂MeasureTheory.volume, x ∈ ({-a / b} : Set ℝ)ᶜ := by
      rw [MeasureTheory.ae_iff]
      simp only [Set.mem_compl_iff, not_not, Set.ofPred_mem_eq]
      exact MeasureTheory.measure_singleton (-a / b)
    filter_upwards [hcompl] with x hx _
    have hx' : x ≠ -a / b := by simpa using hx
    rw [zpow_neg_one, mul_inv_cancel₀ (hne x hx')]
  rw [intervalIntegral.integral_congr_ae hae]
  simp [sub_neg_eq_add]
  norm_num

/-! ### Theorem 3.8 and Corollaries 3.9 and 3.10 -/

/-- **Theorem 3.8**:
For non-negative integers $k, \ell, n, r$ with $k \neq 0$,
$$P_{k,\ell n+r} = \frac{1}{2^{n+1}} \int_{-1}^{1}
  \left(n P_{k,\ell} Q_{k,r} + P_{k,r} Q_{k,\ell} + (n+1)\Delta_k P_{k,\ell} P_{k,r} x\right)
  \left(Q_{k,\ell} + \Delta_k P_{k,\ell} x\right)^{n-1}\,dx.$$ -/
theorem kPell_mul_add_eq_integral {k : ℕ} (hk : k ≠ 0) (ℓ n r : ℕ) :
    (kPell k (ℓ * n + r) : ℝ) =
      (1 / (2 : ℝ) ^ (n + 1)) *
        ∫ x in (-1 : ℝ)..1,
          ((n : ℝ) * (kPell k ℓ : ℝ) * (kPellLucas k r : ℝ) +
              (kPell k r : ℝ) * (kPellLucas k ℓ : ℝ) +
              ((n : ℝ) + 1) * deltaK k * (kPell k ℓ : ℝ) * (kPell k r : ℝ) * x) *
            ((kPellLucas k ℓ : ℝ) + deltaK k * (kPell k ℓ : ℝ) * x) ^ ((n : ℤ) - 1) := by
  cases n with
  | zero =>
    cases ℓ with
    | zero =>
      simp [sub_neg_eq_add]
      ring
    | succ l =>
      have hP_pos : (0 : ℝ) < (kPell k (l + 1) : ℝ) := by
        exact_mod_cast kPell_pos hk (Nat.succ_ne_zero l)
      have hdelta_pos : 0 < deltaK k := deltaK_pos k
      have hb : deltaK k * (kPell k (l + 1) : ℝ) ≠ 0 := by positivity
      have h0 : ((0 : ℤ) - 1) = -1 := by omega
      simp only [Nat.mul_zero, Nat.cast_zero, zero_mul, zero_add, one_mul, pow_one, h0]
      have hfun :
          (fun x : ℝ ↦
            ((kPell k r : ℝ) * (kPellLucas k (l + 1) : ℝ) +
                deltaK k * (kPell k (l + 1) : ℝ) * (kPell k r : ℝ) * x) *
              ((kPellLucas k (l + 1) : ℝ) + deltaK k * (kPell k (l + 1) : ℝ) * x) ^ (-1 : ℤ)) =
          (fun x : ℝ ↦
            (kPell k r : ℝ) *
              (((kPellLucas k (l + 1) : ℝ) + deltaK k * (kPell k (l + 1) : ℝ) * x) *
                ((kPellLucas k (l + 1) : ℝ) + deltaK k * (kPell k (l + 1) : ℝ) * x) ^
                  (-1 : ℤ))) := by
        funext x
        ring
      rw [hfun, intervalIntegral.integral_const_mul,
        integral_affine_mul_zpow_neg_one' (kPellLucas k (l + 1) : ℝ)
          (deltaK k * (kPell k (l + 1) : ℝ)) hb]
      ring
  | succ m =>
    have hadd : (kPell k (ℓ * (m + 1) + r) : ℝ) =
        (1 / 2 : ℝ) * ((kPell k (ℓ * (m + 1)) : ℝ) * (kPellLucas k r : ℝ) +
          (kPell k r : ℝ) * (kPellLucas k (ℓ * (m + 1)) : ℝ)) := by
      have h2 := two_mul_kPell_add k (ℓ * (m + 1)) r
      linarith
    have hP := kPell_mul_eq_integral hk ℓ (m + 1)
    have hQ := kPellLucas_mul_eq_integral hk ℓ (m + 1)
    have hexp : (((m + 1 : ℕ) : ℤ) - 1) = (m : ℤ) := by omega
    simp only [hexp, zpow_natCast] at hP hQ ⊢
    rw [hadd, hP, hQ]
    let f₁ : ℝ → ℝ := fun x ↦
      ((m + 1 : ℕ) : ℝ) * (kPell k ℓ : ℝ) * (kPellLucas k r : ℝ) *
        ((kPellLucas k ℓ : ℝ) + deltaK k * (kPell k ℓ : ℝ) * x) ^ m
    let f₂ : ℝ → ℝ := fun x ↦
      (kPell k r : ℝ) *
        ((kPellLucas k ℓ : ℝ) + (((m + 1 : ℕ) : ℝ) + 1) * deltaK k * (kPell k ℓ : ℝ) * x) *
        ((kPellLucas k ℓ : ℝ) + deltaK k * (kPell k ℓ : ℝ) * x) ^ m
    have hf₁_int : IntervalIntegrable f₁ MeasureTheory.volume (-1 : ℝ) 1 :=
      (Continuous.mul continuous_const
        (Continuous.pow (continuous_const.add (continuous_const.mul continuous_id))
          m)).intervalIntegrable (-1) 1
    have hf₂_int : IntervalIntegrable f₂ MeasureTheory.volume (-1 : ℝ) 1 :=
      (Continuous.mul
        (Continuous.mul continuous_const
          (continuous_const.add (continuous_const.mul continuous_id)))
        (Continuous.pow (continuous_const.add (continuous_const.mul continuous_id))
          m)).intervalIntegrable (-1) 1
    have hterm1 :
        ((m + 1 : ℕ) : ℝ) * (kPell k ℓ : ℝ) / (2 : ℝ) ^ (m + 1) *
            (∫ x in (-1 : ℝ)..1,
              ((kPellLucas k ℓ : ℝ) + 2 * Real.sqrt (1 + (k : ℝ)) * (kPell k ℓ : ℝ) * x) ^ m) *
            (kPellLucas k r : ℝ) =
          (1 / (2 : ℝ) ^ (m + 1)) * ∫ x in (-1 : ℝ)..1, f₁ x := by
      have h1 :
          (∫ x in (-1 : ℝ)..1,
            ((kPellLucas k ℓ : ℝ) + 2 * Real.sqrt (1 + (k : ℝ)) * (kPell k ℓ : ℝ) * x) ^ m) =
          ∫ x in (-1 : ℝ)..1, ((kPellLucas k ℓ : ℝ) + deltaK k * (kPell k ℓ : ℝ) * x) ^ m := by
        simp [deltaK_def]
      rw [h1]
      dsimp [f₁]
      rw [intervalIntegral.integral_const_mul]
      ring
    have hterm2 :
        (kPell k r : ℝ) *
            ((1 / (2 : ℝ) ^ (m + 1)) *
              ∫ x in (-1 : ℝ)..1,
                ((kPellLucas k ℓ : ℝ) +
                    2 * (((m + 1 : ℕ) : ℝ) + 1) * Real.sqrt (1 + (k : ℝ)) * (kPell k ℓ : ℝ) * x) *
                  ((kPellLucas k ℓ : ℝ) + 2 * Real.sqrt (1 + (k : ℝ)) * (kPell k ℓ : ℝ) * x) ^ m) =
          (1 / (2 : ℝ) ^ (m + 1)) * ∫ x in (-1 : ℝ)..1, f₂ x := by
      have h2 :
          (∫ x in (-1 : ℝ)..1,
            ((kPellLucas k ℓ : ℝ) +
                2 * (((m + 1 : ℕ) : ℝ) + 1) * Real.sqrt (1 + (k : ℝ)) * (kPell k ℓ : ℝ) * x) *
              ((kPellLucas k ℓ : ℝ) + 2 * Real.sqrt (1 + (k : ℝ)) * (kPell k ℓ : ℝ) * x) ^ m) =
          ∫ x in (-1 : ℝ)..1,
            ((kPellLucas k ℓ : ℝ) + (((m + 1 : ℕ) : ℝ) + 1) * deltaK k * (kPell k ℓ : ℝ) * x) *
              ((kPellLucas k ℓ : ℝ) + deltaK k * (kPell k ℓ : ℝ) * x) ^ m := by
        refine intervalIntegral.integral_congr fun x _ ↦ ?_
        rw [deltaK_def]
        ring
      rw [h2]
      simp only [f₂, mul_assoc, intervalIntegral.integral_const_mul]
      ring
    rw [hterm1, hterm2, ← mul_add, ← intervalIntegral.integral_add hf₁_int hf₂_int]
    have hpow2 : (1 / 2 : ℝ) * (1 / (2 : ℝ) ^ (m + 1)) = 1 / (2 : ℝ) ^ (m + 2) := by
      rw [pow_succ]
      ring
    rw [← mul_assoc, hpow2]
    congr 1
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    dsimp [f₁, f₂]
    ring

/-- **Corollary 3.9** (\cite{ANil2024}, Theorem 3.5):
For non-negative integers $\ell, n, r$,
$$P_{\ell n+r} = \frac{1}{2^{n+1}} \int_{-1}^{1}
  \left(n P_\ell Q_r + P_r Q_\ell + 2\sqrt{2}(n+1) P_\ell P_r x\right)
  (Q_\ell + 2\sqrt{2}\, P_\ell x)^{n-1}\,dx.$$ -/
theorem pell_mul_add_eq_integral (ℓ n r : ℕ) :
    (pell (ℓ * n + r) : ℝ) =
      (1 / (2 : ℝ) ^ (n + 1)) *
        ∫ x in (-1 : ℝ)..1,
          ((n : ℝ) * (pell ℓ : ℝ) * (pellLucas r : ℝ) + (pell r : ℝ) * (pellLucas ℓ : ℝ) +
              2 * Real.sqrt 2 * ((n : ℝ) + 1) * (pell ℓ : ℝ) * (pell r : ℝ) * x) *
            ((pellLucas ℓ : ℝ) + 2 * Real.sqrt 2 * (pell ℓ : ℝ) * x) ^ ((n : ℤ) - 1) := by
  have h := kPell_mul_add_eq_integral (by decide : (1 : ℕ) ≠ 0) ℓ n r
  simp only [pell_def, pellLucas_def, deltaK_def] at h ⊢
  rw [h]
  norm_num
  congr 1
  ext x
  ring

/-- **Corollary 3.10** (\cite{Ste2022}, Theorem 2.3):
For non-negative integers $\ell, n, r$,
$$F_{\ell n+r} = \frac{1}{2^{n+1}} \int_{-1}^{1}
  \left(n F_\ell L_r + F_r L_\ell + \sqrt{5}(n+1) F_\ell F_r x\right)
  (L_\ell + \sqrt{5}\, F_\ell x)^{n-1}\,dx.$$ -/
theorem fib_mul_add_eq_integral (ℓ n r : ℕ) :
    (Nat.fib (ℓ * n + r) : ℝ) =
      (1 / (2 : ℝ) ^ (n + 1)) *
        ∫ x in (-1 : ℝ)..1,
          ((n : ℝ) * (Nat.fib ℓ : ℝ) * (lucas r : ℝ) + (Nat.fib r : ℝ) * (lucas ℓ : ℝ) +
              Real.sqrt 5 * ((n : ℝ) + 1) * (Nat.fib ℓ : ℝ) * (Nat.fib r : ℝ) * x) *
            ((lucas ℓ : ℝ) + Real.sqrt 5 * (Nat.fib ℓ : ℝ) * x) ^ ((n : ℤ) - 1) := by
  cases n with
  | zero =>
    cases ℓ with
    | zero =>
      simp [sub_neg_eq_add]
      ring
    | succ l =>
      have hF_pos : (0 : ℝ) < (Nat.fib (l + 1) : ℝ) := by
        exact_mod_cast Nat.fib_pos.mpr (Nat.succ_pos l)
      have hb : Real.sqrt 5 * (Nat.fib (l + 1) : ℝ) ≠ 0 := by positivity
      have h0 : ((0 : ℤ) - 1) = -1 := by omega
      simp only [Nat.mul_zero, Nat.cast_zero, zero_mul, zero_add, pow_one, h0]
      have hfun :
          (fun x : ℝ ↦
            ((Nat.fib r : ℝ) * (lucas (l + 1) : ℝ) +
                Real.sqrt 5 * 1 * (Nat.fib (l + 1) : ℝ) * (Nat.fib r : ℝ) * x) *
              ((lucas (l + 1) : ℝ) + Real.sqrt 5 * (Nat.fib (l + 1) : ℝ) * x) ^ (-1 : ℤ)) =
          (fun x : ℝ ↦
            (Nat.fib r : ℝ) *
              (((lucas (l + 1) : ℝ) + Real.sqrt 5 * (Nat.fib (l + 1) : ℝ) * x) *
                ((lucas (l + 1) : ℝ) + Real.sqrt 5 * (Nat.fib (l + 1) : ℝ) * x) ^
                  (-1 : ℤ))) := by
        funext x
        ring
      rw [hfun, intervalIntegral.integral_const_mul,
        integral_affine_mul_zpow_neg_one' (lucas (l + 1) : ℝ)
          (Real.sqrt 5 * (Nat.fib (l + 1) : ℝ)) hb]
      ring
  | succ m =>
    cases ℓ with
    | zero =>
      have hexp : (((m + 1 : ℕ) : ℤ) - 1) = (m : ℤ) := by omega
      simp only [Nat.fib_zero, lucas_zero, Nat.cast_zero,
        Nat.cast_ofNat, mul_zero, zero_mul, zero_add, add_zero, hexp, zpow_natCast,
        intervalIntegral.integral_const, smul_eq_mul]
      have htwo : (1 : ℝ) - (-1 : ℝ) = 2 := by norm_num
      rw [htwo, pow_succ]
      field_simp [pow_ne_zero m (two_ne_zero : (2 : ℝ) ≠ 0)]
      ring
    | succ l =>
      cases r with
      | zero =>
        have h := fib_mul_eq_integral (l + 1) (m + 1)
        have hexp : (((m + 1 : ℕ) : ℤ) - 1) = (m : ℤ) := by omega
        simp only [Nat.fib_zero, lucas_zero, Nat.cast_zero, Nat.cast_ofNat,
          mul_zero, zero_mul, add_zero, hexp, zpow_natCast] at h ⊢
        have hfun :
            (fun x : ℝ ↦
              ((m + 1 : ℕ) : ℝ) * (Nat.fib (l + 1) : ℝ) * 2 *
                ((lucas (l + 1) : ℝ) + Real.sqrt 5 * (Nat.fib (l + 1) : ℝ) * x) ^ m) =
            (fun x : ℝ ↦
              (2 * (((m + 1 : ℕ) : ℝ) * (Nat.fib (l + 1) : ℝ))) *
                ((lucas (l + 1) : ℝ) + Real.sqrt 5 * (Nat.fib (l + 1) : ℝ) * x) ^ m) := by
          funext x
          ring
        rw [hfun, intervalIntegral.integral_const_mul, h, pow_succ]
        field_simp [pow_ne_zero (m + 1) (two_ne_zero : (2 : ℝ) ≠ 0)]
        ring
      | succ s =>
        have h := kPell_mul_add_eq_integral (by decide : (4 : ℕ) ≠ 0) (l + 1) (m + 1) (s + 1)
        have hP_lnr : (kPell 4 ((l + 1) * (m + 1) + (s + 1)) : ℝ) =
            (2 : ℝ) ^ ((l + 1) * (m + 1) + (s + 1) - 1) *
              (Nat.fib ((l + 1) * (m + 1) + (s + 1)) : ℝ) := by
          exact_mod_cast kPell_four_eq_two_pow_mul_fib ((l + 1) * (m + 1) + (s + 1))
        have hP_l : (kPell 4 (l + 1) : ℝ) = (2 : ℝ) ^ l * (Nat.fib (l + 1) : ℝ) := by
          simpa using (by exact_mod_cast kPell_four_eq_two_pow_mul_fib (l + 1) :
            (kPell 4 (l + 1) : ℝ) = (2 : ℝ) ^ (l + 1 - 1) * (Nat.fib (l + 1) : ℝ))
        have hP_s : (kPell 4 (s + 1) : ℝ) = (2 : ℝ) ^ s * (Nat.fib (s + 1) : ℝ) := by
          simpa using (by exact_mod_cast kPell_four_eq_two_pow_mul_fib (s + 1) :
            (kPell 4 (s + 1) : ℝ) = (2 : ℝ) ^ (s + 1 - 1) * (Nat.fib (s + 1) : ℝ))
        have hQ_l : (kPellLucas 4 (l + 1) : ℝ) = (2 : ℝ) ^ (l + 1) * (lucas (l + 1) : ℝ) := by
          exact_mod_cast kPellLucas_four_eq_two_pow_mul_lucas (l + 1)
        have hQ_s : (kPellLucas 4 (s + 1) : ℝ) = (2 : ℝ) ^ (s + 1) * (lucas (s + 1) : ℝ) := by
          exact_mod_cast kPellLucas_four_eq_two_pow_mul_lucas (s + 1)
        have hdelta : deltaK 4 = 2 * Real.sqrt 5 := by
          rw [deltaK_def]
          norm_num
        have hexp : (((m + 1 : ℕ) : ℤ) - 1) = (m : ℤ) := by omega
        simp only [hexp, zpow_natCast] at h ⊢
        rw [hP_lnr, hP_l, hP_s, hQ_l, hQ_s, hdelta] at h
        have hfun :
            (fun x : ℝ ↦
              (((m + 1 : ℕ) : ℝ) * ((2 : ℝ) ^ l * (Nat.fib (l + 1) : ℝ)) *
                    ((2 : ℝ) ^ (s + 1) * (lucas (s + 1) : ℝ)) +
                  ((2 : ℝ) ^ s * (Nat.fib (s + 1) : ℝ)) *
                    ((2 : ℝ) ^ (l + 1) * (lucas (l + 1) : ℝ)) +
                  (((m + 1 : ℕ) : ℝ) + 1) * (2 * Real.sqrt 5) *
                    ((2 : ℝ) ^ l * (Nat.fib (l + 1) : ℝ)) *
                    ((2 : ℝ) ^ s * (Nat.fib (s + 1) : ℝ)) * x) *
                ((2 : ℝ) ^ (l + 1) * (lucas (l + 1) : ℝ) +
                  2 * Real.sqrt 5 * ((2 : ℝ) ^ l * (Nat.fib (l + 1) : ℝ)) * x) ^ m) =
            (fun x : ℝ ↦
              ((2 : ℝ) ^ (l + s + 1) * ((2 : ℝ) ^ (l + 1)) ^ m) *
                ((((m + 1 : ℕ) : ℝ) * (Nat.fib (l + 1) : ℝ) * (lucas (s + 1) : ℝ) +
                    (Nat.fib (s + 1) : ℝ) * (lucas (l + 1) : ℝ) +
                    Real.sqrt 5 * (((m + 1 : ℕ) : ℝ) + 1) *
                      (Nat.fib (l + 1) : ℝ) * (Nat.fib (s + 1) : ℝ) * x) *
                  ((lucas (l + 1) : ℝ) + Real.sqrt 5 * (Nat.fib (l + 1) : ℝ) * x) ^ m)) := by
          funext x
          have hlin1 :
              ((m + 1 : ℕ) : ℝ) * ((2 : ℝ) ^ l * (Nat.fib (l + 1) : ℝ)) *
                  ((2 : ℝ) ^ (s + 1) * (lucas (s + 1) : ℝ)) +
                ((2 : ℝ) ^ s * (Nat.fib (s + 1) : ℝ)) *
                  ((2 : ℝ) ^ (l + 1) * (lucas (l + 1) : ℝ)) +
                (((m + 1 : ℕ) : ℝ) + 1) * (2 * Real.sqrt 5) *
                  ((2 : ℝ) ^ l * (Nat.fib (l + 1) : ℝ)) *
                  ((2 : ℝ) ^ s * (Nat.fib (s + 1) : ℝ)) * x =
              (2 : ℝ) ^ (l + s + 1) *
                (((m + 1 : ℕ) : ℝ) * (Nat.fib (l + 1) : ℝ) * (lucas (s + 1) : ℝ) +
                  (Nat.fib (s + 1) : ℝ) * (lucas (l + 1) : ℝ) +
                  Real.sqrt 5 * (((m + 1 : ℕ) : ℝ) + 1) *
                    (Nat.fib (l + 1) : ℝ) * (Nat.fib (s + 1) : ℝ) * x) := by
            have hp1 : (2 : ℝ) ^ l * (2 : ℝ) ^ (s + 1) = (2 : ℝ) ^ (l + s + 1) := by
              rw [← pow_add]
              ring_nf
            have hp2 : (2 : ℝ) ^ s * (2 : ℝ) ^ (l + 1) = (2 : ℝ) ^ (l + s + 1) := by
              rw [← pow_add]
              ring_nf
            have hp3 : 2 * ((2 : ℝ) ^ l * (2 : ℝ) ^ s) = (2 : ℝ) ^ (l + s + 1) := by
              rw [← pow_add, pow_succ]
              ring
            calc
              ((m + 1 : ℕ) : ℝ) * ((2 : ℝ) ^ l * (Nat.fib (l + 1) : ℝ)) *
                  ((2 : ℝ) ^ (s + 1) * (lucas (s + 1) : ℝ)) +
                ((2 : ℝ) ^ s * (Nat.fib (s + 1) : ℝ)) *
                  ((2 : ℝ) ^ (l + 1) * (lucas (l + 1) : ℝ)) +
                (((m + 1 : ℕ) : ℝ) + 1) * (2 * Real.sqrt 5) *
                  ((2 : ℝ) ^ l * (Nat.fib (l + 1) : ℝ)) *
                  ((2 : ℝ) ^ s * (Nat.fib (s + 1) : ℝ)) * x
                = ((2 : ℝ) ^ l * (2 : ℝ) ^ (s + 1)) *
                      (((m + 1 : ℕ) : ℝ) * (Nat.fib (l + 1) : ℝ) * (lucas (s + 1) : ℝ)) +
                    ((2 : ℝ) ^ s * (2 : ℝ) ^ (l + 1)) *
                      ((Nat.fib (s + 1) : ℝ) * (lucas (l + 1) : ℝ)) +
                    (2 * ((2 : ℝ) ^ l * (2 : ℝ) ^ s)) *
                      (Real.sqrt 5 * (((m + 1 : ℕ) : ℝ) + 1) *
                        (Nat.fib (l + 1) : ℝ) * (Nat.fib (s + 1) : ℝ) * x) := by ring
              _ = _ := by rw [hp1, hp2, hp3]; ring
          have hlin2 :
              (2 : ℝ) ^ (l + 1) * (lucas (l + 1) : ℝ) +
                2 * Real.sqrt 5 * ((2 : ℝ) ^ l * (Nat.fib (l + 1) : ℝ)) * x =
              (2 : ℝ) ^ (l + 1) *
                ((lucas (l + 1) : ℝ) + Real.sqrt 5 * (Nat.fib (l + 1) : ℝ) * x) := by ring
          rw [hlin1, hlin2, mul_pow]
          ring
        rw [hfun, intervalIntegral.integral_const_mul] at h
        have hpow_ne : (2 : ℝ) ^ ((l + 1) * (m + 1) + (s + 1) - 1) ≠ 0 :=
          pow_ne_zero _ two_ne_zero
        have hpow_eq :
            (2 : ℝ) ^ ((l + 1) * (m + 1) + (s + 1) - 1) =
              (2 : ℝ) ^ (l + s + 1) * ((2 : ℝ) ^ (l + 1)) ^ m := by
          rw [← pow_mul, ← pow_add]
          congr 1
          have hmul : (l + 1) * (m + 1) + (s + 1) = (l + s + 1 + (l + 1) * m) + 1 := by ring
          rw [hmul, Nat.add_sub_cancel]
        apply mul_left_cancel₀ hpow_ne
        rw [h, hpow_eq]
        ring

/-! ### Theorem 3.11 and Corollaries 3.12 and 3.13 -/

/-- **Theorem 3.11**:
For non-negative integers $k, \ell, n, r$ with $k \neq 0$,
$$Q_{k,\ell n+r} = \frac{1}{2^{n+1}} \int_{-1}^{1}
  \left(n \Delta_k^2 P_{k,\ell} P_{k,r} + Q_{k,\ell} Q_{k,r} +
    (n+1)\Delta_k P_{k,\ell} Q_{k,r} x\right)
  \left(Q_{k,\ell} + \Delta_k P_{k,\ell} x\right)^{n-1}\,dx.$$ -/
theorem kPellLucas_mul_add_eq_integral {k : ℕ} (hk : k ≠ 0) (ℓ n r : ℕ) :
    (kPellLucas k (ℓ * n + r) : ℝ) =
      (1 / (2 : ℝ) ^ (n + 1)) *
        ∫ x in (-1 : ℝ)..1,
          ((n : ℝ) * deltaK k ^ 2 * (kPell k ℓ : ℝ) * (kPell k r : ℝ) +
              (kPellLucas k ℓ : ℝ) * (kPellLucas k r : ℝ) +
              ((n : ℝ) + 1) * deltaK k * (kPell k ℓ : ℝ) * (kPellLucas k r : ℝ) * x) *
            ((kPellLucas k ℓ : ℝ) + deltaK k * (kPell k ℓ : ℝ) * x) ^ ((n : ℤ) - 1) := by
  cases n with
  | zero =>
    cases ℓ with
    | zero =>
      simp [sub_neg_eq_add]
      ring
    | succ l =>
      have hP_pos : (0 : ℝ) < (kPell k (l + 1) : ℝ) := by
        exact_mod_cast kPell_pos hk (Nat.succ_ne_zero l)
      have hdelta_pos : 0 < deltaK k := deltaK_pos k
      have hb : deltaK k * (kPell k (l + 1) : ℝ) ≠ 0 := by positivity
      have h0 : ((0 : ℤ) - 1) = -1 := by omega
      simp only [Nat.mul_zero, Nat.cast_zero, zero_mul, zero_add, one_mul, pow_one, h0]
      have hfun :
          (fun x : ℝ ↦
            ((kPellLucas k (l + 1) : ℝ) * (kPellLucas k r : ℝ) +
                deltaK k * (kPell k (l + 1) : ℝ) * (kPellLucas k r : ℝ) * x) *
              ((kPellLucas k (l + 1) : ℝ) + deltaK k * (kPell k (l + 1) : ℝ) * x) ^ (-1 : ℤ)) =
          (fun x : ℝ ↦
            (kPellLucas k r : ℝ) *
              (((kPellLucas k (l + 1) : ℝ) + deltaK k * (kPell k (l + 1) : ℝ) * x) *
                ((kPellLucas k (l + 1) : ℝ) + deltaK k * (kPell k (l + 1) : ℝ) * x) ^
                  (-1 : ℤ))) := by
        funext x
        ring
      rw [hfun, intervalIntegral.integral_const_mul,
        integral_affine_mul_zpow_neg_one' (kPellLucas k (l + 1) : ℝ)
          (deltaK k * (kPell k (l + 1) : ℝ)) hb]
      ring
  | succ m =>
    have hadd : (kPellLucas k (ℓ * (m + 1) + r) : ℝ) =
        (1 / 2 : ℝ) * ((kPellLucas k (ℓ * (m + 1)) : ℝ) * (kPellLucas k r : ℝ) +
          deltaK k ^ 2 * (kPell k (ℓ * (m + 1)) : ℝ) * (kPell k r : ℝ)) := by
      have h2 := two_mul_kPellLucas_add k (ℓ * (m + 1)) r
      rw [← deltaK_sq k] at h2
      linarith
    have hP := kPell_mul_eq_integral hk ℓ (m + 1)
    have hQ := kPellLucas_mul_eq_integral hk ℓ (m + 1)
    have hexp : (((m + 1 : ℕ) : ℤ) - 1) = (m : ℤ) := by omega
    simp only [hexp, zpow_natCast] at hP hQ ⊢
    rw [hadd, hQ, hP]
    let f₁ : ℝ → ℝ := fun x ↦
      ((kPellLucas k ℓ : ℝ) + (((m + 1 : ℕ) : ℝ) + 1) * deltaK k * (kPell k ℓ : ℝ) * x) *
        (kPellLucas k r : ℝ) *
        ((kPellLucas k ℓ : ℝ) + deltaK k * (kPell k ℓ : ℝ) * x) ^ m
    let f₂ : ℝ → ℝ := fun x ↦
      (((m + 1 : ℕ) : ℝ) * deltaK k ^ 2 * (kPell k ℓ : ℝ) * (kPell k r : ℝ)) *
        ((kPellLucas k ℓ : ℝ) + deltaK k * (kPell k ℓ : ℝ) * x) ^ m
    have hf₁_int : IntervalIntegrable f₁ MeasureTheory.volume (-1 : ℝ) 1 :=
      (Continuous.mul
        (Continuous.mul
          (continuous_const.add (continuous_const.mul continuous_id))
          continuous_const)
        (Continuous.pow (continuous_const.add (continuous_const.mul continuous_id))
          m)).intervalIntegrable (-1) 1
    have hf₂_int : IntervalIntegrable f₂ MeasureTheory.volume (-1 : ℝ) 1 :=
      (Continuous.mul continuous_const
        (Continuous.pow (continuous_const.add (continuous_const.mul continuous_id))
          m)).intervalIntegrable (-1) 1
    have hterm1 :
        (1 / (2 : ℝ) ^ (m + 1)) *
            (∫ x in (-1 : ℝ)..1,
              ((kPellLucas k ℓ : ℝ) +
                  2 * (((m + 1 : ℕ) : ℝ) + 1) * Real.sqrt (1 + (k : ℝ)) * (kPell k ℓ : ℝ) * x) *
                ((kPellLucas k ℓ : ℝ) + 2 * Real.sqrt (1 + (k : ℝ)) * (kPell k ℓ : ℝ) * x) ^ m) *
            (kPellLucas k r : ℝ) =
          (1 / (2 : ℝ) ^ (m + 1)) * ∫ x in (-1 : ℝ)..1, f₁ x := by
      have h1 :
          (∫ x in (-1 : ℝ)..1,
            ((kPellLucas k ℓ : ℝ) +
                2 * (((m + 1 : ℕ) : ℝ) + 1) * Real.sqrt (1 + (k : ℝ)) * (kPell k ℓ : ℝ) * x) *
              ((kPellLucas k ℓ : ℝ) + 2 * Real.sqrt (1 + (k : ℝ)) * (kPell k ℓ : ℝ) * x) ^ m) =
          ∫ x in (-1 : ℝ)..1,
            ((kPellLucas k ℓ : ℝ) + (((m + 1 : ℕ) : ℝ) + 1) * deltaK k * (kPell k ℓ : ℝ) * x) *
              ((kPellLucas k ℓ : ℝ) + deltaK k * (kPell k ℓ : ℝ) * x) ^ m := by
        refine intervalIntegral.integral_congr fun x _ ↦ ?_
        rw [deltaK_def]
        ring
      have hcomm :
          (∫ x in (-1 : ℝ)..1, f₁ x) =
            (kPellLucas k r : ℝ) *
              ∫ x in (-1 : ℝ)..1,
                ((kPellLucas k ℓ : ℝ) + (((m + 1 : ℕ) : ℝ) + 1) * deltaK k * (kPell k ℓ : ℝ) * x) *
                  ((kPellLucas k ℓ : ℝ) + deltaK k * (kPell k ℓ : ℝ) * x) ^ m := by
        have hfun : f₁ = fun x ↦
            (kPellLucas k r : ℝ) *
              (((kPellLucas k ℓ : ℝ) + (((m + 1 : ℕ) : ℝ) + 1) * deltaK k * (kPell k ℓ : ℝ) * x) *
                ((kPellLucas k ℓ : ℝ) + deltaK k * (kPell k ℓ : ℝ) * x) ^ m) := by
          funext x
          dsimp [f₁]
          ring
        rw [hfun, intervalIntegral.integral_const_mul]
      rw [h1, hcomm]
      ring
    have hterm2 :
        deltaK k ^ 2 *
            (((m + 1 : ℕ) : ℝ) * (kPell k ℓ : ℝ) / (2 : ℝ) ^ (m + 1) *
              ∫ x in (-1 : ℝ)..1,
                ((kPellLucas k ℓ : ℝ) + 2 * Real.sqrt (1 + (k : ℝ)) * (kPell k ℓ : ℝ) * x) ^ m) *
            (kPell k r : ℝ) =
          (1 / (2 : ℝ) ^ (m + 1)) * ∫ x in (-1 : ℝ)..1, f₂ x := by
      have h2 :
          (∫ x in (-1 : ℝ)..1,
            ((kPellLucas k ℓ : ℝ) + 2 * Real.sqrt (1 + (k : ℝ)) * (kPell k ℓ : ℝ) * x) ^ m) =
          ∫ x in (-1 : ℝ)..1, ((kPellLucas k ℓ : ℝ) + deltaK k * (kPell k ℓ : ℝ) * x) ^ m := by
        simp [deltaK_def]
      rw [h2]
      dsimp [f₂]
      rw [intervalIntegral.integral_const_mul]
      ring
    rw [hterm1, hterm2, ← mul_add, ← intervalIntegral.integral_add hf₁_int hf₂_int]
    have hpow2 : (1 / 2 : ℝ) * (1 / (2 : ℝ) ^ (m + 1)) = 1 / (2 : ℝ) ^ (m + 2) := by
      rw [pow_succ]
      ring
    rw [← mul_assoc, hpow2]
    congr 1
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    dsimp [f₁, f₂]
    ring

/-- **Corollary 3.12** (\cite{ANil2024}, Theorem 3.6):
For non-negative integers $\ell, n, r$,
$$Q_{\ell n+r} = \frac{1}{2^{n+1}} \int_{-1}^{1}
  \left(8 n P_\ell P_r + Q_\ell Q_r + 2\sqrt{2}(n+1) P_\ell Q_r x\right)
  (Q_\ell + 2\sqrt{2}\, P_\ell x)^{n-1}\,dx.$$ -/
theorem pellLucas_mul_add_eq_integral (ℓ n r : ℕ) :
    (pellLucas (ℓ * n + r) : ℝ) =
      (1 / (2 : ℝ) ^ (n + 1)) *
        ∫ x in (-1 : ℝ)..1,
          (8 * (n : ℝ) * (pell ℓ : ℝ) * (pell r : ℝ) + (pellLucas ℓ : ℝ) * (pellLucas r : ℝ) +
              2 * Real.sqrt 2 * ((n : ℝ) + 1) * (pell ℓ : ℝ) * (pellLucas r : ℝ) * x) *
            ((pellLucas ℓ : ℝ) + 2 * Real.sqrt 2 * (pell ℓ : ℝ) * x) ^ ((n : ℤ) - 1) := by
  have h := kPellLucas_mul_add_eq_integral (by decide : (1 : ℕ) ≠ 0) ℓ n r
  simp only [pell_def, pellLucas_def, deltaK_def] at h ⊢
  rw [h]
  norm_num
  congr 1
  ext x
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  calc
    ((n : ℝ) * (2 * Real.sqrt 2) ^ 2 * (kPell 1 ℓ : ℝ) * (kPell 1 r : ℝ) +
        (kPellLucas 1 ℓ : ℝ) * (kPellLucas 1 r : ℝ) +
        ((n : ℝ) + 1) * (2 * Real.sqrt 2) * (kPell 1 ℓ : ℝ) * (kPellLucas 1 r : ℝ) * x) *
      ((kPellLucas 1 ℓ : ℝ) + 2 * Real.sqrt 2 * (kPell 1 ℓ : ℝ) * x) ^ ((n : ℤ) - 1)
      = ((n : ℝ) * (4 * Real.sqrt 2 ^ 2) * (kPell 1 ℓ : ℝ) * (kPell 1 r : ℝ) +
          (kPellLucas 1 ℓ : ℝ) * (kPellLucas 1 r : ℝ) +
          ((n : ℝ) + 1) * (2 * Real.sqrt 2) * (kPell 1 ℓ : ℝ) * (kPellLucas 1 r : ℝ) * x) *
        ((kPellLucas 1 ℓ : ℝ) + 2 * Real.sqrt 2 * (kPell 1 ℓ : ℝ) * x) ^ ((n : ℤ) - 1) := by ring
    _ = _ := by rw [hsq]; ring

/-- **Corollary 3.13** (\cite{Ste2022}, Theorem 2.4):
For non-negative integers $\ell, n, r$,
$$L_{\ell n+r} = \frac{1}{2^{n+1}} \int_{-1}^{1}
  \left(5 n F_\ell F_r + L_\ell L_r + \sqrt{5}(n+1) F_\ell L_r x\right)
  (L_\ell + \sqrt{5}\, F_\ell x)^{n-1}\,dx.$$ -/
theorem lucas_mul_add_eq_integral (ℓ n r : ℕ) :
    (lucas (ℓ * n + r) : ℝ) =
      (1 / (2 : ℝ) ^ (n + 1)) *
        ∫ x in (-1 : ℝ)..1,
          (5 * (n : ℝ) * (Nat.fib ℓ : ℝ) * (Nat.fib r : ℝ) + (lucas ℓ : ℝ) * (lucas r : ℝ) +
              Real.sqrt 5 * ((n : ℝ) + 1) * (Nat.fib ℓ : ℝ) * (lucas r : ℝ) * x) *
            ((lucas ℓ : ℝ) + Real.sqrt 5 * (Nat.fib ℓ : ℝ) * x) ^ ((n : ℤ) - 1) := by
  cases n with
  | zero =>
    cases ℓ with
    | zero =>
      simp [sub_neg_eq_add]
      ring
    | succ l =>
      have hF_pos : (0 : ℝ) < (Nat.fib (l + 1) : ℝ) := by
        exact_mod_cast Nat.fib_pos.mpr (Nat.succ_pos l)
      have hb : Real.sqrt 5 * (Nat.fib (l + 1) : ℝ) ≠ 0 := by positivity
      have h0 : ((0 : ℤ) - 1) = -1 := by omega
      simp only [Nat.mul_zero, Nat.cast_zero, zero_add, pow_one, h0]
      have hfun :
          (fun x : ℝ ↦
            (5 * 0 * (Nat.fib (l + 1) : ℝ) * (Nat.fib r : ℝ) +
                (lucas (l + 1) : ℝ) * (lucas r : ℝ) +
                Real.sqrt 5 * 1 * (Nat.fib (l + 1) : ℝ) * (lucas r : ℝ) * x) *
              ((lucas (l + 1) : ℝ) + Real.sqrt 5 * (Nat.fib (l + 1) : ℝ) * x) ^ (-1 : ℤ)) =
          (fun x : ℝ ↦
            (lucas r : ℝ) *
              (((lucas (l + 1) : ℝ) + Real.sqrt 5 * (Nat.fib (l + 1) : ℝ) * x) *
                ((lucas (l + 1) : ℝ) + Real.sqrt 5 * (Nat.fib (l + 1) : ℝ) * x) ^
                  (-1 : ℤ))) := by
        funext x
        ring
      rw [hfun, intervalIntegral.integral_const_mul,
        integral_affine_mul_zpow_neg_one' (lucas (l + 1) : ℝ)
          (Real.sqrt 5 * (Nat.fib (l + 1) : ℝ)) hb]
      ring
  | succ m =>
    cases ℓ with
    | zero =>
      have hexp : (((m + 1 : ℕ) : ℤ) - 1) = (m : ℤ) := by omega
      simp only [Nat.fib_zero, lucas_zero, Nat.cast_zero,
        Nat.cast_ofNat, mul_zero, zero_mul, zero_add, add_zero, hexp, zpow_natCast,
        intervalIntegral.integral_const, smul_eq_mul]
      have htwo : (1 : ℝ) - (-1 : ℝ) = 2 := by norm_num
      rw [htwo, pow_succ]
      field_simp [pow_ne_zero m (two_ne_zero : (2 : ℝ) ≠ 0)]
      ring
    | succ l =>
      cases r with
      | zero =>
        have h := lucas_mul_eq_integral (l + 1) (m + 1)
        have hexp : (((m + 1 : ℕ) : ℤ) - 1) = (m : ℤ) := by omega
        simp only [Nat.add_zero, Nat.fib_zero, lucas_zero, Nat.cast_zero, Nat.cast_ofNat,
          mul_zero, zero_add, hexp, zpow_natCast] at h ⊢
        have hfun :
            (fun x : ℝ ↦
              ((lucas (l + 1) : ℝ) * 2 +
                  Real.sqrt 5 * (((m + 1 : ℕ) : ℝ) + 1) * (Nat.fib (l + 1) : ℝ) * 2 * x) *
                ((lucas (l + 1) : ℝ) + Real.sqrt 5 * (Nat.fib (l + 1) : ℝ) * x) ^ m) =
            (fun x : ℝ ↦
              2 * (((lucas (l + 1) : ℝ) +
                  Real.sqrt 5 * (((m + 1 : ℕ) : ℝ) + 1) * (Nat.fib (l + 1) : ℝ) * x) *
                ((lucas (l + 1) : ℝ) + Real.sqrt 5 * (Nat.fib (l + 1) : ℝ) * x) ^ m)) := by
          funext x
          ring
        rw [hfun, intervalIntegral.integral_const_mul, h]
        rw [pow_succ]
        field_simp [pow_ne_zero (m + 1) (two_ne_zero : (2 : ℝ) ≠ 0)]
        ring
      | succ s =>
        have h := kPellLucas_mul_add_eq_integral (by decide : (4 : ℕ) ≠ 0) (l + 1) (m + 1) (s + 1)
        have hQ_lnr : (kPellLucas 4 ((l + 1) * (m + 1) + (s + 1)) : ℝ) =
            (2 : ℝ) ^ ((l + 1) * (m + 1) + (s + 1)) *
              (lucas ((l + 1) * (m + 1) + (s + 1)) : ℝ) := by
          exact_mod_cast kPellLucas_four_eq_two_pow_mul_lucas ((l + 1) * (m + 1) + (s + 1))
        have hP_l : (kPell 4 (l + 1) : ℝ) = (2 : ℝ) ^ l * (Nat.fib (l + 1) : ℝ) := by
          simpa using (by exact_mod_cast kPell_four_eq_two_pow_mul_fib (l + 1) :
            (kPell 4 (l + 1) : ℝ) = (2 : ℝ) ^ (l + 1 - 1) * (Nat.fib (l + 1) : ℝ))
        have hP_s : (kPell 4 (s + 1) : ℝ) = (2 : ℝ) ^ s * (Nat.fib (s + 1) : ℝ) := by
          simpa using (by exact_mod_cast kPell_four_eq_two_pow_mul_fib (s + 1) :
            (kPell 4 (s + 1) : ℝ) = (2 : ℝ) ^ (s + 1 - 1) * (Nat.fib (s + 1) : ℝ))
        have hQ_l : (kPellLucas 4 (l + 1) : ℝ) = (2 : ℝ) ^ (l + 1) * (lucas (l + 1) : ℝ) := by
          exact_mod_cast kPellLucas_four_eq_two_pow_mul_lucas (l + 1)
        have hQ_s : (kPellLucas 4 (s + 1) : ℝ) = (2 : ℝ) ^ (s + 1) * (lucas (s + 1) : ℝ) := by
          exact_mod_cast kPellLucas_four_eq_two_pow_mul_lucas (s + 1)
        have hdelta : deltaK 4 = 2 * Real.sqrt 5 := by
          rw [deltaK_def]
          norm_num
        have hexp : (((m + 1 : ℕ) : ℤ) - 1) = (m : ℤ) := by omega
        simp only [hexp, zpow_natCast] at h ⊢
        rw [hQ_lnr, hP_l, hP_s, hQ_l, hQ_s, hdelta] at h
        have hfun :
            (fun x : ℝ ↦
              (((m + 1 : ℕ) : ℝ) * (2 * Real.sqrt 5) ^ 2 *
                    ((2 : ℝ) ^ l * (Nat.fib (l + 1) : ℝ)) *
                    ((2 : ℝ) ^ s * (Nat.fib (s + 1) : ℝ)) +
                  ((2 : ℝ) ^ (l + 1) * (lucas (l + 1) : ℝ)) *
                    ((2 : ℝ) ^ (s + 1) * (lucas (s + 1) : ℝ)) +
                  (((m + 1 : ℕ) : ℝ) + 1) * (2 * Real.sqrt 5) *
                    ((2 : ℝ) ^ l * (Nat.fib (l + 1) : ℝ)) *
                    ((2 : ℝ) ^ (s + 1) * (lucas (s + 1) : ℝ)) * x) *
                ((2 : ℝ) ^ (l + 1) * (lucas (l + 1) : ℝ) +
                  2 * Real.sqrt 5 * ((2 : ℝ) ^ l * (Nat.fib (l + 1) : ℝ)) * x) ^ m) =
            (fun x : ℝ ↦
              ((2 : ℝ) ^ (l + s + 2) * ((2 : ℝ) ^ (l + 1)) ^ m) *
                ((5 * ((m + 1 : ℕ) : ℝ) * (Nat.fib (l + 1) : ℝ) * (Nat.fib (s + 1) : ℝ) +
                    (lucas (l + 1) : ℝ) * (lucas (s + 1) : ℝ) +
                    Real.sqrt 5 * (((m + 1 : ℕ) : ℝ) + 1) *
                      (Nat.fib (l + 1) : ℝ) * (lucas (s + 1) : ℝ) * x) *
                  ((lucas (l + 1) : ℝ) + Real.sqrt 5 * (Nat.fib (l + 1) : ℝ) * x) ^ m)) := by
          funext x
          have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
          have hlin1 :
              ((m + 1 : ℕ) : ℝ) * (2 * Real.sqrt 5) ^ 2 *
                  ((2 : ℝ) ^ l * (Nat.fib (l + 1) : ℝ)) *
                  ((2 : ℝ) ^ s * (Nat.fib (s + 1) : ℝ)) +
                ((2 : ℝ) ^ (l + 1) * (lucas (l + 1) : ℝ)) *
                  ((2 : ℝ) ^ (s + 1) * (lucas (s + 1) : ℝ)) +
                (((m + 1 : ℕ) : ℝ) + 1) * (2 * Real.sqrt 5) *
                  ((2 : ℝ) ^ l * (Nat.fib (l + 1) : ℝ)) *
                  ((2 : ℝ) ^ (s + 1) * (lucas (s + 1) : ℝ)) * x =
              (2 : ℝ) ^ (l + s + 2) *
                (5 * ((m + 1 : ℕ) : ℝ) * (Nat.fib (l + 1) : ℝ) * (Nat.fib (s + 1) : ℝ) +
                  (lucas (l + 1) : ℝ) * (lucas (s + 1) : ℝ) +
                  Real.sqrt 5 * (((m + 1 : ℕ) : ℝ) + 1) *
                    (Nat.fib (l + 1) : ℝ) * (lucas (s + 1) : ℝ) * x) := by
            have hp1 : 4 * ((2 : ℝ) ^ l * (2 : ℝ) ^ s) = (2 : ℝ) ^ (l + s + 2) := by
              rw [← pow_add, pow_succ, pow_succ]
              ring
            have hp2 : (2 : ℝ) ^ (l + 1) * (2 : ℝ) ^ (s + 1) = (2 : ℝ) ^ (l + s + 2) := by
              rw [← pow_add]
              ring_nf
            have hp3 : 2 * ((2 : ℝ) ^ l * (2 : ℝ) ^ (s + 1)) = (2 : ℝ) ^ (l + s + 2) := by
              rw [← pow_add, pow_succ]
              ring_nf
            calc
              ((m + 1 : ℕ) : ℝ) * (2 * Real.sqrt 5) ^ 2 *
                  ((2 : ℝ) ^ l * (Nat.fib (l + 1) : ℝ)) *
                  ((2 : ℝ) ^ s * (Nat.fib (s + 1) : ℝ)) +
                ((2 : ℝ) ^ (l + 1) * (lucas (l + 1) : ℝ)) *
                  ((2 : ℝ) ^ (s + 1) * (lucas (s + 1) : ℝ)) +
                (((m + 1 : ℕ) : ℝ) + 1) * (2 * Real.sqrt 5) *
                  ((2 : ℝ) ^ l * (Nat.fib (l + 1) : ℝ)) *
                  ((2 : ℝ) ^ (s + 1) * (lucas (s + 1) : ℝ)) * x
                = (4 * ((2 : ℝ) ^ l * (2 : ℝ) ^ s)) *
                      (Real.sqrt 5 ^ 2 * ((m + 1 : ℕ) : ℝ) *
                        (Nat.fib (l + 1) : ℝ) * (Nat.fib (s + 1) : ℝ)) +
                    ((2 : ℝ) ^ (l + 1) * (2 : ℝ) ^ (s + 1)) *
                      ((lucas (l + 1) : ℝ) * (lucas (s + 1) : ℝ)) +
                    (2 * ((2 : ℝ) ^ l * (2 : ℝ) ^ (s + 1))) *
                      (Real.sqrt 5 * (((m + 1 : ℕ) : ℝ) + 1) *
                        (Nat.fib (l + 1) : ℝ) * (lucas (s + 1) : ℝ) * x) := by ring
              _ = _ := by rw [hp1, hp2, hp3, hsq5]; ring
          have hlin2 :
              (2 : ℝ) ^ (l + 1) * (lucas (l + 1) : ℝ) +
                2 * Real.sqrt 5 * ((2 : ℝ) ^ l * (Nat.fib (l + 1) : ℝ)) * x =
              (2 : ℝ) ^ (l + 1) *
                ((lucas (l + 1) : ℝ) + Real.sqrt 5 * (Nat.fib (l + 1) : ℝ) * x) := by ring
          rw [hlin1, hlin2, mul_pow]
          ring
        rw [hfun, intervalIntegral.integral_const_mul] at h
        have hpow_ne : (2 : ℝ) ^ ((l + 1) * (m + 1) + (s + 1)) ≠ 0 :=
          pow_ne_zero _ two_ne_zero
        have hpow_eq :
            (2 : ℝ) ^ ((l + 1) * (m + 1) + (s + 1)) =
              (2 : ℝ) ^ (l + s + 2) * ((2 : ℝ) ^ (l + 1)) ^ m := by
          rw [← pow_mul, ← pow_add]
          congr 1
          ring
        apply mul_left_cancel₀ hpow_ne
        rw [h, hpow_eq]
        ring

end Papers.arxiv_2501_12577
