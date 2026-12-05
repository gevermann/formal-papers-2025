module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arya Chandran, K Vishnu Namboothiri, "Two
   identities involving Cohen-Ramanujan expansions", arXiv:2503.12027,
   https://arxiv.org/abs/2503.12027. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.NumberTheory.EulerProduct.Basic
public import Papers.arxiv_2503_12027.JordanExpansion
public import Papers.arxiv_2503_12027.ShiftedConvolution

import PaperLib.NumberTheory.EulerProduct.MoebiusFactor
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.NumberTheory.EulerProduct.DirichletLSeries

/-!
# Shifted Totient Asymptotics and Euler Product Evaluation

This module formalizes the local and global Euler-product constants, the diagonal Cohen–Ramanujan
series evaluation, the double-series divisor-weight summability, and the shifted totient asymptotic
identities from Section 1 and the second half of Section 2 of Arya Chandran and K. Vishnu
Namboothiri, *Two identities involving Cohen-Ramanujan expansions* (`arXiv:2503.12027`, under
standard Lean axioms):

1. **Local Euler factors and asymptotic Euler-product constant**: defines `cohenTotientDivFactor`,
   `cohenTotientNondivFactor`, `cohenTotientEulerConstant`, and the printed $p^{s-1}$ variant
   `cohenTotientStmtTypoConstant`, expresses the $p \mid m$ factor as a finite product over
   `m.primeFactors` when $1 \le m$ (`cohenTotientEulerConstant_eq_finset_prod_mul_tprod`), and
   proves unconditional multipliability and strict positivity (`cohenTotientEulerConstant_pos`,
   `cohenTotientEulerConstant_ne_zero`).
2. **Normalized Jordan–Ramanujan coefficients and diagonal Euler product**: defines
   `jordanRamanujanCoeff`, connects it to `HasCohenRamanujanExpansion` for `powerTotientDensity`
   and `HasPowCohenRamanujanExpansion` for $J_a(n) / n^a$, and evaluates the diagonal shifted
   series $\sum_{r=0}^\infty \widehat{f}_{s,a}(r)\,\widehat{f}_{s,b}(r)\,c_r^s(m^s k)$ as
   `cohenTotientEulerConstant s a b m` (`tsum_jordanRamanujanCoeff_mul_cohenRamanujanSum`).
3. **Double-series weight summability and repaired shifted asymptotics**: proves product
   divisor-weight summability for $a, b > 1 + s / 2$
   (`summable_weight_jordanRamanujanCoeff`), deduces the shifted `powerTotientDensity` asymptotics
   (`tendsto_inv_mul_powerTotientDensity_shifted`, `tendsto_ratio_powerTotientDensity_shifted`,
   `isEquivalent_powerTotientDensity_shifted`, and their $s > 1$, $h = m^s k$ specializations), and
   specializes $s = 1$ to establish the shifted Jordan totient asymptotics
   (`isEquivalent_jordanTotient_shifted`, `tendsto_ratio_jordanTotient_shifted`).
4. **Discrepancy counterexamples and intended-domain non-vacuity**: proves compiling counterexamples
   demonstrating both source discrepancies under all standing and local hypotheses, together with a
   joint intended-domain witness at $(s, a, b, m, k, h) = (2, 3, 4, 2, 3, 12)$
   (`asymptoticIdentity_intended_domain_witness`).

## Main declarations

- `Papers.arxiv_2503_12027.cohenTotientDivFactor`,
  `Papers.arxiv_2503_12027.cohenTotientNondivFactor`,
  `Papers.arxiv_2503_12027.cohenTotientEulerConstant`,
  `Papers.arxiv_2503_12027.cohenTotientStmtTypoConstant`
- `Papers.arxiv_2503_12027.cohenTotientEulerConstant_eq_finset_prod_mul_tprod`,
  `Papers.arxiv_2503_12027.cohenTotientEulerConstant_pos`,
  `Papers.arxiv_2503_12027.cohenTotientEulerConstant_ne_zero`,
  `Papers.arxiv_2503_12027.hasProd_cohenTotientEulerConstant`
- `Papers.arxiv_2503_12027.jordanRamanujanCoeff`,
  `Papers.arxiv_2503_12027.hasCohenRamanujanExpansion_powerTotientDensity`,
  `Papers.arxiv_2503_12027.hasPowCohenRamanujanExpansion_jordanTotient`,
  `Papers.arxiv_2503_12027.tsum_jordanRamanujanCoeff_mul_cohenRamanujanSum`,
  `Papers.arxiv_2503_12027.tsum_moebius_div_jordanTotient_mul_zeta_cohenRamanujanSum`
- `Papers.arxiv_2503_12027.summable_weight_jordanRamanujanCoeff`,
  `Papers.arxiv_2503_12027.summable_weight_moebius_div_jordanTotient_mul_zeta`
- `Papers.arxiv_2503_12027.isEquivalent_powerTotientDensity_shifted`,
  `Papers.arxiv_2503_12027.tendsto_ratio_powerTotientDensity_shifted`,
  `Papers.arxiv_2503_12027.isEquivalent_powerTotientDensity_shifted_of_gt_one`,
  `Papers.arxiv_2503_12027.tendsto_ratio_powerTotientDensity_shifted_of_gt_one`
- `Papers.arxiv_2503_12027.isEquivalent_jordanTotient_shifted`,
  `Papers.arxiv_2503_12027.tendsto_ratio_jordanTotient_shifted`,
  `Papers.arxiv_2503_12027.isEquivalent_jordanTotient_shifted_finset_prod`,
  `Papers.arxiv_2503_12027.tendsto_ratio_jordanTotient_shifted_finset_prod`
- `Papers.arxiv_2503_12027.jordanTotient_shifted_not_asymptotic_thm12_rhs`,
  `Papers.arxiv_2503_12027.powerTotientDensity_shifted_not_asymptotic_stmt_typo`,
  `Papers.arxiv_2503_12027.jordanTotient_shifted_not_asymptotic_stmt_typo`,
  `Papers.arxiv_2503_12027.asymptoticIdentity_intended_domain_witness`

## Source correspondence

- `2025-11-15-asymptotic-two-identities.tex`:
  - Theorem 1.2 (`\label{Asym-J_k}`, lines 119–130) and proof (lines 213–241):
    `cohenTotientDivFactor`, `cohenTotientNondivFactor`, `cohenTotientEulerConstant`,
    `cohenTotientStmtTypoConstant`, `cohenTotientEulerConstant_eq_finset_prod_mul_tprod`,
    `cohenTotientEulerConstant_pos`.
  - Proof of Theorem 1.2, double-series convergence (lines 215–225):
    `jordanRamanujanCoeff`, `summable_weight_jordanRamanujanCoeff`,
    `summable_weight_moebius_div_jordanTotient_mul_zeta`.
  - Proof of Theorem 1.2, diagonal Euler-product evaluation (lines 226–240):
    `tsum_jordanRamanujanCoeff_mul_cohenRamanujanSum`,
    `tsum_moebius_div_jordanTotient_mul_zeta_cohenRamanujanSum`.
  - Repaired Theorem 1.2 statements (`powerTotientDensity` for general $s \ge 1$ and $J_a(n) / n^a$
    via $s = 1$): `isEquivalent_powerTotientDensity_shifted`,
    `tendsto_ratio_powerTotientDensity_shifted`,
    `isEquivalent_powerTotientDensity_shifted_of_gt_one`,
    `tendsto_ratio_powerTotientDensity_shifted_of_gt_one`,
    `isEquivalent_jordanTotient_shifted`, `tendsto_ratio_jordanTotient_shifted`.

## Formalization Notes

- In Theorem 1.2 (`\label{Asym-J_k}`, `2025-11-15-asymptotic-two-identities.tex`, lines 125–130,
  proof lines 214–241), two separate discrepancies affect the displayed asymptotic formula:
   1. The proof (lines 215–228) applies Theorem 2.2, which requires direct
      Cohen–Ramanujan expansions $f(n) = \sum_r \widehat{f}(r)\,c_r^s(n)$, to the coefficients
      $\widehat{f}(r) = \frac{\mu(r)}{J_{s+a}(r)\,\zeta(s+a)}$ from Theorem 1.1, whose expansion
      uses $c_r^s(n^s)$ rather than $c_r^s(n)$. For
      $s > 1$, the direct series $\sum_r \widehat{f}(r)\,c_r^s(n)$ converges to
      `powerTotientDensity s a n` ($\prod_{p^s \mid n} (1 - p^{-a})$) rather than $J_a(n) / n^a$.
      Replacing $J_a(n) / n^a$ and $J_b(n + h) / (n + h)^b$ by `powerTotientDensity` gives
      `isEquivalent_powerTotientDensity_shifted`, whereas the shifted Jordan totient sum is
      independent of $s$ and is asymptotic to
      $N \cdot \mathrm{cohenTotientEulerConstant}\;1\;a\;b\;h$
      (`isEquivalent_jordanTotient_shifted`). At $s = 2, a = b = 3, m = k = h = 1$ (where $m = 1$
      has no prime divisors so the $p \mid m$ factor is trivial), all hypotheses of Theorem 1.2
      hold, yet the shifted Jordan totient sum fails both `Asymptotics.IsEquivalent` and ratio
      convergence to $1$ against the $s = 2$ right-hand side
      (`jordanTotient_shifted_not_asymptotic_thm12_rhs`).
   2. In the statement of Theorem 1.2 (line 128), the numerator in the $p \mid m$ Euler factor is
      printed as $p^{s-1}$, whereas line 238 of the proof evaluates $c_p^s(m^s) = p^s - 1$
      (`cohenTotientDivFactor`). At $s = 2, a = b = 3, m = 2, k = 1, h = 4$, all hypotheses of
      Theorem 1.2 hold and $2^{2-1} = 2 < 3 = 2^2 - 1$, so both the `powerTotientDensity` shifted
      sum and the `jordanTotient` shifted sum fail `Asymptotics.IsEquivalent` and ratio convergence
      to $1$ against `cohenTotientStmtTypoConstant 2 3 3 2`
      (`powerTotientDensity_shifted_not_asymptotic_stmt_typo`,
      `jordanTotient_shifted_not_asymptotic_stmt_typo`).
-/

@[expose] public section

namespace Papers.arxiv_2503_12027

open PaperLib
open scoped ArithmeticFunction.Moebius ArithmeticFunction.sigma Topology

/-! ### 1. Local Euler Factors and Asymptotic Euler-Product Constant -/

/-- Local Euler factor at primes $p \mid m$ for the shifted order-$s$ totient correlation constant:
$(1 - p^{-(s+a)})(1 - p^{-(s+b)}) + (p^s - 1) / p^{a+b+2s}$. -/
noncomputable def cohenTotientDivFactor (s a b p : ℕ) : ℝ :=
  (1 - 1 / (p : ℝ) ^ (s + a)) * (1 - 1 / (p : ℝ) ^ (s + b)) +
    (((p : ℝ) ^ s - 1) / (p : ℝ) ^ (a + b + 2 * s))

/-- Definitional expansion of `cohenTotientDivFactor`. -/
theorem cohenTotientDivFactor_def (s a b p : ℕ) :
    cohenTotientDivFactor s a b p =
      (1 - 1 / (p : ℝ) ^ (s + a)) * (1 - 1 / (p : ℝ) ^ (s + b)) +
        (((p : ℝ) ^ s - 1) / (p : ℝ) ^ (a + b + 2 * s)) :=
  rfl

/-- Local Euler factor at primes $p \nmid m$ for the shifted order-$s$ totient correlation constant:
$(1 - p^{-(s+a)})(1 - p^{-(s+b)}) - 1 / p^{a+b+2s}$. -/
noncomputable def cohenTotientNondivFactor (s a b p : ℕ) : ℝ :=
  (1 - 1 / (p : ℝ) ^ (s + a)) * (1 - 1 / (p : ℝ) ^ (s + b)) -
    1 / (p : ℝ) ^ (a + b + 2 * s)

/-- Definitional expansion of `cohenTotientNondivFactor`. -/
theorem cohenTotientNondivFactor_def (s a b p : ℕ) :
    cohenTotientNondivFactor s a b p =
      (1 - 1 / (p : ℝ) ^ (s + a)) * (1 - 1 / (p : ℝ) ^ (s + b)) -
        1 / (p : ℝ) ^ (a + b + 2 * s) :=
  rfl

/-- Global Euler-product asymptotic constant for shifted order-$s$ totient correlations at shift
base $m$, split into products over primes dividing $m$ and primes not dividing $m$. -/
noncomputable def cohenTotientEulerConstant (s a b m : ℕ) : ℝ :=
  (∏' p : {p : Nat.Primes // (p : ℕ) ∣ m}, cohenTotientDivFactor s a b p.1) *
    (∏' p : {p : Nat.Primes // ¬ ((p : ℕ) ∣ m)}, cohenTotientNondivFactor s a b p.1)

/-- Definitional expansion of `cohenTotientEulerConstant`. -/
theorem cohenTotientEulerConstant_def (s a b m : ℕ) :
    cohenTotientEulerConstant s a b m =
      (∏' p : {p : Nat.Primes // (p : ℕ) ∣ m}, cohenTotientDivFactor s a b p.1) *
        (∏' p : {p : Nat.Primes // ¬ ((p : ℕ) ∣ m)}, cohenTotientNondivFactor s a b p.1) :=
  rfl

/-- Variant of the Euler-product constant with $p^{s-1}$ in place of $p^s - 1$ in the local factor
over primes $p \mid m$. -/
noncomputable def cohenTotientStmtTypoConstant (s a b m : ℕ) : ℝ :=
  (∏' p : {p : Nat.Primes // (p : ℕ) ∣ m},
    ((1 - 1 / (p : ℝ) ^ (s + a)) * (1 - 1 / (p : ℝ) ^ (s + b)) +
      (p : ℝ) ^ (s - 1) / (p : ℝ) ^ (a + b + 2 * s))) *
    (∏' p : {p : Nat.Primes // ¬ ((p : ℕ) ∣ m)}, cohenTotientNondivFactor s a b p.1)

/-- Definitional expansion of `cohenTotientStmtTypoConstant`. -/
theorem cohenTotientStmtTypoConstant_def (s a b m : ℕ) :
    cohenTotientStmtTypoConstant s a b m =
      (∏' p : {p : Nat.Primes // (p : ℕ) ∣ m},
        ((1 - 1 / (p : ℝ) ^ (s + a)) * (1 - 1 / (p : ℝ) ^ (s + b)) +
          (p : ℝ) ^ (s - 1) / (p : ℝ) ^ (a + b + 2 * s))) *
        (∏' p : {p : Nat.Primes // ¬ ((p : ℕ) ∣ m)}, cohenTotientNondivFactor s a b p.1) :=
  rfl

/-- Algebraic simplification of `cohenTotientDivFactor` for $1 \le p$:
$\mathrm{cohenTotientDivFactor}\;s\;a\;b\;p = 1 - p^{-(s+a)} - p^{-(s+b)} + p^{-(a+b+s)}$. -/
theorem cohenTotientDivFactor_eq {s a b p : ℕ} (hp : 1 ≤ p) :
    cohenTotientDivFactor s a b p =
      1 - 1 / (p : ℝ) ^ (s + a) - 1 / (p : ℝ) ^ (s + b) + 1 / (p : ℝ) ^ (a + b + s) := by
  have hp_ne : (p : ℝ) ≠ 0 := by positivity
  have hps : (p : ℝ) ^ s ≠ 0 := pow_ne_zero s hp_ne
  have hpa : (p : ℝ) ^ a ≠ 0 := pow_ne_zero a hp_ne
  have hpb : (p : ℝ) ^ b ≠ 0 := pow_ne_zero b hp_ne
  rw [cohenTotientDivFactor_def, show a + b + 2 * s = a + b + s + s by omega,
    pow_add, pow_add, pow_add, pow_add, pow_add]
  field_simp
  ring

/-- Algebraic simplification of `cohenTotientNondivFactor` for $1 \le p$:
$\mathrm{cohenTotientNondivFactor}\;s\;a\;b\;p = 1 - p^{-(s+a)} - p^{-(s+b)}$. -/
theorem cohenTotientNondivFactor_eq {s a b p : ℕ} (hp : 1 ≤ p) :
    cohenTotientNondivFactor s a b p =
      1 - 1 / (p : ℝ) ^ (s + a) - 1 / (p : ℝ) ^ (s + b) := by
  have hp_ne : (p : ℝ) ≠ 0 := by positivity
  have hps : (p : ℝ) ^ s ≠ 0 := pow_ne_zero s hp_ne
  have hpa : (p : ℝ) ^ a ≠ 0 := pow_ne_zero a hp_ne
  have hpb : (p : ℝ) ^ b ≠ 0 := pow_ne_zero b hp_ne
  rw [cohenTotientNondivFactor_def, show a + b + 2 * s = (s + a) + (s + b) by omega,
    pow_add, pow_add, pow_add]
  field_simp
  ring

/-- For $1 \le m$, the infinite product over `{p : Nat.Primes // (p : ℕ) ∣ m}` in
`cohenTotientEulerConstant` reduces to the finite product over `m.primeFactors`. -/
theorem cohenTotientEulerConstant_eq_finset_prod_mul_tprod {s a b m : ℕ} (hm : 1 ≤ m) :
    cohenTotientEulerConstant s a b m =
      (∏ p ∈ m.primeFactors, cohenTotientDivFactor s a b p) *
        (∏' p : {p : Nat.Primes // ¬ ((p : ℕ) ∣ m)}, cohenTotientNondivFactor s a b p.1) := by
  rw [cohenTotientEulerConstant_def]
  congr 1
  let e : {p : ℕ // p ∈ m.primeFactors} ≃ {p : Nat.Primes // (p : ℕ) ∣ m} :=
    { toFun := fun q ↦
        ⟨⟨q.1, Nat.prime_of_mem_primeFactors q.2⟩, Nat.dvd_of_mem_primeFactors q.2⟩
      invFun := fun q ↦ ⟨(q.1 : ℕ), Nat.mem_primeFactors.mpr ⟨q.1.2, q.2, by omega⟩⟩
      left_inv := fun _ ↦ Subtype.ext rfl
      right_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl) }
  have ht := e.tprod_eq (fun q : {p : Nat.Primes // (p : ℕ) ∣ m} ↦ cohenTotientDivFactor s a b q.1)
  rw [← ht]
  exact Finset.tprod_subtype m.primeFactors (fun p ↦ cohenTotientDivFactor s a b p)

private lemma inv_pow_le_inv_sq_and_quarter {p k : ℕ} (hp : 2 ≤ p) (hk : 2 ≤ k) :
    1 / (p : ℝ) ^ k ≤ 1 / (p : ℝ) ^ 2 ∧ 1 / (p : ℝ) ^ 2 ≤ 1 / 4 := by
  have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (show 1 ≤ p by omega)
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hpow : (p : ℝ) ^ 2 ≤ (p : ℝ) ^ k := pow_le_pow_right₀ hp1 hk
  have hsq : (4 : ℝ) ≤ (p : ℝ) ^ 2 := by nlinarith
  exact ⟨one_div_le_one_div_of_le (by positivity) hpow,
    one_div_le_one_div_of_le (by norm_num) hsq⟩

private lemma divFactor_pos_and_norm_sub_one_le {s a b p : ℕ}
    (hsa : 2 ≤ s + a) (hsb : 2 ≤ s + b) (hp : 2 ≤ p) :
    0 < cohenTotientDivFactor s a b p ∧
      ‖cohenTotientDivFactor s a b p - 1‖ ≤ 2 / (p : ℝ) ^ 2 := by
  obtain ⟨ha_sq, hp_q⟩ := inv_pow_le_inv_sq_and_quarter hp hsa
  obtain ⟨hb_sq, _⟩ := inv_pow_le_inv_sq_and_quarter hp hsb
  have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (show 1 ≤ p by omega)
  have habs_le : 1 / (p : ℝ) ^ (a + b + s) ≤ 1 / (p : ℝ) ^ (s + a) :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ hp1 (by omega))
  have ha_pos : 0 < 1 / (p : ℝ) ^ (s + a) := by positivity
  have hb_pos : 0 < 1 / (p : ℝ) ^ (s + b) := by positivity
  have hsq_pos : 0 < 1 / (p : ℝ) ^ 2 := by positivity
  have habs_pos : 0 < 1 / (p : ℝ) ^ (a + b + s) := by positivity
  rw [cohenTotientDivFactor_eq (by omega), Real.norm_eq_abs,
    show 1 - 1 / (p : ℝ) ^ (s + a) - 1 / (p : ℝ) ^ (s + b) + 1 / (p : ℝ) ^ (a + b + s) - 1 =
      1 / (p : ℝ) ^ (a + b + s) - 1 / (p : ℝ) ^ (s + a) - 1 / (p : ℝ) ^ (s + b) by ring,
    show 2 / (p : ℝ) ^ 2 = 1 / (p : ℝ) ^ 2 + 1 / (p : ℝ) ^ 2 by ring]
  refine ⟨by linarith, abs_le.mpr ⟨by linarith, by linarith⟩⟩

private lemma nondivFactor_pos_and_norm_sub_one_le {s a b p : ℕ}
    (hsa : 2 ≤ s + a) (hsb : 2 ≤ s + b) (hp : 2 ≤ p) :
    0 < cohenTotientNondivFactor s a b p ∧
      ‖cohenTotientNondivFactor s a b p - 1‖ ≤ 2 / (p : ℝ) ^ 2 := by
  obtain ⟨ha_sq, hp_q⟩ := inv_pow_le_inv_sq_and_quarter hp hsa
  obtain ⟨hb_sq, _⟩ := inv_pow_le_inv_sq_and_quarter hp hsb
  have ha_pos : 0 < 1 / (p : ℝ) ^ (s + a) := by positivity
  have hb_pos : 0 < 1 / (p : ℝ) ^ (s + b) := by positivity
  rw [cohenTotientNondivFactor_eq (by omega), Real.norm_eq_abs,
    show 1 - 1 / (p : ℝ) ^ (s + a) - 1 / (p : ℝ) ^ (s + b) - 1 =
      -(1 / (p : ℝ) ^ (s + a) + 1 / (p : ℝ) ^ (s + b)) by ring,
    show 2 / (p : ℝ) ^ 2 = 1 / (p : ℝ) ^ 2 + 1 / (p : ℝ) ^ 2 by ring]
  refine ⟨by linarith, abs_le.mpr ⟨by linarith, by linarith⟩⟩

private lemma summable_two_div_prime_sq :
    Summable (fun p : Nat.Primes ↦ 2 / ((p : ℕ) : ℝ) ^ 2) := by
  have hnat : Summable (fun n : ℕ ↦ ((n : ℝ) ^ 2)⁻¹) :=
    Real.summable_nat_pow_inv.mpr (by decide : 1 < 2)
  exact ((hnat.comp_injective Subtype.val_injective).mul_left 2).congr fun p ↦
    (div_eq_mul_inv 2 (((p : ℕ) : ℝ) ^ 2)).symm

private lemma log_summable_and_multipliable_of_prime_bound {ι : Type*} (v : ι → Nat.Primes)
    (hv : Function.Injective v) {g : ι → ℝ} (hpos : ∀ i, 0 < g i)
    (hbound : ∀ i, ‖g i - 1‖ ≤ 2 / ((v i : ℕ) : ℝ) ^ 2) :
    Summable (fun i ↦ Real.log (g i)) ∧ Multipliable g ∧
      Real.exp (∑' i, Real.log (g i)) = ∏' i, g i ∧ 0 < ∏' i, g i := by
  have hdom : Summable (fun i : ι ↦ 2 / ((v i : ℕ) : ℝ) ^ 2) :=
    summable_two_div_prime_sq.comp_injective hv
  have hsub : Summable (fun i : ι ↦ g i - 1) := hdom.of_norm_bounded hbound
  have hlog : Summable (fun i : ι ↦ Real.log (g i)) :=
    (Real.summable_log_one_add_of_summable hsub).congr fun i ↦ by ring_nf
  have hmult : Multipliable g := Real.multipliable_of_summable_log hpos hlog
  have hexp : Real.exp (∑' i, Real.log (g i)) = ∏' i, g i :=
    Real.rexp_tsum_eq_tprod hpos hlog
  exact ⟨hlog, hmult, hexp, hexp ▸ Real.exp_pos _⟩

private lemma tprod_le_tprod_of_prime_bound {ι : Type*} (v : ι → Nat.Primes)
    (hv : Function.Injective v) {g₁ g₂ : ι → ℝ}
    (hpos₁ : ∀ i, 0 < g₁ i) (hle : ∀ i, g₁ i ≤ g₂ i)
    (hbound₁ : ∀ i, ‖g₁ i - 1‖ ≤ 2 / ((v i : ℕ) : ℝ) ^ 2)
    (hbound₂ : ∀ i, ‖g₂ i - 1‖ ≤ 2 / ((v i : ℕ) : ℝ) ^ 2) :
    (∏' i, g₁ i) ≤ ∏' i, g₂ i := by
  have hpos₂ : ∀ i, 0 < g₂ i := fun i ↦ (hpos₁ i).trans_le (hle i)
  obtain ⟨hlog₁, _, hexp₁, _⟩ := log_summable_and_multipliable_of_prime_bound v hv hpos₁ hbound₁
  obtain ⟨hlog₂, _, hexp₂, _⟩ := log_summable_and_multipliable_of_prime_bound v hv hpos₂ hbound₂
  rw [← hexp₁, ← hexp₂]
  exact Real.exp_le_exp.mpr (hlog₁.tsum_le_tsum (fun i ↦ Real.log_le_log (hpos₁ i) (hle i)) hlog₂)

private lemma tprod_lt_tprod_of_prime_bound {ι : Type*} (v : ι → Nat.Primes)
    (hv : Function.Injective v) {g₁ g₂ : ι → ℝ} {i₀ : ι}
    (hpos₁ : ∀ i, 0 < g₁ i) (hle : ∀ i, g₁ i ≤ g₂ i) (hlt : g₁ i₀ < g₂ i₀)
    (hbound₁ : ∀ i, ‖g₁ i - 1‖ ≤ 2 / ((v i : ℕ) : ℝ) ^ 2)
    (hbound₂ : ∀ i, ‖g₂ i - 1‖ ≤ 2 / ((v i : ℕ) : ℝ) ^ 2) :
    (∏' i, g₁ i) < ∏' i, g₂ i := by
  have hpos₂ : ∀ i, 0 < g₂ i := fun i ↦ (hpos₁ i).trans_le (hle i)
  obtain ⟨hlog₁, _, hexp₁, _⟩ := log_summable_and_multipliable_of_prime_bound v hv hpos₁ hbound₁
  obtain ⟨hlog₂, _, hexp₂, _⟩ := log_summable_and_multipliable_of_prime_bound v hv hpos₂ hbound₂
  rw [← hexp₁, ← hexp₂]
  exact Real.exp_lt_exp.mpr (hlog₁.tsum_lt_tsum
    (fun i ↦ Real.log_le_log (hpos₁ i) (hle i))
    (Real.log_lt_log (hpos₁ i₀) hlt) hlog₂)

/-- Multipliability of `cohenTotientDivFactor` over primes dividing $m$ whenever $2 \le s + a$ and
$2 \le s + b$. -/
theorem multipliable_cohenTotientDivFactor {s a b : ℕ} (hsa : 2 ≤ s + a) (hsb : 2 ≤ s + b)
    (m : ℕ) :
    Multipliable (fun p : {p : Nat.Primes // (p : ℕ) ∣ m} ↦ cohenTotientDivFactor s a b p.1) :=
  (log_summable_and_multipliable_of_prime_bound Subtype.val Subtype.val_injective
    (fun p ↦ (divFactor_pos_and_norm_sub_one_le hsa hsb p.1.2.two_le).1)
    (fun p ↦ (divFactor_pos_and_norm_sub_one_le hsa hsb p.1.2.two_le).2)).2.1

/-- Multipliability of `cohenTotientNondivFactor` over primes not dividing $m$ whenever
$2 \le s + a$ and $2 \le s + b$. -/
theorem multipliable_cohenTotientNondivFactor {s a b : ℕ} (hsa : 2 ≤ s + a) (hsb : 2 ≤ s + b)
    (m : ℕ) :
    Multipliable
      (fun p : {p : Nat.Primes // ¬ ((p : ℕ) ∣ m)} ↦ cohenTotientNondivFactor s a b p.1) :=
  (log_summable_and_multipliable_of_prime_bound Subtype.val Subtype.val_injective
    (fun p ↦ (nondivFactor_pos_and_norm_sub_one_le hsa hsb p.1.2.two_le).1)
    (fun p ↦ (nondivFactor_pos_and_norm_sub_one_le hsa hsb p.1.2.two_le).2)).2.1

/-- Single-`HasProd` Euler-product representation of `cohenTotientEulerConstant` over all primes
when $2 \le s + a$ and $2 \le s + b$. -/
theorem hasProd_cohenTotientEulerConstant {s a b : ℕ} (hsa : 2 ≤ s + a) (hsb : 2 ≤ s + b)
    (m : ℕ) :
    HasProd
      (fun p : Nat.Primes ↦
        if (p : ℕ) ∣ m then cohenTotientDivFactor s a b p else cohenTotientNondivFactor s a b p)
      (cohenTotientEulerConstant s a b m) := by
  have hp₁ := (hasProd_subtype_iff_mulIndicator
    (f := fun p : Nat.Primes ↦ cohenTotientDivFactor s a b p)
    (s := {p : Nat.Primes | (p : ℕ) ∣ m})).mp
    (multipliable_cohenTotientDivFactor hsa hsb m).hasProd
  have hp₂ := (hasProd_subtype_iff_mulIndicator
    (f := fun p : Nat.Primes ↦ cohenTotientNondivFactor s a b p)
    (s := {p : Nat.Primes | ¬ ((p : ℕ) ∣ m)})).mp
    (multipliable_cohenTotientNondivFactor hsa hsb m).hasProd
  rw [cohenTotientEulerConstant_def]
  refine (hp₁.mul hp₂).congr_fun fun p ↦ ?_
  by_cases hdvd : (p : ℕ) ∣ m <;> simp [hdvd]

/-- Strict positivity of `cohenTotientEulerConstant` whenever $2 \le s + a$ and $2 \le s + b$. -/
theorem cohenTotientEulerConstant_pos_of_add_ge_two {s a b : ℕ}
    (hsa : 2 ≤ s + a) (hsb : 2 ≤ s + b) (m : ℕ) :
    0 < cohenTotientEulerConstant s a b m := by
  rw [cohenTotientEulerConstant_def]
  exact mul_pos
    (log_summable_and_multipliable_of_prime_bound Subtype.val Subtype.val_injective
      (fun p ↦ (divFactor_pos_and_norm_sub_one_le hsa hsb p.1.2.two_le).1)
      (fun p ↦ (divFactor_pos_and_norm_sub_one_le hsa hsb p.1.2.two_le).2)).2.2.2
    (log_summable_and_multipliable_of_prime_bound Subtype.val Subtype.val_injective
      (fun p ↦ (nondivFactor_pos_and_norm_sub_one_le hsa hsb p.1.2.two_le).1)
      (fun p ↦ (nondivFactor_pos_and_norm_sub_one_le hsa hsb p.1.2.two_le).2)).2.2.2

/-- Strict positivity of `cohenTotientEulerConstant` for $1 \le s$, $1 \le a$, and $1 \le b$. -/
theorem cohenTotientEulerConstant_pos {s a b : ℕ} (hs : 1 ≤ s) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (m : ℕ) :
    0 < cohenTotientEulerConstant s a b m :=
  cohenTotientEulerConstant_pos_of_add_ge_two (by omega) (by omega) m

/-- Non-vanishing of `cohenTotientEulerConstant` for $1 \le s$, $1 \le a$, and $1 \le b$. -/
theorem cohenTotientEulerConstant_ne_zero {s a b : ℕ} (hs : 1 ≤ s) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (m : ℕ) :
    cohenTotientEulerConstant s a b m ≠ 0 :=
  (cohenTotientEulerConstant_pos hs ha hb m).ne'

/-! ### 2. Normalized Jordan–Ramanujan Coefficients and Diagonal Euler-Product Identity -/

/-- Normalized Cohen–Ramanujan expansion coefficient
$\widehat{f}_{s,a}(r) = \frac{\mu(r)}{J_{s+a}(r)\,\zeta(s + a)}$. -/
noncomputable def jordanRamanujanCoeff (s a r : ℕ) : ℂ :=
  (μ r : ℂ) /
    ((ArithmeticFunction.jordanTotient (s + a) r : ℂ) * riemannZeta ((s : ℂ) + (a : ℂ)))

/-- Definitional expansion of `jordanRamanujanCoeff`. -/
theorem jordanRamanujanCoeff_def (s a r : ℕ) :
    jordanRamanujanCoeff s a r =
      (μ r : ℂ) /
        ((ArithmeticFunction.jordanTotient (s + a) r : ℂ) * riemannZeta ((s : ℂ) + (a : ℂ))) :=
  rfl

/-- At modulus $r = 0$, `jordanRamanujanCoeff` vanishes identically. -/
@[simp]
theorem jordanRamanujanCoeff_zero_right (s a : ℕ) : jordanRamanujanCoeff s a 0 = 0 := by
  simp [jordanRamanujanCoeff_def]

/-- For $1 \le s$ and $1 \le a$, `powerTotientDensity s a` admits an absolutely convergent
direct-argument order-$s$ Cohen–Ramanujan expansion with coefficients `jordanRamanujanCoeff s a`. -/
theorem hasCohenRamanujanExpansion_powerTotientDensity {s a : ℕ} (hs : 1 ≤ s) (ha : 1 ≤ a) :
    HasCohenRamanujanExpansion s (fun n : ℕ ↦ (powerTotientDensity s a n : ℂ))
      (jordanRamanujanCoeff s a) := by
  rw [hasCohenRamanujanExpansion_iff]
  intro n hn
  simp_rw [jordanRamanujanCoeff_def]
  exact ⟨summable_norm_moebius_div_jordanTotient_mul_zeta_mul_cohenRamanujanSum hs ha hn,
    powerTotientDensity_eq_tsum hs ha hn⟩

/-- For $1 \le s$ and $1 \le a$, the normalized Jordan totient $n \mapsto J_a(n) / n^a$ admits an
absolutely convergent $s$-th-power-argument Cohen–Ramanujan expansion with coefficients
`jordanRamanujanCoeff s a`. -/
theorem hasPowCohenRamanujanExpansion_jordanTotient {s a : ℕ} (hs : 1 ≤ s) (ha : 1 ≤ a) :
    HasPowCohenRamanujanExpansion s
      (fun n : ℕ ↦ (ArithmeticFunction.jordanTotient a n : ℂ) / (n : ℂ) ^ a)
      (jordanRamanujanCoeff s a) := by
  rw [hasPowCohenRamanujanExpansion_iff]
  intro n hn
  have hns : 1 ≤ n ^ s := Nat.one_le_pow s n hn
  have hpow := powerTotientDensity_eq_tsum hs ha hns
  rw [powerTotientDensity_pow_eq_jordanTotient_div hs ha hn] at hpow
  simp_rw [jordanRamanujanCoeff_def]
  refine ⟨summable_norm_moebius_div_jordanTotient_mul_zeta_mul_cohenRamanujanSum hs ha hns, ?_⟩
  simpa only [Complex.ofReal_div, Complex.ofReal_natCast, Complex.ofReal_pow] using hpow

private lemma cohenRamanujanSum_pow_mul_isPowerFree_nat {s r m k : ℕ}
    (hs : 1 ≤ s) (hk : Nat.IsPowerFree s k) :
    Complex.cohenRamanujanSum s r (((m ^ s * k : ℕ) : ℤ)) =
      Complex.cohenRamanujanSum s r (((m ^ s : ℕ) : ℤ)) := by
  rcases eq_or_ne m 0 with rfl | hm0
  · simp [Nat.zero_pow (by omega : 0 < s)]
  · have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm0
    simpa only [Nat.cast_mul, Nat.cast_pow] using
      Complex.cohenRamanujanSum_mul_isPowerFree hs hk hm1

private lemma prime_factor_diag_identity {s a b m : ℕ} (hs : 1 ≤ s) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (p : Nat.Primes) :
    (((if (p : ℕ) ∣ m then cohenTotientDivFactor s a b p
        else cohenTotientNondivFactor s a b p : ℝ) : ℂ) *
      ((1 - ((p : ℕ) : ℂ) ^ (-((s : ℂ) + (a : ℂ))))⁻¹ *
        (1 - ((p : ℕ) : ℂ) ^ (-((s : ℂ) + (b : ℂ))))⁻¹)) =
      1 + Complex.cohenRamanujanSum s (p : ℕ) (((m ^ s : ℕ) : ℤ)) /
        (((((p : ℕ) : ℂ) ^ (s + a) - 1) * (((p : ℕ) : ℂ) ^ (s + b) - 1))) := by
  have hp : (p : ℕ).Prime := p.2
  have hp_ne : ((p : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hps_ne : ((p : ℕ) : ℂ) ^ s ≠ 0 := pow_ne_zero s hp_ne
  have hpa_ne : ((p : ℕ) : ℂ) ^ a ≠ 0 := pow_ne_zero a hp_ne
  have hpb_ne : ((p : ℕ) : ℂ) ^ b ≠ 0 := pow_ne_zero b hp_ne
  have hpsa_gt : 1 < (p : ℕ) ^ (s + a) := one_lt_pow₀ hp.one_lt (by omega)
  have hpsb_gt : 1 < (p : ℕ) ^ (s + b) := one_lt_pow₀ hp.one_lt (by omega)
  have hsub_a : ((p : ℕ) : ℂ) ^ s * ((p : ℕ) : ℂ) ^ a - 1 ≠ 0 := by
    rw [← pow_add]
    intro h0
    have hnat : (p : ℕ) ^ (s + a) = 1 := by exact_mod_cast sub_eq_zero.mp h0
    omega
  have hsub_b : ((p : ℕ) : ℂ) ^ s * ((p : ℕ) : ℂ) ^ b - 1 ≠ 0 := by
    rw [← pow_add]
    intro h0
    have hnat : (p : ℕ) ^ (s + b) = 1 := by exact_mod_cast sub_eq_zero.mp h0
    omega
  have h1_sub_a : (1 : ℂ) - 1 / (((p : ℕ) : ℂ) ^ s * ((p : ℕ) : ℂ) ^ a) ≠ 0 := by
    intro h0
    apply hsub_a
    have hmul := congrArg (· * (((p : ℕ) : ℂ) ^ s * ((p : ℕ) : ℂ) ^ a)) h0
    have hprod_ne : ((p : ℕ) : ℂ) ^ s * ((p : ℕ) : ℂ) ^ a ≠ 0 := mul_ne_zero hps_ne hpa_ne
    rw [sub_mul, one_mul, div_mul_cancel₀ _ hprod_ne, zero_mul] at hmul
    linear_combination hmul
  have h1_sub_b : (1 : ℂ) - 1 / (((p : ℕ) : ℂ) ^ s * ((p : ℕ) : ℂ) ^ b) ≠ 0 := by
    intro h0
    apply hsub_b
    have hmul := congrArg (· * (((p : ℕ) : ℂ) ^ s * ((p : ℕ) : ℂ) ^ b)) h0
    have hprod_ne : ((p : ℕ) : ℂ) ^ s * ((p : ℕ) : ℂ) ^ b ≠ 0 := mul_ne_zero hps_ne hpb_ne
    rw [sub_mul, one_mul, div_mul_cancel₀ _ hprod_ne, zero_mul] at hmul
    linear_combination hmul
  have hcpow_a : ((p : ℕ) : ℂ) ^ (-((s : ℂ) + (a : ℂ))) = 1 / ((p : ℕ) : ℂ) ^ (s + a) := by
    rw [← Nat.cast_add, Complex.cpow_neg, Complex.cpow_natCast, one_div]
  have hcpow_b : ((p : ℕ) : ℂ) ^ (-((s : ℂ) + (b : ℂ))) = 1 / ((p : ℕ) : ℂ) ^ (s + b) := by
    rw [← Nat.cast_add, Complex.cpow_neg, Complex.cpow_natCast, one_div]
  have hdvd_iff : (((p : ℕ) ^ s : ℕ) : ℤ) ∣ (((m ^ s : ℕ) : ℤ)) ↔ (p : ℕ) ∣ m := by
    rw [Int.natCast_dvd_natCast, Nat.pow_dvd_pow_iff (by omega)]
  rw [hcpow_a, hcpow_b, Complex.cohenRamanujanSum_prime hp (((m ^ s : ℕ) : ℤ))]
  by_cases hdvd : (p : ℕ) ∣ m
  · rw [ite_eq_left hdvd, ite_eq_left (hdvd_iff.mpr hdvd), cohenTotientDivFactor_def]
    push_cast
    rw [show a + b + 2 * s = a + b + s + s by omega, pow_add, pow_add, pow_add, pow_add, pow_add]
    field_simp
  · rw [ite_eq_right hdvd, ite_eq_right (mt hdvd_iff.mp hdvd), cohenTotientNondivFactor_def]
    push_cast
    rw [show a + b + 2 * s = a + b + s + s by omega, pow_add, pow_add, pow_add, pow_add, pow_add]
    field_simp
    ring

/-- **Diagonal Cohen–Ramanujan series evaluation**: for $1 \le s$, $1 \le a$, $1 \le b$, any
$m \in \mathbb{N}$, and any $s$-power-free $k$, the diagonal shifted series at $m^s k$ equals
`cohenTotientEulerConstant s a b m`. -/
theorem tsum_jordanRamanujanCoeff_mul_cohenRamanujanSum {s a b m k : ℕ}
    (hs : 1 ≤ s) (ha : 1 ≤ a) (hb : 1 ≤ b) (hk : Nat.IsPowerFree s k) :
    ∑' r : ℕ, jordanRamanujanCoeff s a r * jordanRamanujanCoeff s b r *
        Complex.cohenRamanujanSum s r (((m ^ s * k : ℕ) : ℤ)) =
      (cohenTotientEulerConstant s a b m : ℂ) := by
  let H : ℕ → ℂ := fun r ↦
    ((μ r : ℂ) ^ 2 * Complex.cohenRamanujanSum s r (((m ^ s : ℕ) : ℤ))) /
      ((ArithmeticFunction.jordanTotient (s + a) r : ℂ) *
        (ArithmeticFunction.jordanTotient (s + b) r : ℂ))
  have hterm : ∀ r : ℕ,
      jordanRamanujanCoeff s a r * jordanRamanujanCoeff s b r *
          Complex.cohenRamanujanSum s r (((m ^ s * k : ℕ) : ℤ)) =
        (riemannZeta ((s : ℂ) + (a : ℂ)) * riemannZeta ((s : ℂ) + (b : ℂ)))⁻¹ * H r := by
    intro r
    rw [cohenRamanujanSum_pow_mul_isPowerFree_nat hs hk, jordanRamanujanCoeff_def,
      jordanRamanujanCoeff_def]
    dsimp only [H]
    ring
  simp_rw [hterm, tsum_mul_left]
  have hH₀ : H 0 = 0 := by simp [H]
  have hH₁ : H 1 = 1 := by simp [H, Complex.cohenRamanujanSum_one_middle hs]
  have hH_mul : ∀ {x y : ℕ}, Nat.Coprime x y → H (x * y) = H x * H y := by
    intro x y hxy
    rcases eq_or_ne x 0 with rfl | hx0
    · simp [H]
    rcases eq_or_ne y 0 with rfl | hy0
    · simp [H]
    dsimp only [H]
    rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hxy,
      Complex.cohenRamanujanSum_mul_of_coprime hxy,
      (ArithmeticFunction.isMultiplicative_jordanTotient (s + a)).map_mul_of_coprime hxy,
      (ArithmeticFunction.isMultiplicative_jordanTotient (s + b)).map_mul_of_coprime hxy]
    push_cast
    ring
  have hH_sum : Summable (fun r : ℕ ↦ ‖H r‖) := by
    let C : ℝ := ‖riemannZeta ((s + a : ℕ) : ℂ)‖ * ‖riemannZeta ((s + b : ℕ) : ℂ)‖
    have hdom : Summable (fun r : ℕ ↦ C * (1 / (r : ℝ) ^ (a + b + s))) :=
      ((Real.summable_nat_pow_inv.mpr (by omega : 1 < a + b + s)).congr
        fun r ↦ (one_div _).symm).mul_left C
    refine hdom.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun r ↦ ?_
    rcases eq_or_ne r 0 with rfl | hr0
    · simp [H, C, zero_pow (by omega : a + b + s ≠ 0)]
    · have hr1 : 1 ≤ r := Nat.pos_of_ne_zero hr0
      have hμ : ‖(μ r : ℂ) ^ 2‖ ≤ 1 := by
        rw [norm_pow, Complex.norm_intCast]
        rcases ArithmeticFunction.moebius_eq_or r with h | h | h <;> simp [h]
      have hcr : ‖Complex.cohenRamanujanSum s r (((m ^ s : ℕ) : ℤ))‖ ≤ (r : ℝ) ^ s :=
        Complex.norm_cohenRamanujanSum_le s r _
      have hJa := norm_inv_jordanTotient_le_zeta_div_pow (m := s + a) (by omega) hr1
      have hJb := norm_inv_jordanTotient_le_zeta_div_pow (m := s + b) (by omega) hr1
      have hrew_norm : ‖H r‖ = ‖(μ r : ℂ) ^ 2‖ *
          ‖Complex.cohenRamanujanSum s r (((m ^ s : ℕ) : ℤ))‖ *
          ‖((ArithmeticFunction.jordanTotient (s + a) r : ℂ))⁻¹‖ *
          ‖((ArithmeticFunction.jordanTotient (s + b) r : ℂ))⁻¹‖ := by
        dsimp only [H]
        rw [div_eq_mul_inv, mul_inv, norm_mul, norm_mul, norm_mul]
        ring
      rw [hrew_norm]
      calc
        ‖(μ r : ℂ) ^ 2‖ * ‖Complex.cohenRamanujanSum s r (((m ^ s : ℕ) : ℤ))‖ *
            ‖((ArithmeticFunction.jordanTotient (s + a) r : ℂ))⁻¹‖ *
            ‖((ArithmeticFunction.jordanTotient (s + b) r : ℂ))⁻¹‖
          ≤ 1 * (r : ℝ) ^ s * (‖riemannZeta ((s + a : ℕ) : ℂ)‖ / (r : ℝ) ^ (s + a)) *
              (‖riemannZeta ((s + b : ℕ) : ℂ)‖ / (r : ℝ) ^ (s + b)) := by gcongr
        _ = C * (1 / (r : ℝ) ^ (a + b + s)) := by
            have hr_ne : (r : ℝ) ≠ 0 := by positivity
            have hrs : (r : ℝ) ^ s ≠ 0 := pow_ne_zero s hr_ne
            have hra : (r : ℝ) ^ a ≠ 0 := pow_ne_zero a hr_ne
            have hrb : (r : ℝ) ^ b ≠ 0 := pow_ne_zero b hr_ne
            dsimp only [C]
            rw [pow_add, pow_add, pow_add, pow_add]
            field_simp
  have hep := EulerProduct.eulerProduct_hasProd hH₁ hH_mul hH_sum hH₀
  have hep_prime : ∀ p : Nat.Primes,
      (∑' e : ℕ, H ((p : ℕ) ^ e)) =
        1 + Complex.cohenRamanujanSum s (p : ℕ) (((m ^ s : ℕ) : ℤ)) /
          (((((p : ℕ) : ℂ) ^ (s + a) - 1) * (((p : ℕ) : ℂ) ^ (s + b) - 1))) := by
    intro p
    have hp : (p : ℕ).Prime := p.2
    have hzero : ∀ e : ℕ, e ∉ ({0, 1} : Finset ℕ) → H ((p : ℕ) ^ e) = 0 := by
      intro e he
      have he0 : e ≠ 0 := fun h ↦ he (by simp [h])
      have he1 : e ≠ 1 := fun h ↦ he (by simp [h])
      dsimp only [H]
      rw [ArithmeticFunction.moebius_apply_prime_pow hp he0, ite_eq_right he1]
      simp
    have hJa_p : (ArithmeticFunction.jordanTotient (s + a) (p : ℕ) : ℂ) =
        ((p : ℕ) : ℂ) ^ (s + a) - 1 := by
      rw [ArithmeticFunction.jordanTotient_apply_prime hp,
        Nat.cast_sub (one_lt_pow₀ hp.one_lt (by omega)).le, Nat.cast_pow, Nat.cast_one]
    have hJb_p : (ArithmeticFunction.jordanTotient (s + b) (p : ℕ) : ℂ) =
        ((p : ℕ) : ℂ) ^ (s + b) - 1 := by
      rw [ArithmeticFunction.jordanTotient_apply_prime hp,
        Nat.cast_sub (one_lt_pow₀ hp.one_lt (by omega)).le, Nat.cast_pow, Nat.cast_one]
    rw [tsum_eq_sum hzero, Finset.sum_pair (by decide : (0 : ℕ) ≠ 1), pow_zero, pow_one, hH₁]
    dsimp only [H]
    rw [ArithmeticFunction.moebius_apply_prime hp, hJa_p, hJb_p]
    push_cast
    ring
  have hre_a : 1 < ((s : ℂ) + (a : ℂ)).re := by
    simp only [Complex.add_re, Complex.natCast_re]
    have hs' : (1 : ℝ) ≤ s := by exact_mod_cast hs
    have ha' : (1 : ℝ) ≤ a := by exact_mod_cast ha
    linarith
  have hre_b : 1 < ((s : ℂ) + (b : ℂ)).re := by
    simp only [Complex.add_re, Complex.natCast_re]
    have hs' : (1 : ℝ) ≤ s := by exact_mod_cast hs
    have hb' : (1 : ℝ) ≤ b := by exact_mod_cast hb
    linarith
  have hC_prod : HasProd
      (fun p : Nat.Primes ↦
        ((if (p : ℕ) ∣ m then cohenTotientDivFactor s a b p
          else cohenTotientNondivFactor s a b p : ℝ) : ℂ))
      (cohenTotientEulerConstant s a b m : ℂ) :=
    (hasProd_cohenTotientEulerConstant (by omega) (by omega) m).map
      Complex.ofRealHom.toMonoidHom Complex.continuous_ofReal
  have hζ_prod := (riemannZeta_eulerProduct_hasProd hre_a).mul
    (riemannZeta_eulerProduct_hasProd hre_b)
  have hcomb : HasProd (fun p : Nat.Primes ↦ ∑' e : ℕ, H ((p : ℕ) ^ e))
      ((cohenTotientEulerConstant s a b m : ℂ) *
        (riemannZeta ((s : ℂ) + (a : ℂ)) * riemannZeta ((s : ℂ) + (b : ℂ)))) :=
    (hC_prod.mul hζ_prod).congr_fun fun p ↦
      (hep_prime p).trans (prime_factor_diag_identity hs ha hb p).symm
  have htsum_eq : ∑' r : ℕ, H r =
      (cohenTotientEulerConstant s a b m : ℂ) *
        (riemannZeta ((s : ℂ) + (a : ℂ)) * riemannZeta ((s : ℂ) + (b : ℂ))) :=
    HasProd.unique hep hcomb
  have hζ_ne : riemannZeta ((s : ℂ) + (a : ℂ)) * riemannZeta ((s : ℂ) + (b : ℂ)) ≠ 0 :=
    mul_ne_zero (riemannZeta_ne_zero_of_one_lt_re hre_a)
      (riemannZeta_ne_zero_of_one_lt_re hre_b)
  rw [htsum_eq, ← mul_assoc, mul_comm _ (cohenTotientEulerConstant s a b m : ℂ), mul_assoc,
    inv_mul_cancel₀ hζ_ne, mul_one]

/-- Direct-formula statement of `tsum_jordanRamanujanCoeff_mul_cohenRamanujanSum` written
explicitly in terms of $\mu$, `jordanTotient`, and `riemannZeta`. -/
theorem tsum_moebius_div_jordanTotient_mul_zeta_cohenRamanujanSum {s a b m k : ℕ}
    (hs : 1 ≤ s) (ha : 1 ≤ a) (hb : 1 ≤ b) (hk : Nat.IsPowerFree s k) :
    ∑' r : ℕ,
        ((μ r : ℂ) /
          ((ArithmeticFunction.jordanTotient (s + a) r : ℂ) * riemannZeta ((s : ℂ) + (a : ℂ)))) *
        ((μ r : ℂ) /
          ((ArithmeticFunction.jordanTotient (s + b) r : ℂ) * riemannZeta ((s : ℂ) + (b : ℂ)))) *
        Complex.cohenRamanujanSum s r (((m ^ s * k : ℕ) : ℤ)) =
      (cohenTotientEulerConstant s a b m : ℂ) := by
  simpa only [jordanRamanujanCoeff_def] using
    tsum_jordanRamanujanCoeff_mul_cohenRamanujanSum hs ha hb hk

/-! ### 3. Double-Series Divisor-Weight Summability -/

private lemma single_factor_weight_le {s a r : ℕ} (hs : 1 ≤ s)
    (ha : 1 + (s : ℝ) / 2 < (a : ℝ)) :
    ‖jordanRamanujanCoeff s a r‖ * (((r ^ s : ℕ) : ℝ) ^ (1 / 2 : ℝ)) *
        (ArithmeticFunction.powDivisorCount s (r ^ s) : ℝ) ≤
      1 / (r : ℝ) ^ ((a : ℝ) - (s : ℝ) / 2) := by
  have hs_pos : (0 : ℝ) < s := by positivity
  have ha_gt_one : (1 : ℝ) < a := by linarith
  have ha2 : 2 ≤ a := by
    have hlt : 1 < a := by exact_mod_cast ha_gt_one
    omega
  rcases eq_or_ne r 0 with rfl | hr0
  · simp [Real.zero_rpow (by linarith : (a : ℝ) - (s : ℝ) / 2 ≠ 0)]
  · have hr1 : 1 ≤ r := Nat.pos_of_ne_zero hr0
    have hr_pos : 0 < (r : ℝ) := by positivity
    have hcoeff : ‖jordanRamanujanCoeff s a r‖ ≤ 1 / (r : ℝ) ^ (s + a) := by
      have h := norm_moebius_div_jordanTotient_mul_zeta_le (m := s + a) (by omega) r
      rw [ite_eq_right hr0, Nat.cast_add] at h
      simpa only [jordanRamanujanCoeff_def] using h
    have hτ : (ArithmeticFunction.powDivisorCount s (r ^ s) : ℝ) ≤ (r : ℝ) ^ s := by
      rw [ArithmeticFunction.powDivisorCount_pow_eq_sigma_zero hs r, ← Nat.cast_pow]
      exact Nat.cast_le.mpr ((sigma_zero_le_self r).trans (Nat.le_self_pow (by omega) r))
    calc
      ‖jordanRamanujanCoeff s a r‖ * (((r ^ s : ℕ) : ℝ) ^ (1 / 2 : ℝ)) *
          (ArithmeticFunction.powDivisorCount s (r ^ s) : ℝ)
        ≤ (1 / (r : ℝ) ^ (s + a)) * (((r ^ s : ℕ) : ℝ) ^ (1 / 2 : ℝ)) * (r : ℝ) ^ s := by
          gcongr
      _ = (r : ℝ) ^ (-((s : ℝ) + (a : ℝ))) * (r : ℝ) ^ ((s : ℝ) / 2) * (r : ℝ) ^ (s : ℝ) := by
          rw [one_div, ← Nat.cast_add, ← Real.rpow_natCast (r : ℝ) (s + a),
            ← Real.rpow_neg hr_pos.le, Nat.cast_add, Nat.cast_pow,
            ← Real.rpow_natCast (r : ℝ) s, ← Real.rpow_mul hr_pos.le, mul_one_div]
      _ = 1 / (r : ℝ) ^ ((a : ℝ) - (s : ℝ) / 2) := by
          rw [← Real.rpow_add hr_pos, ← Real.rpow_add hr_pos,
            show -((s : ℝ) + (a : ℝ)) + (s : ℝ) / 2 + (s : ℝ) = -((a : ℝ) - (s : ℝ) / 2) by ring,
            Real.rpow_neg hr_pos.le, one_div]

/-- **Double-series product divisor-weight summability**: for $1 \le s$ and exponents
$a, b > 1 + s / 2$, the shifted-convolution majorant weight for `jordanRamanujanCoeff` is summable
over $\mathbb{N} \times \mathbb{N}$. -/
theorem summable_weight_jordanRamanujanCoeff {s a b : ℕ} (hs : 1 ≤ s)
    (ha : 1 + (s : ℝ) / 2 < (a : ℝ)) (hb : 1 + (s : ℝ) / 2 < (b : ℝ)) :
    Summable (fun rt : ℕ × ℕ ↦
      ‖jordanRamanujanCoeff s a rt.1‖ * ‖jordanRamanujanCoeff s b rt.2‖ *
        (((rt.1 ^ s * rt.2 ^ s : ℕ) : ℝ) ^ (1 / 2 : ℝ)) *
        (ArithmeticFunction.powDivisorCount s (rt.1 ^ s) : ℝ) *
        (ArithmeticFunction.powDivisorCount s (rt.2 ^ s) : ℝ)) := by
  let u : ℕ → ℝ := fun r ↦ 1 / (r : ℝ) ^ ((a : ℝ) - (s : ℝ) / 2)
  let v : ℕ → ℝ := fun t ↦ 1 / (t : ℝ) ^ ((b : ℝ) - (s : ℝ) / 2)
  have hu : Summable u := Real.summable_one_div_nat_rpow.mpr (by linarith)
  have hv : Summable v := Real.summable_one_div_nat_rpow.mpr (by linarith)
  have hprod : Summable (fun rt : ℕ × ℕ ↦ u rt.1 * v rt.2) :=
    (summable_prod_of_nonneg fun rt ↦ mul_nonneg (by dsimp only [u]; positivity)
      (by dsimp only [v]; positivity)).mpr
      ⟨fun r ↦ hv.mul_left (u r), by simpa only [tsum_mul_left] using hu.mul_right (∑' t, v t)⟩
  refine hprod.of_nonneg_of_le (fun _ ↦ by positivity) fun ⟨r, t⟩ ↦ ?_
  have hsplit : (((r ^ s * t ^ s : ℕ) : ℝ) ^ (1 / 2 : ℝ)) =
      (((r ^ s : ℕ) : ℝ) ^ (1 / 2 : ℝ)) * (((t ^ s : ℕ) : ℝ) ^ (1 / 2 : ℝ)) := by
    rw [Nat.cast_mul, Real.mul_rpow (by positivity) (by positivity)]
  rw [hsplit]
  calc
    ‖jordanRamanujanCoeff s a r‖ * ‖jordanRamanujanCoeff s b t‖ *
        ((((r ^ s : ℕ) : ℝ) ^ (1 / 2 : ℝ)) * (((t ^ s : ℕ) : ℝ) ^ (1 / 2 : ℝ))) *
        (ArithmeticFunction.powDivisorCount s (r ^ s) : ℝ) *
        (ArithmeticFunction.powDivisorCount s (t ^ s) : ℝ)
      = (‖jordanRamanujanCoeff s a r‖ * (((r ^ s : ℕ) : ℝ) ^ (1 / 2 : ℝ)) *
          (ArithmeticFunction.powDivisorCount s (r ^ s) : ℝ)) *
        (‖jordanRamanujanCoeff s b t‖ * (((t ^ s : ℕ) : ℝ) ^ (1 / 2 : ℝ)) *
          (ArithmeticFunction.powDivisorCount s (t ^ s) : ℝ)) := by ring
    _ ≤ u r * v t :=
      mul_le_mul (single_factor_weight_le hs ha) (single_factor_weight_le hs hb)
        (by positivity) (by dsimp only [u]; positivity)

/-- Direct-formula counterpart of `summable_weight_jordanRamanujanCoeff`. -/
theorem summable_weight_moebius_div_jordanTotient_mul_zeta {s a b : ℕ} (hs : 1 ≤ s)
    (ha : 1 + (s : ℝ) / 2 < (a : ℝ)) (hb : 1 + (s : ℝ) / 2 < (b : ℝ)) :
    Summable (fun rt : ℕ × ℕ ↦
      ‖(μ rt.1 : ℂ) /
          ((ArithmeticFunction.jordanTotient (s + a) rt.1 : ℂ) *
            riemannZeta ((s : ℂ) + (a : ℂ)))‖ *
        ‖(μ rt.2 : ℂ) /
          ((ArithmeticFunction.jordanTotient (s + b) rt.2 : ℂ) *
            riemannZeta ((s : ℂ) + (b : ℂ)))‖ *
        (((rt.1 ^ s * rt.2 ^ s : ℕ) : ℝ) ^ (1 / 2 : ℝ)) *
        (ArithmeticFunction.powDivisorCount s (rt.1 ^ s) : ℝ) *
        (ArithmeticFunction.powDivisorCount s (rt.2 ^ s) : ℝ)) := by
  simpa only [jordanRamanujanCoeff_def] using summable_weight_jordanRamanujanCoeff hs ha hb

/-! ### 4. Repaired Shifted Asymptotics for `powerTotientDensity` and `jordanTotient` -/

private lemma one_le_of_one_add_half_lt {s a : ℕ} (ha : 1 + (s : ℝ) / 2 < (a : ℝ)) : 1 ≤ a := by
  have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg s
  have hgt : (1 : ℝ) < a := by linarith
  have hnat : 1 < a := by exact_mod_cast hgt
  omega

/-- **Cesàro shifted correlation limit for `powerTotientDensity`**: for $1 \le s$,
$a, b > 1 + s / 2$, $m \in \mathbb{N}$, and $s$-power-free $k$,
$$\lim_{N \to \infty} \frac{1}{N} \sum_{n=1}^N
  \mathrm{powerTotientDensity}(s, a, n)\,\mathrm{powerTotientDensity}(s, b, n + m^s k)
  = \mathrm{cohenTotientEulerConstant}(s, a, b, m).$$ -/
theorem tendsto_inv_mul_powerTotientDensity_shifted {s a b m k : ℕ}
    (hs : 1 ≤ s) (ha : 1 + (s : ℝ) / 2 < (a : ℝ)) (hb : 1 + (s : ℝ) / 2 < (b : ℝ))
    (hk : Nat.IsPowerFree s k) :
    Filter.Tendsto
      (fun N : ℕ ↦ (N : ℝ)⁻¹ *
        ∑ n ∈ Finset.Icc 1 N,
          powerTotientDensity s a n * powerTotientDensity s b (n + m ^ s * k))
      Filter.atTop (𝓝 (cohenTotientEulerConstant s a b m)) := by
  have ha1 : 1 ≤ a := one_le_of_one_add_half_lt ha
  have hb1 : 1 ≤ b := one_le_of_one_add_half_lt hb
  have hlim_c := tendsto_shifted_convolution_cohenRamanujan hs
    (hasCohenRamanujanExpansion_powerTotientDensity hs ha1)
    (hasCohenRamanujanExpansion_powerTotientDensity hs hb1)
    (summable_weight_jordanRamanujanCoeff hs ha hb) (m ^ s * k)
  rw [tsum_jordanRamanujanCoeff_mul_cohenRamanujanSum hs ha1 hb1 hk] at hlim_c
  have hre := (Complex.continuous_re.continuousAt.tendsto).comp hlim_c
  rw [Complex.ofReal_re] at hre
  refine hre.congr fun N ↦ ?_
  have hcast : (((N : ℝ)⁻¹ *
      ∑ n ∈ Finset.Icc 1 N,
        powerTotientDensity s a n * powerTotientDensity s b (n + m ^ s * k) : ℝ) : ℂ) =
      ((N : ℂ)⁻¹) * ∑ n ∈ Finset.Icc 1 N,
        (powerTotientDensity s a n : ℂ) * (powerTotientDensity s b (n + m ^ s * k) : ℂ) := by
    push_cast
    rfl
  dsimp only [Function.comp_def]
  rw [← hcast, Complex.ofReal_re]

/-- **Ratio-limit shifted correlation theorem for `powerTotientDensity`**: for $1 \le s$,
$a, b > 1 + s / 2$, $m \in \mathbb{N}$, and $s$-power-free $k$, the ratio of
$\sum_{n=1}^N \mathrm{powerTotientDensity}(s, a, n)\,\mathrm{powerTotientDensity}(s, b, n + m^s k)$
to $N \cdot \mathrm{cohenTotientEulerConstant}(s, a, b, m)$ converges to $1$. -/
theorem tendsto_ratio_powerTotientDensity_shifted {s a b m k : ℕ}
    (hs : 1 ≤ s) (ha : 1 + (s : ℝ) / 2 < (a : ℝ)) (hb : 1 + (s : ℝ) / 2 < (b : ℝ))
    (hk : Nat.IsPowerFree s k) :
    Filter.Tendsto
      (fun N : ℕ ↦
        (∑ n ∈ Finset.Icc 1 N,
          powerTotientDensity s a n * powerTotientDensity s b (n + m ^ s * k)) /
        ((N : ℝ) * cohenTotientEulerConstant s a b m))
      Filter.atTop (𝓝 1) := by
  have ha1 : 1 ≤ a := one_le_of_one_add_half_lt ha
  have hb1 : 1 ≤ b := one_le_of_one_add_half_lt hb
  set C := cohenTotientEulerConstant s a b m
  have hC : C ≠ 0 := cohenTotientEulerConstant_ne_zero hs ha1 hb1 m
  have hlim := (tendsto_inv_mul_powerTotientDensity_shifted (m := m) hs ha hb hk).mul_const C⁻¹
  rw [mul_inv_cancel₀ hC] at hlim
  refine hlim.congr fun N ↦ ?_
  rw [div_eq_mul_inv, mul_inv]
  ring

/-- **Asymptotic equivalence for shifted `powerTotientDensity` correlations**: for $1 \le s$,
$a, b > 1 + s / 2$, $m \in \mathbb{N}$, and $s$-power-free $k$,
$$\sum_{n=1}^N \mathrm{powerTotientDensity}(s, a, n)\,\mathrm{powerTotientDensity}(s, b, n + m^s k)
  \sim N \cdot \mathrm{cohenTotientEulerConstant}(s, a, b, m).$$ -/
theorem isEquivalent_powerTotientDensity_shifted {s a b m k : ℕ}
    (hs : 1 ≤ s) (ha : 1 + (s : ℝ) / 2 < (a : ℝ)) (hb : 1 + (s : ℝ) / 2 < (b : ℝ))
    (hk : Nat.IsPowerFree s k) :
    Asymptotics.IsEquivalent Filter.atTop
      (fun N : ℕ ↦ ∑ n ∈ Finset.Icc 1 N,
        powerTotientDensity s a n * powerTotientDensity s b (n + m ^ s * k))
      (fun N : ℕ ↦ (N : ℝ) * cohenTotientEulerConstant s a b m) :=
  Asymptotics.isEquivalent_of_tendsto_one (tendsto_ratio_powerTotientDensity_shifted hs ha hb hk)

/-- Specialization of `isEquivalent_powerTotientDensity_shifted` to $s > 1$ and $h = m^s k$. -/
theorem isEquivalent_powerTotientDensity_shifted_of_gt_one {s a b m k h : ℕ}
    (hs : 1 < s) (ha : 1 + (s : ℝ) / 2 < (a : ℝ)) (hb : 1 + (s : ℝ) / 2 < (b : ℝ))
    (hk : Nat.IsPowerFree s k) (hh : h = m ^ s * k) :
    Asymptotics.IsEquivalent Filter.atTop
      (fun N : ℕ ↦ ∑ n ∈ Finset.Icc 1 N,
        powerTotientDensity s a n * powerTotientDensity s b (n + h))
      (fun N : ℕ ↦ (N : ℝ) * cohenTotientEulerConstant s a b m) := by
  subst hh
  exact isEquivalent_powerTotientDensity_shifted (by omega) ha hb hk

/-- Specialization of `tendsto_ratio_powerTotientDensity_shifted` to $s > 1$ and $h = m^s k$. -/
theorem tendsto_ratio_powerTotientDensity_shifted_of_gt_one {s a b m k h : ℕ}
    (hs : 1 < s) (ha : 1 + (s : ℝ) / 2 < (a : ℝ)) (hb : 1 + (s : ℝ) / 2 < (b : ℝ))
    (hk : Nat.IsPowerFree s k) (hh : h = m ^ s * k) :
    Filter.Tendsto
      (fun N : ℕ ↦
        (∑ n ∈ Finset.Icc 1 N,
          powerTotientDensity s a n * powerTotientDensity s b (n + h)) /
        ((N : ℝ) * cohenTotientEulerConstant s a b m))
      Filter.atTop (𝓝 1) := by
  subst hh
  exact tendsto_ratio_powerTotientDensity_shifted (by omega) ha hb hk

/-- Finite-prime-factor product form of `isEquivalent_powerTotientDensity_shifted` when
$1 \le m$. -/
theorem isEquivalent_powerTotientDensity_shifted_finset_prod {s a b m k : ℕ}
    (hs : 1 ≤ s) (ha : 1 + (s : ℝ) / 2 < (a : ℝ)) (hb : 1 + (s : ℝ) / 2 < (b : ℝ))
    (hm : 1 ≤ m) (hk : Nat.IsPowerFree s k) :
    Asymptotics.IsEquivalent Filter.atTop
      (fun N : ℕ ↦ ∑ n ∈ Finset.Icc 1 N,
        powerTotientDensity s a n * powerTotientDensity s b (n + m ^ s * k))
      (fun N : ℕ ↦ (N : ℝ) *
        ((∏ p ∈ m.primeFactors, cohenTotientDivFactor s a b p) *
          (∏' p : {p : Nat.Primes // ¬ ((p : ℕ) ∣ m)}, cohenTotientNondivFactor s a b p.1))) := by
  rw [← cohenTotientEulerConstant_eq_finset_prod_mul_tprod hm]
  exact isEquivalent_powerTotientDensity_shifted hs ha hb hk

/-- **Cesàro shifted correlation limit for Jordan's totient**: for $2 \le a$, $2 \le b$, and
$h \in \mathbb{N}$,
$$\lim_{N \to \infty} \frac{1}{N} \sum_{n=1}^N \frac{J_a(n)}{n^a}\,\frac{J_b(n + h)}{(n + h)^b}
  = \mathrm{cohenTotientEulerConstant}(1, a, b, h).$$ -/
theorem tendsto_inv_mul_jordanTotient_shifted {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) (h : ℕ) :
    Filter.Tendsto
      (fun N : ℕ ↦ (N : ℝ)⁻¹ *
        ∑ n ∈ Finset.Icc 1 N,
          ((ArithmeticFunction.jordanTotient a n : ℝ) / (n : ℝ) ^ a) *
            ((ArithmeticFunction.jordanTotient b (n + h) : ℝ) / ((n + h : ℕ) : ℝ) ^ b))
      Filter.atTop (𝓝 (cohenTotientEulerConstant 1 a b h)) := by
  have ha' : 1 + ((1 : ℕ) : ℝ) / 2 < (a : ℝ) := by
    have ha_r : (2 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
    norm_num; linarith
  have hb' : 1 + ((1 : ℕ) : ℝ) / 2 < (b : ℝ) := by
    have hb_r : (2 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
    norm_num; linarith
  have hlim := tendsto_inv_mul_powerTotientDensity_shifted (s := 1) (m := h) (k := 1)
    le_rfl ha' hb' (Nat.isPowerFree_one_right le_rfl)
  refine hlim.congr fun N ↦ ?_
  congr 1
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
  rw [pow_one, mul_one, powerTotientDensity_one_left (by omega) hn1,
    powerTotientDensity_one_left (by omega) (by omega : 1 ≤ n + h)]

/-- **Ratio-limit shifted correlation theorem for Jordan's totient**: for $2 \le a$, $2 \le b$,
and $h \in \mathbb{N}$,
$$\lim_{N \to \infty}
  \frac{\sum_{n=1}^N \frac{J_a(n)}{n^a}\,\frac{J_b(n + h)}{(n + h)^b}}
       {N \cdot \mathrm{cohenTotientEulerConstant}(1, a, b, h)} = 1.$$ -/
theorem tendsto_ratio_jordanTotient_shifted {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) (h : ℕ) :
    Filter.Tendsto
      (fun N : ℕ ↦
        (∑ n ∈ Finset.Icc 1 N,
          ((ArithmeticFunction.jordanTotient a n : ℝ) / (n : ℝ) ^ a) *
            ((ArithmeticFunction.jordanTotient b (n + h) : ℝ) / ((n + h : ℕ) : ℝ) ^ b)) /
        ((N : ℝ) * cohenTotientEulerConstant 1 a b h))
      Filter.atTop (𝓝 1) := by
  set C := cohenTotientEulerConstant 1 a b h
  have hC : C ≠ 0 := cohenTotientEulerConstant_ne_zero le_rfl (by omega) (by omega) h
  have hlim := (tendsto_inv_mul_jordanTotient_shifted ha hb h).mul_const C⁻¹
  rw [mul_inv_cancel₀ hC] at hlim
  refine hlim.congr fun N ↦ ?_
  rw [div_eq_mul_inv, mul_inv]
  ring

/-- **Asymptotic equivalence for shifted Jordan totient correlations**: for $2 \le a$, $2 \le b$,
and $h \in \mathbb{N}$,
$$\sum_{n=1}^N \frac{J_a(n)}{n^a}\,\frac{J_b(n + h)}{(n + h)^b}
  \sim N \cdot \mathrm{cohenTotientEulerConstant}(1, a, b, h).$$ -/
theorem isEquivalent_jordanTotient_shifted {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) (h : ℕ) :
    Asymptotics.IsEquivalent Filter.atTop
      (fun N : ℕ ↦ ∑ n ∈ Finset.Icc 1 N,
        ((ArithmeticFunction.jordanTotient a n : ℝ) / (n : ℝ) ^ a) *
          ((ArithmeticFunction.jordanTotient b (n + h) : ℝ) / ((n + h : ℕ) : ℝ) ^ b))
      (fun N : ℕ ↦ (N : ℝ) * cohenTotientEulerConstant 1 a b h) :=
  Asymptotics.isEquivalent_of_tendsto_one (tendsto_ratio_jordanTotient_shifted ha hb h)

/-- Finite-prime-factor product form of `isEquivalent_jordanTotient_shifted` for positive shifts
$1 \le h$. -/
theorem isEquivalent_jordanTotient_shifted_finset_prod {a b h : ℕ}
    (ha : 2 ≤ a) (hb : 2 ≤ b) (hh : 1 ≤ h) :
    Asymptotics.IsEquivalent Filter.atTop
      (fun N : ℕ ↦ ∑ n ∈ Finset.Icc 1 N,
        ((ArithmeticFunction.jordanTotient a n : ℝ) / (n : ℝ) ^ a) *
          ((ArithmeticFunction.jordanTotient b (n + h) : ℝ) / ((n + h : ℕ) : ℝ) ^ b))
      (fun N : ℕ ↦ (N : ℝ) *
        ((∏ p ∈ h.primeFactors, cohenTotientDivFactor 1 a b p) *
          (∏' p : {p : Nat.Primes // ¬ ((p : ℕ) ∣ h)}, cohenTotientNondivFactor 1 a b p.1))) := by
  rw [← cohenTotientEulerConstant_eq_finset_prod_mul_tprod hh]
  exact isEquivalent_jordanTotient_shifted ha hb h

/-- Finite-prime-factor product form of `tendsto_ratio_jordanTotient_shifted` for positive shifts
$1 \le h$. -/
theorem tendsto_ratio_jordanTotient_shifted_finset_prod {a b h : ℕ}
    (ha : 2 ≤ a) (hb : 2 ≤ b) (hh : 1 ≤ h) :
    Filter.Tendsto
      (fun N : ℕ ↦
        (∑ n ∈ Finset.Icc 1 N,
          ((ArithmeticFunction.jordanTotient a n : ℝ) / (n : ℝ) ^ a) *
            ((ArithmeticFunction.jordanTotient b (n + h) : ℝ) / ((n + h : ℕ) : ℝ) ^ b)) /
        ((N : ℝ) *
          ((∏ p ∈ h.primeFactors, cohenTotientDivFactor 1 a b p) *
            (∏' p : {p : Nat.Primes // ¬ ((p : ℕ) ∣ h)}, cohenTotientNondivFactor 1 a b p.1))))
      Filter.atTop (𝓝 1) := by
  rw [← cohenTotientEulerConstant_eq_finset_prod_mul_tprod hh]
  exact tendsto_ratio_jordanTotient_shifted ha hb h

/-! ### 5. Discrepancy Counterexamples and Intended-Domain Non-Vacuity Witness -/

private lemma not_isEquivalent_and_not_tendsto_ratio_of_tendsto_inv_mul {S : ℕ → ℝ} {C₁ C₂ : ℝ}
    (hlim : Filter.Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * S N) Filter.atTop (𝓝 C₁))
    (hC₂ : C₂ ≠ 0) (hne : C₁ ≠ C₂) :
    ¬ Asymptotics.IsEquivalent Filter.atTop S (fun N : ℕ ↦ (N : ℝ) * C₂) ∧
      ¬ Filter.Tendsto (fun N : ℕ ↦ S N / ((N : ℝ) * C₂)) Filter.atTop (𝓝 1) := by
  have hnot_tendsto : ¬ Filter.Tendsto (fun N : ℕ ↦ S N / ((N : ℝ) * C₂)) Filter.atTop (𝓝 1) := by
    intro ht
    have hdiv : Filter.Tendsto (fun N : ℕ ↦ S N / ((N : ℝ) * C₂)) Filter.atTop (𝓝 (C₁ * C₂⁻¹)) := by
      refine (hlim.mul_const C₂⁻¹).congr fun N ↦ ?_
      rw [div_eq_mul_inv, mul_inv]
      ring
    have heq := tendsto_nhds_unique hdiv ht
    have hmul := congrArg (· * C₂) heq
    rw [mul_assoc, inv_mul_cancel₀ hC₂, mul_one, one_mul] at hmul
    exact hne hmul
  refine ⟨fun hequiv ↦ hnot_tendsto ?_, hnot_tendsto⟩
  refine (Asymptotics.isEquivalent_iff_tendsto_one ?_).mp hequiv
  filter_upwards [Filter.eventually_ge_atTop 1] with N hN
  exact mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) hC₂

private lemma cohenTotientEulerConstant_one_right_eq_tprod (s a b : ℕ) :
    cohenTotientEulerConstant s a b 1 =
      ∏' p : Nat.Primes, cohenTotientNondivFactor s a b p := by
  have hempty : IsEmpty {p : Nat.Primes // (p : ℕ) ∣ 1} := ⟨fun p ↦ p.1.2.not_dvd_one p.2⟩
  let e : {p : Nat.Primes // ¬ ((p : ℕ) ∣ 1)} ≃ Nat.Primes :=
    { toFun := Subtype.val
      invFun := fun p ↦ ⟨p, p.2.not_dvd_one⟩
      left_inv := fun _ ↦ Subtype.ext rfl
      right_inv := fun _ ↦ rfl }
  have ht := e.tprod_eq (fun p : Nat.Primes ↦ cohenTotientNondivFactor s a b p)
  rw [cohenTotientEulerConstant_def, tprod_empty, one_mul]
  exact ht

private lemma cohenTotientEulerConstant_one_three_three_one_lt_two :
    cohenTotientEulerConstant 1 3 3 1 < cohenTotientEulerConstant 2 3 3 1 := by
  rw [cohenTotientEulerConstant_one_right_eq_tprod, cohenTotientEulerConstant_one_right_eq_tprod]
  refine tprod_lt_tprod_of_prime_bound (i₀ := ⟨2, Nat.prime_two⟩) id Function.injective_id
    (fun p ↦ (nondivFactor_pos_and_norm_sub_one_le (by decide) (by decide) p.2.two_le).1)
    (fun p ↦ ?_) ?_
    (fun p ↦ (nondivFactor_pos_and_norm_sub_one_le (by decide) (by decide) p.2.two_le).2)
    (fun p ↦ (nondivFactor_pos_and_norm_sub_one_le (by decide) (by decide) p.2.two_le).2)
  · have hp1 : (1 : ℝ) ≤ ((p : ℕ) : ℝ) := by exact_mod_cast p.2.one_le
    have hpow : ((p : ℕ) : ℝ) ^ 4 ≤ ((p : ℕ) : ℝ) ^ 5 := pow_le_pow_right₀ hp1 (by decide)
    have hinv : 1 / ((p : ℕ) : ℝ) ^ 5 ≤ 1 / ((p : ℕ) : ℝ) ^ 4 :=
      one_div_le_one_div_of_le (by positivity) hpow
    rw [cohenTotientNondivFactor_eq p.2.one_le, cohenTotientNondivFactor_eq p.2.one_le]
    linarith
  · rw [cohenTotientNondivFactor_eq (by decide : 1 ≤ (⟨2, Nat.prime_two⟩ : Nat.Primes).1),
      cohenTotientNondivFactor_eq (by decide : 1 ≤ (⟨2, Nat.prime_two⟩ : Nat.Primes).1)]
    norm_num

/-- **Counterexample to applying the order-$s$ Euler product to shifted Jordan totients at
$m = 1$**: at $(s, a, b, m, k, h) = (2, 3, 3, 1, 1, 1)$, all order, exponent, and $s$-power-free
hypotheses hold and `cohenTotientEulerConstant 2 3 3 1` coincides with
`cohenTotientStmtTypoConstant 2 3 3 1` (since $1$ has no prime divisors), yet
$\sum_{n=1}^N \frac{J_3(n)}{n^3}\frac{J_3(n+1)}{(n+1)^3}$ fails both `Asymptotics.IsEquivalent` and
ratio convergence to $1$ against $N \cdot \mathrm{cohenTotientEulerConstant}(2, 3, 3, 1)$. -/
theorem jordanTotient_shifted_not_asymptotic_thm12_rhs :
    1 < (2 : ℕ) ∧
      1 + ((2 : ℕ) : ℝ) / 2 < ((3 : ℕ) : ℝ) ∧
      Nat.IsPowerFree 2 1 ∧
      (1 : ℕ) = 1 ^ 2 * 1 ∧
      cohenTotientEulerConstant 2 3 3 1 = cohenTotientStmtTypoConstant 2 3 3 1 ∧
      cohenTotientEulerConstant 1 3 3 1 < cohenTotientEulerConstant 2 3 3 1 ∧
      ¬ Asymptotics.IsEquivalent Filter.atTop
          (fun N : ℕ ↦ ∑ n ∈ Finset.Icc 1 N,
            ((ArithmeticFunction.jordanTotient 3 n : ℝ) / (n : ℝ) ^ 3) *
              ((ArithmeticFunction.jordanTotient 3 (n + 1) : ℝ) / ((n + 1 : ℕ) : ℝ) ^ 3))
          (fun N : ℕ ↦ (N : ℝ) * cohenTotientEulerConstant 2 3 3 1) ∧
      ¬ Filter.Tendsto
          (fun N : ℕ ↦
            (∑ n ∈ Finset.Icc 1 N,
              ((ArithmeticFunction.jordanTotient 3 n : ℝ) / (n : ℝ) ^ 3) *
                ((ArithmeticFunction.jordanTotient 3 (n + 1) : ℝ) / ((n + 1 : ℕ) : ℝ) ^ 3)) /
            ((N : ℝ) * cohenTotientEulerConstant 2 3 3 1))
          Filter.atTop (𝓝 1) := by
  have hempty : IsEmpty {p : Nat.Primes // (p : ℕ) ∣ 1} := ⟨fun p ↦ p.1.2.not_dvd_one p.2⟩
  have heq_typo : cohenTotientEulerConstant 2 3 3 1 = cohenTotientStmtTypoConstant 2 3 3 1 := by
    rw [cohenTotientEulerConstant_def, cohenTotientStmtTypoConstant_def]
    congr 1
    rw [tprod_empty, tprod_empty]
  have hlt := cohenTotientEulerConstant_one_three_three_one_lt_two
  have hnot := not_isEquivalent_and_not_tendsto_ratio_of_tendsto_inv_mul
    (tendsto_inv_mul_jordanTotient_shifted (by decide : 2 ≤ 3) (by decide : 2 ≤ 3) 1)
    (cohenTotientEulerConstant_ne_zero (by decide) (by decide) (by decide) 1)
    hlt.ne
  exact ⟨by decide, by norm_num, Nat.isPowerFree_one_right (by decide), by decide, heq_typo, hlt,
    hnot.1, hnot.2⟩

private lemma tprod_dvd_two_eq (F : Nat.Primes → ℝ) :
    (∏' p : {p : Nat.Primes // (p : ℕ) ∣ 2}, F p.1) = F ⟨2, Nat.prime_two⟩ := by
  rw [tprod_eq_mulSingle ⟨⟨2, Nat.prime_two⟩, dvd_rfl⟩]
  intro q hq
  exfalso
  apply hq
  exact Subtype.ext (Subtype.ext ((Nat.prime_dvd_prime_iff_eq q.1.2 Nat.prime_two).mp q.2))

private lemma stmtTypoConstant_two_three_three_two_bounds :
    0 < cohenTotientStmtTypoConstant 2 3 3 2 ∧
      cohenTotientEulerConstant 1 3 3 4 < cohenTotientStmtTypoConstant 2 3 3 2 ∧
      cohenTotientStmtTypoConstant 2 3 3 2 < cohenTotientEulerConstant 2 3 3 2 := by
  set tail₁ : ℝ := ∏' p : {p : Nat.Primes // ¬ ((p : ℕ) ∣ 2)}, cohenTotientNondivFactor 1 3 3 p.1
  set tail₂ : ℝ := ∏' p : {p : Nat.Primes // ¬ ((p : ℕ) ∣ 2)}, cohenTotientNondivFactor 2 3 3 p.1
  have htail₂_pos : 0 < tail₂ :=
    (log_summable_and_multipliable_of_prime_bound Subtype.val Subtype.val_injective
      (fun p ↦ (nondivFactor_pos_and_norm_sub_one_le (by decide) (by decide) p.1.2.two_le).1)
      (fun p ↦ (nondivFactor_pos_and_norm_sub_one_le (by decide) (by decide)
        p.1.2.two_le).2)).2.2.2
  have htail₁_pos : 0 < tail₁ :=
    (log_summable_and_multipliable_of_prime_bound Subtype.val Subtype.val_injective
      (fun p ↦ (nondivFactor_pos_and_norm_sub_one_le (by decide) (by decide) p.1.2.two_le).1)
      (fun p ↦ (nondivFactor_pos_and_norm_sub_one_le (by decide) (by decide)
        p.1.2.two_le).2)).2.2.2
  have htail_le : tail₁ ≤ tail₂ := by
    refine tprod_le_tprod_of_prime_bound Subtype.val Subtype.val_injective
      (fun p ↦ (nondivFactor_pos_and_norm_sub_one_le (by decide) (by decide) p.1.2.two_le).1)
      (fun p ↦ ?_)
      (fun p ↦ (nondivFactor_pos_and_norm_sub_one_le (by decide) (by decide) p.1.2.two_le).2)
      (fun p ↦ (nondivFactor_pos_and_norm_sub_one_le (by decide) (by decide) p.1.2.two_le).2)
    have hp1 : (1 : ℝ) ≤ ((p.1 : ℕ) : ℝ) := by exact_mod_cast p.1.2.one_le
    have hpow : ((p.1 : ℕ) : ℝ) ^ 4 ≤ ((p.1 : ℕ) : ℝ) ^ 5 := pow_le_pow_right₀ hp1 (by decide)
    have hinv : 1 / ((p.1 : ℕ) : ℝ) ^ 5 ≤ 1 / ((p.1 : ℕ) : ℝ) ^ 4 :=
      one_div_le_one_div_of_le (by positivity) hpow
    rw [cohenTotientNondivFactor_eq p.1.2.one_le, cohenTotientNondivFactor_eq p.1.2.one_le]
    linarith
  have htypo_eq : cohenTotientStmtTypoConstant 2 3 3 2 = (963 / 1024 : ℝ) * tail₂ := by
    rw [cohenTotientStmtTypoConstant_def,
      tprod_dvd_two_eq (fun p ↦ (1 - 1 / ((p : ℕ) : ℝ) ^ (2 + 3)) *
        (1 - 1 / ((p : ℕ) : ℝ) ^ (2 + 3)) +
        ((p : ℕ) : ℝ) ^ (2 - 1) / ((p : ℕ) : ℝ) ^ (3 + 3 + 2 * 2))]
    congr 1
    norm_num
  have heuler₂_eq : cohenTotientEulerConstant 2 3 3 2 = (964 / 1024 : ℝ) * tail₂ := by
    rw [cohenTotientEulerConstant_def,
      tprod_dvd_two_eq (fun p : Nat.Primes ↦ cohenTotientDivFactor 2 3 3 (p : ℕ))]
    congr 1
    rw [cohenTotientDivFactor_def]
    norm_num
  have hdvd4_iff : ∀ p : Nat.Primes, (p : ℕ) ∣ 4 ↔ (p : ℕ) ∣ 2 := fun p ↦
    ⟨fun h ↦ p.2.dvd_of_dvd_pow (show (p : ℕ) ∣ 2 ^ 2 by simpa using h),
     fun h ↦ h.trans (by decide : 2 ∣ 4)⟩
  have heuler₁_eq : cohenTotientEulerConstant 1 3 3 4 = (904 / 1024 : ℝ) * tail₁ := by
    have hpf4 : (4 : ℕ).primeFactors = {2} := by
      rw [show (4 : ℕ) = 2 ^ 2 by decide, Nat.primeFactors_pow 2 (by decide),
        Nat.prime_two.primeFactors]
    let e4 : {p : Nat.Primes // ¬ ((p : ℕ) ∣ 4)} ≃ {p : Nat.Primes // ¬ ((p : ℕ) ∣ 2)} :=
      Equiv.subtypeEquivRight fun p ↦ not_congr (hdvd4_iff p)
    have ht4 := e4.tprod_eq (fun p : {p : Nat.Primes // ¬ ((p : ℕ) ∣ 2)} ↦
      cohenTotientNondivFactor 1 3 3 p.1)
    have htail4 :
        (∏' p : {p : Nat.Primes // ¬ ((p : ℕ) ∣ 4)},
          cohenTotientNondivFactor 1 3 3 p.1) = tail₁ := by
      simpa [e4, tail₁] using ht4
    rw [cohenTotientEulerConstant_eq_finset_prod_mul_tprod (by decide : 1 ≤ 4), hpf4,
      Finset.prod_singleton, cohenTotientDivFactor_def, htail4]
    congr 1
    norm_num
  rw [htypo_eq, heuler₂_eq, heuler₁_eq]
  refine ⟨by positivity, ?_, by nlinarith⟩
  calc
    (904 / 1024 : ℝ) * tail₁ < (963 / 1024 : ℝ) * tail₁ := by nlinarith
    _ ≤ (963 / 1024 : ℝ) * tail₂ := by nlinarith

/-- **Counterexample to the $p^{s-1}$ local-factor variant for `powerTotientDensity`**: at
$(s, a, b, m, k, h) = (2, 3, 3, 2, 1, 4)$, all order, exponent, and $s$-power-free hypotheses hold,
`cohenTotientStmtTypoConstant 2 3 3 2 < cohenTotientEulerConstant 2 3 3 2`, and the shifted
`powerTotientDensity` sum fails both `Asymptotics.IsEquivalent` and ratio convergence to $1$
against $N \cdot \mathrm{cohenTotientStmtTypoConstant}(2, 3, 3, 2)$. -/
theorem powerTotientDensity_shifted_not_asymptotic_stmt_typo :
    1 < (2 : ℕ) ∧
      1 + ((2 : ℕ) : ℝ) / 2 < ((3 : ℕ) : ℝ) ∧
      Nat.IsPowerFree 2 1 ∧
      (4 : ℕ) = 2 ^ 2 * 1 ∧
      cohenTotientStmtTypoConstant 2 3 3 2 < cohenTotientEulerConstant 2 3 3 2 ∧
      ¬ Asymptotics.IsEquivalent Filter.atTop
          (fun N : ℕ ↦ ∑ n ∈ Finset.Icc 1 N,
            powerTotientDensity 2 3 n * powerTotientDensity 2 3 (n + 4))
          (fun N : ℕ ↦ (N : ℝ) * cohenTotientStmtTypoConstant 2 3 3 2) ∧
      ¬ Filter.Tendsto
          (fun N : ℕ ↦
            (∑ n ∈ Finset.Icc 1 N,
              powerTotientDensity 2 3 n * powerTotientDensity 2 3 (n + 4)) /
            ((N : ℝ) * cohenTotientStmtTypoConstant 2 3 3 2))
          Filter.atTop (𝓝 1) := by
  obtain ⟨hpos, _, hlt⟩ := stmtTypoConstant_two_three_three_two_bounds
  have hlim := tendsto_inv_mul_powerTotientDensity_shifted (s := 2) (a := 3) (b := 3) (m := 2)
    (k := 1) (by decide) (by norm_num) (by norm_num) (Nat.isPowerFree_one_right (by decide))
  have hnot := not_isEquivalent_and_not_tendsto_ratio_of_tendsto_inv_mul hlim hpos.ne' hlt.ne'
  exact ⟨by decide, by norm_num, Nat.isPowerFree_one_right (by decide), by decide, hlt,
    hnot.1, hnot.2⟩

/-- **Counterexample to the $p^{s-1}$ local-factor variant for shifted Jordan totients at composite
shift $h = 4$**: at $(s, a, b, m, k, h) = (2, 3, 3, 2, 1, 4)$, all order, exponent, and
$s$-power-free hypotheses hold with nonempty prime support $p \mid m$, and
$\sum_{n=1}^N \frac{J_3(n)}{n^3}\frac{J_3(n+4)}{(n+4)^3}$ fails both `Asymptotics.IsEquivalent` and
ratio convergence to $1$ against $N \cdot \mathrm{cohenTotientStmtTypoConstant}(2, 3, 3, 2)$. -/
theorem jordanTotient_shifted_not_asymptotic_stmt_typo :
    1 < (2 : ℕ) ∧
      1 + ((2 : ℕ) : ℝ) / 2 < ((3 : ℕ) : ℝ) ∧
      Nat.IsPowerFree 2 1 ∧
      (4 : ℕ) = 2 ^ 2 * 1 ∧
      cohenTotientEulerConstant 1 3 3 4 < cohenTotientStmtTypoConstant 2 3 3 2 ∧
      ¬ Asymptotics.IsEquivalent Filter.atTop
          (fun N : ℕ ↦ ∑ n ∈ Finset.Icc 1 N,
            ((ArithmeticFunction.jordanTotient 3 n : ℝ) / (n : ℝ) ^ 3) *
              ((ArithmeticFunction.jordanTotient 3 (n + 4) : ℝ) / ((n + 4 : ℕ) : ℝ) ^ 3))
          (fun N : ℕ ↦ (N : ℝ) * cohenTotientStmtTypoConstant 2 3 3 2) ∧
      ¬ Filter.Tendsto
          (fun N : ℕ ↦
            (∑ n ∈ Finset.Icc 1 N,
              ((ArithmeticFunction.jordanTotient 3 n : ℝ) / (n : ℝ) ^ 3) *
                ((ArithmeticFunction.jordanTotient 3 (n + 4) : ℝ) / ((n + 4 : ℕ) : ℝ) ^ 3)) /
            ((N : ℝ) * cohenTotientStmtTypoConstant 2 3 3 2))
          Filter.atTop (𝓝 1) := by
  obtain ⟨hpos, hlt, _⟩ := stmtTypoConstant_two_three_three_two_bounds
  have hlim := tendsto_inv_mul_jordanTotient_shifted (by decide : 2 ≤ 3) (by decide : 2 ≤ 3) 4
  have hnot := not_isEquivalent_and_not_tendsto_ratio_of_tendsto_inv_mul hlim hpos.ne' hlt.ne
  exact ⟨by decide, by norm_num, Nat.isPowerFree_one_right (by decide), by decide, hlt,
    hnot.1, hnot.2⟩

/-- **Joint intended-domain non-vacuity witness** at $(s, a, b, m, k, h) = (2, 3, 4, 2, 3, 12)$:
verifies $1 < s$, distinct exponents $a \neq b$ above $1 + s / 2$, nonempty prime divisor set for
$m = 2$, nontrivial $2$-power-free factor $k = 3 > 1$, genuine non-constancy of
`powerTotientDensity 2 3`, strict positivity of `cohenTotientEulerConstant 2 3 4 2`, and both
repaired shifted asymptotics. -/
theorem asymptoticIdentity_intended_domain_witness :
    1 < (2 : ℕ) ∧
      1 + ((2 : ℕ) : ℝ) / 2 < ((3 : ℕ) : ℝ) ∧
      1 + ((2 : ℕ) : ℝ) / 2 < ((4 : ℕ) : ℝ) ∧
      (3 : ℕ) ≠ 4 ∧
      2 ∈ (2 : ℕ).primeFactors ∧
      1 < (3 : ℕ) ∧
      Nat.IsPowerFree 2 3 ∧
      (12 : ℕ) = 2 ^ 2 * 3 ∧
      powerTotientDensity 2 3 4 ≠ powerTotientDensity 2 3 1 ∧
      0 < cohenTotientEulerConstant 2 3 4 2 ∧
      Asymptotics.IsEquivalent Filter.atTop
        (fun N : ℕ ↦ ∑ n ∈ Finset.Icc 1 N,
          powerTotientDensity 2 3 n * powerTotientDensity 2 4 (n + 12))
        (fun N : ℕ ↦ (N : ℝ) * cohenTotientEulerConstant 2 3 4 2) ∧
      Filter.Tendsto
        (fun N : ℕ ↦
          (∑ n ∈ Finset.Icc 1 N,
            powerTotientDensity 2 3 n * powerTotientDensity 2 4 (n + 12)) /
          ((N : ℝ) * cohenTotientEulerConstant 2 3 4 2))
        Filter.atTop (𝓝 1) ∧
      Asymptotics.IsEquivalent Filter.atTop
        (fun N : ℕ ↦ ∑ n ∈ Finset.Icc 1 N,
          ((ArithmeticFunction.jordanTotient 3 n : ℝ) / (n : ℝ) ^ 3) *
            ((ArithmeticFunction.jordanTotient 4 (n + 12) : ℝ) / ((n + 12 : ℕ) : ℝ) ^ 4))
        (fun N : ℕ ↦ (N : ℝ) * cohenTotientEulerConstant 1 3 4 12) ∧
      Filter.Tendsto
        (fun N : ℕ ↦
          (∑ n ∈ Finset.Icc 1 N,
            ((ArithmeticFunction.jordanTotient 3 n : ℝ) / (n : ℝ) ^ 3) *
              ((ArithmeticFunction.jordanTotient 4 (n + 12) : ℝ) / ((n + 12 : ℕ) : ℝ) ^ 4)) /
          ((N : ℝ) * cohenTotientEulerConstant 1 3 4 12))
        Filter.atTop (𝓝 1) := by
  have hk3 : Nat.IsPowerFree 2 3 := by
    rw [Nat.isPowerFree_iff]
    refine ⟨by decide, fun p hp hdvd ↦ ?_⟩
    have hp2 : 4 ≤ p ^ 2 := by
      have := hp.two_le
      nlinarith
    have hle : p ^ 2 ≤ 3 := Nat.le_of_dvd (by decide) hdvd
    omega
  have hmem2 : 2 ∈ (2 : ℕ).primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_two, dvd_rfl, by decide⟩
  have hval1 : powerTotientDensity 2 3 1 = 1 := by
    have h := powerTotientDensity_pow_eq_jordanTotient_div (s := 2) (k := 3) (n := 1)
      (by decide) (by decide) le_rfl
    simpa [ArithmeticFunction.jordanTotient_one] using h
  have hval4 : powerTotientDensity 2 3 4 = 7 / 8 := by
    have h := powerTotientDensity_pow_eq_jordanTotient_div (s := 2) (k := 3) (n := 2)
      (by decide) (by decide) (by decide)
    rw [show 2 ^ 2 = 4 by decide, ArithmeticFunction.jordanTotient_apply_prime Nat.prime_two] at h
    norm_num at h
    exact h
  have hne_ptd : powerTotientDensity 2 3 4 ≠ powerTotientDensity 2 3 1 := by
    rw [hval4, hval1]
    norm_num
  refine ⟨by decide, by norm_num, by norm_num, by decide, hmem2, by decide, hk3, by decide,
    hne_ptd, cohenTotientEulerConstant_pos (by decide) (by decide) (by decide) 2,
    isEquivalent_powerTotientDensity_shifted_of_gt_one (by decide) (by norm_num) (by norm_num)
      hk3 (by decide),
    tendsto_ratio_powerTotientDensity_shifted_of_gt_one (by decide) (by norm_num) (by norm_num)
      hk3 (by decide),
    isEquivalent_jordanTotient_shifted (by decide) (by decide) 12,
    tendsto_ratio_jordanTotient_shifted (by decide) (by decide) 12⟩

end Papers.arxiv_2503_12027
