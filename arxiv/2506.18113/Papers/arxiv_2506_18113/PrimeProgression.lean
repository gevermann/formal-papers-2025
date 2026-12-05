module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zichao Dong, Zijian Xu, "Large grid subsets
   without many cospherical points", arXiv:2506.18113, https://arxiv.org/abs/2506.18113.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.Sieve.BrunTitchmarsh
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.Nat.Totient
public import TauCeti.Analysis.SpecialFunctions.LogIntegral

import PaperLib.Dynamics.NilfactorGowers.SiegelWalfisz
import PaperLib.NumberTheory.Analytic.PolyaVinogradov
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.AbelSummation
import Mathlib.NumberTheory.Chebyshev

/-!
# Prime Number Theorem in Arithmetic Progressions and Prime Gap Asymptotics

This module formalizes the analytic number theory prerequisites on primes in arithmetic
progressions used in the finite-field moment constructions for grid subsets avoiding coplanar and
cospherical configurations from Zichao Dong and Zijian Xu, *Large grid subsets without many
cospherical points* (`arXiv:2506.18113v1`), proved under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2506.18113».primeCountingMod`,
  `Papers.«arxiv-2506.18113».primeCountingMod_eq_natPrimeCountingMod`: the prime counting function
  $\pi(N; k, \ell)$ for primes $p \le N$ satisfying $p \equiv k \pmod{\ell}$, together with its
  compatibility bridge to `Nat.primeCountingMod`.
- `Papers.«arxiv-2506.18113».exists_abs_const_primeCountingMod_sub_logIntegral_isBigO`: the Prime
  Number Theorem for coprime arithmetic progressions with de la Vallée Poussin error term
  $O_{\ell}(N / \exp(c \sqrt{\log N}))$ for an absolute constant $c > 0$.
- `Papers.«arxiv-2506.18113».exists_const_primeCountingMod_sub_logIntegral_isBigO`: companion
  formulation in terms of `TauCeti.Real.logIntegral`.
- `Papers.«arxiv-2506.18113».not_primeCountingMod_sub_logIntegral_isBigO_two_four`: coprimality
  sharpness counterexample showing that the progression $(k, \ell) = (2, 4)$ violates the
  logarithmic-integral main term for every $c > 0$.
- `Papers.«arxiv-2506.18113».exists_prime_ge_mod_four_eq_one` and
  `Papers.«arxiv-2506.18113».nextPrimeModFourOne`: existence and selection of the least prime
  $p \ge n$ satisfying $p \equiv 1 \pmod{4}$.
- `Papers.«arxiv-2506.18113».exists_const_nextPrimeModFourOne_sub_isBigO` and
  `Papers.«arxiv-2506.18113».nextPrimeModFourOne_sub_isLittleO`: prime gap bounds
  $p = n + O(n \log n / \exp(c \sqrt{\log n})) = n + o(n)$ for the least prime $p \ge n$ with
  $p \equiv 1 \pmod{4}$.

## Source correspondence

- `ex_plane_sphere.tex`, `\label{sec:proof}` (lines 336–344):
  `primeCountingMod`, `exists_abs_const_primeCountingMod_sub_logIntegral_isBigO`,
  `exists_const_primeCountingMod_sub_logIntegral_isBigO`.
- `ex_plane_sphere.tex`, `\label{coro:prime}` (lines 346–351):
  `exists_prime_ge_mod_four_eq_one`, `nextPrimeModFourOne`,
  `exists_const_nextPrimeModFourOne_sub_isBigO`, `nextPrimeModFourOne_sub_isLittleO`.
-/

public section

namespace Papers.arxiv_2506_18113

open Asymptotics Filter Finset MeasureTheory Set
open scoped Topology

/-! ### Prime counting in arithmetic progressions -/

/-- The prime counting function $\pi(N; k, \ell)$ counting primes $p \le N$ that satisfy
$p \equiv k \pmod{\ell}$. -/
def primeCountingMod (N k ℓ : ℕ) : ℕ :=
  ((Finset.range (N + 1)).filter (fun p ↦ p.Prime ∧ p ≡ k [MOD ℓ])).card

/-- Definitional expansion of `primeCountingMod`. -/
theorem primeCountingMod_def (N k ℓ : ℕ) :
    primeCountingMod N k ℓ =
      ((Finset.range (N + 1)).filter (fun p ↦ p.Prime ∧ p ≡ k [MOD ℓ])).card := by
  rfl

/-- Compatibility bridge identifying `primeCountingMod N k ℓ` with
`Nat.primeCountingMod (N : ℝ) ℓ (k : ℤ)`. -/
theorem primeCountingMod_eq_natPrimeCountingMod (N k ℓ : ℕ) :
    primeCountingMod N k ℓ = Nat.primeCountingMod (N : ℝ) ℓ (k : ℤ) := by
  rw [primeCountingMod_def, Nat.primeCountingMod_def, Nat.floor_natCast]
  congr 1; ext p
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc, Int.natCast_modEq_iff]
  exact ⟨fun ⟨hpN, hp, hm⟩ ↦ ⟨⟨hp.pos, by omega⟩, hp, hm⟩,
    fun ⟨⟨_, hpN⟩, hp, hm⟩ ↦ ⟨by omega, hp, hm⟩⟩

/-- There are no primes $p \le 0$ in any arithmetic progression. -/
@[simp, grind =]
theorem primeCountingMod_zero (k ℓ : ℕ) : primeCountingMod 0 k ℓ = 0 := by
  simp [primeCountingMod_def, Nat.not_prime_zero]

/-- There are no primes $p \le 1$ in any arithmetic progression. -/
@[simp, grind =]
theorem primeCountingMod_one (k ℓ : ℕ) : primeCountingMod 1 k ℓ = 0 := by
  rw [primeCountingMod_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro p hp
  rw [Finset.mem_range] at hp
  rcases (by omega : p = 0 ∨ p = 1) with rfl | rfl <;> simp [Nat.not_prime_zero, Nat.not_prime_one]

/-- Step recurrence for `primeCountingMod` when incrementing the upper threshold from $N$ to
$N + 1$. -/
theorem primeCountingMod_succ (N k ℓ : ℕ) :
    primeCountingMod (N + 1) k ℓ =
      primeCountingMod N k ℓ + if (N + 1).Prime ∧ (N + 1) ≡ k [MOD ℓ] then 1 else 0 := by
  rw [primeCountingMod_def, primeCountingMod_def, Finset.range_add_one, Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem (by simp [Finset.mem_filter, Finset.mem_range])]
  · simp

/-- Monotonicity of `primeCountingMod` in the upper bound $N$. -/
theorem primeCountingMod_mono {M N k ℓ : ℕ} (hMN : M ≤ N) :
    primeCountingMod M k ℓ ≤ primeCountingMod N k ℓ :=
  Finset.card_le_card
    (Finset.filter_subset_filter _ (Finset.range_mono (Nat.add_le_add_right hMN 1)))

/-- For fixed $k$ and $\ell$, `N ↦ primeCountingMod N k ℓ` is monotone. -/
theorem primeCountingMod_monotone (k ℓ : ℕ) : Monotone (fun N ↦ primeCountingMod N k ℓ) :=
  fun _ _ hMN ↦ primeCountingMod_mono hMN

/-- `primeCountingMod` depends on the residue $k$ only modulo $\ell$. -/
theorem primeCountingMod_congr_right {N k₁ k₂ ℓ : ℕ} (hk : k₁ ≡ k₂ [MOD ℓ]) :
    primeCountingMod N k₁ ℓ = primeCountingMod N k₂ ℓ := by
  rw [primeCountingMod_def, primeCountingMod_def]
  congr 1
  exact Finset.filter_congr fun _ _ ↦
    and_congr_right fun _ ↦ ⟨fun h ↦ h.trans hk, fun h ↦ h.trans hk.symm⟩

/-- Reducing the residue $k$ modulo $\ell$ leaves `primeCountingMod` unchanged. -/
@[simp, grind =]
theorem primeCountingMod_mod_self (N k ℓ : ℕ) :
    primeCountingMod N (k % ℓ) ℓ = primeCountingMod N k ℓ :=
  primeCountingMod_congr_right (Nat.mod_modEq k ℓ)

private lemma primeCountingMod_eq_card_Icc_zero (N k ℓ : ℕ) :
    primeCountingMod N k ℓ =
      ((Finset.Icc 0 N).filter (fun p ↦ p.Prime ∧ p ≡ k [MOD ℓ])).card := by
  rw [primeCountingMod_def, Nat.range_succ_eq_Icc_zero]

/-! ### Progression Chebyshev $\vartheta$-function and Abel summation -/

private noncomputable def thetaMod (k ℓ : ℕ) (x : ℝ) : ℝ :=
  ∑ p ∈ (Finset.Icc 0 ⌊x⌋₊).filter (fun p ↦ p.Prime ∧ p ≡ k [MOD ℓ]), Real.log (p : ℝ)

private lemma thetaMod_mono (k ℓ : ℕ) : Monotone (thetaMod k ℓ) := fun _ _ hxy ↦
  Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.filter_subset_filter _ (Finset.Icc_subset_Icc_right (Nat.floor_le_floor hxy)))
    fun p _ _ ↦ Real.log_natCast_nonneg p

private lemma thetaMod_nonneg (k ℓ : ℕ) (x : ℝ) : 0 ≤ thetaMod k ℓ x :=
  Finset.sum_nonneg fun p _ ↦ Real.log_natCast_nonneg p

private lemma thetaMod_le_theta (k ℓ : ℕ) (x : ℝ) : thetaMod k ℓ x ≤ Chebyshev.theta x := by
  rw [thetaMod, Chebyshev.theta_eq_sum_Icc]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun p _ _ ↦ Real.log_natCast_nonneg p
  intro p hp; simp only [Finset.mem_filter] at hp ⊢; exact ⟨hp.1, hp.2.1⟩

private lemma psiMod_sub_thetaMod_eq_sum (k ℓ : ℕ) (x : ℝ) :
    Chebyshev.psiMod ℓ (k : ZMod ℓ) x - thetaMod k ℓ x =
      ∑ n ∈ (Finset.Ioc 0 ⌊x⌋₊).filter (fun n ↦ ¬ n.Prime ∧ n ≡ k [MOD ℓ]),
        ArithmeticFunction.vonMangoldt n := by
  have htheta : thetaMod k ℓ x =
      ∑ n ∈ (Finset.Ioc 0 ⌊x⌋₊).filter (fun n ↦ n.Prime ∧ n ≡ k [MOD ℓ]),
        ArithmeticFunction.vonMangoldt n := by
    unfold thetaMod
    refine Finset.sum_congr ?_ fun p hp ↦
      (ArithmeticFunction.vonMangoldt_apply_prime (Finset.mem_filter.mp hp).2.1).symm
    ext n
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc, zero_le, true_and]
    exact ⟨fun ⟨hn, hp, hm⟩ ↦ ⟨⟨hp.pos, hn⟩, hp, hm⟩, fun ⟨⟨_, hn⟩, hp, hm⟩ ↦ ⟨hn, hp, hm⟩⟩
  have hpsi : Chebyshev.psiMod ℓ (k : ZMod ℓ) x =
      ∑ n ∈ (Finset.Ioc 0 ⌊x⌋₊).filter (fun n ↦ n ≡ k [MOD ℓ]),
        ArithmeticFunction.vonMangoldt n := by
    rw [Chebyshev.psiMod_def]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext n; simp [ZMod.natCast_eq_natCast_iff]
  rw [hpsi, htheta, Finset.sum_filter, Finset.sum_filter, Finset.sum_filter,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  by_cases hp : n.Prime <;> simp [hp]

private lemma abs_psiMod_sub_thetaMod_le (k ℓ : ℕ) {x : ℝ} (hx : 1 ≤ x) :
    |Chebyshev.psiMod ℓ (k : ZMod ℓ) x - thetaMod k ℓ x| ≤ 2 * Real.sqrt x * Real.log x := by
  have hnn : 0 ≤ Chebyshev.psiMod ℓ (k : ZMod ℓ) x - thetaMod k ℓ x := by
    rw [psiMod_sub_thetaMod_eq_sum]
    exact Finset.sum_nonneg fun _ _ ↦ ArithmeticFunction.vonMangoldt_nonneg
  have hle : Chebyshev.psiMod ℓ (k : ZMod ℓ) x - thetaMod k ℓ x ≤
      Chebyshev.psi x - Chebyshev.theta x := by
    rw [psiMod_sub_thetaMod_eq_sum, Chebyshev.psi_sub_theta_eq_sum_not_prime]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_
      fun _ _ _ ↦ ArithmeticFunction.vonMangoldt_nonneg
    intro n hn; simp only [Finset.mem_filter] at hn ⊢; exact ⟨hn.1, hn.2.1⟩
  rw [abs_of_nonneg hnn]
  exact hle.trans (Chebyshev.psi_sub_theta_le hx)

private lemma primeCountingMod_floor_eq_thetaMod_div_log_add_integral (k ℓ : ℕ) {x : ℝ}
    (hx : 2 ≤ x) :
    (primeCountingMod ⌊x⌋₊ k ℓ : ℝ) =
      thetaMod k ℓ x / Real.log x +
        ∫ t in (2 : ℝ)..x, thetaMod k ℓ t / (t * Real.log t ^ 2) := by
  rw [primeCountingMod_eq_card_Icc_zero, Finset.card_eq_sum_ones, Finset.sum_filter]
  push_cast
  let c : ℕ → ℝ := fun n ↦ if n.Prime ∧ n ≡ k [MOD ℓ] then Real.log (n : ℝ) else 0
  have hsum : (∑ n ∈ Finset.Icc 0 ⌊x⌋₊, if n.Prime ∧ n ≡ k [MOD ℓ] then (1 : ℝ) else 0) =
      ∑ n ∈ Finset.Icc 0 ⌊x⌋₊, (Real.log (n : ℝ))⁻¹ * c n := by
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    dsimp only [c]
    split_ifs with h
    · exact (inv_mul_cancel₀ (Real.log_ne_zero_of_pos_of_ne_one
        (by exact_mod_cast h.1.pos) (by exact_mod_cast h.1.ne_one))).symm
    · simp
  rw [hsum, sum_mul_eq_sub_integral_mul₁ c (f := fun t ↦ (Real.log t)⁻¹)
    (by simp [c, Nat.not_prime_zero]) (by simp [c, Nat.not_prime_one]),
    ← intervalIntegral.integral_of_le hx]
  · have htheta_eq (t : ℝ) : (∑ n ∈ Finset.Icc 0 ⌊t⌋₊, c n) = thetaMod k ℓ t := by
      simp [c, thetaMod, Finset.sum_filter]
    simp_rw [htheta_eq]
    have hint : (∫ u in (2 : ℝ)..x, deriv (fun t ↦ (Real.log t)⁻¹) u * thetaMod k ℓ u) =
        -(∫ u in (2 : ℝ)..x, thetaMod k ℓ u / (u * Real.log u ^ 2)) := by
      rw [← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun u hu ↦ ?_
      rw [Set.uIcc_of_le hx] at hu
      have hu0 : u ≠ 0 := by linarith [hu.1]
      have hlog : Real.log u ≠ 0 := (Real.log_pos (by linarith [hu.1])).ne'
      rw [Real.deriv_inv_log_apply]; field_simp
    rw [hint, sub_neg_eq_add, inv_mul_eq_div]
  · intro z hz
    have hz0 : z ≠ 0 := by linarith [hz.1]
    have hlog : Real.log z ≠ 0 := (Real.log_pos (by linarith [hz.1])).ne'
    fun_prop
  · refine ContinuousOn.integrableOn_Icc fun z hz ↦ ContinuousWithinAt.congr ?_
      (fun _ _ ↦ Real.deriv_inv_log_apply) Real.deriv_inv_log_apply
    have hz0 : z ≠ 0 := by linarith [hz.1]
    have hlog2 : Real.log z ^ 2 ≠ 0 := pow_ne_zero 2 (Real.log_pos (by linarith [hz.1])).ne'
    exact ContinuousAt.continuousWithinAt (by fun_prop)

private lemma intervalIntegrable_thetaMod_sub_mul (k ℓ : ℕ) (δ a b : ℝ) :
    IntervalIntegrable (fun t ↦ thetaMod k ℓ t - δ * t) volume a b :=
  (thetaMod_mono k ℓ).intervalIntegrable.sub (Continuous.intervalIntegrable (by fun_prop) a b)

private lemma primeCountingMod_sub_mul_logIntegral_eq (k ℓ : ℕ) (δ : ℝ) {x : ℝ} (hx : 2 ≤ x) :
    (primeCountingMod ⌊x⌋₊ k ℓ : ℝ) - δ * TauCeti.Real.logIntegral x =
      (thetaMod k ℓ x - δ * x) / Real.log x +
        (∫ t in (2 : ℝ)..x, (thetaMod k ℓ t - δ * t) / (t * Real.log t ^ 2)) +
        2 * δ / Real.log 2 := by
  have hsplit : (∫ t in (2 : ℝ)..x, thetaMod k ℓ t / (t * Real.log t ^ 2)) =
      (∫ t in (2 : ℝ)..x, (thetaMod k ℓ t - δ * t) / (t * Real.log t ^ 2)) +
        δ * ∫ t in (2 : ℝ)..x, (Real.log t ^ 2)⁻¹ := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add
      (TauCeti.Real.intervalIntegrable_div_mul_log_sq one_lt_two (by linarith)
        (intervalIntegrable_thetaMod_sub_mul k ℓ δ 2 x))
      ((TauCeti.Real.intervalIntegrable_inv_log_pow 2 one_lt_two (by linarith)).const_mul δ)]
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le hx] at ht
    have ht0 : t ≠ 0 := by linarith [ht.1]
    have hlt : Real.log t ≠ 0 := (Real.log_pos (by linarith [ht.1])).ne'
    field_simp; ring
  rw [primeCountingMod_floor_eq_thetaMod_div_log_add_integral k ℓ hx, hsplit,
    TauCeti.Real.logIntegral_eq_div_log_sub_add hx, sub_div]
  ring

private lemma logIntegral_eq_integral_one_div_log (x : ℝ) :
    TauCeti.Real.logIntegral x = ∫ t in (2 : ℝ)..x, 1 / Real.log t := by
  simp_rw [TauCeti.Real.logIntegral_def, one_div]

/-! ### Elementary logarithmic-exponential absorption estimates -/

private lemma one_le_log_of_three_le {x : ℝ} (hx : 3 ≤ x) : 1 ≤ Real.log x := by
  have h1 : (5 : ℝ) / 6 ≤ Real.exp (-1 / 6) := by linarith [Real.add_one_le_exp (-1 / 6)]
  have hprod : Real.exp (-1 / 6) * Real.exp (1 / 6) = 1 := by rw [← Real.exp_add]; norm_num
  have hsixth : Real.exp (1 / 6) ≤ 6 / 5 := by
    nlinarith [Real.exp_pos (1 / 6 : ℝ), mul_le_mul_of_nonneg_right h1 (Real.exp_pos (1 / 6)).le]
  have hexp1 : Real.exp 1 ≤ x := by
    have hpow : Real.exp 1 ≤ 46656 / 15625 :=
      calc
        Real.exp 1 = Real.exp (1 / 6) ^ 6 := by rw [← Real.exp_nat_mul]; norm_num
        _ ≤ (6 / 5 : ℝ) ^ 6 := pow_le_pow_left₀ (Real.exp_pos _).le hsixth 6
        _ = 46656 / 15625 := by norm_num
    linarith
  simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hexp1

private lemma sqrt_le_self_of_one_le {u : ℝ} (hu : 1 ≤ u) : Real.sqrt u ≤ u :=
  (Real.sqrt_le_sqrt (x := u) (y := u ^ 2) (by nlinarith)).trans_eq (Real.sqrt_sq (by linarith))

private lemma sqrt_eq_exp_half_log {x : ℝ} (hx : 0 < x) :
    Real.sqrt x = Real.exp (Real.log x / 2) := by
  rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hx]; congr 1; ring

private lemma sqrt_log_le_two_mul_sqrt_log {x t : ℝ} (hx : 1 ≤ x) (ht : Real.sqrt x ≤ t) :
    Real.sqrt (Real.log x) ≤ 2 * Real.sqrt (Real.log t) := by
  have hx_pos : 0 < x := by linarith
  have hlog_nn : 0 ≤ Real.log x := Real.log_nonneg hx
  have hlog_half : Real.log x / 2 ≤ Real.log t :=
    (Real.log_sqrt hx_pos.le).symm.trans_le (Real.log_le_log (by positivity) ht)
  calc
    Real.sqrt (Real.log x)
      ≤ Real.sqrt (2 * Real.log x) := Real.sqrt_le_sqrt (by linarith)
    _ = Real.sqrt (4 * (Real.log x / 2)) := by ring_nf
    _ = 2 * Real.sqrt (Real.log x / 2) := by
        rw [Real.sqrt_mul (by norm_num), show Real.sqrt 4 = 2 by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]]
    _ ≤ 2 * Real.sqrt (Real.log t) :=
        mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hlog_half) zero_le_two

private lemma one_le_mul_exp_neg_sqrt_log {x c : ℝ} (hx : 3 ≤ x) (hc_nn : 0 ≤ c) (hc1 : c ≤ 1) :
    (1 : ℝ) ≤ x * Real.exp (-c * Real.sqrt (Real.log x)) := by
  have hu1 : 1 ≤ Real.log x := one_le_log_of_three_le hx
  have hsq : Real.sqrt (Real.log x) ≤ Real.log x := sqrt_le_self_of_one_le hu1
  have hx_ge : Real.exp (c * Real.sqrt (Real.log x)) ≤ x :=
    (Real.exp_le_exp.mpr (by nlinarith)).trans_eq (Real.exp_log (by linarith))
  calc
    (1 : ℝ) = Real.exp (c * Real.sqrt (Real.log x)) *
        Real.exp (-c * Real.sqrt (Real.log x)) := by rw [← Real.exp_add]; simp
    _ ≤ x * Real.exp (-c * Real.sqrt (Real.log x)) :=
        mul_le_mul_of_nonneg_right hx_ge (Real.exp_pos _).le

private lemma sqrt_le_mul_exp_neg_sqrt_log {x c : ℝ} (hx : 3 ≤ x) (hc_nn : 0 ≤ c)
    (hc_half : c ≤ 1 / 2) :
    Real.sqrt x ≤ x * Real.exp (-c * Real.sqrt (Real.log x)) := by
  have hx_pos : 0 < x := by linarith
  have hu1 : 1 ≤ Real.log x := one_le_log_of_three_le hx
  have hsq : Real.sqrt (Real.log x) ≤ Real.log x := sqrt_le_self_of_one_le hu1
  calc
    Real.sqrt x = Real.exp (Real.log x / 2) := sqrt_eq_exp_half_log hx_pos
    _ ≤ Real.exp (Real.log x + (-c * Real.sqrt (Real.log x))) :=
        Real.exp_le_exp.mpr (by nlinarith)
    _ = x * Real.exp (-c * Real.sqrt (Real.log x)) := by rw [Real.exp_add, Real.exp_log hx_pos]

private lemma two_mul_sqrt_mul_log_le {x c : ℝ} (hx : 3 ≤ x) (hc_nn : 0 ≤ c)
    (hc_eighth : c ≤ 1 / 8) :
    2 * Real.sqrt x * Real.log x ≤ 8 * x * Real.exp (-2 * c * Real.sqrt (Real.log x)) := by
  have hx_pos : 0 < x := by linarith
  have hu1 : 1 ≤ Real.log x := one_le_log_of_three_le hx
  have hsq : Real.sqrt (Real.log x) ≤ Real.log x := sqrt_le_self_of_one_le hu1
  have hu_le : Real.log x ≤ 4 * Real.exp (Real.log x / 4) := by
    linarith [Real.add_one_le_exp (Real.log x / 4)]
  calc
    2 * Real.sqrt x * Real.log x
      = 2 * Real.exp (Real.log x / 2) * Real.log x := by rw [sqrt_eq_exp_half_log hx_pos]
    _ ≤ 2 * Real.exp (Real.log x / 2) * (4 * Real.exp (Real.log x / 4)) :=
        mul_le_mul_of_nonneg_left hu_le (by positivity)
    _ = 8 * Real.exp (3 * Real.log x / 4) := by
        rw [show 3 * Real.log x / 4 = Real.log x / 2 + Real.log x / 4 by ring, Real.exp_add]; ring
    _ ≤ 8 * Real.exp (Real.log x + (-2 * c * Real.sqrt (Real.log x))) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) (by norm_num)
    _ = 8 * x * Real.exp (-2 * c * Real.sqrt (Real.log x)) := by
        rw [Real.exp_add, Real.exp_log hx_pos]; ring

private lemma log_div_exp_sqrt_le {x c : ℝ} (hx : 3 ≤ x) (hc : 0 < c) :
    Real.log x / Real.exp (c * Real.sqrt (Real.log x)) ≤ 24 / (c ^ 4 * Real.log x) := by
  have hu1 : 1 ≤ Real.log x := one_le_log_of_three_le hx
  have hu_pos : 0 < Real.log x := by linarith
  have hpow := Real.pow_div_factorial_le_exp (c * Real.sqrt (Real.log x)) (by positivity) 4
  have hsq4 : (c * Real.sqrt (Real.log x)) ^ 4 = c ^ 4 * Real.log x ^ 2 := by
    rw [mul_pow, show Real.sqrt (Real.log x) ^ 4 = (Real.sqrt (Real.log x) ^ 2) ^ 2 by ring,
      Real.sq_sqrt hu_pos.le]
  rw [hsq4, show (Nat.factorial 4 : ℝ) = 24 by norm_num [Nat.factorial]] at hpow
  rw [div_le_div_iff₀ (Real.exp_pos _) (by positivity)]
  nlinarith

/-! ### Prime Number Theorem for arithmetic progressions -/

private lemma exists_abs_const_thetaMod_sub_bound :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1 / 8 ∧ ∀ {k ℓ : ℕ}, 1 ≤ ℓ → Nat.Coprime k ℓ →
      ∃ C_ℓ : ℝ, 0 < C_ℓ ∧ ∀ t : ℝ, 2 ≤ t →
        |thetaMod k ℓ t - t / (Nat.totient ℓ : ℝ)| ≤
          C_ℓ * t * Real.exp (-2 * c * Real.sqrt (Real.log t)) := by
  obtain ⟨C₀, c₀, hC₀_pos, hc₀_pos, hSW⟩ :=
    MeasureTheory.PolynomialSiegelWalfisz.exists_siegel_walfisz_exp_error 1 one_pos
  let c : ℝ := min (c₀ / 4) (1 / 8)
  have hc_pos : 0 < c := lt_min (by positivity) (by norm_num)
  have hc_eighth : c ≤ 1 / 8 := min_le_right _ _
  have h2c_le : 2 * c ≤ c₀ := by linarith [min_le_left (c₀ / 4) (1 / 8)]
  refine ⟨c, hc_pos, hc_eighth, fun {k ℓ} hℓ hcop ↦ ?_⟩
  let hnq : NeZero ℓ := ⟨by omega⟩
  have ha : IsUnit (k : ZMod ℓ) := (ZMod.isUnit_iff_coprime k ℓ).mpr hcop
  let T₀ : ℝ := max 3 (Real.exp (ℓ : ℝ))
  let C_small : ℝ := (Real.log 4 + 1) * Real.exp (2 * c * Real.sqrt (Real.log T₀))
  let C_ℓ : ℝ := max (C₀ + 8) C_small
  refine ⟨C_ℓ, lt_max_of_lt_left (by positivity), fun t ht ↦ ?_⟩
  by_cases hbig : T₀ ≤ t
  · have ht3 : 3 ≤ t := (le_max_left 3 _).trans hbig
    have hℓ_log : (ℓ : ℝ) ≤ (Real.log t) ^ (1 : ℝ) := by
      rw [Real.rpow_one]
      simpa [Real.log_exp] using
        Real.log_le_log (Real.exp_pos _) ((le_max_right 3 _).trans hbig)
    have hexp_mono : Real.exp (-c₀ * Real.sqrt (Real.log t)) ≤
        Real.exp (-2 * c * Real.sqrt (Real.log t)) :=
      Real.exp_le_exp.mpr (by nlinarith [Real.sqrt_nonneg (Real.log t)])
    have hpsi_bd : |Chebyshev.psiMod ℓ (k : ZMod ℓ) t - t / (ℓ.totient : ℝ)| ≤
        C₀ * t * Real.exp (-2 * c * Real.sqrt (Real.log t)) :=
      (@hSW t ht3 ℓ hnq hℓ_log (k : ZMod ℓ) ha).trans
        (mul_le_mul_of_nonneg_left hexp_mono (by positivity))
    have hdiff_bd : |Chebyshev.psiMod ℓ (k : ZMod ℓ) t - thetaMod k ℓ t| ≤
        8 * t * Real.exp (-2 * c * Real.sqrt (Real.log t)) :=
      (abs_psiMod_sub_thetaMod_le k ℓ (by linarith)).trans
        (two_mul_sqrt_mul_log_le ht3 hc_pos.le hc_eighth)
    have htri : |thetaMod k ℓ t - t / (ℓ.totient : ℝ)| ≤
        |Chebyshev.psiMod ℓ (k : ZMod ℓ) t - t / (ℓ.totient : ℝ)| +
          |Chebyshev.psiMod ℓ (k : ZMod ℓ) t - thetaMod k ℓ t| := by
      have h1 := abs_sub_le (thetaMod k ℓ t) (Chebyshev.psiMod ℓ (k : ZMod ℓ) t)
        (t / (ℓ.totient : ℝ))
      rw [abs_sub_comm (thetaMod k ℓ t) (Chebyshev.psiMod ℓ (k : ZMod ℓ) t)] at h1; linarith
    have hC_ge : C₀ + 8 ≤ C_ℓ := le_max_left _ _
    calc
      |thetaMod k ℓ t - t / (ℓ.totient : ℝ)|
        ≤ (C₀ + 8) * t * Real.exp (-2 * c * Real.sqrt (Real.log t)) := by linarith
      _ ≤ C_ℓ * t * Real.exp (-2 * c * Real.sqrt (Real.log t)) := by gcongr
  · push Not at hbig
    have htot1 : (1 : ℝ) ≤ (ℓ.totient : ℝ) :=
      Nat.one_le_cast.mpr (Nat.totient_pos.mpr (by omega))
    have htheta_bd : thetaMod k ℓ t ≤ Real.log 4 * t :=
      (thetaMod_le_theta k ℓ t).trans (Chebyshev.theta_le_log4_mul_x (by linarith))
    have hdiv_bd : t / (ℓ.totient : ℝ) ≤ t := div_le_self (by linarith) htot1
    have htriv : |thetaMod k ℓ t - t / (ℓ.totient : ℝ)| ≤ (Real.log 4 + 1) * t := by
      rw [abs_le]
      constructor <;> nlinarith [thetaMod_nonneg k ℓ t,
        show 0 ≤ t / (ℓ.totient : ℝ) by positivity,
        Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 4)]
    have hsqrt_le : Real.sqrt (Real.log t) ≤ Real.sqrt (Real.log T₀) :=
      Real.sqrt_le_sqrt (Real.log_le_log (by linarith) hbig.le)
    have hexp_one : 1 ≤ Real.exp (2 * c * Real.sqrt (Real.log T₀)) *
        Real.exp (-2 * c * Real.sqrt (Real.log t)) := by
      rw [← Real.exp_add]; exact Real.one_le_exp (by nlinarith)
    have hC_ge : C_small ≤ C_ℓ := le_max_right _ _
    have hlog4_pos : 0 ≤ Real.log 4 + 1 := by
      linarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 4)]
    calc
      |thetaMod k ℓ t - t / (ℓ.totient : ℝ)|
        ≤ ((Real.log 4 + 1) * t) *
            (Real.exp (2 * c * Real.sqrt (Real.log T₀)) *
              Real.exp (-2 * c * Real.sqrt (Real.log t))) :=
          htriv.trans (le_mul_of_one_le_right (by positivity) hexp_one)
      _ = C_small * t * Real.exp (-2 * c * Real.sqrt (Real.log t)) := by dsimp only [C_small]; ring
      _ ≤ C_ℓ * t * Real.exp (-2 * c * Real.sqrt (Real.log t)) := by gcongr

/-- **Prime Number Theorem for Arithmetic Progressions** (in terms of `TauCeti.Real.logIntegral`):
there exists an absolute constant $c > 0$ such that for every modulus $\ell \ge 1$ and residue $k$
coprime to $\ell$,
$$\pi(N; k, \ell) - \frac{1}{\varphi(\ell)}\,\mathrm{Li}(N)
  = O\!\left(\frac{N}{\exp(c\sqrt{\log N})}\right)$$
as $N \to \infty$. -/
theorem exists_const_primeCountingMod_sub_logIntegral_isBigO :
    ∃ c : ℝ, 0 < c ∧ ∀ {k ℓ : ℕ}, 1 ≤ ℓ → Nat.Coprime k ℓ →
      (fun N : ℕ ↦ (primeCountingMod N k ℓ : ℝ) -
          (Nat.totient ℓ : ℝ)⁻¹ * TauCeti.Real.logIntegral (N : ℝ))
        =O[Filter.atTop]
      (fun N : ℕ ↦ (N : ℝ) / Real.exp (c * Real.sqrt (Real.log (N : ℝ)))) := by
  obtain ⟨c, hc_pos, hc_eighth, htheta⟩ := exists_abs_const_thetaMod_sub_bound
  refine ⟨c, hc_pos, fun {k ℓ} hℓ hcop ↦ ?_⟩
  obtain ⟨C_ℓ, hC_ℓ_pos, hbd⟩ := htheta hℓ hcop
  let δ : ℝ := (Nat.totient ℓ : ℝ)⁻¹
  have htot1 : (1 : ℝ) ≤ (Nat.totient ℓ : ℝ) :=
    Nat.one_le_cast.mpr (Nat.totient_pos.mpr (by omega))
  have hδ_nn : 0 ≤ δ := by positivity
  have hδ_le1 : δ ≤ 1 := inv_le_one_of_one_le₀ htot1
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  let K : ℝ := C_ℓ + 2 * (C_ℓ / Real.log 2 ^ 2) + 2 / Real.log 2
  refine IsBigO.of_bound K ?_
  filter_upwards [eventually_ge_atTop 4] with N hN
  have hx4 : (4 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hx3 : (3 : ℝ) ≤ (N : ℝ) := by linarith
  have hx2 : (2 : ℝ) ≤ (N : ℝ) := by linarith
  have hx_pos : (0 : ℝ) < (N : ℝ) := by linarith
  have hid := primeCountingMod_sub_mul_logIntegral_eq k ℓ δ hx2
  rw [Nat.floor_natCast] at hid
  have hδ_eq : ∀ t : ℝ, δ * t = t / (Nat.totient ℓ : ℝ) := fun t ↦ inv_mul_eq_div _ _
  have hlogx_ge1 : 1 ≤ Real.log (N : ℝ) := one_le_log_of_three_le hx3
  have hterm1 : |(thetaMod k ℓ (N : ℝ) - δ * (N : ℝ)) / Real.log (N : ℝ)| ≤
      C_ℓ * (N : ℝ) * Real.exp (-c * Real.sqrt (Real.log (N : ℝ))) := by
    rw [abs_div, abs_of_pos (by linarith : 0 < Real.log (N : ℝ)), hδ_eq (N : ℝ)]
    have hexp : Real.exp (-2 * c * Real.sqrt (Real.log (N : ℝ))) ≤
        Real.exp (-c * Real.sqrt (Real.log (N : ℝ))) :=
      Real.exp_le_exp.mpr (by nlinarith [Real.sqrt_nonneg (Real.log (N : ℝ))])
    exact (div_le_self (abs_nonneg _) hlogx_ge1).trans
      ((hbd (N : ℝ) hx2).trans (mul_le_mul_of_nonneg_left hexp (by positivity)))
  have hterm3 : |2 * δ / Real.log 2| ≤
      (2 / Real.log 2) * ((N : ℝ) * Real.exp (-c * Real.sqrt (Real.log (N : ℝ)))) := by
    rw [abs_of_nonneg (by positivity)]
    exact (div_le_div_of_nonneg_right (by linarith) hlog2_pos.le).trans
      (le_mul_of_one_le_right (by positivity)
        (one_le_mul_exp_neg_sqrt_log hx3 hc_pos.le (by linarith)))
  have hsq_ge2 : 2 ≤ Real.sqrt (N : ℝ) := by
    have h4 : Real.sqrt 4 ≤ Real.sqrt (N : ℝ) := Real.sqrt_le_sqrt hx4
    rwa [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two] at h4
  have hsq_le : Real.sqrt (N : ℝ) ≤ (N : ℝ) :=
    Real.sqrt_le_self_iff.mpr (Or.inr (by linarith))
  let g : ℝ → ℝ := fun t ↦ (thetaMod k ℓ t - δ * t) / (t * Real.log t ^ 2)
  have hg_int1 : IntervalIntegrable g volume 2 (Real.sqrt (N : ℝ)) :=
    TauCeti.Real.intervalIntegrable_div_mul_log_sq one_lt_two (by linarith)
      (intervalIntegrable_thetaMod_sub_mul k ℓ δ 2 (Real.sqrt (N : ℝ)))
  have hg_int2 : IntervalIntegrable g volume (Real.sqrt (N : ℝ)) (N : ℝ) :=
    TauCeti.Real.intervalIntegrable_div_mul_log_sq (by linarith) (by linarith)
      (intervalIntegrable_thetaMod_sub_mul k ℓ δ (Real.sqrt (N : ℝ)) (N : ℝ))
  have hint_bd {a b M_exp : ℝ} (hab : a ≤ b) (ha2 : 2 ≤ a) (hM_nn : 0 ≤ M_exp)
      (hg_ab : IntervalIntegrable g volume a b)
      (hexp_ab : ∀ t ∈ Set.Icc a b, Real.exp (-2 * c * Real.sqrt (Real.log t)) ≤ M_exp) :
      |∫ t in a..b, g t| ≤ (b - a) * ((C_ℓ / Real.log 2 ^ 2) * M_exp) := by
    have hmono : (∫ t in a..b, |g t|) ≤ ∫ _t in a..b, (C_ℓ / Real.log 2 ^ 2) * M_exp := by
      refine intervalIntegral.integral_mono_on hab hg_ab.abs intervalIntegrable_const fun t ht ↦ ?_
      have ht2 : 2 ≤ t := ha2.trans ht.1
      have hdenom_pos : 0 < t * Real.log t ^ 2 :=
        mul_pos (by linarith) (pow_pos (Real.log_pos (by linarith)) 2)
      dsimp only [g]
      rw [abs_div, abs_of_pos hdenom_pos, hδ_eq t]
      have hnum : |thetaMod k ℓ t - t / (Nat.totient ℓ : ℝ)| ≤ C_ℓ * t * M_exp :=
        (hbd t ht2).trans (mul_le_mul_of_nonneg_left (hexp_ab t ht) (by positivity))
      have hden : t * Real.log 2 ^ 2 ≤ t * Real.log t ^ 2 :=
        mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ hlog2_pos.le (Real.log_le_log zero_lt_two ht2) 2) (by linarith)
      exact (div_le_div₀ (by positivity) hnum (by positivity) hden).trans_eq (by field_simp)
    rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
    exact (intervalIntegral.abs_integral_le_integral_abs hab).trans hmono
  have hint_low : |∫ t in (2 : ℝ)..Real.sqrt (N : ℝ), g t| ≤
      (C_ℓ / Real.log 2 ^ 2) * ((N : ℝ) * Real.exp (-c * Real.sqrt (Real.log (N : ℝ)))) := by
    have h1 := hint_bd (M_exp := 1) hsq_ge2 le_rfl zero_le_one hg_int1 fun t _ ↦
      Real.exp_le_one_iff.mpr (by nlinarith [Real.sqrt_nonneg (Real.log t)])
    rw [mul_one] at h1
    calc
      |∫ t in (2 : ℝ)..Real.sqrt (N : ℝ), g t|
        ≤ (C_ℓ / Real.log 2 ^ 2) * Real.sqrt (N : ℝ) :=
          h1.trans (by rw [mul_comm]; exact mul_le_mul_of_nonneg_left (by linarith) (by positivity))
      _ ≤ (C_ℓ / Real.log 2 ^ 2) * ((N : ℝ) * Real.exp (-c * Real.sqrt (Real.log (N : ℝ)))) :=
          mul_le_mul_of_nonneg_left
            (sqrt_le_mul_exp_neg_sqrt_log hx3 hc_pos.le (by linarith)) (by positivity)
  have hint_high : |∫ t in Real.sqrt (N : ℝ)..(N : ℝ), g t| ≤
      (C_ℓ / Real.log 2 ^ 2) * ((N : ℝ) * Real.exp (-c * Real.sqrt (Real.log (N : ℝ)))) := by
    have h1 := hint_bd (M_exp := Real.exp (-c * Real.sqrt (Real.log (N : ℝ))))
      hsq_le hsq_ge2 (Real.exp_pos _).le hg_int2 fun t ht ↦ Real.exp_le_exp.mpr
        (by nlinarith [sqrt_log_le_two_mul_sqrt_log (by linarith : (1 : ℝ) ≤ (N : ℝ)) ht.1])
    calc
      |∫ t in Real.sqrt (N : ℝ)..(N : ℝ), g t|
        ≤ (N : ℝ) * ((C_ℓ / Real.log 2 ^ 2) * Real.exp (-c * Real.sqrt (Real.log (N : ℝ)))) :=
          h1.trans (mul_le_mul_of_nonneg_right
            (by linarith [Real.sqrt_nonneg (N : ℝ)]) (by positivity))
      _ = (C_ℓ / Real.log 2 ^ 2) * ((N : ℝ) * Real.exp (-c * Real.sqrt (Real.log (N : ℝ)))) := by
          ring
  have hterm2 : |∫ t in (2 : ℝ)..(N : ℝ), g t| ≤
      2 * (C_ℓ / Real.log 2 ^ 2) * ((N : ℝ) * Real.exp (-c * Real.sqrt (Real.log (N : ℝ)))) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals hg_int1 hg_int2]
    linarith [abs_add_le (∫ t in (2 : ℝ)..Real.sqrt (N : ℝ), g t)
      (∫ t in Real.sqrt (N : ℝ)..(N : ℝ), g t)]
  rw [Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (div_nonneg hx_pos.le (Real.exp_pos _).le), hid]
  have htri : |(thetaMod k ℓ (N : ℝ) - δ * (N : ℝ)) / Real.log (N : ℝ) +
      (∫ t in (2 : ℝ)..(N : ℝ), g t) + 2 * δ / Real.log 2| ≤
      |(thetaMod k ℓ (N : ℝ) - δ * (N : ℝ)) / Real.log (N : ℝ)| +
        |∫ t in (2 : ℝ)..(N : ℝ), g t| + |2 * δ / Real.log 2| :=
    (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
  calc
    |(thetaMod k ℓ (N : ℝ) - δ * (N : ℝ)) / Real.log (N : ℝ) +
        (∫ t in (2 : ℝ)..(N : ℝ), g t) + 2 * δ / Real.log 2|
      ≤ K * ((N : ℝ) * Real.exp (-c * Real.sqrt (Real.log (N : ℝ)))) := by
        dsimp only [K]; linarith
    _ = K * ((N : ℝ) / Real.exp (c * Real.sqrt (Real.log (N : ℝ)))) := by
        rw [neg_mul, Real.exp_neg, div_eq_mul_inv]

/-- **Prime Number Theorem for Arithmetic Progressions**: there exists an absolute constant $c > 0$
such that for every modulus $\ell \ge 1$ and residue $k$ coprime to $\ell$,
$$\left|\pi(N; k, \ell) - \frac{1}{\varphi(\ell)} \int_2^N \frac{dt}{\log t}\right|
  = O\!\left(\frac{N}{\exp(c\sqrt{\log N})}\right)$$
as $N \to \infty$. -/
theorem exists_abs_const_primeCountingMod_sub_logIntegral_isBigO :
    ∃ c : ℝ, 0 < c ∧ ∀ {k ℓ : ℕ}, 1 ≤ ℓ → Nat.Coprime k ℓ →
      (fun N : ℕ ↦ |(primeCountingMod N k ℓ : ℝ) -
          (1 / (Nat.totient ℓ : ℝ)) * (∫ t in (2 : ℝ)..(N : ℝ), 1 / Real.log t)|)
        =O[Filter.atTop]
      (fun N : ℕ ↦ (N : ℝ) / Real.exp (c * Real.sqrt (Real.log (N : ℝ)))) := by
  obtain ⟨c, hc_pos, hPNT⟩ := exists_const_primeCountingMod_sub_logIntegral_isBigO
  refine ⟨c, hc_pos, fun {k ℓ} hℓ hcop ↦ ?_⟩
  refine (hPNT hℓ hcop).norm_left.congr' ?_ EventuallyEq.rfl
  filter_upwards with N
  rw [Real.norm_eq_abs, one_div, logIntegral_eq_integral_one_div_log]

/-! ### Coprimality sharpness and non-coprime progressions -/

private lemma tendsto_log_div_exp_sqrt_log {c : ℝ} (hc : 0 < c) :
    Filter.Tendsto (fun x : ℝ ↦ Real.log x / Real.exp (c * Real.sqrt (Real.log x)))
      Filter.atTop (𝓝 0) := by
  refine squeeze_zero' (g := fun x : ℝ ↦ 24 / (c ^ 4 * Real.log x)) ?_ ?_ ?_
  · filter_upwards [eventually_ge_atTop (3 : ℝ)] with x hx
    have hlog : 0 < Real.log x := by linarith [one_le_log_of_three_le hx]
    positivity
  · filter_upwards [eventually_ge_atTop (3 : ℝ)] with x hx
    exact log_div_exp_sqrt_le hx hc
  · exact tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.const_mul_atTop (by positivity))

/-- When $\gcd(k, \ell) > 1$, at most one prime $p$ can satisfy $p \equiv k \pmod{\ell}$ (namely
$p = \gcd(k, \ell)$ if that greatest common divisor is prime). -/
theorem primeCountingMod_le_one_of_not_coprime {k ℓ : ℕ} (hncop : ¬ Nat.Coprime k ℓ)
    (N : ℕ) : primeCountingMod N k ℓ ≤ 1 := by
  rw [primeCountingMod_def, Finset.card_le_one]
  intro p₁ hp₁ p₂ hp₂
  simp only [Finset.mem_filter] at hp₁ hp₂
  let g : ℕ := Nat.gcd k ℓ
  have hg_dvd (p : ℕ) (hp : p.Prime) (hm : p ≡ k [MOD ℓ]) : g = p := by
    have hg_k : g ∣ k := Nat.gcd_dvd_left k ℓ
    have hg_l : g ∣ ℓ := Nat.gcd_dvd_right k ℓ
    have hg_sum : g ∣ k % ℓ + ℓ * (k / ℓ) := by rw [Nat.mod_add_div]; exact hg_k
    have hg_kmod : g ∣ k % ℓ :=
      (Nat.dvd_add_iff_left (dvd_mul_of_dvd_left hg_l (k / ℓ))).mpr hg_sum
    have hg_pmod : g ∣ p % ℓ := by change p % ℓ = k % ℓ at hm; rwa [hm]
    have hg_p : g ∣ p := by
      rw [← Nat.mod_add_div p ℓ]
      exact dvd_add hg_pmod (dvd_mul_of_dvd_left hg_l (p / ℓ))
    exact (hp.eq_one_or_self_of_dvd g hg_p).resolve_left hncop
  rw [← hg_dvd p₁ hp₁.2.1 hp₁.2.2, ← hg_dvd p₂ hp₂.2.1 hp₂.2.2]

/-- For $N \ge 2$, the unique prime $p \le N$ satisfying $p \equiv 2 \pmod{4}$ is $p = 2$. -/
theorem primeCountingMod_two_four {N : ℕ} (hN : 2 ≤ N) : primeCountingMod N 2 4 = 1 := by
  refine le_antisymm (primeCountingMod_le_one_of_not_coprime (by decide) N) ?_
  rw [primeCountingMod_def, Finset.one_le_card]
  exact ⟨2, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), Nat.prime_two, rfl⟩⟩

/-- For every modulus $\ell \ge 1$, every residue $k$ with $\gcd(k, \ell) > 1$, and every $c > 0$,
the Prime Number Theorem main term $\frac{1}{\varphi(\ell)} \int_2^N \frac{dt}{\log t}$ fails to
approximate $\pi(N; k, \ell)$ within $O(N / \exp(c \sqrt{\log N}))$. -/
theorem not_primeCountingMod_sub_logIntegral_isBigO_of_not_coprime {k ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    (hncop : ¬ Nat.Coprime k ℓ) {c : ℝ} (hc : 0 < c) :
    ¬ ((fun N : ℕ ↦ |(primeCountingMod N k ℓ : ℝ) -
          (1 / (Nat.totient ℓ : ℝ)) * (∫ t in (2 : ℝ)..(N : ℝ), 1 / Real.log t)|)
        =O[Filter.atTop]
      (fun N : ℕ ↦ (N : ℝ) / Real.exp (c * Real.sqrt (Real.log (N : ℝ))))) := by
  intro hO
  obtain ⟨M₀, hM₀⟩ := isBigO_iff.mp hO
  let M : ℝ := max M₀ 1
  have hM_pos : 0 < M := lt_max_of_lt_right zero_lt_one
  have htot_pos : 0 < (Nat.totient ℓ : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr (by omega))
  have hev_div := ((TauCeti.Real.tendsto_div_log_atTop).comp tendsto_natCast_atTop_atTop).eventually
    (eventually_ge_atTop (4 * (Nat.totient ℓ : ℝ)))
  have hev_decay := ((tendsto_log_div_exp_sqrt_log hc).comp tendsto_natCast_atTop_atTop).eventually
    (gt_mem_nhds (by positivity : (0 : ℝ) < (4 * (Nat.totient ℓ : ℝ) * M)⁻¹))
  obtain ⟨N, hN6, hO_N, hdiv_N, hdec_N⟩ :=
    ((eventually_ge_atTop 6).and (hM₀.and (hev_div.and hev_decay))).exists
  have hx6 : (6 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN6
  have hx_pos : (0 : ℝ) < (N : ℝ) := by linarith
  have hlog_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by linarith)
  have hpi_le1 : (primeCountingMod N k ℓ : ℝ) ≤ 1 := by
    exact_mod_cast primeCountingMod_le_one_of_not_coprime hncop N
  have hLi_half : (N : ℝ) / (2 * Real.log (N : ℝ)) ≤ ∫ t in (2 : ℝ)..(N : ℝ), 1 / Real.log t := by
    rw [← logIntegral_eq_integral_one_div_log]
    refine le_trans ?_ (TauCeti.Real.le_logIntegral (by linarith))
    rw [div_le_div_iff₀ (by positivity) hlog_pos]; nlinarith
  have h1_le : 1 ≤ (N : ℝ) / (4 * (Nat.totient ℓ : ℝ) * Real.log (N : ℝ)) := by
    dsimp only [Function.comp_def] at hdiv_N
    exact (one_le_div (by positivity)).mpr ((le_div_iff₀ hlog_pos).mp hdiv_N)
  have hmain_ge : (N : ℝ) / (4 * (Nat.totient ℓ : ℝ) * Real.log (N : ℝ)) ≤
      |(primeCountingMod N k ℓ : ℝ) -
        (1 / (Nat.totient ℓ : ℝ)) * (∫ t in (2 : ℝ)..(N : ℝ), 1 / Real.log t)| := by
    have hterm_ge : (N : ℝ) / (2 * (Nat.totient ℓ : ℝ) * Real.log (N : ℝ)) ≤
        (1 / (Nat.totient ℓ : ℝ)) * (∫ t in (2 : ℝ)..(N : ℝ), 1 / Real.log t) :=
      calc
        (N : ℝ) / (2 * (Nat.totient ℓ : ℝ) * Real.log (N : ℝ))
          = (1 / (Nat.totient ℓ : ℝ)) * ((N : ℝ) / (2 * Real.log (N : ℝ))) := by field_simp
        _ ≤ (1 / (Nat.totient ℓ : ℝ)) * (∫ t in (2 : ℝ)..(N : ℝ), 1 / Real.log t) :=
            mul_le_mul_of_nonneg_left hLi_half (by positivity)
    have hsub : (N : ℝ) / (4 * (Nat.totient ℓ : ℝ) * Real.log (N : ℝ)) ≤
        (1 / (Nat.totient ℓ : ℝ)) * (∫ t in (2 : ℝ)..(N : ℝ), 1 / Real.log t) -
          (primeCountingMod N k ℓ : ℝ) := by
      have hhalf : (N : ℝ) / (2 * (Nat.totient ℓ : ℝ) * Real.log (N : ℝ)) =
          2 * ((N : ℝ) / (4 * (Nat.totient ℓ : ℝ) * Real.log (N : ℝ))) := by ring
      linarith
    exact hsub.trans ((le_abs_self _).trans_eq (abs_sub_comm _ _))
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (abs_nonneg _),
    abs_of_nonneg (div_nonneg hx_pos.le (Real.exp_pos _).le)] at hO_N
  have hineq : (N : ℝ) / (4 * (Nat.totient ℓ : ℝ) * Real.log (N : ℝ)) ≤
      M * ((N : ℝ) / Real.exp (c * Real.sqrt (Real.log (N : ℝ)))) :=
    hmain_ge.trans (hO_N.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)))
  dsimp only [Function.comp_def] at hdec_N
  rw [div_lt_iff₀ (Real.exp_pos _), inv_mul_eq_div, lt_div_iff₀ (by positivity)] at hdec_N
  rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (Real.exp_pos _)] at hineq
  nlinarith

/-- Sharpness counterexample at $(k, \ell) = (2, 4)$: without the coprimality hypothesis
$\gcd(k, \ell) = 1$, the progression $(2, 4)$ contains only the single prime $2$, so
$|\pi(N; 2, 4) - \frac{1}{\varphi(4)} \int_2^N \frac{dt}{\log t}|$ is not
$O(N / \exp(c \sqrt{\log N}))$ for any $c > 0$. -/
theorem not_primeCountingMod_sub_logIntegral_isBigO_two_four (c : ℝ) (hc : 0 < c) :
    ¬ ((fun N : ℕ ↦ |(primeCountingMod N 2 4 : ℝ) -
          (1 / (Nat.totient 4 : ℝ)) * (∫ t in (2 : ℝ)..(N : ℝ), 1 / Real.log t)|)
        =O[Filter.atTop]
      (fun N : ℕ ↦ (N : ℝ) / Real.exp (c * Real.sqrt (Real.log (N : ℝ))))) :=
  not_primeCountingMod_sub_logIntegral_isBigO_of_not_coprime (by decide) (by decide) hc

/-! ### Least prime $\equiv 1 \pmod{4}$ above $n$ and prime gap asymptotics -/

/-- For every $n \in \mathbb{N}$, there exists a prime $p \ge n$ satisfying $p \equiv 1 \pmod{4}$.
-/
theorem exists_prime_ge_mod_four_eq_one (n : ℕ) : ∃ p : ℕ, n ≤ p ∧ p.Prime ∧ p % 4 = 1 := by
  let m : ℕ := 2 * (n + 1).factorial
  let M : ℕ := m ^ 2 + 1
  have hfac_pos : 1 ≤ (n + 1).factorial := Nat.factorial_pos (n + 1)
  have hm_ge2 : 2 ≤ m := by dsimp only [m]; omega
  have hM_ne1 : M ≠ 1 := by dsimp only [M]; nlinarith
  let p : ℕ := M.minFac
  have hp : p.Prime := Nat.minFac_prime hM_ne1
  have hp_dvd : p ∣ M := Nat.minFac_dvd M
  have hnp : n ≤ p := by
    by_contra! hlt
    have hdvd_fac : p ∣ (n + 1).factorial := Nat.dvd_factorial hp.pos (by omega)
    have hdvd_m : p ∣ m := dvd_mul_of_dvd_right hdvd_fac 2
    have hdvd_m2 : p ∣ m ^ 2 := by rw [sq]; exact dvd_mul_of_dvd_left hdvd_m m
    exact hp.not_dvd_one ((Nat.dvd_add_right hdvd_m2).mp hp_dvd)
  have hp_ne2 : p ≠ 2 := fun hp2 ↦ by
    rw [hp2] at hp_dvd
    have hmod : M % 2 = 1 := by
      dsimp only [M, m]
      rw [show (2 * (n + 1).factorial) ^ 2 + 1 = 2 * (2 * (n + 1).factorial ^ 2) + 1 by ring]
      omega
    omega
  have hp_mod4 : p % 4 = 1 := by
    have hp_odd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left hp_ne2
    by_contra hne1
    have hp_mod3 : p % 4 = 3 := by omega
    let _ : Fact p.Prime := ⟨hp⟩
    let x : ZMod p := (m : ZMod p)
    have hx_sq : x ^ 2 = -1 := by
      have hzero : ((M : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff M p).mpr hp_dvd
      dsimp only [M, x] at hzero ⊢; push_cast at hzero
      exact eq_neg_of_add_eq_zero_left hzero
    have hx_ne0 : x ≠ 0 := fun hx0 ↦ by
      rw [hx0, zero_pow two_ne_zero] at hx_sq
      exact one_ne_zero (neg_eq_zero.mp hx_sq.symm)
    have hflt : x ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one hx_ne0
    have hp_sub1 : p - 1 = 2 * (2 * (p / 4) + 1) := by omega
    have hpow_neg1 : x ^ (p - 1) = -1 := by
      rw [hp_sub1, pow_mul, hx_sq, pow_add, pow_mul, neg_one_sq, one_pow, one_mul, pow_one]
    have htwo_zero : ((2 : ℕ) : ZMod p) = 0 := by
      have h2 : (1 : ZMod p) + 1 = 0 := add_eq_zero_iff_eq_neg.mpr (hflt.symm.trans hpow_neg1)
      exact_mod_cast h2
    have hp_le2 : p ≤ 2 := Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff 2 p).mp htwo_zero)
    omega
  exact ⟨p, hnp, hp, hp_mod4⟩

/-- The least prime $p \ge n$ satisfying $p \equiv 1 \pmod{4}$. -/
noncomputable def nextPrimeModFourOne (n : ℕ) : ℕ :=
  Nat.find (exists_prime_ge_mod_four_eq_one n)

/-- Definitional expansion of `nextPrimeModFourOne`. -/
theorem nextPrimeModFourOne_def (n : ℕ) :
    nextPrimeModFourOne n = Nat.find (exists_prime_ge_mod_four_eq_one n) := by
  rfl

/-- `nextPrimeModFourOne n` is at least $n$. -/
theorem le_nextPrimeModFourOne (n : ℕ) : n ≤ nextPrimeModFourOne n :=
  (Nat.find_spec (exists_prime_ge_mod_four_eq_one n)).1

/-- `nextPrimeModFourOne n` is prime. -/
theorem prime_nextPrimeModFourOne (n : ℕ) : (nextPrimeModFourOne n).Prime :=
  (Nat.find_spec (exists_prime_ge_mod_four_eq_one n)).2.1

/-- `nextPrimeModFourOne n` is congruent to $1$ modulo $4$. -/
@[simp, grind =]
theorem nextPrimeModFourOne_mod_four (n : ℕ) : nextPrimeModFourOne n % 4 = 1 :=
  (Nat.find_spec (exists_prime_ge_mod_four_eq_one n)).2.2

/-- Minimality of `nextPrimeModFourOne n`: every prime $p \ge n$ with $p \equiv 1 \pmod{4}$ is at
least `nextPrimeModFourOne n`. -/
theorem nextPrimeModFourOne_le_of_prime {n p : ℕ} (hnp : n ≤ p) (hp : p.Prime)
    (hmod : p % 4 = 1) : nextPrimeModFourOne n ≤ p :=
  Nat.find_min' (exists_prime_ge_mod_four_eq_one n) ⟨hnp, hp, hmod⟩

/-- Since $5$ is the smallest prime congruent to $1$ modulo $4$, `nextPrimeModFourOne n ≥ 5` for
every $n$. -/
theorem five_le_nextPrimeModFourOne (n : ℕ) : 5 ≤ nextPrimeModFourOne n := by
  have hp := prime_nextPrimeModFourOne n
  have hmod := nextPrimeModFourOne_mod_four n
  have hge2 : 2 ≤ nextPrimeModFourOne n := hp.two_le
  by_contra! hlt
  omega

/-- Monotonicity of `nextPrimeModFourOne`. -/
theorem nextPrimeModFourOne_mono {m n : ℕ} (hmn : m ≤ n) :
    nextPrimeModFourOne m ≤ nextPrimeModFourOne n :=
  nextPrimeModFourOne_le_of_prime (hmn.trans (le_nextPrimeModFourOne n))
    (prime_nextPrimeModFourOne n) (nextPrimeModFourOne_mod_four n)

private lemma exists_prime_mem_Icc_of_primeCountingMod_lt {m M k ℓ : ℕ} (hm : 1 ≤ m)
    (hlt : primeCountingMod (m - 1) k ℓ < primeCountingMod M k ℓ) :
    ∃ p : ℕ, m ≤ p ∧ p ≤ M ∧ p.Prime ∧ p ≡ k [MOD ℓ] := by
  by_contra! hnone
  have hsub : (Finset.range (M + 1)).filter (fun p ↦ p.Prime ∧ p ≡ k [MOD ℓ]) ⊆
      (Finset.range ((m - 1) + 1)).filter (fun p ↦ p.Prime ∧ p ≡ k [MOD ℓ]) := by
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_range] at hp ⊢
    refine ⟨?_, hp.2⟩
    by_contra! hge
    exact hnone p (by omega) (by omega) hp.2.1 hp.2.2
  have hle : primeCountingMod M k ℓ ≤ primeCountingMod (m - 1) k ℓ :=
    Finset.card_le_card hsub
  omega

/-- Prime gap bound with de la Vallée Poussin error term: there exists an absolute constant $c > 0$
such that as $n \to \infty$, the least prime $p \ge n$ satisfying $p \equiv 1 \pmod{4}$ satisfies
$$p - n = O\!\left(\frac{n \log n}{\exp(c\sqrt{\log n})}\right).$$ -/
theorem exists_const_nextPrimeModFourOne_sub_isBigO :
    ∃ c : ℝ, 0 < c ∧
      (fun n : ℕ ↦ (nextPrimeModFourOne n : ℝ) - (n : ℝ))
        =O[Filter.atTop]
      (fun n : ℕ ↦
        (n : ℝ) * Real.log (n : ℝ) / Real.exp (c * Real.sqrt (Real.log (n : ℝ)))) := by
  obtain ⟨c₁, hc₁_pos, hPNT⟩ := exists_const_primeCountingMod_sub_logIntegral_isBigO
  obtain ⟨C₀, hC₀⟩ := isBigO_iff.mp (hPNT (k := 1) (ℓ := 4) (by decide) (by decide))
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hC₀
  let C : ℝ := max C₀ 1
  have hC_pos : 0 < C := lt_max_of_lt_right zero_lt_one
  let c : ℝ := min (c₁ / 2) (1 / 4)
  have hc_pos : 0 < c := lt_min (by positivity) (by norm_num)
  have h2c_le : 2 * c ≤ c₁ := by linarith [min_le_left (c₁ / 2) (1 / 4)]
  let A : ℝ := 16 * C + 4
  have hA_pos : 0 < A := by positivity
  refine ⟨c, hc_pos, IsBigO.of_bound (A + 2) ?_⟩
  have hev_dec :=
    ((tendsto_log_div_exp_sqrt_log hc_pos).comp tendsto_natCast_atTop_atTop).eventually
      (gt_mem_nhds (by positivity : (0 : ℝ) < (2 * A)⁻¹))
  filter_upwards [eventually_ge_atTop (max (N₀ + 1) 16), hev_dec] with n hn hdec_n
  have hn_N0 : N₀ + 1 ≤ n := (le_max_left _ _).trans hn
  have hn16 : 16 ≤ n := (le_max_right _ _).trans hn
  have hx16 : (16 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn16
  have hx3 : (3 : ℝ) ≤ (n : ℝ) := by linarith
  have hx_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hlogx_ge1 : 1 ≤ Real.log (n : ℝ) := one_le_log_of_three_le hx3
  let W : ℝ := (n : ℝ) * Real.log (n : ℝ) / Real.exp (c * Real.sqrt (Real.log (n : ℝ)))
  have hW_ge1 : 1 ≤ W := by
    refine (one_le_mul_exp_neg_sqrt_log hx3 hc_pos.le
      (by linarith [min_le_right (c₁ / 2) (1 / 4)])).trans ?_
    dsimp only [W]
    rw [neg_mul, Real.exp_neg, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right
      ((mul_one (n : ℝ)).symm.trans_le (mul_le_mul_of_nonneg_left hlogx_ge1 hx_pos.le))
      (by positivity)
  let E : ℝ := A * W
  have hE_pos : 0 < E := by positivity
  let Δ : ℕ := ⌈E⌉₊ + 1
  have hE_lt_Δ : E < (Δ : ℝ) := by dsimp only [Δ]; push_cast; linarith [Nat.le_ceil E]
  have hΔ_le_EW : (Δ : ℝ) ≤ (A + 2) * W := by
    have hceil : (⌈E⌉₊ : ℝ) < E + 1 := Nat.ceil_lt_add_one hE_pos.le
    dsimp only [Δ, E] at hceil ⊢; push_cast; linarith
  have hΔ_le_n : Δ ≤ n := by
    dsimp only [Function.comp_def] at hdec_n
    have hE_half : E ≤ (n : ℝ) / 2 :=
      calc
        E = A * (n : ℝ) *
            (Real.log (n : ℝ) / Real.exp (c * Real.sqrt (Real.log (n : ℝ)))) := by
          dsimp only [E, W]; ring
        _ ≤ A * (n : ℝ) * (2 * A)⁻¹ := mul_le_mul_of_nonneg_left hdec_n.le (by positivity)
        _ = (n : ℝ) / 2 := by field_simp
    have hΔ_real : (Δ : ℝ) ≤ (n : ℝ) := by
      have hceil : (⌈E⌉₊ : ℝ) < E + 1 := Nat.ceil_lt_add_one hE_pos.le
      dsimp only [Δ]; push_cast; linarith
    exact_mod_cast hΔ_real
  let N₁ : ℕ := n - 1
  let N₂ : ℕ := n + Δ
  have htot4 : (Nat.totient 4 : ℝ) = 2 := by rw [(by decide : Nat.totient 4 = 2)]; norm_num
  have hbd_N (N : ℕ) (hN : N₀ ≤ N) :
      |(primeCountingMod N 1 4 : ℝ) - (2 : ℝ)⁻¹ * TauCeti.Real.logIntegral (N : ℝ)| ≤
        C * ((N : ℝ) / Real.exp (c₁ * Real.sqrt (Real.log (N : ℝ)))) := by
    have h1 := hN₀ N hN
    rw [htot4, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (div_nonneg (Nat.cast_nonneg N) (Real.exp_pos _).le)] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  have hN1_bd := hbd_N N₁ (by dsimp only [N₁]; omega)
  have hN2_bd := hbd_N N₂ (by dsimp only [N₂]; omega)
  have hN1_real : (N₁ : ℝ) = (n : ℝ) - 1 := by
    dsimp only [N₁]; rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hN2_real : (N₂ : ℝ) = (n : ℝ) + (Δ : ℝ) := by dsimp only [N₂]; push_cast; rfl
  have hexp_N1 : Real.exp (c * Real.sqrt (Real.log (n : ℝ))) ≤
      Real.exp (c₁ * Real.sqrt (Real.log (N₁ : ℝ))) := by
    apply Real.exp_le_exp.mpr
    have hsqrt_le_N1 : Real.sqrt (n : ℝ) ≤ (N₁ : ℝ) := by
      rw [hN1_real]
      refine le_of_pow_le_pow_left₀ two_ne_zero (by linarith) ?_
      rw [Real.sq_sqrt hx_pos.le]; nlinarith
    nlinarith [sqrt_log_le_two_mul_sqrt_log (by linarith : (1 : ℝ) ≤ (n : ℝ)) hsqrt_le_N1,
      Real.sqrt_nonneg (Real.log (N₁ : ℝ))]
  have hexp_N2 : Real.exp (c * Real.sqrt (Real.log (n : ℝ))) ≤
      Real.exp (c₁ * Real.sqrt (Real.log (N₂ : ℝ))) := by
    apply Real.exp_le_exp.mpr
    have hsq : Real.sqrt (Real.log (n : ℝ)) ≤ Real.sqrt (Real.log (N₂ : ℝ)) :=
      Real.sqrt_le_sqrt (Real.log_le_log hx_pos (by rw [hN2_real]; linarith))
    nlinarith [Real.sqrt_nonneg (Real.log (n : ℝ))]
  let Q : ℝ := (n : ℝ) / Real.exp (c * Real.sqrt (Real.log (n : ℝ)))
  have hQ_pos : 0 < Q := by positivity
  have herr1 : C * ((N₁ : ℝ) / Real.exp (c₁ * Real.sqrt (Real.log (N₁ : ℝ)))) ≤ C * Q :=
    mul_le_mul_of_nonneg_left
      (div_le_div₀ hx_pos.le (by rw [hN1_real]; linarith) (Real.exp_pos _) hexp_N1) hC_pos.le
  have herr2 : C * ((N₂ : ℝ) / Real.exp (c₁ * Real.sqrt (Real.log (N₂ : ℝ)))) ≤ 2 * (C * Q) := by
    have hN2_le_2n : (N₂ : ℝ) ≤ 2 * (n : ℝ) := by
      rw [hN2_real]; linarith [show (Δ : ℝ) ≤ (n : ℝ) by exact_mod_cast hΔ_le_n]
    calc
      C * ((N₂ : ℝ) / Real.exp (c₁ * Real.sqrt (Real.log (N₂ : ℝ))))
        ≤ C * ((2 * (n : ℝ)) / Real.exp (c * Real.sqrt (Real.log (n : ℝ)))) :=
          mul_le_mul_of_nonneg_left
            (div_le_div₀ (by positivity) hN2_le_2n (Real.exp_pos _) hexp_N2) hC_pos.le
      _ = 2 * (C * Q) := by dsimp only [Q]; ring
  have hLi_diff : 4 * (C * Q) + Q <
      (1 / 2 : ℝ) * TauCeti.Real.logIntegral (N₂ : ℝ) -
        (1 / 2 : ℝ) * TauCeti.Real.logIntegral (N₁ : ℝ) := by
    have hN1_gt1 : (1 : ℝ) < (N₁ : ℝ) := by rw [hN1_real]; linarith
    have hN2_gt1 : (1 : ℝ) < (N₂ : ℝ) := by rw [hN2_real]; linarith
    have hN1_le_N2 : (N₁ : ℝ) ≤ (N₂ : ℝ) := by rw [hN1_real, hN2_real]; linarith
    have hadj : TauCeti.Real.logIntegral (N₂ : ℝ) - TauCeti.Real.logIntegral (N₁ : ℝ) =
        ∫ t in (N₁ : ℝ)..(N₂ : ℝ), (Real.log t)⁻¹ := by
      rw [TauCeti.Real.logIntegral_def, TauCeti.Real.logIntegral_def]
      have h1 := intervalIntegral.integral_add_adjacent_intervals
        (a := (2 : ℝ)) (b := (N₁ : ℝ)) (c := (N₂ : ℝ))
        (f := fun t : ℝ ↦ (Real.log t ^ 1)⁻¹)
        (TauCeti.Real.intervalIntegrable_inv_log_pow 1 one_lt_two hN1_gt1)
        (TauCeti.Real.intervalIntegrable_inv_log_pow 1 hN1_gt1 hN2_gt1)
      simp only [pow_one] at h1; linarith
    have hlow : ((N₂ : ℝ) - (N₁ : ℝ)) / Real.log (N₂ : ℝ) ≤
        ∫ t in (N₁ : ℝ)..(N₂ : ℝ), (Real.log t)⁻¹ := by
      simpa using TauCeti.Real.le_integral_inv_log_pow 1 hN1_gt1 hN1_le_N2
    have hlogN2 : Real.log (N₂ : ℝ) ≤ 2 * Real.log (n : ℝ) := by
      have hN2_sq : (N₂ : ℝ) ≤ (n : ℝ) ^ 2 := by
        rw [hN2_real]; nlinarith [show (Δ : ℝ) ≤ (n : ℝ) by exact_mod_cast hΔ_le_n]
      exact (Real.log_le_log (by linarith) hN2_sq).trans_eq (Real.log_pow (n : ℝ) 2)
    have hdiff_gt : E < (N₂ : ℝ) - (N₁ : ℝ) := by rw [hN2_real, hN1_real]; linarith
    have hquot : E / (2 * Real.log (n : ℝ)) < ((N₂ : ℝ) - (N₁ : ℝ)) / Real.log (N₂ : ℝ) :=
      calc
        E / (2 * Real.log (n : ℝ)) < ((N₂ : ℝ) - (N₁ : ℝ)) / (2 * Real.log (n : ℝ)) :=
          div_lt_div_of_pos_right hdiff_gt (by positivity)
        _ ≤ ((N₂ : ℝ) - (N₁ : ℝ)) / Real.log (N₂ : ℝ) :=
          div_le_div_of_nonneg_left (by linarith) (Real.log_pos hN2_gt1) hlogN2
    have hE_eq : (1 / 2 : ℝ) * (E / (2 * Real.log (n : ℝ))) = 4 * (C * Q) + Q := by
      dsimp only [E, A, W, Q]; field_simp; ring
    linarith [hadj]
  have hcount_lt_real : (primeCountingMod N₁ 1 4 : ℝ) < (primeCountingMod N₂ 1 4 : ℝ) := by
    have h1 : (primeCountingMod N₁ 1 4 : ℝ) - (1 / 2 : ℝ) * TauCeti.Real.logIntegral (N₁ : ℝ) ≤
        C * Q := by
      simpa only [one_div] using (abs_le.mp hN1_bd).2.trans herr1
    have h2 : -(2 * (C * Q)) ≤
        (primeCountingMod N₂ 1 4 : ℝ) - (1 / 2 : ℝ) * TauCeti.Real.logIntegral (N₂ : ℝ) := by
      have h2' : -(C * ((N₂ : ℝ) / Real.exp (c₁ * Real.sqrt (Real.log (N₂ : ℝ))))) ≤
          (primeCountingMod N₂ 1 4 : ℝ) - (1 / 2 : ℝ) * TauCeti.Real.logIntegral (N₂ : ℝ) := by
        simpa only [one_div] using (abs_le.mp hN2_bd).1
      linarith
    linarith [mul_pos hC_pos hQ_pos]
  have hcount_lt : primeCountingMod N₁ 1 4 < primeCountingMod N₂ 1 4 := by
    exact_mod_cast hcount_lt_real
  obtain ⟨p, hnp, hpN2, hp_prime, hp_mod⟩ :=
    exists_prime_mem_Icc_of_primeCountingMod_lt (m := n) (M := N₂) (by omega) hcount_lt
  have hnext_le : nextPrimeModFourOne n ≤ N₂ :=
    (nextPrimeModFourOne_le_of_prime hnp hp_prime hp_mod).trans hpN2
  have hsub_nn : 0 ≤ (nextPrimeModFourOne n : ℝ) - (n : ℝ) :=
    sub_nonneg.mpr (by exact_mod_cast le_nextPrimeModFourOne n)
  have hsub_le : (nextPrimeModFourOne n : ℝ) - (n : ℝ) ≤ (Δ : ℝ) := by
    have : (nextPrimeModFourOne n : ℝ) ≤ (n : ℝ) + (Δ : ℝ) := by
      rw [← hN2_real]; exact_mod_cast hnext_le
    linarith
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hsub_nn,
    abs_of_nonneg (by positivity : 0 ≤ W)]
  exact hsub_le.trans hΔ_le_EW

/-- As $n \to \infty$, the least prime $p \ge n$ satisfying $p \equiv 1 \pmod{4}$ satisfies
$p - n = o(n)$. -/
theorem nextPrimeModFourOne_sub_isLittleO :
    (fun n : ℕ ↦ (nextPrimeModFourOne n : ℝ) - (n : ℝ)) =o[Filter.atTop] (fun n : ℕ ↦ (n : ℝ)) := by
  obtain ⟨c, hc_pos, hBigO⟩ := exists_const_nextPrimeModFourOne_sub_isBigO
  refine hBigO.trans_isLittleO ?_
  have h0 : (fun n : ℕ ↦ Real.log (n : ℝ) / Real.exp (c * Real.sqrt (Real.log (n : ℝ)))) =o[atTop]
      (fun _ : ℕ ↦ (1 : ℝ)) := by
    rw [isLittleO_one_iff]
    exact (tendsto_log_div_exp_sqrt_log hc_pos).comp tendsto_natCast_atTop_atTop
  refine (h0.mul_isBigO (isBigO_refl (fun n : ℕ ↦ (n : ℝ)) atTop)).congr' ?_
    (EventuallyEq.of_eq (funext fun n ↦ one_mul (n : ℝ)))
  filter_upwards with n
  ring

/-- Ratio form of the prime gap bound: `nextPrimeModFourOne n / n → 1` as $n \to \infty$. -/
theorem tendsto_nextPrimeModFourOne_div_atTop :
    Filter.Tendsto (fun n : ℕ ↦ (nextPrimeModFourOne n : ℝ) / (n : ℝ)) Filter.atTop (𝓝 1) := by
  have h0 := nextPrimeModFourOne_sub_isLittleO.tendsto_div_nhds_zero
  have h1 : Filter.Tendsto (fun n : ℕ ↦ 1 + ((nextPrimeModFourOne n : ℝ) - (n : ℝ)) / (n : ℝ))
      Filter.atTop (𝓝 1) := by simpa using tendsto_const_nhds.add h0
  refine h1.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp; ring

/-- Inverse ratio form of the prime gap bound: `n / nextPrimeModFourOne n → 1` as $n \to \infty$.
-/
theorem tendsto_div_nextPrimeModFourOne_atTop :
    Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) / (nextPrimeModFourOne n : ℝ)) Filter.atTop (𝓝 1) := by
  simpa only [inv_one, Function.comp_def, inv_div] using
    tendsto_nextPrimeModFourOne_div_atTop.inv₀ one_ne_zero

end Papers.arxiv_2506_18113
