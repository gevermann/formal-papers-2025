module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefano Frixione, "Some identities which
   involve Stirling numbers", arXiv:2505.21197 (v1), https://arxiv.org/abs/2505.21197v1. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Antidiag.Pi
public import Papers.arxiv_2505_21197.StirlingSecondBasic

import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Algebra.Order.Antidiag.Finsupp
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Div

/-!
# Section 3 Part 2: Multiple Rising-Factorial Identities for Stirling Numbers of the Second Kind

This module formalizes the second part of Section 3 (`\label{sec:S2}`, eqs. `(\ref{albegawl})`--
`(\ref{albegaw2})` and `strid.tex:595`--`strid.tex:693`) of Stefano Frixione,
*Some identities which involve Stirling numbers* (`arXiv:2505.21197v1`).

## Main declarations

- `rRatio`, `rRatio_def`, `rRatio_zero_left`, `rRatio_self`: rational binomial ratio
  $r_l(a; b) = \binom{n + q + a}{l} / \binom{n + q + b}{l}$ (`(\ref{rm1m2mod})`).
- `cBar_single_mul_rRatio_eq`: simplification identity relating
  $\bar{c}_l(n, q; \alpha^{(k)}) r_l(m; k) / k!$ to
  $\binom{n + q + m}{l} \hat{c}(n - l, q, k, \alpha)$ (`strid.tex:676`--`strid.tex:678`).
- `prod_rescale_invOneSubPow_eq_sum`, `prod_rescale_invOneSubPow_eq_cyclic_sum`: partial-fraction
  decompositions of $\prod_{i=0}^{\lambda - 1} (1 - a_i X)^{-m_i}$ in `PowerSeries K`.
- `cBar_multi_eq`, `cBar_multi_eq_nested_sum`: general $\lambda \ge 2$ multiple rising-factorial
  identity (`(\ref{albegawl})`) in both filtered `antidiagonalTuple` form and nested `Icc` sum form.
- `cBar_two_eq`: explicit $\lambda = 2$ specialization (`(\ref{albegaw2})`).
- `cBar_multi_reduce_one`, `cBar_multi_reduce_one_ring_choose`: $\lambda = 1$ reduction
  (`strid.tex:680`--`strid.tex:682`) and its `Ring.choose` form for $\lambda \ge 1$ with
  $m_i = 0$ and $\alpha_i \neq \alpha_0$ ($i \ge 1$).

## Source correspondence

- `strid.tex:597`--`strid.tex:625`: `rRatio`,
  `cBar_multi_eq`, `cBar_multi_eq_nested_sum`.
- `strid.tex:633`--`strid.tex:656`: `cBar_two_eq`.
- `strid.tex:676`--`strid.tex:682`: `cBar_single_mul_rRatio_eq`, `cBar_multi_reduce_one`,
  `cBar_multi_reduce_one_ring_choose`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2505_21197

open Finset

/-! ### Rational binomial ratio `rRatio` and single-factor simplification -/

section RatioAndSingle

/-- Rational binomial ratio $r_l(a; b) = \binom{n + q + a}{l} / \binom{n + q + b}{l}$. -/
@[expose] noncomputable def rRatio (l n q a b : ℕ) : ℚ :=
  ((n + q + a).choose l : ℚ) / ((n + q + b).choose l : ℚ)

/-- Definitional unfolding of `rRatio`. -/
theorem rRatio_def (l n q a b : ℕ) :
    rRatio l n q a b = ((n + q + a).choose l : ℚ) / ((n + q + b).choose l : ℚ) :=
  rfl

/-- At $l = 0$, `rRatio 0 n q a b = 1`. -/
@[simp]
theorem rRatio_zero_left (n q a b : ℕ) : rRatio 0 n q a b = 1 := by
  simp [rRatio_def]

/-- When `l ≤ n`, the denominator of `rRatio l n q a b` is nonzero, so `rRatio l n q a a = 1`. -/
theorem rRatio_self {l n : ℕ} (q a : ℕ) (hl : l ≤ n) : rRatio l n q a a = 1 := by
  rw [rRatio_def]
  exact div_self (Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne')

/-- Simplification identity: for `l ≤ n` and `alpha : Fin (q + 1)`,
$\bar{c}_l(n, q; \alpha^{(k)}) \frac{r_l(m; k)}{k!} =
\binom{n + q + m}{l} \hat{c}(n - l, q, k, \alpha)$. -/
theorem cBar_single_mul_rRatio_eq {l n : ℕ} (q m k : ℕ) (alpha : Fin (q + 1)) (hl : l ≤ n) :
    (cBar l n q (fun nVec ↦ (1 + nVec alpha).ascFactorial k) : ℚ) *
        (rRatio l n q m k / (k.factorial : ℚ)) =
      ((n + q + m).choose l : ℚ) * (hatC (n - l) q k alpha.1 : ℚ) := by
  have hsingle :
      (cBar l n q (fun nVec ↦ ((1 + nVec alpha).ascFactorial k : ℚ))) =
        (k.factorial : ℚ) * ((n + q + k).choose l : ℚ) * (hatC (n - l) q k alpha.1 : ℚ) := by
    simpa [cBar_def] using congrArg (Nat.cast (R := ℚ)) (cBar_single_eq q k alpha hl)
  rw [hsingle, rRatio_def]
  have hk0 : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hch0 : ((n + q + k).choose l : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
  field_simp [hk0, hch0]

end RatioAndSingle

/-! ### Partial-fraction decomposition in `PowerSeries K` -/

section PartialFractions

private lemma rescale_invOneSubPow_mul_one_sub_pow {R : Type*} [CommRing R] (a : R) (d : ℕ) :
    PowerSeries.rescale a (PowerSeries.invOneSubPow R d).val *
        (1 - PowerSeries.C a * PowerSeries.X) ^ d = 1 := by
  have h := congrArg (PowerSeries.rescale a) (PowerSeries.invOneSubPow R d).val_inv
  rw [PowerSeries.invOneSubPow_inv_eq_one_sub_pow] at h
  simpa [map_mul, map_pow, map_sub, map_one, PowerSeries.rescale_X] using h

private lemma isCoprime_one_sub_C_mul_X {K : Type*} [Field K] {a b : K} (hab : a ≠ b) :
    IsCoprime (1 - Polynomial.C a * Polynomial.X) (1 - Polynomial.C b * Polynomial.X) := by
  refine ⟨Polynomial.C ((b - a)⁻¹ * b), -Polynomial.C ((b - a)⁻¹ * a), ?_⟩
  have hsub : Polynomial.C ((b - a)⁻¹ * b) * (1 - Polynomial.C a * Polynomial.X) +
      (-Polynomial.C ((b - a)⁻¹ * a)) * (1 - Polynomial.C b * Polynomial.X) =
      Polynomial.C ((b - a)⁻¹ * (b - a)) := by
    simp only [Polynomial.C_mul, Polynomial.C_sub]; ring
  rw [hsub, inv_mul_cancel₀ (sub_ne_zero.mpr hab.symm), map_one]

private lemma degree_one_sub_C_mul_X_pow {K : Type*} [Field K] {a : K} (ha : a ≠ 0) (d : ℕ) :
    ((1 - Polynomial.C a * Polynomial.X) ^ d).degree = (d : WithBot ℕ) := by
  have hlin : (1 - Polynomial.C a * Polynomial.X).degree = 1 := by
    rw [show 1 - Polynomial.C a * Polynomial.X =
        Polynomial.C (-a) * (Polynomial.X - Polynomial.C a⁻¹) by
      simp [mul_sub, ← Polynomial.C_mul, ha]; ring,
      Polynomial.degree_C_mul (neg_ne_zero.mpr ha), Polynomial.degree_X_sub_C]
  rw [Polynomial.degree_pow, hlin, nsmul_one]

private lemma coe_finset_sum_ps {R ι : Type*} [CommRing R] (s : Finset ι)
    (f : ι → Polynomial R) :
    ((∑ i ∈ s, f i : Polynomial R) : PowerSeries R) = ∑ i ∈ s, (f i : PowerSeries R) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih => simp [ha, Polynomial.coe_add, ih]

private lemma coe_finset_prod_ps {R ι : Type*} [CommRing R] (s : Finset ι)
    (f : ι → Polynomial R) :
    ((∏ i ∈ s, f i : Polynomial R) : PowerSeries R) = ∏ i ∈ s, (f i : PowerSeries R) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih => simp [ha, Polynomial.coe_mul, ih]

private lemma coeff_prod_rescale_invOneSubPow_piAntidiag {R ι : Type*} [CommRing R]
    [DecidableEq ι] (S : Finset ι) (a : ι → R) (m : ι → ℕ) (hm : ∀ i ∈ S, 1 ≤ m i) (r : ℕ) :
    PowerSeries.coeff r
        (∏ i ∈ S, PowerSeries.rescale (a i) (PowerSeries.invOneSubPow R (m i)).val) =
      ∑ rVec ∈ Finset.piAntidiag S r,
        ∏ i ∈ S, a i ^ rVec i * (((m i - 1 + rVec i).choose (rVec i) : ℕ) : R) := by
  classical
  rw [PowerSeries.coeff_prod]
  refine Finset.sum_bij (fun (l : ι →₀ ℕ) _ i ↦ l i) ?_ ?_ ?_ ?_
  · intro l hl
    rw [Finset.mem_finsuppAntidiag] at hl
    exact Finset.mem_piAntidiag.mpr ⟨hl.1, fun i hi ↦ hl.2 (Finsupp.mem_support_iff.mpr hi)⟩
  · intro _ _ _ _ h; ext i; exact congrFun h i
  · intro rVec hr
    rw [Finset.mem_piAntidiag] at hr
    let l : ι →₀ ℕ := Finsupp.onFinset S rVec fun i hi ↦ hr.2 i hi
    refine ⟨l, Finset.mem_finsuppAntidiag.mpr ⟨by simpa [l] using hr.1, fun i hi ↦
      hr.2 i (by simpa [l] using Finsupp.mem_support_iff.mp hi)⟩, rfl⟩
  · intro l _
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    rw [PowerSeries.coeff_rescale,
      PowerSeries.invOneSubPow_val_eq_mk_sub_one_add_choose_of_pos R (m i) (hm i hi),
      PowerSeries.coeff_mk, Nat.add_comm (m i - 1) (l i), Nat.choose_symm_add]

private lemma inv_sub_comp_linear {K : Type*} [Field K] {a : K} (ha : a ≠ 0) :
    (Polynomial.C a⁻¹ * (1 - Polynomial.X)).comp (1 - Polynomial.C a * Polynomial.X) =
      Polynomial.X := by
  rw [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.sub_comp, Polynomial.one_comp,
    Polynomial.X_comp,
    show (1 : Polynomial K) - (1 - Polynomial.C a * Polynomial.X) =
      Polynomial.C a * Polynomial.X by ring,
    ← mul_assoc, ← Polynomial.C_mul, inv_mul_cancel₀ ha, Polynomial.C_1, one_mul]

private lemma one_sub_C_mul_X_comp_inv {K : Type*} [Field K] (a b : K) :
    (1 - Polynomial.C b * Polynomial.X).comp (Polynomial.C a⁻¹ * (1 - Polynomial.X)) =
      1 - Polynomial.C (b * a⁻¹) * (1 - Polynomial.X) := by
  rw [Polynomial.sub_comp, Polynomial.one_comp, Polynomial.mul_comp, Polynomial.C_comp,
    Polynomial.X_comp, ← mul_assoc, ← Polynomial.C_mul]

private lemma prod_one_sub_mul_one_sub_eq_one {K : Type*} [Field K] {lam : ℕ}
    (U : Finset (Fin lam)) (a : Fin lam → K) (m : Fin lam → ℕ) :
    (∏ i ∈ U, (1 - PowerSeries.C (a i) * PowerSeries.X) ^ m i) *
      (∏ i ∈ U, PowerSeries.rescale (a i) (PowerSeries.invOneSubPow K (m i)).val) = 1 := by
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_eq_one fun i _ ↦ by
    rw [mul_comm]; exact rescale_invOneSubPow_mul_one_sub_pow (a i) (m i)

private lemma pf_coeff_match {K : Type*} [Field K] {lam : ℕ} (a : Fin lam → K)
    (ha : Function.Injective a) (ha0 : ∀ i, a i ≠ 0) (m : Fin lam → ℕ) (hm : ∀ i, 1 ≤ m i)
    (s : Fin lam) (r : ℕ) (hr : r < m s) :
    let U : Finset (Fin lam) := Finset.univ
    let mTot : ℕ := ∑ i : Fin lam, m i
    let d : Fin lam → K := fun i ↦ -((a i - a s) / a s)
    let c : Fin lam → K := fun i ↦ a i / (a i - a s)
    let Rs : PowerSeries K := PowerSeries.C (∏ i ∈ U.erase s, (d i)⁻¹ ^ m i) *
      ∏ i ∈ U.erase s, PowerSeries.rescale (c i) (PowerSeries.invOneSubPow K (m i)).val
    PowerSeries.coeff r Rs =
      ∑ kRest ∈ (Finset.piAntidiag (U.erase s) (mTot - (m s - r))).filter
          (fun kRest ↦ ∀ i ∈ U.erase s, m i ≤ kRest i),
        (∏ i ∈ U.erase s, (((kRest i - 1).choose (kRest i - m i) : ℕ) : K)) *
          ((-1 : K) ^ (mTot - m s) * a s ^ (mTot - m s) *
            ∏ i ∈ U.erase s, a i ^ (kRest i - m i)) /
          ∏ i ∈ U.erase s, (a i - a s) ^ kRest i := by
  intro U mTot d c Rs
  dsimp [Rs]
  rw [PowerSeries.coeff_C_mul,
    coeff_prod_rescale_invOneSubPow_piAntidiag (U.erase s) c m (fun i _ ↦ hm i) r,
    Finset.mul_sum]
  have hsum_erase : ∑ i ∈ U.erase s, m i = mTot - m s := by
    have h := Finset.add_sum_erase U m (Finset.mem_univ s)
    change m s + ∑ i ∈ U.erase s, m i = mTot at h; omega
  have hm_le : m s ≤ mTot :=
    Finset.single_le_sum (fun i _ ↦ Nat.zero_le (m i)) (Finset.mem_univ s)
  refine Finset.sum_bij
    (fun (rVec : Fin lam → ℕ) _ i ↦ if i ∈ U.erase s then rVec i + m i else 0) ?_ ?_ ?_ ?_
  · intro rVec hrVec
    rw [Finset.mem_piAntidiag] at hrVec
    rw [Finset.mem_filter, Finset.mem_piAntidiag]
    have hsum_new : ∑ i ∈ U.erase s, (if i ∈ U.erase s then rVec i + m i else 0) =
        (∑ i ∈ U.erase s, rVec i) + ∑ i ∈ U.erase s, m i := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i hi ↦ by simp [hi]
    refine ⟨⟨by rw [hsum_new, hrVec.1, hsum_erase]; omega,
      fun i hi ↦ by by_contra hnot; simp [hnot] at hi⟩, fun i hi ↦ by simp [hi]⟩
  · intro r₁ hr₁ r₂ hr₂ h; ext i
    by_cases hi : i ∈ U.erase s
    · have h' := congrFun h i; simp only [hi, ↓reduceIte] at h'; omega
    · have h1 : r₁ i = 0 := by
        by_contra hne; exact hi ((Finset.mem_piAntidiag.mp hr₁).2 i hne)
      have h2 : r₂ i = 0 := by
        by_contra hne; exact hi ((Finset.mem_piAntidiag.mp hr₂).2 i hne)
      rw [h1, h2]
  · intro kRest hkRest
    rw [Finset.mem_filter, Finset.mem_piAntidiag] at hkRest
    refine ⟨fun i ↦ if i ∈ U.erase s then kRest i - m i else 0, ?_, ?_⟩
    · rw [Finset.mem_piAntidiag]
      refine ⟨?_, fun i hi ↦ by by_contra hnot; simp [hnot] at hi⟩
      have hadd_sum :
          (∑ i ∈ U.erase s, (if i ∈ U.erase s then kRest i - m i else 0)) +
            ∑ i ∈ U.erase s, m i = ∑ i ∈ U.erase s, kRest i := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i hi ↦ by
          have hle := hkRest.2 i hi; simp only [hi, ↓reduceIte]; omega
      have hk_sum : ∑ i ∈ U.erase s, kRest i = mTot - (m s - r) := hkRest.1.1; omega
    · ext i
      by_cases hi : i ∈ U.erase s
      · have hle := hkRest.2 i hi; simp only [hi, ↓reduceIte]; omega
      · have h0 : kRest i = 0 := by by_contra hne; exact hi (hkRest.1.2 i hne)
        simp [hi, h0]
  · intro rVec _
    have hconst_prod : ∏ i ∈ U.erase s, (d i)⁻¹ ^ m i =
        (-1 : K) ^ (mTot - m s) * a s ^ (mTot - m s) *
          (∏ i ∈ U.erase s, (a i - a s) ^ m i)⁻¹ := by
      have hfac : ∀ i ∈ U.erase s,
          (d i)⁻¹ ^ m i = (-1 : K) ^ m i * a s ^ m i * ((a i - a s) ^ m i)⁻¹ := fun i hi ↦ by
        have hdiff : a i - a s ≠ 0 :=
          sub_ne_zero.mpr fun h ↦ (Finset.mem_erase.mp hi).1 (ha h)
        rw [show (d i)⁻¹ = (-1 : K) * a s * (a i - a s)⁻¹ by
            dsimp [d]; field_simp [ha0 s, hdiff],
          mul_pow, mul_pow, inv_pow]
      rw [Finset.prod_congr rfl hfac, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
        Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum, hsum_erase,
        Finset.prod_inv_distrib]
    have hmain_prod :
        ∏ i ∈ U.erase s, c i ^ rVec i * (((m i - 1 + rVec i).choose (rVec i) : ℕ) : K) =
          (∏ i ∈ U.erase s, a i ^ rVec i) * (∏ i ∈ U.erase s, (a i - a s) ^ rVec i)⁻¹ *
            (∏ i ∈ U.erase s, (((m i - 1 + rVec i).choose (rVec i) : ℕ) : K)) := by
      rw [Finset.prod_mul_distrib, Finset.prod_congr rfl (f := fun i ↦ c i ^ rVec i)
        (g := fun i ↦ a i ^ rVec i * ((a i - a s) ^ rVec i)⁻¹)
        (fun i _ ↦ by dsimp [c]; rw [div_pow, div_eq_mul_inv]),
        Finset.prod_mul_distrib, Finset.prod_inv_distrib]
    have hchoose_prod :
        ∏ i ∈ U.erase s, ((((if i ∈ U.erase s then rVec i + m i else 0) - 1).choose
            ((if i ∈ U.erase s then rVec i + m i else 0) - m i) : ℕ) : K) =
          ∏ i ∈ U.erase s, (((m i - 1 + rVec i).choose (rVec i) : ℕ) : K) :=
      Finset.prod_congr rfl fun i hi ↦ by
        have := hm i; simp only [hi, ↓reduceIte, Nat.add_sub_cancel]
        rw [show rVec i + m i - 1 = m i - 1 + rVec i by omega]
    have ha_prod :
        ∏ i ∈ U.erase s, a i ^ ((if i ∈ U.erase s then rVec i + m i else 0) - m i) =
          ∏ i ∈ U.erase s, a i ^ rVec i := Finset.prod_congr rfl fun i hi ↦ by simp [hi]
    have hden_prod :
        ∏ i ∈ U.erase s, (a i - a s) ^ (if i ∈ U.erase s then rVec i + m i else 0) =
          (∏ i ∈ U.erase s, (a i - a s) ^ m i) * ∏ i ∈ U.erase s, (a i - a s) ^ rVec i := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun i hi ↦ by simp only [hi, ↓reduceIte, ← pow_add, add_comm]
    rw [hconst_prod, hmain_prod, hchoose_prod, ha_prod, hden_prod, div_eq_mul_inv, mul_inv]
    ring

private lemma pf_dvd_one_sub {K : Type*} [Field K] {lam : ℕ} (a : Fin lam → K)
    (ha : Function.Injective a) (ha0 : ∀ i, a i ≠ 0) (m : Fin lam → ℕ)
    (coeffC : Fin lam → ℕ → K) (s : Fin lam)
    (hcoeff : ∀ r : ℕ, r < m s →
      let U : Finset (Fin lam) := Finset.univ
      let d : Fin lam → K := fun i ↦ -((a i - a s) / a s)
      let c : Fin lam → K := fun i ↦ a i / (a i - a s)
      let Rs : PowerSeries K := PowerSeries.C (∏ i ∈ U.erase s, (d i)⁻¹ ^ m i) *
        ∏ i ∈ U.erase s, PowerSeries.rescale (c i) (PowerSeries.invOneSubPow K (m i)).val
      PowerSeries.coeff r Rs = coeffC s (m s - r)) :
    let U : Finset (Fin lam) := Finset.univ
    let Q : Polynomial K := ∏ i ∈ U.erase s, (1 - Polynomial.C (a i) * Polynomial.X) ^ m i
    let N : Polynomial K := ∑ k1 ∈ Finset.Icc 1 (m s),
      Polynomial.C (coeffC s k1) * (1 - Polynomial.C (a s) * Polynomial.X) ^ (m s - k1)
    (1 - Polynomial.C (a s) * Polynomial.X) ^ m s ∣ 1 - N * Q := by
  intro U Q N
  let linInv : Polynomial K := Polynomial.C (a s)⁻¹ * (1 - Polynomial.X)
  let linFwd : Polynomial K := 1 - Polynomial.C (a s) * Polynomial.X
  let σ : Polynomial K →+* Polynomial K := Polynomial.compRingHom linInv
  let τ : Polynomial K →+* Polynomial K := Polynomial.compRingHom linFwd
  have hτσ : ∀ p : Polynomial K, τ (σ p) = p := fun p ↦ by
    change (p.comp linInv).comp linFwd = p
    rw [Polynomial.comp_assoc, inv_sub_comp_linear (ha0 s), Polynomial.comp_X]
  have hσ_lin : linFwd.comp linInv = Polynomial.X := by
    dsimp [linFwd, linInv]
    rw [one_sub_C_mul_X_comp_inv (a s) (a s), mul_inv_cancel₀ (ha0 s), Polynomial.C_1, one_mul]
    ring
  let d : Fin lam → K := fun i ↦ -((a i - a s) / a s)
  let c : Fin lam → K := fun i ↦ a i / (a i - a s)
  have hσ_fac : ∀ i ∈ U.erase s,
      (1 - Polynomial.C (a i) * Polynomial.X).comp linInv =
        Polynomial.C (d i) * (1 - Polynomial.C (c i) * Polynomial.X) := fun i hi ↦ by
    have hdiff : a i - a s ≠ 0 := sub_ne_zero.mpr fun h ↦ (Finset.mem_erase.mp hi).1 (ha h)
    dsimp [linInv]; rw [one_sub_C_mul_X_comp_inv (a s) (a i)]
    have hconst : (1 : K) - a i * (a s)⁻¹ = d i := by dsimp [d]; field_simp [ha0 s]; ring
    have hcoeff' : d i * c i = -(a i * (a s)⁻¹) := by dsimp [d, c]; field_simp [ha0 s, hdiff]
    have hrew : (1 : Polynomial K) - Polynomial.C (a i * (a s)⁻¹) * (1 - Polynomial.X) =
        Polynomial.C (1 - a i * (a s)⁻¹) -
          Polynomial.C (-(a i * (a s)⁻¹)) * Polynomial.X := by
      simp only [Polynomial.C_sub, Polynomial.C_neg, Polynomial.C_1]; ring
    rw [hrew, hconst, ← hcoeff', Polynomial.C_mul]; ring
  have hσ_Q : σ Q = Polynomial.C (∏ i ∈ U.erase s, d i ^ m i) *
      ∏ i ∈ U.erase s, (1 - Polynomial.C (c i) * Polynomial.X) ^ m i := by
    simp only [σ, Q, Polynomial.coe_compRingHom, Polynomial.prod_comp, Polynomial.pow_comp]
    rw [Finset.prod_congr rfl fun i hi ↦ by rw [hσ_fac i hi]]
    simp_rw [mul_pow, Finset.prod_mul_distrib, ← map_pow, ← map_prod]
  have hσ_N : σ N =
      ∑ k1 ∈ Finset.Icc 1 (m s), Polynomial.C (coeffC s k1) * Polynomial.X ^ (m s - k1) := by
    simp only [σ, N, Polynomial.coe_compRingHom, Polynomial.sum_comp, Polynomial.mul_comp,
      Polynomial.C_comp, Polynomial.pow_comp]
    exact Finset.sum_congr rfl fun k1 _ ↦ by
      change Polynomial.C (coeffC s k1) * (linFwd.comp linInv) ^ (m s - k1) = _; rw [hσ_lin]
  let Rs : PowerSeries K := PowerSeries.C (∏ i ∈ U.erase s, (d i)⁻¹ ^ m i) *
    ∏ i ∈ U.erase s, PowerSeries.rescale (c i) (PowerSeries.invOneSubPow K (m i)).val
  have hQ_inv : ((σ Q : Polynomial K) : PowerSeries K) * Rs = 1 := by
    rw [hσ_Q, Polynomial.coe_mul, Polynomial.coe_C, coe_finset_prod_ps]
    simp only [Polynomial.coe_pow, Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_mul,
      Polynomial.coe_C, Polynomial.coe_X]
    have hconst_inv :
        (∏ i ∈ U.erase s, d i ^ m i) * (∏ i ∈ U.erase s, (d i)⁻¹ ^ m i) = 1 := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_eq_one fun i hi ↦ ?_
      have hdi : d i ≠ 0 := by
        dsimp [d]
        exact neg_ne_zero.mpr (div_ne_zero
          (sub_ne_zero.mpr fun h ↦ (Finset.mem_erase.mp hi).1 (ha h)) (ha0 s))
      rw [← mul_pow, mul_inv_cancel₀ hdi, one_pow]
    have hprod_inv := prod_one_sub_mul_one_sub_eq_one (U.erase s) c m
    calc
      (PowerSeries.C (∏ i ∈ U.erase s, d i ^ m i) *
          ∏ i ∈ U.erase s, (1 - PowerSeries.C (c i) * PowerSeries.X) ^ m i) * Rs
          = PowerSeries.C ((∏ i ∈ U.erase s, d i ^ m i) *
              (∏ i ∈ U.erase s, (d i)⁻¹ ^ m i)) *
            ((∏ i ∈ U.erase s, (1 - PowerSeries.C (c i) * PowerSeries.X) ^ m i) *
              ∏ i ∈ U.erase s,
                PowerSeries.rescale (c i) (PowerSeries.invOneSubPow K (m i)).val) := by
            dsimp [Rs]; rw [map_mul]; ring
      _ = 1 := by rw [hconst_inv, hprod_inv, map_one, mul_one]
  have hcoeff_match : ∀ r : ℕ, r < m s →
      PowerSeries.coeff r Rs = PowerSeries.coeff r ((σ N : Polynomial K) : PowerSeries K) := by
    intro r hr
    have hN_coeff : PowerSeries.coeff r ((σ N : Polynomial K) : PowerSeries K) =
        coeffC s (m s - r) := by
      rw [Polynomial.coeff_coe, hσ_N, Polynomial.finsetSum_coeff]
      simp only [Polynomial.coeff_C_mul_X_pow]
      rw [Finset.sum_eq_single (m s - r)]
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd (Nat.sub_sub_self hr.le).symm h]
      · intro k1 hk1 _; have := Finset.mem_Icc.mp hk1
        exact ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)
      · intro hnot; exact absurd (Finset.mem_Icc.mpr ⟨by omega, Nat.sub_le (m s) r⟩) hnot
    rw [hN_coeff, hcoeff r hr]
  have hdiv_X : Polynomial.X ^ m s ∣ σ (1 - N * Q) := by
    rw [Polynomial.X_pow_dvd_iff]
    intro r hr
    rw [← Polynomial.coeff_coe]
    have heq : ((σ (1 - N * Q) : Polynomial K) : PowerSeries K) =
        (Rs - ((σ N : Polynomial K) : PowerSeries K)) *
          ((σ Q : Polynomial K) : PowerSeries K) := by
      simp only [map_sub, map_one, map_mul, Polynomial.coe_sub, Polynomial.coe_one,
        Polynomial.coe_mul]
      rw [sub_mul, mul_comm Rs, hQ_inv]
    rw [heq, PowerSeries.coeff_mul]
    refine Finset.sum_eq_zero fun p hp ↦ ?_
    rw [map_sub, hcoeff_match p.1 (by have := Finset.mem_antidiagonal.mp hp; omega),
      sub_self, zero_mul]
  have hdvd_tau := map_dvd τ hdiv_X
  rw [hτσ, map_pow] at hdvd_tau
  simpa [τ, linFwd] using hdvd_tau

/-- Partial-fraction expansion of $\prod_{i=0}^{\lambda - 1} (1 - a_i X)^{-m_i}$ in
`PowerSeries K` for pairwise distinct nonzero elements $a_i \in K$ and positive multiplicities
$m_i \ge 1$. -/
theorem prod_rescale_invOneSubPow_eq_sum {K : Type*} [Field K] {lam : ℕ} (hlam : 1 ≤ lam)
    (a : Fin lam → K) (ha : Function.Injective a) (ha0 : ∀ i, a i ≠ 0)
    (m : Fin lam → ℕ) (hm : ∀ i, 1 ≤ m i) :
    (∏ i : Fin lam, PowerSeries.rescale (a i) (PowerSeries.invOneSubPow K (m i)).val) =
      ∑ s : Fin lam,
        ∑ k1 ∈ Finset.Icc 1 (m s),
          PowerSeries.C
              (∑ kRest ∈ (Finset.piAntidiag ((Finset.univ : Finset (Fin lam)).erase s)
                  ((∑ i : Fin lam, m i) - k1)).filter
                  (fun kRest ↦ ∀ i ∈ (Finset.univ : Finset (Fin lam)).erase s, m i ≤ kRest i),
                (∏ i ∈ (Finset.univ : Finset (Fin lam)).erase s,
                    (((kRest i - 1).choose (kRest i - m i) : ℕ) : K)) *
                  ((-1 : K) ^ ((∑ i : Fin lam, m i) - m s) *
                    a s ^ ((∑ i : Fin lam, m i) - m s) *
                    ∏ i ∈ (Finset.univ : Finset (Fin lam)).erase s, a i ^ (kRest i - m i)) /
                  ∏ i ∈ (Finset.univ : Finset (Fin lam)).erase s, (a i - a s) ^ kRest i) *
            PowerSeries.rescale (a s) (PowerSeries.invOneSubPow K k1).val := by
  let U : Finset (Fin lam) := Finset.univ
  let mTot : ℕ := ∑ i : Fin lam, m i
  let coeffC : Fin lam → ℕ → K := fun s k1 ↦
    ∑ kRest ∈ (Finset.piAntidiag (U.erase s) (mTot - k1)).filter
        (fun kRest ↦ ∀ i ∈ U.erase s, m i ≤ kRest i),
      (∏ i ∈ U.erase s, (((kRest i - 1).choose (kRest i - m i) : ℕ) : K)) *
        ((-1 : K) ^ (mTot - m s) * a s ^ (mTot - m s) *
          ∏ i ∈ U.erase s, a i ^ (kRest i - m i)) /
        ∏ i ∈ U.erase s, (a i - a s) ^ kRest i
  let Pi : Fin lam → Polynomial K := fun i ↦ (1 - Polynomial.C (a i) * Polynomial.X) ^ m i
  let P : Polynomial K := ∏ i : Fin lam, Pi i
  let Q : Fin lam → Polynomial K := fun s ↦ ∏ i ∈ U.erase s, Pi i
  let N : Fin lam → Polynomial K := fun s ↦
    ∑ k1 ∈ Finset.Icc 1 (m s),
      Polynomial.C (coeffC s k1) * (1 - Polynomial.C (a s) * Polynomial.X) ^ (m s - k1)
  let F : Polynomial K := ∑ s : Fin lam, N s * Q s
  have hmTot_pos : 1 ≤ mTot := le_trans (hm ⟨0, hlam⟩)
    (Finset.single_le_sum (fun i _ ↦ Nat.zero_le (m i)) (Finset.mem_univ (⟨0, hlam⟩ : Fin lam)))
  have hPi_ne : ∀ i : Fin lam, Pi i ≠ 0 := fun i ↦ pow_ne_zero _ fun h0 ↦ by
    have hcoeff := congrArg (fun p : Polynomial K ↦ p.coeff 0) h0; simp at hcoeff
  have hdeg_Pi : ∀ i : Fin lam, (Pi i).degree = (m i : WithBot ℕ) := fun i ↦
    degree_one_sub_C_mul_X_pow (ha0 i) (m i)
  have hdeg_prod : ∀ S : Finset (Fin lam),
      (∏ i ∈ S, Pi i).degree = ((∑ i ∈ S, m i : ℕ) : WithBot ℕ) := fun S ↦ by
    classical
    induction S using Finset.cons_induction with
    | empty => simp
    | cons j S' hj ih =>
      have hprod_ne : (∏ i ∈ S', Pi i) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ ↦ hPi_ne i
      have hmul_ne : (Pi j).leadingCoeff * (∏ i ∈ S', Pi i).leadingCoeff ≠ 0 :=
        mul_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr (hPi_ne j))
          (Polynomial.leadingCoeff_ne_zero.mpr hprod_ne)
      rw [Finset.prod_cons, Finset.sum_cons, Polynomial.degree_mul' hmul_ne, hdeg_Pi j, ih]
      push_cast; ring
  have hdeg_P : P.degree = (mTot : WithBot ℕ) := hdeg_prod U
  have hdeg_Q : ∀ s : Fin lam, (Q s).degree = ((mTot - m s : ℕ) : WithBot ℕ) := fun s ↦ by
    have h := Finset.add_sum_erase U m (Finset.mem_univ s)
    change m s + ∑ i ∈ U.erase s, m i = mTot at h
    rw [hdeg_prod (U.erase s), show ∑ i ∈ U.erase s, m i = mTot - m s by omega]
  have hdeg_N : ∀ s : Fin lam, (N s).degree < (m s : WithBot ℕ) := fun s ↦ by
    refine (Polynomial.degree_sum_le _ _).trans_lt
      ((Finset.sup_lt_iff (WithBot.bot_lt_coe (m s))).mpr fun k1 hk1 ↦ ?_)
    have hk1_mem := Finset.mem_Icc.mp hk1
    have hterm : (Polynomial.C (coeffC s k1) *
        (1 - Polynomial.C (a s) * Polynomial.X) ^ (m s - k1)).degree ≤
        ((m s - k1 : ℕ) : WithBot ℕ) := by
      refine (Polynomial.degree_mul_le _ _).trans ?_
      rw [degree_one_sub_C_mul_X_pow (ha0 s) (m s - k1)]
      exact add_le_of_nonpos_left Polynomial.degree_C_le
    exact hterm.trans_lt (Nat.cast_lt.mpr (by omega))
  have hdeg_sub : (1 - F).degree < P.degree := by
    have hdeg_F : F.degree < P.degree := by
      rw [hdeg_P]
      refine (Polynomial.degree_sum_le _ _).trans_lt
        ((Finset.sup_lt_iff (WithBot.bot_lt_coe mTot)).mpr fun s _ ↦ ?_)
      have hm_le : m s ≤ mTot :=
        Finset.single_le_sum (fun i _ ↦ Nat.zero_le (m i)) (Finset.mem_univ s)
      calc
        (N s * Q s).degree ≤ (N s).degree + (Q s).degree := Polynomial.degree_mul_le _ _
        _ < (m s : WithBot ℕ) + ((mTot - m s : ℕ) : WithBot ℕ) := by
            rw [hdeg_Q s]; exact WithBot.add_lt_add_right WithBot.coe_ne_bot (hdeg_N s)
        _ = (mTot : WithBot ℕ) := by norm_cast; omega
    refine (Polynomial.degree_sub_le 1 F).trans_lt (max_lt ?_ hdeg_F)
    rw [hdeg_P, Polynomial.degree_one]
    exact Nat.cast_lt.mpr hmTot_pos
  have hdvd_each : ∀ s : Fin lam, Pi s ∣ (1 - F) := fun s ↦ by
    have hF_split : F = N s * Q s + ∑ s' ∈ U.erase s, N s' * Q s' := by
      simpa [F] using (Finset.add_sum_erase U (fun s' ↦ N s' * Q s') (Finset.mem_univ s)).symm
    have hdvd_rest : Pi s ∣ ∑ s' ∈ U.erase s, N s' * Q s' :=
      Finset.dvd_sum fun s' hs' ↦ dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _
        (Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hs').1.symm, Finset.mem_univ s⟩)) (N s')
    have hdvd_main : Pi s ∣ 1 - N s * Q s :=
      pf_dvd_one_sub a ha ha0 m coeffC s fun r hr ↦ pf_coeff_match a ha ha0 m hm s r hr
    rw [hF_split, show 1 - (N s * Q s + ∑ s' ∈ U.erase s, N s' * Q s') =
      (1 - N s * Q s) - ∑ s' ∈ U.erase s, N s' * Q s' by ring]
    exact dvd_sub hdvd_main hdvd_rest
  have hdvd_P : P ∣ 1 - F := Finset.prod_dvd_of_coprime
    (fun i _ j _ hij ↦ (isCoprime_one_sub_C_mul_X fun h ↦ hij (ha h)).pow) fun s _ ↦ hdvd_each s
  have hpoly : (1 : Polynomial K) = F :=
    sub_eq_zero.mp (Polynomial.eq_zero_of_dvd_of_degree_lt hdvd_P hdeg_sub)
  let G : PowerSeries K :=
    ∏ i : Fin lam, PowerSeries.rescale (a i) (PowerSeries.invOneSubPow K (m i)).val
  change G = _
  have hF_ps : (1 : PowerSeries K) = ((F : Polynomial K) : PowerSeries K) := by
    simpa using congrArg (fun p : Polynomial K ↦ (p : PowerSeries K)) hpoly
  rw [show G = ((F : Polynomial K) : PowerSeries K) * G by rw [← hF_ps, one_mul]]
  dsimp [F]
  rw [coe_finset_sum_ps, Finset.sum_mul]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  have hQG : ((Q s : Polynomial K) : PowerSeries K) * G =
      PowerSeries.rescale (a s) (PowerSeries.invOneSubPow K (m s)).val := by
    have hQ_ps : ((Q s : Polynomial K) : PowerSeries K) =
        ∏ i ∈ U.erase s, (1 - PowerSeries.C (a i) * PowerSeries.X) ^ m i := by
      dsimp [Q, Pi]; rw [coe_finset_prod_ps]
      simp only [Polynomial.coe_pow, Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_mul,
        Polynomial.coe_C, Polynomial.coe_X]
    have hG_split : G = PowerSeries.rescale (a s) (PowerSeries.invOneSubPow K (m s)).val *
        ∏ i ∈ U.erase s, PowerSeries.rescale (a i) (PowerSeries.invOneSubPow K (m i)).val :=
      (Finset.mul_prod_erase U
        (fun i ↦ PowerSeries.rescale (a i) (PowerSeries.invOneSubPow K (m i)).val)
        (Finset.mem_univ s)).symm
    rw [hQ_ps, hG_split, mul_left_comm, prod_one_sub_mul_one_sub_eq_one, mul_one]
  rw [Polynomial.coe_mul, mul_assoc, hQG]
  dsimp [N]
  rw [coe_finset_sum_ps, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k1 hk1 ↦ ?_
  simp only [Polynomial.coe_mul, Polynomial.coe_C, Polynomial.coe_pow, Polynomial.coe_sub,
    Polynomial.coe_one, Polynomial.coe_X]
  rw [mul_assoc]
  congr 1
  have hsplit : m s - k1 + k1 = m s := Nat.sub_add_cancel (Finset.mem_Icc.mp hk1).2
  have hinv_add : PowerSeries.rescale (a s) (PowerSeries.invOneSubPow K (m s)).val =
      PowerSeries.rescale (a s) (PowerSeries.invOneSubPow K (m s - k1)).val *
        PowerSeries.rescale (a s) (PowerSeries.invOneSubPow K k1).val := by
    rw [← map_mul, ← Units.val_mul, ← PowerSeries.invOneSubPow_add, hsplit]
  rw [hinv_add, ← mul_assoc, mul_comm ((1 - PowerSeries.C (a s) * PowerSeries.X) ^ (m s - k1)),
    rescale_invOneSubPow_mul_one_sub_pow (a s) (m s - k1), one_mul]

private lemma shiftSucc_injOn {lam : ℕ} (hlam : 1 ≤ lam) (s : Fin lam) :
    Function.Injective
      (fun i : Fin (lam - 1) ↦ s + i.succ.cast (Nat.sub_add_cancel hlam)) := by
  intro i j hij
  have hval := congrArg Fin.val (add_left_cancel hij)
  simp only [Fin.val_cast, Fin.val_succ] at hval
  exact Fin.ext (by omega)

private lemma shiftSucc_mem_erase {lam : ℕ} (hlam : 1 ≤ lam) (s : Fin lam)
    (i : Fin (lam - 1)) :
    s + i.succ.cast (Nat.sub_add_cancel hlam) ∈ (Finset.univ : Finset (Fin lam)).erase s := by
  have : NeZero lam := ⟨by omega⟩
  rw [Finset.mem_erase]
  refine ⟨fun heq ↦ ?_, Finset.mem_univ _⟩
  have h0 : i.succ.cast (Nat.sub_add_cancel hlam) = 0 :=
    add_left_cancel (heq.trans (add_zero s).symm)
  have hv := congrArg Fin.val h0
  simp at hv

private lemma exists_shiftSucc_of_mem_erase {lam : ℕ} (hlam : 1 ≤ lam) (s : Fin lam)
    {y : Fin lam} (hy : y ∈ (Finset.univ : Finset (Fin lam)).erase s) :
    ∃ i : Fin (lam - 1), s + i.succ.cast (Nat.sub_add_cancel hlam) = y := by
  have : NeZero lam := ⟨by omega⟩
  have hdiff_ne : y - s ≠ 0 := sub_ne_zero.mpr (Finset.mem_erase.mp hy).1
  have hdiff_pos : 1 ≤ (y - s).1 := by
    by_contra h0
    exact hdiff_ne (Fin.ext (by have : (0 : Fin lam).1 = 0 := Fin.val_zero _; omega))
  refine ⟨⟨(y - s).1 - 1, by have := (y - s).2; omega⟩, ?_⟩
  have hcast :
      (⟨(y - s).1 - 1, by have := (y - s).2; omega⟩ : Fin (lam - 1)).succ.cast
          (Nat.sub_add_cancel hlam) = y - s :=
    Fin.ext (by simp [Nat.sub_add_cancel hdiff_pos])
  rw [hcast, add_sub_cancel]

private lemma prod_erase_eq_prod_shiftSucc {M : Type*} [CommMonoid M] {lam : ℕ}
    (hlam : 1 ≤ lam) (s : Fin lam) (f : Fin lam → M) :
    ∏ j ∈ (Finset.univ : Finset (Fin lam)).erase s, f j =
      ∏ i : Fin (lam - 1), f (s + i.succ.cast (Nat.sub_add_cancel hlam)) := by
  symm
  refine Finset.prod_bij (fun i _ ↦ s + i.succ.cast (Nat.sub_add_cancel hlam))
    (fun i _ ↦ shiftSucc_mem_erase hlam s i)
    (fun i _ j _ hij ↦ shiftSucc_injOn hlam s hij)
    (fun y hy ↦ by
      obtain ⟨i, hi⟩ := exists_shiftSucc_of_mem_erase hlam s hy
      exact ⟨i, Finset.mem_univ i, hi⟩)
    (fun _ _ ↦ rfl)

private lemma sum_erase_eq_sum_shiftSucc {M : Type*} [AddCommMonoid M] {lam : ℕ}
    (hlam : 1 ≤ lam) (s : Fin lam) (f : Fin lam → M) :
    ∑ j ∈ (Finset.univ : Finset (Fin lam)).erase s, f j =
      ∑ i : Fin (lam - 1), f (s + i.succ.cast (Nat.sub_add_cancel hlam)) := by
  symm
  refine Finset.sum_bij (fun i _ ↦ s + i.succ.cast (Nat.sub_add_cancel hlam))
    (fun i _ ↦ shiftSucc_mem_erase hlam s i)
    (fun i _ j _ hij ↦ shiftSucc_injOn hlam s hij)
    (fun y hy ↦ by
      obtain ⟨i, hi⟩ := exists_shiftSucc_of_mem_erase hlam s hy
      exact ⟨i, Finset.mem_univ i, hi⟩)
    (fun _ _ ↦ rfl)

/-- Cyclic-shift `antidiagonalTuple` partial-fraction expansion of
$\prod_{i=0}^{\lambda - 1} (1 - a_i X)^{-m_i}$ in `PowerSeries K`. -/
theorem prod_rescale_invOneSubPow_eq_cyclic_sum {K : Type*} [Field K] {lam : ℕ} (hlam : 1 ≤ lam)
    (a : Fin lam → K) (ha : Function.Injective a) (ha0 : ∀ i, a i ≠ 0)
    (m : Fin lam → ℕ) (hm : ∀ i, 1 ≤ m i) :
    (∏ i : Fin lam, PowerSeries.rescale (a i) (PowerSeries.invOneSubPow K (m i)).val) =
      ∑ s : Fin lam,
        ∑ k1 ∈ Finset.Icc 1 (m s),
          PowerSeries.C
              (∑ kRest ∈ (Finset.Nat.antidiagonalTuple (lam - 1)
                  ((∑ i : Fin lam, m i) - k1)).filter
                  (fun kRest ↦ ∀ i : Fin (lam - 1),
                    m (s + i.succ.cast (Nat.sub_add_cancel hlam)) ≤ kRest i),
                (∏ i : Fin (lam - 1),
                    (((kRest i - 1).choose
                      (kRest i - m (s + i.succ.cast (Nat.sub_add_cancel hlam))) : ℕ) : K)) *
                  ((-1 : K) ^ ((∑ i : Fin lam, m i) - m s) *
                    a s ^ ((∑ i : Fin lam, m i) - m s) *
                    ∏ i : Fin (lam - 1),
                      a (s + i.succ.cast (Nat.sub_add_cancel hlam)) ^
                        (kRest i - m (s + i.succ.cast (Nat.sub_add_cancel hlam)))) /
                  ∏ i : Fin (lam - 1),
                    (a (s + i.succ.cast (Nat.sub_add_cancel hlam)) - a s) ^ kRest i) *
            PowerSeries.rescale (a s) (PowerSeries.invOneSubPow K k1).val := by
  classical
  rw [prod_rescale_invOneSubPow_eq_sum hlam a ha ha0 m hm]
  refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun k1 _ ↦ ?_
  congr 2
  let shift : Fin (lam - 1) → Fin lam :=
    fun i ↦ s + i.succ.cast (Nat.sub_add_cancel hlam)
  let fromPi : (Fin lam → ℕ) → (Fin (lam - 1) → ℕ) := fun kRest i ↦ kRest (shift i)
  refine Finset.sum_bij (fun kRest _ ↦ fromPi kRest) ?_ ?_ ?_ ?_
  · intro kRest hkRest
    rw [Finset.mem_filter, Finset.mem_piAntidiag] at hkRest
    rw [Finset.mem_filter, Finset.Nat.mem_antidiagonalTuple]
    exact ⟨(sum_erase_eq_sum_shiftSucc hlam s kRest).symm.trans hkRest.1.1,
      fun i ↦ hkRest.2 (shift i) (shiftSucc_mem_erase hlam s i)⟩
  · intro k₁ hk₁ k₂ hk₂ h
    rw [Finset.mem_filter, Finset.mem_piAntidiag] at hk₁ hk₂
    ext j
    by_cases hj : j = s
    · subst hj
      have h1 : k₁ j = 0 := by by_contra hne; exact (Finset.mem_erase.mp (hk₁.1.2 j hne)).1 rfl
      have h2 : k₂ j = 0 := by by_contra hne; exact (Finset.mem_erase.mp (hk₂.1.2 j hne)).1 rfl
      rw [h1, h2]
    · obtain ⟨i, hi⟩ := exists_shiftSucc_of_mem_erase hlam s
        (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩)
      simpa [fromPi, shift, hi] using congrFun h i
  · intro kRest hkRest
    rw [Finset.mem_filter, Finset.Nat.mem_antidiagonalTuple] at hkRest
    let toPi : Fin lam → ℕ := fun j ↦
      if hj : j = s then 0
      else kRest (Classical.choose (exists_shiftSucc_of_mem_erase hlam s
        (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩)))
    have htoPi_shift : ∀ i : Fin (lam - 1), toPi (shift i) = kRest i := fun i ↦ by
      have hne : shift i ≠ s := (Finset.mem_erase.mp (shiftSucc_mem_erase hlam s i)).1
      dsimp [toPi]
      split_ifs with heq
      · exact absurd heq hne
      · have hspec := Classical.choose_spec (exists_shiftSucc_of_mem_erase hlam s
          (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ (shift i)⟩))
        rw [shiftSucc_injOn hlam s hspec]
    refine ⟨toPi, ?_, funext htoPi_shift⟩
    rw [Finset.mem_filter, Finset.mem_piAntidiag]
    refine ⟨⟨?_, ?_⟩, fun j hj ↦ ?_⟩
    · rw [sum_erase_eq_sum_shiftSucc hlam s toPi]
      simpa [shift, htoPi_shift] using hkRest.1
    · intro j hj
      by_contra hnot
      have hjs : j = s := by
        by_contra hne; exact hnot (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ j⟩)
      subst hjs; simp [toPi] at hj
    · obtain ⟨i, hi⟩ := exists_shiftSucc_of_mem_erase hlam s hj
      rw [← hi, htoPi_shift i]; exact hkRest.2 i
  · intro kRest _
    rw [prod_erase_eq_prod_shiftSucc hlam s
        (fun j ↦ (((kRest j - 1).choose (kRest j - m j) : ℕ) : K)),
      prod_erase_eq_prod_shiftSucc hlam s (fun j ↦ a j ^ (kRest j - m j)),
      prod_erase_eq_prod_shiftSucc hlam s (fun j ↦ (a j - a s) ^ kRest j)]

end PartialFractions

/-! ### Power-series substitution helper and general `cBar_multi_eq` -/

section MultiRisingFactorial

private lemma coeff_X_pow_mul_rescale_invOneSubPow {R : Type*} [CommRing R] (a : R)
    (d k n : ℕ) :
    PowerSeries.coeff n
        (PowerSeries.X ^ d * PowerSeries.rescale a (PowerSeries.invOneSubPow R k).val) =
      if d ≤ n then a ^ (n - d) *
        (if k = 0 then (if n = d then 1 else 0)
         else (((k - 1) + (n - d)).choose (k - 1) : R))
      else 0 := by
  rw [PowerSeries.coeff_X_pow_mul']
  by_cases hdn : d ≤ n
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hdn h, ite_eq_left_iff.mpr fun h ↦ absurd hdn h]
    rcases eq_or_ne k 0 with rfl | hk
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h, PowerSeries.invOneSubPow_zero,
        Units.val_one, map_one, PowerSeries.coeff_one]
      by_cases hnd : n = d
      · subst hnd; simp
      · simp [hnd, show n - d ≠ 0 by omega]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hk, PowerSeries.coeff_rescale,
        PowerSeries.invOneSubPow_val_eq_mk_sub_one_add_choose_of_pos R k (Nat.pos_of_ne_zero hk),
        PowerSeries.coeff_mk]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hdn, ite_eq_right_iff.mpr fun h ↦ absurd h hdn]

private lemma invOneSubPow_one_pow_mul {R : Type*} [CommRing R] (d k : ℕ) :
    PowerSeries.invOneSubPow R 1 ^ d * PowerSeries.invOneSubPow R k =
      PowerSeries.invOneSubPow R (d + k) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [pow_succ', mul_assoc, ih, ← PowerSeries.invOneSubPow_add,
      show 1 + (d + k) = d + 1 + k by omega]

private lemma coeff_subst_X_mul_rescale_invOneSubPow {R : Type*} [CommRing R] (a : R)
    (G : PowerSeries R) (k n : ℕ) (hk : 1 ≤ k) :
    PowerSeries.coeff n
        (G.subst (PowerSeries.X * PowerSeries.rescale a (PowerSeries.invOneSubPow R 1).val) *
          PowerSeries.rescale a (PowerSeries.invOneSubPow R k).val) =
      ∑ d ∈ Finset.range (n + 1),
        PowerSeries.coeff d G *
          (a ^ (n - d) * (((n + (k - 1)).choose (n - d) : ℕ) : R)) := by
  let U1 : PowerSeries R := PowerSeries.rescale a (PowerSeries.invOneSubPow R 1).val
  let Uk : PowerSeries R := PowerSeries.rescale a (PowerSeries.invOneSubPow R k).val
  let b : PowerSeries R := PowerSeries.X * U1
  have hb_subst : PowerSeries.HasSubst b :=
    PowerSeries.HasSubst.of_constantCoeff_zero' (by simp [b])
  have hb_pow : ∀ d e : ℕ, e < d → PowerSeries.coeff e (b ^ d) = 0 := fun d e hed ↦ by
    rw [show b ^ d = PowerSeries.X ^ d * U1 ^ d by simp [b, mul_pow],
      PowerSeries.coeff_X_pow_mul', ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)]
  have hsubst_range : ∀ e ∈ Finset.range (n + 1),
      PowerSeries.coeff e (G.subst b) =
        ∑ d ∈ Finset.range (n + 1), PowerSeries.coeff d G * PowerSeries.coeff e (b ^ d) := by
    intro e he
    have hen : e ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp he)
    rw [PowerSeries.coeff_subst' hb_subst G e]
    simp_rw [smul_eq_mul]
    refine finsum_eq_sum_of_support_subset _ fun d hd ↦ ?_
    rw [Finset.mem_coe, Finset.mem_range]
    by_contra hnd
    exact (Function.mem_support.mp hd) (by simp [hb_pow d e (by omega)])
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun e j ↦ PowerSeries.coeff e (G.subst b) * PowerSeries.coeff j Uk)]
  calc
    ∑ e ∈ Finset.range (n + 1), PowerSeries.coeff e (G.subst b) * PowerSeries.coeff (n - e) Uk
        = ∑ e ∈ Finset.range (n + 1),
            (∑ d ∈ Finset.range (n + 1), PowerSeries.coeff d G * PowerSeries.coeff e (b ^ d)) *
              PowerSeries.coeff (n - e) Uk :=
          Finset.sum_congr rfl fun e he ↦ by rw [hsubst_range e he]
    _ = ∑ d ∈ Finset.range (n + 1), PowerSeries.coeff d G *
          ∑ e ∈ Finset.range (n + 1),
            PowerSeries.coeff e (b ^ d) * PowerSeries.coeff (n - e) Uk := by
          simp_rw [Finset.sum_mul, Finset.mul_sum, mul_assoc]; exact Finset.sum_comm
    _ = ∑ d ∈ Finset.range (n + 1), PowerSeries.coeff d G * PowerSeries.coeff n (b ^ d * Uk) :=
          Finset.sum_congr rfl fun d _ ↦ by
            rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
              (fun e j ↦ PowerSeries.coeff e (b ^ d) * PowerSeries.coeff j Uk)]
    _ = ∑ d ∈ Finset.range (n + 1),
          PowerSeries.coeff d G * (a ^ (n - d) * (((n + (k - 1)).choose (n - d) : ℕ) : R)) := by
          refine Finset.sum_congr rfl fun d hd ↦ ?_
          have hdn : d ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hd)
          have hpow : U1 ^ d * Uk =
              PowerSeries.rescale a (PowerSeries.invOneSubPow R (d + k)).val := by
            simp only [U1, Uk, ← map_pow, ← map_mul]
            congr 1; rw [← Units.val_pow_eq_pow_val, ← Units.val_mul, invOneSubPow_one_pow_mul]
          have hmul : b ^ d * Uk = PowerSeries.X ^ d *
              PowerSeries.rescale a (PowerSeries.invOneSubPow R (d + k)).val := by
            rw [show b ^ d * Uk = PowerSeries.X ^ d * (U1 ^ d * Uk) by
              simp only [b, mul_pow, mul_assoc], hpow]
          rw [hmul, coeff_X_pow_mul_rescale_invOneSubPow,
            ite_eq_left_iff.mpr fun h ↦ absurd hdn h,
            ite_eq_right_iff.mpr fun h ↦ absurd h (by omega : d + k ≠ 0),
            show (d + k - 1 + (n - d)).choose (d + k - 1) = (n + (k - 1)).choose (n - d) by
              rw [Nat.choose_symm_add, show d + k - 1 + (n - d) = n + (k - 1) by omega]]

private lemma prod_univ_eq_prod_image_of_eq_one {q lam : ℕ} {M : Type*} [CommMonoid M]
    (alpha : Fin lam → Fin (q + 1)) (halpha : Function.Injective alpha)
    (f : Fin (q + 1) → M) (hf : ∀ j ∉ Finset.univ.image alpha, f j = 1) :
    ∏ j : Fin (q + 1), f j = ∏ i : Fin lam, f (alpha i) := by
  rw [← Finset.prod_subset (Finset.subset_univ (Finset.univ.image alpha))
    (fun j _ hj ↦ hf j hj)]
  exact Finset.prod_image fun i _ j _ h ↦ halpha h

private lemma stirlingSecond_mul_rescale_eq_hatCSeries (q k1 : ℕ) (hk1 : 1 ≤ k1)
    (α : Fin (q + 1)) :
    (PowerSeries.mk fun j ↦ (Nat.stirlingSecond (j + q + 1) (q + 1) : ℚ)) *
        PowerSeries.rescale ((α.1 : ℚ) + 1) (PowerSeries.invOneSubPow ℚ k1).val =
      hatCSeries q k1 α.1 := by
  obtain ⟨k0, rfl⟩ := Nat.exists_eq_add_of_le' hk1
  ext j
  rw [coeff_hatCSeries, hatC_pos_m j q (Nat.succ_pos k0) α.1, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun u v ↦
      PowerSeries.coeff u (PowerSeries.mk fun m ↦ (Nat.stirlingSecond (m + q + 1) (q + 1) : ℚ)) *
        PowerSeries.coeff v
          (PowerSeries.rescale ((α.1 : ℚ) + 1) (PowerSeries.invOneSubPow ℚ (k0 + 1)).val)),
    Nat.cast_sum]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  simp only [PowerSeries.coeff_rescale, PowerSeries.invOneSubPow_val_succ_eq_mk_add_choose,
    PowerSeries.coeff_mk, Nat.cast_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_one]
  rw [show (k0 + (j - u)).choose k0 = (j - u + (k0 + 1) - 1).choose (j - u) by
    rw [show j - u + (k0 + 1) - 1 = j - u + k0 by omega, add_comm k0 (j - u),
      Nat.choose_symm_add]]
  ring

private lemma coeff_hatCSeries_subst_mul_rescale_invOneSubPow {l n : ℕ} (q mTot k1 : ℕ)
    (α : Fin (q + 1)) (hl : l ≤ n) :
    (PowerSeries.coeff n
        (((hatCSeries q k1 α.1).map Polynomial.C).subst
          (PowerSeries.X * PowerSeries.rescale (Polynomial.X : Polynomial ℚ)
            (PowerSeries.invOneSubPow (Polynomial ℚ) 1).val) *
          PowerSeries.rescale (Polynomial.X : Polynomial ℚ)
            (PowerSeries.invOneSubPow (Polynomial ℚ) (mTot + q + 1)).val)).coeff l =
      ((n + q + mTot).choose l : ℚ) * (hatC (n - l) q k1 α.1 : ℚ) := by
  have hsubst_n := coeff_subst_X_mul_rescale_invOneSubPow (Polynomial.X : Polynomial ℚ)
    ((hatCSeries q k1 α.1).map Polynomial.C) (mTot + q + 1) n (by omega)
  rw [hsubst_n, Polynomial.finsetSum_coeff]
  have hterm : ∀ d ∈ Finset.range (n + 1),
      (PowerSeries.coeff d ((hatCSeries q k1 α.1).map Polynomial.C) *
          ((Polynomial.X : Polynomial ℚ) ^ (n - d) *
            (((n + (mTot + q + 1 - 1)).choose (n - d) : ℕ) : Polynomial ℚ))).coeff l =
        if n - d = l then (hatC d q k1 α.1 : ℚ) * ((n + q + mTot).choose (n - d) : ℚ)
        else 0 := fun d _ ↦ by
    simp only [PowerSeries.coeff_map, coeff_hatCSeries]
    have hrew : Polynomial.C (hatC d q k1 α.1 : ℚ) *
          ((Polynomial.X : Polynomial ℚ) ^ (n - d) *
            (((n + (mTot + q + 1 - 1)).choose (n - d) : ℕ) : Polynomial ℚ)) =
        Polynomial.C ((hatC d q k1 α.1 : ℚ) * ((n + q + mTot).choose (n - d) : ℚ)) *
          Polynomial.X ^ (n - d) := by
      rw [show n + (mTot + q + 1 - 1) = n + q + mTot by omega]
      simp only [← Polynomial.C_eq_natCast, Polynomial.C_mul]; ring
    rw [hrew, Polynomial.coeff_C_mul_X_pow]
    simp only [eq_comm]
  rw [Finset.sum_congr rfl hterm, Finset.sum_eq_single (n - l)]
  · have hsub : n - (n - l) = l := Nat.sub_sub_self hl
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hsub h, hsub, mul_comm]
  · intro d hd _
    have hdn : d ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hd)
    exact ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)
  · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.sub_le n l))) hnot

/-- Multiple rising-factorial identity: for `2 ≤ lam`, `l ≤ n`, injective
`alpha : Fin lam → Fin (q + 1)`, and `m : Fin lam → ℕ` with `∀ i, 1 ≤ m i`, expresses
$\bar{c}_l(n, q; \prod_{i=1}^\lambda \alpha_i^{(m_i)})$ as the cyclic sum over shifts
$s \in \mathrm{Fin}\,\lambda$. -/
theorem cBar_multi_eq {l n q lam : ℕ} (hlam : 2 ≤ lam) (hl : l ≤ n)
    (alpha : Fin lam → Fin (q + 1)) (halpha : Function.Injective alpha)
    (m : Fin lam → ℕ) (hm : ∀ i, 1 ≤ m i) :
    ((cBar l n q (risingFactorialWeight q lam alpha m) : ℕ) : ℚ) =
      ∑ s : Fin lam,
        ∑ k1 ∈ Finset.Icc 1 (m s),
          ∑ kRest ∈ (Finset.Nat.antidiagonalTuple (lam - 1) ((∑ j : Fin lam, m j) - k1)).filter
              (fun kRest ↦ ∀ i : Fin (lam - 1),
                m (s + i.succ.cast (Nat.sub_add_cancel (by omega))) ≤ kRest i),
            (cBar l n q (fun nVec ↦ (1 + nVec (alpha s)).ascFactorial k1) : ℚ) *
              (rRatio l n q (∑ j : Fin lam, m j) k1 / (k1.factorial : ℚ)) *
              (∏ i : Fin lam, ((m i).factorial : ℚ)) *
              (∏ i : Fin (lam - 1),
                (((kRest i - 1).choose
                  (kRest i - m (s + i.succ.cast (Nat.sub_add_cancel (by omega)))) : ℕ) : ℚ)) *
              (((-1 : ℚ) ^ ((∑ j : Fin lam, m j) - m s) *
                  ((1 + (alpha s).1 : ℚ) ^ ((∑ j : Fin lam, m j) - m s)) *
                  ∏ i : Fin (lam - 1),
                    ((1 + (alpha (s + i.succ.cast (Nat.sub_add_cancel (by omega)))).1 : ℚ) ^
                      (kRest i - m (s + i.succ.cast (Nat.sub_add_cancel (by omega)))))) /
                ∏ i : Fin (lam - 1),
                  (((alpha (s + i.succ.cast (Nat.sub_add_cancel (by omega)))).1 : ℚ) -
                    ((alpha s).1 : ℚ)) ^ kRest i) := by
  let M : Fin (q + 1) → ℕ := fun j ↦ ∑ i : Fin lam, if alpha i = j then m i else 0
  have hM_alpha : ∀ i : Fin lam, M (alpha i) = m i := fun i ↦ by
    dsimp [M]
    rw [Finset.sum_eq_single i (fun j _ hji ↦ by simp [halpha.ne hji])
      (fun h ↦ absurd (Finset.mem_univ i) h), ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
  have hM_not : ∀ j ∉ Finset.univ.image alpha, M j = 0 := fun j hj ↦ Finset.sum_eq_zero fun i _ ↦
    by simp [show alpha i ≠ j from fun h ↦ hj (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, h⟩)]
  have hcast_lhs :
      ((cBar l n q (risingFactorialWeight q lam alpha m) : ℕ) : ℚ) =
        cBar l n q (fun nVec ↦ ∏ j : Fin (q + 1), ((1 + nVec j).ascFactorial (M j) : ℚ)) := by
    simp only [cBar_def, Nat.cast_sum, Nat.cast_mul, risingFactorialWeight_def, Nat.cast_prod]
    refine Finset.sum_congr rfl fun nVec _ ↦ ?_
    congr 1; symm
    calc
      ∏ j : Fin (q + 1), ((1 + nVec j).ascFactorial (M j) : ℚ)
          = ∏ i : Fin lam, ((1 + nVec (alpha i)).ascFactorial (M (alpha i)) : ℚ) :=
            prod_univ_eq_prod_image_of_eq_one alpha halpha _ fun j hj ↦ by
              rw [hM_not j hj, Nat.ascFactorial_zero, Nat.cast_one]
      _ = ∏ i : Fin lam, ((1 + nVec (alpha i)).ascFactorial (m i) : ℚ) :=
            Finset.prod_congr rfl fun i _ ↦ by rw [hM_alpha i]
  have hM_fac : ∏ j : Fin (q + 1), (M j).factorial = ∏ i : Fin lam, (m i).factorial := by
    rw [prod_univ_eq_prod_image_of_eq_one alpha halpha (fun j ↦ (M j).factorial)
      fun j hj ↦ by rw [hM_not j hj, Nat.factorial_zero]]
    exact Finset.prod_congr rfl fun i _ ↦ by rw [hM_alpha i]
  let mTot : ℕ := ∑ i : Fin lam, m i
  let Y : Polynomial ℚ := Polynomial.X
  let U1 : PowerSeries (Polynomial ℚ) :=
    PowerSeries.rescale Y (PowerSeries.invOneSubPow (Polynomial ℚ) 1).val
  let Uk : PowerSeries (Polynomial ℚ) :=
    PowerSeries.rescale Y (PowerSeries.invOneSubPow (Polynomial ℚ) (mTot + q + 1)).val
  let t : PowerSeries (Polynomial ℚ) := PowerSeries.X * U1
  have htsub : PowerSeries.HasSubst t := PowerSeries.HasSubst.of_constantCoeff_zero' (by simp [t])
  have hU1 : U1 * (1 - PowerSeries.C Y * PowerSeries.X) = 1 := by
    simpa [U1] using rescale_invOneSubPow_mul_one_sub_pow Y 1
  have hUk : Uk * (1 - PowerSeries.C Y * PowerSeries.X) ^ (mTot + q + 1) = 1 :=
    rescale_invOneSubPow_mul_one_sub_pow Y (mTot + q + 1)
  have hlin : ∀ c : ℚ,
      (1 - PowerSeries.C (Polynomial.C c) * t) * (1 - PowerSeries.C Y * PowerSeries.X) =
        1 - PowerSeries.C (Polynomial.C c + Y) * PowerSeries.X := fun c ↦ by
    calc
      (1 - PowerSeries.C (Polynomial.C c) * t) * (1 - PowerSeries.C Y * PowerSeries.X)
          = (1 - PowerSeries.C Y * PowerSeries.X) -
              PowerSeries.C (Polynomial.C c) *
                (PowerSeries.X * (U1 * (1 - PowerSeries.C Y * PowerSeries.X))) := by
            simp only [t]; ring
      _ = 1 - PowerSeries.C (Polynomial.C c + Y) * PowerSeries.X := by
            rw [hU1, mul_one, map_add]; ring
  let a : Fin lam → ℚ := fun i ↦ ((alpha i).1 : ℚ) + 1
  have ha : Function.Injective a := fun i j hij ↦
    halpha (Fin.ext (Nat.cast_injective (add_right_cancel hij)))
  have ha0 : ∀ i : Fin lam, a i ≠ 0 := fun i ↦ by positivity
  let S_stirl : PowerSeries ℚ :=
    PowerSeries.mk fun j ↦ (Nat.stirlingSecond (j + q + 1) (q + 1) : ℚ)
  let A_prod : PowerSeries ℚ :=
    ∏ i : Fin lam, PowerSeries.rescale (a i) (PowerSeries.invOneSubPow ℚ (m i)).val
  let F_q : PowerSeries ℚ := S_stirl * A_prod
  have hFq_inv :
      F_q * ((∏ i : Fin lam, (1 - PowerSeries.C (a i) * PowerSeries.X) ^ m i) *
        ∏ j : Fin (q + 1), (1 - PowerSeries.C ((j.1 : ℚ) + 1) * PowerSeries.X)) = 1 := by
    have hS :
        S_stirl * ∏ j : Fin (q + 1), (1 - PowerSeries.C ((j.1 : ℚ) + 1) * PowerSeries.X) =
          1 := by
      simpa [S_stirl] using stirlingSecond_prod_one_sub_eq_one q
    have hA : A_prod * ∏ i : Fin lam, (1 - PowerSeries.C (a i) * PowerSeries.X) ^ m i = 1 := by
      dsimp [A_prod]; rw [mul_comm]; exact prod_one_sub_mul_one_sub_eq_one Finset.univ a m
    calc
      (S_stirl * A_prod) * ((∏ i : Fin lam, (1 - PowerSeries.C (a i) * PowerSeries.X) ^ m i) *
          ∏ j : Fin (q + 1), (1 - PowerSeries.C ((j.1 : ℚ) + 1) * PowerSeries.X))
          = (S_stirl * ∏ j : Fin (q + 1), (1 - PowerSeries.C ((j.1 : ℚ) + 1) * PowerSeries.X)) *
              (A_prod * ∏ i : Fin lam, (1 - PowerSeries.C (a i) * PowerSeries.X) ^ m i) := by ring
      _ = 1 := by rw [hS, hA, mul_one]
  have hF_poly_inv :
      (F_q.map Polynomial.C).subst t *
        ((∏ i : Fin lam, (1 - PowerSeries.C (Polynomial.C (a i)) * t) ^ m i) *
          ∏ j : Fin (q + 1), (1 - PowerSeries.C (Polynomial.C ((j.1 : ℚ) + 1)) * t)) = 1 := by
    have hmap := congrArg (PowerSeries.map Polynomial.C) hFq_inv
    simp only [map_mul, map_pow, map_sub, map_one, map_prod, PowerSeries.map_C,
      PowerSeries.map_X] at hmap
    have hsubst := congrArg (PowerSeries.substAlgHom htsub) hmap
    simp only [map_mul, map_pow, map_sub, map_one, map_prod, PowerSeries.coe_substAlgHom,
      PowerSeries.substAlgHom_X, PowerSeries.subst_C] at hsubst
    exact hsubst
  let facC : Polynomial ℚ := ((∏ i : Fin lam, (m i).factorial : ℕ) : Polynomial ℚ)
  let Φ : PowerSeries (Polynomial ℚ) := PowerSeries.C facC * ((F_q.map Polynomial.C).subst t * Uk)
  have hΦ_eq :
      Φ * ∏ j : Fin (q + 1),
          (1 - PowerSeries.C ((j.1 + 1 : Polynomial ℚ) + Y) * PowerSeries.X) ^ (M j + 1) =
        PowerSeries.C ((∏ j : Fin (q + 1), (M j).factorial : ℕ) : Polynomial ℚ) := by
    have hD_split :
        ∏ j : Fin (q + 1),
            (1 - PowerSeries.C ((j.1 + 1 : Polynomial ℚ) + Y) * PowerSeries.X) ^ (M j + 1) =
          (∏ i : Fin lam, (1 - PowerSeries.C (Polynomial.C (a i) + Y) * PowerSeries.X) ^ m i) *
            ∏ j : Fin (q + 1),
              (1 - PowerSeries.C (Polynomial.C ((j.1 : ℚ) + 1) + Y) * PowerSeries.X) := by
      simp_rw [pow_succ, Finset.prod_mul_distrib]
      congr 1
      · rw [prod_univ_eq_prod_image_of_eq_one alpha halpha
          (fun j ↦ (1 - PowerSeries.C ((j.1 + 1 : Polynomial ℚ) + Y) * PowerSeries.X) ^ M j)
          fun j hj ↦ by rw [hM_not j hj, pow_zero]]
        exact Finset.prod_congr rfl fun i _ ↦ by
          rw [hM_alpha i]; simp [a, Polynomial.C_add, Polynomial.C_1]
      · exact Finset.prod_congr rfl fun j _ ↦ by simp [Polynomial.C_add, Polynomial.C_1]
    have hprod_lin :
        (∏ i : Fin lam, (1 - PowerSeries.C (Polynomial.C (a i) + Y) * PowerSeries.X) ^ m i) *
            ∏ j : Fin (q + 1),
              (1 - PowerSeries.C (Polynomial.C ((j.1 : ℚ) + 1) + Y) * PowerSeries.X) =
          ((∏ i : Fin lam, (1 - PowerSeries.C (Polynomial.C (a i)) * t) ^ m i) *
              ∏ j : Fin (q + 1), (1 - PowerSeries.C (Polynomial.C ((j.1 : ℚ) + 1)) * t)) *
            (1 - PowerSeries.C Y * PowerSeries.X) ^ (mTot + q + 1) := by
      simp_rw [← hlin, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
        Finset.prod_const, Finset.card_fin]
      rw [pow_add, add_assoc]
      ring
    have hΦ_unfold : Φ = PowerSeries.C facC * ((F_q.map Polynomial.C).subst t * Uk) := rfl
    rw [hD_split, hprod_lin, hΦ_unfold]
    calc
      PowerSeries.C facC * ((F_q.map Polynomial.C).subst t * Uk) *
          (((∏ i : Fin lam, (1 - PowerSeries.C (Polynomial.C (a i)) * t) ^ m i) *
              ∏ j : Fin (q + 1), (1 - PowerSeries.C (Polynomial.C ((j.1 : ℚ) + 1)) * t)) *
            (1 - PowerSeries.C Y * PowerSeries.X) ^ (mTot + q + 1))
          = PowerSeries.C facC * (((F_q.map Polynomial.C).subst t *
              ((∏ i : Fin lam, (1 - PowerSeries.C (Polynomial.C (a i)) * t) ^ m i) *
                ∏ j : Fin (q + 1), (1 - PowerSeries.C (Polynomial.C ((j.1 : ℚ) + 1)) * t))) *
              (Uk * (1 - PowerSeries.C Y * PowerSeries.X) ^ (mTot + q + 1))) := by ring
      _ = PowerSeries.C ((∏ j : Fin (q + 1), (M j).factorial : ℕ) : Polynomial ℚ) := by
            rw [hF_poly_inv, hUk, mul_one, mul_one, hM_fac]
  rw [hcast_lhs, cBar_risingWeight_eq_coeff_of_mul_eq l n q M hΦ_eq]
  have hpf := prod_rescale_invOneSubPow_eq_cyclic_sum (by omega : 1 ≤ lam) a ha ha0 m hm
  let coeffC : Fin lam → ℕ → ℚ := fun s k1 ↦
    ∑ kRest ∈ (Finset.Nat.antidiagonalTuple (lam - 1) (mTot - k1)).filter
        (fun kRest ↦ ∀ i : Fin (lam - 1),
          m (s + i.succ.cast (Nat.sub_add_cancel (by omega))) ≤ kRest i),
      (∏ i : Fin (lam - 1),
          (((kRest i - 1).choose
            (kRest i - m (s + i.succ.cast (Nat.sub_add_cancel (by omega)))) : ℕ) : ℚ)) *
        ((-1 : ℚ) ^ (mTot - m s) * a s ^ (mTot - m s) *
          ∏ i : Fin (lam - 1),
            a (s + i.succ.cast (Nat.sub_add_cancel (by omega))) ^
              (kRest i - m (s + i.succ.cast (Nat.sub_add_cancel (by omega))))) /
        ∏ i : Fin (lam - 1),
          (a (s + i.succ.cast (Nat.sub_add_cancel (by omega))) - a s) ^ kRest i
  have hFq_expand :
      F_q = ∑ s : Fin lam, ∑ k1 ∈ Finset.Icc 1 (m s),
        PowerSeries.C (coeffC s k1) * hatCSeries q k1 (alpha s).1 := by
    dsimp [F_q, A_prod]
    rw [hpf, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k1 hk1 ↦ ?_
    have hhat := stirlingSecond_mul_rescale_eq_hatCSeries q k1 (Finset.mem_Icc.mp hk1).1 (alpha s)
    dsimp only [a] at hhat ⊢
    rw [← hhat]
    change S_stirl * (PowerSeries.C (coeffC s k1) * _) = PowerSeries.C (coeffC s k1) * (S_stirl * _)
    ring
  have hΦ_expand :
      Φ = ∑ s : Fin lam, ∑ k1 ∈ Finset.Icc 1 (m s),
        PowerSeries.C (Polynomial.C ((∏ i : Fin lam, ((m i).factorial : ℚ)) * coeffC s k1)) *
          (((hatCSeries q k1 (alpha s).1).map Polynomial.C).subst t * Uk) := by
    have hsubst_Fq := congrArg (PowerSeries.substAlgHom htsub)
      (congrArg (PowerSeries.map Polynomial.C) hFq_expand)
    simp only [map_sum, map_mul, PowerSeries.map_C, PowerSeries.coe_substAlgHom,
      PowerSeries.subst_C] at hsubst_Fq
    dsimp [Φ]
    rw [hsubst_Fq, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k1 _ ↦ ?_
    have hfacC : facC = Polynomial.C (∏ i : Fin lam, ((m i).factorial : ℚ)) := by
      dsimp [facC]; rw [← Polynomial.C_eq_natCast, Nat.cast_prod]
    rw [hfacC, ← mul_assoc,
      show (MvPowerSeries.C (Polynomial.C (coeffC s k1)) : PowerSeries (Polynomial ℚ)) =
        PowerSeries.C (Polynomial.C (coeffC s k1)) from rfl,
      ← mul_assoc, ← map_mul, ← Polynomial.C_mul, mul_assoc]
  rw [hΦ_expand, map_sum, Polynomial.finsetSum_coeff]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [map_sum, Polynomial.finsetSum_coeff]
  refine Finset.sum_congr rfl fun k1 _ ↦ ?_
  have hsingle_coeff :
      (PowerSeries.coeff n
          (((hatCSeries q k1 (alpha s).1).map Polynomial.C).subst t * Uk)).coeff l =
        ((n + q + mTot).choose l : ℚ) * (hatC (n - l) q k1 (alpha s).1 : ℚ) := by
    simpa [t, U1, Uk, Y] using
      coeff_hatCSeries_subst_mul_rescale_invOneSubPow q mTot k1 (alpha s) hl
  rw [PowerSeries.coeff_C_mul, Polynomial.coeff_C_mul, hsingle_coeff,
    ← cBar_single_mul_rRatio_eq q mTot k1 (alpha s) hl]
  dsimp [coeffC, a, mTot]
  simp_rw [show ∀ i : Fin (lam - 1),
      ((alpha (s + i.succ.cast (Nat.sub_add_cancel (by omega)))).1 : ℚ) + 1 -
          (((alpha s).1 : ℚ) + 1) =
        ((alpha (s + i.succ.cast (Nat.sub_add_cancel (by omega)))).1 : ℚ) -
          ((alpha s).1 : ℚ) by intro i; ring,
    show ∀ i : Fin (lam - 1),
      ((alpha (s + i.succ.cast (Nat.sub_add_cancel (by omega)))).1 : ℚ) + 1 =
        1 + ((alpha (s + i.succ.cast (Nat.sub_add_cancel (by omega)))).1 : ℚ) by intro i; ring,
    show ((alpha s).1 : ℚ) + 1 = 1 + ((alpha s).1 : ℚ) from add_comm _ _]
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun kRest _ ↦ ?_
  ring

/-- Nested `Finset.Icc` sum form of `cBar_multi_eq`. -/
theorem cBar_multi_eq_nested_sum {l n q lam : ℕ} (hlam : 2 ≤ lam) (hl : l ≤ n)
    (alpha : Fin lam → Fin (q + 1)) (halpha : Function.Injective alpha)
    (m : Fin lam → ℕ) (hm : ∀ i, 1 ≤ m i) :
    ((cBar l n q (risingFactorialWeight q lam alpha m) : ℕ) : ℚ) =
      ∑ s : Fin lam,
        ∑ k1 ∈ Finset.Icc 1 (m s),
          ∑ kRest ∈ Fintype.piFinset (fun i : Fin (lam - 1) ↦
              Finset.Icc (m (s + i.succ.cast (Nat.sub_add_cancel (by omega))))
                ((∑ j : Fin lam, m j) - k1)),
            if ∑ i : Fin (lam - 1), kRest i = (∑ j : Fin lam, m j) - k1 then
              (cBar l n q (fun nVec ↦ (1 + nVec (alpha s)).ascFactorial k1) : ℚ) *
                (rRatio l n q (∑ j : Fin lam, m j) k1 / (k1.factorial : ℚ)) *
                (∏ i : Fin lam, ((m i).factorial : ℚ)) *
                (∏ i : Fin (lam - 1),
                  (((kRest i - 1).choose
                    (kRest i - m (s + i.succ.cast (Nat.sub_add_cancel (by omega)))) : ℕ) : ℚ)) *
                (((-1 : ℚ) ^ ((∑ j : Fin lam, m j) - m s) *
                    ((1 + (alpha s).1 : ℚ) ^ ((∑ j : Fin lam, m j) - m s)) *
                    ∏ i : Fin (lam - 1),
                      ((1 + (alpha (s + i.succ.cast (Nat.sub_add_cancel (by omega)))).1 : ℚ) ^
                        (kRest i - m (s + i.succ.cast (Nat.sub_add_cancel (by omega)))))) /
                  ∏ i : Fin (lam - 1),
                    (((alpha (s + i.succ.cast (Nat.sub_add_cancel (by omega)))).1 : ℚ) -
                      ((alpha s).1 : ℚ)) ^ kRest i)
            else 0 := by
  rw [cBar_multi_eq hlam hl alpha halpha m hm]
  refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun k1 _ ↦ ?_
  rw [← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext kRest
  simp only [Finset.mem_filter, Finset.Nat.mem_antidiagonalTuple, Fintype.mem_piFinset,
    Finset.mem_Icc]
  constructor
  · rintro ⟨hsum, hge⟩
    refine ⟨fun i ↦ ⟨hge i, ?_⟩, hsum⟩
    have hle : kRest i ≤ ∑ j : Fin (lam - 1), kRest j :=
      Finset.single_le_sum (fun j _ ↦ Nat.zero_le (kRest j)) (Finset.mem_univ i)
    omega
  · rintro ⟨hmem, hsum⟩
    exact ⟨hsum, fun i ↦ (hmem i).1⟩

end MultiRisingFactorial

/-! ### Explicit `λ = 2` specialization and `λ = 1` reduction -/

section TwoAndReduceOne

private lemma prod_fin_two_sub_one {M : Type*} [CommMonoid M] (f : Fin (2 - 1) → M) :
    (∏ i : Fin (2 - 1), f i) = f ⟨0, by decide⟩ :=
  Fin.prod_univ_one f

/-- Explicit $\lambda = 2$ specialization of `cBar_multi_eq` for distinct parameters
$\alpha_1 \neq \alpha_2$ and positive multiplicities $m_1, m_2 \ge 1$. -/
theorem cBar_two_eq {l n q : ℕ} (hl : l ≤ n) {α₁ α₂ : Fin (q + 1)} (hα : α₁ ≠ α₂)
    {m₁ m₂ : ℕ} (hm₁ : 1 ≤ m₁) (hm₂ : 1 ≤ m₂) :
    (cBar l n q
        (fun nVec ↦ (1 + nVec α₁).ascFactorial m₁ * (1 + nVec α₂).ascFactorial m₂) : ℚ) =
      (∑ k₁ ∈ Finset.Icc 1 m₁,
        (cBar l n q (fun nVec ↦ (1 + nVec α₁).ascFactorial k₁) : ℚ) *
          rRatio l n q (m₁ + m₂) k₁ *
          (((m₁.factorial : ℚ) * (m₂.factorial : ℚ)) / (k₁.factorial : ℚ)) *
          (((m₁ + m₂ - k₁ - 1).choose (m₁ + m₂ - k₁ - m₂) : ℕ) : ℚ) *
          (((-1 : ℚ) ^ m₂ * (1 + (α₁.1 : ℚ)) ^ m₂ *
              (1 + (α₂.1 : ℚ)) ^ (m₁ + m₂ - k₁ - m₂)) /
            ((α₂.1 : ℚ) - (α₁.1 : ℚ)) ^ (m₁ + m₂ - k₁))) +
      (∑ k₂ ∈ Finset.Icc 1 m₂,
        (cBar l n q (fun nVec ↦ (1 + nVec α₂).ascFactorial k₂) : ℚ) *
          rRatio l n q (m₁ + m₂) k₂ *
          (((m₁.factorial : ℚ) * (m₂.factorial : ℚ)) / (k₂.factorial : ℚ)) *
          (((m₁ + m₂ - k₂ - 1).choose (m₁ + m₂ - k₂ - m₁) : ℕ) : ℚ) *
          (((-1 : ℚ) ^ m₁ * (1 + (α₂.1 : ℚ)) ^ m₁ *
              (1 + (α₁.1 : ℚ)) ^ (m₁ + m₂ - k₂ - m₁)) /
            ((α₁.1 : ℚ) - (α₂.1 : ℚ)) ^ (m₁ + m₂ - k₂))) := by
  let alpha : Fin 2 → Fin (q + 1) := ![α₁, α₂]
  let m : Fin 2 → ℕ := ![m₁, m₂]
  have halpha : Function.Injective alpha := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all [alpha]
  have hm : ∀ i : Fin 2, 1 ≤ m i := fun i ↦ by fin_cases i <;> assumption
  have hcast :
      (cBar l n q
          (fun nVec ↦ (1 + nVec α₁).ascFactorial m₁ * (1 + nVec α₂).ascFactorial m₂) : ℚ) =
        ((cBar l n q (risingFactorialWeight q 2 alpha m) : ℕ) : ℚ) := by
    simp [cBar_def, risingFactorialWeight_def, Fin.prod_univ_two, alpha, m]
  have hmulti := cBar_multi_eq (l := l) (n := n) (q := q) (lam := 2) (by decide) hl alpha halpha
    m hm
  rw [hcast, hmulti, Fin.sum_univ_two]
  have hmTot : ∑ j : Fin 2, m j = m₁ + m₂ := by simp [m, Fin.sum_univ_two]
  have hmFac : ∏ i : Fin 2, ((m i).factorial : ℚ) = (m₁.factorial : ℚ) * (m₂.factorial : ℚ) := by
    simp [m, Fin.prod_univ_two]
  have hvec : ∀ (x : ℕ) (h0 : 0 < 2 - 1), (![x] : Fin (2 - 1) → ℕ) ⟨0, h0⟩ = x := fun _ _ ↦ rfl
  congr 1
  · refine Finset.sum_congr rfl fun k₁ hk₁ ↦ ?_
    have hk₁_le : k₁ ≤ m₁ := (Finset.mem_Icc.mp hk₁).2
    have hfilt :
        ((Finset.Nat.antidiagonalTuple 1 ((∑ j : Fin 2, m j) - k₁)).filter
            (fun kRest ↦ ∀ i : Fin 1,
              m (0 + i.succ.cast (Nat.sub_add_cancel (by decide : 1 ≤ 2))) ≤ kRest i)) =
          {![m₁ + m₂ - k₁]} := by
      rw [hmTot, Finset.Nat.antidiagonalTuple_one]
      ext kRest
      simp only [Finset.mem_filter, Finset.mem_singleton]
      exact ⟨fun ⟨hk, _⟩ ↦ hk, fun h ↦ by
        subst h
        refine ⟨rfl, fun i ↦ ?_⟩
        fin_cases i
        change m (0 + (0 : Fin 1).succ.cast (Nat.sub_add_cancel (by decide : 1 ≤ 2))) ≤
          m₁ + m₂ - k₁
        simp only [zero_add, Fin.isValue]
        change m₂ ≤ m₁ + m₂ - k₁
        omega⟩
    rw [hfilt, Finset.sum_singleton]
    have hs0 : ∀ {k : Fin (2 - 1)} {h2 : 2 - 1 + 1 = 2},
        (0 : Fin 2) + k.succ.cast h2 = 1 := fun {k} _ ↦ by
      have hk : k.1 = 0 := Nat.lt_one_iff.mp k.isLt
      apply Fin.ext
      simp only [Fin.val_add, Fin.val_zero, Fin.val_cast, Fin.val_succ, hk, Fin.val_one]
    rw [hmTot, hmFac]
    simp only [prod_fin_two_sub_one, hvec, hs0, alpha, m, Matrix.cons_val_zero,
      Matrix.cons_val_one, Nat.add_sub_cancel_left]
    ring
  · refine Finset.sum_congr rfl fun k₂ hk₂ ↦ ?_
    have hk₂_le : k₂ ≤ m₂ := (Finset.mem_Icc.mp hk₂).2
    have hfilt :
        ((Finset.Nat.antidiagonalTuple 1 ((∑ j : Fin 2, m j) - k₂)).filter
            (fun kRest ↦ ∀ i : Fin 1,
              m (1 + i.succ.cast (Nat.sub_add_cancel (by decide : 1 ≤ 2))) ≤ kRest i)) =
          {![m₁ + m₂ - k₂]} := by
      rw [hmTot, Finset.Nat.antidiagonalTuple_one]
      ext kRest
      simp only [Finset.mem_filter, Finset.mem_singleton]
      exact ⟨fun ⟨hk, _⟩ ↦ hk, fun h ↦ by
        subst h
        refine ⟨rfl, fun i ↦ ?_⟩
        fin_cases i
        change m (1 + (0 : Fin 1).succ.cast (Nat.sub_add_cancel (by decide : 1 ≤ 2))) ≤
          m₁ + m₂ - k₂
        change m (1 + 1 : Fin 2) ≤ m₁ + m₂ - k₂
        have h11 : (1 + 1 : Fin 2) = 0 := by decide
        rw [h11]
        change m₁ ≤ m₁ + m₂ - k₂
        omega⟩
    rw [hfilt, Finset.sum_singleton]
    have hs1 : ∀ {k : Fin (2 - 1)} {h2 : 2 - 1 + 1 = 2},
        (1 : Fin 2) + k.succ.cast h2 = 0 := fun {k} _ ↦ by
      have hk : k.1 = 0 := Nat.lt_one_iff.mp k.isLt
      apply Fin.ext
      simp only [Fin.val_add, Fin.val_one, Fin.val_cast, Fin.val_succ, hk, Fin.val_zero]
    rw [hmTot, hmFac]
    simp only [prod_fin_two_sub_one, hvec, hs1, alpha, m, Matrix.cons_val_zero,
      Matrix.cons_val_one, Nat.add_sub_cancel]
    ring

/-- Exact $\lambda = 1$ reduction (`strid.tex:680-682`) identifying the sum in `cBar_multi_eq` with
the single rising-factorial term `cBar l n q (fun nVec ↦ (1 + nVec α₀).ascFactorial m₀)`. -/
theorem cBar_multi_reduce_one {l n q lam : ℕ} (hlam : lam = 1) (hl : l ≤ n)
    {m₀ : ℕ} (hm₀ : 1 ≤ m₀) (α₀ : Fin (q + 1)) (alpha : Fin lam → Fin (q + 1))
    (halpha0 : alpha ⟨0, hlam.ge⟩ = α₀) (m : Fin lam → ℕ)
    (hm0_eq : m ⟨0, hlam.ge⟩ = m₀) :
    (∑ s : Fin lam,
      ∑ k1 ∈ Finset.Icc 1 (m s),
        ∑ kRest ∈ (Finset.Nat.antidiagonalTuple (lam - 1) ((∑ j : Fin lam, m j) - k1)).filter
            (fun kRest ↦ ∀ i : Fin (lam - 1),
              m (s + i.succ.cast (Nat.sub_add_cancel hlam.ge)) ≤ kRest i),
          (cBar l n q (fun nVec ↦ (1 + nVec (alpha s)).ascFactorial k1) : ℚ) *
            (rRatio l n q (∑ j : Fin lam, m j) k1 / (k1.factorial : ℚ)) *
            (∏ i : Fin lam, ((m i).factorial : ℚ)) *
            (∏ i : Fin (lam - 1),
              (((kRest i - 1).choose
                (kRest i - m (s + i.succ.cast (Nat.sub_add_cancel hlam.ge))) : ℕ) : ℚ)) *
            (((-1 : ℚ) ^ ((∑ j : Fin lam, m j) - m s) *
                ((1 + (alpha s).1 : ℚ) ^ ((∑ j : Fin lam, m j) - m s)) *
                ∏ i : Fin (lam - 1),
                  ((1 + (alpha (s + i.succ.cast (Nat.sub_add_cancel hlam.ge))).1 : ℚ) ^
                    (kRest i - m (s + i.succ.cast (Nat.sub_add_cancel hlam.ge))))) /
              ∏ i : Fin (lam - 1),
                (((alpha (s + i.succ.cast (Nat.sub_add_cancel hlam.ge))).1 : ℚ) -
                  ((alpha s).1 : ℚ)) ^ kRest i)) =
      (cBar l n q (fun nVec ↦ (1 + nVec α₀).ascFactorial m₀) : ℚ) := by
  subst hlam
  have hm0' : m 0 = m₀ := hm0_eq
  have halpha0' : alpha 0 = α₀ := halpha0
  have hsum_m : (∑ j : Fin 1, m j) = m₀ := by simp [hm0']
  have hprod_m : (∏ i : Fin 1, ((m i).factorial : ℚ)) = (m₀.factorial : ℚ) := by simp [hm0']
  have : IsEmpty (Fin (1 - 1)) := ⟨fun i ↦ Fin.elim0 i⟩
  rw [Fin.sum_univ_one, hsum_m, hprod_m, hm0', halpha0', Finset.sum_eq_single m₀]
  · have hfilt0 :
        ((Finset.Nat.antidiagonalTuple (1 - 1) (m₀ - m₀)).filter
            (fun kRest ↦ ∀ i : Fin (1 - 1),
              m ((0 : Fin 1) + i.succ.cast (Nat.sub_add_cancel le_rfl)) ≤ kRest i)) =
          {fun i ↦ isEmptyElim i} := by
      rw [Nat.sub_self m₀]
      ext kRest
      simp only [Finset.mem_filter, Finset.Nat.mem_antidiagonalTuple, Finset.mem_singleton]
      exact ⟨fun _ ↦ funext fun i ↦ isEmptyElim i,
        fun h ↦ h ▸ ⟨Finset.sum_eq_zero fun i _ ↦ isEmptyElim i, fun i ↦ isEmptyElim i⟩⟩
    rw [hfilt0, Finset.sum_singleton]
    simp only [Nat.sub_self m₀, pow_zero, Fintype.prod_empty, mul_one, div_one]
    rw [rRatio_self q m₀ hl, one_div]
    have hm0_fac : (m₀.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m₀)
    field_simp [hm0_fac]
  · intro k1 hk1 hne
    have hk1_le : k1 ≤ m₀ := (Finset.mem_Icc.mp hk1).2
    have hempty : Finset.Nat.antidiagonalTuple (1 - 1) (m₀ - k1) = ∅ := by
      refine Finset.eq_empty_iff_forall_notMem.mpr fun kRest hk ↦ ?_
      rw [Finset.Nat.mem_antidiagonalTuple] at hk
      have hsum0 : (∑ i : Fin (1 - 1), kRest i) = 0 :=
        Finset.sum_eq_zero fun i _ ↦ isEmptyElim i
      omega
    rw [hempty, Finset.filter_empty, Finset.sum_empty]
  · intro hnot
    exact absurd (Finset.mem_Icc.mpr ⟨hm₀, le_rfl⟩) hnot

/-- `Ring.choose` form of the $\lambda = 1$ reduction using the convention $\binom{-1}{0} = 1$,
valid for any `lam ≥ 1` with `m_i = 0` and `alpha i ≠ α₀` for `i ≠ 0`, giving the closed form
in terms of `hatC`. -/
theorem cBar_multi_reduce_one_ring_choose {l n q lam : ℕ} (hlam : 1 ≤ lam) (hl : l ≤ n)
    {m₀ : ℕ} (hm₀ : 1 ≤ m₀) (α₀ : Fin (q + 1)) (alpha : Fin lam → Fin (q + 1))
    (halpha0 : alpha ⟨0, hlam⟩ = α₀)
    (halpha_ne : ∀ i : Fin lam, i.1 ≠ 0 → alpha i ≠ α₀)
    (m : Fin lam → ℕ) (hm0_eq : m ⟨0, hlam⟩ = m₀)
    (hm_rest : ∀ i : Fin lam, i.1 ≠ 0 → m i = 0) :
    (∑ s : Fin lam,
      ∑ k1 ∈ Finset.Icc 1 (m s),
        ∑ kRest ∈ (Finset.Nat.antidiagonalTuple (lam - 1) ((∑ j : Fin lam, m j) - k1)).filter
            (fun kRest ↦ ∀ i : Fin (lam - 1),
              m (s + i.succ.cast (Nat.sub_add_cancel hlam)) ≤ kRest i),
          (cBar l n q (fun nVec ↦ (1 + nVec (alpha s)).ascFactorial k1) : ℚ) *
            (rRatio l n q (∑ j : Fin lam, m j) k1 / (k1.factorial : ℚ)) *
            (∏ i : Fin lam, ((m i).factorial : ℚ)) *
            (∏ i : Fin (lam - 1),
              ((Ring.choose ((kRest i : ℤ) - 1)
                (kRest i - m (s + i.succ.cast (Nat.sub_add_cancel hlam))) : ℤ) : ℚ)) *
            (((-1 : ℚ) ^ ((∑ j : Fin lam, m j) - m s) *
                ((1 + (alpha s).1 : ℚ) ^ ((∑ j : Fin lam, m j) - m s)) *
                ∏ i : Fin (lam - 1),
                  ((1 + (alpha (s + i.succ.cast (Nat.sub_add_cancel hlam))).1 : ℚ) ^
                    (kRest i - m (s + i.succ.cast (Nat.sub_add_cancel hlam))))) /
              ∏ i : Fin (lam - 1),
                (((alpha (s + i.succ.cast (Nat.sub_add_cancel hlam))).1 : ℚ) -
                  ((alpha s).1 : ℚ)) ^ kRest i)) =
      ((m₀.factorial * (n + q + m₀).choose l * hatC (n - l) q m₀ α₀.1 : ℕ) : ℚ) := by
  have hsingle :
      (cBar l n q (fun nVec ↦ ((1 + nVec α₀).ascFactorial m₀ : ℚ))) =
        ((m₀.factorial * (n + q + m₀).choose l * hatC (n - l) q m₀ α₀.1 : ℕ) : ℚ) := by
    simpa [cBar_def] using congrArg (Nat.cast (R := ℚ)) (cBar_single_eq q m₀ α₀ hl)
  rw [← hsingle]
  have hmTot : ∑ j : Fin lam, m j = m₀ := by
    rw [Finset.sum_eq_single ⟨0, hlam⟩ (fun j _ hj ↦ hm_rest j fun h0 ↦ hj (Fin.ext h0))
      fun h ↦ absurd (Finset.mem_univ _) h, hm0_eq]
  have hmFac : ∏ i : Fin lam, ((m i).factorial : ℚ) = (m₀.factorial : ℚ) := by
    rw [Finset.prod_eq_single ⟨0, hlam⟩
      (fun j _ hj ↦ by rw [hm_rest j fun h0 ↦ hj (Fin.ext h0), Nat.factorial_zero, Nat.cast_one])
      fun h ↦ absurd (Finset.mem_univ _) h, hm0_eq]
  have hm_shift : ∀ i : Fin (lam - 1),
      m (⟨0, hlam⟩ + i.succ.cast (Nat.sub_add_cancel hlam)) = 0 := fun i ↦
    hm_rest _ fun h0 ↦ (Finset.mem_erase.mp (shiftSucc_mem_erase hlam ⟨0, hlam⟩ i)).1 (Fin.ext h0)
  rw [Finset.sum_eq_single ⟨0, hlam⟩]
  · rw [hmTot, hm0_eq, hmFac, halpha0, Finset.sum_eq_single m₀]
    · have hfilt0 :
          ((Finset.Nat.antidiagonalTuple (lam - 1) (m₀ - m₀)).filter
              (fun kRest ↦ ∀ i : Fin (lam - 1),
                m (⟨0, hlam⟩ + i.succ.cast (Nat.sub_add_cancel hlam)) ≤ kRest i)) =
            {fun _ ↦ 0} := by
        rw [Nat.sub_self]
        ext kRest
        simp only [Finset.mem_filter, Finset.Nat.mem_antidiagonalTuple, Finset.mem_singleton]
        exact ⟨fun ⟨hsum, _⟩ ↦ funext fun i ↦ Finset.sum_eq_zero_iff.mp hsum i (Finset.mem_univ i),
          fun h ↦ h ▸ ⟨Finset.sum_const_zero, fun i ↦ by rw [hm_shift i]⟩⟩
      rw [hfilt0, Finset.sum_singleton]
      simp only [hm_shift, Ring.choose_zero_right, Int.cast_one,
        Finset.prod_const_one, pow_zero, mul_one, div_one, Nat.sub_self]
      rw [rRatio_self q m₀ hl, one_div]
      have hm0_fac : (m₀.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m₀)
      field_simp [hm0_fac]
    · intro k1 hk1 hne
      have hk1_le : k1 ≤ m₀ := (Finset.mem_Icc.mp hk1).2
      refine Finset.sum_eq_zero fun kRest hkRest ↦ ?_
      rw [Finset.mem_filter, Finset.Nat.mem_antidiagonalTuple] at hkRest
      have hex : ∃ i : Fin (lam - 1), 1 ≤ kRest i := by
        by_contra! hle
        have hsum0 : ∑ i : Fin (lam - 1), kRest i = 0 :=
          Finset.sum_eq_zero fun i _ ↦ by have := hle i; omega
        omega
      obtain ⟨i₀, hi₀⟩ := hex
      have hchoose0 : Ring.choose ((kRest i₀ : ℤ) - 1)
          (kRest i₀ - m (⟨0, hlam⟩ + i₀.succ.cast (Nat.sub_add_cancel hlam))) = 0 := by
        rw [hm_shift i₀, Nat.sub_zero]
        have hsub : (kRest i₀ : ℤ) - 1 = ((kRest i₀ - 1 : ℕ) : ℤ) := by omega
        rw [hsub, Ring.choose_natCast]
        exact_mod_cast Nat.choose_eq_zero_of_lt (by omega)
      have hprod0 :
          ∏ i : Fin (lam - 1),
            ((Ring.choose ((kRest i : ℤ) - 1)
              (kRest i - m (⟨0, hlam⟩ + i.succ.cast (Nat.sub_add_cancel hlam))) : ℤ) : ℚ) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i₀) (by rw [hchoose0, Int.cast_zero])
      have hden_ne : (∏ i : Fin (lam - 1),
          (((alpha (⟨0, hlam⟩ + i.succ.cast (Nat.sub_add_cancel hlam))).1 : ℚ) -
            α₀.1) ^ kRest i) ≠ 0 := by
        refine Finset.prod_ne_zero_iff.mpr fun i _ ↦ pow_ne_zero _ ?_
        have hi0 : (⟨0, hlam⟩ + i.succ.cast (Nat.sub_add_cancel hlam)).1 ≠ 0 :=
          fun h0 ↦ (Finset.mem_erase.mp (shiftSucc_mem_erase hlam ⟨0, hlam⟩ i)).1 (Fin.ext h0)
        have hne_alpha := halpha_ne _ hi0
        intro hsub
        exact hne_alpha (Fin.ext (by exact_mod_cast sub_eq_zero.mp hsub))
      rw [mul_div_assoc']
      exact (div_eq_iff hden_ne).mpr (by rw [zero_mul, hprod0, mul_zero, zero_mul])
    · intro hnot
      exact absurd (Finset.mem_Icc.mpr ⟨hm₀, le_rfl⟩) hnot
  · intro s _ hs
    rw [hm_rest s fun h0 ↦ hs (Fin.ext h0)]
    simp
  · intro hnot
    exact absurd (Finset.mem_univ _) hnot

end TwoAndReduceOne

end Papers.arxiv_2505_21197
