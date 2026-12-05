module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ronald Orozco López, "New $q$-identities
   Via $q$-Derivative of Basic Hypergeometric Series with Respect to Parameters",
   arXiv:2502.20109, https://arxiv.org/abs/2502.20109. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_20109.Operators
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-!
# Iterated $q$-Differential Identities and Parameter Derivatives of ${}_r\Phi_s$

This module formalizes Sections 2 and 3 of `arXiv:2502.20109` under standard Lean axioms,
establishing iterated `qDiffOp` formulas for monomials, finite and infinite $q$-Pochhammer
products and quotients, and parameter derivatives of deformed and classical basic hypergeometric
series.

## Main declarations

* Monomial and finite $q$-Pochhammer $q$-derivatives: `qDiffOp_pow`,
  `qDiffOp_iterate_pow_of_lt`, `qDiffOp_iterate_pow_of_le`, `qDiffOp_qPochhammer_succ`,
  `qDiffOp_iterate_qPochhammer_of_lt`, `qDiffOp_iterate_qPochhammer_of_le`.
* Reciprocal and rational $q$-Pochhammer formulas (Theorems 1--5 and $a = b$ vanishing):
  `qDiffOp_iterate_one_sub_inv`, `qDiffOp_iterate_qPochhammer_inv`,
  `qDiffOp_iterate_pow_div_qPochhammer_min`, `qDiffOp_iterate_pow_div_qPochhammer`,
  `qDiffOp_iterate_qPochhammer_div_min`, `qDiffOp_iterate_qPochhammer_div`,
  `sum_qBinom_mul_qPochhammer_eq_zero_of_one_le`, `qDiffOp_iterate_qPochhammer_mul_div`.
* Infinite $q$-Pochhammer $q$-derivatives: `qDiffOp_qPochhammerInf`,
  `qDiffOp_iterate_qPochhammerInf`, `qDiffOp_iterate_qPochhammerInf_inv`,
  `qDiffOp_iterate_qPochhammerInf_mul_div`.
* Parameter $q$-derivatives of hypergeometric series (repaired Theorems 6--7 and ${}_2\phi_1$):
  `qDiffOp_iterate_deformedBasicHypergeom`, `qDiffOp_iterate_deformedBasicHypergeom_one`,
  `qDiffOp_iterate_basicHypergeom_one`, `qDiffOp_iterate_phi21`.
-/

public section

namespace Papers.arxiv_2502_20109

/-! ### Power and finite $q$-Pochhammer $q$-derivatives -/

section PowerAndPochhammer

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]

private lemma qDiffOp_iterate_const_of_one_le (q c : 𝕜) {k : ℕ} (hk : 1 ≤ k) (x : 𝕜) :
    (qDiffOp q)^[k] (fun _ ↦ c) x = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hk)
  have hzero : ∀ r (y : 𝕜), (qDiffOp q)^[r] (fun _ ↦ (0 : 𝕜)) y = 0 := fun r ↦ by
    induction r with
    | zero => intro y; rfl
    | succ r ih =>
      intro y
      rw [Function.iterate_succ_apply', show (qDiffOp q)^[r] (fun _ ↦ (0 : 𝕜)) = fun _ ↦ 0 from
        funext ih, qDiffOp_const]
  rw [Function.iterate_succ_apply,
    show qDiffOp q (fun _ ↦ c) = fun _ ↦ 0 from funext (qDiffOp_const q c)]
  exact hzero m x

private lemma differentiableAt_qPochhammer_mul (a q : 𝕜) (n : ℕ) (x : 𝕜) :
    DifferentiableAt 𝕜 (fun t ↦ TauCeti.qPochhammer (a * t) q n) x := by
  induction n with
  | zero =>
    simpa only [TauCeti.qPochhammer_zero] using differentiableAt_const (1 : 𝕜)
  | succ n ih =>
    simp_rw [TauCeti.qPochhammer_succ]
    refine ih.mul ((differentiableAt_const (1 : 𝕜)).fun_sub ?_)
    exact ((differentiableAt_const a).mul differentiableAt_id).mul (differentiableAt_const _)

/-- Single $q$-derivative of a monomial: $D_q(t^n)(x) = (1 - q^n) x^{n - 1}$. -/
theorem qDiffOp_pow (q : 𝕜) (n : ℕ) (x : 𝕜) :
    qDiffOp q (fun t ↦ t ^ n) x = (1 - q ^ n) * x ^ (n - 1) := by
  by_cases hq : q = 1
  · subst hq; simp
  · rw [qDiffOp_def, QCalculus.qDeriv_pow hq n x, QCalculus.qInt_eq_one_sub_pow_div hq,
      ← mul_assoc, mul_div_cancel₀ _ (sub_ne_zero.mpr (Ne.symm hq))]

private lemma qDiffOp_iterate_pow_prod (q : 𝕜) (n k : ℕ) (x : 𝕜) :
    (qDiffOp q)^[k] (fun t ↦ t ^ n) x =
      (∏ j ∈ Finset.range k, (1 - q ^ (n - j))) * x ^ (n - k) := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply',
      show (qDiffOp q)^[k] (fun t ↦ t ^ n) =
        fun t ↦ (∏ j ∈ Finset.range k, (1 - q ^ (n - j))) * t ^ (n - k) from funext ih,
      qDiffOp_const_mul, qDiffOp_pow, Finset.prod_range_succ, Nat.sub_sub]
    ring

/-- Vanishing of higher $q$-derivatives of $t^n$ when $n < k$. -/
theorem qDiffOp_iterate_pow_of_lt (q : 𝕜) {n k : ℕ} (hnk : n < k) (x : 𝕜) :
    (qDiffOp q)^[k] (fun t ↦ t ^ n) x = 0 := by
  rw [qDiffOp_iterate_pow_prod,
    Finset.prod_eq_zero (Finset.mem_range.mpr hnk) (by simp), zero_mul]

private lemma qPochhammer_self_mul_prod_sub {K : Type*} [CommRing K] (q : K) {n k : ℕ}
    (hkn : k ≤ n) :
    TauCeti.qPochhammer q q (n - k) * (∏ j ∈ Finset.range k, (1 - q ^ (n - j))) =
      TauCeti.qPochhammer q q n := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hkn' : k ≤ n := Nat.le_of_succ_le hkn
    have hsub : n - k = (n - (k + 1)) + 1 := by omega
    have hstep : TauCeti.qPochhammer q q (n - (k + 1)) * (1 - q ^ (n - k)) =
        TauCeti.qPochhammer q q (n - k) := by
      conv_rhs => rw [hsub, TauCeti.qPochhammer_succ]
      rw [← pow_succ' q (n - (k + 1)), ← hsub]
    calc
      TauCeti.qPochhammer q q (n - (k + 1)) * ∏ j ∈ Finset.range (k + 1), (1 - q ^ (n - j))
          = (TauCeti.qPochhammer q q (n - (k + 1)) * (1 - q ^ (n - k))) *
              ∏ j ∈ Finset.range k, (1 - q ^ (n - j)) := by
            rw [Finset.prod_range_succ]; ring
      _ = TauCeti.qPochhammer q q n := by rw [hstep, ih hkn']

/-- Iterated $q$-derivative of $t^n$ for $k \le n$:
$D_q^k(t^n)(x) = \frac{(q; q)_n}{(q; q)_{n - k}} x^{n - k}$. -/
theorem qDiffOp_iterate_pow_of_le (q : 𝕜) {n k : ℕ} (hkn : k ≤ n)
    (hnk : TauCeti.qPochhammer q q (n - k) ≠ 0) (x : 𝕜) :
    (qDiffOp q)^[k] (fun t ↦ t ^ n) x =
      (TauCeti.qPochhammer q q n / TauCeti.qPochhammer q q (n - k)) * x ^ (n - k) := by
  have hdiv : ∏ j ∈ Finset.range k, (1 - q ^ (n - j)) =
      TauCeti.qPochhammer q q n / TauCeti.qPochhammer q q (n - k) :=
    eq_div_of_mul_eq hnk (by rw [mul_comm]; exact qPochhammer_self_mul_prod_sub q hkn)
  rw [qDiffOp_iterate_pow_prod, hdiv]

/-- Single $q$-derivative of $(a t; q)_{n + 1}$:
$D_q\big(t \mapsto (a t; q)_{n + 1}\big)(x) = -a (1 - q^{n + 1}) (a q x; q)_n$. -/
theorem qDiffOp_qPochhammer_succ (a q : 𝕜) (n : ℕ) (x : 𝕜) :
    qDiffOp q (fun t ↦ TauCeti.qPochhammer (a * t) q (n + 1)) x =
      -a * (1 - q ^ (n + 1)) * TauCeti.qPochhammer (a * q * x) q n := by
  have hne : ∀ {t : 𝕜}, t ≠ 0 →
      qDiffOp q (fun s ↦ TauCeti.qPochhammer (a * s) q (n + 1)) t =
        -a * (1 - q ^ (n + 1)) * TauCeti.qPochhammer (a * q * t) q n := fun {t} ht ↦ by
    rw [qDiffOp_of_ne_zero ht, show a * (q * t) = a * t * q by ring,
      QCalculus.qPochhammer_sub_mul_succ (a * t) q n, show a * q * t = a * t * q by ring]
    field_simp [ht]
  by_cases hx : x = 0
  · subst hx
    have hdiff := differentiableAt_qPochhammer_mul a q (n + 1) 0
    have hcont : ContinuousAt
        (fun t ↦ -a * (1 - q ^ (n + 1)) * TauCeti.qPochhammer (a * q * t) q n) 0 :=
      continuousAt_const.mul (differentiableAt_qPochhammer_mul (a * q) q n 0).continuousAt
    refine qDiffOp_zero_of_hasDerivAt hdiff.hasDerivAt hcont ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact hne ht
  · exact hne hx

private lemma qDiffOp_iterate_qPochhammer_prod (a q : 𝕜) (n k : ℕ) (x : 𝕜) :
    (qDiffOp q)^[k] (fun t ↦ TauCeti.qPochhammer (a * t) q n) x =
      (-a) ^ k * q ^ (k.choose 2) * (∏ j ∈ Finset.range k, (1 - q ^ (n - j))) *
        TauCeti.qPochhammer (a * q ^ k * x) q (n - k) := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply',
      show (qDiffOp q)^[k] (fun t ↦ TauCeti.qPochhammer (a * t) q n) =
        fun t ↦ (-a) ^ k * q ^ (k.choose 2) *
          (∏ j ∈ Finset.range k, (1 - q ^ (n - j))) *
          TauCeti.qPochhammer (a * q ^ k * t) q (n - k) from funext ih,
      qDiffOp_const_mul]
    by_cases hnk : n ≤ k
    · have hsub0 : n - k = 0 := Nat.sub_eq_zero_of_le hnk
      have hmem : n ∈ Finset.range (k + 1) := Finset.mem_range.mpr (by omega)
      rw [hsub0, show (fun t ↦ TauCeti.qPochhammer (a * q ^ k * t) q 0) = fun _ ↦ 1 from
        funext fun t ↦ TauCeti.qPochhammer_zero _ _, qDiffOp_const, mul_zero,
        Finset.prod_eq_zero hmem (by simp), mul_zero, zero_mul]
    · have hkn : k < n := Nat.lt_of_not_ge hnk
      have hsub1 : n - k = (n - (k + 1)) + 1 := by omega
      have hch : (k + 1).choose 2 = k.choose 2 + k := by
        rw [Nat.choose_succ_succ' k 1, Nat.choose_one_right, add_comm]
      rw [hsub1, qDiffOp_qPochhammer_succ (a * q ^ k) q (n - (k + 1)) x, Finset.prod_range_succ,
        ← hsub1, hch, pow_add q (k.choose 2) k, pow_succ (-a) k, pow_succ q k,
        show a * q ^ k * q * x = a * (q ^ k * q) * x by ring]
      ring

/-- Vanishing of higher $q$-derivatives of $(a t; q)_n$ when $n < k$. -/
theorem qDiffOp_iterate_qPochhammer_of_lt (a q : 𝕜) {n k : ℕ} (hnk : n < k) (x : 𝕜) :
    (qDiffOp q)^[k] (fun t ↦ TauCeti.qPochhammer (a * t) q n) x = 0 := by
  rw [qDiffOp_iterate_qPochhammer_prod,
    Finset.prod_eq_zero (Finset.mem_range.mpr hnk) (by simp), mul_zero, zero_mul]

/-- Iterated $q$-derivative of $(a t; q)_n$ for $k \le n$:
$D_q^k(a t; q)_n(x) = (-a)^k q^{\binom{k}{2}} \frac{(q; q)_n}{(q; q)_{n - k}}
\frac{(a x; q)_n}{(a x; q)_k}$. -/
theorem qDiffOp_iterate_qPochhammer_of_le (a q : 𝕜) {n k : ℕ} (hkn : k ≤ n)
    (hqnk : TauCeti.qPochhammer q q (n - k) ≠ 0) {x : 𝕜}
    (haxk : TauCeti.qPochhammer (a * x) q k ≠ 0) :
    (qDiffOp q)^[k] (fun t ↦ TauCeti.qPochhammer (a * t) q n) x =
      (-a) ^ k * q ^ (k.choose 2) *
        (TauCeti.qPochhammer q q n / TauCeti.qPochhammer q q (n - k)) *
        (TauCeti.qPochhammer (a * x) q n / TauCeti.qPochhammer (a * x) q k) := by
  have hdiv : ∏ j ∈ Finset.range k, (1 - q ^ (n - j)) =
      TauCeti.qPochhammer q q n / TauCeti.qPochhammer q q (n - k) :=
    eq_div_of_mul_eq hqnk (by rw [mul_comm]; exact qPochhammer_self_mul_prod_sub q hkn)
  rw [qDiffOp_iterate_qPochhammer_prod, hdiv,
    show a * q ^ k * x = a * x * q ^ k by ring, qPochhammer_shift_sub_eq_div hkn haxk]

end PowerAndPochhammer

/-! ### Theorems 1 and 2: Reciprocal $q$-Pochhammer $q$-derivatives -/

section ReciprocalPochhammer

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]

private lemma qDiffOp_iterate_one_sub_inv_zero_base (a : 𝕜) (m : ℕ) :
    ((qDiffOp (0 : 𝕜))^[m] (fun t ↦ (1 - a * t)⁻¹) =ᶠ[nhds (0 : 𝕜)]
        fun t ↦ a ^ m / (1 - a * t)) ∧
      (∀ x : 𝕜, 1 - a * x ≠ 0 →
        (qDiffOp (0 : 𝕜))^[m] (fun t ↦ (1 - a * t)⁻¹) x = a ^ m / (1 - a * x)) := by
  induction m with
  | zero =>
    refine ⟨Filter.Eventually.of_forall fun t ↦ by simp [one_div], fun x _ ↦ by simp [one_div]⟩
  | succ m ih =>
    have h0 : ((qDiffOp (0 : 𝕜))^[m] (fun t ↦ (1 - a * t)⁻¹)) 0 = a ^ m := by
      simpa using ih.2 0 (by simp)
    have hne : ∀ {x : 𝕜}, x ≠ 0 → 1 - a * x ≠ 0 →
        (qDiffOp (0 : 𝕜))^[m + 1] (fun t ↦ (1 - a * t)⁻¹) x = a ^ (m + 1) / (1 - a * x) := by
      intro x hx hax
      rw [Function.iterate_succ_apply', qDiffOp_of_ne_zero hx, zero_mul, h0, ih.2 x hax]
      field_simp [hx, hax]
      ring
    have hat0 : (qDiffOp (0 : 𝕜))^[m + 1] (fun t ↦ (1 - a * t)⁻¹) 0 = a ^ (m + 1) := by
      have hc : qDiffOp (0 : 𝕜) ((qDiffOp (0 : 𝕜))^[m] (fun t ↦ (1 - a * t)⁻¹)) =ᶠ[nhds 0]
          qDiffOp (0 : 𝕜) (fun t ↦ a ^ m / (1 - a * t)) := qDiffOp_congr_nhds_zero 0 ih.1
      rw [Function.iterate_succ_apply', hc.eq_of_nhds]
      have hdiff : DifferentiableAt 𝕜 (fun t ↦ a ^ m / (1 - a * t)) 0 :=
        (differentiableAt_const _).div
          ((differentiableAt_const 1).fun_sub
            ((differentiableAt_const a).mul differentiableAt_id))
          (by simp)
      have hcont : ContinuousAt (fun t ↦ a ^ (m + 1) / (1 - a * t)) 0 :=
        continuousAt_const.div (continuousAt_const.sub (continuousAt_const.mul continuousAt_id))
          (by simp)
      have hnhds : ∀ᶠ t : 𝕜 in nhds 0, 1 - a * t ≠ 0 :=
        (continuousAt_const.sub (continuousAt_const.mul continuousAt_id)).eventually_ne (by simp)
      have hwithin : ∀ᶠ t in nhdsWithin (0 : 𝕜) {0}ᶜ,
          qDiffOp (0 : 𝕜) (fun s ↦ a ^ m / (1 - a * s)) t = a ^ (m + 1) / (1 - a * t) := by
        filter_upwards [self_mem_nhdsWithin, hnhds.filter_mono nhdsWithin_le_nhds,
          hc.filter_mono nhdsWithin_le_nhds] with t ht h1t hct
        rw [← hct, ← Function.iterate_succ_apply' (qDiffOp (0 : 𝕜))]
        exact hne ht h1t
      simpa using qDiffOp_zero_of_hasDerivAt hdiff.hasDerivAt hcont hwithin
    have hnhds : ∀ᶠ t : 𝕜 in nhds 0, 1 - a * t ≠ 0 :=
      (continuousAt_const.sub (continuousAt_const.mul continuousAt_id)).eventually_ne (by simp)
    refine ⟨?_, fun x hax ↦ ?_⟩
    · filter_upwards [hnhds] with t ht
      by_cases ht0 : t = 0
      · subst ht0; simpa using hat0
      · exact hne ht0 ht
    · by_cases hx : x = 0
      · subst hx; simpa using hat0
      · exact hne hx hax

private lemma qDiffOp_iterate_qPochhammer_inv_ne_zero (a : 𝕜) {q : 𝕜} (hq : q ≠ 0)
    (m n : ℕ) {x : 𝕜} (hx : x ≠ 0) (hax : TauCeti.qPochhammer (a * x) q (m + n) ≠ 0) :
    (qDiffOp q)^[m] (fun t ↦ (TauCeti.qPochhammer (a * t) q n)⁻¹) x =
      TauCeti.qPochhammer (q ^ n) q m * a ^ m / TauCeti.qPochhammer (a * x) q (m + n) := by
  induction m generalizing x with
  | zero => simp [div_eq_mul_inv]
  | succ m ih =>
    have hax1 : TauCeti.qPochhammer (a * x) q (m + n) ≠ 0 := by
      rw [show m + 1 + n = (m + n) + 1 by omega, TauCeti.qPochhammer_succ] at hax
      exact left_ne_zero_of_mul hax
    have hax2 : TauCeti.qPochhammer (a * (q * x)) q (m + n) ≠ 0 := by
      rw [show m + 1 + n = (m + n) + 1 by omega, TauCeti.qPochhammer_succ_left] at hax
      have h := right_ne_zero_of_mul hax
      rwa [show a * x * q = a * (q * x) by ring] at h
    rw [Function.iterate_succ_apply', qDiffOp_of_ne_zero hx, ih hx hax1,
      ih (mul_ne_zero hq hx) hax2]
    rcases Nat.eq_zero_or_pos (m + n) with hmn0 | hmn
    · have hm0 : m = 0 := by omega
      have hn0 : n = 0 := by omega
      subst hm0 hn0
      simp
    · obtain ⟨r, hr⟩ : ∃ r, m + n = r + 1 := Nat.exists_eq_add_of_le' hmn
      have hsub := QCalculus.qPochhammer_sub_mul_succ (a * x) q r
      rw [show a * x * q = a * (q * x) by ring, ← hr] at hsub
      have hr2 : TauCeti.qPochhammer (a * (q * x)) q r ≠ 0 := by
        rw [hr, TauCeti.qPochhammer_succ] at hax2
        exact left_ne_zero_of_mul hax2
      have hqxr : TauCeti.qPochhammer (a * (q * x)) q (m + n) =
          TauCeti.qPochhammer (a * (q * x)) q r * (1 - a * x * q ^ (m + n)) := by
        rw [hr, TauCeti.qPochhammer_succ]
        congr 2
        ring
      have hdiff_eq : TauCeti.qPochhammer (a * (q * x)) q (m + n) -
          TauCeti.qPochhammer (a * x) q (m + n) =
          a * x * (1 - q ^ (m + n)) * TauCeti.qPochhammer (a * (q * x)) q r := by
        linear_combination -hsub
      have hax_succ : TauCeti.qPochhammer (a * x) q (m + 1 + n) =
          TauCeti.qPochhammer (a * x) q (m + n) * (1 - a * x * q ^ (m + n)) := by
        rw [show m + 1 + n = (m + n) + 1 by omega, TauCeti.qPochhammer_succ]
      have hq_succ : TauCeti.qPochhammer (q ^ n) q (m + 1) =
          TauCeti.qPochhammer (q ^ n) q m * (1 - q ^ (m + n)) := by
        rw [TauCeti.qPochhammer_succ, ← pow_add, add_comm n m]
      have h1_ne : 1 - a * x * q ^ (m + n) ≠ 0 := by
        rw [hax_succ] at hax
        exact right_ne_zero_of_mul hax
      rw [hax_succ, hq_succ, pow_succ]
      set A := TauCeti.qPochhammer (a * (q * x)) q (m + n)
      set B := TauCeti.qPochhammer (a * x) q (m + n)
      set R := TauCeti.qPochhammer (a * (q * x)) q r
      set P := TauCeti.qPochhammer (q ^ n) q m
      have hnum : (P * a ^ m / B - P * a ^ m / A) / x = P * a ^ m * (A - B) / (x * B * A) := by
        rw [div_sub_div _ _ hax1 hax2, div_div]; ring
      rw [hnum, hdiff_eq, hqxr]
      have hcancel :
          P * a ^ m * (a * x * (1 - q ^ (m + n)) * R) /
              (x * B * (R * (1 - a * x * q ^ (m + n)))) =
            (x * R) * (P * (1 - q ^ (m + n)) * (a ^ m * a)) /
              ((x * R) * (B * (1 - a * x * q ^ (m + n)))) := by
        congr 1 <;> ring
      rw [hcancel, mul_div_mul_left _ _ (mul_ne_zero hx hr2)]

private lemma qDiffOp_iterate_qPochhammer_inv_nhds_zero (a : 𝕜) {q : 𝕜} (hq : q ≠ 0)
    (m n : ℕ) :
    (qDiffOp q)^[m] (fun t ↦ (TauCeti.qPochhammer (a * t) q n)⁻¹) =ᶠ[nhds 0]
      fun t ↦ TauCeti.qPochhammer (q ^ n) q m * a ^ m /
        TauCeti.qPochhammer (a * t) q (m + n) := by
  induction m with
  | zero => exact Filter.Eventually.of_forall fun t ↦ by simp [div_eq_mul_inv]
  | succ m ih =>
    let F : ℕ → 𝕜 → 𝕜 := fun k t ↦
      TauCeti.qPochhammer (q ^ n) q k * a ^ k / TauCeti.qPochhammer (a * t) q (k + n)
    have hcongr : qDiffOp q ((qDiffOp q)^[m] (fun t ↦ (TauCeti.qPochhammer (a * t) q n)⁻¹))
        =ᶠ[nhds 0] qDiffOp q (F m) := qDiffOp_congr_nhds_zero q ih
    have hnhds_ne : ∀ᶠ t : 𝕜 in nhds 0, TauCeti.qPochhammer (a * t) q (m + 1 + n) ≠ 0 :=
      (differentiableAt_qPochhammer_mul a q (m + 1 + n) 0).continuousAt.eventually_ne (by simp)
    have hdiff : DifferentiableAt 𝕜 (F m) 0 :=
      (differentiableAt_const _).div (differentiableAt_qPochhammer_mul a q (m + n) 0) (by simp)
    have hcont : ContinuousAt (F (m + 1)) 0 :=
      continuousAt_const.div (differentiableAt_qPochhammer_mul a q (m + 1 + n) 0).continuousAt
        (by simp)
    have hat0 : qDiffOp q (F m) 0 = F (m + 1) 0 := by
      refine qDiffOp_zero_of_hasDerivAt hdiff.hasDerivAt hcont ?_
      filter_upwards [self_mem_nhdsWithin, hnhds_ne.filter_mono nhdsWithin_le_nhds,
        hcongr.filter_mono nhdsWithin_le_nhds] with t ht hne hct
      rw [← hct, ← Function.iterate_succ_apply' (qDiffOp q)]
      exact qDiffOp_iterate_qPochhammer_inv_ne_zero a hq (m + 1) n ht hne
    filter_upwards [hnhds_ne, hcongr] with t hne hct
    by_cases ht0 : t = 0
    · subst ht0; rw [Function.iterate_succ_apply', hct, hat0]
    · exact qDiffOp_iterate_qPochhammer_inv_ne_zero a hq (m + 1) n ht0 hne

/-- **Theorem 2** (`theo_der_poch_reci`): for all $m, n \in \mathbb{N}$ and all $a, q, x \in
\mathbb{k}$ with $(a x; q)_{m + n} \ne 0$,
$$D_q^m\left(\frac{1}{(a t; q)_n}\right)(x) = \frac{(q^n; q)_m\, a^m}{(a x; q)_{m + n}}.$$ -/
theorem qDiffOp_iterate_qPochhammer_inv (a q : 𝕜) (m n : ℕ) {x : 𝕜}
    (hax : TauCeti.qPochhammer (a * x) q (m + n) ≠ 0) :
    (qDiffOp q)^[m] (fun t ↦ (TauCeti.qPochhammer (a * t) q n)⁻¹) x =
      TauCeti.qPochhammer (q ^ n) q m * a ^ m / TauCeti.qPochhammer (a * x) q (m + n) := by
  by_cases hq : q = 0
  · subst hq
    cases n with
    | zero =>
      cases m with
      | zero => simp
      | succ m =>
        rw [show (fun t : 𝕜 ↦ (TauCeti.qPochhammer (a * t) 0 0)⁻¹) = fun _ ↦ (1 : 𝕜) from
          funext fun _ ↦ by simp, qDiffOp_iterate_const_of_one_le 0 1 (Nat.le_add_left 1 m) x]
        simp
    | succ n =>
      have hax' : 1 - a * x ≠ 0 := by
        simpa [← add_assoc, TauCeti.qPochhammer_zero_right_succ] using hax
      have heq : (fun t : 𝕜 ↦ (TauCeti.qPochhammer (a * t) 0 (n + 1))⁻¹) =
          fun t ↦ (1 - a * t)⁻¹ := funext fun t ↦ by
        rw [TauCeti.qPochhammer_zero_right_succ]
      rw [heq, (qDiffOp_iterate_one_sub_inv_zero_base a m).2 x hax',
        ← add_assoc, TauCeti.qPochhammer_zero_right_succ]
      simp
  · by_cases hx : x = 0
    · subst hx
      exact (qDiffOp_iterate_qPochhammer_inv_nhds_zero a hq m n).eq_of_nhds
    · exact qDiffOp_iterate_qPochhammer_inv_ne_zero a hq m n hx hax

/-- **Theorem 1** (`theo_nder_geo`): for all $n \in \mathbb{N}$ and all $a, q, x \in \mathbb{k}$
with $(a x; q)_{n + 1} \ne 0$,
$$D_q^n\left(\frac{1}{1 - a t}\right)(x) = \frac{(q; q)_n\, a^n}{(a x; q)_{n + 1}}.$$ -/
theorem qDiffOp_iterate_one_sub_inv (a q : 𝕜) (n : ℕ) {x : 𝕜}
    (hax : TauCeti.qPochhammer (a * x) q (n + 1) ≠ 0) :
    (qDiffOp q)^[n] (fun t ↦ (1 - a * t)⁻¹) x =
      TauCeti.qPochhammer q q n * a ^ n / TauCeti.qPochhammer (a * x) q (n + 1) := by
  have h := qDiffOp_iterate_qPochhammer_inv a q n 1 hax
  simpa only [TauCeti.qPochhammer_one, pow_one] using h

end ReciprocalPochhammer

/-! ### Theorem 3: Iterated $q$-derivative of $t^n / (a t; q)_n$ -/

section PowDivQPochhammer

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]

/-- General-$k, n$ version of Theorem 3 summing over `Finset.range (min k n + 1)`. -/
theorem qDiffOp_iterate_pow_div_qPochhammer_min (a q : 𝕜) (n k : ℕ) {x : 𝕜}
    (hx : x ≠ 0) (hq : q ≠ 0) (hqn : TauCeti.qPochhammer q q n ≠ 0)
    (hax : TauCeti.qPochhammer (a * x) q (n + k) ≠ 0) :
    (qDiffOp q)^[k] (fun t ↦ t ^ n / TauCeti.qPochhammer (a * t) q n) x =
      (TauCeti.qPochhammer q q n / TauCeti.qPochhammer (a * x) q n) *
        ∑ i ∈ Finset.range (min k n + 1),
          QAnalogue.qBinom q k i *
            (TauCeti.qPochhammer (q ^ n) q (k - i) * TauCeti.qPochhammer (a * x) q i *
              a ^ (k - i) /
              (TauCeti.qPochhammer q q (n - i) * TauCeti.qPochhammer (a * q ^ n * x) q k)) *
            x ^ (n - i) := by
  rw [show (fun t ↦ t ^ n / TauCeti.qPochhammer (a * t) q n) =
      fun t ↦ t ^ n * (TauCeti.qPochhammer (a * t) q n)⁻¹ from funext fun _ ↦ div_eq_mul_inv _ _,
    qDiffOp_iterate_mul q (fun t ↦ t ^ n) (fun t ↦ (TauCeti.qPochhammer (a * t) q n)⁻¹) k hx hq]
  have htrunc :
      (∑ i ∈ Finset.range (k + 1),
          QAnalogue.qBinom q k i * (qDiffOp q)^[i] (fun t ↦ t ^ n) x *
            (qDiffOp q)^[k - i] (fun t ↦ (TauCeti.qPochhammer (a * t) q n)⁻¹) (q ^ i * x)) =
        ∑ i ∈ Finset.range (min k n + 1),
          QAnalogue.qBinom q k i * (qDiffOp q)^[i] (fun t ↦ t ^ n) x *
            (qDiffOp q)^[k - i] (fun t ↦ (TauCeti.qPochhammer (a * t) q n)⁻¹) (q ^ i * x) := by
    symm
    refine Finset.sum_subset (Finset.range_mono (by omega)) fun i hi1 hi2 ↦ ?_
    rw [Finset.mem_range] at hi1 hi2
    rw [qDiffOp_iterate_pow_of_lt q (by omega) x, mul_zero, zero_mul]
  rw [htrunc, Finset.mul_sum]
  have haxn : TauCeti.qPochhammer (a * x) q n ≠ 0 :=
    qPochhammer_ne_zero_of_le (Nat.le_add_right n k) hax
  have haqn : TauCeti.qPochhammer (a * q ^ n * x) q k ≠ 0 := by
    have hadd := TauCeti.qPochhammer_add (a * x) q n k
    rw [hadd] at hax
    simpa only [show a * x * q ^ n = a * q ^ n * x by ring] using right_ne_zero_of_mul hax
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [Finset.mem_range] at hi
  have hin : i ≤ n := by omega
  have hqni : TauCeti.qPochhammer q q (n - i) ≠ 0 :=
    qPochhammer_ne_zero_of_le (Nat.sub_le n i) hqn
  have haxi : TauCeti.qPochhammer (a * x) q i ≠ 0 := qPochhammer_ne_zero_of_le (by omega) hax
  have haxqi : TauCeti.qPochhammer (a * (q ^ i * x)) q ((k - i) + n) ≠ 0 := by
    have hadd := TauCeti.qPochhammer_add (a * x) q i ((k - i) + n)
    rw [show i + (k - i + n) = n + k by omega] at hadd
    rw [hadd] at hax
    simpa only [show a * x * q ^ i = a * (q ^ i * x) by ring] using right_ne_zero_of_mul hax
  have hden : TauCeti.qPochhammer (a * x) q i *
      TauCeti.qPochhammer (a * (q ^ i * x)) q ((k - i) + n) =
      TauCeti.qPochhammer (a * x) q n * TauCeti.qPochhammer (a * q ^ n * x) q k := by
    have h1 := TauCeti.qPochhammer_add (a * x) q i ((k - i) + n)
    have h2 := TauCeti.qPochhammer_add (a * x) q n k
    rw [show i + (k - i + n) = n + k by omega, show a * x * q ^ i = a * (q ^ i * x) by ring]
      at h1
    rw [show a * x * q ^ n = a * q ^ n * x by ring] at h2
    rw [← h1, ← h2]
  rw [qDiffOp_iterate_pow_of_le q hin hqni x,
    qDiffOp_iterate_qPochhammer_inv a q (k - i) n haxqi]
  have hinv_eq : (TauCeti.qPochhammer (a * (q ^ i * x)) q ((k - i) + n))⁻¹ =
      TauCeti.qPochhammer (a * x) q i /
        (TauCeti.qPochhammer (a * x) q n * TauCeti.qPochhammer (a * q ^ n * x) q k) := by
    rw [← hden, ← div_div, div_self haxi, one_div]
  rw [div_eq_mul_inv (TauCeti.qPochhammer (q ^ n) q (k - i) * a ^ (k - i)), hinv_eq]
  field_simp [haxn, hqni, haqn]

/-- **Theorem 3**: for $k \le n$, $x \ne 0$, $q \ne 0$, $(q; q)_n \ne 0$, and
$(a x; q)_{n + k} \ne 0$,
$$D_q^k\left(\frac{t^n}{(a t; q)_n}\right)(x) = \frac{(q; q)_n}{(a x; q)_n}
\sum_{i = 0}^k \binom{k}{i}_q
\frac{(q^n; q)_{k - i} (a x; q)_i a^{k - i}}{(q; q)_{n - i} (a q^n x; q)_k} x^{n - i}.$$ -/
theorem qDiffOp_iterate_pow_div_qPochhammer (a q : 𝕜) {n k : ℕ} (hkn : k ≤ n)
    {x : 𝕜} (hx : x ≠ 0) (hq : q ≠ 0) (hqn : TauCeti.qPochhammer q q n ≠ 0)
    (hax : TauCeti.qPochhammer (a * x) q (n + k) ≠ 0) :
    (qDiffOp q)^[k] (fun t ↦ t ^ n / TauCeti.qPochhammer (a * t) q n) x =
      (TauCeti.qPochhammer q q n / TauCeti.qPochhammer (a * x) q n) *
        ∑ i ∈ Finset.range (k + 1),
          QAnalogue.qBinom q k i *
            (TauCeti.qPochhammer (q ^ n) q (k - i) * TauCeti.qPochhammer (a * x) q i *
              a ^ (k - i) /
              (TauCeti.qPochhammer q q (n - i) * TauCeti.qPochhammer (a * q ^ n * x) q k)) *
            x ^ (n - i) := by
  simpa [min_eq_left hkn] using qDiffOp_iterate_pow_div_qPochhammer_min a q n k hx hq hqn hax

end PowDivQPochhammer

/-! ### Theorem 4 and $a = b$ vanishing identity -/

section QPochhammerDiv

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]

/-- General-$k, n$ version of Theorem 4 summing over `Finset.range (min k n + 1)`. -/
theorem qDiffOp_iterate_qPochhammer_div_min (a b q : 𝕜) (n k : ℕ) {x : 𝕜}
    (hx : x ≠ 0) (hq : q ≠ 0) (hqn : TauCeti.qPochhammer q q n ≠ 0)
    (hax : TauCeti.qPochhammer (a * x) q (min k n) ≠ 0)
    (hbx : TauCeti.qPochhammer (b * x) q (n + k) ≠ 0) :
    (qDiffOp q)^[k] (fun t ↦ TauCeti.qPochhammer (a * t) q n /
        TauCeti.qPochhammer (b * t) q n) x =
      (TauCeti.qPochhammer (a * x) q n * TauCeti.qPochhammer q q n /
        (TauCeti.qPochhammer (b * x) q n * TauCeti.qPochhammer (b * q ^ n * x) q k)) *
        ∑ i ∈ Finset.range (min k n + 1),
          QAnalogue.qBinom q k i * q ^ (i.choose 2) * (-a) ^ i * b ^ (k - i) *
            (TauCeti.qPochhammer (b * x) q i * TauCeti.qPochhammer (q ^ n) q (k - i) /
              (TauCeti.qPochhammer q q (n - i) * TauCeti.qPochhammer (a * x) q i)) := by
  rw [show (fun t ↦ TauCeti.qPochhammer (a * t) q n / TauCeti.qPochhammer (b * t) q n) =
      fun t ↦ TauCeti.qPochhammer (a * t) q n * (TauCeti.qPochhammer (b * t) q n)⁻¹ from
        funext fun _ ↦ div_eq_mul_inv _ _,
    qDiffOp_iterate_mul q (fun t ↦ TauCeti.qPochhammer (a * t) q n)
      (fun t ↦ (TauCeti.qPochhammer (b * t) q n)⁻¹) k hx hq]
  have htrunc :
      (∑ i ∈ Finset.range (k + 1),
          QAnalogue.qBinom q k i * (qDiffOp q)^[i] (fun t ↦ TauCeti.qPochhammer (a * t) q n) x *
            (qDiffOp q)^[k - i] (fun t ↦ (TauCeti.qPochhammer (b * t) q n)⁻¹) (q ^ i * x)) =
        ∑ i ∈ Finset.range (min k n + 1),
          QAnalogue.qBinom q k i * (qDiffOp q)^[i] (fun t ↦ TauCeti.qPochhammer (a * t) q n) x *
            (qDiffOp q)^[k - i] (fun t ↦ (TauCeti.qPochhammer (b * t) q n)⁻¹) (q ^ i * x) := by
    symm
    refine Finset.sum_subset (Finset.range_mono (by omega)) fun i hi1 hi2 ↦ ?_
    rw [Finset.mem_range] at hi1 hi2
    rw [qDiffOp_iterate_qPochhammer_of_lt a q (by omega) x, mul_zero, zero_mul]
  rw [htrunc, Finset.mul_sum]
  have hbxn : TauCeti.qPochhammer (b * x) q n ≠ 0 :=
    qPochhammer_ne_zero_of_le (Nat.le_add_right n k) hbx
  have hbqnk : TauCeti.qPochhammer (b * q ^ n * x) q k ≠ 0 := by
    have hadd := TauCeti.qPochhammer_add (b * x) q n k
    rw [hadd] at hbx
    simpa only [show b * x * q ^ n = b * q ^ n * x by ring] using right_ne_zero_of_mul hbx
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [Finset.mem_range] at hi
  have hin : i ≤ n := by omega
  have hqni : TauCeti.qPochhammer q q (n - i) ≠ 0 :=
    qPochhammer_ne_zero_of_le (Nat.sub_le n i) hqn
  have haxi : TauCeti.qPochhammer (a * x) q i ≠ 0 := qPochhammer_ne_zero_of_le (by omega) hax
  have hbxi : TauCeti.qPochhammer (b * x) q i ≠ 0 := qPochhammer_ne_zero_of_le (by omega) hbx
  have hbxqi : TauCeti.qPochhammer (b * (q ^ i * x)) q ((k - i) + n) ≠ 0 := by
    have hadd := TauCeti.qPochhammer_add (b * x) q i ((k - i) + n)
    rw [show i + (k - i + n) = n + k by omega] at hadd
    rw [hadd] at hbx
    simpa only [show b * x * q ^ i = b * (q ^ i * x) by ring] using right_ne_zero_of_mul hbx
  have hden : TauCeti.qPochhammer (b * x) q i *
      TauCeti.qPochhammer (b * (q ^ i * x)) q ((k - i) + n) =
      TauCeti.qPochhammer (b * x) q n * TauCeti.qPochhammer (b * q ^ n * x) q k := by
    have h1 := TauCeti.qPochhammer_add (b * x) q i ((k - i) + n)
    have h2 := TauCeti.qPochhammer_add (b * x) q n k
    rw [show i + (k - i + n) = n + k by omega, show b * x * q ^ i = b * (q ^ i * x) by ring]
      at h1
    rw [show b * x * q ^ n = b * q ^ n * x by ring] at h2
    rw [← h1, ← h2]
  rw [qDiffOp_iterate_qPochhammer_of_le a q hin hqni haxi,
    qDiffOp_iterate_qPochhammer_inv b q (k - i) n hbxqi]
  have hinv_eq : (TauCeti.qPochhammer (b * (q ^ i * x)) q ((k - i) + n))⁻¹ =
      TauCeti.qPochhammer (b * x) q i /
        (TauCeti.qPochhammer (b * x) q n * TauCeti.qPochhammer (b * q ^ n * x) q k) := by
    rw [← hden, ← div_div, div_self hbxi, one_div]
  rw [div_eq_mul_inv (TauCeti.qPochhammer (q ^ n) q (k - i) * b ^ (k - i)), hinv_eq]
  field_simp [hbxn, hbqnk, hqni, haxi]

/-- **Theorem 4** (`theo_der_poch/poch`): for $k \le n$, $x \ne 0$, $q \ne 0$, $(q; q)_n \ne 0$,
$(a x; q)_k \ne 0$, and $(b x; q)_{n + k} \ne 0$,
$$D_q^k\left(\frac{(a t; q)_n}{(b t; q)_n}\right)(x) =
\frac{(a x, q; q)_n}{(b x; q)_n (b q^n x; q)_k} \sum_{i = 0}^k \binom{k}{i}_q q^{\binom{i}{2}}
(-a)^i b^{k - i} \frac{(b x; q)_i (q^n; q)_{k - i}}{(q; q)_{n - i} (a x; q)_i}.$$ -/
theorem qDiffOp_iterate_qPochhammer_div (a b q : 𝕜) {n k : ℕ} (hkn : k ≤ n)
    {x : 𝕜} (hx : x ≠ 0) (hq : q ≠ 0) (hqn : TauCeti.qPochhammer q q n ≠ 0)
    (hax : TauCeti.qPochhammer (a * x) q k ≠ 0)
    (hbx : TauCeti.qPochhammer (b * x) q (n + k) ≠ 0) :
    (qDiffOp q)^[k] (fun t ↦ TauCeti.qPochhammer (a * t) q n /
        TauCeti.qPochhammer (b * t) q n) x =
      (TauCeti.qPochhammer (a * x) q n * TauCeti.qPochhammer q q n /
        (TauCeti.qPochhammer (b * x) q n * TauCeti.qPochhammer (b * q ^ n * x) q k)) *
        ∑ i ∈ Finset.range (k + 1),
          QAnalogue.qBinom q k i * q ^ (i.choose 2) * (-a) ^ i * b ^ (k - i) *
            (TauCeti.qPochhammer (b * x) q i * TauCeti.qPochhammer (q ^ n) q (k - i) /
              (TauCeti.qPochhammer q q (n - i) * TauCeti.qPochhammer (a * x) q i)) := by
  have hax' : TauCeti.qPochhammer (a * x) q (min k n) ≠ 0 := by rwa [min_eq_left hkn]
  simpa [min_eq_left hkn] using qDiffOp_iterate_qPochhammer_div_min a b q n k hx hq hqn hax' hbx

/-- Repaired $a = b$ vanishing identity (`main.tex:246-249`) requiring $1 \le k \le n$:
$$\sum_{i = 0}^k \binom{k}{i}_q q^{\binom{i}{2}} (-1)^i
\frac{(q^n; q)_{k - i}}{(q; q)_{n - i}} = 0.$$ -/
theorem sum_qBinom_mul_qPochhammer_eq_zero_of_one_le (q : 𝕜) {n k : ℕ}
    (hk : 1 ≤ k) (hkn : k ≤ n) (hq0 : q ≠ 0) (hqn : TauCeti.qPochhammer q q n ≠ 0) :
    (∑ i ∈ Finset.range (k + 1),
      QAnalogue.qBinom q k i * q ^ (i.choose 2) * (-1 : 𝕜) ^ i *
        (TauCeti.qPochhammer (q ^ n) q (k - i) / TauCeti.qPochhammer q q (n - i))) = 0 := by
  set R : ℝ := (max 1 ‖q‖) ^ (n + k)
  have hR1 : 1 ≤ R := one_le_pow₀ (le_max_left 1 ‖q‖)
  have hRpos : 0 < R := by linarith
  obtain ⟨x, hx0_pos, hxlt⟩ := NormedField.exists_norm_lt 𝕜 (inv_pos.mpr hRpos)
  have hx0 : x ≠ 0 := norm_pos_iff.mp hx0_pos
  have hsmall : ∀ m < n + k, ‖x * q ^ m‖ < 1 := fun m hm ↦ by
    rw [norm_mul, norm_pow]
    have hqm : ‖q‖ ^ m ≤ R :=
      (pow_le_pow_left₀ (norm_nonneg q) (le_max_right 1 ‖q‖) m).trans
        (pow_le_pow_right₀ (le_max_left 1 ‖q‖) hm.le)
    calc ‖x‖ * ‖q‖ ^ m ≤ ‖x‖ * R := mul_le_mul_of_nonneg_left hqm (norm_nonneg x)
      _ < R⁻¹ * R := mul_lt_mul_of_pos_right hxlt hRpos
      _ = 1 := inv_mul_cancel₀ hRpos.ne'
  have hne_all : ∀ m : ℕ, m ≤ n + k → TauCeti.qPochhammer (1 * x) q m ≠ 0 := fun m hm ↦ by
    rw [TauCeti.qPochhammer_ne_zero_iff]
    intro r hr h1
    have hlt := hsmall r (lt_of_lt_of_le hr hm)
    rw [one_mul] at h1
    rw [h1, norm_one] at hlt
    exact lt_irrefl 1 hlt
  have hax : TauCeti.qPochhammer (1 * x) q k ≠ 0 := hne_all k (by omega)
  have hbx : TauCeti.qPochhammer (1 * x) q (n + k) ≠ 0 := hne_all (n + k) le_rfl
  have hxn : TauCeti.qPochhammer (1 * x) q n ≠ 0 := hne_all n (by omega)
  have hqnx : TauCeti.qPochhammer (1 * q ^ n * x) q k ≠ 0 := by
    have hadd := TauCeti.qPochhammer_add (1 * x) q n k
    rw [hadd] at hbx
    simpa only [show 1 * x * q ^ n = 1 * q ^ n * x by ring] using right_ne_zero_of_mul hbx
  have hthm := qDiffOp_iterate_qPochhammer_div (1 : 𝕜) (1 : 𝕜) q hkn hx0 hq0 hqn hax hbx
  have hlhs : (qDiffOp q)^[k] (fun t ↦ TauCeti.qPochhammer (1 * t) q n /
      TauCeti.qPochhammer (1 * t) q n) x = 0 := by
    have hcongr : ∀ j ≤ k,
        TauCeti.qPochhammer (1 * (q ^ j * x)) q n /
          TauCeti.qPochhammer (1 * (q ^ j * x)) q n = (1 : 𝕜) := fun j hj ↦ by
      refine div_self ?_
      rw [TauCeti.qPochhammer_ne_zero_iff]
      intro r hr h1
      have hlt := hsmall (j + r) (by omega)
      rw [show 1 * (q ^ j * x) * q ^ r = x * q ^ (j + r) by rw [pow_add]; ring] at h1
      rw [h1, norm_one] at hlt
      exact lt_irrefl 1 hlt
    rw [qDiffOp_iterate_congr q (g := fun _ ↦ (1 : 𝕜)) k hx0 hq0 hcongr,
      qDiffOp_iterate_const_of_one_le q 1 hk x]
  rw [hlhs] at hthm
  have hpre : TauCeti.qPochhammer (1 * x) q n * TauCeti.qPochhammer q q n /
      (TauCeti.qPochhammer (1 * x) q n * TauCeti.qPochhammer (1 * q ^ n * x) q k) ≠ 0 :=
    div_ne_zero (mul_ne_zero hxn hqn) (mul_ne_zero hxn hqnx)
  have hsum0 : (∑ i ∈ Finset.range (k + 1),
      QAnalogue.qBinom q k i * q ^ (i.choose 2) * (-1 : 𝕜) ^ i * (1 : 𝕜) ^ (k - i) *
        (TauCeti.qPochhammer (1 * x) q i * TauCeti.qPochhammer (q ^ n) q (k - i) /
          (TauCeti.qPochhammer q q (n - i) * TauCeti.qPochhammer (1 * x) q i))) = 0 :=
    (mul_eq_zero.mp hthm.symm).resolve_left hpre
  rw [← hsum0]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [Finset.mem_range] at hi
  have hxi : TauCeti.qPochhammer (1 * x) q i ≠ 0 := hne_all i (by omega)
  rw [one_pow, mul_one, mul_comm (TauCeti.qPochhammer q q (n - i)), mul_div_mul_left _ _ hxi]

end QPochhammerDiv

/-! ### Theorem 5 and infinite $q$-Pochhammer formulas -/

section TheoremFiveAndInfinite

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]

private lemma choose_two_add_sub_eq_int {i j : ℕ} (hji : j ≤ i) :
    (j.choose 2 : ℤ) + ((i - j).choose 2 : ℤ) =
      (i.choose 2 : ℤ) + (j : ℤ) * ((j : ℤ) - i) := by
  have h := choose_two_add j (i - j)
  rw [Nat.add_sub_cancel' hji] at h
  have hz : (i.choose 2 : ℤ) =
      (j.choose 2 : ℤ) + ((i - j).choose 2 : ℤ) + (j : ℤ) * ((i - j : ℕ) : ℤ) := by
    exact_mod_cast h
  rw [Nat.cast_sub hji] at hz
  linarith

private lemma qDiffOp_iterate_qPochhammer_mul_pair (a b q : 𝕜) {n k i : ℕ}
    (hik : i ≤ k) (hkn : k ≤ n) {x : 𝕜} (hx : x ≠ 0) (hq : q ≠ 0)
    (hqn : TauCeti.qPochhammer q q n ≠ 0)
    (hax : TauCeti.qPochhammer (a * x) q k ≠ 0)
    (hbx : TauCeti.qPochhammer (b * x) q k ≠ 0) :
    (qDiffOp q)^[i] (fun t ↦ TauCeti.qPochhammer (a * t) q n *
        TauCeti.qPochhammer (b * t) q n) x =
      TauCeti.qPochhammer q q n ^ 2 *
        (TauCeti.qPochhammer (a * x) q n * TauCeti.qPochhammer (b * x) q n) *
        (q ^ (i.choose 2) / TauCeti.qPochhammer (b * x) q i) *
        ∑ j ∈ Finset.range (i + 1),
          QAnalogue.qBinom q i j * q ^ ((j : ℤ) * ((j : ℤ) - i)) *
            ((-a) ^ j / TauCeti.qPochhammer q q (n - j)) *
            ((-b) ^ (i - j) / TauCeti.qPochhammer q q (n - i + j)) *
            (TauCeti.qPochhammer (b * q ^ n * x) q j / TauCeti.qPochhammer (a * x) q j) := by
  rw [qDiffOp_iterate_mul q (fun t ↦ TauCeti.qPochhammer (a * t) q n)
    (fun t ↦ TauCeti.qPochhammer (b * t) q n) i hx hq, Finset.mul_sum]
  have hbxi : TauCeti.qPochhammer (b * x) q i ≠ 0 := qPochhammer_ne_zero_of_le hik hbx
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [Finset.mem_range] at hj
  have hji : j ≤ i := by omega
  have hjn : j ≤ n := by omega
  have hijn : i - j ≤ n := by omega
  have hqnj : TauCeti.qPochhammer q q (n - j) ≠ 0 :=
    qPochhammer_ne_zero_of_le (Nat.sub_le n j) hqn
  have hqnij : TauCeti.qPochhammer q q (n - (i - j)) ≠ 0 :=
    qPochhammer_ne_zero_of_le (Nat.sub_le n (i - j)) hqn
  have haxj : TauCeti.qPochhammer (a * x) q j ≠ 0 := qPochhammer_ne_zero_of_le (by omega) hax
  have hbqj : TauCeti.qPochhammer (b * (q ^ j * x)) q (i - j) ≠ 0 := by
    have hadd := TauCeti.qPochhammer_add (b * x) q j (i - j)
    rw [Nat.add_sub_cancel' hji] at hadd
    rw [hadd] at hbxi
    simpa only [show b * x * q ^ j = b * (q ^ j * x) by ring] using right_ne_zero_of_mul hbxi
  have hshift_b : TauCeti.qPochhammer (b * (q ^ j * x)) q n /
      TauCeti.qPochhammer (b * (q ^ j * x)) q (i - j) =
      TauCeti.qPochhammer (b * x) q n * TauCeti.qPochhammer (b * q ^ n * x) q j /
        TauCeti.qPochhammer (b * x) q i := by
    rw [show b * (q ^ j * x) = b * x * q ^ j by ring]
    rw [show b * (q ^ j * x) = b * x * q ^ j by ring] at hbqj
    rw [← qPochhammer_shift_sub_eq_div hijn hbqj]
    have h1 := TauCeti.qPochhammer_add (b * x) q i (n - (i - j))
    have h2 := TauCeti.qPochhammer_add (b * x) q n j
    rw [show i + (n - (i - j)) = n + j by omega,
      show b * x * q ^ i = b * x * q ^ j * q ^ (i - j) by
        have hp : q ^ i = q ^ j * q ^ (i - j) := by rw [← pow_add, Nat.add_sub_cancel' hji]
        rw [hp]; ring] at h1
    rw [show b * x * q ^ n = b * q ^ n * x by ring] at h2
    exact eq_div_of_mul_eq hbxi (by rw [mul_comm, ← h1, h2])
  have hqpow : q ^ (j.choose 2) * q ^ ((i - j).choose 2) =
      q ^ (i.choose 2) * q ^ ((j : ℤ) * ((j : ℤ) - i)) := by
    rw [← zpow_natCast q (j.choose 2), ← zpow_natCast q ((i - j).choose 2),
      ← zpow_natCast q (i.choose 2), ← zpow_add₀ hq, ← zpow_add₀ hq,
      choose_two_add_sub_eq_int hji]
  have hsub_eq : n - (i - j) = n - i + j := by omega
  rw [qDiffOp_iterate_qPochhammer_of_le a q hjn hqnj haxj,
    qDiffOp_iterate_qPochhammer_of_le b q hijn hqnij hbqj, hshift_b, hsub_eq]
  rw [hsub_eq] at hqnij
  have hmul_q : (-a) ^ j * q ^ j.choose 2 *
      (TauCeti.qPochhammer q q n / TauCeti.qPochhammer q q (n - j)) *
      (TauCeti.qPochhammer (a * x) q n / TauCeti.qPochhammer (a * x) q j) *
      ((-b) ^ (i - j) * q ^ (i - j).choose 2 *
        (TauCeti.qPochhammer q q n / TauCeti.qPochhammer q q (n - i + j)) *
        (TauCeti.qPochhammer (b * x) q n * TauCeti.qPochhammer (b * q ^ n * x) q j /
          TauCeti.qPochhammer (b * x) q i)) =
      (-a) ^ j * (-b) ^ (i - j) * (q ^ (j.choose 2) * q ^ ((i - j).choose 2)) *
        (TauCeti.qPochhammer q q n ^ 2 *
          (TauCeti.qPochhammer (a * x) q n * TauCeti.qPochhammer (b * x) q n) *
          TauCeti.qPochhammer (b * q ^ n * x) q j /
          (TauCeti.qPochhammer (b * x) q i * TauCeti.qPochhammer q q (n - j) *
            TauCeti.qPochhammer q q (n - i + j) * TauCeti.qPochhammer (a * x) q j)) := by
    field_simp [hbxi, hqnj, hqnij, haxj]
  rw [mul_assoc (QAnalogue.qBinom q i j), hmul_q, hqpow]
  field_simp [hbxi, hqnj, hqnij, haxj]

private lemma qDiffOp_iterate_qPochhammer_mul_inv_pair (c d q : 𝕜) (n k i : ℕ)
    (hik : i ≤ k) {x : 𝕜} (hx : x ≠ 0) (hq : q ≠ 0)
    (hcx : TauCeti.qPochhammer (c * x) q (n + k) ≠ 0)
    (hdx : TauCeti.qPochhammer (d * x) q (n + k) ≠ 0) :
    (qDiffOp q)^[k - i] (fun t ↦
        (TauCeti.qPochhammer (c * t) q n * TauCeti.qPochhammer (d * t) q n)⁻¹) (q ^ i * x) =
      (TauCeti.qPochhammer (c * q ^ i * x) q n *
          TauCeti.qPochhammer (d * q ^ i * x) q n *
          TauCeti.qPochhammer (d * q ^ (n + i) * x) q (k - i))⁻¹ *
        ∑ l ∈ Finset.range (k - i + 1),
          QAnalogue.qBinom q (k - i) l *
            (TauCeti.qPochhammer (q ^ n) q l *
              TauCeti.qPochhammer (q ^ n) q (k - i - l) *
              TauCeti.qPochhammer (d * q ^ i * x) q l /
              TauCeti.qPochhammer (c * q ^ (n + i) * x) q l) *
            c ^ l * d ^ (k - i - l) := by
  have hinv_eq : (fun t ↦
      (TauCeti.qPochhammer (c * t) q n * TauCeti.qPochhammer (d * t) q n)⁻¹) =
      fun t ↦ (TauCeti.qPochhammer (c * t) q n)⁻¹ * (TauCeti.qPochhammer (d * t) q n)⁻¹ :=
    funext fun t ↦ mul_inv _ _
  have hqix : q ^ i * x ≠ 0 := mul_ne_zero (pow_ne_zero i hq) hx
  rw [hinv_eq, qDiffOp_iterate_mul q (fun t ↦ (TauCeti.qPochhammer (c * t) q n)⁻¹)
    (fun t ↦ (TauCeti.qPochhammer (d * t) q n)⁻¹) (k - i) hqix hq, Finset.mul_sum]
  have hcqi_n : TauCeti.qPochhammer (c * q ^ i * x) q n ≠ 0 := by
    have hadd := TauCeti.qPochhammer_add (c * x) q i (k - i + n)
    rw [show i + (k - i + n) = n + k by omega] at hadd
    rw [hadd] at hcx
    have hr := right_ne_zero_of_mul hcx
    rw [show c * x * q ^ i = c * q ^ i * x by ring] at hr
    exact qPochhammer_ne_zero_of_le (Nat.le_add_left n (k - i)) hr
  have hdqi_nk : TauCeti.qPochhammer (d * q ^ i * x) q (n + (k - i)) ≠ 0 := by
    have hadd := TauCeti.qPochhammer_add (d * x) q i (n + (k - i))
    rw [show i + (n + (k - i)) = n + k by omega] at hadd
    rw [hadd] at hdx
    simpa only [show d * x * q ^ i = d * q ^ i * x by ring] using right_ne_zero_of_mul hdx
  have hdqi_n : TauCeti.qPochhammer (d * q ^ i * x) q n ≠ 0 :=
    qPochhammer_ne_zero_of_le (Nat.le_add_right n (k - i)) hdqi_nk
  have hdqni_ki : TauCeti.qPochhammer (d * q ^ (n + i) * x) q (k - i) ≠ 0 := by
    have hadd := TauCeti.qPochhammer_add (d * q ^ i * x) q n (k - i)
    rw [hadd] at hdqi_nk
    simpa only [show d * q ^ i * x * q ^ n = d * q ^ (n + i) * x by
      rw [pow_add]; ring] using right_ne_zero_of_mul hdqi_nk
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  rw [Finset.mem_range] at hl
  have hcl : TauCeti.qPochhammer (c * (q ^ i * x)) q (l + n) ≠ 0 := by
    have hle : TauCeti.qPochhammer (c * x) q (i + (l + n)) ≠ 0 :=
      qPochhammer_ne_zero_of_le (by omega) hcx
    rw [TauCeti.qPochhammer_add] at hle
    simpa only [show c * x * q ^ i = c * (q ^ i * x) by ring] using right_ne_zero_of_mul hle
  have hdl : TauCeti.qPochhammer (d * (q ^ l * (q ^ i * x))) q (k - i - l + n) ≠ 0 := by
    have hadd := TauCeti.qPochhammer_add (d * x) q (i + l) (k - i - l + n)
    rw [show i + l + (k - i - l + n) = n + k by omega] at hadd
    rw [hadd] at hdx
    simpa only [show d * x * q ^ (i + l) = d * (q ^ l * (q ^ i * x)) by
      rw [pow_add]; ring] using right_ne_zero_of_mul hdx
  have hcqnl : TauCeti.qPochhammer (c * q ^ (n + i) * x) q l ≠ 0 := by
    have hadd := TauCeti.qPochhammer_add (c * q ^ i * x) q n l
    rw [show n + l = l + n by omega, show c * q ^ i * x = c * (q ^ i * x) by ring] at hadd
    rw [hadd] at hcl
    simpa only [show c * (q ^ i * x) * q ^ n = c * q ^ (n + i) * x by
      rw [pow_add]; ring] using right_ne_zero_of_mul hcl
  have hdql : TauCeti.qPochhammer (d * q ^ i * x) q l ≠ 0 :=
    qPochhammer_ne_zero_of_le (by omega) hdqi_nk
  have hcexp : TauCeti.qPochhammer (c * (q ^ i * x)) q (l + n) =
      TauCeti.qPochhammer (c * q ^ i * x) q n *
        TauCeti.qPochhammer (c * q ^ (n + i) * x) q l := by
    rw [show l + n = n + l by omega, TauCeti.qPochhammer_add]
    congr 2
    · ring
    · rw [pow_add]; ring
  have hdexp : TauCeti.qPochhammer (d * q ^ i * x) q l *
      TauCeti.qPochhammer (d * (q ^ l * (q ^ i * x))) q (k - i - l + n) =
      TauCeti.qPochhammer (d * q ^ i * x) q n *
        TauCeti.qPochhammer (d * q ^ (n + i) * x) q (k - i) := by
    have h1 := TauCeti.qPochhammer_add (d * q ^ i * x) q l (k - i - l + n)
    have h2 := TauCeti.qPochhammer_add (d * q ^ i * x) q n (k - i)
    rw [show l + (k - i - l + n) = n + (k - i) by omega,
      show d * q ^ i * x * q ^ l = d * (q ^ l * (q ^ i * x)) by ring] at h1
    rw [show d * q ^ i * x * q ^ n = d * q ^ (n + i) * x by rw [pow_add]; ring] at h2
    rw [← h1, h2]
  have hdinv : (TauCeti.qPochhammer (d * (q ^ l * (q ^ i * x))) q (k - i - l + n))⁻¹ =
      TauCeti.qPochhammer (d * q ^ i * x) q l /
        (TauCeti.qPochhammer (d * q ^ i * x) q n *
          TauCeti.qPochhammer (d * q ^ (n + i) * x) q (k - i)) := by
    rw [← hdexp, ← div_div, div_self hdql, one_div]
  rw [qDiffOp_iterate_qPochhammer_inv c q l n hcl,
    qDiffOp_iterate_qPochhammer_inv d q (k - i - l) n hdl, hcexp,
    div_eq_mul_inv (TauCeti.qPochhammer (q ^ n) q (k - i - l) * d ^ (k - i - l)), hdinv]
  field_simp [hcqi_n, hcqnl, hdqi_n, hdqni_ki]

/-- **Theorem 5** (`main.tex:254-260`): for $k \le n$, $x \ne 0$, $q \ne 0$, $(q; q)_n \ne 0$,
$(a x; q)_k \ne 0$, $(b x; q)_k \ne 0$, $(c x; q)_{n + k} \ne 0$, and $(d x; q)_{n + k} \ne 0$,
$$D_q^k\left\{\frac{(a t, b t; q)_n}{(c t, d t; q)_n}\right\}(x) = \dots$$ -/
theorem qDiffOp_iterate_qPochhammer_mul_div (a b c d q : 𝕜) {n k : ℕ} (hkn : k ≤ n)
    {x : 𝕜} (hx : x ≠ 0) (hq : q ≠ 0)
    (hqn : TauCeti.qPochhammer q q n ≠ 0)
    (hax : TauCeti.qPochhammer (a * x) q k ≠ 0)
    (hbx : TauCeti.qPochhammer (b * x) q k ≠ 0)
    (hcx : TauCeti.qPochhammer (c * x) q (n + k) ≠ 0)
    (hdx : TauCeti.qPochhammer (d * x) q (n + k) ≠ 0) :
    (qDiffOp q)^[k] (fun t ↦
        (TauCeti.qPochhammer (a * t) q n * TauCeti.qPochhammer (b * t) q n) /
        (TauCeti.qPochhammer (c * t) q n * TauCeti.qPochhammer (d * t) q n)) x =
      TauCeti.qPochhammer q q n ^ 2 *
        (TauCeti.qPochhammer (a * x) q n * TauCeti.qPochhammer (b * x) q n) *
        ∑ i ∈ Finset.range (k + 1),
          QAnalogue.qBinom q k i * (q ^ (i.choose 2) / TauCeti.qPochhammer (b * x) q i) *
            (∑ j ∈ Finset.range (i + 1),
              QAnalogue.qBinom q i j * q ^ ((j : ℤ) * ((j : ℤ) - i)) *
                ((-a) ^ j / TauCeti.qPochhammer q q (n - j)) *
                ((-b) ^ (i - j) / TauCeti.qPochhammer q q (n - i + j)) *
                (TauCeti.qPochhammer (b * q ^ n * x) q j / TauCeti.qPochhammer (a * x) q j)) *
            ((TauCeti.qPochhammer (c * q ^ i * x) q n *
                TauCeti.qPochhammer (d * q ^ i * x) q n *
                TauCeti.qPochhammer (d * q ^ (n + i) * x) q (k - i))⁻¹ *
              ∑ l ∈ Finset.range (k - i + 1),
                QAnalogue.qBinom q (k - i) l *
                  (TauCeti.qPochhammer (q ^ n) q l *
                    TauCeti.qPochhammer (q ^ n) q (k - i - l) *
                    TauCeti.qPochhammer (d * q ^ i * x) q l /
                    TauCeti.qPochhammer (c * q ^ (n + i) * x) q l) *
                  c ^ l * d ^ (k - i - l)) := by
  rw [show (fun t ↦ (TauCeti.qPochhammer (a * t) q n * TauCeti.qPochhammer (b * t) q n) /
      (TauCeti.qPochhammer (c * t) q n * TauCeti.qPochhammer (d * t) q n)) =
      fun t ↦ (TauCeti.qPochhammer (a * t) q n * TauCeti.qPochhammer (b * t) q n) *
        (TauCeti.qPochhammer (c * t) q n * TauCeti.qPochhammer (d * t) q n)⁻¹ from
          funext fun _ ↦ div_eq_mul_inv _ _,
    qDiffOp_iterate_mul q
      (fun t ↦ TauCeti.qPochhammer (a * t) q n * TauCeti.qPochhammer (b * t) q n)
      (fun t ↦ (TauCeti.qPochhammer (c * t) q n * TauCeti.qPochhammer (d * t) q n)⁻¹) k hx hq,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [Finset.mem_range] at hi
  have hik : i ≤ k := by omega
  rw [qDiffOp_iterate_qPochhammer_mul_pair a b q hik hkn hx hq hqn hax hbx,
    qDiffOp_iterate_qPochhammer_mul_inv_pair c d q n k i hik hx hq hcx hdx]
  ring

section InfinitePochhammer

variable [CompleteSpace 𝕜]

/-- Single $q$-derivative of the infinite $q$-Pochhammer symbol $(a t; q)_\infty$ for
$\lVert q \rVert < 1$ and $x \ne 0$. -/
theorem qDiffOp_qPochhammerInf (a : 𝕜) {q : 𝕜} (hq : ‖q‖ < 1) {x : 𝕜} (hx : x ≠ 0) :
    qDiffOp q (fun t ↦ TauCeti.qPochhammerInf (a * t) q) x =
      -a * TauCeti.qPochhammerInf (a * q * x) q := by
  rw [qDiffOp_of_ne_zero hx, TauCeti.qPochhammerInf_eq_mul_shift hq (a * x),
    show a * (q * x) = a * x * q by ring, show a * q * x = a * x * q by ring]
  field_simp [hx]
  ring

/-- Iterated $q$-derivative of the infinite $q$-Pochhammer symbol $(a t; q)_\infty$ for
$\lVert q \rVert < 1$ and $x \ne 0$:
$D_q^k\big(t \mapsto (a t; q)_\infty\big)(x) = (-a)^k q^{\binom{k}{2}} (a q^k x; q)_\infty$. -/
theorem qDiffOp_iterate_qPochhammerInf (a : 𝕜) {q : 𝕜} (hq : ‖q‖ < 1) (k : ℕ)
    {x : 𝕜} (hx : x ≠ 0) :
    (qDiffOp q)^[k] (fun t ↦ TauCeti.qPochhammerInf (a * t) q) x =
      (-a) ^ k * q ^ (k.choose 2) * TauCeti.qPochhammerInf (a * q ^ k * x) q := by
  by_cases hq0 : q = 0
  · subst hq0
    have heq : (fun t : 𝕜 ↦ TauCeti.qPochhammerInf (a * t) 0) = fun t ↦ 1 - a * t :=
      funext fun t ↦ TauCeti.qPochhammerInf_zero_right (a * t)
    rw [heq]
    rcases k with _ | _ | k
    · simp
    · have hch1 : (0 + 1 : ℕ).choose 2 = 0 := rfl
      rw [Function.iterate_one, qDiffOp_of_ne_zero hx, hch1, zero_add]
      simp only [zero_mul, mul_zero, sub_zero, pow_zero, pow_one, mul_one,
        TauCeti.qPochhammerInf_zero_right]
      field_simp [hx]
      ring
    · have h1 : qDiffOp (0 : 𝕜) (fun t ↦ 1 - a * t) = fun _ ↦ -a := by
        ext t
        by_cases ht : t = 0
        · subst ht
          rw [qDiffOp_zero, sub_zero, one_mul]
          have hd : HasDerivAt (fun s : 𝕜 ↦ 1 - a * s) (-a) 0 := by
            simpa using (hasDerivAt_const (0 : 𝕜) (1 : 𝕜)).fun_sub
              ((hasDerivAt_id (0 : 𝕜)).const_mul a)
          exact hd.deriv
        · rw [qDiffOp_of_ne_zero ht, zero_mul, show 1 - a * (0 : 𝕜) = 1 from by simp]
          field_simp [ht]
          ring
      rw [Function.iterate_succ_apply, h1, qDiffOp_iterate_const_of_one_le 0 (-a) (by omega) x]
      have hpos : 0 < (k + 2).choose 2 := by
        rw [Nat.choose_two_right]
        have hm : 2 ≤ (k + 2) * (k + 2 - 1) := by cases k <;> simp; nlinarith
        exact Nat.div_pos hm (by norm_num)
      rw [zero_pow hpos.ne', mul_zero, zero_mul]
  · induction k generalizing x with
    | zero => simp
    | succ k ih =>
      have hch : (k + 1).choose 2 = k.choose 2 + k := by
        rw [Nat.choose_succ_succ' k 1, Nat.choose_one_right, add_comm]
      rw [Function.iterate_succ_apply', qDiffOp_of_ne_zero hx, ih hx, ih (mul_ne_zero hq0 hx),
        TauCeti.qPochhammerInf_eq_mul_shift hq (a * q ^ k * x),
        show a * q ^ k * (q * x) = a * q ^ k * x * q by ring,
        show a * q ^ (k + 1) * x = a * q ^ k * x * q by rw [pow_succ']; ring,
        hch, pow_add q (k.choose 2) k, pow_succ (-a) k]
      field_simp [hx]
      ring

omit [CompleteSpace 𝕜] in
private lemma qDiffOp_iterate_qPochhammerInf_inv_zero_base (c : 𝕜) (k : ℕ) :
    ((qDiffOp (0 : 𝕜))^[k] (fun t ↦ (TauCeti.qPochhammerInf (c * t) 0)⁻¹) =ᶠ[nhds (0 : 𝕜)]
        fun t ↦ c ^ k / (1 - c * t)) ∧
      (∀ x : 𝕜, 1 - c * x ≠ 0 →
        (qDiffOp (0 : 𝕜))^[k] (fun t ↦ (TauCeti.qPochhammerInf (c * t) 0)⁻¹) x =
          c ^ k / (1 - c * x)) := by
  have heq : (fun t : 𝕜 ↦ (TauCeti.qPochhammerInf (c * t) 0)⁻¹) = fun t ↦ (1 - c * t)⁻¹ :=
    funext fun t ↦ by rw [TauCeti.qPochhammerInf_zero_right]
  rw [heq]
  exact qDiffOp_iterate_one_sub_inv_zero_base c k

/-- Iterated $q$-derivative of the reciprocal infinite $q$-Pochhammer symbol
$(c t; q)_\infty^{-1}$ for $\lVert q \rVert < 1$, $x \ne 0$, and $(c x; q)_\infty \ne 0$:
$$D_q^k\left(\frac{1}{(c t; q)_\infty}\right)(x) = \frac{c^k}{(c x; q)_\infty}.$$ -/
theorem qDiffOp_iterate_qPochhammerInf_inv (c : 𝕜) {q : 𝕜} (hq : ‖q‖ < 1) (k : ℕ)
    {x : 𝕜} (hx : x ≠ 0) (hcx : TauCeti.qPochhammerInf (c * x) q ≠ 0) :
    (qDiffOp q)^[k] (fun t ↦ (TauCeti.qPochhammerInf (c * t) q)⁻¹) x =
      c ^ k / TauCeti.qPochhammerInf (c * x) q := by
  by_cases hq0 : q = 0
  · subst hq0
    have hcx' : 1 - c * x ≠ 0 := by simpa [TauCeti.qPochhammerInf_zero_right] using hcx
    simpa [TauCeti.qPochhammerInf_zero_right] using
      (qDiffOp_iterate_qPochhammerInf_inv_zero_base c k).2 x hcx'
  · induction k generalizing x with
    | zero => simp [div_eq_mul_inv]
    | succ k ih =>
      have hshift := TauCeti.qPochhammerInf_eq_mul_shift hq (c * x)
      rw [show c * x * q = c * (q * x) by ring] at hshift
      have hcxq : TauCeti.qPochhammerInf (c * (q * x)) q ≠ 0 := by
        rw [hshift] at hcx
        exact right_ne_zero_of_mul hcx
      rw [Function.iterate_succ_apply', qDiffOp_of_ne_zero hx, ih hx hcx,
        ih (mul_ne_zero hq0 hx) hcxq, hshift, pow_succ]
      field_simp
        [hx, hcxq, show 1 - c * x ≠ 0 by rw [hshift] at hcx; exact left_ne_zero_of_mul hcx]
      ring

private lemma qDiffOp_iterate_qPochhammerInf_mul_pair (a b : 𝕜) {q : 𝕜} (hq1 : ‖q‖ < 1)
    (hq0 : q ≠ 0) {k i : ℕ} (hik : i ≤ k) {x : 𝕜} (hx : x ≠ 0)
    (hax : TauCeti.qPochhammer (a * x) q k ≠ 0)
    (hbx : TauCeti.qPochhammer (b * x) q k ≠ 0) :
    (qDiffOp q)^[i] (fun t ↦ TauCeti.qPochhammerInf (a * t) q *
        TauCeti.qPochhammerInf (b * t) q) x =
      (TauCeti.qPochhammerInf (a * x) q * TauCeti.qPochhammerInf (b * x) q) *
        (q ^ (i.choose 2) / TauCeti.qPochhammer (b * x) q i) *
        ∑ j ∈ Finset.range (i + 1),
          QAnalogue.qBinom q i j * q ^ ((j : ℤ) * ((j : ℤ) - i)) *
            ((-a) ^ j * (-b) ^ (i - j) / TauCeti.qPochhammer (a * x) q j) := by
  rw [qDiffOp_iterate_mul q (fun t ↦ TauCeti.qPochhammerInf (a * t) q)
    (fun t ↦ TauCeti.qPochhammerInf (b * t) q) i hx hq0, Finset.mul_sum]
  have hbxi : TauCeti.qPochhammer (b * x) q i ≠ 0 := qPochhammer_ne_zero_of_le hik hbx
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [Finset.mem_range] at hj
  have hji : j ≤ i := by omega
  have haxj : TauCeti.qPochhammer (a * x) q j ≠ 0 := qPochhammer_ne_zero_of_le (by omega) hax
  have ha_shift : TauCeti.qPochhammerInf (a * q ^ j * x) q =
      TauCeti.qPochhammerInf (a * x) q / TauCeti.qPochhammer (a * x) q j := by
    have h := TauCeti.qPochhammerInf_eq_qPochhammer_mul hq1 (a * x) j
    rw [show a * x * q ^ j = a * q ^ j * x by ring] at h
    exact eq_div_of_mul_eq haxj (by rw [mul_comm, ← h])
  have hb_shift : TauCeti.qPochhammerInf (b * q ^ (i - j) * (q ^ j * x)) q =
      TauCeti.qPochhammerInf (b * x) q / TauCeti.qPochhammer (b * x) q i := by
    have h := TauCeti.qPochhammerInf_eq_qPochhammer_mul hq1 (b * x) i
    have heq : b * x * q ^ i = b * q ^ (i - j) * (q ^ j * x) := by
      have hp : q ^ i = q ^ (i - j) * q ^ j := by rw [← pow_add, Nat.sub_add_cancel hji]
      rw [hp]; ring
    rw [heq] at h
    exact eq_div_of_mul_eq hbxi (by rw [mul_comm, ← h])
  have hqpow : q ^ (j.choose 2) * q ^ ((i - j).choose 2) =
      q ^ (i.choose 2) * q ^ ((j : ℤ) * ((j : ℤ) - i)) := by
    rw [← zpow_natCast q (j.choose 2), ← zpow_natCast q ((i - j).choose 2),
      ← zpow_natCast q (i.choose 2), ← zpow_add₀ hq0, ← zpow_add₀ hq0,
      choose_two_add_sub_eq_int hji]
  rw [qDiffOp_iterate_qPochhammerInf a hq1 j hx,
    qDiffOp_iterate_qPochhammerInf b hq1 (i - j) (mul_ne_zero (pow_ne_zero j hq0) hx),
    ha_shift, hb_shift]
  have hmul_q : (-a) ^ j * q ^ j.choose 2 *
      (TauCeti.qPochhammerInf (a * x) q / TauCeti.qPochhammer (a * x) q j) *
      ((-b) ^ (i - j) * q ^ (i - j).choose 2 *
        (TauCeti.qPochhammerInf (b * x) q / TauCeti.qPochhammer (b * x) q i)) =
      (-a) ^ j * (-b) ^ (i - j) * (q ^ (j.choose 2) * q ^ ((i - j).choose 2)) *
        (TauCeti.qPochhammerInf (a * x) q * TauCeti.qPochhammerInf (b * x) q /
          (TauCeti.qPochhammer (a * x) q j * TauCeti.qPochhammer (b * x) q i)) := by
    field_simp [haxj, hbxi]
  rw [mul_assoc (QAnalogue.qBinom q i j), hmul_q, hqpow]
  field_simp [haxj, hbxi]

private lemma qDiffOp_iterate_qPochhammerInf_mul_inv_pair (c d : 𝕜) {q : 𝕜} (hq1 : ‖q‖ < 1)
    (hq0 : q ≠ 0) (k i : ℕ) {x : 𝕜} (hx : x ≠ 0)
    (hcx : TauCeti.qPochhammerInf (c * x) q ≠ 0)
    (hdx : TauCeti.qPochhammerInf (d * x) q ≠ 0) :
    (qDiffOp q)^[k - i] (fun t ↦
        (TauCeti.qPochhammerInf (c * t) q * TauCeti.qPochhammerInf (d * t) q)⁻¹) (q ^ i * x) =
      (TauCeti.qPochhammer (c * x) q i * TauCeti.qPochhammer (d * x) q i /
          (TauCeti.qPochhammerInf (c * x) q * TauCeti.qPochhammerInf (d * x) q)) *
        ∑ l ∈ Finset.range (k - i + 1),
          QAnalogue.qBinom q (k - i) l *
            TauCeti.qPochhammer (d * q ^ i * x) q l * c ^ l * d ^ (k - i - l) := by
  have hinv_eq : (fun t ↦
      (TauCeti.qPochhammerInf (c * t) q * TauCeti.qPochhammerInf (d * t) q)⁻¹) =
      fun t ↦ (TauCeti.qPochhammerInf (c * t) q)⁻¹ * (TauCeti.qPochhammerInf (d * t) q)⁻¹ :=
    funext fun t ↦ mul_inv _ _
  have hqix : q ^ i * x ≠ 0 := mul_ne_zero (pow_ne_zero i hq0) hx
  rw [hinv_eq, qDiffOp_iterate_mul q (fun t ↦ (TauCeti.qPochhammerInf (c * t) q)⁻¹)
    (fun t ↦ (TauCeti.qPochhammerInf (d * t) q)⁻¹) (k - i) hqix hq0, Finset.mul_sum]
  have hc_fac := TauCeti.qPochhammerInf_eq_qPochhammer_mul hq1 (c * x) i
  rw [show c * x * q ^ i = c * (q ^ i * x) by ring] at hc_fac
  have hcqi_inf : TauCeti.qPochhammerInf (c * (q ^ i * x)) q ≠ 0 := by
    rw [hc_fac] at hcx; exact right_ne_zero_of_mul hcx
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  have hd_fac := TauCeti.qPochhammerInf_eq_qPochhammer_mul hq1 (d * x) (i + l)
  rw [show d * x * q ^ (i + l) = d * (q ^ l * (q ^ i * x)) by rw [pow_add]; ring] at hd_fac
  have hdql_inf : TauCeti.qPochhammerInf (d * (q ^ l * (q ^ i * x))) q ≠ 0 := by
    rw [hd_fac] at hdx; exact right_ne_zero_of_mul hdx
  have hqilx : q ^ l * (q ^ i * x) ≠ 0 := mul_ne_zero (pow_ne_zero l hq0) hqix
  rw [qDiffOp_iterate_qPochhammerInf_inv c hq1 l hqix hcqi_inf,
    qDiffOp_iterate_qPochhammerInf_inv d hq1 (k - i - l) hqilx hdql_inf]
  have hcinv : (TauCeti.qPochhammerInf (c * (q ^ i * x)) q)⁻¹ =
      TauCeti.qPochhammer (c * x) q i / TauCeti.qPochhammerInf (c * x) q := by
    rw [hc_fac, ← div_div, div_self (left_ne_zero_of_mul (hc_fac ▸ hcx)), one_div]
  have hdinv : (TauCeti.qPochhammerInf (d * (q ^ l * (q ^ i * x))) q)⁻¹ =
      TauCeti.qPochhammer (d * x) q i * TauCeti.qPochhammer (d * q ^ i * x) q l /
        TauCeti.qPochhammerInf (d * x) q := by
    have hadd := TauCeti.qPochhammer_add (d * x) q i l
    rw [show d * x * q ^ i = d * q ^ i * x by ring] at hadd
    rw [hd_fac, hadd, ← div_div, div_self (hadd ▸ left_ne_zero_of_mul (hd_fac ▸ hdx)), one_div]
  rw [div_eq_mul_inv (c ^ l), div_eq_mul_inv (d ^ (k - i - l)), hcinv, hdinv]
  field_simp [hcx, hdx]

/-- Infinite $n \to \infty$ ratio formula (`main.tex:270-274`): for $\lVert q \rVert < 1$,
$q \ne 0$, $x \ne 0$, $(a x; q)_k \ne 0$, $(b x; q)_k \ne 0$, $(c x; q)_\infty \ne 0$, and
$(d x; q)_\infty \ne 0$,
$$D_q^k\left\{\frac{(a t, b t; q)_\infty}{(c t, d t; q)_\infty}\right\}(x) = \dots$$ -/
theorem qDiffOp_iterate_qPochhammerInf_mul_div (a b c d : 𝕜) {q : 𝕜}
    (hq1 : ‖q‖ < 1) (hq0 : q ≠ 0) (k : ℕ) {x : 𝕜} (hx : x ≠ 0)
    (hax : TauCeti.qPochhammer (a * x) q k ≠ 0)
    (hbx : TauCeti.qPochhammer (b * x) q k ≠ 0)
    (hcx : TauCeti.qPochhammerInf (c * x) q ≠ 0)
    (hdx : TauCeti.qPochhammerInf (d * x) q ≠ 0) :
    (qDiffOp q)^[k] (fun t ↦
        (TauCeti.qPochhammerInf (a * t) q * TauCeti.qPochhammerInf (b * t) q) /
        (TauCeti.qPochhammerInf (c * t) q * TauCeti.qPochhammerInf (d * t) q)) x =
      (TauCeti.qPochhammerInf (a * x) q * TauCeti.qPochhammerInf (b * x) q /
        (TauCeti.qPochhammerInf (c * x) q * TauCeti.qPochhammerInf (d * x) q)) *
        ∑ i ∈ Finset.range (k + 1),
          QAnalogue.qBinom q k i *
            (q ^ (i.choose 2) *
              (TauCeti.qPochhammer (c * x) q i * TauCeti.qPochhammer (d * x) q i) /
              TauCeti.qPochhammer (b * x) q i) *
            (∑ j ∈ Finset.range (i + 1),
              QAnalogue.qBinom q i j * q ^ ((j : ℤ) * ((j : ℤ) - i)) *
                ((-a) ^ j * (-b) ^ (i - j) / TauCeti.qPochhammer (a * x) q j)) *
            (∑ l ∈ Finset.range (k - i + 1),
              QAnalogue.qBinom q (k - i) l *
                TauCeti.qPochhammer (d * q ^ i * x) q l * c ^ l * d ^ (k - i - l)) := by
  rw [show (fun t ↦ (TauCeti.qPochhammerInf (a * t) q * TauCeti.qPochhammerInf (b * t) q) /
      (TauCeti.qPochhammerInf (c * t) q * TauCeti.qPochhammerInf (d * t) q)) =
      fun t ↦ (TauCeti.qPochhammerInf (a * t) q * TauCeti.qPochhammerInf (b * t) q) *
        (TauCeti.qPochhammerInf (c * t) q * TauCeti.qPochhammerInf (d * t) q)⁻¹ from
          funext fun _ ↦ div_eq_mul_inv _ _,
    qDiffOp_iterate_mul q
      (fun t ↦ TauCeti.qPochhammerInf (a * t) q * TauCeti.qPochhammerInf (b * t) q)
      (fun t ↦ (TauCeti.qPochhammerInf (c * t) q * TauCeti.qPochhammerInf (d * t) q)⁻¹) k hx hq0,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [Finset.mem_range] at hi
  have hik : i ≤ k := by omega
  rw [qDiffOp_iterate_qPochhammerInf_mul_pair a b hq1 hq0 hik hx hax hbx,
    qDiffOp_iterate_qPochhammerInf_mul_inv_pair c d hq1 hq0 k i hx hcx hdx]
  ring

end InfinitePochhammer

end TheoremFiveAndInfinite

/-! ### Section 3: Repaired Theorems 6--7 and ${}_2\phi_1$ parameter $q$-derivatives -/

section ParameterDerivatives

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]

private lemma deformedBasicHypergeomTerm_alg {K : Type*} [Field K]
    (u1 u2 d1 qdn Pa0 Pa Pb0 Pb omq Pq2 Pqn Pqk Pqk1n Pck1 Pck1n R zn z1 : K)
    (homq : omq ≠ 0) (hPq2 : Pq2 ≠ 0) (hPqn : Pqn ≠ 0)
    (hPck1 : Pck1 ≠ 0) (hPck1n : Pck1n ≠ 0) (hPb0 : Pb0 ≠ 0) (hPb : Pb ≠ 0) :
    (u1 * u2) * ((Pa0 * Pa) / ((omq * Pq2) * (Pb0 * Pb))) * ((d1 * qdn) * R) * (zn * z1) *
        ((Pqk * Pqk1n / Pqn) / (Pck1 * Pck1n)) =
      (d1 * Pa0 * Pqk * z1 / (Pck1 * omq * Pb0)) *
        (u1 * ((Pa * Pqk1n) / (Pqn * (Pck1n * (Pb * Pq2))) * R * (qdn * u2 * zn))) := by
  field_simp [homq, hPq2, hPqn, hPck1, hPck1n, hPb0, hPb]

omit [CompleteSpace 𝕜] in
private lemma qDiffOp_iterate_deformedBasicHypergeomTerm {r s : ℕ} (a : Fin r → 𝕜)
    (b : Fin s → 𝕜) {c₁ q u z : 𝕜} {k : ℕ} (hk : 1 ≤ k) (hq1 : ‖q‖ < 1)
    (hc₁ : ∀ m : ℕ, c₁ * q ^ m ≠ 1) (hb : ∀ j : Fin s, ∀ m : ℕ, b j * q ^ m ≠ 1) :
    (qDiffOp q)^[k] (fun t ↦
        QCalculus.deformedBasicHypergeomTerm a (Fin.cons t b) q u z 0) c₁ = 0 ∧
    ∀ n : ℕ,
      (qDiffOp q)^[k] (fun t ↦
          QCalculus.deformedBasicHypergeomTerm a (Fin.cons t b) q u z (n + 1)) c₁ =
        ((-1 : 𝕜) ^ ((2 : ℤ) + s - r) * (∏ i : Fin r, (1 - a i)) *
            TauCeti.qPochhammer q q k * z /
            (TauCeti.qPochhammer c₁ q (k + 1) * (1 - q) * ∏ j : Fin s, (1 - b j))) *
          QCalculus.deformedBasicHypergeomTerm
            (Fin.snoc (fun i ↦ a i * q) (q ^ (k + 1)))
            (Fin.cons (c₁ * q ^ (k + 1)) (Fin.snoc (fun j ↦ b j * q) (q ^ 2)))
            q u (q ^ ((2 : ℤ) + s - r) * u * z) n := by
  have hsplit : ∀ (m : ℕ) (t : 𝕜),
      QCalculus.deformedBasicHypergeomTerm a (Fin.cons t b) q u z m =
        (u ^ (m.choose 2) *
          ((∏ i : Fin r, TauCeti.qPochhammer (a i) q m) /
            (TauCeti.qPochhammer q q m * ∏ j : Fin s, TauCeti.qPochhammer (b j) q m)) *
          ((-1 : 𝕜) ^ m * q ^ (m.choose 2)) ^ ((2 : ℤ) + s - r) * z ^ m) *
          (TauCeti.qPochhammer (1 * t) q m)⁻¹ := fun m t ↦ by
    rw [QCalculus.deformedBasicHypergeomTerm_def, QCalculus.basicHypergeomTerm_def,
      Fin.prod_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, one_mul]
    have hexp : ((1 : ℤ) + ((s + 1 : ℕ) : ℤ) - (r : ℤ)) = (2 : ℤ) + s - r := by
      push_cast; ring
    rw [hexp, div_eq_mul_inv, mul_inv, mul_inv]
    ring
  have hzero : (qDiffOp q)^[k] (fun t ↦
      QCalculus.deformedBasicHypergeomTerm a (Fin.cons t b) q u z 0) c₁ = 0 := by
    rw [show (fun t ↦ QCalculus.deformedBasicHypergeomTerm a (Fin.cons t b) q u z 0) =
      fun _ ↦ 1 from funext fun t ↦ QCalculus.deformedBasicHypergeomTerm_zero a _ q u z]
    exact qDiffOp_iterate_const_of_one_le q 1 hk c₁
  refine ⟨hzero, fun n ↦ ?_⟩
  have hfun : (fun t ↦ QCalculus.deformedBasicHypergeomTerm a (Fin.cons t b) q u z (n + 1)) =
      fun t ↦ (u ^ ((n + 1).choose 2) *
        ((∏ i : Fin r, TauCeti.qPochhammer (a i) q (n + 1)) /
          (TauCeti.qPochhammer q q (n + 1) *
            ∏ j : Fin s, TauCeti.qPochhammer (b j) q (n + 1))) *
        ((-1 : 𝕜) ^ (n + 1) * q ^ ((n + 1).choose 2)) ^ ((2 : ℤ) + s - r) * z ^ (n + 1)) *
        (TauCeti.qPochhammer (1 * t) q (n + 1))⁻¹ :=
    funext fun t ↦ hsplit (n + 1) t
  have hcne : TauCeti.qPochhammer (1 * c₁) q (k + (n + 1)) ≠ 0 := by
    rw [TauCeti.qPochhammer_ne_zero_iff]
    intro m _ h1
    rw [one_mul] at h1
    exact hc₁ m h1
  rw [hfun, qDiffOp_iterate_const_mul, qDiffOp_iterate_qPochhammer_inv 1 q k (n + 1) hcne,
    one_pow, mul_one, one_mul]
  have hexp_rhs : ((1 : ℤ) + ((s + 2 : ℕ) : ℤ) - ((r + 1 : ℕ) : ℤ)) = (2 : ℤ) + s - r := by
    push_cast; ring
  have hch : (n + 1).choose 2 = n.choose 2 + n := by
    rw [Nat.choose_succ_succ' n 1, Nat.choose_one_right, add_comm]
  have hpow_d : ((-1 : 𝕜) ^ (n + 1) * q ^ ((n + 1).choose 2)) ^ ((2 : ℤ) + s - r) =
      ((-1 : 𝕜) ^ ((2 : ℤ) + s - r) * (q ^ ((2 : ℤ) + s - r)) ^ n) *
        ((-1 : 𝕜) ^ n * q ^ (n.choose 2)) ^ ((2 : ℤ) + s - r) := by
    rw [hch, pow_add q (n.choose 2) n, pow_succ (-1 : 𝕜) n,
      show ((-1 : 𝕜) ^ n * -1) * (q ^ (n.choose 2) * q ^ n) =
        ((-1 : 𝕜) * q ^ n) * ((-1 : 𝕜) ^ n * q ^ (n.choose 2)) by ring,
      mul_zpow, mul_zpow]
    congr 1
    rw [← zpow_natCast q n, ← zpow_mul, mul_comm (n : ℤ) ((2 : ℤ) + s - r),
      zpow_mul, zpow_natCast]
  have hproda : (∏ i : Fin r, TauCeti.qPochhammer (a i) q (n + 1)) =
      (∏ i : Fin r, (1 - a i)) * ∏ i : Fin r, TauCeti.qPochhammer (a i * q) q n := by
    simp_rw [TauCeti.qPochhammer_succ_left]; exact Finset.prod_mul_distrib
  have hprodb : (∏ j : Fin s, TauCeti.qPochhammer (b j) q (n + 1)) =
      (∏ j : Fin s, (1 - b j)) * ∏ j : Fin s, TauCeti.qPochhammer (b j * q) q n := by
    simp_rw [TauCeti.qPochhammer_succ_left]; exact Finset.prod_mul_distrib
  have hqq : TauCeti.qPochhammer q q (n + 1) = (1 - q) * TauCeti.qPochhammer (q ^ 2) q n := by
    rw [TauCeti.qPochhammer_succ_left, sq]
  have hqn_ne : TauCeti.qPochhammer q q n ≠ 0 :=
    QCalculus.qPochhammer_self_ne_zero_of_norm_lt_one hq1 n
  have hshift_q : TauCeti.qPochhammer (q ^ (n + 1)) q k =
      TauCeti.qPochhammer q q k * TauCeti.qPochhammer (q ^ (k + 1)) q n /
        TauCeti.qPochhammer q q n := by
    have h := qPochhammer_shift_eq_mul_div (a := q) (q := q) (n := n) (k := k) hqn_ne
    rwa [show q * q ^ n = q ^ (n + 1) by rw [pow_succ'],
      show q * q ^ k = q ^ (k + 1) by rw [pow_succ']] at h
  have hc_add : TauCeti.qPochhammer c₁ q (k + (n + 1)) =
      TauCeti.qPochhammer c₁ q (k + 1) * TauCeti.qPochhammer (c₁ * q ^ (k + 1)) q n := by
    rw [show k + (n + 1) = (k + 1) + n by omega, TauCeti.qPochhammer_add]
  have hproda_rhs :
      (∏ i : Fin (r + 1),
        TauCeti.qPochhammer (Fin.snoc (fun i ↦ a i * q) (q ^ (k + 1)) i) q n) =
        (∏ i : Fin r, TauCeti.qPochhammer (a i * q) q n) *
          TauCeti.qPochhammer (q ^ (k + 1)) q n := by
    rw [Fin.prod_univ_castSucc, Fin.snoc_last]
    congr 1; exact Finset.prod_congr rfl fun i _ ↦ by rw [Fin.snoc_castSucc]
  have hprodb_rhs :
      (∏ j : Fin (s + 2),
        TauCeti.qPochhammer
          (Fin.cons (c₁ * q ^ (k + 1)) (Fin.snoc (fun j ↦ b j * q) (q ^ 2)) j) q n) =
        TauCeti.qPochhammer (c₁ * q ^ (k + 1)) q n *
          ((∏ j : Fin s, TauCeti.qPochhammer (b j * q) q n) *
            TauCeti.qPochhammer (q ^ 2) q n) := by
    rw [Fin.prod_univ_succ, Fin.cons_zero]
    congr 1; simp only [Fin.cons_succ]
    rw [Fin.prod_univ_castSucc, Fin.snoc_last]
    congr 1; exact Finset.prod_congr rfl fun j _ ↦ by rw [Fin.snoc_castSucc]
  have h1q : 1 - q ≠ 0 := sub_ne_zero.mpr fun h ↦ by simp [← h] at hq1
  have hq2n : TauCeti.qPochhammer (q ^ 2) q n ≠ 0 := by
    rw [TauCeti.qPochhammer_ne_zero_iff]
    intro m _ hm
    have hlt : ‖q ^ 2 * q ^ m‖ < 1 := by
      rw [← pow_add, norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq1 (by omega)
    rw [hm, norm_one] at hlt; exact lt_irrefl 1 hlt
  have hck1 : TauCeti.qPochhammer c₁ q (k + 1) ≠ 0 := by
    rw [TauCeti.qPochhammer_ne_zero_iff]; exact fun m _ ↦ hc₁ m
  have hck1n : TauCeti.qPochhammer (c₁ * q ^ (k + 1)) q n ≠ 0 := by
    rw [TauCeti.qPochhammer_ne_zero_iff]; intro m _
    rw [mul_assoc, ← pow_add]; exact hc₁ _
  have h1b : (∏ j : Fin s, (1 - b j)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ ↦ sub_ne_zero.mpr (by simpa using (hb j 0).symm)
  have hbq : (∏ j : Fin s, TauCeti.qPochhammer (b j * q) q n) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ ↦ by
      rw [TauCeti.qPochhammer_ne_zero_iff]; intro m _
      rw [mul_assoc, ← pow_succ']; exact hb j _
  rw [QCalculus.deformedBasicHypergeomTerm_def, QCalculus.basicHypergeomTerm_def, hexp_rhs,
    hproda_rhs, hprodb_rhs, hpow_d, hch, pow_add u (n.choose 2) n, hproda, hprodb, hqq,
    pow_succ z n, hshift_q, hc_add, mul_pow, mul_pow]
  exact deformedBasicHypergeomTerm_alg
    (u ^ (n.choose 2)) (u ^ n) ((-1 : 𝕜) ^ ((2 : ℤ) + s - r))
    ((q ^ ((2 : ℤ) + s - r)) ^ n) (∏ i : Fin r, (1 - a i))
    (∏ i : Fin r, TauCeti.qPochhammer (a i * q) q n) (∏ j : Fin s, (1 - b j))
    (∏ j : Fin s, TauCeti.qPochhammer (b j * q) q n) (1 - q)
    (TauCeti.qPochhammer (q ^ 2) q n) (TauCeti.qPochhammer q q n)
    (TauCeti.qPochhammer q q k) (TauCeti.qPochhammer (q ^ (k + 1)) q n)
    (TauCeti.qPochhammer c₁ q (k + 1)) (TauCeti.qPochhammer (c₁ * q ^ (k + 1)) q n)
    (((-1 : 𝕜) ^ n * q ^ (n.choose 2)) ^ ((2 : ℤ) + s - r)) (z ^ n) z
    h1q hq2n hqn_ne hck1 hck1n h1b hbq

/-- **Theorem 6 (repaired)** (`main.tex:278-297`): for $1 \le k$, $c_1 \ne 0$, $q \ne 0$,
$\lVert q \rVert < 1$, nonvanishing denominator parameters, and convergence `hconv`,
$$D_{c_1, q}^k\left\{{}_r\Phi_{s + 1}\left(
\begin{array}{c} a_1, \ldots, a_r \\ c_1, b_1, \ldots, b_s \end{array}; q, u, z
\right)\right\} =
\frac{(-1)^{2 + s - r} \prod_{i = 1}^r (1 - a_i) (q; q)_k z}
{(c_1; q)_{k + 1} (1 - q) \prod_{j = 1}^s (1 - b_j)}
{}_{r + 1}\Phi_{s + 2}\left(
\begin{array}{c} a_1 q, \ldots, a_r q, q^{k + 1} \\
c_1 q^{k + 1}, b_1 q, \ldots, b_s q, q^2 \end{array}; q, u, q^{2 + s - r} u z
\right).$$ -/
theorem qDiffOp_iterate_deformedBasicHypergeom
    {r s : ℕ} (a : Fin r → 𝕜) (b : Fin s → 𝕜) {c₁ q u z : 𝕜} {k : ℕ}
    (hk : 1 ≤ k) (hc₁₀ : c₁ ≠ 0) (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1)
    (hc₁ : ∀ m : ℕ, c₁ * q ^ m ≠ 1) (hb : ∀ j : Fin s, ∀ m : ℕ, b j * q ^ m ≠ 1)
    (hconv : (r ≤ s + 1 ∧ ‖u‖ ≤ 1) ∨ (r = s + 2 ∧ (‖u‖ < 1 ∨ (‖u‖ ≤ 1 ∧ ‖z‖ < 1)))) :
    (qDiffOp q)^[k]
        (fun t ↦ QCalculus.deformedBasicHypergeom a (Fin.cons t b) q u z) c₁ =
      ((-1 : 𝕜) ^ ((2 : ℤ) + s - r) * (∏ i : Fin r, (1 - a i)) *
        TauCeti.qPochhammer q q k * z /
        (TauCeti.qPochhammer c₁ q (k + 1) * (1 - q) * ∏ j : Fin s, (1 - b j))) *
      QCalculus.deformedBasicHypergeom
        (Fin.snoc (fun i ↦ a i * q) (q ^ (k + 1)))
        (Fin.cons (c₁ * q ^ (k + 1)) (Fin.snoc (fun j ↦ b j * q) (q ^ 2)))
        q u (q ^ ((2 : ℤ) + s - r) * u * z) := by
  have hs : ∀ j ≤ k, Summable fun n ↦
      QCalculus.deformedBasicHypergeomTerm a (Fin.cons (q ^ j * c₁) b) q u z n := by
    intro j _
    have hbj : ∀ (j' : Fin (s + 1)) (m : ℕ),
        (Fin.cons (q ^ j * c₁) b : Fin (s + 1) → 𝕜) j' * q ^ m ≠ 1 := by
      intro j' m
      refine Fin.cases ?_ (fun j0 ↦ hb j0 m) j'
      simpa only [Fin.cons_zero, mul_assoc, mul_left_comm (q ^ j) c₁, ← pow_add] using
        hc₁ (j + m)
    rcases hconv with ⟨hrs, hu⟩ | ⟨hrs, huz⟩
    · exact QCalculus.summable_deformedBasicHypergeomTerm_of_le (by omega) a hq1 hu hbj z
    · exact QCalculus.summable_deformedBasicHypergeomTerm_of_eq_succ (by omega) a hq1 hbj huz
  have hfun : (fun t ↦ QCalculus.deformedBasicHypergeom a (Fin.cons t b) q u z) =
      fun t ↦ ∑' n : ℕ, QCalculus.deformedBasicHypergeomTerm a (Fin.cons t b) q u z n :=
    funext fun t ↦ QCalculus.deformedBasicHypergeom_def a (Fin.cons t b) q u z
  rw [hfun, qDiffOp_iterate_tsum q
    (fun n t ↦ QCalculus.deformedBasicHypergeomTerm a (Fin.cons t b) q u z n) k hc₁₀ hq0 hs]
  have hterm := qDiffOp_iterate_deformedBasicHypergeomTerm a b hk hq1 hc₁ hb (u := u) (z := z)
  let P : 𝕜 := (-1 : 𝕜) ^ ((2 : ℤ) + s - r) * (∏ i : Fin r, (1 - a i)) *
    TauCeti.qPochhammer q q k * z /
    (TauCeti.qPochhammer c₁ q (k + 1) * (1 - q) * ∏ j : Fin s, (1 - b j))
  let a' : Fin (r + 1) → 𝕜 := Fin.snoc (fun i ↦ a i * q) (q ^ (k + 1))
  let b' : Fin (s + 2) → 𝕜 := Fin.cons (c₁ * q ^ (k + 1)) (Fin.snoc (fun j ↦ b j * q) (q ^ 2))
  let z' : 𝕜 := q ^ ((2 : ℤ) + s - r) * u * z
  have hb' : ∀ j' : Fin (s + 2), ∀ m : ℕ, b' j' * q ^ m ≠ 1 := by
    intro j' m
    refine Fin.cases ?_ (fun j1 ↦ ?_) j'
    · simpa only [b', Fin.cons_zero, mul_assoc, ← pow_add] using hc₁ (k + 1 + m)
    · refine Fin.lastCases ?_ (fun j0 ↦ ?_) j1
      · simp only [b', Fin.cons_succ, Fin.snoc_last]
        rw [← pow_add]
        intro h1
        have hlt : ‖q ^ (2 + m)‖ < 1 := by
          rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq1 (by omega)
        rw [h1, norm_one] at hlt; exact lt_irrefl 1 hlt
      · simpa only [b', Fin.cons_succ, Fin.snoc_castSucc, mul_assoc, ← pow_succ'] using
          hb j0 (m + 1)
  have hsum_rhs : Summable (QCalculus.deformedBasicHypergeomTerm a' b' q u z') := by
    rcases hconv with ⟨hrs, hu⟩ | ⟨hrs, huz⟩
    · exact QCalculus.summable_deformedBasicHypergeomTerm_of_le (by omega) a' hq1 hu hb' z'
    · have hd0 : ((2 : ℤ) + s - r) = 0 := by omega
      have huz' : ‖u‖ < 1 ∨ (‖u‖ ≤ 1 ∧ ‖z'‖ < 1) := by
        rcases huz with hu | ⟨hu, hz⟩
        · exact Or.inl hu
        · refine Or.inr ⟨hu, ?_⟩
          rw [show z' = u * z by simp only [z', hd0, zpow_zero, one_mul], norm_mul]
          exact (mul_le_of_le_one_left (norm_nonneg z) hu).trans_lt hz
      exact QCalculus.summable_deformedBasicHypergeomTerm_of_eq_succ (by omega) a' hq1 hb' huz'
  have hsum_all : Summable (fun n ↦ (qDiffOp q)^[k]
      (fun t ↦ QCalculus.deformedBasicHypergeomTerm a (Fin.cons t b) q u z n) c₁) :=
    (summable_nat_add_iff 1).mp ((hsum_rhs.mul_left P).congr fun n ↦ (hterm.2 n).symm)
  rw [hsum_all.tsum_eq_zero_add, hterm.1, zero_add, tsum_congr hterm.2, tsum_mul_left,
    ← QCalculus.deformedBasicHypergeom_def]

/-- **Theorem 7 (repaired)** (`main.tex:337-356`): $s = 0$ specialization of
`qDiffOp_iterate_deformedBasicHypergeom` for ${}_r\Phi_1(a; c; q, u, z)$. -/
theorem qDiffOp_iterate_deformedBasicHypergeom_one
    {r : ℕ} (a : Fin r → 𝕜) {c q u z : 𝕜} {k : ℕ}
    (hk : 1 ≤ k) (hc₀ : c ≠ 0) (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1)
    (hc : ∀ m : ℕ, c * q ^ m ≠ 1)
    (hconv : (r ≤ 1 ∧ ‖u‖ ≤ 1) ∨ (r = 2 ∧ (‖u‖ < 1 ∨ (‖u‖ ≤ 1 ∧ ‖z‖ < 1)))) :
    (qDiffOp q)^[k] (fun t ↦ QCalculus.deformedBasicHypergeom a ![t] q u z) c =
      ((-1 : 𝕜) ^ ((2 : ℤ) - r) * (∏ i : Fin r, (1 - a i)) *
        TauCeti.qPochhammer q q k * z /
        (TauCeti.qPochhammer c q (k + 1) * (1 - q))) *
      QCalculus.deformedBasicHypergeom
        (Fin.snoc (fun i ↦ a i * q) (q ^ (k + 1))) ![c * q ^ (k + 1), q ^ 2]
        q u (q ^ ((2 : ℤ) - r) * u * z) := by
  have h := qDiffOp_iterate_deformedBasicHypergeom a (![] : Fin 0 → 𝕜) hk hc₀ hq0 hq1 hc
    (fun j ↦ Fin.elim0 j) (by simpa using hconv)
  have hcons : ∀ t : 𝕜, Fin.cons t (![] : Fin 0 → 𝕜) = ![t] := fun t ↦ by
    ext j; fin_cases j; rfl
  have hcons2 :
      Fin.cons (c * q ^ (k + 1)) (Fin.snoc (fun j : Fin 0 ↦ (![] : Fin 0 → 𝕜) j * q) (q ^ 2)) =
        ![c * q ^ (k + 1), q ^ 2] := by
    ext j; fin_cases j <;> rfl
  simp_rw [hcons] at h
  rw [hcons2] at h
  simpa using h

/-- Specialization ($u = 1$) of `qDiffOp_iterate_deformedBasicHypergeom_one` for
`QCalculus.basicHypergeom a ![t] q z`. -/
theorem qDiffOp_iterate_basicHypergeom_one
    {r : ℕ} (a : Fin r → 𝕜) {c q z : 𝕜} {k : ℕ}
    (hk : 1 ≤ k) (hc₀ : c ≠ 0) (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1)
    (hc : ∀ m : ℕ, c * q ^ m ≠ 1) (hconv : r ≤ 1 ∨ (r = 2 ∧ ‖z‖ < 1)) :
    (qDiffOp q)^[k] (fun t ↦ QCalculus.basicHypergeom a ![t] q z) c =
      ((-1 : 𝕜) ^ ((2 : ℤ) - r) * (∏ i : Fin r, (1 - a i)) *
        TauCeti.qPochhammer q q k * z /
        (TauCeti.qPochhammer c q (k + 1) * (1 - q))) *
      QCalculus.basicHypergeom
        (Fin.snoc (fun i ↦ a i * q) (q ^ (k + 1))) ![c * q ^ (k + 1), q ^ 2]
        q (q ^ ((2 : ℤ) - r) * z) := by
  have hconv' :
      (r ≤ 1 ∧ ‖(1 : 𝕜)‖ ≤ 1) ∨ (r = 2 ∧ (‖(1 : 𝕜)‖ < 1 ∨ (‖(1 : 𝕜)‖ ≤ 1 ∧ ‖z‖ < 1))) := by
    rcases hconv with hr | ⟨rfl, hz⟩
    · exact Or.inl ⟨hr, by simp⟩
    · exact Or.inr ⟨rfl, Or.inr ⟨by simp, hz⟩⟩
  have h := qDiffOp_iterate_deformedBasicHypergeom_one a (u := (1 : 𝕜)) hk hc₀ hq0 hq1 hc hconv'
  simpa only [QCalculus.deformedBasicHypergeom_one_left, mul_one] using h

/-- Specialization ($r = 2, s = 0, u = 1$) for `QCalculus.phi21`:
$$D_{c, q}^k\big({}_2\phi_1(a_1, a_2; c; q, z)\big) =
\frac{(1 - a_1)(1 - a_2)(q; q)_k z}{(c; q)_{k + 1}(1 - q)}
{}_3\phi_2(a_1 q, a_2 q, q^{k + 1}; c q^{k + 1}, q^2; q, z).$$ -/
theorem qDiffOp_iterate_phi21
    (a₁ a₂ : 𝕜) {c q z : 𝕜} {k : ℕ}
    (hk : 1 ≤ k) (hc₀ : c ≠ 0) (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1) (hz : ‖z‖ < 1)
    (hc : ∀ m : ℕ, c * q ^ m ≠ 1) :
    (qDiffOp q)^[k] (fun t ↦ QCalculus.phi21 a₁ a₂ t q z) c =
      ((1 - a₁) * (1 - a₂) * TauCeti.qPochhammer q q k * z /
        (TauCeti.qPochhammer c q (k + 1) * (1 - q))) *
      QCalculus.phi32 (a₁ * q) (a₂ * q) (q ^ (k + 1)) (c * q ^ (k + 1)) (q ^ 2) q z := by
  have h := qDiffOp_iterate_basicHypergeom_one ![a₁, a₂] hk hc₀ hq0 hq1 hc
    (Or.inr ⟨rfl, hz⟩)
  have hphi21 : (fun t ↦ QCalculus.phi21 a₁ a₂ t q z) =
      fun t ↦ QCalculus.basicHypergeom ![a₁, a₂] ![t] q z :=
    funext fun t ↦ QCalculus.phi21_def a₁ a₂ t q z
  have hsnoc : Fin.snoc (fun i : Fin 2 ↦ ![a₁, a₂] i * q) (q ^ (k + 1)) =
      ![a₁ * q, a₂ * q, q ^ (k + 1)] := by
    ext i; fin_cases i <;> rfl
  rw [hphi21, h, hsnoc, QCalculus.phi32_def]
  simp [Fin.prod_univ_two]

end ParameterDerivatives

end Papers.arxiv_2502_20109
