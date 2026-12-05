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

public import PaperLib.Analysis.QCalculus.Deformed
import Mathlib.Analysis.Calculus.Deriv.CompMul
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-!
# $q$-Differential Operators, Deformed $q$-Exponential Operators, and Hypergeometric Shorthands

This module formalizes the foundational operator definitions, algebraic and analytic rules,
iterated $q$-Leibniz rule, deformed $q$-exponential operator, and basic hypergeometric
specializations used throughout our formalization of `arXiv:2502.20109` under standard Lean
axioms.

## Main declarations

* Binomial and $q$-Pochhammer shift identities: `choose_two_add`, `choose_two_sub`,
  `qPochhammer_eq_qPochhammerInf_div`, `qPochhammer_shift_sub_eq_div`,
  `qPochhammer_shift_eq_mul_div`, `qPochhammer_ne_zero_of_le`.
* Paper $q$-differential operator `qDiffOp` (rescaled Jackson derivative
  $(D_q f)(x) = (1 - q)(D_{q,\mathrm{Jackson}} f)(x)$), single-step rules, iterated scaling
  and summation rules, local congruence at zero, and the iterated $q$-Leibniz rules
  `qDiffOp_iterate_mul` and `qDiffOp_iterate_mul_paper`.
* Deformed $q$-exponential operator `deformedQExpOpTerm`, `deformedQExpOp`, together with
  Chen--Liu (`u = 1`) and Saad (`u = q`, `-b`) specializations.
* Basic hypergeometric shorthands `phi22`, `phi33`, `phi43`, `phi44`, and `deformedPhi11`
  wrapping `QCalculus.basicHypergeom` and `QCalculus.deformedBasicHypergeom`.
-/

public section

namespace Papers.arxiv_2502_20109

/-! ### Binomial and $q$-Pochhammer helper identities -/

section CombinatorialHelpers

/-- Additive identity for $\binom{n + k}{2}$. -/
theorem choose_two_add (n k : ℕ) : (n + k).choose 2 = n.choose 2 + k.choose 2 + n * k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← add_assoc, Nat.choose_succ_succ', Nat.choose_succ_succ' k,
      Nat.choose_one_right, Nat.choose_one_right, ih]
    ring

private lemma two_mul_choose_two_int (k : ℕ) :
    2 * (k.choose 2 : ℤ) = (k : ℤ) * ((k : ℤ) - 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.choose_succ_succ', Nat.choose_one_right, Nat.cast_add]; push_cast; linarith

/-- Subtractive integer-cast identity for $\binom{n - k}{2}$ when $k \le n$. -/
theorem choose_two_sub {n k : ℕ} (hkn : k ≤ n) :
    ((n - k).choose 2 : ℤ) = (n.choose 2 : ℤ) + (k.choose 2 : ℤ) + (k : ℤ) * (1 - (n : ℤ)) := by
  have h := choose_two_add (n - k) k
  rw [Nat.sub_add_cancel hkn] at h
  have hz : (n.choose 2 : ℤ) = ((n - k).choose 2 : ℤ) + (k.choose 2 : ℤ) +
      ((n - k : ℕ) : ℤ) * (k : ℤ) := by exact_mod_cast h
  rw [Nat.cast_sub hkn] at hz
  have hk2 := two_mul_choose_two_int k
  linarith

/-- Finite-to-infinite quotient representation of `TauCeti.qPochhammer` when $\lVert q \rVert < 1$
and $(a q^n; q)_\infty \ne 0$. -/
theorem qPochhammer_eq_qPochhammerInf_div {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {a q : 𝕜} (hq : ‖q‖ < 1) {n : ℕ} (hne : TauCeti.qPochhammerInf (a * q ^ n) q ≠ 0) :
    TauCeti.qPochhammer a q n =
      TauCeti.qPochhammerInf a q / TauCeti.qPochhammerInf (a * q ^ n) q :=
  eq_div_of_mul_eq hne (TauCeti.qPochhammerInf_eq_qPochhammer_mul hq a n).symm

/-- Shifted difference quotient $(a q^k; q)_{n - k} = (a; q)_n / (a; q)_k$ for $k \le n$. -/
theorem qPochhammer_shift_sub_eq_div {K : Type*} [Field K] {a q : K} {n k : ℕ}
    (hkn : k ≤ n) (hak : TauCeti.qPochhammer a q k ≠ 0) :
    TauCeti.qPochhammer (a * q ^ k) q (n - k) =
      TauCeti.qPochhammer a q n / TauCeti.qPochhammer a q k := by
  have h := TauCeti.qPochhammer_add a q k (n - k)
  rw [Nat.add_sub_cancel' hkn, mul_comm] at h
  exact eq_div_of_mul_eq hak h.symm

/-- Shift exchange identity $(a q^n; q)_k = (a; q)_k (a q^k; q)_n / (a; q)_n$. -/
theorem qPochhammer_shift_eq_mul_div {K : Type*} [Field K] {a q : K} {n k : ℕ}
    (han : TauCeti.qPochhammer a q n ≠ 0) :
    TauCeti.qPochhammer (a * q ^ n) q k =
      TauCeti.qPochhammer a q k * TauCeti.qPochhammer (a * q ^ k) q n /
        TauCeti.qPochhammer a q n := by
  have h1 := TauCeti.qPochhammer_add a q n k
  rw [add_comm n k, TauCeti.qPochhammer_add a q k n, mul_comm (TauCeti.qPochhammer a q n)] at h1
  exact eq_div_of_mul_eq han h1.symm

/-- Nonvanishing monotonicity for `TauCeti.qPochhammer` under $m \le n$. -/
theorem qPochhammer_ne_zero_of_le {K : Type*} [Field K] {a q : K} {m n : ℕ}
    (hmn : m ≤ n) (han : TauCeti.qPochhammer a q n ≠ 0) :
    TauCeti.qPochhammer a q m ≠ 0 := by
  have h := TauCeti.qPochhammer_add a q m (n - m)
  rw [Nat.add_sub_cancel' hmn] at h
  exact left_ne_zero_of_mul (h ▸ han)

end CombinatorialHelpers

/-! ### Paper $q$-differential operator `qDiffOp` -/

section QDiffOp

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]

/-- The $q$-differential operator $(D_q f)(x) = (1 - q)(D_{q,\mathrm{Jackson}} f)(x)$, which
equals $(f(x) - f(qx)) / x$ for $x \ne 0$ and $(1 - q) f'(0)$ at $x = 0$. -/
noncomputable def qDiffOp (q : 𝕜) (f : 𝕜 → 𝕜) (x : 𝕜) : 𝕜 :=
  (1 - q) * QCalculus.qDeriv q f x

/-- Defining formula for `qDiffOp`. -/
theorem qDiffOp_def (q : 𝕜) (f : 𝕜 → 𝕜) (x : 𝕜) :
    qDiffOp q f x = (1 - q) * QCalculus.qDeriv q f x := by rfl

/-- Difference quotient formula $(D_q f)(x) = (f(x) - f(qx)) / x$ for $x \ne 0$, valid for
all $q \in \mathbb{k}$ including $q = 1$. -/
theorem qDiffOp_of_ne_zero {q : 𝕜} {f : 𝕜 → 𝕜} {x : 𝕜} (hx : x ≠ 0) :
    qDiffOp q f x = (f x - f (q * x)) / x := by
  rw [qDiffOp_def, QCalculus.qDeriv_of_ne_zero hx]
  by_cases hq : q = 1
  · subst hq; simp
  · have hq1 : 1 - q ≠ 0 := sub_ne_zero.mpr (Ne.symm hq)
    field_simp [hq1, hx]

/-- Value of `qDiffOp` at $x = 0$. -/
@[simp]
theorem qDiffOp_zero (q : 𝕜) (f : 𝕜 → 𝕜) : qDiffOp q f 0 = (1 - q) * deriv f 0 := by
  rw [qDiffOp_def, QCalculus.qDeriv_zero]

/-- Constant functions have vanishing `qDiffOp` everywhere. -/
@[simp]
theorem qDiffOp_const (q c : 𝕜) (x : 𝕜) : qDiffOp q (fun _ ↦ c) x = 0 := by
  rw [qDiffOp_def, QCalculus.qDeriv_const, mul_zero]

/-- Specialization at $q = 1$: `qDiffOp 1` vanishes identically. -/
@[simp]
theorem qDiffOp_one_left (f : 𝕜 → 𝕜) (x : 𝕜) : qDiffOp 1 f x = 0 := by
  rw [qDiffOp_def, sub_self, zero_mul]

/-- Value of `qDiffOp` on the identity function. -/
theorem qDiffOp_id (q x : 𝕜) : qDiffOp q id x = 1 - q := by
  by_cases hq : q = 1
  · subst hq; simp
  · rw [qDiffOp_def, QCalculus.qDeriv_id hq, mul_one]

/-- Additivity of `qDiffOp` away from zero. -/
theorem qDiffOp_add (q : 𝕜) (f g : 𝕜 → 𝕜) {x : 𝕜} (hx : x ≠ 0) :
    qDiffOp q (fun t ↦ f t + g t) x = qDiffOp q f x + qDiffOp q g x := by
  rw [qDiffOp_def, QCalculus.qDeriv_add q f g hx, mul_add, qDiffOp_def, qDiffOp_def]

/-- Subtractivity of `qDiffOp` away from zero. -/
theorem qDiffOp_sub (q : 𝕜) (f g : 𝕜 → 𝕜) {x : 𝕜} (hx : x ≠ 0) :
    qDiffOp q (fun t ↦ f t - g t) x = qDiffOp q f x - qDiffOp q g x := by
  rw [qDiffOp_def, QCalculus.qDeriv_sub q f g hx, mul_sub, qDiffOp_def, qDiffOp_def]

/-- Negation rule for `qDiffOp` away from zero. -/
theorem qDiffOp_neg (q : 𝕜) (f : 𝕜 → 𝕜) {x : 𝕜} (hx : x ≠ 0) :
    qDiffOp q (fun t ↦ -f t) x = -qDiffOp q f x := by
  rw [qDiffOp_def, QCalculus.qDeriv_neg q f hx, mul_neg, qDiffOp_def]

/-- Unconditional left scalar linearity of `qDiffOp`, valid for all $x \in \mathbb{k}$. -/
theorem qDiffOp_const_mul (q c : 𝕜) (f : 𝕜 → 𝕜) (x : 𝕜) :
    qDiffOp q (fun t ↦ c * f t) x = c * qDiffOp q f x := by
  by_cases hx : x = 0
  · subst hx; rw [qDiffOp_zero, qDiffOp_zero, deriv_const_mul_field]; ring
  · rw [qDiffOp_def, QCalculus.qDeriv_const_mul q c f hx, qDiffOp_def]; ring

/-- Unconditional right scalar linearity of `qDiffOp`, valid for all $x \in \mathbb{k}$. -/
theorem qDiffOp_mul_const (q c : 𝕜) (f : 𝕜 → 𝕜) (x : 𝕜) :
    qDiffOp q (fun t ↦ f t * c) x = qDiffOp q f x * c := by
  simpa only [mul_comm _ c] using qDiffOp_const_mul q c f x

/-- Finite-sum linearity of `qDiffOp` away from zero. -/
theorem qDiffOp_fun_sum {ι : Type*} (s : Finset ι) (q : 𝕜) (f : ι → 𝕜 → 𝕜)
    {x : 𝕜} (hx : x ≠ 0) :
    qDiffOp q (fun t ↦ ∑ i ∈ s, f i t) x = ∑ i ∈ s, qDiffOp q (f i) x := by
  rw [qDiffOp_def, QCalculus.qDeriv_fun_sum s q f hx, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [qDiffOp_def]

/-- Infinite-sum linearity of `qDiffOp` away from zero. -/
theorem qDiffOp_tsum {ι : Type*} (q : 𝕜) (f : ι → 𝕜 → 𝕜) {x : 𝕜} (hx : x ≠ 0)
    (hs1 : Summable fun i ↦ f i x) (hs2 : Summable fun i ↦ f i (q * x)) :
    qDiffOp q (fun t ↦ ∑' i, f i t) x = ∑' i, qDiffOp q (f i) x := by
  rw [qDiffOp_of_ne_zero hx, ← hs1.tsum_sub hs2, ← tsum_div_const]
  exact tsum_congr fun i ↦ (qDiffOp_of_ne_zero hx).symm

/-- First $q$-product rule for `qDiffOp` away from zero. -/
theorem qDiffOp_mul (q : 𝕜) (f g : 𝕜 → 𝕜) {x : 𝕜} (hx : x ≠ 0) :
    qDiffOp q (fun t ↦ f t * g t) x = qDiffOp q f x * g x + f (q * x) * qDiffOp q g x := by
  rw [qDiffOp_def, QCalculus.qDeriv_mul q f g hx, mul_add, qDiffOp_def, qDiffOp_def]; ring

/-- Second $q$-product rule for `qDiffOp` away from zero. -/
theorem qDiffOp_mul' (q : 𝕜) (f g : 𝕜 → 𝕜) {x : 𝕜} (hx : x ≠ 0) :
    qDiffOp q (fun t ↦ f t * g t) x = f x * qDiffOp q g x + qDiffOp q f x * g (q * x) := by
  rw [qDiffOp_def, QCalculus.qDeriv_mul' q f g hx, mul_add, qDiffOp_def, qDiffOp_def]; ring

/-- Reciprocal rule for `qDiffOp` away from zero. -/
theorem qDiffOp_inv (q : 𝕜) (f : 𝕜 → 𝕜) {x : 𝕜} (hx : x ≠ 0)
    (hfx : f x ≠ 0) (hfqx : f (q * x) ≠ 0) :
    qDiffOp q (fun t ↦ (f t)⁻¹) x = -qDiffOp q f x / (f x * f (q * x)) := by
  rw [qDiffOp_def, QCalculus.qDeriv_inv q f hx hfx hfqx, qDiffOp_def]; ring

/-- Unconditional scaling rule for `qDiffOp`, valid for all $c, x \in \mathbb{k}$. -/
theorem qDiffOp_comp_mul_left (q c : 𝕜) (f : 𝕜 → 𝕜) (x : 𝕜) :
    qDiffOp q (fun t ↦ f (c * t)) x = c * qDiffOp q f (c * x) := by
  by_cases hx : x = 0
  · subst hx
    rw [mul_zero, qDiffOp_zero, qDiffOp_zero]
    have hd := deriv_comp_mul_left (f := f) (c := c) (x := (0 : 𝕜))
    rw [mul_zero, smul_eq_mul] at hd
    change deriv (fun t ↦ f (c * t)) 0 = c * deriv f 0 at hd
    rw [hd]; ring
  · rw [qDiffOp_def, QCalculus.qDeriv_comp_mul_left q c f hx, qDiffOp_def]; ring

/-! ### Iterated `qDiffOp` rules and the $q$-Leibniz formula -/

private lemma qDiffOp_iterate_const_succ (q c : 𝕜) (k : ℕ) (x : 𝕜) :
    (qDiffOp q)^[k + 1] (fun _ ↦ c) x = 0 := by
  induction k generalizing c with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply, show qDiffOp q (fun _ ↦ c) = fun _ ↦ 0 from
      funext (qDiffOp_const q c)]
    exact ih 0

private lemma qDiffOp_iterate_one_left_succ (f : 𝕜 → 𝕜) (k : ℕ) (x : 𝕜) :
    (qDiffOp 1)^[k + 1] f x = 0 := by
  rw [Function.iterate_succ_apply, show qDiffOp 1 f = fun _ ↦ 0 from
    funext (qDiffOp_one_left f)]
  cases k with
  | zero => rfl
  | succ k => exact qDiffOp_iterate_const_succ 1 0 k x

/-- Iterated left scalar linearity of `qDiffOp`. -/
theorem qDiffOp_iterate_const_mul (q c : 𝕜) (f : 𝕜 → 𝕜) (k : ℕ) (x : 𝕜) :
    (qDiffOp q)^[k] (fun t ↦ c * f t) x = c * (qDiffOp q)^[k] f x := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      show (qDiffOp q)^[k] (fun t ↦ c * f t) = fun t ↦ c * (qDiffOp q)^[k] f t from funext ih,
      qDiffOp_const_mul]

/-- Iterated right scalar linearity of `qDiffOp`. -/
theorem qDiffOp_iterate_mul_const (q c : 𝕜) (f : 𝕜 → 𝕜) (k : ℕ) (x : 𝕜) :
    (qDiffOp q)^[k] (fun t ↦ f t * c) x = (qDiffOp q)^[k] f x * c := by
  simpa only [mul_comm _ c] using qDiffOp_iterate_const_mul q c f k x

/-- Iterated scaling rule for `qDiffOp`. -/
theorem qDiffOp_iterate_comp_mul (q c : 𝕜) (f : 𝕜 → 𝕜) (k : ℕ) (x : 𝕜) :
    (qDiffOp q)^[k] (fun t ↦ f (c * t)) x = c ^ k * (qDiffOp q)^[k] f (c * x) := by
  induction k generalizing f with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply,
      show qDiffOp q (fun t ↦ f (c * t)) = fun t ↦ c * qDiffOp q f (c * t) from
        funext (qDiffOp_comp_mul_left q c f),
      qDiffOp_iterate_const_mul, ih (qDiffOp q f), pow_succ', mul_assoc]

/-- Iterated finite-sum linearity of `qDiffOp` away from zero when $q \ne 0$. -/
theorem qDiffOp_iterate_fun_sum {ι : Type*} (s : Finset ι) (q : 𝕜) (f : ι → 𝕜 → 𝕜) (k : ℕ)
    {x : 𝕜} (hx : x ≠ 0) (hq : q ≠ 0) :
    (qDiffOp q)^[k] (fun t ↦ ∑ i ∈ s, f i t) x = ∑ i ∈ s, (qDiffOp q)^[k] (f i) x := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', qDiffOp_of_ne_zero hx, ih hx, ih (mul_ne_zero hq hx),
      ← Finset.sum_sub_distrib, Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [Function.iterate_succ_apply', qDiffOp_of_ne_zero hx]

private lemma summable_and_qDiffOp_iterate_tsum {ι : Type*} (q : 𝕜) (f : ι → 𝕜 → 𝕜)
    (hq : q ≠ 0) :
    ∀ k : ℕ, ∀ x : 𝕜, x ≠ 0 → (∀ j ≤ k, Summable fun n ↦ f n (q ^ j * x)) →
      Summable (fun n ↦ (qDiffOp q)^[k] (f n) x) ∧
        (qDiffOp q)^[k] (fun t ↦ ∑' n, f n t) x = ∑' n, (qDiffOp q)^[k] (f n) x := by
  intro k
  induction k with
  | zero => intro x _ hs; exact ⟨by simpa using hs 0 le_rfl, rfl⟩
  | succ k ih =>
    intro x hx hs
    have ihx := ih x hx fun j hj ↦ hs j (Nat.le_succ_of_le hj)
    have ihqx := ih (q * x) (mul_ne_zero hq hx) fun j hj ↦ by
      simpa only [← mul_assoc, ← pow_succ] using hs (j + 1) (Nat.succ_le_succ hj)
    have hsum : Summable fun n ↦ (qDiffOp q)^[k + 1] (f n) x := by
      have heq : (fun n ↦ (qDiffOp q)^[k + 1] (f n) x) =
          fun n ↦ ((qDiffOp q)^[k] (f n) x - (qDiffOp q)^[k] (f n) (q * x)) / x := by
        ext n; rw [Function.iterate_succ_apply', qDiffOp_of_ne_zero hx]
      rw [heq]; exact (ihx.1.sub ihqx.1).div_const x
    refine ⟨hsum, ?_⟩
    rw [Function.iterate_succ_apply', qDiffOp_of_ne_zero hx, ihx.2, ihqx.2,
      ← ihx.1.tsum_sub ihqx.1, ← tsum_div_const]
    exact tsum_congr fun n ↦ by rw [Function.iterate_succ_apply', qDiffOp_of_ne_zero hx]

/-- Iterated infinite-sum linearity of `qDiffOp` away from zero when $q \ne 0$. -/
theorem qDiffOp_iterate_tsum {ι : Type*} (q : 𝕜) (f : ι → 𝕜 → 𝕜) (k : ℕ) {x : 𝕜}
    (hx : x ≠ 0) (hq : q ≠ 0) (hs : ∀ j ≤ k, Summable fun n ↦ f n (q ^ j * x)) :
    (qDiffOp q)^[k] (fun t ↦ ∑' n, f n t) x = ∑' n, (qDiffOp q)^[k] (f n) x :=
  (summable_and_qDiffOp_iterate_tsum q f hq k x hx hs).2

/-- Finite-orbit congruence for iterated `qDiffOp` away from zero when $q \ne 0$. -/
theorem qDiffOp_iterate_congr (q : 𝕜) {f g : 𝕜 → 𝕜} (k : ℕ) {x : 𝕜} (hx : x ≠ 0)
    (hq : q ≠ 0) (hfg : ∀ j ≤ k, f (q ^ j * x) = g (q ^ j * x)) :
    (qDiffOp q)^[k] f x = (qDiffOp q)^[k] g x := by
  induction k generalizing x with
  | zero => simpa using hfg 0 le_rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      qDiffOp_of_ne_zero hx, qDiffOp_of_ne_zero hx,
      ih hx fun j hj ↦ hfg j (Nat.le_succ_of_le hj),
      ih (mul_ne_zero hq hx) fun j hj ↦ by
        simpa only [← mul_assoc, ← pow_succ] using hfg (j + 1) (Nat.succ_le_succ hj)]

/-- Congruence of `qDiffOp` on a neighborhood of zero. -/
theorem qDiffOp_congr_nhds_zero (q : 𝕜) {f g : 𝕜 → 𝕜} (hfg : f =ᶠ[nhds 0] g) :
    qDiffOp q f =ᶠ[nhds 0] qDiffOp q g := by
  have htend : Filter.Tendsto (fun t : 𝕜 ↦ q * t) (nhds 0) (nhds 0) := by
    have hc : ContinuousAt (fun t : 𝕜 ↦ q * t) 0 :=
      (continuous_const.mul continuous_id).continuousAt
    simpa only [mul_zero] using hc.tendsto
  filter_upwards [hfg, hfg.comp_tendsto htend] with t ht hqt
  by_cases ht0 : t = 0
  · subst ht0; rw [qDiffOp_zero, qDiffOp_zero, hfg.deriv_eq]
  · dsimp only [Function.comp_apply] at hqt
    rw [qDiffOp_of_ne_zero ht0, qDiffOp_of_ne_zero ht0, ht, hqt]

/-- Congruence of iterated `qDiffOp` on a neighborhood of zero. -/
theorem qDiffOp_iterate_congr_nhds_zero (q : 𝕜) {f g : 𝕜 → 𝕜} (k : ℕ) (hfg : f =ᶠ[nhds 0] g) :
    (qDiffOp q)^[k] f =ᶠ[nhds 0] (qDiffOp q)^[k] g := by
  induction k with
  | zero => exact hfg
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact qDiffOp_congr_nhds_zero q ih

/-- Continuity extension of `qDiffOp` at $x = 0$ from differentiability of $g$ at $0$ and
agreement on a punctured neighborhood of $0$ with a function $F$ continuous at $0$. -/
theorem qDiffOp_zero_of_hasDerivAt {q : 𝕜} {g F : 𝕜 → 𝕜} {d : 𝕜}
    (hd : HasDerivAt g d 0) (hF : ContinuousAt F 0)
    (heq : ∀ᶠ t in nhdsWithin 0 {0}ᶜ, qDiffOp q g t = F t) :
    qDiffOp q g 0 = F 0 := by
  have hs0 : Filter.Tendsto (fun t ↦ (g t - g 0) / t) (nhdsWithin 0 {0}ᶜ) (nhds d) := by
    have hsl := hasDerivAt_iff_tendsto_slope_zero.mp hd
    simpa [smul_eq_mul, div_eq_inv_mul] using hsl
  have hqop : Filter.Tendsto (qDiffOp q g) (nhdsWithin 0 {0}ᶜ) (nhds ((1 - q) * d)) := by
    by_cases hq : q = 0
    · subst hq
      have hcongr : (fun t ↦ (g t - g 0) / t) =ᶠ[nhdsWithin (0 : 𝕜) {0}ᶜ] qDiffOp 0 g := by
        filter_upwards [self_mem_nhdsWithin] with t ht
        have ht0 : t ≠ 0 := ht
        rw [qDiffOp_of_ne_zero ht0, zero_mul]
      simpa only [sub_zero, one_mul] using hs0.congr' hcongr
    · have htend : Filter.Tendsto (fun t : 𝕜 ↦ q * t)
          (nhdsWithin 0 {0}ᶜ) (nhdsWithin 0 {0}ᶜ) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨?_, ?_⟩
        · have hc : ContinuousAt (fun t : 𝕜 ↦ q * t) 0 :=
            (continuous_const.mul continuous_id).continuousAt
          simpa only [mul_zero] using hc.tendsto.mono_left nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin] with t ht
          exact mul_ne_zero hq ht
      have hsq : Filter.Tendsto (fun t ↦ (g (q * t) - g 0) / (q * t))
          (nhdsWithin 0 {0}ᶜ) (nhds d) := hs0.comp htend
      have hdiff : Filter.Tendsto
          (fun t ↦ (g t - g 0) / t - q * ((g (q * t) - g 0) / (q * t)))
          (nhdsWithin 0 {0}ᶜ) (nhds ((1 - q) * d)) := by
        simpa only [one_sub_mul] using hs0.sub (tendsto_const_nhds.mul hsq)
      have hcongr : (fun t ↦ (g t - g 0) / t - q * ((g (q * t) - g 0) / (q * t)))
          =ᶠ[nhdsWithin (0 : 𝕜) {0}ᶜ] qDiffOp q g := by
        filter_upwards [self_mem_nhdsWithin] with t ht
        have ht0 : t ≠ 0 := ht
        rw [qDiffOp_of_ne_zero ht0]
        field_simp [hq, ht0]
        ring
      exact hdiff.congr' hcongr
  have hFt : Filter.Tendsto (qDiffOp q g) (nhdsWithin 0 {0}ᶜ) (nhds (F 0)) :=
    (hF.tendsto.mono_left nhdsWithin_le_nhds).congr' (heq.mono fun _ h ↦ h.symm)
  rw [qDiffOp_zero, hd.deriv]
  exact tendsto_nhds_unique hqop hFt

/-- Iterated $q$-Leibniz rule for `qDiffOp`:
$$D_q^n(fg)(x) = \sum_{k=0}^n \binom{n}{k}_q (D_q^k f)(x) (D_q^{n-k} g)(q^k x)$$
for $x \ne 0$ and $q \ne 0$. -/
theorem qDiffOp_iterate_mul (q : 𝕜) (f g : 𝕜 → 𝕜) (n : ℕ) {x : 𝕜} (hx : x ≠ 0) (hq : q ≠ 0) :
    (qDiffOp q)^[n] (fun t ↦ f t * g t) x =
      ∑ k ∈ Finset.range (n + 1),
        QAnalogue.qBinom q n k * (qDiffOp q)^[k] f x * (qDiffOp q)^[n - k] g (q ^ k * x) := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', qDiffOp_of_ne_zero hx, ih hx, ih (mul_ne_zero hq hx),
      ← Finset.sum_sub_distrib, Finset.sum_div]
    have hsplit : ∀ k ∈ Finset.range (n + 1),
        (QAnalogue.qBinom q n k * (qDiffOp q)^[k] f x * (qDiffOp q)^[n - k] g (q ^ k * x) -
          QAnalogue.qBinom q n k * (qDiffOp q)^[k] f (q * x) *
            (qDiffOp q)^[n - k] g (q ^ k * (q * x))) / x =
          q ^ k * QAnalogue.qBinom q n k * (qDiffOp q)^[k] f x *
            (qDiffOp q)^[n + 1 - k] g (q ^ k * x) +
          QAnalogue.qBinom q n k * (qDiffOp q)^[k + 1] f x *
            (qDiffOp q)^[n - k] g (q ^ (k + 1) * x) := by
      intro k hk
      have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hf : (qDiffOp q)^[k] f (q * x) =
          (qDiffOp q)^[k] f x - x * (qDiffOp q)^[k + 1] f x := by
        rw [Function.iterate_succ_apply', qDiffOp_of_ne_zero hx, mul_div_cancel₀ _ hx]
        ring
      have hqk : q ^ k * x ≠ 0 := mul_ne_zero (pow_ne_zero k hq) hx
      have hg : (qDiffOp q)^[n - k] g (q ^ k * x) -
          (qDiffOp q)^[n - k] g (q ^ (k + 1) * x) =
          (q ^ k * x) * (qDiffOp q)^[n + 1 - k] g (q ^ k * x) := by
        have hsub : n + 1 - k = (n - k) + 1 := by omega
        rw [hsub, Function.iterate_succ_apply', qDiffOp_of_ne_zero hqk, mul_div_cancel₀ _ hqk]
        have hpow : q * (q ^ k * x) = q ^ (k + 1) * x := by ring
        rw [hpow]
      have hpow : q ^ k * (q * x) = q ^ (k + 1) * x := by ring
      rw [hf, hpow]
      calc (QAnalogue.qBinom q n k * (qDiffOp q)^[k] f x * (qDiffOp q)^[n - k] g (q ^ k * x) -
              QAnalogue.qBinom q n k * ((qDiffOp q)^[k] f x - x * (qDiffOp q)^[k + 1] f x) *
                (qDiffOp q)^[n - k] g (q ^ (k + 1) * x)) / x
          = (QAnalogue.qBinom q n k * (qDiffOp q)^[k] f x *
                ((qDiffOp q)^[n - k] g (q ^ k * x) -
                  (qDiffOp q)^[n - k] g (q ^ (k + 1) * x)) +
              x * QAnalogue.qBinom q n k * (qDiffOp q)^[k + 1] f x *
                (qDiffOp q)^[n - k] g (q ^ (k + 1) * x)) / x := by ring
        _ = (QAnalogue.qBinom q n k * (qDiffOp q)^[k] f x *
                ((q ^ k * x) * (qDiffOp q)^[n + 1 - k] g (q ^ k * x)) +
              x * QAnalogue.qBinom q n k * (qDiffOp q)^[k + 1] f x *
                (qDiffOp q)^[n - k] g (q ^ (k + 1) * x)) / x := by rw [hg]
        _ = _ := by field_simp [hx]
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
    have hsum1 :
        (∑ k ∈ Finset.range (n + 1),
          q ^ k * QAnalogue.qBinom q n k * (qDiffOp q)^[k] f x *
            (qDiffOp q)^[n + 1 - k] g (q ^ k * x)) =
          ∑ k ∈ Finset.range (n + 2),
            q ^ k * QAnalogue.qBinom q n k * (qDiffOp q)^[k] f x *
              (qDiffOp q)^[n + 1 - k] g (q ^ k * x) := by
      symm
      rw [Finset.sum_range_succ, QAnalogue.qBinom_eq_zero_of_lt q (Nat.lt_succ_self n)]
      simp
    have hsum2 :
        (∑ k ∈ Finset.range (n + 1),
          QAnalogue.qBinom q n k * (qDiffOp q)^[k + 1] f x *
            (qDiffOp q)^[n - k] g (q ^ (k + 1) * x)) =
          ∑ k ∈ Finset.range (n + 2),
            (if k = 0 then (0 : 𝕜) else QAnalogue.qBinom q n (k - 1)) *
              (qDiffOp q)^[k] f x * (qDiffOp q)^[n + 1 - k] g (q ^ k * x) := by
      symm
      rw [Finset.sum_range_succ']
      simp only [↓reduceIte, zero_mul, add_zero]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp [Nat.succ_sub_succ_eq_sub]
    rw [hsum1, hsum2, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    cases k with
    | zero => simp
    | succ k =>
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
        Nat.add_one_sub_one]
      rw [QAnalogue.qBinom_succ_succ]
      ring

/-- Paper-form iterated $q$-Leibniz rule (`eqn_leibniz`):
$D_q^n(fg)(x) = \sum_{k=0}^n q^{k(k-n)} \binom{n}{k}_q
(D_q^k f)(x) D_q^{n-k}(t \mapsto g(q^k t))(x)$
for $x \ne 0$ and $q \ne 0$. -/
theorem qDiffOp_iterate_mul_paper (q : 𝕜) (f g : 𝕜 → 𝕜) (n : ℕ) {x : 𝕜}
    (hx : x ≠ 0) (hq : q ≠ 0) :
    (qDiffOp q)^[n] (fun t ↦ f t * g t) x =
      ∑ k ∈ Finset.range (n + 1),
        q ^ ((k : ℤ) * ((k : ℤ) - n)) * QAnalogue.qBinom q n k *
          (qDiffOp q)^[k] f x * (qDiffOp q)^[n - k] (fun t ↦ g (q ^ k * t)) x := by
  rw [qDiffOp_iterate_mul q f g n hx hq]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [qDiffOp_iterate_comp_mul]
  have hpow : q ^ ((k : ℤ) * ((k : ℤ) - n)) * (q ^ k) ^ (n - k) = 1 := by
    rw [← pow_mul, ← zpow_natCast q (k * (n - k)), ← zpow_add₀ hq]
    have hexp : (k : ℤ) * ((k : ℤ) - n) + ((k * (n - k) : ℕ) : ℤ) = 0 := by
      rw [Nat.cast_mul, Nat.cast_sub hkn]
      ring
    rw [hexp, zpow_zero]
  calc QAnalogue.qBinom q n k * (qDiffOp q)^[k] f x * (qDiffOp q)^[n - k] g (q ^ k * x)
      = (q ^ ((k : ℤ) * ((k : ℤ) - n)) * (q ^ k) ^ (n - k)) *
          QAnalogue.qBinom q n k * (qDiffOp q)^[k] f x *
          (qDiffOp q)^[n - k] g (q ^ k * x) := by rw [hpow, one_mul]
    _ = _ := by ring

end QDiffOp

/-! ### Deformed $q$-exponential operator `deformedQExpOp` -/

section DeformedQExpOp

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]

/-- The $n$-th term $u^{\binom{n}{2}} \frac{(y D_q)^n f(x)}{(q; q)_n}$ of the deformed
$q$-exponential operator $\mathrm{T}(y D_q \mid u)$. -/
noncomputable def deformedQExpOpTerm (q y u : 𝕜) (f : 𝕜 → 𝕜) (x : 𝕜) (n : ℕ) : 𝕜 :=
  u ^ (n.choose 2) * ((fun g t ↦ y * qDiffOp q g t)^[n] f x / TauCeti.qPochhammer q q n)

/-- Defining formula for `deformedQExpOpTerm`. -/
theorem deformedQExpOpTerm_def (q y u : 𝕜) (f : 𝕜 → 𝕜) (x : 𝕜) (n : ℕ) :
    deformedQExpOpTerm q y u f x n =
      u ^ (n.choose 2) * ((fun g t ↦ y * qDiffOp q g t)^[n] f x / TauCeti.qPochhammer q q n) := by
  rfl

/-- At $n = 0$, `deformedQExpOpTerm` evaluates to `f x`. -/
@[simp]
theorem deformedQExpOpTerm_zero (q y u : 𝕜) (f : 𝕜 → 𝕜) (x : 𝕜) :
    deformedQExpOpTerm q y u f x 0 = f x := by simp [deformedQExpOpTerm_def]

/-- The deformed $q$-exponential operator
$\mathrm{T}(y D_q \mid u) f(x) =
\sum_{n=0}^\infty u^{\binom{n}{2}} \frac{(y D_q)^n f(x)}{(q; q)_n}$. -/
noncomputable def deformedQExpOp (q y u : 𝕜) (f : 𝕜 → 𝕜) (x : 𝕜) : 𝕜 :=
  ∑' n : ℕ, deformedQExpOpTerm q y u f x n

/-- Defining formula for `deformedQExpOp`. -/
theorem deformedQExpOp_def (q y u : 𝕜) (f : 𝕜 → 𝕜) (x : 𝕜) :
    deformedQExpOp q y u f x = ∑' n : ℕ, deformedQExpOpTerm q y u f x n := by rfl

/-- Scalar extraction for iterated scaled `qDiffOp`: $(y D_q)^n f(x) = y^n (D_q^n f)(x)$. -/
theorem iterate_mul_qDiffOp_eq (q y : 𝕜) (f : 𝕜 → 𝕜) (n : ℕ) (x : 𝕜) :
    (fun g t ↦ y * qDiffOp q g t)^[n] f x = y ^ n * (qDiffOp q)^[n] f x := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    have hfun : (fun g t ↦ y * qDiffOp q g t)^[n] f = fun t ↦ y ^ n * (qDiffOp q)^[n] f t :=
      funext ih
    rw [hfun, qDiffOp_const_mul, pow_succ', mul_assoc]

/-- Factored form of `deformedQExpOpTerm`. -/
theorem deformedQExpOpTerm_eq (q y u : 𝕜) (f : 𝕜 → 𝕜) (x : 𝕜) (n : ℕ) :
    deformedQExpOpTerm q y u f x n =
      u ^ (n.choose 2) * (y ^ n / TauCeti.qPochhammer q q n) * (qDiffOp q)^[n] f x := by
  rw [deformedQExpOpTerm_def, iterate_mul_qDiffOp_eq]; ring

/-- Series formula for `deformedQExpOp` with factored iterated `qDiffOp`. -/
theorem deformedQExpOp_eq_tsum (q y u : 𝕜) (f : 𝕜 → 𝕜) (x : 𝕜) :
    deformedQExpOp q y u f x =
      ∑' n : ℕ, u ^ (n.choose 2) * (y ^ n / TauCeti.qPochhammer q q n) * (qDiffOp q)^[n] f x := by
  rw [deformedQExpOp_def]; exact tsum_congr (deformedQExpOpTerm_eq q y u f x)

/-- Constant functions are fixed by `deformedQExpOp`. -/
@[simp]
theorem deformedQExpOp_const (q y u c : 𝕜) (x : 𝕜) :
    deformedQExpOp q y u (fun _ ↦ c) x = c := by
  rw [deformedQExpOp_def, tsum_eq_single 0]
  · exact deformedQExpOpTerm_zero q y u (fun _ ↦ c) x
  · intro n hn
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    rw [deformedQExpOpTerm_eq, qDiffOp_iterate_const_succ, mul_zero]

/-- Specialization at $q = 1$: `deformedQExpOp 1` acts as the identity. -/
@[simp]
theorem deformedQExpOp_one_left (y u : 𝕜) (f : 𝕜 → 𝕜) (x : 𝕜) :
    deformedQExpOp 1 y u f x = f x := by
  rw [deformedQExpOp_def, tsum_eq_single 0]
  · exact deformedQExpOpTerm_zero 1 y u f x
  · intro n hn
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    rw [deformedQExpOpTerm_eq, qDiffOp_iterate_one_left_succ, mul_zero]

/-- Specialization at $y = 0$: `deformedQExpOp q 0 u` acts as the identity. -/
@[simp]
theorem deformedQExpOp_zero_param (q u : 𝕜) (f : 𝕜 → 𝕜) (x : 𝕜) :
    deformedQExpOp q 0 u f x = f x := by
  rw [deformedQExpOp_def, tsum_eq_single 0]
  · exact deformedQExpOpTerm_zero q 0 u f x
  · intro n hn; rw [deformedQExpOpTerm_eq, zero_pow hn, zero_div, mul_zero, zero_mul]

/-- Chen--Liu specialization ($u = 1$):
$\mathrm{T}(b D_q \mid 1) f(x) = \sum_{n=0}^\infty \frac{(b D_q)^n f(x)}{(q; q)_n}$. -/
theorem deformedQExpOp_chenLiu (q b : 𝕜) (f : 𝕜 → 𝕜) (x : 𝕜) :
    deformedQExpOp q b 1 f x =
      ∑' n : ℕ, (fun g t ↦ b * qDiffOp q g t)^[n] f x / TauCeti.qPochhammer q q n := by
  rw [deformedQExpOp_def]
  exact tsum_congr fun n ↦ by rw [deformedQExpOpTerm_def, one_pow, one_mul]

/-- Saad et al. specialization ($u = q$, $y = -b$):
$\mathrm{T}(-b D_q \mid q) f(x) =
\sum_{n=0}^\infty (-1)^n \frac{(b D_q)^n f(x)\, q^{\binom{n}{2}}}{(q; q)_n}$. -/
theorem deformedQExpOp_saad (q b : 𝕜) (f : 𝕜 → 𝕜) (x : 𝕜) :
    deformedQExpOp q (-b) q f x =
      ∑' n : ℕ, (-1 : 𝕜) ^ n *
        ((fun g t ↦ b * qDiffOp q g t)^[n] f x * q ^ (n.choose 2) /
          TauCeti.qPochhammer q q n) := by
  rw [deformedQExpOp_def]
  refine tsum_congr fun n ↦ ?_
  rw [deformedQExpOpTerm_def, iterate_mul_qDiffOp_eq, iterate_mul_qDiffOp_eq, neg_pow]
  ring

end DeformedQExpOp

/-! ### Basic hypergeometric specializations -/

section HypergeomSpecializations

variable {𝕜 : Type*} [NormedField 𝕜]

private lemma basicHypergeom_zero_right {r s : ℕ} (a : Fin r → 𝕜) (b : Fin s → 𝕜) (q : 𝕜) :
    QCalculus.basicHypergeom a b q 0 = 1 := by
  rw [QCalculus.basicHypergeom_def, tsum_eq_single 0]
  · exact QCalculus.basicHypergeomTerm_zero a b q 0
  · intro k hk; rw [QCalculus.basicHypergeomTerm_def, zero_pow hk, mul_zero]

/-- Specialization ${}_2\phi_2(a_1, a_2; b_1, b_2; q, z)$. -/
noncomputable def phi22 (a₁ a₂ b₁ b₂ q z : 𝕜) : 𝕜 :=
  QCalculus.basicHypergeom ![a₁, a₂] ![b₁, b₂] q z

/-- Defining formula for `phi22`. -/
theorem phi22_def (a₁ a₂ b₁ b₂ q z : 𝕜) :
    phi22 a₁ a₂ b₁ b₂ q z = QCalculus.basicHypergeom ![a₁, a₂] ![b₁, b₂] q z := by rfl

/-- Explicit series formula for `phi22`. -/
theorem phi22_eq_tsum (a₁ a₂ b₁ b₂ q z : 𝕜) :
    phi22 a₁ a₂ b₁ b₂ q z =
      ∑' k : ℕ, (TauCeti.qPochhammer a₁ q k * TauCeti.qPochhammer a₂ q k /
        (TauCeti.qPochhammer q q k *
          (TauCeti.qPochhammer b₁ q k * TauCeti.qPochhammer b₂ q k))) *
        ((-1 : 𝕜) ^ k * q ^ (k.choose 2)) * z ^ k := by
  rw [phi22_def, QCalculus.basicHypergeom_def]
  refine tsum_congr fun k ↦ ?_
  rw [QCalculus.basicHypergeomTerm_def, Fin.prod_univ_two, Fin.prod_univ_two,
    show ((1 : ℤ) + (2 : ℕ) - (2 : ℕ)) = 1 from rfl, zpow_one]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]

/-- Evaluation of `phi22` at $z = 0$. -/
@[simp]
theorem phi22_zero_right (a₁ a₂ b₁ b₂ q : 𝕜) : phi22 a₁ a₂ b₁ b₂ q 0 = 1 := by
  rw [phi22_def]; exact basicHypergeom_zero_right _ _ _

/-- Specialization ${}_3\phi_3(a_1, a_2, a_3; b_1, b_2, b_3; q, z)$. -/
noncomputable def phi33 (a₁ a₂ a₃ b₁ b₂ b₃ q z : 𝕜) : 𝕜 :=
  QCalculus.basicHypergeom ![a₁, a₂, a₃] ![b₁, b₂, b₃] q z

/-- Defining formula for `phi33`. -/
theorem phi33_def (a₁ a₂ a₃ b₁ b₂ b₃ q z : 𝕜) :
    phi33 a₁ a₂ a₃ b₁ b₂ b₃ q z = QCalculus.basicHypergeom ![a₁, a₂, a₃] ![b₁, b₂, b₃] q z := by
  rfl

/-- Explicit series formula for `phi33`. -/
theorem phi33_eq_tsum (a₁ a₂ a₃ b₁ b₂ b₃ q z : 𝕜) :
    phi33 a₁ a₂ a₃ b₁ b₂ b₃ q z =
      ∑' k : ℕ, (TauCeti.qPochhammer a₁ q k * TauCeti.qPochhammer a₂ q k *
          TauCeti.qPochhammer a₃ q k /
        (TauCeti.qPochhammer q q k *
          (TauCeti.qPochhammer b₁ q k * TauCeti.qPochhammer b₂ q k *
            TauCeti.qPochhammer b₃ q k))) *
        ((-1 : 𝕜) ^ k * q ^ (k.choose 2)) * z ^ k := by
  rw [phi33_def, QCalculus.basicHypergeom_def]
  refine tsum_congr fun k ↦ ?_
  rw [QCalculus.basicHypergeomTerm_def, Fin.prod_univ_three, Fin.prod_univ_three,
    show ((1 : ℤ) + (3 : ℕ) - (3 : ℕ)) = 1 from rfl, zpow_one]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]

/-- Evaluation of `phi33` at $z = 0$. -/
@[simp]
theorem phi33_zero_right (a₁ a₂ a₃ b₁ b₂ b₃ q : 𝕜) : phi33 a₁ a₂ a₃ b₁ b₂ b₃ q 0 = 1 := by
  rw [phi33_def]; exact basicHypergeom_zero_right _ _ _

/-- Specialization ${}_4\phi_3(a_1, a_2, a_3, a_4; b_1, b_2, b_3; q, z)$. -/
noncomputable def phi43 (a₁ a₂ a₃ a₄ b₁ b₂ b₃ q z : 𝕜) : 𝕜 :=
  QCalculus.basicHypergeom ![a₁, a₂, a₃, a₄] ![b₁, b₂, b₃] q z

/-- Defining formula for `phi43`. -/
theorem phi43_def (a₁ a₂ a₃ a₄ b₁ b₂ b₃ q z : 𝕜) :
    phi43 a₁ a₂ a₃ a₄ b₁ b₂ b₃ q z =
      QCalculus.basicHypergeom ![a₁, a₂, a₃, a₄] ![b₁, b₂, b₃] q z := by rfl

/-- Explicit series formula for `phi43`. -/
theorem phi43_eq_tsum (a₁ a₂ a₃ a₄ b₁ b₂ b₃ q z : 𝕜) :
    phi43 a₁ a₂ a₃ a₄ b₁ b₂ b₃ q z =
      ∑' k : ℕ, (TauCeti.qPochhammer a₁ q k * TauCeti.qPochhammer a₂ q k *
          TauCeti.qPochhammer a₃ q k * TauCeti.qPochhammer a₄ q k /
        (TauCeti.qPochhammer q q k *
          (TauCeti.qPochhammer b₁ q k * TauCeti.qPochhammer b₂ q k *
            TauCeti.qPochhammer b₃ q k))) * z ^ k := by
  rw [phi43_def, QCalculus.basicHypergeom_def]
  refine tsum_congr fun k ↦ ?_
  rw [QCalculus.basicHypergeomTerm_def, Fin.prod_univ_four, Fin.prod_univ_three,
    show ((1 : ℤ) + (3 : ℕ) - (4 : ℕ)) = 0 from rfl, zpow_zero, mul_one]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]

/-- Evaluation of `phi43` at $z = 0$. -/
@[simp]
theorem phi43_zero_right (a₁ a₂ a₃ a₄ b₁ b₂ b₃ q : 𝕜) : phi43 a₁ a₂ a₃ a₄ b₁ b₂ b₃ q 0 = 1 := by
  rw [phi43_def]; exact basicHypergeom_zero_right _ _ _

/-- Specialization ${}_4\phi_4(a_1, a_2, a_3, a_4; b_1, b_2, b_3, b_4; q, z)$. -/
noncomputable def phi44 (a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄ q z : 𝕜) : 𝕜 :=
  QCalculus.basicHypergeom ![a₁, a₂, a₃, a₄] ![b₁, b₂, b₃, b₄] q z

/-- Defining formula for `phi44`. -/
theorem phi44_def (a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄ q z : 𝕜) :
    phi44 a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄ q z =
      QCalculus.basicHypergeom ![a₁, a₂, a₃, a₄] ![b₁, b₂, b₃, b₄] q z := by rfl

/-- Explicit series formula for `phi44`. -/
theorem phi44_eq_tsum (a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄ q z : 𝕜) :
    phi44 a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄ q z =
      ∑' k : ℕ, (TauCeti.qPochhammer a₁ q k * TauCeti.qPochhammer a₂ q k *
          TauCeti.qPochhammer a₃ q k * TauCeti.qPochhammer a₄ q k /
        (TauCeti.qPochhammer q q k *
          (TauCeti.qPochhammer b₁ q k * TauCeti.qPochhammer b₂ q k *
            TauCeti.qPochhammer b₃ q k * TauCeti.qPochhammer b₄ q k))) *
        ((-1 : 𝕜) ^ k * q ^ (k.choose 2)) * z ^ k := by
  rw [phi44_def, QCalculus.basicHypergeom_def]
  refine tsum_congr fun k ↦ ?_
  rw [QCalculus.basicHypergeomTerm_def, Fin.prod_univ_four, Fin.prod_univ_four,
    show ((1 : ℤ) + (4 : ℕ) - (4 : ℕ)) = 1 from rfl, zpow_one]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]

/-- Evaluation of `phi44` at $z = 0$. -/
@[simp]
theorem phi44_zero_right (a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄ q : 𝕜) :
    phi44 a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄ q 0 = 1 := by
  rw [phi44_def]; exact basicHypergeom_zero_right _ _ _

/-- Specialization ${}_1\Phi_1(a; b; q, u, z)$. -/
noncomputable def deformedPhi11 (a b q u z : 𝕜) : 𝕜 :=
  QCalculus.deformedBasicHypergeom ![a] ![b] q u z

/-- Defining formula for `deformedPhi11`. -/
theorem deformedPhi11_def (a b q u z : 𝕜) :
    deformedPhi11 a b q u z = QCalculus.deformedBasicHypergeom ![a] ![b] q u z := by rfl

/-- Explicit series formula for `deformedPhi11`. -/
theorem deformedPhi11_eq_tsum (a b q u z : 𝕜) :
    deformedPhi11 a b q u z =
      ∑' k : ℕ, u ^ (k.choose 2) *
        ((TauCeti.qPochhammer a q k /
          (TauCeti.qPochhammer q q k * TauCeti.qPochhammer b q k)) *
          ((-1 : 𝕜) ^ k * q ^ (k.choose 2)) * z ^ k) := by
  rw [deformedPhi11_def, QCalculus.deformedBasicHypergeom_def]
  refine tsum_congr fun k ↦ ?_
  rw [QCalculus.deformedBasicHypergeomTerm_def, QCalculus.basicHypergeomTerm_def,
    Fin.prod_univ_one, Fin.prod_univ_one,
    show ((1 : ℤ) + (1 : ℕ) - (1 : ℕ)) = 1 from rfl, zpow_one]
  simp only [Matrix.cons_val_zero]

/-- Evaluation of `deformedPhi11` at $z = 0$. -/
@[simp]
theorem deformedPhi11_zero_right (a b q u : 𝕜) : deformedPhi11 a b q u 0 = 1 := by
  rw [deformedPhi11_def, QCalculus.deformedBasicHypergeom_zero_right]

/-- Specialization of `deformedPhi11` at $u = 1$ to `QCalculus.phi11`. -/
@[simp]
theorem deformedPhi11_one_left (a b q z : 𝕜) :
    deformedPhi11 a b q 1 z = QCalculus.phi11 a b q z := by
  rw [deformedPhi11_def, QCalculus.deformedBasicHypergeom_one_left, QCalculus.phi11_def]

/-- Reduction at $u = q$ (`main.tex:125-139`):
${}_{r + 1}\Phi_r(a_1, \ldots, a_r, 0; b_1, \ldots, b_r; q, q, z) =
{}_r\phi_r(a_1, \ldots, a_r; b_1, \ldots, b_r; q, -z)$. -/
theorem deformedBasicHypergeom_snoc_zero {r : ℕ} (a b : Fin r → 𝕜) (q z : 𝕜) :
    QCalculus.deformedBasicHypergeom (Fin.snoc a 0) b q q z =
      QCalculus.basicHypergeom a b q (-z) := by
  rw [QCalculus.deformedBasicHypergeom_def, QCalculus.basicHypergeom_def]
  refine tsum_congr fun k ↦ ?_
  rw [QCalculus.deformedBasicHypergeomTerm_def, QCalculus.basicHypergeomTerm_def,
    QCalculus.basicHypergeomTerm_def]
  have hsnoc :
      (∏ i : Fin (r + 1), TauCeti.qPochhammer (Fin.snoc a 0 i) q k) =
        ∏ i : Fin r, TauCeti.qPochhammer (a i) q k := by
    rw [Fin.prod_univ_castSucc, Fin.snoc_last, TauCeti.qPochhammer_zero_left, mul_one]
    exact Finset.prod_congr rfl fun i _ ↦ by rw [Fin.snoc_castSucc]
  have hexp0 : ((1 : ℤ) + (r : ℕ) - ((r + 1 : ℕ) : ℤ)) = (0 : ℤ) := by omega
  have hexp1 : ((1 : ℤ) + (r : ℕ) - (r : ℕ)) = (1 : ℤ) := by omega
  rw [hsnoc, hexp0, hexp1, zpow_zero, zpow_one, mul_one, neg_pow z k]
  have h1 : (-1 : 𝕜) ^ k * (-1 : 𝕜) ^ k = 1 := by
    rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  calc q ^ k.choose 2 *
          ((∏ i : Fin r, TauCeti.qPochhammer (a i) q k) /
            (TauCeti.qPochhammer q q k * ∏ j : Fin r, TauCeti.qPochhammer (b j) q k) * z ^ k)
      = (∏ i : Fin r, TauCeti.qPochhammer (a i) q k) /
            (TauCeti.qPochhammer q q k * ∏ j : Fin r, TauCeti.qPochhammer (b j) q k) *
          (((-1 : 𝕜) ^ k * (-1 : 𝕜) ^ k) * (q ^ k.choose 2 * z ^ k)) := by
        rw [h1, one_mul]; ring
    _ = _ := by ring

end HypergeomSpecializations

end Papers.arxiv_2502_20109
