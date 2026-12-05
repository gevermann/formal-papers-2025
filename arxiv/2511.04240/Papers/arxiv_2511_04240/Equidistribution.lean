/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: P\'eter P. Varj\'u, Max Wenqiang Xu, "A
   random polynomial with multiplicative coefficients is almost surely irreducible",
   arXiv:2511.04240 (v2), https://arxiv.org/abs/2511.04240 (DOI:
   https://doi.org/10.1093/imrn/rnag178). Original paper copyright (c) 2025-2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Papers.arxiv_2511_04240.ExceptionalPoly
public import Papers.arxiv_2511_04240.Models

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.NumberTheory.Bertrand

/-!
# Equidistribution of Unexceptional Jet Random Walks

Complete, `sorry`-free, **Standard Lean axioms** Lean 4 formalization of Proposition
`pr:unexceptional` from Section 3 of Péter P. Varjú and Max Wenqiang Xu, *A random polynomial with
multiplicative coefficients is almost surely irreducible* (`arXiv:2511.04240`,
`Fekete_Polynomial.tex`).

## Main declarations

- **Elementary Fourier and trigonometric estimates**:
  - `Papers.arxiv_2511_04240.abs_cos_two_pi_mul_val_div_le_exp`: the cosine decay bound
    $|\cos(2\pi b / q)| \le \exp(-2 (|2b|_q / q)^2)$ for $b \in \mathbb{Z} / q\mathbb{Z}$.
  - `boolCube_charFun_eq_prod_cos`: exact product formula for the 2D discrete Fourier
    transform of a Rademacher sum on $(\mathbb{Z} / q\mathbb{Z})^2$.
  - `boolCube_fiber_sub_inv_sq_le_of_charFun_le`: 2D discrete Fourier inversion bound on
    $(\mathbb{Z} / q\mathbb{Z})^2$.
- **Unexceptional jet equidistribution (Proposition `pr:unexceptional`)**:
  - `exists_prime_threshold_jet_boolCube_equidistribution`: Boolean-cube fiber formulation
    for $Y = \sum_{i \in I} X_i (a^i, i a^{i-1})$ over $\mathbb{F}_q^2$.
  - `exists_prime_threshold_jet_equidistribution`: `multMeasure`
    formulation directly matching $|\mathbb{P}[Y = x] - 1 / q^2| < q^{-10}$.
- **Prime-slice shift bridge for `Models.lean`**:
  - `card_filter_upperPrimeJetFun_eq_shifted`: exact index-shift identity $p \mapsto p - 1$
    identifying the fiber counts of `Papers.arxiv_2511_04240.upperPrimeJetFun` with the Boolean-cube
    jet sum on `(Papers.arxiv_2511_04240.upperPrimeSlice d).image (· - 1)`.
  - `Papers.arxiv_2511_04240.exists_prime_threshold_upperPrimeJetFun_equidistribution`: Proposition
    `pr:unexceptional` specialized to `upperPrimeJetFun` for direct input into
    `Papers.arxiv_2511_04240.abs_toReal_multMeasure_randShiftPoly_jet_sub_lt`.
- **Non-vacuity witness**:
  - `exists_unexceptional_equidistribution_witness`: proves that for every $l \ge 3$ and
    every prime threshold $q_0$, the hypotheses of Proposition `pr:unexceptional` are jointly
    satisfied on a genuine non-exceptional residue $a \in \mathbb{F}_q$ with $m \ge q^{5/(l+1)}$
    pairwise disjoint arithmetic progressions.

## Source correspondence

Corresponds to `Fekete_Polynomial.tex`:
- Section 3 (`\label{pr:unexceptional}`, lines 474–493 and proof lines 714–764):
  `Papers.arxiv_2511_04240.exists_prime_threshold_jet_boolCube_equidistribution`,
  `Papers.arxiv_2511_04240.exists_prime_threshold_jet_equidistribution`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2511_04240

/-! ### Elementary Trigonometric, Exponential, and Modular Bounds -/

section ElementaryBounds

private lemma abs_cos_add_int_mul_pi (θ : ℝ) (n : ℤ) :
    |Real.cos (θ + (n : ℝ) * Real.pi)| = |Real.cos θ| := by
  induction n using Int.induction_on with
  | zero => simp
  | succ k ih =>
    have h : θ + ((k + 1 : ℤ) : ℝ) * Real.pi = (θ + ((k : ℤ) : ℝ) * Real.pi) + Real.pi := by
      push_cast
      ring
    rw [h, Real.cos_add_pi, abs_neg, ih]
  | pred k ih =>
    have h : θ + (((-k - 1 : ℤ)) : ℝ) * Real.pi = (θ + ((-k : ℤ) : ℝ) * Real.pi) - Real.pi := by
      push_cast
      ring
    rw [h, Real.cos_sub_pi, abs_neg, ih]

/-- Elementary cosine decay estimate on `ZMod q`:
`|\cos(2 \pi b / q)| \le \exp(-2 (|2 b|_q / q)^2)`. -/
theorem abs_cos_two_pi_mul_val_div_le_exp {q : ℕ} [NeZero q] (b : ZMod q) :
    |Real.cos (2 * Real.pi * (b.val : ℝ) / (q : ℝ))| ≤
      Real.exp (-2 * ((((2 * b).valMinAbs).natAbs : ℝ) / (q : ℝ)) ^ 2) := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hq_ne : (q : ℝ) ≠ 0 := hq_pos.ne'
  let c : ℤ := (2 * b).valMinAbs
  have hmod : ((2 * (b.val : ℤ) - c : ℤ) : ZMod q) = 0 := by
    push_cast
    rw [ZMod.natCast_zmod_val, ZMod.coe_valMinAbs, sub_self]
  obtain ⟨n, hn⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mp hmod
  have h2b : (2 : ℝ) * (b.val : ℝ) = (c : ℝ) + (n : ℝ) * (q : ℝ) := by
    have hn' : (2 * (b.val : ℤ) : ℤ) = c + n * (q : ℤ) := by linarith
    exact_mod_cast hn'
  have harg : 2 * Real.pi * (b.val : ℝ) / (q : ℝ) =
      Real.pi * (c : ℝ) / (q : ℝ) + (n : ℝ) * Real.pi := by
    field_simp [hq_ne]; nlinarith [h2b]
  have habs_c : |Real.cos (Real.pi * (c : ℝ) / (q : ℝ))| =
      |Real.cos (Real.pi * (c.natAbs : ℝ) / (q : ℝ))| := by
    rcases le_or_gt 0 c with hc | hc
    · rw [show (c.natAbs : ℝ) = (c : ℝ) by
        rw [show (c.natAbs : ℝ) = ((c.natAbs : ℤ) : ℝ) by simp, Int.natAbs_of_nonneg hc]]
    · rw [show (c.natAbs : ℝ) = -(c : ℝ) by
        have h2 : (c.natAbs : ℤ) = -c := by omega
        rw [show (c.natAbs : ℝ) = ((c.natAbs : ℤ) : ℝ) by simp, h2, Int.cast_neg]]
      rw [show Real.pi * -(c : ℝ) / (q : ℝ) = -(Real.pi * (c : ℝ) / (q : ℝ)) by ring, Real.cos_neg]
  rw [harg, abs_cos_add_int_mul_pi, habs_c]
  let u : ℝ := (c.natAbs : ℝ) / (q : ℝ)
  have hu_le_half : u ≤ 1 / 2 := by
    have hnat : 2 * c.natAbs ≤ q := by
      have hle : c.natAbs ≤ q / 2 := ZMod.natAbs_valMinAbs_le (2 * b); omega
    have hreal : 2 * (c.natAbs : ℝ) ≤ (q : ℝ) := by exact_mod_cast hnat
    dsimp [u]; rw [div_le_div_iff₀ hq_pos (by norm_num : (0 : ℝ) < 2)]; linarith
  have hpiu_nonneg : 0 ≤ Real.pi * u := mul_nonneg Real.pi_pos.le (by positivity)
  have hcos_nonneg : 0 ≤ Real.cos (Real.pi * u) :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], by nlinarith [Real.pi_pos, hu_le_half]⟩
  rw [show Real.pi * (c.natAbs : ℝ) / (q : ℝ) = Real.pi * u by dsimp [u]; ring,
    abs_of_nonneg hcos_nonneg]
  have h1 := Real.cos_le_one_sub_mul_cos_sq
    (by rw [abs_of_nonneg hpiu_nonneg]; nlinarith [Real.pi_pos, hu_le_half] :
      |Real.pi * u| ≤ Real.pi)
  have heq : 1 - 2 / Real.pi ^ 2 * (Real.pi * u) ^ 2 = 1 - 2 * u ^ 2 := by
    field_simp [Real.pi_pos.ne']
  calc Real.cos (Real.pi * u)
      ≤ 1 - 2 * u ^ 2 := by rwa [heq] at h1
    _ = -2 * u ^ 2 + 1 := by ring
    _ ≤ Real.exp (-2 * u ^ 2) := Real.add_one_le_exp (-2 * u ^ 2)

private lemma ten_mul_log_le_rpow_threshold {l q : ℕ}
    (hq : (10 * (l + 1) ^ 3) ^ (2 * (l + 1)) ≤ q) :
    10 * Real.log (q : ℝ) ≤ 2 * (q : ℝ) ^ (1 / ((l : ℝ) + 1)) / ((l : ℝ) + 1) ^ 2 := by
  have hL_pos : (0 : ℝ) < (l : ℝ) + 1 := by positivity
  have hq_pos : (0 : ℝ) < (q : ℝ) := by
    exact_mod_cast (Nat.one_le_pow (2 * (l + 1)) (10 * (l + 1) ^ 3) (by positivity)).trans hq
  let s : ℝ := 1 / (2 * ((l : ℝ) + 1))
  have hs_pos : 0 < s := by positivity
  have hqs_pos : 0 < (q : ℝ) ^ s := Real.rpow_pos_of_pos hq_pos s
  have hlog_le : s * Real.log (q : ℝ) ≤ (q : ℝ) ^ s := by
    rw [← Real.log_rpow hq_pos]
    exact (Real.log_le_sub_one_of_pos hqs_pos).trans (by linarith)
  have hlog_q : Real.log (q : ℝ) ≤ 2 * ((l : ℝ) + 1) * (q : ℝ) ^ s := by
    have hmul := mul_le_mul_of_nonneg_left hlog_le (show (0 : ℝ) ≤ 2 * ((l : ℝ) + 1) by positivity)
    rwa [show 2 * ((l : ℝ) + 1) * (s * Real.log (q : ℝ)) = Real.log (q : ℝ) by
      dsimp [s]; field_simp [hL_pos.ne']] at hmul
  have h10_le : 10 * ((l : ℝ) + 1) ^ 3 ≤ (q : ℝ) ^ s := by
    have hpow_le : (10 * ((l : ℝ) + 1) ^ 3) ^ (2 * (l + 1)) ≤ (q : ℝ) := by exact_mod_cast hq
    have hrhs := Real.rpow_le_rpow (by positivity) hpow_le hs_pos.le
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)] at hrhs
    have hexp : ((2 * (l + 1) : ℕ) : ℝ) * s = 1 := by
      dsimp [s]; push_cast; field_simp [hL_pos.ne']
    rwa [hexp, Real.rpow_one] at hrhs
  have hmain : 5 * ((l : ℝ) + 1) ^ 2 * Real.log (q : ℝ) ≤ (q : ℝ) ^ (1 / ((l : ℝ) + 1)) := by
    calc 5 * ((l : ℝ) + 1) ^ 2 * Real.log (q : ℝ)
        ≤ 5 * ((l : ℝ) + 1) ^ 2 * (2 * ((l : ℝ) + 1) * (q : ℝ) ^ s) :=
          mul_le_mul_of_nonneg_left hlog_q (by positivity)
      _ = 10 * ((l : ℝ) + 1) ^ 3 * (q : ℝ) ^ s := by ring
      _ ≤ (q : ℝ) ^ s * (q : ℝ) ^ s := mul_le_mul_of_nonneg_right h10_le hqs_pos.le
      _ = (q : ℝ) ^ (s + s) := (Real.rpow_add hq_pos s s).symm
      _ = (q : ℝ) ^ (1 / ((l : ℝ) + 1)) := by
          congr 1; dsimp [s]; field_simp [hL_pos.ne']; ring
  rw [le_div_iff₀ (by positivity : (0 : ℝ) < ((l : ℝ) + 1) ^ 2)]
  linarith

private lemma derivPairTerm_eq_dot {q : ℕ} (a ξ₁ ξ₂ : ZMod q) (i : ℕ) :
    ξ₁ * a ^ i + ξ₂ * ((i : ZMod q) * a ^ (i - 1)) = derivPairTerm a ξ₁ ξ₂ i := by
  cases i with
  | zero => simp [derivPairTerm_zero]
  | succ m => rw [derivPairTerm_succ]; simp [mul_assoc]

private lemma derivPairTerm_two_mul {q : ℕ} (a ξ₁ ξ₂ : ZMod q) (i : ℕ) :
    derivPairTerm a (2 * ξ₁) (2 * ξ₂) i = 2 * derivPairTerm a ξ₁ ξ₂ i := by
  cases i with
  | zero => simp [derivPairTerm_zero]
  | succ m => simp only [derivPairTerm_succ]; ring

private lemma step_lt_prime_of_not_exceptional {l q K : ℕ} [Fact (Nat.Prime q)]
    (hl : 3 ≤ l) (hq3 : 3 ≤ q) {a : ZMod q}
    (ha : ∀ k ∈ Finset.Icc 1 K, ¬ IsExceptionalResidue l q (a ^ k)) :
    K < q - 1 := by
  by_contra hK
  push Not at hK
  have hnot := ha (q - 1) (Finset.mem_Icc.mpr ⟨by omega, hK⟩)
  rcases eq_or_ne a 0 with rfl | ha0
  · rw [zero_pow (by omega : q - 1 ≠ 0)] at hnot
    exact hnot (zero_isExceptionalResidue (by omega) (by omega))
  · rw [ZMod.pow_card_sub_one_eq_one ha0] at hnot
    exact hnot (one_isExceptionalResidue (by omega) (by omega))

end ElementaryBounds

/-! ### Two-Dimensional Discrete Fourier Inversion on `ZMod q × ZMod q` -/

section DiscreteFourier2D

private lemma stdAddChar_add_neg_div_two {q : ℕ} [NeZero q] (b : ZMod q) :
    (ZMod.stdAddChar b + ZMod.stdAddChar (-b)) / 2 =
      (Real.cos (2 * Real.pi * (b.val : ℝ) / (q : ℝ)) : ℂ) := by
  have h1 : ZMod.stdAddChar b =
      Complex.exp (2 * Real.pi * Complex.I * (b.val : ℂ) / (q : ℂ)) := by
    conv_lhs => rw [← show ((b.val : ℤ) : ZMod q) = b by simp]
    simpa using ZMod.stdAddChar_coe (N := q) (b.val : ℤ)
  have h2 : ZMod.stdAddChar (-b) =
      Complex.exp (2 * Real.pi * Complex.I * (-(b.val : ℂ)) / (q : ℂ)) := by
    have hnb : ((-(b.val : ℤ) : ℤ) : ZMod q) = -b := by push_cast; rw [ZMod.natCast_zmod_val]
    conv_lhs => rw [← hnb]
    simpa using ZMod.stdAddChar_coe (N := q) (-(b.val : ℤ))
  rw [h1, h2, Complex.ofReal_cos, Complex.cos]
  congr 1; congr 1 <;> (congr 1; push_cast; ring)

private lemma sum_stdAddChar_mul {q : ℕ} [NeZero q] (t : ZMod q) :
    (∑ ξ : ZMod q, ZMod.stdAddChar (ξ * t)) = if t = 0 then (q : ℂ) else 0 := by
  split_ifs with h
  · simp [h]
  · rw [show (fun ξ : ZMod q ↦ ZMod.stdAddChar (ξ * t)) = fun ξ ↦ ZMod.stdAddChar (t * ξ) by
      funext ξ; rw [mul_comm]]
    exact AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar q h)

private lemma sum_stdAddChar_dot {q : ℕ} [NeZero q] (y x : ZMod q × ZMod q) :
    (∑ ξ : ZMod q × ZMod q, ZMod.stdAddChar (ξ.1 * (y.1 - x.1) + ξ.2 * (y.2 - x.2))) =
      if y = x then (q : ℂ) ^ 2 else 0 := by
  have hsplit :
      (∑ ξ : ZMod q × ZMod q, ZMod.stdAddChar (ξ.1 * (y.1 - x.1) + ξ.2 * (y.2 - x.2))) =
        (∑ ξ₁ : ZMod q, ZMod.stdAddChar (ξ₁ * (y.1 - x.1))) *
          (∑ ξ₂ : ZMod q, ZMod.stdAddChar (ξ₂ * (y.2 - x.2))) := by
    rw [Fintype.sum_prod_type, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun ξ₁ _ ↦ Finset.sum_congr rfl fun ξ₂ _ ↦
      (ZMod.stdAddChar (N := q)).map_add_eq_mul _ _
  rw [hsplit, sum_stdAddChar_mul, sum_stdAddChar_mul]
  by_cases h1 : y.1 - x.1 = 0 <;> by_cases h2 : y.2 - x.2 = 0
  · have hyx : y = x := Prod.ext (sub_eq_zero.mp h1) (sub_eq_zero.mp h2)
    simp [hyx, sq]
  · have hyx : y ≠ x := fun h ↦ h2 (by rw [h, sub_self]); simp [h1, h2, hyx]
  · have hyx : y ≠ x := fun h ↦ h1 (by rw [h, sub_self]); simp [h1, h2, hyx]
  · have hyx : y ≠ x := fun h ↦ h1 (by rw [h, sub_self]); simp [h1, h2, hyx]

private lemma stdAddChar_sum {q : ℕ} [NeZero q] {ι : Type*} (s : Finset ι) (f : ι → ZMod q) :
    ZMod.stdAddChar (∑ i ∈ s, f i) = ∏ i ∈ s, ZMod.stdAddChar (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha,
      (ZMod.stdAddChar (N := q)).map_add_eq_mul, ih]

private lemma sum_pi_bool_prod {α : Type*} [Fintype α] [DecidableEq α] (g : α → Bool → ℂ) :
    (∑ ε : α → Bool, ∏ i : α, g i (ε i)) = ∏ i : α, (g i true + g i false) := by
  rw [← Fintype.prod_sum g]
  exact Finset.prod_congr rfl fun i _ ↦ Fintype.sum_bool _

/-- Product formula for the 2D discrete Fourier transform of a Rademacher sum
`∑ i : I, ± v i` over `ZMod q × ZMod q`. -/
theorem boolCube_charFun_eq_prod_cos {q : ℕ} [NeZero q]
    (I : Finset ℕ) (v : ℕ → ZMod q × ZMod q) (ξ : ZMod q × ZMod q) :
    (1 / (2 : ℂ) ^ I.card) *
        (∑ ε : I → Bool,
          ZMod.stdAddChar
            (ξ.1 * (∑ i : I, (if ε i then (1 : ZMod q) else -1) • v i.1).1 +
              ξ.2 * (∑ i : I, (if ε i then (1 : ZMod q) else -1) • v i.1).2)) =
      ∏ i : I,
        (Real.cos
          (2 * Real.pi * ((ξ.1 * (v i.1).1 + ξ.2 * (v i.1).2).val : ℝ) / (q : ℝ)) : ℂ) := by
  let b : I → ZMod q := fun i ↦ ξ.1 * (v i.1).1 + ξ.2 * (v i.1).2
  let g : I → Bool → ℂ := fun i s ↦ ZMod.stdAddChar ((if s then (1 : ZMod q) else -1) * b i)
  have hterm : ∀ ε : I → Bool,
      ZMod.stdAddChar
        (ξ.1 * (∑ i : I, (if ε i then (1 : ZMod q) else -1) • v i.1).1 +
          ξ.2 * (∑ i : I, (if ε i then (1 : ZMod q) else -1) • v i.1).2) =
        ∏ i : I, g i (ε i) := by
    intro ε
    have hdot :
        ξ.1 * (∑ i : I, (if ε i then (1 : ZMod q) else -1) • v i.1).1 +
          ξ.2 * (∑ i : I, (if ε i then (1 : ZMod q) else -1) • v i.1).2 =
          ∑ i : I, (if ε i then (1 : ZMod q) else -1) * b i := by
      rw [Prod.fst_sum, Prod.snd_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp [b]
      cases ε i
      · simp; ring
      · simp
    rw [hdot, stdAddChar_sum]
  simp_rw [hterm]
  rw [sum_pi_bool_prod g, show (2 : ℂ) ^ I.card = ∏ _i : I, (2 : ℂ) by simp,
    one_div, ← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [show (2 : ℂ)⁻¹ * (g i true + g i false) =
      (ZMod.stdAddChar (b i) + ZMod.stdAddChar (-b i)) / 2 by
        dsimp [g]; simp [div_eq_inv_mul],
    stdAddChar_add_neg_div_two]

/-- Two-dimensional discrete Fourier inversion bound on `ZMod q × ZMod q`: if every nontrivial
Fourier coefficient `∏ i : I, cos(2π (ξ · v i) / q)` has absolute value at most `M`, then every
fiber probability of the Rademacher sum `∑ i : I, ± v i` differs from `1 / q ^ 2` by at most
`((q ^ 2 - 1) / q ^ 2) * M`. -/
theorem boolCube_fiber_sub_inv_sq_le_of_charFun_le {q : ℕ} [NeZero q]
    (I : Finset ℕ) (v : ℕ → ZMod q × ZMod q) {M : ℝ}
    (hhat : ∀ ξ : ZMod q × ZMod q, ξ ≠ (0, 0) →
      |∏ i : I, Real.cos
        (2 * Real.pi * ((ξ.1 * (v i.1).1 + ξ.2 * (v i.1).2).val : ℝ) / (q : ℝ))| ≤ M)
    (x : ZMod q × ZMod q) :
    |((Finset.univ.filter fun ε : I → Bool ↦
        (∑ i : I, (if ε i then (1 : ZMod q) else -1) • v i.1) = x).card : ℝ) /
        (2 : ℝ) ^ I.card - 1 / (q : ℝ) ^ 2| ≤
      (((q : ℝ) ^ 2 - 1) / (q : ℝ) ^ 2) * M := by
  let Y : (I → Bool) → ZMod q × ZMod q :=
    fun ε ↦ ∑ i : I, (if ε i then (1 : ZMod q) else -1) • v i.1
  let cHat : ZMod q × ZMod q → ℂ := fun ξ ↦
    ∏ i : I, (Real.cos
      (2 * Real.pi * ((ξ.1 * (v i.1).1 + ξ.2 * (v i.1).2).val : ℝ) / (q : ℝ)) : ℂ)
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hq_ne : (q : ℂ) ≠ 0 := by exact_mod_cast hq_pos.ne'
  have hinv :
      (((Finset.univ.filter fun ε : I → Bool ↦ Y ε = x).card : ℝ) / (2 : ℝ) ^ I.card : ℂ) =
        (1 / (q : ℂ) ^ 2) *
          ∑ ξ : ZMod q × ZMod q,
            ZMod.stdAddChar (-(ξ.1 * x.1 + ξ.2 * x.2)) * cHat ξ := by
    have hdouble :
        ((Finset.univ.filter fun ε : I → Bool ↦ Y ε = x).card : ℂ) * (q : ℂ) ^ 2 =
          ∑ ξ : ZMod q × ZMod q,
            ZMod.stdAddChar (-(ξ.1 * x.1 + ξ.2 * x.2)) *
              ∑ ε : I → Bool, ZMod.stdAddChar (ξ.1 * (Y ε).1 + ξ.2 * (Y ε).2) := by
      rw [show ((Finset.univ.filter fun ε : I → Bool ↦ Y ε = x).card : ℂ) * (q : ℂ) ^ 2 =
          ∑ ε : I → Bool, if Y ε = x then (q : ℂ) ^ 2 else 0 by
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]]
      simp_rw [← sum_stdAddChar_dot (q := q) _ x]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun ξ _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun ε _ ↦ ?_
      rw [← (ZMod.stdAddChar (N := q)).map_add_eq_mul]
      congr 1; ring
    have h1 :
        ((Finset.univ.filter fun ε : I → Bool ↦ Y ε = x).card : ℂ) =
          (1 / (q : ℂ) ^ 2) *
            ∑ ξ : ZMod q × ZMod q,
              ZMod.stdAddChar (-(ξ.1 * x.1 + ξ.2 * x.2)) *
                ∑ ε : I → Bool, ZMod.stdAddChar (ξ.1 * (Y ε).1 + ξ.2 * (Y ε).2) := by
      rw [← hdouble]; field_simp [hq_ne]
    push_cast
    rw [h1, Finset.mul_sum, Finset.sum_div, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ξ _ ↦ ?_
    dsimp only [cHat]
    rw [← boolCube_charFun_eq_prod_cos I v ξ]
    ring
  have hdiff :
      ((((Finset.univ.filter fun ε : I → Bool ↦ Y ε = x).card : ℝ) / (2 : ℝ) ^ I.card -
          1 / (q : ℝ) ^ 2 : ℝ) : ℂ) =
        (1 / (q : ℂ) ^ 2) *
          ∑ ξ ∈ Finset.univ.erase ((0 : ZMod q), (0 : ZMod q)),
            ZMod.stdAddChar (-(ξ.1 * x.1 + ξ.2 * x.2)) * cHat ξ := by
    push_cast
    rw [show ((Finset.univ.filter fun ε : I → Bool ↦ Y ε = x).card : ℂ) / (2 : ℂ) ^ I.card =
        (((Finset.univ.filter fun ε : I → Bool ↦ Y ε = x).card : ℝ) / (2 : ℝ) ^ I.card : ℂ) by
          push_cast; rfl,
      hinv, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ ((0 : ZMod q), (0 : ZMod q)))]
    simp only [zero_mul, add_zero, neg_zero, AddChar.map_zero_eq_one,
      show cHat (0, 0) = 1 by simp [cHat], mul_one]
    ring
  rw [show |((Finset.univ.filter fun ε : I → Bool ↦ Y ε = x).card : ℝ) / (2 : ℝ) ^ I.card -
        1 / (q : ℝ) ^ 2| =
      ‖(1 / (q : ℂ) ^ 2) *
        ∑ ξ ∈ Finset.univ.erase ((0 : ZMod q), (0 : ZMod q)),
          ZMod.stdAddChar (-(ξ.1 * x.1 + ξ.2 * x.2)) * cHat ξ‖ by
      rw [← hdiff, Complex.norm_real, Real.norm_eq_abs],
    norm_mul, show ‖(1 / (q : ℂ) ^ 2)‖ = 1 / (q : ℝ) ^ 2 by simp]
  have hsum_le :
      ‖∑ ξ ∈ Finset.univ.erase ((0 : ZMod q), (0 : ZMod q)),
          ZMod.stdAddChar (-(ξ.1 * x.1 + ξ.2 * x.2)) * cHat ξ‖ ≤
        ((Finset.univ.erase ((0 : ZMod q), (0 : ZMod q))).card : ℝ) * M := by
    calc ‖∑ ξ ∈ Finset.univ.erase ((0 : ZMod q), (0 : ZMod q)),
            ZMod.stdAddChar (-(ξ.1 * x.1 + ξ.2 * x.2)) * cHat ξ‖
        ≤ ∑ ξ ∈ Finset.univ.erase ((0 : ZMod q), (0 : ZMod q)),
            ‖ZMod.stdAddChar (-(ξ.1 * x.1 + ξ.2 * x.2)) * cHat ξ‖ := norm_sum_le _ _
      _ ≤ ∑ _ξ ∈ Finset.univ.erase ((0 : ZMod q), (0 : ZMod q)), M := by
          refine Finset.sum_le_sum fun ξ hξ ↦ ?_
          rw [norm_mul, ZMod.stdAddChar_apply, Circle.norm_coe, one_mul,
            show cHat ξ = ((∏ i : I, Real.cos
              (2 * Real.pi * ((ξ.1 * (v i.1).1 + ξ.2 * (v i.1).2).val : ℝ) / (q : ℝ)) : ℝ) : ℂ)
              by simp [cHat],
            Complex.norm_real, Real.norm_eq_abs]
          exact hhat ξ (Finset.mem_erase.mp hξ).1
      _ = ((Finset.univ.erase ((0 : ZMod q), (0 : ZMod q))).card : ℝ) * M := by
          rw [Finset.sum_const, nsmul_eq_mul]
  have hcard_erase :
      ((Finset.univ.erase ((0 : ZMod q), (0 : ZMod q))).card : ℝ) = (q : ℝ) ^ 2 - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_prod,
      ZMod.card, Nat.cast_sub
        (Nat.one_le_iff_ne_zero.mpr (mul_ne_zero (NeZero.ne q) (NeZero.ne q)))]
    push_cast; ring
  calc (1 / (q : ℝ) ^ 2) *
        ‖∑ ξ ∈ Finset.univ.erase ((0 : ZMod q), (0 : ZMod q)),
          ZMod.stdAddChar (-(ξ.1 * x.1 + ξ.2 * x.2)) * cHat ξ‖
      ≤ (1 / (q : ℝ) ^ 2) *
          (((Finset.univ.erase ((0 : ZMod q), (0 : ZMod q))).card : ℝ) * M) :=
        mul_le_mul_of_nonneg_left hsum_le (by positivity)
    _ = (((q : ℝ) ^ 2 - 1) / (q : ℝ) ^ 2) * M := by rw [hcard_erase]; ring

end DiscreteFourier2D

/-! ### Proposition `pr:unexceptional`: Equidistribution for Unexceptional Residues -/

section UnexceptionalEquidistribution

private lemma prod_le_prod_of_nonneg {s : Finset ℕ} {g₁ g₂ : ℕ → ℝ}
    (hg₁ : ∀ i ∈ s, 0 ≤ g₁ i) (hle : ∀ i ∈ s, g₁ i ≤ g₂ i) :
    ∏ i ∈ s, g₁ i ≤ ∏ i ∈ s, g₂ i := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have h1 := hg₁ a (Finset.mem_insert_self a s)
    have h2 := hle a (Finset.mem_insert_self a s)
    exact mul_le_mul h2
      (ih (fun i hi ↦ hg₁ i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hle i (Finset.mem_insert_of_mem hi)))
      (Finset.prod_nonneg fun i hi ↦ hg₁ i (Finset.mem_insert_of_mem hi))
      (h1.trans h2)

private lemma prod_abs_cos_le_zpow_neg_ten {l q m : ℕ} [NeZero q]
    (hq_exp : (10 * (l + 1) ^ 3) ^ (2 * (l + 1)) ≤ q)
    (hm : (q : ℝ) ^ (5 / ((l : ℝ) + 1)) ≤ (m : ℝ))
    {I S : Finset ℕ} (hS_sub : S ⊆ I) (hS_card : S.card = m) (b : ℕ → ZMod q)
    (hS_large : ∀ i ∈ S,
      (q : ℝ) ^ (1 - 2 / ((l : ℝ) + 1)) / ((l : ℝ) + 1) ≤ (((2 * b i).valMinAbs).natAbs : ℝ)) :
    ∏ i ∈ I, |Real.cos (2 * Real.pi * ((b i).val : ℝ) / (q : ℝ))| ≤ (q : ℝ) ^ (-10 : ℤ) := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  let f : ℕ → ℝ := fun i ↦ |Real.cos (2 * Real.pi * ((b i).val : ℝ) / (q : ℝ))|
  let c : ℝ := 2 * (q : ℝ) ^ (-4 / ((l : ℝ) + 1)) / ((l : ℝ) + 1) ^ 2
  have hrest_le : ∏ i ∈ I \ S, f i ≤ 1 :=
    (prod_le_prod_of_nonneg (fun i _ ↦ abs_nonneg _)
      (fun i _ ↦ Real.abs_cos_le_one _)).trans_eq Finset.prod_const_one
  have hS_le : ∀ i ∈ S, f i ≤ Real.exp (-c) := by
    intro i hi
    have hdiv : (q : ℝ) ^ (-2 / ((l : ℝ) + 1)) / ((l : ℝ) + 1) ≤
        (((2 * b i).valMinAbs).natAbs : ℝ) / (q : ℝ) := by
      have hq_div := div_le_div_of_nonneg_right (hS_large i hi) hq_pos.le
      have hsimp : ((q : ℝ) ^ (1 - 2 / ((l : ℝ) + 1)) / ((l : ℝ) + 1)) / (q : ℝ) =
          (q : ℝ) ^ (-2 / ((l : ℝ) + 1)) / ((l : ℝ) + 1) := by
        rw [div_right_comm]
        congr 1
        conv_lhs => arg 2; rw [← Real.rpow_one (q : ℝ)]
        rw [← Real.rpow_sub hq_pos]
        congr 1
        ring
      rwa [hsimp] at hq_div
    have hsq : (q : ℝ) ^ (-4 / ((l : ℝ) + 1)) / ((l : ℝ) + 1) ^ 2 ≤
        ((((2 * b i).valMinAbs).natAbs : ℝ) / (q : ℝ)) ^ 2 := by
      have hpow := pow_le_pow_left₀ (by positivity) hdiv 2
      have hsq_eq : ((q : ℝ) ^ (-2 / ((l : ℝ) + 1)) / ((l : ℝ) + 1)) ^ 2 =
          (q : ℝ) ^ (-4 / ((l : ℝ) + 1)) / ((l : ℝ) + 1) ^ 2 := by
        rw [div_pow, ← Real.rpow_natCast, ← Real.rpow_mul hq_pos.le]
        congr 2
        push_cast
        ring
      rwa [hsq_eq] at hpow
    refine (abs_cos_two_pi_mul_val_div_le_exp (b i)).trans (Real.exp_le_exp.mpr ?_)
    have hc_eq : 2 * ((q : ℝ) ^ (-4 / ((l : ℝ) + 1)) / ((l : ℝ) + 1) ^ 2) = c := by dsimp [c]; ring
    linarith
  have hprod_S : ∏ i ∈ S, f i ≤ Real.exp (-(m : ℝ) * c) := by
    calc ∏ i ∈ S, f i
        ≤ ∏ _i ∈ S, Real.exp (-c) := prod_le_prod_of_nonneg (fun i _ ↦ abs_nonneg _) hS_le
      _ = Real.exp (-(m : ℝ) * c) := by
          rw [Finset.prod_const, ← Real.exp_nat_mul, hS_card]
          ring_nf
  have hmc_ge : 10 * Real.log (q : ℝ) ≤ (m : ℝ) * c := by
    calc 10 * Real.log (q : ℝ)
        ≤ 2 * (q : ℝ) ^ (1 / ((l : ℝ) + 1)) / ((l : ℝ) + 1) ^ 2 :=
          ten_mul_log_le_rpow_threshold hq_exp
      _ = (q : ℝ) ^ (5 / ((l : ℝ) + 1)) * c := by
          dsimp [c]
          have hadd : (q : ℝ) ^ (5 / ((l : ℝ) + 1)) * (q : ℝ) ^ (-4 / ((l : ℝ) + 1)) =
              (q : ℝ) ^ (1 / ((l : ℝ) + 1)) := by
            rw [← Real.rpow_add hq_pos]
            congr 1
            ring
          rw [← hadd]
          ring
      _ ≤ (m : ℝ) * c := mul_le_mul_of_nonneg_right hm (by positivity)
  have hexp_le : Real.exp (-(m : ℝ) * c) ≤ (q : ℝ) ^ (-10 : ℤ) := by
    have hq10 : (q : ℝ) ^ (-10 : ℤ) = Real.exp (-10 * Real.log (q : ℝ)) := by
      rw [← Real.rpow_intCast, Real.rpow_def_of_pos hq_pos]
      push_cast
      ring_nf
    rw [hq10]
    exact Real.exp_le_exp.mpr (by linarith)
  rw [← Finset.prod_sdiff hS_sub]
  calc (∏ i ∈ I \ S, f i) * (∏ i ∈ S, f i)
      ≤ 1 * Real.exp (-(m : ℝ) * c) :=
        mul_le_mul hrest_le hprod_S (Finset.prod_nonneg fun i _ ↦ abs_nonneg _) zero_le_one
    _ = Real.exp (-(m : ℝ) * c) := one_mul _
    _ ≤ (q : ℝ) ^ (-10 : ℤ) := hexp_le

/-- **Proposition `pr:unexceptional` (Boolean-cube form):** for every `l ≥ 3`, there exists a
prime threshold `q₀ ≥ 2` such that for every prime `q ≥ q₀`, `d ≥ 3`, `K ≥ 1`, every residue
`a : ZMod q` whose powers `a ^ k` (`1 ≤ k ≤ K`) are not `l`-exceptional, every finite index set
`I ⊆ Finset.Icc 0 d` containing `m ≥ q ^ (5 / (l + 1))` pairwise disjoint arithmetic progressions
of length `3 * l ^ 3` with common differences in `[1, K]`, and every `x : ZMod q × ZMod q`, the
uniform Boolean-cube probability that
`∑ i : I, (±1) • (a ^ i, i * a ^ (i - 1)) = x`
differs from `1 / q ^ 2` by strictly less than `q ^ (-10)`. -/
theorem exists_prime_threshold_jet_boolCube_equidistribution (l : ℕ) (hl : 3 ≤ l) :
    ∃ q₀ : ℕ, 2 ≤ q₀ ∧ ∀ q : ℕ, [Fact (Nat.Prime q)] → q₀ ≤ q →
      ∀ d : ℕ, 3 ≤ d → ∀ K : ℕ, 1 ≤ K →
      ∀ a : ZMod q, (∀ k ∈ Finset.Icc 1 K, ¬ IsExceptionalResidue l q (a ^ k)) →
      ∀ I : Finset ℕ, I ⊆ Finset.Icc 0 d →
      ∀ m : ℕ, (q : ℝ) ^ (5 / ((l : ℝ) + 1)) ≤ (m : ℝ) →
      ∀ P : Fin m → ℕ × ℕ,
        (∀ t, 1 ≤ (P t).2 ∧ (P t).2 ≤ K ∧ ∀ j < 3 * l ^ 3, (P t).1 + j * (P t).2 ∈ I) →
        Pairwise (fun s t ↦ Disjoint
          ((Finset.range (3 * l ^ 3)).image fun j ↦ (P s).1 + j * (P s).2)
          ((Finset.range (3 * l ^ 3)).image fun j ↦ (P t).1 + j * (P t).2)) →
      ∀ x : ZMod q × ZMod q,
        |((Finset.univ.filter fun ε : I → Bool ↦
            (∑ i : I, (if ε i then (1 : ZMod q) else -1) •
              (a ^ (i : ℕ), ((i : ℕ) : ZMod q) * a ^ ((i : ℕ) - 1))) = x).card : ℝ) /
            (2 : ℝ) ^ I.card - 1 / (q : ℝ) ^ 2| < (q : ℝ) ^ (-10 : ℤ) := by
  have hl2_ne : l ^ 2 ≠ 0 := pow_ne_zero 2 (by omega)
  obtain ⟨r, hr, hlr, hr2⟩ := Nat.exists_prime_lt_and_le_two_mul (l ^ 2) hl2_ne
  have hlen : l * (r + 1) < 3 * l ^ 3 := by
    have h1 : l * (r + 1) ≤ l * (2 * l ^ 2 + 1) := Nat.mul_le_mul_left l (Nat.succ_le_succ hr2)
    have h2 : l < l ^ 3 := by nlinarith
    linarith [show l * (2 * l ^ 2 + 1) = 2 * l ^ 3 + l by ring]
  obtain ⟨q₁, _, hq₁⟩ := exists_exceptionalResidue_of_small_derivPair_ap l hl
  let q₀ : ℕ := max (max 3 q₁) ((10 * (l + 1) ^ 3) ^ (2 * (l + 1)))
  refine ⟨q₀, le_trans (by norm_num : 2 ≤ 3) ((le_max_left 3 q₁).trans (le_max_left _ _)), ?_⟩
  intro q hq hq_ge _ _ K _ a ha I _ m hm P hP hdisj x
  have hq3 : 3 ≤ q := ((le_max_left 3 q₁).trans (le_max_left _ _)).trans hq_ge
  have hqq₁ : q₁ ≤ q := ((le_max_right 3 q₁).trans (le_max_left _ _)).trans hq_ge
  have hq_exp : (10 * (l + 1) ^ 3) ^ (2 * (l + 1)) ≤ q := (le_max_right _ _).trans hq_ge
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
  have hK_lt : K < q - 1 := step_lt_prime_of_not_exceptional hl hq3 ha
  have h2_ne_zero : (2 : ZMod q) ≠ 0 := by
    intro h2
    have hdvd : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp (by simpa using h2)
    exact (by omega : ¬ q ≤ 2) (Nat.le_of_dvd (by norm_num) hdvd)
  let v : ℕ → ZMod q × ZMod q := fun i ↦ (a ^ i, (i : ZMod q) * a ^ (i - 1))
  have hhat : ∀ ξ : ZMod q × ZMod q, ξ ≠ (0, 0) →
      |∏ i : I, Real.cos
        (2 * Real.pi * ((ξ.1 * (v i.1).1 + ξ.2 * (v i.1).2).val : ℝ) / (q : ℝ))| ≤
        (q : ℝ) ^ (-10 : ℤ) := by
    intro ξ hξ
    have h2ξ : (2 * ξ.1, 2 * ξ.2) ≠ (0, 0) := by
      intro h0
      exact hξ (Prod.ext
        ((mul_eq_zero.mp (congrArg Prod.fst h0)).resolve_left h2_ne_zero)
        ((mul_eq_zero.mp (congrArg Prod.snd h0)).resolve_left h2_ne_zero))
    have hpick : ∀ t : Fin m, ∃ j : ℕ, j < 3 * l ^ 3 ∧
        (q : ℝ) ^ (1 - 2 / ((l : ℝ) + 1)) / ((l : ℝ) + 1) ≤
          (((2 * derivPairTerm a ξ.1 ξ.2 ((P t).1 + j * (P t).2)).valMinAbs).natAbs : ℝ) := by
      intro t
      rcases hP t with ⟨hk1, hkK, _⟩
      have hk_pos : 0 < (P t).2 := by omega
      have hk_ndvd : ¬ q ∣ (P t).2 := Nat.not_dvd_of_pos_of_lt hk_pos (by omega)
      by_contra hall
      push Not at hall
      have hsmall : ∀ j : ℕ, j ≤ l * (r + 1) →
          (((derivPairTerm a (2 * ξ.1) (2 * ξ.2) (j * (P t).2 + (P t).1)).valMinAbs).natAbs : ℝ) <
            (q : ℝ) ^ (1 - 2 / ((l : ℝ) + 1)) / ((l : ℝ) + 1) := by
        intro j hj
        rw [derivPairTerm_two_mul, add_comm (j * (P t).2) (P t).1]
        exact hall j (lt_of_le_of_lt hj hlen)
      exact ha (P t).2 (Finset.mem_Icc.mpr ⟨hk1, hkK⟩)
        (hq₁ r hr hlr q hqq₁ a (2 * ξ.1) (2 * ξ.2) h2ξ (P t).2 (P t).1 hk_pos hk_ndvd hsmall)
    classical
    choose jPick hjPick_lt hjPick_ge using hpick
    let idx : Fin m → ℕ := fun t ↦ (P t).1 + jPick t * (P t).2
    have hidx_mem_ap : ∀ t : Fin m,
        idx t ∈ (Finset.range (3 * l ^ 3)).image fun j ↦ (P t).1 + j * (P t).2 :=
      fun t ↦ Finset.mem_image.mpr ⟨jPick t, Finset.mem_range.mpr (hjPick_lt t), rfl⟩
    have hidx_inj : Function.Injective idx := by
      intro s t hst
      by_contra hne
      exact Finset.disjoint_left.mp (hdisj hne) (hidx_mem_ap s) (hst ▸ hidx_mem_ap t)
    let S : Finset ℕ := Finset.univ.image idx
    have hS_sub : S ⊆ I := by
      intro i hi
      rcases Finset.mem_image.mp hi with ⟨t, _, rfl⟩
      exact (hP t).2.2 (jPick t) (hjPick_lt t)
    have hS_card : S.card = m := by
      rw [Finset.card_image_of_injective _ hidx_inj, Finset.card_univ, Fintype.card_fin]
    have hprod_eq :
        |∏ i : I, Real.cos
          (2 * Real.pi * ((ξ.1 * (v i.1).1 + ξ.2 * (v i.1).2).val : ℝ) / (q : ℝ))| =
          ∏ i ∈ I, |Real.cos (2 * Real.pi * ((derivPairTerm a ξ.1 ξ.2 i).val : ℝ) / (q : ℝ))| := by
      rw [Finset.abs_prod, ← Finset.prod_coe_sort I
        (fun i ↦ |Real.cos (2 * Real.pi * ((derivPairTerm a ξ.1 ξ.2 i).val : ℝ) / (q : ℝ))|)]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      dsimp [v]
      rw [derivPairTerm_eq_dot]
    rw [hprod_eq]
    refine prod_abs_cos_le_zpow_neg_ten hq_exp hm hS_sub hS_card (derivPairTerm a ξ.1 ξ.2) ?_
    intro i hi
    rcases Finset.mem_image.mp hi with ⟨t, _, rfl⟩
    exact hjPick_ge t
  have hmain := boolCube_fiber_sub_inv_sq_le_of_charFun_le I v hhat x
  have hratio_lt : ((q : ℝ) ^ 2 - 1) / (q : ℝ) ^ 2 < 1 := by
    rw [div_lt_one (by positivity)]
    linarith
  have hq10_pos : (0 : ℝ) < (q : ℝ) ^ (-10 : ℤ) := zpow_pos hq_pos _
  exact hmain.trans_lt (by nlinarith)

/-- **Proposition `pr:unexceptional` (`multMeasure` form):** for every `l ≥ 3`, there exists a
prime threshold `q₀ ≥ 2` such that for every prime `q ≥ q₀`, `d ≥ 3`, `K ≥ 1`, every residue
`a : ZMod q` whose powers `a ^ k` (`1 ≤ k ≤ K`) are not `l`-exceptional, every finite index set
`I ⊆ Finset.Icc 0 d` containing `m ≥ q ^ (5 / (l + 1))` pairwise disjoint arithmetic progressions
of length `3 * l ^ 3` with common differences in `[1, K]`, and every `x : ZMod q × ZMod q`,
`|(multMeasure {ω | ∑ i ∈ I, (primeSign ω i : ZMod q) • (a ^ i, i * a ^ (i - 1)) = x}).toReal
  - 1 / q ^ 2| < q ^ (-10)`. -/
theorem exists_prime_threshold_jet_equidistribution (l : ℕ) (hl : 3 ≤ l) :
    ∃ q₀ : ℕ, 2 ≤ q₀ ∧ ∀ q : ℕ, [Fact (Nat.Prime q)] → q₀ ≤ q →
      ∀ d : ℕ, 3 ≤ d → ∀ K : ℕ, 1 ≤ K →
      ∀ a : ZMod q, (∀ k ∈ Finset.Icc 1 K, ¬ IsExceptionalResidue l q (a ^ k)) →
      ∀ I : Finset ℕ, I ⊆ Finset.Icc 0 d →
      ∀ m : ℕ, (q : ℝ) ^ (5 / ((l : ℝ) + 1)) ≤ (m : ℝ) →
      ∀ P : Fin m → ℕ × ℕ,
        (∀ t, 1 ≤ (P t).2 ∧ (P t).2 ≤ K ∧ ∀ j < 3 * l ^ 3, (P t).1 + j * (P t).2 ∈ I) →
        Pairwise (fun s t ↦ Disjoint
          ((Finset.range (3 * l ^ 3)).image fun j ↦ (P s).1 + j * (P s).2)
          ((Finset.range (3 * l ^ 3)).image fun j ↦ (P t).1 + j * (P t).2)) →
      ∀ x : ZMod q × ZMod q,
        |(multMeasure {ω : SampleSpace |
            (∑ i ∈ I, (primeSign ω i : ZMod q) •
              (a ^ i, (i : ZMod q) * a ^ (i - 1))) = x}).toReal - 1 / (q : ℝ) ^ 2| <
          (q : ℝ) ^ (-10 : ℤ) := by
  obtain ⟨q₀, hq₀, hbool⟩ := exists_prime_threshold_jet_boolCube_equidistribution l hl
  refine ⟨q₀, hq₀, fun q hq hq_ge d hd K hK a ha I hI m hm P hP hdisj x ↦ ?_⟩
  let f : (I → Bool) → ZMod q × ZMod q := fun ε ↦
    ∑ i : I, (if ε i then (1 : ZMod q) else -1) •
      (a ^ (i : ℕ), ((i : ℕ) : ZMod q) * a ^ ((i : ℕ) - 1))
  have hcard : (Fintype.card (ZMod q × ZMod q) : ℝ) = (q : ℝ) ^ 2 := by
    simp [sq]
  have hset :
      {ω : SampleSpace |
        (∑ i ∈ I, (primeSign ω i : ZMod q) •
          (a ^ i, (i : ZMod q) * a ^ (i - 1))) = x} =
      {ω : SampleSpace | f (fun p ↦ ω p.1) + 0 = x} := by
    ext ω
    simp only [Set.mem_ofPred_eq, add_zero]
    have hsum :
        (∑ i ∈ I, (primeSign ω i : ZMod q) •
          (a ^ i, (i : ZMod q) * a ^ (i - 1))) = f (fun p ↦ ω p.1) := by
      dsimp only [f]
      rw [← Finset.sum_coe_sort I (fun i ↦ (primeSign ω i : ZMod q) •
        (a ^ i, (i : ZMod q) * a ^ (i - 1)))]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases hω : ω i.1 = true
      · simp [hω]
      · have hf : ω i.1 = false := Bool.eq_false_iff.mpr hω
        simp [hf]
    rw [hsum]
  rw [hset, ← hcard]
  exact abs_toReal_multMeasure_add_eq_sub_lt_of_fiber_card
    I f (fun _ ↦ 0)
    (fun z ↦ measurable_const (MeasurableSet.of_discrete (s := {z})))
    (fun _ ↦ rfl)
    (fun z ↦ by
      rw [hcard]
      exact hbool q hq_ge d hd K hK a ha I hI m hm P hP hdisj z)
    x

end UnexceptionalEquidistribution

/-! ### Prime-Slice Shift Bridge for `Papers.arxiv_2511_04240.upperPrimeJetFun` -/

section UpperPrimeSliceBridge

/-- Index-shift identity `p ↦ p - 1` matching the Boolean-cube fiber probability of
`upperPrimeJetFun d a` on `upperPrimeSlice d` with the jet sum
on the shifted index set `(upperPrimeSlice d).image (· - 1)`. -/
theorem card_filter_upperPrimeJetFun_eq_shifted
    {q : ℕ} (d : ℕ) (a : ZMod q) (x : ZMod q × ZMod q) :
    ((Finset.univ.filter fun ε : upperPrimeSlice d → Bool ↦
        upperPrimeJetFun d a ε = x).card : ℝ) /
        (2 : ℝ) ^ (upperPrimeSlice d).card =
      ((Finset.univ.filter fun ε : ((upperPrimeSlice d).image (· - 1)) → Bool ↦
        (∑ i : ((upperPrimeSlice d).image (· - 1)),
          (if ε i then (1 : ZMod q) else -1) •
            (a ^ (i : ℕ), ((i : ℕ) : ZMod q) * a ^ ((i : ℕ) - 1))) = x).card : ℝ) /
        (2 : ℝ) ^ ((upperPrimeSlice d).image (· - 1)).card := by
  let S : Finset ℕ := upperPrimeSlice d
  let I : Finset ℕ := S.image (· - 1)
  have hinjOn : Set.InjOn (· - 1) (S : Set ℕ) := by
    intro p hp p' hp' hpp'
    have hp2 : 2 ≤ p := (prime_of_mem_upperPrimeSlice hp).two_le
    have hp'2 : 2 ≤ p' := (prime_of_mem_upperPrimeSlice hp').two_le
    dsimp only at hpp'
    omega
  have hcard_eq : I.card = S.card := Finset.card_image_of_injOn hinjOn
  let eIdx : S ≃ I :=
    { toFun := fun p ↦ ⟨p.1 - 1, Finset.mem_image.mpr ⟨p.1, p.2, rfl⟩⟩
      invFun := fun i ↦
        ⟨i.1 + 1, by
          rcases Finset.mem_image.mp i.2 with ⟨p, hp, hp_eq⟩
          have hp2 : 2 ≤ p := (prime_of_mem_upperPrimeSlice hp).two_le
          have hadd : i.1 + 1 = p := by omega
          rwa [hadd]⟩
      left_inv := fun p ↦ by
        ext
        have hp2 : 2 ≤ p.1 := (prime_of_mem_upperPrimeSlice p.2).two_le
        dsimp
        omega
      right_inv := fun i ↦ by
        ext
        simp }
  let eBool : (S → Bool) ≃ (I → Bool) := Equiv.arrowCongr eIdx (Equiv.refl Bool)
  have hsum_eq : ∀ ε : S → Bool,
      upperPrimeJetFun d a ε =
        ∑ i : I, (if eBool ε i then (1 : ZMod q) else -1) •
          (a ^ (i : ℕ), ((i : ℕ) : ZMod q) * a ^ ((i : ℕ) - 1)) := by
    intro ε
    have hreidx :
        (∑ i : I, (if eBool ε i then (1 : ZMod q) else -1) •
          (a ^ (i : ℕ), ((i : ℕ) : ZMod q) * a ^ ((i : ℕ) - 1))) =
          ∑ p : S, (if ε p then (1 : ZMod q) else -1) •
            (a ^ (p.1 - 1), ((p.1 - 1 : ℕ) : ZMod q) * a ^ (p.1 - 2)) := by
      refine Fintype.sum_equiv eIdx.symm _ _ fun i ↦ ?_
      have hval : (eIdx.symm i).1 - 1 = i.1 := by
        simp [eIdx]
      have hval2 : (eIdx.symm i).1 - 2 = i.1 - 1 := by
        dsimp [eIdx]
        omega
      have hbool : eBool ε i = ε (eIdx.symm i) := rfl
      rw [hbool, hval, hval2]
    rw [hreidx]
    apply Prod.ext
    · rw [fst_upperPrimeJetFun, Prod.fst_sum]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      cases ε p <;> simp
    · rw [snd_upperPrimeJetFun, Prod.snd_sum]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      cases ε p <;> simp
  have hcard_filter :
      (Finset.univ.filter fun ε : S → Bool ↦
          upperPrimeJetFun d a ε = x).card =
        (Finset.univ.filter fun ε : I → Bool ↦
          (∑ i : I, (if ε i then (1 : ZMod q) else -1) •
            (a ^ (i : ℕ), ((i : ℕ) : ZMod q) * a ^ ((i : ℕ) - 1))) = x).card := by
    refine Finset.card_bij (fun ε _ ↦ eBool ε) ?_ ?_ ?_
    · intro ε hε
      rw [Finset.mem_filter] at hε ⊢
      exact ⟨Finset.mem_univ _, (hsum_eq ε).symm.trans hε.2⟩
    · intro ε₁ _ ε₂ _ h
      exact eBool.injective h
    · intro η hη
      rw [Finset.mem_filter] at hη
      refine ⟨eBool.symm η, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, eBool.apply_symm_apply η⟩
      rw [hsum_eq, eBool.apply_symm_apply]
      exact hη.2
  rw [hcard_filter, hcard_eq]

/-- **Proposition `pr:unexceptional` specialized to `upperPrimeJetFun`:** ready to
plug directly into `abs_toReal_multMeasure_randShiftPoly_jet_sub_lt` once
`upperPrimeSlice d` contains `m ≥ q ^ (5 / (l + 1))` pairwise disjoint arithmetic progressions of
length `3 * l ^ 3` with common differences in `[1, K]`. -/
theorem exists_prime_threshold_upperPrimeJetFun_equidistribution (l : ℕ) (hl : 3 ≤ l) :
    ∃ q₀ : ℕ, 2 ≤ q₀ ∧ ∀ q : ℕ, [Fact (Nat.Prime q)] → q₀ ≤ q →
      ∀ d : ℕ, 3 ≤ d → ∀ K : ℕ, 1 ≤ K →
      ∀ a : ZMod q, (∀ k ∈ Finset.Icc 1 K, ¬ IsExceptionalResidue l q (a ^ k)) →
      ∀ m : ℕ, (q : ℝ) ^ (5 / ((l : ℝ) + 1)) ≤ (m : ℝ) →
      ∀ P : Fin m → ℕ × ℕ,
        (∀ t, 1 ≤ (P t).2 ∧ (P t).2 ≤ K ∧
          ∀ j < 3 * l ^ 3, (P t).1 + j * (P t).2 ∈ upperPrimeSlice d) →
        Pairwise (fun s t ↦ Disjoint
          ((Finset.range (3 * l ^ 3)).image fun j ↦ (P s).1 + j * (P s).2)
          ((Finset.range (3 * l ^ 3)).image fun j ↦ (P t).1 + j * (P t).2)) →
      ∀ x : ZMod q × ZMod q,
        |((Finset.univ.filter fun ε : upperPrimeSlice d → Bool ↦
            upperPrimeJetFun d a ε = x).card : ℝ) /
            (2 : ℝ) ^ (upperPrimeSlice d).card - 1 / (q : ℝ) ^ 2| <
          (q : ℝ) ^ (-10 : ℤ) := by
  obtain ⟨q₀, hq₀, hbool⟩ := exists_prime_threshold_jet_boolCube_equidistribution l hl
  refine ⟨q₀, hq₀, fun q hq hq_ge d hd K hK a ha m hm P hP hdisj x ↦ ?_⟩
  let I : Finset ℕ := (upperPrimeSlice d).image (· - 1)
  have hI_sub : I ⊆ Finset.Icc 0 d := by
    intro i hi
    rcases Finset.mem_image.mp hi with ⟨p, hp, rfl⟩
    have hp_icc := Finset.mem_Icc.mp (upperPrimeSlice_subset_Icc d hp)
    exact Finset.mem_Icc.mpr ⟨Nat.zero_le _, by omega⟩
  let P' : Fin m → ℕ × ℕ := fun t ↦ ((P t).1 - 1, (P t).2)
  have hP0_ge : ∀ t : Fin m, 2 ≤ (P t).1 := by
    intro t
    have h0_lt : 0 < 3 * l ^ 3 := by positivity
    have hmem : (P t).1 ∈ upperPrimeSlice d := by
      simpa using (hP t).2.2 0 h0_lt
    exact (prime_of_mem_upperPrimeSlice hmem).two_le
  have hP'_ok : ∀ t, 1 ≤ (P' t).2 ∧ (P' t).2 ≤ K ∧
      ∀ j < 3 * l ^ 3, (P' t).1 + j * (P' t).2 ∈ I := by
    intro t
    refine ⟨(hP t).1, (hP t).2.1, fun j hj ↦ ?_⟩
    have hmem := (hP t).2.2 j hj
    have hshift : (P t).1 - 1 + j * (P t).2 = ((P t).1 + j * (P t).2) - 1 := by
      have := hP0_ge t
      omega
    exact Finset.mem_image.mpr ⟨(P t).1 + j * (P t).2, hmem, hshift.symm⟩
  have hP'_disj : Pairwise (fun s t ↦ Disjoint
      ((Finset.range (3 * l ^ 3)).image fun j ↦ (P' s).1 + j * (P' s).2)
      ((Finset.range (3 * l ^ 3)).image fun j ↦ (P' t).1 + j * (P' t).2)) := by
    intro s t hst
    refine Finset.disjoint_left.mpr fun n hns hnt ↦ ?_
    rcases Finset.mem_image.mp hns with ⟨j₁, hj₁, rfl⟩
    rcases Finset.mem_image.mp hnt with ⟨j₂, hj₂, heq⟩
    have hs2 := hP0_ge s
    have ht2 := hP0_ge t
    have heq' : (P s).1 + j₁ * (P s).2 = (P t).1 + j₂ * (P t).2 := by
      dsimp [P'] at heq
      omega
    have hmem_s : (P s).1 + j₁ * (P s).2 ∈
        (Finset.range (3 * l ^ 3)).image fun j ↦ (P s).1 + j * (P s).2 :=
      Finset.mem_image.mpr ⟨j₁, hj₁, rfl⟩
    have hmem_t : (P s).1 + j₁ * (P s).2 ∈
        (Finset.range (3 * l ^ 3)).image fun j ↦ (P t).1 + j * (P t).2 :=
      Finset.mem_image.mpr ⟨j₂, hj₂, heq'.symm⟩
    exact Finset.disjoint_left.mp (hdisj hst) hmem_s hmem_t
  rw [card_filter_upperPrimeJetFun_eq_shifted d a x]
  exact hbool q hq_ge d hd K hK a ha I hI_sub m hm P' hP'_ok hP'_disj x

end UpperPrimeSliceBridge

/-! ### Joint Intended-Domain Non-Vacuity Witness -/

section NonVacuityWitness

/-- Joint intended-domain non-vacuity witness for Proposition `pr:unexceptional`: for every
`l ≥ 3` and every threshold `q₀`, there exist a prime `q ≥ q₀`, `d ≥ 3`, `K = 1`, a genuine
non-exceptional residue `a : ZMod q`, an index set `I ⊆ Finset.Icc 0 d`, `m ≥ q ^ (5 / (l + 1))`,
and `m` pairwise disjoint arithmetic progressions of length `3 * l ^ 3` in `I` satisfying all
hypotheses of `exists_prime_threshold_jet_equidistribution` simultaneously. -/
theorem exists_unexceptional_equidistribution_witness (l q₀ : ℕ) (hl : 3 ≤ l) :
    ∃ (q : ℕ) (_ : Fact (Nat.Prime q)), q₀ ≤ q ∧
      ∃ (d : ℕ), 3 ≤ d ∧ ∃ (K : ℕ), 1 ≤ K ∧
      ∃ a : ZMod q, (∀ k ∈ Finset.Icc 1 K, ¬ IsExceptionalResidue l q (a ^ k)) ∧
      ∃ I : Finset ℕ, I ⊆ Finset.Icc 0 d ∧
      ∃ m : ℕ, (q : ℝ) ^ (5 / ((l : ℝ) + 1)) ≤ (m : ℝ) ∧
      ∃ P : Fin m → ℕ × ℕ,
        (∀ t, 1 ≤ (P t).2 ∧ (P t).2 ≤ K ∧ ∀ j < 3 * l ^ 3, (P t).1 + j * (P t).2 ∈ I) ∧
        Pairwise (fun s t ↦ Disjoint
          ((Finset.range (3 * l ^ 3)).image fun j ↦ (P s).1 + j * (P s).2)
          ((Finset.range (3 * l ^ 3)).image fun j ↦ (P t).1 + j * (P t).2)) := by
  obtain ⟨Q, hQ⟩ := exists_nonExceptionalResidue_of_prime_large (l := l) (by omega)
  obtain ⟨q, hq_ge, hq_prime⟩ := Nat.exists_infinite_primes (max q₀ Q)
  have hfact : Fact (Nat.Prime q) := ⟨hq_prime⟩
  obtain ⟨a, ha⟩ := hQ q ((le_max_right q₀ Q).trans hq_ge)
  let m : ℕ := Nat.ceil ((q : ℝ) ^ (5 / ((l : ℝ) + 1)))
  let L : ℕ := 3 * l ^ 3
  let d : ℕ := max 3 (m * L)
  let I : Finset ℕ := Finset.range (m * L)
  let P : Fin m → ℕ × ℕ := fun t ↦ (t.1 * L, 1)
  refine ⟨q, hfact, (le_max_left q₀ Q).trans hq_ge, d, le_max_left _ _, 1, le_rfl, a, ?_,
    I, ?_, m, Nat.le_ceil _, P, ?_, ?_⟩
  · intro k hk
    have hk1 : k = 1 := by
      rw [Finset.mem_Icc] at hk
      omega
    subst hk1
    simpa using ha
  · intro i hi
    rw [Finset.mem_range] at hi
    exact Finset.mem_Icc.mpr ⟨Nat.zero_le _, le_trans (Nat.le_of_lt hi) (le_max_right _ _)⟩
  · intro t
    refine ⟨le_rfl, le_rfl, fun j hj ↦ ?_⟩
    rw [Finset.mem_range]
    have hstep : t.1 * L + j * 1 < (t.1 + 1) * L := by
      have : (t.1 + 1) * L = t.1 * L + L := by ring
      omega
    have hbound : (t.1 + 1) * L ≤ m * L := Nat.mul_le_mul_right L t.2
    exact lt_of_lt_of_le hstep hbound
  · intro s t hst
    refine Finset.disjoint_left.mpr fun n hns hnt ↦ ?_
    rcases Finset.mem_image.mp hns with ⟨j₁, hj₁, rfl⟩
    rcases Finset.mem_image.mp hnt with ⟨j₂, hj₂, heq⟩
    rw [Finset.mem_range] at hj₁ hj₂
    have hL_pos : 0 < L := by positivity
    have hs_eq : (s.1 * L + j₁ * 1) / L = s.1 := by
      rw [mul_one, add_comm, Nat.add_mul_div_right _ _ hL_pos, Nat.div_eq_of_lt hj₁, zero_add]
    have ht_eq : (t.1 * L + j₂ * 1) / L = t.1 := by
      rw [mul_one, add_comm, Nat.add_mul_div_right _ _ hL_pos, Nat.div_eq_of_lt hj₂, zero_add]
    have hval : s.1 = t.1 := by
      rw [← hs_eq, ← ht_eq]
      exact congrArg (· / L) heq.symm
    exact hst (Fin.ext hval)

end NonVacuityWitness

end Papers.arxiv_2511_04240

end
