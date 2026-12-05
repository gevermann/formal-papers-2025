module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jennifer Brooks, Mary Jenkins, Samuel
   Liechty, Kaden Parker, Katherine Perez, Dallin Robison, Eli Sampson, Matthew G. Wilson,
   "Using Real-Variable Techniques to Study Zeros of Complex-Valued Harmonic Functions",
   arXiv:2506.14966 (v1), https://arxiv.org/abs/2506.14966. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2506_14966.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic

import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Data.Set.Card.Arithmetic

/-!
# Harmonicity, Polar Decomposition, and Ray Reduction for Complex-Valued Harmonic Families

Formalizes the polynomial/Laurent decomposition, harmonicity, polar real and imaginary parts,
ray localization of zeros, and disjoint union zero-count reduction for the complex-valued
harmonic family `p(z) = z ^ m + c * (z ^ k + conj z ^ k) - 1` studied in Brooks et al.
(`arXiv:2506.14966v1`), under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2506_14966

open scoped ComplexConjugate

/-! ### Polynomial and Laurent Representations -/

/-- Decomposition of `harmonicPoly m k c` into an analytic polynomial part and an anti-analytic
conjugate polynomial part. -/
theorem harmonicPoly_eq_eval_add_conj_eval (m k : ℕ) (c : ℝ) (z : ℂ) :
    harmonicPoly m k c z =
      (Polynomial.X ^ m + Polynomial.C (c : ℂ) * Polynomial.X ^ k - 1).eval z +
        starRingEnd ℂ ((Polynomial.C (c : ℂ) * Polynomial.X ^ k).eval z) := by
  simp only [harmonicPoly_apply, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_one, map_mul,
    map_pow, Complex.conj_ofReal]
  ring

/-- Representation of `harmonicFamily m (-(n : ℤ)) c` as a polynomial part plus a real-valued
conjugate-symmetric Laurent term. -/
theorem harmonicFamily_neg_natCast_eq_eval_add (m n : ℕ) (c : ℝ) (z : ℂ) :
    harmonicFamily m (-(n : ℤ)) c z =
      (Polynomial.X ^ m - 1 : Polynomial ℂ).eval z +
        (c : ℂ) * (z ^ (-(n : ℤ)) + (starRingEnd ℂ z) ^ (-(n : ℤ))) := by
  simp only [harmonicFamily_apply, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_one]
  ring

/-- Representation of `harmonicFamily m k c` for negative `k` in terms of polynomial evaluations
and their reciprocals. -/
theorem harmonicFamily_neg_eq_eval_add (m : ℕ) {k : ℤ} (hk : k < 0) (c : ℝ) (z : ℂ) :
    harmonicFamily m k c z =
      (Polynomial.X ^ m - 1 : Polynomial ℂ).eval z +
        (c : ℂ) * (((Polynomial.X ^ k.natAbs : Polynomial ℂ).eval z)⁻¹ +
          starRingEnd ℂ (((Polynomial.X ^ k.natAbs : Polynomial ℂ).eval z)⁻¹)) := by
  have hk_eq : k = -(k.natAbs : ℤ) := by omega
  conv_lhs => rw [hk_eq]
  rw [harmonicFamily_neg_natCast_eq_eval_add]
  simp only [Polynomial.eval_pow, Polynomial.eval_X, zpow_neg, zpow_natCast, map_inv₀, map_pow]

/-! ### Harmonicity -/

/-- `harmonicPoly m k c` is harmonic at every point of `ℂ`. -/
theorem harmonicAt_harmonicPoly (m k : ℕ) (c : ℝ) (z : ℂ) :
    InnerProductSpace.HarmonicAt (harmonicPoly m k c) z := by
  have h1 : InnerProductSpace.HarmonicAt (fun w : ℂ ↦ w ^ m) z :=
    (analyticAt_id.pow m).harmonicAt
  have h2 : InnerProductSpace.HarmonicAt (fun w : ℂ ↦ w ^ k) z :=
    (analyticAt_id.pow k).harmonicAt
  have h3 : InnerProductSpace.HarmonicAt (fun w : ℂ ↦ (starRingEnd ℂ w) ^ k) z := by
    have hconj : InnerProductSpace.HarmonicAt (conj (fun w : ℂ ↦ w ^ k)) z :=
      (analyticAt_id.pow k).harmonicAt_conj
    have heq : conj (fun w : ℂ ↦ w ^ k) = fun w : ℂ ↦ (starRingEnd ℂ w) ^ k := by
      ext w
      simp [map_pow]
    rwa [heq] at hconj
  have h4 : InnerProductSpace.HarmonicAt
      (fun w : ℂ ↦ (c : ℂ) * (w ^ k + (starRingEnd ℂ w) ^ k)) z := by
    have hsmul := (h2.add h3).const_smul (c := c)
    have heq : (c • ((fun w : ℂ ↦ w ^ k) + fun w : ℂ ↦ (starRingEnd ℂ w) ^ k)) =
        fun w : ℂ ↦ (c : ℂ) * (w ^ k + (starRingEnd ℂ w) ^ k) := by
      ext w
      simp only [Pi.smul_apply, Pi.add_apply, Complex.real_smul]
    rwa [heq] at hsmul
  have h5 : InnerProductSpace.HarmonicAt
      ((fun w : ℂ ↦ w ^ m) + (fun w : ℂ ↦ (c : ℂ) * (w ^ k + (starRingEnd ℂ w) ^ k)) -
        fun _ : ℂ ↦ (1 : ℂ)) z :=
    (h1.add h4).sub (InnerProductSpace.harmonicAt_const 1)
  have heq : ((fun w : ℂ ↦ w ^ m) + (fun w : ℂ ↦ (c : ℂ) * (w ^ k + (starRingEnd ℂ w) ^ k)) -
      fun _ : ℂ ↦ (1 : ℂ)) = harmonicPoly m k c := by
    ext w
    simp [harmonicPoly_apply]
  rwa [heq] at h5

/-- `harmonicPoly m k c` is harmonic on all of `ℂ`. -/
theorem harmonicOnNhd_harmonicPoly (m k : ℕ) (c : ℝ) :
    InnerProductSpace.HarmonicOnNhd (harmonicPoly m k c) Set.univ :=
  fun z _ ↦ harmonicAt_harmonicPoly m k c z

/-- `harmonicFamily m k c` is harmonic at every nonzero point of `ℂ`. -/
theorem harmonicAt_harmonicFamily_of_ne_zero (m : ℕ) (k : ℤ) (c : ℝ) {z : ℂ} (hz : z ≠ 0) :
    InnerProductSpace.HarmonicAt (harmonicFamily m k c) z := by
  have h1 : InnerProductSpace.HarmonicAt (fun w : ℂ ↦ w ^ m) z :=
    (analyticAt_id.pow m).harmonicAt
  have h2 : InnerProductSpace.HarmonicAt (fun w : ℂ ↦ w ^ k) z :=
    (analyticAt_id.zpow hz).harmonicAt
  have h3 : InnerProductSpace.HarmonicAt (fun w : ℂ ↦ (starRingEnd ℂ w) ^ k) z := by
    have hconj : InnerProductSpace.HarmonicAt (conj (fun w : ℂ ↦ w ^ k)) z :=
      (analyticAt_id.zpow hz).harmonicAt_conj
    have heq : conj (fun w : ℂ ↦ w ^ k) = fun w : ℂ ↦ (starRingEnd ℂ w) ^ k := by
      ext w
      simp [map_zpow₀]
    rwa [heq] at hconj
  have h4 : InnerProductSpace.HarmonicAt
      (fun w : ℂ ↦ (c : ℂ) * (w ^ k + (starRingEnd ℂ w) ^ k)) z := by
    have hsmul := (h2.add h3).const_smul (c := c)
    have heq : (c • ((fun w : ℂ ↦ w ^ k) + fun w : ℂ ↦ (starRingEnd ℂ w) ^ k)) =
        fun w : ℂ ↦ (c : ℂ) * (w ^ k + (starRingEnd ℂ w) ^ k) := by
      ext w
      simp only [Pi.smul_apply, Pi.add_apply, Complex.real_smul]
    rwa [heq] at hsmul
  have h5 : InnerProductSpace.HarmonicAt
      ((fun w : ℂ ↦ w ^ m) + (fun w : ℂ ↦ (c : ℂ) * (w ^ k + (starRingEnd ℂ w) ^ k)) -
        fun _ : ℂ ↦ (1 : ℂ)) z :=
    (h1.add h4).sub (InnerProductSpace.harmonicAt_const 1)
  have heq : ((fun w : ℂ ↦ w ^ m) + (fun w : ℂ ↦ (c : ℂ) * (w ^ k + (starRingEnd ℂ w) ^ k)) -
      fun _ : ℂ ↦ (1 : ℂ)) = harmonicFamily m k c := by
    ext w
    simp [harmonicFamily_apply]
  rwa [heq] at h5

/-- `harmonicFamily m k c` is harmonic on `ℂ \ {0}`. -/
theorem harmonicOnNhd_harmonicFamily_compl_zero (m : ℕ) (k : ℤ) (c : ℝ) :
    InnerProductSpace.HarmonicOnNhd (harmonicFamily m k c) ({0}ᶜ : Set ℂ) :=
  fun _ hz ↦ harmonicAt_harmonicFamily_of_ne_zero m k c hz

/-! ### Value at Zero and Zero-Set Identities -/

/-- For `0 < m` and `k ≠ 0`, `harmonicFamily m k c` evaluates to `-1` at `0`. -/
theorem harmonicFamily_zero_eq_neg_one {m : ℕ} {k : ℤ} (hm : 0 < m) (hk : k ≠ 0) (c : ℝ) :
    harmonicFamily m k c 0 = -1 := by
  simp [harmonicFamily_apply, zero_pow hm.ne', zero_zpow k hk]

/-- For `0 < m` and `0 < k`, `0` is not a zero of `harmonicPoly m k c`. -/
theorem zero_notMem_polyZeroSet {m k : ℕ} (hm : 0 < m) (hk : 0 < k) (c : ℝ) :
    (0 : ℂ) ∉ polyZeroSet m k c := by
  simp [mem_polyZeroSet_iff, harmonicPoly_apply, zero_pow hm.ne', zero_pow hk.ne']

/-- For `0 < m` and `k ≠ 0`, `laurentZeroSet m k c` coincides with the full zero set of
`harmonicFamily m k c` in `ℂ`. -/
theorem laurentZeroSet_eq_setOf {m : ℕ} {k : ℤ} (hm : 0 < m) (hk : k ≠ 0) (c : ℝ) :
    laurentZeroSet m k c = {z : ℂ | harmonicFamily m k c z = 0} := by
  ext z
  simp only [mem_laurentZeroSet_iff, Set.mem_ofPred]
  constructor
  · exact And.right
  · intro hz
    refine ⟨?_, hz⟩
    rintro rfl
    rw [harmonicFamily_zero_eq_neg_one hm hk c] at hz
    exact neg_ne_zero.mpr one_ne_zero hz

/-- For positive integers `m` and `k`, `laurentZeroSet m (k : ℤ) c` agrees with
`polyZeroSet m k c`. -/
theorem laurentZeroSet_natCast {m k : ℕ} (hm : 0 < m) (hk : 0 < k) (c : ℝ) :
    laurentZeroSet m (k : ℤ) c = polyZeroSet m k c := by
  rw [laurentZeroSet_eq_setOf hm (Int.natCast_ne_zero.mpr hk.ne') c]
  ext z
  simp [mem_polyZeroSet_iff]

/-! ### Polar Decomposition and Ray Localization -/

private lemma conj_mul_exp_I (r θ : ℝ) :
    starRingEnd ℂ ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) =
      (r : ℂ) * Complex.exp (-(Complex.I * (θ : ℂ))) := by
  rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_mul, Complex.conj_I,
    Complex.conj_ofReal, neg_mul]

private lemma exp_I_zpow_add_neg (k : ℤ) (θ : ℝ) :
    Complex.exp (Complex.I * (θ : ℂ)) ^ k + Complex.exp (-(Complex.I * (θ : ℂ))) ^ k =
      ((2 * Real.cos ((k : ℝ) * θ) : ℝ) : ℂ) := by
  rw [← Complex.exp_int_mul, ← Complex.exp_int_mul]
  have h1 : (k : ℂ) * (Complex.I * (θ : ℂ)) = (((k : ℝ) * θ : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  have h2 : (k : ℂ) * -(Complex.I * (θ : ℂ)) = ((-((k : ℝ) * θ) : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [h1, h2, Complex.exp_mul_I, Complex.exp_mul_I]
  rw [← Complex.ofReal_cos, ← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Real.cos_neg, Real.sin_neg]
  push_cast
  ring

private lemma harmonicFamily_mul_exp (m : ℕ) (k : ℤ) (c r θ : ℝ) :
    harmonicFamily m k c ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) =
      ((r ^ m * Real.cos ((m : ℝ) * θ) + 2 * c * r ^ k * Real.cos ((k : ℝ) * θ) - 1 : ℝ) : ℂ) +
        ((r ^ m * Real.sin ((m : ℝ) * θ) : ℝ) : ℂ) * Complex.I := by
  rw [harmonicFamily_apply, conj_mul_exp_I, mul_pow, mul_zpow, mul_zpow,
    ← mul_add, exp_I_zpow_add_neg, ← Complex.exp_nat_mul]
  have hm : (m : ℂ) * (Complex.I * (θ : ℂ)) = (((m : ℝ) * θ : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [hm, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  push_cast
  ring

/-- Real part of `harmonicFamily m k c` in polar coordinates `z = r * exp (i * θ)`. -/
theorem re_harmonicFamily_mul_exp (m : ℕ) (k : ℤ) (c r θ : ℝ) :
    (harmonicFamily m k c ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))).re =
      r ^ m * Real.cos ((m : ℝ) * θ) + 2 * c * r ^ k * Real.cos ((k : ℝ) * θ) - 1 := by
  rw [harmonicFamily_mul_exp]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
    Complex.ofReal_im, mul_zero, mul_one, sub_zero, add_zero]

/-- Imaginary part of `harmonicFamily m k c` in polar coordinates `z = r * exp (i * θ)`. -/
theorem im_harmonicFamily_mul_exp (m : ℕ) (k : ℤ) (c r θ : ℝ) :
    (harmonicFamily m k c ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))).im =
      r ^ m * Real.sin ((m : ℝ) * θ) := by
  rw [harmonicFamily_mul_exp]
  simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
    Complex.ofReal_re, mul_zero, mul_one, zero_add, add_zero]

/-- Every zero of `harmonicFamily m k c` (for `0 < m`, `k ≠ 0`) lies on `openRay m j` for some
`j ∈ Finset.range (2 * m)`. -/
theorem mem_openRay_of_harmonicFamily_eq_zero {m : ℕ} {k : ℤ} {c : ℝ} {z : ℂ}
    (hm : 0 < m) (hk : k ≠ 0) (hz : harmonicFamily m k c z = 0) :
    ∃ j ∈ Finset.range (2 * m), z ∈ openRay m j := by
  have hz0 : z ≠ 0 := by
    rintro rfl
    rw [harmonicFamily_zero_eq_neg_one hm hk c] at hz
    exact neg_ne_zero.mpr one_ne_zero hz
  have hr : 0 < ‖z‖ := norm_pos_iff.mpr hz0
  have hpolar : z = (‖z‖ : ℂ) * Complex.exp (Complex.I * (Complex.arg z : ℂ)) := by
    rw [mul_comm Complex.I, Complex.norm_mul_exp_arg_mul_I]
  have him : ‖z‖ ^ m * Real.sin ((m : ℝ) * Complex.arg z) = 0 := by
    rw [← im_harmonicFamily_mul_exp m k c ‖z‖ (Complex.arg z), ← hpolar, hz]
    simp
  have hsin : Real.sin ((m : ℝ) * Complex.arg z) = 0 :=
    (mul_eq_zero.mp him).resolve_left (pow_pos hr m).ne'
  obtain ⟨n, hn⟩ := Real.sin_eq_zero_iff.mp hsin
  have h2m_pos : (0 : ℤ) < (2 * m : ℕ) := by positivity
  set j : ℕ := (n % ((2 * m : ℕ) : ℤ)).toNat
  have hj_lt : j < 2 * m := by
    have hlt : n % ((2 * m : ℕ) : ℤ) < ((2 * m : ℕ) : ℤ) := Int.emod_lt_of_pos n h2m_pos
    have hnn : 0 ≤ n % ((2 * m : ℕ) : ℤ) := Int.emod_nonneg n h2m_pos.ne'
    omega
  refine ⟨j, Finset.mem_range.mpr hj_lt, mem_openRay_iff.mpr ⟨‖z‖, hr, ?_⟩⟩
  conv_lhs => rw [hpolar]
  rw [rayPoint_apply]
  congr 1
  have hmod : (j : ℤ) = n % ((2 * m : ℕ) : ℤ) :=
    Int.toNat_of_nonneg (Int.emod_nonneg n h2m_pos.ne')
  set q : ℤ := n / ((2 * m : ℕ) : ℤ)
  have hnq : n = (j : ℤ) + ((2 * m : ℕ) : ℤ) * q := by
    have hdiv : ((2 * m : ℕ) : ℤ) * q + (j : ℤ) = n := by
      rw [hmod]
      exact Int.mul_ediv_add_emod n ((2 * m : ℕ) : ℤ)
    linarith
  have hmR : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hmC : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have harg : Complex.arg z = (j : ℝ) * Real.pi / (m : ℝ) + (q : ℝ) * (2 * Real.pi) := by
    have h1 : (m : ℝ) * Complex.arg z = (n : ℝ) * Real.pi := hn.symm
    have h2 : (n : ℝ) = (j : ℝ) + 2 * (m : ℝ) * (q : ℝ) := by
      exact_mod_cast (by simpa [Nat.cast_mul, mul_assoc] using hnq :
        n = (j : ℤ) + 2 * (m : ℤ) * q)
    rw [h2] at h1
    field_simp [hmR]
    linarith
  rw [Complex.exp_eq_exp_iff_exists_int]
  refine ⟨q, ?_⟩
  rw [harg]
  push_cast
  field_simp [hmC]

/-- Every zero of `harmonicPoly m k c` (for `0 < m`, `0 < k`) lies on `openRay m j` for some
`j ∈ Finset.range (2 * m)`. -/
theorem mem_openRay_of_harmonicPoly_eq_zero {m k : ℕ} {c : ℝ} {z : ℂ}
    (hm : 0 < m) (hk : 0 < k) (hz : harmonicPoly m k c z = 0) :
    ∃ j ∈ Finset.range (2 * m), z ∈ openRay m j :=
  mem_openRay_of_harmonicFamily_eq_zero hm (Int.natCast_ne_zero.mpr hk.ne')
    (by rwa [harmonicFamily_natCast])

/-! ### Restriction to Rays and Radial Functions -/

/-- Along the `j`-th ray `rayPoint m j r`, `harmonicFamily m k c` takes the real value
`rayRadialFunc m k j c r`. -/
theorem harmonicFamily_rayPoint {m : ℕ} (hm : 0 < m) (k : ℤ) (j : ℕ) (c r : ℝ) :
    harmonicFamily m k c (rayPoint m j r) = (rayRadialFunc m k j c r : ℂ) := by
  have hmR : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hray : rayPoint m j r =
      (r : ℂ) * Complex.exp (Complex.I * (((j : ℝ) * Real.pi / (m : ℝ) : ℝ) : ℂ)) := by
    simp [rayPoint_apply]
  rw [hray]
  apply Complex.ext
  · rw [re_harmonicFamily_mul_exp, Complex.ofReal_re, rayRadialFunc_apply]
    have hmθ : (m : ℝ) * ((j : ℝ) * Real.pi / (m : ℝ)) = (j : ℝ) * Real.pi := by
      field_simp [hmR]
    have hkθ : (k : ℝ) * ((j : ℝ) * Real.pi / (m : ℝ)) =
        (k : ℝ) * (j : ℝ) * Real.pi / (m : ℝ) := by ring
    rw [hmθ, hkθ, Real.cos_nat_mul_pi]
    ring
  · rw [im_harmonicFamily_mul_exp, Complex.ofReal_im]
    have hmθ : (m : ℝ) * ((j : ℝ) * Real.pi / (m : ℝ)) = (j : ℝ) * Real.pi := by
      field_simp [hmR]
    rw [hmθ, Real.sin_nat_mul_pi, mul_zero]

/-- Along the `j`-th ray `rayPoint m j r`, `harmonicPoly m k c` takes the real value
`rayRadialFunc m (k : ℤ) j c r`. -/
theorem harmonicPoly_rayPoint {m : ℕ} (hm : 0 < m) (k j : ℕ) (c r : ℝ) :
    harmonicPoly m k c (rayPoint m j r) = (rayRadialFunc m (k : ℤ) j c r : ℂ) := by
  rw [← harmonicFamily_natCast, harmonicFamily_rayPoint hm]

/-! ### Geometry of the `2m` Open Rays and Disjoint Zero-Count Decomposition -/

/-- A point at positive radius `r > 0` on `openRay m j` is nonzero. -/
theorem rayPoint_ne_zero {m j : ℕ} {r : ℝ} (hr : 0 < r) : rayPoint m j r ≠ 0 := by
  rw [rayPoint_apply]
  exact mul_ne_zero (Complex.ofReal_ne_zero.mpr hr.ne') (Complex.exp_ne_zero _)

/-- The norm of `rayPoint m j r` for `r ≥ 0` is `r`. -/
theorem norm_rayPoint {m j : ℕ} {r : ℝ} (hr : 0 ≤ r) : ‖rayPoint m j r‖ = r := by
  rw [rayPoint_apply, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr]
  have harg : Complex.I * ((j : ℂ) * Real.pi / (m : ℂ)) =
      (((j : ℝ) * Real.pi / (m : ℝ) : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [harg, Complex.norm_exp_ofReal_mul_I, mul_one]

/-- For fixed `m` and `j`, `rayPoint m j` is injective on `ℝ`. -/
theorem injective_rayPoint (m j : ℕ) : Function.Injective (rayPoint m j) := by
  intro r₁ r₂ h
  simp only [rayPoint_apply] at h
  have h' := mul_right_cancel₀ (Complex.exp_ne_zero _) h
  exact Complex.ofReal_injective h'

/-- For fixed `m` and `j`, `rayPoint m j` is injective on `(0, ∞)`. -/
theorem injOn_rayPoint_Ioi (m j : ℕ) : Set.InjOn (rayPoint m j) (Set.Ioi 0) :=
  (injective_rayPoint m j).injOn

/-- Distinct open rays `openRay m j₁` and `openRay m j₂` with `j₁, j₂ < 2 * m` are disjoint. -/
theorem disjoint_openRay_of_ne {m j₁ j₂ : ℕ} (hj₁ : j₁ < 2 * m) (hj₂ : j₂ < 2 * m)
    (hne : j₁ ≠ j₂) : Disjoint (openRay m j₁) (openRay m j₂) := by
  rw [Set.disjoint_left]
  intro z hz₁ hz₂
  rcases mem_openRay_iff.mp hz₁ with ⟨r₁, hr₁, rfl⟩
  rcases mem_openRay_iff.mp hz₂ with ⟨r₂, hr₂, heq⟩
  have hr_eq : r₁ = r₂ := by
    have hnorm := congrArg norm heq
    rwa [norm_rayPoint hr₁.le, norm_rayPoint hr₂.le] at hnorm
  subst hr_eq
  simp only [rayPoint_apply] at heq
  have hexp : Complex.exp (Complex.I * ((j₁ : ℂ) * Real.pi / (m : ℂ))) =
      Complex.exp (Complex.I * ((j₂ : ℂ) * Real.pi / (m : ℂ))) :=
    mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hr₁.ne') heq
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp
  have hm : 0 < m := by omega
  have hmC : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hpiI : Complex.I * (Real.pi : ℂ) ≠ 0 :=
    mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  have hC : ((j₁ : ℂ) - (j₂ : ℂ) - (2 * m : ℕ) * (n : ℂ)) * (Complex.I * Real.pi) = 0 := by
    have hmul : (Complex.I * ((j₁ : ℂ) * Real.pi / (m : ℂ))) * (m : ℂ) =
        (Complex.I * ((j₂ : ℂ) * Real.pi / (m : ℂ)) + (n : ℂ) * (2 * Real.pi * Complex.I)) *
          (m : ℂ) := congrArg (· * (m : ℂ)) hn
    have h1 : Complex.I * ((j₁ : ℂ) * Real.pi / (m : ℂ)) * (m : ℂ) =
        (j₁ : ℂ) * (Complex.I * Real.pi) := by
      field_simp [hmC]
    have h2 : Complex.I * ((j₂ : ℂ) * Real.pi / (m : ℂ)) * (m : ℂ) =
        (j₂ : ℂ) * (Complex.I * Real.pi) := by
      field_simp [hmC]
    rw [add_mul, h1, h2] at hmul
    push_cast
    linear_combination hmul
  have hC0 : (j₁ : ℂ) - (j₂ : ℂ) - (2 * m : ℕ) * (n : ℂ) = 0 :=
    (mul_eq_zero.mp hC).resolve_right hpiI
  have hZ : (j₁ : ℤ) - (j₂ : ℤ) - ((2 * m : ℕ) : ℤ) * n = 0 := by
    exact_mod_cast hC0
  have hn0 : n = 0 := by
    by_contra hn_ne
    have h1 : ((2 * m : ℕ) : ℤ) ≤ |((2 * m : ℕ) : ℤ) * n| := by
      rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg (2 * m))]
      exact le_mul_of_one_le_right (Nat.cast_nonneg _) (Int.one_le_abs hn_ne)
    have h2 : |((2 * m : ℕ) : ℤ) * n| = |(j₁ : ℤ) - (j₂ : ℤ)| := by
      have : ((2 * m : ℕ) : ℤ) * n = (j₁ : ℤ) - (j₂ : ℤ) := by omega
      rw [this]
    have h3 : |(j₁ : ℤ) - (j₂ : ℤ)| < ((2 * m : ℕ) : ℤ) := by
      rw [abs_lt]
      omega
    omega
  subst hn0
  omega

/-- The zeros of `harmonicFamily m k c` on `openRay m j` are the image of `rayPosZeroSet m k j c`
under `rayPoint m j`. -/
theorem laurentZeroSet_inter_openRay {m : ℕ} (hm : 0 < m) (k : ℤ) (j : ℕ) (c : ℝ) :
    laurentZeroSet m k c ∩ openRay m j = rayPoint m j '' rayPosZeroSet m k j c := by
  ext z
  simp only [Set.mem_inter_iff, mem_laurentZeroSet_iff, mem_openRay_iff, Set.mem_image,
    mem_rayPosZeroSet_iff]
  constructor
  · rintro ⟨⟨_, hz⟩, ⟨r, hr, rfl⟩⟩
    refine ⟨r, ⟨hr, ?_⟩, rfl⟩
    rw [harmonicFamily_rayPoint hm] at hz
    exact Complex.ofReal_eq_zero.mp hz
  · rintro ⟨r, ⟨hr, hfr⟩, rfl⟩
    refine ⟨⟨rayPoint_ne_zero hr, ?_⟩, ⟨r, hr, rfl⟩⟩
    rw [harmonicFamily_rayPoint hm, hfr, Complex.ofReal_zero]

/-- For `0 < m` and `k ≠ 0`, `laurentZeroSet m k c` decomposes as the union over
`j ∈ Finset.range (2 * m)` of the ray zero images `rayPoint m j '' rayPosZeroSet m k j c`. -/
theorem laurentZeroSet_eq_biUnion {m : ℕ} {k : ℤ} (hm : 0 < m) (hk : k ≠ 0) (c : ℝ) :
    laurentZeroSet m k c =
      ⋃ j ∈ Finset.range (2 * m), rayPoint m j '' rayPosZeroSet m k j c := by
  ext z
  simp only [Set.mem_iUnion, exists_prop]
  constructor
  · intro hz
    obtain ⟨j, hj, hray⟩ :=
      mem_openRay_of_harmonicFamily_eq_zero hm hk (mem_laurentZeroSet_iff.mp hz).2
    refine ⟨j, hj, ?_⟩
    rw [← laurentZeroSet_inter_openRay hm]
    exact ⟨hz, hray⟩
  · rintro ⟨j, _, hz⟩
    rw [← laurentZeroSet_inter_openRay hm] at hz
    exact hz.1

private lemma ncard_biUnion_finset {ι α : Type*} (s : Finset ι) (f : ι → Set α)
    (hfin : ∀ i ∈ s, (f i).Finite)
    (hdisj : (s : Set ι).PairwiseDisjoint f) :
    (⋃ i ∈ s, f i).ncard = ∑ i ∈ s, (f i).ncard := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hdisj_s : (s : Set ι).PairwiseDisjoint f :=
      hdisj.subset (by simp)
    have hfin_a : (f a).Finite := hfin a (Finset.mem_insert_self a s)
    have hfin_s : ∀ i ∈ s, (f i).Finite := fun i hi ↦ hfin i (Finset.mem_insert_of_mem hi)
    have hfin_U : (⋃ i ∈ s, f i).Finite := s.finite_toSet.biUnion hfin_s
    have hdisj_a : Disjoint (f a) (⋃ i ∈ s, f i) := by
      rw [Set.disjoint_iUnion₂_right]
      intro i hi
      exact hdisj (by simp) (by simp [hi]) (fun h ↦ ha (h ▸ hi))
    rw [Finset.set_biUnion_insert, Set.ncard_union_eq hdisj_a hfin_a hfin_U,
      Finset.sum_insert ha, ih hfin_s hdisj_s]

/-- If `rayPosZeroSet m k j c` is finite on every ray `j ∈ Finset.range (2 * m)`, then
`laurentZeroSet m k c` is finite and its cardinality equals the sum of the radial zero counts
across all `2 * m` rays. -/
theorem finite_laurentZeroSet_and_ncard_eq_sum {m : ℕ} {k : ℤ} {c : ℝ}
    (hm : 0 < m) (hk : k ≠ 0)
    (hfin : ∀ j ∈ Finset.range (2 * m), (rayPosZeroSet m k j c).Finite) :
    (laurentZeroSet m k c).Finite ∧
      (laurentZeroSet m k c).ncard =
        ∑ j ∈ Finset.range (2 * m), (rayPosZeroSet m k j c).ncard := by
  rw [laurentZeroSet_eq_biUnion hm hk c]
  have hfin_im : ∀ j ∈ Finset.range (2 * m), (rayPoint m j '' rayPosZeroSet m k j c).Finite :=
    fun j hj ↦ (hfin j hj).image (rayPoint m j)
  have hdisj : ((Finset.range (2 * m) : Finset ℕ) : Set ℕ).PairwiseDisjoint
      (fun j ↦ rayPoint m j '' rayPosZeroSet m k j c) := by
    intro j₁ hj₁ j₂ hj₂ hne
    have hsub₁ : rayPoint m j₁ '' rayPosZeroSet m k j₁ c ⊆ openRay m j₁ := by
      rintro z ⟨r, hr, rfl⟩
      exact mem_openRay_iff.mpr ⟨r, (mem_rayPosZeroSet_iff.mp hr).1, rfl⟩
    have hsub₂ : rayPoint m j₂ '' rayPosZeroSet m k j₂ c ⊆ openRay m j₂ := by
      rintro z ⟨r, hr, rfl⟩
      exact mem_openRay_iff.mpr ⟨r, (mem_rayPosZeroSet_iff.mp hr).1, rfl⟩
    exact (disjoint_openRay_of_ne (Finset.mem_range.mp hj₁) (Finset.mem_range.mp hj₂) hne).mono
      hsub₁ hsub₂
  refine ⟨(Finset.range (2 * m)).finite_toSet.biUnion hfin_im, ?_⟩
  rw [ncard_biUnion_finset _ _ hfin_im hdisj]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  exact Set.ncard_image_of_injective _ (injective_rayPoint m j)

/-- Polynomial specialization of `finite_laurentZeroSet_and_ncard_eq_sum`. -/
theorem finite_polyZeroSet_and_ncard_eq_sum {m k : ℕ} {c : ℝ}
    (hm : 0 < m) (hk : 0 < k)
    (hfin : ∀ j ∈ Finset.range (2 * m), (rayPosZeroSet m (k : ℤ) j c).Finite) :
    (polyZeroSet m k c).Finite ∧
      (polyZeroSet m k c).ncard =
        ∑ j ∈ Finset.range (2 * m), (rayPosZeroSet m (k : ℤ) j c).ncard := by
  rw [← laurentZeroSet_natCast hm hk c]
  exact finite_laurentZeroSet_and_ncard_eq_sum hm (Int.natCast_ne_zero.mpr hk.ne') hfin

end Papers.arxiv_2506_14966
