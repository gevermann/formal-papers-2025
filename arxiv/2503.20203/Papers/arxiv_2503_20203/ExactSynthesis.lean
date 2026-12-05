module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Erik J. Gustafson, Henry Lamm, Diyi Liu,
   Edison M. Murairi, Shuchen Zhu, "Synthesis of Single Qutrit Circuits from Clifford+R",
   arXiv:2503.20203, https://arxiv.org/abs/2503.20203, DOI: https://doi.org/10.1103/98q1-3yv8.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_20203.Gates

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Exact Synthesis for `U(3, ℛ_{3,χ})` (`arXiv:2503.20203`, Section 5)

This module proves the complete exact synthesis theory of Section 5 (and the group equality
`(C + R)₃ = U(3, ℛ_{3,χ})` of Section 2) of E. J. Gustafson, H. Lamm, D. Liu, E. M. Murairi,
and S. Zhu, *Synthesis of Single Qutrit Circuits from Clifford+R* (`arXiv:2503.20203`,
`main.tex:207, 497, 568-617`), unconditionally under standard Lean axioms:

- Eisenstein divisibility modulo `χ = 1 + 2ω` and unit representatives modulo `3`.
- The equal-`sde` theorem (`sde_eq_of_mem_unitaryEisensteinLoc`, `main.tex:579`).
- Classification of zero-`sde` unitaries (`mem_cliffordRGroup_of_sde_zero`, `main.tex:579, 612`).
- Single-step `sde` reduction (`exists_sde_reduction_step`, `main.tex:596-607`), group equality
  `cliffordRGroup_eq_unitaryEisensteinLoc` (`main.tex:207`), Algorithm 3 decomposition
  (`exact_synthesis_decomposition`, `main.tex:572, 581-617`), normal-form counting sums
  (`normal_form_step_card`, `main.tex:575`), and the Householder `sde ≤ 2f` bound
  (`main.tex:497`).
-/

public section

namespace Papers.arxiv_2503_20203

open scoped Matrix QuadraticAlgebra

private lemma unitaryGroup_inv_coe (U : Matrix.unitaryGroup (Fin 3) ℂ) :
    (U⁻¹ : Matrix.unitaryGroup (Fin 3) ℂ).1 = U.1ᴴ := rfl

/-! ### 1. Eisenstein Arithmetic Modulo `χ` and `3` -/

/-- Divisibility by `χ = 1 + 2ω` in `ℛ₃`: `χ ∣ (a + bω) ↔ 3 ∣ (a + b)`. -/
theorem chiEis_dvd_iff (x : EisensteinInt) : chiEis ∣ x ↔ (3 : ℤ) ∣ x.re + x.im := by
  constructor
  · rintro ⟨y, hy⟩
    have hre := congrArg QuadraticAlgebra.re hy
    have him := congrArg QuadraticAlgebra.im hy
    simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, chiEis_re, chiEis_im] at hre him
    refine ⟨y.re - y.im, ?_⟩
    linarith
  · rintro ⟨k, hk⟩
    refine ⟨⟨x.im - k, x.im - 2 * k⟩, ?_⟩
    ext
    · simp only [QuadraticAlgebra.re_mul, chiEis_re, chiEis_im]
      linarith
    · simp only [QuadraticAlgebra.im_mul, chiEis_re, chiEis_im]
      linarith

/-- Divisibility of norm by `3`: `3 ∣ x.norm ↔ χ ∣ x`. -/
theorem three_dvd_norm_iff (x : EisensteinInt) : (3 : ℤ) ∣ x.norm ↔ chiEis ∣ x := by
  rw [chiEis_dvd_iff, eisenstein_norm_eq]
  have hid : x.re ^ 2 - x.re * x.im + x.im ^ 2 = (x.re + x.im) ^ 2 - 3 * (x.re * x.im) := by ring
  rw [hid]
  constructor
  · rintro ⟨k, hk⟩
    set s := x.re + x.im
    have hsq : s ^ 2 = 3 * (k + x.re * x.im) := by linarith
    have hs : s % 3 = 0 ∨ s % 3 = 1 ∨ s % 3 = 2 := by omega
    rcases hs with h0 | h1 | h2
    · exact ⟨s / 3, by omega⟩
    · exfalso
      have hs1 : s = 3 * (s / 3) + 1 := by omega
      have hmod : s ^ 2 % 3 = 1 := by rw [hs1]; ring_nf; omega
      omega
    · exfalso
      have hs2 : s = 3 * (s / 3) + 2 := by omega
      have hmod : s ^ 2 % 3 = 1 := by rw [hs2]; ring_nf; omega
      omega
  · rintro ⟨k, hk⟩
    exact ⟨3 * k ^ 2 - x.re * x.im, by rw [hk]; ring⟩

/-- Every Eisenstein norm is congruent to `0` or `1` modulo `3`. -/
theorem eisenstein_norm_mod_three (x : EisensteinInt) : x.norm % 3 = 0 ∨ x.norm % 3 = 1 := by
  rw [eisenstein_norm_eq]
  have hid : x.re ^ 2 - x.re * x.im + x.im ^ 2 = (x.re + x.im) ^ 2 - 3 * (x.re * x.im) := by ring
  rw [hid]
  set s := x.re + x.im
  have hs : s % 3 = 0 ∨ s % 3 = 1 ∨ s % 3 = 2 := by omega
  rcases hs with h0 | h1 | h2
  · left
    have hs0 : s = 3 * (s / 3) := by omega
    rw [hs0]; ring_nf; omega
  · right
    have hs1 : s = 3 * (s / 3) + 1 := by omega
    rw [hs1]; ring_nf; omega
  · right
    have hs2 : s = 3 * (s / 3) + 2 := by omega
    rw [hs2]; ring_nf; omega

/-- The 6 units of `EisensteinInt` are `{±1, ±ω, ±ω²}`. -/
theorem eisenstein_norm_eq_one_iff (x : EisensteinInt) :
    x.norm = 1 ↔ ∃ (s : Bool) (k : Fin 3),
      x = (if s then (-1 : EisensteinInt) else 1) * omegaEis ^ k.val := by
  constructor
  · intro h
    rw [eisenstein_norm_eq] at h
    have h4 : (2 * x.re - x.im) ^ 2 + 3 * x.im ^ 2 = 4 := by linarith
    have him_lo : -1 ≤ x.im := by nlinarith [sq_nonneg (2 * x.re - x.im)]
    have him_hi : x.im ≤ 1 := by nlinarith [sq_nonneg (2 * x.re - x.im)]
    have h4' : (2 * x.im - x.re) ^ 2 + 3 * x.re ^ 2 = 4 := by linarith
    have hre_lo : -1 ≤ x.re := by nlinarith [sq_nonneg (2 * x.im - x.re)]
    have hre_hi : x.re ≤ 1 := by nlinarith [sq_nonneg (2 * x.im - x.re)]
    interval_cases hxi : x.im <;> interval_cases hxr : x.re
    all_goals try (exfalso; omega)
    · refine ⟨false, 2, ?_⟩
      ext <;> simp [hxr, hxi, omegaEis_eq_mk, sq]
    · refine ⟨true, 1, ?_⟩
      ext <;> simp [hxr, hxi, omegaEis_eq_mk]
    · refine ⟨true, 0, ?_⟩
      ext <;> simp [hxr, hxi]
    · refine ⟨false, 0, ?_⟩
      ext <;> simp [hxr, hxi]
    · refine ⟨false, 1, ?_⟩
      ext <;> simp [hxr, hxi, omegaEis_eq_mk]
    · refine ⟨true, 2, ?_⟩
      ext <;> simp [hxr, hxi, omegaEis_eq_mk, sq]
  · rintro ⟨s, k, rfl⟩
    rw [map_mul, map_pow]
    have hwn : omegaEis.norm = 1 := by rw [eisenstein_norm_eq]; norm_num
    rw [hwn, one_pow, mul_one]
    cases s <;> simp

/-- Every non-`χ`-divisible Eisenstein integer is congruent modulo `3` to a unit `±ω^k`. -/
theorem exists_unit_mod_three_of_not_chiEis_dvd {x : EisensteinInt} (hx : ¬ chiEis ∣ x) :
    ∃ (s : Bool) (k : Fin 3),
      (3 : EisensteinInt) ∣ x - (if s then (-1 : EisensteinInt) else 1) * omegaEis ^ k.val := by
  rw [chiEis_dvd_iff] at hx
  have hmod : (x.re + x.im) % 3 ≠ 0 := by omega
  have hre : x.re % 3 = 0 ∨ x.re % 3 = 1 ∨ x.re % 3 = 2 := by omega
  have him : x.im % 3 = 0 ∨ x.im % 3 = 1 ∨ x.im % 3 = 2 := by omega
  have hdvd : ∀ (a b : ℤ), (3 : ℤ) ∣ (x.re - a) → (3 : ℤ) ∣ (x.im - b) →
      (3 : EisensteinInt) ∣ x - ⟨a, b⟩ := by
    intro a b ⟨p, hp⟩ ⟨q, hq⟩
    refine ⟨⟨p, q⟩, ?_⟩
    ext
    · simp only [QuadraticAlgebra.re_sub, QuadraticAlgebra.re_mul]
      change x.re - a = 3 * p + (-1) * 0 * q
      linarith
    · simp only [QuadraticAlgebra.im_sub, QuadraticAlgebra.im_mul]
      change x.im - b = 3 * q + 0 * p + (-1) * 0 * q
      linarith
  rcases hre with hr0 | hr1 | hr2 <;> rcases him with hi0 | hi1 | hi2
  · exfalso; omega
  · refine ⟨false, 1, ?_⟩
    have hunit : (1 : EisensteinInt) * omegaEis ^ (1 : Fin 3).val = ⟨0, 1⟩ := by
      simp [omegaEis_eq_mk]
    simp only [Bool.false_eq_true, ↓reduceIte, hunit]
    exact hdvd 0 1 (by omega) (by omega)
  · refine ⟨true, 1, ?_⟩
    have hunit : (-1 : EisensteinInt) * omegaEis ^ (1 : Fin 3).val = ⟨0, -1⟩ := by
      ext <;> simp [omegaEis_eq_mk]
    simp only [↓reduceIte, hunit]
    exact hdvd 0 (-1) (by omega) (by omega)
  · refine ⟨false, 0, ?_⟩
    simpa using hdvd 1 0 (by omega) (by omega)
  · refine ⟨true, 2, ?_⟩
    have hunit : (-1 : EisensteinInt) * omegaEis ^ (2 : Fin 3).val = ⟨1, 1⟩ := by
      ext <;> simp [omegaEis_eq_mk, sq]
    simp only [↓reduceIte, hunit]
    exact hdvd 1 1 (by omega) (by omega)
  · exfalso; omega
  · refine ⟨true, 0, ?_⟩
    simpa using hdvd (-1) 0 (by omega) (by omega)
  · exfalso; omega
  · refine ⟨false, 2, ?_⟩
    have hunit : (1 : EisensteinInt) * omegaEis ^ (2 : Fin 3).val = ⟨-1, -1⟩ := by
      ext <;> simp [omegaEis_eq_mk, sq]
    simp only [Bool.false_eq_true, ↓reduceIte, hunit]
    exact hdvd (-1) (-1) (by omega) (by omega)

/-! ### 2. The Equal-`sde` Theorem for `U(3, ℛ_{3,χ})` -/

/-- All three entries of a unit vector in `ℛ_{3,χ}³` have the same smallest denominator exponent. -/
theorem sde_eq_of_unit_vec_eisensteinLoc {v : Fin 3 → ℂ}
    (hloc : ∀ i, IsInEisensteinLoc (v i)) (hunit : ∑ i : Fin 3, ‖v i‖ ^ 2 = 1) :
    ∀ i j : Fin 3, sde (v i) = sde (v j) := by
  set f := max (sde (v 0)) (max (sde (v 1)) (sde (v 2)))
  have hle : ∀ i : Fin 3, sde (v i) ≤ f := by
    intro i; fin_cases i
    · exact le_max_left _ _
    · exact le_trans (le_max_left _ _) (le_max_right _ _)
    · exact le_trans (le_max_right _ _) (le_max_right _ _)
  by_cases hf0 : f = 0
  · intro i j
    have hi : sde (v i) = 0 := Nat.eq_zero_of_le_zero (hf0 ▸ hle i)
    have hj : sde (v j) = 0 := Nat.eq_zero_of_le_zero (hf0 ▸ hle j)
    rw [hi, hj]
  · have hfpos : 0 < f := Nat.pos_of_ne_zero hf0
    have ha : ∀ i : Fin 3, ∃ a : EisensteinInt, v i = eisToComplex a / chiC ^ f := by
      intro i
      obtain ⟨b, hb⟩ := sde_spec (hloc i)
      refine ⟨b * chiEis ^ (f - sde (v i)), ?_⟩
      rw [map_mul, map_pow, eisToComplex_chiEis, hb, mul_assoc, ← pow_add,
        Nat.add_sub_of_le (hle i), mul_div_cancel_right₀ _ (pow_ne_zero f chiC_ne_zero)]
    choose a ha using ha
    have hnorm_sum : (a 0).norm + (a 1).norm + (a 2).norm = (3 : ℤ) ^ f := by
      have hR : (((a 0).norm + (a 1).norm + (a 2).norm : ℤ) : ℝ) = (((3 : ℤ) ^ f : ℤ) : ℝ) := by
        have h3f : ‖chiC ^ f‖ ^ 2 = (3 : ℝ) ^ f := by
          rw [norm_pow, norm_chiC, ← pow_mul, mul_comm, pow_mul, Real.sq_sqrt (by norm_num)]
        have hterm : ∀ i : Fin 3, ‖v i‖ ^ 2 * (3 : ℝ) ^ f = ((a i).norm : ℝ) := by
          intro i
          rw [ha i, norm_div, div_pow, h3f, norm_eisToComplex_sq,
            div_mul_cancel₀ _ (by positivity)]
        have hsum : (∑ i : Fin 3, ‖v i‖ ^ 2) * (3 : ℝ) ^ f =
            ((a 0).norm : ℝ) + ((a 1).norm : ℝ) + ((a 2).norm : ℝ) := by
          rw [Finset.sum_mul, Fin.sum_univ_three, hterm 0, hterm 1, hterm 2]
        rw [hunit, one_mul] at hsum
        push_cast
        linarith
      exact Int.cast_injective hR
    have hmax_attained : ∃ i₀ : Fin 3, sde (v i₀) = f := by
      rcases max_choice (sde (v 0)) (max (sde (v 1)) (sde (v 2))) with h0 | h12
      · exact ⟨0, h0.symm⟩
      · rcases max_choice (sde (v 1)) (sde (v 2)) with h1 | h2
        · exact ⟨1, (h12.trans h1).symm⟩
        · exact ⟨2, (h12.trans h2).symm⟩
    obtain ⟨i₀, hi₀⟩ := hmax_attained
    have hndvd₀ : ¬ chiEis ∣ a i₀ := by
      intro hdvd
      rcases hdvd with ⟨b, hb⟩
      have hdiv : v i₀ = eisToComplex b / chiC ^ (f - 1) := by
        rw [ha i₀, hb, map_mul, eisToComplex_chiEis]
        have hf1 : f = (f - 1) + 1 := (Nat.sub_add_cancel hfpos).symm
        conv_lhs => rw [hf1, pow_succ, mul_comm chiC (eisToComplex b)]
        rw [mul_div_mul_right _ _ chiC_ne_zero]
      have hle' : sde (v i₀) ≤ f - 1 := hdiv ▸ sde_div_chiC_pow_le b (f - 1)
      omega
    have hmod_sum : ((a 0).norm + (a 1).norm + (a 2).norm) % 3 = 0 := by
      rw [hnorm_sum]
      have hf1 : f = (f - 1) + 1 := (Nat.sub_add_cancel hfpos).symm
      rw [hf1, pow_succ]
      omega
    have hm0 := eisenstein_norm_mod_three (a 0)
    have hm1 := eisenstein_norm_mod_three (a 1)
    have hm2 := eisenstein_norm_mod_three (a 2)
    have hmi₀ : (a i₀).norm % 3 = 1 := by
      have h3nd : ¬ (3 : ℤ) ∣ (a i₀).norm := mt (three_dvd_norm_iff (a i₀)).mp hndvd₀
      have := eisenstein_norm_mod_three (a i₀)
      omega
    have hall_mod : ∀ i : Fin 3, (a i).norm % 3 = 1 := by
      have h012 : (a 0).norm % 3 = 1 ∧ (a 1).norm % 3 = 1 ∧ (a 2).norm % 3 = 1 := by
        fin_cases i₀
        · simp only [Fin.zero_eta] at hmi₀; omega
        · simp only [Fin.mk_one] at hmi₀; omega
        · simp only [Fin.reduceFinMk] at hmi₀; omega
      intro i; fin_cases i
      · exact h012.1
      · exact h012.2.1
      · exact h012.2.2
    have hall_sde : ∀ i : Fin 3, sde (v i) = f := by
      intro i
      rw [ha i]
      apply sde_div_chiC_pow_eq
      intro hdvd
      have h3d := (three_dvd_norm_iff (a i)).mpr hdvd
      have := hall_mod i
      omega
    intro i j
    rw [hall_sde i, hall_sde j]

/-- **Equal-`sde` Theorem** (`main.tex:579`): all 9 entries of any matrix `U ∈ U(3, ℛ_{3,χ})`
have the exact same smallest denominator exponent `sde`. -/
theorem sde_eq_of_mem_unitaryEisensteinLoc {U : Matrix.unitaryGroup (Fin 3) ℂ}
    (hU : U ∈ unitaryEisensteinLoc) (i₁ j₁ i₂ j₂ : Fin 3) :
    sde (U.1 i₁ j₁) = sde (U.1 i₂ j₂) := by
  have hU' := (mem_unitaryEisensteinLoc_iff U).mp hU
  have hcol : ∀ (j : Fin 3), ∑ i : Fin 3, ‖U.1 i j‖ ^ 2 = 1 := by
    intro j
    have hmul := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℂ ↦ (M j j).re)
      (Matrix.mem_unitaryGroup_iff'.mp U.2)
    rw [Matrix.star_eq_conjTranspose, Matrix.mul_apply, Complex.re_sum] at hmul
    simp only [Matrix.one_apply_eq, Complex.one_re, Matrix.conjTranspose_apply] at hmul
    rw [← hmul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re, Complex.sq_norm]
  have hrow : ∀ (i : Fin 3), ∑ j : Fin 3, ‖U.1 i j‖ ^ 2 = 1 := by
    intro i
    have hmul := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℂ ↦ (M i i).re)
      (Matrix.mem_unitaryGroup_iff.mp U.2)
    rw [Matrix.star_eq_conjTranspose, Matrix.mul_apply, Complex.re_sum] at hmul
    simp only [Matrix.one_apply_eq, Complex.one_re, Matrix.conjTranspose_apply] at hmul
    rw [← hmul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.sq_norm]
  have hstep1 : sde (U.1 i₁ j₁) = sde (U.1 i₁ j₂) :=
    sde_eq_of_unit_vec_eisensteinLoc (fun j ↦ hU' i₁ j) (hrow i₁) j₁ j₂
  have hstep2 : sde (U.1 i₁ j₂) = sde (U.1 i₂ j₂) :=
    sde_eq_of_unit_vec_eisensteinLoc (fun i ↦ hU' i j₂) (hcol j₂) i₁ i₂
  exact hstep1.trans hstep2

/-- Matrix-level smallest denominator exponent `matSde U := sde (U 0 0)` (`main.tex:579, 591`). -/
noncomputable def matSde (U : Matrix (Fin 3) (Fin 3) ℂ) : ℕ := sde (U 0 0)

theorem matSde_eq (U : Matrix (Fin 3) (Fin 3) ℂ) : matSde U = sde (U 0 0) := by rfl

/-! ### 3. Classification of Zero-`sde` Unitaries (`T_D` Lookup Table) -/

/-- Every zero-`sde` matrix in `U(3, ℛ_{3,χ})` lies in `cliffordRGroup` (`main.tex:579, 612`). -/
theorem mem_cliffordRGroup_of_sde_zero {U : Matrix.unitaryGroup (Fin 3) ℂ}
    (hU : U ∈ unitaryEisensteinLoc) (h0 : matSde U.1 = 0) : U ∈ cliffordRGroup := by
  have hU' := (mem_unitaryEisensteinLoc_iff U).mp hU
  have hall0 : ∀ i j : Fin 3, U.1 i j ∈ Set.range eisToComplex := by
    intro i j
    have hs : sde (U.1 i j) = 0 := by
      rw [sde_eq_of_mem_unitaryEisensteinLoc hU i j 0 0]; exact h0
    exact (sde_eq_zero_iff (hU' i j)).mp hs
  choose M hM using hall0
  have hrow_norm : ∀ i : Fin 3, (M i 0).norm + (M i 1).norm + (M i 2).norm = 1 := by
    intro i
    have hmul := congrArg (fun A : Matrix (Fin 3) (Fin 3) ℂ ↦ (A i i).re)
      (Matrix.mem_unitaryGroup_iff.mp U.2)
    rw [Matrix.star_eq_conjTranspose, Matrix.mul_apply, Complex.re_sum, Fin.sum_univ_three] at hmul
    simp only [Matrix.one_apply_eq, Complex.one_re, Matrix.conjTranspose_apply] at hmul
    have hterm : ∀ j : Fin 3, (U.1 i j * star (U.1 i j)).re = ((M i j).norm : ℝ) := by
      intro j
      rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re, ← Complex.sq_norm, ← hM i j,
        norm_eisToComplex_sq]
    have hR : (((M i 0).norm + (M i 1).norm + (M i 2).norm : ℤ) : ℝ) = ((1 : ℤ) : ℝ) := by
      push_cast
      rw [← hterm 0, ← hterm 1, ← hterm 2]
      simpa [Complex.star_def] using hmul
    exact Int.cast_injective hR
  have hcol_norm : ∀ j : Fin 3, (M 0 j).norm + (M 1 j).norm + (M 2 j).norm = 1 := by
    intro j
    have hmul := congrArg (fun A : Matrix (Fin 3) (Fin 3) ℂ ↦ (A j j).re)
      (Matrix.mem_unitaryGroup_iff'.mp U.2)
    rw [Matrix.star_eq_conjTranspose, Matrix.mul_apply, Complex.re_sum, Fin.sum_univ_three] at hmul
    simp only [Matrix.one_apply_eq, Complex.one_re, Matrix.conjTranspose_apply] at hmul
    have hterm : ∀ i : Fin 3, (star (U.1 i j) * U.1 i j).re = ((M i j).norm : ℝ) := by
      intro i
      rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.ofReal_re, ← Complex.sq_norm,
        ← hM i j, norm_eisToComplex_sq]
    have hR : (((M 0 j).norm + (M 1 j).norm + (M 2 j).norm : ℤ) : ℝ) = ((1 : ℤ) : ℝ) := by
      push_cast
      rw [← hterm 0, ← hterm 1, ← hterm 2]
      simpa [Complex.star_def] using hmul
    exact Int.cast_injective hR
  have hex_row : ∀ i : Fin 3, ∃ j : Fin 3, (M i j).norm = 1 ∧ ∀ j' ≠ j, M i j' = 0 := by
    intro i
    have hn0 := eisenstein_norm_nonneg (M i 0)
    have hn1 := eisenstein_norm_nonneg (M i 1)
    have hn2 := eisenstein_norm_nonneg (M i 2)
    have hs := hrow_norm i
    have hcases : ((M i 0).norm = 1 ∧ (M i 1).norm = 0 ∧ (M i 2).norm = 0) ∨
        ((M i 0).norm = 0 ∧ (M i 1).norm = 1 ∧ (M i 2).norm = 0) ∨
        ((M i 0).norm = 0 ∧ (M i 1).norm = 0 ∧ (M i 2).norm = 1) := by omega
    rcases hcases with ⟨ha, hb, hc⟩ | ⟨ha, hb, hc⟩ | ⟨ha, hb, hc⟩
    · refine ⟨0, ha, fun j' hj' ↦ ?_⟩
      fin_cases j'
      · exact absurd rfl hj'
      · exact (eisenstein_norm_eq_zero_iff _).mp hb
      · exact (eisenstein_norm_eq_zero_iff _).mp hc
    · refine ⟨1, hb, fun j' hj' ↦ ?_⟩
      fin_cases j'
      · exact (eisenstein_norm_eq_zero_iff _).mp ha
      · exact absurd rfl hj'
      · exact (eisenstein_norm_eq_zero_iff _).mp hc
    · refine ⟨2, hc, fun j' hj' ↦ ?_⟩
      fin_cases j'
      · exact (eisenstein_norm_eq_zero_iff _).mp ha
      · exact (eisenstein_norm_eq_zero_iff _).mp hb
      · exact absurd rfl hj'
  choose f hf1 hf0 using hex_row
  have hf_inj : Function.Injective f := by
    intro i₁ i₂ heq
    by_contra hne
    have hsum := hcol_norm (f i₁)
    have hn0 := eisenstein_norm_nonneg (M 0 (f i₁))
    have hn1 := eisenstein_norm_nonneg (M 1 (f i₁))
    have hn2 := eisenstein_norm_nonneg (M 2 (f i₁))
    have hi1 : (M i₁ (f i₁)).norm = 1 := hf1 i₁
    have hi2 : (M i₂ (f i₁)).norm = 1 := by rw [heq]; exact hf1 i₂
    fin_cases i₁ <;> fin_cases i₂
    all_goals
      dsimp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hne hi1 hi2 hsum hn0 hn1 hn2
    all_goals first | exact absurd rfl hne | linarith
  let σ : Equiv.Perm (Fin 3) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)
  have hunit_i : ∀ i : Fin 3, ∃ (s : Bool) (k : Fin 3),
      M i (σ i) = (if s then (-1 : EisensteinInt) else 1) * omegaEis ^ k.val := fun i ↦
    (eisenstein_norm_eq_one_iff _).mp (hf1 i)
  choose s k hsk using hunit_i
  have hdecomp : U = diagSignUnitary (s 0) (s 1) (s 2) * qutritDUnitary (k 0) (k 1) (k 2) *
      permMatrix3Unitary σ := by
    apply Subtype.ext
    ext i j
    simp only [Submonoid.coe_mul, diagSignUnitary_coe, qutritDUnitary_coe, permMatrix3Unitary_coe]
    rw [← hM i j]
    simp only [Matrix.mul_apply, Fin.sum_univ_three, Matrix.diagonal_apply,
      qutritD_apply, permMatrix3_apply]
    by_cases hji : j = σ i
    · subst hji
      rw [hsk i, map_mul, map_pow, eisToComplex_omegaEis]
      fin_cases i
      · cases hs0 : s 0 <;> simp [hs0]
      · cases hs1 : s 1 <;> simp [hs1]
      · cases hs2 : s 2 <;> simp [hs2]
    · have hzero : M i j = 0 := hf0 i j hji
      rw [hzero, map_zero]
      fin_cases i <;>
        (simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hji; simp [hji])
  rw [hdecomp]
  exact mul_mem (mul_mem (diagSignUnitary_mem_cliffordRGroup _ _ _)
    (qutritDUnitary_mem_cliffordRGroup _ _ _)) (permMatrix3Unitary_mem_cliffordRGroup σ)

/-! ### 4. Single-Step `sde` Reduction and Exact Synthesis Algorithm (Algorithm 3) -/

/-- One reduction factor `H D(a₀, a₁, a₂) R^ε X^δ` from Eq. (`eq:normal_form`,
`main.tex:572, 598`). -/
noncomputable def stepGate (a₀ a₁ a₂ δ : Fin 3) (ε : Fin 2) : Matrix (Fin 3) (Fin 3) ℂ :=
  qutritH * qutritD a₀ a₁ a₂ * qutritR ^ ε.val * qutritX ^ δ.val

/-- Unitary version of `stepGate`. -/
noncomputable def stepGateUnitary (a₀ a₁ a₂ δ : Fin 3) (ε : Fin 2) :
    Matrix.unitaryGroup (Fin 3) ℂ :=
  qutritHUnitary * qutritDUnitary a₀ a₁ a₂ * qutritRUnitary ^ ε.val * qutritXUnitary ^ δ.val

theorem stepGateUnitary_coe (a₀ a₁ a₂ δ : Fin 3) (ε : Fin 2) :
    (stepGateUnitary a₀ a₁ a₂ δ ε).1 = stepGate a₀ a₁ a₂ δ ε := by
  simp only [stepGateUnitary, stepGate, Submonoid.coe_mul, SubmonoidClass.coe_pow,
    qutritHUnitary_coe, qutritDUnitary_coe, qutritRUnitary_coe, qutritXUnitary_coe]

/-- Every `stepGateUnitary` belongs to `cliffordRGroup`. -/
theorem stepGateUnitary_mem_cliffordRGroup (a₀ a₁ a₂ δ : Fin 3) (ε : Fin 2) :
    stepGateUnitary a₀ a₁ a₂ δ ε ∈ cliffordRGroup :=
  mul_mem (mul_mem (mul_mem qutritHUnitary_mem_cliffordRGroup
    (qutritDUnitary_mem_cliffordRGroup a₀ a₁ a₂))
    (pow_mem qutritRUnitary_mem_cliffordRGroup ε.val))
    (pow_mem qutritXUnitary_mem_cliffordRGroup δ.val)

/-- Multiplying any matrix `U ∈ U(3, ℛ_{3,χ})` on the left by `stepGateᴴ` increases `sde`
by at most `1`. -/
private lemma matSde_stepGate_inv_mul_le (a₀ a₁ a₂ δ : Fin 3) (ε : Fin 2)
    {U : Matrix.unitaryGroup (Fin 3) ℂ} (hU : U ∈ unitaryEisensteinLoc) :
    matSde (((stepGateUnitary a₀ a₁ a₂ δ ε)⁻¹ * U).1) ≤ matSde U.1 + 1 := by
  have hU' := (mem_unitaryEisensteinLoc_iff U).mp hU
  have hG_sde : ∀ i j : Fin 3, sde (((stepGateUnitary a₀ a₁ a₂ δ ε)⁻¹).1 i j) ≤ 1 := by
    intro i j
    have hX_mem : ∀ n : ℕ, ∀ r c : Fin 3, ((qutritX ^ n) r c) ∈ Set.range eisToComplex := by
      intro n
      induction n with
      | zero =>
        intro r c; rw [pow_zero, Matrix.one_apply]; split_ifs
        · exact ⟨1, map_one _⟩
        · exact ⟨0, map_zero _⟩
      | succ n ih =>
        intro r c; rw [pow_succ, Matrix.mul_apply, Fin.sum_univ_three]
        have h1 : ∀ k : Fin 3, (qutritX ^ n) r k * qutritX k c ∈ Set.range eisToComplex := by
          intro k
          obtain ⟨x, hx⟩ := ih r k
          rw [← hx, qutritX_apply]
          split_ifs
          · exact ⟨x, by simp⟩
          · exact ⟨0, by simp⟩
        obtain ⟨x0, hx0⟩ := h1 0
        obtain ⟨x1, hx1⟩ := h1 1
        obtain ⟨x2, hx2⟩ := h1 2
        exact ⟨x0 + x1 + x2, by rw [map_add, map_add, hx0, hx1, hx2]⟩
    set K := qutritDUnitary a₀ a₁ a₂ * qutritRUnitary ^ ε.val * qutritXUnitary ^ δ.val
    have hDXR : ∀ r c : Fin 3, (K⁻¹).1 r c ∈ Set.range eisToComplex := by
      intro r c
      have hDRX_int : ∀ r' c' : Fin 3, K.1 r' c' ∈ Set.range eisToComplex := by
        intro r' c'
        have hKcoe : K.1 = qutritD a₀ a₁ a₂ * qutritR ^ ε.val * qutritX ^ δ.val := by
          simp only [K, Submonoid.coe_mul, SubmonoidClass.coe_pow, qutritDUnitary_coe,
            qutritRUnitary_coe, qutritXUnitary_coe]
        rw [hKcoe]
        have hD_int : ∀ x y : Fin 3, qutritD a₀ a₁ a₂ x y ∈ Set.range eisToComplex := by
          intro x y; rw [qutritD_apply]
          split_ifs
          · exact ⟨omegaEis ^ a₀.val, by rw [map_pow, eisToComplex_omegaEis]⟩
          · exact ⟨omegaEis ^ a₁.val, by rw [map_pow, eisToComplex_omegaEis]⟩
          · exact ⟨omegaEis ^ a₂.val, by rw [map_pow, eisToComplex_omegaEis]⟩
          · exact ⟨0, map_zero _⟩
        have hR_int : ∀ x y : Fin 3, (qutritR ^ ε.val) x y ∈ Set.range eisToComplex := by
          intro x y
          fin_cases ε
          · rw [pow_zero, Matrix.one_apply]; split_ifs
            · exact ⟨1, map_one _⟩
            · exact ⟨0, map_zero _⟩
          · rw [pow_one, qutritR_apply]; split_ifs
            · exact ⟨-1, by simp⟩
            · exact ⟨1, by simp⟩
            · exact ⟨0, by simp⟩
        have hDR_int : ∀ x y : Fin 3,
            (qutritD a₀ a₁ a₂ * qutritR ^ ε.val) x y ∈ Set.range eisToComplex := by
          intro x y
          rw [Matrix.mul_apply, Fin.sum_univ_three]
          have hterm : ∀ k : Fin 3,
              qutritD a₀ a₁ a₂ x k * (qutritR ^ ε.val) k y ∈ Set.range eisToComplex := by
            intro k
            obtain ⟨u, hu⟩ := hD_int x k
            obtain ⟨v, hv⟩ := hR_int k y
            exact ⟨u * v, by rw [map_mul, hu, hv]⟩
          obtain ⟨u0, hu0⟩ := hterm 0; obtain ⟨u1, hu1⟩ := hterm 1; obtain ⟨u2, hu2⟩ := hterm 2
          exact ⟨u0 + u1 + u2, by rw [map_add, map_add, hu0, hu1, hu2]⟩
        rw [Matrix.mul_apply, Fin.sum_univ_three]
        have hterm : ∀ k : Fin 3,
            (qutritD a₀ a₁ a₂ * qutritR ^ ε.val) r' k * (qutritX ^ δ.val) k c' ∈
              Set.range eisToComplex := by
          intro k
          obtain ⟨u, hu⟩ := hDR_int r' k
          obtain ⟨v, hv⟩ := hX_mem δ.val k c'
          exact ⟨u * v, by rw [map_mul, hu, hv]⟩
        obtain ⟨u0, hu0⟩ := hterm 0; obtain ⟨u1, hu1⟩ := hterm 1; obtain ⟨u2, hu2⟩ := hterm 2
        exact ⟨u0 + u1 + u2, by rw [map_add, map_add, hu0, hu1, hu2]⟩
      obtain ⟨u, hu⟩ := hDRX_int c r
      refine ⟨star u, ?_⟩
      rw [eisToComplex_star, hu, unitaryGroup_inv_coe, Matrix.conjTranspose_apply]
    have hsplit : (stepGateUnitary a₀ a₁ a₂ δ ε)⁻¹ = K⁻¹ * qutritHUnitary⁻¹ := by
      simp only [stepGateUnitary, K, mul_assoc, mul_inv_rev]
    rw [hsplit, Submonoid.coe_mul, unitaryGroup_inv_coe qutritHUnitary, qutritHUnitary_coe,
      Matrix.mul_apply]
    have hHinv_loc := (mem_unitaryEisensteinLoc_iff _).mp
      (inv_mem qutritHUnitary_mem_unitaryEisensteinLoc)
    have hH_loc := (mem_unitaryEisensteinLoc_iff _).mp qutritHUnitary_mem_unitaryEisensteinLoc
    refine sde_sum_le _ _ 1 (fun k _ ↦ ?_) (fun k _ ↦ ?_)
    · obtain ⟨u, hu⟩ := hDXR i k
      exact isInEisensteinLoc_mul (by rw [← hu]; exact isInEisensteinLoc_eisToComplex u)
        (by simpa [unitaryGroup_inv_coe, qutritHUnitary_coe] using hHinv_loc k j)
    · obtain ⟨u, hu⟩ := hDXR i k
      have hH_sde : sde (qutritHᴴ k j) ≤ 1 := by
        rw [Matrix.conjTranspose_apply, sde_star (by simpa [qutritHUnitary_coe] using hH_loc j k)]
        rw [qutritH_apply, ← eisToComplex_omegaEis, ← map_pow, ← pow_one chiC]
        exact sde_div_chiC_pow_le _ 1
      have hHkj_loc : IsInEisensteinLoc (qutritHᴴ k j) := by
        simpa [unitaryGroup_inv_coe, qutritHUnitary_coe] using hHinv_loc k j
      calc sde ((K⁻¹).1 i k * qutritHᴴ k j)
          ≤ sde ((K⁻¹).1 i k) + sde (qutritHᴴ k j) :=
            sde_mul_le_add (by rw [← hu]; exact isInEisensteinLoc_eisToComplex u) hHkj_loc
        _ = 0 + sde (qutritHᴴ k j) := by rw [← hu, sde_eisToComplex]
        _ ≤ 1 := by omega
  rw [matSde_eq, Submonoid.coe_mul, Matrix.mul_apply]
  have hG_loc := (mem_unitaryEisensteinLoc_iff _).mp
    (inv_mem (cliffordRGroup_le_unitaryEisensteinLoc
      (stepGateUnitary_mem_cliffordRGroup a₀ a₁ a₂ δ ε)))
  refine sde_sum_le _ _ (matSde U.1 + 1)
    (fun k _ ↦ isInEisensteinLoc_mul (hG_loc 0 k) (hU' k 0))
    (fun k _ ↦ ?_)
  have hUk : sde (U.1 k 0) = matSde U.1 := sde_eq_of_mem_unitaryEisensteinLoc hU k 0 0 0
  calc sde (((stepGateUnitary a₀ a₁ a₂ δ ε)⁻¹).1 0 k * U.1 k 0)
      ≤ sde (((stepGateUnitary a₀ a₁ a₂ δ ε)⁻¹).1 0 k) + sde (U.1 k 0) :=
        sde_mul_le_add (hG_loc 0 k) (hU' k 0)
    _ ≤ 1 + matSde U.1 := by rw [hUk]; exact Nat.add_le_add_right (hG_sde 0 k) _
    _ = matSde U.1 + 1 := Nat.add_comm _ _

/-- **Single-Step `sde` Reduction Lemma** (`main.tex:579, 596-607`): for any
`U ∈ U(3, ℛ_{3,χ})` with `sde(U) > 0`, there exist `a₀, a₁, a₂, δ ∈ Fin 3` and `ε ∈ Fin 2` such
that `H D(a₀, a₁, a₂) R^ε X^δ U` has `sde` equal to `sde(U) - 1`. -/
theorem exists_sde_reduction_step {U : Matrix.unitaryGroup (Fin 3) ℂ}
    (hU : U ∈ unitaryEisensteinLoc) (hpos : 0 < matSde U.1) :
    ∃ (a₀ a₁ a₂ δ : Fin 3) (ε : Fin 2),
      matSde ((stepGateUnitary a₀ a₁ a₂ δ ε * U).1) = matSde U.1 - 1 := by
  have hU' := (mem_unitaryEisensteinLoc_iff U).mp hU
  set s := matSde U.1
  have hcol_sde : ∀ i : Fin 3, sde (U.1 i 0) = s := fun i ↦
    sde_eq_of_mem_unitaryEisensteinLoc hU i 0 0 0
  have hc_ex : ∀ i : Fin 3, ∃ c : EisensteinInt, U.1 i 0 = eisToComplex c / chiC ^ s ∧
      ¬ chiEis ∣ c := by
    intro i
    obtain ⟨c, hc⟩ := sde_spec (hU' i 0)
    rw [hcol_sde i] at hc
    have hdiv : U.1 i 0 = eisToComplex c / chiC ^ s :=
      eq_div_of_mul_eq (pow_ne_zero s chiC_ne_zero) hc.symm
    refine ⟨c, hdiv, ?_⟩
    intro hdvd
    rcases hdvd with ⟨b, hb⟩
    have hdiv' : U.1 i 0 = eisToComplex b / chiC ^ (s - 1) := by
      rw [hdiv, hb, map_mul, eisToComplex_chiEis]
      have hs1 : s = (s - 1) + 1 := (Nat.sub_add_cancel hpos).symm
      conv_lhs => rw [hs1, pow_succ, mul_comm chiC (eisToComplex b)]
      rw [mul_div_mul_right _ _ chiC_ne_zero]
    have hle : sde (U.1 i 0) ≤ s - 1 := hdiv' ▸ sde_div_chiC_pow_le b (s - 1)
    rw [hcol_sde i] at hle
    omega
  choose c hc hndvd using hc_ex
  have hunit_mod : ∀ i : Fin 3, ∃ (sg : Bool) (k : Fin 3),
      (3 : EisensteinInt) ∣ c i - (if sg then (-1 : EisensteinInt) else 1) * omegaEis ^ k.val :=
    fun i ↦ exists_unit_mod_three_of_not_chiEis_dvd (hndvd i)
  choose sg k hsgk using hunit_mod
  have hm1 : (-1 : Fin 3) = 2 := by decide
  have hm2 : (-2 : Fin 3) = 1 := by decide
  have halign : ∃ (δ : Fin 3) (ε : Fin 2) (t : Bool),
      sg (0 - δ) = t ∧ sg (1 - δ) = t ∧ xor (ε.val == 1) (sg (2 - δ)) = t := by
    cases h0 : sg 0 <;> cases h1 : sg 1 <;> cases h2 : sg 2
    · exact ⟨0, 0, false, by simp [h0, h1, h2]⟩
    · exact ⟨0, 1, false, by simp [h0, h1, h2]⟩
    · exact ⟨1, 1, false, by simp [hm1, h0, h1, h2]⟩
    · exact ⟨2, 1, true, by simp [hm2, h0, h1, h2]⟩
    · exact ⟨2, 1, false, by simp [hm2, h0, h1, h2]⟩
    · exact ⟨1, 1, true, by simp [hm1, h0, h1, h2]⟩
    · exact ⟨0, 1, true, by simp [h0, h1, h2]⟩
    · exact ⟨0, 0, true, by simp [h0, h1, h2]⟩
  obtain ⟨δ, ε, t, ht0, ht1, ht2⟩ := halign
  let a₀ : Fin 3 := -k (0 - δ)
  let a₁ : Fin 3 := -k (1 - δ)
  let a₂ : Fin 3 := -k (2 - δ)
  refine ⟨a₀, a₁, a₂, δ, ε, ?_⟩
  set U' := stepGateUnitary a₀ a₁ a₂ δ ε * U
  have hU'_loc : U' ∈ unitaryEisensteinLoc :=
    mul_mem (cliffordRGroup_le_unitaryEisensteinLoc (stepGateUnitary_mem_cliffordRGroup _ _ _ _ _))
      hU
  have hXmul : ∀ i : Fin 3, (qutritX ^ δ.val * U.1) i 0 = U.1 (i - δ) 0 := by
    intro i
    fin_cases δ
    · simp
    · simp only [pow_one, Matrix.mul_apply, Fin.sum_univ_three, qutritX_apply]
      fin_cases i <;> simp [hm1]
    · simp only [sq, Matrix.mul_apply, Fin.sum_univ_three, qutritX_apply]
      fin_cases i <;> simp [hm2]
  have hRmul : ∀ i : Fin 3, (qutritR ^ ε.val * (qutritX ^ δ.val * U.1)) i 0 =
      (if i = 2 ∧ ε.val = 1 then (-1 : ℂ) else 1) * U.1 (i - δ) 0 := by
    intro i
    rw [Matrix.mul_apply, Fin.sum_univ_three]
    fin_cases ε <;> fin_cases i <;> simp [hXmul]
  have hDmul : ∀ i : Fin 3,
      (qutritD a₀ a₁ a₂ * (qutritR ^ ε.val * (qutritX ^ δ.val * U.1))) i 0 =
        (if i = 0 then omegaC ^ a₀.val
         else if i = 1 then omegaC ^ a₁.val
         else omegaC ^ a₂.val) *
        (if i = 2 ∧ ε.val = 1 then (-1 : ℂ) else 1) * U.1 (i - δ) 0 := by
    intro i
    rw [Matrix.mul_apply, Fin.sum_univ_three, hRmul 0, hRmul 1, hRmul 2]
    fin_cases i <;> simp
  have h00 : U'.1 0 0 =
      (omegaC ^ a₀.val * U.1 (0 - δ) 0 +
       omegaC ^ a₁.val * U.1 (1 - δ) 0 +
       (if ε.val = 1 then (-1 : ℂ) else 1) * omegaC ^ a₂.val * U.1 (2 - δ) 0) / chiC := by
    have hcoe : U'.1 =
        qutritH * (qutritD a₀ a₁ a₂ * (qutritR ^ ε.val * (qutritX ^ δ.val * U.1))) := by
      simp only [U', Submonoid.coe_mul, stepGateUnitary_coe, stepGate, Matrix.mul_assoc]
    rw [hcoe, Matrix.mul_apply, Fin.sum_univ_three, hDmul 0, hDmul 1, hDmul 2]
    simp only [qutritH_apply, Fin.val_zero, zero_mul, pow_zero]
    fin_cases ε <;> simp <;> ring
  let num : EisensteinInt :=
    omegaEis ^ a₀.val * c (0 - δ) +
    omegaEis ^ a₁.val * c (1 - δ) +
    (if ε.val = 1 then (-1 : EisensteinInt) else 1) * omegaEis ^ a₂.val * c (2 - δ)
  have h00_num : U'.1 0 0 = eisToComplex num / chiC ^ (s + 1) := by
    rw [h00, hc (0 - δ), hc (1 - δ), hc (2 - δ)]
    simp only [num, map_add, map_mul, map_pow, eisToComplex_omegaEis]
    have hif : eisToComplex (if ε.val = 1 then (-1 : EisensteinInt) else 1) =
        (if ε.val = 1 then (-1 : ℂ) else 1) := by
      split_ifs <;> simp
    rw [hif, pow_succ]
    have hne1 : chiC ≠ 0 := chiC_ne_zero
    have hne2 : chiC ^ s ≠ 0 := pow_ne_zero s chiC_ne_zero
    field_simp [hne1, hne2]
  have homega_cancel : ∀ j : Fin 3, omegaEis ^ ((-j : Fin 3).val) * omegaEis ^ j.val = 1 := by
    intro j
    rw [← pow_add]
    fin_cases j
    · simp
    · simp [hm1, omegaEis_cube]
    · simp [hm2, omegaEis_cube]
  have hdvd3 : (3 : EisensteinInt) ∣ num := by
    have h0' : (3 : EisensteinInt) ∣ omegaEis ^ a₀.val * c (0 - δ) -
        (if t then (-1 : EisensteinInt) else 1) := by
      obtain ⟨q, hq⟩ := hsgk (0 - δ)
      refine ⟨omegaEis ^ a₀.val * q, ?_⟩
      have hmul := congrArg (omegaEis ^ a₀.val * ·) hq
      have hterm : omegaEis ^ a₀.val *
          ((if sg (0 - δ) then (-1 : EisensteinInt) else 1) * omegaEis ^ (k (0 - δ)).val) =
          (if t then (-1 : EisensteinInt) else 1) := by
        rw [ht0]
        calc omegaEis ^ a₀.val *
              ((if t then (-1 : EisensteinInt) else 1) * omegaEis ^ (k (0 - δ)).val)
            = (if t then (-1 : EisensteinInt) else 1) *
              (omegaEis ^ a₀.val * omegaEis ^ (k (0 - δ)).val) := by ring
          _ = (if t then (-1 : EisensteinInt) else 1) * 1 := by rw [homega_cancel]
          _ = _ := mul_one _
      rw [mul_sub, hterm] at hmul
      linear_combination hmul
    have h1' : (3 : EisensteinInt) ∣ omegaEis ^ a₁.val * c (1 - δ) -
        (if t then (-1 : EisensteinInt) else 1) := by
      obtain ⟨q, hq⟩ := hsgk (1 - δ)
      refine ⟨omegaEis ^ a₁.val * q, ?_⟩
      have hmul := congrArg (omegaEis ^ a₁.val * ·) hq
      have hterm : omegaEis ^ a₁.val *
          ((if sg (1 - δ) then (-1 : EisensteinInt) else 1) * omegaEis ^ (k (1 - δ)).val) =
          (if t then (-1 : EisensteinInt) else 1) := by
        rw [ht1]
        calc omegaEis ^ a₁.val *
              ((if t then (-1 : EisensteinInt) else 1) * omegaEis ^ (k (1 - δ)).val)
            = (if t then (-1 : EisensteinInt) else 1) *
              (omegaEis ^ a₁.val * omegaEis ^ (k (1 - δ)).val) := by ring
          _ = (if t then (-1 : EisensteinInt) else 1) * 1 := by rw [homega_cancel]
          _ = _ := mul_one _
      rw [mul_sub, hterm] at hmul
      linear_combination hmul
    have h2' : (3 : EisensteinInt) ∣
        (if ε.val = 1 then (-1 : EisensteinInt) else 1) * omegaEis ^ a₂.val * c (2 - δ) -
        (if t then (-1 : EisensteinInt) else 1) := by
      obtain ⟨q, hq⟩ := hsgk (2 - δ)
      refine ⟨(if ε.val = 1 then (-1 : EisensteinInt) else 1) * omegaEis ^ a₂.val * q, ?_⟩
      have hsign : (if ε.val = 1 then (-1 : EisensteinInt) else 1) *
          (if sg (2 - δ) then (-1 : EisensteinInt) else 1) =
          (if t then (-1 : EisensteinInt) else 1) := by
        rw [← ht2]
        fin_cases ε <;> cases sg (2 - δ) <;> simp
      have hmul := congrArg
        (((if ε.val = 1 then (-1 : EisensteinInt) else 1) * omegaEis ^ a₂.val) * ·) hq
      rw [mul_sub] at hmul
      have hrhs : (if ε.val = 1 then (-1 : EisensteinInt) else 1) * omegaEis ^ a₂.val *
          ((if sg (2 - δ) then (-1 : EisensteinInt) else 1) * omegaEis ^ (k (2 - δ)).val) =
          (if t then (-1 : EisensteinInt) else 1) := by
        calc (if ε.val = 1 then (-1 : EisensteinInt) else 1) * omegaEis ^ a₂.val *
              ((if sg (2 - δ) then (-1 : EisensteinInt) else 1) * omegaEis ^ (k (2 - δ)).val)
            = ((if ε.val = 1 then (-1 : EisensteinInt) else 1) *
                (if sg (2 - δ) then (-1 : EisensteinInt) else 1)) *
                (omegaEis ^ a₂.val * omegaEis ^ (k (2 - δ)).val) := by ring
          _ = (if t then (-1 : EisensteinInt) else 1) * 1 := by rw [hsign, homega_cancel]
          _ = _ := mul_one _
      rw [hrhs] at hmul
      linear_combination hmul
    rcases h0' with ⟨q0, hq0⟩
    rcases h1' with ⟨q1, hq1⟩
    rcases h2' with ⟨q2, hq2⟩
    refine ⟨q0 + q1 + q2 + (if t then (-1 : EisensteinInt) else 1), ?_⟩
    change omegaEis ^ a₀.val * c (0 - δ) + omegaEis ^ a₁.val * c (1 - δ) +
      (if ε.val = 1 then (-1 : EisensteinInt) else 1) * omegaEis ^ a₂.val * c (2 - δ) = _
    linear_combination hq0 + hq1 + hq2
  rcases hdvd3 with ⟨q, hq⟩
  have hU'_le : matSde U'.1 ≤ s - 1 := by
    have hdiv : U'.1 0 0 = eisToComplex (-q) / chiC ^ (s - 1) := by
      rw [h00_num, hq]
      have h3 : (3 : EisensteinInt) = -chiEis ^ 2 := by rw [chiEis_sq]; ring
      rw [h3, neg_mul, map_neg, map_mul, map_pow, eisToComplex_chiEis]
      have hs1 : s + 1 = (s - 1) + 2 := by omega
      rw [hs1, pow_add, map_neg]
      have hne0 : chiC ≠ 0 := chiC_ne_zero
      have hnes : chiC ^ (s - 1) ≠ 0 := pow_ne_zero (s - 1) chiC_ne_zero
      field_simp [hne0, hnes]
    rw [matSde_eq, hdiv]
    exact sde_div_chiC_pow_le (-q) (s - 1)
  have hU'_ge : s ≤ matSde U'.1 + 1 := by
    have hback : (stepGateUnitary a₀ a₁ a₂ δ ε)⁻¹ * U' = U := by
      simp [U']
    have := matSde_stepGate_inv_mul_le a₀ a₁ a₂ δ ε hU'_loc
    rwa [hback] at this
  omega

/-- **Main Group Equality Theorem (`main.tex:207`)**: the single-qutrit Clifford+R group equals the
unitary group over the localized Eisenstein ring: `(C + R)₃ = U(3, ℛ_{3,χ})`. -/
theorem cliffordRGroup_eq_unitaryEisensteinLoc :
    cliffordRGroup = unitaryEisensteinLoc := by
  apply le_antisymm cliffordRGroup_le_unitaryEisensteinLoc
  intro U hU
  suffices ∀ n : ℕ, ∀ V : Matrix.unitaryGroup (Fin 3) ℂ,
      V ∈ unitaryEisensteinLoc → matSde V.1 = n → V ∈ cliffordRGroup from
    this (matSde U.1) U hU rfl
  intro n
  induction n with
  | zero =>
    intro V hV h0
    exact mem_cliffordRGroup_of_sde_zero hV h0
  | succ n ih =>
    intro V hV hs
    obtain ⟨a₀, a₁, a₂, δ, ε, hstep⟩ := exists_sde_reduction_step hV (by omega)
    rw [hs, Nat.add_sub_cancel] at hstep
    set G := stepGateUnitary a₀ a₁ a₂ δ ε
    have hG_mem : G ∈ cliffordRGroup := stepGateUnitary_mem_cliffordRGroup a₀ a₁ a₂ δ ε
    have hGV_loc : G * V ∈ unitaryEisensteinLoc :=
      mul_mem (cliffordRGroup_le_unitaryEisensteinLoc hG_mem) hV
    have hGV_mem : G * V ∈ cliffordRGroup := ih (G * V) hGV_loc hstep
    have hV_eq : V = G⁻¹ * (G * V) := by simp
    rw [hV_eq]
    exact mul_mem (inv_mem hG_mem) hGV_mem

/-- A single exact-synthesis normal-form step `(a₀, a₁, a₂, δ, ε)` (`main.tex:572, 596`). -/
@[ext]
structure NormalFormStep where
  /-- Phase exponent on `|0⟩` (`a₀ ∈ {0, 1, 2}`). -/
  a0 : Fin 3
  /-- Phase exponent on `|1⟩` (`a₁ ∈ {0, 1, 2}`). -/
  a1 : Fin 3
  /-- Phase exponent on `|2⟩` (`a₂ ∈ {0, 1, 2}`). -/
  a2 : Fin 3
  /-- Cyclic shift exponent `δ ∈ {0, 1, 2}`. -/
  delta : Fin 3
  /-- Metaplectic `R`-gate exponent `ε ∈ {0, 1}`. -/
  eps : Fin 2
deriving DecidableEq

/-- The unitary inverse step `X^{-δ} R^{-ε} D(a₀,a₁,a₂)⁻¹ Hᴴ` appended in Algorithm 3
(`main.tex:603`, using the exact inverse `Hᴴ`). -/
noncomputable def NormalFormStep.invGate (st : NormalFormStep) :
    Matrix.unitaryGroup (Fin 3) ℂ :=
  (stepGateUnitary st.a0 st.a1 st.a2 st.delta st.eps)⁻¹

/-- **Exact Synthesis Decomposition Theorem (Algorithm 3, `main.tex:572, 581-617`)**: every
`U ∈ U(3, ℛ_{3,χ})` decomposes into a list of `sde(U)` normal-form inverse steps times a
zero-`sde` remainder `U₀ ∈ T_D`, with at most `sde(U)` `R`-gates in the reduction steps. -/
theorem exact_synthesis_decomposition {U : Matrix.unitaryGroup (Fin 3) ℂ}
    (hU : U ∈ unitaryEisensteinLoc) :
    ∃ (steps : List NormalFormStep) (U₀ : Matrix.unitaryGroup (Fin 3) ℂ),
      U₀ ∈ unitaryEisensteinLoc ∧
      matSde U₀.1 = 0 ∧
      steps.length = matSde U.1 ∧
      (steps.map (fun st ↦ st.eps.val)).sum ≤ matSde U.1 ∧
      U = (steps.map NormalFormStep.invGate).prod * U₀ := by
  suffices ∀ n : ℕ, ∀ V : Matrix.unitaryGroup (Fin 3) ℂ,
      V ∈ unitaryEisensteinLoc → matSde V.1 = n →
      ∃ (steps : List NormalFormStep) (U₀ : Matrix.unitaryGroup (Fin 3) ℂ),
        U₀ ∈ unitaryEisensteinLoc ∧
        matSde U₀.1 = 0 ∧
        steps.length = n ∧
        (steps.map (fun st ↦ st.eps.val)).sum ≤ n ∧
        V = (steps.map NormalFormStep.invGate).prod * U₀ from
    this (matSde U.1) U hU rfl
  intro n
  induction n with
  | zero =>
    intro V hV h0
    exact ⟨[], V, hV, h0, rfl, Nat.zero_le 0, by simp⟩
  | succ n ih =>
    intro V hV hs
    obtain ⟨a₀, a₁, a₂, δ, ε, hstep⟩ := exists_sde_reduction_step hV (by omega)
    rw [hs, Nat.add_sub_cancel] at hstep
    let st : NormalFormStep := ⟨a₀, a₁, a₂, δ, ε⟩
    set G := stepGateUnitary a₀ a₁ a₂ δ ε
    have hGV_loc : G * V ∈ unitaryEisensteinLoc :=
      mul_mem (cliffordRGroup_le_unitaryEisensteinLoc
        (stepGateUnitary_mem_cliffordRGroup _ _ _ _ _)) hV
    obtain ⟨steps, U₀, hU₀_loc, hU₀_sde, hlen, hrcount, hprod⟩ := ih (G * V) hGV_loc hstep
    refine ⟨st :: steps, U₀, hU₀_loc, hU₀_sde, by simp [hlen], ?_, ?_⟩
    · simp only [List.map_cons, List.sum_cons]
      have hε : st.eps.val ≤ 1 := by omega
      omega
    · simp only [List.map_cons, List.prod_cons, NormalFormStep.invGate, st, mul_assoc]
      rw [← hprod]
      simp [G]

/-- Normal-form geometric sum identity `323 * ∑_{i=0}^f (3⁴ 2²)ⁱ = 324^(f+1) - 1`
(`main.tex:575`). -/
theorem normal_form_count_paper_sum (f : ℕ) :
    323 * ∑ i ∈ Finset.range (f + 1), (3 ^ 4 * 2 ^ 2 : ℕ) ^ i = 324 ^ (f + 1) - 1 := by
  have hbase : 3 ^ 4 * 2 ^ 2 = 324 := by norm_num
  rw [hbase]
  induction f with
  | zero => norm_num
  | succ f ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    have hpos : 1 ≤ 324 ^ (f + 1) := Nat.one_le_pow _ _ (by norm_num)
    zify [hpos, Nat.one_le_pow (f + 2) 324 (by norm_num)]
    ring

/-- Exact cardinality of one normal-form step `(a₀, a₁, a₂, δ, ε) ∈ (Fin 3)⁴ × Fin 2` is
`3⁴ · 2 = 162` (`main.tex:572-575`). -/
theorem normal_form_step_card :
    Fintype.card (Fin 3 × Fin 3 × Fin 3 × Fin 3 × Fin 2) = 162 := by
  simp

/-- Geometric sum identity for the `162`-branching normal form tree (`main.tex:572-575`). -/
theorem normal_form_count_exact_sum (f : ℕ) :
    161 * ∑ i ∈ Finset.range (f + 1), (162 : ℕ) ^ i = 162 ^ (f + 1) - 1 := by
  induction f with
  | zero => norm_num
  | succ f ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    have hpos : 1 ≤ 162 ^ (f + 1) := Nat.one_le_pow _ _ (by norm_num)
    zify [hpos, Nat.one_le_pow (f + 2) 162 (by norm_num)]
    ring

/-! ### 5. Householder Reflection `sde ≤ 2f` Bound (`main.tex:497`) -/

/-- A unit Eisenstein vector `v = (v₁, v₂, v₃) / χ^f` has complex `ℓ²`-norm equal to `1`. -/
theorem eisensteinVecToComplex_unit {f : ℕ} {v₁ v₂ v₃ : EisensteinInt}
    (hv : IsUnitEisensteinVec f v₁ v₂ v₃) :
    ∑ i : Fin 3, star (eisensteinVecToComplex f v₁ v₂ v₃ i) *
      eisensteinVecToComplex f v₁ v₂ v₃ i = 1 := by
  rw [Fin.sum_univ_three]
  simp only [eisensteinVecToComplex_zero, eisensteinVecToComplex_one, eisensteinVecToComplex_two,
    star_div₀, star_pow, star_chiC]
  have hterm : ∀ x : EisensteinInt,
      star (eisToComplex x) / (-chiC) ^ f * (eisToComplex x / chiC ^ f) =
        ((x.norm : ℤ) : ℂ) / ((3 : ℂ) ^ f) := by
    intro x
    have hden : (-chiC) ^ f * chiC ^ f = (3 : ℂ) ^ f := by
      rw [← mul_pow]
      have h1 : -chiC * chiC = 3 := by
        calc -chiC * chiC = -(chiC ^ 2) := by ring
          _ = 3 := by rw [chiC_sq]; ring
      rw [h1]
    have hnum : star (eisToComplex x) * eisToComplex x = ((x.norm : ℤ) : ℂ) := by
      rw [mul_comm, Complex.star_def, Complex.mul_conj, normSq_eisToComplex]
      norm_cast
    rw [div_mul_div_comm, hnum, hden]
  rw [hterm v₁, hterm v₂, hterm v₃, ← add_div, ← add_div]
  have hsum : ((v₁.norm : ℤ) : ℂ) + ((v₂.norm : ℤ) : ℂ) + ((v₃.norm : ℤ) : ℂ) = (3 : ℂ) ^ f := by
    have hv' := (isUnitEisensteinVec_iff f v₁ v₂ v₃).mp hv
    have h := congrArg (fun z : ℤ ↦ (z : ℂ)) hv'
    push_cast at h
    exact h
  rw [hsum, div_self (pow_ne_zero f (by norm_num))]

/-- For any unit vector `v : Fin 3 → ℂ`, `householderMatrix v` is Hermitian and involutive, hence
unitary (`main.tex:429`). -/
theorem householderMatrix_mem_unitaryGroup {v : Fin 3 → ℂ}
    (hv : ∑ i : Fin 3, star (v i) * v i = 1) :
    householderMatrix v ∈ Matrix.unitaryGroup (Fin 3) ℂ := by
  have hH : (householderMatrix v)ᴴ = householderMatrix v := by
    ext i j
    simp [Matrix.conjTranspose_apply, householderMatrix_apply, mul_comm, mul_assoc, eq_comm]
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, hH]
  ext i j
  rw [Matrix.mul_apply]
  simp only [householderMatrix_apply, Matrix.one_apply]
  have hsum : ∑ k : Fin 3, ((if i = k then (1 : ℂ) else 0) - 2 * v i * star (v k)) *
      ((if k = j then (1 : ℂ) else 0) - 2 * v k * star (v j)) =
      (if i = j then 1 else 0) - 4 * v i * star (v j) +
        4 * v i * star (v j) * (∑ k : Fin 3, star (v k) * v k) := by
    have hexp : ∀ k : Fin 3,
        ((if i = k then (1 : ℂ) else 0) - 2 * v i * star (v k)) *
        ((if k = j then (1 : ℂ) else 0) - 2 * v k * star (v j)) =
        (if i = k then if k = j then 1 else 0 else 0) -
        (if i = k then 2 * v k * star (v j) else 0) -
        (if k = j then 2 * v i * star (v k) else 0) +
        4 * v i * star (v j) * (star (v k) * v k) := by
      intro k; split_ifs <;> ring
    simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have s1 : ∑ k : Fin 3, (if i = k then if k = j then (1 : ℂ) else 0 else 0) =
        if i = j then 1 else 0 := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro k _ hk; simp [Ne.symm hk]
      · intro h; exact absurd (Finset.mem_univ i) h
    have s2 : ∑ k : Fin 3, (if i = k then 2 * v k * star (v j) else 0) =
        2 * v i * star (v j) := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro k _ hk; simp [Ne.symm hk]
      · intro h; exact absurd (Finset.mem_univ i) h
    have s3 : ∑ k : Fin 3, (if k = j then 2 * v i * star (v k) else 0) =
        2 * v i * star (v j) := by
      rw [Finset.sum_eq_single j]
      · simp
      · intro k _ hk; simp [hk]
      · intro h; exact absurd (Finset.mem_univ j) h
    rw [s1, s2, s3]
    ring
  rw [hsum, hv]
  ring

/-- **Householder `sde ≤ 2f` Bound (`main.tex:497`)**: for any unit Eisenstein vector
`v = (v₁, v₂, v₃) / χ^f`, both `R_v` and `V = X_{(0,1)} R_v` lie in `U(3, ℛ_{3,χ}) = (C + R)₃`
and satisfy `sde(V) ≤ 2f` (so Algorithm 3 synthesizes `V` using at most `2f` reduction steps). -/
theorem householder_mem_unitaryEisensteinLoc_and_sde_le {f : ℕ} {v₁ v₂ v₃ : EisensteinInt}
    (hv : IsUnitEisensteinVec f v₁ v₂ v₃) :
    let v := eisensteinVecToComplex f v₁ v₂ v₃
    let V : Matrix.unitaryGroup (Fin 3) ℂ :=
      qutritX01Unitary * ⟨householderMatrix v,
        householderMatrix_mem_unitaryGroup (eisensteinVecToComplex_unit hv)⟩
    V ∈ unitaryEisensteinLoc ∧ V ∈ cliffordRGroup ∧ matSde V.1 ≤ 2 * f := by
  intro v V
  have hv_loc : ∀ i : Fin 3, IsInEisensteinLoc (v i) := by
    intro i; fin_cases i
    · simpa [v] using isInEisensteinLoc_div_chiC_pow v₁ f
    · simpa [v] using isInEisensteinLoc_div_chiC_pow v₂ f
    · simpa [v] using isInEisensteinLoc_div_chiC_pow v₃ f
  have hv_sde : ∀ i : Fin 3, sde (v i) ≤ f := by
    intro i; fin_cases i
    · simpa [v] using sde_div_chiC_pow_le v₁ f
    · simpa [v] using sde_div_chiC_pow_le v₂ f
    · simpa [v] using sde_div_chiC_pow_le v₃ f
  have h2_loc : IsInEisensteinLoc (2 : ℂ) := by
    have h2 : (2 : ℂ) = 1 + 1 := by norm_num
    rw [h2]; exact isInEisensteinLoc_add isInEisensteinLoc_one isInEisensteinLoc_one
  have hRv_loc : (⟨householderMatrix v,
      householderMatrix_mem_unitaryGroup (eisensteinVecToComplex_unit hv)⟩ :
      Matrix.unitaryGroup (Fin 3) ℂ) ∈ unitaryEisensteinLoc := by
    rw [mem_unitaryEisensteinLoc_iff]
    intro i j
    change IsInEisensteinLoc (householderMatrix v i j)
    rw [householderMatrix_apply]
    refine isInEisensteinLoc_sub ?_
      (isInEisensteinLoc_mul (isInEisensteinLoc_mul h2_loc (hv_loc i))
        (isInEisensteinLoc_star (hv_loc j)))
    split_ifs
    · exact isInEisensteinLoc_one
    · exact isInEisensteinLoc_zero
  have hV_loc : V ∈ unitaryEisensteinLoc :=
    mul_mem (cliffordRGroup_le_unitaryEisensteinLoc qutritX01Unitary_mem_cliffordRGroup) hRv_loc
  have hV_cliff : V ∈ cliffordRGroup := by
    rw [cliffordRGroup_eq_unitaryEisensteinLoc]; exact hV_loc
  have hRv_sde : ∀ i j : Fin 3, sde (householderMatrix v i j) ≤ 2 * f := by
    intro i j
    rw [householderMatrix_apply, sub_eq_add_neg]
    have hterm_loc : IsInEisensteinLoc (2 * v i * star (v j)) :=
      isInEisensteinLoc_mul (isInEisensteinLoc_mul h2_loc (hv_loc i))
        (isInEisensteinLoc_star (hv_loc j))
    have hneg_sde : sde (-(2 * v i * star (v j))) ≤ 2 * f := by
      have hm2_eq : eisToComplex (-2 : EisensteinInt) = (-2 : ℂ) := by
        rw [map_neg, map_ofNat]
      have hm2_loc : IsInEisensteinLoc (-2 : ℂ) :=
        hm2_eq ▸ isInEisensteinLoc_eisToComplex (-2 : EisensteinInt)
      have hm2_sde : sde (-2 : ℂ) = 0 :=
        hm2_eq ▸ sde_eisToComplex (-2 : EisensteinInt)
      have heq : -(2 * v i * star (v j)) = (-2 : ℂ) * (v i * star (v j)) := by ring
      rw [heq]
      calc sde ((-2 : ℂ) * (v i * star (v j)))
          ≤ sde (-2 : ℂ) + sde (v i * star (v j)) :=
            sde_mul_le_add hm2_loc
              (isInEisensteinLoc_mul (hv_loc i) (isInEisensteinLoc_star (hv_loc j)))
        _ = sde (v i * star (v j)) := by rw [hm2_sde, zero_add]
        _ ≤ sde (v i) + sde (star (v j)) :=
            sde_mul_le_add (hv_loc i) (isInEisensteinLoc_star (hv_loc j))
        _ = sde (v i) + sde (v j) := by rw [sde_star (hv_loc j)]
        _ ≤ f + f := Nat.add_le_add (hv_sde i) (hv_sde j)
        _ = 2 * f := by omega
    have hdiag_loc : IsInEisensteinLoc (if i = j then (1 : ℂ) else 0) := by
      split_ifs <;> simp
    have hdiag_sde : sde (if i = j then (1 : ℂ) else 0) = 0 := by
      split_ifs <;> simp
    calc sde ((if i = j then (1 : ℂ) else 0) + -(2 * v i * star (v j)))
        ≤ max (sde (if i = j then (1 : ℂ) else 0)) (sde (-(2 * v i * star (v j)))) :=
          sde_add_le_max hdiag_loc (isInEisensteinLoc_neg hterm_loc)
      _ ≤ 2 * f := by rw [hdiag_sde]; exact max_le (Nat.zero_le _) hneg_sde
  have hV_sde : matSde V.1 ≤ 2 * f := by
    rw [matSde_eq]
    simp only [V, Submonoid.coe_mul, qutritX01Unitary_coe, Matrix.mul_apply, Fin.sum_univ_three]
    simp only [qutritX01_apply, Fin.reduceEq, and_false, false_and, and_self, or_false,
      ↓reduceIte, zero_mul, one_mul, zero_add, add_zero]
    exact hRv_sde 1 0
  exact ⟨hV_loc, hV_cliff, hV_sde⟩

end Papers.arxiv_2503_20203
