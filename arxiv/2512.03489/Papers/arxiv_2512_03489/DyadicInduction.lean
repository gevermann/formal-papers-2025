module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4
formalization) from: Gan Yao, "Optimal Hypercontractivity and Log--Sobolev
inequalities on Cyclic Groups \mathbb{Z}_{m\cdot 2^k}", arXiv:2512.03489 (v1),
https://arxiv.org/abs/2512.03489. Original paper copyright (c) 2025 Gan Yao,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import Papers.arxiv_2512_03489.BaseCaseFour
public import Papers.arxiv_2512_03489.BaseCaseSix
public import Papers.arxiv_2512_03489.DirichletComparison

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Dyadic Induction for Cyclic Log–Sobolev Inequalities

This module formalizes the dyadic $n \mapsto 2n$ Log–Sobolev induction machinery in Section 4 of
Gan Yao, *Optimal Hypercontractivity and Log--Sobolev inequalities on Cyclic Groups
$\mathbb{Z}_{m\cdot 2^k}$* (`arXiv:2512.03489v1`), inside `namespace Papers.«arxiv-2512.03489»`
under standard Lean axioms:

1. **Two-point and `n = 2` Log–Sobolev inequalities**:
   `two_point_lsi`, `dirichletMatrixReal_wordLength_two_dotProduct`, `vecEntropy_le_wordLength_two`,
   `lsi_wordLength_two`, and `lsi_wordLength_two_real`.
2. **Entropy slicing and general `n` to `2n` LSI transfer**:
   `vecEntropy_two_mul_eq`, `vecEntropy_two_mul_le_of_lsi`, and
   `vecEntropy_two_mul_le_of_lsi_hermitian`.
3. **Odd-base auxiliary weights and dyadic tower (`Odd n₀`, `3 ≤ n₀`)**:
   `oddInducedGamma`, `oddInducedGamma_le_wordLength`,
   `hasGammaPairCond_wordLength_oddInducedGamma`,
   `hasQuadComparisonIneq_wordLength_oddInducedGamma`, `hasGammaPairCond_oddInducedGamma`,
   `hasQuadComparisonIneq_oddInducedGamma`, `vecEntropy_le_wordLength_odd_mul_two_pow`,
   `lsi_wordLength_odd_mul_two_pow`, and `lsi_wordLength_odd_mul_two_pow_real`.
4. **Even-base auxiliary weights and compatibility (`n = 3 · 2^m` and `n = 2^m`)**:
   `evenInducedGamma`, `evenInducedGamma_le_wordLength`, `phi6_le_evenInducedGamma_six`,
   `hasGammaPairCond_evenInducedGamma`, `hasQuadComparisonIneq_evenInducedGamma`,
   `hasGammaPairCond_phi4_evenInducedGamma_eight`,
   `hasQuadComparisonIneq_phi4_evenInducedGamma_eight`, and
   `vecEntropy_le_evenInducedGamma_mul_two_pow`.
5. **Incompatibility of unmodified word-length pairs**:
   `not_hasQuadComparisonIneq_wordLength_four_eight` and
   `not_hasQuadComparisonIneq_wordLength_six_twelve`.

## Source correspondence

- `LSI_on_a_tower_of_Z_n.tex` (`arXiv:2512.03489v1`), Section 4,
  lines 921–1059:
  - `\eqref{Ineq: 2-LSI}`: `two_point_lsi`, `vecEntropy_le_wordLength_two`, `lsi_wordLength_two`,
    `lsi_wordLength_two_real`.
  - `\label{Thm: induction from n-LSI to 2n-LSI}` and
    `\eqref{Eqn: induction from n-LSI to 2n-LSI}`: `vecEntropy_two_mul_eq`,
    `vecEntropy_two_mul_le_of_lsi`, `vecEntropy_two_mul_le_of_lsi_hermitian`,
    `vecEntropy_le_wordLength_odd_mul_two_pow`, `lsi_wordLength_odd_mul_two_pow`,
    `lsi_wordLength_odd_mul_two_pow_real`.
  - `\eqref{Eqn: definition of induced gamma_n for odd base case}` and
    `\eqref{Ineq: quadratic for odd n}`: `oddInducedGamma`,
    `hasGammaPairCond_wordLength_oddInducedGamma`,
    `hasQuadComparisonIneq_wordLength_oddInducedGamma`, `hasGammaPairCond_oddInducedGamma`,
    `hasQuadComparisonIneq_oddInducedGamma`.
  - `\eqref{Eqn: defination of induced gamma_n}`: `evenInducedGamma`,
    `phi6_le_evenInducedGamma_six`, `hasGammaPairCond_evenInducedGamma`,
    `hasQuadComparisonIneq_evenInducedGamma`, `hasGammaPairCond_phi4_evenInducedGamma_eight`,
    `hasQuadComparisonIneq_phi4_evenInducedGamma_eight`,
    `vecEntropy_le_evenInducedGamma_mul_two_pow`.
  - Section 4 closing remark (lines 1056–1058):
    `not_hasQuadComparisonIneq_wordLength_four_eight`,
    `not_hasQuadComparisonIneq_wordLength_six_twelve`.
-/

public section

open scoped BigOperators ComplexConjugate Matrix ZMod

namespace Papers.arxiv_2512_03489

/-! ### 1. Classical two-point LSI and the `n = 2` cyclic LSI -/

section TwoPointLSI

private noncomputable def twoPointAuxG (t : ℝ) : ℝ :=
  2 * (1 + t) ^ 2 * Real.log (1 + t) + 2 * (1 - t) ^ 2 * Real.log (1 - t) -
    2 * (1 + t ^ 2) * Real.log (1 + t ^ 2) - 4 * t ^ 2

private noncomputable def twoPointAuxG1 (t : ℝ) : ℝ :=
  4 * (1 + t) * Real.log (1 + t) - 4 * (1 - t) * Real.log (1 - t) -
    4 * t * Real.log (1 + t ^ 2) - 8 * t

private noncomputable def twoPointAuxG2 (t : ℝ) : ℝ :=
  4 * (Real.log (1 + t) + Real.log (1 - t) - Real.log (1 + t ^ 2)) -
    8 * t ^ 2 / (1 + t ^ 2)

private lemma hasDerivAt_twoPointAuxG1 {t : ℝ} (ht : t ∈ Set.Ioo (-1 : ℝ) 1) :
    HasDerivAt twoPointAuxG1 (twoPointAuxG2 t) t := by
  have hp : 0 < 1 + t := by linarith [ht.1]
  have hm : 0 < 1 - t := by linarith [ht.2]
  have hsq : 0 < 1 + t ^ 2 := by positivity
  have hd1 : HasDerivAt (fun u : ℝ ↦ 1 + u) 1 t := by
    simpa using (hasDerivAt_id t).const_add 1
  have hd2 : HasDerivAt (fun u : ℝ ↦ 1 - u) (-1) t := by
    simpa [sub_eq_add_neg] using (hasDerivAt_id t).neg.const_add 1
  have hd3 : HasDerivAt (fun u : ℝ ↦ 1 + u ^ 2) (2 * t) t := by
    simpa using ((hasDerivAt_id t).pow 2).const_add 1
  have hall := (((hd1.const_mul 4).mul (hd1.log hp.ne')).sub
    ((hd2.const_mul 4).mul (hd2.log hm.ne'))).sub
    (((hasDerivAt_id t).const_mul 4).mul (hd3.log hsq.ne')) |>.sub
    ((hasDerivAt_id t).const_mul 8)
  refine hall.congr_deriv ?_
  dsimp [twoPointAuxG2]; field_simp [hp.ne', hm.ne', hsq.ne']; ring

private lemma hasDerivAt_twoPointAuxG {t : ℝ} (ht : t ∈ Set.Ioo (-1 : ℝ) 1) :
    HasDerivAt twoPointAuxG (twoPointAuxG1 t) t := by
  have hp : 0 < 1 + t := by linarith [ht.1]
  have hm : 0 < 1 - t := by linarith [ht.2]
  have hsq : 0 < 1 + t ^ 2 := by positivity
  have hd1 : HasDerivAt (fun u : ℝ ↦ 1 + u) 1 t := by
    simpa using (hasDerivAt_id t).const_add 1
  have hd2 : HasDerivAt (fun u : ℝ ↦ 1 - u) (-1) t := by
    simpa [sub_eq_add_neg] using (hasDerivAt_id t).neg.const_add 1
  have hd3 : HasDerivAt (fun u : ℝ ↦ 1 + u ^ 2) (2 * t) t := by
    simpa using ((hasDerivAt_id t).pow 2).const_add 1
  have hall := ((((hd1.pow 2).const_mul 2).mul (hd1.log hp.ne')).add
    (((hd2.pow 2).const_mul 2).mul (hd2.log hm.ne'))).sub
    ((hd3.const_mul 2).mul (hd3.log hsq.ne')) |>.sub
    (((hasDerivAt_id t).pow 2).const_mul 4)
  refine hall.congr_deriv ?_
  dsimp [twoPointAuxG1]; field_simp [hp.ne', hm.ne', hsq.ne']; ring

private lemma twoPointAuxG2_neg {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    twoPointAuxG2 t < 0 := by
  have hp : 0 < 1 + t := by linarith [ht.1]
  have hm : 0 < 1 - t := by linarith [ht.2]
  have hlog_prod : Real.log (1 + t) + Real.log (1 - t) ≤ 0 := by
    rw [← Real.log_mul hp.ne' hm.ne']
    exact Real.log_nonpos (mul_pos hp hm).le (by nlinarith [sq_nonneg t])
  have hlog_sq : 0 ≤ Real.log (1 + t ^ 2) := Real.log_nonneg (by nlinarith [sq_nonneg t])
  have hdiv_pos : 0 < 8 * t ^ 2 / (1 + t ^ 2) :=
    div_pos (mul_pos (by norm_num) (sq_pos_of_pos ht.1)) (by positivity)
  dsimp [twoPointAuxG2]; linarith

private lemma twoPointAuxG_nonpos {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    twoPointAuxG t ≤ 0 := by
  have hmem_sub : ∀ u ∈ Set.Ico (0 : ℝ) 1, u ∈ Set.Ioo (-1 : ℝ) 1 :=
    fun u hu ↦ ⟨by linarith [hu.1], hu.2⟩
  have hanti1 : StrictAntiOn twoPointAuxG1 (Set.Ico 0 1) :=
    strictAntiOn_of_hasDerivWithinAt_neg (convex_Ico 0 1)
      (fun u hu ↦ (hasDerivAt_twoPointAuxG1 (hmem_sub u hu)).continuousAt.continuousWithinAt)
      (fun u hu ↦ by
        rw [interior_Ico] at hu
        exact (hasDerivAt_twoPointAuxG1 ⟨by linarith [hu.1], hu.2⟩).hasDerivWithinAt)
      (fun u hu ↦ by rw [interior_Ico] at hu; exact twoPointAuxG2_neg hu)
  have hg1_zero : twoPointAuxG1 0 = 0 := by simp [twoPointAuxG1]
  have hanti0 : StrictAntiOn twoPointAuxG (Set.Ico 0 1) :=
    strictAntiOn_of_hasDerivWithinAt_neg (convex_Ico 0 1)
      (fun u hu ↦ (hasDerivAt_twoPointAuxG (hmem_sub u hu)).continuousAt.continuousWithinAt)
      (fun u hu ↦ by
        rw [interior_Ico] at hu
        exact (hasDerivAt_twoPointAuxG ⟨by linarith [hu.1], hu.2⟩).hasDerivWithinAt)
      (fun u hu ↦ by
        rw [interior_Ico] at hu
        linarith [hanti1 ⟨le_rfl, zero_lt_one⟩ ⟨hu.1.le, hu.2⟩ hu.1, hg1_zero])
  have hg0_zero : twoPointAuxG 0 = 0 := by simp [twoPointAuxG]
  linarith [hanti0 ⟨le_rfl, zero_lt_one⟩ ⟨ht.1.le, ht.2⟩ ht.1, hg0_zero]

private lemma two_point_lsi_of_pos_lt {x y : ℝ} (hy : 0 < y) (hyx : y < x) :
    (1 / 4 : ℝ) *
        (x ^ 2 * Real.log (2 * x ^ 2 / (x ^ 2 + y ^ 2)) +
          y ^ 2 * Real.log (2 * y ^ 2 / (x ^ 2 + y ^ 2))) ≤
      ((x - y) / 2) ^ 2 := by
  have hsum : 0 < x + y := by linarith
  let s : ℝ := (x + y) / 2
  let t : ℝ := (x - y) / (x + y)
  have hs : 0 < s := by dsimp [s]; positivity
  have ht0 : 0 < t := div_pos (sub_pos.mpr hyx) hsum
  have ht1 : t < 1 := (div_lt_one hsum).mpr (by linarith)
  have hp : 0 < 1 + t := by linarith
  have hm : 0 < 1 - t := by linarith
  have hsq : 0 < 1 + t ^ 2 := by positivity
  have hx_eq : x = s * (1 + t) := by dsimp [s, t]; field_simp [hsum.ne']; ring
  have hy_eq : y = s * (1 - t) := by dsimp [s, t]; field_simp [hsum.ne']; ring
  have hxy_sq : x ^ 2 + y ^ 2 = 2 * s ^ 2 * (1 + t ^ 2) := by rw [hx_eq, hy_eq]; ring
  have hdiv_x : 2 * x ^ 2 / (x ^ 2 + y ^ 2) = (1 + t) ^ 2 / (1 + t ^ 2) := by
    rw [hxy_sq, hx_eq]; field_simp [hs.ne', hsq.ne']
  have hdiv_y : 2 * y ^ 2 / (x ^ 2 + y ^ 2) = (1 - t) ^ 2 / (1 + t ^ 2) := by
    rw [hxy_sq, hy_eq]; field_simp [hs.ne', hsq.ne']
  have hlog_x : Real.log ((1 + t) ^ 2 / (1 + t ^ 2)) =
      2 * Real.log (1 + t) - Real.log (1 + t ^ 2) := by
    rw [Real.log_div (pow_ne_zero 2 hp.ne') hsq.ne', Real.log_pow]; norm_num
  have hlog_y : Real.log ((1 - t) ^ 2 / (1 + t ^ 2)) =
      2 * Real.log (1 - t) - Real.log (1 + t ^ 2) := by
    rw [Real.log_div (pow_ne_zero 2 hm.ne') hsq.ne', Real.log_pow]; norm_num
  have hdiff_eq :
      (1 / 4 : ℝ) *
          (x ^ 2 * Real.log (2 * x ^ 2 / (x ^ 2 + y ^ 2)) +
            y ^ 2 * Real.log (2 * y ^ 2 / (x ^ 2 + y ^ 2))) -
        ((x - y) / 2) ^ 2 =
      (s ^ 2 / 4) * twoPointAuxG t := by
    rw [hdiv_x, hdiv_y, hlog_x, hlog_y, hx_eq, hy_eq]; dsimp [twoPointAuxG]; ring
  linarith [mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ s ^ 2 / 4 by positivity)
    (twoPointAuxG_nonpos ⟨ht0, ht1⟩)]

private lemma two_point_lsi_of_le {x y : ℝ} (hy : 0 ≤ y) (hyx : y ≤ x) :
    (1 / 4 : ℝ) *
        (x ^ 2 * Real.log (2 * x ^ 2 / (x ^ 2 + y ^ 2)) +
          y ^ 2 * Real.log (2 * y ^ 2 / (x ^ 2 + y ^ 2))) ≤
      ((x - y) / 2) ^ 2 := by
  rcases eq_or_lt_of_le hyx with rfl | hlt
  · by_cases hy0 : y = 0
    · subst hy0; simp
    · have hy2 : y ^ 2 ≠ 0 := pow_ne_zero 2 hy0
      rw [show 2 * y ^ 2 / (y ^ 2 + y ^ 2) = 1 by field_simp [hy2]; ring, Real.log_one]; norm_num
  · rcases eq_or_lt_of_le hy with rfl | hy_pos
    · have hx2 : x ^ 2 ≠ 0 := pow_ne_zero 2 hlt.ne'
      have hlog2 : Real.log 2 ≤ 1 := by
        linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
      rw [show 2 * x ^ 2 / (x ^ 2 + 0 ^ 2) = 2 by field_simp [hx2]; ring]
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul, add_zero,
        sub_zero]
      nlinarith [sq_nonneg x]
    · exact two_point_lsi_of_pos_lt hy_pos hlt

/-- Classical sharp two-point Log–Sobolev inequality on `ℝ₊²`:
`(1 / 4) (x² log (2 x² / (x² + y²)) + y² log (2 y² / (x² + y²))) ≤ ((x - y) / 2)²`
for all `0 ≤ x` and `0 ≤ y`. -/
theorem two_point_lsi {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (1 / 4 : ℝ) *
        (x ^ 2 * Real.log (2 * x ^ 2 / (x ^ 2 + y ^ 2)) +
          y ^ 2 * Real.log (2 * y ^ 2 / (x ^ 2 + y ^ 2))) ≤
      ((x - y) / 2) ^ 2 := by
  rcases le_total y x with hyx | hxy
  · exact two_point_lsi_of_le hy hyx
  · simpa only [add_comm (y ^ 2) (x ^ 2), add_comm (y ^ 2 * _) (x ^ 2 * _),
      show ((y - x) / 2) ^ 2 = ((x - y) / 2) ^ 2 by ring] using two_point_lsi_of_le hx hxy

private lemma zmod2_sum (f : ZMod 2 → ℝ) : ∑ k : ZMod 2, f k = f 0 + f 1 :=
  Fin.sum_univ_two fun k : ZMod 2 ↦ f k

/-- Explicit formula for the real Dirichlet quadratic form of `wordLength 2` on `ZMod 2`. -/
theorem dirichletMatrixReal_wordLength_two_dotProduct (lam : ZMod 2 → ℝ) :
    lam ⬝ᵥ (dirichletMatrixReal (wordLength 2) *ᵥ lam) = ((lam 0 - lam 1) / 2) ^ 2 := by
  have hw1 : wordLength 2 1 = 1 := wordLength_one (by decide)
  have hcos (d : ZMod 2) :
      ((2 : ℕ) : ℝ)⁻¹ ^ 2 * Real.cos (2 * Real.pi * (d.val : ℝ) / (2 : ℕ)) =
        if d = 0 then (1 / 4 : ℝ) else -(1 / 4 : ℝ) := by
    fin_cases d
    · change ((2 : ℕ) : ℝ)⁻¹ ^ 2 * Real.cos (2 * Real.pi * ↑(0 : ZMod 2).val / (2 : ℕ)) =
        if (0 : ZMod 2) = 0 then _ else _
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), ZMod.val_zero]; simp; norm_num
    · change ((2 : ℕ) : ℝ)⁻¹ ^ 2 * Real.cos (2 * Real.pi * ↑(1 : ZMod 2).val / (2 : ℕ)) =
        if (1 : ZMod 2) = 0 then _ else _
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (by decide)),
        show (1 : ZMod 2).val = 1 by decide,
        show (2 * Real.pi * (1 : ℕ) / (2 : ℕ) : ℝ) = Real.pi by push_cast; ring, Real.cos_pi]
      norm_num
  have hentry (j l : ZMod 2) :
      dirichletMatrixReal (wordLength 2) j l = if j = l then (1 / 4 : ℝ) else -(1 / 4 : ℝ) := by
    rw [dirichletMatrixReal_apply, zmod2_sum, wordLength_zero, zero_mul, zero_add, hw1,
      one_mul, one_mul, hcos (j - l)]
    simp only [sub_eq_zero]
  simp only [dotProduct, Matrix.mulVec, zmod2_sum, hentry]
  have h01 : (0 : ZMod 2) ≠ 1 := by decide
  simp only [↓reduceIte, h01, Ne.symm h01]; ring

private lemma sq_mul_log_two_mul_div {u S : ℝ} (hS : 0 < S) :
    u ^ 2 * Real.log (2 * u ^ 2 / S) = u ^ 2 * Real.log (u ^ 2) - u ^ 2 * Real.log (S / 2) := by
  by_cases hu : u = 0
  · subst hu; simp
  · rw [show 2 * u ^ 2 / S = u ^ 2 / (S / 2) by field_simp [hS.ne'],
      Real.log_div (pow_ne_zero 2 hu) (by positivity)]
    ring

/-- Vector-entropy form of the `n = 2` Log–Sobolev inequality for `wordLength 2` with optimal
constant `2`. -/
theorem vecEntropy_le_wordLength_two (lam : ZMod 2 → ℝ) (hlam : ∀ k, 0 ≤ lam k) :
    vecEntropy 2 lam ≤ 2 * (lam ⬝ᵥ (dirichletMatrixReal (wordLength 2) *ᵥ lam)) := by
  rw [dirichletMatrixReal_wordLength_two_dotProduct, vecEntropy_def, zmod2_sum, zmod2_sum]
  simp only [Nat.cast_ofNat]
  rcases eq_or_lt_of_le (show 0 ≤ lam 0 ^ 2 + lam 1 ^ 2 by positivity) with hzero | hpos
  · have hx0 : lam 0 = 0 := by nlinarith [sq_nonneg (lam 0), sq_nonneg (lam 1)]
    have hy0 : lam 1 = 0 := by nlinarith [sq_nonneg (lam 0), sq_nonneg (lam 1)]
    rw [hx0, hy0]; norm_num
  · linarith [sq_mul_log_two_mul_div (u := lam 0) hpos,
      sq_mul_log_two_mul_div (u := lam 1) hpos, two_point_lsi (hlam 0) (hlam 1)]

/-- Cyclic Log–Sobolev inequality on `ZMod 2` for `fourierMultiplier (wordLength 2)` with constant
`2`. -/
theorem lsi_wordLength_two :
    ∀ f : ZMod 2 → ℝ, (∀ x, 0 ≤ f x) →
      (2 : ℝ)⁻¹ * ∑ x, f x ^ 2 * Real.log (f x ^ 2) -
          ((2 : ℝ)⁻¹ * ∑ x, f x ^ 2) * Real.log ((2 : ℝ)⁻¹ * ∑ x, f x ^ 2) ≤
        2 * (∑ x : ZMod 2, (2 : ℝ)⁻¹ * star (f x : ℂ) *
          fourierMultiplier (wordLength 2) (fun y ↦ (f y : ℂ)) x).re := by
  refine (lsi_iff_vecEntropy_le (wordLength 2)).mpr fun lam hlam ↦ ?_
  rw [show (fun k ↦ (lam k : ℂ)) = Complex.ofReal ∘ lam from rfl,
    dotProduct_dirichletMatrixReal_eq]
  exact vecEntropy_le_wordLength_two lam hlam

/-- Real `ProbabilityTheory.l2Inner` form of the `n = 2` Log–Sobolev inequality for
`wordLength 2`. -/
theorem lsi_wordLength_two_real :
    ∀ f : ZMod 2 → ℝ, (∀ x, 0 ≤ f x) →
      (2 : ℝ)⁻¹ * ∑ x, f x ^ 2 * Real.log (f x ^ 2) -
          ((2 : ℝ)⁻¹ * ∑ x, f x ^ 2) * Real.log ((2 : ℝ)⁻¹ * ∑ x, f x ^ 2) ≤
        2 * ProbabilityTheory.l2Inner (fun _ : ZMod 2 ↦ (2 : ℝ)⁻¹) f
          (fun x ↦ (fourierMultiplier (wordLength 2) (fun y ↦ (f y : ℂ)) x).re) :=
  (lsi_iff_vecEntropy_le_real (wordLength 2)).mpr vecEntropy_le_wordLength_two

end TwoPointLSI

/-! ### 2. Entropy slicing and the general `n` to `2n` LSI induction step -/

section EntropySlicingAndStep

private lemma comp_interleaveVec (n : ℕ) (g : ℝ → ℝ) (a b : ZMod n → ℝ) :
    (fun m ↦ g (interleaveVec n a b m)) = interleaveVec n (fun j ↦ g (a j)) (fun j ↦ g (b j)) := by
  ext m; simp only [interleaveVec_apply]; split_ifs <;> rfl

private lemma nonneg_mul_log_two_mul_div {u S : ℝ} {n : ℕ} [NeZero n] (hu : 0 ≤ u) (hS : 0 < S) :
    u * Real.log (2 * u / S) = u * Real.log (u / n) - u * Real.log (S / (2 * (n : ℝ))) := by
  rcases eq_or_lt_of_le hu with rfl | hu_pos
  · simp
  · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
    rw [show 2 * u / S = (u / (n : ℝ)) / (S / (2 * (n : ℝ))) by field_simp [hS.ne', hn_pos.ne'],
      Real.log_div (by positivity) (by positivity)]
    ring

/-- Even/odd slicing decomposition of the `2n`-entropy functional `vecEntropy (2 * n) lam` into
the half-sum of the `n`-entropies of `evenSlice n lam` and `oddSlice n lam` plus a two-point
entropy term on their squared `ℓ₂`-norms. -/
theorem vecEntropy_two_mul_eq (n : ℕ) [NeZero n] (lam : ZMod (2 * n) → ℝ) :
    vecEntropy (2 * n) lam =
      (1 / 2 : ℝ) * vecEntropy n (evenSlice n lam) +
        (1 / 2 : ℝ) * vecEntropy n (oddSlice n lam) +
        (2 * (n : ℝ))⁻¹ *
          ((∑ j : ZMod n, evenSlice n lam j ^ 2) *
              Real.log (2 * (∑ j : ZMod n, evenSlice n lam j ^ 2) /
                ((∑ j : ZMod n, evenSlice n lam j ^ 2) + ∑ j : ZMod n, oddSlice n lam j ^ 2)) +
            (∑ j : ZMod n, oddSlice n lam j ^ 2) *
              Real.log (2 * (∑ j : ZMod n, oddSlice n lam j ^ 2) /
                ((∑ j : ZMod n, evenSlice n lam j ^ 2) + ∑ j : ZMod n, oddSlice n lam j ^ 2))) := by
  let a := evenSlice n lam
  let b := oddSlice n lam
  let SA := ∑ j : ZMod n, a j ^ 2
  let SB := ∑ j : ZMod n, b j ^ 2
  have hlam_eq : lam = interleaveVec n a b := (interleaveVec_evenSlice_oddSlice n lam).symm
  have hsum_sq : ∑ m : ZMod (2 * n), lam m ^ 2 = SA + SB := by
    conv_lhs => rw [hlam_eq]
    exact sum_sq_interleaveVec n a b
  have hsum_ent :
      ∑ m : ZMod (2 * n), lam m ^ 2 * Real.log (lam m ^ 2) =
        (∑ j : ZMod n, a j ^ 2 * Real.log (a j ^ 2)) +
          ∑ j : ZMod n, b j ^ 2 * Real.log (b j ^ 2) := by
    conv_lhs => rw [hlam_eq]
    rw [comp_interleaveVec n (fun t ↦ t ^ 2 * Real.log (t ^ 2)) a b, sum_interleaveVec]
  have hSA_nn : 0 ≤ SA := Finset.sum_nonneg fun j _ ↦ sq_nonneg (a j)
  have hSB_nn : 0 ≤ SB := Finset.sum_nonneg fun j _ ↦ sq_nonneg (b j)
  change vecEntropy (2 * n) lam =
    (1 / 2 : ℝ) * vecEntropy n a + (1 / 2 : ℝ) * vecEntropy n b +
      (2 * (n : ℝ))⁻¹ *
        (SA * Real.log (2 * SA / (SA + SB)) + SB * Real.log (2 * SB / (SA + SB)))
  rw [vecEntropy_def (2 * n) lam, vecEntropy_def n a, vecEntropy_def n b, hsum_sq, hsum_ent]
  push_cast
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  rcases eq_or_lt_of_le (add_nonneg hSA_nn hSB_nn) with hS0 | hS_pos
  · have hSA0 : SA = 0 := by linarith
    have hSB0 : SB = 0 := by linarith
    dsimp only [SA, SB] at hSA0 hSB0 ⊢
    rw [hSA0, hSB0]
    simp only [zero_div, Real.log_zero, mul_zero, sub_zero, add_zero]
    field_simp [hn0]
  · rw [nonneg_mul_log_two_mul_div (n := n) hSA_nn hS_pos,
      nonneg_mul_log_two_mul_div (n := n) hSB_nn hS_pos]
    field_simp [hn0]; ring

/-- General `n ↦ 2n` Log–Sobolev induction theorem (real `dirichletMatrixReal` form): for `3 ≤ n`
and a compatible weight pair `(γn, γ2n)` satisfying `HasGammaPairCond` and `HasQuadComparisonIneq`,
the `n`-LSI with constant `2` implies the `2n`-LSI with constant `2`. -/
theorem vecEntropy_two_mul_le_of_lsi {n : ℕ} [NeZero n] (hn : 3 ≤ n)
    {γn : ZMod n → ℝ} {γ2n : ZMod (2 * n) → ℝ}
    (hpair : HasGammaPairCond γn γ2n) (hquad : HasQuadComparisonIneq n γn γ2n)
    (hlsi : ∀ a : ZMod n → ℝ, (∀ j, 0 ≤ a j) →
      vecEntropy n a ≤ 2 * (a ⬝ᵥ (dirichletMatrixReal γn *ᵥ a))) :
    ∀ lam : ZMod (2 * n) → ℝ, (∀ m, 0 ≤ lam m) →
      vecEntropy (2 * n) lam ≤ 2 * (lam ⬝ᵥ (dirichletMatrixReal γ2n *ᵥ lam)) := by
  intro lam hlam
  let a := evenSlice n lam
  let b := oddSlice n lam
  let SA := ∑ j : ZMod n, a j ^ 2
  let SB := ∑ j : ZMod n, b j ^ 2
  have hSA_nn : 0 ≤ SA := Finset.sum_nonneg fun j _ ↦ sq_nonneg (a j)
  have hSB_nn : 0 ≤ SB := Finset.sum_nonneg fun j _ ↦ sq_nonneg (b j)
  have ha_lsi := hlsi a (evenSlice_nonneg hlam)
  have hb_lsi := hlsi b (oddSlice_nonneg hlam)
  have h2pt := two_point_lsi (Real.sqrt_nonneg SA) (Real.sqrt_nonneg SB)
  rw [Real.sq_sqrt hSA_nn, Real.sq_sqrt hSB_nn] at h2pt
  have h2pt_scaled :
      (2 * (n : ℝ))⁻¹ *
          (SA * Real.log (2 * SA / (SA + SB)) + SB * Real.log (2 * SB / (SA + SB))) ≤
        (2 * (n : ℝ))⁻¹ * (Real.sqrt SA - Real.sqrt SB) ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left h2pt (show 0 ≤ 4 * (2 * (n : ℝ))⁻¹ by positivity)
    linarith [show 4 * (2 * (n : ℝ))⁻¹ * (((Real.sqrt SA - Real.sqrt SB) / 2) ^ 2) =
      (2 * (n : ℝ))⁻¹ * (Real.sqrt SA - Real.sqrt SB) ^ 2 by ring]
  have hsplit := vecEntropy_two_mul_eq n lam
  have hcomp := compare_dirichletForm hn hpair hquad hlam
  dsimp only [a, b, SA, SB] at ha_lsi hb_lsi h2pt_scaled
  linarith

/-- Complex Hermitian `dirichletMatrix` form of the general `n ↦ 2n` Log–Sobolev induction
theorem. -/
theorem vecEntropy_two_mul_le_of_lsi_hermitian {n : ℕ} [NeZero n] (hn : 3 ≤ n)
    {γn : ZMod n → ℝ} {γ2n : ZMod (2 * n) → ℝ}
    (hpair : HasGammaPairCond γn γ2n) (hquad : HasQuadComparisonIneq n γn γ2n)
    (hlsi : ∀ a : ZMod n → ℝ, (∀ j, 0 ≤ a j) →
      vecEntropy n a ≤
        2 * (star (Complex.ofReal ∘ a) ⬝ᵥ (dirichletMatrix γn *ᵥ (Complex.ofReal ∘ a))).re) :
    ∀ lam : ZMod (2 * n) → ℝ, (∀ m, 0 ≤ lam m) →
      vecEntropy (2 * n) lam ≤
        2 * (star (Complex.ofReal ∘ lam) ⬝ᵥ
          (dirichletMatrix γ2n *ᵥ (Complex.ofReal ∘ lam))).re := by
  have hlsi_real : ∀ a : ZMod n → ℝ, (∀ j, 0 ≤ a j) →
      vecEntropy n a ≤ 2 * (a ⬝ᵥ (dirichletMatrixReal γn *ᵥ a)) := fun a ha ↦ by
    rw [← dotProduct_dirichletMatrixReal_eq]; exact hlsi a ha
  intro lam hlam
  rw [dotProduct_dirichletMatrixReal_eq]
  exact vecEntropy_two_mul_le_of_lsi hn hpair hquad hlsi_real lam hlam

end EntropySlicingAndStep

/-! ### 3. Auxiliary weights and dyadic LSI tower for odd base `n₀ ≥ 3` -/

section OddBaseTower

private lemma wordLength_natCast_of_two_mul_le {N k : ℕ} [NeZero N] (hk : 2 * k ≤ N) :
    wordLength N (k : ZMod N) = (k : ℝ) := by
  have hN : 0 < N := NeZero.pos N
  rw [wordLength_apply, ZMod.val_natCast_of_lt (by omega), min_eq_left]
  have hle : (2 * k : ℝ) ≤ (N : ℝ) := by exact_mod_cast hk
  linarith

private lemma wordLength_half {n : ℕ} (hn : 2 ≤ n) :
    wordLength n ((n / 2 : ℕ) : ZMod n) = ((n / 2 : ℕ) : ℝ) := by
  have : NeZero n := ⟨by omega⟩
  exact wordLength_natCast_of_two_mul_le (by omega)

private lemma zmod_even_neg_half {n : ℕ} (heven : Even n) :
    -((n / 2 : ℕ) : ZMod n) = ((n / 2 : ℕ) : ZMod n) :=
  neg_eq_of_add_eq_zero_left <| by
    rw [← Nat.cast_add, show n / 2 + n / 2 = n by obtain ⟨d, rfl⟩ := heven; omega,
      ZMod.natCast_self]

private lemma zmod_natCast_ne_of_lt (N a b : ℕ) (ha : a < N) (hb : b < N) (hab : a ≠ b) :
    (a : ZMod N) ≠ (b : ZMod N) := fun h ↦ by
  have hval := congrArg ZMod.val h
  rw [ZMod.val_natCast_of_lt ha, ZMod.val_natCast_of_lt hb] at hval
  exact hab hval

private lemma hasGammaPairCond_of_nyquist_weight {n : ℕ} (hn : 3 ≤ n)
    {γn : ZMod n → ℝ} {γ2n : ZMod (2 * n) → ℝ} {c : ℝ} (hc : 1 ≤ c)
    (hγ2n : ∀ m : ZMod (2 * n),
      γ2n m = if m = (((2 * n) / 2 : ℕ) : ZMod (2 * n)) then c else wordLength (2 * n) m)
    (hγn0 : γn 0 = 0) (hγn_even : ∀ k, γn (-k) = γn k)
    (hγn_low : ∀ k : ℕ, 1 ≤ k → k ≤ (n - 1) / 2 → γn (k : ZMod n) ≤ (k : ℝ)) :
    HasGammaPairCond γn γ2n := by
  have : NeZero n := ⟨by omega⟩
  have hhalf : (2 * n) / 2 = n := by omega
  have h0_ne : (0 : ZMod (2 * n)) ≠ (n : ZMod (2 * n)) := by
    simpa using zmod_natCast_ne_of_lt (2 * n) 0 n (by omega) (by omega) (by omega)
  rw [hasGammaPairCond_iff]
  refine ⟨hγn0, ?_, hγn_even, ?_, ?_, ?_⟩
  · rw [hγ2n, hhalf, ite_eq_right_iff.mpr (fun h ↦ absurd h h0_ne), wordLength_zero]
  · intro m
    rw [hγ2n, hγ2n, wordLength_neg]
    have hcond : (-m = (((2 * n) / 2 : ℕ) : ZMod (2 * n))) ↔
        (m = (((2 * n) / 2 : ℕ) : ZMod (2 * n))) := by
      rw [neg_eq_iff_eq_neg, zmod_even_neg_half (even_two_mul n)]
    simp only [hcond]
  · intro k hk1 hkm
    have hk_ne : (k : ZMod (2 * n)) ≠ (n : ZMod (2 * n)) :=
      zmod_natCast_ne_of_lt (2 * n) k n (by omega) (by omega) (by omega)
    rw [hγ2n, hhalf, ite_eq_right_iff.mpr (fun h ↦ absurd h hk_ne),
      wordLength_natCast_of_two_mul_le (by omega)]
    exact hγn_low k hk1 hkm
  · intro k hkm
    rcases eq_or_lt_of_le (Nat.zero_le k) with rfl | hk_pos
    · rw [Nat.sub_zero, Nat.cast_zero, hγ2n, hhalf, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
        hγ2n, hhalf, ite_eq_right_iff.mpr (fun h ↦ absurd h h0_ne), wordLength_zero]
      linarith
    · have hsub_ne : ((n - k : ℕ) : ZMod (2 * n)) ≠ (n : ZMod (2 * n)) :=
        zmod_natCast_ne_of_lt (2 * n) (n - k) n (by omega) (by omega) (by omega)
      have hk_ne : (k : ZMod (2 * n)) ≠ (n : ZMod (2 * n)) :=
        zmod_natCast_ne_of_lt (2 * n) k n (by omega) (by omega) (by omega)
      rw [hγ2n, hγ2n, hhalf, ite_eq_right_iff.mpr (fun h ↦ absurd h hsub_ne),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hk_ne),
        wordLength_natCast_of_two_mul_le (by omega),
        wordLength_natCast_of_two_mul_le (by omega), Nat.cast_sub (by omega)]
      have hle : (2 * k + 1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 2 * k + 1 ≤ n by omega)
      linarith

private lemma dotProduct_dirichletMatrixReal_mono_local {n : ℕ} [NeZero n]
    {γ₁ γ₂ : ZMod n → ℝ} (hle : ∀ k, γ₁ k ≤ γ₂ k) (lam : ZMod n → ℝ) :
    lam ⬝ᵥ (dirichletMatrixReal γ₁ *ᵥ lam) ≤ lam ⬝ᵥ (dirichletMatrixReal γ₂ *ᵥ lam) := by
  rw [← dotProduct_dirichletMatrixReal_eq, ← dotProduct_dirichletMatrixReal_eq,
    dirichletQuad_eq_dft, dirichletQuad_eq_dft]
  exact mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_right (hle k) (sq_nonneg _))
    (sq_nonneg _)

private lemma vecEntropy_le_congr_nat {n₁ n₂ : ℕ} [NeZero n₁] [NeZero n₂] (h : n₁ = n₂)
    (F : ∀ m : ℕ, ZMod m → ℝ)
    (hlsi : ∀ a : ZMod n₁ → ℝ, (∀ j, 0 ≤ a j) →
      vecEntropy n₁ a ≤ 2 * (a ⬝ᵥ (dirichletMatrixReal (F n₁) *ᵥ a))) :
    ∀ a : ZMod n₂ → ℝ, (∀ j, 0 ≤ a j) →
      vecEntropy n₂ a ≤ 2 * (a ⬝ᵥ (dirichletMatrixReal (F n₂) *ᵥ a)) := by
  subst h; convert hlsi

/-- Auxiliary length weight `γ_n` on `ZMod n` for the odd-base dyadic tower, taking value `1` at
`n / 2` and `wordLength n k` elsewhere. -/
noncomputable def oddInducedGamma (n : ℕ) (k : ZMod n) : ℝ :=
  if k = ((n / 2 : ℕ) : ZMod n) then 1 else wordLength n k

/-- Definitional unfolding of `oddInducedGamma`. -/
lemma oddInducedGamma_def (n : ℕ) (k : ZMod n) :
    oddInducedGamma n k = if k = ((n / 2 : ℕ) : ZMod n) then 1 else wordLength n k := by rfl

/-- Pointwise evaluation formula for `oddInducedGamma`. -/
@[simp, grind =]
lemma oddInducedGamma_apply (n : ℕ) (k : ZMod n) :
    oddInducedGamma n k = if k = ((n / 2 : ℕ) : ZMod n) then 1 else wordLength n k := by rfl

/-- For `2 ≤ n`, `oddInducedGamma n` is bounded above pointwise by `wordLength n`. -/
theorem oddInducedGamma_le_wordLength {n : ℕ} (hn : 2 ≤ n) (k : ZMod n) :
    oddInducedGamma n k ≤ wordLength n k := by
  rw [oddInducedGamma_apply]
  split_ifs with hk
  · subst hk; rw [wordLength_half hn]; exact_mod_cast (show 1 ≤ n / 2 by omega)
  · exact le_rfl

/-- Compatibility condition `HasGammaPairCond` for `(wordLength n₀, oddInducedGamma (2 * n₀))`
when `3 ≤ n₀`. -/
theorem hasGammaPairCond_wordLength_oddInducedGamma {n₀ : ℕ} (hn₀ : 3 ≤ n₀) :
    HasGammaPairCond (wordLength n₀) (oddInducedGamma (2 * n₀)) := by
  have : NeZero n₀ := ⟨by omega⟩
  exact hasGammaPairCond_of_nyquist_weight hn₀ le_rfl (oddInducedGamma_apply (2 * n₀))
    (wordLength_zero n₀) wordLength_neg
    (fun k _ hkm ↦ (wordLength_natCast_of_two_mul_le (by omega)).le)

/-- Low-frequency quadratic comparison inequality `HasQuadComparisonIneq` for
`(wordLength n₀, oddInducedGamma (2 * n₀))` when `Odd n₀`. -/
theorem hasQuadComparisonIneq_wordLength_oddInducedGamma {n₀ : ℕ} (hodd : Odd n₀) :
    HasQuadComparisonIneq n₀ (wordLength n₀) (oddInducedGamma (2 * n₀)) := by
  have hnot_even : ¬ Even n₀ := Nat.not_even_iff_odd.mpr hodd
  rw [hasQuadComparisonIneq_iff]
  intro x _ _ _ _ _ _ _
  rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hnot_even), oddInducedGamma_apply,
    show (2 * n₀) / 2 = n₀ by omega, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
  linarith [show 1 * (1 - x) ^ 2 - (1 + x ^ 2) + 2 * x = (0 : ℝ) by ring]

/-- Compatibility condition `HasGammaPairCond` for `(oddInducedGamma n, oddInducedGamma (2 * n))`
when `Even n` and `6 ≤ n`. -/
theorem hasGammaPairCond_oddInducedGamma {n : ℕ} (heven : Even n) (hn : 6 ≤ n) :
    HasGammaPairCond (oddInducedGamma n) (oddInducedGamma (2 * n)) := by
  have : NeZero n := ⟨by omega⟩
  refine hasGammaPairCond_of_nyquist_weight (by omega) le_rfl (oddInducedGamma_apply (2 * n)) ?_ ?_
    (fun k _ hkm ↦ (oddInducedGamma_le_wordLength (by omega) _).trans
      (wordLength_natCast_of_two_mul_le (by omega)).le)
  · obtain ⟨d, hd⟩ := heven
    have h0_n : (0 : ZMod n) ≠ ((n / 2 : ℕ) : ZMod n) := by
      simpa [show n / 2 = d by omega] using
        zmod_natCast_ne_of_lt n 0 d (by omega) (by omega) (by omega)
    rw [oddInducedGamma_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h h0_n), wordLength_zero]
  · intro k
    rw [oddInducedGamma_apply, oddInducedGamma_apply, wordLength_neg]
    have hcond : (-k = ((n / 2 : ℕ) : ZMod n)) ↔ (k = ((n / 2 : ℕ) : ZMod n)) := by
      rw [neg_eq_iff_eq_neg, zmod_even_neg_half heven]
    simp only [hcond]

/-- Low-frequency quadratic comparison inequality `HasQuadComparisonIneq` for
`(oddInducedGamma n, oddInducedGamma (2 * n))` when `Even n` and `6 ≤ n`. -/
theorem hasQuadComparisonIneq_oddInducedGamma {n : ℕ} (heven : Even n) (hn : 6 ≤ n) :
    HasQuadComparisonIneq n (oddInducedGamma n) (oddInducedGamma (2 * n)) := by
  have : NeZero n := ⟨by omega⟩
  obtain ⟨d, hd⟩ := heven
  have hhalf_n : n / 2 = d := by omega
  have hhalf_2n : (2 * n) / 2 = n := by omega
  have hd_ne : (d : ZMod (2 * n)) ≠ (n : ZMod (2 * n)) :=
    zmod_natCast_ne_of_lt (2 * n) d n (by omega) (by omega) (by omega)
  have hg2n_d : oddInducedGamma (2 * n) ((n / 2 : ℕ) : ZMod (2 * n)) = (d : ℝ) := by
    rw [oddInducedGamma_apply, hhalf_n, hhalf_2n,
      ite_eq_right_iff.mpr (fun h ↦ absurd h hd_ne),
      wordLength_natCast_of_two_mul_le (by omega)]
  have hgn_d : oddInducedGamma n ((n / 2 : ℕ) : ZMod n) = 1 := by
    rw [oddInducedGamma_apply, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
  have hg2n_n : oddInducedGamma (2 * n) (n : ZMod (2 * n)) = 1 := by
    rw [oddInducedGamma_apply, hhalf_2n, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
  have hn_eq : (n : ℝ) = 2 * (d : ℝ) := by exact_mod_cast (show n = 2 * d by omega)
  have hn3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 3 ≤ n by omega)
  rw [hasQuadComparisonIneq_iff]
  intro x ra rb hx0 hra0 _ hrb0 _
  rw [ite_eq_left_iff.mpr (fun h ↦ absurd ⟨d, hd⟩ h), hg2n_d, hgn_d, hg2n_n,
    show (2 * (d : ℝ) - 2 * 1 - 1) * (ra + rb * x ^ 2) + 1 * (1 - x) ^ 2 - (1 + x ^ 2) +
        2 * x * Real.sqrt ((1 + ra) * (1 + rb)) =
      ((n : ℝ) - 3) * (ra + rb * x ^ 2) + 2 * x * (Real.sqrt ((1 + ra) * (1 + rb)) - 1) by
      rw [hn_eq]; ring]
  have hsqrt_ge : 1 ≤ Real.sqrt ((1 + ra) * (1 + rb)) := Real.one_le_sqrt.mpr (by nlinarith)
  exact add_nonneg (mul_nonneg (by linarith) (by positivity))
    (mul_nonneg (by positivity) (by linarith))

private lemma vecEntropy_le_oddInducedGamma_tower {n₀ : ℕ} [NeZero n₀]
    (hodd : Odd n₀) (hn₀ : 3 ≤ n₀)
    (hlsi : ∀ a : ZMod n₀ → ℝ, (∀ j, 0 ≤ a j) →
      vecEntropy n₀ a ≤ 2 * (a ⬝ᵥ (dirichletMatrixReal (wordLength n₀) *ᵥ a)))
    (r : ℕ) :
    ∀ lam : ZMod (n₀ * 2 ^ (r + 1)) → ℝ, (∀ m, 0 ≤ lam m) →
      vecEntropy (n₀ * 2 ^ (r + 1)) lam ≤
        2 * (lam ⬝ᵥ (dirichletMatrixReal (oddInducedGamma (n₀ * 2 ^ (r + 1))) *ᵥ lam)) := by
  induction r with
  | zero =>
    have hstep := vecEntropy_two_mul_le_of_lsi hn₀
      (hasGammaPairCond_wordLength_oddInducedGamma hn₀)
      (hasQuadComparisonIneq_wordLength_oddInducedGamma hodd) hlsi
    exact vecEntropy_le_congr_nat (by ring : 2 * n₀ = n₀ * 2 ^ (0 + 1)) oddInducedGamma hstep
  | succ r ih =>
    let N := n₀ * 2 ^ (r + 1)
    have hpos2 : 1 ≤ 2 ^ r := Nat.one_le_pow r 2 (by decide)
    have hN6 : 6 ≤ N := by dsimp [N]; rw [pow_succ]; nlinarith
    have hNeven : Even N := ⟨n₀ * 2 ^ r, by dsimp [N]; ring⟩
    have hstep := vecEntropy_two_mul_le_of_lsi (by omega : 3 ≤ N)
      (hasGammaPairCond_oddInducedGamma hNeven hN6)
      (hasQuadComparisonIneq_oddInducedGamma hNeven hN6) ih
    exact vecEntropy_le_congr_nat
      (by dsimp [N]; ring : 2 * N = n₀ * 2 ^ (r + 1 + 1)) oddInducedGamma hstep

/-- Dyadic tower Log–Sobolev inequality (vector-entropy form) for an odd base `n₀ ≥ 3`: if the
`n₀`-LSI holds for `wordLength n₀` with constant `2`, then for every `m ≥ 1` the `(n₀ * 2 ^ m)`-LSI
holds for `wordLength (n₀ * 2 ^ m)` with constant `2`. -/
theorem vecEntropy_le_wordLength_odd_mul_two_pow {n₀ : ℕ} [NeZero n₀]
    (hodd : Odd n₀) (hn₀ : 3 ≤ n₀) {m : ℕ} (hm : 1 ≤ m)
    (hlsi : ∀ a : ZMod n₀ → ℝ, (∀ j, 0 ≤ a j) →
      vecEntropy n₀ a ≤ 2 * (a ⬝ᵥ (dirichletMatrixReal (wordLength n₀) *ᵥ a))) :
    ∀ lam : ZMod (n₀ * 2 ^ m) → ℝ, (∀ k, 0 ≤ lam k) →
      vecEntropy (n₀ * 2 ^ m) lam ≤
        2 * (lam ⬝ᵥ (dirichletMatrixReal (wordLength (n₀ * 2 ^ m)) *ᵥ lam)) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hm
  intro lam hlam
  have hpos : 1 ≤ 2 ^ r := Nat.one_le_pow r 2 (by decide)
  have hge2 : 2 ≤ n₀ * 2 ^ (r + 1) := by rw [pow_succ]; nlinarith
  linarith [vecEntropy_le_oddInducedGamma_tower hodd hn₀ hlsi r lam hlam,
    dotProduct_dirichletMatrixReal_mono_local (oddInducedGamma_le_wordLength hge2) lam]

/-- Dyadic tower Log–Sobolev inequality (`fourierMultiplier` form) for an odd base `n₀ ≥ 3` and
every `m ≥ 1`. -/
theorem lsi_wordLength_odd_mul_two_pow {n₀ : ℕ} [NeZero n₀]
    (hodd : Odd n₀) (hn₀ : 3 ≤ n₀) {m : ℕ} (hm : 1 ≤ m)
    (hlsi : ∀ f : ZMod n₀ → ℝ, (∀ x, 0 ≤ f x) →
      (n₀ : ℝ)⁻¹ * ∑ x, f x ^ 2 * Real.log (f x ^ 2) -
          ((n₀ : ℝ)⁻¹ * ∑ x, f x ^ 2) * Real.log ((n₀ : ℝ)⁻¹ * ∑ x, f x ^ 2) ≤
        2 * (∑ x : ZMod n₀, (n₀ : ℝ)⁻¹ * star (f x : ℂ) *
          fourierMultiplier (wordLength n₀) (fun y ↦ (f y : ℂ)) x).re) :
    ∀ f : ZMod (n₀ * 2 ^ m) → ℝ, (∀ x, 0 ≤ f x) →
      ((n₀ * 2 ^ m : ℕ) : ℝ)⁻¹ * ∑ x, f x ^ 2 * Real.log (f x ^ 2) -
          (((n₀ * 2 ^ m : ℕ) : ℝ)⁻¹ * ∑ x, f x ^ 2) *
            Real.log (((n₀ * 2 ^ m : ℕ) : ℝ)⁻¹ * ∑ x, f x ^ 2) ≤
        2 * (∑ x : ZMod (n₀ * 2 ^ m), ((n₀ * 2 ^ m : ℕ) : ℝ)⁻¹ * star (f x : ℂ) *
          fourierMultiplier (wordLength (n₀ * 2 ^ m)) (fun y ↦ (f y : ℂ)) x).re := by
  have hlsi_vec : ∀ a : ZMod n₀ → ℝ, (∀ j, 0 ≤ a j) →
      vecEntropy n₀ a ≤ 2 * (a ⬝ᵥ (dirichletMatrixReal (wordLength n₀) *ᵥ a)) := fun a ha ↦ by
    rw [← dotProduct_dirichletMatrixReal_eq]
    exact (lsi_iff_vecEntropy_le (wordLength n₀)).mp hlsi a ha
  rw [lsi_iff_vecEntropy_le]
  intro lam hlam
  rw [show (fun k ↦ (lam k : ℂ)) = Complex.ofReal ∘ lam from rfl,
    dotProduct_dirichletMatrixReal_eq]
  exact vecEntropy_le_wordLength_odd_mul_two_pow hodd hn₀ hm hlsi_vec lam hlam

/-- Real `ProbabilityTheory.l2Inner` form of the dyadic tower Log–Sobolev inequality for an odd
base `n₀ ≥ 3` and every `m ≥ 1`. -/
theorem lsi_wordLength_odd_mul_two_pow_real {n₀ : ℕ} [NeZero n₀]
    (hodd : Odd n₀) (hn₀ : 3 ≤ n₀) {m : ℕ} (hm : 1 ≤ m)
    (hlsi : ∀ f : ZMod n₀ → ℝ, (∀ x, 0 ≤ f x) →
      (n₀ : ℝ)⁻¹ * ∑ x, f x ^ 2 * Real.log (f x ^ 2) -
          ((n₀ : ℝ)⁻¹ * ∑ x, f x ^ 2) * Real.log ((n₀ : ℝ)⁻¹ * ∑ x, f x ^ 2) ≤
        2 * ProbabilityTheory.l2Inner (fun _ : ZMod n₀ ↦ (n₀ : ℝ)⁻¹) f
          (fun x ↦ (fourierMultiplier (wordLength n₀) (fun y ↦ (f y : ℂ)) x).re)) :
    ∀ f : ZMod (n₀ * 2 ^ m) → ℝ, (∀ x, 0 ≤ f x) →
      ((n₀ * 2 ^ m : ℕ) : ℝ)⁻¹ * ∑ x, f x ^ 2 * Real.log (f x ^ 2) -
          (((n₀ * 2 ^ m : ℕ) : ℝ)⁻¹ * ∑ x, f x ^ 2) *
            Real.log (((n₀ * 2 ^ m : ℕ) : ℝ)⁻¹ * ∑ x, f x ^ 2) ≤
        2 * ProbabilityTheory.l2Inner (fun _ : ZMod (n₀ * 2 ^ m) ↦ ((n₀ * 2 ^ m : ℕ) : ℝ)⁻¹) f
          (fun x ↦ (fourierMultiplier (wordLength (n₀ * 2 ^ m)) (fun y ↦ (f y : ℂ)) x).re) :=
  (lsi_iff_vecEntropy_le_real (wordLength (n₀ * 2 ^ m))).mpr
    (vecEntropy_le_wordLength_odd_mul_two_pow hodd hn₀ hm
      ((lsi_iff_vecEntropy_le_real (wordLength n₀)).mp hlsi))

end OddBaseTower

/-! ### 4. Auxiliary weights and compatibility for the `n = 3 · 2^m` and `n = 2^m` towers -/

section EvenBaseTowerWeights

/-- Auxiliary length weight `γ_n` on `ZMod n` for the even-base dyadic towers, taking value
`(n / 2 : ℕ) - 1` at `n / 2` and `wordLength n k` elsewhere. -/
noncomputable def evenInducedGamma (n : ℕ) (k : ZMod n) : ℝ :=
  if k = ((n / 2 : ℕ) : ZMod n) then ((n / 2 : ℕ) : ℝ) - 1 else wordLength n k

/-- Definitional unfolding of `evenInducedGamma`. -/
lemma evenInducedGamma_def (n : ℕ) (k : ZMod n) :
    evenInducedGamma n k =
      if k = ((n / 2 : ℕ) : ZMod n) then ((n / 2 : ℕ) : ℝ) - 1 else wordLength n k := by rfl

/-- Pointwise evaluation formula for `evenInducedGamma`. -/
@[simp, grind =]
lemma evenInducedGamma_apply (n : ℕ) (k : ZMod n) :
    evenInducedGamma n k =
      if k = ((n / 2 : ℕ) : ZMod n) then ((n / 2 : ℕ) : ℝ) - 1 else wordLength n k := by rfl

/-- Pointwise upper bound `evenInducedGamma n k ≤ wordLength n k` on `ZMod n` (`[NeZero n]`). -/
theorem evenInducedGamma_le_wordLength {n : ℕ} [NeZero n] (k : ZMod n) :
    evenInducedGamma n k ≤ wordLength n k := by
  rw [evenInducedGamma_apply]
  split_ifs with hk
  · subst hk
    by_cases hn2 : 2 ≤ n
    · rw [wordLength_half hn2]; linarith
    · have hn1 : n = 1 := by have := NeZero.pos n; omega
      subst hn1; simp [wordLength_zero]
  · exact le_rfl

/-- Pointwise comparison `phi6 k ≤ evenInducedGamma 6 k` on `ZMod 6`. -/
theorem phi6_le_evenInducedGamma_six (k : ZMod 6) : phi6 k ≤ evenInducedGamma 6 k := by
  rw [phi6_def, evenInducedGamma_apply, show ((6 / 2 : ℕ) : ZMod 6) = 3 by decide,
    show ((6 / 2 : ℕ) : ℝ) = 3 by norm_num, wordLength_apply]
  norm_num; split_ifs <;> linarith

/-- Compatibility condition `HasGammaPairCond` for `(evenInducedGamma n, evenInducedGamma (2 * n))`
when `Even n` and `6 ≤ n`. -/
theorem hasGammaPairCond_evenInducedGamma {n : ℕ} (heven : Even n) (hn : 6 ≤ n) :
    HasGammaPairCond (evenInducedGamma n) (evenInducedGamma (2 * n)) := by
  have : NeZero n := ⟨by omega⟩
  have hc : (1 : ℝ) ≤ (((2 * n) / 2 : ℕ) : ℝ) - 1 := by
    have hdiv : 6 ≤ (2 * n) / 2 := by omega
    have hcast : (6 : ℝ) ≤ (((2 * n) / 2 : ℕ) : ℝ) := by exact_mod_cast hdiv
    linarith
  refine hasGammaPairCond_of_nyquist_weight (by omega) hc (evenInducedGamma_apply (2 * n)) ?_ ?_
    (fun k _ hkm ↦ (evenInducedGamma_le_wordLength _).trans
      (wordLength_natCast_of_two_mul_le (by omega)).le)
  · obtain ⟨d, hd⟩ := heven
    have h0_n : (0 : ZMod n) ≠ ((n / 2 : ℕ) : ZMod n) := by
      simpa [show n / 2 = d by omega] using
        zmod_natCast_ne_of_lt n 0 d (by omega) (by omega) (by omega)
    rw [evenInducedGamma_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h h0_n), wordLength_zero]
  · intro k
    rw [evenInducedGamma_apply, evenInducedGamma_apply, wordLength_neg]
    have hcond : (-k = ((n / 2 : ℕ) : ZMod n)) ↔ (k = ((n / 2 : ℕ) : ZMod n)) := by
      rw [neg_eq_iff_eq_neg, zmod_even_neg_half heven]
    simp only [hcond]

/-- Low-frequency quadratic comparison inequality `HasQuadComparisonIneq` for
`(evenInducedGamma n, evenInducedGamma (2 * n))` when `Even n` and `6 ≤ n`. -/
theorem hasQuadComparisonIneq_evenInducedGamma {n : ℕ} (heven : Even n) (hn : 6 ≤ n) :
    HasQuadComparisonIneq n (evenInducedGamma n) (evenInducedGamma (2 * n)) := by
  have : NeZero n := ⟨by omega⟩
  obtain ⟨d, hd⟩ := heven
  have hhalf_n : n / 2 = d := by omega
  have hhalf_2n : (2 * n) / 2 = n := by omega
  have hd_ne : (d : ZMod (2 * n)) ≠ (n : ZMod (2 * n)) :=
    zmod_natCast_ne_of_lt (2 * n) d n (by omega) (by omega) (by omega)
  have hg2n_d : evenInducedGamma (2 * n) ((n / 2 : ℕ) : ZMod (2 * n)) = (d : ℝ) := by
    rw [evenInducedGamma_apply, hhalf_n, hhalf_2n,
      ite_eq_right_iff.mpr (fun h ↦ absurd h hd_ne),
      wordLength_natCast_of_two_mul_le (by omega)]
  have hgn_d : evenInducedGamma n ((n / 2 : ℕ) : ZMod n) = (d : ℝ) - 1 := by
    rw [evenInducedGamma_apply, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), hhalf_n]
  have hg2n_n : evenInducedGamma (2 * n) (n : ZMod (2 * n)) = (n : ℝ) - 1 := by
    rw [evenInducedGamma_apply, hhalf_2n, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
  have hn6 : (6 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  rw [hasQuadComparisonIneq_iff]
  intro x ra rb _ hra0 _ hrb0 _
  rw [ite_eq_left_iff.mpr (fun h ↦ absurd ⟨d, hd⟩ h), hg2n_d, hgn_d, hg2n_n]
  let S := Real.sqrt ((1 + ra) * (1 + rb))
  have hS_ge : 1 ≤ S := Real.one_le_sqrt.mpr (by nlinarith)
  have hS_sq : S ^ 2 = (1 + ra) * (1 + rb) := Real.sq_sqrt (by positivity)
  have hprod_eq :
      (rb + (n : ℝ) - 2) *
          ((2 * (d : ℝ) - 2 * ((d : ℝ) - 1) - 1) * (ra + rb * x ^ 2) +
            ((n : ℝ) - 1) * (1 - x) ^ 2 - (1 + x ^ 2) + 2 * x * S) =
        ((rb + (n : ℝ) - 2) * x + S - ((n : ℝ) - 1)) ^ 2 +
          ((n : ℝ) - 3) * (ra + rb) + 2 * ((n : ℝ) - 1) * (S - 1) := by
    linear_combination -hS_sq
  have hrhs_nn :
      0 ≤ ((rb + (n : ℝ) - 2) * x + S - ((n : ℝ) - 1)) ^ 2 +
        ((n : ℝ) - 3) * (ra + rb) + 2 * ((n : ℝ) - 1) * (S - 1) :=
    add_nonneg
      (add_nonneg (sq_nonneg _) (mul_nonneg (by linarith) (by linarith)))
      (mul_nonneg (by linarith) (by linarith))
  exact nonneg_of_mul_nonneg_right (by linarith [hprod_eq, hrhs_nn])
    (by linarith : 0 < rb + (n : ℝ) - 2)

/-- Compatibility condition `HasGammaPairCond` for the `n = 4 ↦ 8` base step
`(phi4, evenInducedGamma 8)`. -/
theorem hasGammaPairCond_phi4_evenInducedGamma_eight :
    HasGammaPairCond phi4 (evenInducedGamma 8) := by
  refine hasGammaPairCond_of_nyquist_weight (n := 4) (c := 3) (by decide) (by norm_num)
    (fun m ↦ by rw [evenInducedGamma_apply]; norm_num) phi4_zero phi4_even fun k hk1 hkm ↦ ?_
  have hk1' : k = 1 := by omega
  subst hk1'; simp

private lemma one_add_sqrt_two_sub_one_mul_le_sqrt {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    1 + (Real.sqrt 2 - 1) * u ≤ Real.sqrt (1 + u) := by
  have hsq2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  refine Real.le_sqrt_of_sq_le ?_
  have hdiff : (1 + u) - (1 + (Real.sqrt 2 - 1) * u) ^ 2 =
      (Real.sqrt 2 - 1) ^ 2 * u * (1 - u) := by
    linear_combination -u * hsq2
  linarith [mul_nonneg (mul_nonneg (sq_nonneg (Real.sqrt 2 - 1)) hu0) (sub_nonneg.mpr hu1)]

/-- Low-frequency quadratic comparison inequality `HasQuadComparisonIneq` for the `n = 4 ↦ 8`
base step `(phi4, evenInducedGamma 8)`. -/
theorem hasQuadComparisonIneq_phi4_evenInducedGamma_eight :
    HasQuadComparisonIneq 4 phi4 (evenInducedGamma 8) := by
  have hg8_2 : evenInducedGamma 8 ((4 / 2 : ℕ) : ZMod 8) = 2 := by
    rw [show (4 / 2 : ℕ) = 2 by decide, evenInducedGamma_apply,
      show (8 / 2 : ℕ) = 4 by decide, ite_eq_right_iff.mpr (fun h ↦ absurd h (by decide)),
      wordLength_natCast_of_two_mul_le (k := 2) (by decide)]
    norm_num
  have hg4_2 : phi4 ((4 / 2 : ℕ) : ZMod 4) = 8 / 5 := by
    rw [show ((4 / 2 : ℕ) : ZMod 4) = 2 by decide, phi4_two]
  have hg8_4 : evenInducedGamma 8 ((4 : ℕ) : ZMod 8) = 3 := by
    rw [evenInducedGamma_apply, show (8 / 2 : ℕ) = 4 by decide,
      ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
    norm_num
  rw [hasQuadComparisonIneq_iff]
  intro x ra rb _ hra0 hra1 hrb0 hrb1
  rw [ite_eq_left_iff.mpr (fun h ↦ absurd (by decide : Even 4) h), hg8_2, hg4_2, hg8_4]
  let S := Real.sqrt ((1 + ra) * (1 + rb))
  have hS_sq : S ^ 2 = (1 + ra) * (1 + rb) := Real.sq_sqrt (by positivity)
  have hsqrt2_sq : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h150_gt : 185 < 150 * Real.sqrt 2 := by
    have hlt : (185 : ℝ) ^ 2 < (150 * Real.sqrt 2) ^ 2 := by rw [mul_pow, hsqrt2_sq]; norm_num
    nlinarith [Real.sqrt_nonneg 2]
  have h300_lt : 300 * Real.sqrt 2 < 426 := by
    have hlt : (300 * Real.sqrt 2) ^ 2 < (426 : ℝ) ^ 2 := by rw [mul_pow, hsqrt2_sq]; norm_num
    nlinarith [Real.sqrt_nonneg 2]
  have hS_lb : (1 + (Real.sqrt 2 - 1) * ra) * (1 + (Real.sqrt 2 - 1) * rb) ≤ S := by
    rw [show S = Real.sqrt (1 + ra) * Real.sqrt (1 + rb) from Real.sqrt_mul (by positivity) _]
    exact mul_le_mul (one_add_sqrt_two_sub_one_mul_le_sqrt hra0 hra1)
      (one_add_sqrt_two_sub_one_mul_le_sqrt hrb0 hrb1) (by nlinarith [h150_gt])
      (Real.sqrt_nonneg _)
  have hdisc_nn : 0 ≤ 150 * S - (24 * ra * rb + 35 * (ra + rb) + 150) := by
    have hexp :
        150 * ((1 + (Real.sqrt 2 - 1) * ra) * (1 + (Real.sqrt 2 - 1) * rb)) -
            (24 * ra * rb + 35 * (ra + rb) + 150) =
          (150 * Real.sqrt 2 - 185) * (ra + rb) + (426 - 300 * Real.sqrt 2) * (ra * rb) := by
      linear_combination 150 * ra * rb * hsqrt2_sq
    have hrhs :
        0 ≤ (150 * Real.sqrt 2 - 185) * (ra + rb) + (426 - 300 * Real.sqrt 2) * (ra * rb) :=
      add_nonneg (mul_nonneg (by linarith) (by linarith))
        (mul_nonneg (by linarith) (mul_nonneg hra0 hrb0))
    linarith
  have hident :
      5 * (10 - rb) *
          ((2 * 2 - 2 * (8 / 5) - 1) * (ra + rb * x ^ 2) + 3 * (1 - x) ^ 2 - (1 + x ^ 2) +
            2 * x * S) =
        ((10 - rb) * x + 5 * (S - 3)) ^ 2 +
          (150 * S - (24 * ra * rb + 35 * (ra + rb) + 150)) := by
    linear_combination -25 * hS_sq
  exact nonneg_of_mul_nonneg_right
    (by linarith [hident, add_nonneg (sq_nonneg ((10 - rb) * x + 5 * (S - 3))) hdisc_nn])
    (by linarith : 0 < 5 * (10 - rb))

/-- Dyadic tower Log–Sobolev induction along `evenInducedGamma`: if `Even n₀`, `6 ≤ n₀`, and the
`n₀`-LSI holds for `evenInducedGamma n₀` with constant `2`, then for every `m : ℕ` the
`(n₀ * 2 ^ m)`-LSI holds for `evenInducedGamma (n₀ * 2 ^ m)` with constant `2`. -/
theorem vecEntropy_le_evenInducedGamma_mul_two_pow {n₀ : ℕ} [NeZero n₀]
    (heven : Even n₀) (hn₀ : 6 ≤ n₀)
    (hlsi : ∀ a : ZMod n₀ → ℝ, (∀ j, 0 ≤ a j) →
      vecEntropy n₀ a ≤ 2 * (a ⬝ᵥ (dirichletMatrixReal (evenInducedGamma n₀) *ᵥ a)))
    (m : ℕ) :
    ∀ lam : ZMod (n₀ * 2 ^ m) → ℝ, (∀ k, 0 ≤ lam k) →
      vecEntropy (n₀ * 2 ^ m) lam ≤
        2 * (lam ⬝ᵥ (dirichletMatrixReal (evenInducedGamma (n₀ * 2 ^ m)) *ᵥ lam)) := by
  induction m with
  | zero =>
    exact vecEntropy_le_congr_nat (by ring : n₀ = n₀ * 2 ^ 0) evenInducedGamma hlsi
  | succ m ih =>
    let N := n₀ * 2 ^ m
    have hpos : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by decide)
    have hN6 : 6 ≤ N := by dsimp [N]; nlinarith
    have hNeven : Even N := by obtain ⟨d, rfl⟩ := heven; exact ⟨d * 2 ^ m, by dsimp [N]; ring⟩
    have hstep := vecEntropy_two_mul_le_of_lsi (by omega : 3 ≤ N)
      (hasGammaPairCond_evenInducedGamma hNeven hN6)
      (hasQuadComparisonIneq_evenInducedGamma hNeven hN6) ih
    exact vecEntropy_le_congr_nat
      (by dsimp [N]; ring : 2 * N = n₀ * 2 ^ (m + 1)) evenInducedGamma hstep

end EvenBaseTowerWeights

/-! ### 5. Incompatibility of unmodified word-length pairs at `n = 4` and `n = 6` -/

section WordLengthCounterexamples

private lemma two_mul_sqrt_two_sub_three_neg : 2 * Real.sqrt 2 - 3 < 0 := by
  have hlt : (2 * Real.sqrt 2) ^ 2 < (3 : ℝ) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
  nlinarith [Real.sqrt_nonneg 2]

/-- The unmodified word-length pair `(wordLength 4, wordLength 8)` fails the low-frequency
quadratic comparison inequality `HasQuadComparisonIneq 4`. -/
theorem not_hasQuadComparisonIneq_wordLength_four_eight :
    ¬ HasQuadComparisonIneq 4 (wordLength 4) (wordLength 8) := by
  intro hquad
  have h := (hasQuadComparisonIneq_iff 4 (wordLength 4) (wordLength 8)).mp hquad
    1 1 0 zero_le_one zero_le_one le_rfl le_rfl zero_le_one
  rw [ite_eq_left_iff.mpr (fun hc ↦ absurd (by decide : Even 4) hc),
    show wordLength 8 ((4 / 2 : ℕ) : ZMod 8) = 2 by
      simpa using wordLength_natCast_of_two_mul_le (N := 8) (k := 2) (by decide),
    show wordLength 4 ((4 / 2 : ℕ) : ZMod 4) = 2 by
      simpa using wordLength_half (n := 4) (by decide),
    show wordLength 8 ((4 : ℕ) : ZMod 8) = 4 by
      simpa using wordLength_half (n := 8) (by decide),
    show ((1 + 1) * (1 + 0) : ℝ) = 2 by norm_num] at h
  linarith [two_mul_sqrt_two_sub_three_neg]

/-- The unmodified word-length pair `(wordLength 6, wordLength 12)` fails the low-frequency
quadratic comparison inequality `HasQuadComparisonIneq 6`. -/
theorem not_hasQuadComparisonIneq_wordLength_six_twelve :
    ¬ HasQuadComparisonIneq 6 (wordLength 6) (wordLength 12) := by
  intro hquad
  have h := (hasQuadComparisonIneq_iff 6 (wordLength 6) (wordLength 12)).mp hquad
    1 1 0 zero_le_one zero_le_one le_rfl le_rfl zero_le_one
  rw [ite_eq_left_iff.mpr (fun hc ↦ absurd (by decide : Even 6) hc),
    show wordLength 12 ((6 / 2 : ℕ) : ZMod 12) = 3 by
      simpa using wordLength_natCast_of_two_mul_le (N := 12) (k := 3) (by decide),
    show wordLength 6 ((6 / 2 : ℕ) : ZMod 6) = 3 by
      simpa using wordLength_half (n := 6) (by decide),
    show wordLength 12 ((6 : ℕ) : ZMod 12) = 6 by
      simpa using wordLength_half (n := 12) (by decide),
    show ((1 + 1) * (1 + 0) : ℝ) = 2 by norm_num] at h
  linarith [two_mul_sqrt_two_sub_three_neg]

end WordLengthCounterexamples

end Papers.arxiv_2512_03489
