module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luke D. Edholm, Vikram T. Mathew,
   "Arithmetic properties and zeros of the Bergman kernel on a class of quotient domains",
   arXiv:2505.20489, https://arxiv.org/abs/2505.20489, DOI:
   https://doi.org/10.1007/s00209-026-04059-8. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Algebra.Polynomial.PalindromicRoots
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.Eval
public import Papers.arxiv_2505_20489.ModularCeiling

import Mathlib.Algebra.MvPolynomial.Coeff

/-!
# Effective Numerator Polynomial and Diagonal Palindromic Reduction

Defines the bivariate numerator $P_{m,n}(s, t)$ of the Bergman kernel on $\mathfrak{h}_{m/n}$ and
its diagonal specialization $Q_{m,n}(s) = s^{1-2n} P_{m,n}(s, s)$ from Sections 1.3 and 3 of
Luke D. Edholm and Vikram T. Mathew (`main.tex`, `arXiv:2505.20489`).

## Main declarations

* `Papers.arxiv_2505_20489.numPolyP`, `numPolyP_def`, `numPolyP_eq_sum_Icc`, `coeff_numPolyP`,
  `eval_numPolyP`, `eval₂_complex_numPolyP`, `pTerm0`--`pTerm4`, `numPolyP_eq_pTerm`,
  `support_numPolyP_card`, `totalDegree_numPolyP`: $P_{m,n}$, 5-piece split, support, deg.
* `diagPolyQ`, `qTerm0`--`qTerm4`, `diagPolyQ_eq_qTerm`, `numPolyP_self_eq_pow_mul_diagPolyQ`,
  `eval_self_numPolyP`, `eval₂_complex_self_numPolyP`, `coeff_qTerm_nonneg`,
  `coeff_diagPolyQ_pos_iff`, `natDegree_diagPolyQ`: $Q_{m,n}$, signs, deg.
* `reflect_qTerm0`--`reflect_qTerm4`, `coeff_qTerm0_sub`--`coeff_qTerm2_sub`,
  `eval_inv_qTerm0`--`eval_inv_qTerm2`, `diagPolyQ_isSelfReciprocal`, `diagPolyQ_dichotomy`,
  `diagPolyQ_three_two`, `numPolyP_witness_three_two`: palindromicity, dichotomy, $(3, 2)$ witness.

## Source correspondence

`\label{T:Bergman-kernel-formula}`,
`\label{E:def-p0-intro}`--`\label{E:def-p4-intro}`,
`\label{E:def-of-q0}`--`\label{E:def-of-q4}`, `\label{E:q0-q0}`--`\label{E:q2-q3}`,
`\label{P:Palindromic-roots}` (`main.tex:271-348, 889-1080`, `arXiv:2505.20489`). -/

@[expose] public section

noncomputable section

open scoped Polynomial

namespace Papers.arxiv_2505_20489

/-! ### 1. Bivariate Numerator Polynomial `numPolyP` and Five-Piece Decomposition -/

section BivariateNumerator

private def biExp (a b : ℕ) : Fin 2 →₀ ℕ := Finsupp.single 0 a + Finsupp.single 1 b

private lemma C_mul_X_pow_mul_X_pow_eq_monomial (r : ℝ) (a b : ℕ) :
    (MvPolynomial.C r * MvPolynomial.X 0 ^ a * MvPolynomial.X 1 ^ b : MvPolynomial (Fin 2) ℝ) =
      MvPolynomial.monomial (biExp a b) r := by rw [MvPolynomial.monomial_fin_two]; simp [biExp]

private lemma coeff_C_mul_X_pow_mul_X_pow (r : ℝ) (a b : ℕ) (d : Fin 2 →₀ ℕ) :
    (MvPolynomial.C r * MvPolynomial.X 0 ^ a * MvPolynomial.X 1 ^ b :
        MvPolynomial (Fin 2) ℝ).coeff d = if d 0 = a ∧ d 1 = b then r else 0 := by
  rw [C_mul_X_pow_mul_X_pow_eq_monomial, MvPolynomial.coeff_monomial]
  have hd : d = biExp (d 0) (d 1) := by ext i; fin_cases i <;> simp [biExp]
  have hiff : biExp a b = d ↔ a = d 0 ∧ b = d 1 := by
    (conv_lhs => rw [hd]); exact ⟨fun h ↦ ⟨by simpa [biExp] using congrArg (· (0 : Fin 2)) h,
      by simpa [biExp] using congrArg (· (1 : Fin 2)) h⟩, by rintro ⟨rfl, rfl⟩; rfl⟩
  by_cases h : d 0 = a ∧ d 1 = b
  · simp [h, hiff.mpr ⟨h.1.symm, h.2.symm⟩]
  · simp [h, show biExp a b ≠ d from
      fun h0 ↦ h (by rcases hiff.mp h0 with ⟨h1, h2⟩; exact ⟨h1.symm, h2.symm⟩)]

/-- Bivariate numerator polynomial $P_{m,n}(s, t)$ of the Bergman kernel on $\mathfrak{h}_{m/n}$. -/
def numPolyP (m n : ℕ) : MvPolynomial (Fin 2) ℝ :=
  ∑ β₁ ∈ Finset.range (2 * m - 1), ∑ β₂ ∈ Finset.range (2 * n + 1),
    MvPolynomial.C ((coeffC m n β₁ β₂ : ℤ) : ℝ) * MvPolynomial.X 0 ^ β₁ * MvPolynomial.X 1 ^ β₂

/-- Definitional expansion of `numPolyP`. -/
theorem numPolyP_def (m n : ℕ) : numPolyP m n = ∑ β₁ ∈ Finset.range (2 * m - 1),
    ∑ β₂ ∈ Finset.range (2 * n + 1), MvPolynomial.C ((coeffC m n β₁ β₂ : ℤ) : ℝ) *
      MvPolynomial.X 0 ^ β₁ * MvPolynomial.X 1 ^ β₂ := rfl

private lemma sum_range_eq_sum_Icc_int {M : Type*} [AddCommMonoid M] (N : ℕ) (f : ℤ → M) :
    ∑ k ∈ Finset.range (N + 1), f k = ∑ z ∈ Finset.Icc 0 (N : ℤ), f z :=
  Finset.sum_nbij (fun k : ℕ ↦ (k : ℤ)) (fun k hk ↦ Finset.mem_coe.mpr (Finset.mem_Icc.mpr
    ⟨Int.natCast_nonneg k, by have := Finset.mem_range.mp hk; omega⟩))
    (fun _ _ _ _ h ↦ Int.ofNat.inj h) (fun z hz ↦ by
      rw [Finset.mem_coe, Finset.mem_Icc] at hz
      exact ⟨z.toNat, Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega)),
        Int.toNat_of_nonneg hz.1⟩) (fun _ _ ↦ rfl)

/-- Integer-interval form of `numPolyP` over $[0, 2m - 2] \times [0, 2n] \subset \mathbb{Z}^2$. -/
theorem numPolyP_eq_sum_Icc (m n : ℕ) :
    numPolyP m n = ∑ β₁ ∈ Finset.Icc 0 (2 * (m : ℤ) - 2), ∑ β₂ ∈ Finset.Icc 0 (2 * (n : ℤ)),
      MvPolynomial.C ((coeffC m n β₁ β₂ : ℤ) : ℝ) *
        MvPolynomial.X 0 ^ β₁.toNat * MvPolynomial.X 1 ^ β₂.toNat := by
  rw [numPolyP_def]; rcases Nat.eq_zero_or_pos m with rfl | hm
  · have hIcc : Finset.Icc (0 : ℤ) (2 * ((0 : ℕ) : ℤ) - 2) = ∅ := by
      ext z; simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]; omega
    rw [hIcc, Finset.sum_empty, Nat.mul_zero, Nat.zero_sub, Finset.range_zero, Finset.sum_empty]
  · rw [show 2 * m - 1 = (2 * m - 2) + 1 by omega]
    have hinner (β₁ : ℕ) : (∑ β₂ ∈ Finset.range (2 * n + 1), MvPolynomial.C ((coeffC m n β₁ β₂ :
        ℤ) : ℝ) * MvPolynomial.X 0 ^ β₁ * MvPolynomial.X 1 ^ β₂ : MvPolynomial (Fin 2) ℝ) =
        ∑ β₂ ∈ Finset.Icc 0 (2 * (n : ℤ)), MvPolynomial.C ((coeffC m n (β₁ : ℤ) β₂ : ℤ) : ℝ) *
          MvPolynomial.X 0 ^ (β₁ : ℤ).toNat * MvPolynomial.X 1 ^ β₂.toNat := by
      simpa [Nat.cast_mul, Nat.cast_ofNat] using sum_range_eq_sum_Icc_int (2 * n) fun β₂ ↦
        (MvPolynomial.C ((coeffC m n (β₁ : ℤ) β₂ : ℤ) : ℝ) * MvPolynomial.X 0 ^ (β₁ : ℤ).toNat *
          MvPolynomial.X 1 ^ β₂.toNat : MvPolynomial (Fin 2) ℝ)
    rw [Finset.sum_congr rfl fun β₁ _ ↦ hinner β₁]
    simpa [show ((2 * m - 2 : ℕ) : ℤ) = 2 * (m : ℤ) - 2 by omega] using sum_range_eq_sum_Icc_int
      (2 * m - 2) fun β₁ ↦ ∑ β₂ ∈ Finset.Icc 0 (2 * (n : ℤ)), (MvPolynomial.C
        ((coeffC m n β₁ β₂ : ℤ) : ℝ) * MvPolynomial.X 0 ^ β₁.toNat * MvPolynomial.X 1 ^ β₂.toNat :
        MvPolynomial (Fin 2) ℝ)

/-- Exact coefficient extraction for `numPolyP`. -/
@[simp, grind =]
theorem coeff_numPolyP (m n : ℕ) (d : Fin 2 →₀ ℕ) :
    (numPolyP m n).coeff d = ((coeffC m n (d 0) (d 1) : ℤ) : ℝ) := by
  rw [numPolyP_def, MvPolynomial.coeff_sum]; simp_rw [MvPolynomial.coeff_sum,
    coeff_C_mul_X_pow_mul_X_pow]; by_cases h : d 0 < 2 * m - 1 ∧ d 1 < 2 * n + 1
  · rw [Finset.sum_eq_single (d 0) (fun _ _ ha ↦ Finset.sum_eq_zero fun _ _ ↦ ite_eq_right
      fun h0 ↦ absurd h0.1.symm ha) (fun h' ↦ absurd (Finset.mem_range.mpr h.1) h'),
      Finset.sum_eq_single (d 1) (fun _ _ hb ↦ ite_eq_right fun h0 ↦ absurd h0.2.symm hb)
      (fun h' ↦ absurd (Finset.mem_range.mpr h.2) h')]; simp
  · have hzero : coeffC m n (d 0) (d 1) = 0 := by
      by_contra hne; have := coeffC_ne_zero_bounds hne; omega
    rw [hzero, Int.cast_zero]; exact Finset.sum_eq_zero fun _ ha ↦ Finset.sum_eq_zero fun _ hb ↦
      ite_eq_right fun h0 ↦ by rw [Finset.mem_range] at ha hb; exact h ⟨h0.1 ▸ ha, h0.2 ▸ hb⟩

/-- Support membership characterization for `numPolyP`. -/
@[grind =]
theorem mem_support_numPolyP_iff (m n : ℕ) (d : Fin 2 →₀ ℕ) :
    d ∈ (numPolyP m n).support ↔ coeffC m n (d 0) (d 1) ≠ 0 := by
  rw [MvPolynomial.mem_support_iff, coeff_numPolyP, ne_eq, Int.cast_eq_zero]

/-- Real evaluation formula for `numPolyP` at `(s, t) : ℝ × ℝ`. -/
theorem eval_numPolyP (m n : ℕ) (s t : ℝ) : MvPolynomial.eval ![s, t] (numPolyP m n) =
    ∑ β₁ ∈ Finset.range (2 * m - 1), ∑ β₂ ∈ Finset.range (2 * n + 1),
      ((coeffC m n β₁ β₂ : ℤ) : ℝ) * s ^ β₁ * t ^ β₂ := by
  rw [numPolyP_def, map_sum]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
  rw [map_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by simp

/-- Complex evaluation formula for `numPolyP` at `(s, t) : ℂ × ℂ`. -/
theorem eval₂_complex_numPolyP (m n : ℕ) (s t : ℂ) :
    MvPolynomial.eval₂ (algebraMap ℝ ℂ) ![s, t] (numPolyP m n) = ∑ β₁ ∈ Finset.range (2 * m - 1),
      ∑ β₂ ∈ Finset.range (2 * n + 1), ((coeffC m n β₁ β₂ : ℤ) : ℂ) * s ^ β₁ * t ^ β₂ := by
  rw [numPolyP_def, MvPolynomial.eval₂_sum]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
  rw [MvPolynomial.eval₂_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by
    simp only [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_C, MvPolynomial.eval₂_pow,
      MvPolynomial.eval₂_X, Complex.coe_algebraMap, Complex.ofReal_intCast,
      Matrix.cons_val_zero, Matrix.cons_val_one]

/-- Central peak piece $p_0(s, t) = m^2 s^{m-1} t^n$. -/
def pTerm0 (m n : ℕ) : MvPolynomial (Fin 2) ℝ :=
  MvPolynomial.C ((m : ℝ) ^ 2) * MvPolynomial.X 0 ^ (m - 1) * MvPolynomial.X 1 ^ n

/-- Definitional expansion of `pTerm0`. -/
theorem pTerm0_def (m n : ℕ) : pTerm0 m n = MvPolynomial.C ((m : ℝ) ^ 2) *
    MvPolynomial.X 0 ^ (m - 1) * MvPolynomial.X 1 ^ n := rfl

/-- Lower unshifted piece $p_1(s, t) = \sum_{j=0}^{m-2} (j+1)(\kappa(j)+1) s^j t^{2n - L(j)}$. -/
def pTerm1 (m n : ℕ) : MvPolynomial (Fin 2) ℝ := ∑ j ∈ Finset.range (m - 1),
  MvPolynomial.C (((j + 1 : ℤ) * (kappaIdx m n j + 1) : ℤ) : ℝ) * MvPolynomial.X 0 ^ j *
    MvPolynomial.X 1 ^ (2 * (n : ℤ) - ceilL m n j).toNat

/-- Definitional expansion of `pTerm1`. -/
theorem pTerm1_def (m n : ℕ) : pTerm1 m n = ∑ j ∈ Finset.range (m - 1), MvPolynomial.C
    (((j + 1 : ℤ) * (kappaIdx m n j + 1) : ℤ) : ℝ) * MvPolynomial.X 0 ^ j *
    MvPolynomial.X 1 ^ (2 * (n : ℤ) - ceilL m n j).toNat := rfl

/-- Lower shifted piece $p_2(s, t) = \sum_{j=0}^{m-2} (j+1)(m-\kappa(j)-1) s^j t^{2n+1-L(j)}$. -/
def pTerm2 (m n : ℕ) : MvPolynomial (Fin 2) ℝ := ∑ j ∈ Finset.range (m - 1),
  MvPolynomial.C (((j + 1 : ℤ) * (m - kappaIdx m n j - 1) : ℤ) : ℝ) * MvPolynomial.X 0 ^ j *
    MvPolynomial.X 1 ^ (2 * (n : ℤ) + 1 - ceilL m n j).toNat

/-- Definitional expansion of `pTerm2`. -/
theorem pTerm2_def (m n : ℕ) : pTerm2 m n = ∑ j ∈ Finset.range (m - 1), MvPolynomial.C
    (((j + 1 : ℤ) * (m - kappaIdx m n j - 1) : ℤ) : ℝ) * MvPolynomial.X 0 ^ j *
    MvPolynomial.X 1 ^ (2 * (n : ℤ) + 1 - ceilL m n j).toNat := rfl

/-- Upper unshifted piece $p_3(s, t) = \sum_{j=0}^{m-2} (m-j-1)(\kappa(j)+1) s^{j+m} t^{n-L(j)}$. -/
def pTerm3 (m n : ℕ) : MvPolynomial (Fin 2) ℝ := ∑ j ∈ Finset.range (m - 1),
  MvPolynomial.C (((m - j - 1 : ℤ) * (kappaIdx m n j + 1) : ℤ) : ℝ) * MvPolynomial.X 0 ^ (j + m) *
    MvPolynomial.X 1 ^ ((n : ℤ) - ceilL m n j).toNat

/-- Definitional expansion of `pTerm3`. -/
theorem pTerm3_def (m n : ℕ) : pTerm3 m n = ∑ j ∈ Finset.range (m - 1), MvPolynomial.C
    (((m - j - 1 : ℤ) * (kappaIdx m n j + 1) : ℤ) : ℝ) * MvPolynomial.X 0 ^ (j + m) *
    MvPolynomial.X 1 ^ ((n : ℤ) - ceilL m n j).toNat := rfl

/-- Upper shifted piece $p_4(s, t) = \sum_{j=0}^{m-2}(m-j-1)(m-\kappa(j)-1)s^{j+m}t^{n+1-L(j)}$. -/
def pTerm4 (m n : ℕ) : MvPolynomial (Fin 2) ℝ := ∑ j ∈ Finset.range (m - 1),
  MvPolynomial.C (((m - j - 1 : ℤ) * (m - kappaIdx m n j - 1) : ℤ) : ℝ) *
    MvPolynomial.X 0 ^ (j + m) * MvPolynomial.X 1 ^ ((n : ℤ) + 1 - ceilL m n j).toNat

/-- Definitional expansion of `pTerm4`. -/
theorem pTerm4_def (m n : ℕ) : pTerm4 m n = ∑ j ∈ Finset.range (m - 1), MvPolynomial.C
    (((m - j - 1 : ℤ) * (m - kappaIdx m n j - 1) : ℤ) : ℝ) * MvPolynomial.X 0 ^ (j + m) *
    MvPolynomial.X 1 ^ ((n : ℤ) + 1 - ceilL m n j).toNat := rfl

private lemma coeff_sum_range_shift (N m : ℕ) (c : ℕ → ℝ) (e : ℕ → ℕ) (d : Fin 2 →₀ ℕ) :
    (∑ j ∈ Finset.range N, (MvPolynomial.C (c j) * MvPolynomial.X 0 ^ (j + m) *
        MvPolynomial.X 1 ^ (e j) : MvPolynomial (Fin 2) ℝ)).coeff d =
      if m ≤ d 0 ∧ d 0 - m < N ∧ d 1 = e (d 0 - m) then c (d 0 - m) else 0 := by
  rw [MvPolynomial.coeff_sum]; simp_rw [coeff_C_mul_X_pow_mul_X_pow]
  by_cases h : m ≤ d 0 ∧ d 0 - m < N ∧ d 1 = e (d 0 - m)
  · rw [Finset.sum_eq_single (d 0 - m) (fun _ _ hj ↦ ite_eq_right fun h0 ↦ hj (by omega))
      (fun h' ↦ absurd (Finset.mem_range.mpr h.2.1) h')]; simp [h, Nat.sub_add_cancel h.1]
  · rw [Finset.sum_eq_zero]
    · simp [h]
    · intro j hj; refine ite_eq_right fun h0 ↦ ?_; rw [Finset.mem_range] at hj
      exact h ⟨by omega, by omega, by simpa [show d 0 - m = j by omega] using h0.2⟩

private lemma coeff_sum_range_zero (N : ℕ) (c : ℕ → ℝ) (e : ℕ → ℕ) (d : Fin 2 →₀ ℕ) :
    (∑ j ∈ Finset.range N, (MvPolynomial.C (c j) * MvPolynomial.X 0 ^ j *
        MvPolynomial.X 1 ^ (e j) : MvPolynomial (Fin 2) ℝ)).coeff d =
      if d 0 < N ∧ d 1 = e (d 0) then c (d 0) else 0 := by
  simpa using coeff_sum_range_shift N 0 c e d

private lemma coeffC_eq_zero_of_ne_ceilL_branches {m n : ℕ} (hm : 0 < m)
    (hcop : Nat.Coprime m n) {β₁ β₂ : ℤ} (h1 : β₁ ∈ Set.Icc 0 (2 * (m : ℤ) - 2))
    (hne_pk : β₁ ≠ (m : ℤ) - 1) (hsub1 : β₂ ≠ 2 * (n : ℤ) - ceilL m n β₁)
    (hsub2 : β₂ ≠ 2 * (n : ℤ) + 1 - ceilL m n β₁) : ((coeffC m n β₁ β₂ : ℤ) : ℝ) = 0 := by
  by_contra hne; have hnz : coeffC m n β₁ β₂ ≠ 0 := by exact_mod_cast hne
  have hk := ((coeffC_ne_zero_iff m n β₁ β₂).mp hnz).2
  have hnpk : kappaPair m n β₁ β₂ ≠ (m : ℤ) - 1 :=
    fun hpk ↦ hne_pk (eq_peak_of_kappaPair_eq hcop hnz hpk).1
  rcases Set.mem_Icc.mp h1 with ⟨hb0, hb2⟩; rcases lt_or_gt_of_ne hne_pk with hlt | hgt
  · have hjm : β₁ ∈ Set.Icc 0 ((m : ℤ) - 2) := ⟨hb0, by omega⟩
    by_cases hkm : kappaPair m n β₁ β₂ ≤ (m : ℤ) - 2
    · exact hsub1 ((kappaPair_mem_Icc_left_iff_of_left hm hcop hjm β₂).mp ⟨hk.1, hkm⟩)
    · exact hsub2 ((kappaPair_mem_Icc_right_iff_of_left hm hcop hjm β₂).mp ⟨by omega, hk.2⟩)
  · have hjm : β₁ ∈ Set.Icc (m : ℤ) (2 * (m : ℤ) - 2) := ⟨by omega, hb2⟩
    by_cases hkm : kappaPair m n β₁ β₂ ≤ (m : ℤ) - 2
    · exact hsub1 ((kappaPair_mem_Icc_left_iff_of_right hm hcop hjm β₂).mp ⟨hk.1, hkm⟩)
    · exact hsub2 ((kappaPair_mem_Icc_right_iff_of_right hm hcop hjm β₂).mp ⟨by omega, hk.2⟩)

private lemma ite_pair_eq {c₁ c₂ x : ℝ} {P₁ P₂ : Prop} [Decidable P₁] [Decidable P₂]
    (hdisj : ¬ (P₁ ∧ P₂)) (h₁ : P₁ → x = c₁) (h₂ : P₂ → x = c₂) (h₀ : ¬ P₁ → ¬ P₂ → x = 0) :
    x = (if P₁ then c₁ else 0) + (if P₂ then c₂ else 0) := by
  by_cases hP₁ : P₁
  · rw [ite_eq_left hP₁, ite_eq_right (fun h ↦ hdisj ⟨hP₁, h⟩), add_zero]; exact h₁ hP₁
  · by_cases hP₂ : P₂
    · rw [ite_eq_right hP₁, ite_eq_left hP₂, zero_add]; exact h₂ hP₂
    · rw [ite_eq_right hP₁, ite_eq_right hP₂, add_zero]; exact h₀ hP₁ hP₂

private lemma ite_fst_false {P Q : Prop} [Decidable (P ∧ Q)] (h : ¬ P) (a : ℝ) :
    (if P ∧ Q then a else 0) = 0 := ite_eq_right fun hp ↦ h hp.1

private lemma ite_mid_false {P Q R : Prop} [Decidable (P ∧ Q ∧ R)] (h : ¬ Q) (a : ℝ) :
    (if P ∧ Q ∧ R then a else 0) = 0 := ite_eq_right fun hp ↦ h hp.2.1

/-- Five-term decomposition $P_{m,n}(s, t) = \sum_{k=0}^4 p_k(s, t)$ for coprime $0 < n < m$. -/
theorem numPolyP_eq_pTerm {m n : ℕ} (hn : 0 < n) (hmn : n < m) (hcop : Nat.Coprime m n) :
    numPolyP m n = pTerm0 m n + pTerm1 m n + pTerm2 m n + pTerm3 m n + pTerm4 m n := by
  have hm : 0 < m := hn.trans hmn; ext d
  simp only [coeff_numPolyP, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, pTerm0_def, pTerm1_def,
    pTerm2_def, pTerm3_def, pTerm4_def, coeff_C_mul_X_pow_mul_X_pow, coeff_sum_range_zero,
    coeff_sum_range_shift]; rcases lt_trichotomy (d 0) (m - 1) with hlt | heq | hgt
  · have hjm : (d 0 : ℤ) ∈ Set.Icc 0 ((m : ℤ) - 2) := ⟨by omega, by omega⟩
    have := Set.mem_Icc.mp (sub_ceilL_mem_Icc_of_mem_left hn hmn hjm)
    have := Set.mem_Icc.mp (add_one_sub_ceilL_mem_Icc_of_mem_left hn hmn hjm)
    rw [ite_fst_false (by omega : d 0 ≠ m - 1), ite_fst_false (by omega : ¬ m ≤ d 0),
      ite_fst_false (by omega : ¬ m ≤ d 0), zero_add, add_zero, add_zero]
    refine ite_pair_eq (by omega) (fun ⟨_, h1⟩ ↦ ?_) (fun ⟨_, h2⟩ ↦ ?_) (fun _ _ ↦ ?_)
    · rw [show ((d 1 : ℕ) : ℤ) = 2 * (n : ℤ) - ceilL m n (d 0) by omega,
        coeffC_sub_ceilL_of_mem_left hm hcop hjm]
    · rw [show ((d 1 : ℕ) : ℤ) = 2 * (n : ℤ) + 1 - ceilL m n (d 0) by omega,
        coeffC_add_one_sub_ceilL_of_mem_left hm hcop hjm]
    · exact coeffC_eq_zero_of_ne_ceilL_branches hm hcop ⟨by omega, by omega⟩ (by omega)
        (by omega) (by omega)
  · have hcast : ((m - 1 : ℕ) : ℤ) = (m : ℤ) - 1 := by omega
    rw [ite_fst_false (by omega : ¬ d 0 < m - 1), ite_fst_false (by omega : ¬ d 0 < m - 1),
      ite_fst_false (by omega : ¬ m ≤ d 0), ite_fst_false (by omega : ¬ m ≤ d 0),
      add_zero, add_zero, add_zero, add_zero]; by_cases hd1 : d 1 = n
    · rw [ite_eq_left ⟨heq, hd1⟩, heq, hd1, hcast, coeffC_peak]; push_cast; ring
    · have hnz : coeffC m n ((m : ℤ) - 1) (d 1) = 0 := by
        rw [← not_ne_iff, coeffC_peak_left_ne_zero_iff hm]; omega
      rw [ite_eq_right (by omega : ¬ (d 0 = m - 1 ∧ d 1 = n)), heq, hcast, hnz, Int.cast_zero]
  · by_cases h2m : d 0 < 2 * m - 1
    · have hj_eq : ((d 0 - m : ℕ) : ℤ) = (d 0 : ℤ) - m := by omega
      have hjm : (d 0 : ℤ) ∈ Set.Icc (m : ℤ) (2 * (m : ℤ) - 2) := ⟨by omega, by omega⟩
      have := Set.mem_Icc.mp (sub_ceilL_mem_Icc_of_mem_right hn hmn hjm)
      have := Set.mem_Icc.mp (add_one_sub_ceilL_mem_Icc_of_mem_right hn hmn hjm)
      have hLs : ceilL m n (d 0) = ceilL m n ((d 0 - m : ℕ) : ℤ) + n := by
        simpa [hj_eq] using ceilL_add_self hm n ((d 0 - m : ℕ) : ℤ)
      have hks : kappaIdx m n (d 0) = kappaIdx m n ((d 0 - m : ℕ) : ℤ) := by
        simpa [hj_eq] using kappaIdx_add_self hm n ((d 0 - m : ℕ) : ℤ)
      rw [ite_fst_false (by omega : d 0 ≠ m - 1), ite_fst_false (by omega : ¬ d 0 < m - 1),
        ite_fst_false (by omega : ¬ d 0 < m - 1), add_zero, add_zero, zero_add]
      refine ite_pair_eq (by omega) (fun ⟨_, _, h1⟩ ↦ ?_) (fun ⟨_, _, h2⟩ ↦ ?_) (fun _ _ ↦ ?_)
      · rw [show ((d 1 : ℕ) : ℤ) = 2 * (n : ℤ) - ceilL m n (d 0) by omega,
          coeffC_sub_ceilL_of_mem_right hm hcop hjm, hks, hj_eq]; push_cast; ring
      · rw [show ((d 1 : ℕ) : ℤ) = 2 * (n : ℤ) + 1 - ceilL m n (d 0) by omega,
          coeffC_add_one_sub_ceilL_of_mem_right hm hcop hjm, hks, hj_eq]; push_cast; ring
      · exact coeffC_eq_zero_of_ne_ceilL_branches hm hcop ⟨by omega, by omega⟩ (by omega)
          (by omega) (by omega)
    · rw [ite_fst_false (by omega : d 0 ≠ m - 1), ite_fst_false (by omega : ¬ d 0 < m - 1),
        ite_fst_false (by omega : ¬ d 0 < m - 1), ite_mid_false (by omega : ¬ d 0 - m < m - 1),
        ite_mid_false (by omega : ¬ d 0 - m < m - 1),
        coeffC_of_two_mul_sub_two_lt_left (by omega : 2 * (m : ℤ) - 2 < (d 0 : ℤ)),
        Int.cast_zero]; ring

/-- Support cardinality `(numPolyP m n).support.card = 4 * m - 3` for coprime $0 < n < m$. -/
theorem support_numPolyP_card {m n : ℕ} (hn : 0 < n) (hmn : n < m) (hcop : Nat.Coprime m n) :
    (numPolyP m n).support.card = 4 * m - 3 := by
  have hcard : (numPolyP m n).support.card = ((Finset.Icc 0 (2 * (m : ℤ) - 2) ×ˢ
      Finset.Icc 0 (2 * (n : ℤ))).filter fun p ↦ coeffC m n p.1 p.2 ≠ 0).card := by
    refine Finset.card_nbij (fun d ↦ ((d 0 : ℤ), (d 1 : ℤ))) (fun d hd ↦ ?_)
      (fun d₁ _ d₂ _ heq ↦ ?_) (fun ⟨β₁, β₂⟩ hp ↦ ?_)
    · rw [Finset.mem_coe, mem_support_numPolyP_iff] at hd; have hb := coeffC_ne_zero_bounds hd
      exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨Finset.mem_Icc.mpr ⟨hb.1, hb.2.1⟩, Finset.mem_Icc.mpr ⟨hb.2.2.1, hb.2.2.2⟩⟩, hd⟩)
    · simp only [Prod.mk.injEq, Int.natCast_inj] at heq; ext i; fin_cases i <;> simp [heq.1, heq.2]
    · rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc,
        Finset.mem_Icc] at hp; refine ⟨biExp β₁.toNat β₂.toNat, Finset.mem_coe.mpr ?_, ?_⟩
      · rw [mem_support_numPolyP_iff]; simp [biExp, Int.toNat_of_nonneg hp.1.1.1,
          Int.toNat_of_nonneg hp.1.2.1, hp.2]
      · simp [biExp, Int.toNat_of_nonneg hp.1.1.1, Int.toNat_of_nonneg hp.1.2.1]
  rw [hcard, card_filter_coeffC_ne_zero (hn.trans hmn) hcop]

private lemma totalDegree_C_mul_X_pow_mul_X_pow_le (r : ℝ) (a b : ℕ) :
    (MvPolynomial.C r * MvPolynomial.X 0 ^ a * MvPolynomial.X 1 ^ b :
        MvPolynomial (Fin 2) ℝ).totalDegree ≤ a + b := by
  rw [C_mul_X_pow_mul_X_pow_eq_monomial]
  refine (MvPolynomial.totalDegree_monomial_le _ _).trans_eq ?_; simp only [Function.id_def, biExp]
  rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl),
    Finsupp.sum_single_index rfl, Finsupp.sum_single_index rfl]

/-- Total degree `(numPolyP m n).totalDegree = 2 * m - 1` for coprime $0 < n < m$. -/
theorem totalDegree_numPolyP {m n : ℕ} (hn : 0 < n) (hmn : n < m) (hcop : Nat.Coprime m n) :
    (numPolyP m n).totalDegree = 2 * m - 1 := by
  have hm : 0 < m := hn.trans hmn; refine le_antisymm ?_ ?_
  · rw [numPolyP_eq_pTerm hn hmn hcop]; have hadd (a b : MvPolynomial (Fin 2) ℝ)
        (ha : a.totalDegree ≤ 2 * m - 1) (hb : b.totalDegree ≤ 2 * m - 1) :
        (a + b).totalDegree ≤ 2 * m - 1 := (MvPolynomial.totalDegree_add a b).trans (max_le ha hb)
    refine hadd _ _ (hadd _ _ (hadd _ _ (hadd _ _
      ((totalDegree_C_mul_X_pow_mul_X_pow_le _ _ _).trans (by omega)) ?_) ?_) ?_) ?_ <;>
    · refine MvPolynomial.totalDegree_finsetSum_le fun j hj ↦ ?_; rw [Finset.mem_range] at hj
      have hE := expE_le_of_le hn hmn (j := (j : ℤ)) (by omega); rw [expE_def] at hE
      have := Set.mem_Icc.mp (sub_ceilL_mem_Icc_of_mem_left hn hmn (j := (j : ℤ))
        ⟨by omega, by omega⟩)
      have := (ceilL_mono m n (by omega : (j : ℤ) ≤ m - 2)).trans (ceilL_sub_two hn hmn).le
      exact (totalDegree_C_mul_X_pow_mul_X_pow_le _ _ _).trans (by omega)
  · let d := biExp (2 * m - 2) 1; have hd_mem : d ∈ (numPolyP m n).support := by
      rw [mem_support_numPolyP_iff]; simp only [d, biExp, Finsupp.add_apply, Finsupp.single_eq_same,
        Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0),
        Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1), add_zero, zero_add, coeffC_def]
      have hkp : kappaPair m n (2 * (m : ℤ) - 2) 1 = 2 * (m : ℤ) - n - 1 := by
        rw [kappaPair_def]; ring
      rw [show ((2 * m - 2 : ℕ) : ℤ) = 2 * (m : ℤ) - 2 by omega, Nat.cast_one,
        coeffD_two_mul_sub_two hm, one_mul, hkp, coeffD_of_mem_right (by omega) (by omega)]; omega
    have hsum : (d.sum fun _ e ↦ e) = 2 * m - 1 := by
      rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_two]; simp [d, biExp]; omega
    exact hsum ▸ MvPolynomial.le_totalDegree hd_mem

end BivariateNumerator

/-! ### 2. Diagonal Specialization `diagPolyQ` and Pieces `qTerm0`–`qTerm4` -/

section DiagonalPolynomial

/-- Central piece $q_0(s) = m^2 s^{m - n}$ of $Q_{m,n}(s)$. -/
def qTerm0 (m n : ℕ) : ℝ[X] := Polynomial.C ((m : ℝ) ^ 2) * Polynomial.X ^ (m - n)

/-- Definitional expansion of `qTerm0`. -/
theorem qTerm0_def (m n : ℕ) : qTerm0 m n =
    Polynomial.C ((m : ℝ) ^ 2) * Polynomial.X ^ (m - n) := rfl

/-- First piece $q_1(s) = \sum_{j=0}^{m-2} (j + 1)(\kappa(j) + 1) s^{E(j)}$. -/
def qTerm1 (m n : ℕ) : ℝ[X] := ∑ j ∈ Finset.range (m - 1),
  Polynomial.C (((j + 1 : ℤ) * (kappaIdx m n j + 1) : ℤ) : ℝ) * Polynomial.X ^ (expE m n j).toNat

/-- Definitional expansion of `qTerm1`. -/
theorem qTerm1_def (m n : ℕ) : qTerm1 m n = ∑ j ∈ Finset.range (m - 1), Polynomial.C
    (((j + 1 : ℤ) * (kappaIdx m n j + 1) : ℤ) : ℝ) * Polynomial.X ^ (expE m n j).toNat := rfl

/-- Second piece $q_2(s) = \sum_{j=0}^{m-2} (j + 1)(m - \kappa(j) - 1) s^{E(j) + 1}$. -/
def qTerm2 (m n : ℕ) : ℝ[X] := ∑ j ∈ Finset.range (m - 1),
  Polynomial.C (((j + 1 : ℤ) * (m - kappaIdx m n j - 1) : ℤ) : ℝ) *
    Polynomial.X ^ ((expE m n j).toNat + 1)

/-- Definitional expansion of `qTerm2`. -/
theorem qTerm2_def (m n : ℕ) : qTerm2 m n = ∑ j ∈ Finset.range (m - 1), Polynomial.C
    (((j + 1 : ℤ) * (m - kappaIdx m n j - 1) : ℤ) : ℝ) *
    Polynomial.X ^ ((expE m n j).toNat + 1) := rfl

/-- Third piece $q_3(s) = \sum_{j=0}^{m-2} (m - j - 1)(\kappa(j) + 1) s^{E(j) + m - n}$. -/
def qTerm3 (m n : ℕ) : ℝ[X] := ∑ j ∈ Finset.range (m - 1),
  Polynomial.C (((m - j - 1 : ℤ) * (kappaIdx m n j + 1) : ℤ) : ℝ) *
    Polynomial.X ^ ((expE m n j).toNat + (m - n))

/-- Definitional expansion of `qTerm3`. -/
theorem qTerm3_def (m n : ℕ) : qTerm3 m n = ∑ j ∈ Finset.range (m - 1), Polynomial.C
    (((m - j - 1 : ℤ) * (kappaIdx m n j + 1) : ℤ) : ℝ) *
    Polynomial.X ^ ((expE m n j).toNat + (m - n)) := rfl

/-- Fourth piece $q_4(s) = \sum_{j=0}^{m-2} (m - j - 1)(m - \kappa(j) - 1) s^{E(j) + m - n + 1}$. -/
def qTerm4 (m n : ℕ) : ℝ[X] := ∑ j ∈ Finset.range (m - 1),
  Polynomial.C (((m - j - 1 : ℤ) * (m - kappaIdx m n j - 1) : ℤ) : ℝ) *
    Polynomial.X ^ ((expE m n j).toNat + (m - n) + 1)

/-- Definitional expansion of `qTerm4`. -/
theorem qTerm4_def (m n : ℕ) : qTerm4 m n = ∑ j ∈ Finset.range (m - 1), Polynomial.C
    (((m - j - 1 : ℤ) * (m - kappaIdx m n j - 1) : ℤ) : ℝ) *
    Polynomial.X ^ ((expE m n j).toNat + (m - n) + 1) := rfl

/-- Diagonal numerator $Q_{m,n}(s)$ obtained by factoring $s^{2n-1}$ out of $P_{m,n}(s, s)$. -/
def diagPolyQ (m n : ℕ) : ℝ[X] := Polynomial.divX^[2 * n - 1]
  (MvPolynomial.aeval (fun _ : Fin 2 ↦ (Polynomial.X : ℝ[X])) (numPolyP m n))

/-- Definitional expansion of `diagPolyQ`. -/
theorem diagPolyQ_def (m n : ℕ) : diagPolyQ m n = Polynomial.divX^[2 * n - 1]
    (MvPolynomial.aeval (fun _ : Fin 2 ↦ (Polynomial.X : ℝ[X])) (numPolyP m n)) := rfl

private lemma aeval_X_monomial_term (c : ℝ) (a b k e : ℕ) (h : a + b = k + e) :
    MvPolynomial.aeval (fun _ : Fin 2 ↦ (Polynomial.X : ℝ[X]))
        (MvPolynomial.C c * MvPolynomial.X 0 ^ a * MvPolynomial.X 1 ^ b) =
      Polynomial.X ^ k * (Polynomial.C c * Polynomial.X ^ e) := by
  simp only [map_mul, map_pow, MvPolynomial.aeval_C, MvPolynomial.aeval_X, Polynomial.algebraMap_eq]
  rw [mul_assoc, ← pow_add, h, pow_add]; ring

private lemma aeval_X_pTerm_sum (N k : ℕ) (c : ℕ → ℝ) (a b e : ℕ → ℕ)
    (h : ∀ j < N, a j + b j = k + e j) :
    MvPolynomial.aeval (fun _ : Fin 2 ↦ (Polynomial.X : ℝ[X])) (∑ j ∈ Finset.range N,
        MvPolynomial.C (c j) * MvPolynomial.X 0 ^ (a j) * MvPolynomial.X 1 ^ (b j)) =
      Polynomial.X ^ k * ∑ j ∈ Finset.range N, Polynomial.C (c j) * Polynomial.X ^ (e j) := by
  rw [map_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun j hj ↦
    aeval_X_monomial_term (c j) (a j) (b j) k (e j) (h j (Finset.mem_range.mp hj))

private lemma aeval_X_pTerm_decomp {m n : ℕ} (hn : 0 < n) (hmn : n < m) :
    MvPolynomial.aeval (fun _ : Fin 2 ↦ (Polynomial.X : ℝ[X])) (pTerm0 m n) =
        Polynomial.X ^ (2 * n - 1) * qTerm0 m n ∧
      MvPolynomial.aeval (fun _ : Fin 2 ↦ (Polynomial.X : ℝ[X])) (pTerm1 m n) =
        Polynomial.X ^ (2 * n - 1) * qTerm1 m n ∧
      MvPolynomial.aeval (fun _ : Fin 2 ↦ (Polynomial.X : ℝ[X])) (pTerm2 m n) =
        Polynomial.X ^ (2 * n - 1) * qTerm2 m n ∧
      MvPolynomial.aeval (fun _ : Fin 2 ↦ (Polynomial.X : ℝ[X])) (pTerm3 m n) =
        Polynomial.X ^ (2 * n - 1) * qTerm3 m n ∧
      MvPolynomial.aeval (fun _ : Fin 2 ↦ (Polynomial.X : ℝ[X])) (pTerm4 m n) =
        Polynomial.X ^ (2 * n - 1) * qTerm4 m n := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [pTerm0_def, qTerm0_def]; exact aeval_X_monomial_term _ _ _ _ _ (by omega)
  · rw [pTerm1_def, qTerm1_def]; refine aeval_X_pTerm_sum _ _ _ _ _ _ fun j hj ↦ ?_
    have := Set.mem_Icc.mp (sub_ceilL_mem_Icc_of_mem_left hn hmn (j := (j : ℤ))
      ⟨by omega, by omega⟩)
    have hE := expE_nonneg hmn (j := (j : ℤ)) (by omega); rw [expE_def] at hE ⊢; omega
  · rw [pTerm2_def, qTerm2_def]; refine aeval_X_pTerm_sum _ _ _ _ _ _ fun j hj ↦ ?_
    have := Set.mem_Icc.mp (add_one_sub_ceilL_mem_Icc_of_mem_left hn hmn (j := (j : ℤ))
      ⟨by omega, by omega⟩)
    have hE := expE_nonneg hmn (j := (j : ℤ)) (by omega); rw [expE_def] at hE ⊢; omega
  · rw [pTerm3_def, qTerm3_def]; refine aeval_X_pTerm_sum _ _ _ _ _ _ fun j hj ↦ ?_
    have := (ceilL_mono m n (by omega : (j : ℤ) ≤ m - 2)).trans (ceilL_sub_two hn hmn).le
    have hE := expE_nonneg hmn (j := (j : ℤ)) (by omega); rw [expE_def] at hE ⊢; omega
  · rw [pTerm4_def, qTerm4_def]; refine aeval_X_pTerm_sum _ _ _ _ _ _ fun j hj ↦ ?_
    have := (ceilL_mono m n (by omega : (j : ℤ) ≤ m - 2)).trans (ceilL_sub_two hn hmn).le
    have hE := expE_nonneg hmn (j := (j : ℤ)) (by omega); rw [expE_def] at hE ⊢; omega

/-- Five-term decomposition $Q_{m,n}(s) = \sum_{k=0}^4 q_k(s)$ for coprime $0 < n < m$. -/
theorem diagPolyQ_eq_qTerm {m n : ℕ} (hn : 0 < n) (hmn : n < m) (hcop : Nat.Coprime m n) :
    diagPolyQ m n = qTerm0 m n + qTerm1 m n + qTerm2 m n + qTerm3 m n + qTerm4 m n := by
  rcases aeval_X_pTerm_decomp hn hmn with ⟨h0, h1, h2, h3, h4⟩
  rw [diagPolyQ_def, numPolyP_eq_pTerm hn hmn hcop, map_add, map_add, map_add, map_add,
    h0, h1, h2, h3, h4]; simp_rw [← mul_add]
  rw [Polynomial.iterate_divX_X_pow_mul, ite_eq_left le_rfl, Nat.sub_self, pow_zero, one_mul]

/-- Diagonal factorization $P_{m,n}(X, X) = X^{2n - 1} Q_{m,n}(X)$ for coprime $0 < n < m$. -/
theorem numPolyP_self_eq_pow_mul_diagPolyQ {m n : ℕ} (hn : 0 < n) (hmn : n < m)
    (hcop : Nat.Coprime m n) :
    MvPolynomial.aeval (fun _ : Fin 2 ↦ (Polynomial.X : ℝ[X])) (numPolyP m n) =
      Polynomial.X ^ (2 * n - 1) * diagPolyQ m n := by
  rcases aeval_X_pTerm_decomp hn hmn with ⟨h0, h1, h2, h3, h4⟩
  rw [diagPolyQ_eq_qTerm hn hmn hcop, numPolyP_eq_pTerm hn hmn hcop, map_add, map_add, map_add,
    map_add, h0, h1, h2, h3, h4]; ring

private lemma eval₂_self_numPolyP {S : Type*} [CommRing S] (f : ℝ →+* S) {m n : ℕ} (hn : 0 < n)
    (hmn : n < m) (hcop : Nat.Coprime m n) (s : S) :
    MvPolynomial.eval₂ f ![s, s] (numPolyP m n) = s ^ (2 * n - 1) * (diagPolyQ m n).eval₂ f s := by
  have hhom : (Polynomial.eval₂RingHom f s).comp (MvPolynomial.aeval
      (fun _ : Fin 2 ↦ (Polynomial.X : ℝ[X]))).toRingHom = MvPolynomial.eval₂Hom f ![s, s] :=
    MvPolynomial.ringHom_ext (fun _ ↦ by simp) (fun i ↦ by fin_cases i <;> simp)
  have hev := congrArg (fun φ : MvPolynomial (Fin 2) ℝ →+* S ↦ φ (numPolyP m n)) hhom
  have h := congrArg (Polynomial.eval₂ f s) (numPolyP_self_eq_pow_mul_diagPolyQ hn hmn hcop)
  rw [Polynomial.eval₂_mul, Polynomial.eval₂_pow, Polynomial.eval₂_X] at h
  exact hev.symm.trans (by simpa using h)

/-- Real diagonal specialization $P_{m,n}(s, s) = s^{2n - 1} Q_{m,n}(s)$ for $s \in \mathbb{R}$. -/
theorem eval_self_numPolyP {m n : ℕ} (hn : 0 < n) (hmn : n < m) (hcop : Nat.Coprime m n)
    (s : ℝ) : MvPolynomial.eval ![s, s] (numPolyP m n) =
      s ^ (2 * n - 1) * (diagPolyQ m n).eval s := by
  simpa only [MvPolynomial.eval₂_id, Polynomial.eval₂_id] using
    eval₂_self_numPolyP (RingHom.id ℝ) hn hmn hcop s

/-- Complex diagonal formula $P_{m,n}(s, s) = s^{2n - 1} Q_{m,n}(s)$ for $s \in \mathbb{C}$. -/
theorem eval₂_complex_self_numPolyP {m n : ℕ} (hn : 0 < n) (hmn : n < m)
    (hcop : Nat.Coprime m n) (s : ℂ) : MvPolynomial.eval₂ (algebraMap ℝ ℂ) ![s, s] (numPolyP m n) =
      s ^ (2 * n - 1) * (diagPolyQ m n).eval₂ (algebraMap ℝ ℂ) s :=
  eval₂_self_numPolyP (algebraMap ℝ ℂ) hn hmn hcop s

end DiagonalPolynomial

/-! ### 3. Coefficient Positivity and Exact Degree of `diagPolyQ` and Pieces -/

section PositivityAndDegree

private lemma exists_expE_eq {m n r : ℕ} (hn : 0 < n) (hmn : n < m) (hr : r < m - n) :
    ∃ j ∈ Finset.range (m - 1), (expE m n j).toNat = r := by
  let S := (Finset.Icc 0 ((m : ℤ) - 2)).filter fun k ↦ expE m n k ≤ r
  have hne : S.Nonempty := ⟨0, Finset.mem_filter.mpr
    ⟨Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩, by rw [expE_zero hmn]; exact Int.natCast_nonneg r⟩⟩
  let k := S.max' hne; have hkS := Finset.max'_mem S hne
  have hkIcc := Finset.mem_Icc.mp (Finset.mem_filter.mp hkS).1
  have hfk_le : expE m n k ≤ r := (Finset.mem_filter.mp hkS).2; have hfk_eq : expE m n k = r := by
    rcases eq_or_lt_of_le hkIcc.2 with hkb | hkb
    · have : expE m n k = (m : ℤ) - n - 1 := by
        rw [show k = (m : ℤ) - 2 from hkb, expE_def, ceilL_sub_two hn hmn]; ring
      omega
    · have : (r : ℤ) < expE m n (k + 1) := by
        by_contra hle; have := Finset.le_max' S (k + 1) (Finset.mem_filter.mpr
          ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, not_lt.mp hle⟩); omega
      have : expE m n (k + 1) ≤ expE m n k + 1 := by
        rw [expE_def, expE_def]; have := ceilL_mono m n (by omega : k ≤ k + 1); omega
      omega
  exact ⟨k.toNat, Finset.mem_range.mpr (by omega),
    by rw [Int.toNat_of_nonneg hkIcc.1, hfk_eq, Int.toNat_natCast]⟩

private lemma qTerm_sum_nonneg (N : ℕ) (c : ℕ → ℤ) (e : ℕ → ℕ) (hc : ∀ j < N, 0 ≤ c j) (k : ℕ) :
    0 ≤ (∑ j ∈ Finset.range N, Polynomial.C ((c j : ℤ) : ℝ) * Polynomial.X ^ (e j)).coeff k := by
  rw [Polynomial.finsetSum_coeff]; refine Finset.sum_nonneg fun j hj ↦ ?_
  rw [Polynomial.coeff_C_mul_X_pow]
  split_ifs <;> [exact Int.cast_nonneg (hc j (Finset.mem_range.mp hj)); exact le_rfl]

private lemma qTerm_sum_pos_of_exists {m n k r : ℕ} (hn : 0 < n) (hmn : n < m) (hr : r < m - n)
    (c : ℕ → ℤ) (e : ℕ → ℕ) (hc : ∀ j < m - 1, 0 < c j)
    (he : ∀ j < m - 1, (expE m n j).toNat = r → e j = k) :
    0 < (∑ j ∈ Finset.range (m - 1),
        Polynomial.C ((c j : ℤ) : ℝ) * Polynomial.X ^ (e j)).coeff k := by
  obtain ⟨j₀, hj₀, hje⟩ := exists_expE_eq hn hmn hr; have hj₀_lt := Finset.mem_range.mp hj₀
  rw [Polynomial.finsetSum_coeff, ← Finset.add_sum_erase _ _ hj₀]
  refine add_pos_of_pos_of_nonneg ?_ (Finset.sum_nonneg fun j hj ↦ ?_)
  · simpa [Polynomial.coeff_C_mul_X_pow, he j₀ hj₀_lt hje] using
      Int.cast_pos (R := ℝ).mpr (hc j₀ hj₀_lt)
  · rw [Polynomial.coeff_C_mul_X_pow]; split_ifs
    · exact Int.cast_nonneg (hc j (Finset.mem_range.mp (Finset.mem_of_mem_erase hj))).le
    · exact le_rfl

private lemma qTerm_sum_natDegree_le {N D : ℕ} {c : ℕ → ℝ} {e : ℕ → ℕ} (he : ∀ j < N, e j ≤ D) :
    (∑ j ∈ Finset.range N, Polynomial.C (c j) * Polynomial.X ^ (e j)).natDegree ≤ D :=
  Polynomial.natDegree_sum_le_of_forall_le _ _ fun j hj ↦
    (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (he j (Finset.mem_range.mp hj))

private lemma qTerm_coeff_bounds {m n j : ℕ} (hn : 0 < n) (hmn : n < m) (hcop : Nat.Coprime m n)
    (hj : j < m - 1) : 0 < (j : ℤ) + 1 ∧ 0 < (m : ℤ) - j - 1 ∧
      0 < kappaIdx m n j + 1 ∧ 0 < (m : ℤ) - kappaIdx m n j - 1 := by
  have := Set.mem_Icc.mp (kappaIdx_mem_Icc_of_mem_left (hn.trans hmn) hcop (j := (j : ℤ))
    ⟨by omega, by omega⟩); omega

private lemma expE_toNat_le {m n j : ℕ} (hn : 0 < n) (hmn : n < m) (hj : j < m - 1) :
    (expE m n j).toNat ≤ m - n - 1 := by
  have := expE_le_of_le hn hmn (j := (j : ℤ)) (by omega); omega

/-- Nonnegativity of all coefficients of `qTerm0`--`qTerm4`. -/
theorem coeff_qTerm_nonneg {m n : ℕ} (hn : 0 < n) (hmn : n < m) (hcop : Nat.Coprime m n)
    (k : ℕ) : 0 ≤ (qTerm0 m n).coeff k ∧ 0 ≤ (qTerm1 m n).coeff k ∧
      0 ≤ (qTerm2 m n).coeff k ∧ 0 ≤ (qTerm3 m n).coeff k ∧ 0 ≤ (qTerm4 m n).coeff k := by
  have hb (j : ℕ) (hj : j < m - 1) := qTerm_coeff_bounds hn hmn hcop hj
  exact ⟨by rw [qTerm0_def, Polynomial.coeff_C_mul_X_pow]; split_ifs <;> positivity,
    by rw [qTerm1_def]; exact qTerm_sum_nonneg _ _ _ (fun j hj ↦ mul_nonneg (hb j hj).1.le
      (hb j hj).2.2.1.le) k,
    by rw [qTerm2_def]; exact qTerm_sum_nonneg _ _ _ (fun j hj ↦ mul_nonneg (hb j hj).1.le
      (hb j hj).2.2.2.le) k,
    by rw [qTerm3_def]; exact qTerm_sum_nonneg _ _ _ (fun j hj ↦ mul_nonneg (hb j hj).2.1.le
      (hb j hj).2.2.1.le) k,
    by rw [qTerm4_def]; exact qTerm_sum_nonneg _ _ _ (fun j hj ↦ mul_nonneg (hb j hj).2.1.le
      (hb j hj).2.2.2.le) k⟩

/-- Strict positivity of `(qTerm0 m n).coeff (m - n)` for $0 < m$. -/
theorem coeff_qTerm0_pos {m : ℕ} (hm : 0 < m) (n : ℕ) : 0 < (qTerm0 m n).coeff (m - n) := by
  rw [qTerm0_def, Polynomial.coeff_C_mul_X_pow, ite_eq_left rfl]; positivity

/-- Strict positivity of `(qTerm1 m n).coeff k` for $k < m - n$. -/
theorem coeff_qTerm1_pos_of_lt {m n k : ℕ} (hn : 0 < n) (hmn : n < m) (hcop : Nat.Coprime m n)
    (hk : k < m - n) : 0 < (qTerm1 m n).coeff k := by
  rw [qTerm1_def]; exact qTerm_sum_pos_of_exists hn hmn hk _ _ (fun j hj ↦ mul_pos
    (qTerm_coeff_bounds hn hmn hcop hj).1 (qTerm_coeff_bounds hn hmn hcop hj).2.2.1) fun _ _ h ↦ h

/-- Strict positivity of `(qTerm2 m n).coeff k` for $1 \le k \le m - n$. -/
theorem coeff_qTerm2_pos_of_mem {m n k : ℕ} (hn : 0 < n) (hmn : n < m) (hcop : Nat.Coprime m n)
    (hk1 : 1 ≤ k) (hkm : k ≤ m - n) : 0 < (qTerm2 m n).coeff k := by
  rw [qTerm2_def]; exact qTerm_sum_pos_of_exists hn hmn (r := k - 1) (by omega) _ _ (fun j hj ↦
    mul_pos (qTerm_coeff_bounds hn hmn hcop hj).1
      (qTerm_coeff_bounds hn hmn hcop hj).2.2.2) fun _ _ h ↦ by omega

/-- Strict positivity of `(qTerm3 m n).coeff k` for $m - n \le k \le 2(m - n) - 1$. -/
theorem coeff_qTerm3_pos_of_mem {m n k : ℕ} (hn : 0 < n) (hmn : n < m) (hcop : Nat.Coprime m n)
    (hkm : m - n ≤ k) (hk2 : k ≤ 2 * (m - n) - 1) : 0 < (qTerm3 m n).coeff k := by
  rw [qTerm3_def]; exact qTerm_sum_pos_of_exists hn hmn (r := k - (m - n)) (by omega) _ _
    (fun j hj ↦ mul_pos (qTerm_coeff_bounds hn hmn hcop hj).2.1
      (qTerm_coeff_bounds hn hmn hcop hj).2.2.1) fun _ _ h ↦ by omega

/-- Strict positivity of `(qTerm4 m n).coeff k` for $m - n + 1 \le k \le 2(m - n)$. -/
theorem coeff_qTerm4_pos_of_mem {m n k : ℕ} (hn : 0 < n) (hmn : n < m) (hcop : Nat.Coprime m n)
    (hkm : m - n + 1 ≤ k) (hk2 : k ≤ 2 * (m - n)) : 0 < (qTerm4 m n).coeff k := by
  rw [qTerm4_def]; exact qTerm_sum_pos_of_exists hn hmn (r := k - (m - n) - 1) (by omega) _ _
    (fun j hj ↦ mul_pos (qTerm_coeff_bounds hn hmn hcop hj).2.1
      (qTerm_coeff_bounds hn hmn hcop hj).2.2.2) fun _ _ h ↦ by omega

private lemma natDegree_qTerm_le {m n : ℕ} (hn : 0 < n) (hmn : n < m) :
    (qTerm0 m n).natDegree ≤ m - n ∧ (qTerm1 m n).natDegree ≤ m - n - 1 ∧
      (qTerm2 m n).natDegree ≤ m - n ∧ (qTerm3 m n).natDegree ≤ 2 * (m - n) - 1 ∧
      (qTerm4 m n).natDegree ≤ 2 * (m - n) := ⟨Polynomial.natDegree_C_mul_X_pow_le _ _,
  qTerm_sum_natDegree_le fun _ hj ↦ expE_toNat_le hn hmn hj,
  qTerm_sum_natDegree_le fun j hj ↦ by have := expE_toNat_le hn hmn hj; omega,
  qTerm_sum_natDegree_le fun j hj ↦ by have := expE_toNat_le hn hmn hj; omega,
  qTerm_sum_natDegree_le fun j hj ↦ by have := expE_toNat_le hn hmn hj; omega⟩

/-- Nonnegativity of all coefficients of `diagPolyQ` for coprime $0 < n < m$. -/
theorem coeff_diagPolyQ_nonneg {m n : ℕ} (hn : 0 < n) (hmn : n < m) (hcop : Nat.Coprime m n)
    (k : ℕ) : 0 ≤ (diagPolyQ m n).coeff k := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := coeff_qTerm_nonneg hn hmn hcop k
  rw [diagPolyQ_eq_qTerm hn hmn hcop]; simp only [Polynomial.coeff_add]; linarith

/-- Upper degree bound `(diagPolyQ m n).natDegree ≤ 2 * (m - n)` for coprime $0 < n < m$. -/
theorem natDegree_diagPolyQ_le {m n : ℕ} (hn : 0 < n) (hmn : n < m) (hcop : Nat.Coprime m n) :
    (diagPolyQ m n).natDegree ≤ 2 * (m - n) := by
  obtain ⟨d0, d1, d2, d3, d4⟩ := natDegree_qTerm_le hn hmn; rw [diagPolyQ_eq_qTerm hn hmn hcop]
  have hle (a b : ℝ[X]) (ha : a.natDegree ≤ 2 * (m - n)) (hb : b.natDegree ≤ 2 * (m - n)) :
      (a + b).natDegree ≤ 2 * (m - n) := (Polynomial.natDegree_add_le a b).trans (max_le ha hb)
  exact hle _ _ (hle _ _ (hle _ _ (hle _ _ (d0.trans (by omega)) (d1.trans (by omega)))
    (d2.trans (by omega))) (d3.trans (by omega))) d4

/-- Exact positivity characterization: `(diagPolyQ m n).coeff k > 0 ↔ k ≤ 2 * (m - n)`. -/
theorem coeff_diagPolyQ_pos_iff {m n : ℕ} (hn : 0 < n) (hmn : n < m) (hcop : Nat.Coprime m n)
    (k : ℕ) : 0 < (diagPolyQ m n).coeff k ↔ k ≤ 2 * (m - n) := by
  refine ⟨fun hk ↦ by_contra fun hgt ↦ ?_, fun hk ↦ ?_⟩
  · linarith [Polynomial.coeff_eq_zero_of_natDegree_lt
      ((natDegree_diagPolyQ_le hn hmn hcop).trans_lt (not_le.mp hgt))]
  · obtain ⟨h0, h1, h2, h3, h4⟩ := coeff_qTerm_nonneg hn hmn hcop k
    rw [diagPolyQ_eq_qTerm hn hmn hcop]; simp only [Polynomial.coeff_add]
    rcases lt_trichotomy k (m - n) with hlt | rfl | hgt
    · linarith [coeff_qTerm1_pos_of_lt hn hmn hcop hlt]
    · linarith [coeff_qTerm0_pos (hn.trans hmn) n]
    · linarith [coeff_qTerm4_pos_of_mem hn hmn hcop hgt hk]

/-- Strict positivity of `(diagPolyQ m n).coeff 0` for coprime $0 < n < m$. -/
theorem coeff_diagPolyQ_zero_pos {m n : ℕ} (hn : 0 < n) (hmn : n < m) (hcop : Nat.Coprime m n) :
    0 < (diagPolyQ m n).coeff 0 := (coeff_diagPolyQ_pos_iff hn hmn hcop 0).mpr (Nat.zero_le _)

/-- Exact degree `(diagPolyQ m n).natDegree = 2 * (m - n)` for coprime $0 < n < m$. -/
theorem natDegree_diagPolyQ {m n : ℕ} (hn : 0 < n) (hmn : n < m) (hcop : Nat.Coprime m n) :
    (diagPolyQ m n).natDegree = 2 * (m - n) :=
  le_antisymm (natDegree_diagPolyQ_le hn hmn hcop) (Polynomial.le_natDegree_of_ne_zero
    ((coeff_diagPolyQ_pos_iff hn hmn hcop (2 * (m - n))).mpr le_rfl).ne')

/-- Strict positivity of `(diagPolyQ m n).leadingCoeff` for coprime $0 < n < m$. -/
theorem leadingCoeff_diagPolyQ_pos {m n : ℕ} (hn : 0 < n) (hmn : n < m)
    (hcop : Nat.Coprime m n) : 0 < (diagPolyQ m n).leadingCoeff := by
  rw [Polynomial.leadingCoeff, natDegree_diagPolyQ hn hmn hcop]
  exact (coeff_diagPolyQ_pos_iff hn hmn hcop _).mpr le_rfl

/-- Nonvanishing of `diagPolyQ` for coprime $0 < n < m$. -/
theorem diagPolyQ_ne_zero {m n : ℕ} (hn : 0 < n) (hmn : n < m) (hcop : Nat.Coprime m n) :
    diagPolyQ m n ≠ 0 := fun h0 ↦ lt_irrefl (0 : ℝ) (by
  simpa [h0] using coeff_diagPolyQ_zero_pos hn hmn hcop)

end PositivityAndDegree

/-! ### 4. Palindromic Reversal Identities and Self-Reciprocity -/

section PalindromicSymmetry

private lemma reflect_sum {R ι : Type*} [CommSemiring R] (N : ℕ) (s : Finset ι) (f : ι → R[X]) :
    (∑ i ∈ s, f i).reflect N = ∑ i ∈ s, (f i).reflect N := by
  ext k; simp [Polynomial.coeff_reflect]

/-- Self-reflection `reflect (2 * (m - n)) (qTerm0 m n) = qTerm0 m n` for $n < m$. -/
theorem reflect_qTerm0 {m n : ℕ} (hmn : n < m) :
    (qTerm0 m n).reflect (2 * (m - n)) = qTerm0 m n := by
  rw [qTerm0_def, Polynomial.reflect_C_mul_X_pow, Polynomial.revAt_le (by omega),
    show 2 * (m - n) - (m - n) = m - n by omega]

private lemma reflect_qTerm_sum {m n : ℕ} (hn : 0 < n) (hmn : n < m) (hcop : Nat.Coprime m n)
    (g₁ g₂ : ℕ → ℤ) (δ₁ δ₂ : ℕ) (hg : ∀ i < m - 1, g₁ (m - 2 - i) = g₂ i)
    (hδ : δ₁ + δ₂ = m - n + 1) :
    (∑ j ∈ Finset.range (m - 1), Polynomial.C (((j + 1 : ℤ) * g₁ j : ℤ) : ℝ) *
        Polynomial.X ^ ((expE m n j).toNat + δ₁)).reflect (2 * (m - n)) =
      ∑ i ∈ Finset.range (m - 1), Polynomial.C (((m - i - 1 : ℤ) * g₂ i : ℤ) : ℝ) *
        Polynomial.X ^ ((expE m n i).toNat + δ₂) := by
  have hm : 0 < m := hn.trans hmn; rw [reflect_sum, ← Finset.sum_range_reflect _ (m - 1)]
  refine Finset.sum_congr rfl fun i hi ↦ ?_; rw [Finset.mem_range] at hi
  have := expE_toNat_le hn hmn (j := m - 2 - i) (by omega)
  have := expE_add_symm hm hcop (by omega) (by omega : (i : ℤ) ≤ (m : ℤ) - 2)
  have hsub : ((m - 2 - i : ℕ) : ℤ) = (m : ℤ) - 2 - i := by omega
  have := expE_nonneg hmn (j := (i : ℤ)) (by omega)
  have hEnn2 := expE_nonneg hmn (j := ((m - 2 - i : ℕ) : ℤ)) (by omega); rw [hsub] at hEnn2
  rw [show m - 1 - 1 - i = m - 2 - i by omega, Polynomial.reflect_C_mul_X_pow,
    Polynomial.revAt_le (by omega), hg i hi, hsub,
    show ((m : ℤ) - 2 - i + 1) = (m : ℤ) - i - 1 by ring,
    show 2 * (m - n) - ((expE m n ((m : ℤ) - 2 - i)).toNat + δ₁) = (expE m n i).toNat + δ₂
      by omega]

private lemma kappa_symm_sub {m n i : ℕ} (hn : 0 < n) (hmn : n < m) (hcop : Nat.Coprime m n)
    (hi : i < m - 1) : kappaIdx m n (m - 2 - i : ℕ) + kappaIdx m n i = m - 2 := by
  have h := kappaIdx_add_symm (hn.trans hmn) hcop (by omega) (by omega : (i : ℤ) ≤ (m : ℤ) - 2)
  rw [show ((m - 2 - i : ℕ) : ℤ) = (m : ℤ) - 2 - i by omega]; omega

/-- Reversal pairing $q_1 \leftrightarrow q_4$ for coprime $0 < n < m$. -/
theorem reflect_qTerm1 {m n : ℕ} (hn : 0 < n) (hmn : n < m) (hcop : Nat.Coprime m n) :
    (qTerm1 m n).reflect (2 * (m - n)) = qTerm4 m n := by
  rw [qTerm1_def, qTerm4_def]; simpa only [add_zero, add_assoc] using reflect_qTerm_sum hn hmn hcop
    (fun j ↦ kappaIdx m n j + 1) (fun j ↦ (m : ℤ) - kappaIdx m n j - 1) 0 (m - n + 1)
    (fun i hi ↦ by have := kappa_symm_sub hn hmn hcop hi; omega) (by omega)

/-- Reversal pairing $q_4 \leftrightarrow q_1$ for coprime $0 < n < m$. -/
theorem reflect_qTerm4 {m n : ℕ} (hn : 0 < n) (hmn : n < m) (hcop : Nat.Coprime m n) :
    (qTerm4 m n).reflect (2 * (m - n)) = qTerm1 m n := by
  rw [← reflect_qTerm1 hn hmn hcop, Polynomial.reflect_reflect]

/-- Reversal pairing $q_2 \leftrightarrow q_3$ for coprime $0 < n < m$. -/
theorem reflect_qTerm2 {m n : ℕ} (hn : 0 < n) (hmn : n < m) (hcop : Nat.Coprime m n) :
    (qTerm2 m n).reflect (2 * (m - n)) = qTerm3 m n := by
  rw [qTerm2_def, qTerm3_def]; exact reflect_qTerm_sum hn hmn hcop
    (fun j ↦ (m : ℤ) - kappaIdx m n j - 1) (fun j ↦ kappaIdx m n j + 1) 1 (m - n)
    (fun i hi ↦ by have := kappa_symm_sub hn hmn hcop hi; omega) (by omega)

/-- Reversal pairing $q_3 \leftrightarrow q_2$ for coprime $0 < n < m$. -/
theorem reflect_qTerm3 {m n : ℕ} (hn : 0 < n) (hmn : n < m) (hcop : Nat.Coprime m n) :
    (qTerm3 m n).reflect (2 * (m - n)) = qTerm2 m n := by
  rw [← reflect_qTerm2 hn hmn hcop, Polynomial.reflect_reflect]

/-- Coefficient reversal `(qTerm0 m n).coeff (2 * (m - n) - k) = (qTerm0 m n).coeff k`. -/
theorem coeff_qTerm0_sub {m n k : ℕ} (hmn : n < m) (hk : k ≤ 2 * (m - n)) :
    (qTerm0 m n).coeff (2 * (m - n) - k) = (qTerm0 m n).coeff k := by
  rw [← Polynomial.revAt_le hk, ← Polynomial.coeff_reflect, reflect_qTerm0 hmn]

/-- Coefficient reversal `(qTerm1 m n).coeff (2 * (m - n) - k) = (qTerm4 m n).coeff k`. -/
theorem coeff_qTerm1_sub {m n k : ℕ} (hn : 0 < n) (hmn : n < m) (hcop : Nat.Coprime m n)
    (hk : k ≤ 2 * (m - n)) : (qTerm1 m n).coeff (2 * (m - n) - k) = (qTerm4 m n).coeff k := by
  rw [← Polynomial.revAt_le hk, ← Polynomial.coeff_reflect, reflect_qTerm1 hn hmn hcop]

/-- Coefficient reversal `(qTerm2 m n).coeff (2 * (m - n) - k) = (qTerm3 m n).coeff k`. -/
theorem coeff_qTerm2_sub {m n k : ℕ} (hn : 0 < n) (hmn : n < m) (hcop : Nat.Coprime m n)
    (hk : k ≤ 2 * (m - n)) : (qTerm2 m n).coeff (2 * (m - n) - k) = (qTerm3 m n).coeff k := by
  rw [← Polynomial.revAt_le hk, ← Polynomial.coeff_reflect, reflect_qTerm2 hn hmn hcop]

private lemma eval₂_inv_of_reflect_eq {K : Type*} [Field K] (f : ℝ →+* K) {p q : ℝ[X]}
    {N : ℕ} (href : q.reflect N = p) (hdeg : q.natDegree ≤ N) {s : K} (hs : s ≠ 0) :
    s ^ N * p.eval₂ f s⁻¹ = q.eval₂ f s := by
  rw [mul_comm, ← href]; exact Polynomial.eval₂_inv_reflect_mul_pow q f hs hdeg

/-- Real functional identity $s^{2(m-n)} q_0(s^{-1}) = q_0(s)$ for $s \ne 0$ and $n < m$. -/
theorem eval_inv_qTerm0 {m n : ℕ} (hmn : n < m) {s : ℝ} (hs : s ≠ 0) :
    s ^ (2 * (m - n)) * (qTerm0 m n).eval s⁻¹ = (qTerm0 m n).eval s := by
  simpa only [Polynomial.eval₂_id] using eval₂_inv_of_reflect_eq (RingHom.id ℝ)
    (reflect_qTerm0 hmn) ((Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by omega)) hs

/-- Real functional identity $s^{2(m-n)} q_1(s^{-1}) = q_4(s)$ for $s \ne 0$. -/
theorem eval_inv_qTerm1 {m n : ℕ} (hn : 0 < n) (hmn : n < m) (hcop : Nat.Coprime m n)
    {s : ℝ} (hs : s ≠ 0) : s ^ (2 * (m - n)) * (qTerm1 m n).eval s⁻¹ = (qTerm4 m n).eval s := by
  simpa only [Polynomial.eval₂_id] using eval₂_inv_of_reflect_eq (RingHom.id ℝ)
    (reflect_qTerm4 hn hmn hcop) (natDegree_qTerm_le hn hmn).2.2.2.2 hs

/-- Real functional identity $s^{2(m-n)} q_2(s^{-1}) = q_3(s)$ for $s \ne 0$. -/
theorem eval_inv_qTerm2 {m n : ℕ} (hn : 0 < n) (hmn : n < m) (hcop : Nat.Coprime m n)
    {s : ℝ} (hs : s ≠ 0) : s ^ (2 * (m - n)) * (qTerm2 m n).eval s⁻¹ = (qTerm3 m n).eval s := by
  simpa only [Polynomial.eval₂_id] using eval₂_inv_of_reflect_eq (RingHom.id ℝ)
    (reflect_qTerm3 hn hmn hcop) ((natDegree_qTerm_le hn hmn).2.2.2.1.trans (by omega)) hs

/-- Complex functional identity $s^{2(m-n)} q_0(s^{-1}) = q_0(s)$ for $s \ne 0$ in $\mathbb{C}$. -/
theorem eval₂_complex_inv_qTerm0 {m n : ℕ} (hmn : n < m) {s : ℂ} (hs : s ≠ 0) : s ^ (2 * (m - n)) *
    (qTerm0 m n).eval₂ (algebraMap ℝ ℂ) s⁻¹ = (qTerm0 m n).eval₂ (algebraMap ℝ ℂ) s :=
  eval₂_inv_of_reflect_eq (algebraMap ℝ ℂ) (reflect_qTerm0 hmn)
    ((Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by omega)) hs

/-- Complex functional identity $s^{2(m-n)} q_1(s^{-1}) = q_4(s)$ for $s \ne 0$ in $\mathbb{C}$. -/
theorem eval₂_complex_inv_qTerm1 {m n : ℕ} (hn : 0 < n) (hmn : n < m) (hcop : Nat.Coprime m n)
    {s : ℂ} (hs : s ≠ 0) : s ^ (2 * (m - n)) * (qTerm1 m n).eval₂ (algebraMap ℝ ℂ) s⁻¹ =
      (qTerm4 m n).eval₂ (algebraMap ℝ ℂ) s :=
  eval₂_inv_of_reflect_eq (algebraMap ℝ ℂ) (reflect_qTerm4 hn hmn hcop)
    (natDegree_qTerm_le hn hmn).2.2.2.2 hs

/-- Complex functional identity $s^{2(m-n)} q_2(s^{-1}) = q_3(s)$ for $s \ne 0$ in $\mathbb{C}$. -/
theorem eval₂_complex_inv_qTerm2 {m n : ℕ} (hn : 0 < n) (hmn : n < m) (hcop : Nat.Coprime m n)
    {s : ℂ} (hs : s ≠ 0) : s ^ (2 * (m - n)) * (qTerm2 m n).eval₂ (algebraMap ℝ ℂ) s⁻¹ =
      (qTerm3 m n).eval₂ (algebraMap ℝ ℂ) s :=
  eval₂_inv_of_reflect_eq (algebraMap ℝ ℂ) (reflect_qTerm3 hn hmn hcop)
    ((natDegree_qTerm_le hn hmn).2.2.2.1.trans (by omega)) hs

/-- Self-reflection `reflect (2 * (m - n)) (diagPolyQ m n) = diagPolyQ m n`. -/
theorem reflect_diagPolyQ {m n : ℕ} (hn : 0 < n) (hmn : n < m) (hcop : Nat.Coprime m n) :
    (diagPolyQ m n).reflect (2 * (m - n)) = diagPolyQ m n := by
  rw [diagPolyQ_eq_qTerm hn hmn hcop]
  simp only [Polynomial.reflect_add, reflect_qTerm0 hmn, reflect_qTerm1 hn hmn hcop,
    reflect_qTerm2 hn hmn hcop, reflect_qTerm3 hn hmn hcop, reflect_qTerm4 hn hmn hcop]; abel

/-- Palindromicity (self-reciprocity) of $Q_{m,n} \in \mathbb{R}[X]$ for coprime $0 < n < m$. -/
theorem diagPolyQ_isSelfReciprocal {m n : ℕ} (hn : 0 < n) (hmn : n < m)
    (hcop : Nat.Coprime m n) : (diagPolyQ m n).IsSelfReciprocal := by
  rw [Polynomial.isSelfReciprocal_iff_coeff, natDegree_diagPolyQ hn hmn hcop]; intro k hk
  rw [← Polynomial.revAt_le hk, ← Polynomial.coeff_reflect, reflect_diagPolyQ hn hmn hcop]

/-- Palindromicity of $(Q_{m,n})_{\mathbb{C}} \in \mathbb{C}[X]$ for coprime $0 < n < m$. -/
theorem diagPolyQ_map_complex_isSelfReciprocal {m n : ℕ} (hn : 0 < n) (hmn : n < m)
    (hcop : Nat.Coprime m n) : ((diagPolyQ m n).map (algebraMap ℝ ℂ)).IsSelfReciprocal :=
  PaperLib.Polynomial.IsSelfReciprocal.map_complex (diagPolyQ_isSelfReciprocal hn hmn hcop)

/-- Real palindromic functional equation $Q_{m,n}(s) = s^{2(m-n)} Q_{m,n}(s^{-1})$ for $s \ne 0$. -/
theorem eval_diagPolyQ_eq_pow_mul_eval_inv {m n : ℕ} (hn : 0 < n) (hmn : n < m)
    (hcop : Nat.Coprime m n) {s : ℝ} (hs : s ≠ 0) :
    (diagPolyQ m n).eval s = s ^ (2 * (m - n)) * (diagPolyQ m n).eval s⁻¹ := by
  have h := (diagPolyQ_isSelfReciprocal hn hmn hcop).pow_mul_eval_unit_inv (Units.mk0 s hs)
  rw [natDegree_diagPolyQ hn hmn hcop] at h; exact h.symm

/-- Complex palindromic equation $Q_{m,n}(s) = s^{2(m-n)} Q_{m,n}(s^{-1})$ for $s \ne 0$. -/
theorem eval_diagPolyQ_complex_eq_pow_mul_eval_inv {m n : ℕ} (hn : 0 < n) (hmn : n < m)
    (hcop : Nat.Coprime m n) {s : ℂ} (hs : s ≠ 0) : ((diagPolyQ m n).map (algebraMap ℝ ℂ)).eval s =
      s ^ (2 * (m - n)) * ((diagPolyQ m n).map (algebraMap ℝ ℂ)).eval s⁻¹ := by
  have h := (diagPolyQ_map_complex_isSelfReciprocal hn hmn hcop).pow_mul_eval_unit_inv
    (Units.mk0 s hs); rw [Polynomial.natDegree_map_eq_of_injective (algebraMap ℝ ℂ).injective,
    natDegree_diagPolyQ hn hmn hcop] at h; exact h.symm

end PalindromicSymmetry

/-! ### 5. Root-Location Dichotomy and Punctured-Disk Correspondence -/

section DichotomyAndRoots

/-- Unit-circle vs. punctured-disk/exterior root dichotomy for $Q_{m,n}$. -/
theorem diagPolyQ_dichotomy {m n : ℕ} (hn : 0 < n) (hmn : n < m) (hcop : Nat.Coprime m n) :
    (∀ z ∈ ((diagPolyQ m n).map (algebraMap ℝ ℂ)).roots, ‖z‖ = 1) ∨
      ((∃ z ∈ Metric.ball (0 : ℂ) 1 \ {0}, ((diagPolyQ m n).map (algebraMap ℝ ℂ)).IsRoot z) ∧
        0 < (@Multiset.filter ℂ (· ∈ Metric.ball (0 : ℂ) 1 \ {0}) (Classical.decPred _)
          ((diagPolyQ m n).map (algebraMap ℝ ℂ)).roots).card ∧
        (∃ w : ℂ, 1 < ‖w‖ ∧ ((diagPolyQ m n).map (algebraMap ℝ ℂ)).IsRoot w) ∧
        0 < (((diagPolyQ m n).map (algebraMap ℝ ℂ)).roots.filter fun w : ℂ ↦ 1 < ‖w‖).card) :=
  PaperLib.Polynomial.IsSelfReciprocal.dichotomy_real (diagPolyQ_isSelfReciprocal hn hmn hcop)
    (diagPolyQ_ne_zero hn hmn hcop)

/-- Diagonal zero equivalence for $s \ne 0$: $P_{m,n}(s, s) = 0 \iff Q_{m,n}(s) = 0$. -/
theorem eval₂_complex_self_numPolyP_eq_zero_iff {m n : ℕ} (hn : 0 < n) (hmn : n < m)
    (hcop : Nat.Coprime m n) {s : ℂ} (hs : s ≠ 0) : MvPolynomial.eval₂ (algebraMap ℝ ℂ) ![s, s]
      (numPolyP m n) = 0 ↔ ((diagPolyQ m n).map (algebraMap ℝ ℂ)).IsRoot s := by
  rw [eval₂_complex_self_numPolyP hn hmn hcop s, Polynomial.IsRoot.def, Polynomial.eval_map,
    mul_eq_zero, pow_eq_zero_iff']; simp [hs]

/-- Punctured-unit-disk root correspondence between $P_{m,n}(s, s)$ and $Q_{m,n}(s)$. -/
theorem exists_eval₂_complex_self_numPolyP_puncturedBall_iff {m n : ℕ} (hn : 0 < n)
    (hmn : n < m) (hcop : Nat.Coprime m n) : (∃ s ∈ Metric.ball (0 : ℂ) 1 \ {0},
      MvPolynomial.eval₂ (algebraMap ℝ ℂ) ![s, s] (numPolyP m n) = 0) ↔
      (∃ s ∈ Metric.ball (0 : ℂ) 1 \ {0}, ((diagPolyQ m n).map (algebraMap ℝ ℂ)).IsRoot s) :=
  exists_congr fun _ ↦ and_congr_right fun hs ↦
    eval₂_complex_self_numPolyP_eq_zero_iff hn hmn hcop (by simpa using hs.2)

/-- Inversion duality on complex roots of $Q_{m,n}$ for $s \ne 0$. -/
theorem diagPolyQ_isRoot_inv_iff {m n : ℕ} (hn : 0 < n) (hmn : n < m) (hcop : Nat.Coprime m n)
    {s : ℂ} (hs : s ≠ 0) : ((diagPolyQ m n).map (algebraMap ℝ ℂ)).IsRoot s ↔
      ((diagPolyQ m n).map (algebraMap ℝ ℂ)).IsRoot s⁻¹ :=
  (diagPolyQ_map_complex_isSelfReciprocal hn hmn hcop).isRoot_inv_iff hs

/-- Equivalence between roots of $Q_{m,n}$ in $\mathbb{D}^*$ and $\{1 < \|w\|\}$. -/
theorem diagPolyQ_exists_isRoot_puncturedBall_iff_one_lt {m n : ℕ} (hn : 0 < n) (hmn : n < m)
    (hcop : Nat.Coprime m n) : (∃ z ∈ Metric.ball (0 : ℂ) 1 \ {0},
      ((diagPolyQ m n).map (algebraMap ℝ ℂ)).IsRoot z) ↔
      (∃ w : ℂ, 1 < ‖w‖ ∧ ((diagPolyQ m n).map (algebraMap ℝ ℂ)).IsRoot w) :=
  PaperLib.Polynomial.IsSelfReciprocal.exists_isRoot_puncturedBall_iff_exists_isRoot_one_lt
    (diagPolyQ_map_complex_isSelfReciprocal hn hmn hcop)

/-- Equal root counts of $Q_{m,n}$ in $\{\|z\| < 1\}$ and $\{1 < \|z\|\}$. -/
theorem diagPolyQ_card_roots_lt_one_eq_one_lt {m n : ℕ} (hn : 0 < n) (hmn : n < m)
    (hcop : Nat.Coprime m n) :
    (((diagPolyQ m n).map (algebraMap ℝ ℂ)).roots.filter fun z : ℂ ↦ ‖z‖ < 1).card =
      (((diagPolyQ m n).map (algebraMap ℝ ℂ)).roots.filter fun z : ℂ ↦ 1 < ‖z‖).card :=
  PaperLib.Polynomial.IsSelfReciprocal.card_roots_lt_one_eq_one_lt
    (diagPolyQ_map_complex_isSelfReciprocal hn hmn hcop)

/-- Degree partition $2(m - n) = 2 \#\{\|z\| < 1\} + \#\{\|z\| = 1\}$ for $Q_{m,n}$. -/
theorem diagPolyQ_natDegree_partition {m n : ℕ} (hn : 0 < n) (hmn : n < m)
    (hcop : Nat.Coprime m n) : 2 * (m - n) =
      2 * (((diagPolyQ m n).map (algebraMap ℝ ℂ)).roots.filter fun z : ℂ ↦ ‖z‖ < 1).card +
        (((diagPolyQ m n).map (algebraMap ℝ ℂ)).roots.filter fun z : ℂ ↦ ‖z‖ = 1).card := by
  have hpart :=
    PaperLib.Polynomial.IsSelfReciprocal.natDegree_eq_two_mul_card_lt_one_add_card_eq_one_real
      (diagPolyQ_isSelfReciprocal hn hmn hcop)
  rwa [natDegree_diagPolyQ hn hmn hcop] at hpart

/-- If $Q_{m,n}$ has no unit-circle roots, it has $m - n$ roots in $\mathbb{D}^*$. -/
theorem diagPolyQ_card_roots_puncturedBall_of_no_unitCircle_roots {m n : ℕ} (hn : 0 < n)
    (hmn : n < m) (hcop : Nat.Coprime m n)
    (hno : ∀ z : ℂ, ‖z‖ = 1 → ¬ ((diagPolyQ m n).map (algebraMap ℝ ℂ)).IsRoot z) :
    (@Multiset.filter ℂ (· ∈ Metric.ball (0 : ℂ) 1 \ {0}) (Classical.decPred _)
      ((diagPolyQ m n).map (algebraMap ℝ ℂ)).roots).card = m - n := by
  have hsr := diagPolyQ_map_complex_isSelfReciprocal hn hmn hcop
  have hp0 := Polynomial.map_ne_zero (f := algebraMap ℝ ℂ) (diagPolyQ_ne_zero hn hmn hcop)
  have hcirc : (((diagPolyQ m n).map (algebraMap ℝ ℂ)).roots.filter
      fun z : ℂ ↦ ‖z‖ = 1).card = 0 := by
    rw [Multiset.card_eq_zero, Multiset.filter_eq_nil]
    exact fun z hz hnorm ↦ hno z hnorm ((Polynomial.mem_roots hp0).mp hz)
  have := diagPolyQ_natDegree_partition hn hmn hcop; rw [hcirc, add_zero] at this
  rw [@PaperLib.Polynomial.IsSelfReciprocal.card_roots_mem_puncturedBall_eq_lt_one _ hsr
    (Classical.decPred _)]; omega

end DichotomyAndRoots

/-! ### 6. Concrete Non-Vacuity Witness `(m, n) = (3, 2)` -/

section Witnesses

/-- Explicit closed form $Q_{3,2}(s) = 4 s^2 + 19 s + 4$. -/
theorem diagPolyQ_three_two : diagPolyQ 3 2 = 4 * Polynomial.X ^ 2 + 19 * Polynomial.X + 4 := by
  have hL1 : ceilL 3 2 1 = 2 := by
    simpa using ceilL_sub_two (m := 3) (n := 2) (by decide) (by decide)
  have hk0 : kappaIdx 3 2 0 = 1 := by rw [kappaIdx_def, ceilL_zero (by decide)]; decide
  have hk1 : kappaIdx 3 2 1 = 0 := by rw [kappaIdx_def, hL1]; decide
  have hE1 : expE 3 2 1 = 0 := by rw [expE_def, hL1]; decide
  rw [diagPolyQ_eq_qTerm (by decide) (by decide) (by decide), qTerm0_def, qTerm1_def, qTerm2_def,
    qTerm3_def, qTerm4_def]; simp only [Nat.reduceSub, Finset.sum_range_succ, Finset.range_zero,
    Finset.sum_empty, zero_add, Nat.cast_zero, Nat.cast_one, hk0, hk1,
    expE_zero (m := 3) (n := 2) (by decide), hE1]; norm_num
  simp only [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num,
    show (9 : ℝ) = ((9 : ℕ) : ℝ) by norm_num, Polynomial.C_eq_natCast]; push_cast; ring

/-- Concrete non-vacuity witness at $(m, n) = (3, 2)$. -/
theorem numPolyP_witness_three_two :
    0 < (2 : ℕ) ∧ (2 : ℕ) < 3 ∧ Nat.Coprime 3 2 ∧
      diagPolyQ 3 2 = 4 * Polynomial.X ^ 2 + 19 * Polynomial.X + 4 ∧
      (numPolyP 3 2).support.card = 9 ∧ (numPolyP 3 2).totalDegree = 5 ∧
      (diagPolyQ 3 2).IsSelfReciprocal ∧
      (∃ z ∈ Metric.ball (0 : ℂ) 1 \ {0}, ((diagPolyQ 3 2).map (algebraMap ℝ ℂ)).IsRoot z) ∧
      (∃ z ∈ Metric.ball (0 : ℂ) 1 \ {0},
        MvPolynomial.eval₂ (algebraMap ℝ ℂ) ![z, z] (numPolyP 3 2) = 0) := by
  let x : ℝ := (-19 + Real.sqrt 297) / 8; have hxdef : x = (-19 + Real.sqrt 297) / 8 := rfl
  have hsq : Real.sqrt 297 ^ 2 = 297 := Real.sq_sqrt (by norm_num)
  have hlow : (17 : ℝ) < Real.sqrt 297 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have hhigh : Real.sqrt 297 < 18 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hrx : (diagPolyQ 3 2).eval x = 0 := by
    rw [diagPolyQ_three_two]; simp only [Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_ofNat]
    rw [hxdef]; linear_combination (1 / 16 : ℝ) * hsq
  have hz_mem : (x : ℂ) ∈ Metric.ball (0 : ℂ) 1 \ {0} := ⟨by
    rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_lt]
    exact ⟨by linarith, by linarith⟩, by simp [show x ≠ 0 by linarith]⟩
  have hz_root : ((diagPolyQ 3 2).map (algebraMap ℝ ℂ)).IsRoot (x : ℂ) := by
    simp [Polynomial.IsRoot.def, Polynomial.eval_map, ← Complex.coe_algebraMap, hrx]
  refine ⟨by decide, by decide, by decide, diagPolyQ_three_two,
    support_numPolyP_card (by decide) (by decide) (by decide),
    totalDegree_numPolyP (by decide) (by decide) (by decide),
    diagPolyQ_isSelfReciprocal (by decide) (by decide) (by decide), ⟨(x : ℂ), hz_mem, hz_root⟩,
    (exists_eval₂_complex_self_numPolyP_puncturedBall_iff (m := 3) (n := 2) (by decide)
      (by decide) (by decide)).mpr ⟨(x : ℂ), hz_mem, hz_root⟩⟩

end Witnesses

end Papers.arxiv_2505_20489
