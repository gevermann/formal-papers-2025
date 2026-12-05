module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Satyajit Sahoo, Narayan Behera,
   "Generalized numerical radius inequalities for certain operator matrices",
   arXiv:2501.06995 (v1), https://arxiv.org/abs/2501.06995. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_06995.Circulant

/-!
# `q`-Numerical Radius Inequalities for Skew, Imaginary, and Imaginary Skew Circulant Operators

This module formalizes Sections 4.4–4.5 of Satyajit Sahoo and Narayan Behera,
*Generalized numerical radius inequalities for certain operator matrices* (`arXiv:2501.06995v1`),
in Lean with standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2501.06995».star_diagPhase_conj_twistedCirculantOp`,
  `Papers.«arxiv-2501.06995».qNumericalRadius_twistedCirculantOp_bounds`,
  `Papers.«arxiv-2501.06995».qNumericalRadius_one_twistedCirculantOp`: unitary diagonal phase
  reduction of `ζ^n`-twisted circulant operator matrices to ordinary circulant operator matrices.
- `Papers.«arxiv-2501.06995».skewCirculantRoot`,
  `Papers.«arxiv-2501.06995».qNumericalRadius_skewCirculantOp_bounds`,
  `Papers.«arxiv-2501.06995».qNumericalRadius_one_skewCirculantOp`,
  `Papers.«arxiv-2501.06995».qNumericalRadius_blockOp_skewCirculant_bounds`: two-sided bounds,
  `q = 1` equality, and `2 × 2` corollary for skew circulant operator matrices.
- `Papers.«arxiv-2501.06995».imagCirculantRoot`,
  `Papers.«arxiv-2501.06995».qNumericalRadius_imagCirculantOp_bounds`,
  `Papers.«arxiv-2501.06995».qNumericalRadius_one_imagCirculantOp`,
  `Papers.«arxiv-2501.06995».qNumericalRadius_blockOp_imagCirculant_bounds`: two-sided bounds,
  `q = 1` equality, and `2 × 2` corollary for imaginary circulant operator matrices.
- `Papers.«arxiv-2501.06995».imagSkewCirculantRoot`,
  `Papers.«arxiv-2501.06995».qNumericalRadius_imagSkewCirculantOp_bounds`,
  `Papers.«arxiv-2501.06995».qNumericalRadius_one_imagSkewCirculantOp`,
  `Papers.«arxiv-2501.06995».qNumericalRadius_blockOp_imagSkewCirculant_bounds`,
  `Papers.«arxiv-2501.06995».erratum_imagSkewCirculantOp_neg_exponent`: two-sided bounds, `q = 1`
  equality, `2 × 2` corollary, and counterexample for imaginary skew circulant operator matrices.

## Source correspondence

- `main.tex`, Section 4:
  - Theorem 4.6 (`\label{Thm2}`, lines 725–761) & `q = 1` remark (line 776):
    `qNumericalRadius_skewCirculantOp_bounds`, `qNumericalRadius_one_skewCirculantOp`.
  - Corollary 4.7 (`\label{Cor_3.2}`, lines 766–774):
    `qNumericalRadius_blockOp_skewCirculant_bounds`.
  - Theorem 4.8 (`\label{Thm3}`, lines 783–820) & `q = 1` remark (line 821):
    `qNumericalRadius_imagCirculantOp_bounds`, `qNumericalRadius_one_imagCirculantOp`.
  - Corollary 4.9 (`\label{Cor_3.3}`, lines 825–834):
    `qNumericalRadius_blockOp_imagCirculant_bounds`.
  - Theorem 4.10 (`\label{Thm4}`, lines 840–867) & `q = 1` remark (line 868):
    `qNumericalRadius_imagSkewCirculantOp_bounds`, `qNumericalRadius_one_imagSkewCirculantOp`,
    and counterexample `erratum_imagSkewCirculantOp_neg_exponent`.
  - Corollary 4.11 (`\label{Cor_3.4}`, lines 873–883):
    `qNumericalRadius_blockOp_imagSkewCirculant_bounds`.

## Formalization notes

- In Theorem 4.5 (line 842), the summand is printed as $(\beta \omega^k)^{1-i} S_i$ with negative
  exponent $1 - i$ instead of $(\beta \omega^k)^{i-1} S_i$ (where $\beta = e^{-\pi i / (2n)}$
  satisfies $\beta^n = -i$, the multiplier below the diagonal of $\mathbb{S}_{\mathrm{scirc}_i}$,
  and Corollary 4.4 uses $S_1 \pm \frac{1-i}{\sqrt{2}} S_2 = S_1 \pm \beta S_2$). With the literal
  negative exponent, both the lower bound and the `q = 1` equality fail; see
  `erratum_imagSkewCirculantOp_neg_exponent`.
-/

public section

open scoped InnerProductSpace ComplexConjugate Matrix

namespace Papers.arxiv_2501_06995

private lemma sup'_fin2_pair {α : Type*} [LinearOrder α] (f : Fin 2 → α) :
    Finset.univ.sup' Finset.univ_nonempty f = max (f 0) (f 1) := by
  refine le_antisymm ?_ ?_
  · refine Finset.sup'_le _ _ fun i _ ↦ ?_
    fin_cases i
    · exact le_max_left _ _
    · exact le_max_right _ _
  · exact max_le (Finset.le_sup' f (Finset.mem_univ 0)) (Finset.le_sup' f (Finset.mem_univ 1))

private lemma fourierRoot_neg_fin_mul {n : ℕ} (hn : 1 ≤ n) (k j : Fin n) :
    (fourierRoot n) ^ (-(((-k).1 * j.1 : ℕ) : ℤ)) = (fourierRoot n) ^ (k.1 * j.1) := by
  have : NeZero n := ⟨by omega⟩
  have hω0 : fourierRoot n ≠ 0 := by
    rw [fourierRoot_def]
    exact Complex.exp_ne_zero _
  by_cases hk0 : k.1 = 0
  · have hk : k = (0 : Fin n) := Fin.ext (by simpa using hk0)
    subst hk
    simp
  · have hval : (-k).1 = n - k.1 := by
      rw [Fin.val_neg, ite_eq_right_iff.mpr (fun h ↦ absurd (congrArg Fin.val h) hk0)]
    have hcast : (-(((-k).1 * j.1 : ℕ) : ℤ)) =
        (n : ℤ) * (-(j.1 : ℤ)) + ((k.1 * j.1 : ℕ) : ℤ) := by
      rw [hval, Nat.cast_mul, Nat.cast_sub k.2.le]
      push_cast
      ring
    rw [hcast, zpow_add₀ hω0, zpow_mul, fourierRoot_zpow_nat hn, one_zpow, one_mul, zpow_natCast]

private lemma sup'_circulant_neg_eq_pos {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {n : ℕ} (hn : 1 ≤ n) (q : ℂ) (S : Fin n → (H →L[ℂ] H)) :
    Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩
        (fun k : Fin n ↦
          qNumericalRadius q
            (∑ j : Fin n, ((fourierRoot n) ^ (-((k.1 * j.1 : ℕ) : ℤ))) • S j)) =
      Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩
        (fun k : Fin n ↦
          qNumericalRadius q (∑ j : Fin n, ((fourierRoot n) ^ (k.1 * j.1)) • S j)) := by
  refine le_antisymm ?_ ?_
  · refine Finset.sup'_le _ _ fun k _ ↦ ?_
    have heq :
        (∑ j : Fin n, ((fourierRoot n) ^ (-((k.1 * j.1 : ℕ) : ℤ))) • S j) =
          ∑ j : Fin n, ((fourierRoot n) ^ ((-k).1 * j.1)) • S j := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← fourierRoot_neg_fin_mul hn (-k) j, neg_neg]
    rw [heq]
    exact Finset.le_sup' (f := fun r : Fin n ↦
      qNumericalRadius q (∑ j : Fin n, ((fourierRoot n) ^ (r.1 * j.1)) • S j))
      (Finset.mem_univ (-k))
  · refine Finset.sup'_le _ _ fun k _ ↦ ?_
    have heq :
        (∑ j : Fin n, ((fourierRoot n) ^ (k.1 * j.1)) • S j) =
          ∑ j : Fin n, ((fourierRoot n) ^ (-(((-k).1 * j.1 : ℕ) : ℤ))) • S j := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [fourierRoot_neg_fin_mul hn k j]
    rw [heq]
    exact Finset.le_sup' (f := fun r : Fin n ↦
      qNumericalRadius q
        (∑ j : Fin n, ((fourierRoot n) ^ (-((r.1 * j.1 : ℕ) : ℤ))) • S j)) (Finset.mem_univ (-k))

/-! ### Section 4.4: General Twisted-Circulant Diagonal Reduction -/

section TwistedCirculantReduction

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

private lemma diagPhase_mem_unitaryGroup_fin (n : ℕ) {ζ : ℂ} (hζ : ‖ζ‖ = 1) :
    (Matrix.diagonal fun j : Fin n ↦ ζ ^ j.1) ∈ Matrix.unitaryGroup (Fin n) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose,
    Matrix.diagonal_mul_diagonal]
  ext i j
  rw [Matrix.diagonal_apply, Matrix.one_apply]
  by_cases hij : i = j
  · subst hij
    have hnorm : ‖ζ ^ i.1‖ = 1 := by rw [norm_pow, hζ, one_pow]
    simp only [↓reduceIte, Pi.star_apply, Complex.star_def, Complex.mul_conj', hnorm, one_pow,
      Complex.ofReal_one]
  · simp [hij]

private lemma fin_sub_val_of_gt {n : ℕ} {i j : Fin n} (hji : j < i) :
    (j - i).1 = n + j.1 - i.1 := by
  have hi : i.1 ≤ n := i.2.le
  rw [Fin.val_sub, Nat.mod_eq_of_lt (by omega)]
  omega

/-- **Unitary diagonal phase reduction for `ζ^n`-twisted circulant operator matrices**: for any
unit-modulus scalar `ζ`, conjugating `twistedCirculantOp (ζ ^ n) S` by the diagonal phase unitary
`Matrix.diagonal (fun j ↦ ζ ^ j.1)` yields `circulantOp (fun j ↦ (ζ ^ j.1) • S j)`. -/
theorem star_diagPhase_conj_twistedCirculantOp {n : ℕ} {ζ : ℂ} (hζ : ‖ζ‖ = 1)
    [CompleteSpace H] (S : Fin n → (H →L[ℂ] H)) :
    star (scalarOpMatrix (H := H) (Matrix.diagonal fun j : Fin n ↦ ζ ^ j.1)) ∘L
        twistedCirculantOp (ζ ^ n) S ∘L
        scalarOpMatrix (H := H) (Matrix.diagonal fun j : Fin n ↦ ζ ^ j.1) =
      circulantOp (fun j : Fin n ↦ (ζ ^ j.1) • S j) := by
  have hstar_mul : ∀ k : ℕ, star (ζ ^ k) * ζ ^ k = 1 := fun k ↦ by
    have hnorm : ‖ζ ^ k‖ = 1 := by rw [norm_pow, hζ, one_pow]
    rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, hnorm, one_pow,
      Complex.ofReal_one]
  rw [twistedCirculantOp_def, circulantOp_def]
  ext x i
  simp only [ContinuousLinearMap.comp_apply, star_scalarOpMatrix, scalarOpMatrix_apply,
    opMatrix_apply, Matrix.conjTranspose_apply, Matrix.diagonal_apply]
  rw [Finset.sum_eq_single i]
  · simp only [↓reduceIte, map_sum, map_smul, Finset.smul_sum, smul_smul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_eq_single j]
    · simp only [↓reduceIte]
      by_cases hij : i ≤ j
      · simp only [hij, ↓reduceIte]
        have hj_split : j.1 = i.1 + (j - i).1 := by
          rw [Fin.sub_val_of_le hij]
          exact (Nat.add_sub_of_le hij).symm
        calc (star (ζ ^ i.1) * ζ ^ j.1) • S (j - i) (x j)
            = ((star (ζ ^ i.1) * ζ ^ i.1) * ζ ^ (j - i).1) • S (j - i) (x j) := by
                conv_lhs => rw [hj_split, pow_add, ← mul_assoc]
          _ = (ζ ^ (j - i).1) • S (j - i) (x j) := by rw [hstar_mul, one_mul]
      · simp only [hij, ↓reduceIte]
        have hji : j < i := lt_of_not_ge hij
        have hnj_split : n + j.1 = i.1 + (j - i).1 := by
          rw [fin_sub_val_of_gt hji]
          omega
        calc (star (ζ ^ i.1) * ζ ^ j.1) • ((ζ ^ n) • S (j - i)) (x j)
            = (star (ζ ^ i.1) * (ζ ^ n * ζ ^ j.1)) • S (j - i) (x j) := by
                simp only [FunLike.coe_smul, Pi.smul_apply, smul_smul]
                ring_nf
          _ = ((star (ζ ^ i.1) * ζ ^ i.1) * ζ ^ (j - i).1) • S (j - i) (x j) := by
                rw [← pow_add, hnj_split, pow_add, ← mul_assoc]
          _ = (ζ ^ (j - i).1) • S (j - i) (x j) := by rw [hstar_mul, one_mul]
    · intro b _ hbj
      simp [hbj.symm]
    · intro hmem
      exact False.elim (hmem (Finset.mem_univ j))
  · intro a _ hai
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hai, star_zero, zero_smul]
  · intro hmem
    exact False.elim (hmem (Finset.mem_univ i))

/-- Two-sided `q`-numerical radius bounds for `twistedCirculantOp (ζ ^ n) S` whenever `‖ζ‖ = 1`
and `1 ≤ n`. -/
theorem qNumericalRadius_twistedCirculantOp_bounds {n : ℕ} (hn : 1 ≤ n) {ζ : ℂ} (hζ : ‖ζ‖ = 1)
    [CompleteSpace H] (hH : 1 < Module.rank ℂ H) {q : ℝ} (hq : q ∈ Set.Ioc 0 1)
    (S : Fin n → (H →L[ℂ] H)) :
    Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩
          (fun k : Fin n ↦
            qNumericalRadius (q : ℂ)
              (∑ j : Fin n, ((ζ * (fourierRoot n) ^ k.1) ^ j.1) • S j)) ≤
        qNumericalRadius (q : ℂ) (twistedCirculantOp (ζ ^ n) S) ∧
      qNumericalRadius (q : ℂ) (twistedCirculantOp (ζ ^ n) S) ≤
        ((q + 2 * Real.sqrt (1 - q ^ 2)) / q) *
          Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩
            (fun k : Fin n ↦
              qNumericalRadius (q : ℂ)
                (∑ j : Fin n, ((ζ * (fourierRoot n) ^ k.1) ^ j.1) • S j)) := by
  have hD := scalarOpMatrix_mem_unitary (H := H) (diagPhase_mem_unitaryGroup_fin n hζ)
  rw [← qNumericalRadius_unitary_conj hD (q : ℂ) (twistedCirculantOp (ζ ^ n) S),
    star_diagPhase_conj_twistedCirculantOp hζ]
  have hb := qNumericalRadius_circulantOp_pos_exp_bounds hn hH hq
    (fun j : Fin n ↦ (ζ ^ j.1) • S j)
  have hsum : ∀ k : Fin n,
      (∑ j : Fin n, ((fourierRoot n) ^ (k.1 * j.1)) • ((ζ ^ j.1) • S j)) =
        ∑ j : Fin n, ((ζ * (fourierRoot n) ^ k.1) ^ j.1) • S j := by
    intro k
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [smul_smul, mul_pow, ← pow_mul, mul_comm (k.1) (j.1),
      mul_comm ((fourierRoot n) ^ (j.1 * k.1))]
  simpa only [hsum] using hb

/-- Classical numerical radius equality (`q = 1`) for `twistedCirculantOp (ζ ^ n) S` (`‖ζ‖ = 1`,
`1 ≤ n`). -/
theorem qNumericalRadius_one_twistedCirculantOp {n : ℕ} (hn : 1 ≤ n) {ζ : ℂ} (hζ : ‖ζ‖ = 1)
    [CompleteSpace H] (S : Fin n → (H →L[ℂ] H)) :
    qNumericalRadius 1 (twistedCirculantOp (ζ ^ n) S) =
      Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩
        (fun k : Fin n ↦
          qNumericalRadius 1
            (∑ j : Fin n, ((ζ * (fourierRoot n) ^ k.1) ^ j.1) • S j)) := by
  have hD := scalarOpMatrix_mem_unitary (H := H) (diagPhase_mem_unitaryGroup_fin n hζ)
  rw [← qNumericalRadius_unitary_conj hD 1 (twistedCirculantOp (ζ ^ n) S),
    star_diagPhase_conj_twistedCirculantOp hζ,
    qNumericalRadius_one_circulantOp hn (fun j : Fin n ↦ (ζ ^ j.1) • S j),
    sup'_circulant_neg_eq_pos hn 1 (fun j : Fin n ↦ (ζ ^ j.1) • S j)]
  congr 1
  ext k
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [smul_smul, mul_pow, ← pow_mul, mul_comm (k.1) (j.1),
    mul_comm ((fourierRoot n) ^ (j.1 * k.1))]

end TwistedCirculantReduction

/-! ### Section 4.5: Skew Circulant, Imaginary Circulant, and Imaginary Skew Circulant Theorems -/

section SkewAndImagCirculant

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The primitive `n`-th root of `-1`: $\sigma = e^{\pi i / n}$. -/
@[expose] noncomputable def skewCirculantRoot (n : ℕ) : ℂ :=
  Complex.exp ((Real.pi : ℂ) * Complex.I / (n : ℂ))

theorem skewCirculantRoot_def (n : ℕ) :
    skewCirculantRoot n = Complex.exp ((Real.pi : ℂ) * Complex.I / (n : ℂ)) :=
  rfl

theorem skewCirculantRoot_norm (n : ℕ) : ‖skewCirculantRoot n‖ = 1 := by
  rw [skewCirculantRoot_def]
  have harg : (Real.pi : ℂ) * Complex.I / (n : ℂ) =
      ((Real.pi / (n : ℝ) : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [harg]
  exact Complex.norm_exp_ofReal_mul_I _

theorem skewCirculantRoot_pow_nat {n : ℕ} (hn : 1 ≤ n) : skewCirculantRoot n ^ n = -1 := by
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [skewCirculantRoot_def, ← Complex.exp_nat_mul, mul_div_cancel₀ _ hn0, Complex.exp_pi_mul_I]

theorem skewCirculantRoot_two : skewCirculantRoot 2 = Complex.I := by
  rw [skewCirculantRoot_def]
  have harg : (Real.pi : ℂ) * Complex.I / ((2 : ℕ) : ℂ) =
      (((Real.pi / 2 : ℝ) : ℂ)) * Complex.I := by
    push_cast; ring
  rw [harg, Complex.exp_mul_I]
  simp

private lemma skewCirculantRoot_inv_fin_rev {n : ℕ} (hn : 1 ≤ n) (k : Fin n) :
    (skewCirculantRoot n * (fourierRoot n) ^ (n - 1 - k.1))⁻¹ =
      skewCirculantRoot n * (fourierRoot n) ^ k.1 := by
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h1 : skewCirculantRoot n * (fourierRoot n) ^ (n - 1 - k.1) =
      Complex.exp (((Real.pi : ℂ) + 2 * (Real.pi : ℂ) * ((n - 1 - k.1 : ℕ) : ℂ)) /
        (n : ℂ) * Complex.I) := by
    rw [skewCirculantRoot_def, fourierRoot_def, ← Complex.exp_nat_mul, ← Complex.exp_add]
    congr 1; ring
  have h2 : skewCirculantRoot n * (fourierRoot n) ^ k.1 =
      Complex.exp (((Real.pi : ℂ) + 2 * (Real.pi : ℂ) * (k.1 : ℂ)) / (n : ℂ) * Complex.I) := by
    rw [skewCirculantRoot_def, fourierRoot_def, ← Complex.exp_nat_mul, ← Complex.exp_add]
    congr 1; ring
  rw [h1, h2, ← Complex.exp_neg]
  have h2pi :
      Complex.exp (((Real.pi : ℂ) + 2 * (Real.pi : ℂ) * (k.1 : ℂ)) / (n : ℂ) * Complex.I) =
        Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I) +
          ((Real.pi : ℂ) + 2 * (Real.pi : ℂ) * (k.1 : ℂ)) / (n : ℂ) * Complex.I) := by
    rw [Complex.exp_add, Complex.exp_neg, Complex.exp_two_pi_mul_I, inv_one, one_mul]
  rw [h2pi]
  congr 1
  have hk_le : k.1 ≤ n - 1 := Nat.le_pred_of_lt k.2
  rw [Nat.cast_sub hk_le, Nat.cast_sub hn]
  push_cast
  field_simp [hn0]
  ring

private lemma sup'_skewCirculant_neg_eq_pos {n : ℕ} (hn : 1 ≤ n) (q : ℂ)
    (S : Fin n → (H →L[ℂ] H)) :
    Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩
        (fun k : Fin n ↦
          qNumericalRadius q
            (∑ j : Fin n,
              ((skewCirculantRoot n * (fourierRoot n) ^ k.1) ^ (-(j.1 : ℤ))) • S j)) =
      Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩
        (fun k : Fin n ↦
          qNumericalRadius q
            (∑ j : Fin n, ((skewCirculantRoot n * (fourierRoot n) ^ k.1) ^ j.1) • S j)) := by
  refine le_antisymm ?_ ?_
  · refine Finset.sup'_le _ _ fun k _ ↦ ?_
    let k' : Fin n := ⟨n - 1 - k.1, by omega⟩
    have heq :
        (∑ j : Fin n,
          ((skewCirculantRoot n * (fourierRoot n) ^ k.1) ^ (-(j.1 : ℤ))) • S j) =
        ∑ j : Fin n, ((skewCirculantRoot n * (fourierRoot n) ^ k'.1) ^ j.1) • S j := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hk_rev : (skewCirculantRoot n * (fourierRoot n) ^ k.1)⁻¹ =
          skewCirculantRoot n * (fourierRoot n) ^ k'.1 := by
        have h := skewCirculantRoot_inv_fin_rev hn k'
        have hk'_val : n - 1 - k'.1 = k.1 := by dsimp only [k']; omega
        rwa [hk'_val] at h
      rw [zpow_neg, zpow_natCast, ← inv_pow, hk_rev]
    rw [heq]
    exact Finset.le_sup' (f := fun r : Fin n ↦
      qNumericalRadius q
        (∑ j : Fin n, ((skewCirculantRoot n * (fourierRoot n) ^ r.1) ^ j.1) • S j))
      (Finset.mem_univ k')
  · refine Finset.sup'_le _ _ fun k _ ↦ ?_
    let k' : Fin n := ⟨n - 1 - k.1, by omega⟩
    have heq :
        (∑ j : Fin n, ((skewCirculantRoot n * (fourierRoot n) ^ k.1) ^ j.1) • S j) =
        ∑ j : Fin n,
          ((skewCirculantRoot n * (fourierRoot n) ^ k'.1) ^ (-(j.1 : ℤ))) • S j := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [zpow_neg, zpow_natCast, ← inv_pow, skewCirculantRoot_inv_fin_rev hn k]
    rw [heq]
    exact Finset.le_sup' (f := fun r : Fin n ↦
      qNumericalRadius q
        (∑ j : Fin n,
          ((skewCirculantRoot n * (fourierRoot n) ^ r.1) ^ (-(j.1 : ℤ))) • S j))
      (Finset.mem_univ k')

/-- **Theorem 4.6 (`\label{Thm2}`)**: Two-sided `q`-numerical radius bounds for `n × n` skew
circulant operator matrices (`1 ≤ n`, `1 < Module.rank ℂ H`, `q ∈ (0, 1]`). -/
theorem qNumericalRadius_skewCirculantOp_bounds {n : ℕ} (hn : 1 ≤ n) [CompleteSpace H]
    (hH : 1 < Module.rank ℂ H) {q : ℝ} (hq : q ∈ Set.Ioc 0 1)
    (S : Fin n → (H →L[ℂ] H)) :
    Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩
          (fun k : Fin n ↦
            qNumericalRadius (q : ℂ)
              (∑ j : Fin n,
                ((skewCirculantRoot n * (fourierRoot n) ^ k.1) ^ (-(j.1 : ℤ))) • S j)) ≤
        qNumericalRadius (q : ℂ) (skewCirculantOp S) ∧
      qNumericalRadius (q : ℂ) (skewCirculantOp S) ≤
        ((q + 2 * Real.sqrt (1 - q ^ 2)) / q) *
          Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩
            (fun k : Fin n ↦
              qNumericalRadius (q : ℂ)
                (∑ j : Fin n,
                  ((skewCirculantRoot n * (fourierRoot n) ^ k.1) ^ (-(j.1 : ℤ))) • S j)) := by
  have hb := qNumericalRadius_twistedCirculantOp_bounds hn (skewCirculantRoot_norm n) hH hq S
  rw [skewCirculantRoot_pow_nat hn, ← skewCirculantOp_def] at hb
  rwa [sup'_skewCirculant_neg_eq_pos hn (q : ℂ) S]

/-- **Classical numerical radius equality (`q = 1`) for skew circulant operator matrices**. -/
theorem qNumericalRadius_one_skewCirculantOp {n : ℕ} (hn : 1 ≤ n) [CompleteSpace H]
    (S : Fin n → (H →L[ℂ] H)) :
    qNumericalRadius 1 (skewCirculantOp S) =
      Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩
        (fun k : Fin n ↦
          qNumericalRadius 1
            (∑ j : Fin n,
              ((skewCirculantRoot n * (fourierRoot n) ^ k.1) ^ (-(j.1 : ℤ))) • S j)) := by
  have heq := qNumericalRadius_one_twistedCirculantOp hn (skewCirculantRoot_norm n) S
  rw [skewCirculantRoot_pow_nat hn, ← skewCirculantOp_def] at heq
  rwa [sup'_skewCirculant_neg_eq_pos hn 1 S]

/-- **Corollary 4.7 (`\label{Cor_3.2}`)**: Two-sided `q`-numerical radius bounds for `2 × 2` skew
circulant block operators `blockOp T S (-S) T`. -/
theorem qNumericalRadius_blockOp_skewCirculant_bounds [CompleteSpace H] (hH : 1 < Module.rank ℂ H)
    {q : ℝ} (hq : q ∈ Set.Ioc 0 1) (T S : H →L[ℂ] H) :
    max (qNumericalRadius (q : ℂ) (T + Complex.I • S))
          (qNumericalRadius (q : ℂ) (T - Complex.I • S)) ≤
        qNumericalRadius (q : ℂ) (ContinuousLinearMap.blockOp T S (-S) T) ∧
      qNumericalRadius (q : ℂ) (ContinuousLinearMap.blockOp T S (-S) T) ≤
        ((q + 2 * Real.sqrt (1 - q ^ 2)) / q) *
          max (qNumericalRadius (q : ℂ) (T + Complex.I • S))
            (qNumericalRadius (q : ℂ) (T - Complex.I • S)) := by
  rw [← piLpFinTwoEquiv_conj_skewCirculantOp T S, qNumericalRadius_linearIsometryEquiv_conj]
  have hb := qNumericalRadius_skewCirculantOp_bounds (n := 2) (by omega) hH hq ![T, S]
  have hmax :
      Finset.univ.sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
          (fun k : Fin 2 ↦
            qNumericalRadius (q : ℂ)
              (∑ j : Fin 2,
                ((skewCirculantRoot 2 * (fourierRoot 2) ^ k.1) ^ (-(j.1 : ℤ))) • ![T, S] j)) =
        max (qNumericalRadius (q : ℂ) (T + Complex.I • S))
          (qNumericalRadius (q : ℂ) (T - Complex.I • S)) := by
    rw [sup'_fin2_pair, max_comm]
    congr 1
    · congr 1
      simp [Fin.sum_univ_two, skewCirculantRoot_two, fourierRoot_two]
    · congr 1
      simp [Fin.sum_univ_two, skewCirculantRoot_two, fourierRoot_two, sub_eq_add_neg]
  rwa [hmax] at hb

/-- The primitive `n`-th root of `i`: $\alpha = e^{\pi i / (2n)}$. -/
@[expose] noncomputable def imagCirculantRoot (n : ℕ) : ℂ :=
  Complex.exp ((Real.pi : ℂ) * Complex.I / (2 * (n : ℂ)))

theorem imagCirculantRoot_def (n : ℕ) :
    imagCirculantRoot n = Complex.exp ((Real.pi : ℂ) * Complex.I / (2 * (n : ℂ))) :=
  rfl

theorem imagCirculantRoot_norm (n : ℕ) : ‖imagCirculantRoot n‖ = 1 := by
  rw [imagCirculantRoot_def]
  have harg : (Real.pi : ℂ) * Complex.I / (2 * (n : ℂ)) =
      ((Real.pi / (2 * (n : ℝ)) : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [harg]
  exact Complex.norm_exp_ofReal_mul_I _

theorem imagCirculantRoot_pow_nat {n : ℕ} (hn : 1 ≤ n) :
    imagCirculantRoot n ^ n = Complex.I := by
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [imagCirculantRoot_def, ← Complex.exp_nat_mul]
  have harg : (n : ℂ) * ((Real.pi : ℂ) * Complex.I / (2 * (n : ℂ))) =
      (((Real.pi / 2 : ℝ) : ℂ)) * Complex.I := by
    push_cast
    field_simp [hn0]
  rw [harg, Complex.exp_mul_I]
  simp

theorem imagCirculantRoot_two :
    imagCirculantRoot 2 = (1 + Complex.I) / (Real.sqrt 2 : ℂ) := by
  rw [imagCirculantRoot_def]
  have harg : (Real.pi : ℂ) * Complex.I / (2 * ((2 : ℕ) : ℂ)) =
      (((Real.pi / 4 : ℝ) : ℂ)) * Complex.I := by
    push_cast; ring
  rw [harg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Real.cos_pi_div_four, Real.sin_pi_div_four]
  have hsqrt : (Real.sqrt 2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  have hsq : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
    norm_num
  push_cast
  field_simp [hsqrt]
  linear_combination (1 + Complex.I) * hsq

/-- **Theorem 4.8 (`\label{Thm3}`)**: Two-sided `q`-numerical radius bounds for `n × n` imaginary
circulant operator matrices (`1 ≤ n`, `1 < Module.rank ℂ H`, `q ∈ (0, 1]`). -/
theorem qNumericalRadius_imagCirculantOp_bounds {n : ℕ} (hn : 1 ≤ n) [CompleteSpace H]
    (hH : 1 < Module.rank ℂ H) {q : ℝ} (hq : q ∈ Set.Ioc 0 1)
    (S : Fin n → (H →L[ℂ] H)) :
    Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩
          (fun k : Fin n ↦
            qNumericalRadius (q : ℂ)
              (∑ j : Fin n, ((imagCirculantRoot n * (fourierRoot n) ^ k.1) ^ j.1) • S j)) ≤
        qNumericalRadius (q : ℂ) (imagCirculantOp S) ∧
      qNumericalRadius (q : ℂ) (imagCirculantOp S) ≤
        ((q + 2 * Real.sqrt (1 - q ^ 2)) / q) *
          Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩
            (fun k : Fin n ↦
              qNumericalRadius (q : ℂ)
                (∑ j : Fin n, ((imagCirculantRoot n * (fourierRoot n) ^ k.1) ^ j.1) • S j)) := by
  have hb := qNumericalRadius_twistedCirculantOp_bounds hn (imagCirculantRoot_norm n) hH hq S
  rwa [imagCirculantRoot_pow_nat hn, ← imagCirculantOp_def] at hb

/-- **Classical numerical radius equality (`q = 1`) for imaginary circulant operator matrices**. -/
theorem qNumericalRadius_one_imagCirculantOp {n : ℕ} (hn : 1 ≤ n) [CompleteSpace H]
    (S : Fin n → (H →L[ℂ] H)) :
    qNumericalRadius 1 (imagCirculantOp S) =
      Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩
        (fun k : Fin n ↦
          qNumericalRadius 1
            (∑ j : Fin n, ((imagCirculantRoot n * (fourierRoot n) ^ k.1) ^ j.1) • S j)) := by
  have heq := qNumericalRadius_one_twistedCirculantOp hn (imagCirculantRoot_norm n) S
  rwa [imagCirculantRoot_pow_nat hn, ← imagCirculantOp_def] at heq

/-- **Corollary 4.9 (`\label{Cor_3.3}`)**: Two-sided `q`-numerical radius bounds for `2 × 2`
imaginary circulant block operators `blockOp S₁ S₂ (Complex.I • S₂) S₁`. -/
theorem qNumericalRadius_blockOp_imagCirculant_bounds [CompleteSpace H] (hH : 1 < Module.rank ℂ H)
    {q : ℝ} (hq : q ∈ Set.Ioc 0 1) (S₁ S₂ : H →L[ℂ] H) :
    max (qNumericalRadius (q : ℂ) (S₁ + ((1 + Complex.I) / (Real.sqrt 2 : ℂ)) • S₂))
          (qNumericalRadius (q : ℂ) (S₁ - ((1 + Complex.I) / (Real.sqrt 2 : ℂ)) • S₂)) ≤
        qNumericalRadius (q : ℂ) (ContinuousLinearMap.blockOp S₁ S₂ (Complex.I • S₂) S₁) ∧
      qNumericalRadius (q : ℂ) (ContinuousLinearMap.blockOp S₁ S₂ (Complex.I • S₂) S₁) ≤
        ((q + 2 * Real.sqrt (1 - q ^ 2)) / q) *
          max (qNumericalRadius (q : ℂ) (S₁ + ((1 + Complex.I) / (Real.sqrt 2 : ℂ)) • S₂))
            (qNumericalRadius (q : ℂ) (S₁ - ((1 + Complex.I) / (Real.sqrt 2 : ℂ)) • S₂)) := by
  rw [← piLpFinTwoEquiv_conj_imagCirculantOp S₁ S₂, qNumericalRadius_linearIsometryEquiv_conj]
  have hb := qNumericalRadius_imagCirculantOp_bounds (n := 2) (by omega) hH hq ![S₁, S₂]
  have hmax :
      Finset.univ.sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
          (fun k : Fin 2 ↦
            qNumericalRadius (q : ℂ)
              (∑ j : Fin 2,
                ((imagCirculantRoot 2 * (fourierRoot 2) ^ k.1) ^ j.1) • ![S₁, S₂] j)) =
        max (qNumericalRadius (q : ℂ) (S₁ + ((1 + Complex.I) / (Real.sqrt 2 : ℂ)) • S₂))
          (qNumericalRadius (q : ℂ) (S₁ - ((1 + Complex.I) / (Real.sqrt 2 : ℂ)) • S₂)) := by
    rw [sup'_fin2_pair]
    congr 1
    · congr 1
      simp [Fin.sum_univ_two, imagCirculantRoot_two, fourierRoot_two]
    · congr 1
      simp [Fin.sum_univ_two, imagCirculantRoot_two, fourierRoot_two, sub_eq_add_neg]
  rwa [hmax] at hb

/-- The primitive `n`-th root of `-i`: $\beta = e^{-\pi i / (2n)}$. -/
@[expose] noncomputable def imagSkewCirculantRoot (n : ℕ) : ℂ :=
  Complex.exp (-(Real.pi : ℂ) * Complex.I / (2 * (n : ℂ)))

theorem imagSkewCirculantRoot_def (n : ℕ) :
    imagSkewCirculantRoot n = Complex.exp (-(Real.pi : ℂ) * Complex.I / (2 * (n : ℂ))) :=
  rfl

theorem imagSkewCirculantRoot_norm (n : ℕ) : ‖imagSkewCirculantRoot n‖ = 1 := by
  rw [imagSkewCirculantRoot_def]
  have harg : -(Real.pi : ℂ) * Complex.I / (2 * (n : ℂ)) =
      ((-Real.pi / (2 * (n : ℝ)) : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [harg]
  exact Complex.norm_exp_ofReal_mul_I _

theorem imagSkewCirculantRoot_pow_nat {n : ℕ} (hn : 1 ≤ n) :
    imagSkewCirculantRoot n ^ n = -Complex.I := by
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [imagSkewCirculantRoot_def, ← Complex.exp_nat_mul]
  have harg : (n : ℂ) * (-(Real.pi : ℂ) * Complex.I / (2 * (n : ℂ))) =
      (((-(Real.pi / 2) : ℝ) : ℂ)) * Complex.I := by
    push_cast
    field_simp [hn0]
  rw [harg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Real.cos_neg, Real.cos_pi_div_two, Real.sin_neg, Real.sin_pi_div_two]
  simp

theorem imagSkewCirculantRoot_two :
    imagSkewCirculantRoot 2 = (1 - Complex.I) / (Real.sqrt 2 : ℂ) := by
  rw [imagSkewCirculantRoot_def]
  have harg : -(Real.pi : ℂ) * Complex.I / (2 * ((2 : ℕ) : ℂ)) =
      (((-(Real.pi / 4) : ℝ) : ℂ)) * Complex.I := by
    push_cast; ring
  rw [harg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Real.cos_neg, Real.cos_pi_div_four, Real.sin_neg, Real.sin_pi_div_four]
  have hsqrt : (Real.sqrt 2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  have hsq : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
    norm_num
  push_cast
  field_simp [hsqrt]
  linear_combination (1 - Complex.I) * hsq

/-- **Theorem 4.10 (`\label{Thm4}`, repaired positive exponent)**: Two-sided `q`-numerical radius
bounds for `n × n` imaginary skew circulant operator matrices (`1 ≤ n`, `1 < Module.rank ℂ H`,
`q ∈ (0, 1]`). -/
theorem qNumericalRadius_imagSkewCirculantOp_bounds {n : ℕ} (hn : 1 ≤ n) [CompleteSpace H]
    (hH : 1 < Module.rank ℂ H) {q : ℝ} (hq : q ∈ Set.Ioc 0 1)
    (S : Fin n → (H →L[ℂ] H)) :
    Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩
          (fun k : Fin n ↦
            qNumericalRadius (q : ℂ)
              (∑ j : Fin n,
                ((imagSkewCirculantRoot n * (fourierRoot n) ^ k.1) ^ j.1) • S j)) ≤
        qNumericalRadius (q : ℂ) (imagSkewCirculantOp S) ∧
      qNumericalRadius (q : ℂ) (imagSkewCirculantOp S) ≤
        ((q + 2 * Real.sqrt (1 - q ^ 2)) / q) *
          Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩
            (fun k : Fin n ↦
              qNumericalRadius (q : ℂ)
                (∑ j : Fin n,
                  ((imagSkewCirculantRoot n * (fourierRoot n) ^ k.1) ^ j.1) • S j)) := by
  have hb := qNumericalRadius_twistedCirculantOp_bounds hn (imagSkewCirculantRoot_norm n) hH hq S
  rwa [imagSkewCirculantRoot_pow_nat hn, ← imagSkewCirculantOp_def] at hb

/-- **Classical numerical radius equality (`q = 1`) for imaginary skew circulant operator
matrices** (with repaired positive exponent). -/
theorem qNumericalRadius_one_imagSkewCirculantOp {n : ℕ} (hn : 1 ≤ n) [CompleteSpace H]
    (S : Fin n → (H →L[ℂ] H)) :
    qNumericalRadius 1 (imagSkewCirculantOp S) =
      Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩
        (fun k : Fin n ↦
          qNumericalRadius 1
            (∑ j : Fin n,
              ((imagSkewCirculantRoot n * (fourierRoot n) ^ k.1) ^ j.1) • S j)) := by
  have heq := qNumericalRadius_one_twistedCirculantOp hn (imagSkewCirculantRoot_norm n) S
  rwa [imagSkewCirculantRoot_pow_nat hn, ← imagSkewCirculantOp_def] at heq

/-- **Corollary 4.11 (`\label{Cor_3.4}`)**: Two-sided `q`-numerical radius bounds for `2 × 2`
imaginary skew circulant block operators `blockOp S₁ S₂ ((-Complex.I) • S₂) S₁`. -/
theorem qNumericalRadius_blockOp_imagSkewCirculant_bounds [CompleteSpace H]
    (hH : 1 < Module.rank ℂ H) {q : ℝ} (hq : q ∈ Set.Ioc 0 1) (S₁ S₂ : H →L[ℂ] H) :
    max (qNumericalRadius (q : ℂ) (S₁ + ((1 - Complex.I) / (Real.sqrt 2 : ℂ)) • S₂))
          (qNumericalRadius (q : ℂ) (S₁ - ((1 - Complex.I) / (Real.sqrt 2 : ℂ)) • S₂)) ≤
        qNumericalRadius (q : ℂ)
          (ContinuousLinearMap.blockOp S₁ S₂ ((-Complex.I) • S₂) S₁) ∧
      qNumericalRadius (q : ℂ)
          (ContinuousLinearMap.blockOp S₁ S₂ ((-Complex.I) • S₂) S₁) ≤
        ((q + 2 * Real.sqrt (1 - q ^ 2)) / q) *
          max (qNumericalRadius (q : ℂ) (S₁ + ((1 - Complex.I) / (Real.sqrt 2 : ℂ)) • S₂))
            (qNumericalRadius (q : ℂ) (S₁ - ((1 - Complex.I) / (Real.sqrt 2 : ℂ)) • S₂)) := by
  rw [← piLpFinTwoEquiv_conj_imagSkewCirculantOp S₁ S₂, qNumericalRadius_linearIsometryEquiv_conj]
  have hb := qNumericalRadius_imagSkewCirculantOp_bounds (n := 2) (by omega) hH hq ![S₁, S₂]
  have hmax :
      Finset.univ.sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
          (fun k : Fin 2 ↦
            qNumericalRadius (q : ℂ)
              (∑ j : Fin 2,
                ((imagSkewCirculantRoot 2 * (fourierRoot 2) ^ k.1) ^ j.1) • ![S₁, S₂] j)) =
        max (qNumericalRadius (q : ℂ) (S₁ + ((1 - Complex.I) / (Real.sqrt 2 : ℂ)) • S₂))
          (qNumericalRadius (q : ℂ) (S₁ - ((1 - Complex.I) / (Real.sqrt 2 : ℂ)) • S₂)) := by
    rw [sup'_fin2_pair]
    congr 1
    · congr 1
      simp [Fin.sum_univ_two, imagSkewCirculantRoot_two, fourierRoot_two]
    · congr 1
      simp [Fin.sum_univ_two, imagSkewCirculantRoot_two, fourierRoot_two, sub_eq_add_neg]
  rwa [hmax] at hb

/-- **Counterexample to the literal negative exponent in Theorem 4.10 (`\label{Thm4}`)**: on
`H = EuclideanSpace ℂ (Fin 2)` at `n = 2`, `q = 1`, and
`S = ![1, ((1 + Complex.I) / √2) • 1]`, we have `w_1(imagSkewCirculantOp S) = 2`, whereas the
un-repaired negative-exponent maximum equals `√2 < 2`. -/
theorem erratum_imagSkewCirculantOp_neg_exponent :
    let H := EuclideanSpace ℂ (Fin 2)
    let μ : ℂ := (1 + Complex.I) / (Real.sqrt 2 : ℂ)
    let S : Fin 2 → (H →L[ℂ] H) := ![1, μ • (1 : H →L[ℂ] H)]
    qNumericalRadius 1 (imagSkewCirculantOp S) = 2 ∧
      Finset.univ.sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
          (fun k : Fin 2 ↦
            qNumericalRadius 1
              (∑ j : Fin 2,
                ((imagSkewCirculantRoot 2 * (fourierRoot 2) ^ k.1) ^ (-(j.1 : ℤ))) • S j)) =
        Real.sqrt 2 ∧
      ¬ (qNumericalRadius 1 (imagSkewCirculantOp S) ≤
          Finset.univ.sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
            (fun k : Fin 2 ↦
              qNumericalRadius 1
                (∑ j : Fin 2,
                  ((imagSkewCirculantRoot 2 * (fourierRoot 2) ^ k.1) ^ (-(j.1 : ℤ))) • S j))) := by
  intro H μ S
  have hH : 1 < Module.rank ℂ H := one_lt_rank_euclideanSpace_of_two_le (d := 2) le_rfl
  have h1 : qNumericalRadius 1 (1 : H →L[ℂ] H) = 1 :=
    (qNumericalRadius_one_op hH norm_one.le).trans norm_one
  have hsqrt : (Real.sqrt 2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  have hsq2 : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have hβ_inv : (imagSkewCirculantRoot 2)⁻¹ = μ := by
    rw [imagSkewCirculantRoot_two]
    dsimp only [μ]
    have hprod : ((1 - Complex.I) / (Real.sqrt 2 : ℂ)) * ((1 + Complex.I) / (Real.sqrt 2 : ℂ)) =
        1 := by
      field_simp [hsqrt]
      calc (1 - Complex.I) * (1 + Complex.I) = 1 - Complex.I ^ 2 := by ring
        _ = 2 := by rw [Complex.I_sq]; norm_num
        _ = (Real.sqrt 2 : ℂ) ^ 2 := hsq2.symm
    exact inv_eq_of_mul_eq_one_right hprod
  have hμ_sq : μ * μ = Complex.I := by
    dsimp only [μ]
    field_simp [hsqrt]
    calc (1 + Complex.I) ^ 2 = 1 + 2 * Complex.I + Complex.I ^ 2 := by ring
      _ = 2 * Complex.I := by rw [Complex.I_sq]; norm_num
      _ = Complex.I * (Real.sqrt 2 : ℂ) ^ 2 := by rw [hsq2]; ring
  have hβ_mul_μ : ((1 - Complex.I) / (Real.sqrt 2 : ℂ)) * μ = 1 := by
    have hne : imagSkewCirculantRoot 2 ≠ 0 := by
      rw [imagSkewCirculantRoot_def]
      exact Complex.exp_ne_zero _
    rw [← imagSkewCirculantRoot_two, ← hβ_inv, mul_inv_cancel₀ hne]
  have hactual : qNumericalRadius 1 (imagSkewCirculantOp S) = 2 := by
    rw [qNumericalRadius_one_imagSkewCirculantOp (n := 2) (by omega) S, sup'_fin2_pair,
      Fin.val_zero, Fin.val_one]
    have hk0 :
        qNumericalRadius 1
          (∑ j : Fin 2, ((imagSkewCirculantRoot 2 * (fourierRoot 2) ^ 0) ^ j.1) • S j) = 2 := by
      have hsum :
          (∑ j : Fin 2, ((imagSkewCirculantRoot 2 * (fourierRoot 2) ^ 0) ^ j.1) • S j) =
            (2 : ℂ) • (1 : H →L[ℂ] H) := by
        simp only [Fin.sum_univ_two, Fin.val_zero, pow_zero, Fin.val_one, pow_one,
          Matrix.cons_val_zero, Matrix.cons_val_one, S, imagSkewCirculantRoot_two, smul_smul]
        rw [mul_one, ← add_smul, hβ_mul_μ]
        norm_num
      rw [hsum, qNumericalRadius_smul, h1]
      norm_num
    have hk1 :
        qNumericalRadius 1
          (∑ j : Fin 2, ((imagSkewCirculantRoot 2 * (fourierRoot 2) ^ 1) ^ j.1) • S j) = 0 := by
      have hsum :
          (∑ j : Fin 2, ((imagSkewCirculantRoot 2 * (fourierRoot 2) ^ 1) ^ j.1) • S j) = 0 := by
        simp only [Fin.sum_univ_two, Fin.val_zero, pow_zero, Fin.val_one, pow_one,
          Matrix.cons_val_zero, Matrix.cons_val_one, S, imagSkewCirculantRoot_two, fourierRoot_two,
          smul_smul]
        rw [← add_smul]
        have h11 : ((1 - Complex.I) / (Real.sqrt 2 : ℂ)) * (-1) * μ = -1 := by
          linear_combination -hβ_mul_μ
        rw [h11, add_neg_cancel, zero_smul]
      rw [hsum, qNumericalRadius_zero]
    rw [hk0, hk1]
    norm_num
  have hbad :
      Finset.univ.sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
          (fun k : Fin 2 ↦
            qNumericalRadius 1
              (∑ j : Fin 2,
                ((imagSkewCirculantRoot 2 * (fourierRoot 2) ^ k.1) ^ (-(j.1 : ℤ))) • S j)) =
        Real.sqrt 2 := by
    rw [sup'_fin2_pair, Fin.val_zero, Fin.val_one]
    have hnorm_p : ‖(1 + Complex.I : ℂ)‖ = Real.sqrt 2 := by
      rw [eq_comm, Real.sqrt_eq_iff_eq_sq (by norm_num) (norm_nonneg _),
        ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp
      norm_num
    have hnorm_m : ‖(1 - Complex.I : ℂ)‖ = Real.sqrt 2 := by
      rw [eq_comm, Real.sqrt_eq_iff_eq_sq (by norm_num) (norm_nonneg _),
        ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp
      norm_num
    have hk0 :
        qNumericalRadius 1
          (∑ j : Fin 2,
            ((imagSkewCirculantRoot 2 * (fourierRoot 2) ^ 0) ^ (-(j.1 : ℤ))) • S j) =
          Real.sqrt 2 := by
      have hsum :
          (∑ j : Fin 2,
            ((imagSkewCirculantRoot 2 * (fourierRoot 2) ^ 0) ^ (-(j.1 : ℤ))) • S j) =
            (1 + Complex.I) • (1 : H →L[ℂ] H) := by
        simp only [Fin.sum_univ_two, Fin.val_zero, pow_zero, Nat.cast_zero, neg_zero, zpow_zero,
          Fin.val_one, Nat.cast_one, zpow_neg_one, Matrix.cons_val_zero, Matrix.cons_val_one, S,
          hβ_inv, smul_smul, hμ_sq, mul_one, one_smul, add_smul]
      rw [hsum, qNumericalRadius_smul, h1, mul_one, hnorm_p]
    have hk1 :
        qNumericalRadius 1
          (∑ j : Fin 2,
            ((imagSkewCirculantRoot 2 * (fourierRoot 2) ^ 1) ^ (-(j.1 : ℤ))) • S j) =
          Real.sqrt 2 := by
      have hsum :
          (∑ j : Fin 2,
            ((imagSkewCirculantRoot 2 * (fourierRoot 2) ^ 1) ^ (-(j.1 : ℤ))) • S j) =
            (1 - Complex.I) • (1 : H →L[ℂ] H) := by
        simp only [Fin.sum_univ_two, Fin.val_zero, Nat.cast_zero, neg_zero, zpow_zero,
          Fin.val_one, pow_one, Nat.cast_one, zpow_neg_one, Matrix.cons_val_zero,
          Matrix.cons_val_one, S, fourierRoot_two, mul_neg_one, inv_neg, hβ_inv, smul_smul,
          neg_mul, hμ_sq, one_smul, add_smul, sub_eq_add_neg]
      rw [hsum, qNumericalRadius_smul, h1, mul_one, hnorm_m]
    rw [hk0, hk1, max_self]
  refine ⟨hactual, hbad, ?_⟩
  rw [hactual, hbad]
  have hlt : Real.sqrt 2 < 2 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  linarith

end SkewAndImagCirculant

end Papers.arxiv_2501_06995
