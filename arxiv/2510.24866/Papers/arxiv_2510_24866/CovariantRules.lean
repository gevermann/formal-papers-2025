module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Alminawi, "Covariance of
   Scattering Amplitudes from Counting Carefully", arXiv:2510.24866 (v3),
   https://arxiv.org/abs/2510.24866v3. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_24866.DiagramExpansion
public import Papers.arxiv_2510_24866.CovarianceLinear

import Mathlib.Tactic.Field

/-!
# Covariant Feynman Rules and Closed Formulas (Section 4.2)

Formalization of the covariant Feynman rules $\mathcal{B}_n$ and abstract closed formulas in
Section 4.2 (`counting.tex:1183-1242`) for Mohammad Alminawi, *Covariance of Scattering Amplitudes
from Counting Carefully*, `arXiv:2510.24866v3` (`CC BY 4.0`,
`counting.tex`).

## Main declarations

- **Covariant vertex rules and $\mathcal{B}_n$ (`counting.tex:1188-1190`, `1193-1208`,
  `1199-1203`, `1211-1223`, `1227-1229`)**:
  `tildeC`, `covariantAmplitudeB`, `hPoly`, `leibnizFactor_eq_choose`,
  `refinedCountingCoeff_tildeC_eq_leibniz_hPoly`, `refinedCountingCoeff_tildeC_eq_hPoly`,
  `coeff_hPoly_pow`, `coeff_hPoly_pow_of_le`, `refinedCountingCoeff_tildeC_eq_bell`,
  `covariantAmplitudeB_eq_covariantTensorSum`,
  `covariantAmplitudeB_eq_amputatedAmplitude_of_linear`.
- **Abstract covariant closed formulas (`counting.tex:1234-1242`)**:
  `covariantClosedFormula`, `covariantRefinedFormula`,
  `covariantRefinedFormula_eq_covariantClosedFormula`,
  `covariantClosedFormula_eq_covariantTensorSum`.
-/

public section

namespace Papers.arxiv_2510_24866

/-! ### 1. Covariant Vertex Rules and $\mathcal{B}_n$ (`counting.tex:1188-1242`) -/

section CovariantRules

variable {R : Type*} [CommRing R] [Algebra ℚ R]

omit [Algebra ℚ R] in
/-- Covariant vertex building block $\tilde{c}_i = \Gamma^{(i)} z_1^i$
(`counting.tex:1188-1190`). -/
def tildeC (Γderiv : ℕ → R) (z1 : R) (i : ℕ) : R :=
  Γderiv i * z1 ^ i

omit [Algebra ℚ R] in
/-- Definitional unfolding of `tildeC`. -/
theorem tildeC_def (Γderiv : ℕ → R) (z1 : R) :
    tildeC Γderiv z1 = fun i ↦ Γderiv i * z1 ^ i := by rfl

omit [Algebra ℚ R] in
/-- Applied evaluation of `tildeC`. -/
theorem tildeC_apply (Γderiv : ℕ → R) (z1 : R) (i : ℕ) :
    tildeC Γderiv z1 i = Γderiv i * z1 ^ i := by rfl

/-- The covariant diagram sum $\mathcal{B}_n$ built from `tildeC` (`counting.tex:1193-1196`,
with contact term $\tilde{c}_n$ as in `counting.tex:1199` and vertex shift $\tilde{c}_{i+2}$). -/
noncomputable def covariantAmplitudeB (Γderiv : ℕ → R) (z1 : R) (hz1 : IsUnit z1)
    (hG2 : IsUnit (Γderiv 2)) (n : ℕ) : R :=
  ∑ k ∈ Finset.Icc 1 (n - 2),
    propFactor z1 (Γderiv 2) hz1 hG2 k * refinedCountingCoeff (fun m _ ↦ tildeC Γderiv z1 m) n k

/-- Definitional unfolding of `covariantAmplitudeB`. -/
theorem covariantAmplitudeB_def (Γderiv : ℕ → R) (z1 : R) (hz1 : IsUnit z1)
    (hG2 : IsUnit (Γderiv 2)) (n : ℕ) :
    covariantAmplitudeB Γderiv z1 hz1 hG2 n =
      ∑ k ∈ Finset.Icc 1 (n - 2),
        propFactor z1 (Γderiv 2) hz1 hG2 k *
          refinedCountingCoeff (fun m _ ↦ tildeC Γderiv z1 m) n k := by rfl

/-- At $n = 0$, `covariantAmplitudeB` vanishes. -/
@[simp]
theorem covariantAmplitudeB_zero (Γderiv : ℕ → R) (z1 : R) (hz1 : IsUnit z1)
    (hG2 : IsUnit (Γderiv 2)) : covariantAmplitudeB Γderiv z1 hz1 hG2 0 = 0 := by
  simp [covariantAmplitudeB_def]

/-- At $n = 1$, `covariantAmplitudeB` vanishes. -/
@[simp]
theorem covariantAmplitudeB_one (Γderiv : ℕ → R) (z1 : R) (hz1 : IsUnit z1)
    (hG2 : IsUnit (Γderiv 2)) : covariantAmplitudeB Γderiv z1 hz1 hG2 1 = 0 := by
  simp [covariantAmplitudeB_def]

/-- At $n = 2$, `covariantAmplitudeB` vanishes. -/
@[simp]
theorem covariantAmplitudeB_two (Γderiv : ℕ → R) (z1 : R) (hz1 : IsUnit z1)
    (hG2 : IsUnit (Γderiv 2)) : covariantAmplitudeB Γderiv z1 hz1 hG2 2 = 0 := by
  simp [covariantAmplitudeB_def]

private noncomputable def covGenPoly (v : ℕ → R) (M : ℕ) : Polynomial (Polynomial R) :=
  ∑ i ∈ Finset.Icc 1 M,
    Polynomial.C
      (Polynomial.C (algebraMap ℚ R (((i + 1).factorial : ℚ)⁻¹) * v (i + 2)) *
        (Polynomial.X + 1) ^ (i + 1)) *
      Polynomial.X ^ i

/-- Bivariate covariant generating polynomial $h(X, Y)$ (`counting.tex:1199-1207`),
with the outer $Y^k$ factor stripped:
$\sum_{i=1}^M \frac{\tilde{c}_{i+2}}{(i+1)!} (1 + Y)^{i+1} X^i$. -/
noncomputable def hPoly (Γderiv : ℕ → R) (z1 : R) (M : ℕ) : Polynomial (Polynomial R) :=
  ∑ i ∈ Finset.Icc 1 M,
    Polynomial.C
      (Polynomial.C (algebraMap ℚ R (((i + 1).factorial : ℚ)⁻¹) * tildeC Γderiv z1 (i + 2)) *
        (Polynomial.X + 1) ^ (i + 1)) *
      Polynomial.X ^ i

/-- Definitional unfolding of `hPoly`. -/
theorem hPoly_def (Γderiv : ℕ → R) (z1 : R) (M : ℕ) :
    hPoly Γderiv z1 M =
      ∑ i ∈ Finset.Icc 1 M,
        Polynomial.C
          (Polynomial.C (algebraMap ℚ R (((i + 1).factorial : ℚ)⁻¹) * tildeC Γderiv z1 (i + 2)) *
            (Polynomial.X + 1) ^ (i + 1)) *
          Polynomial.X ^ i := by rfl

private lemma innerY_const_eq (v : ℕ → R) (i : ℕ) :
    (∑ l ∈ Finset.Icc 1 (i + 2),
        Polynomial.C
          (algebraMap ℚ R (((i + 2 - l).factorial * (l - 1).factorial : ℚ)⁻¹) * v (i + 2)) *
          Polynomial.X ^ l) =
      Polynomial.X *
        (Polynomial.C (algebraMap ℚ R (((i + 1).factorial : ℚ)⁻¹) * v (i + 2)) *
          (Polynomial.X + 1) ^ (i + 1)) := by
  have hshift :
      (∑ l ∈ Finset.Icc 1 (i + 2),
          Polynomial.C
            (algebraMap ℚ R (((i + 2 - l).factorial * (l - 1).factorial : ℚ)⁻¹) * v (i + 2)) *
            Polynomial.X ^ l) =
        Polynomial.X * ∑ l ∈ Finset.range (i + 2),
          Polynomial.C
            (algebraMap ℚ R (((i + 1 - l).factorial * l.factorial : ℚ)⁻¹) * v (i + 2)) *
            Polynomial.X ^ l := by
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun l _ ↦ l - 1)
      (fun l hl ↦ Finset.mem_range.mpr (by rw [Finset.mem_Icc] at hl; omega))
      (fun l₁ hl₁ l₂ hl₂ h ↦ by rw [Finset.mem_Icc] at hl₁ hl₂; omega)
      (fun l hl ↦ ⟨l + 1, Finset.mem_Icc.mpr ⟨Nat.succ_pos l,
        by rw [Finset.mem_range] at hl; omega⟩, Nat.add_sub_cancel l 1⟩)
      fun l hl ↦ by
        rw [Finset.mem_Icc] at hl
        obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hl.1
        rw [Nat.add_sub_cancel, show i + 2 - (m + 1) = i + 1 - m by omega, pow_succ']; ring
  rw [hshift]; congr 1; rw [add_pow, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  have hli : l ≤ i + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
  have hch_q : (((i + 1 - l).factorial * l.factorial : ℚ)⁻¹) =
      ((i + 1).factorial : ℚ)⁻¹ * ((i + 1).choose l : ℚ) := by
    have hch : ((i + 1).choose l : ℚ) * (l.factorial : ℚ) * ((i + 1 - l).factorial : ℚ) =
        ((i + 1).factorial : ℚ) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hli
    have h1 : (l.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero l)
    have h2 : ((i + 1 - l).factorial : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (i + 1 - l))
    have h3 : ((i + 1).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    field_simp; linarith
  rw [hch_q, one_pow, mul_one, ← Polynomial.C_eq_natCast (R := R)]
  simp only [map_mul, map_natCast]; ring

private lemma refinedCountingCoeff_const_eq_covGenPoly (v : ℕ → R) (n : ℕ) {k : ℕ}
    (hk : 2 ≤ k) :
    refinedCountingCoeff (fun m _ ↦ v m) n k =
      algebraMap ℚ R ((n.factorial * (k - 2).factorial : ℚ) / (k.factorial : ℚ)) *
        (((covGenPoly v (n - k - 1) ^ k).coeff (n - 2)).coeff (k - 2)) := by
  rw [refinedCountingCoeff_of_two_le _ _ hk]
  have hgen :
      (∑ i ∈ Finset.Icc 1 (n - k - 1),
          Polynomial.C (∑ l ∈ Finset.Icc 1 (i + 2),
            Polynomial.C
              (algebraMap ℚ R (((i + 2 - l).factorial * (l - 1).factorial : ℚ)⁻¹) *
                v (i + 2)) * Polynomial.X ^ l) * Polynomial.X ^ i) =
        Polynomial.C Polynomial.X * covGenPoly v (n - k - 1) := by
    simp_rw [innerY_const_eq]; rw [covGenPoly, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by simp only [map_mul]; ring
  rw [hgen, mul_pow, ← Polynomial.C_pow, Polynomial.coeff_C_mul]
  have hk_le : k ≤ 2 * k - 2 := by omega
  have hk_sub : 2 * k - 2 - k = k - 2 := by omega
  rw [Polynomial.coeff_X_pow_mul', ite_eq_left_iff.mpr (fun h ↦ absurd hk_le h), hk_sub]

/-- Leibniz binomial identity (`counting.tex:1199-1203`): for $2 \le k$,
$\frac{(2k - 2)!}{k!(k - 2)!} = \binom{2k - 2}{k}$. -/
theorem leibnizFactor_eq_choose {k : ℕ} (hk : 2 ≤ k) :
    ((2 * k - 2).factorial : ℚ) / ((k.factorial : ℚ) * ((k - 2).factorial : ℚ)) =
      ((2 * k - 2).choose k : ℚ) := by
  have hch : ((2 * k - 2).choose k : ℚ) * (k.factorial : ℚ) * ((2 * k - 2 - k).factorial : ℚ) =
      ((2 * k - 2).factorial : ℚ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial (by omega : k ≤ 2 * k - 2)
  rw [show 2 * k - 2 - k = k - 2 by omega] at hch
  have h1 : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have h2 : ((k - 2).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (k - 2))
  rw [div_eq_iff (mul_ne_zero h1 h2)]; linarith

/-- Explicit Leibniz reduction of `refinedCountingCoeff (fun m _ ↦ tildeC Γderiv z1 m) n k` to
`hPoly` (`counting.tex:1203`) with binomial factor $\binom{2k - 2}{k}$. -/
theorem refinedCountingCoeff_tildeC_eq_leibniz_hPoly (Γderiv : ℕ → R) (z1 : R)
    {n k : ℕ} (hk : 2 ≤ k) :
    refinedCountingCoeff (fun m _ ↦ tildeC Γderiv z1 m) n k =
      algebraMap ℚ R
          ((n.factorial * (k - 2).factorial : ℚ) /
            ((n - 2).factorial * (2 * k - 2).factorial : ℚ) *
            ((2 * k - 2).choose k : ℚ) *
            ((n - 2).factorial * (k - 2).factorial : ℚ)) *
        (((hPoly Γderiv z1 (n - k - 1) ^ k).coeff (n - 2)).coeff (k - 2)) := by
  rw [refinedCountingCoeff_const_eq_covGenPoly (tildeC Γderiv z1) n hk]
  congr 2; rw [← leibnizFactor_eq_choose hk]
  have h1 : ((n - 2).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - 2))
  have h2 : ((2 * k - 2).factorial : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (2 * k - 2))
  have h3 : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have h4 : ((k - 2).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (k - 2))
  field_simp

/-- Simplified reduction of `refinedCountingCoeff (fun m _ ↦ tildeC Γderiv z1 m) n k` to
`hPoly` (`counting.tex:1199-1207`). -/
theorem refinedCountingCoeff_tildeC_eq_hPoly (Γderiv : ℕ → R) (z1 : R)
    {n k : ℕ} (hk : 2 ≤ k) :
    refinedCountingCoeff (fun m _ ↦ tildeC Γderiv z1 m) n k =
      algebraMap ℚ R ((n.factorial * (k - 2).factorial : ℚ) / (k.factorial : ℚ)) *
        (((hPoly Γderiv z1 (n - k - 1) ^ k).coeff (n - 2)).coeff (k - 2)) :=
  refinedCountingCoeff_const_eq_covGenPoly (tildeC Γderiv z1) n hk

private lemma ordBellPoly_mul_pow_mul_cov {A : Type*} [CommSemiring A] (d p : ℕ) (c r : A)
    (u : ℕ → A) :
    ordBellPoly d p (fun i ↦ c * r ^ i * u i) = c ^ p * r ^ d * ordBellPoly d p u := by
  have hfun : (fun i ↦ c * r ^ i * u i) = fun i ↦ c * (r ^ i * u i) := by ext i; ring
  rw [hfun, ordBellPoly_smul, ordBellPoly_pow_mul]; ring

private lemma ordBellPoly_eq_inv_fac_incomplete (d p : ℕ) (x : ℕ → R) :
    ordBellPoly d p (fun i ↦ algebraMap ℚ R ((i.factorial : ℚ)⁻¹) * x i) =
      algebraMap ℚ R ((p.factorial : ℚ) / (d.factorial : ℚ)) *
        Combinatorics.incompleteBellPoly d p x := by
  rw [Combinatorics.incompleteBellPoly_def, ← mul_assoc, ← map_mul]
  have hd0 : (d.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d)
  have hp0 : (p.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero p)
  have hq : ((p.factorial : ℚ) / (d.factorial : ℚ)) * ((d.factorial : ℚ) / (p.factorial : ℚ)) =
      1 := by field_simp
  rw [hq, map_one, one_mul]

private lemma coeff_covGenPoly_pow (v : ℕ → R) (M p d : ℕ) :
    ((covGenPoly v M) ^ p).coeff d =
      (Polynomial.X + 1) ^ (p + d) *
        Polynomial.C (algebraMap ℚ R ((p.factorial : ℚ) / (d.factorial : ℚ)) *
          Combinatorics.incompleteBellPoly d p
            (fun r ↦ if r ≤ M then algebraMap ℚ R (((r + 1 : ℕ) : ℚ)⁻¹) * v (r + 2) else 0)) := by
  rw [covGenPoly, Polynomial.coeff_pow_sum_Icc]
  let u : ℕ → R := fun r ↦
    if r ≤ M then algebraMap ℚ R (((r + 1 : ℕ) : ℚ)⁻¹) * v (r + 2) else 0
  have hcongr :
      (fun m ↦ if m ≤ M then
          Polynomial.C (algebraMap ℚ R (((m + 1).factorial : ℚ)⁻¹) * v (m + 2)) *
            (Polynomial.X + 1) ^ (m + 1)
        else 0) =
        fun m ↦ (Polynomial.X + 1) * (Polynomial.X + 1) ^ m *
          Polynomial.C (algebraMap ℚ R ((m.factorial : ℚ)⁻¹) * u m) := by
    funext m; by_cases hm : m ≤ M
    · have hfac : (((m + 1).factorial : ℚ)⁻¹) =
          (m.factorial : ℚ)⁻¹ * ((m + 1 : ℕ) : ℚ)⁻¹ := by
        have hm0 : (m.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
        have hm1 : ((m + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
        rw [Nat.factorial_succ]; push_cast; field_simp
      simp only [hm, ↓reduceIte, u, hfac, map_mul, pow_succ']; ring
    · simp [hm, u]
  rw [hcongr, ordBellPoly_mul_pow_mul_cov, ← map_ordBellPoly Polynomial.C,
    ordBellPoly_eq_inv_fac_incomplete, pow_add]

private lemma coeff_covGenPoly_pow_of_le (v : ℕ → R) {M p d : ℕ} (hd : d - p + 1 ≤ M) :
    ((covGenPoly v M) ^ p).coeff d =
      (Polynomial.X + 1) ^ (p + d) *
        Polynomial.C (algebraMap ℚ R ((p.factorial : ℚ) / (d.factorial : ℚ)) *
          Combinatorics.incompleteBellPoly d p
            (fun r ↦ algebraMap ℚ R (((r + 1 : ℕ) : ℚ)⁻¹) * v (r + 2))) := by
  rw [coeff_covGenPoly_pow]
  by_cases hp : p = 0
  · subst hp; cases d <;> simp
  · by_cases hdp : d < p
    · rw [Combinatorics.incompleteBellPoly_eq_zero_of_lt hdp,
        Combinatorics.incompleteBellPoly_eq_zero_of_lt hdp]
    · have hp1 : 1 ≤ p := Nat.pos_of_ne_zero hp
      have hpd : p ≤ d := Nat.le_of_not_lt hdp
      congr 3
      exact Combinatorics.incompleteBellPoly_congr_sub hp1 hpd fun r _ hr ↦ by
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd (show r ≤ M by omega) h)]

/-- Exact polynomial-coefficient formula for `(hPoly Γderiv z1 M) ^ p` (`counting.tex:1211-1219`,
using prefactor `p!` as in the middle expression of `counting.tex:1219`). -/
theorem coeff_hPoly_pow (Γderiv : ℕ → R) (z1 : R) (M p d : ℕ) :
    ((hPoly Γderiv z1 M) ^ p).coeff d =
      (Polynomial.X + 1) ^ (p + d) *
        Polynomial.C (algebraMap ℚ R ((p.factorial : ℚ) / (d.factorial : ℚ)) *
          Combinatorics.incompleteBellPoly d p
            (fun r ↦ if r ≤ M then algebraMap ℚ R (((r + 1 : ℕ) : ℚ)⁻¹) * tildeC Γderiv z1 (r + 2)
              else 0)) :=
  coeff_covGenPoly_pow (tildeC Γderiv z1) M p d

/-- Untruncated polynomial-coefficient formula for `(hPoly Γderiv z1 M) ^ p` when
`d - p + 1 ≤ M` (`counting.tex:1219`, using prefactor `p!`). -/
theorem coeff_hPoly_pow_of_le (Γderiv : ℕ → R) (z1 : R) {M p d : ℕ} (hd : d - p + 1 ≤ M) :
    ((hPoly Γderiv z1 M) ^ p).coeff d =
      (Polynomial.X + 1) ^ (p + d) *
        Polynomial.C (algebraMap ℚ R ((p.factorial : ℚ) / (d.factorial : ℚ)) *
          Combinatorics.incompleteBellPoly d p
            (fun r ↦ algebraMap ℚ R (((r + 1 : ℕ) : ℚ)⁻¹) * tildeC Γderiv z1 (r + 2))) :=
  coeff_covGenPoly_pow_of_le (tildeC Γderiv z1) hd

private lemma refinedCountingCoeff_const_eq (v : ℕ → R) {n k : ℕ}
    (hk1 : 1 ≤ k) (hkn : k ≤ n - 2) :
    refinedCountingCoeff (fun m _ ↦ v m) n k =
      algebraMap ℚ R (((n + k - 2).factorial : ℚ) / ((n - 2).factorial : ℚ)) *
        Combinatorics.incompleteBellPoly (n - 2) k
          (fun r ↦ algebraMap ℚ R (((r + 1 : ℕ) : ℚ)⁻¹) * v (r + 2)) := by
  by_cases hk2 : k = 1
  · subst hk2
    rw [refinedCountingCoeff_one, Combinatorics.incompleteBellPoly_one (by omega : 1 ≤ n - 2),
      show n - 2 + 1 = n - 1 by omega, show n - 2 + 2 = n by omega]
    have hq : (((n - 1).factorial : ℚ) / ((n - 2).factorial : ℚ)) * ((n - 1 : ℕ) : ℚ)⁻¹ = 1 := by
      have hf : ((n - 2).factorial : ℚ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - 2))
      have hne : ((n - 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [show n - 1 = (n - 2) + 1 by omega, Nat.factorial_succ]; push_cast; field_simp
    rw [show n + 1 - 2 = n - 1 by omega, ← mul_assoc, ← map_mul, hq, map_one, one_mul]
  · have hk2' : 2 ≤ k := by omega
    rw [refinedCountingCoeff_const_eq_covGenPoly v n hk2',
      coeff_covGenPoly_pow_of_le v (by omega : (n - 2) - k + 1 ≤ n - k - 1),
      Polynomial.coeff_mul_C, show k + (n - 2) = n + k - 2 by omega,
      Polynomial.coeff_X_add_one_pow, ← mul_assoc]
    have hch : ((n + k - 2).choose (k - 2) : ℚ) * ((k - 2).factorial : ℚ) * (n.factorial : ℚ) =
        ((n + k - 2).factorial : ℚ) := by
      have hnat := Nat.choose_mul_factorial_mul_factorial (by omega : k - 2 ≤ n + k - 2)
      rw [show n + k - 2 - (k - 2) = n by omega] at hnat; exact_mod_cast hnat
    have h1 : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have h2 : ((k - 2).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (k - 2))
    have h3 : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    have h4 : ((n - 2).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - 2))
    have hq : ((n.factorial * (k - 2).factorial : ℚ) / (k.factorial : ℚ)) *
        ((n + k - 2).choose (k - 2) : ℚ) * ((k.factorial : ℚ) / ((n - 2).factorial : ℚ)) =
        ((n + k - 2).factorial : ℚ) / ((n - 2).factorial : ℚ) := by
      have hch_div : ((n + k - 2).choose (k - 2) : ℚ) =
          ((n + k - 2).factorial : ℚ) / (((k - 2).factorial : ℚ) * (n.factorial : ℚ)) := by
        rw [eq_div_iff (mul_ne_zero h2 h3)]; linarith
      rw [hch_div]; field_simp
    have hR : algebraMap ℚ R ((n.factorial * (k - 2).factorial : ℚ) / (k.factorial : ℚ)) *
        ((n + k - 2).choose (k - 2) : R) *
        algebraMap ℚ R ((k.factorial : ℚ) / ((n - 2).factorial : ℚ)) =
        algebraMap ℚ R (((n + k - 2).factorial : ℚ) / ((n - 2).factorial : ℚ)) := by
      rw [← map_natCast (algebraMap ℚ R) ((n + k - 2).choose (k - 2)), ← map_mul, ← map_mul, hq]
    linear_combination
      Combinatorics.incompleteBellPoly (n - 2) k
        (fun r ↦ algebraMap ℚ R (((r + 1 : ℕ) : ℚ)⁻¹) * v (r + 2)) * hR

/-- Bell-polynomial evaluation of `refinedCountingCoeff (fun m _ ↦ tildeC Γderiv z1 m) n k` for
`1 ≤ k ≤ n - 2` (`counting.tex:1223`, using prefactor `k!` rather than `(k + 1)!`). -/
theorem refinedCountingCoeff_tildeC_eq_bell (Γderiv : ℕ → R) (z1 : R)
    {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n - 2) :
    refinedCountingCoeff (fun m _ ↦ tildeC Γderiv z1 m) n k =
      algebraMap ℚ R (((n + k - 2).factorial : ℚ) / ((n - 2).factorial : ℚ)) *
        Combinatorics.incompleteBellPoly (n - 2) k
          (fun r ↦ algebraMap ℚ R (((r + 1 : ℕ) : ℚ)⁻¹) * tildeC Γderiv z1 (r + 2)) :=
  refinedCountingCoeff_const_eq (tildeC Γderiv z1) hk1 hkn

/-- **Main Section 4.2 theorem (`counting.tex:1227-1229`)**:
the covariant-rule amplitude `covariantAmplitudeB` matches `z1 ^ n * covariantTensorSum` for every
`n : ℕ`. -/
theorem covariantAmplitudeB_eq_covariantTensorSum (Γderiv : ℕ → R) (z1 : R)
    (hz1 : IsUnit z1) (hG2 : IsUnit (Γderiv 2)) (n : ℕ) :
    covariantAmplitudeB Γderiv z1 hz1 hG2 n = z1 ^ n * covariantTensorSum Γderiv hG2 n := by
  by_cases hn : 3 ≤ n
  · rw [covariantAmplitudeB_def, covariantTensorSum_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_Icc] at hk
    rw [refinedCountingCoeff_tildeC_eq_bell Γderiv z1 hk.1 hk.2, propFactor_def]
    have hbell :
        Combinatorics.incompleteBellPoly (n - 2) k
            (fun r ↦ algebraMap ℚ R (((r + 1 : ℕ) : ℚ)⁻¹) * tildeC Γderiv z1 (r + 2)) =
          z1 ^ (2 * k + (n - 2)) *
            Combinatorics.incompleteBellPoly (n - 2) k
              (fun r ↦ algebraMap ℚ R (((r + 1 : ℕ) : ℚ)⁻¹) * Γderiv (r + 2)) := by
      have hseq :
          (fun r ↦ algebraMap ℚ R (((r + 1 : ℕ) : ℚ)⁻¹) * tildeC Γderiv z1 (r + 2)) =
            fun r ↦ z1 ^ 2 * (z1 ^ r *
              (algebraMap ℚ R (((r + 1 : ℕ) : ℚ)⁻¹) * Γderiv (r + 2))) := by
        ext r; rw [tildeC_apply, pow_add]; ring
      rw [hseq, Combinatorics.incompleteBellPoly_smul, Combinatorics.incompleteBellPoly_pow_mul,
        ← pow_mul, ← mul_assoc, ← pow_add]
    have hzpow : (↑(hz1.unit⁻¹) : R) ^ (2 * k - 2) * z1 ^ (2 * k + (n - 2)) = z1 ^ n :=
      unit_inv_pow_mul_pow hz1 (by omega)
    rw [hbell]
    calc
      (-1 : R) ^ (k - 1) * (↑(hz1.unit⁻¹) : R) ^ (2 * k - 2) * (↑(hG2.unit⁻¹) : R) ^ (k - 1) *
          (algebraMap ℚ R (((n + k - 2).factorial : ℚ) / ((n - 2).factorial : ℚ)) *
            (z1 ^ (2 * k + (n - 2)) *
              Combinatorics.incompleteBellPoly (n - 2) k
                (fun r ↦ algebraMap ℚ R (((r + 1 : ℕ) : ℚ)⁻¹) * Γderiv (r + 2))))
        = ((↑(hz1.unit⁻¹) : R) ^ (2 * k - 2) * z1 ^ (2 * k + (n - 2))) *
            ((-1 : R) ^ (k - 1) * (↑(hG2.unit⁻¹) : R) ^ (k - 1) *
              algebraMap ℚ R (((n + k - 2).factorial : ℚ) / ((n - 2).factorial : ℚ)) *
              Combinatorics.incompleteBellPoly (n - 2) k
                (fun r ↦ algebraMap ℚ R (((r + 1 : ℕ) : ℚ)⁻¹) * Γderiv (r + 2))) := by ring
      _ = _ := by rw [hzpow]
  · rw [covariantAmplitudeB_def, covariantTensorSum_def, show n - 2 = 0 by omega]; simp

/-- Equivalence between covariant rules `covariantAmplitudeB` and the on-shell amputated
amplitude `amputatedAmplitude` in the linear-redefinition limit (`counting.tex:1229`). -/
theorem covariantAmplitudeB_eq_amputatedAmplitude_of_linear (Γderiv z : ℕ → R)
    (hvac : Γderiv 1 = 0) (hz : ∀ m, 2 ≤ m → z m = 0)
    (hz1 : IsUnit (z 1)) (hG2 : IsUnit (Γderiv 2)) (n : ℕ) :
    covariantAmplitudeB Γderiv (z 1) hz1 hG2 n = amputatedAmplitude Γderiv z hz1 hG2 n := by
  rw [covariantAmplitudeB_eq_covariantTensorSum,
    amputatedAmplitude_of_linear Γderiv z hvac hz hz1 hG2 n]

/-- Abstract covariant closed formula (`counting.tex:1234-1236`, with active upper vertex index
`R_{n-k+1}` at $m = n - k - 1$):
$\sum_{k=1}^{n-2} \Delta^{1-k} \frac{(n+k-2)!}{(n-2)!}
  B_{n-2, k}\!\left(\frac{1}{2} \mathcal{R}_3, \dots\right)$. -/
noncomputable def covariantClosedFormula (Rvertex : ℕ → R) (Δinv : R) (n : ℕ) : R :=
  ∑ k ∈ Finset.Icc 1 (n - 2),
    Δinv ^ (k - 1) * algebraMap ℚ R (((n + k - 2).factorial : ℚ) / ((n - 2).factorial : ℚ)) *
      Combinatorics.incompleteBellPoly (n - 2) k
        (fun m ↦ algebraMap ℚ R (((m + 1 : ℕ) : ℚ)⁻¹) * Rvertex (m + 2))

/-- Definitional unfolding of `covariantClosedFormula`. -/
theorem covariantClosedFormula_def (Rvertex : ℕ → R) (Δinv : R) (n : ℕ) :
    covariantClosedFormula Rvertex Δinv n =
      ∑ k ∈ Finset.Icc 1 (n - 2),
        Δinv ^ (k - 1) * algebraMap ℚ R (((n + k - 2).factorial : ℚ) / ((n - 2).factorial : ℚ)) *
          Combinatorics.incompleteBellPoly (n - 2) k
            (fun m ↦ algebraMap ℚ R (((m + 1 : ℕ) : ℚ)⁻¹) * Rvertex (m + 2)) := by rfl

/-- Abstract refined covariant amplitude formula (`counting.tex:1240-1242`):
$\sum_{k=1}^{n-2} \Delta^{1-k} \mathcal{F}_{n, k}(\mathcal{R})$. -/
noncomputable def covariantRefinedFormula (Rvertex : ℕ → ℕ → R) (Δinv : R) (n : ℕ) : R :=
  ∑ k ∈ Finset.Icc 1 (n - 2), Δinv ^ (k - 1) * refinedCountingCoeff Rvertex n k

/-- Definitional unfolding of `covariantRefinedFormula`. -/
theorem covariantRefinedFormula_def (Rvertex : ℕ → ℕ → R) (Δinv : R) (n : ℕ) :
    covariantRefinedFormula Rvertex Δinv n =
      ∑ k ∈ Finset.Icc 1 (n - 2), Δinv ^ (k - 1) * refinedCountingCoeff Rvertex n k := by rfl

/-- When the covariant vertex rules `Rvertex m l = RvertexSym m` are independent of the off-shell
index `l`, `covariantRefinedFormula` equals `covariantClosedFormula` (`counting.tex:1234-1236`
and `counting.tex:1240-1242`). -/
theorem covariantRefinedFormula_eq_covariantClosedFormula (Rvertex : ℕ → ℕ → R)
    (RvertexSym : ℕ → R) (hR : ∀ m l, Rvertex m l = RvertexSym m) (Δinv : R) (n : ℕ) :
    covariantRefinedFormula Rvertex Δinv n = covariantClosedFormula RvertexSym Δinv n := by
  have hfun : Rvertex = fun m _ ↦ RvertexSym m := funext fun m ↦ funext (hR m)
  subst hfun
  rw [covariantRefinedFormula_def, covariantClosedFormula_def]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Finset.mem_Icc] at hk
  rw [refinedCountingCoeff_const_eq RvertexSym hk.1 hk.2, mul_assoc]

/-- Specializing `covariantClosedFormula` to `Rvertex = Γderiv` and `Δinv = -(↑(hG2.unit⁻¹) : R)`
recovers `covariantTensorSum Γderiv hG2 n`. -/
theorem covariantClosedFormula_eq_covariantTensorSum (Γderiv : ℕ → R)
    (hG2 : IsUnit (Γderiv 2)) (n : ℕ) :
    covariantClosedFormula Γderiv (-(↑(hG2.unit⁻¹) : R)) n = covariantTensorSum Γderiv hG2 n := by
  rw [covariantClosedFormula_def, covariantTensorSum_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [neg_eq_neg_one_mul, mul_pow]

end CovariantRules

end Papers.arxiv_2510_24866
