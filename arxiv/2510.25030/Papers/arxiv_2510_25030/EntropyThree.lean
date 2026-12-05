module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daoji Huang, June Huh, Daniel Soskin,
   Botong Wang, "Bounded ratios for Lorentzian matrices", arXiv:2510.25030,
   https://arxiv.org/abs/2510.25030. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_25030.LowDimExamples
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-! # Optimal Bounding Constants on `BR(𝕃_3^+)` and `Δ_n^+(𝕋_p)`

This module determines the exact optimal bounding constants `f_{𝕃_3^+}(α)` on the three-dimensional
simplicial cone `BR(𝕃_3^+)` and compares them with the piecewise log-linear optimal reduced
bounding constants on the triangular hyperfield matrix sets `Δ_n^+(𝕋_p)` (`p ≥ 0`, `n ≥ 3`,
specialized to `Δ_3^+(𝕋_p)` in v3) from Sections 1 and 4 of *Bounded ratios for Lorentzian
matrices* (`arXiv:2510.25030v3`, `BoundedRatios_revision.tex`):

- On the simplex slice `a α^{23|1} + b α^{13|2} + c α^{12|3}` (`a, b, c ≥ 0`, `a + b + c = 1`),
  inside and on the inscribed circle `a^2 + b^2 + c^2 - 2ab - 2ac - 2bc ≤ 0`, the optimal
  bounding constant equals `1`.
- Outside (and on) the inscribed circle in the region `a ≥ b`, `a ≥ c`, the optimal bounding
  constant is given by the entropy-like formula
  `2 a^a b^b c^c (2a - 1)^{2a - 1} (1 - 2b)^{2b - 1} (1 - 2c)^{2c - 1}`.
- On `Δ_n^+(𝕋_p)` (`n ≥ 3`, `p ≥ 0`) and specifically `Δ_3^+(𝕋_p)`, the optimal reduced bounding
  constant of `offDiagProj (a α^{23|1} + b α^{13|2} + c α^{12|3})` is `2^{ap}` if `a > b + c`,
  `2^{bp}` if `b > a + c`, `2^{cp}` if `c > a + b`, and `2^{p(a + b + c) / 2}` otherwise.

## Main declarations

- `triangleRatioVec`, `entropyOptimalConst`
- `entropyOptimalConst_ge_one`, `entropyOptimalConst_formula`,
  `entropyOptimalConst_eq_one_on_circle`, `entropyOptimalConst_eq_one_of_circle`
- `triangular_p_three_optimalReducedConst_three`, `triangular_p_three_optimalReducedConst`

## Source correspondence

- Section 1, Theorem C (`arXiv:2510.25030v3`, `BoundedRatios_revision.tex`,
  lines 501–513) and Section 4 (lines 1111–1173): `entropyOptimalConst_ge_one`,
  `entropyOptimalConst_eq_one_of_circle`, `entropyOptimalConst_eq_one_on_circle`,
  `entropyOptimalConst_formula`.
- Section 4, Proposition 4.1 (`arXiv:2510.25030v3`, `BoundedRatios_revision.tex`, lines 1177–1209;
  v3 corrects `Δ_n^+(𝕋_p)` to `Δ_3^+(𝕋_p)`, formalized in both
  `triangular_p_three_optimalReducedConst_three` for `n = 3` and
  `triangular_p_three_optimalReducedConst` for general `n ≥ 3`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2510_25030

open Matrix Finset Filter

/-! ### Optimal Constants on `BR(𝕃_3^+)` -/

/-- The nonnegative-combination vector `a α^{23|1} + b α^{13|2} + c α^{12|3}` in `ℝ^6`. -/
noncomputable def triangleRatioVec (a b c : ℝ) : UpperIndex 3 → ℝ :=
  a • triangularRatio (1 : Fin 3) 2 0 + b • triangularRatio 0 2 1 + c • triangularRatio 0 1 2

lemma triangleRatioVec_def (a b c : ℝ) :
    triangleRatioVec a b c =
      a • triangularRatio (1 : Fin 3) 2 0 + b • triangularRatio 0 2 1 +
        c • triangularRatio 0 1 2 := by
  rfl

/-- The optimal bounding constant
`f(a, b, c) := f_{𝕃_3^+}(a α^{23|1} + b α^{13|2} + c α^{12|3})`. -/
noncomputable def entropyOptimalConst (a b c : ℝ) : ℝ :=
  optimalConst (posLorentzianSet 3) (triangleRatioVec a b c)

lemma entropyOptimalConst_def (a b c : ℝ) :
    entropyOptimalConst a b c = optimalConst (posLorentzianSet 3) (triangleRatioVec a b c) := by
  rfl

private lemma triangleRatioVec_mem_boundedRatios {a b c : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    triangleRatioVec a b c ∈ boundedRatios (posLorentzianSet 3) := by
  rw [boundedRatios_posLorentzian_three, SetLike.mem_coe, triangleRatioVec_def]
  let S : Set (UpperIndex 3 → ℝ) :=
    { triangularRatio (1 : Fin 3) 2 0, triangularRatio 0 2 1, triangularRatio 0 1 2 }
  exact (PointedCone.hull ℝ S).add_mem
    ((PointedCone.hull ℝ S).add_mem
      ((PointedCone.hull ℝ S).smul_mem ha (PointedCone.subset_hull (by simp [S])))
      ((PointedCone.hull ℝ S).smul_mem hb (PointedCone.subset_hull (by simp [S]))))
    ((PointedCone.hull ℝ S).smul_mem hc (PointedCone.subset_hull (by simp [S])))

/-- Evaluating at the all-ones matrix in `𝕃_3^+` yields `1 ≤ f(a, b, c)` for `a, b, c ≥ 0`. -/
theorem entropyOptimalConst_ge_one {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    1 ≤ entropyOptimalConst a b c := by
  obtain ⟨J, hJ_mem, _, hJ_mon⟩ := exists_mem_posLorentzianSet_diag_one_ratioMonomial_one 3
  calc
    (1 : ℝ) = ratioMonomial J (triangleRatioVec a b c) := (hJ_mon _).symm
    _ ≤ entropyOptimalConst a b c :=
      ratioMonomial_le_optimalConst (triangleRatioVec_mem_boundedRatios ha hb hc) hJ_mem

private lemma triangleRatioVec_balanced (a b c : ℝ) (i : Fin 3) :
    2 * triangleRatioVec a b c (UpperIndex.ofPair i i) =
      - ∑ j ∈ Finset.univ.erase i, triangleRatioVec a b c (UpperIndex.ofPair i j) := by
  have h1 := triangularRatio_three_balanced (by decide : (1 : Fin 3) ≠ 2)
    (by decide : (1 : Fin 3) ≠ 0) (by decide : (2 : Fin 3) ≠ 0) i
  have h2 := triangularRatio_three_balanced (by decide : (0 : Fin 3) ≠ 2)
    (by decide : (0 : Fin 3) ≠ 1) (by decide : (2 : Fin 3) ≠ 1) i
  have h3 := triangularRatio_three_balanced (by decide : (0 : Fin 3) ≠ 1)
    (by decide : (0 : Fin 3) ≠ 2) (by decide : (1 : Fin 3) ≠ 2) i
  simp only [triangleRatioVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
    ← Finset.mul_sum]
  linear_combination a * h1 + b * h2 + c * h3

private lemma entropyOptimalConst_eq_optimalReducedConst (a b c : ℝ) :
    entropyOptimalConst a b c =
      optimalReducedConst (posLorentzianSet 3) (offDiagProj (triangleRatioVec a b c)) := by
  have hlift : liftReducedRatio (offDiagProj (triangleRatioVec a b c)) = triangleRatioVec a b c :=
    liftReducedRatio_offDiagProj (triangleRatioVec_balanced a b c)
  conv_lhs =>
    rw [entropyOptimalConst, ← hlift, optimalConst_liftReducedRatio (posLorentzianSet_pos 3)
      (fun _ hc _ hp ↦ scaleMatrix_mem_posLorentzianSet hc hp)]

private lemma offDiagProj_triangleRatioVec_eval (a b c : ℝ) (e : StrictUpperIndex 3) :
    offDiagProj (triangleRatioVec a b c) e =
      a * (if e = ⟨(1, 2), by decide⟩ then 1 else -1) +
      b * (if e = ⟨(0, 2), by decide⟩ then 1 else -1) +
      c * (if e = ⟨(0, 1), by decide⟩ then 1 else -1) := by
  simp only [triangleRatioVec, offDiagProj_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [← offDiagProj_apply (triangularRatio (1 : Fin 3) 2 0),
    ← offDiagProj_apply (triangularRatio (0 : Fin 3) 2 1),
    ← offDiagProj_apply (triangularRatio (0 : Fin 3) 1 2),
    (offDiagProj_triangular_three e).1, (offDiagProj_triangular_three e).2.1,
    (offDiagProj_triangular_three e).2.2]

private lemma reducedMonomial_triangleRatioVec (p : Matrix (Fin 3) (Fin 3) ℝ) (a b c : ℝ) :
    reducedMonomial p (offDiagProj (triangleRatioVec a b c)) =
      (p 0 1) ^ (c - a - b) * (p 0 2) ^ (b - a - c) * (p 1 2) ^ (a - b - c) := by
  rw [reducedMonomial_three_eq, offDiagProj_triangleRatioVec_eval,
    offDiagProj_triangleRatioVec_eval, offDiagProj_triangleRatioVec_eval]
  have h01_12 : (⟨(0, 1), by decide⟩ : StrictUpperIndex 3) ≠ ⟨(1, 2), by decide⟩ := by decide
  have h01_02 : (⟨(0, 1), by decide⟩ : StrictUpperIndex 3) ≠ ⟨(0, 2), by decide⟩ := by decide
  have h02_12 : (⟨(0, 2), by decide⟩ : StrictUpperIndex 3) ≠ ⟨(1, 2), by decide⟩ := by decide
  simp only [h01_12, h01_02, h02_12, h01_12.symm, h01_02.symm, h02_12.symm, ↓reduceIte]
  ring_nf

private lemma entropyOptimalConst_perm (σ : Fin 3 → Fin 3) (a b c a' b' c' : ℝ)
    (hmono : ∀ (x y z x' y' z' : ℝ), (x = a ∧ y = b ∧ z = c ∧ x' = a' ∧ y' = b' ∧ z' = c') ∨
        (x = a' ∧ y = b' ∧ z = c' ∧ x' = a ∧ y' = b ∧ z' = c) →
      ∀ p : Matrix (Fin 3) (Fin 3) ℝ, p.IsSymm →
        reducedMonomial (p.submatrix σ σ) (offDiagProj (triangleRatioVec x y z)) =
          reducedMonomial p (offDiagProj (triangleRatioVec x' y' z'))) :
    entropyOptimalConst a b c = entropyOptimalConst a' b' c' := by
  rw [entropyOptimalConst_eq_optimalReducedConst, entropyOptimalConst_eq_optimalReducedConst,
    optimalReducedConst_def, optimalReducedConst_def]
  congr 1; ext C; simp only [Set.mem_ofPred_eq, and_congr_right_iff]; intro _
  have hstep : ∀ (x y z x' y' z' : ℝ),
      ((x = a ∧ y = b ∧ z = c ∧ x' = a' ∧ y' = b' ∧ z' = c') ∨
        (x = a' ∧ y = b' ∧ z = c' ∧ x' = a ∧ y' = b ∧ z' = c)) →
      (∀ p ∈ posLorentzianSet 3, (∀ i, p i i = 1) →
        reducedMonomial p (offDiagProj (triangleRatioVec x y z)) ≤ C) →
      ∀ p ∈ posLorentzianSet 3, (∀ i, p i i = 1) →
        reducedMonomial p (offDiagProj (triangleRatioVec x' y' z')) ≤ C := by
    intro x y z x' y' z' hcase hb p hp hdiag
    have h1 := hb (p.submatrix σ σ) (hp.submatrix σ) (fun i ↦ by fin_cases i <;> simp [hdiag])
    rwa [hmono x y z x' y' z' hcase p hp.1.isSymm] at h1
  exact ⟨hstep a b c a' b' c' (Or.inl ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩),
    hstep a' b' c' a b c (Or.inr ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩)⟩

private lemma entropyOptimalConst_swap_bc (a b c : ℝ) :
    entropyOptimalConst a b c = entropyOptimalConst a c b := by
  let σ : Fin 3 → Fin 3 := ![0, 2, 1]
  have h0 : σ 0 = 0 := rfl; have h1 : σ 1 = 2 := rfl; have h2 : σ 2 = 1 := rfl
  refine entropyOptimalConst_perm σ a b c a c b fun x y z x' y' z' hc p hs ↦ ?_
  rw [reducedMonomial_triangleRatioVec, reducedMonomial_triangleRatioVec]
  simp only [submatrix_apply, h0, h1, h2, hs.apply 1 2]
  rcases hc with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ <;> ring_nf

private lemma entropyOptimalConst_swap_ab (a b c : ℝ) :
    entropyOptimalConst a b c = entropyOptimalConst b a c := by
  let σ : Fin 3 → Fin 3 := ![1, 0, 2]
  have h0 : σ 0 = 1 := rfl; have h1 : σ 1 = 0 := rfl; have h2 : σ 2 = 2 := rfl
  refine entropyOptimalConst_perm σ a b c b a c fun x y z x' y' z' hc p hs ↦ ?_
  rw [reducedMonomial_triangleRatioVec, reducedMonomial_triangleRatioVec]
  simp only [submatrix_apply, h0, h1, h2, hs.apply 0 1]
  rcases hc with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ <;> ring_nf

private noncomputable def entropyFormula (a b c : ℝ) : ℝ :=
  2 * a ^ a * b ^ b * c ^ c *
    (2 * a - 1) ^ (2 * a - 1) * (1 - 2 * b) ^ (2 * b - 1) * (1 - 2 * c) ^ (2 * c - 1)

private lemma log_rpow3_eq {x y z p q r : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    Real.log (x ^ p * y ^ q * z ^ r) = p * Real.log x + q * Real.log y + r * Real.log z := by
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_rpow hx, Real.log_rpow hy, Real.log_rpow hz]

private lemma weighted_amgm3_le_one {p q r u₁ u₂ u₃ : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r)
    (hu₁ : 0 < u₁) (hu₂ : 0 < u₂) (hu₃ : 0 < u₃) (hmean : p * u₁ + q * u₂ + r * u₃ ≤ p + q + r) :
    u₁ ^ p * u₂ ^ q * u₃ ^ r ≤ 1 := by
  rw [← Real.exp_log (by positivity : 0 < u₁ ^ p * u₂ ^ q * u₃ ^ r), ← Real.exp_zero]
  refine Real.exp_le_exp.mpr ?_; rw [log_rpow3_eq hu₁ hu₂ hu₃]
  have h1 := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hu₁) hp
  have h2 := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hu₂) hq
  have h3 := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hu₃) hr
  linarith [show p * (u₁ - 1) + q * (u₂ - 1) + r * (u₃ - 1) =
    (p * u₁ + q * u₂ + r * u₃) - (p + q + r) by ring]

private lemma entropyFormula_bounds {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hsum : a + b + c = 1) (hdisc : 0 ≤ a ^ 2 + b ^ 2 + c ^ 2 - 2 * a * b - 2 * a * c - 2 * b * c)
    (hba : b ≤ a) (hca : c ≤ a) :
    1 / 2 ≤ a ∧ a ≤ 1 ∧ b ≤ 1 / 2 ∧ c ≤ 1 / 2 ∧
      (2 * a - 1) ^ 2 - 4 * b * c =
        a ^ 2 + b ^ 2 + c ^ 2 - 2 * a * b - 2 * a * c - 2 * b * c := by
  have hquad : (2 * a - 1) ^ 2 - 4 * b * c =
      a ^ 2 + b ^ 2 + c ^ 2 - 2 * a * b - 2 * a * c - 2 * b * c := by
    linear_combination (3 * a - b - c - 1) * hsum
  have ha_ge : 1 / 2 ≤ a := by
    by_contra hlt; push Not at hlt
    have h1 : 0 < 1 - 2 * a := by linarith
    have h2 : 1 - 2 * a ≤ b := by linarith
    have h3 : 1 - 2 * a ≤ c := by linarith
    nlinarith
  exact ⟨ha_ge, by linarith, by linarith, by linarith, hquad⟩

private lemma entropyFormula_pos {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hsum : a + b + c = 1) (hdisc : 0 ≤ a ^ 2 + b ^ 2 + c ^ 2 - 2 * a * b - 2 * a * c - 2 * b * c)
    (hba : b ≤ a) (hca : c ≤ a) : 0 < entropyFormula a b c := by
  obtain ⟨ha_ge, _, hb_le, hc_le, _⟩ := entropyFormula_bounds ha hb hc hsum hdisc hba hca
  have hrp : ∀ {x : ℝ}, 0 ≤ x → 0 < x ^ x := fun hx ↦ by
    rcases eq_or_lt_of_le hx with rfl | hp; · simp
    · exact Real.rpow_pos_of_pos hp _
  have h2m : ∀ {x : ℝ}, x ≤ 1 / 2 → 0 < (1 - 2 * x) ^ (2 * x - 1) := fun hx ↦ by
    rcases eq_or_lt_of_le hx with hh | hl; · subst hh; norm_num
    · exact Real.rpow_pos_of_pos (by linarith) _
  dsimp only [entropyFormula]; have h1 := hrp ha; have h2 := hrp hb; have h3 := hrp hc
  have h4 := hrp (by linarith : 0 ≤ 2 * a - 1); have h5 := h2m hb_le; have h6 := h2m hc_le
  positivity

private lemma log_entropyFormula_eq {a b c : ℝ} (ha_pos : 0 < a) (hb_pos : 0 < b) (hc_pos : 0 < c)
    (h2a1 : 0 < 2 * a - 1) (h12b : 0 < 1 - 2 * b) (h12c : 0 < 1 - 2 * c) :
    Real.log (entropyFormula a b c) =
      Real.log 2 + a * Real.log a + b * Real.log b + c * Real.log c +
        (2 * a - 1) * Real.log (2 * a - 1) + (2 * b - 1) * Real.log (1 - 2 * b) +
        (2 * c - 1) * Real.log (1 - 2 * c) := by
  dsimp only [entropyFormula]
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) (by positivity),
    Real.log_rpow ha_pos, Real.log_rpow hb_pos, Real.log_rpow hc_pos,
    Real.log_rpow h2a1, Real.log_rpow h12b, Real.log_rpow h12c]

private lemma circle_coeff_identities {a b c : ℝ} (ha : 0 ≤ a) (hb_pos : 0 < b) (hc_pos : 0 < c)
    (hsum : a + b + c = 1) (hdisc0 : a ^ 2 + b ^ 2 + c ^ 2 - 2 * a * b - 2 * a * c - 2 * b * c = 0)
    (hba : b ≤ a) (hca : c ≤ a) :
    0 < a ∧ 0 < 2 * a - 1 ∧ 0 < 1 - 2 * b ∧ 0 < 1 - 2 * c ∧
      (2 * a - 1) ^ 2 = 4 * b * c ∧ (1 - 2 * c) ^ 2 = 4 * a * b ∧
      (1 - 2 * b) ^ 2 = 4 * a * c := by
  obtain ⟨ha_ge, _, _, _, hquad⟩ := entropyFormula_bounds ha (le_of_lt hb_pos) (le_of_lt hc_pos)
    hsum (le_of_eq hdisc0.symm) hba hca
  have h2a1 : 0 < 2 * a - 1 := by
    by_contra hle; push Not at hle
    have h0 : 2 * a - 1 = 0 := le_antisymm hle (by linarith); nlinarith [mul_pos hb_pos hc_pos]
  exact ⟨by linarith, h2a1, by linarith, by linarith, by linarith,
    by linear_combination hquad + hdisc0 + (4 * c - 4 * a) * hsum,
    by linear_combination hquad + hdisc0 + (4 * b - 4 * a) * hsum⟩

private lemma entropyFormula_eq_one_of_circle {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hsum : a + b + c = 1) (hdisc : a ^ 2 + b ^ 2 + c ^ 2 - 2 * a * b - 2 * a * c - 2 * b * c = 0)
    (hba : b ≤ a) (hca : c ≤ a) : entropyFormula a b c = 1 := by
  obtain ⟨ha_ge, _, _, _, _⟩ :=
    entropyFormula_bounds ha hb hc hsum (le_of_eq hdisc.symm) hba hca
  by_cases ha1 : a = 1
  · subst ha1; obtain ⟨rfl, rfl⟩ : b = 0 ∧ c = 0 := ⟨by linarith, by linarith⟩; norm_num at hdisc
  · by_cases ha_half : a = 1 / 2
    · subst ha_half
      have hhalf0 : entropyFormula (1 / 2) 0 (1 / 2) = 1 := by
        dsimp only [entropyFormula]; norm_num [Real.rpow_zero]
        rw [mul_assoc, ← Real.rpow_add (by norm_num)]; norm_num
      rcases mul_eq_zero.mp (by nlinarith : b * c = 0) with rfl | rfl
      · obtain rfl : c = 1 / 2 := by linarith
        exact hhalf0
      · obtain rfl : b = 1 / 2 := by linarith
        rw [show entropyFormula (1 / 2) (1 / 2) 0 = entropyFormula (1 / 2) 0 (1 / 2)
          by dsimp only [entropyFormula]; ring]; exact hhalf0
    · have ha_gt : 1 / 2 < a := lt_of_le_of_ne ha_ge (Ne.symm ha_half)
      have hbc_pos : 0 < b * c := by nlinarith [sq_pos_of_pos (by linarith : 0 < 2 * a - 1)]
      have hb_pos : 0 < b := pos_of_mul_pos_left hbc_pos hc
      have hc_pos : 0 < c := pos_of_mul_pos_right hbc_pos hb
      obtain ⟨ha_pos, h2a1, h12b, h12c, h4bc, h4ab, h4ac⟩ :=
        circle_coeff_identities ha hb_pos hc_pos hsum hdisc hba hca
      have hlog_sq : ∀ {u v w : ℝ}, 0 < u → 0 < v → 0 < w → u ^ 2 = 4 * v * w →
          Real.log u = Real.log 2 + (Real.log v + Real.log w) / 2 := by
        intro u v w hu hv hw hsq; have h1 := congrArg Real.log hsq
        rw [Real.log_pow, show (4 : ℝ) * v * w = 2 ^ 2 * (v * w) by ring,
          Real.log_mul (by norm_num) (by positivity), Real.log_pow,
          Real.log_mul (ne_of_gt hv) (ne_of_gt hw)] at h1; push_cast at h1; linarith
      rw [← Real.exp_log (entropyFormula_pos ha hb hc hsum (le_of_eq hdisc.symm) hba hca),
        ← Real.exp_zero]; congr 1
      rw [log_entropyFormula_eq ha_pos hb_pos hc_pos h2a1 h12b h12c,
        hlog_sq h2a1 hb_pos hc_pos h4bc, hlog_sq h12b ha_pos hc_pos h4ac,
        hlog_sq h12c ha_pos hb_pos h4ab]
      linear_combination (2 * Real.log 2 + Real.log a + Real.log b + Real.log c) * hsum

private lemma interior_xy0_identities {a b c : ℝ} (hb : 0 < b) (hc : 0 < c) (hsum : a + b + c = 1)
    (hdisc : 0 < a ^ 2 + b ^ 2 + c ^ 2 - 2 * a * b - 2 * a * c - 2 * b * c)
    (hba : b ≤ a) (hca : c ≤ a) :
    let Δ := a ^ 2 + b ^ 2 + c ^ 2 - 2 * a * b - 2 * a * c - 2 * b * c
    let x₀ := 4 * a * b / (1 - 2 * c) ^ 2; let y₀ := 4 * a * c / (1 - 2 * b) ^ 2
    0 < a ∧ 0 < 2 * a - 1 ∧ 0 < 1 - 2 * b ∧ 0 < 1 - 2 * c ∧ 0 < x₀ ∧ 0 < y₀ ∧
      Real.sqrt ((1 - x₀) * (1 - y₀)) = Δ / ((1 - 2 * b) * (1 - 2 * c)) ∧
      1 + Real.sqrt ((1 - x₀) * (1 - y₀)) = 2 * a * (2 * a - 1) / ((1 - 2 * b) * (1 - 2 * c)) := by
  obtain ⟨_, _, _, _, hquad⟩ :=
    entropyFormula_bounds (by linarith) (le_of_lt hb) (le_of_lt hc) hsum (le_of_lt hdisc) hba hca
  have h2a1 : 0 < 2 * a - 1 := by
    by_contra hle; push Not at hle
    have h0 : 2 * a - 1 = 0 := le_antisymm hle (by linarith); nlinarith [mul_pos hb hc]
  have h12b : 0 < 1 - 2 * b := (by linarith); have h12c : 0 < 1 - 2 * c := (by linarith)
  intro Δ x₀ y₀
  have hx₀ : 1 - x₀ = Δ / (1 - 2 * c) ^ 2 := by
    dsimp only [x₀, Δ]; rw [one_sub_div (ne_of_gt (sq_pos_of_pos h12c))]
    congr 1; linear_combination hquad + (4 * c - 4 * a) * hsum
  have hy₀ : 1 - y₀ = Δ / (1 - 2 * b) ^ 2 := by
    dsimp only [y₀, Δ]; rw [one_sub_div (ne_of_gt (sq_pos_of_pos h12b))]
    congr 1; linear_combination hquad + (4 * b - 4 * a) * hsum
  have hsqrt : Real.sqrt ((1 - x₀) * (1 - y₀)) = Δ / ((1 - 2 * b) * (1 - 2 * c)) := by
    rw [hx₀, hy₀, div_mul_div_comm,
      show (Δ * Δ) / ((1 - 2 * c) ^ 2 * (1 - 2 * b) ^ 2) =
          (Δ / ((1 - 2 * b) * (1 - 2 * c))) ^ 2 by
        rw [← sq, div_pow, mul_pow, mul_comm ((1 - 2 * b) ^ 2)],
      Real.sqrt_sq (div_nonneg (le_of_lt hdisc) (mul_nonneg (le_of_lt h12b) (le_of_lt h12c)))]
  have hone_plus : 1 + Real.sqrt ((1 - x₀) * (1 - y₀)) =
      2 * a * (2 * a - 1) / ((1 - 2 * b) * (1 - 2 * c)) := by
    rw [hsqrt, one_add_div (ne_of_gt (mul_pos h12b h12c))]
    congr 1; dsimp only [Δ]; linear_combination hquad + (2 * b + 2 * c - 6 * a) * hsum
  exact ⟨by linarith, h2a1, h12b, h12c, by dsimp only [x₀]; positivity,
    by dsimp only [y₀]; positivity, hsqrt, hone_plus⟩

private lemma entropyFormula_eval_interior {a b c : ℝ} (hb : 0 < b) (hc : 0 < c)
    (hsum : a + b + c = 1) (hdisc : 0 < a ^ 2 + b ^ 2 + c ^ 2 - 2 * a * b - 2 * a * c - 2 * b * c)
    (hba : b ≤ a) (hca : c ≤ a) :
    let x₀ : ℝ := 4 * a * b / (1 - 2 * c) ^ 2; let y₀ : ℝ := 4 * a * c / (1 - 2 * b) ^ 2
    x₀ ^ b * y₀ ^ c * (1 + Real.sqrt ((1 - x₀) * (1 - y₀))) ^ (2 * a - 1) =
      entropyFormula a b c := by
  obtain ⟨ha_pos, h2a1, h12b, h12c, hx₀_pos, hy₀_pos, _, hone_plus⟩ :=
    interior_xy0_identities hb hc hsum hdisc hba hca
  intro x₀ y₀
  have hone_pos : 0 < 1 + Real.sqrt ((1 - x₀) * (1 - y₀)) := by rw [hone_plus]; positivity
  rw [← Real.exp_log (by positivity :
        0 < x₀ ^ b * y₀ ^ c * (1 + Real.sqrt ((1 - x₀) * (1 - y₀))) ^ (2 * a - 1)),
    ← Real.exp_log (entropyFormula_pos (by linarith) (le_of_lt hb) (le_of_lt hc)
      hsum (le_of_lt hdisc) hba hca)]
  congr 1; rw [log_rpow3_eq hx₀_pos hy₀_pos hone_pos,
    log_entropyFormula_eq ha_pos hb hc h2a1 h12b h12c]
  have hlog_quot : ∀ {u d : ℝ}, 0 < u → 0 < d →
      Real.log (4 * a * u / d ^ 2) =
        2 * Real.log 2 + Real.log a + Real.log u - 2 * Real.log d := by
    intro u d hu hd
    rw [Real.log_div (by positivity) (by positivity), Real.log_mul (by positivity) (ne_of_gt hu),
      Real.log_mul (by norm_num) (ne_of_gt ha_pos),
      Real.log_pow, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; ring
  have hlog_one : Real.log (1 + Real.sqrt ((1 - x₀) * (1 - y₀))) =
      Real.log 2 + Real.log a + Real.log (2 * a - 1) -
        Real.log (1 - 2 * b) - Real.log (1 - 2 * c) := by
    rw [hone_plus, Real.log_div (by positivity) (by positivity),
      Real.log_mul (by positivity) (ne_of_gt h2a1), Real.log_mul (by norm_num) (ne_of_gt ha_pos),
      Real.log_mul (ne_of_gt h12b) (ne_of_gt h12c)]; ring
  change b * Real.log (4 * a * b / (1 - 2 * c) ^ 2) + c * Real.log (4 * a * c / (1 - 2 * b) ^ 2) +
    (2 * a - 1) * Real.log (1 + Real.sqrt ((1 - x₀) * (1 - y₀))) = _
  rw [hlog_quot hb h12c, hlog_quot hc h12b, hlog_one]
  linear_combination (2 * Real.log 2 + Real.log a -
    2 * Real.log (1 - 2 * b) - 2 * Real.log (1 - 2 * c)) * hsum

private lemma entropyFormula_one_dim {a : ℝ} (ha_gt : 1 / 2 < a) (ha_lt : a < 1) :
    let x₀ : ℝ := 4 * a * (1 - a)
    entropyFormula a (1 - a) 0 = x₀ ^ (1 - a) * (1 + Real.sqrt (1 - x₀)) ^ (2 * a - 1) := by
  have ha_pos : 0 < a := (by linarith); have hb_pos : 0 < 1 - a := (by linarith)
  have h2a1 : 0 < 2 * a - 1 := (by linarith)
  intro x₀; have hx₀_pos : 0 < x₀ := by dsimp only [x₀]; positivity
  rw [show 1 - x₀ = (2 * a - 1) ^ 2 by dsimp only [x₀]; ring,
    Real.sqrt_sq (le_of_lt h2a1), show 1 + (2 * a - 1) = 2 * a by ring]
  have hF_eq : entropyFormula a (1 - a) 0 =
      2 * a ^ a * (1 - a) ^ (1 - a) * (2 * a - 1) ^ (2 * a - 1) * (2 * a - 1) ^ (1 - 2 * a) := by
    dsimp only [entropyFormula]; rw [Real.rpow_zero, mul_one,
      show 1 - 2 * (1 - a) = 2 * a - 1 by ring,
      show 2 * (1 - a) - 1 = 1 - 2 * a by ring]; norm_num
  rw [hF_eq, ← Real.exp_log (by positivity : 0 <
        2 * a ^ a * (1 - a) ^ (1 - a) * (2 * a - 1) ^ (2 * a - 1) * (2 * a - 1) ^ (1 - 2 * a)),
    ← Real.exp_log (by positivity : 0 < x₀ ^ (1 - a) * (2 * a) ^ (2 * a - 1))]
  congr 1
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) (by positivity),
    Real.log_mul (by positivity) (by positivity),
    Real.log_rpow ha_pos, Real.log_rpow hb_pos, Real.log_rpow h2a1, Real.log_rpow h2a1,
    Real.log_rpow hx₀_pos, Real.log_rpow (by positivity : 0 < 2 * a),
    show x₀ = 2 ^ 2 * (a * (1 - a)) by dsimp only [x₀]; ring,
    Real.log_mul (by norm_num) (by positivity), Real.log_pow,
    Real.log_mul (ne_of_gt ha_pos) (ne_of_gt hb_pos),
    Real.log_mul (by norm_num) (ne_of_gt ha_pos)]; ring

private lemma r_one_dim_le_entropyFormula {a x : ℝ} (ha_gt : 1 / 2 < a) (ha_lt : a < 1)
    (hx0 : 0 < x) (hx1 : x ≤ 1) :
    x ^ (1 - a) * (1 + Real.sqrt (1 - x)) ^ (2 * a - 1) ≤ entropyFormula a (1 - a) 0 := by
  have ha_pos : 0 < a := (by linarith); have hb_pos : 0 < 1 - a := (by linarith)
  have h2a1 : 0 < 2 * a - 1 := (by linarith)
  let x₀ : ℝ := 4 * a * (1 - a)
  have hx₀_pos : 0 < x₀ := by dsimp only [x₀]; positivity
  have hsqrt_x₀ : Real.sqrt (1 - x₀) = 2 * a - 1 := by
    rw [show 1 - x₀ = (2 * a - 1) ^ 2 by dsimp only [x₀]; ring, Real.sqrt_sq (le_of_lt h2a1)]
  rw [entropyFormula_one_dim ha_gt ha_lt]
  have hbase_pos : 0 < x₀ ^ (1 - a) * (1 + Real.sqrt (1 - x₀)) ^ (2 * a - 1) := by positivity
  rw [← div_le_one hbase_pos,
    show x ^ (1 - a) * (1 + Real.sqrt (1 - x)) ^ (2 * a - 1) /
        (x₀ ^ (1 - a) * (1 + Real.sqrt (1 - x₀)) ^ (2 * a - 1)) =
      (x / x₀) ^ (1 - a) * ((1 + Real.sqrt (1 - x)) / (1 + Real.sqrt (1 - x₀))) ^ (2 * a - 1) *
        (1 : ℝ) ^ (0 : ℝ) by
      rw [Real.rpow_zero, mul_one, Real.div_rpow (le_of_lt hx0) (le_of_lt hx₀_pos),
        Real.div_rpow (by positivity) (by positivity)]; ring]
  refine weighted_amgm3_le_one (le_of_lt hb_pos) (le_of_lt h2a1) le_rfl
    (div_pos hx0 hx₀_pos) (div_pos (by positivity) (by positivity)) zero_lt_one ?_
  have hsqrt_amgm : Real.sqrt (1 - x) - (2 * a - 1) ≤ -(x - x₀) / (2 * (2 * a - 1)) := by
    have hsq := two_mul_le_add_sq (Real.sqrt (1 - x)) (2 * a - 1)
    rw [Real.sq_sqrt (by linarith)] at hsq; rw [le_div_iff₀ (by linarith)]
    nlinarith [show (2 * a - 1) ^ 2 = 1 - x₀ by dsimp only [x₀]; ring]
  simp only [hsqrt_x₀, zero_mul, add_zero, show 1 + (2 * a - 1) = 2 * a by ring]
  have h1 : (2 * a - 1) * ((1 + Real.sqrt (1 - x)) / (2 * a)) ≤
      (2 * a - 1) * ((2 * a + -(x - x₀) / (2 * (2 * a - 1))) / (2 * a)) :=
    mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (by linarith) (by positivity))
      (le_of_lt h2a1)
  have ht1 : (1 - a) * (x / x₀) = x / (4 * a) := by
    dsimp only [x₀]; field_simp [ne_of_gt ha_pos, ne_of_gt hb_pos]
  have ht2 : (2 * a - 1) * ((2 * a + -(x - x₀) / (2 * (2 * a - 1))) / (2 * a)) =
      (2 * a - 1) - (x - x₀) / (4 * a) := by field_simp [ne_of_gt ha_pos, ne_of_gt h2a1]; ring
  have ht3 : x₀ / (4 * a) = 1 - a := by dsimp only [x₀]; field_simp [ne_of_gt ha_pos]
  linarith [show (1 - a) * (x / x₀) +
      (2 * a - 1) * ((2 * a + -(x - x₀) / (2 * (2 * a - 1))) / (2 * a)) =
      (1 - a) + (2 * a - 1) by rw [ht1, ht2]; linear_combination ht3]

private lemma sqrt_amgm_ratio_bound {b c x y : ℝ}
    (h12b : 0 < 1 - 2 * b) (h12c : 0 < 1 - 2 * c) (hx1 : x ≤ 1) (hy1 : y ≤ 1) :
    Real.sqrt ((1 - x) * (1 - y)) ≤
      ((1 - 2 * c) / (1 - 2 * b) * (1 - x) + (1 - 2 * b) / (1 - 2 * c) * (1 - y)) / 2 := by
  have hA : 0 ≤ (1 - 2 * c) / (1 - 2 * b) * (1 - x) := by positivity
  have hB : 0 ≤ (1 - 2 * b) / (1 - 2 * c) * (1 - y) := by positivity
  have h2 := two_mul_le_add_sq (Real.sqrt ((1 - 2 * c) / (1 - 2 * b) * (1 - x)))
    (Real.sqrt ((1 - 2 * b) / (1 - 2 * c) * (1 - y)))
  have hprod : (1 - 2 * c) / (1 - 2 * b) * (1 - x) *
      ((1 - 2 * b) / (1 - 2 * c) * (1 - y)) = (1 - x) * (1 - y) := by
    field_simp [ne_of_gt h12b, ne_of_gt h12c]
  rw [Real.sq_sqrt hA, Real.sq_sqrt hB, mul_assoc 2, ← Real.sqrt_mul hA, hprod] at h2; linarith

private lemma r_xy_le_one_on_circle {a b c x y : ℝ} (ha : 0 ≤ a) (hb_pos : 0 < b) (hc_pos : 0 < c)
    (hsum : a + b + c = 1) (hdisc0 : a ^ 2 + b ^ 2 + c ^ 2 - 2 * a * b - 2 * a * c - 2 * b * c = 0)
    (hba : b ≤ a) (hca : c ≤ a) (hx0 : 0 < x) (hx1 : x ≤ 1) (hy0 : 0 < y) (hy1 : y ≤ 1) :
    x ^ b * y ^ c * (1 + Real.sqrt ((1 - x) * (1 - y))) ^ (2 * a - 1) ≤ 1 := by
  obtain ⟨_, h2a1, h12b, h12c, _, _, _⟩ :=
    circle_coeff_identities ha hb_pos hc_pos hsum hdisc0 hba hca
  refine weighted_amgm3_le_one (le_of_lt hb_pos) (le_of_lt hc_pos) (le_of_lt h2a1)
    hx0 hy0 (by positivity) ?_
  have hz_le := sqrt_amgm_ratio_bound h12b h12c hx1 hy1
  have hc1 : (2 * a - 1) * ((1 - 2 * c) / (1 - 2 * b)) / 2 = b := by
    field_simp [ne_of_gt h12b]; linarith
  have hc2 : (2 * a - 1) * ((1 - 2 * b) / (1 - 2 * c)) / 2 = c := by
    field_simp [ne_of_gt h12c]; linarith
  have hcomb3 := mul_le_mul_of_nonneg_left (add_le_add_left hz_le 1) (le_of_lt h2a1)
  have hlin : b * x + c * y + (2 * a - 1) * (1 + ((1 - 2 * c) / (1 - 2 * b) * (1 - x) +
      (1 - 2 * b) / (1 - 2 * c) * (1 - y)) / 2) = b + c + (2 * a - 1) := by
    calc b * x + c * y + (2 * a - 1) * (1 + ((1 - 2 * c) / (1 - 2 * b) * (1 - x) +
          (1 - 2 * b) / (1 - 2 * c) * (1 - y)) / 2)
        = b + c + (2 * a - 1) + (b - (2 * a - 1) * ((1 - 2 * c) / (1 - 2 * b)) / 2) * (x - 1) +
            (c - (2 * a - 1) * ((1 - 2 * b) / (1 - 2 * c)) / 2) * (y - 1) := by ring
      _ = b + c + (2 * a - 1) := by rw [hc1, hc2]; ring
  linarith

private lemma r_xy_le_interior {a b c x y : ℝ} (hb_pos : 0 < b) (hc_pos : 0 < c)
    (hsum : a + b + c = 1)
    (hdisc_pos : 0 < a ^ 2 + b ^ 2 + c ^ 2 - 2 * a * b - 2 * a * c - 2 * b * c)
    (hba : b ≤ a) (hca : c ≤ a) (hx0 : 0 < x) (hx1 : x ≤ 1) (hy0 : 0 < y) (hy1 : y ≤ 1) :
    x ^ b * y ^ c * (1 + Real.sqrt ((1 - x) * (1 - y))) ^ (2 * a - 1) ≤
      entropyFormula a b c := by
  obtain ⟨ha_pos, h2a1, h12b, h12c, hx₀_pos, hy₀_pos, hz₀_eq, hone_z₀⟩ :=
    interior_xy0_identities hb_pos hc_pos hsum hdisc_pos hba hca
  let Δ : ℝ := a ^ 2 + b ^ 2 + c ^ 2 - 2 * a * b - 2 * a * c - 2 * b * c
  let x₀ : ℝ := 4 * a * b / (1 - 2 * c) ^ 2; let y₀ : ℝ := 4 * a * c / (1 - 2 * b) ^ 2
  let z₀ : ℝ := Δ / ((1 - 2 * b) * (1 - 2 * c)); let z := Real.sqrt ((1 - x) * (1 - y))
  rw [← entropyFormula_eval_interior hb_pos hc_pos hsum hdisc_pos hba hca]
  change x ^ b * y ^ c * (1 + z) ^ (2 * a - 1) ≤
    x₀ ^ b * y₀ ^ c * (1 + Real.sqrt ((1 - x₀) * (1 - y₀))) ^ (2 * a - 1)
  rw [hz₀_eq] at hone_z₀ ⊢
  have hbase_pos : 0 < x₀ ^ b * y₀ ^ c * (1 + z₀) ^ (2 * a - 1) := by positivity
  have hdiv : x ^ b * y ^ c * (1 + z) ^ (2 * a - 1) / (x₀ ^ b * y₀ ^ c * (1 + z₀) ^ (2 * a - 1)) =
      (x / x₀) ^ b * (y / y₀) ^ c * ((1 + z) / (1 + z₀)) ^ (2 * a - 1) := by
    rw [Real.div_rpow (le_of_lt hx0) (le_of_lt hx₀_pos),
      Real.div_rpow (le_of_lt hy0) (le_of_lt hy₀_pos),
      Real.div_rpow (le_of_lt (by positivity : 0 < 1 + z))
        (le_of_lt (by positivity : 0 < 1 + z₀)),
      ← div_mul_div_comm, ← div_mul_div_comm]
  rw [← div_le_one hbase_pos, hdiv]
  refine weighted_amgm3_le_one (le_of_lt hb_pos) (le_of_lt hc_pos) (le_of_lt h2a1)
    (div_pos hx0 hx₀_pos) (div_pos hy0 hy₀_pos) (div_pos (by positivity) (by positivity)) ?_
  have hz_le := sqrt_amgm_ratio_bound h12b h12c hx1 hy1
  let N : ℝ := 1 + ((1 - 2 * c) / (1 - 2 * b) * (1 - x) + (1 - 2 * b) / (1 - 2 * c) * (1 - y)) / 2
  have hcomb := mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right (by dsimp only [z, N]; linarith : 1 + z ≤ N)
      (by positivity : 0 ≤ 1 + z₀)) (le_of_lt h2a1)
  have ht1 : (4 * a) * (b * (x / x₀)) = (1 - 2 * c) ^ 2 * x := by
    dsimp only [x₀]; field_simp [ne_of_gt ha_pos, ne_of_gt hb_pos, ne_of_gt h12c]
  have ht2 : (4 * a) * (c * (y / y₀)) = (1 - 2 * b) ^ 2 * y := by
    dsimp only [y₀]; field_simp [ne_of_gt ha_pos, ne_of_gt hc_pos, ne_of_gt h12b]
  have ht3 : (4 * a) * ((2 * a - 1) * (N / (1 + z₀))) =
      2 * (1 - 2 * b) * (1 - 2 * c) + (1 - 2 * c) ^ 2 * (1 - x) +
        (1 - 2 * b) ^ 2 * (1 - y) := by
    have hq : (4 * a) * ((2 * a - 1) * (N / (1 + z₀))) = 2 * (1 - 2 * b) * (1 - 2 * c) * N := by
      rw [hone_z₀, div_div_eq_mul_div, mul_div_assoc', mul_div_assoc',
        div_eq_iff (mul_ne_zero (by positivity : 2 * a ≠ 0) (ne_of_gt h2a1))]
      ring
    rw [hq]; dsimp only [N]; field_simp [ne_of_gt h12b, ne_of_gt h12c]; ring
  have hcancel : b * (x / x₀) + c * (y / y₀) + (2 * a - 1) * (N / (1 + z₀)) =
      b + c + (2 * a - 1) := by
    apply mul_left_cancel₀ (by positivity : (4 : ℝ) * a ≠ 0)
    rw [mul_add, mul_add, ht1, ht2, ht3]; linear_combination (4 * b + 4 * c - 8 * a - 4) * hsum
  linarith

private lemma r_xy_le_entropyFormula {a b c x y : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hsum : a + b + c = 1)
    (hdisc : 0 ≤ a ^ 2 + b ^ 2 + c ^ 2 - 2 * a * b - 2 * a * c - 2 * b * c)
    (hba : b ≤ a) (hca : c ≤ a) (hx0 : 0 < x) (hx1 : x ≤ 1) (hy0 : 0 < y) (hy1 : y ≤ 1) :
    x ^ b * y ^ c * (1 + Real.sqrt ((1 - x) * (1 - y))) ^ (2 * a - 1) ≤
      entropyFormula a b c := by
  obtain ⟨ha_ge, ha_le, _, _, _⟩ := entropyFormula_bounds ha hb hc hsum hdisc hba hca
  by_cases ha1 : a = 1
  · subst ha1; obtain ⟨rfl, rfl⟩ : b = 0 ∧ c = 0 := ⟨by linarith, by linarith⟩
    simp only [Real.rpow_zero, one_mul, entropyFormula]; norm_num [Real.one_rpow]
    have hsqrt1 : Real.sqrt ((1 - x) * (1 - y)) ≤ 1 :=
      Real.sqrt_le_iff.mpr ⟨zero_le_one,
        by nlinarith [mul_nonneg (by linarith : 0 ≤ 1 - x) (by linarith : 0 ≤ 1 - y)]⟩
    linarith
  · have ha_lt : a < 1 := lt_of_le_of_ne ha_le ha1
    by_cases ha_half : a = 1 / 2
    · subst ha_half
      have hhalf_case : ∀ {u v t : ℝ}, 0 < t → t ≤ 1 → u = 0 → v = 1 / 2 →
          t ^ v * (1 + Real.sqrt ((1 - x) * (1 - y))) ^ (2 * (1 / 2 : ℝ) - 1) ≤
            entropyFormula (1 / 2) u v := by
        intro u v t ht0 ht1 hu hv
        subst hu; subst hv; simp only [Real.rpow_zero, entropyFormula]; norm_num [Real.rpow_zero]
        have h1 : t ^ (1 / 2 : ℝ) ≤ 1 := Real.rpow_le_one (le_of_lt ht0) ht1 (by norm_num)
        have h2 : (2 : ℝ) * ((1 / 2 : ℝ) ^ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ (1 / 2 : ℝ)) = 1 := by
          rw [← Real.rpow_add (by norm_num)]; norm_num
        linarith
      rcases mul_eq_zero.mp (by nlinarith : b * c = 0) with rfl | rfl
      · rw [Real.rpow_zero, one_mul]; exact hhalf_case hy0 hy1 rfl (by linarith)
      · obtain rfl : b = 1 / 2 := by linarith
        rw [Real.rpow_zero, mul_one, show entropyFormula (1 / 2) (1 / 2) 0 =
          entropyFormula (1 / 2) 0 (1 / 2) by dsimp only [entropyFormula]; ring]
        exact hhalf_case hx0 hx1 rfl rfl
    · have ha_gt : 1 / 2 < a := lt_of_le_of_ne ha_ge (Ne.symm ha_half)
      have h2a1 : 0 < 2 * a - 1 := (by linarith)
      by_cases hc0 : c = 0
      · subst hc0; rw [show b = 1 - a by linarith, Real.rpow_zero, mul_one]
        exact le_trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity)
          (by linarith [Real.sqrt_le_sqrt (by nlinarith : (1 - x) * (1 - y) ≤ 1 - x)])
          (le_of_lt h2a1)) (by positivity)) (r_one_dim_le_entropyFormula ha_gt ha_lt hx0 hx1)
      · by_cases hb0 : b = 0
        · subst hb0; rw [show c = 1 - a by linarith, Real.rpow_zero, one_mul]
          have hsymm_F : entropyFormula a (1 - a) 0 = entropyFormula a 0 (1 - a) := by
            dsimp only [entropyFormula]; ring
          exact le_trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity)
            (by linarith [Real.sqrt_le_sqrt (by nlinarith : (1 - x) * (1 - y) ≤ 1 - y)])
            (le_of_lt h2a1)) (by positivity))
            (hsymm_F ▸ r_one_dim_le_entropyFormula ha_gt ha_lt hy0 hy1)
        · have hb_pos : 0 < b := lt_of_le_of_ne hb (Ne.symm hb0)
          have hc_pos : 0 < c := lt_of_le_of_ne hc (Ne.symm hc0)
          by_cases hdisc0 : a ^ 2 + b ^ 2 + c ^ 2 - 2 * a * b - 2 * a * c - 2 * b * c = 0
          · rw [entropyFormula_eq_one_of_circle ha hb hc hsum hdisc0 hba hca]
            exact r_xy_le_one_on_circle ha hb_pos hc_pos hsum hdisc0 hba hca hx0 hx1 hy0 hy1
          · exact r_xy_le_interior hb_pos hc_pos hsum
              (lt_of_le_of_ne hdisc (Ne.symm hdisc0)) hba hca hx0 hx1 hy0 hy1

private lemma norm_three_boundary_le {a b c C : ℝ}
    (hb : ∀ p ∈ posLorentzianSet 3, (∀ i, p i i = 1) →
      reducedMonomial p (offDiagProj (triangleRatioVec a b c)) ≤ C)
    {p₁₂ p₁₃ : ℝ} (hp₁₂ : 1 < p₁₂) (hp₁₃ : 1 < p₁₃) :
    p₁₂ ^ (c - a - b) * p₁₃ ^ (b - a - c) *
      (p₁₂ * p₁₃ + Real.sqrt ((p₁₂ ^ 2 - 1) * (p₁₃ ^ 2 - 1))) ^ (a - b - c) ≤ C := by
  let S := Real.sqrt ((p₁₂ ^ 2 - 1) * (p₁₃ ^ 2 - 1))
  have hS_pos : 0 < S := Real.sqrt_pos.mpr (mul_pos (by nlinarith) (by nlinarith))
  have hS_sq : S ^ 2 = (p₁₂ ^ 2 - 1) * (p₁₃ ^ 2 - 1) :=
    Real.sq_sqrt (mul_nonneg (by nlinarith) (by nlinarith))
  let p₂₃_max : ℝ := p₁₂ * p₁₃ + S
  have hp₂₃_gt : 1 < p₂₃_max := by dsimp only [p₂₃_max]; nlinarith
  have hev : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      p₁₂ ^ (c - a - b) * p₁₃ ^ (b - a - c) * (p₂₃_max - ε) ^ (a - b - c) ≤ C := by
    have hmin_pos : 0 < min (p₂₃_max - 1) (2 * S) :=
      lt_min (sub_pos.mpr hp₂₃_gt) (mul_pos zero_lt_two hS_pos)
    have hmem : Set.Ioo (0 : ℝ) (min (p₂₃_max - 1) (2 * S)) ∈ nhdsWithin (0 : ℝ) (Set.Ioi 0) :=
      Filter.mem_of_superset
        (inter_mem_nhdsWithin (Set.Ioi 0) (Ioo_mem_nhds (neg_lt_zero.mpr hmin_pos) hmin_pos))
        fun _ hx ↦ ⟨hx.1, hx.2.2⟩
    filter_upwards [hmem] with ε hε
    have hε1 : ε < p₂₃_max - 1 := lt_of_lt_of_le hε.2 (min_le_left _ _)
    have hε2 : ε < 2 * S := lt_of_lt_of_le hε.2 (min_le_right _ _)
    have hdet_id : 1 + 2 * p₁₂ * p₁₃ * (p₂₃_max - ε) - p₁₂ ^ 2 - p₁₃ ^ 2 -
        (p₂₃_max - ε) ^ 2 = ε * (2 * S - ε) := by dsimp only [p₂₃_max]; linear_combination -hS_sq
    have hM_mem := mem_normPosLorentzianSet_three_of_entries (x := p₁₂) (y := p₁₃)
      (z := p₂₃_max - ε) (le_of_lt hp₁₂) (le_of_lt hp₁₃) (by linarith)
      (by rw [hdet_id]; exact le_of_lt (mul_pos hε.1 (by linarith)))
    have h1 := hb (Matrix.of ![![1, p₁₂, p₁₃], ![p₁₂, 1, p₂₃_max - ε], ![p₁₃, p₂₃_max - ε, 1]])
      hM_mem.1 hM_mem.2
    rw [reducedMonomial_triangleRatioVec] at h1; simpa using h1
  simpa using le_of_tendsto (Tendsto.const_mul _ (Tendsto.rpow_const
    (((tendsto_const_nhds (x := p₂₃_max)).sub tendsto_id).mono_left nhdsWithin_le_nhds)
    (Or.inl (by linarith)))) hev

private lemma rewrite_boundary_as_r_xy {a b c x y : ℝ} (hsum : a + b + c = 1)
    (hx0 : 0 < x) (hy0 : 0 < y) :
    (x ^ (-(1 / 2 : ℝ))) ^ (c - a - b) * (y ^ (-(1 / 2 : ℝ))) ^ (b - a - c) *
      (x ^ (-(1 / 2 : ℝ)) * y ^ (-(1 / 2 : ℝ)) +
        Real.sqrt (((x ^ (-(1 / 2 : ℝ))) ^ 2 - 1) * ((y ^ (-(1 / 2 : ℝ))) ^ 2 - 1))) ^
        (a - b - c) = x ^ b * y ^ c * (1 + Real.sqrt ((1 - x) * (1 - y))) ^ (2 * a - 1) := by
  have hsq_inv : ∀ {t : ℝ}, 0 < t → (t ^ (-(1 / 2 : ℝ))) ^ 2 = t⁻¹ := fun ht ↦ by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt ht)]; norm_num [Real.rpow_neg_one]
  have hx_exp : (x ^ (-(1 / 2 : ℝ))) ^ (c - a - b) = x ^ b * x ^ ((2 * a - 1) / 2) := by
    rw [← Real.rpow_mul (le_of_lt hx0), ← Real.rpow_add hx0]; congr 1
    linear_combination -(1 / 2 : ℝ) * hsum
  have hy_exp : (y ^ (-(1 / 2 : ℝ))) ^ (b - a - c) = y ^ c * y ^ ((2 * a - 1) / 2) := by
    rw [← Real.rpow_mul (le_of_lt hy0), ← Real.rpow_add hy0]; congr 1
    linear_combination -(1 / 2 : ℝ) * hsum
  have hhalf_pow : ∀ {t : ℝ}, 0 < t → t ^ ((2 * a - 1) / 2) = (t ^ (1 / 2 : ℝ)) ^ (2 * a - 1) :=
    fun ht ↦ by rw [← Real.rpow_mul (le_of_lt ht)]; ring_nf
  have hprod_sqrt : x ^ ((2 * a - 1) / 2) * y ^ ((2 * a - 1) / 2) *
      (x ^ (-(1 / 2 : ℝ)) * y ^ (-(1 / 2 : ℝ)) +
        Real.sqrt (((x ^ (-(1 / 2 : ℝ))) ^ 2 - 1) * ((y ^ (-(1 / 2 : ℝ))) ^ 2 - 1))) ^
        (2 * a - 1) = (1 + Real.sqrt ((1 - x) * (1 - y))) ^ (2 * a - 1) := by
    rw [hhalf_pow hx0, hhalf_pow hy0, ← Real.mul_rpow (by positivity) (by positivity),
      ← Real.mul_rpow (by positivity) (by positivity)]
    congr 1; rw [mul_add]
    have h1 : x ^ (1 / 2 : ℝ) * y ^ (1 / 2 : ℝ) *
        (x ^ (-(1 / 2 : ℝ)) * y ^ (-(1 / 2 : ℝ))) = 1 := by
      rw [mul_mul_mul_comm, ← Real.rpow_add hx0, ← Real.rpow_add hy0]; norm_num
    have h2 : x ^ (1 / 2 : ℝ) * y ^ (1 / 2 : ℝ) *
        Real.sqrt (((x ^ (-(1 / 2 : ℝ))) ^ 2 - 1) * ((y ^ (-(1 / 2 : ℝ))) ^ 2 - 1)) =
        Real.sqrt ((1 - x) * (1 - y)) := by
      rw [hsq_inv hx0, hsq_inv hy0, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow,
        ← Real.sqrt_mul (le_of_lt hx0), ← Real.sqrt_mul (by positivity)]
      congr 1; field_simp [ne_of_gt hx0, ne_of_gt hy0]
    rw [h1, h2]
  rw [hx_exp, hy_exp, show a - b - c = 2 * a - 1 by linear_combination -hsum, ← hprod_sqrt]; ring

private lemma r_one_dim_lower_bound {a C : ℝ} (ha_gt : 1 / 2 < a) (ha_lt : a < 1)
    (hbC : ∀ p ∈ posLorentzianSet 3, (∀ i, p i i = 1) →
      reducedMonomial p (offDiagProj (triangleRatioVec a (1 - a) 0)) ≤ C) :
    entropyFormula a (1 - a) 0 ≤ C := by
  have hb_pos : 0 < 1 - a := (by linarith); have h2a1 : 0 < 2 * a - 1 := (by linarith)
  let x₀ : ℝ := 4 * a * (1 - a)
  have hx₀_pos : 0 < x₀ := by dsimp only [x₀]; positivity
  have hx₀_lt : x₀ < 1 := by dsimp only [x₀]; nlinarith [sq_pos_of_pos h2a1]
  have hp₁₂_gt : 1 < x₀ ^ (-(1 / 2 : ℝ)) :=
    Real.one_lt_rpow_of_pos_of_lt_one_of_neg hx₀_pos hx₀_lt (by norm_num : -(1 / 2 : ℝ) < 0)
  have hev_t : ∀ᶠ t : ℝ in atTop,
      x₀ ^ (1 - a) * (1 + Real.sqrt ((1 - x₀) * (1 - t ^ (-2 : ℝ)))) ^ (2 * a - 1) ≤ C := by
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with t ht
    have ht0 : 0 < t := by linarith
    have hy_inv : (t ^ (-2 : ℝ)) ^ (-(1 / 2 : ℝ)) = t := by
      rw [← Real.rpow_mul (le_of_lt ht0)]; norm_num
    have h1 := norm_three_boundary_le hbC hp₁₂_gt ht
    rwa [← hy_inv, rewrite_boundary_as_r_xy (by ring : a + (1 - a) + 0 = 1) hx₀_pos
      (Real.rpow_pos_of_pos ht0 _), Real.rpow_zero, mul_one] at h1
  have hlim_t := le_of_tendsto (Tendsto.const_mul _ (Tendsto.rpow_const (Tendsto.const_add _
    (Tendsto.sqrt (Tendsto.const_mul _
      (tendsto_const_nhds.sub (tendsto_rpow_neg_atTop zero_lt_two)))))
    (Or.inl (by positivity)))) hev_t
  simp only [sub_zero, mul_one] at hlim_t; rw [entropyFormula_one_dim ha_gt ha_lt]; exact hlim_t

/-- Outside (and on) the inscribed circle `a^2 + b^2 + c^2 - 2ab - 2ac - 2bc ≥ 0` on the simplex
`a + b + c = 1`, `a, b, c ≥ 0`, in the region `a ≥ b`, `a ≥ c`, the optimal bounding constant is
given by `2 a^a b^b c^c (2a - 1)^{2a - 1} (1 - 2b)^{2b - 1} (1 - 2c)^{2c - 1}`. -/
theorem entropyOptimalConst_formula {a b c : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hsum : a + b + c = 1)
    (hdisc : 0 ≤ a ^ 2 + b ^ 2 + c ^ 2 - 2 * a * b - 2 * a * c - 2 * b * c)
    (hba : b ≤ a) (hca : c ≤ a) :
    entropyOptimalConst a b c =
      2 * a ^ a * b ^ b * c ^ c *
        (2 * a - 1) ^ (2 * a - 1) * (1 - 2 * b) ^ (2 * b - 1) * (1 - 2 * c) ^ (2 * c - 1) := by
  change entropyOptimalConst a b c = entropyFormula a b c
  obtain ⟨ha_ge, ha_le, _, _, hquad⟩ := entropyFormula_bounds ha hb hc hsum hdisc hba hca
  have hF_pos : 0 < entropyFormula a b c := entropyFormula_pos ha hb hc hsum hdisc hba hca
  have hmem_of : ∀ {x y z : ℝ}, 0 ≤ x → 0 ≤ y → 0 ≤ z →
      offDiagProj (triangleRatioVec x y z) ∈ reducedBoundedRatios (posLorentzianSet 3) := by
    intro x y z hx hy hz
    rw [← liftReducedRatio_mem_boundedRatios_iff (posLorentzianSet_pos 3)
        (fun _ hc' _ hp ↦ scaleMatrix_mem_posLorentzianSet hc' hp),
      liftReducedRatio_offDiagProj (triangleRatioVec_balanced x y z)]
    exact triangleRatioVec_mem_boundedRatios hx hy hz
  have hmem := hmem_of ha hb hc
  have hge_one : 1 ≤ optimalReducedConst (posLorentzianSet 3)
      (offDiagProj (triangleRatioVec a b c)) := by
    rw [← entropyOptimalConst_eq_optimalReducedConst]; exact entropyOptimalConst_ge_one ha hb hc
  rw [entropyOptimalConst_eq_optimalReducedConst]; refine le_antisymm ?_ ?_
  · rw [optimalReducedConst_le_iff hmem hF_pos]; intro p hp hdiag
    rw [reducedMonomial_triangleRatioVec]
    obtain ⟨hp12, hp13, hp23, hdet⟩ := (normPosLorentzian_three_iff hp.1.isSymm hdiag
      ⟨hp.2 0 1, hp.2 0 2, hp.2 1 2⟩).mp hp
    have hp12_pos : 0 < p 0 1 := (by linarith); have hp13_pos : 0 < p 0 2 := (by linarith)
    have hp23_pos : 0 < p 1 2 := (by linarith)
    have hp23_le : p 1 2 ≤ p 0 1 * p 0 2 + Real.sqrt ((p 0 1 ^ 2 - 1) * (p 0 2 ^ 2 - 1)) := by
      have hsq : (p 1 2 - p 0 1 * p 0 2) ^ 2 ≤ (p 0 1 ^ 2 - 1) * (p 0 2 ^ 2 - 1) := by nlinarith
      linarith [Real.le_sqrt_of_sq_le hsq]
    let x : ℝ := (p 0 1 ^ 2)⁻¹; let y : ℝ := (p 0 2 ^ 2)⁻¹
    have hx0 : 0 < x := inv_pos.mpr (sq_pos_of_pos hp12_pos)
    have hx1 : x ≤ 1 := inv_le_one_of_one_le₀ (by nlinarith)
    have hy0 : 0 < y := inv_pos.mpr (sq_pos_of_pos hp13_pos)
    have hy1 : y ≤ 1 := inv_le_one_of_one_le₀ (by nlinarith)
    have hinv_half : ∀ {u : ℝ}, 0 < u → (u ^ 2)⁻¹ ^ (-(1 / 2 : ℝ)) = u := fun hu ↦ by
      rw [Real.inv_rpow (sq_nonneg _), ← Real.rpow_natCast,
        ← Real.rpow_mul (le_of_lt hu)]; norm_num [Real.rpow_neg_one, inv_inv]
    refine le_trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (le_of_lt hp23_pos) hp23_le (by linarith)) (by positivity)) ?_
    have hrewrite := rewrite_boundary_as_r_xy hsum hx0 hy0
    dsimp only [x, y] at hrewrite; rw [hinv_half hp12_pos, hinv_half hp13_pos] at hrewrite
    rw [hrewrite]; exact r_xy_le_entropyFormula ha hb hc hsum hdisc hba hca hx0 hx1 hy0 hy1
  · by_cases ha1 : a = 1
    · subst ha1; obtain ⟨rfl, rfl⟩ : b = 0 ∧ c = 0 := ⟨by linarith, by linarith⟩
      have hF2 : entropyFormula 1 0 0 = 2 := by dsimp only [entropyFormula]; norm_num
      rw [hF2, ← entropyOptimalConst_eq_optimalReducedConst, entropyOptimalConst,
        show triangleRatioVec 1 0 0 = triangularRatio (1 : Fin 3) 2 0 by simp [triangleRatioVec],
        optimalConst_triangularRatio_three_of_distinct (by decide) (by decide) (by decide)]
    · have ha_lt : a < 1 := lt_of_le_of_ne ha_le ha1
      by_cases hdisc0 : a ^ 2 + b ^ 2 + c ^ 2 - 2 * a * b - 2 * a * c - 2 * b * c = 0
      · rw [entropyFormula_eq_one_of_circle ha hb hc hsum hdisc0 hba hca]; exact hge_one
      · have hdisc_pos : 0 < a ^ 2 + b ^ 2 + c ^ 2 - 2 * a * b - 2 * a * c - 2 * b * c :=
          lt_of_le_of_ne hdisc (Ne.symm hdisc0)
        have ha_gt : 1 / 2 < a := by
          by_contra hle; push Not at hle
          have ha_eq : a = 1 / 2 := le_antisymm hle ha_ge; nlinarith [mul_nonneg hb hc]
        by_cases hc0 : c = 0
        · subst hc0; rw [show b = 1 - a by linarith] at hmem ⊢; rw [optimalReducedConst_def]
          exact le_csInf hmem fun _ ⟨_, hbC⟩ ↦ r_one_dim_lower_bound ha_gt ha_lt hbC
        · by_cases hb0 : b = 0
          · subst hb0
            rw [show c = 1 - a by linarith, ← entropyOptimalConst_eq_optimalReducedConst,
              entropyOptimalConst_swap_bc, entropyOptimalConst_eq_optimalReducedConst,
              show entropyFormula a 0 (1 - a) = entropyFormula a (1 - a) 0 by
                dsimp only [entropyFormula]; ring, optimalReducedConst_def]
            exact le_csInf (hmem_of (by linarith) (by linarith) le_rfl)
              fun _ ⟨_, hbC⟩ ↦ r_one_dim_lower_bound ha_gt ha_lt hbC
          · have hb_pos : 0 < b := lt_of_le_of_ne hb (Ne.symm hb0)
            have hc_pos : 0 < c := lt_of_le_of_ne hc (Ne.symm hc0)
            obtain ⟨_, _, h12b, h12c, hx₀_pos, hy₀_pos, _, _⟩ :=
              interior_xy0_identities hb_pos hc_pos hsum hdisc_pos hba hca
            set x₀ : ℝ := 4 * a * b / (1 - 2 * c) ^ 2; set y₀ : ℝ := 4 * a * c / (1 - 2 * b) ^ 2
            have hx₀_lt : x₀ < 1 := by
              dsimp only [x₀]; rw [div_lt_one (sq_pos_of_pos h12c)]
              linarith [show (1 - 2 * c) ^ 2 - 4 * a * b =
                a ^ 2 + b ^ 2 + c ^ 2 - 2 * a * b - 2 * a * c - 2 * b * c by
                linear_combination hquad + (4 * c - 4 * a) * hsum]
            have hy₀_lt : y₀ < 1 := by
              dsimp only [y₀]; rw [div_lt_one (sq_pos_of_pos h12b)]
              linarith [show (1 - 2 * b) ^ 2 - 4 * a * c =
                a ^ 2 + b ^ 2 + c ^ 2 - 2 * a * b - 2 * a * c - 2 * b * c by
                linear_combination hquad + (4 * b - 4 * a) * hsum]
            rw [optimalReducedConst_def]; refine le_csInf hmem fun C ⟨_, hbC⟩ ↦ ?_
            have h1 := norm_three_boundary_le hbC
              (Real.one_lt_rpow_of_pos_of_lt_one_of_neg hx₀_pos hx₀_lt
                (by norm_num : -(1 / 2 : ℝ) < 0))
              (Real.one_lt_rpow_of_pos_of_lt_one_of_neg hy₀_pos hy₀_lt
                (by norm_num : -(1 / 2 : ℝ) < 0))
            rwa [rewrite_boundary_as_r_xy hsum hx₀_pos hy₀_pos,
              entropyFormula_eval_interior hb_pos hc_pos hsum hdisc_pos hba hca] at h1

/-- On the boundary of the inscribed circle `a^2 + b^2 + c^2 - 2ab - 2ac - 2bc = 0` on the
simplex `a + b + c = 1`, `a, b, c ≥ 0`, the optimal bounding constant satisfies `f(a, b, c) = 1`. -/
theorem entropyOptimalConst_eq_one_on_circle {a b c : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hsum : a + b + c = 1)
    (hdisc : a ^ 2 + b ^ 2 + c ^ 2 - 2 * a * b - 2 * a * c - 2 * b * c = 0) :
    entropyOptimalConst a b c = 1 := by
  have hwlog : ∀ {x y z : ℝ}, 0 ≤ x → 0 ≤ y → 0 ≤ z → x + y + z = 1 →
      x ^ 2 + y ^ 2 + z ^ 2 - 2 * x * y - 2 * x * z - 2 * y * z = 0 →
      y ≤ x → z ≤ x → entropyOptimalConst x y z = 1 := fun hx hy hz hxyz hd hyx hzx ↦
    (entropyOptimalConst_formula hx hy hz hxyz (le_of_eq hd.symm) hyx hzx).trans
      (entropyFormula_eq_one_of_circle hx hy hz hxyz hd hyx hzx)
  rcases le_total b a with hba | hab
  · rcases le_total c a with hca | hac
    · exact hwlog ha hb hc hsum hdisc hba hca
    · rw [entropyOptimalConst_swap_bc, entropyOptimalConst_swap_ab]
      exact hwlog hc ha hb (by linarith) (by linarith) hac (le_trans hba hac)
  · rcases le_total c b with hcb | hbc
    · rw [entropyOptimalConst_swap_ab]
      exact hwlog hb ha hc (by linarith) (by linarith) hab hcb
    · rw [entropyOptimalConst_swap_bc, entropyOptimalConst_swap_ab]
      exact hwlog hc ha hb (by linarith) (by linarith) (le_trans hab hbc) hbc

private lemma nonneg_of_circle {x y z : ℝ} (hs : x + y + z = 1)
    (hd : x ^ 2 + y ^ 2 + z ^ 2 - 2 * x * y - 2 * x * z - 2 * y * z = 0) :
    0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ z := by
  have hp : ∀ {u v w : ℝ}, u + v + w = 1 →
      u ^ 2 + v ^ 2 + w ^ 2 - 2 * u * v - 2 * u * w - 2 * v * w = 0 → 0 ≤ v * w := by
    intro u v w h1 h2
    have hq : (2 * u - 1) ^ 2 - 4 * v * w = 0 := by
      linear_combination h2 + (3 * u - v - w - 1) * h1
    nlinarith [sq_nonneg (2 * u - 1)]
  have hyz := hp hs hd
  have hxz := hp (by linarith : y + x + z = 1) (by linear_combination hd)
  have hxy := hp (by linarith : z + x + y = 1) (by linear_combination hd)
  refine ⟨?_, ?_, ?_⟩ <;> (by_contra h; push Not at h; nlinarith)

/-- On and inside the inscribed circle `a^2 + b^2 + c^2 - 2ab - 2ac - 2bc ≤ 0` on the simplex
`a + b + c = 1`, `a, b, c ≥ 0`, the optimal bounding constant satisfies `f(a, b, c) = 1`. -/
theorem entropyOptimalConst_eq_one_of_circle {a b c : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hsum : a + b + c = 1)
    (hdisc : a ^ 2 + b ^ 2 + c ^ 2 - 2 * a * b - 2 * a * c - 2 * b * c ≤ 0) :
    entropyOptimalConst a b c = 1 := by
  refine le_antisymm ?_ (entropyOptimalConst_ge_one ha hb hc)
  by_cases hdisc0 : a ^ 2 + b ^ 2 + c ^ 2 - 2 * a * b - 2 * a * c - 2 * b * c = 0
  · exact le_of_eq (entropyOptimalConst_eq_one_on_circle ha hb hc hsum hdisc0)
  · have hcomb : ∀ {a₁ b₁ c₁ a₂ b₂ c₂ θ : ℝ}, 0 ≤ a₁ → 0 ≤ b₁ → 0 ≤ c₁ → a₁ + b₁ + c₁ = 1 →
        a₁ ^ 2 + b₁ ^ 2 + c₁ ^ 2 - 2 * a₁ * b₁ - 2 * a₁ * c₁ - 2 * b₁ * c₁ = 0 →
        0 ≤ a₂ → 0 ≤ b₂ → 0 ≤ c₂ → a₂ + b₂ + c₂ = 1 →
        a₂ ^ 2 + b₂ ^ 2 + c₂ ^ 2 - 2 * a₂ * b₂ - 2 * a₂ * c₂ - 2 * b₂ * c₂ = 0 →
        0 < θ → θ < 1 → a = θ * a₁ + (1 - θ) * a₂ →
        b = θ * b₁ + (1 - θ) * b₂ → c = θ * c₁ + (1 - θ) * c₂ →
        entropyOptimalConst a b c ≤ 1 := by
      intro a₁ b₁ c₁ a₂ b₂ c₂ θ ha₁ hb₁ hc₁ hs₁ hd₁ ha₂ hb₂ hc₂ hs₂ hd₂ hθ0 hθ1 hEa hEb hEc
      have hvec_eq : triangleRatioVec a b c =
          θ • triangleRatioVec a₁ b₁ c₁ + (1 - θ) • triangleRatioVec a₂ b₂ c₂ := by
        ext e
        simp only [triangleRatioVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hEa, hEb, hEc]
        ring
      have hf1 := entropyOptimalConst_eq_one_on_circle ha₁ hb₁ hc₁ hs₁ hd₁
      have hf2 := entropyOptimalConst_eq_one_on_circle ha₂ hb₂ hc₂ hs₂ hd₂
      dsimp only [entropyOptimalConst] at hf1 hf2 ⊢; rw [hvec_eq]
      calc optimalConst (posLorentzianSet 3)
              (θ • triangleRatioVec a₁ b₁ c₁ + (1 - θ) • triangleRatioVec a₂ b₂ c₂)
          ≤ (optimalConst (posLorentzianSet 3) (triangleRatioVec a₁ b₁ c₁)) ^ θ *
            (optimalConst (posLorentzianSet 3) (triangleRatioVec a₂ b₂ c₂)) ^ (1 - θ) :=
            optimalConst_convex_comb_le (posLorentzianSet_nonempty 3) (posLorentzianSet_pos 3)
              (triangleRatioVec_mem_boundedRatios ha₁ hb₁ hc₁)
              (triangleRatioVec_mem_boundedRatios ha₂ hb₂ hc₂) hθ0 (by linarith)
        _ = 1 := by rw [hf1, hf2, Real.one_rpow, Real.one_rpow, mul_one]
    by_cases hcenter : a = 1 / 3 ∧ b = 1 / 3 ∧ c = 1 / 3
    · obtain ⟨rfl, rfl, rfl⟩ := hcenter
      exact hcomb (a₁ := 2 / 3) (b₁ := 1 / 6) (c₁ := 1 / 6)
        (a₂ := 0) (b₂ := 1 / 2) (c₂ := 1 / 2) (θ := 1 / 2)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · let u : ℝ := a - 1 / 3; let v : ℝ := b - 1 / 3; let w : ℝ := c - 1 / 3
      have huvw_sum : u + v + w = 0 := by dsimp only [u, v, w]; linarith
      let S : ℝ := 2 * (u ^ 2 + v ^ 2 + w ^ 2)
      have hS_pos : 0 < S := by
        by_contra hle; push Not at hle
        have hu0 : u = 0 := by nlinarith [sq_nonneg u, sq_nonneg v, sq_nonneg w]
        have hv0 : v = 0 := by nlinarith [sq_nonneg u, sq_nonneg v, sq_nonneg w]
        have hw0 : w = 0 := by nlinarith [sq_nonneg u, sq_nonneg v, sq_nonneg w]
        exact hcenter ⟨by dsimp only [u] at hu0; linarith,
          by dsimp only [v] at hv0; linarith, by dsimp only [w] at hw0; linarith⟩
      have hdisc_S : a ^ 2 + b ^ 2 + c ^ 2 - 2 * a * b - 2 * a * c - 2 * b * c = -1 / 3 + S := by
        dsimp only [S, u, v, w]; linear_combination (-(a + b + c) + 1 / 3) * hsum
      have hS_lt : S < 1 / 3 := by linarith [lt_of_le_of_ne hdisc hdisc0]
      let t₀ : ℝ := Real.sqrt (1 / (3 * S))
      have ht₀_sq : t₀ ^ 2 = 1 / (3 * S) := Real.sq_sqrt (by positivity)
      have ht₀_gt : 1 < t₀ := by
        have h1 : 1 < t₀ ^ 2 := by rw [ht₀_sq, one_lt_div (by positivity)]; linarith
        nlinarith [Real.sqrt_nonneg (1 / (3 * S))]
      have hd_pm : ∀ s : ℝ, s ^ 2 = 1 / (3 * S) →
          (1 / 3 + s * u) + (1 / 3 + s * v) + (1 / 3 + s * w) = 1 ∧
          (1 / 3 + s * u) ^ 2 + (1 / 3 + s * v) ^ 2 + (1 / 3 + s * w) ^ 2 -
            2 * (1 / 3 + s * u) * (1 / 3 + s * v) - 2 * (1 / 3 + s * u) * (1 / 3 + s * w) -
            2 * (1 / 3 + s * v) * (1 / 3 + s * w) = 0 := fun s hs_sq ↦ by
        refine ⟨by linear_combination s * huvw_sum, ?_⟩
        have hq : (1 / 3 + s * u) ^ 2 + (1 / 3 + s * v) ^ 2 + (1 / 3 + s * w) ^ 2 -
            2 * (1 / 3 + s * u) * (1 / 3 + s * v) - 2 * (1 / 3 + s * u) * (1 / 3 + s * w) -
            2 * (1 / 3 + s * v) * (1 / 3 + s * w) = -1 / 3 + S * s ^ 2 := by
          dsimp only [S]; linear_combination (-2 / 3 * s - s ^ 2 * (u + v + w)) * huvw_sum
        have hSS : S * (1 / (3 * S)) = 1 / 3 := by field_simp [ne_of_gt hS_pos]
        rw [hs_sq] at hq; linarith
      obtain ⟨hs_pos, hd_pos⟩ := hd_pm t₀ ht₀_sq
      obtain ⟨hs_neg, hd_neg⟩ := hd_pm (-t₀) (by rw [neg_sq]; exact ht₀_sq)
      obtain ⟨ha₁, hb₁, hc₁⟩ := nonneg_of_circle hs_pos hd_pos
      obtain ⟨ha₂, hb₂, hc₂⟩ := nonneg_of_circle hs_neg hd_neg
      let θ : ℝ := (1 + t₀) / (2 * t₀)
      have hθ0 : 0 < θ := by dsimp only [θ]; positivity
      have hθ1 : θ < 1 := by dsimp only [θ]; rw [div_lt_one (by linarith)]; linarith
      have ht2_ne : 2 * t₀ ≠ 0 := by linarith
      refine hcomb ha₁ hb₁ hc₁ hs_pos hd_pos ha₂ hb₂ hc₂ hs_neg hd_neg hθ0 hθ1 ?_ ?_ ?_ <;>
        (dsimp only [θ, u, v, w]; rw [one_sub_div ht2_ne, div_mul_eq_mul_div,
          div_mul_eq_mul_div, ← add_div, eq_div_iff ht2_ne]; ring)

/-! ### Piecewise Log-Linear Optimal Constants on `Δ_n^+(𝕋_p)` -/

private def triWitnessMat {n : ℕ} (hn : 3 ≤ n) (x y z : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  let k₀ := Fin.castLE hn 0; let k₁ := Fin.castLE hn 1; let k₂ := Fin.castLE hn 2
  Matrix.of fun i j ↦
    if i = j then 1
    else if (i = k₀ ∧ j = k₁) ∨ (i = k₁ ∧ j = k₀) then x
    else if (i = k₀ ∧ j = k₂) ∨ (i = k₂ ∧ j = k₀) then y
    else if (i = k₁ ∧ j = k₂) ∨ (i = k₂ ∧ j = k₁) then z else 1

private lemma triWitnessMat_isSymm {n : ℕ} (hn : 3 ≤ n) (x y z : ℝ) :
    (triWitnessMat hn x y z).IsSymm := by
  have hsym : ∀ {a b i j : Fin n},
      ((i = a ∧ j = b) ∨ (i = b ∧ j = a)) ↔ ((j = a ∧ i = b) ∨ (j = b ∧ i = a)) := by tauto
  ext i j
  simp only [transpose_apply, triWitnessMat, Matrix.of_apply, eq_comm (a := i) (b := j), hsym]

private lemma triWitnessMat_entries {n : ℕ} (hn : 3 ≤ n) (x y z : ℝ) :
    (∀ i, triWitnessMat hn x y z i i = 1) ∧
    triWitnessMat hn x y z (Fin.castLE hn 0) (Fin.castLE hn 1) = x ∧
    triWitnessMat hn x y z (Fin.castLE hn 0) (Fin.castLE hn 2) = y ∧
    triWitnessMat hn x y z (Fin.castLE hn 1) (Fin.castLE hn 2) = z := by
  have hne : ∀ {a b : Fin 3}, a ≠ b → Fin.castLE hn a ≠ Fin.castLE hn b :=
    fun h he ↦ h (Fin.castLE_injective hn he)
  refine ⟨fun i ↦ by simp [triWitnessMat], ?_, ?_, ?_⟩ <;>
    simp [triWitnessMat, hne (by decide : (0 : Fin 3) ≠ 1), hne (by decide : (0 : Fin 3) ≠ 2),
      hne (by decide : (1 : Fin 3) ≠ 2), hne (by decide : (1 : Fin 3) ≠ 0),
      hne (by decide : (2 : Fin 3) ≠ 0), hne (by decide : (2 : Fin 3) ≠ 1)]

private lemma triWitnessMat_mem_posTriangularSet {n : ℕ} (hn : 3 ≤ n) {p x y z : ℝ}
    (hp : 0 ≤ p) (hx : x = 1 ∨ x = (2 : ℝ) ^ (-p / 2))
    (hy : y = 1 ∨ y = (2 : ℝ) ^ (-p / 2)) (hz : z = 1 ∨ z = (2 : ℝ) ^ (-p / 2)) :
    triWitnessMat hn x y z ∈ posTriangularSet n p := by
  let r : ℝ := (2 : ℝ) ^ (-p / 2)
  have hr_pos : 0 < r := Real.rpow_pos_of_pos zero_lt_two _
  have hr_le : r ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos one_le_two (by linarith)
  have hentry : ∀ i j, r ≤ triWitnessMat hn x y z i j ∧ triWitnessMat hn x y z i j ≤ 1 := by
    intro i j; simp only [triWitnessMat, Matrix.of_apply]; split_ifs
    · exact ⟨hr_le, le_rfl⟩
    · rcases hx with rfl | rfl <;> exact ⟨by linarith, by linarith⟩
    · rcases hy with rfl | rfl <;> exact ⟨by linarith, by linarith⟩
    · rcases hz with rfl | rfl <;> exact ⟨by linarith, by linarith⟩
    · exact ⟨hr_le, le_rfl⟩
  have hpos : ∀ i j, 0 < triWitnessMat hn x y z i j :=
    fun i j ↦ lt_of_lt_of_le hr_pos (hentry i j).1
  rcases eq_or_lt_of_le hp with rfl | hp_pos
  · rw [mem_posTriangularSet_zero]
    have h1 : ∀ i j, triWitnessMat hn x y z i j = 1 := fun i j ↦ by
      have h := hentry i j; dsimp only [r] at h; norm_num at h; linarith
    exact ⟨⟨triWitnessMat_isSymm hn x y z, fun i j ↦ le_of_lt (hpos i j),
      fun _ _ _ _ ↦ by simp [h1]⟩, hpos⟩
  · rw [mem_posTriangularSet_of_ne (ne_of_gt hp_pos)]
    refine ⟨⟨triWitnessMat_isSymm hn x y z, fun i j ↦ le_of_lt (hpos i j), fun i j k l ↦ ?_⟩, hpos⟩
    have hlhs : (triWitnessMat hn x y z i j * triWitnessMat hn x y z k l) ^ p⁻¹ ≤ 1 :=
      Real.rpow_le_one (mul_nonneg (le_of_lt (hpos i j)) (le_of_lt (hpos k l)))
        (by nlinarith [(hentry i j).2, (hentry k l).2, hpos i j, hpos k l]) (inv_nonneg.mpr hp)
    have hrhs_term : ∀ u v w t : Fin n,
        1 / 2 ≤ (triWitnessMat hn x y z u v * triWitnessMat hn x y z w t) ^ p⁻¹ := fun u v w t ↦ by
      have hsq : r ^ 2 = (2 : ℝ) ^ (-p) := by
        dsimp only [r]; rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two]; ring_nf
      have hprod : (2 : ℝ) ^ (-p) ≤ triWitnessMat hn x y z u v * triWitnessMat hn x y z w t := by
        rw [← hsq, sq]
        exact mul_le_mul (hentry u v).1 (hentry w t).1 (le_of_lt hr_pos) (le_of_lt (hpos u v))
      have hpow_half : ((2 : ℝ) ^ (-p)) ^ p⁻¹ = 1 / 2 := by
        rw [← Real.rpow_mul zero_le_two, neg_mul, mul_inv_cancel₀ (ne_of_gt hp_pos)]
        norm_num [Real.rpow_neg_one]
      rw [← hpow_half]
      exact Real.rpow_le_rpow (Real.rpow_nonneg zero_le_two _) hprod (inv_nonneg.mpr hp)
    linarith [hrhs_term i k j l, hrhs_term i l j k]

private lemma offDiagProj_triangular_embed_eval {n : ℕ} {i₀ i₁ i₂ : Fin n}
    (h01 : i₀ < i₁) (h02 : i₀ < i₂) (h12 : i₁ < i₂) (a b c : ℝ) (e : StrictUpperIndex n) :
    offDiagProj
      (a • triangularRatio i₁ i₂ i₀ + b • triangularRatio i₀ i₂ i₁ + c • triangularRatio i₀ i₁ i₂)
      e = if e = ⟨(i₀, i₁), h01⟩ then c - a - b else if e = ⟨(i₀, i₂), h02⟩ then b - a - c
          else if e = ⟨(i₁, i₂), h12⟩ then a - b - c else 0 := by
  have hp_diag : ∀ u : Fin n, (⟨e.1, le_of_lt e.2⟩ : UpperIndex n) ≠ UpperIndex.ofPair u u := by
    intro u heq; rw [UpperIndex.ofPair_self] at heq
    have h1 := Subtype.mk.inj heq
    exact ne_of_lt e.2 (by rw [Prod.ext_iff] at h1; exact h1.1.trans h1.2.symm)
  have hiff : ∀ {u v : Fin n} (huv : u < v),
      (⟨e.1, le_of_lt e.2⟩ : UpperIndex n) = UpperIndex.ofPair u v ↔ e = ⟨(u, v), huv⟩ := by
    intro u v huv; rw [UpperIndex.ofPair_of_le (le_of_lt huv)]
    exact ⟨fun h ↦ Subtype.ext (Subtype.mk.inj h), fun h ↦ by cases h; rfl⟩
  simp only [offDiagProj_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    triangularRatio_def, Pi.sub_apply, basisVec_apply, UpperIndex.ofPair_symm i₁ i₀,
    UpperIndex.ofPair_symm i₂ i₀, UpperIndex.ofPair_symm i₂ i₁,
    hp_diag i₀, hp_diag i₁, hp_diag i₂, hiff h01, hiff h02, hiff h12, ↓reduceIte]
  rcases eq_or_ne e ⟨(i₀, i₁), h01⟩ with rfl | h1
  · have hne1 : (⟨(i₀, i₁), h01⟩ : StrictUpperIndex n) ≠ ⟨(i₀, i₂), h02⟩ := by simp [ne_of_lt h12]
    have hne2 : (⟨(i₀, i₁), h01⟩ : StrictUpperIndex n) ≠ ⟨(i₁, i₂), h12⟩ := by simp [ne_of_lt h01]
    simp only [hne1, hne2, ↓reduceIte]
    ring
  · rcases eq_or_ne e ⟨(i₀, i₂), h02⟩ with rfl | h2
    · have hne2 : (⟨(i₀, i₂), h02⟩ : StrictUpperIndex n) ≠ ⟨(i₁, i₂), h12⟩ := by
        simp [ne_of_lt h01]
      simp only [h1, hne2, ↓reduceIte]
      ring
    · rcases eq_or_ne e ⟨(i₁, i₂), h12⟩ with rfl | h3
      · simp only [h1, h2, ↓reduceIte]; ring
      · simp only [h1, h2, h3, ↓reduceIte]; ring

private lemma tri_asym_step {p u v w x y z : ℝ} (hv : 0 ≤ v) (hw : 0 ≤ w) (hdom : v + w < u)
    (hx_pos : 0 < x) (hy_pos : 0 < y) (hz_pos : 0 < z)
    (hx_ge : (2 : ℝ) ^ (-p / 2) ≤ x) (hy_ge : (2 : ℝ) ^ (-p / 2) ≤ y)
    (hz_xy : z ≤ (2 : ℝ) ^ p * (x * y)) :
    x ^ (w - u - v) * y ^ (v - u - w) * z ^ (u - v - w) ≤ (2 : ℝ) ^ (u * p) := by
  have hneg {t s : ℝ} (hs : s ≤ 0) (hge : (2 : ℝ) ^ (-p / 2) ≤ t) :
      t ^ s ≤ (2 : ℝ) ^ (-p / 2 * s) :=
    le_trans (Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos zero_lt_two _) hge hs)
      (by rw [← Real.rpow_mul zero_le_two])
  have he1 : x ^ (w - u - v) * x ^ (u - v - w) = x ^ (-2 * v) := by
    rw [← Real.rpow_add hx_pos]; congr 1; ring
  have he2 : y ^ (v - u - w) * y ^ (u - v - w) = y ^ (-2 * w) := by
    rw [← Real.rpow_add hy_pos]; congr 1; ring
  calc x ^ (w - u - v) * y ^ (v - u - w) * z ^ (u - v - w)
      ≤ x ^ (w - u - v) * y ^ (v - u - w) * ((2 : ℝ) ^ p * (x * y)) ^ (u - v - w) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (le_of_lt hz_pos) hz_xy (by linarith))
          (by positivity)
    _ = (2 : ℝ) ^ (p * (u - v - w)) *
          (x ^ (w - u - v) * x ^ (u - v - w)) * (y ^ (v - u - w) * y ^ (u - v - w)) := by
        rw [Real.mul_rpow (Real.rpow_nonneg zero_le_two _) (by positivity),
          Real.mul_rpow (le_of_lt hx_pos) (le_of_lt hy_pos), ← Real.rpow_mul zero_le_two]; ring
    _ = (2 : ℝ) ^ (p * (u - v - w)) * x ^ (-2 * v) * y ^ (-2 * w) := by rw [he1, he2]
    _ ≤ (2 : ℝ) ^ (p * (u - v - w)) * (2 : ℝ) ^ (-p / 2 * (-2 * v)) *
          (2 : ℝ) ^ (-p / 2 * (-2 * w)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left (hneg (by linarith) hx_ge) (by positivity))
          (hneg (by linarith) hy_ge) (by positivity) (by positivity)
    _ = (2 : ℝ) ^ (u * p) := by
        rw [← Real.rpow_add zero_lt_two, ← Real.rpow_add zero_lt_two]; congr 1; ring

/-- For `p ≥ 0`, `n ≥ 3`, and `a, b, c ≥ 0`, the optimal reduced bounding constant of
`offDiagProj (a α^{23|1} + b α^{13|2} + c α^{12|3})` (embedded on the first three indices of
`Fin n`) on `Δ_n^+(𝕋_p)` equals `2^{ap}` if `a > b + c`, `2^{bp}` if `b > a + c`, `2^{cp}` if
`c > a + b`, and `2^{p(a + b + c) / 2}` otherwise. -/
theorem triangular_p_three_optimalReducedConst {n : ℕ} (hn : 3 ≤ n) {p a b c : ℝ}
    (hp : 0 ≤ p) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    let i₀ : Fin n := Fin.castLE hn 0; let i₁ : Fin n := Fin.castLE hn 1
    let i₂ : Fin n := Fin.castLE hn 2
    let β : StrictUpperIndex n → ℝ := offDiagProj
      (a • triangularRatio i₁ i₂ i₀ + b • triangularRatio i₀ i₂ i₁ + c • triangularRatio i₀ i₁ i₂)
    optimalReducedConst (posTriangularSet n p) β =
      if b + c < a then (2 : ℝ) ^ (a * p) else if a + c < b then (2 : ℝ) ^ (b * p)
      else if a + b < c then (2 : ℝ) ^ (c * p) else (2 : ℝ) ^ (p * (a + b + c) / 2) := by
  intro i₀ i₁ i₂ β
  have h01 : i₀ < i₁ := by simp [i₀, i₁, Fin.lt_def]
  have h02 : i₀ < i₂ := by simp [i₀, i₂, Fin.lt_def]
  have h12 : i₁ < i₂ := by simp [i₁, i₂, Fin.lt_def]
  let e01 : StrictUpperIndex n := ⟨(i₀, i₁), h01⟩; let e02 : StrictUpperIndex n := ⟨(i₀, i₂), h02⟩
  let e12 : StrictUpperIndex n := ⟨(i₁, i₂), h12⟩
  have hβ_eval := offDiagProj_triangular_embed_eval h01 h02 h12 a b c
  have hne01 : e01 ≠ e02 := by simp [e01, e02, ne_of_lt h12]
  have hne02 : e01 ≠ e12 := by simp [e01, e12, ne_of_lt h01]
  have hne12 : e02 ≠ e12 := by simp [e02, e12, ne_of_lt h01]
  have hβ_01 : β e01 = c - a - b := by simpa [β, e01] using hβ_eval e01
  have hβ_02 : β e02 = b - a - c := by simpa [β, e01, e02, hne01.symm] using hβ_eval e02
  have hβ_12 : β e12 = a - b - c := by
    simpa [β, e01, e02, e12, hne02.symm, hne12.symm] using hβ_eval e12
  have hβ_other : ∀ e : StrictUpperIndex n, e ≠ e01 → e ≠ e02 → e ≠ e12 → β e = 0 :=
    fun e h1 h2 h3 ↦ by simpa [β, e01, e02, e12, h1, h2, h3] using hβ_eval e
  have hmon_eq : ∀ M : Matrix (Fin n) (Fin n) ℝ, reducedMonomial M β =
      (M i₀ i₁) ^ (c - a - b) * (M i₀ i₂) ^ (b - a - c) * (M i₁ i₂) ^ (a - b - c) := fun M ↦ by
    rw [reducedMonomial_def]
    have hsub : (∏ e ∈ ({e01, e02, e12} : Finset (StrictUpperIndex n)),
        (M e.1.1 e.1.2) ^ (β e)) = ∏ e : StrictUpperIndex n, (M e.1.1 e.1.2) ^ (β e) := by
      refine Finset.prod_subset (Finset.subset_univ _) fun e _ hnot ↦ ?_
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
      rw [hβ_other e hnot.1 hnot.2.1 hnot.2.2, Real.rpow_zero]
    rw [← hsub, Finset.prod_insert (by simp [hne01, hne02]),
      Finset.prod_insert (by simp [hne12]), Finset.prod_singleton, hβ_01, hβ_02, hβ_12]
    dsimp only [e01, e02, e12]; ring
  set target : ℝ := if b + c < a then (2 : ℝ) ^ (a * p) else if a + c < b then (2 : ℝ) ^ (b * p)
    else if a + b < c then (2 : ℝ) ^ (c * p) else (2 : ℝ) ^ (p * (a + b + c) / 2)
  have htarget_pos : 0 < target := by
    dsimp only [target]; split_ifs <;> exact Real.rpow_pos_of_pos zero_lt_two _
  have hupper : ∀ M ∈ posTriangularSet n p, (∀ i, M i i = 1) → reducedMonomial M β ≤ target := by
    intro M hM hdiag; rw [hmon_eq]
    have hstruct : M.IsSymm ∧ (∀ u v : Fin n, 0 < M u v) ∧
        (∀ u v : Fin n, (2 : ℝ) ^ (-p / 2) ≤ M u v) ∧
        ∀ u v w : Fin n, M v w ≤ (2 : ℝ) ^ p * (M u v * M u w) := by
      rcases eq_or_lt_of_le hp with rfl | hp_pos
      · rw [mem_posTriangularSet_zero] at hM; obtain ⟨⟨hsymm, _, htri⟩, hpos⟩ := hM
        have htri3 : ∀ u v w : Fin n, M v w ≤ M u v * M u w := fun u v w ↦ by
          have h := (htri u v w u).2.2
          rw [hdiag u, one_mul, hsymm.apply u v, hsymm.apply u w] at h
          rcases le_max_iff.mp h with h' | h' <;> linarith
        have hge1 : ∀ u v : Fin n, 1 ≤ M u v := fun u v ↦ by
          have h := htri3 u v v; rw [hdiag v] at h; nlinarith [hpos u v, sq_nonneg (M u v - 1)]
        norm_num; exact ⟨hsymm, hpos, hge1, htri3⟩
      · rw [mem_posTriangularSet_of_ne (ne_of_gt hp_pos)] at hM
        obtain ⟨⟨hsymm, _, htri⟩, hpos⟩ := hM
        have hraise {u v : ℝ} (hu : 0 < u) (hv : 0 < v) (hle : u ^ p⁻¹ ≤ 2 * v ^ p⁻¹) :
            u ≤ (2 : ℝ) ^ p * v := by
          have h1 := Real.rpow_le_rpow (Real.rpow_nonneg (le_of_lt hu) _) hle (le_of_lt hp_pos)
          rwa [Real.rpow_inv_rpow (le_of_lt hu) (ne_of_gt hp_pos),
            Real.mul_rpow zero_le_two (Real.rpow_nonneg (le_of_lt hv) _),
            Real.rpow_inv_rpow (le_of_lt hv) (ne_of_gt hp_pos)] at h1
        have htri3 : ∀ u v w : Fin n, M v w ≤ (2 : ℝ) ^ p * (M u v * M u w) := fun u v w ↦ by
          refine hraise (hpos v w) (mul_pos (hpos u v) (hpos u w)) ?_
          have h := htri v w u u
          rw [hdiag u, mul_one, hsymm.apply u v, hsymm.apply u w] at h; linarith
        have hlower : ∀ u v : Fin n, (2 : ℝ) ^ (-p / 2) ≤ M u v := fun u v ↦ by
          have h1 := htri u u v v; rw [hdiag u, hdiag v, one_mul] at h1
          have h2 := hraise zero_lt_one (mul_pos (hpos u v) (hpos u v)) (by linarith)
          have hsq : ((2 : ℝ) ^ (-p / 2)) ^ 2 * ((2 : ℝ) ^ p) = 1 := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two, ← Real.rpow_add zero_lt_two]
            ring_nf; exact Real.rpow_zero 2
          nlinarith [hpos u v, Real.rpow_pos_of_pos zero_lt_two (-p / 2),
            Real.rpow_pos_of_pos zero_lt_two p]
        exact ⟨hsymm, hpos, hlower, htri3⟩
    obtain ⟨hsymmM, hpos, hlower, htri3⟩ := hstruct
    dsimp only [target]; split_ifs with h1 h2 h3
    · exact tri_asym_step hb hc h1 (hpos i₀ i₁) (hpos i₀ i₂) (hpos i₁ i₂)
        (hlower _ _) (hlower _ _) (htri3 i₀ i₁ i₂)
    · convert tri_asym_step ha hc h2 (hpos i₀ i₁) (hpos i₁ i₂) (hpos i₀ i₂)
        (hlower _ _) (hlower _ _)
        (by simpa [hsymmM.apply i₁ i₀] using htri3 i₁ i₀ i₂) using 1; ring_nf
    · convert tri_asym_step ha hb h3 (hpos i₀ i₂) (hpos i₁ i₂) (hpos i₀ i₁)
        (hlower _ _) (hlower _ _)
        (by simpa [hsymmM.apply i₂ i₀, hsymmM.apply i₂ i₁] using htri3 i₂ i₀ i₁) using 1; ring_nf
    · push Not at h1 h2 h3
      have hneg (u v : Fin n) {s : ℝ} (hs : s ≤ 0) : (M u v) ^ s ≤ (2 : ℝ) ^ (-p / 2 * s) :=
        le_trans (Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos zero_lt_two _)
          (hlower u v) hs) (by rw [← Real.rpow_mul zero_le_two])
      calc (M i₀ i₁) ^ (c - a - b) * (M i₀ i₂) ^ (b - a - c) * (M i₁ i₂) ^ (a - b - c)
          ≤ (2 : ℝ) ^ (-p / 2 * (c - a - b)) * (2 : ℝ) ^ (-p / 2 * (b - a - c)) *
              (2 : ℝ) ^ (-p / 2 * (a - b - c)) :=
            mul_le_mul (mul_le_mul (hneg i₀ i₁ (by linarith)) (hneg i₀ i₂ (by linarith))
              (Real.rpow_nonneg (le_of_lt (hpos _ _)) _) (Real.rpow_nonneg zero_le_two _))
              (hneg i₁ i₂ (by linarith)) (Real.rpow_nonneg (le_of_lt (hpos _ _)) _)
              (mul_nonneg (Real.rpow_nonneg zero_le_two _) (Real.rpow_nonneg zero_le_two _))
        _ = (2 : ℝ) ^ (p * (a + b + c) / 2) := by
            rw [← Real.rpow_add zero_lt_two, ← Real.rpow_add zero_lt_two]; congr 1; ring
  have hmem : β ∈ reducedBoundedRatios (posTriangularSet n p) := ⟨target, htarget_pos, hupper⟩
  refine le_antisymm (by rw [optimalReducedConst_le_iff hmem htarget_pos]; exact hupper) ?_
  let r : ℝ := (2 : ℝ) ^ (-p / 2)
  have hrp : ∀ u : ℝ, r ^ u = (2 : ℝ) ^ (-p / 2 * u) :=
    fun u ↦ by dsimp only [r]; rw [← Real.rpow_mul zero_le_two]
  have hw {x y z e : ℝ} (hx : x = 1 ∨ x = r) (hy : y = 1 ∨ y = r) (hz : z = 1 ∨ z = r)
      (he : x ^ (c - a - b) * y ^ (b - a - c) * z ^ (a - b - c) = (2 : ℝ) ^ e) :
      (2 : ℝ) ^ e ≤ optimalReducedConst (posTriangularSet n p) β := by
    obtain ⟨hW_diag, hW01, hW02, hW12⟩ := triWitnessMat_entries hn x y z
    have h1 := reducedMonomial_le_optimalReducedConst hmem
      (triWitnessMat_mem_posTriangularSet hn hp hx hy hz) hW_diag
    rw [hmon_eq, hW01, hW02, hW12, he] at h1; exact h1
  dsimp only [target]; split_ifs with h1 h2 h3
  · exact hw (Or.inr rfl) (Or.inr rfl) (Or.inl rfl)
      (by rw [Real.one_rpow, mul_one, hrp, hrp, ← Real.rpow_add zero_lt_two]; congr 1; ring)
  · exact hw (Or.inr rfl) (Or.inl rfl) (Or.inr rfl)
      (by rw [Real.one_rpow, mul_one, hrp, hrp, ← Real.rpow_add zero_lt_two]; congr 1; ring)
  · exact hw (Or.inl rfl) (Or.inr rfl) (Or.inr rfl)
      (by rw [Real.one_rpow, one_mul, hrp, hrp, ← Real.rpow_add zero_lt_two]; congr 1; ring)
  · exact hw (Or.inr rfl) (Or.inr rfl) (Or.inr rfl) (by
      rw [hrp, hrp, hrp, ← Real.rpow_add zero_lt_two, ← Real.rpow_add zero_lt_two]
      congr 1; ring)

/-- Exact `n = 3` specialization of Proposition 4.1 (`arXiv:2510.25030v3`,
`BoundedRatios_revision.tex:1177-1209`): optimal reduced bounding constant of
`offDiagProj (a α^{23|1} + b α^{13|2} + c α^{12|3})` on `Δ_3^+(𝕋_p)`. -/
theorem triangular_p_three_optimalReducedConst_three {p a b c : ℝ}
    (hp : 0 ≤ p) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    optimalReducedConst (posTriangularSet 3 p) (offDiagProj (triangleRatioVec a b c)) =
      if b + c < a then (2 : ℝ) ^ (a * p)
      else if a + c < b then (2 : ℝ) ^ (b * p)
      else if a + b < c then (2 : ℝ) ^ (c * p)
      else (2 : ℝ) ^ (p * (a + b + c) / 2) := by
  simpa [triangleRatioVec_def] using
    triangular_p_three_optimalReducedConst (le_refl 3) hp ha hb hc

end Papers.arxiv_2510_25030
