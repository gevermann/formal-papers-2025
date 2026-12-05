module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Quentin Labriet, Lucia Morey, Luc Vinet,
   "Algebraic interpretation of discrete families of matrix valued orthogonal polynomials",
   arXiv:2510.25948 (v2), https://arxiv.org/abs/2510.25948. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_25948.KrawtchoukSecond2x2

/-!
# Errata Witnesses for §4.2 and Weight Inequivalence of §4.1 vs §4.2

Formalization of the remaining errata witnesses for Section 4.2 (`MVOP_algebrav4.tex`,
`lines 843–861`) and the matrix weight inequivalence Remark (`lines 859–861`) of
Labriet–Morey–Vinet, *Algebraic interpretation of discrete families of matrix valued orthogonal
polynomials* (`arXiv:2510.25948v2`).

- **Main declarations**: `krawtchoukSecond_threeTerm_zero_counterexample`,
  `krawtchoukSecond_not_deg1_poly_counterexample`, `krawtchoukSecond_diffEq_counterexample`,
  `krawtchoukWeightMat_sum_eq_one`, `krawtchoukSecondWeightMat_sum_eq_one`,
  `krawtchouk_weights_eq_zero`, `krawtchouk_weights_inequivalent`.
- **Source correspondence**: `lines 843–861`, weight inequivalence Remark (`lines 859–861`).
- **Source discrepancies**:
  1. `lines 843–851`: due to the corner coupling `E_0 ≠ 0` between `f_0` and `f_N`, the `k = 0`
     three-term recurrence (`lines 844–846`) fails
     (`krawtchoukSecond_threeTerm_zero_counterexample` at `N = 1, a = π/2, j = 0`), `Π'_1(j)`
     is not a degree-1 polynomial in `θ₂(j)` (`krawtchoukSecond_not_deg1_poly_counterexample`
     at `N = 2, a = π/2`), and the difference equation (`lines 849–851`) fails
     (`krawtchoukSecond_diffEq_counterexample` at `N = 1, a = π/2, k = 0, j = 0`).
-/

@[expose] public section

namespace Papers.arxiv_2510_25948

open Matrix Polynomial
open scoped ComplexConjugate InnerProductSpace Matrix.Module

/-! ### 1. Errata Counterexamples for §4.2 Recurrence, Polynomiality, and Difference Equation -/

section SecondErrataWitnesses

/-- Erratum counterexample (`lines 844–846`): at `N = 1, a = π/2, j = 0`, the `k = 0` three-term
recurrence fails both with `(krawtchoukSecondPaperA, krawtchoukSecondPaperB)` and with
`(krawtchoukSecondA, krawtchoukSecondB)` (due to the nonzero corner term `E_0 * Π'_1(0)`). -/
theorem krawtchoukSecond_threeTerm_zero_counterexample :
    let a := Real.pi / 2
    let ha0 : 0 < a := Real.pi_div_two_pos
    let haπ : a < Real.pi := by dsimp [a]; linarith [Real.pi_pos]
    let Pi'1 := krawtchoukSecondR 1 a 1 0 * (krawtchoukSecondL 1 a 0)⁻¹
    let θ0 := krawtchoukSecondTheta 1 a ha0 haπ 0
    (krawtchoukSecondPaperA 1 1)ᴴ * Pi'1 + krawtchoukSecondPaperB 1 0 ≠ θ0 ∧
    (krawtchoukSecondA 1 a 1)ᴴ * Pi'1 + krawtchoukSecondB 1 a 0 ≠ θ0 := by
  intro a ha0 haπ Pi'1 θ0
  have hcor := (krawtchoukSecond_orthogonality 1 a ha0 haπ
    krawtchoukSecondL_nonsingular_pi_div_two).2.2.2.2 (by omega) 0
  have h1fin : (⟨1, by omega⟩ : Fin 2) = 1 := rfl
  simp only [h1fin] at hcor
  simp only [Fin.val_zero] at hcor
  have hp : krawtchoukPParam a = 2⁻¹ := by
    simp [krawtchoukPParam_def, a, Real.cos_pi_div_two]
  have hK12 : ∀ r s : Fin 4, scalarKrawtchoukPoly r.1 s.1 2⁻¹ 3 =
      ![![1, 1, 1, 1], ![1, 1/3, -1/3, -1], ![1, -1/3, -1/3, 1], ![1, -1, 1, -1]] r s := by
    intro r s; rw [scalarKrawtchoukPoly_eq_sum 2⁻¹ (by omega)]
    fin_cases r <;> fin_cases s <;> simp [Finset.sum_range_succ, Nat.choose] <;> norm_num
  have hswap : krawtchoukSecondR 1 a 1 0 =
      Matrix.of ![![0, 1], ![1, 0]] * krawtchoukSecondL 1 a 0 := by
    have h10 := hK12 1 0; have h12 := hK12 1 2; have h20 := hK12 2 0
    have h22 := hK12 2 2; have h30 := hK12 3 0; have h32 := hK12 3 2
    dsimp at h10 h12 h20 h22 h30 h32
    have hn1 : krawtchoukNorm 3 2⁻¹ 1 = krawtchoukNorm 3 2⁻¹ 2 := by
      rw [krawtchoukNorm_def, krawtchoukNorm_def]; norm_num [Nat.choose]
    have hn3 : krawtchoukNorm 3 2⁻¹ 3 = 1 := by rw [krawtchoukNorm_def]; norm_num [Nat.choose]
    ext r c; rw [Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases r <;> fin_cases c <;>
      simp [krawtchoukSecondR_def, krawtchoukSecondL_def, krawtchoukKNormalized_def, hp, hn1, hn3,
        h10, h12, h20, h22, h30, h32]
  have hLunit := ((krawtchoukSecond_alternant_factorization 1 a ha0 haπ).2.2.2.2 0).1.mpr
    (krawtchoukSecondL_nonsingular_pi_div_two 0)
  simp only [Fin.val_zero] at hLunit
  have hPi1 : Pi'1 = Matrix.of ![![0, 1], ![1, 0]] := by
    dsimp [Pi'1]; rw [hswap, Matrix.mul_assoc,
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hLunit), Matrix.mul_one]
  have hE : krawtchoukSecondCorner 1 a * Pi'1 = Matrix.of ![![0, 0], ![0, 2]] := by
    have h4 : Real.sqrt 4 = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [hPi1]; ext r c; rw [Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases r <;> fin_cases c <;>
      simp [krawtchoukSecondCorner_def, a, Real.sin_pi_div_two, krawtchoukRhoMinus_def, h4]
  have hA : krawtchoukSecondPaperA 1 1 = krawtchoukSecondA 1 a 1 := by
    ext r c; fin_cases r <;> fin_cases c <;>
      simp [krawtchoukSecondPaperA_def, krawtchoukSecondA_def, a, Real.sin_pi_div_two]
  have hB0 : krawtchoukSecondB 1 a 0 = 0 := by
    ext r c; fin_cases r <;> fin_cases c <;> simp [krawtchoukSecondB_def, a, Real.cos_pi_div_two]
  have hPB0 : krawtchoukSecondPaperB 1 0 = Matrix.diagonal ![-3, 1] := by
    ext r c; fin_cases r <;> fin_cases c <;>
      simp [krawtchoukSecondPaperB_def, krawtchoukSecondLambdaMat_def]; norm_num
  have hA1 : (krawtchoukSecondA 1 a 1)ᴴ =
      Matrix.diagonal ![(Real.sqrt 3 : ℂ), (Real.sqrt 3 : ℂ)] := by
    ext r c; fin_cases r <;> fin_cases c <;>
      simp [krawtchoukSecondA_def, a, Real.sin_pi_div_two, krawtchoukRhoMinus_def]
  refine ⟨fun heq ↦ ?_, fun heq ↦ ?_⟩
  · have h00 := congr_fun (congr_fun (heq.trans hcor.symm) 0) 0
    change ((krawtchoukSecondPaperA 1 1)ᴴ * Pi'1 + krawtchoukSecondPaperB 1 0) 0 0 =
      ((krawtchoukSecondA 1 a 1)ᴴ * Pi'1 + krawtchoukSecondB 1 a 0 +
        krawtchoukSecondCorner 1 a * Pi'1) 0 0 at h00
    rw [hA, hE, hPi1, hA1, hB0, hPB0] at h00
    simp at h00
  · have h11 := congr_fun (congr_fun (heq.trans hcor.symm) 1) 1
    change ((krawtchoukSecondA 1 a 1)ᴴ * Pi'1 + krawtchoukSecondB 1 a 0) 1 1 =
      ((krawtchoukSecondA 1 a 1)ᴴ * Pi'1 + krawtchoukSecondB 1 a 0 +
        krawtchoukSecondCorner 1 a * Pi'1) 1 1 at h11
    rw [hE, hPi1, hA1, hB0] at h11
    simp at h11

/-- Erratum counterexample (`lines 843–847`): at `N = 2, a = π/2`, `L₂(j)` is invertible for all
`j : Fin 3`, yet `Π'_1(j) = R'_1(j) L₂(j)⁻¹` is not a degree-1 polynomial `C₁ * θ₂(j) + C₀` in
`θ₂(j)`. -/
theorem krawtchoukSecond_not_deg1_poly_counterexample :
    let a := Real.pi / 2
    let ha0 : 0 < a := Real.pi_div_two_pos
    let haπ : a < Real.pi := by dsimp [a]; linarith [Real.pi_pos]
    (∀ j : Fin 3, scalarKrawtchoukPoly 3 (j.1 + 3) (krawtchoukPParam a) 5 ≠
      scalarKrawtchoukPoly 3 j.1 (krawtchoukPParam a) 5) ∧
    ¬ ∃ C₁ C₀ : Matrix (Fin 2) (Fin 2) ℂ, ∀ j : Fin 3,
      krawtchoukSecondR 2 a 1 j.1 * (krawtchoukSecondL 2 a j.1)⁻¹ =
        C₁ * krawtchoukSecondTheta 2 a ha0 haπ j + C₀ := by
  intro a ha0 haπ
  have hp : krawtchoukPParam a = 2⁻¹ := by
    simp [krawtchoukPParam_def, a, Real.cos_pi_div_two]
  have hK1 : ∀ s : Fin 6,
      scalarKrawtchoukPoly 1 s.1 2⁻¹ 5 = ![1, 3/5, 1/5, -1/5, -3/5, -1] s := fun s ↦ by
    rw [scalarKrawtchoukPoly_one (by decide)]; fin_cases s <;> norm_num
  have hK3 : ∀ s : Fin 6,
      scalarKrawtchoukPoly 3 s.1 2⁻¹ 5 = ![1, -1/5, -1/5, 1/5, 1/5, -1] s := fun s ↦ by
    rw [scalarKrawtchoukPoly_eq_sum 2⁻¹ (by decide)]
    fin_cases s <;> simp [Finset.sum_range_succ, Nat.choose] <;> norm_num
  have hK4 : ∀ s : Fin 6,
      scalarKrawtchoukPoly 4 s.1 2⁻¹ 5 = ![1, -3/5, 1/5, 1/5, -3/5, 1] s := fun s ↦ by
    rw [scalarKrawtchoukPoly_eq_sum 2⁻¹ (by decide)]
    fin_cases s <;> simp [Finset.sum_range_succ, Nat.choose] <;> norm_num
  have hnondeg : ∀ j : Fin 3, scalarKrawtchoukPoly 3 (j.1 + 3) (krawtchoukPParam a) 5 ≠
      scalarKrawtchoukPoly 3 j.1 (krawtchoukPParam a) 5 := fun j ↦ by
    rw [hp]
    fin_cases j
    · have ha := hK3 3; have hb := hK3 0; dsimp at ha hb; rw [ha, hb]; norm_num
    · have ha := hK3 4; have hb := hK3 1; dsimp at ha hb; rw [ha, hb]; norm_num
    · have ha := hK3 5; have hb := hK3 2; dsimp at ha hb; rw [ha, hb]; norm_num
  refine ⟨hnondeg, fun ⟨C₁, C₀, hpoly⟩ ↦ ?_⟩
  let Lrat : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ
    | 0 => Matrix.of ![![1, 1], ![1, 1/5]]
    | 1 => Matrix.of ![![1, 1], ![-1/5, 1/5]]
    | 2 => Matrix.of ![![1, 1], ![-1/5, -1]]
  let Rrat : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ
    | 0 => Matrix.of ![![1, -1/5], ![1, 1/5]]
    | 1 => Matrix.of ![![3/5, -3/5], ![-3/5, -3/5]]
    | 2 => Matrix.of ![![1/5, -1], ![1/5, 1]]
  let Pt : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ
    | 0 => Matrix.of ![![-1/2, 3/2], ![0, 1]]
    | 1 => Matrix.of ![![0, -3], ![-3/5, 0]]
    | 2 => Matrix.of ![![1/2, 3/2], ![0, -1]]
  let Tt : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ
    | 0 => Matrix.of ![![-5/2, 15/2], ![-3/2, 13/2]]
    | 1 => Matrix.of ![![0, -15], ![-3/5, 0]]
    | 2 => Matrix.of ![![5/2, 15/2], ![-3/2, -13/2]]
  let SL : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![1, (Real.sqrt 10 : ℂ)]
  have h5ne : (Real.sqrt 5 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  have hn (k : ℕ) (c : ℝ) (hc : krawtchoukNorm 5 2⁻¹ k = 1 / c) :
      (Real.sqrt (krawtchoukNorm 5 2⁻¹ k))⁻¹ = Real.sqrt c := by
    rw [hc, one_div, Real.sqrt_inv, inv_inv]
  have hn1 := hn 1 5 (by rw [krawtchoukNorm_def]; norm_num [Nat.choose])
  have hn3 := hn 3 10 (by rw [krawtchoukNorm_def]; norm_num [Nat.choose])
  have hn4 := hn 4 5 (by rw [krawtchoukNorm_def]; norm_num [Nat.choose])
  have hL_eq : ∀ j : Fin 3, krawtchoukSecondL 2 a j.1 = SL * Lrat j := fun j ↦ by
    have h30 := hK3 0; have h31 := hK3 1; have h32 := hK3 2
    have h33 := hK3 3; have h34 := hK3 4; have h35 := hK3 5
    dsimp at h30 h31 h32 h33 h34 h35
    fin_cases j <;> ext r c <;> fin_cases r <;> fin_cases c <;>
      simp [krawtchoukSecondL_def, krawtchoukKNormalized_def, hp, SL, Lrat, hn3,
        h30, h31, h32, h33, h34, h35]
  have hR_eq : ∀ j : Fin 3, krawtchoukSecondR 2 a 1 j.1 = (Real.sqrt 5 : ℂ) • Rrat j := fun j ↦ by
    have h10 := hK1 0; have h11 := hK1 1; have h12 := hK1 2
    have h13 := hK1 3; have h14 := hK1 4; have h15 := hK1 5
    have h40 := hK4 0; have h41 := hK4 1; have h42 := hK4 2
    have h43 := hK4 3; have h44 := hK4 4; have h45 := hK4 5
    dsimp at h10 h11 h12 h13 h14 h15 h40 h41 h42 h43 h44 h45
    fin_cases j <;> ext r c <;> fin_cases r <;> fin_cases c <;>
      simp [krawtchoukSecondR_def, krawtchoukKNormalized_def, hp, Rrat, hn1, hn4,
        h10, h11, h12, h13, h14, h15, h40, h41, h42, h43, h44, h45]
  have hPt : ∀ j : Fin 3, Rrat j = Pt j * Lrat j := fun j ↦ by
    fin_cases j <;> ext r c <;> fin_cases r <;> fin_cases c <;>
      simp [Rrat, Pt, Lrat, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hTt : ∀ j : Fin 3, Lrat j * krawtchoukSecondAlpha 2 j = Tt j * Lrat j := fun j ↦ by
    fin_cases j <;> ext r c <;> fin_cases r <;> fin_cases c <;>
      simp [Lrat, krawtchoukSecondAlpha_def, Tt, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hLunit : ∀ j : Fin 3, IsUnit (krawtchoukSecondL 2 a j.1) := fun j ↦
    ((krawtchoukSecond_alternant_factorization 2 a ha0 haπ).2.2.2.2 j).1.mpr (hnondeg j)
  have hLrat_unit : ∀ j : Fin 3, IsUnit (Lrat j) := fun j ↦ by
    rw [Matrix.isUnit_iff_isUnit_det]; fin_cases j <;>
      simp [Lrat, Matrix.det_fin_two] <;> norm_num
  have hθ := (krawtchoukSecond_orthogonality 2 a ha0 haπ hnondeg).2.2.1
  let D₁ : Matrix (Fin 2) (Fin 2) ℂ := ((Real.sqrt 5 : ℂ)⁻¹ • C₁) * SL
  let D₀ : Matrix (Fin 2) (Fin 2) ℂ := ((Real.sqrt 5 : ℂ)⁻¹ • C₀) * SL
  have hD : ∀ j : Fin 3, Pt j = D₁ * Tt j + D₀ := fun j ↦ by
    have hmul := congrArg (fun M ↦ ((Real.sqrt 5 : ℂ)⁻¹ • M) * krawtchoukSecondL 2 a j.1) (hpoly j)
    rw [Matrix.smul_mul, mul_assoc, Matrix.nonsing_inv_mul _
      ((Matrix.isUnit_iff_isUnit_det _).mp (hLunit j)), mul_one, hR_eq j, smul_smul,
      inv_mul_cancel₀ h5ne, one_smul, hPt j, Matrix.smul_mul, add_mul, smul_add] at hmul
    rw [hθ j, mul_assoc, mul_assoc, Matrix.nonsing_inv_mul _
      ((Matrix.isUnit_iff_isUnit_det _).mp (hLunit j)), mul_one, hL_eq j, mul_assoc SL,
      hTt j] at hmul
    have hmul' : Pt j * Lrat j = (D₁ * Tt j + D₀) * Lrat j := by
      simpa [D₁, D₀, add_mul, Matrix.smul_mul, Matrix.mul_smul, mul_assoc] using hmul
    have hinv := congrArg (· * (Lrat j)⁻¹) hmul'
    simpa [mul_assoc, Matrix.mul_nonsing_inv _
      ((Matrix.isUnit_iff_isUnit_det _).mp (hLrat_unit j))] using hinv
  have hdiff := congrArg₂ (· - ·) (hD 0) (hD 2)
  have hD10 : D₁ 1 0 = 0 := by
    have h10 := congr_fun (congr_fun hdiff 1) 0
    dsimp only [Pt, Tt] at h10
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at h10
    have h10' : (-5 : ℂ) * D₁ 1 0 = 0 := by linear_combination -h10
    exact mul_left_cancel₀ (by norm_num : (-5 : ℂ) ≠ 0) (by simpa using h10')
  have hD11 : D₁ 1 1 = 2 / 13 := by
    have h11 := congr_fun (congr_fun hdiff 1) 1
    dsimp only [Pt, Tt] at h11
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, hD10] at h11
    have h11' : (2 : ℂ) = D₁ 1 1 * 13 := by linear_combination h11
    exact eq_div_of_mul_eq (by norm_num) h11'.symm
  have hlin := congr_fun (congr_fun (show Pt 0 + Pt 2 - (2 : Matrix (Fin 2) (Fin 2) ℂ) * Pt 1 =
      D₁ * (Tt 0 + Tt 2 - (2 : Matrix (Fin 2) (Fin 2) ℂ) * Tt 1) by
        rw [hD 0, hD 1, hD 2]; noncomm_ring) 1) 0
  dsimp only [Pt, Tt] at hlin
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_two,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.ofNat_apply,
    hD10, hD11] at hlin
  norm_num at hlin

/-- Erratum counterexample (`lines 849–851`): at `N = 1, a = π/2, k = 0, j = 0`, the printed
difference equation fails at `(0, 0)` for both `Λ₂(0)` and `Λ₂(0)^2`, and with either
un-inverted `(f_0, Φ'_0)` or inverted `(f_0, Φ'_0)⁻¹` on the right. -/
theorem krawtchoukSecond_diffEq_counterexample :
    let a := Real.pi / 2
    let ha0 : 0 < a := Real.pi_div_two_pos
    let haπ : a < Real.pi := by dsimp [a]; linarith [Real.pi_pos]
    let M0 : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ :=
      fun j ↦ matInner (n := 2) (krawtchoukSecondF 1 0) (krawtchoukSecondPhi 1 a ha0 haπ j)
    let rhsUninv := M0 1 * krawtchoukSecondPaperA 1 1 * M0 0 +
      M0 0 * krawtchoukSecondPaperB 1 0 * M0 0
    let rhsInv := M0 1 * krawtchoukSecondA 1 a 1 * (M0 0)⁻¹ +
      M0 0 * krawtchoukSecondB 1 a 0 * (M0 0)⁻¹
    krawtchoukSecondLambdaMat 1 0 ≠ rhsUninv ∧
    krawtchoukSecondLambdaMat 1 0 ^ 2 ≠ rhsUninv ∧
    krawtchoukSecondLambdaMat 1 0 ≠ rhsInv ∧
    krawtchoukSecondLambdaMat 1 0 ^ 2 ≠ rhsInv := by
  intro a ha0 haπ M0 rhsUninv rhsInv
  have hp : krawtchoukPParam a = 1 / 2 := by simp [krawtchoukPParam_def, a, Real.cos_pi_div_two]
  have hK : ∀ r s : Fin 4, scalarKrawtchoukPoly r.1 s.1 (1 / 2) 3 =
      ![![1, 1, 1, 1], ![1, 1/3, -1/3, -1], ![1, -1/3, -1/3, 1], ![1, -1, 1, -1]] r s := by
    intro r s; rw [scalarKrawtchoukPoly_eq_sum (1 / 2) (by omega)]
    fin_cases r <;> fin_cases s <;> simp [Finset.sum_range_succ, Nat.choose] <;> norm_num
  have hsqrt3_inv : (Real.sqrt (1 / 3))⁻¹ = Real.sqrt 3 := by
    rw [Real.sqrt_div (by norm_num), Real.sqrt_one, one_div, inv_inv]
  have hsqrt38 : Real.sqrt (3 / 8) = Real.sqrt (1 / 8) * Real.sqrt 3 := by
    rw [show (3 : ℝ) / 8 = (1 / 8) * 3 by norm_num, Real.sqrt_mul (by norm_num)]
  have h3 : (Real.sqrt 3 : ℂ) * (Real.sqrt 3 : ℂ) = 3 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
  have h3_alg : (1 / 3 : ℂ) * (Real.sqrt 3 : ℂ) * ((Real.sqrt 3 : ℂ) / (Real.sqrt 8 : ℂ)) =
      (Real.sqrt 8 : ℂ)⁻¹ := by
    have h8ne : (Real.sqrt 8 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
    field_simp; linear_combination h3
  have hm_entry (j r s : Fin 2) : M0 j r s =
      ((scalarKrawtchoukPoly (2 * r.1) (j.1 + 2 * s.1) (1 / 2) 3 *
        (Real.sqrt (krawtchoukNorm 3 (1 / 2) (2 * r.1)))⁻¹ *
        Real.sqrt (krawtchoukWeight 3 (1 / 2) (j.1 + 2 * s.1)) : ℝ) : ℂ) := by
    have hin := krawtchoukKet_inner_krawtchoukPhi_sqrt 3 a
      (krawtchoukSecondIndexEquiv 1 (0, r)) (krawtchoukSecondIndexEquiv 1 (j, s))
    dsimp only [M0]
    rw [matInner_fun_apply, krawtchoukSecondF_apply, krawtchoukSecondPhi_apply,
      ← inner_conj_symm, hin, Complex.conj_ofReal, hp]
    simp [show 0 + r.1 * 2 = 2 * r.1 by omega, show j.1 + s.1 * 2 = j.1 + 2 * s.1 by omega,
      mul_assoc]
  have hm00 : M0 0 = ((Real.sqrt (1 / 8) : ℝ) : ℂ) • Matrix.of ![![1, (Real.sqrt 3 : ℂ)],
      ![(Real.sqrt 3 : ℂ), -1]] := by
    ext r s; rw [hm_entry 0 r s]; fin_cases r <;> fin_cases s
    · have h := hK 0 0; dsimp at h ⊢
      rw [h, krawtchoukNorm_def, krawtchoukWeight_def]; norm_num
    · have h := hK 0 2; dsimp at h ⊢
      rw [h, krawtchoukNorm_def, krawtchoukWeight_def]
      norm_num [hsqrt38, mul_comm (Real.sqrt 3)]
    · have h := hK 2 0; dsimp at h ⊢
      rw [h, krawtchoukNorm_def, krawtchoukWeight_def]; norm_num [hsqrt3_inv, mul_comm]
    · have h := hK 2 2; dsimp at h ⊢
      rw [h, krawtchoukNorm_def, krawtchoukWeight_def]
      norm_num; exact h3_alg
  have hm01 : M0 1 = ((Real.sqrt (1 / 8) : ℝ) : ℂ) • Matrix.of ![![(Real.sqrt 3 : ℂ), 1],
      ![-1, (Real.sqrt 3 : ℂ)]] := by
    ext r s; rw [hm_entry 1 r s]; fin_cases r <;> fin_cases s
    · have h := hK 0 1; dsimp at h ⊢
      rw [h, krawtchoukNorm_def, krawtchoukWeight_def]
      norm_num [hsqrt38, mul_comm (Real.sqrt 3)]
    · have h := hK 0 3; dsimp at h ⊢
      rw [h, krawtchoukNorm_def, krawtchoukWeight_def]; norm_num
    · have h := hK 2 1; dsimp at h ⊢
      rw [h, krawtchoukNorm_def, krawtchoukWeight_def]
      norm_num; exact h3_alg
    · have h := hK 2 3; dsimp at h ⊢
      rw [h, krawtchoukNorm_def, krawtchoukWeight_def]; norm_num [hsqrt3_inv, mul_comm]
  have hm0_inv : (M0 0)⁻¹ = (2 : ℂ) • M0 0 := by
    refine Matrix.inv_eq_right_inv ?_
    rw [hm00, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_smul,
      mul_assoc (2 : ℂ), ← Complex.ofReal_mul,
      Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 1 / 8)]
    ext r c; fin_cases r <;> fin_cases c <;>
      simp [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 3)] <;> norm_num
  have hPA : krawtchoukSecondPaperA 1 1 =
      Matrix.diagonal ![(Real.sqrt 3 : ℂ), (Real.sqrt 3 : ℂ)] := by
    ext r c; fin_cases r <;> fin_cases c <;>
      simp [krawtchoukSecondPaperA_def, krawtchoukRhoMinus_def]
  have hPB : krawtchoukSecondPaperB 1 0 = Matrix.diagonal ![-3, 1] := by
    ext r c; fin_cases r <;> fin_cases c <;>
      simp [krawtchoukSecondPaperB_def, krawtchoukSecondLambdaMat_def]; norm_num
  have hA : krawtchoukSecondA 1 a 1 =
      Matrix.diagonal ![(Real.sqrt 3 : ℂ), (Real.sqrt 3 : ℂ)] := by
    ext r c; fin_cases r <;> fin_cases c <;>
      simp [krawtchoukSecondA_def, krawtchoukRhoMinus_def, a, Real.sin_pi_div_two]
  have hB : krawtchoukSecondB 1 a 0 = 0 := by
    ext r c; fin_cases r <;> fin_cases c <;>
      simp [krawtchoukSecondB_def, a, Real.cos_pi_div_two]
  have h8 : ((Real.sqrt (1 / 8) : ℝ) : ℂ) * ((Real.sqrt (1 / 8) : ℝ) : ℂ) = 1 / 8 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
  have hM1AM0 : (M0 1 * krawtchoukSecondA 1 a 1 * M0 0) 0 0 = 3 / 4 := by
    rw [hm01, hA, hm00, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul, smul_smul,
      Matrix.smul_apply, smul_eq_mul, h8, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [Fin.isValue, Matrix.diagonal_apply, Fin.reduceEq, ↓reduceIte, mul_zero,
      add_zero, zero_add, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    linear_combination (1 / 4 : ℂ) * h3
  have hUn00 : rhsUninv 0 0 = 3 / 4 := by
    have hM0BM0 : (M0 0 * krawtchoukSecondPaperB 1 0 * M0 0) 0 0 = 0 := by
      rw [hm00, hPB, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul, smul_smul,
        Matrix.smul_apply, smul_eq_mul, h8, Matrix.mul_apply, Fin.sum_univ_two,
        Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two]
      simp only [Fin.isValue, Matrix.diagonal_apply, Fin.reduceEq, ↓reduceIte, mul_zero,
        add_zero, zero_add, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      have h3sq : ((Real.sqrt 3 : ℝ) : ℂ) ^ 2 = 3 := by rw [sq, h3]
      linear_combination (1 / 8 : ℂ) * h3sq
    have hM1P : (M0 1 * krawtchoukSecondPaperA 1 1 * M0 0) 0 0 = 3 / 4 := by
      rw [hPA, ← hA]; exact hM1AM0
    dsimp [rhsUninv]; rw [hM1P, hM0BM0, add_zero]
  have hInv00 : rhsInv 0 0 = 3 / 2 := by
    have hInvMat : rhsInv = (2 : ℂ) • (M0 1 * krawtchoukSecondA 1 a 1 * M0 0) := by
      dsimp [rhsInv]; rw [hm0_inv, hB, Matrix.mul_zero, Matrix.zero_mul, add_zero, Matrix.mul_smul]
    rw [hInvMat, Matrix.smul_apply, smul_eq_mul, hM1AM0]; norm_num
  have hL00 : (krawtchoukSecondLambdaMat 1 0) 0 0 = -3 := by
    simp [krawtchoukSecondLambdaMat_def]
  have hL200 : (krawtchoukSecondLambdaMat 1 0 ^ 2) 0 0 = 9 := by
    simp [sq, krawtchoukSecondLambdaMat_def, Matrix.mul_apply, Fin.sum_univ_two]; norm_num
  refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩ <;>
    have h00 := congr_fun (congr_fun h 0) 0 <;>
    simp only [hL00, hL200, hUn00, hInv00] at h00 <;> norm_num at h00

end SecondErrataWitnesses

/-! ### 2. Inequivalence of §4.1 and §4.2 Matrix Weights (`lines 859–861`) -/

section WeightInequivalence

private lemma matInner_sum_mul_conj_eq_one {n d : ℕ} {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (u v : Module.Basis (Fin d) (Matrix (Fin n) (Fin n) ℂ) (Fin n → V))
    (hu : IsMatOrthonormal (n := n) u) (hv : IsMatOrthonormal (n := n) v) (r : Fin d) :
    (∑ j : Fin d, mvopWeight (n := n) (u r) (v j)) = 1 := by
  simpa [mvopWeight_def] using matInner_parseval_fin u v hu hv r r

/-- Normalization sum `∑ j, W₁(j) = 1` for the §4.1 weight matrix. -/
theorem krawtchoukWeightMat_sum_eq_one (n N : ℕ) [NeZero n] (a : ℝ) (ha0 : 0 < a)
    (haπ : a < Real.pi) :
    (∑ j : Fin (N + 1), krawtchoukWeightMat n N a ha0 haπ j) = 1 :=
  matInner_sum_mul_conj_eq_one (krawtchoukBlockE n N) (krawtchoukBlockPhi n N a ha0 haπ)
    (krawtchoukBlockE_orthonormal n N) (krawtchoukBlockPhi_orthonormal n N a ha0 haπ) 0

/-- Normalization sum `∑ j, W₂(j) = 1` for the §4.2 weight matrix. -/
theorem krawtchoukSecondWeightMat_sum_eq_one (N : ℕ) (a : ℝ) (ha0 : 0 < a) (haπ : a < Real.pi) :
    (∑ j : Fin (N + 1), krawtchoukSecondWeightMat N a ha0 haπ j) = 1 :=
  matInner_sum_mul_conj_eq_one (krawtchoukSecondF N) (krawtchoukSecondPhi N a ha0 haπ)
    (krawtchoukSecondF_orthonormal N) (krawtchoukSecondPhi_orthonormal N a ha0 haπ) 0

/-- Boundary coincidence (`N = 0`): for `N = 0` (`m = 1`), `W₂(0) = W₁(0) = 1`. -/
theorem krawtchouk_weights_eq_zero (a : ℝ) (ha0 : 0 < a) (haπ : a < Real.pi) :
    krawtchoukSecondWeightMat 0 a ha0 haπ 0 = 1 ∧
      krawtchoukWeightMat 2 0 a ha0 haπ 0 = 1 := by
  refine ⟨?_, ?_⟩
  · simpa using krawtchoukSecondWeightMat_sum_eq_one 0 a ha0 haπ
  · simpa using krawtchoukWeightMat_sum_eq_one 2 0 a ha0 haπ

private noncomputable def realOverlap (m : ℕ) (a : ℝ) (k j : ℕ) : ℝ :=
  scalarKrawtchoukPoly k j (krawtchoukPParam a) m *
    (Real.sqrt (krawtchoukNorm m (krawtchoukPParam a) k))⁻¹ *
    Real.sqrt (krawtchoukWeight m (krawtchoukPParam a) j)

private lemma realOverlap_sq {m : ℕ} {a : ℝ} (ha0 : 0 < a) (haπ : a < Real.pi) {k j : ℕ}
    (hk : k ≤ m) (hj : j ≤ m) :
    realOverlap m a k j ^ 2 =
      scalarKrawtchoukPoly k j (krawtchoukPParam a) m ^ 2 *
        (krawtchoukNorm m (krawtchoukPParam a) k)⁻¹ *
        krawtchoukWeight m (krawtchoukPParam a) j := by
  have hp0 := krawtchoukPParam_pos ha0 haπ
  have hp1 := krawtchoukPParam_lt_one ha0 haπ
  rw [realOverlap, mul_pow, mul_pow, inv_pow,
    Real.sq_sqrt (krawtchoukNorm_pos hp0 hp1 hk).le,
    Real.sq_sqrt (krawtchoukWeight_pos hp0 hp1 hj).le]

private lemma realOverlap_sq_symm {m : ℕ} {a : ℝ} (ha0 : 0 < a) (haπ : a < Real.pi)
    (k j : Fin (m + 1)) :
    realOverlap m a k.1 j.1 ^ 2 = realOverlap m a j.1 k.1 ^ 2 := by
  have h := congrArg (fun z : ℂ ↦ z * star z)
    (krawtchoukKet_inner_krawtchoukPhi_symm m a ha0 haπ k j)
  rw [krawtchoukKet_inner_krawtchoukPhi_sqrt, krawtchoukKet_inner_krawtchoukPhi_sqrt] at h
  simp only [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul] at h
  simpa only [realOverlap, sq] using Complex.ofReal_injective h

private lemma trace_mvopWeight_eq {m : ℕ} (a : ℝ) (k₀ k₁ j₀ j₁ : Fin (m + 1))
    (u v : Fin 2 → KrawtchoukSpace m)
    (hu0 : u 0 = krawtchoukKet m k₀) (hu1 : u 1 = krawtchoukKet m k₁)
    (hv0 : v 0 = krawtchoukPhi m a j₀) (hv1 : v 1 = krawtchoukPhi m a j₁) :
    (mvopWeight (n := 2) u v).trace =
      ((realOverlap m a k₀.1 j₀.1 ^ 2 + realOverlap m a k₀.1 j₁.1 ^ 2 +
        realOverlap m a k₁.1 j₀.1 ^ 2 + realOverlap m a k₁.1 j₁.1 ^ 2 : ℝ) : ℂ) := by
  have hu (r : Fin 2) : u r = krawtchoukKet m (if r = 0 then k₀ else k₁) := by
    fin_cases r <;> [exact hu0; exact hu1]
  have hv (s : Fin 2) : v s = krawtchoukPhi m a (if s = 0 then j₀ else j₁) := by
    fin_cases s <;> [exact hv0; exact hv1]
  have hm (r s : Fin 2) : matInner (n := 2) u v r s =
      (realOverlap m a (if r = 0 then k₀.1 else k₁.1) (if s = 0 then j₀.1 else j₁.1) : ℂ) := by
    rw [matInner_fun_apply, ← inner_conj_symm, hu r, hv s,
      krawtchoukKet_inner_krawtchoukPhi_sqrt, Complex.conj_ofReal, apply_ite Fin.val,
      apply_ite Fin.val]; rfl
  rw [mvopWeight_def, Matrix.trace_fin_two, Matrix.mul_apply, Matrix.mul_apply]
  simp only [Fin.sum_univ_two, conjTranspose_apply, hm, RCLike.star_def, Complex.conj_ofReal,
    Fin.reduceEq, ↓reduceIte, ← sq, ← Complex.ofReal_pow, ← Complex.ofReal_add]
  exact congrArg Complex.ofReal (by ring)

private lemma scalarKrawtchoukPoly_top {k m : ℕ} (hk : k ≤ m) {p : ℝ} (hp : p ≠ 0) :
    scalarKrawtchoukPoly k m p m = (-(1 - p) / p) ^ k := by
  rw [scalarKrawtchoukPoly_eq_sum p hk, show -(1 - p) / p = -p⁻¹ + 1 by field_simp; ring,
    add_pow]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hik := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hm : (m.choose i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos (hik.trans hk)).ne'
  rw [one_pow, mul_one, neg_eq_neg_one_mul (p⁻¹), mul_pow, inv_pow]; field_simp

private lemma choose_two_mul_add_one_gt (N : ℕ) (hN : 2 ≤ N) :
    4 * N ^ 2 + 3 < 2 * (2 * N + 1).choose (N + 1) := by
  induction N, hN using Nat.le_induction with
  | base => decide
  | succ N hN ih =>
    have hc1 : (N + 1) * (2 * N + 2).choose (N + 1) =
        2 * (N + 1) * (2 * N + 1).choose (N + 1) := by
      have h1 := Nat.add_one_mul_choose_eq (2 * N + 1) N
      have h2 := Nat.choose_symm_add (a := N) (b := N + 1)
      rw [show N + (N + 1) = 2 * N + 1 by omega] at h2; rw [h2] at h1; linarith
    have hc2 : (2 * N + 2).choose (N + 1) = 2 * (2 * N + 1).choose (N + 1) :=
      Nat.eq_of_mul_eq_mul_left (Nat.succ_pos N) (by linarith)
    have hc3 : (N + 2) * (2 * (N + 1) + 1).choose (N + 2) =
        2 * (2 * N + 3) * (2 * N + 1).choose (N + 1) := by
      have h1 := Nat.add_one_mul_choose_eq (2 * N + 2) (N + 1)
      rw [show 2 * N + 2 + 1 = 2 * (N + 1) + 1 by omega, show N + 1 + 1 = N + 2 by omega,
        hc2] at h1; linarith
    have hmul : (4 * (N + 1) ^ 2 + 3) * (N + 2) <
        (2 * (2 * (N + 1) + 1).choose (N + 2)) * (N + 2) := by
      have h1 : 2 * (2 * N + 3) * (4 * N ^ 2 + 3) <
          2 * (2 * N + 3) * (2 * (2 * N + 1).choose (N + 1)) :=
        Nat.mul_lt_mul_of_pos_left ih (by omega)
      have h2 : (4 * (N + 1) ^ 2 + 3) * (N + 2) ≤ 2 * (2 * N + 3) * (4 * N ^ 2 + 3) := by nlinarith
      linarith [hc3]
    exact lt_of_mul_lt_mul_right hmul (Nat.zero_le _)

private lemma trace_gap_ineq {N : ℕ} (hN : 2 ≤ N) {x y : ℝ}
    (hx : 0 < x) (hy : 0 < y) (hxy : x ≤ y) (hhalf : 1 / 2 ≤ y) (hsum : x + y = 1) :
    x ^ (2 * N - 1) * (2 * x + 4 * (N : ℝ) ^ 2 * y ^ 2) <
      x ^ (2 * N + 1) + 2 * (((2 * N + 1).choose (N + 1) : ℕ) : ℝ) * y ^ (N + 1) * x ^ N := by
  have h1 : x ^ (2 * N - 1) * x ^ 2 = x ^ (2 * N + 1) := by
    rw [← pow_add, show 2 * N - 1 + 2 = 2 * N + 1 by omega]
  have h2 : x ^ (2 * N - 1) = x ^ N * x ^ (N - 1) := by
    rw [← pow_add, show N + (N - 1) = 2 * N - 1 by omega]
  have h3 : 2 * x + 4 * (N : ℝ) ^ 2 * y ^ 2 ≤ x ^ 2 + (4 * (N : ℝ) ^ 2 + 3) * y ^ 2 := by
    have hxy2 : x ≤ 2 * y ^ 2 := by nlinarith
    have hxyy : x * y ≤ y ^ 2 := by nlinarith
    nlinarith [show (2 - x) = 1 + y by linarith]
  have h4 : x ^ (2 * N - 1) * (2 * x + 4 * (N : ℝ) ^ 2 * y ^ 2) ≤
      x ^ (2 * N + 1) + (4 * (N : ℝ) ^ 2 + 3) * y ^ (N + 1) * x ^ N := by
    have ha := mul_le_mul_of_nonneg_left h3 (pow_nonneg hx.le (2 * N - 1))
    have hb : x ^ (N - 1) ≤ y ^ (N - 1) := pow_le_pow_left₀ hx.le hxy _
    have hc : x ^ (2 * N - 1) * ((4 * (N : ℝ) ^ 2 + 3) * y ^ 2) ≤
        (4 * (N : ℝ) ^ 2 + 3) * y ^ (N + 1) * x ^ N := by
      rw [h2, show y ^ (N + 1) = y ^ (N - 1) * y ^ 2 by rw [← pow_add]; congr 1; omega]
      nlinarith [mul_le_mul_of_nonneg_left hb
        (by positivity : 0 ≤ (4 * (N : ℝ) ^ 2 + 3) * y ^ 2 * x ^ N)]
    linarith [h1]
  have hch : (4 * (N : ℝ) ^ 2 + 3) < 2 * (((2 * N + 1).choose (N + 1) : ℕ) : ℝ) := by
    exact_mod_cast choose_two_mul_add_one_gt N hN
  have hpos : 0 < y ^ (N + 1) * x ^ N := by positivity
  nlinarith

private lemma krawtchouk_weights_inequivalent_one {a : ℝ} (ha0 : 0 < a) (haπ : a < Real.pi)
    (hdet : ∀ j : Fin 2, (krawtchoukSecondWeightMat 1 a ha0 haπ j).det =
      (krawtchoukWeightMat 2 1 a ha0 haπ j).det) : False := by
  let p := krawtchoukPParam a
  have hp0 : 0 < p := krawtchoukPParam_pos ha0 haπ
  have hp1 : p < 1 := krawtchoukPParam_lt_one ha0 haπ
  have hK2 : ∀ r s : Fin 4, scalarKrawtchoukPoly r.1 s.1 p 3 =
      if r.1 = 1 then 1 - (s.1 : ℝ) / (3 * p)
      else if r.1 = 2 then 1 - 2 * (s.1 : ℝ) / (3 * p) + ((s.1.choose 2 : ℝ) / (3 * p ^ 2))
      else scalarKrawtchoukPoly r.1 s.1 p 3 := by
    intro r s
    split_ifs with hr1 hr2
    · rw [hr1, scalarKrawtchoukPoly_one (by decide)]; push_cast; ring
    · rw [hr2, scalarKrawtchoukPoly_eq_sum p (by decide), Finset.sum_range_succ,
        Finset.sum_range_succ, Finset.sum_range_one]
      simp; ring
    · rfl
  have hL1 : ∀ j : Fin 2, (krawtchoukAlternantL 2 1 a j.1).det ^ 2 =
      ((1 / (3 * p * (1 - p)) : ℝ) : ℂ) := fun j ↦ by
    rw [krawtchoukAlternantL_det 2 1 a ha0 haπ j.1, Fin.prod_univ_two, Finset.prod_range_succ,
      Finset.prod_range_one]
    simp only [Fin.val_zero, Fin.val_one, Nat.choose_zero_right, Nat.factorial_zero,
      Nat.factorial_one, pow_zero, pow_one, Nat.cast_one, mul_one, krawtchoukNorm_def,
      show 2 * 1 + 2 - 1 = 3 by decide, show Nat.choose 3 1 = 3 by decide,
      ← Complex.ofReal_mul, ← Complex.ofReal_pow]
    refine congrArg Complex.ofReal ?_
    have hsq : (Real.sqrt (1 / 3 * ((1 - p) / p))) ^ 2 = 1 / 3 * ((1 - p) / p) :=
      Real.sq_sqrt (mul_nonneg (by norm_num) (div_nonneg (sub_pos.mpr hp1).le hp0.le))
    have hsq1 : (Real.sqrt (1 / 1 : ℝ)) ^ 2 = 1 := by norm_num
    dsimp [p] at hsq ⊢
    rw [mul_pow, div_pow, div_pow, mul_pow, inv_pow, inv_pow, hsq, hsq1]
    field_simp [hp0.ne', (sub_pos.mpr hp1).ne']
  have hW1_det (j : Fin 2) : (krawtchoukWeightMat 2 1 a ha0 haπ j).det =
      ((krawtchoukWeight 3 p (2 * j.1) * krawtchoukWeight 3 p (2 * j.1 + 1) /
        (3 * p * (1 - p)) : ℝ) : ℂ) := by
    have hfac := (krawtchoukAlternant_factorization 2 1 a ha0 haπ).2.2.1 j
    have hre : ∃ r : ℝ, (krawtchoukAlternantL 2 1 a j.1).det = (r : ℂ) := by
      rw [krawtchoukAlternantL_det 2 1 a ha0 haπ j.1, Fin.prod_univ_two, Finset.prod_range_succ,
        Finset.prod_range_one]
      simp only [Fin.val_zero, Fin.val_one, krawtchoukNorm_def, ← Complex.ofReal_natCast,
        ← Complex.ofReal_mul]
      exact ⟨_, rfl⟩
    rcases hre with ⟨r, hr⟩
    have hmul : (krawtchoukAlternantL 2 1 a j.1 * krawtchoukDiagW 2 1 a j.1 *
        (krawtchoukAlternantL 2 1 a j.1)ᴴ).det =
        (krawtchoukAlternantL 2 1 a j.1).det ^ 2 * (krawtchoukDiagW 2 1 a j.1).det := by
      rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_conjTranspose, hr, RCLike.star_def,
        Complex.conj_ofReal]; ring
    rw [hfac, hmul, hL1 j]
    simp only [krawtchoukDiagW_def, diagW_def, Matrix.det_diagonal, Fin.prod_univ_two,
      Fin.val_zero, Fin.val_one, add_zero, show 2 * 1 + 2 - 1 = 3 by decide,
      ← Complex.ofReal_mul]
    refine congrArg Complex.ofReal ?_; dsimp [p]; field_simp [hp0.ne', (sub_pos.mpr hp1).ne']
  have hW2_det (j : Fin 2) : (krawtchoukSecondWeightMat 1 a ha0 haπ j).det =
      (((scalarKrawtchoukPoly 2 (j.1 + 2) p 3 - scalarKrawtchoukPoly 2 j.1 p 3) ^ 2 *
        (krawtchoukNorm 3 p 2)⁻¹ * krawtchoukWeight 3 p j.1 *
        krawtchoukWeight 3 p (j.1 + 2) : ℝ) : ℂ) := by
    have hfac := (krawtchoukSecond_alternant_factorization 1 a ha0 haπ).2.2.1 j
    have hdt := (krawtchoukSecond_alternant_factorization 1 a ha0 haπ).2.2.2.1 j.1
    rw [hfac, Matrix.det_mul, Matrix.det_mul, Matrix.det_conjTranspose, mul_comm _ (star _),
      ← mul_assoc, hdt, RCLike.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
      krawtchoukSecondD_def, Matrix.det_diagonal, Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, show j.1 + 1 + 1 = j.1 + 2 by omega,
      ← Complex.ofReal_mul]; refine congrArg Complex.ofReal ?_
    have hn : 0 ≤ krawtchoukNorm 3 p 2 := (krawtchoukNorm_pos hp0 hp1 (by omega)).le
    dsimp [p] at hn ⊢
    rw [show ∀ x y : ℝ, x * y * (x * y) = x ^ 2 * y ^ 2 from fun _ _ ↦ by ring,
      inv_pow, Real.sq_sqrt hn]; ring
  have hd0 := Complex.ofReal_injective ((hW2_det 0).symm.trans ((hdet 0).trans (hW1_det 0)))
  have hd1 := Complex.ofReal_injective ((hW2_det 1).symm.trans ((hdet 1).trans (hW1_det 1)))
  simp only [Fin.val_zero, Fin.val_one, zero_add, mul_zero, mul_one] at hd0 hd1
  have hK20 : scalarKrawtchoukPoly 2 0 p 3 = 1 := by simpa using hK2 2 0
  have hK21 : scalarKrawtchoukPoly 2 1 p 3 = 1 - 2 / (3 * p) := by simpa using hK2 2 1
  have hK22 : scalarKrawtchoukPoly 2 2 p 3 = 1 - 4 / (3 * p) + 1 / (3 * p ^ 2) := by
    have h := hK2 2 2; dsimp at h; rw [h]; norm_num [Nat.choose]
  have hK23 : scalarKrawtchoukPoly 2 3 p 3 = 1 - 2 / p + 1 / p ^ 2 := by
    have h := hK2 2 3; dsimp at h; rw [h]; norm_num [Nat.choose]; ring
  rw [hK22, hK20] at hd0; rw [hK23, hK21] at hd1
  simp only [krawtchoukNorm_def, krawtchoukWeight_def] at hd0 hd1
  norm_num [Nat.choose] at hd0 hd1
  have hp25 : p = 2 / 5 := by
    dsimp [p] at *; field_simp [hp0.ne', (sub_pos.mpr hp1).ne'] at hd0
    have hfac : (3 * p) * (2 - 5 * p) = 0 := by linear_combination -hd0
    rcases mul_eq_zero.mp hfac with h0 | h0 <;> linarith
  have hp35 : p = 3 / 5 := by
    dsimp [p] at *; field_simp [hp0.ne', (sub_pos.mpr hp1).ne'] at hd1
    have hfac : (5 * p - 3) * (3 * (1 - p)) = 0 := by linear_combination -hd1
    rcases mul_eq_zero.mp hfac with h0 | h0 <;> linarith
  linarith

private lemma krawtchouk_weights_inequivalent_ge_two {N : ℕ} (hN2 : 2 ≤ N) {a : ℝ}
    (ha0 : 0 < a) (haπ : a < Real.pi)
    (htr_re : ∀ j : Fin (N + 1), (krawtchoukSecondWeightMat N a ha0 haπ j).trace.re =
      (krawtchoukWeightMat 2 N a ha0 haπ j).trace.re) : False := by
  let p := krawtchoukPParam a
  have hp0 : 0 < p := krawtchoukPParam_pos ha0 haπ
  have hp1 : p < 1 := krawtchoukPParam_lt_one ha0 haπ
  let m := 2 * N + 1
  have hm_pos : 1 ≤ m := by omega
  have hm_ne : ((m : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hm2 : 2 * N + 2 - 1 = m := by omega
  have hW1_tr0 : (krawtchoukWeightMat 2 N a ha0 haπ 0).trace =
      (((1 - p) ^ (2 * N - 1) * (2 * (1 - p) + 4 * (N : ℝ) ^ 2 * p ^ 2) : ℝ) : ℂ) := by
    have htrw := trace_mvopWeight_eq a ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨0, by omega⟩ ⟨1, by omega⟩
      (krawtchoukBlockE 2 N 0) (krawtchoukBlockPhi 2 N a ha0 haπ 0)
      (by rw [krawtchoukBlockE_apply]; congr 1)
      (by rw [krawtchoukBlockE_apply]; congr 1)
      (by rw [krawtchoukBlockPhi_apply]; congr 1)
      (by rw [krawtchoukBlockPhi_apply]; congr 1)
    rw [krawtchoukWeightMat_def, htrw]; refine congrArg Complex.ofReal ?_
    rw [realOverlap_sq_symm ha0 haπ ⟨1, by omega⟩ ⟨0, by omega⟩,
      realOverlap_sq ha0 haπ (by omega) (by omega),
      realOverlap_sq ha0 haπ (by omega) (by omega),
      realOverlap_sq ha0 haπ (by omega) (by omega)]
    dsimp only; rw [hm2]
    simp only [scalarKrawtchoukPoly_zero, scalarKrawtchoukPoly_one hm_pos, krawtchoukNorm_def,
      krawtchoukWeight_def, pow_zero, pow_one, Nat.choose_zero_right, Nat.choose_one_right,
      Nat.cast_one, one_pow, mul_one, one_div]
    rw [show m - 0 = 2 * N + 1 by omega, show m - 1 = 2 * N by omega,
      show 2 * N + 1 = (2 * N - 1) + 2 by omega, show 2 * N = (2 * N - 1) + 1 by omega,
      pow_add, pow_add, show (m : ℝ) = 2 * (N : ℝ) + 1 by exact_mod_cast rfl]
    dsimp [p] at *; field_simp [hp0.ne', (sub_pos.mpr hp1).ne', hm_ne]; ring
  have hW2_tr0 : (1 - p) ^ (2 * N + 1) +
      2 * (((2 * N + 1).choose (N + 1) : ℕ) : ℝ) * p ^ (N + 1) * (1 - p) ^ N ≤
      (krawtchoukSecondWeightMat N a ha0 haπ 0).trace.re := by
    have htrw := trace_mvopWeight_eq a ⟨0, by omega⟩ ⟨N + 1, by omega⟩ ⟨0, by omega⟩
      ⟨N + 1, by omega⟩ (krawtchoukSecondF N 0) (krawtchoukSecondPhi N a ha0 haπ 0)
      (by rw [krawtchoukSecondF_apply]; congr 1)
      (by rw [krawtchoukSecondF_apply]; congr 1; ext; simp)
      (by rw [krawtchoukSecondPhi_apply]; congr 1)
      (by rw [krawtchoukSecondPhi_apply]; congr 1; ext; simp)
    rw [krawtchoukSecondWeightMat_def, htrw, Complex.ofReal_re]
    rw [realOverlap_sq_symm ha0 haπ ⟨N + 1, by omega⟩ ⟨0, by omega⟩,
      realOverlap_sq ha0 haπ (by omega) (by omega),
      realOverlap_sq ha0 haπ (by omega) (by omega)]
    simp only [scalarKrawtchoukPoly_zero, krawtchoukNorm_def, krawtchoukWeight_def, pow_zero,
      Nat.choose_zero_right, Nat.cast_one, one_pow, one_mul, mul_one]
    rw [show m - 0 = 2 * N + 1 by omega, show m - (N + 1) = N by omega]
    linarith [sq_nonneg (realOverlap m a (N + 1) (N + 1))]
  have hW1_trN : (krawtchoukWeightMat 2 N a ha0 haπ ⟨N, by omega⟩).trace =
      ((p ^ (2 * N - 1) * (2 * p + 4 * (N : ℝ) ^ 2 * (1 - p) ^ 2) : ℝ) : ℂ) := by
    have htrw := trace_mvopWeight_eq a ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2 * N, by omega⟩
      ⟨2 * N + 1, by omega⟩ (krawtchoukBlockE 2 N 0)
      (krawtchoukBlockPhi 2 N a ha0 haπ ⟨N, by omega⟩)
      (by rw [krawtchoukBlockE_apply]; congr 1)
      (by rw [krawtchoukBlockE_apply]; congr 1)
      (by rw [krawtchoukBlockPhi_apply]; congr 1; ext; simp)
      (by rw [krawtchoukBlockPhi_apply]; congr 1; ext; simp)
    rw [krawtchoukWeightMat_def, htrw]; refine congrArg Complex.ofReal ?_
    rw [realOverlap_sq ha0 haπ (by omega) (by omega),
      realOverlap_sq ha0 haπ (by omega) (by omega),
      realOverlap_sq ha0 haπ (by omega) (by omega),
      realOverlap_sq ha0 haπ (by omega) (by omega)]
    dsimp only; rw [hm2]
    simp only [scalarKrawtchoukPoly_zero, scalarKrawtchoukPoly_one hm_pos, krawtchoukNorm_def,
      krawtchoukWeight_def, pow_zero, pow_one, Nat.choose_zero_right, Nat.choose_one_right,
      Nat.cast_one, one_pow, mul_one, one_div]
    rw [show (m.choose (2 * N) : ℝ) = 2 * (N : ℝ) + 1 by
        have h := Nat.choose_symm_add (a := 2 * N) (b := 1)
        rw [show 2 * N + 1 = m by rfl] at h; rw [h, Nat.choose_one_right]
        exact_mod_cast (rfl : m = 2 * N + 1),
      show m.choose (2 * N + 1) = 1 from Nat.choose_self _, Nat.cast_one,
      show m - 2 * N = 1 by omega, show m - (2 * N + 1) = 0 by omega,
      show (krawtchoukPParam a) ^ (2 * N + 1) =
        (krawtchoukPParam a) ^ (2 * N - 1) * (krawtchoukPParam a) ^ 2 by
        rw [← pow_add]; congr 1; omega,
      show (krawtchoukPParam a) ^ (2 * N) =
        (krawtchoukPParam a) ^ (2 * N - 1) * (krawtchoukPParam a) ^ 1 by
        rw [← pow_add]; congr 1; omega,
      show (m : ℝ) = 2 * (N : ℝ) + 1 by exact_mod_cast rfl]
    dsimp [p] at *; push_cast; field_simp [hp0.ne', (sub_pos.mpr hp1).ne', hm_ne]; ring
  have hW2_trN : p ^ (2 * N + 1) +
      2 * (((2 * N + 1).choose (N + 1) : ℕ) : ℝ) * (1 - p) ^ (N + 1) * p ^ N ≤
      (krawtchoukSecondWeightMat N a ha0 haπ ⟨N, by omega⟩).trace.re := by
    have htrw := trace_mvopWeight_eq a ⟨0, by omega⟩ ⟨N + 1, by omega⟩ ⟨N, by omega⟩
      ⟨2 * N + 1, by omega⟩ (krawtchoukSecondF N 0)
      (krawtchoukSecondPhi N a ha0 haπ ⟨N, by omega⟩)
      (by rw [krawtchoukSecondF_apply]; congr 1)
      (by rw [krawtchoukSecondF_apply]; congr 1; ext; simp)
      (by rw [krawtchoukSecondPhi_apply]; congr 1)
      (by rw [krawtchoukSecondPhi_apply]; congr 1; ext; simp; omega)
    rw [krawtchoukSecondWeightMat_def, htrw, Complex.ofReal_re]
    have hterm1 : realOverlap m a 0 N ^ 2 =
        (((2 * N + 1).choose (N + 1) : ℕ) : ℝ) * (1 - p) ^ (N + 1) * p ^ N := by
      rw [realOverlap_sq ha0 haπ (by omega) (by omega)]
      simp only [scalarKrawtchoukPoly_zero, krawtchoukNorm_def, krawtchoukWeight_def, pow_zero,
        Nat.choose_zero_right, Nat.cast_one, one_pow, one_mul, mul_one]
      have hch : m.choose N = m.choose (N + 1) := by
        have h := Nat.choose_symm_add (a := N) (b := N + 1)
        rw [show N + (N + 1) = m by dsimp [m]; omega] at h; exact h
      rw [hch, show m - N = N + 1 by omega, show (1 / 1 : ℝ)⁻¹ = 1 by norm_num, one_mul]
      dsimp [m, p]; ring
    have hterm2 : realOverlap m a 0 (2 * N + 1) ^ 2 = p ^ (2 * N + 1) := by
      rw [realOverlap_sq ha0 haπ (by omega) (by omega)]
      simp [scalarKrawtchoukPoly_zero, krawtchoukNorm_def, krawtchoukWeight_def, m, p]
    have hterm4 : realOverlap m a (N + 1) (2 * N + 1) ^ 2 =
        (((2 * N + 1).choose (N + 1) : ℕ) : ℝ) * (1 - p) ^ (N + 1) * p ^ N := by
      rw [realOverlap_sq ha0 haπ (by omega) (by omega),
        show scalarKrawtchoukPoly (N + 1) (2 * N + 1) (krawtchoukPParam a) m =
          scalarKrawtchoukPoly (N + 1) m (krawtchoukPParam a) m from rfl,
        scalarKrawtchoukPoly_top (by omega : N + 1 ≤ m) hp0.ne']
      dsimp [m, p]
      simp only [krawtchoukNorm_def, krawtchoukWeight_def, Nat.sub_self, pow_zero,
        Nat.choose_self, Nat.cast_one, one_mul, mul_one]
      rw [show ((-(1 - krawtchoukPParam a) / krawtchoukPParam a) ^ (N + 1)) ^ 2 =
          ((1 - krawtchoukPParam a) / krawtchoukPParam a) ^ (2 * (N + 1)) by
          rw [neg_div, ← pow_mul, mul_comm (N + 1) 2, pow_mul, neg_sq, ← pow_mul],
        show ((1 - krawtchoukPParam a) / krawtchoukPParam a) ^ (2 * (N + 1)) =
          ((1 - krawtchoukPParam a) / krawtchoukPParam a) ^ (N + 1) *
            ((1 - krawtchoukPParam a) / krawtchoukPParam a) ^ (N + 1) by
          rw [← pow_add]; congr 1; omega,
        div_pow, show krawtchoukPParam a ^ (2 * N + 1) =
          krawtchoukPParam a ^ N * krawtchoukPParam a ^ (N + 1) by
          rw [← pow_add]; congr 1; omega]
      have hchne : (((2 * N + 1).choose (N + 1) : ℕ) : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
      have hp_ne : krawtchoukPParam a ≠ 0 := hp0.ne'
      have h1p_ne : 1 - krawtchoukPParam a ≠ 0 := (sub_pos.mpr hp1).ne'
      field_simp [hp_ne, h1p_ne, hchne]
    rw [hterm1, hterm2, hterm4]
    linarith [sq_nonneg (realOverlap m a (N + 1) N)]
  rcases le_total (1 / 2) p with hp_ge | hp_le
  · have hgap := trace_gap_ineq hN2 (sub_pos.mpr hp1) hp0 (by linarith) hp_ge (by ring)
    have hlt : (krawtchoukWeightMat 2 N a ha0 haπ 0).trace.re <
        (krawtchoukSecondWeightMat N a ha0 haπ 0).trace.re := by
      rw [hW1_tr0, Complex.ofReal_re]; exact lt_of_lt_of_le hgap hW2_tr0
    exact hlt.ne' (htr_re 0)
  · have hgap := trace_gap_ineq hN2 hp0 (sub_pos.mpr hp1) (by linarith) (by linarith) (by ring)
    have hlt : (krawtchoukWeightMat 2 N a ha0 haπ ⟨N, by omega⟩).trace.re <
        (krawtchoukSecondWeightMat N a ha0 haπ ⟨N, by omega⟩).trace.re := by
      rw [hW1_trN, Complex.ofReal_re]; exact lt_of_lt_of_le hgap hW2_trN
    exact hlt.ne' (htr_re ⟨N, by omega⟩)

/-- Weight inequivalence Remark (`lines 859–861`): for all `N ≥ 1` and `0 < a < π`, there is no
matrix `C` such that `W₂(j) = C * W₁(j) * Cᴴ` for all `j : Fin (N + 1)`. -/
theorem krawtchouk_weights_inequivalent (N : ℕ) (hN : 1 ≤ N) (a : ℝ) (ha0 : 0 < a)
    (haπ : a < Real.pi) (C : Matrix (Fin 2) (Fin 2) ℂ) :
    ¬ ∀ j : Fin (N + 1),
      krawtchoukSecondWeightMat N a ha0 haπ j =
        C * krawtchoukWeightMat 2 N a ha0 haπ j * Cᴴ := by
  intro heq
  have hCC : C * Cᴴ = 1 := by
    have hs := congrArg (Finset.sum Finset.univ) (funext heq)
    simp only [krawtchoukSecondWeightMat_sum_eq_one, ← Finset.mul_sum, ← Finset.sum_mul,
      krawtchoukWeightMat_sum_eq_one, mul_one] at hs
    exact hs.symm
  have hCC' : Cᴴ * C = 1 := by
    have hCu : IsUnit C.det := Matrix.isUnit_det_of_right_inverse hCC
    have hinv : Cᴴ = C⁻¹ := by
      calc Cᴴ = C⁻¹ * (C * Cᴴ) := by
            rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul C hCu, Matrix.one_mul]
        _ = C⁻¹ := by rw [hCC, Matrix.mul_one]
    rw [hinv, Matrix.nonsing_inv_mul C hCu]
  have htr_re : ∀ j : Fin (N + 1), (krawtchoukSecondWeightMat N a ha0 haπ j).trace.re =
      (krawtchoukWeightMat 2 N a ha0 haπ j).trace.re := fun j ↦
    congrArg Complex.re (by
      rw [heq j, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hCC', Matrix.one_mul])
  have hdet : ∀ j : Fin (N + 1), (krawtchoukSecondWeightMat N a ha0 haπ j).det =
      (krawtchoukWeightMat 2 N a ha0 haπ j).det := fun j ↦ by
    rw [heq j, Matrix.det_mul, Matrix.det_mul, mul_assoc, mul_comm _ Cᴴ.det, ← mul_assoc,
      ← Matrix.det_mul, hCC, Matrix.det_one, one_mul]
  rcases eq_or_lt_of_le hN with rfl | hN2
  · exact krawtchouk_weights_inequivalent_one ha0 haπ hdet
  · exact krawtchouk_weights_inequivalent_ge_two hN2 ha0 haπ htr_re

end WeightInequivalence

end Papers.arxiv_2510_25948
