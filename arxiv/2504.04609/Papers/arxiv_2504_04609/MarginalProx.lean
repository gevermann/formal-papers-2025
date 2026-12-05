module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomasz Kacprzak, Francois Kamper, Michael
   W. Heiss, Gianluca Janka, Ann M. Dillner, Satoshi Takahama, "Scalable Approximate Algorithms
   for Optimal Transport Linear Models", arXiv:2504.04609 (v1),
   https://arxiv.org/abs/2504.04609. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_04609.Basic
public import PaperLib.Analysis.SpecialFunctions.LambertW

/-!
# Marginal KL Proximal Operators for Optimal Transport Linear Models

This module formalizes the Kullback–Leibler proximal operator `prox^KL_F`, the reduction from
matrix-level entropic proximal problems to column-marginal proximal problems, and all five
closed-form marginal datafit proximal operators from Kacprzak, Kamper, Heiss, Janka, Dillner,
and Takahama (`arXiv:2504.04609v1`, Section 2, Table 1, and Appendix B).

## Main declarations

- `klProxObj` and `IsKLProx`: the KL proximal objective `F(s) + ε KL(s ‖ y)` and its positive
  minimizer predicate.
- `matrix_colMarginal_klProx_reduction`, `matrix_colMarginal_klProx_le`, and
  `matrix_colMarginal_klProx_eq_iff`: exact reduction from matrix KL proximal optimization over
  `P > 0` to column-marginal optimization via `Q_{ij} = K_{ij} q_j / (Kᵀ 1)_j`, together with
  global optimality and equality characterization.
- `isKLProx_indicator` and `eq_of_isKLProx_indicator`: Row 1 of Table 1 (hard equality indicator).
- `klDatafitProx`, `isKLProx_klDatafitProx`, and `eq_klDatafitProx_of_isKLProx`: Row 2 of Table 1
  (scaled KL divergence via geometric mean `s^{ε/(ε+λ)} y^{λ/(ε+λ)}`).
- `tvDatafitProx`, `isKLProx_tvDatafitProx`, and `eq_tvDatafitProx_of_isKLProx`: Row 3 of Table 1
  (total variation via multiplicative clamping).
- `l2DatafitProx`, `isKLProx_l2DatafitProx`, and `eq_l2DatafitProx_of_isKLProx`: Row 4 of Table 1
  (squared-`ℓ₂` loss via the principal Lambert `W` branch `W₀`).
- `poissonLoss`, `poissonDatafitProx`, `isKLProx_poissonDatafitProx`, and
  `eq_poissonDatafitProx_of_isKLProx`: Row 5 of Table 1 (negative Poisson log-likelihood via `W₀`).

## Source correspondence

- `otlm.tex`, Equation `eqn:prox` (line 206): `klProxObj`, `IsKLProx`.
- `otlm.tex`, Table 1 `tab:prox` (lines 291–324): `isKLProx_indicator`, `klDatafitProx`,
  `tvDatafitProx`, `l2DatafitProx`, `poissonLoss`, `poissonDatafitProx`.
- `otlm.tex`, Appendix B `app:l2marginal` (lines 744–792): `matrix_colMarginal_klProx_reduction`,
  `isKLProx_l2DatafitProx`, `isKLProx_poissonDatafitProx`.
-/

public section

namespace Papers.arxiv_2504_04609

open scoped Matrix BigOperators
open InformationTheory

section ProxDef

variable {ι : Type*} [Fintype ι]

/-- KL proximal objective `F(s) + ε KL(s ‖ y)`. -/
@[expose] noncomputable def klProxObj (F : (ι → ℝ) → ℝ) (ε : ℝ) (y s : ι → ℝ) : ℝ :=
  F s + ε * generalizedKL s y

theorem klProxObj_def (F : (ι → ℝ) → ℝ) (ε : ℝ) (y s : ι → ℝ) :
    klProxObj F ε y s = F s + ε * generalizedKL s y :=
  rfl

/-- Characterization of a strictly positive minimizer `s* = prox^KL_F(y)` of
`s ↦ F(s) + ε KL(s ‖ y)` over the strictly positive orthant. -/
@[expose] def IsKLProx (F : (ι → ℝ) → ℝ) (ε : ℝ) (y sStar : ι → ℝ) : Prop :=
  (∀ i, 0 < sStar i) ∧ ∀ s : ι → ℝ, (∀ i, 0 < s i) → klProxObj F ε y sStar ≤ klProxObj F ε y s

theorem isKLProx_iff (F : (ι → ℝ) → ℝ) (ε : ℝ) (y sStar : ι → ℝ) :
    IsKLProx F ε y sStar ↔
      (∀ i, 0 < sStar i) ∧
        ∀ s : ι → ℝ, (∀ i, 0 < s i) → klProxObj F ε y sStar ≤ klProxObj F ε y s :=
  Iff.rfl

end ProxDef

section MatrixReduction

private lemma klFun_three_point {u v : ℝ} (hu : 0 ≤ u) (hv : 0 < v) :
    klFun u = klFun v + Real.log v * (u - v) + v * klFun (u / v) := by
  rcases hu.eq_or_lt with rfl | hu_pos
  · rw [klFun_zero, zero_div, klFun_zero, klFun_apply]
    ring
  · rw [klFun_apply, klFun_apply, klFun_apply, Real.log_div hu_pos.ne' hv.ne']
    field_simp [hv.ne']
    ring

private lemma sum_mul_klFun_col_eq {ι κ : Type*} [Fintype ι] [Nonempty ι]
    {P K : Matrix ι κ ℝ} (hP : ∀ i j, 0 ≤ P i j) (hK : ∀ i j, 0 < K i j) (j : κ) :
    ∑ i, K i j * klFun (P i j / K i j) =
      (Kᵀ *ᵥ 1) j * klFun ((Pᵀ *ᵥ 1) j / (Kᵀ *ᵥ 1) j) +
        ∑ i, K i j * ((Pᵀ *ᵥ 1) j / (Kᵀ *ᵥ 1) j) *
          klFun ((P i j / K i j) / ((Pᵀ *ᵥ 1) j / (Kᵀ *ᵥ 1) j)) := by
  have hk_eq : (Kᵀ *ᵥ 1) j = ∑ i, K i j := by
    simp [Matrix.mulVec, dotProduct]
  have hp_eq : (Pᵀ *ᵥ 1) j = ∑ i, P i j := by
    simp [Matrix.mulVec, dotProduct]
  have hk_pos : 0 < (Kᵀ *ᵥ 1) j := by
    rw [hk_eq]
    exact Finset.sum_pos (fun i _ ↦ hK i j) Finset.univ_nonempty
  have hp_nonneg : 0 ≤ (Pᵀ *ᵥ 1) j := by
    rw [hp_eq]
    exact Finset.sum_nonneg fun i _ ↦ hP i j
  rcases hp_nonneg.eq_or_lt with hp0 | hp_pos
  · have hPij : ∀ i, P i j = 0 := by
      rw [hp_eq] at hp0
      have h := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ hP i j).mp hp0.symm
      exact fun i ↦ h i (Finset.mem_univ i)
    simp only [← hp0, hPij, zero_div, zero_mul, mul_zero, Finset.sum_const_zero, add_zero, hk_eq]
    rw [← Finset.sum_mul]
  · set v : ℝ := (Pᵀ *ᵥ 1) j / (Kᵀ *ᵥ 1) j
    have hv : 0 < v := div_pos hp_pos hk_pos
    have hterm : ∀ i, K i j * klFun (P i j / K i j) =
        K i j * klFun v + Real.log v * (P i j - K i j * v) +
          K i j * v * klFun ((P i j / K i j) / v) := by
      intro i
      rw [klFun_three_point (div_nonneg (hP i j) (hK i j).le) hv]
      have hsub : K i j * (P i j / K i j - v) = P i j - K i j * v := by
        rw [mul_sub, mul_div_cancel₀ _ (hK i j).ne']
      calc K i j * (klFun v + Real.log v * (P i j / K i j - v) + v * klFun ((P i j / K i j) / v))
          = K i j * klFun v + Real.log v * (K i j * (P i j / K i j - v)) +
              K i j * v * klFun ((P i j / K i j) / v) := by ring
        _ = K i j * klFun v + Real.log v * (P i j - K i j * v) +
              K i j * v * klFun ((P i j / K i j) / v) := by rw [hsub]
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, ← hk_eq]
    have hmid : ∑ i, (P i j - K i j * v) = 0 := by
      rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← hp_eq, ← hk_eq]
      simp only [v]
      rw [mul_div_cancel₀ _ hk_pos.ne', sub_self]
    rw [hmid, mul_zero, add_zero]

/-- Matrix-to-marginal KL proximal reduction: lifting a positive column marginal `q` via
`Q_{ij} = K_{ij} q_j / (Kᵀ 1)_j` preserves positivity, realizes `Qᵀ 1 = q`, and equates
`F(Qᵀ 1) + ε KL(Q ‖ K)` with `klProxObj F ε (Kᵀ 1) q`. -/
theorem matrix_colMarginal_klProx_reduction {ι κ : Type*} [Fintype ι] [Nonempty ι] [Fintype κ]
    {K : Matrix ι κ ℝ} (hK : ∀ i j, 0 < K i j) (ε : ℝ) (F : (κ → ℝ) → ℝ)
    {q : κ → ℝ} (hq : ∀ j, 0 < q j) :
    let Q : Matrix ι κ ℝ := Matrix.of fun i j ↦ K i j * (q j / (Kᵀ *ᵥ 1) j)
    (∀ i j, 0 < Q i j) ∧ Qᵀ *ᵥ 1 = q ∧
      F (Qᵀ *ᵥ 1) + ε * matrixGeneralizedKL Q K = klProxObj F ε (Kᵀ *ᵥ 1) q := by
  intro Q
  have hk_eq : ∀ j, (Kᵀ *ᵥ 1) j = ∑ i, K i j := fun j ↦ by
    simp [Matrix.mulVec, dotProduct]
  have hk_pos : ∀ j, 0 < (Kᵀ *ᵥ 1) j := fun j ↦ by
    rw [hk_eq]
    exact Finset.sum_pos (fun i _ ↦ hK i j) Finset.univ_nonempty
  have hQ_pos : ∀ i j, 0 < Q i j := fun i j ↦
    mul_pos (hK i j) (div_pos (hq j) (hk_pos j))
  have hQ_marg : Qᵀ *ᵥ 1 = q := by
    ext j
    simp only [Q, Matrix.mulVec, Matrix.transpose_apply, Matrix.of_apply, dotProduct, Pi.one_apply,
      mul_one]
    rw [← Finset.sum_mul, ← hk_eq]
    exact mul_div_cancel₀ _ (hk_pos j).ne'
  refine ⟨hQ_pos, hQ_marg, ?_⟩
  rw [hQ_marg, klProxObj_def, matrixGeneralizedKL_eq_sum_klFun hK,
    generalizedKL_eq_sum_klFun hk_pos]
  congr 1
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hdiv : ∀ i, Q i j / K i j = q j / (Kᵀ *ᵥ 1) j := fun i ↦ by
    simp only [Q, Matrix.of_apply]
    exact mul_div_cancel_left₀ _ (hK i j).ne'
  simp_rw [hdiv]
  rw [← Finset.sum_mul, ← hk_eq]

/-- Lower bound for the matrix-to-marginal KL proximal reduction: for any `P ≥ 0` and `ε ≥ 0`,
`klProxObj F ε (Kᵀ 1) (Pᵀ 1) ≤ F (Pᵀ 1) + ε KL(P ‖ K)`. -/
theorem matrix_colMarginal_klProx_le {ι κ : Type*} [Fintype ι] [Nonempty ι] [Fintype κ]
    {K P : Matrix ι κ ℝ} (hK : ∀ i j, 0 < K i j) (hP : ∀ i j, 0 ≤ P i j)
    {ε : ℝ} (hε : 0 ≤ ε) (F : (κ → ℝ) → ℝ) :
    klProxObj F ε (Kᵀ *ᵥ 1) (Pᵀ *ᵥ 1) ≤ F (Pᵀ *ᵥ 1) + ε * matrixGeneralizedKL P K := by
  have hk_pos : ∀ j, 0 < (Kᵀ *ᵥ 1) j := fun j ↦ by
    simp only [Matrix.mulVec, Matrix.transpose_apply, dotProduct, Pi.one_apply, mul_one]
    exact Finset.sum_pos (fun i _ ↦ hK i j) Finset.univ_nonempty
  have hp_nonneg : ∀ j, 0 ≤ (Pᵀ *ᵥ 1) j := fun j ↦ by
    simp only [Matrix.mulVec, Matrix.transpose_apply, dotProduct, Pi.one_apply, mul_one]
    exact Finset.sum_nonneg fun i _ ↦ hP i j
  rw [klProxObj_def, add_le_add_iff_left]
  refine mul_le_mul_of_nonneg_left ?_ hε
  rw [generalizedKL_eq_sum_klFun hk_pos, matrixGeneralizedKL_eq_sum_klFun hK, Finset.sum_comm]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  rw [sum_mul_klFun_col_eq hP hK j, le_add_iff_nonneg_right]
  refine Finset.sum_nonneg fun i _ ↦ ?_
  have h1 : 0 ≤ K i j * ((Pᵀ *ᵥ 1) j / (Kᵀ *ᵥ 1) j) :=
    mul_nonneg (hK i j).le (div_nonneg (hp_nonneg j) (hk_pos j).le)
  have h2 : 0 ≤ (P i j / K i j) / ((Pᵀ *ᵥ 1) j / (Kᵀ *ᵥ 1) j) :=
    div_nonneg (div_nonneg (hP i j) (hK i j).le) (div_nonneg (hp_nonneg j) (hk_pos j).le)
  exact mul_nonneg h1 (klFun_nonneg h2)

/-- Equality characterization for the matrix-to-marginal KL proximal reduction: for `P > 0`
and `ε > 0`, `klProxObj F ε (Kᵀ 1) (Pᵀ 1) = F (Pᵀ 1) + ε KL(P ‖ K)` holds if and only if
`P_{ij} = K_{ij} (Pᵀ 1)_j / (Kᵀ 1)_j` for all `i, j`. -/
theorem matrix_colMarginal_klProx_eq_iff {ι κ : Type*} [Fintype ι] [Nonempty ι] [Fintype κ]
    {K P : Matrix ι κ ℝ} (hK : ∀ i j, 0 < K i j) (hP : ∀ i j, 0 < P i j)
    {ε : ℝ} (hε : 0 < ε) (F : (κ → ℝ) → ℝ) :
    klProxObj F ε (Kᵀ *ᵥ 1) (Pᵀ *ᵥ 1) = F (Pᵀ *ᵥ 1) + ε * matrixGeneralizedKL P K ↔
      ∀ i j, P i j = K i j * ((Pᵀ *ᵥ 1) j / (Kᵀ *ᵥ 1) j) := by
  have hk_pos : ∀ j, 0 < (Kᵀ *ᵥ 1) j := fun j ↦ by
    simp only [Matrix.mulVec, Matrix.transpose_apply, dotProduct, Pi.one_apply, mul_one]
    exact Finset.sum_pos (fun i _ ↦ hK i j) Finset.univ_nonempty
  have hp_pos : ∀ j, 0 < (Pᵀ *ᵥ 1) j := fun j ↦ by
    simp only [Matrix.mulVec, Matrix.transpose_apply, dotProduct, Pi.one_apply, mul_one]
    exact Finset.sum_pos (fun i _ ↦ hP i j) Finset.univ_nonempty
  have hP0 : ∀ i j, 0 ≤ P i j := fun i j ↦ (hP i j).le
  rw [klProxObj_def, add_right_inj, mul_eq_mul_left_iff]
  simp only [hε.ne', or_false]
  rw [generalizedKL_eq_sum_klFun hk_pos, matrixGeneralizedKL_eq_sum_klFun hK, Finset.sum_comm]
  simp_rw [sum_mul_klFun_col_eq hP0 hK]
  rw [Finset.sum_add_distrib, left_eq_add, Finset.sum_eq_zero_iff_of_nonneg]
  · simp only [Finset.mem_univ, forall_true_left]
    constructor
    · intro h i j
      have hj := (Finset.sum_eq_zero_iff_of_nonneg fun i' _ ↦ ?_).mp (h j) i (Finset.mem_univ i)
      · have hpos : K i j * ((Pᵀ *ᵥ 1) j / (Kᵀ *ᵥ 1) j) ≠ 0 :=
          (mul_pos (hK i j) (div_pos (hp_pos j) (hk_pos j))).ne'
        rcases mul_eq_zero.mp hj with h0 | hkl
        · exact False.elim (hpos h0)
        · have harg : 0 ≤ (P i j / K i j) / ((Pᵀ *ᵥ 1) j / (Kᵀ *ᵥ 1) j) :=
            div_nonneg (div_nonneg (hP0 i j) (hK i j).le) (div_nonneg (hp_pos j).le (hk_pos j).le)
          rw [klFun_eq_zero_iff harg,
            div_eq_one_iff_eq (div_pos (hp_pos j) (hk_pos j)).ne',
            div_eq_iff (hK i j).ne', mul_comm] at hkl
          exact hkl
      · exact mul_nonneg (mul_nonneg (hK i' j).le (div_nonneg (hp_pos j).le (hk_pos j).le))
          (klFun_nonneg (div_nonneg (div_nonneg (hP0 i' j) (hK i' j).le)
            (div_nonneg (hp_pos j).le (hk_pos j).le)))
    · intro h j
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      have hdiv : P i j / K i j = (Pᵀ *ᵥ 1) j / (Kᵀ *ᵥ 1) j := by
        rw [h i j, mul_div_cancel_left₀ _ (hK i j).ne']
      rw [hdiv, div_self (div_pos (hp_pos j) (hk_pos j)).ne', klFun_one, mul_zero]
  · intro j _
    refine Finset.sum_nonneg fun i _ ↦ ?_
    exact mul_nonneg (mul_nonneg (hK i j).le (div_nonneg (hp_pos j).le (hk_pos j).le))
      (klFun_nonneg (div_nonneg (div_nonneg (hP0 i j) (hK i j).le)
        (div_nonneg (hp_pos j).le (hk_pos j).le)))

end MatrixReduction

section DatafitProx

variable {ι : Type*}

/-! ### Row 1: Equality indicator `ι_{=}(· | y)` -/

/-- Row 1 of Table 1: for `ε > 0` and `y > 0`, `y` minimizes `s ↦ ε KL(s ‖ y)`. -/
theorem isKLProx_indicator [Fintype ι] {ε : ℝ} (hε : 0 < ε) {y : ι → ℝ} (hy : ∀ i, 0 < y i) :
    IsKLProx (fun _ ↦ 0) ε y y := by
  refine ⟨hy, fun s hs ↦ ?_⟩
  rw [klProxObj_def, klProxObj_def, generalizedKL_self, mul_zero, zero_add, zero_add]
  exact mul_nonneg hε.le (generalizedKL_nonneg (fun i ↦ (hs i).le) hy)

/-- Uniqueness for Row 1 of Table 1: any positive minimizer of `s ↦ ε KL(s ‖ y)` equals `y`. -/
theorem eq_of_isKLProx_indicator [Fintype ι] {ε : ℝ} (hε : 0 < ε) {y sStar : ι → ℝ}
    (hy : ∀ i, 0 < y i) (h : IsKLProx (fun _ ↦ 0) ε y sStar) :
    sStar = y := by
  have hle := h.2 y hy
  rw [klProxObj_def, klProxObj_def, generalizedKL_self, mul_zero, zero_add, zero_add] at hle
  have hkl0 : generalizedKL sStar y = 0 :=
    le_antisymm (nonpos_of_mul_nonpos_right hle hε)
      (generalizedKL_nonneg (fun i ↦ (h.1 i).le) hy)
  exact (generalizedKL_eq_zero_iff (fun i ↦ (h.1 i).le) hy).mp hkl0

/-! ### Row 2: Scaled KL datafit `λ KL(q ‖ y)` -/

/-- Closed-form KL proximal operator for the scaled KL datafit `λ KL(q ‖ y)`:
`prox^KL_{λ KL(· ‖ y)}(s)_i = s_i^{ε / (ε + λ)} y_i^{λ / (ε + λ)}`. -/
@[expose] noncomputable def klDatafitProx (ε lam : ℝ) (s y : ι → ℝ) : ι → ℝ :=
  fun i ↦ s i ^ (ε / (ε + lam)) * y i ^ (lam / (ε + lam))

theorem klDatafitProx_def (ε lam : ℝ) (s y : ι → ℝ) :
    klDatafitProx ε lam s y = fun i ↦ s i ^ (ε / (ε + lam)) * y i ^ (lam / (ε + lam)) :=
  rfl

@[simp]
theorem klDatafitProx_apply (ε lam : ℝ) (s y : ι → ℝ) (i : ι) :
    klDatafitProx ε lam s y i = s i ^ (ε / (ε + lam)) * y i ^ (lam / (ε + lam)) :=
  rfl

private lemma klDatafit_coord_diff {ε lam s y q : ℝ}
    (hε : 0 < ε) (hlam : 0 ≤ lam) (hs : 0 < s) (hy : 0 < y) (hq : 0 < q) :
    let qStar := s ^ (ε / (ε + lam)) * y ^ (lam / (ε + lam))
    (lam * (q * Real.log (q / y) - q + y) + ε * (q * Real.log (q / s) - q + s)) -
      (lam * (qStar * Real.log (qStar / y) - qStar + y) +
        ε * (qStar * Real.log (qStar / s) - qStar + s)) =
    (ε + lam) * (qStar * klFun (q / qStar)) := by
  intro qStar
  have hsum : 0 < ε + lam := add_pos_of_pos_of_nonneg hε hlam
  have hqStar : 0 < qStar :=
    mul_pos (Real.rpow_pos_of_pos hs _) (Real.rpow_pos_of_pos hy _)
  have hlog_qStar :
      Real.log qStar = (ε / (ε + lam)) * Real.log s + (lam / (ε + lam)) * Real.log y := by
    simp only [qStar]
    rw [Real.log_mul (Real.rpow_pos_of_pos hs _).ne' (Real.rpow_pos_of_pos hy _).ne',
      Real.log_rpow hs, Real.log_rpow hy]
  rw [klFun_apply, Real.log_div hq.ne' hy.ne', Real.log_div hq.ne' hs.ne',
    Real.log_div hqStar.ne' hy.ne', Real.log_div hqStar.ne' hs.ne',
    Real.log_div hq.ne' hqStar.ne', hlog_qStar]
  field_simp [hsum.ne', hqStar.ne']
  ring

/-- Row 2 of Table 1: `klDatafitProx ε lam s y` is a positive minimizer of
`q ↦ λ KL(q ‖ y) + ε KL(q ‖ s)` for `ε > 0`, `λ ≥ 0`, `s > 0`, and `y > 0`. -/
theorem isKLProx_klDatafitProx [Fintype ι] {ε lam : ℝ} (hε : 0 < ε) (hlam : 0 ≤ lam)
    {s y : ι → ℝ} (hs : ∀ i, 0 < s i) (hy : ∀ i, 0 < y i) :
    IsKLProx (fun q ↦ lam * generalizedKL q y) ε s (klDatafitProx ε lam s y) := by
  have hqStar_pos : ∀ i, 0 < klDatafitProx ε lam s y i := fun i ↦
    mul_pos (Real.rpow_pos_of_pos (hs i) _) (Real.rpow_pos_of_pos (hy i) _)
  refine ⟨hqStar_pos, fun q hq ↦ ?_⟩
  rw [klProxObj_def, klProxObj_def, generalizedKL_def, generalizedKL_def, generalizedKL_def,
    generalizedKL_def, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
    Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hdiff := klDatafit_coord_diff hε hlam (hs i) (hy i) (hq i)
  have hnonneg : 0 ≤ (ε + lam) *
      (klDatafitProx ε lam s y i * klFun (q i / klDatafitProx ε lam s y i)) :=
    mul_nonneg (add_pos_of_pos_of_nonneg hε hlam).le
      (mul_nonneg (hqStar_pos i).le (klFun_nonneg (div_nonneg (hq i).le (hqStar_pos i).le)))
  dsimp only [klDatafitProx_apply] at hdiff hnonneg ⊢
  linarith

/-- Uniqueness for Row 2 of Table 1: any positive minimizer of `q ↦ λ KL(q ‖ y) + ε KL(q ‖ s)`
equals `klDatafitProx ε lam s y`. -/
theorem eq_klDatafitProx_of_isKLProx [Fintype ι] {ε lam : ℝ} (hε : 0 < ε) (hlam : 0 ≤ lam)
    {s y qStar : ι → ℝ} (hs : ∀ i, 0 < s i) (hy : ∀ i, 0 < y i)
    (h : IsKLProx (fun q ↦ lam * generalizedKL q y) ε s qStar) :
    qStar = klDatafitProx ε lam s y := by
  have hq0_pos : ∀ i, 0 < klDatafitProx ε lam s y i := fun i ↦
    mul_pos (Real.rpow_pos_of_pos (hs i) _) (Real.rpow_pos_of_pos (hy i) _)
  have hle := h.2 (klDatafitProx ε lam s y) hq0_pos
  rw [klProxObj_def, klProxObj_def, generalizedKL_def, generalizedKL_def, generalizedKL_def,
    generalizedKL_def, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
    Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← sub_nonpos] at hle
  rw [← Finset.sum_sub_distrib] at hle
  have hsum_eq : ∑ i, ((ε + lam) *
      (klDatafitProx ε lam s y i * klFun (qStar i / klDatafitProx ε lam s y i))) = 0 := by
    refine le_antisymm ?_ (Finset.sum_nonneg fun i _ ↦ ?_)
    · convert hle using 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      exact (klDatafit_coord_diff hε hlam (hs i) (hy i) (h.1 i)).symm
    · exact mul_nonneg (add_pos_of_pos_of_nonneg hε hlam).le
        (mul_nonneg (hq0_pos i).le (klFun_nonneg (div_nonneg (h.1 i).le (hq0_pos i).le)))
  have hterm0 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
    mul_nonneg (add_pos_of_pos_of_nonneg hε hlam).le
      (mul_nonneg (hq0_pos i).le (klFun_nonneg (div_nonneg (h.1 i).le (hq0_pos i).le)))).mp hsum_eq
  ext i
  have hi := hterm0 i (Finset.mem_univ i)
  have hsum_pos : ε + lam ≠ 0 := (add_pos_of_pos_of_nonneg hε hlam).ne'
  have hq0_ne : klDatafitProx ε lam s y i ≠ 0 := (hq0_pos i).ne'
  rcases mul_eq_zero.mp hi with h1 | h2
  · exact False.elim (hsum_pos h1)
  · rcases mul_eq_zero.mp h2 with h3 | hkl
    · exact False.elim (hq0_ne h3)
    · rw [klFun_eq_zero_iff (div_nonneg (h.1 i).le (hq0_pos i).le),
        div_eq_one_iff_eq hq0_ne] at hkl
      exact hkl

/-! ### Row 3: Total variation datafit `λ ‖q - y‖₁` -/

/-- Closed-form KL proximal operator for the total variation datafit `λ ‖q - y‖₁`:
`prox^KL_{λ ‖· - y‖₁}(s)_i = min(s_i exp(λ/ε), max(s_i exp(-λ/ε), y_i))`. -/
@[expose] noncomputable def tvDatafitProx (ε lam : ℝ) (s y : ι → ℝ) : ι → ℝ :=
  fun i ↦ min (s i * Real.exp (lam / ε)) (max (s i * Real.exp (-lam / ε)) (y i))

theorem tvDatafitProx_def (ε lam : ℝ) (s y : ι → ℝ) :
    tvDatafitProx ε lam s y =
      fun i ↦ min (s i * Real.exp (lam / ε)) (max (s i * Real.exp (-lam / ε)) (y i)) :=
  rfl

@[simp]
theorem tvDatafitProx_apply (ε lam : ℝ) (s y : ι → ℝ) (i : ι) :
    tvDatafitProx ε lam s y i =
      min (s i * Real.exp (lam / ε)) (max (s i * Real.exp (-lam / ε)) (y i)) :=
  rfl

private lemma tvDatafit_pos {ε lam s y : ℝ} (hs : 0 < s) :
    0 < min (s * Real.exp (lam / ε)) (max (s * Real.exp (-lam / ε)) y) :=
  lt_min (mul_pos hs (Real.exp_pos _)) (lt_max_of_lt_left (mul_pos hs (Real.exp_pos _)))

private lemma tvDatafit_subgrad {ε lam s y q : ℝ}
    (hε : 0 < ε) (hlam : 0 ≤ lam) (hs : 0 < s) :
    let qStar := min (s * Real.exp (lam / ε)) (max (s * Real.exp (-lam / ε)) y)
    0 ≤ lam * |q - y| - lam * |qStar - y| + ε * Real.log (qStar / s) * (q - qStar) := by
  intro qStar
  set a : ℝ := s * Real.exp (-lam / ε)
  set b : ℝ := s * Real.exp (lam / ε)
  have hab : a ≤ b := by
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hs.le
    exact div_le_div_of_nonneg_right (by linarith) hε.le
  by_cases hya : y < a
  · have hmax : max a y = a := max_eq_left hya.le
    have hqStar : qStar = a := by simp only [qStar, a, b, hmax, min_eq_right hab]
    have hlog : ε * Real.log (qStar / s) = -lam := by
      rw [hqStar]
      simp only [a, mul_div_cancel_left₀ _ hs.ne', Real.log_exp]
      field_simp [hε.ne']
    have habs : |qStar - y| = a - y := by
      rw [hqStar]
      exact abs_of_pos (sub_pos.mpr hya)
    rw [hlog, habs, hqStar]
    have hle : q - y ≤ |q - y| := le_abs_self (q - y)
    nlinarith
  · push Not at hya
    by_cases hby : b < y
    · have hmax : max a y = y := max_eq_right (hab.trans hby.le)
      have hqStar : qStar = b := by simp only [qStar, a, b, hmax, min_eq_left hby.le]
      have hlog : ε * Real.log (qStar / s) = lam := by
        rw [hqStar]
        simp only [b, mul_div_cancel_left₀ _ hs.ne', Real.log_exp]
        field_simp [hε.ne']
      have habs : |qStar - y| = y - b := by
        rw [hqStar, abs_of_neg (sub_neg.mpr hby), neg_sub]
      rw [hlog, habs, hqStar]
      have hle : -(q - y) ≤ |q - y| := neg_le_abs (q - y)
      nlinarith
    · push Not at hby
      have hmax : max a y = y := max_eq_right hya
      have hqStar : qStar = y := by simp only [qStar, a, b, hmax, min_eq_right hby]
      have hlow : -lam / ε ≤ Real.log (y / s) := by
        rw [← Real.log_exp (-lam / ε)]
        refine Real.log_le_log (Real.exp_pos _) ?_
        rw [le_div_iff₀ hs, mul_comm]
        exact hya
      have hhigh : Real.log (y / s) ≤ lam / ε := by
        rw [← Real.log_exp (lam / ε)]
        refine Real.log_le_log (div_pos (lt_of_lt_of_le (mul_pos hs (Real.exp_pos _)) hya) hs) ?_
        rw [div_le_iff₀ hs, mul_comm]
        exact hby
      have habs_log : |ε * Real.log (y / s)| ≤ lam := by
        rw [abs_le]
        constructor
        · have h1 := mul_le_mul_of_nonneg_left hlow hε.le
          rw [mul_div_cancel₀ _ hε.ne'] at h1
          exact h1
        · have h2 := mul_le_mul_of_nonneg_left hhigh hε.le
          rw [mul_div_cancel₀ _ hε.ne'] at h2
          exact h2
      rw [hqStar, sub_self, abs_zero, mul_zero, sub_zero]
      have hbound : -(lam * |q - y|) ≤ ε * Real.log (y / s) * (q - y) := by
        have h1 : |ε * Real.log (y / s) * (q - y)| ≤ lam * |q - y| := by
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_right habs_log (abs_nonneg _)
        exact (abs_le.mp h1).1
      linarith

private lemma tvDatafit_coord_diff {ε lam s y q : ℝ} (hs : 0 < s) (hq : 0 < q) :
    let qStar := min (s * Real.exp (lam / ε)) (max (s * Real.exp (-lam / ε)) y)
    (lam * |q - y| + ε * (q * Real.log (q / s) - q + s)) -
      (lam * |qStar - y| + ε * (qStar * Real.log (qStar / s) - qStar + s)) =
    (lam * |q - y| - lam * |qStar - y| + ε * Real.log (qStar / s) * (q - qStar)) +
      ε * (qStar * klFun (q / qStar)) := by
  intro qStar
  have hqStar : 0 < qStar := tvDatafit_pos hs
  rw [klFun_apply, Real.log_div hq.ne' hs.ne', Real.log_div hqStar.ne' hs.ne',
    Real.log_div hq.ne' hqStar.ne']
  field_simp [hqStar.ne']
  ring

/-- Row 3 of Table 1: `tvDatafitProx ε lam s y` is a positive minimizer of
`q ↦ λ ‖q - y‖₁ + ε KL(q ‖ s)` for `ε > 0`, `λ ≥ 0`, `s > 0`, and `y : ι → ℝ`. -/
theorem isKLProx_tvDatafitProx [Fintype ι] {ε lam : ℝ} (hε : 0 < ε) (hlam : 0 ≤ lam)
    {s : ι → ℝ} (hs : ∀ i, 0 < s i) (y : ι → ℝ) :
    IsKLProx (fun q ↦ lam * ∑ i, |q i - y i|) ε s (tvDatafitProx ε lam s y) := by
  have hqStar_pos : ∀ i, 0 < tvDatafitProx ε lam s y i := fun i ↦ tvDatafit_pos (hs i)
  refine ⟨hqStar_pos, fun q hq ↦ ?_⟩
  rw [klProxObj_def, klProxObj_def, generalizedKL_def, generalizedKL_def,
    Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
    Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hdiff := tvDatafit_coord_diff (ε := ε) (lam := lam) (y := y i) (hs i) (hq i)
  have hsub := tvDatafit_subgrad (y := y i) (q := q i) hε hlam (hs i)
  have hkl : 0 ≤ ε * (tvDatafitProx ε lam s y i * klFun (q i / tvDatafitProx ε lam s y i)) :=
    mul_nonneg hε.le
      (mul_nonneg (hqStar_pos i).le (klFun_nonneg (div_nonneg (hq i).le (hqStar_pos i).le)))
  dsimp only [tvDatafitProx_apply] at hdiff hsub hkl ⊢
  linarith

/-- Uniqueness for Row 3 of Table 1: any positive minimizer of `q ↦ λ ‖q - y‖₁ + ε KL(q ‖ s)`
equals `tvDatafitProx ε lam s y`. -/
theorem eq_tvDatafitProx_of_isKLProx [Fintype ι] {ε lam : ℝ} (hε : 0 < ε) (hlam : 0 ≤ lam)
    {s y qStar : ι → ℝ} (hs : ∀ i, 0 < s i)
    (h : IsKLProx (fun q ↦ lam * ∑ i, |q i - y i|) ε s qStar) :
    qStar = tvDatafitProx ε lam s y := by
  have hq0_pos : ∀ i, 0 < tvDatafitProx ε lam s y i := fun i ↦ tvDatafit_pos (hs i)
  have hle := h.2 (tvDatafitProx ε lam s y) hq0_pos
  rw [klProxObj_def, klProxObj_def, generalizedKL_def, generalizedKL_def,
    Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
    Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← sub_nonpos,
    ← Finset.sum_sub_distrib] at hle
  have hterm_nonneg : ∀ i, 0 ≤
      (lam * |qStar i - y i| + ε * (qStar i * Real.log (qStar i / s i) - qStar i + s i)) -
        (lam * |tvDatafitProx ε lam s y i - y i| +
          ε * (tvDatafitProx ε lam s y i * Real.log (tvDatafitProx ε lam s y i / s i) -
            tvDatafitProx ε lam s y i + s i)) := by
    intro i
    have hdiff := tvDatafit_coord_diff (ε := ε) (lam := lam) (y := y i) (hs i) (h.1 i)
    have hsub := tvDatafit_subgrad (y := y i) (q := qStar i) hε hlam (hs i)
    have hkl : 0 ≤ ε * (tvDatafitProx ε lam s y i * klFun (qStar i / tvDatafitProx ε lam s y i)) :=
      mul_nonneg hε.le
        (mul_nonneg (hq0_pos i).le (klFun_nonneg (div_nonneg (h.1 i).le (hq0_pos i).le)))
    dsimp only [tvDatafitProx_apply] at hdiff hsub hkl ⊢
    linarith
  have hsum0 : ∑ i,
      ((lam * |qStar i - y i| + ε * (qStar i * Real.log (qStar i / s i) - qStar i + s i)) -
        (lam * |tvDatafitProx ε lam s y i - y i| +
          ε * (tvDatafitProx ε lam s y i * Real.log (tvDatafitProx ε lam s y i / s i) -
            tvDatafitProx ε lam s y i + s i))) = 0 :=
    le_antisymm hle (Finset.sum_nonneg fun i _ ↦ hterm_nonneg i)
  have hterm0 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ hterm_nonneg i).mp hsum0
  ext i
  have hi := hterm0 i (Finset.mem_univ i)
  have hdiff := tvDatafit_coord_diff (ε := ε) (lam := lam) (y := y i) (hs i) (h.1 i)
  have hsub := tvDatafit_subgrad (y := y i) (q := qStar i) hε hlam (hs i)
  have hkl : 0 ≤ ε * (tvDatafitProx ε lam s y i * klFun (qStar i / tvDatafitProx ε lam s y i)) :=
    mul_nonneg hε.le
      (mul_nonneg (hq0_pos i).le (klFun_nonneg (div_nonneg (h.1 i).le (hq0_pos i).le)))
  dsimp only [tvDatafitProx_apply] at hi hdiff hsub hkl ⊢
  have hkl0 : ε *
      (tvDatafitProx ε lam s y i * klFun (qStar i / tvDatafitProx ε lam s y i)) = 0 := by
    dsimp only [tvDatafitProx_apply]
    linarith
  rcases mul_eq_zero.mp hkl0 with h1 | h2
  · exact False.elim (hε.ne' h1)
  · rcases mul_eq_zero.mp h2 with h3 | hkl_eq
    · exact False.elim ((hq0_pos i).ne' h3)
    · rw [klFun_eq_zero_iff (div_nonneg (h.1 i).le (hq0_pos i).le),
        div_eq_one_iff_eq (hq0_pos i).ne'] at hkl_eq
      exact hkl_eq

/-! ### Row 4: Squared-`ℓ₂` datafit `(λ / 2) ‖q - y‖₂²` -/

/-- Closed-form KL proximal operator for the squared-`ℓ₂` datafit `(λ / 2) ‖q - y‖₂²`:
`prox^KL_{(λ / 2) ‖· - y‖₂²}(s)_i = (ε / λ) W₀((λ / ε) s_i exp((λ / ε) y_i))`. -/
@[expose] noncomputable def l2DatafitProx (ε lam : ℝ) (s y : ι → ℝ) : ι → ℝ :=
  fun i ↦ (ε / lam) * Real.lambertW ((lam / ε) * s i * Real.exp ((lam / ε) * y i))

theorem l2DatafitProx_def (ε lam : ℝ) (s y : ι → ℝ) :
    l2DatafitProx ε lam s y =
      fun i ↦ (ε / lam) * Real.lambertW ((lam / ε) * s i * Real.exp ((lam / ε) * y i)) :=
  rfl

@[simp]
theorem l2DatafitProx_apply (ε lam : ℝ) (s y : ι → ℝ) (i : ι) :
    l2DatafitProx ε lam s y i =
      (ε / lam) * Real.lambertW ((lam / ε) * s i * Real.exp ((lam / ε) * y i)) :=
  rfl

private lemma l2Datafit_pos {ε lam s y : ℝ} (hε : 0 < ε) (hlam : 0 < lam) (hs : 0 < s) :
    0 < (ε / lam) * Real.lambertW ((lam / ε) * s * Real.exp ((lam / ε) * y)) := by
  have hx : 0 < (lam / ε) * s * Real.exp ((lam / ε) * y) :=
    mul_pos (mul_pos (div_pos hlam hε) hs) (Real.exp_pos _)
  exact mul_pos (div_pos hε hlam) (Real.lambertW_pos hx)

private lemma l2Datafit_coord_diff {ε lam s y q : ℝ}
    (hε : 0 < ε) (hlam : 0 < lam) (hs : 0 < s) (hq : 0 < q) :
    let qStar := (ε / lam) * Real.lambertW ((lam / ε) * s * Real.exp ((lam / ε) * y))
    ((lam / 2) * (q - y) ^ 2 + ε * (q * Real.log (q / s) - q + s)) -
      ((lam / 2) * (qStar - y) ^ 2 + ε * (qStar * Real.log (qStar / s) - qStar + s)) =
    (lam / 2) * (q - qStar) ^ 2 + ε * (qStar * klFun (q / qStar)) := by
  intro qStar
  have hqStar : 0 < qStar := l2Datafit_pos hε hlam hs
  set x : ℝ := (lam / ε) * s * Real.exp ((lam / ε) * y)
  have hx : 0 < x := mul_pos (mul_pos (div_pos hlam hε) hs) (Real.exp_pos _)
  have hx_ge : -Real.exp (-1) ≤ x :=
    (neg_lt_zero.mpr (Real.exp_pos (-1))).le.trans hx.le
  have hw_eq : (lam / ε) * qStar = Real.lambertW x := by
    simp only [qStar, x]
    field_simp [hε.ne', hlam.ne']
  have hmul : ((lam / ε) * qStar) * Real.exp ((lam / ε) * qStar) = x := by
    rw [hw_eq]
    exact Real.lambertW_mul_exp hx_ge
  have hexp_eq : Real.exp ((lam / ε) * qStar) = (s / qStar) * Real.exp ((lam / ε) * y) := by
    have h1 : (lam / ε) * (qStar * Real.exp ((lam / ε) * qStar)) =
        (lam / ε) * (s * Real.exp ((lam / ε) * y)) := by
      linarith [hmul]
    have h2 := mul_left_cancel₀ (div_pos hlam hε).ne' h1
    calc Real.exp ((lam / ε) * qStar)
        = (qStar * Real.exp ((lam / ε) * qStar)) / qStar := by
            rw [mul_div_cancel_left₀ _ hqStar.ne']
      _ = (s * Real.exp ((lam / ε) * y)) / qStar := by rw [h2]
      _ = (s / qStar) * Real.exp ((lam / ε) * y) := by ring
  have hlog_stat : ε * (Real.log qStar - Real.log s) + lam * (qStar - y) = 0 := by
    have hlog := congrArg Real.log hexp_eq
    rw [Real.log_exp, Real.log_mul (div_pos hs hqStar).ne' (Real.exp_ne_zero _),
      Real.log_exp, Real.log_div hs.ne' hqStar.ne'] at hlog
    have hε_mul := congrArg (ε * ·) hlog
    field_simp [hε.ne'] at hε_mul
    linarith
  rw [klFun_apply, Real.log_div hq.ne' hs.ne', Real.log_div hqStar.ne' hs.ne',
    Real.log_div hq.ne' hqStar.ne']
  have hexpand :
      ((lam / 2) * (q - y) ^ 2 + ε * (q * (Real.log q - Real.log s) - q + s)) -
        ((lam / 2) * (qStar - y) ^ 2 + ε * (qStar * (Real.log qStar - Real.log s) - qStar + s)) =
      (lam / 2) * (q - qStar) ^ 2 +
        (ε * (Real.log qStar - Real.log s) + lam * (qStar - y)) * (q - qStar) +
        ε * (qStar * (q / qStar * (Real.log q - Real.log qStar) + 1 - q / qStar)) := by
    field_simp [hqStar.ne']
    ring
  rw [hexpand, hlog_stat, zero_mul, add_zero]

/-- Row 4 of Table 1: `l2DatafitProx ε lam s y` is a positive minimizer of
`q ↦ (λ / 2) ‖q - y‖₂² + ε KL(q ‖ s)` for `ε > 0`, `λ > 0`, `s > 0`, and `y : ι → ℝ`. -/
theorem isKLProx_l2DatafitProx [Fintype ι] {ε lam : ℝ} (hε : 0 < ε) (hlam : 0 < lam)
    {s : ι → ℝ} (hs : ∀ i, 0 < s i) (y : ι → ℝ) :
    IsKLProx (fun q ↦ (lam / 2) * ∑ i, (q i - y i) ^ 2) ε s (l2DatafitProx ε lam s y) := by
  have hqStar_pos : ∀ i, 0 < l2DatafitProx ε lam s y i := fun i ↦ l2Datafit_pos hε hlam (hs i)
  refine ⟨hqStar_pos, fun q hq ↦ ?_⟩
  rw [klProxObj_def, klProxObj_def, generalizedKL_def, generalizedKL_def,
    Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
    Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hdiff := l2Datafit_coord_diff (y := y i) hε hlam (hs i) (hq i)
  have hnonneg : 0 ≤ (lam / 2) * (q i - l2DatafitProx ε lam s y i) ^ 2 +
      ε * (l2DatafitProx ε lam s y i * klFun (q i / l2DatafitProx ε lam s y i)) :=
    add_nonneg (mul_nonneg (by linarith) (sq_nonneg _))
      (mul_nonneg hε.le
        (mul_nonneg (hqStar_pos i).le (klFun_nonneg (div_nonneg (hq i).le (hqStar_pos i).le))))
  dsimp only [l2DatafitProx_apply] at hdiff hnonneg ⊢
  linarith

/-- Uniqueness for Row 4 of Table 1: any positive minimizer of
`q ↦ (λ / 2) ‖q - y‖₂² + ε KL(q ‖ s)` equals `l2DatafitProx ε lam s y`. -/
theorem eq_l2DatafitProx_of_isKLProx [Fintype ι] {ε lam : ℝ} (hε : 0 < ε) (hlam : 0 < lam)
    {s y qStar : ι → ℝ} (hs : ∀ i, 0 < s i)
    (h : IsKLProx (fun q ↦ (lam / 2) * ∑ i, (q i - y i) ^ 2) ε s qStar) :
    qStar = l2DatafitProx ε lam s y := by
  have hq0_pos : ∀ i, 0 < l2DatafitProx ε lam s y i := fun i ↦ l2Datafit_pos hε hlam (hs i)
  have hle := h.2 (l2DatafitProx ε lam s y) hq0_pos
  rw [klProxObj_def, klProxObj_def, generalizedKL_def, generalizedKL_def,
    Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
    Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← sub_nonpos,
    ← Finset.sum_sub_distrib] at hle
  have hsum_eq : ∑ i, ((lam / 2) * (qStar i - l2DatafitProx ε lam s y i) ^ 2 +
      ε * (l2DatafitProx ε lam s y i * klFun (qStar i / l2DatafitProx ε lam s y i))) = 0 := by
    refine le_antisymm ?_ (Finset.sum_nonneg fun i _ ↦ ?_)
    · convert hle using 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      exact (l2Datafit_coord_diff (y := y i) hε hlam (hs i) (h.1 i)).symm
    · exact add_nonneg (mul_nonneg (by linarith) (sq_nonneg _))
        (mul_nonneg hε.le
          (mul_nonneg (hq0_pos i).le (klFun_nonneg (div_nonneg (h.1 i).le (hq0_pos i).le))))
  have hterm0 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
    add_nonneg (mul_nonneg (by linarith) (sq_nonneg _))
      (mul_nonneg hε.le
        (mul_nonneg (hq0_pos i).le
          (klFun_nonneg (div_nonneg (h.1 i).le (hq0_pos i).le))))).mp hsum_eq
  ext i
  have hi := hterm0 i (Finset.mem_univ i)
  have hsq_nonneg : 0 ≤ (lam / 2) * (qStar i - l2DatafitProx ε lam s y i) ^ 2 :=
    mul_nonneg (by linarith) (sq_nonneg _)
  have hkl_nonneg : 0 ≤ ε *
      (l2DatafitProx ε lam s y i * klFun (qStar i / l2DatafitProx ε lam s y i)) :=
    mul_nonneg hε.le
      (mul_nonneg (hq0_pos i).le (klFun_nonneg (div_nonneg (h.1 i).le (hq0_pos i).le)))
  have hsq0 : (lam / 2) * (qStar i - l2DatafitProx ε lam s y i) ^ 2 = 0 := by linarith
  rcases mul_eq_zero.mp hsq0 with hhalf | hpow
  · linarith
  · exact sub_eq_zero.mp (sq_eq_zero_iff.mp hpow)

/-! ### Row 5: Negative Poisson log-likelihood datafit `λ Poiss(q | y)` -/

/-- Negative Poisson log-likelihood datafit `Poiss(s | y) = - ∑_i (y_i log s_i - s_i)`. -/
@[expose] noncomputable def poissonLoss [Fintype ι] (s y : ι → ℝ) : ℝ :=
  -∑ i, (y i * Real.log (s i) - s i)

theorem poissonLoss_def [Fintype ι] (s y : ι → ℝ) :
    poissonLoss s y = -∑ i, (y i * Real.log (s i) - s i) :=
  rfl

/-- Closed-form KL proximal operator for the negative Poisson log-likelihood `λ Poiss(q | y)`:
`prox^KL_{λ Poiss(· | y)}(s)_i = (λ / ε) y_i W₀((λ y_i / (ε s_i)) exp(λ / ε))⁻¹`. -/
@[expose] noncomputable def poissonDatafitProx (ε lam : ℝ) (s y : ι → ℝ) : ι → ℝ :=
  fun i ↦ (lam / ε) * y i * (Real.lambertW ((lam * y i / (ε * s i)) * Real.exp (lam / ε)))⁻¹

theorem poissonDatafitProx_def (ε lam : ℝ) (s y : ι → ℝ) :
    poissonDatafitProx ε lam s y =
      fun i ↦ (lam / ε) * y i *
        (Real.lambertW ((lam * y i / (ε * s i)) * Real.exp (lam / ε)))⁻¹ :=
  rfl

@[simp]
theorem poissonDatafitProx_apply (ε lam : ℝ) (s y : ι → ℝ) (i : ι) :
    poissonDatafitProx ε lam s y i =
      (lam / ε) * y i * (Real.lambertW ((lam * y i / (ε * s i)) * Real.exp (lam / ε)))⁻¹ :=
  rfl

private lemma poissonDatafit_pos {ε lam s y : ℝ}
    (hε : 0 < ε) (hlam : 0 < lam) (hs : 0 < s) (hy : 0 < y) :
    0 < (lam / ε) * y * (Real.lambertW ((lam * y / (ε * s)) * Real.exp (lam / ε)))⁻¹ := by
  have hx : 0 < (lam * y / (ε * s)) * Real.exp (lam / ε) :=
    mul_pos (div_pos (mul_pos hlam hy) (mul_pos hε hs)) (Real.exp_pos _)
  exact mul_pos (mul_pos (div_pos hlam hε) hy) (inv_pos.mpr (Real.lambertW_pos hx))

private lemma poissonDatafit_coord_diff {ε lam s y q : ℝ}
    (hε : 0 < ε) (hlam : 0 < lam) (hs : 0 < s) (hy : 0 < y) (hq : 0 < q) :
    let qStar := (lam / ε) * y * (Real.lambertW ((lam * y / (ε * s)) * Real.exp (lam / ε)))⁻¹
    (-lam * (y * Real.log q - q) + ε * (q * Real.log (q / s) - q + s)) -
      (-lam * (y * Real.log qStar - qStar) + ε * (qStar * Real.log (qStar / s) - qStar + s)) =
    lam * y * (q / qStar - 1 - Real.log (q / qStar)) + ε * (qStar * klFun (q / qStar)) := by
  intro qStar
  have hqStar : 0 < qStar := poissonDatafit_pos hε hlam hs hy
  set x : ℝ := (lam * y / (ε * s)) * Real.exp (lam / ε)
  have hx : 0 < x := mul_pos (div_pos (mul_pos hlam hy) (mul_pos hε hs)) (Real.exp_pos _)
  have hx_ge : -Real.exp (-1) ≤ x :=
    (neg_lt_zero.mpr (Real.exp_pos (-1))).le.trans hx.le
  have hw_pos : 0 < Real.lambertW x := Real.lambertW_pos hx
  have hw_eq : (lam * y) / (ε * qStar) = Real.lambertW x := by
    simp only [qStar, x]
    field_simp [hε.ne', hlam.ne', hy.ne', hw_pos.ne']
  have hmul : ((lam * y) / (ε * qStar)) * Real.exp ((lam * y) / (ε * qStar)) = x := by
    rw [hw_eq]
    exact Real.lambertW_mul_exp hx_ge
  have hexp_eq : Real.exp ((lam * y) / (ε * qStar)) = (qStar / s) * Real.exp (lam / ε) := by
    have hcoeff : 0 < (lam * y) / ε := div_pos (mul_pos hlam hy) hε
    have h1 : ((lam * y) / ε) * (qStar⁻¹ * Real.exp ((lam * y) / (ε * qStar))) =
        ((lam * y) / ε) * (s⁻¹ * Real.exp (lam / ε)) := by
      have hl : ((lam * y) / (ε * qStar)) * Real.exp ((lam * y) / (ε * qStar)) =
          ((lam * y) / ε) * (qStar⁻¹ * Real.exp ((lam * y) / (ε * qStar))) := by
        field_simp [hε.ne', hqStar.ne']
      have hr : x = ((lam * y) / ε) * (s⁻¹ * Real.exp (lam / ε)) := by
        simp only [x]
        field_simp [hε.ne', hs.ne']
      linarith [hmul]
    have h2 := mul_left_cancel₀ hcoeff.ne' h1
    have hcancel : qStar * qStar⁻¹ = 1 := mul_inv_cancel₀ hqStar.ne'
    calc Real.exp ((lam * y) / (ε * qStar))
        = (qStar * qStar⁻¹) * Real.exp ((lam * y) / (ε * qStar)) := by rw [hcancel, one_mul]
      _ = qStar * (qStar⁻¹ * Real.exp ((lam * y) / (ε * qStar))) := by ring
      _ = qStar * (s⁻¹ * Real.exp (lam / ε)) := by rw [h2]
      _ = (qStar / s) * Real.exp (lam / ε) := by ring
  have hlog_stat : ε * (Real.log qStar - Real.log s) - lam * y / qStar + lam = 0 := by
    have hlog := congrArg Real.log hexp_eq
    rw [Real.log_exp, Real.log_mul (div_pos hqStar hs).ne' (Real.exp_ne_zero _),
      Real.log_exp] at hlog
    have hε_mul := congrArg (ε * ·) hlog
    field_simp [hε.ne', hqStar.ne'] at hε_mul
    have hdiv_q : lam * y / qStar = ε * Real.log (qStar / s) + lam := by
      rw [div_eq_iff hqStar.ne']
      linarith
    rw [← Real.log_div hqStar.ne' hs.ne']
    linarith
  rw [klFun_apply, Real.log_div hq.ne' hs.ne', Real.log_div hqStar.ne' hs.ne',
    Real.log_div hq.ne' hqStar.ne']
  have hexpand :
      (-lam * (y * Real.log q - q) + ε * (q * (Real.log q - Real.log s) - q + s)) -
        (-lam * (y * Real.log qStar - qStar) +
          ε * (qStar * (Real.log qStar - Real.log s) - qStar + s)) =
      lam * y * (q / qStar - 1 - (Real.log q - Real.log qStar)) +
        (ε * (Real.log qStar - Real.log s) - lam * y / qStar + lam) * (q - qStar) +
        ε * (qStar * (q / qStar * (Real.log q - Real.log qStar) + 1 - q / qStar)) := by
    field_simp [hqStar.ne']
    ring
  rw [hexpand, hlog_stat, zero_mul, add_zero]

/-- Row 5 of Table 1: `poissonDatafitProx ε lam s y` is a positive minimizer of
`q ↦ λ Poiss(q | y) + ε KL(q ‖ s)` for `ε > 0`, `λ > 0`, `s > 0`, and `y > 0`. -/
theorem isKLProx_poissonDatafitProx [Fintype ι] {ε lam : ℝ} (hε : 0 < ε) (hlam : 0 < lam)
    {s y : ι → ℝ} (hs : ∀ i, 0 < s i) (hy : ∀ i, 0 < y i) :
    IsKLProx (fun q ↦ lam * poissonLoss q y) ε s (poissonDatafitProx ε lam s y) := by
  have hqStar_pos : ∀ i, 0 < poissonDatafitProx ε lam s y i := fun i ↦
    poissonDatafit_pos hε hlam (hs i) (hy i)
  refine ⟨hqStar_pos, fun q hq ↦ ?_⟩
  rw [klProxObj_def, klProxObj_def, poissonLoss_def, poissonLoss_def,
    generalizedKL_def, generalizedKL_def]
  have hrw : ∀ v : ι → ℝ,
      lam * -∑ i, (y i * Real.log (v i) - v i) +
        ε * ∑ i, (v i * Real.log (v i / s i) - v i + s i) =
      ∑ i, (-lam * (y i * Real.log (v i) - v i) +
        ε * (v i * Real.log (v i / s i) - v i + s i)) := by
    intro v
    simp only [mul_neg, Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hrw q, hrw (poissonDatafitProx ε lam s y)]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hdiff := poissonDatafit_coord_diff hε hlam (hs i) (hy i) (hq i)
  have hlog_bound : 0 ≤ q i / poissonDatafitProx ε lam s y i - 1 -
      Real.log (q i / poissonDatafitProx ε lam s y i) := by
    linarith [Real.log_le_sub_one_of_pos (div_pos (hq i) (hqStar_pos i))]
  have hnonneg : 0 ≤ lam * y i *
        (q i / poissonDatafitProx ε lam s y i - 1 -
          Real.log (q i / poissonDatafitProx ε lam s y i)) +
      ε * (poissonDatafitProx ε lam s y i * klFun (q i / poissonDatafitProx ε lam s y i)) :=
    add_nonneg (mul_nonneg (mul_pos hlam (hy i)).le hlog_bound)
      (mul_nonneg hε.le
        (mul_nonneg (hqStar_pos i).le (klFun_nonneg (div_nonneg (hq i).le (hqStar_pos i).le))))
  dsimp only [poissonDatafitProx_apply] at hdiff hlog_bound hnonneg ⊢
  linarith

/-- Uniqueness for Row 5 of Table 1: any positive minimizer of
`q ↦ λ Poiss(q | y) + ε KL(q ‖ s)` equals `poissonDatafitProx ε lam s y`. -/
theorem eq_poissonDatafitProx_of_isKLProx [Fintype ι] {ε lam : ℝ} (hε : 0 < ε) (hlam : 0 < lam)
    {s y qStar : ι → ℝ} (hs : ∀ i, 0 < s i) (hy : ∀ i, 0 < y i)
    (h : IsKLProx (fun q ↦ lam * poissonLoss q y) ε s qStar) :
    qStar = poissonDatafitProx ε lam s y := by
  have hq0_pos : ∀ i, 0 < poissonDatafitProx ε lam s y i := fun i ↦
    poissonDatafit_pos hε hlam (hs i) (hy i)
  have hle := h.2 (poissonDatafitProx ε lam s y) hq0_pos
  rw [klProxObj_def, klProxObj_def, poissonLoss_def, poissonLoss_def,
    generalizedKL_def, generalizedKL_def] at hle
  have hrw : ∀ v : ι → ℝ,
      lam * -∑ i, (y i * Real.log (v i) - v i) +
        ε * ∑ i, (v i * Real.log (v i / s i) - v i + s i) =
      ∑ i, (-lam * (y i * Real.log (v i) - v i) +
        ε * (v i * Real.log (v i / s i) - v i + s i)) := by
    intro v
    simp only [mul_neg, Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hrw qStar, hrw (poissonDatafitProx ε lam s y), ← sub_nonpos, ← Finset.sum_sub_distrib] at hle
  have hterm_nonneg : ∀ i, 0 ≤ lam * y i *
        (qStar i / poissonDatafitProx ε lam s y i - 1 -
          Real.log (qStar i / poissonDatafitProx ε lam s y i)) +
      ε * (poissonDatafitProx ε lam s y i *
        klFun (qStar i / poissonDatafitProx ε lam s y i)) := by
    intro i
    have hlog_bound : 0 ≤ qStar i / poissonDatafitProx ε lam s y i - 1 -
        Real.log (qStar i / poissonDatafitProx ε lam s y i) := by
      linarith [Real.log_le_sub_one_of_pos (div_pos (h.1 i) (hq0_pos i))]
    exact add_nonneg (mul_nonneg (mul_pos hlam (hy i)).le hlog_bound)
      (mul_nonneg hε.le
        (mul_nonneg (hq0_pos i).le (klFun_nonneg (div_nonneg (h.1 i).le (hq0_pos i).le))))
  have hsum_eq : ∑ i, (lam * y i *
        (qStar i / poissonDatafitProx ε lam s y i - 1 -
          Real.log (qStar i / poissonDatafitProx ε lam s y i)) +
      ε * (poissonDatafitProx ε lam s y i *
        klFun (qStar i / poissonDatafitProx ε lam s y i))) = 0 := by
    refine le_antisymm ?_ (Finset.sum_nonneg fun i _ ↦ hterm_nonneg i)
    convert hle using 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    exact (poissonDatafit_coord_diff hε hlam (hs i) (hy i) (h.1 i)).symm
  have hterm0 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ hterm_nonneg i).mp hsum_eq
  ext i
  have hi := hterm0 i (Finset.mem_univ i)
  have hlog_bound : 0 ≤ lam * y i *
      (qStar i / poissonDatafitProx ε lam s y i - 1 -
        Real.log (qStar i / poissonDatafitProx ε lam s y i)) := by
    have h1 : 0 ≤ qStar i / poissonDatafitProx ε lam s y i - 1 -
        Real.log (qStar i / poissonDatafitProx ε lam s y i) := by
      linarith [Real.log_le_sub_one_of_pos (div_pos (h.1 i) (hq0_pos i))]
    exact mul_nonneg (mul_pos hlam (hy i)).le h1
  have hkl_nonneg : 0 ≤ ε * (poissonDatafitProx ε lam s y i *
      klFun (qStar i / poissonDatafitProx ε lam s y i)) :=
    mul_nonneg hε.le
      (mul_nonneg (hq0_pos i).le (klFun_nonneg (div_nonneg (h.1 i).le (hq0_pos i).le)))
  have hkl0 : ε * (poissonDatafitProx ε lam s y i *
      klFun (qStar i / poissonDatafitProx ε lam s y i)) = 0 := by linarith
  rcases mul_eq_zero.mp hkl0 with h1 | h2
  · exact False.elim (hε.ne' h1)
  · rcases mul_eq_zero.mp h2 with h3 | hkl_eq
    · exact False.elim ((hq0_pos i).ne' h3)
    · rw [klFun_eq_zero_iff (div_nonneg (h.1 i).le (hq0_pos i).le),
        div_eq_one_iff_eq (hq0_pos i).ne'] at hkl_eq
      exact hkl_eq

end DatafitProx

end Papers.arxiv_2504_04609
