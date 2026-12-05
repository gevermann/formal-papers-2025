module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Artem Riabinin, Egor Shulgin, Kaja
   Gruntkowska, Peter Richtárik, "Gluon: Making Muon & Scion Great Again! (Bridging Theory and
   Practice of LMO-based Optimizers for LLMs)", arXiv:2505.13416 (v1),
   https://arxiv.org/abs/2505.13416. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_13416.Defs

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Auxiliary Lemmas and Max-Norm Smoothness Analysis

This module formalizes Appendix A (`\section{Auxiliary lemmas}`, Lemmas 1–5) of `Gluon`
(`arXiv:2505.13416v1`), together with the counterexample and sharp repairs for Lemma 2:

1. **Lemma 1 (`lemma:generalized-smoothness`)**: Taylor remainder `abs_sub_sub_inner_gradient_le`,
   upper descent bound `apply_le_add_inner_gradient_add_sum`, quadratic growth `abs_apply_le`, and
   `layerGrad_eq_zero_of_L0_eq_zero_of_L1_eq_zero`.
2. **Lemma 2 (`lemma:L0vsL`), counterexample, and sharp repairs**: `IsMaxNormSmooth`,
   `bilinearCounterexample` (`exists_isMaxNormSmooth_not_isLayerwiseL0L1Smooth`), and sharp repairs
   `dualNorm_layerGrad_sub_update_le_of_isMaxNormSmooth`,
   `isLayerwiseL0L1Smooth_of_isMaxNormSmooth_subsingleton`, and
   `isLayerwiseL0L1Smooth_of_isMaxNormSmooth_addSeparable`.
3. **Lemmas 3–5 (`lemma:ineq`, `lemma:tech1`, `lemma:tech2`)**: `sq_sum_mul_div_sum_mul_sq_le`,
   `sum_rpow_neg_mul_prod_one_sub_le`, `tech2_part1`, `tech2_part2`, and
   `sum_rpow_neg_three_halves_le_three` (for term `I_4` in Theorem 8).

## Main declarations

* `Papers.arxiv_2505_13416.abs_sub_sub_inner_gradient_le`,
  `Papers.arxiv_2505_13416.apply_le_add_inner_gradient_add_sum`,
  `Papers.arxiv_2505_13416.abs_apply_le`,
  `Papers.arxiv_2505_13416.layerGrad_eq_zero_of_L0_eq_zero_of_L1_eq_zero`
* `Papers.arxiv_2505_13416.IsMaxNormSmooth`, `Papers.arxiv_2505_13416.bilinearCounterexample`,
  `Papers.arxiv_2505_13416.exists_isMaxNormSmooth_not_isLayerwiseL0L1Smooth`,
  `Papers.arxiv_2505_13416.dualNorm_layerGrad_sub_update_le_of_isMaxNormSmooth`,
  `Papers.arxiv_2505_13416.isLayerwiseL0L1Smooth_of_isMaxNormSmooth_subsingleton`,
  `Papers.arxiv_2505_13416.isLayerwiseL0L1Smooth_of_isMaxNormSmooth_addSeparable`
* `Papers.arxiv_2505_13416.sq_sum_mul_div_sum_mul_sq_le`,
  `Papers.arxiv_2505_13416.sum_rpow_neg_mul_prod_one_sub_le`,
  `Papers.arxiv_2505_13416.tech2_part1`, `Papers.arxiv_2505_13416.tech2_part2`,
  `Papers.arxiv_2505_13416.sum_rpow_neg_three_halves_le_three`

## Source correspondence

* `arxiv.tex` (`arXiv:2505.13416v1`): lines 486–509 (Lemma 1),
  lines 511–529 & 315 (Lemma 2), lines 532–546 (Lemma 3), lines 548–553 (Lemma 4), and
  lines 555–564 & 1244 (Lemma 5 and Theorem 8 term `I_4`).

## Formalization Notes

* **Statement discrepancy in Lemma 2 (`\label{lemma:L0vsL}`, lines 511–529 of
  `arXiv:2505.13416v1`)**: For `p ≥ 2` layers, `IsMaxNormSmooth` does not in general imply
  Assumption 1 (`IsLayerwiseL0L1Smooth`), which bounds `‖∇_i f(X) - ∇_i f(Y)‖_{(i)⋆}` by
  `‖X_i - Y_i‖_{(i)}` for arbitrary `X, Y`, whereas lines 524–528 vary only coordinate `j`.
  `bilinearCounterexample` (`f(X_0, X_1) = X_0 X_1` on `ℝ × ℝ`) is `2`-smooth under `‖·‖_max` yet
  fails `IsLayerwiseL0L1Smooth` for all `(L⁰, L¹)`. We prove both this counterexample and the
  three sharp repairs: single-layer updates, `p = 1` (`[Subsingleton ι]`, line 315), and
  additively layer-separable objectives.
-/

public section

namespace Papers.arxiv_2505_13416

open Set
open scoped InnerProductSpace

/-! ### Lemma 1: Generalized Smoothness Descent & Growth (`lemma:generalized-smoothness`) -/

section GeneralizedSmoothness

variable {ι : Type*} [Fintype ι]
variable {S : ι → Type*} [∀ i, NormedAddCommGroup (S i)] [∀ i, InnerProductSpace ℝ (S i)]
  [∀ i, FiniteDimensional ℝ (S i)]

/-- **Lemma 1 (`lemma:generalized-smoothness`, `arXiv:2505.13416v1`, lines 486–509)**:
under layer-wise `(L⁰, L¹)`-smoothness (`IsLayerwiseL0L1Smooth`), the first-order Taylor
remainder `|f(Y) - f(X) - ⟪∇f(X), Y - X⟫|` is bounded by
`∑ i, (L⁰_i + L¹_i ‖∇_i f(X)‖_{(i)⋆}) / 2 * ‖Y_i - X_i‖_{(i)}^2`. -/
theorem abs_sub_sub_inner_gradient_le {N : ∀ i, Seminorm ℝ (S i)} (hN : ∀ i, (N i).IsDefinite)
    {L0 L1 : ι → ℝ} {f : PiLp 2 S → ℝ} (hsmooth : IsLayerwiseL0L1Smooth N L0 L1 f)
    (X Y : PiLp 2 S) :
    |f Y - f X - ⟪gradient f X, Y - X⟫_ℝ| ≤
      ∑ i : ι, (L0 i + L1 i * dualNorm (N i) (layerGrad f X i)) / 2 * N i (Y i - X i) ^ 2 := by
  let γ : ℝ → PiLp 2 S := fun τ ↦ X + τ • (Y - X)
  let φ : ℝ → ℝ := fun τ ↦ f (γ τ) - τ * ⟪gradient f X, Y - X⟫_ℝ
  let d : ℝ → ℝ := fun τ ↦ ⟪gradient f (γ τ) - gradient f X, Y - X⟫_ℝ
  let M : ℝ := ∑ i : ι, (L0 i + L1 i * dualNorm (N i) (layerGrad f X i)) * N i (Y i - X i) ^ 2
  have hγ_deriv : ∀ τ : ℝ, HasDerivAt γ (Y - X) τ := fun τ ↦
    (((hasDerivAt_id τ).smul_const (Y - X)).const_add X).congr_deriv (one_smul ℝ (Y - X))
  have hφ_deriv : ∀ τ : ℝ, HasDerivAt φ (d τ) τ := fun τ ↦ by
    have hfτ : HasDerivAt (f ∘ γ) ⟪gradient f (γ τ), Y - X⟫_ℝ τ := by
      rw [← InnerProductSpace.toDual_apply_apply]
      exact HasFDerivAt.comp_hasDerivAt τ
        (hsmooth.differentiable (γ τ)).hasGradientAt.hasFDerivAt (hγ_deriv τ)
    exact (hfτ.sub (((hasDerivAt_id τ).mul_const ⟪gradient f X, Y - X⟫_ℝ).congr_deriv
      (one_mul _))).congr_deriv (inner_sub_left _ _ _).symm
  have hd_cont : Continuous d :=
    (((hsmooth.continuous_gradient hN).comp (continuous_const.add
      (continuous_id.smul continuous_const))).sub continuous_const).inner continuous_const
  have hftc : ∫ τ in (0 : ℝ)..1, d τ = f Y - f X - ⟪gradient f X, Y - X⟫_ℝ := by
    have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun τ _ ↦ hφ_deriv τ) (hd_cont.intervalIntegrable 0 1)
    have hφ1 : φ 1 = f Y - ⟪gradient f X, Y - X⟫_ℝ := by simp [φ, γ]
    have hφ0 : φ 0 = f X := by simp [φ, γ]
    linarith
  have hd_bound : ∀ τ ∈ Icc (0 : ℝ) 1, |d τ| ≤ M * τ := fun τ hτ ↦ by
    have hsum_le : ∑ i : ι, |⟪layerGrad f (γ τ) i - layerGrad f X i, Y i - X i⟫_ℝ| ≤
        ∑ i : ι, ((L0 i + L1 i * dualNorm (N i) (layerGrad f X i)) *
          (τ * N i (Y i - X i))) * N i (Y i - X i) := by
      refine Finset.sum_le_sum fun i _ ↦ (abs_inner_le_dualNorm_mul (hN i) _ _).trans ?_
      have hseg : N i (X i - (γ τ) i) = τ * N i (Y i - X i) := by
        rw [show X i - (γ τ) i = -(τ • (Y i - X i)) by simp [γ], map_neg_eq_map,
          map_smul_eq_mul, Real.norm_eq_abs, abs_of_nonneg hτ.1]
      rw [← neg_sub (layerGrad f X i), dualNorm_neg]
      exact mul_le_mul_of_nonneg_right
        (by simpa [hseg] using hsmooth.dualNorm_layerGrad_sub_le i X (γ τ)) (apply_nonneg (N i) _)
    rw [show d τ = ∑ i : ι, ⟪layerGrad f (γ τ) i - layerGrad f X i, Y i - X i⟫_ℝ by
      simp [d, PiLp.inner_apply, layerGrad_apply]]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (hsum_le.trans_eq ?_)
    simp only [M, Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hint_lin : ∫ τ in (0 : ℝ)..1, M * τ = M / 2 := by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (f' := fun τ ↦ M * τ)
      (fun τ _ ↦ (((hasDerivAt_pow 2 τ).const_mul (M / 2))).congr_deriv (by ring))
      ((continuous_const.mul continuous_id).intervalIntegrable 0 1)
    norm_num at h; exact h
  have hbound : |∫ τ in (0 : ℝ)..1, d τ| ≤ M / 2 :=
    (intervalIntegral.abs_integral_le_integral_abs zero_le_one).trans
      ((intervalIntegral.integral_mono_on zero_le_one (hd_cont.abs.intervalIntegrable 0 1)
        ((continuous_const.mul continuous_id).intervalIntegrable 0 1) hd_bound).trans_eq hint_lin)
  rw [hftc] at hbound
  refine hbound.trans_eq ?_
  simp only [M, Finset.sum_div]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Upper quadratic descent bound (`arXiv:2505.13416v1`, Lemma 1 & line 715):
`f(Y) ≤ f(X) + ⟪∇f(X), Y - X⟫ + ∑ i, (L⁰_i + L¹_i ‖∇_i f(X)‖_{(i)⋆}) / 2 * ‖X_i - Y_i‖_{(i)}^2`. -/
theorem apply_le_add_inner_gradient_add_sum {N : ∀ i, Seminorm ℝ (S i)}
    (hN : ∀ i, (N i).IsDefinite) {L0 L1 : ι → ℝ} {f : PiLp 2 S → ℝ}
    (hsmooth : IsLayerwiseL0L1Smooth N L0 L1 f) (X Y : PiLp 2 S) :
    f Y ≤ f X + ⟪gradient f X, Y - X⟫_ℝ +
      ∑ i : ι, (L0 i + L1 i * dualNorm (N i) (layerGrad f X i)) / 2 * N i (X i - Y i) ^ 2 := by
  have hle := (abs_le.mp (abs_sub_sub_inner_gradient_le hN hsmooth X Y)).2
  have hsum_eq :
      (∑ i : ι, (L0 i + L1 i * dualNorm (N i) (layerGrad f X i)) / 2 * N i (Y i - X i) ^ 2) =
        ∑ i : ι, (L0 i + L1 i * dualNorm (N i) (layerGrad f X i)) / 2 * N i (X i - Y i) ^ 2 :=
    Finset.sum_congr rfl fun i _ ↦ by rw [← neg_sub (X i) (Y i), map_neg_eq_map]
  linarith

/-- Euclidean quadratic growth bound on `|f Y|` around any reference point `X` under
`IsLayerwiseL0L1Smooth`, ensuring boundedness of `f` on norm-bounded subsets. -/
theorem abs_apply_le {N : ∀ i, Seminorm ℝ (S i)} (hN : ∀ i, (N i).IsDefinite)
    {L0 L1 : ι → ℝ} {f : PiLp 2 S → ℝ} (hsmooth : IsLayerwiseL0L1Smooth N L0 L1 f)
    (X Y : PiLp 2 S) :
    |f Y| ≤ |f X| + ‖gradient f X‖ * ‖Y - X‖ +
      (∑ i : ι, (L0 i + L1 i * dualNorm (N i) (layerGrad f X i)) / 2 *
        primalSupOnEuclidUnit (N i) ^ 2) * ‖Y - X‖ ^ 2 := by
  have hrem := abs_sub_sub_inner_gradient_le hN hsmooth X Y
  have h1 := abs_add_le (f X + ⟪gradient f X, Y - X⟫_ℝ) (f Y - f X - ⟪gradient f X, Y - X⟫_ℝ)
  rw [show (f X + ⟪gradient f X, Y - X⟫_ℝ) + (f Y - f X - ⟪gradient f X, Y - X⟫_ℝ) = f Y by ring]
    at h1
  have hquad :
      (∑ i : ι, (L0 i + L1 i * dualNorm (N i) (layerGrad f X i)) / 2 * N i (Y i - X i) ^ 2) ≤
        (∑ i : ι, (L0 i + L1 i * dualNorm (N i) (layerGrad f X i)) / 2 *
          primalSupOnEuclidUnit (N i) ^ 2) * ‖Y - X‖ ^ 2 := by
    rw [Finset.sum_mul]; refine Finset.sum_le_sum fun i _ ↦ ?_
    have hcoeff : 0 ≤ (L0 i + L1 i * dualNorm (N i) (layerGrad f X i)) / 2 := by
      have := hsmooth.L0_nonneg i; have := hsmooth.L1_nonneg i
      have := dualNorm_nonneg (N i) (hN i) (layerGrad f X i); positivity
    have hNi : N i (Y i - X i) ≤ primalSupOnEuclidUnit (N i) * ‖Y - X‖ :=
      (seminorm_le_primalSupOnEuclidUnit_mul_norm (hN i) ((Y - X) i)).trans
        (mul_le_mul_of_nonneg_left (PiLp.norm_apply_le (Y - X) i)
          (primalSupOnEuclidUnit_nonneg (hN i)))
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (apply_nonneg (N i) _) hNi 2)
      hcoeff).trans_eq (by ring)
  linarith [abs_add_le (f X) ⟪gradient f X, Y - X⟫_ℝ, abs_real_inner_le_norm (gradient f X) (Y - X)]

/-- If `f` is bounded below and satisfies `IsLayerwiseL0L1Smooth N L0 L1 f` with `L0 i = 0` and
`L1 i = 0` on layer `i`, then `layerGrad f X i = 0` everywhere (`f` is constant along layer `i`). -/
theorem layerGrad_eq_zero_of_L0_eq_zero_of_L1_eq_zero {N : ∀ j, Seminorm ℝ (S j)}
    (hN : ∀ j, (N j).IsDefinite) {L0 L1 : ι → ℝ} {f : PiLp 2 S → ℝ}
    (hsmooth : IsLayerwiseL0L1Smooth N L0 L1 f) (hbdd : BddBelow (Set.range f))
    {i : ι} (hL0 : L0 i = 0) (hL1 : L1 i = 0) (X : PiLp 2 S) :
    layerGrad f X i = 0 := by
  classical
  by_contra hne
  set g : S i := layerGrad f X i
  have hg_pos : 0 < ‖g‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hne)
  let r : ℝ := (f X - sInf (Set.range f) + 1) / ‖g‖ ^ 2
  let Y : PiLp 2 S := WithLp.toLp 2 (Function.update (WithLp.ofLp X) i (X i - r • g))
  have hdesc := apply_le_add_inner_gradient_add_sum hN hsmooth X Y
  have hinner : ⟪gradient f X, Y - X⟫_ℝ = -(r * ‖g‖ ^ 2) := by
    rw [inner_gradient_eq_sum_layerGrad, Finset.sum_eq_single i]
    · simp [Y, g, inner_smul_right]
    · intro j _ hji; simp [Y, hji]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  have hquad :
      (∑ j : ι, (L0 j + L1 j * dualNorm (N j) (layerGrad f X j)) / 2 * N j (X j - Y j) ^ 2) = 0 :=
    Finset.sum_eq_zero fun j _ ↦ by
      by_cases hji : j = i
      · subst hji; simp [hL0, hL1]
      · simp [Y, hji]
  linarith [div_mul_cancel₀ (f X - sInf (Set.range f) + 1) hg_pos.ne', sInf_range_le_apply hbdd Y]

end GeneralizedSmoothness

/-! ### Lemma 2 (`lemma:L0vsL`), Counterexample, and Sharp Repairs -/

section MaxNormSmoothness

variable {ι : Type*} [Fintype ι]
variable {S : ι → Type*} [∀ i, NormedAddCommGroup (S i)] [∀ i, InnerProductSpace ℝ (S i)]

/-- Global `L`-smoothness of `f : PiLp 2 S → ℝ` with respect to the product max-norm
`layerMaxSeminorm N` (`arXiv:2505.13416v1`, Lemma 2, `lemma:L0vsL`, lines 511–516). -/
def IsMaxNormSmooth [∀ i, CompleteSpace (S i)] (N : ∀ i, Seminorm ℝ (S i)) (L : ℝ)
    (f : PiLp 2 S → ℝ) : Prop :=
  Differentiable ℝ f ∧ 0 ≤ L ∧
    ∀ X Y : PiLp 2 S,
      dualNorm (layerMaxSeminorm N) (gradient f X - gradient f Y) ≤ L * layerMaxSeminorm N (X - Y)

lemma isMaxNormSmooth_def [∀ i, CompleteSpace (S i)] (N : ∀ i, Seminorm ℝ (S i)) (L : ℝ)
    (f : PiLp 2 S → ℝ) :
    IsMaxNormSmooth N L f = (Differentiable ℝ f ∧ 0 ≤ L ∧ ∀ X Y : PiLp 2 S,
      dualNorm (layerMaxSeminorm N) (gradient f X - gradient f Y) ≤
        L * layerMaxSeminorm N (X - Y)) := by rfl

lemma IsMaxNormSmooth.differentiable [∀ i, CompleteSpace (S i)]
    {N : ∀ i, Seminorm ℝ (S i)} {L : ℝ} {f : PiLp 2 S → ℝ} (h : IsMaxNormSmooth N L f) :
    Differentiable ℝ f := h.1

lemma IsMaxNormSmooth.nonneg [∀ i, CompleteSpace (S i)]
    {N : ∀ i, Seminorm ℝ (S i)} {L : ℝ} {f : PiLp 2 S → ℝ} (h : IsMaxNormSmooth N L f) :
    0 ≤ L := h.2.1

lemma IsMaxNormSmooth.dualNorm_gradient_sub_le [∀ i, CompleteSpace (S i)]
    {N : ∀ i, Seminorm ℝ (S i)} {L : ℝ} {f : PiLp 2 S → ℝ} (h : IsMaxNormSmooth N L f)
    (X Y : PiLp 2 S) :
    dualNorm (layerMaxSeminorm N) (gradient f X - gradient f Y) ≤ L * layerMaxSeminorm N (X - Y) :=
  h.2.2 X Y

/-- Two-layer bilinear objective `f(X_0, X_1) = X_0 * X_1` on `PiLp 2 (fun _ : Fin 2 ↦ ℝ)`
refuting the unrestricted multi-layer claim of Lemma 2 (`lemma:L0vsL`). -/
def bilinearCounterexample (X : PiLp 2 (fun _ : Fin 2 ↦ ℝ)) : ℝ := X 0 * X 1

@[simp] lemma bilinearCounterexample_apply (X : PiLp 2 (fun _ : Fin 2 ↦ ℝ)) :
    bilinearCounterexample X = X 0 * X 1 := by rfl

private lemma hasGradientAt_bilinearCounterexample (X : PiLp 2 (fun _ : Fin 2 ↦ ℝ)) :
    HasGradientAt bilinearCounterexample (WithLp.toLp 2 ![X 1, X 0]) X := by
  let c0 : PiLp 2 (fun _ : Fin 2 ↦ ℝ) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 0
  let c1 : PiLp 2 (fun _ : Fin 2 ↦ ℝ) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 1
  have hfderiv : HasFDerivAt bilinearCounterexample (c0 X • c1 + c1 X • c0) X :=
    (c0.hasFDerivAt (x := X)).mul (c1.hasFDerivAt (x := X))
  rw [hasGradientAt_iff_hasFDerivAt]
  refine hfderiv.congr_fderiv ?_
  ext Z; rw [InnerProductSpace.toDual_apply_apply, PiLp.inner_apply, Fin.sum_univ_two]
  simp only [c0, c1, add_apply, smul_apply, PiLp.proj_apply, smul_eq_mul,
    Matrix.cons_val_zero, Matrix.cons_val_one, RCLike.inner_apply, conj_trivial]; ring

private lemma gradient_bilinearCounterexample (X : PiLp 2 (fun _ : Fin 2 ↦ ℝ)) :
    gradient bilinearCounterexample X = WithLp.toLp 2 ![X 1, X 0] :=
  (hasGradientAt_bilinearCounterexample X).gradient

/-- `bilinearCounterexample` is `2`-smooth with respect to the product max-norm over Euclidean
layer norms on `Fin 2`. -/
theorem isMaxNormSmooth_bilinearCounterexample :
    IsMaxNormSmooth (fun _ : Fin 2 ↦ normSeminorm ℝ ℝ) 2 bilinearCounterexample := by
  let N : Fin 2 → Seminorm ℝ ℝ := fun _ ↦ normSeminorm ℝ ℝ
  refine ⟨fun X ↦ (hasGradientAt_bilinearCounterexample X).differentiableAt, by norm_num,
    fun X Y ↦ ?_⟩
  rw [dualNorm_layerMaxSeminorm (fun _ ↦ Seminorm.isDefinite_normSeminorm ℝ ℝ),
    gradient_bilinearCounterexample, gradient_bilinearCounterexample]
  have h0 := le_layerMaxSeminorm N (X - Y) 0
  have h1 := le_layerMaxSeminorm N (X - Y) 1
  simp only [N, coe_normSeminorm, Fin.sum_univ_two, dualNorm_normSeminorm, PiLp.sub_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1 ⊢
  linarith

/-- `bilinearCounterexample` fails `IsLayerwiseL0L1Smooth` for every choice of `(L⁰, L¹)` because
perturbing layer `1` alters layer `0`'s gradient while layer `0`'s displacement is zero. -/
theorem not_isLayerwiseL0L1Smooth_bilinearCounterexample (L0 L1 : Fin 2 → ℝ) :
    ¬ IsLayerwiseL0L1Smooth (fun _ : Fin 2 ↦ normSeminorm ℝ ℝ) L0 L1 bilinearCounterexample := by
  intro hsmooth
  have h0 := hsmooth.dualNorm_layerGrad_sub_le 0 (WithLp.toLp 2 ![0, 0]) (WithLp.toLp 2 ![0, 1])
  simp only [layerGrad_apply, gradient_bilinearCounterexample, dualNorm_normSeminorm,
    coe_normSeminorm, WithLp.ofLp_toLp, Matrix.cons_val_zero] at h0
  norm_num at h0

/-- **Counterexample to unrestricted Lemma 2 (`lemma:L0vsL`)**: on two scalar layers `Fin 2`, there
exists an objective that is `2`-smooth with respect to `layerMaxSeminorm` yet fails
`IsLayerwiseL0L1Smooth` for all `(L⁰, L¹)`. -/
theorem exists_isMaxNormSmooth_not_isLayerwiseL0L1Smooth :
    ∃ f : PiLp 2 (fun _ : Fin 2 ↦ ℝ) → ℝ,
      IsMaxNormSmooth (fun _ : Fin 2 ↦ normSeminorm ℝ ℝ) 2 f ∧ ∀ L0 L1 : Fin 2 → ℝ,
        ¬ IsLayerwiseL0L1Smooth (fun _ : Fin 2 ↦ normSeminorm ℝ ℝ) L0 L1 f :=
  ⟨bilinearCounterexample, isMaxNormSmooth_bilinearCounterexample,
    not_isLayerwiseL0L1Smooth_bilinearCounterexample⟩

/-- **Sharp Repair 2a (coordinate-update smoothness, `arXiv:2505.13416v1`, lines 524–528)**:
if `f` satisfies `IsMaxNormSmooth N L f` and `Y` differs from `X` only in layer `j`, then
`dualNorm (N j) (layerGrad f X j - layerGrad f Y j) ≤ L * N j (X j - Y j)`. -/
theorem dualNorm_layerGrad_sub_update_le_of_isMaxNormSmooth [DecidableEq ι]
    [∀ i, FiniteDimensional ℝ (S i)] {N : ∀ i, Seminorm ℝ (S i)} (hN : ∀ i, (N i).IsDefinite)
    {L : ℝ} {f : PiLp 2 S → ℝ} (hmax : IsMaxNormSmooth N L f)
    (X : PiLp 2 S) (j : ι) (Yj : S j) :
    let Y : PiLp 2 S := WithLp.toLp 2 (Function.update (WithLp.ofLp X) j Yj)
    dualNorm (N j) (layerGrad f X j - layerGrad f Y j) ≤ L * N j (X j - Y j) := by
  intro Y
  have hsingle : dualNorm (N j) (layerGrad f X j - layerGrad f Y j) ≤
      dualNorm (layerMaxSeminorm N) (gradient f X - gradient f Y) := by
    rw [dualNorm_layerMaxSeminorm hN, layerGrad_apply, layerGrad_apply, ← PiLp.sub_apply]
    exact Finset.single_le_sum (fun i _ ↦ dualNorm_nonneg (N i) (hN i) _) (Finset.mem_univ j)
  have hmax_le : layerMaxSeminorm N (X - Y) ≤ N j (X j - Y j) := by
    rw [layerMaxSeminorm_le_iff (apply_nonneg (N j) (X j - Y j))]
    intro i
    by_cases hij : i = j
    · subst hij; exact le_rfl
    · simp [Y, hij]
  exact hsingle.trans ((hmax.dualNorm_gradient_sub_le X Y).trans
    (mul_le_mul_of_nonneg_left hmax_le hmax.nonneg))

/-- **Sharp Repair 2b (single-layer regime `p = 1`, `arXiv:2505.13416v1`, line 315)**:
when `ι` has at most one layer (`[Subsingleton ι]`), `IsMaxNormSmooth N L f` implies
`IsLayerwiseL0L1Smooth N (fun _ ↦ L) (fun _ ↦ 0) f`. -/
theorem isLayerwiseL0L1Smooth_of_isMaxNormSmooth_subsingleton [Subsingleton ι]
    [∀ i, FiniteDimensional ℝ (S i)] {N : ∀ i, Seminorm ℝ (S i)} (hN : ∀ i, (N i).IsDefinite)
    {L : ℝ} {f : PiLp 2 S → ℝ} (hmax : IsMaxNormSmooth N L f) :
    IsLayerwiseL0L1Smooth N (fun _ ↦ L) (fun _ ↦ 0) f := by
  classical
  rw [isLayerwiseL0L1Smooth_def]
  refine ⟨hmax.differentiable, fun _ ↦ ⟨hmax.nonneg, le_rfl⟩, fun i X Y ↦ ?_⟩
  have hY : Y = WithLp.toLp 2 (Function.update (WithLp.ofLp X) i (Y i)) := by
    ext k; rw [Subsingleton.elim k i]; simp
  have hup := dualNorm_layerGrad_sub_update_le_of_isMaxNormSmooth hN hmax X i (Y i)
  dsimp only at hup; rw [← hY] at hup; simpa using hup

/-- **Sharp Repair 2c (additively layer-separable objectives)**:
if `f X = ∑ i, g i (X i)` for differentiable component functions `g i : S i → ℝ`, then
`IsMaxNormSmooth N L f` implies `IsLayerwiseL0L1Smooth N (fun _ ↦ L) (fun _ ↦ 0) f`. -/
theorem isLayerwiseL0L1Smooth_of_isMaxNormSmooth_addSeparable [∀ i, FiniteDimensional ℝ (S i)]
    {N : ∀ i, Seminorm ℝ (S i)} (hN : ∀ i, (N i).IsDefinite) {L : ℝ} {f : PiLp 2 S → ℝ}
    (hsep : ∃ g : ∀ i, S i → ℝ, (∀ i, Differentiable ℝ (g i)) ∧ ∀ X : PiLp 2 S,
      f X = ∑ i : ι, g i (X i))
    (hmax : IsMaxNormSmooth N L f) :
    IsLayerwiseL0L1Smooth N (fun _ ↦ L) (fun _ ↦ 0) f := by
  classical
  rcases hsep with ⟨g, hg_diff, hf_eq⟩
  have hgrad_layer : ∀ (Z : PiLp 2 S) (i : ι), layerGrad f Z i = gradient (g i) (Z i) := by
    intro Z i
    have hhas : HasGradientAt f (WithLp.toLp 2 (fun j ↦ gradient (g j) (Z j))) Z := by
      rw [hasGradientAt_iff_hasFDerivAt]
      have hsum : HasFDerivAt (∑ j : ι, fun X : PiLp 2 S ↦ g j (X j))
          (∑ j : ι, (InnerProductSpace.toDual ℝ (S j) (gradient (g j) (Z j))).comp
            (PiLp.proj (p := 2) (𝕜 := ℝ) S j)) Z :=
        HasFDerivAt.sum fun j _ ↦ (hg_diff j (Z j)).hasGradientAt.hasFDerivAt.comp Z
          ((PiLp.proj (p := 2) (𝕜 := ℝ) S j).hasFDerivAt)
      rw [show (∑ j : ι, fun X : PiLp 2 S ↦ g j (X j)) = f by ext X; simp [hf_eq X]] at hsum
      exact hsum.congr_fderiv (by ext W; simp [PiLp.inner_apply])
    simp [layerGrad_apply, hhas.gradient]
  rw [isLayerwiseL0L1Smooth_def]
  refine ⟨hmax.differentiable, fun _ ↦ ⟨hmax.nonneg, le_rfl⟩, fun i X Y ↦ ?_⟩
  let Ys : PiLp 2 S := WithLp.toLp 2 (Function.update (WithLp.ofLp X) i (Y i))
  have hup : dualNorm (N i) (layerGrad f X i - layerGrad f Ys i) ≤ L * N i (X i - Ys i) :=
    dualNorm_layerGrad_sub_update_le_of_isMaxNormSmooth hN hmax X i (Y i)
  have hYs_i : Ys i = Y i := by simp [Ys]
  rw [hgrad_layer Ys i, hYs_i, ← hgrad_layer Y i] at hup
  simpa using hup

end MaxNormSmoothness

/-! ### Lemma 3: Weighted Cauchy–Schwarz Ratio Inequality (`lemma:ineq`) -/

section WeightedCauchySchwarz

/-- Positive-denominator form of **Lemma 3 (`lemma:ineq`, `arXiv:2505.13416v1`, lines 532–546)**:
if `0 < z i` for all `i` and `0 < ∑ i, z i * x i ^ 2`, then
`(∑ i, x i * y i)^2 / (∑ i, z i * x i^2) ≤ ∑ i, y i^2 / z i`. -/
theorem sq_sum_mul_div_sum_mul_sq_le_of_sum_pos {ι : Type*} [Fintype ι] {x y z : ι → ℝ}
    (hz : ∀ i : ι, 0 < z i) (hsum : 0 < ∑ i : ι, z i * x i ^ 2) :
    (∑ i : ι, x i * y i) ^ 2 / (∑ i : ι, z i * x i ^ 2) ≤ ∑ i : ι, y i ^ 2 / z i := by
  rw [div_le_iff₀ hsum]
  have hrew : (∑ i : ι, x i * y i) =
      ∑ i : ι, (y i / Real.sqrt (z i)) * (Real.sqrt (z i) * x i) :=
    Finset.sum_congr rfl fun i _ ↦ by
      have : Real.sqrt (z i) ≠ 0 := (Real.sqrt_pos.mpr (hz i)).ne'; field_simp
  rw [hrew]
  refine (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _).trans_eq ?_
  congr 1 <;> refine Finset.sum_congr rfl fun i _ ↦ ?_
  · rw [div_pow, Real.sq_sqrt (hz i).le]
  · rw [mul_pow, Real.sq_sqrt (hz i).le]

/-- **Lemma 3 (`lemma:ineq`, `arXiv:2505.13416v1`, lines 532–546)**:
for `x y z : ι → ℝ` with `∃ i, x i ≠ 0` (`max_i |x_i| > 0`) and `∀ i, 0 < z i`,
`(∑ i, x i * y i)^2 / (∑ i, z i * x i^2) ≤ ∑ i, y i^2 / z i`. -/
theorem sq_sum_mul_div_sum_mul_sq_le {ι : Type*} [Fintype ι] {x y z : ι → ℝ}
    (hx : ∃ i : ι, x i ≠ 0) (hz : ∀ i : ι, 0 < z i) :
    (∑ i : ι, x i * y i) ^ 2 / (∑ i : ι, z i * x i ^ 2) ≤ ∑ i : ι, y i ^ 2 / z i := by
  rcases hx with ⟨i₀, hi₀⟩
  exact sq_sum_mul_div_sum_mul_sq_le_of_sum_pos hz
    (Finset.sum_pos' (fun i _ ↦ mul_nonneg (hz i).le (sq_nonneg (x i)))
      ⟨i₀, Finset.mem_univ i₀, mul_pos (hz i₀) (sq_pos_of_ne_zero hi₀)⟩)

end WeightedCauchySchwarz

/-! ### Lemma 4: Technical Step-Decay Product-Sum Inequality (`lemma:tech1`) -/

section TechLemma1

private lemma rpow_neg_bounds_diff_one_sub {q u : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hu : 0 < u) :
    (u + 1) ^ (-q) ≤ ((u + 1) ^ (1 - q) - u ^ (1 - q)) / (1 - q) ∧
      ((u + 1) ^ (1 - q) - u ^ (1 - q)) / (1 - q) ≤ u ^ (-q) := by
  have h1q : 0 < 1 - q := sub_pos.mpr hq1
  let F : ℝ → ℝ := fun x ↦ x ^ (1 - q) / (1 - q)
  have hderiv : ∀ x ∈ Ioo u (u + 1), HasDerivAt F (x ^ (-q)) x := fun x hx ↦ by
    refine ((Real.hasDerivAt_rpow_const (p := 1 - q) (Or.inl (hu.trans hx.1).ne')).div_const
      (1 - q)).congr_deriv ?_
    rw [show 1 - q - 1 = -q by ring, mul_div_cancel_left₀ _ h1q.ne']
  have hcont : ContinuousOn F (Icc u (u + 1)) :=
    (ContinuousOn.rpow_const continuousOn_id fun x (hx : x ∈ Icc u (u + 1)) ↦
      Or.inl (hu.trans_le hx.1).ne').div_const (1 - q)
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope F (fun x ↦ x ^ (-q))
    (lt_add_one u) hcont hderiv
  have h1 : (F (u + 1) - F u) / (u + 1 - u) = ((u + 1) ^ (1 - q) - u ^ (1 - q)) / (1 - q) := by
    simp [F, sub_div]
  have hc_pos : 0 < c := hu.trans hc.1
  rw [show ((u + 1) ^ (1 - q) - u ^ (1 - q)) / (1 - q) = c ^ (-q) by linarith]
  exact ⟨by rw [Real.rpow_neg (by linarith), Real.rpow_neg hc_pos.le]
            exact inv_anti₀ (Real.rpow_pos_of_pos hc_pos q)
              (Real.rpow_le_rpow hc_pos.le hc.2.le hq0.le),
         by rw [Real.rpow_neg hc_pos.le, Real.rpow_neg hu.le]
            exact inv_anti₀ (Real.rpow_pos_of_pos hu q)
              (Real.rpow_le_rpow hu.le hc.1.le hq0.le)⟩

private lemma one_sub_succ_rpow_neg_nonneg {q : ℝ} (hq0 : 0 ≤ q) (τ : ℕ) :
    0 ≤ 1 - ((τ + 1 : ℝ) ^ (-q)) := by
  have hτ1 : (1 : ℝ) ≤ (τ : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) τ]
  have hrp : ((τ : ℝ) + 1) ^ (-q) ≤ 1 := by
    rw [Real.rpow_neg (by positivity)]
    exact inv_le_one_of_one_le₀ (Real.one_le_rpow hτ1 hq0)
  linarith

/-- **Lemma 4 (`lemma:tech1`, `arXiv:2505.13416v1`, lines 548–553)**:
for `0 < q < 1`, `q ≤ p`, and natural numbers `2 ≤ a ≤ b`,
`∑_{k=a-1}^{b-1} (1 + k)^{-p} ∏_{τ=a-1}^k (1 - (τ + 1)^{-q}) ≤
(a - 1)^{q - p} exp((a^{1-q} - (a - 1)^{1-q}) / (1 - q))`. -/
theorem sum_rpow_neg_mul_prod_one_sub_le {q p : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hpq : q ≤ p)
    {a b : ℕ} (ha : 2 ≤ a) (hab : a ≤ b) :
    ∑ k ∈ Finset.Ico (a - 1) b,
      ((1 + k : ℝ) ^ (-p)) * (∏ τ ∈ Finset.Icc (a - 1) k, (1 - ((τ + 1 : ℝ) ^ (-q)))) ≤
      ((a - 1 : ℝ) ^ (q - p)) *
        Real.exp (((a : ℝ) ^ (1 - q) - (a - 1 : ℝ) ^ (1 - q)) / (1 - q)) := by
  have h1q : 0 < 1 - q := sub_pos.mpr hq1
  have ha1_cast : ((a - 1 : ℕ) : ℝ) = (a : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ a), Nat.cast_one]
  have ha1_pos : 0 < (a : ℝ) - 1 := by linarith [show (2 : ℝ) ≤ a by exact_mod_cast ha]
  let F : ℕ → ℝ := fun m ↦ ((m : ℝ) ^ (1 - q) - ((a : ℝ) - 1) ^ (1 - q)) / (1 - q)
  have hF_a1 : F (a - 1) = 0 := by simp [F, ha1_cast]
  have hF_diff : ∀ m : ℕ,
      F (m + 1) - F m = (((m : ℝ) + 1) ^ (1 - q) - (m : ℝ) ^ (1 - q)) / (1 - q) := fun m ↦ by
    dsimp [F]; push_cast; ring
  let C : ℝ := (((a : ℝ) - 1) ^ (q - p)) * Real.exp (F a)
  have hC_nonneg : 0 ≤ C := mul_nonneg (Real.rpow_nonneg ha1_pos.le _) (Real.exp_pos _).le
  have hterm : ∀ k ∈ Finset.Ico (a - 1) b,
      ((1 + k : ℝ) ^ (-p)) * (∏ τ ∈ Finset.Icc (a - 1) k, (1 - ((τ + 1 : ℝ) ^ (-q)))) ≤
        C * (Real.exp (-F k) - Real.exp (-F (k + 1))) := by
    intro k hk
    have hk_ge : a - 1 ≤ k := (Finset.mem_Ico.mp hk).1
    have hk_pos : 0 < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    have hk1_pos : 0 < (k : ℝ) + 1 := by linarith
    have hprod_le : (∏ τ ∈ Finset.Icc (a - 1) k, (1 - ((τ + 1 : ℝ) ^ (-q)))) ≤
        Real.exp (-∑ τ ∈ Finset.Icc (a - 1) k, ((τ + 1 : ℝ) ^ (-q))) := by
      refine (Finset.prod_le_prod₀ (g := fun (τ : ℕ) ↦ Real.exp (-((τ + 1 : ℝ) ^ (-q))))
        (fun τ _ ↦ one_sub_succ_rpow_neg_nonneg hq0.le τ) fun τ _ ↦ ?_).trans_eq ?_
      · linarith [Real.add_one_le_exp (-((τ + 1 : ℝ) ^ (-q)))]
      · rw [← Real.exp_sum, Finset.sum_neg_distrib]
    have hsum_ge : F (k + 1) - F a ≤ ∑ τ ∈ Finset.Icc (a - 1) k, ((τ + 1 : ℝ) ^ (-q)) := by
      have htel : ∑ τ ∈ Finset.Ico (a - 1) (k + 1), (F (τ + 2) - F (τ + 1)) = F (k + 2) - F a := by
        simpa [show a - 1 + 1 = a by omega, add_assoc] using
          Finset.sum_Ico_sub (fun m ↦ F (m + 1)) (by omega : a - 1 ≤ k + 1)
      have hpw : ∑ τ ∈ Finset.Ico (a - 1) (k + 1), (F (τ + 2) - F (τ + 1)) ≤
          ∑ τ ∈ Finset.Icc (a - 1) k, ((τ + 1 : ℝ) ^ (-q)) := by
        rw [Finset.Ico_add_one_right_eq_Icc]
        refine Finset.sum_le_sum fun τ _ ↦ ?_
        have hub := (rpow_neg_bounds_diff_one_sub hq0 hq1 (by positivity : 0 < (τ : ℝ) + 1)).2
        have hd := hF_diff (τ + 1); push_cast at hd; linarith
      have hF_mono : F (k + 1) ≤ F (k + 2) :=
        div_le_div_of_nonneg_right (sub_le_sub_right
          (Real.rpow_le_rpow (by positivity) (by push_cast; linarith) h1q.le) _) h1q.le
      linarith
    have hexp_le : Real.exp (-∑ τ ∈ Finset.Icc (a - 1) k, ((τ + 1 : ℝ) ^ (-q))) ≤
        Real.exp (F a) * Real.exp (-F (k + 1)) :=
      (Real.exp_le_exp.mpr (by linarith : -∑ τ ∈ Finset.Icc (a - 1) k,
        ((τ + 1 : ℝ) ^ (-q)) ≤ F a + (-F (k + 1)))).trans_eq (Real.exp_add _ _)
    have hrpow_split : ((1 + k : ℝ) ^ (-p)) ≤
        (((a : ℝ) - 1) ^ (q - p)) * ((k + 1 : ℝ) ^ (-q)) := by
      rw [add_comm (1 : ℝ) (k : ℝ), show -p = (q - p) + (-q) by ring, Real.rpow_add hk1_pos]
      refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hk1_pos.le _)
      have ha_le : (a : ℝ) - 1 ≤ (k : ℝ) + 1 := by
        rw [← ha1_cast]; exact_mod_cast (by omega : a - 1 ≤ k + 1)
      rw [show q - p = -(p - q) by ring, Real.rpow_neg hk1_pos.le, Real.rpow_neg ha1_pos.le]
      exact inv_anti₀ (Real.rpow_pos_of_pos ha1_pos _)
        (Real.rpow_le_rpow ha1_pos.le ha_le (sub_nonneg.mpr hpq))
    have hstep_lb : ((k + 1 : ℝ) ^ (-q)) ≤ F (k + 1) - F k := by
      linarith [(rpow_neg_bounds_diff_one_sub hq0 hq1 hk_pos).1, hF_diff k]
    have htel_step :
        ((k + 1 : ℝ) ^ (-q)) * Real.exp (-F (k + 1)) ≤ Real.exp (-F k) - Real.exp (-F (k + 1)) := by
      set z : ℝ := F (k + 1) - F k
      have heq_F : -F (k + 1) = -z + (-F k) := by dsimp [z]; ring
      have hz_exp : z * Real.exp (-z) ≤ 1 - Real.exp (-z) := by
        have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp z) (Real.exp_pos (-z)).le
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, add_mul, one_mul] at h; linarith
      rw [heq_F, Real.exp_add, ← mul_assoc]
      refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hstep_lb
        (Real.exp_pos _).le) (Real.exp_pos _).le).trans ?_
      refine (mul_le_mul_of_nonneg_right hz_exp (Real.exp_pos _).le).trans_eq ?_
      rw [sub_mul, one_mul, ← Real.exp_add]
    refine (mul_le_mul hrpow_split (hprod_le.trans hexp_le)
      (Finset.prod_nonneg fun τ _ ↦ one_sub_succ_rpow_neg_nonneg hq0.le τ)
      (mul_nonneg (Real.rpow_nonneg ha1_pos.le _) (Real.rpow_nonneg hk1_pos.le _))).trans ?_
    rw [show ((((a : ℝ) - 1) ^ (q - p)) * ((k + 1 : ℝ) ^ (-q))) *
        (Real.exp (F a) * Real.exp (-F (k + 1))) =
        C * (((k + 1 : ℝ) ^ (-q)) * Real.exp (-F (k + 1))) by dsimp [C]; ring]
    exact mul_le_mul_of_nonneg_left htel_step hC_nonneg
  have hsum_tel :
      ∑ k ∈ Finset.Ico (a - 1) b, (Real.exp (-F k) - Real.exp (-F (k + 1))) ≤ 1 := by
    have h := Finset.sum_Ico_sub (fun m ↦ -Real.exp (-F m)) (by omega : a - 1 ≤ b)
    rw [show (∑ k ∈ Finset.Ico (a - 1) b, (-Real.exp (-F (k + 1)) - -Real.exp (-F k))) =
        ∑ k ∈ Finset.Ico (a - 1) b, (Real.exp (-F k) - Real.exp (-F (k + 1))) from
      Finset.sum_congr rfl fun k _ ↦ by ring, hF_a1, neg_zero, Real.exp_zero] at h
    linarith [Real.exp_pos (-F b)]
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [← Finset.mul_sum]
  exact (mul_le_mul_of_nonneg_left hsum_tel hC_nonneg).trans_eq (by simp [C, F])

end TechLemma1

/-! ### Lemma 5 (`lemma:tech2`) and Series Bound for Term `I_4` -/

section TechLemma2

private lemma sum_inv_succ_le_one_add_log {K : ℕ} (hK : 1 ≤ K) :
    ∑ k ∈ Finset.range K, ((k + 1 : ℝ)⁻¹) ≤ 1 + Real.log K := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hK
  rw [Finset.sum_range_eq_add_Ico _ (Nat.succ_pos m)]
  have hstep : ∀ k ∈ Finset.Ico 1 (m + 1),
      ((k + 1 : ℝ)⁻¹) ≤ Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ) := fun k hk ↦ by
    have hk_pos : (0 : ℝ) < k := by exact_mod_cast (Finset.mem_Ico.mp hk).1
    have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by linarith
    have hlog := Real.log_le_sub_one_of_pos (div_pos hk_pos hk1_pos)
    rw [Real.log_div hk_pos.ne' hk1_pos.ne',
      show (k : ℝ) / ((k : ℝ) + 1) - 1 = -((k + 1 : ℝ)⁻¹) by field_simp; ring] at hlog
    rw [Nat.cast_add, Nat.cast_one]; linarith
  have hsum_le : ∑ k ∈ Finset.Ico 1 (m + 1), ((k + 1 : ℝ)⁻¹) ≤ Real.log ((m + 1 : ℕ) : ℝ) :=
    (Finset.sum_le_sum hstep).trans_eq (by
      simpa using Finset.sum_Ico_sub (fun k : ℕ ↦ Real.log (k : ℝ)) (by omega : 1 ≤ m + 1))
  norm_num at hsum_le ⊢; linarith

private lemma tech2_inner_sum_le (k : ℕ) :
    let β (n : ℕ) : ℝ := 1 - ((n + 1 : ℝ) ^ (-(1 / 2 : ℝ)))
    ∑ τ ∈ Finset.range (k + 1),
      (1 - β τ) ^ 2 * (∏ κ ∈ Finset.Icc (τ + 1) k, (β κ) ^ 2) ≤
      2 / Real.sqrt (k + 1) := by
  intro β
  induction k with
  | zero => simp [β]
  | succ k ih =>
    rw [Finset.sum_range_succ, show Finset.Icc (k + 1 + 1) (k + 1) = ∅ by simp,
      Finset.prod_empty, mul_one]
    have hsplit :
        (∑ x ∈ Finset.range (k + 1), (1 - β x) ^ 2 * ∏ κ ∈ Finset.Icc (x + 1) (k + 1), β κ ^ 2) =
        (∑ x ∈ Finset.range (k + 1), (1 - β x) ^ 2 * ∏ κ ∈ Finset.Icc (x + 1) k, β κ ^ 2) *
          β (k + 1) ^ 2 := by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun x hx ↦ ?_
      rw [Finset.prod_Icc_succ_top (by have := Finset.mem_range.mp hx; omega), mul_assoc]
    rw [hsplit]
    set u : ℝ := Real.sqrt ((k : ℝ) + 1)
    set v : ℝ := Real.sqrt (((k + 1 : ℕ) : ℝ) + 1)
    have hu_pos : 0 < u := Real.sqrt_pos.mpr (by positivity)
    have hv_pos : 0 < v := Real.sqrt_pos.mpr (by positivity)
    have hu_sq : u ^ 2 = (k : ℝ) + 1 := Real.sq_sqrt (by positivity)
    have hv_sq : v ^ 2 = (k : ℝ) + 2 := by
      rw [show (k : ℝ) + 2 = ((k + 1 : ℕ) : ℝ) + 1 by push_cast; ring]
      exact Real.sq_sqrt (by positivity)
    have hβ_eq : β (k + 1) = (v - 1) / v := by
      dsimp [β, v]; rw [Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow]; field_simp
    have h1β_eq : (1 - β (k + 1)) ^ 2 = 1 / v ^ 2 := by rw [hβ_eq]; field_simp; ring
    have hv_ge_one : 1 ≤ v := by nlinarith [hv_sq, hv_pos]
    have hpoly : 2 * (v - 1) ^ 2 ≤ u * (2 * v - 1) := by
      have hid : (u * (2 * v - 1)) ^ 2 - (2 * (v - 1) ^ 2) ^ 2 =
          (v - 1) * (3 * (2 * v - 5 / 4) ^ 2 + 5 / 16) +
            (u ^ 2 + 1 - v ^ 2) * (2 * v - 1) ^ 2 := by ring
      rw [show u ^ 2 + 1 - v ^ 2 = 0 by linarith, zero_mul, add_zero] at hid
      have hpos : 0 ≤ (v - 1) * (3 * (2 * v - 5 / 4) ^ 2 + 5 / 16) :=
        mul_nonneg (by linarith) (by positivity)
      nlinarith [sq_nonneg (v - 1), mul_nonneg hu_pos.le (show 0 ≤ 2 * v - 1 by linarith)]
    rw [h1β_eq, hβ_eq, div_pow]
    refine (add_le_add (mul_le_mul_of_nonneg_right ih (div_nonneg (sq_nonneg _) (sq_nonneg _)))
      le_rfl).trans ?_
    rw [show (2 / u) * ((v - 1) ^ 2 / v ^ 2) + 1 / v ^ 2 =
        (2 * (v - 1) ^ 2 + u) / (u * v ^ 2) by field_simp,
      show 2 / v = (2 * u * v) / (u * v ^ 2) by field_simp]
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)

/-- **Lemma 5(i) (`lemma:tech2`, `arXiv:2505.13416v1`, lines 555–558)**:
for `0 < t`, `1 ≤ K`, `β_k = 1 - (k + 1)^{-1/2}`, and `t_k = t (k + 1)^{-3/4}`,
`∑_{k=0}^{K-1} t_k √(∑_{τ=0}^k (1 - β_τ)^2 ∏_{κ=τ+1}^k β_κ^2) ≤ t (7/2 + √(2 e^2) log K)`. -/
theorem tech2_part1 {t : ℝ} (ht : 0 < t) {K : ℕ} (hK : 1 ≤ K) :
    let β (k : ℕ) : ℝ := 1 - ((k + 1 : ℝ) ^ (-(1 / 2 : ℝ)))
    let tk (k : ℕ) : ℝ := t * ((k + 1 : ℝ) ^ (-(3 / 4 : ℝ)))
    ∑ k ∈ Finset.range K,
      tk k * Real.sqrt
        (∑ τ ∈ Finset.range (k + 1),
          (1 - β τ) ^ 2 * (∏ κ ∈ Finset.Icc (τ + 1) k, (β κ) ^ 2)) ≤
      t * (7 / 2 + Real.sqrt (2 * Real.exp 1 ^ 2) * Real.log K) := by
  intro β tk
  let S (k : ℕ) : ℝ :=
    ∑ τ ∈ Finset.range (k + 1), (1 - β τ) ^ 2 * (∏ κ ∈ Finset.Icc (τ + 1) k, (β κ) ^ 2)
  have hterm : ∀ k ∈ Finset.range K,
      tk k * Real.sqrt (S k) ≤ (t * Real.sqrt 2) * ((k + 1 : ℝ)⁻¹) := fun k _ ↦ by
    have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hsqrt_le : Real.sqrt (S k) ≤ Real.sqrt 2 * ((k + 1 : ℝ) ^ (-(1 / 4 : ℝ))) := by
      refine (Real.sqrt_le_sqrt (tech2_inner_sum_le k)).trans_eq ?_
      rw [div_eq_mul_inv, show (Real.sqrt (k + 1))⁻¹ = ((k + 1 : ℝ) ^ (-(1 / 2 : ℝ))) by
        rw [Real.rpow_neg hk1.le, ← Real.sqrt_eq_rpow], Real.sqrt_mul zero_le_two,
        Real.sqrt_eq_rpow ((k + 1 : ℝ) ^ (-(1 / 2 : ℝ))), ← Real.rpow_mul hk1.le]
      norm_num
    refine (mul_le_mul_of_nonneg_left hsqrt_le
      (mul_nonneg ht.le (Real.rpow_nonneg hk1.le _))).trans_eq ?_
    have hexp : ((k + 1 : ℝ) ^ (-(3 / 4 : ℝ))) * ((k + 1 : ℝ) ^ (-(1 / 4 : ℝ))) =
        (k + 1 : ℝ)⁻¹ := by rw [← Real.rpow_add hk1]; norm_num [Real.rpow_neg_one]
    change (t * ((k + 1 : ℝ) ^ (-(3 / 4 : ℝ)))) * _ = _
    linear_combination t * Real.sqrt 2 * hexp
  have hsum_le : ∑ k ∈ Finset.range K, tk k * Real.sqrt (S k) ≤
      t * (Real.sqrt 2 * (1 + Real.log K)) := by
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [← Finset.mul_sum, mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (sum_inv_succ_le_one_add_log hK) (by positivity)) ht.le
  have hsqrt2_le : Real.sqrt 2 ≤ 7 / 2 := by rw [Real.sqrt_le_iff]; norm_num
  have hsqrt2e : Real.sqrt 2 ≤ Real.sqrt (2 * Real.exp 1 ^ 2) :=
    Real.sqrt_le_sqrt (by nlinarith [Real.one_le_exp zero_le_one])
  have hlog_nonneg : 0 ≤ Real.log K := Real.log_nonneg (by exact_mod_cast hK)
  exact hsum_le.trans (mul_le_mul_of_nonneg_left (by nlinarith) ht.le)

/-- **Lemma 5(ii) (`lemma:tech2`, `arXiv:2505.13416v1`, lines 555–560)**:
for `0 < t`, `1 ≤ K`, `β_k = 1 - (k + 1)^{-1/2}`, and `t_k = t (k + 1)^{-3/4}`,
`∑_{k=0}^{K-1} t_k ∑_{τ=1}^k t_τ ∏_{κ=τ}^k β_κ ≤ 7 t^2 (3 + log K)`. -/
theorem tech2_part2 {t : ℝ} (ht : 0 < t) {K : ℕ} (hK : 1 ≤ K) :
    let β (k : ℕ) : ℝ := 1 - ((k + 1 : ℝ) ^ (-(1 / 2 : ℝ)))
    let tk (k : ℕ) : ℝ := t * ((k + 1 : ℝ) ^ (-(3 / 4 : ℝ)))
    ∑ k ∈ Finset.range K,
      tk k * (∑ τ ∈ Finset.Icc 1 k, tk τ * (∏ κ ∈ Finset.Icc τ k, β κ)) ≤
      7 * t ^ 2 * (3 + Real.log K) := by
  intro β tk
  have hswap :
      (∑ k ∈ Finset.range K, tk k * (∑ τ ∈ Finset.Icc 1 k, tk τ * (∏ κ ∈ Finset.Icc τ k, β κ))) =
      ∑ τ ∈ Finset.Ico 1 K, tk τ * (∑ k ∈ Finset.Ico τ K, tk k * (∏ κ ∈ Finset.Icc τ k, β κ)) := by
    have hlhs :
        (∑ k ∈ Finset.range K, tk k * ∑ τ ∈ Finset.Icc 1 k, tk τ * ∏ κ ∈ Finset.Icc τ k, β κ) =
        ∑ k ∈ Finset.range K, ∑ τ ∈ Finset.range K,
          if 1 ≤ τ ∧ τ ≤ k then tk k * (tk τ * ∏ κ ∈ Finset.Icc τ k, β κ) else 0 :=
      Finset.sum_congr rfl fun k hk ↦ by
        rw [Finset.mul_sum, ← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun _ _ ↦ rfl
        ext τ; simp only [Finset.mem_Icc, Finset.mem_filter, Finset.mem_range]
        have := Finset.mem_range.mp hk; omega
    have hrhs :
        (∑ τ ∈ Finset.Ico 1 K, tk τ * ∑ k ∈ Finset.Ico τ K, tk k * ∏ κ ∈ Finset.Icc τ k, β κ) =
        ∑ τ ∈ Finset.range K, ∑ k ∈ Finset.range K,
          if 1 ≤ τ ∧ τ ≤ k then tk k * (tk τ * ∏ κ ∈ Finset.Icc τ k, β κ) else 0 := by
      rw [show Finset.Ico 1 K = (Finset.range K).filter (fun τ ↦ 1 ≤ τ) by
        ext τ; simp only [Finset.mem_Ico, Finset.mem_filter, Finset.mem_range]; omega,
        Finset.sum_filter]
      refine Finset.sum_congr rfl fun τ _ ↦ ?_
      by_cases h1 : 1 ≤ τ
      · simp only [h1, ↓reduceIte, true_and, Finset.mul_sum, ← Finset.sum_filter]
        rw [show Finset.Ico τ K = (Finset.range K).filter (fun k ↦ τ ≤ k) by
          ext k; simp only [Finset.mem_Ico, Finset.mem_filter, Finset.mem_range]; omega]
        exact Finset.sum_congr rfl fun k _ ↦ by ring
      · simp [h1]
    rw [hlhs, hrhs, Finset.sum_comm]
  rw [hswap]
  have hτ_bound : ∀ τ ∈ Finset.Ico 1 K,
      tk τ * (∑ k ∈ Finset.Ico τ K, tk k * (∏ κ ∈ Finset.Icc τ k, β κ)) ≤
        7 * t ^ 2 * ((τ : ℝ)⁻¹) := fun τ hτ ↦ by
    have hτ1 : 1 ≤ τ := (Finset.mem_Ico.mp hτ).1
    have hτK : τ < K := (Finset.mem_Ico.mp hτ).2
    have hτ_pos : (0 : ℝ) < τ := by exact_mod_cast hτ1
    have hinner : ∑ k ∈ Finset.Ico τ K, tk k * (∏ κ ∈ Finset.Icc τ k, β κ) ≤
        t * ((τ : ℝ) ^ (-(1 / 4 : ℝ))) *
          Real.exp (2 * (Real.sqrt ((τ : ℝ) + 1) - Real.sqrt (τ : ℝ))) := by
      rw [show (∑ k ∈ Finset.Ico τ K, tk k * (∏ κ ∈ Finset.Icc τ k, β κ)) =
          t * ∑ k ∈ Finset.Ico ((τ + 1) - 1) K, ((1 + k : ℝ) ^ (-(3 / 4 : ℝ))) *
            (∏ κ ∈ Finset.Icc ((τ + 1) - 1) k, (1 - ((κ + 1 : ℝ) ^ (-(1 / 2 : ℝ))))) by
        rw [Finset.mul_sum, Nat.add_sub_cancel]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        dsimp [tk, β]; rw [add_comm (1 : ℝ) (k : ℝ), mul_assoc]]
      have hlem4 := sum_rpow_neg_mul_prod_one_sub_le (q := 1 / 2) (p := 3 / 4)
        (by norm_num) (by norm_num) (by norm_num) (a := τ + 1) (b := K) (by omega) (by omega)
      rw [Nat.cast_add, Nat.cast_one, add_sub_cancel_right,
        show (1 / 2 : ℝ) - 3 / 4 = -(1 / 4 : ℝ) by norm_num,
        show 1 - (1 / 2 : ℝ) = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow,
        show (Real.sqrt ((τ : ℝ) + 1) - Real.sqrt (τ : ℝ)) / (1 / 2) =
          2 * (Real.sqrt ((τ : ℝ) + 1) - Real.sqrt (τ : ℝ)) by ring] at hlem4
      linarith [mul_le_mul_of_nonneg_left hlem4 ht.le]
    have hexp_le : Real.exp (2 * (Real.sqrt ((τ : ℝ) + 1) - Real.sqrt (τ : ℝ))) ≤ 7 := by
      have h1_sqrt : 1 ≤ Real.sqrt (τ : ℝ) := Real.one_le_sqrt.mpr (by exact_mod_cast hτ1)
      have hle : Real.sqrt ((τ : ℝ) + 1) ≤ Real.sqrt (τ : ℝ) + 1 / 2 :=
        Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith [Real.sq_sqrt hτ_pos.le]⟩
      exact (Real.exp_le_exp.mpr (by linarith :
        2 * (Real.sqrt ((τ : ℝ) + 1) - Real.sqrt (τ : ℝ)) ≤ 1)).trans
        (by linarith [Real.exp_one_lt_d9])
    have hrpow_le : (((τ : ℝ) + 1) ^ (-(3 / 4 : ℝ))) * ((τ : ℝ) ^ (-(1 / 4 : ℝ))) ≤
        (τ : ℝ)⁻¹ := by
      have hmono : ((τ : ℝ) + 1) ^ (-(3 / 4 : ℝ)) ≤ (τ : ℝ) ^ (-(3 / 4 : ℝ)) := by
        rw [Real.rpow_neg (by positivity), Real.rpow_neg hτ_pos.le]
        exact inv_anti₀ (Real.rpow_pos_of_pos hτ_pos _)
          (Real.rpow_le_rpow hτ_pos.le (by linarith) (by norm_num))
      refine (mul_le_mul_of_nonneg_right hmono (Real.rpow_nonneg hτ_pos.le _)).trans_eq ?_
      rw [← Real.rpow_add hτ_pos]; norm_num [Real.rpow_neg_one]
    refine (mul_le_mul_of_nonneg_left (hinner.trans (mul_le_mul_of_nonneg_left hexp_le
      (mul_nonneg ht.le (Real.rpow_nonneg hτ_pos.le _))))
      (mul_nonneg ht.le (Real.rpow_nonneg (by positivity) _))).trans ?_
    rw [show tk τ * (t * ((τ : ℝ) ^ (-(1 / 4 : ℝ))) * 7) =
        7 * t ^ 2 * ((((τ : ℝ) + 1) ^ (-(3 / 4 : ℝ))) * ((τ : ℝ) ^ (-(1 / 4 : ℝ)))) by
      dsimp [tk]; ring]
    exact mul_le_mul_of_nonneg_left hrpow_le (by positivity)
  have hharm : ∑ τ ∈ Finset.Ico 1 K, ((τ : ℝ)⁻¹) ≤ 3 + Real.log K := by
    rw [Finset.sum_Ico_eq_sum_range, show (∑ x ∈ Finset.range (K - 1), (((1 + x : ℕ) : ℝ)⁻¹)) =
        ∑ x ∈ Finset.range (K - 1), ((x + 1 : ℝ)⁻¹) from
      Finset.sum_congr rfl fun x _ ↦ by push_cast; rw [add_comm]]
    have hsub : ∑ x ∈ Finset.range (K - 1), ((x + 1 : ℝ)⁻¹) ≤
        ∑ k ∈ Finset.range K, ((k + 1 : ℝ)⁻¹) :=
      Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.range_mono (Nat.sub_le K 1)) (fun _ _ _ ↦ by positivity)
    linarith [sum_inv_succ_le_one_add_log hK]
  refine (Finset.sum_le_sum hτ_bound).trans ?_
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left hharm (by positivity)

/-- Partial-sum bound `∑_{k=0}^{K-1} (1 + k)^{-3/2} ≤ 3` for all `K : ℕ`
(`arXiv:2505.13416v1`, proof of Theorem 8, term `I_4`, line 1244). -/
theorem sum_rpow_neg_three_halves_le_three (K : ℕ) :
    ∑ k ∈ Finset.range K, ((1 + k : ℝ) ^ (-(3 / 2 : ℝ))) ≤ 3 := by
  rcases K with _ | m
  · norm_num
  · rw [Finset.sum_range_eq_add_Ico _ (Nat.succ_pos m)]
    have hstep : ∀ k ∈ Finset.Ico 1 (m + 1), ((1 + k : ℝ) ^ (-(3 / 2 : ℝ))) ≤
        2 * ((Real.sqrt (k : ℝ))⁻¹ - (Real.sqrt ((k + 1 : ℕ) : ℝ))⁻¹) := fun k hk ↦ by
      set u : ℝ := Real.sqrt (k : ℝ)
      set v : ℝ := Real.sqrt ((k + 1 : ℕ) : ℝ)
      have hu_pos : 0 < u := Real.sqrt_pos.mpr (by exact_mod_cast (Finset.mem_Ico.mp hk).1)
      have hv_pos : 0 < v := Real.sqrt_pos.mpr (by positivity)
      have hu_sq : u ^ 2 = (k : ℝ) := Real.sq_sqrt (by positivity)
      have hv_sq : v ^ 2 = (k : ℝ) + 1 := by
        rw [show (k : ℝ) + 1 = ((k + 1 : ℕ) : ℝ) by push_cast; ring]
        exact Real.sq_sqrt (by positivity)
      have huv : u ≤ v := Real.sqrt_le_sqrt (by push_cast; linarith)
      have hrpow : ((1 + k : ℝ) ^ (-(3 / 2 : ℝ))) = (v ^ 3)⁻¹ := by
        rw [show (1 + k : ℝ) = v ^ 2 by linarith, ← Real.rpow_natCast v 2,
          ← Real.rpow_mul hv_pos.le]
        norm_num [Real.rpow_neg hv_pos.le]
      rw [hrpow, show 2 * (u⁻¹ - v⁻¹) = 2 / (u * v * (v + u)) by field_simp; nlinarith,
        inv_eq_one_div, div_le_div_iff₀ (pow_pos hv_pos 3) (by positivity)]
      nlinarith [mul_nonneg hu_pos.le hv_pos.le, sq_nonneg v]
    have htel := Finset.sum_Ico_sub (fun k : ℕ ↦ -2 * (Real.sqrt (k : ℝ))⁻¹) (by omega : 1 ≤ m + 1)
    rw [show (∑ k ∈ Finset.Ico 1 (m + 1),
          (-2 * (Real.sqrt ((k + 1 : ℕ) : ℝ))⁻¹ - -2 * (Real.sqrt (k : ℝ))⁻¹)) =
        ∑ k ∈ Finset.Ico 1 (m + 1),
          2 * ((Real.sqrt (k : ℝ))⁻¹ - (Real.sqrt ((k + 1 : ℕ) : ℝ))⁻¹) from
      Finset.sum_congr rfl fun k _ ↦ by ring, Nat.cast_one, Real.sqrt_one, inv_one] at htel
    have hsum_le := Finset.sum_le_sum hstep
    have hinv_nonneg : 0 ≤ (Real.sqrt ((m + 1 : ℕ) : ℝ))⁻¹ := by positivity
    have h0 : ((1 + (0 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ))) = 1 := by norm_num
    linarith

end TechLemma2

end Papers.arxiv_2505_13416
