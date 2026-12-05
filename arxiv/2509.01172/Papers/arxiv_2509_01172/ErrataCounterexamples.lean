module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qiang Li, Michal Yemini, and
   Hoi-To Wai, "Asynchronous and Stochastic Distributed Resource Allocation",
   arXiv:2509.01172 (v1), https://arxiv.org/abs/2509.01172. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import Papers.arxiv_2509_01172.Convergence

/-!
# Compiling Counterexamples for Source Statement Discrepancies

This module constructs concrete counterexamples on canonical carriers satisfying the standing
assumptions of `arXiv:2509.01172v1` (`main_cdc.tex`), demonstrating why the repaired statements in
`GradientMap.lean`, `DescentTerms.lean`, `OneStepDescent.lean`, `WindowBound.lean`, and
`Convergence.lean` are required.

## Main declarations

* `lemma1_lip_missing_sqrt_m_counterexample`: counterexample to the unscaled Lemma 1 Lipschitz
  constant `L = √((L_max + M + D L_g)^2 + (M + υ)^2)` (`\label{lem:grd_map}`, l. 552) when
  `m = 25`, showing `√m` on `M` is necessary.
* `lemma1_lip_missing_dual_bound_counterexample`: counterexample to Lemma 1 (`\label{lem:grd_map}`,
  l. 552) when `0 ∉ Λ` (`Λ = [100, 101]`), showing a dual norm bound `‖λ‖ ≤ D_Λ` is necessary.
* `lemma2_c2_missing_m_counterexample`: counterexample to the dual one-step bound in Lemma 2
  (`\label{lem:one_step_des}`, ll. 622–624, 629) with `𝒞₂ = 2 D² (M² + 2 υ²)` when `m = 25`.
* `lemma2_missing_factor_two_counterexample`: counterexample to Lemma 2 and `(10)`
  (`\label{eq:w_des}`, ll. 622–624, 642) even for `m = 1`, showing the factor `2` on the inner
  product is necessary.
* `lemma3_reversed_inequality_counterexample`: counterexample to the printed `≥` inequality in
  Lemma 3 (`\label{lem:sumA}`, ll. 672, 678) at the saddle point `(θ⋆, λ⋆)` for every `b : ℝ`.
* `lemma4_product_limits_counterexample`: counterexample to the printed product limits
  `∏ l ∈ Icc 1 (j - 1), (1 - γ l * a)` in Lemma 4 (`\label{lem:aux}`, l. 775), showing the
  suffix product `∏ l ∈ Icc (j + 1) k, (1 - γ l * a)` is necessary.
* `theorem1_unroll_neg_factor_counterexample`: counterexample to abstract scalar unrolling of
  `(12)` (`main_cdc.tex` ll. 695–712) when `1 / a < γ_win 1 < 2 / a` without the iterate bound
  `a² E_max ≤ C` established in `window_unroll_bound_two`.
* `section4_dual_optimum_outside_lambda`: verification that the reported Section IV optimal dual
  multiplier `λ⋆ = 11.62` (`l. 746`) lies outside the stated dual constraint set `Λ = [0, 10]`
  (`l. 743`).

## Source correspondence

* `\label{lem:grd_map}` (`main_cdc.tex` l. 552): `lemma1_lip_missing_sqrt_m_counterexample`,
  `lemma1_lip_missing_dual_bound_counterexample`.
* `\label{lem:one_step_des}`, `\label{eq:w_des}` (`main_cdc.tex` ll. 616–630, 642):
  `lemma2_c2_missing_m_counterexample`, `lemma2_missing_factor_two_counterexample`.
* `\label{lem:sumA}` (`main_cdc.tex` ll. 672, 678): `lemma3_reversed_inequality_counterexample`.
* `\label{lem:aux}` (`main_cdc.tex` l. 775): `lemma4_product_limits_counterexample`.
* `\label{thm:asyn-spd}` (`main_cdc.tex` ll. 695–712): `theorem1_unroll_neg_factor_counterexample`.
* `\label{sec:simu}` (`main_cdc.tex` ll. 743, 746): `section4_dual_optimum_outside_lambda`.
-/

@[expose] public section

open MeasureTheory Filter Finset
open scoped InnerProductSpace BigOperators

namespace Papers.arxiv_2509_01172

open Optimization

/-! ### Shared 1D Quadratic/Linear Instance Verification Helpers -/

section SharedHelpers

private lemma unitQuad_isSmoothStronglyConvex
    (C : Fin 1 → Set (EuclideanSpace ℝ (Fin 1))) :
    IsSmoothStronglyConvexLocalObj C
      (fun _ x ↦ (1 / 2 : ℝ) * (x 0) ^ 2)
      (fun _ x ↦ x) (fun _ ↦ 1) (fun _ ↦ 1) := fun i ↦ by
  fin_cases i
  refine ⟨by norm_num, by norm_num, ?_, ?_, ?_⟩
  · intro x _
    rw [hasGradientAt_iff_hasFDerivAt, hasFDerivAt_iff_tendsto]
    refine squeeze_zero (fun _ ↦ by positivity) (fun y ↦ ?_)
      (by simpa using (continuous_id.sub (continuous_const (y := x))).norm.tendsto x)
    have hdiff : (1 / 2 : ℝ) * (y 0) ^ 2 - (1 / 2 : ℝ) * (x 0) ^ 2 -
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 1)) x) (y - x) =
        (1 / 2 : ℝ) * ((y - x) 0) ^ 2 := by
      simp only [InnerProductSpace.toDual_apply_apply, PiLp.inner_apply, PiLp.sub_apply,
        Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, RCLike.inner_apply,
        conj_trivial]
      ring
    rw [hdiff, norm_mul, Real.norm_of_nonneg (by norm_num), Real.norm_eq_abs, abs_sq]
    have hle : (1 / 2 : ℝ) * ((y - x) 0) ^ 2 ≤ ‖y - x‖ ^ 2 := by
      have h1 : ((y - x) 0) ^ 2 ≤ ‖y - x‖ ^ 2 :=
        sq_le_sq.mpr (by rw [abs_norm, ← Real.norm_eq_abs]; exact PiLp.norm_apply_le (y - x) 0)
      linarith [sq_nonneg ((y - x) 0)]
    by_cases h0 : ‖y - x‖ = 0
    · simp [h0]
    · calc ‖y - x‖⁻¹ * ((1 / 2 : ℝ) * ((y - x) 0) ^ 2)
          ≤ ‖y - x‖⁻¹ * ‖y - x‖ ^ 2 :=
            mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr (norm_nonneg _))
        _ = ‖y - x‖ := by field_simp [h0]
  · intro _ _ _ _
    simp
  · intro x _ y _
    simp only [PiLp.inner_apply, PiLp.sub_apply, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton, RCLike.inner_apply, conj_trivial]
    rw [PiLp.norm_sq_eq_of_L2, Finset.univ_unique]
    simp only [Fin.default_eq_zero, Finset.sum_singleton, PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
    nlinarith

private lemma linearCons_isConvexSmooth (m : ℕ)
    (C : Fin 1 → Set (EuclideanSpace ℝ (Fin 1))) :
    IsConvexSmoothResourceCons C
      (fun (_ : Fin m) x ↦ x 0)
      (fun _ _ ↦ WithLp.toLp 2 fun _ ↦ 1)
      (fun _ ↦ 0) := fun j ↦ by
  refine ⟨le_rfl, ⟨convex_convexHull ℝ (⋃ i, C i), fun x _ y _ a b _ _ _ ↦ ?_⟩, ?_, ?_⟩
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    linarith
  · intro x _
    rw [hasGradientAt_iff_hasFDerivAt, hasFDerivAt_iff_tendsto]
    have hzero : (fun y : EuclideanSpace ℝ (Fin 1) ↦ ‖y - x‖⁻¹ * ‖y 0 - x 0 -
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 1))
          (WithLp.toLp 2 fun _ ↦ (1 : ℝ))) (y - x)‖) = 0 := by
      ext y
      have hdiff : y 0 - x 0 -
          (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 1))
            (WithLp.toLp 2 fun _ ↦ (1 : ℝ))) (y - x) = 0 := by
        simp only [InnerProductSpace.toDual_apply_apply, PiLp.inner_apply, PiLp.sub_apply,
          Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, RCLike.inner_apply,
          conj_trivial]
        ring
      simp only [hdiff, norm_zero, mul_zero, Pi.zero_apply]
    rw [hzero]
    exact tendsto_const_nhds
  · intro _ _ _ _
    simp

private lemma diracZero_isBoundedStocGradVar
    (θStar : PrimalVec 1 1) :
    IsBoundedStocGradVar (fun _ : Fin 1 ↦ Measure.dirac (0 : ℝ))
      (fun _ x _ ↦ x) (fun _ x ↦ x) θStar (fun _ ↦ 0) := fun i ↦ by
  fin_cases i
  refine ⟨le_rfl, fun x ↦ ⟨?_, ?_⟩⟩
  · exact integrable_dirac (by simp only [Real.eNorm_eq_ofReal_abs]; exact ENNReal.ofReal_lt_top)
  · rw [integral_dirac, sub_self, norm_zero]
    norm_num

private lemma zero_isSaddlePointOn_unitQuad {m : ℕ} (υ : ℝ) (hυ : 0 ≤ υ)
    {C : Fin 1 → Set (EuclideanSpace ℝ (Fin 1))} (hC_nn : ∀ θ ∈ productSet C, 0 ≤ (θ 0) 0)
    {Λ : Set (DualVec m)} (_hΛ_nn : ∀ lam ∈ Λ, ∀ j, 0 ≤ lam j) :
    IsSaddlePointOn (productSet C) Λ
      (regLagrangian υ (fun _ x ↦ (1 / 2 : ℝ) * (x 0) ^ 2) (fun _ x ↦ x 0))
      (0 : PrimalVec 1 1) (0 : DualVec m) := by
  intro θ hθ lam _hlam
  let zP : PrimalVec 1 1 := 0
  let zD : DualVec m := 0
  have hdual : regLagrangian υ (fun _ x ↦ (1 / 2 : ℝ) * (x 0) ^ 2) (fun _ x ↦ x 0) zP lam ≤ 0 := by
    have h0 : gVec (fun (_ : Fin m) (x : EuclideanSpace ℝ (Fin 1)) ↦ x 0) (avgPrimal zP) = 0 := by
      ext j; simp [zP, gVec_def, avgPrimal_def]
    rw [regLagrangian_def, h0, inner_zero_right]
    have hsum0 : (∑ i : Fin 1, (1 / 2 : ℝ) * ((zP i) 0) ^ 2) = 0 := by simp [zP]
    rw [hsum0, add_zero, zero_sub, Right.neg_nonpos_iff]
    positivity
  have hprim : 0 ≤ regLagrangian υ (fun _ x ↦ (1 / 2 : ℝ) * (x 0) ^ 2) (fun _ x ↦ x 0) θ zD := by
    rw [regLagrangian_def]
    have hin0 : ⟪zD, gVec (fun (_ : Fin m) (x : EuclideanSpace ℝ (Fin 1)) ↦ x 0)
        (avgPrimal θ)⟫_ℝ = 0 := by simp [zD]
    have hn0 : ‖zD‖ = 0 := by simp [zD]
    rw [hin0, hn0]
    have _hnn := hC_nn θ hθ
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero, sub_zero]
    positivity
  exact hdual.trans hprim

private lemma primalDiam_le_of_Icc {r D : ℝ} (hD : 0 ≤ D) (hr : r ≤ D)
    {θ θ' : PrimalVec 1 1}
    (hθ : θ ∈ productSet (fun _ : Fin 1 ↦ {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Set.Icc 0 r}))
    (hθ' : θ' ∈ productSet (fun _ : Fin 1 ↦ {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Set.Icc 0 r})) :
    ‖θ - θ'‖ ≤ D := by
  have hsq : ‖θ - θ'‖ ^ 2 ≤ D ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, Finset.univ_unique]
    simp only [Fin.default_eq_zero, Finset.sum_singleton]
    rw [PiLp.norm_sq_eq_of_L2, Finset.univ_unique]
    simp only [Fin.default_eq_zero, Finset.sum_singleton, PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
    have h1 : 0 ≤ (θ 0) 0 ∧ (θ 0) 0 ≤ r := hθ 0
    have h2 : 0 ≤ (θ' 0) 0 ∧ (θ' 0) 0 ≤ r := hθ' 0
    nlinarith
  exact le_of_sq_le_sq hsq hD

private lemma unitBox_isBoundedResourceAlloc {υ : ℝ} (hυ0 : 0 ≤ υ) (hυ1 : υ ≤ 1) :
    IsBoundedResourceAlloc
      (fun _ : Fin 1 ↦ {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Set.Icc 0 1})
      ({lam : DualVec 1 | lam 0 ∈ Set.Icc 0 1})
      (fun _ : Fin 1 ↦ Measure.dirac (0 : ℝ))
      (fun _ _ ↦ WithLp.toLp 2 fun _ ↦ 1)
      (fun _ x _ ↦ x)
      (fun _ x ↦ x 0)
      υ 1 2 := by
  refine ⟨by norm_num, by norm_num,
    fun _ hθ _ hθ' ↦ primalDiam_le_of_Icc (by norm_num) le_rfl hθ hθ', ?_, ?_, ?_⟩
  · intro lam hlam lam' hlam'
    have hsq : ‖lam - lam'‖ ^ 2 ≤ 1 ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, Finset.univ_unique]
      simp only [Fin.default_eq_zero, Finset.sum_singleton, PiLp.sub_apply, Real.norm_eq_abs,
        sq_abs]
      have h1 : 0 ≤ lam 0 ∧ lam 0 ≤ 1 := hlam
      have h2 : 0 ≤ lam' 0 ∧ lam' 0 ≤ 1 := hlam'
      nlinarith
    exact le_of_sq_le_sq hsq (by norm_num)
  · intro _ _ _
    rw [PiLp.norm_eq_of_L2, Finset.univ_unique]; simp
  · intro θ hθ lam hlam _ _
    have hx0 : 0 ≤ (θ 0) 0 ∧ (θ 0) 0 ≤ 1 := hθ 0
    have hlam0 : 0 ≤ lam 0 ∧ lam 0 ≤ 1 := hlam
    refine ⟨fun i ↦ ?_, ?_⟩
    · fin_cases i
      rw [PiLp.norm_eq_of_L2, Finset.univ_unique]
      simp only [Fin.default_eq_zero, Fin.zero_eta, Finset.sum_singleton, PiLp.add_apply,
        PiLp.smul_apply, jacMul_def, Finset.univ_unique, smul_eq_mul, mul_one,
        Nat.cast_one, inv_one, one_mul, Real.norm_eq_abs, Real.sqrt_sq_eq_abs, abs_abs]
      rw [abs_le]; constructor <;> linarith
    · rw [gVec_def, PiLp.norm_eq_of_L2, Finset.univ_unique]
      simp only [Fin.default_eq_zero, Finset.sum_singleton, PiLp.sub_apply, PiLp.smul_apply,
        smul_eq_mul, avgPrimal_def, Finset.univ_unique, Nat.cast_one, inv_one, one_mul,
        Real.norm_eq_abs, Real.sqrt_sq_eq_abs, abs_abs]
      rw [abs_le]; constructor <;> nlinarith

end SharedHelpers

/-! ### Errata 1 & 2: Missing $\sqrt{m}$ and $D_\Lambda$ in Lemma 1 (`\label{lem:grd_map}`) -/

section Lemma1Counterexamples

/-- **Counterexample to unscaled Lemma 1 (`\label{lem:grd_map}`, l. 552)**:
with `n = 1, d = 1, m = 25`, `C₀ = [0, 1/10]`, `Λ = [0, 1/50]^25`, `f₀(x) = (1/2) x²`,
`gⱼ(x) = x`, `υ = 1`, `D = 1`, `M = 1`, all standing assumptions A1–A3 hold and `0 ∈ Λ`, yet
`‖Φ(w) - Φ(w')‖ > √((L_max + M + D * L_g)^2 + (M + υ)^2) * ‖w - w'‖` at `w = (1/10, 0)` and
`w' = (0, 0)`. -/
theorem lemma1_lip_missing_sqrt_m_counterexample :
    let n := 1
    let d := 1
    let m := 25
    let υ : ℝ := 1
    let D : ℝ := 1
    let M : ℝ := 1
    let C : Fin n → Set (EuclideanSpace ℝ (Fin d)) :=
      fun _ ↦ {x | x 0 ∈ Set.Icc 0 (10 : ℝ)⁻¹}
    let Λ : Set (DualVec m) := {lam | ∀ j, lam j ∈ Set.Icc 0 (50 : ℝ)⁻¹}
    let 𝒟 : ∀ _i : Fin n, Measure ℝ := fun _ ↦ Measure.dirac 0
    let f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ := fun _ x ↦ (1 / 2 : ℝ) * (x 0) ^ 2
    let gradf : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun _ x ↦ x
    let gradℓ : ∀ _i : Fin n, EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d) :=
      fun _ x _ ↦ x
    let g : Fin m → EuclideanSpace ℝ (Fin d) → ℝ := fun _ x ↦ x 0
    let gradg : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun _ _ ↦
      WithLp.toLp 2 fun _ ↦ 1
    let L_f : Fin n → ℝ := fun _ ↦ 1
    let μ_f : Fin n → ℝ := fun _ ↦ 1
    let L_g : Fin m → ℝ := fun _ ↦ 0
    let L_paper : ℝ := Real.sqrt
      ((maxSmooth L_f + M + D * consSmoothNorm L_g) ^ 2 + (M + υ) ^ 2)
    let w : PrimalDualVec n d m :=
      WithLp.toLp 2 (WithLp.toLp 2 fun _ ↦ WithLp.toLp 2 fun _ ↦ (10 : ℝ)⁻¹, 0)
    let w' : PrimalDualVec n d m := 0
    IsBoundedResourceAlloc C Λ 𝒟 gradg gradℓ g υ D M ∧
    IsSmoothStronglyConvexLocalObj C f gradf L_f μ_f ∧
    IsConvexSmoothResourceCons C g gradg L_g ∧
    w ∈ primalDualSet C Λ ∧
    w' ∈ primalDualSet C Λ ∧
    L_paper * ‖w - w'‖ <
      ‖primalDualGradMap υ gradf gradg g w - primalDualGradMap υ gradf gradg g w'‖ := by
  dsimp only
  set n := 1
  set d := 1
  set m := 25
  set υ : ℝ := 1
  set D : ℝ := 1
  set M : ℝ := 1
  set C : Fin n → Set (EuclideanSpace ℝ (Fin d)) := fun _ ↦ {x | x 0 ∈ Set.Icc 0 (10 : ℝ)⁻¹}
  set Λ : Set (DualVec m) := {lam | ∀ j, lam j ∈ Set.Icc 0 (50 : ℝ)⁻¹}
  set 𝒟 : ∀ _i : Fin n, Measure ℝ := fun _ ↦ Measure.dirac 0
  set f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ := fun _ x ↦ (1 / 2 : ℝ) * (x 0) ^ 2
  set gradf : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun _ x ↦ x
  set gradℓ : ∀ _i : Fin n, EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d) :=
    fun _ x _ ↦ x
  set g : Fin m → EuclideanSpace ℝ (Fin d) → ℝ := fun _ x ↦ x 0
  set gradg : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun _ _ ↦
    WithLp.toLp 2 fun _ ↦ 1
  set L_f : Fin n → ℝ := fun _ ↦ 1
  set μ_f : Fin n → ℝ := fun _ ↦ 1
  set L_g : Fin m → ℝ := fun _ ↦ 0
  have hA1 : IsBoundedResourceAlloc C Λ 𝒟 gradg gradℓ g υ D M := by
    refine ⟨by norm_num, by norm_num,
      fun _ hθ _ hθ' ↦ primalDiam_le_of_Icc (by norm_num) (by norm_num) hθ hθ', ?_, ?_, ?_⟩
    · intro lam hlam lam' hlam'
      have hsq : ‖lam - lam'‖ ^ 2 ≤ 1 ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2]
        simp only [PiLp.sub_apply]
        have hsum : ∑ j : Fin m, ‖lam j - lam' j‖ ^ 2 ≤ 25 * ((50 : ℝ)⁻¹) ^ 2 := by
          calc ∑ j : Fin m, ‖lam j - lam' j‖ ^ 2
              ≤ ∑ _j : Fin m, ((50 : ℝ)⁻¹) ^ 2 := Finset.sum_le_sum fun j _ ↦ by
                simp only [Real.norm_eq_abs, sq_abs]
                have h1 : 0 ≤ lam j ∧ lam j ≤ (50 : ℝ)⁻¹ := hlam j
                have h2 : 0 ≤ lam' j ∧ lam' j ≤ (50 : ℝ)⁻¹ := hlam' j
                nlinarith
            _ = 25 * ((50 : ℝ)⁻¹) ^ 2 := by simp [m]
        linarith
      exact le_of_sq_le_sq hsq (by norm_num)
    · intro _ _ _
      rw [PiLp.norm_eq_of_L2, Finset.univ_unique]
      simp [gradg, M]
    · intro θ hθ lam hlam _ _
      refine ⟨fun i ↦ ?_, ?_⟩
      · fin_cases i
        rw [PiLp.norm_eq_of_L2, Finset.univ_unique]
        simp only [Fin.default_eq_zero, Fin.zero_eta, Finset.sum_singleton, PiLp.add_apply,
          PiLp.smul_apply, jacMul_def, WithLp.ofLp_sum, Finset.sum_apply, gradℓ, gradg,
          smul_eq_mul, mul_one, Real.norm_eq_abs, Real.sqrt_sq_eq_abs, abs_abs, n, Nat.cast_one,
          inv_one, one_mul]
        have hx0 : 0 ≤ (θ 0) 0 ∧ (θ 0) 0 ≤ (10 : ℝ)⁻¹ := hθ 0
        have hsum1 : 0 ≤ ∑ j : Fin m, lam j := Finset.sum_nonneg fun j _ ↦ (hlam j).1
        have hsum2 : ∑ j : Fin m, lam j ≤ 25 * (50 : ℝ)⁻¹ := by
          calc ∑ j : Fin m, lam j ≤ ∑ _j : Fin m, (50 : ℝ)⁻¹ :=
                Finset.sum_le_sum fun j _ ↦ (hlam j).2
            _ = 25 * (50 : ℝ)⁻¹ := by simp [m]
        rw [abs_le]
        constructor <;> linarith
      · have hsq : ‖gVec g (avgPrimal θ) - υ • lam‖ ^ 2 ≤ 1 ^ 2 := by
          rw [PiLp.norm_sq_eq_of_L2]
          have hx0 : 0 ≤ (θ 0) 0 ∧ (θ 0) 0 ≤ (10 : ℝ)⁻¹ := hθ 0
          have havg : 0 ≤ (avgPrimal θ) 0 ∧ (avgPrimal θ) 0 ≤ (10 : ℝ)⁻¹ := by
            rw [avgPrimal_def]
            simp only [PiLp.smul_apply, Finset.univ_unique, Fin.default_eq_zero,
              Finset.sum_singleton, smul_eq_mul, n, Nat.cast_one, inv_one, one_mul]
            exact hx0
          have hsum : ∑ j : Fin m, ‖(gVec g (avgPrimal θ) - υ • lam) j‖ ^ 2 ≤
              25 * ((10 : ℝ)⁻¹) ^ 2 := by
            calc ∑ j : Fin m, ‖(gVec g (avgPrimal θ) - υ • lam) j‖ ^ 2
                ≤ ∑ _j : Fin m, ((10 : ℝ)⁻¹) ^ 2 := Finset.sum_le_sum fun j _ ↦ by
                  simp only [gVec_def, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, g, υ,
                    one_mul, Real.norm_eq_abs, sq_abs]
                  have hj : 0 ≤ lam j ∧ lam j ≤ (50 : ℝ)⁻¹ := hlam j
                  nlinarith
              _ = 25 * ((10 : ℝ)⁻¹) ^ 2 := by simp [m]
          linarith
        exact le_of_sq_le_sq hsq (by norm_num)
  let w : PrimalDualVec n d m :=
    WithLp.toLp 2 (WithLp.toLp 2 fun _ ↦ WithLp.toLp 2 fun _ ↦ (10 : ℝ)⁻¹, 0)
  let w' : PrimalDualVec n d m := 0
  have hw_mem : w ∈ primalDualSet C Λ := by
    refine ⟨fun i ↦ ?_, fun _ ↦ ?_⟩
    · fin_cases i; dsimp only [C, Set.mem_ofPred_eq, Set.mem_Icc, w]; norm_num
    · dsimp only [Λ, Set.mem_ofPred_eq, Set.mem_Icc, w]; norm_num
  have hw'_mem : w' ∈ primalDualSet C Λ := by
    refine ⟨fun i ↦ ?_, fun _ ↦ ?_⟩
    · fin_cases i; dsimp only [C, Set.mem_ofPred_eq, Set.mem_Icc, w']; norm_num
    · dsimp only [Λ, Set.mem_ofPred_eq, Set.mem_Icc, w']; norm_num
  refine ⟨hA1, unitQuad_isSmoothStronglyConvex C, linearCons_isConvexSmooth m C,
    hw_mem, hw'_mem, ?_⟩
  have hL_val : Real.sqrt
      ((maxSmooth L_f + M + D * consSmoothNorm L_g) ^ 2 + (M + υ) ^ 2) = Real.sqrt 8 := by
    have hmax : maxSmooth L_f = 1 := by
      rw [maxSmooth_def, dite_eq_left (by decide : 0 < n)]; simp [L_f, n]
    have hcons : consSmoothNorm L_g = 0 := by
      rw [consSmoothNorm_def]; simp [L_g]
    rw [hmax, hcons]; norm_num [M, D, υ]
  have hw_norm : ‖w - w'‖ = (10 : ℝ)⁻¹ := by
    rw [sub_zero, WithLp.prod_norm_eq_of_L2, PiLp.norm_sq_eq_of_L2]
    simp only [w, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
    rw [PiLp.norm_sq_eq_of_L2, Finset.univ_unique]
    simp only [Fin.default_eq_zero, Finset.sum_singleton]
    have hsq100 : Real.sqrt 100 = 10 := by
      rw [show (100 : ℝ) = 10 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num [hsq100]
  have hphi_norm :
      ‖primalDualGradMap υ gradf gradg g w - primalDualGradMap υ gradf gradg g w'‖ =
        Real.sqrt (26 / 100 : ℝ) := by
    rw [WithLp.prod_norm_eq_of_L2, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
    have hp : ∑ i : Fin n, ‖(primalDualGradMap υ gradf gradg g w -
        primalDualGradMap υ gradf gradg g w').fst i‖ ^ 2 = (1 / 100 : ℝ) := by
      simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, WithLp.sub_fst,
        PiLp.sub_apply, primalDualGradMap_fst, gradPrimalL_def, gradf, gradg, jacMul_def, w, w']
      rw [PiLp.norm_sq_eq_of_L2, Finset.univ_unique]
      simp only [Fin.default_eq_zero, Finset.sum_singleton, Real.norm_eq_abs, sq_abs]
      norm_num
    have hd : ∑ j : Fin m, ‖(primalDualGradMap υ gradf gradg g w -
        primalDualGradMap υ gradf gradg g w').snd j‖ ^ 2 = (25 / 100 : ℝ) := by
      have hterm : ∀ j : Fin m, ‖(primalDualGradMap υ gradf gradg g w -
          primalDualGradMap υ gradf gradg g w').snd j‖ ^ 2 = (1 / 100 : ℝ) := fun j ↦ by
        simp only [WithLp.sub_snd, PiLp.sub_apply, primalDualGradMap_snd, gradDualL_def, gVec_def,
          avgPrimal_def, g, w, w', υ, PiLp.smul_apply, Finset.univ_unique, Fin.default_eq_zero,
          Finset.sum_singleton, smul_eq_mul, n, Nat.cast_one, inv_one, one_mul, Real.norm_eq_abs,
          sq_abs]
        norm_num
      simp_rw [hterm]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, m, nsmul_eq_mul]
      norm_num
    rw [hp, hd]; norm_num
  rw [hL_val, hw_norm, hphi_norm]
  have hsq : (Real.sqrt 8 * (10 : ℝ)⁻¹) ^ 2 < (Real.sqrt (26 / 100 : ℝ)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]; norm_num
  nlinarith [Real.sqrt_nonneg 8, Real.sqrt_nonneg (26 / 100 : ℝ)]

/-- **Counterexample to Lemma 1 without dual norm bound (`\label{lem:grd_map}`, l. 552)**:
when `0 ∉ Λ` (`Λ = [100, 101]` of diameter `D = 1`), `n = 1, d = 1, m = 1`, `C₀ = [0, 1/100]`,
`f₀(x) = (1/2) x²`, `g₀(x) = 50 x²` (`L_g = 100`), `υ = 0`, `D = 1`, `M = 102`, all standing
assumptions A1–A3 hold, yet `‖Φ(w) - Φ(w')‖ > L_paper * ‖w - w'‖` at `w = (1/100, 101)` and
`w' = (0, 101)`. -/
theorem lemma1_lip_missing_dual_bound_counterexample :
    let n := 1
    let d := 1
    let m := 1
    let υ : ℝ := 0
    let D : ℝ := 1
    let M : ℝ := 102
    let C : Fin n → Set (EuclideanSpace ℝ (Fin d)) :=
      fun _ ↦ {x | x 0 ∈ Set.Icc 0 (100 : ℝ)⁻¹}
    let Λ : Set (DualVec m) := {lam | lam 0 ∈ Set.Icc 100 101}
    let 𝒟 : ∀ _i : Fin n, Measure ℝ := fun _ ↦ Measure.dirac 0
    let f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ := fun _ x ↦ (1 / 2 : ℝ) * (x 0) ^ 2
    let gradf : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun _ x ↦ x
    let gradℓ : ∀ _i : Fin n, EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d) :=
      fun _ x _ ↦ x
    let g : Fin m → EuclideanSpace ℝ (Fin d) → ℝ := fun _ x ↦ 50 * (x 0) ^ 2
    let gradg : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun _ x ↦
      WithLp.toLp 2 fun _ ↦ 100 * x 0
    let L_f : Fin n → ℝ := fun _ ↦ 1
    let μ_f : Fin n → ℝ := fun _ ↦ 1
    let L_g : Fin m → ℝ := fun _ ↦ 100
    let L_paper : ℝ := Real.sqrt
      ((maxSmooth L_f + M + D * consSmoothNorm L_g) ^ 2 + (M + υ) ^ 2)
    let w : PrimalDualVec n d m := WithLp.toLp 2
      (WithLp.toLp 2 fun _ ↦ WithLp.toLp 2 fun _ ↦ (100 : ℝ)⁻¹, WithLp.toLp 2 fun _ ↦ 101)
    let w' : PrimalDualVec n d m := WithLp.toLp 2 (0, WithLp.toLp 2 fun _ ↦ 101)
    IsBoundedResourceAlloc C Λ 𝒟 gradg gradℓ g υ D M ∧
    IsSmoothStronglyConvexLocalObj C f gradf L_f μ_f ∧
    IsConvexSmoothResourceCons C g gradg L_g ∧
    w ∈ primalDualSet C Λ ∧
    w' ∈ primalDualSet C Λ ∧
    L_paper * ‖w - w'‖ <
      ‖primalDualGradMap υ gradf gradg g w - primalDualGradMap υ gradf gradg g w'‖ := by
  dsimp only
  set n := 1
  set d := 1
  set m := 1
  set υ : ℝ := 0
  set D : ℝ := 1
  set M : ℝ := 102
  set C : Fin n → Set (EuclideanSpace ℝ (Fin d)) := fun _ ↦ {x | x 0 ∈ Set.Icc 0 (100 : ℝ)⁻¹}
  set Λ : Set (DualVec m) := {lam | lam 0 ∈ Set.Icc 100 101}
  set 𝒟 : ∀ _i : Fin n, Measure ℝ := fun _ ↦ Measure.dirac 0
  set f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ := fun _ x ↦ (1 / 2 : ℝ) * (x 0) ^ 2
  set gradf : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun _ x ↦ x
  set gradℓ : ∀ _i : Fin n, EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d) :=
    fun _ x _ ↦ x
  set g : Fin m → EuclideanSpace ℝ (Fin d) → ℝ := fun _ x ↦ 50 * (x 0) ^ 2
  set gradg : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun _ x ↦
    WithLp.toLp 2 fun _ ↦ 100 * x 0
  set L_f : Fin n → ℝ := fun _ ↦ 1
  set μ_f : Fin n → ℝ := fun _ ↦ 1
  set L_g : Fin m → ℝ := fun _ ↦ 100
  have hA1 : IsBoundedResourceAlloc C Λ 𝒟 gradg gradℓ g υ D M := by
    refine ⟨by norm_num, by norm_num,
      fun _ hθ _ hθ' ↦ primalDiam_le_of_Icc (by norm_num) (by norm_num) hθ hθ', ?_, ?_, ?_⟩
    · intro lam hlam lam' hlam'
      have hsq : ‖lam - lam'‖ ^ 2 ≤ 1 ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2, Finset.univ_unique]
        simp only [Fin.default_eq_zero, Finset.sum_singleton, PiLp.sub_apply, Real.norm_eq_abs,
          sq_abs]
        have h1 : 100 ≤ lam 0 ∧ lam 0 ≤ 101 := hlam
        have h2 : 100 ≤ lam' 0 ∧ lam' 0 ≤ 101 := hlam'
        nlinarith
      exact le_of_sq_le_sq hsq (by norm_num)
    · intro θ hθ j
      fin_cases j
      rw [PiLp.norm_eq_of_L2, Finset.univ_unique]
      simp only [Fin.default_eq_zero, Finset.sum_singleton, gradg, avgPrimal_def, PiLp.smul_apply,
        Finset.univ_unique, smul_eq_mul, n, Nat.cast_one, inv_one, one_mul, Real.norm_eq_abs,
        Real.sqrt_sq_eq_abs, abs_abs]
      have hx0 : 0 ≤ (θ 0) 0 ∧ (θ 0) 0 ≤ (100 : ℝ)⁻¹ := hθ 0
      rw [abs_le]
      constructor <;> linarith
    · intro θ hθ lam hlam _ _
      have hx0 : 0 ≤ (θ 0) 0 ∧ (θ 0) 0 ≤ (100 : ℝ)⁻¹ := hθ 0
      have hlam0 : 100 ≤ lam 0 ∧ lam 0 ≤ 101 := hlam
      refine ⟨fun i ↦ ?_, ?_⟩
      · fin_cases i
        rw [PiLp.norm_eq_of_L2, Finset.univ_unique]
        simp only [Fin.default_eq_zero, Fin.zero_eta, Finset.sum_singleton, PiLp.add_apply,
          PiLp.smul_apply, jacMul_def, Finset.univ_unique, gradℓ, gradg, avgPrimal_def,
          smul_eq_mul, n, Nat.cast_one, inv_one, one_mul, Real.norm_eq_abs, Real.sqrt_sq_eq_abs,
          abs_abs]
        rw [abs_le]
        constructor <;> nlinarith
      · rw [gVec_def, PiLp.norm_eq_of_L2, Finset.univ_unique]
        simp only [Fin.default_eq_zero, Finset.sum_singleton, PiLp.sub_apply, PiLp.smul_apply,
          smul_eq_mul, g, avgPrimal_def, Finset.univ_unique, n, Nat.cast_one, inv_one, one_mul, υ,
          zero_mul, sub_zero, Real.norm_eq_abs, Real.sqrt_sq_eq_abs, abs_abs]
        rw [abs_le]
        constructor <;> nlinarith
  have hA3 : IsConvexSmoothResourceCons C g gradg L_g := fun j ↦ by
    fin_cases j
    refine ⟨by norm_num, ⟨convex_convexHull ℝ (⋃ i, C i), fun x _ y _ a b ha hb hab ↦ ?_⟩, ?_, ?_⟩
    · simp only [g, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      have hsq : 0 ≤ a * b * (x 0 - y 0) ^ 2 := mul_nonneg (mul_nonneg ha hb) (sq_nonneg _)
      have hab1 : a ^ 2 = a * (1 - b) := by linear_combination a * hab
      have hab2 : b ^ 2 = b * (1 - a) := by linear_combination b * hab
      nlinarith
    · intro x _
      rw [hasGradientAt_iff_hasFDerivAt, hasFDerivAt_iff_tendsto]
      have hlim : Tendsto (fun y : EuclideanSpace ℝ (Fin d) ↦ (50 : ℝ) * ‖y - x‖)
          (nhds x) (nhds 0) := by
        have h1 : Tendsto (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y - x‖) (nhds x) (nhds 0) := by
          simpa using (continuous_id.sub (continuous_const (y := x))).norm.tendsto x
        simpa using tendsto_const_nhds.mul h1
      refine squeeze_zero (fun _ ↦ by positivity) (fun y ↦ ?_) hlim
      have hdiff : g 0 y - g 0 x -
          (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) (gradg 0 x)) (y - x) =
          50 * ((y - x) 0) ^ 2 := by
        simp only [g, gradg, InnerProductSpace.toDual_apply_apply, PiLp.inner_apply,
          PiLp.sub_apply, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
          RCLike.inner_apply, conj_trivial]
        ring
      rw [hdiff, norm_mul, Real.norm_of_nonneg (by norm_num), Real.norm_eq_abs, abs_sq]
      have h1 : ((y - x) 0) ^ 2 ≤ ‖y - x‖ ^ 2 :=
        sq_le_sq.mpr (by rw [abs_norm, ← Real.norm_eq_abs]; exact PiLp.norm_apply_le (y - x) 0)
      by_cases h0 : ‖y - x‖ = 0
      · simp [h0]
      · calc ‖y - x‖⁻¹ * (50 * ((y - x) 0) ^ 2)
            ≤ ‖y - x‖⁻¹ * (50 * ‖y - x‖ ^ 2) :=
              mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr (norm_nonneg _))
          _ = 50 * ‖y - x‖ := by field_simp [h0]
    · intro x _ y _
      rw [PiLp.norm_eq_of_L2, PiLp.norm_eq_of_L2, Finset.univ_unique]
      simp only [Fin.default_eq_zero, Finset.sum_singleton, PiLp.sub_apply, gradg,
        Real.norm_eq_abs, Real.sqrt_sq_eq_abs, abs_abs, L_g]
      rw [show 100 * x 0 - 100 * y 0 = 100 * (x 0 - y 0) by ring, abs_mul,
        abs_of_pos (by norm_num : (0 : ℝ) < 100)]
  let w : PrimalDualVec n d m := WithLp.toLp 2
    (WithLp.toLp 2 fun _ ↦ WithLp.toLp 2 fun _ ↦ (100 : ℝ)⁻¹, WithLp.toLp 2 fun _ ↦ 101)
  let w' : PrimalDualVec n d m := WithLp.toLp 2 (0, WithLp.toLp 2 fun _ ↦ 101)
  have hw_mem : w ∈ primalDualSet C Λ := by
    refine ⟨fun i ↦ ?_, ?_⟩
    · fin_cases i; dsimp only [C, Set.mem_ofPred_eq, Set.mem_Icc, w]; norm_num
    · dsimp only [Λ, Set.mem_ofPred_eq, Set.mem_Icc, w]; norm_num
  have hw'_mem : w' ∈ primalDualSet C Λ := by
    refine ⟨fun i ↦ ?_, ?_⟩
    · fin_cases i; dsimp only [C, Set.mem_ofPred_eq, Set.mem_Icc, w']; norm_num
    · dsimp only [Λ, Set.mem_ofPred_eq, Set.mem_Icc, w']; norm_num
  refine ⟨hA1, unitQuad_isSmoothStronglyConvex C, hA3, hw_mem, hw'_mem, ?_⟩
  have hL_val : Real.sqrt
      ((maxSmooth L_f + M + D * consSmoothNorm L_g) ^ 2 + (M + υ) ^ 2) =
      Real.sqrt 51613 := by
    have hmax : maxSmooth L_f = 1 := by
      rw [maxSmooth_def, dite_eq_left (by decide : 0 < n)]; simp [L_f, n]
    have hcons : consSmoothNorm L_g = 100 := by
      rw [consSmoothNorm_def, Finset.univ_unique]
      simp [L_g, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 100)]
    rw [hmax, hcons]; norm_num [M, D, υ]
  have hw_norm : ‖w - w'‖ = (100 : ℝ)⁻¹ := by
    rw [WithLp.prod_norm_eq_of_L2, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
    simp only [w, w', WithLp.sub_fst, WithLp.sub_snd, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton]
    rw [PiLp.norm_sq_eq_of_L2, Finset.univ_unique]
    simp only [Fin.default_eq_zero, Finset.sum_singleton]
    have hsq10000 : Real.sqrt 10000 = 100 := by
      rw [show (10000 : ℝ) = 100 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num [hsq10000]
  have hphi_ge : 101 ≤
      ‖primalDualGradMap υ gradf gradg g w - primalDualGradMap υ gradf gradg g w'‖ := by
    have h1 : ‖(primalDualGradMap υ gradf gradg g w -
        primalDualGradMap υ gradf gradg g w').fst 0‖ ≤
        ‖primalDualGradMap υ gradf gradg g w - primalDualGradMap υ gradf gradg g w'‖ :=
      (PiLp.norm_apply_le _ 0).trans (WithLp.norm_fst_le _ _)
    have hval : ‖(primalDualGradMap υ gradf gradg g w -
        primalDualGradMap υ gradf gradg g w').fst 0‖ = (10101 / 100 : ℝ) := by
      rw [PiLp.norm_eq_of_L2, Finset.univ_unique]
      simp only [Fin.default_eq_zero, Finset.sum_singleton, WithLp.sub_fst, PiLp.sub_apply,
        primalDualGradMap_fst, gradPrimalL_def, gradf, gradg, jacMul_def, avgPrimal_def, w, w',
        n, Nat.cast_one, inv_one, Real.norm_eq_abs, Real.sqrt_sq_eq_abs, abs_abs]
      norm_num
    linarith
  rw [hL_val, hw_norm]
  have hlt : Real.sqrt 51613 * (100 : ℝ)⁻¹ < 101 := by
    have hsq : Real.sqrt 51613 < 230 := by
      rw [show (230 : ℝ) = Real.sqrt (230 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    linarith
  dsimp only [w, w'] at hphi_ge
  linarith

end Lemma1Counterexamples

/-! ### Erratum 5: Lemma 2 (`\label{lem:one_step_des}`), `(10)`, and Lemma 3 (`\label{lem:sumA}`) -/

section Lemma2AndLemma3Counterexamples

/-- **Counterexample to printed `𝒞₂` in Lemma 2 (`\label{lem:one_step_des}`, ll. 622–624, 629)**:
with `n = 1, d = 1, m = 25`, `υ = 1/10, D = 1/10, M = 1`, `C₀ = [0, 1/10]`, `Λ = [0, 1/50]^25`,
`f₀(x) = (1/2) x²`, `gⱼ(x) = x`, saddle point `(θ⋆, λ⋆) = (0, 0)`, `θ⁰ = 1/10, λ⁰ = 0 = λ⋆`, and
`γ₁ = 1/5`, all assumptions A1–A4 hold (and the inner-product term vanishes since `λ⁰ = λ⋆`), yet
`𝔼[‖λ¹ - λ⋆‖²] = 1/100 > 204/250000 = 𝔼[‖λ⁰ - λ⋆‖²] + 𝒞₂_paper γ₁² + γ₁ 𝔼[⟨λ⁰ - λ⋆, …⟩]`. -/
theorem lemma2_c2_missing_m_counterexample :
    let υ : ℝ := (10 : ℝ)⁻¹
    let D : ℝ := (10 : ℝ)⁻¹
    let M : ℝ := 1
    let C : Fin 1 → Set (EuclideanSpace ℝ (Fin 1)) :=
      fun _ ↦ {x | x 0 ∈ Set.Icc 0 (10 : ℝ)⁻¹}
    let Λ : Set (DualVec 25) := {lam | ∀ j, lam j ∈ Set.Icc 0 (50 : ℝ)⁻¹}
    let 𝒟 : Fin 1 → Measure ℝ := fun _ ↦ Measure.dirac 0
    let f : Fin 1 → EuclideanSpace ℝ (Fin 1) → ℝ := fun _ x ↦ (1 / 2 : ℝ) * (x 0) ^ 2
    let g : Fin 25 → EuclideanSpace ℝ (Fin 1) → ℝ := fun _ x ↦ x 0
    let gradg : Fin 25 → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
      fun _ _ ↦ WithLp.toLp 2 fun _ ↦ 1
    let γ : ℕ → ℝ := fun _ ↦ (5 : ℝ)⁻¹
    let θ₀ : PrimalVec 1 1 := WithLp.toLp 2 fun _ ↦ WithLp.toLp 2 fun _ ↦ (10 : ℝ)⁻¹
    let θ := asynPDPrimal C Λ υ (fun _ x _ ↦ x) gradg g γ
      (fun _ _ ↦ True) (fun _ ↦ True) (fun _ _ ↦ 0) (fun _ ↦ 0) (fun _ _ ↦ (0 : ℝ)) θ₀ 0
    let lam := asynPDDual C Λ υ (fun _ x _ ↦ x) gradg g γ
      (fun _ _ ↦ True) (fun _ ↦ True) (fun _ _ ↦ 0) (fun _ ↦ 0) (fun _ _ ↦ (0 : ℝ)) θ₀ 0
    let c2_paper : ℝ := 2 * D ^ 2 * (M ^ 2 + 2 * υ ^ 2)
    let P : Measure Unit := Measure.dirac ()
    IsBoundedResourceAlloc C Λ 𝒟 gradg (fun _ x _ ↦ x) g υ D M ∧
    IsSmoothStronglyConvexLocalObj C f (fun _ x ↦ x) (fun _ ↦ 1) (fun _ ↦ 1) ∧
    IsBoundedStocGradVar 𝒟 (fun _ x _ ↦ x) (fun _ x ↦ x) (0 : PrimalVec 1 1) (fun _ ↦ 0) ∧
    IsSaddlePointOn (productSet C) Λ (regLagrangian υ f g) 0 0 ∧
    (∫ _ω, ‖lam 0 - 0‖ ^ 2 ∂P) + c2_paper * γ 1 ^ 2 +
      γ 1 * (∫ _ω,
        ⟪lam 0 - 0,
          delayedDualGrad υ g θ lam (fun _ _ ↦ 0) 0 -
            gradDualL υ g (0 : PrimalVec 1 1) 0⟫_ℝ ∂P) <
      ∫ _ω, ‖lam 1 - 0‖ ^ 2 ∂P := by
  dsimp only
  set m := 25
  set υ : ℝ := (10 : ℝ)⁻¹
  set D : ℝ := (10 : ℝ)⁻¹
  set M : ℝ := 1
  set C : Fin 1 → Set (EuclideanSpace ℝ (Fin 1)) := fun _ ↦ {x | x 0 ∈ Set.Icc 0 (10 : ℝ)⁻¹}
  set Λ : Set (DualVec m) := {lam | ∀ j, lam j ∈ Set.Icc 0 (50 : ℝ)⁻¹}
  set 𝒟 : ∀ _i : Fin 1, Measure ℝ := fun _ ↦ Measure.dirac 0
  set gradℓ : ∀ _i : Fin 1, EuclideanSpace ℝ (Fin 1) → ℝ → EuclideanSpace ℝ (Fin 1) :=
    fun _ x _ ↦ x
  set g : Fin m → EuclideanSpace ℝ (Fin 1) → ℝ := fun _ x ↦ x 0
  set gradg : Fin m → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := fun _ _ ↦
    WithLp.toLp 2 fun _ ↦ 1
  have hA1 : IsBoundedResourceAlloc C Λ 𝒟 gradg gradℓ g υ D M := by
    refine ⟨by norm_num, by norm_num, ?_, ?_, ?_, ?_⟩
    · intro θ hθ θ' hθ'
      have hsq : ‖θ - θ'‖ ^ 2 ≤ D ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2, Finset.univ_unique]
        simp only [Fin.default_eq_zero, Finset.sum_singleton]
        rw [PiLp.norm_sq_eq_of_L2, Finset.univ_unique]
        simp only [Fin.default_eq_zero, Finset.sum_singleton, PiLp.sub_apply, Real.norm_eq_abs,
          sq_abs, D]
        have h1 : 0 ≤ (θ 0) 0 ∧ (θ 0) 0 ≤ (10 : ℝ)⁻¹ := hθ 0
        have h2 : 0 ≤ (θ' 0) 0 ∧ (θ' 0) 0 ≤ (10 : ℝ)⁻¹ := hθ' 0
        nlinarith
      exact le_of_sq_le_sq hsq (by norm_num [D])
    · intro lam hlam lam' hlam'
      have hsq : ‖lam - lam'‖ ^ 2 ≤ D ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2]
        simp only [PiLp.sub_apply, D]
        have hsum : ∑ j : Fin m, ‖lam j - lam' j‖ ^ 2 ≤ 25 * ((50 : ℝ)⁻¹) ^ 2 := by
          calc ∑ j : Fin m, ‖lam j - lam' j‖ ^ 2
              ≤ ∑ _j : Fin m, ((50 : ℝ)⁻¹) ^ 2 := Finset.sum_le_sum fun j _ ↦ by
                simp only [Real.norm_eq_abs, sq_abs]
                have h1 : 0 ≤ lam j ∧ lam j ≤ (50 : ℝ)⁻¹ := hlam j
                have h2 : 0 ≤ lam' j ∧ lam' j ≤ (50 : ℝ)⁻¹ := hlam' j
                nlinarith
            _ = 25 * ((50 : ℝ)⁻¹) ^ 2 := by simp [m]
        linarith
      exact le_of_sq_le_sq hsq (by norm_num [D])
    · intro _ _ _
      rw [PiLp.norm_eq_of_L2, Finset.univ_unique]; simp [gradg, M]
    · intro θ hθ lam hlam _ _
      refine ⟨fun i ↦ ?_, ?_⟩
      · fin_cases i
        rw [PiLp.norm_eq_of_L2, Finset.univ_unique]
        simp only [Fin.default_eq_zero, Fin.zero_eta, Finset.sum_singleton, PiLp.add_apply,
          PiLp.smul_apply, jacMul_def, WithLp.ofLp_sum, Finset.sum_apply, gradℓ, gradg,
          smul_eq_mul, mul_one, Real.norm_eq_abs, Real.sqrt_sq_eq_abs, abs_abs, Nat.cast_one,
          inv_one, one_mul]
        have hx0 : 0 ≤ (θ 0) 0 ∧ (θ 0) 0 ≤ (10 : ℝ)⁻¹ := hθ 0
        have hsum1 : 0 ≤ ∑ j : Fin m, lam j := Finset.sum_nonneg fun j _ ↦ (hlam j).1
        have hsum2 : ∑ j : Fin m, lam j ≤ 25 * (50 : ℝ)⁻¹ := by
          calc ∑ j : Fin m, lam j ≤ ∑ _j : Fin m, (50 : ℝ)⁻¹ :=
                Finset.sum_le_sum fun j _ ↦ (hlam j).2
            _ = 25 * (50 : ℝ)⁻¹ := by simp [m]
        rw [abs_le]; constructor <;> linarith
      · have hsq : ‖gVec g (avgPrimal θ) - υ • lam‖ ^ 2 ≤ M ^ 2 := by
          rw [PiLp.norm_sq_eq_of_L2]
          have hx0 : 0 ≤ (θ 0) 0 ∧ (θ 0) 0 ≤ (10 : ℝ)⁻¹ := hθ 0
          have havg : 0 ≤ (avgPrimal θ) 0 ∧ (avgPrimal θ) 0 ≤ (10 : ℝ)⁻¹ := by
            rw [avgPrimal_def]
            simp only [PiLp.smul_apply, Finset.univ_unique, Fin.default_eq_zero,
              Finset.sum_singleton, smul_eq_mul, Nat.cast_one, inv_one, one_mul]
            exact hx0
          have hsum : ∑ j : Fin m, ‖(gVec g (avgPrimal θ) - υ • lam) j‖ ^ 2 ≤
              25 * ((10 : ℝ)⁻¹) ^ 2 := by
            calc ∑ j : Fin m, ‖(gVec g (avgPrimal θ) - υ • lam) j‖ ^ 2
                ≤ ∑ _j : Fin m, ((10 : ℝ)⁻¹) ^ 2 := Finset.sum_le_sum fun j _ ↦ by
                  simp only [gVec_def, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, g, υ,
                    Real.norm_eq_abs, sq_abs]
                  have hj : 0 ≤ lam j ∧ lam j ≤ (50 : ℝ)⁻¹ := hlam j
                  nlinarith
              _ = 25 * ((10 : ℝ)⁻¹) ^ 2 := by simp [m]
          have hbound : 25 * ((10 : ℝ)⁻¹) ^ 2 ≤ M ^ 2 := by norm_num [M]
          exact hsum.trans hbound
        exact le_of_sq_le_sq hsq (by norm_num [M])
  have hsaddle := zero_isSaddlePointOn_unitQuad υ (C := C) (Λ := Λ) (by norm_num [υ])
    (fun θ hθ ↦ (hθ 0).1) (fun lam hlam j ↦ (hlam j).1)
  refine ⟨hA1, unitQuad_isSmoothStronglyConvex C, diracZero_isBoundedStocGradVar 0, hsaddle, ?_⟩
  let θ₀ : PrimalVec 1 1 := WithLp.toLp 2 fun _ ↦ WithLp.toLp 2 fun _ ↦ (10 : ℝ)⁻¹
  let γ : ℕ → ℝ := fun _ ↦ (5 : ℝ)⁻¹
  let actP : ℕ → Fin 1 → Prop := fun _ _ ↦ True
  let actD : ℕ → Prop := fun _ ↦ True
  let τP : ℕ → Fin 1 → ℕ := fun _ _ ↦ 0
  let τS : ℕ → ℕ := fun _ ↦ 0
  let Z : ℕ → ∀ _i : Fin 1, ℝ := fun _ _ ↦ 0
  set θ := asynPDPrimal C Λ υ gradℓ gradg g γ actP actD τP τS Z θ₀ 0
  set lam := asynPDDual C Λ υ gradℓ gradg g γ actP actD τP τS Z θ₀ 0
  have hlam0 : lam 0 = 0 := asynPDDual_zero _ _ _ _ _ _ _ _ _ _ _ _ _ _
  let u : DualVec m := WithLp.toLp 2 fun _ ↦ (50 : ℝ)⁻¹
  have hu_mem : u ∈ Λ := fun _ ↦ by
    dsimp only [u, Set.mem_Icc]; norm_num
  have havg0 : (serverBufAvg θ τP 0) 0 = (10 : ℝ)⁻¹ := by
    simp [serverBufAvg_def, avgPrimal_def, serverBuf_apply, θ, θ₀, τP]
  have hstep_eq : lam 0 + γ 1 • delayedDualGrad υ g θ lam τP 0 = u := by
    ext j
    rw [hlam0, zero_add, delayedDualGrad_def, hlam0, smul_zero, sub_zero, PiLp.smul_apply,
      gVec_def]
    dsimp only [g, γ, u, smul_eq_mul]
    rw [havg0]
    norm_num
  have hlam1 : lam 1 = u := by
    have hsucc := asynPDDual_succ_of_active (C := C) (Λ := Λ) (υ := υ) (gradℓ := gradℓ)
      (gradg := gradg) (g := g) (γ := γ) (activePrimal := actP) (activeDual := actD)
      (τP := τP) (τS := τS) (Z := Z) (θ₀ := θ₀) (lam₀ := 0) (k := 0) trivial
    change asynPDDual C Λ υ gradℓ gradg g γ actP actD τP τS Z θ₀ 0 (0 + 1) = u
    rw [hsucc]
    change metricProj Λ (lam 0 + γ 1 • delayedDualGrad υ g θ lam τP 0) = u
    rw [hstep_eq, metricProj_eq_self hu_mem]
  have hu_sq : ‖u‖ ^ 2 = (1 / 100 : ℝ) := by
    rw [PiLp.norm_sq_eq_of_L2]
    simp only [u, Real.norm_eq_abs, sq_abs, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      m, nsmul_eq_mul]
    norm_num
  simp only [integral_const, probReal_univ, one_smul, hlam0, hlam1, sub_zero, norm_zero,
    inner_zero_left, mul_zero, add_zero, hu_sq]
  norm_num [D, M, υ, γ]

/-- **Counterexample to missing factor `2` in Lemma 2 and `(10)` (`\label{eq:w_des}`,
ll. 622–624, 642)**:
even for `n = 1, d = 1, m = 1` with `0 ∈ Λ`, `C₀ = [0, 1]`, `Λ = [0, 1]`, `υ = 1/10`, `D = 1`,
`M = 2`, `f₀(x) = (1/2) x²`, `g₀(x) = x`, `(θ⋆, λ⋆) = (0, 0)`, window `(p, B) = (1, 2)`,
`θ⁰ = 1`, `λ⁰ = 1/2`, and `γ₁ = 1/1000`, all assumptions A1–A6 hold, yet at `k = 0` both the
dual inequality in Lemma 2 and the coupled recursion `(10)` strictly fail due to the missing
factor of `2` on the inner product. -/
theorem lemma2_missing_factor_two_counterexample :
    let υ : ℝ := (10 : ℝ)⁻¹
    let D : ℝ := 1
    let M : ℝ := 2
    let C : Fin 1 → Set (EuclideanSpace ℝ (Fin 1)) := fun _ ↦ {x | x 0 ∈ Set.Icc 0 1}
    let Λ : Set (DualVec 1) := {lam | lam 0 ∈ Set.Icc 0 1}
    let 𝒟 : Fin 1 → Measure ℝ := fun _ ↦ Measure.dirac 0
    let f : Fin 1 → EuclideanSpace ℝ (Fin 1) → ℝ := fun _ x ↦ (1 / 2 : ℝ) * (x 0) ^ 2
    let g : Fin 1 → EuclideanSpace ℝ (Fin 1) → ℝ := fun _ x ↦ x 0
    let gradg : Fin 1 → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
      fun _ _ ↦ WithLp.toLp 2 fun _ ↦ 1
    let L_f : Fin 1 → ℝ := fun _ ↦ 1
    let σ : Fin 1 → ℝ := fun _ ↦ 0
    let γ : ℕ → ℝ := fun _ ↦ (1000 : ℝ)⁻¹
    let actP : ℕ → Fin 1 → Prop := fun k _ ↦ k % 2 = 1
    let actD : ℕ → Prop := fun k ↦ k % 2 = 0
    let θ₀ : PrimalVec 1 1 := WithLp.toLp 2 fun _ ↦ WithLp.toLp 2 fun _ ↦ 1
    let lam₀ : DualVec 1 := WithLp.toLp 2 fun _ ↦ (1 / 2 : ℝ)
    let θ := asynPDPrimal C Λ υ (fun _ x _ ↦ x) gradg g γ actP actD
      (fun _ _ ↦ 0) (fun _ ↦ 0) (fun _ _ ↦ (0 : ℝ)) θ₀ lam₀
    let lam := asynPDDual C Λ υ (fun _ x _ ↦ x) gradg g γ actP actD
      (fun _ _ ↦ 0) (fun _ ↦ 0) (fun _ _ ↦ (0 : ℝ)) θ₀ lam₀
    let c1_paper : ℝ :=
      3 * (maxVarSq σ + (maxVarSq σ + maxSmooth L_f ^ 2) * D ^ 2 + 6 * M ^ 2 * D ^ 2)
    let c2_paper : ℝ := 2 * D ^ 2 * (M ^ 2 + 2 * υ ^ 2)
    IsBoundedResourceAlloc C Λ 𝒟 gradg (fun _ x _ ↦ x) g υ D M ∧
    IsSmoothStronglyConvexLocalObj C f (fun _ x ↦ x) L_f (fun _ ↦ 1) ∧
    IsBoundedStocGradVar 𝒟 (fun _ x _ ↦ x) (fun _ x ↦ x) (0 : PrimalVec 1 1) σ ∧
    IsSaddlePointOn (productSet C) Λ (regLagrangian υ f g) 0 0 ∧
    IsBoundedExecWindow actP actD 1 2 ∧
    wError (θ 0) (lam 0) 0 0 -
      γ 1 * (a1Term υ (fun _ x ↦ x) gradg g 0 0 (actP 0) (actD 0) (θ 0) (lam 0) +
        a2Term υ (fun _ x ↦ x) gradg g 0 0 actP actD (fun _ _ ↦ 0) (fun _ ↦ 0) θ lam 0) +
      (c1_paper + c2_paper) * γ 1 ^ 2 < wError (θ 1) (lam 1) 0 0 := by
  dsimp only
  set υ : ℝ := (10 : ℝ)⁻¹
  set D : ℝ := 1
  set M : ℝ := 2
  set C : Fin 1 → Set (EuclideanSpace ℝ (Fin 1)) := fun _ ↦ {x | x 0 ∈ Set.Icc 0 1}
  set Λ : Set (DualVec 1) := {lam | lam 0 ∈ Set.Icc 0 1}
  set 𝒟 : ∀ _i : Fin 1, Measure ℝ := fun _ ↦ Measure.dirac 0
  set gradf : Fin 1 → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := fun _ x ↦ x
  set gradℓ : ∀ _i : Fin 1, EuclideanSpace ℝ (Fin 1) → ℝ → EuclideanSpace ℝ (Fin 1) :=
    fun _ x _ ↦ x
  set g : Fin 1 → EuclideanSpace ℝ (Fin 1) → ℝ := fun _ x ↦ x 0
  set gradg : Fin 1 → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := fun _ _ ↦
    WithLp.toLp 2 fun _ ↦ 1
  set L_f : Fin 1 → ℝ := fun _ ↦ 1
  set σ : Fin 1 → ℝ := fun _ ↦ 0
  have hA1 : IsBoundedResourceAlloc C Λ 𝒟 gradg gradℓ g υ D M :=
    unitBox_isBoundedResourceAlloc (by norm_num [υ]) (by norm_num [υ])
  have hsaddle := zero_isSaddlePointOn_unitQuad υ (C := C) (Λ := Λ) (by norm_num [υ])
    (fun θ hθ ↦ (hθ 0).1) (fun lam hlam j ↦ by fin_cases j; exact hlam.1)
  let actP : ℕ → Fin 1 → Prop := fun k _ ↦ k % 2 = 1
  let actD : ℕ → Prop := fun k ↦ k % 2 = 0
  have hA6 : IsBoundedExecWindow actP actD 1 2 := by
    refine ⟨by omega, by omega, fun k ↦ ?_⟩
    have hIco : Finset.Ico k (k + 2) = insert k {k + 1} := by
      ext s; simp only [Finset.mem_Ico, Finset.mem_insert, Finset.mem_singleton]; omega
    have hne : k ≠ k + 1 := by omega
    refine ⟨fun _ ↦ ?_, ?_⟩
    · rw [hIco, Finset.sum_insert (Finset.notMem_singleton.mpr hne), Finset.sum_singleton]
      dsimp only [actP]
      by_cases hk : k % 2 = 1
      · have hk1 : ¬ ((k + 1) % 2 = 1) := by omega
        rw [ite_eq_left hk, ite_eq_right hk1]
      · have hk1 : (k + 1) % 2 = 1 := by omega
        rw [ite_eq_right hk, ite_eq_left hk1]
    · rw [hIco, Finset.sum_insert (Finset.notMem_singleton.mpr hne), Finset.sum_singleton]
      dsimp only [actD]
      by_cases hk : k % 2 = 0
      · have hk1 : ¬ ((k + 1) % 2 = 0) := by omega
        rw [ite_eq_left hk, ite_eq_right hk1]
      · have hk1 : (k + 1) % 2 = 0 := by omega
        rw [ite_eq_right hk, ite_eq_left hk1]
  refine ⟨hA1, unitQuad_isSmoothStronglyConvex C, diracZero_isBoundedStocGradVar 0, hsaddle,
    hA6, ?_⟩
  let θ₀ : PrimalVec 1 1 := WithLp.toLp 2 fun _ ↦ WithLp.toLp 2 fun _ ↦ 1
  let lam₀ : DualVec 1 := WithLp.toLp 2 fun _ ↦ (1 / 2 : ℝ)
  let γ : ℕ → ℝ := fun _ ↦ (1000 : ℝ)⁻¹
  let τP : ℕ → Fin 1 → ℕ := fun _ _ ↦ 0
  let τS : ℕ → ℕ := fun _ ↦ 0
  let Z : ℕ → ∀ _i : Fin 1, ℝ := fun _ _ ↦ 0
  set θ := asynPDPrimal C Λ υ gradℓ gradg g γ actP actD τP τS Z θ₀ lam₀
  set lam := asynPDDual C Λ υ gradℓ gradg g γ actP actD τP τS Z θ₀ lam₀
  have hC_ne : ∀ i : Fin 1, (C i).Nonempty := fun _ ↦ ⟨0, by simp [C]⟩
  have hC_cl : ∀ i : Fin 1, IsClosed (C i) := fun _ ↦
    isClosed_le continuous_const (PiLp.continuous_apply 2 _ 0) |>.inter
      (isClosed_le (PiLp.continuous_apply 2 _ 0) continuous_const)
  have hC_cv : ∀ i : Fin 1, Convex ℝ (C i) := fun _ x hx y hy a b ha hb hab ↦ by
    simp only [C, Set.mem_ofPred_eq, Set.mem_Icc, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul] at hx hy ⊢
    constructor <;> nlinarith [hx.1, hx.2, hy.1, hy.2]
  have hθ₀_mem : θ₀ ∈ productSet C := fun _ ↦ by
    dsimp only [C, Set.mem_ofPred_eq, Set.mem_Icc, θ₀]; norm_num
  have hθ0 : θ 0 = θ₀ := asynPDPrimal_zero _ _ _ _ _ _ _ _ _ _ _ _ _ _
  have hθ1 : θ 1 = θ₀ := by
    apply PiLp.ext
    intro i; fin_cases i
    have hnot : ¬ actP 0 0 := by dsimp [actP]; omega
    have h1 := asynPDPrimal_succ_of_not_active (Λ := Λ) (υ := υ) (gradℓ := gradℓ) (gradg := gradg)
      (g := g) (γ := γ) (activePrimal := actP) (activeDual := actD) (τP := τP) (τS := τS)
      (Z := Z) (lam₀ := lam₀) hC_ne hC_cl hC_cv hθ₀_mem (k := 0) (i := 0) hnot
    change asynPDPrimal C Λ υ gradℓ gradg g γ actP actD τP τS Z θ₀ lam₀ (0 + 1) 0 = θ₀ 0
    rw [h1]
    exact congrArg (fun v : PrimalVec 1 1 ↦ v 0) hθ0
  have hlam0 : lam 0 = lam₀ := asynPDDual_zero _ _ _ _ _ _ _ _ _ _ _ _ _ _
  let u : DualVec 1 := WithLp.toLp 2 fun _ ↦ (10019 / 20000 : ℝ)
  have hu_mem : u ∈ Λ := by dsimp only [Λ, Set.mem_ofPred_eq, Set.mem_Icc, u]; norm_num
  have havg0 : (serverBufAvg θ τP 0) 0 = 1 := by
    simp [serverBufAvg_def, avgPrimal_def, serverBuf_apply, hθ0, θ₀, τP]
  have hstep_eq : lam 0 + γ 1 • delayedDualGrad υ g θ lam τP 0 = u := by
    ext j; fin_cases j
    rw [hlam0, delayedDualGrad_def, hlam0, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply,
      PiLp.smul_apply, gVec_def]
    dsimp only [lam₀, g, υ, γ, u, smul_eq_mul]
    rw [havg0]
    norm_num
  have hlam1 : lam 1 = u := by
    have hsucc := asynPDDual_succ_of_active (C := C) (Λ := Λ) (υ := υ) (gradℓ := gradℓ)
      (gradg := gradg) (g := g) (γ := γ) (activePrimal := actP) (activeDual := actD)
      (τP := τP) (τS := τS) (Z := Z) (θ₀ := θ₀) (lam₀ := lam₀) (k := 0) rfl
    change asynPDDual C Λ υ gradℓ gradg g γ actP actD τP τS Z θ₀ lam₀ (0 + 1) = u
    rw [hsucc]
    change metricProj Λ (lam 0 + γ 1 • delayedDualGrad υ g θ lam τP 0) = u
    rw [hstep_eq, metricProj_eq_self hu_mem]
  have ha12 : a1Term υ gradf gradg g 0 0 (actP 0) (actD 0) (θ 0) (lam 0) +
      a2Term υ gradf gradg g 0 0 actP actD τP τS θ lam 0 = -(19 / 40 : ℝ) := by
    rw [a1Term_add_a2Term]
    have hnp : ¬ actP 0 0 := by dsimp [actP]; omega
    have had : actD 0 := rfl
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, ite_eq_right hnp,
      zero_mul, ite_eq_left had, one_mul, zero_sub, neg_inj, hlam0, delayedDualGrad_def,
      gradDualL_def, gVec_def, serverBufAvg_def, serverBuf_apply, avgPrimal_def,
      Nat.cast_one, inv_one, one_smul, PiLp.inner_apply, PiLp.sub_apply, PiLp.smul_apply,
      PiLp.zero_apply, RCLike.inner_apply, conj_trivial, lam₀, g, υ, smul_eq_mul, τP]
    rw [hθ0]
    norm_num [θ₀]
  have hmaxS : maxSmooth L_f = 1 := by
    rw [maxSmooth_def, dite_eq_left (by decide : 0 < 1)]; simp [L_f]
  have hmaxV : maxVarSq σ = 0 := by
    rw [maxVarSq_def, dite_eq_left (by decide : 0 < 1)]; simp [σ]
  have hw0 : wError (θ 0) (lam 0) 0 0 = (5 / 4 : ℝ) := by
    rw [wError_def, hθ0, hlam0, sub_zero, sub_zero, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
      PiLp.norm_sq_eq_of_L2, Real.norm_eq_abs, sq_abs, θ₀, lam₀]
    norm_num
  have hw1 : wError (θ 1) (lam 1) 0 0 = 1 + (10019 / 20000 : ℝ) ^ 2 := by
    rw [wError_def, hθ1, hlam1, sub_zero, sub_zero, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
      PiLp.norm_sq_eq_of_L2, Real.norm_eq_abs, sq_abs, θ₀, u]
    norm_num
  rw [ha12, hmaxS, hmaxV, hw0, hw1]
  norm_num [D, M, υ, γ]

/-- **Counterexample to reversed inequality in Lemma 3 (`\label{lem:sumA}`, ll. 672, 678)**:
initialized at the saddle point `(θ⁰, λ⁰) = (0, 0) = (θ⋆, λ⋆)` on `n = 1, d = 1, m = 1`,
`C₀ = [0, 1]`, `Λ = [0, 1]`, `υ = 1, D = 1, M = 2`, `p = 1, B = 1, tauBar = 1`, `γ_t = 1/(1 + t)`,
all assumptions A1–A6 hold, `-∑ γ_{t+1} A₁^t = 0`, and `Δ^0 = 0`, whereas for every `b : ℝ` the
printed right-hand side `-p μ γ₁ Δ^0 + 𝒞₃(b) γ₁²` is strictly positive, refuting `LHS ≥ RHS`. -/
theorem lemma3_reversed_inequality_counterexample :
    let υ : ℝ := 1
    let D : ℝ := 1
    let M : ℝ := 2
    let C : Fin 1 → Set (EuclideanSpace ℝ (Fin 1)) := fun _ ↦ {x | x 0 ∈ Set.Icc 0 1}
    let Λ : Set (DualVec 1) := {lam | lam 0 ∈ Set.Icc 0 1}
    let 𝒟 : Fin 1 → Measure ℝ := fun _ ↦ Measure.dirac 0
    let f : Fin 1 → EuclideanSpace ℝ (Fin 1) → ℝ := fun _ x ↦ (1 / 2 : ℝ) * (x 0) ^ 2
    let g : Fin 1 → EuclideanSpace ℝ (Fin 1) → ℝ := fun _ x ↦ x 0
    let gradg : Fin 1 → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
      fun _ _ ↦ WithLp.toLp 2 fun _ ↦ 1
    let L_f : Fin 1 → ℝ := fun _ ↦ 1
    let L_g : Fin 1 → ℝ := fun _ ↦ 0
    let γ : ℕ → ℝ := fun t ↦ (1 + (t : ℝ))⁻¹
    let θ := asynPDPrimal C Λ υ (fun _ x _ ↦ x) gradg g γ
      (fun _ _ ↦ True) (fun _ ↦ True) (fun _ _ ↦ 0) (fun _ ↦ 0) (fun _ _ ↦ (0 : ℝ)) 0 0
    let lam := asynPDDual C Λ υ (fun _ x _ ↦ x) gradg g γ
      (fun _ _ ↦ True) (fun _ ↦ True) (fun _ _ ↦ 0) (fun _ ↦ 0) (fun _ _ ↦ (0 : ℝ)) 0 0
    let L_rep := gradMapLipRep 1 (maxSmooth L_f) M D (consSmoothNorm L_g) υ
    let c3_paper : ℝ → ℝ :=
      fun b ↦ 2 * 1 * (1 + 1 : ℝ) * M * (b ^ 2 * D + 1 * D * L_rep + 1 * M)
    IsBoundedResourceAlloc C Λ 𝒟 gradg (fun _ x _ ↦ x) g υ D M ∧
    IsSmoothStronglyConvexLocalObj C f (fun _ x ↦ x) L_f (fun _ ↦ 1) ∧
    IsConvexSmoothResourceCons C g gradg L_g ∧
    IsBoundedAsynDelay (n := 1) (fun _ _ ↦ 0) (fun _ ↦ 0) 1 ∧
    IsBoundedExecWindow (n := 1) (fun _ _ ↦ True) (fun _ ↦ True) 1 1 ∧
    IsSaddlePointOn (productSet C) Λ (regLagrangian υ f g) 0 0 ∧
    ∀ b : ℝ,
      -(∑ t ∈ Finset.Ico 0 1,
          γ (t + 1) * a1Term υ (fun _ x ↦ x) gradg g 0 0 (fun _ ↦ True) True (θ t) (lam t)) <
        -1 * strongMonoModulus υ (fun _ : Fin 1 ↦ 1) * γ 1 * wError (θ 0) (lam 0) 0 0 +
          c3_paper b * γ 1 ^ 2 := by
  dsimp only
  set υ : ℝ := 1
  set D : ℝ := 1
  set M : ℝ := 2
  set C : Fin 1 → Set (EuclideanSpace ℝ (Fin 1)) := fun _ ↦ {x | x 0 ∈ Set.Icc 0 1}
  set Λ : Set (DualVec 1) := {lam | lam 0 ∈ Set.Icc 0 1}
  set 𝒟 : ∀ _i : Fin 1, Measure ℝ := fun _ ↦ Measure.dirac 0
  set gradf : Fin 1 → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := fun _ x ↦ x
  set gradℓ : ∀ _i : Fin 1, EuclideanSpace ℝ (Fin 1) → ℝ → EuclideanSpace ℝ (Fin 1) :=
    fun _ x _ ↦ x
  set g : Fin 1 → EuclideanSpace ℝ (Fin 1) → ℝ := fun _ x ↦ x 0
  set gradg : Fin 1 → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := fun _ _ ↦
    WithLp.toLp 2 fun _ ↦ 1
  set L_f : Fin 1 → ℝ := fun _ ↦ 1
  set L_g : Fin 1 → ℝ := fun _ ↦ 0
  have hA1 : IsBoundedResourceAlloc C Λ 𝒟 gradg gradℓ g υ D M :=
    unitBox_isBoundedResourceAlloc (by norm_num [υ]) (by norm_num [υ])
  have hA5 : IsBoundedAsynDelay (n := 1) (fun _ _ ↦ 0) (fun _ ↦ 0) 1 :=
    ⟨by omega, fun _ ↦ ⟨fun _ ↦ le_of_lt zero_lt_one, le_of_lt zero_lt_one⟩⟩
  have hA6 : IsBoundedExecWindow (n := 1) (fun _ _ ↦ True) (fun _ ↦ True) 1 1 :=
    ⟨by omega, by omega, fun k ↦ ⟨fun _ ↦ by simp, by simp⟩⟩
  have hsaddle := zero_isSaddlePointOn_unitQuad υ (C := C) (Λ := Λ) (by norm_num [υ])
    (fun θ hθ ↦ (hθ 0).1) (fun lam hlam j ↦ by fin_cases j; exact hlam.1)
  refine ⟨hA1, unitQuad_isSmoothStronglyConvex C, linearCons_isConvexSmooth 1 C, hA5, hA6,
    hsaddle, fun b ↦ ?_⟩
  simp only [Nat.Ico_zero_eq_range, Finset.range_one, Finset.sum_singleton, zero_add,
    asynPDPrimal_zero, asynPDDual_zero, a1Term_def, wError_def, sub_self, inner_zero_left,
    mul_zero, Finset.sum_const_zero, add_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, neg_zero, zero_add]
  have hL_nn : 0 ≤ gradMapLipRep 1 (maxSmooth L_f) M D (consSmoothNorm L_g) υ :=
    gradMapLipRep_nonneg _ _ _ _ _ _
  have hb_nn : 0 ≤ b ^ 2 := sq_nonneg b
  dsimp only [υ, D, M] at hL_nn ⊢
  nlinarith

end Lemma2AndLemma3Counterexamples

/-! ### Errata 3, 4 & 5: Lemma 4 (`\label{lem:aux}`), Unrolling, and Section IV -/

section Lemma4AndBenchmarkCounterexamples

/-- **Counterexample to printed Lemma 4 product limits (`\label{lem:aux}`, l. 775)**:
with `a = 1`, `p = 1`, `k = 7`, and `γ j = 4 / (3 + j)` (`γ 1 = 1 < 2 / a`), the sequence is
positive, non-increasing, and satisfies `γ (j - 1) / γ j ≤ 1 + (a / 2) * γ j` for all `j ≥ 2`,
yet the printed prefix product `∑ j ∈ Icc 1 7, γ j ^ 2 * ∏ l ∈ Icc 1 (j - 1), (1 - γ l * a)`
evaluates to `1 > 4 / 5 = (2 / a) * γ 7`. -/
theorem lemma4_product_limits_counterexample :
    let a : ℝ := 1
    let γ : ℕ → ℝ := fun j ↦ 4 / (3 + (j : ℝ))
    (∀ j, 1 ≤ j → 0 < γ j) ∧
    (∀ j l, 1 ≤ j → j ≤ l → γ l ≤ γ j) ∧
    (γ 1 < 2 / a) ∧
    (∀ j, 2 ≤ j → γ (j - 1) / γ j ≤ 1 + (a / 2) * γ j) ∧
    ((2 / a) * γ 7 <
      ∑ j ∈ Finset.Icc 1 7, γ j ^ 2 * ∏ l ∈ Finset.Icc 1 (j - 1), (1 - γ l * a)) := by
  dsimp only
  refine ⟨fun j _ ↦ by positivity, ?_, by norm_num, ?_, ?_⟩
  · intro j l _ hjl
    have hjl' : (j : ℝ) ≤ (l : ℝ) := Nat.cast_le.mpr hjl
    exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
  · intro j hj
    have hj' : (2 : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr hj
    have hcast : ((j - 1 : ℕ) : ℝ) = (j : ℝ) - 1 := by
      rw [Nat.cast_sub (show 1 ≤ j by omega), Nat.cast_one]
    rw [hcast]
    have h1 : 0 < 3 + ((j : ℝ) - 1) := by linarith
    have h2 : 0 < 3 + (j : ℝ) := by linarith
    rw [div_div_eq_mul_div, div_mul_eq_mul_div, div_div, div_le_iff₀ (by positivity)]
    have hmul : (4 * (3 + (j : ℝ))) * (3 + (j : ℝ)) ≤
        ((1 + 1 / 2 * (4 / (3 + (j : ℝ)))) * ((3 + ((j : ℝ) - 1)) * 4)) * (3 + (j : ℝ)) := by
      have hcancel : (4 / (3 + (j : ℝ))) * (3 + (j : ℝ)) = 4 := div_mul_cancel₀ _ h2.ne'
      have hpos : 0 ≤ (j : ℝ) + 1 := by positivity
      nlinarith
    exact le_of_mul_le_mul_right hmul h2
  · have hIcc7 : Finset.Icc (1 : ℕ) 7 = {1, 2, 3, 4, 5, 6, 7} := by decide
    have hIcc2 : Finset.Icc (1 : ℕ) (3 - 1) = {1, 2} := by decide
    have hIcc3 : Finset.Icc (1 : ℕ) (4 - 1) = {1, 2, 3} := by decide
    have hIcc4 : Finset.Icc (1 : ℕ) (5 - 1) = {1, 2, 3, 4} := by decide
    have hIcc5 : Finset.Icc (1 : ℕ) (6 - 1) = {1, 2, 3, 4, 5} := by decide
    have hIcc6 : Finset.Icc (1 : ℕ) (7 - 1) = {1, 2, 3, 4, 5, 6} := by decide
    simp [hIcc7, hIcc2, hIcc3, hIcc4, hIcc5, hIcc6]
    norm_num

/-- **Counterexample to abstract scalar unrolling when `1 / a < γ_win 1 < 2 / a`
(`main_cdc.tex` ll. 695–712)**:
without the strong-monotonicity iterate bound `a² E_max ≤ C` used in `window_unroll_bound_two`,
a nonnegative sequence `E : ℕ → ℝ` (`E 0 = 4, E 1 = 0, E 2 = 0, E 3 = 361/100, E (q + 4) = 0`)
with `a = 1, C = 1` and constant step size `γ_win j = 19/10 < 2 / a` satisfies
`E (q + 1) ≤ (1 - a * γ_win (q + 1)) * E q + C * γ_win (q + 1) ^ 2` for every `q : ℕ`, yet
`(∏ j ∈ Icc 1 3, (1 - a * γ_win j)) * E 0 + (2 * C / a) * γ_win 3 = 884/1000 < 361/100 = E 3`. -/
theorem theorem1_unroll_neg_factor_counterexample :
    let a : ℝ := 1
    let C : ℝ := 1
    let γ_win : ℕ → ℝ := fun _ ↦ 19 / 10
    let E : ℕ → ℝ := fun q ↦ if q = 0 then 4 else if q = 3 then 361 / 100 else 0
    (∀ q, 0 ≤ E q) ∧
    (∀ j, 1 ≤ j → 0 < γ_win j) ∧
    (∀ j l, 1 ≤ j → j ≤ l → γ_win l ≤ γ_win j) ∧
    (γ_win 1 < 2 / a) ∧
    (∀ j, 2 ≤ j → γ_win (j - 1) / γ_win j ≤ 1 + (a / 2) * γ_win j) ∧
    (∀ q, E (q + 1) ≤ (1 - a * γ_win (q + 1)) * E q + C * γ_win (q + 1) ^ 2) ∧
    ((∏ j ∈ Finset.Icc 1 3, (1 - a * γ_win j)) * E 0 + (2 * C / a) * γ_win 3 < E 3) := by
  dsimp only
  refine ⟨fun q ↦ by split_ifs <;> norm_num, fun _ _ ↦ by norm_num, fun _ _ _ _ ↦ le_rfl,
    by norm_num, fun _ _ ↦ by norm_num, ?_, ?_⟩
  · intro q
    rcases q with _ | _ | _ | _ | q <;> norm_num
  · have hIcc3 : Finset.Icc (1 : ℕ) 3 = {1, 2, 3} := by decide
    rw [hIcc3]
    norm_num

/-- **Section IV dual-optimum discrepancy (`\label{sec:simu}`, ll. 743, 746)**:
the reported dual optimum `λ⋆ = 11.62` (`l. 746`) lies outside the dual constraint set
`Λ = [0, 10]` (`l. 743`). -/
theorem section4_dual_optimum_outside_lambda :
    let Λ : Set (DualVec 1) := {lam | lam 0 ∈ Set.Icc 0 10}
    let lamStar : DualVec 1 := WithLp.toLp 2 fun _ ↦ (1162 / 100 : ℝ)
    lamStar ∉ Λ := by
  dsimp only [Set.mem_ofPred_eq, Set.mem_Icc]
  norm_num

end Lemma4AndBenchmarkCounterexamples

end Papers.arxiv_2509_01172
