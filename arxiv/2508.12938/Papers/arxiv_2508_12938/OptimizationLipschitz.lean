module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sawan Bhattacharyya, Turbasu Chatterjee,
   Pankaj Agrawal, Prasenjit Deb, "Modified security analysis of device-independent quantum key
   distribution with random key basis", arXiv:2508.12938 (v1), https://arxiv.org/abs/2508.12938.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_12938.FrobeniusCalculus

import Mathlib.Analysis.Calculus.MeanValue

/-!
# Regularized Frobenius Objective: Optimality, Repaired Theorem 2, and Theorem 3

Appendix Section 6 (`Lemmas 8–9`, repaired `Theorem 2`, `Theorem 3`, `eqn5.52n`, and MVT derivative
bound `eqn1643`–`eqn1648`) of `arXiv:2508.12938v1`.
-/

public section
noncomputable section
open scoped ComplexOrder InnerProductSpace Kronecker Matrix Topology
namespace Papers.arxiv_2508_12938

/-! ### 1. Lemma 8 (Repaired Optimality) and Lemma 9 (Secant-Line Identity `eqn5.38n`–`eqn5.39n`) -/
section OptimalityAndSecant
open scoped Matrix.Norms.Frobenius
variable {𝕜 dA dB : Type*} [RCLike 𝕜] [Fintype dA] [Fintype dB] [DecidableEq dB]

private lemma re_frob_inner_real_smul_right {m n : Type*} [Fintype m] [Fintype n] (r : ℝ)
    (A B : Matrix m n 𝕜) : RCLike.re ⟪A, r • B⟫_𝕜 = r * RCLike.re ⟪A, B⟫_𝕜 := by
  rw [← inner_conj_symm, RCLike.conj_re, RCLike.real_smul_eq_coe_smul (K := 𝕜),
    Matrix.frobenius_inner_smul_left, RCLike.conj_ofReal, ← RCLike.real_smul_eq_coe_mul,
    RCLike.smul_re, ← inner_conj_symm, RCLike.conj_re]

/-- **Lemma 8 (Existence and uniqueness of minimizer)**. -/
theorem lemma8_existsUnique_minimizer {K : Set (Matrix (dA × dB) (dA × dB) 𝕜)}
    (hKne : K.Nonempty) (hKc : IsCompact K) (hKconv : Convex ℝ K)
    {lam mu : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1) (hmu : 0 < mu)
    (P0 P1 : Fin 2 → Matrix dA dA 𝕜) :
    ∃! ρStar : Matrix (dA × dB) (dA × dB) 𝕜,
      ρStar ∈ K ∧ ∀ ρ ∈ K, frobPinchingObj lam mu P0 P1 ρStar ≤ frobPinchingObj lam mu P0 P1 ρ := by
  obtain ⟨ρStar, hρStar, hmin⟩ := hKc.exists_isMinOn hKne
    (lemma4_contDiff_frobPinchingObj lam mu P0 P1).continuous.continuousOn
  refine ⟨ρStar, ⟨hρStar, fun ρ hρ ↦ hmin hρ⟩, fun ρ' ⟨hρ', hmin'⟩ ↦ ?_⟩; by_contra hne
  have hmid := (lemma5_strongConvexOn_frobPinchingObj (mu := mu) hKconv h0 h1 P0 P1).2
    hρStar hρ' (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have hge1 : frobPinchingObj lam mu P0 P1 ρStar ≤
      frobPinchingObj lam mu P0 P1 ((1 / 2 : ℝ) • ρStar + (1 / 2 : ℝ) • ρ') :=
    hmin (hKconv hρStar hρ' (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num))
  have heq := le_antisymm (hmin hρ') (hmin' ρStar hρStar)
  have hdrop : 0 < (1 / 2 : ℝ) * (1 / 2) * (mu / 2 * ‖ρStar - ρ'‖ ^ 2) :=
    by have : 0 < ‖ρStar - ρ'‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hne)); positivity
  simp only [smul_eq_mul] at hmid; linarith
/-- **Lemma 8 (Repaired constrained variational inequality)**. -/
theorem lemma8_variational_ineq [DecidableEq dA] {K : Set (Matrix (dA × dB) (dA × dB) 𝕜)}
    (hKconv : Convex ℝ K) (lam mu : ℝ) {P0 P1 : Fin 2 → Matrix dA dA 𝕜}
    (hP0 : IsBinaryProjMeas P0) (hP1 : IsBinaryProjMeas P1)
    {ρStar : Matrix (dA × dB) (dA × dB) 𝕜} (hρStar : ρStar ∈ K)
    (hmin : ∀ ρ ∈ K, frobPinchingObj lam mu P0 P1 ρStar ≤ frobPinchingObj lam mu P0 P1 ρ) :
    ∀ ρ ∈ K, 0 ≤ RCLike.re ⟪frobPinchingGrad lam mu P0 P1 ρStar, ρ - ρStar⟫_𝕜 := by
  intro ρ hρ; let G := frobPinchingGrad lam mu P0 P1 ρStar
  let C := frobPinchingObj lam mu P0 P1 (ρ - ρStar)
  have hline : ∀ t ∈ Set.Ioo (0 : ℝ) 1, 0 ≤ t * RCLike.re ⟪G, ρ - ρStar⟫_𝕜 + t ^ 2 * C := by
    intro t ht; have hmem := hKconv hρStar hρ (sub_nonneg.mpr ht.2.le) ht.1.le (by ring)
    have htay := frobPinchingObj_eq_taylor lam mu hP0 hP1 ((1 - t) • ρStar + t • ρ) ρStar
    rw [show (1 - t) • ρStar + t • ρ - ρStar = t • (ρ - ρStar) by
        rw [sub_smul, one_smul, smul_sub]; abel, re_frob_inner_real_smul_right] at htay
    have hquad : frobPinchingObj lam mu P0 P1 (t • (ρ - ρStar)) = t ^ 2 * C := by
      simp only [frobPinchingObj_def, pinchingChannel_smul, ← smul_sub, norm_smul, Real.norm_eq_abs,
        mul_pow, sq_abs]; dsimp [C]; rw [frobPinchingObj_def]; ring
    rw [hquad] at htay; linarith [hmin _ hmem]
  by_contra hneg; push Not at hneg; let d := -RCLike.re ⟪G, ρ - ρStar⟫_𝕜
  let t : ℝ := min (1 / 2) (d / (2 * (|C| + 1)))
  have ht0 : 0 < t := lt_min (by norm_num) (div_pos (by linarith) (by positivity))
  have hpos := hline t ⟨ht0, lt_of_le_of_lt (min_le_left _ _) (by norm_num)⟩
  have hC_le : t * C ≤ t * (|C| + 1) := by gcongr; linarith [le_abs_self C]
  have h1 : t * (|C| + 1) ≤ d / 2 := (mul_le_mul_of_nonneg_right (min_le_right _ _)
    (by positivity)).trans_eq (by field_simp [show |C| + 1 ≠ 0 by positivity])
  nlinarith
/-- **Lemma 8 (Interior case, `eqn1475`)**: if `ρStar ∈ interior K`, `frobPinchingGrad ... = 0`. -/
theorem lemma8_grad_eq_zero_of_mem_interior [DecidableEq dA]
    {K : Set (Matrix (dA × dB) (dA × dB) 𝕜)} (hKconv : Convex ℝ K) (lam mu : ℝ)
    {P0 P1 : Fin 2 → Matrix dA dA 𝕜} (hP0 : IsBinaryProjMeas P0) (hP1 : IsBinaryProjMeas P1)
    {ρStar : Matrix (dA × dB) (dA × dB) 𝕜} (hint : ρStar ∈ interior K)
    (hmin : ∀ ρ ∈ K, frobPinchingObj lam mu P0 P1 ρStar ≤ frobPinchingObj lam mu P0 P1 ρ) :
    frobPinchingGrad lam mu P0 P1 ρStar = 0 := by
  let G := frobPinchingGrad lam mu P0 P1 ρStar
  have hvi := lemma8_variational_ineq hKconv lam mu hP0 hP1 (interior_subset hint) hmin
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hint)
  by_contra hG; have hGn : 0 < ‖G‖ := norm_pos_iff.mpr hG
  let t : ℝ := r / (2 * ‖G‖); have ht : 0 < t := div_pos hr (by positivity)
  have h0 := hvi (ρStar - t • G) (hball (by
    rw [Metric.mem_ball, dist_eq_norm, show ρStar - t • G - ρStar = (-t) • G by
      rw [neg_smul]; abel, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos ht]
    dsimp [t]; rw [show r / (2 * ‖G‖) * ‖G‖ = r / 2 by field_simp [hGn.ne']]; linarith))
  rw [sub_sub_cancel_left, ← neg_smul, re_frob_inner_real_smul_right] at h0
  change 0 ≤ -t * RCLike.re ⟪G, G⟫_𝕜 at h0; rw [← norm_sq_eq_re_inner (𝕜 := 𝕜) G] at h0
  nlinarith [sq_pos_of_pos hGn]
/-- Concrete Lemma 8 instantiation on any nonempty CHSH density-matrix slice. -/
theorem lemma8_chshSlice_existsUnique_minimizer
    (M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) 𝕜) (S : ℝ)
    (hKne : {ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) 𝕜 |
      ρ.IsDensityMatrix ∧ RCLike.re (ρ * M).trace = S}.Nonempty)
    {lam mu : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1) (hmu : 0 < mu) (φA : ℝ) :
    ∃! ρStar : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) 𝕜,
      (ρStar.IsDensityMatrix ∧ RCLike.re (ρStar * M).trace = S) ∧
        ∀ ρ, ρ.IsDensityMatrix → RCLike.re (ρ * M).trace = S →
          frobPinchingObj lam mu ![angleProj 𝕜 0, 1 - angleProj 𝕜 0]
              ![angleProj 𝕜 φA, 1 - angleProj 𝕜 φA] ρStar ≤
            frobPinchingObj lam mu ![angleProj 𝕜 0, 1 - angleProj 𝕜 0]
              ![angleProj 𝕜 φA, 1 - angleProj 𝕜 φA] ρ := by
  simpa only [Set.mem_ofPred_eq, and_imp] using
    lemma8_existsUnique_minimizer hKne (lemma6_isCompact_chshSlice M S)
      (lemma6_convex_chshSlice M S) h0 h1 hmu
      ![angleProj 𝕜 0, 1 - angleProj 𝕜 0] ![angleProj 𝕜 φA, 1 - angleProj 𝕜 φA]
/-- **Lemma 9 (Secant-line algebraic identity, `eqn5.39n`)**. -/
theorem lemma9_secant_line_eq {xa xb : ℝ} (hne : xa ≠ xb) (g : ℝ → ℝ) (t : ℝ) :
    let x := t * xa + (1 - t) * xb
    g xa + (g xb - g xa) / (xb - xa) * (x - xa) = t * g xa + (1 - t) * g xb := by
  have hxb : xb - xa ≠ 0 := sub_ne_zero.mpr hne.symm; field_simp [hxb]; ring
/-- **Lemma 9 (Convexity secant-line inequality, `eqn5.38n`–`eqn5.39n`)**. -/
theorem lemma9_convex_le_secant {I : Set ℝ} {g : ℝ → ℝ} (hg : ConvexOn ℝ I g)
    {xa xb : ℝ} (hxa : xa ∈ I) (hxb : xb ∈ I) (hne : xa ≠ xb) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    let x := t * xa + (1 - t) * xb
    g x ≤ g xa + (g xb - g xa) / (xb - xa) * (x - xa) := by
  intro x; dsimp only [x]; rw [lemma9_secant_line_eq hne g t]
  simpa only [smul_eq_mul] using hg.2 hxa hxb ht0 (sub_nonneg.mpr ht1) (by ring)
end OptimalityAndSecant

/-! ### 2. Repaired Theorem 2: Parametric Minimizer & Optimal-Value Lipschitz Continuity -/
section TheoremTwoLipschitz

/-- Strong monotonicity of `grad` from `μ`-strong convexity first-order inequalities (`eqn2`). -/
theorem strongMono_of_strongConvex_firstOrder {E P : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {K : Set E} {mu : ℝ} (g : E → P → ℝ) (grad : E → P → E)
    (hstrong : ∀ φ, ∀ x₁ ∈ K, ∀ x₂ ∈ K,
      g x₁ φ + ⟪grad x₁ φ, x₂ - x₁⟫_ℝ + (mu / 2) * ‖x₂ - x₁‖ ^ 2 ≤ g x₂ φ) :
    ∀ φ, ∀ x₁ ∈ K, ∀ x₂ ∈ K, mu * ‖x₁ - x₂‖ ^ 2 ≤ ⟪grad x₁ φ - grad x₂ φ, x₁ - x₂⟫_ℝ := by
  intro φ x₁ hx₁ x₂ hx₂
  have h12 := hstrong φ x₁ hx₁ x₂ hx₂; have h21 := hstrong φ x₂ hx₂ x₁ hx₁
  rw [← neg_sub x₁ x₂, inner_neg_right, norm_neg] at h12; rw [inner_sub_left]; linarith
/-- **Repaired Theorem 2 (Constrained variational-inequality form, `eqn4`–`eqn10`)**:
parametric minimizers `xStar : P → E` on `K` are `(L_φ / μ)`-Lipschitz continuous. -/
theorem theorem2_minimizer_lipschitz {E P : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [PseudoMetricSpace P] {K : Set E} {mu Lφ : ℝ} (hmu : 0 < mu)
    {grad : E → P → E} {xStar : P → E} (hx_mem : ∀ φ, xStar φ ∈ K)
    (hmono : ∀ φ, ∀ x₁ ∈ K, ∀ x₂ ∈ K,
      mu * ‖x₁ - x₂‖ ^ 2 ≤ ⟪grad x₁ φ - grad x₂ φ, x₁ - x₂⟫_ℝ)
    (hlip : ∀ x ∈ K, ∀ φ₁ φ₂, ‖grad x φ₁ - grad x φ₂‖ ≤ Lφ * dist φ₁ φ₂)
    (hvi : ∀ φ, ∀ x ∈ K, 0 ≤ ⟪grad (xStar φ) φ, x - xStar φ⟫_ℝ) (φ₁ φ₂ : P) :
    ‖xStar φ₁ - xStar φ₂‖ ≤ (Lφ / mu) * dist φ₁ φ₂ := by
  let x₁ := xStar φ₁; let x₂ := xStar φ₂
  have h1 : ⟪grad x₁ φ₁, x₁ - x₂⟫_ℝ ≤ 0 := by
    have h := hvi φ₁ x₂ (hx_mem φ₂); rw [← neg_sub x₁ x₂, inner_neg_right] at h; linarith
  have h2 : 0 ≤ ⟪grad x₂ φ₂, x₁ - x₂⟫_ℝ := hvi φ₂ x₁ (hx_mem φ₁)
  have hm := hmono φ₂ x₁ (hx_mem φ₁) x₂ (hx_mem φ₂); rw [inner_sub_left] at hm
  have hdiff : mu * ‖x₁ - x₂‖ ^ 2 ≤ ⟪grad x₁ φ₂ - grad x₁ φ₁, x₁ - x₂⟫_ℝ := by
    rw [inner_sub_left]; linarith
  have hmain : mu * ‖x₁ - x₂‖ ^ 2 ≤ (Lφ * dist φ₁ φ₂) * ‖x₁ - x₂‖ :=
    hdiff.trans ((real_inner_le_norm _ _).trans (by
      gcongr; simpa only [dist_comm] using hlip x₁ (hx_mem φ₁) φ₂ φ₁))
  rcases eq_or_ne x₁ x₂ with heq | hne
  · have hL_nn := (norm_nonneg (grad x₁ φ₁ - grad x₁ φ₂)).trans (hlip x₁ (hx_mem φ₁) φ₁ φ₂)
    change ‖x₁ - x₂‖ ≤ (Lφ / mu) * dist φ₁ φ₂
    rw [heq, sub_self, norm_zero, show (Lφ / mu) * dist φ₁ φ₂ = (Lφ * dist φ₁ φ₂) / mu by ring]
    exact div_nonneg hL_nn hmu.le
  · have hpos : 0 < ‖x₁ - x₂‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
    have hmul : mu * ‖x₁ - x₂‖ ≤ Lφ * dist φ₁ φ₂ := by nlinarith [sq ‖x₁ - x₂‖]
    rw [div_mul_eq_mul_div, le_div_iff₀ hmu]; linarith
/-- **Repaired Theorem 2 (Interior / unconstrained `∇_x g = 0` form, `eqn5`)**. -/
theorem theorem2_minimizer_lipschitz_of_grad_eq_zero {E P : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [PseudoMetricSpace P] {K : Set E} {mu Lφ : ℝ} (hmu : 0 < mu)
    {grad : E → P → E} {xStar : P → E} (hx_mem : ∀ φ, xStar φ ∈ K)
    (hmono : ∀ φ, ∀ x₁ ∈ K, ∀ x₂ ∈ K,
      mu * ‖x₁ - x₂‖ ^ 2 ≤ ⟪grad x₁ φ - grad x₂ φ, x₁ - x₂⟫_ℝ)
    (hlip : ∀ x ∈ K, ∀ φ₁ φ₂, ‖grad x φ₁ - grad x φ₂‖ ≤ Lφ * dist φ₁ φ₂)
    (hgrad : ∀ φ, grad (xStar φ) φ = 0) (φ₁ φ₂ : P) :
    ‖xStar φ₁ - xStar φ₂‖ ≤ (Lφ / mu) * dist φ₁ φ₂ :=
  theorem2_minimizer_lipschitz hmu hx_mem hmono hlip
    (fun φ x _ ↦ by rw [hgrad φ, inner_zero_left]) φ₁ φ₂
/-- **Repaired Theorem 2 (Direct `μ`-strong convexity first-order form, `eqn2` + `eqn3`)**. -/
theorem theorem2_minimizer_lipschitz_of_strongConvex_firstOrder {E P : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [PseudoMetricSpace P] {K : Set E}
    {mu Lφ : ℝ} (hmu : 0 < mu) (g : E → P → ℝ) {grad : E → P → E} {xStar : P → E}
    (hx_mem : ∀ φ, xStar φ ∈ K)
    (hstrong : ∀ φ, ∀ x₁ ∈ K, ∀ x₂ ∈ K,
      g x₁ φ + ⟪grad x₁ φ, x₂ - x₁⟫_ℝ + (mu / 2) * ‖x₂ - x₁‖ ^ 2 ≤ g x₂ φ)
    (hlip : ∀ x ∈ K, ∀ φ₁ φ₂, ‖grad x φ₁ - grad x φ₂‖ ≤ Lφ * dist φ₁ φ₂)
    (hvi : ∀ φ, ∀ x ∈ K, 0 ≤ ⟪grad (xStar φ) φ, x - xStar φ⟫_ℝ) (φ₁ φ₂ : P) :
    ‖xStar φ₁ - xStar φ₂‖ ≤ (Lφ / mu) * dist φ₁ φ₂ :=
  theorem2_minimizer_lipschitz hmu hx_mem
    (strongMono_of_strongConvex_firstOrder g grad hstrong) hlip hvi φ₁ φ₂
/-- **Repaired Theorem 2 (Optimal-value Lipschitz continuity)**. -/
theorem theorem2_optimal_value_lipschitz {E P : Type*} [PseudoMetricSpace P] {K : Set E} {L₀ : ℝ}
    {g : E → P → ℝ} {xStar : P → E} (hx_mem : ∀ φ, xStar φ ∈ K)
    (hmin : ∀ φ, ∀ x ∈ K, g (xStar φ) φ ≤ g x φ)
    (hlip : ∀ x ∈ K, ∀ φ₁ φ₂, |g x φ₁ - g x φ₂| ≤ L₀ * dist φ₁ φ₂) (φ₁ φ₂ : P) :
    |g (xStar φ₁) φ₁ - g (xStar φ₂) φ₂| ≤ L₀ * dist φ₁ φ₂ := by
  have h12 : g (xStar φ₁) φ₁ - g (xStar φ₂) φ₂ ≤ L₀ * dist φ₁ φ₂ := by
    linarith [hmin φ₁ (xStar φ₂) (hx_mem φ₂),
      (le_abs_self _).trans (hlip (xStar φ₂) (hx_mem φ₂) φ₁ φ₂)]
  have h21 : g (xStar φ₂) φ₂ - g (xStar φ₁) φ₁ ≤ L₀ * dist φ₁ φ₂ := by
    have hgl := (le_abs_self _).trans (hlip (xStar φ₁) (hx_mem φ₁) φ₂ φ₁)
    rw [dist_comm] at hgl; linarith [hmin φ₂ (xStar φ₁) (hx_mem φ₁)]
  exact abs_le.mpr ⟨by linarith, h12⟩
section FrobeniusInstantiation
open scoped Matrix.Norms.Frobenius
/-- **Theorem 2 instantiated on `frobPinchingObj`**: minimizer is `(2(1 - λ)/μ)`-Lipschitz. -/
theorem frobPinchingMinimizer_lipschitz_angle {𝕜 : Type*} [RCLike 𝕜]
    {K : Set (Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) 𝕜)} (hKconv : Convex ℝ K)
    (hKdens : ∀ ρ ∈ K, ρ.IsDensityMatrix) {lam mu : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1)
    (hmu : 0 < mu) {ρStar : ℝ → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) 𝕜}
    (hmem : ∀ φA, ρStar φA ∈ K)
    (hmin : ∀ φA, ∀ ρ ∈ K,
      frobPinchingObj lam mu ![angleProj 𝕜 0, 1 - angleProj 𝕜 0]
          ![angleProj 𝕜 φA, 1 - angleProj 𝕜 φA] (ρStar φA) ≤
        frobPinchingObj lam mu ![angleProj 𝕜 0, 1 - angleProj 𝕜 0]
          ![angleProj 𝕜 φA, 1 - angleProj 𝕜 φA] ρ)
    (φ₁ φ₂ : ℝ) : ‖ρStar φ₁ - ρStar φ₂‖ ≤ (2 * (1 - lam) / mu) * |φ₁ - φ₂| := by
  let : InnerProductSpace ℝ (Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) 𝕜) :=
    InnerProductSpace.rclikeToReal 𝕜 _
  have hP0 := isBinaryProjMeas_angleProj (𝕜 := 𝕜) 0
  have hP1 := fun φA ↦ isBinaryProjMeas_angleProj (𝕜 := 𝕜) φA
  simpa only [Real.dist_eq] using theorem2_minimizer_lipschitz_of_strongConvex_firstOrder hmu
    (fun ρ φA ↦ frobPinchingObj lam mu ![angleProj 𝕜 0, 1 - angleProj 𝕜 0]
      ![angleProj 𝕜 φA, 1 - angleProj 𝕜 φA] ρ)
    (grad := fun ρ φA ↦ frobPinchingGrad lam mu ![angleProj 𝕜 0, 1 - angleProj 𝕜 0]
      ![angleProj 𝕜 φA, 1 - angleProj 𝕜 φA] ρ) hmem
    (fun φA ρ₁ _ ρ₂ _ ↦ by rw [real_inner_eq_re_inner 𝕜]; exact
      lemma5_frobPinchingObj_strong_first_order h0 h1 hP0 (hP1 φA) ρ₂ ρ₁)
    (fun ρ hρ φa φb ↦ by rw [Real.dist_eq]; exact
      lemma7_frobPinchingGrad_lipschitz_angle_of_isDensityMatrix h1 mu (hKdens ρ hρ) φa φb)
    (fun φA ρ hρ ↦ by rw [real_inner_eq_re_inner 𝕜]; exact
      lemma8_variational_ineq hKconv lam mu hP0 (hP1 φA) (hmem φA) (hmin φA) ρ hρ) φ₁ φ₂
/-- **Theorem 2 optimal-value instantiation on `frobPinchingObj`**: `2(1 - λ)`-Lipschitz. -/
theorem frobPinchingOptVal_lipschitz_angle {𝕜 : Type*} [RCLike 𝕜]
    {K : Set (Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) 𝕜)} (hKdens : ∀ ρ ∈ K, ρ.IsDensityMatrix)
    {lam : ℝ} (h1 : lam ≤ 1) (mu : ℝ)
    {ρStar : ℝ → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) 𝕜} (hmem : ∀ φA, ρStar φA ∈ K)
    (hmin : ∀ φA, ∀ ρ ∈ K,
      frobPinchingObj lam mu ![angleProj 𝕜 0, 1 - angleProj 𝕜 0]
          ![angleProj 𝕜 φA, 1 - angleProj 𝕜 φA] (ρStar φA) ≤
        frobPinchingObj lam mu ![angleProj 𝕜 0, 1 - angleProj 𝕜 0]
          ![angleProj 𝕜 φA, 1 - angleProj 𝕜 φA] ρ)
    (φ₁ φ₂ : ℝ) :
    |frobPinchingObj lam mu ![angleProj 𝕜 0, 1 - angleProj 𝕜 0]
        ![angleProj 𝕜 φ₁, 1 - angleProj 𝕜 φ₁] (ρStar φ₁) -
      frobPinchingObj lam mu ![angleProj 𝕜 0, 1 - angleProj 𝕜 0]
        ![angleProj 𝕜 φ₂, 1 - angleProj 𝕜 φ₂] (ρStar φ₂)| ≤ (2 * (1 - lam)) * |φ₁ - φ₂| := by
  simpa only [Real.dist_eq] using theorem2_optimal_value_lipschitz
    (g := fun ρ φA ↦ frobPinchingObj lam mu ![angleProj 𝕜 0, 1 - angleProj 𝕜 0]
      ![angleProj 𝕜 φA, 1 - angleProj 𝕜 φA] ρ) hmem hmin
    (fun ρ hρ φa φb ↦ by rw [Real.dist_eq]; exact
      frobPinchingObj_lipschitz_angle_of_isDensityMatrix h1 mu (hKdens ρ hρ) φa φb) φ₁ φ₂
end FrobeniusInstantiation
end TheoremTwoLipschitz

/-! ### 3. Theorem 3 & Pessimistic Error Bounds (`lines 1515–1650`, `eqn5.39`–`eqn5.56n`) -/
section TheoremThreeAndPessimisticError

/-- Attainment of supremum and infimum (`eqn5.41`–`eqn5.42`) on `[c - ε₀, c + ε₀]`. -/
theorem exists_isGreatest_isLeast_on_segment {f : ℝ → ℝ} {c ε₀ : ℝ} (hε : 0 ≤ ε₀)
    (hf : ContinuousOn f (Set.Icc (c - ε₀) (c + ε₀))) :
    (∃ M : ℝ, IsGreatest (f '' Set.Icc (c - ε₀) (c + ε₀)) M) ∧
      (∃ m : ℝ, IsLeast (f '' Set.Icc (c - ε₀) (c + ε₀)) m) := by
  have hne : (Set.Icc (c - ε₀) (c + ε₀)).Nonempty := ⟨c, by linarith, by linarith⟩
  obtain ⟨xMax, hxMax, hMax⟩ := isCompact_Icc.exists_isMaxOn hne hf
  obtain ⟨xMin, hxMin, hMin⟩ := isCompact_Icc.exists_isMinOn hne hf
  exact ⟨⟨f xMax, Set.mem_image_of_mem f hxMax, fun _ ⟨x, hx, h⟩ ↦ h ▸ hMax hx⟩,
    ⟨f xMin, Set.mem_image_of_mem f hxMin, fun _ ⟨x, hx, h⟩ ↦ h ▸ hMin hx⟩⟩
/-- **Theorem 3 (Strict interior bound)** on `[c - ε₀, c + ε₀]` (`0 < ε₀`). -/
theorem theorem3_strictMono_or_strictAnti_deviation_lt_endpoints {f : ℝ → ℝ} {c ε₀ : ℝ}
    (hε : 0 < ε₀) (hmono : StrictMonoOn f (Set.Icc (c - ε₀) (c + ε₀)) ∨
      StrictAntiOn f (Set.Icc (c - ε₀) (c + ε₀)))
    {φ : ℝ} (hφ : φ ∈ Set.Ioo (c - ε₀) (c + ε₀)) :
    |f φ - f c| < max |f (c - ε₀) - f c| |f (c + ε₀) - f c| := by
  have hc : c ∈ Set.Icc (c - ε₀) (c + ε₀) := ⟨by linarith, by linarith⟩
  have hl : c - ε₀ ∈ Set.Icc (c - ε₀) (c + ε₀) := ⟨le_rfl, by linarith⟩
  have hr : c + ε₀ ∈ Set.Icc (c - ε₀) (c + ε₀) := ⟨by linarith, le_rfl⟩
  have hφI : φ ∈ Set.Icc (c - ε₀) (c + ε₀) := ⟨hφ.1.le, hφ.2.le⟩
  rcases hmono with hm | ha
  · rcases lt_trichotomy φ c with hlt | rfl | hgt
    · have h1 := hm hl hφI hφ.1; have h2 := hm hφI hc hlt
      exact lt_max_of_lt_left (by rw [abs_of_neg (by linarith), abs_of_neg (by linarith)]; linarith)
    · have h1 := hm hc hr (by linarith); rw [sub_self, abs_zero]
      exact lt_max_of_lt_right (abs_pos.mpr (sub_ne_zero.mpr h1.ne'))
    · have h1 := hm hc hφI hgt; have h2 := hm hφI hr hφ.2
      exact lt_max_of_lt_right
        (by rw [abs_of_pos (by linarith), abs_of_pos (by linarith)]; linarith)
  · rcases lt_trichotomy φ c with hlt | rfl | hgt
    · have h1 := ha hl hφI hφ.1; have h2 := ha hφI hc hlt
      exact lt_max_of_lt_left (by rw [abs_of_pos (by linarith), abs_of_pos (by linarith)]; linarith)
    · have h1 := ha hc hr (by linarith); rw [sub_self, abs_zero]
      exact lt_max_of_lt_right (abs_pos.mpr (sub_ne_zero.mpr h1.ne))
    · have h1 := ha hc hφI hgt; have h2 := ha hφI hr hφ.2
      exact lt_max_of_lt_right
        (by rw [abs_of_neg (by linarith), abs_of_neg (by linarith)]; linarith)
/-- **Theorem 3 (Endpoint attainment for monotone/antitone functions)**. -/
theorem theorem3_monotone_sup_deviation_eq_endpoints {f : ℝ → ℝ} {c ε₀ : ℝ} (hε : 0 ≤ ε₀)
    (hmono : MonotoneOn f (Set.Icc (c - ε₀) (c + ε₀)) ∨
      AntitoneOn f (Set.Icc (c - ε₀) (c + ε₀))) :
    (∀ φ ∈ Set.Icc (c - ε₀) (c + ε₀),
        |f φ - f c| ≤ max |f (c - ε₀) - f c| |f (c + ε₀) - f c|) ∧
      sSup ((fun φ ↦ |f φ - f c|) '' Set.Icc (c - ε₀) (c + ε₀)) =
        max |f (c - ε₀) - f c| |f (c + ε₀) - f c| := by
  have hl : c - ε₀ ∈ Set.Icc (c - ε₀) (c + ε₀) := ⟨le_rfl, by linarith⟩
  have hr : c + ε₀ ∈ Set.Icc (c - ε₀) (c + ε₀) := ⟨by linarith, le_rfl⟩
  have hle : ∀ φ ∈ Set.Icc (c - ε₀) (c + ε₀),
      |f φ - f c| ≤ max |f (c - ε₀) - f c| |f (c + ε₀) - f c| := by
    intro φ hφ; rcases hmono with hm | ha
    · have h1 := hm hl hφ hφ.1; have h2 := hm hφ hr hφ.2; rw [abs_le]
      exact ⟨by linarith [neg_le_abs (f (c - ε₀) - f c),
          le_max_left |f (c - ε₀) - f c| |f (c + ε₀) - f c|],
        by linarith [le_abs_self (f (c + ε₀) - f c),
          le_max_right |f (c - ε₀) - f c| |f (c + ε₀) - f c|]⟩
    · have h1 := ha hl hφ hφ.1; have h2 := ha hφ hr hφ.2; rw [abs_le]
      exact ⟨by linarith [neg_le_abs (f (c + ε₀) - f c),
          le_max_right |f (c - ε₀) - f c| |f (c + ε₀) - f c|],
        by linarith [le_abs_self (f (c - ε₀) - f c),
          le_max_left |f (c - ε₀) - f c| |f (c + ε₀) - f c|]⟩
  refine ⟨hle, le_antisymm (csSup_le ⟨|f (c - ε₀) - f c|, Set.mem_image_of_mem _ hl⟩
      (by rintro _ ⟨φ, hφ, rfl⟩; exact hle φ hφ)) ?_⟩
  have hBdd : BddAbove ((fun φ ↦ |f φ - f c|) '' Set.Icc (c - ε₀) (c + ε₀)) :=
    ⟨max |f (c - ε₀) - f c| |f (c + ε₀) - f c|, fun _ ⟨φ, hφ, h⟩ ↦ h ▸ hle φ hφ⟩
  exact max_le (le_csSup hBdd (Set.mem_image_of_mem _ hl))
    (le_csSup hBdd (Set.mem_image_of_mem _ hr))
/-- **Unconditional pessimistic error bound (`eqn5.52n`)**. -/
theorem pessimistic_error_le_lipschitz {f : ℝ → ℝ} {c ε₀ L : ℝ} (hL : 0 ≤ L) (hε : 0 ≤ ε₀)
    (hf : ∀ φ ∈ Set.Icc (c - ε₀) (c + ε₀), |f φ - f c| ≤ L * |φ - c|) :
    (∀ φ ∈ Set.Icc (c - ε₀) (c + ε₀), |f φ - f c| ≤ L * ε₀) ∧
      sSup ((fun φ ↦ |f φ - f c|) '' Set.Icc (c - ε₀) (c + ε₀)) ≤ L * ε₀ := by
  have hpt : ∀ φ ∈ Set.Icc (c - ε₀) (c + ε₀), |f φ - f c| ≤ L * ε₀ := fun φ hφ ↦ (hf φ hφ).trans
    (mul_le_mul_of_nonneg_left (abs_le.mpr ⟨by linarith [hφ.1], by linarith [hφ.2]⟩) hL)
  exact ⟨hpt, csSup_le ⟨|f c - f c|, Set.mem_image_of_mem _ ⟨by linarith, by linarith⟩⟩
    (by rintro _ ⟨φ, hφ, rfl⟩; exact hpt φ hφ)⟩
/-- **Repaired MVT derivative bound (`eqn1643`–`eqn1648`, repairing `eqn5.56n`)**. -/
theorem pessimistic_error_le_sup_abs_deriv {f : ℝ → ℝ} {c ε₀ L : ℝ} (hε : 0 ≤ ε₀)
    (hf : ∀ x ∈ Set.Icc (c - ε₀) (c + ε₀), DifferentiableAt ℝ f x)
    (hderiv : ∀ x ∈ Set.Icc (c - ε₀) (c + ε₀), |deriv f x| ≤ L) :
    (∀ φ ∈ Set.Icc (c - ε₀) (c + ε₀), |f φ - f c| ≤ L * ε₀) ∧
      sSup ((fun φ ↦ |f φ - f c|) '' Set.Icc (c - ε₀) (c + ε₀)) ≤ L * ε₀ := by
  have hc : c ∈ Set.Icc (c - ε₀) (c + ε₀) := ⟨by linarith, by linarith⟩
  exact pessimistic_error_le_lipschitz ((abs_nonneg (deriv f c)).trans (hderiv c hc)) hε fun φ hφ ↦
    by simpa only [Real.norm_eq_abs] using
      (convex_Icc (c - ε₀) (c + ε₀)).norm_image_sub_le_of_norm_deriv_le hf
        (fun x hx ↦ by simpa only [Real.norm_eq_abs] using hderiv x hx) hc hφ
end TheoremThreeAndPessimisticError

end Papers.arxiv_2508_12938
end
