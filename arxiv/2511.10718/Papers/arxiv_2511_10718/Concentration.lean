module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniele Bracale, Moulinath Banerjee, Cong
   Shi, Yuekai Sun, "Online Price Competition under Generalized Linear Demands",
   arXiv:2511.10718 (v1), https://arxiv.org/abs/2511.10718. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2511_10718.Defs

import PaperLib.Probability.SelfNormalized.PredictableDesign
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Papers.arxiv_2511_10718.GameAndNoise
import Papers.arxiv_2511_10718.TechnicalLemmas

/-!
# GLM Parameter Concentration and Anytime UCB Best-Response Gap Bound

Formalization of Lemma B.1 (`\label{prop_SW_GLM_concentration}`, `main.tex:572-589, 676-775`),
Proposition 4.2 (`\label{prop_SW_GLM_anytime_upper}`, `main.tex:440-443, 527-673`), and the
Gaussian counterexample refuting `confRadiusLiteral` when $0 < L_{\mu_i} < 1$
(see `Papers/arxiv_2511_10718/README.md`, `## Formalization Notes`).
-/

public section

open Filter Finset Matrix MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal MatrixOrder Topology

namespace Papers.arxiv_2511_10718

/-! ### 1. Surrogate Jacobian and Fundamental Theorem of Calculus (`main.tex:696-721`) -/

section SurrogateJacobian
variable {N : ℕ}

/-- Jacobian matrix $J_i^{(t)}(\boldsymbol{\theta})$ of $g_i^{(t)}$ (`main.tex:696`). -/
noncomputable def surrogateJacobian (muDeriv : ℝ → ℝ) (p : ℕ → (Fin N → ℝ)) (lam : ℝ) (t : ℕ)
    (theta : Fin N → ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  (∑ s ∈ Finset.Icc 1 t, muDeriv (innerVec (p s) theta) • Matrix.vecMulVec (p s) (p s)) +
    lam • (1 : Matrix (Fin N) (Fin N) ℝ)

/-- Unfolding formula for `surrogateJacobian`. -/
lemma surrogateJacobian_def (muDeriv : ℝ → ℝ) (p : ℕ → (Fin N → ℝ)) (lam : ℝ) (t : ℕ)
    (theta : Fin N → ℝ) : surrogateJacobian muDeriv p lam t theta = (∑ s ∈ Finset.Icc 1 t,
      muDeriv (innerVec (p s) theta) • Matrix.vecMulVec (p s) (p s)) +
      lam • (1 : Matrix (Fin N) (Fin N) ℝ) := by rfl

/-- Integrated Jacobian $G_i^{(t)}(\theta_1, \theta_2)$ (`main.tex:708`). -/
noncomputable def integratedSurrogateJacobian (muDeriv : ℝ → ℝ) (p : ℕ → (Fin N → ℝ))
    (lam : ℝ) (t : ℕ) (theta1 theta2 : Fin N → ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun j k ↦ ∫ u in (0 : ℝ)..1,
    surrogateJacobian muDeriv p lam t (fun r ↦ u * theta1 r + (1 - u) * theta2 r) j k

/-- Unfolding formula for `integratedSurrogateJacobian`. -/
lemma integratedSurrogateJacobian_def (muDeriv : ℝ → ℝ) (p : ℕ → (Fin N → ℝ)) (lam : ℝ) (t : ℕ)
    (theta1 theta2 : Fin N → ℝ) : integratedSurrogateJacobian muDeriv p lam t theta1 theta2 =
      Matrix.of fun j k ↦ ∫ u in (0 : ℝ)..1, surrogateJacobian muDeriv p lam t
        (fun r ↦ u * theta1 r + (1 - u) * theta2 r) j k := by rfl

private lemma continuous_innerVec_seg (p0 theta1 theta2 : Fin N → ℝ) :
    Continuous (fun u : ℝ ↦ innerVec p0 (fun r ↦ u * theta1 r + (1 - u) * theta2 r)) := by
  simp only [innerVec_def]; exact continuous_finsetSum _ fun _ _ ↦ by fun_prop

private lemma integral_sum_mul_const_add {t : ℕ} {f : ℕ → ℝ → ℝ} (c : ℕ → ℝ) (lam : ℝ)
    (hf : ∀ s, Continuous (f s)) : (∫ u in (0 : ℝ)..1, (∑ s ∈ Finset.Icc 1 t, f s u * c s) +
      lam) = (∑ s ∈ Finset.Icc 1 t, (∫ u in (0 : ℝ)..1, f s u) * c s) + lam := by
  have hsum : IntervalIntegrable (fun u ↦ ∑ s ∈ Finset.Icc 1 t, f s u * c s) volume 0 1 :=
    (continuous_finsetSum _ fun s _ ↦ (hf s).mul continuous_const).intervalIntegrable 0 1
  rw [intervalIntegral.integral_add hsum intervalIntegrable_const,
    intervalIntegral.integral_finsetSum fun s _ ↦ ((hf s).intervalIntegrable 0 1).mul_const _,
    intervalIntegral.integral_const, sub_zero, one_smul]
  simp only [intervalIntegral.integral_mul_const]

/-- **FTC for the surrogate score map (`\eqref{eq_g_t_G_t}`, `main.tex:713`)**. -/
theorem surrogateMap_sub_eq_integratedJacobian_mulVec {mu : ℝ → ℝ} (hmu : ContDiff ℝ 1 mu)
    (p : ℕ → (Fin N → ℝ)) (lam : ℝ) (t : ℕ) (theta1 theta2 : Fin N → ℝ) :
    surrogateMap mu p lam t theta1 - surrogateMap mu p lam t theta2 =
      (integratedSurrogateJacobian (deriv mu) p lam t theta1 theta2).mulVec
        (theta1 - theta2) := by
  ext j; let γ : ℝ → (Fin N → ℝ) := fun u r ↦ u * theta1 r + (1 - u) * theta2 r
  have hftc : ∀ s, mu (innerVec (p s) theta1) - mu (innerVec (p s) theta2) =
      (∫ u in (0 : ℝ)..1, deriv mu (innerVec (p s) (γ u))) *
        ∑ k : Fin N, p s k * (theta1 k - theta2 k) := fun s ↦ by
    have hinn : ∀ u, HasDerivAt (fun x ↦ innerVec (p s) (γ x)) (∑ k : Fin N, p s k *
        (theta1 k - theta2 k)) u := fun u ↦ (by ext x; simp [innerVec_def] : (∑ k : Fin N,
      fun x ↦ p s k * γ x k) = fun x ↦ innerVec (p s) (γ x)) ▸ (HasDerivAt.sum fun k _ ↦ by
      simpa using ((((hasDerivAt_id u).mul_const _).add (((hasDerivAt_id u).const_sub 1).mul_const
        _)).congr_deriv (by ring) : HasDerivAt (fun x ↦ γ x k) (theta1 k - theta2 k) u).const_mul
        (p s k))
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ ↦ (hmu.differentiable
      one_ne_zero).differentiableAt.hasDerivAt.comp u (hinn u)) (((hmu.continuous_deriv
      le_rfl).comp (continuous_innerVec_seg (p s) theta1 theta2)).intervalIntegrable 0
      1 |>.mul_const _)
    rw [intervalIntegral.integral_mul_const] at h; simpa only [Function.comp_apply, γ, one_mul,
      sub_zero, sub_self, zero_mul, add_zero, zero_add] using h.symm
  simp only [Pi.sub_apply, surrogateMap_apply, Matrix.mulVec, dotProduct,
    integratedSurrogateJacobian_def, Matrix.of_apply, surrogateJacobian_def, Matrix.add_apply,
    Matrix.sum_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, Matrix.one_apply, smul_eq_mul,
    mul_ite, mul_one, mul_zero]
  rw [Finset.sum_congr rfl fun k _ ↦ congrArg (· * (theta1 k - theta2 k))
    (integral_sum_mul_const_add (f := fun s u ↦ deriv mu (innerVec (p s) (γ u)))
      (fun s ↦ p s j * p s k) _ fun s ↦ (hmu.continuous_deriv le_rfl).comp
      (continuous_innerVec_seg (p s) theta1 theta2))]
  simp only [add_mul, Finset.sum_add_distrib, Finset.sum_mul, ite_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  rw [Finset.sum_comm, add_sub_add_comm, ← Finset.sum_sub_distrib, ← mul_sub]; simp_rw [← sub_mul]
  congr 1; refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [hftc s, Finset.mul_sum, Finset.sum_mul]; exact Finset.sum_congr rfl fun k _ ↦ by ring

/-- **Loewner lower bound and positive definiteness of `integratedSurrogateJacobian`
(`\eqref{eq_G_t}`, `main.tex:720`)**. -/
theorem integratedSurrogateJacobian_loewner {muDeriv : ℝ → ℝ} (hcont : Continuous muDeriv)
    (p : ℕ → (Fin N → ℝ)) {lam cMu bTheta bP : ℝ} (hlam : 0 < lam) (hcMu : 0 < cMu) (t : ℕ)
    (hp : ∀ s ∈ Finset.Icc 1 t, euclNorm (p s) ≤ bP) {theta1 theta2 : Fin N → ℝ}
    (hθ1 : euclNorm theta1 ≤ bTheta) (hθ2 : euclNorm theta2 ≤ bTheta)
    (hcurv : ∀ u ∈ Set.Icc (-bTheta * bP) (bTheta * bP), cMu ≤ muDeriv u) :
    ((integratedSurrogateJacobian muDeriv p lam t theta1 theta2) -
        cMu • designMatrix p lam cMu t).PosSemidef ∧
      (integratedSurrogateJacobian muDeriv p lam t theta1 theta2).PosDef := by
  let γ : ℝ → (Fin N → ℝ) := fun u r ↦ u * theta1 r + (1 - u) * theta2 r
  let G := integratedSurrogateJacobian muDeriv p lam t theta1 theta2
  let M := cMu • designMatrix p lam cMu t
  let w : ℕ → ℝ := fun s ↦ ∫ u in (0 : ℝ)..1, (muDeriv (innerVec (p s) (γ u)) - cMu)
  have hGM_eq : G - M = ∑ s ∈ Finset.Icc 1 t, w s • Matrix.vecMulVec (p s) (p s) := by
    ext j k
    simp only [G, integratedSurrogateJacobian_def, M, designMatrix_def, smul_add, Finset.smul_sum,
      smul_smul, mul_div_cancel₀ _ hcMu.ne', Matrix.sub_apply, Matrix.of_apply, Matrix.add_apply,
      Matrix.sum_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, Matrix.one_apply, smul_eq_mul,
      surrogateJacobian_def]
    rw [integral_sum_mul_const_add (f := fun s u ↦ muDeriv (innerVec (p s) fun r ↦ u * theta1 r +
        (1 - u) * theta2 r)) (fun s ↦ p s j * p s k) _ fun s ↦ hcont.comp
        (continuous_innerVec_seg (p s) theta1 theta2), add_sub_add_right_eq_sub,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun s _ ↦ ?_; dsimp only [w, γ]
    rw [← sub_mul, intervalIntegral.integral_sub (f := fun u ↦ muDeriv (innerVec (p s) fun r ↦
        u * theta1 r + (1 - u) * theta2 r)) ((hcont.comp (continuous_innerVec_seg (p s) theta1
      theta2)).intervalIntegrable 0 1) intervalIntegrable_const, intervalIntegral.integral_const,
      sub_zero, one_smul]
  have hw_nn : ∀ s ∈ Finset.Icc 1 t, 0 ≤ w s := fun s hs ↦
    intervalIntegral.integral_nonneg zero_le_one fun u hu ↦ sub_nonneg.mpr <| by
      have hγ_norm : euclNorm (γ u) ≤ bTheta := by
        rw [euclNorm_def, show toEucl (γ u) = u • toEucl theta1 + (1 - u) • toEucl theta2 by
          ext r; simp [γ]]
        refine (norm_add_le _ _).trans ?_; rw [norm_smul, norm_smul, Real.norm_of_nonneg hu.1,
          Real.norm_of_nonneg (sub_nonneg.mpr hu.2), ← euclNorm_def, ← euclNorm_def]
        nlinarith [hu.1, sub_nonneg.mpr hu.2]
      have habs := (abs_innerVec_le_mul_euclNorm (p s) (γ u)).trans
        (mul_le_mul (hp s hs) hγ_norm (euclNorm_nonneg _) ((euclNorm_nonneg _).trans (hp s hs)))
      exact hcurv _ ⟨by linarith [(abs_le.mp habs).1], by linarith [(abs_le.mp habs).2]⟩
  have hGM_herm : (G - M).IsHermitian := by
    change (G - M)ᵀ = G - M; rw [hGM_eq, Matrix.transpose_sum]
    exact Finset.sum_congr rfl fun s _ ↦ by ext j k; simp [Matrix.vecMulVec_apply, mul_comm]
  have hpsd := Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hGM_herm fun v ↦ by
    rw [hGM_eq, Matrix.sum_mulVec, dotProduct_sum]; refine Finset.sum_nonneg fun s hs ↦ ?_
    rw [Matrix.smul_mulVec, dotProduct_smul, star_trivial, smul_eq_mul, show v ⬝ᵥ
      (Matrix.vecMulVec (p s) (p s)).mulVec v = (v ⬝ᵥ p s) ^ 2 by
      simp only [dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply, Finset.mul_sum, Finset.sum_mul,
        sq]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring]
    exact mul_nonneg (hw_nn s hs) (sq_nonneg _)
  exact ⟨hpsd, by simpa only [M, add_sub_cancel] using
    ((designMatrix_posDef p hlam hcMu t).smul hcMu).add_posSemidef hpsd⟩

end SurrogateJacobian

/-! ### 2. Deterministic Revenue Estimation Error (`main.tex:725-762`) -/

section DeterministicBound
variable {N : ℕ}

private lemma invMatNorm_smul_pos {V : Matrix (Fin N) (Fin N) ℝ} (hV : V.PosDef) {c : ℝ}
    (hc : 0 < c) (v : Fin N → ℝ) : invMatNorm (c • V) v = (1 / Real.sqrt c) * invMatNorm V v := by
  let : Invertible c := invertibleOfNonzero hc.ne'
  rw [invMatNorm_def, invMatNorm_def, show (c • V)⁻¹ = c⁻¹ • V⁻¹ by
      simpa using Matrix.inv_smul V c (isUnit_iff_ne_zero.mpr hV.det_pos.ne'),
    Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, Real.sqrt_mul (inv_nonneg.mpr hc.le),
    Real.sqrt_inv, one_div]

private lemma abs_dotProduct_inv_le_invMatNorm {V : Matrix (Fin N) (Fin N) ℝ} (hV : V.PosDef)
    (u v : Fin N → ℝ) : |u ⬝ᵥ V⁻¹.mulVec v| ≤ invMatNorm V u * invMatNorm V v := by
  have hpos (a b : Fin N → ℝ) : a ⬝ᵥ V⁻¹.mulVec b ≤ invMatNorm V a * invMatNorm V b := by
    have hcomm : b ⬝ᵥ V⁻¹.mulVec a = a ⬝ᵥ V⁻¹.mulVec b := by
      rw [Matrix.dotProduct_mulVec, dotProduct_comm, ← Matrix.mulVec_transpose,
        show V⁻¹ᵀ = V⁻¹ by simpa [Matrix.IsHermitian] using hV.inv.isHermitian]
    have hsq := pow_le_pow_left₀ (invMatNorm_nonneg V _) (invMatNorm_triangle hV a b) 2
    rw [invMatNorm_sq hV, Matrix.mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add,
      hcomm, ← invMatNorm_sq hV a, ← invMatNorm_sq hV b] at hsq
    nlinarith [invMatNorm_nonneg V a, invMatNorm_nonneg V b]
  have hneg := hpos (-u) v; rw [neg_dotProduct, show (-u) = (-1 : ℝ) • u by ext k; simp,
    invMatNorm_smul, abs_neg, abs_one, one_mul] at hneg; exact abs_le.mpr ⟨by linarith, hpos u v⟩

/-- **Deterministic revenue estimation error bound (`main.tex:725-762`)**. -/
theorem abs_revenue_sub_plugin_le_deterministic {U : Fin N → Set ℝ} {pMin pMax : Fin N → ℝ}
    (B : BoundedParamSpace N) (link : SmoothLink N U)
    (hU : ∀ i, indexInterval (B.thetaSet i) (jointPriceSet pMin pMax) ⊆ U i)
    (hpMin : ∀ i, 0 ≤ pMin i) {lam : ℝ} (hlam : 0 < lam) {t : ℕ}
    {p : ℕ → (Fin N → ℝ)} (hp : ∀ s ∈ Finset.Icc 1 (t - 1), p s ∈ jointPriceSet pMin pMax)
    {y : ℕ → ℝ} {i : Fin N}
    (hcurv_ext : ∀ u ∈ Set.Icc (-B.thetaBound i * priceNormBound pMax)
      (B.thetaBound i * priceNormBound pMax),
      u ∉ indexInterval (B.thetaSet i) (jointPriceSet pMin pMax) → link.cMu i ≤ deriv (link.mu i) u)
    {thetaHat thetaTilde : Fin N → ℝ} (hmle : IsPenalizedMLE (link.mu i) p y lam t thetaHat)
    (hproj : IsProjectedEstimator (link.mu i) p lam (link.cMu i) (B.thetaBound i) t thetaHat
      thetaTilde) {q : Fin N → ℝ} (hq : q ∈ jointPriceSet pMin pMax) :
    |expectedRevenue link.mu B.thetaTrue i q - pluginRevenue (link.mu i) thetaTilde i q (q i)| ≤
      (2 * link.lMu i / link.cMu i) * q i * invMatNorm (designMatrix p lam (link.cMu i) (t - 1)) q
        * (invMatNorm (designMatrix p lam (link.cMu i) (t - 1)) (fun k ↦ ∑ s ∈ Finset.Icc 1
          (t - 1), (y s - link.mu i (innerVec (B.thetaTrue i) (p s))) * p s k) +
          B.thetaBound i * Real.sqrt (link.cMu i * lam)) := by
  let c := link.cMu i; let l := link.lMu i; let θ₀ := B.thetaTrue i; let Bθ := B.thetaBound i
  have hcMu := link.cMu_pos i; have hlMu := link.lMu_pos i
  obtain ⟨hproj_norm, hproj_min⟩ := isProjectedEstimator_iff.mp hproj
  have hqi_nn : 0 ≤ q i := (hpMin i).trans (mem_priceSet_iff.mp (mem_jointPriceSet_iff.mp hq i)).1
  have hmu_c1 : ContDiff ℝ 1 (link.mu i) := (show link.mu i = deriv (link.cumulant i) from
    funext (link.mu_eq_deriv i)) ▸ (link.cumulant_contDiff i).deriv'
  have hmu_lip : |link.mu i (innerVec θ₀ q) - link.mu i (innerVec thetaTilde q)| ≤
      l * |innerVec θ₀ q - innerVec thetaTilde q| := by
    simpa only [Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := link.mu i) (f' := deriv (link.mu i)) (s := Set.univ) (C := l)
      (fun _ _ ↦ (hmu_c1.differentiable one_ne_zero).differentiableAt.hasDerivAt.hasDerivWithinAt)
      (fun u _ ↦ by simpa [Real.norm_eq_abs, abs_of_nonneg (link.deriv_mu_nonneg i u)] using
        link.deriv_mu_le i u) convex_univ (Set.mem_univ _) (Set.mem_univ _)
  let G := integratedSurrogateJacobian (deriv (link.mu i)) p lam (t - 1) θ₀ thetaTilde
  let V := designMatrix p lam c (t - 1); have hV_pd := designMatrix_posDef p hlam hcMu (t - 1)
  obtain ⟨hG_loew, hG_pd⟩ := integratedSurrogateJacobian_loewner
    (hmu_c1.continuous_deriv le_rfl) p hlam hcMu (t - 1) (fun s hs ↦
      euclNorm_le_priceNormBound hpMin (hp s hs)) (B.thetaBound_spec i _ (B.thetaTrue_mem i))
    hproj_norm fun u hu ↦ by
      by_cases hidx : u ∈ indexInterval (B.thetaSet i) (jointPriceSet pMin pMax)
      · exact link.deriv_mu_ge_on i u (hU i hidx)
      · exact hcurv_ext u hu hidx
  let g0 := surrogateMap (link.mu i) p lam (t - 1) θ₀
  let gHat := surrogateMap (link.mu i) p lam (t - 1) thetaHat
  let gTilde := surrogateMap (link.mu i) p lam (t - 1) thetaTilde
  have hinner_eq : innerVec θ₀ q - innerVec thetaTilde q = q ⬝ᵥ G⁻¹.mulVec (g0 - gTilde) := by
    rw [← show θ₀ - thetaTilde = G⁻¹.mulVec (g0 - gTilde) by
        rw [surrogateMap_sub_eq_integratedJacobian_mulVec hmu_c1 p lam (t - 1) θ₀ thetaTilde,
          Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hG_pd.det_pos.ne'),
          Matrix.one_mulVec], innerVec_def, innerVec_def, ← Finset.sum_sub_distrib, dotProduct]
    exact Finset.sum_congr rfl fun k _ ↦ by simp only [Pi.sub_apply]; ring
  have hinv_le : ∀ v, invMatNorm G v ≤ (1 / Real.sqrt c) * invMatNorm V v := fun v ↦
    (invMatNorm_le_of_posDef_sub (hV_pd.smul hcMu) hG_loew v).trans_eq
      (invMatNorm_smul_pos hV_pd hcMu v)
  have hG_inv_cs : |q ⬝ᵥ G⁻¹.mulVec (g0 - gTilde)| ≤
      (1 / c) * invMatNorm V q * invMatNorm V (g0 - gTilde) :=
    (abs_dotProduct_inv_le_invMatNorm hG_pd q (g0 - gTilde)).trans ((mul_le_mul (hinv_le q)
      (hinv_le _) (invMatNorm_nonneg G _) (by positivity [invMatNorm_nonneg V q])).trans_eq
      (by field_simp; rw [Real.sq_sqrt hcMu.le]))
  have hproj_step : invMatNorm V (g0 - gTilde) ≤ 2 * invMatNorm V (g0 - gHat) := by
    have hneg : invMatNorm V (gHat - g0) = invMatNorm V (g0 - gHat) := by
      rw [show gHat - g0 = (-1 : ℝ) • (g0 - gHat) by ext k; simp, invMatNorm_smul, abs_neg,
        abs_one, one_mul]
    have hmin : invMatNorm V (gHat - gTilde) ≤ invMatNorm V (gHat - g0) :=
      hproj_min θ₀ (B.thetaBound_spec i _ (B.thetaTrue_mem i))
    have htri := (show g0 - gTilde = (gHat - gTilde) + (-1 : ℝ) • (gHat - g0) by ext k; simp) ▸
      invMatNorm_triangle hV_pd (gHat - gTilde) ((-1 : ℝ) • (gHat - g0))
    simp only [invMatNorm_smul, abs_neg, abs_one, one_mul] at htri; linarith
  let S : Fin N → ℝ := fun k ↦
    ∑ s ∈ Finset.Icc 1 (t - 1), (y s - link.mu i (innerVec θ₀ (p s))) * p s k
  have hscore_step : invMatNorm V (g0 - gHat) ≤ invMatNorm V S + Bθ * Real.sqrt (c * lam) := by
    have hdecomp : g0 - gHat = (-1 : ℝ) • S + lam • θ₀ := by
      ext k; have hmle_k := congrFun (isPenalizedMLE_iff.mp hmle) k
      simp only [g0, gHat, S, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        surrogateMap_apply] at hmle_k ⊢; rw [hmle_k]
      simp only [innerVec_def, sub_mul, Finset.sum_sub_distrib]; simp_rw [mul_comm (p _ _)]; ring
    have hlam_norm : lam * invMatNorm V θ₀ ≤ Bθ * Real.sqrt (c * lam) := (mul_le_mul_of_nonneg_left
      ((invMatNorm_designMatrix_le_euclNorm p hlam hcMu (t - 1) θ₀).trans (mul_le_mul_of_nonneg_left
        (B.thetaBound_spec i _ (B.thetaTrue_mem i)) (Real.sqrt_nonneg (c / lam)))) hlam.le).trans_eq
      (by rw [Real.sqrt_div hcMu.le, Real.sqrt_mul hcMu.le]; field_simp; rw [Real.sq_sqrt hlam.le])
    linarith [(hdecomp ▸ invMatNorm_triangle hV_pd _ _).trans_eq (by
      rw [invMatNorm_smul, invMatNorm_smul, abs_neg, abs_one, one_mul, abs_of_pos hlam])]
  rw [show expectedRevenue link.mu B.thetaTrue i q - pluginRevenue (link.mu i) thetaTilde i q
      (q i) = q i * (link.mu i (innerVec θ₀ q) - link.mu i (innerVec thetaTilde q)) by
    rw [expectedRevenue_def, pluginRevenue_def, Function.update_eq_self, show innerVec thetaTilde
      q = innerVec q thetaTilde by simp [innerVec_def, mul_comm]]; ring, abs_mul,
    abs_of_nonneg hqi_nn]
  refine (mul_le_mul_of_nonneg_left (hmu_lip.trans (mul_le_mul_of_nonneg_left (hinner_eq ▸
    hG_inv_cs.trans (mul_le_mul_of_nonneg_left (hproj_step.trans (mul_le_mul_of_nonneg_left
      hscore_step zero_le_two)) (by positivity [hcMu, invMatNorm_nonneg V q]))) hlMu.le))
    hqi_nn).trans_eq (by ring)

end DeterministicBound

/-! ### 3. High-Probability GLM Revenue Concentration (Lemma B.1, `main.tex:572-589`) -/

section ConcentrationLemma

private lemma confRadiusScaled_nonneg (N T s : ℕ) (lMu cMu bP lam delta : ℝ) :
    0 ≤ confRadiusScaled N T s lMu cMu bP lam delta := by rw [confRadiusScaled_def]; positivity

private lemma rhoScaled_nonneg {N T s : ℕ} {lMu cMu bTheta bP lam delta : ℝ}
    (hlMu : 0 ≤ lMu) (hcMu : 0 ≤ cMu) (hbTheta : 0 ≤ bTheta) :
    0 ≤ rhoScaled N T s lMu cMu bTheta bP lam delta := by
  have := confRadiusScaled_nonneg N T s lMu cMu bP lam delta; rw [rhoScaled_def]; positivity

/-- **Lemma B.1 (`\label{prop_SW_GLM_concentration}`, `main.tex:572-589`)**. -/
theorem revenue_concentration_scaled {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {N : ℕ} {U : Fin N → Set ℝ} {pMin pMax : Fin N → ℝ}
    (B : BoundedParamSpace N) (link : SmoothLink N U)
    (hU : ∀ i, indexInterval (B.thetaSet i) (jointPriceSet pMin pMax) ⊆ U i)
    (hpMin : ∀ i, 0 ≤ pMin i) (M : CanonicalExpFamilyModel N mΩ P link.cumulant B.thetaTrue)
    {thetaHat thetaTilde : ℕ → Ω → Fin N → (Fin N → ℝ)} {lam δ : ℝ} (hlam : 0 < lam)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (T : ℕ) (htraj : ∀ ω, IsPMLGLUCBTrajectory pMin pMax link.mu
      B.thetaBound link.cMu link.lMu lam δ T (fun t ↦ M.price t ω) (fun t i ↦ M.demand t i ω)
      (thetaHat · ω) (thetaTilde · ω)) (i : Fin N)
    (hcurv_ext : ∀ u ∈ Set.Icc (-B.thetaBound i * priceNormBound pMax)
      (B.thetaBound i * priceNormBound pMax),
      u ∉ indexInterval (B.thetaSet i) (jointPriceSet pMin pMax) →
      link.cMu i ≤ deriv (link.mu i) u) :
    P.real {ω | ∃ t ∈ Finset.Icc 1 T, ∃ q ∈ jointPriceSet pMin pMax, rhoScaled N T (t - 1)
      (link.lMu i) (link.cMu i) (B.thetaBound i) (priceNormBound pMax) lam δ * q i *
        invMatNorm (designMatrix (fun s ↦ M.price s ω) lam (link.cMu i) (t - 1)) q <
      |expectedRevenue link.mu B.thetaTrue i q - pluginRevenue (link.mu i) (thetaTilde t ω i) i q
        (q i)|} ≤ δ := by
  let x : ℕ → Ω → EuclideanSpace ℝ (Fin N) := fun s ω ↦ toEucl (M.price (s + 1) ω)
  let η : ℕ → Ω → ℝ := fun s ω ↦ demandNoise link.mu B.thetaTrue M.price M.demand (s + 1) i ω
  let bP := priceNormBound pMax; let c := link.cMu i; let l := link.lMu i
  have hcMu := link.cMu_pos i; have hlMu := link.lMu_pos i
  have htraj' := fun ω ↦ isPMLGLUCBTrajectory_iff.mp (htraj ω)
  have hx_meas : StronglyAdapted (M.augFilt i) x := fun s ↦ ((funext toEucl_def :
    toEucl = (EuclideanSpace.equiv (Fin N) ℝ).symm) ▸ (EuclideanSpace.equiv (Fin N)
      ℝ).symm.continuous).comp_stronglyMeasurable (M.price_succ_measurable i s)
  have hx_bound : ∀ s ω, ‖x s ω‖ ≤ bP := fun s ω ↦ by
    simpa only [x, ← euclNorm_def] using euclNorm_le_priceNormBound hpMin ((htraj' ω).1 (s + 1))
  let V₀ : Matrix (Fin N) (Fin N) ℝ := (lam / c) • (1 : Matrix (Fin N) (Fin N) ℝ)
  have hV₀ : V₀.PosDef := by
    rw [show V₀ = ridgeDesignPrecision (lam / c) 1 (fun _ ↦ 0) 0 by rw [ridgeDesignPrecision_zero]]
    exact ridgeDesignPrecision_posDef (div_pos hlam hcMu) 1 _ 0
  have hη : IsCondSubgaussian (M.augFilt i) P η (Real.sqrt l) := fun s ↦
    ⟨(demandNoise_stronglyMeasurable_augFilt link M i s).measurable, fun r ↦
      ⟨integrable_exp_demandNoise link M i s r, by
        simpa only [η, l, Real.sq_sqrt hlMu.le, mul_comm (r ^ 2)] using
          condExp_exp_demandNoise_augFilt_le link M i s r⟩⟩
  refine (measureReal_mono ?_ (measure_ne_top P _)).trans
    (measureReal_exists_selfNormDesignNormSq_ge_le hV₀ hx_meas hη (Real.sqrt_pos.mpr hlMu) hδ0)
  rintro ω ⟨t, ht, q, hq, hgt⟩; obtain ⟨ht1, htT⟩ := Finset.mem_Icc.mp ht
  have hdet := abs_revenue_sub_plugin_le_deterministic B link hU hpMin hlam
    (fun s _ ↦ (htraj' ω).1 s) hcurv_ext ((htraj' ω).2 t ht i).1 ((htraj' ω).2 t ht i).2.1 hq
  let V := designMatrix (fun s ↦ M.price s ω) lam c (t - 1)
  let S_vec : Fin N → ℝ := fun k ↦ ∑ s ∈ Finset.Icc 1 (t - 1),
    (M.demand s i ω - link.mu i (innerVec (B.thetaTrue i) (M.price s ω))) * M.price s ω k
  have hconf_lt : confRadiusScaled N T (t - 1) l c bP lam δ < invMatNorm V S_vec := by
    by_contra hle; push Not at hle
    have hfac : 0 ≤ (2 * l / c) * q i * invMatNorm V q := mul_nonneg (mul_nonneg (by positivity)
      ((hpMin i).trans (mem_priceSet_iff.mp (mem_jointPriceSet_iff.mp hq i)).1))
      (invMatNorm_nonneg V q)
    exact not_lt_of_ge ((mul_le_mul_of_nonneg_left (add_le_add hle le_rfl) hfac).trans_eq
      (by rw [rhoScaled_def]; ring)) (hgt.trans_le hdet)
  refine ⟨t - 1, ?_⟩
  have hS_eq : (selfNormWeightedSum x η (t - 1) ω).ofLp = S_vec := by
    ext k; simp only [selfNormWeightedSum_def, WithLp.ofLp_sum, WithLp.ofLp_smul,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul, S_vec, x, η, demandNoise_def, toEucl_apply]
    rw [← Finset.Ico_succ_right_eq_Icc, Finset.sum_Ico_eq_sum_range, Order.succ_eq_add_one,
      Nat.add_sub_cancel]; exact Finset.sum_congr rfl fun s _ ↦ by rw [add_comm 1 s]
  have hmat_eq : selfNormDesignMatrix V₀ x (t - 1) ω =
      ridgeDesignPrecision (lam / c) 1 (fun s ↦ x s ω) (t - 1) := by
    rw [selfNormDesignMatrix_def, ridgeDesignPrecision_def, inv_one, one_pow, one_smul]
  have hmat_eq0 : V₀ = ridgeDesignPrecision (lam / c) 1 (fun s ↦ x s ω) 0 := by
    rw [ridgeDesignPrecision_zero]
  have hnorm_sq : selfNormDesignNormSq (selfNormDesignMatrix V₀ x (t - 1) ω)
      (selfNormWeightedSum x η (t - 1) ω) = invMatNorm V S_vec ^ 2 := by
    rw [selfNormDesignNormSq_eq_dotProduct, hmat_eq,
      ← designMatrix_eq_ridgeDesignPrecision (fun s ↦ M.price s ω) lam c (t - 1), hS_eq,
      ← invMatNorm_sq (designMatrix_posDef _ hlam hcMu (t - 1))]
  let d := fun k ↦ (ridgeDesignPrecision (lam / c) 1 (fun s ↦ x s ω) k).det
  have hd := fun k ↦ det_ridgeDesignPrecision_pos (div_pos hlam hcMu) 1 (fun s ↦ x s ω) k
  have hlog_det : Real.log (d (t - 1) / d 0) ≤ (N : ℝ) * Real.log (1 + c * bP ^ 2 *
      ((t - 1 : ℕ) : ℝ) / ((N : ℝ) * lam)) := by
    have h := log_det_ridgeDesignPrecision_le (div_pos hlam hcMu) zero_lt_one (fun s _ ↦
      hx_bound s ω) (T := t - 1); rw [ellipticalInformationGain_def, Fintype.card_fin] at h
    refine h.trans_eq ?_; congr 2; dsimp only [c]; field_simp [hcMu.ne']
  have h1T : (1 : ℝ) ≤ (T : ℝ) := Nat.one_le_cast.mpr (ht1.trans htT)
  have hupper : 2 * l * Real.log (Real.sqrt (d (t - 1) / d 0) / δ) ≤
      confRadiusScaled N T (t - 1) l c bP lam δ ^ 2 := by
    rw [Real.log_div (Real.sqrt_pos.mpr (div_pos (hd _) (hd 0))).ne' hδ0.ne',
      Real.log_sqrt (div_pos (hd _) (hd 0)).le, confRadiusScaled_def, mul_pow, Real.sq_sqrt hlMu.le,
      Real.sq_sqrt (add_nonneg (mul_nonneg zero_le_two (Real.log_nonneg ((one_le_div hδ0).mpr
        (hδ1.le.trans h1T)))) (mul_nonneg (Nat.cast_nonneg N) (Real.log_nonneg
        (le_add_of_nonneg_right (by positivity))))), show 2 * l * (Real.log (d (t - 1) / d 0) / 2 -
        Real.log δ) = l * (2 * (-Real.log δ) + Real.log (d (t - 1) / d 0)) by ring]
    have hlog_le : -Real.log δ ≤ Real.log ((T : ℝ) / δ) := by
      simpa only [one_div, Real.log_inv] using Real.log_le_log (one_div_pos.mpr hδ0)
        (div_le_div_of_nonneg_right h1T hδ0.le)
    exact mul_le_mul_of_nonneg_left (by linarith) hlMu.le
  rw [Real.sq_sqrt hlMu.le, hmat_eq, hmat_eq0]
  calc 2 * l * Real.log (Real.sqrt (d (t - 1) / d 0) / δ)
      ≤ confRadiusScaled N T (t - 1) l c bP lam δ ^ 2 := hupper
    _ ≤ invMatNorm V S_vec ^ 2 :=
        (pow_lt_pow_left₀ hconf_lt (confRadiusScaled_nonneg _ _ _ _ _ _ _ _) two_ne_zero).le
    _ = selfNormDesignNormSq (ridgeDesignPrecision (lam / c) 1 (fun s ↦ x s ω) (t - 1))
          (selfNormWeightedSum x η (t - 1) ω) := by rw [← hmat_eq, hnorm_sq]

private lemma log_one_add_mul_le_of_one_le {M u : ℝ} (hM : 1 ≤ M) (hu : 0 ≤ u) :
    Real.log (1 + M * u) ≤ M * Real.log (1 + u) := by
  have hM_pos : 0 < M := zero_lt_one.trans_le hM
  have hgm := Real.geom_mean_le_arith_mean2_weighted (one_div_nonneg.mpr hM_pos.le)
    (sub_nonneg.mpr ((div_le_one hM_pos).mpr hM)) (by positivity : 0 ≤ 1 + M * u) zero_le_one
    (by ring)
  rw [Real.one_rpow, mul_one, show (1 / M) * (1 + M * u) + (1 - 1 / M) * 1 = 1 + u by
    field_simp [hM_pos.ne']; ring] at hgm
  have hlog := Real.log_le_log (Real.rpow_pos_of_pos (by positivity) _) hgm
  rwa [Real.log_rpow (by positivity), one_div, inv_mul_le_iff₀ hM_pos] at hlog

/-- When $L_{\mu_i} \ge 1$ and $c_{\mu_i} \le L_{\mu_i}$, `confRadiusScaled` is dominated by
`confRadiusLiteral`. -/
theorem confRadiusScaled_le_confRadiusLiteral {N T s : ℕ} {lMu cMu bP lam delta : ℝ}
    (hlMu : 1 ≤ lMu) (hcMu0 : 0 ≤ cMu) (hcMu : cMu ≤ lMu) (hlam : 0 < lam)
    (hdelta0 : 0 < delta) (hdeltaT : delta ≤ (T : ℝ)) :
    confRadiusScaled N T s lMu cMu bP lam delta ≤ confRadiusLiteral N T s lMu bP lam delta := by
  have hlMu_pos : 0 < lMu := zero_lt_one.trans_le hlMu
  let u : ℝ := bP ^ 2 * (s : ℝ) / ((N : ℝ) * lam); have hu_nn : 0 ≤ u := by positivity
  have hlog_u : Real.log (1 + cMu * bP ^ 2 * (s : ℝ) / ((N : ℝ) * lam)) ≤
      lMu * Real.log (1 + u) := by
    rw [show cMu * bP ^ 2 * (s : ℝ) / ((N : ℝ) * lam) = cMu * u by simp only [u]; ring]
    exact (Real.log_le_log (by linarith [mul_nonneg hcMu0 hu_nn])
      (by linarith [mul_le_mul_of_nonneg_right hcMu hu_nn])).trans
      (log_one_add_mul_le_of_one_le hlMu hu_nn)
  have hinner : 2 * Real.log ((T : ℝ) / delta) + (N : ℝ) * Real.log (1 + cMu * bP ^ 2 * (s : ℝ) /
      ((N : ℝ) * lam)) ≤ lMu * (2 * Real.log ((T : ℝ) / delta) + (N : ℝ) * Real.log (1 + u)) := by
    have h1 := le_mul_of_one_le_left (mul_nonneg zero_le_two
      (Real.log_nonneg ((one_le_div hdelta0).mpr hdeltaT))) hlMu
    have h2 := (mul_le_mul_of_nonneg_left hlog_u (Nat.cast_nonneg N)).trans_eq (by ring :
      (N : ℝ) * (lMu * Real.log (1 + u)) = lMu * ((N : ℝ) * Real.log (1 + u))); linarith
  rw [confRadiusScaled_def, confRadiusLiteral_def, ← Real.sqrt_mul hlMu_pos.le]
  exact (Real.sqrt_le_sqrt ((mul_le_mul_of_nonneg_left hinner hlMu_pos.le).trans_eq (by
    dsimp only [u]; ring : lMu * (lMu * (2 * Real.log ((T : ℝ) / delta) + (N : ℝ) * Real.log
    (1 + u))) = lMu ^ 2 * (2 * Real.log ((T : ℝ) / delta) + (N : ℝ) * Real.log (1 + bP ^ 2 *
    (s : ℝ) / ((N : ℝ) * lam)))))).trans_eq (by
    rw [Real.sqrt_mul (sq_nonneg lMu), Real.sqrt_sq hlMu_pos.le])

/-- Recovery of the literal Lemma B.1 concentration bound with `rhoLiteral` when $L_{\mu_i} \ge 1$
and $c_{\mu_i} \le L_{\mu_i}$. -/
theorem revenue_concentration_literal_of_one_le_lMu {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {N : ℕ} {U : Fin N → Set ℝ} {pMin pMax : Fin N → ℝ}
    (B : BoundedParamSpace N) (link : SmoothLink N U)
    (hU : ∀ i, indexInterval (B.thetaSet i) (jointPriceSet pMin pMax) ⊆ U i)
    (hpMin : ∀ i, 0 ≤ pMin i) (M : CanonicalExpFamilyModel N mΩ P link.cumulant B.thetaTrue)
    {thetaHat thetaTilde : ℕ → Ω → Fin N → (Fin N → ℝ)} {lam δ : ℝ} (hlam : 0 < lam)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (T : ℕ) (htraj : ∀ ω, IsPMLGLUCBTrajectory pMin pMax link.mu
      B.thetaBound link.cMu link.lMu lam δ T (fun t ↦ M.price t ω) (fun t i ↦ M.demand t i ω)
      (thetaHat · ω) (thetaTilde · ω)) (i : Fin N) (hlMu : 1 ≤ link.lMu i)
    (hcMu_le : link.cMu i ≤ link.lMu i)
    (hcurv_ext : ∀ u ∈ Set.Icc (-B.thetaBound i * priceNormBound pMax)
      (B.thetaBound i * priceNormBound pMax),
      u ∉ indexInterval (B.thetaSet i) (jointPriceSet pMin pMax) →
      link.cMu i ≤ deriv (link.mu i) u) :
    P.real {ω | ∃ t ∈ Finset.Icc 1 T, ∃ q ∈ jointPriceSet pMin pMax, rhoLiteral N T (t - 1)
      (link.lMu i) (link.cMu i) (B.thetaBound i) (priceNormBound pMax) lam δ * q i *
        invMatNorm (designMatrix (fun s ↦ M.price s ω) lam (link.cMu i) (t - 1)) q <
      |expectedRevenue link.mu B.thetaTrue i q - pluginRevenue (link.mu i) (thetaTilde t ω i) i q
        (q i)|} ≤ δ := by
  rcases Nat.eq_zero_or_pos T with rfl | hT
  · simp [hδ0.le]
  · refine (measureReal_mono ?_ (measure_ne_top P _)).trans
      (revenue_concentration_scaled B link hU hpMin M hlam hδ0 hδ1 T htraj i hcurv_ext)
    rintro ω ⟨t, ht, q, hq, hgt⟩; refine ⟨t, ht, q, hq, lt_of_le_of_lt ?_ hgt⟩
    have hcr := confRadiusScaled_le_confRadiusLiteral (N := N) (T := T) (s := t - 1)
      (bP := priceNormBound pMax) hlMu (link.cMu_pos i).le hcMu_le hlam hδ0
      (hδ1.le.trans (Nat.one_le_cast.mpr hT)); rw [rhoScaled_def, rhoLiteral_def]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (add_le_add hcr le_rfl) (by positivity [link.lMu_pos i, link.cMu_pos i]))
      ((hpMin i).trans (mem_priceSet_iff.mp (mem_jointPriceSet_iff.mp hq i)).1))
      (invMatNorm_nonneg _ _)

/-- **Counterexample refuting `confRadiusLiteral` when $0 < L_{\mu_i} < 1$ (see `README.md`)**:
for $N = 1$, $T = 1$, $L_{\mu_1} = c_{\mu_1} = \lambda = 1 / 16$, $B_p = 1$, $\delta = 1 / 100$,
$p^{(1)} = (1)$, and $\eta_1^{(1)} \sim \mathcal{N}(0, 1 / 16)$,
$\lVert S_1^{(1)} \rVert_{V_1^{(1),-1}} = |\omega| / \sqrt{2}$ exceeds `confRadiusLiteral` with
probability $> \delta$. -/
theorem exists_confRadiusLiteral_counterexample :
    (1 / 100 : ℝ) < (gaussianReal 0 (1 / 16 : ℝ≥0)).real
      {ω : ℝ | confRadiusLiteral 1 1 1 (1 / 16) 1 (1 / 16) (1 / 100) <
        invMatNorm (designMatrix (fun _ ↦ ![1]) (1 / 16) (1 / 16) 1) ![ω]} := by
  have hlog_lt : ∀ {a : ℝ} {k : ℕ}, 0 < a → a < (8 / 3 : ℝ) ^ k → Real.log a < k :=
    fun {a k} ha hak ↦ (Real.log_lt_iff_lt_exp ha).mpr <| hak.trans_le <| by
      simpa [← Real.exp_nat_mul] using pow_le_pow_left₀ (by norm_num)
        ((by norm_num : (8 / 3 : ℝ) ≤ 2.7182818283).trans Real.exp_one_gt_d9.le) k
  have hconf_le : confRadiusLiteral 1 1 1 (1 / 16) 1 (1 / 16) (1 / 100) ≤ 1 / 4 := by
    rw [confRadiusLiteral_def]; norm_num
    have h1 := hlog_lt (a := 100) (k := 5) (by norm_num) (by norm_num)
    have h2 := hlog_lt (a := 17) (k := 3) (by norm_num) (by norm_num)
    norm_num at h1 h2; linarith [(Real.sqrt_le_sqrt (by linarith :
      2 * Real.log 100 + Real.log 17 ≤ 4 ^ 2)).trans_eq (Real.sqrt_sq (by norm_num))]
  have hmat_inv : (designMatrix (fun _ ↦ (![1] : Fin 1 → ℝ)) (1 / 16) (1 / 16) 1)⁻¹ =
      Matrix.of fun _ _ ↦ (1 / 2 : ℝ) := by
    rw [show designMatrix (fun _ ↦ (![1] : Fin 1 → ℝ)) (1 / 16) (1 / 16) 1 = Matrix.of fun _ _ ↦
      (2 : ℝ) by rw [designMatrix_def]; ext i j; fin_cases i; fin_cases j; simp; norm_num]
    refine Matrix.inv_eq_right_inv ?_; ext i j; fin_cases i; fin_cases j; simp [Matrix.mul_apply]
  have hnorm_val : ∀ ω : ℝ, invMatNorm (designMatrix (fun _ ↦ (![1] : Fin 1 → ℝ)) (1 / 16)
      (1 / 16) 1) ![ω] = |ω| / Real.sqrt 2 := fun ω ↦ by
    rw [invMatNorm_def, hmat_inv, show (![ω] : Fin 1 → ℝ) ⬝ᵥ (Matrix.of fun _ _ ↦
      (1 / 2 : ℝ)).mulVec ![ω] = ω ^ 2 / 2 by simp [dotProduct, Matrix.mulVec]; ring,
      Real.sqrt_div (sq_nonneg ω), Real.sqrt_sq_eq_abs]
  let I1 : Set ℝ := Set.Icc (2 / 5) (7 / 10); let I2 : Set ℝ := Set.Icc (-7 / 10) (-2 / 5)
  have hsub : I1 ∪ I2 ⊆ {ω : ℝ | confRadiusLiteral 1 1 1 (1 / 16) 1 (1 / 16) (1 / 100) <
      invMatNorm (designMatrix (fun _ ↦ ![1]) (1 / 16) (1 / 16) 1) ![ω]} := fun ω hω ↦ by
    change confRadiusLiteral 1 1 1 (1 / 16) 1 (1 / 16) (1 / 100) < _; rw [hnorm_val]
    have habs : (2 / 5 : ℝ) ≤ |ω| := hω.elim (fun h ↦ h.1.trans (le_abs_self ω))
      (fun h ↦ (by linarith [h.2] : (2 / 5 : ℝ) ≤ -ω).trans (neg_le_abs ω))
    linarith [(by norm_num : (4 / 15 : ℝ) = (2 / 5) / (3 / 2)).trans_le (div_le_div₀
      (by norm_num) habs (Real.sqrt_pos.mpr zero_lt_two) ((Real.sqrt_le_sqrt
      (by norm_num : (2 : ℝ) ≤ (3 / 2) ^ 2)).trans_eq (Real.sqrt_sq (by norm_num))))]
  have hpdf_lb : ∀ x ∈ I1 ∪ I2, (4 / 165 : ℝ) ≤ gaussianPDFReal 0 (1 / 16 : ℝ≥0) x := fun x hx ↦ by
    rw [gaussianPDFReal_def]; simp only [sub_zero]
    have hpref : (4 / 3 : ℝ) ≤ (Real.sqrt (2 * Real.pi * (1 / 16)))⁻¹ := (by norm_num :
      (4 / 3 : ℝ) = (3 / 4 : ℝ)⁻¹).symm ▸ inv_anti₀ (Real.sqrt_pos.mpr (by positivity))
      ((Real.sqrt_le_sqrt (by linarith [Real.pi_le_four] : 2 * Real.pi * (1 / 16) ≤
        (3 / 4) ^ 2)).trans_eq (Real.sqrt_sq (by norm_num)))
    have he4 : Real.exp 4 ≤ 55 := by
      have hp := pow_le_pow_left₀ (Real.exp_pos 1).le
        (Real.exp_one_lt_d9.le.trans (by norm_num : (2.7182818286 : ℝ) ≤ 68 / 25)) 4
      rw [← Real.exp_nat_mul] at hp; norm_num at hp; linarith
    have hexp4 : (55 : ℝ)⁻¹ ≤ Real.exp (-x ^ 2 / (2 * (1 / 16))) :=
      ((inv_anti₀ (Real.exp_pos 4) he4).trans_eq (Real.exp_neg 4).symm).trans
        (Real.exp_le_exp.mpr (by
          have : x ^ 2 ≤ 49 / 100 := by rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> nlinarith
          norm_num; linarith))
    exact (by norm_num : (4 / 165 : ℝ) = (4 / 3) * (55 : ℝ)⁻¹).trans_le
      (mul_le_mul hpref hexp4 (by norm_num) (by positivity))
  have hmeas_union : (gaussianReal 0 (1 / 16 : ℝ≥0)).real (I1 ∪ I2) ≥ 4 / 275 := by
    have hmono : ENNReal.ofReal (4 / 165) * volume (I1 ∪ I2) ≤ ∫⁻ x in I1 ∪ I2, gaussianPDF 0
        (1 / 16 : ℝ≥0) x := (setLIntegral_const (I1 ∪ I2) (ENNReal.ofReal (4 / 165))).symm.trans_le
      (setLIntegral_mono' (measurableSet_Icc.union measurableSet_Icc) fun x hx ↦ by
        rw [gaussianPDF_def]; exact ENNReal.ofReal_le_ofReal (hpdf_lb x hx))
    rw [← gaussianReal_apply 0 (by norm_num), measure_union (Set.disjoint_left.mpr fun _ h1 h2 ↦
      by linarith [h1.1, h2.2]) measurableSet_Icc, Real.volume_Icc, Real.volume_Icc,
      ← ENNReal.ofReal_add (by norm_num) (by norm_num), show (7 / 10 - 2 / 5 : ℝ) +
      (-2 / 5 - -7 / 10) = 3 / 5 by norm_num, ← ENNReal.ofReal_mul (by norm_num)] at hmono
    have hto := ENNReal.toReal_mono (measure_ne_top _ _) hmono
    rw [ENNReal.toReal_ofReal (by norm_num), ← Measure.real] at hto; linarith
  linarith [measureReal_mono hsub (measure_ne_top (gaussianReal 0 (1 / 16 : ℝ≥0)) _)]

private noncomputable def ceA : ℝ := 19 / 20

private noncomputable def ceG (x : ℝ) : ℝ :=
  x * Real.arctan (1000 * x) - (1 / 2000 : ℝ) * Real.log (1 + (1000 * x) ^ 2)

private noncomputable def ceFk (x : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (x ^ 2 - 1 / 1000 ^ 2) * Real.arctan (1000 * x) -
    (x / 2000) * Real.log (1 + (1000 * x) ^ 2) + x / 2000

private noncomputable def ceCumulant (u : ℝ) : ℝ :=
  u ^ 2 / 2 + 10 * u - (1 / Real.pi) * (ceFk (u + ceA) - ceFk (u - ceA))

private noncomputable def ceMu (u : ℝ) : ℝ :=
  u + 10 - (1 / Real.pi) * (ceG (u + ceA) - ceG (u - ceA))

private lemma ceG_even (x : ℝ) : ceG (-x) = ceG x := by
  simp only [ceG, mul_neg, Real.arctan_neg, neg_mul, neg_neg, neg_sq]

private lemma hasDerivAt_ceG (x : ℝ) : HasDerivAt ceG (Real.arctan (1000 * x)) x := by
  have hlin : HasDerivAt (fun y : ℝ ↦ 1000 * y) 1000 x := by
    simpa using (hasDerivAt_id x).const_mul (1000 : ℝ)
  have h1 : HasDerivAt (fun y : ℝ ↦ y * Real.arctan (1000 * y))
      (1 * Real.arctan (1000 * x) + x * (1 / (1 + (1000 * x) ^ 2) * 1000)) x :=
    (hasDerivAt_id x).mul hlin.arctan
  have hpos : 0 < 1 + (1000 * x) ^ 2 := by positivity
  have h2 : HasDerivAt (fun y : ℝ ↦ (1 / 2000 : ℝ) * Real.log (1 + (1000 * y) ^ 2))
      ((1 / 2000 : ℝ) * ((2 * (1000 * x) ^ 1 * 1000) / (1 + (1000 * x) ^ 2))) x :=
    ((((hlin.pow 2).const_add 1).log hpos.ne').const_mul (1 / 2000 : ℝ))
  exact (h1.sub h2).congr_deriv (by field_simp [hpos.ne']; ring)

private lemma hasDerivAt_ceFk (x : ℝ) : HasDerivAt ceFk (ceG x) x := by
  have hlin : HasDerivAt (fun y : ℝ ↦ 1000 * y) 1000 x := by
    simpa using (hasDerivAt_id x).const_mul (1000 : ℝ)
  have hp : HasDerivAt
      (fun y : ℝ ↦ (1 / 2 : ℝ) * (y ^ 2 - 1 / 1000 ^ 2) * Real.arctan (1000 * y))
      (((1 / 2 : ℝ) * (2 * x ^ 1)) * Real.arctan (1000 * x) +
        (1 / 2 : ℝ) * (x ^ 2 - 1 / 1000 ^ 2) * (1 / (1 + (1000 * x) ^ 2) * 1000)) x :=
    ((((hasDerivAt_pow 2 x).sub_const _).const_mul (1 / 2 : ℝ)).mul hlin.arctan)
  have hpos : 0 < 1 + (1000 * x) ^ 2 := by positivity
  have hl : HasDerivAt (fun y : ℝ ↦ (y / 2000) * Real.log (1 + (1000 * y) ^ 2))
      ((1 / 2000 : ℝ) * Real.log (1 + (1000 * x) ^ 2) +
        (x / 2000) * ((2 * (1000 * x) ^ 1 * 1000) / (1 + (1000 * x) ^ 2))) x :=
    (((hasDerivAt_id x).div_const 2000).mul
      (((hlin.pow 2).const_add 1).log hpos.ne')).congr_deriv (by simp)
  have hx : HasDerivAt (fun y : ℝ ↦ y / 2000) (1 / 2000) x := (hasDerivAt_id x).div_const 2000
  exact ((hp.sub hl).add hx).congr_deriv (by rw [ceG]; field_simp [hpos.ne']; ring)

private lemma hasDerivAt_ceCumulant (u : ℝ) : HasDerivAt ceCumulant (ceMu u) u := by
  have h1 : HasDerivAt (fun y : ℝ ↦ y ^ 2 / 2 + 10 * y) (u + 10) u := by
    have hsq : HasDerivAt (fun y : ℝ ↦ y ^ 2 / 2) ((2 * u ^ 1) / 2) u :=
      (hasDerivAt_pow 2 u).div_const 2
    have hlin : HasDerivAt (fun y : ℝ ↦ 10 * y) 10 u := by
      simpa using (hasDerivAt_id u).const_mul (10 : ℝ)
    exact (hsq.add hlin).congr_deriv (by ring)
  have h2 : HasDerivAt (fun y : ℝ ↦ (1 / Real.pi) * (ceFk (y + ceA) - ceFk (y - ceA)))
      ((1 / Real.pi) * (ceG (u + ceA) - ceG (u - ceA))) u := by
    have ha := (hasDerivAt_ceFk (u + ceA)).comp u ((hasDerivAt_id u).add_const ceA)
    have hb := (hasDerivAt_ceFk (u - ceA)).comp u ((hasDerivAt_id u).sub_const ceA)
    exact ((ha.sub hb).const_mul (1 / Real.pi)).congr_deriv (by simp)
  exact (h1.sub h2).congr_deriv (by rw [ceMu])

private lemma hasDerivAt_ceMu (u : ℝ) :
    HasDerivAt ceMu (1 - (1 / Real.pi) *
      (Real.arctan (1000 * (u + ceA)) - Real.arctan (1000 * (u - ceA)))) u := by
  have h1 : HasDerivAt (fun y : ℝ ↦ y + 10) 1 u := (hasDerivAt_id u).add_const 10
  have ha := (hasDerivAt_ceG (u + ceA)).comp u ((hasDerivAt_id u).add_const ceA)
  have hb := (hasDerivAt_ceG (u - ceA)).comp u ((hasDerivAt_id u).sub_const ceA)
  exact (h1.sub (((ha.sub hb).const_mul (1 / Real.pi)).congr_deriv (by simp)))

private lemma contDiff_ceG : ContDiff ℝ (2 : ℕ∞) ceG := by
  have hlin : ContDiff ℝ ((2 : ℕ∞) : WithTop ℕ∞) (fun x : ℝ ↦ 1000 * x) :=
    contDiff_const.mul contDiff_id
  have harc : ContDiff ℝ (2 : ℕ∞) (fun x : ℝ ↦ Real.arctan (1000 * x)) := hlin.arctan
  have hlog : ContDiff ℝ ((2 : ℕ∞) : WithTop ℕ∞)
      (fun x : ℝ ↦ (1 / 2000 : ℝ) * Real.log (1 + (1000 * x) ^ 2)) :=
    contDiff_const.mul ((contDiff_const.add (hlin.pow 2)).log fun x ↦ by positivity)
  exact (contDiff_id.mul harc).sub hlog

private lemma contDiff_ceMu : ContDiff ℝ 2 ceMu := by
  have hp : ContDiff ℝ (2 : ℕ∞) (fun u : ℝ ↦ ceG (u + ceA)) :=
    contDiff_ceG.comp (contDiff_id.add contDiff_const)
  have hm : ContDiff ℝ (2 : ℕ∞) (fun u : ℝ ↦ ceG (u - ceA)) :=
    contDiff_ceG.comp (contDiff_id.sub contDiff_const)
  exact (contDiff_id.add contDiff_const).sub (contDiff_const.mul (hp.sub hm))

private lemma contDiff_ceCumulant : ContDiff ℝ 2 ceCumulant := by
  rw [show (2 : WithTop ℕ∞) = ((1 : ℕ∞) + 1) by norm_num, contDiff_succ_iff_deriv]
  refine ⟨fun u ↦ (hasDerivAt_ceCumulant u).differentiableAt, by simp, ?_⟩
  rw [show deriv ceCumulant = ceMu from funext fun u ↦ (hasDerivAt_ceCumulant u).deriv]
  exact contDiff_ceMu.of_le (by norm_num)

private lemma ceMu_deriv_bounds (u : ℝ) : 0 ≤ deriv ceMu u ∧ deriv ceMu u ≤ 1 := by
  rw [(hasDerivAt_ceMu u).deriv]
  have hlt1 : Real.arctan (1000 * (u - ceA)) < Real.arctan (1000 * (u + ceA)) :=
    Real.arctan_lt_arctan_iff.mpr (by dsimp only [ceA]; linarith)
  have hlo : -(Real.pi / 2) < Real.arctan (1000 * (u - ceA)) := Real.neg_pi_div_two_lt_arctan _
  have hhi : Real.arctan (1000 * (u + ceA)) < Real.pi / 2 := Real.arctan_lt_pi_div_two _
  have hpi : 0 < Real.pi := Real.pi_pos
  have h1 : (1 / Real.pi) *
      (Real.arctan (1000 * (u + ceA)) - Real.arctan (1000 * (u - ceA))) ≤ 1 := by
    rw [one_div, inv_mul_le_iff₀ hpi, mul_one]; linarith
  have h2 : 0 ≤ (1 / Real.pi) *
      (Real.arctan (1000 * (u + ceA)) - Real.arctan (1000 * (u - ceA))) := by
    exact mul_nonneg (one_div_nonneg.mpr hpi.le) (by linarith)
  constructor <;> linarith

private lemma arctan_le_self_of_nonneg {x : ℝ} (hx : 0 ≤ x) : Real.arctan x ≤ x := by
  have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := Real.arctan)
    (f' := fun t ↦ 1 / (1 + t ^ 2)) (s := Set.univ) (C := 1)
    (fun t _ ↦ (((hasDerivAt_id t).arctan).congr_deriv (by simp)).hasDerivWithinAt)
    (fun t _ ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact div_le_one_of_le₀ (by linarith [sq_nonneg t]) (by positivity))
    convex_univ (Set.mem_univ 0) (Set.mem_univ x)
  rw [Real.arctan_zero, sub_zero, Real.norm_eq_abs, one_mul, Real.norm_eq_abs, sub_zero,
    abs_of_nonneg hx] at hmv
  exact (le_abs_self _).trans hmv

private lemma ceMu_deriv_ge_on {u : ℝ} (hu : u ∈ Set.Icc (-2 : ℝ) (-1)) :
    (9 / 10 : ℝ) ≤ deriv ceMu u := by
  rw [(hasDerivAt_ceMu u).deriv]
  have harg : 1000 * (u + ceA) ≤ -50 := by dsimp only [ceA]; linarith [hu.2]
  have harc_hi : Real.arctan (1000 * (u + ceA)) ≤ -(Real.pi / 2) + 1 / 50 := by
    have hm := Real.arctan_mono harg
    rw [show (-50 : ℝ) = -(50 : ℝ) by norm_num, Real.arctan_neg] at hm
    have hinv := Real.arctan_inv_of_pos (by norm_num : (0 : ℝ) < 50)
    have harc_le : Real.arctan (1 / 50) ≤ 1 / 50 := arctan_le_self_of_nonneg (by norm_num)
    rw [one_div] at harc_le
    linarith [hinv, harc_le]
  have harc_lo : -(Real.pi / 2) < Real.arctan (1000 * (u - ceA)) :=
    Real.neg_pi_div_two_lt_arctan _
  have hdiff : Real.arctan (1000 * (u + ceA)) - Real.arctan (1000 * (u - ceA)) ≤ 1 / 50 := by
    linarith
  have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hterm : (1 / Real.pi) *
      (Real.arctan (1000 * (u + ceA)) - Real.arctan (1000 * (u - ceA))) ≤ 1 / 10 := by
    calc (1 / Real.pi) * (Real.arctan (1000 * (u + ceA)) - Real.arctan (1000 * (u - ceA)))
        ≤ (1 / Real.pi) * (1 / 50) := mul_le_mul_of_nonneg_left hdiff (by positivity [Real.pi_pos])
      _ ≤ (1 / 3) * (1 / 50) := by gcongr
      _ ≤ 1 / 10 := by norm_num
  linarith

private lemma ceMu_abs_deriv2_le (u : ℝ) : |deriv (deriv ceMu) u| ≤ 1000 := by
  have ha : HasDerivAt (fun y : ℝ ↦ Real.arctan (1000 * (y + ceA)))
      (1 / (1 + (1000 * (u + ceA)) ^ 2) * 1000) u :=
    ((((hasDerivAt_id u).add_const ceA).const_mul 1000).congr_deriv (by ring)).arctan
  have hb : HasDerivAt (fun y : ℝ ↦ Real.arctan (1000 * (y - ceA)))
      (1 / (1 + (1000 * (u - ceA)) ^ 2) * 1000) u :=
    ((((hasDerivAt_id u).sub_const ceA).const_mul 1000).congr_deriv (by ring)).arctan
  have hd : HasDerivAt (deriv ceMu) (-(1 / Real.pi) *
      (1 / (1 + (1000 * (u + ceA)) ^ 2) * 1000 -
        1 / (1 + (1000 * (u - ceA)) ^ 2) * 1000)) u := by
    have heq : deriv ceMu = fun y ↦ 1 - (1 / Real.pi) *
        (Real.arctan (1000 * (y + ceA)) - Real.arctan (1000 * (y - ceA))) :=
      funext fun y ↦ (hasDerivAt_ceMu y).deriv
    rw [heq]
    exact (((ha.sub hb).const_mul (1 / Real.pi)).const_sub 1).congr_deriv (by ring)
  rw [hd.deriv, abs_mul, abs_neg, abs_div, abs_one, abs_of_pos Real.pi_pos]
  have ha0 : 0 ≤ 1 / (1 + (1000 * (u + ceA)) ^ 2) * 1000 := by positivity
  have ha1 : 1 / (1 + (1000 * (u + ceA)) ^ 2) * 1000 ≤ 1000 :=
    (mul_le_mul_of_nonneg_right
      (div_le_one_of_le₀ (by linarith [sq_nonneg (1000 * (u + ceA))]) (by positivity))
      (by norm_num)).trans_eq (one_mul _)
  have hb0 : 0 ≤ 1 / (1 + (1000 * (u - ceA)) ^ 2) * 1000 := by positivity
  have hb1 : 1 / (1 + (1000 * (u - ceA)) ^ 2) * 1000 ≤ 1000 :=
    (mul_le_mul_of_nonneg_right
      (div_le_one_of_le₀ (by linarith [sq_nonneg (1000 * (u - ceA))]) (by positivity))
      (by norm_num)).trans_eq (one_mul _)
  have hdiff : |1 / (1 + (1000 * (u + ceA)) ^ 2) * 1000 -
      1 / (1 + (1000 * (u - ceA)) ^ 2) * 1000| ≤ 1000 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hpi : 1 / Real.pi ≤ 1 := div_le_one_of_le₀ (by linarith [Real.pi_gt_three]) Real.pi_pos.le
  exact (mul_le_mul hpi hdiff (abs_nonneg _) zero_le_one).trans_eq (one_mul _)

private lemma ceMu_bounds_on {u : ℝ} (hu : u ∈ Set.Icc (-2 : ℝ) (-1)) :
    0 ≤ ceMu u ∧ ceMu u ≤ 10 := by
  have h0 : ceMu 0 = 10 := by
    simp only [ceMu, zero_add, zero_sub, ceG_even, sub_self, mul_zero, sub_zero]
  have hmono : ceMu u ≤ ceMu 0 :=
    monotone_of_deriv_nonneg (fun t ↦ (hasDerivAt_ceMu t).differentiableAt)
      (fun t ↦ (ceMu_deriv_bounds t).1) (by linarith [hu.2])
  have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := ceMu) (f' := deriv ceMu)
    (s := Set.univ) (C := 1) (fun t _ ↦ (hasDerivAt_ceMu t).deriv ▸
      (hasDerivAt_ceMu t).hasDerivWithinAt)
    (fun t _ ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (ceMu_deriv_bounds t).1]
      exact (ceMu_deriv_bounds t).2)
    convex_univ (Set.mem_univ 0) (Set.mem_univ u)
  rw [h0, Real.norm_eq_abs, one_mul, Real.norm_eq_abs, sub_zero] at hmv
  have habs : |u| ≤ 2 := abs_le.mpr ⟨hu.1, by linarith [hu.2]⟩
  have hsub := abs_le.mp (hmv.trans habs)
  exact ⟨by linarith, by linarith⟩

private lemma ceMu_one_sub_neg_one : ceMu 1 - ceMu (-1) ≤ 13 / 100 := by
  have heq : ceMu 1 - ceMu (-1) = 2 - (2 / Real.pi) * (ceG (1 + ceA) - ceG (1 - ceA)) := by
    simp only [ceMu]
    have h1 := ceG_even (1 - ceA)
    have h2 := ceG_even (1 + ceA)
    rw [show (-1 : ℝ) + ceA = -(1 - ceA) by ring, show (-1 : ℝ) - ceA = -(1 + ceA) by ring,
      h1, h2]
    ring
  have hint_c : IntervalIntegrable (fun x : ℝ ↦ Real.arctan (1000 * x)) volume
      (1 - ceA) (1 + ceA) :=
    (Real.continuous_arctan.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _
  have hftc : ∫ x in (1 - ceA)..(1 + ceA), Real.arctan (1000 * x) =
      ceG (1 + ceA) - ceG (1 - ceA) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hasDerivAt_ceG x) hint_c
  have hlo : ∀ x ∈ Set.Icc (1 - ceA) (1 + ceA),
      Real.pi / 2 - 1 / 50 ≤ Real.arctan (1000 * x) := fun x hx ↦ by
    have h50 : (50 : ℝ) ≤ 1000 * x := by dsimp only [ceA] at hx ⊢; linarith [hx.1]
    have hinv := Real.arctan_inv_of_pos (by norm_num : (0 : ℝ) < 50)
    have harc_le : Real.arctan (1 / 50) ≤ 1 / 50 := arctan_le_self_of_nonneg (by norm_num)
    rw [one_div] at harc_le
    linarith [Real.arctan_mono h50, hinv, harc_le]
  have hint_ge : (19 / 10 : ℝ) * (Real.pi / 2 - 1 / 50) ≤ ceG (1 + ceA) - ceG (1 - ceA) := by
    have hab : 1 - ceA ≤ 1 + ceA := by dsimp only [ceA]; norm_num
    have hm := intervalIntegral.integral_mono_on hab intervalIntegrable_const hint_c hlo
    rw [intervalIntegral.integral_const, smul_eq_mul, hftc] at hm
    refine le_trans (le_of_eq (by dsimp only [ceA]; ring)) hm
  have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hmul : 19 / 10 - 3 / 100 ≤ (2 / Real.pi) * (ceG (1 + ceA) - ceG (1 - ceA)) := by
    have h1 := mul_le_mul_of_nonneg_left hint_ge (by positivity [Real.pi_pos] : 0 ≤ 2 / Real.pi)
    have h2 : (2 / Real.pi) * ((19 / 10 : ℝ) * (Real.pi / 2 - 1 / 50)) =
        19 / 10 - 19 / (250 * Real.pi) := by field_simp [Real.pi_pos.ne']; ring
    have h3 : 19 / (250 * Real.pi) ≤ 3 / 100 := by
      rw [div_le_div_iff₀ (by positivity [Real.pi_pos]) (by norm_num)]; linarith
    linarith
  linarith

private lemma ceMu_two_sub_neg_two : (21 / 10 : ℝ) ≤ ceMu 2 - ceMu (-2) := by
  have heq : ceMu 2 - ceMu (-2) = 4 - (2 / Real.pi) * (ceG (2 + ceA) - ceG (2 - ceA)) := by
    simp only [ceMu]
    have h1 := ceG_even (2 - ceA)
    have h2 := ceG_even (2 + ceA)
    rw [show (-2 : ℝ) + ceA = -(2 - ceA) by ring, show (-2 : ℝ) - ceA = -(2 + ceA) by ring,
      h1, h2]
    ring
  have hint_c : IntervalIntegrable (fun x : ℝ ↦ Real.arctan (1000 * x)) volume
      (2 - ceA) (2 + ceA) :=
    (Real.continuous_arctan.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _
  have hftc : ∫ x in (2 - ceA)..(2 + ceA), Real.arctan (1000 * x) =
      ceG (2 + ceA) - ceG (2 - ceA) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hasDerivAt_ceG x) hint_c
  have hab : 2 - ceA ≤ 2 + ceA := by dsimp only [ceA]; norm_num
  have hm := intervalIntegral.integral_mono_on hab hint_c intervalIntegrable_const
    fun x _ ↦ (Real.arctan_lt_pi_div_two _).le
  rw [intervalIntegral.integral_const, smul_eq_mul, hftc] at hm
  have hint_le : ceG (2 + ceA) - ceG (2 - ceA) ≤ (19 / 10 : ℝ) * (Real.pi / 2) :=
    hm.trans_eq (by dsimp only [ceA]; ring)
  have hmul : (2 / Real.pi) * (ceG (2 + ceA) - ceG (2 - ceA)) ≤ 19 / 10 := by
    calc (2 / Real.pi) * (ceG (2 + ceA) - ceG (2 - ceA))
        ≤ (2 / Real.pi) * ((19 / 10 : ℝ) * (Real.pi / 2)) :=
          mul_le_mul_of_nonneg_left hint_le (by positivity [Real.pi_pos])
      _ = 19 / 10 := by field_simp [Real.pi_pos.ne']
  linarith

/-- **Counterexample refuting `\eqref{eq_G_t}` (`main.tex:720`) and
`abs_revenue_sub_plugin_le_deterministic` when curvature lower bound $c_{\mu_i} \le \mu_i'$ is
assumed only on `indexInterval` $\mathcal{U}_i$ rather than on
$[-B_{\theta_i} B_p, B_{\theta_i} B_p]$ (see `README.md`)**. -/
theorem exists_indexInterval_curvature_counterexample :
    ∃ (U : Fin 1 → Set ℝ) (pMin pMax : Fin 1 → ℝ) (B : BoundedParamSpace 1)
      (link : SmoothLink 1 U) (lam : ℝ) (t : ℕ) (p : ℕ → (Fin 1 → ℝ)) (y : ℕ → ℝ)
      (thetaHat thetaTilde q : Fin 1 → ℝ),
      (∀ i, indexInterval (B.thetaSet i) (jointPriceSet pMin pMax) ⊆ U i) ∧
      (∀ i, 0 ≤ pMin i) ∧
      0 < lam ∧
      (∀ s ∈ Finset.Icc 1 (t - 1), p s ∈ jointPriceSet pMin pMax) ∧
      IsPenalizedMLE (link.mu 0) p y lam t thetaHat ∧
      IsProjectedEstimator (link.mu 0) p lam (link.cMu 0) (B.thetaBound 0) t thetaHat
        thetaTilde ∧
      q ∈ jointPriceSet pMin pMax ∧
      ¬ ((integratedSurrogateJacobian (deriv (link.mu 0)) p lam (t - 1) (B.thetaTrue 0)
            thetaTilde - link.cMu 0 • designMatrix p lam (link.cMu 0) (t - 1)).PosSemidef) ∧
      (2 * link.lMu 0 / link.cMu 0) * q 0 *
          invMatNorm (designMatrix p lam (link.cMu 0) (t - 1)) q *
          (invMatNorm (designMatrix p lam (link.cMu 0) (t - 1)) (fun k ↦ ∑ s ∈ Finset.Icc 1
            (t - 1), (y s - link.mu 0 (innerVec (B.thetaTrue 0) (p s))) * p s k) +
            B.thetaBound 0 * Real.sqrt (link.cMu 0 * lam)) <
        |expectedRevenue link.mu B.thetaTrue 0 q -
          pluginRevenue (link.mu 0) thetaTilde 0 q (q 0)| := by
  let U : Fin 1 → Set ℝ := fun _ ↦ Set.Icc (-2) (-1)
  let pMin : Fin 1 → ℝ := ![1]
  let pMax : Fin 1 → ℝ := ![2]
  let B : BoundedParamSpace 1 :=
    { betaMin := ![1]
      betaMax := ![1]
      thetaSet := fun _ ↦ {![-1]}
      thetaTrue := fun _ ↦ ![-1]
      thetaBound := ![1]
      betaMin_pos := fun i ↦ by fin_cases i; norm_num
      betaMin_le_betaMax := fun i ↦ by fin_cases i; norm_num
      thetaSet_compact := fun _ ↦ isCompact_singleton
      thetaSet_convex := fun _ ↦ convex_singleton _
      thetaTrue_mem := fun _ ↦ Set.mem_singleton _
      own_sensitivity_mem := fun i θ hθ ↦ by
        fin_cases i; rw [Set.mem_singleton_iff.mp hθ]; norm_num
      thetaBound_pos := fun i ↦ by fin_cases i; norm_num
      thetaBound_spec := fun i θ hθ ↦ by
        fin_cases i; rw [Set.mem_singleton_iff.mp hθ, euclNorm_eq_sqrt_sum_sq]; norm_num }
  let link : SmoothLink 1 U :=
    { cumulant := fun _ ↦ ceCumulant
      mu := fun _ ↦ ceMu
      demandBound := ![10]
      cMu := ![9 / 10]
      lMu := ![1]
      secondDerivBound := ![1000]
      cumulant_contDiff := fun _ ↦ contDiff_ceCumulant
      mu_contDiffOn := fun _ ↦ contDiff_ceMu.contDiffOn
      mu_eq_deriv := fun _ u ↦ (hasDerivAt_ceCumulant u).deriv.symm
      demandBound_pos := fun i ↦ by fin_cases i; norm_num
      cMu_pos := fun i ↦ by fin_cases i; norm_num
      lMu_pos := fun i ↦ by fin_cases i; norm_num
      secondDerivBound_pos := fun i ↦ by fin_cases i; norm_num
      mu_nonneg_on := fun i u hu ↦ by fin_cases i; exact (ceMu_bounds_on hu).1
      mu_le_on := fun i u hu ↦ by fin_cases i; exact (ceMu_bounds_on hu).2
      deriv_mu_ge_on := fun i u hu ↦ by fin_cases i; exact ceMu_deriv_ge_on hu
      abs_second_deriv_le_on := fun i u _ ↦ by fin_cases i; exact ceMu_abs_deriv2_le u
      deriv_mu_nonneg := fun _ u ↦ (ceMu_deriv_bounds u).1
      deriv_mu_le := fun i u ↦ by fin_cases i; exact (ceMu_deriv_bounds u).2 }
  let p : ℕ → (Fin 1 → ℝ) := fun _ ↦ ![1]
  let y : ℕ → ℝ := fun _ ↦ ceMu 1 + 1 / 1000
  let q : Fin 1 → ℝ := ![2]
  have hU_sub : ∀ i : Fin 1, indexInterval (B.thetaSet i) (jointPriceSet pMin pMax) ⊆ U i := by
    intro i u hu; fin_cases i
    obtain ⟨hmin, hmax⟩ := mem_indexInterval_iff.mp hu
    have hne : ((fun x : (Fin 1 → ℝ) × (Fin 1 → ℝ) ↦ innerVec x.1 x.2) ''
        (B.thetaSet 0 ×ˢ jointPriceSet pMin pMax)).Nonempty :=
      ⟨innerVec ![-1] ![1], ⟨(![-1], ![1]), ⟨Set.mem_singleton _,
        mem_jointPriceSet_iff.mpr fun j ↦ by fin_cases j; simp [pMin, pMax]⟩, rfl⟩⟩
    have hlo : (-2 : ℝ) ≤ indexMin (B.thetaSet 0) (jointPriceSet pMin pMax) := by
      rw [indexMin_def]; refine le_csInf hne ?_
      rintro _ ⟨⟨θ, pv⟩, ⟨hθ, hpv⟩, rfl⟩
      dsimp only at hθ hpv ⊢
      rw [Set.mem_singleton_iff.mp hθ, innerVec_def, Fin.sum_univ_one]
      have hpm := mem_priceSet_iff.mp (mem_jointPriceSet_iff.mp hpv 0)
      simp only [pMin, pMax, Matrix.cons_val_zero] at hpm ⊢; linarith
    have hhi : indexMax (B.thetaSet 0) (jointPriceSet pMin pMax) ≤ -1 := by
      rw [indexMax_def]; refine csSup_le hne ?_
      rintro _ ⟨⟨θ, pv⟩, ⟨hθ, hpv⟩, rfl⟩
      dsimp only at hθ hpv ⊢
      rw [Set.mem_singleton_iff.mp hθ, innerVec_def, Fin.sum_univ_one]
      have hpm := mem_priceSet_iff.mp (mem_jointPriceSet_iff.mp hpv 0)
      simp only [pMin, pMax, Matrix.cons_val_zero] at hpm ⊢; linarith
    exact ⟨hlo.trans hmin, hmax.trans hhi⟩
  have hp_mem : ∀ s ∈ Finset.Icc 1 (2 - 1), p s ∈ jointPriceSet pMin pMax := fun _ _ ↦
    mem_jointPriceSet_iff.mpr fun j ↦ by fin_cases j; simp [p, pMin, pMax]
  have hq_mem : q ∈ jointPriceSet pMin pMax :=
    mem_jointPriceSet_iff.mpr fun j ↦ by fin_cases j; simp [q, pMin, pMax]
  have hmle : IsPenalizedMLE (link.mu 0) p y (1 / 1000) 2 ![1] := by
    rw [isPenalizedMLE_iff]; ext k; fin_cases k
    simp [link, p, y, surrogateMap_apply, innerVec_def]
  have hproj : IsProjectedEstimator (link.mu 0) p (1 / 1000) (link.cMu 0) (B.thetaBound 0) 2
      ![1] ![1] := by
    rw [isProjectedEstimator_iff]; refine ⟨?_, fun _ _ ↦ ?_⟩
    · simp [B, euclNorm_eq_sqrt_sum_sq]
    · simp only [sub_self]; rw [show (fun _ : Fin 1 ↦ (0 : ℝ)) = 0 from rfl, invMatNorm_zero]
      exact invMatNorm_nonneg _ _
  have hnot_psd : ¬ ((integratedSurrogateJacobian (deriv (link.mu 0)) p (1 / 1000) (2 - 1)
      (B.thetaTrue 0) ![1] -
      link.cMu 0 • designMatrix p (1 / 1000) (link.cMu 0) (2 - 1)).PosSemidef) := by
    intro hpsd
    have hquad := hpsd.dotProduct_mulVec_nonneg ![1]
    simp only [star_trivial] at hquad
    have hftc : ∫ u in (0 : ℝ)..1, deriv ceMu (1 - 2 * u) = (ceMu 1 - ceMu (-1)) / 2 := by
      have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := 1)
        (f := fun u ↦ -(1 / 2 : ℝ) * ceMu (1 - 2 * u))
        (f' := fun u ↦ deriv ceMu (1 - 2 * u)) (fun u _ ↦ by
          have hlin : HasDerivAt (fun x : ℝ ↦ 1 - 2 * x) (-2) u :=
            (((hasDerivAt_id u).const_mul (2 : ℝ)).const_sub 1).congr_deriv (by simp)
          have hc := ((hasDerivAt_ceMu (1 - 2 * u)).comp u hlin).const_mul (-(1 / 2 : ℝ))
          rw [← (hasDerivAt_ceMu (1 - 2 * u)).deriv] at hc
          exact hc.congr_deriv (by ring))
        (((contDiff_ceMu.continuous_deriv (by norm_num)).comp
          (continuous_const.sub (continuous_const.mul continuous_id))).intervalIntegrable 0 1)
      rw [show (1 : ℝ) - 2 * 1 = -1 by norm_num,
        show (1 : ℝ) - 2 * 0 = 1 by norm_num] at h
      linarith
    have hG00 : integratedSurrogateJacobian (deriv (link.mu 0)) p (1 / 1000) (2 - 1)
        (B.thetaTrue 0) ![1] 0 0 = (ceMu 1 - ceMu (-1)) / 2 + 1 / 1000 := by
      simp only [integratedSurrogateJacobian_def, Matrix.of_apply, surrogateJacobian_def,
        Finset.Icc_self, Finset.sum_singleton, Matrix.add_apply, Matrix.smul_apply,
        Matrix.vecMulVec_apply, Matrix.one_apply, smul_eq_mul, ↓reduceIte, mul_one, p, B, link]
      have hfn : (fun u : ℝ ↦
          deriv ceMu (innerVec ![1] fun r ↦ u * (![-1] : Fin 1 → ℝ) r +
            (1 - u) * (![1] : Fin 1 → ℝ) r) * (![1] 0 * ![1] 0) + 1 / 1000) =
          fun u ↦ deriv ceMu (1 - 2 * u) + 1 / 1000 := by
        ext u; simp only [innerVec_def, Fin.sum_univ_one]; congr 1
        · simp; ring
      have hint_d : IntervalIntegrable (fun u : ℝ ↦ deriv ceMu (1 - 2 * u)) volume 0 1 :=
        ((contDiff_ceMu.continuous_deriv (by norm_num)).comp
          (continuous_const.sub (continuous_const.mul continuous_id))).intervalIntegrable 0 1
      rw [hfn, intervalIntegral.integral_add hint_d intervalIntegrable_const, hftc,
        intervalIntegral.integral_const, smul_eq_mul]
      ring
    have hV00 : designMatrix p (1 / 1000) (link.cMu 0) (2 - 1) 0 0 = 1 + (1 / 1000) / (9 / 10) := by
      simp [designMatrix_def, p, link]
    have hdot : (![1] : Fin 1 → ℝ) ⬝ᵥ ((integratedSurrogateJacobian (deriv (link.mu 0)) p
        (1 / 1000) (2 - 1) (B.thetaTrue 0) ![1] -
        link.cMu 0 • designMatrix p (1 / 1000) (link.cMu 0) (2 - 1)).mulVec ![1]) =
        (ceMu 1 - ceMu (-1)) / 2 - 9 / 10 := by
      simp only [dotProduct, Matrix.mulVec, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
        Fin.sum_univ_one, Matrix.cons_val_zero, one_mul, mul_one, hG00]
      rw [hV00]; simp only [link, Matrix.cons_val_zero]; ring
    linarith [ceMu_one_sub_neg_one]
  have hV_val : designMatrix p (1 / 1000) (link.cMu 0) (2 - 1) =
      Matrix.of fun _ _ ↦ (901 / 900 : ℝ) := by
    rw [designMatrix_def]; ext j k; fin_cases j; fin_cases k
    simp [p, link]; norm_num
  have hVinv : (designMatrix p (1 / 1000) (link.cMu 0) (2 - 1))⁻¹ =
      Matrix.of fun _ _ ↦ (900 / 901 : ℝ) := by
    rw [hV_val]; refine Matrix.inv_eq_right_inv ?_
    ext j k; fin_cases j; fin_cases k; simp [Matrix.mul_apply]
  have hinv_le1 : ∀ a : ℝ,
      invMatNorm (designMatrix p (1 / 1000) (link.cMu 0) (2 - 1)) ![a] ≤ |a| := by
    intro a; rw [invMatNorm_def, hVinv]
    have hq_dot : (![a] : Fin 1 → ℝ) ⬝ᵥ (Matrix.of fun _ _ ↦ (900 / 901 : ℝ)).mulVec ![a] =
        (900 / 901 : ℝ) * a ^ 2 := by
      simp [dotProduct, Matrix.mulVec]; ring
    rw [hq_dot, ← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg a])
  have hq_norm : invMatNorm (designMatrix p (1 / 1000) (link.cMu 0) (2 - 1)) q ≤ 2 :=
    (hinv_le1 2).trans (by norm_num)
  have hS_norm : invMatNorm (designMatrix p (1 / 1000) (link.cMu 0) (2 - 1))
      (fun k ↦ ∑ s ∈ Finset.Icc 1 (2 - 1),
        (y s - link.mu 0 (innerVec (B.thetaTrue 0) (p s))) * p s k) ≤ 131 / 1000 := by
    have hS_eq : (fun k ↦ ∑ s ∈ Finset.Icc 1 (2 - 1),
        (y s - link.mu 0 (innerVec (B.thetaTrue 0) (p s))) * p s k) =
        ![ceMu 1 + 1 / 1000 - ceMu (-1)] := by
      ext k; fin_cases k; simp [p, y, link, B, innerVec_def]
    rw [hS_eq]
    have habs_S : |ceMu 1 + 1 / 1000 - ceMu (-1)| ≤ 131 / 1000 := by
      have hmono : ceMu (-1) ≤ ceMu 1 :=
        monotone_of_deriv_nonneg (fun u ↦ (hasDerivAt_ceMu u).differentiableAt)
          (fun u ↦ (ceMu_deriv_bounds u).1) (by norm_num : (-1 : ℝ) ≤ 1)
      rw [abs_of_nonneg (by linarith)]
      linarith [ceMu_one_sub_neg_one]
    exact (hinv_le1 _).trans habs_S
  have hsqrt_cl : Real.sqrt (link.cMu 0 * (1 / 1000)) = 3 / 100 := by
    simp only [link]
    rw [show (![9 / 10] : Fin 1 → ℝ) 0 * (1 / 1000) = (3 / 100) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  have hrhs : (2 * link.lMu 0 / link.cMu 0) * q 0 *
      invMatNorm (designMatrix p (1 / 1000) (link.cMu 0) (2 - 1)) q *
      (invMatNorm (designMatrix p (1 / 1000) (link.cMu 0) (2 - 1)) (fun k ↦ ∑ s ∈ Finset.Icc 1
        (2 - 1), (y s - link.mu 0 (innerVec (B.thetaTrue 0) (p s))) * p s k) +
        B.thetaBound 0 * Real.sqrt (link.cMu 0 * (1 / 1000))) ≤ 1288 / 900 := by
    have hpref : (2 * link.lMu 0 / link.cMu 0) * q 0 = 40 / 9 := by
      simp [link, q]; norm_num
    rw [hpref, hsqrt_cl]
    have hB1 : B.thetaBound 0 = 1 := rfl
    rw [hB1, one_mul]
    have hq_nn : 0 ≤ invMatNorm (designMatrix p (1 / 1000) (link.cMu 0) (2 - 1)) q :=
      invMatNorm_nonneg _ _
    have hS_nn : 0 ≤ invMatNorm (designMatrix p (1 / 1000) (link.cMu 0) (2 - 1))
        (fun k ↦ ∑ s ∈ Finset.Icc 1 (2 - 1),
          (y s - link.mu 0 (innerVec (B.thetaTrue 0) (p s))) * p s k) :=
      invMatNorm_nonneg _ _
    nlinarith
  have hlhs : (21 / 5 : ℝ) ≤ |expectedRevenue link.mu B.thetaTrue 0 q -
      pluginRevenue (link.mu 0) ![1] 0 q (q 0)| := by
    have hmono : ceMu (-2) ≤ ceMu 2 :=
      monotone_of_deriv_nonneg (fun u ↦ (hasDerivAt_ceMu u).differentiableAt)
        (fun u ↦ (ceMu_deriv_bounds u).1) (by norm_num : (-2 : ℝ) ≤ 2)
    have hdiff_eq : expectedRevenue link.mu B.thetaTrue 0 q -
        pluginRevenue (link.mu 0) ![1] 0 q (q 0) = -(2 * (ceMu 2 - ceMu (-2))) := by
      simp [expectedRevenue_def, pluginRevenue_def, innerVec_def, link, B, q]; ring
    rw [hdiff_eq, abs_neg, abs_of_nonneg (by linarith)]
    linarith [ceMu_two_sub_neg_two]
  exact ⟨U, pMin, pMax, B, link, 1 / 1000, 2, p, y, ![1], ![1], q,
    hU_sub, fun i ↦ by fin_cases i; simp [pMin], by norm_num, hp_mem, hmle, hproj, hq_mem,
    hnot_psd, by linarith⟩

end ConcentrationLemma

/-! ### 4. Anytime UCB Best-Response Gap Bound (Proposition 4.2, `main.tex:440-443, 527-673`) -/

section AnytimeGapBound

/-- Joint scaled UCB bonus $\widetilde{\sigma}^{(s)}(\delta)$ (`main.tex:434, 534`). -/
noncomputable def totalUcbBonusScaled {N : ℕ} (p : ℕ → (Fin N → ℝ)) (T s : ℕ)
    (lMu cMu bTheta : Fin N → ℝ) (bP lam delta : ℝ) : ℝ :=
  ∑ i : Fin N, ucbBonusScaled p T s (lMu i) (cMu i) (bTheta i) bP lam delta i (p (s + 1) i)

/-- Unfolding formula for `totalUcbBonusScaled`. -/
lemma totalUcbBonusScaled_def {N : ℕ} (p : ℕ → (Fin N → ℝ)) (T s : ℕ) (lMu cMu bTheta : Fin N → ℝ)
    (bP lam delta : ℝ) : totalUcbBonusScaled p T s lMu cMu bTheta bP lam delta = ∑ i : Fin N,
      ucbBonusScaled p T s (lMu i) (cMu i) (bTheta i) bP lam delta i (p (s + 1) i) := by rfl

/-- Minimum strong-concavity modulus $\min_{i \in [N]} \xi_i$ (`main.tex:534`). -/
def minXiConst {N : ℕ} [NeZero N] (xi : Fin N → ℝ) : ℝ := Finset.univ.inf' Finset.univ_nonempty xi

/-- Unfolding formula for `minXiConst`. -/
lemma minXiConst_def {N : ℕ} [NeZero N] (xi : Fin N → ℝ) :
    minXiConst xi = Finset.univ.inf' Finset.univ_nonempty xi := by rfl

/-- Quadratic UCB-to-action-gap constant $C_2 = 4 / \min_i \xi_i$ (`main.tex:534, 656`). -/
noncomputable def anytimeGapConst {N : ℕ} [NeZero N] (xi : Fin N → ℝ) : ℝ := 4 / minXiConst xi

/-- Unfolding formula for `anytimeGapConst`. -/
lemma anytimeGapConst_def {N : ℕ} [NeZero N] (xi : Fin N → ℝ) :
    anytimeGapConst xi = 4 / minXiConst xi := by rfl

/-- Good anytime-valid event $\mathcal{G}$ (`main.tex:442, 532, 666`). -/
def goodAnytimeEvent {N : ℕ} [NeZero N] (pMin pMax : Fin N → ℝ) (mu : Fin N → ℝ → ℝ)
    (thetaTrue : Fin N → (Fin N → ℝ)) (game : StrongConcaveContractionGame N pMin pMax mu thetaTrue)
    (lMu cMu bTheta : Fin N → ℝ) (lam delta : ℝ) (T : ℕ) : Set (ℕ → (Fin N → ℝ)) :=
  {p | ∀ t ∈ Finset.Icc 1 T, euclNorm (fun i ↦ p t i - game.gamma i (p (t - 1))) ^ 2 ≤
    anytimeGapConst game.xi * totalUcbBonusScaled p T (t - 1) lMu cMu bTheta
      (priceNormBound pMax) lam delta}

/-- Unfolding formula for `goodAnytimeEvent`. -/
lemma goodAnytimeEvent_def {N : ℕ} [NeZero N] (pMin pMax : Fin N → ℝ) (mu : Fin N → ℝ → ℝ)
    (thetaTrue : Fin N → (Fin N → ℝ)) (game : StrongConcaveContractionGame N pMin pMax mu
      thetaTrue) (lMu cMu bTheta : Fin N → ℝ) (lam delta : ℝ) (T : ℕ) : goodAnytimeEvent pMin
      pMax mu thetaTrue game lMu cMu bTheta lam delta T = {p | ∀ t ∈ Finset.Icc 1 T, euclNorm
        (fun i ↦ p t i - game.gamma i (p (t - 1))) ^ 2 ≤ anytimeGapConst game.xi *
          totalUcbBonusScaled p T (t - 1) lMu cMu bTheta (priceNormBound pMax) lam delta} := by rfl

/-- Membership characterization for `goodAnytimeEvent`. -/
@[simp, grind =] lemma mem_goodAnytimeEvent_iff {N : ℕ} [NeZero N] {pMin pMax : Fin N → ℝ}
    {mu : Fin N → ℝ → ℝ} {thetaTrue : Fin N → (Fin N → ℝ)} {game : StrongConcaveContractionGame
      N pMin pMax mu thetaTrue} {lMu cMu bTheta : Fin N → ℝ} {lam delta : ℝ} {T : ℕ}
    {p : ℕ → (Fin N → ℝ)} : p ∈ goodAnytimeEvent pMin pMax mu thetaTrue game lMu cMu bTheta lam
      delta T ↔ ∀ t ∈ Finset.Icc 1 T, euclNorm (fun i ↦ p t i - game.gamma i (p (t - 1))) ^ 2 ≤
        anytimeGapConst game.xi * totalUcbBonusScaled p T (t - 1) lMu cMu bTheta
          (priceNormBound pMax) lam delta := by exact Iff.rfl

/-- **Proposition 4.2 (`\label{prop_SW_GLM_anytime_upper}`, complement form,
`main.tex:440-443, 527-673`)**. -/
theorem prob_compl_goodAnytimeEvent_le {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {N : ℕ} [NeZero N] {U : Fin N → Set ℝ} {pMin pMax : Fin N → ℝ}
    (B : BoundedParamSpace N) (link : SmoothLink N U)
    (hU : ∀ i, indexInterval (B.thetaSet i) (jointPriceSet pMin pMax) ⊆ U i)
    (hpMin : ∀ i, 0 ≤ pMin i)
    (hcurv_ext : ∀ i, ∀ u ∈ Set.Icc (-B.thetaBound i * priceNormBound pMax)
      (B.thetaBound i * priceNormBound pMax),
      u ∉ indexInterval (B.thetaSet i) (jointPriceSet pMin pMax) →
      link.cMu i ≤ deriv (link.mu i) u)
    (game : StrongConcaveContractionGame N pMin pMax link.mu B.thetaTrue)
    (M : CanonicalExpFamilyModel N mΩ P link.cumulant B.thetaTrue)
    {thetaHat thetaTilde : ℕ → Ω → Fin N → (Fin N → ℝ)} {lam delta : ℝ} (hlam : 0 < lam)
    (hdelta0 : 0 < delta) (hdelta1 : delta < 1) (T : ℕ) (htraj : ∀ ω, IsPMLGLUCBTrajectory pMin
      pMax link.mu B.thetaBound link.cMu link.lMu lam delta T (fun t ↦ M.price t ω)
      (fun t i ↦ M.demand t i ω) (thetaHat · ω) (thetaTilde · ω)) :
    P.real {ω | (fun t ↦ M.price t ω) ∉ goodAnytimeEvent pMin pMax link.mu B.thetaTrue game
      link.lMu link.cMu B.thetaBound lam delta T} ≤ 2 * (N : ℝ) * delta := by
  let Bad : Fin N → Set Ω := fun i ↦ {ω | ∃ t ∈ Finset.Icc 1 T, ∃ q ∈ jointPriceSet pMin pMax,
    rhoScaled N T (t - 1) (link.lMu i) (link.cMu i) (B.thetaBound i) (priceNormBound pMax) lam
        delta * q i * invMatNorm (designMatrix (fun s ↦ M.price s ω) lam (link.cMu i) (t - 1)) q <
      |expectedRevenue link.mu B.thetaTrue i q - pluginRevenue (link.mu i) (thetaTilde t ω i) i q
        (q i)|}
  have hsub : {ω | (fun t ↦ M.price t ω) ∉ goodAnytimeEvent pMin pMax link.mu B.thetaTrue game
      link.lMu link.cMu B.thetaBound lam delta T} ⊆ ⋃ i : Fin N, Bad i := by
    intro ω hnot; by_contra hnone; rw [Set.mem_iUnion, not_exists] at hnone
    refine hnot (mem_goodAnytimeEvent_iff.mpr fun t ht ↦ ?_)
    let p_prev := M.price (t - 1) ω; let p_curr := M.price t ω
    have htraj_ω := isPMLGLUCBTrajectory_iff.mp (htraj ω)
    have hp_prev := htraj_ω.1 (t - 1); have hp_curr := htraj_ω.1 t
    have hminXi_pos : 0 < minXiConst game.xi := minXiConst_def game.xi ▸
      (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ game.xi_pos i
    let bon : Fin N → ℝ → ℝ := fun i x ↦ ucbBonusScaled (fun s ↦ M.price s ω) T (t - 1)
      (link.lMu i) (link.cMu i) (B.thetaBound i) (priceNormBound pMax) lam delta i x
    have hcoord : ∀ i : Fin N, (p_curr i - game.gamma i p_prev) ^ 2 ≤
        anytimeGapConst game.xi * bon i (p_curr i) := fun i ↦ by
      let xStar := game.gamma i p_prev; let xHat := p_curr i
      have hxStar := (isBestResponseMap_iff.mp game.gamma_isBestResponse i p_prev hp_prev).mem
      have hxHat := mem_jointPriceSet_iff.mp hp_curr i
      have hdev : ∀ x ∈ priceSet pMin pMax i, |unilateralRevenue link.mu B.thetaTrue i p_prev x -
          pluginRevenue (link.mu i) (thetaTilde t ω i) i p_prev x| ≤ bon i x := fun x hx ↦ by
        let q := Function.update p_prev i x
        have hq : q ∈ jointPriceSet pMin pMax := mem_jointPriceSet_iff.mpr fun j ↦ by
          rcases eq_or_ne j i with rfl | hji <;> [simpa [q] using hx;
            simpa [q, Function.update_of_ne hji] using mem_jointPriceSet_iff.mp hp_prev j]
        simp only [unilateralRevenue_def, pluginRevenue_def, bon, ucbBonusScaled_def]
        exact not_lt.mp fun hlt ↦ hnone i
          ⟨t, ht, q, hq, by simpa [q, p_prev, pluginRevenue_def] using hlt⟩
      have hA1 := (le_abs_self _).trans (hdev xStar hxStar)
      have hA3 := (neg_le_abs _).trans (hdev xHat hxHat)
      have hA2 := (htraj_ω.2 t ht i).2.2 xStar hxStar; simp only [ucbIndexScaled_def] at hA2
      have hsc := strong_concavity_revenue_gap game hp_prev hxHat
      have hsq_le : (xHat - xStar) ^ 2 ≤ (4 / game.xi i) * bon i xHat := by
        rw [div_mul_eq_mul_div, le_div_iff₀ (game.xi_pos i)]; nlinarith
      have hconst : 4 / game.xi i ≤ anytimeGapConst game.xi := by
        rw [anytimeGapConst_def, minXiConst_def]
        exact div_le_div_of_nonneg_left (by norm_num) hminXi_pos (Finset.inf'_le _ (mem_univ i))
      have hbon_nn : 0 ≤ bon i xHat := by
        rw [show bon i xHat = _ from ucbBonusScaled_def _ _ _ _ _ _ _ _ _ _ _]
        exact mul_nonneg (mul_nonneg (rhoScaled_nonneg (link.lMu_pos i).le (link.cMu_pos i).le
          (B.thetaBound_pos i).le) ((hpMin i).trans (mem_priceSet_iff.mp hxHat).1))
          (invMatNorm_nonneg _ _)
      exact hsq_le.trans (mul_le_mul_of_nonneg_right hconst hbon_nn)
    rw [euclNorm_eq_sqrt_sum_sq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
      totalUcbBonusScaled_def, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ ↦ by
      simpa only [bon, p_curr, p_prev, Nat.sub_add_cancel (Finset.mem_Icc.mp ht).1] using hcoord i
  exact ((measureReal_mono hsub (measure_ne_top P _)).trans (by
    simpa only [Measure.real, ENNReal.toReal_sum fun i _ ↦ measure_ne_top P (Bad i)] using
      ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr fun i _ ↦ measure_ne_top P (Bad i))
        (measure_iUnion_fintype_le P Bad))).trans ((Finset.sum_le_sum fun i _ ↦
    revenue_concentration_scaled B link hU hpMin M hlam hdelta0 hdelta1 T htraj i
      (hcurv_ext i)).trans (by simp; nlinarith [Nat.cast_nonneg (α := ℝ) N, hdelta0]))

/-- **Proposition 4.2 (`\label{prop_SW_GLM_anytime_upper}`, high-probability form,
`main.tex:442, 532, 671`)**. -/
theorem one_sub_le_prob_goodAnytimeEvent {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {N : ℕ} [NeZero N] {U : Fin N → Set ℝ} {pMin pMax : Fin N → ℝ}
    (B : BoundedParamSpace N) (link : SmoothLink N U)
    (hU : ∀ i, indexInterval (B.thetaSet i) (jointPriceSet pMin pMax) ⊆ U i)
    (hpMin : ∀ i, 0 ≤ pMin i)
    (hcurv_ext : ∀ i, ∀ u ∈ Set.Icc (-B.thetaBound i * priceNormBound pMax)
      (B.thetaBound i * priceNormBound pMax),
      u ∉ indexInterval (B.thetaSet i) (jointPriceSet pMin pMax) →
      link.cMu i ≤ deriv (link.mu i) u)
    (game : StrongConcaveContractionGame N pMin pMax link.mu B.thetaTrue)
    (M : CanonicalExpFamilyModel N mΩ P link.cumulant B.thetaTrue)
    {thetaHat thetaTilde : ℕ → Ω → Fin N → (Fin N → ℝ)} {lam delta : ℝ} (hlam : 0 < lam)
    (hdelta0 : 0 < delta) (hdelta1 : delta < 1) (T : ℕ) (htraj : ∀ ω, IsPMLGLUCBTrajectory pMin
      pMax link.mu B.thetaBound link.cMu link.lMu lam delta T (fun t ↦ M.price t ω)
      (fun t i ↦ M.demand t i ω) (thetaHat · ω) (thetaTilde · ω)) :
    1 - 2 * (N : ℝ) * delta ≤ P.real {ω | (fun t ↦ M.price t ω) ∈ goodAnytimeEvent pMin pMax
      link.mu B.thetaTrue game link.lMu link.cMu B.thetaBound lam delta T} := by
  let E : Set Ω := {ω | (fun t ↦ M.price t ω) ∈ goodAnytimeEvent pMin pMax link.mu B.thetaTrue
    game link.lMu link.cMu B.thetaBound lam delta T}
  have h1 : (1 : ℝ) ≤ P.real E + P.real Eᶜ := by
    have h := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨measure_ne_top P E, measure_ne_top P Eᶜ⟩)
      ((Set.union_compl_self E) ▸ measure_union_le E Eᶜ)
    rw [measure_univ, ENNReal.toReal_one, ENNReal.toReal_add (measure_ne_top P E)
      (measure_ne_top P Eᶜ)] at h; exact h
  have hcompl : P.real Eᶜ ≤ 2 * (N : ℝ) * delta :=
    prob_compl_goodAnytimeEvent_le B link hU hpMin hcurv_ext game M hlam hdelta0 hdelta1 T htraj
  change 1 - 2 * (N : ℝ) * delta ≤ P.real E; linarith

end AnytimeGapBound

end Papers.arxiv_2511_10718
