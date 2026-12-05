module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eloy Mosig, Andrea Agazzi, Dario Trevisan,
   "Quantitative convergence of trained single layer neural networks to Gaussian processes",
   arXiv:2509.24544 (v1), https://arxiv.org/abs/2509.24544. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2509_24544.CoordinateTrajectory
public import Papers.arxiv_2509_24544.InitMoments
public import Papers.arxiv_2509_24544.KernelMoments
public import Papers.arxiv_2509_24544.WassersteinProps

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Pushforward

/-!
# Quantitative Gaussian-Process Convergence of Linearized Shallow Neural Networks

This module formalizes Proposition 3.7 (`\label{prop:main_linear}`, lines 757–765) and its proof
in Appendix D (`\label{ap:proof_2}`, lines 1957–2075) of Mosig, Agazzi, and Trevisan,
*"Quantitative convergence of trained single layer neural networks to Gaussian processes"*
(`arXiv:2509.24544v1`), under standard Lean axioms:

1. **Pathwise GP pushforward Lipschitz bounds**: Lipschitz continuity of `gpTrainSample` and
   `gpTestSample` on `EuclideanSpace ℝ (Fin (n + 1))` and quantitative initialization pushforward
   bounds (`lipschitzWith_gpTrainSample`, `lipschitzWith_gpTestSample`,
   `gpTrainLaw_wasserstein_two_sq_init_le`, `gpTestLaw_wasserstein_two_sq_init_le`).
2. **Deterministic trajectory comparison**: training-set ODE and Grönwall bounds comparing
   `linearizedNetVec` against `gpTrainSample` driven by `shallowNetVec` at initialization
   (`norm_linearizedNetVec_sub_gpTrainSample_sq_le_uniform`,
   `norm_linearizedNetVec_sub_gpTrainSample_sq_le_exp_of_frobenius_le`), together with good-event
   Duhamel and bad-event linear-in-time test-point bounds
   (`sq_linearizedNet_sub_gpTestSample_le_of_frobenius_le`,
   `sq_linearizedNet_sub_gpTestSample_le_time`).
3. **Proposition 3.7**:
   - `linear_train_wasserstein_two_sq_uniform_le`: unconditional time-uniform $O(1 / n_1)$ bound on
     $\mathcal{W}_2^2(f^{\mathrm{lin}}(\mathcal{X}; \overline{\theta}_t), G_t(\mathcal{X}))$.
   - `linear_train_wasserstein_two_sq_exp_add_tail`: exponential decay
     $C (t + 1) e^{-\lambda_{\min}^\infty t} / n_1$ plus order-$p$ eigenvalue-tail term
     $C_{\mathrm{tail}} / ((\lambda_{\min}^\infty)^p n_1^{p / 2})$ on the training set.
   - `linear_test_wasserstein_two_sq_le_add_tail` and
     `linear_test_wasserstein_two_sq_poly_time_le` (plus isometric `gpTestLawEuclid` companions):
     quantitative $\mathcal{W}_2^2(f^{\mathrm{lin}}(x; \overline{\theta}_t), G_t(x))$ bounds at an
     arbitrary test point $x \in \mathbb{R}^{n_0}$.

## Source correspondence & errata

- `versione_finale.tex` (`arXiv:2509.24544v1`):
  - Proposition 3.7 (`\label{prop:main_linear}`, lines 757–765) and Appendix D
    (`\label{ap:proof_2}`, lines 1957–2075).
- **Source discrepancy notes**: (1) Assumption 2 (`0 < symmLamMin (limitingNTKMatrix Φ Φ' 𝒳)`) is a
  standing hypothesis of Proposition 3.7; (2) in Appendix D line 1977, the linearized training
  residual $\exp(-t k_0)(f_0 - y)$ decays at the random rate $\lambda_{\min}(k_0)$ rather than
  $\lambda_{\min}(k_\infty) / 2$ unconditionally, yielding both the unconditional $O(1 / n_1)$
  bound via $\|f^{\mathrm{lin}}_t - y\| \le \|f_0 - y\|$ and the sharp exponential-decay plus
  $\Omega_* = \{\|k_0 - k_\infty\|_F > \lambda_{\min}(k_\infty) / 2\}$ tail bound via Lemma B.16;
  (3) in lines 2016–2031, coupling through $(f_0(\mathcal{X}), f_0(x))$ cancels $f_0(x)$ pathwise
  while bounding $\|I_t(k_0)\|$ by $2 / \lambda_{\min}(k_\infty)$ on $\Omega_*^c$ and by $t$ on
  $\Omega_*$ (matching line 753), yielding the $(1 + t^2) / ((\lambda_{\min}^\infty)^p n_1^{p / 2})$
  bad-event tail and the unconditional $(C_1 + C_2 t^2) / n_1$ bound at $p = 2$.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Matrix Set Topology WithLp
open scoped ENNReal Matrix.Norms.Frobenius NNReal RealInnerProductSpace

namespace Papers.arxiv_2509_24544

/-! ### 1. Private Analytical, Measure-Theoretic, and Cauchy–Schwarz Helpers -/

section PrivateHelpers

private lemma isProbMap {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α}
    [IsProbabilityMeasure μ] {f : α → β} (hf : AEMeasurable f μ) :
    IsProbabilityMeasure (μ.map f) :=
  ⟨by rw [Measure.map_apply_of_aemeasurable hf .univ, Set.preimage_univ, measure_univ]⟩

private lemma le_of_sq_le_sq {a b : ℝ} (hb : 0 ≤ b) (h : a ^ 2 ≤ b ^ 2) : a ≤ b := by nlinarith

private lemma sq_add_le_two_mul_sq (a b : ℝ) : (a + b) ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2 := by
  nlinarith [sq_nonneg (a - b)]

private lemma sq_sub_le_two_mul_sq {E : Type*} [SeminormedAddCommGroup E] (u v : E) :
    ‖u - v‖ ^ 2 ≤ 2 * ‖u‖ ^ 2 + 2 * ‖v‖ ^ 2 := by
  have h : ‖u - v‖ ≤ ‖u‖ + ‖v‖ := norm_sub_le u v
  nlinarith [norm_nonneg (u - v), sq_nonneg (‖u‖ - ‖v‖)]

private lemma add_pow_le_two_pow_mul {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) {p : ℕ} (hp : 1 ≤ p) :
    (a + b) ^ p ≤ 2 ^ (p - 1) * (a ^ p + b ^ p) := by
  have h := Real.pow_arith_mean_le_arith_mean_pow (s := Finset.univ)
    (fun _ : Fin 2 ↦ (2 : ℝ)⁻¹) (fun i : Fin 2 ↦ if i = 0 then a else b)
    (fun _ _ ↦ by positivity) (by simp) (fun i _ ↦ by fin_cases i <;> assumption) p
  simp only [Fin.sum_univ_two, ↓reduceIte, Fin.isValue, one_ne_zero] at h
  rw [← mul_add, ← mul_add, mul_pow, inv_pow] at h
  have hm := mul_le_mul_of_nonneg_left h (pow_nonneg zero_le_two p)
  rwa [← mul_assoc, mul_inv_cancel₀ (pow_ne_zero p two_ne_zero), one_mul, ← mul_assoc,
    show (2 : ℝ) ^ p * (2 : ℝ)⁻¹ = 2 ^ (p - 1) by
      conv_lhs => rw [← Nat.sub_add_cancel hp, pow_succ]
      rw [mul_assoc, mul_inv_cancel₀ two_ne_zero, mul_one]] at hm

private lemma toEuclideanLin_sub_apply {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ)
    (v : EuclideanSpace ℝ (Fin n)) :
    Matrix.toEuclideanLin (A - B) v = Matrix.toEuclideanLin A v - Matrix.toEuclideanLin B v := by
  ext i; simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply]

private lemma norm_matrixIt_le_inv_of_symmLamMin_pos {n : ℕ} {B : Matrix (Fin n) (Fin n) ℝ}
    (hB : B.IsSymm) (hpos : 0 < symmLamMin B) {t : ℝ} (ht : 0 ≤ t)
    (v : EuclideanSpace ℝ (Fin n)) :
    ‖Matrix.toEuclideanLin (matrixIt t B) v‖ ≤ (symmLamMin B)⁻¹ * ‖v‖ := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [Subsingleton.elim v 0, map_zero, norm_zero, mul_zero]
  · exact norm_matrixIt_toEuclideanLin_le_inv ((posDef_iff_symmLamMin_pos hB hn).mpr hpos) hn ht v

private def initProj {n : ℕ} (g : EuclideanSpace ℝ (Fin (n + 1))) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i ↦ g.ofLp i.castSucc

private lemma norm_initProj_le {n : ℕ} (u : EuclideanSpace ℝ (Fin (n + 1))) :
    ‖initProj u‖ ≤ ‖u‖ := by
  refine le_of_sq_le_sq (norm_nonneg u) ?_
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_castSucc]
  dsimp [initProj]
  linarith [sq_nonneg (u.ofLp (Fin.last n))]

private lemma abs_last_le_norm {n : ℕ} (u : EuclideanSpace ℝ (Fin (n + 1))) :
    |u.ofLp (Fin.last n)| ≤ ‖u‖ := by
  refine le_of_sq_le_sq (norm_nonneg u) ?_
  rw [sq_abs, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_castSucc]
  linarith [Finset.sum_nonneg (s := Finset.univ)
    fun (i : Fin n) _ ↦ sq_nonneg (u.ofLp i.castSucc)]

private lemma initProj_shallowNetVec_snoc {n₀ n₁ n : ℕ} (Φ : ℝ → ℝ)
    (𝒳 : Fin n → EuclideanSpace ℝ (Fin n₀)) (x : EuclideanSpace ℝ (Fin n₀))
    (θ₀ : ParamSpace n₀ n₁) :
    initProj (shallowNetVec Φ (Fin.snoc 𝒳 x) θ₀) = shallowNetVec Φ 𝒳 θ₀ := by
  ext i; simp [initProj, Fin.snoc_castSucc]

private lemma last_shallowNetVec_snoc {n₀ n₁ n : ℕ} (Φ : ℝ → ℝ)
    (𝒳 : Fin n → EuclideanSpace ℝ (Fin n₀)) (x : EuclideanSpace ℝ (Fin n₀))
    (θ₀ : ParamSpace n₀ n₁) :
    (shallowNetVec Φ (Fin.snoc 𝒳 x) θ₀).ofLp (Fin.last n) = shallowNet Φ x θ₀ := by
  simp [Fin.snoc_last]

private lemma continuous_shallowNetGrad_init {n₀ n₁ : ℕ} {Φ Φ' : ℝ → ℝ}
    (hΦ : IsBoundedLipActivation Φ Φ') (x : EuclideanSpace ℝ (Fin n₀)) :
    Continuous (shallowNetGrad Φ Φ' x : ParamSpace n₀ n₁ → ParamSpace n₀ n₁) := by
  rw [funext (shallowNetGrad_def Φ Φ' x)]
  exact continuous_mkParams.comp ((continuous_matrix fun u v ↦
    (((continuous_const.mul continuous_const).mul
      (hΦ.continuous_deriv.comp (continuous_preactivation x v))).mul
      ((PiLp.continuous_apply 2 _ v).comp continuous_outerWeights))).prodMk
    ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun v ↦
      continuous_const.mul (hΦ.continuous.comp (continuous_preactivation x v)))))

private lemma le_of_hasDerivAt_nonneg {F F' : ℝ → ℝ} (hF : ∀ s : ℝ, HasDerivAt F (F' s) s)
    (hF' : ∀ s : ℝ, 0 ≤ s → 0 ≤ F' s) {t : ℝ} (ht : 0 ≤ t) : F 0 ≤ F t := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · exact le_rfl
  · have hcont : ContinuousOn F (Icc 0 t) :=
      (continuous_iff_continuousAt.mpr fun s ↦ (hF s).continuousAt).continuousOn
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope F F' ht_pos hcont fun s _ ↦ hF s
    have hnn : 0 ≤ (F t - F 0) / (t - 0) := hslope ▸ hF' c hc.1.le
    rw [sub_zero, div_nonneg_iff] at hnn
    rcases hnn with ⟨h1, _⟩ | ⟨_, h2⟩ <;> linarith

private lemma integrable_and_cauchy_schwarz {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X Y : Ω → ℝ} (hX : AEStronglyMeasurable X P) (hY : AEStronglyMeasurable Y P)
    (hX2 : Integrable (fun ω ↦ X ω ^ 2) P) (hY2 : Integrable (fun ω ↦ Y ω ^ 2) P) :
    Integrable (fun ω ↦ X ω * Y ω) P ∧
      ∫ ω, X ω * Y ω ∂P ≤ Real.sqrt (∫ ω, X ω ^ 2 ∂P) * Real.sqrt (∫ ω, Y ω ^ 2 ∂P) := by
  have hXY_int : Integrable (fun ω ↦ X ω * Y ω) P := by
    refine ((hX2.add hY2).const_mul (1 / 2 : ℝ)).mono' (hX.mul hY)
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    simp only [Pi.add_apply, Real.norm_eq_abs, abs_mul]
    nlinarith [sq_nonneg (|X ω| - |Y ω|), sq_abs (X ω), sq_abs (Y ω)]
  refine ⟨hXY_int, ?_⟩
  set IX := ∫ ω, X ω ^ 2 ∂P
  set IY := ∫ ω, Y ω ^ 2 ∂P
  set IXY := ∫ ω, X ω * Y ω ∂P
  have hIX : 0 ≤ IX := integral_nonneg fun _ ↦ sq_nonneg _
  have hIY : 0 ≤ IY := integral_nonneg fun _ ↦ sq_nonneg _
  have hquad : ∀ r : ℝ, 0 ≤ IX - 2 * r * IXY + r ^ 2 * IY := fun r ↦ by
    have hnn : 0 ≤ ∫ ω, (X ω - r * Y ω) ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
    have hexp : (fun ω ↦ (X ω - r * Y ω) ^ 2) =
        fun ω ↦ (X ω ^ 2 - 2 * r * (X ω * Y ω)) + r ^ 2 * Y ω ^ 2 := by ext ω; ring
    have h12 : Integrable (fun ω ↦ X ω ^ 2 - 2 * r * (X ω * Y ω)) P :=
      hX2.sub (hXY_int.const_mul (2 * r))
    rw [hexp, integral_add h12 (hY2.const_mul (r ^ 2)), integral_sub hX2 (hXY_int.const_mul _),
      integral_const_mul, integral_const_mul] at hnn
    exact hnn
  rcases eq_or_lt_of_le hIY with hIY0 | hIY_pos
  · by_contra hlt; rw [not_le] at hlt
    rw [← hIY0, Real.sqrt_zero, mul_zero] at hlt
    have hq := hquad (IX / IXY + 1)
    rw [← hIY0, mul_zero, add_zero] at hq
    have hdiv : (IX / IXY + 1) * IXY = IX + IXY := by field_simp [hlt.ne']
    linarith [show 2 * (IX / IXY + 1) * IXY = 2 * (IX + IXY) by linear_combination 2 * hdiv]
  · have hq := hquad (IXY / IY)
    have hmul : 0 ≤ (IX - 2 * (IXY / IY) * IXY + (IXY / IY) ^ 2 * IY) * IY :=
      mul_nonneg hq hIY_pos.le
    have hsimp : (IX - 2 * (IXY / IY) * IXY + (IXY / IY) ^ 2 * IY) * IY =
        IX * IY - IXY ^ 2 := by field_simp [hIY_pos.ne']; ring
    have hsq : IXY ^ 2 ≤ (Real.sqrt IX * Real.sqrt IY) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hIX, Real.sq_sqrt hIY]; linarith
    exact le_of_sq_le_sq (by positivity) hsq

private lemma indicator_cauchy_schwarz {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {S : Set Ω} (hS : MeasurableSet S) {Z : Ω → ℝ}
    (hZ : AEStronglyMeasurable Z P) (hZ2 : Integrable (fun ω ↦ Z ω ^ 2) P) :
    Integrable (S.indicator Z) P ∧
      ∫ ω, S.indicator Z ω ∂P ≤ Real.sqrt (P.real S) * Real.sqrt (∫ ω, Z ω ^ 2 ∂P) := by
  let X : Ω → ℝ := S.indicator fun _ ↦ 1
  have hX_ae : AEStronglyMeasurable X P := aestronglyMeasurable_const.indicator hS
  have hX_sq : (fun ω ↦ X ω ^ 2) = X := by ext ω; by_cases hω : ω ∈ S <;> simp [X, hω]
  have hX2 : Integrable (fun ω ↦ X ω ^ 2) P := by
    rw [hX_sq]; exact (integrable_const (1 : ℝ)).indicator hS
  have hXZ : (fun ω ↦ X ω * Z ω) = S.indicator Z := by
    ext ω; by_cases hω : ω ∈ S <;> simp [X, hω]
  obtain ⟨hint, hle⟩ := integrable_and_cauchy_schwarz hX_ae hZ hX2 hZ2
  rw [hXZ] at hint hle
  rw [hX_sq, integral_indicator_const (1 : ℝ) hS, smul_eq_mul, mul_one] at hle
  exact ⟨hint, hle⟩

private lemma integral_split_indicator {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {S : Set Ω} (hS : MeasurableSet S) {W : Ω → ℝ} (hW : Integrable W P) :
    ∫ ω, W ω ∂P = (∫ ω, Sᶜ.indicator W ω ∂P) + ∫ ω, S.indicator W ω ∂P := by
  have hsum : W = fun ω ↦ Sᶜ.indicator W ω + S.indicator W ω := by
    ext ω; by_cases hω : ω ∈ S <;> simp [hω]
  conv_lhs => rw [hsum]
  exact integral_add (hW.indicator hS.compl) (hW.indicator hS)

private lemma sqrt_tail_measureReal_le {n₀ n : ℕ} {Φ Φ' : ℝ → ℝ}
    (hΦ : IsBoundedLipActivation Φ Φ') {𝒳 : Fin n → EuclideanSpace ℝ (Fin n₀)}
    (hlam : 0 < symmLamMin (limitingNTKMatrix Φ Φ' 𝒳)) {p : ℕ} (hp : 1 ≤ p) :
    ∃ C_prob > 0, ∀ {n₁ : ℕ}, 1 ≤ n₁ →
      Real.sqrt ((gaussianInitMeasure n₀ n₁).real
        {θ | symmLamMin (limitingNTKMatrix Φ Φ' 𝒳) / 2 <
          ‖empiricalNTKMatrix Φ Φ' 𝒳 θ - limitingNTKMatrix Φ Φ' 𝒳‖}) ≤
        C_prob / (symmLamMin (limitingNTKMatrix Φ Φ' 𝒳) ^ p * (n₁ : ℝ) ^ ((p : ℝ) / 2)) := by
  set lam := symmLamMin (limitingNTKMatrix Φ Φ' 𝒳)
  obtain ⟨C₀, hC₀_pos, hC₀⟩ :=
    measureReal_frobenius_empiricalNTKMatrix_sub_gt_le hΦ hlam (p := 2 * p) (by omega)
  refine ⟨2 ^ p * Real.sqrt C₀, by positivity, fun {n₁} hn₁ ↦ ?_⟩
  have hn₁_pos : (0 : ℝ) < (n₁ : ℝ) := by exact_mod_cast hn₁
  have hprob := hC₀ (n₁ := n₁) hn₁ (γ := 1) zero_lt_one
  rw [one_mul] at hprob
  have hexp : ((2 * p : ℕ) : ℝ) / 2 = (p : ℝ) := by push_cast; ring
  rw [hexp, Real.rpow_natCast] at hprob
  have hsq_rhs : (2 / lam) ^ (2 * p) * (C₀ / (n₁ : ℝ) ^ p) =
      ((2 ^ p * Real.sqrt C₀) / (lam ^ p * (n₁ : ℝ) ^ ((p : ℝ) / 2))) ^ 2 := by
    have hn₁_rpow : ((n₁ : ℝ) ^ ((p : ℝ) / 2)) ^ 2 = (n₁ : ℝ) ^ p := by
      rw [← Real.rpow_natCast ((n₁ : ℝ) ^ ((p : ℝ) / 2)), ← Real.rpow_mul hn₁_pos.le,
        show ((p : ℝ) / 2) * ((2 : ℕ) : ℝ) = (p : ℝ) by push_cast; ring, Real.rpow_natCast]
    have h2p : (2 / lam) ^ (2 * p) = ((2 : ℝ) ^ p / lam ^ p) ^ 2 := by
      rw [div_pow, div_pow, ← pow_mul, ← pow_mul, mul_comm p 2]
    symm
    rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt hC₀_pos.le, hn₁_rpow, ← div_mul_div_comm,
      ← div_pow, ← h2p]
  rw [hsq_rhs] at hprob
  exact (Real.sqrt_le_sqrt hprob).trans_eq (Real.sqrt_sq (by positivity))

private lemma two_mul_ofReal_add_le {W A B : ℝ≥0∞} {a b d : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hW : W ≤ 2 * A + 2 * B)
    (hA : A ≤ ENNReal.ofReal a) (hB : B ≤ ENNReal.ofReal b) (hab : 2 * a + 2 * b ≤ d) :
    W ≤ ENNReal.ofReal d := by
  refine (hW.trans (add_le_add (mul_le_mul_of_nonneg_left hA (by positivity))
    (mul_le_mul_of_nonneg_left hB (by positivity)))).trans ?_
  rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, ← ENNReal.ofReal_mul zero_le_two,
    ← ENNReal.ofReal_mul zero_le_two, ← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact ENNReal.ofReal_le_ofReal hab

end PrivateHelpers

/-! ### 2. Pathwise GP Realizations and Pushforward Wasserstein Bounds -/

section PushforwardBounds

/-- Lipschitz bound on `gpTrainSample Φ Φ' 𝒳 y t` with constant
`exp(-symmLamMin (limitingNTKMatrix Φ Φ' 𝒳) * t)` for `0 ≤ t`. -/
theorem lipschitzWith_gpTrainSample {n₀ n : ℕ} (Φ Φ' : ℝ → ℝ)
    (𝒳 : Fin n → EuclideanSpace ℝ (Fin n₀)) (y : EuclideanSpace ℝ (Fin n))
    {t : ℝ} (ht : 0 ≤ t) :
    LipschitzWith (Real.exp (-symmLamMin (limitingNTKMatrix Φ Φ' 𝒳) * t)).toNNReal
      (gpTrainSample Φ Φ' 𝒳 y t) := by
  refine LipschitzWith.of_dist_le_mul fun g₁ g₂ ↦ ?_
  rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ (Real.exp_pos _).le]
  have hsub : (WithLp.toLp 2 fun i : Fin n ↦ g₁.ofLp i.castSucc) -
      (WithLp.toLp 2 fun i : Fin n ↦ g₂.ofLp i.castSucc) = initProj (g₁ - g₂) := by
    ext i; rfl
  have hdiff : gpTrainSample Φ Φ' 𝒳 y t g₁ - gpTrainSample Φ Φ' 𝒳 y t g₂ =
      Matrix.toEuclideanLin (NormedSpace.exp ((-t) • limitingNTKMatrix Φ Φ' 𝒳))
        (initProj (g₁ - g₂)) := by
    rw [gpTrainSample_def, gpTrainSample_def, add_sub_add_right_eq_sub, ← map_sub, hsub]
  rw [hdiff]
  exact (norm_exp_neg_smul_toEuclideanLin_le (isSymm_limitingNTKMatrix Φ Φ' 𝒳) ht _).trans
    (mul_le_mul_of_nonneg_left (norm_initProj_le (g₁ - g₂)) (Real.exp_pos _).le)

/-- Time-uniform Lipschitz bound on `gpTestSample Φ Φ' 𝒳 y t x` for `0 ≤ t` when
`0 < symmLamMin (limitingNTKMatrix Φ Φ' 𝒳)`. -/
theorem lipschitzWith_gpTestSample {n₀ n : ℕ} (Φ Φ' : ℝ → ℝ)
    {𝒳 : Fin n → EuclideanSpace ℝ (Fin n₀)}
    (hlam : 0 < symmLamMin (limitingNTKMatrix Φ Φ' 𝒳)) (y : EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n₀)) {t : ℝ} (ht : 0 ≤ t) :
    LipschitzWith
      (1 + ‖limitingNTKTestVec Φ Φ' x 𝒳‖ / symmLamMin (limitingNTKMatrix Φ Φ' 𝒳)).toNNReal
      (gpTestSample Φ Φ' 𝒳 y t x) := by
  set lam := symmLamMin (limitingNTKMatrix Φ Φ' 𝒳)
  refine LipschitzWith.of_dist_le_mul fun g₁ g₂ ↦ ?_
  rw [Real.dist_eq, dist_eq_norm, Real.coe_toNNReal _ (by positivity)]
  have hdiff : gpTestSample Φ Φ' 𝒳 y t x g₁ - gpTestSample Φ Φ' 𝒳 y t x g₂ =
      (g₁ - g₂).ofLp (Fin.last n) - ⟪limitingNTKTestVec Φ Φ' x 𝒳,
        Matrix.toEuclideanLin (matrixIt t (limitingNTKMatrix Φ Φ' 𝒳))
          (initProj (g₁ - g₂))⟫ := by
    rw [gpTestSample_def, gpTestSample_def]
    have hsub : (WithLp.toLp 2 fun i : Fin n ↦ g₁.ofLp i.castSucc) - y -
        ((WithLp.toLp 2 fun i : Fin n ↦ g₂.ofLp i.castSucc) - y) = initProj (g₁ - g₂) := by
      ext i; simp [initProj]
    rw [sub_sub_sub_comm, ← inner_sub_right, ← map_sub, hsub]; rfl
  rw [hdiff]
  have h1 : |(g₁ - g₂).ofLp (Fin.last n)| ≤ ‖g₁ - g₂‖ := abs_last_le_norm (g₁ - g₂)
  have h2 : |⟪limitingNTKTestVec Φ Φ' x 𝒳,
        Matrix.toEuclideanLin (matrixIt t (limitingNTKMatrix Φ Φ' 𝒳)) (initProj (g₁ - g₂))⟫| ≤
      (‖limitingNTKTestVec Φ Φ' x 𝒳‖ / lam) * ‖g₁ - g₂‖ := by
    refine (abs_real_inner_le_norm _ _).trans ?_
    have hIt := (norm_matrixIt_le_inv_of_symmLamMin_pos (isSymm_limitingNTKMatrix Φ Φ' 𝒳)
      hlam ht (initProj (g₁ - g₂))).trans
      (mul_le_mul_of_nonneg_left (norm_initProj_le (g₁ - g₂)) (inv_nonneg.mpr hlam.le))
    exact (mul_le_mul_of_nonneg_left hIt (norm_nonneg _)).trans_eq (by rw [div_eq_mul_inv]; ring)
  exact ((abs_sub _ _).trans (add_le_add h1 h2)).trans_eq (by ring)

/-- Quantitative $\mathcal{W}_2^2$ bound between `gpTrainSample` applied to the initial network
and `gpTrainLaw`, decaying as $c e^{-2 \lambda_{\min}(k_\infty) t} / n_1$. -/
theorem gpTrainLaw_wasserstein_two_sq_init_le {n₀ n : ℕ} {Φ Φ' : ℝ → ℝ}
    (hΦ : IsBoundedLipActivation Φ Φ') (𝒳 : Fin n → EuclideanSpace ℝ (Fin n₀))
    (y : EuclideanSpace ℝ (Fin n)) :
    ∃ c > 0, ∀ {n₁ : ℕ}, 1 ≤ n₁ → ∀ {t : ℝ}, 0 ≤ t →
      TauCeti.wassersteinEDist 2
        ((gaussianInitMeasure n₀ n₁).map (fun θ₀ ↦
          gpTrainSample Φ Φ' 𝒳 y t (shallowNetVec Φ (Fin.snoc 𝒳 0) θ₀)))
        (gpTrainLaw Φ Φ' 𝒳 y t) ^ (2 : ℝ) ≤
        ENNReal.ofReal
          (c * Real.exp (-2 * symmLamMin (limitingNTKMatrix Φ Φ' 𝒳) * t) / (n₁ : ℝ)) := by
  obtain ⟨c, hc_pos, hc⟩ :=
    trevisan_init_wasserstein_two_sq_bound hΦ.exists_lipschitz (Fin.snoc 𝒳 0)
  refine ⟨c, hc_pos, fun {n₁} hn₁ {t} ht ↦ ?_⟩
  let P := gaussianInitMeasure n₀ n₁
  let μ₀ := P.map (shallowNetVec Φ (Fin.snoc 𝒳 0))
  let ν₀ := gpJointInitLaw Φ 𝒳 0
  have hnet_meas : Measurable (shallowNetVec Φ (Fin.snoc 𝒳 0) : ParamSpace n₀ n₁ → _) :=
    measurable_shallowNetVec hΦ.measurable (Fin.snoc 𝒳 0)
  have _ : IsProbabilityMeasure μ₀ := isProbMap hnet_meas.aemeasurable
  have hmap1 : P.map (fun θ₀ ↦ gpTrainSample Φ Φ' 𝒳 y t (shallowNetVec Φ (Fin.snoc 𝒳 0) θ₀)) =
      μ₀.map (gpTrainSample Φ Φ' 𝒳 y t) :=
    (Measure.map_map (measurable_gpTrainSample Φ Φ' 𝒳 y t) hnet_meas).symm
  rw [hmap1, ← map_gpTrainSample hΦ 𝒳 y t 0]
  have hlip := TauCeti.wassersteinEDist_map_le_mul (p := 2) measurable_edist
    (measurable_gpTrainSample Φ Φ' 𝒳 y t) (lipschitzWith_gpTrainSample Φ Φ' 𝒳 y ht) μ₀ ν₀
  have hrpow := (ENNReal.rpow_le_rpow hlip zero_le_two).trans_eq
    (ENNReal.mul_rpow_of_nonneg _ _ zero_le_two)
  have hc_init : TauCeti.wassersteinEDist 2 μ₀ ν₀ ^ (2 : ℝ) ≤ ENNReal.ofReal (c / (n₁ : ℝ)) := by
    dsimp only [μ₀, ν₀, P]; rw [gpJointInitLaw_def]; exact hc hn₁
  refine (hrpow.trans (mul_le_mul_of_nonneg_left hc_init (by positivity))).trans_eq ?_
  set lam := symmLamMin (limitingNTKMatrix Φ Φ' 𝒳)
  have hexp : (((Real.exp (-lam * t)).toNNReal : ℝ≥0∞) ^ (2 : ℝ)) =
      ENNReal.ofReal (Real.exp (-2 * lam * t)) := by
    rw [← ENNReal.ofReal, ENNReal.ofReal_rpow_of_nonneg (Real.exp_pos _).le zero_le_two,
      Real.rpow_two, sq, ← Real.exp_add]
    congr 2; ring
  rw [hexp, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
  congr 1; ring

/-- Quantitative time-uniform $\mathcal{W}_2^2$ bound between `gpTestSample` applied to the initial
network and `gpTestLaw`. -/
theorem gpTestLaw_wasserstein_two_sq_init_le {n₀ n : ℕ} {Φ Φ' : ℝ → ℝ}
    (hΦ : IsBoundedLipActivation Φ Φ') {𝒳 : Fin n → EuclideanSpace ℝ (Fin n₀)}
    (hlam : 0 < symmLamMin (limitingNTKMatrix Φ Φ' 𝒳)) (y : EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n₀)) :
    ∃ c > 0, ∀ {n₁ : ℕ}, 1 ≤ n₁ → ∀ {t : ℝ}, 0 ≤ t →
      TauCeti.wassersteinEDist 2
        ((gaussianInitMeasure n₀ n₁).map (fun θ₀ ↦
          gpTestSample Φ Φ' 𝒳 y t x (shallowNetVec Φ (Fin.snoc 𝒳 x) θ₀)))
        (gpTestLaw Φ Φ' 𝒳 y t x) ^ (2 : ℝ) ≤
        ENNReal.ofReal (c / (n₁ : ℝ)) := by
  obtain ⟨c₀, hc₀_pos, hc₀⟩ :=
    trevisan_init_wasserstein_two_sq_bound hΦ.exists_lipschitz (Fin.snoc 𝒳 x)
  set K : ℝ := 1 + ‖limitingNTKTestVec Φ Φ' x 𝒳‖ / symmLamMin (limitingNTKMatrix Φ Φ' 𝒳)
  have hK_pos : 0 < K := by dsimp [K]; positivity
  refine ⟨K ^ 2 * c₀, by positivity, fun {n₁} hn₁ {t} ht ↦ ?_⟩
  let P := gaussianInitMeasure n₀ n₁
  let μ₀ := P.map (shallowNetVec Φ (Fin.snoc 𝒳 x))
  let ν₀ := gpJointInitLaw Φ 𝒳 x
  have hnet_meas : Measurable (shallowNetVec Φ (Fin.snoc 𝒳 x) : ParamSpace n₀ n₁ → _) :=
    measurable_shallowNetVec hΦ.measurable (Fin.snoc 𝒳 x)
  have _ : IsProbabilityMeasure μ₀ := isProbMap hnet_meas.aemeasurable
  have hmap1 : P.map (fun θ₀ ↦ gpTestSample Φ Φ' 𝒳 y t x (shallowNetVec Φ (Fin.snoc 𝒳 x) θ₀)) =
      μ₀.map (gpTestSample Φ Φ' 𝒳 y t x) :=
    (Measure.map_map (measurable_gpTestSample Φ Φ' 𝒳 y t x) hnet_meas).symm
  rw [hmap1, ← map_gpTestSample hΦ 𝒳 y t x]
  have hlip := TauCeti.wassersteinEDist_map_le_mul (p := 2) measurable_edist
    (measurable_gpTestSample Φ Φ' 𝒳 y t x) (lipschitzWith_gpTestSample Φ Φ' hlam y x ht) μ₀ ν₀
  have hrpow := (ENNReal.rpow_le_rpow hlip zero_le_two).trans_eq
    (ENNReal.mul_rpow_of_nonneg _ _ zero_le_two)
  have hc_init : TauCeti.wassersteinEDist 2 μ₀ ν₀ ^ (2 : ℝ) ≤ ENNReal.ofReal (c₀ / (n₁ : ℝ)) := by
    dsimp only [μ₀, ν₀, P]; rw [gpJointInitLaw_def]; exact hc₀ hn₁
  refine (hrpow.trans (mul_le_mul_of_nonneg_left hc_init (by positivity))).trans_eq ?_
  have hK_eq : ((K.toNNReal : ℝ≥0∞) ^ (2 : ℝ)) = ENNReal.ofReal (K ^ 2) := by
    rw [← ENNReal.ofReal, ENNReal.ofReal_rpow_of_nonneg hK_pos.le zero_le_two, Real.rpow_two]
  rw [hK_eq, ← ENNReal.ofReal_mul (sq_nonneg K), mul_div_assoc]

end PushforwardBounds

/-! ### 3. Deterministic Training & Test Trajectory Comparison Bounds -/

section DeterministicTrajectoryBounds

private lemma gpTrainSample_zero_snoc {n₀ n₁ n : ℕ} (Φ Φ' : ℝ → ℝ)
    (𝒳 : Fin n → EuclideanSpace ℝ (Fin n₀)) (y : EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n₀)) (θ₀ : ParamSpace n₀ n₁) :
    gpTrainSample Φ Φ' 𝒳 y 0 (shallowNetVec Φ (Fin.snoc 𝒳 x) θ₀) = shallowNetVec Φ 𝒳 θ₀ := by
  rw [← sub_add_cancel (gpTrainSample Φ Φ' 𝒳 y 0 (shallowNetVec Φ (Fin.snoc 𝒳 x) θ₀)) y,
    gpTrainSample_sub]
  have h0 : (-0 : ℝ) • limitingNTKMatrix Φ Φ' 𝒳 = 0 := by simp
  have hone : ∀ v : EuclideanSpace ℝ (Fin n),
      Matrix.toEuclideanLin (1 : Matrix (Fin n) (Fin n) ℝ) v = v := fun v ↦ by
    ext i; simp [Matrix.toEuclideanLin]
  rw [h0, NormedSpace.exp_zero, hone]
  change initProj (shallowNetVec Φ (Fin.snoc 𝒳 x) θ₀) - y + y = _
  rw [initProj_shallowNetVec_snoc, sub_add_cancel]

private lemma hasDerivAt_exp_mul_trainDiff_sq {n₀ n₁ n : ℕ} (Φ Φ' : ℝ → ℝ)
    {𝒳 : Fin n → EuclideanSpace ℝ (Fin n₀)}
    (hlam : 0 < symmLamMin (limitingNTKMatrix Φ Φ' 𝒳)) (y : EuclideanSpace ℝ (Fin n))
    (θ₀ : ParamSpace n₀ n₁) :
    ∃ φ' : ℝ → ℝ,
      (∀ s : ℝ, HasDerivAt (fun τ ↦ Real.exp (symmLamMin (limitingNTKMatrix Φ Φ' 𝒳) * τ) *
          ‖linearizedNetVec Φ Φ' 𝒳 θ₀ (linParamFlow Φ Φ' 𝒳 y θ₀ τ) -
            gpTrainSample Φ Φ' 𝒳 y τ (shallowNetVec Φ (Fin.snoc 𝒳 0) θ₀)‖ ^ 2) (φ' s) s) ∧
      ∀ s : ℝ, φ' s ≤ Real.exp (symmLamMin (limitingNTKMatrix Φ Φ' 𝒳) * s) *
        (‖empiricalNTKMatrix Φ Φ' 𝒳 θ₀ - limitingNTKMatrix Φ Φ' 𝒳‖ ^ 2 *
          ‖linearizedNetVec Φ Φ' 𝒳 θ₀ (linParamFlow Φ Φ' 𝒳 y θ₀ s) - y‖ ^ 2 /
          symmLamMin (limitingNTKMatrix Φ Φ' 𝒳)) := by
  set k₀ := empiricalNTKMatrix Φ Φ' 𝒳 θ₀
  set kInf := limitingNTKMatrix Φ Φ' 𝒳
  set lam := symmLamMin kInf
  let f : ℝ → EuclideanSpace ℝ (Fin n) :=
    fun s ↦ linearizedNetVec Φ Φ' 𝒳 θ₀ (linParamFlow Φ Φ' 𝒳 y θ₀ s)
  let g : ℝ → EuclideanSpace ℝ (Fin n) :=
    fun s ↦ gpTrainSample Φ Φ' 𝒳 y s (shallowNetVec Φ (Fin.snoc 𝒳 0) θ₀)
  let u : ℝ → EuclideanSpace ℝ (Fin n) := fun s ↦ f s - g s
  let u' : ℝ → EuclideanSpace ℝ (Fin n) :=
    fun s ↦ -Matrix.toEuclideanLin k₀ (f s - y) - (-Matrix.toEuclideanLin kInf (g s - y))
  refine ⟨fun s ↦ lam * Real.exp (lam * s) * ‖u s‖ ^ 2 +
      Real.exp (lam * s) * (2 * ⟪u s, u' s⟫), fun s ↦ ?_, fun s ↦ ?_⟩
  · have hu : HasDerivAt u (u' s) s :=
      (hasDerivAt_linearizedNetVec_linParamFlow Φ Φ' 𝒳 y θ₀ s).sub
        (hasDerivAt_gpTrainSample Φ Φ' 𝒳 y (shallowNetVec Φ (Fin.snoc 𝒳 0) θ₀) s)
    have hsq : HasDerivAt (fun τ ↦ ‖u τ‖ ^ 2) (2 * ⟪u s, u' s⟫) s := by
      have hinn := hu.inner ℝ hu
      have hfn : (fun τ ↦ ⟪u τ, u τ⟫) = fun τ ↦ ‖u τ‖ ^ 2 :=
        funext fun τ ↦ real_inner_self_eq_norm_sq (u τ)
      rw [hfn] at hinn
      exact hinn.congr_deriv (by rw [real_inner_comm (u' s) (u s)]; ring)
    have hexp : HasDerivAt (fun τ ↦ Real.exp (lam * τ)) (lam * Real.exp (lam * s)) s := by
      simpa [mul_comm] using ((hasDerivAt_id s).const_mul lam).exp
    exact hexp.mul hsq
  · have hu'_eq : u' s = Matrix.toEuclideanLin (k₀ - kInf) (y - f s) -
        Matrix.toEuclideanLin kInf (u s) := by
      dsimp only [u', u]; rw [toEuclideanLin_sub_apply]; simp only [map_sub]; abel
    have hinner_le : 2 * ⟪u s, u' s⟫ ≤
        ‖k₀ - kInf‖ ^ 2 * ‖f s - y‖ ^ 2 / lam - lam * ‖u s‖ ^ 2 := by
      rw [hu'_eq, inner_sub_right]
      have h1 : ⟪u s, Matrix.toEuclideanLin (k₀ - kInf) (y - f s)⟫ ≤
          ‖u s‖ * (‖k₀ - kInf‖ * ‖f s - y‖) :=
        (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
          ((norm_toEuclideanLin_mulVec_le (k₀ - kInf) (y - f s)).trans_eq
            (by rw [norm_sub_rev y (f s)])) (norm_nonneg _))
      have hyoung : 2 * (‖u s‖ * (‖k₀ - kInf‖ * ‖f s - y‖)) ≤
          ‖k₀ - kInf‖ ^ 2 * ‖f s - y‖ ^ 2 / lam + lam * ‖u s‖ ^ 2 := by
        rw [← sub_nonneg]
        refine (div_nonneg (sq_nonneg (‖k₀ - kInf‖ * ‖f s - y‖ - lam * ‖u s‖)) hlam.le).trans_eq ?_
        field_simp [hlam.ne']; ring
      have h2 : lam * ‖u s‖ ^ 2 ≤ ⟪u s, Matrix.toEuclideanLin kInf (u s)⟫ :=
        symmLamMin_mul_norm_sq_le_inner (isSymm_limitingNTKMatrix Φ Φ' 𝒳) (u s)
      linarith
    linarith [mul_le_mul_of_nonneg_left hinner_le (Real.exp_pos (lam * s)).le]

/-- Deterministic uniform-in-time Grönwall bound on
`‖f^{\mathrm{lin}}(\mathcal{X}; \overline{\theta}_t) - G_t^{\mathcal{X}}(f_0)‖ ^ 2`
holding for all `θ₀` and `t ≥ 0`. -/
theorem norm_linearizedNetVec_sub_gpTrainSample_sq_le_uniform {n₀ n₁ n : ℕ} (Φ Φ' : ℝ → ℝ)
    {𝒳 : Fin n → EuclideanSpace ℝ (Fin n₀)}
    (hlam : 0 < symmLamMin (limitingNTKMatrix Φ Φ' 𝒳)) (y : EuclideanSpace ℝ (Fin n))
    (θ₀ : ParamSpace n₀ n₁) {t : ℝ} (ht : 0 ≤ t) :
    ‖linearizedNetVec Φ Φ' 𝒳 θ₀ (linParamFlow Φ Φ' 𝒳 y θ₀ t) -
        gpTrainSample Φ Φ' 𝒳 y t (shallowNetVec Φ (Fin.snoc 𝒳 0) θ₀)‖ ^ 2 ≤
      ((1 - Real.exp (-symmLamMin (limitingNTKMatrix Φ Φ' 𝒳) * t)) /
          symmLamMin (limitingNTKMatrix Φ Φ' 𝒳) ^ 2) *
        (‖empiricalNTKMatrix Φ Φ' 𝒳 θ₀ - limitingNTKMatrix Φ Φ' 𝒳‖ ^ 2 *
          ‖shallowNetVec Φ 𝒳 θ₀ - y‖ ^ 2) := by
  set k₀ := empiricalNTKMatrix Φ Φ' 𝒳 θ₀
  set kInf := limitingNTKMatrix Φ Φ' 𝒳
  set lam := symmLamMin kInf
  set A := ‖k₀ - kInf‖ ^ 2 * ‖shallowNetVec Φ 𝒳 θ₀ - y‖ ^ 2
  obtain ⟨φ', hφ_deriv, hφ_le⟩ := hasDerivAt_exp_mul_trainDiff_sq Φ Φ' hlam y θ₀
  let φ : ℝ → ℝ := fun s ↦ Real.exp (lam * s) *
    ‖linearizedNetVec Φ Φ' 𝒳 θ₀ (linParamFlow Φ Φ' 𝒳 y θ₀ s) -
      gpTrainSample Φ Φ' 𝒳 y s (shallowNetVec Φ (Fin.snoc 𝒳 0) θ₀)‖ ^ 2
  let ψ : ℝ → ℝ := fun s ↦ ((Real.exp (lam * s) - 1) / lam ^ 2) * A
  have hψ : ∀ s : ℝ, HasDerivAt ψ (Real.exp (lam * s) * (A / lam)) s := fun s ↦ by
    have hexp : HasDerivAt (fun τ ↦ Real.exp (lam * τ) - 1) (lam * Real.exp (lam * s)) s := by
      simpa [mul_comm] using (((hasDerivAt_id s).const_mul lam).exp).sub_const 1
    exact ((hexp.div_const (lam ^ 2)).mul_const A).congr_deriv (by field_simp [hlam.ne'])
  have hmon := le_of_hasDerivAt_nonneg (F := fun s ↦ ψ s - φ s)
    (fun s ↦ (hψ s).sub (hφ_deriv s)) (fun s hs ↦ by
      have hres : ‖linearizedNetVec Φ Φ' 𝒳 θ₀ (linParamFlow Φ Φ' 𝒳 y θ₀ s) - y‖ ≤
          ‖shallowNetVec Φ 𝒳 θ₀ - y‖ := by
        rw [linearizedNetVec_linParamFlow_sub]
        exact norm_exp_neg_smul_toEuclideanLin_le_self
          (posSemidef_empiricalNTKMatrix Φ Φ' 𝒳 θ₀) hs _
      have hres_sq := pow_le_pow_left₀ (norm_nonneg _) hres 2
      have hbound : φ' s ≤ Real.exp (lam * s) * (A / lam) :=
        (hφ_le s).trans (mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left hres_sq (sq_nonneg _)) hlam.le)
          (Real.exp_pos _).le)
      linarith) ht
  have h0 : ψ 0 - φ 0 = 0 := by simp [ψ, φ, gpTrainSample_zero_snoc]
  have hmul := mul_le_mul_of_nonneg_left (show φ t ≤ ψ t by linarith) (Real.exp_pos (-lam * t)).le
  have hlhs : Real.exp (-lam * t) * φ t =
      ‖linearizedNetVec Φ Φ' 𝒳 θ₀ (linParamFlow Φ Φ' 𝒳 y θ₀ t) -
        gpTrainSample Φ Φ' 𝒳 y t (shallowNetVec Φ (Fin.snoc 𝒳 0) θ₀)‖ ^ 2 := by
    dsimp [φ]; rw [← mul_assoc, ← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero, one_mul]
  have hrhs : Real.exp (-lam * t) * ψ t = ((1 - Real.exp (-lam * t)) / lam ^ 2) * A := by
    dsimp [ψ]
    have hexp_prod : Real.exp (-lam * t) * (Real.exp (lam * t) - 1) =
        1 - Real.exp (-lam * t) := by
      rw [mul_sub, ← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero, mul_one]
    calc Real.exp (-lam * t) * (((Real.exp (lam * t) - 1) / lam ^ 2) * A)
        = (Real.exp (-lam * t) * (Real.exp (lam * t) - 1)) / lam ^ 2 * A := by ring
      _ = ((1 - Real.exp (-lam * t)) / lam ^ 2) * A := by rw [hexp_prod]
  rwa [hlhs, hrhs] at hmul

/-- Deterministic good-event Grönwall bound: whenever
`‖k₀(θ₀) - k_∞‖_F ≤ symmLamMin k_∞ / 2`, the squared training difference decays as
`(t * exp(-symmLamMin k_∞ * t) / symmLamMin k_∞) * ‖k₀ - k_∞‖_F ^ 2 * ‖f₀ - y‖ ^ 2`. -/
theorem norm_linearizedNetVec_sub_gpTrainSample_sq_le_exp_of_frobenius_le {n₀ n₁ n : ℕ}
    (Φ Φ' : ℝ → ℝ) {𝒳 : Fin n → EuclideanSpace ℝ (Fin n₀)}
    (hlam : 0 < symmLamMin (limitingNTKMatrix Φ Φ' 𝒳)) (y : EuclideanSpace ℝ (Fin n))
    {θ₀ : ParamSpace n₀ n₁}
    (hgood : ‖empiricalNTKMatrix Φ Φ' 𝒳 θ₀ - limitingNTKMatrix Φ Φ' 𝒳‖ ≤
      symmLamMin (limitingNTKMatrix Φ Φ' 𝒳) / 2) {t : ℝ} (ht : 0 ≤ t) :
    ‖linearizedNetVec Φ Φ' 𝒳 θ₀ (linParamFlow Φ Φ' 𝒳 y θ₀ t) -
        gpTrainSample Φ Φ' 𝒳 y t (shallowNetVec Φ (Fin.snoc 𝒳 0) θ₀)‖ ^ 2 ≤
      (t * Real.exp (-symmLamMin (limitingNTKMatrix Φ Φ' 𝒳) * t) /
          symmLamMin (limitingNTKMatrix Φ Φ' 𝒳)) *
        (‖empiricalNTKMatrix Φ Φ' 𝒳 θ₀ - limitingNTKMatrix Φ Φ' 𝒳‖ ^ 2 *
          ‖shallowNetVec Φ 𝒳 θ₀ - y‖ ^ 2) := by
  set k₀ := empiricalNTKMatrix Φ Φ' 𝒳 θ₀
  set kInf := limitingNTKMatrix Φ Φ' 𝒳
  set lam := symmLamMin kInf
  set A := ‖k₀ - kInf‖ ^ 2 * ‖shallowNetVec Φ 𝒳 θ₀ - y‖ ^ 2
  have hk₀_lam : lam / 2 ≤ symmLamMin k₀ :=
    symmLamMin_div_two_le_of_frobenius_le (isSymm_empiricalNTKMatrix Φ Φ' 𝒳 θ₀)
      (isSymm_limitingNTKMatrix Φ Φ' 𝒳) hgood
  obtain ⟨φ', hφ_deriv, hφ_le⟩ := hasDerivAt_exp_mul_trainDiff_sq Φ Φ' hlam y θ₀
  let φ : ℝ → ℝ := fun s ↦ Real.exp (lam * s) *
    ‖linearizedNetVec Φ Φ' 𝒳 θ₀ (linParamFlow Φ Φ' 𝒳 y θ₀ s) -
      gpTrainSample Φ Φ' 𝒳 y s (shallowNetVec Φ (Fin.snoc 𝒳 0) θ₀)‖ ^ 2
  let ψ : ℝ → ℝ := fun s ↦ s * (A / lam)
  have hψ : ∀ s : ℝ, HasDerivAt ψ (A / lam) s := fun s ↦ by
    simpa using (hasDerivAt_id s).mul_const (A / lam)
  have hmon := le_of_hasDerivAt_nonneg (F := fun s ↦ ψ s - φ s)
    (fun s ↦ (hψ s).sub (hφ_deriv s)) (fun s hs ↦ by
      have hres : ‖linearizedNetVec Φ Φ' 𝒳 θ₀ (linParamFlow Φ Φ' 𝒳 y θ₀ s) - y‖ ≤
          Real.exp (-(lam / 2) * s) * ‖shallowNetVec Φ 𝒳 θ₀ - y‖ :=
        (norm_linearizedNetVec_linParamFlow_sub_le Φ Φ' 𝒳 y θ₀ hs).trans
          (mul_le_mul_of_nonneg_right
            (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hk₀_lam) hs))
            (norm_nonneg _))
      have hres_sq : ‖linearizedNetVec Φ Φ' 𝒳 θ₀ (linParamFlow Φ Φ' 𝒳 y θ₀ s) - y‖ ^ 2 ≤
          Real.exp (-lam * s) * ‖shallowNetVec Φ 𝒳 θ₀ - y‖ ^ 2 := by
        refine (pow_le_pow_left₀ (norm_nonneg _) hres 2).trans_eq ?_
        rw [mul_pow, sq (Real.exp _), ← Real.exp_add]
        congr 2; ring
      have hbound : φ' s ≤ A / lam := by
        refine (hφ_le s).trans ?_
        calc Real.exp (lam * s) *
              (‖k₀ - kInf‖ ^ 2 *
                ‖linearizedNetVec Φ Φ' 𝒳 θ₀ (linParamFlow Φ Φ' 𝒳 y θ₀ s) - y‖ ^ 2 / lam)
            ≤ Real.exp (lam * s) *
                (‖k₀ - kInf‖ ^ 2 * (Real.exp (-lam * s) * ‖shallowNetVec Φ 𝒳 θ₀ - y‖ ^ 2) /
                  lam) :=
              mul_le_mul_of_nonneg_left
                (div_le_div_of_nonneg_right
                  (mul_le_mul_of_nonneg_left hres_sq (sq_nonneg _)) hlam.le)
                (Real.exp_pos _).le
          _ = (Real.exp (lam * s) * Real.exp (-lam * s)) * (A / lam) := by dsimp [A]; ring
          _ = A / lam := by rw [← Real.exp_add, neg_mul, add_neg_cancel, Real.exp_zero, one_mul]
      linarith) ht
  have h0 : ψ 0 - φ 0 = 0 := by simp [ψ, φ, gpTrainSample_zero_snoc]
  have hmul := mul_le_mul_of_nonneg_left (show φ t ≤ ψ t by linarith) (Real.exp_pos (-lam * t)).le
  have hlhs : Real.exp (-lam * t) * φ t =
      ‖linearizedNetVec Φ Φ' 𝒳 θ₀ (linParamFlow Φ Φ' 𝒳 y θ₀ t) -
        gpTrainSample Φ Φ' 𝒳 y t (shallowNetVec Φ (Fin.snoc 𝒳 0) θ₀)‖ ^ 2 := by
    dsimp [φ]; rw [← mul_assoc, ← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero, one_mul]
  rw [hlhs] at hmul
  exact hmul.trans_eq (by dsimp [ψ]; ring)

private lemma norm_linearizedNetVec_sub_gpTrainSample_sq_le_four_mul {n₀ n₁ n : ℕ}
    {Φ Φ' : ℝ → ℝ} (hΦ : IsBoundedLipActivation Φ Φ')
    (𝒳 : Fin n → EuclideanSpace ℝ (Fin n₀)) (y : EuclideanSpace ℝ (Fin n))
    (θ₀ : ParamSpace n₀ n₁) {t : ℝ} (ht : 0 ≤ t) :
    ‖linearizedNetVec Φ Φ' 𝒳 θ₀ (linParamFlow Φ Φ' 𝒳 y θ₀ t) -
        gpTrainSample Φ Φ' 𝒳 y t (shallowNetVec Φ (Fin.snoc 𝒳 0) θ₀)‖ ^ 2 ≤
      4 * ‖shallowNetVec Φ 𝒳 θ₀ - y‖ ^ 2 := by
  set f_t := linearizedNetVec Φ Φ' 𝒳 θ₀ (linParamFlow Φ Φ' 𝒳 y θ₀ t)
  set g_t := gpTrainSample Φ Φ' 𝒳 y t (shallowNetVec Φ (Fin.snoc 𝒳 0) θ₀)
  set r₀ := shallowNetVec Φ 𝒳 θ₀ - y
  have hf_le : ‖f_t - y‖ ≤ ‖r₀‖ := by
    rw [linearizedNetVec_linParamFlow_sub]
    exact norm_exp_neg_smul_toEuclideanLin_le_self (posSemidef_empiricalNTKMatrix Φ Φ' 𝒳 θ₀) ht r₀
  have hg_le : ‖g_t - y‖ ≤ ‖r₀‖ := by
    rw [gpTrainSample_sub]
    change ‖Matrix.toEuclideanLin _ (initProj (shallowNetVec Φ (Fin.snoc 𝒳 0) θ₀) - y)‖ ≤ ‖r₀‖
    rw [initProj_shallowNetVec_snoc]
    exact norm_exp_neg_smul_toEuclideanLin_le_self (hΦ.posSemidef_limitingNTKMatrix 𝒳) ht r₀
  rw [show f_t - g_t = (f_t - y) - (g_t - y) by abel]
  linarith [sq_sub_le_two_mul_sq (f_t - y) (g_t - y),
    pow_le_pow_left₀ (norm_nonneg _) hf_le 2, pow_le_pow_left₀ (norm_nonneg _) hg_le 2]

private lemma linearizedNet_sub_gpTestSample_eq {n₀ n₁ n : ℕ} (Φ Φ' : ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin n₀)) (𝒳 : Fin n → EuclideanSpace ℝ (Fin n₀))
    (y : EuclideanSpace ℝ (Fin n)) (θ₀ : ParamSpace n₀ n₁) (t : ℝ) :
    linearizedNet Φ Φ' x θ₀ (linParamFlow Φ Φ' 𝒳 y θ₀ t) -
        gpTestSample Φ Φ' 𝒳 y t x (shallowNetVec Φ (Fin.snoc 𝒳 x) θ₀) =
      -⟪empiricalNTKTestVec Φ Φ' x 𝒳 θ₀,
          Matrix.toEuclideanLin (matrixIt t (empiricalNTKMatrix Φ Φ' 𝒳 θ₀))
            (shallowNetVec Φ 𝒳 θ₀ - y)⟫ +
        ⟪limitingNTKTestVec Φ Φ' x 𝒳,
          Matrix.toEuclideanLin (matrixIt t (limitingNTKMatrix Φ Φ' 𝒳))
            (shallowNetVec Φ 𝒳 θ₀ - y)⟫ := by
  rw [linearizedNet_linParamFlow, gpTestSample_def, last_shallowNetVec_snoc]
  have hinit : (WithLp.toLp 2 fun i : Fin n ↦
      (shallowNetVec Φ (Fin.snoc 𝒳 x) θ₀).ofLp i.castSucc) = shallowNetVec Φ 𝒳 θ₀ :=
    initProj_shallowNetVec_snoc Φ 𝒳 x θ₀
  rw [hinit]; ring

/-- Deterministic time-uniform good-event bound on the squared test-point difference when
`‖k₀(θ₀) - k_∞‖_F ≤ symmLamMin k_∞ / 2`. -/
theorem sq_linearizedNet_sub_gpTestSample_le_of_frobenius_le {n₀ n₁ n : ℕ} (Φ Φ' : ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin n₀)) {𝒳 : Fin n → EuclideanSpace ℝ (Fin n₀)}
    (hlam : 0 < symmLamMin (limitingNTKMatrix Φ Φ' 𝒳)) (y : EuclideanSpace ℝ (Fin n))
    {θ₀ : ParamSpace n₀ n₁}
    (hgood : ‖empiricalNTKMatrix Φ Φ' 𝒳 θ₀ - limitingNTKMatrix Φ Φ' 𝒳‖ ≤
      symmLamMin (limitingNTKMatrix Φ Φ' 𝒳) / 2) {t : ℝ} (ht : 0 ≤ t) :
    (linearizedNet Φ Φ' x θ₀ (linParamFlow Φ Φ' 𝒳 y θ₀ t) -
        gpTestSample Φ Φ' 𝒳 y t x (shallowNetVec Φ (Fin.snoc 𝒳 x) θ₀)) ^ 2 ≤
      (8 / symmLamMin (limitingNTKMatrix Φ Φ' 𝒳) ^ 2) *
          (‖empiricalNTKTestVec Φ Φ' x 𝒳 θ₀ - limitingNTKTestVec Φ Φ' x 𝒳‖ ^ 2 *
            ‖shallowNetVec Φ 𝒳 θ₀ - y‖ ^ 2) +
        (32 * ‖limitingNTKTestVec Φ Φ' x 𝒳‖ ^ 2 /
            symmLamMin (limitingNTKMatrix Φ Φ' 𝒳) ^ 4) *
          (‖empiricalNTKMatrix Φ Φ' 𝒳 θ₀ - limitingNTKMatrix Φ Φ' 𝒳‖ ^ 2 *
            ‖shallowNetVec Φ 𝒳 θ₀ - y‖ ^ 2) := by
  set k₀ := empiricalNTKMatrix Φ Φ' 𝒳 θ₀
  set kInf := limitingNTKMatrix Φ Φ' 𝒳
  set lam := symmLamMin kInf
  set k₀x := empiricalNTKTestVec Φ Φ' x 𝒳 θ₀
  set kInfx := limitingNTKTestVec Φ Φ' x 𝒳
  set r₀ := shallowNetVec Φ 𝒳 θ₀ - y
  have hk₀_lam : lam / 2 ≤ symmLamMin k₀ :=
    symmLamMin_div_two_le_of_frobenius_le (isSymm_empiricalNTKMatrix Φ Φ' 𝒳 θ₀)
      (isSymm_limitingNTKMatrix Φ Φ' 𝒳) hgood
  have hk₀_pos : 0 < symmLamMin k₀ := by linarith
  have hsplit : linearizedNet Φ Φ' x θ₀ (linParamFlow Φ Φ' 𝒳 y θ₀ t) -
        gpTestSample Φ Φ' 𝒳 y t x (shallowNetVec Φ (Fin.snoc 𝒳 x) θ₀) =
      -⟪k₀x - kInfx, Matrix.toEuclideanLin (matrixIt t k₀) r₀⟫ -
        ⟪kInfx, Matrix.toEuclideanLin (matrixIt t k₀ - matrixIt t kInf) r₀⟫ := by
    rw [linearizedNet_sub_gpTestSample_eq, inner_sub_left, toEuclideanLin_sub_apply,
      inner_sub_right]
    dsimp only [k₀, kInf, k₀x, kInfx, r₀]; ring
  have hIt_k0 : ‖Matrix.toEuclideanLin (matrixIt t k₀) r₀‖ ≤ (2 / lam) * ‖r₀‖ := by
    refine (norm_matrixIt_le_inv_of_symmLamMin_pos (isSymm_empiricalNTKMatrix Φ Φ' 𝒳 θ₀)
      hk₀_pos ht r₀).trans ?_
    have hinv : (symmLamMin k₀)⁻¹ ≤ 2 / lam := by
      rw [show (2 : ℝ) / lam = (lam / 2)⁻¹ by rw [inv_div]]
      exact inv_anti₀ (by positivity) hk₀_lam
    exact mul_le_mul_of_nonneg_right hinv (norm_nonneg r₀)
  have hIt_diff : ‖Matrix.toEuclideanLin (matrixIt t k₀ - matrixIt t kInf) r₀‖ ≤
      (4 / lam ^ 2) * ‖k₀ - kInf‖ * ‖r₀‖ := by
    refine (norm_matrixIt_sub_toEuclideanLin_le (isSymm_empiricalNTKMatrix Φ Φ' 𝒳 θ₀)
      (isSymm_limitingNTKMatrix Φ Φ' 𝒳) (μ := lam / 2) (by positivity) hk₀_lam
      (by linarith) ht r₀).trans_eq ?_
    field_simp [hlam.ne']; ring
  have hterm1 : |-⟪k₀x - kInfx, Matrix.toEuclideanLin (matrixIt t k₀) r₀⟫| ≤
      (2 / lam) * ‖k₀x - kInfx‖ * ‖r₀‖ := by
    rw [abs_neg]
    exact ((abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left hIt_k0 (norm_nonneg _))).trans_eq (by ring)
  have hterm2 : |⟪kInfx, Matrix.toEuclideanLin (matrixIt t k₀ - matrixIt t kInf) r₀⟫| ≤
      (4 * ‖kInfx‖ / lam ^ 2) * ‖k₀ - kInf‖ * ‖r₀‖ :=
    ((abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left hIt_diff (norm_nonneg _))).trans_eq (by ring)
  have habs : |linearizedNet Φ Φ' x θ₀ (linParamFlow Φ Φ' 𝒳 y θ₀ t) -
        gpTestSample Φ Φ' 𝒳 y t x (shallowNetVec Φ (Fin.snoc 𝒳 x) θ₀)| ≤
      (2 / lam) * ‖k₀x - kInfx‖ * ‖r₀‖ +
        (4 * ‖kInfx‖ / lam ^ 2) * ‖k₀ - kInf‖ * ‖r₀‖ := by
    rw [hsplit]; exact (abs_sub _ _).trans (add_le_add hterm1 hterm2)
  rw [← sq_abs]
  exact ((pow_le_pow_left₀ (abs_nonneg _) habs 2).trans (sq_add_le_two_mul_sq _ _)).trans_eq
    (by ring)

/-- Deterministic unconditional polynomial-time bound on the squared test-point difference, used
on the eigenvalue bad event `Ω_*`. -/
theorem sq_linearizedNet_sub_gpTestSample_le_time {n₀ n₁ n : ℕ} (Φ Φ' : ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin n₀)) {𝒳 : Fin n → EuclideanSpace ℝ (Fin n₀)}
    (hlam : 0 < symmLamMin (limitingNTKMatrix Φ Φ' 𝒳)) (y : EuclideanSpace ℝ (Fin n))
    (θ₀ : ParamSpace n₀ n₁) {t : ℝ} (ht : 0 ≤ t) :
    (linearizedNet Φ Φ' x θ₀ (linParamFlow Φ Φ' 𝒳 y θ₀ t) -
        gpTestSample Φ Φ' 𝒳 y t x (shallowNetVec Φ (Fin.snoc 𝒳 x) θ₀)) ^ 2 ≤
      (1 + t ^ 2) *
        (‖empiricalNTKTestVec Φ Φ' x 𝒳 θ₀‖ ^ 4 + ‖shallowNetVec Φ 𝒳 θ₀ - y‖ ^ 4 +
          2 * (‖limitingNTKTestVec Φ Φ' x 𝒳‖ / symmLamMin (limitingNTKMatrix Φ Φ' 𝒳)) ^ 2 *
            ‖shallowNetVec Φ 𝒳 θ₀ - y‖ ^ 2) := by
  set k₀ := empiricalNTKMatrix Φ Φ' 𝒳 θ₀
  set kInf := limitingNTKMatrix Φ Φ' 𝒳
  set lam := symmLamMin kInf
  set k₀x := empiricalNTKTestVec Φ Φ' x 𝒳 θ₀
  set kInfx := limitingNTKTestVec Φ Φ' x 𝒳
  set r₀ := shallowNetVec Φ 𝒳 θ₀ - y
  have h1 : |-⟪k₀x, Matrix.toEuclideanLin (matrixIt t k₀) r₀⟫| ≤ t * ‖k₀x‖ * ‖r₀‖ := by
    rw [abs_neg]
    exact ((abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
      (norm_matrixIt_toEuclideanLin_le_time (posSemidef_empiricalNTKMatrix Φ Φ' 𝒳 θ₀) ht r₀)
      (norm_nonneg _))).trans_eq (by ring)
  have h2 : |⟪kInfx, Matrix.toEuclideanLin (matrixIt t kInf) r₀⟫| ≤
      (‖kInfx‖ / lam) * ‖r₀‖ :=
    ((abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
      (norm_matrixIt_le_inv_of_symmLamMin_pos (isSymm_limitingNTKMatrix Φ Φ' 𝒳) hlam ht r₀)
      (norm_nonneg _))).trans_eq (by rw [div_eq_mul_inv]; ring)
  have habs : |linearizedNet Φ Φ' x θ₀ (linParamFlow Φ Φ' 𝒳 y θ₀ t) -
        gpTestSample Φ Φ' 𝒳 y t x (shallowNetVec Φ (Fin.snoc 𝒳 x) θ₀)| ≤
      t * ‖k₀x‖ * ‖r₀‖ + (‖kInfx‖ / lam) * ‖r₀‖ := by
    rw [linearizedNet_sub_gpTestSample_eq]; exact (abs_add_le _ _).trans (add_le_add h1 h2)
  rw [← sq_abs]
  have hsq := (pow_le_pow_left₀ (abs_nonneg _) habs 2).trans (sq_add_le_two_mul_sq _ _)
  nlinarith [sq_nonneg (t * (‖k₀x‖ ^ 2 - ‖r₀‖ ^ 2)), sq_nonneg ‖k₀x‖, sq_nonneg ‖r₀‖, sq_nonneg t,
    mul_nonneg (sq_nonneg (‖kInfx‖ / lam)) (sq_nonneg ‖r₀‖)]

end DeterministicTrajectoryBounds

/-! ### 4. Linearized-to-GP Training and Test $2$-Wasserstein Convergence -/

section MainLinearConvergence

private lemma memLp_two_fLinTrain {n₀ n₁ n : ℕ} {Φ Φ' : ℝ → ℝ}
    (hΦ : IsBoundedLipActivation Φ Φ') (𝒳 : Fin n → EuclideanSpace ℝ (Fin n₀))
    (y : EuclideanSpace ℝ (Fin n)) {t : ℝ} (ht : 0 ≤ t) :
    MemLp (fun θ₀ : ParamSpace n₀ n₁ ↦ linearizedNetVec Φ Φ' 𝒳 θ₀ (linParamFlow Φ Φ' 𝒳 y θ₀ t))
      2 (gaussianInitMeasure n₀ n₁) := by
  let P := gaussianInitMeasure n₀ n₁
  let f := fun θ₀ : ParamSpace n₀ n₁ ↦ linearizedNetVec Φ Φ' 𝒳 θ₀ (linParamFlow Φ Φ' 𝒳 y θ₀ t)
  have hf_cont : Continuous f := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)
    simp_rw [linearizedNetVec_ofLp_apply, linearizedNet_def]
    exact (continuous_shallowNet hΦ.continuous (𝒳 i)).add
      ((continuous_shallowNetGrad_init hΦ (𝒳 i)).inner
        ((continuous_linParamFlow_init hΦ.continuous hΦ.continuous_deriv 𝒳 y t).sub continuous_id))
  refine (memLp_two_iff_integrable_sq_norm hf_cont.aestronglyMeasurable).mpr ?_
  have hdom : Integrable (fun θ₀ : ParamSpace n₀ n₁ ↦
      2 * ‖shallowNetVec Φ 𝒳 θ₀ - y‖ ^ 2 + 2 * ‖y‖ ^ 2) P :=
    ((integrable_norm_shallowNetVec_sub_pow hΦ 𝒳 y 2).const_mul 2).add (integrable_const _)
  refine hdom.mono' (hf_cont.norm.pow 2).aestronglyMeasurable
    (Filter.Eventually.of_forall fun θ₀ ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  have h1 : ‖f θ₀ - y‖ ≤ ‖shallowNetVec Φ 𝒳 θ₀ - y‖ := by
    dsimp [f]; rw [linearizedNetVec_linParamFlow_sub]
    exact norm_exp_neg_smul_toEuclideanLin_le_self (posSemidef_empiricalNTKMatrix Φ Φ' 𝒳 θ₀) ht _
  have hle : ‖f θ₀‖ ≤ ‖shallowNetVec Φ 𝒳 θ₀ - y‖ + ‖y‖ := by
    linarith [norm_le_norm_sub_add (f θ₀) y]
  exact (pow_le_pow_left₀ (norm_nonneg _) hle 2).trans (sq_add_le_two_mul_sq _ _)

private lemma memLp_two_gInitTrain {n₀ n₁ n : ℕ} {Φ Φ' : ℝ → ℝ}
    (hΦ : IsBoundedLipActivation Φ Φ') (𝒳 : Fin n → EuclideanSpace ℝ (Fin n₀))
    (y : EuclideanSpace ℝ (Fin n)) {t : ℝ} (ht : 0 ≤ t) :
    MemLp (fun θ₀ : ParamSpace n₀ n₁ ↦
      gpTrainSample Φ Φ' 𝒳 y t (shallowNetVec Φ (Fin.snoc 𝒳 0) θ₀))
      2 (gaussianInitMeasure n₀ n₁) := by
  let P := gaussianInitMeasure n₀ n₁
  let g := fun θ₀ : ParamSpace n₀ n₁ ↦
    gpTrainSample Φ Φ' 𝒳 y t (shallowNetVec Φ (Fin.snoc 𝒳 0) θ₀)
  have hg_cont : Continuous g :=
    (continuous_gpTrainSample Φ Φ' 𝒳 y t).comp
      (continuous_shallowNetVec hΦ.continuous (Fin.snoc 𝒳 0))
  refine (memLp_two_iff_integrable_sq_norm hg_cont.aestronglyMeasurable).mpr ?_
  have hdom : Integrable (fun θ₀ : ParamSpace n₀ n₁ ↦
      2 * ‖shallowNetVec Φ 𝒳 θ₀ - y‖ ^ 2 + 2 * ‖y‖ ^ 2) P :=
    ((integrable_norm_shallowNetVec_sub_pow hΦ 𝒳 y 2).const_mul 2).add (integrable_const _)
  refine hdom.mono' (hg_cont.norm.pow 2).aestronglyMeasurable
    (Filter.Eventually.of_forall fun θ₀ ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  have h1 : ‖g θ₀ - y‖ ≤ ‖shallowNetVec Φ 𝒳 θ₀ - y‖ := by
    dsimp [g]; rw [gpTrainSample_sub]
    change ‖Matrix.toEuclideanLin _ (initProj (shallowNetVec Φ (Fin.snoc 𝒳 0) θ₀) - y)‖ ≤ _
    rw [initProj_shallowNetVec_snoc]
    exact norm_exp_neg_smul_toEuclideanLin_le_self (hΦ.posSemidef_limitingNTKMatrix 𝒳) ht _
  have hle : ‖g θ₀‖ ≤ ‖shallowNetVec Φ 𝒳 θ₀ - y‖ + ‖y‖ := by
    linarith [norm_le_norm_sub_add (g θ₀) y]
  exact (pow_le_pow_left₀ (norm_nonneg _) hle 2).trans (sq_add_le_two_mul_sq _ _)

private lemma integral_sq_mul_res_sq_le {n₀ n : ℕ} {Φ Φ' : ℝ → ℝ}
    (hΦ : IsBoundedLipActivation Φ Φ') (𝒳 : Fin n → EuclideanSpace ℝ (Fin n₀))
    (y : EuclideanSpace ℝ (Fin n)) (G : ∀ {n₁ : ℕ}, ParamSpace n₀ n₁ → ℝ)
    (hG_ae : ∀ {n₁ : ℕ}, AEStronglyMeasurable (fun θ₀ : ParamSpace n₀ n₁ ↦ (G θ₀) ^ 2)
      (gaussianInitMeasure n₀ n₁))
    (hG4_int : ∀ {n₁ : ℕ}, Integrable (fun θ₀ : ParamSpace n₀ n₁ ↦ (G θ₀) ^ 4)
      (gaussianInitMeasure n₀ n₁))
    {C_G : ℝ} (hCG_pos : 0 < C_G)
    (hG4_le : ∀ {n₁ : ℕ}, 1 ≤ n₁ →
      ∫ θ₀, (G (n₁ := n₁) θ₀) ^ 4 ∂(gaussianInitMeasure n₀ n₁) ≤ C_G / (n₁ : ℝ) ^ ((4 : ℝ) / 2)) :
    ∃ C_prod > 0, ∀ {n₁ : ℕ}, 1 ≤ n₁ →
      Integrable (fun θ₀ : ParamSpace n₀ n₁ ↦ (G θ₀) ^ 2 * ‖shallowNetVec Φ 𝒳 θ₀ - y‖ ^ 2)
        (gaussianInitMeasure n₀ n₁) ∧
      ∫ θ₀, (G θ₀) ^ 2 * ‖shallowNetVec Φ 𝒳 θ₀ - y‖ ^ 2 ∂(gaussianInitMeasure n₀ n₁) ≤
        C_prod / (n₁ : ℝ) := by
  set M₄ : ℝ := 32 * (n : ℝ) ^ 2 * funcSupNorm Φ ^ 4 + 8 * ‖y‖ ^ 4 + 1
  have hM₄_pos : 0 < M₄ := by dsimp [M₄]; positivity
  refine ⟨Real.sqrt C_G * Real.sqrt M₄, by positivity, fun {n₁} hn₁ ↦ ?_⟩
  let P := gaussianInitMeasure n₀ n₁
  let X : ParamSpace n₀ n₁ → ℝ := fun θ₀ ↦ (G θ₀) ^ 2
  let Y : ParamSpace n₀ n₁ → ℝ := fun θ₀ ↦ ‖shallowNetVec Φ 𝒳 θ₀ - y‖ ^ 2
  have hY_ae : AEStronglyMeasurable Y P :=
    (((continuous_shallowNetVec hΦ.continuous 𝒳).sub
      continuous_const).norm.pow 2).aestronglyMeasurable
  have hX2 : Integrable (fun θ₀ ↦ X θ₀ ^ 2) P := by simpa only [X, ← pow_mul] using hG4_int
  have hY2 : Integrable (fun θ₀ ↦ Y θ₀ ^ 2) P := by
    simpa only [Y, ← pow_mul] using integrable_norm_shallowNetVec_sub_pow hΦ 𝒳 y 4
  obtain ⟨hint, hcs⟩ := integrable_and_cauchy_schwarz hG_ae hY_ae hX2 hY2
  refine ⟨hint, hcs.trans ?_⟩
  have hn₁_pos : (0 : ℝ) < (n₁ : ℝ) := by exact_mod_cast hn₁
  have hX_le : ∫ θ₀, X θ₀ ^ 2 ∂P ≤ C_G / (n₁ : ℝ) ^ 2 := by
    have h := hG4_le (n₁ := n₁) hn₁
    rw [show (4 : ℝ) / 2 = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at h
    simpa only [X, ← pow_mul] using h
  have hY_le : ∫ θ₀, Y θ₀ ^ 2 ∂P ≤ M₄ := by
    have h := integral_norm_shallowNetVec_sub_pow_four_le (n₁ := n₁) hΦ 𝒳 y
    have h' : ∫ θ₀, Y θ₀ ^ 2 ∂P ≤ 32 * (n : ℝ) ^ 2 * funcSupNorm Φ ^ 4 + 8 * ‖y‖ ^ 4 := by
      simpa only [Y, ← pow_mul] using h
    dsimp [M₄]; linarith
  have hsqrtX : Real.sqrt (∫ θ₀, X θ₀ ^ 2 ∂P) ≤ Real.sqrt C_G / (n₁ : ℝ) :=
    (Real.sqrt_le_sqrt hX_le).trans_eq (by rw [Real.sqrt_div hCG_pos.le, Real.sqrt_sq hn₁_pos.le])
  exact (mul_le_mul hsqrtX (Real.sqrt_le_sqrt hY_le) (Real.sqrt_nonneg _)
    (by positivity)).trans_eq (div_mul_eq_mul_div _ _ _)

private lemma integral_frob_sq_mul_res_sq_le {n₀ n : ℕ} {Φ Φ' : ℝ → ℝ}
    (hΦ : IsBoundedLipActivation Φ Φ') (𝒳 : Fin n → EuclideanSpace ℝ (Fin n₀))
    (y : EuclideanSpace ℝ (Fin n)) :
    ∃ C_prod > 0, ∀ {n₁ : ℕ}, 1 ≤ n₁ →
      Integrable (fun θ₀ : ParamSpace n₀ n₁ ↦
        ‖empiricalNTKMatrix Φ Φ' 𝒳 θ₀ - limitingNTKMatrix Φ Φ' 𝒳‖ ^ 2 *
          ‖shallowNetVec Φ 𝒳 θ₀ - y‖ ^ 2) (gaussianInitMeasure n₀ n₁) ∧
      ∫ θ₀, ‖empiricalNTKMatrix Φ Φ' 𝒳 θ₀ - limitingNTKMatrix Φ Φ' 𝒳‖ ^ 2 *
          ‖shallowNetVec Φ 𝒳 θ₀ - y‖ ^ 2 ∂(gaussianInitMeasure n₀ n₁) ≤
        C_prod / (n₁ : ℝ) := by
  obtain ⟨C_K, hCK_pos, hCK⟩ :=
    integral_frobenius_empiricalNTKMatrix_sub_pow_le hΦ 𝒳 (p := 4) (by omega)
  exact integral_sq_mul_res_sq_le hΦ 𝒳 y
    (fun θ₀ ↦ ‖empiricalNTKMatrix Φ Φ' 𝒳 θ₀ - limitingNTKMatrix Φ Φ' 𝒳‖)
    ((((continuous_empiricalNTKMatrix hΦ.continuous hΦ.continuous_deriv 𝒳).sub
      continuous_const).norm.pow 2).aestronglyMeasurable)
    (integrable_frobenius_empiricalNTKMatrix_sub_pow hΦ 𝒳 4) hCK_pos
    (fun hn₁ ↦ by simpa using hCK hn₁)

/-- Unconditional time-uniform linearized training bound: under standard Gaussian initialization,
bounded-Lipschitz activation `(Φ, Φ')`, and `0 < symmLamMin (limitingNTKMatrix Φ Φ' 𝒳)`, there
exists `C > 0` independent of `n₁` and `t` such that
$\mathcal{W}_2^2(f^{\mathrm{lin}}(\mathcal{X}; \overline{\theta}_t), G_t(\mathcal{X})) \le
C / n_1$ for all `1 ≤ n₁` and `0 ≤ t`. -/
theorem linear_train_wasserstein_two_sq_uniform_le {n₀ n : ℕ} {Φ Φ' : ℝ → ℝ}
    (hΦ : IsBoundedLipActivation Φ Φ') {𝒳 : Fin n → EuclideanSpace ℝ (Fin n₀)}
    (hlam : 0 < symmLamMin (limitingNTKMatrix Φ Φ' 𝒳)) (y : EuclideanSpace ℝ (Fin n)) :
    ∃ C > 0, ∀ {n₁ : ℕ}, 1 ≤ n₁ → ∀ {t : ℝ}, 0 ≤ t →
      TauCeti.wassersteinEDist 2
        ((gaussianInitMeasure n₀ n₁).map
          (fun θ₀ ↦ linearizedNetVec Φ Φ' 𝒳 θ₀ (linParamFlow Φ Φ' 𝒳 y θ₀ t)))
        (gpTrainLaw Φ Φ' 𝒳 y t) ^ (2 : ℝ) ≤
        ENNReal.ofReal (C / (n₁ : ℝ)) := by
  set lam := symmLamMin (limitingNTKMatrix Φ Φ' 𝒳)
  obtain ⟨c_init, hc_init_pos, hc_init⟩ := gpTrainLaw_wasserstein_two_sq_init_le hΦ 𝒳 y
  obtain ⟨C_prod, hC_prod_pos, hC_prod⟩ := integral_frob_sq_mul_res_sq_le hΦ 𝒳 y
  set C : ℝ := 2 * (C_prod / lam ^ 2) + 2 * c_init
  refine ⟨C, by dsimp [C]; positivity, fun {n₁} hn₁ {t} ht ↦ ?_⟩
  let P := gaussianInitMeasure n₀ n₁
  let fLin := fun θ₀ : ParamSpace n₀ n₁ ↦ linearizedNetVec Φ Φ' 𝒳 θ₀ (linParamFlow Φ Φ' 𝒳 y θ₀ t)
  let gInit := fun θ₀ : ParamSpace n₀ n₁ ↦
    gpTrainSample Φ Φ' 𝒳 y t (shallowNetVec Φ (Fin.snoc 𝒳 0) θ₀)
  have hf_lp := memLp_two_fLinTrain (n₁ := n₁) hΦ 𝒳 y ht
  have hg_lp := memLp_two_gInitTrain (n₁ := n₁) hΦ 𝒳 y ht
  have _ : IsProbabilityMeasure (P.map gInit) := isProbMap hg_lp.aestronglyMeasurable.aemeasurable
  have htri := wasserstein_two_sq_triangle_le (P.map fLin) (P.map gInit) (gpTrainLaw Φ Φ' 𝒳 y t)
  have hw1 := wasserstein_two_sq_map_le_integral hf_lp hg_lp
  obtain ⟨hprod_int, hprod_le⟩ := hC_prod (n₁ := n₁) hn₁
  have hu_int : Integrable (fun θ₀ ↦ ‖fLin θ₀ - gInit θ₀‖ ^ 2) P :=
    (memLp_two_iff_integrable_sq_norm
      (hf_lp.aestronglyMeasurable.sub hg_lp.aestronglyMeasurable)).mp (hf_lp.sub hg_lp)
  have hint1 : ∫ θ₀, ‖fLin θ₀ - gInit θ₀‖ ^ 2 ∂P ≤ (C_prod / lam ^ 2) / (n₁ : ℝ) := by
    have hpt : ∀ θ₀, ‖fLin θ₀ - gInit θ₀‖ ^ 2 ≤
        (1 / lam ^ 2) * (‖empiricalNTKMatrix Φ Φ' 𝒳 θ₀ - limitingNTKMatrix Φ Φ' 𝒳‖ ^ 2 *
          ‖shallowNetVec Φ 𝒳 θ₀ - y‖ ^ 2) := fun θ₀ ↦ by
      refine (norm_linearizedNetVec_sub_gpTrainSample_sq_le_uniform Φ Φ' hlam y θ₀ ht).trans ?_
      have h1 : (1 - Real.exp (-lam * t)) / lam ^ 2 ≤ 1 / lam ^ 2 :=
        div_le_div_of_nonneg_right (by linarith [Real.exp_pos (-lam * t)]) (sq_nonneg lam)
      exact mul_le_mul_of_nonneg_right h1 (by positivity)
    refine (integral_mono hu_int (hprod_int.const_mul _) hpt).trans ?_
    rw [integral_const_mul]
    exact (mul_le_mul_of_nonneg_left hprod_le (by positivity)).trans_eq (by ring)
  have hw2 : TauCeti.wassersteinEDist 2 (P.map gInit) (gpTrainLaw Φ Φ' 𝒳 y t) ^ (2 : ℝ) ≤
      ENNReal.ofReal (c_init / (n₁ : ℝ)) := by
    refine (hc_init hn₁ ht).trans (ENNReal.ofReal_le_ofReal ?_)
    have hexp_le : Real.exp (-2 * lam * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    exact div_le_div_of_nonneg_right
      ((mul_le_mul_of_nonneg_left hexp_le hc_init_pos.le).trans_eq (mul_one _))
      (Nat.cast_nonneg n₁)
  exact two_mul_ofReal_add_le (by positivity) (by positivity) htri
    (hw1.trans (ENNReal.ofReal_le_ofReal hint1)) hw2 (by dsimp [C]; ring_nf; exact le_rfl)

/-- Sharp exponential linearized training bound plus eigenvalue-tail error: for every `1 ≤ p`,
there exist `C > 0` and `C_tail > 0` independent of `n₁` and `t` such that for all `1 ≤ n₁` and
`0 ≤ t`, $\mathcal{W}_2^2(f^{\mathrm{lin}}(\mathcal{X}; \overline{\theta}_t), G_t(\mathcal{X}))
\le C (t + 1) e^{-\lambda_{\min}^\infty t} / n_1 +
C_{\mathrm{tail}} / ((\lambda_{\min}^\infty)^p n_1^{p / 2})$. -/
theorem linear_train_wasserstein_two_sq_exp_add_tail {n₀ n : ℕ} {Φ Φ' : ℝ → ℝ}
    (hΦ : IsBoundedLipActivation Φ Φ') {𝒳 : Fin n → EuclideanSpace ℝ (Fin n₀)}
    (hlam : 0 < symmLamMin (limitingNTKMatrix Φ Φ' 𝒳)) (y : EuclideanSpace ℝ (Fin n))
    {p : ℕ} (hp : 1 ≤ p) :
    ∃ C C_tail : ℝ, 0 < C ∧ 0 < C_tail ∧ ∀ {n₁ : ℕ}, 1 ≤ n₁ → ∀ {t : ℝ}, 0 ≤ t →
      TauCeti.wassersteinEDist 2
        ((gaussianInitMeasure n₀ n₁).map
          (fun θ₀ ↦ linearizedNetVec Φ Φ' 𝒳 θ₀ (linParamFlow Φ Φ' 𝒳 y θ₀ t)))
        (gpTrainLaw Φ Φ' 𝒳 y t) ^ (2 : ℝ) ≤
        ENNReal.ofReal
          (C * (t + 1) * Real.exp (-symmLamMin (limitingNTKMatrix Φ Φ' 𝒳) * t) / (n₁ : ℝ) +
            C_tail / (symmLamMin (limitingNTKMatrix Φ Φ' 𝒳) ^ p *
              (n₁ : ℝ) ^ ((p : ℝ) / 2))) := by
  set lam := symmLamMin (limitingNTKMatrix Φ Φ' 𝒳)
  obtain ⟨c_init, hc_init_pos, hc_init⟩ := gpTrainLaw_wasserstein_two_sq_init_le hΦ 𝒳 y
  obtain ⟨C_prod, hC_prod_pos, hC_prod⟩ := integral_frob_sq_mul_res_sq_le hΦ 𝒳 y
  obtain ⟨C_prob, hC_prob_pos, hC_prob⟩ := sqrt_tail_measureReal_le hΦ hlam hp
  set M₄ : ℝ := 32 * (n : ℝ) ^ 2 * funcSupNorm Φ ^ 4 + 8 * ‖y‖ ^ 4 + 1
  have hM₄_pos : 0 < M₄ := by dsimp [M₄]; positivity
  set C : ℝ := max (2 * (C_prod / lam)) (2 * c_init)
  set C_tail : ℝ := 8 * C_prob * Real.sqrt M₄
  refine ⟨C, C_tail, lt_of_lt_of_le (by positivity) (le_max_right _ _), by positivity,
    fun {n₁} hn₁ {t} ht ↦ ?_⟩
  let P := gaussianInitMeasure n₀ n₁
  let fLin := fun θ₀ : ParamSpace n₀ n₁ ↦ linearizedNetVec Φ Φ' 𝒳 θ₀ (linParamFlow Φ Φ' 𝒳 y θ₀ t)
  let gInit := fun θ₀ : ParamSpace n₀ n₁ ↦
    gpTrainSample Φ Φ' 𝒳 y t (shallowNetVec Φ (Fin.snoc 𝒳 0) θ₀)
  let Ωstar : Set (ParamSpace n₀ n₁) :=
    {θ₀ | lam / 2 < ‖empiricalNTKMatrix Φ Φ' 𝒳 θ₀ - limitingNTKMatrix Φ Φ' 𝒳‖}
  have hΩ_meas : MeasurableSet Ωstar := measurableSet_lt measurable_const
    ((((continuous_empiricalNTKMatrix hΦ.continuous hΦ.continuous_deriv 𝒳).sub
      continuous_const).norm).measurable)
  have hf_lp := memLp_two_fLinTrain (n₁ := n₁) hΦ 𝒳 y ht
  have hg_lp := memLp_two_gInitTrain (n₁ := n₁) hΦ 𝒳 y ht
  have _ : IsProbabilityMeasure (P.map gInit) := isProbMap hg_lp.aestronglyMeasurable.aemeasurable
  have htri := wasserstein_two_sq_triangle_le (P.map fLin) (P.map gInit) (gpTrainLaw Φ Φ' 𝒳 y t)
  have hw1 := wasserstein_two_sq_map_le_integral hf_lp hg_lp
  have hu_int : Integrable (fun θ₀ ↦ ‖fLin θ₀ - gInit θ₀‖ ^ 2) P :=
    (memLp_two_iff_integrable_sq_norm
      (hf_lp.aestronglyMeasurable.sub hg_lp.aestronglyMeasurable)).mp (hf_lp.sub hg_lp)
  obtain ⟨hprod_int, hprod_le⟩ := hC_prod (n₁ := n₁) hn₁
  have hgood_int : ∫ θ₀, Ωstarᶜ.indicator (fun θ₀ ↦ ‖fLin θ₀ - gInit θ₀‖ ^ 2) θ₀ ∂P ≤
      (C_prod / lam) * t * Real.exp (-lam * t) / (n₁ : ℝ) := by
    have hpt : ∀ θ₀, Ωstarᶜ.indicator (fun θ₀ ↦ ‖fLin θ₀ - gInit θ₀‖ ^ 2) θ₀ ≤
        (t * Real.exp (-lam * t) / lam) *
          (‖empiricalNTKMatrix Φ Φ' 𝒳 θ₀ - limitingNTKMatrix Φ Φ' 𝒳‖ ^ 2 *
            ‖shallowNetVec Φ 𝒳 θ₀ - y‖ ^ 2) := fun θ₀ ↦ by
      by_cases hθ : θ₀ ∈ Ωstarᶜ
      · rw [Set.indicator_of_mem hθ]
        exact norm_linearizedNetVec_sub_gpTrainSample_sq_le_exp_of_frobenius_le Φ Φ' hlam y
          (not_lt.mp hθ) ht
      · rw [Set.indicator_of_notMem hθ]; positivity
    refine (integral_mono (hu_int.indicator hΩ_meas.compl) (hprod_int.const_mul _) hpt).trans ?_
    rw [integral_const_mul]
    exact (mul_le_mul_of_nonneg_left hprod_le (by positivity)).trans_eq (by ring)
  have hbad_int : ∫ θ₀, Ωstar.indicator (fun θ₀ ↦ ‖fLin θ₀ - gInit θ₀‖ ^ 2) θ₀ ∂P ≤
      (4 * C_prob * Real.sqrt M₄) / (lam ^ p * (n₁ : ℝ) ^ ((p : ℝ) / 2)) := by
    let Z : ParamSpace n₀ n₁ → ℝ := fun θ₀ ↦ ‖shallowNetVec Φ 𝒳 θ₀ - y‖ ^ 2
    have hZ_ae : AEStronglyMeasurable Z P :=
      (((continuous_shallowNetVec hΦ.continuous 𝒳).sub
        continuous_const).norm.pow 2).aestronglyMeasurable
    have hZ2 : Integrable (fun θ₀ ↦ Z θ₀ ^ 2) P := by
      simpa only [Z, ← pow_mul] using integrable_norm_shallowNetVec_sub_pow hΦ 𝒳 y 4
    obtain ⟨hZ_ind_int, hZ_cs⟩ := indicator_cauchy_schwarz hΩ_meas hZ_ae hZ2
    have hpt : ∀ θ₀, Ωstar.indicator (fun θ₀ ↦ ‖fLin θ₀ - gInit θ₀‖ ^ 2) θ₀ ≤
        4 * Ωstar.indicator Z θ₀ := fun θ₀ ↦ by
      by_cases hθ : θ₀ ∈ Ωstar
      · rw [Set.indicator_of_mem hθ, Set.indicator_of_mem hθ]
        exact norm_linearizedNetVec_sub_gpTrainSample_sq_le_four_mul hΦ 𝒳 y θ₀ ht
      · rw [Set.indicator_of_notMem hθ, Set.indicator_of_notMem hθ, mul_zero]
    have hZ_le : ∫ θ₀, Z θ₀ ^ 2 ∂P ≤ M₄ := by
      have h := integral_norm_shallowNetVec_sub_pow_four_le (n₁ := n₁) hΦ 𝒳 y
      have h' : ∫ θ₀, Z θ₀ ^ 2 ∂P ≤ 32 * (n : ℝ) ^ 2 * funcSupNorm Φ ^ 4 + 8 * ‖y‖ ^ 4 := by
        simpa only [Z, ← pow_mul] using h
      dsimp [M₄]; linarith
    refine (integral_mono (hu_int.indicator hΩ_meas) (hZ_ind_int.const_mul 4) hpt).trans ?_
    rw [integral_const_mul]
    have hcs_bound : ∫ θ₀, Ωstar.indicator Z θ₀ ∂P ≤
        (C_prob / (lam ^ p * (n₁ : ℝ) ^ ((p : ℝ) / 2))) * Real.sqrt M₄ :=
      hZ_cs.trans (mul_le_mul (hC_prob hn₁) (Real.sqrt_le_sqrt hZ_le)
        (Real.sqrt_nonneg _) (by positivity))
    exact (mul_le_mul_of_nonneg_left hcs_bound (by positivity)).trans_eq (by ring)
  have hu_total : ∫ θ₀, ‖fLin θ₀ - gInit θ₀‖ ^ 2 ∂P ≤
      (C_prod / lam) * t * Real.exp (-lam * t) / (n₁ : ℝ) +
        (4 * C_prob * Real.sqrt M₄) / (lam ^ p * (n₁ : ℝ) ^ ((p : ℝ) / 2)) := by
    rw [integral_split_indicator hΩ_meas hu_int]; exact add_le_add hgood_int hbad_int
  have hw2 : TauCeti.wassersteinEDist 2 (P.map gInit) (gpTrainLaw Φ Φ' 𝒳 y t) ^ (2 : ℝ) ≤
      ENNReal.ofReal (c_init * Real.exp (-lam * t) / (n₁ : ℝ)) := by
    refine (hc_init hn₁ ht).trans (ENNReal.ofReal_le_ofReal ?_)
    have hexp_le : Real.exp (-2 * lam * t) ≤ Real.exp (-lam * t) :=
      Real.exp_le_exp.mpr (by nlinarith)
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hexp_le hc_init_pos.le) (Nat.cast_nonneg n₁)
  refine two_mul_ofReal_add_le (by positivity) (by positivity) htri
    (hw1.trans (ENNReal.ofReal_le_ofReal hu_total)) hw2 ?_
  have hC1 : 2 * (C_prod / lam) ≤ C := le_max_left _ _
  have hC2 : 2 * c_init ≤ C := le_max_right _ _
  have hcomb : 2 * ((C_prod / lam) * t * Real.exp (-lam * t) / (n₁ : ℝ)) +
      2 * (c_init * Real.exp (-lam * t) / (n₁ : ℝ)) ≤
      C * (t + 1) * Real.exp (-lam * t) / (n₁ : ℝ) := by
    rw [show 2 * ((C_prod / lam) * t * Real.exp (-lam * t) / (n₁ : ℝ)) +
          2 * (c_init * Real.exp (-lam * t) / (n₁ : ℝ)) =
        (2 * (C_prod / lam) * t + 2 * c_init) * Real.exp (-lam * t) / (n₁ : ℝ) by ring]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by nlinarith) (Real.exp_pos _).le) (Nat.cast_nonneg n₁)
  have htail_eq : 2 * ((4 * C_prob * Real.sqrt M₄) / (lam ^ p * (n₁ : ℝ) ^ ((p : ℝ) / 2))) =
      C_tail / (lam ^ p * (n₁ : ℝ) ^ ((p : ℝ) / 2)) := by dsimp [C_tail]; ring
  linarith

private lemma integrable_norm_empiricalNTKTestVec_pow {n₀ n₁ n : ℕ} {Φ Φ' : ℝ → ℝ}
    (hΦ : IsBoundedLipActivation Φ Φ') (x : EuclideanSpace ℝ (Fin n₀))
    (𝒳 : Fin n → EuclideanSpace ℝ (Fin n₀)) {p : ℕ} (hp : 1 ≤ p) :
    Integrable (fun θ₀ : ParamSpace n₀ n₁ ↦ ‖empiricalNTKTestVec Φ Φ' x 𝒳 θ₀‖ ^ p)
      (gaussianInitMeasure n₀ n₁) := by
  let P := gaussianInitMeasure n₀ n₁
  have hdom : Integrable (fun θ₀ : ParamSpace n₀ n₁ ↦ 2 ^ (p - 1) *
      (‖empiricalNTKTestVec Φ Φ' x 𝒳 θ₀ - limitingNTKTestVec Φ Φ' x 𝒳‖ ^ p +
        ‖limitingNTKTestVec Φ Φ' x 𝒳‖ ^ p)) P :=
    ((integrable_norm_empiricalNTKTestVec_sub_pow hΦ x 𝒳 p).add (integrable_const _)).const_mul _
  refine hdom.mono'
    (((continuous_empiricalNTKTestVec hΦ.continuous hΦ.continuous_deriv x 𝒳).norm).pow
      p).aestronglyMeasurable (Filter.Eventually.of_forall fun θ₀ ↦ ?_)
  rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) p)]
  exact (pow_le_pow_left₀ (norm_nonneg _) (norm_le_norm_sub_add _ _) p).trans
    (add_pow_le_two_pow_mul (norm_nonneg _) (norm_nonneg _) hp)

private lemma memLp_two_fLinTest {n₀ n₁ n : ℕ} {Φ Φ' : ℝ → ℝ}
    (hΦ : IsBoundedLipActivation Φ Φ') (x : EuclideanSpace ℝ (Fin n₀))
    (𝒳 : Fin n → EuclideanSpace ℝ (Fin n₀)) (y : EuclideanSpace ℝ (Fin n))
    {t : ℝ} (ht : 0 ≤ t) :
    MemLp (fun θ₀ : ParamSpace n₀ n₁ ↦ linearizedNet Φ Φ' x θ₀ (linParamFlow Φ Φ' 𝒳 y θ₀ t))
      2 (gaussianInitMeasure n₀ n₁) := by
  let P := gaussianInitMeasure n₀ n₁
  let f := fun θ₀ : ParamSpace n₀ n₁ ↦ linearizedNet Φ Φ' x θ₀ (linParamFlow Φ Φ' 𝒳 y θ₀ t)
  have hf_cont : Continuous f := by
    simp_rw [f, linearizedNet_def]
    exact (continuous_shallowNet hΦ.continuous x).add
      ((continuous_shallowNetGrad_init hΦ x).inner
        ((continuous_linParamFlow_init hΦ.continuous hΦ.continuous_deriv 𝒳 y t).sub continuous_id))
  refine (memLp_two_iff_integrable_sq_norm hf_cont.aestronglyMeasurable).mpr ?_
  have hnet2 : Integrable (fun θ₀ : ParamSpace n₀ n₁ ↦ (shallowNet Φ x θ₀) ^ 2) P :=
    (integrable_norm_shallowNetVec_sub_pow (n₁ := n₁) hΦ (fun _ : Fin 1 ↦ x) 0 2).congr
      (Filter.Eventually.of_forall fun _ ↦ by simp [EuclideanSpace.real_norm_sq_eq])
  have hdom : Integrable (fun θ₀ : ParamSpace n₀ n₁ ↦ 2 * (shallowNet Φ x θ₀) ^ 2 +
      t ^ 2 * (‖empiricalNTKTestVec Φ Φ' x 𝒳 θ₀‖ ^ 4 + ‖shallowNetVec Φ 𝒳 θ₀ - y‖ ^ 4)) P :=
    (hnet2.const_mul 2).add (((integrable_norm_empiricalNTKTestVec_pow hΦ x 𝒳 (by omega)).add
      (integrable_norm_shallowNetVec_sub_pow hΦ 𝒳 y 4)).const_mul (t ^ 2))
  refine hdom.mono' (hf_cont.norm.pow 2).aestronglyMeasurable
    (Filter.Eventually.of_forall fun θ₀ ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _), Real.norm_eq_abs, sq_abs]
  have habs : |f θ₀| ≤ |shallowNet Φ x θ₀| +
      t * ‖empiricalNTKTestVec Φ Φ' x 𝒳 θ₀‖ * ‖shallowNetVec Φ 𝒳 θ₀ - y‖ := by
    dsimp [f]; rw [linearizedNet_linParamFlow]
    refine (abs_sub _ _).trans (add_le_add le_rfl ?_)
    exact ((abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
      (norm_matrixIt_toEuclideanLin_le_time (posSemidef_empiricalNTKMatrix Φ Φ' 𝒳 θ₀) ht _)
      (norm_nonneg _))).trans_eq (by ring)
  have hsq := (pow_le_pow_left₀ (abs_nonneg _) habs 2).trans (sq_add_le_two_mul_sq _ _)
  simp only [sq_abs] at hsq
  nlinarith [sq_nonneg (t * (‖empiricalNTKTestVec Φ Φ' x 𝒳 θ₀‖ ^ 2 -
    ‖shallowNetVec Φ 𝒳 θ₀ - y‖ ^ 2))]

private lemma memLp_two_gInitTest {n₀ n₁ n : ℕ} {Φ Φ' : ℝ → ℝ}
    (hΦ : IsBoundedLipActivation Φ Φ') (x : EuclideanSpace ℝ (Fin n₀))
    (𝒳 : Fin n → EuclideanSpace ℝ (Fin n₀)) (y : EuclideanSpace ℝ (Fin n))
    {t : ℝ} (ht : 0 ≤ t) :
    MemLp (fun θ₀ : ParamSpace n₀ n₁ ↦
      gpTestSample Φ Φ' 𝒳 y t x (shallowNetVec Φ (Fin.snoc 𝒳 x) θ₀))
      2 (gaussianInitMeasure n₀ n₁) := by
  let P := gaussianInitMeasure n₀ n₁
  let g := fun θ₀ : ParamSpace n₀ n₁ ↦
    gpTestSample Φ Φ' 𝒳 y t x (shallowNetVec Φ (Fin.snoc 𝒳 x) θ₀)
  have hg_cont : Continuous g :=
    (continuous_gpTestSample Φ Φ' 𝒳 y t x).comp
      (continuous_shallowNetVec hΦ.continuous (Fin.snoc 𝒳 x))
  refine (memLp_two_iff_integrable_sq_norm hg_cont.aestronglyMeasurable).mpr ?_
  have hnet2 : Integrable (fun θ₀ : ParamSpace n₀ n₁ ↦ (shallowNet Φ x θ₀) ^ 2) P :=
    (integrable_norm_shallowNetVec_sub_pow (n₁ := n₁) hΦ (fun _ : Fin 1 ↦ x) 0 2).congr
      (Filter.Eventually.of_forall fun _ ↦ by simp [EuclideanSpace.real_norm_sq_eq])
  have hdom : Integrable (fun θ₀ : ParamSpace n₀ n₁ ↦ 2 * (shallowNet Φ x θ₀) ^ 2 +
      2 * (t * ‖limitingNTKTestVec Φ Φ' x 𝒳‖) ^ 2 * ‖shallowNetVec Φ 𝒳 θ₀ - y‖ ^ 2) P :=
    (hnet2.const_mul 2).add ((integrable_norm_shallowNetVec_sub_pow hΦ 𝒳 y 2).const_mul _)
  refine hdom.mono' (hg_cont.norm.pow 2).aestronglyMeasurable
    (Filter.Eventually.of_forall fun θ₀ ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _), Real.norm_eq_abs, sq_abs]
  have habs : |g θ₀| ≤ |shallowNet Φ x θ₀| +
      (t * ‖limitingNTKTestVec Φ Φ' x 𝒳‖) * ‖shallowNetVec Φ 𝒳 θ₀ - y‖ := by
    dsimp [g]; rw [gpTestSample_def, last_shallowNetVec_snoc]
    have hinit : (WithLp.toLp 2 fun i : Fin n ↦
        (shallowNetVec Φ (Fin.snoc 𝒳 x) θ₀).ofLp i.castSucc) = shallowNetVec Φ 𝒳 θ₀ :=
      initProj_shallowNetVec_snoc Φ 𝒳 x θ₀
    rw [hinit]
    refine (abs_sub _ _).trans (add_le_add le_rfl ?_)
    exact ((abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
      (norm_matrixIt_toEuclideanLin_le_time (hΦ.posSemidef_limitingNTKMatrix 𝒳) ht _)
      (norm_nonneg _))).trans_eq (by ring)
  have hsq := (pow_le_pow_left₀ (abs_nonneg _) habs 2).trans (sq_add_le_two_mul_sq _ _)
  simp only [sq_abs, mul_pow] at hsq ⊢
  linarith

private lemma integral_testVec_sq_mul_res_sq_le {n₀ n : ℕ} {Φ Φ' : ℝ → ℝ}
    (hΦ : IsBoundedLipActivation Φ Φ') (x : EuclideanSpace ℝ (Fin n₀))
    (𝒳 : Fin n → EuclideanSpace ℝ (Fin n₀)) (y : EuclideanSpace ℝ (Fin n)) :
    ∃ C_vprod > 0, ∀ {n₁ : ℕ}, 1 ≤ n₁ →
      Integrable (fun θ₀ : ParamSpace n₀ n₁ ↦
        ‖empiricalNTKTestVec Φ Φ' x 𝒳 θ₀ - limitingNTKTestVec Φ Φ' x 𝒳‖ ^ 2 *
          ‖shallowNetVec Φ 𝒳 θ₀ - y‖ ^ 2) (gaussianInitMeasure n₀ n₁) ∧
      ∫ θ₀, ‖empiricalNTKTestVec Φ Φ' x 𝒳 θ₀ - limitingNTKTestVec Φ Φ' x 𝒳‖ ^ 2 *
          ‖shallowNetVec Φ 𝒳 θ₀ - y‖ ^ 2 ∂(gaussianInitMeasure n₀ n₁) ≤
        C_vprod / (n₁ : ℝ) := by
  obtain ⟨C_V, hCV_pos, hCV⟩ :=
    integral_norm_empiricalNTKTestVec_sub_pow_le hΦ x 𝒳 (p := 4) (by omega)
  exact integral_sq_mul_res_sq_le hΦ 𝒳 y
    (fun θ₀ ↦ ‖empiricalNTKTestVec Φ Φ' x 𝒳 θ₀ - limitingNTKTestVec Φ Φ' x 𝒳‖)
    ((((continuous_empiricalNTKTestVec hΦ.continuous hΦ.continuous_deriv x 𝒳).sub
      continuous_const).norm.pow 2).aestronglyMeasurable)
    (integrable_norm_empiricalNTKTestVec_sub_pow hΦ x 𝒳 4) hCV_pos
    (fun hn₁ ↦ by simpa using hCV hn₁)

private lemma integral_badEvent_test_dom_sq_le {n₀ n : ℕ} {Φ Φ' : ℝ → ℝ}
    (hΦ : IsBoundedLipActivation Φ Φ') (x : EuclideanSpace ℝ (Fin n₀))
    {𝒳 : Fin n → EuclideanSpace ℝ (Fin n₀)}
    (_hlam : 0 < symmLamMin (limitingNTKMatrix Φ Φ' 𝒳)) (y : EuclideanSpace ℝ (Fin n)) :
    ∃ M_Z > 0, ∀ {n₁ : ℕ}, 1 ≤ n₁ →
      let Z : ParamSpace n₀ n₁ → ℝ := fun θ₀ ↦
        ‖empiricalNTKTestVec Φ Φ' x 𝒳 θ₀‖ ^ 4 + ‖shallowNetVec Φ 𝒳 θ₀ - y‖ ^ 4 +
          2 * (‖limitingNTKTestVec Φ Φ' x 𝒳‖ / symmLamMin (limitingNTKMatrix Φ Φ' 𝒳)) ^ 2 *
            ‖shallowNetVec Φ 𝒳 θ₀ - y‖ ^ 2
      AEStronglyMeasurable Z (gaussianInitMeasure n₀ n₁) ∧
        Integrable (fun θ₀ ↦ Z θ₀ ^ 2) (gaussianInitMeasure n₀ n₁) ∧
        ∫ θ₀, Z θ₀ ^ 2 ∂(gaussianInitMeasure n₀ n₁) ≤ M_Z := by
  set lam := symmLamMin (limitingNTKMatrix Φ Φ' 𝒳)
  set c_lim := 2 * (‖limitingNTKTestVec Φ Φ' x 𝒳‖ / lam) ^ 2
  obtain ⟨C_V8, hCV8_pos, hCV8⟩ :=
    integral_norm_empiricalNTKTestVec_sub_pow_le hΦ x 𝒳 (p := 8) (by omega)
  set M_k8 : ℝ := 128 * (C_V8 + ‖limitingNTKTestVec Φ Φ' x 𝒳‖ ^ 8)
  set M_r8 : ℝ := 2 ^ 7 * ((n : ℝ) ^ 4 * ((2 * 4 - 1).doubleFactorial : ℝ) *
    funcSupNorm Φ ^ 8 + ‖y‖ ^ 8)
  set M_r4 : ℝ := 32 * (n : ℝ) ^ 2 * funcSupNorm Φ ^ 4 + 8 * ‖y‖ ^ 4
  set M_Z : ℝ := 3 * M_k8 + 3 * M_r8 + 3 * c_lim ^ 2 * M_r4 + 1
  have hMZ_pos : 0 < M_Z := by
    have := hΦ.funcSupNorm_nonneg
    dsimp [M_Z, M_k8, M_r8, M_r4, c_lim]; positivity
  refine ⟨M_Z, hMZ_pos, fun {n₁} hn₁ ↦ ?_⟩
  intro Z
  let P := gaussianInitMeasure n₀ n₁
  have hZ_cont : Continuous Z := by
    dsimp [Z]
    exact (((continuous_empiricalNTKTestVec hΦ.continuous hΦ.continuous_deriv x 𝒳).norm.pow 4).add
      (((continuous_shallowNetVec hΦ.continuous 𝒳).sub continuous_const).norm.pow 4)).add
      (continuous_const.mul
        (((continuous_shallowNetVec hΦ.continuous 𝒳).sub continuous_const).norm.pow 2))
  have hk8_int : Integrable (fun θ₀ : ParamSpace n₀ n₁ ↦
      ‖empiricalNTKTestVec Φ Φ' x 𝒳 θ₀‖ ^ 8) P :=
    integrable_norm_empiricalNTKTestVec_pow hΦ x 𝒳 (by omega)
  have hr8_int : Integrable (fun θ₀ : ParamSpace n₀ n₁ ↦ ‖shallowNetVec Φ 𝒳 θ₀ - y‖ ^ 8) P :=
    integrable_norm_shallowNetVec_sub_pow hΦ 𝒳 y 8
  have hr4_int : Integrable (fun θ₀ : ParamSpace n₀ n₁ ↦ ‖shallowNetVec Φ 𝒳 θ₀ - y‖ ^ 4) P :=
    integrable_norm_shallowNetVec_sub_pow hΦ 𝒳 y 4
  let D : ParamSpace n₀ n₁ → ℝ := fun θ₀ ↦
    (3 * ‖empiricalNTKTestVec Φ Φ' x 𝒳 θ₀‖ ^ 8 + 3 * ‖shallowNetVec Φ 𝒳 θ₀ - y‖ ^ 8) +
      3 * c_lim ^ 2 * ‖shallowNetVec Φ 𝒳 θ₀ - y‖ ^ 4
  have hpt : ∀ θ₀, Z θ₀ ^ 2 ≤ D θ₀ := fun θ₀ ↦ by
    set a := ‖empiricalNTKTestVec Φ Φ' x 𝒳 θ₀‖ ^ 4
    set b := ‖shallowNetVec Φ 𝒳 θ₀ - y‖ ^ 4
    set d := c_lim * ‖shallowNetVec Φ 𝒳 θ₀ - y‖ ^ 2
    have h3 : (a + b + d) ^ 2 ≤ 3 * a ^ 2 + 3 * b ^ 2 + 3 * d ^ 2 := by
      nlinarith [sq_nonneg (a - b), sq_nonneg (a - d), sq_nonneg (b - d)]
    exact h3.trans_eq (by dsimp [D, a, b, d]; ring)
  have h12_int : Integrable (fun θ₀ ↦
      3 * ‖empiricalNTKTestVec Φ Φ' x 𝒳 θ₀‖ ^ 8 + 3 * ‖shallowNetVec Φ 𝒳 θ₀ - y‖ ^ 8) P :=
    (hk8_int.const_mul 3).add (hr8_int.const_mul 3)
  have hdom : Integrable D P := h12_int.add (hr4_int.const_mul _)
  have hZ2_int : Integrable (fun θ₀ ↦ Z θ₀ ^ 2) P :=
    hdom.mono' (hZ_cont.pow 2).aestronglyMeasurable (Filter.Eventually.of_forall fun θ₀ ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hpt θ₀)
  refine ⟨hZ_cont.aestronglyMeasurable, hZ2_int, (integral_mono hZ2_int hdom hpt).trans ?_⟩
  dsimp only [D]
  rw [integral_add h12_int (hr4_int.const_mul _),
    integral_add (hk8_int.const_mul 3) (hr8_int.const_mul 3),
    integral_const_mul, integral_const_mul, integral_const_mul]
  have hk8_le : ∫ θ₀, ‖empiricalNTKTestVec Φ Φ' x 𝒳 θ₀‖ ^ 8 ∂P ≤ M_k8 := by
    have hpt_k : ∀ θ₀ : ParamSpace n₀ n₁, ‖empiricalNTKTestVec Φ Φ' x 𝒳 θ₀‖ ^ 8 ≤
        128 * (‖empiricalNTKTestVec Φ Φ' x 𝒳 θ₀ - limitingNTKTestVec Φ Φ' x 𝒳‖ ^ 8 +
          ‖limitingNTKTestVec Φ Φ' x 𝒳‖ ^ 8) := fun θ₀ ↦
      ((pow_le_pow_left₀ (norm_nonneg _) (norm_le_norm_sub_add
          (empiricalNTKTestVec Φ Φ' x 𝒳 θ₀) (limitingNTKTestVec Φ Φ' x 𝒳)) 8).trans
        (add_pow_le_two_pow_mul (norm_nonneg _) (norm_nonneg _) (by omega))).trans_eq
        (by norm_num)
    have hsub8_int := integrable_norm_empiricalNTKTestVec_sub_pow (n₁ := n₁) hΦ x 𝒳 8
    have hdom_k : Integrable (fun θ₀ : ParamSpace n₀ n₁ ↦ 128 *
        (‖empiricalNTKTestVec Φ Φ' x 𝒳 θ₀ - limitingNTKTestVec Φ Φ' x 𝒳‖ ^ 8 +
          ‖limitingNTKTestVec Φ Φ' x 𝒳‖ ^ 8)) P :=
      (hsub8_int.add (integrable_const _)).const_mul 128
    refine (integral_mono hk8_int hdom_k hpt_k).trans ?_
    rw [integral_const_mul, integral_add hsub8_int (integrable_const _), integral_const,
      probReal_univ, one_smul]
    have hV8_le : ∫ θ₀,
        ‖empiricalNTKTestVec Φ Φ' x 𝒳 θ₀ - limitingNTKTestVec Φ Φ' x 𝒳‖ ^ 8 ∂P ≤ C_V8 := by
      have h := hCV8 (n₁ := n₁) hn₁
      rw [show ((8 : ℕ) : ℝ) / 2 = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at h
      have hn₁_ge : (1 : ℝ) ≤ (n₁ : ℝ) ^ 4 := one_le_pow₀ (by exact_mod_cast hn₁)
      exact h.trans ((div_le_div_of_nonneg_left hCV8_pos.le zero_lt_one hn₁_ge).trans_eq
        (div_one _))
    dsimp [M_k8]; linarith
  have hr8_le : ∫ θ₀, ‖shallowNetVec Φ 𝒳 θ₀ - y‖ ^ 8 ∂P ≤ M_r8 := by
    simpa [M_r8] using integral_norm_shallowNetVec_sub_even_pow_le (n₁ := n₁) hΦ 𝒳 y
      (m := 4) (by omega)
  have hr4_le : ∫ θ₀, ‖shallowNetVec Φ 𝒳 θ₀ - y‖ ^ 4 ∂P ≤ M_r4 :=
    integral_norm_shallowNetVec_sub_pow_four_le (n₁ := n₁) hΦ 𝒳 y
  have hc2 : 0 ≤ 3 * c_lim ^ 2 := by positivity
  dsimp [M_Z]
  linarith [mul_le_mul_of_nonneg_left hr4_le hc2]

/-- Linearized-to-GP test-point bound with order-$p$ tail:
under standard Gaussian initialization, bounded-Lipschitz activation `(Φ, Φ')`, and
`0 < symmLamMin (limitingNTKMatrix Φ Φ' 𝒳)`, for any test point `x` and `1 ≤ p` there exist
`C_bar > 0` and `C_tail > 0` independent of `n₁` and `t` such that for all `1 ≤ n₁` and `0 ≤ t`,
$\mathcal{W}_2^2(f^{\mathrm{lin}}(x; \overline{\theta}_t), G_t(x)) \le
\overline{C} / n_1 + C_{\mathrm{tail}} (1 + t^2) / ((\lambda_{\min}^\infty)^p n_1^{p / 2})$. -/
theorem linear_test_wasserstein_two_sq_le_add_tail {n₀ n : ℕ} {Φ Φ' : ℝ → ℝ}
    (hΦ : IsBoundedLipActivation Φ Φ') (x : EuclideanSpace ℝ (Fin n₀))
    {𝒳 : Fin n → EuclideanSpace ℝ (Fin n₀)}
    (hlam : 0 < symmLamMin (limitingNTKMatrix Φ Φ' 𝒳)) (y : EuclideanSpace ℝ (Fin n))
    {p : ℕ} (hp : 1 ≤ p) :
    ∃ C_bar C_tail : ℝ, 0 < C_bar ∧ 0 < C_tail ∧ ∀ {n₁ : ℕ}, 1 ≤ n₁ → ∀ {t : ℝ}, 0 ≤ t →
      TauCeti.wassersteinEDist 2
        ((gaussianInitMeasure n₀ n₁).map
          (fun θ₀ ↦ linearizedNet Φ Φ' x θ₀ (linParamFlow Φ Φ' 𝒳 y θ₀ t)))
        (gpTestLaw Φ Φ' 𝒳 y t x) ^ (2 : ℝ) ≤
        ENNReal.ofReal
          (C_bar / (n₁ : ℝ) +
            C_tail * (1 + t ^ 2) /
              (symmLamMin (limitingNTKMatrix Φ Φ' 𝒳) ^ p * (n₁ : ℝ) ^ ((p : ℝ) / 2))) := by
  set lam := symmLamMin (limitingNTKMatrix Φ Φ' 𝒳)
  obtain ⟨c_init, hc_init_pos, hc_init⟩ := gpTestLaw_wasserstein_two_sq_init_le hΦ hlam y x
  obtain ⟨C_vprod, hC_vprod_pos, hC_vprod⟩ := integral_testVec_sq_mul_res_sq_le hΦ x 𝒳 y
  obtain ⟨C_prod, hC_prod_pos, hC_prod⟩ := integral_frob_sq_mul_res_sq_le hΦ 𝒳 y
  obtain ⟨C_prob, hC_prob_pos, hC_prob⟩ := sqrt_tail_measureReal_le hΦ hlam hp
  obtain ⟨M_Z, hMZ_pos, hMZ⟩ := integral_badEvent_test_dom_sq_le hΦ x hlam y
  set C_good : ℝ := (8 / lam ^ 2) * C_vprod +
    (32 * ‖limitingNTKTestVec Φ Φ' x 𝒳‖ ^ 2 / lam ^ 4) * C_prod
  set C_bar : ℝ := 2 * C_good + 2 * c_init
  set C_tail : ℝ := 2 * (C_prob * Real.sqrt M_Z)
  refine ⟨C_bar, C_tail, by dsimp [C_bar, C_good]; positivity, by positivity,
    fun {n₁} hn₁ {t} ht ↦ ?_⟩
  let P := gaussianInitMeasure n₀ n₁
  let fLin := fun θ₀ : ParamSpace n₀ n₁ ↦ linearizedNet Φ Φ' x θ₀ (linParamFlow Φ Φ' 𝒳 y θ₀ t)
  let gInit := fun θ₀ : ParamSpace n₀ n₁ ↦
    gpTestSample Φ Φ' 𝒳 y t x (shallowNetVec Φ (Fin.snoc 𝒳 x) θ₀)
  let Ωstar : Set (ParamSpace n₀ n₁) :=
    {θ₀ | lam / 2 < ‖empiricalNTKMatrix Φ Φ' 𝒳 θ₀ - limitingNTKMatrix Φ Φ' 𝒳‖}
  have hΩ_meas : MeasurableSet Ωstar := measurableSet_lt measurable_const
    ((((continuous_empiricalNTKMatrix hΦ.continuous hΦ.continuous_deriv 𝒳).sub
      continuous_const).norm).measurable)
  have hf_lp := memLp_two_fLinTest (n₁ := n₁) hΦ x 𝒳 y ht
  have hg_lp := memLp_two_gInitTest (n₁ := n₁) hΦ x 𝒳 y ht
  have _ : IsProbabilityMeasure (P.map gInit) := isProbMap hg_lp.aestronglyMeasurable.aemeasurable
  have htri := wasserstein_two_sq_triangle_le (P.map fLin) (P.map gInit) (gpTestLaw Φ Φ' 𝒳 y t x)
  have hw1 := wasserstein_two_sq_map_le_integral hf_lp hg_lp
  have hv_int : Integrable (fun θ₀ ↦ ‖fLin θ₀ - gInit θ₀‖ ^ 2) P :=
    (memLp_two_iff_integrable_sq_norm
      (hf_lp.aestronglyMeasurable.sub hg_lp.aestronglyMeasurable)).mp (hf_lp.sub hg_lp)
  obtain ⟨hvprod_int, hvprod_le⟩ := hC_vprod (n₁ := n₁) hn₁
  obtain ⟨hprod_int, hprod_le⟩ := hC_prod (n₁ := n₁) hn₁
  have hgood_int : ∫ θ₀, Ωstarᶜ.indicator (fun θ₀ ↦ ‖fLin θ₀ - gInit θ₀‖ ^ 2) θ₀ ∂P ≤
      C_good / (n₁ : ℝ) := by
    let D_good : ParamSpace n₀ n₁ → ℝ := fun θ₀ ↦
      (8 / lam ^ 2) * (‖empiricalNTKTestVec Φ Φ' x 𝒳 θ₀ - limitingNTKTestVec Φ Φ' x 𝒳‖ ^ 2 *
          ‖shallowNetVec Φ 𝒳 θ₀ - y‖ ^ 2) +
        (32 * ‖limitingNTKTestVec Φ Φ' x 𝒳‖ ^ 2 / lam ^ 4) *
          (‖empiricalNTKMatrix Φ Φ' 𝒳 θ₀ - limitingNTKMatrix Φ Φ' 𝒳‖ ^ 2 *
            ‖shallowNetVec Φ 𝒳 θ₀ - y‖ ^ 2)
    have hD_int : Integrable D_good P :=
      (hvprod_int.const_mul _).add (hprod_int.const_mul _)
    have hpt : ∀ θ₀, Ωstarᶜ.indicator (fun θ₀ ↦ ‖fLin θ₀ - gInit θ₀‖ ^ 2) θ₀ ≤ D_good θ₀ :=
      fun θ₀ ↦ by
        by_cases hθ : θ₀ ∈ Ωstarᶜ
        · rw [Set.indicator_of_mem hθ, Real.norm_eq_abs, sq_abs]
          exact sq_linearizedNet_sub_gpTestSample_le_of_frobenius_le Φ Φ' x hlam y (not_lt.mp hθ) ht
        · rw [Set.indicator_of_notMem hθ]; dsimp [D_good]; positivity
    refine (integral_mono (hv_int.indicator hΩ_meas.compl) hD_int hpt).trans ?_
    dsimp only [D_good]
    rw [integral_add (hvprod_int.const_mul _) (hprod_int.const_mul _),
      integral_const_mul, integral_const_mul]
    exact (add_le_add (mul_le_mul_of_nonneg_left hvprod_le (by positivity))
      (mul_le_mul_of_nonneg_left hprod_le (by positivity))).trans_eq (by dsimp [C_good]; ring)
  have hbad_int : ∫ θ₀, Ωstar.indicator (fun θ₀ ↦ ‖fLin θ₀ - gInit θ₀‖ ^ 2) θ₀ ∂P ≤
      (C_prob * Real.sqrt M_Z) * (1 + t ^ 2) / (lam ^ p * (n₁ : ℝ) ^ ((p : ℝ) / 2)) := by
    let Z : ParamSpace n₀ n₁ → ℝ := fun θ₀ ↦
      ‖empiricalNTKTestVec Φ Φ' x 𝒳 θ₀‖ ^ 4 + ‖shallowNetVec Φ 𝒳 θ₀ - y‖ ^ 4 +
        2 * (‖limitingNTKTestVec Φ Φ' x 𝒳‖ / lam) ^ 2 * ‖shallowNetVec Φ 𝒳 θ₀ - y‖ ^ 2
    obtain ⟨hZ_ae, hZ2_int, hZ2_le⟩ := hMZ (n₁ := n₁) hn₁
    obtain ⟨hZ_ind_int, hZ_cs⟩ := indicator_cauchy_schwarz hΩ_meas hZ_ae hZ2_int
    have hpt : ∀ θ₀, Ωstar.indicator (fun θ₀ ↦ ‖fLin θ₀ - gInit θ₀‖ ^ 2) θ₀ ≤
        (1 + t ^ 2) * Ωstar.indicator Z θ₀ := fun θ₀ ↦ by
      by_cases hθ : θ₀ ∈ Ωstar
      · rw [Set.indicator_of_mem hθ, Set.indicator_of_mem hθ, Real.norm_eq_abs, sq_abs]
        exact sq_linearizedNet_sub_gpTestSample_le_time Φ Φ' x hlam y θ₀ ht
      · rw [Set.indicator_of_notMem hθ, Set.indicator_of_notMem hθ, mul_zero]
    refine (integral_mono (hv_int.indicator hΩ_meas) (hZ_ind_int.const_mul _) hpt).trans ?_
    rw [integral_const_mul]
    have hcs_bound : ∫ θ₀, Ωstar.indicator Z θ₀ ∂P ≤
        (C_prob / (lam ^ p * (n₁ : ℝ) ^ ((p : ℝ) / 2))) * Real.sqrt M_Z :=
      hZ_cs.trans (mul_le_mul (hC_prob hn₁) (Real.sqrt_le_sqrt hZ2_le)
        (Real.sqrt_nonneg _) (by positivity))
    exact (mul_le_mul_of_nonneg_left hcs_bound (by positivity)).trans_eq (by ring)
  have hv_total : ∫ θ₀, ‖fLin θ₀ - gInit θ₀‖ ^ 2 ∂P ≤
      C_good / (n₁ : ℝ) +
        (C_prob * Real.sqrt M_Z) * (1 + t ^ 2) / (lam ^ p * (n₁ : ℝ) ^ ((p : ℝ) / 2)) := by
    rw [integral_split_indicator hΩ_meas hv_int]; exact add_le_add hgood_int hbad_int
  refine two_mul_ofReal_add_le (by positivity) (by positivity) htri
    (hw1.trans (ENNReal.ofReal_le_ofReal hv_total)) (hc_init hn₁ ht) ?_
  dsimp [C_bar, C_tail]; ring_nf; exact le_rfl

/-- Unconditional polynomial-time test-point corollary: setting `p = 2` in
`linear_test_wasserstein_two_sq_le_add_tail` yields positive constants `C₁, C₂ > 0` independent of
`n₁` and `t` such that
$\mathcal{W}_2^2(f^{\mathrm{lin}}(x; \overline{\theta}_t), G_t(x)) \le (C_1 + C_2 t^2) / n_1$
for all `1 ≤ n₁` and `0 ≤ t`. -/
theorem linear_test_wasserstein_two_sq_poly_time_le {n₀ n : ℕ} {Φ Φ' : ℝ → ℝ}
    (hΦ : IsBoundedLipActivation Φ Φ') (x : EuclideanSpace ℝ (Fin n₀))
    {𝒳 : Fin n → EuclideanSpace ℝ (Fin n₀)}
    (hlam : 0 < symmLamMin (limitingNTKMatrix Φ Φ' 𝒳)) (y : EuclideanSpace ℝ (Fin n)) :
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ ∀ {n₁ : ℕ}, 1 ≤ n₁ → ∀ {t : ℝ}, 0 ≤ t →
      TauCeti.wassersteinEDist 2
        ((gaussianInitMeasure n₀ n₁).map
          (fun θ₀ ↦ linearizedNet Φ Φ' x θ₀ (linParamFlow Φ Φ' 𝒳 y θ₀ t)))
        (gpTestLaw Φ Φ' 𝒳 y t x) ^ (2 : ℝ) ≤
        ENNReal.ofReal ((C₁ + C₂ * t ^ 2) / (n₁ : ℝ)) := by
  set lam := symmLamMin (limitingNTKMatrix Φ Φ' 𝒳)
  obtain ⟨C_bar, C_tail, hC_bar, hC_tail, hbound⟩ :=
    linear_test_wasserstein_two_sq_le_add_tail hΦ x hlam y (p := 2) (by omega)
  refine ⟨C_bar + C_tail / lam ^ 2, C_tail / lam ^ 2, by positivity, by positivity,
    fun {n₁} hn₁ {t} ht ↦ (hbound hn₁ ht).trans_eq ?_⟩
  congr 1
  rw [show ((2 : ℕ) : ℝ) / 2 = (1 : ℝ) by norm_num, Real.rpow_one]
  change C_bar / (n₁ : ℝ) + C_tail * (1 + t ^ 2) / (lam ^ 2 * (n₁ : ℝ)) = _
  field_simp [hlam.ne', (show (0 : ℝ) < (n₁ : ℝ) by exact_mod_cast hn₁).ne']
  ring

private lemma wassersteinEDist_fLinTest_euclid_eq {n₀ n₁ n : ℕ} {Φ Φ' : ℝ → ℝ}
    (hΦ : IsBoundedLipActivation Φ Φ') (x : EuclideanSpace ℝ (Fin n₀))
    (𝒳 : Fin n → EuclideanSpace ℝ (Fin n₀)) (y : EuclideanSpace ℝ (Fin n))
    {t : ℝ} (ht : 0 ≤ t) :
    TauCeti.wassersteinEDist 2
      ((gaussianInitMeasure n₀ n₁).map (fun θ₀ ↦
        ProbabilityTheory.euclideanSpaceFinOneEquiv
          (linearizedNet Φ Φ' x θ₀ (linParamFlow Φ Φ' 𝒳 y θ₀ t))))
      (gpTestLawEuclid Φ Φ' 𝒳 y t x) =
      TauCeti.wassersteinEDist 2
        ((gaussianInitMeasure n₀ n₁).map
          (fun θ₀ ↦ linearizedNet Φ Φ' x θ₀ (linParamFlow Φ Φ' 𝒳 y θ₀ t)))
        (gpTestLaw Φ Φ' 𝒳 y t x) := by
  have hf_ae := (memLp_two_fLinTest (n₁ := n₁) hΦ x 𝒳 y ht).aestronglyMeasurable.aemeasurable
  have hmap : (gaussianInitMeasure n₀ n₁).map (fun θ₀ ↦
        ProbabilityTheory.euclideanSpaceFinOneEquiv
          (linearizedNet Φ Φ' x θ₀ (linParamFlow Φ Φ' 𝒳 y θ₀ t))) =
      ((gaussianInitMeasure n₀ n₁).map
        (fun θ₀ ↦ linearizedNet Φ Φ' x θ₀ (linParamFlow Φ Φ' 𝒳 y θ₀ t))).map
          ProbabilityTheory.euclideanSpaceFinOneEquiv :=
    (AEMeasurable.map_map_of_aemeasurable
      ProbabilityTheory.euclideanSpaceFinOneEquiv.continuous.measurable.aemeasurable hf_ae).symm
  rw [hmap, wassersteinEDist_gpTestLawEuclid]

/-- Isometric `EuclideanSpace ℝ (Fin 1)` companion of
`linear_test_wasserstein_two_sq_le_add_tail` stated against `gpTestLawEuclid`. -/
theorem linear_test_euclid_wasserstein_two_sq_le_add_tail {n₀ n : ℕ} {Φ Φ' : ℝ → ℝ}
    (hΦ : IsBoundedLipActivation Φ Φ') (x : EuclideanSpace ℝ (Fin n₀))
    {𝒳 : Fin n → EuclideanSpace ℝ (Fin n₀)}
    (hlam : 0 < symmLamMin (limitingNTKMatrix Φ Φ' 𝒳)) (y : EuclideanSpace ℝ (Fin n))
    {p : ℕ} (hp : 1 ≤ p) :
    ∃ C_bar C_tail : ℝ, 0 < C_bar ∧ 0 < C_tail ∧ ∀ {n₁ : ℕ}, 1 ≤ n₁ → ∀ {t : ℝ}, 0 ≤ t →
      TauCeti.wassersteinEDist 2
        ((gaussianInitMeasure n₀ n₁).map (fun θ₀ ↦
          ProbabilityTheory.euclideanSpaceFinOneEquiv
            (linearizedNet Φ Φ' x θ₀ (linParamFlow Φ Φ' 𝒳 y θ₀ t))))
        (gpTestLawEuclid Φ Φ' 𝒳 y t x) ^ (2 : ℝ) ≤
        ENNReal.ofReal
          (C_bar / (n₁ : ℝ) +
            C_tail * (1 + t ^ 2) /
              (symmLamMin (limitingNTKMatrix Φ Φ' 𝒳) ^ p * (n₁ : ℝ) ^ ((p : ℝ) / 2))) := by
  obtain ⟨C_bar, C_tail, hC_bar, hC_tail, hbound⟩ :=
    linear_test_wasserstein_two_sq_le_add_tail hΦ x hlam y hp
  refine ⟨C_bar, C_tail, hC_bar, hC_tail, fun {n₁} hn₁ {t} ht ↦ ?_⟩
  rw [wassersteinEDist_fLinTest_euclid_eq hΦ x 𝒳 y ht]
  exact hbound hn₁ ht

/-- Isometric `EuclideanSpace ℝ (Fin 1)` companion of
`linear_test_wasserstein_two_sq_poly_time_le` stated against `gpTestLawEuclid`. -/
theorem linear_test_euclid_wasserstein_two_sq_poly_time_le {n₀ n : ℕ} {Φ Φ' : ℝ → ℝ}
    (hΦ : IsBoundedLipActivation Φ Φ') (x : EuclideanSpace ℝ (Fin n₀))
    {𝒳 : Fin n → EuclideanSpace ℝ (Fin n₀)}
    (hlam : 0 < symmLamMin (limitingNTKMatrix Φ Φ' 𝒳)) (y : EuclideanSpace ℝ (Fin n)) :
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ ∀ {n₁ : ℕ}, 1 ≤ n₁ → ∀ {t : ℝ}, 0 ≤ t →
      TauCeti.wassersteinEDist 2
        ((gaussianInitMeasure n₀ n₁).map (fun θ₀ ↦
          ProbabilityTheory.euclideanSpaceFinOneEquiv
            (linearizedNet Φ Φ' x θ₀ (linParamFlow Φ Φ' 𝒳 y θ₀ t))))
        (gpTestLawEuclid Φ Φ' 𝒳 y t x) ^ (2 : ℝ) ≤
        ENNReal.ofReal ((C₁ + C₂ * t ^ 2) / (n₁ : ℝ)) := by
  obtain ⟨C₁, C₂, hC₁, hC₂, hbound⟩ :=
    linear_test_wasserstein_two_sq_poly_time_le hΦ x hlam y
  refine ⟨C₁, C₂, hC₁, hC₂, fun {n₁} hn₁ {t} ht ↦ ?_⟩
  rw [wassersteinEDist_fLinTest_euclid_eq hΦ x 𝒳 y ht]
  exact hbound hn₁ ht

end MainLinearConvergence

end Papers.arxiv_2509_24544
