module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gabriel Mastrilli, "Asymptotic fluctuations
   of smooth linear statistics of independently perturbed lattices", arXiv:2503.02627,
   https://arxiv.org/abs/2503.02627. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_02627.IteratedConvExpand
public import Papers.arxiv_2503_02627.VarianceAsymptotics

import PaperLib.Probability.CentralLimitTheorem.BerryEsseen.MethodOfMoments
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Probability.Moments.Variance

/-!
# Dimension-2 Bounded-Variance Taylor and Second-Moment Helpers (Section 3.2.1)

Provides coordinate Schwartz derivatives, second-moment convergence
(`tendsto_variance_nonStatLinearStat_dim_two`), Cauchy-Schwarz and sign-reindexing helpers
(`ip_sq_le`, `identDistrib_neg_reindexed`), and first- and second-order Taylor expansions of
`perturbationCharFun` for the dimension-2 $L^2$ central limit theorem of Gabriel Mastrilli,
*Asymptotic fluctuations of smooth linear statistics of independently perturbed lattices*,
`arXiv:2503.02627v1`, using standard Lean axioms.
-/

public section

namespace Papers.arxiv_2503_02627

open Complex Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal FourierTransform NNReal Real RealInnerProductSpace SchwartzMap Topology

private abbrev E2 := EuclideanSpace ℝ (Fin 2)
private noncomputable abbrev cF {d : ℕ} (g : 𝓢(EuclideanSpace ℝ (Fin d), ℝ))
    (y : EuclideanSpace ℝ (Fin d)) : ℂ := starRingEnd ℂ (fourierPaperReal g y)
private lemma norm_cF {d : ℕ} (g : 𝓢(EuclideanSpace ℝ (Fin d), ℝ)) (y) :
    ‖cF g y‖ = ‖fourierPaperReal g y‖ := RCLike.norm_conj _
private lemma cont_coord (a : Fin 2) : Continuous fun x : E2 ↦ x a := PiLp.continuous_apply 2 _ a

/-- Bilinear Frobenius pairing of two $2 \times 2$ complex matrices. -/
noncomputable def pairSum (A B : Fin 2 → Fin 2 → ℂ) : ℂ :=
  ∑ a : Fin 2, ∑ b : Fin 2, A a b * B a b

theorem pairSum_def (A B : Fin 2 → Fin 2 → ℂ) :
    pairSum A B = ∑ a : Fin 2, ∑ b : Fin 2, A a b * B a b := by rfl

theorem pairSum_add_right (A B C : Fin 2 → Fin 2 → ℂ) :
    pairSum A (fun a b ↦ B a b + C a b) = pairSum A B + pairSum A C := by
  simp only [pairSum, mul_add, Finset.sum_add_distrib]

theorem pairSum_mul_right (A B : Fin 2 → Fin 2 → ℂ) (c : ℂ) :
    pairSum A (fun a b ↦ c * B a b) = c * pairSum A B := by
  simp only [pairSum, Finset.mul_sum, mul_left_comm]

/-! ### 1. Taylor Bounds, Fourier Derivatives, and Reindexing Helpers -/

private noncomputable def taylor1Err (u : ℝ) : ℂ :=
  Complex.exp (Complex.I * (u : ℂ)) - 1 - Complex.I * (u : ℂ)

private noncomputable def taylor2Err (u : ℝ) : ℂ := taylor1Err u + (u : ℂ) ^ 2 / 2

private lemma norm_taylor1Err_le (u : ℝ) : ‖taylor1Err u‖ ≤ u ^ 2 / 2 := by
  have h := norm_exp_I_mul_sub_sum_range_le 1 u
  simp only [Finset.sum_range_succ, Nat.factorial_succ] at h; norm_num [sq_abs] at h
  change ‖Complex.exp (Complex.I * (u : ℂ)) - 1 - Complex.I * (u : ℂ)‖ ≤ _; rwa [sub_sub]

private lemma norm_taylor2Err_le (u : ℝ) : ‖taylor2Err u‖ ≤ |u| ^ 3 / 6 := by
  have h := norm_exp_I_mul_sub_sum_range_le 2 u
  simp only [Finset.sum_range_succ, Nat.factorial_succ] at h; norm_num [mul_pow, Complex.I_sq] at h
  rwa [show taylor2Err u = Complex.exp (Complex.I * (u : ℂ)) -
    (1 + Complex.I * (u : ℂ) + (-(u : ℂ) ^ 2) / 2) by dsimp only [taylor2Err, taylor1Err]; ring]

/-- Coordinate partial derivative of a 2D real-valued Schwartz function. -/
noncomputable def dfCoord (g : 𝓢(EuclideanSpace ℝ (Fin 2), ℝ)) (a : Fin 2) :
    𝓢(EuclideanSpace ℝ (Fin 2), ℝ) :=
  LineDeriv.lineDerivOp (EuclideanSpace.single a (1 : ℝ)) g

theorem dfCoord_def (g : 𝓢(EuclideanSpace ℝ (Fin 2), ℝ)) (a : Fin 2) :
    dfCoord g a = LineDeriv.lineDerivOp (EuclideanSpace.single a (1 : ℝ)) g := by rfl

@[simp]
theorem dfCoord_apply (g : 𝓢(EuclideanSpace ℝ (Fin 2), ℝ)) (a : Fin 2)
    (x : EuclideanSpace ℝ (Fin 2)) :
    dfCoord g a x = fderiv ℝ g x (EuclideanSpace.single a (1 : ℝ)) := by
  exact SchwartzMap.lineDerivOp_apply_eq_fderiv _ g x

/-- Fourier multiplier identity $y_a \overline{\mathcal{F}[g](y)} = (2\pi i)^{-1}
\overline{\mathcal{F}[\partial_a g](y)}$ on `𝓢(EuclideanSpace ℝ (Fin 2), ℝ)`. -/
theorem coord_mul_cF_eq (g : 𝓢(EuclideanSpace ℝ (Fin 2), ℝ)) (a : Fin 2)
    (y : EuclideanSpace ℝ (Fin 2)) :
    (y a : ℂ) * starRingEnd ℂ (fourierPaperReal g y) =
      (2 * Real.pi * Complex.I)⁻¹ * starRingEnd ℂ (fourierPaperReal (dfCoord g a) y) := by
  let m : E2 := EuclideanSpace.single a (1 : ℝ); let gc := toComplexSchwartz g
  have hcoe : (gc : E2 → ℂ) = fun z ↦ (g z : ℂ) := funext (toComplexSchwartz_apply g)
  have hcomm : toComplexSchwartz (dfCoord g a) = LineDeriv.lineDerivOp m gc := by
    ext x
    rw [toComplexSchwartz_apply, dfCoord_apply, SchwartzMap.lineDerivOp_apply_eq_fderiv, hcoe,
      show (fun z ↦ (g z : ℂ)) = Complex.ofRealCLM ∘ g from rfl,
      (Complex.ofRealCLM.hasFDerivAt.comp x g.differentiableAt.hasFDerivAt).fderiv]
    simp [m]
  have hfl := congrArg (fun φ : 𝓢(E2, ℂ) ↦ φ y) (SchwartzMap.fourier_lineDerivOp_eq gc m)
  rw [← hcomm, SchwartzMap.fourier_coe, smul_apply, SchwartzMap.smulLeftCLM_apply (by fun_prop),
    show (toComplexSchwartz (dfCoord g a) : E2 → ℂ) = fun z ↦ (dfCoord g a z : ℂ) from
      funext (toComplexSchwartz_apply _)] at hfl
  have hR : 𝓕 gc y = cF g y := by rw [cF, conj_fourierPaperReal, SchwartzMap.fourier_coe, hcoe]
  have hL : cF (dfCoord g a) y = 𝓕 (fun z ↦ (dfCoord g a z : ℂ)) y := by
    rw [cF, conj_fourierPaperReal]
  have hin : inner ℝ y m = y a := by dsimp only [m]; rw [EuclideanSpace.inner_single_right]; simp
  dsimp at hfl; rw [← hL, hR, hin] at hfl
  rw [show starRingEnd ℂ (fourierPaperReal g y) = cF g y from rfl,
    show starRingEnd ℂ (fourierPaperReal (dfCoord g a) y) = cF (dfCoord g a) y from rfl,
    hfl, ← mul_assoc, inv_mul_cancel₀ (by simp [Real.pi_ne_zero, Complex.I_ne_zero]), one_mul]

/-- The integral of a partial derivative $\partial_a g$ of a Schwartz function $g$ on
$\mathbb{R}^2$ vanishes. -/
theorem integral_dfCoord_eq_zero (g : 𝓢(EuclideanSpace ℝ (Fin 2), ℝ)) (a : Fin 2) :
    ∫ x : EuclideanSpace ℝ (Fin 2), dfCoord g a x = 0 := by
  have h0 := (coord_mul_cF_eq g a 0).symm
  rw [PiLp.zero_apply, Complex.ofReal_zero, zero_mul] at h0
  have hz := (mul_eq_zero.mp h0).resolve_left (inv_ne_zero (by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]))
  rwa [fourierPaperReal_zero, integral_complex_ofReal, Complex.conj_ofReal,
    Complex.ofReal_eq_zero] at hz

/-- Power rule for coordinate directional derivatives on Schwartz powers `powSchwartz f k hk`. -/
theorem dfCoord_pow (f : 𝓢(EuclideanSpace ℝ (Fin 2), ℝ)) {k : ℕ} (hk : 1 ≤ k) (a : Fin 2)
    (x : EuclideanSpace ℝ (Fin 2)) :
    dfCoord (powSchwartz f k hk) a x = (k : ℝ) * f x ^ (k - 1) * dfCoord f a x := by
  rw [dfCoord_apply, dfCoord_apply,
    show (powSchwartz f k hk : E2 → ℝ) = (fun z : ℝ ↦ z ^ k) ∘ f from
      funext (powSchwartz_apply f k hk),
    ((hasDerivAt_pow k (f x)).comp_hasFDerivAt x f.differentiableAt.hasFDerivAt).fderiv]
  simp [smul_eq_mul, mul_assoc]

/-- Second-order coordinate derivative identity for `powSchwartz f k hk` multiplied by
$f^{m-k}$ ($1 \le k \le m$, $m \ge 3$). -/
theorem dfCoord_sq_pow_mul (f : 𝓢(EuclideanSpace ℝ (Fin 2), ℝ)) {k m : ℕ} (hk : 1 ≤ k)
    (hkm : k ≤ m) (hm : 3 ≤ m) (a b : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) :
    dfCoord (dfCoord (powSchwartz f k hk) b) a x * f x ^ (m - k) =
      (k : ℝ) * (f x ^ (m - 1) * dfCoord (dfCoord f b) a x) +
        ((k : ℝ) ^ 2 - (k : ℝ)) * (f x ^ (m - 2) * dfCoord f a x * dfCoord f b x) := by
  rcases eq_or_lt_of_le hk with rfl | hk2
  · rw [powSchwartz_one]; simp [mul_comm]
  · obtain ⟨k', rfl⟩ : ∃ k', k = k' + 2 := ⟨k - 2, by omega⟩
    have h1 : HasFDerivAt (fun z ↦ ((k' + 2 : ℕ) : ℝ) * f z ^ (k' + 1))
        ((((k' + 2 : ℕ) : ℝ) * ((k' + 1 : ℕ) : ℝ) * f x ^ k') • fderiv ℝ f x) x :=
      (((hasDerivAt_pow (k' + 1) (f x)).const_mul _).comp_hasFDerivAt x
        f.differentiableAt.hasFDerivAt).congr_fderiv (by ext v; simp [mul_assoc])
    rw [dfCoord_apply, show (dfCoord (powSchwartz f (k' + 2) hk) b : E2 → ℝ) =
        (fun z ↦ ((k' + 2 : ℕ) : ℝ) * f z ^ (k' + 1)) * fun z ↦ dfCoord f b z from
        funext (dfCoord_pow f hk b), (h1.mul (dfCoord f b).differentiableAt.hasFDerivAt).fderiv]
    simp only [add_apply, smul_apply, smul_eq_mul, ← dfCoord_apply]
    have hm1 : f x ^ (k' + 1) * f x ^ (m - (k' + 2)) = f x ^ (m - 1) := by
      rw [← pow_add]; congr 1; omega
    have hm2 : f x ^ k' * f x ^ (m - (k' + 2)) = f x ^ (m - 2) := by
      rw [← pow_add]; congr 1; omega
    push_cast; linear_combination ((k' : ℝ) + 2) * dfCoord (dfCoord f b) a x * hm1 +
      ((k' : ℝ) + 2) * ((k' : ℝ) + 1) * dfCoord f a x * dfCoord f b x * hm2

theorem integrable_norm_sq_fourierPaperReal_mul_norm_sq {d : ℕ}
    (f : 𝓢(EuclideanSpace ℝ (Fin d), ℝ)) :
    Integrable (fun x ↦ ‖fourierPaperReal f x‖ ^ 2 * ‖x‖ ^ 2) volume := by
  rcases bddAbove_norm_fourierPaperReal_schwartz f with ⟨M, hM⟩
  refine ((integrable_pow_mul_norm_fourierPaperReal_schwartz f 2).const_mul M).mono'
    (((continuous_fourierPaperReal_schwartz f).norm.pow 2).mul
      (continuous_norm.pow 2)).aestronglyMeasurable (Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  exact (mul_le_mul_of_nonneg_right (hM ⟨x, rfl⟩) (by positivity)).trans_eq' (by ring)

theorem integrable_norm_of_integrable_sq {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → EuclideanSpace ℝ (Fin d)}
    (hX_m : AEMeasurable X P) (hX_L2 : Integrable (fun ω ↦ ‖X ω‖ ^ 2) P) :
    Integrable (fun ω ↦ ‖X ω‖) P :=
  ((integrable_const (1 : ℝ)).add hX_L2).mono' hX_m.norm.aestronglyMeasurable
    (Eventually.of_forall fun ω ↦ by
      rw [Real.norm_of_nonneg (norm_nonneg _)]; dsimp [Pi.add_apply]
      nlinarith [sq_nonneg (‖X ω‖ - 1)])

theorem nonStatLinearStat_zero_eq {d : ℕ} {Ω : Type*} (f : 𝓢(EuclideanSpace ℝ (Fin d), ℝ))
    (ξ : (Fin d → ℤ) → Ω → EuclideanSpace ℝ (Fin d)) (hd : 1 ≤ d) :
    nonStatLinearStat f ξ 0 = 0 := by
  ext ω; rw [nonStatLinearStat_def, Pi.zero_apply]
  have : Infinite (Fin d → ℤ) := Pi.infinite_of_exists_right (⟨0, hd⟩ : Fin d)
  simp [inv_zero, zero_smul, tsum_const, Nat.card_eq_zero_of_infinite]

theorem nonStatLinearStat_neg_eq {d : ℕ} {Ω : Type*} (f : 𝓢(EuclideanSpace ℝ (Fin d), ℝ))
    (ξ : (Fin d → ℤ) → Ω → EuclideanSpace ℝ (Fin d)) {r : ℝ} (ω : Ω) :
    nonStatLinearStat f ξ r ω = nonStatLinearStat f (fun x ω' ↦ -ξ (-x) ω') (-r) ω := by
  rw [nonStatLinearStat_def, nonStatLinearStat_def, ← (Equiv.neg (Fin d → ℤ)).tsum_eq]
  exact tsum_congr fun x ↦ by
    simp only [Equiv.neg_apply, intLatticeVec_neg]
    rw [inv_neg, neg_smul, ← smul_neg, neg_add, neg_neg]

theorem iIndepFun_neg_reindexed {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ξ : (Fin d → ℤ) → Ω → EuclideanSpace ℝ (Fin d)} (hξ_indep : iIndepFun ξ P) :
    iIndepFun (fun x ω ↦ -ξ (-x) ω) P :=
  (hξ_indep.precomp neg_injective).comp (fun _ ↦ Neg.neg) (fun _ ↦ measurable_neg)

theorem identDistrib_neg_reindexed {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ξ : (Fin d → ℤ) → Ω → EuclideanSpace ℝ (Fin d)}
    (hξ_id : ∀ x, IdentDistrib (ξ x) (ξ 0) P P) (x : Fin d → ℤ) :
    IdentDistrib (fun ω ↦ -ξ (-x) ω) (fun ω ↦ -ξ (-0) ω) P P := by
  rw [neg_zero]; exact (hξ_id (-x)).comp measurable_neg

theorem aemeasurable_nonStatLinearStat {d : ℕ} (hd : 1 ≤ d) {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (f : 𝓢(EuclideanSpace ℝ (Fin d), ℝ))
    {ξ : (Fin d → ℤ) → Ω → EuclideanSpace ℝ (Fin d)}
    (hξ_indep : iIndepFun ξ P) (hξ_id : ∀ x, IdentDistrib (ξ x) (ξ 0) P P) (r : ℝ) :
    AEMeasurable (nonStatLinearStat f ξ r) P := by
  rcases lt_trichotomy r 0 with hr | rfl | hr
  · rw [show nonStatLinearStat f ξ r = nonStatLinearStat f (fun x ω' ↦ -ξ (-x) ω') (-r) from
      funext fun ω ↦ nonStatLinearStat_neg_eq f ξ ω]
    exact (integrable_pow_nonStatLinearStat f (iIndepFun_neg_reindexed hξ_indep)
      (identDistrib_neg_reindexed hξ_id) (neg_pos.mpr hr)
      1).aestronglyMeasurable.aemeasurable.congr (Eventually.of_forall fun ω ↦ by simp)
  · rw [nonStatLinearStat_zero_eq f ξ hd]; exact aemeasurable_const
  · exact (integrable_pow_nonStatLinearStat f hξ_indep hξ_id hr
      1).aestronglyMeasurable.aemeasurable.congr (Eventually.of_forall fun ω ↦ by simp)

/-! ### 2. Second-Moment Limit and Taylor Expansion of $\varphi(y / r)$ -/

theorem two_mul_integral_r_sq_sin_sq_eq {d : ℕ} {Ω Ω' : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] {P : Measure Ω} {P' : Measure Ω'} [IsProbabilityMeasure P']
    {ξ₀ : Ω → EuclideanSpace ℝ (Fin d)} {ξ₁ ξ₂ : Ω' → EuclideanSpace ℝ (Fin d)}
    (hξ₁ : IdentDistrib ξ₁ ξ₀ P' P) (hξ₂ : IdentDistrib ξ₂ ξ₀ P' P) (hind : ξ₁ ⟂ᵢ[P'] ξ₂) (r : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    2 * ∫ ω', r ^ 2 * Real.sin (Real.pi * ⟪ξ₁ ω' - ξ₂ ω', x⟫ / r) ^ 2 ∂P' =
      r ^ 2 * (1 - ‖perturbationCharFun ξ₀ P (r⁻¹ • x)‖ ^ 2) := by
  have hc := one_sub_norm_sq_perturbationCharFun (IdentDistrib.refl hξ₁.aemeasurable_fst)
    (hξ₂.trans hξ₁.symm) hind (r⁻¹ • x)
  rw [← congrFun (perturbationCharFun_congr_identDistrib hξ₁.symm) (r⁻¹ • x)] at hc
  simp_rw [real_inner_smul_left, show ∀ ω', Real.pi * (r⁻¹ * ⟪x, ξ₁ ω' - ξ₂ ω'⟫) =
      Real.pi * ⟪ξ₁ ω' - ξ₂ ω', x⟫ / r from fun _ ↦ by rw [real_inner_comm]; ring] at hc
  rw [integral_const_mul, mul_left_comm, ← hc]

theorem continuous_perturbationCharFun {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsFiniteMeasure P] {X : Ω → EuclideanSpace ℝ (Fin d)}
    (hX : AEMeasurable X P) : Continuous (perturbationCharFun X P) :=
  (show perturbationCharFun X P = fun t ↦ charFun (P.map X) ((2 * Real.pi) • t) from
    funext (perturbationCharFun_eq_charFun hX)) ▸
    continuous_charFun.comp (continuous_const_smul (2 * Real.pi))

theorem cont_pertChar_sub_one {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {ξ₀ : Ω → EuclideanSpace ℝ (Fin 2)} (hξ₀ : AEMeasurable ξ₀ P) (r : ℝ) :
    Continuous fun y : EuclideanSpace ℝ (Fin 2) ↦ perturbationCharFun ξ₀ P (r⁻¹ • y) - 1 :=
  ((continuous_perturbationCharFun P hξ₀).comp (continuous_const_smul r⁻¹)).sub continuous_const

theorem integrable_fourier_sq_mul_one_sub_charFun {d : ℕ}
    (f : 𝓢(EuclideanSpace ℝ (Fin d), ℝ)) {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ξ₀ : Ω → EuclideanSpace ℝ (Fin d)}
    (hξ₀_m : AEMeasurable ξ₀ P) (r : ℝ) :
    (∀ x, 0 ≤ 1 - ‖perturbationCharFun ξ₀ P (r⁻¹ • x)‖ ^ 2 ∧
        1 - ‖perturbationCharFun ξ₀ P (r⁻¹ • x)‖ ^ 2 ≤ 1) ∧
      Integrable (fun x ↦ ‖fourierPaperReal f x‖ ^ 2 *
        (1 - ‖perturbationCharFun ξ₀ P (r⁻¹ • x)‖ ^ 2)) volume ∧
      ∫ x, ‖fourierPaperReal f x‖ ^ 2 * (1 - ‖perturbationCharFun ξ₀ P (r⁻¹ • x)‖ ^ 2) ≤
        ∫ x, ‖fourierPaperReal f x‖ ^ 2 := by
  have hbd (x) : 0 ≤ 1 - ‖perturbationCharFun ξ₀ P (r⁻¹ • x)‖ ^ 2 ∧
      1 - ‖perturbationCharFun ξ₀ P (r⁻¹ • x)‖ ^ 2 ≤ 1 :=
    ⟨sub_nonneg.mpr (pow_le_one₀ (n := 2) (norm_nonneg _)
      (norm_perturbationCharFun_le ξ₀ P (r⁻¹ • x))), sub_le_self 1 (sq_nonneg _)⟩
  have hint : Integrable (fun x ↦ ‖fourierPaperReal f x‖ ^ 2 *
      (1 - ‖perturbationCharFun ξ₀ P (r⁻¹ • x)‖ ^ 2)) volume :=
    (integrable_norm_sq_fourierPaperReal f).mono'
      (((continuous_fourierPaperReal_schwartz f).norm.pow 2).mul (continuous_const.sub
        (((continuous_perturbationCharFun P hξ₀_m).comp (continuous_const_smul r⁻¹)).norm.pow
          2))).aestronglyMeasurable (Eventually.of_forall fun x ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (hbd x).1)]
        exact mul_le_of_le_one_right (sq_nonneg _) (hbd x).2)
  exact ⟨hbd, hint, integral_mono hint (integrable_norm_sq_fourierPaperReal f) fun x ↦
    mul_le_of_le_one_right (sq_nonneg _) (hbd x).2⟩

theorem ip_sq_le {d : ℕ} (y v : EuclideanSpace ℝ (Fin d)) :
    ⟪y, v⟫ ^ 2 ≤ ‖y‖ ^ 2 * ‖v‖ ^ 2 := by
  simpa [mul_pow] using pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm y v) 2

private lemma r_sq_sin_sq_le {d : ℕ} {r : ℝ} (hr : 0 < r) (v x : EuclideanSpace ℝ (Fin d)) :
    r ^ 2 * Real.sin (Real.pi * ⟪v, x⟫ / r) ^ 2 ≤ Real.pi ^ 2 * ‖v‖ ^ 2 * ‖x‖ ^ 2 := by
  refine (mul_le_mul_of_nonneg_left (sq_le_sq.mpr Real.abs_sin_le_abs) (sq_nonneg r)).trans ?_
  rw [show r ^ 2 * (Real.pi * ⟪v, x⟫ / r) ^ 2 = Real.pi ^ 2 * ⟪v, x⟫ ^ 2 by field_simp [hr.ne'],
    mul_assoc]
  exact mul_le_mul_of_nonneg_left (ip_sq_le v x) (sq_nonneg _)

theorem integrable_r_sq_sin_sq {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {g : α → EuclideanSpace ℝ (Fin 2)} (hg : AEMeasurable g μ) (r : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    Integrable (fun ω ↦ r ^ 2 * Real.sin (Real.pi * ⟪g ω, x⟫ / r) ^ 2) μ :=
  Integrable.of_bound ((by fun_prop : Continuous fun v : E2 ↦ r ^ 2 *
    Real.sin (Real.pi * ⟪v, x⟫ / r) ^ 2).aestronglyMeasurable.comp_aemeasurable hg) (r ^ 2)
    (Eventually.of_forall fun _ ↦ by
      rw [Real.norm_of_nonneg (by positivity)]
      exact mul_le_of_le_one_right (sq_nonneg r) (Real.sin_sq_le_one _))

theorem tendsto_sq_mul_sin_sq_div (u : ℝ) :
    Tendsto (fun r : ℝ ↦ r ^ 2 * Real.sin (Real.pi * u / r) ^ 2) atTop
      (𝓝 (Real.pi ^ 2 * u ^ 2)) := by
  by_cases hu : u = 0
  · subst hu; simp
  · have h_sin : Tendsto (fun t : ℝ ↦ Real.sin t / t) (𝓝[≠] 0) (𝓝 1) := by
      have h := hasDerivAt_iff_tendsto_slope_zero.mp (Real.hasDerivAt_sin 0)
      rw [Real.cos_zero] at h; exact h.congr fun _ ↦ by simp [div_eq_inv_mul]
    have h2 := ((tendsto_const_nhds (x := Real.pi * u)).mul (h_sin.comp
      (tendsto_nhdsWithin_iff.mpr ⟨by simpa using tendsto_const_nhds.div_atTop tendsto_id,
        (eventually_gt_atTop (0 : ℝ)).mono fun r hr ↦
          div_ne_zero (mul_ne_zero Real.pi_ne_zero hu) hr.ne'⟩))).pow 2
    rw [mul_one, mul_pow] at h2
    exact h2.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun r hr ↦ by
      dsimp [Function.comp_apply]; field_simp [hu, hr.ne'])

/-- Limiting $d = 2$ variance of $T_r^0$ under $\mathbb{E}[\|\xi_0\|^2] < \infty$:
$\mathrm{Var}[T_r^0] \to 2\pi^2 \int_{\mathbb{R}^2} |\mathcal{F}[f](x)|^2
\mathbb{E}[\langle \xi_1 - \xi_2, x\rangle^2]\,\mathrm{d}x$. -/
theorem tendsto_variance_nonStatLinearStat_dim_two (f : 𝓢(EuclideanSpace ℝ (Fin 2), ℝ))
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {ξ : (Fin 2 → ℤ) → Ω → EuclideanSpace ℝ (Fin 2)} (hξ_indep : iIndepFun ξ P)
    (hξ_id : ∀ x, IdentDistrib (ξ x) (ξ 0) P P) (hξ_L2 : Integrable (fun ω ↦ ‖ξ 0 ω‖ ^ 2) P)
    {ξ₁ ξ₂ : Ω' → EuclideanSpace ℝ (Fin 2)} (hξ₁ : IdentDistrib ξ₁ (ξ 0) P' P)
    (hξ₂ : IdentDistrib ξ₂ (ξ 0) P' P) (hind : ξ₁ ⟂ᵢ[P'] ξ₂) :
    Tendsto (fun r : ℝ ↦ variance (nonStatLinearStat f ξ r) P) atTop
      (𝓝 (2 * Real.pi ^ 2 * ∫ x : EuclideanSpace ℝ (Fin 2), ‖fourierPaperReal f x‖ ^ 2 *
        ∫ ω', ⟪ξ₁ ω' - ξ₂ ω', x⟫ ^ 2 ∂P')) := by
  have hL2_of {Y : Ω' → E2} (hY : IdentDistrib Y (ξ 0) P' P) :
      Integrable (fun ω' ↦ ‖Y ω'‖ ^ 2) P' := by
    simpa [Function.comp_def] using
      (hY.symm.comp (continuous_norm.pow 2).measurable).integrable_iff.mp hξ_L2
  have hm_diff : AEMeasurable (fun ω' ↦ ξ₁ ω' - ξ₂ ω') P' :=
    hξ₁.aemeasurable_fst.sub hξ₂.aemeasurable_fst
  have hdiff_L2 : Integrable (fun ω' ↦ ‖ξ₁ ω' - ξ₂ ω'‖ ^ 2) P' :=
    (((hL2_of hξ₁).add (hL2_of hξ₂)).const_mul 2).mono'
      (hm_diff.norm.pow_const 2).aestronglyMeasurable (Eventually.of_forall fun ω' ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]; dsimp [Pi.add_apply]
        have := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le (ξ₁ ω') (ξ₂ ω')) 2
        nlinarith [sq_nonneg (‖ξ₁ ω'‖ - ‖ξ₂ ω'‖)])
  let C_diff : ℝ := ∫ ω', ‖ξ₁ ω' - ξ₂ ω'‖ ^ 2 ∂P'
  let J_in : ℝ → E2 → ℝ := fun r x ↦
    ∫ ω', r ^ 2 * Real.sin (Real.pi * ⟪ξ₁ ω' - ξ₂ ω', x⟫ / r) ^ 2 ∂P'
  have hJ_in_lim (x : E2) : Tendsto (fun r ↦ J_in r x) atTop
      (𝓝 (Real.pi ^ 2 * ∫ ω', ⟪ξ₁ ω' - ξ₂ ω', x⟫ ^ 2 ∂P')) := by
    rw [← integral_const_mul]
    exact tendsto_integral_filter_of_dominated_convergence
      (fun ω' ↦ Real.pi ^ 2 * ‖ξ₁ ω' - ξ₂ ω'‖ ^ 2 * ‖x‖ ^ 2)
      (Eventually.of_forall fun r ↦ (integrable_r_sq_sin_sq hm_diff r x).aestronglyMeasurable)
      ((eventually_gt_atTop (0 : ℝ)).mono fun r hr ↦ Eventually.of_forall fun ω' ↦ by
        rw [Real.norm_of_nonneg (by positivity)]; exact r_sq_sin_sq_le hr _ x)
      ((hdiff_L2.const_mul (Real.pi ^ 2)).mul_const _)
      (Eventually.of_forall fun _ ↦ tendsto_sq_mul_sin_sq_div _)
  have h_in_eq {r : ℝ} (x : E2) :
      2 * J_in r x = r ^ 2 * (1 - ‖perturbationCharFun (ξ 0) P (r⁻¹ • x)‖ ^ 2) :=
    two_mul_integral_r_sq_sin_sq_eq hξ₁ hξ₂ hind r x
  have houter_lim : Tendsto (fun r : ℝ ↦ 2 * ∫ x : E2, ‖fourierPaperReal f x‖ ^ 2 * J_in r x)
      atTop (𝓝 (2 * Real.pi ^ 2 * ∫ x : E2, ‖fourierPaperReal f x‖ ^ 2 *
        ∫ ω', ⟪ξ₁ ω' - ξ₂ ω', x⟫ ^ 2 ∂P')) := by
    have h_int_lim : Tendsto (fun r : ℝ ↦ ∫ x : E2, ‖fourierPaperReal f x‖ ^ 2 * J_in r x) atTop
        (𝓝 (∫ x : E2, ‖fourierPaperReal f x‖ ^ 2 *
          (Real.pi ^ 2 * ∫ ω', ⟪ξ₁ ω' - ξ₂ ω', x⟫ ^ 2 ∂P'))) :=
      tendsto_integral_filter_of_dominated_convergence
        (fun x ↦ Real.pi ^ 2 * C_diff * (‖fourierPaperReal f x‖ ^ 2 * ‖x‖ ^ 2))
        (Eventually.of_forall fun r ↦ ((integrable_fourier_sq_mul_one_sub_charFun f
          (hξ_id 0).aemeasurable_snd r).2.1.const_mul (r ^ 2 / 2)).aestronglyMeasurable.congr
          (Eventually.of_forall fun x ↦ by
            dsimp only; rw [show J_in r x = (r ^ 2 / 2) * (1 - ‖perturbationCharFun (ξ 0) P
              (r⁻¹ • x)‖ ^ 2) by linarith [h_in_eq x (r := r)]]; ring))
        ((eventually_gt_atTop (0 : ℝ)).mono fun r hr ↦ Eventually.of_forall fun x ↦ by
          have hJ_bd : ‖J_in r x‖ ≤ Real.pi ^ 2 * C_diff * ‖x‖ ^ 2 := by
            rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ by positivity)]
            exact (integral_mono (integrable_r_sq_sin_sq hm_diff r x)
              ((hdiff_L2.const_mul (Real.pi ^ 2)).mul_const _) fun ω' ↦ r_sq_sin_sq_le hr _ x
              ).trans_eq (by dsimp [C_diff]; rw [integral_mul_const, integral_const_mul])
          rw [norm_mul, Real.norm_of_nonneg (sq_nonneg _)]
          exact (mul_le_mul_of_nonneg_left hJ_bd (sq_nonneg _)).trans_eq (by ring))
        ((integrable_norm_sq_fourierPaperReal_mul_norm_sq f).const_mul _)
        (Eventually.of_forall fun x ↦ (hJ_in_lim x).const_mul _)
    have hlim_eq : 2 * Real.pi ^ 2 * ∫ x : E2, ‖fourierPaperReal f x‖ ^ 2 *
          ∫ ω', ⟪ξ₁ ω' - ξ₂ ω', x⟫ ^ 2 ∂P' =
        2 * ∫ x : E2, ‖fourierPaperReal f x‖ ^ 2 *
          (Real.pi ^ 2 * ∫ ω', ⟪ξ₁ ω' - ξ₂ ω', x⟫ ^ 2 ∂P') := by
      rw [← integral_const_mul, ← integral_const_mul]
      exact integral_congr_ae (Eventually.of_forall fun _ ↦ by ring)
    rw [hlim_eq]; exact h_int_lim.const_mul 2
  rcases cor_expec_var_variance (d := 2) f hξ_indep hξ_id zero_lt_one with ⟨C_var, _, hC_var⟩
  have hrem_zero : Tendsto (fun r : ℝ ↦ variance (nonStatLinearStat f ξ r) P -
      2 * ∫ x : E2, ‖fourierPaperReal f x‖ ^ 2 * J_in r x) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (by simpa using tendsto_inv_atTop_zero.const_mul C_var)
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    rw [show 2 * ∫ x : E2, ‖fourierPaperReal f x‖ ^ 2 * J_in r x = r ^ 2 * ∫ x : E2,
        ‖fourierPaperReal f x‖ ^ 2 * (1 - ‖perturbationCharFun (ξ 0) P (r⁻¹ • x)‖ ^ 2) from by
      rw [← integral_const_mul, ← integral_const_mul]
      exact integral_congr_ae (Eventually.of_forall fun x ↦ by
        dsimp; rw [mul_left_comm, h_in_eq]; ring), Real.norm_eq_abs]
    simpa [Real.rpow_neg_one] using hC_var hr
  have hsum := hrem_zero.add houter_lim; rw [zero_add] at hsum
  exact hsum.congr fun r ↦ sub_add_cancel _ _

private noncomputable abbrev twoPiIpDiv (y v : E2) (r : ℝ) : ℝ := 2 * Real.pi * ⟪y, v⟫ / r

private lemma taylor1_rem_norm_le (y v : E2) {r : ℝ} (hr : 0 < r) :
    ‖taylor1Err (twoPiIpDiv y v r)‖ ≤ (2 * Real.pi ^ 2 * ‖y‖ ^ 2 / r ^ 2) * ‖v‖ ^ 2 := by
  refine (norm_taylor1Err_le _).trans ?_
  calc (twoPiIpDiv y v r) ^ 2 / 2 = (2 * Real.pi ^ 2 / r ^ 2) * ⟪y, v⟫ ^ 2 := by ring
    _ ≤ (2 * Real.pi ^ 2 / r ^ 2) * (‖y‖ ^ 2 * ‖v‖ ^ 2) := by gcongr; exact ip_sq_le y v
    _ = (2 * Real.pi ^ 2 * ‖y‖ ^ 2 / r ^ 2) * ‖v‖ ^ 2 := by ring

private lemma integrable_cexp_I_mul {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ξ₀ : Ω → E2} (hξ₀_m : AEMeasurable ξ₀ P) (r : ℝ) (y : E2) :
    Integrable (fun ω ↦ Complex.exp (Complex.I * ((twoPiIpDiv y (ξ₀ ω) r : ℝ) : ℂ))) P :=
  Integrable.of_bound ((by fun_prop : Continuous fun v : E2 ↦
    Complex.exp (Complex.I * ((twoPiIpDiv y v r : ℝ) : ℂ))
    ).aestronglyMeasurable.comp_aemeasurable hξ₀_m) 1 (Eventually.of_forall fun ω ↦ by
      rw [mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I])

private lemma perturbationCharFun_sub_one_eq_integral {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ξ₀ : Ω → E2} (hξ₀_m : AEMeasurable ξ₀ P)
    (r : ℝ) (y : E2) : perturbationCharFun ξ₀ P (r⁻¹ • y) - 1 =
      ∫ ω, (Complex.exp (Complex.I * ((twoPiIpDiv y (ξ₀ ω) r : ℝ) : ℂ)) - 1) ∂P := by
  rw [perturbationCharFun_def, integral_sub (integrable_cexp_I_mul hξ₀_m r y) (integrable_const _),
    integral_const, probReal_univ, one_smul]
  refine congrArg (· - 1) (integral_congr_ae (Eventually.of_forall fun ω ↦ ?_))
  dsimp only; rw [real_inner_smul_left]; simp [twoPiIpDiv]; ring_nf

theorem perturbationCharFun_sub_one_norm_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ξ₀ : Ω → EuclideanSpace ℝ (Fin 2)}
    (hξ₀_m : AEMeasurable ξ₀ P) (hξ₀_L1 : Integrable (fun ω ↦ ‖ξ₀ ω‖) P) {r : ℝ} (hr : 0 < r)
    (y : EuclideanSpace ℝ (Fin 2)) :
    ‖perturbationCharFun ξ₀ P (r⁻¹ • y) - 1‖ ≤ (2 * Real.pi * ∫ ω, ‖ξ₀ ω‖ ∂P) * ‖y‖ / r := by
  rw [perturbationCharFun_sub_one_eq_integral hξ₀_m r y]
  refine (norm_integral_le_integral_norm _).trans ((integral_mono
    ((integrable_cexp_I_mul hξ₀_m r y).sub (integrable_const 1)).norm
    (hξ₀_L1.const_mul (2 * Real.pi * ‖y‖ / r)) fun ω ↦
      (Real.norm_exp_I_mul_ofReal_sub_one_le (x := twoPiIpDiv y (ξ₀ ω) r)).trans (by
        rw [Real.norm_eq_abs, abs_div, abs_of_pos hr, abs_mul,
          abs_of_nonneg (by positivity : 0 ≤ 2 * Real.pi)]
        exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _)
          (by positivity)) hr.le).trans_eq (by ring))).trans_eq (by rw [integral_const_mul]; ring))

/-- First-order Taylor coefficient of `perturbationCharFun ξ₀ P` along coordinate `a`. -/
noncomputable def linC {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (ξ₀ : Ω → EuclideanSpace ℝ (Fin 2)) (a : Fin 2) : ℂ :=
  2 * Real.pi * Complex.I * ((∫ ω, ξ₀ ω a ∂P : ℝ) : ℂ)

theorem linC_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (ξ₀ : Ω → EuclideanSpace ℝ (Fin 2)) (a : Fin 2) :
    linC P ξ₀ a = 2 * Real.pi * Complex.I * ((∫ ω, ξ₀ ω a ∂P : ℝ) : ℂ) := by rfl

/-- Linear term in the Taylor expansion of `perturbationCharFun ξ₀ P (r⁻¹ • y) - 1`. -/
noncomputable def linT {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (ξ₀ : Ω → EuclideanSpace ℝ (Fin 2)) (y : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  ∑ a : Fin 2, linC P ξ₀ a * (y a : ℂ)

theorem linT_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (ξ₀ : Ω → EuclideanSpace ℝ (Fin 2)) (y : EuclideanSpace ℝ (Fin 2)) :
    linT P ξ₀ y = ∑ a : Fin 2, linC P ξ₀ a * (y a : ℂ) := by rfl

/-- Second-order Taylor coefficient of `perturbationCharFun ξ₀ P` along coordinates `(a, b)`. -/
noncomputable def quadC {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (ξ₀ : Ω → EuclideanSpace ℝ (Fin 2)) (a b : Fin 2) : ℂ :=
  -2 * Real.pi ^ 2 * ((∫ ω, ξ₀ ω a * ξ₀ ω b ∂P : ℝ) : ℂ)

theorem quadC_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (ξ₀ : Ω → EuclideanSpace ℝ (Fin 2)) (a b : Fin 2) :
    quadC P ξ₀ a b = -2 * Real.pi ^ 2 * ((∫ ω, ξ₀ ω a * ξ₀ ω b ∂P : ℝ) : ℂ) := by rfl

/-- Quadratic term in the Taylor expansion of `perturbationCharFun ξ₀ P (r⁻¹ • y) - 1`. -/
noncomputable def quadT {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (ξ₀ : Ω → EuclideanSpace ℝ (Fin 2)) (y : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  ∑ a : Fin 2, ∑ b : Fin 2, quadC P ξ₀ a b * (y a : ℂ) * (y b : ℂ)

theorem quadT_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (ξ₀ : Ω → EuclideanSpace ℝ (Fin 2)) (y : EuclideanSpace ℝ (Fin 2)) :
    quadT P ξ₀ y = ∑ a : Fin 2, ∑ b : Fin 2, quadC P ξ₀ a b * (y a : ℂ) * (y b : ℂ) := by rfl

/-- Integral formula `linT P ξ₀ y = 2πi ∫ ⟪y, ξ₀ ω⟫ ∂P` for integrable `ξ₀`. -/
theorem linT_eq_integral {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ξ₀ : Ω → EuclideanSpace ℝ (Fin 2)} (hξ₀_m : AEMeasurable ξ₀ P)
    (hξ₀_L1 : Integrable (fun ω ↦ ‖ξ₀ ω‖) P) (y : EuclideanSpace ℝ (Fin 2)) :
    linT P ξ₀ y = 2 * Real.pi * Complex.I * ((∫ ω, ⟪y, ξ₀ ω⟫ ∂P : ℝ) : ℂ) := by
  have hc (a : Fin 2) : Integrable (fun ω ↦ ξ₀ ω a) P :=
    hξ₀_L1.mono' ((cont_coord a).aestronglyMeasurable.comp_aemeasurable hξ₀_m)
      (Eventually.of_forall fun ω ↦ PiLp.norm_apply_le (ξ₀ ω) a)
  rw [show (fun ω ↦ ⟪y, ξ₀ ω⟫) = fun ω ↦ y 0 * ξ₀ ω 0 + y 1 * ξ₀ ω 1 from funext fun ω ↦ by
      rw [PiLp.inner_apply]; simp [Fin.sum_univ_two, mul_comm],
    integral_add ((hc 0).const_mul _) ((hc 1).const_mul _), integral_const_mul, integral_const_mul]
  dsimp [linT, linC]; rw [Fin.sum_univ_two]; push_cast; ring

/-- Integral formula `quadT P ξ₀ y = -2π² ∫ ⟪y, ξ₀ ω⟫² ∂P` for square-integrable `ξ₀`. -/
theorem quadT_eq_integral {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ξ₀ : Ω → EuclideanSpace ℝ (Fin 2)} (hξ₀_m : AEMeasurable ξ₀ P)
    (hξ₀_L2 : Integrable (fun ω ↦ ‖ξ₀ ω‖ ^ 2) P) (y : EuclideanSpace ℝ (Fin 2)) :
    quadT P ξ₀ y = -2 * Real.pi ^ 2 * ((∫ ω, ⟪y, ξ₀ ω⟫ ^ 2 ∂P : ℝ) : ℂ) := by
  have hm (a b : Fin 2) : Integrable (fun ω ↦ ξ₀ ω a * ξ₀ ω b) P :=
    hξ₀_L2.mono' (((cont_coord a).mul (cont_coord b)).aestronglyMeasurable.comp_aemeasurable hξ₀_m)
      (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_mul, sq]
        exact mul_le_mul (PiLp.norm_apply_le (ξ₀ ω) a) (PiLp.norm_apply_le (ξ₀ ω) b)
          (abs_nonneg _) (norm_nonneg _))
  have hi (a : Fin 2) : Integrable (fun ω ↦ y a * y 0 * (ξ₀ ω a * ξ₀ ω 0) +
      y a * y 1 * (ξ₀ ω a * ξ₀ ω 1)) P := ((hm a 0).const_mul _).add ((hm a 1).const_mul _)
  rw [show (fun ω ↦ ⟪y, ξ₀ ω⟫ ^ 2) = fun ω ↦ (y 0 * y 0 * (ξ₀ ω 0 * ξ₀ ω 0) +
      y 0 * y 1 * (ξ₀ ω 0 * ξ₀ ω 1)) + (y 1 * y 0 * (ξ₀ ω 1 * ξ₀ ω 0) +
      y 1 * y 1 * (ξ₀ ω 1 * ξ₀ ω 1)) from funext fun ω ↦ by
        simp only [PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial]; ring,
    integral_add (hi 0) (hi 1), integral_add ((hm 0 0).const_mul _) ((hm 0 1).const_mul _),
    integral_add ((hm 1 0).const_mul _) ((hm 1 1).const_mul _)]
  simp_rw [integral_const_mul]; dsimp [quadT, quadC]; simp only [Fin.sum_univ_two]; push_cast; ring

private lemma perturbationCharFun_taylor1_eq_integral {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ξ₀ : Ω → E2} (hξ₀_m : AEMeasurable ξ₀ P)
    (hξ₀_L1 : Integrable (fun ω ↦ ‖ξ₀ ω‖) P) {r : ℝ} (hr : 0 < r) (y : E2) :
    (r : ℂ) ^ 2 * (perturbationCharFun ξ₀ P (r⁻¹ • y) - 1) - (r : ℂ) * linT P ξ₀ y =
      (r : ℂ) ^ 2 * ∫ ω, taylor1Err (twoPiIpDiv y (ξ₀ ω) r) ∂P := by
  have hip : Integrable (fun ω ↦ ⟪y, ξ₀ ω⟫) P := (hξ₀_L1.const_mul ‖y‖).mono'
    ((continuous_inner.comp (continuous_const.prodMk continuous_id)
      ).aestronglyMeasurable.comp_aemeasurable hξ₀_m)
    (Eventually.of_forall fun ω ↦ by rw [Real.norm_eq_abs]; exact abs_real_inner_le_norm _ _)
  have hint_u : Integrable (fun ω ↦ Complex.I * ((twoPiIpDiv y (ξ₀ ω) r : ℝ) : ℂ)) P :=
    ((hip.const_mul (2 * Real.pi)).div_const r).ofReal.const_mul _
  have hint_exp : Integrable
      (fun ω ↦ Complex.exp (Complex.I * ((twoPiIpDiv y (ξ₀ ω) r : ℝ) : ℂ)) - 1) P :=
    (integrable_cexp_I_mul hξ₀_m r y).sub (integrable_const (1 : ℂ))
  have hlin : (r : ℂ) * linT P ξ₀ y =
      (r : ℂ) ^ 2 * ∫ ω, Complex.I * ((twoPiIpDiv y (ξ₀ ω) r : ℝ) : ℂ) ∂P := by
    simp_rw [show ∀ ω, Complex.I * ((twoPiIpDiv y (ξ₀ ω) r : ℝ) : ℂ) =
        (Complex.I * (2 * (Real.pi : ℂ) / (r : ℂ))) * (⟪y, ξ₀ ω⟫ : ℂ) from fun _ ↦ by
      push_cast; ring, integral_const_mul, integral_complex_ofReal, linT_eq_integral hξ₀_m hξ₀_L1]
    field_simp [Complex.ofReal_ne_zero.mpr hr.ne']
  rw [perturbationCharFun_sub_one_eq_integral hξ₀_m r y, hlin, ← mul_sub,
    ← integral_sub hint_exp hint_u]; rfl

private lemma integrable_taylor1_rem {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ξ₀ : Ω → E2} (hξ₀_m : AEMeasurable ξ₀ P) (hξ₀_L2 : Integrable (fun ω ↦ ‖ξ₀ ω‖ ^ 2) P)
    {r : ℝ} (hr : 0 < r) (y : E2) :
    Integrable (fun ω ↦ taylor1Err (twoPiIpDiv y (ξ₀ ω) r)) P :=
  (hξ₀_L2.const_mul (2 * Real.pi ^ 2 * ‖y‖ ^ 2 / r ^ 2)).mono'
    ((by dsimp only [taylor1Err]; fun_prop : Continuous fun v : E2 ↦
      taylor1Err (twoPiIpDiv y v r)).aestronglyMeasurable.comp_aemeasurable hξ₀_m)
    (Eventually.of_forall fun ω ↦ taylor1_rem_norm_le y (ξ₀ ω) hr)

/-- Uniform quadratic remainder bound for the first-order Taylor expansion of
`perturbationCharFun ξ₀ P (r⁻¹ • y) - 1`. -/
theorem perturbationCharFun_taylor1_norm_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ξ₀ : Ω → EuclideanSpace ℝ (Fin 2)}
    (hξ₀_m : AEMeasurable ξ₀ P) (hξ₀_L2 : Integrable (fun ω ↦ ‖ξ₀ ω‖ ^ 2) P) {r : ℝ} (hr : 0 < r)
    (y : EuclideanSpace ℝ (Fin 2)) :
    ‖(r : ℂ) ^ 2 * (perturbationCharFun ξ₀ P (r⁻¹ • y) - 1) - (r : ℂ) * linT P ξ₀ y‖ ≤
      (2 * Real.pi ^ 2 * ∫ ω, ‖ξ₀ ω‖ ^ 2 ∂P) * ‖y‖ ^ 2 := by
  rw [perturbationCharFun_taylor1_eq_integral hξ₀_m
    (integrable_norm_of_integrable_sq hξ₀_m hξ₀_L2) hr y, norm_mul, norm_pow,
    Complex.norm_real, Real.norm_of_nonneg hr.le]
  calc r ^ 2 * ‖∫ ω, taylor1Err (twoPiIpDiv y (ξ₀ ω) r) ∂P‖
      ≤ r ^ 2 * ∫ ω, ‖taylor1Err (twoPiIpDiv y (ξ₀ ω) r)‖ ∂P :=
        mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (sq_nonneg r)
    _ ≤ r ^ 2 * ∫ ω, (2 * Real.pi ^ 2 * ‖y‖ ^ 2 / r ^ 2) * ‖ξ₀ ω‖ ^ 2 ∂P :=
        mul_le_mul_of_nonneg_left (integral_mono
          (integrable_taylor1_rem hξ₀_m hξ₀_L2 hr y).norm (hξ₀_L2.const_mul _)
          fun ω ↦ taylor1_rem_norm_le y (ξ₀ ω) hr) (sq_nonneg r)
    _ = (2 * Real.pi ^ 2 * ∫ ω, ‖ξ₀ ω‖ ^ 2 ∂P) * ‖y‖ ^ 2 := by
        rw [integral_const_mul]; field_simp [hr.ne']

/-- Pointwise convergence of the second-order Taylor remainder of
`perturbationCharFun ξ₀ P (r⁻¹ • y) - 1` to `quadT P ξ₀ y` as $r \to \infty$. -/
theorem perturbationCharFun_taylor2_tendsto {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ξ₀ : Ω → EuclideanSpace ℝ (Fin 2)}
    (hξ₀_m : AEMeasurable ξ₀ P) (hξ₀_L2 : Integrable (fun ω ↦ ‖ξ₀ ω‖ ^ 2) P)
    (y : EuclideanSpace ℝ (Fin 2)) :
    Tendsto (fun r : ℝ ↦ (r : ℂ) ^ 2 * (perturbationCharFun ξ₀ P (r⁻¹ • y) - 1) -
        (r : ℂ) * linT P ξ₀ y) atTop (𝓝 (quadT P ξ₀ y)) := by
  have hξ₀_L1 := integrable_norm_of_integrable_sq hξ₀_m hξ₀_L2
  have hsq_le (r : ℝ) (v : E2) : (twoPiIpDiv y v r) ^ 2 / 2 ≤
      (2 * Real.pi ^ 2 * ‖y‖ ^ 2 / r ^ 2) * ‖v‖ ^ 2 := by
    rw [show (twoPiIpDiv y v r) ^ 2 / 2 = (2 * Real.pi ^ 2 / r ^ 2) * ⟪y, v⟫ ^ 2 by ring]
    exact (mul_le_mul_of_nonneg_left (ip_sq_le y v) (by positivity)).trans_eq (by ring)
  let I_r : ℝ → Ω → ℂ := fun r ω ↦ (r : ℂ) ^ 2 * taylor2Err (twoPiIpDiv y (ξ₀ ω) r)
  have hdiff_eq {r : ℝ} (hr : 0 < r) :
      (r : ℂ) ^ 2 * (perturbationCharFun ξ₀ P (r⁻¹ • y) - 1) - (r : ℂ) * linT P ξ₀ y -
          quadT P ξ₀ y = ∫ ω, I_r r ω ∂P := by
    have hquad_eq : (r : ℂ) ^ 2 * ∫ ω, ((twoPiIpDiv y (ξ₀ ω) r : ℝ) : ℂ) ^ 2 / 2 ∂P =
        -quadT P ξ₀ y := by
      simp_rw [show ∀ ω, ((twoPiIpDiv y (ξ₀ ω) r : ℝ) : ℂ) ^ 2 / 2 =
          (2 * (Real.pi : ℂ) ^ 2 / (r : ℂ) ^ 2) * ((⟪y, ξ₀ ω⟫ ^ 2 : ℝ) : ℂ) from
        fun _ ↦ by push_cast; ring, integral_const_mul, integral_complex_ofReal,
        quadT_eq_integral hξ₀_m hξ₀_L2]
      field_simp [Complex.ofReal_ne_zero.mpr hr.ne']
    have hint2 : Integrable (fun ω ↦ ((twoPiIpDiv y (ξ₀ ω) r : ℝ) : ℂ) ^ 2 / 2) P :=
      (hξ₀_L2.const_mul (2 * Real.pi ^ 2 * ‖y‖ ^ 2 / r ^ 2)).mono'
        ((by fun_prop : Continuous fun v : E2 ↦
          ((twoPiIpDiv y v r : ℝ) : ℂ) ^ 2 / 2).aestronglyMeasurable.comp_aemeasurable hξ₀_m)
        (Eventually.of_forall fun ω ↦ by
          rw [norm_div, norm_pow, Complex.norm_real, RCLike.norm_ofNat, Real.norm_eq_abs, sq_abs]
          exact hsq_le r (ξ₀ ω))
    rw [perturbationCharFun_taylor1_eq_integral hξ₀_m hξ₀_L1 hr y, sub_eq_add_neg, ← hquad_eq,
      ← mul_add, ← integral_add (integrable_taylor1_rem hξ₀_m hξ₀_L2 hr y) hint2,
      ← integral_const_mul]; rfl
  have hI_lim : Tendsto (fun r : ℝ ↦ ∫ ω, I_r r ω ∂P) atTop (𝓝 0) := by
    rw [show (0 : ℂ) = ∫ _ω : Ω, (0 : ℂ) ∂P from (integral_zero _ _).symm]
    refine tendsto_integral_filter_of_dominated_convergence
      (fun ω ↦ 4 * Real.pi ^ 2 * ‖y‖ ^ 2 * ‖ξ₀ ω‖ ^ 2)
      (Eventually.of_forall fun r ↦ (by dsimp only [taylor2Err, taylor1Err]; fun_prop :
        Continuous fun v : E2 ↦ (r : ℂ) ^ 2 *
          taylor2Err (twoPiIpDiv y v r)).aestronglyMeasurable.comp_aemeasurable hξ₀_m)
      ((eventually_gt_atTop (0 : ℝ)).mono fun r hr ↦ Eventually.of_forall fun ω ↦ by
        dsimp [I_r]; rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr.le]
        have h2 : ‖taylor2Err (twoPiIpDiv y (ξ₀ ω) r)‖ ≤
            (4 * Real.pi ^ 2 * ‖y‖ ^ 2 / r ^ 2) * ‖ξ₀ ω‖ ^ 2 := by
          refine (norm_add_le _ _).trans ?_
          rw [norm_div, norm_pow, Complex.norm_real, RCLike.norm_ofNat, Real.norm_eq_abs, sq_abs]
          exact (add_le_add (taylor1_rem_norm_le y (ξ₀ ω) hr) (hsq_le r (ξ₀ ω))).trans_eq (by ring)
        exact (mul_le_mul_of_nonneg_left h2 (sq_nonneg r)).trans_eq (by field_simp [hr.ne']))
      (hξ₀_L2.const_mul _) (Eventually.of_forall fun ω ↦ by
        refine squeeze_zero_norm' (a := fun r : ℝ ↦ ((2 * Real.pi * |⟪y, ξ₀ ω⟫|) ^ 3 / 6) * r⁻¹)
          ((eventually_gt_atTop (0 : ℝ)).mono fun r hr ↦ ?_) (by
            have h0 := tendsto_inv_atTop_zero.const_mul ((2 * Real.pi * |⟪y, ξ₀ ω⟫|) ^ 3 / 6)
            rwa [mul_zero] at h0)
        dsimp [I_r]; rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr.le]
        refine (mul_le_mul_of_nonneg_left (norm_taylor2Err_le _) (sq_nonneg r)).trans_eq ?_
        rw [abs_div, abs_of_pos hr, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * Real.pi),
          div_pow]; field_simp [hr.ne'])
  have hadd := (hI_lim.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun r hr ↦
    (hdiff_eq hr).symm)).add (tendsto_const_nhds (x := quadT P ξ₀ y))
  rw [zero_add] at hadd; exact hadd.congr fun r ↦ sub_add_cancel _ _

end Papers.arxiv_2503_02627
