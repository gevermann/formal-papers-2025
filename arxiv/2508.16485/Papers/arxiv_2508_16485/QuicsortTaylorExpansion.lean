module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maximilian Scott, Dáire O'Kane, Andraž
   Jelinčič, James Foster, "Underdamped Langevin MCMC with third order convergence",
   arXiv:2508.16485 (v1), https://arxiv.org/abs/2508.16485. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_16485.QuicsortScheme
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# QUICSORT Stage Shifts, Integral Remainders, and Order-1–3 Taylor Expansions

This module formalizes `thm:QUICSORT_Taylor_expansion` (Appendix C) of `arXiv:2508.16485v1`
under standard Lean axioms:

* Stage shifts `quicsortL`, `quicsortLMinus`, `quicsortLPlus`, and `quicsortP` relating
  `quicsortX1` and `quicsortX2` to `(X_n, V_n)` and `(W_n, H_n, K_n)`;
* The six Taylor remainder integrals `quicsortI1`, `quicsortI2`, `quicsortI3`,
  `quicsortITilde1`, `quicsortITilde2`, `quicsortITilde3` (`eq:QUICSORT_expansion_integrals`),
  defined with minimal regularity requirements, together with FTC identities, pointwise norm
  bounds, and `AEStronglyMeasurable` preservation;
* The six QUICSORT remainders `quicsortRemX1`–`quicsortRemX3` and `quicsortRemV1`–`quicsortRemV3`,
  and both deterministic algebraic `(W, H, K)` forms and Brownian-integral forms of
  `eq:QUICSORT_position_expansion_1`–`3` and `eq:QUICSORT_momentum_expansion_1`–`3`.

## Main declarations

* `Papers.«arxiv-2508.16485».quicsortL`, `quicsortLMinus`, `quicsortLPlus`, `quicsortP`:
  stage shift vectors `L_n^{(±)}` and `P_n`.
* `Papers.«arxiv-2508.16485».quicsortI1`, `quicsortI2`, `quicsortI3`, `quicsortITilde1`,
  `quicsortITilde2`, `quicsortITilde3`: remainder integral terms
  (`eq:QUICSORT_expansion_integrals`).
* `Papers.«arxiv-2508.16485».quicsortRemX1`–`quicsortRemX3`,
  `Papers.«arxiv-2508.16485».quicsortRemV1`–`quicsortRemV3`: order-1–3 remainders.
* `Papers.«arxiv-2508.16485».quicsortXNext_taylor_one`–`quicsortVNext_taylor_three` and
  `Papers.«arxiv-2508.16485».quicsortXNext_brownian_taylor_one`–
  `quicsortVNext_brownian_taylor_three`: order-1–3 QUICSORT Taylor expansions
  (`thm:QUICSORT_Taylor_expansion`).

## Source correspondence

* `thm:QUICSORT_Taylor_expansion` (`eq:QUICSORT_position_expansion_1`–`3`,
  `eq:QUICSORT_momentum_expansion_1`–`3`, `eq:QUICSORT_position_remainder_expansion_1`–`3`,
  `eq:QUICSORT_momentum_remainder_expansion_1`–`3`, `eq:QUICSORT_expansion_integrals`,
  lines 1522–1646) in `arXiv:2508.16485v1`.

## Formalization notes

* Line 1543 (`eq:QUICSORT_momentum_expansion_3`) prints `- u^2 ∇f(X_n) ∇f(X_n)` instead of
  `+ u^2 ∇^2 f(X_n) ∇f(X_n)` (matching line 1584); `quicsortVNext_taylor_three` and
  `quicsortVNext_brownian_taylor_three` use the repaired `+ u^2 • hessian f X (gradient f X)`.
* Lines 1571 (`eq:QUICSORT_momentum_remainder_expansion_2`) and 1579
  (`eq:QUICSORT_momentum_remainder_expansion_3`) omit the subscript `n` on `h_n` (`h^2` and
  `-h + (1/2) γ h^2`), formalized with step size `h`.
* Line 1586 writes tensor shorthand `V_n^{⊗ 2} + 2 σ V_n ⊗ (H_n + 6 K_n)`, formalized as
  `thirdDeriv f X V V + (2 * σ) • thirdDeriv f X V (H + 6 • K)`.
* Line 1594 prints `\widetilde{I}^{(1)}` instead of `I^{(-)}_1`, contradicting the formula for
  `P_n` (line 1617) and the bound on line 1777; `quicsortRemV3` uses `quicsortI1 f X LMinus`.
* Line 1604 (`eq:QUICSORT_expansion_integrals`) omits the integration variable `t` inside
  `∇^2 f(X_n + t L_n^{(±)})`, repaired in `quicsortI2`.
* Line 1616 (and lines 1623, 1625) omits the `1 / h_n` factor on `φ_2(λ_±) C_n` (and
  `φ_2(1) C_n`, `φ_1(1) C_n`), contradicting `eq:QUICSORT` and lines 1674, 1677; `quicsortL`
  restores `/ h` on `(phiFn γ h 2 s / h) • quicsortC γ u W K`.
-/

public section

noncomputable section

namespace Papers.arxiv_2508_16485

open MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped RealInnerProductSpace

/-! ### Stage Shifts `L_n^{(±)}` and `P_n` -/

section StageShifts

/-- Stage shift vector `L_n(s) = φ₁(s) (V_n + σ(H_n + 6 K_n)) + (φ₂(s) / h) C_n`, restoring the
`/ h` factor omitted on line 1616 of `arXiv:2508.16485v1` to match `eq:QUICSORT`. -/
def quicsortL {d : ℕ} (s γ u h : ℝ) (V W H K : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  phiFn γ h 1 s • (V + uldSigma γ u • (H + (6 : ℝ) • K)) +
    (phiFn γ h 2 s / h) • quicsortC γ u W K

theorem quicsortL_def {d : ℕ} (s γ u h : ℝ) (V W H K : EuclideanSpace ℝ (Fin d)) :
    quicsortL s γ u h V W H K =
      phiFn γ h 1 s • (V + uldSigma γ u • (H + (6 : ℝ) • K)) +
        (phiFn γ h 2 s / h) • quicsortC γ u W K := by rw [quicsortL]

/-- First intermediate stage shift `L_n^{(-)} = L_n(λ₋)` (`L1616`). -/
def quicsortLMinus {d : ℕ} (γ u h : ℝ) (V W H K : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  quicsortL lambdaMinus γ u h V W H K

theorem quicsortLMinus_def {d : ℕ} (γ u h : ℝ) (V W H K : EuclideanSpace ℝ (Fin d)) :
    quicsortLMinus γ u h V W H K = quicsortL lambdaMinus γ u h V W H K := by rw [quicsortLMinus]

/-- Second intermediate stage shift `L_n^{(+)} = L_n(λ₊)` (`L1616`). -/
def quicsortLPlus {d : ℕ} (γ u h : ℝ) (V W H K : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  quicsortL lambdaPlus γ u h V W H K

theorem quicsortLPlus_def {d : ℕ} (γ u h : ℝ) (V W H K : EuclideanSpace ℝ (Fin d)) :
    quicsortLPlus γ u h V W H K = quicsortL lambdaPlus γ u h V W H K := by rw [quicsortLPlus]

/-- Gradient perturbation shift `P_n = -u h φ₁(1/3) ∇f(X_n^{(1)})` (`L1617`). -/
def quicsortP {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (γ u h : ℝ)
    (X V W H K : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  -(u * h * phiFn γ h 1 (1 / 3 : ℝ)) • gradient f (quicsortX1 γ u h X V W H K)

theorem quicsortP_def {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (γ u h : ℝ)
    (X V W H K : EuclideanSpace ℝ (Fin d)) :
    quicsortP f γ u h X V W H K =
      -(u * h * phiFn γ h 1 (1 / 3 : ℝ)) •
        gradient f (quicsortX1 γ u h X V W H K) := by rw [quicsortP]

/-- Stage identity `X_n^{(1)} = X_n + L_n^{(-)}` (`L1630`). -/
theorem quicsortX1_eq_add_quicsortLMinus {d : ℕ} (γ u h : ℝ)
    (X V W H K : EuclideanSpace ℝ (Fin d)) :
    quicsortX1 γ u h X V W H K = X + quicsortLMinus γ u h V W H K := by
  rw [quicsortX1_def, quicsortV1_def, quicsortLMinus_def, quicsortL_def]; module

/-- Stage identity `X_n^{(2)} = X_n + L_n^{(+)} + P_n` (`L1631`). -/
theorem quicsortX2_eq_add_quicsortLPlus_add_quicsortP {d : ℕ}
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (γ u h : ℝ) (X V W H K : EuclideanSpace ℝ (Fin d)) :
    quicsortX2 f γ u h X V W H K =
      X + quicsortLPlus γ u h V W H K + quicsortP f γ u h X V W H K := by
  rw [quicsortX2_def, quicsortV1_def, quicsortLPlus_def, quicsortL_def, quicsortP_def,
    show phiFn γ h 1 (1 / 3 : ℝ) * u * h = u * h * phiFn γ h 1 (1 / 3 : ℝ) by ring]; module

/-- `AEStronglyMeasurable` preservation for `quicsortL`. -/
theorem aestronglyMeasurable_quicsortL {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {d : ℕ}
    (s γ u h : ℝ) {V W H K : Ω → EuclideanSpace ℝ (Fin d)} (hV : AEStronglyMeasurable V P)
    (hW : AEStronglyMeasurable W P) (hH : AEStronglyMeasurable H P)
    (hK : AEStronglyMeasurable K P) :
    AEStronglyMeasurable (fun ω ↦ quicsortL s γ u h (V ω) (W ω) (H ω) (K ω)) P := by
  simp_rw [quicsortL_def, quicsortC_def]
  exact ((hV.add ((hH.add (hK.const_smul (6 : ℝ))).const_smul (uldSigma γ u))).const_smul
      (phiFn γ h 1 s)).add
    (((hW.sub (hK.const_smul (12 : ℝ))).const_smul (uldSigma γ u)).const_smul
      (phiFn γ h 2 s / h))

/-- `AEStronglyMeasurable` preservation for `quicsortLMinus`. -/
theorem aestronglyMeasurable_quicsortLMinus {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d : ℕ} (γ u h : ℝ) {V W H K : Ω → EuclideanSpace ℝ (Fin d)}
    (hV : AEStronglyMeasurable V P) (hW : AEStronglyMeasurable W P)
    (hH : AEStronglyMeasurable H P) (hK : AEStronglyMeasurable K P) :
    AEStronglyMeasurable (fun ω ↦ quicsortLMinus γ u h (V ω) (W ω) (H ω) (K ω)) P := by
  simp_rw [quicsortLMinus_def]; exact aestronglyMeasurable_quicsortL lambdaMinus γ u h hV hW hH hK

/-- `AEStronglyMeasurable` preservation for `quicsortLPlus`. -/
theorem aestronglyMeasurable_quicsortLPlus {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d : ℕ} (γ u h : ℝ) {V W H K : Ω → EuclideanSpace ℝ (Fin d)}
    (hV : AEStronglyMeasurable V P) (hW : AEStronglyMeasurable W P)
    (hH : AEStronglyMeasurable H P) (hK : AEStronglyMeasurable K P) :
    AEStronglyMeasurable (fun ω ↦ quicsortLPlus γ u h (V ω) (W ω) (H ω) (K ω)) P := by
  simp_rw [quicsortLPlus_def]; exact aestronglyMeasurable_quicsortL lambdaPlus γ u h hV hW hH hK

private lemma continuous_gradient_of_a2 {d : ℕ} {M₁ : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (ha2 : HasPotentialA2 M₁ f) : Continuous (gradient f) :=
  (LipschitzWith.of_dist_le_mul fun a b ↦ by
    simp_rw [dist_eq_norm]; rw [Real.coe_toNNReal M₁ ha2.nonneg]
    exact ha2.lipschitz a b).continuous

/-- `AEStronglyMeasurable` preservation for `quicsortP` when `gradient f` is continuous. -/
theorem aestronglyMeasurable_quicsortP_of_continuous {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hgrad : Continuous (gradient f)) (γ u h : ℝ) {X V W H K : Ω → EuclideanSpace ℝ (Fin d)}
    (hX : AEStronglyMeasurable X P) (hV : AEStronglyMeasurable V P)
    (hW : AEStronglyMeasurable W P) (hH : AEStronglyMeasurable H P)
    (hK : AEStronglyMeasurable K P) :
    AEStronglyMeasurable (fun ω ↦ quicsortP f γ u h (X ω) (V ω) (W ω) (H ω) (K ω)) P := by
  have hx1 := aestronglyMeasurable_quicsortX1 γ u h hX hV hW hH hK
  simp_rw [quicsortP_def]
  exact (hgrad.comp_aestronglyMeasurable hx1).const_smul (-(u * h * phiFn γ h 1 (1 / 3 : ℝ)))

/-- `AEStronglyMeasurable` preservation for `quicsortP` under `(A.2)`. -/
theorem aestronglyMeasurable_quicsortP {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {d : ℕ}
    {M₁ : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ} (ha2 : HasPotentialA2 M₁ f) (γ u h : ℝ)
    {X V W H K : Ω → EuclideanSpace ℝ (Fin d)} (hX : AEStronglyMeasurable X P)
    (hV : AEStronglyMeasurable V P) (hW : AEStronglyMeasurable W P)
    (hH : AEStronglyMeasurable H P) (hK : AEStronglyMeasurable K P) :
    AEStronglyMeasurable (fun ω ↦ quicsortP f γ u h (X ω) (V ω) (W ω) (H ω) (K ω)) P :=
  aestronglyMeasurable_quicsortP_of_continuous (continuous_gradient_of_a2 ha2)
    γ u h hX hV hW hH hK

end StageShifts

/-! ### Remainder Integral Definitions, FTC Identities, and Stage Expansions -/

section RemainderIntegrals

private lemma thirdDeriv_symm_local {d : ℕ} {M₃ : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (ha4 : HasPotentialA4 M₃ f) (x a b : EuclideanSpace ℝ (Fin d)) :
    thirdDeriv f x a b = thirdDeriv f x b a := by
  rw [thirdDeriv_apply, thirdDeriv_apply]
  exact second_derivative_symmetric (f := gradient f) (f' := hessian f)
    (f'' := fderiv ℝ (hessian f) x)
    (fun y ↦ by rw [hessian_def]; exact (ha4.differentiable_gradient y).hasFDerivAt)
    (ha4.differentiable_hessian x).hasFDerivAt a b

/-- First-order gradient difference remainder `I_1 = ∇f(x + L) - ∇f(x)` (`L1602`). -/
def quicsortI1 {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x L : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  gradient f (x + L) - gradient f x

theorem quicsortI1_def {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x L : EuclideanSpace ℝ (Fin d)) :
    quicsortI1 f x L = gradient f (x + L) - gradient f x := by rw [quicsortI1]

/-- First-order gradient shift remainder `Ĩ_1 = ∇f(x + L₊ + P) - ∇f(x + L₊)` (`L1607`). -/
def quicsortITilde1 {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x LPlus P : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  gradient f (x + LPlus + P) - gradient f (x + LPlus)

theorem quicsortITilde1_def {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x LPlus P : EuclideanSpace ℝ (Fin d)) :
    quicsortITilde1 f x LPlus P =
      gradient f (x + LPlus + P) - gradient f (x + LPlus) := by rw [quicsortITilde1]

theorem quicsortITilde1_eq_quicsortI1 {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x LPlus P : EuclideanSpace ℝ (Fin d)) :
    quicsortITilde1 f x LPlus P = quicsortI1 f (x + LPlus) P := by
  rw [quicsortITilde1_def, quicsortI1_def]

/-- Second-order Hessian remainder `I_2 = ∫₀¹ (∇²f(x + t L) - ∇²f(x)) L dt` (`L1604`, repaired
with the `t` factor). -/
def quicsortI2 {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x L : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  ∫ t in (0 : ℝ)..1, (hessian f (x + t • L) - hessian f x) L

theorem quicsortI2_def {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x L : EuclideanSpace ℝ (Fin d)) :
    quicsortI2 f x L = ∫ t in (0 : ℝ)..1, (hessian f (x + t • L) - hessian f x) L := by
  rw [quicsortI2]

/-- Second-order shifted Hessian remainder
`Ĩ_2 = ∫₀¹ (∇²f(x + L₊ + t P) - ∇²f(x + L₊)) P dt` (`L1609`). -/
def quicsortITilde2 {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x LPlus P : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  ∫ t in (0 : ℝ)..1, (hessian f (x + LPlus + t • P) - hessian f (x + LPlus)) P

theorem quicsortITilde2_def {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x LPlus P : EuclideanSpace ℝ (Fin d)) :
    quicsortITilde2 f x LPlus P =
      ∫ t in (0 : ℝ)..1,
        (hessian f (x + LPlus + t • P) - hessian f (x + LPlus)) P := by rw [quicsortITilde2]

theorem quicsortITilde2_eq_quicsortI2 {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x LPlus P : EuclideanSpace ℝ (Fin d)) :
    quicsortITilde2 f x LPlus P = quicsortI2 f (x + LPlus) P := by
  rw [quicsortITilde2_def, quicsortI2_def]

/-- Cross-term Hessian difference remainder `Ĩ_3 = (∇²f(x + L₊) - ∇²f(x)) P` (`L1611`). -/
def quicsortITilde3 {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x LPlus P : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  (hessian f (x + LPlus) - hessian f x) P

theorem quicsortITilde3_def {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x LPlus P : EuclideanSpace ℝ (Fin d)) :
    quicsortITilde3 f x LPlus P = (hessian f (x + LPlus) - hessian f x) P := by
  rw [quicsortITilde3]

/-- Third-order remainder `I_3 = ∫₀¹ (1 - t) (∇³f(x + t L) - ∇³f(x))(L, L) dt` (`L1605`). -/
def quicsortI3 {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x L : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  ∫ t in (0 : ℝ)..1, (1 - t) • (thirdDeriv f (x + t • L) L L - thirdDeriv f x L L)

theorem quicsortI3_def {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x L : EuclideanSpace ℝ (Fin d)) :
    quicsortI3 f x L =
      ∫ t in (0 : ℝ)..1,
        (1 - t) • (thirdDeriv f (x + t • L) L L - thirdDeriv f x L L) := by rw [quicsortI3]

private lemma hasDerivAt_line_grad {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hgrad : Differentiable ℝ (gradient f)) (x L : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ gradient f (x + s • L)) (hessian f (x + t • L) L) t := by
  have h1 : HasFDerivAt (gradient f) (hessian f (x + t • L)) (x + t • L) := by
    rw [hessian_def]; exact (hgrad (x + t • L)).hasFDerivAt
  have h2 : HasDerivAt (fun s : ℝ ↦ x + s • L) L t := by
    simpa using ((hasDerivAt_id t).smul_const L).const_add x
  exact h1.comp_hasDerivAt t h2

private lemma continuous_line_hess {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hhess : Continuous (hessian f)) (x L : EuclideanSpace ℝ (Fin d)) :
    Continuous (fun t : ℝ ↦ hessian f (x + t • L) L) :=
  (hhess.comp (continuous_const.add (continuous_id.smul continuous_const))).clm_apply
    continuous_const

private lemma continuous_line_thirdDeriv {d : ℕ} {M₃ : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (ha4 : HasPotentialA4 M₃ f) (x L v w : EuclideanSpace ℝ (Fin d)) :
    Continuous (fun t : ℝ ↦ thirdDeriv f (x + t • L) v w) :=
  (((ha4.lipschitzWith_thirdDeriv.continuous.comp
    (continuous_const.add (continuous_id.smul continuous_const))).clm_apply
    continuous_const).clm_apply continuous_const)

private lemma quicsortI1_eq_integral_core {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hgrad : Differentiable ℝ (gradient f)) (hhess : Continuous (hessian f))
    (x L : EuclideanSpace ℝ (Fin d)) :
    quicsortI1 f x L = ∫ t in (0 : ℝ)..1, hessian f (x + t • L) L := by
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ ↦ hasDerivAt_line_grad hgrad x L t)
    ((continuous_line_hess hhess x L).intervalIntegrable 0 1)
  rw [quicsortI1_def]; simpa using hftc.symm

private lemma quicsortI1_eq_hessian_add_I2_core {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hgrad : Differentiable ℝ (gradient f)) (hhess : Continuous (hessian f))
    (x L : EuclideanSpace ℝ (Fin d)) :
    quicsortI1 f x L = hessian f x L + quicsortI2 f x L := by
  have h1 : IntervalIntegrable (fun t : ℝ ↦ hessian f (x + t • L) L) volume 0 1 :=
    (continuous_line_hess hhess x L).intervalIntegrable 0 1
  have h2 : IntervalIntegrable (fun _ : ℝ ↦ hessian f x L) volume 0 1 :=
    continuous_const.intervalIntegrable 0 1
  rw [quicsortI2_def]
  have hsub : ∫ t in (0 : ℝ)..1, (hessian f (x + t • L) - hessian f x) L =
      (∫ t in (0 : ℝ)..1, hessian f (x + t • L) L) - ∫ _t in (0 : ℝ)..1, hessian f x L := by
    simp only [sub_apply]; exact intervalIntegral.integral_sub h1 h2
  rw [hsub, intervalIntegral.integral_const, sub_zero, one_smul,
    ← quicsortI1_eq_integral_core hgrad hhess x L]; abel

/-- Integral representation `I_1 = ∫₀¹ ∇²f(x + t L) L dt` (`L1601`) under `(A.3)`. -/
theorem quicsortI1_eq_integral {d : ℕ} {M₂ : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (ha3 : HasPotentialA3 M₂ f) (x L : EuclideanSpace ℝ (Fin d)) :
    quicsortI1 f x L = ∫ t in (0 : ℝ)..1, hessian f (x + t • L) L :=
  quicsortI1_eq_integral_core ha3.differentiable_gradient ha3.lipschitzWith_hessian.continuous x L

/-- Integral representation `Ĩ_1 = ∫₀¹ ∇²f(x + L₊ + t P) P dt` (`L1606`) under `(A.3)`. -/
theorem quicsortITilde1_eq_integral {d : ℕ} {M₂ : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (ha3 : HasPotentialA3 M₂ f) (x LPlus P : EuclideanSpace ℝ (Fin d)) :
    quicsortITilde1 f x LPlus P = ∫ t in (0 : ℝ)..1, hessian f (x + LPlus + t • P) P := by
  rw [quicsortITilde1_eq_quicsortI1]; exact quicsortI1_eq_integral ha3 (x + LPlus) P

/-- Decomposition `I_1 = ∇²f(x) L + I_2` under `(A.3)`. -/
theorem quicsortI1_eq_hessian_add_I2 {d : ℕ} {M₂ : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (ha3 : HasPotentialA3 M₂ f) (x L : EuclideanSpace ℝ (Fin d)) :
    quicsortI1 f x L = hessian f x L + quicsortI2 f x L :=
  quicsortI1_eq_hessian_add_I2_core ha3.differentiable_gradient
    ha3.lipschitzWith_hessian.continuous x L

/-- Decomposition `I_1 = ∇²f(x) L + I_2` under `(A.4)`. -/
theorem quicsortI1_eq_hessian_add_I2_of_a4 {d : ℕ} {M₃ : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (ha4 : HasPotentialA4 M₃ f) (x L : EuclideanSpace ℝ (Fin d)) :
    quicsortI1 f x L = hessian f x L + quicsortI2 f x L :=
  quicsortI1_eq_hessian_add_I2_core ha4.differentiable_gradient
    ha4.differentiable_hessian.continuous x L

/-- Decomposition `Ĩ_1 = ∇²f(x + L₊) P + Ĩ_2` under `(A.3)`. -/
theorem quicsortITilde1_eq_hessian_add_ITilde2 {d : ℕ} {M₂ : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (ha3 : HasPotentialA3 M₂ f)
    (x LPlus P : EuclideanSpace ℝ (Fin d)) :
    quicsortITilde1 f x LPlus P = hessian f (x + LPlus) P + quicsortITilde2 f x LPlus P := by
  rw [quicsortITilde1_eq_quicsortI1, quicsortITilde2_eq_quicsortI2]
  exact quicsortI1_eq_hessian_add_I2 ha3 (x + LPlus) P

/-- Decomposition `Ĩ_1 = ∇²f(x + L₊) P + Ĩ_2` under `(A.4)`. -/
theorem quicsortITilde1_eq_hessian_add_ITilde2_of_a4 {d : ℕ} {M₃ : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (ha4 : HasPotentialA4 M₃ f)
    (x LPlus P : EuclideanSpace ℝ (Fin d)) :
    quicsortITilde1 f x LPlus P = hessian f (x + LPlus) P + quicsortITilde2 f x LPlus P := by
  rw [quicsortITilde1_eq_quicsortI1, quicsortITilde2_eq_quicsortI2]
  exact quicsortI1_eq_hessian_add_I2_of_a4 ha4 (x + LPlus) P

private lemma hasDerivAt_line_hess_apply {d : ℕ} {M₃ : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (ha4 : HasPotentialA4 M₃ f) (x v w : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ hessian f (x + s • v) w) (thirdDeriv f (x + t • v) v w) t := by
  have h1 : HasFDerivAt (hessian f) (thirdDeriv f (x + t • v)) (x + t • v) := by
    rw [thirdDeriv_def]; exact (ha4.differentiable_hessian (x + t • v)).hasFDerivAt
  have h2 : HasDerivAt (fun s : ℝ ↦ x + s • v) v t := by
    simpa using ((hasDerivAt_id t).smul_const v).const_add x
  exact (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin d)) w).hasFDerivAt.comp_hasDerivAt
    t (h1.comp_hasDerivAt t h2)

/-- Integral representation `I_2 = ∫₀¹ (1 - t) ∇³f(x + t L)(L, L) dt` (`L1603`). -/
theorem quicsortI2_eq_integral_thirdDeriv {d : ℕ} {M₃ : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (ha4 : HasPotentialA4 M₃ f) (x L : EuclideanSpace ℝ (Fin d)) :
    quicsortI2 f x L = ∫ t in (0 : ℝ)..1, (1 - t) • thirdDeriv f (x + t • L) L L := by
  let k : ℝ → EuclideanSpace ℝ (Fin d) := fun t ↦ (hessian f (x + t • L) - hessian f x) L
  have hk_deriv : ∀ t : ℝ, HasDerivAt k (thirdDeriv f (x + t • L) L L) t := fun t ↦
    ((hasDerivAt_line_hess_apply ha4 x L L t).sub_const (hessian f x L)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s ↦ by simp [k])
  have hprod : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ ↦ (1 - s) • k s)
        ((1 - t) • thirdDeriv f (x + t • L) L L - k t) t := fun t _ ↦
    (((hasDerivAt_id' t).const_sub (1 : ℝ)).smul (hk_deriv t)).congr_deriv (by
      simp only [neg_smul, one_smul]; abel)
  have hcont_k : Continuous k :=
    (continuous_line_hess ha4.differentiable_hessian.continuous x L).sub continuous_const
  have hcont_t : Continuous (fun t : ℝ ↦ (1 - t) • thirdDeriv f (x + t • L) L L) :=
    (continuous_const.sub continuous_id).smul (continuous_line_thirdDeriv ha4 x L L L)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hprod
    ((hcont_t.sub hcont_k).intervalIntegrable 0 1)
  have hk0 : k 0 = 0 := by simp [k]
  rw [intervalIntegral.integral_sub (hcont_t.intervalIntegrable 0 1)
    (hcont_k.intervalIntegrable 0 1), sub_self, zero_smul, sub_zero, one_smul, hk0, sub_zero]
    at hftc
  have heq := sub_eq_zero.mp hftc
  dsimp only [k] at heq; rw [quicsortI2_def]; exact heq.symm

/-- Integral representation `Ĩ_2 = ∫₀¹ (1 - t) ∇³f(x + L₊ + t P)(P, P) dt` (`L1608`). -/
theorem quicsortITilde2_eq_integral_thirdDeriv {d : ℕ} {M₃ : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (ha4 : HasPotentialA4 M₃ f)
    (x LPlus P : EuclideanSpace ℝ (Fin d)) :
    quicsortITilde2 f x LPlus P =
      ∫ t in (0 : ℝ)..1, (1 - t) • thirdDeriv f (x + LPlus + t • P) P P := by
  rw [quicsortITilde2_eq_quicsortI2]; exact quicsortI2_eq_integral_thirdDeriv ha4 (x + LPlus) P

/-- Integral representation `Ĩ_3 = ∫₀¹ ∇³f(x + t L₊)(L₊, P) dt` (`L1610`). -/
theorem quicsortITilde3_eq_integral {d : ℕ} {M₃ : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (ha4 : HasPotentialA4 M₃ f) (x LPlus P : EuclideanSpace ℝ (Fin d)) :
    quicsortITilde3 f x LPlus P = ∫ t in (0 : ℝ)..1, thirdDeriv f (x + t • LPlus) LPlus P := by
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ ↦ hasDerivAt_line_hess_apply ha4 x LPlus P t)
    ((continuous_line_thirdDeriv ha4 x LPlus LPlus P).intervalIntegrable 0 1)
  rw [quicsortITilde3_def, sub_apply]; simpa using hftc.symm

/-- Third-order decomposition `I_2 = (1/2) ∇³f(x)(L, L) + I_3` under `(A.4)`. -/
theorem quicsortI2_eq_half_thirdDeriv_add_I3 {d : ℕ} {M₃ : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (ha4 : HasPotentialA4 M₃ f)
    (x L : EuclideanSpace ℝ (Fin d)) :
    quicsortI2 f x L = (1 / 2 : ℝ) • thirdDeriv f x L L + quicsortI3 f x L := by
  have h1 : Continuous (fun t : ℝ ↦ (1 - t) • thirdDeriv f (x + t • L) L L) :=
    (continuous_const.sub continuous_id).smul (continuous_line_thirdDeriv ha4 x L L L)
  have h2 : Continuous (fun t : ℝ ↦ (1 - t) • thirdDeriv f x L L) :=
    (continuous_const.sub continuous_id).smul continuous_const
  have hint : ∫ t in (0 : ℝ)..1, (1 - t) = (1 / 2 : ℝ) := by
    rw [intervalIntegral.integral_sub (f := fun _ : ℝ ↦ (1 : ℝ)) (g := fun t : ℝ ↦ t)
      (continuous_const.intervalIntegrable 0 1) (continuous_id.intervalIntegrable 0 1),
      intervalIntegral.integral_const, integral_id]
    norm_num
  have hsub : quicsortI3 f x L = quicsortI2 f x L - (1 / 2 : ℝ) • thirdDeriv f x L L := by
    rw [quicsortI3_def, quicsortI2_eq_integral_thirdDeriv ha4 x L]
    have hfn : (fun t : ℝ ↦ (1 - t) • (thirdDeriv f (x + t • L) L L - thirdDeriv f x L L)) =
        fun t ↦ (1 - t) • thirdDeriv f (x + t • L) L L - (1 - t) • thirdDeriv f x L L :=
      funext fun t ↦ smul_sub _ _ _
    rw [hfn, intervalIntegral.integral_sub
        (h1.intervalIntegrable 0 1) (h2.intervalIntegrable 0 1),
      intervalIntegral.integral_smul_const, hint]
  rw [hsub]; abel

/-! #### Stage Gradient Expansions (`L1617`, `L1636–1643`) -/

/-- Expansion `P_n = -u h φ₁(1/3) (∇f(X_n) + I_1^{(-)})` (`L1617`). -/
theorem quicsortP_eq_grad_add_I1 {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (γ u h : ℝ)
    (X V W H K : EuclideanSpace ℝ (Fin d)) :
    quicsortP f γ u h X V W H K =
      -(u * h * phiFn γ h 1 (1 / 3 : ℝ)) •
        (gradient f X + quicsortI1 f X (quicsortLMinus γ u h V W H K)) := by
  rw [quicsortP_def, quicsortX1_eq_add_quicsortLMinus, quicsortI1_def]; congr 1; abel

/-- First-order expansion of `∇f(X_n^{(1)})` (`L1636`). -/
theorem grad_quicsortX1_eq_add_I1 {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (γ u h : ℝ)
    (X V W H K : EuclideanSpace ℝ (Fin d)) :
    gradient f (quicsortX1 γ u h X V W H K) =
      gradient f X + quicsortI1 f X (quicsortLMinus γ u h V W H K) := by
  rw [quicsortX1_eq_add_quicsortLMinus, quicsortI1_def]; abel

/-- Second-order expansion of `∇f(X_n^{(1)})` (`L1637`) under `(A.3)`. -/
theorem grad_quicsortX1_eq_add_I2 {d : ℕ} {M₂ : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (ha3 : HasPotentialA3 M₂ f) (γ u h : ℝ) (X V W H K : EuclideanSpace ℝ (Fin d)) :
    gradient f (quicsortX1 γ u h X V W H K) =
      gradient f X + hessian f X (quicsortLMinus γ u h V W H K) +
        quicsortI2 f X (quicsortLMinus γ u h V W H K) := by
  rw [grad_quicsortX1_eq_add_I1, quicsortI1_eq_hessian_add_I2 ha3]; abel

/-- Third-order expansion of `∇f(X_n^{(1)})` (`L1638`) under `(A.4)`. -/
theorem grad_quicsortX1_eq_add_I3 {d : ℕ} {M₃ : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (ha4 : HasPotentialA4 M₃ f) (γ u h : ℝ) (X V W H K : EuclideanSpace ℝ (Fin d)) :
    gradient f (quicsortX1 γ u h X V W H K) =
      gradient f X + hessian f X (quicsortLMinus γ u h V W H K) +
        (1 / 2 : ℝ) • thirdDeriv f X (quicsortLMinus γ u h V W H K)
          (quicsortLMinus γ u h V W H K) +
        quicsortI3 f X (quicsortLMinus γ u h V W H K) := by
  rw [grad_quicsortX1_eq_add_I1, quicsortI1_eq_hessian_add_I2_of_a4 ha4,
    quicsortI2_eq_half_thirdDeriv_add_I3 ha4]; abel

/-- First-order expansion of `∇f(X_n^{(2)})` (`L1639`). -/
theorem grad_quicsortX2_eq_add_ITilde1 {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (γ u h : ℝ)
    (X V W H K : EuclideanSpace ℝ (Fin d)) :
    gradient f (quicsortX2 f γ u h X V W H K) =
      gradient f X + quicsortI1 f X (quicsortLPlus γ u h V W H K) +
        quicsortITilde1 f X (quicsortLPlus γ u h V W H K) (quicsortP f γ u h X V W H K) := by
  rw [quicsortX2_eq_add_quicsortLPlus_add_quicsortP, quicsortI1_def, quicsortITilde1_def]; abel

/-- Second-order expansion of `∇f(X_n^{(2)})` (`L1640`) under `(A.3)`. -/
theorem grad_quicsortX2_eq_add_I2_add_ITilde1 {d : ℕ} {M₂ : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (ha3 : HasPotentialA3 M₂ f) (γ u h : ℝ)
    (X V W H K : EuclideanSpace ℝ (Fin d)) :
    gradient f (quicsortX2 f γ u h X V W H K) =
      gradient f X + hessian f X (quicsortLPlus γ u h V W H K) +
        quicsortI2 f X (quicsortLPlus γ u h V W H K) +
        quicsortITilde1 f X (quicsortLPlus γ u h V W H K) (quicsortP f γ u h X V W H K) := by
  rw [grad_quicsortX2_eq_add_ITilde1, quicsortI1_eq_hessian_add_I2 ha3]; abel

/-- Third-order expansion of `∇f(X_n^{(2)})` (`L1641–1642`) under `(A.4)`. -/
theorem grad_quicsortX2_eq_add_I3_add_ITilde2_add_ITilde3 {d : ℕ} {M₃ : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (ha4 : HasPotentialA4 M₃ f) (γ u h : ℝ)
    (X V W H K : EuclideanSpace ℝ (Fin d)) :
    gradient f (quicsortX2 f γ u h X V W H K) =
      gradient f X + hessian f X (quicsortLPlus γ u h V W H K) +
        hessian f X (quicsortP f γ u h X V W H K) +
        (1 / 2 : ℝ) • thirdDeriv f X (quicsortLPlus γ u h V W H K)
          (quicsortLPlus γ u h V W H K) +
        quicsortI3 f X (quicsortLPlus γ u h V W H K) +
        quicsortITilde2 f X (quicsortLPlus γ u h V W H K) (quicsortP f γ u h X V W H K) +
        quicsortITilde3 f X (quicsortLPlus γ u h V W H K) (quicsortP f γ u h X V W H K) := by
  rw [grad_quicsortX2_eq_add_ITilde1, quicsortI1_eq_hessian_add_I2_of_a4 ha4,
    quicsortI2_eq_half_thirdDeriv_add_I3 ha4, quicsortITilde1_eq_hessian_add_ITilde2_of_a4 ha4,
    ← sub_add_cancel (hessian f (X + quicsortLPlus γ u h V W H K) (quicsortP f γ u h X V W H K))
      (hessian f X (quicsortP f γ u h X V W H K)), ← sub_apply, ← quicsortITilde3_def]; abel

end RemainderIntegrals

/-! ### Measurability and Pointwise Norm Bounds for Remainder Integrals -/

section RemainderIntegralProperties

/-- `AEStronglyMeasurable` for `quicsortI1` when `gradient f` is continuous. -/
theorem aestronglyMeasurable_quicsortI1_of_continuous {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hgrad : Continuous (gradient f)) {x L : Ω → EuclideanSpace ℝ (Fin d)}
    (hx : AEStronglyMeasurable x P) (hL : AEStronglyMeasurable L P) :
    AEStronglyMeasurable (fun ω ↦ quicsortI1 f (x ω) (L ω)) P := by
  simp_rw [quicsortI1_def]
  exact (hgrad.comp_aestronglyMeasurable (hx.add hL)).sub (hgrad.comp_aestronglyMeasurable hx)

/-- `AEStronglyMeasurable` for `quicsortITilde1` when `gradient f` is continuous. -/
theorem aestronglyMeasurable_quicsortITilde1_of_continuous {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hgrad : Continuous (gradient f)) {x LPlus Q : Ω → EuclideanSpace ℝ (Fin d)}
    (hx : AEStronglyMeasurable x P) (hL : AEStronglyMeasurable LPlus P)
    (hQ : AEStronglyMeasurable Q P) :
    AEStronglyMeasurable (fun ω ↦ quicsortITilde1 f (x ω) (LPlus ω) (Q ω)) P := by
  simp_rw [quicsortITilde1_eq_quicsortI1]
  exact aestronglyMeasurable_quicsortI1_of_continuous hgrad (hx.add hL) hQ

private lemma aestronglyMeasurable_hessian_apply {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ} (hhess : Continuous (hessian f))
    {x v : Ω → EuclideanSpace ℝ (Fin d)} (hx : AEStronglyMeasurable x P)
    (hv : AEStronglyMeasurable v P) :
    AEStronglyMeasurable (fun ω ↦ hessian f (x ω) (v ω)) P :=
  ((hhess.comp continuous_fst).clm_apply continuous_snd).comp_aestronglyMeasurable (hx.prodMk hv)

private lemma aestronglyMeasurable_thirdDeriv_apply {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {d : ℕ} {M₃ : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (ha4 : HasPotentialA4 M₃ f) {x v w : Ω → EuclideanSpace ℝ (Fin d)}
    (hx : AEStronglyMeasurable x P) (hv : AEStronglyMeasurable v P)
    (hw : AEStronglyMeasurable w P) :
    AEStronglyMeasurable (fun ω ↦ thirdDeriv f (x ω) (v ω) (w ω)) P :=
  ((((ha4.lipschitzWith_thirdDeriv.continuous.comp continuous_fst).clm_apply
    (continuous_fst.comp continuous_snd)).clm_apply
    (continuous_snd.comp continuous_snd)).comp_aestronglyMeasurable (hx.prodMk (hv.prodMk hw)))

private lemma aestronglyMeasurable_quicsortI2_core {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ} (hgrad : Differentiable ℝ (gradient f))
    (hhess : Continuous (hessian f)) {x L : Ω → EuclideanSpace ℝ (Fin d)}
    (hx : AEStronglyMeasurable x P) (hL : AEStronglyMeasurable L P) :
    AEStronglyMeasurable (fun ω ↦ quicsortI2 f (x ω) (L ω)) P := by
  have heq : (fun ω ↦ quicsortI2 f (x ω) (L ω)) =
      fun ω ↦ quicsortI1 f (x ω) (L ω) - hessian f (x ω) (L ω) :=
    funext fun ω ↦
      eq_sub_of_add_eq' (quicsortI1_eq_hessian_add_I2_core hgrad hhess (x ω) (L ω)).symm
  rw [heq]
  exact (aestronglyMeasurable_quicsortI1_of_continuous hgrad.continuous hx hL).sub
    (aestronglyMeasurable_hessian_apply hhess hx hL)

/-- `AEStronglyMeasurable` for `quicsortI2` under `(A.3)` (via `I_1 - ∇²f x L`). -/
theorem aestronglyMeasurable_quicsortI2 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {d : ℕ}
    {M₂ : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ} (ha3 : HasPotentialA3 M₂ f)
    {x L : Ω → EuclideanSpace ℝ (Fin d)} (hx : AEStronglyMeasurable x P)
    (hL : AEStronglyMeasurable L P) :
    AEStronglyMeasurable (fun ω ↦ quicsortI2 f (x ω) (L ω)) P :=
  aestronglyMeasurable_quicsortI2_core ha3.differentiable_gradient
    ha3.lipschitzWith_hessian.continuous hx hL

/-- `AEStronglyMeasurable` for `quicsortI2` under `(A.4)`. -/
theorem aestronglyMeasurable_quicsortI2_of_a4 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d : ℕ} {M₃ : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ} (ha4 : HasPotentialA4 M₃ f)
    {x L : Ω → EuclideanSpace ℝ (Fin d)} (hx : AEStronglyMeasurable x P)
    (hL : AEStronglyMeasurable L P) :
    AEStronglyMeasurable (fun ω ↦ quicsortI2 f (x ω) (L ω)) P :=
  aestronglyMeasurable_quicsortI2_core ha4.differentiable_gradient
    ha4.differentiable_hessian.continuous hx hL

/-- `AEStronglyMeasurable` for `quicsortITilde2` under `(A.3)`. -/
theorem aestronglyMeasurable_quicsortITilde2 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d : ℕ} {M₂ : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ} (ha3 : HasPotentialA3 M₂ f)
    {x LPlus Q : Ω → EuclideanSpace ℝ (Fin d)} (hx : AEStronglyMeasurable x P)
    (hL : AEStronglyMeasurable LPlus P) (hQ : AEStronglyMeasurable Q P) :
    AEStronglyMeasurable (fun ω ↦ quicsortITilde2 f (x ω) (LPlus ω) (Q ω)) P := by
  simp_rw [quicsortITilde2_eq_quicsortI2]
  exact aestronglyMeasurable_quicsortI2 ha3 (hx.add hL) hQ

/-- `AEStronglyMeasurable` for `quicsortITilde2` under `(A.4)`. -/
theorem aestronglyMeasurable_quicsortITilde2_of_a4 {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {d : ℕ} {M₃ : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (ha4 : HasPotentialA4 M₃ f) {x LPlus Q : Ω → EuclideanSpace ℝ (Fin d)}
    (hx : AEStronglyMeasurable x P) (hL : AEStronglyMeasurable LPlus P)
    (hQ : AEStronglyMeasurable Q P) :
    AEStronglyMeasurable (fun ω ↦ quicsortITilde2 f (x ω) (LPlus ω) (Q ω)) P := by
  simp_rw [quicsortITilde2_eq_quicsortI2]
  exact aestronglyMeasurable_quicsortI2_of_a4 ha4 (hx.add hL) hQ

private lemma aestronglyMeasurable_quicsortITilde3_core {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ} (hhess : Continuous (hessian f))
    {x LPlus Q : Ω → EuclideanSpace ℝ (Fin d)} (hx : AEStronglyMeasurable x P)
    (hL : AEStronglyMeasurable LPlus P) (hQ : AEStronglyMeasurable Q P) :
    AEStronglyMeasurable (fun ω ↦ quicsortITilde3 f (x ω) (LPlus ω) (Q ω)) P := by
  have heq : (fun ω ↦ quicsortITilde3 f (x ω) (LPlus ω) (Q ω)) =
      fun ω ↦ hessian f (x ω + LPlus ω) (Q ω) - hessian f (x ω) (Q ω) :=
    funext fun ω ↦ by rw [quicsortITilde3_def, sub_apply]
  rw [heq]
  exact (aestronglyMeasurable_hessian_apply hhess (hx.add hL) hQ).sub
    (aestronglyMeasurable_hessian_apply hhess hx hQ)

/-- `AEStronglyMeasurable` for `quicsortITilde3` under `(A.3)`. -/
theorem aestronglyMeasurable_quicsortITilde3 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d : ℕ} {M₂ : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ} (ha3 : HasPotentialA3 M₂ f)
    {x LPlus Q : Ω → EuclideanSpace ℝ (Fin d)} (hx : AEStronglyMeasurable x P)
    (hL : AEStronglyMeasurable LPlus P) (hQ : AEStronglyMeasurable Q P) :
    AEStronglyMeasurable (fun ω ↦ quicsortITilde3 f (x ω) (LPlus ω) (Q ω)) P :=
  aestronglyMeasurable_quicsortITilde3_core ha3.lipschitzWith_hessian.continuous hx hL hQ

/-- `AEStronglyMeasurable` for `quicsortITilde3` under `(A.4)`. -/
theorem aestronglyMeasurable_quicsortITilde3_of_a4 {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {d : ℕ} {M₃ : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (ha4 : HasPotentialA4 M₃ f) {x LPlus Q : Ω → EuclideanSpace ℝ (Fin d)}
    (hx : AEStronglyMeasurable x P) (hL : AEStronglyMeasurable LPlus P)
    (hQ : AEStronglyMeasurable Q P) :
    AEStronglyMeasurable (fun ω ↦ quicsortITilde3 f (x ω) (LPlus ω) (Q ω)) P :=
  aestronglyMeasurable_quicsortITilde3_core ha4.differentiable_hessian.continuous hx hL hQ

/-- `AEStronglyMeasurable` for `quicsortI3` under `(A.4)` (via `I_2 - (1/2) ∇³f(x)(L, L)`). -/
theorem aestronglyMeasurable_quicsortI3 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {d : ℕ}
    {M₃ : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ} (ha4 : HasPotentialA4 M₃ f)
    {x L : Ω → EuclideanSpace ℝ (Fin d)} (hx : AEStronglyMeasurable x P)
    (hL : AEStronglyMeasurable L P) :
    AEStronglyMeasurable (fun ω ↦ quicsortI3 f (x ω) (L ω)) P := by
  have heq : (fun ω ↦ quicsortI3 f (x ω) (L ω)) =
      fun ω ↦ quicsortI2 f (x ω) (L ω) - (1 / 2 : ℝ) • thirdDeriv f (x ω) (L ω) (L ω) :=
    funext fun ω ↦ eq_sub_of_add_eq' (quicsortI2_eq_half_thirdDeriv_add_I3 ha4 (x ω) (L ω)).symm
  rw [heq]
  exact (aestronglyMeasurable_quicsortI2_of_a4 ha4 hx hL).sub
    ((aestronglyMeasurable_thirdDeriv_apply ha4 hx hL hL).const_smul (1 / 2 : ℝ))

/-- Pointwise bound `‖I_1(x, L)‖ ≤ M₁ * ‖L‖` under `(A.2)`. -/
theorem norm_quicsortI1_le {d : ℕ} {M₁ : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (ha2 : HasPotentialA2 M₁ f) (x L : EuclideanSpace ℝ (Fin d)) :
    ‖quicsortI1 f x L‖ ≤ M₁ * ‖L‖ := by
  rw [quicsortI1_def]; simpa using ha2.lipschitz (x + L) x

/-- Pointwise bound `‖Ĩ_1(x, L₊, P)‖ ≤ M₁ * ‖P‖` under `(A.2)`. -/
theorem norm_quicsortITilde1_le {d : ℕ} {M₁ : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (ha2 : HasPotentialA2 M₁ f) (x LPlus Q : EuclideanSpace ℝ (Fin d)) :
    ‖quicsortITilde1 f x LPlus Q‖ ≤ M₁ * ‖Q‖ := by
  rw [quicsortITilde1_eq_quicsortI1]; exact norm_quicsortI1_le ha2 (x + LPlus) Q

/-- Pointwise bound `‖I_2(x, L)‖ ≤ (1 / 2) * M₂ * ‖L‖ ^ 2` under `(A.3)`. -/
theorem norm_quicsortI2_le {d : ℕ} {M₂ : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (ha3 : HasPotentialA3 M₂ f) (x L : EuclideanSpace ℝ (Fin d)) :
    ‖quicsortI2 f x L‖ ≤ (1 / 2 : ℝ) * M₂ * ‖L‖ ^ 2 := by
  rw [quicsortI2_def]
  have hnorm := intervalIntegral.norm_integral_le_integral_norm
    (f := fun t ↦ (hessian f (x + t • L) - hessian f x) L) (μ := volume) zero_le_one
  have hmono : ∫ t in (0 : ℝ)..1, ‖(hessian f (x + t • L) - hessian f x) L‖ ≤
      ∫ t in (0 : ℝ)..1, (t * (M₂ * ‖L‖ ^ 2)) := by
    refine intervalIntegral.integral_mono_on zero_le_one
      (((continuous_line_hess ha3.lipschitzWith_hessian.continuous x L).sub
        continuous_const).norm.intervalIntegrable 0 1)
      ((continuous_id.mul continuous_const).intervalIntegrable 0 1) fun t ht ↦ ?_
    rw [sub_apply]
    refine (ha3.lipschitz (x + t • L) x L).trans_eq ?_
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1]; ring
  exact hnorm.trans
    (hmono.trans_eq (by rw [intervalIntegral.integral_mul_const, integral_id]; ring))

/-- Pointwise bound `‖Ĩ_2(x, L₊, P)‖ ≤ (1 / 2) * M₂ * ‖P‖ ^ 2` under `(A.3)`. -/
theorem norm_quicsortITilde2_le {d : ℕ} {M₂ : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (ha3 : HasPotentialA3 M₂ f) (x LPlus Q : EuclideanSpace ℝ (Fin d)) :
    ‖quicsortITilde2 f x LPlus Q‖ ≤ (1 / 2 : ℝ) * M₂ * ‖Q‖ ^ 2 := by
  rw [quicsortITilde2_eq_quicsortI2]; exact norm_quicsortI2_le ha3 (x + LPlus) Q

/-- Pointwise bound `‖Ĩ_3(x, L₊, P)‖ ≤ M₂ * ‖L₊‖ * ‖P‖` under `(A.3)`. -/
theorem norm_quicsortITilde3_le {d : ℕ} {M₂ : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (ha3 : HasPotentialA3 M₂ f) (x LPlus Q : EuclideanSpace ℝ (Fin d)) :
    ‖quicsortITilde3 f x LPlus Q‖ ≤ M₂ * ‖LPlus‖ * ‖Q‖ := by
  rw [quicsortITilde3_def, sub_apply]
  simpa only [add_sub_cancel_left] using ha3.lipschitz (x + LPlus) x Q

/-- Pointwise bound `‖I_3(x, L)‖ ≤ (1 / 6) * M₃ * ‖L‖ ^ 3` under `(A.4)`. -/
theorem norm_quicsortI3_le {d : ℕ} {M₃ : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (ha4 : HasPotentialA4 M₃ f) (x L : EuclideanSpace ℝ (Fin d)) :
    ‖quicsortI3 f x L‖ ≤ (1 / 6 : ℝ) * M₃ * ‖L‖ ^ 3 := by
  rw [quicsortI3_def]
  have hnorm := intervalIntegral.norm_integral_le_integral_norm
    (f := fun t ↦ (1 - t) • (thirdDeriv f (x + t • L) L L - thirdDeriv f x L L))
    (μ := volume) zero_le_one
  have hmono :
      ∫ t in (0 : ℝ)..1, ‖(1 - t) • (thirdDeriv f (x + t • L) L L - thirdDeriv f x L L)‖ ≤
      ∫ t in (0 : ℝ)..1, ((1 - t) * t) * (M₃ * ‖L‖ ^ 3) := by
    refine intervalIntegral.integral_mono_on zero_le_one
      (((continuous_const.sub continuous_id).smul
        ((continuous_line_thirdDeriv ha4 x L L L).sub continuous_const)).norm.intervalIntegrable
        0 1)
      (((continuous_const.sub continuous_id).mul continuous_id).mul
        continuous_const |>.intervalIntegrable 0 1) fun t ht ↦ ?_
    rw [norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr ht.2)]
    have hlip := ha4.lipschitz (x + t • L) x L L
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1] at hlip
    calc (1 - t) * ‖thirdDeriv f (x + t • L) L L - thirdDeriv f x L L‖
        ≤ (1 - t) * (M₃ * (t * ‖L‖) * ‖L‖ * ‖L‖) :=
          mul_le_mul_of_nonneg_left hlip (sub_nonneg.mpr ht.2)
      _ = ((1 - t) * t) * (M₃ * ‖L‖ ^ 3) := by ring
  have hint : ∫ t in (0 : ℝ)..1, ((1 - t) * t) * (M₃ * ‖L‖ ^ 3) =
      (1 / 6 : ℝ) * M₃ * ‖L‖ ^ 3 := by
    have hfn : (fun t : ℝ ↦ (1 - t) * t) = fun t ↦ t - t ^ 2 := funext fun t ↦ by ring
    rw [intervalIntegral.integral_mul_const, hfn,
      intervalIntegral.integral_sub (f := fun t : ℝ ↦ t) (g := fun t : ℝ ↦ t ^ 2)
        (continuous_id.intervalIntegrable 0 1) ((continuous_pow 2).intervalIntegrable 0 1),
      integral_id, integral_pow]
    norm_num; ring
  exact hnorm.trans (hmono.trans_eq hint)

end RemainderIntegralProperties

/-! ### QUICSORT Remainder Definitions (`L1551–1595`) and Measurability -/

section QuicsortRemainders

/-- First-order position remainder `R_X^{(1)}` (`eq:QUICSORT_position_remainder_expansion_1`). -/
def quicsortRemX1 {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (γ u h : ℝ)
    (X V W H K : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  (phiFn γ h 1 1 - h) • (V + uldSigma γ u • (H + (6 : ℝ) • K)) +
    (phiFn γ h 2 1 / h - (1 / 2 : ℝ) * h) • (uldSigma γ u • (W - (12 : ℝ) • K)) -
    ((1 / 2 : ℝ) * u * h * (phiFn γ h 1 lambdaPlus + phiFn γ h 1 lambdaMinus)) • gradient f X -
    ((1 / 2 : ℝ) * u * h) •
      (phiFn γ h 1 lambdaPlus • quicsortI1 f X (quicsortLMinus γ u h V W H K) +
        phiFn γ h 1 lambdaMinus • quicsortI1 f X (quicsortLPlus γ u h V W H K) +
        phiFn γ h 1 lambdaMinus • quicsortITilde1 f X (quicsortLPlus γ u h V W H K)
          (quicsortP f γ u h X V W H K))

theorem quicsortRemX1_def {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (γ u h : ℝ)
    (X V W H K : EuclideanSpace ℝ (Fin d)) :
    quicsortRemX1 f γ u h X V W H K =
      (phiFn γ h 1 1 - h) • (V + uldSigma γ u • (H + (6 : ℝ) • K)) +
        (phiFn γ h 2 1 / h - (1 / 2 : ℝ) * h) • (uldSigma γ u • (W - (12 : ℝ) • K)) -
        ((1 / 2 : ℝ) * u * h * (phiFn γ h 1 lambdaPlus + phiFn γ h 1 lambdaMinus)) •
          gradient f X - ((1 / 2 : ℝ) * u * h) • (phiFn γ h 1 lambdaPlus •
            quicsortI1 f X (quicsortLMinus γ u h V W H K) +
          phiFn γ h 1 lambdaMinus • quicsortI1 f X (quicsortLPlus γ u h V W H K) +
          phiFn γ h 1 lambdaMinus • quicsortITilde1 f X (quicsortLPlus γ u h V W H K)
            (quicsortP f γ u h X V W H K)) := by rw [quicsortRemX1]

/-- Second-order position remainder `R_X^{(2)}` (`eq:QUICSORT_position_remainder_expansion_2`). -/
def quicsortRemX2 {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (γ u h : ℝ)
    (X V W H K : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  (phiFn γ h 1 1 - (h - (1 / 2 : ℝ) * γ * h ^ 2)) • (V + uldSigma γ u • (H + (6 : ℝ) • K)) +
    (phiFn γ h 2 1 / h - ((1 / 2 : ℝ) * h - (1 / 6 : ℝ) * γ * h ^ 2)) •
      (uldSigma γ u • (W - (12 : ℝ) • K)) +
    (-(1 / 2 : ℝ) * h * (phiFn γ h 1 lambdaPlus + phiFn γ h 1 lambdaMinus) -
      (-(1 / 2 : ℝ) * h ^ 2)) • (u • gradient f X) -
    ((1 / 2 : ℝ) * u * h) •
      (phiFn γ h 1 lambdaPlus • quicsortI1 f X (quicsortLMinus γ u h V W H K) +
        phiFn γ h 1 lambdaMinus • quicsortI1 f X (quicsortLPlus γ u h V W H K) +
        phiFn γ h 1 lambdaMinus • quicsortITilde1 f X (quicsortLPlus γ u h V W H K)
          (quicsortP f γ u h X V W H K))

theorem quicsortRemX2_def {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (γ u h : ℝ)
    (X V W H K : EuclideanSpace ℝ (Fin d)) :
    quicsortRemX2 f γ u h X V W H K =
      (phiFn γ h 1 1 - (h - (1 / 2 : ℝ) * γ * h ^ 2)) • (V + uldSigma γ u • (H + (6 : ℝ) • K)) +
        (phiFn γ h 2 1 / h - ((1 / 2 : ℝ) * h - (1 / 6 : ℝ) * γ * h ^ 2)) •
          (uldSigma γ u • (W - (12 : ℝ) • K)) +
        (-(1 / 2 : ℝ) * h * (phiFn γ h 1 lambdaPlus + phiFn γ h 1 lambdaMinus) -
          (-(1 / 2 : ℝ) * h ^ 2)) • (u • gradient f X) -
        ((1 / 2 : ℝ) * u * h) • (phiFn γ h 1 lambdaPlus •
            quicsortI1 f X (quicsortLMinus γ u h V W H K) +
          phiFn γ h 1 lambdaMinus • quicsortI1 f X (quicsortLPlus γ u h V W H K) +
          phiFn γ h 1 lambdaMinus • quicsortITilde1 f X (quicsortLPlus γ u h V W H K)
            (quicsortP f γ u h X V W H K)) := by rw [quicsortRemX2]

/-- Third-order position remainder `R_X^{(3)}` (`eq:QUICSORT_position_remainder_expansion_3`). -/
def quicsortRemX3 {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (γ u h : ℝ)
    (X V W H K : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  (phiFn γ h 1 1 - (h - (1 / 2 : ℝ) * γ * h ^ 2 + (1 / 6 : ℝ) * γ ^ 2 * h ^ 3)) •
      (V + uldSigma γ u • (H + (6 : ℝ) • K)) +
    (phiFn γ h 2 1 / h - ((1 / 2 : ℝ) * h - (1 / 6 : ℝ) * γ * h ^ 2 +
      (1 / 24 : ℝ) * γ ^ 2 * h ^ 3)) • (uldSigma γ u • (W - (12 : ℝ) • K)) +
    (-(1 / 2 : ℝ) * h * (phiFn γ h 1 lambdaPlus + phiFn γ h 1 lambdaMinus) -
      (-(1 / 2 : ℝ) * h ^ 2 + (1 / 6 : ℝ) * γ * h ^ 3)) • (u • gradient f X) +
    (-h * phiFn γ h 1 lambdaPlus * phiFn γ h 1 lambdaMinus - (-(1 / 6 : ℝ) * h ^ 3)) •
      (u • hessian f X (V + uldSigma γ u • (H + (6 : ℝ) • K))) +
    (-(1 / 2 : ℝ) * (phiFn γ h 1 lambdaPlus * phiFn γ h 2 lambdaMinus +
        phiFn γ h 1 lambdaMinus * phiFn γ h 2 lambdaPlus) - (-(1 / 24 : ℝ) * h ^ 3)) •
      ((uldSigma γ u * u) • hessian f X (W - (12 : ℝ) • K)) -
    ((1 / 2 : ℝ) * u * h) •
      (phiFn γ h 1 lambdaPlus • quicsortI2 f X (quicsortLMinus γ u h V W H K) +
        phiFn γ h 1 lambdaMinus • quicsortI2 f X (quicsortLPlus γ u h V W H K) +
        phiFn γ h 1 lambdaMinus • quicsortITilde1 f X (quicsortLPlus γ u h V W H K)
          (quicsortP f γ u h X V W H K))

theorem quicsortRemX3_def {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (γ u h : ℝ)
    (X V W H K : EuclideanSpace ℝ (Fin d)) :
    quicsortRemX3 f γ u h X V W H K =
      (phiFn γ h 1 1 - (h - (1 / 2 : ℝ) * γ * h ^ 2 + (1 / 6 : ℝ) * γ ^ 2 * h ^ 3)) •
          (V + uldSigma γ u • (H + (6 : ℝ) • K)) +
        (phiFn γ h 2 1 / h - ((1 / 2 : ℝ) * h - (1 / 6 : ℝ) * γ * h ^ 2 +
          (1 / 24 : ℝ) * γ ^ 2 * h ^ 3)) • (uldSigma γ u • (W - (12 : ℝ) • K)) +
        (-(1 / 2 : ℝ) * h * (phiFn γ h 1 lambdaPlus + phiFn γ h 1 lambdaMinus) -
          (-(1 / 2 : ℝ) * h ^ 2 + (1 / 6 : ℝ) * γ * h ^ 3)) • (u • gradient f X) +
        (-h * phiFn γ h 1 lambdaPlus * phiFn γ h 1 lambdaMinus - (-(1 / 6 : ℝ) * h ^ 3)) •
          (u • hessian f X (V + uldSigma γ u • (H + (6 : ℝ) • K))) +
        (-(1 / 2 : ℝ) * (phiFn γ h 1 lambdaPlus * phiFn γ h 2 lambdaMinus +
            phiFn γ h 1 lambdaMinus * phiFn γ h 2 lambdaPlus) - (-(1 / 24 : ℝ) * h ^ 3)) •
          ((uldSigma γ u * u) • hessian f X (W - (12 : ℝ) • K)) -
        ((1 / 2 : ℝ) * u * h) • (phiFn γ h 1 lambdaPlus •
            quicsortI2 f X (quicsortLMinus γ u h V W H K) +
          phiFn γ h 1 lambdaMinus • quicsortI2 f X (quicsortLPlus γ u h V W H K) +
          phiFn γ h 1 lambdaMinus • quicsortITilde1 f X (quicsortLPlus γ u h V W H K)
            (quicsortP f γ u h X V W H K)) := by rw [quicsortRemX3]

/-- First-order momentum remainder `R_V^{(1)}` (`eq:QUICSORT_momentum_remainder_expansion_1`). -/
def quicsortRemV1 {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (γ u h : ℝ)
    (X V W H K : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  (phiFn γ h 0 1 - (1 - γ * h)) • (V + uldSigma γ u • (H + (6 : ℝ) • K)) +
    (phiFn γ h 1 1 / h - (1 - (1 / 2 : ℝ) * γ * h)) • (uldSigma γ u • (W - (12 : ℝ) • K)) +
    (-(1 / 2 : ℝ) * h * (phiFn γ h 0 lambdaPlus + phiFn γ h 0 lambdaMinus) - (-h)) •
      (u • gradient f X) -
    ((1 / 2 : ℝ) * u * h) •
      (phiFn γ h 0 lambdaPlus • quicsortI1 f X (quicsortLMinus γ u h V W H K) +
        phiFn γ h 0 lambdaMinus • quicsortI1 f X (quicsortLPlus γ u h V W H K) +
        phiFn γ h 0 lambdaMinus • quicsortITilde1 f X (quicsortLPlus γ u h V W H K)
          (quicsortP f γ u h X V W H K))

theorem quicsortRemV1_def {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (γ u h : ℝ)
    (X V W H K : EuclideanSpace ℝ (Fin d)) :
    quicsortRemV1 f γ u h X V W H K =
      (phiFn γ h 0 1 - (1 - γ * h)) • (V + uldSigma γ u • (H + (6 : ℝ) • K)) +
        (phiFn γ h 1 1 / h - (1 - (1 / 2 : ℝ) * γ * h)) • (uldSigma γ u • (W - (12 : ℝ) • K)) +
        (-(1 / 2 : ℝ) * h * (phiFn γ h 0 lambdaPlus + phiFn γ h 0 lambdaMinus) - (-h)) •
          (u • gradient f X) - ((1 / 2 : ℝ) * u * h) • (phiFn γ h 0 lambdaPlus •
            quicsortI1 f X (quicsortLMinus γ u h V W H K) +
          phiFn γ h 0 lambdaMinus • quicsortI1 f X (quicsortLPlus γ u h V W H K) +
          phiFn γ h 0 lambdaMinus • quicsortITilde1 f X (quicsortLPlus γ u h V W H K)
            (quicsortP f γ u h X V W H K)) := by rw [quicsortRemV1]

/-- Second-order momentum remainder `R_V^{(2)}` (`eq:QUICSORT_momentum_remainder_expansion_2`,
using step size `h` on line 1571). -/
def quicsortRemV2 {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (γ u h : ℝ)
    (X V W H K : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  (phiFn γ h 0 1 - (1 - γ * h + (1 / 2 : ℝ) * γ ^ 2 * h ^ 2)) •
      (V + uldSigma γ u • (H + (6 : ℝ) • K)) +
    (phiFn γ h 1 1 / h - (1 - (1 / 2 : ℝ) * γ * h + (1 / 6 : ℝ) * γ ^ 2 * h ^ 2)) •
      (uldSigma γ u • (W - (12 : ℝ) • K)) +
    (-(1 / 2 : ℝ) * h * (phiFn γ h 0 lambdaPlus + phiFn γ h 0 lambdaMinus) -
      (-h + (1 / 2 : ℝ) * γ * h ^ 2)) • (u • gradient f X) +
    (-(1 / 2 : ℝ) * h * (phiFn γ h 0 lambdaPlus * phiFn γ h 1 lambdaMinus +
        phiFn γ h 0 lambdaMinus * phiFn γ h 1 lambdaPlus) - (-(1 / 2 : ℝ) * h ^ 2)) •
      (u • hessian f X (V + uldSigma γ u • (H + (6 : ℝ) • K))) +
    (-(1 / 2 : ℝ) * (phiFn γ h 0 lambdaPlus * phiFn γ h 2 lambdaMinus +
        phiFn γ h 0 lambdaMinus * phiFn γ h 2 lambdaPlus) - (-(1 / 6 : ℝ) * h ^ 2)) •
      ((uldSigma γ u * u) • hessian f X (W - (12 : ℝ) • K)) -
    ((1 / 2 : ℝ) * u * h) •
      (phiFn γ h 0 lambdaPlus • quicsortI2 f X (quicsortLMinus γ u h V W H K) +
        phiFn γ h 0 lambdaMinus • quicsortI2 f X (quicsortLPlus γ u h V W H K) +
        phiFn γ h 0 lambdaMinus • quicsortITilde1 f X (quicsortLPlus γ u h V W H K)
          (quicsortP f γ u h X V W H K))

theorem quicsortRemV2_def {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (γ u h : ℝ)
    (X V W H K : EuclideanSpace ℝ (Fin d)) :
    quicsortRemV2 f γ u h X V W H K =
      (phiFn γ h 0 1 - (1 - γ * h + (1 / 2 : ℝ) * γ ^ 2 * h ^ 2)) •
          (V + uldSigma γ u • (H + (6 : ℝ) • K)) +
        (phiFn γ h 1 1 / h - (1 - (1 / 2 : ℝ) * γ * h + (1 / 6 : ℝ) * γ ^ 2 * h ^ 2)) •
          (uldSigma γ u • (W - (12 : ℝ) • K)) +
        (-(1 / 2 : ℝ) * h * (phiFn γ h 0 lambdaPlus + phiFn γ h 0 lambdaMinus) -
          (-h + (1 / 2 : ℝ) * γ * h ^ 2)) • (u • gradient f X) +
        (-(1 / 2 : ℝ) * h * (phiFn γ h 0 lambdaPlus * phiFn γ h 1 lambdaMinus +
            phiFn γ h 0 lambdaMinus * phiFn γ h 1 lambdaPlus) - (-(1 / 2 : ℝ) * h ^ 2)) •
          (u • hessian f X (V + uldSigma γ u • (H + (6 : ℝ) • K))) +
        (-(1 / 2 : ℝ) * (phiFn γ h 0 lambdaPlus * phiFn γ h 2 lambdaMinus +
            phiFn γ h 0 lambdaMinus * phiFn γ h 2 lambdaPlus) - (-(1 / 6 : ℝ) * h ^ 2)) •
          ((uldSigma γ u * u) • hessian f X (W - (12 : ℝ) • K)) -
        ((1 / 2 : ℝ) * u * h) • (phiFn γ h 0 lambdaPlus •
            quicsortI2 f X (quicsortLMinus γ u h V W H K) +
          phiFn γ h 0 lambdaMinus • quicsortI2 f X (quicsortLPlus γ u h V W H K) +
          phiFn γ h 0 lambdaMinus • quicsortITilde1 f X (quicsortLPlus γ u h V W H K)
            (quicsortP f γ u h X V W H K)) := by rw [quicsortRemV2]

/-- Third-order momentum remainder `R_V^{(3)}` (`eq:QUICSORT_momentum_remainder_expansion_3`,
with repaired `h`, `thirdDeriv f X V V + (2 * σ) • thirdDeriv f X V (H + 6 • K)` on line 1586,
and `quicsortI1 f X LMinus` on line 1594). -/
def quicsortRemV3 {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (γ u h : ℝ)
    (X V W H K : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  (phiFn γ h 0 1 - (1 - γ * h + (1 / 2 : ℝ) * γ ^ 2 * h ^ 2 - (1 / 6 : ℝ) * γ ^ 3 * h ^ 3)) •
      (V + uldSigma γ u • (H + (6 : ℝ) • K)) +
    (phiFn γ h 1 1 / h - (1 - (1 / 2 : ℝ) * γ * h + (1 / 6 : ℝ) * γ ^ 2 * h ^ 2 -
      (1 / 24 : ℝ) * γ ^ 3 * h ^ 3)) • (uldSigma γ u • (W - (12 : ℝ) • K)) +
    (-(1 / 2 : ℝ) * h * (phiFn γ h 0 lambdaPlus + phiFn γ h 0 lambdaMinus) -
      (-h + (1 / 2 : ℝ) * γ * h ^ 2 - (1 / 6 : ℝ) * γ ^ 2 * h ^ 3)) • (u • gradient f X) +
    (-(1 / 2 : ℝ) * h * (phiFn γ h 0 lambdaPlus * phiFn γ h 1 lambdaMinus +
        phiFn γ h 0 lambdaMinus * phiFn γ h 1 lambdaPlus) -
      (-(1 / 2 : ℝ) * h ^ 2 + (1 / 3 : ℝ) * γ * h ^ 3)) •
      (u • hessian f X (V + uldSigma γ u • (H + (6 : ℝ) • K))) +
    (-(1 / 2 : ℝ) * (phiFn γ h 0 lambdaPlus * phiFn γ h 2 lambdaMinus +
        phiFn γ h 0 lambdaMinus * phiFn γ h 2 lambdaPlus) -
      (-(1 / 6 : ℝ) * h ^ 2 + (1 / 12 : ℝ) * γ * h ^ 3)) •
      ((uldSigma γ u * u) • hessian f X (W - (12 : ℝ) • K)) +
    ((1 / 2 : ℝ) * h ^ 2 * phiFn γ h 0 lambdaMinus * phiFn γ h 1 (1 / 3 : ℝ) -
      (1 / 6 : ℝ) * h ^ 3) • (u ^ 2 • hessian f X (gradient f X)) +
    (-(1 / 4 : ℝ) * h * (phiFn γ h 0 lambdaPlus * phiFn γ h 1 lambdaMinus ^ 2 +
        phiFn γ h 0 lambdaMinus * phiFn γ h 1 lambdaPlus ^ 2) - (-(1 / 6 : ℝ) * h ^ 3)) •
      (u • (thirdDeriv f X V V + (2 * uldSigma γ u) • thirdDeriv f X V (H + (6 : ℝ) • K))) +
    (-(1 / 4 : ℝ) * h * (phiFn γ h 0 lambdaPlus * phiFn γ h 1 lambdaMinus ^ 2 +
        phiFn γ h 0 lambdaMinus * phiFn γ h 1 lambdaPlus ^ 2)) •
      ((uldSigma γ u ^ 2 * u) • thirdDeriv f X (H + (6 : ℝ) • K) (H + (6 : ℝ) • K)) +
    (-(1 / 2 : ℝ) * (phiFn γ h 0 lambdaPlus * phiFn γ h 1 lambdaMinus * phiFn γ h 2 lambdaMinus +
        phiFn γ h 0 lambdaMinus * phiFn γ h 1 lambdaPlus * phiFn γ h 2 lambdaPlus) -
      (-(1 / 8 : ℝ) * h ^ 3)) • ((uldSigma γ u * u) • thirdDeriv f X V (W - (12 : ℝ) • K)) +
    (-(1 / 2 : ℝ) * (phiFn γ h 0 lambdaPlus * phiFn γ h 1 lambdaMinus * phiFn γ h 2 lambdaMinus +
        phiFn γ h 0 lambdaMinus * phiFn γ h 1 lambdaPlus * phiFn γ h 2 lambdaPlus)) •
      ((uldSigma γ u ^ 2 * u) • thirdDeriv f X (H + (6 : ℝ) • K) (W - (12 : ℝ) • K)) +
    (-(1 / 4 : ℝ) * (1 / h) * (phiFn γ h 0 lambdaPlus * phiFn γ h 2 lambdaMinus ^ 2 +
        phiFn γ h 0 lambdaMinus * phiFn γ h 2 lambdaPlus ^ 2)) •
      ((uldSigma γ u ^ 2 * u) • thirdDeriv f X (W - (12 : ℝ) • K) (W - (12 : ℝ) • K)) -
    ((1 / 2 : ℝ) * u * h) •
      (phiFn γ h 0 lambdaPlus • quicsortI3 f X (quicsortLMinus γ u h V W H K) +
        phiFn γ h 0 lambdaMinus • quicsortI3 f X (quicsortLPlus γ u h V W H K) +
        phiFn γ h 0 lambdaMinus • quicsortITilde2 f X (quicsortLPlus γ u h V W H K)
          (quicsortP f γ u h X V W H K) +
        phiFn γ h 0 lambdaMinus • quicsortITilde3 f X (quicsortLPlus γ u h V W H K)
          (quicsortP f γ u h X V W H K)) +
    ((1 / 2 : ℝ) * u ^ 2 * h ^ 2 * phiFn γ h 0 lambdaMinus * phiFn γ h 1 (1 / 3 : ℝ)) •
      hessian f X (quicsortI1 f X (quicsortLMinus γ u h V W H K))

theorem quicsortRemV3_def {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (γ u h : ℝ)
    (X V W H K : EuclideanSpace ℝ (Fin d)) :
    quicsortRemV3 f γ u h X V W H K =
      (phiFn γ h 0 1 - (1 - γ * h + (1 / 2 : ℝ) * γ ^ 2 * h ^ 2 - (1 / 6 : ℝ) * γ ^ 3 * h ^ 3)) •
          (V + uldSigma γ u • (H + (6 : ℝ) • K)) +
        (phiFn γ h 1 1 / h - (1 - (1 / 2 : ℝ) * γ * h + (1 / 6 : ℝ) * γ ^ 2 * h ^ 2 -
          (1 / 24 : ℝ) * γ ^ 3 * h ^ 3)) • (uldSigma γ u • (W - (12 : ℝ) • K)) +
        (-(1 / 2 : ℝ) * h * (phiFn γ h 0 lambdaPlus + phiFn γ h 0 lambdaMinus) -
          (-h + (1 / 2 : ℝ) * γ * h ^ 2 - (1 / 6 : ℝ) * γ ^ 2 * h ^ 3)) • (u • gradient f X) +
        (-(1 / 2 : ℝ) * h * (phiFn γ h 0 lambdaPlus * phiFn γ h 1 lambdaMinus +
            phiFn γ h 0 lambdaMinus * phiFn γ h 1 lambdaPlus) -
          (-(1 / 2 : ℝ) * h ^ 2 + (1 / 3 : ℝ) * γ * h ^ 3)) •
          (u • hessian f X (V + uldSigma γ u • (H + (6 : ℝ) • K))) +
        (-(1 / 2 : ℝ) * (phiFn γ h 0 lambdaPlus * phiFn γ h 2 lambdaMinus +
            phiFn γ h 0 lambdaMinus * phiFn γ h 2 lambdaPlus) -
          (-(1 / 6 : ℝ) * h ^ 2 + (1 / 12 : ℝ) * γ * h ^ 3)) •
          ((uldSigma γ u * u) • hessian f X (W - (12 : ℝ) • K)) +
        ((1 / 2 : ℝ) * h ^ 2 * phiFn γ h 0 lambdaMinus * phiFn γ h 1 (1 / 3 : ℝ) -
          (1 / 6 : ℝ) * h ^ 3) • (u ^ 2 • hessian f X (gradient f X)) +
        (-(1 / 4 : ℝ) * h * (phiFn γ h 0 lambdaPlus * phiFn γ h 1 lambdaMinus ^ 2 +
            phiFn γ h 0 lambdaMinus * phiFn γ h 1 lambdaPlus ^ 2) - (-(1 / 6 : ℝ) * h ^ 3)) •
          (u • (thirdDeriv f X V V + (2 * uldSigma γ u) • thirdDeriv f X V (H + (6 : ℝ) • K))) +
        (-(1 / 4 : ℝ) * h * (phiFn γ h 0 lambdaPlus * phiFn γ h 1 lambdaMinus ^ 2 +
            phiFn γ h 0 lambdaMinus * phiFn γ h 1 lambdaPlus ^ 2)) •
          ((uldSigma γ u ^ 2 * u) • thirdDeriv f X (H + (6 : ℝ) • K) (H + (6 : ℝ) • K)) +
        (-(1 / 2 : ℝ) * (phiFn γ h 0 lambdaPlus * phiFn γ h 1 lambdaMinus *
            phiFn γ h 2 lambdaMinus + phiFn γ h 0 lambdaMinus * phiFn γ h 1 lambdaPlus *
            phiFn γ h 2 lambdaPlus) - (-(1 / 8 : ℝ) * h ^ 3)) •
          ((uldSigma γ u * u) • thirdDeriv f X V (W - (12 : ℝ) • K)) +
        (-(1 / 2 : ℝ) * (phiFn γ h 0 lambdaPlus * phiFn γ h 1 lambdaMinus *
            phiFn γ h 2 lambdaMinus + phiFn γ h 0 lambdaMinus * phiFn γ h 1 lambdaPlus *
            phiFn γ h 2 lambdaPlus)) •
          ((uldSigma γ u ^ 2 * u) • thirdDeriv f X (H + (6 : ℝ) • K) (W - (12 : ℝ) • K)) +
        (-(1 / 4 : ℝ) * (1 / h) * (phiFn γ h 0 lambdaPlus * phiFn γ h 2 lambdaMinus ^ 2 +
            phiFn γ h 0 lambdaMinus * phiFn γ h 2 lambdaPlus ^ 2)) •
          ((uldSigma γ u ^ 2 * u) • thirdDeriv f X (W - (12 : ℝ) • K) (W - (12 : ℝ) • K)) -
        ((1 / 2 : ℝ) * u * h) • (phiFn γ h 0 lambdaPlus •
            quicsortI3 f X (quicsortLMinus γ u h V W H K) +
          phiFn γ h 0 lambdaMinus • quicsortI3 f X (quicsortLPlus γ u h V W H K) +
          phiFn γ h 0 lambdaMinus • quicsortITilde2 f X (quicsortLPlus γ u h V W H K)
            (quicsortP f γ u h X V W H K) +
          phiFn γ h 0 lambdaMinus • quicsortITilde3 f X (quicsortLPlus γ u h V W H K)
            (quicsortP f γ u h X V W H K)) +
        ((1 / 2 : ℝ) * u ^ 2 * h ^ 2 * phiFn γ h 0 lambdaMinus * phiFn γ h 1 (1 / 3 : ℝ)) •
          hessian f X (quicsortI1 f X (quicsortLMinus γ u h V W H K)) := by rw [quicsortRemV3]

private lemma asm_add {Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω} [NormedAddCommGroup E]
    {f g : Ω → E} (hf : AEStronglyMeasurable f P) (hg : AEStronglyMeasurable g P) :
    AEStronglyMeasurable (fun ω ↦ f ω + g ω) P := hf.add hg

private lemma asm_sub {Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω} [NormedAddCommGroup E]
    {f g : Ω → E} (hf : AEStronglyMeasurable f P) (hg : AEStronglyMeasurable g P) :
    AEStronglyMeasurable (fun ω ↦ f ω - g ω) P := hf.sub hg

private lemma asm_smul {Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (c : ℝ) {f : Ω → E} (hf : AEStronglyMeasurable f P) :
    AEStronglyMeasurable (fun ω ↦ c • f ω) P := hf.const_smul c

private lemma asm_quicsortRem_plus_o1 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {d : ℕ}
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (hgrad : Continuous (gradient f)) (γ u h : ℝ)
    {X V W H K : Ω → EuclideanSpace ℝ (Fin d)} (hX : AEStronglyMeasurable X P)
    (hV : AEStronglyMeasurable V P) (hW : AEStronglyMeasurable W P)
    (hH : AEStronglyMeasurable H P) (hK : AEStronglyMeasurable K P)
    (c1 c2 c3 c4 a1 a2 a3 : ℝ) :
    AEStronglyMeasurable (fun ω ↦
      c1 • (V ω + uldSigma γ u • (H ω + (6 : ℝ) • K ω)) +
        c2 • (uldSigma γ u • (W ω - (12 : ℝ) • K ω)) + c3 • (u • gradient f (X ω)) -
        c4 • (a1 • quicsortI1 f (X ω) (quicsortLMinus γ u h (V ω) (W ω) (H ω) (K ω)) +
          a2 • quicsortI1 f (X ω) (quicsortLPlus γ u h (V ω) (W ω) (H ω) (K ω)) +
          a3 • quicsortITilde1 f (X ω) (quicsortLPlus γ u h (V ω) (W ω) (H ω) (K ω))
            (quicsortP f γ u h (X ω) (V ω) (W ω) (H ω) (K ω)))) P := by
  have hLM := aestronglyMeasurable_quicsortLMinus γ u h hV hW hH hK
  have hLP := aestronglyMeasurable_quicsortLPlus γ u h hV hW hH hK
  have hP := aestronglyMeasurable_quicsortP_of_continuous hgrad γ u h hX hV hW hH hK
  have hv := asm_add hV (asm_smul (uldSigma γ u) (asm_add hH (asm_smul 6 hK)))
  have hw := asm_smul (uldSigma γ u) (asm_sub hW (asm_smul 12 hK))
  have hg := asm_smul u (hgrad.comp_aestronglyMeasurable hX)
  exact asm_sub (asm_add (asm_add (asm_smul c1 hv) (asm_smul c2 hw)) (asm_smul c3 hg))
    (asm_smul c4 (asm_add (asm_add
      (asm_smul a1 (aestronglyMeasurable_quicsortI1_of_continuous hgrad hX hLM))
      (asm_smul a2 (aestronglyMeasurable_quicsortI1_of_continuous hgrad hX hLP)))
      (asm_smul a3 (aestronglyMeasurable_quicsortITilde1_of_continuous hgrad hX hLP hP))))

private lemma asm_quicsortRem_o2 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {d : ℕ}
    {M₂ : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ} (ha3 : HasPotentialA3 M₂ f) (γ u h : ℝ)
    {X V W H K : Ω → EuclideanSpace ℝ (Fin d)} (hX : AEStronglyMeasurable X P)
    (hV : AEStronglyMeasurable V P) (hW : AEStronglyMeasurable W P)
    (hH : AEStronglyMeasurable H P) (hK : AEStronglyMeasurable K P)
    (c1 c2 c3 c4 c5 c6 a1 a2 a3 : ℝ) :
    AEStronglyMeasurable (fun ω ↦
      c1 • (V ω + uldSigma γ u • (H ω + (6 : ℝ) • K ω)) +
        c2 • (uldSigma γ u • (W ω - (12 : ℝ) • K ω)) + c3 • (u • gradient f (X ω)) +
        c4 • (u • hessian f (X ω) (V ω + uldSigma γ u • (H ω + (6 : ℝ) • K ω))) +
        c5 • ((uldSigma γ u * u) • hessian f (X ω) (W ω - (12 : ℝ) • K ω)) -
        c6 • (a1 • quicsortI2 f (X ω) (quicsortLMinus γ u h (V ω) (W ω) (H ω) (K ω)) +
          a2 • quicsortI2 f (X ω) (quicsortLPlus γ u h (V ω) (W ω) (H ω) (K ω)) +
          a3 • quicsortITilde1 f (X ω) (quicsortLPlus γ u h (V ω) (W ω) (H ω) (K ω))
            (quicsortP f γ u h (X ω) (V ω) (W ω) (H ω) (K ω)))) P := by
  have hgrad := ha3.differentiable_gradient.continuous
  have hhess := ha3.lipschitzWith_hessian.continuous
  have hLM := aestronglyMeasurable_quicsortLMinus γ u h hV hW hH hK
  have hLP := aestronglyMeasurable_quicsortLPlus γ u h hV hW hH hK
  have hP := aestronglyMeasurable_quicsortP_of_continuous hgrad γ u h hX hV hW hH hK
  have hv := asm_add hV (asm_smul (uldSigma γ u) (asm_add hH (asm_smul 6 hK)))
  have hw0 := asm_sub hW (asm_smul 12 hK)
  exact asm_sub (asm_add (asm_add (asm_add (asm_add (asm_smul c1 hv)
    (asm_smul c2 (asm_smul (uldSigma γ u) hw0)))
    (asm_smul c3 (asm_smul u (hgrad.comp_aestronglyMeasurable hX))))
    (asm_smul c4 (asm_smul u (aestronglyMeasurable_hessian_apply hhess hX hv))))
    (asm_smul c5 (asm_smul (uldSigma γ u * u) (aestronglyMeasurable_hessian_apply hhess hX hw0))))
    (asm_smul c6 (asm_add (asm_add (asm_smul a1 (aestronglyMeasurable_quicsortI2 ha3 hX hLM))
      (asm_smul a2 (aestronglyMeasurable_quicsortI2 ha3 hX hLP)))
      (asm_smul a3 (aestronglyMeasurable_quicsortITilde1_of_continuous hgrad hX hLP hP))))

/-- `AEStronglyMeasurable` for `quicsortRemX1` under `(A.2)`. -/
theorem aestronglyMeasurable_quicsortRemX1 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d : ℕ} {M₁ : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ} (ha2 : HasPotentialA2 M₁ f)
    (γ u h : ℝ) {X V W H K : Ω → EuclideanSpace ℝ (Fin d)} (hX : AEStronglyMeasurable X P)
    (hV : AEStronglyMeasurable V P) (hW : AEStronglyMeasurable W P)
    (hH : AEStronglyMeasurable H P) (hK : AEStronglyMeasurable K P) :
    AEStronglyMeasurable (fun ω ↦ quicsortRemX1 f γ u h (X ω) (V ω) (W ω) (H ω) (K ω)) P := by
  have hgrad := continuous_gradient_of_a2 ha2
  have hLM := aestronglyMeasurable_quicsortLMinus γ u h hV hW hH hK
  have hLP := aestronglyMeasurable_quicsortLPlus γ u h hV hW hH hK
  have hP := aestronglyMeasurable_quicsortP ha2 γ u h hX hV hW hH hK
  have hv := asm_add hV (asm_smul (uldSigma γ u) (asm_add hH (asm_smul 6 hK)))
  have hw := asm_smul (uldSigma γ u) (asm_sub hW (asm_smul 12 hK))
  simp_rw [quicsortRemX1_def]
  exact asm_sub (asm_sub (asm_add (asm_smul _ hv) (asm_smul _ hw))
    (asm_smul _ (hgrad.comp_aestronglyMeasurable hX)))
    (asm_smul _ (asm_add (asm_add
      (asm_smul _ (aestronglyMeasurable_quicsortI1_of_continuous hgrad hX hLM))
      (asm_smul _ (aestronglyMeasurable_quicsortI1_of_continuous hgrad hX hLP)))
      (asm_smul _ (aestronglyMeasurable_quicsortITilde1_of_continuous hgrad hX hLP hP))))

/-- `AEStronglyMeasurable` for `quicsortRemX2` under `(A.2)`. -/
theorem aestronglyMeasurable_quicsortRemX2_of_a2 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d : ℕ} {M₁ : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ} (ha2 : HasPotentialA2 M₁ f)
    (γ u h : ℝ) {X V W H K : Ω → EuclideanSpace ℝ (Fin d)} (hX : AEStronglyMeasurable X P)
    (hV : AEStronglyMeasurable V P) (hW : AEStronglyMeasurable W P)
    (hH : AEStronglyMeasurable H P) (hK : AEStronglyMeasurable K P) :
    AEStronglyMeasurable (fun ω ↦ quicsortRemX2 f γ u h (X ω) (V ω) (W ω) (H ω) (K ω)) P := by
  simp_rw [quicsortRemX2_def]; exact asm_quicsortRem_plus_o1 f
    (continuous_gradient_of_a2 ha2) γ u h hX hV hW hH hK _ _ _ _ _ _ _

/-- `AEStronglyMeasurable` for `quicsortRemX2` under `(A.3)`. -/
theorem aestronglyMeasurable_quicsortRemX2 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d : ℕ} {M₂ : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ} (ha3 : HasPotentialA3 M₂ f)
    (γ u h : ℝ) {X V W H K : Ω → EuclideanSpace ℝ (Fin d)} (hX : AEStronglyMeasurable X P)
    (hV : AEStronglyMeasurable V P) (hW : AEStronglyMeasurable W P)
    (hH : AEStronglyMeasurable H P) (hK : AEStronglyMeasurable K P) :
    AEStronglyMeasurable (fun ω ↦ quicsortRemX2 f γ u h (X ω) (V ω) (W ω) (H ω) (K ω)) P := by
  simp_rw [quicsortRemX2_def]; exact asm_quicsortRem_plus_o1 f
    ha3.differentiable_gradient.continuous γ u h hX hV hW hH hK _ _ _ _ _ _ _

/-- `AEStronglyMeasurable` for `quicsortRemX3` under `(A.3)`. -/
theorem aestronglyMeasurable_quicsortRemX3 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d : ℕ} {M₂ : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ} (ha3 : HasPotentialA3 M₂ f)
    (γ u h : ℝ) {X V W H K : Ω → EuclideanSpace ℝ (Fin d)} (hX : AEStronglyMeasurable X P)
    (hV : AEStronglyMeasurable V P) (hW : AEStronglyMeasurable W P)
    (hH : AEStronglyMeasurable H P) (hK : AEStronglyMeasurable K P) :
    AEStronglyMeasurable (fun ω ↦ quicsortRemX3 f γ u h (X ω) (V ω) (W ω) (H ω) (K ω)) P := by
  simp_rw [quicsortRemX3_def]; exact asm_quicsortRem_o2 ha3 γ u h hX hV hW hH hK _ _ _ _ _ _ _ _ _

/-- `AEStronglyMeasurable` for `quicsortRemV1` under `(A.2)`. -/
theorem aestronglyMeasurable_quicsortRemV1 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d : ℕ} {M₁ : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ} (ha2 : HasPotentialA2 M₁ f)
    (γ u h : ℝ) {X V W H K : Ω → EuclideanSpace ℝ (Fin d)} (hX : AEStronglyMeasurable X P)
    (hV : AEStronglyMeasurable V P) (hW : AEStronglyMeasurable W P)
    (hH : AEStronglyMeasurable H P) (hK : AEStronglyMeasurable K P) :
    AEStronglyMeasurable (fun ω ↦ quicsortRemV1 f γ u h (X ω) (V ω) (W ω) (H ω) (K ω)) P := by
  simp_rw [quicsortRemV1_def]; exact asm_quicsortRem_plus_o1 f
    (continuous_gradient_of_a2 ha2) γ u h hX hV hW hH hK _ _ _ _ _ _ _

/-- `AEStronglyMeasurable` for `quicsortRemV2` under `(A.3)`. -/
theorem aestronglyMeasurable_quicsortRemV2 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d : ℕ} {M₂ : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ} (ha3 : HasPotentialA3 M₂ f)
    (γ u h : ℝ) {X V W H K : Ω → EuclideanSpace ℝ (Fin d)} (hX : AEStronglyMeasurable X P)
    (hV : AEStronglyMeasurable V P) (hW : AEStronglyMeasurable W P)
    (hH : AEStronglyMeasurable H P) (hK : AEStronglyMeasurable K P) :
    AEStronglyMeasurable (fun ω ↦ quicsortRemV2 f γ u h (X ω) (V ω) (W ω) (H ω) (K ω)) P := by
  simp_rw [quicsortRemV2_def]; exact asm_quicsortRem_o2 ha3 γ u h hX hV hW hH hK _ _ _ _ _ _ _ _ _

/-- `AEStronglyMeasurable` for `quicsortRemV3` under `(A.4)`. -/
theorem aestronglyMeasurable_quicsortRemV3 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d : ℕ} {M₃ : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ} (ha4 : HasPotentialA4 M₃ f)
    (γ u h : ℝ) {X V W H K : Ω → EuclideanSpace ℝ (Fin d)} (hX : AEStronglyMeasurable X P)
    (hV : AEStronglyMeasurable V P) (hW : AEStronglyMeasurable W P)
    (hH : AEStronglyMeasurable H P) (hK : AEStronglyMeasurable K P) :
    AEStronglyMeasurable (fun ω ↦ quicsortRemV3 f γ u h (X ω) (V ω) (W ω) (H ω) (K ω)) P := by
  have hgrad := ha4.differentiable_gradient.continuous
  have hhess := ha4.differentiable_hessian.continuous
  have hLM := aestronglyMeasurable_quicsortLMinus γ u h hV hW hH hK
  have hLP := aestronglyMeasurable_quicsortLPlus γ u h hV hW hH hK
  have hP := aestronglyMeasurable_quicsortP_of_continuous hgrad γ u h hX hV hW hH hK
  have hHK := asm_add hH (asm_smul 6 hK)
  have hWK0 := asm_sub hW (asm_smul 12 hK)
  have hv := asm_add hV (asm_smul (uldSigma γ u) hHK)
  have hg := hgrad.comp_aestronglyMeasurable hX
  have htV_HK := asm_smul u (asm_add (aestronglyMeasurable_thirdDeriv_apply ha4 hX hV hV)
    (asm_smul (2 * uldSigma γ u) (aestronglyMeasurable_thirdDeriv_apply ha4 hX hV hHK)))
  have hhi1 := aestronglyMeasurable_hessian_apply hhess hX
    (aestronglyMeasurable_quicsortI1_of_continuous hgrad hX hLM)
  simp_rw [quicsortRemV3_def]
  exact asm_add (asm_sub (asm_add (asm_add (asm_add (asm_add (asm_add (asm_add (asm_add (asm_add
    (asm_add (asm_add (asm_smul _ hv) (asm_smul _ (asm_smul (uldSigma γ u) hWK0)))
    (asm_smul _ (asm_smul u hg)))
    (asm_smul _ (asm_smul u (aestronglyMeasurable_hessian_apply hhess hX hv))))
    (asm_smul _ (asm_smul (uldSigma γ u * u) (aestronglyMeasurable_hessian_apply hhess hX hWK0))))
    (asm_smul _ (asm_smul (u ^ 2) (aestronglyMeasurable_hessian_apply hhess hX hg))))
    (asm_smul _ htV_HK))
    (asm_smul _ (asm_smul _ (aestronglyMeasurable_thirdDeriv_apply ha4 hX hHK hHK))))
    (asm_smul _ (asm_smul _ (aestronglyMeasurable_thirdDeriv_apply ha4 hX hV hWK0))))
    (asm_smul _ (asm_smul _ (aestronglyMeasurable_thirdDeriv_apply ha4 hX hHK hWK0))))
    (asm_smul _ (asm_smul _ (aestronglyMeasurable_thirdDeriv_apply ha4 hX hWK0 hWK0))))
    (asm_smul _ (asm_add (asm_add (asm_add
      (asm_smul _ (aestronglyMeasurable_quicsortI3 ha4 hX hLM))
      (asm_smul _ (aestronglyMeasurable_quicsortI3 ha4 hX hLP)))
      (asm_smul _ (aestronglyMeasurable_quicsortITilde2_of_a4 ha4 hX hLP hP)))
      (asm_smul _ (aestronglyMeasurable_quicsortITilde3_of_a4 ha4 hX hLP hP)))))
    (asm_smul _ hhi1)

end QuicsortRemainders

/-! ### QUICSORT Taylor Expansions (`thm:QUICSORT_Taylor_expansion`) -/

section TaylorExpansions

private lemma h_smul_quicsortL {d : ℕ} (c s γ u h : ℝ) (V W H K : EuclideanSpace ℝ (Fin d)) :
    (c * h) • quicsortL s γ u h V W H K =
      (c * h * phiFn γ h 1 s) • V + (c * h * phiFn γ h 1 s * uldSigma γ u) • H +
        ((6 : ℝ) * c * h * phiFn γ h 1 s * uldSigma γ u -
          (12 : ℝ) * c * phiFn γ h 2 s * uldSigma γ u) • K +
        (c * phiFn γ h 2 s * uldSigma γ u) • W := by
  rw [quicsortL_def, quicsortC_def]
  by_cases hh : h = 0
  · subst hh; simp [phiFn_two]
  · ext i; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    field_simp; ring

private lemma h_smul_hessian_quicsortL {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (c s γ u h : ℝ) (X V W H K : EuclideanSpace ℝ (Fin d)) :
    (c * h) • hessian f X (quicsortL s γ u h V W H K) =
      (c * h * phiFn γ h 1 s) • hessian f X V +
        (c * h * phiFn γ h 1 s * uldSigma γ u) • hessian f X H +
        ((6 : ℝ) * c * h * phiFn γ h 1 s * uldSigma γ u -
          (12 : ℝ) * c * phiFn γ h 2 s * uldSigma γ u) • hessian f X K +
        (c * phiFn γ h 2 s * uldSigma γ u) • hessian f X W := by
  rw [← map_smul, h_smul_quicsortL]; simp only [map_add, map_smul]

private lemma hessian_quicsortP {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (γ u h : ℝ) (X V W H K : EuclideanSpace ℝ (Fin d)) :
    hessian f X (quicsortP f γ u h X V W H K) =
      -(u * h * phiFn γ h 1 (1 / 3 : ℝ)) • hessian f X (gradient f X) -
        (u * h * phiFn γ h 1 (1 / 3 : ℝ)) •
          hessian f X (quicsortI1 f X (quicsortLMinus γ u h V W H K)) := by
  rw [quicsortP_eq_grad_add_I1, map_smul, map_add]; module

private lemma h_smul_thirdDeriv_quicsortL_self {d : ℕ} {M₃ : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (ha4 : HasPotentialA4 M₃ f)
    (c s γ u h : ℝ) (X V W H K : EuclideanSpace ℝ (Fin d)) :
    (c * h) • thirdDeriv f X (quicsortL s γ u h V W H K) (quicsortL s γ u h V W H K) =
      (c * h * phiFn γ h 1 s ^ 2) •
          (thirdDeriv f X V V + (2 * uldSigma γ u) • thirdDeriv f X V (H + (6 : ℝ) • K) +
            uldSigma γ u ^ 2 • thirdDeriv f X (H + (6 : ℝ) • K) (H + (6 : ℝ) • K)) +
        (2 * c * phiFn γ h 1 s * phiFn γ h 2 s * uldSigma γ u) •
          (thirdDeriv f X V (W - (12 : ℝ) • K) +
            uldSigma γ u • thirdDeriv f X (H + (6 : ℝ) • K) (W - (12 : ℝ) • K)) +
        (c * (1 / h) * phiFn γ h 2 s ^ 2 * uldSigma γ u ^ 2) •
          thirdDeriv f X (W - (12 : ℝ) • K) (W - (12 : ℝ) • K) := by
  set σ := uldSigma γ u; set HK := H + (6 : ℝ) • K; set WK := W - (12 : ℝ) • K
  have hsym1 := thirdDeriv_symm_local ha4 X HK V
  have hsym2 := thirdDeriv_symm_local ha4 X WK V
  have hsym3 := thirdDeriv_symm_local ha4 X WK HK
  have hL : quicsortL s γ u h V W H K =
      phiFn γ h 1 s • V + (phiFn γ h 1 s * σ) • HK + ((phiFn γ h 2 s / h) * σ) • WK := by
    rw [quicsortL_def, quicsortC_def]; module
  have htd : thirdDeriv f X (quicsortL s γ u h V W H K) (quicsortL s γ u h V W H K) =
      (phiFn γ h 1 s ^ 2) •
          (thirdDeriv f X V V + (2 * σ) • thirdDeriv f X V HK + σ ^ 2 • thirdDeriv f X HK HK) +
        (2 * phiFn γ h 1 s * (phiFn γ h 2 s / h) * σ) •
          (thirdDeriv f X V WK + σ • thirdDeriv f X HK WK) +
        ((phiFn γ h 2 s / h) ^ 2 * σ ^ 2) • thirdDeriv f X WK WK := by
    rw [hL]; simp only [map_add, map_smul, add_apply, smul_apply, hsym1, hsym2, hsym3]; module
  rw [htd]
  by_cases hh : h = 0
  · subst hh; simp [phiFn_two]
  · rw [smul_add, smul_add, smul_smul, smul_smul, smul_smul,
      show (c * h) * (2 * phiFn γ h 1 s * (phiFn γ h 2 s / h) * σ) =
        2 * c * phiFn γ h 1 s * phiFn γ h 2 s * σ by field_simp,
      show (c * h) * ((phiFn γ h 2 s / h) ^ 2 * σ ^ 2) =
        c * (1 / h) * phiFn γ h 2 s ^ 2 * σ ^ 2 by field_simp]

/-- Deterministic algebraic first-order position Taylor expansion
(`eq:QUICSORT_position_expansion_1`). -/
theorem quicsortXNext_taylor_one {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (γ u h : ℝ)
    (X V W H K : EuclideanSpace ℝ (Fin d)) :
    quicsortXNext f γ u h X V W H K =
      X + h • V + uldSigma γ u • (((1 / 2 : ℝ) * h) • W + h • H) +
        quicsortRemX1 f γ u h X V W H K := by
  rw [quicsortXNext_def, quicsortV1_def, quicsortC_def, quicsortRemX1_def,
    grad_quicsortX1_eq_add_I1, grad_quicsortX2_eq_add_ITilde1]; module

/-- Deterministic algebraic second-order position Taylor expansion
(`eq:QUICSORT_position_expansion_2`). -/
theorem quicsortXNext_taylor_two {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (γ u h : ℝ)
    (X V W H K : EuclideanSpace ℝ (Fin d)) :
    quicsortXNext f γ u h X V W H K =
      X + h • V + uldSigma γ u • (((1 / 2 : ℝ) * h) • W + h • H) +
        ((1 / 2 : ℝ) * h ^ 2) • (-γ • V - u • gradient f X) -
        (γ * uldSigma γ u) • (((1 / 6 : ℝ) * h ^ 2) • W + ((1 / 2 : ℝ) * h ^ 2) • H + h ^ 2 • K) +
        quicsortRemX2 f γ u h X V W H K := by
  rw [quicsortXNext_def, quicsortV1_def, quicsortC_def, quicsortRemX2_def,
    grad_quicsortX1_eq_add_I1, grad_quicsortX2_eq_add_ITilde1]; module

/-- Deterministic algebraic third-order position Taylor expansion
(`eq:QUICSORT_position_expansion_3`) under `(A.3)`. -/
theorem quicsortXNext_taylor_three {d : ℕ} {M₂ : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (ha3 : HasPotentialA3 M₂ f) (γ u h : ℝ) (X V W H K : EuclideanSpace ℝ (Fin d)) :
    quicsortXNext f γ u h X V W H K =
      X + h • V + uldSigma γ u • (((1 / 2 : ℝ) * h) • W + h • H) +
        ((1 / 2 : ℝ) * h ^ 2) • (-γ • V - u • gradient f X) -
        (γ * uldSigma γ u) • (((1 / 6 : ℝ) * h ^ 2) • W + ((1 / 2 : ℝ) * h ^ 2) • H + h ^ 2 • K) +
        ((1 / 6 : ℝ) * h ^ 3) • (γ ^ 2 • V + (γ * u) • gradient f X - u • hessian f X V) +
        uldSigma γ u • (γ ^ 2 • (((1 / 24 : ℝ) * h ^ 3) • W + ((1 / 6 : ℝ) * h ^ 3) • H +
            ((1 / 2 : ℝ) * h ^ 3) • K) - u • hessian f X (((1 / 24 : ℝ) * h ^ 3) • W +
            ((1 / 6 : ℝ) * h ^ 3) • H + ((1 / 2 : ℝ) * h ^ 3) • K)) +
        quicsortRemX3 f γ u h X V W H K := by
  have hi1_m := quicsortI1_eq_hessian_add_I2 ha3 X (quicsortLMinus γ u h V W H K)
  have hi1_p := quicsortI1_eq_hessian_add_I2 ha3 X (quicsortLPlus γ u h V W H K)
  rw [quicsortXNext_def, quicsortV1_def, quicsortC_def, quicsortRemX3_def,
    grad_quicsortX1_eq_add_I1, grad_quicsortX2_eq_add_ITilde1, hi1_m, hi1_p,
    quicsortLMinus_def, quicsortLPlus_def]
  simp only [smul_add, smul_smul]
  rw [h_smul_hessian_quicsortL, h_smul_hessian_quicsortL]
  simp only [map_add, map_sub, map_smul]; module

/-- Deterministic algebraic first-order momentum Taylor expansion
(`eq:QUICSORT_momentum_expansion_1`). -/
theorem quicsortVNext_taylor_one {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (γ u h : ℝ)
    (X V W H K : EuclideanSpace ℝ (Fin d)) :
    quicsortVNext f γ u h X V W H K =
      V + uldSigma γ u • W + h • (-γ • V - u • gradient f X) -
        (γ * uldSigma γ u) • (((1 / 2 : ℝ) * h) • W + h • H) +
        quicsortRemV1 f γ u h X V W H K := by
  rw [quicsortVNext_def, quicsortV2_def, quicsortV1_def, quicsortC_def, quicsortRemV1_def,
    grad_quicsortX1_eq_add_I1, grad_quicsortX2_eq_add_ITilde1]; module

/-- Deterministic algebraic second-order momentum Taylor expansion
(`eq:QUICSORT_momentum_expansion_2`) under `(A.3)`. -/
theorem quicsortVNext_taylor_two {d : ℕ} {M₂ : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (ha3 : HasPotentialA3 M₂ f) (γ u h : ℝ) (X V W H K : EuclideanSpace ℝ (Fin d)) :
    quicsortVNext f γ u h X V W H K =
      V + uldSigma γ u • W + h • (-γ • V - u • gradient f X) -
        (γ * uldSigma γ u) • (((1 / 2 : ℝ) * h) • W + h • H) +
        ((1 / 2 : ℝ) * h ^ 2) • (γ ^ 2 • V + (γ * u) • gradient f X - u • hessian f X V) +
        uldSigma γ u • (γ ^ 2 • (((1 / 6 : ℝ) * h ^ 2) • W + ((1 / 2 : ℝ) * h ^ 2) • H +
            h ^ 2 • K) - u • hessian f X (((1 / 6 : ℝ) * h ^ 2) • W +
            ((1 / 2 : ℝ) * h ^ 2) • H + h ^ 2 • K)) +
        quicsortRemV2 f γ u h X V W H K := by
  have hi1_m := quicsortI1_eq_hessian_add_I2 ha3 X (quicsortLMinus γ u h V W H K)
  have hi1_p := quicsortI1_eq_hessian_add_I2 ha3 X (quicsortLPlus γ u h V W H K)
  rw [quicsortVNext_def, quicsortV2_def, quicsortV1_def, quicsortC_def, quicsortRemV2_def,
    grad_quicsortX1_eq_add_I1, grad_quicsortX2_eq_add_ITilde1, hi1_m, hi1_p,
    quicsortLMinus_def, quicsortLPlus_def]
  simp only [smul_add, smul_smul]
  rw [h_smul_hessian_quicsortL, h_smul_hessian_quicsortL]
  simp only [map_add, map_sub, map_smul]; module

/-- Deterministic algebraic third-order momentum Taylor expansion
(`eq:QUICSORT_momentum_expansion_3`, with repaired `+ u^2 • hessian f X (gradient f X)`)
under `(A.4)`. -/
theorem quicsortVNext_taylor_three {d : ℕ} {M₃ : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (ha4 : HasPotentialA4 M₃ f) (γ u h : ℝ) (X V W H K : EuclideanSpace ℝ (Fin d)) :
    quicsortVNext f γ u h X V W H K =
      V + uldSigma γ u • W + h • (-γ • V - u • gradient f X) -
        (γ * uldSigma γ u) • (((1 / 2 : ℝ) * h) • W + h • H) +
        ((1 / 2 : ℝ) * h ^ 2) • (γ ^ 2 • V + (γ * u) • gradient f X - u • hessian f X V) +
        uldSigma γ u • (γ ^ 2 • (((1 / 6 : ℝ) * h ^ 2) • W + ((1 / 2 : ℝ) * h ^ 2) • H +
            h ^ 2 • K) - u • hessian f X (((1 / 6 : ℝ) * h ^ 2) • W +
            ((1 / 2 : ℝ) * h ^ 2) • H + h ^ 2 • K)) -
        ((1 / 6 : ℝ) * h ^ 3) • (γ ^ 3 • V + (γ ^ 2 * u) • gradient f X) +
        ((1 / 6 : ℝ) * h ^ 3) • ((2 * γ * u) • hessian f X V +
          u ^ 2 • hessian f X (gradient f X) - u • thirdDeriv f X V V) -
        (γ * uldSigma γ u) • (γ ^ 2 • (((1 / 24 : ℝ) * h ^ 3) • W + ((1 / 6 : ℝ) * h ^ 3) • H +
            ((1 / 2 : ℝ) * h ^ 3) • K) - (2 * u) • hessian f X (((1 / 24 : ℝ) * h ^ 3) • W +
            ((1 / 6 : ℝ) * h ^ 3) • H + ((1 / 2 : ℝ) * h ^ 3) • K)) -
        (uldSigma γ u * u) • thirdDeriv f X V (((1 / 8 : ℝ) * h ^ 3) • W +
          ((1 / 3 : ℝ) * h ^ 3) • H + ((1 / 2 : ℝ) * h ^ 3) • K) +
        quicsortRemV3 f γ u h X V W H K := by
  rw [quicsortVNext_def, quicsortV2_def, quicsortV1_def, quicsortC_def, quicsortRemV3_def,
    grad_quicsortX1_eq_add_I3 ha4, grad_quicsortX2_eq_add_I3_add_ITilde2_add_ITilde3 ha4,
    hessian_quicsortP, quicsortLMinus_def, quicsortLPlus_def]
  simp only [smul_add, smul_smul]
  rw [show (1 / 2 : ℝ) * phiFn γ h 0 lambdaPlus * u * h *
      (1 / 2 : ℝ) = ((1 / 4 : ℝ) * phiFn γ h 0 lambdaPlus * u) * h by ring,
    show (1 / 2 : ℝ) * phiFn γ h 0 lambdaMinus * u * h * (1 / 2 : ℝ) =
      ((1 / 4 : ℝ) * phiFn γ h 0 lambdaMinus * u) * h by ring,
    h_smul_hessian_quicsortL, h_smul_hessian_quicsortL,
    h_smul_thirdDeriv_quicsortL_self ha4, h_smul_thirdDeriv_quicsortL_self ha4]
  simp only [map_add, map_sub, map_smul]; module

/-! #### Brownian-Integral Form of `thm:QUICSORT_Taylor_expansion` -/

/-- Brownian-integral first-order position Taylor expansion
(`eq:QUICSORT_position_expansion_1`). -/
theorem quicsortXNext_brownian_taylor_one {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (γ u : ℝ)
    {W : ℝ → Ω → EuclideanSpace ℝ (Fin d)} (hW : IsStandardBrownianVec W P)
    {t₀ t₁ : ℝ} (hlt : t₀ < t₁) (X V : EuclideanSpace ℝ (Fin d)) (ω : Ω) :
    quicsortXNext f γ u (t₁ - t₀) X V (bmW W t₀ t₁ ω) (bmH W t₀ t₁ ω) (bmK W t₀ t₁ ω) =
      X + (t₁ - t₀) • V + uldSigma γ u • (∫ r₁ in t₀..t₁, (W r₁ ω - W t₀ ω)) +
        quicsortRemX1 f γ u (t₁ - t₀) X V (bmW W t₀ t₁ ω) (bmH W t₀ t₁ ω) (bmK W t₀ t₁ ω) := by
  rw [bm_levy_space_time_one hW hlt ω]
  exact quicsortXNext_taylor_one f γ u (t₁ - t₀) X V _ _ _

/-- Brownian-integral second-order position Taylor expansion
(`eq:QUICSORT_position_expansion_2`). -/
theorem quicsortXNext_brownian_taylor_two {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (γ u : ℝ)
    {W : ℝ → Ω → EuclideanSpace ℝ (Fin d)} (hW : IsStandardBrownianVec W P)
    {t₀ t₁ : ℝ} (hlt : t₀ < t₁) (X V : EuclideanSpace ℝ (Fin d)) (ω : Ω) :
    quicsortXNext f γ u (t₁ - t₀) X V (bmW W t₀ t₁ ω) (bmH W t₀ t₁ ω) (bmK W t₀ t₁ ω) =
      X + (t₁ - t₀) • V + uldSigma γ u • (∫ r₁ in t₀..t₁, (W r₁ ω - W t₀ ω)) +
        ((1 / 2 : ℝ) * (t₁ - t₀) ^ 2) • (-γ • V - u • gradient f X) -
        (γ * uldSigma γ u) • (∫ r₁ in t₀..t₁, ∫ r₂ in t₀..r₁, (W r₂ ω - W t₀ ω)) +
        quicsortRemX2 f γ u (t₁ - t₀) X V (bmW W t₀ t₁ ω) (bmH W t₀ t₁ ω) (bmK W t₀ t₁ ω) := by
  rw [bm_levy_space_time_one hW hlt ω, bm_levy_space_time_two hW hlt ω]
  exact quicsortXNext_taylor_two f γ u (t₁ - t₀) X V _ _ _

/-- Brownian-integral third-order position Taylor expansion
(`eq:QUICSORT_position_expansion_3`) under `(A.3)`. -/
theorem quicsortXNext_brownian_taylor_three {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d : ℕ} {M₂ : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ} (ha3 : HasPotentialA3 M₂ f) (γ u : ℝ)
    {W : ℝ → Ω → EuclideanSpace ℝ (Fin d)} (hW : IsStandardBrownianVec W P)
    {t₀ t₁ : ℝ} (hlt : t₀ < t₁) (X V : EuclideanSpace ℝ (Fin d)) (ω : Ω) :
    quicsortXNext f γ u (t₁ - t₀) X V (bmW W t₀ t₁ ω) (bmH W t₀ t₁ ω) (bmK W t₀ t₁ ω) =
      X + (t₁ - t₀) • V + uldSigma γ u • (∫ r₁ in t₀..t₁, (W r₁ ω - W t₀ ω)) +
        ((1 / 2 : ℝ) * (t₁ - t₀) ^ 2) • (-γ • V - u • gradient f X) -
        (γ * uldSigma γ u) • (∫ r₁ in t₀..t₁, ∫ r₂ in t₀..r₁, (W r₂ ω - W t₀ ω)) +
        ((1 / 6 : ℝ) * (t₁ - t₀) ^ 3) •
          (γ ^ 2 • V + (γ * u) • gradient f X - u • hessian f X V) +
        uldSigma γ u • (γ ^ 2 • (((1 / 24 : ℝ) * (t₁ - t₀) ^ 3) • bmW W t₀ t₁ ω +
            ((1 / 6 : ℝ) * (t₁ - t₀) ^ 3) • bmH W t₀ t₁ ω +
            ((1 / 2 : ℝ) * (t₁ - t₀) ^ 3) • bmK W t₀ t₁ ω) -
          u • hessian f X (((1 / 24 : ℝ) * (t₁ - t₀) ^ 3) • bmW W t₀ t₁ ω +
            ((1 / 6 : ℝ) * (t₁ - t₀) ^ 3) • bmH W t₀ t₁ ω +
            ((1 / 2 : ℝ) * (t₁ - t₀) ^ 3) • bmK W t₀ t₁ ω)) +
        quicsortRemX3 f γ u (t₁ - t₀) X V
          (bmW W t₀ t₁ ω) (bmH W t₀ t₁ ω) (bmK W t₀ t₁ ω) := by
  rw [bm_levy_space_time_one hW hlt ω, bm_levy_space_time_two hW hlt ω]
  exact quicsortXNext_taylor_three ha3 γ u (t₁ - t₀) X V _ _ _

/-- Brownian-integral first-order momentum Taylor expansion
(`eq:QUICSORT_momentum_expansion_1`). -/
theorem quicsortVNext_brownian_taylor_one {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (γ u : ℝ)
    {W : ℝ → Ω → EuclideanSpace ℝ (Fin d)} (hW : IsStandardBrownianVec W P)
    {t₀ t₁ : ℝ} (hlt : t₀ < t₁) (X V : EuclideanSpace ℝ (Fin d)) (ω : Ω) :
    quicsortVNext f γ u (t₁ - t₀) X V (bmW W t₀ t₁ ω) (bmH W t₀ t₁ ω) (bmK W t₀ t₁ ω) =
      V + uldSigma γ u • bmW W t₀ t₁ ω + (t₁ - t₀) • (-γ • V - u • gradient f X) -
        (γ * uldSigma γ u) • (∫ r₁ in t₀..t₁, (W r₁ ω - W t₀ ω)) +
        quicsortRemV1 f γ u (t₁ - t₀) X V
          (bmW W t₀ t₁ ω) (bmH W t₀ t₁ ω) (bmK W t₀ t₁ ω) := by
  rw [bm_levy_space_time_one hW hlt ω]
  exact quicsortVNext_taylor_one f γ u (t₁ - t₀) X V _ _ _

/-- Brownian-integral second-order momentum Taylor expansion
(`eq:QUICSORT_momentum_expansion_2`) under `(A.3)`. -/
theorem quicsortVNext_brownian_taylor_two {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d : ℕ} {M₂ : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ} (ha3 : HasPotentialA3 M₂ f) (γ u : ℝ)
    {W : ℝ → Ω → EuclideanSpace ℝ (Fin d)} (hW : IsStandardBrownianVec W P)
    {t₀ t₁ : ℝ} (hlt : t₀ < t₁) (X V : EuclideanSpace ℝ (Fin d)) (ω : Ω) :
    quicsortVNext f γ u (t₁ - t₀) X V (bmW W t₀ t₁ ω) (bmH W t₀ t₁ ω) (bmK W t₀ t₁ ω) =
      V + uldSigma γ u • bmW W t₀ t₁ ω + (t₁ - t₀) • (-γ • V - u • gradient f X) -
        (γ * uldSigma γ u) • (∫ r₁ in t₀..t₁, (W r₁ ω - W t₀ ω)) +
        ((1 / 2 : ℝ) * (t₁ - t₀) ^ 2) •
          (γ ^ 2 • V + (γ * u) • gradient f X - u • hessian f X V) +
        uldSigma γ u • (γ ^ 2 • (∫ r₁ in t₀..t₁, ∫ r₂ in t₀..r₁, (W r₂ ω - W t₀ ω)) -
            u • hessian f X (∫ r₁ in t₀..t₁, ∫ r₂ in t₀..r₁, (W r₂ ω - W t₀ ω))) +
        quicsortRemV2 f γ u (t₁ - t₀) X V
          (bmW W t₀ t₁ ω) (bmH W t₀ t₁ ω) (bmK W t₀ t₁ ω) := by
  rw [bm_levy_space_time_one hW hlt ω, bm_levy_space_time_two hW hlt ω]
  exact quicsortVNext_taylor_two ha3 γ u (t₁ - t₀) X V _ _ _

/-- Brownian-integral third-order momentum Taylor expansion
(`eq:QUICSORT_momentum_expansion_3`, with repaired `+ u^2 • hessian f X (gradient f X)`)
under `(A.4)`. -/
theorem quicsortVNext_brownian_taylor_three {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d : ℕ} {M₃ : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ} (ha4 : HasPotentialA4 M₃ f) (γ u : ℝ)
    {W : ℝ → Ω → EuclideanSpace ℝ (Fin d)} (hW : IsStandardBrownianVec W P)
    {t₀ t₁ : ℝ} (hlt : t₀ < t₁) (X V : EuclideanSpace ℝ (Fin d)) (ω : Ω) :
    quicsortVNext f γ u (t₁ - t₀) X V (bmW W t₀ t₁ ω) (bmH W t₀ t₁ ω) (bmK W t₀ t₁ ω) =
      V + uldSigma γ u • bmW W t₀ t₁ ω + (t₁ - t₀) • (-γ • V - u • gradient f X) -
        (γ * uldSigma γ u) • (∫ r₁ in t₀..t₁, (W r₁ ω - W t₀ ω)) +
        ((1 / 2 : ℝ) * (t₁ - t₀) ^ 2) •
          (γ ^ 2 • V + (γ * u) • gradient f X - u • hessian f X V) +
        uldSigma γ u • (γ ^ 2 • (∫ r₁ in t₀..t₁, ∫ r₂ in t₀..r₁, (W r₂ ω - W t₀ ω)) -
            u • hessian f X (∫ r₁ in t₀..t₁, ∫ r₂ in t₀..r₁, (W r₂ ω - W t₀ ω))) -
        ((1 / 6 : ℝ) * (t₁ - t₀) ^ 3) • (γ ^ 3 • V + (γ ^ 2 * u) • gradient f X) +
        ((1 / 6 : ℝ) * (t₁ - t₀) ^ 3) • ((2 * γ * u) • hessian f X V +
          u ^ 2 • hessian f X (gradient f X) - u • thirdDeriv f X V V) -
        (γ * uldSigma γ u) • (γ ^ 2 • (((1 / 24 : ℝ) * (t₁ - t₀) ^ 3) • bmW W t₀ t₁ ω +
            ((1 / 6 : ℝ) * (t₁ - t₀) ^ 3) • bmH W t₀ t₁ ω +
            ((1 / 2 : ℝ) * (t₁ - t₀) ^ 3) • bmK W t₀ t₁ ω) -
          (2 * u) • hessian f X (((1 / 24 : ℝ) * (t₁ - t₀) ^ 3) • bmW W t₀ t₁ ω +
            ((1 / 6 : ℝ) * (t₁ - t₀) ^ 3) • bmH W t₀ t₁ ω +
            ((1 / 2 : ℝ) * (t₁ - t₀) ^ 3) • bmK W t₀ t₁ ω)) -
        (uldSigma γ u * u) • thirdDeriv f X V
          (((1 / 8 : ℝ) * (t₁ - t₀) ^ 3) • bmW W t₀ t₁ ω +
            ((1 / 3 : ℝ) * (t₁ - t₀) ^ 3) • bmH W t₀ t₁ ω +
            ((1 / 2 : ℝ) * (t₁ - t₀) ^ 3) • bmK W t₀ t₁ ω) +
        quicsortRemV3 f γ u (t₁ - t₀) X V
          (bmW W t₀ t₁ ω) (bmH W t₀ t₁ ω) (bmK W t₀ t₁ ω) := by
  rw [bm_levy_space_time_one hW hlt ω, bm_levy_space_time_two hW hlt ω]
  exact quicsortVNext_taylor_three ha4 γ u (t₁ - t₀) X V _ _ _

end TaylorExpansions

end Papers.arxiv_2508_16485

end
