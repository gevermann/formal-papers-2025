module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Barproda Halder, Pasan Dissanayake,
   Sanghamitra Dutta, "Learning Invariant Graph Representations Through Redundant Information",
   arXiv:2512.06154 (v1), https://arxiv.org/abs/2512.06154v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2512_06154.NoisyFeature
public import Papers.arxiv_2512_06154.CausalModels
public import Papers.arxiv_2512_06154.GeneralCausalModels

import Mathlib.Probability.Kernel.Disintegration.Unique
import TauCeti.Probability.Distributions.Gaussian.Basic
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Continuous Gaussian and Rademacher-Gaussian FIIF/PIIF Examples

Continuous-valued Gaussian and mixed Rademacher-Gaussian examples illustrating Lemma 1 and
Lemma 2 of Section 3 (`arXiv:2512.06154v1`), proved entirely under standard Lean axioms:

1. **Exact additive Gaussian channel mutual information**:
   for independent Gaussian random variables $Y \sim \mathcal{N}(m_Y, v_Y)$ and
   $N \sim \mathcal{N}(0, v_N)$ ($v_N \ne 0$),
   $I(Y; Y + N) = \frac{1}{2}\log\bigl(1 + \frac{v_Y}{v_N}\bigr) < \infty$
   (`toReal_mutualInfoRV_gaussian_add`, `mutualInfoRV_gaussian_add`,
   `mutualInfoRV_gaussian_add_ne_top`).
2. **FIIF Gaussian and Rademacher-Gaussian witnesses**:
   * On `gaussianFIIFJointMeasure vC vN := (gaussianReal 0 vC).prod (gaussianReal 0 vN)` with
     $Y = C = \mathrm{fst}$ and $S = C + N = \mathrm{fst} + \mathrm{snd}$, `IsFIIFRVMeas Y C S P`
     and $\mathrm{Uni}_P(Y : S \mid C) = 0$ hold while
     $I(Y; S) - \mathrm{Uni}_P(Y : S \mid C) = \frac{1}{2}\log(1 + v_C / v_N) > 0$
     (`exists_gaussian_fiif_witness`). Note that for continuous $Y = C \sim \mathcal{N}(0, v_C)$,
     $I(Y; C) = \infty$ (`mutualInfoRV_self_gaussianReal_eq_top`), whereas `main.tex:279` computes
     the redundant information via $I(Y; S) - \mathrm{Uni}(Y : S \mid C) = I(Y; S) > 0$.
   * On `noisyFeatureJointMeasure σ` ($\sigma \ne 0$) with Rademacher $Y = C$ and $S = Y + N$,
     $I(Y; (C, S)) < \infty$ holds as well, yielding all conclusions of `lemma1_fiif_meas_rv`
     simultaneously (`rademacherGaussianFIIFWitness`).
3. **Lemma 2 independence remark**:
   if $C \perp_P N$ are square-integrable with $\mathrm{Var}[N; P] \ne 0$, then $N$ cannot be
   independent of $C + N$ (`not_indepFun_add_of_indepFun`,
   `not_indepFun_add_of_indepFun_gaussianReal`).
4. **Genuine continuous Gaussian PIIF exact CMI, 3-regime theorem, and reverse witness**:
   * On `gaussianPIIFJointMeasure vC vNc vNs`, setting $C = \omega_1$,
     $Y = \omega_1 + \omega_{2,1}$, and $S = \omega_1 + \omega_{2,1} + \omega_{2,2}$, kernel
     disintegration and translation invariance of mutual information yield the exact formula
     $I(Y; S \mid C) = \frac{1}{2}\log(1 + v_{N_c} / v_{N_s})$ (`condMutualInfoRV_gaussianPIIF`)
     and `IsPIIFRVMeas Y C S P` for $v_{N_c}, v_{N_s} \ne 0$ (`isPIIFRVMeas_gaussianPIIF`),
     realizing all three PIIF ordering regimes (`exists_gaussian_piif_three_regimes`).
   * On `gaussianPIIFReverseJointMeasure vY vNc vNs` with $Y = \omega_1$, $N_c = \omega_{2,1}$,
     $N_s = \omega_{2,2}$, $C = Y - N_c$, and $S = Y + N_s$ ($v_{N_s} < v_{N_c}$), all literal
     conditions $Y = C + N_c$, $S = Y + N_s$, $N_c \perp Y$, $N_s \perp Y$ of Lemma 2 hold
     simultaneously with $I(Y; C) < I(Y; S)$,
     $\mathrm{Uni}_P(Y : C \mid S) < \mathrm{Uni}_P(Y : S \mid C)$, and `IsPIIFRVMeas Y C S P`
     (`exists_gaussian_piif_reverse_witness`), accompanied by the general variance trichotomy
     `gaussian_piif_bound_trichotomy`.

## Main declarations

- `toReal_mutualInfoRV_gaussian_add`, `mutualInfoRV_gaussian_add`,
  `mutualInfoRV_gaussian_add_ne_top`: exact additive Gaussian channel mutual information.
- `gaussianFIIFJointMeasure`, `gaussianFIIF_isFIIFRVMeas`,
  `gaussianFIIF_brojaUniqueInfoSecondRV`, `toReal_mutualInfoRV_gaussianFIIF`,
  `mutualInfoRV_self_gaussianReal_eq_top`, `exists_gaussian_fiif_witness`,
  `rademacherGaussianFIIFWitness`: continuous Gaussian and Rademacher-Gaussian FIIF witnesses.
- `not_indepFun_add_of_indepFun`, `not_indepFun_add_of_indepFun_gaussianReal`: non-independence
  of additive Gaussian noise from the sum.
- `gaussianPIIFJointMeasure`, `condMutualInfoRV_gaussianPIIF`, `isPIIFRVMeas_gaussianPIIF`,
  `mutualInfoRV_gaussianPIIF_first`, `mutualInfoRV_gaussianPIIF_second`,
  `exists_gaussian_piif_three_regimes`: continuous Gaussian PIIF exact CMI and three regimes.
- `gaussianPIIFReverseJointMeasure`, `exists_gaussian_piif_reverse_witness`,
  `gaussian_piif_bound_trichotomy`: Lemma 2 reverse-noise witness and variance trichotomy.

## Source correspondence

In `main.tex`:
- Section 3, Lemma 1 example (line 279): `mutualInfoRV_self_gaussianReal_eq_top`,
  `exists_gaussian_fiif_witness`, `rademacherGaussianFIIFWitness`.
- Section 3, Lemma 2 and proof (lines 284–290): `condMutualInfoRV_gaussianPIIF`,
  `exists_gaussian_piif_three_regimes`, `not_indepFun_add_of_indepFun`,
  `exists_gaussian_piif_reverse_witness`, `gaussian_piif_bound_trichotomy`.

## Formalization notes

1. In `main.tex:279` (Section 3, Lemma 1 example), a continuous
   Gaussian $C \sim \mathcal{N}(0, v_C)$ ($v_C > 0$) with $Y = C$ has
   $I(Y; C) = \infty$ (`mutualInfoRV_self_gaussianReal_eq_top`), whereas the difference
   $I(Y; S) - \mathrm{Uni}(Y : S \mid C)$ and the Rademacher–Gaussian variant
   `rademacherGaussianFIIFWitness` remain finite.
2. In `main.tex:289` (Section 3, Lemma 2 proof), $N_c \perp C$
   with $\mathrm{Var}(N_c) > 0$ precludes $N_c \perp (C + N_c)$ (`not_indepFun_add_of_indepFun`);
   both the causal SCM (`exists_gaussian_piif_three_regimes`) and reverse-noise model
   (`exists_gaussian_piif_reverse_witness`, `gaussian_piif_bound_trichotomy`) satisfy the variance
   trichotomy. Appendix B Lemma 3 treats Bernoulli $Y \in \{-1, +1\}$, while
   Gaussian channel variance monotonicity follows from `toReal_mutualInfoRV_gaussian_add` and
   `toReal_mutualInfoRV_add_le_of_memLp_two_var_le`.
-/

public section

noncomputable section

namespace Papers.arxiv_2512_06154

open Filter InformationTheory MeasureTheory PaperLib.InformationTheory ProbabilityTheory Real Set
  TauCeti.Probability
open scoped ENNReal NNReal Topology

/-! ### 1. Exact Additive Gaussian Channel Mutual Information -/

section GaussianMutualInfoIdentity

private lemma indepFun_fst_snd_prod' {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    (Prod.fst : α × β → α) ⟂ᵢ[μ.prod ν] (Prod.snd : α × β → β) := by
  rw [indepFun_iff_map_prod_eq_prod_map_map measurable_fst.aemeasurable
    measurable_snd.aemeasurable, Measure.map_fst_prod, Measure.map_snd_prod,
    measure_univ, measure_univ, one_smul, one_smul]
  exact Measure.map_id

/-- **Exact real-valued mutual information of an additive Gaussian channel**: if $Y$ and $N$ are
independent under a probability measure $P$ with $P_Y = \mathcal{N}(m_Y, v_Y)$ and
$P_N = \mathcal{N}(0, v_N)$ ($v_N \ne 0$), then
$I_P(Y; Y + N)_{\mathbb{R}} = \frac{1}{2}\log\bigl(1 + \frac{v_Y}{v_N}\bigr)$. -/
theorem toReal_mutualInfoRV_gaussian_add {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y N : Ω → ℝ} {mY : ℝ} {vY vN : ℝ≥0}
    (hY : AEMeasurable Y P) (hN : AEMeasurable N P) (hIndep : Y ⟂ᵢ[P] N)
    (hLawY : P.map Y = gaussianReal mY vY) (hLawN : P.map N = gaussianReal 0 vN)
    (hvN : vN ≠ 0) :
    (mutualInfoRV Y (fun ω ↦ Y ω + N ω) P).toReal =
      2⁻¹ * Real.log (1 + (vY : ℝ) / (vN : ℝ)) := by
  have h2 : MemLp id 2 (P.map Y) := hLawY ▸ memLp_id_gaussianReal 2
  have hpyth := toReal_mutualInfoRV_add_klDiv_gaussianReal_variance hY hN hIndep h2 hLawN hvN
  have hsum : P.map (fun ω ↦ Y ω + N ω) = gaussianReal mY (vY + vN) := by
    have hadd := gaussianReal_add_gaussianReal_of_indepFun hIndep
      (HasLaw.mk hY hLawY) (HasLaw.mk hN hLawN)
    have heq : (fun ω ↦ Y ω + N ω) = Y + N := rfl
    rw [heq]
    simpa only [add_zero] using hadd
  have hv_coe : ((vY : ℝ) + (vN : ℝ)).toNNReal = vY + vN := by
    rw [← NNReal.coe_add, Real.toNNReal_coe]
  rw [hLawY, integral_id_gaussianReal, variance_id_gaussianReal] at hpyth
  rw [hsum, hv_coe, klDiv_self, ENNReal.toReal_zero, add_zero] at hpyth
  exact hpyth

/-- **Finiteness of additive Gaussian mutual information**: when $Y \perp_P N$ with
$P_Y = \mathcal{N}(m_Y, v_Y)$ and $P_N = \mathcal{N}(0, v_N)$ ($v_N \ne 0$),
$I_P(Y; Y + N) < \infty$. -/
theorem mutualInfoRV_gaussian_add_ne_top {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y N : Ω → ℝ} {mY : ℝ} {vY vN : ℝ≥0}
    (hY : AEMeasurable Y P) (hN : AEMeasurable N P) (hIndep : Y ⟂ᵢ[P] N)
    (hLawY : P.map Y = gaussianReal mY vY) (hLawN : P.map N = gaussianReal 0 vN)
    (hvN : vN ≠ 0) :
    mutualInfoRV Y (fun ω ↦ Y ω + N ω) P ≠ ∞ :=
  mutualInfoRV_add_ne_top_of_memLp_two hY hN hIndep
    (hLawY ▸ memLp_id_gaussianReal 2) hLawN hvN

/-- **Exact extended-nonnegative mutual information of an additive Gaussian channel**: if
$Y \perp_P N$ with $P_Y = \mathcal{N}(m_Y, v_Y)$ and $P_N = \mathcal{N}(0, v_N)$ ($v_N \ne 0$), then
$I_P(Y; Y + N) = \mathrm{ofReal}\bigl(\frac{1}{2}\log(1 + v_Y / v_N)\bigr)$. -/
theorem mutualInfoRV_gaussian_add {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y N : Ω → ℝ} {mY : ℝ} {vY vN : ℝ≥0}
    (hY : AEMeasurable Y P) (hN : AEMeasurable N P) (hIndep : Y ⟂ᵢ[P] N)
    (hLawY : P.map Y = gaussianReal mY vY) (hLawN : P.map N = gaussianReal 0 vN)
    (hvN : vN ≠ 0) :
    mutualInfoRV Y (fun ω ↦ Y ω + N ω) P =
      ENNReal.ofReal (2⁻¹ * Real.log (1 + (vY : ℝ) / (vN : ℝ))) := by
  rw [← ENNReal.ofReal_toReal (mutualInfoRV_gaussian_add_ne_top hY hN hIndep hLawY hLawN hvN),
    toReal_mutualInfoRV_gaussian_add hY hN hIndep hLawY hLawN hvN]

end GaussianMutualInfoIdentity

/-! ### 2. Continuous Gaussian and Rademacher-Gaussian FIIF Witnesses -/

section FIIFContinuousWitnesses

/-- Canonical product probability measure $\mathcal{N}(0, v_C) \otimes \mathcal{N}(0, v_N)$ on
$\mathbb{R} \times \mathbb{R}$ realizing the Gaussian FIIF example $Y = C = \omega_1$,
$S = \omega_1 + \omega_2$. -/
def gaussianFIIFJointMeasure (vC vN : ℝ≥0) : Measure (ℝ × ℝ) :=
  (gaussianReal 0 vC).prod (gaussianReal 0 vN)

/-- Definitional unfolding of `gaussianFIIFJointMeasure`. -/
theorem gaussianFIIFJointMeasure_def (vC vN : ℝ≥0) :
    gaussianFIIFJointMeasure vC vN = (gaussianReal 0 vC).prod (gaussianReal 0 vN) := by
  rfl

/-- `gaussianFIIFJointMeasure vC vN` is a Borel probability measure on
$\mathbb{R} \times \mathbb{R}$. -/
instance instIsProbabilityMeasureGaussianFIIFJointMeasure (vC vN : ℝ≥0) :
    IsProbabilityMeasure (gaussianFIIFJointMeasure vC vN) := by
  rw [gaussianFIIFJointMeasure_def]
  infer_instance

/-- Under `gaussianFIIFJointMeasure vC vN`, $Y = C = \mathrm{fst}$ and
$S = \mathrm{fst} + \mathrm{snd}$ satisfy `IsFIIFRVMeas`. -/
theorem gaussianFIIF_isFIIFRVMeas (vC vN : ℝ≥0) :
    IsFIIFRVMeas (Prod.fst : ℝ × ℝ → ℝ) Prod.fst (fun p : ℝ × ℝ ↦ p.1 + p.2)
      (gaussianFIIFJointMeasure vC vN) :=
  isFIIFRVMeas_comp_left id measurable_id measurable_fst.aemeasurable
    (measurable_fst.add measurable_snd).aemeasurable

/-- Under `gaussianFIIFJointMeasure vC vN`, the spurious unique information
$\mathrm{Uni}_P(Y : S \mid C)$ vanishes even though $I(Y; C) = \infty$. -/
theorem gaussianFIIF_brojaUniqueInfoSecondRV (vC vN : ℝ≥0) :
    brojaUniqueInfoSecondRV (Prod.fst : ℝ × ℝ → ℝ) Prod.fst (fun p : ℝ × ℝ ↦ p.1 + p.2)
      (gaussianFIIFJointMeasure vC vN) = 0 := by
  have hP_law : IsProbabilityMeasure
      (jointLaw (Prod.fst : ℝ × ℝ → ℝ) Prod.fst (fun p : ℝ × ℝ ↦ p.1 + p.2)
        (gaussianFIIFJointMeasure vC vN)) := by
    rw [jointLaw_def]
    infer_instance
  have hS : Measurable (fun p : ℝ × ℝ ↦ p.1 + p.2) := by fun_prop
  have hFIIF : IsFIIFMeas
      (jointLaw (Prod.fst : ℝ × ℝ → ℝ) Prod.fst (fun p : ℝ × ℝ ↦ p.1 + p.2)
        (gaussianFIIFJointMeasure vC vN)) :=
    (isFIIFRVMeas_iff_jointLaw measurable_fst.aemeasurable measurable_fst.aemeasurable
      hS.aemeasurable).1 (gaussianFIIF_isFIIFRVMeas vC vN)
  rw [brojaUniqueInfoSecondRV_eq_brojaUniqueInfoSecond_jointLaw measurable_fst.aemeasurable
    measurable_fst.aemeasurable hS.aemeasurable]
  exact brojaUniqueInfoSecond_eq_zero_of_isFIIFMeas hFIIF

/-- Under `gaussianFIIFJointMeasure vC vN` with $v_N \ne 0$, the mutual information
$I_P(Y; S)_{\mathbb{R}}$ equals $\frac{1}{2}\log(1 + v_C / v_N)$. -/
theorem toReal_mutualInfoRV_gaussianFIIF (vC : ℝ≥0) {vN : ℝ≥0} (hvN : vN ≠ 0) :
    (mutualInfoRV (Prod.fst : ℝ × ℝ → ℝ) (fun p : ℝ × ℝ ↦ p.1 + p.2)
        (gaussianFIIFJointMeasure vC vN)).toReal =
      2⁻¹ * Real.log (1 + (vC : ℝ) / (vN : ℝ)) := by
  have hfst : (gaussianFIIFJointMeasure vC vN).map Prod.fst = gaussianReal 0 vC := by
    rw [gaussianFIIFJointMeasure_def, Measure.map_fst_prod, measure_univ, one_smul]
  have hsnd : (gaussianFIIFJointMeasure vC vN).map Prod.snd = gaussianReal 0 vN := by
    rw [gaussianFIIFJointMeasure_def, Measure.map_snd_prod, measure_univ, one_smul]
  have hind : (Prod.fst : ℝ × ℝ → ℝ) ⟂ᵢ[gaussianFIIFJointMeasure vC vN] Prod.snd := by
    rw [gaussianFIIFJointMeasure_def]
    exact indepFun_fst_snd_prod' (gaussianReal 0 vC) (gaussianReal 0 vN)
  exact toReal_mutualInfoRV_gaussian_add measurable_fst.aemeasurable
    measurable_snd.aemeasurable hind hfst hsnd hvN

/-- **Infinite self-mutual information of a non-degenerate Gaussian random variable**: if
$C \sim \mathcal{N}(m_C, v_C)$ under a probability measure $P$ with $v_C \ne 0$, then
$I_P(C; C) = \infty$. This backs the `main.tex:279` FIIF remark where
$Y = C \sim \mathcal{N}(0, v_C)$ has $I(Y; C) = \infty$ while
$\mathrm{Red}(Y : C, S) = I(Y; S) - \mathrm{Uni}(Y : S \mid C) = I(Y; S)$ remains finite. -/
theorem mutualInfoRV_self_gaussianReal_eq_top {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {C : Ω → ℝ} {mC : ℝ} {vC : ℝ≥0}
    (hC : AEMeasurable C P) (hLawC : P.map C = gaussianReal mC vC) (hvC : vC ≠ 0) :
    mutualInfoRV C C P = ∞ := by
  let ρ : Measure (ℝ × ℝ) := P.map fun ω ↦ (C ω, C ω)
  have hfst : ρ.fst = gaussianReal mC vC := by
    rw [Measure.fst_map_prodMk₀ hC hC, hLawC]
  have hsnd : ρ.snd = gaussianReal mC vC := by
    rw [Measure.snd_map_prodMk₀ hC hC, hLawC]
  let D : Set (ℝ × ℝ) := Set.diagonal ℝ
  have hD : MeasurableSet D := isClosed_diagonal.measurableSet
  have hρD : ρ D = 1 := by
    dsimp only [ρ]
    rw [Measure.map_apply_of_aemeasurable (hC.prodMk hC) hD]
    have hpre : (fun ω ↦ (C ω, C ω)) ⁻¹' D = Set.univ := by
      ext ω
      simp [D]
    rw [hpre, measure_univ]
  have hprodD : (ρ.fst.prod ρ.snd) D = 0 := by
    rw [hfst, hsnd, Measure.prod_apply hD]
    have _ : NullSingletonClass (gaussianReal mC vC) := nullSingletonClass_gaussianReal hvC
    have hzero : ∀ x : ℝ, gaussianReal mC vC (Prod.mk x ⁻¹' D) = 0 := fun x ↦ by
      have hpre : Prod.mk x ⁻¹' D = {x} := by
        ext y
        simp [D, eq_comm]
      rw [hpre, measure_singleton]
    simp [hzero]
  have hnot_ac : ¬ ρ ≪ ρ.fst.prod ρ.snd := fun hac ↦ by
    have h0 := hac hprodD
    rw [hρD] at h0
    exact one_ne_zero h0
  rw [mutualInfoRV_def, mutualInfo_def]
  exact klDiv_of_not_ac hnot_ac

/-- **Continuous Gaussian FIIF witness** (Lemma 1 example, `main.tex:279`): for any nonzero
variances $v_C, v_N \ne 0$, taking $Y = C = \omega_1 \sim \mathcal{N}(0, v_C)$,
$N = \omega_2 \sim \mathcal{N}(0, v_N)$ independent of $Y$, and $S = C + N$ satisfies
`IsFIIFRVMeas Y C S P`, $\mathrm{Uni}_P(Y : S \mid C) = 0$,
$I_P(Y; S)_{\mathbb{R}} = \frac{1}{2}\log(1 + v_C / v_N) > 0$, and positive redundant information
$I_P(Y; S)_{\mathbb{R}} - \mathrm{Uni}_P(Y : S \mid C) = \frac{1}{2}\log(1 + v_C / v_N) > 0$.
Note that for continuous $Y = C \sim \mathcal{N}(0, v_C)$, $I(Y; C) = \infty$
(`mutualInfoRV_self_gaussianReal_eq_top`), whereas `main.tex:279` evaluates redundancy via
$\mathrm{Red}(Y : C, S) = I(Y; S) - \mathrm{Uni}(Y : S \mid C) = I(Y; S)$. -/
theorem exists_gaussian_fiif_witness {vC vN : ℝ≥0} (hvC : vC ≠ 0) (hvN : vN ≠ 0) :
    let P := gaussianFIIFJointMeasure vC vN
    let Y : ℝ × ℝ → ℝ := Prod.fst
    let C : ℝ × ℝ → ℝ := Prod.fst
    let N : ℝ × ℝ → ℝ := Prod.snd
    let S : ℝ × ℝ → ℝ := fun p ↦ p.1 + p.2
    N ⟂ᵢ[P] Y ∧ P.map C = gaussianReal 0 vC ∧ P.map N = gaussianReal 0 vN ∧
      (∀ ω, Y ω = C ω) ∧ (∀ ω, S ω = C ω + N ω) ∧
      IsFIIFRVMeas Y C S P ∧
      brojaUniqueInfoSecondRV Y C S P = 0 ∧
      (mutualInfoRV Y S P).toReal = 2⁻¹ * Real.log (1 + (vC : ℝ) / (vN : ℝ)) ∧
      (mutualInfoRV Y S P).toReal - brojaUniqueInfoSecondRV Y C S P =
        2⁻¹ * Real.log (1 + (vC : ℝ) / (vN : ℝ)) ∧
      0 < (mutualInfoRV Y S P).toReal - brojaUniqueInfoSecondRV Y C S P := by
  dsimp only
  have hfst : (gaussianFIIFJointMeasure vC vN).map Prod.fst = gaussianReal 0 vC := by
    rw [gaussianFIIFJointMeasure_def, Measure.map_fst_prod, measure_univ, one_smul]
  have hsnd : (gaussianFIIFJointMeasure vC vN).map Prod.snd = gaussianReal 0 vN := by
    rw [gaussianFIIFJointMeasure_def, Measure.map_snd_prod, measure_univ, one_smul]
  have hind : (Prod.snd : ℝ × ℝ → ℝ) ⟂ᵢ[gaussianFIIFJointMeasure vC vN] Prod.fst := by
    rw [gaussianFIIFJointMeasure_def]
    exact (indepFun_fst_snd_prod' (gaussianReal 0 vC) (gaussianReal 0 vN)).symm
  have hU2 := gaussianFIIF_brojaUniqueInfoSecondRV vC vN
  have hmi := toReal_mutualInfoRV_gaussianFIIF vC hvN
  have hvC_pos : (0 : ℝ) < vC := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hvC)
  have hvN_pos : (0 : ℝ) < vN := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hvN)
  have hpos : 0 < 2⁻¹ * Real.log (1 + (vC : ℝ) / (vN : ℝ)) :=
    mul_pos (by positivity) (Real.log_pos (by linarith [div_pos hvC_pos hvN_pos]))
  refine ⟨hind, hfst, hsnd, fun _ ↦ rfl, fun _ ↦ rfl, gaussianFIIF_isFIIFRVMeas vC vN,
    hU2, hmi, ?_, ?_⟩
  · rw [hmi, hU2, sub_zero]
  · rw [hmi, hU2, sub_zero]
    exact hpos

/-- **Rademacher-Gaussian FIIF witness**: on `noisyFeatureJointMeasure σ` ($\sigma \ne 0$) with
Rademacher label $Y = C = \mathrm{fst}$ and noisy spurious feature
$S = \mathrm{fst} + \mathrm{snd}$,
$I_P(Y; (C, S)) < \infty$ holds alongside `IsFIIFRVMeas Y C S P`, giving every conclusion of
`lemma1_fiif_meas_rv`: $\mathrm{Uni}_P(Y : S \mid C) = 0$,
$0 < \mathrm{Red}_P(Y : C, S) = I_P(Y; S)_{\mathbb{R}}$, and $\mathrm{Syn}_P(Y : C, S) = 0$. -/
theorem rademacherGaussianFIIFWitness {σ : ℝ} (hσ : σ ≠ 0) :
    let P := noisyFeatureJointMeasure σ
    let Y : ℝ × ℝ → ℝ := Prod.fst
    let C : ℝ × ℝ → ℝ := Prod.fst
    let S : ℝ × ℝ → ℝ := fun p ↦ p.1 + p.2
    mutualInfoRV Y (fun p ↦ (C p, S p)) P ≠ ∞ ∧
      IsFIIFRVMeas Y C S P ∧
      brojaUniqueInfoSecondRV Y C S P = 0 ∧
      brojaRedundantInfoRV Y C S P = (mutualInfoRV Y S P).toReal ∧
      0 < brojaRedundantInfoRV Y C S P ∧
      brojaSynergyInfoRV Y C S P = 0 := by
  dsimp only
  obtain ⟨hfst, hsnd, hindep⟩ := noisyFeatureJointMeasure_marginals_and_indepFun σ
  have hfin : mutualInfoRV (Prod.fst : ℝ × ℝ → ℝ) (fun p : ℝ × ℝ ↦ (p.1, p.1 + p.2))
      (noisyFeatureJointMeasure σ) ≠ ∞ :=
    mutualInfoRV_ne_top_of_map_eq_rademacherMeasure hfst
      (measurable_fst.prodMk (measurable_fst.add measurable_snd)).aemeasurable
  have hFIIF : IsFIIFRVMeas (Prod.fst : ℝ × ℝ → ℝ) Prod.fst (fun p : ℝ × ℝ ↦ p.1 + p.2)
      (noisyFeatureJointMeasure σ) :=
    isFIIFRVMeas_comp_left id measurable_id measurable_fst.aemeasurable
      (measurable_fst.add measurable_snd).aemeasurable
  obtain ⟨hU2, hRed, hSyn⟩ := lemma1_fiif_meas_rv measurable_fst.aemeasurable
    measurable_fst.aemeasurable (measurable_fst.add measurable_snd).aemeasurable hfin hFIIF
  have hpos_bits := noisy_feature_mutualInfoRVBase2_pos measurable_fst.aemeasurable
    measurable_snd.aemeasurable hindep hfst hsnd hσ
  have hpos_nats : 0 < (mutualInfoRV (Prod.fst : ℝ × ℝ → ℝ) (fun p : ℝ × ℝ ↦ p.1 + p.2)
      (noisyFeatureJointMeasure σ)).toReal := by
    rw [mutualInfoRVBase2_def] at hpos_bits
    exact (div_pos_iff_of_pos_right (Real.log_pos one_lt_two)).1 hpos_bits
  exact ⟨hfin, hFIIF, hU2, hRed, hRed ▸ hpos_nats, hSyn⟩

end FIIFContinuousWitnesses

/-! ### 3. Lemma 2 Independence Remark -/

section Lemma2IndependenceRemark

/-- **Additive noise cannot be independent of the noisy sum**: if $C \perp_P N$ are
square-integrable real random variables with $\mathrm{Var}[N; P] \ne 0$, then
$\neg\bigl(N \perp_P (C + N)\bigr)$. -/
theorem not_indepFun_add_of_indepFun {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {C N : Ω → ℝ} (hC : MemLp C 2 P) (hN : MemLp N 2 P) (hInd : C ⟂ᵢ[P] N)
    (hVar : Var[N; P] ≠ 0) :
    ¬ (N ⟂ᵢ[P] fun ω ↦ C ω + N ω) := by
  intro hN_add
  have hsum : Var[C + N; P] = Var[C; P] + Var[N; P] := hInd.variance_add hC hN
  have hInd_neg : (fun ω ↦ C ω + N ω) ⟂ᵢ[P] (-N) :=
    (hN_add.comp measurable_neg measurable_id).symm
  have hsum2 : Var[(C + N) + (-N); P] = Var[C + N; P] + Var[-N; P] :=
    hInd_neg.variance_add (hC.add hN) hN.neg
  have hCeq : (C + N) + (-N) = C := by
    ext ω
    simp [Pi.add_apply, Pi.neg_apply]
  rw [hCeq, hsum, variance_neg] at hsum2
  exact hVar (by linarith)

/-- **Gaussian specialization of `not_indepFun_add_of_indepFun`**: independent Gaussian variables
$C \sim \mathcal{N}(m_C, v_C)$ and $N \sim \mathcal{N}(m_N, v_N)$ with $v_N \ne 0$ satisfy
$\neg\bigl(N \perp_P (C + N)\bigr)$. -/
theorem not_indepFun_add_of_indepFun_gaussianReal {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {C N : Ω → ℝ} {mC mN : ℝ} {vC vN : ℝ≥0}
    (hC : AEMeasurable C P) (hN : AEMeasurable N P) (hInd : C ⟂ᵢ[P] N)
    (hLawC : P.map C = gaussianReal mC vC) (hLawN : P.map N = gaussianReal mN vN)
    (hvN : vN ≠ 0) :
    ¬ (N ⟂ᵢ[P] fun ω ↦ C ω + N ω) := by
  have hC2 : MemLp C 2 P :=
    (memLp_map_measure_iff measurable_id.aestronglyMeasurable hC).1
      (hLawC ▸ memLp_id_gaussianReal 2)
  have hN2 : MemLp N 2 P :=
    (memLp_map_measure_iff measurable_id.aestronglyMeasurable hN).1
      (hLawN ▸ memLp_id_gaussianReal 2)
  have hVar : Var[N; P] ≠ 0 := by
    rw [← variance_id_map hN, hLawN, variance_id_gaussianReal]
    exact NNReal.coe_ne_zero.mpr hvN
  exact not_indepFun_add_of_indepFun hC2 hN2 hInd hVar

end Lemma2IndependenceRemark

/-! ### 4. Continuous Gaussian PIIF Exact CMI, Three Regimes, and Reverse-Noise Witness -/

section GaussianPIIFExamples

private lemma mutualInfo_map_prodCongr {α β γ δ : Type*}
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ] [MeasurableSpace δ]
    (ρ : Measure (α × β)) [IsProbabilityMeasure ρ] (e₁ : α ≃ᵐ γ) (e₂ : β ≃ᵐ δ) :
    mutualInfo (ρ.map (Prod.map e₁ e₂)) = mutualInfo ρ := by
  refine le_antisymm (mutualInfo_map_prodMap_le ρ e₁.measurable e₂.measurable) ?_
  have hback : (ρ.map (Prod.map e₁ e₂)).map (Prod.map e₁.symm e₂.symm) = ρ := by
    rw [Measure.map_map (e₁.symm.measurable.prodMap e₂.symm.measurable)
      (e₁.measurable.prodMap e₂.measurable)]
    have hid : Prod.map (⇑e₁.symm) (⇑e₂.symm) ∘ Prod.map (⇑e₁) (⇑e₂) = id := by
      ext ⟨a, b⟩ <;> simp
    rw [hid, Measure.map_id]
  have hle := mutualInfo_map_prodMap_le (ρ.map (Prod.map e₁ e₂))
    e₁.symm.measurable e₂.symm.measurable
  rwa [hback] at hle

/-- Canonical product probability measure
$\mathcal{N}(0, v_C) \otimes (\mathcal{N}(0, v_{N_c}) \otimes \mathcal{N}(0, v_{N_s}))$ on
$\mathbb{R} \times (\mathbb{R} \times \mathbb{R})$ realizing a genuine continuous Gaussian PIIF
model with $C = \omega_1$, $Y = \omega_1 + \omega_{2,1}$, and
$S = \omega_1 + \omega_{2,1} + \omega_{2,2}$. -/
def gaussianPIIFJointMeasure (vC vNc vNs : ℝ≥0) : Measure (ℝ × (ℝ × ℝ)) :=
  (gaussianReal 0 vC).prod ((gaussianReal 0 vNc).prod (gaussianReal 0 vNs))

/-- Definitional unfolding of `gaussianPIIFJointMeasure`. -/
theorem gaussianPIIFJointMeasure_def (vC vNc vNs : ℝ≥0) :
    gaussianPIIFJointMeasure vC vNc vNs =
      (gaussianReal 0 vC).prod ((gaussianReal 0 vNc).prod (gaussianReal 0 vNs)) := by
  rfl

/-- `gaussianPIIFJointMeasure vC vNc vNs` is a Borel probability measure on
$\mathbb{R} \times (\mathbb{R} \times \mathbb{R})$. -/
instance instIsProbabilityMeasureGaussianPIIFJointMeasure (vC vNc vNs : ℝ≥0) :
    IsProbabilityMeasure (gaussianPIIFJointMeasure vC vNc vNs) := by
  rw [gaussianPIIFJointMeasure_def]
  infer_instance

private lemma gaussianPIIF_C_law (vC vNc vNs : ℝ≥0) :
    (gaussianPIIFJointMeasure vC vNc vNs).map (fun ω ↦ ω.1) = gaussianReal 0 vC := by
  rw [gaussianPIIFJointMeasure_def, Measure.map_fst_prod, measure_univ, one_smul]

private lemma gaussianPIIF_Nc_law (vC vNc vNs : ℝ≥0) :
    (gaussianPIIFJointMeasure vC vNc vNs).map (fun ω ↦ ω.2.1) = gaussianReal 0 vNc := by
  have hcomp : (fun ω : ℝ × ℝ × ℝ ↦ ω.2.1) = Prod.fst ∘ Prod.snd := rfl
  rw [gaussianPIIFJointMeasure_def, hcomp, ← Measure.map_map measurable_fst measurable_snd,
    Measure.map_snd_prod, measure_univ, one_smul, Measure.map_fst_prod, measure_univ, one_smul]

private lemma gaussianPIIF_Ns_law (vC vNc vNs : ℝ≥0) :
    (gaussianPIIFJointMeasure vC vNc vNs).map (fun ω ↦ ω.2.2) = gaussianReal 0 vNs := by
  have hcomp : (fun ω : ℝ × ℝ × ℝ ↦ ω.2.2) = Prod.snd ∘ Prod.snd := rfl
  rw [gaussianPIIFJointMeasure_def, hcomp, ← Measure.map_map measurable_snd measurable_snd,
    Measure.map_snd_prod, measure_univ, one_smul, Measure.map_snd_prod, measure_univ, one_smul]

private lemma gaussianPIIF_indep_C_Nc (vC vNc vNs : ℝ≥0) :
    (fun ω : ℝ × ℝ × ℝ ↦ ω.1) ⟂ᵢ[gaussianPIIFJointMeasure vC vNc vNs] (fun ω ↦ ω.2.1) := by
  rw [gaussianPIIFJointMeasure_def]
  exact (indepFun_fst_snd_prod' (gaussianReal 0 vC)
    ((gaussianReal 0 vNc).prod (gaussianReal 0 vNs))).comp measurable_id measurable_fst

private lemma gaussianPIIF_indep_Y_Ns (vC vNc vNs : ℝ≥0) :
    (fun ω : ℝ × ℝ × ℝ ↦ ω.1 + ω.2.1) ⟂ᵢ[gaussianPIIFJointMeasure vC vNc vNs]
      (fun ω ↦ ω.2.2) := by
  let P := gaussianPIIFJointMeasure vC vNc vNs
  let P3 : Measure ((ℝ × ℝ) × ℝ) :=
    ((gaussianReal 0 vC).prod (gaussianReal 0 vNc)).prod (gaussianReal 0 vNs)
  let e := (MeasurableEquiv.prodAssoc (α := ℝ) (β := ℝ) (γ := ℝ)).symm
  let addFn : ℝ × ℝ → ℝ := fun p ↦ p.1 + p.2
  have haddFn : Measurable addFn := measurable_fst.add measurable_snd
  have h_assoc : P3.map (MeasurableEquiv.prodAssoc (α := ℝ) (β := ℝ) (γ := ℝ)) = P :=
    Measure.prodAssoc_prod
  have h_symm : P.map e = P3 := by
    rw [← h_assoc, MeasurableEquiv.map_symm_map]
  let Y : ℝ × ℝ × ℝ → ℝ := fun ω ↦ ω.1 + ω.2.1
  let Ns : ℝ × ℝ × ℝ → ℝ := fun ω ↦ ω.2.2
  have hYm : Measurable Y := measurable_fst.add measurable_snd.fst
  have hNsm : Measurable Ns := measurable_snd.snd
  have hmap_pair : P.map (fun ω ↦ (Y ω, Ns ω)) =
      (((gaussianReal 0 vC).prod (gaussianReal 0 vNc)).map addFn).prod (gaussianReal 0 vNs) := by
    have hcomp : (fun ω : ℝ × ℝ × ℝ ↦ (Y ω, Ns ω)) = (Prod.map addFn id) ∘ e := rfl
    rw [hcomp, ← Measure.map_map (haddFn.prodMap measurable_id) e.measurable, h_symm]
    dsimp only [P3]
    rw [← Measure.map_prod_map _ _ haddFn measurable_id, Measure.map_id]
  have hmap_Y : P.map Y = ((gaussianReal 0 vC).prod (gaussianReal 0 vNc)).map addFn := by
    have hcomp : Y = (addFn ∘ Prod.fst) ∘ e := rfl
    rw [hcomp, ← Measure.map_map (haddFn.comp measurable_fst) e.measurable, h_symm,
      ← Measure.map_map haddFn measurable_fst]
    dsimp only [P3]
    rw [Measure.map_fst_prod, measure_univ, one_smul]
  have hmap_Ns : P.map Ns = gaussianReal 0 vNs := gaussianPIIF_Ns_law vC vNc vNs
  exact (indepFun_iff_map_prod_eq_prod_map_map hYm.aemeasurable hNsm.aemeasurable).2
    (by rw [hmap_Y, hmap_Ns, hmap_pair])

private lemma gaussianPIIF_Y_law (vC vNc vNs : ℝ≥0) :
    (gaussianPIIFJointMeasure vC vNc vNs).map (fun ω ↦ ω.1 + ω.2.1) =
      gaussianReal 0 (vC + vNc) := by
  have hadd := gaussianReal_add_gaussianReal_of_indepFun (gaussianPIIF_indep_C_Nc vC vNc vNs)
    (HasLaw.mk measurable_fst.aemeasurable (gaussianPIIF_C_law vC vNc vNs))
    (HasLaw.mk measurable_snd.fst.aemeasurable (gaussianPIIF_Nc_law vC vNc vNs))
  have heq : (fun ω : ℝ × ℝ × ℝ ↦ ω.1 + ω.2.1) = (fun ω ↦ ω.1) + (fun ω ↦ ω.2.1) := rfl
  rw [heq]
  simpa only [zero_add] using hadd

/-- **Exact conditional mutual information of the continuous Gaussian PIIF model**: under
`gaussianPIIFJointMeasure vC vNc vNs` with $v_{N_s} \ne 0$,
$I_P(Y; S \mid C) = \mathrm{ofReal}\bigl(\frac{1}{2}\log(1 + v_{N_c} / v_{N_s})\bigr)$. -/
theorem condMutualInfoRV_gaussianPIIF (vC vNc : ℝ≥0) {vNs : ℝ≥0} (hvNs : vNs ≠ 0) :
    condMutualInfoRV (fun ω : ℝ × ℝ × ℝ ↦ ω.1 + ω.2.1)
        (fun ω ↦ ω.1 + ω.2.1 + ω.2.2) (fun ω ↦ ω.1)
        (gaussianPIIFJointMeasure vC vNc vNs) =
      ENNReal.ofReal (2⁻¹ * Real.log (1 + (vNc : ℝ) / (vNs : ℝ))) := by
  let P := gaussianPIIFJointMeasure vC vNc vNs
  let ν : Measure (ℝ × ℝ) := (gaussianReal 0 vNc).prod (gaussianReal 0 vNs)
  let f : ℝ × (ℝ × ℝ) → ℝ × ℝ := fun q ↦ (q.1 + q.2.1, q.1 + q.2.1 + q.2.2)
  have hf : Measurable f :=
    (measurable_fst.add measurable_snd.fst).prodMk
      ((measurable_fst.add measurable_snd.fst).add measurable_snd.snd)
  let κ : Kernel ℝ (ℝ × ℝ) :=
    (Kernel.id.prod (Kernel.const ℝ ν)).map f
  let ψ : ℝ × (ℝ × ℝ) → ℝ × (ℝ × ℝ) :=
    fun ω ↦ (ω.1, (ω.1 + ω.2.1, ω.1 + ω.2.1 + ω.2.2))
  have hψ : Measurable ψ := by fun_prop
  let ρ : Measure (ℝ × (ℝ × ℝ)) := P.map ψ
  have _ : IsProbabilityMeasure ρ :=
    ⟨by rw [Measure.map_apply hψ MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hfst : ρ.fst = gaussianReal 0 vC := by
    dsimp only [ρ]
    rw [Measure.fst, Measure.map_map measurable_fst hψ]
    exact gaussianPIIF_C_law vC vNc vNs
  have hκ_apply (c : ℝ) : κ c = ν.map (fun p : ℝ × ℝ ↦ (c + p.1, c + p.1 + p.2)) := by
    dsimp only [κ]
    rw [Kernel.map_apply _ hf, Kernel.prod_apply, Kernel.id_apply, Kernel.const_apply]
    ext s hs
    rw [Measure.map_apply hf hs, Measure.map_apply (by fun_prop) hs,
      Measure.prod_apply (hf hs), lintegral_dirac' _ (measurable_measure_prodMk_left (hf hs))]
    rfl
  have hcomp : ρ = ρ.fst ⊗ₘ κ := by
    rw [hfst]
    dsimp only [ρ, P, gaussianPIIFJointMeasure]
    ext u hu
    rw [Measure.map_apply hψ hu, Measure.prod_apply (hψ hu), Measure.compProd_apply hu]
    refine lintegral_congr fun c ↦ ?_
    rw [hκ_apply c, Measure.map_apply (by fun_prop) (measurable_prodMk_left hu)]
    rfl
  have hae := eq_condKernel_of_measure_eq_compProd κ hcomp
  let μ₀ : Measure (ℝ × ℝ) := ν.map (fun p : ℝ × ℝ ↦ (p.1, p.1 + p.2))
  have hμ₀_prob : IsProbabilityMeasure μ₀ :=
    ⟨by rw [Measure.map_apply (by fun_prop) MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hκ_mi (c : ℝ) : mutualInfo (κ c) = mutualInfo μ₀ := by
    let e := MeasurableEquiv.addLeft c
    have hmap_eq : κ c = μ₀.map (Prod.map e e) := by
      rw [hκ_apply c]
      dsimp only [μ₀]
      rw [Measure.map_map (e.measurable.prodMap e.measurable) (by fun_prop)]
      congr 1
      ext p <;> simp [e, add_assoc]
    rw [hmap_eq]
    exact mutualInfo_map_prodCongr μ₀ e e
  have hμ₀_val :
      mutualInfo μ₀ = ENNReal.ofReal (2⁻¹ * Real.log (1 + (vNc : ℝ) / (vNs : ℝ))) := by
    have hfst_ν : ν.map Prod.fst = gaussianReal 0 vNc := by
      rw [Measure.map_fst_prod, measure_univ, one_smul]
    have hsnd_ν : ν.map Prod.snd = gaussianReal 0 vNs := by
      rw [Measure.map_snd_prod, measure_univ, one_smul]
    have hind_ν : (Prod.fst : ℝ × ℝ → ℝ) ⟂ᵢ[ν] Prod.snd :=
      indepFun_fst_snd_prod' (gaussianReal 0 vNc) (gaussianReal 0 vNs)
    dsimp only [μ₀]
    rw [← mutualInfoRV_def]
    exact mutualInfoRV_gaussian_add measurable_fst.aemeasurable measurable_snd.aemeasurable
      hind_ν hfst_ν hsnd_ν hvNs
  rw [condMutualInfoRV_def]
  change ∫⁻ c, mutualInfo (ρ.condKernel c) ∂ρ.fst = _
  rw [lintegral_congr_ae (hae.mono fun c hc ↦ by rw [← hc, hκ_mi c, hμ₀_val])]
  rw [lintegral_const, measure_univ, mul_one]

/-- Under `gaussianPIIFJointMeasure vC vNc vNs`, whenever $v_{N_c} \ne 0$ and $v_{N_s} \ne 0$,
`IsPIIFRVMeas Y C S P` holds strictly. -/
theorem isPIIFRVMeas_gaussianPIIF (vC : ℝ≥0) {vNc vNs : ℝ≥0} (hvNc : vNc ≠ 0) (hvNs : vNs ≠ 0) :
    IsPIIFRVMeas (fun ω : ℝ × ℝ × ℝ ↦ ω.1 + ω.2.1) (fun ω ↦ ω.1)
      (fun ω ↦ ω.1 + ω.2.1 + ω.2.2) (gaussianPIIFJointMeasure vC vNc vNs) := by
  rw [isPIIFRVMeas_iff, condMutualInfoRV_gaussianPIIF vC vNc hvNs, ENNReal.ofReal_pos]
  have hvNc_pos : (0 : ℝ) < vNc := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hvNc)
  have hvNs_pos : (0 : ℝ) < vNs := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hvNs)
  exact mul_pos (by positivity) (Real.log_pos (by linarith [div_pos hvNc_pos hvNs_pos]))

/-- Exact first marginal mutual information $I_P(Y; C)$ for `gaussianPIIFJointMeasure`. -/
theorem mutualInfoRV_gaussianPIIF_first (vC : ℝ≥0) {vNc : ℝ≥0} (vNs : ℝ≥0) (hvNc : vNc ≠ 0) :
    mutualInfoRV (fun ω : ℝ × ℝ × ℝ ↦ ω.1 + ω.2.1) (fun ω ↦ ω.1)
        (gaussianPIIFJointMeasure vC vNc vNs) =
      ENNReal.ofReal (2⁻¹ * Real.log (1 + (vC : ℝ) / (vNc : ℝ))) := by
  let C : ℝ × ℝ × ℝ → ℝ := fun ω ↦ ω.1
  let Nc : ℝ × ℝ × ℝ → ℝ := fun ω ↦ ω.2.1
  have hC : Measurable C := by fun_prop
  have hNc : Measurable Nc := by fun_prop
  exact (mutualInfoRV_comm (P := gaussianPIIFJointMeasure vC vNc vNs)
    (hC.add hNc).aemeasurable hC.aemeasurable).trans
    (mutualInfoRV_gaussian_add hC.aemeasurable hNc.aemeasurable
      (gaussianPIIF_indep_C_Nc vC vNc vNs) (gaussianPIIF_C_law vC vNc vNs)
      (gaussianPIIF_Nc_law vC vNc vNs) hvNc)

/-- Real-valued first marginal mutual information $I_P(Y; C)_{\mathbb{R}}$ for
`gaussianPIIFJointMeasure`. -/
theorem toReal_mutualInfoRV_gaussianPIIF_first (vC : ℝ≥0) {vNc : ℝ≥0} (vNs : ℝ≥0)
    (hvNc : vNc ≠ 0) :
    (mutualInfoRV (fun ω : ℝ × ℝ × ℝ ↦ ω.1 + ω.2.1) (fun ω ↦ ω.1)
        (gaussianPIIFJointMeasure vC vNc vNs)).toReal =
      2⁻¹ * Real.log (1 + (vC : ℝ) / (vNc : ℝ)) := by
  rw [mutualInfoRV_gaussianPIIF_first vC vNs hvNc, ENNReal.toReal_ofReal]
  have hvNc_pos : (0 : ℝ) < vNc := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hvNc)
  exact mul_nonneg (by positivity)
    (Real.log_nonneg (by linarith [div_nonneg (NNReal.coe_nonneg vC) hvNc_pos.le]))

/-- Finiteness of $I_P(Y; C)$ for `gaussianPIIFJointMeasure`. -/
theorem mutualInfoRV_gaussianPIIF_first_ne_top (vC : ℝ≥0) {vNc : ℝ≥0} (vNs : ℝ≥0)
    (hvNc : vNc ≠ 0) :
    mutualInfoRV (fun ω : ℝ × ℝ × ℝ ↦ ω.1 + ω.2.1) (fun ω ↦ ω.1)
        (gaussianPIIFJointMeasure vC vNc vNs) ≠ ∞ := by
  rw [mutualInfoRV_gaussianPIIF_first vC vNs hvNc]
  exact ENNReal.ofReal_ne_top

/-- Exact second marginal mutual information $I_P(Y; S)$ for `gaussianPIIFJointMeasure`. -/
theorem mutualInfoRV_gaussianPIIF_second (vC vNc : ℝ≥0) {vNs : ℝ≥0} (hvNs : vNs ≠ 0) :
    mutualInfoRV (fun ω : ℝ × ℝ × ℝ ↦ ω.1 + ω.2.1)
        (fun ω ↦ ω.1 + ω.2.1 + ω.2.2) (gaussianPIIFJointMeasure vC vNc vNs) =
      ENNReal.ofReal (2⁻¹ * Real.log (1 + ((vC : ℝ) + (vNc : ℝ)) / (vNs : ℝ))) := by
  let Y : ℝ × ℝ × ℝ → ℝ := fun ω ↦ ω.1 + ω.2.1
  let Ns : ℝ × ℝ × ℝ → ℝ := fun ω ↦ ω.2.2
  have hY : Measurable Y := by fun_prop
  have hNs : Measurable Ns := by fun_prop
  have hmi := mutualInfoRV_gaussian_add hY.aemeasurable hNs.aemeasurable
    (gaussianPIIF_indep_Y_Ns vC vNc vNs) (gaussianPIIF_Y_law vC vNc vNs)
    (gaussianPIIF_Ns_law vC vNc vNs) hvNs
  simpa only [NNReal.coe_add] using hmi

/-- Real-valued second marginal mutual information $I_P(Y; S)_{\mathbb{R}}$ for
`gaussianPIIFJointMeasure`. -/
theorem toReal_mutualInfoRV_gaussianPIIF_second (vC vNc : ℝ≥0) {vNs : ℝ≥0} (hvNs : vNs ≠ 0) :
    (mutualInfoRV (fun ω : ℝ × ℝ × ℝ ↦ ω.1 + ω.2.1)
        (fun ω ↦ ω.1 + ω.2.1 + ω.2.2) (gaussianPIIFJointMeasure vC vNc vNs)).toReal =
      2⁻¹ * Real.log (1 + ((vC : ℝ) + (vNc : ℝ)) / (vNs : ℝ)) := by
  rw [mutualInfoRV_gaussianPIIF_second vC vNc hvNs, ENNReal.toReal_ofReal]
  have hvNs_pos : (0 : ℝ) < vNs := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hvNs)
  exact mul_nonneg (by positivity)
    (Real.log_nonneg (by
      linarith [div_nonneg (add_nonneg (NNReal.coe_nonneg vC) (NNReal.coe_nonneg vNc))
        hvNs_pos.le]))

/-- Finiteness of $I_P(Y; S)$ for `gaussianPIIFJointMeasure`. -/
theorem mutualInfoRV_gaussianPIIF_second_ne_top (vC vNc : ℝ≥0) {vNs : ℝ≥0} (hvNs : vNs ≠ 0) :
    mutualInfoRV (fun ω : ℝ × ℝ × ℝ ↦ ω.1 + ω.2.1)
        (fun ω ↦ ω.1 + ω.2.1 + ω.2.2) (gaussianPIIFJointMeasure vC vNc vNs) ≠ ∞ := by
  rw [mutualInfoRV_gaussianPIIF_second vC vNc hvNs]
  exact ENNReal.ofReal_ne_top

/-- **Continuous Gaussian realization of all three PIIF regimes (Lemma 2, `main.tex:284-290`)**:
there exist continuous Gaussian probability distributions on $\mathbb{R}^3$
satisfying `IsPIIFRVMeas Y C S P` ($I_P(Y; S \mid C) > 0$) that realize:
(i) $I_P(Y; C) < I_P(Y; S)$ and $\mathrm{Uni}_P(Y : C \mid S) < \mathrm{Uni}_P(Y : S \mid C)$
at $(v_C, v_{N_c}, v_{N_s}) = (1, 1, 1)$;
(ii) $I_P(Y; S) = I_P(Y; C)$ and $\mathrm{Uni}_P(Y : S \mid C) = \mathrm{Uni}_P(Y : C \mid S)$
at $(v_C, v_{N_c}, v_{N_s}) = (1, 1, 2)$;
(iii) $I_P(Y; S) < I_P(Y; C)$ and $\mathrm{Uni}_P(Y : S \mid C) < \mathrm{Uni}_P(Y : C \mid S)$
at $(v_C, v_{N_c}, v_{N_s}) = (2, 1, 4)$. -/
theorem exists_gaussian_piif_three_regimes :
    (∃ (P : Measure (ℝ × ℝ × ℝ)) (_ : IsProbabilityMeasure P) (Y C S : ℝ × ℝ × ℝ → ℝ)
      (_ : Measurable Y) (_ : Measurable C) (_ : Measurable S),
      IsPIIFRVMeas Y C S P ∧
        (mutualInfoRV Y C P).toReal < (mutualInfoRV Y S P).toReal ∧
        brojaUniqueInfoRV Y C S P < brojaUniqueInfoSecondRV Y C S P) ∧
    (∃ (P : Measure (ℝ × ℝ × ℝ)) (_ : IsProbabilityMeasure P) (Y C S : ℝ × ℝ × ℝ → ℝ)
      (_ : Measurable Y) (_ : Measurable C) (_ : Measurable S),
      IsPIIFRVMeas Y C S P ∧
        (mutualInfoRV Y S P).toReal = (mutualInfoRV Y C P).toReal ∧
        brojaUniqueInfoSecondRV Y C S P = brojaUniqueInfoRV Y C S P) ∧
    (∃ (P : Measure (ℝ × ℝ × ℝ)) (_ : IsProbabilityMeasure P) (Y C S : ℝ × ℝ × ℝ → ℝ)
      (_ : Measurable Y) (_ : Measurable C) (_ : Measurable S),
      IsPIIFRVMeas Y C S P ∧
        (mutualInfoRV Y S P).toReal < (mutualInfoRV Y C P).toReal ∧
        brojaUniqueInfoSecondRV Y C S P < brojaUniqueInfoRV Y C S P) := by
  let Y : ℝ × ℝ × ℝ → ℝ := fun ω ↦ ω.1 + ω.2.1
  let C : ℝ × ℝ × ℝ → ℝ := fun ω ↦ ω.1
  let S : ℝ × ℝ × ℝ → ℝ := fun ω ↦ ω.1 + ω.2.1 + ω.2.2
  have hY : Measurable Y := by fun_prop
  have hC : Measurable C := by fun_prop
  have hS : Measurable S := by fun_prop
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨gaussianPIIFJointMeasure 1 1 1, inferInstance, Y, C, S, hY, hC, hS,
      isPIIFRVMeas_gaussianPIIF 1 one_ne_zero one_ne_zero, ?_, ?_⟩
    · rw [toReal_mutualInfoRV_gaussianPIIF_first 1 1 one_ne_zero,
        toReal_mutualInfoRV_gaussianPIIF_second 1 1 one_ne_zero]
      norm_num
      exact Real.log_lt_log (by norm_num) (by norm_num)
    · rw [brojaUniqueInfoRV_lt_brojaUniqueInfoSecondRV_iff_meas
        hY.aemeasurable hC.aemeasurable hS.aemeasurable
        (mutualInfoRV_gaussianPIIF_first_ne_top 1 1 one_ne_zero)
        (mutualInfoRV_gaussianPIIF_second_ne_top 1 1 one_ne_zero),
        toReal_mutualInfoRV_gaussianPIIF_first 1 1 one_ne_zero,
        toReal_mutualInfoRV_gaussianPIIF_second 1 1 one_ne_zero]
      norm_num
      exact Real.log_lt_log (by norm_num) (by norm_num)
  · refine ⟨gaussianPIIFJointMeasure 1 1 2, inferInstance, Y, C, S, hY, hC, hS,
      isPIIFRVMeas_gaussianPIIF 1 one_ne_zero two_ne_zero, ?_, ?_⟩
    · rw [toReal_mutualInfoRV_gaussianPIIF_first 1 2 one_ne_zero,
        toReal_mutualInfoRV_gaussianPIIF_second 1 1 two_ne_zero]
      norm_num
    · rw [brojaUniqueInfoSecondRV_eq_brojaUniqueInfoRV_iff_meas
        hY.aemeasurable hC.aemeasurable hS.aemeasurable
        (mutualInfoRV_gaussianPIIF_first_ne_top 1 2 one_ne_zero)
        (mutualInfoRV_gaussianPIIF_second_ne_top 1 1 two_ne_zero),
        toReal_mutualInfoRV_gaussianPIIF_first 1 2 one_ne_zero,
        toReal_mutualInfoRV_gaussianPIIF_second 1 1 two_ne_zero]
      norm_num
  · refine ⟨gaussianPIIFJointMeasure 2 1 4, inferInstance, Y, C, S, hY, hC, hS,
      isPIIFRVMeas_gaussianPIIF 2 one_ne_zero (by norm_num), ?_, ?_⟩
    · rw [toReal_mutualInfoRV_gaussianPIIF_first 2 4 one_ne_zero,
        toReal_mutualInfoRV_gaussianPIIF_second 2 1 (by norm_num)]
      norm_num
      exact Real.log_lt_log (by norm_num) (by norm_num)
    · rw [brojaUniqueInfoSecondRV_lt_brojaUniqueInfoRV_iff_meas
        hY.aemeasurable hC.aemeasurable hS.aemeasurable
        (mutualInfoRV_gaussianPIIF_first_ne_top 2 4 one_ne_zero)
        (mutualInfoRV_gaussianPIIF_second_ne_top 2 1 (by norm_num)),
        toReal_mutualInfoRV_gaussianPIIF_first 2 4 one_ne_zero,
        toReal_mutualInfoRV_gaussianPIIF_second 2 1 (by norm_num)]
      norm_num
      exact Real.log_lt_log (by norm_num) (by norm_num)

/-- Canonical product probability measure
$\mathcal{N}(0, v_Y) \otimes (\mathcal{N}(0, v_{N_c}) \otimes \mathcal{N}(0, v_{N_s}))$ on
$\mathbb{R} \times (\mathbb{R} \times \mathbb{R})$ realizing the literal additive-noise model of
`main.tex:289`: $Y = \omega_1$, $N_c = \omega_{2,1}$, $N_s = \omega_{2,2}$, $C = Y - N_c$, and
$S = Y + N_s$ with $N_c \perp Y$ and $N_s \perp Y$. -/
def gaussianPIIFReverseJointMeasure (vY vNc vNs : ℝ≥0) : Measure (ℝ × (ℝ × ℝ)) :=
  (gaussianReal 0 vY).prod ((gaussianReal 0 vNc).prod (gaussianReal 0 vNs))

/-- Definitional unfolding of `gaussianPIIFReverseJointMeasure`. -/
theorem gaussianPIIFReverseJointMeasure_def (vY vNc vNs : ℝ≥0) :
    gaussianPIIFReverseJointMeasure vY vNc vNs =
      (gaussianReal 0 vY).prod ((gaussianReal 0 vNc).prod (gaussianReal 0 vNs)) := by
  rfl

/-- `gaussianPIIFReverseJointMeasure vY vNc vNs` is a Borel probability measure on
$\mathbb{R} \times (\mathbb{R} \times \mathbb{R})$. -/
instance instIsProbabilityMeasureGaussianPIIFReverseJointMeasure (vY vNc vNs : ℝ≥0) :
    IsProbabilityMeasure (gaussianPIIFReverseJointMeasure vY vNc vNs) := by
  rw [gaussianPIIFReverseJointMeasure_def]
  infer_instance

private lemma mutualInfoRV_sub_gaussian_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y N : Ω → ℝ} {mY : ℝ} {vY vN : ℝ≥0}
    (hY : AEMeasurable Y P) (hN : AEMeasurable N P) (hInd : Y ⟂ᵢ[P] N)
    (hLawY : P.map Y = gaussianReal mY vY) (hLawN : P.map N = gaussianReal 0 vN)
    (hvN : vN ≠ 0) :
    mutualInfoRV Y (fun ω ↦ Y ω - N ω) P =
      ENNReal.ofReal (2⁻¹ * Real.log (1 + (vY : ℝ) / (vN : ℝ))) := by
  have hneg_ind : Y ⟂ᵢ[P] (-N) := hInd.comp measurable_id measurable_neg
  have hneg_law : P.map (-N) = gaussianReal 0 vN := by
    have hcomp : (-N : Ω → ℝ) = (fun x : ℝ ↦ -x) ∘ N := rfl
    rw [hcomp, ← AEMeasurable.map_map_of_aemeasurable measurable_neg.aemeasurable hN,
      hLawN, gaussianReal_map_neg, neg_zero]
  have heq : (fun ω ↦ Y ω - N ω) = (fun ω ↦ Y ω + (-N) ω) := by
    ext ω
    simp [sub_eq_add_neg]
  rw [heq]
  exact mutualInfoRV_gaussian_add hY hN.neg hneg_ind hLawY hneg_law hvN

/-- **Literal Lemma 2 reverse-noise Gaussian PIIF witness (`main.tex:289`)**: whenever
$v_Y \ne 0$, $v_{N_s} \ne 0$, and $v_{N_s} < v_{N_c}$, the probability space
`gaussianPIIFReverseJointMeasure vY vNc vNs` with $Y = \omega_1$, $N_c = \omega_{2,1}$,
$N_s = \omega_{2,2}$, $C = Y - N_c$, and $S = Y + N_s$ satisfies every literal assumption
$Y = C + N_c$, $S = Y + N_s$, $N_c \sim \mathcal{N}(0, v_{N_c})$ with $N_c \perp Y$,
$N_s \sim \mathcal{N}(0, v_{N_s})$ with $N_s \perp Y$, together with $I_P(Y; C) < I_P(Y; S)$,
$\mathrm{Uni}_P(Y : C \mid S) < \mathrm{Uni}_P(Y : S \mid C)$, and `IsPIIFRVMeas Y C S P` (deduced
directly via `isPIIFMeas_of_mutualInfo_first_lt_second`). -/
theorem exists_gaussian_piif_reverse_witness {vY vNc vNs : ℝ≥0}
    (hvY : vY ≠ 0) (hvNs : vNs ≠ 0) (hlt : vNs < vNc) :
    ∃ (P : Measure (ℝ × ℝ × ℝ)) (_ : IsProbabilityMeasure P)
      (Y C S N_c N_s : ℝ × ℝ × ℝ → ℝ)
      (_ : Measurable Y) (_ : Measurable C) (_ : Measurable S),
      Measurable N_c ∧ Measurable N_s ∧
      P.map Y = gaussianReal 0 vY ∧
      P.map N_c = gaussianReal 0 vNc ∧ P.map N_s = gaussianReal 0 vNs ∧
      (N_c ⟂ᵢ[P] Y) ∧ (N_s ⟂ᵢ[P] Y) ∧
      (∀ ω, Y ω = C ω + N_c ω) ∧ (∀ ω, S ω = Y ω + N_s ω) ∧
      (mutualInfoRV Y C P).toReal < (mutualInfoRV Y S P).toReal ∧
      brojaUniqueInfoRV Y C S P < brojaUniqueInfoSecondRV Y C S P ∧
      IsPIIFRVMeas Y C S P := by
  let P := gaussianPIIFReverseJointMeasure vY vNc vNs
  let Y : ℝ × ℝ × ℝ → ℝ := fun ω ↦ ω.1
  let N_c : ℝ × ℝ × ℝ → ℝ := fun ω ↦ ω.2.1
  let N_s : ℝ × ℝ × ℝ → ℝ := fun ω ↦ ω.2.2
  let C : ℝ × ℝ × ℝ → ℝ := fun ω ↦ Y ω - N_c ω
  let S : ℝ × ℝ × ℝ → ℝ := fun ω ↦ Y ω + N_s ω
  have hY : Measurable Y := by fun_prop
  have hN_c : Measurable N_c := by fun_prop
  have hN_s : Measurable N_s := by fun_prop
  have hC : Measurable C := by fun_prop
  have hS : Measurable S := by fun_prop
  have hvNc : vNc ≠ 0 := (lt_of_le_of_lt zero_le hlt).ne'
  have hLawY : P.map Y = gaussianReal 0 vY := gaussianPIIF_C_law vY vNc vNs
  have hLawNc : P.map N_c = gaussianReal 0 vNc := gaussianPIIF_Nc_law vY vNc vNs
  have hLawNs : P.map N_s = gaussianReal 0 vNs := gaussianPIIF_Ns_law vY vNc vNs
  have hind_Nc : N_c ⟂ᵢ[P] Y := (gaussianPIIF_indep_C_Nc vY vNc vNs).symm
  have hind_Ns : N_s ⟂ᵢ[P] Y := by
    rw [show P = (gaussianReal 0 vY).prod ((gaussianReal 0 vNc).prod (gaussianReal 0 vNs)) from rfl]
    exact ((indepFun_fst_snd_prod' (gaussianReal 0 vY)
      ((gaussianReal 0 vNc).prod (gaussianReal 0 vNs))).comp measurable_id measurable_snd).symm
  have hmiC_eq : mutualInfoRV Y C P =
      ENNReal.ofReal (2⁻¹ * Real.log (1 + (vY : ℝ) / (vNc : ℝ))) :=
    mutualInfoRV_sub_gaussian_eq hY.aemeasurable hN_c.aemeasurable hind_Nc.symm
      hLawY hLawNc hvNc
  have hmiS_eq : mutualInfoRV Y S P =
      ENNReal.ofReal (2⁻¹ * Real.log (1 + (vY : ℝ) / (vNs : ℝ))) :=
    mutualInfoRV_gaussian_add hY.aemeasurable hN_s.aemeasurable hind_Ns.symm
      hLawY hLawNs hvNs
  have hvY_pos : (0 : ℝ) < vY := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hvY)
  have hvNs_pos : (0 : ℝ) < vNs := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hvNs)
  have hvNc_pos : (0 : ℝ) < vNc := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hvNc)
  have hlt_real : (vNs : ℝ) < vNc := NNReal.coe_lt_coe.mpr hlt
  have hmiC_fin : mutualInfoRV Y C P ≠ ∞ := by rw [hmiC_eq]; exact ENNReal.ofReal_ne_top
  have hmiS_fin : mutualInfoRV Y S P ≠ ∞ := by rw [hmiS_eq]; exact ENNReal.ofReal_ne_top
  have hmiC_real : (mutualInfoRV Y C P).toReal = 2⁻¹ * Real.log (1 + (vY : ℝ) / (vNc : ℝ)) := by
    rw [hmiC_eq, ENNReal.toReal_ofReal]
    exact mul_nonneg (by positivity) (Real.log_nonneg (by linarith [div_pos hvY_pos hvNc_pos]))
  have hmiS_real : (mutualInfoRV Y S P).toReal = 2⁻¹ * Real.log (1 + (vY : ℝ) / (vNs : ℝ)) := by
    rw [hmiS_eq, ENNReal.toReal_ofReal]
    exact mul_nonneg (by positivity) (Real.log_nonneg (by linarith [div_pos hvY_pos hvNs_pos]))
  have hlt_mi : (mutualInfoRV Y C P).toReal < (mutualInfoRV Y S P).toReal := by
    rw [hmiC_real, hmiS_real]
    have hdiv : (vY : ℝ) / vNc < (vY : ℝ) / vNs :=
      div_lt_div_of_pos_left hvY_pos hvNs_pos hlt_real
    have hlog : Real.log (1 + (vY : ℝ) / vNc) < Real.log (1 + (vY : ℝ) / vNs) :=
      Real.log_lt_log (by linarith [div_pos hvY_pos hvNc_pos]) (by linarith)
    linarith
  have hJ_A : mutualInfoRV coordY coordA (jointLaw Y C S P) = mutualInfoRV Y C P := by
    rw [mutualInfoRV_def, mutualInfoRV_def, jointLaw_def,
      Measure.map_map (measurable_coordY.prodMk measurable_coordA)
        (hY.prodMk (hC.prodMk hS))]
    rfl
  have hJ_B : mutualInfoRV coordY coordB (jointLaw Y C S P) = mutualInfoRV Y S P := by
    rw [mutualInfoRV_def, mutualInfoRV_def, jointLaw_def,
      Measure.map_map (measurable_coordY.prodMk measurable_coordB)
        (hY.prodMk (hC.prodMk hS))]
    rfl
  have _ : IsProbabilityMeasure (jointLaw Y C S P) := by rw [jointLaw_def]; infer_instance
  obtain ⟨hPIIF_J, huni_J⟩ := isPIIFMeas_of_mutualInfo_first_lt_second
    (hJ_A ▸ hmiC_fin) (hJ_B ▸ hmiS_fin) (by rwa [hJ_A, hJ_B])
  have hPIIF : IsPIIFRVMeas Y C S P :=
    (isPIIFRVMeas_iff_jointLaw hY.aemeasurable hC.aemeasurable hS.aemeasurable).2 hPIIF_J
  rw [← brojaUniqueInfoRV_def Y C S P,
    ← brojaUniqueInfoSecondRV_eq_brojaUniqueInfoSecond_jointLaw hY.aemeasurable hC.aemeasurable
      hS.aemeasurable] at huni_J
  exact ⟨P, inferInstance, Y, C, S, N_c, N_s, hY, hC, hS, hN_c, hN_s,
    hLawY, hLawNc, hLawNs, hind_Nc, hind_Ns, fun ω ↦ (sub_add_cancel (Y ω) (N_c ω)).symm,
    fun _ ↦ rfl, hlt_mi, huni_J, hPIIF⟩

/-- **Additive Gaussian channel noise-variance trichotomy for Lemma 2**: under the additive
Gaussian noise specification $Y = C + N_c$, $S = Y + N_s$ with $N_c \perp_P Y$, $N_s \perp_P Y$,
$P_Y = \mathcal{N}(m_Y, v_Y)$ ($v_Y \ne 0$), $P_{N_c} = \mathcal{N}(0, v_{N_c})$ ($v_{N_c} \ne 0$),
and $P_{N_s} = \mathcal{N}(0, v_{N_s})$ ($v_{N_s} \ne 0$), comparing $I_P(Y; S)$ and $I_P(Y; C)$
— as well as $\mathrm{Uni}_P(Y : S \mid C)$ and $\mathrm{Uni}_P(Y : C \mid S)$ — reduces
equivalently to comparing the noise variances $v_{N_s}$ and $v_{N_c}$. -/
theorem gaussian_piif_bound_trichotomy {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y C S N_c N_s : Ω → ℝ} {mY : ℝ} {vY vNc vNs : ℝ≥0}
    (hY : AEMeasurable Y P) (hC : AEMeasurable C P) (hS : AEMeasurable S P)
    (hNc : AEMeasurable N_c P) (hNs : AEMeasurable N_s P)
    (hLawY : P.map Y = gaussianReal mY vY)
    (hLawNc : P.map N_c = gaussianReal 0 vNc)
    (hLawNs : P.map N_s = gaussianReal 0 vNs)
    (hvY : vY ≠ 0) (hvNc : vNc ≠ 0) (hvNs : vNs ≠ 0)
    (hInd_Nc : N_c ⟂ᵢ[P] Y) (hInd_Ns : N_s ⟂ᵢ[P] Y)
    (hY_eq : ∀ ω, Y ω = C ω + N_c ω) (hS_eq : ∀ ω, S ω = Y ω + N_s ω) :
    ((mutualInfoRV Y C P).toReal < (mutualInfoRV Y S P).toReal ↔ vNs < vNc) ∧
      ((mutualInfoRV Y S P).toReal = (mutualInfoRV Y C P).toReal ↔ vNs = vNc) ∧
      ((mutualInfoRV Y S P).toReal < (mutualInfoRV Y C P).toReal ↔ vNc < vNs) ∧
      (brojaUniqueInfoRV Y C S P < brojaUniqueInfoSecondRV Y C S P ↔ vNs < vNc) ∧
      (brojaUniqueInfoSecondRV Y C S P = brojaUniqueInfoRV Y C S P ↔ vNs = vNc) ∧
      (brojaUniqueInfoSecondRV Y C S P < brojaUniqueInfoRV Y C S P ↔ vNc < vNs) := by
  have hC_fun : C = fun ω ↦ Y ω - N_c ω := funext fun ω ↦ by linarith [hY_eq ω]
  have hS_fun : S = fun ω ↦ Y ω + N_s ω := funext hS_eq
  have hmiC_eq : mutualInfoRV Y C P =
      ENNReal.ofReal (2⁻¹ * Real.log (1 + (vY : ℝ) / (vNc : ℝ))) := by
    rw [hC_fun]
    exact mutualInfoRV_sub_gaussian_eq hY hNc hInd_Nc.symm hLawY hLawNc hvNc
  have hmiS_eq : mutualInfoRV Y S P =
      ENNReal.ofReal (2⁻¹ * Real.log (1 + (vY : ℝ) / (vNs : ℝ))) := by
    rw [hS_fun]
    exact mutualInfoRV_gaussian_add hY hNs hInd_Ns.symm hLawY hLawNs hvNs
  have hmiC_fin : mutualInfoRV Y C P ≠ ∞ := by rw [hmiC_eq]; exact ENNReal.ofReal_ne_top
  have hmiS_fin : mutualInfoRV Y S P ≠ ∞ := by rw [hmiS_eq]; exact ENNReal.ofReal_ne_top
  have hvY_pos : (0 : ℝ) < vY := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hvY)
  have hvNc_pos : (0 : ℝ) < vNc := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hvNc)
  have hvNs_pos : (0 : ℝ) < vNs := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hvNs)
  have hmiC_real : (mutualInfoRV Y C P).toReal = 2⁻¹ * Real.log (1 + (vY : ℝ) / (vNc : ℝ)) := by
    rw [hmiC_eq, ENNReal.toReal_ofReal]
    exact mul_nonneg (by positivity) (Real.log_nonneg (by linarith [div_pos hvY_pos hvNc_pos]))
  have hmiS_real : (mutualInfoRV Y S P).toReal = 2⁻¹ * Real.log (1 + (vY : ℝ) / (vNs : ℝ)) := by
    rw [hmiS_eq, ENNReal.toReal_ofReal]
    exact mul_nonneg (by positivity) (Real.log_nonneg (by linarith [div_pos hvY_pos hvNs_pos]))
  have hlt1 : (mutualInfoRV Y C P).toReal < (mutualInfoRV Y S P).toReal ↔ vNs < vNc := by
    rw [hmiC_real, hmiS_real]
    have h1 : (2⁻¹ * Real.log (1 + (vY : ℝ) / vNc) < 2⁻¹ * Real.log (1 + (vY : ℝ) / vNs)) ↔
        Real.log (1 + (vY : ℝ) / vNc) < Real.log (1 + (vY : ℝ) / vNs) :=
      mul_lt_mul_iff_right₀ (by positivity)
    rw [h1, Real.log_lt_log_iff (by positivity) (by positivity)]
    have h2 : (1 + (vY : ℝ) / vNc < 1 + (vY : ℝ) / vNs) ↔ (vY : ℝ) / vNc < (vY : ℝ) / vNs :=
      add_lt_add_iff_left 1
    rw [h2, div_lt_div_iff₀ hvNc_pos hvNs_pos, mul_lt_mul_iff_right₀ hvY_pos, NNReal.coe_lt_coe]
  have heq : (mutualInfoRV Y S P).toReal = (mutualInfoRV Y C P).toReal ↔ vNs = vNc := by
    rw [hmiS_real, hmiC_real]
    have h1 : (2⁻¹ * Real.log (1 + (vY : ℝ) / vNs) = 2⁻¹ * Real.log (1 + (vY : ℝ) / vNc)) ↔
        Real.log (1 + (vY : ℝ) / vNs) = Real.log (1 + (vY : ℝ) / vNc) :=
      mul_right_inj' (by positivity)
    rw [h1, Real.log_injOn_pos.eq_iff (Set.mem_Ioi.mpr (by positivity))
      (Set.mem_Ioi.mpr (by positivity))]
    have h2 : (1 + (vY : ℝ) / vNs = 1 + (vY : ℝ) / vNc) ↔ (vY : ℝ) / vNs = (vY : ℝ) / vNc :=
      add_right_inj 1
    rw [h2, div_eq_div_iff hvNs_pos.ne' hvNc_pos.ne', mul_right_inj' hvY_pos.ne',
      eq_comm, NNReal.coe_inj]
  have hlt2 : (mutualInfoRV Y S P).toReal < (mutualInfoRV Y C P).toReal ↔ vNc < vNs := by
    rw [hmiS_real, hmiC_real]
    have h1 : (2⁻¹ * Real.log (1 + (vY : ℝ) / vNs) < 2⁻¹ * Real.log (1 + (vY : ℝ) / vNc)) ↔
        Real.log (1 + (vY : ℝ) / vNs) < Real.log (1 + (vY : ℝ) / vNc) :=
      mul_lt_mul_iff_right₀ (by positivity)
    rw [h1, Real.log_lt_log_iff (by positivity) (by positivity)]
    have h2 : (1 + (vY : ℝ) / vNs < 1 + (vY : ℝ) / vNc) ↔ (vY : ℝ) / vNs < (vY : ℝ) / vNc :=
      add_lt_add_iff_left 1
    rw [h2, div_lt_div_iff₀ hvNs_pos hvNc_pos, mul_lt_mul_iff_right₀ hvY_pos, NNReal.coe_lt_coe]
  refine ⟨hlt1, heq, hlt2, ?_, ?_, ?_⟩
  · rw [brojaUniqueInfoRV_lt_brojaUniqueInfoSecondRV_iff_meas hY hC hS hmiC_fin hmiS_fin]
    exact hlt1
  · rw [brojaUniqueInfoSecondRV_eq_brojaUniqueInfoRV_iff_meas hY hC hS hmiC_fin hmiS_fin]
    exact heq
  · rw [brojaUniqueInfoSecondRV_lt_brojaUniqueInfoRV_iff_meas hY hC hS hmiC_fin hmiS_fin]
    exact hlt2

end GaussianPIIFExamples

end Papers.arxiv_2512_06154

end
