module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Ferko, James Halverson, "Quantum
   Mechanics and Neural Networks", arXiv:2504.05462 (v1), https://arxiv.org/abs/2504.05462.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.StochasticProcess.Modification
public import PaperLib.Probability.StochasticProcess.ProjectiveLimit.Gaussian
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import PaperLib.Analysis.CompletelyMonotone.Schoenberg
import PaperLib.Probability.StochasticProcess.KolmogorovContinuity.Modification
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Probability.Process.Kolmogorov

/-!
# Foundations of Quantum Mechanics, Stochastic Processes, and Neural Networks

Foundational definitions and structural theorems from Sections 2.1–2.3 and Section 3.1 of
Christian Ferko and James Halverson, *"Quantum Mechanics and Neural Networks"*
(`arXiv:2504.05462v1`), proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`):

- **Schwinger Functions & Minimal Quantum Models (Sections 2.1–2.2)**: `finiteDimLaw`,
  `schwinger` (`schwinger_perm`, `schwinger_two_eq`), `IsMeanSquareContinuous`,
  `IsKallenLehmannTwoPoint` (symmetry, diagonal dominance, joint continuity, and
  `ProbabilityTheory.IsCovarianceKernel`), and `IsMQM` (`(P1)`–`(P2)`: `IsMQM.continuous_twoPoint`,
  `centerProcess`, `IsMQM.sub_mean`, and `IsMQM.exists_holderModification_Icc`).
- **Equivalence of Stochastic Processes (Section 3.1)**: `HasSameFiniteDimLaws` (equivalence
  relation, cylindrical expectation equality, Schwinger equality, and `IsMQM` invariance).
- **Neural Networks, NN-SP, and NN-QM (Section 2.3)**: `NeuralNetwork`, `IsNNSP`, `IsNNQM`,
  `NeuralNetwork.schwinger_eq`, universal realization (`IsMQM.isNNSP`, `IsMQM.exists_isNNQM`),
  and the benchmark cosine architecture `cosNeuralNetwork`.

## Source correspondence

- `main.tex` (`arXiv:2504.05462v1`):
  - Section 2.1: eq. (2.2) `\label{qm_correlator}` (`schwinger`),
    eq. (2.3) `\label{mean_square_continuity}` (`IsMeanSquareContinuous`), eq. (2.4)
    `\label{KL_QM}` (`IsKallenLehmannTwoPoint`), `(P1)` `\label{assumption_one}` and `(P2)`
    `\label{assumption_two}` (`IsMQM`), line 285 & footnote 4 (`IsMQM.continuous_twoPoint`,
    `IsMQM.exists_holderModification_Icc`), lines 290–306 (`IsKallenLehmannTwoPoint.abs_le_diag`).
  - Section 2.2: eq. (2.8) `\label{stochastic_joint_pde}` (`finiteDimLaw`).
  - Section 2.3: `NeuralNetwork`, eq. (2.9) `\label{cos_example}` (`cosNeuralNetwork`),
    `IsNNSP`, `IsNNQM`, eq. (2.11) `\label{parameter_space_correlator}`
    (`NeuralNetwork.schwinger_eq`), eq. (2.13) (`centerProcess`, `IsMQM.sub_mean`), Figure 1
    `\label{venn}` (`IsMQM.isNNSP`, `IsMQM.exists_isNNQM`).
  - Section 3.1: line 459 (`HasSameFiniteDimLaws`), `(E2)` `\label{symmetric}`
    (`schwinger_perm`).

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2504_05462

/-! ### Private analytic and measure-theoretic helpers -/

section Helpers

private lemma ae_nonneg_of_measure_Iio_zero {ρ : Measure ℝ} (hρ0 : ρ (Set.Iio 0) = 0) :
    ∀ᵐ m ∂ρ, 0 ≤ m := by
  simp only [ae_iff, not_le]; exact hρ0

private lemma ae_exp_neg_mul_abs_le_one {ρ : Measure ℝ} (hρ0 : ρ (Set.Iio 0) = 0) (x : ℝ) :
    ∀ᵐ m ∂ρ, Real.exp (-m * |x|) ≤ 1 := by
  filter_upwards [ae_nonneg_of_measure_Iio_zero hρ0] with m hm
  exact Real.exp_le_one_iff.mpr (by nlinarith [abs_nonneg x])

private lemma abs_integral_mul_le_sqrt_mul_sqrt {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f g : Ω → ℝ} (hf : MemLp f 2 P) (hg : MemLp g 2 P) :
    |∫ ω, f ω * g ω ∂P| ≤ Real.sqrt (∫ ω, (f ω) ^ 2 ∂P) * Real.sqrt (∫ ω, (g ω) ^ 2 ∂P) := by
  have hf2 := hf.integrable_sq; have hg2 := hg.integrable_sq
  have hfg := (hf.integrable_mul hg).abs
  set A := ∫ ω, (f ω) ^ 2 ∂P; set B := ∫ ω, (g ω) ^ 2 ∂P; set C := ∫ ω, |f ω * g ω| ∂P
  have hA0 : 0 ≤ A := integral_nonneg fun _ ↦ sq_nonneg _
  have hC0 : 0 ≤ C := integral_nonneg fun _ ↦ abs_nonneg _
  have hquad (t : ℝ) : 0 ≤ t ^ 2 * A - 2 * t * C + B := by
    have hf2t : Integrable (fun ω ↦ t ^ 2 * (f ω) ^ 2) P := hf2.const_mul (t ^ 2)
    have hfgt : Integrable (fun ω ↦ 2 * t * |f ω * g ω|) P := hfg.const_mul (2 * t)
    have h1 : Integrable (fun ω ↦ t ^ 2 * (f ω) ^ 2 - 2 * t * |f ω * g ω|) P := hf2t.sub hfgt
    have hpt (ω : Ω) : (0 : ℝ) ≤ (t ^ 2 * (f ω) ^ 2 - 2 * t * |f ω * g ω|) + (g ω) ^ 2 := by
      rw [abs_mul]; nlinarith [sq_nonneg (t * |f ω| - |g ω|), sq_abs (f ω), sq_abs (g ω)]
    have hle : 0 ≤ ∫ ω, ((t ^ 2 * (f ω) ^ 2 - 2 * t * |f ω * g ω|) + (g ω) ^ 2) ∂P :=
      integral_nonneg hpt
    rw [integral_add h1 hg2, integral_sub hf2t hfgt,
      integral_const_mul, integral_const_mul] at hle
    exact hle
  refine abs_integral_le_integral_abs.trans ?_
  change C ≤ Real.sqrt A * Real.sqrt B
  rcases eq_or_lt_of_le hA0 with hA_eq | hA_pos
  · have hC_eq : C = 0 := by
      by_contra hne
      have hC_pos := lt_of_le_of_ne hC0 (Ne.symm hne)
      have h1 := hquad ((B + 1) / (2 * C))
      rw [← hA_eq, mul_zero, zero_sub,
        show 2 * ((B + 1) / (2 * C)) * C = B + 1 by field_simp [hC_pos.ne']] at h1
      linarith
    rw [hC_eq, ← hA_eq, Real.sqrt_zero, zero_mul]
  · have h1 := hquad (C / A)
    rw [show (C / A) ^ 2 * A - 2 * (C / A) * C + B = B - C ^ 2 / A by field_simp [hA_pos.ne']; ring]
      at h1
    rw [← Real.sqrt_sq hC0, ← Real.sqrt_mul hA0]
    exact Real.sqrt_le_sqrt (by rw [mul_comm]; exact (div_le_iff₀ hA_pos).mp (sub_nonneg.mp h1))

end Helpers

/-! ### 1. Schwinger Functions, Källén–Lehmann Representation, and Minimal Quantum Models -/

section QuantumModels
variable {Ω : Type*} [MeasurableSpace Ω]

/-- The finite-dimensional joint probability distribution $\mathbb{P}(X(t_1), \ldots, X(t_n))$
of a real-valued stochastic process `X` with respect to `P` (eq. 2.8). -/
noncomputable def finiteDimLaw (X : ℝ → Ω → ℝ) (P : Measure Ω) {n : ℕ} (t : Fin n → ℝ) :
    Measure (Fin n → ℝ) := P.map (fun ω (i : Fin n) ↦ X (t i) ω)

/-- Definitional unfolding of `finiteDimLaw`. -/
theorem finiteDimLaw_def (X : ℝ → Ω → ℝ) (P : Measure Ω) {n : ℕ} (t : Fin n → ℝ) :
    finiteDimLaw X P t = P.map (fun ω (i : Fin n) ↦ X (t i) ω) := rfl

/-- The finite-dimensional joint distribution of a process under a probability measure is a
probability measure. -/
theorem isProbabilityMeasure_finiteDimLaw (X : ℝ → Ω → ℝ) (P : Measure Ω)
    [IsProbabilityMeasure P] {n : ℕ} (t : Fin n → ℝ) :
    IsProbabilityMeasure (finiteDimLaw X P t) := by unfold finiteDimLaw; infer_instance

/-- Permuting evaluation times pushes forward `finiteDimLaw` by coordinate permutation. -/
theorem finiteDimLaw_perm (X : ℝ → Ω → ℝ) (P : Measure Ω) (hX : ∀ t : ℝ, Measurable (X t))
    {n : ℕ} (t : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) :
    (finiteDimLaw X P t).map (fun x (i : Fin n) ↦ x (σ i)) = finiteDimLaw X P (t ∘ σ) := by
  unfold finiteDimLaw
  rw [Measure.map_map (Measurable.of_eval fun i ↦ measurable_pi_apply (σ i))
    (Measurable.of_eval fun i ↦ hX (t i))]; rfl

/-- Integration of a cylindrical observable against `finiteDimLaw` equals expectation under `P`. -/
theorem integral_finiteDimLaw {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [OpensMeasurableSpace E] [SecondCountableTopology E]
    {X : ℝ → Ω → ℝ} {P : Measure Ω} (hX : ∀ t : ℝ, Measurable (X t)) {n : ℕ}
    (t : Fin n → ℝ) {φ : (Fin n → ℝ) → E} (hφ : Measurable φ) :
    (∫ x, φ x ∂finiteDimLaw X P t) = ∫ ω, φ (fun i ↦ X (t i) ω) ∂P :=
  integral_map (Measurable.of_eval fun i ↦ hX (t i)).aemeasurable hφ.aestronglyMeasurable

/-- The $n$-point Schwinger (Euclidean correlation) function
$G^{(n)}(t_1, \ldots, t_n) = \langle X(t_1) \cdots X(t_n) \rangle$ of a real-valued stochastic
process `X` with respect to `P` (eq. 2.2). -/
noncomputable def schwinger (X : ℝ → Ω → ℝ) (P : Measure Ω) {n : ℕ} (t : Fin n → ℝ) : ℝ :=
  ∫ ω, ∏ i : Fin n, X (t i) ω ∂P

/-- Definitional unfolding of `schwinger`. -/
theorem schwinger_def (X : ℝ → Ω → ℝ) (P : Measure Ω) {n : ℕ} (t : Fin n → ℝ) :
    schwinger X P t = ∫ ω, ∏ i : Fin n, X (t i) ω ∂P := rfl

/-- Permutation symmetry of Schwinger functions (Osterwalder–Schrader axiom `(E2)`):
$G^{(n)}(t_{\sigma(1)}, \ldots, t_{\sigma(n)}) = G^{(n)}(t_1, \ldots, t_n)$ for every
$\sigma \in S_n$. -/
theorem schwinger_perm (X : ℝ → Ω → ℝ) (P : Measure Ω) {n : ℕ} (t : Fin n → ℝ)
    (σ : Equiv.Perm (Fin n)) : schwinger X P (t ∘ σ) = schwinger X P t := by
  simp only [schwinger]; congr 1 with ω; exact Equiv.prod_comp σ (fun i ↦ X (t i) ω)

/-- Zero-point Schwinger function equals `P.real Set.univ`. -/
@[simp] theorem schwinger_zero (X : ℝ → Ω → ℝ) (P : Measure Ω) (t : Fin 0 → ℝ) :
    schwinger X P t = P.real Set.univ := by simp [schwinger]

/-- One-point Schwinger function equals the expectation $\langle X(t_0) \rangle$. -/
@[simp] theorem schwinger_one (X : ℝ → Ω → ℝ) (P : Measure Ω) (t : Fin 1 → ℝ) :
    schwinger X P t = ∫ ω, X (t 0) ω ∂P := by simp [schwinger]

/-- Two-point Schwinger function $G^{(2)}(t, s) = \langle X(t) X(s) \rangle$. -/
@[simp, grind =] theorem schwinger_two_eq (X : ℝ → Ω → ℝ) (P : Measure Ω) (t s : ℝ) :
    schwinger X P ![t, s] = ∫ ω, X t ω * X s ω ∂P := by simp [schwinger, Fin.prod_univ_two]

/-- The $n$-point Schwinger function equals the monomial moment of `finiteDimLaw X P t`. -/
theorem schwinger_eq_integral_finiteDimLaw {X : ℝ → Ω → ℝ} {P : Measure Ω}
    (hX : ∀ t : ℝ, Measurable (X t)) {n : ℕ} (t : Fin n → ℝ) :
    schwinger X P t = ∫ x, ∏ i : Fin n, x i ∂finiteDimLaw X P t := by
  rw [schwinger, integral_finiteDimLaw hX t]
  exact Finset.measurable_prod _ fun i _ ↦ measurable_pi_apply i

/-- Mean-square continuity of a stochastic process `X : T → Ω → ℝ` with respect to `P`:
$\lim_{t \to s} \langle |X(t) - X(s)|^2 \rangle = 0$ for all $s \in T$ (eq. 2.3). -/
def IsMeanSquareContinuous {T : Type*} [TopologicalSpace T] (X : T → Ω → ℝ) (P : Measure Ω) :
    Prop := ∀ s : T, Tendsto (fun t ↦ ∫ ω, (X t ω - X s ω) ^ 2 ∂P) (𝓝 s) (𝓝 0)

/-- Definitional unfolding of `IsMeanSquareContinuous`. -/
theorem isMeanSquareContinuous_def {T : Type*} [TopologicalSpace T] (X : T → Ω → ℝ)
    (P : Measure Ω) : IsMeanSquareContinuous X P =
      ∀ s : T, Tendsto (fun t ↦ ∫ ω, (X t ω - X s ω) ^ 2 ∂P) (𝓝 s) (𝓝 0) := rfl

/-- Characterization of `IsMeanSquareContinuous`. -/
@[simp, grind =] theorem isMeanSquareContinuous_iff {T : Type*} [TopologicalSpace T]
    {X : T → Ω → ℝ} {P : Measure Ω} : IsMeanSquareContinuous X P ↔
      ∀ s : T, Tendsto (fun t ↦ ∫ ω, (X t ω - X s ω) ^ 2 ∂P) (𝓝 s) (𝓝 0) := Iff.rfl

/-- One-dimensional Källén–Lehmann spectral representation of a two-point function
$G^{(2)}(t, s) = \int_0^\infty dm\, \rho(m) e^{-m |t - s|}$ for a finite Borel measure $\rho$
supported on $[0, \infty)$ (eq. 2.4). -/
def IsKallenLehmannTwoPoint (G₂ : ℝ → ℝ → ℝ) : Prop :=
  ∃ ρ : Measure ℝ, IsFiniteMeasure ρ ∧ ρ (Set.Iio 0) = 0 ∧
    ∀ t s : ℝ, G₂ t s = ∫ m, Real.exp (-m * |t - s|) ∂ρ

/-- Definitional unfolding of `IsKallenLehmannTwoPoint`. -/
theorem isKallenLehmannTwoPoint_def (G₂ : ℝ → ℝ → ℝ) :
    IsKallenLehmannTwoPoint G₂ = (∃ ρ : Measure ℝ, IsFiniteMeasure ρ ∧ ρ (Set.Iio 0) = 0 ∧
      ∀ t s : ℝ, G₂ t s = ∫ m, Real.exp (-m * |t - s|) ∂ρ) := rfl

/-- Characterization of `IsKallenLehmannTwoPoint`. -/
@[simp, grind =] theorem isKallenLehmannTwoPoint_iff {G₂ : ℝ → ℝ → ℝ} :
    IsKallenLehmannTwoPoint G₂ ↔ ∃ ρ : Measure ℝ, IsFiniteMeasure ρ ∧ ρ (Set.Iio 0) = 0 ∧
      ∀ t s : ℝ, G₂ t s = ∫ m, Real.exp (-m * |t - s|) ∂ρ := Iff.rfl

/-- Any two-point function with a Källén–Lehmann representation is symmetric. -/
theorem IsKallenLehmannTwoPoint.symm {G₂ : ℝ → ℝ → ℝ} (h : IsKallenLehmannTwoPoint G₂)
    (t s : ℝ) : G₂ t s = G₂ s t := by
  obtain ⟨ρ, _, _, hG⟩ := h; rw [hG t s, hG s t]; simp only [abs_sub_comm]

/-- Any two-point function with a Källén–Lehmann representation is pointwise nonnegative. -/
theorem IsKallenLehmannTwoPoint.nonneg {G₂ : ℝ → ℝ → ℝ} (h : IsKallenLehmannTwoPoint G₂)
    (t s : ℝ) : 0 ≤ G₂ t s := by
  obtain ⟨ρ, _, _, hG⟩ := h; rw [hG t s]; exact integral_nonneg fun m ↦ Real.exp_nonneg _

/-- Explicit spectral-measure witness showing `G₂ t t = ρ.real Set.univ` (with `ρ Set.univ < ⊤`). -/
theorem IsKallenLehmannTwoPoint.exists_measure_diag_eq {G₂ : ℝ → ℝ → ℝ}
    (h : IsKallenLehmannTwoPoint G₂) :
    ∃ ρ : Measure ℝ, IsFiniteMeasure ρ ∧ ρ (Set.Iio 0) = 0 ∧
      (∀ t s : ℝ, G₂ t s = ∫ m, Real.exp (-m * |t - s|) ∂ρ) ∧
      (∀ t : ℝ, G₂ t t = ρ.real Set.univ) := by
  obtain ⟨ρ, hfin, hρ0, hG⟩ := h
  exact ⟨ρ, hfin, hρ0, hG, fun t ↦ by rw [hG t t]; simp [Measure.real]⟩

/-- Any two-point function with a Källén–Lehmann representation has constant diagonal. -/
theorem IsKallenLehmannTwoPoint.diag_eq_const {G₂ : ℝ → ℝ → ℝ} (h : IsKallenLehmannTwoPoint G₂)
    (t s : ℝ) : G₂ t t = G₂ s s := by
  obtain ⟨ρ, _, _, _, hd⟩ := h.exists_measure_diag_eq; rw [hd t, hd s]

/-- Diagonal dominance of Källén–Lehmann two-point functions: $|G^{(2)}(t, s)| \le G^{(2)}(t, t)$
for all $t, s \in \mathbb{R}$. -/
theorem IsKallenLehmannTwoPoint.abs_le_diag {G₂ : ℝ → ℝ → ℝ} (h : IsKallenLehmannTwoPoint G₂)
    (t s : ℝ) : |G₂ t s| ≤ G₂ t t := by
  rw [abs_of_nonneg (h.nonneg t s)]
  obtain ⟨ρ, hfin, hρ0, hG, hdiag⟩ := h.exists_measure_diag_eq
  rw [hG t s, hdiag t]
  have hle : (∫ m, Real.exp (-m * |t - s|) ∂ρ) ≤ ∫ _m, (1 : ℝ) ∂ρ := by
    refine integral_mono_ae ?_ (integrable_const (1 : ℝ)) (ae_exp_neg_mul_abs_le_one hρ0 (t - s))
    refine Integrable.mono' (integrable_const (1 : ℝ))
      (Real.continuous_exp.comp (continuous_neg.mul continuous_const)).aestronglyMeasurable ?_
    filter_upwards [ae_exp_neg_mul_abs_le_one hρ0 (t - s)] with m hm
    rwa [Real.norm_of_nonneg (Real.exp_nonneg _)]
  simpa using hle

/-- Joint continuity of any two-point function admitting a Källén–Lehmann representation. -/
theorem IsKallenLehmannTwoPoint.continuous {G₂ : ℝ → ℝ → ℝ} (h : IsKallenLehmannTwoPoint G₂) :
    Continuous (fun p : ℝ × ℝ ↦ G₂ p.1 p.2) := by
  obtain ⟨ρ, hfin, hρ0, hG⟩ := h
  rw [show (fun p : ℝ × ℝ ↦ G₂ p.1 p.2) = fun p : ℝ × ℝ ↦ ∫ m, Real.exp (-m * |p.1 - p.2|) ∂ρ
    from funext fun p ↦ hG p.1 p.2]
  refine continuous_of_dominated
    (fun p ↦ (Real.continuous_exp.comp
      (continuous_neg.mul continuous_const)).aestronglyMeasurable)
    (fun p ↦ ?_) (integrable_const (1 : ℝ)) (Filter.Eventually.of_forall fun m ↦ ?_)
  · filter_upwards [ae_exp_neg_mul_abs_le_one hρ0 (p.1 - p.2)] with m hm
    rwa [Real.norm_of_nonneg (Real.exp_nonneg _)]
  · exact Real.continuous_exp.comp
      (continuous_const.mul (continuous_abs.comp (continuous_fst.sub continuous_snd)))

/-- Every Källén–Lehmann two-point function is positive semidefinite and hence defines a
covariance kernel `ProbabilityTheory.IsCovarianceKernel G₂`. -/
theorem IsKallenLehmannTwoPoint.isCovarianceKernel {G₂ : ℝ → ℝ → ℝ}
    (h : IsKallenLehmannTwoPoint G₂) : ProbabilityTheory.IsCovarianceKernel G₂ := by
  rw [ProbabilityTheory.isCovarianceKernel_iff]; intro I
  obtain ⟨ρ, hfin, hρ0, hG⟩ := h
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (Matrix.IsHermitian.ext fun i j ↦ by simp [hG, abs_sub_comm, neg_mul]) fun c ↦ ?_
  have hint_ij (i j : I) :
      Integrable (fun m : ℝ ↦ c i * (c j * Real.exp (-m * |i.1 - j.1|))) ρ := by
    refine Integrable.mono' (integrable_const (|c i| * |c j|))
      ((Real.continuous_exp.comp (continuous_neg.mul continuous_const)).const_mul _
        |>.const_mul _).aestronglyMeasurable ?_
    filter_upwards [ae_exp_neg_mul_abs_le_one hρ0 (i.1 - j.1)] with m hexp
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (Real.exp_nonneg _)]
    calc |c i| * (|c j| * Real.exp (-m * |i.1 - j.1|)) ≤ |c i| * (|c j| * 1) := by gcongr
      _ = |c i| * |c j| := by rw [mul_one]
  have hquad : star c ⬝ᵥ (Matrix.of fun i j : I ↦ G₂ i.1 j.1).mulVec c =
      ∫ m : ℝ, star c ⬝ᵥ (Matrix.of fun i j : I ↦ Real.exp (-m * |i.1 - j.1|)).mulVec c ∂ρ := by
    simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, Pi.star_apply, star_trivial, hG]
    rw [show (∑ i : I, c i * ∑ j : I, (∫ m, Real.exp (-m * |i.1 - j.1|) ∂ρ) * c j) =
        ∑ i : I, ∫ m, (∑ j : I, c i * (c j * Real.exp (-m * |i.1 - j.1|))) ∂ρ from
      Finset.sum_congr rfl fun i _ ↦ by
        rw [Finset.mul_sum,
          Finset.sum_congr rfl fun j _ ↦ show c i * ((∫ m, Real.exp (-m * |i.1 - j.1|) ∂ρ) * c j) =
            ∫ m, c i * (c j * Real.exp (-m * |i.1 - j.1|)) ∂ρ by
            rw [integral_const_mul, integral_const_mul]; ring,
          ← integral_finsetSum Finset.univ fun j _ ↦ hint_ij i j],
      ← integral_finsetSum Finset.univ fun i _ ↦
        integrable_finsetSum Finset.univ fun j _ ↦ hint_ij i j]
    refine integral_congr_ae (Filter.Eventually.of_forall fun m ↦ Finset.sum_congr rfl fun i _ ↦ ?_)
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hquad]
  refine integral_nonneg_of_ae ?_
  filter_upwards [ae_nonneg_of_measure_Iio_zero hρ0] with m hm
  have hpsd_real :=
    TauCeti.posSemidef_real_exp_neg_mul_norm_sub_rpow (V := ℝ) zero_lt_one one_le_two hm
  have heq : (Matrix.of fun i j : I ↦ Real.exp (-m * |i.1 - j.1|)) =
      (Matrix.of fun x y : ℝ ↦ Real.exp (-(m * ‖x - y‖ ^ (1 : ℝ)))).submatrix
        (Subtype.val : I → ℝ) (Subtype.val : I → ℝ) := by
    ext i j; simp [Real.norm_eq_abs, neg_mul]
  exact (heq ▸ hpsd_real.submatrix _).dotProduct_mulVec_nonneg c

/-- Benchmark witness: the unit-mass Ornstein–Uhlenbeck two-point function
$(t, s) \mapsto e^{-|t - s|}$ has a Källén–Lehmann representation with $\rho = \delta_1$. -/
theorem isKallenLehmannTwoPoint_exp_neg_abs :
    IsKallenLehmannTwoPoint (fun t s : ℝ ↦ Real.exp (-|t - s|)) := by
  refine ⟨Measure.dirac 1, inferInstance, ?_, fun t s ↦ ?_⟩
  · rw [Measure.dirac_apply' _ measurableSet_Iio]; simp
  · rw [integral_dirac]; simp

/-- Minimal quantum mechanical model (`MQM`): a real-valued stochastic process `X` on a
probability space `(Ω, P)` with measurable, square-integrable marginals (`(P2)`) that is
mean-square continuous (`(P1)`). -/
def IsMQM (X : ℝ → Ω → ℝ) (P : Measure Ω) : Prop :=
  IsProbabilityMeasure P ∧ (∀ t : ℝ, Measurable (X t)) ∧
    (∀ t : ℝ, MemLp (X t) 2 P) ∧ IsMeanSquareContinuous X P

/-- Definitional unfolding of `IsMQM`. -/
theorem isMQM_def (X : ℝ → Ω → ℝ) (P : Measure Ω) :
    IsMQM X P = (IsProbabilityMeasure P ∧ (∀ t : ℝ, Measurable (X t)) ∧
      (∀ t : ℝ, MemLp (X t) 2 P) ∧ IsMeanSquareContinuous X P) := rfl

/-- Characterization of `IsMQM`. -/
@[simp, grind =] theorem isMQM_iff {X : ℝ → Ω → ℝ} {P : Measure Ω} :
    IsMQM X P ↔ IsProbabilityMeasure P ∧ (∀ t : ℝ, Measurable (X t)) ∧
      (∀ t : ℝ, MemLp (X t) 2 P) ∧ IsMeanSquareContinuous X P := Iff.rfl

/-- An `IsMQM` is defined over a probability measure. -/
theorem IsMQM.isProbabilityMeasure {X : ℝ → Ω → ℝ} {P : Measure Ω} (h : IsMQM X P) :
    IsProbabilityMeasure P := h.1
/-- Every marginal `X t` of an `IsMQM` is measurable. -/
theorem IsMQM.measurable {X : ℝ → Ω → ℝ} {P : Measure Ω} (h : IsMQM X P) (t : ℝ) :
    Measurable (X t) := h.2.1 t
/-- Every marginal `X t` of an `IsMQM` belongs to $L^2(P)$. -/
theorem IsMQM.memLp {X : ℝ → Ω → ℝ} {P : Measure Ω} (h : IsMQM X P) (t : ℝ) :
    MemLp (X t) 2 P := h.2.2.1 t
/-- Every `IsMQM` is mean-square continuous. -/
theorem IsMQM.isMeanSquareContinuous {X : ℝ → Ω → ℝ} {P : Measure Ω} (h : IsMQM X P) :
    IsMeanSquareContinuous X P := h.2.2.2
/-- Every marginal `X t` of an `IsMQM` is Bochner integrable. -/
theorem IsMQM.integrable {X : ℝ → Ω → ℝ} {P : Measure Ω} (h : IsMQM X P) (t : ℝ) :
    Integrable (X t) P := by
  have : IsProbabilityMeasure P := h.isProbabilityMeasure; exact (h.memLp t).integrable one_le_two
/-- Product integrability of `X t * X s` for any `IsMQM` (`(P2)`). -/
theorem IsMQM.integrable_mul {X : ℝ → Ω → ℝ} {P : Measure Ω} (h : IsMQM X P) (t s : ℝ) :
    Integrable (fun ω ↦ X t ω * X s ω) P := (h.memLp t).integrable_mul (h.memLp s)
/-- Finiteness of the two-point integral (`HasFiniteIntegral`) for any `IsMQM` (`(P2)`). -/
theorem IsMQM.twoPoint_finite {X : ℝ → Ω → ℝ} {P : Measure Ω} (h : IsMQM X P) (t s : ℝ) :
    HasFiniteIntegral (fun ω ↦ X t ω * X s ω) P := (h.integrable_mul t s).hasFiniteIntegral
/-- Extended-nonnegative finiteness of the two-point product moment for any `IsMQM` (`(P2)`). -/
theorem IsMQM.lintegral_enorm_mul_lt_top {X : ℝ → Ω → ℝ} {P : Measure Ω} (h : IsMQM X P)
    (t s : ℝ) : (∫⁻ ω, ‖X t ω * X s ω‖ₑ ∂P) < ⊤ := (h.twoPoint_finite t s).lt_top

/-- Properties `(P1)` and `(P2)` imply joint continuity of the two-point Schwinger function
$(t, s) \mapsto G^{(2)}(t, s)$ on $\mathbb{R} \times \mathbb{R}$ (line 285 & footnote 4). -/
theorem IsMQM.continuous_twoPoint {X : ℝ → Ω → ℝ} {P : Measure Ω} (h : IsMQM X P) :
    Continuous (fun p : ℝ × ℝ ↦ schwinger X P ![p.1, p.2]) := by
  rw [continuous_iff_continuousAt]; rintro ⟨t₀, s₀⟩
  rw [ContinuousAt, ← tendsto_sub_nhds_zero_iff, tendsto_zero_iff_abs_tendsto_zero]
  have h1_lim : Tendsto (fun p : ℝ × ℝ ↦ Real.sqrt (∫ ω, (X p.1 ω - X t₀ ω) ^ 2 ∂P))
      (𝓝 (t₀, s₀)) (𝓝 0) := by
    rw [← Real.sqrt_zero]
    exact ((h.isMeanSquareContinuous t₀).comp (continuous_fst.tendsto (t₀, s₀))).sqrt
  have h2_lim : Tendsto (fun p : ℝ × ℝ ↦ Real.sqrt (∫ ω, (X p.2 ω - X s₀ ω) ^ 2 ∂P))
      (𝓝 (t₀, s₀)) (𝓝 0) := by
    rw [← Real.sqrt_zero]
    exact ((h.isMeanSquareContinuous s₀).comp (continuous_snd.tendsto (t₀, s₀))).sqrt
  have hs_ev := ((h.isMeanSquareContinuous s₀).comp (continuous_snd.tendsto (t₀, s₀))).eventually
    (Iic_mem_nhds zero_lt_one)
  let M : ℝ := Real.sqrt (2 + 2 * ∫ ω, (X s₀ ω) ^ 2 ∂P)
  have hterm1 : Tendsto (fun p : ℝ × ℝ ↦ Real.sqrt (∫ ω, (X p.1 ω - X t₀ ω) ^ 2 ∂P) *
      Real.sqrt (∫ ω, (X p.2 ω) ^ 2 ∂P)) (𝓝 (t₀, s₀)) (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa only [zero_mul] using h1_lim.mul_const M)
      (Filter.Eventually.of_forall fun p ↦ mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) ?_
    filter_upwards [hs_ev] with p hp
    refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (Real.sqrt_nonneg _)
    have hint1 : Integrable (fun ω ↦ 2 * (X p.2 ω - X s₀ ω) ^ 2) P :=
      ((h.memLp p.2).sub (h.memLp s₀)).integrable_sq.const_mul 2
    have hint2 : Integrable (fun ω ↦ 2 * (X s₀ ω) ^ 2) P :=
      (h.memLp s₀).integrable_sq.const_mul 2
    have hpt (ω : Ω) : (X p.2 ω) ^ 2 ≤ 2 * (X p.2 ω - X s₀ ω) ^ 2 + 2 * (X s₀ ω) ^ 2 := by
      have : 0 ≤ (X p.2 ω - 2 * X s₀ ω) ^ 2 := sq_nonneg _; nlinarith
    have hle := integral_mono (h.memLp p.2).integrable_sq (hint1.add hint2) hpt
    change (∫ ω, (X p.2 ω) ^ 2 ∂P) ≤
      (∫ ω, (2 * (X p.2 ω - X s₀ ω) ^ 2 + 2 * (X s₀ ω) ^ 2) ∂P) at hle
    dsimp only [Function.comp_apply] at hp
    rw [integral_add hint1 hint2, integral_const_mul, integral_const_mul] at hle; linarith
  have hterm2 := by simpa only [mul_zero] using h2_lim.const_mul (Real.sqrt (∫ ω, (X t₀ ω) ^ 2 ∂P))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa only [add_zero] using hterm1.add hterm2) (fun _ ↦ abs_nonneg _) fun p ↦ ?_
  dsimp only [Function.comp_apply]
  simp only [schwinger_two_eq]
  have hint_a : Integrable (fun ω ↦ (X p.1 ω - X t₀ ω) * X p.2 ω) P :=
    ((h.memLp p.1).sub (h.memLp t₀)).integrable_mul (h.memLp p.2)
  have hint_b : Integrable (fun ω ↦ X t₀ ω * (X p.2 ω - X s₀ ω)) P :=
    (h.memLp t₀).integrable_mul ((h.memLp p.2).sub (h.memLp s₀))
  have hint_ab : Integrable (fun ω ↦
      (X p.1 ω - X t₀ ω) * X p.2 ω + X t₀ ω * (X p.2 ω - X s₀ ω)) P := hint_a.add hint_b
  have hsub : (∫ ω, X p.1 ω * X p.2 ω ∂P) - (∫ ω, X t₀ ω * X s₀ ω ∂P) =
      (∫ ω, (X p.1 ω - X t₀ ω) * X p.2 ω ∂P) + (∫ ω, X t₀ ω * (X p.2 ω - X s₀ ω) ∂P) := by
    rw [← integral_add hint_a hint_b,
      show (fun ω ↦ X p.1 ω * X p.2 ω) =
        fun ω ↦ ((X p.1 ω - X t₀ ω) * X p.2 ω + X t₀ ω * (X p.2 ω - X s₀ ω)) +
          X t₀ ω * X s₀ ω from funext fun _ ↦ by ring,
      integral_add hint_ab (h.integrable_mul t₀ s₀), add_sub_cancel_right]
  rw [hsub]
  exact (abs_add_le _ _).trans (add_le_add
    (abs_integral_mul_le_sqrt_mul_sqrt ((h.memLp p.1).sub (h.memLp t₀)) (h.memLp p.2))
    (abs_integral_mul_le_sqrt_mul_sqrt (h.memLp t₀) ((h.memLp p.2).sub (h.memLp s₀))))

/-- Centering a stochastic process `X` by subtracting its mean $t \mapsto \langle X(t) \rangle$
(eq. 2.13). -/
noncomputable def centerProcess (X : ℝ → Ω → ℝ) (P : Measure Ω) (t : ℝ) (ω : Ω) : ℝ :=
  X t ω - ∫ ω', X t ω' ∂P

/-- Pointwise evaluation of `centerProcess`. -/
@[simp, grind =] theorem centerProcess_apply (X : ℝ → Ω → ℝ) (P : Measure Ω) (t : ℝ) (ω : Ω) :
    centerProcess X P t ω = X t ω - ∫ ω', X t ω' ∂P := rfl

/-- Centering an `IsMQM` process preserves `IsMQM` and produces zero mean at every time
(eq. 2.13). -/
theorem IsMQM.sub_mean {X : ℝ → Ω → ℝ} {P : Measure Ω} (h : IsMQM X P) :
    IsMQM (fun t ω ↦ X t ω - ∫ ω', X t ω' ∂P) P ∧
      ∀ t : ℝ, (∫ ω, (X t ω - ∫ ω', X t ω' ∂P) ∂P) = 0 := by
  have : IsProbabilityMeasure P := h.isProbabilityMeasure
  let μ : ℝ → ℝ := fun t ↦ ∫ ω', X t ω' ∂P
  refine ⟨⟨h.isProbabilityMeasure, fun t ↦ (h.measurable t).sub measurable_const,
    fun t ↦ (h.memLp t).sub (memLp_const (μ t)), fun s ↦ ?_⟩, fun t ↦ ?_⟩
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (h.isMeanSquareContinuous s) (fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) fun t ↦ ?_
    have hint_diff : Integrable (fun ω ↦ 2 * (μ t - μ s) * (X t ω - X s ω)) P :=
      ((h.integrable t).sub (h.integrable s)).const_mul (2 * (μ t - μ s))
    have hint_sq : Integrable (fun ω ↦ (X t ω - X s ω) ^ 2) P :=
      ((h.memLp t).sub (h.memLp s)).integrable_sq
    have hμ_diff : μ t - μ s = ∫ ω, (X t ω - X s ω) ∂P :=
      (integral_sub (h.integrable t) (h.integrable s)).symm
    have h1 : (∫ ω, ((X t ω - μ t) - (X s ω - μ s)) ^ 2 ∂P) =
        (∫ ω, ((X t ω - X s ω) ^ 2 - 2 * (μ t - μ s) * (X t ω - X s ω)) ∂P) +
          ∫ _, (μ t - μ s) ^ 2 ∂P := by
      rw [show (fun ω ↦ ((X t ω - μ t) - (X s ω - μ s)) ^ 2) =
        fun ω ↦ ((X t ω - X s ω) ^ 2 - 2 * (μ t - μ s) * (X t ω - X s ω)) + (μ t - μ s) ^ 2
        from funext fun _ ↦ by ring]
      exact integral_add (hint_sq.sub hint_diff) (integrable_const _)
    have h2 : (∫ ω, ((X t ω - X s ω) ^ 2 - 2 * (μ t - μ s) * (X t ω - X s ω)) ∂P) =
        (∫ ω, (X t ω - X s ω) ^ 2 ∂P) - 2 * (μ t - μ s) * ∫ ω, (X t ω - X s ω) ∂P := by
      rw [integral_sub hint_sq hint_diff, integral_const_mul]
    rw [h1, h2, integral_const]; simp only [probReal_univ, one_smul, ← hμ_diff]
    linarith [sq_nonneg (μ t - μ s)]
  · rw [integral_sub (h.integrable t) (integrable_const (μ t)), integral_const]; simp [μ]

/-- `centerProcess X P` is an `IsMQM` whenever `X` is. -/
theorem IsMQM.isMQM_centerProcess {X : ℝ → Ω → ℝ} {P : Measure Ω} (h : IsMQM X P) :
    IsMQM (centerProcess X P) P := h.sub_mean.1

/-- `centerProcess X P` has zero mean at every time whenever `X` is an `IsMQM`. -/
theorem IsMQM.integral_centerProcess_eq_zero {X : ℝ → Ω → ℝ} {P : Measure Ω} (h : IsMQM X P)
    (t : ℝ) : (∫ ω, centerProcess X P t ω ∂P) = 0 := h.sub_mean.2 t

/-- Under a Kolmogorov moment bound on `Set.Icc a b` (`a ≤ b`), any `IsMQM` process admits a
modification on `Set.Icc a b` whose sample paths are everywhere continuous (line 285). -/
theorem IsMQM.exists_holderModification_Icc {X : ℝ → Ω → ℝ} {P : Measure Ω} (h : IsMQM X P)
    {a b : ℝ} (hab : a ≤ b)
    (hkol : ∃ p C α : ℝ, 0 < p ∧ 0 ≤ C ∧ 1 < α ∧
      (∀ t s : ℝ, t ∈ Set.Icc a b → s ∈ Set.Icc a b →
        Integrable (fun ω ↦ |X t ω - X s ω| ^ p) P) ∧
      ∀ t s : ℝ, t ∈ Set.Icc a b → s ∈ Set.Icc a b →
        ∫ ω, |X t ω - X s ω| ^ p ∂P ≤ C * |t - s| ^ α) :
    ∃ Y : Set.Icc a b → Ω → ℝ,
      ProbabilityTheory.IsModification P (fun t : Set.Icc a b ↦ X t.1) Y ∧
      ∀ ω : Ω, Continuous (Y · ω) := by
  obtain ⟨p, C, α, hp, hC, hα, hint, hbound⟩ := hkol
  have hK : ProbabilityTheory.IsKolmogorovProcess (fun t : Set.Icc a b ↦ X t.1) P p α ⟨C, hC⟩ := by
    refine ProbabilityTheory.IsKolmogorovProcess.mk_of_secondCountableTopology
      (fun t ↦ h.measurable t.1) (fun s t ↦ ?_) hp (zero_lt_one.trans hα)
    have h1 : (fun ω ↦ edist (X s.1 ω) (X t.1 ω) ^ p) =
        fun ω ↦ ENNReal.ofReal (|X s.1 ω - X t.1 ω| ^ p) := by
      ext ω; rw [edist_dist, Real.dist_eq, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp.le]
    rw [h1, ← ofReal_integral_eq_lintegral_ofReal (hint s.1 t.1 s.2 t.2)
      (Filter.Eventually.of_forall fun ω ↦ Real.rpow_nonneg (abs_nonneg _) p)]
    calc ENNReal.ofReal (∫ ω, |X s.1 ω - X t.1 ω| ^ p ∂P)
        ≤ ENNReal.ofReal (C * |s.1 - t.1| ^ α) := ENNReal.ofReal_le_ofReal (hbound s.1 t.1 s.2 t.2)
      _ = ENNReal.ofNNReal ⟨C, hC⟩ * edist s t ^ α := by
          rw [ENNReal.ofReal_mul hC, ENNReal.ofReal_eq_coe_nnreal hC, Subtype.edist_eq, edist_dist,
            Real.dist_eq, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (zero_lt_one.trans hα).le]
          rfl
  obtain ⟨Y, hmod, hcont, _, _⟩ := hK.IsAEKolmogorovProcess.exists_holderModification_Icc hab hα
  exact ⟨Y, hmod, hcont⟩

/-- Special case of `IsMQM.exists_holderModification_Icc` for quadratic ($p = 2$) mean-square
Hölder increments, where integrability of $|X(t) - X(s)|^2$ is automatic from `IsMQM`. -/
theorem IsMQM.exists_holderModification_Icc_of_sq_bound {X : ℝ → Ω → ℝ} {P : Measure Ω}
    (h : IsMQM X P) {a b : ℝ} (hab : a ≤ b)
    (hkol : ∃ C α : ℝ, 0 ≤ C ∧ 1 < α ∧
      ∀ t s : ℝ, t ∈ Set.Icc a b → s ∈ Set.Icc a b →
        ∫ ω, (X t ω - X s ω) ^ 2 ∂P ≤ C * |t - s| ^ α) :
    ∃ Y : Set.Icc a b → Ω → ℝ,
      ProbabilityTheory.IsModification P (fun t : Set.Icc a b ↦ X t.1) Y ∧
      ∀ ω : Ω, Continuous (Y · ω) := by
  obtain ⟨C, α, hC, hα, hbound⟩ := hkol
  exact h.exists_holderModification_Icc hab ⟨2, C, α, zero_lt_two, hC, hα,
    fun t s _ _ ↦ by simpa [Real.rpow_two] using ((h.memLp t).sub (h.memLp s)).integrable_sq,
    fun t s ht hs ↦ by simpa [Real.rpow_two] using hbound t s ht hs⟩

end QuantumModels

/-! ### 2. Equivalence of Finite-Dimensional Distributions (Section 3.1) -/

section FiniteDimEquivalence
variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']

/-- Equivalence of stochastic processes by equality of all finite-dimensional joint probability
distributions (Section 3.1). -/
def HasSameFiniteDimLaws (X : ℝ → Ω → ℝ) (P : Measure Ω) (Y : ℝ → Ω' → ℝ)
    (P' : Measure Ω') : Prop :=
  ∀ (n : ℕ) (t : Fin n → ℝ),
    P.map (fun ω (i : Fin n) ↦ X (t i) ω) = P'.map (fun ω' (i : Fin n) ↦ Y (t i) ω')

/-- Definitional unfolding of `HasSameFiniteDimLaws`. -/
theorem hasSameFiniteDimLaws_def (X : ℝ → Ω → ℝ) (P : Measure Ω) (Y : ℝ → Ω' → ℝ)
    (P' : Measure Ω') : HasSameFiniteDimLaws X P Y P' = (∀ (n : ℕ) (t : Fin n → ℝ),
      P.map (fun ω (i : Fin n) ↦ X (t i) ω) = P'.map (fun ω' (i : Fin n) ↦ Y (t i) ω')) := rfl

/-- Characterization of `HasSameFiniteDimLaws`. -/
@[simp, grind =] theorem hasSameFiniteDimLaws_iff {X : ℝ → Ω → ℝ} {P : Measure Ω}
    {Y : ℝ → Ω' → ℝ} {P' : Measure Ω'} : HasSameFiniteDimLaws X P Y P' ↔ ∀ (n : ℕ) (t : Fin n → ℝ),
      P.map (fun ω (i : Fin n) ↦ X (t i) ω) = P'.map (fun ω' (i : Fin n) ↦ Y (t i) ω') := Iff.rfl

/-- Characterization of `HasSameFiniteDimLaws` in terms of `finiteDimLaw`. -/
theorem hasSameFiniteDimLaws_iff_finiteDimLaw {X : ℝ → Ω → ℝ} {P : Measure Ω} {Y : ℝ → Ω' → ℝ}
    {P' : Measure Ω'} : HasSameFiniteDimLaws X P Y P' ↔
      ∀ (n : ℕ) (t : Fin n → ℝ), finiteDimLaw X P t = finiteDimLaw Y P' t := Iff.rfl

/-- Reflexivity of `HasSameFiniteDimLaws`. -/
theorem HasSameFiniteDimLaws.refl (X : ℝ → Ω → ℝ) (P : Measure Ω) :
    HasSameFiniteDimLaws X P X P := fun _ _ ↦ rfl

/-- Symmetry of `HasSameFiniteDimLaws`. -/
theorem HasSameFiniteDimLaws.symm {X : ℝ → Ω → ℝ} {P : Measure Ω} {Y : ℝ → Ω' → ℝ}
    {P' : Measure Ω'} (h : HasSameFiniteDimLaws X P Y P') : HasSameFiniteDimLaws Y P' X P :=
  fun n t ↦ (h n t).symm

/-- Transitivity of `HasSameFiniteDimLaws`. -/
theorem HasSameFiniteDimLaws.trans {Ω₃ : Type*} [MeasurableSpace Ω₃] {X₁ : ℝ → Ω → ℝ}
    {P₁ : Measure Ω} {X₂ : ℝ → Ω' → ℝ} {P₂ : Measure Ω'} {X₃ : ℝ → Ω₃ → ℝ} {P₃ : Measure Ω₃}
    (h₁₂ : HasSameFiniteDimLaws X₁ P₁ X₂ P₂) (h₂₃ : HasSameFiniteDimLaws X₂ P₂ X₃ P₃) :
    HasSameFiniteDimLaws X₁ P₁ X₃ P₃ := fun n t ↦ (h₁₂ n t).trans (h₂₃ n t)

/-- Equivalent measurable processes have identical cylindrical expectations. -/
theorem HasSameFiniteDimLaws.integral_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [OpensMeasurableSpace E] [SecondCountableTopology E] {X : ℝ → Ω → ℝ}
    {P : Measure Ω} {Y : ℝ → Ω' → ℝ} {P' : Measure Ω'} (h : HasSameFiniteDimLaws X P Y P')
    (hX : ∀ t : ℝ, Measurable (X t)) (hY : ∀ t : ℝ, Measurable (Y t)) {n : ℕ}
    (t : Fin n → ℝ) {φ : (Fin n → ℝ) → E} (hφ : Measurable φ) :
    (∫ ω, φ (fun i ↦ X (t i) ω) ∂P) = ∫ ω', φ (fun i ↦ Y (t i) ω') ∂P' := by
  rw [← integral_finiteDimLaw hX t hφ, ← integral_finiteDimLaw hY t hφ]
  exact congrArg (∫ x, φ x ∂·) (h n t)

/-- Equivalent measurable processes have identical Schwinger correlation functions. -/
theorem HasSameFiniteDimLaws.schwinger_eq {X : ℝ → Ω → ℝ} {P : Measure Ω} {Y : ℝ → Ω' → ℝ}
    {P' : Measure Ω'} (h : HasSameFiniteDimLaws X P Y P') (hX : ∀ t : ℝ, Measurable (X t))
    (hY : ∀ t : ℝ, Measurable (Y t)) {n : ℕ} (t : Fin n → ℝ) :
    schwinger X P t = schwinger Y P' t := by
  rw [schwinger_eq_integral_finiteDimLaw hX t, schwinger_eq_integral_finiteDimLaw hY t]
  exact congrArg (∫ x, ∏ i : Fin n, x i ∂·) (h n t)

/-- `IsMQM` is preserved under `HasSameFiniteDimLaws` for measurable processes on probability
spaces. -/
theorem IsMQM.of_hasSameFiniteDimLaws {X : ℝ → Ω → ℝ} {P : Measure Ω} (hX : IsMQM X P)
    {Y : ℝ → Ω' → ℝ} {P' : Measure Ω'} [IsProbabilityMeasure P']
    (hY_meas : ∀ t : ℝ, Measurable (Y t)) (hsame : HasSameFiniteDimLaws X P Y P') :
    IsMQM Y P' := by
  refine ⟨inferInstance, hY_meas, fun t ↦ ?_, fun s ↦ ?_⟩
  · have h1 : P'.map (Y t) = P.map (X t) := by
      have hm := congrArg (Measure.map fun x : Fin 1 → ℝ ↦ x 0) (hsame 1 fun _ ↦ t).symm
      rw [Measure.map_map (measurable_pi_apply (0 : Fin 1))
        (Measurable.of_eval fun _ ↦ hY_meas t), Measure.map_map (measurable_pi_apply (0 : Fin 1))
        (Measurable.of_eval fun _ ↦ hX.measurable t)] at hm
      exact hm
    have hid_x : MemLp (id : ℝ → ℝ) 2 (P.map (X t)) :=
      (memLp_map_measure_iff (aestronglyMeasurable_id : AEStronglyMeasurable (id : ℝ → ℝ) _)
        (hX.measurable t).aemeasurable).mpr (hX.memLp t)
    rw [← h1] at hid_x
    exact (memLp_map_measure_iff (aestronglyMeasurable_id : AEStronglyMeasurable (id : ℝ → ℝ) _)
      (hY_meas t).aemeasurable).mp hid_x
  · have heq : (fun t : ℝ ↦ ∫ ω', (Y t ω' - Y s ω') ^ 2 ∂P') =
        fun t : ℝ ↦ ∫ ω, (X t ω - X s ω) ^ 2 ∂P := by
      ext t
      have h1 := hsame.integral_comp hX.measurable hY_meas ![t, s]
        (((measurable_pi_apply 0).sub (measurable_pi_apply 1)).pow_const 2)
      simpa only [Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one] using h1.symm
    rw [heq]; exact hX.isMeanSquareContinuous s

end FiniteDimEquivalence

/-! ### 3. Neural Networks, NN-SP, and NN-QM (Section 2.3) -/

section NeuralNetworks

/-- A neural network `(φ_θ, P(θ))` for 1D Euclidean quantum mechanics: a parameter space `Θ`
equipped with a probability measure `paramMeasure` and a parameterized family of functions
`arch : Θ → ℝ → ℝ` whose time-slices `θ ↦ arch θ t` are measurable (Section 2.3). -/
@[ext]
structure NeuralNetwork (Θ : Type*) [MeasurableSpace Θ] where
  /-- Probability distribution $P(\theta)$ over neural network parameters. -/
  paramMeasure : Measure Θ
  /-- Normalization condition $\int d\theta\, P(\theta) = 1$. -/
  isProbabilityMeasure : IsProbabilityMeasure paramMeasure
  /-- Neural network architecture $\phi_\theta(t)$. -/
  arch : Θ → ℝ → ℝ
  /-- Measurability of each time-slice $\theta \mapsto \phi_\theta(t)$. -/
  measurable_arch : ∀ t : ℝ, Measurable (fun θ ↦ arch θ t)

instance {Θ : Type*} [MeasurableSpace Θ] (nn : NeuralNetwork Θ) :
    IsProbabilityMeasure nn.paramMeasure := nn.isProbabilityMeasure

/-- The stochastic process $t \mapsto (\theta \mapsto \phi_\theta(t))$ generated by `nn`. -/
def NeuralNetwork.process {Θ : Type*} [MeasurableSpace Θ] (nn : NeuralNetwork Θ) :
    ℝ → Θ → ℝ := fun t θ ↦ nn.arch θ t

/-- Pointwise evaluation of `NeuralNetwork.process`. -/
@[simp, grind =] theorem NeuralNetwork.process_apply {Θ : Type*} [MeasurableSpace Θ]
    (nn : NeuralNetwork Θ) (t : ℝ) (θ : Θ) : nn.process t θ = nn.arch θ t := rfl

/-- Measurability of each time-slice of `NeuralNetwork.process`. -/
theorem NeuralNetwork.measurable_process {Θ : Type*} [MeasurableSpace Θ] (nn : NeuralNetwork Θ)
    (t : ℝ) : Measurable (nn.process t) := nn.measurable_arch t

/-- Parameter-space integral formula for Schwinger correlation functions of a neural network
(eq. 2.11): $G^{(n)}(t_1, \ldots, t_n) = \int d\theta\, P(\theta)\, \phi_\theta(t_1) \cdots
\phi_\theta(t_n)$. -/
theorem NeuralNetwork.schwinger_eq {Θ : Type*} [MeasurableSpace Θ] (nn : NeuralNetwork Θ)
    {n : ℕ} (t : Fin n → ℝ) : schwinger nn.process nn.paramMeasure t =
      ∫ θ, ∏ i : Fin n, nn.arch θ (t i) ∂nn.paramMeasure := rfl

/-- A stochastic process `(X, P)` is a neural network stochastic process (`NN-SP`) if it has the
same finite-dimensional distributions as `nn.process` for some neural network `nn`
(Section 2.3). -/
def IsNNSP {Ω : Type*} [MeasurableSpace Ω] (X : ℝ → Ω → ℝ) (P : Measure Ω) : Prop :=
  ∃ (Θ : Type) (_ : MeasurableSpace Θ) (nn : NeuralNetwork Θ),
    HasSameFiniteDimLaws X P nn.process nn.paramMeasure

/-- Definitional unfolding of `IsNNSP`. -/
theorem isNNSP_def {Ω : Type*} [MeasurableSpace Ω] (X : ℝ → Ω → ℝ) (P : Measure Ω) :
    IsNNSP X P = (∃ (Θ : Type) (_ : MeasurableSpace Θ) (nn : NeuralNetwork Θ),
      HasSameFiniteDimLaws X P nn.process nn.paramMeasure) := rfl

/-- Characterization of `IsNNSP`. -/
@[simp, grind =] theorem isNNSP_iff {Ω : Type*} [MeasurableSpace Ω] {X : ℝ → Ω → ℝ}
    {P : Measure Ω} : IsNNSP X P ↔ ∃ (Θ : Type) (_ : MeasurableSpace Θ) (nn : NeuralNetwork Θ),
      HasSameFiniteDimLaws X P nn.process nn.paramMeasure := Iff.rfl

/-- Every measurable stochastic process on a probability space admits a neural network
representation on path space $\Theta = \mathbb{R} \to \mathbb{R}$ (Section 2.3, line 390). -/
theorem isNNSP_of_measurable {Ω : Type*} [MeasurableSpace Ω] {X : ℝ → Ω → ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hX : ∀ t : ℝ, Measurable (X t)) : IsNNSP X P := by
  let Φ : Ω → (ℝ → ℝ) := fun ω t ↦ X t ω
  have hΦ : Measurable Φ := Measurable.of_eval hX
  let nn : NeuralNetwork (ℝ → ℝ) :=
    { paramMeasure := P.map Φ, isProbabilityMeasure := inferInstance,
      arch := fun θ t ↦ θ t, measurable_arch := fun t ↦ measurable_pi_apply t }
  refine ⟨ℝ → ℝ, inferInstance, nn, fun n t ↦ ?_⟩
  change P.map (fun ω (i : Fin n) ↦ X (t i) ω) = (P.map Φ).map (fun θ (i : Fin n) ↦ θ (t i))
  rw [Measure.map_map (Measurable.of_eval fun i ↦ measurable_pi_apply (t i)) hΦ]; rfl

/-- Every neural network defines an `NN-SP`. -/
theorem NeuralNetwork.isNNSP {Θ : Type*} [MeasurableSpace Θ] (nn : NeuralNetwork Θ) :
    IsNNSP nn.process nn.paramMeasure := isNNSP_of_measurable nn.measurable_process

/-- Every minimal quantum mechanical model (`IsMQM`) is a neural network stochastic process
(`MQM ⊂ NN-SP`, Figure 1). -/
theorem IsMQM.isNNSP {Ω : Type*} [MeasurableSpace Ω] {X : ℝ → Ω → ℝ} {P : Measure Ω}
    (h : IsMQM X P) : IsNNSP X P := by
  have : IsProbabilityMeasure P := h.isProbabilityMeasure; exact isNNSP_of_measurable h.measurable

/-- A neural network `nn` defines a neural network quantum mechanical model (`NN-QM`) when its
induced process `nn.process` is a minimal quantum mechanical model (`IsMQM`) under
`nn.paramMeasure` (Section 2.3). -/
def IsNNQM {Θ : Type*} [MeasurableSpace Θ] (nn : NeuralNetwork Θ) : Prop :=
  IsMQM nn.process nn.paramMeasure

/-- Definitional unfolding of `IsNNQM`. -/
theorem isNNQM_def {Θ : Type*} [MeasurableSpace Θ] (nn : NeuralNetwork Θ) :
    IsNNQM nn = IsMQM nn.process nn.paramMeasure := rfl

/-- Characterization of `IsNNQM`. -/
@[simp, grind =] theorem isNNQM_iff {Θ : Type*} [MeasurableSpace Θ] {nn : NeuralNetwork Θ} :
    IsNNQM nn ↔ IsMQM nn.process nn.paramMeasure := Iff.rfl

/-- Every `NN-QM` is an `MQM`. -/
theorem IsNNQM.isMQM {Θ : Type*} [MeasurableSpace Θ] {nn : NeuralNetwork Θ} (h : IsNNQM nn) :
    IsMQM nn.process nn.paramMeasure := h

/-- Every `NN-QM` is an `NN-SP`. -/
theorem IsNNQM.isNNSP {Θ : Type*} [MeasurableSpace Θ] {nn : NeuralNetwork Θ} (h : IsNNQM nn) :
    IsNNSP nn.process nn.paramMeasure := h.isMQM.isNNSP

/-- Any neural network having the same finite-dimensional distributions as an `IsMQM` is an
`IsNNQM` (Section 2.3). -/
theorem IsMQM.isNNQM_of_hasSameFiniteDimLaws {Ω Θ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Θ] {X : ℝ → Ω → ℝ} {P : Measure Ω} (hX : IsMQM X P)
    (nn : NeuralNetwork Θ) (hsame : HasSameFiniteDimLaws X P nn.process nn.paramMeasure) :
    IsNNQM nn := hX.of_hasSameFiniteDimLaws nn.measurable_process hsame

/-- Every `IsMQM` can be realized as an `IsNNQM` (Section 2.3). -/
theorem IsMQM.exists_isNNQM {Ω : Type*} [MeasurableSpace Ω] {X : ℝ → Ω → ℝ} {P : Measure Ω}
    (hX : IsMQM X P) :
    ∃ (Θ : Type) (_ : MeasurableSpace Θ) (nn : NeuralNetwork Θ),
      IsNNQM nn ∧ HasSameFiniteDimLaws X P nn.process nn.paramMeasure := by
  obtain ⟨Θ, mΘ, nn, hsame⟩ := hX.isNNSP
  exact ⟨Θ, mΘ, nn, hX.isNNQM_of_hasSameFiniteDimLaws nn hsame, hsame⟩

/-- Benchmark cosine neural network (eq. 2.9):
$\phi_\theta(t) = \cos(t + \theta)$ with $\theta \sim U[0, 2\pi]$. -/
noncomputable def cosNeuralNetwork : NeuralNetwork ℝ where
  paramMeasure := (ENNReal.ofReal (1 / (2 * Real.pi))) • volume.restrict (Set.Icc 0 (2 * Real.pi))
  isProbabilityMeasure := by
    constructor
    rw [smul_apply, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter,
      Real.volume_Icc, sub_zero, smul_eq_mul,
      ← ENNReal.ofReal_mul (one_div_nonneg.mpr (by positivity))]
    have hpi : 2 * Real.pi ≠ 0 := by positivity
    rw [one_div_mul_cancel hpi, ENNReal.ofReal_one]
  arch := fun θ t ↦ Real.cos (t + θ)
  measurable_arch := fun t ↦
    (Real.continuous_cos.comp (continuous_const.add continuous_id)).measurable

/-- Architecture unfolding for `cosNeuralNetwork`. -/
@[simp, grind =] theorem cosNeuralNetwork_arch (θ t : ℝ) :
    cosNeuralNetwork.arch θ t = Real.cos (t + θ) := rfl

/-- Parameter measure unfolding for `cosNeuralNetwork`. -/
theorem cosNeuralNetwork_paramMeasure :
    cosNeuralNetwork.paramMeasure =
      (ENNReal.ofReal (1 / (2 * Real.pi))) • volume.restrict (Set.Icc 0 (2 * Real.pi)) := rfl

/-- `cosNeuralNetwork` is a neural network quantum mechanical model (`IsNNQM`). -/
theorem isNNQM_cosNeuralNetwork : IsNNQM cosNeuralNetwork := by
  refine ⟨cosNeuralNetwork.isProbabilityMeasure, cosNeuralNetwork.measurable_arch,
    fun t ↦ MemLp.of_bound (cosNeuralNetwork.measurable_arch t).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun θ ↦ by rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _),
    fun s ↦ tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using ((continuous_id.sub continuous_const).pow 2 :
        Continuous fun t : ℝ ↦ (t - s) ^ 2).tendsto s)
      (fun t ↦ integral_nonneg fun _ ↦ sq_nonneg _) fun t ↦ ?_⟩
  have hint : Integrable (fun θ ↦ (cosNeuralNetwork.process t θ -
      cosNeuralNetwork.process s θ) ^ 2) cosNeuralNetwork.paramMeasure :=
    (MemLp.of_bound ((cosNeuralNetwork.measurable_arch t).sub
      (cosNeuralNetwork.measurable_arch s)).aestronglyMeasurable 2
      (Filter.Eventually.of_forall fun θ ↦ by
        rw [Real.norm_eq_abs]; dsimp only [cosNeuralNetwork_arch]
        have h1 := Real.abs_cos_le_one (t + θ)
        have h2 := Real.abs_cos_le_one (s + θ)
        exact (abs_sub _ _).trans (by linarith))).integrable_sq
  have hle := integral_mono hint
    (integrable_const (μ := cosNeuralNetwork.paramMeasure) ((t - s) ^ 2)) fun θ ↦ by
    have hcos : |Real.cos (t + θ) - Real.cos (s + θ)| ≤ |t - s| := by
      simpa only [add_sub_add_right_eq_sub] using Real.abs_cos_sub_cos_le (t + θ) (s + θ)
    simpa only [NeuralNetwork.process_apply, cosNeuralNetwork_arch, sq_abs] using
      pow_le_pow_left₀ (abs_nonneg _) hcos 2
  dsimp only [Pi.pow_apply, Pi.sub_apply, id_eq]
  rw [integral_const, probReal_univ, one_smul] at hle
  exact hle

/-- `cosNeuralNetwork` induces an `IsMQM`. -/
theorem isMQM_cosNeuralNetwork :
    IsMQM cosNeuralNetwork.process cosNeuralNetwork.paramMeasure := isNNQM_cosNeuralNetwork

/-- `cosNeuralNetwork` induces an `IsNNSP`. -/
theorem isNNSP_cosNeuralNetwork :
    IsNNSP cosNeuralNetwork.process cosNeuralNetwork.paramMeasure := isNNQM_cosNeuralNetwork.isNNSP

private lemma integral_cosNeuralNetwork_eq_intervalIntegral (f : ℝ → ℝ) :
    (∫ θ, f θ ∂cosNeuralNetwork.paramMeasure) =
      (1 / (2 * Real.pi)) * ∫ θ in (0 : ℝ)..(2 * Real.pi), f θ := by
  rw [cosNeuralNetwork_paramMeasure, integral_smul_measure,
    ENNReal.toReal_ofReal (one_div_nonneg.mpr (by positivity)), smul_eq_mul,
    MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]

/-- The one-point function of `cosNeuralNetwork` vanishes identically:
$\langle \phi_\theta(t) \rangle = 0$. -/
theorem integral_cosNeuralNetwork (t : ℝ) :
    (∫ θ, cosNeuralNetwork.arch θ t ∂cosNeuralNetwork.paramMeasure) = 0 := by
  rw [integral_cosNeuralNetwork_eq_intervalIntegral]
  simp_rw [cosNeuralNetwork_arch]
  have hderiv : ∀ θ ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
      HasDerivAt (fun u : ℝ ↦ Real.sin (t + u)) (Real.cos (t + θ)) θ := fun θ _ ↦ by
    have hlin : HasDerivAt (fun u : ℝ ↦ t + u) 1 θ := by simpa using (hasDerivAt_id θ).const_add t
    rw [show Real.cos (t + θ) = Real.cos (t + θ) * 1 by ring]
    exact (Real.hasDerivAt_sin (t + θ)).comp θ hlin
  have hint : IntervalIntegrable (fun θ : ℝ ↦ Real.cos (t + θ)) volume 0 (2 * Real.pi) :=
    (by fun_prop : Continuous fun θ : ℝ ↦ Real.cos (t + θ)).intervalIntegrable 0 (2 * Real.pi)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint, add_zero,
    Real.sin_add_two_pi, sub_self, mul_zero]

/-- Exact two-point Schwinger function of `cosNeuralNetwork`:
$G^{(2)}(t, s) = \frac{1}{2} \cos(t - s)$. -/
theorem schwinger_two_cosNeuralNetwork (t s : ℝ) :
    schwinger cosNeuralNetwork.process cosNeuralNetwork.paramMeasure ![t, s] =
      (1 / 2) * Real.cos (t - s) := by
  rw [schwinger_two_eq, integral_cosNeuralNetwork_eq_intervalIntegral]
  simp_rw [NeuralNetwork.process_apply, cosNeuralNetwork_arch]
  have htrig : ∀ θ : ℝ, Real.cos (t + θ) * Real.cos (s + θ) =
      (Real.cos (t - s) + Real.cos (t + s + 2 * θ)) / 2 := fun θ ↦ by
    have h1 := Real.cos_sub (t + θ) (s + θ)
    have h2 := Real.cos_add (t + θ) (s + θ)
    have he1 : (t + θ) - (s + θ) = t - s := by ring
    have he2 : (t + θ) + (s + θ) = t + s + 2 * θ := by ring
    rw [he1] at h1; rw [he2] at h2; linarith
  have hderiv : ∀ θ ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
      HasDerivAt (fun u : ℝ ↦ (Real.cos (t - s) * u + Real.sin (t + s + 2 * u) / 2) / 2)
        ((Real.cos (t - s) + Real.cos (t + s + 2 * θ)) / 2) θ := fun θ _ ↦ by
    have hd1 : HasDerivAt (fun u : ℝ ↦ Real.cos (t - s) * u) (Real.cos (t - s)) θ := by
      simpa using (hasDerivAt_id θ).const_mul (Real.cos (t - s))
    have hlin : HasDerivAt (fun u : ℝ ↦ t + s + 2 * u) 2 θ := by
      simpa using ((hasDerivAt_id θ).const_mul 2).const_add (t + s)
    have hd2 : HasDerivAt (fun u : ℝ ↦ Real.sin (t + s + 2 * u) / 2)
        (Real.cos (t + s + 2 * θ)) θ := by
      rw [show Real.cos (t + s + 2 * θ) = Real.cos (t + s + 2 * θ) * 2 / 2 by
        field_simp [(two_ne_zero : (2 : ℝ) ≠ 0)]]
      exact ((Real.hasDerivAt_sin (t + s + 2 * θ)).comp θ hlin).div_const 2
    exact (hd1.add hd2).div_const 2
  have hint : IntervalIntegrable (fun θ : ℝ ↦ (Real.cos (t - s) + Real.cos (t + s + 2 * θ)) / 2)
      volume 0 (2 * Real.pi) :=
    (by fun_prop : Continuous fun θ : ℝ ↦
      (Real.cos (t - s) + Real.cos (t + s + 2 * θ)) / 2).intervalIntegrable 0 (2 * Real.pi)
  rw [intervalIntegral.integral_congr fun θ _ ↦ htrig θ,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint,
    show t + s + 2 * (2 * Real.pi) = (t + s + 2 * Real.pi) + 2 * Real.pi by ring,
    Real.sin_add_two_pi, Real.sin_add_two_pi]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  simp only [mul_zero, add_zero]; field_simp [hpi]; ring

end NeuralNetworks

end Papers.arxiv_2504_05462
