module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Edmund Ross, Claudia Drygala, Leonhard
   Schwarz, Samir Kaiser, Francesca di Mare, Tobias Breiten, Hanno Gottschalk, "When do World
   Models Successfully Learn Dynamical Systems?", arXiv:2507.04898,
   https://arxiv.org/abs/2507.04898. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.ProductMeasure
public import Papers.arxiv_2507_04898.NeuralNetworkApprox
public import Papers.arxiv_2507_04898.PushforwardDensity

import PaperLib.Statistics.Asymptotic.UniformSLLN
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.Probability.Independence.InfinitePi

/-!
# Statistical Operator Learning and PAC Guarantees for World Models

Formalization of Section 3.2 (`\label{sec:OpLearn}`, lines 200–248 of
`Content/Theoretical_Foundations.tex`) and Appendix A.1 (`\label{sec:non_essential_proofs}`,
lines 1–113 of `Content/Appendix/A_1.tex`) of Ross et al., *When do World Models Successfully
Learn Dynamical Systems?* (`arXiv:2507.04898`), under standard Lean axioms.

## Main declarations

- **Population and empirical risks (`eqa:Loss_g`, `eqa:Loss_G`, `A_1.tex:6–13`)**:
  `popLossG`, `popLossRecon`, `trajLossG`, `trajLossRecon`, `empLossG`, `empLossRecon`, and
  unbiasedness `integral_empLossG_infinitePi`, `integral_empLossRecon_infinitePi`.
- **Empirical risk minimization & error decomposition (`eq:ERM`, `eq:ErrorDec`,
  `A_1.tex:17–28`)**:
  `IsERMOn`, `exists_isERMOn_of_isCompact`, `exists_isERMOn_empLossG`,
  `exists_isERMOn_empLossRecon`, `error_decomp_of_isERMOn_le`, `error_decomp_of_isERMOn_sSup`.
- **Theorem 4 (`thm:PAC_gG`, `A_1.tex:14–45`)**:
  `pac_learn_autoregressiveMap` and `pac_learn_reconstructionMap`.
- **Theorem 5 (`thm:autoregPAC`, `A_1.tex:49–113`)**:
  `snocPastSeq`, `operatorRisk`, `operatorRisk_le_three_mul_add`,
  `integral_recon_diff_snoc_le_lipschitz`, `integral_pastSeq_sub_le_popLossG`,
  `integral_flow_sub_recon_le_popLossRecon`, and `pac_learn_autoregressiveOperator`.
- **Intended-domain joint non-vacuity witness (`Fin 1`)**:
  `operatorLearningWitness_joint`.

## Source correspondence & errata

- `Content/Theoretical_Foundations.tex:200–248` and `Content/Appendix/A_1.tex:1–113`.
- Minor typographical discrepancies in `A_1.tex` are resolved consistently with
  `Theoretical_Foundations.tex`:
  1. `A_1.tex:6` writes `(T/Δ - k - 1)` for the index count of `Γ_T \ (Γ_{Δ(k-1)} ∪ {T})`, which
     has `M_steps - k = T/Δ - k` elements (`Finset.Ico k M_steps`, matching `A_1.tex:73`), while
     `Γ_T \ Γ_{Δ(k-1)}` (`Finset.Ico k (M_steps + 1)`) has `M_steps + 1 - k` elements (corrected
     from `T/Δ - k` in `A_1.tex:82`).
  2. `A_1.tex:96` writes `L_{\mathcal{H}_{G,N,T}}` in the denominator of the `ε`-threshold for
     `g`; because `operatorRisk` is an `L²` squared risk, squaring `eq:LipshitzEta_G` yields
     `L_G^2` (guarded as `L_G^2 + 1` to avoid division by zero when `L_G = 0`).
- No formal errata in the main theorems (`thm:PAC_gG`, `thm:autoregPAC`).
-/

public section
noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal InnerProductSpace NNReal

namespace Papers.arxiv_2507_04898

/-! ### 1. Population and empirical risks (`eqa:Loss_g`, `eqa:Loss_G`, `A_1.tex:6–13`) -/

section Risks

variable {n m : ℕ}
  (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
  {L : ℝ≥0} (hf : LipschitzWith L f)
  (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))

/-- Population squared-error risk `L_{g,T}(η_g)` (`eqa:Loss_g`, `Theoretical_Foundations.tex:217`)
averaged over observation indices `l ∈ Finset.Ico k M_steps` (`T = M_steps * Δ`). -/
@[expose] def popLossG (μ : Measure (EuclideanSpace ℝ (Fin n))) (k M_steps : ℕ) (Δ : ℝ)
    (η_g : (Fin k → EuclideanSpace ℝ (Fin m)) → EuclideanSpace ℝ (Fin m)) : ℝ :=
  ((M_steps - k : ℕ) : ℝ)⁻¹ * ∑ l ∈ Finset.Ico k M_steps,
    ∫ x₀, ‖η_g (measurementSeq f hf h k Δ ((l : ℝ) * Δ) x₀) -
      tokenizedOutput f hf h (((l + 1 : ℕ) : ℝ) * Δ) x₀‖ ^ 2 ∂μ
theorem popLossG_def (μ) (k M_steps) (Δ) (η_g) :
    popLossG f hf h μ k M_steps Δ η_g = ((M_steps - k : ℕ) : ℝ)⁻¹ * ∑ l ∈ Finset.Ico k M_steps,
      ∫ x₀, ‖η_g (measurementSeq f hf h k Δ ((l : ℝ) * Δ) x₀) -
        tokenizedOutput f hf h (((l + 1 : ℕ) : ℝ) * Δ) x₀‖ ^ 2 ∂μ := rfl
theorem popLossG_nonneg (μ) (k M_steps) (Δ) (η_g) :
    0 ≤ popLossG f hf h μ k M_steps Δ η_g :=
  mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
    (Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)

/-- Population squared-error reconstruction risk `L_{G,T}(η_G)` (`eqa:Loss_G`,
`Theoretical_Foundations.tex:218`) averaged over `l ∈ Finset.Ico k (M_steps + 1)`. -/
@[expose] def popLossRecon (μ : Measure (EuclideanSpace ℝ (Fin n))) (k M_steps : ℕ) (Δ : ℝ)
    (η_G : (Fin k → EuclideanSpace ℝ (Fin m)) → EuclideanSpace ℝ (Fin n)) : ℝ :=
  ((M_steps + 1 - k : ℕ) : ℝ)⁻¹ * ∑ l ∈ Finset.Ico k (M_steps + 1),
    ∫ x₀, ‖η_G (measurementSeq f hf h k Δ ((l : ℝ) * Δ) x₀) -
      flow f hf ((l : ℝ) * Δ) x₀‖ ^ 2 ∂μ
theorem popLossRecon_def (μ) (k M_steps) (Δ) (η_G) :
    popLossRecon f hf h μ k M_steps Δ η_G =
      ((M_steps + 1 - k : ℕ) : ℝ)⁻¹ * ∑ l ∈ Finset.Ico k (M_steps + 1),
        ∫ x₀, ‖η_G (measurementSeq f hf h k Δ ((l : ℝ) * Δ) x₀) -
          flow f hf ((l : ℝ) * Δ) x₀‖ ^ 2 ∂μ := rfl
theorem popLossRecon_nonneg (μ) (k M_steps) (Δ) (η_G) :
    0 ≤ popLossRecon f hf h μ k M_steps Δ η_G :=
  mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
    (Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)

/-- Single-trajectory squared-error loss for `η_g` from initial state `x₀`. -/
@[expose] def trajLossG (k M_steps : ℕ) (Δ : ℝ)
    (η_g : (Fin k → EuclideanSpace ℝ (Fin m)) → EuclideanSpace ℝ (Fin m))
    (x₀ : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ((M_steps - k : ℕ) : ℝ)⁻¹ * ∑ l ∈ Finset.Ico k M_steps,
    ‖η_g (measurementSeq f hf h k Δ ((l : ℝ) * Δ) x₀) -
      tokenizedOutput f hf h (((l + 1 : ℕ) : ℝ) * Δ) x₀‖ ^ 2
theorem trajLossG_def (k M_steps) (Δ) (η_g) (x₀) :
    trajLossG f hf h k M_steps Δ η_g x₀ = ((M_steps - k : ℕ) : ℝ)⁻¹ * ∑ l ∈ Finset.Ico k M_steps,
      ‖η_g (measurementSeq f hf h k Δ ((l : ℝ) * Δ) x₀) -
        tokenizedOutput f hf h (((l + 1 : ℕ) : ℝ) * Δ) x₀‖ ^ 2 := rfl
theorem trajLossG_nonneg (k M_steps) (Δ) (η_g) (x₀) :
    0 ≤ trajLossG f hf h k M_steps Δ η_g x₀ :=
  mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Single-trajectory squared-error reconstruction loss for `η_G` from initial state `x₀`. -/
@[expose] def trajLossRecon (k M_steps : ℕ) (Δ : ℝ)
    (η_G : (Fin k → EuclideanSpace ℝ (Fin m)) → EuclideanSpace ℝ (Fin n))
    (x₀ : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ((M_steps + 1 - k : ℕ) : ℝ)⁻¹ * ∑ l ∈ Finset.Ico k (M_steps + 1),
    ‖η_G (measurementSeq f hf h k Δ ((l : ℝ) * Δ) x₀) - flow f hf ((l : ℝ) * Δ) x₀‖ ^ 2
theorem trajLossRecon_def (k M_steps) (Δ) (η_G) (x₀) :
    trajLossRecon f hf h k M_steps Δ η_G x₀ =
      ((M_steps + 1 - k : ℕ) : ℝ)⁻¹ * ∑ l ∈ Finset.Ico k (M_steps + 1),
        ‖η_G (measurementSeq f hf h k Δ ((l : ℝ) * Δ) x₀) - flow f hf ((l : ℝ) * Δ) x₀‖ ^ 2 := rfl
theorem trajLossRecon_nonneg (k M_steps) (Δ) (η_G) (x₀) :
    0 ≤ trajLossRecon f hf h k M_steps Δ η_G x₀ :=
  mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Empirical risk `\hat{L}_{g,N,T}(η_g)` (`A_1.tex:6`) over `N` sampled trajectories `ω j`. -/
@[expose] def empLossG (k M_steps N : ℕ) (Δ : ℝ)
    (η_g : (Fin k → EuclideanSpace ℝ (Fin m)) → EuclideanSpace ℝ (Fin m))
    (ω : ℕ → EuclideanSpace ℝ (Fin n)) : ℝ :=
  (N : ℝ)⁻¹ * ∑ j ∈ Finset.range N, trajLossG f hf h k M_steps Δ η_g (ω j)
theorem empLossG_def (k M_steps N) (Δ) (η_g) (ω) :
    empLossG f hf h k M_steps N Δ η_g ω =
      (N : ℝ)⁻¹ * ∑ j ∈ Finset.range N, trajLossG f hf h k M_steps Δ η_g (ω j) := rfl
theorem empLossG_nonneg (k M_steps N) (Δ) (η_g) (ω) :
    0 ≤ empLossG f hf h k M_steps N Δ η_g ω :=
  mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
    (Finset.sum_nonneg fun _ _ ↦ trajLossG_nonneg _ _ _ _ _ _ _ _)

/-- Empirical reconstruction risk `\hat{L}_{G,N,T}(η_G)` (`A_1.tex:7`) over `N` trajectories. -/
@[expose] def empLossRecon (k M_steps N : ℕ) (Δ : ℝ)
    (η_G : (Fin k → EuclideanSpace ℝ (Fin m)) → EuclideanSpace ℝ (Fin n))
    (ω : ℕ → EuclideanSpace ℝ (Fin n)) : ℝ :=
  (N : ℝ)⁻¹ * ∑ j ∈ Finset.range N, trajLossRecon f hf h k M_steps Δ η_G (ω j)
theorem empLossRecon_def (k M_steps N) (Δ) (η_G) (ω) :
    empLossRecon f hf h k M_steps N Δ η_G ω =
      (N : ℝ)⁻¹ * ∑ j ∈ Finset.range N, trajLossRecon f hf h k M_steps Δ η_G (ω j) := rfl
theorem empLossRecon_nonneg (k M_steps N) (Δ) (η_G) (ω) :
    0 ≤ empLossRecon f hf h k M_steps N Δ η_G ω :=
  mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
    (Finset.sum_nonneg fun _ _ ↦ trajLossRecon_nonneg _ _ _ _ _ _ _ _)

end Risks

section RiskProperties

variable {n m dOut : ℕ}
  {X : Set (EuclideanSpace ℝ (Fin n))}
  {ν : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
  {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
  {L : ℝ≥0} {hf : LipschitzWith L f}
  {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}

private lemma integrable_finset_sum_of_mem {α ι : Type*} [MeasurableSpace α]
    {μ : Measure α} (s : Finset ι) {g : ι → α → ℝ} (hg : ∀ i ∈ s, Integrable (g i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, g i x) μ := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s _ ih =>
      simp only [Finset.sum_cons]
      exact (hg a (by simp)).add (ih fun i hi ↦ hg i (by simp [hi]))

private lemma integral_finset_sum_of_integrable {α ι : Type*} [MeasurableSpace α]
    {μ : Measure α} (s : Finset ι) {g : ι → α → ℝ} (hg : ∀ i ∈ s, Integrable (g i) μ) :
    ∫ x, ∑ i ∈ s, g i x ∂μ = ∑ i ∈ s, ∫ x, g i x ∂μ := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s _ ih =>
      simp only [Finset.sum_cons]
      rw [integral_add (hg a (by simp))
        (integrable_finset_sum_of_mem s fun i hi ↦ hg i (by simp [hi])),
        ih fun i hi ↦ hg i (by simp [hi])]

private lemma integrable_of_continuousOn_of_ae_mem
    (hXc : IsCompact X) {μ : Measure (EuclideanSpace ℝ (Fin n))} [IsFiniteMeasure μ]
    (hμX : ∀ᵐ x ∂μ, x ∈ X) {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hφ_meas : Measurable φ) (hφ_cont : ContinuousOn φ X) : Integrable φ μ := by
  obtain ⟨C, hC⟩ := (hXc.image_of_continuousOn hφ_cont.norm).bddAbove
  refine Integrable.of_bound hφ_meas.aestronglyMeasurable (max C 0) ?_
  filter_upwards [hμX] with x hx; exact (hC ⟨x, hx, rfl⟩).trans (le_max_left C 0)

private lemma continuousOn_finset_sum_of_mem {α ι : Type*} [TopologicalSpace α]
    {Y : Set α} (s : Finset ι) {g : ι → α → ℝ} (hg : ∀ i ∈ s, ContinuousOn (g i) Y) :
    ContinuousOn (fun x ↦ ∑ i ∈ s, g i x) Y := by
  induction s using Finset.cons_induction with
  | empty => simpa using continuousOn_const
  | cons a s _ ih =>
      simp only [Finset.sum_cons]
      exact (hg a (by simp)).add (ih fun i hi ↦ hg i (by simp [hi]))

private lemma continuous_finset_sum_of_mem {α ι : Type*} [TopologicalSpace α]
    (s : Finset ι) {g : ι → α → ℝ} (hg : ∀ i ∈ s, Continuous (g i)) :
    Continuous (fun x ↦ ∑ i ∈ s, g i x) := by
  induction s using Finset.cons_induction with
  | empty => simpa using continuous_const
  | cons a s _ ih =>
      simp only [Finset.sum_cons]
      exact (hg a (by simp)).add (ih fun i hi ↦ hg i (by simp [hi]))

private lemma measurable_measurementSeq_apply
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (hf : LipschitzWith L f)
    (hh : Measurable h) (k : ℕ) (Δ t : ℝ) : Measurable (measurementSeq f hf h k Δ t) :=
  Measurable.of_eval fun _ ↦ hh.comp (continuous_flow_apply f hf _).measurable

/-- Single-trajectory grid loss shared between `trajLossG` and `trajLossRecon`. -/
private def trajGridLoss
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (hf : LipschitzWith L f)
    (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (k : ℕ) (S : Finset ℕ)
    (target : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin dOut))
    (Δ : ℝ) (η : (Fin k → EuclideanSpace ℝ (Fin m)) → EuclideanSpace ℝ (Fin dOut))
    (x₀ : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (S.card : ℝ)⁻¹ * ∑ l ∈ S, ‖η (measurementSeq f hf h k Δ ((l : ℝ) * Δ) x₀) - target l x₀‖ ^ 2

private lemma continuousOn_trajGridLoss [IsCompactSmoothDomain X ν]
    (htan : ∀ x ∈ frontier X, ⟪f x, ν x⟫_ℝ = 0) (hh : ContinuousOn h X) (k : ℕ) (S : Finset ℕ)
    {target : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin dOut)}
    (htarg : ∀ l ∈ S, ContinuousOn (target l) X) (Δ : ℝ)
    {η : (Fin k → EuclideanSpace ℝ (Fin m)) → EuclideanSpace ℝ (Fin dOut)}
    (hη : Continuous η) : ContinuousOn (trajGridLoss f hf h k S target Δ η) X :=
  continuousOn_const.mul (continuousOn_finset_sum_of_mem S fun l hl ↦
    (((hη.comp_continuousOn (continuousOn_measurementSeq hf htan hh k Δ _)).sub
      (htarg l hl)).norm.pow 2))

private lemma measurable_trajGridLoss (hh : Measurable h) (k : ℕ) (S : Finset ℕ)
    {target : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin dOut)}
    (htarg : ∀ l ∈ S, Measurable (target l)) (Δ : ℝ)
    {η : (Fin k → EuclideanSpace ℝ (Fin m)) → EuclideanSpace ℝ (Fin dOut)}
    (hη : Continuous η) : Measurable (trajGridLoss f hf h k S target Δ η) :=
  measurable_const.mul (Finset.measurable_sum S fun l hl ↦
    ((hη.measurable.comp (measurable_measurementSeq_apply f hf hh k Δ _)).sub
      (htarg l hl)).norm.pow_const 2)

theorem continuousOn_trajLossG [IsCompactSmoothDomain X ν]
    (htan : ∀ x ∈ frontier X, ⟪f x, ν x⟫_ℝ = 0) (hh : ContinuousOn h X)
    (k M_steps : ℕ) (Δ : ℝ)
    {η_g : (Fin k → EuclideanSpace ℝ (Fin m)) → EuclideanSpace ℝ (Fin m)}
    (hη : Continuous η_g) : ContinuousOn (trajLossG f hf h k M_steps Δ η_g) X := by
  have heq : trajLossG f hf h k M_steps Δ η_g = trajGridLoss f hf h k (Finset.Ico k M_steps)
      (fun l x ↦ tokenizedOutput f hf h (((l + 1 : ℕ) : ℝ) * Δ) x) Δ η_g := by
    ext x₀; simp [trajLossG_def, trajGridLoss]
  rw [heq]
  exact continuousOn_trajGridLoss htan hh k _
    (fun _ _ ↦ continuousOn_tokenizedOutput hf htan hh _) Δ hη

theorem continuousOn_trajLossRecon [IsCompactSmoothDomain X ν]
    (htan : ∀ x ∈ frontier X, ⟪f x, ν x⟫_ℝ = 0) (hh : ContinuousOn h X)
    (k M_steps : ℕ) (Δ : ℝ)
    {η_G : (Fin k → EuclideanSpace ℝ (Fin m)) → EuclideanSpace ℝ (Fin n)}
    (hη : Continuous η_G) : ContinuousOn (trajLossRecon f hf h k M_steps Δ η_G) X := by
  have heq : trajLossRecon f hf h k M_steps Δ η_G =
      trajGridLoss f hf h k (Finset.Ico k (M_steps + 1))
        (fun l x ↦ flow f hf ((l : ℝ) * Δ) x) Δ η_G := by
    ext x₀; simp [trajLossRecon_def, trajGridLoss]
  rw [heq]
  exact continuousOn_trajGridLoss htan hh k _
    (fun _ _ ↦ (continuous_flow_apply f hf _).continuousOn) Δ hη

theorem measurable_trajLossG (hh : Measurable h) (k M_steps : ℕ) (Δ : ℝ)
    {η_g : (Fin k → EuclideanSpace ℝ (Fin m)) → EuclideanSpace ℝ (Fin m)}
    (hη : Continuous η_g) : Measurable (trajLossG f hf h k M_steps Δ η_g) := by
  have heq : trajLossG f hf h k M_steps Δ η_g = trajGridLoss f hf h k (Finset.Ico k M_steps)
      (fun l x ↦ tokenizedOutput f hf h (((l + 1 : ℕ) : ℝ) * Δ) x) Δ η_g := by
    ext x₀; simp [trajLossG_def, trajGridLoss]
  rw [heq]
  exact measurable_trajGridLoss hh k _
    (fun _ _ ↦ hh.comp (continuous_flow_apply f hf _).measurable) Δ hη

theorem measurable_trajLossRecon (hh : Measurable h) (k M_steps : ℕ) (Δ : ℝ)
    {η_G : (Fin k → EuclideanSpace ℝ (Fin m)) → EuclideanSpace ℝ (Fin n)}
    (hη : Continuous η_G) : Measurable (trajLossRecon f hf h k M_steps Δ η_G) := by
  have heq : trajLossRecon f hf h k M_steps Δ η_G =
      trajGridLoss f hf h k (Finset.Ico k (M_steps + 1))
        (fun l x ↦ flow f hf ((l : ℝ) * Δ) x) Δ η_G := by
    ext x₀; simp [trajLossRecon_def, trajGridLoss]
  rw [heq]
  exact measurable_trajGridLoss hh k _
    (fun _ _ ↦ (continuous_flow_apply f hf _).measurable) Δ hη

private lemma integral_empGridLoss_infinitePi [hX : IsCompactSmoothDomain X ν]
    (hf : LipschitzWith L f) (htan : ∀ x ∈ frontier X, ⟪f x, ν x⟫_ℝ = 0)
    (hh_cont : ContinuousOn h X) (hh_meas : Measurable h)
    {μ : Measure (EuclideanSpace ℝ (Fin n))} [IsProbabilityMeasure μ]
    (hμX : ∀ᵐ x ∂μ, x ∈ X) (k : ℕ) (S : Finset ℕ)
    {target : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin dOut)}
    (htarg_cont : ∀ l ∈ S, ContinuousOn (target l) X)
    (htarg_meas : ∀ l ∈ S, Measurable (target l))
    {N : ℕ} (hN : 0 < N) (Δ : ℝ)
    {η : (Fin k → EuclideanSpace ℝ (Fin m)) → EuclideanSpace ℝ (Fin dOut)}
    (hη : Continuous η) :
    ∫ ω, ((N : ℝ)⁻¹ * ∑ j ∈ Finset.range N, trajGridLoss f hf h k S target Δ η (ω j))
        ∂(Measure.infinitePi (fun _ : ℕ ↦ μ)) =
      (S.card : ℝ)⁻¹ * ∑ l ∈ S,
        ∫ x₀, ‖η (measurementSeq f hf h k Δ ((l : ℝ) * Δ) x₀) - target l x₀‖ ^ 2 ∂μ := by
  let P := Measure.infinitePi (fun _ : ℕ ↦ μ)
  have hint_term (l : ℕ) (hl : l ∈ S) : Integrable (fun x₀ ↦
      ‖η (measurementSeq f hf h k Δ ((l : ℝ) * Δ) x₀) - target l x₀‖ ^ 2) μ :=
    integrable_of_continuousOn_of_ae_mem hX.isCompact hμX
      (((hη.measurable.comp (measurable_measurementSeq_apply f hf hh_meas k Δ _)).sub
        (htarg_meas l hl)).norm.pow_const 2)
      (((hη.comp_continuousOn (continuousOn_measurementSeq hf htan hh_cont k Δ _)).sub
        (htarg_cont l hl)).norm.pow 2)
  have hexp : ∫ x₀, trajGridLoss f hf h k S target Δ η x₀ ∂μ =
      (S.card : ℝ)⁻¹ * ∑ l ∈ S,
        ∫ x₀, ‖η (measurementSeq f hf h k Δ ((l : ℝ) * Δ) x₀) - target l x₀‖ ^ 2 ∂μ := by
    simp only [trajGridLoss, integral_const_mul]; congr 1
    exact integral_finset_sum_of_integrable S hint_term
  have hmeas_g : Measurable (trajGridLoss f hf h k S target Δ η) :=
    measurable_trajGridLoss hh_meas k S htarg_meas Δ hη
  have hint_g : Integrable (trajGridLoss f hf h k S target Δ η) μ :=
    integrable_of_continuousOn_of_ae_mem hX.isCompact hμX hmeas_g
      (continuousOn_trajGridLoss htan hh_cont k S htarg_cont Δ hη)
  have hint_j (j : ℕ) : Integrable (fun ω : ℕ → EuclideanSpace ℝ (Fin n) ↦
      trajGridLoss f hf h k S target Δ η (ω j)) P :=
    (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ μ) j).integrable_comp_of_integrable hint_g
  simp only [integral_const_mul]
  rw [integral_finset_sum_of_integrable _ fun j _ ↦ hint_j j]
  have hcoord (j : ℕ) : ∫ ω, trajGridLoss f hf h k S target Δ η (ω j) ∂P =
      (S.card : ℝ)⁻¹ * ∑ l ∈ S,
        ∫ x₀, ‖η (measurementSeq f hf h k Δ ((l : ℝ) * Δ) x₀) - target l x₀‖ ^ 2 ∂μ := by
    have hmap : ∫ y, trajGridLoss f hf h k S target Δ η y
          ∂(Measure.map (fun ω : ℕ → EuclideanSpace ℝ (Fin n) ↦ ω j) P) =
        ∫ ω, trajGridLoss f hf h k S target Δ η (ω j) ∂P :=
      integral_map (measurable_pi_apply j).aemeasurable hmeas_g.aestronglyMeasurable
    rw [(measurePreserving_eval_infinitePi (fun _ : ℕ ↦ μ) j).map_eq] at hmap
    exact hmap.symm.trans hexp
  simp only [hcoord, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  exact inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr hN.ne') _

/-- Unbiasedness of `empLossG` under `Measure.infinitePi (fun _ : ℕ ↦ μ)` (`A_1.tex:12`). -/
theorem integral_empLossG_infinitePi [IsCompactSmoothDomain X ν]
    (htan : ∀ x ∈ frontier X, ⟪f x, ν x⟫_ℝ = 0)
    (hh_cont : ContinuousOn h X) (hh_meas : Measurable h)
    {μ : Measure (EuclideanSpace ℝ (Fin n))} [IsProbabilityMeasure μ]
    (hμX : ∀ᵐ x ∂μ, x ∈ X) (k M_steps : ℕ) {N : ℕ} (hN : 0 < N) (Δ : ℝ)
    {η_g : (Fin k → EuclideanSpace ℝ (Fin m)) → EuclideanSpace ℝ (Fin m)}
    (hη : Continuous η_g) :
    ∫ ω, empLossG f hf h k M_steps N Δ η_g ω ∂(Measure.infinitePi (fun _ : ℕ ↦ μ)) =
      popLossG f hf h μ k M_steps Δ η_g := by
  have h1 := integral_empGridLoss_infinitePi hf htan hh_cont hh_meas hμX k (Finset.Ico k M_steps)
    (target := fun l x ↦ tokenizedOutput f hf h (((l + 1 : ℕ) : ℝ) * Δ) x)
    (fun _ _ ↦ continuousOn_tokenizedOutput hf htan hh_cont _)
    (fun _ _ ↦ hh_meas.comp (continuous_flow_apply f hf _).measurable) hN Δ hη
  simpa only [empLossG_def, trajLossG_def, popLossG_def, trajGridLoss, Nat.card_Ico] using h1

/-- Unbiasedness of `empLossRecon` under `Measure.infinitePi (fun _ : ℕ ↦ μ)` (`A_1.tex:12`). -/
theorem integral_empLossRecon_infinitePi [IsCompactSmoothDomain X ν]
    (htan : ∀ x ∈ frontier X, ⟪f x, ν x⟫_ℝ = 0)
    (hh_cont : ContinuousOn h X) (hh_meas : Measurable h)
    {μ : Measure (EuclideanSpace ℝ (Fin n))} [IsProbabilityMeasure μ]
    (hμX : ∀ᵐ x ∂μ, x ∈ X) (k M_steps : ℕ) {N : ℕ} (hN : 0 < N) (Δ : ℝ)
    {η_G : (Fin k → EuclideanSpace ℝ (Fin m)) → EuclideanSpace ℝ (Fin n)}
    (hη : Continuous η_G) :
    ∫ ω, empLossRecon f hf h k M_steps N Δ η_G ω ∂(Measure.infinitePi (fun _ : ℕ ↦ μ)) =
      popLossRecon f hf h μ k M_steps Δ η_G := by
  have h1 := integral_empGridLoss_infinitePi hf htan hh_cont hh_meas hμX k
    (Finset.Ico k (M_steps + 1)) (target := fun l x ↦ flow f hf ((l : ℝ) * Δ) x)
    (fun _ _ ↦ (continuous_flow_apply f hf _).continuousOn)
    (fun _ _ ↦ (continuous_flow_apply f hf _).measurable) hN Δ hη
  simpa only [empLossRecon_def, trajLossRecon_def, popLossRecon_def, trajGridLoss,
    Nat.card_Ico] using h1

/-- Parameter continuity of `θ ↦ empLossG ... (evalParamSeqTanh θ) ω`. -/
theorem continuous_empLossG_param {W : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (hf : LipschitzWith L f)
    (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (k M_steps N : ℕ) (Δ : ℝ) (ω : ℕ → EuclideanSpace ℝ (Fin n)) :
    Continuous (fun θ : VecParamVec (k * m) m W ↦
      empLossG f hf h k M_steps N Δ (evalParamSeqTanh θ) ω) :=
  continuous_const.mul (continuous_finset_sum_of_mem _ fun j _ ↦
    continuous_const.mul (continuous_finset_sum_of_mem _ fun l _ ↦
      (((continuous_evalParamSeqTanh_param
        (measurementSeq f hf h k Δ ((l : ℝ) * Δ) (ω j))).sub continuous_const).norm).pow 2))

/-- Parameter continuity of `θ ↦ empLossRecon ... (evalParamSeqTanh θ) ω`. -/
theorem continuous_empLossRecon_param {W : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (hf : LipschitzWith L f)
    (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (k M_steps N : ℕ) (Δ : ℝ) (ω : ℕ → EuclideanSpace ℝ (Fin n)) :
    Continuous (fun θ : VecParamVec (k * m) n W ↦
      empLossRecon f hf h k M_steps N Δ (evalParamSeqTanh θ) ω) :=
  continuous_const.mul (continuous_finset_sum_of_mem _ fun j _ ↦
    continuous_const.mul (continuous_finset_sum_of_mem _ fun l _ ↦
      (((continuous_evalParamSeqTanh_param
        (measurementSeq f hf h k Δ ((l : ℝ) * Δ) (ω j))).sub continuous_const).norm).pow 2))

end RiskProperties

/-! ### 2. Empirical risk minimization & error decomposition (`eq:ERM`, `eq:ErrorDec`) -/

section ERM

variable {n m W : ℕ}
  (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
  {L : ℝ≥0} (hf : LipschitzWith L f)
  (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))

/-- `θHat` is an empirical risk minimizer of `Lhat` over parameter set `Θ` (`eq:ERM`). -/
@[expose] def IsERMOn {P : Type*} (Θ : Set P) (Lhat : P → ℝ) (θHat : P) : Prop :=
  θHat ∈ Θ ∧ ∀ θ ∈ Θ, Lhat θHat ≤ Lhat θ

theorem isERMOn_def {P : Type*} (Θ : Set P) (Lhat : P → ℝ) (θHat : P) :
    IsERMOn Θ Lhat θHat = (θHat ∈ Θ ∧ ∀ θ ∈ Θ, Lhat θHat ≤ Lhat θ) := rfl

@[simp, grind =]
theorem isERMOn_iff {P : Type*} {Θ : Set P} {Lhat : P → ℝ} {θHat : P} :
    IsERMOn Θ Lhat θHat ↔ θHat ∈ Θ ∧ ∀ θ ∈ Θ, Lhat θHat ≤ Lhat θ := Iff.rfl

/-- Existence of an empirical risk minimizer on any nonempty compact parameter set `Θ`. -/
theorem exists_isERMOn_of_isCompact {P : Type*} [TopologicalSpace P] {Θ : Set P}
    (hΘ : IsCompact Θ) (hΘne : Θ.Nonempty) {Lhat : P → ℝ} (hLhat : ContinuousOn Lhat Θ) :
    ∃ θHat, IsERMOn Θ Lhat θHat := by
  obtain ⟨θHat, hθHat, hmin⟩ := hΘ.exists_isMinOn hΘne hLhat
  exact ⟨θHat, hθHat, fun θ hθ ↦ hmin hθ⟩

/-- At every trajectory sample `ω`, `empLossG` admits an ERM on `paramCube (k * m) m W M`. -/
theorem exists_isERMOn_empLossG (k M_steps N : ℕ) (Δ : ℝ) {M : ℝ} (hM : 0 ≤ M)
    (ω : ℕ → EuclideanSpace ℝ (Fin n)) :
    ∃ θHat, IsERMOn (paramCube (k * m) m W M)
      (fun θ ↦ empLossG f hf h k M_steps N Δ (evalParamSeqTanh θ) ω) θHat :=
  exists_isERMOn_of_isCompact (isCompact_paramCube (k * m) m W M) (nonempty_paramCube hM)
    (continuous_empLossG_param f hf h k M_steps N Δ ω).continuousOn

/-- At every trajectory sample `ω`, `empLossRecon` admits an ERM on `paramCube (k * m) n W M`. -/
theorem exists_isERMOn_empLossRecon (k M_steps N : ℕ) (Δ : ℝ) {M : ℝ} (hM : 0 ≤ M)
    (ω : ℕ → EuclideanSpace ℝ (Fin n)) :
    ∃ θHat, IsERMOn (paramCube (k * m) n W M)
      (fun θ ↦ empLossRecon f hf h k M_steps N Δ (evalParamSeqTanh θ) ω) θHat :=
  exists_isERMOn_of_isCompact (isCompact_paramCube (k * m) n W M) (nonempty_paramCube hM)
    (continuous_empLossRecon_param f hf h k M_steps N Δ ω).continuousOn

/-- Deterministic ERM excess-risk bound (`A_1.tex:18–23`). -/
theorem error_decomp_of_isERMOn_le {P : Type*} {Θ : Set P} {Lhat Lpop : P → ℝ} {θHat : P}
    (hERM : IsERMOn Θ Lhat θHat) (hnonneg : 0 ≤ Lpop θHat)
    {η : ℝ} (hunif : ∀ θ' ∈ Θ, |Lhat θ' - Lpop θ'| ≤ η) {θ : P} (hθ : θ ∈ Θ) :
    0 ≤ Lpop θHat ∧ Lpop θHat ≤ Lpop θ + 2 * η := by
  refine ⟨hnonneg, ?_⟩
  have h1 : Lpop θHat - Lhat θHat ≤ η :=
    (le_abs_self _).trans ((abs_sub_comm _ _).trans_le (hunif θHat hERM.1))
  have h2 : Lhat θ - Lpop θ ≤ η := (le_abs_self _).trans (hunif θ hθ)
  have h3 : Lhat θHat - Lhat θ ≤ 0 := sub_nonpos.mpr (hERM.2 θ hθ)
  linarith

/-- Supremum ERM error decomposition (`eq:ErrorDec`, `A_1.tex:27`). -/
theorem error_decomp_of_isERMOn_sSup {P : Type*} {Θ : Set P} {Lhat Lpop : P → ℝ} {θHat : P}
    (hERM : IsERMOn Θ Lhat θHat) (hnonneg : 0 ≤ Lpop θHat)
    (hbdd : BddAbove {r : ℝ | ∃ θ' ∈ Θ, r = |Lhat θ' - Lpop θ'|}) {θ : P} (hθ : θ ∈ Θ) :
    0 ≤ Lpop θHat ∧ Lpop θHat ≤
      Lpop θ + 2 * sSup {r : ℝ | ∃ θ' ∈ Θ, r = |Lhat θ' - Lpop θ'|} :=
  error_decomp_of_isERMOn_le hERM hnonneg (fun θ' hθ' ↦ le_csSup hbdd ⟨θ', hθ', rfl⟩) hθ

end ERM

/-! ### 3. Uniform SLLN and Theorem 4: PAC-learning of `g` and `G` (`thm:PAC_gG`) -/

section Theorem4

variable {n m dOut : ℕ}
  {X : Set (EuclideanSpace ℝ (Fin n))}
  {ν : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
  {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
  {L : ℝ≥0} {hf : LipschitzWith L f}
  {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}

private lemma abs_norm_sub_sq_sub_norm_sub_sq_le {E : Type*} [SeminormedAddCommGroup E]
    (u₁ u₂ z : E) :
    |‖u₁ - z‖ ^ 2 - ‖u₂ - z‖ ^ 2| ≤ (‖u₁‖ + ‖u₂‖ + 2 * ‖z‖) * ‖u₁ - u₂‖ := by
  have hdiff : ‖u₁ - z‖ ^ 2 - ‖u₂ - z‖ ^ 2 =
      (‖u₁ - z‖ - ‖u₂ - z‖) * (‖u₁ - z‖ + ‖u₂ - z‖) := by ring
  rw [hdiff, abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
  have h1 : |‖u₁ - z‖ - ‖u₂ - z‖| ≤ ‖u₁ - u₂‖ := by
    simpa [sub_sub_sub_cancel_right] using abs_norm_sub_norm_le (u₁ - z) (u₂ - z)
  have h2 : ‖u₁ - z‖ + ‖u₂ - z‖ ≤ ‖u₁‖ + ‖u₂‖ + 2 * ‖z‖ := by
    linarith [norm_sub_le u₁ z, norm_sub_le u₂ z]
  exact (mul_le_mul h1 h2 (add_nonneg (norm_nonneg _) (norm_nonneg _)) (norm_nonneg _)).trans_eq
    (mul_comm _ _)

private lemma exists_lipschitz_bound_trajGridLoss {W : ℕ} [IsCompactSmoothDomain X ν]
    (htan : ∀ x ∈ frontier X, ⟪f x, ν x⟫_ℝ = 0) (hh : ContinuousOn h X) (k : ℕ) (S : Finset ℕ)
    {target : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin dOut)}
    {R_T : ℝ} (hRT_nn : 0 ≤ R_T) (htarg_bd : ∀ l ∈ S, ∀ x₀ ∈ X, ‖target l x₀‖ ≤ R_T)
    (Δ : ℝ) {M : ℝ} (hM : 0 ≤ M) :
    ∃ C_env : ℝ, 0 ≤ C_env ∧ ∀ x₀ ∈ X,
      ∀ θ₁ ∈ paramCube (k * m) dOut W M, ∀ θ₂ ∈ paramCube (k * m) dOut W M,
        |trajGridLoss f hf h k S target Δ (evalParamSeqTanh θ₁) x₀ -
          trajGridLoss f hf h k S target Δ (evalParamSeqTanh θ₂) x₀| ≤ C_env * dist θ₁ θ₂ := by
  obtain ⟨R₀, hR₀⟩ :=
    (isCompact_trajHistoryMap_image hf htan hh k Δ).isBounded.subset_closedBall 0
  let R_K : ℝ := max R₀ 0
  have hR_K_nn : 0 ≤ R_K := le_max_right R₀ 0
  let B_out : ℝ := √(dOut : ℝ) * ((W : ℝ) * M)
  have hB_nn : 0 ≤ B_out := by positivity
  let L_p : ℝ := paramLipschitzConst k m dOut W M R_K
  let C_step : ℝ := (2 * B_out + 2 * R_T) * L_p
  have hC_step_nn : 0 ≤ C_step :=
    mul_nonneg (by positivity) (paramLipschitzConst_nonneg k m dOut W hM hR_K_nn)
  let C_env : ℝ := (S.card : ℝ)⁻¹ * ((S.card : ℝ) * C_step)
  refine ⟨C_env, by positivity, fun x₀ hx₀ θ₁ hθ₁ θ₂ hθ₂ ↦ ?_⟩
  simp only [trajGridLoss, ← mul_sub, ← Finset.sum_sub_distrib, abs_mul]
  rw [abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg S.card))]
  have hsum : |∑ l ∈ S,
      (‖evalParamSeqTanh θ₁ (measurementSeq f hf h k Δ ((l : ℝ) * Δ) x₀) - target l x₀‖ ^ 2 -
        ‖evalParamSeqTanh θ₂ (measurementSeq f hf h k Δ ((l : ℝ) * Δ) x₀) - target l x₀‖ ^ 2)| ≤
      (S.card : ℝ) * (C_step * dist θ₁ θ₂) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_sum fun l hl ↦ ?_).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul]))
    let y := measurementSeq f hf h k Δ ((l : ℝ) * Δ) x₀
    have hy_norm : ‖y‖ ≤ R_K := ((dist_zero_right _).symm.trans_le (Metric.mem_closedBall.mp
      (hR₀ (measurementSeq_mem_trajHistoryMap_image hf htan h k Δ ((l : ℝ) * Δ) hx₀)))).trans
      (le_max_left R₀ 0)
    calc |‖evalParamSeqTanh θ₁ y - target l x₀‖ ^ 2 - ‖evalParamSeqTanh θ₂ y - target l x₀‖ ^ 2|
        ≤ (‖evalParamSeqTanh θ₁ y‖ + ‖evalParamSeqTanh θ₂ y‖ + 2 * ‖target l x₀‖) *
            ‖evalParamSeqTanh θ₁ y - evalParamSeqTanh θ₂ y‖ :=
          abs_norm_sub_sq_sub_norm_sub_sq_le _ _ _
      _ ≤ (2 * B_out + 2 * R_T) * (L_p * dist θ₁ θ₂) :=
          mul_le_mul (by linarith [norm_evalParamSeqTanh_le hM hθ₁ y,
            norm_evalParamSeqTanh_le hM hθ₂ y, htarg_bd l hl x₀ hx₀])
            (norm_evalParamSeqTanh_sub_le_param hM hR_K_nn hθ₁ hθ₂ hy_norm)
            (norm_nonneg _) (by positivity)
      _ = C_step * dist θ₁ θ₂ := by ring
  calc (S.card : ℝ)⁻¹ * |∑ l ∈ S, _|
      ≤ (S.card : ℝ)⁻¹ * ((S.card : ℝ) * (C_step * dist θ₁ θ₂)) :=
        mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr (Nat.cast_nonneg S.card))
    _ = C_env * dist θ₁ θ₂ := by simp only [C_env]; ring

private lemma exists_countable_dense_subset_of_isCompact {P : Type*} [PseudoMetricSpace P]
    {Θ : Set P} (hΘ : IsCompact Θ) :
    ∃ D : Set P, D.Countable ∧ D ⊆ Θ ∧ Θ ⊆ closure D := by
  have hnet : ∀ k : ℕ, ∃ F : Set P, F.Finite ∧ F ⊆ Θ ∧
      Θ ⊆ ⋃ c ∈ F, Metric.ball c ((k : ℝ) + 1)⁻¹ := fun k ↦ by
    obtain ⟨F, hFsub, hFfin, hFcov⟩ :=
      Metric.finite_approx_of_totallyBounded hΘ.totallyBounded ((k : ℝ) + 1)⁻¹ (by positivity)
    exact ⟨F, hFfin, hFsub, hFcov⟩
  choose F hF_fin hF_sub hF_cov using hnet
  refine ⟨⋃ k : ℕ, F k, Set.countable_iUnion fun k ↦ (hF_fin k).countable,
    Set.iUnion_subset hF_sub, fun p hp ↦ Metric.mem_closure_iff.mpr fun ε hε ↦ ?_⟩
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  obtain ⟨c, hcF, hpc⟩ := Set.mem_iUnion₂.mp (hF_cov k hp)
  refine ⟨c, Set.mem_iUnion.mpr ⟨k, hcF⟩, ?_⟩
  have hlt : dist p c < ((k : ℝ) + 1)⁻¹ := Metric.mem_ball.mp hpc
  rw [one_div] at hk; exact hlt.trans hk

private lemma exists_measurable_sup_err_ae_tendsto_zero {E P : Type*} [MeasurableSpace E]
    [PseudoMetricSpace P] {Y : Set E} (hY_meas : MeasurableSet Y)
    {μ : Measure E} [IsProbabilityMeasure μ] (hμY : ∀ᵐ x ∂μ, x ∈ Y)
    {Θ : Set P} (hΘ : IsCompact Θ) (hΘne : Θ.Nonempty)
    {c : E → P → ℝ} {C_env : ℝ} (hC_nn : 0 ≤ C_env)
    (hc_lip : ∀ x ∈ Y, ∀ p₁ ∈ Θ, ∀ p₂ ∈ Θ, |c x p₁ - c x p₂| ≤ C_env * dist p₁ p₂)
    (hc_meas : ∀ p ∈ Θ, Measurable (fun x ↦ c x p))
    (hc_int : ∀ p ∈ Θ, Integrable (fun x ↦ c x p) μ) :
    ∃ supErr : ℕ → (ℕ → E) → ℝ,
      (∀ N, Measurable (supErr N)) ∧ (∀ N ω, 0 ≤ supErr N ω) ∧
      (∀ ω : ℕ → E, (∀ j : ℕ, ω j ∈ Y) → ∀ N, ∀ p ∈ Θ,
        |sampleAvgCriterion (fun j ω' p ↦ c (ω' j) p) N ω p - ∫ x, c x p ∂μ| ≤ supErr N ω) ∧
      (∀ᵐ ω ∂(Measure.infinitePi (fun _ : ℕ ↦ μ)),
        Tendsto (fun N ↦ supErr N ω) atTop (𝓝 0)) := by
  classical
  let P_inf := Measure.infinitePi (fun _ : ℕ ↦ μ)
  let c' : E → P → ℝ := fun x p ↦ if x ∈ Y then c x p else 0
  have hc'_lip : ∀ x, ∀ p₁ ∈ Θ, ∀ p₂ ∈ Θ, |c' x p₁ - c' x p₂| ≤ C_env * dist p₁ p₂ := by
    intro x p₁ hp₁ p₂ hp₂; by_cases hx : x ∈ Y
    · simp only [c', hx, ↓reduceIte]; exact hc_lip x hx p₁ hp₁ p₂ hp₂
    · simp only [c', hx, ↓reduceIte, sub_self, abs_zero]; exact mul_nonneg hC_nn dist_nonneg
  have hc'_meas : ∀ p ∈ Θ, Measurable (fun x ↦ c' x p) := fun p hp ↦
    (hc_meas p hp).ite hY_meas measurable_const
  have hc'_int : ∀ p ∈ Θ, Integrable (fun x ↦ c' x p) μ := by
    intro p hp; refine (hc_int p hp).congr ?_
    filter_upwards [hμY] with x hx; simp only [c', hx, ↓reduceIte]
  have hQ_eq : ∀ p ∈ Θ, (∫ ω', c' (ω' 0) p ∂P_inf) = ∫ x, c x p ∂μ := by
    intro p hp
    have hmap : ∫ x, c' x p ∂(Measure.map (fun ω' : ℕ → E ↦ ω' 0) P_inf) =
        ∫ ω', c' (ω' 0) p ∂P_inf :=
      integral_map (measurable_pi_apply 0).aemeasurable (hc'_meas p hp).aestronglyMeasurable
    rw [(measurePreserving_eval_infinitePi (fun _ : ℕ ↦ μ) 0).map_eq] at hmap
    refine hmap.symm.trans (integral_congr_ae ?_)
    filter_upwards [hμY] with x hx; simp only [c', hx, ↓reduceIte]
  let err : ℕ → (ℕ → E) → P → ℝ := fun N ω p ↦
    |sampleAvgCriterion (fun j ω' p ↦ c' (ω' j) p) N ω p - ∫ x, c x p ∂μ|
  have hQ_lip : ∀ p₁ ∈ Θ, ∀ p₂ ∈ Θ,
      |(∫ x, c x p₁ ∂μ) - ∫ x, c x p₂ ∂μ| ≤ C_env * dist p₁ p₂ := by
    intro p₁ hp₁ p₂ hp₂
    calc |(∫ x, c x p₁ ∂μ) - ∫ x, c x p₂ ∂μ|
        = |∫ x, (c x p₁ - c x p₂) ∂μ| := by rw [← integral_sub (hc_int p₁ hp₁) (hc_int p₂ hp₂)]
      _ ≤ ∫ x, |c x p₁ - c x p₂| ∂μ := MeasureTheory.abs_integral_le_integral_abs
      _ ≤ ∫ _, C_env * dist p₁ p₂ ∂μ := by
          refine integral_mono_ae ((hc_int p₁ hp₁).sub (hc_int p₂ hp₂)).abs
            (integrable_const _) ?_
          filter_upwards [hμY] with x hx; exact hc_lip x hx p₁ hp₁ p₂ hp₂
      _ = C_env * dist p₁ p₂ := by simp
  have herr_lip : ∀ N ω, ∀ p₁ ∈ Θ, ∀ p₂ ∈ Θ,
      |err N ω p₁ - err N ω p₂| ≤ (2 * C_env) * dist p₁ p₂ := by
    intro N ω p₁ hp₁ p₂ hp₂
    have hs_lip := (isLipschitzCriterionFamily_sampleAvgCriterion
      (fun k ↦ ⟨fun _ ↦ hC_nn, fun ω' q₁ hq₁ q₂ hq₂ ↦ hc'_lip (ω' k) q₁ hq₁ q₂ hq₂⟩) N).2
      ω p₁ hp₁ p₂ hp₂
    simp only [sampleAvgEnvelope_def, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hs_lip
    have hs_lip' : |sampleAvgCriterion (fun j ω' p ↦ c' (ω' j) p) N ω p₁ -
        sampleAvgCriterion (fun j ω' p ↦ c' (ω' j) p) N ω p₂| ≤ C_env * dist p₁ p₂ := by
      refine hs_lip.trans ?_; by_cases hN : N = 0
      · subst hN; simp [mul_nonneg hC_nn dist_nonneg]
      · rw [← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hN), one_mul]
    let s₁ := sampleAvgCriterion (fun j ω' p ↦ c' (ω' j) p) N ω p₁
    let s₂ := sampleAvgCriterion (fun j ω' p ↦ c' (ω' j) p) N ω p₂
    let q₁ := ∫ x, c x p₁ ∂μ; let q₂ := ∫ x, c x p₂ ∂μ
    have htri : |(s₁ - q₁) - (s₂ - q₂)| ≤ |s₁ - s₂| + |q₁ - q₂| := by
      rw [show (s₁ - q₁) - (s₂ - q₂) = (s₁ - s₂) + (q₂ - q₁) by ring]
      exact (abs_add_le _ _).trans_eq (by rw [abs_sub_comm q₂ q₁])
    have habs_diff : |(|s₁ - q₁| - |s₂ - q₂|)| ≤ |(s₁ - q₁) - (s₂ - q₂)| :=
      abs_sub_le_iff.mpr
        ⟨abs_sub_abs_le_abs_sub _ _, (abs_sub_abs_le_abs_sub _ _).trans_eq (abs_sub_comm _ _)⟩
    calc |err N ω p₁ - err N ω p₂| = |(|s₁ - q₁| - |s₂ - q₂|)| := rfl
      _ ≤ |(s₁ - q₁) - (s₂ - q₂)| := habs_diff
      _ ≤ |s₁ - s₂| + |q₁ - q₂| := htri
      _ ≤ C_env * dist p₁ p₂ + C_env * dist p₁ p₂ := add_le_add hs_lip' (hQ_lip p₁ hp₁ p₂ hp₂)
      _ = (2 * C_env) * dist p₁ p₂ := by ring
  obtain ⟨D, hD_count, hD_sub, hD_dense⟩ := exists_countable_dense_subset_of_isCompact hΘ
  have hD_ne : D.Nonempty := by
    obtain ⟨p₀, hp₀⟩ := hΘne
    obtain ⟨d₀, hd₀, _⟩ := Metric.mem_closure_iff.mp (hD_dense hp₀) 1 zero_lt_one; exact ⟨d₀, hd₀⟩
  have : Countable D := hD_count.to_subtype; have : Nonempty D := hD_ne.to_subtype
  have hbdd : ∀ N ω, BddAbove (Set.range fun d : D ↦ err N ω d.1) := by
    intro N ω; refine ⟨(2 * C_env) * (Metric.diam Θ) + err N ω (Classical.arbitrary D).1, ?_⟩
    rintro _ ⟨d, rfl⟩
    have hdΘ : d.1 ∈ Θ := hD_sub d.2
    have haΘ : (Classical.arbitrary D).1 ∈ Θ := hD_sub (Classical.arbitrary D).2
    have h1 := (le_abs_self _).trans (herr_lip N ω d.1 hdΘ (Classical.arbitrary D).1 haΘ)
    have h2 : dist d.1 (Classical.arbitrary D).1 ≤ Metric.diam Θ :=
      Metric.dist_le_diam_of_mem hΘ.isBounded hdΘ haΘ
    linarith [mul_le_mul_of_nonneg_left h2 (show 0 ≤ 2 * C_env by positivity)]
  let supErr : ℕ → (ℕ → E) → ℝ := fun N ω ↦ ⨆ d : D, err N ω d.1
  refine ⟨supErr, ?_, ?_, ?_, ?_⟩
  · intro N; refine Measurable.iSup fun d : D ↦ ?_
    exact ((measurable_const.mul (Finset.measurable_sum _ fun j _ ↦
      (hc'_meas d.1 (hD_sub d.2)).comp (measurable_pi_apply j))).sub measurable_const).norm
  · intro N ω; exact (abs_nonneg _).trans (le_ciSup (hbdd N ω) (Classical.arbitrary D))
  · intro ω hωY N p hp
    have hcrit_eq : sampleAvgCriterion (fun j ω' q ↦ c (ω' j) q) N ω p =
        sampleAvgCriterion (fun j ω' q ↦ c' (ω' j) q) N ω p := by
      simp only [sampleAvgCriterion_def]; congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_; simp only [c', hωY j, ↓reduceIte]
    rw [hcrit_eq]; change err N ω p ≤ supErr N ω
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    let L₀ : ℝ := 2 * C_env + 1; have hL₀ : 0 < L₀ := by positivity
    obtain ⟨d, hdD, hpd⟩ := Metric.mem_closure_iff.mp (hD_dense hp) (ε / L₀) (div_pos hε hL₀)
    have hdiff : err N ω p - err N ω d ≤ ε := by
      calc err N ω p - err N ω d ≤ |err N ω p - err N ω d| := le_abs_self _
        _ ≤ (2 * C_env) * dist p d := herr_lip N ω p hp d (hD_sub hdD)
        _ ≤ L₀ * dist p d := mul_le_mul_of_nonneg_right (by linarith) dist_nonneg
        _ ≤ L₀ * (ε / L₀) := mul_le_mul_of_nonneg_left hpd.le hL₀.le
        _ = ε := mul_div_cancel₀ ε hL₀.ne'
    linarith [le_ciSup (hbdd N ω) ⟨d, hdD⟩]
  · have hindep : Pairwise fun i j ↦ IndepFun (fun ω : ℕ → E ↦ ω i) (fun ω : ℕ → E ↦ ω j) P_inf :=
      fun _ _ hij ↦
        (iIndepFun_infinitePi (P := fun _ : ℕ ↦ μ) (fun _ ↦ measurable_id)).indepFun hij
    have hident : ∀ j, IdentDistrib (fun ω : ℕ → E ↦ ω j) (fun ω : ℕ → E ↦ ω 0) P_inf P_inf :=
      fun j ↦ { aemeasurable_fst := (measurable_pi_apply j).aemeasurable
                aemeasurable_snd := (measurable_pi_apply 0).aemeasurable
                map_eq := ((measurePreserving_eval_infinitePi (fun _ : ℕ ↦ μ) j).map_eq).trans
                  ((measurePreserving_eval_infinitePi (fun _ : ℕ ↦ μ) 0).map_eq).symm }
    have huslln := ae_uniform_tendsto_sampleAvgCriterion_of_iid (μ := P_inf) hΘ hindep hident
      (fun _ ↦ hC_nn) (fun e p₁ hp₁ p₂ hp₂ ↦ hc'_lip e p₁ hp₁ p₂ hp₂) hc'_meas
      measurable_const (fun p hp ↦ (measurePreserving_eval_infinitePi
        (fun _ : ℕ ↦ μ) 0).integrable_comp_of_integrable (hc'_int p hp)) (integrable_const C_env)
    filter_upwards [huslln] with ω hω
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp (hω (ε / 2) (half_pos hε))
    refine ⟨N₀, fun N hN ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg ((abs_nonneg _).trans
      (le_ciSup (hbdd N ω) (Classical.arbitrary D)))]
    refine (ciSup_le fun d : D ↦ ?_).trans_lt (half_lt_self hε)
    have hdΘ : d.1 ∈ Θ := hD_sub d.2
    dsimp only [err]; rw [← hQ_eq d.1 hdΘ]; exact (hN₀ N hN d.1 hdΘ).le

private lemma measure_compl_inter_all_mem_lt (hX_meas : MeasurableSet X)
    {μ : Measure (EuclideanSpace ℝ (Fin n))} [IsProbabilityMeasure μ]
    (hμX : ∀ᵐ x ∂μ, x ∈ X) {S : Set (ℕ → EuclideanSpace ℝ (Fin n))}
    {δ : ℝ} (hS : (Measure.infinitePi (fun _ : ℕ ↦ μ)).real Sᶜ < δ) :
    (Measure.infinitePi (fun _ : ℕ ↦ μ)).real
      (S ∩ ⋂ j : ℕ, (fun ω : ℕ → EuclideanSpace ℝ (Fin n) ↦ ω j) ⁻¹' X)ᶜ < δ := by
  let P_inf := Measure.infinitePi (fun _ : ℕ ↦ μ)
  have hnull : P_inf (⋃ j : ℕ, ((fun ω : ℕ → EuclideanSpace ℝ (Fin n) ↦ ω j) ⁻¹' X)ᶜ) = 0 := by
    refine measure_iUnion_null fun j ↦ ?_; change P_inf (Function.eval j ⁻¹' Xᶜ) = 0
    rw [(measurePreserving_eval_infinitePi (fun _ : ℕ ↦ μ) j).measure_preimage
      hX_meas.compl.nullMeasurableSet]; exact ae_iff.mp hμX
  have hsub : (S ∩ ⋂ j : ℕ, (fun ω : ℕ → EuclideanSpace ℝ (Fin n) ↦ ω j) ⁻¹' X)ᶜ ⊆
      Sᶜ ∪ ⋃ j : ℕ, ((fun ω : ℕ → EuclideanSpace ℝ (Fin n) ↦ ω j) ⁻¹' X)ᶜ := by
    intro ω hω; by_cases hωS : ω ∈ S
    · right; rw [Set.mem_compl_iff, Set.mem_inter_iff, Set.mem_iInter] at hω
      push Not at hω; obtain ⟨j, hj⟩ := hω hωS; exact Set.mem_iUnion.mpr ⟨j, hj⟩
    · exact Or.inl hωS
  calc P_inf.real (S ∩ ⋂ j : ℕ, (fun ω : ℕ → EuclideanSpace ℝ (Fin n) ↦ ω j) ⁻¹' X)ᶜ
      ≤ P_inf.real (Sᶜ ∪ ⋃ j : ℕ, ((fun ω : ℕ → EuclideanSpace ℝ (Fin n) ↦ ω j) ⁻¹' X)ᶜ) :=
        measureReal_mono hsub
    _ ≤ P_inf.real Sᶜ +
          P_inf.real (⋃ j : ℕ, ((fun ω : ℕ → EuclideanSpace ℝ (Fin n) ↦ ω j) ⁻¹' X)ᶜ) :=
        measureReal_union_le _ _
    _ = P_inf.real Sᶜ := by simp [Measure.real, hnull]
    _ < δ := hS

/-- Unified PAC good-event construction on a finite index set `S : Finset ℕ`. -/
private lemma exists_pac_good_event_grid [hX : IsCompactSmoothDomain X ν]
    (htan : ∀ x ∈ frontier X, ⟪f x, ν x⟫_ℝ = 0)
    (hh_cont : ContinuousOn h X) (hh_meas : Measurable h)
    {μ : Measure (EuclideanSpace ℝ (Fin n))} [IsProbabilityMeasure μ]
    (hμX : ∀ᵐ x ∂μ, x ∈ X) (k : ℕ) (S : Finset ℕ)
    {target : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin dOut)}
    (htarg_cont : ∀ l ∈ S, ContinuousOn (target l) X)
    (htarg_meas : ∀ l ∈ S, Measurable (target l))
    {R_T : ℝ} (hRT_nn : 0 ≤ R_T) (htarg_bd : ∀ l ∈ S, ∀ x₀ ∈ X, ‖target l x₀‖ ≤ R_T) (Δ : ℝ)
    {F : (Fin k → EuclideanSpace ℝ (Fin m)) → EuclideanSpace ℝ (Fin dOut)}
    (hF_cont : ContinuousOn F (trajHistoryMap f hf h k Δ '' X))
    (hF_eq : ∀ l ∈ S, ∀ x₀ ∈ X,
      F (measurementSeq f hf h k Δ ((l : ℝ) * Δ) x₀) = target l x₀)
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    ∃ (W : ℕ) (M : ℝ) (N₀ : ℕ) (A : ℕ → Set (ℕ → EuclideanSpace ℝ (Fin n))),
      0 ≤ M ∧ (∀ N, MeasurableSet (A N)) ∧
      (∀ N ≥ N₀, (Measure.infinitePi (fun _ : ℕ ↦ μ)).real (A N)ᶜ < δ) ∧
      (∀ N ≥ N₀, ∀ ω ∈ A N, ∀ θHat,
        IsERMOn (paramCube (k * m) dOut W M)
          (fun θ ↦ (N : ℝ)⁻¹ * ∑ j ∈ Finset.range N,
            trajGridLoss f hf h k S target Δ (evalParamSeqTanh θ) (ω j)) θHat →
          (S.card : ℝ)⁻¹ * ∑ l ∈ S,
            ∫ x₀, ‖evalParamSeqTanh θHat (measurementSeq f hf h k Δ ((l : ℝ) * Δ) x₀) -
              target l x₀‖ ^ 2 ∂μ ≤ ε) := by
  let K := trajHistoryMap f hf h k Δ '' X
  obtain ⟨W, M, θ₀, hM, hθ₀, happrox⟩ := exists_evalParamSeqTanh_approx_continuousOn
    (isCompact_trajHistoryMap_image hf htan hh_cont k Δ) hF_cont (Real.sqrt_pos.mpr (half_pos hε))
  let popGrid : ((Fin k → EuclideanSpace ℝ (Fin m)) → EuclideanSpace ℝ (Fin dOut)) → ℝ :=
    fun η ↦ (S.card : ℝ)⁻¹ * ∑ l ∈ S,
      ∫ x₀, ‖η (measurementSeq f hf h k Δ ((l : ℝ) * Δ) x₀) - target l x₀‖ ^ 2 ∂μ
  have hpop_nn : ∀ η, 0 ≤ popGrid η := fun η ↦
    mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
      (Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
  have hint_term : ∀ η : (Fin k → EuclideanSpace ℝ (Fin m)) → EuclideanSpace ℝ (Fin dOut),
      Continuous η → ∀ l ∈ S, Integrable (fun x₀ ↦
        ‖η (measurementSeq f hf h k Δ ((l : ℝ) * Δ) x₀) - target l x₀‖ ^ 2) μ := fun η hη l hl ↦
    integrable_of_continuousOn_of_ae_mem hX.isCompact hμX
      (((hη.measurable.comp (measurable_measurementSeq_apply f hf hh_meas k Δ _)).sub
        (htarg_meas l hl)).norm.pow_const 2)
      (((hη.comp_continuousOn (continuousOn_measurementSeq hf htan hh_cont k Δ _)).sub
        (htarg_cont l hl)).norm.pow 2)
  have hmodel : popGrid (evalParamSeqTanh θ₀) ≤ ε / 2 := by
    dsimp only [popGrid]
    have hterm : ∀ l ∈ S, ∫ x₀, ‖evalParamSeqTanh θ₀
        (measurementSeq f hf h k Δ ((l : ℝ) * Δ) x₀) - target l x₀‖ ^ 2 ∂μ ≤ ε / 2 := by
      intro l hl
      calc ∫ x₀, ‖evalParamSeqTanh θ₀ (measurementSeq f hf h k Δ ((l : ℝ) * Δ) x₀) -
              target l x₀‖ ^ 2 ∂μ
          ≤ ∫ _, (ε / 2) ∂μ := by
            refine integral_mono_ae
              (hint_term _ (continuous_evalParamSeqTanh_state θ₀) l hl) (integrable_const _) ?_
            filter_upwards [hμX] with x₀ hx₀; rw [← hF_eq l hl x₀ hx₀]
            calc ‖evalParamSeqTanh θ₀ (measurementSeq f hf h k Δ ((l : ℝ) * Δ) x₀) -
                    F (measurementSeq f hf h k Δ ((l : ℝ) * Δ) x₀)‖ ^ 2
                ≤ (√(ε / 2)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _)
                  (happrox _ (measurementSeq_mem_trajHistoryMap_image hf htan h k Δ _ hx₀)).le 2
              _ = ε / 2 := Real.sq_sqrt (half_pos hε).le
        _ = ε / 2 := by simp
    have hsum : ∑ l ∈ S, ∫ x₀, ‖evalParamSeqTanh θ₀
        (measurementSeq f hf h k Δ ((l : ℝ) * Δ) x₀) - target l x₀‖ ^ 2 ∂μ ≤
        (S.card : ℝ) * (ε / 2) := (Finset.sum_le_sum hterm).trans_eq (by simp)
    by_cases hS : S.card = 0
    · simp [hS, (half_pos hε).le]
    · have hpos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hS)
      calc (S.card : ℝ)⁻¹ * ∑ l ∈ S, _
          ≤ (S.card : ℝ)⁻¹ * ((S.card : ℝ) * (ε / 2)) :=
            mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hpos.le)
        _ = ε / 2 := inv_mul_cancel_left₀ hpos.ne' (ε / 2)
  obtain ⟨C_env, hC_nn, hC_lip⟩ := exists_lipschitz_bound_trajGridLoss (W := W)
    htan hh_cont k S hRT_nn htarg_bd Δ hM
  obtain ⟨supErr, hsup_meas, hsup_nn, hsup_bound, hsup_ae⟩ :=
    exists_measurable_sup_err_ae_tendsto_zero hX.isCompact.isClosed.measurableSet hμX
      (isCompact_paramCube (k * m) dOut W M) (nonempty_paramCube hM) hC_nn hC_lip
      (fun θ _ ↦ measurable_trajGridLoss hh_meas k S htarg_meas Δ
        (continuous_evalParamSeqTanh_state θ))
      (fun θ _ ↦ integrable_of_continuousOn_of_ae_mem hX.isCompact hμX
        (measurable_trajGridLoss hh_meas k S htarg_meas Δ (continuous_evalParamSeqTanh_state θ))
        (continuousOn_trajGridLoss htan hh_cont k S htarg_cont Δ
          (continuous_evalParamSeqTanh_state θ)))
  let P_inf := Measure.infinitePi (fun _ : ℕ ↦ μ)
  have hprob := (tendstoInMeasure_iff_measureReal_norm.mp
    (tendstoInMeasure_of_tendsto_ae (fun N ↦ (hsup_meas N).aestronglyMeasurable) hsup_ae))
    (ε / 4) (by positivity)
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp hprob δ hδ
  let A : ℕ → Set (ℕ → EuclideanSpace ℝ (Fin n)) := fun N ↦
    {ω | supErr N ω < ε / 4} ∩ ⋂ j : ℕ, (fun ω : ℕ → EuclideanSpace ℝ (Fin n) ↦ ω j) ⁻¹' X
  refine ⟨W, M, N₀, A, hM, fun N ↦ ?_, fun N hN ↦ ?_, fun N hN ω hω θHat hERM ↦ ?_⟩
  · exact (measurableSet_lt (hsup_meas N) measurable_const).inter
      (MeasurableSet.iInter fun j ↦ (measurable_pi_apply j) hX.isCompact.isClosed.measurableSet)
  · have hS : P_inf.real {ω | supErr N ω < ε / 4}ᶜ < δ := by
      have hsub_c : {ω | supErr N ω < ε / 4}ᶜ ⊆ {ω | ε / 4 ≤ ‖supErr N ω - 0‖} := by
        intro ω hω; rw [Set.mem_compl_iff, Set.mem_ofPred_eq, not_lt] at hω
        rw [Set.mem_ofPred_eq, sub_zero, Real.norm_eq_abs, abs_of_nonneg (hsup_nn N ω)]; exact hω
      have hlt := hN₀ N hN
      rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg] at hlt
      exact (measureReal_mono hsub_c).trans_lt hlt
    exact measure_compl_inter_all_mem_lt hX.isCompact.isClosed.measurableSet hμX hS
  · rcases hω with ⟨hω_err, hω_X⟩; rw [Set.mem_iInter] at hω_X
    have hunif : ∀ θ' ∈ paramCube (k * m) dOut W M,
        |((N : ℝ)⁻¹ * ∑ j ∈ Finset.range N,
          trajGridLoss f hf h k S target Δ (evalParamSeqTanh θ') (ω j)) -
          popGrid (evalParamSeqTanh θ')| ≤ ε / 4 := by
      intro θ' hθ'
      have hint_eq : (∫ x, trajGridLoss f hf h k S target Δ (evalParamSeqTanh θ') x ∂μ) =
          popGrid (evalParamSeqTanh θ') := by
        simp only [trajGridLoss, popGrid, integral_const_mul]; congr 1
        exact integral_finset_sum_of_integrable S
          (hint_term _ (continuous_evalParamSeqTanh_state θ'))
      rw [← hint_eq]; exact (hsup_bound ω hω_X N θ' hθ').trans (le_of_lt hω_err)
    linarith [(error_decomp_of_isERMOn_le hERM (hpop_nn _) hunif hθ₀).2]

private lemma exists_pac_good_event_g [hX : IsCompactSmoothDomain X ν]
    (htan : ∀ x ∈ frontier X, ⟪f x, ν x⟫_ℝ = 0)
    (hh_cont : ContinuousOn h X) (hh_meas : Measurable h)
    {μ : Measure (EuclideanSpace ℝ (Fin n))} [IsProbabilityMeasure μ]
    (hμX : ∀ᵐ x ∂μ, x ∈ X) (k M_steps : ℕ) (Δ : ℝ)
    {g : (Fin k → EuclideanSpace ℝ (Fin m)) → EuclideanSpace ℝ (Fin m)}
    (hg_cont : ContinuousOn g (trajHistoryMap f hf h k Δ '' X))
    (hg_eq : ∀ x₀ ∈ X, ∀ t : ℝ,
      g (measurementSeq f hf h k Δ t x₀) = tokenizedOutput f hf h (t + Δ) x₀)
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    ∃ (W : ℕ) (M : ℝ) (N₀ : ℕ) (A : ℕ → Set (ℕ → EuclideanSpace ℝ (Fin n))),
      0 ≤ M ∧ (∀ N, MeasurableSet (A N)) ∧
      (∀ N ≥ N₀, (Measure.infinitePi (fun _ : ℕ ↦ μ)).real (A N)ᶜ < δ) ∧
      (∀ N ≥ N₀, ∀ ω ∈ A N, ∀ θHat,
        IsERMOn (paramCube (k * m) m W M)
          (fun θ ↦ empLossG f hf h k M_steps N Δ (evalParamSeqTanh θ) ω) θHat →
          popLossG f hf h μ k M_steps Δ (evalParamSeqTanh θHat) ≤ ε) := by
  obtain ⟨R₁, hR₁⟩ := (isCompact_latentSpace hX.isCompact hh_cont).isBounded.subset_closedBall 0
  obtain ⟨W, M, N₀, A, hM, hAm, hAp, hAb⟩ := exists_pac_good_event_grid htan hh_cont hh_meas hμX k
    (Finset.Ico k M_steps) (target := fun l x ↦ tokenizedOutput f hf h (((l + 1 : ℕ) : ℝ) * Δ) x)
    (fun _ _ ↦ continuousOn_tokenizedOutput hf htan hh_cont _)
    (fun _ _ ↦ hh_meas.comp (continuous_flow_apply f hf _).measurable)
    (R_T := max R₁ 0) (le_max_right R₁ 0)
    (fun l _ x₀ hx₀ ↦ ((dist_zero_right _).symm.trans_le (Metric.mem_closedBall.mp
      (hR₁ (tokenizedOutput_mem_latentSpace hf htan h hx₀ (((l + 1 : ℕ) : ℝ) * Δ))))).trans
      (le_max_left R₁ 0))
    Δ hg_cont (fun l _ x₀ hx₀ ↦ by
      have ht : (((l + 1 : ℕ) : ℝ) * Δ) = (l : ℝ) * Δ + Δ := by push_cast; ring
      rw [ht, hg_eq x₀ hx₀ ((l : ℝ) * Δ)]) hε hδ
  refine ⟨W, M, N₀, A, hM, hAm, hAp, fun N hN ω hω θHat hERM ↦ ?_⟩
  simpa only [popLossG_def, Nat.card_Ico] using hAb N hN ω hω θHat
    (by simpa only [empLossG_def, trajLossG_def, trajGridLoss, Nat.card_Ico] using hERM)

private lemma exists_pac_good_event_G [hX : IsCompactSmoothDomain X ν]
    (htan : ∀ x ∈ frontier X, ⟪f x, ν x⟫_ℝ = 0)
    (hh_cont : ContinuousOn h X) (hh_meas : Measurable h)
    {μ : Measure (EuclideanSpace ℝ (Fin n))} [IsProbabilityMeasure μ]
    (hμX : ∀ᵐ x ∂μ, x ∈ X) (k M_steps : ℕ) (Δ : ℝ)
    {G : (Fin k → EuclideanSpace ℝ (Fin m)) → EuclideanSpace ℝ (Fin n)}
    (hG_cont : ContinuousOn G (trajHistoryMap f hf h k Δ '' X))
    (hG_eq : ∀ x₀ ∈ X, ∀ t : ℝ, G (measurementSeq f hf h k Δ t x₀) = flow f hf t x₀)
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    ∃ (W : ℕ) (M : ℝ) (N₀ : ℕ) (A : ℕ → Set (ℕ → EuclideanSpace ℝ (Fin n))),
      0 ≤ M ∧ (∀ N, MeasurableSet (A N)) ∧
      (∀ N ≥ N₀, (Measure.infinitePi (fun _ : ℕ ↦ μ)).real (A N)ᶜ < δ) ∧
      (∀ N ≥ N₀, ∀ ω ∈ A N, ∀ θHat,
        IsERMOn (paramCube (k * m) n W M)
          (fun θ ↦ empLossRecon f hf h k M_steps N Δ (evalParamSeqTanh θ) ω) θHat →
          popLossRecon f hf h μ k M_steps Δ (evalParamSeqTanh θHat) ≤ ε) := by
  obtain ⟨R₁, hR₁⟩ := hX.isCompact.isBounded.subset_closedBall 0
  obtain ⟨W, M, N₀, A, hM, hAm, hAp, hAb⟩ := exists_pac_good_event_grid htan hh_cont hh_meas hμX k
    (Finset.Ico k (M_steps + 1)) (target := fun l x ↦ flow f hf ((l : ℝ) * Δ) x)
    (fun _ _ ↦ (continuous_flow_apply f hf _).continuousOn)
    (fun _ _ ↦ (continuous_flow_apply f hf _).measurable)
    (R_T := max R₁ 0) (le_max_right R₁ 0)
    (fun l _ x₀ hx₀ ↦ ((dist_zero_right _).symm.trans_le (Metric.mem_closedBall.mp
      (hR₁ (flow_mem_of_tangential hf htan hx₀ ((l : ℝ) * Δ))))).trans
      (le_max_left R₁ 0))
    Δ hG_cont (fun l _ x₀ hx₀ ↦ hG_eq x₀ hx₀ ((l : ℝ) * Δ)) hε hδ
  refine ⟨W, M, N₀, A, hM, hAm, hAp, fun N hN ω hω θHat hERM ↦ ?_⟩
  simpa only [popLossRecon_def, Nat.card_Ico] using hAb N hN ω hω θHat
    (by simpa only [empLossRecon_def, trajLossRecon_def, trajGridLoss, Nat.card_Ico] using hERM)

private lemma pac_learn_from_good_event {E P : Type*} [MeasurableSpace E]
    {μ : Measure E} [IsProbabilityMeasure μ] {δ : ℝ} {N₀ : ℕ}
    {A : ℕ → Set (ℕ → E)} {ermPred : ℕ → (ℕ → E) → P → Prop} {goodPred : P → Prop}
    (hA_meas : ∀ N, MeasurableSet (A N))
    (hA_prob : ∀ N ≥ N₀, (Measure.infinitePi (fun _ : ℕ ↦ μ)).real (A N)ᶜ < δ)
    (hA_bound : ∀ N ≥ N₀, ∀ ω ∈ A N, ∀ θHat, ermPred N ω θHat → goodPred θHat) :
    ∀ N ≥ N₀, ∀ θHat : (ℕ → E) → P, (∀ ω, ermPred N ω (θHat ω)) →
      (Measure.infinitePi (fun _ : ℕ ↦ μ)).real {ω | goodPred (θHat ω)} ≥ 1 - δ := by
  intro N hN θHat hERM; let P_inf := Measure.infinitePi (fun _ : ℕ ↦ μ)
  have hcompl := probReal_add_probReal_compl (μ := P_inf) (hA_meas N); have hlt := hA_prob N hN
  calc 1 - δ ≤ P_inf.real (A N) := by linarith
    _ ≤ P_inf.real {ω | goodPred (θHat ω)} :=
        measureReal_mono fun ω hω ↦ hA_bound N hN ω hω (θHat ω) (hERM ω)

/-- **Theorem 4(i): PAC-learning of the autoregressive map `g`** (`thm:PAC_gG`,
`Theoretical_Foundations.tex:229–234`, `A_1.tex:14–45`). -/
theorem pac_learn_autoregressiveMap [IsCompactSmoothDomain X ν]
    (htan : ∀ x ∈ frontier X, ⟪f x, ν x⟫_ℝ = 0)
    (hh_cont : ContinuousOn h X) (hh_meas : Measurable h)
    {μ : Measure (EuclideanSpace ℝ (Fin n))} [IsProbabilityMeasure μ]
    (hμX : ∀ᵐ x ∂μ, x ∈ X) (k M_steps : ℕ) (Δ : ℝ)
    {g : (Fin k → EuclideanSpace ℝ (Fin m)) → EuclideanSpace ℝ (Fin m)}
    (hg_cont : ContinuousOn g (trajHistoryMap f hf h k Δ '' X))
    (hg_eq : ∀ x₀ ∈ X, ∀ t : ℝ,
      g (measurementSeq f hf h k Δ t x₀) = tokenizedOutput f hf h (t + Δ) x₀)
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    ∃ (W : ℕ) (M : ℝ) (N₀ : ℕ), 0 ≤ M ∧
      ∀ N ≥ N₀, ∀ θHat : (ℕ → EuclideanSpace ℝ (Fin n)) → VecParamVec (k * m) m W,
        (∀ ω, IsERMOn (paramCube (k * m) m W M)
          (fun θ ↦ empLossG f hf h k M_steps N Δ (evalParamSeqTanh θ) ω) (θHat ω)) →
        (Measure.infinitePi (fun _ : ℕ ↦ μ)).real
          {ω | popLossG f hf h μ k M_steps Δ (evalParamSeqTanh (θHat ω)) ≤ ε} ≥ 1 - δ := by
  obtain ⟨W, M, N₀, A, hM, hAm, hAp, hAb⟩ :=
    exists_pac_good_event_g htan hh_cont hh_meas hμX k M_steps Δ hg_cont hg_eq hε hδ
  exact ⟨W, M, N₀, hM, pac_learn_from_good_event hAm hAp hAb⟩

/-- **Theorem 4(ii): PAC-learning of the reconstruction map `G`** (`thm:PAC_gG`,
`Theoretical_Foundations.tex:229–234`, `A_1.tex:14–45`). -/
theorem pac_learn_reconstructionMap [IsCompactSmoothDomain X ν]
    (htan : ∀ x ∈ frontier X, ⟪f x, ν x⟫_ℝ = 0)
    (hh_cont : ContinuousOn h X) (hh_meas : Measurable h)
    {μ : Measure (EuclideanSpace ℝ (Fin n))} [IsProbabilityMeasure μ]
    (hμX : ∀ᵐ x ∂μ, x ∈ X) (k M_steps : ℕ) (Δ : ℝ)
    {G : (Fin k → EuclideanSpace ℝ (Fin m)) → EuclideanSpace ℝ (Fin n)}
    (hG_cont : ContinuousOn G (trajHistoryMap f hf h k Δ '' X))
    (hG_eq : ∀ x₀ ∈ X, ∀ t : ℝ, G (measurementSeq f hf h k Δ t x₀) = flow f hf t x₀)
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    ∃ (W : ℕ) (M : ℝ) (N₀ : ℕ), 0 ≤ M ∧
      ∀ N ≥ N₀, ∀ θHat : (ℕ → EuclideanSpace ℝ (Fin n)) → VecParamVec (k * m) n W,
        (∀ ω, IsERMOn (paramCube (k * m) n W M)
          (fun θ ↦ empLossRecon f hf h k M_steps N Δ (evalParamSeqTanh θ) ω) (θHat ω)) →
        (Measure.infinitePi (fun _ : ℕ ↦ μ)).real
          {ω | popLossRecon f hf h μ k M_steps Δ (evalParamSeqTanh (θHat ω)) ≤ ε} ≥ 1 - δ := by
  obtain ⟨W, M, N₀, A, hM, hAm, hAp, hAb⟩ :=
    exists_pac_good_event_G htan hh_cont hh_meas hμX k M_steps Δ hG_cont hG_eq hε hδ
  exact ⟨W, M, N₀, hM, pac_learn_from_good_event hAm hAp hAb⟩

end Theorem4

/-! ### 4. Theorem 5: Autoregressive PAC-learning of `S_Δ` (`thm:autoregPAC`) -/

section Theorem5

variable {n m dOut : ℕ}
  {X : Set (EuclideanSpace ℝ (Fin n))}
  {ν : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
  {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
  {L : ℝ≥0} {hf : LipschitzWith L f}
  {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}

/-- Concatenate the `(k - 1)`-prefix `pastInitSeq` with a predicted next latent token `y_next`
to form a length-`k` latent history sequence `(y_{past-}(x₀), y_next)`. -/
@[expose] def snocPastSeq
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (hf : LipschitzWith L f)
    (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    {k : ℕ} (hk : 1 ≤ k) (Δ : ℝ) (x₀ : EuclideanSpace ℝ (Fin n))
    (y_next : EuclideanSpace ℝ (Fin m)) : Fin k → EuclideanSpace ℝ (Fin m) :=
  fun i ↦ Fin.snoc (α := fun _ ↦ EuclideanSpace ℝ (Fin m))
    (pastInitSeq f hf h k Δ x₀) y_next (Fin.cast (Nat.sub_add_cancel hk).symm i)

theorem snocPastSeq_def
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (hf : LipschitzWith L f)
    (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    {k : ℕ} (hk : 1 ≤ k) (Δ : ℝ) (x₀ : EuclideanSpace ℝ (Fin n))
    (y_next : EuclideanSpace ℝ (Fin m)) :
    snocPastSeq f hf h hk Δ x₀ y_next = fun i ↦ Fin.snoc (α := fun _ ↦ EuclideanSpace ℝ (Fin m))
      (pastInitSeq f hf h k Δ x₀) y_next (Fin.cast (Nat.sub_add_cancel hk).symm i) := rfl

/-- Full-state autoregressive operator risk `L_S(η_g, η_G)` (`eq:RiskOperator`,
`Theoretical_Foundations.tex:239`). -/
@[expose] def operatorRisk
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (hf : LipschitzWith L f)
    (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (μ : Measure (EuclideanSpace ℝ (Fin n))) {k : ℕ} (hk : 1 ≤ k) (Δ : ℝ)
    (η_g : (Fin k → EuclideanSpace ℝ (Fin m)) → EuclideanSpace ℝ (Fin m))
    (η_G : (Fin k → EuclideanSpace ℝ (Fin m)) → EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∫ x₀, ‖timeStepFlow f hf Δ x₀ -
    η_G (snocPastSeq f hf h hk Δ x₀ (η_g (pastSeq f hf h k Δ x₀)))‖ ^ 2 ∂μ

theorem operatorRisk_def
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (hf : LipschitzWith L f)
    (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (μ : Measure (EuclideanSpace ℝ (Fin n))) {k : ℕ} (hk : 1 ≤ k) (Δ : ℝ)
    (η_g : (Fin k → EuclideanSpace ℝ (Fin m)) → EuclideanSpace ℝ (Fin m))
    (η_G : (Fin k → EuclideanSpace ℝ (Fin m)) → EuclideanSpace ℝ (Fin n)) :
    operatorRisk f hf h μ hk Δ η_g η_G =
      ∫ x₀, ‖timeStepFlow f hf Δ x₀ -
        η_G (snocPastSeq f hf h hk Δ x₀ (η_g (pastSeq f hf h k Δ x₀)))‖ ^ 2 ∂μ := rfl

private lemma snocPastSeq_tokenizedOutput
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (hf : LipschitzWith L f)
    (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    {k : ℕ} (hk : 1 ≤ k) (Δ : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) :
    snocPastSeq f hf h hk Δ x₀ (tokenizedOutput f hf h Δ x₀) =
      measurementSeq f hf h k Δ Δ x₀ :=
  funext fun i ↦ snoc_pastInitSeq_eq_measurementSeq f hf h hk Δ x₀ i

/-- Exact representation `S_Δ(x₀) = G(y_{past-}(x₀), g(y_{past}(x₀)))` (`A_1.tex:54`). -/
theorem timeStepFlow_eq_recon_autoregressive
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (hf : LipschitzWith L f)
    (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    {k : ℕ} (hk : 1 ≤ k) (Δ : ℝ)
    {g : (Fin k → EuclideanSpace ℝ (Fin m)) → EuclideanSpace ℝ (Fin m)}
    (hg_eq : ∀ x₀ ∈ X, ∀ t : ℝ,
      g (measurementSeq f hf h k Δ t x₀) = tokenizedOutput f hf h (t + Δ) x₀)
    {G : (Fin k → EuclideanSpace ℝ (Fin m)) → EuclideanSpace ℝ (Fin n)}
    (hG_eq : ∀ x₀ ∈ X, ∀ t : ℝ, G (measurementSeq f hf h k Δ t x₀) = flow f hf t x₀)
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ X) :
    timeStepFlow f hf Δ x₀ =
      G (snocPastSeq f hf h hk Δ x₀ (g (pastSeq f hf h k Δ x₀))) := by
  have hg0 : g (pastSeq f hf h k Δ x₀) = tokenizedOutput f hf h Δ x₀ := by
    rw [pastSeq_def, hg_eq x₀ hx₀ 0, zero_add]
  rw [hg0, snocPastSeq_tokenizedOutput, hG_eq x₀ hx₀ Δ, timeStepFlow_def]

private lemma integrable_snoc_autoregressive_term [hX : IsCompactSmoothDomain X ν]
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (hf : LipschitzWith L f)
    (htan : ∀ x ∈ frontier X, ⟪f x, ν x⟫_ℝ = 0)
    (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (hh_cont : ContinuousOn h X) (hh_meas : Measurable h)
    {μ : Measure (EuclideanSpace ℝ (Fin n))} [IsFiniteMeasure μ]
    (hμX : ∀ᵐ x ∂μ, x ∈ X) {k : ℕ} (hk : 1 ≤ k) (Δ : ℝ)
    {base : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin dOut)}
    (hbase_cont : ContinuousOn base X) (hbase_meas : Measurable base)
    {η_g : (Fin k → EuclideanSpace ℝ (Fin m)) → EuclideanSpace ℝ (Fin m)}
    (hη_g : Continuous η_g)
    {η_G : (Fin k → EuclideanSpace ℝ (Fin m)) → EuclideanSpace ℝ (Fin dOut)}
    (hη_G : Continuous η_G) :
    Integrable (fun x₀ ↦ ‖base x₀ -
      η_G (snocPastSeq f hf h hk Δ x₀ (η_g (pastSeq f hf h k Δ x₀)))‖ ^ 2) μ := by
  refine integrable_of_continuousOn_of_ae_mem hX.isCompact hμX ?_ ?_
  · refine (hbase_meas.sub
      (hη_G.measurable.comp (Measurable.of_eval fun i ↦ ?_))).norm.pow_const 2
    dsimp only [snocPastSeq]
    refine Fin.lastCases ?_ (fun j ↦ ?_) (Fin.cast (Nat.sub_add_cancel hk).symm i)
    · simp only [Fin.snoc_last]
      exact hη_g.measurable.comp (measurable_measurementSeq_apply f hf hh_meas k Δ 0)
    · simp only [Fin.snoc_castSucc]; exact hh_meas.comp (continuous_flow_apply f hf _).measurable
  · refine (hbase_cont.sub (hη_G.comp_continuousOn (continuousOn_pi.mpr fun i ↦ ?_))).norm.pow 2
    dsimp only [snocPastSeq]
    refine Fin.lastCases ?_ (fun j ↦ ?_) (Fin.cast (Nat.sub_add_cancel hk).symm i)
    · simp only [Fin.snoc_last]
      exact hη_g.comp_continuousOn (continuousOn_pastSeq hf htan hh_cont k Δ)
    · simp only [Fin.snoc_castSucc]
      exact (continuous_apply j).comp_continuousOn (continuousOn_pastInitSeq hf htan hh_cont k Δ)

/-- Full-state error decomposition (`eq:ErrorDecompFullState`, `A_1.tex:52–58`):
`L_S(η_g, η_G) ≤ 3 * E_G + 3 * E_g`. -/
theorem operatorRisk_le_three_mul_add [hX : IsCompactSmoothDomain X ν]
    (htan : ∀ x ∈ frontier X, ⟪f x, ν x⟫_ℝ = 0)
    (hh_cont : ContinuousOn h X) (hh_meas : Measurable h)
    {μ : Measure (EuclideanSpace ℝ (Fin n))} [IsFiniteMeasure μ]
    (hμX : ∀ᵐ x ∂μ, x ∈ X) {k : ℕ} (hk : 1 ≤ k) (Δ : ℝ)
    {g : (Fin k → EuclideanSpace ℝ (Fin m)) → EuclideanSpace ℝ (Fin m)}
    (hg_eq : ∀ x₀ ∈ X, ∀ t : ℝ,
      g (measurementSeq f hf h k Δ t x₀) = tokenizedOutput f hf h (t + Δ) x₀)
    {G : (Fin k → EuclideanSpace ℝ (Fin m)) → EuclideanSpace ℝ (Fin n)}
    (hG_eq : ∀ x₀ ∈ X, ∀ t : ℝ, G (measurementSeq f hf h k Δ t x₀) = flow f hf t x₀)
    {η_g : (Fin k → EuclideanSpace ℝ (Fin m)) → EuclideanSpace ℝ (Fin m)} (hη_g : Continuous η_g)
    {η_G : (Fin k → EuclideanSpace ℝ (Fin m)) → EuclideanSpace ℝ (Fin n)}
    (hη_G : Continuous η_G) :
    operatorRisk f hf h μ hk Δ η_g η_G ≤
      3 * ∫ x₀, ‖flow f hf Δ x₀ - η_G (measurementSeq f hf h k Δ Δ x₀)‖ ^ 2 ∂μ +
      3 * ∫ x₀, ‖η_G (measurementSeq f hf h k Δ Δ x₀) -
        η_G (snocPastSeq f hf h hk Δ x₀ (η_g (pastSeq f hf h k Δ x₀)))‖ ^ 2 ∂μ := by
  have hint_lhs := integrable_snoc_autoregressive_term f hf htan h hh_cont hh_meas hμX hk Δ
    (continuous_timeStepFlow f hf Δ).continuousOn (continuous_timeStepFlow f hf Δ).measurable
    hη_g hη_G
  have hint_G : Integrable (fun x₀ ↦
      ‖flow f hf Δ x₀ - η_G (measurementSeq f hf h k Δ Δ x₀)‖ ^ 2) μ :=
    integrable_of_continuousOn_of_ae_mem hX.isCompact hμX
      (((continuous_flow_apply f hf Δ).measurable.sub (hη_G.measurable.comp
        (measurable_measurementSeq_apply f hf hh_meas k Δ Δ))).norm.pow_const 2)
      (((continuous_flow_apply f hf Δ).continuousOn.sub
        (hη_G.comp_continuousOn (continuousOn_measurementSeq hf htan hh_cont k Δ Δ))).norm.pow 2)
  have hint_g : Integrable (fun x₀ ↦
      ‖η_G (measurementSeq f hf h k Δ Δ x₀) -
        η_G (snocPastSeq f hf h hk Δ x₀ (η_g (pastSeq f hf h k Δ x₀)))‖ ^ 2) μ :=
    integrable_snoc_autoregressive_term f hf htan h hh_cont hh_meas hμX hk Δ
      (hη_G.comp_continuousOn (continuousOn_measurementSeq hf htan hh_cont k Δ Δ))
      (hη_G.measurable.comp (measurable_measurementSeq_apply f hf hh_meas k Δ Δ)) hη_g hη_G
  rw [operatorRisk_def, ← integral_const_mul, ← integral_const_mul,
    ← integral_add (hint_G.const_mul 3) (hint_g.const_mul 3)]
  refine integral_mono_ae hint_lhs ((hint_G.const_mul 3).add (hint_g.const_mul 3)) ?_
  filter_upwards [hμX] with x₀ hx₀
  have hrep := timeStepFlow_eq_recon_autoregressive f hf h hk Δ hg_eq hG_eq hx₀
  have hg0 : g (pastSeq f hf h k Δ x₀) = tokenizedOutput f hf h Δ x₀ := by
    rw [pastSeq_def, hg_eq x₀ hx₀ 0, zero_add]
  have hcast_eq : snocPastSeq f hf h hk Δ x₀ (g (pastSeq f hf h k Δ x₀)) =
      measurementSeq f hf h k Δ Δ x₀ := by rw [hg0, snocPastSeq_tokenizedOutput]
  rw [hrep, hcast_eq, ← hG_eq x₀ hx₀ Δ]
  set u := G (measurementSeq f hf h k Δ Δ x₀) - η_G (measurementSeq f hf h k Δ Δ x₀)
  set v := η_G (measurementSeq f hf h k Δ Δ x₀) -
    η_G (snocPastSeq f hf h hk Δ x₀ (η_g (pastSeq f hf h k Δ x₀)))
  rw [show G (measurementSeq f hf h k Δ Δ x₀) -
    η_G (snocPastSeq f hf h hk Δ x₀ (η_g (pastSeq f hf h k Δ x₀))) = u + v by simp [u, v]]
  have hsq : ‖u + v‖ ^ 2 ≤ (‖u‖ + ‖v‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le u v) 2
  nlinarith [sq_nonneg (‖u‖ - ‖v‖), sq_nonneg ‖u‖, sq_nonneg ‖v‖]

/-- Lipschitz propagation through `η_G` (`eq:LipshitzEta_G`, `A_1.tex:60–65`). -/
theorem integral_recon_diff_snoc_le_lipschitz [hX : IsCompactSmoothDomain X ν]
    (htan : ∀ x ∈ frontier X, ⟪f x, ν x⟫_ℝ = 0)
    (hh_cont : ContinuousOn h X) (hh_meas : Measurable h)
    {μ : Measure (EuclideanSpace ℝ (Fin n))} [IsFiniteMeasure μ]
    (hμX : ∀ᵐ x ∂μ, x ∈ X) {k : ℕ} (hk : 1 ≤ k) (Δ : ℝ)
    {g : (Fin k → EuclideanSpace ℝ (Fin m)) → EuclideanSpace ℝ (Fin m)}
    (hg_eq : ∀ x₀ ∈ X, ∀ t : ℝ,
      g (measurementSeq f hf h k Δ t x₀) = tokenizedOutput f hf h (t + Δ) x₀)
    {η_g : (Fin k → EuclideanSpace ℝ (Fin m)) → EuclideanSpace ℝ (Fin m)} (hη_g : Continuous η_g)
    {η_G : (Fin k → EuclideanSpace ℝ (Fin m)) → EuclideanSpace ℝ (Fin n)}
    {L_G : ℝ≥0} (hL_G : LipschitzWith L_G η_G) :
    ∫ x₀, ‖η_G (measurementSeq f hf h k Δ Δ x₀) -
      η_G (snocPastSeq f hf h hk Δ x₀ (η_g (pastSeq f hf h k Δ x₀)))‖ ^ 2 ∂μ ≤
      (L_G : ℝ) ^ 2 * ∫ x₀, ‖g (pastSeq f hf h k Δ x₀) - η_g (pastSeq f hf h k Δ x₀)‖ ^ 2 ∂μ := by
  have hint_lhs := integrable_snoc_autoregressive_term f hf htan h hh_cont hh_meas hμX hk Δ
    (hL_G.continuous.comp_continuousOn (continuousOn_measurementSeq hf htan hh_cont k Δ Δ))
    (hL_G.continuous.measurable.comp (measurable_measurementSeq_apply f hf hh_meas k Δ Δ))
    hη_g hL_G.continuous
  have hint_rhs : Integrable (fun x₀ ↦
      ‖g (pastSeq f hf h k Δ x₀) - η_g (pastSeq f hf h k Δ x₀)‖ ^ 2) μ := by
    have hae_eq : ∀ᵐ x₀ ∂μ, ‖tokenizedOutput f hf h Δ x₀ - η_g (pastSeq f hf h k Δ x₀)‖ ^ 2 =
        ‖g (pastSeq f hf h k Δ x₀) - η_g (pastSeq f hf h k Δ x₀)‖ ^ 2 := by
      filter_upwards [hμX] with x₀ hx₀; rw [pastSeq_def, hg_eq x₀ hx₀ 0, zero_add]
    refine (integrable_of_continuousOn_of_ae_mem hX.isCompact hμX
      (((hh_meas.comp (continuous_flow_apply f hf Δ).measurable).sub (hη_g.measurable.comp
        (measurable_measurementSeq_apply f hf hh_meas k Δ 0))).norm.pow_const 2)
      (((continuousOn_tokenizedOutput hf htan hh_cont Δ).sub
        (hη_g.comp_continuousOn (continuousOn_pastSeq hf htan hh_cont k Δ))).norm.pow 2)).congr
      hae_eq
  rw [← integral_const_mul]
  refine integral_mono_ae hint_lhs (hint_rhs.const_mul _) ?_
  filter_upwards [hμX] with x₀ hx₀
  have hg0 : g (pastSeq f hf h k Δ x₀) = tokenizedOutput f hf h Δ x₀ := by
    rw [pastSeq_def, hg_eq x₀ hx₀ 0, zero_add]
  have hcast_eq : snocPastSeq f hf h hk Δ x₀ (g (pastSeq f hf h k Δ x₀)) =
      measurementSeq f hf h k Δ Δ x₀ := by rw [hg0, snocPastSeq_tokenizedOutput]
  rw [← hcast_eq]
  have hdist : dist
      (snocPastSeq f hf h hk Δ x₀ (g (pastSeq f hf h k Δ x₀)))
      (snocPastSeq f hf h hk Δ x₀ (η_g (pastSeq f hf h k Δ x₀))) ≤
      ‖g (pastSeq f hf h k Δ x₀) - η_g (pastSeq f hf h k Δ x₀)‖ := by
    rw [dist_pi_le_iff (norm_nonneg _)]; intro i; dsimp only [snocPastSeq]
    rcases Fin.lastCases (motive := fun j : Fin (k - 1 + 1) ↦ j.1 < k - 1 ∨ j = Fin.last (k - 1))
      (Or.inr rfl) (fun j ↦ Or.inl j.2)
      (Fin.cast (Nat.sub_add_cancel hk).symm i) with hlt | hlast
    · have hc : Fin.cast (Nat.sub_add_cancel hk).symm i =
          Fin.castSucc ⟨(Fin.cast (Nat.sub_add_cancel hk).symm i).1, hlt⟩ := by ext; rfl
      rw [hc, Fin.snoc_castSucc, Fin.snoc_castSucc, dist_self]; exact norm_nonneg _
    · rw [hlast, Fin.snoc_last]; simp [dist_eq_norm]
  have hlip_pt := hL_G.dist_le_mul
    (snocPastSeq f hf h hk Δ x₀ (g (pastSeq f hf h k Δ x₀)))
    (snocPastSeq f hf h hk Δ x₀ (η_g (pastSeq f hf h k Δ x₀)))
  rw [dist_eq_norm] at hlip_pt
  have hle : ‖η_G (snocPastSeq f hf h hk Δ x₀ (g (pastSeq f hf h k Δ x₀))) -
      η_G (snocPastSeq f hf h hk Δ x₀ (η_g (pastSeq f hf h k Δ x₀)))‖ ≤
      (L_G : ℝ) * ‖g (pastSeq f hf h k Δ x₀) - η_g (pastSeq f hf h k Δ x₀)‖ :=
    hlip_pt.trans (mul_le_mul_of_nonneg_left hdist L_G.coe_nonneg)
  calc ‖η_G _ - η_G _‖ ^ 2
      ≤ ((L_G : ℝ) * ‖g (pastSeq f hf h k Δ x₀) - η_g (pastSeq f hf h k Δ x₀)‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hle 2
    _ = (L_G : ℝ) ^ 2 * ‖g (pastSeq f hf h k Δ x₀) - η_g (pastSeq f hf h k Δ x₀)‖ ^ 2 := by ring

private lemma integral_pushforward_single_le_gridAvg [hX : IsCompactSmoothDomain X ν]
    (htan : ∀ x ∈ frontier X, ⟪f x, ν x⟫_ℝ = 0)
    {f_μ : EuclideanSpace ℝ (Fin n) → ℝ} {κ_min κ_max : ℝ}
    (hκ_min_pos : 0 < κ_min) (hκ_min : ∀ x ∈ X, κ_min ≤ f_μ x) (hκ_max : ∀ x ∈ X, f_μ x ≤ κ_max)
    {S : Finset ℕ} {l₀ : ℕ} (hl₀ : l₀ ∈ S)
    {termFn : ℕ → EuclideanSpace ℝ (Fin n) → ℝ} (hterm_cont : ContinuousOn (termFn l₀) X)
    (hterm_nn : ∀ l ∈ S, ∀ x, 0 ≤ termFn l x) {lhsFn : EuclideanSpace ℝ (Fin n) → ℝ} (t_shift : ℝ)
    (hlhs_shift : ∀ x₀ ∈ X, lhsFn x₀ = termFn l₀ (flow f hf (-t_shift) x₀)) :
    ∫ x₀, lhsFn x₀ ∂(absContDensityMeasure X f_μ) ≤
      ((κ_max / κ_min) * (n.factorial : ℝ) * (Real.exp ((L : ℝ) * |t_shift|)) ^ n) *
        (S.card : ℝ) *
        ((S.card : ℝ)⁻¹ * ∑ l ∈ S, ∫ x₀', termFn l x₀' ∂(absContDensityMeasure X f_μ)) := by
  let μ := absContDensityMeasure X f_μ
  have : IsFiniteMeasure μ :=
    isFiniteMeasure_absContDensityMeasure_of_bddAbove hX.isCompact hκ_max
  have hμX : ∀ᵐ x ∂μ, x ∈ X :=
    ae_mem_absContDensityMeasure hX.isCompact.isClosed.measurableSet f_μ
  by_cases hXne : X.Nonempty
  · obtain ⟨x_witness, hx_witness⟩ := hXne
    have hκ_max_pos : 0 < κ_max :=
      hκ_min_pos.trans_le ((hκ_min x_witness hx_witness).trans (hκ_max x_witness hx_witness))
    have hint_eq : ∫ x₀, lhsFn x₀ ∂μ = ∫ x₀, termFn l₀ (flow f hf (-t_shift) x₀) ∂μ := by
      refine integral_congr_ae ?_; filter_upwards [hμX] with x₀ hx₀; exact hlhs_shift x₀ hx₀
    have hpush := integral_comp_flow_neg_le_of_continuousOn (f_μ := f_μ) hf htan hκ_min_pos hκ_min
      hκ_max t_shift hterm_cont (fun x _ ↦ hterm_nn l₀ hl₀ x)
    have hle_sum : ∫ x₀', termFn l₀ x₀' ∂μ ≤ ∑ l ∈ S, ∫ x₀', termFn l x₀' ∂μ :=
      Finset.single_le_sum (f := fun l ↦ ∫ x₀', termFn l x₀' ∂μ)
        (fun l hl ↦ integral_nonneg fun x ↦ hterm_nn l hl x) hl₀
    have hpos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨l₀, hl₀⟩)
    have hsum_eq : ∑ l ∈ S, ∫ x₀', termFn l x₀' ∂μ =
        (S.card : ℝ) * ((S.card : ℝ)⁻¹ * ∑ l ∈ S, ∫ x₀', termFn l x₀' ∂μ) := by
      rw [← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul]
    rw [hint_eq]
    calc ∫ x₀, termFn l₀ (flow f hf (-t_shift) x₀) ∂μ
        ≤ ((κ_max / κ_min) * (n.factorial : ℝ) * (Real.exp ((L : ℝ) * |t_shift|)) ^ n) *
            ∫ x₀', termFn l₀ x₀' ∂μ := hpush
      _ ≤ ((κ_max / κ_min) * (n.factorial : ℝ) * (Real.exp ((L : ℝ) * |t_shift|)) ^ n) *
            ((S.card : ℝ) * ((S.card : ℝ)⁻¹ * ∑ l ∈ S, ∫ x₀', termFn l x₀' ∂μ)) :=
          mul_le_mul_of_nonneg_left (hle_sum.trans_eq hsum_eq) (by positivity)
      _ = ((κ_max / κ_min) * (n.factorial : ℝ) * (Real.exp ((L : ℝ) * |t_shift|)) ^ n) *
            (S.card : ℝ) * ((S.card : ℝ)⁻¹ * ∑ l ∈ S, ∫ x₀', termFn l x₀' ∂μ) := by ring
  · rw [Set.not_nonempty_iff_eq_empty] at hXne
    have hμ0 : absContDensityMeasure X f_μ = 0 := by simp [absContDensityMeasure_def, hXne]
    simp [hμ0]

/-- Radon–Nikodym pushforward estimate for `g` (`eq:Est_g`, `A_1.tex:66–75` and `101–113`). -/
theorem integral_pastSeq_sub_le_popLossG [IsCompactSmoothDomain X ν]
    (htan : ∀ x ∈ frontier X, ⟪f x, ν x⟫_ℝ = 0) (hh_cont : ContinuousOn h X)
    {f_μ : EuclideanSpace ℝ (Fin n) → ℝ} {κ_min κ_max : ℝ}
    (hκ_min_pos : 0 < κ_min) (hκ_min : ∀ x ∈ X, κ_min ≤ f_μ x) (hκ_max : ∀ x ∈ X, f_μ x ≤ κ_max)
    {k M_steps : ℕ} (hkM : k < M_steps) (Δ : ℝ)
    {g : (Fin k → EuclideanSpace ℝ (Fin m)) → EuclideanSpace ℝ (Fin m)}
    (hg_eq : ∀ x₀ ∈ X, ∀ t : ℝ,
      g (measurementSeq f hf h k Δ t x₀) = tokenizedOutput f hf h (t + Δ) x₀)
    {η_g : (Fin k → EuclideanSpace ℝ (Fin m)) → EuclideanSpace ℝ (Fin m)}
    (hη_g : Continuous η_g) :
    ∫ x₀, ‖g (pastSeq f hf h k Δ x₀) - η_g (pastSeq f hf h k Δ x₀)‖ ^ 2
        ∂(absContDensityMeasure X f_μ) ≤
      ((κ_max / κ_min) * (n.factorial : ℝ) * (Real.exp ((L : ℝ) * |(k : ℝ) * Δ|)) ^ n) *
        ((M_steps - k : ℕ) : ℝ) *
        popLossG f hf h (absContDensityMeasure X f_μ) k M_steps Δ η_g := by
  simpa only [popLossG_def, Nat.card_Ico] using integral_pushforward_single_le_gridAvg htan
    hκ_min_pos hκ_min hκ_max (S := Finset.Ico k M_steps) (l₀ := k)
    (Finset.mem_Ico.mpr ⟨le_rfl, hkM⟩)
    (termFn := fun l x₀' ↦ ‖η_g (measurementSeq f hf h k Δ ((l : ℝ) * Δ) x₀') -
      tokenizedOutput f hf h (((l + 1 : ℕ) : ℝ) * Δ) x₀'‖ ^ 2)
    (((hη_g.comp_continuousOn (continuousOn_measurementSeq hf htan hh_cont k Δ _)).sub
      (continuousOn_tokenizedOutput hf htan hh_cont _)).norm.pow 2)
    (fun _ _ _ ↦ sq_nonneg _)
    (lhsFn := fun x₀ ↦ ‖g (pastSeq f hf h k Δ x₀) - η_g (pastSeq f hf h k Δ x₀)‖ ^ 2)
    ((k : ℝ) * Δ) (fun x₀ hx₀ ↦ by
      have hg0 : g (pastSeq f hf h k Δ x₀) = tokenizedOutput f hf h Δ x₀ := by
        rw [pastSeq_def, hg_eq x₀ hx₀ 0, zero_add]
      have hm_shift : measurementSeq f hf h k Δ ((k : ℝ) * Δ) (flow f hf (-((k : ℝ) * Δ)) x₀) =
          pastSeq f hf h k Δ x₀ := by
        rw [measurementSeq_eq_pastSeq_flow, ← flow_add, neg_add_cancel, flow_zero]
      have ht_shift : tokenizedOutput f hf h (((k + 1 : ℕ) : ℝ) * Δ)
          (flow f hf (-((k : ℝ) * Δ)) x₀) = tokenizedOutput f hf h Δ x₀ := by
        rw [← tokenizedOutput_add]; congr 1; push_cast; ring
      rw [hg0, norm_sub_rev, hm_shift, ht_shift])

/-- Radon–Nikodym pushforward estimate for `G` (`eq:Estimate_G`,
`A_1.tex:78–84` and `101–113`). -/
theorem integral_flow_sub_recon_le_popLossRecon [IsCompactSmoothDomain X ν]
    (htan : ∀ x ∈ frontier X, ⟪f x, ν x⟫_ℝ = 0) (hh_cont : ContinuousOn h X)
    {f_μ : EuclideanSpace ℝ (Fin n) → ℝ} {κ_min κ_max : ℝ}
    (hκ_min_pos : 0 < κ_min) (hκ_min : ∀ x ∈ X, κ_min ≤ f_μ x) (hκ_max : ∀ x ∈ X, f_μ x ≤ κ_max)
    {k M_steps : ℕ} (hkM : k < M_steps) (Δ : ℝ)
    {η_G : (Fin k → EuclideanSpace ℝ (Fin m)) → EuclideanSpace ℝ (Fin n)}
    (hη_G : Continuous η_G) :
    ∫ x₀, ‖flow f hf Δ x₀ - η_G (measurementSeq f hf h k Δ Δ x₀)‖ ^ 2
        ∂(absContDensityMeasure X f_μ) ≤
      ((κ_max / κ_min) * (n.factorial : ℝ) * (Real.exp ((L : ℝ) * |(k : ℝ) * Δ|)) ^ n) *
        ((M_steps + 1 - k : ℕ) : ℝ) *
        popLossRecon f hf h (absContDensityMeasure X f_μ) k M_steps Δ η_G := by
  simpa only [popLossRecon_def, Nat.card_Ico] using integral_pushforward_single_le_gridAvg htan
    hκ_min_pos hκ_min hκ_max (S := Finset.Ico k (M_steps + 1)) (l₀ := k + 1)
    (Finset.mem_Ico.mpr ⟨Nat.le_succ k, Nat.add_lt_add_right hkM 1⟩)
    (termFn := fun l x₀' ↦ ‖η_G (measurementSeq f hf h k Δ ((l : ℝ) * Δ) x₀') -
      flow f hf ((l : ℝ) * Δ) x₀'‖ ^ 2)
    (((hη_G.comp_continuousOn (continuousOn_measurementSeq hf htan hh_cont k Δ _)).sub
      (continuous_flow_apply f hf _).continuousOn).norm.pow 2)
    (fun _ _ _ ↦ sq_nonneg _)
    (lhsFn := fun x₀ ↦ ‖flow f hf Δ x₀ - η_G (measurementSeq f hf h k Δ Δ x₀)‖ ^ 2)
    ((k : ℝ) * Δ) (fun x₀ _ ↦ by
      have hm_shift : measurementSeq f hf h k Δ (((k + 1 : ℕ) : ℝ) * Δ)
          (flow f hf (-((k : ℝ) * Δ)) x₀) = measurementSeq f hf h k Δ Δ x₀ := by
        rw [measurementSeq_eq_pastSeq_flow, measurementSeq_eq_pastSeq_flow, ← flow_add]
        congr 2; push_cast; ring
      have hf_shift : flow f hf (((k + 1 : ℕ) : ℝ) * Δ) (flow f hf (-((k : ℝ) * Δ)) x₀) =
          flow f hf Δ x₀ := by
        rw [← flow_add]; congr 1; push_cast; ring
      rw [norm_sub_rev, hm_shift, hf_shift])

/-- **Theorem 5: Autoregressive PAC-learning of `S_Δ`** (`thm:autoregPAC`,
`Theoretical_Foundations.tex:242–248`, `A_1.tex:49–113`). -/
theorem pac_learn_autoregressiveOperator (hXne : X.Nonempty) [hX : IsCompactSmoothDomain X ν]
    (htan : ∀ x ∈ frontier X, ⟪f x, ν x⟫_ℝ = 0)
    (hh_cont : ContinuousOn h X) (hh_meas : Measurable h)
    {f_μ : EuclideanSpace ℝ (Fin n) → ℝ} {κ_min κ_max : ℝ}
    (hκ_min_pos : 0 < κ_min) (hκ_min : ∀ x ∈ X, κ_min ≤ f_μ x)
    (hκ_max : ∀ x ∈ X, f_μ x ≤ κ_max) [IsProbabilityMeasure (absContDensityMeasure X f_μ)]
    {k M_steps : ℕ} (hk : 1 ≤ k) (hkM : k < M_steps) (Δ : ℝ)
    {g : (Fin k → EuclideanSpace ℝ (Fin m)) → EuclideanSpace ℝ (Fin m)}
    (hg_cont : ContinuousOn g (trajHistoryMap f hf h k Δ '' X))
    (hg_eq : ∀ x₀ ∈ X, ∀ t : ℝ,
      g (measurementSeq f hf h k Δ t x₀) = tokenizedOutput f hf h (t + Δ) x₀)
    {G : (Fin k → EuclideanSpace ℝ (Fin m)) → EuclideanSpace ℝ (Fin n)}
    (hG_cont : ContinuousOn G (trajHistoryMap f hf h k Δ '' X))
    (hG_eq : ∀ x₀ ∈ X, ∀ t : ℝ, G (measurementSeq f hf h k Δ t x₀) = flow f hf t x₀)
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    ∃ (W_g : ℕ) (M_g : ℝ) (W_G : ℕ) (M_G : ℝ) (N₀ : ℕ), 0 ≤ M_g ∧ 0 ≤ M_G ∧
      ∀ N ≥ N₀,
        ∀ (θHat_g : (ℕ → EuclideanSpace ℝ (Fin n)) → VecParamVec (k * m) m W_g)
          (θHat_G : (ℕ → EuclideanSpace ℝ (Fin n)) → VecParamVec (k * m) n W_G),
          (∀ ω, IsERMOn (paramCube (k * m) m W_g M_g)
            (fun θ ↦ empLossG f hf h k M_steps N Δ (evalParamSeqTanh θ) ω) (θHat_g ω)) →
          (∀ ω, IsERMOn (paramCube (k * m) n W_G M_G)
            (fun θ ↦ empLossRecon f hf h k M_steps N Δ (evalParamSeqTanh θ) ω) (θHat_G ω)) →
          (Measure.infinitePi (fun _ : ℕ ↦ absContDensityMeasure X f_μ)).real
            {ω | operatorRisk f hf h (absContDensityMeasure X f_μ) hk Δ
              (evalParamSeqTanh (θHat_g ω)) (evalParamSeqTanh (θHat_G ω)) ≤ ε} ≥ 1 - δ := by
  let μ := absContDensityMeasure X f_μ
  have hμX : ∀ᵐ x ∂μ, x ∈ X :=
    ae_mem_absContDensityMeasure hX.isCompact.isClosed.measurableSet f_μ
  obtain ⟨x_witness, hx_witness⟩ := hXne
  have hκ_max_pos : 0 < κ_max :=
    hκ_min_pos.trans_le ((hκ_min x_witness hx_witness).trans (hκ_max x_witness hx_witness))
  let C_rn : ℝ := (κ_max / κ_min) * (n.factorial : ℝ) * (Real.exp ((L : ℝ) * |(k : ℝ) * Δ|)) ^ n
  have hCrn_pos : 0 < C_rn := by
    have hfac : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
    have hexp : (0 : ℝ) < (Real.exp ((L : ℝ) * |(k : ℝ) * Δ|)) ^ n := pow_pos (Real.exp_pos _) n
    have hdiv : 0 < κ_max / κ_min := div_pos hκ_max_pos hκ_min_pos; positivity
  have hsteps_G : (0 : ℝ) < ((M_steps + 1 - k : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsteps_g : (0 : ℝ) < ((M_steps - k : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.sub_pos_of_lt hkM)
  let ε_G : ℝ := ε / (6 * C_rn * ((M_steps + 1 - k : ℕ) : ℝ))
  have hε_G : 0 < ε_G := by positivity
  obtain ⟨W_G, M_G, N_G, A_G, hM_G, hAG_meas, hAG_prob, hAG_bound⟩ :=
    exists_pac_good_event_G htan hh_cont hh_meas hμX k M_steps Δ hG_cont hG_eq hε_G (half_pos hδ)
  let L_G : ℝ := (stateLipschitzConst k m n W_G M_G : ℝ)
  have hLG_nn : 0 ≤ L_G := (stateLipschitzConst k m n W_G M_G).coe_nonneg
  let ε_g : ℝ := ε / (6 * (L_G ^ 2 + 1) * C_rn * ((M_steps - k : ℕ) : ℝ))
  have hε_g : 0 < ε_g := by positivity
  obtain ⟨W_g, M_g, N_g, A_g, hM_g, hAg_meas, hAg_prob, hAg_bound⟩ :=
    exists_pac_good_event_g htan hh_cont hh_meas hμX k M_steps Δ hg_cont hg_eq hε_g (half_pos hδ)
  refine ⟨W_g, M_g, W_G, M_G, max N_g N_G, hM_g, hM_G, fun N hN θHat_g θHat_G hERMg hERMG ↦ ?_⟩
  let P_inf := Measure.infinitePi (fun _ : ℕ ↦ μ)
  have hN_g : N_g ≤ N := (le_max_left N_g N_G).trans hN
  have hN_G : N_G ≤ N := (le_max_right N_g N_G).trans hN
  have hsub : A_G N ∩ A_g N ⊆ {ω | operatorRisk f hf h μ hk Δ
      (evalParamSeqTanh (θHat_g ω)) (evalParamSeqTanh (θHat_G ω)) ≤ ε} := by
    rintro ω ⟨hωG, hωg⟩; rw [Set.mem_ofPred_eq]
    have hlossG := hAG_bound N hN_G ω hωG (θHat_G ω) (hERMG ω)
    have hlossg := hAg_bound N hN_g ω hωg (θHat_g ω) (hERMg ω)
    have hLipG : LipschitzWith (stateLipschitzConst k m n W_G M_G)
        (evalParamSeqTanh (θHat_G ω)) := lipschitzWith_evalParamSeqTanh_state (hERMG ω).1
    have hdec := operatorRisk_le_three_mul_add (μ := μ) htan hh_cont hh_meas hμX hk Δ hg_eq hG_eq
      (continuous_evalParamSeqTanh_state (θHat_g ω))
      (continuous_evalParamSeqTanh_state (θHat_G ω))
    have h1 : ∫ x₀, ‖flow f hf Δ x₀ -
        evalParamSeqTanh (θHat_G ω) (measurementSeq f hf h k Δ Δ x₀)‖ ^ 2 ∂μ ≤
        C_rn * ((M_steps + 1 - k : ℕ) : ℝ) * ε_G :=
      (integral_flow_sub_recon_le_popLossRecon (f_μ := f_μ) htan hh_cont hκ_min_pos hκ_min
        hκ_max hkM Δ (continuous_evalParamSeqTanh_state (θHat_G ω))).trans
        (mul_le_mul_of_nonneg_left hlossG (by positivity))
    have h2 : ∫ x₀, ‖evalParamSeqTanh (θHat_G ω) (measurementSeq f hf h k Δ Δ x₀) -
        evalParamSeqTanh (θHat_G ω)
          (snocPastSeq f hf h hk Δ x₀
            (evalParamSeqTanh (θHat_g ω) (pastSeq f hf h k Δ x₀)))‖ ^ 2 ∂μ ≤
        L_G ^ 2 * (C_rn * ((M_steps - k : ℕ) : ℝ) * ε_g) :=
      (integral_recon_diff_snoc_le_lipschitz (μ := μ) htan hh_cont hh_meas hμX hk Δ hg_eq
        (continuous_evalParamSeqTanh_state (θHat_g ω)) hLipG).trans
        (mul_le_mul_of_nonneg_left
          ((integral_pastSeq_sub_le_popLossG (f_μ := f_μ) htan hh_cont hκ_min_pos hκ_min
            hκ_max hkM Δ hg_eq (continuous_evalParamSeqTanh_state (θHat_g ω))).trans
            (mul_le_mul_of_nonneg_left hlossg (by positivity))) (sq_nonneg L_G))
    have h2' : L_G ^ 2 * (C_rn * ((M_steps - k : ℕ) : ℝ) * ε_g) ≤
        (L_G ^ 2 + 1) * C_rn * ((M_steps - k : ℕ) : ℝ) * ε_g := by
      have hnonneg : 0 ≤ C_rn * ((M_steps - k : ℕ) : ℝ) * ε_g := by positivity
      nlinarith
    have hterm1 : 3 * (C_rn * ((M_steps + 1 - k : ℕ) : ℝ) * ε_G) = ε / 2 := by
      dsimp only [ε_G]; have hne : 6 * C_rn * ((M_steps + 1 - k : ℕ) : ℝ) ≠ 0 := by positivity
      field_simp [hne]; ring
    have hterm2 : 3 * ((L_G ^ 2 + 1) * C_rn * ((M_steps - k : ℕ) : ℝ) * ε_g) = ε / 2 := by
      dsimp only [ε_g]; have hne : 6 * (L_G ^ 2 + 1) * C_rn * ((M_steps - k : ℕ) : ℝ) ≠ 0 := by
        positivity
      field_simp [hne]; ring
    linarith
  have hcompl_lt : P_inf.real (A_G N ∩ A_g N)ᶜ < δ := by
    rw [Set.compl_inter]
    calc P_inf.real ((A_G N)ᶜ ∪ (A_g N)ᶜ)
        ≤ P_inf.real (A_G N)ᶜ + P_inf.real (A_g N)ᶜ := measureReal_union_le _ _
      _ < δ / 2 + δ / 2 := add_lt_add (hAG_prob N hN_G) (hAg_prob N hN_g)
      _ = δ := add_halves δ
  have hadd := probReal_add_probReal_compl (μ := P_inf) ((hAG_meas N).inter (hAg_meas N))
  calc 1 - δ ≤ P_inf.real (A_G N ∩ A_g N) := by linarith
    _ ≤ P_inf.real {ω | operatorRisk f hf h μ hk Δ
          (evalParamSeqTanh (θHat_g ω)) (evalParamSeqTanh (θHat_G ω)) ≤ ε} :=
        measureReal_mono hsub

end Theorem5

/-! ### 5. Intended-domain joint non-vacuity witness (`Fin 1`) -/

section Witness

/-- Exact reconstruction map `G(y₀) = y₀` for the identity tokenizer on `Fin 1`. -/
@[expose] def witnessReconMap (y : Fin 1 → EuclideanSpace ℝ (Fin 1)) :
    EuclideanSpace ℝ (Fin 1) := y 0

theorem witnessReconMap_def (y) : witnessReconMap y = y 0 := rfl

/-- Exact autoregressive transition map `g(y₀) = S₁(y₀)` on `Fin 1`. -/
@[expose] def witnessAutoregMap (y : Fin 1 → EuclideanSpace ℝ (Fin 1)) :
    EuclideanSpace ℝ (Fin 1) :=
  timeStepFlow densityWitnessField lipschitzWith_densityWitnessField 1 (y 0)

theorem witnessAutoregMap_def (y) : witnessAutoregMap y =
    timeStepFlow densityWitnessField lipschitzWith_densityWitnessField 1 (y 0) := rfl

/-- Joint non-vacuity witness on `Fin 1` (`m = 1, k = 1, Δ = 1, M_steps = 2`) confirming that all
hypotheses of Theorem 4 (`g` and `G`) and Theorem 5 (`operatorRisk`) hold jointly on
`densityWitnessDomain`, `densityWitnessField`, and `densityWitnessMeasure`, with ERM existence and
a `1 / 10`-PAC guarantee at confidence `1 - 1 / 10`. -/
theorem operatorLearningWitness_joint :
    ∃ (W_g : ℕ) (M_g : ℝ) (W_G : ℕ) (M_G : ℝ) (N₀ : ℕ), 0 ≤ M_g ∧ 0 ≤ M_G ∧
      (∀ N ω, ∃ θHat_g, IsERMOn (paramCube (1 * 1) 1 W_g M_g)
        (fun θ ↦ empLossG densityWitnessField lipschitzWith_densityWitnessField id 1 2 N 1
          (evalParamSeqTanh θ) ω) θHat_g) ∧
      (∀ N ω, ∃ θHat_G, IsERMOn (paramCube (1 * 1) 1 W_G M_G)
        (fun θ ↦ empLossRecon densityWitnessField lipschitzWith_densityWitnessField id 1 2 N 1
          (evalParamSeqTanh θ) ω) θHat_G) ∧
      ∀ N ≥ N₀,
        ∀ (θHat_g : (ℕ → EuclideanSpace ℝ (Fin 1)) → VecParamVec (1 * 1) 1 W_g)
          (θHat_G : (ℕ → EuclideanSpace ℝ (Fin 1)) → VecParamVec (1 * 1) 1 W_G),
          (∀ ω, IsERMOn (paramCube (1 * 1) 1 W_g M_g)
            (fun θ ↦ empLossG densityWitnessField lipschitzWith_densityWitnessField id 1 2 N 1
              (evalParamSeqTanh θ) ω) (θHat_g ω)) →
          (∀ ω, IsERMOn (paramCube (1 * 1) 1 W_G M_G)
            (fun θ ↦ empLossRecon densityWitnessField lipschitzWith_densityWitnessField id 1 2 N 1
              (evalParamSeqTanh θ) ω) (θHat_G ω)) →
          (Measure.infinitePi (fun _ : ℕ ↦ densityWitnessMeasure)).real
            {ω | operatorRisk densityWitnessField lipschitzWith_densityWitnessField id
              densityWitnessMeasure (le_rfl : 1 ≤ 1) 1
              (evalParamSeqTanh (θHat_g ω)) (evalParamSeqTanh (θHat_G ω)) ≤ 1 / 10} ≥
            1 - 1 / 10 := by
  have : IsCompactSmoothDomain densityWitnessDomain id :=
    isCompactSmoothDomain_densityWitnessDomain
  have : IsProbabilityMeasure
      (absContDensityMeasure densityWitnessDomain densityWitnessDensity) := by
    rw [← densityWitnessMeasure_def]; exact isProbabilityMeasure_densityWitnessMeasure
  have hXne : densityWitnessDomain.Nonempty := ⟨0, by simp [densityWitnessDomain_def]⟩
  let L_w : ℝ≥0 := ⟨Real.pi, Real.pi_pos.le⟩
  have hf_w : LipschitzWith L_w densityWitnessField := lipschitzWith_densityWitnessField
  have hG_eq : ∀ x₀ ∈ densityWitnessDomain, ∀ t : ℝ,
      witnessReconMap (measurementSeq densityWitnessField hf_w id 1 1 t x₀) =
        flow densityWitnessField hf_w t x₀ := by
    intro x₀ _ t
    change measurementSeq densityWitnessField hf_w id 1 1 t x₀ 0 =
      flow densityWitnessField hf_w t x₀
    rw [measurementSeq_apply, tokenizedOutput_def, id_eq]
    have hsub : t - (((1 : ℕ) : ℝ) - 1 - ((0 : Fin 1).1 : ℝ)) * 1 = t := by norm_num
    rw [hsub]
  have hg_eq : ∀ x₀ ∈ densityWitnessDomain, ∀ t : ℝ,
      witnessAutoregMap (measurementSeq densityWitnessField hf_w id 1 1 t x₀) =
        tokenizedOutput densityWitnessField hf_w id (t + 1) x₀ := by
    intro x₀ hx₀ t
    change timeStepFlow densityWitnessField hf_w 1
      (witnessReconMap (measurementSeq densityWitnessField hf_w id 1 1 t x₀)) =
        tokenizedOutput densityWitnessField hf_w id (t + 1) x₀
    rw [hG_eq x₀ hx₀ t, timeStepFlow_def, tokenizedOutput_def, id_eq, ← flow_add, add_comm]
  obtain ⟨W_g, M_g, W_G, M_G, N₀, hMg, hMG, hPAC⟩ := pac_learn_autoregressiveOperator
    (X := densityWitnessDomain) (ν := id) (f := densityWitnessField) (hf := hf_w)
    (h := id) (f_μ := densityWitnessDensity) (κ_min := 1 / 2) (κ_max := 1 / 2)
    (k := 1) (M_steps := 2) (Δ := 1) (g := witnessAutoregMap) (G := witnessReconMap)
    (ε := 1 / 10) (δ := 1 / 10) hXne densityWitnessField_tangential continuousOn_id measurable_id
    (by norm_num) (fun _ _ ↦ by rw [densityWitnessDensity_def])
    (fun _ _ ↦ by rw [densityWitnessDensity_def]) le_rfl (by omega)
    ((continuous_timeStepFlow densityWitnessField hf_w 1).comp (continuous_apply 0)).continuousOn
    hg_eq (continuous_apply 0).continuousOn hG_eq (by norm_num) (by norm_num)
  refine ⟨W_g, M_g, W_G, M_G, N₀, hMg, hMG,
    fun N ω ↦ exists_isERMOn_empLossG densityWitnessField hf_w id 1 2 N 1 hMg ω,
    fun N ω ↦ exists_isERMOn_empLossRecon densityWitnessField hf_w id 1 2 N 1 hMG ω, ?_⟩
  simpa only [densityWitnessMeasure_def] using hPAC

end Witness

end Papers.arxiv_2507_04898
