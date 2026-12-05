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

public import Papers.arxiv_2508_16485.ShiftedODE

/-!
# QUICSORT Numerical Scheme, Contraction Splitting, and Linear Growth Bound

This module defines the QUICSORT numerical integrator (`def:QUICSORT`, `eq:QUICSORT`), establishes
the exact algebraic contraction decomposition `X_{n+1} = X̃_{n+1} + X̄_n`,
`V_{n+1} = Ṽ_{n+1} + V̄_n` (`eq:approximation_contraction_split`), and proves the linear growth
bound `thm:QUICSORT_linear_growth_bound` (`eq:approximation_difference_bound`) under `(A.2)`,
all under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2508.16485».quicsortC`, `quicsortV1`, `quicsortX1`, `quicsortX2`, `quicsortV2`,
  `quicsortXNext`, `quicsortVNext`, `quicsortNext`: stage components and single step of QUICSORT
  (`def:QUICSORT`, `eq:QUICSORT`).
* `Papers.«arxiv-2508.16485».quicsortSeq`, `quicsortProcess`: iterated QUICSORT sequence and
  Brownian-driven Markov chain.
* `Papers.«arxiv-2508.16485».quicsortSplit1`, `quicsortSplit2`, `quicsortCorrection`,
  `quicsortNext_eq_split_add_correction`: two-stage contraction splitting and exact algebraic
  decomposition (`eq:approximation_contraction_split`).
* `Papers.«arxiv-2508.16485».quicsortGrowthConst`, `lpNorm_quicsortNext_sub_le`,
  `lpNorm_quicsortNext_sub_euclid_le`: `L₂` linear growth bound
  (`thm:QUICSORT_linear_growth_bound`).

## Source correspondence

* `def:QUICSORT`, `eq:QUICSORT`, `eq:approximation_contraction_split`, and
  `thm:QUICSORT_linear_growth_bound` (`eq:approximation_difference_bound`) in `arXiv:2508.16485v1`.

## Formalization notes

* In `eq:approximation_contraction_split` (Appendix B, lines 1060–1065) and in the proof of
  `thm:QUICSORT_linear_growth_bound` (Appendix D, lines 1955–1963), the compiled manuscript omits
  the `1 / h_n` factor on the `C_n` coefficients and prints `+ σ(H_n - 6K_n)` in place of
  `- σ(H_n - 6K_n)` (and `φ_0(λ_1)` for `φ_0(λ_-)` on line 1981). The defining scheme
  `eq:QUICSORT` (lines 127–133) contains the correct `/ h_n` factors and `- σ(H_n - 6K_n)` sign;
  with those restored in `quicsortSplit1`, `quicsortSplit2`, the decomposition
  `quicsortNext_eq_split_add_correction` and `thm:QUICSORT_linear_growth_bound` hold identically.
-/

public section

noncomputable section

namespace Papers.arxiv_2508_16485

open MeasureTheory Real
open scoped ENNReal NNReal

/-! ### QUICSORT Numerical Step and Iteration (`def:QUICSORT`, `eq:QUICSORT`) -/

section QuicsortDefinition

/-- Forcing vector `C_n = σ (W_n - 12 K_n)` in QUICSORT (`def:QUICSORT`). -/
def quicsortC {d : ℕ} (γ u : ℝ) (W K : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  uldSigma γ u • (W - (12 : ℝ) • K)

theorem quicsortC_def {d : ℕ} (γ u : ℝ) (W K : EuclideanSpace ℝ (Fin d)) :
    quicsortC γ u W K = uldSigma γ u • (W - (12 : ℝ) • K) := by
  rw [quicsortC]

/-- Initial momentum shift `V_n^{(1)} = V_n + σ (H_n + 6 K_n)` in QUICSORT (`eq:QUICSORT`). -/
def quicsortV1 {d : ℕ} (γ u : ℝ) (V H K : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  V + uldSigma γ u • (H + (6 : ℝ) • K)

theorem quicsortV1_def {d : ℕ} (γ u : ℝ) (V H K : EuclideanSpace ℝ (Fin d)) :
    quicsortV1 γ u V H K = V + uldSigma γ u • (H + (6 : ℝ) • K) := by
  rw [quicsortV1]

/-- First intermediate position stage `X_n^{(1)}` of QUICSORT (`eq:QUICSORT`). -/
def quicsortX1 {d : ℕ} (γ u h : ℝ) (X V W H K : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  X + phiFn γ h 1 lambdaMinus • quicsortV1 γ u V H K +
    (phiFn γ h 2 lambdaMinus / h) • quicsortC γ u W K

theorem quicsortX1_def {d : ℕ} (γ u h : ℝ) (X V W H K : EuclideanSpace ℝ (Fin d)) :
    quicsortX1 γ u h X V W H K =
      X + phiFn γ h 1 lambdaMinus • quicsortV1 γ u V H K +
        (phiFn γ h 2 lambdaMinus / h) • quicsortC γ u W K := by
  rw [quicsortX1]

/-- Second intermediate position stage `X_n^{(2)}` of QUICSORT (`eq:QUICSORT`). -/
def quicsortX2 {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (γ u h : ℝ)
    (X V W H K : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  X + phiFn γ h 1 lambdaPlus • quicsortV1 γ u V H K -
    (phiFn γ h 1 (1 / 3 : ℝ) * u * h) • gradient f (quicsortX1 γ u h X V W H K) +
    (phiFn γ h 2 lambdaPlus / h) • quicsortC γ u W K

theorem quicsortX2_def {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (γ u h : ℝ)
    (X V W H K : EuclideanSpace ℝ (Fin d)) :
    quicsortX2 f γ u h X V W H K =
      X + phiFn γ h 1 lambdaPlus • quicsortV1 γ u V H K -
        (phiFn γ h 1 (1 / 3 : ℝ) * u * h) • gradient f (quicsortX1 γ u h X V W H K) +
        (phiFn γ h 2 lambdaPlus / h) • quicsortC γ u W K := by
  rw [quicsortX2]

/-- Intermediate momentum stage `V_n^{(2)}` of QUICSORT (`eq:QUICSORT`). -/
def quicsortV2 {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (γ u h : ℝ)
    (X V W H K : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  phiFn γ h 0 1 • quicsortV1 γ u V H K -
    ((1 / 2 : ℝ) * phiFn γ h 0 lambdaPlus * u * h) •
      gradient f (quicsortX1 γ u h X V W H K) -
    ((1 / 2 : ℝ) * phiFn γ h 0 lambdaMinus * u * h) •
      gradient f (quicsortX2 f γ u h X V W H K) +
    (phiFn γ h 1 1 / h) • quicsortC γ u W K

theorem quicsortV2_def {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (γ u h : ℝ)
    (X V W H K : EuclideanSpace ℝ (Fin d)) :
    quicsortV2 f γ u h X V W H K =
      phiFn γ h 0 1 • quicsortV1 γ u V H K -
        ((1 / 2 : ℝ) * phiFn γ h 0 lambdaPlus * u * h) •
          gradient f (quicsortX1 γ u h X V W H K) -
        ((1 / 2 : ℝ) * phiFn γ h 0 lambdaMinus * u * h) •
          gradient f (quicsortX2 f γ u h X V W H K) +
        (phiFn γ h 1 1 / h) • quicsortC γ u W K := by
  rw [quicsortV2]

/-- Updated position `X_{n+1}` of one QUICSORT step (`eq:QUICSORT`). -/
def quicsortXNext {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (γ u h : ℝ)
    (X V W H K : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  X - ((1 / 2 : ℝ) * phiFn γ h 1 lambdaPlus * u * h) •
      gradient f (quicsortX1 γ u h X V W H K) -
    ((1 / 2 : ℝ) * phiFn γ h 1 lambdaMinus * u * h) •
      gradient f (quicsortX2 f γ u h X V W H K) +
    phiFn γ h 1 1 • quicsortV1 γ u V H K +
    (phiFn γ h 2 1 / h) • quicsortC γ u W K

theorem quicsortXNext_def {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (γ u h : ℝ)
    (X V W H K : EuclideanSpace ℝ (Fin d)) :
    quicsortXNext f γ u h X V W H K =
      X - ((1 / 2 : ℝ) * phiFn γ h 1 lambdaPlus * u * h) •
          gradient f (quicsortX1 γ u h X V W H K) -
        ((1 / 2 : ℝ) * phiFn γ h 1 lambdaMinus * u * h) •
          gradient f (quicsortX2 f γ u h X V W H K) +
        phiFn γ h 1 1 • quicsortV1 γ u V H K +
        (phiFn γ h 2 1 / h) • quicsortC γ u W K := by
  rw [quicsortXNext]

/-- Updated momentum `V_{n+1} = V_n^{(2)} - σ (H_n - 6 K_n)` of one QUICSORT step
(`eq:QUICSORT`). -/
def quicsortVNext {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (γ u h : ℝ)
    (X V W H K : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  quicsortV2 f γ u h X V W H K - uldSigma γ u • (H - (6 : ℝ) • K)

theorem quicsortVNext_def {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (γ u h : ℝ)
    (X V W H K : EuclideanSpace ℝ (Fin d)) :
    quicsortVNext f γ u h X V W H K =
      quicsortV2 f γ u h X V W H K - uldSigma γ u • (H - (6 : ℝ) • K) := by
  rw [quicsortVNext]

/-- One step `(X_n, V_n) ↦ (X_{n+1}, V_{n+1})` of the QUICSORT method (`def:QUICSORT`). -/
def quicsortNext {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (γ u h : ℝ)
    (X V W H K : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) :=
  (quicsortXNext f γ u h X V W H K, quicsortVNext f γ u h X V W H K)

theorem quicsortNext_def {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (γ u h : ℝ)
    (X V W H K : EuclideanSpace ℝ (Fin d)) :
    quicsortNext f γ u h X V W H K =
      (quicsortXNext f γ u h X V W H K, quicsortVNext f γ u h X V W H K) := by
  rw [quicsortNext]

@[simp]
theorem quicsortNext_fst {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (γ u h : ℝ)
    (X V W H K : EuclideanSpace ℝ (Fin d)) :
    (quicsortNext f γ u h X V W H K).1 = quicsortXNext f γ u h X V W H K := by
  rw [quicsortNext_def]

@[simp]
theorem quicsortNext_snd {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (γ u h : ℝ)
    (X V W H K : EuclideanSpace ℝ (Fin d)) :
    (quicsortNext f γ u h X V W H K).2 = quicsortVNext f γ u h X V W H K := by
  rw [quicsortNext_def]

/-- Deterministic QUICSORT sequence iterated over time grid `t` and driving triples `(W, H, K)`
(`def:QUICSORT`). -/
def quicsortSeq {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (γ u : ℝ) (t : ℕ → ℝ)
    (W H K : ℕ → EuclideanSpace ℝ (Fin d))
    (q₀ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    ℕ → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)
  | 0 => q₀
  | n + 1 =>
      let q := quicsortSeq f γ u t W H K q₀ n
      quicsortNext f γ u (t (n + 1) - t n) q.1 q.2 (W n) (H n) (K n)

@[simp]
theorem quicsortSeq_zero {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (γ u : ℝ) (t : ℕ → ℝ)
    (W H K : ℕ → EuclideanSpace ℝ (Fin d))
    (q₀ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    quicsortSeq f γ u t W H K q₀ 0 = q₀ := by
  rw [quicsortSeq]

@[simp]
theorem quicsortSeq_succ {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (γ u : ℝ) (t : ℕ → ℝ)
    (W H K : ℕ → EuclideanSpace ℝ (Fin d))
    (q₀ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) (n : ℕ) :
    quicsortSeq f γ u t W H K q₀ (n + 1) =
      quicsortNext f γ u (t (n + 1) - t n)
        (quicsortSeq f γ u t W H K q₀ n).1 (quicsortSeq f γ u t W H K q₀ n).2
        (W n) (H n) (K n) := by
  rw [quicsortSeq]

/-- Brownian-driven QUICSORT Markov chain over time grid `t` (`def:QUICSORT`). -/
def quicsortProcess {Ω : Type*} {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (γ u : ℝ)
    (t : ℕ → ℝ) (W : ℝ → Ω → EuclideanSpace ℝ (Fin d))
    (q₀ : Ω → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) (n : ℕ) (ω : Ω) :
    EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) :=
  quicsortSeq f γ u t
    (fun k ↦ bmW W (t k) (t (k + 1)) ω)
    (fun k ↦ bmH W (t k) (t (k + 1)) ω)
    (fun k ↦ bmK W (t k) (t (k + 1)) ω)
    (q₀ ω) n

@[simp]
theorem quicsortProcess_zero {Ω : Type*} {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (γ u : ℝ)
    (t : ℕ → ℝ) (W : ℝ → Ω → EuclideanSpace ℝ (Fin d))
    (q₀ : Ω → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) (ω : Ω) :
    quicsortProcess f γ u t W q₀ 0 ω = q₀ ω := by
  rw [quicsortProcess, quicsortSeq_zero]

@[simp]
theorem quicsortProcess_succ {Ω : Type*} {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (γ u : ℝ)
    (t : ℕ → ℝ) (W : ℝ → Ω → EuclideanSpace ℝ (Fin d))
    (q₀ : Ω → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) (n : ℕ) (ω : Ω) :
    quicsortProcess f γ u t W q₀ (n + 1) ω =
      quicsortNext f γ u (t (n + 1) - t n)
        (quicsortProcess f γ u t W q₀ n ω).1 (quicsortProcess f γ u t W q₀ n ω).2
        (bmW W (t n) (t (n + 1)) ω) (bmH W (t n) (t (n + 1)) ω) (bmK W (t n) (t (n + 1)) ω) := by
  rw [quicsortProcess, quicsortSeq_succ]
  rfl

private theorem continuous_gradient_of_a2 {d : ℕ} {M₁ : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (ha2 : HasPotentialA2 M₁ f) : Continuous (gradient f) :=
  (LipschitzWith.of_dist_le_mul fun a b ↦ by
    simp_rw [dist_eq_norm]
    rw [Real.coe_toNNReal M₁ ha2.nonneg]
    exact ha2.lipschitz a b).continuous

/-- `AEStronglyMeasurable` preservation for `quicsortX1`. -/
theorem aestronglyMeasurable_quicsortX1 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {d : ℕ}
    (γ u h : ℝ) {X V W H K : Ω → EuclideanSpace ℝ (Fin d)}
    (hX : AEStronglyMeasurable X P) (hV : AEStronglyMeasurable V P)
    (hW : AEStronglyMeasurable W P) (hH : AEStronglyMeasurable H P)
    (hK : AEStronglyMeasurable K P) :
    AEStronglyMeasurable (fun ω ↦ quicsortX1 γ u h (X ω) (V ω) (W ω) (H ω) (K ω)) P := by
  simp_rw [quicsortX1_def, quicsortV1_def, quicsortC_def]
  exact ((hX.add (((hV.add ((hH.add (hK.const_smul (6 : ℝ))).const_smul (uldSigma γ u))).const_smul
    (phiFn γ h 1 lambdaMinus)))).add
    (((hW.sub (hK.const_smul (12 : ℝ))).const_smul (uldSigma γ u)).const_smul
      (phiFn γ h 2 lambdaMinus / h)))

/-- `AEStronglyMeasurable` preservation for `quicsortX2` under `(A.2)`. -/
theorem aestronglyMeasurable_quicsortX2 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {d : ℕ}
    {M₁ : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ} (ha2 : HasPotentialA2 M₁ f) (γ u h : ℝ)
    {X V W H K : Ω → EuclideanSpace ℝ (Fin d)}
    (hX : AEStronglyMeasurable X P) (hV : AEStronglyMeasurable V P)
    (hW : AEStronglyMeasurable W P) (hH : AEStronglyMeasurable H P)
    (hK : AEStronglyMeasurable K P) :
    AEStronglyMeasurable (fun ω ↦ quicsortX2 f γ u h (X ω) (V ω) (W ω) (H ω) (K ω)) P := by
  have hx1 := aestronglyMeasurable_quicsortX1 γ u h hX hV hW hH hK
  have hg1 := (continuous_gradient_of_a2 ha2).comp_aestronglyMeasurable hx1
  simp_rw [quicsortX2_def, quicsortV1_def, quicsortC_def]
  exact ((hX.add ((hV.add ((hH.add (hK.const_smul (6 : ℝ))).const_smul
    (uldSigma γ u))).const_smul (phiFn γ h 1 lambdaPlus))).sub
    (hg1.const_smul (phiFn γ h 1 (1 / 3 : ℝ) * u * h))).add
    (((hW.sub (hK.const_smul (12 : ℝ))).const_smul (uldSigma γ u)).const_smul
      (phiFn γ h 2 lambdaPlus / h))

/-- `AEStronglyMeasurable` preservation for `quicsortNext` under `(A.2)`. -/
theorem aestronglyMeasurable_quicsortNext {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {d : ℕ}
    {M₁ : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ} (ha2 : HasPotentialA2 M₁ f) (γ u h : ℝ)
    {X V W H K : Ω → EuclideanSpace ℝ (Fin d)}
    (hX : AEStronglyMeasurable X P) (hV : AEStronglyMeasurable V P)
    (hW : AEStronglyMeasurable W P) (hH : AEStronglyMeasurable H P)
    (hK : AEStronglyMeasurable K P) :
    AEStronglyMeasurable (fun ω ↦ quicsortNext f γ u h (X ω) (V ω) (W ω) (H ω) (K ω)) P := by
  have hx1 := aestronglyMeasurable_quicsortX1 γ u h hX hV hW hH hK
  have hx2 := aestronglyMeasurable_quicsortX2 ha2 γ u h hX hV hW hH hK
  have hg1 := (continuous_gradient_of_a2 ha2).comp_aestronglyMeasurable hx1
  have hg2 := (continuous_gradient_of_a2 ha2).comp_aestronglyMeasurable hx2
  have hv1 : AEStronglyMeasurable (fun ω ↦ quicsortV1 γ u (V ω) (H ω) (K ω)) P := by
    simp_rw [quicsortV1_def]
    exact hV.add ((hH.add (hK.const_smul (6 : ℝ))).const_smul (uldSigma γ u))
  have hc : AEStronglyMeasurable (fun ω ↦ quicsortC γ u (W ω) (K ω)) P := by
    simp_rw [quicsortC_def]
    exact (hW.sub (hK.const_smul (12 : ℝ))).const_smul (uldSigma γ u)
  have hxnext :
      AEStronglyMeasurable (fun ω ↦ quicsortXNext f γ u h (X ω) (V ω) (W ω) (H ω) (K ω)) P := by
    simp_rw [quicsortXNext_def]
    exact (((hX.sub (hg1.const_smul ((1 / 2 : ℝ) * phiFn γ h 1 lambdaPlus * u * h))).sub
      (hg2.const_smul ((1 / 2 : ℝ) * phiFn γ h 1 lambdaMinus * u * h))).add
      (hv1.const_smul (phiFn γ h 1 1))).add (hc.const_smul (phiFn γ h 2 1 / h))
  have hvnext :
      AEStronglyMeasurable (fun ω ↦ quicsortVNext f γ u h (X ω) (V ω) (W ω) (H ω) (K ω)) P := by
    simp_rw [quicsortVNext_def, quicsortV2_def]
    exact ((((hv1.const_smul (phiFn γ h 0 1)).sub
      (hg1.const_smul ((1 / 2 : ℝ) * phiFn γ h 0 lambdaPlus * u * h))).sub
      (hg2.const_smul ((1 / 2 : ℝ) * phiFn γ h 0 lambdaMinus * u * h))).add
      (hc.const_smul (phiFn γ h 1 1 / h))).sub
      ((hH.sub (hK.const_smul (6 : ℝ))).const_smul (uldSigma γ u))
  simp_rw [quicsortNext_def]
  exact hxnext.prodMk hvnext

end QuicsortDefinition

/-! ### Contraction Splitting (`eq:approximation_contraction_split`, repaired) -/

section ContractionSplitting

/-- Initial momentum shift `Ṽ_n^{(1)} = V_n + σ (H_n + 6 K_n)` in
`eq:approximation_contraction_split`. -/
def quicsortSplitV1 {d : ℕ} (γ u : ℝ) (V H K : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  V + uldSigma γ u • (H + (6 : ℝ) • K)

theorem quicsortSplitV1_def {d : ℕ} (γ u : ℝ) (V H K : EuclideanSpace ℝ (Fin d)) :
    quicsortSplitV1 γ u V H K = V + uldSigma γ u • (H + (6 : ℝ) • K) := by
  rw [quicsortSplitV1]

theorem quicsortSplitV1_eq {d : ℕ} (γ u : ℝ) (V H K : EuclideanSpace ℝ (Fin d)) :
    quicsortSplitV1 γ u V H K = quicsortV1 γ u V H K := by
  rw [quicsortSplitV1_def, quicsortV1_def]

/-- First intermediate position `X̃_n^{(1)}` in `eq:approximation_contraction_split`
(with `/ h` restored on `C_n`). -/
def quicsortSplitX1 {d : ℕ} (γ u h : ℝ) (X V W H K : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  X + phiFn γ h 1 lambdaMinus • quicsortSplitV1 γ u V H K +
    (phiFn γ h 2 lambdaMinus / h) • quicsortC γ u W K

theorem quicsortSplitX1_def {d : ℕ} (γ u h : ℝ) (X V W H K : EuclideanSpace ℝ (Fin d)) :
    quicsortSplitX1 γ u h X V W H K =
      X + phiFn γ h 1 lambdaMinus • quicsortSplitV1 γ u V H K +
        (phiFn γ h 2 lambdaMinus / h) • quicsortC γ u W K := by
  rw [quicsortSplitX1]

theorem quicsortSplitX1_eq {d : ℕ} (γ u h : ℝ) (X V W H K : EuclideanSpace ℝ (Fin d)) :
    quicsortSplitX1 γ u h X V W H K = quicsortX1 γ u h X V W H K := by
  rw [quicsortSplitX1_def, quicsortX1_def, quicsortSplitV1_eq]

/-- Split momentum `Ṽ_n^{(2)}` in `eq:approximation_contraction_split` (with `/ h` on `C_n`). -/
def quicsortSplitV2 {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (γ u h : ℝ)
    (X V W H K : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  phiFn γ h 0 lambdaPlus • quicsortSplitV1 γ u V H K -
    ((1 / 2 : ℝ) * phiFn γ h 0 (1 / 3 : ℝ) * u * h) •
      gradient f (quicsortSplitX1 γ u h X V W H K) +
    (phiFn γ h 1 lambdaPlus / h) • quicsortC γ u W K

theorem quicsortSplitV2_def {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (γ u h : ℝ)
    (X V W H K : EuclideanSpace ℝ (Fin d)) :
    quicsortSplitV2 f γ u h X V W H K =
      phiFn γ h 0 lambdaPlus • quicsortSplitV1 γ u V H K -
        ((1 / 2 : ℝ) * phiFn γ h 0 (1 / 3 : ℝ) * u * h) •
          gradient f (quicsortSplitX1 γ u h X V W H K) +
        (phiFn γ h 1 lambdaPlus / h) • quicsortC γ u W K := by
  rw [quicsortSplitV2]

/-- Split position `X̃_n^{(2)}` in `eq:approximation_contraction_split` (with `/ h` on `C_n`). -/
def quicsortSplitX2 {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (γ u h : ℝ)
    (X V W H K : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  X + phiFn γ h 1 lambdaPlus • quicsortSplitV1 γ u V H K -
    (phiFn γ h 1 (1 / 3 : ℝ) * u * h) • gradient f (quicsortSplitX1 γ u h X V W H K) +
    (phiFn γ h 2 lambdaPlus / h) • quicsortC γ u W K

theorem quicsortSplitX2_def {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (γ u h : ℝ)
    (X V W H K : EuclideanSpace ℝ (Fin d)) :
    quicsortSplitX2 f γ u h X V W H K =
      X + phiFn γ h 1 lambdaPlus • quicsortSplitV1 γ u V H K -
        (phiFn γ h 1 (1 / 3 : ℝ) * u * h) • gradient f (quicsortSplitX1 γ u h X V W H K) +
        (phiFn γ h 2 lambdaPlus / h) • quicsortC γ u W K := by
  rw [quicsortSplitX2]

theorem quicsortSplitX2_eq {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (γ u h : ℝ)
    (X V W H K : EuclideanSpace ℝ (Fin d)) :
    quicsortSplitX2 f γ u h X V W H K = quicsortX2 f γ u h X V W H K := by
  rw [quicsortSplitX2_def, quicsortX2_def, quicsortSplitV1_eq, quicsortSplitX1_eq]

/-- First contraction mapping `(X_n, V_n) ↦ (X̃_n^{(2)}, Ṽ_n^{(2)})`
(`thm:contractive_mapping_1`). -/
def quicsortSplit1 {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (γ u h : ℝ)
    (X V W H K : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) :=
  (quicsortSplitX2 f γ u h X V W H K, quicsortSplitV2 f γ u h X V W H K)

theorem quicsortSplit1_def {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (γ u h : ℝ)
    (X V W H K : EuclideanSpace ℝ (Fin d)) :
    quicsortSplit1 f γ u h X V W H K =
      (quicsortSplitX2 f γ u h X V W H K, quicsortSplitV2 f γ u h X V W H K) := by
  rw [quicsortSplit1]

@[simp]
theorem quicsortSplit1_fst {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (γ u h : ℝ)
    (X V W H K : EuclideanSpace ℝ (Fin d)) :
    (quicsortSplit1 f γ u h X V W H K).1 = quicsortSplitX2 f γ u h X V W H K := by
  rw [quicsortSplit1_def]

@[simp]
theorem quicsortSplit1_snd {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (γ u h : ℝ)
    (X V W H K : EuclideanSpace ℝ (Fin d)) :
    (quicsortSplit1 f γ u h X V W H K).2 = quicsortSplitV2 f γ u h X V W H K := by
  rw [quicsortSplit1_def]

/-- Position component `X̃_{n+1}` of the second mapping `(X₂, V₂) ↦ (X̃_{n+1}, Ṽ_{n+1})`
(`eq:approximation_contraction_split`, with `/ h` on `C_n`). -/
def quicsortSplit2X {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (γ u h : ℝ)
    (X₂ V₂ W K : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  X₂ - ((1 / 2 : ℝ) * phiFn γ h 1 lambdaMinus * u * h) • gradient f X₂ +
    phiFn γ h 1 lambdaMinus • V₂ +
    (phiFn γ h 2 lambdaMinus / h) • quicsortC γ u W K

theorem quicsortSplit2X_def {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (γ u h : ℝ)
    (X₂ V₂ W K : EuclideanSpace ℝ (Fin d)) :
    quicsortSplit2X f γ u h X₂ V₂ W K =
      X₂ - ((1 / 2 : ℝ) * phiFn γ h 1 lambdaMinus * u * h) • gradient f X₂ +
        phiFn γ h 1 lambdaMinus • V₂ +
        (phiFn γ h 2 lambdaMinus / h) • quicsortC γ u W K := by
  rw [quicsortSplit2X]

/-- Momentum component `Ṽ_{n+1}` of the second mapping `(X₂, V₂) ↦ (X̃_{n+1}, Ṽ_{n+1})`
(`eq:approximation_contraction_split`, with `/ h` on `C_n` and `- σ (H_n - 6 K_n)` restored). -/
def quicsortSplit2V {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (γ u h : ℝ)
    (X₂ V₂ W H K : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  phiFn γ h 0 lambdaMinus • V₂ -
    ((1 / 2 : ℝ) * phiFn γ h 0 lambdaMinus * u * h) • gradient f X₂ +
    (phiFn γ h 1 lambdaMinus / h) • quicsortC γ u W K -
    uldSigma γ u • (H - (6 : ℝ) • K)

theorem quicsortSplit2V_def {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (γ u h : ℝ)
    (X₂ V₂ W H K : EuclideanSpace ℝ (Fin d)) :
    quicsortSplit2V f γ u h X₂ V₂ W H K =
      phiFn γ h 0 lambdaMinus • V₂ -
        ((1 / 2 : ℝ) * phiFn γ h 0 lambdaMinus * u * h) • gradient f X₂ +
        (phiFn γ h 1 lambdaMinus / h) • quicsortC γ u W K -
        uldSigma γ u • (H - (6 : ℝ) • K) := by
  rw [quicsortSplit2V]

/-- Second contraction mapping `(X₂, V₂) ↦ (X̃_{n+1}, Ṽ_{n+1})` (`thm:contractive_mapping_2`). -/
def quicsortSplit2 {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (γ u h : ℝ)
    (X₂ V₂ W H K : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) :=
  (quicsortSplit2X f γ u h X₂ V₂ W K, quicsortSplit2V f γ u h X₂ V₂ W H K)

theorem quicsortSplit2_def {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (γ u h : ℝ)
    (X₂ V₂ W H K : EuclideanSpace ℝ (Fin d)) :
    quicsortSplit2 f γ u h X₂ V₂ W H K =
      (quicsortSplit2X f γ u h X₂ V₂ W K, quicsortSplit2V f γ u h X₂ V₂ W H K) := by
  rw [quicsortSplit2]

@[simp]
theorem quicsortSplit2_fst {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (γ u h : ℝ)
    (X₂ V₂ W H K : EuclideanSpace ℝ (Fin d)) :
    (quicsortSplit2 f γ u h X₂ V₂ W H K).1 = quicsortSplit2X f γ u h X₂ V₂ W K := by
  rw [quicsortSplit2_def]

@[simp]
theorem quicsortSplit2_snd {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (γ u h : ℝ)
    (X₂ V₂ W H K : EuclideanSpace ℝ (Fin d)) :
    (quicsortSplit2 f γ u h X₂ V₂ W H K).2 = quicsortSplit2V f γ u h X₂ V₂ W H K := by
  rw [quicsortSplit2_def]

/-- Position correction `X̄_n` in `eq:approximation_contraction_split`. -/
def quicsortCorrX {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (γ u h : ℝ)
    (X V W H K : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  ((1 / (2 * γ)) * (1 - phiFn γ h 0 (1 / 3 : ℝ) -
      phiFn γ h 0 (1 / 3 + lambdaMinus) + phiFn γ h 0 lambdaPlus) * u * h) •
    gradient f (quicsortSplitX1 γ u h X V W H K)

theorem quicsortCorrX_def {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (γ u h : ℝ)
    (X V W H K : EuclideanSpace ℝ (Fin d)) :
    quicsortCorrX f γ u h X V W H K =
      ((1 / (2 * γ)) * (1 - phiFn γ h 0 (1 / 3 : ℝ) -
          phiFn γ h 0 (1 / 3 + lambdaMinus) + phiFn γ h 0 lambdaPlus) * u * h) •
        gradient f (quicsortSplitX1 γ u h X V W H K) := by
  rw [quicsortCorrX]

/-- Momentum correction `V̄_n` in `eq:approximation_contraction_split`. -/
def quicsortCorrV {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (γ u h : ℝ)
    (X V W H K : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  ((1 / 2 : ℝ) * (phiFn γ h 0 (1 / 3 + lambdaMinus) - phiFn γ h 0 lambdaPlus) * u * h) •
    gradient f (quicsortSplitX1 γ u h X V W H K)

theorem quicsortCorrV_def {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (γ u h : ℝ)
    (X V W H K : EuclideanSpace ℝ (Fin d)) :
    quicsortCorrV f γ u h X V W H K =
      ((1 / 2 : ℝ) * (phiFn γ h 0 (1 / 3 + lambdaMinus) - phiFn γ h 0 lambdaPlus) * u * h) •
        gradient f (quicsortSplitX1 γ u h X V W H K) := by
  rw [quicsortCorrV]

/-- Correction pair `(X̄_n, V̄_n)` in `eq:approximation_contraction_split` and
`thm:correction_mapping`. -/
def quicsortCorrection {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (γ u h : ℝ)
    (X V W H K : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) :=
  (quicsortCorrX f γ u h X V W H K, quicsortCorrV f γ u h X V W H K)

theorem quicsortCorrection_def {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (γ u h : ℝ)
    (X V W H K : EuclideanSpace ℝ (Fin d)) :
    quicsortCorrection f γ u h X V W H K =
      (quicsortCorrX f γ u h X V W H K, quicsortCorrV f γ u h X V W H K) := by
  rw [quicsortCorrection]

@[simp]
theorem quicsortCorrection_fst {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (γ u h : ℝ)
    (X V W H K : EuclideanSpace ℝ (Fin d)) :
    (quicsortCorrection f γ u h X V W H K).1 = quicsortCorrX f γ u h X V W H K := by
  rw [quicsortCorrection_def]

@[simp]
theorem quicsortCorrection_snd {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (γ u h : ℝ)
    (X V W H K : EuclideanSpace ℝ (Fin d)) :
    (quicsortCorrection f γ u h X V W H K).2 = quicsortCorrV f γ u h X V W H K := by
  rw [quicsortCorrection_def]

/-- Symmetric `φ₁` semigroup identity: `φ₁(λ₋) + φ₀(λ₋) φ₁(λ₊) = φ₁(1)`. -/
theorem phiFn_one_lambda_identity_symm (γ h : ℝ) :
    phiFn γ h 1 lambdaMinus + phiFn γ h 0 lambdaMinus * phiFn γ h 1 lambdaPlus =
      phiFn γ h 1 1 := by
  simp only [phiFn_zero, phiFn_one]
  by_cases hγ : γ = 0
  · subst hγ; simp
  have hexp : Real.exp (-lambdaMinus * γ * h) * Real.exp (-lambdaPlus * γ * h) =
      Real.exp (-1 * γ * h) := by
    rw [← Real.exp_add]
    congr 1
    linear_combination -γ * h * lambdaPlus_add_lambdaMinus
  have hid : (1 - Real.exp (-lambdaMinus * γ * h)) / γ +
      Real.exp (-lambdaMinus * γ * h) * ((1 - Real.exp (-lambdaPlus * γ * h)) / γ) =
      (1 - Real.exp (-lambdaMinus * γ * h) * Real.exp (-lambdaPlus * γ * h)) / γ := by
    field_simp
    ring
  rw [hid, hexp]

/-- Second-order semigroup identity: `φ₂(λ₊) + φ₁(λ₋) φ₁(λ₊) + φ₂(λ₋) = φ₂(1)`. -/
theorem phiFn_two_lambda_identity (γ h : ℝ) :
    phiFn γ h 2 lambdaPlus + phiFn γ h 1 lambdaMinus * phiFn γ h 1 lambdaPlus +
      phiFn γ h 2 lambdaMinus = phiFn γ h 2 1 := by
  simp only [phiFn_one, phiFn_two]
  by_cases hγ : γ = 0
  · subst hγ; simp
  have hexp : Real.exp (-lambdaMinus * γ * h) * Real.exp (-lambdaPlus * γ * h) =
      Real.exp (-1 * γ * h) := by
    rw [← Real.exp_add]
    congr 1
    linear_combination -γ * h * lambdaPlus_add_lambdaMinus
  have hlam : lambdaPlus * γ * h + lambdaMinus * γ * h = 1 * γ * h := by
    linear_combination γ * h * lambdaPlus_add_lambdaMinus
  have hid : (Real.exp (-lambdaPlus * γ * h) + lambdaPlus * γ * h - 1) / γ ^ 2 +
      ((1 - Real.exp (-lambdaMinus * γ * h)) / γ) * ((1 - Real.exp (-lambdaPlus * γ * h)) / γ) +
      (Real.exp (-lambdaMinus * γ * h) + lambdaMinus * γ * h - 1) / γ ^ 2 =
      (Real.exp (-lambdaMinus * γ * h) * Real.exp (-lambdaPlus * γ * h) +
        (lambdaPlus * γ * h + lambdaMinus * γ * h) - 1) / γ ^ 2 := by
    field_simp
    ring
  rw [hid, hexp, hlam]

/-- Exact algebraic contraction decomposition `eq:approximation_contraction_split`
(with `/ h` on `C_n` and `- σ(H_n - 6 K_n)` in `Ṽ_{n+1}`). -/
theorem quicsortNext_eq_split_add_correction {d : ℕ}
    (f : EuclideanSpace ℝ (Fin d) → ℝ) {γ : ℝ} (hγ : γ ≠ 0) (u h : ℝ)
    (X V W H K : EuclideanSpace ℝ (Fin d)) :
    let mid := quicsortSplit1 f γ u h X V W H K
    quicsortNext f γ u h X V W H K =
      quicsortSplit2 f γ u h mid.1 mid.2 W H K + quicsortCorrection f γ u h X V W H K := by
  dsimp only
  ext1
  · simp only [Prod.fst_add, quicsortNext_fst, quicsortSplit1_fst, quicsortSplit1_snd,
      quicsortSplit2_fst, quicsortCorrection_fst]
    rw [quicsortXNext_def, quicsortSplit2X_def, quicsortSplitV2_def, quicsortCorrX_def,
      quicsortSplitX2_eq, quicsortSplitX1_eq, quicsortSplitV1_eq]
    set g1 := gradient f (quicsortX1 γ u h X V W H K)
    set g2 := gradient f (quicsortX2 f γ u h X V W H K)
    rw [quicsortX2_def]
    have hV1 : phiFn γ h 1 lambdaPlus + phiFn γ h 0 lambdaPlus * phiFn γ h 1 lambdaMinus =
        phiFn γ h 1 1 := phiFn_one_lambda_identity γ h
    have hC : phiFn γ h 2 lambdaPlus / h +
        phiFn γ h 1 lambdaMinus * (phiFn γ h 1 lambdaPlus / h) +
        phiFn γ h 2 lambdaMinus / h = phiFn γ h 2 1 / h := by
      have hid := phiFn_two_lambda_identity γ h
      calc phiFn γ h 2 lambdaPlus / h +
              phiFn γ h 1 lambdaMinus * (phiFn γ h 1 lambdaPlus / h) +
              phiFn γ h 2 lambdaMinus / h
          = (phiFn γ h 2 lambdaPlus + phiFn γ h 1 lambdaMinus * phiFn γ h 1 lambdaPlus +
              phiFn γ h 2 lambdaMinus) / h := by ring
        _ = phiFn γ h 2 1 / h := by rw [hid]
    have hG1 : (1 / 2 : ℝ) * phiFn γ h 1 lambdaPlus * u * h =
        phiFn γ h 1 (1 / 3 : ℝ) * u * h +
          phiFn γ h 1 lambdaMinus * ((1 / 2 : ℝ) * phiFn γ h 0 (1 / 3 : ℝ) * u * h) -
          (1 / (2 * γ)) * (1 - phiFn γ h 0 (1 / 3 : ℝ) -
            phiFn γ h 0 (1 / 3 + lambdaMinus) + phiFn γ h 0 lambdaPlus) * u * h := by
      simp only [phiFn_zero, phiFn_one]
      have hexp1 : Real.exp (-(1 / 3 + lambdaMinus) * γ * h) =
          Real.exp (-(1 / 3 : ℝ) * γ * h) * Real.exp (-lambdaMinus * γ * h) := by
        rw [← Real.exp_add]
        congr 1
        ring
      rw [hexp1]
      field_simp
      ring
    calc X - ((1 / 2 : ℝ) * phiFn γ h 1 lambdaPlus * u * h) • g1 -
          ((1 / 2 : ℝ) * phiFn γ h 1 lambdaMinus * u * h) • g2 +
          phiFn γ h 1 1 • quicsortV1 γ u V H K + (phiFn γ h 2 1 / h) • quicsortC γ u W K
        = X - ((1 / 2 : ℝ) * phiFn γ h 1 lambdaPlus * u * h) • g1 -
          ((1 / 2 : ℝ) * phiFn γ h 1 lambdaMinus * u * h) • g2 +
          (phiFn γ h 1 lambdaPlus + phiFn γ h 0 lambdaPlus * phiFn γ h 1 lambdaMinus) •
            quicsortV1 γ u V H K +
          (phiFn γ h 2 lambdaPlus / h +
            phiFn γ h 1 lambdaMinus * (phiFn γ h 1 lambdaPlus / h) +
            phiFn γ h 2 lambdaMinus / h) • quicsortC γ u W K := by rw [hV1, hC]
      _ = _ := by
          rw [hG1]
          module
  · simp only [Prod.snd_add, quicsortNext_snd, quicsortSplit1_fst, quicsortSplit1_snd,
      quicsortSplit2_snd, quicsortCorrection_snd]
    rw [quicsortVNext_def, quicsortV2_def, quicsortSplit2V_def, quicsortSplitV2_def,
      quicsortCorrV_def, quicsortSplitX2_eq, quicsortSplitX1_eq, quicsortSplitV1_eq]
    have hV1 : phiFn γ h 0 lambdaMinus * phiFn γ h 0 lambdaPlus = phiFn γ h 0 1 := by
      rw [mul_comm]; exact phiFn_zero_lambda_mul γ h
    have hC : phiFn γ h 0 lambdaMinus * (phiFn γ h 1 lambdaPlus / h) +
        phiFn γ h 1 lambdaMinus / h = phiFn γ h 1 1 / h := by
      have hid := phiFn_one_lambda_identity_symm γ h
      calc phiFn γ h 0 lambdaMinus * (phiFn γ h 1 lambdaPlus / h) +
              phiFn γ h 1 lambdaMinus / h
          = (phiFn γ h 1 lambdaMinus + phiFn γ h 0 lambdaMinus * phiFn γ h 1 lambdaPlus) / h := by
              ring
        _ = phiFn γ h 1 1 / h := by rw [hid]
    have hG1 : (1 / 2 : ℝ) * phiFn γ h 0 lambdaPlus * u * h =
        phiFn γ h 0 lambdaMinus * ((1 / 2 : ℝ) * phiFn γ h 0 (1 / 3 : ℝ) * u * h) -
          (1 / 2 : ℝ) * (phiFn γ h 0 (1 / 3 + lambdaMinus) - phiFn γ h 0 lambdaPlus) * u * h := by
      simp only [phiFn_zero]
      have hexp1 : Real.exp (-(1 / 3 + lambdaMinus) * γ * h) =
          Real.exp (-lambdaMinus * γ * h) * Real.exp (-(1 / 3 : ℝ) * γ * h) := by
        rw [← Real.exp_add]
        congr 1
        ring
      rw [hexp1]
      ring
    calc phiFn γ h 0 1 • quicsortV1 γ u V H K -
          ((1 / 2 : ℝ) * phiFn γ h 0 lambdaPlus * u * h) •
            gradient f (quicsortX1 γ u h X V W H K) -
          ((1 / 2 : ℝ) * phiFn γ h 0 lambdaMinus * u * h) •
            gradient f (quicsortX2 f γ u h X V W H K) +
          (phiFn γ h 1 1 / h) • quicsortC γ u W K - uldSigma γ u • (H - (6 : ℝ) • K)
        = (phiFn γ h 0 lambdaMinus * phiFn γ h 0 lambdaPlus) • quicsortV1 γ u V H K -
          ((1 / 2 : ℝ) * phiFn γ h 0 lambdaPlus * u * h) •
            gradient f (quicsortX1 γ u h X V W H K) -
          ((1 / 2 : ℝ) * phiFn γ h 0 lambdaMinus * u * h) •
            gradient f (quicsortX2 f γ u h X V W H K) +
          (phiFn γ h 0 lambdaMinus * (phiFn γ h 1 lambdaPlus / h) +
            phiFn γ h 1 lambdaMinus / h) • quicsortC γ u W K -
          uldSigma γ u • (H - (6 : ℝ) • K) := by rw [hV1, hC]
      _ = _ := by
          rw [hG1]
          module

/-- `AEStronglyMeasurable` preservation for `quicsortSplit1` under `(A.2)`. -/
theorem aestronglyMeasurable_quicsortSplit1 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d : ℕ} {M₁ : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ} (ha2 : HasPotentialA2 M₁ f)
    (γ u h : ℝ) {X V W H K : Ω → EuclideanSpace ℝ (Fin d)}
    (hX : AEStronglyMeasurable X P) (hV : AEStronglyMeasurable V P)
    (hW : AEStronglyMeasurable W P) (hH : AEStronglyMeasurable H P)
    (hK : AEStronglyMeasurable K P) :
    AEStronglyMeasurable (fun ω ↦ quicsortSplit1 f γ u h (X ω) (V ω) (W ω) (H ω) (K ω)) P := by
  have hx2 := aestronglyMeasurable_quicsortX2 ha2 γ u h hX hV hW hH hK
  have hx1 := aestronglyMeasurable_quicsortX1 γ u h hX hV hW hH hK
  have hg1 := (continuous_gradient_of_a2 ha2).comp_aestronglyMeasurable hx1
  have hv1 : AEStronglyMeasurable (fun ω ↦ quicsortSplitV1 γ u (V ω) (H ω) (K ω)) P := by
    simp_rw [quicsortSplitV1_def]
    exact hV.add ((hH.add (hK.const_smul (6 : ℝ))).const_smul (uldSigma γ u))
  have hc : AEStronglyMeasurable (fun ω ↦ quicsortC γ u (W ω) (K ω)) P := by
    simp_rw [quicsortC_def]
    exact (hW.sub (hK.const_smul (12 : ℝ))).const_smul (uldSigma γ u)
  have hv2 :
      AEStronglyMeasurable (fun ω ↦ quicsortSplitV2 f γ u h (X ω) (V ω) (W ω) (H ω) (K ω)) P := by
    simp_rw [quicsortSplitV2_def, quicsortSplitX1_eq]
    exact ((hv1.const_smul (phiFn γ h 0 lambdaPlus)).sub
      (hg1.const_smul ((1 / 2 : ℝ) * phiFn γ h 0 (1 / 3 : ℝ) * u * h))).add
      (hc.const_smul (phiFn γ h 1 lambdaPlus / h))
  simp_rw [quicsortSplit1_def, quicsortSplitX2_eq]
  exact hx2.prodMk hv2

/-- `AEStronglyMeasurable` preservation for `quicsortSplit2` under `(A.2)`. -/
theorem aestronglyMeasurable_quicsortSplit2 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d : ℕ} {M₁ : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ} (ha2 : HasPotentialA2 M₁ f)
    (γ u h : ℝ) {X₂ V₂ W H K : Ω → EuclideanSpace ℝ (Fin d)}
    (hX₂ : AEStronglyMeasurable X₂ P) (hV₂ : AEStronglyMeasurable V₂ P)
    (hW : AEStronglyMeasurable W P) (hH : AEStronglyMeasurable H P)
    (hK : AEStronglyMeasurable K P) :
    AEStronglyMeasurable (fun ω ↦ quicsortSplit2 f γ u h (X₂ ω) (V₂ ω) (W ω) (H ω) (K ω)) P := by
  have hg2 := (continuous_gradient_of_a2 ha2).comp_aestronglyMeasurable hX₂
  have hc : AEStronglyMeasurable (fun ω ↦ quicsortC γ u (W ω) (K ω)) P := by
    simp_rw [quicsortC_def]
    exact (hW.sub (hK.const_smul (12 : ℝ))).const_smul (uldSigma γ u)
  have hx :
      AEStronglyMeasurable (fun ω ↦ quicsortSplit2X f γ u h (X₂ ω) (V₂ ω) (W ω) (K ω)) P := by
    simp_rw [quicsortSplit2X_def]
    exact ((hX₂.sub (hg2.const_smul ((1 / 2 : ℝ) * phiFn γ h 1 lambdaMinus * u * h))).add
      (hV₂.const_smul (phiFn γ h 1 lambdaMinus))).add
      (hc.const_smul (phiFn γ h 2 lambdaMinus / h))
  have hv :
      AEStronglyMeasurable (fun ω ↦ quicsortSplit2V f γ u h (X₂ ω) (V₂ ω) (W ω) (H ω) (K ω)) P := by
    simp_rw [quicsortSplit2V_def]
    exact (((hV₂.const_smul (phiFn γ h 0 lambdaMinus)).sub
      (hg2.const_smul ((1 / 2 : ℝ) * phiFn γ h 0 lambdaMinus * u * h))).add
      (hc.const_smul (phiFn γ h 1 lambdaMinus / h))).sub
      ((hH.sub (hK.const_smul (6 : ℝ))).const_smul (uldSigma γ u))
  simp_rw [quicsortSplit2_def]
  exact hx.prodMk hv

/-- `AEStronglyMeasurable` preservation for `quicsortCorrection` under `(A.2)`. -/
theorem aestronglyMeasurable_quicsortCorrection {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d : ℕ} {M₁ : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ} (ha2 : HasPotentialA2 M₁ f)
    (γ u h : ℝ) {X V W H K : Ω → EuclideanSpace ℝ (Fin d)}
    (hX : AEStronglyMeasurable X P) (hV : AEStronglyMeasurable V P)
    (hW : AEStronglyMeasurable W P) (hH : AEStronglyMeasurable H P)
    (hK : AEStronglyMeasurable K P) :
    AEStronglyMeasurable (fun ω ↦ quicsortCorrection f γ u h (X ω) (V ω) (W ω) (H ω) (K ω)) P := by
  have hx1 := aestronglyMeasurable_quicsortX1 γ u h hX hV hW hH hK
  have hg1 := (continuous_gradient_of_a2 ha2).comp_aestronglyMeasurable hx1
  simp_rw [quicsortCorrection_def, quicsortCorrX_def, quicsortCorrV_def, quicsortSplitX1_eq]
  exact (hg1.const_smul ((1 / (2 * γ)) * (1 - phiFn γ h 0 (1 / 3 : ℝ) -
      phiFn γ h 0 (1 / 3 + lambdaMinus) + phiFn γ h 0 lambdaPlus) * u * h)).prodMk
    (hg1.const_smul ((1 / 2 : ℝ) * (phiFn γ h 0 (1 / 3 + lambdaMinus) -
      phiFn γ h 0 lambdaPlus) * u * h))

end ContractionSplitting

/-! ### Linear Growth Bound (`thm:QUICSORT_linear_growth_bound`) -/

section LinearGrowthBound

/-- Constant `C_q = 1 + γ + 3 u M₁ + 2 u² M₁²` in `thm:QUICSORT_linear_growth_bound`. -/
def quicsortGrowthConst (γ u M₁ : ℝ) : ℝ :=
  1 + γ + 3 * u * M₁ + 2 * u ^ 2 * M₁ ^ 2

theorem quicsortGrowthConst_def (γ u M₁ : ℝ) :
    quicsortGrowthConst γ u M₁ = 1 + γ + 3 * u * M₁ + 2 * u ^ 2 * M₁ ^ 2 := by
  rw [quicsortGrowthConst]

theorem quicsortGrowthConst_pos {γ u M₁ : ℝ} (hγ : 0 < γ) (hu : 0 ≤ u) (hM : 0 ≤ M₁) :
    0 < quicsortGrowthConst γ u M₁ := by
  rw [quicsortGrowthConst_def]
  have h1 : 0 ≤ 3 * u * M₁ := by positivity
  have h2 : 0 ≤ 2 * u ^ 2 * M₁ ^ 2 := by positivity
  linarith

private lemma phiFn_zero_bounds {γ h x : ℝ} (hγ : 0 < γ) (hh0 : 0 ≤ h) (hx : 0 ≤ x) :
    0 ≤ phiFn γ h 0 x ∧ phiFn γ h 0 x ≤ 1 := by
  have hnn := phiFn_nonneg hγ hh0 hx 0
  refine ⟨hnn, ?_⟩
  have hle := abs_phiFn_zero_le hγ hh0 hx
  rwa [abs_of_nonneg hnn] at hle

private lemma phiFn_one_bounds {γ h x : ℝ} (hγ : 0 < γ) (hh0 : 0 ≤ h) (hx : 0 ≤ x) :
    0 ≤ phiFn γ h 1 x ∧ phiFn γ h 1 x ≤ x * h := by
  have hnn := phiFn_nonneg hγ hh0 hx 1
  refine ⟨hnn, ?_⟩
  have hle := abs_phiFn_one_le hγ hh0 hx
  rwa [abs_of_nonneg hnn] at hle

private lemma quicsort_dx_coeff_le {γ u M₁ h : ℝ} (hγ : 0 < γ) (hu : 0 ≤ u) (hM : 0 ≤ M₁)
    (hh0 : 0 < h) (hh1 : h ≤ 1) :
    phiFn γ h 1 1 +
      ((1 / 2 : ℝ) * phiFn γ h 1 lambdaPlus * u * h) * (M₁ * (1 + phiFn γ h 1 lambdaMinus)) +
      ((1 / 2 : ℝ) * phiFn γ h 1 lambdaMinus * u * h) *
        (M₁ * (1 + phiFn γ h 1 (1 / 3 : ℝ) * u * h * M₁ +
          (phiFn γ h 1 lambdaPlus +
            phiFn γ h 1 (1 / 3 : ℝ) * u * h * M₁ * phiFn γ h 1 lambdaMinus))) ≤
      (1 + u * M₁ + u ^ 2 * M₁ ^ 2) * h := by
  have ⟨h1_0, h1_1⟩ := phiFn_one_bounds hγ hh0.le zero_le_one
  have ⟨hp_0, hp_1⟩ := phiFn_one_bounds hγ hh0.le lambdaPlus_pos.le
  have ⟨hm_0, hm_1⟩ := phiFn_one_bounds hγ hh0.le lambdaMinus_pos.le
  have ⟨h3_0, h3_1⟩ := phiFn_one_bounds hγ hh0.le (by norm_num : (0 : ℝ) ≤ 1 / 3)
  have hp_le_h : phiFn γ h 1 lambdaPlus ≤ h :=
    hp_1.trans (by nlinarith [lambdaPlus_lt_one])
  have hm_le_h : phiFn γ h 1 lambdaMinus ≤ h :=
    hm_1.trans (by nlinarith [lambdaMinus_lt_one])
  have h3_le_h : phiFn γ h 1 (1 / 3 : ℝ) ≤ h := h3_1.trans (by nlinarith)
  have hp_sum : phiFn γ h 1 lambdaPlus + phiFn γ h 1 lambdaMinus ≤ h := by
    have := lambdaPlus_add_lambdaMinus
    nlinarith
  have hh2 : h ^ 2 ≤ h := by nlinarith
  have hh3 : h ^ 3 ≤ h := by nlinarith
  have hh4 : h ^ 4 ≤ h := by nlinarith
  have hh5 : h ^ 5 ≤ h := by nlinarith
  have ht_b : phiFn γ h 1 lambdaPlus * phiFn γ h 1 lambdaMinus ≤ (1 / 6 : ℝ) * h ^ 2 := by
    calc phiFn γ h 1 lambdaPlus * phiFn γ h 1 lambdaMinus
        ≤ (lambdaPlus * h) * (lambdaMinus * h) :=
          mul_le_mul hp_1 hm_1 hm_0 (mul_nonneg lambdaPlus_pos.le hh0.le)
      _ = (lambdaPlus * lambdaMinus) * h ^ 2 := by ring
      _ = (1 / 6 : ℝ) * h ^ 2 := by rw [lambdaPlus_mul_lambdaMinus]
  have ht_c : phiFn γ h 1 lambdaMinus * phiFn γ h 1 (1 / 3 : ℝ) ≤ (1 / 3 : ℝ) * h ^ 2 := by
    calc phiFn γ h 1 lambdaMinus * phiFn γ h 1 (1 / 3 : ℝ)
        ≤ h * ((1 / 3 : ℝ) * h) := mul_le_mul hm_le_h h3_1 h3_0 hh0.le
      _ = (1 / 3 : ℝ) * h ^ 2 := by ring
  have ht_d : phiFn γ h 1 lambdaMinus * (phiFn γ h 1 (1 / 3 : ℝ) * phiFn γ h 1 lambdaMinus) ≤
      (1 / 3 : ℝ) * h ^ 3 := by
    calc phiFn γ h 1 lambdaMinus * (phiFn γ h 1 (1 / 3 : ℝ) * phiFn γ h 1 lambdaMinus)
        ≤ h * (phiFn γ h 1 lambdaMinus * phiFn γ h 1 (1 / 3 : ℝ)) := by
          rw [mul_comm (phiFn γ h 1 (1 / 3 : ℝ))]
          exact mul_le_mul_of_nonneg_left hm_le_h (mul_nonneg hm_0 h3_0) |> fun _ ↦
            mul_le_mul hm_le_h le_rfl (mul_nonneg hm_0 h3_0) hh0.le
      _ ≤ h * ((1 / 3 : ℝ) * h ^ 2) := mul_le_mul_of_nonneg_left ht_c hh0.le
      _ = (1 / 3 : ℝ) * h ^ 3 := by ring
  have h_eq :
      phiFn γ h 1 1 +
        ((1 / 2 : ℝ) * phiFn γ h 1 lambdaPlus * u * h) * (M₁ * (1 + phiFn γ h 1 lambdaMinus)) +
        ((1 / 2 : ℝ) * phiFn γ h 1 lambdaMinus * u * h) *
          (M₁ * (1 + phiFn γ h 1 (1 / 3 : ℝ) * u * h * M₁ +
            (phiFn γ h 1 lambdaPlus +
              phiFn γ h 1 (1 / 3 : ℝ) * u * h * M₁ * phiFn γ h 1 lambdaMinus))) =
      phiFn γ h 1 1 +
        (1 / 2 : ℝ) * (phiFn γ h 1 lambdaPlus + phiFn γ h 1 lambdaMinus) * (u * M₁ * h) +
        (phiFn γ h 1 lambdaPlus * phiFn γ h 1 lambdaMinus) * (u * M₁ * h) +
        (1 / 2 : ℝ) * (phiFn γ h 1 lambdaMinus * phiFn γ h 1 (1 / 3 : ℝ)) *
          (u ^ 2 * M₁ ^ 2 * h ^ 2) +
        (1 / 2 : ℝ) * (phiFn γ h 1 lambdaMinus *
          (phiFn γ h 1 (1 / 3 : ℝ) * phiFn γ h 1 lambdaMinus)) * (u ^ 2 * M₁ ^ 2 * h ^ 2) := by
    ring
  rw [h_eq]
  have huM : 0 ≤ u * M₁ * h := by positivity
  have huM2 : 0 ≤ u ^ 2 * M₁ ^ 2 * h ^ 2 := by positivity
  have h1_le_h : phiFn γ h 1 1 ≤ h := by linarith
  have hsum :
      phiFn γ h 1 1 +
        (1 / 2 : ℝ) * (phiFn γ h 1 lambdaPlus + phiFn γ h 1 lambdaMinus) * (u * M₁ * h) +
        (phiFn γ h 1 lambdaPlus * phiFn γ h 1 lambdaMinus) * (u * M₁ * h) +
        (1 / 2 : ℝ) * (phiFn γ h 1 lambdaMinus * phiFn γ h 1 (1 / 3 : ℝ)) *
          (u ^ 2 * M₁ ^ 2 * h ^ 2) +
        (1 / 2 : ℝ) * (phiFn γ h 1 lambdaMinus *
          (phiFn γ h 1 (1 / 3 : ℝ) * phiFn γ h 1 lambdaMinus)) * (u ^ 2 * M₁ ^ 2 * h ^ 2) ≤
      h + (1 / 2 : ℝ) * h * (u * M₁ * h) + (1 / 6 : ℝ) * h ^ 2 * (u * M₁ * h) +
        (1 / 2 : ℝ) * ((1 / 3 : ℝ) * h ^ 2) * (u ^ 2 * M₁ ^ 2 * h ^ 2) +
        (1 / 2 : ℝ) * ((1 / 3 : ℝ) * h ^ 3) * (u ^ 2 * M₁ ^ 2 * h ^ 2) := by
    gcongr
  refine hsum.trans ?_
  have hb1 : u * M₁ * h ^ 2 ≤ u * M₁ * h := mul_le_mul_of_nonneg_left hh2 (mul_nonneg hu hM)
  have hb2 : u * M₁ * h ^ 3 ≤ u * M₁ * h := mul_le_mul_of_nonneg_left hh3 (mul_nonneg hu hM)
  have hb3 : u ^ 2 * M₁ ^ 2 * h ^ 4 ≤ u ^ 2 * M₁ ^ 2 * h :=
    mul_le_mul_of_nonneg_left hh4 (by positivity)
  have hb4 : u ^ 2 * M₁ ^ 2 * h ^ 5 ≤ u ^ 2 * M₁ ^ 2 * h :=
    mul_le_mul_of_nonneg_left hh5 (by positivity)
  calc h + (1 / 2 : ℝ) * h * (u * M₁ * h) + (1 / 6 : ℝ) * h ^ 2 * (u * M₁ * h) +
          (1 / 2 : ℝ) * ((1 / 3 : ℝ) * h ^ 2) * (u ^ 2 * M₁ ^ 2 * h ^ 2) +
          (1 / 2 : ℝ) * ((1 / 3 : ℝ) * h ^ 3) * (u ^ 2 * M₁ ^ 2 * h ^ 2)
      = h + (1 / 2 : ℝ) * (u * M₁ * h ^ 2) + (1 / 6 : ℝ) * (u * M₁ * h ^ 3) +
          (1 / 6 : ℝ) * (u ^ 2 * M₁ ^ 2 * h ^ 4) + (1 / 6 : ℝ) * (u ^ 2 * M₁ ^ 2 * h ^ 5) := by
        ring
    _ ≤ h + (1 / 2 : ℝ) * (u * M₁ * h) + (1 / 6 : ℝ) * (u * M₁ * h) +
          (1 / 6 : ℝ) * (u ^ 2 * M₁ ^ 2 * h) + (1 / 6 : ℝ) * (u ^ 2 * M₁ ^ 2 * h) := by
        gcongr
    _ ≤ (1 + u * M₁ + u ^ 2 * M₁ ^ 2) * h := by
        have hpos1 : 0 ≤ u * M₁ * h := by positivity
        have hpos2 : 0 ≤ u ^ 2 * M₁ ^ 2 * h := by positivity
        linarith [show (1 + u * M₁ + u ^ 2 * M₁ ^ 2) * h =
          h + u * M₁ * h + u ^ 2 * M₁ ^ 2 * h by ring]

private lemma quicsort_dv_coeff_le {γ u M₁ h : ℝ} (hγ : 0 < γ) (hu : 0 ≤ u) (hM : 0 ≤ M₁)
    (hh0 : 0 < h) (hh1 : h ≤ 1) :
    |phiFn γ h 0 1 - 1| +
      ((1 / 2 : ℝ) * phiFn γ h 0 lambdaPlus * u * h) * (M₁ * (1 + phiFn γ h 1 lambdaMinus)) +
      ((1 / 2 : ℝ) * phiFn γ h 0 lambdaMinus * u * h) *
        (M₁ * (1 + phiFn γ h 1 (1 / 3 : ℝ) * u * h * M₁ +
          (phiFn γ h 1 lambdaPlus +
            phiFn γ h 1 (1 / 3 : ℝ) * u * h * M₁ * phiFn γ h 1 lambdaMinus))) ≤
      (γ + 2 * u * M₁ + u ^ 2 * M₁ ^ 2) * h := by
  have ⟨h0p_0, h0p_1⟩ := phiFn_zero_bounds hγ hh0.le lambdaPlus_pos.le
  have ⟨h0m_0, h0m_1⟩ := phiFn_zero_bounds hγ hh0.le lambdaMinus_pos.le
  have ⟨hp_0, hp_1⟩ := phiFn_one_bounds hγ hh0.le lambdaPlus_pos.le
  have ⟨hm_0, hm_1⟩ := phiFn_one_bounds hγ hh0.le lambdaMinus_pos.le
  have ⟨h3_0, h3_1⟩ := phiFn_one_bounds hγ hh0.le (by norm_num : (0 : ℝ) ≤ 1 / 3)
  have hφ0_sub : |phiFn γ h 0 1 - 1| ≤ γ * h := by
    simpa only [one_mul] using abs_phiFn_zero_sub_one_le hγ hh0.le zero_le_one
  have hp_le_one : phiFn γ h 1 lambdaPlus ≤ 1 :=
    hp_1.trans (by nlinarith [lambdaPlus_lt_one])
  have hm_le_one : phiFn γ h 1 lambdaMinus ≤ 1 :=
    hm_1.trans (by nlinarith [lambdaMinus_lt_one])
  have h3_le_one : phiFn γ h 1 (1 / 3 : ℝ) * h ≤ 1 := by
    have : phiFn γ h 1 (1 / 3 : ℝ) ≤ h := h3_1.trans (by nlinarith)
    nlinarith
  have hp_bd : 1 + phiFn γ h 1 lambdaMinus ≤ 2 := by linarith
  have ht1 : phiFn γ h 1 (1 / 3 : ℝ) * u * h * M₁ ≤ u * M₁ := by
    calc phiFn γ h 1 (1 / 3 : ℝ) * u * h * M₁
        = (phiFn γ h 1 (1 / 3 : ℝ) * h) * (u * M₁) := by ring
      _ ≤ 1 * (u * M₁) := mul_le_mul_of_nonneg_right h3_le_one (mul_nonneg hu hM)
      _ = u * M₁ := one_mul _
  have ht2 : phiFn γ h 1 (1 / 3 : ℝ) * u * h * M₁ * phiFn γ h 1 lambdaMinus ≤ u * M₁ := by
    calc phiFn γ h 1 (1 / 3 : ℝ) * u * h * M₁ * phiFn γ h 1 lambdaMinus
        ≤ (u * M₁) * 1 := mul_le_mul ht1 hm_le_one hm_0 (mul_nonneg hu hM)
      _ = u * M₁ := mul_one _
  have hm_bd : 1 + phiFn γ h 1 (1 / 3 : ℝ) * u * h * M₁ +
      (phiFn γ h 1 lambdaPlus +
        phiFn γ h 1 (1 / 3 : ℝ) * u * h * M₁ * phiFn γ h 1 lambdaMinus) ≤
      2 + 2 * (u * M₁) := by linarith
  have h2 :
      ((1 / 2 : ℝ) * phiFn γ h 0 lambdaPlus * u * h) * (M₁ * (1 + phiFn γ h 1 lambdaMinus)) ≤
        (1 / 2 : ℝ) * 1 * u * h * (M₁ * 2) := by
    gcongr
  have h3 :
      ((1 / 2 : ℝ) * phiFn γ h 0 lambdaMinus * u * h) *
        (M₁ * (1 + phiFn γ h 1 (1 / 3 : ℝ) * u * h * M₁ +
          (phiFn γ h 1 lambdaPlus +
            phiFn γ h 1 (1 / 3 : ℝ) * u * h * M₁ * phiFn γ h 1 lambdaMinus))) ≤
        (1 / 2 : ℝ) * 1 * u * h * (M₁ * (2 + 2 * (u * M₁))) := by
    gcongr
  linarith

private lemma quicsort_diff_aux {d : ℕ} {M₁ : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (ha2 : HasPotentialA2 M₁ f) {γ u h : ℝ} (hγ : 0 < γ) (hu : 0 ≤ u) (hh0 : 0 < h) (hh1 : h ≤ 1)
    (X V Y U W H K : EuclideanSpace ℝ (Fin d)) :
    ‖(quicsortXNext f γ u h X V W H K - X) - (quicsortXNext f γ u h Y U W H K - Y)‖ ≤
        (1 + u * M₁ + u ^ 2 * M₁ ^ 2) * max ‖X - Y‖ ‖V - U‖ * h ∧
      ‖(quicsortVNext f γ u h X V W H K - V) - (quicsortVNext f γ u h Y U W H K - U)‖ ≤
        (γ + 2 * u * M₁ + u ^ 2 * M₁ ^ 2) * max ‖X - Y‖ ‖V - U‖ * h := by
  have ⟨h0p_0, _⟩ := phiFn_zero_bounds hγ hh0.le lambdaPlus_pos.le
  have ⟨h0m_0, _⟩ := phiFn_zero_bounds hγ hh0.le lambdaMinus_pos.le
  have ⟨h1_0, _⟩ := phiFn_one_bounds hγ hh0.le zero_le_one
  have ⟨hp_0, _⟩ := phiFn_one_bounds hγ hh0.le lambdaPlus_pos.le
  have ⟨hm_0, _⟩ := phiFn_one_bounds hγ hh0.le lambdaMinus_pos.le
  have ⟨h3_0, _⟩ := phiFn_one_bounds hγ hh0.le (by norm_num : (0 : ℝ) ≤ 1 / 3)
  have hM0 : 0 ≤ M₁ := ha2.nonneg
  have hx1_sub : quicsortX1 γ u h X V W H K - quicsortX1 γ u h Y U W H K =
      (X - Y) + phiFn γ h 1 lambdaMinus • (V - U) := by
    simp only [quicsortX1_def, quicsortV1_def, quicsortC_def]
    module
  have hg1_bd : ‖gradient f (quicsortX1 γ u h X V W H K) -
        gradient f (quicsortX1 γ u h Y U W H K)‖ ≤
      M₁ * (‖X - Y‖ + phiFn γ h 1 lambdaMinus * ‖V - U‖) := by
    refine (ha2.lipschitz _ _).trans ?_
    rw [hx1_sub]
    refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans ?_) hM0
    rw [norm_smul, Real.norm_of_nonneg hm_0]
  have hx2_sub : quicsortX2 f γ u h X V W H K - quicsortX2 f γ u h Y U W H K =
      (X - Y) + phiFn γ h 1 lambdaPlus • (V - U) -
        (phiFn γ h 1 (1 / 3 : ℝ) * u * h) •
          (gradient f (quicsortX1 γ u h X V W H K) - gradient f (quicsortX1 γ u h Y U W H K)) := by
    simp only [quicsortX2_def, quicsortV1_def, quicsortC_def]
    module
  have h3uh_nn : 0 ≤ phiFn γ h 1 (1 / 3 : ℝ) * u * h :=
    mul_nonneg (mul_nonneg h3_0 hu) hh0.le
  have hg2_bd : ‖gradient f (quicsortX2 f γ u h X V W H K) -
        gradient f (quicsortX2 f γ u h Y U W H K)‖ ≤
      M₁ * ((1 + phiFn γ h 1 (1 / 3 : ℝ) * u * h * M₁) * ‖X - Y‖ +
        (phiFn γ h 1 lambdaPlus +
          phiFn γ h 1 (1 / 3 : ℝ) * u * h * M₁ * phiFn γ h 1 lambdaMinus) * ‖V - U‖) := by
    refine (ha2.lipschitz _ _).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ hM0
    rw [hx2_sub]
    have htri := norm_sub_le ((X - Y) + phiFn γ h 1 lambdaPlus • (V - U))
      ((phiFn γ h 1 (1 / 3 : ℝ) * u * h) •
        (gradient f (quicsortX1 γ u h X V W H K) - gradient f (quicsortX1 γ u h Y U W H K)))
    have h1 := norm_add_le (X - Y) (phiFn γ h 1 lambdaPlus • (V - U))
    rw [norm_smul, Real.norm_of_nonneg hp_0] at h1
    rw [norm_smul, Real.norm_of_nonneg h3uh_nn] at htri
    calc ‖(X - Y) + phiFn γ h 1 lambdaPlus • (V - U) -
            (phiFn γ h 1 (1 / 3 : ℝ) * u * h) •
              (gradient f (quicsortX1 γ u h X V W H K) -
                gradient f (quicsortX1 γ u h Y U W H K))‖
        ≤ ‖X - Y‖ + phiFn γ h 1 lambdaPlus * ‖V - U‖ +
            (phiFn γ h 1 (1 / 3 : ℝ) * u * h) *
              ‖gradient f (quicsortX1 γ u h X V W H K) -
                gradient f (quicsortX1 γ u h Y U W H K)‖ := by linarith
      _ ≤ ‖X - Y‖ + phiFn γ h 1 lambdaPlus * ‖V - U‖ +
            (phiFn γ h 1 (1 / 3 : ℝ) * u * h) *
              (M₁ * (‖X - Y‖ + phiFn γ h 1 lambdaMinus * ‖V - U‖)) := by gcongr
      _ = _ := by ring
  set q := max ‖X - Y‖ ‖V - U‖
  have hqx : ‖X - Y‖ ≤ q := le_max_left _ _
  have hqv : ‖V - U‖ ≤ q := le_max_right _ _
  have hq0 : 0 ≤ q := le_trans (norm_nonneg _) hqx
  have hg1_q : ‖gradient f (quicsortX1 γ u h X V W H K) -
        gradient f (quicsortX1 γ u h Y U W H K)‖ ≤ M₁ * (1 + phiFn γ h 1 lambdaMinus) * q := by
    refine hg1_bd.trans ?_
    have h' : M₁ * (‖X - Y‖ + phiFn γ h 1 lambdaMinus * ‖V - U‖) ≤
        M₁ * (q + phiFn γ h 1 lambdaMinus * q) := by gcongr
    have heq : M₁ * (q + phiFn γ h 1 lambdaMinus * q) =
        M₁ * (1 + phiFn γ h 1 lambdaMinus) * q := by ring
    linarith
  have hg2_q : ‖gradient f (quicsortX2 f γ u h X V W H K) -
        gradient f (quicsortX2 f γ u h Y U W H K)‖ ≤
      M₁ * (1 + phiFn γ h 1 (1 / 3 : ℝ) * u * h * M₁ +
        (phiFn γ h 1 lambdaPlus +
          phiFn γ h 1 (1 / 3 : ℝ) * u * h * M₁ * phiFn γ h 1 lambdaMinus)) * q := by
    refine hg2_bd.trans ?_
    have h' : M₁ * ((1 + phiFn γ h 1 (1 / 3 : ℝ) * u * h * M₁) * ‖X - Y‖ +
          (phiFn γ h 1 lambdaPlus +
            phiFn γ h 1 (1 / 3 : ℝ) * u * h * M₁ * phiFn γ h 1 lambdaMinus) * ‖V - U‖) ≤
        M₁ * ((1 + phiFn γ h 1 (1 / 3 : ℝ) * u * h * M₁) * q +
          (phiFn γ h 1 lambdaPlus +
            phiFn γ h 1 (1 / 3 : ℝ) * u * h * M₁ * phiFn γ h 1 lambdaMinus) * q) := by
      gcongr
    have heq : M₁ * ((1 + phiFn γ h 1 (1 / 3 : ℝ) * u * h * M₁) * q +
          (phiFn γ h 1 lambdaPlus +
            phiFn γ h 1 (1 / 3 : ℝ) * u * h * M₁ * phiFn γ h 1 lambdaMinus) * q) =
        M₁ * (1 + phiFn γ h 1 (1 / 3 : ℝ) * u * h * M₁ +
          (phiFn γ h 1 lambdaPlus +
            phiFn γ h 1 (1 / 3 : ℝ) * u * h * M₁ * phiFn γ h 1 lambdaMinus)) * q := by
      ring
    linarith
  refine ⟨?_, ?_⟩
  · have hdx : (quicsortXNext f γ u h X V W H K - X) - (quicsortXNext f γ u h Y U W H K - Y) =
        phiFn γ h 1 1 • (V - U) -
          ((1 / 2 : ℝ) * phiFn γ h 1 lambdaPlus * u * h) •
            (gradient f (quicsortX1 γ u h X V W H K) -
              gradient f (quicsortX1 γ u h Y U W H K)) -
          ((1 / 2 : ℝ) * phiFn γ h 1 lambdaMinus * u * h) •
            (gradient f (quicsortX2 f γ u h X V W H K) -
              gradient f (quicsortX2 f γ u h Y U W H K)) := by
      simp only [quicsortXNext_def, quicsortV1_def, quicsortC_def]
      module
    have hc1 : 0 ≤ (1 / 2 : ℝ) * phiFn γ h 1 lambdaPlus * u * h := by positivity
    have hc2 : 0 ≤ (1 / 2 : ℝ) * phiFn γ h 1 lambdaMinus * u * h := by positivity
    have htri1 := norm_sub_le (phiFn γ h 1 1 • (V - U) -
        ((1 / 2 : ℝ) * phiFn γ h 1 lambdaPlus * u * h) •
          (gradient f (quicsortX1 γ u h X V W H K) - gradient f (quicsortX1 γ u h Y U W H K)))
      (((1 / 2 : ℝ) * phiFn γ h 1 lambdaMinus * u * h) •
        (gradient f (quicsortX2 f γ u h X V W H K) - gradient f (quicsortX2 f γ u h Y U W H K)))
    have htri2 := norm_sub_le (phiFn γ h 1 1 • (V - U))
      (((1 / 2 : ℝ) * phiFn γ h 1 lambdaPlus * u * h) •
        (gradient f (quicsortX1 γ u h X V W H K) - gradient f (quicsortX1 γ u h Y U W H K)))
    rw [norm_smul, Real.norm_of_nonneg h1_0, norm_smul, Real.norm_of_nonneg hc1] at htri2
    rw [norm_smul, Real.norm_of_nonneg hc2] at htri1
    have hnorm : ‖(quicsortXNext f γ u h X V W H K - X) -
          (quicsortXNext f γ u h Y U W H K - Y)‖ ≤
        phiFn γ h 1 1 * q +
          ((1 / 2 : ℝ) * phiFn γ h 1 lambdaPlus * u * h) *
            (M₁ * (1 + phiFn γ h 1 lambdaMinus) * q) +
          ((1 / 2 : ℝ) * phiFn γ h 1 lambdaMinus * u * h) *
            (M₁ * (1 + phiFn γ h 1 (1 / 3 : ℝ) * u * h * M₁ +
              (phiFn γ h 1 lambdaPlus +
                phiFn γ h 1 (1 / 3 : ℝ) * u * h * M₁ * phiFn γ h 1 lambdaMinus)) * q) := by
      rw [hdx]
      calc ‖phiFn γ h 1 1 • (V - U) -
              ((1 / 2 : ℝ) * phiFn γ h 1 lambdaPlus * u * h) •
                (gradient f (quicsortX1 γ u h X V W H K) -
                  gradient f (quicsortX1 γ u h Y U W H K)) -
              ((1 / 2 : ℝ) * phiFn γ h 1 lambdaMinus * u * h) •
                (gradient f (quicsortX2 f γ u h X V W H K) -
                  gradient f (quicsortX2 f γ u h Y U W H K))‖
          ≤ phiFn γ h 1 1 * ‖V - U‖ +
              ((1 / 2 : ℝ) * phiFn γ h 1 lambdaPlus * u * h) *
                ‖gradient f (quicsortX1 γ u h X V W H K) -
                  gradient f (quicsortX1 γ u h Y U W H K)‖ +
              ((1 / 2 : ℝ) * phiFn γ h 1 lambdaMinus * u * h) *
                ‖gradient f (quicsortX2 f γ u h X V W H K) -
                  gradient f (quicsortX2 f γ u h Y U W H K)‖ := by linarith
        _ ≤ phiFn γ h 1 1 * q +
              ((1 / 2 : ℝ) * phiFn γ h 1 lambdaPlus * u * h) *
                (M₁ * (1 + phiFn γ h 1 lambdaMinus) * q) +
              ((1 / 2 : ℝ) * phiFn γ h 1 lambdaMinus * u * h) *
                (M₁ * (1 + phiFn γ h 1 (1 / 3 : ℝ) * u * h * M₁ +
                  (phiFn γ h 1 lambdaPlus +
                    phiFn γ h 1 (1 / 3 : ℝ) * u * h * M₁ * phiFn γ h 1 lambdaMinus)) * q) := by
            gcongr
    have hcoeff := quicsort_dx_coeff_le hγ hu hM0 hh0 hh1
    calc ‖(quicsortXNext f γ u h X V W H K - X) - (quicsortXNext f γ u h Y U W H K - Y)‖
        ≤ (phiFn γ h 1 1 +
            ((1 / 2 : ℝ) * phiFn γ h 1 lambdaPlus * u * h) * (M₁ * (1 + phiFn γ h 1 lambdaMinus)) +
            ((1 / 2 : ℝ) * phiFn γ h 1 lambdaMinus * u * h) *
              (M₁ * (1 + phiFn γ h 1 (1 / 3 : ℝ) * u * h * M₁ +
                (phiFn γ h 1 lambdaPlus +
                  phiFn γ h 1 (1 / 3 : ℝ) * u * h * M₁ * phiFn γ h 1 lambdaMinus)))) * q := by
            linarith
      _ ≤ ((1 + u * M₁ + u ^ 2 * M₁ ^ 2) * h) * q := mul_le_mul_of_nonneg_right hcoeff hq0
      _ = _ := by ring
  · have hdv : (quicsortVNext f γ u h X V W H K - V) - (quicsortVNext f γ u h Y U W H K - U) =
        (phiFn γ h 0 1 - 1) • (V - U) -
          ((1 / 2 : ℝ) * phiFn γ h 0 lambdaPlus * u * h) •
            (gradient f (quicsortX1 γ u h X V W H K) -
              gradient f (quicsortX1 γ u h Y U W H K)) -
          ((1 / 2 : ℝ) * phiFn γ h 0 lambdaMinus * u * h) •
            (gradient f (quicsortX2 f γ u h X V W H K) -
              gradient f (quicsortX2 f γ u h Y U W H K)) := by
      simp only [quicsortVNext_def, quicsortV2_def, quicsortV1_def, quicsortC_def]
      module
    have hc1 : 0 ≤ (1 / 2 : ℝ) * phiFn γ h 0 lambdaPlus * u * h := by positivity
    have hc2 : 0 ≤ (1 / 2 : ℝ) * phiFn γ h 0 lambdaMinus * u * h := by positivity
    have htri1 := norm_sub_le ((phiFn γ h 0 1 - 1) • (V - U) -
        ((1 / 2 : ℝ) * phiFn γ h 0 lambdaPlus * u * h) •
          (gradient f (quicsortX1 γ u h X V W H K) - gradient f (quicsortX1 γ u h Y U W H K)))
      (((1 / 2 : ℝ) * phiFn γ h 0 lambdaMinus * u * h) •
        (gradient f (quicsortX2 f γ u h X V W H K) - gradient f (quicsortX2 f γ u h Y U W H K)))
    have htri2 := norm_sub_le ((phiFn γ h 0 1 - 1) • (V - U))
      (((1 / 2 : ℝ) * phiFn γ h 0 lambdaPlus * u * h) •
        (gradient f (quicsortX1 γ u h X V W H K) - gradient f (quicsortX1 γ u h Y U W H K)))
    rw [norm_smul, Real.norm_eq_abs, norm_smul, Real.norm_of_nonneg hc1] at htri2
    rw [norm_smul, Real.norm_of_nonneg hc2] at htri1
    have hnorm : ‖(quicsortVNext f γ u h X V W H K - V) -
          (quicsortVNext f γ u h Y U W H K - U)‖ ≤
        |phiFn γ h 0 1 - 1| * q +
          ((1 / 2 : ℝ) * phiFn γ h 0 lambdaPlus * u * h) *
            (M₁ * (1 + phiFn γ h 1 lambdaMinus) * q) +
          ((1 / 2 : ℝ) * phiFn γ h 0 lambdaMinus * u * h) *
            (M₁ * (1 + phiFn γ h 1 (1 / 3 : ℝ) * u * h * M₁ +
              (phiFn γ h 1 lambdaPlus +
                phiFn γ h 1 (1 / 3 : ℝ) * u * h * M₁ * phiFn γ h 1 lambdaMinus)) * q) := by
      rw [hdv]
      calc ‖(phiFn γ h 0 1 - 1) • (V - U) -
              ((1 / 2 : ℝ) * phiFn γ h 0 lambdaPlus * u * h) •
                (gradient f (quicsortX1 γ u h X V W H K) -
                  gradient f (quicsortX1 γ u h Y U W H K)) -
              ((1 / 2 : ℝ) * phiFn γ h 0 lambdaMinus * u * h) •
                (gradient f (quicsortX2 f γ u h X V W H K) -
                  gradient f (quicsortX2 f γ u h Y U W H K))‖
          ≤ |phiFn γ h 0 1 - 1| * ‖V - U‖ +
              ((1 / 2 : ℝ) * phiFn γ h 0 lambdaPlus * u * h) *
                ‖gradient f (quicsortX1 γ u h X V W H K) -
                  gradient f (quicsortX1 γ u h Y U W H K)‖ +
              ((1 / 2 : ℝ) * phiFn γ h 0 lambdaMinus * u * h) *
                ‖gradient f (quicsortX2 f γ u h X V W H K) -
                  gradient f (quicsortX2 f γ u h Y U W H K)‖ := by linarith
        _ ≤ |phiFn γ h 0 1 - 1| * q +
              ((1 / 2 : ℝ) * phiFn γ h 0 lambdaPlus * u * h) *
                (M₁ * (1 + phiFn γ h 1 lambdaMinus) * q) +
              ((1 / 2 : ℝ) * phiFn γ h 0 lambdaMinus * u * h) *
                (M₁ * (1 + phiFn γ h 1 (1 / 3 : ℝ) * u * h * M₁ +
                  (phiFn γ h 1 lambdaPlus +
                    phiFn γ h 1 (1 / 3 : ℝ) * u * h * M₁ * phiFn γ h 1 lambdaMinus)) * q) := by
            gcongr
    have hcoeff := quicsort_dv_coeff_le hγ hu hM0 hh0 hh1
    calc ‖(quicsortVNext f γ u h X V W H K - V) - (quicsortVNext f γ u h Y U W H K - U)‖
        ≤ (|phiFn γ h 0 1 - 1| +
            ((1 / 2 : ℝ) * phiFn γ h 0 lambdaPlus * u * h) * (M₁ * (1 + phiFn γ h 1 lambdaMinus)) +
            ((1 / 2 : ℝ) * phiFn γ h 0 lambdaMinus * u * h) *
              (M₁ * (1 + phiFn γ h 1 (1 / 3 : ℝ) * u * h * M₁ +
                (phiFn γ h 1 lambdaPlus +
                  phiFn γ h 1 (1 / 3 : ℝ) * u * h * M₁ * phiFn γ h 1 lambdaMinus)))) * q := by
            linarith
      _ ≤ ((γ + 2 * u * M₁ + u ^ 2 * M₁ ^ 2) * h) * q := mul_le_mul_of_nonneg_right hcoeff hq0
      _ = _ := by ring

/-- Pointwise linear growth bound (`thm:QUICSORT_linear_growth_bound`) on `Euc(d) × Euc(d)`. -/
theorem norm_quicsortNext_sub_pointwise_le {d : ℕ} {M₁ : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (ha2 : HasPotentialA2 M₁ f) {γ u h : ℝ} (hγ : 0 < γ) (hu : 0 ≤ u) (hh0 : 0 < h) (hh1 : h ≤ 1)
    (X V Y U W H K : EuclideanSpace ℝ (Fin d)) :
    ‖(quicsortNext f γ u h X V W H K - (X, V)) - (quicsortNext f γ u h Y U W H K - (Y, U))‖ ≤
      quicsortGrowthConst γ u M₁ * ‖(X, V) - (Y, U)‖ * h := by
  obtain ⟨hx, hv⟩ := quicsort_diff_aux ha2 hγ hu hh0 hh1 X V Y U W H K
  have hnorm_q : ‖(X, V) - (Y, U)‖ = max ‖X - Y‖ ‖V - U‖ := rfl
  rw [Prod.norm_def]
  change max ‖(quicsortXNext f γ u h X V W H K - X) - (quicsortXNext f γ u h Y U W H K - Y)‖
      ‖(quicsortVNext f γ u h X V W H K - V) - (quicsortVNext f γ u h Y U W H K - U)‖ ≤ _
  have hq_nn : 0 ≤ ‖(X, V) - (Y, U)‖ := norm_nonneg _
  have h1 : (1 + u * M₁ + u ^ 2 * M₁ ^ 2) ≤ quicsortGrowthConst γ u M₁ := by
    rw [quicsortGrowthConst_def]
    have hM : 0 ≤ M₁ := ha2.nonneg
    nlinarith [mul_nonneg hu hM, sq_nonneg (u * M₁)]
  have h2 : (γ + 2 * u * M₁ + u ^ 2 * M₁ ^ 2) ≤ quicsortGrowthConst γ u M₁ := by
    rw [quicsortGrowthConst_def]
    have hM : 0 ≤ M₁ := ha2.nonneg
    nlinarith [mul_nonneg hu hM, sq_nonneg (u * M₁)]
  refine max_le (hx.trans ?_) (hv.trans ?_)
  · rw [← hnorm_q]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 hq_nn) hh0.le
  · rw [← hnorm_q]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2 hq_nn) hh0.le

/-- Pointwise `ℓ²` linear growth bound on phase space (`thm:QUICSORT_linear_growth_bound`). -/
theorem norm_quicsortNext_sub_euclid_pointwise_le {d : ℕ} {M₁ : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (ha2 : HasPotentialA2 M₁ f) {γ u h : ℝ} (hγ : 0 < γ)
    (hu : 0 ≤ u) (hh0 : 0 < h) (hh1 : h ≤ 1) (X V Y U W H K : EuclideanSpace ℝ (Fin d)) :
    Real.sqrt
        (‖(quicsortXNext f γ u h X V W H K - X) - (quicsortXNext f γ u h Y U W H K - Y)‖ ^ 2 +
          ‖(quicsortVNext f γ u h X V W H K - V) - (quicsortVNext f γ u h Y U W H K - U)‖ ^ 2) ≤
      quicsortGrowthConst γ u M₁ * Real.sqrt (‖X - Y‖ ^ 2 + ‖V - U‖ ^ 2) * h := by
  obtain ⟨hx, hv⟩ := quicsort_diff_aux ha2 hγ hu hh0 hh1 X V Y U W H K
  have hq : max ‖X - Y‖ ‖V - U‖ ≤ Real.sqrt (‖X - Y‖ ^ 2 + ‖V - U‖ ^ 2) := by
    refine max_le ?_ ?_
    · conv_lhs => rw [← Real.sqrt_sq (norm_nonneg _)]
      exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))
    · conv_lhs => rw [← Real.sqrt_sq (norm_nonneg _)]
      exact Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg _))
  have hsum :
      ‖(quicsortXNext f γ u h X V W H K - X) - (quicsortXNext f γ u h Y U W H K - Y)‖ +
        ‖(quicsortVNext f γ u h X V W H K - V) - (quicsortVNext f γ u h Y U W H K - U)‖ ≤
      quicsortGrowthConst γ u M₁ * Real.sqrt (‖X - Y‖ ^ 2 + ‖V - U‖ ^ 2) * h := by
    have hCq_eq : (1 + u * M₁ + u ^ 2 * M₁ ^ 2) + (γ + 2 * u * M₁ + u ^ 2 * M₁ ^ 2) =
        quicsortGrowthConst γ u M₁ := by
      rw [quicsortGrowthConst_def]; ring
    have hCq0 : 0 ≤ quicsortGrowthConst γ u M₁ := (quicsortGrowthConst_pos hγ hu ha2.nonneg).le
    calc ‖(quicsortXNext f γ u h X V W H K - X) - (quicsortXNext f γ u h Y U W H K - Y)‖ +
            ‖(quicsortVNext f γ u h X V W H K - V) - (quicsortVNext f γ u h Y U W H K - U)‖
        ≤ (1 + u * M₁ + u ^ 2 * M₁ ^ 2) * max ‖X - Y‖ ‖V - U‖ * h +
            (γ + 2 * u * M₁ + u ^ 2 * M₁ ^ 2) * max ‖X - Y‖ ‖V - U‖ * h := add_le_add hx hv
      _ = quicsortGrowthConst γ u M₁ * max ‖X - Y‖ ‖V - U‖ * h := by rw [← hCq_eq]; ring
      _ ≤ quicsortGrowthConst γ u M₁ * Real.sqrt (‖X - Y‖ ^ 2 + ‖V - U‖ ^ 2) * h := by gcongr
  have hsqrt_le : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → Real.sqrt (a ^ 2 + b ^ 2) ≤ a + b := by
    intro a b ha hb
    rw [Real.sqrt_le_left (add_nonneg ha hb)]
    nlinarith
  exact (hsqrt_le _ _ (norm_nonneg _) (norm_nonneg _)).trans hsum

/-- `L₂` linear growth bound (`thm:QUICSORT_linear_growth_bound`,
`eq:approximation_difference_bound`). -/
theorem lpNorm_quicsortNext_sub_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {d : ℕ}
    {M₁ : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ} (ha2 : HasPotentialA2 M₁ f)
    {γ u h : ℝ} (hγ : 0 < γ) (hu : 0 ≤ u) (hh0 : 0 < h) (hh1 : h ≤ 1)
    {X V Y U W H K : Ω → EuclideanSpace ℝ (Fin d)}
    (hX : AEStronglyMeasurable X P) (hV : AEStronglyMeasurable V P)
    (hY : AEStronglyMeasurable Y P) (hU : AEStronglyMeasurable U P)
    (hW : AEStronglyMeasurable W P) (hH : AEStronglyMeasurable H P)
    (hK : AEStronglyMeasurable K P)
    (hmem : MemLp (fun ω ↦ (X ω, V ω) - (Y ω, U ω)) 2 P) :
    lpNorm (fun ω ↦ (quicsortNext f γ u h (X ω) (V ω) (W ω) (H ω) (K ω) - (X ω, V ω)) -
        (quicsortNext f γ u h (Y ω) (U ω) (W ω) (H ω) (K ω) - (Y ω, U ω))) 2 P ≤
      quicsortGrowthConst γ u M₁ * lpNorm (fun ω ↦ (X ω, V ω) - (Y ω, U ω)) 2 P * h := by
  let C : ℝ := quicsortGrowthConst γ u M₁ * h
  have hC0 : 0 ≤ C := mul_nonneg (quicsortGrowthConst_pos hγ hu ha2.nonneg).le hh0.le
  let Cnn : ℝ≥0 := C.toNNReal
  have hC_eq : (Cnn : ℝ) = C := Real.coe_toNNReal C hC0
  have hmeas_lhs : AEStronglyMeasurable
      (fun ω ↦ (quicsortNext f γ u h (X ω) (V ω) (W ω) (H ω) (K ω) - (X ω, V ω)) -
        (quicsortNext f γ u h (Y ω) (U ω) (W ω) (H ω) (K ω) - (Y ω, U ω))) P :=
    (((aestronglyMeasurable_quicsortNext ha2 γ u h hX hV hW hH hK).sub (hX.prodMk hV)).sub
      ((aestronglyMeasurable_quicsortNext ha2 γ u h hY hU hW hH hK).sub (hY.prodMk hU)))
  have he : eLpNorm
      (fun ω ↦ (quicsortNext f γ u h (X ω) (V ω) (W ω) (H ω) (K ω) - (X ω, V ω)) -
        (quicsortNext f γ u h (Y ω) (U ω) (W ω) (H ω) (K ω) - (Y ω, U ω))) 2 P ≤
      (Cnn : ℝ≥0∞) * eLpNorm (fun ω ↦ (X ω, V ω) - (Y ω, U ω)) 2 P := by
    have hsm : eLpNorm (fun ω ↦ (Cnn : ℝ) • ((X ω, V ω) - (Y ω, U ω))) 2 P =
        (Cnn : ℝ≥0∞) * eLpNorm (fun ω ↦ (X ω, V ω) - (Y ω, U ω)) 2 P := by
      have h0 := eLpNorm_const_smul (Cnn : ℝ) (fun ω ↦ (X ω, V ω) - (Y ω, U ω)) 2 P
      change eLpNorm (fun ω ↦ (Cnn : ℝ) • ((X ω, V ω) - (Y ω, U ω))) 2 P = _ at h0
      simpa [ENNReal.ofReal_coe_nnreal] using h0
    rw [← hsm]
    refine eLpNorm_mono_ae hmeas_lhs (.of_forall fun ω ↦ ?_)
    rw [norm_smul, Real.norm_of_nonneg (NNReal.coe_nonneg Cnn), hC_eq]
    exact (norm_quicsortNext_sub_pointwise_le ha2 hγ hu hh0 hh1
      (X ω) (V ω) (Y ω) (U ω) (W ω) (H ω) (K ω)).trans_eq (by simp only [C]; ring)
  have hfin : (Cnn : ℝ≥0∞) * eLpNorm (fun ω ↦ (X ω, V ω) - (Y ω, U ω)) 2 P < ∞ :=
    ENNReal.mul_lt_top ENNReal.coe_lt_top hmem
  have htr := ENNReal.toReal_mono hfin.ne he
  rw [ENNReal.toReal_mul, ENNReal.coe_toReal, hC_eq] at htr
  simpa only [lpNorm, C, mul_assoc, mul_comm h] using htr

/-- `L₂` `ℓ²`-phase-space linear growth bound (`thm:QUICSORT_linear_growth_bound`). -/
theorem lpNorm_quicsortNext_sub_euclid_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {d : ℕ}
    {M₁ : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ} (ha2 : HasPotentialA2 M₁ f)
    {γ u h : ℝ} (hγ : 0 < γ) (hu : 0 ≤ u) (hh0 : 0 < h) (hh1 : h ≤ 1)
    {X V Y U W H K : Ω → EuclideanSpace ℝ (Fin d)}
    (hX : AEStronglyMeasurable X P) (hV : AEStronglyMeasurable V P)
    (hY : AEStronglyMeasurable Y P) (hU : AEStronglyMeasurable U P)
    (hW : AEStronglyMeasurable W P) (hH : AEStronglyMeasurable H P)
    (hK : AEStronglyMeasurable K P)
    (hXY_mem : MemLp (fun ω ↦ X ω - Y ω) 2 P) (hVU_mem : MemLp (fun ω ↦ V ω - U ω) 2 P) :
    Real.sqrt
        (lpNorm (fun ω ↦ (quicsortXNext f γ u h (X ω) (V ω) (W ω) (H ω) (K ω) - X ω) -
            (quicsortXNext f γ u h (Y ω) (U ω) (W ω) (H ω) (K ω) - Y ω)) 2 P ^ 2 +
          lpNorm (fun ω ↦ (quicsortVNext f γ u h (X ω) (V ω) (W ω) (H ω) (K ω) - V ω) -
            (quicsortVNext f γ u h (Y ω) (U ω) (W ω) (H ω) (K ω) - U ω)) 2 P ^ 2) ≤
      quicsortGrowthConst γ u M₁ *
        Real.sqrt (lpNorm (fun ω ↦ X ω - Y ω) 2 P ^ 2 + lpNorm (fun ω ↦ V ω - U ω) 2 P ^ 2) *
        h := by
  let C : ℝ := quicsortGrowthConst γ u M₁ * h
  have hC0 : 0 ≤ C := mul_nonneg (quicsortGrowthConst_pos hγ hu ha2.nonneg).le hh0.le
  have hm_nx : AEStronglyMeasurable (fun ω ↦ (quicsortXNext f γ u h (X ω) (V ω) (W ω) (H ω) (K ω) -
      X ω) - (quicsortXNext f γ u h (Y ω) (U ω) (W ω) (H ω) (K ω) - Y ω)) P :=
    (((aestronglyMeasurable_quicsortNext ha2 γ u h hX hV hW hH hK).fst.sub hX).sub
      ((aestronglyMeasurable_quicsortNext ha2 γ u h hY hU hW hH hK).fst.sub hY))
  have hm_nv : AEStronglyMeasurable (fun ω ↦ (quicsortVNext f γ u h (X ω) (V ω) (W ω) (H ω) (K ω) -
      V ω) - (quicsortVNext f γ u h (Y ω) (U ω) (W ω) (H ω) (K ω) - U ω)) P :=
    (((aestronglyMeasurable_quicsortNext ha2 γ u h hX hV hW hH hK).snd.sub hV).sub
      ((aestronglyMeasurable_quicsortNext ha2 γ u h hY hU hW hH hK).snd.sub hU))
  have hpt : ∀ ω,
      ‖(quicsortXNext f γ u h (X ω) (V ω) (W ω) (H ω) (K ω) - X ω) -
          (quicsortXNext f γ u h (Y ω) (U ω) (W ω) (H ω) (K ω) - Y ω)‖ ^ 2 +
        ‖(quicsortVNext f γ u h (X ω) (V ω) (W ω) (H ω) (K ω) - V ω) -
          (quicsortVNext f γ u h (Y ω) (U ω) (W ω) (H ω) (K ω) - U ω)‖ ^ 2 ≤
      C ^ 2 * (‖X ω - Y ω‖ ^ 2 + ‖V ω - U ω‖ ^ 2) := by
    intro ω
    have hsq := norm_quicsortNext_sub_euclid_pointwise_le ha2 hγ hu hh0 hh1
      (X ω) (V ω) (Y ω) (U ω) (W ω) (H ω) (K ω)
    have hsq2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsq 2
    rw [Real.sq_sqrt (by positivity), mul_pow, mul_pow,
      Real.sq_sqrt (by positivity)] at hsq2
    linarith [show C ^ 2 * (‖X ω - Y ω‖ ^ 2 + ‖V ω - U ω‖ ^ 2) =
      quicsortGrowthConst γ u M₁ ^ 2 * (‖X ω - Y ω‖ ^ 2 + ‖V ω - U ω‖ ^ 2) * h ^ 2 by
      simp only [C]; ring]
  have hmem_nx : MemLp (fun ω ↦ (quicsortXNext f γ u h (X ω) (V ω) (W ω) (H ω) (K ω) - X ω) -
      (quicsortXNext f γ u h (Y ω) (U ω) (W ω) (H ω) (K ω) - Y ω)) 2 P := by
    refine ((hXY_mem.norm.add hVU_mem.norm).const_mul C).mono' hm_nx (.of_forall fun ω ↦ ?_)
    have hpt1 := hpt ω
    have h1 : ‖(quicsortXNext f γ u h (X ω) (V ω) (W ω) (H ω) (K ω) - X ω) -
        (quicsortXNext f γ u h (Y ω) (U ω) (W ω) (H ω) (K ω) - Y ω)‖ ^ 2 ≤
        (C * (‖X ω - Y ω‖ + ‖V ω - U ω‖)) ^ 2 := by
      have hsq : ‖X ω - Y ω‖ ^ 2 + ‖V ω - U ω‖ ^ 2 ≤ (‖X ω - Y ω‖ + ‖V ω - U ω‖) ^ 2 := by
        nlinarith [norm_nonneg (X ω - Y ω), norm_nonneg (V ω - U ω)]
      nlinarith [sq_nonneg C, sq_nonneg ‖(quicsortVNext f γ u h (X ω) (V ω) (W ω) (H ω) (K ω) -
        V ω) - (quicsortVNext f γ u h (Y ω) (U ω) (W ω) (H ω) (K ω) - U ω)‖]
    dsimp only [Pi.smul_apply, smul_eq_mul, Pi.add_apply]
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp h1
  have hmem_nv : MemLp (fun ω ↦ (quicsortVNext f γ u h (X ω) (V ω) (W ω) (H ω) (K ω) - V ω) -
      (quicsortVNext f γ u h (Y ω) (U ω) (W ω) (H ω) (K ω) - U ω)) 2 P := by
    refine ((hXY_mem.norm.add hVU_mem.norm).const_mul C).mono' hm_nv (.of_forall fun ω ↦ ?_)
    have hpt1 := hpt ω
    have h1 : ‖(quicsortVNext f γ u h (X ω) (V ω) (W ω) (H ω) (K ω) - V ω) -
        (quicsortVNext f γ u h (Y ω) (U ω) (W ω) (H ω) (K ω) - U ω)‖ ^ 2 ≤
        (C * (‖X ω - Y ω‖ + ‖V ω - U ω‖)) ^ 2 := by
      have hsq : ‖X ω - Y ω‖ ^ 2 + ‖V ω - U ω‖ ^ 2 ≤ (‖X ω - Y ω‖ + ‖V ω - U ω‖) ^ 2 := by
        nlinarith [norm_nonneg (X ω - Y ω), norm_nonneg (V ω - U ω)]
      nlinarith [sq_nonneg C, sq_nonneg ‖(quicsortXNext f γ u h (X ω) (V ω) (W ω) (H ω) (K ω) -
        X ω) - (quicsortXNext f γ u h (Y ω) (U ω) (W ω) (H ω) (K ω) - Y ω)‖]
    dsimp only [Pi.smul_apply, smul_eq_mul, Pi.add_apply]
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp h1
  have hint_lhs : Integrable (fun ω ↦
      ‖(quicsortXNext f γ u h (X ω) (V ω) (W ω) (H ω) (K ω) - X ω) -
          (quicsortXNext f γ u h (Y ω) (U ω) (W ω) (H ω) (K ω) - Y ω)‖ ^ 2 +
        ‖(quicsortVNext f γ u h (X ω) (V ω) (W ω) (H ω) (K ω) - V ω) -
          (quicsortVNext f γ u h (Y ω) (U ω) (W ω) (H ω) (K ω) - U ω)‖ ^ 2) P :=
    (hmem_nx.integrable_norm_pow (by norm_num)).add (hmem_nv.integrable_norm_pow (by norm_num))
  have hint_rhs : Integrable (fun ω ↦ C ^ 2 * (‖X ω - Y ω‖ ^ 2 + ‖V ω - U ω‖ ^ 2)) P :=
    ((hXY_mem.integrable_norm_pow (by norm_num)).add
      (hVU_mem.integrable_norm_pow (by norm_num))).const_mul (C ^ 2)
  have hint := integral_mono hint_lhs hint_rhs hpt
  rw [integral_add (hmem_nx.integrable_norm_pow (by norm_num))
      (hmem_nv.integrable_norm_pow (by norm_num)),
    integral_const_mul,
    integral_add (hXY_mem.integrable_norm_pow (by norm_num))
      (hVU_mem.integrable_norm_pow (by norm_num)),
    ← lpNorm_two_sq_eq_integral hm_nx, ← lpNorm_two_sq_eq_integral hm_nv,
    ← lpNorm_two_sq_eq_integral hXY_mem.aestronglyMeasurable,
    ← lpNorm_two_sq_eq_integral hVU_mem.aestronglyMeasurable] at hint
  have hsqrt := Real.sqrt_le_sqrt hint
  rw [Real.sqrt_mul (sq_nonneg C), Real.sqrt_sq hC0] at hsqrt
  simpa only [C, mul_assoc, mul_comm h] using hsqrt

end LinearGrowthBound

end Papers.arxiv_2508_16485

end
