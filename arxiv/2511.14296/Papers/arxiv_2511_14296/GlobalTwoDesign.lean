module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chinonso Onah, Roman Firt, Kristel
   Michielsen, "Empirical Quantum Advantage in Constrained Optimization from Encoded Unitary
   Designs", arXiv:2511.14296 (v1), https://arxiv.org/abs/2511.14296. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_14296.BlockTwoDesign

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Topology.Instances.Matrix

/-!
# Global Approximate Unitary 2-Designs on the Encoded Space

This module formalizes Theorem `\ref{thm:global-2design}` (`main-ce-qaoa.tex:1570–1620`) under
standard Lean axioms: interleaving per-block $\varepsilon$-approximate unitary $2$-designs
(`productBlockMeasure ν`) with a cross-block diagonal entangling unitary across a connected
block-interaction graph yields a qualitative strictly positive moment-operator gap $\Delta_2 > 0$
on $U(n^m)$ and converges to an $\varepsilon_{\mathrm{glob}}$-approximate unitary $2$-design in
depth $2 \lceil \Delta_2^{-1} \log(2 n^m / \varepsilon_{\mathrm{glob}}) \rceil$ in both regimes:

- **Case (i)**: global pairwise penalty $H_{\mathrm{pen}}$ (`IsPairwisePenalty`) with random
  continuous angles $\gamma \sim \mu_\gamma \ll \mathrm{Lebesgue}$.
- **Case (ii)**: random non-resonant coupled edge terms $e \sim \mu_{\mathrm{edge}}$ at a fixed
  angle $\gamma$, together with end-to-end instantiations from per-block XY + $Z_k$ random pulse
  circuits (`BlockTwoDesign`) and concrete intended-domain witnesses on `permConstraintKernel`.

No uniform $\mathrm{poly}(m, n)$ lower bound on $\Delta_2$ holds across arbitrary bounded
continuous densities or non-uniform edge weights without density width/lower-bound hypotheses
(counterexamples in `GlobalTwoDesignCounterexamples`).

## Source correspondence
- `main-ce-qaoa.tex` lines 1570–1620
  (`\label{thm:global-2design}`, `\eqref{eq:optionB-layer}`).

## Formalization Notes
- **Errata Item 5 (`\label{thm:global-2design}` Case (ii), `main-ce-qaoa.tex:1572–1580`)**:
  fixed-angle integer-penalty resonance (proved in `DiagonalEntangler`) is excluded via the
  non-resonant operator-Schmidt condition `1 < operatorSchmidtRank (twoQuditDiagGate ...)` on
  every edge of `blockInteractionGraph pen`.
- **Errata Item 6 (`\label{thm:global-2design}` Case (i), `main-ce-qaoa.tex:1572–1605`)**:
  higher-order ($> 2$-body) penalties with connected interaction graph can freeze `Δ₂ = 0` for all
  continuous $\mu_\gamma$ unless restricted to pairwise/two-body penalties (`IsPairwisePenalty`);
  see `parityPen32` in `GlobalTwoDesignCounterexamples`.
- **Errata Item 7 (`\label{thm:global-2design}`, `main-ce-qaoa.tex:1573–1579`)**:
  without lower/width bounds on continuous densities and edge probabilities, narrow tent densities
  (`tentDensityENN δ`) collapse $\Delta_2 = O(\delta)$ and small edge weights
  (`threeBlockEdgeMeasure δ`) collapse $\Delta_2 \le 4\delta$ (formalized in
  `GlobalTwoDesignCounterexamples`).
-/

@[expose] public section
noncomputable section

namespace Papers.arxiv_2511_14296

open MeasureTheory ProbabilityTheory QuantumInformation
open scoped BigOperators InnerProductSpace Matrix Matrix.Norms.L2Operator MatrixGroups ENNReal

/-! ### 1. Layer twirl factorization and single-layer perturbation bounds -/

section LayerFactorization

private def twoCopyAdCLM {d : Type*} [Fintype d] [DecidableEq d] (U : Matrix d d ℂ) :
    Matrix (Fin 2 → d) (Fin 2 → d) ℂ →L[ℂ] Matrix (Fin 2 → d) (Fin 2 → d) ℂ :=
  LinearMap.mkContinuous
    { toFun := twoCopyAd U
      map_add' := twoCopyAd_add U
      map_smul' := fun c X ↦ by rw [RingHom.id_apply, twoCopyAd_smul] }
    (‖Matrix.piKronecker (fun _ : Fin 2 ↦ U)‖ *
      ‖(Matrix.piKronecker (fun _ : Fin 2 ↦ U))ᴴ‖)
    fun X ↦ by
      change ‖twoCopyAd U X‖ ≤ _
      rw [twoCopyAd_def]
      exact (Matrix.l2_opNorm_mul _ _).trans
        ((mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)).trans_eq
          (by ring))

/-- Unitary $2$-copy conjugation does not increase the $\ell^2$ operator norm. -/
lemma norm_twoCopyAd_unitary_le {d : Type*} [Fintype d] [DecidableEq d]
    {U : Matrix d d ℂ} (hU : U ∈ Matrix.unitaryGroup d ℂ)
    (X : Matrix (Fin 2 → d) (Fin 2 → d) ℂ) : ‖twoCopyAd U X‖ ≤ ‖X‖ := by
  let V := Matrix.piKronecker (fun _ : Fin 2 ↦ U)
  have hV_mem : V ∈ Matrix.unitaryGroup (Fin 2 → d) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
      Matrix.piKronecker_conjTranspose, Matrix.piKronecker_mul]
    have hu : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hU
    simp [hu]
  have hV : ‖V‖ ≤ 1 := by
    have hsq : ‖V‖ * ‖V‖ ≤ 1 := by
      rw [← Matrix.l2_opNorm_conjTranspose_mul_self, ← Matrix.star_eq_conjTranspose,
        Unitary.star_mul_self_of_mem hV_mem]
      exact Matrix.l2_opNorm_one_le
    nlinarith [norm_nonneg V]
  have hVh : ‖Vᴴ‖ ≤ 1 := by rwa [Matrix.l2_opNorm_conjTranspose]
  rw [twoCopyAd_def]
  exact ((Matrix.l2_opNorm_mul _ _).trans
    (mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _))).trans
    ((mul_le_mul (mul_le_mul_of_nonneg_right hV (norm_nonneg X)) hVh
      (norm_nonneg _) (by positivity)).trans_eq (by ring))

/-- Bochner integrability of two-copy conjugation by `encodedCostMatrix pen γ` against any finite
measure `μ_γ`. -/
lemma integrable_twoCopyAd_encodedCost {m n : ℕ} (pen : (Fin m → Fin n) → ℝ)
    (μ_γ : Measure ℝ) [IsFiniteMeasure μ_γ]
    (O : Matrix (Fin 2 → Fin m → Fin n) (Fin 2 → Fin m → Fin n) ℂ) :
    Integrable (fun γ : ℝ ↦ twoCopyAd (encodedCostMatrix pen γ) O) μ_γ := by
  have hcont : Continuous fun γ : ℝ ↦ twoCopyAd (encodedCostMatrix pen γ) O := by
    have h1 : Continuous fun U : Matrix.unitaryGroup (Fin m → Fin n) ℂ ↦
        twoCopyAd (U : Matrix (Fin m → Fin n) (Fin m → Fin n) ℂ) O := by
      simpa only [twoCopyAd_def] using Matrix.continuous_unitaryGroup_piKronecker_conj 2 O
    simpa only [Function.comp_def, coe_encodedCostUnitary] using
      h1.comp (continuous_encodedCostUnitary pen)
  exact Integrable.of_bound hcont.aestronglyMeasurable ‖O‖
    (Filter.Eventually.of_forall fun γ ↦
      norm_twoCopyAd_unitary_le (encodedCostMatrix_mem_unitaryGroup pen γ) O)

/-- Two-copy twirl factorization for Case (i) layers: diagonal phase randomization followed by
blockwise local twirling. -/
theorem measureTensorTwirl_ceqaoaCaseILayerMeasure {m n : ℕ}
    (ν : Fin m → Measure (Matrix.unitaryGroup (Fin n) ℂ)) [∀ b, IsProbabilityMeasure (ν b)]
    (pen : (Fin m → Fin n) → ℝ) (μ_γ : Measure ℝ) [IsProbabilityMeasure μ_γ]
    (O : Matrix (Fin 2 → Fin m → Fin n) (Fin 2 → Fin m → Fin n) ℂ) :
    Matrix.measureTensorTwirl (ceqaoaCaseILayerMeasure ν pen μ_γ) 2 O =
      Matrix.measureTensorTwirl (productBlockMeasure ν) 2
        (∫ γ : ℝ, twoCopyAd (encodedCostMatrix pen γ) O ∂μ_γ) := by
  let g : Matrix.unitaryGroup (Fin m → Fin n) ℂ →
      Matrix (Fin 2 → Fin m → Fin n) (Fin 2 → Fin m → Fin n) ℂ :=
    fun W ↦ twoCopyAd (W : Matrix (Fin m → Fin n) (Fin m → Fin n) ℂ) O
  have hg : Continuous g := by
    simpa only [g, twoCopyAd_def] using Matrix.continuous_unitaryGroup_piKronecker_conj 2 O
  let φ : Matrix.unitaryGroup (Fin m → Fin n) ℂ × ℝ → Matrix.unitaryGroup (Fin m → Fin n) ℂ :=
    fun p ↦ p.1 * encodedCostUnitary pen p.2
  have hφ : Continuous φ :=
    continuous_fst.mul ((continuous_encodedCostUnitary pen).comp continuous_snd)
  have hprod_int : Integrable (fun p ↦ g (φ p)) ((productBlockMeasure ν).prod μ_γ) :=
    Integrable.of_bound (hg.comp hφ).aestronglyMeasurable ‖O‖
      (Filter.Eventually.of_forall fun p ↦ norm_twoCopyAd_unitary_le (φ p).2 O)
  rw [Matrix.measureTensorTwirl_def, ceqaoaCaseILayerMeasure_def]
  change (∫ W, g W ∂(((productBlockMeasure ν).prod μ_γ).map φ)) = _
  rw [MeasureTheory.integral_map hφ.measurable.aemeasurable hg.aestronglyMeasurable,
    MeasureTheory.integral_prod _ hprod_int, Matrix.measureTensorTwirl_def]
  congr 1; funext R
  have hmul : (fun γ : ℝ ↦ g (φ (R, γ))) =
      fun γ ↦ twoCopyAd (R : Matrix (Fin m → Fin n) (Fin m → Fin n) ℂ)
        (twoCopyAd (encodedCostMatrix pen γ) O) := funext fun γ ↦ by
    dsimp only [g, φ]; rw [Submonoid.coe_mul, coe_encodedCostUnitary, twoCopyAd_mul]
  simp_rw [hmul, ← twoCopyAd_def]
  change ∫ γ : ℝ, (twoCopyAdCLM (R : Matrix (Fin m → Fin n) (Fin m → Fin n) ℂ))
      (twoCopyAd (encodedCostMatrix pen γ) O) ∂μ_γ =
    (twoCopyAdCLM (R : Matrix (Fin m → Fin n) (Fin m → Fin n) ℂ))
      (∫ γ : ℝ, twoCopyAd (encodedCostMatrix pen γ) O ∂μ_γ)
  exact (twoCopyAdCLM (R : Matrix (Fin m → Fin n) (Fin m → Fin n) ℂ)).integral_comp_comm
    (integrable_twoCopyAd_encodedCost pen μ_γ O)

/-- Bochner integrability of two-copy conjugation by edge penalty `encodedCostMatrix (penEdge e) γ`
against any finite measure `μ_edge` on a countable index space. -/
lemma integrable_twoCopyAd_encodedCost_edge {m n : ℕ} {E : Type*}
    [MeasurableSpace E] [MeasurableSingletonClass E] [Countable E]
    (penEdge : E → (Fin m → Fin n) → ℝ) (μ_edge : Measure E) [IsFiniteMeasure μ_edge] (γ : ℝ)
    (O : Matrix (Fin 2 → Fin m → Fin n) (Fin 2 → Fin m → Fin n) ℂ) :
    Integrable (fun e : E ↦ twoCopyAd (encodedCostMatrix (penEdge e) γ) O) μ_edge := by
  have hm : Measurable fun e : E ↦ twoCopyAd (encodedCostMatrix (penEdge e) γ) O :=
    measurable_of_countable _
  exact Integrable.of_bound hm.aestronglyMeasurable ‖O‖
    (Filter.Eventually.of_forall fun e ↦
      norm_twoCopyAd_unitary_le (encodedCostMatrix_mem_unitaryGroup (penEdge e) γ) O)

/-- Two-copy twirl factorization for Case (ii) layers: random edge-term unitary followed by
blockwise local twirling. -/
theorem measureTensorTwirl_ceqaoaCaseIILayerMeasure {m n : ℕ} {E : Type*}
    [MeasurableSpace E] [MeasurableSingletonClass E] [Countable E]
    (ν : Fin m → Measure (Matrix.unitaryGroup (Fin n) ℂ)) [∀ b, IsProbabilityMeasure (ν b)]
    (penEdge : E → (Fin m → Fin n) → ℝ) (μ_edge : Measure E) [IsProbabilityMeasure μ_edge]
    (γ : ℝ) (O : Matrix (Fin 2 → Fin m → Fin n) (Fin 2 → Fin m → Fin n) ℂ) :
    Matrix.measureTensorTwirl (ceqaoaCaseIILayerMeasure ν penEdge μ_edge γ) 2 O =
      Matrix.measureTensorTwirl (productBlockMeasure ν) 2
        (∫ e : E, twoCopyAd (encodedCostMatrix (penEdge e) γ) O ∂μ_edge) := by
  let g : Matrix.unitaryGroup (Fin m → Fin n) ℂ →
      Matrix (Fin 2 → Fin m → Fin n) (Fin 2 → Fin m → Fin n) ℂ :=
    fun W ↦ twoCopyAd (W : Matrix (Fin m → Fin n) (Fin m → Fin n) ℂ) O
  have hg : Continuous g := by
    simpa only [g, twoCopyAd_def] using Matrix.continuous_unitaryGroup_piKronecker_conj 2 O
  let φ : Matrix.unitaryGroup (Fin m → Fin n) ℂ × E → Matrix.unitaryGroup (Fin m → Fin n) ℂ :=
    fun p ↦ p.1 * encodedCostUnitary (penEdge p.2) γ
  have hφ : Measurable φ := measurable_fst.mul
    ((measurable_of_countable fun e : E ↦ encodedCostUnitary (penEdge e) γ).comp measurable_snd)
  have hprod_int : Integrable (fun p ↦ g (φ p)) ((productBlockMeasure ν).prod μ_edge) :=
    Integrable.of_bound (hg.measurable.comp hφ).aestronglyMeasurable ‖O‖
      (Filter.Eventually.of_forall fun p ↦ norm_twoCopyAd_unitary_le (φ p).2 O)
  rw [Matrix.measureTensorTwirl_def, ceqaoaCaseIILayerMeasure_def]
  change (∫ W, g W ∂(((productBlockMeasure ν).prod μ_edge).map φ)) = _
  rw [MeasureTheory.integral_map hφ.aemeasurable hg.aestronglyMeasurable,
    MeasureTheory.integral_prod _ hprod_int, Matrix.measureTensorTwirl_def]
  congr 1; funext R
  have hmul : (fun e : E ↦ g (φ (R, e))) =
      fun e ↦ twoCopyAd (R : Matrix (Fin m → Fin n) (Fin m → Fin n) ℂ)
        (twoCopyAd (encodedCostMatrix (penEdge e) γ) O) := funext fun e ↦ by
    dsimp only [g, φ]; rw [Submonoid.coe_mul, coe_encodedCostUnitary, twoCopyAd_mul]
  simp_rw [hmul, ← twoCopyAd_def]
  change ∫ e : E, (twoCopyAdCLM (R : Matrix (Fin m → Fin n) (Fin m → Fin n) ℂ))
      (twoCopyAd (encodedCostMatrix (penEdge e) γ) O) ∂μ_edge =
    (twoCopyAdCLM (R : Matrix (Fin m → Fin n) (Fin m → Fin n) ℂ))
      (∫ e : E, twoCopyAd (encodedCostMatrix (penEdge e) γ) O ∂μ_edge)
  exact (twoCopyAdCLM (R : Matrix (Fin m → Fin n) (Fin m → Fin n) ℂ)).integral_comp_comm
    (integrable_twoCopyAd_encodedCost_edge penEdge μ_edge γ O)

/-- Single-layer Case (i) perturbation bound under per-block $\varepsilon$-approximate $2$-designs.
-/
theorem norm_measureTensorTwirl_ceqaoaCaseILayerMeasure_sub_le {m n : ℕ}
    {ν : Fin m → Measure (Matrix.unitaryGroup (Fin n) ℂ)} {ε : ℝ}
    (hν : ∀ b : Fin m, Matrix.IsApproxUnitaryDesign 2 ε (ν b))
    (pen : (Fin m → Fin n) → ℝ) (μ_γ : Measure ℝ) [IsProbabilityMeasure μ_γ]
    (O : Matrix (Fin 2 → Fin m → Fin n) (Fin 2 → Fin m → Fin n) ℂ) :
    ‖Matrix.measureTensorTwirl (ceqaoaCaseILayerMeasure ν pen μ_γ) 2 O -
      Matrix.measureTensorTwirl
        (ceqaoaCaseILayerMeasure (fun _ ↦ TauCeti.haarProb (Matrix.unitaryGroup (Fin n) ℂ))
          pen μ_γ) 2 O‖ ≤ (m : ℝ) * (n : ℝ) ^ 4 * ε * ‖O‖ := by
  have : ∀ b, IsProbabilityMeasure (ν b) := fun b ↦
    ((Matrix.isApproxUnitaryDesign_def 2 ε _).mp (hν b)).1
  let Z := ∫ γ : ℝ, twoCopyAd (encodedCostMatrix pen γ) O ∂μ_γ
  have hZ_norm : ‖Z‖ ≤ ‖O‖ :=
    (norm_integral_le_integral_norm _).trans <|
      (integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
        (integrable_const _) (Filter.Eventually.of_forall fun γ ↦
          norm_twoCopyAd_unitary_le (encodedCostMatrix_mem_unitaryGroup pen γ) O)).trans
        (by simp)
  rw [measureTensorTwirl_ceqaoaCaseILayerMeasure, measureTensorTwirl_ceqaoaCaseILayerMeasure,
    ← haarProductBlockMeasure_def]
  have hbase := norm_measureTensorTwirl_productBlockMeasure_sub_le hν Z
  rcases Nat.eq_zero_or_pos m with rfl | hm0
  · simpa using hbase
  · have hε_nn : 0 ≤ ε := ((Matrix.isApproxUnitaryDesign_def 2 ε _).mp (hν ⟨0, hm0⟩)).2.1
    exact hbase.trans (mul_le_mul_of_nonneg_left hZ_norm (by positivity))

/-- Single-layer Case (ii) perturbation bound under per-block $\varepsilon$-approximate $2$-designs.
-/
theorem norm_measureTensorTwirl_ceqaoaCaseIILayerMeasure_sub_le {m n : ℕ} {E : Type*}
    [MeasurableSpace E] [MeasurableSingletonClass E] [Countable E]
    {ν : Fin m → Measure (Matrix.unitaryGroup (Fin n) ℂ)} {ε : ℝ}
    (hν : ∀ b : Fin m, Matrix.IsApproxUnitaryDesign 2 ε (ν b))
    (penEdge : E → (Fin m → Fin n) → ℝ) (μ_edge : Measure E) [IsProbabilityMeasure μ_edge]
    (γ : ℝ) (O : Matrix (Fin 2 → Fin m → Fin n) (Fin 2 → Fin m → Fin n) ℂ) :
    ‖Matrix.measureTensorTwirl (ceqaoaCaseIILayerMeasure ν penEdge μ_edge γ) 2 O -
      Matrix.measureTensorTwirl
        (ceqaoaCaseIILayerMeasure (fun _ ↦ TauCeti.haarProb (Matrix.unitaryGroup (Fin n) ℂ))
          penEdge μ_edge γ) 2 O‖ ≤ (m : ℝ) * (n : ℝ) ^ 4 * ε * ‖O‖ := by
  have : ∀ b, IsProbabilityMeasure (ν b) := fun b ↦
    ((Matrix.isApproxUnitaryDesign_def 2 ε _).mp (hν b)).1
  let Z := ∫ e : E, twoCopyAd (encodedCostMatrix (penEdge e) γ) O ∂μ_edge
  have hZ_norm : ‖Z‖ ≤ ‖O‖ :=
    (norm_integral_le_integral_norm _).trans <|
      (integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
        (integrable_const _) (Filter.Eventually.of_forall fun e ↦
          norm_twoCopyAd_unitary_le (encodedCostMatrix_mem_unitaryGroup (penEdge e) γ) O)).trans
        (by simp)
  rw [measureTensorTwirl_ceqaoaCaseIILayerMeasure, measureTensorTwirl_ceqaoaCaseIILayerMeasure,
    ← haarProductBlockMeasure_def]
  have hbase := norm_measureTensorTwirl_productBlockMeasure_sub_le hν Z
  rcases Nat.eq_zero_or_pos m with rfl | hm0
  · simpa using hbase
  · have hε_nn : 0 ≤ ε := ((Matrix.isApproxUnitaryDesign_def 2 ε _).mp (hν ⟨0, hm0⟩)).2.1
    exact hbase.trans (mul_le_mul_of_nonneg_left hZ_norm (by positivity))

end LayerFactorization

/-! ### 2. Two-step contraction reduction and interaction-graph walk rigidity -/

section WalkRigidity

private lemma false_of_ideal_two_step_norm_eq {m n : ℕ} {A : Type*} [MeasurableSpace A]
    (μ_A : Measure A) [IsProbabilityMeasure μ_A]
    (D : A → Matrix (Fin m → Fin n) (Fin m → Fin n) ℂ)
    (hD_unit : ∀ a, D a ∈ Matrix.unitaryGroup (Fin m → Fin n) ℂ)
    (layer : Measure (Matrix.unitaryGroup (Fin m → Fin n) ℂ)) [IsProbabilityMeasure layer]
    (htwirl : ∀ O : Matrix (Fin 2 → Fin m → Fin n) (Fin 2 → Fin m → Fin n) ℂ,
      Matrix.measureTensorTwirl layer 2 O =
        Matrix.measureTensorTwirl (haarProductBlockMeasure m n) 2 (∫ a, twoCopyAd (D a) O ∂μ_A))
    (hint : ∀ O : Matrix (Fin 2 → Fin m → Fin n) (Fin 2 → Fin m → Fin n) ℂ,
      Integrable (fun a ↦ twoCopyAd (D a) O) μ_A)
    (pen : (Fin m → Fin n) → ℝ) (hconn : (blockInteractionGraph pen).Connected)
    (hrigid : ∀ (Y Z : Matrix (Fin 2 → Fin m → Fin n) (Fin 2 → Fin m → Fin n) ℂ)
      (c d : (Fin m → Bool) → ℂ),
      Y = (∑ η : Fin m → Bool, c η • blockSwapBasis η) →
      Z = (∑ η : Fin m → Bool, d η • blockSwapBasis η) →
      (∀ᵐ a ∂μ_A, twoCopyAd (D a) Y = Z) →
      ∀ b b' : Fin m, (blockInteractionGraph pen).Adj b b' →
        ∀ η : Fin m → Bool, η b ≠ η b' → c η = 0)
    {X : Matrix (Fin 2 → Fin m → Fin n) (Fin 2 → Fin m → Fin n) ℂ}
    (hX0 : X ≠ 0) (hX_haar : Matrix.haarTensorTwirl 2 X = 0)
    (hnorm : frobeniusNorm (Matrix.measureTensorTwirl (iteratedCircuitMeasure layer 2) 2 X) =
      frobeniusNorm X) : False := by
  let diagTwirl (O : Matrix (Fin 2 → Fin m → Fin n) (Fin 2 → Fin m → Fin n) ℂ) :=
    ∫ a : A, twoCopyAd (D a) O ∂μ_A
  have hdiag_le : ∀ O, frobeniusNorm (diagTwirl O) ≤ frobeniusNorm O := fun O ↦ by
    refine (frobeniusNorm_integral_le (hint O)).trans ?_
    have hconst : (fun a ↦ frobeniusNorm (twoCopyAd (D a) O)) = fun _ ↦ frobeniusNorm O :=
      funext fun a ↦ frobeniusNorm_twoCopyAd (hD_unit a) O
    rw [hconst, integral_const, smul_eq_mul, probReal_univ, one_mul]
  let Y := Matrix.measureTensorTwirl layer 2 X
  let Z := Matrix.measureTensorTwirl layer 2 Y
  have hZ_eq : Matrix.measureTensorTwirl (iteratedCircuitMeasure layer 2) 2 X = Z := by
    rw [measureTensorTwirl_iteratedCircuitMeasure_succ,
      measureTensorTwirl_iteratedCircuitMeasure_succ,
      measureTensorTwirl_iteratedCircuitMeasure_zero]
  rw [hZ_eq] at hnorm
  have hY_le : frobeniusNorm Y ≤ frobeniusNorm X := by
    dsimp only [Y]; rw [htwirl X]
    exact (frobeniusNorm_measureTensorTwirl_le _ 2 _).trans (hdiag_le X)
  have hZ_le_diagY : frobeniusNorm Z ≤ frobeniusNorm (diagTwirl Y) := by
    dsimp only [Z]; rw [htwirl Y]; exact frobeniusNorm_measureTensorTwirl_le _ 2 _
  have hZ_le_Y : frobeniusNorm Z ≤ frobeniusNorm Y := hZ_le_diagY.trans (hdiag_le Y)
  have hY_norm : frobeniusNorm Y = frobeniusNorm X := le_antisymm hY_le (hnorm ▸ hZ_le_Y)
  have hdiagY_norm : frobeniusNorm (diagTwirl Y) = frobeniusNorm Y :=
    le_antisymm (hdiag_le Y) ((hnorm.trans hY_norm.symm) ▸ hZ_le_diagY)
  have hZ_haar_eq : frobeniusNorm Z = frobeniusNorm (diagTwirl Y) := by
    rw [hnorm, ← hY_norm, hdiagY_norm]
  have hY_ne : Y ≠ 0 := frobeniusNorm_pos_iff.mp (hY_norm ▸ frobeniusNorm_pos_iff.mpr hX0)
  have hY_haar : Matrix.haarTensorTwirl 2 Y = 0 := by
    dsimp only [Y]; rw [haarTensorTwirl_measureTensorTwirl, hX_haar]
  have hdiagY_eq_Z : diagTwirl Y = Z := by
    have hpyth := frobeniusNorm_sq_eq_haarProductBlockMeasure_add_sub m n (diagTwirl Y)
    have htw_eq : Matrix.measureTensorTwirl (haarProductBlockMeasure m n) 2 (diagTwirl Y) = Z :=
      (htwirl Y).symm
    rw [htw_eq, hZ_haar_eq] at hpyth
    have hsq0 : frobeniusNorm (diagTwirl Y - Z) = 0 := by
      nlinarith [frobeniusNorm_nonneg (diagTwirl Y - Z)]
    exact sub_eq_zero.mp (frobeniusNorm_eq_zero_iff.mp hsq0)
  have hae_Z : ∀ᵐ a ∂μ_A, twoCopyAd (D a) Y = Z := by
    let r := frobeniusNorm Y
    have hr : 0 < r := frobeniusNorm_pos_iff.mpr hY_ne
    have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
    let Y₁ := ((r : ℂ)⁻¹) • Y
    have hf_int : Integrable (fun a ↦ twoCopyAd (D a) Y₁) μ_A := hint Y₁
    have hle₁ : ∀ᵐ a ∂μ_A, frobeniusNorm (twoCopyAd (D a) Y₁) ≤ 1 :=
      Filter.Eventually.of_forall fun a ↦ by
        rw [frobeniusNorm_twoCopyAd (hD_unit a), frobeniusNorm_smul, norm_inv, Complex.norm_real,
          Real.norm_of_nonneg hr.le, inv_mul_cancel₀ hr.ne']
    have hmean_eq : ∫ a, twoCopyAd (D a) Y₁ ∂μ_A = ((r : ℂ)⁻¹) • diagTwirl Y := by
      have hfn : (fun a ↦ twoCopyAd (D a) Y₁) = fun a ↦ ((r : ℂ)⁻¹) • twoCopyAd (D a) Y :=
        funext fun a ↦ twoCopyAd_smul (D a) _ Y
      rw [hfn, integral_smul]
    have hnorm₁ : frobeniusNorm (∫ a, twoCopyAd (D a) Y₁ ∂μ_A) = 1 := by
      rw [hmean_eq, frobeniusNorm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hr.le]
      rw [hdiagY_norm, inv_mul_cancel₀ hr.ne']
    have hae₁ := eq_integral_ae_of_frobeniusNorm_integral_eq_one hf_int hle₁ hnorm₁
    filter_upwards [hae₁] with a ha
    have hsc := congrArg ((r : ℂ) • ·) ha
    rw [hmean_eq, smul_smul, mul_inv_cancel₀ hrC, one_smul, hdiagY_eq_Z] at hsc
    simpa only [Y₁, twoCopyAd_smul, smul_smul, mul_inv_cancel₀ hrC, one_smul] using hsc
  have hY_TwH : Y = Matrix.measureTensorTwirl (haarProductBlockMeasure m n) 2 (diagTwirl X) :=
    htwirl X
  have hZ_TwH : Z = Matrix.measureTensorTwirl (haarProductBlockMeasure m n) 2 (diagTwirl Y) :=
    htwirl Y
  obtain ⟨c, hc⟩ := exists_coeffs_measureTensorTwirl_haarProductBlockMeasure (diagTwirl X)
  obtain ⟨d, hd⟩ := exists_coeffs_measureTensorTwirl_haarProductBlockMeasure (diagTwirl Y)
  rw [← hY_TwH] at hc
  rw [← hZ_TwH] at hd
  have hedge := hrigid Y Z c d hc hd hae_Z
  have hwalk : ∀ {u v : Fin m}, (blockInteractionGraph pen).Walk u v →
      ∀ η : Fin m → Bool, c η ≠ 0 → η u = η v := by
    intro u v w η hcη
    induction w with
    | nil => rfl
    | @cons u x v hadj w' ih =>
      by_contra hne
      have hne' : η u ≠ η x := fun heq ↦ hne (heq.trans ih)
      exact hcη (hedge u x hadj η hne')
  obtain ⟨b₀⟩ := hconn.nonempty
  have hconst : ∀ η : Fin m → Bool, c η ≠ 0 → (η = fun _ ↦ false) ∨ (η = fun _ ↦ true) := by
    intro η hcη
    have hall : ∀ b : Fin m, η b = η b₀ := fun b ↦ by
      obtain ⟨w⟩ := hconn b b₀
      exact hwalk w η hcη
    cases h0 : η b₀
    · exact Or.inl (funext fun b ↦ (hall b).trans h0)
    · exact Or.inr (funext fun b ↦ (hall b).trans h0)
  have hY_span : Y = c (fun _ ↦ false) • (1 : Matrix (Fin 2 → Fin m → Fin n) _ ℂ) +
      c (fun _ ↦ true) • Matrix.swapTensor (Fin m → Fin n) := by
    rw [hc]
    have hsub : (Finset.univ : Finset (Fin m → Bool)).filter (fun η ↦ c η ≠ 0) ⊆
        {fun _ ↦ false, fun _ ↦ true} := by
      intro η hη
      rcases hconst η (Finset.mem_filter.mp hη).2 with rfl | rfl <;> simp
    have hzero : ∀ η ∈ ({fun _ ↦ false, fun _ ↦ true} : Finset (Fin m → Bool)),
        η ∉ Finset.univ.filter (fun η ↦ c η ≠ 0) → c η • blockSwapBasis (n := n) η = 0 := by
      intro η _ hnot
      have h0 : c η = 0 := by
        by_contra hne; exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
      simp [h0]
    have hsum_f : ∑ η : Fin m → Bool, c η • blockSwapBasis (n := n) η =
        ∑ η ∈ Finset.univ.filter (fun η ↦ c η ≠ 0), c η • blockSwapBasis (n := n) η := by
      symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun η _ hnot ↦ ?_
      have h0 : c η = 0 := by
        by_contra hne; exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
      simp [h0]
    have hpair_ne : (fun _ : Fin m ↦ false) ≠ (fun _ : Fin m ↦ true) := fun h ↦ by
      simpa using congrFun h b₀
    rw [hsum_f, Finset.sum_subset hsub hzero, Finset.sum_pair hpair_ne,
      blockSwapBasis_def, blockSwapBasis_def]
    simp [twoCopyBlockKronecker_one, twoCopyBlockKronecker_swapTensor]
  have hY_comm : ∀ U : Matrix.unitaryGroup (Fin m → Fin n) ℂ,
      Matrix.piKronecker (fun _ : Fin 2 ↦ (U : Matrix (Fin m → Fin n) (Fin m → Fin n) ℂ)) * Y =
        Y * Matrix.piKronecker (fun _ : Fin 2 ↦ (U : Matrix (Fin m → Fin n) (Fin m → Fin n) ℂ)) :=
    (Matrix.commute_forall_unitaryGroup_two_iff).mpr ⟨c (fun _ ↦ false), c (fun _ ↦ true), hY_span⟩
  have hY_haar_self : Matrix.haarTensorTwirl 2 Y = Y := by
    rw [Matrix.haarTensorTwirl_def]
    have hfn : (fun U : Matrix.unitaryGroup (Fin m → Fin n) ℂ ↦
        Matrix.piKronecker (fun _ : Fin 2 ↦ (U : Matrix (Fin m → Fin n) (Fin m → Fin n) ℂ)) * Y *
          (Matrix.piKronecker (fun _ : Fin 2 ↦ (U : Matrix (Fin m → Fin n) (Fin m → Fin n) ℂ)))ᴴ) =
        fun _ ↦ Y := funext fun U ↦ by
      rw [hY_comm U, Matrix.mul_assoc, Matrix.piKronecker_conjTranspose, Matrix.piKronecker_mul]
      have hUU : (U : Matrix (Fin m → Fin n) (Fin m → Fin n) ℂ) *
          (U : Matrix (Fin m → Fin n) (Fin m → Fin n) ℂ)ᴴ = 1 :=
        Matrix.mem_unitaryGroup_iff.mp U.2
      simp [hUU]
    rw [hfn, integral_const, probReal_univ, one_smul]
  rw [hY_haar] at hY_haar_self
  exact hY_ne hY_haar_self.symm

end WalkRigidity

/-! ### 3. Case (i): pairwise penalty with continuous random angles (`\ref{thm:global-2design}`) -/

section CaseIGlobalDesign

private def probeAssignment {m n : ℕ} (b b' : Fin m) (x₀ y₀ z₀ : Fin n) : Fin m → Fin n :=
  Function.update (Function.update (fun _ ↦ z₀) b x₀) b' y₀

private lemma probeAssignment_left {m n : ℕ} {b b' : Fin m} (hbb : b ≠ b') (x₀ y₀ z₀ : Fin n) :
    probeAssignment b b' x₀ y₀ z₀ b = x₀ := by
  simp [probeAssignment, Function.update_of_ne hbb]

private lemma probeAssignment_right {m n : ℕ} (b b' : Fin m) (x₀ y₀ z₀ : Fin n) :
    probeAssignment b b' x₀ y₀ z₀ b' = y₀ := by
  simp [probeAssignment]

private lemma probeAssignment_other {m n : ℕ} {b b' c : Fin m} (hcb : c ≠ b) (hcb' : c ≠ b')
    (x₀ y₀ z₀ : Fin n) : probeAssignment b b' x₀ y₀ z₀ c = z₀ := by
  simp [probeAssignment, Function.update_of_ne hcb, Function.update_of_ne hcb']

private lemma four_point_pairwise_cross_identity {m n : ℕ} (pen : (Fin m → Fin n) → ℝ)
    (hpair : IsPairwisePenalty pen) {b b' : Fin m} (hbb : b ≠ b')
    (j₁ j₂ k₁ k₂ u₀ u₁ : Fin n) (v₀ v₁ : Fin m → Fin n) :
    (pen (probeAssignment b b' j₁ k₁ u₀) + pen (probeAssignment b b' j₂ k₂ u₁) -
      pen (Function.update (Function.update v₀ b j₁) b' k₂) -
      pen (Function.update (Function.update v₁ b j₂) b' k₁)) +
    (pen (probeAssignment b b' j₂ k₂ u₀) + pen (probeAssignment b b' j₁ k₁ u₁) -
      pen (Function.update (Function.update v₀ b j₂) b' k₁) -
      pen (Function.update (Function.update v₁ b j₁) b' k₂)) -
    ((pen (probeAssignment b b' j₁ k₂ u₀) + pen (probeAssignment b b' j₂ k₁ u₁) -
      pen (Function.update (Function.update v₀ b j₁) b' k₁) -
      pen (Function.update (Function.update v₁ b j₂) b' k₂)) +
    (pen (probeAssignment b b' j₂ k₁ u₀) + pen (probeAssignment b b' j₁ k₂ u₁) -
      pen (Function.update (Function.update v₀ b j₂) b' k₂) -
      pen (Function.update (Function.update v₁ b j₁) b' k₁))) =
    4 * twoBlockCrossDiff pen v₀ b b' j₁ j₂ k₁ k₂ := by
  have h1 := hpair hbb (fun _ ↦ u₀) v₀ j₁ j₂ k₁ k₂
  have h2 := hpair hbb (fun _ ↦ u₁) v₀ j₁ j₂ k₁ k₂
  have h3 := hpair hbb v₁ v₀ j₁ j₂ k₁ k₂
  simp only [twoBlockCrossDiff_def, twoBlockCost_def] at h1 h2 h3
  change _ = 4 * (pen (Function.update (Function.update v₀ b j₁) b' k₁) +
    pen (Function.update (Function.update v₀ b j₂) b' k₂) -
    pen (Function.update (Function.update v₀ b j₁) b' k₂) -
    pen (Function.update (Function.update v₀ b j₂) b' k₁))
  dsimp only [probeAssignment] at h1 h2 h3 ⊢
  linarith

private lemma caseI_edge_rigidity_aux {m n : ℕ} (pen : (Fin m → Fin n) → ℝ)
    (hpair : IsPairwisePenalty pen) {μ_γ : Measure ℝ} [IsProbabilityMeasure μ_γ]
    (hμ_γ : μ_γ ≪ MeasureTheory.volume)
    (Y Z : Matrix (Fin 2 → Fin m → Fin n) (Fin 2 → Fin m → Fin n) ℂ)
    (c d : (Fin m → Bool) → ℂ)
    (hY : Y = ∑ η : Fin m → Bool, c η • blockSwapBasis η)
    (_hZ : Z = ∑ η : Fin m → Bool, d η • blockSwapBasis η)
    (hae : ∀ᵐ γ ∂μ_γ, twoCopyAd (encodedCostMatrix pen γ) Y = Z)
    {b b' : Fin m} (hbb : b ≠ b') {z₀ : Fin m → Fin n} {j₁ j₂ k₁ k₂ : Fin n}
    (hdiff : twoBlockCost pen z₀ b b' j₁ k₁ + twoBlockCost pen z₀ b b' j₂ k₂ ≠
      twoBlockCost pen z₀ b b' j₁ k₂ + twoBlockCost pen z₀ b b' j₂ k₁)
    (η₀ : Fin m → Bool) (hηb : η₀ b = false) (hηb' : η₀ b' = true) : c η₀ = 0 := by
  have hjne : j₁ ≠ j₂ := fun hj ↦ by subst hj; exact hdiff (by ring)
  have hkne : k₁ ≠ k₂ := fun hk ↦ by subst hk; exact hdiff (by ring)
  have hae_diag : ∀ᵐ (γ : ℝ) ∂μ_γ, twoCopyAd (Matrix.diagonal fun z ↦
      Complex.exp (-Complex.I * (γ : ℂ) * (pen z : ℂ))) Y = Z := by
    filter_upwards [hae] with γ hγ; rwa [encodedCostMatrix_def] at hγ
  obtain ⟨_, hall_γ⟩ := twoCopyAd_diag_ae_eq_const hμ_γ pen hae_diag
  let u₀ : Fin n := j₁; let u₁ : Fin n := j₂
  let v₀ : Fin m → Fin n := fun x ↦ if η₀ x then u₁ else u₀
  let v₁ : Fin m → Fin n := fun x ↦ if η₀ x then u₀ else u₁
  have hprobe : ∀ (x₀ x₁ y₀ y₁ : Fin n), x₀ ≠ x₁ → y₀ ≠ y₁ →
      let σ : Fin 2 → Fin m → Fin n := fun r ↦
        if r = 0 then probeAssignment b b' x₀ y₀ u₀ else probeAssignment b b' x₁ y₁ u₁
      let τ : Fin 2 → Fin m → Fin n := fun r ↦
        if r = 0 then Function.update (Function.update v₀ b x₀) b' y₁
        else Function.update (Function.update v₁ b x₁) b' y₀
      Y σ τ = c η₀ ∧
      (pen (σ 0) + pen (σ 1) - pen (τ 0) - pen (τ 1) = 0 ∨ c η₀ = 0) := by
    intro x₀ x₁ y₀ y₁ hx hy σ τ
    have hbasis : ∀ η : Fin m → Bool,
        blockSwapBasis (n := n) η σ τ = if η = η₀ then 1 else 0 := fun η ↦ by
      rw [blockSwapBasis_apply]
      by_cases hη : η = η₀
      · subst hη; simp only [↓reduceIte]
        refine Finset.prod_eq_one fun a _ ↦ ?_
        by_cases hab : a = b
        · subst hab
          simp [σ, τ, hηb, probeAssignment_left hbb, Function.update_of_ne hbb]
        · by_cases hab' : a = b'
          · subst hab'
            simp [σ, τ, hηb', probeAssignment_right]
          · simp only [σ, τ, ↓reduceIte, one_ne_zero, probeAssignment_other hab hab',
              Function.update_of_ne hab, Function.update_of_ne hab', v₀, v₁]
            cases η a <;> simp
      · obtain ⟨a, ha⟩ : ∃ a, η a ≠ η₀ a := by
          by_contra hall; push Not at hall; exact hη (funext hall)
        simp only [hη, ↓reduceIte]
        refine Finset.prod_eq_zero (Finset.mem_univ a) ?_
        by_cases hab : a = b
        · subst hab
          have htrue : η a = true := by cases h : η a <;> simp_all
          simp [σ, τ, htrue, probeAssignment_left hbb, Function.update_of_ne hbb, hx, hx.symm]
        · by_cases hab' : a = b'
          · subst hab'
            have hfalse : η a = false := by cases h : η a <;> simp_all
            simp [σ, τ, hfalse, probeAssignment_right, hy, hy.symm]
          · simp only [σ, τ, ↓reduceIte, one_ne_zero, probeAssignment_other hab hab',
              Function.update_of_ne hab, Function.update_of_ne hab', v₀, v₁]
            cases h1 : η a <;> cases h2 : η₀ a
            · exact (ha (h1.trans h2.symm)).elim
            · simp only [Bool.false_eq_true, ↓reduceIte, ite_eq_right_iff, one_ne_zero]
              exact fun h ↦ hjne h.1
            · simp only [Bool.false_eq_true, ↓reduceIte, ite_eq_right_iff, one_ne_zero]
              exact fun h ↦ hjne h.1
            · exact (ha (h1.trans h2.symm)).elim
    have hY_eq : Y σ τ = c η₀ := by
      rw [hY, Matrix.sum_apply]
      simp only [Matrix.smul_apply, hbasis, smul_eq_mul, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    refine ⟨hY_eq, ?_⟩
    by_cases hc0 : c η₀ = 0
    · exact Or.inr hc0
    · left
      by_contra hne
      have hae_bad : ∀ᵐ (γ : ℝ) ∂μ_γ,
          Complex.exp (-Complex.I * (γ : ℂ) *
            ((pen (σ 0) + pen (σ 1) - pen (τ 0) - pen (τ 1) : ℝ) : ℂ)) * c η₀ = c η₀ :=
        hae_diag.mono fun γ _ ↦ by
          have hγ := congrFun (congrFun (hall_γ γ) σ) τ
          rwa [twoCopyAd_diag, hY_eq] at hγ
      exact hc0 (eq_zero_of_ae_exp_mul_eq_const hμ_γ hne hae_bad)
  by_contra hc0
  have hP11 := ((hprobe j₁ j₂ k₁ k₂ hjne hkne).2).resolve_right hc0
  have hP22 := ((hprobe j₂ j₁ k₂ k₁ hjne.symm hkne.symm).2).resolve_right hc0
  have hP12 := ((hprobe j₁ j₂ k₂ k₁ hjne hkne.symm).2).resolve_right hc0
  have hP21 := ((hprobe j₂ j₁ k₁ k₂ hjne.symm hkne).2).resolve_right hc0
  have hid := four_point_pairwise_cross_identity pen hpair hbb j₁ j₂ k₁ k₂ u₀ u₁ v₀ v₁
  simp only [↓reduceIte, one_ne_zero] at hP11 hP22 hP12 hP21
  have hdiff0 : twoBlockCrossDiff pen v₀ b b' j₁ j₂ k₁ k₂ = 0 := by linarith
  have heq := hpair hbb z₀ v₀ j₁ j₂ k₁ k₂
  rw [hdiff0, twoBlockCrossDiff_def] at heq
  exact hdiff (by linarith)

private lemma caseI_edge_rigidity {m n : ℕ} (pen : (Fin m → Fin n) → ℝ)
    (hpair : IsPairwisePenalty pen) {μ_γ : Measure ℝ} [IsProbabilityMeasure μ_γ]
    (hμ_γ : μ_γ ≪ MeasureTheory.volume)
    (Y Z : Matrix (Fin 2 → Fin m → Fin n) (Fin 2 → Fin m → Fin n) ℂ)
    (c d : (Fin m → Bool) → ℂ)
    (hY : Y = ∑ η : Fin m → Bool, c η • blockSwapBasis η)
    (hZ : Z = ∑ η : Fin m → Bool, d η • blockSwapBasis η)
    (hae : ∀ᵐ γ ∂μ_γ, twoCopyAd (encodedCostMatrix pen γ) Y = Z)
    (b b' : Fin m) (hadj : (blockInteractionGraph pen).Adj b b')
    (η₀ : Fin m → Bool) (hη : η₀ b ≠ η₀ b') : c η₀ = 0 := by
  rw [blockInteractionGraph_adj] at hadj
  rcases hadj with ⟨hbb, z₀, j₁, j₂, k₁, k₂, hdiff⟩
  cases hb : η₀ b <;> cases hb' : η₀ b'
  · exact (hη (hb.trans hb'.symm)).elim
  · exact caseI_edge_rigidity_aux pen hpair hμ_γ Y Z c d hY hZ hae hbb hdiff η₀ hb hb'
  · have hdiff_symm : twoBlockCost pen z₀ b' b k₁ j₁ + twoBlockCost pen z₀ b' b k₂ j₂ ≠
        twoBlockCost pen z₀ b' b k₁ j₂ + twoBlockCost pen z₀ b' b k₂ j₁ := by
      simp only [twoBlockCost_def, Function.update_comm hbb.symm]
      simp only [twoBlockCost_def] at hdiff
      intro heq; exact hdiff (by linarith)
    exact caseI_edge_rigidity_aux pen hpair hμ_γ Y Z c d hY hZ hae hbb.symm hdiff_symm η₀ hb' hb
  · exact (hη (hb.trans hb'.symm)).elim

/-- **Theorem `\ref{thm:global-2design}` Case (i) spectral gap (qualitative, pairwise-repaired)**:
for any pairwise penalty `pen` (`IsPairwisePenalty`, required by Errata Item 6) with connected
block-interaction graph and any continuous phase law $\mu_\gamma \ll \mathrm{Lebesgue}$, the
two-step ideal layer has strictly positive moment-operator gap $\Delta_2 > 0$ (without a uniform
$\mathrm{poly}(m, n)$ lower bound on $\Delta_2$ across arbitrary $\mu_\gamma$). -/
theorem momentOperatorGap_pos_ceqaoaCaseI {m n : ℕ} (pen : (Fin m → Fin n) → ℝ)
    (hpair : IsPairwisePenalty pen) (hconn : (blockInteractionGraph pen).Connected)
    (μ_γ : Measure ℝ) [IsProbabilityMeasure μ_γ] (hμ_γ : μ_γ ≪ MeasureTheory.volume) :
    let νH : Fin m → Measure (Matrix.unitaryGroup (Fin n) ℂ) :=
      fun _ ↦ TauCeti.haarProb (Matrix.unitaryGroup (Fin n) ℂ)
    0 < momentOperatorGap (iteratedCircuitMeasure (ceqaoaCaseILayerMeasure νH pen μ_γ) 2) := by
  intro νH
  let ideal := ceqaoaCaseILayerMeasure νH pen μ_γ
  let ideal2 := iteratedCircuitMeasure ideal 2
  refine (momentOperatorGap_pos_of_strict_contraction ideal2 fun X hX0 hX_haar ↦ ?_).2
  have hle := frobeniusNorm_measureTensorTwirl_le ideal2 2 X
  refine lt_of_le_of_ne hle fun heq ↦ ?_
  have hfac : ∀ O, Matrix.measureTensorTwirl ideal 2 O =
      Matrix.measureTensorTwirl (haarProductBlockMeasure m n) 2
        (∫ γ, twoCopyAd (encodedCostMatrix pen γ) O ∂μ_γ) := fun O ↦ by
    dsimp [ideal]; rw [measureTensorTwirl_ceqaoaCaseILayerMeasure, haarProductBlockMeasure_def]
  exact false_of_ideal_two_step_norm_eq μ_γ (fun γ ↦ encodedCostMatrix pen γ)
    (fun γ ↦ encodedCostMatrix_mem_unitaryGroup pen γ) ideal hfac
    (fun O ↦ integrable_twoCopyAd_encodedCost pen μ_γ O) pen hconn
    (fun Y Z c d hY hZ hae b b' hadj η₀ hη ↦
      caseI_edge_rigidity pen hpair hμ_γ Y Z c d hY hZ hae b b' hadj η₀ hη)
    hX0 hX_haar heq

/-- **Theorem `\ref{thm:global-2design}` Case (i) (modular design version, qualitative)**: if
per-block random unitaries $\nu_b$ are $\varepsilon$-approximate unitary $2$-designs with
$2 K m n^4 \varepsilon \le \varepsilon_{\mathrm{glob}} / 2$ at depth
$K \ge \lceil \Delta_2^{-1} \log(2 n^m / \varepsilon_{\mathrm{glob}}) \rceil$, then depth-$2K$
layers form an $\varepsilon_{\mathrm{glob}}$-approximate unitary $2$-design on $U(n^m)$ (fixed
$(m, n)$ qualitative depth bound; uniform $\mathrm{poly}(m, n)$ scaling requires lower/width bounds
on $\mu_\gamma$). -/
theorem isApproxUnitaryDesign_ceqaoaCaseILayerMeasure {m n : ℕ} (hn : 0 < n)
    (pen : (Fin m → Fin n) → ℝ) (hpair : IsPairwisePenalty pen)
    (hconn : (blockInteractionGraph pen).Connected) (μ_γ : Measure ℝ) [IsProbabilityMeasure μ_γ]
    (hμ_γ : μ_γ ≪ MeasureTheory.volume)
    {ν : Fin m → Measure (Matrix.unitaryGroup (Fin n) ℂ)} {ε εGlob : ℝ}
    (hν : ∀ b : Fin m, Matrix.IsApproxUnitaryDesign 2 ε (ν b)) (hεGlob : 0 < εGlob) {K : ℕ}
    (hK : Nat.ceil ((momentOperatorGap (iteratedCircuitMeasure
      (ceqaoaCaseILayerMeasure (fun _ ↦ TauCeti.haarProb (Matrix.unitaryGroup (Fin n) ℂ))
        pen μ_γ) 2))⁻¹ * Real.log (2 * (n : ℝ) ^ m / εGlob)) ≤ K)
    (hpert : ((2 * K : ℕ) : ℝ) * ((m : ℝ) * (n : ℝ) ^ 4 * ε) ≤ εGlob / 2) :
    Matrix.IsApproxUnitaryDesign 2 εGlob
      (iteratedCircuitMeasure (ceqaoaCaseILayerMeasure ν pen μ_γ) (2 * K)) := by
  have : Nonempty (Fin m → Fin n) := ⟨fun _ ↦ ⟨0, hn⟩⟩
  have : ∀ b, IsProbabilityMeasure (ν b) := fun b ↦
    ((Matrix.isApproxUnitaryDesign_def 2 ε _).mp (hν b)).1
  have hε_nn : 0 ≤ ε := by
    obtain ⟨b₀⟩ := hconn.nonempty
    exact ((Matrix.isApproxUnitaryDesign_def 2 ε _).mp (hν b₀)).2.1
  have hgap := momentOperatorGap_pos_ceqaoaCaseI pen hpair hconn μ_γ hμ_γ
  have hcard : (Fintype.card (Fin m → Fin n) : ℝ) = (n : ℝ) ^ m := by simp
  refine isApproxUnitaryDesign_iteratedCircuitMeasure_of_two_step_gap
    (ceqaoaCaseILayerMeasure ν pen μ_γ) _ hεGlob (by positivity) hgap
    (fun O ↦ norm_measureTensorTwirl_ceqaoaCaseILayerMeasure_sub_le hν pen μ_γ O)
    (by simpa [hcard] using hK) hpert

/-- **Theorem `\ref{thm:global-2design}` Case (i) (end-to-end, qualitative finite depth)**: for
$n \ge 2$, any pairwise connected penalty `pen` (`IsPairwisePenalty`), and any continuous densities
$\rho_{\mathrm{loc}}, \rho_\gamma$ on $\mathbb{R}$, alternating per-block XY + $Z_k$ random-pulse
subcircuits with $e^{-i\gamma H_{\mathrm{pen}}}$ produces a global
$\varepsilon_{\mathrm{glob}}$-approximate unitary $2$-design on $U(n^m)$ at finite depth (without
uniform $\mathrm{poly}(m, n)$ scaling; see `GlobalTwoDesignCounterexamples`). -/
theorem exists_depth_isApproxUnitaryDesign_case_i {m n : ℕ} (hn : 2 ≤ n)
    (pen : (Fin m → Fin n) → ℝ) (hpair : IsPairwisePenalty pen)
    (hconn : (blockInteractionGraph pen).Connected) (k : Fin m → Fin n)
    (ρ_loc ρ_γ : ℝ → ℝ≥0∞)
    [IsProbabilityMeasure (MeasureTheory.volume.withDensity ρ_loc)]
    [IsProbabilityMeasure (MeasureTheory.volume.withDensity ρ_γ)]
    {εGlob : ℝ} (hεGlob : 0 < εGlob) :
    ∃ L_loc L_glob : ℕ, Matrix.IsApproxUnitaryDesign 2 εGlob
      (iteratedCircuitMeasure (ceqaoaCaseILayerMeasure (fun b ↦ iteratedCircuitMeasure
        (scaledBlockRandomPulseMeasure (pauliZBlockSpectrum n (k b)) qubitPulseScale
          (MeasureTheory.volume.withDensity ρ_loc)) L_loc)
        pen (MeasureTheory.volume.withDensity ρ_γ)) L_glob) := by
  have hn0 : 0 < n := by omega
  obtain ⟨b₀⟩ := hconn.nonempty
  have hm0 : 0 < m := Fin.pos b₀
  let μ_γ := MeasureTheory.volume.withDensity ρ_γ
  have hμ_γ : μ_γ ≪ MeasureTheory.volume := MeasureTheory.withDensity_absolutelyContinuous _ ρ_γ
  let Δ₂ := momentOperatorGap (iteratedCircuitMeasure (ceqaoaCaseILayerMeasure
    (fun _ ↦ TauCeti.haarProb (Matrix.unitaryGroup (Fin n) ℂ)) pen μ_γ) 2)
  have hΔ₂ : 0 < Δ₂ := momentOperatorGap_pos_ceqaoaCaseI pen hpair hconn μ_γ hμ_γ
  let K : ℕ := max 1 (Nat.ceil (Δ₂⁻¹ * Real.log (2 * (n : ℝ) ^ m / εGlob)))
  have hK_pos : 0 < K := lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
  let ε_loc : ℝ := εGlob / (4 * (K : ℝ) * (m : ℝ) * (n : ℝ) ^ 4)
  have hden : 0 < 4 * (K : ℝ) * (m : ℝ) * (n : ℝ) ^ 4 := by positivity
  have hε_loc : 0 < ε_loc := div_pos hεGlob hden
  let gapBlock : Fin m → ℝ := fun b ↦ momentOperatorGap (scaledBlockRandomPulseMeasure
    (pauliZBlockSpectrum n (k b)) qubitPulseScale (MeasureTheory.volume.withDensity ρ_loc))
  have hgapBlock : ∀ b : Fin m, 0 < gapBlock b := fun b ↦
    (isApproxUnitaryDesign_pauliZ_withDensity hn (k b) ρ_loc).1
  let L_loc : ℕ := Finset.univ.sup fun b : Fin m ↦
    Nat.ceil ((gapBlock b)⁻¹ * Real.log ((n : ℝ) / ε_loc))
  have hν : ∀ b : Fin m, Matrix.IsApproxUnitaryDesign 2 ε_loc (iteratedCircuitMeasure
      (scaledBlockRandomPulseMeasure (pauliZBlockSpectrum n (k b)) qubitPulseScale
        (MeasureTheory.volume.withDensity ρ_loc)) L_loc) := fun b ↦
    (isApproxUnitaryDesign_pauliZ_withDensity hn (k b) ρ_loc).2 hε_loc
      (Finset.le_sup (f := fun b : Fin m ↦ Nat.ceil ((gapBlock b)⁻¹ * Real.log ((n : ℝ) / ε_loc)))
        (Finset.mem_univ b))
  have hpert : ((2 * K : ℕ) : ℝ) * ((m : ℝ) * (n : ℝ) ^ 4 * ε_loc) ≤ εGlob / 2 := by
    have hmul : ((2 * K : ℕ) : ℝ) * ((m : ℝ) * (n : ℝ) ^ 4 * ε_loc) = εGlob / 2 := by
      have hK_ne : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK_pos.ne'
      dsimp only [ε_loc]; push_cast; field_simp [hden.ne', hK_ne]; norm_num
    exact hmul.le
  refine ⟨L_loc, 2 * K, isApproxUnitaryDesign_ceqaoaCaseILayerMeasure hn0 pen hpair hconn
    μ_γ hμ_γ hν hεGlob (le_max_right _ _) hpert⟩

end CaseIGlobalDesign

/-! ### 4. Case (ii): random non-resonant coupled edges at fixed angle (`\ref{thm:global-2design}`)
-/

section CaseIIGlobalDesign

private lemma caseII_edge_rigidity_aux {m n : ℕ} {E : Type*} [MeasurableSpace E]
    {μ_edge : Measure E} (penEdge : E → (Fin m → Fin n) → ℝ) (γ : ℝ)
    (Y Z : Matrix (Fin 2 → Fin m → Fin n) (Fin 2 → Fin m → Fin n) ℂ)
    (c d : (Fin m → Bool) → ℂ)
    (hY : Y = ∑ η : Fin m → Bool, c η • blockSwapBasis η)
    (hZ : Z = ∑ η : Fin m → Bool, d η • blockSwapBasis η)
    (hae : ∀ᵐ e ∂μ_edge, twoCopyAd (encodedCostMatrix (penEdge e) γ) Y = Z)
    {b b' : Fin m} (hbb : b ≠ b') {e : E} (he_supp : μ_edge {e} ≠ 0)
    (he_loc : ∀ z₁ z₂ : Fin m → Fin n, z₁ b = z₂ b → z₁ b' = z₂ b' → penEdge e z₁ = penEdge e z₂)
    {z₀ : Fin m → Fin n} {j₁ j₂ k₁ k₂ : Fin n}
    (hexp : Complex.exp (-Complex.I * (γ : ℂ) *
      (twoBlockCrossDiff (penEdge e) z₀ b b' j₁ j₂ k₁ k₂ : ℂ)) ≠ 1)
    (η₀ : Fin m → Bool) (hηb : η₀ b = false) (hηb' : η₀ b' = true) : c η₀ = 0 := by
  have hjne : j₁ ≠ j₂ := fun hj ↦ hexp (by subst hj; simp [twoBlockCrossDiff_def])
  have hkne : k₁ ≠ k₂ := fun hk ↦ hexp (by subst hk; simp [twoBlockCrossDiff_def])
  have he_eq : twoCopyAd (encodedCostMatrix (penEdge e) γ) Y = Z := by
    by_contra hne
    have hnull : μ_edge {x : E | twoCopyAd (encodedCostMatrix (penEdge e) γ) Y ≠ Z ∧ x = e} = 0 :=
      measure_mono_null (fun x hx ↦ hx.2 ▸ hne) (ae_iff.mp hae)
    have hset : {x : E | twoCopyAd (encodedCostMatrix (penEdge e) γ) Y ≠ Z ∧ x = e} = {e} := by
      ext x; simp [hne]
    rw [hset] at hnull
    exact he_supp hnull
  let u₀ : Fin n := j₁; let u₁ : Fin n := j₂
  let η₀' : Fin m → Bool := Function.update η₀ b' false
  have hη₀_ne : η₀ ≠ η₀' := fun h ↦ by
    have h1 := congrFun h b'; simp [η₀', hηb'] at h1
  let mkPair (c₀ c₁ e₀ e₁ : Fin n) :
      (Fin 2 → Fin m → Fin n) × (Fin 2 → Fin m → Fin n) :=
    (fun r ↦ match r with
      | 0 => Function.update (Function.update (fun _ ↦ u₀) b j₁) b' c₀
      | 1 => Function.update (Function.update (fun _ ↦ u₁) b j₂) b' c₁,
     fun r ↦ match r with
      | 0 => Function.update (Function.update (fun x ↦ if η₀ x then u₁ else u₀) b j₁) b' e₀
      | 1 => Function.update (Function.update (fun x ↦ if η₀ x then u₀ else u₁) b j₂) b' e₁)
  have hEval_Y : ∀ (c₀ c₁ e₀ e₁ : Fin n) (S : Finset (Fin m → Bool)),
      (∀ η : Fin m → Bool, blockSwapBasis (n := n) η (mkPair c₀ c₁ e₀ e₁).1
        (mkPair c₀ c₁ e₀ e₁).2 = if η ∈ S then 1 else 0) →
      Y (mkPair c₀ c₁ e₀ e₁).1 (mkPair c₀ c₁ e₀ e₁).2 = ∑ η ∈ S, c η ∧
      Z (mkPair c₀ c₁ e₀ e₁).1 (mkPair c₀ c₁ e₀ e₁).2 = ∑ η ∈ S, d η := by
    intro c₀ c₁ e₀ e₁ S hS
    refine ⟨?_, ?_⟩
    · rw [hY, Matrix.sum_apply]
      simp only [Matrix.smul_apply, hS, smul_eq_mul, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_mem, Finset.univ_inter]
    · rw [hZ, Matrix.sum_apply]
      simp only [Matrix.smul_apply, hS, smul_eq_mul, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_mem, Finset.univ_inter]
  have hother : ∀ (η : Fin m → Bool) (a : Fin m), a ≠ b → a ≠ b' →
      ((if η a then
        (mkPair u₀ u₀ u₀ u₀).1 0 a = (mkPair u₀ u₀ u₀ u₀).2 1 a ∧
          (mkPair u₀ u₀ u₀ u₀).1 1 a = (mkPair u₀ u₀ u₀ u₀).2 0 a
        else (mkPair u₀ u₀ u₀ u₀).1 0 a = (mkPair u₀ u₀ u₀ u₀).2 0 a ∧
          (mkPair u₀ u₀ u₀ u₀).1 1 a = (mkPair u₀ u₀ u₀ u₀).2 1 a) ↔ η a = η₀ a) := by
    intro η a hab hab'
    simp only [mkPair, Function.update_of_ne hab, Function.update_of_ne hab']
    cases h1 : η a <;> cases h2 : η₀ a
    · simp
    · simp [u₀, u₁, hjne]
    · simp [u₀, u₁, hjne]
    · simp
  have hA_basis : ∀ η : Fin m → Bool,
      blockSwapBasis (n := n) η (mkPair k₁ k₂ k₁ k₂).1 (mkPair k₁ k₂ k₁ k₂).2 =
        if η ∈ ({η₀'} : Finset (Fin m → Bool)) then 1 else 0 := by
    intro η; rw [blockSwapBasis_apply]
    by_cases hη : η = η₀'
    · subst hη; simp only [Finset.mem_singleton, ↓reduceIte]
      refine Finset.prod_eq_one fun a _ ↦ ?_
      by_cases hab : a = b
      · subst hab; simp [mkPair, η₀', hηb, hbb]
      · by_cases hab' : a = b'
        · subst hab'; simp [mkPair, η₀']
        · have ho := (hother (Function.update η₀ b' false) a hab hab').mpr
            (by rw [Function.update_of_ne hab'])
          simp only [mkPair, η₀', Function.update_of_ne hab, Function.update_of_ne hab'] at ho ⊢
          exact ite_eq_left ho
    · simp only [Finset.mem_singleton, hη, ↓reduceIte]
      obtain ⟨a, ha⟩ : ∃ a, η a ≠ η₀' a := by
        by_contra hall; push Not at hall; exact hη (funext hall)
      refine Finset.prod_eq_zero (Finset.mem_univ a) ?_
      by_cases hab : a = b
      · subst hab
        have h1 : η a = true := by cases h : η a <;> simp_all [η₀']
        simp [mkPair, h1, Function.update_of_ne hbb, hjne, hjne.symm]
      · by_cases hab' : a = b'
        · subst hab'
          have h1 : η a = true := by cases h : η a <;> simp_all [η₀']
          simp [mkPair, h1, hkne, hkne.symm]
        · have hne : η a ≠ η₀ a := by dsimp only [η₀'] at ha; rwa [Function.update_of_ne hab'] at ha
          have ho := mt (hother η a hab hab').mp hne
          simp only [mkPair, Function.update_of_ne hab, Function.update_of_ne hab'] at ho ⊢
          exact ite_eq_right ho
  have hB_basis : ∀ η : Fin m → Bool,
      blockSwapBasis (n := n) η (mkPair k₁ k₁ k₁ k₁).1 (mkPair k₁ k₁ k₁ k₁).2 =
        if η ∈ ({η₀, η₀'} : Finset (Fin m → Bool)) then 1 else 0 := by
    intro η; rw [blockSwapBasis_apply]
    by_cases hη : η = η₀ ∨ η = η₀'
    · simp only [Finset.mem_insert, Finset.mem_singleton, hη, ↓reduceIte]
      refine Finset.prod_eq_one fun a _ ↦ ?_
      by_cases hab : a = b
      · subst hab
        have hfa : η a = false := hη.elim (fun h ↦ h ▸ hηb) (fun h ↦ h ▸ by simp [η₀', hηb, hbb])
        simp [mkPair, hfa, Function.update_of_ne hbb]
      · by_cases hab' : a = b'
        · subst hab'; simp [mkPair]
        · have hηa : η a = η₀ a := hη.elim (fun h ↦ h ▸ rfl)
            (fun h ↦ h ▸ by dsimp only [η₀']; rw [Function.update_of_ne hab'])
          have ho := (hother η a hab hab').mpr hηa
          simp only [mkPair, Function.update_of_ne hab, Function.update_of_ne hab'] at ho ⊢
          exact ite_eq_left ho
    · simp only [Finset.mem_insert, Finset.mem_singleton, hη, ↓reduceIte]
      push Not at hη
      obtain ⟨a, ha⟩ : ∃ a, (η a ≠ η₀ a ∧ a ≠ b') ∨ (a = b ∧ η b ≠ false) := by
        by_contra hall
        push Not at hall
        have hrest : ∀ a, a ≠ b' → η a = η₀ a := fun a hab' ↦ by
          by_contra hne; exact hab' ((hall a).1 hne)
        cases h0 : η b'
        · apply hη.2; funext a; by_cases hab' : a = b'
          · subst hab'; simp [η₀', h0]
          · simp [η₀', hab', hrest a hab']
        · apply hη.1; funext a; by_cases hab' : a = b'
          · subst hab'; exact h0.trans hηb'.symm
          · exact hrest a hab'
      rcases ha with ⟨hne, hab'_ne⟩ | ⟨_, hb_ne⟩
      · refine Finset.prod_eq_zero (Finset.mem_univ a) ?_
        by_cases hab : a = b
        · subst hab
          have h1 : η a = true := by cases h : η a <;> simp_all
          simp [mkPair, h1, Function.update_of_ne hbb, hjne, hjne.symm]
        · have ho := mt (hother η a hab hab'_ne).mp hne
          simp only [mkPair, Function.update_of_ne hab, Function.update_of_ne hab'_ne] at ho ⊢
          exact ite_eq_right ho
      · refine Finset.prod_eq_zero (Finset.mem_univ b) ?_
        have h1 : η b = true := by cases h : η b <;> simp_all
        simp [mkPair, h1, Function.update_of_ne hbb, hjne, hjne.symm]
  have hC_basis : ∀ η : Fin m → Bool,
      blockSwapBasis (n := n) η (mkPair k₁ k₂ k₂ k₁).1 (mkPair k₁ k₂ k₂ k₁).2 =
        if η ∈ ({η₀} : Finset (Fin m → Bool)) then 1 else 0 := by
    intro η; rw [blockSwapBasis_apply]
    by_cases hη : η = η₀
    · subst hη; simp only [Finset.mem_singleton, ↓reduceIte]
      refine Finset.prod_eq_one fun a _ ↦ ?_
      by_cases hab : a = b
      · subst hab; simp [mkPair, hηb, Function.update_of_ne hbb]
      · by_cases hab' : a = b'
        · subst hab'; simp [mkPair, hηb']
        · have ho := (hother η a hab hab').mpr rfl
          simp only [mkPair, Function.update_of_ne hab, Function.update_of_ne hab'] at ho ⊢
          exact ite_eq_left ho
    · simp only [Finset.mem_singleton, hη, ↓reduceIte]
      obtain ⟨a, ha⟩ : ∃ a, η a ≠ η₀ a := by
        by_contra hall; push Not at hall; exact hη (funext hall)
      refine Finset.prod_eq_zero (Finset.mem_univ a) ?_
      by_cases hab : a = b
      · subst hab
        have h1 : η a = true := by cases h : η a <;> simp_all
        simp [mkPair, h1, Function.update_of_ne hbb, hjne, hjne.symm]
      · by_cases hab' : a = b'
        · subst hab'
          have h1 : η a = false := by cases h : η a <;> simp_all
          simp [mkPair, h1, hkne, hkne.symm]
        · have ho := mt (hother η a hab hab').mp ha
          simp only [mkPair, Function.update_of_ne hab, Function.update_of_ne hab'] at ho ⊢
          exact ite_eq_right ho
  have hA := hEval_Y k₁ k₂ k₁ k₂ {η₀'} hA_basis
  have hB := hEval_Y k₁ k₁ k₁ k₁ {η₀, η₀'} hB_basis
  have hC := hEval_Y k₁ k₂ k₂ k₁ {η₀} hC_basis
  simp only [Finset.sum_singleton] at hA hC
  simp only [Finset.sum_pair hη₀_ne] at hB
  have hstep_A := congrFun (congrFun he_eq (mkPair k₁ k₂ k₁ k₂).1) (mkPair k₁ k₂ k₁ k₂).2
  have hstep_B := congrFun (congrFun he_eq (mkPair k₁ k₁ k₁ k₁).1) (mkPair k₁ k₁ k₁ k₁).2
  have hstep_C := congrFun (congrFun he_eq (mkPair k₁ k₂ k₂ k₁).1) (mkPair k₁ k₂ k₂ k₁).2
  rw [encodedCostMatrix_def, twoCopyAd_diag, hA.1, hA.2] at hstep_A
  rw [encodedCostMatrix_def, twoCopyAd_diag, hB.1, hB.2] at hstep_B
  rw [encodedCostMatrix_def, twoCopyAd_diag, hC.1, hC.2] at hstep_C
  have hA_p0 : penEdge e ((mkPair k₁ k₂ k₁ k₂).1 0) = penEdge e ((mkPair k₁ k₂ k₁ k₂).2 0) :=
    he_loc _ _ (by simp [mkPair, Function.update_of_ne hbb]) (by simp [mkPair])
  have hA_p1 : penEdge e ((mkPair k₁ k₂ k₁ k₂).1 1) = penEdge e ((mkPair k₁ k₂ k₁ k₂).2 1) :=
    he_loc _ _ (by simp [mkPair, Function.update_of_ne hbb]) (by simp [mkPair])
  have hB_p0 : penEdge e ((mkPair k₁ k₁ k₁ k₁).1 0) = penEdge e ((mkPair k₁ k₁ k₁ k₁).2 0) :=
    he_loc _ _ (by simp [mkPair, Function.update_of_ne hbb]) (by simp [mkPair])
  have hB_p1 : penEdge e ((mkPair k₁ k₁ k₁ k₁).1 1) = penEdge e ((mkPair k₁ k₁ k₁ k₁).2 1) :=
    he_loc _ _ (by simp [mkPair, Function.update_of_ne hbb]) (by simp [mkPair])
  have hcd' : c η₀' = d η₀' := by
    rw [hA_p0, hA_p1] at hstep_A; simpa using hstep_A
  have hcd_sum : c η₀ + c η₀' = d η₀ + d η₀' := by
    rw [hB_p0, hB_p1] at hstep_B; simpa using hstep_B
  have hcd : c η₀ = d η₀ := by linear_combination hcd_sum - hcd'
  have hC_s0 : penEdge e ((mkPair k₁ k₂ k₂ k₁).1 0) = twoBlockCost (penEdge e) z₀ b b' j₁ k₁ :=
    he_loc _ _ (by simp [mkPair, Function.update_of_ne hbb]) (by simp [mkPair])
  have hC_s1 : penEdge e ((mkPair k₁ k₂ k₂ k₁).1 1) = twoBlockCost (penEdge e) z₀ b b' j₂ k₂ :=
    he_loc _ _ (by simp [mkPair, Function.update_of_ne hbb]) (by simp [mkPair])
  have hC_t0 : penEdge e ((mkPair k₁ k₂ k₂ k₁).2 0) = twoBlockCost (penEdge e) z₀ b b' j₁ k₂ :=
    he_loc _ _ (by simp [mkPair, Function.update_of_ne hbb]) (by simp [mkPair])
  have hC_t1 : penEdge e ((mkPair k₁ k₂ k₂ k₁).2 1) = twoBlockCost (penEdge e) z₀ b b' j₂ k₁ :=
    he_loc _ _ (by simp [mkPair, Function.update_of_ne hbb]) (by simp [mkPair])
  rw [hC_s0, hC_s1, hC_t0, hC_t1, ← twoBlockCrossDiff_def, hcd] at hstep_C
  by_contra hc0
  have hd0 : d η₀ ≠ 0 := hcd ▸ hc0
  exact hexp (mul_right_cancel₀ hd0 (by simpa using hstep_C))

private lemma caseII_edge_rigidity {m n : ℕ} {E : Type*} [MeasurableSpace E]
    (pen : (Fin m → Fin n) → ℝ) (penEdge : E → (Fin m → Fin n) → ℝ)
    {μ_edge : Measure E} (γ : ℝ)
    (hfull : ∀ b b' : Fin m, (blockInteractionGraph pen).Adj b b' →
      ∃ e : E, μ_edge {e} ≠ 0 ∧
        (∀ z₁ z₂ : Fin m → Fin n, z₁ b = z₂ b → z₁ b' = z₂ b' → penEdge e z₁ = penEdge e z₂) ∧
        ∃ z₀ : Fin m → Fin n, 1 < operatorSchmidtRank (twoQuditDiagGate (penEdge e) z₀ b b' γ))
    (Y Z : Matrix (Fin 2 → Fin m → Fin n) (Fin 2 → Fin m → Fin n) ℂ)
    (c d : (Fin m → Bool) → ℂ)
    (hY : Y = ∑ η : Fin m → Bool, c η • blockSwapBasis η)
    (hZ : Z = ∑ η : Fin m → Bool, d η • blockSwapBasis η)
    (hae : ∀ᵐ e ∂μ_edge, twoCopyAd (encodedCostMatrix (penEdge e) γ) Y = Z)
    (b b' : Fin m) (hadj : (blockInteractionGraph pen).Adj b b')
    (η₀ : Fin m → Bool) (hη : η₀ b ≠ η₀ b') : c η₀ = 0 := by
  have hbb : b ≠ b' := ((blockInteractionGraph_adj pen b b').mp hadj).1
  obtain ⟨e, he_supp, he_loc, z₀, hrank⟩ := hfull b b' hadj
  have hpos : 0 < n := Fin.pos (z₀ b)
  obtain ⟨j₁, j₂, k₁, k₂, hexp⟩ :=
    (one_lt_operatorSchmidtRank_twoQuditDiagGate_iff_exists_exp_ne_one
      hpos (penEdge e) z₀ b b' γ).mp hrank
  cases hb : η₀ b <;> cases hb' : η₀ b'
  · exact (hη (hb.trans hb'.symm)).elim
  · exact caseII_edge_rigidity_aux penEdge γ Y Z c d hY hZ hae hbb he_supp he_loc hexp η₀ hb hb'
  · have he_loc' : ∀ z₁ z₂ : Fin m → Fin n,
        z₁ b' = z₂ b' → z₁ b = z₂ b → penEdge e z₁ = penEdge e z₂ := fun z₁ z₂ h1 h2 ↦
      he_loc z₁ z₂ h2 h1
    have hdiff_symm : twoBlockCrossDiff (penEdge e) z₀ b' b k₁ k₂ j₁ j₂ =
        twoBlockCrossDiff (penEdge e) z₀ b b' j₁ j₂ k₁ k₂ := by
      simp only [twoBlockCrossDiff_def, twoBlockCost_def, Function.update_comm hbb.symm]; ring
    have hexp' : Complex.exp (-Complex.I * (γ : ℂ) *
        (twoBlockCrossDiff (penEdge e) z₀ b' b k₁ k₂ j₁ j₂ : ℂ)) ≠ 1 := by
      rwa [hdiff_symm]
    exact caseII_edge_rigidity_aux penEdge γ Y Z c d hY hZ hae hbb.symm he_supp he_loc' hexp'
      η₀ hb' hb
  · exact (hη (hb.trans hb'.symm)).elim

/-- **Theorem `\ref{thm:global-2design}` Case (ii) spectral gap (qualitative, non-resonant)**:
when `blockInteractionGraph pen` is connected and $\mu_{\mathrm{edge}}$ supports a non-resonant
two-block entangling term on every graph edge at angle $\gamma$, the two-step ideal layer has
strictly positive moment-operator gap $\Delta_2 > 0$ (without a uniform $\mathrm{poly}(m, n)$ lower
bound across arbitrary small edge weights). -/
theorem momentOperatorGap_pos_ceqaoaCaseII {m n : ℕ} {E : Type*}
    [MeasurableSpace E] [MeasurableSingletonClass E] [Countable E]
    (pen : (Fin m → Fin n) → ℝ) (hconn : (blockInteractionGraph pen).Connected)
    (penEdge : E → (Fin m → Fin n) → ℝ) (μ_edge : Measure E) [IsProbabilityMeasure μ_edge]
    (γ : ℝ)
    (hfull : ∀ b b' : Fin m, (blockInteractionGraph pen).Adj b b' →
      ∃ e : E, μ_edge {e} ≠ 0 ∧
        (∀ z₁ z₂ : Fin m → Fin n, z₁ b = z₂ b → z₁ b' = z₂ b' → penEdge e z₁ = penEdge e z₂) ∧
        ∃ z₀ : Fin m → Fin n, 1 < operatorSchmidtRank (twoQuditDiagGate (penEdge e) z₀ b b' γ)) :
    let νH : Fin m → Measure (Matrix.unitaryGroup (Fin n) ℂ) :=
      fun _ ↦ TauCeti.haarProb (Matrix.unitaryGroup (Fin n) ℂ)
    0 < momentOperatorGap
      (iteratedCircuitMeasure (ceqaoaCaseIILayerMeasure νH penEdge μ_edge γ) 2) := by
  intro νH
  let ideal := ceqaoaCaseIILayerMeasure νH penEdge μ_edge γ
  let ideal2 := iteratedCircuitMeasure ideal 2
  refine (momentOperatorGap_pos_of_strict_contraction ideal2 fun X hX0 hX_haar ↦ ?_).2
  have hle := frobeniusNorm_measureTensorTwirl_le ideal2 2 X
  refine lt_of_le_of_ne hle fun heq ↦ ?_
  have hfac : ∀ O, Matrix.measureTensorTwirl ideal 2 O =
      Matrix.measureTensorTwirl (haarProductBlockMeasure m n) 2
        (∫ e, twoCopyAd (encodedCostMatrix (penEdge e) γ) O ∂μ_edge) := fun O ↦ by
    dsimp [ideal]; rw [measureTensorTwirl_ceqaoaCaseIILayerMeasure, haarProductBlockMeasure_def]
  exact false_of_ideal_two_step_norm_eq μ_edge (fun e ↦ encodedCostMatrix (penEdge e) γ)
    (fun e ↦ encodedCostMatrix_mem_unitaryGroup (penEdge e) γ) ideal hfac
    (fun O ↦ integrable_twoCopyAd_encodedCost_edge penEdge μ_edge γ O) pen hconn
    (fun Y Z c d hY hZ hae b b' hadj η₀ hη ↦
      caseII_edge_rigidity pen penEdge γ hfull Y Z c d hY hZ hae b b' hadj η₀ hη)
    hX0 hX_haar heq

/-- **Theorem `\ref{thm:global-2design}` Case (ii) (modular design version, qualitative)**: if
per-block random unitaries $\nu_b$ are $\varepsilon$-approximate unitary $2$-designs with
$2 K m n^4 \varepsilon \le \varepsilon_{\mathrm{glob}} / 2$ at depth
$K \ge \lceil \Delta_2^{-1} \log(2 n^m / \varepsilon_{\mathrm{glob}}) \rceil$, then depth-$2K$
Case (ii) layers form an $\varepsilon_{\mathrm{glob}}$-approximate unitary $2$-design on $U(n^m)$
(fixed $(m, n)$ qualitative bound; uniform $\mathrm{poly}(m, n)$ scaling requires edge-weight lower
bounds). -/
theorem isApproxUnitaryDesign_ceqaoaCaseIILayerMeasure {m n : ℕ} {E : Type*}
    [MeasurableSpace E] [MeasurableSingletonClass E] [Countable E]
    (hn : 0 < n) (pen : (Fin m → Fin n) → ℝ) (hconn : (blockInteractionGraph pen).Connected)
    (penEdge : E → (Fin m → Fin n) → ℝ) (μ_edge : Measure E) [IsProbabilityMeasure μ_edge]
    (γ : ℝ)
    (hfull : ∀ b b' : Fin m, (blockInteractionGraph pen).Adj b b' →
      ∃ e : E, μ_edge {e} ≠ 0 ∧
        (∀ z₁ z₂ : Fin m → Fin n, z₁ b = z₂ b → z₁ b' = z₂ b' → penEdge e z₁ = penEdge e z₂) ∧
        ∃ z₀ : Fin m → Fin n, 1 < operatorSchmidtRank (twoQuditDiagGate (penEdge e) z₀ b b' γ))
    {ν : Fin m → Measure (Matrix.unitaryGroup (Fin n) ℂ)} {ε εGlob : ℝ}
    (hν : ∀ b : Fin m, Matrix.IsApproxUnitaryDesign 2 ε (ν b)) (hεGlob : 0 < εGlob) {K : ℕ}
    (hK : Nat.ceil ((momentOperatorGap (iteratedCircuitMeasure
      (ceqaoaCaseIILayerMeasure (fun _ ↦ TauCeti.haarProb (Matrix.unitaryGroup (Fin n) ℂ))
        penEdge μ_edge γ) 2))⁻¹ * Real.log (2 * (n : ℝ) ^ m / εGlob)) ≤ K)
    (hpert : ((2 * K : ℕ) : ℝ) * ((m : ℝ) * (n : ℝ) ^ 4 * ε) ≤ εGlob / 2) :
    Matrix.IsApproxUnitaryDesign 2 εGlob
      (iteratedCircuitMeasure (ceqaoaCaseIILayerMeasure ν penEdge μ_edge γ) (2 * K)) := by
  have : Nonempty (Fin m → Fin n) := ⟨fun _ ↦ ⟨0, hn⟩⟩
  have : ∀ b, IsProbabilityMeasure (ν b) := fun b ↦
    ((Matrix.isApproxUnitaryDesign_def 2 ε _).mp (hν b)).1
  have hε_nn : 0 ≤ ε := by
    obtain ⟨b₀⟩ := hconn.nonempty
    exact ((Matrix.isApproxUnitaryDesign_def 2 ε _).mp (hν b₀)).2.1
  have hgap := momentOperatorGap_pos_ceqaoaCaseII pen hconn penEdge μ_edge γ hfull
  have hcard : (Fintype.card (Fin m → Fin n) : ℝ) = (n : ℝ) ^ m := by simp
  refine isApproxUnitaryDesign_iteratedCircuitMeasure_of_two_step_gap
    (ceqaoaCaseIILayerMeasure ν penEdge μ_edge γ) _ hεGlob (by positivity) hgap
    (fun O ↦ norm_measureTensorTwirl_ceqaoaCaseIILayerMeasure_sub_le hν penEdge μ_edge γ O)
    (by simpa [hcard] using hK) hpert

/-- **Theorem `\ref{thm:global-2design}` Case (ii) (end-to-end, qualitative finite depth)**: for
$n \ge 2$, any connected non-resonant edge-random penalty schedule at angle $\gamma$, and any
per-block continuous angle density $\rho_{\mathrm{loc}}$, alternating per-block XY + $Z_k$
subcircuits with random edge gates $e^{-i\gamma H_e}$ produces a global
$\varepsilon_{\mathrm{glob}}$-approximate unitary $2$-design on $U(n^m)$ at finite depth (without
uniform $\mathrm{poly}(m, n)$ scaling; see `GlobalTwoDesignCounterexamples`). -/
theorem exists_depth_isApproxUnitaryDesign_case_ii {m n : ℕ} {E : Type*}
    [MeasurableSpace E] [MeasurableSingletonClass E] [Countable E]
    (hn : 2 ≤ n) (pen : (Fin m → Fin n) → ℝ) (hconn : (blockInteractionGraph pen).Connected)
    (penEdge : E → (Fin m → Fin n) → ℝ) (μ_edge : Measure E) [IsProbabilityMeasure μ_edge]
    (γ : ℝ)
    (hfull : ∀ b b' : Fin m, (blockInteractionGraph pen).Adj b b' →
      ∃ e : E, μ_edge {e} ≠ 0 ∧
        (∀ z₁ z₂ : Fin m → Fin n, z₁ b = z₂ b → z₁ b' = z₂ b' → penEdge e z₁ = penEdge e z₂) ∧
        ∃ z₀ : Fin m → Fin n, 1 < operatorSchmidtRank (twoQuditDiagGate (penEdge e) z₀ b b' γ))
    (k : Fin m → Fin n) (ρ_loc : ℝ → ℝ≥0∞)
    [IsProbabilityMeasure (MeasureTheory.volume.withDensity ρ_loc)]
    {εGlob : ℝ} (hεGlob : 0 < εGlob) :
    ∃ L_loc L_glob : ℕ, Matrix.IsApproxUnitaryDesign 2 εGlob
      (iteratedCircuitMeasure (ceqaoaCaseIILayerMeasure (fun b ↦ iteratedCircuitMeasure
        (scaledBlockRandomPulseMeasure (pauliZBlockSpectrum n (k b)) qubitPulseScale
          (MeasureTheory.volume.withDensity ρ_loc)) L_loc)
        penEdge μ_edge γ) L_glob) := by
  have hn0 : 0 < n := by omega
  obtain ⟨b₀⟩ := hconn.nonempty
  have hm0 : 0 < m := Fin.pos b₀
  let Δ₂ := momentOperatorGap (iteratedCircuitMeasure (ceqaoaCaseIILayerMeasure
    (fun _ ↦ TauCeti.haarProb (Matrix.unitaryGroup (Fin n) ℂ)) penEdge μ_edge γ) 2)
  have hΔ₂ : 0 < Δ₂ := momentOperatorGap_pos_ceqaoaCaseII pen hconn penEdge μ_edge γ hfull
  let K : ℕ := max 1 (Nat.ceil (Δ₂⁻¹ * Real.log (2 * (n : ℝ) ^ m / εGlob)))
  have hK_pos : 0 < K := lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
  let ε_loc : ℝ := εGlob / (4 * (K : ℝ) * (m : ℝ) * (n : ℝ) ^ 4)
  have hden : 0 < 4 * (K : ℝ) * (m : ℝ) * (n : ℝ) ^ 4 := by positivity
  have hε_loc : 0 < ε_loc := div_pos hεGlob hden
  let gapBlock : Fin m → ℝ := fun b ↦ momentOperatorGap (scaledBlockRandomPulseMeasure
    (pauliZBlockSpectrum n (k b)) qubitPulseScale (MeasureTheory.volume.withDensity ρ_loc))
  let L_loc : ℕ := Finset.univ.sup fun b : Fin m ↦
    Nat.ceil ((gapBlock b)⁻¹ * Real.log ((n : ℝ) / ε_loc))
  have hν : ∀ b : Fin m, Matrix.IsApproxUnitaryDesign 2 ε_loc (iteratedCircuitMeasure
      (scaledBlockRandomPulseMeasure (pauliZBlockSpectrum n (k b)) qubitPulseScale
        (MeasureTheory.volume.withDensity ρ_loc)) L_loc) := fun b ↦
    (isApproxUnitaryDesign_pauliZ_withDensity hn (k b) ρ_loc).2 hε_loc
      (Finset.le_sup (f := fun b : Fin m ↦ Nat.ceil ((gapBlock b)⁻¹ * Real.log ((n : ℝ) / ε_loc)))
        (Finset.mem_univ b))
  have hpert : ((2 * K : ℕ) : ℝ) * ((m : ℝ) * (n : ℝ) ^ 4 * ε_loc) ≤ εGlob / 2 := by
    have hmul : ((2 * K : ℕ) : ℝ) * ((m : ℝ) * (n : ℝ) ^ 4 * ε_loc) = εGlob / 2 := by
      have hK_ne : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK_pos.ne'
      dsimp only [ε_loc]; push_cast; field_simp [hden.ne', hK_ne]; norm_num
    exact hmul.le
  refine ⟨L_loc, 2 * K, isApproxUnitaryDesign_ceqaoaCaseIILayerMeasure hn0 pen hconn penEdge
    μ_edge γ hfull hν hεGlob (le_max_right _ _) hpert⟩

end CaseIIGlobalDesign

/-! ### 5. Intended-domain joint non-vacuity witnesses on `permConstraintKernel` -/

section IntendedDomainWitnesses

/-- Uniform continuous density on `[0, 1]`. -/
def unitIntervalDensity : ℝ → ℝ≥0∞ := Set.indicator (Set.Icc (0 : ℝ) 1) (fun _ ↦ 1)

instance isProbabilityMeasure_volume_unitIntervalDensity :
    IsProbabilityMeasure (MeasureTheory.volume.withDensity unitIntervalDensity) := by
  refine ⟨?_⟩
  rw [MeasureTheory.withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    unitIntervalDensity, lintegral_indicator measurableSet_Icc, setLIntegral_one,
    Real.volume_Icc]
  norm_num

/-- Non-resonance phase check $e^{-4i} \ne 1$ (since $2\pi > 6 > 4$). -/
lemma exp_neg_four_I_ne_one :
    Complex.exp (-Complex.I * ((1 : ℝ) : ℂ) * ((4 : ℝ) : ℂ)) ≠ 1 := by
  intro hexp
  rw [show -Complex.I * ((1 : ℝ) : ℂ) * ((4 : ℝ) : ℂ) = (((-4 : ℝ) : ℂ) * Complex.I) by
      push_cast; ring, Complex.exp_eq_one_iff] at hexp
  obtain ⟨k, hk⟩ := hexp
  rw [show (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) =
      (((k : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I by push_cast; ring] at hk
  have him := congrArg Complex.im hk
  simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    mul_one, mul_zero, add_zero] at him
  have hk_bound : (k : ℝ) * (2 * Real.pi) = -4 := by linarith
  have hpi := Real.pi_gt_three
  have hk_lt : k < 0 := by
    by_contra hk0; push Not at hk0
    have : 0 ≤ (k : ℝ) * (2 * Real.pi) := mul_nonneg (by exact_mod_cast hk0) (by positivity)
    linarith
  have hk_le : k ≤ -1 := by omega
  have hle : (k : ℝ) * (2 * Real.pi) ≤ -2 * Real.pi := by
    nlinarith [show (k : ℝ) ≤ -1 by exact_mod_cast hk_le]
  linarith

/-- Two-block edge collision term $2 \cdot \mathbf{1}_{z_b = z_{b'}}$ decomposing
`colCollisionPenalty n` for Case (ii) instantiations. -/
def edgeCollisionPenalty {n : ℕ} (e : Fin n × Fin n) (z : Fin n → Fin n) : ℝ :=
  if z e.1 = z e.2 then 2 else 0

/-- Joint intended-domain witness for **Theorem `\ref{thm:global-2design}` Case (i)** on
`permConstraintKernel n obj` ($n \ge 2$): pairwise connected penalty + uniform continuous `[0, 1]`
angle laws yield global approximate $2$-designs on $U(n^n)$ at finite depth. -/
theorem permConstraintKernel_caseI_isApproxUnitaryDesign_witness {n : ℕ} (hn : 2 ≤ n)
    (obj : (Fin n → Fin n) → ℝ) {εGlob : ℝ} (hεGlob : 0 < εGlob) :
    ∃ L_loc L_glob : ℕ, Matrix.IsApproxUnitaryDesign 2 εGlob
      (iteratedCircuitMeasure (ceqaoaCaseILayerMeasure (fun _ : Fin n ↦ iteratedCircuitMeasure
        (scaledBlockRandomPulseMeasure (pauliZBlockSpectrum n ⟨0, by omega⟩) qubitPulseScale
          (MeasureTheory.volume.withDensity unitIntervalDensity)) L_loc)
        (permConstraintKernel n obj).pen
        (MeasureTheory.volume.withDensity unitIntervalDensity)) L_glob) :=
  exists_depth_isApproxUnitaryDesign_case_i hn (permConstraintKernel n obj).pen
    (isPairwisePenalty_permConstraintKernel obj)
    (connected_blockInteractionGraph_permConstraintKernel (by omega) obj)
    (fun _ ↦ ⟨0, by omega⟩) unitIntervalDensity unitIntervalDensity hεGlob

/-- Joint intended-domain witness for **Theorem `\ref{thm:global-2design}` Case (ii)** on
`permConstraintKernel n obj` ($n \ge 2$) at fixed non-resonant angle $\gamma = 1$ with uniform edge
distribution on `Fin n × Fin n`. -/
theorem permConstraintKernel_caseII_isApproxUnitaryDesign_witness {n : ℕ} (hn : 2 ≤ n)
    (obj : (Fin n → Fin n) → ℝ) {εGlob : ℝ} (hεGlob : 0 < εGlob) :
    let μ_edge : Measure (Fin n × Fin n) :=
      ((Fintype.card (Fin n × Fin n) : ℝ≥0∞)⁻¹) • Measure.count
    ∃ L_loc L_glob : ℕ, Matrix.IsApproxUnitaryDesign 2 εGlob
      (iteratedCircuitMeasure (ceqaoaCaseIILayerMeasure (fun _ : Fin n ↦ iteratedCircuitMeasure
        (scaledBlockRandomPulseMeasure (pauliZBlockSpectrum n ⟨0, by omega⟩) qubitPulseScale
          (MeasureTheory.volume.withDensity unitIntervalDensity)) L_loc)
        (edgeCollisionPenalty (n := n)) μ_edge 1) L_glob) := by
  intro μ_edge
  have hprob : IsProbabilityMeasure μ_edge := by
    refine ⟨?_⟩
    dsimp only [μ_edge]
    rw [smul_apply, Measure.count_univ, ENat.card_eq_coe_fintype_card, smul_eq_mul]
    have hpos : 0 < Fintype.card (Fin n × Fin n) := by simp; omega
    exact ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr hpos.ne') (ENNReal.natCast_ne_top _)
  refine exists_depth_isApproxUnitaryDesign_case_ii hn (permConstraintKernel n obj).pen
    (connected_blockInteractionGraph_permConstraintKernel (by omega) obj)
    (edgeCollisionPenalty (n := n)) μ_edge 1 ?_ (fun _ ↦ ⟨0, by omega⟩) unitIntervalDensity
    hεGlob
  intro b b' hadj
  have hbb : b ≠ b' := ((blockInteractionGraph_adj _ b b').mp hadj).1
  refine ⟨(b, b'), ?_, ?_, fun _ ↦ ⟨0, by omega⟩, ?_⟩
  · dsimp only [μ_edge]
    rw [smul_apply, Measure.count_singleton, smul_eq_mul, mul_one, ENNReal.inv_ne_zero]
    exact ENNReal.natCast_ne_top _
  · intro z₁ z₂ h1 h2; simp [edgeCollisionPenalty, h1, h2]
  · rw [one_lt_operatorSchmidtRank_twoQuditDiagGate_iff_exists_exp_ne_one (by omega)]
    let u0 : Fin n := ⟨0, by omega⟩; let u1 : Fin n := ⟨1, hn⟩
    have hu01 : u0 ≠ u1 := fun h ↦ Nat.zero_ne_one (congrArg Fin.val h)
    refine ⟨u0, u1, u0, u1, ?_⟩
    have hdiff : twoBlockCrossDiff (edgeCollisionPenalty (n := n) (b, b')) (fun _ ↦ u0)
        b b' u0 u1 u0 u1 = 4 := by
      simp only [twoBlockCrossDiff_def, twoBlockCost_def, edgeCollisionPenalty,
        Function.update_self, Function.update_of_ne hbb, hu01, hu01.symm]
      norm_num
    rw [hdiff]; exact exp_neg_four_I_ne_one

end IntendedDomainWitnesses

end Papers.arxiv_2511_14296
