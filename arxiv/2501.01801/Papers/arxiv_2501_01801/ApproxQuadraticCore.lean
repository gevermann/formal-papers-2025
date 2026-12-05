module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David P. Woodruff, Taisuke Yasuda, "John
   Ellipsoids via Lazy Updates", arXiv:2501.01801, https://arxiv.org/abs/2501.01801. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_01801.ApproxQuadraticPrelims
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Core Definitions and Joint Measurability for Algorithm 2 (`alg:approx-quadratic`)

This module defines the static product probability spaces, stochastic transition functions,
projection lemmas, exact weight product formulas, and joint measurability theorems for
**Algorithm 2 (`alg:approx-quadratic`, `main.tex:454-470`)** of Woodruff–Yasuda
(`arXiv:2501.01801`), isolating them from the probability-bound assembly in `ApproxQuadratic.lean`.
-/

open scoped Matrix MatrixOrder
open MeasureTheory ProbabilityTheory TauCeti.Probability

namespace Papers.arxiv_2501_01801

attribute [local instance] coarseMeasurableSpace

public section

/-! ### Section 1: Static product probability spaces and measures for Algorithm 2 -/

/-- Randomness for one round `t ∈ {1, ..., T}` of Algorithm 2 (`alg:approx-quadratic`). -/
abbrev ApproxQuadStepSpace (n d k r_c k_c L_c : ℕ) : Type :=
  Matrix (Fin k) (Fin d) ℝ × CoarseSpace n d r_c k_c L_c × (Fin n → ℝ)

/-- Static product probability measure for one round of Algorithm 2. -/
noncomputable def approxQuadStepMeasure (n d k r_c k_c L_c : ℕ) :
    Measure (ApproxQuadStepSpace n d k r_c k_c L_c) :=
  (gaussianMatMeasure k d).prod ((coarseMeasure n d r_c k_c L_c).prod (unitCubeMeasure n))

theorem approxQuadStepMeasure_eq (n d k r_c k_c L_c : ℕ) :
    approxQuadStepMeasure n d k r_c k_c L_c =
      (gaussianMatMeasure k d).prod ((coarseMeasure n d r_c k_c L_c).prod (unitCubeMeasure n)) := by
  rfl

theorem isProbabilityMeasure_approxQuadStepMeasure (n d k r_c k_c L_c : ℕ) :
    IsProbabilityMeasure (approxQuadStepMeasure n d k r_c k_c L_c) := by
  have := isProbabilityMeasure_coarseMeasure n d r_c k_c L_c
  unfold approxQuadStepMeasure
  infer_instance

/-- Initial sketch randomness for round `0` (`Q̃^(0) ≈ Aᵀ W̃^(0) A`) of Algorithm 2. -/
abbrev ApproxQuadInitSpace (n d r_c k_c L_c : ℕ) : Type :=
  CoarseSpace n d r_c k_c L_c × (Fin n → ℝ)

/-- Static product probability measure for round `0` of Algorithm 2. -/
noncomputable def approxQuadInitMeasure (n d r_c k_c L_c : ℕ) :
    Measure (ApproxQuadInitSpace n d r_c k_c L_c) :=
  (coarseMeasure n d r_c k_c L_c).prod (unitCubeMeasure n)

theorem approxQuadInitMeasure_eq (n d r_c k_c L_c : ℕ) :
    approxQuadInitMeasure n d r_c k_c L_c =
      (coarseMeasure n d r_c k_c L_c).prod (unitCubeMeasure n) := by rfl

theorem isProbabilityMeasure_approxQuadInitMeasure (n d r_c k_c L_c : ℕ) :
    IsProbabilityMeasure (approxQuadInitMeasure n d r_c k_c L_c) := by
  have := isProbabilityMeasure_coarseMeasure n d r_c k_c L_c
  unfold approxQuadInitMeasure
  infer_instance

/-- Complete static product probability space for `T` rounds of Algorithm 2. -/
abbrev ApproxQuadSpace (n d T k r_c k_c L_c : ℕ) : Type :=
  ApproxQuadInitSpace n d r_c k_c L_c × (Fin T → ApproxQuadStepSpace n d k r_c k_c L_c)

/-- Static product probability measure on `ApproxQuadSpace`. -/
noncomputable def approxQuadMeasure (n d T k r_c k_c L_c : ℕ) :
    Measure (ApproxQuadSpace n d T k r_c k_c L_c) :=
  (approxQuadInitMeasure n d r_c k_c L_c).prod
    (Measure.pi fun _ : Fin T ↦ approxQuadStepMeasure n d k r_c k_c L_c)

theorem approxQuadMeasure_eq (n d T k r_c k_c L_c : ℕ) :
    approxQuadMeasure n d T k r_c k_c L_c =
      (approxQuadInitMeasure n d r_c k_c L_c).prod
        (Measure.pi fun _ : Fin T ↦ approxQuadStepMeasure n d k r_c k_c L_c) := by rfl

theorem isProbabilityMeasure_approxQuadMeasure (n d T k r_c k_c L_c : ℕ) :
    IsProbabilityMeasure (approxQuadMeasure n d T k r_c k_c L_c) := by
  have := isProbabilityMeasure_approxQuadInitMeasure n d r_c k_c L_c
  have := isProbabilityMeasure_approxQuadStepMeasure n d k r_c k_c L_c
  have : IsProbabilityMeasure (Measure.pi fun _ : Fin T ↦
      approxQuadStepMeasure n d k r_c k_c L_c) := Measure.pi.instIsProbabilityMeasure _
  unfold approxQuadMeasure
  infer_instance

/-! ### Section 2: Stochastic execution of Algorithm 2 (`alg:approx-quadratic`) -/

/-- Round-0 initialization of Algorithm 2: computes a `(1 ± ε)`-spectral sketch `Q̃^(0)` of
`Aᵀ W̃^(0) A` via `coarseAlgEst` + leverage-score sampling, avoiding `O(n d^2)` Gram formation. -/
noncomputable def approxQuadInit {n d : ℕ} (θ₀ θ₁ p ε : ℝ) (A : Matrix (Fin n) (Fin d) ℝ)
    (w0 : Fin n → ℝ)
    (init : ApproxQuadInitSpace n d (coarseBranch θ₁ (p + 4))
      (blowUpDof θ₁ (p + 4 + 4)) (coarseDepth θ₀)) :
    Matrix (Fin d) (Fin d) ℝ × (Fin n → ℝ) × (Fin n → ℝ) × ℕ :=
  let M0 : Matrix (Fin n) (Fin d) ℝ := Matrix.diagonal (fun i ↦ Real.sqrt (w0 i)) * A
  let τ_c : Fin n → ℝ := coarseAlgEst θ₀ θ₁ (p + 4) M0 init.1
  let α := leverageSampleAlpha d ε ((n : ℝ) ^ (-(p + 4)) / 2)
  let p_samp : Fin n → ℝ := leverageSampleProb τ_c α
  let S_bits := bernoulliOfUniform p_samp init.2
  let S_mat := leverageSampleDiag p_samp S_bits
  let Q0 : Matrix (Fin d) (Fin d) ℝ := (S_mat * M0)ᵀ * (S_mat * M0)
  let ops0 : ℕ :=
    n * d + n + coarseAlgOps θ₀ θ₁ (p + 4) M0 init.1 + 2 * n + 2 * activeCount S_bits * d * d
  (Q0, w0, w0, ops0)

/-- Single round transition `(t → t + 1)` of Algorithm 2 (`main.tex:460-466`)
with repaired initial-weight propagation (`v^(t+1)_i = v^(t)_i * a_iᵀ (Q̃^(t))⁺ a_i`). -/
noncomputable def approxQuadStep {n d : ℕ} (θ θ₀ θ₁ p ε : ℝ)
    (A : Matrix (Fin n) (Fin d) ℝ) (t : ℕ)
    (st : Matrix (Fin d) (Fin d) ℝ × (Fin n → ℝ) × (Fin n → ℝ) × ℕ)
    (step : ApproxQuadStepSpace n d (blowUpDof θ (p + 4))
      (coarseBranch θ₁ (p + 4)) (blowUpDof θ₁ (p + 4 + 4)) (coarseDepth θ₀)) :
    Matrix (Fin d) (Fin d) ℝ × (Fin n → ℝ) × (Fin n → ℝ) × ℕ :=
  let Q_prev := st.1
  let u_prev := st.2.1
  let v_prev := st.2.2.1
  let G := step.1
  let ω_c := step.2.1
  let u_samp := step.2.2
  let Qpinv := Q_prev.covariancePseudoInverse
  let C_prev := CFC.sqrt Qpinv
  let u_next : Fin n → ℝ := fun i ↦
    u_prev i * ((G *ᵥ (C_prev *ᵥ A i)) ⬝ᵥ (G *ᵥ (C_prev *ᵥ A i)))
  let M_u : Matrix (Fin n) (Fin d) ℝ := Matrix.diagonal (fun i ↦ Real.sqrt (u_next i)) * A
  let τ_c : Fin n → ℝ := coarseAlgEst θ₀ θ₁ (p + 4) M_u ω_c
  let τ' : Fin n → ℝ := fun i ↦ (n : ℝ) ^ (2 * θ) * τ_c i
  let α := leverageSampleAlpha d ε ((n : ℝ) ^ (-(p + 4)) / 2)
  let p_samp : Fin n → ℝ := leverageSampleProb τ' α
  let S_bits := bernoulliOfUniform p_samp u_samp
  let S_mat := leverageSampleDiag p_samp S_bits
  let v_next : Fin n → ℝ := fun i ↦ v_prev i * (A i ⬝ᵥ (Qpinv *ᵥ A i))
  let M_v : Matrix (Fin n) (Fin d) ℝ := Matrix.diagonal (fun i ↦ Real.sqrt (v_next i)) * A
  let Q_next : Matrix (Fin d) (Fin d) ℝ := (S_mat * M_v)ᵀ * (S_mat * M_v)
  let k := blowUpDof θ (p + 4)
  let step_ops : ℕ :=
    2 * d * d * d + 2 * d * d * k + 2 * n * d * k + 2 * n * k + n +
    n * d + n + coarseAlgOps θ₀ θ₁ (p + 4) M_u ω_c + 2 * n +
    activeCount S_bits * ((2 * d * d + d) * (t + 1)) + 2 * activeCount S_bits * d * d
  (Q_next, u_next, v_next, step_ops)

/-- State `(Q̃^(t), u^(t), v^(t), ops^(t))` of Algorithm 2 after `t ≤ T` rounds. -/
noncomputable def approxQuadState {n d T : ℕ} (θ θ₀ θ₁ p ε : ℝ)
    (A : Matrix (Fin n) (Fin d) ℝ) (w0 : Fin n → ℝ)
    (ω : ApproxQuadSpace n d T (blowUpDof θ (p + 4))
      (coarseBranch θ₁ (p + 4)) (blowUpDof θ₁ (p + 4 + 4)) (coarseDepth θ₀)) :
    (t : ℕ) → t ≤ T → Matrix (Fin d) (Fin d) ℝ × (Fin n → ℝ) × (Fin n → ℝ) × ℕ
  | 0, _ => approxQuadInit θ₀ θ₁ p ε A w0 ω.1
  | t + 1, ht =>
      approxQuadStep θ θ₀ θ₁ p ε A t
        (approxQuadState θ θ₀ θ₁ p ε A w0 ω t (Nat.le_of_succ_le ht))
        (ω.2 ⟨t, ht⟩)

/-- Approximate quadratic `Q̃^(t)` output by Algorithm 2 at round `t : Fin (T + 1)`. -/
noncomputable def approxQuadQ {n d T : ℕ} (θ θ₀ θ₁ p ε : ℝ) (A : Matrix (Fin n) (Fin d) ℝ)
    (w0 : Fin n → ℝ)
    (ω : ApproxQuadSpace n d T (blowUpDof θ (p + 4))
      (coarseBranch θ₁ (p + 4)) (blowUpDof θ₁ (p + 4 + 4)) (coarseDepth θ₀))
    (t : Fin (T + 1)) : Matrix (Fin d) (Fin d) ℝ :=
  (approxQuadState θ θ₀ θ₁ p ε A w0 ω t.val (Nat.le_of_lt_succ t.isLt)).1

/-- Low-accuracy weights `u^(t)` maintained by Algorithm 2 at round `t : Fin (T + 1)`. -/
noncomputable def approxQuadU {n d T : ℕ} (θ θ₀ θ₁ p ε : ℝ) (A : Matrix (Fin n) (Fin d) ℝ)
    (w0 : Fin n → ℝ)
    (ω : ApproxQuadSpace n d T (blowUpDof θ (p + 4))
      (coarseBranch θ₁ (p + 4)) (blowUpDof θ₁ (p + 4 + 4)) (coarseDepth θ₀))
    (t : Fin (T + 1)) : Fin n → ℝ :=
  (approxQuadState θ θ₀ θ₁ p ε A w0 ω t.val (Nat.le_of_lt_succ t.isLt)).2.1

/-- True weights `v^(t)` induced by `{Q̃^(t')}_{t' < t}` in Algorithm 2 at round `t`. -/
noncomputable def approxQuadV {n d T : ℕ} (θ θ₀ θ₁ p ε : ℝ) (A : Matrix (Fin n) (Fin d) ℝ)
    (w0 : Fin n → ℝ)
    (ω : ApproxQuadSpace n d T (blowUpDof θ (p + 4))
      (coarseBranch θ₁ (p + 4)) (blowUpDof θ₁ (p + 4 + 4)) (coarseDepth θ₀))
    (t : Fin (T + 1)) : Fin n → ℝ :=
  (approxQuadState θ θ₀ θ₁ p ε A w0 ω t.val (Nat.le_of_lt_succ t.isLt)).2.2.1

/-- Per-round arithmetic operation count of Algorithm 2 at round `t : Fin (T + 1)`. -/
noncomputable def approxQuadStepOps {n d T : ℕ} (θ θ₀ θ₁ p ε : ℝ) (A : Matrix (Fin n) (Fin d) ℝ)
    (w0 : Fin n → ℝ)
    (ω : ApproxQuadSpace n d T (blowUpDof θ (p + 4))
      (coarseBranch θ₁ (p + 4)) (blowUpDof θ₁ (p + 4 + 4)) (coarseDepth θ₀))
    (t : Fin (T + 1)) : ℕ :=
  (approxQuadState θ θ₀ θ₁ p ε A w0 ω t.val (Nat.le_of_lt_succ t.isLt)).2.2.2

/-- Total arithmetic operation count across all `T + 1` rounds (`0..T`) of Algorithm 2. -/
noncomputable def approxQuadTotalOps {n d T : ℕ} (θ θ₀ θ₁ p ε : ℝ) (A : Matrix (Fin n) (Fin d) ℝ)
    (w0 : Fin n → ℝ)
    (ω : ApproxQuadSpace n d T (blowUpDof θ (p + 4))
      (coarseBranch θ₁ (p + 4)) (blowUpDof θ₁ (p + 4 + 4)) (coarseDepth θ₀)) : ℕ :=
  ∑ t : Fin (T + 1), approxQuadStepOps θ θ₀ θ₁ p ε A w0 ω t

theorem approxQuadTotalOps_eq {n d T : ℕ} (θ θ₀ θ₁ p ε : ℝ) (A : Matrix (Fin n) (Fin d) ℝ)
    (w0 : Fin n → ℝ)
    (ω : ApproxQuadSpace n d T (blowUpDof θ (p + 4))
      (coarseBranch θ₁ (p + 4)) (blowUpDof θ₁ (p + 4 + 4)) (coarseDepth θ₀)) :
    approxQuadTotalOps θ θ₀ θ₁ p ε A w0 ω =
      ∑ t : Fin (T + 1), approxQuadStepOps θ θ₀ θ₁ p ε A w0 ω t := by rfl

/-! ### Section 3: Crisp projection lemmas, adaptivity, and exact product formulas -/

theorem approxQuadQ_zero {n d T : ℕ} (θ θ₀ θ₁ p ε : ℝ) (A : Matrix (Fin n) (Fin d) ℝ)
    (w0 : Fin n → ℝ)
    (ω : ApproxQuadSpace n d T (blowUpDof θ (p + 4))
      (coarseBranch θ₁ (p + 4)) (blowUpDof θ₁ (p + 4 + 4)) (coarseDepth θ₀)) :
    approxQuadQ θ θ₀ θ₁ p ε A w0 ω 0 = (approxQuadInit θ₀ θ₁ p ε A w0 ω.1).1 := by rfl

theorem approxQuadU_zero {n d T : ℕ} (θ θ₀ θ₁ p ε : ℝ) (A : Matrix (Fin n) (Fin d) ℝ)
    (w0 : Fin n → ℝ)
    (ω : ApproxQuadSpace n d T (blowUpDof θ (p + 4))
      (coarseBranch θ₁ (p + 4)) (blowUpDof θ₁ (p + 4 + 4)) (coarseDepth θ₀)) :
    approxQuadU θ θ₀ θ₁ p ε A w0 ω 0 = w0 := by rfl

theorem approxQuadV_zero {n d T : ℕ} (θ θ₀ θ₁ p ε : ℝ) (A : Matrix (Fin n) (Fin d) ℝ)
    (w0 : Fin n → ℝ)
    (ω : ApproxQuadSpace n d T (blowUpDof θ (p + 4))
      (coarseBranch θ₁ (p + 4)) (blowUpDof θ₁ (p + 4 + 4)) (coarseDepth θ₀)) :
    approxQuadV θ θ₀ θ₁ p ε A w0 ω 0 = w0 := by rfl

theorem approxQuadStepOps_zero {n d T : ℕ} (θ θ₀ θ₁ p ε : ℝ) (A : Matrix (Fin n) (Fin d) ℝ)
    (w0 : Fin n → ℝ)
    (ω : ApproxQuadSpace n d T (blowUpDof θ (p + 4))
      (coarseBranch θ₁ (p + 4)) (blowUpDof θ₁ (p + 4 + 4)) (coarseDepth θ₀)) :
    approxQuadStepOps θ θ₀ θ₁ p ε A w0 ω 0 = (approxQuadInit θ₀ θ₁ p ε A w0 ω.1).2.2.2 := by rfl

theorem approxQuadInit_Q {n d : ℕ} (θ₀ θ₁ p ε : ℝ) (A : Matrix (Fin n) (Fin d) ℝ)
    (w0 : Fin n → ℝ)
    (init : ApproxQuadInitSpace n d (coarseBranch θ₁ (p + 4))
      (blowUpDof θ₁ (p + 4 + 4)) (coarseDepth θ₀)) :
    let M0 := Matrix.diagonal (fun i ↦ Real.sqrt (w0 i)) * A
    let τ_c := coarseAlgEst θ₀ θ₁ (p + 4) M0 init.1
    let p_s := leverageSampleProb τ_c (leverageSampleAlpha d ε ((n : ℝ) ^ (-(p + 4)) / 2))
    let S_mat := leverageSampleDiag p_s (bernoulliOfUniform p_s init.2)
    (approxQuadInit θ₀ θ₁ p ε A w0 init).1 = (S_mat * M0)ᵀ * (S_mat * M0) := by rfl

theorem approxQuadInit_ops {n d : ℕ} (θ₀ θ₁ p ε : ℝ) (A : Matrix (Fin n) (Fin d) ℝ)
    (w0 : Fin n → ℝ)
    (init : ApproxQuadInitSpace n d (coarseBranch θ₁ (p + 4))
      (blowUpDof θ₁ (p + 4 + 4)) (coarseDepth θ₀)) :
    let M0 := Matrix.diagonal (fun i ↦ Real.sqrt (w0 i)) * A
    let τ_c := coarseAlgEst θ₀ θ₁ (p + 4) M0 init.1
    let p_s := leverageSampleProb τ_c (leverageSampleAlpha d ε ((n : ℝ) ^ (-(p + 4)) / 2))
    let S_bits := bernoulliOfUniform p_s init.2
    (approxQuadInit θ₀ θ₁ p ε A w0 init).2.2.2 =
      n * d + n + coarseAlgOps θ₀ θ₁ (p + 4) M0 init.1 + 2 * n +
      2 * activeCount S_bits * d * d := by rfl

theorem approxQuadU_succ {n d T : ℕ} (θ θ₀ θ₁ p ε : ℝ) (A : Matrix (Fin n) (Fin d) ℝ)
    (w0 : Fin n → ℝ)
    (ω : ApproxQuadSpace n d T (blowUpDof θ (p + 4))
      (coarseBranch θ₁ (p + 4)) (blowUpDof θ₁ (p + 4 + 4)) (coarseDepth θ₀))
    (t : Fin T) (i : Fin n) :
    let C := CFC.sqrt (approxQuadQ θ θ₀ θ₁ p ε A w0 ω t.castSucc).covariancePseudoInverse
    approxQuadU θ θ₀ θ₁ p ε A w0 ω t.succ i =
      approxQuadU θ θ₀ θ₁ p ε A w0 ω t.castSucc i *
        (((ω.2 t).1 *ᵥ (C *ᵥ A i)) ⬝ᵥ ((ω.2 t).1 *ᵥ (C *ᵥ A i))) := by rfl

theorem approxQuadV_succ {n d T : ℕ} (θ θ₀ θ₁ p ε : ℝ) (A : Matrix (Fin n) (Fin d) ℝ)
    (w0 : Fin n → ℝ)
    (ω : ApproxQuadSpace n d T (blowUpDof θ (p + 4))
      (coarseBranch θ₁ (p + 4)) (blowUpDof θ₁ (p + 4 + 4)) (coarseDepth θ₀))
    (t : Fin T) (i : Fin n) :
    approxQuadV θ θ₀ θ₁ p ε A w0 ω t.succ i =
      approxQuadV θ θ₀ θ₁ p ε A w0 ω t.castSucc i *
        (A i ⬝ᵥ ((approxQuadQ θ θ₀ θ₁ p ε A w0 ω t.castSucc).covariancePseudoInverse *ᵥ A i)) := by
  rfl

theorem approxQuadQ_succ {n d T : ℕ} (θ θ₀ θ₁ p ε : ℝ) (A : Matrix (Fin n) (Fin d) ℝ)
    (w0 : Fin n → ℝ)
    (ω : ApproxQuadSpace n d T (blowUpDof θ (p + 4))
      (coarseBranch θ₁ (p + 4)) (blowUpDof θ₁ (p + 4 + 4)) (coarseDepth θ₀))
    (t : Fin T) :
    let u_next := approxQuadU θ θ₀ θ₁ p ε A w0 ω t.succ
    let v_next := approxQuadV θ θ₀ θ₁ p ε A w0 ω t.succ
    let M_u := Matrix.diagonal (fun i ↦ Real.sqrt (u_next i)) * A
    let M_v := Matrix.diagonal (fun i ↦ Real.sqrt (v_next i)) * A
    let τ' := fun i ↦ (n : ℝ) ^ (2 * θ) * coarseAlgEst θ₀ θ₁ (p + 4) M_u (ω.2 t).2.1 i
    let p_s := leverageSampleProb τ' (leverageSampleAlpha d ε ((n : ℝ) ^ (-(p + 4)) / 2))
    let S_mat := leverageSampleDiag p_s (bernoulliOfUniform p_s (ω.2 t).2.2)
    approxQuadQ θ θ₀ θ₁ p ε A w0 ω t.succ = (S_mat * M_v)ᵀ * (S_mat * M_v) := by rfl

theorem approxQuadStepOps_succ {n d T : ℕ} (θ θ₀ θ₁ p ε : ℝ) (A : Matrix (Fin n) (Fin d) ℝ)
    (w0 : Fin n → ℝ)
    (ω : ApproxQuadSpace n d T (blowUpDof θ (p + 4))
      (coarseBranch θ₁ (p + 4)) (blowUpDof θ₁ (p + 4 + 4)) (coarseDepth θ₀))
    (t : Fin T) :
    let u_next := approxQuadU θ θ₀ θ₁ p ε A w0 ω t.succ
    let M_u := Matrix.diagonal (fun i ↦ Real.sqrt (u_next i)) * A
    let τ' := fun i ↦ (n : ℝ) ^ (2 * θ) * coarseAlgEst θ₀ θ₁ (p + 4) M_u (ω.2 t).2.1 i
    let p_s := leverageSampleProb τ' (leverageSampleAlpha d ε ((n : ℝ) ^ (-(p + 4)) / 2))
    let S_bits := bernoulliOfUniform p_s (ω.2 t).2.2
    let k := blowUpDof θ (p + 4)
    approxQuadStepOps θ θ₀ θ₁ p ε A w0 ω t.succ =
      2 * d * d * d + 2 * d * d * k + 2 * n * d * k + 2 * n * k + n +
      n * d + n + coarseAlgOps θ₀ θ₁ (p + 4) M_u (ω.2 t).2.1 + 2 * n +
      activeCount S_bits * ((2 * d * d + d) * (t.val + 1)) +
      2 * activeCount S_bits * d * d := by rfl

/-- Adaptivity: `approxQuadState` at round `t` depends only on `ω.1` and `ω.2 r` for `r < t`. -/
theorem approxQuadState_congr {n d T₁ T₂ : ℕ} (θ θ₀ θ₁ p ε : ℝ)
    (A : Matrix (Fin n) (Fin d) ℝ) (w0 : Fin n → ℝ)
    {ω₁ : ApproxQuadSpace n d T₁ (blowUpDof θ (p + 4))
      (coarseBranch θ₁ (p + 4)) (blowUpDof θ₁ (p + 4 + 4)) (coarseDepth θ₀)}
    {ω₂ : ApproxQuadSpace n d T₂ (blowUpDof θ (p + 4))
      (coarseBranch θ₁ (p + 4)) (blowUpDof θ₁ (p + 4 + 4)) (coarseDepth θ₀)}
    (h1 : ω₁.1 = ω₂.1) :
    ∀ (t : ℕ) (ht₁ : t ≤ T₁) (ht₂ : t ≤ T₂),
      (∀ (r : ℕ) (hr₁ : r < t), ω₁.2 ⟨r, by omega⟩ = ω₂.2 ⟨r, by omega⟩) →
      approxQuadState θ θ₀ θ₁ p ε A w0 ω₁ t ht₁ = approxQuadState θ θ₀ θ₁ p ε A w0 ω₂ t ht₂
  | 0, _, _, _ => by unfold approxQuadState; rw [h1]
  | t + 1, ht₁, ht₂, h2 => by
      have hih := approxQuadState_congr θ θ₀ θ₁ p ε A w0 h1 t
        (Nat.le_of_succ_le ht₁) (Nat.le_of_succ_le ht₂)
        (fun r hr ↦ h2 r (Nat.lt_succ_of_lt hr))
      have hstep := h2 t (Nat.lt_succ_self t)
      unfold approxQuadState
      rw [hih, hstep]

/-- Exact product formula for `approxQuadV`: `v^(t)_i = w0_i * ∏_{j < t} a_iᵀ (Q̃^(j))⁺ a_i`. -/
theorem approxQuadV_eq_prod {n d T : ℕ} (θ θ₀ θ₁ p ε : ℝ) (A : Matrix (Fin n) (Fin d) ℝ)
    (w0 : Fin n → ℝ)
    (ω : ApproxQuadSpace n d T (blowUpDof θ (p + 4))
      (coarseBranch θ₁ (p + 4)) (blowUpDof θ₁ (p + 4 + 4)) (coarseDepth θ₀)) :
    ∀ (t : ℕ) (ht : t ≤ T) (i : Fin n),
      (approxQuadState θ θ₀ θ₁ p ε A w0 ω t ht).2.2.1 i =
        w0 i * ∏ j : Fin t,
          A i ⬝ᵥ ((approxQuadQ θ θ₀ θ₁ p ε A w0 ω ⟨j.val, by omega⟩).covariancePseudoInverse *ᵥ
            A i)
  | 0, _, i => by simp [approxQuadState, approxQuadInit]
  | t + 1, ht, i => by
      have hih := approxQuadV_eq_prod θ θ₀ θ₁ p ε A w0 ω t (Nat.le_of_succ_le ht) i
      change (approxQuadState θ θ₀ θ₁ p ε A w0 ω t (Nat.le_of_succ_le ht)).2.2.1 i *
          (A i ⬝ᵥ ((approxQuadState θ θ₀ θ₁ p ε A w0 ω t
            (Nat.le_of_succ_le ht)).1.covariancePseudoInverse *ᵥ A i)) = _
      rw [hih, Fin.prod_univ_castSucc, mul_assoc]
      rfl

/-- Adaptive `χ²` product blow-up ratio for row `i` at step `j` of Algorithm 2. -/
noncomputable def approxQuadRatioY {n d T : ℕ} (hd : 1 ≤ d) (θ θ₀ θ₁ p ε : ℝ)
    (A : Matrix (Fin n) (Fin d) ℝ) (w0 : Fin n → ℝ) (i : Fin n) (j : Fin T)
    (ω : ApproxQuadSpace n d T (blowUpDof θ (p + 4))
      (coarseBranch θ₁ (p + 4)) (blowUpDof θ₁ (p + 4 + 4)) (coarseDepth θ₀)) : ℝ :=
  let Q_j := approxQuadQ θ θ₀ θ₁ p ε A w0 ω j.castSucc
  let z := CFC.sqrt Q_j.covariancePseudoInverse *ᵥ A i
  let G := (ω.2 j).1
  let e0 : Fin d → ℝ := Pi.single ⟨0, by omega⟩ 1
  if z ⬝ᵥ z = 0 then (G *ᵥ e0) ⬝ᵥ (G *ᵥ e0) else ((G *ᵥ z) ⬝ᵥ (G *ᵥ z)) / (z ⬝ᵥ z)

theorem approxQuadRatioY_eq {n d T : ℕ} (hd : 1 ≤ d) (θ θ₀ θ₁ p ε : ℝ)
    (A : Matrix (Fin n) (Fin d) ℝ) (w0 : Fin n → ℝ) (i : Fin n) (j : Fin T)
    (ω : ApproxQuadSpace n d T (blowUpDof θ (p + 4))
      (coarseBranch θ₁ (p + 4)) (blowUpDof θ₁ (p + 4 + 4)) (coarseDepth θ₀)) :
    let Q_j := approxQuadQ θ θ₀ θ₁ p ε A w0 ω j.castSucc
    let z := CFC.sqrt Q_j.covariancePseudoInverse *ᵥ A i
    let G := (ω.2 j).1
    let e0 : Fin d → ℝ := Pi.single ⟨0, by omega⟩ 1
    approxQuadRatioY hd θ θ₀ θ₁ p ε A w0 i j ω =
      if z ⬝ᵥ z = 0 then (G *ᵥ e0) ⬝ᵥ (G *ᵥ e0) else ((G *ᵥ z) ⬝ᵥ (G *ᵥ z)) / (z ⬝ᵥ z) := by rfl

theorem approxQuadQ_eq_fst {n d T : ℕ} (θ θ₀ θ₁ p ε : ℝ) (A : Matrix (Fin n) (Fin d) ℝ)
    (w0 : Fin n → ℝ)
    (ω : ApproxQuadSpace n d T (blowUpDof θ (p + 4))
      (coarseBranch θ₁ (p + 4)) (blowUpDof θ₁ (p + 4 + 4)) (coarseDepth θ₀))
    (t : Fin (T + 1)) :
    approxQuadQ θ θ₀ θ₁ p ε A w0 ω t =
      (approxQuadState θ θ₀ θ₁ p ε A w0 ω t.val (Nat.le_of_lt_succ t.isLt)).1 := by rfl

theorem approxQuadU_eq_state {n d T : ℕ} (θ θ₀ θ₁ p ε : ℝ) (A : Matrix (Fin n) (Fin d) ℝ)
    (w0 : Fin n → ℝ)
    (ω : ApproxQuadSpace n d T (blowUpDof θ (p + 4))
      (coarseBranch θ₁ (p + 4)) (blowUpDof θ₁ (p + 4 + 4)) (coarseDepth θ₀))
    (t : Fin (T + 1)) :
    approxQuadU θ θ₀ θ₁ p ε A w0 ω t =
      (approxQuadState θ θ₀ θ₁ p ε A w0 ω t.val (Nat.le_of_lt_succ t.isLt)).2.1 := by rfl

theorem approxQuadV_eq_state {n d T : ℕ} (θ θ₀ θ₁ p ε : ℝ) (A : Matrix (Fin n) (Fin d) ℝ)
    (w0 : Fin n → ℝ)
    (ω : ApproxQuadSpace n d T (blowUpDof θ (p + 4))
      (coarseBranch θ₁ (p + 4)) (blowUpDof θ₁ (p + 4 + 4)) (coarseDepth θ₀))
    (t : Fin (T + 1)) :
    approxQuadV θ θ₀ θ₁ p ε A w0 ω t =
      (approxQuadState θ θ₀ θ₁ p ε A w0 ω t.val (Nat.le_of_lt_succ t.isLt)).2.2.1 := by rfl

/-! ### Section 4: Joint measurability in `(w0, ω)` -/

/-- Helper: measurability of `G ↦ ‖G v‖_2^2` on `Matrix (Fin k) (Fin d) ℝ`. -/
theorem measurable_sq_norm_mat_mulVec {k d : ℕ} (v : Fin d → ℝ) :
    Measurable (fun G : Matrix (Fin k) (Fin d) ℝ ↦ (G *ᵥ v) ⬝ᵥ (G *ᵥ v)) := by
  have hr : ∀ r : Fin k, Measurable (fun G : Matrix (Fin k) (Fin d) ℝ ↦ (G *ᵥ v) r) := fun r ↦ by
    simp only [Matrix.mulVec, dotProduct]
    exact Finset.measurable_sum _ fun c _ ↦ (measurable_matrix_entry r c).mul measurable_const
  exact Finset.measurable_sum _ fun r _ ↦ (hr r).mul (hr r)

/-- Joint measurability of `approxQuadInit` in `(w0, init)`. -/
theorem measurable_approxQuadInit {n d : ℕ} (θ₀ θ₁ p ε : ℝ) (A : Matrix (Fin n) (Fin d) ℝ) :
    Measurable (fun x : (Fin n → ℝ) × ApproxQuadInitSpace n d (coarseBranch θ₁ (p + 4))
        (blowUpDof θ₁ (p + 4 + 4)) (coarseDepth θ₀) ↦
      approxQuadInit θ₀ θ₁ p ε A x.1 x.2) := by
  unfold approxQuadInit
  dsimp only
  let Dom := (Fin n → ℝ) × ApproxQuadInitSpace n d (coarseBranch θ₁ (p + 4))
    (blowUpDof θ₁ (p + 4 + 4)) (coarseDepth θ₀)
  have hm_M0 : Measurable (fun x : Dom ↦
      Matrix.diagonal (fun i ↦ Real.sqrt (x.1 i)) * A) := by
    refine Measurable.of_eval fun i ↦ Measurable.of_eval fun c ↦ ?_
    simp only [Matrix.diagonal_mul]
    exact (((measurable_pi_apply i).comp measurable_fst).sqrt).mul measurable_const
  have hm_τ : Measurable (fun x : Dom ↦
      coarseAlgEst θ₀ θ₁ (p + 4) (Matrix.diagonal (fun i ↦ Real.sqrt (x.1 i)) * A) x.2.1) :=
    (measurable_coarseAlgEst_joint θ₀ θ₁ (p + 4)).comp
      (hm_M0.prodMk (measurable_fst.comp measurable_snd))
  have hm_p : Measurable (fun x : Dom ↦
      leverageSampleProb
        (coarseAlgEst θ₀ θ₁ (p + 4) (Matrix.diagonal (fun i ↦ Real.sqrt (x.1 i)) * A) x.2.1)
        (leverageSampleAlpha d ε ((n : ℝ) ^ (-(p + 4)) / 2))) := by
    refine Measurable.of_eval fun i ↦ ?_
    simp_rw [leverageSampleProb_eq]
    exact measurable_const.min (((measurable_pi_apply i).comp hm_τ).div_const _)
  have hm_bits : Measurable (fun x : Dom ↦
      bernoulliOfUniform
        (leverageSampleProb
          (coarseAlgEst θ₀ θ₁ (p + 4) (Matrix.diagonal (fun i ↦ Real.sqrt (x.1 i)) * A) x.2.1)
          (leverageSampleAlpha d ε ((n : ℝ) ^ (-(p + 4)) / 2)))
        x.2.2) :=
    measurable_bernoulliOfUniform_pair.comp
      (hm_p.prodMk (measurable_snd.comp measurable_snd))
  have hm_Q := (measurable_sampled_weightedGram A).comp
    (hm_p.prodMk ((measurable_snd.comp measurable_snd).prodMk measurable_fst))
  have hm_cops : Measurable (fun x : Dom ↦
      coarseAlgOps θ₀ θ₁ (p + 4) (Matrix.diagonal (fun i ↦ Real.sqrt (x.1 i)) * A) x.2.1) :=
    (measurable_coarseAlgOps_joint θ₀ θ₁ (p + 4)).comp
      (hm_M0.prodMk (measurable_fst.comp measurable_snd))
  have hm_ac := (measurable_activeCount n).comp hm_bits
  have hm_ops : Measurable (fun x : Dom ↦
      n * d + n +
        coarseAlgOps θ₀ θ₁ (p + 4) (Matrix.diagonal (fun i ↦ Real.sqrt (x.1 i)) * A) x.2.1 +
        2 * n +
        2 * activeCount (bernoulliOfUniform
          (leverageSampleProb
            (coarseAlgEst θ₀ θ₁ (p + 4) (Matrix.diagonal (fun i ↦ Real.sqrt (x.1 i)) * A) x.2.1)
            (leverageSampleAlpha d ε ((n : ℝ) ^ (-(p + 4)) / 2)))
          x.2.2) * d * d) :=
    (((measurable_const.add hm_cops).add measurable_const).add
      (((measurable_const.mul hm_ac).mul measurable_const).mul measurable_const))
  exact hm_Q.prodMk (measurable_fst.prodMk (measurable_fst.prodMk hm_ops))

/-- Joint measurability of `approxQuadStep` in `(st, step)`. -/
theorem measurable_approxQuadStep {n d : ℕ} (θ θ₀ θ₁ p ε : ℝ) (A : Matrix (Fin n) (Fin d) ℝ)
    (t : ℕ) :
    Measurable (fun x : (Matrix (Fin d) (Fin d) ℝ × (Fin n → ℝ) × (Fin n → ℝ) × ℕ) ×
        ApproxQuadStepSpace n d (blowUpDof θ (p + 4))
          (coarseBranch θ₁ (p + 4)) (blowUpDof θ₁ (p + 4 + 4)) (coarseDepth θ₀) ↦
      approxQuadStep θ θ₀ θ₁ p ε A t x.1 x.2) := by
  unfold approxQuadStep
  dsimp only
  let Dom := (Matrix (Fin d) (Fin d) ℝ × (Fin n → ℝ) × (Fin n → ℝ) × ℕ) ×
    ApproxQuadStepSpace n d (blowUpDof θ (p + 4))
      (coarseBranch θ₁ (p + 4)) (blowUpDof θ₁ (p + 4 + 4)) (coarseDepth θ₀)
  have hm_Qprev : Measurable (fun x : Dom ↦ x.1.1) := measurable_fst.comp measurable_fst
  have hm_uprev : Measurable (fun x : Dom ↦ x.1.2.1) :=
    measurable_fst.comp (measurable_snd.comp measurable_fst)
  have hm_vprev : Measurable (fun x : Dom ↦ x.1.2.2.1) :=
    measurable_fst.comp (measurable_snd.comp (measurable_snd.comp measurable_fst))
  have hm_G : Measurable (fun x : Dom ↦ x.2.1) := measurable_fst.comp measurable_snd
  have hm_ωc : Measurable (fun x : Dom ↦ x.2.2.1) :=
    measurable_fst.comp (measurable_snd.comp measurable_snd)
  have hm_usamp : Measurable (fun x : Dom ↦ x.2.2.2) :=
    measurable_snd.comp (measurable_snd.comp measurable_snd)
  have hm_pinv : Measurable (fun x : Dom ↦ x.1.1.covariancePseudoInverse) :=
    Matrix.measurable_covariancePseudoInverse.comp hm_Qprev
  have hm_sqrt : Measurable (fun x : Dom ↦ CFC.sqrt x.1.1.covariancePseudoInverse) :=
    (measurable_sqrt_covariancePseudoInverse d).comp hm_Qprev
  have hm_unext : Measurable (fun x : Dom ↦
      fun i : Fin n ↦ x.1.2.1 i *
        ((x.2.1 *ᵥ (CFC.sqrt x.1.1.covariancePseudoInverse *ᵥ A i)) ⬝ᵥ
          (x.2.1 *ᵥ (CFC.sqrt x.1.1.covariancePseudoInverse *ᵥ A i)))) := by
    refine Measurable.of_eval fun i ↦ ?_
    have hm_coord : ∀ r : Fin (blowUpDof θ (p + 4)),
        Measurable (fun x : Dom ↦
          (x.2.1 *ᵥ (CFC.sqrt x.1.1.covariancePseudoInverse *ᵥ A i)) r) := fun r ↦ by
      simp only [Matrix.mulVec, dotProduct]
      refine Finset.measurable_sum _ fun j _ ↦ ?_
      exact ((measurable_matrix_entry r j).comp hm_G).mul
        (Finset.measurable_sum _ fun c _ ↦
          ((measurable_matrix_entry j c).comp hm_sqrt).mul measurable_const)
    exact ((measurable_pi_apply i).comp hm_uprev).mul
      (Finset.measurable_sum _ fun r _ ↦ (hm_coord r).mul (hm_coord r))
  have hm_vnext : Measurable (fun x : Dom ↦
      fun i : Fin n ↦ x.1.2.2.1 i * (A i ⬝ᵥ (x.1.1.covariancePseudoInverse *ᵥ A i))) := by
    refine Measurable.of_eval fun i ↦ ?_
    have hm_q : Measurable (fun x : Dom ↦ A i ⬝ᵥ (x.1.1.covariancePseudoInverse *ᵥ A i)) := by
      simp only [dotProduct, Matrix.mulVec]
      exact Finset.measurable_sum _ fun r _ ↦ measurable_const.mul
        (Finset.measurable_sum _ fun c _ ↦
          ((measurable_matrix_entry r c).comp hm_pinv).mul measurable_const)
    exact ((measurable_pi_apply i).comp hm_vprev).mul hm_q
  have hm_Mu : Measurable (fun x : Dom ↦
      Matrix.diagonal (fun i ↦ Real.sqrt (x.1.2.1 i *
        ((x.2.1 *ᵥ (CFC.sqrt x.1.1.covariancePseudoInverse *ᵥ A i)) ⬝ᵥ
          (x.2.1 *ᵥ (CFC.sqrt x.1.1.covariancePseudoInverse *ᵥ A i))))) * A) := by
    refine Measurable.of_eval fun i ↦ Measurable.of_eval fun c ↦ ?_
    simp only [Matrix.diagonal_mul]
    exact (((measurable_pi_apply i).comp hm_unext).sqrt).mul measurable_const
  have hm_τc := (measurable_coarseAlgEst_joint θ₀ θ₁ (p + 4)).comp (hm_Mu.prodMk hm_ωc)
  have hm_p : Measurable (fun x : Dom ↦
      leverageSampleProb
        (fun i ↦ (n : ℝ) ^ (2 * θ) *
          coarseAlgEst θ₀ θ₁ (p + 4)
            (Matrix.diagonal (fun i ↦ Real.sqrt (x.1.2.1 i *
              ((x.2.1 *ᵥ (CFC.sqrt x.1.1.covariancePseudoInverse *ᵥ A i)) ⬝ᵥ
                (x.2.1 *ᵥ (CFC.sqrt x.1.1.covariancePseudoInverse *ᵥ A i))))) * A)
            x.2.2.1 i)
        (leverageSampleAlpha d ε ((n : ℝ) ^ (-(p + 4)) / 2))) := by
    refine Measurable.of_eval fun i ↦ ?_
    simp_rw [leverageSampleProb_eq]
    exact measurable_const.min
      ((measurable_const.mul ((measurable_pi_apply i).comp hm_τc)).div_const _)
  have hm_bits := measurable_bernoulliOfUniform_pair.comp (hm_p.prodMk hm_usamp)
  have hm_Qnext := (measurable_sampled_weightedGram A).comp (hm_p.prodMk (hm_usamp.prodMk hm_vnext))
  have hm_cops := (measurable_coarseAlgOps_joint θ₀ θ₁ (p + 4)).comp (hm_Mu.prodMk hm_ωc)
  have hm_ac := (measurable_activeCount n).comp hm_bits
  let k := blowUpDof θ (p + 4)
  have hm_ops : Measurable (fun x : Dom ↦
      2 * d * d * d + 2 * d * d * k + 2 * n * d * k + 2 * n * k + n +
      n * d + n +
      coarseAlgOps θ₀ θ₁ (p + 4)
        (Matrix.diagonal (fun i ↦ Real.sqrt (x.1.2.1 i *
          ((x.2.1 *ᵥ (CFC.sqrt x.1.1.covariancePseudoInverse *ᵥ A i)) ⬝ᵥ
            (x.2.1 *ᵥ (CFC.sqrt x.1.1.covariancePseudoInverse *ᵥ A i))))) * A)
        x.2.2.1 +
      2 * n +
      activeCount (bernoulliOfUniform
        (leverageSampleProb
          (fun i ↦ (n : ℝ) ^ (2 * θ) *
            coarseAlgEst θ₀ θ₁ (p + 4)
              (Matrix.diagonal (fun i ↦ Real.sqrt (x.1.2.1 i *
                ((x.2.1 *ᵥ (CFC.sqrt x.1.1.covariancePseudoInverse *ᵥ A i)) ⬝ᵥ
                  (x.2.1 *ᵥ (CFC.sqrt x.1.1.covariancePseudoInverse *ᵥ A i))))) * A)
              x.2.2.1 i)
          (leverageSampleAlpha d ε ((n : ℝ) ^ (-(p + 4)) / 2)))
        x.2.2.2) * ((2 * d * d + d) * (t + 1)) +
      2 * activeCount (bernoulliOfUniform
        (leverageSampleProb
          (fun i ↦ (n : ℝ) ^ (2 * θ) *
            coarseAlgEst θ₀ θ₁ (p + 4)
              (Matrix.diagonal (fun i ↦ Real.sqrt (x.1.2.1 i *
                ((x.2.1 *ᵥ (CFC.sqrt x.1.1.covariancePseudoInverse *ᵥ A i)) ⬝ᵥ
                  (x.2.1 *ᵥ (CFC.sqrt x.1.1.covariancePseudoInverse *ᵥ A i))))) * A)
              x.2.2.1 i)
          (leverageSampleAlpha d ε ((n : ℝ) ^ (-(p + 4)) / 2)))
        x.2.2.2) * d * d) :=
    (((((measurable_const.add hm_cops).add measurable_const).add
      (hm_ac.mul measurable_const)).add
        (((measurable_const.mul hm_ac).mul measurable_const).mul measurable_const)))
  exact hm_Qnext.prodMk (hm_unext.prodMk (hm_vnext.prodMk hm_ops))

/-- Joint measurability of `approxQuadState` in `(w0, ω)` for every round `t ≤ T`. -/
theorem measurable_approxQuadState {n d T : ℕ} (θ θ₀ θ₁ p ε : ℝ) (A : Matrix (Fin n) (Fin d) ℝ) :
    ∀ (t : ℕ) (ht : t ≤ T),
      Measurable (fun x : (Fin n → ℝ) × ApproxQuadSpace n d T (blowUpDof θ (p + 4))
          (coarseBranch θ₁ (p + 4)) (blowUpDof θ₁ (p + 4 + 4)) (coarseDepth θ₀) ↦
        approxQuadState θ θ₀ θ₁ p ε A x.1 x.2 t ht)
  | 0, _ => by
      let Dom := (Fin n → ℝ) × ApproxQuadSpace n d T (blowUpDof θ (p + 4))
        (coarseBranch θ₁ (p + 4)) (blowUpDof θ₁ (p + 4 + 4)) (coarseDepth θ₀)
      let f0 : Dom → (Fin n → ℝ) × ApproxQuadInitSpace n d (coarseBranch θ₁ (p + 4))
          (blowUpDof θ₁ (p + 4 + 4)) (coarseDepth θ₀) := fun x ↦ (x.1, x.2.1)
      have hf0 : Measurable f0 := measurable_fst.prodMk (measurable_fst.comp measurable_snd)
      have h0 : (fun x : Dom ↦ approxQuadState θ θ₀ θ₁ p ε A x.1 x.2 0 (Nat.zero_le T)) =
          (fun y ↦ approxQuadInit θ₀ θ₁ p ε A y.1 y.2) ∘ f0 := rfl
      rw [h0]
      exact (measurable_approxQuadInit θ₀ θ₁ p ε A).comp hf0
  | t + 1, ht => by
      let Dom := (Fin n → ℝ) × ApproxQuadSpace n d T (blowUpDof θ (p + 4))
        (coarseBranch θ₁ (p + 4)) (blowUpDof θ₁ (p + 4 + 4)) (coarseDepth θ₀)
      let fstep : Dom → (Matrix (Fin d) (Fin d) ℝ × (Fin n → ℝ) × (Fin n → ℝ) × ℕ) ×
          ApproxQuadStepSpace n d (blowUpDof θ (p + 4))
            (coarseBranch θ₁ (p + 4)) (blowUpDof θ₁ (p + 4 + 4)) (coarseDepth θ₀) :=
        fun x ↦ (approxQuadState θ θ₀ θ₁ p ε A x.1 x.2 t (Nat.le_of_succ_le ht), x.2.2 ⟨t, ht⟩)
      have hfstep : Measurable fstep :=
        (measurable_approxQuadState θ θ₀ θ₁ p ε A t (Nat.le_of_succ_le ht)).prodMk
          ((measurable_pi_apply (⟨t, ht⟩ : Fin T)).comp (measurable_snd.comp measurable_snd))
      have hs : (fun x : Dom ↦ approxQuadState θ θ₀ θ₁ p ε A x.1 x.2 (t + 1) ht) =
          (fun y ↦ approxQuadStep θ θ₀ θ₁ p ε A t y.1 y.2) ∘ fstep := rfl
      rw [hs]
      exact (measurable_approxQuadStep θ θ₀ θ₁ p ε A t).comp hfstep

theorem measurable_approxQuadQ {n d T : ℕ} (θ θ₀ θ₁ p ε : ℝ) (A : Matrix (Fin n) (Fin d) ℝ)
    (t : Fin (T + 1)) :
    Measurable (fun x : (Fin n → ℝ) × ApproxQuadSpace n d T (blowUpDof θ (p + 4))
        (coarseBranch θ₁ (p + 4)) (blowUpDof θ₁ (p + 4 + 4)) (coarseDepth θ₀) ↦
      approxQuadQ θ θ₀ θ₁ p ε A x.1 x.2 t) :=
  measurable_fst.comp (measurable_approxQuadState θ θ₀ θ₁ p ε A t.val (Nat.le_of_lt_succ t.isLt))

theorem measurable_approxQuadU {n d T : ℕ} (θ θ₀ θ₁ p ε : ℝ) (A : Matrix (Fin n) (Fin d) ℝ)
    (t : Fin (T + 1)) :
    Measurable (fun x : (Fin n → ℝ) × ApproxQuadSpace n d T (blowUpDof θ (p + 4))
        (coarseBranch θ₁ (p + 4)) (blowUpDof θ₁ (p + 4 + 4)) (coarseDepth θ₀) ↦
      approxQuadU θ θ₀ θ₁ p ε A x.1 x.2 t) :=
  measurable_fst.comp (measurable_snd.comp
    (measurable_approxQuadState θ θ₀ θ₁ p ε A t.val (Nat.le_of_lt_succ t.isLt)))

theorem measurable_approxQuadV {n d T : ℕ} (θ θ₀ θ₁ p ε : ℝ) (A : Matrix (Fin n) (Fin d) ℝ)
    (t : Fin (T + 1)) :
    Measurable (fun x : (Fin n → ℝ) × ApproxQuadSpace n d T (blowUpDof θ (p + 4))
        (coarseBranch θ₁ (p + 4)) (blowUpDof θ₁ (p + 4 + 4)) (coarseDepth θ₀) ↦
      approxQuadV θ θ₀ θ₁ p ε A x.1 x.2 t) :=
  measurable_fst.comp (measurable_snd.comp (measurable_snd.comp
    (measurable_approxQuadState θ θ₀ θ₁ p ε A t.val (Nat.le_of_lt_succ t.isLt))))

theorem measurable_approxQuadStepOps {n d T : ℕ} (θ θ₀ θ₁ p ε : ℝ) (A : Matrix (Fin n) (Fin d) ℝ)
    (t : Fin (T + 1)) :
    Measurable (fun x : (Fin n → ℝ) × ApproxQuadSpace n d T (blowUpDof θ (p + 4))
        (coarseBranch θ₁ (p + 4)) (blowUpDof θ₁ (p + 4 + 4)) (coarseDepth θ₀) ↦
      approxQuadStepOps θ θ₀ θ₁ p ε A x.1 x.2 t) :=
  measurable_snd.comp (measurable_snd.comp (measurable_snd.comp
    (measurable_approxQuadState θ θ₀ θ₁ p ε A t.val (Nat.le_of_lt_succ t.isLt))))

end

end Papers.arxiv_2501_01801
