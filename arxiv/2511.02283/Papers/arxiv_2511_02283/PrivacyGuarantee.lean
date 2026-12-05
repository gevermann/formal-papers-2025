module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Zichong Ou, Dandan Wang, Zixuan Liu, and
Jie Lu, "Distributed Nonconvex Optimization with Double Privacy Protection and Exact
Convergence", arXiv:2511.02283 (v1), https://arxiv.org/abs/2511.02283. Original paper copyright
(c) 2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2511_02283.Algorithm
public import Papers.arxiv_2511_02283.LaplacePrivacy
public import Papers.arxiv_2511_02283.PathGraph

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Finite-Horizon Observation Transcripts and Trajectory Sensitivity

Finite-horizon observation transcript maps and probability laws, deterministic dual-state
reconstruction, off-node primal invariance, and nodewise geometric trajectory sensitivity under
identical observations from Zichong Ou, Dandan Wang, Zixuan Liu, and Jie Lu, *Distributed Nonconvex
Optimization with Double Privacy Protection and Exact Convergence* (`arXiv:2511.02283v1`), proved
under standard Lean axioms.

## Main declarations

- **Observation transcript maps and laws**: `horizonNoiseW`, `horizonNoiseE`,
  `dpp2GenTranscript`, `dpp2Transcript`, `dpp2GenTranscript_self`,
  `continuous_dpp2GenTranscript`, `continuous_dpp2Transcript`, `measurable_dpp2GenTranscript`,
  `measurable_dpp2Transcript`, `dpp2GenTranscriptMeasure`, `dpp2TranscriptMeasure`,
  `dpp2GenTranscriptMeasure_self`, `isProbabilityMeasure_dpp2GenTranscriptMeasure`,
  `isProbabilityMeasure_dpp2TranscriptMeasure`.
- **Trajectory sensitivity under identical transcripts**: `dpp2GenState_dual_eq_of_msgY_eq`,
  `dpp2State_dual_eq_of_msgY_eq`, `dpp2GenState_primal_succ_eq_of_msgs`,
  `dpp2State_primal_succ_eq_of_msgs`, `dpp2GenState_noise_diff_of_same_msgs`,
  `dpp2State_noise_diff_of_same_msgs`, `dpp2GenState_primal_diff_succ_of_same_msgs`,
  `dpp2State_primal_diff_succ_of_same_msgs`, `dpp2GenState_slice_eq_of_ne_of_same_msgs`,
  `dpp2State_slice_eq_of_ne_of_same_msgs`, `dpp2GenState_sensitivity_le_of_same_msgs`,
  `dpp2State_sensitivity_le_of_same_msgs`.

## Source correspondence

From `single-column_SupplementaryMaterial.tex`
(`arXiv:2511.02283v1`), proved under standard Lean axioms:
- Algorithm 1 and Appendix observation model:
  `dpp2GenTranscript`, `dpp2Transcript`, `dpp2GenTranscriptMeasure`, `dpp2TranscriptMeasure`.
- Appendix eqs. (60)–(64):
  `dpp2GenState_dual_eq_of_msgY_eq`, `dpp2State_dual_eq_of_msgY_eq`,
  `dpp2GenState_noise_diff_of_same_msgs`, `dpp2State_noise_diff_of_same_msgs`,
  `dpp2GenState_primal_diff_succ_of_same_msgs`, `dpp2State_primal_diff_succ_of_same_msgs`,
  `dpp2GenState_slice_eq_of_ne_of_same_msgs`, `dpp2State_slice_eq_of_ne_of_same_msgs`,
  `dpp2GenState_sensitivity_le_of_same_msgs`, `dpp2State_sensitivity_le_of_same_msgs`.

## Formalization Notes

- In Appendix eqs. (62)–(64), bounding the geometric sum by $(1 - (\alpha \bar{M})^k) /
  (1 - \alpha \bar{M})$ requires $\alpha \bar{M} < 1$ (`hαM : α * maxSmoothness M < 1`), made
  explicit in `dpp2GenState_sensitivity_le_of_same_msgs` and
  `dpp2State_sensitivity_le_of_same_msgs` (with the unguarded counterexample proved in
  `PrivacyParameters.lean`).
-/

public section

noncomputable section

namespace Papers.arxiv_2511_02283

open InnerProductSpace MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal Kronecker Matrix RealInnerProductSpace

/-! ### 1. Finite-Horizon Observation Transcript Map and Probability Law -/

section TranscriptModel

variable {N d : ℕ}

/-- Zero-padded primal-perturbation sequence $\mathbf{w}^k$ extracted from a $K$-round sample
$\omega$. -/
def horizonNoiseW {K : ℕ}
    (ω : Fin K → EuclideanSpace ℝ (Fin N × Fin d) × EuclideanSpace ℝ (Fin N × Fin d))
    (k : ℕ) : EuclideanSpace ℝ (Fin N × Fin d) :=
  if hk : k < K then (ω ⟨k, hk⟩).1 else 0

theorem horizonNoiseW_def {K : ℕ}
    (ω : Fin K → EuclideanSpace ℝ (Fin N × Fin d) × EuclideanSpace ℝ (Fin N × Fin d)) :
    horizonNoiseW ω = fun k ↦ if hk : k < K then (ω ⟨k, hk⟩).1 else 0 := by rfl

@[simp, grind =] theorem horizonNoiseW_apply {K : ℕ}
    (ω : Fin K → EuclideanSpace ℝ (Fin N × Fin d) × EuclideanSpace ℝ (Fin N × Fin d)) (k : ℕ) :
    horizonNoiseW ω k = if hk : k < K then (ω ⟨k, hk⟩).1 else 0 := by rfl

@[grind =] theorem horizonNoiseW_coe {K : ℕ}
    (ω : Fin K → EuclideanSpace ℝ (Fin N × Fin d) × EuclideanSpace ℝ (Fin N × Fin d))
    (t : Fin K) : horizonNoiseW ω t.1 = (ω t).1 := by
  simp [horizonNoiseW_apply, t.isLt]

/-- Zero-padded gradient-perturbation sequence $\mathbf{e}^k$ extracted from a $K$-round sample
$\omega$. -/
def horizonNoiseE {K : ℕ}
    (ω : Fin K → EuclideanSpace ℝ (Fin N × Fin d) × EuclideanSpace ℝ (Fin N × Fin d))
    (k : ℕ) : EuclideanSpace ℝ (Fin N × Fin d) :=
  if hk : k < K then (ω ⟨k, hk⟩).2 else 0

theorem horizonNoiseE_def {K : ℕ}
    (ω : Fin K → EuclideanSpace ℝ (Fin N × Fin d) × EuclideanSpace ℝ (Fin N × Fin d)) :
    horizonNoiseE ω = fun k ↦ if hk : k < K then (ω ⟨k, hk⟩).2 else 0 := by rfl

@[simp, grind =] theorem horizonNoiseE_apply {K : ℕ}
    (ω : Fin K → EuclideanSpace ℝ (Fin N × Fin d) × EuclideanSpace ℝ (Fin N × Fin d)) (k : ℕ) :
    horizonNoiseE ω k = if hk : k < K then (ω ⟨k, hk⟩).2 else 0 := by rfl

@[grind =] theorem horizonNoiseE_coe {K : ℕ}
    (ω : Fin K → EuclideanSpace ℝ (Fin N × Fin d) × EuclideanSpace ℝ (Fin N × Fin d))
    (t : Fin K) : horizonNoiseE ω t.1 = (ω t).2 := by
  simp [horizonNoiseE_apply, t.isLt]

/-- $K$-round transmitted observation transcript $\{(\mathbf{y}^t, \mathbf{z}^t)\}_{t=0}^{K-1}$
of the generalized two-tier algorithm `dpp2GenState`. -/
def dpp2GenTranscript (f : Fin N → EuclideanSpace ℝ (Fin d) → ℝ)
    (L : Matrix (Fin N × Fin d) (Fin N × Fin d) ℝ) (ρ τ α β : ℝ) (η : ℕ → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin N × Fin d)) (K : ℕ)
    (ω : Fin K → EuclideanSpace ℝ (Fin N × Fin d) × EuclideanSpace ℝ (Fin N × Fin d)) :
    Fin K → EuclideanSpace ℝ (Fin N × Fin d) × EuclideanSpace ℝ (Fin N × Fin d) :=
  fun t ↦
    let s := dpp2GenState f L ρ τ α β η (horizonNoiseW ω) (horizonNoiseE ω) x₀ t.1
    let y := dpp2MsgY (η t.1) s.1 s.2.1 (ω t).1
    (y, dpp2MsgZ f L ρ (η t.1) s.1 s.2.2 y (ω t).2)

theorem dpp2GenTranscript_def (f : Fin N → EuclideanSpace ℝ (Fin d) → ℝ)
    (L : Matrix (Fin N × Fin d) (Fin N × Fin d) ℝ) (ρ τ α β : ℝ) (η : ℕ → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin N × Fin d)) (K : ℕ) :
    dpp2GenTranscript f L ρ τ α β η x₀ K = fun ω t ↦
      let s := dpp2GenState f L ρ τ α β η (horizonNoiseW ω) (horizonNoiseE ω) x₀ t.1
      let y := dpp2MsgY (η t.1) s.1 s.2.1 (ω t).1
      (y, dpp2MsgZ f L ρ (η t.1) s.1 s.2.2 y (ω t).2) := by rfl

@[simp, grind =] theorem dpp2GenTranscript_apply (f : Fin N → EuclideanSpace ℝ (Fin d) → ℝ)
    (L : Matrix (Fin N × Fin d) (Fin N × Fin d) ℝ) (ρ τ α β : ℝ) (η : ℕ → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin N × Fin d)) (K : ℕ)
    (ω : Fin K → EuclideanSpace ℝ (Fin N × Fin d) × EuclideanSpace ℝ (Fin N × Fin d)) (t : Fin K) :
    dpp2GenTranscript f L ρ τ α β η x₀ K ω t =
      let s := dpp2GenState f L ρ τ α β η (horizonNoiseW ω) (horizonNoiseE ω) x₀ t.1
      let y := dpp2MsgY (η t.1) s.1 s.2.1 (ω t).1
      (y, dpp2MsgZ f L ρ (η t.1) s.1 s.2.2 y (ω t).2) := by rfl

/-- $K$-round transmitted observation transcript $\{(\mathbf{y}^t, \mathbf{z}^t)\}_{t=0}^{K-1}$
of the standard two-tier algorithm `dpp2State`. -/
def dpp2Transcript (f : Fin N → EuclideanSpace ℝ (Fin d) → ℝ)
    (L : Matrix (Fin N × Fin d) (Fin N × Fin d) ℝ) (ρ α β : ℝ) (η : ℕ → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin N × Fin d)) (K : ℕ)
    (ω : Fin K → EuclideanSpace ℝ (Fin N × Fin d) × EuclideanSpace ℝ (Fin N × Fin d)) :
    Fin K → EuclideanSpace ℝ (Fin N × Fin d) × EuclideanSpace ℝ (Fin N × Fin d) :=
  fun t ↦
    let s := dpp2State f L ρ α β η (horizonNoiseW ω) (horizonNoiseE ω) x₀ t.1
    let y := dpp2MsgY (η t.1) s.1 s.2.1 (ω t).1
    (y, dpp2MsgZ f L ρ (η t.1) s.1 s.2.2 y (ω t).2)

theorem dpp2Transcript_def (f : Fin N → EuclideanSpace ℝ (Fin d) → ℝ)
    (L : Matrix (Fin N × Fin d) (Fin N × Fin d) ℝ) (ρ α β : ℝ) (η : ℕ → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin N × Fin d)) (K : ℕ) :
    dpp2Transcript f L ρ α β η x₀ K = fun ω t ↦
      let s := dpp2State f L ρ α β η (horizonNoiseW ω) (horizonNoiseE ω) x₀ t.1
      let y := dpp2MsgY (η t.1) s.1 s.2.1 (ω t).1
      (y, dpp2MsgZ f L ρ (η t.1) s.1 s.2.2 y (ω t).2) := by rfl

@[simp, grind =] theorem dpp2Transcript_apply (f : Fin N → EuclideanSpace ℝ (Fin d) → ℝ)
    (L : Matrix (Fin N × Fin d) (Fin N × Fin d) ℝ) (ρ α β : ℝ) (η : ℕ → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin N × Fin d)) (K : ℕ)
    (ω : Fin K → EuclideanSpace ℝ (Fin N × Fin d) × EuclideanSpace ℝ (Fin N × Fin d)) (t : Fin K) :
    dpp2Transcript f L ρ α β η x₀ K ω t =
      let s := dpp2State f L ρ α β η (horizonNoiseW ω) (horizonNoiseE ω) x₀ t.1
      let y := dpp2MsgY (η t.1) s.1 s.2.1 (ω t).1
      (y, dpp2MsgZ f L ρ (η t.1) s.1 s.2.2 y (ω t).2) := by rfl

/-- At $\tau = \rho \ne 0$, `dpp2GenTranscript` coincides with `dpp2Transcript`. -/
theorem dpp2GenTranscript_self (f : Fin N → EuclideanSpace ℝ (Fin d) → ℝ)
    (L : Matrix (Fin N × Fin d) (Fin N × Fin d) ℝ) {ρ : ℝ} (hρ : ρ ≠ 0) (α β : ℝ) (η : ℕ → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin N × Fin d)) (K : ℕ) :
    dpp2GenTranscript f L ρ ρ α β η x₀ K = dpp2Transcript f L ρ α β η x₀ K := by
  funext ω t
  simp only [dpp2GenTranscript_apply, dpp2Transcript_apply, dpp2GenState_self f L hρ]

private def genTraj (f : Fin N → EuclideanSpace ℝ (Fin d) → ℝ)
    (L : Matrix (Fin N × Fin d) (Fin N × Fin d) ℝ) (ρ α β : ℝ) (η : ℕ → ℝ)
    (nextD nextQ : ℕ → EuclideanSpace ℝ (Fin N × Fin d) → EuclideanSpace ℝ (Fin N × Fin d) →
      EuclideanSpace ℝ (Fin N × Fin d))
    (w e : ℕ → EuclideanSpace ℝ (Fin N × Fin d)) (x₀ : EuclideanSpace ℝ (Fin N × Fin d)) :
    ℕ → EuclideanSpace ℝ (Fin N × Fin d) × EuclideanSpace ℝ (Fin N × Fin d) ×
      EuclideanSpace ℝ (Fin N × Fin d)
  | 0 => (x₀, 0, 0)
  | k + 1 =>
    let s := genTraj f L ρ α β η nextD nextQ w e x₀ k
    let y := dpp2MsgY (η k) s.1 s.2.1 (w k)
    let z := dpp2MsgZ f L ρ (η k) s.1 s.2.2 y (e k)
    (dpp2NextX L α β s.1 (w k) z (e k), nextD k s.2.1 y, nextQ k s.2.2 y)

private lemma genTraj_eq_dpp2GenState (f : Fin N → EuclideanSpace ℝ (Fin d) → ℝ)
    (L : Matrix (Fin N × Fin d) (Fin N × Fin d) ℝ) (ρ τ α β : ℝ) (η : ℕ → ℝ)
    (w e : ℕ → EuclideanSpace ℝ (Fin N × Fin d)) (x₀ : EuclideanSpace ℝ (Fin N × Fin d)) :
    ∀ k : ℕ, genTraj f L ρ α β η (fun t ↦ dpp2GenNextD ρ τ (η t))
        (fun t ↦ dpp2GenNextQ L ρ τ (η t)) w e x₀ k =
      dpp2GenState f L ρ τ α β η w e x₀ k
  | 0 => by simp [genTraj]
  | k + 1 => by
    rw [genTraj, dpp2GenState_succ]; dsimp only
    rw [genTraj_eq_dpp2GenState f L ρ τ α β η w e x₀ k]

private lemma genTraj_eq_dpp2State (f : Fin N → EuclideanSpace ℝ (Fin d) → ℝ)
    (L : Matrix (Fin N × Fin d) (Fin N × Fin d) ℝ) (ρ α β : ℝ) (η : ℕ → ℝ)
    (w e : ℕ → EuclideanSpace ℝ (Fin N × Fin d)) (x₀ : EuclideanSpace ℝ (Fin N × Fin d)) :
    ∀ k : ℕ, genTraj f L ρ α β η (fun t ↦ dpp2NextD (η t))
        (fun t ↦ dpp2NextQ L ρ (η t)) w e x₀ k =
      dpp2State f L ρ α β η w e x₀ k
  | 0 => by simp [genTraj]
  | k + 1 => by
    rw [genTraj, dpp2State_succ]; dsimp only
    rw [genTraj_eq_dpp2State f L ρ α β η w e x₀ k]

private def genTranscript (f : Fin N → EuclideanSpace ℝ (Fin d) → ℝ)
    (L : Matrix (Fin N × Fin d) (Fin N × Fin d) ℝ) (ρ α β : ℝ) (η : ℕ → ℝ)
    (nextD nextQ : ℕ → EuclideanSpace ℝ (Fin N × Fin d) → EuclideanSpace ℝ (Fin N × Fin d) →
      EuclideanSpace ℝ (Fin N × Fin d))
    (x₀ : EuclideanSpace ℝ (Fin N × Fin d)) (K : ℕ)
    (ω : Fin K → EuclideanSpace ℝ (Fin N × Fin d) × EuclideanSpace ℝ (Fin N × Fin d)) :
    Fin K → EuclideanSpace ℝ (Fin N × Fin d) × EuclideanSpace ℝ (Fin N × Fin d) :=
  fun t ↦
    let s := genTraj f L ρ α β η nextD nextQ (horizonNoiseW ω) (horizonNoiseE ω) x₀ t.1
    let y := dpp2MsgY (η t.1) s.1 s.2.1 (ω t).1
    (y, dpp2MsgZ f L ρ (η t.1) s.1 s.2.2 y (ω t).2)

private lemma genTranscript_eq_dpp2GenTranscript (f : Fin N → EuclideanSpace ℝ (Fin d) → ℝ)
    (L : Matrix (Fin N × Fin d) (Fin N × Fin d) ℝ) (ρ τ α β : ℝ) (η : ℕ → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin N × Fin d)) (K : ℕ) :
    genTranscript f L ρ α β η (fun t ↦ dpp2GenNextD ρ τ (η t))
      (fun t ↦ dpp2GenNextQ L ρ τ (η t)) x₀ K = dpp2GenTranscript f L ρ τ α β η x₀ K := by
  funext ω t
  simp only [genTranscript, dpp2GenTranscript_apply, genTraj_eq_dpp2GenState]

private lemma genTranscript_eq_dpp2Transcript (f : Fin N → EuclideanSpace ℝ (Fin d) → ℝ)
    (L : Matrix (Fin N × Fin d) (Fin N × Fin d) ℝ) (ρ α β : ℝ) (η : ℕ → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin N × Fin d)) (K : ℕ) :
    genTranscript f L ρ α β η (fun t ↦ dpp2NextD (η t))
      (fun t ↦ dpp2NextQ L ρ (η t)) x₀ K = dpp2Transcript f L ρ α β η x₀ K := by
  funext ω t
  simp only [genTranscript, dpp2Transcript_apply, genTraj_eq_dpp2State]

private lemma continuous_stackVec : Continuous (stackVec (N := N) (d := d)) := by
  let lm : (Fin N → EuclideanSpace ℝ (Fin d)) →ₗ[ℝ] EuclideanSpace ℝ (Fin N × Fin d) :=
    { toFun := stackVec, map_add' := stackVec_add, map_smul' := stackVec_smul }
  exact lm.continuous_of_finiteDimensional

private lemma continuous_nodeSlice (i : Fin N) :
    Continuous (fun x : EuclideanSpace ℝ (Fin N × Fin d) ↦ nodeSlice x i) := by
  let lm : EuclideanSpace ℝ (Fin N × Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d) :=
    { toFun := fun x ↦ nodeSlice x i
      map_add' := fun x y ↦ nodeSlice_add x y i
      map_smul' := fun c x ↦ nodeSlice_smul c x i }
  exact lm.continuous_of_finiteDimensional

private lemma continuous_gradient_of_lipschitz {M_i : ℝ} {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg : TauCeti.HasLipschitzGrad M_i g (gradient g)) : Continuous (gradient g) :=
  (LipschitzWith.of_dist_le_mul fun x y ↦ by
    rw [dist_eq_norm, dist_eq_norm]
    exact (hg.lipschitz x y).trans
      (mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal M_i) (norm_nonneg _))).continuous

private lemma continuous_gradient_stackedObjective {M : Fin N → ℝ}
    {f : Fin N → EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsSmoothLocalObjectives M f) :
    Continuous (gradient (stackedObjective f)) := by
  have heq : gradient (stackedObjective f) =
      fun x ↦ stackVec fun i ↦ gradient (f i) (nodeSlice x i) :=
    funext fun _ ↦ gradient_stackedObjective fun j ↦ hf.differentiable j _
  rw [heq]
  exact continuous_stackVec.comp (continuous_pi fun i ↦
    (continuous_gradient_of_lipschitz (hf i)).comp (continuous_nodeSlice i))

private lemma continuous_horizonNoiseW (K k : ℕ) :
    Continuous (fun ω : Fin K → EuclideanSpace ℝ (Fin N × Fin d) ×
      EuclideanSpace ℝ (Fin N × Fin d) ↦ horizonNoiseW ω k) := by
  by_cases hk : k < K
  · simp only [horizonNoiseW_apply, hk, ↓reduceDIte]
    exact continuous_fst.comp (continuous_apply (⟨k, hk⟩ : Fin K))
  · simp only [horizonNoiseW_apply, hk, ↓reduceDIte]; exact continuous_const

private lemma continuous_horizonNoiseE (K k : ℕ) :
    Continuous (fun ω : Fin K → EuclideanSpace ℝ (Fin N × Fin d) ×
      EuclideanSpace ℝ (Fin N × Fin d) ↦ horizonNoiseE ω k) := by
  by_cases hk : k < K
  · simp only [horizonNoiseE_apply, hk, ↓reduceDIte]
    exact continuous_snd.comp (continuous_apply (⟨k, hk⟩ : Fin K))
  · simp only [horizonNoiseE_apply, hk, ↓reduceDIte]; exact continuous_const

private lemma continuous_genTraj_omega {M : Fin N → ℝ}
    {f : Fin N → EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsSmoothLocalObjectives M f)
    (L : Matrix (Fin N × Fin d) (Fin N × Fin d) ℝ) (ρ α β : ℝ) (η : ℕ → ℝ)
    {nextD nextQ : ℕ → EuclideanSpace ℝ (Fin N × Fin d) → EuclideanSpace ℝ (Fin N × Fin d) →
      EuclideanSpace ℝ (Fin N × Fin d)}
    (hD : ∀ t, Continuous (fun p : EuclideanSpace ℝ (Fin N × Fin d) ×
      EuclideanSpace ℝ (Fin N × Fin d) ↦ nextD t p.1 p.2))
    (hQ : ∀ t, Continuous (fun p : EuclideanSpace ℝ (Fin N × Fin d) ×
      EuclideanSpace ℝ (Fin N × Fin d) ↦ nextQ t p.1 p.2))
    (x₀ : EuclideanSpace ℝ (Fin N × Fin d)) (K : ℕ) :
    ∀ k : ℕ, Continuous (fun ω : Fin K → EuclideanSpace ℝ (Fin N × Fin d) ×
      EuclideanSpace ℝ (Fin N × Fin d) ↦
        genTraj f L ρ α β η nextD nextQ (horizonNoiseW ω) (horizonNoiseE ω) x₀ k)
  | 0 => continuous_const
  | k + 1 => by
    have ih := continuous_genTraj_omega hf L ρ α β η hD hQ x₀ K k
    have hgrad := continuous_gradient_stackedObjective hf
    have hL : Continuous L.toEuclideanLin := L.toEuclideanLin.continuous_of_finiteDimensional
    have hw := continuous_horizonNoiseW (N := N) (d := d) K k
    have he := continuous_horizonNoiseE (N := N) (d := d) K k
    have hy : Continuous (fun ω : Fin K → EuclideanSpace ℝ (Fin N × Fin d) ×
        EuclideanSpace ℝ (Fin N × Fin d) ↦ dpp2MsgY (η k)
          (genTraj f L ρ α β η nextD nextQ (horizonNoiseW ω) (horizonNoiseE ω) x₀ k).1
          (genTraj f L ρ α β η nextD nextQ (horizonNoiseW ω) (horizonNoiseE ω) x₀ k).2.1
          (horizonNoiseW ω k)) := by simp only [dpp2MsgY_def]; fun_prop
    have hz : Continuous (fun ω : Fin K → EuclideanSpace ℝ (Fin N × Fin d) ×
        EuclideanSpace ℝ (Fin N × Fin d) ↦ dpp2MsgZ f L ρ (η k)
          (genTraj f L ρ α β η nextD nextQ (horizonNoiseW ω) (horizonNoiseE ω) x₀ k).1
          (genTraj f L ρ α β η nextD nextQ (horizonNoiseW ω) (horizonNoiseE ω) x₀ k).2.2
          (dpp2MsgY (η k)
            (genTraj f L ρ α β η nextD nextQ (horizonNoiseW ω) (horizonNoiseE ω) x₀ k).1
            (genTraj f L ρ α β η nextD nextQ (horizonNoiseW ω) (horizonNoiseE ω) x₀ k).2.1
            (horizonNoiseW ω k))
          (horizonNoiseE ω k)) := by simp only [dpp2MsgZ_def]; fun_prop
    have hd : Continuous (fun ω ↦ nextD k
        (genTraj f L ρ α β η nextD nextQ (horizonNoiseW ω) (horizonNoiseE ω) x₀ k).2.1
        (dpp2MsgY (η k)
          (genTraj f L ρ α β η nextD nextQ (horizonNoiseW ω) (horizonNoiseE ω) x₀ k).1
          (genTraj f L ρ α β η nextD nextQ (horizonNoiseW ω) (horizonNoiseE ω) x₀ k).2.1
          (horizonNoiseW ω k))) :=
      (hD k).comp ((continuous_fst.comp (continuous_snd.comp ih)).prodMk hy)
    have hq : Continuous (fun ω ↦ nextQ k
        (genTraj f L ρ α β η nextD nextQ (horizonNoiseW ω) (horizonNoiseE ω) x₀ k).2.2
        (dpp2MsgY (η k)
          (genTraj f L ρ α β η nextD nextQ (horizonNoiseW ω) (horizonNoiseE ω) x₀ k).1
          (genTraj f L ρ α β η nextD nextQ (horizonNoiseW ω) (horizonNoiseE ω) x₀ k).2.1
          (horizonNoiseW ω k))) :=
      (hQ k).comp ((continuous_snd.comp (continuous_snd.comp ih)).prodMk hy)
    simp only [genTraj, dpp2NextX_def]; fun_prop

private lemma continuous_genTranscript {M : Fin N → ℝ}
    {f : Fin N → EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsSmoothLocalObjectives M f)
    (L : Matrix (Fin N × Fin d) (Fin N × Fin d) ℝ) (ρ α β : ℝ) (η : ℕ → ℝ)
    {nextD nextQ : ℕ → EuclideanSpace ℝ (Fin N × Fin d) → EuclideanSpace ℝ (Fin N × Fin d) →
      EuclideanSpace ℝ (Fin N × Fin d)}
    (hD : ∀ t, Continuous (fun p : EuclideanSpace ℝ (Fin N × Fin d) ×
      EuclideanSpace ℝ (Fin N × Fin d) ↦ nextD t p.1 p.2))
    (hQ : ∀ t, Continuous (fun p : EuclideanSpace ℝ (Fin N × Fin d) ×
      EuclideanSpace ℝ (Fin N × Fin d) ↦ nextQ t p.1 p.2))
    (x₀ : EuclideanSpace ℝ (Fin N × Fin d)) (K : ℕ) :
    Continuous (genTranscript f L ρ α β η nextD nextQ x₀ K) := by
  refine continuous_pi fun t ↦ ?_
  have hs := continuous_genTraj_omega hf L ρ α β η hD hQ x₀ K t.1
  have hgrad := continuous_gradient_stackedObjective hf
  have hL : Continuous L.toEuclideanLin := L.toEuclideanLin.continuous_of_finiteDimensional
  have hy : Continuous (fun ω : Fin K → EuclideanSpace ℝ (Fin N × Fin d) ×
      EuclideanSpace ℝ (Fin N × Fin d) ↦ dpp2MsgY (η t.1)
        (genTraj f L ρ α β η nextD nextQ (horizonNoiseW ω) (horizonNoiseE ω) x₀ t.1).1
        (genTraj f L ρ α β η nextD nextQ (horizonNoiseW ω) (horizonNoiseE ω) x₀ t.1).2.1
        (ω t).1) := by simp only [dpp2MsgY_def]; fun_prop
  simp only [genTranscript, dpp2MsgZ_def]; fun_prop

/-- Continuity of `dpp2GenTranscript` when all local objectives are smooth. -/
theorem continuous_dpp2GenTranscript {M : Fin N → ℝ}
    {f : Fin N → EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsSmoothLocalObjectives M f)
    (L : Matrix (Fin N × Fin d) (Fin N × Fin d) ℝ) (ρ τ α β : ℝ) (η : ℕ → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin N × Fin d)) (K : ℕ) :
    Continuous (dpp2GenTranscript f L ρ τ α β η x₀ K) := by
  have hL : Continuous L.toEuclideanLin := L.toEuclideanLin.continuous_of_finiteDimensional
  rw [← genTranscript_eq_dpp2GenTranscript]
  exact continuous_genTranscript hf L ρ α β η
    (fun t ↦ by simp only [dpp2GenNextD_def]; fun_prop)
    (fun t ↦ by simp only [dpp2GenNextQ_def]; fun_prop) x₀ K

/-- Measurability of `dpp2GenTranscript` when all local objectives are smooth. -/
theorem measurable_dpp2GenTranscript {M : Fin N → ℝ}
    {f : Fin N → EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsSmoothLocalObjectives M f)
    (L : Matrix (Fin N × Fin d) (Fin N × Fin d) ℝ) (ρ τ α β : ℝ) (η : ℕ → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin N × Fin d)) (K : ℕ) :
    Measurable (dpp2GenTranscript f L ρ τ α β η x₀ K) :=
  (continuous_dpp2GenTranscript hf L ρ τ α β η x₀ K).measurable

/-- Continuity of `dpp2Transcript` when all local objectives are smooth. -/
theorem continuous_dpp2Transcript {M : Fin N → ℝ}
    {f : Fin N → EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsSmoothLocalObjectives M f)
    (L : Matrix (Fin N × Fin d) (Fin N × Fin d) ℝ) (ρ α β : ℝ) (η : ℕ → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin N × Fin d)) (K : ℕ) :
    Continuous (dpp2Transcript f L ρ α β η x₀ K) := by
  have hL : Continuous L.toEuclideanLin := L.toEuclideanLin.continuous_of_finiteDimensional
  rw [← genTranscript_eq_dpp2Transcript]
  exact continuous_genTranscript hf L ρ α β η
    (fun t ↦ by simp only [dpp2NextD_def]; fun_prop)
    (fun t ↦ by simp only [dpp2NextQ_def]; fun_prop) x₀ K

/-- Measurability of `dpp2Transcript` when all local objectives are smooth. -/
theorem measurable_dpp2Transcript {M : Fin N → ℝ}
    {f : Fin N → EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsSmoothLocalObjectives M f)
    (L : Matrix (Fin N × Fin d) (Fin N × Fin d) ℝ) (ρ α β : ℝ) (η : ℕ → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin N × Fin d)) (K : ℕ) :
    Measurable (dpp2Transcript f L ρ α β η x₀ K) :=
  (continuous_dpp2Transcript hf L ρ α β η x₀ K).measurable

/-- Observation transcript distribution of `dpp2GenState` over $K$ rounds induced by
`horizonNoiseMeasure`. -/
def dpp2GenTranscriptMeasure (f : Fin N → EuclideanSpace ℝ (Fin d) → ℝ)
    (L : Matrix (Fin N × Fin d) (Fin N × Fin d) ℝ) (ρ τ α β : ℝ) (η : ℕ → ℝ)
    (r u_w u_e : Fin N → ℝ) (x₀ : EuclideanSpace ℝ (Fin N × Fin d)) (K : ℕ) :
    Measure (Fin K → EuclideanSpace ℝ (Fin N × Fin d) × EuclideanSpace ℝ (Fin N × Fin d)) :=
  (horizonNoiseMeasure (d := d) r u_w u_e K).map (dpp2GenTranscript f L ρ τ α β η x₀ K)

theorem dpp2GenTranscriptMeasure_def (f : Fin N → EuclideanSpace ℝ (Fin d) → ℝ)
    (L : Matrix (Fin N × Fin d) (Fin N × Fin d) ℝ) (ρ τ α β : ℝ) (η : ℕ → ℝ)
    (r u_w u_e : Fin N → ℝ) (x₀ : EuclideanSpace ℝ (Fin N × Fin d)) (K : ℕ) :
    dpp2GenTranscriptMeasure f L ρ τ α β η r u_w u_e x₀ K =
      (horizonNoiseMeasure (d := d) r u_w u_e K).map
        (dpp2GenTranscript f L ρ τ α β η x₀ K) := by rfl

/-- Observation transcript distribution of `dpp2State` over $K$ rounds induced by
`horizonNoiseMeasure`. -/
def dpp2TranscriptMeasure (f : Fin N → EuclideanSpace ℝ (Fin d) → ℝ)
    (L : Matrix (Fin N × Fin d) (Fin N × Fin d) ℝ) (ρ α β : ℝ) (η : ℕ → ℝ)
    (r u_w u_e : Fin N → ℝ) (x₀ : EuclideanSpace ℝ (Fin N × Fin d)) (K : ℕ) :
    Measure (Fin K → EuclideanSpace ℝ (Fin N × Fin d) × EuclideanSpace ℝ (Fin N × Fin d)) :=
  (horizonNoiseMeasure (d := d) r u_w u_e K).map (dpp2Transcript f L ρ α β η x₀ K)

theorem dpp2TranscriptMeasure_def (f : Fin N → EuclideanSpace ℝ (Fin d) → ℝ)
    (L : Matrix (Fin N × Fin d) (Fin N × Fin d) ℝ) (ρ α β : ℝ) (η : ℕ → ℝ)
    (r u_w u_e : Fin N → ℝ) (x₀ : EuclideanSpace ℝ (Fin N × Fin d)) (K : ℕ) :
    dpp2TranscriptMeasure f L ρ α β η r u_w u_e x₀ K =
      (horizonNoiseMeasure (d := d) r u_w u_e K).map
        (dpp2Transcript f L ρ α β η x₀ K) := by rfl

/-- At $\tau = \rho \ne 0$, `dpp2GenTranscriptMeasure` coincides with `dpp2TranscriptMeasure`. -/
theorem dpp2GenTranscriptMeasure_self (f : Fin N → EuclideanSpace ℝ (Fin d) → ℝ)
    (L : Matrix (Fin N × Fin d) (Fin N × Fin d) ℝ) {ρ : ℝ} (hρ : ρ ≠ 0) (α β : ℝ) (η : ℕ → ℝ)
    (r u_w u_e : Fin N → ℝ) (x₀ : EuclideanSpace ℝ (Fin N × Fin d)) (K : ℕ) :
    dpp2GenTranscriptMeasure f L ρ ρ α β η r u_w u_e x₀ K =
      dpp2TranscriptMeasure f L ρ α β η r u_w u_e x₀ K := by
  rw [dpp2GenTranscriptMeasure_def, dpp2TranscriptMeasure_def, dpp2GenTranscript_self f L hρ]

/-- For all parameters, `dpp2GenTranscriptMeasure` is a finite measure. -/
instance isFiniteMeasure_dpp2GenTranscriptMeasure (f : Fin N → EuclideanSpace ℝ (Fin d) → ℝ)
    (L : Matrix (Fin N × Fin d) (Fin N × Fin d) ℝ) (ρ τ α β : ℝ) (η : ℕ → ℝ)
    (r u_w u_e : Fin N → ℝ) (x₀ : EuclideanSpace ℝ (Fin N × Fin d)) (K : ℕ) :
    IsFiniteMeasure (dpp2GenTranscriptMeasure f L ρ τ α β η r u_w u_e x₀ K) := by
  rw [dpp2GenTranscriptMeasure_def]; infer_instance

/-- For all parameters, `dpp2TranscriptMeasure` is a finite measure. -/
instance isFiniteMeasure_dpp2TranscriptMeasure (f : Fin N → EuclideanSpace ℝ (Fin d) → ℝ)
    (L : Matrix (Fin N × Fin d) (Fin N × Fin d) ℝ) (ρ α β : ℝ) (η : ℕ → ℝ)
    (r u_w u_e : Fin N → ℝ) (x₀ : EuclideanSpace ℝ (Fin N × Fin d)) (K : ℕ) :
    IsFiniteMeasure (dpp2TranscriptMeasure f L ρ α β η r u_w u_e x₀ K) := by
  rw [dpp2TranscriptMeasure_def]; infer_instance

/-- Under smooth local objectives and positive Laplace scales and decay rates,
`dpp2GenTranscriptMeasure` is a probability measure. -/
theorem isProbabilityMeasure_dpp2GenTranscriptMeasure {M : Fin N → ℝ}
    {f : Fin N → EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsSmoothLocalObjectives M f)
    (L : Matrix (Fin N × Fin d) (Fin N × Fin d) ℝ) (ρ τ α β : ℝ) (η : ℕ → ℝ)
    {r u_w u_e : Fin N → ℝ} (hu_w : ∀ i : Fin N, 0 < u_w i) (hu_e : ∀ i : Fin N, 0 < u_e i)
    (hr : ∀ i : Fin N, 0 < r i) (x₀ : EuclideanSpace ℝ (Fin N × Fin d)) (K : ℕ) :
    IsProbabilityMeasure (dpp2GenTranscriptMeasure f L ρ τ α β η r u_w u_e x₀ K) := by
  have _ : IsProbabilityMeasure (horizonNoiseMeasure (d := d) r u_w u_e K) :=
    isProbabilityMeasure_horizonNoiseMeasure hu_w hu_e hr K
  rw [dpp2GenTranscriptMeasure_def]
  exact (Measure.isProbabilityMeasure_map_iff
    (measurable_dpp2GenTranscript hf L ρ τ α β η x₀ K).aemeasurable).mpr inferInstance

/-- Under smooth local objectives and positive Laplace scales and decay rates,
`dpp2TranscriptMeasure` is a probability measure. -/
theorem isProbabilityMeasure_dpp2TranscriptMeasure {M : Fin N → ℝ}
    {f : Fin N → EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsSmoothLocalObjectives M f)
    (L : Matrix (Fin N × Fin d) (Fin N × Fin d) ℝ) (ρ α β : ℝ) (η : ℕ → ℝ)
    {r u_w u_e : Fin N → ℝ} (hu_w : ∀ i : Fin N, 0 < u_w i) (hu_e : ∀ i : Fin N, 0 < u_e i)
    (hr : ∀ i : Fin N, 0 < r i) (x₀ : EuclideanSpace ℝ (Fin N × Fin d)) (K : ℕ) :
    IsProbabilityMeasure (dpp2TranscriptMeasure f L ρ α β η r u_w u_e x₀ K) := by
  have _ : IsProbabilityMeasure (horizonNoiseMeasure (d := d) r u_w u_e K) :=
    isProbabilityMeasure_horizonNoiseMeasure hu_w hu_e hr K
  rw [dpp2TranscriptMeasure_def]
  exact (Measure.isProbabilityMeasure_map_iff
    (measurable_dpp2Transcript hf L ρ α β η x₀ K).aemeasurable).mpr inferInstance

end TranscriptModel

/-! ### 2. Trajectory Reconstruction and Sensitivity Under Identical Transcripts -/

section TrajectorySensitivity

variable {N d : ℕ}

private lemma genTraj_congr (f : Fin N → EuclideanSpace ℝ (Fin d) → ℝ)
    (L : Matrix (Fin N × Fin d) (Fin N × Fin d) ℝ) (ρ α β : ℝ) (η : ℕ → ℝ)
    (nextD nextQ : ℕ → EuclideanSpace ℝ (Fin N × Fin d) → EuclideanSpace ℝ (Fin N × Fin d) →
      EuclideanSpace ℝ (Fin N × Fin d))
    {w₁ e₁ w₂ e₂ : ℕ → EuclideanSpace ℝ (Fin N × Fin d)}
    (x₀ : EuclideanSpace ℝ (Fin N × Fin d)) :
    ∀ {k : ℕ}, (∀ t < k, w₁ t = w₂ t ∧ e₁ t = e₂ t) →
      genTraj f L ρ α β η nextD nextQ w₁ e₁ x₀ k =
        genTraj f L ρ α β η nextD nextQ w₂ e₂ x₀ k
  | 0, _ => rfl
  | k + 1, h => by
    have ih := genTraj_congr f L ρ α β η nextD nextQ x₀ fun t ht ↦ h t (Nat.lt_succ_of_lt ht)
    obtain ⟨hw, he⟩ := h k (Nat.lt_succ_self k)
    simp only [genTraj, ih, hw, he]

private lemma genTraj_dual_eq_of_msgY_eq
    (f₁ f₂ : Fin N → EuclideanSpace ℝ (Fin d) → ℝ)
    (L : Matrix (Fin N × Fin d) (Fin N × Fin d) ℝ) (ρ α₁ β₁ α₂ β₂ : ℝ) (η : ℕ → ℝ)
    (nextD nextQ : ℕ → EuclideanSpace ℝ (Fin N × Fin d) → EuclideanSpace ℝ (Fin N × Fin d) →
      EuclideanSpace ℝ (Fin N × Fin d))
    (w₁ e₁ w₂ e₂ : ℕ → EuclideanSpace ℝ (Fin N × Fin d))
    (x₀₁ x₀₂ : EuclideanSpace ℝ (Fin N × Fin d)) :
    ∀ {k : ℕ},
      (∀ t < k,
        dpp2MsgY (η t) (genTraj f₁ L ρ α₁ β₁ η nextD nextQ w₁ e₁ x₀₁ t).1
            (genTraj f₁ L ρ α₁ β₁ η nextD nextQ w₁ e₁ x₀₁ t).2.1 (w₁ t) =
          dpp2MsgY (η t) (genTraj f₂ L ρ α₂ β₂ η nextD nextQ w₂ e₂ x₀₂ t).1
            (genTraj f₂ L ρ α₂ β₂ η nextD nextQ w₂ e₂ x₀₂ t).2.1 (w₂ t)) →
      (genTraj f₁ L ρ α₁ β₁ η nextD nextQ w₁ e₁ x₀₁ k).2 =
        (genTraj f₂ L ρ α₂ β₂ η nextD nextQ w₂ e₂ x₀₂ k).2
  | 0, _ => rfl
  | k + 1, hy => by
    have ih := genTraj_dual_eq_of_msgY_eq f₁ f₂ L ρ α₁ β₁ α₂ β₂ η nextD nextQ w₁ e₁ w₂ e₂
      x₀₁ x₀₂ fun t ht ↦ hy t (Nat.lt_succ_of_lt ht)
    have hyk := hy k (Nat.lt_succ_self k)
    have hd : (genTraj f₁ L ρ α₁ β₁ η nextD nextQ w₁ e₁ x₀₁ k).2.1 =
        (genTraj f₂ L ρ α₂ β₂ η nextD nextQ w₂ e₂ x₀₂ k).2.1 := congrArg Prod.fst ih
    have hq : (genTraj f₁ L ρ α₁ β₁ η nextD nextQ w₁ e₁ x₀₁ k).2.2 =
        (genTraj f₂ L ρ α₂ β₂ η nextD nextQ w₂ e₂ x₀₂ k).2.2 := congrArg Prod.snd ih
    simp only [genTraj]
    rw [hyk, hd, hq]

private lemma genTraj_primal_succ_eq_of_msgs (f : Fin N → EuclideanSpace ℝ (Fin d) → ℝ)
    (L : Matrix (Fin N × Fin d) (Fin N × Fin d) ℝ) (ρ α β : ℝ) (η : ℕ → ℝ)
    (nextD nextQ : ℕ → EuclideanSpace ℝ (Fin N × Fin d) → EuclideanSpace ℝ (Fin N × Fin d) →
      EuclideanSpace ℝ (Fin N × Fin d))
    (w e : ℕ → EuclideanSpace ℝ (Fin N × Fin d)) (x₀ : EuclideanSpace ℝ (Fin N × Fin d)) (k : ℕ) :
    let s := genTraj f L ρ α β η nextD nextQ w e x₀ k
    let y := dpp2MsgY (η k) s.1 s.2.1 (w k)
    let z := dpp2MsgZ f L ρ (η k) s.1 s.2.2 y (e k)
    (genTraj f L ρ α β η nextD nextQ w e x₀ (k + 1)).1 =
      y - (1 - η k) • s.2.1 -
        α • (gradient (stackedObjective f) s.1 + η k • s.2.2 + ρ • L.toEuclideanLin y) +
        β • L.toEuclideanLin z := by
  dsimp only [genTraj]
  rw [dpp2NextX_def, dpp2MsgY_def, dpp2MsgZ_def]
  module

private lemma genTraj_noise_diff_of_same_msgs (f₁ f₂ : Fin N → EuclideanSpace ℝ (Fin d) → ℝ)
    (L : Matrix (Fin N × Fin d) (Fin N × Fin d) ℝ) (ρ α β : ℝ) (η : ℕ → ℝ)
    (nextD nextQ : ℕ → EuclideanSpace ℝ (Fin N × Fin d) → EuclideanSpace ℝ (Fin N × Fin d) →
      EuclideanSpace ℝ (Fin N × Fin d))
    (w₁ e₁ w₂ e₂ : ℕ → EuclideanSpace ℝ (Fin N × Fin d))
    (x₀ : EuclideanSpace ℝ (Fin N × Fin d)) {k : ℕ}
    (hy : ∀ t ≤ k,
      dpp2MsgY (η t) (genTraj f₁ L ρ α β η nextD nextQ w₁ e₁ x₀ t).1
          (genTraj f₁ L ρ α β η nextD nextQ w₁ e₁ x₀ t).2.1 (w₁ t) =
        dpp2MsgY (η t) (genTraj f₂ L ρ α β η nextD nextQ w₂ e₂ x₀ t).1
          (genTraj f₂ L ρ α β η nextD nextQ w₂ e₂ x₀ t).2.1 (w₂ t))
    (hz :
      let s₁ := genTraj f₁ L ρ α β η nextD nextQ w₁ e₁ x₀ k
      let s₂ := genTraj f₂ L ρ α β η nextD nextQ w₂ e₂ x₀ k
      dpp2MsgZ f₁ L ρ (η k) s₁.1 s₁.2.2 (dpp2MsgY (η k) s₁.1 s₁.2.1 (w₁ k)) (e₁ k) =
        dpp2MsgZ f₂ L ρ (η k) s₂.1 s₂.2.2 (dpp2MsgY (η k) s₂.1 s₂.2.1 (w₂ k)) (e₂ k)) :
    w₁ k - w₂ k =
        -((genTraj f₁ L ρ α β η nextD nextQ w₁ e₁ x₀ k).1 -
          (genTraj f₂ L ρ α β η nextD nextQ w₂ e₂ x₀ k).1) ∧
      e₁ k - e₂ k =
        -(gradient (stackedObjective f₁) (genTraj f₁ L ρ α β η nextD nextQ w₁ e₁ x₀ k).1 -
          gradient (stackedObjective f₂) (genTraj f₂ L ρ α β η nextD nextQ w₂ e₂ x₀ k).1) := by
  have hdual := genTraj_dual_eq_of_msgY_eq f₁ f₂ L ρ α β α β η nextD nextQ w₁ e₁ w₂ e₂ x₀ x₀
    fun t ht ↦ hy t (Nat.le_of_lt ht)
  have hd : (genTraj f₁ L ρ α β η nextD nextQ w₁ e₁ x₀ k).2.1 =
      (genTraj f₂ L ρ α β η nextD nextQ w₂ e₂ x₀ k).2.1 := congrArg Prod.fst hdual
  have hq : (genTraj f₁ L ρ α β η nextD nextQ w₁ e₁ x₀ k).2.2 =
      (genTraj f₂ L ρ α β η nextD nextQ w₂ e₂ x₀ k).2.2 := congrArg Prod.snd hdual
  have hyk := hy k le_rfl
  dsimp only at hz
  rw [hyk, hq, dpp2MsgZ_def, dpp2MsgZ_def] at hz
  rw [hd, dpp2MsgY_def, dpp2MsgY_def] at hyk
  refine ⟨?_, ?_⟩
  · calc w₁ k - w₂ k
        = (genTraj f₁ L ρ α β η nextD nextQ w₁ e₁ x₀ k).1 +
            (1 - η k) • (genTraj f₂ L ρ α β η nextD nextQ w₂ e₂ x₀ k).2.1 + w₁ k -
            ((genTraj f₁ L ρ α β η nextD nextQ w₁ e₁ x₀ k).1 +
              (1 - η k) • (genTraj f₂ L ρ α β η nextD nextQ w₂ e₂ x₀ k).2.1 + w₂ k) := by abel
      _ = (genTraj f₂ L ρ α β η nextD nextQ w₂ e₂ x₀ k).1 +
            (1 - η k) • (genTraj f₂ L ρ α β η nextD nextQ w₂ e₂ x₀ k).2.1 + w₂ k -
            ((genTraj f₁ L ρ α β η nextD nextQ w₁ e₁ x₀ k).1 +
              (1 - η k) • (genTraj f₂ L ρ α β η nextD nextQ w₂ e₂ x₀ k).2.1 + w₂ k) := by
          rw [hyk]
      _ = -((genTraj f₁ L ρ α β η nextD nextQ w₁ e₁ x₀ k).1 -
            (genTraj f₂ L ρ α β η nextD nextQ w₂ e₂ x₀ k).1) := by abel
  · set y₂ := dpp2MsgY (η k) (genTraj f₂ L ρ α β η nextD nextQ w₂ e₂ x₀ k).1
      (genTraj f₂ L ρ α β η nextD nextQ w₂ e₂ x₀ k).2.1 (w₂ k)
    set q₂ := (genTraj f₂ L ρ α β η nextD nextQ w₂ e₂ x₀ k).2.2
    set g₁ := gradient (stackedObjective f₁) (genTraj f₁ L ρ α β η nextD nextQ w₁ e₁ x₀ k).1
    set g₂ := gradient (stackedObjective f₂) (genTraj f₂ L ρ α β η nextD nextQ w₂ e₂ x₀ k).1
    calc e₁ k - e₂ k
        = (g₁ + η k • q₂ + ρ • L.toEuclideanLin y₂ + e₁ k) -
            (g₁ + η k • q₂ + ρ • L.toEuclideanLin y₂ + e₂ k) := by abel
      _ = (g₂ + η k • q₂ + ρ • L.toEuclideanLin y₂ + e₂ k) -
            (g₁ + η k • q₂ + ρ • L.toEuclideanLin y₂ + e₂ k) := by rw [hz]
      _ = -(g₁ - g₂) := by abel

private lemma genTraj_primal_diff_succ_of_same_msgs (f₁ f₂ : Fin N → EuclideanSpace ℝ (Fin d) → ℝ)
    (L : Matrix (Fin N × Fin d) (Fin N × Fin d) ℝ) (ρ α β : ℝ) (η : ℕ → ℝ)
    (nextD nextQ : ℕ → EuclideanSpace ℝ (Fin N × Fin d) → EuclideanSpace ℝ (Fin N × Fin d) →
      EuclideanSpace ℝ (Fin N × Fin d))
    (w₁ e₁ w₂ e₂ : ℕ → EuclideanSpace ℝ (Fin N × Fin d))
    (x₀ : EuclideanSpace ℝ (Fin N × Fin d)) {k : ℕ}
    (hy : ∀ t ≤ k,
      dpp2MsgY (η t) (genTraj f₁ L ρ α β η nextD nextQ w₁ e₁ x₀ t).1
          (genTraj f₁ L ρ α β η nextD nextQ w₁ e₁ x₀ t).2.1 (w₁ t) =
        dpp2MsgY (η t) (genTraj f₂ L ρ α β η nextD nextQ w₂ e₂ x₀ t).1
          (genTraj f₂ L ρ α β η nextD nextQ w₂ e₂ x₀ t).2.1 (w₂ t))
    (hz :
      let s₁ := genTraj f₁ L ρ α β η nextD nextQ w₁ e₁ x₀ k
      let s₂ := genTraj f₂ L ρ α β η nextD nextQ w₂ e₂ x₀ k
      dpp2MsgZ f₁ L ρ (η k) s₁.1 s₁.2.2 (dpp2MsgY (η k) s₁.1 s₁.2.1 (w₁ k)) (e₁ k) =
        dpp2MsgZ f₂ L ρ (η k) s₂.1 s₂.2.2 (dpp2MsgY (η k) s₂.1 s₂.2.1 (w₂ k)) (e₂ k)) :
    (genTraj f₁ L ρ α β η nextD nextQ w₁ e₁ x₀ (k + 1)).1 -
        (genTraj f₂ L ρ α β η nextD nextQ w₂ e₂ x₀ (k + 1)).1 =
      -α • (gradient (stackedObjective f₁) (genTraj f₁ L ρ α β η nextD nextQ w₁ e₁ x₀ k).1 -
        gradient (stackedObjective f₂) (genTraj f₂ L ρ α β η nextD nextQ w₂ e₂ x₀ k).1) := by
  have hdual := genTraj_dual_eq_of_msgY_eq f₁ f₂ L ρ α β α β η nextD nextQ w₁ e₁ w₂ e₂ x₀ x₀
    fun t ht ↦ hy t (Nat.le_of_lt ht)
  have hd : (genTraj f₁ L ρ α β η nextD nextQ w₁ e₁ x₀ k).2.1 =
      (genTraj f₂ L ρ α β η nextD nextQ w₂ e₂ x₀ k).2.1 := congrArg Prod.fst hdual
  have hq : (genTraj f₁ L ρ α β η nextD nextQ w₁ e₁ x₀ k).2.2 =
      (genTraj f₂ L ρ α β η nextD nextQ w₂ e₂ x₀ k).2.2 := congrArg Prod.snd hdual
  have hyk := hy k le_rfl
  dsimp only at hz
  rw [genTraj_primal_succ_eq_of_msgs, genTraj_primal_succ_eq_of_msgs, hz, hyk, hd, hq]
  module

private lemma genTraj_slice_eq_of_ne_of_same_msgs
    {F₁ F₂ : Fin N → EuclideanSpace ℝ (Fin d) → ℝ} {δ : ℝ} {i₀ : Fin N}
    (hadj : IsNodeDeltaAdjacent δ i₀ F₁ F₂)
    (L : Matrix (Fin N × Fin d) (Fin N × Fin d) ℝ) (ρ α β : ℝ) (η : ℕ → ℝ)
    (nextD nextQ : ℕ → EuclideanSpace ℝ (Fin N × Fin d) → EuclideanSpace ℝ (Fin N × Fin d) →
      EuclideanSpace ℝ (Fin N × Fin d))
    (w₁ e₁ w₂ e₂ : ℕ → EuclideanSpace ℝ (Fin N × Fin d))
    (x₀ : EuclideanSpace ℝ (Fin N × Fin d)) {i : Fin N} (hi : i ≠ i₀) :
    ∀ {k : ℕ},
      (∀ t < k,
        dpp2MsgY (η t) (genTraj F₁ L ρ α β η nextD nextQ w₁ e₁ x₀ t).1
            (genTraj F₁ L ρ α β η nextD nextQ w₁ e₁ x₀ t).2.1 (w₁ t) =
          dpp2MsgY (η t) (genTraj F₂ L ρ α β η nextD nextQ w₂ e₂ x₀ t).1
            (genTraj F₂ L ρ α β η nextD nextQ w₂ e₂ x₀ t).2.1 (w₂ t)) →
      (∀ t < k,
        let s₁ := genTraj F₁ L ρ α β η nextD nextQ w₁ e₁ x₀ t
        let s₂ := genTraj F₂ L ρ α β η nextD nextQ w₂ e₂ x₀ t
        dpp2MsgZ F₁ L ρ (η t) s₁.1 s₁.2.2 (dpp2MsgY (η t) s₁.1 s₁.2.1 (w₁ t)) (e₁ t) =
          dpp2MsgZ F₂ L ρ (η t) s₂.1 s₂.2.2 (dpp2MsgY (η t) s₂.1 s₂.2.1 (w₂ t)) (e₂ t)) →
      nodeSlice (genTraj F₁ L ρ α β η nextD nextQ w₁ e₁ x₀ k).1 i =
        nodeSlice (genTraj F₂ L ρ α β η nextD nextQ w₂ e₂ x₀ k).1 i
  | 0, _, _ => rfl
  | k + 1, hy, hz => by
    have ih := genTraj_slice_eq_of_ne_of_same_msgs hadj L ρ α β η nextD nextQ w₁ e₁ w₂ e₂ x₀ hi
      (fun t ht ↦ hy t (Nat.lt_succ_of_lt ht)) (fun t ht ↦ hz t (Nat.lt_succ_of_lt ht))
    have hdiff := genTraj_primal_diff_succ_of_same_msgs F₁ F₂ L ρ α β η nextD nextQ w₁ e₁ w₂ e₂ x₀
      (fun t ht ↦ hy t (Nat.lt_succ_of_le ht)) (hz k (Nat.lt_succ_self k))
    have hslice := congrArg (fun v ↦ nodeSlice v i) hdiff
    rw [nodeSlice_sub, neg_smul, nodeSlice_neg, nodeSlice_smul, nodeSlice_sub,
      nodeSlice_gradient_stackedObjective (fun j ↦ (hadj.2.2.1 j).1 _) i,
      nodeSlice_gradient_stackedObjective (fun j ↦ (hadj.2.2.1 j).2 _) i,
      hadj.2.1 i hi, ih, sub_self, smul_zero, neg_zero] at hslice
    exact sub_eq_zero.mp hslice

private lemma norm_gradient_sub_le_of_isNodeDeltaAdjacent [NeZero N]
    {M : Fin N → ℝ} {F₁ F₂ : Fin N → EuclideanSpace ℝ (Fin d) → ℝ} {δ : ℝ} {i₀ : Fin N}
    (hF₁ : IsSmoothLocalObjectives M F₁) (hadj : IsNodeDeltaAdjacent δ i₀ F₁ F₂)
    (x₁ x₂ : EuclideanSpace ℝ (Fin d)) :
    ‖gradient (F₁ i₀) x₁ - gradient (F₂ i₀) x₂‖ ≤ δ + maxSmoothness M * ‖x₁ - x₂‖ := by
  have h1 : ‖gradient (F₁ i₀) x₁ - gradient (F₁ i₀) x₂‖ ≤ maxSmoothness M * ‖x₁ - x₂‖ :=
    (hF₁.lipschitz i₀ x₁ x₂).trans
      (mul_le_mul_of_nonneg_right (le_maxSmoothness M i₀) (norm_nonneg _))
  have h2 := hadj.2.2.2 x₂
  have htri : ‖gradient (F₁ i₀) x₁ - gradient (F₂ i₀) x₂‖ ≤
      ‖gradient (F₁ i₀) x₁ - gradient (F₁ i₀) x₂‖ +
        ‖gradient (F₁ i₀) x₂ - gradient (F₂ i₀) x₂‖ := by
    simpa only [sub_add_sub_cancel] using
      norm_add_le (gradient (F₁ i₀) x₁ - gradient (F₁ i₀) x₂)
        (gradient (F₁ i₀) x₂ - gradient (F₂ i₀) x₂)
  linarith

private lemma geom_step_primal_bound {α MBar δ u : ℝ}
    (hα : 0 ≤ α) (hM : 0 ≤ MBar) (hαM : α * MBar < 1) (t : ℕ)
    (hu : u ≤ α * δ * (1 - (α * MBar) ^ t) / (1 - α * MBar)) :
    α * (δ + MBar * u) ≤ α * δ * (1 - (α * MBar) ^ (t + 1)) / (1 - α * MBar) := by
  have hden : 0 < 1 - α * MBar := sub_pos.mpr hαM
  have hmul : δ + MBar * u ≤ δ + MBar * (α * δ * (1 - (α * MBar) ^ t) / (1 - α * MBar)) := by
    linarith [mul_le_mul_of_nonneg_left hu hM]
  calc α * (δ + MBar * u)
      ≤ α * (δ + MBar * (α * δ * (1 - (α * MBar) ^ t) / (1 - α * MBar))) :=
        mul_le_mul_of_nonneg_left hmul hα
    _ = α * δ * (1 - (α * MBar) ^ (t + 1)) / (1 - α * MBar) := by
        rw [eq_div_iff hden.ne']
        calc α * (δ + MBar * (α * δ * (1 - (α * MBar) ^ t) / (1 - α * MBar))) * (1 - α * MBar)
            = α * δ * (1 - α * MBar) +
                α * MBar * (α * δ * (1 - (α * MBar) ^ t) / (1 - α * MBar) * (1 - α * MBar)) := by
              ring
          _ = α * δ * (1 - α * MBar) + α * MBar * (α * δ * (1 - (α * MBar) ^ t)) := by
              rw [div_mul_cancel₀ _ hden.ne']
          _ = α * δ * (1 - (α * MBar) ^ (t + 1)) := by ring

private lemma geom_step_grad_bound {α MBar δ u : ℝ}
    (hM : 0 ≤ MBar) (hαM : α * MBar < 1) (t : ℕ)
    (hu : u ≤ α * δ * (1 - (α * MBar) ^ t) / (1 - α * MBar)) :
    δ + MBar * u ≤ δ * (1 - (α * MBar) ^ (t + 1)) / (1 - α * MBar) := by
  have hden : 0 < 1 - α * MBar := sub_pos.mpr hαM
  calc δ + MBar * u
      ≤ δ + MBar * (α * δ * (1 - (α * MBar) ^ t) / (1 - α * MBar)) := by
        linarith [mul_le_mul_of_nonneg_left hu hM]
    _ = δ * (1 - (α * MBar) ^ (t + 1)) / (1 - α * MBar) := by
        rw [eq_div_iff hden.ne']
        calc (δ + MBar * (α * δ * (1 - (α * MBar) ^ t) / (1 - α * MBar))) * (1 - α * MBar)
            = δ * (1 - α * MBar) +
                MBar * (α * δ * (1 - (α * MBar) ^ t) / (1 - α * MBar) * (1 - α * MBar)) := by
              ring
          _ = δ * (1 - α * MBar) + MBar * (α * δ * (1 - (α * MBar) ^ t)) := by
              rw [div_mul_cancel₀ _ hden.ne']
          _ = δ * (1 - (α * MBar) ^ (t + 1)) := by ring

private lemma genTraj_primal_norm_le_of_same_msgs [NeZero N]
    {M : Fin N → ℝ} {F₁ F₂ : Fin N → EuclideanSpace ℝ (Fin d) → ℝ}
    (hF₁ : IsSmoothLocalObjectives M F₁) {δ : ℝ} {i₀ : Fin N}
    (hadj : IsNodeDeltaAdjacent δ i₀ F₁ F₂)
    (L : Matrix (Fin N × Fin d) (Fin N × Fin d) ℝ) (ρ α β : ℝ) (η : ℕ → ℝ)
    (nextD nextQ : ℕ → EuclideanSpace ℝ (Fin N × Fin d) → EuclideanSpace ℝ (Fin N × Fin d) →
      EuclideanSpace ℝ (Fin N × Fin d))
    (w₁ e₁ w₂ e₂ : ℕ → EuclideanSpace ℝ (Fin N × Fin d))
    (x₀ : EuclideanSpace ℝ (Fin N × Fin d)) (hα : 0 ≤ α) (hαM : α * maxSmoothness M < 1) :
    ∀ {k : ℕ},
      (∀ t < k,
        dpp2MsgY (η t) (genTraj F₁ L ρ α β η nextD nextQ w₁ e₁ x₀ t).1
            (genTraj F₁ L ρ α β η nextD nextQ w₁ e₁ x₀ t).2.1 (w₁ t) =
          dpp2MsgY (η t) (genTraj F₂ L ρ α β η nextD nextQ w₂ e₂ x₀ t).1
            (genTraj F₂ L ρ α β η nextD nextQ w₂ e₂ x₀ t).2.1 (w₂ t)) →
      (∀ t < k,
        let s₁ := genTraj F₁ L ρ α β η nextD nextQ w₁ e₁ x₀ t
        let s₂ := genTraj F₂ L ρ α β η nextD nextQ w₂ e₂ x₀ t
        dpp2MsgZ F₁ L ρ (η t) s₁.1 s₁.2.2 (dpp2MsgY (η t) s₁.1 s₁.2.1 (w₁ t)) (e₁ t) =
          dpp2MsgZ F₂ L ρ (η t) s₂.1 s₂.2.2 (dpp2MsgY (η t) s₂.1 s₂.2.1 (w₂ t)) (e₂ t)) →
      ‖nodeSlice (genTraj F₁ L ρ α β η nextD nextQ w₁ e₁ x₀ k).1 i₀ -
        nodeSlice (genTraj F₂ L ρ α β η nextD nextQ w₂ e₂ x₀ k).1 i₀‖ ≤
        α * δ * (1 - (α * maxSmoothness M) ^ k) / (1 - α * maxSmoothness M)
  | 0, _, _ => by simp [genTraj]
  | k + 1, hy, hz => by
    have ih := genTraj_primal_norm_le_of_same_msgs hF₁ hadj L ρ α β η nextD nextQ w₁ e₁ w₂ e₂ x₀
      hα hαM (fun t ht ↦ hy t (Nat.lt_succ_of_lt ht)) (fun t ht ↦ hz t (Nat.lt_succ_of_lt ht))
    have hdiff := genTraj_primal_diff_succ_of_same_msgs F₁ F₂ L ρ α β η nextD nextQ w₁ e₁ w₂ e₂ x₀
      (fun t ht ↦ hy t (Nat.lt_succ_of_le ht)) (hz k (Nat.lt_succ_self k))
    have hslice := congrArg (fun v ↦ nodeSlice v i₀) hdiff
    rw [nodeSlice_sub, neg_smul, nodeSlice_neg, nodeSlice_smul, nodeSlice_sub,
      nodeSlice_gradient_stackedObjective (fun j ↦ (hadj.2.2.1 j).1 _) i₀,
      nodeSlice_gradient_stackedObjective (fun j ↦ (hadj.2.2.1 j).2 _) i₀] at hslice
    rw [hslice, norm_neg, norm_smul, Real.norm_of_nonneg hα]
    have hg := norm_gradient_sub_le_of_isNodeDeltaAdjacent hF₁ hadj
      (nodeSlice (genTraj F₁ L ρ α β η nextD nextQ w₁ e₁ x₀ k).1 i₀)
      (nodeSlice (genTraj F₂ L ρ α β η nextD nextQ w₂ e₂ x₀ k).1 i₀)
    exact (mul_le_mul_of_nonneg_left hg hα).trans
      (geom_step_primal_bound hα (maxSmoothness_nonneg hF₁) hαM k ih)

private lemma genTraj_sensitivity_le_of_same_msgs [NeZero N]
    {M : Fin N → ℝ} {F₁ F₂ : Fin N → EuclideanSpace ℝ (Fin d) → ℝ}
    (hF₁ : IsSmoothLocalObjectives M F₁) {δ : ℝ} {i₀ : Fin N}
    (hadj : IsNodeDeltaAdjacent δ i₀ F₁ F₂)
    (L : Matrix (Fin N × Fin d) (Fin N × Fin d) ℝ) (ρ α β : ℝ) (η : ℕ → ℝ)
    (nextD nextQ : ℕ → EuclideanSpace ℝ (Fin N × Fin d) → EuclideanSpace ℝ (Fin N × Fin d) →
      EuclideanSpace ℝ (Fin N × Fin d))
    (w₁ e₁ w₂ e₂ : ℕ → EuclideanSpace ℝ (Fin N × Fin d))
    (x₀ : EuclideanSpace ℝ (Fin N × Fin d))
    (hα : 0 ≤ α) (hαM : α * maxSmoothness M < 1) {k : ℕ}
    (hy : ∀ t ≤ k,
      dpp2MsgY (η t) (genTraj F₁ L ρ α β η nextD nextQ w₁ e₁ x₀ t).1
          (genTraj F₁ L ρ α β η nextD nextQ w₁ e₁ x₀ t).2.1 (w₁ t) =
        dpp2MsgY (η t) (genTraj F₂ L ρ α β η nextD nextQ w₂ e₂ x₀ t).1
          (genTraj F₂ L ρ α β η nextD nextQ w₂ e₂ x₀ t).2.1 (w₂ t))
    (hz : ∀ t ≤ k,
      let s₁ := genTraj F₁ L ρ α β η nextD nextQ w₁ e₁ x₀ t
      let s₂ := genTraj F₂ L ρ α β η nextD nextQ w₂ e₂ x₀ t
      dpp2MsgZ F₁ L ρ (η t) s₁.1 s₁.2.2 (dpp2MsgY (η t) s₁.1 s₁.2.1 (w₁ t)) (e₁ t) =
        dpp2MsgZ F₂ L ρ (η t) s₂.1 s₂.2.2 (dpp2MsgY (η t) s₂.1 s₂.2.1 (w₂ t)) (e₂ t)) :
    ‖nodeSlice (genTraj F₁ L ρ α β η nextD nextQ w₁ e₁ x₀ (k + 1)).1 i₀ -
        nodeSlice (genTraj F₂ L ρ α β η nextD nextQ w₂ e₂ x₀ (k + 1)).1 i₀‖ ≤
        α * δ * (1 - (α * maxSmoothness M) ^ (k + 1)) / (1 - α * maxSmoothness M) ∧
      ‖nodeSlice (w₁ k - w₂ k) i₀‖ ≤
        α * δ * (1 - (α * maxSmoothness M) ^ k) / (1 - α * maxSmoothness M) ∧
      ‖nodeSlice (e₁ k - e₂ k) i₀‖ ≤
        δ * (1 - (α * maxSmoothness M) ^ (k + 1)) / (1 - α * maxSmoothness M) := by
  have hx_succ := genTraj_primal_norm_le_of_same_msgs hF₁ hadj L ρ α β η nextD nextQ w₁ e₁ w₂ e₂
    x₀ hα hαM (fun t ht ↦ hy t (Nat.le_of_lt_succ ht)) (fun t ht ↦ hz t (Nat.le_of_lt_succ ht))
  have hx_k := genTraj_primal_norm_le_of_same_msgs hF₁ hadj L ρ α β η nextD nextQ w₁ e₁ w₂ e₂
    x₀ hα hαM (fun t ht ↦ hy t (Nat.le_of_lt ht)) (fun t ht ↦ hz t (Nat.le_of_lt ht))
  obtain ⟨hw, he⟩ := genTraj_noise_diff_of_same_msgs F₁ F₂ L ρ α β η nextD nextQ w₁ e₁ w₂ e₂ x₀
    hy (hz k le_rfl)
  refine ⟨hx_succ, ?_, ?_⟩
  · rw [hw, nodeSlice_neg, norm_neg, nodeSlice_sub]; exact hx_k
  · rw [he, nodeSlice_neg, norm_neg, nodeSlice_sub,
      nodeSlice_gradient_stackedObjective (fun j ↦ (hadj.2.2.1 j).1 _) i₀,
      nodeSlice_gradient_stackedObjective (fun j ↦ (hadj.2.2.1 j).2 _) i₀]
    exact (norm_gradient_sub_le_of_isNodeDeltaAdjacent hF₁ hadj _ _).trans
      (geom_step_grad_bound (maxSmoothness_nonneg hF₁) hαM k hx_k)

/-- Dual variables $(\mathbf{d}^k, \mathbf{q}^k)$ of `dpp2GenState` depend only on the prior
first-round messages $\{\mathbf{y}^t\}_{t < k}$. -/
theorem dpp2GenState_dual_eq_of_msgY_eq (f₁ f₂ : Fin N → EuclideanSpace ℝ (Fin d) → ℝ)
    (L : Matrix (Fin N × Fin d) (Fin N × Fin d) ℝ) (ρ τ α₁ β₁ α₂ β₂ : ℝ) (η : ℕ → ℝ)
    (w₁ e₁ w₂ e₂ : ℕ → EuclideanSpace ℝ (Fin N × Fin d))
    (x₀₁ x₀₂ : EuclideanSpace ℝ (Fin N × Fin d)) {k : ℕ}
    (hy : ∀ t < k,
      dpp2MsgY (η t) (dpp2GenState f₁ L ρ τ α₁ β₁ η w₁ e₁ x₀₁ t).1
          (dpp2GenState f₁ L ρ τ α₁ β₁ η w₁ e₁ x₀₁ t).2.1 (w₁ t) =
        dpp2MsgY (η t) (dpp2GenState f₂ L ρ τ α₂ β₂ η w₂ e₂ x₀₂ t).1
          (dpp2GenState f₂ L ρ τ α₂ β₂ η w₂ e₂ x₀₂ t).2.1 (w₂ t)) :
    (dpp2GenState f₁ L ρ τ α₁ β₁ η w₁ e₁ x₀₁ k).2 =
      (dpp2GenState f₂ L ρ τ α₂ β₂ η w₂ e₂ x₀₂ k).2 := by
  simp_rw [← genTraj_eq_dpp2GenState] at hy ⊢
  exact genTraj_dual_eq_of_msgY_eq f₁ f₂ L ρ α₁ β₁ α₂ β₂ η _ _ w₁ e₁ w₂ e₂ x₀₁ x₀₂ hy

/-- Dual variables $(\mathbf{d}^k, \mathbf{q}^k)$ of `dpp2State` depend only on the prior
first-round messages $\{\mathbf{y}^t\}_{t < k}$. -/
theorem dpp2State_dual_eq_of_msgY_eq (f₁ f₂ : Fin N → EuclideanSpace ℝ (Fin d) → ℝ)
    (L : Matrix (Fin N × Fin d) (Fin N × Fin d) ℝ) (ρ α₁ β₁ α₂ β₂ : ℝ) (η : ℕ → ℝ)
    (w₁ e₁ w₂ e₂ : ℕ → EuclideanSpace ℝ (Fin N × Fin d))
    (x₀₁ x₀₂ : EuclideanSpace ℝ (Fin N × Fin d)) {k : ℕ}
    (hy : ∀ t < k,
      dpp2MsgY (η t) (dpp2State f₁ L ρ α₁ β₁ η w₁ e₁ x₀₁ t).1
          (dpp2State f₁ L ρ α₁ β₁ η w₁ e₁ x₀₁ t).2.1 (w₁ t) =
        dpp2MsgY (η t) (dpp2State f₂ L ρ α₂ β₂ η w₂ e₂ x₀₂ t).1
          (dpp2State f₂ L ρ α₂ β₂ η w₂ e₂ x₀₂ t).2.1 (w₂ t)) :
    (dpp2State f₁ L ρ α₁ β₁ η w₁ e₁ x₀₁ k).2 =
      (dpp2State f₂ L ρ α₂ β₂ η w₂ e₂ x₀₂ k).2 := by
  simp_rw [← genTraj_eq_dpp2State] at hy ⊢
  exact genTraj_dual_eq_of_msgY_eq f₁ f₂ L ρ α₁ β₁ α₂ β₂ η _ _ w₁ e₁ w₂ e₂ x₀₁ x₀₂ hy

/-- Primal step $\mathbf{x}^{k+1}$ of `dpp2GenState` expressed in terms of
$(\mathbf{x}^k, \mathbf{d}^k, \mathbf{q}^k)$ and $(\mathbf{y}^k, \mathbf{z}^k)$. -/
theorem dpp2GenState_primal_succ_eq_of_msgs (f : Fin N → EuclideanSpace ℝ (Fin d) → ℝ)
    (L : Matrix (Fin N × Fin d) (Fin N × Fin d) ℝ) (ρ τ α β : ℝ) (η : ℕ → ℝ)
    (w e : ℕ → EuclideanSpace ℝ (Fin N × Fin d))
    (x₀ : EuclideanSpace ℝ (Fin N × Fin d)) (k : ℕ) :
    let s := dpp2GenState f L ρ τ α β η w e x₀ k
    let y := dpp2MsgY (η k) s.1 s.2.1 (w k)
    let z := dpp2MsgZ f L ρ (η k) s.1 s.2.2 y (e k)
    (dpp2GenState f L ρ τ α β η w e x₀ (k + 1)).1 =
      y - (1 - η k) • s.2.1 -
        α • (gradient (stackedObjective f) s.1 + η k • s.2.2 + ρ • L.toEuclideanLin y) +
        β • L.toEuclideanLin z := by
  simp_rw [← genTraj_eq_dpp2GenState]
  exact genTraj_primal_succ_eq_of_msgs f L ρ α β η _ _ w e x₀ k

/-- Primal step $\mathbf{x}^{k+1}$ of `dpp2State` expressed in terms of
$(\mathbf{x}^k, \mathbf{d}^k, \mathbf{q}^k)$ and $(\mathbf{y}^k, \mathbf{z}^k)$. -/
theorem dpp2State_primal_succ_eq_of_msgs (f : Fin N → EuclideanSpace ℝ (Fin d) → ℝ)
    (L : Matrix (Fin N × Fin d) (Fin N × Fin d) ℝ) (ρ α β : ℝ) (η : ℕ → ℝ)
    (w e : ℕ → EuclideanSpace ℝ (Fin N × Fin d))
    (x₀ : EuclideanSpace ℝ (Fin N × Fin d)) (k : ℕ) :
    let s := dpp2State f L ρ α β η w e x₀ k
    let y := dpp2MsgY (η k) s.1 s.2.1 (w k)
    let z := dpp2MsgZ f L ρ (η k) s.1 s.2.2 y (e k)
    (dpp2State f L ρ α β η w e x₀ (k + 1)).1 =
      y - (1 - η k) • s.2.1 -
        α • (gradient (stackedObjective f) s.1 + η k • s.2.2 + ρ • L.toEuclideanLin y) +
        β • L.toEuclideanLin z := by
  simp_rw [← genTraj_eq_dpp2State]
  exact genTraj_primal_succ_eq_of_msgs f L ρ α β η _ _ w e x₀ k

/-- Perturbation difference identities $\Delta \mathbf{w}^k = -\Delta \mathbf{x}^k$ and
$\Delta \mathbf{e}^k = -\Delta \nabla \tilde{f}(\mathbf{x}^k)$ along `dpp2GenState`. -/
theorem dpp2GenState_noise_diff_of_same_msgs (f₁ f₂ : Fin N → EuclideanSpace ℝ (Fin d) → ℝ)
    (L : Matrix (Fin N × Fin d) (Fin N × Fin d) ℝ) (ρ τ α β : ℝ) (η : ℕ → ℝ)
    (w₁ e₁ w₂ e₂ : ℕ → EuclideanSpace ℝ (Fin N × Fin d))
    (x₀ : EuclideanSpace ℝ (Fin N × Fin d)) {k : ℕ}
    (hy : ∀ t ≤ k,
      dpp2MsgY (η t) (dpp2GenState f₁ L ρ τ α β η w₁ e₁ x₀ t).1
          (dpp2GenState f₁ L ρ τ α β η w₁ e₁ x₀ t).2.1 (w₁ t) =
        dpp2MsgY (η t) (dpp2GenState f₂ L ρ τ α β η w₂ e₂ x₀ t).1
          (dpp2GenState f₂ L ρ τ α β η w₂ e₂ x₀ t).2.1 (w₂ t))
    (hz :
      let s₁ := dpp2GenState f₁ L ρ τ α β η w₁ e₁ x₀ k
      let s₂ := dpp2GenState f₂ L ρ τ α β η w₂ e₂ x₀ k
      dpp2MsgZ f₁ L ρ (η k) s₁.1 s₁.2.2 (dpp2MsgY (η k) s₁.1 s₁.2.1 (w₁ k)) (e₁ k) =
        dpp2MsgZ f₂ L ρ (η k) s₂.1 s₂.2.2 (dpp2MsgY (η k) s₂.1 s₂.2.1 (w₂ k)) (e₂ k)) :
    w₁ k - w₂ k =
        -((dpp2GenState f₁ L ρ τ α β η w₁ e₁ x₀ k).1 -
          (dpp2GenState f₂ L ρ τ α β η w₂ e₂ x₀ k).1) ∧
      e₁ k - e₂ k =
        -(gradient (stackedObjective f₁) (dpp2GenState f₁ L ρ τ α β η w₁ e₁ x₀ k).1 -
          gradient (stackedObjective f₂) (dpp2GenState f₂ L ρ τ α β η w₂ e₂ x₀ k).1) := by
  simp_rw [← genTraj_eq_dpp2GenState] at hy hz ⊢
  exact genTraj_noise_diff_of_same_msgs f₁ f₂ L ρ α β η _ _ w₁ e₁ w₂ e₂ x₀ hy hz

/-- Perturbation difference identities $\Delta \mathbf{w}^k = -\Delta \mathbf{x}^k$ and
$\Delta \mathbf{e}^k = -\Delta \nabla \tilde{f}(\mathbf{x}^k)$ along `dpp2State`. -/
theorem dpp2State_noise_diff_of_same_msgs (f₁ f₂ : Fin N → EuclideanSpace ℝ (Fin d) → ℝ)
    (L : Matrix (Fin N × Fin d) (Fin N × Fin d) ℝ) (ρ α β : ℝ) (η : ℕ → ℝ)
    (w₁ e₁ w₂ e₂ : ℕ → EuclideanSpace ℝ (Fin N × Fin d))
    (x₀ : EuclideanSpace ℝ (Fin N × Fin d)) {k : ℕ}
    (hy : ∀ t ≤ k,
      dpp2MsgY (η t) (dpp2State f₁ L ρ α β η w₁ e₁ x₀ t).1
          (dpp2State f₁ L ρ α β η w₁ e₁ x₀ t).2.1 (w₁ t) =
        dpp2MsgY (η t) (dpp2State f₂ L ρ α β η w₂ e₂ x₀ t).1
          (dpp2State f₂ L ρ α β η w₂ e₂ x₀ t).2.1 (w₂ t))
    (hz :
      let s₁ := dpp2State f₁ L ρ α β η w₁ e₁ x₀ k
      let s₂ := dpp2State f₂ L ρ α β η w₂ e₂ x₀ k
      dpp2MsgZ f₁ L ρ (η k) s₁.1 s₁.2.2 (dpp2MsgY (η k) s₁.1 s₁.2.1 (w₁ k)) (e₁ k) =
        dpp2MsgZ f₂ L ρ (η k) s₂.1 s₂.2.2 (dpp2MsgY (η k) s₂.1 s₂.2.1 (w₂ k)) (e₂ k)) :
    w₁ k - w₂ k =
        -((dpp2State f₁ L ρ α β η w₁ e₁ x₀ k).1 -
          (dpp2State f₂ L ρ α β η w₂ e₂ x₀ k).1) ∧
      e₁ k - e₂ k =
        -(gradient (stackedObjective f₁) (dpp2State f₁ L ρ α β η w₁ e₁ x₀ k).1 -
          gradient (stackedObjective f₂) (dpp2State f₂ L ρ α β η w₂ e₂ x₀ k).1) := by
  simp_rw [← genTraj_eq_dpp2State] at hy hz ⊢
  exact genTraj_noise_diff_of_same_msgs f₁ f₂ L ρ α β η _ _ w₁ e₁ w₂ e₂ x₀ hy hz

/-- Primal difference recursion $\Delta \mathbf{x}^{k+1} = -\alpha \Delta \nabla
\tilde{f}(\mathbf{x}^k)$ along `dpp2GenState`. -/
theorem dpp2GenState_primal_diff_succ_of_same_msgs (f₁ f₂ : Fin N → EuclideanSpace ℝ (Fin d) → ℝ)
    (L : Matrix (Fin N × Fin d) (Fin N × Fin d) ℝ) (ρ τ α β : ℝ) (η : ℕ → ℝ)
    (w₁ e₁ w₂ e₂ : ℕ → EuclideanSpace ℝ (Fin N × Fin d))
    (x₀ : EuclideanSpace ℝ (Fin N × Fin d)) {k : ℕ}
    (hy : ∀ t ≤ k,
      dpp2MsgY (η t) (dpp2GenState f₁ L ρ τ α β η w₁ e₁ x₀ t).1
          (dpp2GenState f₁ L ρ τ α β η w₁ e₁ x₀ t).2.1 (w₁ t) =
        dpp2MsgY (η t) (dpp2GenState f₂ L ρ τ α β η w₂ e₂ x₀ t).1
          (dpp2GenState f₂ L ρ τ α β η w₂ e₂ x₀ t).2.1 (w₂ t))
    (hz :
      let s₁ := dpp2GenState f₁ L ρ τ α β η w₁ e₁ x₀ k
      let s₂ := dpp2GenState f₂ L ρ τ α β η w₂ e₂ x₀ k
      dpp2MsgZ f₁ L ρ (η k) s₁.1 s₁.2.2 (dpp2MsgY (η k) s₁.1 s₁.2.1 (w₁ k)) (e₁ k) =
        dpp2MsgZ f₂ L ρ (η k) s₂.1 s₂.2.2 (dpp2MsgY (η k) s₂.1 s₂.2.1 (w₂ k)) (e₂ k)) :
    (dpp2GenState f₁ L ρ τ α β η w₁ e₁ x₀ (k + 1)).1 -
        (dpp2GenState f₂ L ρ τ α β η w₂ e₂ x₀ (k + 1)).1 =
      -α • (gradient (stackedObjective f₁) (dpp2GenState f₁ L ρ τ α β η w₁ e₁ x₀ k).1 -
        gradient (stackedObjective f₂) (dpp2GenState f₂ L ρ τ α β η w₂ e₂ x₀ k).1) := by
  simp_rw [← genTraj_eq_dpp2GenState] at hy hz ⊢
  exact genTraj_primal_diff_succ_of_same_msgs f₁ f₂ L ρ α β η _ _ w₁ e₁ w₂ e₂ x₀ hy hz

/-- Primal difference recursion $\Delta \mathbf{x}^{k+1} = -\alpha \Delta \nabla
\tilde{f}(\mathbf{x}^k)$ along `dpp2State`. -/
theorem dpp2State_primal_diff_succ_of_same_msgs (f₁ f₂ : Fin N → EuclideanSpace ℝ (Fin d) → ℝ)
    (L : Matrix (Fin N × Fin d) (Fin N × Fin d) ℝ) (ρ α β : ℝ) (η : ℕ → ℝ)
    (w₁ e₁ w₂ e₂ : ℕ → EuclideanSpace ℝ (Fin N × Fin d))
    (x₀ : EuclideanSpace ℝ (Fin N × Fin d)) {k : ℕ}
    (hy : ∀ t ≤ k,
      dpp2MsgY (η t) (dpp2State f₁ L ρ α β η w₁ e₁ x₀ t).1
          (dpp2State f₁ L ρ α β η w₁ e₁ x₀ t).2.1 (w₁ t) =
        dpp2MsgY (η t) (dpp2State f₂ L ρ α β η w₂ e₂ x₀ t).1
          (dpp2State f₂ L ρ α β η w₂ e₂ x₀ t).2.1 (w₂ t))
    (hz :
      let s₁ := dpp2State f₁ L ρ α β η w₁ e₁ x₀ k
      let s₂ := dpp2State f₂ L ρ α β η w₂ e₂ x₀ k
      dpp2MsgZ f₁ L ρ (η k) s₁.1 s₁.2.2 (dpp2MsgY (η k) s₁.1 s₁.2.1 (w₁ k)) (e₁ k) =
        dpp2MsgZ f₂ L ρ (η k) s₂.1 s₂.2.2 (dpp2MsgY (η k) s₂.1 s₂.2.1 (w₂ k)) (e₂ k)) :
    (dpp2State f₁ L ρ α β η w₁ e₁ x₀ (k + 1)).1 -
        (dpp2State f₂ L ρ α β η w₂ e₂ x₀ (k + 1)).1 =
      -α • (gradient (stackedObjective f₁) (dpp2State f₁ L ρ α β η w₁ e₁ x₀ k).1 -
        gradient (stackedObjective f₂) (dpp2State f₂ L ρ α β η w₂ e₂ x₀ k).1) := by
  simp_rw [← genTraj_eq_dpp2State] at hy hz ⊢
  exact genTraj_primal_diff_succ_of_same_msgs f₁ f₂ L ρ α β η _ _ w₁ e₁ w₂ e₂ x₀ hy hz

/-- Off-node primal invariance along `dpp2GenState` for $i \ne i_0$ under node-$i_0$
$\delta$-adjacency and identical prior messages. -/
theorem dpp2GenState_slice_eq_of_ne_of_same_msgs
    {F₁ F₂ : Fin N → EuclideanSpace ℝ (Fin d) → ℝ} {δ : ℝ} {i₀ : Fin N}
    (hadj : IsNodeDeltaAdjacent δ i₀ F₁ F₂)
    (L : Matrix (Fin N × Fin d) (Fin N × Fin d) ℝ) (ρ τ α β : ℝ) (η : ℕ → ℝ)
    (w₁ e₁ w₂ e₂ : ℕ → EuclideanSpace ℝ (Fin N × Fin d))
    (x₀ : EuclideanSpace ℝ (Fin N × Fin d)) {i : Fin N} (hi : i ≠ i₀) {k : ℕ}
    (hy : ∀ t < k,
      dpp2MsgY (η t) (dpp2GenState F₁ L ρ τ α β η w₁ e₁ x₀ t).1
          (dpp2GenState F₁ L ρ τ α β η w₁ e₁ x₀ t).2.1 (w₁ t) =
        dpp2MsgY (η t) (dpp2GenState F₂ L ρ τ α β η w₂ e₂ x₀ t).1
          (dpp2GenState F₂ L ρ τ α β η w₂ e₂ x₀ t).2.1 (w₂ t))
    (hz : ∀ t < k,
      let s₁ := dpp2GenState F₁ L ρ τ α β η w₁ e₁ x₀ t
      let s₂ := dpp2GenState F₂ L ρ τ α β η w₂ e₂ x₀ t
      dpp2MsgZ F₁ L ρ (η t) s₁.1 s₁.2.2 (dpp2MsgY (η t) s₁.1 s₁.2.1 (w₁ t)) (e₁ t) =
        dpp2MsgZ F₂ L ρ (η t) s₂.1 s₂.2.2 (dpp2MsgY (η t) s₂.1 s₂.2.1 (w₂ t)) (e₂ t)) :
    nodeSlice (dpp2GenState F₁ L ρ τ α β η w₁ e₁ x₀ k).1 i =
      nodeSlice (dpp2GenState F₂ L ρ τ α β η w₂ e₂ x₀ k).1 i := by
  simp_rw [← genTraj_eq_dpp2GenState] at hy hz ⊢
  exact genTraj_slice_eq_of_ne_of_same_msgs hadj L ρ α β η _ _ w₁ e₁ w₂ e₂ x₀ hi hy hz

/-- Off-node primal invariance along `dpp2State` for $i \ne i_0$ under node-$i_0$
$\delta$-adjacency and identical prior messages. -/
theorem dpp2State_slice_eq_of_ne_of_same_msgs
    {F₁ F₂ : Fin N → EuclideanSpace ℝ (Fin d) → ℝ} {δ : ℝ} {i₀ : Fin N}
    (hadj : IsNodeDeltaAdjacent δ i₀ F₁ F₂)
    (L : Matrix (Fin N × Fin d) (Fin N × Fin d) ℝ) (ρ α β : ℝ) (η : ℕ → ℝ)
    (w₁ e₁ w₂ e₂ : ℕ → EuclideanSpace ℝ (Fin N × Fin d))
    (x₀ : EuclideanSpace ℝ (Fin N × Fin d)) {i : Fin N} (hi : i ≠ i₀) {k : ℕ}
    (hy : ∀ t < k,
      dpp2MsgY (η t) (dpp2State F₁ L ρ α β η w₁ e₁ x₀ t).1
          (dpp2State F₁ L ρ α β η w₁ e₁ x₀ t).2.1 (w₁ t) =
        dpp2MsgY (η t) (dpp2State F₂ L ρ α β η w₂ e₂ x₀ t).1
          (dpp2State F₂ L ρ α β η w₂ e₂ x₀ t).2.1 (w₂ t))
    (hz : ∀ t < k,
      let s₁ := dpp2State F₁ L ρ α β η w₁ e₁ x₀ t
      let s₂ := dpp2State F₂ L ρ α β η w₂ e₂ x₀ t
      dpp2MsgZ F₁ L ρ (η t) s₁.1 s₁.2.2 (dpp2MsgY (η t) s₁.1 s₁.2.1 (w₁ t)) (e₁ t) =
        dpp2MsgZ F₂ L ρ (η t) s₂.1 s₂.2.2 (dpp2MsgY (η t) s₂.1 s₂.2.1 (w₂ t)) (e₂ t)) :
    nodeSlice (dpp2State F₁ L ρ α β η w₁ e₁ x₀ k).1 i =
      nodeSlice (dpp2State F₂ L ρ α β η w₂ e₂ x₀ k).1 i := by
  simp_rw [← genTraj_eq_dpp2State] at hy hz ⊢
  exact genTraj_slice_eq_of_ne_of_same_msgs hadj L ρ α β η _ _ w₁ e₁ w₂ e₂ x₀ hi hy hz

/-- Geometric sensitivity bounds at node $i_0$ for $\|\Delta x_{i_0}^{k+1}\|$,
$\|\Delta w_{i_0}^k\|$, and $\|\Delta e_{i_0}^k\|$ along `dpp2GenState` when $\alpha \ge 0$ and
$\alpha \bar{M} < 1$. -/
theorem dpp2GenState_sensitivity_le_of_same_msgs [NeZero N]
    {M : Fin N → ℝ} {F₁ F₂ : Fin N → EuclideanSpace ℝ (Fin d) → ℝ}
    (hF₁ : IsSmoothLocalObjectives M F₁) {δ : ℝ} {i₀ : Fin N}
    (hadj : IsNodeDeltaAdjacent δ i₀ F₁ F₂)
    (L : Matrix (Fin N × Fin d) (Fin N × Fin d) ℝ) (ρ τ α β : ℝ) (η : ℕ → ℝ)
    (w₁ e₁ w₂ e₂ : ℕ → EuclideanSpace ℝ (Fin N × Fin d))
    (x₀ : EuclideanSpace ℝ (Fin N × Fin d))
    (hα : 0 ≤ α) (hαM : α * maxSmoothness M < 1) {k : ℕ}
    (hy : ∀ t ≤ k,
      dpp2MsgY (η t) (dpp2GenState F₁ L ρ τ α β η w₁ e₁ x₀ t).1
          (dpp2GenState F₁ L ρ τ α β η w₁ e₁ x₀ t).2.1 (w₁ t) =
        dpp2MsgY (η t) (dpp2GenState F₂ L ρ τ α β η w₂ e₂ x₀ t).1
          (dpp2GenState F₂ L ρ τ α β η w₂ e₂ x₀ t).2.1 (w₂ t))
    (hz : ∀ t ≤ k,
      let s₁ := dpp2GenState F₁ L ρ τ α β η w₁ e₁ x₀ t
      let s₂ := dpp2GenState F₂ L ρ τ α β η w₂ e₂ x₀ t
      dpp2MsgZ F₁ L ρ (η t) s₁.1 s₁.2.2 (dpp2MsgY (η t) s₁.1 s₁.2.1 (w₁ t)) (e₁ t) =
        dpp2MsgZ F₂ L ρ (η t) s₂.1 s₂.2.2 (dpp2MsgY (η t) s₂.1 s₂.2.1 (w₂ t)) (e₂ t)) :
    ‖nodeSlice (dpp2GenState F₁ L ρ τ α β η w₁ e₁ x₀ (k + 1)).1 i₀ -
        nodeSlice (dpp2GenState F₂ L ρ τ α β η w₂ e₂ x₀ (k + 1)).1 i₀‖ ≤
        α * δ * (1 - (α * maxSmoothness M) ^ (k + 1)) / (1 - α * maxSmoothness M) ∧
      ‖nodeSlice (w₁ k - w₂ k) i₀‖ ≤
        α * δ * (1 - (α * maxSmoothness M) ^ k) / (1 - α * maxSmoothness M) ∧
      ‖nodeSlice (e₁ k - e₂ k) i₀‖ ≤
        δ * (1 - (α * maxSmoothness M) ^ (k + 1)) / (1 - α * maxSmoothness M) := by
  simp_rw [← genTraj_eq_dpp2GenState] at hy hz ⊢
  exact genTraj_sensitivity_le_of_same_msgs hF₁ hadj L ρ α β η _ _ w₁ e₁ w₂ e₂ x₀ hα hαM hy hz

/-- Geometric sensitivity bounds at node $i_0$ for $\|\Delta x_{i_0}^{k+1}\|$,
$\|\Delta w_{i_0}^k\|$, and $\|\Delta e_{i_0}^k\|$ along `dpp2State` when $\alpha \ge 0$ and
$\alpha \bar{M} < 1$. -/
theorem dpp2State_sensitivity_le_of_same_msgs [NeZero N]
    {M : Fin N → ℝ} {F₁ F₂ : Fin N → EuclideanSpace ℝ (Fin d) → ℝ}
    (hF₁ : IsSmoothLocalObjectives M F₁) {δ : ℝ} {i₀ : Fin N}
    (hadj : IsNodeDeltaAdjacent δ i₀ F₁ F₂)
    (L : Matrix (Fin N × Fin d) (Fin N × Fin d) ℝ) (ρ α β : ℝ) (η : ℕ → ℝ)
    (w₁ e₁ w₂ e₂ : ℕ → EuclideanSpace ℝ (Fin N × Fin d))
    (x₀ : EuclideanSpace ℝ (Fin N × Fin d))
    (hα : 0 ≤ α) (hαM : α * maxSmoothness M < 1) {k : ℕ}
    (hy : ∀ t ≤ k,
      dpp2MsgY (η t) (dpp2State F₁ L ρ α β η w₁ e₁ x₀ t).1
          (dpp2State F₁ L ρ α β η w₁ e₁ x₀ t).2.1 (w₁ t) =
        dpp2MsgY (η t) (dpp2State F₂ L ρ α β η w₂ e₂ x₀ t).1
          (dpp2State F₂ L ρ α β η w₂ e₂ x₀ t).2.1 (w₂ t))
    (hz : ∀ t ≤ k,
      let s₁ := dpp2State F₁ L ρ α β η w₁ e₁ x₀ t
      let s₂ := dpp2State F₂ L ρ α β η w₂ e₂ x₀ t
      dpp2MsgZ F₁ L ρ (η t) s₁.1 s₁.2.2 (dpp2MsgY (η t) s₁.1 s₁.2.1 (w₁ t)) (e₁ t) =
        dpp2MsgZ F₂ L ρ (η t) s₂.1 s₂.2.2 (dpp2MsgY (η t) s₂.1 s₂.2.1 (w₂ t)) (e₂ t)) :
    ‖nodeSlice (dpp2State F₁ L ρ α β η w₁ e₁ x₀ (k + 1)).1 i₀ -
        nodeSlice (dpp2State F₂ L ρ α β η w₂ e₂ x₀ (k + 1)).1 i₀‖ ≤
        α * δ * (1 - (α * maxSmoothness M) ^ (k + 1)) / (1 - α * maxSmoothness M) ∧
      ‖nodeSlice (w₁ k - w₂ k) i₀‖ ≤
        α * δ * (1 - (α * maxSmoothness M) ^ k) / (1 - α * maxSmoothness M) ∧
      ‖nodeSlice (e₁ k - e₂ k) i₀‖ ≤
        δ * (1 - (α * maxSmoothness M) ^ (k + 1)) / (1 - α * maxSmoothness M) := by
  simp_rw [← genTraj_eq_dpp2State] at hy hz ⊢
  exact genTraj_sensitivity_le_of_same_msgs hF₁ hadj L ρ α β η _ _ w₁ e₁ w₂ e₂ x₀ hα hαM hy hz

end TrajectorySensitivity

end Papers.arxiv_2511_02283

end
