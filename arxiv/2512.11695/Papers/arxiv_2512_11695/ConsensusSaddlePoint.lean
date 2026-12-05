module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alan Bonomi, Francesco Banelli, Antonio
   Terpin, "Particle Image Velocimetry Refinement via Consensus ADMM for Active Fluid Control",
   arXiv:2512.11695 (v3), https://arxiv.org/abs/2512.11695. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.ADMM.Basic
public import Papers.arxiv_2512_11695.ProximalData
public import Papers.arxiv_2512_11695.RegularizationOps

import Mathlib.Analysis.Convex.Slope
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-!
# Primal Equivalence, Coercivity Attainment, and Saddle-Point Existence for PIV Refinement

Centralized PIV refinement objective with inner-weighted data-fidelity terms, equivalence with
constrained consensus minimization, consensus operator norm identities, unconditional primal
attainment for nonnegative confidence weights (including partially supported or zero-weight
coordinates via orthogonal projection of the cropped-interior spatial regularizer), and ADMM
saddle-point existence for general convex radially coercive losses as well as the `ℓ₁`, `ℓ₂`, and
Huber data-fidelity terms from *Particle Image Velocimetry Refinement via Consensus ADMM for Active
Fluid Control* (`arXiv:2512.11695v3`).

## Main declarations

- **Problem equivalence & norms**: `Papers.arxiv_2512_11695.pivRefinementObj`,
  `Papers.arxiv_2512_11695.pivRefinementObj_def`,
  `Papers.arxiv_2512_11695.pivRefinementObj_eq_sum`,
  `Papers.arxiv_2512_11695.pivRefinementObj_nonneg`,
  `Papers.arxiv_2512_11695.convexOn_pivRefinementObj`,
  `Papers.arxiv_2512_11695.continuous_pivRefinementObj`,
  `Papers.arxiv_2512_11695.isMinOn_pivRefinementObj_iff`,
  `Papers.arxiv_2512_11695.norm_sq_consensusOp_apply`,
  `Papers.arxiv_2512_11695.norm_consensusOp_apply`,
  `Papers.arxiv_2512_11695.norm_sq_negConsensusMap_apply`,
  `Papers.arxiv_2512_11695.norm_negConsensusMap_apply`.
- **Coercivity, attainment, and saddle points**:
  `Papers.arxiv_2512_11695.exists_isMinOn_pivRefinementObj_of_coercive`,
  `Papers.arxiv_2512_11695.radialCoercive_abs`,
  `Papers.arxiv_2512_11695.radialCoercive_sqLoss`,
  `Papers.arxiv_2512_11695.radialCoercive_huber`,
  `Papers.arxiv_2512_11695.exists_isAdmmSaddlePoint_of_isMinOn_pivRefinementObj`,
  `Papers.arxiv_2512_11695.exists_isAdmmSaddlePoint_pivRefinement_of_coercive`,
  `Papers.arxiv_2512_11695.exists_isAdmmSaddlePoint_pivRefinement_l1`,
  `Papers.arxiv_2512_11695.exists_isAdmmSaddlePoint_pivRefinement_l2`,
  `Papers.arxiv_2512_11695.exists_isAdmmSaddlePoint_pivRefinement_huber`.

## Source correspondence

Anchored to `sections/method.tex` (`arXiv:2512.11695v3`):

- `sections/method.tex` (`\label{sec:problem}`, L1--34): `pivRefinementObj`,
  `pivRefinementObj_eq_sum`, `isMinOn_pivRefinementObj_iff`.
- `sections/method.tex` (`\label{subsec:distributed_data_term}`,
  L99--175): `exists_isMinOn_pivRefinementObj_of_coercive`,
  `exists_isAdmmSaddlePoint_of_isMinOn_pivRefinementObj`,
  `exists_isAdmmSaddlePoint_pivRefinement_of_coercive`.
-/

public section

open scoped InnerProductSpace

namespace Papers.arxiv_2512_11695

/-! ### 1. Problem equivalence and consensus operator norms -/

section ProblemEquivalence

/-- Centralized PIV refinement objective combining distributed data-fidelity terms across `N`
candidate estimators and the spatial regularization penalty:
`∑ i, dataTerm (w i) φ (uHat i) z + pivReg lamS lamAcc lamDiv K z`. -/
noncomputable def pivRefinementObj {N H W : ℕ} (w : Fin N → Fin 2 × Grid H W → ℝ)
    (φ : ℝ → ℝ) (uHat : Fin N → FlowField (Grid H W)) (lamS lamAcc lamDiv : ℝ)
    (K : Fin 3 × Fin 3 → ℝ) (z : FlowField (Grid H W)) : ℝ :=
  dataTermSum w φ uHat (consensusOp N (Grid H W) z) + pivReg lamS lamAcc lamDiv K z

/-- Definitional unfolding of `pivRefinementObj`. -/
theorem pivRefinementObj_def {N H W : ℕ} (w : Fin N → Fin 2 × Grid H W → ℝ)
    (φ : ℝ → ℝ) (uHat : Fin N → FlowField (Grid H W)) (lamS lamAcc lamDiv : ℝ)
    (K : Fin 3 × Fin 3 → ℝ) (z : FlowField (Grid H W)) :
    pivRefinementObj w φ uHat lamS lamAcc lamDiv K z =
      dataTermSum w φ uHat (consensusOp N (Grid H W) z) + pivReg lamS lamAcc lamDiv K z := by rfl

/-- Explicit finite-sum expansion of `pivRefinementObj` over the `N` estimator data terms. -/
theorem pivRefinementObj_eq_sum {N H W : ℕ} (w : Fin N → Fin 2 × Grid H W → ℝ)
    (φ : ℝ → ℝ) (uHat : Fin N → FlowField (Grid H W)) (lamS lamAcc lamDiv : ℝ)
    (K : Fin 3 × Fin 3 → ℝ) (z : FlowField (Grid H W)) :
    pivRefinementObj w φ uHat lamS lamAcc lamDiv K z =
      (∑ i : Fin N, dataTerm (w i) φ (uHat i) z) + pivReg lamS lamAcc lamDiv K z := by
  rw [pivRefinementObj_def, dataTermSum_def]; simp only [consensusOp_apply]

/-- Global nonnegativity of `pivRefinementObj` under nonnegative scalar loss and regularization
parameters. -/
theorem pivRefinementObj_nonneg {N H W : ℕ} (w : Fin N → Fin 2 × Grid H W → ℝ) {φ : ℝ → ℝ}
    (hφ : ∀ t, 0 ≤ φ t) (uHat : Fin N → FlowField (Grid H W))
    {lamS lamAcc lamDiv : ℝ} (hS : 0 ≤ lamS) (hAcc : 0 ≤ lamAcc) (hDiv : 0 ≤ lamDiv)
    (K : Fin 3 × Fin 3 → ℝ) (z : FlowField (Grid H W)) :
    0 ≤ pivRefinementObj w φ uHat lamS lamAcc lamDiv K z :=
  pivRefinementObj_def w φ uHat lamS lamAcc lamDiv K z ▸
    add_nonneg (dataTermSum_nonneg w hφ uHat _) (pivReg_nonneg hS hAcc hDiv K z)

/-- Global convexity of `pivRefinementObj` whenever `φ` is convex on `ℝ` and
`λ_s, λ_acc, λ_div ≥ 0`. -/
theorem convexOn_pivRefinementObj {N H W : ℕ} (w : Fin N → Fin 2 × Grid H W → ℝ) {φ : ℝ → ℝ}
    (hφ : ConvexOn ℝ Set.univ φ) (uHat : Fin N → FlowField (Grid H W))
    {lamS lamAcc lamDiv : ℝ} (hS : 0 ≤ lamS) (hAcc : 0 ≤ lamAcc) (hDiv : 0 ≤ lamDiv)
    (K : Fin 3 × Fin 3 → ℝ) :
    ConvexOn ℝ Set.univ (pivRefinementObj w φ uHat lamS lamAcc lamDiv K) := by
  refine ⟨convex_univ, fun z₁ _ z₂ _ a b ha hb hab ↦ ?_⟩
  simp only [pivRefinementObj_def, map_add, map_smul, smul_eq_mul]
  have h1 := (convexOn_dataTermSum w hφ uHat).2 (Set.mem_univ (consensusOp N (Grid H W) z₁))
    (Set.mem_univ (consensusOp N (Grid H W) z₂)) ha hb hab
  have h2 := (convexOn_pivReg H W hS hAcc hDiv K).2 (Set.mem_univ z₁) (Set.mem_univ z₂) ha hb hab
  simp only [smul_eq_mul] at h1 h2; linarith

/-- Global continuity of `pivRefinementObj` whenever the scalar loss `φ` is continuous. -/
theorem continuous_pivRefinementObj {N H W : ℕ} (w : Fin N → Fin 2 × Grid H W → ℝ) {φ : ℝ → ℝ}
    (hφ : Continuous φ) (uHat : Fin N → FlowField (Grid H W)) (lamS lamAcc lamDiv : ℝ)
    (K : Fin 3 × Fin 3 → ℝ) : Continuous (pivRefinementObj w φ uHat lamS lamAcc lamDiv K) := by
  have hfun : pivRefinementObj w φ uHat lamS lamAcc lamDiv K = fun z ↦
      dataTermSum w φ uHat (consensusOp N (Grid H W) z) + pivReg lamS lamAcc lamDiv K z := rfl
  rw [hfun]
  exact ((continuous_dataTermSum w hφ uHat).comp (consensusOp N (Grid H W)).continuous).add
    (continuous_pivReg H W lamS lamAcc lamDiv K)

/-- Equivalence between unconstrained minimization of `pivRefinementObj` and constrained consensus
minimization over `{(x, z) | x - consensusOp N (Grid H W) z = 0}`. -/
theorem isMinOn_pivRefinementObj_iff {N H W : ℕ} (w : Fin N → Fin 2 × Grid H W → ℝ)
    (φ : ℝ → ℝ) (uHat : Fin N → FlowField (Grid H W)) (lamS lamAcc lamDiv : ℝ)
    (K : Fin 3 × Fin 3 → ℝ) (z : FlowField (Grid H W)) :
    IsMinOn (pivRefinementObj w φ uHat lamS lamAcc lamDiv K) Set.univ z ↔
      IsMinOn (fun p : PiLp 2 (fun _ : Fin N ↦ FlowField (Grid H W)) × FlowField (Grid H W) ↦
          dataTermSum w φ uHat p.1 + pivReg lamS lamAcc lamDiv K p.2)
        {p | p.1 - consensusOp N (Grid H W) p.2 = 0} (consensusOp N (Grid H W) z, z) := by
  constructor
  · intro hz p hp
    have hp1 : p.1 = consensusOp N (Grid H W) p.2 := sub_eq_zero.mp hp
    have hle := hz (Set.mem_univ p.2)
    change pivRefinementObj w φ uHat lamS lamAcc lamDiv K z ≤
      pivRefinementObj w φ uHat lamS lamAcc lamDiv K p.2 at hle
    rw [pivRefinementObj_def, pivRefinementObj_def] at hle
    change dataTermSum w φ uHat (consensusOp N (Grid H W) z) + pivReg lamS lamAcc lamDiv K z ≤
      dataTermSum w φ uHat p.1 + pivReg lamS lamAcc lamDiv K p.2
    rw [hp1]; exact hle
  · intro hp z' _
    have hmem : (consensusOp N (Grid H W) z', z') ∈
        {p : PiLp 2 (fun _ : Fin N ↦ FlowField (Grid H W)) × FlowField (Grid H W) |
          p.1 - consensusOp N (Grid H W) p.2 = 0} := sub_self (consensusOp N (Grid H W) z')
    have hle := hp hmem; dsimp only at hle
    change pivRefinementObj w φ uHat lamS lamAcc lamDiv K z ≤
      pivRefinementObj w φ uHat lamS lamAcc lamDiv K z'
    rw [pivRefinementObj_def, pivRefinementObj_def]; exact hle

/-- Exact squared norm formula for `consensusOp`: `‖consensusOp N Ω z‖ ^ 2 = N * ‖z‖ ^ 2`. -/
theorem norm_sq_consensusOp_apply {N : ℕ} {Ω : Type*} [Fintype Ω] (z : FlowField Ω) :
    ‖consensusOp N Ω z‖ ^ 2 = (N : ℝ) * ‖z‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  simp only [consensusOp_apply, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- Exact norm formula for `consensusOp`: `‖consensusOp N Ω z‖ = √N * ‖z‖`. -/
theorem norm_consensusOp_apply {N : ℕ} {Ω : Type*} [Fintype Ω] (z : FlowField Ω) :
    ‖consensusOp N Ω z‖ = √(N : ℝ) * ‖z‖ := by
  rw [← Real.sqrt_sq (norm_nonneg (consensusOp N Ω z)), norm_sq_consensusOp_apply,
    Real.sqrt_mul (Nat.cast_nonneg N), Real.sqrt_sq (norm_nonneg z)]

/-- Exact squared norm formula for `negConsensusMap`: `‖negConsensusMap N Ω z‖ ^ 2 = N * ‖z‖ ^ 2`.
-/
theorem norm_sq_negConsensusMap_apply {N : ℕ} {Ω : Type*} [Fintype Ω] (z : FlowField Ω) :
    ‖negConsensusMap N Ω z‖ ^ 2 = (N : ℝ) * ‖z‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  simp only [negConsensusMap_apply, norm_neg, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]

/-- Exact norm formula for `negConsensusMap`: `‖negConsensusMap N Ω z‖ = √N * ‖z‖`. -/
theorem norm_negConsensusMap_apply {N : ℕ} {Ω : Type*} [Fintype Ω] (z : FlowField Ω) :
    ‖negConsensusMap N Ω z‖ = √(N : ℝ) * ‖z‖ := by
  rw [← Real.sqrt_sq (norm_nonneg (negConsensusMap N Ω z)), norm_sq_negConsensusMap_apply,
    Real.sqrt_mul (Nat.cast_nonneg N), Real.sqrt_sq (norm_nonneg z)]

end ProblemEquivalence

/-! ### 4. Coercivity, primal attainment, and saddle-point existence -/

section PrimalAndSaddleExistence

private lemma exists_bddBelow_of_continuous_coercive {φ : ℝ → ℝ} (hcont : Continuous φ)
    (hcoerc : ∀ M : ℝ, ∃ R : ℝ, ∀ t : ℝ, R ≤ |t| → M ≤ φ t) : ∃ m : ℝ, ∀ t : ℝ, m ≤ φ t := by
  obtain ⟨R₀, hR₀⟩ := hcoerc (φ 0); let R : ℝ := max R₀ 1
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  obtain ⟨t₀, _, ht₀_min⟩ := (isCompact_closedBall (0 : ℝ) R).exists_isMinOn
    ⟨0, Metric.mem_closedBall_self hR_pos.le⟩ hcont.continuousOn
  refine ⟨φ t₀, fun t ↦ ?_⟩
  by_cases ht : |t| ≤ R
  · exact ht₀_min (by simpa [Metric.mem_closedBall, dist_zero_right] using ht)
  · exact (ht₀_min (Metric.mem_closedBall_self hR_pos.le)).trans
      (hR₀ t ((le_max_left R₀ 1).trans (le_of_not_ge ht)))

private noncomputable def pivRegOp (H W : ℕ) (lamS lamAcc lamDiv : ℝ)
    (K : Fin 3 × Fin 3 → ℝ) :
    FlowField (Grid H W) →L[ℝ] PiLp 2 (fun _ : Fin 7 ↦ EuclideanSpace ℝ (InteriorGrid H W)) :=
  let comp : Fin 7 → (FlowField (Grid H W) →L[ℝ] EuclideanSpace ℝ (InteriorGrid H W)) :=
    ![√lamS • (centralDiffX H W ∘L flowFieldXCLM (Grid H W)),
      √lamS • (centralDiffY H W ∘L flowFieldXCLM (Grid H W)),
      √lamS • (centralDiffX H W ∘L flowFieldYCLM (Grid H W)),
      √lamS • (centralDiffY H W ∘L flowFieldYCLM (Grid H W)),
      √lamAcc • (conv2D3x3 H W K ∘L flowFieldXCLM (Grid H W)),
      √lamAcc • (conv2D3x3 H W K ∘L flowFieldYCLM (Grid H W)),
      √lamDiv • divOp H W]
  { toFun := fun z ↦ WithLp.toLp 2 fun k ↦ comp k z
    map_add' := fun z₁ z₂ ↦ by ext k p; simp
    map_smul' := fun c z ↦ by ext k p; simp
    cont := (PiLp.continuous_toLp 2 (fun _ : Fin 7 ↦ EuclideanSpace ℝ (InteriorGrid H W))).comp
      (continuous_pi fun k ↦ (comp k).continuous) }

private lemma norm_sq_pivRegOp_eq {H W : ℕ} {lamS lamAcc lamDiv : ℝ} (hS : 0 ≤ lamS)
    (hAcc : 0 ≤ lamAcc) (hDiv : 0 ≤ lamDiv) (K : Fin 3 × Fin 3 → ℝ)
    (z : FlowField (Grid H W)) :
    ‖pivRegOp H W lamS lamAcc lamDiv K z‖ ^ 2 = pivReg lamS lamAcc lamDiv K z := by
  have hterm : ∀ (c : ℝ) (hc : 0 ≤ c) (v : EuclideanSpace ℝ (InteriorGrid H W)),
      ‖√c • v‖ ^ 2 = c * ‖v‖ ^ 2 := fun c hc v ↦ by
    rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg c), mul_pow, Real.sq_sqrt hc]
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
    Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_one]
  change ‖√lamS • (centralDiffX H W ∘L flowFieldXCLM (Grid H W)) z‖ ^ 2 +
      (‖√lamS • (centralDiffY H W ∘L flowFieldXCLM (Grid H W)) z‖ ^ 2 +
      (‖√lamS • (centralDiffX H W ∘L flowFieldYCLM (Grid H W)) z‖ ^ 2 +
      (‖√lamS • (centralDiffY H W ∘L flowFieldYCLM (Grid H W)) z‖ ^ 2 +
      (‖√lamAcc • (conv2D3x3 H W K ∘L flowFieldXCLM (Grid H W)) z‖ ^ 2 +
      (‖√lamAcc • (conv2D3x3 H W K ∘L flowFieldYCLM (Grid H W)) z‖ ^ 2 +
      ‖√lamDiv • divOp H W z‖ ^ 2))))) = pivReg lamS lamAcc lamDiv K z
  rw [hterm lamS hS, hterm lamS hS, hterm lamS hS, hterm lamS hS,
    hterm lamAcc hAcc, hterm lamAcc hAcc, hterm lamDiv hDiv,
    pivReg_def, smoothnessReg_def, accelReg_def, divReg_def]
  dsimp only [ContinuousLinearMap.comp_apply]
  ring

private lemma dataTermSum_eq_restrict {N H W : ℕ} {w : Fin N → Fin 2 × Grid H W → ℝ}
    {S : Finset (Fin 2 × Grid H W)} (hw0 : ∀ i ℓ, ℓ ∉ S → w i ℓ = 0)
    (φ : ℝ → ℝ) (uHat : Fin N → FlowField (Grid H W)) (z₁ z₂ : FlowField (Grid H W))
    (hz : ∀ ℓ ∈ S, z₁ ℓ = z₂ ℓ) :
    dataTermSum w φ uHat (consensusOp N (Grid H W) z₁) =
      dataTermSum w φ uHat (consensusOp N (Grid H W) z₂) := by
  rw [dataTermSum_def, dataTermSum_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [dataTerm_def, dataTerm_def]
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  by_cases hℓ : ℓ ∈ S
  · simp only [consensusOp_apply, hz ℓ hℓ]
  · simp only [hw0 i ℓ hℓ, zero_mul]

private lemma exists_isMinOn_reduced_on_support {N H W : ℕ} (hN : 0 < N)
    {w : Fin N → Fin 2 × Grid H W → ℝ} (hw : ∀ i ℓ, 0 ≤ w i ℓ)
    {φ : ℝ → ℝ} (hφ_cont : Continuous φ)
    (hφ_coerc : ∀ M : ℝ, ∃ R : ℝ, ∀ t : ℝ, R ≤ |t| → M ≤ φ t)
    (uHat : Fin N → FlowField (Grid H W))
    {S : Finset (Fin 2 × Grid H W)} (hS_ne : S.Nonempty)
    (hwS : ∀ ℓ ∈ S, ∃ i : Fin N, 0 < w i ℓ)
    {F_red : FlowField (Grid H W) → ℝ} (hF_cont : Continuous F_red)
    (hF_ge : ∀ z, dataTermSum w φ uHat (consensusOp N (Grid H W) z) ≤ F_red z) :
    ∃ zStarS ∈ ({z : FlowField (Grid H W) | ∀ ℓ ∉ S, z ℓ = 0} : Set (FlowField (Grid H W))),
      ∀ z : FlowField (Grid H W), (∀ ℓ ∉ S, z ℓ = 0) → F_red zStarS ≤ F_red z := by
  classical
  obtain ⟨ℓ₁, hℓ₁⟩ := hS_ne
  have : Nonempty (Fin N × (Fin 2 × Grid H W)) := ⟨⟨⟨0, hN⟩, ℓ₁⟩⟩
  obtain ⟨m, hm⟩ := exists_bddBelow_of_continuous_coercive hφ_cont hφ_coerc
  choose i_of hi_of using fun ℓ : {ℓ // ℓ ∈ S} ↦ hwS ℓ.1 ℓ.2
  have hS_attach_ne : S.attach.Nonempty := ⟨⟨ℓ₁, hℓ₁⟩, Finset.mem_attach S ⟨ℓ₁, hℓ₁⟩⟩
  let w_min : ℝ := S.attach.inf' hS_attach_ne (fun ℓ ↦ w (i_of ℓ) ℓ.1)
  have hw_min_pos : 0 < w_min :=
    (Finset.lt_inf'_iff hS_attach_ne).mpr fun ℓ _ ↦ hi_of ℓ
  let C_tot : ℝ := (N : ℝ) * (Fintype.card (Fin 2 × Grid H W) : ℝ)
  have hF_split : ∀ z : FlowField (Grid H W),
      (∑ i : Fin N, ∑ ℓ : Fin 2 × Grid H W, (φ (w i ℓ * (z ℓ - uHat i ℓ)) - m)) +
        C_tot * m ≤ F_red z := fun z ↦ by
    have hdata : dataTermSum w φ uHat (consensusOp N (Grid H W) z) =
        (∑ i : Fin N, ∑ ℓ : Fin 2 × Grid H W, (φ (w i ℓ * (z ℓ - uHat i ℓ)) - m)) +
          C_tot * m := by
      rw [dataTermSum_def]
      simp only [consensusOp_apply, dataTerm_def, C_tot]
      have hconst : (N : ℝ) * (Fintype.card (Fin 2 × Grid H W) : ℝ) * m =
          ∑ _i : Fin N, ∑ _ℓ : Fin 2 × Grid H W, m := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring
      rw [hconst, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun ℓ _ ↦ by ring
    linarith [hF_ge z]
  let M : ℝ := F_red 0 - C_tot * m + 1 + m
  obtain ⟨R, hR⟩ := hφ_coerc M
  let U_bd : ℝ := Finset.univ.sup' Finset.univ_nonempty
    (fun p : Fin N × (Fin 2 × Grid H W) ↦ |uHat p.1 p.2|)
  let K_dim : ℝ := (S.card : ℝ)
  have hK_dim_pos : 0 < K_dim := Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨ℓ₁, hℓ₁⟩)
  let B : ℝ := ((max R 0) / w_min + U_bd) * √K_dim
  have hU_nonneg : 0 ≤ U_bd := (abs_nonneg _).trans (Finset.le_sup'
    (fun p : Fin N × (Fin 2 × Grid H W) ↦ |uHat p.1 p.2|) (Finset.mem_univ (⟨0, hN⟩, ℓ₁)))
  have hB_nonneg : 0 ≤ B :=
    mul_nonneg (add_nonneg (div_nonneg (le_max_right R 0) hw_min_pos.le) hU_nonneg)
      (Real.sqrt_nonneg _)
  let U_set : Set (FlowField (Grid H W)) := {z | ∀ ℓ ∉ S, z ℓ = 0}
  have hU_closed : IsClosed U_set := by
    have heq : U_set = ⋂ ℓ ∈ {ℓ : Fin 2 × Grid H W | ℓ ∉ S},
        (fun z : FlowField (Grid H W) ↦ z ℓ) ⁻¹' {0} := by
      ext z; simp [U_set]
    rw [heq]
    refine isClosed_biInter fun ℓ _ ↦ isClosed_singleton.preimage ?_
    exact (continuous_apply ℓ).comp (PiLp.continuous_ofLp 2 (fun _ : Fin 2 × Grid H W ↦ ℝ))
  have hK_compact : IsCompact (U_set ∩ Metric.closedBall (0 : FlowField (Grid H W)) B) :=
    (isCompact_closedBall (0 : FlowField (Grid H W)) B).inter_left hU_closed
  have h0_mem : (0 : FlowField (Grid H W)) ∈
      U_set ∩ Metric.closedBall (0 : FlowField (Grid H W)) B :=
    ⟨fun _ _ ↦ rfl, Metric.mem_closedBall_self hB_nonneg⟩
  obtain ⟨zStarS, hzStarS_mem, hzStarS_min⟩ :=
    hK_compact.exists_isMinOn ⟨0, h0_mem⟩ hF_cont.continuousOn
  refine ⟨zStarS, hzStarS_mem.1, fun z hzU ↦ ?_⟩
  by_cases hzB : z ∈ Metric.closedBall (0 : FlowField (Grid H W)) B
  · exact hzStarS_min ⟨hzU, hzB⟩
  · have hz_norm : B < ‖z‖ := by simpa [Metric.mem_closedBall, dist_zero_right] using hzB
    have hcoord_ex : ∃ ℓ ∈ S, (max R 0) / w_min + U_bd < |z ℓ| := by
      by_contra hnot; push Not at hnot
      have hsq_sum : ‖z‖ ^ 2 ≤ K_dim * ((max R 0) / w_min + U_bd) ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2]
        have hsumS : ∑ ℓ : Fin 2 × Grid H W, ‖z ℓ‖ ^ 2 = ∑ ℓ ∈ S, ‖z ℓ‖ ^ 2 := by
          rw [← Finset.sum_subset (Finset.subset_univ S)]
          intro ℓ _ hℓ; simp [hzU ℓ hℓ]
        rw [hsumS]
        calc ∑ ℓ ∈ S, ‖z ℓ‖ ^ 2 ≤ ∑ _ℓ ∈ S, ((max R 0) / w_min + U_bd) ^ 2 :=
              Finset.sum_le_sum fun ℓ hℓ ↦ by
                rw [Real.norm_eq_abs,
                  sq_le_sq₀ (abs_nonneg _)
                    (add_nonneg (div_nonneg (le_max_right R 0) hw_min_pos.le) hU_nonneg)]
                exact hnot ℓ hℓ
          _ = K_dim * ((max R 0) / w_min + U_bd) ^ 2 := by
              rw [Finset.sum_const, nsmul_eq_mul]
      have hB_sq : B ^ 2 = K_dim * ((max R 0) / w_min + U_bd) ^ 2 := by
        dsimp only [B]; rw [mul_pow, Real.sq_sqrt hK_dim_pos.le]; ring
      have hlt_sq : B ^ 2 < ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
      linarith
    obtain ⟨ℓ₀, hℓ₀S, hℓ₀⟩ := hcoord_ex
    let ℓ₀_sub : {ℓ // ℓ ∈ S} := ⟨ℓ₀, hℓ₀S⟩
    let i₀ : Fin N := i_of ℓ₀_sub
    have hu_le : |uHat i₀ ℓ₀| ≤ U_bd := Finset.le_sup'
      (fun p : Fin N × (Fin 2 × Grid H W) ↦ |uHat p.1 p.2|) (Finset.mem_univ (i₀, ℓ₀))
    have hdiff_ge : (max R 0) / w_min ≤ |z ℓ₀ - uHat i₀ ℓ₀| := by
      have hadd := abs_add_le (z ℓ₀ - uHat i₀ ℓ₀) (uHat i₀ ℓ₀)
      rw [sub_add_cancel] at hadd; linarith
    have harg_ge : R ≤ |w i₀ ℓ₀ * (z ℓ₀ - uHat i₀ ℓ₀)| := by
      have hw_le : w_min ≤ w i₀ ℓ₀ :=
        Finset.inf'_le (fun ℓ : {ℓ // ℓ ∈ S} ↦ w (i_of ℓ) ℓ.1) (Finset.mem_attach S ℓ₀_sub)
      have hmul : w_min * ((max R 0) / w_min) ≤ w i₀ ℓ₀ * |z ℓ₀ - uHat i₀ ℓ₀| :=
        mul_le_mul hw_le hdiff_ge (div_nonneg (le_max_right R 0) hw_min_pos.le) (hw i₀ ℓ₀)
      rw [mul_div_cancel₀ _ hw_min_pos.ne'] at hmul
      rw [abs_mul, abs_of_nonneg (hw i₀ ℓ₀)]
      exact (le_max_left R 0).trans hmul
    have hφ_ge : M ≤ φ (w i₀ ℓ₀ * (z ℓ₀ - uHat i₀ ℓ₀)) := hR _ harg_ge
    have hterm_ge : F_red 0 - C_tot * m + 1 ≤ φ (w i₀ ℓ₀ * (z ℓ₀ - uHat i₀ ℓ₀)) - m := by
      dsimp only [M] at hφ_ge; linarith
    have hinner_le : φ (w i₀ ℓ₀ * (z ℓ₀ - uHat i₀ ℓ₀)) - m ≤
        ∑ ℓ : Fin 2 × Grid H W, (φ (w i₀ ℓ * (z ℓ - uHat i₀ ℓ)) - m) :=
      Finset.single_le_sum (f := fun ℓ ↦ φ (w i₀ ℓ * (z ℓ - uHat i₀ ℓ)) - m)
        (fun ℓ _ ↦ sub_nonneg.mpr (hm _)) (Finset.mem_univ ℓ₀)
    have houter_le : ∑ ℓ : Fin 2 × Grid H W, (φ (w i₀ ℓ * (z ℓ - uHat i₀ ℓ)) - m) ≤
        ∑ i : Fin N, ∑ ℓ : Fin 2 × Grid H W, (φ (w i ℓ * (z ℓ - uHat i ℓ)) - m) :=
      Finset.single_le_sum
        (f := fun i ↦ ∑ ℓ : Fin 2 × Grid H W, (φ (w i ℓ * (z ℓ - uHat i ℓ)) - m))
        (fun i _ ↦ Finset.sum_nonneg fun ℓ _ ↦ sub_nonneg.mpr (hm _)) (Finset.mem_univ i₀)
    have hstar_le : F_red zStarS ≤ F_red 0 := hzStarS_min h0_mem
    have hFz_gt : F_red 0 + 1 ≤ F_red z := by linarith [hF_split z, hinner_le.trans houter_le]
    exact hstar_le.trans (by linarith)

/-- Global primal attainment for `pivRefinementObj` under nonnegative weights `hw`, continuity and
radial coercivity of `φ`, and nonnegative regularization parameters `hS`, `hAcc`, `hDiv`, without
requiring every coordinate to have positive weight. -/
theorem exists_isMinOn_pivRefinementObj_of_coercive {N H W : ℕ} (hN : 0 < N)
    {w : Fin N → Fin 2 × Grid H W → ℝ} (hw : ∀ i ℓ, 0 ≤ w i ℓ)
    {φ : ℝ → ℝ} (hφ_cont : Continuous φ)
    (hφ_coerc : ∀ M : ℝ, ∃ R : ℝ, ∀ t : ℝ, R ≤ |t| → M ≤ φ t)
    (uHat : Fin N → FlowField (Grid H W)) {lamS lamAcc lamDiv : ℝ} (hS : 0 ≤ lamS)
    (hAcc : 0 ≤ lamAcc) (hDiv : 0 ≤ lamDiv) (K : Fin 3 × Fin 3 → ℝ) :
    ∃ zStar : FlowField (Grid H W),
      IsMinOn (pivRefinementObj w φ uHat lamS lamAcc lamDiv K) Set.univ zStar := by
  classical
  let S : Finset (Fin 2 × Grid H W) := Finset.univ.filter (fun ℓ ↦ ∃ i : Fin N, 0 < w i ℓ)
  have hw0 : ∀ i ℓ, ℓ ∉ S → w i ℓ = 0 := fun i ℓ hℓ ↦
    le_antisymm (not_lt.mp fun hpos ↦ hℓ (Finset.mem_filter.mpr ⟨Finset.mem_univ ℓ, i, hpos⟩))
      (hw i ℓ)
  by_cases hS_empty : S = ∅
  · refine ⟨0, fun z _ ↦ ?_⟩
    have hnotS : ∀ ℓ : Fin 2 × Grid H W, ℓ ∉ S := fun ℓ hℓ ↦ by rw [hS_empty] at hℓ; simp at hℓ
    have hdata_const :
        dataTermSum w φ uHat (consensusOp N (Grid H W) 0) =
          dataTermSum w φ uHat (consensusOp N (Grid H W) z) :=
      dataTermSum_eq_restrict hw0 φ uHat 0 z fun ℓ hℓ ↦ absurd hℓ (hnotS ℓ)
    have hreg0 : pivReg lamS lamAcc lamDiv K (0 : FlowField (Grid H W)) = 0 := by
      rw [pivReg_def, smoothnessReg_def, accelReg_def, divReg_def]
      simp only [map_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        add_zero, mul_zero]
    change pivRefinementObj w φ uHat lamS lamAcc lamDiv K 0 ≤
      pivRefinementObj w φ uHat lamS lamAcc lamDiv K z
    rw [pivRefinementObj_def, pivRefinementObj_def, hdata_const, hreg0, add_zero]
    exact le_add_of_nonneg_right (pivReg_nonneg hS hAcc hDiv K z)
  · have hS_ne : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr hS_empty
    have hwS : ∀ ℓ ∈ S, ∃ i : Fin N, 0 < w i ℓ := fun ℓ hℓ ↦ (Finset.mem_filter.mp hℓ).2
    let T := pivRegOp H W lamS lamAcc lamDiv K
    let V : Submodule ℝ (FlowField (Grid H W)) :=
      { carrier := {z | ∀ ℓ ∈ S, z ℓ = 0}
        zero_mem' := fun _ _ ↦ rfl
        add_mem' := fun hz₁ hz₂ ℓ hℓ ↦ by simp [hz₁ ℓ hℓ, hz₂ ℓ hℓ]
        smul_mem' := fun c z hz ℓ hℓ ↦ by simp [hz ℓ hℓ] }
    let W_sub : Submodule ℝ (PiLp 2 (fun _ : Fin 7 ↦ EuclideanSpace ℝ (InteriorGrid H W))) :=
      Submodule.map T.toLinearMap V
    let P := W_sub.starProjection
    let F_red : FlowField (Grid H W) → ℝ := fun z ↦
      dataTermSum w φ uHat (consensusOp N (Grid H W) z) + ‖T z - P (T z)‖ ^ 2
    have hF_red_cont : Continuous F_red :=
      ((continuous_dataTermSum w hφ_cont uHat).comp (consensusOp N (Grid H W)).continuous).add
        ((T.continuous.sub (P.continuous.comp T.continuous)).norm.pow 2)
    have hF_red_ge : ∀ z, dataTermSum w φ uHat (consensusOp N (Grid H W) z) ≤ F_red z :=
      fun z ↦ le_add_of_nonneg_right (sq_nonneg _)
    obtain ⟨zStarS, hzStarS_U, hzStarS_min⟩ :=
      exists_isMinOn_reduced_on_support hN hw hφ_cont hφ_coerc uHat hS_ne hwS
        hF_red_cont hF_red_ge
    have hP_mem : P (T zStarS) ∈ W_sub := Submodule.starProjection_apply_mem W_sub (T zStarS)
    obtain ⟨zStarSc, hzStarSc_V, hzStarSc_eq⟩ := Submodule.mem_map.mp hP_mem
    change T zStarSc = P (T zStarS) at hzStarSc_eq
    let zStar : FlowField (Grid H W) := zStarS - zStarSc
    refine ⟨zStar, fun z _ ↦ ?_⟩
    change pivRefinementObj w φ uHat lamS lamAcc lamDiv K zStar ≤
      pivRefinementObj w φ uHat lamS lamAcc lamDiv K z
    have hdata_star : dataTermSum w φ uHat (consensusOp N (Grid H W) zStar) =
        dataTermSum w φ uHat (consensusOp N (Grid H W) zStarS) :=
      dataTermSum_eq_restrict hw0 φ uHat zStar zStarS fun ℓ hℓ ↦ by
        simp [zStar, hzStarSc_V ℓ hℓ]
    have hreg_star : pivReg lamS lamAcc lamDiv K zStar = ‖T zStarS - P (T zStarS)‖ ^ 2 := by
      rw [← norm_sq_pivRegOp_eq hS hAcc hDiv K zStar]
      change ‖T (zStarS - zStarSc)‖ ^ 2 = ‖T zStarS - P (T zStarS)‖ ^ 2
      rw [map_sub, hzStarSc_eq]
    have hF_star : pivRefinementObj w φ uHat lamS lamAcc lamDiv K zStar = F_red zStarS := by
      rw [pivRefinementObj_def, hdata_star, hreg_star]
    let zS : FlowField (Grid H W) := WithLp.toLp 2 fun ℓ ↦ if ℓ ∈ S then z ℓ else 0
    let zSc : FlowField (Grid H W) := z - zS
    have hzS_U : ∀ ℓ ∉ S, zS ℓ = 0 := fun ℓ hℓ ↦ by simp [zS, hℓ]
    have hzSc_V : zSc ∈ V := fun ℓ hℓ ↦ by simp [zSc, zS, hℓ]
    have hdata_z : dataTermSum w φ uHat (consensusOp N (Grid H W) z) =
        dataTermSum w φ uHat (consensusOp N (Grid H W) zS) :=
      dataTermSum_eq_restrict hw0 φ uHat z zS fun ℓ hℓ ↦ by simp [zS, hℓ]
    have hreg_z : ‖T zS - P (T zS)‖ ^ 2 ≤ pivReg lamS lamAcc lamDiv K z := by
      rw [← norm_sq_pivRegOp_eq hS hAcc hDiv K z]
      have hz_split : z = zS + zSc := (add_sub_cancel zS z).symm
      have hTz : T z = (T zS - P (T zS)) + (P (T zS) + T zSc) := by
        rw [hz_split, map_add]; abel
      have hmemW : P (T zS) + T zSc ∈ W_sub :=
        W_sub.add_mem (Submodule.starProjection_apply_mem W_sub (T zS))
          (Submodule.mem_map_of_mem hzSc_V)
      have hortho : ⟪T zS - P (T zS), P (T zS) + T zSc⟫_ℝ = 0 :=
        W_sub.starProjection_inner_eq_zero (T zS) (P (T zS) + T zSc) hmemW
      change ‖T zS - P (T zS)‖ ^ 2 ≤ ‖T z‖ ^ 2
      rw [hTz, norm_add_sq_real, hortho]
      nlinarith [sq_nonneg ‖P (T zS) + T zSc‖]
    have hFz : F_red zS ≤ pivRefinementObj w φ uHat lamS lamAcc lamDiv K z := by
      rw [pivRefinementObj_def, hdata_z]
      exact add_le_add le_rfl hreg_z
    exact hF_star ▸ (hzStarS_min zS hzS_U).trans hFz

/-- Radial coercivity of the absolute value `|·|`. -/
theorem radialCoercive_abs : ∀ M : ℝ, ∃ R : ℝ, ∀ t : ℝ, R ≤ |t| → M ≤ |t| :=
  fun M ↦ ⟨M, fun _ ht ↦ ht⟩

/-- Radial coercivity of the squared loss `sqLoss`. -/
theorem radialCoercive_sqLoss : ∀ M : ℝ, ∃ R : ℝ, ∀ t : ℝ, R ≤ |t| → M ≤ sqLoss t := fun M ↦
  ⟨max 1 M, fun t ht ↦ by
    have h1 : 1 ≤ |t| := (le_max_left 1 M).trans ht
    have hM : M ≤ |t| := (le_max_right 1 M).trans ht
    rw [sqLoss_def, ← sq_abs]; nlinarith⟩

/-- Radial coercivity of the Huber loss `Optimization.huber δ` for `0 < δ`. -/
theorem radialCoercive_huber {δ : ℝ} (hδ : 0 < δ) :
    ∀ M : ℝ, ∃ R : ℝ, ∀ t : ℝ, R ≤ |t| → M ≤ Optimization.huber δ t := fun M ↦
  ⟨max (δ + 1) (M / δ + δ / 2), fun t ht ↦ by
    have hlt : δ < |t| := lt_of_lt_of_le (by linarith) ((le_max_left _ _).trans ht)
    have hlin : M / δ + δ / 2 ≤ |t| := (le_max_right _ _).trans ht
    rw [Optimization.huber_of_lt_abs hlt]
    have hmul : δ * (M / δ + δ / 2) ≤ δ * |t| := mul_le_mul_of_nonneg_left hlin hδ.le
    rw [mul_add, mul_div_cancel₀ _ hδ.ne'] at hmul; linarith⟩

private lemma exists_sum_eq_of_mem_subdiff_sum {N : ℕ} {f : Fin N → ℝ → ℝ}
    (hf : ∀ i, ConvexOn ℝ Set.univ (f i)) {t₀ m : ℝ}
    (hm : ∀ s : ℝ, (∑ i : Fin N, f i t₀) + m * (s - t₀) ≤ ∑ i : Fin N, f i s) :
    ∃ c : Fin N → ℝ, (∑ i : Fin N, c i = m) ∧
      ∀ (i : Fin N) (s : ℝ), f i t₀ + c i * (s - t₀) ≤ f i s := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · have hm0 : m = 0 := by
      have h1 := hm (t₀ + 1); have h2 := hm (t₀ - 1)
      simp only [Finset.univ_eq_empty, Finset.sum_empty, zero_add] at h1 h2; linarith
    exact ⟨Fin.elim0, by simp [hm0], fun i _ ↦ Fin.elim0 i⟩
  · have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
    let leftS : Fin N → Set ℝ :=
      fun i ↦ {r : ℝ | ∃ x : ℝ, x < t₀ ∧ r = (f i x - f i t₀) / (x - t₀)}
    let rightS : Fin N → Set ℝ :=
      fun i ↦ {r : ℝ | ∃ y : ℝ, t₀ < y ∧ r = (f i y - f i t₀) / (y - t₀)}
    have hL_ne : ∀ i, (leftS i).Nonempty := fun i ↦
      ⟨(f i (t₀ - 1) - f i t₀) / ((t₀ - 1) - t₀), t₀ - 1, by linarith, rfl⟩
    have hR_ne : ∀ i, (rightS i).Nonempty := fun i ↦
      ⟨(f i (t₀ + 1) - f i t₀) / ((t₀ + 1) - t₀), t₀ + 1, by linarith, rfl⟩
    have hLR_le : ∀ i r₁ r₂, r₁ ∈ leftS i → r₂ ∈ rightS i → r₁ ≤ r₂ := by
      rintro i r₁ r₂ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
      exact (hf i).secant_mono (Set.mem_univ t₀) (Set.mem_univ x) (Set.mem_univ y)
        hx.ne hy.ne' (hx.le.trans hy.le)
    have hL_bdd : ∀ i, BddAbove (leftS i) := fun i ↦
      let ⟨r₂, hr₂⟩ := hR_ne i; ⟨r₂, fun r₁ hr₁ ↦ hLR_le i r₁ r₂ hr₁ hr₂⟩
    have hR_bdd : ∀ i, BddBelow (rightS i) := fun i ↦
      let ⟨r₁, hr₁⟩ := hL_ne i; ⟨r₁, fun r₂ hr₂ ↦ hLR_le i r₁ r₂ hr₁ hr₂⟩
    let L : Fin N → ℝ := fun i ↦ sSup (leftS i); let R : Fin N → ℝ := fun i ↦ sInf (rightS i)
    have hL_le_R : ∀ i, L i ≤ R i := fun i ↦
      csSup_le (hL_ne i) fun r₁ hr₁ ↦ le_csInf (hR_ne i) fun r₂ hr₂ ↦ hLR_le i r₁ r₂ hr₁ hr₂
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    have hsum_L_le : ∑ i : Fin N, L i ≤ m := by
      by_contra hlt; push Not at hlt
      let δ : ℝ := (∑ i : Fin N, L i - m) / (N : ℝ)
      have hδ_pos : 0 < δ := div_pos (sub_pos.mpr hlt) hN_pos
      have hxi : ∀ i : Fin N, ∃ x : ℝ, x < t₀ ∧ L i - δ < (f i x - f i t₀) / (x - t₀) := by
        intro i; obtain ⟨_, ⟨x, hx, rfl⟩, hr⟩ :=
          exists_lt_of_lt_csSup (hL_ne i) (by linarith : L i - δ < L i); exact ⟨x, hx, hr⟩
      choose x hx_lt hx_slope using hxi
      let xMax : ℝ := Finset.univ.sup' Finset.univ_nonempty x
      have hxMax_lt : xMax < t₀ := (Finset.sup'_lt_iff Finset.univ_nonempty).mpr fun i _ ↦ hx_lt i
      have hxMax_slope : ∀ i : Fin N, L i - δ < (f i xMax - f i t₀) / (xMax - t₀) := fun i ↦
        lt_of_lt_of_le (hx_slope i) <| (hf i).secant_mono (Set.mem_univ t₀) (Set.mem_univ (x i))
          (Set.mem_univ xMax) (hx_lt i).ne hxMax_lt.ne (Finset.le_sup' x (Finset.mem_univ i))
      have hsum_strict := Finset.sum_lt_sum (fun i _ ↦ (hxMax_slope i).le)
        ⟨⟨0, hN⟩, Finset.mem_univ _, hxMax_slope _⟩
      have hlhs_eq : ∑ i : Fin N, (L i - δ) = m := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]; dsimp only [δ]; field_simp [hN_pos.ne']; ring
      have hrhs_le : ∑ i : Fin N, (f i xMax - f i t₀) / (xMax - t₀) ≤ m := by
        have hmx := hm xMax; rw [← Finset.sum_div, Finset.sum_sub_distrib]
        exact (div_le_iff_of_neg (sub_neg.mpr hxMax_lt)).mpr (by linarith)
      linarith
    have hm_le_sum_R : m ≤ ∑ i : Fin N, R i := by
      by_contra hlt; push Not at hlt
      let δ : ℝ := (m - ∑ i : Fin N, R i) / (N : ℝ)
      have hδ_pos : 0 < δ := div_pos (sub_pos.mpr hlt) hN_pos
      have hyi : ∀ i : Fin N, ∃ y : ℝ, t₀ < y ∧ (f i y - f i t₀) / (y - t₀) < R i + δ := by
        intro i; obtain ⟨_, ⟨y, hy, rfl⟩, hr⟩ :=
          exists_lt_of_csInf_lt (hR_ne i) (by linarith : R i < R i + δ); exact ⟨y, hy, hr⟩
      choose y hy_gt hy_slope using hyi
      let yMin : ℝ := Finset.univ.inf' Finset.univ_nonempty y
      have hyMin_gt : t₀ < yMin := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ hy_gt i
      have hyMin_slope : ∀ i : Fin N, (f i yMin - f i t₀) / (yMin - t₀) < R i + δ := fun i ↦
        lt_of_le_of_lt ((hf i).secant_mono (Set.mem_univ t₀) (Set.mem_univ yMin)
          (Set.mem_univ (y i)) hyMin_gt.ne' (hy_gt i).ne' (Finset.inf'_le y (Finset.mem_univ i)))
          (hy_slope i)
      have hsum_strict := Finset.sum_lt_sum (fun i _ ↦ (hyMin_slope i).le)
        ⟨⟨0, hN⟩, Finset.mem_univ _, hyMin_slope _⟩
      have hrhs_eq : ∑ i : Fin N, (R i + δ) = m := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]; dsimp only [δ]; field_simp [hN_pos.ne']; ring
      have hlhs_ge : m ≤ ∑ i : Fin N, (f i yMin - f i t₀) / (yMin - t₀) := by
        have hmy := hm yMin; rw [← Finset.sum_div, Finset.sum_sub_distrib]
        exact (le_div_iff₀ (sub_pos.mpr hyMin_gt)).mpr (by linarith)
      linarith
    have hsub : ∀ (c : Fin N → ℝ), (∀ i, L i ≤ c i ∧ c i ≤ R i) →
        ∀ (i : Fin N) (s : ℝ), f i t₀ + c i * (s - t₀) ≤ f i s := fun c hc i s ↦ by
      rcases lt_trichotomy s t₀ with hs | rfl | hs
      · have hle := (le_csSup (hL_bdd i) ⟨s, hs, rfl⟩).trans (hc i).1
        have hmul := mul_le_mul_of_nonpos_right hle (sub_neg.mpr hs).le
        rw [div_mul_cancel₀ _ (sub_neg.mpr hs).ne] at hmul; linarith
      · simp
      · have hle := (hc i).2.trans (csInf_le (hR_bdd i) ⟨s, hs, rfl⟩)
        have hmul := mul_le_mul_of_nonneg_right hle (sub_pos.mpr hs).le
        rw [div_mul_cancel₀ _ (sub_pos.mpr hs).ne'] at hmul; linarith
    by_cases heq : ∑ i : Fin N, L i = ∑ i : Fin N, R i
    · exact ⟨L, le_antisymm hsum_L_le (hm_le_sum_R.trans heq.symm.le),
        hsub L fun i ↦ ⟨le_rfl, hL_le_R i⟩⟩
    · have hsum_lt : ∑ i : Fin N, L i < ∑ i : Fin N, R i :=
        lt_of_le_of_ne (Finset.sum_le_sum fun i _ ↦ hL_le_R i) heq
      let θ : ℝ := (m - ∑ i : Fin N, L i) / (∑ i : Fin N, R i - ∑ i : Fin N, L i)
      have hθ0 : 0 ≤ θ := div_nonneg (sub_nonneg.mpr hsum_L_le) (sub_pos.mpr hsum_lt).le
      have hθ1 : θ ≤ 1 := (div_le_one (sub_pos.mpr hsum_lt)).mpr (by linarith)
      let c : Fin N → ℝ := fun i ↦ (1 - θ) * L i + θ * R i
      refine ⟨c, ?_, hsub c fun i ↦ ⟨by nlinarith [hL_le_R i], by nlinarith [hL_le_R i]⟩⟩
      have hden : ∑ i : Fin N, R i - ∑ i : Fin N, L i ≠ 0 := (sub_pos.mpr hsum_lt).ne'
      calc ∑ i : Fin N, c i = (1 - θ) * ∑ i : Fin N, L i + θ * ∑ i : Fin N, R i := by
            simp only [c, Finset.sum_add_distrib, ← Finset.mul_sum]
        _ = m := by dsimp only [θ]; field_simp [hden]; ring

private lemma neg_deriv_mem_subdiff_of_convex_add_hasDerivAt {f₁ f₂ : ℝ → ℝ} {t₀ d : ℝ}
    (hf₁ : ConvexOn ℝ Set.univ f₁) (hf₂ : HasDerivAt f₂ d t₀)
    (hmin : ∀ t : ℝ, f₁ t₀ + f₂ t₀ ≤ f₁ t + f₂ t) :
    ∀ s : ℝ, f₁ t₀ + (-d) * (s - t₀) ≤ f₁ s := by
  intro s
  let k : ℝ → ℝ := fun ε ↦ f₂ (t₀ + ε * (s - t₀))
  have hk_deriv : HasDerivAt k (d * (s - t₀)) (0 : ℝ) := by
    have hlin : HasDerivAt (fun ε : ℝ ↦ t₀ + ε * (s - t₀)) (1 * (s - t₀)) (0 : ℝ) :=
      ((hasDerivAt_id (0 : ℝ)).mul_const (s - t₀)).const_add t₀
    have hf₂' : HasDerivAt f₂ d (t₀ + (0 : ℝ) * (s - t₀)) := by
      simpa only [zero_mul, add_zero] using hf₂
    simpa only [k, Function.comp_def, one_mul] using hf₂'.comp (0 : ℝ) hlin
  have htend : Filter.Tendsto (fun ε : ℝ ↦ ε⁻¹ * (f₂ (t₀ + ε * (s - t₀)) - f₂ t₀))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (d * (s - t₀))) := by
    have hmono : nhdsWithin (0 : ℝ) (Set.Ioi 0) ≤ nhdsWithin (0 : ℝ) {0}ᶜ :=
      nhdsWithin_mono 0 fun _ hx ↦ ne_of_gt hx
    simpa only [k, zero_add, zero_mul, add_zero, smul_eq_mul] using
      hk_deriv.tendsto_slope_zero.mono_left hmono
  have hev : ∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0),
      f₁ t₀ - f₁ s ≤ ε⁻¹ * (f₂ (t₀ + ε * (s - t₀)) - f₂ t₀) := by
    refine Filter.eventually_of_mem
      (inter_mem_nhdsWithin (Set.Ioi 0) (Iio_mem_nhds one_pos)) fun ε hε ↦ ?_
    have hε_pos : 0 < ε := hε.1; have hε_lt : ε < 1 := hε.2
    have hconv := hf₁.2 (Set.mem_univ t₀) (Set.mem_univ s) (show 0 ≤ 1 - ε by linarith)
      hε_pos.le (show (1 - ε) + ε = 1 by ring)
    simp only [smul_eq_mul] at hconv
    rw [show (1 - ε) * t₀ + ε * s = t₀ + ε * (s - t₀) by ring] at hconv
    have hopt := hmin (t₀ + ε * (s - t₀))
    have hmul : ε * (f₁ t₀ - f₁ s) ≤ f₂ (t₀ + ε * (s - t₀)) - f₂ t₀ := by linarith
    calc f₁ t₀ - f₁ s = ε⁻¹ * (ε * (f₁ t₀ - f₁ s)) := by field_simp [hε_pos.ne']
      _ ≤ ε⁻¹ * (f₂ (t₀ + ε * (s - t₀)) - f₂ t₀) :=
          mul_le_mul_of_nonneg_left hmul (inv_nonneg.mpr hε_pos.le)
  linarith [ge_of_tendsto htend hev]

/-- **Saddle-point existence from global primal optimality**: for any global minimizer `zStar` of
`pivRefinementObj w φ uHat lamS lamAcc lamDiv K` under globally convex `φ : ℝ → ℝ` and
`λ_s, λ_acc, λ_div ≥ 0`, there exists a dual `lamStar` forming an `ADMM.IsAdmmSaddlePoint` at
`(consensusOp N (Grid H W) zStar, zStar, lamStar)`. -/
theorem exists_isAdmmSaddlePoint_of_isMinOn_pivRefinementObj {N H W : ℕ}
    (w : Fin N → Fin 2 × Grid H W → ℝ)
    {φ : ℝ → ℝ} (hφ : ConvexOn ℝ Set.univ φ) (uHat : Fin N → FlowField (Grid H W))
    {lamS lamAcc lamDiv : ℝ} (hS : 0 ≤ lamS) (hAcc : 0 ≤ lamAcc) (hDiv : 0 ≤ lamDiv)
    (K : Fin 3 × Fin 3 → ℝ) {zStar : FlowField (Grid H W)}
    (hzStar : IsMinOn (pivRefinementObj w φ uHat lamS lamAcc lamDiv K) Set.univ zStar) :
    ∃ lamStar : PiLp 2 (fun _ : Fin N ↦ FlowField (Grid H W)),
      ADMM.IsAdmmSaddlePoint (fun x ↦ (dataTermSum w φ uHat x : EReal))
        (fun z ↦ (pivReg lamS lamAcc lamDiv K z : EReal)) (ContinuousLinearMap.id ℝ _)
        (negConsensusMap N (Grid H W)) 0 (consensusOp N (Grid H W) zStar) zStar lamStar := by
  classical
  let gStar : FlowField (Grid H W) := pivRegGrad lamS lamAcc lamDiv K zStar
  have hcoord_subdiff : ∀ ℓ : Fin 2 × Grid H W, ∃ c : Fin N → ℝ, (∑ i : Fin N, c i = -gStar ℓ) ∧
      ∀ (i : Fin N) (t : ℝ),
        φ (w i ℓ * (zStar ℓ - uHat i ℓ)) + c i * (t - zStar ℓ) ≤ φ (w i ℓ * (t - uHat i ℓ)) := by
    intro ℓ
    let eℓ : FlowField (Grid H W) := WithLp.toLp 2 fun ℓ' ↦ if ℓ' = ℓ then (1 : ℝ) else 0
    let pert : ℝ → FlowField (Grid H W) := fun t ↦ zStar + (t - zStar ℓ) • eℓ
    have hpert_at : pert (zStar ℓ) = zStar := by simp [pert]
    have hpert_coord : ∀ (t : ℝ) (ℓ' : Fin 2 × Grid H W),
        pert t ℓ' = if ℓ' = ℓ then t else zStar ℓ' := fun t ℓ' ↦ by
      simp only [pert, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, eℓ]
      split_ifs with h <;> [subst h; skip] <;> ring
    have hpert_deriv : HasDerivAt pert eℓ (zStar ℓ) := by
      have hd : HasDerivAt (fun t : ℝ ↦ zStar + (t - zStar ℓ) • eℓ) ((1 : ℝ) • eℓ) (zStar ℓ) :=
        (((hasDerivAt_id (zStar ℓ)).sub_const (zStar ℓ)).smul_const eℓ).const_add zStar
      simpa only [one_smul] using hd
    have hg_deriv : HasDerivAt (fun t : ℝ ↦ pivReg lamS lamAcc lamDiv K (pert t))
        (gStar ℓ) (zStar ℓ) := by
      have hf := (hasLipschitzGrad_pivReg H W hS hAcc hDiv K).hasFDerivAt zStar
      have hf' : HasFDerivAt (pivReg lamS lamAcc lamDiv K) (innerSL ℝ gStar) (pert (zStar ℓ)) :=
        by rw [hpert_at]; exact hf
      have hval : (innerSL ℝ gStar) eℓ = gStar ℓ := by
        rw [innerSL_apply_apply, PiLp.inner_apply]; simp only [RCLike.inner_apply, conj_trivial, eℓ]
        rw [Finset.sum_eq_single ℓ] <;> simp_all
      simpa only [Function.comp_def, gStar, hval] using hf'.comp_hasDerivAt (zStar ℓ) hpert_deriv
    let fCoord : Fin N → ℝ → ℝ := fun i t ↦ φ (w i ℓ * (t - uHat i ℓ))
    have hfCoord_conv : ∀ i : Fin N, ConvexOn ℝ Set.univ (fCoord i) := fun i ↦
      ⟨convex_univ, fun t₁ _ t₂ _ a b ha hb hab ↦ by
        simp only [fCoord, smul_eq_mul]
        have harg : w i ℓ * (a * t₁ + b * t₂ - uHat i ℓ) =
            a * (w i ℓ * (t₁ - uHat i ℓ)) + b * (w i ℓ * (t₂ - uHat i ℓ)) := by
          calc w i ℓ * (a * t₁ + b * t₂ - uHat i ℓ)
              = w i ℓ * (a * t₁ + b * t₂ - (a + b) * uHat i ℓ) := by rw [hab, one_mul]
            _ = a * (w i ℓ * (t₁ - uHat i ℓ)) + b * (w i ℓ * (t₂ - uHat i ℓ)) := by ring
        have hφ_ineq := hφ.2 (Set.mem_univ (w i ℓ * (t₁ - uHat i ℓ)))
          (Set.mem_univ (w i ℓ * (t₂ - uHat i ℓ))) ha hb hab
        simp only [smul_eq_mul] at hφ_ineq
        rw [harg]
        exact hφ_ineq⟩
    have hsum_conv : ConvexOn ℝ Set.univ (fun t : ℝ ↦ ∑ i : Fin N, fCoord i t) :=
      ⟨convex_univ, fun t₁ _ t₂ _ a b ha hb hab ↦ by
        simp only [smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_le_sum fun i _ ↦ by
          simpa only [smul_eq_mul] using
            (hfCoord_conv i).2 (Set.mem_univ t₁) (Set.mem_univ t₂) ha hb hab⟩
    have hmin_slice : ∀ t : ℝ,
        (∑ i : Fin N, fCoord i (zStar ℓ)) + pivReg lamS lamAcc lamDiv K (pert (zStar ℓ)) ≤
          (∑ i : Fin N, fCoord i t) + pivReg lamS lamAcc lamDiv K (pert t) := fun t ↦ by
      have hobj := hzStar (Set.mem_univ (pert t))
      change pivRefinementObj w φ uHat lamS lamAcc lamDiv K zStar ≤
        pivRefinementObj w φ uHat lamS lamAcc lamDiv K (pert t) at hobj
      rw [pivRefinementObj_eq_sum, pivRefinementObj_eq_sum] at hobj
      have hdiff_sum : (∑ i : Fin N, dataTerm (w i) φ (uHat i) (pert t)) -
          ∑ i : Fin N, dataTerm (w i) φ (uHat i) zStar =
            (∑ i : Fin N, fCoord i t) - ∑ i : Fin N, fCoord i (zStar ℓ) := by
        rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [dataTerm_def, dataTerm_def, ← Finset.sum_sub_distrib,
          ← Finset.add_sum_erase _ _ (Finset.mem_univ ℓ)]
        have hrest : ∑ ℓ' ∈ Finset.univ.erase ℓ,
            (φ (w i ℓ' * (pert t ℓ' - uHat i ℓ')) - φ (w i ℓ' * (zStar ℓ' - uHat i ℓ'))) = 0 :=
          Finset.sum_eq_zero fun ℓ' hℓ' ↦ by
            rw [hpert_coord t ℓ', ite_eq_right_iff.mpr fun h ↦
              absurd h (Finset.mem_erase.mp hℓ').1, sub_self]
        rw [hrest, add_zero, hpert_coord t ℓ, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
      rw [hpert_at]; linarith
    exact exists_sum_eq_of_mem_subdiff_sum hfCoord_conv
      (neg_deriv_mem_subdiff_of_convex_add_hasDerivAt hsum_conv hg_deriv hmin_slice)
  choose c hc_sum hc_sub using hcoord_subdiff
  let lamStar : PiLp 2 (fun _ : Fin N ↦ FlowField (Grid H W)) :=
    WithLp.toLp 2 fun i ↦ WithLp.toLp 2 fun ℓ ↦ -(c ℓ i)
  have hfeas0 : consensusOp N (Grid H W) zStar + negConsensusMap N (Grid H W) zStar = 0 := by
    ext i ℓ; simp [PiLp.add_apply, consensusOp_apply, negConsensusMap_apply]
  have hfeas : (ContinuousLinearMap.id ℝ (PiLp 2 (fun _ : Fin N ↦ FlowField (Grid H W))))
      (consensusOp N (Grid H W) zStar) + negConsensusMap N (Grid H W) zStar - 0 = 0 := by
    rw [ContinuousLinearMap.id_apply, sub_zero]; exact hfeas0
  refine ⟨lamStar, fun lam ↦ by simp [ADMM.admmLagrangian_def, hfeas0], fun x z ↦ ?_⟩
  rw [ADMM.admmLagrangian_def, ADMM.admmLagrangian_def, hfeas, inner_zero_right, EReal.coe_zero,
    add_zero, ← EReal.coe_add, ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff]
  have hx_le : dataTermSum w φ uHat (consensusOp N (Grid H W) zStar) ≤
      dataTermSum w φ uHat x + ⟪lamStar, x - consensusOp N (Grid H W) zStar⟫_ℝ := by
    rw [dataTermSum_def, dataTermSum_def, PiLp.inner_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [dataTerm_def, dataTerm_def, PiLp.inner_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun ℓ _ ↦ ?_
    have hsub := hc_sub ℓ i (x i ℓ)
    simp only [consensusOp_apply, RCLike.inner_apply, conj_trivial, PiLp.sub_apply, lamStar]
    linarith
  have hz_le : pivReg lamS lamAcc lamDiv K zStar ≤ pivReg lamS lamAcc lamDiv K z +
      ⟪lamStar, consensusOp N (Grid H W) zStar - consensusOp N (Grid H W) z⟫_ℝ := by
    have htan := (convexOn_pivReg H W hS hAcc hDiv K).add_inner_le_of_hasFDerivAt
      ((hasLipschitzGrad_pivReg H W hS hAcc hDiv K).hasFDerivAt zStar) z
    have hinner_eq : ⟪lamStar, consensusOp N (Grid H W) z - consensusOp N (Grid H W) zStar⟫_ℝ =
        ⟪gStar, z - zStar⟫_ℝ := by
      rw [PiLp.inner_apply, PiLp.inner_apply]
      simp_rw [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, PiLp.sub_apply,
        consensusOp_apply]
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
      have hlam_sum : ∑ i : Fin N, lamStar i ℓ = gStar ℓ := by
        simp only [lamStar, Finset.sum_neg_distrib, hc_sum ℓ, neg_neg]
      rw [← Finset.mul_sum, hlam_sum, mul_comm]
    have hneg : ⟪lamStar, consensusOp N (Grid H W) zStar - consensusOp N (Grid H W) z⟫_ℝ =
        -⟪gStar, z - zStar⟫_ℝ := by rw [← hinner_eq, ← inner_neg_right, neg_sub]
    dsimp only [gStar] at hneg; rw [hneg]; linarith
  have h1 : (ContinuousLinearMap.id ℝ (PiLp 2 (fun _ : Fin N ↦ FlowField (Grid H W)))) x +
        negConsensusMap N (Grid H W) z - 0 = (x - consensusOp N (Grid H W) zStar) +
        (consensusOp N (Grid H W) zStar - consensusOp N (Grid H W) z) := by
    ext i ℓ; simp [PiLp.add_apply, consensusOp_apply, negConsensusMap_apply]; ring
  rw [h1, inner_add_right]; linarith

/-- Combined global primal minimizer and ADMM saddle-point existence under coercivity and
convexity of `φ` for all nonnegative confidence weights `w ≥ 0`. -/
theorem exists_isAdmmSaddlePoint_pivRefinement_of_coercive {N H W : ℕ} (hN : 0 < N)
    {w : Fin N → Fin 2 × Grid H W → ℝ} (hw : ∀ i ℓ, 0 ≤ w i ℓ)
    {φ : ℝ → ℝ} (hφ_cont : Continuous φ)
    (hφ_conv : ConvexOn ℝ Set.univ φ) (hφ_coerc : ∀ M : ℝ, ∃ R : ℝ, ∀ t : ℝ, R ≤ |t| → M ≤ φ t)
    (uHat : Fin N → FlowField (Grid H W)) {lamS lamAcc lamDiv : ℝ} (hS : 0 ≤ lamS)
    (hAcc : 0 ≤ lamAcc) (hDiv : 0 ≤ lamDiv) (K : Fin 3 × Fin 3 → ℝ) :
    ∃ (zStar : FlowField (Grid H W)) (lamStar : PiLp 2 (fun _ : Fin N ↦ FlowField (Grid H W))),
      IsMinOn (pivRefinementObj w φ uHat lamS lamAcc lamDiv K) Set.univ zStar ∧
        ADMM.IsAdmmSaddlePoint (fun x ↦ (dataTermSum w φ uHat x : EReal))
          (fun z ↦ (pivReg lamS lamAcc lamDiv K z : EReal)) (ContinuousLinearMap.id ℝ _)
          (negConsensusMap N (Grid H W)) 0 (consensusOp N (Grid H W) zStar) zStar lamStar :=
  let ⟨zStar, hzStar⟩ := exists_isMinOn_pivRefinementObj_of_coercive hN hw hφ_cont hφ_coerc
    uHat hS hAcc hDiv K
  let ⟨lamStar, hsad⟩ := exists_isAdmmSaddlePoint_of_isMinOn_pivRefinementObj w hφ_conv uHat
    hS hAcc hDiv K hzStar
  ⟨zStar, lamStar, hzStar, hsad⟩

/-- Primal attainment and ADMM saddle-point existence for the `ℓ₁` data term (`w ≥ 0`,
`λ_s, λ_acc, λ_div ≥ 0`). -/
theorem exists_isAdmmSaddlePoint_pivRefinement_l1 {N H W : ℕ} (hN : 0 < N)
    {w : Fin N → Fin 2 × Grid H W → ℝ} (hw : ∀ i ℓ, 0 ≤ w i ℓ)
    (uHat : Fin N → FlowField (Grid H W))
    {lamS lamAcc lamDiv : ℝ} (hS : 0 ≤ lamS) (hAcc : 0 ≤ lamAcc) (hDiv : 0 ≤ lamDiv)
    (K : Fin 3 × Fin 3 → ℝ) :
    ∃ (zStar : FlowField (Grid H W)) (lamStar : PiLp 2 (fun _ : Fin N ↦ FlowField (Grid H W))),
      IsMinOn (pivRefinementObj w abs uHat lamS lamAcc lamDiv K) Set.univ zStar ∧
        ADMM.IsAdmmSaddlePoint (fun x ↦ (dataTermSum w abs uHat x : EReal))
          (fun z ↦ (pivReg lamS lamAcc lamDiv K z : EReal)) (ContinuousLinearMap.id ℝ _)
          (negConsensusMap N (Grid H W)) 0 (consensusOp N (Grid H W) zStar) zStar lamStar :=
  exists_isAdmmSaddlePoint_pivRefinement_of_coercive hN hw continuous_abs convexOn_abs
    radialCoercive_abs uHat hS hAcc hDiv K

/-- Primal attainment and ADMM saddle-point existence for the `ℓ₂` data term (`w ≥ 0`,
`λ_s, λ_acc, λ_div ≥ 0`). -/
theorem exists_isAdmmSaddlePoint_pivRefinement_l2 {N H W : ℕ} (hN : 0 < N)
    {w : Fin N → Fin 2 × Grid H W → ℝ} (hw : ∀ i ℓ, 0 ≤ w i ℓ)
    (uHat : Fin N → FlowField (Grid H W))
    {lamS lamAcc lamDiv : ℝ} (hS : 0 ≤ lamS) (hAcc : 0 ≤ lamAcc) (hDiv : 0 ≤ lamDiv)
    (K : Fin 3 × Fin 3 → ℝ) :
    ∃ (zStar : FlowField (Grid H W)) (lamStar : PiLp 2 (fun _ : Fin N ↦ FlowField (Grid H W))),
      IsMinOn (pivRefinementObj w sqLoss uHat lamS lamAcc lamDiv K) Set.univ zStar ∧
        ADMM.IsAdmmSaddlePoint (fun x ↦ (dataTermSum w sqLoss uHat x : EReal))
          (fun z ↦ (pivReg lamS lamAcc lamDiv K z : EReal)) (ContinuousLinearMap.id ℝ _)
          (negConsensusMap N (Grid H W)) 0 (consensusOp N (Grid H W) zStar) zStar lamStar :=
  exists_isAdmmSaddlePoint_pivRefinement_of_coercive hN hw continuous_sqLoss convexOn_sqLoss
    radialCoercive_sqLoss uHat hS hAcc hDiv K

/-- Primal attainment and ADMM saddle-point existence for the Huber data term (`δ ≥ 0`, `w ≥ 0`,
`λ_s, λ_acc, λ_div ≥ 0`), including the degenerate flat `δ = 0` regime. -/
theorem exists_isAdmmSaddlePoint_pivRefinement_huber {N H W : ℕ} (hN : 0 < N)
    {w : Fin N → Fin 2 × Grid H W → ℝ} (hw : ∀ i ℓ, 0 ≤ w i ℓ)
    {δ : ℝ} (hδ : 0 ≤ δ)
    (uHat : Fin N → FlowField (Grid H W)) {lamS lamAcc lamDiv : ℝ} (hS : 0 ≤ lamS)
    (hAcc : 0 ≤ lamAcc) (hDiv : 0 ≤ lamDiv) (K : Fin 3 × Fin 3 → ℝ) :
    ∃ (zStar : FlowField (Grid H W)) (lamStar : PiLp 2 (fun _ : Fin N ↦ FlowField (Grid H W))),
      IsMinOn (pivRefinementObj w (Optimization.huber δ) uHat lamS lamAcc lamDiv K)
          Set.univ zStar ∧
        ADMM.IsAdmmSaddlePoint (fun x ↦ (dataTermSum w (Optimization.huber δ) uHat x : EReal))
          (fun z ↦ (pivReg lamS lamAcc lamDiv K z : EReal)) (ContinuousLinearMap.id ℝ _)
          (negConsensusMap N (Grid H W)) 0 (consensusOp N (Grid H W) zStar) zStar lamStar := by
  rcases hδ.eq_or_lt with rfl | hδ_pos
  · have hz0 : IsMinOn (pivRefinementObj w (Optimization.huber 0) uHat lamS lamAcc lamDiv K)
        Set.univ 0 := fun z _ ↦ by
      have hhub : ∀ t : ℝ, Optimization.huber 0 t = 0 := fun t ↦ by
        rw [Optimization.huber_def]; split_ifs with h <;> [simp [abs_nonpos_iff.mp h]; ring]
      have h0 : pivRefinementObj w (Optimization.huber 0) uHat lamS lamAcc lamDiv K 0 = 0 := by
        rw [pivRefinementObj_eq_sum, pivReg_def]
        simp [hhub, dataTerm_def, smoothnessReg_def, accelReg_def, divReg_def]
      rw [h0]; exact pivRefinementObj_nonneg w (Optimization.huber_nonneg le_rfl) uHat hS hAcc
        hDiv K z
    obtain ⟨lamStar, hsad⟩ := exists_isAdmmSaddlePoint_of_isMinOn_pivRefinementObj w
      (Optimization.convexOn_huber le_rfl) uHat hS hAcc hDiv K hz0
    exact ⟨0, lamStar, hz0, hsad⟩
  · have hcont : Continuous (Optimization.huber δ) :=
      continuous_iff_continuousAt.mpr fun s ↦ (Optimization.hasDerivAt_huber hδ s).continuousAt
    exact exists_isAdmmSaddlePoint_pivRefinement_of_coercive hN hw hcont
      (Optimization.convexOn_huber hδ) (radialCoercive_huber hδ_pos) uHat hS hAcc hDiv K

end PrimalAndSaddleExistence

end Papers.arxiv_2512_11695
