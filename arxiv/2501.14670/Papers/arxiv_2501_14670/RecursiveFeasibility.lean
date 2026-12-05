module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Johannes Buerger, Mark Cannon, "Safe
   adaptive NMPC using ellipsoidal tubes", arXiv:2501.14670, https://arxiv.org/abs/2501.14670.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_14670.TubeMembership
public import Papers.arxiv_2501_14670.TerminalDesign
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Topology.Order.LiminfLimsup

import Mathlib.Analysis.Convex.Basic
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Recursive Feasibility, Closed-Loop Constraint Satisfaction, and Stability

This module formalizes Section III (Problem `(18)` and Algorithm 1) and Section VII (Lemma 6,
Theorem 1, Theorem 2, and Remark 3) of Johannes Buerger and Mark Cannon,
*Safe adaptive NMPC using ellipsoidal tubes* (`arXiv:2501.14670`):
1. **Lemma 6 (`lemma6_beta_dynamics_term_bound`)**: contraction-rate and additive-perturbation
   upper bounds linking mode-1 tube propagation `(15)` to terminal mode-2 dynamics `(22)`.
2. **Problem `(18)` and Algorithm 1 (`TubePlan`, `planObjective`, `SubproblemFeasible`,
   `shiftTubePlan`, `Algo1IntraStepAccepted`)**: online SOCP subproblem and warm-start shift.
3. **Theorem 1 (`theorem1_intra_step_feasibility`, `theorem1_inter_step_feasibility`,
   `theorem1_recursive_feasibility`)**: intra-step monotonicity, inter-step warm-start feasibility
   with the repaired cost-decrease bound (`termSigmaHatCorr`), and inductive closure across `t`.
4. **Theorem 2 & Remark 3 (`uniformSigmaBarPaper`, `uniformSigmaBarCorr`,
   `theorem2_closed_loop_constraints_and_cost`, `remark3_uniformSigmaBarCorr_nonneg`,
   `remark3_uniformSigmaBarCorr_zero`, `remark3_uniformSigmaBarCorr_mono`)**: closed-loop polyhedral
   constraint satisfaction, finite-horizon and asymptotic `Filter.limsup` Cesàro time-average cost
   bounds, and ISS-Lyapunov dissipation properties.

All theorems in this file are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2501_14670

open scoped BigOperators Matrix Pointwise

/-! ### 1. Lemma 6: Terminal Mode-2 Upper Bound on Tube Dynamics -/

private theorem convexHull_sublevel_quadNormSq {nx νhat : Type*} [Fintype nx]
    {W : Matrix nx nx ℝ} (hW : W.PosSemidef) (PhiHat : νhat → Matrix nx nx ℝ)
    (e : nx → ℝ) (B : ℝ) (hvert : ∀ l : νhat, quadNormSq W (PhiHat l *ᵥ e) ≤ B)
    {M : Matrix nx nx ℝ} (hM : M ∈ convexHull ℝ (Set.range PhiHat)) :
    quadNormSq W (M *ᵥ e) ≤ B := by
  let mulE : Matrix nx nx ℝ →ₗ[ℝ] (nx → ℝ) :=
    { toFun := fun A ↦ A *ᵥ e, map_add' := fun A₁ A₂ ↦ Matrix.add_mulVec A₁ A₂ e,
      map_smul' := fun c A ↦ Matrix.smul_mulVec c A e }
  have hconv : Convex ℝ {A : Matrix nx nx ℝ | quadNormSq W (A *ᵥ e) ≤ B} := by
    have hg : ConvexOn ℝ Set.univ (fun A : Matrix nx nx ℝ ↦ quadNormSq W (mulE A)) :=
      (quadNormSq_convex hW).comp_linearMap mulE
    simpa [mulE] using hg.convex_le B
  exact convexHull_min (by rintro _ ⟨l, rfl⟩; exact hvert l) hconv hM

/-- Lemma 6 (`lem:beta_dynamics_term_bound`): when `Φ` and `Φ + C^{(j)}` lie in the convex hull
of the terminal LDI vertices `PhiHat`, the mode-1 contraction rate satisfies `λ_k ≤ λ̂` and the
one-step tube radius growth is bounded by the terminal mode-2 dynamics `(22)`. -/
theorem lemma6_beta_dynamics_term_bound {nx ν1 νθ νw νhat : Type*} [Fintype nx] [Nonempty nx]
    [DecidableEq nx] [Fintype ν1] [Nonempty ν1] [Fintype νw] [Nonempty νw] [Fintype νhat]
    [Nonempty νhat] {V : Matrix nx nx ℝ} (hV : V.PosDef) (Φ : Matrix nx nx ℝ)
    (C : ν1 → Matrix nx nx ℝ) (δ0Vert : νθ → nx → ℝ) (wVerts : νw → nx → ℝ)
    (PhiHat : νhat → Matrix nx nx ℝ) {σ lamHat dPhiHat dTheta L β : ℝ} (hσ : 0 < σ)
    (hw : ∀ r, quadNormSq V (wVerts r) < σ ^ 2) (hlam0 : 0 ≤ lamHat) (hβ : 0 ≤ β)
    (hLMI_hat : ∀ l : νhat, ∀ r : νw,
      (tubeBlockLMI V (PhiHat l) 0 (wVerts r) σ lamHat).PosSemidef)
    (hΦ_mem : Φ ∈ convexHull ℝ (Set.range PhiHat))
    (hΦC_mem : ∀ j : ν1, Φ + C j ∈ convexHull ℝ (Set.range PhiHat)) (z x0 : nx → ℝ)
    (hδ0_bound : ∀ q : νθ, quadNorm V (δ0Vert q) ≤ dTheta * L * quadNorm V x0)
    (hdPhi : dPhiHat = ldiQuadDiam V PhiHat) :
    tubeContractionRate V Φ C wVerts σ ≤ lamHat ∧
      ∀ (j : ν1) (q : νθ),
        Real.sqrt (tubeContractionRate V Φ C wVerts σ * β ^ 2 + σ ^ 2) +
          quadNorm V (C j *ᵥ z + δ0Vert q) ≤
        Real.sqrt (lamHat * β ^ 2 + σ ^ 2) + dPhiHat * quadNorm V z +
          dTheta * L * quadNorm V x0 := by
  have hrate : tubeContractionRate V Φ C wVerts σ ≤ lamHat := by
    rw [tubeContractionRate_def, Finset.sup'_le_iff]
    rintro ⟨j, r⟩ _
    have hΨ := (disturbanceMetric_posDef hV hσ (hw r)).posSemidef
    refine quadOpNormSq_le_of_forall hV _ _ hlam0 fun e ↦ ?_
    refine convexHull_sublevel_quadNormSq hΨ PhiHat e (lamHat * quadNormSq V e) (fun l ↦ ?_)
      (hΦC_mem j)
    have h1 := ((tubeBlockLMI_posSemidef_iff hV (PhiHat l) 0 (wVerts r) hσ (hw r)).mp
      (hLMI_hat l r)).2 e
    simpa only [add_zero] using h1
  refine ⟨hrate, fun j q ↦ ?_⟩
  have hsqrt := Real.sqrt_le_sqrt
    (add_le_add (mul_le_mul_of_nonneg_right hrate (pow_nonneg hβ 2)) (le_refl (σ ^ 2)))
  have hCz : quadNorm V (C j *ᵥ z) ≤ dPhiHat * quadNorm V z := by
    rw [show C j = (Φ + C j) - Φ from (add_sub_cancel_left Φ (C j)).symm, hdPhi]
    exact quadNorm_convexHull_sub_mulVec_le_ldiQuadDiam hV (hΦC_mem j) hΦ_mem z
  have htri := quadNorm_add_le hV.posSemidef (C j *ᵥ z) (δ0Vert q)
  linarith [hδ0_bound q]

/-! ### 2. Problem `(18)` and Algorithm 1 Feasibility Definitions -/

/-- Decision variables `(v, z, β, l, βTerm)` of the ellipsoidal tube MPC subproblem `(18)`. -/
@[ext] structure TubePlan (nx nu : Type*) (N Nhat : ℕ) where
  /-- Control perturbation sequence `v_0, …, v_{N-1}`. -/
  v : Fin N → nu → ℝ
  /-- Tube center perturbation sequence `z_0, …, z_N`. -/
  z : Fin (N + 1) → nx → ℝ
  /-- Tube radius sequence `β_0, …, β_N`. -/
  β : Fin (N + 1) → ℝ
  /-- Stage and terminal cost epigraph variables `l_0, …, l_N`. -/
  l : Fin (N + 1) → ℝ
  /-- Terminal horizon tube radius sequence `β_N, β_{N+1}, …, β_{N + Nhat}`. -/
  βTerm : Fin (Nhat + 1) → ℝ

/-- Objective function `J̄ = ∑_{k=0}^N l_k^2` of Problem `(18)`. -/
@[expose] def planObjective {nx nu : Type*} {N Nhat : ℕ} (plan : TubePlan nx nu N Nhat) : ℝ :=
  ∑ k : Fin (N + 1), (plan.l k) ^ 2

/-- Definitional unfolding of `planObjective`. -/
theorem planObjective_def {nx nu : Type*} {N Nhat : ℕ} (plan : TubePlan nx nu N Nhat) :
    planObjective plan = ∑ k : Fin (N + 1), (plan.l k) ^ 2 := rfl

/-- Nonnegativity of `planObjective`. -/
theorem planObjective_nonneg {nx nu : Type*} {N Nhat : ℕ} (plan : TubePlan nx nu N Nhat) :
    0 ≤ planObjective plan := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Feasibility predicate for Problem `(18)` (`(18a)`–`(18o)`) at plant state `xp` around
nominal trajectory `(x0, v0)` and linearization data `(Φ, B, C, D, δ0Vert, lam)`. -/
@[expose] def SubproblemFeasible {nx nu ν1 νθ mX mU mV mS : Type*} [Fintype nx] [DecidableEq nx]
    [Fintype nu] {N Nhat : ℕ} (xp : nx → ℝ) (x0 : Fin (N + 2) → nx → ℝ)
    (v0 : Fin (N + 1) → nu → ℝ) (Φ : Fin (N + 1) → Matrix nx nx ℝ)
    (B : Fin (N + 1) → Matrix nx nu ℝ) (C : Fin (N + 1) → ν1 → Matrix nx nx ℝ)
    (D : Fin (N + 1) → ν1 → Matrix nx nu ℝ) (δ0Vert : Fin (N + 1) → νθ → nx → ℝ)
    (lam : Fin (N + 1) → ℝ) (E_X : Matrix mX nx ℝ) (h_X : mX → ℝ) (G_U : Matrix mU nu ℝ)
    (h_U : mU → ℝ) (H_V : Matrix mV nu ℝ) (h_V : mV → ℝ) (H_S : Matrix mS nx ℝ) (h_S : mS → ℝ)
    (V Q : Matrix nx nx ℝ) (R : Matrix nu nu ℝ) (K : Matrix nu nx ℝ)
    (σ lamHat dPhiHat dTheta L rhoHat : ℝ) (plan : TubePlan nx nu N Nhat) : Prop :=
  (∀ k : Fin N, plan.z k.succ = Φ k.castSucc *ᵥ plan.z k.castSucc + B k.castSucc *ᵥ plan.v k) ∧
  (∀ k : Fin (N + 1), 0 ≤ plan.β k) ∧
  (∀ k : Fin N, ∀ (j : ν1) (q : νθ),
    Real.sqrt (lam k.castSucc * (plan.β k.castSucc) ^ 2 + σ ^ 2) +
      quadNorm V (C k.castSucc j *ᵥ plan.z k.castSucc + D k.castSucc j *ᵥ plan.v k +
        δ0Vert k.castSucc q) ≤ plan.β k.succ) ∧
  (∀ k : Fin N, stageCostUpperBound V Q R K (x0 k.castSucc.castSucc) (v0 k.castSucc)
    (plan.z k.castSucc) (plan.v k) (plan.β k.castSucc) ≤ plan.l k.castSucc) ∧
  (∀ k : Fin N, ∀ i, (E_X *ᵥ (x0 k.castSucc.castSucc + plan.z k.castSucc)) i +
    plan.β k.castSucc * quadNorm V⁻¹ (E_X i) ≤ h_X i) ∧
  (∀ k : Fin N, ∀ i,
    (G_U *ᵥ (K *ᵥ (x0 k.castSucc.castSucc + plan.z k.castSucc) + v0 k.castSucc + plan.v k)) i +
      plan.β k.castSucc * quadNorm V⁻¹ ((G_U * K) i) ≤ h_U i) ∧
  (∀ k : Fin N, ∀ i, (H_V *ᵥ (v0 k.castSucc + plan.v k)) i ≤ h_V i) ∧
  (∀ k : Fin N, ∀ i,
    (H_S *ᵥ (plan.z k.castSucc)) i + plan.β k.castSucc * quadNorm V⁻¹ (H_S i) ≤ h_S i) ∧
  quadNorm V (x0 0 + plan.z 0 - xp) ≤ plan.β 0 ∧ plan.βTerm 0 = plan.β (Fin.last N) ∧
  (∀ m : Fin Nhat, Real.sqrt (lamHat * (plan.βTerm m.castSucc) ^ 2 + σ ^ 2) +
    lamHat ^ ((m.1 : ℝ) / 2) * (quadNorm V (plan.z (Fin.last N)) * dPhiHat +
      dTheta * L * quadNorm V (x0 (Fin.last N).castSucc)) ≤ plan.βTerm m.succ) ∧
  (∀ m : Fin Nhat, plan.βTerm m.succ ≤ rhoHat - lamHat ^ (((m.1 + 1 : ℕ) : ℝ) / 2) *
    (quadNorm V (plan.z (Fin.last N)) + quadNorm V (x0 (Fin.last N).castSucc))) ∧
  plan.β (Fin.last N) ≤
    rhoHat - (quadNorm V (plan.z (Fin.last N)) + quadNorm V (x0 (Fin.last N).castSucc)) ∧
  0 ≤ plan.l (Fin.last N) ∧
  Real.sqrt (termCostSeqSq lamHat Nhat (quadNorm V (x0 (Fin.last N).castSucc))
    (quadNorm V (plan.z (Fin.last N))) plan.βTerm) ≤ plan.l (Fin.last N)

/-- Definitional unfolding of `SubproblemFeasible`. -/
theorem SubproblemFeasible_def {nx nu ν1 νθ mX mU mV mS : Type*} [Fintype nx] [DecidableEq nx]
    [Fintype nu] {N Nhat : ℕ} (xp : nx → ℝ) (x0 : Fin (N + 2) → nx → ℝ)
    (v0 : Fin (N + 1) → nu → ℝ) (Φ : Fin (N + 1) → Matrix nx nx ℝ)
    (B : Fin (N + 1) → Matrix nx nu ℝ) (C : Fin (N + 1) → ν1 → Matrix nx nx ℝ)
    (D : Fin (N + 1) → ν1 → Matrix nx nu ℝ) (δ0Vert : Fin (N + 1) → νθ → nx → ℝ)
    (lam : Fin (N + 1) → ℝ) (E_X : Matrix mX nx ℝ) (h_X : mX → ℝ) (G_U : Matrix mU nu ℝ)
    (h_U : mU → ℝ) (H_V : Matrix mV nu ℝ) (h_V : mV → ℝ) (H_S : Matrix mS nx ℝ) (h_S : mS → ℝ)
    (V Q : Matrix nx nx ℝ) (R : Matrix nu nu ℝ) (K : Matrix nu nx ℝ)
    (σ lamHat dPhiHat dTheta L rhoHat : ℝ) (plan : TubePlan nx nu N Nhat) :
    SubproblemFeasible xp x0 v0 Φ B C D δ0Vert lam E_X h_X G_U h_U H_V h_V H_S h_S
      V Q R K σ lamHat dPhiHat dTheta L rhoHat plan ↔
    ((∀ k : Fin N, plan.z k.succ = Φ k.castSucc *ᵥ plan.z k.castSucc + B k.castSucc *ᵥ plan.v k) ∧
    (∀ k : Fin (N + 1), 0 ≤ plan.β k) ∧
    (∀ k : Fin N, ∀ (j : ν1) (q : νθ),
      Real.sqrt (lam k.castSucc * (plan.β k.castSucc) ^ 2 + σ ^ 2) +
        quadNorm V (C k.castSucc j *ᵥ plan.z k.castSucc + D k.castSucc j *ᵥ plan.v k +
          δ0Vert k.castSucc q) ≤ plan.β k.succ) ∧
    (∀ k : Fin N, stageCostUpperBound V Q R K (x0 k.castSucc.castSucc) (v0 k.castSucc)
      (plan.z k.castSucc) (plan.v k) (plan.β k.castSucc) ≤ plan.l k.castSucc) ∧
    (∀ k : Fin N, ∀ i, (E_X *ᵥ (x0 k.castSucc.castSucc + plan.z k.castSucc)) i +
      plan.β k.castSucc * quadNorm V⁻¹ (E_X i) ≤ h_X i) ∧
    (∀ k : Fin N, ∀ i,
      (G_U *ᵥ (K *ᵥ (x0 k.castSucc.castSucc + plan.z k.castSucc) + v0 k.castSucc + plan.v k)) i +
        plan.β k.castSucc * quadNorm V⁻¹ ((G_U * K) i) ≤ h_U i) ∧
    (∀ k : Fin N, ∀ i, (H_V *ᵥ (v0 k.castSucc + plan.v k)) i ≤ h_V i) ∧
    (∀ k : Fin N, ∀ i,
      (H_S *ᵥ (plan.z k.castSucc)) i + plan.β k.castSucc * quadNorm V⁻¹ (H_S i) ≤ h_S i) ∧
    quadNorm V (x0 0 + plan.z 0 - xp) ≤ plan.β 0 ∧ plan.βTerm 0 = plan.β (Fin.last N) ∧
    (∀ m : Fin Nhat, Real.sqrt (lamHat * (plan.βTerm m.castSucc) ^ 2 + σ ^ 2) +
      lamHat ^ ((m.1 : ℝ) / 2) * (quadNorm V (plan.z (Fin.last N)) * dPhiHat +
        dTheta * L * quadNorm V (x0 (Fin.last N).castSucc)) ≤ plan.βTerm m.succ) ∧
    (∀ m : Fin Nhat, plan.βTerm m.succ ≤ rhoHat - lamHat ^ (((m.1 + 1 : ℕ) : ℝ) / 2) *
      (quadNorm V (plan.z (Fin.last N)) + quadNorm V (x0 (Fin.last N).castSucc))) ∧
    plan.β (Fin.last N) ≤
      rhoHat - (quadNorm V (plan.z (Fin.last N)) + quadNorm V (x0 (Fin.last N).castSucc)) ∧
    0 ≤ plan.l (Fin.last N) ∧
    Real.sqrt (termCostSeqSq lamHat Nhat (quadNorm V (x0 (Fin.last N).castSucc))
      (quadNorm V (plan.z (Fin.last N))) plan.βTerm) ≤ plan.l (Fin.last N)) := Iff.rfl

/-- Recursive mode-2 tube radius rollout `β_{m+1} = (λ̂ β_m^2 + σ^2)^{1/2} + λ̂^{m/2} c`. -/
@[expose] noncomputable def shiftBetaRec (lamHat σ c β0 : ℝ) : ℕ → ℝ
  | 0 => β0
  | m + 1 => Real.sqrt (lamHat * (shiftBetaRec lamHat σ c β0 m) ^ 2 + σ ^ 2) +
      lamHat ^ ((m : ℝ) / 2) * c

/-- Definitional unfolding of `shiftBetaRec` at zero. -/
@[simp] theorem shiftBetaRec_zero (lamHat σ c β0 : ℝ) : shiftBetaRec lamHat σ c β0 0 = β0 := rfl

/-- Definitional unfolding of `shiftBetaRec` at successor indices. -/
@[simp] theorem shiftBetaRec_succ (lamHat σ c β0 : ℝ) (m : ℕ) :
    shiftBetaRec lamHat σ c β0 (m + 1) =
      Real.sqrt (lamHat * (shiftBetaRec lamHat σ c β0 m) ^ 2 + σ ^ 2) +
        lamHat ^ ((m : ℝ) / 2) * c := rfl

/-- Candidate warm-start plan at time `t + 1` constructed from a feasible plan at time `t`
by shifting `(v, z, β, l)` by one step, padding `v` with `0`, and extending the terminal radius
sequence by one mode-2 step. -/
@[expose] noncomputable def shiftTubePlan {nx nu : Type*} [Fintype nx] [DecidableEq nx]
    [Fintype nu] {N Nhat : ℕ} (V Q : Matrix nx nx ℝ) (R : Matrix nu nu ℝ) (K : Matrix nu nx ℝ)
    (lamHat σ dPhiHat dTheta L : ℝ) (x0 : Fin (N + 2) → nx → ℝ)
    (Φ : Fin (N + 1) → Matrix nx nx ℝ) (plan : TubePlan nx nu N Nhat) : TubePlan nx nu N Nhat :=
  let x0N := x0 (Fin.last N).castSucc; let zN := plan.z (Fin.last N)
  let βN := plan.β (Fin.last N); let x0N1 := x0 (Fin.last N).succ
  let zN1 := Φ (Fin.last N) *ᵥ zN
  let βN1 :=
    Real.sqrt (lamHat * βN ^ 2 + σ ^ 2) + quadNorm V zN * dPhiHat + dTheta * L * quadNorm V x0N
  let c1 := quadNorm V zN1 * dPhiHat + dTheta * L * quadNorm V x0N1
  let βTermNext : Fin (Nhat + 1) → ℝ := fun m ↦ shiftBetaRec lamHat σ c1 βN1 m.1
  { v := fun k ↦ if hk : k.1 + 1 < N then plan.v ⟨k.1 + 1, hk⟩ else 0
    z := fun k ↦ if hk : k.1 < N then plan.z ⟨k.1 + 1, Nat.succ_lt_succ hk⟩ else zN1
    β := fun k ↦ if hk : k.1 < N then plan.β ⟨k.1 + 1, Nat.succ_lt_succ hk⟩ else βN1
    l := fun k ↦
      if hk : k.1 + 1 < N then plan.l ⟨k.1 + 1, Nat.lt_succ_of_lt hk⟩
      else if _ : k.1 < N then stageCostUpperBound V Q R K x0N 0 zN 0 βN
      else Real.sqrt (termCostSeqSq lamHat Nhat (quadNorm V x0N1) (quadNorm V zN1) βTermNext)
    βTerm := βTermNext }

/-- Definitional unfolding of `shiftTubePlan`. -/
theorem shiftTubePlan_def {nx nu : Type*} [Fintype nx] [DecidableEq nx] [Fintype nu]
    {N Nhat : ℕ} (V Q : Matrix nx nx ℝ) (R : Matrix nu nu ℝ) (K : Matrix nu nx ℝ)
    (lamHat σ dPhiHat dTheta L : ℝ) (x0 : Fin (N + 2) → nx → ℝ)
    (Φ : Fin (N + 1) → Matrix nx nx ℝ) (plan : TubePlan nx nu N Nhat) :
    shiftTubePlan V Q R K lamHat σ dPhiHat dTheta L x0 Φ plan =
      let x0N := x0 (Fin.last N).castSucc; let zN := plan.z (Fin.last N)
      let βN := plan.β (Fin.last N); let x0N1 := x0 (Fin.last N).succ
      let zN1 := Φ (Fin.last N) *ᵥ zN
      let βN1 := Real.sqrt (lamHat * βN ^ 2 + σ ^ 2) + quadNorm V zN * dPhiHat +
        dTheta * L * quadNorm V x0N
      let c1 := quadNorm V zN1 * dPhiHat + dTheta * L * quadNorm V x0N1
      let βTermNext : Fin (Nhat + 1) → ℝ := fun m ↦ shiftBetaRec lamHat σ c1 βN1 m.1
      { v := fun k ↦ if hk : k.1 + 1 < N then plan.v ⟨k.1 + 1, hk⟩ else 0
        z := fun k ↦ if hk : k.1 < N then plan.z ⟨k.1 + 1, Nat.succ_lt_succ hk⟩ else zN1
        β := fun k ↦ if hk : k.1 < N then plan.β ⟨k.1 + 1, Nat.succ_lt_succ hk⟩ else βN1
        l := fun k ↦
          if hk : k.1 + 1 < N then plan.l ⟨k.1 + 1, Nat.lt_succ_of_lt hk⟩
          else if _ : k.1 < N then stageCostUpperBound V Q R K x0N 0 zN 0 βN
          else Real.sqrt (termCostSeqSq lamHat Nhat (quadNorm V x0N1) (quadNorm V zN1) βTermNext)
        βTerm := βTermNext } := rfl

/-- Acceptance relation for a single iteration `i` of Algorithm 1 at time `t` (lines 4–21):
either a feasible solve is found (at line 5 or in the backtracking line search at line 15) with
non-increasing objective `(18q)`, or the line-search fallback (lines 19–21) retains
`(x0_old, v0_old, plan_old)` with `v^\star = 0`. -/
@[expose] def Algo1IntraStepAccepted {nx nu ν1 νθ mX mU mV mS : Type*} [Fintype nx]
    [DecidableEq nx] [Fintype nu] {N Nhat : ℕ} (xp : nx → ℝ)
    (x0_old x0_new : Fin (N + 2) → nx → ℝ) (v0_old v0_new : Fin (N + 1) → nu → ℝ)
    (Φ_old Φ_new : Fin (N + 1) → Matrix nx nx ℝ) (B_old B_new : Fin (N + 1) → Matrix nx nu ℝ)
    (C_old C_new : Fin (N + 1) → ν1 → Matrix nx nx ℝ)
    (D_old D_new : Fin (N + 1) → ν1 → Matrix nx nu ℝ)
    (δ0Vert_old δ0Vert_new : Fin (N + 1) → νθ → nx → ℝ) (lam_old lam_new : Fin (N + 1) → ℝ)
    (E_X : Matrix mX nx ℝ) (h_X : mX → ℝ) (G_U : Matrix mU nu ℝ) (h_U : mU → ℝ)
    (H_V : Matrix mV nu ℝ) (h_V : mV → ℝ) (H_S : Matrix mS nx ℝ) (h_S : mS → ℝ)
    (V Q : Matrix nx nx ℝ) (R : Matrix nu nu ℝ) (K : Matrix nu nx ℝ)
    (σ lamHat dPhiHat dTheta L rhoHat : ℝ) (plan_old plan_new : TubePlan nx nu N Nhat) : Prop :=
  (SubproblemFeasible xp x0_new v0_new Φ_new B_new C_new D_new δ0Vert_new lam_new
      E_X h_X G_U h_U H_V h_V H_S h_S V Q R K σ lamHat dPhiHat dTheta L rhoHat plan_new ∧
    planObjective plan_new ≤ planObjective plan_old) ∨
  (x0_new = x0_old ∧ v0_new = v0_old ∧ Φ_new = Φ_old ∧ B_new = B_old ∧
    C_new = C_old ∧ D_new = D_old ∧ δ0Vert_new = δ0Vert_old ∧ lam_new = lam_old ∧
    plan_new = plan_old)

/-- Definitional unfolding of `Algo1IntraStepAccepted`. -/
theorem Algo1IntraStepAccepted_def {nx nu ν1 νθ mX mU mV mS : Type*} [Fintype nx] [DecidableEq nx]
    [Fintype nu] {N Nhat : ℕ} (xp : nx → ℝ)
    (x0_old x0_new : Fin (N + 2) → nx → ℝ) (v0_old v0_new : Fin (N + 1) → nu → ℝ)
    (Φ_old Φ_new : Fin (N + 1) → Matrix nx nx ℝ) (B_old B_new : Fin (N + 1) → Matrix nx nu ℝ)
    (C_old C_new : Fin (N + 1) → ν1 → Matrix nx nx ℝ)
    (D_old D_new : Fin (N + 1) → ν1 → Matrix nx nu ℝ)
    (δ0Vert_old δ0Vert_new : Fin (N + 1) → νθ → nx → ℝ) (lam_old lam_new : Fin (N + 1) → ℝ)
    (E_X : Matrix mX nx ℝ) (h_X : mX → ℝ) (G_U : Matrix mU nu ℝ) (h_U : mU → ℝ)
    (H_V : Matrix mV nu ℝ) (h_V : mV → ℝ) (H_S : Matrix mS nx ℝ) (h_S : mS → ℝ)
    (V Q : Matrix nx nx ℝ) (R : Matrix nu nu ℝ) (K : Matrix nu nx ℝ)
    (σ lamHat dPhiHat dTheta L rhoHat : ℝ) (plan_old plan_new : TubePlan nx nu N Nhat) :
    Algo1IntraStepAccepted xp x0_old x0_new v0_old v0_new Φ_old Φ_new B_old B_new
      C_old C_new D_old D_new δ0Vert_old δ0Vert_new lam_old lam_new
      E_X h_X G_U h_U H_V h_V H_S h_S V Q R K σ lamHat dPhiHat dTheta L rhoHat
      plan_old plan_new ↔
    ((SubproblemFeasible xp x0_new v0_new Φ_new B_new C_new D_new δ0Vert_new lam_new
        E_X h_X G_U h_U H_V h_V H_S h_S V Q R K σ lamHat dPhiHat dTheta L rhoHat plan_new ∧
      planObjective plan_new ≤ planObjective plan_old) ∨
    (x0_new = x0_old ∧ v0_new = v0_old ∧ Φ_new = Φ_old ∧ B_new = B_old ∧
      C_new = C_old ∧ D_new = D_old ∧ δ0Vert_new = δ0Vert_old ∧ lam_new = lam_old ∧
      plan_new = plan_old)) := Iff.rfl

/-- Line-search fallback acceptance (Algorithm 1, lines 19–21): retaining the previous iterate
`(x0_old, v0_old, plan_old)` satisfies `Algo1IntraStepAccepted`. -/
theorem algo1IntraStepAccepted_fallback {nx nu ν1 νθ mX mU mV mS : Type*} [Fintype nx]
    [DecidableEq nx] [Fintype nu] {N Nhat : ℕ} (xp : nx → ℝ)
    (x0_old : Fin (N + 2) → nx → ℝ) (v0_old : Fin (N + 1) → nu → ℝ)
    (Φ_old : Fin (N + 1) → Matrix nx nx ℝ) (B_old : Fin (N + 1) → Matrix nx nu ℝ)
    (C_old : Fin (N + 1) → ν1 → Matrix nx nx ℝ) (D_old : Fin (N + 1) → ν1 → Matrix nx nu ℝ)
    (δ0Vert_old : Fin (N + 1) → νθ → nx → ℝ) (lam_old : Fin (N + 1) → ℝ)
    (E_X : Matrix mX nx ℝ) (h_X : mX → ℝ) (G_U : Matrix mU nu ℝ) (h_U : mU → ℝ)
    (H_V : Matrix mV nu ℝ) (h_V : mV → ℝ) (H_S : Matrix mS nx ℝ) (h_S : mS → ℝ)
    (V Q : Matrix nx nx ℝ) (R : Matrix nu nu ℝ) (K : Matrix nu nx ℝ)
    (σ lamHat dPhiHat dTheta L rhoHat : ℝ) (plan_old : TubePlan nx nu N Nhat) :
    Algo1IntraStepAccepted xp x0_old x0_old v0_old v0_old Φ_old Φ_old B_old B_old
      C_old C_old D_old D_old δ0Vert_old δ0Vert_old lam_old lam_old
      E_X h_X G_U h_U H_V h_V H_S h_S V Q R K σ lamHat dPhiHat dTheta L rhoHat
      plan_old plan_old :=
  Or.inr ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Terminal norm bounds implied by `SubproblemFeasible`: `0 ≤ ρ̂`, `‖x⁰_N‖_V ≤ ρ̂`, and
`‖z_N‖_V ≤ ρ̂`. -/
theorem subproblemFeasible_terminal_bounds {nx nu ν1 νθ mX mU mV mS : Type*}
    [Fintype nx] [DecidableEq nx] [Fintype nu] {N Nhat : ℕ}
    {xp : nx → ℝ} {x0 : Fin (N + 2) → nx → ℝ} {v0 : Fin (N + 1) → nu → ℝ}
    {Φ : Fin (N + 1) → Matrix nx nx ℝ} {B : Fin (N + 1) → Matrix nx nu ℝ}
    {C : Fin (N + 1) → ν1 → Matrix nx nx ℝ} {D : Fin (N + 1) → ν1 → Matrix nx nu ℝ}
    {δ0Vert : Fin (N + 1) → νθ → nx → ℝ} {lam : Fin (N + 1) → ℝ}
    {E_X : Matrix mX nx ℝ} {h_X : mX → ℝ} {G_U : Matrix mU nu ℝ} {h_U : mU → ℝ}
    {H_V : Matrix mV nu ℝ} {h_V : mV → ℝ} {H_S : Matrix mS nx ℝ} {h_S : mS → ℝ}
    {V Q : Matrix nx nx ℝ} {R : Matrix nu nu ℝ} {K : Matrix nu nx ℝ}
    {σ lamHat dPhiHat dTheta L rhoHat : ℝ} {plan : TubePlan nx nu N Nhat}
    (hfeas : SubproblemFeasible xp x0 v0 Φ B C D δ0Vert lam E_X h_X G_U h_U H_V h_V H_S h_S
      V Q R K σ lamHat dPhiHat dTheta L rhoHat plan) :
    0 ≤ rhoHat ∧
      quadNorm V (x0 (Fin.last N).castSucc) ≤ rhoHat ∧
      quadNorm V (plan.z (Fin.last N)) ≤ rhoHat := by
  rcases hfeas with ⟨_, hβ_nn, _, _, _, _, _, _, _, _, _, _, hβN_ub, _, _⟩
  have hβN := hβ_nn (Fin.last N)
  have hzN := quadNorm_nonneg V (plan.z (Fin.last N))
  have hxN := quadNorm_nonneg V (x0 (Fin.last N).castSucc)
  exact ⟨by linarith, by linarith, by linarith⟩

/-- Theorem 1, Cases (i) and (iii) (`thm:feasibility`): if `(x0_old, v0_old)` has a feasible
plan at `xp_t`, then any iterate accepted by Algorithm 1 is feasible with non-increasing cost. -/
theorem theorem1_intra_step_feasibility {nx nu ν1 νθ mX mU mV mS : Type*} [Fintype nx]
    [DecidableEq nx] [Fintype nu] {N Nhat : ℕ} {xp : nx → ℝ}
    {x0_old x0_new : Fin (N + 2) → nx → ℝ} {v0_old v0_new : Fin (N + 1) → nu → ℝ}
    {Φ_old Φ_new : Fin (N + 1) → Matrix nx nx ℝ} {B_old B_new : Fin (N + 1) → Matrix nx nu ℝ}
    {C_old C_new : Fin (N + 1) → ν1 → Matrix nx nx ℝ}
    {D_old D_new : Fin (N + 1) → ν1 → Matrix nx nu ℝ}
    {δ0Vert_old δ0Vert_new : Fin (N + 1) → νθ → nx → ℝ} {lam_old lam_new : Fin (N + 1) → ℝ}
    {E_X : Matrix mX nx ℝ} {h_X : mX → ℝ} {G_U : Matrix mU nu ℝ} {h_U : mU → ℝ}
    {H_V : Matrix mV nu ℝ} {h_V : mV → ℝ} {H_S : Matrix mS nx ℝ} {h_S : mS → ℝ}
    {V Q : Matrix nx nx ℝ} {R : Matrix nu nu ℝ} {K : Matrix nu nx ℝ}
    {σ lamHat dPhiHat dTheta L rhoHat : ℝ} {plan_old plan_new : TubePlan nx nu N Nhat}
    (hfeas_old : SubproblemFeasible xp x0_old v0_old Φ_old B_old C_old D_old δ0Vert_old lam_old
      E_X h_X G_U h_U H_V h_V H_S h_S V Q R K σ lamHat dPhiHat dTheta L rhoHat plan_old)
    (hstep : Algo1IntraStepAccepted xp x0_old x0_new v0_old v0_new Φ_old Φ_new B_old B_new
      C_old C_new D_old D_new δ0Vert_old δ0Vert_new lam_old lam_new
      E_X h_X G_U h_U H_V h_V H_S h_S V Q R K σ lamHat dPhiHat dTheta L rhoHat
      plan_old plan_new) :
    SubproblemFeasible xp x0_new v0_new Φ_new B_new C_new D_new δ0Vert_new lam_new
        E_X h_X G_U h_U H_V h_V H_S h_S V Q R K σ lamHat dPhiHat dTheta L rhoHat plan_new ∧
      planObjective plan_new ≤ planObjective plan_old := by
  rcases hstep with h1 | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact h1
  · exact ⟨hfeas_old, le_rfl⟩

private theorem termCostSeqSq_nonneg {lamHat : ℝ} {Nhat : ℕ} {normX0 rN : ℝ}
    {βSeq : Fin (Nhat + 1) → ℝ} : 0 ≤ termCostSeqSq lamHat Nhat normX0 rN βSeq :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

private theorem shiftBetaRec_nonneg {lamHat σ c β0 : ℝ} (hlam : 0 ≤ lamHat) (hc : 0 ≤ c)
    (hβ0 : 0 ≤ β0) (m : ℕ) : 0 ≤ shiftBetaRec lamHat σ c β0 m := by
  cases m with
  | zero => exact hβ0
  | succ _ => exact add_nonneg (Real.sqrt_nonneg _) (mul_nonneg (Real.rpow_nonneg hlam _) hc)

private theorem betaSeq_le_of_rec {lamHat σ c : ℝ} {Nhat : ℕ} {βSeq : Fin (Nhat + 1) → ℝ}
    (hlam : 0 ≤ lamHat) (hc : 0 ≤ c) (hβ0 : 0 ≤ βSeq 0)
    (hlow : ∀ m : Fin Nhat, Real.sqrt (lamHat * (βSeq m.castSucc) ^ 2 + σ ^ 2) +
      lamHat ^ ((m.1 : ℝ) / 2) * c ≤ βSeq m.succ) (m : ℕ) (hm : m ≤ Nhat) :
    shiftBetaRec lamHat σ c (βSeq 0) m ≤ βSeq ⟨m, Nat.lt_succ_of_le hm⟩ := by
  induction m with
  | zero => exact le_rfl
  | succ k ih =>
    have hk : k < Nhat := Nat.lt_of_succ_lt_succ (Nat.succ_lt_succ hm)
    have hsq := add_le_add (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (shiftBetaRec_nonneg (σ := σ) hlam hc hβ0 k) (ih hk.le) 2) hlam)
      (le_refl (σ ^ 2))
    have hl := hlow ⟨k, hk⟩
    rw [show (⟨k, hk⟩ : Fin Nhat).succ = ⟨k + 1, Nat.lt_succ_of_le hm⟩ from rfl,
      show (⟨k, hk⟩ : Fin Nhat).castSucc = ⟨k, Nat.lt_succ_of_lt hk⟩ from rfl] at hl
    simp only [shiftBetaRec]; linarith [Real.sqrt_le_sqrt hsq]

private theorem termCostSeqSq_mono_beta {lamHat : ℝ} {Nhat : ℕ} {normX0 rN : ℝ}
    {β1 β2 : Fin (Nhat + 1) → ℝ} (hlam : 0 ≤ lamHat) (hX0 : 0 ≤ normX0) (hrN : 0 ≤ rN)
    (hβ1 : ∀ k, 0 ≤ β1 k) (hle : ∀ k, β1 k ≤ β2 k) :
    termCostSeqSq lamHat Nhat normX0 rN β1 ≤ termCostSeqSq lamHat Nhat normX0 rN β2 := by
  rw [termCostSeqSq_def, termCostSeqSq_def]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  have hbase := add_nonneg (mul_nonneg (Real.rpow_nonneg hlam ((k.1 : ℝ) / 2))
    (add_nonneg hX0 hrN)) (hβ1 k)
  split_ifs with hk
  · exact pow_le_pow_left₀ hbase (by linarith [hle k]) 2
  · have hg : 0 ≤ termGamma lamHat := Real.sqrt_nonneg _
    have hk_eq : k.1 = Nhat := Nat.le_antisymm (Nat.le_of_lt_succ k.2) (Nat.not_lt.mp hk)
    rw [hk_eq] at hbase
    exact pow_le_pow_left₀ (mul_nonneg hg hbase)
      (mul_le_mul_of_nonneg_left (by linarith [hle k]) hg) 2

private theorem polyhedron_ball_row_le {m n : Type*} [Fintype n] [DecidableEq n]
    {V : Matrix n n ℝ} (hV : V.PosDef) (H : Matrix m n ℝ) (h : m → ℝ) {rhoHat : ℝ}
    (hH_pos : ∀ i, 0 < quadNorm V⁻¹ (H i)) (hH_rad : ∀ i, rhoHat ≤ h i / quadNorm V⁻¹ (H i))
    {y : n → ℝ} {βy : ℝ} (hβy : 0 ≤ βy) (hy : quadNorm V y + βy ≤ rhoHat) (i : m) :
    (H *ᵥ y) i + βy * quadNorm V⁻¹ (H i) ≤ h i := by
  have hsub := (ellipsoid_shift_subset_polyhedron_iff hV hβy y H h).mp (by
    rintro _ ⟨e, he, rfl⟩ j
    have he_norm := (mem_scaledEllipsoid_sq_iff hV.posSemidef hβy e).mp he
    have hye : quadNorm V (y + e) ≤ h j / quadNorm V⁻¹ (H j) :=
      ((quadNorm_add_le hV.posSemidef y e).trans (by linarith)).trans (hH_rad j)
    have hmul := mul_le_mul_of_nonneg_left hye (hH_pos j).le
    rw [mul_div_cancel₀ _ (hH_pos j).ne'] at hmul
    have h1 : H j ⬝ᵥ (y + e) = (V⁻¹ *ᵥ H j) ⬝ᵥ (V *ᵥ (y + e)) := by
      have hs : (V⁻¹ *ᵥ H j) ⬝ᵥ (V *ᵥ (y + e)) = (y + e) ⬝ᵥ (V *ᵥ (V⁻¹ *ᵥ H j)) := by
        simpa using hV.isHermitian.star_dotProduct_mulVec_comm (V⁻¹ *ᵥ H j) (y + e)
      rw [hs, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv V hV.det_pos.ne'.isUnit,
        Matrix.one_mulVec, dotProduct_comm]
    have h2 : (V⁻¹ *ᵥ H j) ⬝ᵥ (V *ᵥ (y + e)) ≤ quadNorm V (V⁻¹ *ᵥ H j) * quadNorm V (y + e) := by
      have hsq := pow_le_pow_left₀ (quadNorm_nonneg V _)
        (quadNorm_add_le hV.posSemidef (V⁻¹ *ᵥ H j) (y + e)) 2
      rw [quadNorm_sq hV.posSemidef] at hsq
      have hsym : (y + e) ⬝ᵥ V *ᵥ (V⁻¹ *ᵥ H j) = (V⁻¹ *ᵥ H j) ⬝ᵥ V *ᵥ (y + e) := by
        simpa using hV.isHermitian.star_dotProduct_mulVec_comm (y + e) (V⁻¹ *ᵥ H j)
      have hexp : quadNormSq V (V⁻¹ *ᵥ H j + (y + e)) = quadNormSq V (V⁻¹ *ᵥ H j) +
          2 * ((V⁻¹ *ᵥ H j) ⬝ᵥ V *ᵥ (y + e)) + quadNormSq V (y + e) := by
        simp only [quadNormSq_def, Matrix.mulVec_add, add_dotProduct, dotProduct_add, hsym]; ring
      rw [hexp, ← quadNorm_sq hV.posSemidef (V⁻¹ *ᵥ H j),
        ← quadNorm_sq hV.posSemidef (y + e)] at hsq
      nlinarith
    have hv : quadNorm V (V⁻¹ *ᵥ H j) = quadNorm V⁻¹ (H j) := by
      rw [quadNorm_def, quadNorm_def, quadNormSq_def, quadNormSq_def, Matrix.mulVec_mulVec,
        Matrix.mul_nonsing_inv V hV.det_pos.ne'.isUnit, Matrix.one_mulVec, dotProduct_comm]
    have hcs : (H *ᵥ (y + e)) j ≤ quadNorm V⁻¹ (H j) * quadNorm V (y + e) := by
      change H j ⬝ᵥ (y + e) ≤ _; rw [h1, ← hv]; exact h2
    exact hcs.trans hmul)
  exact hsub i

private theorem zero_rpow_half_of_pos {n : ℕ} (hn : 0 < n) : (0 : ℝ) ^ ((n : ℝ) / 2) = 0 :=
  Real.zero_rpow (by positivity)

private theorem termCostSeqSq_step_bound {nx : Type*} [Fintype nx] [DecidableEq nx]
    {V Qhat : Matrix nx nx ℝ} {lamHat σ dPhiHat dTheta L normX0 rN rMax βN normX1 rN1 : ℝ}
    {Nhat : ℕ} {βSeq βSeq' : Fin (Nhat + 1) → ℝ} {x0N zN : nx → ℝ}
    (hlam0 : 0 ≤ lamHat) (hlam1 : lamHat < 1) (hσ : 0 ≤ σ) (hdPhi : 0 ≤ dPhiHat)
    (hdTheta : 0 ≤ dTheta) (hL : 0 ≤ L) (hX0 : 0 ≤ normX0) (hrN : 0 ≤ rN)
    (hrMax : rN ≤ rMax) (hβN : 0 ≤ βN) (h0 : βSeq 0 = βN)
    (hlow : ∀ m : Fin Nhat, Real.sqrt (lamHat * (βSeq m.castSucc) ^ 2 + σ ^ 2) +
      lamHat ^ ((m.1 : ℝ) / 2) * (rN * dPhiHat + dTheta * L * normX0) ≤ βSeq m.succ)
    (hX1_nonneg : 0 ≤ normX1) (hX1 : normX1 ≤ Real.sqrt lamHat * normX0)
    (hr1_nonneg : 0 ≤ rN1) (hr1 : rN1 ≤ Real.sqrt lamHat * rN)
    (h0' : βSeq' 0 = Real.sqrt (lamHat * βN ^ 2 + σ ^ 2) + rN * dPhiHat + dTheta * L * normX0)
    (hlow' : ∀ m : Fin Nhat, βSeq' m.succ = Real.sqrt (lamHat * (βSeq' m.castSucc) ^ 2 + σ ^ 2) +
      lamHat ^ ((m.1 : ℝ) / 2) * (rN1 * dPhiHat + dTheta * L * normX1))
    (hV : V.PosDef) (hVQ : (V - Qhat).PosSemidef)
    (hx0N : quadNorm V x0N ≤ normX0) (hzN : quadNorm V zN ≤ rN) :
    termCostSeqSq lamHat Nhat normX0 rN βSeq - termCostSeqSq lamHat Nhat normX1 rN1 βSeq' ≥
      (quadNorm Qhat (x0N + zN) + βN * Real.sqrt (invQuadNormSq V Qhat)) ^ 2 -
        (termSigmaHatCorr lamHat σ dPhiHat dTheta L Nhat normX0 rMax) ^ 2 := by
  rcases lt_or_eq_of_le hlam0 with hlam_pos | rfl
  · exact lemma5_term_cost_repaired hlam_pos hlam1 hσ hdPhi hdTheta hL hX0 hrN hrMax hβN
      h0 hlow hX1_nonneg hX1 hr1_nonneg hr1 h0' hlow' hV hVQ hx0N hzN
  · have hX1_0 : normX1 = 0 := le_antisymm (by simpa using hX1) hX1_nonneg
    have hr1_0 : rN1 = 0 := le_antisymm (by simpa using hr1) hr1_nonneg
    have hg1 : termGamma 0 = 1 := by simp [termGamma_def]
    have hstage_sq :
        (quadNorm Qhat (x0N + zN) + βN * Real.sqrt (invQuadNormSq V Qhat)) ^ 2 ≤
          (normX0 + rN + βN) ^ 2 := by
      have hnn := add_nonneg (quadNorm_nonneg Qhat (x0N + zN))
        (mul_nonneg hβN (Real.sqrt_nonneg (invQuadNormSq V Qhat)))
      have h1 := quadNorm_mono_of_sub_posSemidef hVQ (x0N + zN)
      have h2 := quadNorm_add_le hV.posSemidef x0N zN
      have h3 := mul_le_mul_of_nonneg_left
        (Real.sqrt_le_one.mpr (invQuadNormSq_le_one_of_sub_posSemidef hV hVQ)) hβN
      exact pow_le_pow_left₀ hnn (by linarith) 2
    have hβ0_val : βSeq' 0 = σ + (rN * dPhiHat + dTheta * L * normX0) := by
      rw [h0', zero_mul, zero_add, Real.sqrt_sq hσ]; ring
    have hbase_nn : 0 ≤ σ + (rN * dPhiHat + dTheta * L * normX0) :=
      add_nonneg hσ (add_nonneg (mul_nonneg hrN hdPhi) (mul_nonneg (mul_nonneg hdTheta hL) hX0))
    cases Nhat with
    | zero =>
      rw [termCostSeqSq_def, termCostSeqSq_def, termSigmaHatCorr_def, Fin.sum_univ_one,
        Fin.sum_univ_one]
      simp only [Fin.val_zero, Nat.not_lt_zero, ↓reduceIte, hg1, one_mul, one_pow, Nat.cast_zero,
        zero_div, Real.rpow_zero, h0, hX1_0, hr1_0, add_zero, hβ0_val]
      have hsq' := pow_le_pow_left₀ hbase_nn
        (show σ + (rN * dPhiHat + dTheta * L * normX0) ≤
          σ + (dPhiHat * rMax + dTheta * L * normX0) by nlinarith) 2
      linarith
    | succ k =>
      have hz_last := zero_rpow_half_of_pos (Nat.succ_pos k)
      have hβ1_ge : σ + (rN * dPhiHat + dTheta * L * normX0) ≤ βSeq (0 : Fin (k + 1)).succ := by
        have hl := hlow ⟨0, Nat.succ_pos k⟩
        rw [show (⟨0, Nat.succ_pos k⟩ : Fin (k + 1)).castSucc = 0 from rfl, h0] at hl
        simp only [zero_mul, zero_add, Real.sqrt_sq hσ, Nat.cast_zero, zero_div,
          Real.rpow_zero, one_mul] at hl; exact hl
      have hβ_succ_ge : ∀ m : Fin (k + 1), σ ≤ βSeq m.succ := fun m ↦ by
        have hl := hlow m; simp only [zero_mul, zero_add, Real.sqrt_sq hσ] at hl
        have hnn := mul_nonneg (Real.rpow_nonneg le_rfl ((m.1 : ℝ) / 2))
          (add_nonneg (mul_nonneg hrN hdPhi) (mul_nonneg (mul_nonneg hdTheta hL) hX0))
        linarith
      have hβ'_succ_eq : ∀ m : Fin (k + 1), βSeq' m.succ = σ := fun m ↦ by
        rw [hlow' m, zero_mul, zero_add, Real.sqrt_sq hσ, hX1_0, hr1_0]; ring
      have hcost0_ge : (normX0 + rN + βN) ^ 2 +
          (σ + (rN * dPhiHat + dTheta * L * normX0)) ^ 2 + (k : ℝ) * σ ^ 2 ≤
          termCostSeqSq 0 (k + 1) normX0 rN βSeq := by
        rw [termCostSeqSq_def, Fin.sum_univ_succ, Fin.sum_univ_succ]
        simp only [Fin.val_zero, Nat.zero_lt_succ, ↓reduceIte, Nat.cast_zero, zero_div,
          Real.rpow_zero, one_mul, h0, Fin.val_succ, zero_rpow_half_of_pos (Nat.succ_pos _),
          zero_mul, zero_add, hg1, ite_self]
        have h1_term := pow_le_pow_left₀ hbase_nn hβ1_ge 2
        have hrest : (k : ℝ) * σ ^ 2 ≤ ∑ m : Fin k, (βSeq m.succ.succ) ^ 2 := by
          rw [show (k : ℝ) * σ ^ 2 = ∑ _m : Fin k, σ ^ 2 by simp [Finset.sum_const, nsmul_eq_mul]]
          exact Finset.sum_le_sum fun m _ ↦ pow_le_pow_left₀ hσ (hβ_succ_ge m.succ) 2
        linarith
      have hcost1_eq : termCostSeqSq 0 (k + 1) normX1 rN1 βSeq' =
          (σ + (rN * dPhiHat + dTheta * L * normX0)) ^ 2 + ((k + 1 : ℕ) : ℝ) * σ ^ 2 := by
        rw [termCostSeqSq_def, Fin.sum_univ_succ]
        simp only [Fin.val_zero, Nat.zero_lt_succ, ↓reduceIte, Nat.cast_zero, zero_div,
          Real.rpow_zero, one_mul, hX1_0, hr1_0, add_zero, hβ0_val, Fin.val_succ,
          zero_rpow_half_of_pos (Nat.succ_pos _), hβ'_succ_eq, zero_mul, zero_add, hg1, ite_self,
          Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      have hcorr_ge_σ : σ ^ 2 ≤
          (termSigmaHatCorr 0 σ dPhiHat dTheta L (k + 1) normX0 rMax) ^ 2 := by
        rw [termSigmaHatCorr_def, hz_last]
        simp only [hg1, one_pow, one_mul, zero_mul, add_zero, le_rfl]
      have hcast : ((k + 1 : ℕ) : ℝ) * σ ^ 2 = (k : ℝ) * σ ^ 2 + σ ^ 2 := by push_cast; ring
      linarith

/-- Theorem 1, Case (ii) (`thm:feasibility`): inter-step warm-start shift from the final
iteration of time `t` to iteration `i = 1` of time `t + 1`. -/
theorem theorem1_inter_step_feasibility {nx nu np ν1 νθ νw νhat mX mU mV mS : Type*}
    [Fintype nx] [Nonempty nx] [DecidableEq nx] [Fintype nu] [Fintype ν1] [Nonempty ν1]
    [Fintype νw] [Nonempty νw] [Fintype νhat] [Nonempty νhat] {N Nhat : ℕ} (hN : 0 < N)
    (f : (nx → ℝ) → (nu → ℝ) → (np → ℝ) → (nx → ℝ))
    {V Q : Matrix nx nx ℝ} {R : Matrix nu nu ℝ} (K : Matrix nu nx ℝ)
    (hV : V.PosDef) (hQ : Q.PosSemidef) (hR : R.PosSemidef)
    (hVQ : (V - augStateCost Q R K).PosSemidef)
    (E_X : Matrix mX nx ℝ) (h_X : mX → ℝ) (G_U : Matrix mU nu ℝ) (h_U : mU → ℝ)
    (H_V : Matrix mV nu ℝ) (h_V : mV → ℝ) (H_S : Matrix mS nx ℝ) (h_S : mS → ℝ)
    (wVerts : νw → nx → ℝ) (PhiHat : νhat → Matrix nx nx ℝ)
    {σ lamHat dPhiHat dTheta L rhoHat rMax : ℝ}
    (hσ : 0 < σ) (hwVerts : ∀ r, quadNormSq V (wVerts r) < σ ^ 2)
    (hlam0 : 0 ≤ lamHat) (hlam1 : lamHat < 1)
    (hdPhi : 0 ≤ dPhiHat) (hdTheta : 0 ≤ dTheta) (hL : 0 ≤ L)
    (hdPhi_eq : dPhiHat = ldiQuadDiam V PhiHat)
    (hLMI_hat : ∀ l : νhat, ∀ r : νw,
      (tubeBlockLMI V (PhiHat l) 0 (wVerts r) σ lamHat).PosSemidef)
    (hPhiHat_bound : ∀ l : νhat, ∀ y : nx → ℝ,
      quadNormSq V (PhiHat l *ᵥ y) ≤ lamHat * quadNormSq V y)
    {xp_t xp_next wt : nx → ℝ} {θ0 θ : np → ℝ}
    {x0 : Fin (N + 2) → nx → ℝ} {v0 : Fin (N + 1) → nu → ℝ}
    {Φ : Fin (N + 1) → Matrix nx nx ℝ} {B : Fin (N + 1) → Matrix nx nu ℝ}
    {C : Fin (N + 1) → ν1 → Matrix nx nx ℝ} {D : Fin (N + 1) → ν1 → Matrix nx nu ℝ}
    {δ0Vert : Fin (N + 1) → νθ → nx → ℝ} {lam : Fin (N + 1) → ℝ}
    {plan : TubePlan nx nu N Nhat}
    (hfeas : SubproblemFeasible xp_t x0 v0 Φ B C D δ0Vert lam E_X h_X G_U h_U H_V h_V H_S h_S
      V Q R K σ lamHat dPhiHat dTheta L rhoHat plan)
    (hx0_succ : ∀ k : Fin (N + 1),
      x0 k.succ = prestabilizedDynamics f K (x0 k.castSucc) (v0 k) θ0)
    (hrMax : quadNorm V (plan.z (Fin.last N)) ≤ rMax)
    (hhor : termHorizonCond lamHat σ dPhiHat dTheta L rhoHat Nhat
      (quadNorm V (x0 (Fin.last N).castSucc)))
    (hx0N_ldi : x0 (Fin.last N).succ ∈
      convexHull ℝ (Set.range fun l ↦ PhiHat l *ᵥ x0 (Fin.last N).castSucc))
    (hzN_ldi : Φ (Fin.last N) *ᵥ plan.z (Fin.last N) ∈
      convexHull ℝ (Set.range fun l ↦ PhiHat l *ᵥ plan.z (Fin.last N)))
    (hEX_rho : ∀ i, 0 < quadNorm V⁻¹ (E_X i)) (hEX_rad : ∀ i, rhoHat ≤ h_X i / quadNorm V⁻¹ (E_X i))
    (hGU_rho : ∀ i, 0 < quadNorm V⁻¹ ((G_U * K) i))
    (hGU_rad : ∀ i, rhoHat ≤ h_U i / quadNorm V⁻¹ ((G_U * K) i))
    (hHV_zero : ∀ i, 0 ≤ h_V i)
    (hHS_rho : ∀ i, 0 < quadNorm V⁻¹ (H_S i)) (hHS_rad : ∀ i, rhoHat ≤ h_S i / quadNorm V⁻¹ (H_S i))
    (hxp_next : xp_next = prestabilizedDynamics f K xp_t (v0 0 + plan.v ⟨0, hN⟩) θ + wt)
    (hlam0_rate : tubeContractionRate V (Φ 0) (C 0) wVerts σ ≤ lam 0)
    (hwt_mem : wt ∈ convexHull ℝ (Set.range wVerts))
    (hδ0_0_mem : zeroOrderError f K (x0 0) (v0 0) θ0 θ ∈ convexHull ℝ (Set.range (δ0Vert 0)))
    (hδ1_0_mem : ∃ α : ν1 → ℝ, (∀ j, 0 ≤ α j) ∧ (∑ j, α j = 1) ∧
      firstOrderError f K (Φ 0) (B 0) (x0 0) (v0 0) θ (xp_t - x0 0) (plan.v ⟨0, hN⟩) =
        ∑ j, α j • (C 0 j *ᵥ (plan.z 0 + (xp_t - (x0 0 + plan.z 0))) +
          D 0 j *ᵥ plan.v ⟨0, hN⟩))
    {x0_next : Fin (N + 2) → nx → ℝ} {v0_next : Fin (N + 1) → nu → ℝ}
    {Φ_next : Fin (N + 1) → Matrix nx nx ℝ} {B_next : Fin (N + 1) → Matrix nx nu ℝ}
    {C_next : Fin (N + 1) → ν1 → Matrix nx nx ℝ} {D_next : Fin (N + 1) → ν1 → Matrix nx nu ℝ}
    {δ0Vert_next : Fin (N + 1) → νθ → nx → ℝ} {lam_next : Fin (N + 1) → ℝ}
    (hx0_next_le : ∀ k : Fin (N + 1), x0_next k.castSucc = x0 k.succ)
    (hv0_next_le : ∀ k : Fin N, v0_next k.castSucc =
      if hk : k.1 + 1 < N then v0 ⟨k.1 + 1, Nat.lt_succ_of_lt hk⟩ else 0)
    (hlin_shift : ∀ (k : Fin N) (hk : k.1 + 1 < N),
      let m : Fin N := ⟨k.1 + 1, hk⟩
      Φ_next k.castSucc = Φ m.castSucc ∧
      B_next k.castSucc = B m.castSucc ∧
      C_next k.castSucc = C m.castSucc ∧
      D_next k.castSucc = D m.castSucc ∧
      δ0Vert_next k.castSucc = δ0Vert m.castSucc ∧
      lam_next k.castSucc = lam m.castSucc)
    (hshift_term : ∀ k : Fin N, ¬ (k.1 + 1 < N) →
      Φ_next k.castSucc = Φ (Fin.last N) ∧
      lam_next k.castSucc ≤ tubeContractionRate V (Φ (Fin.last N)) (C_next k.castSucc) wVerts σ ∧
      Φ (Fin.last N) ∈ convexHull ℝ (Set.range PhiHat) ∧
      (∀ j : ν1, Φ (Fin.last N) + C_next k.castSucc j ∈ convexHull ℝ (Set.range PhiHat)) ∧
      (∀ q : νθ, quadNorm V (δ0Vert_next k.castSucc q) ≤
        dTheta * L * quadNorm V (x0 (Fin.last N).castSucc))) :
    let plan_next := shiftTubePlan V Q R K lamHat σ dPhiHat dTheta L x0 Φ plan
    SubproblemFeasible xp_next x0_next v0_next Φ_next B_next C_next D_next δ0Vert_next lam_next
        E_X h_X G_U h_U H_V h_V H_S h_S V Q R K σ lamHat dPhiHat dTheta L rhoHat plan_next ∧
      planObjective plan_next ≤ planObjective plan -
        (quadNormSq Q xp_t + quadNormSq R (K *ᵥ xp_t + v0 0 + plan.v ⟨0, hN⟩) -
          (termSigmaHatCorr lamHat σ dPhiHat dTheta L Nhat
            (quadNorm V (x0 (Fin.last N).castSucc)) rMax) ^ 2) := by
  rcases hfeas with ⟨hz_dyn, hβ_nn, hβ_dyn, hl_stage, hEX, hGU, hHV, hHS, hinit,
    hβT0, hβT_low, hβT_high, hβN_ub, hlN_nn, hlN_bound⟩
  let x0N := x0 (Fin.last N).castSucc; let zN := plan.z (Fin.last N)
  let βN := plan.β (Fin.last N); let x0N1 := x0 (Fin.last N).succ
  let zN1 := Φ (Fin.last N) *ᵥ zN
  let βN1 := Real.sqrt (lamHat * βN ^ 2 + σ ^ 2) +
    quadNorm V zN * dPhiHat + dTheta * L * quadNorm V x0N
  let c0 := quadNorm V zN * dPhiHat + dTheta * L * quadNorm V x0N
  let c1 := quadNorm V zN1 * dPhiHat + dTheta * L * quadNorm V x0N1
  have hx0N_nn := quadNorm_nonneg V x0N; have hzN_nn := quadNorm_nonneg V zN
  have hx0N1_nn := quadNorm_nonneg V x0N1; have hzN1_nn := quadNorm_nonneg V zN1
  have hβN_nn : 0 ≤ βN := hβ_nn (Fin.last N)
  have hβN1_nn : 0 ≤ βN1 := add_nonneg (add_nonneg (Real.sqrt_nonneg _) (mul_nonneg hzN_nn hdPhi))
    (mul_nonneg (mul_nonneg hdTheta hL) hx0N_nn)
  have hc0_nn : 0 ≤ c0 :=
    add_nonneg (mul_nonneg hzN_nn hdPhi) (mul_nonneg (mul_nonneg hdTheta hL) hx0N_nn)
  have hc1_nn : 0 ≤ c1 :=
    add_nonneg (mul_nonneg hzN1_nn hdPhi) (mul_nonneg (mul_nonneg hdTheta hL) hx0N1_nn)
  have h_ldi_le : ∀ {u u' : nx → ℝ}, u' ∈ convexHull ℝ (Set.range fun l ↦ PhiHat l *ᵥ u) →
      quadNorm V u' ≤ Real.sqrt lamHat * quadNorm V u := fun {u u'} hu ↦ by
    have hconv : Convex ℝ {w : nx → ℝ | quadNormSq V w ≤ lamHat * quadNormSq V u} := by
      simpa using (quadNormSq_convex hV.posSemidef).convex_le (lamHat * quadNormSq V u)
    have hsq : quadNormSq V u' ≤ lamHat * quadNormSq V u :=
      convexHull_min (by rintro _ ⟨l, rfl⟩; exact hPhiHat_bound l u) hconv hu
    rw [quadNorm_def, quadNorm_def, ← Real.sqrt_mul hlam0]; exact Real.sqrt_le_sqrt hsq
  have hx0N1_le := h_ldi_le hx0N_ldi; have hzN1_le := h_ldi_le hzN_ldi
  have hin_next := (lemma4_termset_invariant hlam0 hlam1 hσ.le hdPhi hdTheta hL hx0N_nn
    ⟨hzN_nn, hβN_nn, hβN_ub, plan.βTerm, hβT0, hβT_low, hβT_high⟩
    hhor hx0N1_nn hx0N1_le hzN1_nn hzN1_le rfl).2
  dsimp only
  set plan_next := shiftTubePlan V Q R K lamHat σ dPhiHat dTheta L x0 Φ plan
  have hplan_v_lt : ∀ (k : Fin N) (hk : k.1 + 1 < N), plan_next.v k = plan.v ⟨k.1 + 1, hk⟩ :=
    fun k hk ↦ by simp [plan_next, shiftTubePlan_def, hk]
  have hplan_v_end : ∀ k : Fin N, ¬ (k.1 + 1 < N) → plan_next.v k = 0 :=
    fun k hk ↦ by simp [plan_next, shiftTubePlan_def, hk]
  have hplan_z_lt : ∀ k : Fin N, plan_next.z k.castSucc = plan.z k.succ := fun k ↦ by
    simp [plan_next, shiftTubePlan_def, k.2]; rfl
  have hplan_β_lt : ∀ k : Fin N, plan_next.β k.castSucc = plan.β k.succ := fun k ↦ by
    simp [plan_next, shiftTubePlan_def, k.2]; rfl
  have hplan_β_last : plan_next.β (Fin.last N) = βN1 := by
    simp [plan_next, shiftTubePlan_def, βN1, x0N, zN, βN]
  have hl_last_nn : 0 ≤ plan_next.l (Fin.last N) := by
    simp only [plan_next, shiftTubePlan_def, Fin.val_last, add_lt_iff_neg_left, not_lt_zero,
      ↓reduceDIte, lt_self_iff_false]; exact Real.sqrt_nonneg _
  have hx_cast : ∀ (k : Fin N) (hk : k.1 + 1 < N),
      x0_next k.castSucc.castSucc = x0 (⟨k.1 + 1, hk⟩ : Fin N).castSucc.castSucc := fun k _ ↦ by
    rw [hx0_next_le k.castSucc]; rfl
  have hx_end : ∀ (k : Fin N), ¬ (k.1 + 1 < N) → x0_next k.castSucc.castSucc = x0N := fun k hk ↦ by
    rw [hx0_next_le k.castSucc]
    exact congr_arg x0
      (Fin.ext (by simp only [Fin.val_succ, Fin.val_castSucc, Fin.val_last]; omega))
  have hl_last_le :
      Real.sqrt (termCostSeqSq lamHat Nhat (quadNorm V (x0_next (Fin.last N).castSucc))
        (quadNorm V (plan_next.z (Fin.last N))) plan_next.βTerm) ≤
        plan_next.l (Fin.last N) := by
    simp [plan_next, shiftTubePlan_def, hx0_next_le]
  have hfeas_next : SubproblemFeasible xp_next x0_next v0_next Φ_next B_next C_next D_next
      δ0Vert_next lam_next E_X h_X G_U h_U H_V h_V H_S h_S
      V Q R K σ lamHat dPhiHat dTheta L rhoHat plan_next := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hl_last_nn, hl_last_le⟩
    · intro k; rw [hplan_z_lt k]
      by_cases hk : k.1 + 1 < N
      · let m : Fin N := ⟨k.1 + 1, hk⟩
        obtain ⟨hΦ_eq, hB_eq, _, _, _, _⟩ := hlin_shift k hk
        rw [show plan_next.z k.succ = plan.z m.succ by simp [plan_next, shiftTubePlan_def, hk, m],
          hplan_v_lt k hk, hΦ_eq, hB_eq, show k.succ = m.castSucc from rfl]
        exact hz_dyn m
      · rw [hplan_v_end k hk, Matrix.mulVec_zero, add_zero,
          show plan_next.z k.succ = zN1 by simp [plan_next, shiftTubePlan_def, hk, zN1, zN],
          show k.succ = Fin.last N from Fin.ext (by simp only [Fin.val_succ, Fin.val_last]; omega),
          (hshift_term k hk).1]
    · intro k; by_cases hk : k.1 < N
      · simp [plan_next, shiftTubePlan_def, hk, hβ_nn]
      · simp [plan_next, shiftTubePlan_def, hk, hβN1_nn, βN1, x0N, zN, βN]
    · intro k j q; rw [hplan_β_lt k, hplan_z_lt k]
      by_cases hk : k.1 + 1 < N
      · let m : Fin N := ⟨k.1 + 1, hk⟩
        obtain ⟨_, _, hC_eq, hD_eq, hδ0_eq, hlam_eq⟩ := hlin_shift k hk
        rw [show plan_next.β k.succ = plan.β m.succ by simp [plan_next, shiftTubePlan_def, hk, m],
          hplan_v_lt k hk, hC_eq, hD_eq, hδ0_eq, hlam_eq, show k.succ = m.castSucc from rfl]
        exact hβ_dyn m j q
      · rw [hplan_v_end k hk, Matrix.mulVec_zero, add_zero,
          show plan_next.β k.succ = βN1 by
            simp [plan_next, shiftTubePlan_def, hk, βN1, x0N, zN, βN],
          show k.succ = Fin.last N from Fin.ext (by simp only [Fin.val_succ, Fin.val_last]; omega)]
        obtain ⟨hΦ_eq, hlam_le, hΦ_hull, hΦC_hull, hδ0_bd⟩ := hshift_term k hk
        have hrt := Real.sqrt_le_sqrt (add_le_add
          (mul_le_mul_of_nonneg_right hlam_le (sq_nonneg βN)) (le_refl (σ ^ 2)))
        have hlem6 := (lemma6_beta_dynamics_term_bound hV (Φ (Fin.last N)) (C_next k.castSucc)
          (δ0Vert_next k.castSucc) wVerts PhiHat hσ hwVerts hlam0 hβN_nn hLMI_hat
          hΦ_hull hΦC_hull zN x0N hδ0_bd hdPhi_eq).2 j q
        dsimp only [βN1, x0N, zN, βN] at hrt hlem6 ⊢; linarith
    · intro k; rw [hplan_z_lt k, hplan_β_lt k]
      by_cases hk : k.1 + 1 < N
      · let m : Fin N := ⟨k.1 + 1, hk⟩
        have hm_cast : m.castSucc = k.succ := rfl
        rw [hx_cast k hk, hplan_v_lt k hk]
        simp only [hv0_next_le k, Fin.val_castSucc, hk, ↓reduceDIte, plan_next, shiftTubePlan_def]
        rw [← hm_cast]
        exact hl_stage m
      · rw [hplan_v_end k hk, hx_end k hk,
          show k.succ = Fin.last N from Fin.ext (by simp only [Fin.val_succ, Fin.val_last]; omega)]
        simp only [hv0_next_le k, Fin.val_castSucc, hk, k.2, ↓reduceDIte, plan_next,
          shiftTubePlan_def, x0N, le_rfl]
    · intro k i; rw [hplan_z_lt k, hplan_β_lt k]
      by_cases hk : k.1 + 1 < N
      · rw [hx_cast k hk]; exact hEX ⟨k.1 + 1, hk⟩ i
      · rw [hx_end k hk,
          show k.succ = Fin.last N from Fin.ext (by simp only [Fin.val_succ, Fin.val_last]; omega)]
        exact polyhedron_ball_row_le hV E_X h_X hEX_rho hEX_rad hβN_nn
          (by linarith [quadNorm_add_le hV.posSemidef x0N zN, hβN_ub]) i
    · intro k i; rw [hplan_z_lt k, hplan_β_lt k]
      by_cases hk : k.1 + 1 < N
      · rw [hx_cast k hk, hplan_v_lt k hk, show k.succ = (⟨k.1 + 1, hk⟩ : Fin N).castSucc from rfl]
        simp only [hv0_next_le k, hk, ↓reduceDIte]
        exact hGU ⟨k.1 + 1, hk⟩ i
      · rw [hplan_v_end k hk, add_zero, hx_end k hk,
          show k.succ = Fin.last N from Fin.ext (by simp only [Fin.val_succ, Fin.val_last]; omega)]
        simp only [hv0_next_le k, hk, ↓reduceDIte, add_zero]
        simpa only [Matrix.mulVec_mulVec] using
          polyhedron_ball_row_le hV (G_U * K) h_U hGU_rho hGU_rad hβN_nn
            (by linarith [quadNorm_add_le hV.posSemidef x0N zN, hβN_ub]) i
    · intro k i
      by_cases hk : k.1 + 1 < N
      · rw [hplan_v_lt k hk]; simp only [hv0_next_le k, hk, ↓reduceDIte]
        exact hHV ⟨k.1 + 1, hk⟩ i
      · rw [hplan_v_end k hk, add_zero]
        simp only [hv0_next_le k, hk, ↓reduceDIte, Matrix.mulVec_zero, Pi.zero_apply]
        exact hHV_zero i
    · intro k i; rw [hplan_z_lt k, hplan_β_lt k]
      by_cases hk : k.1 + 1 < N
      · exact hHS ⟨k.1 + 1, hk⟩ i
      · rw [show k.succ = Fin.last N from
          Fin.ext (by simp only [Fin.val_succ, Fin.val_last]; omega)]
        exact polyhedron_ball_row_le hV H_S h_S hHS_rho hHS_rad hβN_nn (by linarith) i
    · let k₀ : Fin N := ⟨0, hN⟩
      have hk₀_cast : k₀.castSucc = 0 := rfl
      have hzr : plan_next.z 0 = plan.z k₀.succ := by simpa [hk₀_cast] using hplan_z_lt k₀
      have hβr : plan_next.β 0 = plan.β k₀.succ := by simpa [hk₀_cast] using hplan_β_lt k₀
      rw [show (0 : Fin (N + 2)) = (0 : Fin (N + 1)).castSucc from rfl, hx0_next_le 0, hzr, hβr]
      set e0 := xp_t - (x0 0 + plan.z 0)
      have he0_norm : quadNorm V e0 ≤ plan.β 0 := by
        rw [show e0 = -(x0 0 + plan.z 0 - xp_t) by dsimp [e0]; abel, quadNorm_neg]; exact hinit
      have he0_mem := (mem_scaledEllipsoid_sq_iff hV.posSemidef (hβ_nn 0) e0).mpr he0_norm
      have hs0 : xp_t - x0 0 = plan.z 0 + e0 := by dsimp [e0]; abel
      have hx0_0_eq : prestabilizedDynamics f K (x0 0) (v0 0) θ0 = x0 (0 : Fin (N + 1)).succ :=
        (hx0_succ 0).symm
      have herr_eq : xp_next - (x0 (0 : Fin (N + 1)).succ + plan.z k₀.succ) =
          Φ 0 *ᵥ e0 + wt + zeroOrderError f K (x0 0) (v0 0) θ0 θ +
            firstOrderError f K (Φ 0) (B 0) (x0 0) (v0 0) θ (xp_t - x0 0) (plan.v k₀) := by
        rw [hxp_next, hs0, show xp_t = x0 0 + (plan.z 0 + e0) by dsimp [e0]; abel,
          taylor_expansion_eq f K (Φ 0) (B 0) (x0 0) (v0 0) θ0 θ (plan.z 0 + e0) (plan.v k₀) wt,
          hx0_0_eq, hz_dyn k₀, hk₀_cast, Matrix.mulVec_add]; abel
      obtain ⟨α, hα0, hα1, hδ1_eq⟩ := hδ1_0_mem
      have hvert0 : ∀ (j : ν1) (q : νθ) (r : νw), ∀ e ∈ scaledEllipsoid V ((plan.β 0) ^ 2),
          quadNorm V (C 0 j *ᵥ plan.z 0 + D 0 j *ᵥ plan.v k₀ + δ0Vert 0 q) +
            quadNorm V ((Φ 0 + C 0 j) *ᵥ e + wVerts r) ≤ plan.β k₀.succ := by
        intro j q r e he
        refine lemma1_beta_mode1_dynamics hV (Φ 0) (C 0) (D 0) (plan.z 0) (plan.v k₀)
          (δ0Vert 0) hσ hwVerts (hβ_nn 0) he j q r ?_
        have hrt := Real.sqrt_le_sqrt (add_le_add
          (mul_le_mul_of_nonneg_right hlam0_rate (sq_nonneg (plan.β 0))) (le_refl (σ ^ 2)))
        have hb0 : Real.sqrt (lam 0 * (plan.β 0) ^ 2 + σ ^ 2) +
            quadNorm V (C 0 j *ᵥ plan.z 0 + D 0 j *ᵥ plan.v k₀ + δ0Vert 0 q) ≤
            plan.β k₀.succ := by have h := hβ_dyn k₀ j q; rwa [hk₀_cast] at h
        linarith
      have htube := tube_membership_step hV (Φ 0) (C 0) (D 0) (plan.z 0) (plan.v k₀)
        (δ0Vert 0) wVerts (hβ_nn k₀.succ) hvert0
        he0_mem hwt_mem hδ0_0_mem α hα0 hα1 (by simpa [hs0] using hδ1_eq)
      rw [← hs0, ← herr_eq] at htube
      have hnorm_sub := (mem_scaledEllipsoid_sq_iff hV.posSemidef (hβ_nn k₀.succ) _).mp htube
      rw [show x0 (0 : Fin (N + 1)).succ + plan.z k₀.succ - xp_next =
        -(xp_next - (x0 (0 : Fin (N + 1)).succ + plan.z k₀.succ)) by abel, quadNorm_neg]
      exact hnorm_sub
    · rw [hplan_β_last]; rfl
    · intro m
      rw [show plan_next.z (Fin.last N) = zN1 by simp [plan_next, shiftTubePlan_def, zN1, zN],
        hx0_next_le (Fin.last N)]; exact le_rfl
    · rcases hin_next with ⟨_, _, _, βSeq', h0', hlow', hhigh'⟩
      rw [show plan_next.z (Fin.last N) = zN1 by simp [plan_next, shiftTubePlan_def, zN1, zN],
        hx0_next_le (Fin.last N)]
      intro m
      have hrec_le : shiftBetaRec lamHat σ c1 βN1 (m.1 + 1) ≤ βSeq' m.succ := by
        have h1 := betaSeq_le_of_rec hlam0 hc1_nn (by rwa [h0']) hlow' (m.1 + 1) m.2
        rw [h0'] at h1; dsimp only [βN1, x0N, zN, βN] at *; exact h1
      have hm_val : plan_next.βTerm m.succ = shiftBetaRec lamHat σ c1 βN1 (m.1 + 1) := rfl
      linarith [hhigh' m]
    · rw [hplan_β_last,
        show plan_next.z (Fin.last N) = zN1 by simp [plan_next, shiftTubePlan_def, zN1, zN],
        hx0_next_le (Fin.last N)]
      exact hin_next.2.2.1
  refine ⟨hfeas_next, ?_⟩
  let k₀ : Fin N := ⟨0, hN⟩
  have he0_mem : xp_t - (x0 0 + plan.z 0) ∈ scaledEllipsoid V ((plan.β 0) ^ 2) := by
    refine (mem_scaledEllipsoid_sq_iff hV.posSemidef (hβ_nn 0) _).mpr ?_
    rw [show xp_t - (x0 0 + plan.z 0) = -(x0 0 + plan.z 0 - xp_t) by abel, quadNorm_neg]
    exact hinit
  have hstage0_le :
      quadNormSq Q xp_t + quadNormSq R (K *ᵥ xp_t + v0 0 + plan.v k₀) ≤ (plan.l 0) ^ 2 := by
    have h1 := stageCost_le_stageCostUpperBound hV hQ hR K (x0 0) (v0 0) (plan.z 0)
      (plan.v k₀) (hβ_nn 0) he0_mem (hl_stage k₀)
    rwa [← show xp_t = x0 0 + plan.z 0 + (xp_t - (x0 0 + plan.z 0)) by abel] at h1
  let βSeq0 : Fin (Nhat + 1) → ℝ := fun m ↦ shiftBetaRec lamHat σ c0 βN m.1
  have hβSeq0_le : ∀ m : Fin (Nhat + 1), βSeq0 m ≤ plan.βTerm m := fun m ↦ by
    have h1 := betaSeq_le_of_rec hlam0 hc0_nn (by rwa [hβT0]) hβT_low m.1
      (Nat.lt_succ_iff.mp m.isLt)
    simpa [βSeq0, hβT0, βN, c0, x0N, zN] using h1
  have hterm_mono : termCostSeqSq lamHat Nhat (quadNorm V x0N) (quadNorm V zN) βSeq0 ≤
      (plan.l (Fin.last N)) ^ 2 := by
    refine (termCostSeqSq_mono_beta hlam0 hx0N_nn hzN_nn
      (fun m ↦ shiftBetaRec_nonneg (σ := σ) hlam0 hc0_nn hβN_nn m.1) hβSeq0_le).trans ?_
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hlN_bound 2
    rwa [Real.sq_sqrt termCostSeqSq_nonneg] at hsq
  have hterm_step := termCostSeqSq_step_bound (βSeq := βSeq0) (βSeq' := plan_next.βTerm)
    hlam0 hlam1 hσ.le hdPhi hdTheta hL hx0N_nn hzN_nn hrMax hβN_nn rfl
    (fun _ ↦ le_rfl) hx0N1_nn hx0N1_le hzN1_nn hzN1_le rfl (fun _ ↦ rfl) hV hVQ le_rfl le_rfl
  obtain ⟨M, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
  have hobj_old : planObjective plan =
      (plan.l 0) ^ 2 + (∑ j : Fin M, (plan.l j.castSucc.succ) ^ 2) +
        (plan.l (Fin.last (M + 1))) ^ 2 := by
    rw [planObjective_def, Fin.sum_univ_castSucc, Fin.sum_univ_succ]
    simp only [Fin.castSucc_zero, Fin.castSucc_succ]
  have hobj_new : planObjective plan_next =
      (∑ j : Fin M, (plan.l j.castSucc.succ) ^ 2) +
        (quadNorm (augStateCost Q R K) (x0N + zN) +
          βN * Real.sqrt (invQuadNormSq V (augStateCost Q R K))) ^ 2 +
        termCostSeqSq lamHat Nhat (quadNorm V x0N1) (quadNorm V zN1) plan_next.βTerm := by
    rw [planObjective_def, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
    have hsum_mid : (∑ j : Fin M, (plan_next.l j.castSucc.castSucc) ^ 2) =
        ∑ j : Fin M, (plan.l j.castSucc.succ) ^ 2 :=
      Finset.sum_congr rfl fun j _ ↦ by simp [plan_next, shiftTubePlan_def]; rfl
    have hpenult : (plan_next.l (Fin.last M).castSucc) ^ 2 =
        (quadNorm (augStateCost Q R K) (x0N + zN) +
          βN * Real.sqrt (invQuadNormSq V (augStateCost Q R K))) ^ 2 := by
      have hst : stageCostUpperBound V Q R K x0N 0 zN 0 βN =
          quadNorm (augStateCost Q R K) (x0N + zN) +
            βN * Real.sqrt (invQuadNormSq V (augStateCost Q R K)) := by
        rw [stageCostUpperBound_def, quadNorm_def, quadNormSq_augStateCost, augStateCost_def]; simp
      simp [plan_next, shiftTubePlan_def, x0N, zN, βN, hst]
    have hlast_eq : (plan_next.l (Fin.last (M + 1))) ^ 2 =
        termCostSeqSq lamHat Nhat (quadNorm V x0N1) (quadNorm V zN1) plan_next.βTerm := by
      have hl_val : plan_next.l (Fin.last (M + 1)) =
          Real.sqrt (termCostSeqSq lamHat Nhat (quadNorm V x0N1) (quadNorm V zN1)
            plan_next.βTerm) := by simp [plan_next, shiftTubePlan_def, x0N1, zN1]; rfl
      rw [hl_val, Real.sq_sqrt termCostSeqSq_nonneg]
    rw [hsum_mid, hpenult, hlast_eq]
  rw [hobj_new, hobj_old]
  dsimp only [x0N, zN, βN, k₀] at hstage0_le hterm_mono hterm_step ⊢
  linarith

/-- Theorem 1 (`thm:feasibility`): inductive recursive feasibility across all time steps `t : ℕ`
and all algorithm iterations `i : ℕ` from `t = 0` feasibility, closed-loop plant dynamics `(1)`,
intra-step acceptance, and warm-start shifting `shiftTubePlan` at `(t + 1, 0)`. -/
theorem theorem1_recursive_feasibility {nx nu np ν1 νθ νw νhat mX mU mV mS : Type*}
    [Fintype nx] [Nonempty nx] [DecidableEq nx] [Fintype nu] [Fintype ν1] [Nonempty ν1]
    [Fintype νw] [Nonempty νw] [Fintype νhat] [Nonempty νhat] {N Nhat : ℕ} (hN : 0 < N)
    (f : (nx → ℝ) → (nu → ℝ) → (np → ℝ) → (nx → ℝ))
    {V Q : Matrix nx nx ℝ} {R : Matrix nu nu ℝ} (K : Matrix nu nx ℝ)
    (hV : V.PosDef) (hQ : Q.PosSemidef) (hR : R.PosSemidef)
    (hVQ : (V - augStateCost Q R K).PosSemidef)
    (E_X : Matrix mX nx ℝ) (h_X : mX → ℝ) (G_U : Matrix mU nu ℝ) (h_U : mU → ℝ)
    (H_V : Matrix mV nu ℝ) (h_V : mV → ℝ) (H_S : Matrix mS nx ℝ) (h_S : mS → ℝ)
    (wVerts : νw → nx → ℝ) (PhiHat : νhat → Matrix nx nx ℝ)
    {σ lamHat dPhiHat dTheta L rhoHat : ℝ}
    (hσ : 0 < σ) (hwVerts : ∀ r, quadNormSq V (wVerts r) < σ ^ 2)
    (hlam0 : 0 ≤ lamHat) (hlam1 : lamHat < 1)
    (hdPhi : 0 ≤ dPhiHat) (hdTheta : 0 ≤ dTheta) (hL : 0 ≤ L)
    (hdPhi_eq : dPhiHat = ldiQuadDiam V PhiHat)
    (hLMI_hat : ∀ l : νhat, ∀ r : νw,
      (tubeBlockLMI V (PhiHat l) 0 (wVerts r) σ lamHat).PosSemidef)
    (hPhiHat_bound : ∀ l : νhat, ∀ y : nx → ℝ,
      quadNormSq V (PhiHat l *ᵥ y) ≤ lamHat * quadNormSq V y)
    (hEX_rho : ∀ i, 0 < quadNorm V⁻¹ (E_X i)) (hEX_rad : ∀ i, rhoHat ≤ h_X i / quadNorm V⁻¹ (E_X i))
    (hGU_rho : ∀ i, 0 < quadNorm V⁻¹ ((G_U * K) i))
    (hGU_rad : ∀ i, rhoHat ≤ h_U i / quadNorm V⁻¹ ((G_U * K) i))
    (hHV_zero : ∀ i, 0 ≤ h_V i)
    (hHS_rho : ∀ i, 0 < quadNorm V⁻¹ (H_S i)) (hHS_rad : ∀ i, rhoHat ≤ h_S i / quadNorm V⁻¹ (H_S i))
    (maxIter : ℕ → ℕ) (xp : ℕ → nx → ℝ) (u : ℕ → nu → ℝ) (w : ℕ → nx → ℝ)
    (θ0 : ℕ → np → ℝ) (θ : np → ℝ) (rMax : ℕ → ℝ)
    (x0 : ℕ → ℕ → Fin (N + 2) → nx → ℝ) (v0 : ℕ → ℕ → Fin (N + 1) → nu → ℝ)
    (Φ : ℕ → ℕ → Fin (N + 1) → Matrix nx nx ℝ) (B : ℕ → ℕ → Fin (N + 1) → Matrix nx nu ℝ)
    (C : ℕ → ℕ → Fin (N + 1) → ν1 → Matrix nx nx ℝ)
    (D : ℕ → ℕ → Fin (N + 1) → ν1 → Matrix nx nu ℝ)
    (δ0Vert : ℕ → ℕ → Fin (N + 1) → νθ → nx → ℝ) (lam : ℕ → ℕ → Fin (N + 1) → ℝ)
    (plan : ℕ → ℕ → TubePlan nx nu N Nhat)
    (hinit : SubproblemFeasible (xp 0) (x0 0 0) (v0 0 0) (Φ 0 0) (B 0 0) (C 0 0) (D 0 0)
      (δ0Vert 0 0) (lam 0 0) E_X h_X G_U h_U H_V h_V H_S h_S V Q R K σ lamHat dPhiHat dTheta L
      rhoHat (plan 0 0))
    (hintra : ∀ t i : ℕ,
      Algo1IntraStepAccepted (xp t) (x0 t i) (x0 t (i + 1)) (v0 t i) (v0 t (i + 1))
        (Φ t i) (Φ t (i + 1)) (B t i) (B t (i + 1)) (C t i) (C t (i + 1))
        (D t i) (D t (i + 1)) (δ0Vert t i) (δ0Vert t (i + 1)) (lam t i) (lam t (i + 1))
        E_X h_X G_U h_U H_V h_V H_S h_S V Q R K σ lamHat dPhiHat dTheta L rhoHat
        (plan t i) (plan t (i + 1)))
    (hu_eq : ∀ t : ℕ, u t = K *ᵥ xp t + v0 t (maxIter t) 0 + (plan t (maxIter t)).v ⟨0, hN⟩)
    (hxp_succ : ∀ t : ℕ, xp (t + 1) = f (xp t) (u t) θ + w t)
    (hw_mem : ∀ t : ℕ, w t ∈ convexHull ℝ (Set.range wVerts))
    (hx0_succ : ∀ (t : ℕ) (k : Fin (N + 1)),
      x0 t (maxIter t) k.succ =
        prestabilizedDynamics f K (x0 t (maxIter t) k.castSucc) (v0 t (maxIter t) k) (θ0 t))
    (hrMax : ∀ t : ℕ,
      SubproblemFeasible (xp t) (x0 t (maxIter t)) (v0 t (maxIter t)) (Φ t (maxIter t))
        (B t (maxIter t)) (C t (maxIter t)) (D t (maxIter t)) (δ0Vert t (maxIter t))
        (lam t (maxIter t)) E_X h_X G_U h_U H_V h_V H_S h_S V Q R K σ lamHat dPhiHat dTheta L
        rhoHat (plan t (maxIter t)) →
      quadNorm V ((plan t (maxIter t)).z (Fin.last N)) ≤ rMax t)
    (hhor : ∀ t : ℕ, termHorizonCond lamHat σ dPhiHat dTheta L rhoHat Nhat
      (quadNorm V (x0 t (maxIter t) (Fin.last N).castSucc)))
    (hx0N_ldi : ∀ t : ℕ, x0 t (maxIter t) (Fin.last N).succ ∈
      convexHull ℝ (Set.range fun l ↦ PhiHat l *ᵥ x0 t (maxIter t) (Fin.last N).castSucc))
    (hzN_ldi : ∀ t : ℕ, Φ t (maxIter t) (Fin.last N) *ᵥ (plan t (maxIter t)).z (Fin.last N) ∈
      convexHull ℝ (Set.range fun l ↦ PhiHat l *ᵥ (plan t (maxIter t)).z (Fin.last N)))
    (hlam0_rate : ∀ t : ℕ,
      tubeContractionRate V (Φ t (maxIter t) 0) (C t (maxIter t) 0) wVerts σ ≤
        lam t (maxIter t) 0)
    (hδ0_0_mem : ∀ t : ℕ,
      zeroOrderError f K (x0 t (maxIter t) 0) (v0 t (maxIter t) 0) (θ0 t) θ ∈
        convexHull ℝ (Set.range (δ0Vert t (maxIter t) 0)))
    (hδ1_0_mem : ∀ t : ℕ, ∃ α : ν1 → ℝ, (∀ j, 0 ≤ α j) ∧ (∑ j, α j = 1) ∧
      firstOrderError f K (Φ t (maxIter t) 0) (B t (maxIter t) 0)
        (x0 t (maxIter t) 0) (v0 t (maxIter t) 0) θ
        (xp t - x0 t (maxIter t) 0) ((plan t (maxIter t)).v ⟨0, hN⟩) =
        ∑ j, α j • (C t (maxIter t) 0 j *ᵥ
          ((plan t (maxIter t)).z 0 + (xp t - (x0 t (maxIter t) 0 + (plan t (maxIter t)).z 0))) +
          D t (maxIter t) 0 j *ᵥ (plan t (maxIter t)).v ⟨0, hN⟩))
    (hplan_shift : ∀ t : ℕ, plan (t + 1) 0 =
      shiftTubePlan V Q R K lamHat σ dPhiHat dTheta L (x0 t (maxIter t)) (Φ t (maxIter t))
        (plan t (maxIter t)))
    (hx0_shift : ∀ (t : ℕ) (k : Fin (N + 1)), x0 (t + 1) 0 k.castSucc = x0 t (maxIter t) k.succ)
    (hv0_shift : ∀ (t : ℕ) (k : Fin N), v0 (t + 1) 0 k.castSucc =
      if hk : k.1 + 1 < N then v0 t (maxIter t) ⟨k.1 + 1, Nat.lt_succ_of_lt hk⟩ else 0)
    (hlin_shift : ∀ (t : ℕ) (k : Fin N) (hk : k.1 + 1 < N),
      let m : Fin N := ⟨k.1 + 1, hk⟩
      Φ (t + 1) 0 k.castSucc = Φ t (maxIter t) m.castSucc ∧
      B (t + 1) 0 k.castSucc = B t (maxIter t) m.castSucc ∧
      C (t + 1) 0 k.castSucc = C t (maxIter t) m.castSucc ∧
      D (t + 1) 0 k.castSucc = D t (maxIter t) m.castSucc ∧
      δ0Vert (t + 1) 0 k.castSucc = δ0Vert t (maxIter t) m.castSucc ∧
      lam (t + 1) 0 k.castSucc = lam t (maxIter t) m.castSucc)
    (hshift_term : ∀ (t : ℕ) (k : Fin N), ¬ (k.1 + 1 < N) →
      Φ (t + 1) 0 k.castSucc = Φ t (maxIter t) (Fin.last N) ∧
      lam (t + 1) 0 k.castSucc ≤
        tubeContractionRate V (Φ t (maxIter t) (Fin.last N)) (C (t + 1) 0 k.castSucc) wVerts σ ∧
      Φ t (maxIter t) (Fin.last N) ∈ convexHull ℝ (Set.range PhiHat) ∧
      (∀ j : ν1, Φ t (maxIter t) (Fin.last N) + C (t + 1) 0 k.castSucc j ∈
        convexHull ℝ (Set.range PhiHat)) ∧
      (∀ q : νθ, quadNorm V (δ0Vert (t + 1) 0 k.castSucc q) ≤
        dTheta * L * quadNorm V (x0 t (maxIter t) (Fin.last N).castSucc))) :
    (∀ t i : ℕ,
      SubproblemFeasible (xp t) (x0 t i) (v0 t i) (Φ t i) (B t i) (C t i) (D t i)
        (δ0Vert t i) (lam t i) E_X h_X G_U h_U H_V h_V H_S h_S V Q R K σ lamHat dPhiHat dTheta L
        rhoHat (plan t i)) ∧
    (∀ t i : ℕ, planObjective (plan t (i + 1)) ≤ planObjective (plan t i)) ∧
    (∀ t : ℕ,
      planObjective (plan (t + 1) (maxIter (t + 1))) ≤ planObjective (plan t (maxIter t)) -
        (quadNormSq Q (xp t) + quadNormSq R (u t) -
          (termSigmaHatCorr lamHat σ dPhiHat dTheta L Nhat
            (quadNorm V (x0 t (maxIter t) (Fin.last N).castSucc)) (rMax t)) ^ 2)) := by
  let P : ℕ → ℕ → Prop := fun t i ↦
    SubproblemFeasible (xp t) (x0 t i) (v0 t i) (Φ t i) (B t i) (C t i) (D t i)
      (δ0Vert t i) (lam t i) E_X h_X G_U h_U H_V h_V H_S h_S V Q R K σ lamHat dPhiHat dTheta L
      rhoHat (plan t i)
  have hinter : ∀ t : ℕ, P t (maxIter t) →
      P (t + 1) 0 ∧
        planObjective (plan (t + 1) 0) ≤ planObjective (plan t (maxIter t)) -
          (quadNormSq Q (xp t) + quadNormSq R (u t) -
            (termSigmaHatCorr lamHat σ dPhiHat dTheta L Nhat
              (quadNorm V (x0 t (maxIter t) (Fin.last N).castSucc)) (rMax t)) ^ 2) := by
    intro t hft
    have hxp_t : xp (t + 1) =
        prestabilizedDynamics f K (xp t)
          (v0 t (maxIter t) 0 + (plan t (maxIter t)).v ⟨0, hN⟩) θ + w t := by
      rw [hxp_succ t, hu_eq t, prestabilizedDynamics_def, add_assoc]
    have hstep := theorem1_inter_step_feasibility hN f K hV hQ hR hVQ E_X h_X G_U h_U H_V h_V
      H_S h_S wVerts PhiHat hσ hwVerts hlam0 hlam1 hdPhi hdTheta hL hdPhi_eq hLMI_hat
      hPhiHat_bound hft (hx0_succ t) (hrMax t hft) (hhor t) (hx0N_ldi t) (hzN_ldi t)
      hEX_rho hEX_rad hGU_rho hGU_rad hHV_zero hHS_rho hHS_rad hxp_t (hlam0_rate t)
      (hw_mem t) (hδ0_0_mem t) (hδ1_0_mem t) (hx0_shift t) (hv0_shift t)
      (hlin_shift t) (hshift_term t)
    dsimp only at hstep
    rwa [← hplan_shift t, ← hu_eq t] at hstep
  have h_row : ∀ t : ℕ, P t 0 → ∀ i : ℕ, P t i := by
    intro t ht0 i; induction i with
    | zero => exact ht0
    | succ k ih => exact (theorem1_intra_step_feasibility ih (hintra t k)).1
  have h_all : ∀ t : ℕ, P t 0 := by
    intro t; induction t with
    | zero => exact hinit
    | succ k ih => exact (hinter k (h_row k ih (maxIter k))).1
  have h_feas : ∀ t i : ℕ, P t i := fun t i ↦ h_row t (h_all t) i
  have h_intra_mono := fun t i ↦ (theorem1_intra_step_feasibility (h_feas t i) (hintra t i)).2
  have h_iter_le : ∀ t i : ℕ, planObjective (plan t i) ≤ planObjective (plan t 0) := by
    intro t i; induction i with
    | zero => exact le_rfl
    | succ k ih => exact (h_intra_mono t k).trans ih
  refine ⟨h_feas, h_intra_mono, fun t ↦ ?_⟩
  have h1 := (hinter t (h_feas t (maxIter t))).2
  have h2 := h_iter_le (t + 1) (maxIter (t + 1))
  linarith

/-! ### 4. Theorem 2 & Remark 3: Closed-Loop Constraints, Cesàro Cost Bound, and ISS -/

/-- Paper uniform dissipation bound `σ̄ = γ (σ + ρ̂ (d_{Φ̂} + d_Θ L))` from Theorem 2
(`eq:closedloop_cost`). -/
@[expose] noncomputable def uniformSigmaBarPaper (lamHat σ dPhiHat dTheta L rhoHat : ℝ) : ℝ :=
  termGamma lamHat * (σ + rhoHat * (dPhiHat + dTheta * L))

/-- Definitional unfolding of `uniformSigmaBarPaper`. -/
theorem uniformSigmaBarPaper_def (lamHat σ dPhiHat dTheta L rhoHat : ℝ) :
    uniformSigmaBarPaper lamHat σ dPhiHat dTheta L rhoHat =
      termGamma lamHat * (σ + rhoHat * (dPhiHat + dTheta * L)) := rfl

/-- Repaired uniform dissipation bound `σ̄_corr = γ² (σ + ρ̂ (d_{Φ̂} + d_Θ L))` matching
`termSigmaHatCorr` when `‖x⁰_N‖_V ≤ ρ̂` and `r_max ≤ ρ̂`. -/
@[expose] noncomputable def uniformSigmaBarCorr (lamHat σ dPhiHat dTheta L rhoHat : ℝ) : ℝ :=
  (termGamma lamHat) ^ 2 * (σ + rhoHat * (dPhiHat + dTheta * L))

/-- Definitional unfolding of `uniformSigmaBarCorr`. -/
theorem uniformSigmaBarCorr_def (lamHat σ dPhiHat dTheta L rhoHat : ℝ) :
    uniformSigmaBarCorr lamHat σ dPhiHat dTheta L rhoHat =
      (termGamma lamHat) ^ 2 * (σ + rhoHat * (dPhiHat + dTheta * L)) := rfl

/-- Monotonicity of `termSigmaHatCorr` against `uniformSigmaBarCorr` on the terminal set
(`0 ≤ ‖x⁰_N‖_V ≤ ρ̂`, `0 ≤ r_max ≤ ρ̂`). -/
theorem termSigmaHatCorr_le_uniformSigmaBarCorr {lamHat σ dPhiHat dTheta L rhoHat normX0 rMax : ℝ}
    (Nhat : ℕ) (hlam0 : 0 ≤ lamHat) (hlam1 : lamHat < 1)
    (hdPhi : 0 ≤ dPhiHat) (hdTheta : 0 ≤ dTheta) (hL : 0 ≤ L)
    (hX0_nn : 0 ≤ normX0) (hrMax_nn : 0 ≤ rMax)
    (hX0 : normX0 ≤ rhoHat) (hrMax : rMax ≤ rhoHat) :
    termSigmaHatCorr lamHat σ dPhiHat dTheta L Nhat normX0 rMax ≤
      uniformSigmaBarCorr lamHat σ dPhiHat dTheta L rhoHat := by
  rw [termSigmaHatCorr_def, uniformSigmaBarCorr_def]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  have hpow := Real.rpow_le_one hlam0 hlam1.le (by positivity : (0 : ℝ) ≤ (Nhat : ℝ) / 2)
  have h1 := mul_le_mul_of_nonneg_right hpow
    (add_nonneg (mul_nonneg hdPhi hrMax_nn) (mul_nonneg (mul_nonneg hdTheta hL) hX0_nn))
  have ha := mul_le_mul_of_nonneg_left hrMax hdPhi
  have hb := mul_le_mul_of_nonneg_left hX0 (mul_nonneg hdTheta hL)
  linarith [show rhoHat * (dPhiHat + dTheta * L) = dPhiHat * rhoHat + dTheta * L * rhoHat by ring]

/-- Theorem 2 (`thm:cost_bound`): from initial `t = 0` feasibility `SubproblemFeasible` under
closed-loop plant `(1)` and Algorithm 1, the closed-loop trajectory satisfies `x_t ∈ 𝒳` and
`u_t ∈ 𝒰` at all times `t ≥ 0`, together with the finite-horizon and asymptotic `Filter.limsup`
Cesàro average cost bounds. -/
theorem theorem2_closed_loop_constraints_and_cost {nx nu np ν1 νθ νw νhat mX mU mV mS : Type*}
    [Fintype nx] [Nonempty nx] [DecidableEq nx] [Fintype nu] [Fintype ν1] [Nonempty ν1]
    [Fintype νw] [Nonempty νw] [Fintype νhat] [Nonempty νhat] {N Nhat : ℕ} (hN : 0 < N)
    (f : (nx → ℝ) → (nu → ℝ) → (np → ℝ) → (nx → ℝ))
    {V Q : Matrix nx nx ℝ} {R : Matrix nu nu ℝ} (K : Matrix nu nx ℝ)
    (hV : V.PosDef) (hQ : Q.PosSemidef) (hR : R.PosSemidef)
    (hVQ : (V - augStateCost Q R K).PosSemidef)
    (E_X : Matrix mX nx ℝ) (h_X : mX → ℝ) (G_U : Matrix mU nu ℝ) (h_U : mU → ℝ)
    (H_V : Matrix mV nu ℝ) (h_V : mV → ℝ) (H_S : Matrix mS nx ℝ) (h_S : mS → ℝ)
    (wVerts : νw → nx → ℝ) (PhiHat : νhat → Matrix nx nx ℝ)
    {σ lamHat dPhiHat dTheta L rhoHat : ℝ}
    (hσ : 0 < σ) (hwVerts : ∀ r, quadNormSq V (wVerts r) < σ ^ 2)
    (hlam0 : 0 ≤ lamHat) (hlam1 : lamHat < 1)
    (hdPhi : 0 ≤ dPhiHat) (hdTheta : 0 ≤ dTheta) (hL : 0 ≤ L)
    (hdPhi_eq : dPhiHat = ldiQuadDiam V PhiHat)
    (hLMI_hat : ∀ l : νhat, ∀ r : νw,
      (tubeBlockLMI V (PhiHat l) 0 (wVerts r) σ lamHat).PosSemidef)
    (hPhiHat_bound : ∀ l : νhat, ∀ y : nx → ℝ,
      quadNormSq V (PhiHat l *ᵥ y) ≤ lamHat * quadNormSq V y)
    (hEX_rho : ∀ i, 0 < quadNorm V⁻¹ (E_X i)) (hEX_rad : ∀ i, rhoHat ≤ h_X i / quadNorm V⁻¹ (E_X i))
    (hGU_rho : ∀ i, 0 < quadNorm V⁻¹ ((G_U * K) i))
    (hGU_rad : ∀ i, rhoHat ≤ h_U i / quadNorm V⁻¹ ((G_U * K) i))
    (hHV_zero : ∀ i, 0 ≤ h_V i)
    (hHS_rho : ∀ i, 0 < quadNorm V⁻¹ (H_S i)) (hHS_rad : ∀ i, rhoHat ≤ h_S i / quadNorm V⁻¹ (H_S i))
    (maxIter : ℕ → ℕ) (xp : ℕ → nx → ℝ) (u : ℕ → nu → ℝ) (w : ℕ → nx → ℝ)
    (θ0 : ℕ → np → ℝ) (θ : np → ℝ)
    (x0 : ℕ → ℕ → Fin (N + 2) → nx → ℝ) (v0 : ℕ → ℕ → Fin (N + 1) → nu → ℝ)
    (Φ : ℕ → ℕ → Fin (N + 1) → Matrix nx nx ℝ) (B : ℕ → ℕ → Fin (N + 1) → Matrix nx nu ℝ)
    (C : ℕ → ℕ → Fin (N + 1) → ν1 → Matrix nx nx ℝ)
    (D : ℕ → ℕ → Fin (N + 1) → ν1 → Matrix nx nu ℝ)
    (δ0Vert : ℕ → ℕ → Fin (N + 1) → νθ → nx → ℝ) (lam : ℕ → ℕ → Fin (N + 1) → ℝ)
    (plan : ℕ → ℕ → TubePlan nx nu N Nhat)
    (hinit : SubproblemFeasible (xp 0) (x0 0 0) (v0 0 0) (Φ 0 0) (B 0 0) (C 0 0) (D 0 0)
      (δ0Vert 0 0) (lam 0 0) E_X h_X G_U h_U H_V h_V H_S h_S V Q R K σ lamHat dPhiHat dTheta L
      rhoHat (plan 0 0))
    (hintra : ∀ t i : ℕ,
      Algo1IntraStepAccepted (xp t) (x0 t i) (x0 t (i + 1)) (v0 t i) (v0 t (i + 1))
        (Φ t i) (Φ t (i + 1)) (B t i) (B t (i + 1)) (C t i) (C t (i + 1))
        (D t i) (D t (i + 1)) (δ0Vert t i) (δ0Vert t (i + 1)) (lam t i) (lam t (i + 1))
        E_X h_X G_U h_U H_V h_V H_S h_S V Q R K σ lamHat dPhiHat dTheta L rhoHat
        (plan t i) (plan t (i + 1)))
    (hu_eq : ∀ t : ℕ, u t = K *ᵥ xp t + v0 t (maxIter t) 0 + (plan t (maxIter t)).v ⟨0, hN⟩)
    (hxp_succ : ∀ t : ℕ, xp (t + 1) = f (xp t) (u t) θ + w t)
    (hw_mem : ∀ t : ℕ, w t ∈ convexHull ℝ (Set.range wVerts))
    (hx0_succ : ∀ (t : ℕ) (k : Fin (N + 1)),
      x0 t (maxIter t) k.succ =
        prestabilizedDynamics f K (x0 t (maxIter t) k.castSucc) (v0 t (maxIter t) k) (θ0 t))
    (hhor : ∀ t : ℕ, termHorizonCond lamHat σ dPhiHat dTheta L rhoHat Nhat
      (quadNorm V (x0 t (maxIter t) (Fin.last N).castSucc)))
    (hx0N_ldi : ∀ t : ℕ, x0 t (maxIter t) (Fin.last N).succ ∈
      convexHull ℝ (Set.range fun l ↦ PhiHat l *ᵥ x0 t (maxIter t) (Fin.last N).castSucc))
    (hzN_ldi : ∀ t : ℕ, Φ t (maxIter t) (Fin.last N) *ᵥ (plan t (maxIter t)).z (Fin.last N) ∈
      convexHull ℝ (Set.range fun l ↦ PhiHat l *ᵥ (plan t (maxIter t)).z (Fin.last N)))
    (hlam0_rate : ∀ t : ℕ,
      tubeContractionRate V (Φ t (maxIter t) 0) (C t (maxIter t) 0) wVerts σ ≤
        lam t (maxIter t) 0)
    (hδ0_0_mem : ∀ t : ℕ,
      zeroOrderError f K (x0 t (maxIter t) 0) (v0 t (maxIter t) 0) (θ0 t) θ ∈
        convexHull ℝ (Set.range (δ0Vert t (maxIter t) 0)))
    (hδ1_0_mem : ∀ t : ℕ, ∃ α : ν1 → ℝ, (∀ j, 0 ≤ α j) ∧ (∑ j, α j = 1) ∧
      firstOrderError f K (Φ t (maxIter t) 0) (B t (maxIter t) 0)
        (x0 t (maxIter t) 0) (v0 t (maxIter t) 0) θ
        (xp t - x0 t (maxIter t) 0) ((plan t (maxIter t)).v ⟨0, hN⟩) =
        ∑ j, α j • (C t (maxIter t) 0 j *ᵥ
          ((plan t (maxIter t)).z 0 + (xp t - (x0 t (maxIter t) 0 + (plan t (maxIter t)).z 0))) +
          D t (maxIter t) 0 j *ᵥ (plan t (maxIter t)).v ⟨0, hN⟩))
    (hplan_shift : ∀ t : ℕ, plan (t + 1) 0 =
      shiftTubePlan V Q R K lamHat σ dPhiHat dTheta L (x0 t (maxIter t)) (Φ t (maxIter t))
        (plan t (maxIter t)))
    (hx0_shift : ∀ (t : ℕ) (k : Fin (N + 1)), x0 (t + 1) 0 k.castSucc = x0 t (maxIter t) k.succ)
    (hv0_shift : ∀ (t : ℕ) (k : Fin N), v0 (t + 1) 0 k.castSucc =
      if hk : k.1 + 1 < N then v0 t (maxIter t) ⟨k.1 + 1, Nat.lt_succ_of_lt hk⟩ else 0)
    (hlin_shift : ∀ (t : ℕ) (k : Fin N) (hk : k.1 + 1 < N),
      let m : Fin N := ⟨k.1 + 1, hk⟩
      Φ (t + 1) 0 k.castSucc = Φ t (maxIter t) m.castSucc ∧
      B (t + 1) 0 k.castSucc = B t (maxIter t) m.castSucc ∧
      C (t + 1) 0 k.castSucc = C t (maxIter t) m.castSucc ∧
      D (t + 1) 0 k.castSucc = D t (maxIter t) m.castSucc ∧
      δ0Vert (t + 1) 0 k.castSucc = δ0Vert t (maxIter t) m.castSucc ∧
      lam (t + 1) 0 k.castSucc = lam t (maxIter t) m.castSucc)
    (hshift_term : ∀ (t : ℕ) (k : Fin N), ¬ (k.1 + 1 < N) →
      Φ (t + 1) 0 k.castSucc = Φ t (maxIter t) (Fin.last N) ∧
      lam (t + 1) 0 k.castSucc ≤
        tubeContractionRate V (Φ t (maxIter t) (Fin.last N)) (C (t + 1) 0 k.castSucc) wVerts σ ∧
      Φ t (maxIter t) (Fin.last N) ∈ convexHull ℝ (Set.range PhiHat) ∧
      (∀ j : ν1, Φ t (maxIter t) (Fin.last N) + C (t + 1) 0 k.castSucc j ∈
        convexHull ℝ (Set.range PhiHat)) ∧
      (∀ q : νθ, quadNorm V (δ0Vert (t + 1) 0 k.castSucc q) ≤
        dTheta * L * quadNorm V (x0 t (maxIter t) (Fin.last N).castSucc))) :
    (∀ t : ℕ, ∀ i : mX, (E_X *ᵥ (xp t)) i ≤ h_X i) ∧
    (∀ t : ℕ, ∀ i : mU, (G_U *ᵥ (u t)) i ≤ h_U i) ∧
    (∀ T : ℕ, 0 < T →
      (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, (quadNormSq Q (xp t) + quadNormSq R (u t)) ≤
        planObjective (plan 0 (maxIter 0)) / (T : ℝ) +
          (uniformSigmaBarCorr lamHat σ dPhiHat dTheta L rhoHat) ^ 2) ∧
    Filter.limsup
      (fun T : ℕ ↦
        (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, (quadNormSq Q (xp t) + quadNormSq R (u t)))
      Filter.atTop ≤ (uniformSigmaBarCorr lamHat σ dPhiHat dTheta L rhoHat) ^ 2 := by
  obtain ⟨hfeas_all, _, hdec_step⟩ := theorem1_recursive_feasibility hN f K hV hQ hR hVQ
    E_X h_X G_U h_U H_V h_V H_S h_S wVerts PhiHat hσ hwVerts hlam0 hlam1 hdPhi hdTheta hL
    hdPhi_eq hLMI_hat hPhiHat_bound hEX_rho hEX_rad hGU_rho hGU_rad hHV_zero hHS_rho hHS_rad
    maxIter xp u w θ0 θ (fun _ ↦ rhoHat) x0 v0 Φ B C D δ0Vert lam plan hinit hintra hu_eq
    hxp_succ hw_mem hx0_succ (fun _ hf ↦ (subproblemFeasible_terminal_bounds hf).2.2)
    hhor hx0N_ldi hzN_ldi hlam0_rate hδ0_0_mem hδ1_0_mem hplan_shift hx0_shift hv0_shift
    hlin_shift hshift_term
  have hfeas : ∀ t : ℕ, SubproblemFeasible (xp t) (x0 t (maxIter t)) (v0 t (maxIter t))
      (Φ t (maxIter t)) (B t (maxIter t)) (C t (maxIter t)) (D t (maxIter t))
      (δ0Vert t (maxIter t)) (lam t (maxIter t)) E_X h_X G_U h_U H_V h_V H_S h_S V Q R K
      σ lamHat dPhiHat dTheta L rhoHat (plan t (maxIter t)) := fun t ↦ hfeas_all t (maxIter t)
  have hrho_nn : 0 ≤ rhoHat := (subproblemFeasible_terminal_bounds hinit).1
  have hx0_bound : ∀ t : ℕ, quadNorm V (x0 t (maxIter t) (Fin.last N).castSucc) ≤ rhoHat :=
    fun t ↦ (subproblemFeasible_terminal_bounds (hfeas t)).2.1
  let k₀ : Fin N := ⟨0, hN⟩
  have hk₀_cast : k₀.castSucc = 0 := rfl
  have hx_sat : ∀ t : ℕ, ∀ i : mX, (E_X *ᵥ (xp t)) i ≤ h_X i := by
    intro t i
    rcases hfeas t with ⟨_, hβ_nn, _, _, hEX, _, _, _, h0_tube, _⟩
    set e := xp t - (x0 t (maxIter t) 0 + (plan t (maxIter t)).z 0)
    have he_norm : quadNorm V e ≤ (plan t (maxIter t)).β 0 := by
      rw [show e = -(x0 t (maxIter t) 0 + (plan t (maxIter t)).z 0 - xp t) by dsimp [e]; abel,
        quadNorm_neg]
      exact h0_tube
    have he_mem := (mem_scaledEllipsoid_sq_iff hV.posSemidef (hβ_nn 0) e).mpr he_norm
    have hsub := (ellipsoid_shift_subset_polyhedron_iff hV (hβ_nn 0)
      (x0 t (maxIter t) 0 + (plan t (maxIter t)).z 0) E_X h_X).mpr
      (fun j ↦ by simpa [hk₀_cast] using hEX k₀ j)
    exact hsub ⟨e, he_mem, by dsimp [e]; abel⟩ i
  have hu_sat : ∀ t : ℕ, ∀ i : mU, (G_U *ᵥ (u t)) i ≤ h_U i := by
    intro t i
    rcases hfeas t with ⟨_, hβ_nn, _, _, _, hGU, _, _, h0_tube, _⟩
    set e := xp t - (x0 t (maxIter t) 0 + (plan t (maxIter t)).z 0)
    have he_norm : quadNorm V e ≤ (plan t (maxIter t)).β 0 := by
      rw [show e = -(x0 t (maxIter t) 0 + (plan t (maxIter t)).z 0 - xp t) by dsimp [e]; abel,
        quadNorm_neg]
      exact h0_tube
    have he_mem := (mem_scaledEllipsoid_sq_iff hV.posSemidef (hβ_nn 0) e).mpr he_norm
    let rhs : mU → ℝ := fun j ↦ h_U j - (G_U *ᵥ (v0 t (maxIter t) 0 + (plan t (maxIter t)).v k₀)) j
    have hsub := (ellipsoid_shift_subset_polyhedron_iff hV (hβ_nn 0)
      (x0 t (maxIter t) 0 + (plan t (maxIter t)).z 0) (G_U * K) rhs).mpr (fun j ↦ by
        have hj := hGU k₀ j
        simp only [hk₀_cast, Fin.castSucc_zero] at hj
        rw [add_assoc (K *ᵥ (x0 t (maxIter t) 0 + (plan t (maxIter t)).z 0)),
          Matrix.mulVec_add, Pi.add_apply, Matrix.mulVec_mulVec] at hj
        dsimp [rhs]; linarith)
    have h1 := hsub ⟨e, he_mem, rfl⟩ i
    dsimp only [vadd_eq_add] at h1
    rw [show x0 t (maxIter t) 0 + (plan t (maxIter t)).z 0 + e = xp t by dsimp [e]; abel,
      ← Matrix.mulVec_mulVec] at h1
    rw [hu_eq t, add_assoc, Matrix.mulVec_add, Pi.add_apply]
    dsimp [rhs] at h1; linarith
  let Jfinal : ℕ → ℝ := fun t ↦ planObjective (plan t (maxIter t))
  set S : ℝ := (uniformSigmaBarCorr lamHat σ dPhiHat dTheta L rhoHat) ^ 2
  have hdec_unif : ∀ t : ℕ, Jfinal t - Jfinal (t + 1) ≥
      quadNormSq Q (xp t) + quadNormSq R (u t) - S := fun t ↦ by
    have hnn : 0 ≤ termSigmaHatCorr lamHat σ dPhiHat dTheta L Nhat
        (quadNorm V (x0 t (maxIter t) (Fin.last N).castSucc)) rhoHat := by
      rw [termSigmaHatCorr_def]
      exact mul_nonneg (sq_nonneg _) (add_nonneg hσ.le (mul_nonneg
        (Real.rpow_nonneg hlam0 _) (add_nonneg (mul_nonneg hdPhi hrho_nn)
          (mul_nonneg (mul_nonneg hdTheta hL) (quadNorm_nonneg V _)))))
    have hle := termSigmaHatCorr_le_uniformSigmaBarCorr (σ := σ) Nhat hlam0 hlam1 hdPhi hdTheta hL
      (quadNorm_nonneg V _) hrho_nn (hx0_bound t) le_rfl
    have hsq := pow_le_pow_left₀ hnn hle 2
    dsimp only [Jfinal]
    linarith [hdec_step t]
  have hcesaro : ∀ T : ℕ, 0 < T →
      (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, (quadNormSq Q (xp t) + quadNormSq R (u t)) ≤
        Jfinal 0 / (T : ℝ) + S := by
    intro T hT
    have hsum_sub := Finset.sum_le_sum (s := Finset.range T) fun t _ ↦ hdec_unif t
    have htele := Finset.sum_range_sub' Jfinal T
    have hJT_nn : 0 ≤ Jfinal T := planObjective_nonneg (plan T (maxIter T))
    have hsplit : ∑ t ∈ Finset.range T, (quadNormSq Q (xp t) + quadNormSq R (u t) - S) =
        (∑ t ∈ Finset.range T, (quadNormSq Q (xp t) + quadNormSq R (u t))) - (T : ℝ) * S := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hbound : ∑ t ∈ Finset.range T, (quadNormSq Q (xp t) + quadNormSq R (u t)) ≤
        Jfinal 0 + (T : ℝ) * S := by linarith
    have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
    have hmul := mul_le_mul_of_nonneg_left hbound (inv_nonneg.mpr hT_pos.le)
    have hcancel : (T : ℝ)⁻¹ * (Jfinal 0 + (T : ℝ) * S) = Jfinal 0 / (T : ℝ) + S := by
      field_simp [hT_pos.ne']
    simpa only [one_div, hcancel] using hmul
  refine ⟨hx_sat, hu_sat, hcesaro, ?_⟩
  let a : ℕ → ℝ := fun T ↦
    (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, (quadNormSq Q (xp t) + quadNormSq R (u t))
  let b : ℕ → ℝ := fun T ↦ Jfinal 0 / (T : ℝ) + S
  have ha_nn : ∀ T : ℕ, 0 ≤ a T := fun T ↦ mul_nonneg (by positivity) (Finset.sum_nonneg fun t _ ↦
    add_nonneg (quadNormSq_nonneg hQ (xp t)) (quadNormSq_nonneg hR (u t)))
  have hb_tendsto : Filter.Tendsto b Filter.atTop (nhds S) := by
    have h1 : Filter.Tendsto (fun T : ℕ ↦ Jfinal 0 / (T : ℝ)) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    simpa [b] using h1.add_const S
  have ha_cobdd : Filter.IsCoboundedUnder (· ≤ ·) Filter.atTop a :=
    Filter.isCoboundedUnder_le_of_eventually_le Filter.atTop (x := 0)
      (Filter.Eventually.of_forall ha_nn)
  have hev : ∀ᶠ T in Filter.atTop, a T ≤ b T := by
    rw [Filter.eventually_atTop]; exact ⟨1, fun T hT ↦ hcesaro T (Nat.succ_le_iff.mp hT)⟩
  exact (Filter.limsup_le_limsup hev ha_cobdd hb_tendsto.isBoundedUnder_le).trans
    hb_tendsto.limsup_eq.le

/-- Remark 3 (`rem:iss_lyapunov`): nonnegativity of the uniform ISS dissipation bound
`uniformSigmaBarCorr` for nonnegative uncertainty parameters. -/
theorem remark3_uniformSigmaBarCorr_nonneg {lamHat σ dPhiHat dTheta L rhoHat : ℝ}
    (hσ : 0 ≤ σ) (hdPhi : 0 ≤ dPhiHat) (hdTheta : 0 ≤ dTheta) (hL : 0 ≤ L) (hrho : 0 ≤ rhoHat) :
    0 ≤ uniformSigmaBarCorr lamHat σ dPhiHat dTheta L rhoHat := by
  rw [uniformSigmaBarCorr_def]
  exact mul_nonneg (sq_nonneg _)
    (add_nonneg hσ (mul_nonneg hrho (add_nonneg hdPhi (mul_nonneg hdTheta hL))))

/-- Remark 3 (`rem:iss_lyapunov`): `uniformSigmaBarCorr` vanishes when all uncertainty
bounds `(σ, d_{Φ̂}, d_Θ)` vanish. -/
@[simp] theorem remark3_uniformSigmaBarCorr_zero (lamHat L rhoHat : ℝ) :
    uniformSigmaBarCorr lamHat 0 0 0 L rhoHat = 0 := by
  simp [uniformSigmaBarCorr_def]

/-- Remark 3 (`rem:iss_lyapunov`): monotonicity of `uniformSigmaBarCorr` with respect to the
uncertainty bounds `(σ, d_{Φ̂}, d_Θ)`, establishing the class-`𝒦` dependence of the ISS
dissipation rate. -/
theorem remark3_uniformSigmaBarCorr_mono
    {lamHat σ₁ σ₂ dPhiHat₁ dPhiHat₂ dTheta₁ dTheta₂ L rhoHat : ℝ}
    (hL : 0 ≤ L) (hrho : 0 ≤ rhoHat)
    (hσ : σ₁ ≤ σ₂) (hdPhi : dPhiHat₁ ≤ dPhiHat₂) (hdTheta : dTheta₁ ≤ dTheta₂) :
    uniformSigmaBarCorr lamHat σ₁ dPhiHat₁ dTheta₁ L rhoHat ≤
      uniformSigmaBarCorr lamHat σ₂ dPhiHat₂ dTheta₂ L rhoHat := by
  rw [uniformSigmaBarCorr_def, uniformSigmaBarCorr_def]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  have h1 := add_le_add hdPhi (mul_le_mul_of_nonneg_right hdTheta hL)
  linarith [mul_le_mul_of_nonneg_left h1 hrho]

end Papers.arxiv_2501_14670

end
