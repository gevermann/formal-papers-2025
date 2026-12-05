module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamed Abdelmouamin Messilem, Guido
   Carnevale, Ruggero Carli, "Distributed Constraint-Coupled Optimization: Harnessing
   ADMM-consensus for robustness", arXiv:2502.06763, https://arxiv.org/abs/2502.06763. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_06763.CentralizedAnalysis
public import Papers.arxiv_2502_06763.DistributedConsensus
public import Papers.arxiv_2502_06763.DistributedConvergence
public import Papers.arxiv_2502_06763.ProblemSetup

/-!
# Standing-Assumption Counterexamples for Source Equation Discrepancies

Formal counterexamples verifying the source equation discrepancies documented in
`README.md#formalization-notes` on the concrete two-agent network
`twoAgent_problemAssumptions_witness` (`N = 2`, `m = 1`, local dimensions `2` and `1`, `b = ![3]`,
satisfying `G.Connected`, `IsProblemAssumptions`, and unique KKT saddle point `χStar` with
`A xStar = b`):

1. **Unsplit local offset `A_i x_i - b` (instead of `A_i x_i - b_i` with `∑ b_i = b`)**:
   Taking `b_loc := fun _ ↦ b` in `distSlowDrift` / `distStep` / `distTraj` (as written in
   `(5)`, `(6a)`, Algorithm 1,
   and the aggregate input display `g(x, λ)` at `main_.tex:1233`), we prove:
   * At `(χStar, z)`, no `z` makes `distSlowDrift ... χStar z = 0` and
     `distAdmmStep ... χStar z = z` simultaneously (when `ρ > 0`, `β ∈ (0, 1)`).
   * In fact, `distTraj` converges exponentially instead to the unique equilibrium of
     `centralizedDrift` for the scaled right-hand side `2 • b` (i.e. `x_t → (4, 0; 2)` solving
     `A x = 2 b`, not `xStar = (2, 0; 1)` solving `A x = b`), so `distTraj` never converges to
     `χStar` for small stepsizes `γ ∈ (0, γBar)`.
2. **Unparenthesized `(1/N) 1 A x - b` in the dual row of `(11)`**:
   Evaluating the literal unparenthesized formula `(1/N) • consensusLift N m (coupledLin A_loc x) -
   consensusLift N m b` at `xStar` yields `-(1 / 2) • consensusLift 2 1 b ≠ 0` when `b = ![3]`,
   so `χStar` fails to be an equilibrium of the literal unparenthesized dual drift.

## Source correspondence

Counterexamples to equations `(5)`, `(6a)`, Algorithm 1, the unnumbered `g(x, λ)` display
(`main_.tex:1233`), and `(11)` in `main_.tex` (`arXiv:2502.06763`).

## Formalization Notes

All results in this file serve as compiling witnesses for `README.md#formalization-notes`.
-/

@[expose] public section

noncomputable section

open Filter Finset Matrix SimpleGraph Topology
open PaperLib
open scoped InnerProductSpace

namespace Papers.arxiv_2502_06763

section Counterexamples

private lemma consensusAvg_const_sum_two (b : ConsensusDual 1) :
    (∑ i : Fin 2, (fun _ : Fin 2 ↦ b) i) = (2 : ℝ) • b := by
  rw [Fin.sum_univ_two, two_smul]

/-- Local cost functions `x₀ ↦ ‖x₀‖²` and `x₁ ↦ 2 ‖x₁‖²` of the concrete two-agent network
`twoAgent_problemAssumptions_witness`. -/
def twoAgentCost : (i : Fin 2) → LocalPrimal ![2, 1] i → ℝ := fun i ↦
  match i with
  | ⟨0, _⟩ => fun x ↦ ‖x‖ ^ 2
  | ⟨1, _⟩ => fun x ↦ 2 * ‖x‖ ^ 2

/-- Local coupling matrices `A₀ = [1, 0]` and `A₁ = [1]` of
`twoAgent_problemAssumptions_witness`. -/
def twoAgentCoupling : (i : Fin 2) → Matrix (Fin 1) (Fin (![2, 1] i)) ℝ := fun i ↦
  match i with
  | ⟨0, _⟩ => !![(1 : ℝ), 0]
  | ⟨1, _⟩ => !![(1 : ℝ)]

/-- Global coupling right-hand side `b = ![3]` of `twoAgent_problemAssumptions_witness`. -/
def twoAgentRhs : ConsensusDual 1 := WithLp.toLp 2 ![(3 : ℝ)]

/-- Unique primal minimizer `xStar = ([2, 0], [1])` of `twoAgent_problemAssumptions_witness`. -/
def twoAgentPrimalOpt : PrimalSpace ![2, 1] :=
  blockAssemble fun i : Fin 2 ↦
    match i with
    | ⟨0, _⟩ => (WithLp.toLp 2 ![(2 : ℝ), 0] : LocalPrimal ![2, 1] 0)
    | ⟨1, _⟩ => (WithLp.toLp 2 ![(1 : ℝ)] : LocalPrimal ![2, 1] 1)

/-- Unique global multiplier `lamStar = ![-4]` of `twoAgent_problemAssumptions_witness`. -/
def twoAgentDualOpt : ConsensusDual 1 := WithLp.toLp 2 ![(-4 : ℝ)]

/-- Unique consensus primal-dual saddle point `χStar = (xStar, 1 ⊗ lamStar)` of
`twoAgent_problemAssumptions_witness`. -/
def twoAgentOptState : WithLp 2 (PrimalSpace ![2, 1] × AgentDual 2 1) :=
  WithLp.toLp 2 (twoAgentPrimalOpt, consensusLift 2 1 twoAgentDualOpt)

private lemma twoAgent_feas :
    coupledLin twoAgentCoupling twoAgentPrimalOpt = twoAgentRhs := by
  obtain ⟨_, hassump, _, hstd, _, _⟩ := twoAgent_problemAssumptions_witness
  obtain ⟨μ, hμ, hconv⟩ := hassump.strongConvex
  exact ((isStdSaddlePoint_iff_kkt (hconv.convexOn fun _ ↦ by positivity)
    hassump.differentiable twoAgentRhs twoAgentPrimalOpt twoAgentDualOpt).1 hstd).2

/-- **Counterexample 1a (wrong fixed point for unsplit `A_i x_i - b`)**: on the concrete
two-agent problem `twoAgent_problemAssumptions_witness` (`N = 2`, `m = 1`, `b = ![3]`,
`A xStar = b`), running the distributed scheme with unsplit local offset
`b_loc := fun _ ↦ twoAgentRhs` has NO fixed point with primal-dual state `twoAgentOptState`, for
any `κ : ℝ`, `ρ > 0`, `β ∈ (0, 1)`, and nonzero stepsize `γ ≠ 0`. -/
theorem unsplit_offset_not_fixedPt_twoAgent (κ : ℝ) {ρ β γ : ℝ}
    (hρ : 0 < ρ) (hβ : β ∈ Set.Ioo (0 : ℝ) 1) (hγ : γ ≠ 0)
    (z : (⊤ : SimpleGraph (Fin 2)).Dart × (Fin 2 × Fin 1) → ℝ) :
    distStep (⊤ : SimpleGraph (Fin 2)) twoAgentCost twoAgentCoupling (fun _ ↦ twoAgentRhs)
      κ ρ β γ (twoAgentOptState, z) ≠ (twoAgentOptState, z) := by
  intro hfix
  let G : SimpleGraph (Fin 2) := ⊤
  obtain ⟨hconn, _, _, _, _, _⟩ := twoAgent_problemAssumptions_witness
  rw [distStep_def] at hfix
  have h1 := congrArg Prod.fst hfix
  have h2 := congrArg Prod.snd hfix
  dsimp only at h1 h2
  have hdrift0 :
      distSlowDrift G twoAgentCost twoAgentCoupling (fun _ ↦ twoAgentRhs) κ ρ
        twoAgentOptState z = 0 := by
    have hsm :
        γ • distSlowDrift G twoAgentCost twoAgentCoupling (fun _ ↦ twoAgentRhs) κ ρ
          twoAgentOptState z = 0 := by
      have hsub := congrArg (fun u ↦ u - twoAgentOptState) h1
      simpa using hsub
    exact (smul_eq_zero.mp hsm).resolve_left hγ
  have hperp_fix :
      zPerpProj 1 G ρ β z =
        admmReducedEq G twoAgentCoupling (fun _ ↦ twoAgentRhs) ρ β twoAgentOptState := by
    have hp :=
      zPerpProj_distAdmmStep G twoAgentCoupling (fun _ ↦ twoAgentRhs) ρ β twoAgentOptState z
    rw [h2, admmReducedStep_def] at hp
    have hdiff : ((1 : Matrix _ _ ℝ) - admmReducedMatrix 1 G ρ β) *ᵥ
        (zPerpProj 1 G ρ β z).ofLp =
          admmReducedInput G twoAgentCoupling (fun _ ↦ twoAgentRhs) ρ β twoAgentOptState := by
      have hof := congrArg WithLp.ofLp hp.symm
      rw [WithLp.ofLp_toLp] at hof
      rw [Matrix.sub_mulVec, Matrix.one_mulVec]
      ext j
      have hj := congr_fun hof j
      simp only [Pi.sub_apply, Pi.add_apply] at hj ⊢
      linarith
    have heq_of := congrArg (fun v ↦ (1 - admmReducedMatrix 1 G ρ β)⁻¹ *ᵥ v) hdiff
    have hunit : IsUnit (1 - admmReducedMatrix 1 G ρ β).det :=
      (Matrix.isUnit_iff_isUnit_det _).mp
        (Optimization.isUnit_one_sub_consensusAdmmReducedMatrix G (Fin 2 × Fin 1) hρ hβ)
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hunit, Matrix.one_mulVec] at heq_of
    exact WithLp.ofLp_injective 2 heq_of
  have hred0 : distReducedDrift G twoAgentCost twoAgentCoupling (fun _ ↦ twoAgentRhs) κ ρ β
      twoAgentOptState
      (admmReducedEq G twoAgentCoupling (fun _ ↦ twoAgentRhs) ρ β twoAgentOptState) = 0 := by
    rw [← hperp_fix, ← distSlowDrift_eq_reduced G twoAgentCost twoAgentCoupling
      (fun _ ↦ twoAgentRhs) κ hρ hβ twoAgentOptState z]
    exact hdrift0
  have hb2 : (∑ _i : Fin 2, twoAgentRhs) = (2 : ℝ) • twoAgentRhs :=
    consensusAvg_const_sum_two twoAgentRhs
  rw [distReducedDrift_admmReducedEq hconn hb2 κ hρ hβ twoAgentOptState] at hred0
  have hcent0 := congrArg (fun w ↦ consensusAvg 2 1 w.snd) hred0
  rw [centralizedDrift_snd, WithLp.zero_snd, map_zero, map_add, map_smul, map_smul,
    consensusAvg_consensusDisagree, consensusAvg_consensusLift, smul_zero, zero_add] at hcent0
  have heval := congrArg (fun v : ConsensusDual 1 ↦ v 0) hcent0
  change (1 / (2 : ℝ)) *
    (coupledLin twoAgentCoupling twoAgentPrimalOpt 0 - ((2 : ℝ) • twoAgentRhs) 0) = 0 at heval
  rw [twoAgent_feas] at heval
  change (1 / (2 : ℝ)) * (3 - 2 * 3) = 0 at heval
  norm_num at heval

/-- **Counterexample 1b (convergence to the shifted constraint `A x = 2 b`, hence divergence from
`xStar`)**: on the same `twoAgent_problemAssumptions_witness`, running `distTraj` with unsplit
`b_loc := fun _ ↦ twoAgentRhs` converges for small `γ` to the saddle point solving `A xBar = 2 b`
and hence CANNOT converge to `twoAgentOptState` (solving `A xStar = b = 3`). -/
theorem unsplit_offset_not_tendsto_twoAgent {κ ρ β : ℝ}
    (hκ : 0 < κ) (hρ : 0 < ρ) (hβ : β ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ γBar > 0, ∀ γ ∈ Set.Ioo 0 γBar,
      ∀ p₀ : WithLp 2 (PrimalSpace ![2, 1] × AgentDual 2 1) ×
          ((⊤ : SimpleGraph (Fin 2)).Dart × (Fin 2 × Fin 1) → ℝ),
        ¬ Tendsto
            (fun t : ℕ ↦ (distTraj (⊤ : SimpleGraph (Fin 2)) twoAgentCost twoAgentCoupling
              (fun _ ↦ twoAgentRhs) κ ρ β γ p₀ t).1)
            atTop (𝓝 twoAgentOptState) := by
  let G : SimpleGraph (Fin 2) := ⊤
  obtain ⟨hconn, hassump, _, _, _, _⟩ := twoAgent_problemAssumptions_witness
  obtain ⟨μ, hμ, hconv⟩ := hassump.strongConvex
  let b2 : ConsensusDual 1 := (2 : ℝ) • twoAgentRhs
  obtain ⟨⟨xBar, lamBar⟩, hstdBar, _⟩ := existsUnique_stdSaddlePoint hassump b2
  let χBar : WithLp 2 (PrimalSpace ![2, 1] × AgentDual 2 1) :=
    WithLp.toLp 2 (xBar, consensusLift 2 1 lamBar)
  have hb2 : (∑ _i : Fin 2, twoAgentRhs) = b2 := consensusAvg_const_sum_two twoAgentRhs
  obtain ⟨γBar, hγBar, hdecay⟩ :=
    distTraj_primal_dual_exp_decay hconn hassump hb2 hκ hρ hβ hstdBar
  have hne : χBar ≠ twoAgentOptState := by
    intro heq
    have hfst : xBar = twoAgentPrimalOpt := congrArg (fun u ↦ u.fst) heq
    have hfeasBar : coupledLin twoAgentCoupling xBar = b2 :=
      ((isStdSaddlePoint_iff_kkt (hconv.convexOn fun _ ↦ by positivity)
        hassump.differentiable b2 xBar lamBar).1 hstdBar).2
    have hb_eq : b2 = twoAgentRhs := by rw [← hfeasBar, hfst, twoAgent_feas]
    have h0 := congrArg (fun v : ConsensusDual 1 ↦ v 0) hb_eq
    change (2 : ℝ) * 3 = 3 at h0
    norm_num at h0
  refine ⟨γBar, hγBar, fun γ hγ p₀ htend ↦ ?_⟩
  obtain ⟨a₁, _, a₂, ha₂, hbound⟩ := hdecay γ hγ p₀
  have htend_bar : Tendsto
      (fun t : ℕ ↦ (distTraj G twoAgentCost twoAgentCoupling (fun _ ↦ twoAgentRhs)
        κ ρ β γ p₀ t).1) atTop (𝓝 χBar) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hexp : Tendsto (fun t : ℕ ↦ a₁ * Real.exp (-a₂ * (t : ℝ))) atTop (𝓝 0) := by
      have hneg : Tendsto (fun t : ℕ ↦ -a₂ * (t : ℝ)) atTop atBot :=
        Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr ha₂) tendsto_natCast_atTop_atTop
      simpa using (tendsto_const_nhds (x := a₁)).mul (Real.tendsto_exp_atBot.comp hneg)
    exact squeeze_zero (fun t ↦ norm_nonneg _) hbound hexp
  exact hne (tendsto_nhds_unique htend_bar htend)

/-- **Unparenthesized dual-drift counterexample**: on `twoAgent_problemAssumptions_witness`
(`N = 2`, `m = 1`, `b = ![3]`, `A xStar = b`), the unparenthesized dual expression
`(1 / 2) • consensusLift 2 1 (coupledLin twoAgentCoupling twoAgentPrimalOpt) -
consensusLift 2 1 twoAgentRhs - κ • consensusDisagree 2 1 (consensusLift 2 1 twoAgentDualOpt)`
is nonzero at `twoAgentOptState`. -/
theorem unparenthesized_dualDrift_nonzero_twoAgent (κ : ℝ) :
    (1 / (2 : ℝ)) • consensusLift 2 1 (coupledLin twoAgentCoupling twoAgentPrimalOpt) -
      consensusLift 2 1 twoAgentRhs -
      κ • consensusDisagree 2 1 (consensusLift 2 1 twoAgentDualOpt) ≠ 0 := by
  intro h0
  rw [twoAgent_feas, consensusDisagree_consensusLift, smul_zero, sub_zero] at h0
  have heval := congrArg (fun v : AgentDual 2 1 ↦ v (0, 0)) h0
  change (1 / (2 : ℝ)) * 3 - 3 = 0 at heval
  norm_num at heval

end Counterexamples

end Papers.arxiv_2502_06763

end
