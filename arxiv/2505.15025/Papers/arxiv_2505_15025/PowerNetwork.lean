module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ke Ren, Peyman Mohajerin Esfahani, Angelos
   Georghiou, "Inverse Optimization via Learning Feasible Regions", arXiv:2505.15025 (v1,
   arXiv:2505.15025v1), https://arxiv.org/abs/2505.15025. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.ElectricalNetwork.SusceptancePTDF
public import PaperLib.Optimization.LinearProgramming.UnrestrictedDual
public import Papers.arxiv_2505_15025.SimplexMILP

/-!
# Power Network Forward Flow LP, IEEE Benchmarks, and Problem 2 MILP Reformulation

Formalization of Section 4 (`\label{sec:real}`, `\eqref{app:model}`, `\label{learningnetwork}`),
Appendix F (`\label{app:ieee14}`), and Appendix G (`\label{app:flow}`, `\eqref{refor:flow}`) of
*Inverse Optimization via Learning Feasible Regions* (`arXiv:2505.15025v1`) under standard Lean
axioms.

## Main declarations

- **Forward LP (`\eqref{app:model}`)**: `PowerNetworkTopology`,
  `PowerNetworkTopology.incidenceMatrix`, `PowerNetworkTopology.genMatrix`,
  `isPowerFlowFeasible`, `isPowerFlowProjectedFeasible`, `powerFlowOptVal`,
  `powerFlowOptVal_eq_top_iff`, `isPowerFlowOptimal`,
  `IsPowerFlowOptimal.dotProduct_eq_powerFlowOptVal`,
  `sum_gen_eq_sum_demand_of_isPowerFlowFeasible`, `exists_isPowerFlowOptimal_of_feasible`.
- **Benchmarks (`\label{sec:real}`, `\label{app:ieee14}`)**: `fiveBusNetwork`, `fiveBusGenCap`,
  `fiveBusLineCap`, `fiveBusTrainingDemandBox`, `fiveBusTrainingCostBox`,
  `exists_isPowerFlowFeasible_fiveBus_of_mem_box`, `not_isPowerFlowFeasible_fiveBus_overDemand`,
  `powerFlowOptVal_fiveBus_overDemand_eq_top`, `ieee14Network`, `ieee14GenCap`, `ieee14LineCap`,
  `ieee14TrainingDemandBox`, `ieee14TrainingCostBox`,
  `exists_isPowerFlowFeasible_ieee14_of_mem_box`.
- **Problem 2 MILP (`\label{app:flow}`, `\eqref{refor:flow}`)**: `boxMatrix`, `problem2H`,
  `problem2h`, `problem2G`, `problem2g`, `isProblem2ForwardFeasible`, `isProblem2ForwardOptimal`,
  `problem2Constraint`, `problem2Constraint_le_zero_iff`,
  `isProblem2ForwardOptimal_iff_mem_forwardArgmin`, `problem2PredSqFeasible`,
  `problem2PredSqOptVal`, `problem2PredSqOptVal_lt_top_of_demand_mem_box`,
  `repairedFlowMILPSampleFeasible`, `repairedFlowMILPFeasible`, `repairedFlowMILPOptVal`,
  `isProblem2ForwardOptimal_iff_exists_repairedFlowMILPSampleFeasible`,
  `repairedFlowMILPOptVal_eq_problem2PredSqOptVal`,
  `repairedFlowMILPSampleFeasible_mccormick_iff`.
- **Erratum (`\eqref{refor:flow}`)**: `origFlowMILPSampleFeasible`, `origFlowMILPFeasible`,
  `origFlowMILPOptVal`, `erratum_refor_flow_disproof`, `erratum_refor_flow_disproof_posCost`,
  `erratum_refor_flow_disproof_section4Boxes`.

## Source correspondence

- `ICML_2025_CameraReady.tex`, Section 4 (`\label{sec:real}`, lines 573--675): `\eqref{app:model}`,
  5-bus data, and Problem 2 (`\label{learningnetwork}`). Figure assets `PowerNetwork2.pdf` and
  `14bus.pdf` are absent from the local LaTeX source archive; `fiveBusNetwork` instantiates a
  5-bus cycle with generators at `0, 2, 4` and `ieee14Network` instantiates the standard 20-branch
  IEEE 14-bus graph with generators at `1, 7, 12`.
- `ICML_2025_CameraReady.tex`, Appendix F (`\label{app:ieee14}`, lines 991--1029): IEEE 14-bus data.
- `ICML_2025_CameraReady.tex`, Appendix G (`\label{app:flow}`, lines 1033--1059): Problem 2
  forward LP (lines 1036--1043) and MILP reformulation `\eqref{refor:flow}` (lines 1046--1058).
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2505_15025

/-! ### 1. Power Network Topology and Forward Flow LP -/

section ForwardModel

/-- Directed power network topology with `nBus` buses, `nGen` generators, and `nLine` lines. -/
@[ext]
structure PowerNetworkTopology (nBus nGen nLine : ℕ) where
  /-- Bus hosting each generator. -/
  genBus : Fin nGen → Fin nBus
  /-- Origin (sending) bus of each directed transmission line. -/
  lineFrom : Fin nLine → Fin nBus
  /-- Destination (receiving) bus of each directed transmission line. -/
  lineTo : Fin nLine → Fin nBus

/-- Directed bus-line incidence matrix with `+1` at `lineTo m` and `-1` at `lineFrom m`. -/
def PowerNetworkTopology.incidenceMatrix {nBus nGen nLine : ℕ}
    (net : PowerNetworkTopology nBus nGen nLine) : Matrix (Fin nBus) (Fin nLine) ℝ :=
  ElectricalNetwork.directedIncidenceMatrix net.lineFrom net.lineTo
lemma PowerNetworkTopology.incidenceMatrix_def {nBus nGen nLine : ℕ}
    (net : PowerNetworkTopology nBus nGen nLine) :
    net.incidenceMatrix = ElectricalNetwork.directedIncidenceMatrix net.lineFrom net.lineTo := rfl
@[simp, grind =] lemma PowerNetworkTopology.incidenceMatrix_apply {nBus nGen nLine : ℕ}
    (net : PowerNetworkTopology nBus nGen nLine) (r : Fin nBus) (m : Fin nLine) :
    net.incidenceMatrix r m =
      (if r = net.lineTo m then (1 : ℝ) else 0) - (if r = net.lineFrom m then 1 else 0) := rfl

/-- Generator-to-bus incidence matrix with entry `1` when generator `n` sits at bus `r`. -/
def PowerNetworkTopology.genMatrix {nBus nGen nLine : ℕ}
    (net : PowerNetworkTopology nBus nGen nLine) : Matrix (Fin nBus) (Fin nGen) ℝ :=
  ElectricalNetwork.assignmentMatrix net.genBus
lemma PowerNetworkTopology.genMatrix_def {nBus nGen nLine : ℕ}
    (net : PowerNetworkTopology nBus nGen nLine) :
    net.genMatrix = ElectricalNetwork.assignmentMatrix net.genBus := rfl
@[simp, grind =] lemma PowerNetworkTopology.genMatrix_apply {nBus nGen nLine : ℕ}
    (net : PowerNetworkTopology nBus nGen nLine) (r : Fin nBus) (n : Fin nGen) :
    net.genMatrix r n = if net.genBus n = r then 1 else 0 :=
  ElectricalNetwork.assignmentMatrix_apply net.genBus r n

/-- Primal feasibility for the forward network flow LP: generator outputs `x` lie in `[0, C n]`,
line flows `f` satisfy `|f m| ≤ fBar m`, and nodal generation plus incoming flows balances
outgoing flows plus nodal demand at every bus `r`. -/
def isPowerFlowFeasible {nBus nGen nLine : ℕ} (net : PowerNetworkTopology nBus nGen nLine)
    (C : Fin nGen → ℝ) (fBar : Fin nLine → ℝ) (demand : Fin nBus → ℝ)
    (x : Fin nGen → ℝ) (f : Fin nLine → ℝ) : Prop :=
  (∀ n, 0 ≤ x n ∧ x n ≤ C n) ∧ (∀ m, |f m| ≤ fBar m) ∧
  (∀ r, (∑ n with net.genBus n = r, x n) + (∑ m with net.lineTo m = r, f m) =
    (∑ m with net.lineFrom m = r, f m) + demand r)
lemma isPowerFlowFeasible_def {nBus nGen nLine : ℕ} (net : PowerNetworkTopology nBus nGen nLine)
    (C : Fin nGen → ℝ) (fBar : Fin nLine → ℝ) (demand : Fin nBus → ℝ) (x : Fin nGen → ℝ)
    (f : Fin nLine → ℝ) : isPowerFlowFeasible net C fBar demand x f =
      ((∀ n, 0 ≤ x n ∧ x n ≤ C n) ∧ (∀ m, |f m| ≤ fBar m) ∧ (∀ r,
        (∑ n with net.genBus n = r, x n) + (∑ m with net.lineTo m = r, f m) =
          (∑ m with net.lineFrom m = r, f m) + demand r)) := rfl
@[simp, grind =] lemma isPowerFlowFeasible_iff {nBus nGen nLine : ℕ}
    {net : PowerNetworkTopology nBus nGen nLine} {C : Fin nGen → ℝ} {fBar : Fin nLine → ℝ}
    {demand : Fin nBus → ℝ} {x : Fin nGen → ℝ} {f : Fin nLine → ℝ} :
    isPowerFlowFeasible net C fBar demand x f ↔ (∀ n, 0 ≤ x n ∧ x n ≤ C n) ∧
      (∀ m, |f m| ≤ fBar m) ∧ (∀ r, (∑ n with net.genBus n = r, x n) +
        (∑ m with net.lineTo m = r, f m) = (∑ m with net.lineFrom m = r, f m) + demand r) := .rfl

/-- Equivalent matrix formulation of forward network flow primal feasibility. -/
theorem isPowerFlowFeasible_iff_matrix {nBus nGen nLine : ℕ}
    {net : PowerNetworkTopology nBus nGen nLine} {C : Fin nGen → ℝ} {fBar : Fin nLine → ℝ}
    {demand : Fin nBus → ℝ} {x : Fin nGen → ℝ} {f : Fin nLine → ℝ} :
    isPowerFlowFeasible net C fBar demand x f ↔
      (∀ n, 0 ≤ x n ∧ x n ≤ C n) ∧ (∀ m, -fBar m ≤ f m ∧ f m ≤ fBar m) ∧
      net.genMatrix *ᵥ x + net.incidenceMatrix *ᵥ f = demand := by
  have hgen (r : Fin nBus) : (net.genMatrix *ᵥ x) r = ∑ n with net.genBus n = r, x n := by
    rw [Matrix.mulVec, dotProduct, Finset.sum_filter]
    exact Finset.sum_congr rfl fun n _ ↦ by simp [PowerNetworkTopology.genMatrix_apply]
  have hinc (r : Fin nBus) : (net.incidenceMatrix *ᵥ f) r =
      (∑ m with net.lineTo m = r, f m) - (∑ m with net.lineFrom m = r, f m) := by
    rw [Matrix.mulVec, dotProduct, Finset.sum_filter, Finset.sum_filter, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    simp only [PowerNetworkTopology.incidenceMatrix_apply, sub_mul, ite_mul, one_mul, zero_mul]
    congr 1 <;> refine ite_congr (propext eq_comm) (fun _ ↦ rfl) (fun _ ↦ rfl)
  rw [isPowerFlowFeasible_iff]
  refine and_congr_right' (and_congr (forall_congr' fun _ ↦ abs_le) ?_)
  rw [funext_iff]; refine forall_congr' fun r ↦ ?_; rw [Pi.add_apply, hgen r, hinc r]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Global generation-equals-demand conservation for any feasible network flow. -/
theorem sum_gen_eq_sum_demand_of_isPowerFlowFeasible {nBus nGen nLine : ℕ}
    {net : PowerNetworkTopology nBus nGen nLine} {C : Fin nGen → ℝ} {fBar : Fin nLine → ℝ}
    {demand : Fin nBus → ℝ} {x : Fin nGen → ℝ} {f : Fin nLine → ℝ}
    (h : isPowerFlowFeasible net C fBar demand x f) :
    ∑ n : Fin nGen, x n = ∑ r : Fin nBus, demand r := by
  have hmat := (isPowerFlowFeasible_iff_matrix.mp h).2.2
  have hsum := congrArg (fun v : Fin nBus → ℝ ↦ ∑ r : Fin nBus, v r) hmat
  simp only [Pi.add_apply, Finset.sum_add_distrib] at hsum
  have hinc : ∑ r : Fin nBus, (net.incidenceMatrix *ᵥ f) r = 0 :=
    ElectricalNetwork.sum_directedIncidenceMatrix_mulVec net.lineFrom net.lineTo f
  have hgen : ∑ r : Fin nBus, (net.genMatrix *ᵥ x) r = ∑ n : Fin nGen, x n :=
    ElectricalNetwork.sum_assignmentMatrix_mulVec net.genBus x
  linarith

/-- Necessary total-demand capacity bounds for forward network flow feasibility. -/
theorem sum_demand_bounds_of_isPowerFlowFeasible {nBus nGen nLine : ℕ}
    {net : PowerNetworkTopology nBus nGen nLine} {C : Fin nGen → ℝ} {fBar : Fin nLine → ℝ}
    {demand : Fin nBus → ℝ} {x : Fin nGen → ℝ} {f : Fin nLine → ℝ}
    (h : isPowerFlowFeasible net C fBar demand x f) :
    0 ≤ ∑ r : Fin nBus, demand r ∧ ∑ r : Fin nBus, demand r ≤ ∑ n : Fin nGen, C n := by
  rw [← sum_gen_eq_sum_demand_of_isPowerFlowFeasible h]
  exact ⟨Finset.sum_nonneg fun n _ ↦ (h.1 n).1, Finset.sum_le_sum fun n _ ↦ (h.1 n).2⟩

/-- Projected generator feasibility: there exist admissible line flows `f` balancing `x` and
`demand`. -/
def isPowerFlowProjectedFeasible {nBus nGen nLine : ℕ}
    (net : PowerNetworkTopology nBus nGen nLine) (C : Fin nGen → ℝ) (fBar : Fin nLine → ℝ)
    (demand : Fin nBus → ℝ) (x : Fin nGen → ℝ) : Prop :=
  ∃ f : Fin nLine → ℝ, isPowerFlowFeasible net C fBar demand x f
lemma isPowerFlowProjectedFeasible_def {nBus nGen nLine : ℕ}
    (net : PowerNetworkTopology nBus nGen nLine) (C : Fin nGen → ℝ) (fBar : Fin nLine → ℝ)
    (demand : Fin nBus → ℝ) (x : Fin nGen → ℝ) : isPowerFlowProjectedFeasible net C fBar demand x =
      ∃ f : Fin nLine → ℝ, isPowerFlowFeasible net C fBar demand x f := rfl
@[simp, grind =] lemma isPowerFlowProjectedFeasible_iff {nBus nGen nLine : ℕ}
    {net : PowerNetworkTopology nBus nGen nLine} {C : Fin nGen → ℝ} {fBar : Fin nLine → ℝ}
    {demand : Fin nBus → ℝ} {x : Fin nGen → ℝ} : isPowerFlowProjectedFeasible net C fBar demand x ↔
      ∃ f : Fin nLine → ℝ, isPowerFlowFeasible net C fBar demand x f := .rfl

/-- Extended-real optimal generation cost of the forward network flow LP (`⊤` when infeasible). -/
noncomputable def powerFlowOptVal {nBus nGen nLine : ℕ}
    (net : PowerNetworkTopology nBus nGen nLine) (genCap : Fin nGen → ℝ) (lineCap : Fin nLine → ℝ)
    (cost : Fin nGen → ℝ) (demand : Fin nBus → ℝ) : EReal :=
  sInf ((fun xf : (Fin nGen → ℝ) × (Fin nLine → ℝ) ↦ ((cost ⬝ᵥ xf.1 : ℝ) : EReal)) ''
    {xf | isPowerFlowFeasible net genCap lineCap demand xf.1 xf.2})
lemma powerFlowOptVal_def {nBus nGen nLine : ℕ}
    (net : PowerNetworkTopology nBus nGen nLine) (genCap : Fin nGen → ℝ) (lineCap : Fin nLine → ℝ)
    (cost : Fin nGen → ℝ) (demand : Fin nBus → ℝ) :
    powerFlowOptVal net genCap lineCap cost demand =
      sInf ((fun xf : (Fin nGen → ℝ) × (Fin nLine → ℝ) ↦ ((cost ⬝ᵥ xf.1 : ℝ) : EReal)) ''
        {xf | isPowerFlowFeasible net genCap lineCap demand xf.1 xf.2}) := rfl

/-- `powerFlowOptVal` equals `⊤` if and only if the forward network flow LP is infeasible. -/
theorem powerFlowOptVal_eq_top_iff {nBus nGen nLine : ℕ}
    {net : PowerNetworkTopology nBus nGen nLine} {genCap : Fin nGen → ℝ}
    {lineCap : Fin nLine → ℝ} {cost : Fin nGen → ℝ} {demand : Fin nBus → ℝ} :
    powerFlowOptVal net genCap lineCap cost demand = ⊤ ↔
      ¬ ∃ x f, isPowerFlowFeasible net genCap lineCap demand x f := by
  constructor
  · rintro htop ⟨x, f, hfeas⟩
    have hle : powerFlowOptVal net genCap lineCap cost demand ≤ ((cost ⬝ᵥ x : ℝ) : EReal) :=
      sInf_le ⟨(x, f), hfeas, rfl⟩
    rw [htop] at hle
    exact absurd hle (not_le_of_gt (EReal.coe_lt_top _))
  · intro hno
    have hemp : ((fun xf : (Fin nGen → ℝ) × (Fin nLine → ℝ) ↦ ((cost ⬝ᵥ xf.1 : ℝ) : EReal)) ''
        {xf | isPowerFlowFeasible net genCap lineCap demand xf.1 xf.2}) = ∅ := by
      ext v; simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false,
        not_exists, not_and]
      rintro ⟨x, f⟩ hfeas _
      exact hno ⟨x, f, hfeas⟩
    rw [powerFlowOptVal, hemp, sInf_empty]

/-- Primal optimality for the forward network flow LP. -/
def isPowerFlowOptimal {nBus nGen nLine : ℕ} (net : PowerNetworkTopology nBus nGen nLine)
    (C : Fin nGen → ℝ) (fBar : Fin nLine → ℝ) (cost : Fin nGen → ℝ) (demand : Fin nBus → ℝ)
    (x : Fin nGen → ℝ) (f : Fin nLine → ℝ) : Prop :=
  isPowerFlowFeasible net C fBar demand x f ∧
    ∀ x' f', isPowerFlowFeasible net C fBar demand x' f' → cost ⬝ᵥ x ≤ cost ⬝ᵥ x'
lemma isPowerFlowOptimal_def {nBus nGen nLine : ℕ} (net : PowerNetworkTopology nBus nGen nLine)
    (C : Fin nGen → ℝ) (fBar : Fin nLine → ℝ) (cost : Fin nGen → ℝ) (demand : Fin nBus → ℝ)
    (x : Fin nGen → ℝ) (f : Fin nLine → ℝ) : isPowerFlowOptimal net C fBar cost demand x f =
      (isPowerFlowFeasible net C fBar demand x f ∧
        ∀ x' f', isPowerFlowFeasible net C fBar demand x' f' → cost ⬝ᵥ x ≤ cost ⬝ᵥ x') := rfl
@[simp, grind =] lemma isPowerFlowOptimal_iff {nBus nGen nLine : ℕ}
    {net : PowerNetworkTopology nBus nGen nLine} {C : Fin nGen → ℝ} {fBar : Fin nLine → ℝ}
    {cost : Fin nGen → ℝ} {demand : Fin nBus → ℝ} {x : Fin nGen → ℝ} {f : Fin nLine → ℝ} :
    isPowerFlowOptimal net C fBar cost demand x f ↔ (isPowerFlowFeasible net C fBar demand x f ∧
      ∀ x' f', isPowerFlowFeasible net C fBar demand x' f' → cost ⬝ᵥ x ≤ cost ⬝ᵥ x') := .rfl

/-- Any optimal schedule attains `powerFlowOptVal` in `EReal`. -/
theorem IsPowerFlowOptimal.dotProduct_eq_powerFlowOptVal {nBus nGen nLine : ℕ}
    {net : PowerNetworkTopology nBus nGen nLine} {genCap : Fin nGen → ℝ}
    {lineCap : Fin nLine → ℝ} {cost : Fin nGen → ℝ} {demand : Fin nBus → ℝ}
    {x : Fin nGen → ℝ} {f : Fin nLine → ℝ}
    (hopt : isPowerFlowOptimal net genCap lineCap cost demand x f) :
    ((cost ⬝ᵥ x : ℝ) : EReal) = powerFlowOptVal net genCap lineCap cost demand := by
  refine le_antisymm ?_ (sInf_le ⟨(x, f), hopt.1, rfl⟩)
  refine le_sInf ?_
  rintro _ ⟨⟨x', f'⟩, h', rfl⟩
  exact EReal.coe_le_coe_iff.mpr (hopt.2 x' f' h')

/-- Any feasible instance of the forward network flow LP attains a global optimum. -/
theorem exists_isPowerFlowOptimal_of_feasible {nBus nGen nLine : ℕ}
    (net : PowerNetworkTopology nBus nGen nLine) (C : Fin nGen → ℝ) (fBar : Fin nLine → ℝ)
    (cost : Fin nGen → ℝ) (demand : Fin nBus → ℝ)
    (hfeas : ∃ x f, isPowerFlowFeasible net C fBar demand x f) :
    ∃ x f, isPowerFlowOptimal net C fBar cost demand x f := by
  let S : Set ((Fin nGen → ℝ) × (Fin nLine → ℝ)) :=
    {p | isPowerFlowFeasible net C fBar demand p.1 p.2}
  let B : Set ((Fin nGen → ℝ) × (Fin nLine → ℝ)) :=
    (Set.univ.pi fun n ↦ Set.Icc 0 (C n)) ×ˢ (Set.univ.pi fun m ↦ Set.Icc (-fBar m) (fBar m))
  let Lbal : ((Fin nGen → ℝ) × (Fin nLine → ℝ)) →ₗ[ℝ] (Fin nBus → ℝ) :=
    { toFun p := net.genMatrix *ᵥ p.1 + net.incidenceMatrix *ᵥ p.2
      map_add' p q := by simp [Matrix.mulVec_add]; abel
      map_smul' a p := by simp [Matrix.mulVec_smul] }
  let Lobj : ((Fin nGen → ℝ) × (Fin nLine → ℝ)) →ₗ[ℝ] ℝ :=
    { toFun p := cost ⬝ᵥ p.1
      map_add' p q := by simp [dotProduct_add]
      map_smul' a p := by simp [dotProduct_smul] }
  have hB : IsCompact B :=
    (isCompact_univ_pi fun _ ↦ isCompact_Icc).prod (isCompact_univ_pi fun _ ↦ isCompact_Icc)
  have hS_eq : S = B ∩ Lbal ⁻¹' {demand} := by
    ext p; simp only [S, B, Lbal, Set.mem_ofPred_eq, isPowerFlowFeasible_iff_matrix,
      Set.mem_inter_iff, Set.mem_prod, Set.mem_pi, Set.mem_univ, forall_const, Set.mem_Icc,
      Set.mem_preimage, Set.mem_singleton_iff, LinearMap.coe_mk, AddHom.coe_mk, and_assoc]
  have hS_closed : IsClosed S := by
    rw [hS_eq]; exact IsClosed.inter (IsClosed.prod (isClosed_set_pi fun _ _ ↦ isClosed_Icc)
      (isClosed_set_pi fun _ _ ↦ isClosed_Icc))
      (isClosed_singleton.preimage Lbal.continuous_of_finiteDimensional)
  obtain ⟨x₀, f₀, hx₀⟩ := hfeas
  obtain ⟨⟨x, f⟩, hmem, hmin⟩ := (hB.of_isClosed_subset hS_closed
    (fun _ hp ↦ (hS_eq ▸ hp).1)).exists_isMinOn ⟨⟨x₀, f₀⟩, hx₀⟩
    Lobj.continuous_of_finiteDimensional.continuousOn
  exact ⟨x, f, hmem, fun x' f' h' ↦ hmin (show (x', f') ∈ S from h')⟩

end ForwardModel

/-! ### 2. Concrete 5-Bus and IEEE 14-Bus Benchmarks -/

section ConcreteBenchmarks

/-- 5-bus benchmark network with generators at buses `0, 2, 4` (nodes 1, 3, 5) and five directed
lines forming the 5-cycle `0 → 1 → 2 → 3 → 4 → 0`. -/
def fiveBusNetwork : PowerNetworkTopology 5 3 5 where
  genBus := ![0, 2, 4]; lineFrom := ![0, 1, 2, 3, 4]; lineTo := ![1, 2, 3, 4, 0]

/-- Generator capacity `C_n = 3.5` on the 5-bus network. -/
def fiveBusGenCap : Fin 3 → ℝ := fun _ ↦ 3.5

/-- Transmission capacity `\bar f_m = 3.5` on the 5-bus network. -/
def fiveBusLineCap : Fin 5 → ℝ := fun _ ↦ 3.5

/-- Training demand box for the 5-bus system. -/
def fiveBusTrainingDemandBox : Set (Fin 5 → ℝ) :=
  {d | d 0 ∈ Set.Icc 0.3 1.5 ∧ d 1 ∈ Set.Icc 0.36 1.8 ∧ d 2 ∈ Set.Icc 0.42 2.1 ∧
    d 3 ∈ Set.Icc 0.48 2.4 ∧ d 4 ∈ Set.Icc 0.54 2.7}

/-- Training cost box for the 5-bus system. -/
def fiveBusTrainingCostBox : Set (Fin 3 → ℝ) :=
  {c | c 0 ∈ Set.Icc 0.2 1 ∧ c 1 ∈ Set.Icc 0.2 0.5 ∧ c 2 ∈ Set.Icc 1 2}

/-- Zero demand is feasible on the 5-bus network. -/
theorem exists_isPowerFlowFeasible_fiveBus_zero :
    ∃ x f, isPowerFlowFeasible fiveBusNetwork fiveBusGenCap fiveBusLineCap 0 x f :=
  ⟨0, 0, fun _ ↦ ⟨le_rfl, by norm_num [fiveBusGenCap]⟩,
    fun _ ↦ by norm_num [fiveBusLineCap], fun _ ↦ by simp⟩

/-- Every demand vector in `fiveBusTrainingDemandBox` admits a feasible power flow schedule on
`fiveBusNetwork`. -/
theorem exists_isPowerFlowFeasible_fiveBus_of_mem_box {d : Fin 5 → ℝ}
    (hd : d ∈ fiveBusTrainingDemandBox) :
    ∃ x f, isPowerFlowFeasible fiveBusNetwork fiveBusGenCap fiveBusLineCap d x f := by
  obtain ⟨hd0, hd1, hd2, hd3, hd4⟩ := hd
  let s : ℝ := max 0 (d 2 + d 3 + d 4 - 7)
  let t : ℝ := max 0 (d 2 + d 3 - 3.5)
  let x : Fin 3 → ℝ := fun n ↦
    if n = 0 then d 0 + d 1 + s else if n = 1 then d 2 + d 3 - t else d 4 + t - s
  let f : Fin 5 → ℝ := fun m ↦
    if m = 0 then d 1 else if m = 2 then d 3 - t else if m = 3 then -t else if m = 4 then -s
    else 0
  have hs0 : 0 ≤ s := le_max_left _ _
  have hs_up : s ≤ 0.2 := max_le (by norm_num) (by linarith [hd2.2, hd3.2, hd4.2])
  have ht0 : 0 ≤ t := le_max_left _ _
  have ht_up : t ≤ 1 := max_le (by norm_num) (by linarith [hd2.2, hd3.2])
  have ht_le : t ≤ d 2 + d 3 := max_le (by linarith [hd2.1, hd3.1]) (by linarith)
  have ht_ge : d 2 + d 3 - 3.5 ≤ t := le_max_right _ _
  have hx2_bounds : 0 ≤ d 4 + t - s ∧ d 4 + t - s ≤ 3.5 := by
    rcases le_total (d 2 + d 3 + d 4) 7 with hsum | hsum
    · have hs_eq : s = 0 := max_eq_left (by linarith)
      have ht_le' : t ≤ 3.5 - d 4 := max_le (by linarith [hd4.2]) (by linarith)
      rw [hs_eq]; exact ⟨by linarith [hd4.1], by linarith⟩
    · have hs_eq : s = d 2 + d 3 + d 4 - 7 := max_eq_right (by linarith)
      have ht_eq : t = d 2 + d 3 - 3.5 := max_eq_right (by linarith [hd4.2])
      rw [hs_eq, ht_eq]; exact ⟨by linarith, by linarith⟩
  refine ⟨x, f, fun n ↦ ?_, fun m ↦ ?_, fun r ↦ ?_⟩
  · fin_cases n <;> simp only [x, fiveBusGenCap, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Fin.isValue, Fin.reduceEq, ↓reduceIte]
    · exact ⟨by linarith [hd0.1, hd1.1], by linarith [hd0.2, hd1.2]⟩
    · exact ⟨by linarith, by linarith⟩
    · exact hx2_bounds
  · fin_cases m <;> simp only [f, fiveBusLineCap, abs_le, Fin.zero_eta, Fin.mk_one,
      Fin.reduceFinMk, Fin.isValue, Fin.reduceEq, ↓reduceIte]
    · exact ⟨by linarith [hd1.1], by linarith [hd1.2]⟩
    · norm_num
    · exact ⟨by linarith [hd2.2, ht_ge], by linarith [hd3.2]⟩
    · exact ⟨by linarith, by linarith⟩
    · exact ⟨by linarith, by linarith⟩
  · simp only [Finset.sum_filter, Fin.sum_univ_three, Fin.sum_univ_five]
    fin_cases r <;> simp [fiveBusNetwork, x, f] <;> ring

/-- Explicit positive-demand feasibility witness on the 5-bus system at the lower corner of
`fiveBusTrainingDemandBox`. -/
theorem exists_isPowerFlowFeasible_fiveBus_minDemand :
    ∃ x f, isPowerFlowFeasible fiveBusNetwork fiveBusGenCap fiveBusLineCap
      ![0.3, 0.36, 0.42, 0.48, 0.54] x f :=
  exists_isPowerFlowFeasible_fiveBus_of_mem_box ⟨⟨le_rfl, by norm_num⟩, ⟨le_rfl, by norm_num⟩,
    ⟨le_rfl, by norm_num⟩, ⟨le_rfl, by norm_num⟩, ⟨le_rfl, by norm_num⟩⟩

/-- Infeasibility witness on the 5-bus system when total demand exceeds `3 * 3.5 = 10.5`. -/
theorem not_isPowerFlowFeasible_fiveBus_overDemand :
    ¬ ∃ x f, isPowerFlowFeasible fiveBusNetwork fiveBusGenCap fiveBusLineCap
      ![3, 2, 2, 2, 2] x f := by
  rintro ⟨x, f, h⟩
  have hle := (sum_demand_bounds_of_isPowerFlowFeasible h).2
  norm_num [fiveBusGenCap, Fin.sum_univ_five, Fin.sum_univ_three] at hle

/-- Over-demand on the 5-bus system yields `powerFlowOptVal = ⊤`. -/
theorem powerFlowOptVal_fiveBus_overDemand_eq_top (cost : Fin 3 → ℝ) :
    powerFlowOptVal fiveBusNetwork fiveBusGenCap fiveBusLineCap cost ![3, 2, 2, 2, 2] = ⊤ :=
  powerFlowOptVal_eq_top_iff.mpr not_isPowerFlowFeasible_fiveBus_overDemand

/-- IEEE 14-bus benchmark network with three generators at buses 2, 8, and 13 (indices `1, 7, 12`)
and the standard 20 transmission lines. -/
def ieee14Network : PowerNetworkTopology 14 3 20 where
  genBus := ![1, 7, 12]
  lineFrom := ![0, 0, 1, 1, 1, 2, 3, 3, 3, 4, 5, 5, 5, 6, 6, 8, 8, 9, 11, 12]
  lineTo := ![1, 4, 2, 3, 4, 3, 4, 6, 8, 5, 10, 11, 12, 7, 8, 9, 13, 10, 12, 13]

/-- Generator capacity `C_n = 3.6` on the IEEE 14-bus network. -/
def ieee14GenCap : Fin 3 → ℝ := fun _ ↦ 3.6

/-- Transmission capacity `\bar f_m = 3` on the IEEE 14-bus network. -/
def ieee14LineCap : Fin 20 → ℝ := fun _ ↦ 3

/-- Training demand box for the IEEE 14-bus system. -/
def ieee14TrainingDemandBox : Set (Fin 14 → ℝ) :=
  {d | d 0 ∈ Set.Icc 0.14 0.7 ∧ d 1 ∈ Set.Icc 0.14 0.7 ∧ d 2 ∈ Set.Icc 0.16 0.8 ∧
    d 3 ∈ Set.Icc 0.16 0.8 ∧ d 4 ∈ Set.Icc 0.14 0.7 ∧ d 5 ∈ Set.Icc 0.1 0.5 ∧
    d 6 ∈ Set.Icc 0.16 0.8 ∧ d 7 ∈ Set.Icc 0.54 2.7 ∧ d 8 ∈ Set.Icc 0.1 0.2 ∧
    d 9 ∈ Set.Icc 0.12 0.6 ∧ d 10 ∈ Set.Icc 0.12 0.6 ∧ d 11 ∈ Set.Icc 0.1 0.5 ∧
    d 12 ∈ Set.Icc 0.1 0.5 ∧ d 13 ∈ Set.Icc 0.12 0.6}

/-- Training cost box for generators at nodes 2, 8, and 13 of the IEEE 14-bus system. -/
def ieee14TrainingCostBox : Set (Fin 3 → ℝ) :=
  {c | c 0 ∈ Set.Icc 0.2 0.5 ∧ c 1 ∈ Set.Icc 1 2 ∧ c 2 ∈ Set.Icc 0.2 1}

/-- Zero demand is feasible on the IEEE 14-bus network. -/
theorem exists_isPowerFlowFeasible_ieee14_zero :
    ∃ x f, isPowerFlowFeasible ieee14Network ieee14GenCap ieee14LineCap 0 x f :=
  ⟨0, 0, fun _ ↦ ⟨le_rfl, by norm_num [ieee14GenCap]⟩,
    fun _ ↦ by norm_num [ieee14LineCap], fun _ ↦ by simp⟩

private lemma ieee14_sum_fin20 (f : Fin 20 → ℝ) :
    (∑ m : Fin 20, f m) = f 0 + (f 1 + (f 2 + (f 3 + (f 4 + (f 5 + (f 6 + (f 7 + (f 8 +
      (f 9 + (f 10 + (f 11 + (f 12 + (f 13 + (f 14 + (f 15 + (f 16 + (f 17 +
      (f 18 + f 19)))))))))))))))))) := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]; rfl

/-- Every demand vector in `ieee14TrainingDemandBox` admits a feasible power flow schedule on
`ieee14Network`. -/
theorem exists_isPowerFlowFeasible_ieee14_of_mem_box {d : Fin 14 → ℝ}
    (hd : d ∈ ieee14TrainingDemandBox) :
    ∃ x f, isPowerFlowFeasible ieee14Network ieee14GenCap ieee14LineCap d x f := by
  rcases hd with ⟨hd0, hd1, hd2, hd3, hd4, hd5, hd6, hd7, hd8, hd9, hd10, hd11, hd12, hd13⟩
  let s : ℝ := max 0 (d 0 + d 1 + d 2 + d 3 + d 4 + d 8 + d 9 - 3.6)
  have hs0 : 0 ≤ s := le_max_left _ _
  have hs_up : s ≤ 0.9 := max_le (by norm_num)
    (by linarith [hd0.2, hd1.2, hd2.2, hd3.2, hd4.2, hd8.2, hd9.2])
  let x : Fin 3 → ℝ := fun n ↦ if n = 0 then d 0 + d 1 + d 2 + d 3 + d 4 + d 8 + d 9 - s
    else if n = 1 then d 6 + d 7 else d 5 + d 10 + d 11 + d 12 + d 13 + s
  let f : Fin 20 → ℝ := fun m ↦
    if m = 0 then -d 0 else if m = 2 then d 2 else if m = 3 then d 3 + d 8 + d 9
    else if m = 4 then d 4 - s else if m = 8 then d 8 + d 9 else if m = 9 then -s
    else if m = 10 then d 10 else if m = 12 then -(d 5 + d 10 + s) else if m = 13 then -d 6
    else if m = 15 then d 9 else if m = 18 then -d 11 else if m = 19 then d 13 else 0
  have hx0_bounds : 0 ≤ d 0 + d 1 + d 2 + d 3 + d 4 + d 8 + d 9 - s ∧
      d 0 + d 1 + d 2 + d 3 + d 4 + d 8 + d 9 - s ≤ 3.6 := by
    rcases le_total (d 0 + d 1 + d 2 + d 3 + d 4 + d 8 + d 9) 3.6 with hsum | hsum
    · have hs_eq : s = 0 := max_eq_left (by linarith)
      rw [hs_eq]; exact ⟨by linarith [hd0.1, hd1.1, hd2.1, hd3.1, hd4.1, hd8.1, hd9.1], by linarith⟩
    · have hs_eq : s = d 0 + d 1 + d 2 + d 3 + d 4 + d 8 + d 9 - 3.6 := max_eq_right (by linarith)
      rw [hs_eq]; exact ⟨by norm_num, by linarith⟩
  refine ⟨x, f, fun n ↦ ?_, fun m ↦ ?_, fun r ↦ ?_⟩
  · fin_cases n <;> simp only [x, ieee14GenCap, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Fin.isValue, Fin.reduceEq, ↓reduceIte]
    · exact hx0_bounds
    · exact ⟨by linarith [hd6.1, hd7.1], by linarith [hd6.2, hd7.2]⟩
    · exact ⟨by linarith [hd5.1, hd10.1, hd11.1, hd12.1, hd13.1],
        by linarith [hd5.2, hd10.2, hd11.2, hd12.2, hd13.2]⟩
  · fin_cases m <;> simp only [f, ieee14LineCap, abs_le, Fin.zero_eta, Fin.mk_one,
      Fin.reduceFinMk, Fin.isValue, Fin.reduceEq, ↓reduceIte] <;> exact ⟨by linarith [hd0.1,
        hd0.2, hd2.1, hd2.2, hd3.1, hd3.2, hd4.1, hd4.2, hd5.1, hd5.2, hd6.1, hd6.2, hd8.1,
        hd8.2, hd9.1, hd9.2, hd10.1, hd10.2, hd11.1, hd11.2, hd13.1, hd13.2], by linarith [hd0.1,
        hd0.2, hd2.1, hd2.2, hd3.1, hd3.2, hd4.1, hd4.2, hd5.1, hd5.2, hd6.1, hd6.2, hd8.1,
        hd8.2, hd9.1, hd9.2, hd10.1, hd10.2, hd11.1, hd11.2, hd13.1, hd13.2]⟩
  · simp only [Finset.sum_filter, ieee14_sum_fin20, Fin.sum_univ_three]
    fin_cases r <;> simp [ieee14Network, x, f] <;> ring

/-- Positive-demand feasibility witness on the IEEE 14-bus system at the lower corner of
`ieee14TrainingDemandBox`. -/
theorem exists_isPowerFlowFeasible_ieee14_minDemand :
    ∃ x f, isPowerFlowFeasible ieee14Network ieee14GenCap ieee14LineCap
      ![0.14, 0.14, 0.16, 0.16, 0.14, 0.1, 0.16, 0.54, 0.1, 0.12, 0.12, 0.1, 0.1, 0.12] x f :=
  exists_isPowerFlowFeasible_ieee14_of_mem_box ⟨⟨le_rfl, by norm_num⟩, ⟨le_rfl, by norm_num⟩,
    ⟨le_rfl, by norm_num⟩, ⟨le_rfl, by norm_num⟩, ⟨le_rfl, by norm_num⟩, ⟨le_rfl, by norm_num⟩,
    ⟨le_rfl, by norm_num⟩, ⟨le_rfl, by norm_num⟩, ⟨le_rfl, by norm_num⟩, ⟨le_rfl, by norm_num⟩,
    ⟨le_rfl, by norm_num⟩, ⟨le_rfl, by norm_num⟩, ⟨le_rfl, by norm_num⟩, ⟨le_rfl, by norm_num⟩⟩

end ConcreteBenchmarks

/-! ### 3. Problem 2 Forward Model and MILP Reformulation -/

section Problem2Reformulation

/-- Canonical signed identity matrix encoding two-sided box constraints on `ι → ℝ`. -/
def boxMatrix (ι : Type*) [DecidableEq ι] : Matrix (ι ⊕ ι) ι ℝ :=
  Matrix.of fun row j ↦ match row with
    | .inl i => if i = j then 1 else 0
    | .inr i => if i = j then -1 else 0

lemma boxMatrix_def (ι : Type*) [DecidableEq ι] :
    boxMatrix ι = Matrix.of fun row j ↦ match row with
      | .inl i => if i = j then 1 else 0 | .inr i => if i = j then -1 else 0 := rfl

@[simp, grind =] lemma boxMatrix_apply_inl {ι : Type*} [DecidableEq ι] (i j : ι) :
    boxMatrix ι (.inl i) j = if i = j then 1 else 0 := rfl

@[simp, grind =] lemma boxMatrix_apply_inr {ι : Type*} [DecidableEq ι] (i j : ι) :
    boxMatrix ι (.inr i) j = if i = j then -1 else 0 := rfl

@[simp] lemma boxMatrix_mulVec_inl {ι : Type*} [Fintype ι] [DecidableEq ι] (v : ι → ℝ) (i : ι) :
    (boxMatrix ι *ᵥ v) (.inl i) = v i := by simp [Matrix.mulVec, dotProduct]

@[simp] lemma boxMatrix_mulVec_inr {ι : Type*} [Fintype ι] [DecidableEq ι] (v : ι → ℝ) (i : ι) :
    (boxMatrix ι *ᵥ v) (.inr i) = -v i := by simp [Matrix.mulVec, dotProduct]

lemma boxMatrix_vecMul {ι : Type*} [Fintype ι] [DecidableEq ι] (w : ι ⊕ ι → ℝ) (j : ι) :
    (w ᵥ* boxMatrix ι) j = w (.inl j) - w (.inr j) := by
  simp [Matrix.vecMul, dotProduct, Fintype.sum_sum_type, eq_comm]; ring

/-- Box-constraint matrix `H` for the 10 latent line flows `z : Fin 10 → ℝ`. -/
def problem2H : Matrix (Fin 10 ⊕ Fin 10) (Fin 10) ℝ := boxMatrix (Fin 10)

/-- Box right-hand side `h` encoding `-fBar ≤ z m ≤ fBar` via `H z - h ∈ nonnegOrthant`. -/
def problem2h (fBar : ℝ) : Fin 10 ⊕ Fin 10 → ℝ := fun _ ↦ -fBar

/-- Box-constraint matrix `G` for the 5-node generation vector `x : Fin 5 → ℝ`. -/
def problem2G : Matrix (Fin 5 ⊕ Fin 5) (Fin 5) ℝ := boxMatrix (Fin 5)

/-- Box right-hand side `g` encoding `0 ≤ x r ≤ 3.5` via `G x - g ∈ nonnegOrthant`. -/
def problem2g : Fin 5 ⊕ Fin 5 → ℝ := Sum.elim (fun _ ↦ 0) (fun _ ↦ -3.5)

/-- Conic box membership `H z - h ∈ nonnegOrthant` holds iff `∀ m, -fBar ≤ z m ∧ z m ≤ fBar`. -/
theorem mem_nonnegOrthant_problem2H_iff (fBar : ℝ) (z : Fin 10 → ℝ) :
    WithLp.toLp 2 (problem2H *ᵥ z - problem2h fBar) ∈ ProperCone.nonnegOrthant (Fin 10 ⊕ Fin 10) ↔
      ∀ m : Fin 10, -fBar ≤ z m ∧ z m ≤ fBar := by
  rw [ProperCone.mem_nonnegOrthant_iff]; simp only [Pi.sub_apply, Sum.forall, problem2H, problem2h,
    boxMatrix_mulVec_inl, boxMatrix_mulVec_inr]
  exact ⟨fun ⟨h1, h2⟩ m ↦ ⟨by linarith [h1 m], by linarith [h2 m]⟩,
    fun h ↦ ⟨fun m ↦ by linarith [(h m).1], fun m ↦ by linarith [(h m).2]⟩⟩

/-- Conic box membership `G x - g ∈ nonnegOrthant` holds iff `∀ r, 0 ≤ x r ∧ x r ≤ 3.5`. -/
theorem mem_nonnegOrthant_problem2G_iff (x : Fin 5 → ℝ) :
    WithLp.toLp 2 (problem2G *ᵥ x - problem2g) ∈ ProperCone.nonnegOrthant (Fin 5 ⊕ Fin 5) ↔
      ∀ r : Fin 5, 0 ≤ x r ∧ x r ≤ 3.5 := by
  rw [ProperCone.mem_nonnegOrthant_iff]; simp only [Pi.sub_apply, Sum.forall, problem2G, problem2g,
    boxMatrix_mulVec_inl, boxMatrix_mulVec_inr, Sum.elim_inl, Sum.elim_inr]
  exact ⟨fun ⟨h1, h2⟩ r ↦ ⟨by linarith [h1 r], by linarith [h2 r]⟩,
    fun h ↦ ⟨fun r ↦ by linarith [(h r).1], fun r ↦ by linarith [(h r).2]⟩⟩

private lemma mem_innerDual_nonnegOrthant_iff {ι : Type*} [Fintype ι] (v : ι → ℝ) :
    WithLp.toLp 2 v ∈ ProperCone.innerDual (ProperCone.nonnegOrthant ι :
      Set (EuclideanSpace ℝ ι)) ↔ ∀ i : ι, 0 ≤ v i := by
  rw [(ProperCone.isSelfDual_nonnegOrthant ι).innerDual_eq, ProperCone.mem_nonnegOrthant_iff]

/-- Forward feasibility for Problem 2: `x = A *ᵥ z + demand` with latent flows `z` in
`[-fBar, fBar]^{10}` and nodal generations `x` in `[0, 3.5]^5`. -/
def isProblem2ForwardFeasible (A : Matrix (Fin 5) (Fin 10) ℝ) (fBar : ℝ)
    (demand x : Fin 5 → ℝ) : Prop :=
  ∃ z : Fin 10 → ℝ, x = A *ᵥ z + demand ∧
    WithLp.toLp 2 (problem2H *ᵥ z - problem2h fBar) ∈ ProperCone.nonnegOrthant (Fin 10 ⊕ Fin 10) ∧
    WithLp.toLp 2 (problem2G *ᵥ x - problem2g) ∈ ProperCone.nonnegOrthant (Fin 5 ⊕ Fin 5)
lemma isProblem2ForwardFeasible_def (A : Matrix (Fin 5) (Fin 10) ℝ) (fBar : ℝ)
    (demand x : Fin 5 → ℝ) : isProblem2ForwardFeasible A fBar demand x =
      (∃ z : Fin 10 → ℝ, x = A *ᵥ z + demand ∧
        WithLp.toLp 2 (problem2H *ᵥ z - problem2h fBar) ∈ ProperCone.nonnegOrthant _ ∧
        WithLp.toLp 2 (problem2G *ᵥ x - problem2g) ∈ ProperCone.nonnegOrthant _) := rfl
@[simp, grind =] lemma isProblem2ForwardFeasible_iff {A : Matrix (Fin 5) (Fin 10) ℝ}
    {fBar : ℝ} {demand x : Fin 5 → ℝ} : isProblem2ForwardFeasible A fBar demand x ↔
      ∃ z : Fin 10 → ℝ, x = A *ᵥ z + demand ∧ (∀ m : Fin 10, -fBar ≤ z m ∧ z m ≤ fBar) ∧
        (∀ r : Fin 5, 0 ≤ x r ∧ x r ≤ 3.5) := by
  rw [isProblem2ForwardFeasible_def]; simp only [mem_nonnegOrthant_problem2H_iff,
    mem_nonnegOrthant_problem2G_iff]

/-- Forward optimality for Problem 2 under linear cost `c`. -/
def isProblem2ForwardOptimal (A : Matrix (Fin 5) (Fin 10) ℝ) (fBar : ℝ)
    (c demand x : Fin 5 → ℝ) : Prop :=
  isProblem2ForwardFeasible A fBar demand x ∧
    ∀ x', isProblem2ForwardFeasible A fBar demand x' → c ⬝ᵥ x ≤ c ⬝ᵥ x'
lemma isProblem2ForwardOptimal_def (A : Matrix (Fin 5) (Fin 10) ℝ) (fBar : ℝ)
    (c demand x : Fin 5 → ℝ) : isProblem2ForwardOptimal A fBar c demand x =
      (isProblem2ForwardFeasible A fBar demand x ∧
        ∀ x', isProblem2ForwardFeasible A fBar demand x' → c ⬝ᵥ x ≤ c ⬝ᵥ x') := rfl
@[simp, grind =] lemma isProblem2ForwardOptimal_iff {A : Matrix (Fin 5) (Fin 10) ℝ} {fBar : ℝ}
    {c demand x : Fin 5 → ℝ} : isProblem2ForwardOptimal A fBar c demand x ↔
      isProblem2ForwardFeasible A fBar demand x ∧
        ∀ x', isProblem2ForwardFeasible A fBar demand x' → c ⬝ᵥ x ≤ c ⬝ᵥ x' := .rfl

/-- Real-valued constraint function for the Problem 2 forward program on
`EuclideanSpace ℝ (Fin 5)`, combining `conicConstraint` over the latent flow box
`{z | ∀ m, |z_m| ≤ fBar}` with the nodal generation box `[0, 3.5]^5`. -/
noncomputable def problem2Constraint (A : Matrix (Fin 5) (Fin 10) ℝ) (fBar : ℝ)
    (demand : Fin 5 → ℝ) (x : EuclideanSpace ℝ (Fin 5)) : ℝ :=
  max (conicConstraint A (WithLp.toLp 2 demand)
      {z : EuclideanSpace ℝ (Fin 10) | ∀ m : Fin 10, |z.ofLp m| ≤ fBar} x)
    (Finset.univ.sup' Finset.univ_nonempty fun r : Fin 5 ↦ max (-x.ofLp r) (x.ofLp r - 3.5))

lemma problem2Constraint_def (A : Matrix (Fin 5) (Fin 10) ℝ) (fBar : ℝ)
    (demand : Fin 5 → ℝ) (x : EuclideanSpace ℝ (Fin 5)) :
    problem2Constraint A fBar demand x =
      max (conicConstraint A (WithLp.toLp 2 demand)
          {z : EuclideanSpace ℝ (Fin 10) | ∀ m : Fin 10, |z.ofLp m| ≤ fBar} x)
        (Finset.univ.sup' Finset.univ_nonempty fun r : Fin 5 ↦
          max (-x.ofLp r) (x.ofLp r - 3.5)) := rfl

private lemma isCompact_flowBox {fBar : ℝ} (hfBar : 0 ≤ fBar) :
    IsCompact {z : EuclideanSpace ℝ (Fin 10) | ∀ m : Fin 10, |z.ofLp m| ≤ fBar} := by
  have hcl : IsClosed {z : EuclideanSpace ℝ (Fin 10) | ∀ m : Fin 10, |z.ofLp m| ≤ fBar} := by
    have heq : {z : EuclideanSpace ℝ (Fin 10) | ∀ m : Fin 10, |z.ofLp m| ≤ fBar} =
        ⋂ m : Fin 10,
          (fun z : EuclideanSpace ℝ (Fin 10) ↦ z.ofLp m) ⁻¹' Set.Icc (-fBar) fBar := by
      ext z; simp [Set.mem_iInter, abs_le]
    rw [heq]
    exact isClosed_iInter fun m ↦ isClosed_Icc.preimage (PiLp.continuous_apply 2 _ m)
  refine (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 10)) (10 * fBar)).of_isClosed_subset
    hcl fun z hz ↦ ?_
  rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq]
  calc Real.sqrt (∑ m : Fin 10, ‖z.ofLp m‖ ^ 2)
      ≤ Real.sqrt ((10 * fBar) ^ 2) := Real.sqrt_le_sqrt (by
        have hterm : ∀ m : Fin 10, ‖z.ofLp m‖ ^ 2 ≤ fBar ^ 2 := fun m ↦ by
          rw [Real.norm_eq_abs]
          exact sq_le_sq.mpr (by simpa [abs_of_nonneg hfBar] using hz m)
        have hsum : ∑ m : Fin 10, ‖z.ofLp m‖ ^ 2 ≤ ∑ _ : Fin 10, fBar ^ 2 :=
          Finset.sum_le_sum fun m _ ↦ hterm m
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          Nat.cast_ofNat] at hsum
        nlinarith [sq_nonneg fBar])
    _ = 10 * fBar := Real.sqrt_sq (by positivity)

/-- Zero-sublevel equivalence between `problem2Constraint` and `isProblem2ForwardFeasible`
whenever `0 ≤ fBar`. -/
theorem problem2Constraint_le_zero_iff (A : Matrix (Fin 5) (Fin 10) ℝ) {fBar : ℝ}
    (hfBar : 0 ≤ fBar) (demand x : Fin 5 → ℝ) :
    problem2Constraint A fBar demand (WithLp.toLp 2 x) ≤ 0 ↔
      isProblem2ForwardFeasible A fBar demand x := by
  have hZne : ({z : EuclideanSpace ℝ (Fin 10) | ∀ m : Fin 10, |z.ofLp m| ≤ fBar}).Nonempty :=
    ⟨0, fun _ ↦ by simpa using hfBar⟩
  rw [problem2Constraint_def, max_le_iff,
    conicConstraint_le_zero_iff hZne (isCompact_flowBox hfBar), Finset.sup'_le_iff,
    isProblem2ForwardFeasible_iff]
  constructor
  · rintro ⟨⟨z, hz, hxEq⟩, hbox⟩
    refine ⟨z.ofLp, ?_, fun m ↦ abs_le.mp (hz m), fun r ↦ ?_⟩
    · ext r; have hr := congrArg (fun v : EuclideanSpace ℝ (Fin 5) ↦ v.ofLp r) hxEq
      simpa using hr
    · have hr := max_le_iff.mp (hbox r (Finset.mem_univ r))
      exact ⟨by linarith [hr.1], by linarith [hr.2]⟩
  · rintro ⟨z, rfl, hz, hbox⟩
    refine ⟨⟨WithLp.toLp 2 z, fun m ↦ abs_le.mpr (hz m), ?_⟩, fun r _ ↦ max_le_iff.mpr ?_⟩
    · ext r; simp
    · exact ⟨by linarith [(hbox r).1], by linarith [(hbox r).2]⟩

/-- Exact equivalence between `isProblem2ForwardOptimal` and membership in `forwardArgmin` under
`problem2Constraint` whenever `0 ≤ fBar`. -/
theorem isProblem2ForwardOptimal_iff_mem_forwardArgmin (A : Matrix (Fin 5) (Fin 10) ℝ)
    {fBar : ℝ} (hfBar : 0 ≤ fBar) (c demand x : Fin 5 → ℝ) :
    isProblem2ForwardOptimal A fBar c demand x ↔
      WithLp.toLp 2 x ∈ forwardArgmin (fun y (_ : Unit) ↦ c ⬝ᵥ y.ofLp)
        (fun y (_ : Unit) ↦ problem2Constraint A fBar demand y) () := by
  rw [isProblem2ForwardOptimal_iff, mem_forwardArgmin,
    problem2Constraint_le_zero_iff A hfBar demand x]
  refine and_congr_right' ⟨fun h y hy ↦ h y.ofLp ?_, fun h x' hx' ↦ h (WithLp.toLp 2 x') ?_⟩
  · exact (problem2Constraint_le_zero_iff A hfBar demand y.ofLp).mp (by simpa using hy)
  · exact (problem2Constraint_le_zero_iff A hfBar demand x').mpr hx'

/-- Joint feasibility of `(A, γ)` for the Problem 2 squared predictability loss over `N`
samples. -/
def problem2PredSqFeasible {N : ℕ} (fBar : ℝ) (c xObs demand : Fin N → Fin 5 → ℝ)
    (A : Matrix (Fin 5) (Fin 10) ℝ) (gamma : Fin N → Fin 5 → ℝ) : Prop :=
  (∀ r m, A r m = 0 ∨ A r m = 1) ∧
    ∀ i : Fin N, isProblem2ForwardOptimal A fBar (c i) (demand i) (xObs i + gamma i)
lemma problem2PredSqFeasible_def {N : ℕ} (fBar : ℝ) (c xObs demand : Fin N → Fin 5 → ℝ)
    (A : Matrix (Fin 5) (Fin 10) ℝ) (gamma : Fin N → Fin 5 → ℝ) :
    problem2PredSqFeasible fBar c xObs demand A gamma = ((∀ r m, A r m = 0 ∨ A r m = 1) ∧
      ∀ i : Fin N, isProblem2ForwardOptimal A fBar (c i) (demand i) (xObs i + gamma i)) := rfl
@[simp, grind =] lemma problem2PredSqFeasible_iff {N : ℕ} {fBar : ℝ}
    {c xObs demand : Fin N → Fin 5 → ℝ} {A : Matrix (Fin 5) (Fin 10) ℝ}
    {gamma : Fin N → Fin 5 → ℝ} : problem2PredSqFeasible fBar c xObs demand A gamma ↔
      ((∀ r m, A r m = 0 ∨ A r m = 1) ∧ ∀ i : Fin N,
        isProblem2ForwardOptimal A fBar (c i) (demand i) (xObs i + gamma i)) := .rfl

/-- Extended-real optimal value `(1 / N) * ∑ i, ‖γ_i‖₂²` of the Problem 2 squared predictability
loss (`⊤` when infeasible). -/
noncomputable def problem2PredSqOptVal {N : ℕ} (fBar : ℝ)
    (c xObs demand : Fin N → Fin 5 → ℝ) : EReal :=
  sInf ((fun p : Matrix (Fin 5) (Fin 10) ℝ × (Fin N → Fin 5 → ℝ) ↦
      (((1 / (N : ℝ)) * ∑ i : Fin N, ‖WithLp.toLp 2 (p.2 i)‖ ^ 2 : ℝ) : EReal)) ''
    {p | problem2PredSqFeasible fBar c xObs demand p.1 p.2})
lemma problem2PredSqOptVal_def {N : ℕ} (fBar : ℝ)
    (c xObs demand : Fin N → Fin 5 → ℝ) :
    problem2PredSqOptVal fBar c xObs demand =
      sInf ((fun p : Matrix (Fin 5) (Fin 10) ℝ × (Fin N → Fin 5 → ℝ) ↦
          (((1 / (N : ℝ)) * ∑ i : Fin N, ‖WithLp.toLp 2 (p.2 i)‖ ^ 2 : ℝ) : EReal)) ''
        {p | problem2PredSqFeasible fBar c xObs demand p.1 p.2}) := rfl

/-- Whenever `0 ≤ fBar` and every sample demand lies in `[0, 3.5]^5`, the Problem 2 squared
predictability program is feasible (witnessed by `A = 0` and `gamma i = demand i - xObs i`) and has
finite optimal value `< ⊤`. -/
theorem problem2PredSqOptVal_lt_top_of_demand_mem_box {N : ℕ} {fBar : ℝ} (hfBar : 0 ≤ fBar)
    (c xObs demand : Fin N → Fin 5 → ℝ)
    (hd : ∀ (i : Fin N) (r : Fin 5), 0 ≤ demand i r ∧ demand i r ≤ 3.5) :
    (∃ A gamma, problem2PredSqFeasible fBar c xObs demand A gamma) ∧
      problem2PredSqOptVal fBar c xObs demand < ⊤ := by
  let gamma₀ : Fin N → Fin 5 → ℝ := fun i ↦ demand i - xObs i
  have hwit : problem2PredSqFeasible fBar c xObs demand 0 gamma₀ := by
    refine ⟨fun _ _ ↦ Or.inl rfl, fun i ↦ ?_⟩
    have hxy : xObs i + gamma₀ i = demand i := add_sub_cancel _ _
    rw [hxy]
    refine ⟨isProblem2ForwardFeasible_iff.mpr
      ⟨0, by simp, fun _ ↦ ⟨neg_nonpos.mpr hfBar, hfBar⟩, hd i⟩, fun x' hx' ↦ ?_⟩
    obtain ⟨z', hx'Eq, _, _⟩ := isProblem2ForwardFeasible_iff.mp hx'
    rw [hx'Eq, Matrix.zero_mulVec, zero_add]
  refine ⟨⟨0, gamma₀, hwit⟩, ?_⟩
  have hle : problem2PredSqOptVal fBar c xObs demand ≤
      (((1 / (N : ℝ)) * ∑ i : Fin N, ‖WithLp.toLp 2 (gamma₀ i)‖ ^ 2 : ℝ) : EReal) :=
    sInf_le ⟨(0, gamma₀), hwit, rfl⟩
  exact hle.trans_lt (EReal.coe_lt_top _)

/-- Per-sample feasibility predicate for the repaired Problem 2 MILP predictability reformulation,
with corrected dual-objective signs `- lam ⬝ᵥ h - beta ⬝ᵥ g + beta ⬝ᵥ (G *ᵥ demand) ≤ 0`. -/
def repairedFlowMILPSampleFeasible (A : Matrix (Fin 5) (Fin 10) ℝ) (fBar : ℝ)
    (c xObs demand gamma : Fin 5 → ℝ) (z : Fin 10 → ℝ)
    (lam : Fin 10 ⊕ Fin 10 → ℝ) (beta : Fin 5 ⊕ Fin 5 → ℝ) : Prop :=
  xObs + gamma = A *ᵥ z + demand ∧
  WithLp.toLp 2 (problem2H *ᵥ z - problem2h fBar) ∈ ProperCone.nonnegOrthant (Fin 10 ⊕ Fin 10) ∧
  WithLp.toLp 2 (problem2G *ᵥ (xObs + gamma) - problem2g) ∈ ProperCone.nonnegOrthant _ ∧
  c ⬝ᵥ (xObs + gamma) - c ⬝ᵥ demand - lam ⬝ᵥ problem2h fBar - beta ⬝ᵥ problem2g +
    beta ⬝ᵥ (problem2G *ᵥ demand) ≤ 0 ∧
  WithLp.toLp 2 lam ∈ ProperCone.innerDual (ProperCone.nonnegOrthant (Fin 10 ⊕ Fin 10) : Set _) ∧
  WithLp.toLp 2 beta ∈ ProperCone.innerDual (ProperCone.nonnegOrthant (Fin 5 ⊕ Fin 5) : Set _) ∧
  c ᵥ* A - lam ᵥ* problem2H - beta ᵥ* (problem2G * A) = 0
lemma repairedFlowMILPSampleFeasible_def (A : Matrix (Fin 5) (Fin 10) ℝ) (fBar : ℝ)
    (c xObs demand gamma : Fin 5 → ℝ) (z : Fin 10 → ℝ) (lam : Fin 10 ⊕ Fin 10 → ℝ)
    (beta : Fin 5 ⊕ Fin 5 → ℝ) :
    repairedFlowMILPSampleFeasible A fBar c xObs demand gamma z lam beta =
      (xObs + gamma = A *ᵥ z + demand ∧
        WithLp.toLp 2 (problem2H *ᵥ z - problem2h fBar) ∈ ProperCone.nonnegOrthant _ ∧
        WithLp.toLp 2 (problem2G *ᵥ (xObs + gamma) - problem2g) ∈ ProperCone.nonnegOrthant _ ∧
        c ⬝ᵥ (xObs + gamma) - c ⬝ᵥ demand - lam ⬝ᵥ problem2h fBar - beta ⬝ᵥ problem2g +
          beta ⬝ᵥ (problem2G *ᵥ demand) ≤ 0 ∧
        WithLp.toLp 2 lam ∈
          ProperCone.innerDual (ProperCone.nonnegOrthant (Fin 10 ⊕ Fin 10) : Set _) ∧
        WithLp.toLp 2 beta ∈
          ProperCone.innerDual (ProperCone.nonnegOrthant (Fin 5 ⊕ Fin 5) : Set _) ∧
        c ᵥ* A - lam ᵥ* problem2H - beta ᵥ* (problem2G * A) = 0) := rfl
@[simp, grind =] lemma repairedFlowMILPSampleFeasible_iff {A : Matrix (Fin 5) (Fin 10) ℝ}
    {fBar : ℝ} {c xObs demand gamma : Fin 5 → ℝ} {z : Fin 10 → ℝ} {lam : Fin 10 ⊕ Fin 10 → ℝ}
    {beta : Fin 5 ⊕ Fin 5 → ℝ} :
    repairedFlowMILPSampleFeasible A fBar c xObs demand gamma z lam beta ↔
      xObs + gamma = A *ᵥ z + demand ∧
      WithLp.toLp 2 (problem2H *ᵥ z - problem2h fBar) ∈ ProperCone.nonnegOrthant _ ∧
      WithLp.toLp 2 (problem2G *ᵥ (xObs + gamma) - problem2g) ∈ ProperCone.nonnegOrthant _ ∧
      c ⬝ᵥ (xObs + gamma) - c ⬝ᵥ demand - lam ⬝ᵥ problem2h fBar - beta ⬝ᵥ problem2g +
        beta ⬝ᵥ (problem2G *ᵥ demand) ≤ 0 ∧
      WithLp.toLp 2 lam ∈
        ProperCone.innerDual (ProperCone.nonnegOrthant (Fin 10 ⊕ Fin 10) : Set _) ∧
      WithLp.toLp 2 beta ∈
        ProperCone.innerDual (ProperCone.nonnegOrthant (Fin 5 ⊕ Fin 5) : Set _) ∧
      c ᵥ* A - lam ᵥ* problem2H - beta ᵥ* (problem2G * A) = 0 := .rfl

/-- Full multi-sample feasibility predicate for the repaired Problem 2 MILP reformulation. -/
def repairedFlowMILPFeasible {N : ℕ} (fBar : ℝ) (c xObs demand : Fin N → Fin 5 → ℝ)
    (A : Matrix (Fin 5) (Fin 10) ℝ) (gamma : Fin N → Fin 5 → ℝ) (z : Fin N → Fin 10 → ℝ)
    (lam : Fin N → Fin 10 ⊕ Fin 10 → ℝ) (beta : Fin N → Fin 5 ⊕ Fin 5 → ℝ) : Prop :=
  (∀ r m, A r m = 0 ∨ A r m = 1) ∧ ∀ i : Fin N,
    repairedFlowMILPSampleFeasible A fBar (c i) (xObs i) (demand i) (gamma i) (z i) (lam i) (beta i)
lemma repairedFlowMILPFeasible_def {N : ℕ} (fBar : ℝ) (c xObs demand : Fin N → Fin 5 → ℝ)
    (A : Matrix (Fin 5) (Fin 10) ℝ) (gamma : Fin N → Fin 5 → ℝ) (z : Fin N → Fin 10 → ℝ)
    (lam : Fin N → Fin 10 ⊕ Fin 10 → ℝ) (beta : Fin N → Fin 5 ⊕ Fin 5 → ℝ) :
    repairedFlowMILPFeasible fBar c xObs demand A gamma z lam beta =
      ((∀ r m, A r m = 0 ∨ A r m = 1) ∧ ∀ i : Fin N, repairedFlowMILPSampleFeasible A fBar
        (c i) (xObs i) (demand i) (gamma i) (z i) (lam i) (beta i)) := rfl
@[simp, grind =] lemma repairedFlowMILPFeasible_iff {N : ℕ} {fBar : ℝ}
    {c xObs demand : Fin N → Fin 5 → ℝ} {A : Matrix (Fin 5) (Fin 10) ℝ}
    {gamma : Fin N → Fin 5 → ℝ} {z : Fin N → Fin 10 → ℝ} {lam : Fin N → Fin 10 ⊕ Fin 10 → ℝ}
    {beta : Fin N → Fin 5 ⊕ Fin 5 → ℝ} :
    repairedFlowMILPFeasible fBar c xObs demand A gamma z lam beta ↔
      ((∀ r m, A r m = 0 ∨ A r m = 1) ∧ ∀ i : Fin N, repairedFlowMILPSampleFeasible A fBar
        (c i) (xObs i) (demand i) (gamma i) (z i) (lam i) (beta i)) := .rfl

/-- Extended-real optimal objective value of the repaired Problem 2 MILP predictability
reformulation (`⊤` when infeasible). -/
noncomputable def repairedFlowMILPOptVal {N : ℕ} (fBar : ℝ)
    (c xObs demand : Fin N → Fin 5 → ℝ) : EReal :=
  sInf ((fun p : Matrix (Fin 5) (Fin 10) ℝ × (Fin N → Fin 5 → ℝ) × (Fin N → Fin 10 → ℝ) ×
        (Fin N → Fin 10 ⊕ Fin 10 → ℝ) × (Fin N → Fin 5 ⊕ Fin 5 → ℝ) ↦
      (((1 / (N : ℝ)) * ∑ i : Fin N, ‖WithLp.toLp 2 (p.2.1 i)‖ ^ 2 : ℝ) : EReal)) ''
    {p | repairedFlowMILPFeasible fBar c xObs demand p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2})
lemma repairedFlowMILPOptVal_def {N : ℕ} (fBar : ℝ)
    (c xObs demand : Fin N → Fin 5 → ℝ) :
    repairedFlowMILPOptVal fBar c xObs demand =
      sInf ((fun p : Matrix (Fin 5) (Fin 10) ℝ × (Fin N → Fin 5 → ℝ) × (Fin N → Fin 10 → ℝ) ×
            (Fin N → Fin 10 ⊕ Fin 10 → ℝ) × (Fin N → Fin 5 ⊕ Fin 5 → ℝ) ↦
          (((1 / (N : ℝ)) * ∑ i : Fin N, ‖WithLp.toLp 2 (p.2.1 i)‖ ^ 2 : ℝ) : EReal)) ''
        {p | repairedFlowMILPFeasible fBar c xObs demand p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2}) :=
  rfl

private lemma primal_stacked_iff (A : Matrix (Fin 5) (Fin 10) ℝ) (fBar : ℝ)
    (demand z : Fin 5 → ℝ) (zflow : Fin 10 → ℝ) (hz : z = A *ᵥ zflow + demand) :
    LinearProgramming.IsUnrestrictedIneqPrimalFeasible
        (Matrix.fromRows problem2H (problem2G * A))
        (Sum.elim (problem2h fBar) (problem2g - problem2G *ᵥ demand)) zflow ↔
      WithLp.toLp 2 (problem2H *ᵥ zflow - problem2h fBar) ∈ ProperCone.nonnegOrthant _ ∧
      WithLp.toLp 2 (problem2G *ᵥ z - problem2g) ∈ ProperCone.nonnegOrthant _ := by
  rw [LinearProgramming.isUnrestrictedIneqPrimalFeasible_fromRows_iff,
    LinearProgramming.isUnrestrictedIneqPrimalFeasible_iff,
    LinearProgramming.isUnrestrictedIneqPrimalFeasible_iff,
    ProperCone.mem_nonnegOrthant_iff, ProperCone.mem_nonnegOrthant_iff]
  refine and_congr (forall_congr' fun m ↦ by simp [sub_nonneg]) (forall_congr' fun r ↦ ?_)
  rw [hz, Matrix.mulVec_add, Matrix.mulVec_mulVec]; simp only [Pi.sub_apply, Pi.add_apply,
    sub_nonneg]; exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

private lemma dual_stacked_iff (A : Matrix (Fin 5) (Fin 10) ℝ) (c : Fin 5 → ℝ)
    (lam : Fin 10 ⊕ Fin 10 → ℝ) (beta : Fin 5 ⊕ Fin 5 → ℝ) :
    LinearProgramming.IsUnrestrictedIneqDualFeasible
        (Matrix.fromRows problem2H (problem2G * A)) (Aᵀ *ᵥ c) (Sum.elim lam beta) ↔
      WithLp.toLp 2 lam ∈
        ProperCone.innerDual (ProperCone.nonnegOrthant (Fin 10 ⊕ Fin 10) : Set _) ∧
      WithLp.toLp 2 beta ∈
        ProperCone.innerDual (ProperCone.nonnegOrthant (Fin 5 ⊕ Fin 5) : Set _) ∧
      c ᵥ* A - lam ᵥ* problem2H - beta ᵥ* (problem2G * A) = 0 := by
  rw [LinearProgramming.isUnrestrictedIneqDualFeasible_fromRows_iff,
    mem_innerDual_nonnegOrthant_iff, mem_innerDual_nonnegOrthant_iff,
    Matrix.mulVec_transpose, Matrix.mulVec_transpose, Matrix.mulVec_transpose]
  refine ⟨fun ⟨heq, hlam, hbeta⟩ ↦ ⟨hlam, hbeta, ?_⟩, fun ⟨hlam, hbeta, heq⟩ ↦ ⟨?_, hlam, hbeta⟩⟩
  · ext m; have hm := congrFun heq m; simp only [Pi.add_apply, Pi.sub_apply, Pi.zero_apply] at hm ⊢
    linarith
  · ext m; have hm := congrFun heq m; simp only [Pi.add_apply, Pi.sub_apply, Pi.zero_apply] at hm ⊢
    linarith

/-- Exact equivalence between Problem 2 forward optimality of `xObs + gamma` and existence of
primal-dual multipliers satisfying the repaired MILP feasibility constraints, proved via
unrestricted-variable LP strong duality (`LinearProgramming.UnrestrictedDual`). -/
theorem isProblem2ForwardOptimal_iff_exists_repairedFlowMILPSampleFeasible
    (A : Matrix (Fin 5) (Fin 10) ℝ) (fBar : ℝ) (c xObs demand gamma : Fin 5 → ℝ) :
    isProblem2ForwardOptimal A fBar c demand (xObs + gamma) ↔
      ∃ z lam beta, repairedFlowMILPSampleFeasible A fBar c xObs demand gamma z lam beta := by
  let M := Matrix.fromRows problem2H (problem2G * A)
  let rhs := Sum.elim (problem2h fBar) (problem2g - problem2G *ᵥ demand)
  have hfeas_iff (zflow : Fin 10 → ℝ) :
      LinearProgramming.IsUnrestrictedIneqPrimalFeasible M rhs zflow ↔
        WithLp.toLp 2 (problem2H *ᵥ zflow - problem2h fBar) ∈ ProperCone.nonnegOrthant _ ∧
        WithLp.toLp 2 (problem2G *ᵥ (A *ᵥ zflow + demand) - problem2g) ∈
          ProperCone.nonnegOrthant _ :=
    primal_stacked_iff A fBar demand (A *ᵥ zflow + demand) zflow rfl
  have hobj_le (zflow : Fin 10 → ℝ) : c ⬝ᵥ (xObs + gamma) ≤ c ⬝ᵥ (A *ᵥ zflow + demand) ↔
      c ⬝ᵥ (xObs + gamma - demand) ≤ (Aᵀ *ᵥ c) ⬝ᵥ zflow := by
    nth_rw 2 [dotProduct_add]; rw [dotProduct_sub, Matrix.dotProduct_mulVec,
      ← Matrix.mulVec_transpose]; exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  have hdual_ineq (lam : Fin 10 ⊕ Fin 10 → ℝ) (beta : Fin 5 ⊕ Fin 5 → ℝ) :
      c ⬝ᵥ (xObs + gamma - demand) ≤ rhs ⬝ᵥ Sum.elim lam beta ↔
        c ⬝ᵥ (xObs + gamma) - c ⬝ᵥ demand - lam ⬝ᵥ problem2h fBar - beta ⬝ᵥ problem2g +
          beta ⬝ᵥ (problem2G *ᵥ demand) ≤ 0 := by
    have hrhs : rhs ⬝ᵥ Sum.elim lam beta =
        lam ⬝ᵥ problem2h fBar + beta ⬝ᵥ problem2g - beta ⬝ᵥ (problem2G *ᵥ demand) := by
      dsimp [rhs]; rw [sumElim_dotProduct_sumElim, sub_dotProduct, dotProduct_comm (problem2h fBar),
        dotProduct_comm problem2g, dotProduct_comm (problem2G *ᵥ demand)]; ring
    rw [hrhs, dotProduct_sub]; exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  constructor
  · rintro ⟨⟨z, hzEq, hzH, hzG⟩, hopt⟩
    have hP : ∃ z', LinearProgramming.IsUnrestrictedIneqPrimalFeasible M rhs z' :=
      ⟨z, (hfeas_iff z).mpr ⟨hzH, hzEq ▸ hzG⟩⟩
    have hbound : ∀ z', LinearProgramming.IsUnrestrictedIneqPrimalFeasible M rhs z' →
        c ⬝ᵥ (xObs + gamma - demand) ≤ (Aᵀ *ᵥ c) ⬝ᵥ z' := fun z' hz' ↦
      (hobj_le z').mp (hopt (A *ᵥ z' + demand)
        ⟨z', rfl, ((hfeas_iff z').mp hz').1, ((hfeas_iff z').mp hz').2⟩)
    obtain ⟨y, hyDual, hyBound⟩ :=
      (LinearProgramming.forall_le_dotProduct_iff_exists_isUnrestrictedIneqDualFeasible hP).mp
        hbound
    let lam : Fin 10 ⊕ Fin 10 → ℝ := y ∘ Sum.inl
    let beta : Fin 5 ⊕ Fin 5 → ℝ := y ∘ Sum.inr
    rw [(Sum.elim_comp_inl_inr y).symm] at hyDual hyBound
    obtain ⟨hlam, hbeta, hstat⟩ := (dual_stacked_iff A c lam beta).mp hyDual
    exact ⟨z, lam, beta, hzEq, hzH, hzG, (hdual_ineq lam beta).mp hyBound, hlam, hbeta, hstat⟩
  · rintro ⟨z, lam, beta, hzEq, hzH, hzG, hineq, hlam, hbeta, hstat⟩
    have hzP : LinearProgramming.IsUnrestrictedIneqPrimalFeasible M rhs z :=
      (hfeas_iff z).mpr ⟨hzH, hzEq ▸ hzG⟩
    have hyDual : LinearProgramming.IsUnrestrictedIneqDualFeasible M (Aᵀ *ᵥ c)
        (Sum.elim lam beta) := (dual_stacked_iff A c lam beta).mpr ⟨hlam, hbeta, hstat⟩
    have hbound : ∀ z', LinearProgramming.IsUnrestrictedIneqPrimalFeasible M rhs z' →
        c ⬝ᵥ (xObs + gamma - demand) ≤ (Aᵀ *ᵥ c) ⬝ᵥ z' :=
      (LinearProgramming.forall_le_dotProduct_iff_exists_isUnrestrictedIneqDualFeasible
        ⟨z, hzP⟩).mpr ⟨Sum.elim lam beta, hyDual, (hdual_ineq lam beta).mpr hineq⟩
    refine ⟨⟨z, hzEq, hzH, hzG⟩, fun x' ⟨z', hx'Eq, hx'H, hx'G⟩ ↦ ?_⟩
    rw [hx'Eq]; exact (hobj_le z').mpr (hbound z' ((hfeas_iff z').mpr ⟨hx'H, hx'Eq ▸ hx'G⟩))

/-- Multi-sample equivalence between Problem 2 forward optimality and existence of repaired MILP
multipliers. -/
theorem exists_repairedFlowMILPFeasible_iff_problem2PredSqFeasible {N : ℕ} (fBar : ℝ)
    (c xObs demand : Fin N → Fin 5 → ℝ) (A : Matrix (Fin 5) (Fin 10) ℝ)
    (gamma : Fin N → Fin 5 → ℝ) :
    (∃ z lam beta, repairedFlowMILPFeasible fBar c xObs demand A gamma z lam beta) ↔
      problem2PredSqFeasible fBar c xObs demand A gamma := by
  constructor
  · rintro ⟨z, lam, beta, hA, hi⟩; exact ⟨hA, fun i ↦
      (isProblem2ForwardOptimal_iff_exists_repairedFlowMILPSampleFeasible
        A fBar (c i) (xObs i) (demand i) (gamma i)).mpr ⟨z i, lam i, beta i, hi i⟩⟩
  · rintro ⟨hA, hi⟩
    choose z lam beta hsample using fun i ↦
      (isProblem2ForwardOptimal_iff_exists_repairedFlowMILPSampleFeasible
        A fBar (c i) (xObs i) (demand i) (gamma i)).mp (hi i)
    exact ⟨z, lam, beta, hA, hsample⟩

/-- Exact equality of optimal objective values between the repaired Problem 2 MILP reformulation
and the Problem 2 squared predictability loss. -/
theorem repairedFlowMILPOptVal_eq_problem2PredSqOptVal {N : ℕ} (fBar : ℝ)
    (c xObs demand : Fin N → Fin 5 → ℝ) :
    repairedFlowMILPOptVal fBar c xObs demand = problem2PredSqOptVal fBar c xObs demand := by
  refine congrArg sInf ?_; ext r; constructor
  · rintro ⟨⟨A, gamma, z, lam, beta⟩, hfeas, rfl⟩; exact ⟨⟨A, gamma⟩,
      (exists_repairedFlowMILPFeasible_iff_problem2PredSqFeasible
        fBar c xObs demand A gamma).mp ⟨z, lam, beta, hfeas⟩, rfl⟩
  · rintro ⟨⟨A, gamma⟩, hfeas, rfl⟩; obtain ⟨z, lam, beta, hmilp⟩ :=
      (exists_repairedFlowMILPFeasible_iff_problem2PredSqFeasible
        fBar c xObs demand A gamma).mpr hfeas
    exact ⟨⟨A, gamma, z, lam, beta⟩, hmilp, rfl⟩

/-- Under binary connectivity `∀ r m, A r m = 0 ∨ A r m = 1`, the bilinear flow-balance equation
`xObs + gamma = A *ᵥ z + demand` inside `repairedFlowMILPSampleFeasible` is equivalent via
`binaryMatrix_mul_box_mccormick_iff` to linear McCormick envelope inequalities on auxiliary
variables `W : Matrix (Fin 5) (Fin 10) ℝ`. -/
theorem repairedFlowMILPSampleFeasible_mccormick_iff {A : Matrix (Fin 5) (Fin 10) ℝ}
    (hA : ∀ r m, A r m = 0 ∨ A r m = 1) (fBar : ℝ)
    (c xObs demand gamma : Fin 5 → ℝ) (z : Fin 10 → ℝ)
    (lam : Fin 10 ⊕ Fin 10 → ℝ) (beta : Fin 5 ⊕ Fin 5 → ℝ) :
    repairedFlowMILPSampleFeasible A fBar c xObs demand gamma z lam beta ↔
      (∃ W : Matrix (Fin 5) (Fin 10) ℝ,
        (∀ r m, IsBilinearMcCormick (A r m) (z m) (W r m) (-fBar) fBar) ∧
        ∀ r : Fin 5, xObs r + gamma r = (∑ m : Fin 10, W r m) + demand r) ∧
      WithLp.toLp 2 (problem2H *ᵥ z - problem2h fBar) ∈
        ProperCone.nonnegOrthant (Fin 10 ⊕ Fin 10) ∧
      WithLp.toLp 2 (problem2G *ᵥ (xObs + gamma) - problem2g) ∈
        ProperCone.nonnegOrthant (Fin 5 ⊕ Fin 5) ∧
      c ⬝ᵥ (xObs + gamma) - c ⬝ᵥ demand - lam ⬝ᵥ problem2h fBar - beta ⬝ᵥ problem2g +
        beta ⬝ᵥ (problem2G *ᵥ demand) ≤ 0 ∧
      WithLp.toLp 2 lam ∈
        ProperCone.innerDual (ProperCone.nonnegOrthant (Fin 10 ⊕ Fin 10) : Set _) ∧
      WithLp.toLp 2 beta ∈
        ProperCone.innerDual (ProperCone.nonnegOrthant (Fin 5 ⊕ Fin 5) : Set _) ∧
      c ᵥ* A - lam ᵥ* problem2H - beta ᵥ* (problem2G * A) = 0 := by
  rw [repairedFlowMILPSampleFeasible_iff]
  constructor
  · rintro ⟨heq, hzH, hrest⟩
    have hz := (mem_nonnegOrthant_problem2H_iff fBar z).mp hzH
    exact ⟨(binaryMatrix_mul_box_mccormick_iff A hA (fun _ ↦ -fBar) (fun _ ↦ fBar) z hz
      demand xObs gamma).mp heq, hzH, hrest⟩
  · rintro ⟨hW, hzH, hrest⟩
    have hz := (mem_nonnegOrthant_problem2H_iff fBar z).mp hzH
    exact ⟨(binaryMatrix_mul_box_mccormick_iff A hA (fun _ ↦ -fBar) (fun _ ↦ fBar) z hz
      demand xObs gamma).mpr hW, hzH, hrest⟩

/-! ### 4. Original Power-Flow MILP Predicate and Sign-Erratum Disproof -/

/-- Unrepaired per-sample power-flow MILP feasibility predicate with the sign
`+ beta ⬝ᵥ g - beta ⬝ᵥ (G *ᵥ demand)` on the dualized box-constraint terms. -/
def origFlowMILPSampleFeasible (A : Matrix (Fin 5) (Fin 10) ℝ) (fBar : ℝ)
    (c xObs demand gamma : Fin 5 → ℝ) (z : Fin 10 → ℝ)
    (lam : Fin 10 ⊕ Fin 10 → ℝ) (beta : Fin 5 ⊕ Fin 5 → ℝ) : Prop :=
  xObs + gamma = A *ᵥ z + demand ∧
  WithLp.toLp 2 (problem2H *ᵥ z - problem2h fBar) ∈ ProperCone.nonnegOrthant (Fin 10 ⊕ Fin 10) ∧
  WithLp.toLp 2 (problem2G *ᵥ (xObs + gamma) - problem2g) ∈ ProperCone.nonnegOrthant _ ∧
  c ⬝ᵥ (xObs + gamma) - c ⬝ᵥ demand - lam ⬝ᵥ problem2h fBar + beta ⬝ᵥ problem2g -
    beta ⬝ᵥ (problem2G *ᵥ demand) ≤ 0 ∧
  WithLp.toLp 2 lam ∈ ProperCone.innerDual (ProperCone.nonnegOrthant (Fin 10 ⊕ Fin 10) : Set _) ∧
  WithLp.toLp 2 beta ∈ ProperCone.innerDual (ProperCone.nonnegOrthant (Fin 5 ⊕ Fin 5) : Set _) ∧
  c ᵥ* A - lam ᵥ* problem2H - beta ᵥ* (problem2G * A) = 0
lemma origFlowMILPSampleFeasible_def (A : Matrix (Fin 5) (Fin 10) ℝ) (fBar : ℝ)
    (c xObs demand gamma : Fin 5 → ℝ) (z : Fin 10 → ℝ) (lam : Fin 10 ⊕ Fin 10 → ℝ)
    (beta : Fin 5 ⊕ Fin 5 → ℝ) : origFlowMILPSampleFeasible A fBar c xObs demand gamma z lam beta =
      (xObs + gamma = A *ᵥ z + demand ∧
        WithLp.toLp 2 (problem2H *ᵥ z - problem2h fBar) ∈ ProperCone.nonnegOrthant _ ∧
        WithLp.toLp 2 (problem2G *ᵥ (xObs + gamma) - problem2g) ∈ ProperCone.nonnegOrthant _ ∧
        c ⬝ᵥ (xObs + gamma) - c ⬝ᵥ demand - lam ⬝ᵥ problem2h fBar + beta ⬝ᵥ problem2g -
          beta ⬝ᵥ (problem2G *ᵥ demand) ≤ 0 ∧
        WithLp.toLp 2 lam ∈
          ProperCone.innerDual (ProperCone.nonnegOrthant (Fin 10 ⊕ Fin 10) : Set _) ∧
        WithLp.toLp 2 beta ∈
          ProperCone.innerDual (ProperCone.nonnegOrthant (Fin 5 ⊕ Fin 5) : Set _) ∧
        c ᵥ* A - lam ᵥ* problem2H - beta ᵥ* (problem2G * A) = 0) := rfl
@[simp, grind =] lemma origFlowMILPSampleFeasible_iff {A : Matrix (Fin 5) (Fin 10) ℝ} {fBar : ℝ}
    {c xObs demand gamma : Fin 5 → ℝ} {z : Fin 10 → ℝ} {lam : Fin 10 ⊕ Fin 10 → ℝ}
    {beta : Fin 5 ⊕ Fin 5 → ℝ} : origFlowMILPSampleFeasible A fBar c xObs demand gamma z lam beta ↔
      xObs + gamma = A *ᵥ z + demand ∧
      WithLp.toLp 2 (problem2H *ᵥ z - problem2h fBar) ∈ ProperCone.nonnegOrthant _ ∧
      WithLp.toLp 2 (problem2G *ᵥ (xObs + gamma) - problem2g) ∈ ProperCone.nonnegOrthant _ ∧
      c ⬝ᵥ (xObs + gamma) - c ⬝ᵥ demand - lam ⬝ᵥ problem2h fBar + beta ⬝ᵥ problem2g -
        beta ⬝ᵥ (problem2G *ᵥ demand) ≤ 0 ∧
      WithLp.toLp 2 lam ∈
        ProperCone.innerDual (ProperCone.nonnegOrthant (Fin 10 ⊕ Fin 10) : Set _) ∧
      WithLp.toLp 2 beta ∈
        ProperCone.innerDual (ProperCone.nonnegOrthant (Fin 5 ⊕ Fin 5) : Set _) ∧
      c ᵥ* A - lam ᵥ* problem2H - beta ᵥ* (problem2G * A) = 0 := .rfl

/-- Unrepaired multi-sample power-flow MILP feasibility predicate over a binary topology matrix. -/
def origFlowMILPFeasible {N : ℕ} (fBar : ℝ) (c xObs demand : Fin N → Fin 5 → ℝ)
    (A : Matrix (Fin 5) (Fin 10) ℝ) (gamma : Fin N → Fin 5 → ℝ) (z : Fin N → Fin 10 → ℝ)
    (lam : Fin N → Fin 10 ⊕ Fin 10 → ℝ) (beta : Fin N → Fin 5 ⊕ Fin 5 → ℝ) : Prop :=
  (∀ r m, A r m = 0 ∨ A r m = 1) ∧ ∀ i : Fin N,
    origFlowMILPSampleFeasible A fBar (c i) (xObs i) (demand i) (gamma i) (z i) (lam i) (beta i)
lemma origFlowMILPFeasible_def {N : ℕ} (fBar : ℝ) (c xObs demand : Fin N → Fin 5 → ℝ)
    (A : Matrix (Fin 5) (Fin 10) ℝ) (gamma : Fin N → Fin 5 → ℝ) (z : Fin N → Fin 10 → ℝ)
    (lam : Fin N → Fin 10 ⊕ Fin 10 → ℝ) (beta : Fin N → Fin 5 ⊕ Fin 5 → ℝ) :
    origFlowMILPFeasible fBar c xObs demand A gamma z lam beta = ((∀ r m, A r m = 0 ∨ A r m = 1) ∧
      ∀ i : Fin N, origFlowMILPSampleFeasible A fBar (c i) (xObs i) (demand i)
        (gamma i) (z i) (lam i) (beta i)) := rfl
@[simp, grind =] lemma origFlowMILPFeasible_iff {N : ℕ} {fBar : ℝ}
    {c xObs demand : Fin N → Fin 5 → ℝ} {A : Matrix (Fin 5) (Fin 10) ℝ}
    {gamma : Fin N → Fin 5 → ℝ} {z : Fin N → Fin 10 → ℝ} {lam : Fin N → Fin 10 ⊕ Fin 10 → ℝ}
    {beta : Fin N → Fin 5 ⊕ Fin 5 → ℝ} :
    origFlowMILPFeasible fBar c xObs demand A gamma z lam beta ↔ ((∀ r m, A r m = 0 ∨ A r m = 1) ∧
      ∀ i : Fin N, origFlowMILPSampleFeasible A fBar (c i) (xObs i) (demand i)
        (gamma i) (z i) (lam i) (beta i)) := .rfl

/-- Extended-real optimal squared-norm objective value of the unrepaired power-flow MILP
formulation (`⊤` when infeasible). -/
noncomputable def origFlowMILPOptVal {N : ℕ} (fBar : ℝ)
    (c xObs demand : Fin N → Fin 5 → ℝ) : EReal :=
  sInf ((fun p : Matrix (Fin 5) (Fin 10) ℝ × (Fin N → Fin 5 → ℝ) × (Fin N → Fin 10 → ℝ) ×
        (Fin N → Fin 10 ⊕ Fin 10 → ℝ) × (Fin N → Fin 5 ⊕ Fin 5 → ℝ) ↦
      (((1 / (N : ℝ)) * ∑ i : Fin N, ‖WithLp.toLp 2 (p.2.1 i)‖ ^ 2 : ℝ) : EReal)) ''
    {p | origFlowMILPFeasible fBar c xObs demand p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2})
lemma origFlowMILPOptVal_def {N : ℕ} (fBar : ℝ)
    (c xObs demand : Fin N → Fin 5 → ℝ) :
    origFlowMILPOptVal fBar c xObs demand =
      sInf ((fun p : Matrix (Fin 5) (Fin 10) ℝ × (Fin N → Fin 5 → ℝ) × (Fin N → Fin 10 → ℝ) ×
            (Fin N → Fin 10 ⊕ Fin 10 → ℝ) × (Fin N → Fin 5 ⊕ Fin 5 → ℝ) ↦
          (((1 / (N : ℝ)) * ∑ i : Fin N, ‖WithLp.toLp 2 (p.2.1 i)‖ ^ 2 : ℝ) : EReal)) ''
        {p | origFlowMILPFeasible fBar c xObs demand p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2}) := rfl

private lemma coord_sq_le_norm_sq (v : Fin 5 → ℝ) (r : Fin 5) :
    v r ^ 2 ≤ ‖WithLp.toLp 2 v‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  simpa using Finset.single_le_sum (f := fun j : Fin 5 ↦ v j ^ 2)
    (fun j _ ↦ sq_nonneg (v j)) (Finset.mem_univ r)

private lemma orig_optVal_zero_of_zero_gamma {fBar : ℝ} {c xObs demand : Fin 1 → Fin 5 → ℝ}
    {A : Matrix (Fin 5) (Fin 10) ℝ} {z : Fin 1 → Fin 10 → ℝ}
    {lam : Fin 1 → Fin 10 ⊕ Fin 10 → ℝ} {beta : Fin 1 → Fin 5 ⊕ Fin 5 → ℝ}
    (hfeas : origFlowMILPFeasible fBar c xObs demand A 0 z lam beta) :
    origFlowMILPOptVal fBar c xObs demand = 0 := by
  refine le_antisymm ?_ ?_
  · have hle : origFlowMILPOptVal fBar c xObs demand ≤
        (((1 / ((1 : ℕ) : ℝ)) *
          ∑ i : Fin 1, ‖WithLp.toLp 2 ((0 : Fin 1 → Fin 5 → ℝ) i)‖ ^ 2 : ℝ) : EReal) :=
      sInf_le ⟨(A, 0, z, lam, beta), hfeas, rfl⟩
    simpa using hle
  · refine le_sInf ?_
    rintro _ ⟨p, _, rfl⟩
    exact EReal.coe_nonneg.mpr
      (mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))

private lemma erratum_predSq_lb {fBar : ℝ} {c xObs demand : Fin 1 → Fin 5 → ℝ}
    (hfBar : 0 ≤ fBar) (hd : ∀ r : Fin 5, 0 ≤ demand 0 r ∧ demand 0 r ≤ 3.5)
    (hsep : ∀ g : Fin 5 → ℝ, c 0 ⬝ᵥ (xObs 0 + g) ≤ c 0 ⬝ᵥ demand 0 → 1 ≤ g 0 ^ 2)
    (A : Matrix (Fin 5) (Fin 10) ℝ) (gamma : Fin 1 → Fin 5 → ℝ)
    (hfeas : problem2PredSqFeasible fBar c xObs demand A gamma) :
    1 ≤ (1 / (1 : ℝ)) * ∑ i : Fin 1, ‖WithLp.toLp 2 (gamma i)‖ ^ 2 := by
  have hd_feas : isProblem2ForwardFeasible A fBar (demand 0) (demand 0) :=
    (isProblem2ForwardFeasible_iff).mpr ⟨0, by simp, fun _ ↦ ⟨neg_nonpos.mpr hfBar, hfBar⟩, hd⟩
  have hsq : 1 ≤ gamma 0 0 ^ 2 := hsep (gamma 0) ((hfeas.2 0).2 (demand 0) hd_feas)
  simpa using hsq.trans (coord_sq_le_norm_sq (gamma 0) 0)

/-- Sign-reversal counterexample for `origFlowMILPOptVal`: with `N = 1`, `fBar = 10`,
`demand = (1, 0, 0, 0, 0)`, `c = (-1, 0, 0, 0, 0)`, and `x_1 = (0, 0, 0, 0, 0)`, every
`A ∈ {0, 1}^{5 × 10}` incurs true squared predictability loss `≥ 1` (with true and repaired
minimum equal to `1`), whereas `origFlowMILPFeasible` is feasible at `γ = 0` (via `A_{0,0} = 1`,
`z = (-1, 0, ..., 0)`, `λ = 0`, `β_0^{low} = 9`, `β_0^{up} = 10`), yielding objective `0`. -/
theorem erratum_refor_flow_disproof :
    let fBar : ℝ := 10
    let demand : Fin 1 → Fin 5 → ℝ := fun _ r ↦ if r = 0 then 1 else 0
    let c : Fin 1 → Fin 5 → ℝ := fun _ r ↦ if r = 0 then -1 else 0
    let xObs : Fin 1 → Fin 5 → ℝ := fun _ _ ↦ 0
    (∃ A gamma z lam beta,
      origFlowMILPFeasible fBar c xObs demand A gamma z lam beta ∧
      (1 / (1 : ℝ)) * ∑ i : Fin 1, ‖WithLp.toLp 2 (gamma i)‖ ^ 2 = 0) ∧
    origFlowMILPOptVal fBar c xObs demand = 0 ∧
    (∀ A gamma, problem2PredSqFeasible fBar c xObs demand A gamma →
      1 ≤ (1 / (1 : ℝ)) * ∑ i : Fin 1, ‖WithLp.toLp 2 (gamma i)‖ ^ 2) ∧
    problem2PredSqOptVal fBar c xObs demand = 1 ∧
    repairedFlowMILPOptVal fBar c xObs demand = 1 := by
  intro fBar demand c xObs
  let A₀ : Matrix (Fin 5) (Fin 10) ℝ := Matrix.of fun r m ↦ if r = 0 ∧ m = 0 then 1 else 0
  let z₀ : Fin 1 → Fin 10 → ℝ := fun _ m ↦ if m = 0 then -1 else 0
  let lam₀ : Fin 1 → Fin 10 ⊕ Fin 10 → ℝ := fun _ _ ↦ 0
  let beta₀ : Fin 1 → Fin 5 ⊕ Fin 5 → ℝ :=
    fun _ j ↦ match j with | .inl 0 => 9 | .inr 0 => 10 | _ => 0
  have horig_feas : origFlowMILPFeasible fBar c xObs demand A₀ 0 z₀ lam₀ beta₀ := by
    refine ⟨fun r m ↦ by dsimp [A₀]; split_ifs <;> simp, fun i ↦ ?_⟩
    fin_cases i; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · ext r; fin_cases r <;> simp [xObs, A₀, z₀, demand, Matrix.mulVec, dotProduct]
    · rw [mem_nonnegOrthant_problem2H_iff]; intro m; fin_cases m <;> norm_num [z₀, fBar]
    · rw [mem_nonnegOrthant_problem2G_iff]; intro r; norm_num [xObs]
    · simp only [xObs, Pi.zero_apply, add_zero, c, demand, lam₀, beta₀, problem2h, problem2g,
        problem2G, dotProduct, Matrix.mulVec, boxMatrix_apply_inl, boxMatrix_apply_inr,
        Fintype.sum_sum_type, Fin.sum_univ_succ, Sum.elim_inl, Sum.elim_inr]; norm_num
    · rw [mem_innerDual_nonnegOrthant_iff]; intro _; rfl
    · rw [mem_innerDual_nonnegOrthant_iff]; rintro (r | r) <;> fin_cases r <;> norm_num [beta₀]
    · have hlam0 : lam₀ 0 = 0 := rfl; rw [hlam0, Matrix.zero_vecMul, sub_zero]; ext m
      simp only [Pi.sub_apply, Pi.zero_apply, Matrix.vecMul, dotProduct, c, beta₀, problem2G,
        Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_five, boxMatrix_apply_inl,
        boxMatrix_apply_inr, Fin.isValue, Fin.reduceEq, ↓reduceIte]; ring
  have horig_obj :
      (1 / (1 : ℝ)) * ∑ i : Fin 1, ‖WithLp.toLp 2 ((0 : Fin 1 → Fin 5 → ℝ) i)‖ ^ 2 = 0 := by simp
  have horig_val : origFlowMILPOptVal fBar c xObs demand = 0 :=
    orig_optVal_zero_of_zero_gamma horig_feas
  have htrue_lb : ∀ A gamma, problem2PredSqFeasible fBar c xObs demand A gamma →
      1 ≤ (1 / (1 : ℝ)) * ∑ i : Fin 1, ‖WithLp.toLp 2 (gamma i)‖ ^ 2 :=
    erratum_predSq_lb (by norm_num [fBar]) (fun r ↦ by fin_cases r <;> norm_num [demand])
      fun g hle ↦ by simp only [c, xObs, demand, Pi.add_apply, dotProduct, Fin.sum_univ_five,
        Fin.isValue, ite_mul, neg_mul, one_mul, zero_mul, ↓reduceIte, Fin.reduceEq,
        add_zero] at hle; nlinarith
  have htrue_wit : problem2PredSqFeasible fBar c xObs demand 0 demand := by
    refine ⟨fun _ _ ↦ Or.inl rfl, fun i ↦ ?_⟩; fin_cases i
    refine ⟨(isProblem2ForwardFeasible_iff).mpr ⟨0, by ext r; simp [xObs, demand],
      fun _ ↦ by norm_num [fBar], fun r ↦ by fin_cases r <;> norm_num [xObs, demand]⟩,
      fun x' hx' ↦ ?_⟩
    obtain ⟨z', hx'Eq, _, _⟩ := (isProblem2ForwardFeasible_iff).mp hx'
    have hxObs0 : xObs 0 = 0 := rfl; rw [hxObs0, zero_add, hx'Eq, Matrix.zero_mulVec, zero_add]
  have htrue_val : problem2PredSqOptVal fBar c xObs demand = 1 := by
    refine le_antisymm ?_ ?_
    · have hle : problem2PredSqOptVal fBar c xObs demand ≤
          (((1 / ((1 : ℕ) : ℝ)) * ∑ i : Fin 1, ‖WithLp.toLp 2 (demand i)‖ ^ 2 : ℝ) : EReal) :=
        sInf_le ⟨(0, demand), htrue_wit, rfl⟩
      simpa [demand, EuclideanSpace.real_norm_sq_eq] using hle
    · refine le_sInf ?_
      rintro _ ⟨⟨A, g⟩, h, rfl⟩
      dsimp only
      rw [← EReal.coe_one, EReal.coe_le_coe_iff]
      simpa using htrue_lb A g h
  refine ⟨⟨A₀, 0, z₀, lam₀, beta₀, horig_feas, horig_obj⟩, horig_val, htrue_lb, htrue_val, ?_⟩
  rw [repairedFlowMILPOptVal_eq_problem2PredSqOptVal, htrue_val]

/-- Companion erratum counterexample with nonnegative costs `c = (1, 0, 0, 0, 0)` and a genuine
`K_5` edge-incidence matrix `A_k5` whose 10 columns encode the 10 pairs `{u, v}` of 5 buses. -/
theorem erratum_refor_flow_disproof_posCost :
    let fBar : ℝ := 10
    let demand : Fin 1 → Fin 5 → ℝ := fun _ r ↦ if r = 0 then 1 else 0
    let c : Fin 1 → Fin 5 → ℝ := fun _ r ↦ if r = 0 then 1 else 0
    let xObs : Fin 1 → Fin 5 → ℝ := fun _ r ↦ if r = 0 then 2 else if r = 1 then 1 else 0
    let pairFrom : Fin 10 → Fin 5 := ![0, 0, 0, 0, 1, 1, 1, 2, 2, 3]
    let pairTo : Fin 10 → Fin 5 := ![1, 2, 3, 4, 2, 3, 4, 3, 4, 4]
    let A_k5 : Matrix (Fin 5) (Fin 10) ℝ :=
      Matrix.of fun r m ↦ if r = pairFrom m ∨ r = pairTo m then 1 else 0
    (∀ m : Fin 10, ∑ r : Fin 5, A_k5 r m = 2) ∧
    (∃ gamma z lam beta,
      origFlowMILPFeasible fBar c xObs demand A_k5 gamma z lam beta ∧
      (1 / (1 : ℝ)) * ∑ i : Fin 1, ‖WithLp.toLp 2 (gamma i)‖ ^ 2 = 0) ∧
    origFlowMILPOptVal fBar c xObs demand = 0 ∧
    (∀ A gamma, problem2PredSqFeasible fBar c xObs demand A gamma →
      1 ≤ (1 / (1 : ℝ)) * ∑ i : Fin 1, ‖WithLp.toLp 2 (gamma i)‖ ^ 2) := by
  intro fBar demand c xObs pairFrom pairTo A_k5
  let z₀ : Fin 1 → Fin 10 → ℝ := fun _ m ↦ if m = 0 then 1 else 0
  let lam₀ : Fin 1 → Fin 10 ⊕ Fin 10 → ℝ := fun _ _ ↦ 0
  let beta₀ : Fin 1 → Fin 5 ⊕ Fin 5 → ℝ :=
    fun _ j ↦ match j with | .inl 0 => 11 | .inr 0 => 10 | _ => 0
  have hcol : ∀ m : Fin 10, ∑ r : Fin 5, A_k5 r m = 2 := by
    intro m; fin_cases m <;> simp [A_k5, pairFrom, pairTo, Fin.sum_univ_five] <;> norm_num
  have horig_feas : origFlowMILPFeasible fBar c xObs demand A_k5 0 z₀ lam₀ beta₀ := by
    refine ⟨fun r m ↦ by dsimp [A_k5]; split_ifs <;> simp, fun i ↦ ?_⟩
    fin_cases i; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · ext r; fin_cases r <;>
        simp [xObs, A_k5, pairFrom, pairTo, z₀, demand, Matrix.mulVec, dotProduct]; norm_num
    · rw [mem_nonnegOrthant_problem2H_iff]; intro m; fin_cases m <;> norm_num [z₀, fBar]
    · rw [mem_nonnegOrthant_problem2G_iff]; intro r; fin_cases r <;> norm_num [xObs]
    · simp only [xObs, Pi.zero_apply, add_zero, c, demand, lam₀, beta₀, problem2h, problem2g,
        problem2G, dotProduct, Matrix.mulVec, boxMatrix_apply_inl, boxMatrix_apply_inr,
        Fintype.sum_sum_type, Fin.sum_univ_succ, Sum.elim_inl, Sum.elim_inr]; norm_num
    · rw [mem_innerDual_nonnegOrthant_iff]; intro _; rfl
    · rw [mem_innerDual_nonnegOrthant_iff]; rintro (r | r) <;> fin_cases r <;> norm_num [beta₀]
    · have hlam0 : lam₀ 0 = 0 := rfl; rw [hlam0, Matrix.zero_vecMul, sub_zero]; ext m
      simp only [Pi.sub_apply, Pi.zero_apply, Matrix.vecMul, dotProduct, c, beta₀, problem2G,
        Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_five, boxMatrix_apply_inl,
        boxMatrix_apply_inr, Fin.isValue, Fin.reduceEq, ↓reduceIte]; ring
  have horig_obj :
      (1 / (1 : ℝ)) * ∑ i : Fin 1, ‖WithLp.toLp 2 ((0 : Fin 1 → Fin 5 → ℝ) i)‖ ^ 2 = 0 := by simp
  have horig_val : origFlowMILPOptVal fBar c xObs demand = 0 :=
    orig_optVal_zero_of_zero_gamma horig_feas
  have htrue_lb : ∀ A gamma, problem2PredSqFeasible fBar c xObs demand A gamma →
      1 ≤ (1 / (1 : ℝ)) * ∑ i : Fin 1, ‖WithLp.toLp 2 (gamma i)‖ ^ 2 :=
    erratum_predSq_lb (by norm_num [fBar]) (fun r ↦ by fin_cases r <;> norm_num [demand])
      fun g hle ↦ by
        simp only [c, xObs, demand, Pi.add_apply, dotProduct, Fin.sum_univ_five, Fin.isValue,
          ite_mul, one_mul, zero_mul, ↓reduceIte, Fin.reduceEq, add_zero] at hle
        nlinarith
  exact ⟨hcol, ⟨0, z₀, lam₀, beta₀, horig_feas, horig_obj⟩, horig_val, htrue_lb⟩

/-- Sign-erratum counterexample satisfying all standing 5-bus benchmark bounds simultaneously
(`fBar = 3.5` matching `fiveBusLineCap`, `demand 0 ∈ fiveBusTrainingDemandBox`, generator costs in
`fiveBusTrainingCostBox` with zero cost at load-only buses `1, 3`, `xObs 0 ∈ [0, 3.5]^5`, and the
`K_5` unsigned edge-incidence matrix `A_k5`): `origFlowMILPOptVal` equals `0` at `γ = 0`, whereas
both `problem2PredSqOptVal` and `repairedFlowMILPOptVal` are at least `9 / 11`. -/
theorem erratum_refor_flow_disproof_section4Boxes :
    let fBar : ℝ := 3.5
    let demand : Fin 1 → Fin 5 → ℝ := fun _ ↦ ![0.5, 0.5, 0.5, 0.5, 1.0]
    let c : Fin 1 → Fin 5 → ℝ := fun _ ↦ ![0.5, 0, 0.5, 0, 1.5]
    let xObs : Fin 1 → Fin 5 → ℝ := fun _ ↦ ![0.5, 0.5, 0.5, 1.5, 2.0]
    let pairFrom : Fin 10 → Fin 5 := ![0, 0, 0, 0, 1, 1, 1, 2, 2, 3]
    let pairTo : Fin 10 → Fin 5 := ![1, 2, 3, 4, 2, 3, 4, 3, 4, 4]
    let A_k5 : Matrix (Fin 5) (Fin 10) ℝ :=
      Matrix.of fun r m ↦ if r = pairFrom m ∨ r = pairTo m then 1 else 0
    (∀ m : Fin 5, fiveBusLineCap m = fBar) ∧
    demand 0 ∈ fiveBusTrainingDemandBox ∧
    ![c 0 0, c 0 2, c 0 4] ∈ fiveBusTrainingCostBox ∧
    (c 0 1 = 0 ∧ c 0 3 = 0) ∧
    (∀ r : Fin 5, 0 ≤ xObs 0 r ∧ xObs 0 r ≤ 3.5) ∧
    (∀ m : Fin 10, ∑ r : Fin 5, A_k5 r m = 2) ∧
    (∃ z lam beta, origFlowMILPFeasible fBar c xObs demand A_k5 0 z lam beta) ∧
    origFlowMILPOptVal fBar c xObs demand = 0 ∧
    (∀ A gamma, problem2PredSqFeasible fBar c xObs demand A gamma →
      (9 / 11 : ℝ) ≤ ‖WithLp.toLp 2 (gamma 0)‖ ^ 2) ∧
    ((9 / 11 : ℝ) : EReal) ≤ problem2PredSqOptVal fBar c xObs demand ∧
    ((9 / 11 : ℝ) : EReal) ≤ repairedFlowMILPOptVal fBar c xObs demand := by
  intro fBar demand c xObs pairFrom pairTo A_k5
  have hcap : ∀ m : Fin 5, fiveBusLineCap m = fBar := fun _ ↦ rfl
  have hd_box : demand 0 ∈ fiveBusTrainingDemandBox := by
    simp only [fiveBusTrainingDemandBox, Set.mem_ofPred_eq, Set.mem_Icc, demand]
    norm_num
  have hc_box : ![c 0 0, c 0 2, c 0 4] ∈ fiveBusTrainingCostBox := by
    simp only [fiveBusTrainingCostBox, Set.mem_ofPred_eq, Set.mem_Icc, c]
    norm_num
  have hc_load : c 0 1 = 0 ∧ c 0 3 = 0 := ⟨rfl, rfl⟩
  have hx_box : ∀ r : Fin 5, 0 ≤ xObs 0 r ∧ xObs 0 r ≤ 3.5 := by
    intro r; fin_cases r <;> norm_num [xObs]
  have hd_le : ∀ r : Fin 5, 0 ≤ demand 0 r ∧ demand 0 r ≤ 3.5 := by
    intro r; fin_cases r <;> norm_num [demand]
  have hcol : ∀ m : Fin 10, ∑ r : Fin 5, A_k5 r m = 2 := by
    intro m; fin_cases m <;> simp [A_k5, pairFrom, pairTo, Fin.sum_univ_five] <;> norm_num
  let z₀ : Fin 1 → Fin 10 → ℝ := fun _ m ↦ if m = 9 then 1 else 0
  let lam₀ : Fin 1 → Fin 10 ⊕ Fin 10 → ℝ :=
    fun _ j ↦ match j with | .inl m => (c 0 ᵥ* A_k5) m | .inr _ => 0
  let beta₀ : Fin 1 → Fin 5 ⊕ Fin 5 → ℝ := fun _ _ ↦ 10
  have hbeta_G : beta₀ 0 ᵥ* problem2G = 0 := by
    ext r; rw [problem2G, boxMatrix_vecMul]; simp [beta₀]
  have horig_feas : origFlowMILPFeasible fBar c xObs demand A_k5 0 z₀ lam₀ beta₀ := by
    refine ⟨fun r m ↦ by dsimp [A_k5]; split_ifs <;> simp, Fin.forall_fin_one.mpr ?_⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · ext r; fin_cases r <;>
        simp [xObs, A_k5, pairFrom, pairTo, z₀, demand, Matrix.mulVec, dotProduct] <;> norm_num
    · rw [mem_nonnegOrthant_problem2H_iff]; intro m; fin_cases m <;> norm_num [z₀, fBar]
    · rw [mem_nonnegOrthant_problem2G_iff]; exact fun r ↦ by simpa using hx_box r
    · have hbG_d : beta₀ 0 ⬝ᵥ (problem2G *ᵥ demand 0) = 0 := by
        rw [Matrix.dotProduct_mulVec, hbeta_G, zero_dotProduct]
      have hlam_h : lam₀ 0 ⬝ᵥ problem2h fBar = -35 := by
        simp only [lam₀, problem2h, dotProduct, Fintype.sum_sum_type, zero_mul,
          Finset.sum_const_zero, add_zero, Matrix.vecMul, c, A_k5, pairFrom, pairTo, fBar,
          Fin.sum_univ_five]
        norm_num [Fin.sum_univ_succ]
      have hbeta_g : beta₀ 0 ⬝ᵥ problem2g = -175 := by
        simp only [beta₀, problem2g, dotProduct, Fintype.sum_sum_type, Sum.elim_inl,
          Sum.elim_inr, Fin.sum_univ_five]
        norm_num
      have hcx : c 0 ⬝ᵥ (xObs 0 + (0 : Fin 1 → Fin 5 → ℝ) 0) - c 0 ⬝ᵥ demand 0 = 1.5 := by
        simp only [Pi.zero_apply, add_zero, c, xObs, demand, dotProduct, Fin.sum_univ_five]
        norm_num
      linarith
    · rw [mem_innerDual_nonnegOrthant_iff]
      rintro (m | m)
      · simp only [lam₀, Matrix.vecMul, dotProduct]
        refine Finset.sum_nonneg fun r _ ↦ mul_nonneg ?_ ?_
        · fin_cases r <;> norm_num [c]
        · dsimp [A_k5]; split_ifs <;> norm_num
      · exact le_rfl
    · rw [mem_innerDual_nonnegOrthant_iff]; intro _; norm_num [beta₀]
    · rw [← Matrix.vecMul_vecMul, hbeta_G, Matrix.zero_vecMul, sub_zero]
      ext m; rw [Pi.sub_apply, Pi.zero_apply, problem2H, boxMatrix_vecMul]; simp [lam₀]
  have horig_val : origFlowMILPOptVal fBar c xObs demand = 0 :=
    orig_optVal_zero_of_zero_gamma horig_feas
  have htrue_lb : ∀ A gamma, problem2PredSqFeasible fBar c xObs demand A gamma →
      (9 / 11 : ℝ) ≤ ‖WithLp.toLp 2 (gamma 0)‖ ^ 2 := by
    intro A gamma hfeas
    have hd_feas : isProblem2ForwardFeasible A fBar (demand 0) (demand 0) :=
      isProblem2ForwardFeasible_iff.mpr ⟨0, by simp, fun _ ↦ by norm_num [fBar], hd_le⟩
    have hle := (hfeas.2 0).2 (demand 0) hd_feas
    simp only [c, xObs, demand, Pi.add_apply, dotProduct, Fin.sum_univ_five, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one] at hle
    simp only [Matrix.cons_val] at hle
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_five]
    nlinarith [sq_nonneg (gamma 0 1), sq_nonneg (gamma 0 3),
      sq_nonneg (gamma 0 0 - gamma 0 2), sq_nonneg (3 * gamma 0 0 - gamma 0 4),
      sq_nonneg (3 * gamma 0 2 - gamma 0 4)]
  have htrue_val : ((9 / 11 : ℝ) : EReal) ≤ problem2PredSqOptVal fBar c xObs demand := by
    refine le_sInf ?_
    rintro _ ⟨⟨A, gamma⟩, h, rfl⟩
    refine EReal.coe_le_coe_iff.mpr ?_
    simpa using htrue_lb A gamma h
  have hrep_val : ((9 / 11 : ℝ) : EReal) ≤ repairedFlowMILPOptVal fBar c xObs demand := by
    rwa [repairedFlowMILPOptVal_eq_problem2PredSqOptVal]
  exact ⟨hcap, hd_box, hc_box, hc_load, hx_box, hcol, ⟨z₀, lam₀, beta₀, horig_feas⟩,
    horig_val, htrue_lb, htrue_val, hrep_val⟩

end Problem2Reformulation

end Papers.arxiv_2505_15025
