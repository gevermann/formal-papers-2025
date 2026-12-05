module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joshua A. Taylor, "Convex Pollution Control
   of Wastewater Treatment Systems", arXiv:2510.03918, https://arxiv.org/abs/2510.03918.
   Original paper copyright (c) 2025 Joshua A. Taylor, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical models,
   statements, and proofs translated and formalized in Lean 4; no endorsement by the original
   author is implied. See README.md. -/

public import Papers.arxiv_2510_03918.SewerNetwork
public import Papers.arxiv_2510_03918.GrowthKineticsSOC
public import Papers.arxiv_2510_03918.DiscretizationActuation
public import Papers.arxiv_2510_03918.PerformanceMetrics
public import PaperLib.Optimization.Conic.SecondOrderCone
public import TauCeti.Analysis.Convex.Polyhedron.Basic

/-!
# Bilinear Linearization, Trajectory SOCP, Receding-Horizon MPC, and Conventional Controller

This module formalizes Section 3 (`\label{sec:optimization}` through
`\label{sec:sewer:flowcontroller}`) of `PollutionControlTCST.tex`:

1. **Bilinear linearization of plant concentration dynamics**:
   `linearizedPlantConcRHS` (`\hat{\mathcal{D}}_{\xi_i}(n)`),
   `HasLinearizedPlantConcDynamics`, exactness when nominal concentration
   estimates and relaxed reaction rates match the nonlinear dynamics
   (`hasLinearizedPlantConcDynamics_iff_hasDiscPlantConcDynamics`), and polyhedrality of the
   linearized dynamics constraints in the finite-horizon trajectory space.
2. **Trajectory optimization SOCP**:
   `FullTrajPoint`, `HasTrajInitialConditions` (`\label{P4}`–`\label{P6}`),
   `HasPlantKineticsRelaxation` (`\label{P0}`–`\label{P1}`), and the full feasible set
   `trajFeasibleSet`, proving convexity (`convex_trajFeasibleSet`) and
   closedness (`isClosed_trajFeasibleSet`) for concave continuous growth kinetics, exact
   Lorentz second-order cone reformulations for Contois (`trajFeasibleSet_contois_iff_soc`) and
   constant-biomass Monod (`trajFeasibleSet_monod_iff_soc`) kinetics, and epigraph reformulation
   of the full objective `\mathcal{F}(Q, V, \xi, T) \le \eta` into linear and Lorentz cone
   constraints (`trajEpigraph_iff_socp`).
3. **Receding-horizon MPC step and conventional volume-based controller**:
   `mpcInitialConditionsOfObs`, `mpcAppliedControl`, admissibility of extracted period-`n`
   actuator setpoints (`mpcAppliedControl_admissible`), the conventional flow-rate controller
   feasible set `flowControllerFeasibleSet` (polyhedral, closed, and convex), projection of
   `trajFeasibleSet` onto `flowControllerFeasibleSet`, and a non-vacuity witness on
   `sampleThreeTankNetwork` with positive Contois reaction rates.

## Main declarations

* **Bilinear linearization**: `Papers.arxiv_2510_03918.linearizedPlantConcRHS`,
  `Papers.arxiv_2510_03918.HasLinearizedPlantConcDynamics`,
  `Papers.arxiv_2510_03918.hasLinearizedPlantConcDynamics_iff_hasDiscPlantConcDynamics`,
  `Papers.arxiv_2510_03918.isConvexPolyhedron_linearizedPlantConcDynamics`.
* **Trajectory SOCP**: `Papers.arxiv_2510_03918.FullTrajPoint`,
  `Papers.arxiv_2510_03918.HasTrajInitialConditions`,
  `Papers.arxiv_2510_03918.isConvexPolyhedron_trajInitialConditions`,
  `Papers.arxiv_2510_03918.HasPlantKineticsRelaxation`,
  `Papers.arxiv_2510_03918.convex_plantKineticsRelaxation`,
  `Papers.arxiv_2510_03918.isClosed_plantKineticsRelaxation`,
  `Papers.arxiv_2510_03918.trajFeasibleSet`,
  `Papers.arxiv_2510_03918.convex_trajFeasibleSet`,
  `Papers.arxiv_2510_03918.isClosed_trajFeasibleSet`,
  `Papers.arxiv_2510_03918.trajFeasibleSet_contois_iff_soc`,
  `Papers.arxiv_2510_03918.trajFeasibleSet_monod_iff_soc`,
  `Papers.arxiv_2510_03918.trajEpigraph_iff_socp`.
* **MPC step & conventional controller**:
  `Papers.arxiv_2510_03918.mpcInitialConditionsOfObs`,
  `Papers.arxiv_2510_03918.mpcAppliedControl`,
  `Papers.arxiv_2510_03918.mpcAppliedControl_admissible`,
  `Papers.arxiv_2510_03918.flowControllerFeasibleSet`,
  `Papers.arxiv_2510_03918.isConvexPolyhedron_flowControllerFeasible`,
  `Papers.arxiv_2510_03918.isClosed_flowControllerFeasible`,
  `Papers.arxiv_2510_03918.convex_flowControllerFeasible`,
  `Papers.arxiv_2510_03918.fst_mem_flowControllerFeasibleSet_of_mem_trajFeasibleSet`,
  `Papers.arxiv_2510_03918.exists_mem_trajFeasibleSet_sampleThreeTankNetwork`.

## Source correspondence

* `\label{sec:concapprox}`, `\label{discdynxi1}`: `linearizedPlantConcRHS`,
  `HasLinearizedPlantConcDynamics`,
  `hasLinearizedPlantConcDynamics_iff_hasDiscPlantConcDynamics`,
  `isConvexPolyhedron_linearizedPlantConcDynamics`.
* `\label{sec:trajectory}`, `\label{P0}`–`\label{P7}`:
  `FullTrajPoint`, `HasTrajInitialConditions`, `HasPlantKineticsRelaxation`, `trajFeasibleSet`,
  `convex_trajFeasibleSet`, `isClosed_trajFeasibleSet`, `trajFeasibleSet_contois_iff_soc`,
  `trajFeasibleSet_monod_iff_soc`, `trajEpigraph_iff_socp`, `mpcInitialConditionsOfObs`,
  `mpcAppliedControl`, `mpcAppliedControl_admissible`.
* `\label{sec:sewer:flowcontroller}`: `flowControllerFeasibleSet`,
  `isConvexPolyhedron_flowControllerFeasible`, `isClosed_flowControllerFeasible`,
  `convex_flowControllerFeasible`, `fst_mem_flowControllerFeasibleSet_of_mem_trajFeasibleSet`.

## Formalization Notes

* In Section 3 (`\label{sec:trajectory}`, Eq. `\label{P4}`), the source writes
  `Q_i(l) = Q_i^{\mathrm{IC}}(l), i \in \mathcal{A}`, using single-tank index `i` for actuator
  pipe flows `Q_{ij}(l) = Q_{ij}^{\mathrm{IC}}(l), (i, j) \in \mathcal{A}`.
* In Section 3, the source states `(Q, V) \in \Omega`
  while plant CSO variables `Q_i^{\mathrm{CSO}}(l)` enter the objective and plant effluent balance
  `\tilde{Q}_i^{\mathrm{in}}(l) - Q_i^{\mathrm{CSO}}(l) = Q_i^{\mathrm{out}}(l),
  Q_i^{\mathrm{CSO}}(l) \ge 0`;
  `trajFeasibleSet` includes `HasPlantCSOEpigraphOn` explicitly.
-/

@[expose] public section

namespace Papers.arxiv_2510_03918

open scoped Matrix

/-! ### 1. Linearization of Bilinear Plant Concentration Dynamics -/

section LinearizedPlantDynamics

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- Linearized discrete-time treatment-plant concentration RHS
`\hat{\mathcal{D}}_{\xi_i}(n) = \kappa_i T_i(n) + (Q_i^{\mathrm{out}}(n) / \bar{V}_i)
(\hat{\xi}_i^{\mathrm{in}}(n) - \hat{\xi}_i(n))`. -/
noncomputable def linearizedPlantConcRHS {m r : ℕ} (net : SewerNetwork S)
    (κ : (i : S) → Matrix (Fin m) (Fin r) ℝ)
    (ξHatIn ξHat : ℤ → S → Fin m → ℝ)
    (qOut : ℤ → S → ℝ) (T : ℤ → S → Fin r → ℝ)
    (n : ℤ) (i : S) (c : Fin m) : ℝ :=
  (κ i *ᵥ T n i) c + (qOut n i / net.plantVol i) * (ξHatIn n i c - ξHat n i c)

/-- Definitional unfolding of `linearizedPlantConcRHS`. -/
theorem linearizedPlantConcRHS_def {m r : ℕ} (net : SewerNetwork S)
    (κ : (i : S) → Matrix (Fin m) (Fin r) ℝ)
    (ξHatIn ξHat : ℤ → S → Fin m → ℝ)
    (qOut : ℤ → S → ℝ) (T : ℤ → S → Fin r → ℝ)
    (n : ℤ) (i : S) (c : Fin m) :
    linearizedPlantConcRHS net κ ξHatIn ξHat qOut T n i c =
      (κ i *ᵥ T n i) c + (qOut n i / net.plantVol i) * (ξHatIn n i c - ξHat n i c) := rfl

@[simp, grind =] theorem linearizedPlantConcRHS_apply {m r : ℕ} (net : SewerNetwork S)
    (κ : (i : S) → Matrix (Fin m) (Fin r) ℝ)
    (ξHatIn ξHat : ℤ → S → Fin m → ℝ)
    (qOut : ℤ → S → ℝ) (T : ℤ → S → Fin r → ℝ)
    (n : ℤ) (i : S) (c : Fin m) :
    linearizedPlantConcRHS net κ ξHatIn ξHat qOut T n i c =
      (κ i *ᵥ T n i) c + (qOut n i / net.plantVol i) * (ξHatIn n i c - ξHat n i c) := rfl

theorem linearizedPlantConcRHS_zero {m r : ℕ} (net : SewerNetwork S)
    (κ : (i : S) → Matrix (Fin m) (Fin r) ℝ)
    (ξHatIn ξHat : ℤ → S → Fin m → ℝ) (n : ℤ) (i : S) (c : Fin m) :
    linearizedPlantConcRHS net κ ξHatIn ξHat 0 0 n i c = 0 := by
  simp [linearizedPlantConcRHS]

/-- Linearized discretized plant concentration dynamics over `N`. -/
def HasLinearizedPlantConcDynamics {m r : ℕ} (net : SewerNetwork S) (N : Finset ℤ)
    (δ : ℝ) (K : ℕ) (α : Fin (K + 1) → ℝ)
    (κ : (i : S) → Matrix (Fin m) (Fin r) ℝ)
    (ξHatIn ξHat : ℤ → S → Fin m → ℝ)
    (qOut : ℤ → S → ℝ) (ξ : ℤ → S → Fin m → ℝ) (T : ℤ → S → Fin r → ℝ) : Prop :=
  ∀ i ∈ net.plants, ∀ c : Fin m, ∀ n ∈ N,
    ξ n i c - ξ (n - 1) i c =
      δ * ∑ k : Fin (K + 1), α k *
        linearizedPlantConcRHS net κ ξHatIn ξHat qOut T (n - (k : ℤ)) i c

/-- Definitional unfolding of `HasLinearizedPlantConcDynamics`. -/
theorem hasLinearizedPlantConcDynamics_def {m r : ℕ} (net : SewerNetwork S) (N : Finset ℤ)
    (δ : ℝ) (K : ℕ) (α : Fin (K + 1) → ℝ)
    (κ : (i : S) → Matrix (Fin m) (Fin r) ℝ)
    (ξHatIn ξHat : ℤ → S → Fin m → ℝ)
    (qOut : ℤ → S → ℝ) (ξ : ℤ → S → Fin m → ℝ) (T : ℤ → S → Fin r → ℝ) :
    HasLinearizedPlantConcDynamics net N δ K α κ ξHatIn ξHat qOut ξ T ↔
      ∀ i ∈ net.plants, ∀ c : Fin m, ∀ n ∈ N,
        ξ n i c - ξ (n - 1) i c =
          δ * ∑ k : Fin (K + 1), α k *
            linearizedPlantConcRHS net κ ξHatIn ξHat qOut T (n - (k : ℤ)) i c := Iff.rfl

@[simp, grind =] theorem hasLinearizedPlantConcDynamics_iff {m r : ℕ} {net : SewerNetwork S}
    {N : Finset ℤ} {δ : ℝ} {K : ℕ} {α : Fin (K + 1) → ℝ}
    {κ : (i : S) → Matrix (Fin m) (Fin r) ℝ}
    {ξHatIn ξHat : ℤ → S → Fin m → ℝ}
    {qOut : ℤ → S → ℝ} {ξ : ℤ → S → Fin m → ℝ} {T : ℤ → S → Fin r → ℝ} :
    HasLinearizedPlantConcDynamics net N δ K α κ ξHatIn ξHat qOut ξ T ↔
      ∀ i ∈ net.plants, ∀ c : Fin m, ∀ n ∈ N,
        ξ n i c - ξ (n - 1) i c =
          δ * ∑ k : Fin (K + 1), α k *
            linearizedPlantConcRHS net κ ξHatIn ξHat qOut T (n - (k : ℤ)) i c := Iff.rfl

/-- **Exactness of the bilinear linearization**: when `T l i = φ i (ξ l i)`,
`ξHatIn l i = delayedPlantInletConc pipeDelay qIn qPipe ξ l i`, and `ξHat l i = ξ l i` at all
evaluated steps, `HasLinearizedPlantConcDynamics` is equivalent to the exact nonlinear
`HasDiscPlantConcDynamics`. -/
theorem hasLinearizedPlantConcDynamics_iff_hasDiscPlantConcDynamics {m r : ℕ}
    {net : SewerNetwork S} {N : Finset ℤ} {δ : ℝ} {K : ℕ} {α : Fin (K + 1) → ℝ}
    {pipeDelay : S × S → ℕ}
    {κ : (i : S) → Matrix (Fin m) (Fin r) ℝ}
    {φ : (i : S) → (Fin m → ℝ) → Fin r → ℝ}
    {ξHatIn ξHat : ℤ → S → Fin m → ℝ}
    {qIn qOut : ℤ → S → ℝ} {qPipe : ℤ → S × S → ℝ}
    {ξ : ℤ → S → Fin m → ℝ} {T : ℤ → S → Fin r → ℝ}
    (hT : ∀ n ∈ N, ∀ k : Fin (K + 1), ∀ i ∈ net.plants,
      T (n - (k : ℤ)) i = φ i (ξ (n - (k : ℤ)) i))
    (hIn : ∀ n ∈ N, ∀ k : Fin (K + 1), ∀ i ∈ net.plants, ∀ c : Fin m,
      ξHatIn (n - (k : ℤ)) i c =
        delayedPlantInletConc pipeDelay qIn qPipe ξ (n - (k : ℤ)) i c)
    (hConc : ∀ n ∈ N, ∀ k : Fin (K + 1), ∀ i ∈ net.plants, ∀ c : Fin m,
      ξHat (n - (k : ℤ)) i c = ξ (n - (k : ℤ)) i c) :
    HasLinearizedPlantConcDynamics net N δ K α κ ξHatIn ξHat qOut ξ T ↔
      HasDiscPlantConcDynamics net N δ K α pipeDelay ξ κ φ qIn qOut qPipe := by
  simp only [hasLinearizedPlantConcDynamics_iff, hasDiscPlantConcDynamics_iff]
  refine forall₂_congr fun i hi ↦ forall_congr' fun c ↦ forall₂_congr fun n hn ↦ ?_
  have hsum :
      (∑ k : Fin (K + 1),
        α k * linearizedPlantConcRHS net κ ξHatIn ξHat qOut T (n - (k : ℤ)) i c) =
      ∑ k : Fin (K + 1),
        α k * discPlantConcRHS net pipeDelay κ φ qIn qOut qPipe ξ (n - (k : ℤ)) i c := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [linearizedPlantConcRHS_apply, discPlantConcRHS_def,
      hT n hn k i hi, hIn n hn k i hi c, delayedPlantInletConc_def, hConc n hn k i hi c]
  rw [hsum]

end LinearizedPlantDynamics

/-! ### 2. Full Trajectory Space, Constraints, and Polyhedral Subsets -/

section TrajectorySpace

/-- Finite-dimensional real product space of full SOCP trajectory variables
`((qPipe, qOut, qF, qCSO, V), ξ, T)` indexed by `TimeWindow τIC H`. -/
abbrev FullTrajPoint (S : Type*) (m r τIC H : ℕ) :=
  FlowTrajPoint S τIC H ×
    (TimeWindow τIC H → S → Fin m → ℝ) ×
    (TimeWindow τIC H → S → Fin r → ℝ)

private lemma isConvexPolyhedron_iInter' {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] {ι : Type*} [Finite ι] (f : ι → Set E)
    (hf : ∀ i, TauCeti.IsConvexPolyhedron (f i)) :
    TauCeti.IsConvexPolyhedron (⋂ i, f i) := by
  classical
  have hf' : ∀ i, ∃ (n : ℕ) (g : Fin n → (E →ᴬ[ℝ] ℝ)), f i = {x | ∀ j, g j x ≤ 0} :=
    fun i ↦ TauCeti.isConvexPolyhedron_iff.mp (hf i)
  choose n g hg using hf'
  have heq : (⋂ i, f i) = {x : E | ∀ p : Σ i, Fin (n i), g p.1 p.2 x ≤ 0} := by
    ext x; simp only [Set.mem_iInter, Set.mem_ofPred_eq, Sigma.forall]
    exact forall_congr' fun i ↦ by rw [hg i]; rfl
  rw [heq]; exact TauCeti.isConvexPolyhedron_setOf_forall (fun p : Σ i, Fin (n i) ↦ g p.1 p.2)

private lemma isConvexPolyhedron_ball' {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] {ι : Type*} (s : Finset ι) (P : ι → E → Prop)
    (hP : ∀ i ∈ s, TauCeti.IsConvexPolyhedron {x | P i x}) :
    TauCeti.IsConvexPolyhedron {x : E | ∀ i ∈ s, P i x} := by
  have heq : {x : E | ∀ i ∈ s, P i x} = ⋂ i : ↥s, {x | P i.1 x} := by ext x; simp
  rw [heq]; exact isConvexPolyhedron_iInter' (fun i : ↥s ↦ {x | P i.1 x}) fun i ↦ hP i.1 i.2

private lemma isConvexPolyhedron_ball₂' {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] {ι κ : Type*} (s : Finset ι) (t : Finset κ) (P : ι → κ → E → Prop)
    (hP : ∀ i ∈ s, ∀ j ∈ t, TauCeti.IsConvexPolyhedron {x | P i j x}) :
    TauCeti.IsConvexPolyhedron {x : E | ∀ i ∈ s, ∀ j ∈ t, P i j x} :=
  isConvexPolyhedron_ball' s _ fun i hi ↦ isConvexPolyhedron_ball' t _ fun j hj ↦ hP i hi j hj

private lemma isConvexPolyhedron_ball₃' {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] {ι κ ν : Type*} (s : Finset ι) (t : Finset κ) (u : Finset ν)
    (P : ι → κ → ν → E → Prop)
    (hP : ∀ i ∈ s, ∀ j ∈ t, ∀ k ∈ u, TauCeti.IsConvexPolyhedron {x | P i j k x}) :
    TauCeti.IsConvexPolyhedron {x : E | ∀ i ∈ s, ∀ j ∈ t, ∀ k ∈ u, P i j k x} :=
  isConvexPolyhedron_ball' s _ fun i hi ↦
    isConvexPolyhedron_ball₂' t u _ fun j hj k hk ↦ hP i hi j hj k hk

private lemma isConvexPolyhedron_linear_le' {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] (L : E →L[ℝ] ℝ) (c : ℝ) :
    TauCeti.IsConvexPolyhedron {x : E | L x ≤ c} := by
  have heq : {x : E | L x ≤ c} =
      {x : E | (L.toContinuousAffineMap - ContinuousAffineMap.const ℝ E c) x ≤ 0} := by
    ext x; simp
  rw [heq]; exact TauCeti.isConvexPolyhedron_setOf_le _

private lemma isConvexPolyhedron_le_linear' {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] (c : ℝ) (L : E →L[ℝ] ℝ) :
    TauCeti.IsConvexPolyhedron {x : E | c ≤ L x} := by
  have heq : {x : E | c ≤ L x} =
      {x : E | (ContinuousAffineMap.const ℝ E c - L.toContinuousAffineMap) x ≤ 0} := by
    ext x; simp
  rw [heq]; exact TauCeti.isConvexPolyhedron_setOf_le _

private lemma isConvexPolyhedron_linear_eq' {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] (L : E →L[ℝ] ℝ) (c : ℝ) :
    TauCeti.IsConvexPolyhedron {x : E | L x = c} := by
  have heq : {x : E | L x = c} = {x : E | L x ≤ c} ∩ {x : E | c ≤ L x} := by
    ext x; simp only [Set.mem_ofPred_eq, Set.mem_inter_iff]
    exact ⟨fun h ↦ ⟨h.le, h.ge⟩, fun ⟨h1, h2⟩ ↦ le_antisymm h1 h2⟩
  rw [heq]; exact (isConvexPolyhedron_linear_le' L c).inter (isConvexPolyhedron_le_linear' c L)

private noncomputable def evalExtFullCLM {α : Type*} [AddCommGroup α] [Module ℝ α]
    [TopologicalSpace α] (τIC H : ℕ) (t : ℤ) : (TimeWindow τIC H → α) →L[ℝ] α :=
  if ht : t ∈ Finset.Icc (-(τIC : ℤ)) (H : ℤ) then
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : TimeWindow τIC H ↦ α) ⟨t, ht⟩
  else 0

private lemma evalExtFullCLM_apply {α : Type*} [AddCommGroup α] [Module ℝ α]
    [TopologicalSpace α] (τIC H : ℕ) (t : ℤ) (f : TimeWindow τIC H → α) :
    evalExtFullCLM τIC H t f = extendWindow f t := by
  dsimp [evalExtFullCLM]; split_ifs with ht
  · simp [extendWindow_of_mem f ht]
  · simp [extendWindow_of_not_mem f ht]

private noncomputable def flowProjCLM (S : Type*) (m r τIC H : ℕ) :
    FullTrajPoint S m r τIC H →L[ℝ] FlowTrajPoint S τIC H :=
  ContinuousLinearMap.fst ℝ _ _

private noncomputable def fullPipeCLM {S : Type*} (m r τIC H : ℕ) (t : ℤ) (e : S × S) :
    FullTrajPoint S m r τIC H →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : S × S ↦ ℝ) e).comp
    ((evalExtFullCLM τIC H t).comp
      ((ContinuousLinearMap.fst ℝ _ _).comp (flowProjCLM S m r τIC H)))

private noncomputable def fullQOutCLM {S : Type*} (m r τIC H : ℕ) (t : ℤ) (i : S) :
    FullTrajPoint S m r τIC H →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : S ↦ ℝ) i).comp
    ((evalExtFullCLM τIC H t).comp
      (((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)).comp
        (flowProjCLM S m r τIC H)))

private noncomputable def fullVCLM {S : Type*} (m r τIC H : ℕ) (t : ℤ) (i : S) :
    FullTrajPoint S m r τIC H →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : S ↦ ℝ) i).comp
    ((evalExtFullCLM τIC H t).comp
      (((ContinuousLinearMap.snd ℝ _ _).comp
        ((ContinuousLinearMap.snd ℝ _ _).comp
          ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)))).comp
        (flowProjCLM S m r τIC H)))

private noncomputable def fullXiCLM {S : Type*} (m r τIC H : ℕ) (t : ℤ) (i : S) (c : Fin m) :
    FullTrajPoint S m r τIC H →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) c).comp
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : S ↦ Fin m → ℝ) i).comp
      ((evalExtFullCLM τIC H t).comp
        ((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _))))

private noncomputable def fullTCLM {S : Type*} (m r τIC H : ℕ) (t : ℤ) (i : S) (k : Fin r) :
    FullTrajPoint S m r τIC H →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin r ↦ ℝ) k).comp
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : S ↦ Fin r → ℝ) i).comp
      ((evalExtFullCLM τIC H t).comp
        ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _))))

private lemma fullPipeCLM_apply {S : Type*} (m r τIC H : ℕ) (t : ℤ) (e : S × S)
    (p : FullTrajPoint S m r τIC H) : fullPipeCLM m r τIC H t e p = extendWindow p.1.1 t e := by
  simp [fullPipeCLM, flowProjCLM, evalExtFullCLM_apply]

private lemma fullQOutCLM_apply {S : Type*} (m r τIC H : ℕ) (t : ℤ) (i : S)
    (p : FullTrajPoint S m r τIC H) : fullQOutCLM m r τIC H t i p = extendWindow p.1.2.1 t i := by
  simp [fullQOutCLM, flowProjCLM, evalExtFullCLM_apply]

private lemma fullVCLM_apply {S : Type*} (m r τIC H : ℕ) (t : ℤ) (i : S)
    (p : FullTrajPoint S m r τIC H) :
    fullVCLM m r τIC H t i p = extendWindow p.1.2.2.2.2 t i := by
  simp [fullVCLM, flowProjCLM, evalExtFullCLM_apply]

private lemma fullXiCLM_apply {S : Type*} (m r τIC H : ℕ) (t : ℤ) (i : S) (c : Fin m)
    (p : FullTrajPoint S m r τIC H) : fullXiCLM m r τIC H t i c p = extendWindow p.2.1 t i c := by
  simp [fullXiCLM, evalExtFullCLM_apply]

private lemma fullTCLM_apply {S : Type*} (m r τIC H : ℕ) (t : ℤ) (i : S) (k : Fin r)
    (p : FullTrajPoint S m r τIC H) : fullTCLM m r τIC H t i k p = extendWindow p.2.2 t i k := by
  simp [fullTCLM, evalExtFullCLM_apply]

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- Initial conditions over `windowIC τIC` for
actuated pipe flows `Q_{ij}(l)`, non-plant storage volumes `V_i(l)`, and plant concentrations
`\xi_i(l)`. -/
def HasTrajInitialConditions {m : ℕ} (net : SewerNetwork S) (τIC : ℕ)
    (qPipeIC : ℤ → S × S → ℝ) (vIC : ℤ → S → ℝ) (ξIC : ℤ → S → Fin m → ℝ)
    (qPipe : ℤ → S × S → ℝ) (V : ℤ → S → ℝ) (ξ : ℤ → S → Fin m → ℝ) : Prop :=
  (∀ l ∈ windowIC τIC, ∀ e ∈ net.actuators, qPipe l e = qPipeIC l e) ∧
  (∀ l ∈ windowIC τIC, ∀ i ∈ net.nonPlantTanks, V l i = vIC l i) ∧
  (∀ l ∈ windowIC τIC, ∀ i ∈ net.plants, ∀ c : Fin m, ξ l i c = ξIC l i c)

/-- Definitional unfolding of `HasTrajInitialConditions`. -/
theorem hasTrajInitialConditions_def {m : ℕ} (net : SewerNetwork S) (τIC : ℕ)
    (qPipeIC : ℤ → S × S → ℝ) (vIC : ℤ → S → ℝ) (ξIC : ℤ → S → Fin m → ℝ)
    (qPipe : ℤ → S × S → ℝ) (V : ℤ → S → ℝ) (ξ : ℤ → S → Fin m → ℝ) :
    HasTrajInitialConditions net τIC qPipeIC vIC ξIC qPipe V ξ ↔
      (∀ l ∈ windowIC τIC, ∀ e ∈ net.actuators, qPipe l e = qPipeIC l e) ∧
      (∀ l ∈ windowIC τIC, ∀ i ∈ net.nonPlantTanks, V l i = vIC l i) ∧
      (∀ l ∈ windowIC τIC, ∀ i ∈ net.plants, ∀ c : Fin m, ξ l i c = ξIC l i c) := Iff.rfl

@[simp, grind =] theorem hasTrajInitialConditions_iff {m : ℕ} {net : SewerNetwork S} {τIC : ℕ}
    {qPipeIC : ℤ → S × S → ℝ} {vIC : ℤ → S → ℝ} {ξIC : ℤ → S → Fin m → ℝ}
    {qPipe : ℤ → S × S → ℝ} {V : ℤ → S → ℝ} {ξ : ℤ → S → Fin m → ℝ} :
    HasTrajInitialConditions net τIC qPipeIC vIC ξIC qPipe V ξ ↔
      (∀ l ∈ windowIC τIC, ∀ e ∈ net.actuators, qPipe l e = qPipeIC l e) ∧
      (∀ l ∈ windowIC τIC, ∀ i ∈ net.nonPlantTanks, V l i = vIC l i) ∧
      (∀ l ∈ windowIC τIC, ∀ i ∈ net.plants, ∀ c : Fin m, ξ l i c = ξIC l i c) := Iff.rfl

/-- `HasTrajInitialConditions` defines a convex polyhedron in `FullTrajPoint S m r τIC H`. -/
theorem isConvexPolyhedron_trajInitialConditions {m r : ℕ} (net : SewerNetwork S) (τIC H : ℕ)
    (qPipeIC : ℤ → S × S → ℝ) (vIC : ℤ → S → ℝ) (ξIC : ℤ → S → Fin m → ℝ) :
    TauCeti.IsConvexPolyhedron {p : FullTrajPoint S m r τIC H |
      HasTrajInitialConditions net τIC qPipeIC vIC ξIC
        (extendWindow p.1.1) (extendWindow p.1.2.2.2.2) (extendWindow p.2.1)} := by
  have heq : {p : FullTrajPoint S m r τIC H | HasTrajInitialConditions net τIC qPipeIC vIC ξIC
        (extendWindow p.1.1) (extendWindow p.1.2.2.2.2) (extendWindow p.2.1)} =
      {p | ∀ l ∈ windowIC τIC, ∀ e ∈ net.actuators, fullPipeCLM m r τIC H l e p = qPipeIC l e} ∩
      {p | ∀ l ∈ windowIC τIC, ∀ i ∈ net.nonPlantTanks, fullVCLM m r τIC H l i p = vIC l i} ∩
      {p | ∀ l ∈ windowIC τIC, ∀ i ∈ net.plants, ∀ c ∈ (Finset.univ : Finset (Fin m)),
        fullXiCLM m r τIC H l i c p = ξIC l i c} := by
    ext p; simp only [Set.mem_ofPred_eq, hasTrajInitialConditions_iff, Set.mem_inter_iff,
      fullPipeCLM_apply, fullVCLM_apply, fullXiCLM_apply, Finset.mem_univ, forall_true_left]
    tauto
  rw [heq]
  exact ((isConvexPolyhedron_ball₂' _ _ _ fun _ _ _ _ ↦ isConvexPolyhedron_linear_eq' _ _).inter
    (isConvexPolyhedron_ball₂' _ _ _ fun _ _ _ _ ↦ isConvexPolyhedron_linear_eq' _ _)).inter
    (isConvexPolyhedron_ball₃' _ _ _ _ fun _ _ _ _ _ _ ↦ isConvexPolyhedron_linear_eq' _ _)

/-- `HasLinearizedPlantConcDynamics` defines a convex polyhedron in `FullTrajPoint S m r τIC H`. -/
theorem isConvexPolyhedron_linearizedPlantConcDynamics {m r : ℕ} (net : SewerNetwork S)
    (τIC H : ℕ) (δ : ℝ) (K : ℕ) (α : Fin (K + 1) → ℝ)
    (κ : (i : S) → Matrix (Fin m) (Fin r) ℝ)
    (ξHatIn ξHat : ℤ → S → Fin m → ℝ) :
    TauCeti.IsConvexPolyhedron {p : FullTrajPoint S m r τIC H |
      HasLinearizedPlantConcDynamics net (windowHorizon H) δ K α κ ξHatIn ξHat
        (extendWindow p.1.2.1) (extendWindow p.2.1) (extendWindow p.2.2)} := by
  let L (i : S) (c : Fin m) (n : ℤ) : FullTrajPoint S m r τIC H →L[ℝ] ℝ :=
    fullXiCLM m r τIC H n i c - fullXiCLM m r τIC H (n - 1) i c -
      δ • ∑ k : Fin (K + 1), α k •
        ((∑ j : Fin r, κ i c j • fullTCLM m r τIC H (n - (k : ℤ)) i j) +
          ((ξHatIn (n - (k : ℤ)) i c - ξHat (n - (k : ℤ)) i c) / net.plantVol i) •
            fullQOutCLM m r τIC H (n - (k : ℤ)) i)
  have heq : {p : FullTrajPoint S m r τIC H |
        HasLinearizedPlantConcDynamics net (windowHorizon H) δ K α κ ξHatIn ξHat
          (extendWindow p.1.2.1) (extendWindow p.2.1) (extendWindow p.2.2)} =
      {p | ∀ i ∈ net.plants, ∀ c ∈ (Finset.univ : Finset (Fin m)), ∀ n ∈ windowHorizon H,
        L i c n p = 0} := by
    ext p
    simp only [Set.mem_ofPred_eq, hasLinearizedPlantConcDynamics_iff, Finset.mem_univ,
      forall_true_left]
    refine forall₂_congr fun i _ ↦ forall_congr' fun c ↦ forall₂_congr fun n _ ↦ ?_
    have hL : L i c n p = extendWindow p.2.1 n i c - extendWindow p.2.1 (n - 1) i c -
        δ * ∑ k : Fin (K + 1), α k *
          linearizedPlantConcRHS net κ ξHatIn ξHat
            (extendWindow p.1.2.1) (extendWindow p.2.2) (n - (k : ℤ)) i c := by
      simp only [L, linearizedPlantConcRHS_apply, Matrix.mulVec, dotProduct, FunLike.coe_sub,
        FunLike.coe_smul, FunLike.coe_sum, FunLike.coe_add, Pi.sub_apply, Pi.smul_apply,
        Pi.add_apply, Finset.sum_apply, fullXiCLM_apply, fullTCLM_apply, fullQOutCLM_apply,
        smul_eq_mul]
      congr 1; congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_; congr 1; ring
    rw [hL, sub_eq_zero]
  rw [heq]
  exact isConvexPolyhedron_ball₃' _ _ _ _ fun _ _ _ _ _ _ ↦ isConvexPolyhedron_linear_eq' _ 0

/-- Plant concentration nonnegativity and growth-kinetics hypograph relaxation (`\label{P0}`,
`\label{P1}` at lines 399–401) across `N × net.plants`. -/
def HasPlantKineticsRelaxation {m r : ℕ} (net : SewerNetwork S) (N : Finset ℤ)
    (φ : (i : S) → (Fin m → ℝ) → Fin r → ℝ)
    (ξ : ℤ → S → Fin m → ℝ) (T : ℤ → S → Fin r → ℝ) : Prop :=
  ∀ l ∈ N, ∀ i ∈ net.plants,
    (∀ c : Fin m, 0 ≤ ξ l i c) ∧
    (∀ k : Fin r, 0 ≤ T l i k) ∧
    (∀ k : Fin r, T l i k ≤ φ i (ξ l i) k)

/-- Definitional unfolding of `HasPlantKineticsRelaxation`. -/
theorem hasPlantKineticsRelaxation_def {m r : ℕ} (net : SewerNetwork S) (N : Finset ℤ)
    (φ : (i : S) → (Fin m → ℝ) → Fin r → ℝ)
    (ξ : ℤ → S → Fin m → ℝ) (T : ℤ → S → Fin r → ℝ) :
    HasPlantKineticsRelaxation net N φ ξ T ↔
      ∀ l ∈ N, ∀ i ∈ net.plants,
        (∀ c : Fin m, 0 ≤ ξ l i c) ∧
        (∀ k : Fin r, 0 ≤ T l i k) ∧
        (∀ k : Fin r, T l i k ≤ φ i (ξ l i) k) := Iff.rfl

@[simp, grind =] theorem hasPlantKineticsRelaxation_iff {m r : ℕ} {net : SewerNetwork S}
    {N : Finset ℤ} {φ : (i : S) → (Fin m → ℝ) → Fin r → ℝ}
    {ξ : ℤ → S → Fin m → ℝ} {T : ℤ → S → Fin r → ℝ} :
    HasPlantKineticsRelaxation net N φ ξ T ↔
      ∀ l ∈ N, ∀ i ∈ net.plants,
        (∀ c : Fin m, 0 ≤ ξ l i c) ∧
        (∀ k : Fin r, 0 ≤ T l i k) ∧
        (∀ k : Fin r, T l i k ≤ φ i (ξ l i) k) := Iff.rfl

private noncomputable def plantStateLM {m r : ℕ} (τIC H : ℕ) (l : ℤ) (i : S) :
    FullTrajPoint S m r τIC H →ₗ[ℝ] (Fin m → ℝ) × (Fin r → ℝ) :=
  LinearMap.prod
    (LinearMap.pi fun c ↦ (fullXiCLM m r τIC H l i c).toLinearMap)
    (LinearMap.pi fun k ↦ (fullTCLM m r τIC H l i k).toLinearMap)

omit [Fintype S] [DecidableEq S] in
private lemma plantStateLM_apply {m r : ℕ} (τIC H : ℕ) (l : ℤ) (i : S)
    (p : FullTrajPoint S m r τIC H) :
    plantStateLM τIC H l i p = (extendWindow p.2.1 l i, extendWindow p.2.2 l i) := by
  ext c <;> simp [plantStateLM, fullXiCLM_apply, fullTCLM_apply]

/-- Convexity of the `HasPlantKineticsRelaxation` feasible set in `FullTrajPoint S m r τIC H` when
every plant reaction rate `ξ ↦ φ i ξ k` is concave on `nonnegOrthantSet m`. -/
theorem convex_plantKineticsRelaxation {m r : ℕ} (net : SewerNetwork S) (τIC H : ℕ)
    {φ : (i : S) → (Fin m → ℝ) → Fin r → ℝ}
    (hφ : ∀ i ∈ net.plants, ∀ k : Fin r, ConcaveOn ℝ (nonnegOrthantSet m) (fun x ↦ φ i x k)) :
    Convex ℝ {p : FullTrajPoint S m r τIC H |
      HasPlantKineticsRelaxation net (windowHorizon H) φ
        (extendWindow p.2.1) (extendWindow p.2.2)} := by
  have heq : {p : FullTrajPoint S m r τIC H |
        HasPlantKineticsRelaxation net (windowHorizon H) φ
          (extendWindow p.2.1) (extendWindow p.2.2)} =
      ⋂ (l : ↥(windowHorizon H)) (i : ↥net.plants),
        (plantStateLM τIC H l.1 i.1) ⁻¹' relaxedKineticsSet (φ i.1) := by
    ext p
    simp only [Set.mem_ofPred_eq, hasPlantKineticsRelaxation_iff, Set.mem_iInter,
      Set.mem_preimage, plantStateLM_apply, mem_relaxedKineticsSet_iff, Subtype.forall]
  rw [heq]
  refine convex_iInter fun l ↦ convex_iInter fun i ↦ ?_
  exact (convex_relaxedKineticsSet (hφ i.1 i.2)).linear_preimage (plantStateLM τIC H l.1 i.1)

/-- Closedness of the `HasPlantKineticsRelaxation` feasible set in `FullTrajPoint S m r τIC H` when
every plant reaction rate `φ i` is continuous on `nonnegOrthantSet m`. -/
theorem isClosed_plantKineticsRelaxation {m r : ℕ} (net : SewerNetwork S) (τIC H : ℕ)
    {φ : (i : S) → (Fin m → ℝ) → Fin r → ℝ}
    (hφ : ∀ i ∈ net.plants, ContinuousOn (φ i) (nonnegOrthantSet m)) :
    IsClosed {p : FullTrajPoint S m r τIC H |
      HasPlantKineticsRelaxation net (windowHorizon H) φ
        (extendWindow p.2.1) (extendWindow p.2.2)} := by
  have heq : {p : FullTrajPoint S m r τIC H |
        HasPlantKineticsRelaxation net (windowHorizon H) φ
          (extendWindow p.2.1) (extendWindow p.2.2)} =
      ⋂ (l : ↥(windowHorizon H)) (i : ↥net.plants),
        (fun p : FullTrajPoint S m r τIC H ↦
          (extendWindow p.2.1 l.1 i.1, extendWindow p.2.2 l.1 i.1)) ⁻¹'
            relaxedKineticsSet (φ i.1) := by
    ext p
    simp only [Set.mem_ofPred_eq, hasPlantKineticsRelaxation_iff, Set.mem_iInter,
      Set.mem_preimage, mem_relaxedKineticsSet_iff, Subtype.forall]
  rw [heq]
  refine isClosed_iInter fun l ↦ isClosed_iInter fun i ↦ ?_
  refine (isClosed_relaxedKineticsSet (hφ i.1 i.2)).preimage ?_
  have hcont_xi : Continuous (fun p : FullTrajPoint S m r τIC H ↦ extendWindow p.2.1 l.1 i.1) := by
    refine continuous_pi fun c ↦ ?_
    have hc : Continuous (fun p : FullTrajPoint S m r τIC H ↦ fullXiCLM m r τIC H l.1 i.1 c p) :=
      (fullXiCLM m r τIC H l.1 i.1 c).continuous
    simpa only [fullXiCLM_apply] using hc
  have hcont_T : Continuous (fun p : FullTrajPoint S m r τIC H ↦ extendWindow p.2.2 l.1 i.1) := by
    refine continuous_pi fun k ↦ ?_
    have hc : Continuous (fun p : FullTrajPoint S m r τIC H ↦ fullTCLM m r τIC H l.1 i.1 k p) :=
      (fullTCLM m r τIC H l.1 i.1 k).continuous
    simpa only [fullTCLM_apply] using hc
  exact hcont_xi.prodMk hcont_T

end TrajectorySpace

/-! ### 3. Trajectory Optimization Problem `Traj(·)` and Exact SOCP Reformulation -/

section TrajectorySOCP

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- Complete feasible set of the convex trajectory optimization problem `Traj(·)`
(`\label{trajectory}`, `\label{P0}`–`\label{P7}`) in `FullTrajPoint S m r τIC H`. -/
def trajFeasibleSet {m r : ℕ} (net : SewerNetwork S) (cfg : ActuationConfig S)
    (τIC H : ℕ) (δ : ℝ) (K : ℕ) (α : Fin (K + 1) → ℝ)
    (κ : (i : S) → Matrix (Fin m) (Fin r) ℝ)
    (φ : (i : S) → (Fin m → ℝ) → Fin r → ℝ)
    (qIn : ℤ → S → ℝ) (ξHatIn ξHat : ℤ → S → Fin m → ℝ)
    (qPipeIC : ℤ → S × S → ℝ) (vIC : ℤ → S → ℝ) (ξIC : ℤ → S → Fin m → ℝ) :
    Set (FullTrajPoint S m r τIC H) :=
  {p | p.1 ∈ feasibleFlowWindowSet net cfg τIC H δ K α qIn ∧
    HasPlantKineticsRelaxation net (windowHorizon H) φ
      (extendWindow p.2.1) (extendWindow p.2.2) ∧
    HasLinearizedPlantConcDynamics net (windowHorizon H) δ K α κ ξHatIn ξHat
      (extendWindow p.1.2.1) (extendWindow p.2.1) (extendWindow p.2.2) ∧
    HasTrajInitialConditions net τIC qPipeIC vIC ξIC
      (extendWindow p.1.1) (extendWindow p.1.2.2.2.2) (extendWindow p.2.1)}

/-- Definitional unfolding of `trajFeasibleSet`. -/
theorem trajFeasibleSet_def {m r : ℕ} (net : SewerNetwork S) (cfg : ActuationConfig S)
    (τIC H : ℕ) (δ : ℝ) (K : ℕ) (α : Fin (K + 1) → ℝ)
    (κ : (i : S) → Matrix (Fin m) (Fin r) ℝ)
    (φ : (i : S) → (Fin m → ℝ) → Fin r → ℝ)
    (qIn : ℤ → S → ℝ) (ξHatIn ξHat : ℤ → S → Fin m → ℝ)
    (qPipeIC : ℤ → S × S → ℝ) (vIC : ℤ → S → ℝ) (ξIC : ℤ → S → Fin m → ℝ) :
    trajFeasibleSet net cfg τIC H δ K α κ φ qIn ξHatIn ξHat qPipeIC vIC ξIC =
      {p | p.1 ∈ feasibleFlowWindowSet net cfg τIC H δ K α qIn ∧
        HasPlantKineticsRelaxation net (windowHorizon H) φ
          (extendWindow p.2.1) (extendWindow p.2.2) ∧
        HasLinearizedPlantConcDynamics net (windowHorizon H) δ K α κ ξHatIn ξHat
          (extendWindow p.1.2.1) (extendWindow p.2.1) (extendWindow p.2.2) ∧
        HasTrajInitialConditions net τIC qPipeIC vIC ξIC
          (extendWindow p.1.1) (extendWindow p.1.2.2.2.2) (extendWindow p.2.1)} := rfl

@[simp, grind =] theorem mem_trajFeasibleSet_iff {m r : ℕ} {net : SewerNetwork S}
    {cfg : ActuationConfig S} {τIC H : ℕ} {δ : ℝ} {K : ℕ} {α : Fin (K + 1) → ℝ}
    {κ : (i : S) → Matrix (Fin m) (Fin r) ℝ}
    {φ : (i : S) → (Fin m → ℝ) → Fin r → ℝ}
    {qIn : ℤ → S → ℝ} {ξHatIn ξHat : ℤ → S → Fin m → ℝ}
    {qPipeIC : ℤ → S × S → ℝ} {vIC : ℤ → S → ℝ} {ξIC : ℤ → S → Fin m → ℝ}
    {p : FullTrajPoint S m r τIC H} :
    p ∈ trajFeasibleSet net cfg τIC H δ K α κ φ qIn ξHatIn ξHat qPipeIC vIC ξIC ↔
      p.1 ∈ feasibleFlowWindowSet net cfg τIC H δ K α qIn ∧
        HasPlantKineticsRelaxation net (windowHorizon H) φ
          (extendWindow p.2.1) (extendWindow p.2.2) ∧
        HasLinearizedPlantConcDynamics net (windowHorizon H) δ K α κ ξHatIn ξHat
          (extendWindow p.1.2.1) (extendWindow p.2.1) (extendWindow p.2.2) ∧
        HasTrajInitialConditions net τIC qPipeIC vIC ξIC
          (extendWindow p.1.1) (extendWindow p.1.2.2.2.2) (extendWindow p.2.1) := Iff.rfl

/-- **Convexity of `trajFeasibleSet`**: whenever each plant growth-kinetics coordinate
`ξ ↦ φ i ξ k` is concave on `nonnegOrthantSet m`, the full feasible set of `Traj(·)` is convex
over `ℝ`. -/
theorem convex_trajFeasibleSet {m r : ℕ} (net : SewerNetwork S) (cfg : ActuationConfig S)
    (τIC H : ℕ) (δ : ℝ) (K : ℕ) (α : Fin (K + 1) → ℝ)
    (κ : (i : S) → Matrix (Fin m) (Fin r) ℝ)
    {φ : (i : S) → (Fin m → ℝ) → Fin r → ℝ}
    (hφ : ∀ i ∈ net.plants, ∀ k : Fin r, ConcaveOn ℝ (nonnegOrthantSet m) (fun x ↦ φ i x k))
    (qIn : ℤ → S → ℝ) (ξHatIn ξHat : ℤ → S → Fin m → ℝ)
    (qPipeIC : ℤ → S × S → ℝ) (vIC : ℤ → S → ℝ) (ξIC : ℤ → S → Fin m → ℝ) :
    Convex ℝ (trajFeasibleSet net cfg τIC H δ K α κ φ qIn ξHatIn ξHat qPipeIC vIC ξIC) := by
  have heq : trajFeasibleSet net cfg τIC H δ K α κ φ qIn ξHatIn ξHat qPipeIC vIC ξIC =
      (((flowProjCLM S m r τIC H) ⁻¹' feasibleFlowWindowSet net cfg τIC H δ K α qIn) ∩
        {p | HasPlantKineticsRelaxation net (windowHorizon H) φ
          (extendWindow p.2.1) (extendWindow p.2.2)}) ∩
      {p | HasLinearizedPlantConcDynamics net (windowHorizon H) δ K α κ ξHatIn ξHat
        (extendWindow p.1.2.1) (extendWindow p.2.1) (extendWindow p.2.2)} ∩
      {p | HasTrajInitialConditions net τIC qPipeIC vIC ξIC
        (extendWindow p.1.1) (extendWindow p.1.2.2.2.2) (extendWindow p.2.1)} := by
    ext p; simp only [mem_trajFeasibleSet_iff, Set.mem_inter_iff, Set.mem_preimage, flowProjCLM,
      ContinuousLinearMap.coe_fst', Set.mem_ofPred_eq]; tauto
  rw [heq]
  exact ((((convex_feasibleFlowWindow net cfg τIC H δ K α qIn).linear_preimage
    (flowProjCLM S m r τIC H).toLinearMap).inter
      (convex_plantKineticsRelaxation net τIC H hφ)).inter
    ((isConvexPolyhedron_linearizedPlantConcDynamics net τIC H δ K α κ ξHatIn ξHat).convex)).inter
    ((isConvexPolyhedron_trajInitialConditions net τIC H qPipeIC vIC ξIC).convex)

/-- **Closedness of `trajFeasibleSet`**: whenever each plant growth-kinetics map `φ i` is
continuous on `nonnegOrthantSet m`, the full feasible set of `Traj(·)` is closed. -/
theorem isClosed_trajFeasibleSet {m r : ℕ} (net : SewerNetwork S) (cfg : ActuationConfig S)
    (τIC H : ℕ) (δ : ℝ) (K : ℕ) (α : Fin (K + 1) → ℝ)
    (κ : (i : S) → Matrix (Fin m) (Fin r) ℝ)
    {φ : (i : S) → (Fin m → ℝ) → Fin r → ℝ}
    (hφ : ∀ i ∈ net.plants, ContinuousOn (φ i) (nonnegOrthantSet m))
    (qIn : ℤ → S → ℝ) (ξHatIn ξHat : ℤ → S → Fin m → ℝ)
    (qPipeIC : ℤ → S × S → ℝ) (vIC : ℤ → S → ℝ) (ξIC : ℤ → S → Fin m → ℝ) :
    IsClosed (trajFeasibleSet net cfg τIC H δ K α κ φ qIn ξHatIn ξHat qPipeIC vIC ξIC) := by
  have heq : trajFeasibleSet net cfg τIC H δ K α κ φ qIn ξHatIn ξHat qPipeIC vIC ξIC =
      (((flowProjCLM S m r τIC H) ⁻¹' feasibleFlowWindowSet net cfg τIC H δ K α qIn) ∩
        {p | HasPlantKineticsRelaxation net (windowHorizon H) φ
          (extendWindow p.2.1) (extendWindow p.2.2)}) ∩
      {p | HasLinearizedPlantConcDynamics net (windowHorizon H) δ K α κ ξHatIn ξHat
        (extendWindow p.1.2.1) (extendWindow p.2.1) (extendWindow p.2.2)} ∩
      {p | HasTrajInitialConditions net τIC qPipeIC vIC ξIC
        (extendWindow p.1.1) (extendWindow p.1.2.2.2.2) (extendWindow p.2.1)} := by
    ext p; simp only [mem_trajFeasibleSet_iff, Set.mem_inter_iff, Set.mem_preimage, flowProjCLM,
      ContinuousLinearMap.coe_fst', Set.mem_ofPred_eq]; tauto
  rw [heq]
  exact ((((isClosed_feasibleFlowWindow net cfg τIC H δ K α qIn).preimage
    (flowProjCLM S m r τIC H).continuous).inter
      (isClosed_plantKineticsRelaxation net τIC H hφ)).inter
    ((isConvexPolyhedron_linearizedPlantConcDynamics net τIC H δ K α κ ξHatIn ξHat).isClosed)).inter
    ((isConvexPolyhedron_trajInitialConditions net τIC H qPipeIC vIC ξIC).isClosed)

/-- **Exact Lorentz cone reformulation of `trajFeasibleSet` for Contois kinetics**: when each
plant reaction `k` is Contois (`contoisRate (μ i k) (kC i k) (x (sIdx k)) (x (xIdx k))`) with
`0 < μ i k` and `0 < kC i k`, membership in `trajFeasibleSet` holds iff all linear polyhedral
constraints hold together with `contoisSocVec ... ∈ ProperCone.secondOrderCone`. -/
theorem trajFeasibleSet_contois_iff_soc {m r : ℕ} (net : SewerNetwork S) (cfg : ActuationConfig S)
    (τIC H : ℕ) (δ : ℝ) (K : ℕ) (α : Fin (K + 1) → ℝ)
    (κ : (i : S) → Matrix (Fin m) (Fin r) ℝ)
    {μ kC : S → Fin r → ℝ} (hμ : ∀ i ∈ net.plants, ∀ k, 0 < μ i k)
    (hkC : ∀ i ∈ net.plants, ∀ k, 0 < kC i k)
    (sIdx xIdx : Fin r → Fin m)
    (qIn : ℤ → S → ℝ) (ξHatIn ξHat : ℤ → S → Fin m → ℝ)
    (qPipeIC : ℤ → S × S → ℝ) (vIC : ℤ → S → ℝ) (ξIC : ℤ → S → Fin m → ℝ)
    (p : FullTrajPoint S m r τIC H) :
    p ∈ trajFeasibleSet net cfg τIC H δ K α κ
        (fun i x k ↦ contoisRate (μ i k) (kC i k) (x (sIdx k)) (x (xIdx k)))
        qIn ξHatIn ξHat qPipeIC vIC ξIC ↔
      p.1 ∈ feasibleFlowWindowSet net cfg τIC H δ K α qIn ∧
      (∀ l ∈ windowHorizon H, ∀ i ∈ net.plants,
        (∀ c : Fin m, 0 ≤ extendWindow p.2.1 l i c) ∧
        (∀ k : Fin r, 0 ≤ extendWindow p.2.2 l i k) ∧
        (∀ k : Fin r,
          contoisSocVec (μ i k) (kC i k) (extendWindow p.2.1 l i (sIdx k))
            (extendWindow p.2.1 l i (xIdx k)) (extendWindow p.2.2 l i k) ∈
              ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin 3)))) ∧
      HasLinearizedPlantConcDynamics net (windowHorizon H) δ K α κ ξHatIn ξHat
        (extendWindow p.1.2.1) (extendWindow p.2.1) (extendWindow p.2.2) ∧
      HasTrajInitialConditions net τIC qPipeIC vIC ξIC
        (extendWindow p.1.1) (extendWindow p.1.2.2.2.2) (extendWindow p.2.1) := by
  simp only [mem_trajFeasibleSet_iff, hasPlantKineticsRelaxation_iff]
  refine and_congr_right fun _ ↦ and_congr_left fun _ ↦ ?_
  refine forall₂_congr fun l _ ↦ forall₂_congr fun i hi ↦ ?_
  refine and_congr_right fun hξ ↦ and_congr_right fun _ ↦ ?_
  refine forall_congr' fun k ↦ ?_
  exact contois_le_iff_mem_secondOrderCone (hμ i hi k) (hkC i hi k)
    (hξ (sIdx k)) (hξ (xIdx k)) (extendWindow p.2.2 l i k)

/-- **Exact Lorentz cone reformulation of `trajFeasibleSet` for constant-biomass Monod kinetics**:
when each plant reaction `k` is Monod with exogenous biomass `xBar l i k ≥ 0` and `0 < μ i k`,
`0 < kM i k`, membership in `trajFeasibleSet` holds iff all linear polyhedral constraints hold
together with `monodSocVec ... ∈ ProperCone.secondOrderCone`. -/
theorem trajFeasibleSet_monod_iff_soc {m r : ℕ} (net : SewerNetwork S) (cfg : ActuationConfig S)
    (τIC H : ℕ) (δ : ℝ) (K : ℕ) (α : Fin (K + 1) → ℝ)
    (κ : (i : S) → Matrix (Fin m) (Fin r) ℝ)
    {μ kM : S → Fin r → ℝ} (hμ : ∀ i ∈ net.plants, ∀ k, 0 < μ i k)
    (hkM : ∀ i ∈ net.plants, ∀ k, 0 < kM i k)
    {xBar : ℤ → S → Fin r → ℝ}
    (hxBar : ∀ l ∈ windowHorizon H, ∀ i ∈ net.plants, ∀ k, 0 ≤ xBar l i k)
    (sIdx : Fin r → Fin m)
    (qIn : ℤ → S → ℝ) (ξHatIn ξHat : ℤ → S → Fin m → ℝ)
    (qPipeIC : ℤ → S × S → ℝ) (vIC : ℤ → S → ℝ) (ξIC : ℤ → S → Fin m → ℝ)
    (p : FullTrajPoint S m r τIC H) :
    p ∈ trajFeasibleSet net cfg τIC H δ K α κ
        (fun i x k ↦ monodRate (μ i k) (kM i k) (xBar 0 i k) (x (sIdx k)))
        qIn ξHatIn ξHat qPipeIC vIC ξIC ↔
      p.1 ∈ feasibleFlowWindowSet net cfg τIC H δ K α qIn ∧
      (∀ l ∈ windowHorizon H, ∀ i ∈ net.plants,
        (∀ c : Fin m, 0 ≤ extendWindow p.2.1 l i c) ∧
        (∀ k : Fin r, 0 ≤ extendWindow p.2.2 l i k) ∧
        (∀ k : Fin r,
          monodSocVec (μ i k) (kM i k) (xBar 0 i k) (extendWindow p.2.1 l i (sIdx k))
            (extendWindow p.2.2 l i k) ∈
              ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin 3)))) ∧
      HasLinearizedPlantConcDynamics net (windowHorizon H) δ K α κ ξHatIn ξHat
        (extendWindow p.1.2.1) (extendWindow p.2.1) (extendWindow p.2.2) ∧
      HasTrajInitialConditions net τIC qPipeIC vIC ξIC
        (extendWindow p.1.1) (extendWindow p.1.2.2.2.2) (extendWindow p.2.1) := by
  simp only [mem_trajFeasibleSet_iff, hasPlantKineticsRelaxation_iff]
  refine and_congr_right fun _ ↦ and_congr_left fun _ ↦ ?_
  refine forall₂_congr fun l _ ↦ forall₂_congr fun i hi ↦ ?_
  refine and_congr_right fun hξ ↦ and_congr_right fun _ ↦ ?_
  refine forall_congr' fun k ↦ ?_
  by_cases h0 : (0 : ℤ) ∈ windowHorizon H
  · exact monod_le_iff_mem_secondOrderCone (hμ i hi k) (hkM i hi k)
      (hxBar 0 h0 i hi k) (hξ (sIdx k)) (extendWindow p.2.2 l i k)
  · simp [mem_windowHorizon_iff] at h0

/-- **Full Second-Order Cone Program (SOCP) epigraph reformulation**: for `0 ≤ wRVVec c`, a
trajectory `p` satisfies the `Traj(·)` constraints together with the objective bound
`mpcTotalObjective ... ≤ η` if and only if `p` satisfies the `Traj(·)` constraints and there
exist regulation-violation slack variables `z` and quadratic epigraph variables
`(tSlope, tCurv, tBalUtil, tBalOut)` satisfying a single linear objective inequality and four
Lorentz second-order cone (`ProperCone.secondOrderCone`) memberships. -/
theorem trajEpigraph_iff_socp {m r : ℕ} (net : SewerNetwork S) (cfg : ActuationConfig S)
    (τIC H : ℕ) (δ : ℝ) (K : ℕ) (α : Fin (K + 1) → ℝ)
    (κ : (i : S) → Matrix (Fin m) (Fin r) ℝ)
    (φ : (i : S) → (Fin m → ℝ) → Fin r → ℝ)
    (w : ObjectiveWeights r) (wPRVec : Fin m → ℝ) {wRVVec : Fin m → ℝ}
    (hwRV : ∀ c, 0 ≤ wRVVec c) (ξMax : S → Fin m → ℝ)
    (qIn : ℤ → S → ℝ) (ξHatIn ξHat : ℤ → S → Fin m → ℝ)
    (qPipeIC : ℤ → S × S → ℝ) (vIC : ℤ → S → ℝ) (ξIC : ℤ → S → Fin m → ℝ)
    (p : FullTrajPoint S m r τIC H) (η : ℝ) :
    (p ∈ trajFeasibleSet net cfg τIC H δ K α κ φ qIn ξHatIn ξHat qPipeIC vIC ξIC ∧
      mpcTotalObjective net (windowHorizon H) δ (H : ℤ) w wPRVec wRVVec ξMax ξHat
        (extendWindow p.1.2.2.1, extendWindow p.1.2.2.2.1, extendWindow p.1.2.1,
         extendWindow p.1.1, extendWindow p.1.2.2.2.2, extendWindow p.2.1,
         extendWindow p.2.2) ≤ η) ↔
      (p ∈ trajFeasibleSet net cfg τIC H δ K α κ φ qIn ξHatIn ξHat qPipeIC vIC ξIC ∧
        ∃ (z : ℤ → S → Fin m → ℝ) (tSlope tCurv tBalUtil tBalOut : ℝ),
          (∀ n ∈ windowHorizon H, ∀ i ∈ net.plants, ∀ c : Fin m,
            0 ≤ z n i c ∧ extendWindow p.2.1 n i c - ξMax i c ≤ z n i c) ∧
          ProperCone.rotatedSecondOrderEquiv
              (EuclideanSpace ℝ (↥(windowHorizon H) × ↥net.actuators))
              (WithLp.toLp 2 (WithLp.toLp 2 ((1 / 2 : ℝ), tSlope),
                WithLp.toLp 2 (actuationSlopeVec net (windowHorizon H) (extendWindow p.1.1)))) ∈
            ProperCone.secondOrderCone
              (WithLp 2 (ℝ × EuclideanSpace ℝ (↥(windowHorizon H) × ↥net.actuators))) ∧
          ProperCone.rotatedSecondOrderEquiv
              (EuclideanSpace ℝ (↥(windowHorizon H) × ↥net.actuators))
              (WithLp.toLp 2 (WithLp.toLp 2 ((1 / 2 : ℝ), tCurv),
                WithLp.toLp 2 (actuationCurvatureVec net (windowHorizon H) (extendWindow p.1.1)))) ∈
            ProperCone.secondOrderCone
              (WithLp 2 (ℝ × EuclideanSpace ℝ (↥(windowHorizon H) × ↥net.actuators))) ∧
          ProperCone.rotatedSecondOrderEquiv
              (EuclideanSpace ℝ (↥(windowHorizon H) × ↥net.plants))
              (WithLp.toLp 2 (WithLp.toLp 2 ((1 / 2 : ℝ), tBalUtil),
                WithLp.toLp 2
                  (balancedUtilizationVec net (windowHorizon H) (extendWindow p.1.2.1)))) ∈
            ProperCone.secondOrderCone
              (WithLp 2 (ℝ × EuclideanSpace ℝ (↥(windowHorizon H) × ↥net.plants))) ∧
          ProperCone.rotatedSecondOrderEquiv
              (EuclideanSpace ℝ (↥(windowHorizon H) × ↥net.plants))
              (WithLp.toLp 2 (WithLp.toLp 2 ((1 / 2 : ℝ), tBalOut),
                WithLp.toLp 2
                  (balancedOutflowVec net (windowHorizon H) (extendWindow p.1.2.1)))) ∈
            ProperCone.secondOrderCone
              (WithLp 2 (ℝ × EuclideanSpace ℝ (↥(windowHorizon H) × ↥net.plants))) ∧
          w.wFlood * floodingMetric net (windowHorizon H) δ (extendWindow p.1.2.2.1) +
            w.wCSO * csoMetric net (windowHorizon H) (extendWindow p.1.2.2.2.1) +
            w.wSlope * tSlope + w.wCurv * tCurv +
            w.wFinalVol * finalVolumeMetric net (H : ℤ) (extendWindow p.1.2.2.2.2) +
            w.wTotalVol * totalVolumeMetric net (windowHorizon H) (extendWindow p.1.2.2.2.2) +
            w.wBalUtil * tBalUtil + w.wBalOut * tBalOut +
            w.wPR * linearPollutantReleaseMetric net (windowHorizon H) wPRVec
              (extendWindow p.1.2.1) ξHat +
            w.wRV * (∑ c : Fin m, wRVVec c * ∑ n ∈ windowHorizon H, ∑ i ∈ net.plants, z n i c) -
            microbialGrowthMetric net (windowHorizon H) w.wMG (extendWindow p.2.2) ≤ η) := by
  refine and_congr_right fun _ ↦ ?_
  constructor
  · intro hobj
    obtain ⟨z, hz, hzsum⟩ :=
      (regulationViolationMetric_le_iff_exists net (windowHorizon H) hwRV ξMax
        (extendWindow p.2.1)
        (regulationViolationMetric net (windowHorizon H) wRVVec ξMax (extendWindow p.2.1))).mp
        le_rfl
    refine ⟨z, actuationSlopeMetric net (windowHorizon H) (extendWindow p.1.1),
      actuationCurvatureMetric net (windowHorizon H) (extendWindow p.1.1),
      balancedUtilizationMetric net (windowHorizon H) (extendWindow p.1.2.1),
      balancedOutflowMetric net (windowHorizon H) (extendWindow p.1.2.1), hz,
      (actuationSlopeMetric_le_iff_mem_secondOrderCone net (windowHorizon H)
        (extendWindow p.1.1) _).mp le_rfl,
      (actuationCurvatureMetric_le_iff_mem_secondOrderCone net (windowHorizon H)
        (extendWindow p.1.1) _).mp le_rfl,
      (balancedUtilizationMetric_le_iff_mem_secondOrderCone net (windowHorizon H)
        (extendWindow p.1.2.1) _).mp le_rfl,
      (balancedOutflowMetric_le_iff_mem_secondOrderCone net (windowHorizon H)
        (extendWindow p.1.2.1) _).mp le_rfl, ?_⟩
    rw [mpcTotalObjective_apply, flowTotalObjective_apply] at hobj
    have hrv : w.wRV * (∑ c : Fin m, wRVVec c * ∑ n ∈ windowHorizon H, ∑ i ∈ net.plants, z n i c) ≤
        w.wRV * regulationViolationMetric net (windowHorizon H) wRVVec ξMax (extendWindow p.2.1) :=
      mul_le_mul_of_nonneg_left hzsum w.wRV_nonneg
    linarith
  · rintro ⟨z, tSlope, tCurv, tBalUtil, tBalOut, hz, hSl, hCu, hBU, hBO, hlin⟩
    rw [mpcTotalObjective_apply, flowTotalObjective_apply]
    have hSl' := (actuationSlopeMetric_le_iff_mem_secondOrderCone net (windowHorizon H)
      (extendWindow p.1.1) tSlope).mpr hSl
    have hCu' := (actuationCurvatureMetric_le_iff_mem_secondOrderCone net (windowHorizon H)
      (extendWindow p.1.1) tCurv).mpr hCu
    have hBU' := (balancedUtilizationMetric_le_iff_mem_secondOrderCone net (windowHorizon H)
      (extendWindow p.1.2.1) tBalUtil).mpr hBU
    have hBO' := (balancedOutflowMetric_le_iff_mem_secondOrderCone net (windowHorizon H)
      (extendWindow p.1.2.1) tBalOut).mpr hBO
    have hRV' := (regulationViolationMetric_le_iff_exists net (windowHorizon H) hwRV ξMax
      (extendWindow p.2.1)
      (∑ c : Fin m, wRVVec c * ∑ n ∈ windowHorizon H, ∑ i ∈ net.plants, z n i c)).mpr
      ⟨z, hz, le_rfl⟩
    nlinarith [w.wSlope_nonneg, w.wCurv_nonneg, w.wBalUtil_nonneg, w.wBalOut_nonneg, w.wRV_nonneg]

end TrajectorySOCP

/-! ### 4. Receding-Horizon MPC Step and Conventional Flow-Rate Controller -/

section MPCAndConventionalController

/-- Receding-horizon state-observation to initial-condition map (`Section 3`, lines 270–276 and
415): given historical observations `(qPipeObs, vObs, ξObs)` at current period `n`, shifts time
by `n + l` for `l ∈ {-τIC, ..., -1}` so that `(-m : ℤ)` maps to `obs (n - m)`. -/
def mpcInitialConditionsOfObs {S : Type*} {m : ℕ}
    (qPipeObs : ℤ → S × S → ℝ) (vObs : ℤ → S → ℝ) (ξObs : ℤ → S → Fin m → ℝ)
    (n : ℤ) : (ℤ → S × S → ℝ) × (ℤ → S → ℝ) × (ℤ → S → Fin m → ℝ) :=
  (fun l e ↦ qPipeObs (n + l) e, fun l i ↦ vObs (n + l) i, fun l i c ↦ ξObs (n + l) i c)

/-- Definitional unfolding of `mpcInitialConditionsOfObs`. -/
theorem mpcInitialConditionsOfObs_def {S : Type*} {m : ℕ}
    (qPipeObs : ℤ → S × S → ℝ) (vObs : ℤ → S → ℝ) (ξObs : ℤ → S → Fin m → ℝ) (n : ℤ) :
    mpcInitialConditionsOfObs qPipeObs vObs ξObs n =
      (fun l e ↦ qPipeObs (n + l) e, fun l i ↦ vObs (n + l) i, fun l i c ↦ ξObs (n + l) i c) :=
  rfl

/-- Evaluating `mpcInitialConditionsOfObs` at `-(k : ℤ)` recovers observation at `n - k`. -/
@[simp] theorem mpcInitialConditionsOfObs_neg_nat {S : Type*} {m : ℕ}
    (qPipeObs : ℤ → S × S → ℝ) (vObs : ℤ → S → ℝ) (ξObs : ℤ → S → Fin m → ℝ)
    (n : ℤ) (k : ℕ) :
    ((mpcInitialConditionsOfObs qPipeObs vObs ξObs n).1 (-(k : ℤ)) = qPipeObs (n - (k : ℤ))) ∧
    ((mpcInitialConditionsOfObs qPipeObs vObs ξObs n).2.1 (-(k : ℤ)) = vObs (n - (k : ℤ))) ∧
    ((mpcInitialConditionsOfObs qPipeObs vObs ξObs n).2.2 (-(k : ℤ)) = ξObs (n - (k : ℤ))) := by
  simp [mpcInitialConditionsOfObs, sub_eq_add_neg]

/-- Applied actuator flow-rate setpoint `Q_{ij}(n) = Q_{ij}^*(0)` (`ij ∈ \mathcal{A}`) extracted
from the first horizon step `0` of a trajectory solution `p`. -/
def mpcAppliedControl {S : Type*} {m r τIC H : ℕ}
    (p : FullTrajPoint S m r τIC H) (e : S × S) : ℝ :=
  extendWindow p.1.1 0 e

/-- Definitional unfolding of `mpcAppliedControl`. -/
theorem mpcAppliedControl_def {S : Type*} {m r τIC H : ℕ} (p : FullTrajPoint S m r τIC H) :
    mpcAppliedControl p = extendWindow p.1.1 0 := rfl

@[simp, grind =] theorem mpcAppliedControl_apply {S : Type*} {m r τIC H : ℕ}
    (p : FullTrajPoint S m r τIC H) (e : S × S) :
    mpcAppliedControl p e = extendWindow p.1.1 0 e := rfl

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- Any feasible trajectory `p ∈ trajFeasibleSet` produces an admissible applied actuator
setpoint `mpcAppliedControl p` satisfying pipe support, capacity bounds `0 ≤ u e ≤ Q_e^{\max}`,
and range/storage actuator limits at period `0`. -/
theorem mpcAppliedControl_admissible {m r : ℕ} {net : SewerNetwork S} {cfg : ActuationConfig S}
    {τIC H : ℕ} {δ : ℝ} {K : ℕ} {α : Fin (K + 1) → ℝ}
    {κ : (i : S) → Matrix (Fin m) (Fin r) ℝ}
    {φ : (i : S) → (Fin m → ℝ) → Fin r → ℝ}
    {qIn : ℤ → S → ℝ} {ξHatIn ξHat : ℤ → S → Fin m → ℝ}
    {qPipeIC : ℤ → S × S → ℝ} {vIC : ℤ → S → ℝ} {ξIC : ℤ → S → Fin m → ℝ}
    {p : FullTrajPoint S m r τIC H}
    (hp : p ∈ trajFeasibleSet net cfg τIC H δ K α κ φ qIn ξHatIn ξHat qPipeIC vIC ξIC) :
    IsPipeSupported net (mpcAppliedControl p) ∧
    (∀ e ∈ net.pipes, 0 ≤ mpcAppliedControl p e ∧ mpcAppliedControl p e ≤ net.pipeFlowMax e) ∧
    (∀ e ∈ net.actuators,
      if cfg.isVolumeBounded e then
        mpcAppliedControl p e ≤ net.betaCoeff e.1 * extendWindow p.1.2.2.2.2 0 e.1
      else
        net.pipeFlowMin e ≤ mpcAppliedControl p e ∧
          mpcAppliedControl p e ≤ net.pipeFlowMax e) := by
  have h0 : (0 : ℤ) ∈ windowHorizon H := by simp [mem_windowHorizon_iff]
  have hOm := (mem_feasibleFlowWindowSet_iff.mp hp.1).1
  exact ⟨(hOm.2.1 0 h0).2, (hOm.2.1 0 h0).1, hOm.2.2.2.2.2.1 0 h0⟩

/-- Feasible set of the conventional volume-based flow-rate controller (`F`, Section 3.2
`\label{sec:sewer:flowcontroller}`), omitting concentration and reaction-rate variables and
keeping `(Q, V) ∈ \Omega`, discrete volume dynamics, CSO epigraph, and initial conditions
`(Q^{\mathrm{IC}}, V^{\mathrm{IC}})`. -/
def flowControllerFeasibleSet (net : SewerNetwork S) (cfg : ActuationConfig S)
    (τIC H : ℕ) (δ : ℝ) (K : ℕ) (α : Fin (K + 1) → ℝ)
    (qIn : ℤ → S → ℝ) (qPipeIC : ℤ → S × S → ℝ) (vIC : ℤ → S → ℝ) :
    Set (FlowTrajPoint S τIC H) :=
  {q | q ∈ feasibleFlowWindowSet net cfg τIC H δ K α qIn ∧
    (∀ l ∈ windowIC τIC, ∀ e ∈ net.actuators, extendWindow q.1 l e = qPipeIC l e) ∧
    (∀ l ∈ windowIC τIC, ∀ i ∈ net.nonPlantTanks, extendWindow q.2.2.2.2 l i = vIC l i)}

/-- Definitional unfolding of `flowControllerFeasibleSet`. -/
theorem flowControllerFeasibleSet_def (net : SewerNetwork S) (cfg : ActuationConfig S)
    (τIC H : ℕ) (δ : ℝ) (K : ℕ) (α : Fin (K + 1) → ℝ)
    (qIn : ℤ → S → ℝ) (qPipeIC : ℤ → S × S → ℝ) (vIC : ℤ → S → ℝ) :
    flowControllerFeasibleSet net cfg τIC H δ K α qIn qPipeIC vIC =
      {q | q ∈ feasibleFlowWindowSet net cfg τIC H δ K α qIn ∧
        (∀ l ∈ windowIC τIC, ∀ e ∈ net.actuators, extendWindow q.1 l e = qPipeIC l e) ∧
        (∀ l ∈ windowIC τIC, ∀ i ∈ net.nonPlantTanks,
          extendWindow q.2.2.2.2 l i = vIC l i)} := rfl

@[simp, grind =] theorem mem_flowControllerFeasibleSet_iff {net : SewerNetwork S}
    {cfg : ActuationConfig S} {τIC H : ℕ} {δ : ℝ} {K : ℕ} {α : Fin (K + 1) → ℝ}
    {qIn : ℤ → S → ℝ} {qPipeIC : ℤ → S × S → ℝ} {vIC : ℤ → S → ℝ}
    {q : FlowTrajPoint S τIC H} :
    q ∈ flowControllerFeasibleSet net cfg τIC H δ K α qIn qPipeIC vIC ↔
      q ∈ feasibleFlowWindowSet net cfg τIC H δ K α qIn ∧
        (∀ l ∈ windowIC τIC, ∀ e ∈ net.actuators, extendWindow q.1 l e = qPipeIC l e) ∧
        (∀ l ∈ windowIC τIC, ∀ i ∈ net.nonPlantTanks,
          extendWindow q.2.2.2.2 l i = vIC l i) := Iff.rfl

private noncomputable def flowPipeICCLM (τIC H : ℕ) (l : ℤ) (e : S × S) :
    FlowTrajPoint S τIC H →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : S × S ↦ ℝ) e).comp
    ((evalExtFullCLM τIC H l).comp (ContinuousLinearMap.fst ℝ _ _))

private noncomputable def flowVICCLM (τIC H : ℕ) (l : ℤ) (i : S) :
    FlowTrajPoint S τIC H →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : S ↦ ℝ) i).comp
    ((evalExtFullCLM τIC H l).comp
      ((ContinuousLinearMap.snd ℝ _ _).comp
        ((ContinuousLinearMap.snd ℝ _ _).comp
          ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)))))

/-- `flowControllerFeasibleSet` is a convex polyhedron in `FlowTrajPoint S τIC H`. -/
theorem isConvexPolyhedron_flowControllerFeasible (net : SewerNetwork S) (cfg : ActuationConfig S)
    (τIC H : ℕ) (δ : ℝ) (K : ℕ) (α : Fin (K + 1) → ℝ)
    (qIn : ℤ → S → ℝ) (qPipeIC : ℤ → S × S → ℝ) (vIC : ℤ → S → ℝ) :
    TauCeti.IsConvexPolyhedron
      (flowControllerFeasibleSet net cfg τIC H δ K α qIn qPipeIC vIC) := by
  have heq : flowControllerFeasibleSet net cfg τIC H δ K α qIn qPipeIC vIC =
      feasibleFlowWindowSet net cfg τIC H δ K α qIn ∩
      {q | ∀ l ∈ windowIC τIC, ∀ e ∈ net.actuators, flowPipeICCLM τIC H l e q = qPipeIC l e} ∩
      {q | ∀ l ∈ windowIC τIC, ∀ i ∈ net.nonPlantTanks, flowVICCLM τIC H l i q = vIC l i} := by
    ext q; simp only [mem_flowControllerFeasibleSet_iff, Set.mem_inter_iff, Set.mem_ofPred_eq,
      flowPipeICCLM, flowVICCLM, ContinuousLinearMap.coe_comp, Function.comp_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', ContinuousLinearMap.proj_apply,
      evalExtFullCLM_apply]; tauto
  rw [heq]
  exact ((isConvexPolyhedron_feasibleFlowWindow net cfg τIC H δ K α qIn).inter
    (isConvexPolyhedron_ball₂' _ _ _ fun _ _ _ _ ↦ isConvexPolyhedron_linear_eq' _ _)).inter
    (isConvexPolyhedron_ball₂' _ _ _ fun _ _ _ _ ↦ isConvexPolyhedron_linear_eq' _ _)

/-- `flowControllerFeasibleSet` is closed in `FlowTrajPoint S τIC H`. -/
theorem isClosed_flowControllerFeasible (net : SewerNetwork S) (cfg : ActuationConfig S)
    (τIC H : ℕ) (δ : ℝ) (K : ℕ) (α : Fin (K + 1) → ℝ)
    (qIn : ℤ → S → ℝ) (qPipeIC : ℤ → S × S → ℝ) (vIC : ℤ → S → ℝ) :
    IsClosed (flowControllerFeasibleSet net cfg τIC H δ K α qIn qPipeIC vIC) :=
  (isConvexPolyhedron_flowControllerFeasible net cfg τIC H δ K α qIn qPipeIC vIC).isClosed

/-- `flowControllerFeasibleSet` is convex in `FlowTrajPoint S τIC H`. -/
theorem convex_flowControllerFeasible (net : SewerNetwork S) (cfg : ActuationConfig S)
    (τIC H : ℕ) (δ : ℝ) (K : ℕ) (α : Fin (K + 1) → ℝ)
    (qIn : ℤ → S → ℝ) (qPipeIC : ℤ → S × S → ℝ) (vIC : ℤ → S → ℝ) :
    Convex ℝ (flowControllerFeasibleSet net cfg τIC H δ K α qIn qPipeIC vIC) :=
  (isConvexPolyhedron_flowControllerFeasible net cfg τIC H δ K α qIn qPipeIC vIC).convex

/-- **Projection from `Traj(·)` (`FC`) onto the conventional flow-rate controller (`F`)**: the
hydraulic projection `p.1` of any trajectory `p ∈ trajFeasibleSet` belongs to
`flowControllerFeasibleSet`. -/
theorem fst_mem_flowControllerFeasibleSet_of_mem_trajFeasibleSet {m r : ℕ}
    {net : SewerNetwork S} {cfg : ActuationConfig S} {τIC H : ℕ} {δ : ℝ} {K : ℕ}
    {α : Fin (K + 1) → ℝ} {κ : (i : S) → Matrix (Fin m) (Fin r) ℝ}
    {φ : (i : S) → (Fin m → ℝ) → Fin r → ℝ}
    {qIn : ℤ → S → ℝ} {ξHatIn ξHat : ℤ → S → Fin m → ℝ}
    {qPipeIC : ℤ → S × S → ℝ} {vIC : ℤ → S → ℝ} {ξIC : ℤ → S → Fin m → ℝ}
    {p : FullTrajPoint S m r τIC H}
    (hp : p ∈ trajFeasibleSet net cfg τIC H δ K α κ φ qIn ξHatIn ξHat qPipeIC vIC ξIC) :
    p.1 ∈ flowControllerFeasibleSet net cfg τIC H δ K α qIn qPipeIC vIC :=
  ⟨hp.1, hp.2.2.2.1, hp.2.2.2.2.1⟩

/-- **Non-vacuity witness for `trajFeasibleSet` on `sampleThreeTankNetwork`**: extending the
hydraulic witness of `exists_mem_feasibleFlowWindowSet_sampleThreeTankNetwork` with time-varying
substrate depletion `S(t) = 20 - t`, biomass growth `X(t) = 1 + t / 2`, and strictly positive
Contois reaction rate `T(t) = 1 ≤ contoisRate 3 1 S(t) X(t)` produces a feasible trajectory in
`trajFeasibleSet`. -/
theorem exists_mem_trajFeasibleSet_sampleThreeTankNetwork :
    let κ : Fin 3 → Matrix (Fin 2) (Fin 1) ℝ := fun _ ↦ !![-1; 1 / 2]
    let φ : Fin 3 → (Fin 2 → ℝ) → Fin 1 → ℝ :=
      fun _ x _ ↦ contoisRate 3 1 (x 0) (x 1)
    let ξHatIn : ℤ → Fin 3 → Fin 2 → ℝ :=
      fun t _ c ↦ if c = 0 then 20 - (t : ℝ) else 1 + (1 / 2 : ℝ) * (t : ℝ)
    let ξHat : ℤ → Fin 3 → Fin 2 → ℝ :=
      fun t _ c ↦ if c = 0 then 20 - (t : ℝ) else 1 + (1 / 2 : ℝ) * (t : ℝ)
    let ξIC : ℤ → Fin 3 → Fin 2 → ℝ :=
      fun t _ c ↦ if c = 0 then 20 - (t : ℝ) else 1 + (1 / 2 : ℝ) * (t : ℝ)
    ∃ (qPipeIC : ℤ → Fin 3 × Fin 3 → ℝ) (vIC : ℤ → Fin 3 → ℝ)
      (p : FullTrajPoint (Fin 3) 2 1 2 5),
      p ∈ trajFeasibleSet sampleThreeTankNetwork sampleActuationConfig 2 5 1 1 amWeights1
        κ φ sampleInflow ξHatIn ξHat qPipeIC vIC ξIC ∧
      0 < extendWindow p.2.2 0 2 0 ∧
      p.1 ∈ flowControllerFeasibleSet sampleThreeTankNetwork sampleActuationConfig 2 5
        1 1 amWeights1 sampleInflow qPipeIC vIC := by
  intro κ φ ξHatIn ξHat ξIC
  obtain ⟨q0, hq0, h01, h12, h20, hv5⟩ := exists_mem_feasibleFlowWindowSet_sampleThreeTankNetwork
  let xiFn : TimeWindow 2 5 → Fin 3 → Fin 2 → ℝ :=
    fun t _ c ↦ if c = 0 then 20 - (t.1 : ℝ) else 1 + (1 / 2 : ℝ) * (t.1 : ℝ)
  let tFn : TimeWindow 2 5 → Fin 3 → Fin 1 → ℝ := fun _ _ _ ↦ 1
  let p : FullTrajPoint (Fin 3) 2 1 2 5 := (q0, xiFn, tFn)
  have hxi_ext : ∀ t : ℤ, -2 ≤ t → t ≤ 5 →
      extendWindow xiFn t =
        fun _ c ↦ if c = 0 then 20 - (t : ℝ) else 1 + (1 / 2 : ℝ) * (t : ℝ) :=
    fun t h1 h2 ↦ extendWindow_of_mem xiFn (Finset.mem_Icc.mpr ⟨h1, h2⟩)
  have ht_ext : ∀ t : ℤ, -2 ≤ t → t ≤ 5 → extendWindow tFn t = fun _ _ ↦ 1 :=
    fun t h1 h2 ↦ extendWindow_of_mem tFn (Finset.mem_Icc.mpr ⟨h1, h2⟩)
  have hKin : HasPlantKineticsRelaxation sampleThreeTankNetwork (windowHorizon 5) φ
      (extendWindow p.2.1) (extendWindow p.2.2) := by
    intro l hl i hi
    have hl' := mem_windowHorizon_iff.mp hl
    have hlR0 : (0 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl'.1
    have hlR5 : (l : ℝ) ≤ 5 := by exact_mod_cast hl'.2
    rw [hxi_ext l (by omega) hl'.2, ht_ext l (by omega) hl'.2]
    refine ⟨fun c ↦ ?_, fun _ ↦ by norm_num, fun k ↦ ?_⟩
    · fin_cases c <;> simp <;> linarith
    · have hk : k = 0 := Fin.eq_zero k
      subst hk
      simp only [φ, contoisRate_apply, ↓reduceIte, show (1 : Fin 2) ≠ 0 by decide]
      rw [le_div_iff₀ (by linarith)]
      nlinarith
  have hLin : HasLinearizedPlantConcDynamics sampleThreeTankNetwork (windowHorizon 5) 1 1
      amWeights1 κ ξHatIn ξHat (extendWindow p.1.2.1) (extendWindow p.2.1)
      (extendWindow p.2.2) := by
    rw [hasLinearizedPlantConcDynamics_iff]
    intro i hi c n hn
    have hn' := mem_windowHorizon_iff.mp hn
    rw [hxi_ext n (by omega) hn'.2, hxi_ext (n - 1) (by omega) (by omega)]
    have hRHS : ∀ k : Fin 2,
        linearizedPlantConcRHS sampleThreeTankNetwork κ ξHatIn ξHat
          (extendWindow p.1.2.1) (extendWindow p.2.2) (n - (k : ℤ)) i c =
          if c = 0 then -1 else 1 / 2 := fun k ↦ by
      have hk : (k : ℕ) ≤ 1 := Nat.lt_succ_iff.mp k.isLt
      rw [linearizedPlantConcRHS_apply, ht_ext (n - (k : ℤ)) (by omega) (by omega)]
      simp only [ξHatIn, ξHat, sub_self, mul_zero, add_zero, Matrix.mulVec, dotProduct,
        Fin.sum_univ_one]
      fin_cases c <;> simp [κ, Matrix.of_apply]
    simp_rw [hRHS]
    rw [Fin.sum_univ_two]
    fin_cases c <;> simp [amWeights1_apply] <;> ring
  have hIC : HasTrajInitialConditions sampleThreeTankNetwork 2
      (extendWindow q0.1) (extendWindow q0.2.2.2.2) ξIC
      (extendWindow p.1.1) (extendWindow p.1.2.2.2.2) (extendWindow p.2.1) := by
    refine ⟨fun _ _ _ _ ↦ rfl, fun _ _ _ _ ↦ rfl, fun l hl i _ c ↦ ?_⟩
    have hl' := mem_windowIC_iff.mp hl
    rw [hxi_ext l hl'.1 (by omega)]
  have hpMem : p ∈ trajFeasibleSet sampleThreeTankNetwork sampleActuationConfig 2 5 1 1 amWeights1
      κ φ sampleInflow ξHatIn ξHat (extendWindow q0.1) (extendWindow q0.2.2.2.2) ξIC :=
    ⟨hq0, hKin, hLin, hIC⟩
  refine ⟨extendWindow q0.1, extendWindow q0.2.2.2.2, p, hpMem, ?_,
    fst_mem_flowControllerFeasibleSet_of_mem_trajFeasibleSet hpMem⟩
  rw [ht_ext 0 (by omega) (by omega)]
  norm_num

end MPCAndConventionalController

end Papers.arxiv_2510_03918
