module
/- Source paper attribution (adapted work):
   Original paper copyright (c) 2025 Baptiste Rabecq, Thomas Lee, Andy Sun.
   Adapted (AI-generated Lean 4 formalization) from: Baptiste Rabecq, Thomas Lee, Andy Sun,
   "Dynamic Line Ratings in AC Optimal Power Flow: Transient Temperature, Decomposition, and
   Large-scale Evaluation", arXiv:2510.10832, https://arxiv.org/abs/2510.10832. Original work
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_10832.HeatBalance
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Multi-Period DLR-ACOPF Formulation and Steady-State Restriction (`arXiv:2510.10832`, Section III)

Formalization of Section III (`IEEE_ACOPF_with_DLR.tex`) of Rabecq, Lee, and Sun
(`arXiv:2510.10832`):
1. Network parameters and variables (`ACOPFNetworkData`, `ACOPFVariables`), rectangular AC power
   flow constraints `AC_t` (`busNu`, `branchCosPair`, `branchSinPair`, `busAngle`,
   `IsACFeasibleAt`), ramping constraints `RmpFeasible`, and multi-period DLR-ACOPF feasibility
   (`IsDLRACOPFTransientFeasible`, `IsDLRACOPFSteadyStateFeasible`, `totalGenCost`).
2. Proposition 4 (`prop:ss_restriction`):
   - `prop4_steadyStateFeasible_to_transientFeasible`: every steady-state feasible solution induces
     a transient feasible solution with identical AC variables and equal generation cost.
   - `prop4_transient_inf_le_steadyState_inf`: `v^{Trans} ≤ v^{SS}`.
   - `exists_strict_transient_headroom_flow_witness` & `exists_strict_transient_headroom_witness`:
     explicit 2-bus, 1-line, 1-generator, 1-period instance exhibiting strict transient headroom
     `v^{Trans} < v^{SS}`.
3. Steady-state current limits `(8)–(9)`:
   - `steadyStateMaxCurrentSharp` (dividing by `r' = r / (m * c_p)`) and
     `steadyStateMaxCurrentLiteral` (paper's `(8)` dividing by `r`).
   - `steadyStateTemp_iff_current_le_sharp` and `steadyStateTempFeasible_iff_current_le_sharp`.
   - `literal_steadyStateMaxCurrent_counterexample`: concrete `m * c_p = 2` counterexample showing
     `(8)–(9)` fails when `m * c_p ≠ 1`.
4. Non-vacuity witness `exists_nonvacuous_dlrACOPF_witness` on a 2-bus, 1-line, 1-generator,
   2-period network feasible under both transient and steady-state models.
-/

public section

noncomputable section

open Filter Set

namespace Papers.arxiv_2510_10832

/-! ### 1. Network Parameters, Variables, and ACOPF Constraints -/

section NetworkAndConstraints

/-- Multi-period DLR-ACOPF network, electrical, cost, and thermal data across `M` periods. -/
structure ACOPFNetworkData (Bus Gen Branch Line : Type*) (M : ℕ) where
  /-- Embedding of thermally modeled transmission lines `E` into network branches `B`. -/
  lineBranch : Line → Branch
  /-- Injectivity of the line-to-branch embedding. -/
  lineBranch_injective : Function.Injective lineBranch
  /-- Sending bus of each branch. -/
  src : Branch → Bus
  /-- Receiving bus of each branch. -/
  dst : Branch → Bus
  /-- Bus location of each generator. -/
  genBus : Gen → Bus
  /-- Branch series conductance `G_{ij}`. -/
  G : Branch → ℝ
  /-- Branch series susceptance `B_{ij}`. -/
  B : Branch → ℝ
  /-- Bus conductance `G_i`. -/
  G_bus : Bus → ℝ
  /-- Bus susceptance `B_i`. -/
  B_bus : Bus → ℝ
  /-- Bus shunt conductance `G_i^s`. -/
  Gs : Bus → ℝ
  /-- Bus shunt susceptance `B_i^s`. -/
  Bs : Bus → ℝ
  /-- Real power demand `P^D_{i,t}`. -/
  P_D : Bus → Fin M → ℝ
  /-- Reactive power demand `Q^D_{i,t}`. -/
  Q_D : Bus → Fin M → ℝ
  /-- Minimum bus voltage magnitude `V_i^{\min}`. -/
  Vmin : Bus → ℝ
  /-- Maximum bus voltage magnitude `V_i^{\max}`. -/
  Vmax : Bus → ℝ
  /-- Minimum phase-angle difference `θ_{ij}^{\min}`. -/
  thetaMin : Branch → ℝ
  /-- Maximum phase-angle difference `θ_{ij}^{\max}`. -/
  thetaMax : Branch → ℝ
  /-- Minimum generator real power `P_g^{\min}`. -/
  Pmin : Gen → ℝ
  /-- Maximum generator real power `P_g^{\max}`. -/
  Pmax : Gen → ℝ
  /-- Minimum generator reactive power `Q_g^{\min}`. -/
  Qmin : Gen → ℝ
  /-- Maximum generator reactive power `Q_g^{\max}`. -/
  Qmax : Gen → ℝ
  /-- Downward ramping limit `P_g^{Rmp,-}`. -/
  P_rmp_neg : Gen → ℝ
  /-- Upward ramping limit `P_g^{Rmp,+}`. -/
  P_rmp_pos : Gen → ℝ
  /-- Generator cost function `C_g`. -/
  C_g : Gen → ℝ → ℝ
  /-- Multi-period physical and weather parameters for each thermal line. -/
  lineParams : Line → MultiPeriodLineThermalParams M
  /-- Dispatch time step `Δ`. -/
  Δ : ℝ
  /-- Initial temperature `T_{ij,0}` for each thermal line. -/
  T₀ : Line → ℝ
  /-- Maximum admissible conductor temperature `T^{\max}`. -/
  Tmax : ℝ

namespace ACOPFNetworkData

/-- Predicate identifying branches belonging to the thermal line subset `E ⊆ B`. -/
def isLine {Bus Gen Branch Line : Type*} {M : ℕ}
    (net : ACOPFNetworkData Bus Gen Branch Line M) (b : Branch) : Prop :=
  ∃ l : Line, net.lineBranch l = b

theorem isLine_iff {Bus Gen Branch Line : Type*} {M : ℕ}
    (net : ACOPFNetworkData Bus Gen Branch Line M) (b : Branch) :
    net.isLine b ↔ ∃ l : Line, net.lineBranch l = b := by rfl

theorem lineBranch_eq_iff {Bus Gen Branch Line : Type*} {M : ℕ}
    (net : ACOPFNetworkData Bus Gen Branch Line M) (l₁ l₂ : Line) :
    net.lineBranch l₁ = net.lineBranch l₂ ↔ l₁ = l₂ :=
  net.lineBranch_injective.eq_iff

/-- Effective nodal conductance `\bar{G}_i = G_i + G_i^s`. -/
def G_bar {Bus Gen Branch Line : Type*} {M : ℕ}
    (net : ACOPFNetworkData Bus Gen Branch Line M) (i : Bus) : ℝ :=
  net.G_bus i + net.Gs i

theorem G_bar_def {Bus Gen Branch Line : Type*} {M : ℕ}
    (net : ACOPFNetworkData Bus Gen Branch Line M) :
    net.G_bar = fun i ↦ net.G_bus i + net.Gs i := by rfl

@[simp, grind =]
theorem G_bar_apply {Bus Gen Branch Line : Type*} {M : ℕ}
    (net : ACOPFNetworkData Bus Gen Branch Line M) (i : Bus) :
    net.G_bar i = net.G_bus i + net.Gs i := by rfl

/-- Effective nodal susceptance `\bar{B}_i = B_i + B_i^s`. -/
def B_bar {Bus Gen Branch Line : Type*} {M : ℕ}
    (net : ACOPFNetworkData Bus Gen Branch Line M) (i : Bus) : ℝ :=
  net.B_bus i + net.Bs i

theorem B_bar_def {Bus Gen Branch Line : Type*} {M : ℕ}
    (net : ACOPFNetworkData Bus Gen Branch Line M) :
    net.B_bar = fun i ↦ net.B_bus i + net.Bs i := by rfl

@[simp, grind =]
theorem B_bar_apply {Bus Gen Branch Line : Type*} {M : ℕ}
    (net : ACOPFNetworkData Bus Gen Branch Line M) (i : Bus) :
    net.B_bar i = net.B_bus i + net.Bs i := by rfl

end ACOPFNetworkData

/-- Decision variables for multi-period DLR-ACOPF in rectangular voltage coordinates. -/
structure ACOPFVariables (Bus Gen Line : Type*) (M : ℕ) where
  /-- Generator active power dispatch `p^G_{g,t}`. -/
  pG : Gen → Fin M → ℝ
  /-- Generator reactive power dispatch `q^G_{g,t}`. -/
  qG : Gen → Fin M → ℝ
  /-- Real part of bus voltage `e_{i,t}`. -/
  e : Bus → Fin M → ℝ
  /-- Imaginary part of bus voltage `f_{i,t}`. -/
  f : Bus → Fin M → ℝ
  /-- Conductor temperatures `T_{l,t}` across `0..M`. -/
  T : Line → Fin (M + 1) → ℝ
  /-- Squared current magnitude `\iota_{l,t}`. -/
  ι : Line → Fin M → ℝ
  /-- Real part of line current `I^{\mathrm{re}}_{l,t}`. -/
  Ire : Line → Fin M → ℝ
  /-- Imaginary part of line current `I^{\mathrm{im}}_{l,t}`. -/
  Iim : Line → Fin M → ℝ

/-- Squared bus voltage magnitude `\nu_{i,t} = e_{i,t}^2 + f_{i,t}^2`. -/
def busNu {Bus Gen Line : Type*} {M : ℕ}
    (x : ACOPFVariables Bus Gen Line M) (i : Bus) (t : Fin M) : ℝ :=
  x.e i t ^ 2 + x.f i t ^ 2

theorem busNu_def {Bus Gen Line : Type*} {M : ℕ} :
    (busNu : ACOPFVariables Bus Gen Line M → Bus → Fin M → ℝ) =
      fun x i t ↦ x.e i t ^ 2 + x.f i t ^ 2 := by rfl

@[simp, grind =]
theorem busNu_apply {Bus Gen Line : Type*} {M : ℕ}
    (x : ACOPFVariables Bus Gen Line M) (i : Bus) (t : Fin M) :
    busNu x i t = x.e i t ^ 2 + x.f i t ^ 2 := by rfl

theorem busNu_nonneg {Bus Gen Line : Type*} {M : ℕ}
    (x : ACOPFVariables Bus Gen Line M) (i : Bus) (t : Fin M) :
    0 ≤ busNu x i t := by
  rw [busNu_apply]; positivity

/-- Rectangular voltage cosine pair `C_{ij,t} = e_{i,t} e_{j,t} + f_{i,t} f_{j,t}` on branch
`(i, j) = (src b, dst b)`. -/
def branchCosPair {Bus Gen Branch Line : Type*} {M : ℕ}
    (net : ACOPFNetworkData Bus Gen Branch Line M)
    (x : ACOPFVariables Bus Gen Line M) (b : Branch) (t : Fin M) : ℝ :=
  x.e (net.src b) t * x.e (net.dst b) t + x.f (net.src b) t * x.f (net.dst b) t

theorem branchCosPair_def {Bus Gen Branch Line : Type*} {M : ℕ}
    (net : ACOPFNetworkData Bus Gen Branch Line M) :
    branchCosPair net = fun x b t ↦
      x.e (net.src b) t * x.e (net.dst b) t + x.f (net.src b) t * x.f (net.dst b) t := by rfl

@[simp, grind =]
theorem branchCosPair_apply {Bus Gen Branch Line : Type*} {M : ℕ}
    (net : ACOPFNetworkData Bus Gen Branch Line M)
    (x : ACOPFVariables Bus Gen Line M) (b : Branch) (t : Fin M) :
    branchCosPair net x b t =
      x.e (net.src b) t * x.e (net.dst b) t + x.f (net.src b) t * x.f (net.dst b) t := by rfl

/-- Rectangular voltage sine pair `S_{ij,t} = f_{i,t} e_{j,t} - e_{i,t} f_{j,t}` on branch
`(i, j) = (src b, dst b)`. -/
def branchSinPair {Bus Gen Branch Line : Type*} {M : ℕ}
    (net : ACOPFNetworkData Bus Gen Branch Line M)
    (x : ACOPFVariables Bus Gen Line M) (b : Branch) (t : Fin M) : ℝ :=
  x.f (net.src b) t * x.e (net.dst b) t - x.e (net.src b) t * x.f (net.dst b) t

theorem branchSinPair_def {Bus Gen Branch Line : Type*} {M : ℕ}
    (net : ACOPFNetworkData Bus Gen Branch Line M) :
    branchSinPair net = fun x b t ↦
      x.f (net.src b) t * x.e (net.dst b) t - x.e (net.src b) t * x.f (net.dst b) t := by rfl

@[simp, grind =]
theorem branchSinPair_apply {Bus Gen Branch Line : Type*} {M : ℕ}
    (net : ACOPFNetworkData Bus Gen Branch Line M)
    (x : ACOPFVariables Bus Gen Line M) (b : Branch) (t : Fin M) :
    branchSinPair net x b t =
      x.f (net.src b) t * x.e (net.dst b) t - x.e (net.src b) t * x.f (net.dst b) t := by rfl

/-- Bus voltage phase angle `\phi_{i,t} = \mathrm{atan2}(f_{i,t}, e_{i,t})`. -/
def busAngle {Bus Gen Line : Type*} {M : ℕ}
    (x : ACOPFVariables Bus Gen Line M) (i : Bus) (t : Fin M) : ℝ :=
  Complex.arg ⟨x.e i t, x.f i t⟩

theorem busAngle_def {Bus Gen Line : Type*} {M : ℕ} :
    (busAngle : ACOPFVariables Bus Gen Line M → Bus → Fin M → ℝ) =
      fun x i t ↦ Complex.arg ⟨x.e i t, x.f i t⟩ := by rfl

@[simp]
theorem busAngle_apply {Bus Gen Line : Type*} {M : ℕ}
    (x : ACOPFVariables Bus Gen Line M) (i : Bus) (t : Fin M) :
    busAngle x i t = Complex.arg ⟨x.e i t, x.f i t⟩ := by rfl

/-- Net real power injection `p_{i,t} = \sum_{g \in G_i} p^G_{g,t} - P^D_{i,t}`
(`eq:AC:real_net_generation`). -/
def busRealNetGen {Bus Gen Branch Line : Type*} {M : ℕ} [Fintype Gen]
    (net : ACOPFNetworkData Bus Gen Branch Line M)
    (x : ACOPFVariables Bus Gen Line M) (i : Bus) (t : Fin M) : ℝ :=
  (∑ g : Gen, @ite ℝ (net.genBus g = i) (Classical.propDecidable _) (x.pG g t) 0) - net.P_D i t

theorem busRealNetGen_def {Bus Gen Branch Line : Type*} {M : ℕ} [Fintype Gen]
    (net : ACOPFNetworkData Bus Gen Branch Line M) :
    busRealNetGen net = fun x i t ↦
      (∑ g : Gen, @ite ℝ (net.genBus g = i) (Classical.propDecidable _) (x.pG g t) 0) -
        net.P_D i t := by rfl

@[simp, grind =]
theorem busRealNetGen_apply {Bus Gen Branch Line : Type*} {M : ℕ} [Fintype Gen]
    (net : ACOPFNetworkData Bus Gen Branch Line M)
    (x : ACOPFVariables Bus Gen Line M) (i : Bus) (t : Fin M) :
    busRealNetGen net x i t =
      (∑ g : Gen, @ite ℝ (net.genBus g = i) (Classical.propDecidable _) (x.pG g t) 0) -
        net.P_D i t := by rfl

/-- Net reactive power injection `q_{i,t} = \sum_{g \in G_i} q^G_{g,t} - Q^D_{i,t}`
(`eq:AC:imaginary_net_generation`). -/
def busImagNetGen {Bus Gen Branch Line : Type*} {M : ℕ} [Fintype Gen]
    (net : ACOPFNetworkData Bus Gen Branch Line M)
    (x : ACOPFVariables Bus Gen Line M) (i : Bus) (t : Fin M) : ℝ :=
  (∑ g : Gen, @ite ℝ (net.genBus g = i) (Classical.propDecidable _) (x.qG g t) 0) - net.Q_D i t

theorem busImagNetGen_def {Bus Gen Branch Line : Type*} {M : ℕ} [Fintype Gen]
    (net : ACOPFNetworkData Bus Gen Branch Line M) :
    busImagNetGen net = fun x i t ↦
      (∑ g : Gen, @ite ℝ (net.genBus g = i) (Classical.propDecidable _) (x.qG g t) 0) -
        net.Q_D i t := by rfl

@[simp, grind =]
theorem busImagNetGen_apply {Bus Gen Branch Line : Type*} {M : ℕ} [Fintype Gen]
    (net : ACOPFNetworkData Bus Gen Branch Line M)
    (x : ACOPFVariables Bus Gen Line M) (i : Bus) (t : Fin M) :
    busImagNetGen net x i t =
      (∑ g : Gen, @ite ℝ (net.genBus g = i) (Classical.propDecidable _) (x.qG g t) 0) -
        net.Q_D i t := by rfl

/-- Incident branch real power sum `\sum_{j \in N_i} (C_{ij,t} G_{ij} + S_{ij,t} B_{ij})` in
`eq:ac:real_power_balance`. -/
def busRealBranchFlow {Bus Gen Branch Line : Type*} {M : ℕ} [Fintype Branch]
    (net : ACOPFNetworkData Bus Gen Branch Line M)
    (x : ACOPFVariables Bus Gen Line M) (i : Bus) (t : Fin M) : ℝ :=
  (∑ b : Branch, @ite ℝ (net.src b = i) (Classical.propDecidable _)
    (branchCosPair net x b t * net.G b + branchSinPair net x b t * net.B b) 0) +
  (∑ b : Branch, @ite ℝ (net.dst b = i) (Classical.propDecidable _)
    (branchCosPair net x b t * net.G b - branchSinPair net x b t * net.B b) 0)

theorem busRealBranchFlow_def {Bus Gen Branch Line : Type*} {M : ℕ} [Fintype Branch]
    (net : ACOPFNetworkData Bus Gen Branch Line M) :
    busRealBranchFlow net = fun x i t ↦
      (∑ b : Branch, @ite ℝ (net.src b = i) (Classical.propDecidable _)
        (branchCosPair net x b t * net.G b + branchSinPair net x b t * net.B b) 0) +
      (∑ b : Branch, @ite ℝ (net.dst b = i) (Classical.propDecidable _)
        (branchCosPair net x b t * net.G b - branchSinPair net x b t * net.B b) 0) := by rfl

@[simp, grind =]
theorem busRealBranchFlow_apply {Bus Gen Branch Line : Type*} {M : ℕ} [Fintype Branch]
    (net : ACOPFNetworkData Bus Gen Branch Line M)
    (x : ACOPFVariables Bus Gen Line M) (i : Bus) (t : Fin M) :
    busRealBranchFlow net x i t =
      (∑ b : Branch, @ite ℝ (net.src b = i) (Classical.propDecidable _)
        (branchCosPair net x b t * net.G b + branchSinPair net x b t * net.B b) 0) +
      (∑ b : Branch, @ite ℝ (net.dst b = i) (Classical.propDecidable _)
        (branchCosPair net x b t * net.G b - branchSinPair net x b t * net.B b) 0) := by rfl

/-- Incident branch reactive power sum `\sum_{j \in N_i} (S_{ij,t} G_{ij} - C_{ij,t} B_{ij})` in
`eq:ac:im_power_balance`. -/
def busImagBranchFlow {Bus Gen Branch Line : Type*} {M : ℕ} [Fintype Branch]
    (net : ACOPFNetworkData Bus Gen Branch Line M)
    (x : ACOPFVariables Bus Gen Line M) (i : Bus) (t : Fin M) : ℝ :=
  (∑ b : Branch, @ite ℝ (net.src b = i) (Classical.propDecidable _)
    (branchSinPair net x b t * net.G b - branchCosPair net x b t * net.B b) 0) +
  (∑ b : Branch, @ite ℝ (net.dst b = i) (Classical.propDecidable _)
    (-branchSinPair net x b t * net.G b - branchCosPair net x b t * net.B b) 0)

theorem busImagBranchFlow_def {Bus Gen Branch Line : Type*} {M : ℕ} [Fintype Branch]
    (net : ACOPFNetworkData Bus Gen Branch Line M) :
    busImagBranchFlow net = fun x i t ↦
      (∑ b : Branch, @ite ℝ (net.src b = i) (Classical.propDecidable _)
        (branchSinPair net x b t * net.G b - branchCosPair net x b t * net.B b) 0) +
      (∑ b : Branch, @ite ℝ (net.dst b = i) (Classical.propDecidable _)
        (-branchSinPair net x b t * net.G b - branchCosPair net x b t * net.B b) 0) := by rfl

@[simp, grind =]
theorem busImagBranchFlow_apply {Bus Gen Branch Line : Type*} {M : ℕ} [Fintype Branch]
    (net : ACOPFNetworkData Bus Gen Branch Line M)
    (x : ACOPFVariables Bus Gen Line M) (i : Bus) (t : Fin M) :
    busImagBranchFlow net x i t =
      (∑ b : Branch, @ite ℝ (net.src b = i) (Classical.propDecidable _)
        (branchSinPair net x b t * net.G b - branchCosPair net x b t * net.B b) 0) +
      (∑ b : Branch, @ite ℝ (net.dst b = i) (Classical.propDecidable _)
        (-branchSinPair net x b t * net.G b - branchCosPair net x b t * net.B b) 0) := by rfl

/-- Single-period rectangular ACOPF feasibility `(4a)–(4k)` (`\mathrm{AC}_t`, `eq:ACOPF_rect`). -/
def IsACFeasibleAt {Bus Gen Branch Line : Type*} {M : ℕ}
    [Fintype Gen] [Fintype Branch]
    (net : ACOPFNetworkData Bus Gen Branch Line M)
    (x : ACOPFVariables Bus Gen Line M) (t : Fin M) : Prop :=
  (∀ i : Bus, busRealNetGen net x i t = net.G_bar i * busNu x i t + busRealBranchFlow net x i t) ∧
  (∀ i : Bus, busImagNetGen net x i t = -net.B_bar i * busNu x i t + busImagBranchFlow net x i t) ∧
  (∀ i : Bus, net.Vmin i ^ 2 ≤ busNu x i t ∧ busNu x i t ≤ net.Vmax i ^ 2) ∧
  (∀ b : Branch, net.thetaMin b ≤ busAngle x (net.src b) t - busAngle x (net.dst b) t ∧
    busAngle x (net.src b) t - busAngle x (net.dst b) t ≤ net.thetaMax b) ∧
  (∀ g : Gen, net.Pmin g ≤ x.pG g t ∧ x.pG g t ≤ net.Pmax g) ∧
  (∀ g : Gen, net.Qmin g ≤ x.qG g t ∧ x.qG g t ≤ net.Qmax g) ∧
  (∀ l : Line, x.Ire l t =
    net.G (net.lineBranch l) * (x.e (net.src (net.lineBranch l)) t -
      x.e (net.dst (net.lineBranch l)) t) -
    net.B (net.lineBranch l) * (x.f (net.src (net.lineBranch l)) t -
      x.f (net.dst (net.lineBranch l)) t)) ∧
  (∀ l : Line, x.Iim l t =
    net.G (net.lineBranch l) * (x.f (net.src (net.lineBranch l)) t -
      x.f (net.dst (net.lineBranch l)) t) +
    net.B (net.lineBranch l) * (x.e (net.src (net.lineBranch l)) t -
      x.e (net.dst (net.lineBranch l)) t)) ∧
  (∀ l : Line, x.ι l t = x.Ire l t ^ 2 + x.Iim l t ^ 2)

theorem isACFeasibleAt_iff {Bus Gen Branch Line : Type*} {M : ℕ}
    [Fintype Gen] [Fintype Branch]
    (net : ACOPFNetworkData Bus Gen Branch Line M)
    (x : ACOPFVariables Bus Gen Line M) (t : Fin M) :
    IsACFeasibleAt net x t ↔
      (∀ i : Bus,
        busRealNetGen net x i t = net.G_bar i * busNu x i t + busRealBranchFlow net x i t) ∧
      (∀ i : Bus,
        busImagNetGen net x i t = -net.B_bar i * busNu x i t + busImagBranchFlow net x i t) ∧
      (∀ i : Bus, net.Vmin i ^ 2 ≤ busNu x i t ∧ busNu x i t ≤ net.Vmax i ^ 2) ∧
      (∀ b : Branch, net.thetaMin b ≤ busAngle x (net.src b) t - busAngle x (net.dst b) t ∧
        busAngle x (net.src b) t - busAngle x (net.dst b) t ≤ net.thetaMax b) ∧
      (∀ g : Gen, net.Pmin g ≤ x.pG g t ∧ x.pG g t ≤ net.Pmax g) ∧
      (∀ g : Gen, net.Qmin g ≤ x.qG g t ∧ x.qG g t ≤ net.Qmax g) ∧
      (∀ l : Line, x.Ire l t =
        net.G (net.lineBranch l) * (x.e (net.src (net.lineBranch l)) t -
          x.e (net.dst (net.lineBranch l)) t) -
        net.B (net.lineBranch l) * (x.f (net.src (net.lineBranch l)) t -
          x.f (net.dst (net.lineBranch l)) t)) ∧
      (∀ l : Line, x.Iim l t =
        net.G (net.lineBranch l) * (x.f (net.src (net.lineBranch l)) t -
          x.f (net.dst (net.lineBranch l)) t) +
        net.B (net.lineBranch l) * (x.e (net.src (net.lineBranch l)) t -
          x.e (net.dst (net.lineBranch l)) t)) ∧
      (∀ l : Line, x.ι l t = x.Ire l t ^ 2 + x.Iim l t ^ 2) := by rfl

theorem IsACFeasibleAt.ι_nonneg {Bus Gen Branch Line : Type*} {M : ℕ}
    [Fintype Gen] [Fintype Branch]
    {net : ACOPFNetworkData Bus Gen Branch Line M}
    {x : ACOPFVariables Bus Gen Line M} {t : Fin M}
    (h : IsACFeasibleAt net x t) (l : Line) : 0 ≤ x.ι l t := by
  rw [((isACFeasibleAt_iff net x t).mp h).2.2.2.2.2.2.2.2 l]
  positivity

/-- Generator inter-temporal ramping constraint `\mathrm{Rmp}_g` (`eq:ac:Ramping`). -/
def RmpFeasible {Bus Gen Branch Line : Type*} {M : ℕ}
    (net : ACOPFNetworkData Bus Gen Branch Line M)
    (x : ACOPFVariables Bus Gen Line M) (g : Gen) : Prop :=
  ∀ t : Fin M, ∀ ht : 0 < (t : ℕ),
    net.P_rmp_neg g ≤ x.pG g t - x.pG g ⟨t.1 - 1, by omega⟩ ∧
      x.pG g t - x.pG g ⟨t.1 - 1, by omega⟩ ≤ net.P_rmp_pos g

theorem rmpFeasible_iff {Bus Gen Branch Line : Type*} {M : ℕ}
    (net : ACOPFNetworkData Bus Gen Branch Line M)
    (x : ACOPFVariables Bus Gen Line M) (g : Gen) :
    RmpFeasible net x g ↔
      ∀ t : Fin M, ∀ ht : 0 < (t : ℕ),
        net.P_rmp_neg g ≤ x.pG g t - x.pG g ⟨t.1 - 1, by omega⟩ ∧
          x.pG g t - x.pG g ⟨t.1 - 1, by omega⟩ ≤ net.P_rmp_pos g := by rfl

/-- Multi-period DLR-ACOPF feasibility with transient temperature constraints
`\mathrm{Tmp}^{\mathrm{Trans}}` (`eq:synthetic_problem`). -/
def IsDLRACOPFTransientFeasible {Bus Gen Branch Line : Type*} {M : ℕ}
    [Fintype Gen] [Fintype Branch]
    (net : ACOPFNetworkData Bus Gen Branch Line M)
    (x : ACOPFVariables Bus Gen Line M) : Prop :=
  (∀ t : Fin M, IsACFeasibleAt net x t) ∧
    (∀ l : Line, TransientTempFeasible (net.lineParams l) net.Δ (net.T₀ l) net.Tmax
      (x.ι l) (x.T l)) ∧
    (∀ g : Gen, RmpFeasible net x g)

theorem isDLRACOPFTransientFeasible_iff {Bus Gen Branch Line : Type*} {M : ℕ}
    [Fintype Gen] [Fintype Branch]
    (net : ACOPFNetworkData Bus Gen Branch Line M)
    (x : ACOPFVariables Bus Gen Line M) :
    IsDLRACOPFTransientFeasible net x ↔
      (∀ t : Fin M, IsACFeasibleAt net x t) ∧
        (∀ l : Line, TransientTempFeasible (net.lineParams l) net.Δ (net.T₀ l) net.Tmax
          (x.ι l) (x.T l)) ∧
        (∀ g : Gen, RmpFeasible net x g) := by rfl

/-- Multi-period DLR-ACOPF feasibility with steady-state temperature constraints
`\mathrm{Tmp}^{\mathrm{SS}}` (`eq:synthetic_problem`). -/
def IsDLRACOPFSteadyStateFeasible {Bus Gen Branch Line : Type*} {M : ℕ}
    [Fintype Gen] [Fintype Branch]
    (net : ACOPFNetworkData Bus Gen Branch Line M)
    (x : ACOPFVariables Bus Gen Line M) : Prop :=
  (∀ t : Fin M, IsACFeasibleAt net x t) ∧
    (∀ l : Line, SteadyStateTempFeasible (net.lineParams l) (net.T₀ l) net.Tmax
      (x.ι l) (x.T l)) ∧
    (∀ g : Gen, RmpFeasible net x g)

theorem isDLRACOPFSteadyStateFeasible_iff {Bus Gen Branch Line : Type*} {M : ℕ}
    [Fintype Gen] [Fintype Branch]
    (net : ACOPFNetworkData Bus Gen Branch Line M)
    (x : ACOPFVariables Bus Gen Line M) :
    IsDLRACOPFSteadyStateFeasible net x ↔
      (∀ t : Fin M, IsACFeasibleAt net x t) ∧
        (∀ l : Line, SteadyStateTempFeasible (net.lineParams l) (net.T₀ l) net.Tmax
          (x.ι l) (x.T l)) ∧
        (∀ g : Gen, RmpFeasible net x g) := by rfl

/-- Total multi-period generation cost `\sum_{t \in T} \sum_{g \in G} C_g(p^G_{g,t})`. -/
def totalGenCost {Bus Gen Branch Line : Type*} {M : ℕ} [Fintype Gen]
    (net : ACOPFNetworkData Bus Gen Branch Line M)
    (x : ACOPFVariables Bus Gen Line M) : ℝ :=
  ∑ t : Fin M, ∑ g : Gen, net.C_g g (x.pG g t)

theorem totalGenCost_def {Bus Gen Branch Line : Type*} {M : ℕ} [Fintype Gen]
    (net : ACOPFNetworkData Bus Gen Branch Line M) :
    totalGenCost net = fun x ↦ ∑ t : Fin M, ∑ g : Gen, net.C_g g (x.pG g t) := by rfl

@[simp, grind =]
theorem totalGenCost_apply {Bus Gen Branch Line : Type*} {M : ℕ} [Fintype Gen]
    (net : ACOPFNetworkData Bus Gen Branch Line M)
    (x : ACOPFVariables Bus Gen Line M) :
    totalGenCost net x = ∑ t : Fin M, ∑ g : Gen, net.C_g g (x.pG g t) := by rfl

/-- Achievable objective values under transient DLR-ACOPF feasibility. -/
def transientObjectives {Bus Gen Branch Line : Type*} {M : ℕ}
    [Fintype Gen] [Fintype Branch]
    (net : ACOPFNetworkData Bus Gen Branch Line M) : Set ℝ :=
  { v : ℝ | ∃ x : ACOPFVariables Bus Gen Line M,
    IsDLRACOPFTransientFeasible net x ∧ totalGenCost net x = v }

@[simp]
theorem mem_transientObjectives_iff {Bus Gen Branch Line : Type*} {M : ℕ}
    [Fintype Gen] [Fintype Branch]
    (net : ACOPFNetworkData Bus Gen Branch Line M) (v : ℝ) :
    v ∈ transientObjectives net ↔
      ∃ x : ACOPFVariables Bus Gen Line M,
        IsDLRACOPFTransientFeasible net x ∧ totalGenCost net x = v := by rfl

/-- Achievable objective values under steady-state DLR-ACOPF feasibility. -/
def steadyStateObjectives {Bus Gen Branch Line : Type*} {M : ℕ}
    [Fintype Gen] [Fintype Branch]
    (net : ACOPFNetworkData Bus Gen Branch Line M) : Set ℝ :=
  { v : ℝ | ∃ x : ACOPFVariables Bus Gen Line M,
    IsDLRACOPFSteadyStateFeasible net x ∧ totalGenCost net x = v }

@[simp]
theorem mem_steadyStateObjectives_iff {Bus Gen Branch Line : Type*} {M : ℕ}
    [Fintype Gen] [Fintype Branch]
    (net : ACOPFNetworkData Bus Gen Branch Line M) (v : ℝ) :
    v ∈ steadyStateObjectives net ↔
      ∃ x : ACOPFVariables Bus Gen Line M,
        IsDLRACOPFSteadyStateFeasible net x ∧ totalGenCost net x = v := by rfl

end NetworkAndConstraints

/-! ### 2. Steady-State Restriction (Proposition 4) and Strict Transient Headroom -/

section Proposition4

/-- Proposition 4 (`prop:ss_restriction`, primal witness): every steady-state feasible DLR-ACOPF
solution yields a transient feasible solution with identical AC variables and equal generation
cost. -/
theorem prop4_steadyStateFeasible_to_transientFeasible
    {Bus Gen Branch Line : Type*} {M : ℕ}
    [Fintype Gen] [Fintype Branch]
    (net : ACOPFNetworkData Bus Gen Branch Line M)
    (hΔ : 0 ≤ net.Δ)
    (hT₀_nonneg : ∀ l : Line, 0 ≤ net.T₀ l)
    (hT₀_max : ∀ l : Line, net.T₀ l ≤ net.Tmax)
    (x_ss : ACOPFVariables Bus Gen Line M)
    (hK₀ : ∀ (l : Line) (t : Fin M), 0 < ((net.lineParams l).periodParams t).K₀ (x_ss.ι l t))
    (hss : IsDLRACOPFSteadyStateFeasible net x_ss) :
    ∃ x_trans : ACOPFVariables Bus Gen Line M,
      IsDLRACOPFTransientFeasible net x_trans ∧
      x_trans.pG = x_ss.pG ∧ x_trans.qG = x_ss.qG ∧
      x_trans.e = x_ss.e ∧ x_trans.f = x_ss.f ∧
      x_trans.ι = x_ss.ι ∧ x_trans.Ire = x_ss.Ire ∧ x_trans.Iim = x_ss.Iim ∧
      totalGenCost net x_trans = totalGenCost net x_ss := by
  classical
  obtain ⟨hAC, hTmp_ss, hRmp⟩ := (isDLRACOPFSteadyStateFeasible_iff net x_ss).mp hss
  have hex : ∀ l : Line, ∃ T_trans : Fin (M + 1) → ℝ,
      TransientTempFeasible (net.lineParams l) net.Δ (net.T₀ l) net.Tmax (x_ss.ι l) T_trans :=
    fun l ↦ steadyStateTempFeasible_yields_transientTempFeasible
      (net.lineParams l) net.Δ (net.T₀ l) net.Tmax hΔ (hT₀_nonneg l) (hT₀_max l)
      (x_ss.ι l) (hK₀ l) (x_ss.T l) (hTmp_ss l)
  let x_trans : ACOPFVariables Bus Gen Line M :=
    { pG := x_ss.pG, qG := x_ss.qG, e := x_ss.e, f := x_ss.f,
      T := fun l ↦ (hex l).choose,
      ι := x_ss.ι, Ire := x_ss.Ire, Iim := x_ss.Iim }
  have hAC_trans : ∀ t : Fin M, IsACFeasibleAt net x_trans t := fun t ↦ by
    have ht := (isACFeasibleAt_iff net x_ss t).mp (hAC t)
    exact (isACFeasibleAt_iff net x_trans t).mpr ht
  have hRmp_trans : ∀ g : Gen, RmpFeasible net x_trans g := fun g ↦
    (rmpFeasible_iff net x_trans g).mpr ((rmpFeasible_iff net x_ss g).mp (hRmp g))
  exact ⟨x_trans,
    (isDLRACOPFTransientFeasible_iff net x_trans).mpr
      ⟨hAC_trans, fun l ↦ (hex l).choose_spec, hRmp_trans⟩,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Proposition 4 (`prop:ss_restriction`, objective value inequality): `v^{Trans} ≤ v^{SS}`
whenever the steady-state feasible set is nonempty and the transient objective is bounded below. -/
theorem prop4_transient_inf_le_steadyState_inf
    {Bus Gen Branch Line : Type*} {M : ℕ}
    [Fintype Gen] [Fintype Branch]
    (net : ACOPFNetworkData Bus Gen Branch Line M)
    (hΔ : 0 ≤ net.Δ)
    (hT₀_nonneg : ∀ l : Line, 0 ≤ net.T₀ l)
    (hT₀_max : ∀ l : Line, net.T₀ l ≤ net.Tmax)
    (hK₀ : ∀ x : ACOPFVariables Bus Gen Line M, IsDLRACOPFSteadyStateFeasible net x →
      ∀ (l : Line) (t : Fin M), 0 < ((net.lineParams l).periodParams t).K₀ (x.ι l t))
    (hbdd : BddBelow (transientObjectives net))
    (hne : (steadyStateObjectives net).Nonempty) :
    sInf (transientObjectives net) ≤ sInf (steadyStateObjectives net) := by
  refine csInf_le_csInf hbdd hne fun v ⟨x_ss, hss, hcost⟩ ↦ ?_
  obtain ⟨x_trans, htrans, -, -, -, -, -, -, -, hcost_eq⟩ :=
    prop4_steadyStateFeasible_to_transientFeasible net hΔ hT₀_nonneg hT₀_max
      x_ss (hK₀ x_ss hss) hss
  exact ⟨x_trans, htrans, hcost_eq.trans hcost⟩

private noncomputable def headroomThermalParams : MultiPeriodLineThermalParams 1 where
  m := 1
  c_p := 1
  r := 1
  D₀ := 1
  eps := 1
  sigma := 1 / Real.pi
  T_a := fun _ ↦ 0
  q_s := fun _ ↦ 1
  k_c := fun _ ↦ 0
  k_c0 := fun _ ↦ 0
  hm := zero_lt_one
  hc_p := zero_lt_one
  hr := zero_lt_one
  hD₀ := zero_lt_one
  heps := zero_lt_one
  hsigma := one_div_pos.mpr Real.pi_pos

private lemma headroomThermalParams_coeffs (ι : ℝ) :
    (headroomThermalParams.periodParams 0).K₄ = 1 ∧
      (headroomThermalParams.periodParams 0).K₁ = 0 ∧
      (headroomThermalParams.periodParams 0).K₀' = 1 ∧
      (headroomThermalParams.periodParams 0).r' = 1 ∧
      (headroomThermalParams.periodParams 0).K₀ ι = 1 + ι := by
  have hK₄ : (headroomThermalParams.periodParams 0).K₄ = 1 := by
    rw [MultiPeriodLineThermalParams.periodParams_K₄]
    dsimp [headroomThermalParams]
    field_simp [Real.pi_ne_zero]
  have hK₁ : (headroomThermalParams.periodParams 0).K₁ = 0 := by
    rw [MultiPeriodLineThermalParams.periodParams_K₁]
    norm_num [headroomThermalParams]
  have hK₀' : (headroomThermalParams.periodParams 0).K₀' = 1 := by
    have h0 := headroomThermalParams.periodParams_K₀ 0 0
    rw [LineThermalParams.K₀_def, mul_zero, add_zero] at h0
    rw [h0]
    dsimp [headroomThermalParams]
    norm_num
  have hr' : (headroomThermalParams.periodParams 0).r' = 1 := by
    rw [MultiPeriodLineThermalParams.periodParams_r']
    norm_num [headroomThermalParams]
  have hK₀ : (headroomThermalParams.periodParams 0).K₀ ι = 1 + ι := by
    rw [LineThermalParams.K₀_def, hK₀', hr']
    ring
  exact ⟨hK₄, hK₁, hK₀', hr', hK₀⟩

private noncomputable def headroomNet : ACOPFNetworkData (Fin 2) (Fin 1) (Fin 1) (Fin 1) 1 where
  lineBranch := id
  lineBranch_injective := Function.injective_id
  src := fun _ ↦ 0
  dst := fun _ ↦ 1
  genBus := fun _ ↦ 0
  G := fun _ ↦ 0
  B := fun _ ↦ -1
  G_bus := ![0, 1]
  B_bus := ![0, 1]
  Gs := fun _ ↦ 0
  Bs := fun _ ↦ 0
  P_D := ![fun _ ↦ 0, fun _ ↦ 3]
  Q_D := ![fun _ ↦ 0, fun _ ↦ 1]
  Vmin := ![4, 1]
  Vmax := ![4, 3]
  thetaMin := fun _ ↦ -(2 * Real.pi)
  thetaMax := fun _ ↦ 2 * Real.pi
  Pmin := fun _ ↦ 0
  Pmax := fun _ ↦ 10
  Qmin := fun _ ↦ -100
  Qmax := fun _ ↦ 100
  P_rmp_neg := fun _ ↦ -1
  P_rmp_pos := fun _ ↦ 1
  C_g := fun _ p ↦ p
  lineParams := fun _ ↦ headroomThermalParams
  Δ := ODE.quarticDissipativeTime 1 0 18 0 2
  T₀ := fun _ ↦ 0
  Tmax := 2

private lemma headroomNet_pG_add_iota {x : ACOPFVariables (Fin 2) (Fin 1) (Fin 1) 1}
    (hAC : IsACFeasibleAt headroomNet x 0) :
    x.pG 0 0 + x.ι 0 0 = 21 := by
  obtain ⟨hp, hq, hV, -, -, -, hIre, hIim, hι⟩ := (isACFeasibleAt_iff headroomNet x 0).mp hAC
  have hp0 : x.pG 0 0 = -(x.f 0 0 * x.e 1 0 - x.e 0 0 * x.f 1 0) := by
    have h := hp 0
    simp only [busRealNetGen_apply, ACOPFNetworkData.G_bar_apply, busNu_apply,
      busRealBranchFlow_apply, Fin.sum_univ_one, headroomNet] at h
    norm_num at h
    linarith
  have hp1 : (-3 : ℝ) = (x.e 1 0 ^ 2 + x.f 1 0 ^ 2) +
      (x.f 0 0 * x.e 1 0 - x.e 0 0 * x.f 1 0) := by
    have h := hp 1
    simp only [busRealNetGen_apply, ACOPFNetworkData.G_bar_apply, busNu_apply,
      busRealBranchFlow_apply, Fin.sum_univ_one, headroomNet] at h
    norm_num at h
    linarith
  have hq1 : (-1 : ℝ) = -(x.e 1 0 ^ 2 + x.f 1 0 ^ 2) +
      (x.e 0 0 * x.e 1 0 + x.f 0 0 * x.f 1 0) := by
    have h := hq 1
    simp only [busImagNetGen_apply, ACOPFNetworkData.B_bar_apply, busNu_apply,
      busImagBranchFlow_apply, Fin.sum_univ_one, headroomNet] at h
    norm_num at h
    linarith
  have hnu0 : x.e 0 0 ^ 2 + x.f 0 0 ^ 2 = 16 := by
    have h := hV 0
    simp only [busNu_apply, headroomNet] at h
    norm_num at h
    linarith
  have hIre0 : x.Ire 0 0 = x.f 0 0 - x.f 1 0 := by
    have h := hIre 0
    dsimp [headroomNet] at h
    linarith
  have hIim0 : x.Iim 0 0 = -(x.e 0 0 - x.e 1 0) := by
    have h := hIim 0
    dsimp [headroomNet] at h
    linarith
  have hι0 : x.ι 0 0 = (x.e 0 0 ^ 2 + x.f 0 0 ^ 2) + (x.e 1 0 ^ 2 + x.f 1 0 ^ 2) -
      2 * (x.e 0 0 * x.e 1 0 + x.f 0 0 * x.f 1 0) := by
    rw [hι 0, hIre0, hIim0]
    ring
  linarith

private noncomputable def mkHeadroomVars (e1 f1 pG0 qG0 : ℝ) (T_traj : Fin 2 → ℝ) :
    ACOPFVariables (Fin 2) (Fin 1) (Fin 1) 1 where
  pG := fun _ _ ↦ pG0
  qG := fun _ _ ↦ qG0
  e := ![fun _ ↦ -4, fun _ ↦ e1]
  f := ![fun _ ↦ 0, fun _ ↦ f1]
  T := fun _ ↦ T_traj
  ι := fun _ _ ↦ (0 - f1) ^ 2 + (e1 + 4) ^ 2
  Ire := fun _ _ ↦ 0 - f1
  Iim := fun _ _ ↦ e1 + 4

private lemma headroom_isACFeasibleAt (e1 f1 pG0 qG0 : ℝ) (T_traj : Fin 2 → ℝ)
    (hp0 : pG0 = -4 * f1) (hq0 : qG0 = -4 * e1)
    (hp1 : e1 ^ 2 + f1 ^ 2 + 4 * f1 = -3) (hq1 : -(e1 ^ 2 + f1 ^ 2) - 4 * e1 = -1)
    (hV1_lo : 1 ≤ e1 ^ 2 + f1 ^ 2) (hV1_hi : e1 ^ 2 + f1 ^ 2 ≤ 9)
    (hp_lo : 0 ≤ pG0) (hp_hi : pG0 ≤ 10) (hq_lo : -100 ≤ qG0) (hq_hi : qG0 ≤ 100) :
    IsACFeasibleAt headroomNet (mkHeadroomVars e1 f1 pG0 qG0 T_traj) 0 := by
  refine (isACFeasibleAt_iff headroomNet _ 0).mpr
    ⟨fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_, fun b ↦ ?_, fun g ↦ ?_, fun g ↦ ?_,
      fun l ↦ ?_, fun l ↦ ?_, fun l ↦ ?_⟩
  · fin_cases i <;>
      simp only [busRealNetGen_apply, ACOPFNetworkData.G_bar_apply, busNu_apply,
        busRealBranchFlow_apply, branchCosPair_apply, branchSinPair_apply,
        Fin.sum_univ_one, mkHeadroomVars, headroomNet] <;> norm_num <;> linarith
  · fin_cases i <;>
      simp only [busImagNetGen_apply, ACOPFNetworkData.B_bar_apply, busNu_apply,
        busImagBranchFlow_apply, branchCosPair_apply, branchSinPair_apply,
        Fin.sum_univ_one, mkHeadroomVars, headroomNet] <;> norm_num <;> linarith
  · fin_cases i
    · simp only [busNu_apply, mkHeadroomVars, headroomNet]; norm_num
    · simp only [busNu_apply, mkHeadroomVars, headroomNet]; norm_num; exact ⟨hV1_lo, hV1_hi⟩
  · obtain rfl : b = 0 := Fin.ext (by omega)
    dsimp [headroomNet, busAngle]
    have h0_lo := Complex.neg_pi_lt_arg ⟨(mkHeadroomVars e1 f1 pG0 qG0 T_traj).e 0 0,
      (mkHeadroomVars e1 f1 pG0 qG0 T_traj).f 0 0⟩
    have h0_hi := Complex.arg_le_pi ⟨(mkHeadroomVars e1 f1 pG0 qG0 T_traj).e 0 0,
      (mkHeadroomVars e1 f1 pG0 qG0 T_traj).f 0 0⟩
    have h1_lo := Complex.neg_pi_lt_arg ⟨(mkHeadroomVars e1 f1 pG0 qG0 T_traj).e 1 0,
      (mkHeadroomVars e1 f1 pG0 qG0 T_traj).f 1 0⟩
    have h1_hi := Complex.arg_le_pi ⟨(mkHeadroomVars e1 f1 pG0 qG0 T_traj).e 1 0,
      (mkHeadroomVars e1 f1 pG0 qG0 T_traj).f 1 0⟩
    exact ⟨by linarith, by linarith⟩
  · obtain rfl : g = 0 := Fin.ext (by omega)
    exact ⟨hp_lo, hp_hi⟩
  · obtain rfl : g = 0 := Fin.ext (by omega)
    exact ⟨hq_lo, hq_hi⟩
  · obtain rfl : l = 0 := Fin.ext (by omega)
    dsimp [mkHeadroomVars, headroomNet]; norm_num
  · obtain rfl : l = 0 := Fin.ext (by omega)
    dsimp [mkHeadroomVars, headroomNet]; norm_num
  · obtain rfl : l = 0 := Fin.ext (by omega)
    simp only [mkHeadroomVars]

/-- Concrete 2-bus, 1-line, 1-generator, 1-period strict transient headroom witness:
`v^{SS} ≥ 6`, while `x_tr` is AC-feasible, ramp-feasible, satisfies the exact quartic ODE flow
`x_tr.T 0 1 = 2 ≤ Tmax` at `Δ > 0`, and achieves `totalGenCost net x_tr = 4 < v^{SS}`. -/
theorem exists_strict_transient_headroom_flow_witness :
    ∃ (net : ACOPFNetworkData (Fin 2) (Fin 1) (Fin 1) (Fin 1) 1)
      (x_tr : ACOPFVariables (Fin 2) (Fin 1) (Fin 1) 1),
      0 < net.Δ ∧
      (∀ l : Fin 1, 0 ≤ net.T₀ l ∧ net.T₀ l ≤ net.Tmax) ∧
      (∀ (x : ACOPFVariables (Fin 2) (Fin 1) (Fin 1) 1) (t : Fin 1),
        IsACFeasibleAt net x t →
        ∀ l : Fin 1, 0 < ((net.lineParams l).periodParams t).K₀ (x.ι l t)) ∧
      BddBelow (transientObjectives net) ∧
      (steadyStateObjectives net).Nonempty ∧
      (∀ t : Fin 1, IsACFeasibleAt net x_tr t) ∧
      (∀ g : Fin 1, RmpFeasible net x_tr g) ∧
      (∀ l : Fin 1, x_tr.T l 0 = net.T₀ l ∧
        (∀ t : Fin 1,
          x_tr.T l t.succ = ODE.quarticDissipativeFlow
            ((net.lineParams l).periodParams t).K₄
            ((net.lineParams l).periodParams t).K₁
            ((net.lineParams l).periodParams t).K₀'
            ((net.lineParams l).periodParams t).r'
            net.Δ (x_tr.T l t.castSucc) (x_tr.ι l t)) ∧
        (∀ t : Fin 1, x_tr.T l t.succ ≤ net.Tmax)) ∧
      totalGenCost net x_tr < sInf (steadyStateObjectives net) := by
  have hs₁_gt : (2 : ℝ) < ODE.quarticDissipativePosRoot 1 0 18 := by
    by_contra hle
    push Not at hle
    have h := (ODE.quarticDissipativePosRoot_le_iff zero_lt_one
      (by norm_num : (0 : ℝ) < 18) (by norm_num : (0 : ℝ) ≤ 2) 0).mp hle
    norm_num at h
  have hneg_lt : ODE.quarticDissipativeNegRoot 1 0 18 < 0 :=
    ODE.quarticDissipativeNegRoot_neg zero_lt_one (by norm_num) 0
  have hΔ_pos : 0 < headroomNet.Δ := by
    dsimp [headroomNet]
    have hmono := ODE.strictMonoOn_quarticDissipativeTime_Ioo (T₀ := 0) zero_lt_one
      (by norm_num : (0 : ℝ) < 18) 0 (by linarith) hneg_lt
    have hlt := hmono ⟨hneg_lt, (by norm_num : (0 : ℝ) < 2).trans hs₁_gt⟩
      ⟨hneg_lt.trans (by norm_num), hs₁_gt⟩ (by norm_num : (0 : ℝ) < 2)
    simpa only [ODE.quarticDissipativeTime_self] using hlt
  have hK₀_AC : ∀ (x : ACOPFVariables (Fin 2) (Fin 1) (Fin 1) 1) (t : Fin 1),
      IsACFeasibleAt headroomNet x t →
      ∀ l : Fin 1, 0 < ((headroomNet.lineParams l).periodParams t).K₀ (x.ι l t) := by
    intro x t hAC l
    obtain rfl : t = 0 := Fin.ext (by omega)
    obtain rfl : l = 0 := Fin.ext (by omega)
    have hι : 0 ≤ x.ι 0 0 := hAC.ι_nonneg 0
    obtain ⟨-, -, -, -, hK₀⟩ := headroomThermalParams_coeffs (x.ι 0 0)
    dsimp [headroomNet]
    linarith
  have hbdd : BddBelow (transientObjectives headroomNet) := by
    refine ⟨0, fun v ⟨x, htrans, hv⟩ ↦ ?_⟩
    have hAC := ((isDLRACOPFTransientFeasible_iff headroomNet x).mp htrans).1 0
    have hp := ((isACFeasibleAt_iff headroomNet x 0).mp hAC).2.2.2.2.1 0
    have hpmin : headroomNet.Pmin 0 = 0 := rfl
    have hcost : v = x.pG 0 0 := by
      rw [← hv, totalGenCost_apply, Fin.sum_univ_one, Fin.sum_univ_one]
      rfl
    linarith
  obtain ⟨hK₄, hK₁, -, -, hK₀13⟩ := headroomThermalParams_coeffs 13
  have hK₀13_pos : ∀ t : Fin 1, 0 < (headroomThermalParams.periodParams t).K₀ 13 := fun t ↦ by
    obtain rfl : t = 0 := Fin.ext (by omega)
    linarith
  let T_ss : Fin 2 → ℝ := ![0, steadyStateTemp (headroomThermalParams.periodParams 0) 13]
  let x_ss := mkHeadroomVars (-1) (-2) 8 4 T_ss
  have hAC_ss : IsACFeasibleAt headroomNet x_ss 0 :=
    headroom_isACFeasibleAt (-1) (-2) 8 4 T_ss (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hTmp_ss : SteadyStateTempFeasible headroomThermalParams 0 2 (fun _ ↦ 13) T_ss := by
    refine (steadyStateTempFeasible_iff_steadyStateTemp headroomThermalParams 0 2
      (fun _ ↦ 13) hK₀13_pos T_ss).mpr ⟨rfl, fun t ↦ ?_⟩
    obtain rfl : t = 0 := Fin.ext (by omega)
    refine ⟨rfl, ?_⟩
    change steadyStateTemp (headroomThermalParams.periodParams 0) 13 ≤ 2
    rw [steadyStateTemp_def, hK₄, hK₁, hK₀13]
    norm_num
    exact (ODE.quarticDissipativePosRoot_le_iff zero_lt_one (by norm_num : (0 : ℝ) < 14)
      (by norm_num : (0 : ℝ) ≤ 2) 0).mpr (by norm_num)
  have hx_ss_feas : IsDLRACOPFSteadyStateFeasible headroomNet x_ss := by
    refine (isDLRACOPFSteadyStateFeasible_iff headroomNet x_ss).mpr
      ⟨fun t ↦ ?_, fun l ↦ ?_, fun g _ ht ↦ by omega⟩
    · obtain rfl : t = 0 := Fin.ext (by omega)
      exact hAC_ss
    · obtain rfl : l = 0 := Fin.ext (by omega)
      have hι_eq : x_ss.ι 0 = fun _ ↦ 13 := by
        ext t; obtain rfl : t = 0 := Fin.ext (by omega); norm_num [x_ss, mkHeadroomVars]
      rw [hι_eq]
      exact hTmp_ss
  have hne : (steadyStateObjectives headroomNet).Nonempty :=
    ⟨totalGenCost headroomNet x_ss, x_ss, hx_ss_feas, rfl⟩
  have hss_lb : (6 : ℝ) ≤ sInf (steadyStateObjectives headroomNet) := by
    refine le_csInf hne fun v ⟨y, hy, hv⟩ ↦ ?_
    obtain ⟨hyAC, hyTmp, -⟩ := (isDLRACOPFSteadyStateFeasible_iff headroomNet y).mp hy
    have hsum := headroomNet_pG_add_iota (hyAC 0)
    have hyι_nn := (hyAC 0).ι_nonneg 0
    have hyK₀ : ∀ t : Fin 1, 0 < ((headroomNet.lineParams 0).periodParams t).K₀ (y.ι 0 t) :=
      fun t ↦ hK₀_AC y t (hyAC t) 0
    have hy_ss := ((steadyStateTempFeasible_iff_steadyStateTemp (headroomNet.lineParams 0)
      (headroomNet.T₀ 0) headroomNet.Tmax (y.ι 0) hyK₀ (y.T 0)).mp (hyTmp 0)).2 0
    obtain ⟨hyK₄, hyK₁, -, -, hyK₀_eq⟩ := headroomThermalParams_coeffs (y.ι 0 0)
    have hle2 : ODE.quarticDissipativePosRoot 1 0 (1 + y.ι 0 0) ≤ 2 := by
      have hle' := hy_ss.2
      rw [hy_ss.1, steadyStateTemp_def] at hle'
      dsimp [headroomNet] at hle' hyK₄ hyK₁ hyK₀_eq
      rwa [hyK₄, hyK₁, hyK₀_eq] at hle'
    have hι_le : y.ι 0 0 ≤ 15 := by
      have h := (ODE.quarticDissipativePosRoot_le_iff zero_lt_one
        (by linarith : (0 : ℝ) < 1 + y.ι 0 0) (by norm_num : (0 : ℝ) ≤ 2) 0).mp hle2
      linarith
    have hcost : v = y.pG 0 0 := by
      rw [← hv, totalGenCost_apply, Fin.sum_univ_one, Fin.sum_univ_one]
      rfl
    linarith
  let T_tr : Fin 2 → ℝ := ![0, 2]
  let x_tr := mkHeadroomVars 0 (-1) 4 0 T_tr
  have hAC_tr : IsACFeasibleAt headroomNet x_tr 0 :=
    headroom_isACFeasibleAt 0 (-1) 4 0 T_tr (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨hK₄', hK₁', hK₀'17, hr'17, -⟩ := headroomThermalParams_coeffs 17
  have hflow_tr : ∀ l : Fin 1, x_tr.T l 0 = headroomNet.T₀ l ∧
      (∀ t : Fin 1,
        x_tr.T l t.succ = ODE.quarticDissipativeFlow
          ((headroomNet.lineParams l).periodParams t).K₄
          ((headroomNet.lineParams l).periodParams t).K₁
          ((headroomNet.lineParams l).periodParams t).K₀'
          ((headroomNet.lineParams l).periodParams t).r'
          headroomNet.Δ (x_tr.T l t.castSucc) (x_tr.ι l t)) ∧
      (∀ t : Fin 1, x_tr.T l t.succ ≤ headroomNet.Tmax) := fun l ↦ by
    obtain rfl : l = 0 := Fin.ext (by omega)
    refine ⟨rfl, fun t ↦ ?_, fun t ↦ ?_⟩
    · obtain rfl : t = 0 := Fin.ext (by omega)
      have hι17 : x_tr.ι 0 0 = 17 := by norm_num [x_tr, mkHeadroomVars]
      dsimp [headroomNet]
      rw [hι17, ODE.quarticDissipativeFlow_def, hK₄', hK₁', hK₀'17, hr'17]
      norm_num [x_tr, mkHeadroomVars, T_tr]
      exact ((ODE.quarticDissipativeSol_eq_iff_quarticDissipativeTime_eq_of_lt zero_lt_one
        (by norm_num : (0 : ℝ) < 18) 0 hneg_lt (by linarith) hΔ_pos.le
        (hneg_lt.trans (by norm_num)) hs₁_gt).mpr rfl).symm
    · obtain rfl : t = 0 := Fin.ext (by omega)
      norm_num [x_tr, mkHeadroomVars, T_tr, headroomNet]
  have hcost_tr : totalGenCost headroomNet x_tr = 4 := by
    rw [totalGenCost_apply, Fin.sum_univ_one, Fin.sum_univ_one]
    rfl
  exact ⟨headroomNet, x_tr, hΔ_pos, fun _ ↦ ⟨le_rfl, by norm_num [headroomNet]⟩,
    hK₀_AC, hbdd, hne,
    fun t ↦ by obtain rfl : t = 0 := Fin.ext (by omega); exact hAC_tr,
    fun _ _ ht ↦ by omega,
    hflow_tr, by linarith⟩

/-- Strict transient headroom witness (`v^{Trans} < v^{SS}`) on a concrete 2-bus, 1-line,
1-generator, 1-period network where both steady-state and transient feasible sets are nonempty. -/
theorem exists_strict_transient_headroom_witness :
    ∃ net : ACOPFNetworkData (Fin 2) (Fin 1) (Fin 1) (Fin 1) 1,
      0 < net.Δ ∧
      (∀ l : Fin 1, 0 ≤ net.T₀ l ∧ net.T₀ l ≤ net.Tmax) ∧
      (∀ (x : ACOPFVariables (Fin 2) (Fin 1) (Fin 1) 1) (t : Fin 1),
        IsACFeasibleAt net x t →
        ∀ l : Fin 1, 0 < ((net.lineParams l).periodParams t).K₀ (x.ι l t)) ∧
      BddBelow (transientObjectives net) ∧
      (steadyStateObjectives net).Nonempty ∧
      sInf (transientObjectives net) < sInf (steadyStateObjectives net) := by
  obtain ⟨net, x_tr, hΔ_pos, hT₀_bounds, hK₀_AC, hbdd, hne, hAC_tr, hRmp_tr, hflow_tr,
    hcost_lt⟩ := exists_strict_transient_headroom_flow_witness
  have hTmp_tr : ∀ l : Fin 1, TransientTempFeasible (net.lineParams l) net.Δ (net.T₀ l) net.Tmax
      (x_tr.ι l) (x_tr.T l) := fun l ↦ by
    obtain ⟨hT0, hstep, hmax⟩ := hflow_tr l
    have hev : multiStepTempEvol (net.lineParams l) net.Δ (net.T₀ l) (x_tr.ι l) (x_tr.T l) :=
      (multiStepTempEvol_iff (net.lineParams l) net.Δ (net.T₀ l) (x_tr.ι l) (x_tr.T l)).mpr
        ⟨hT0, hstep⟩
    have hK₀_tr : ∀ t : Fin 1, 0 < ((net.lineParams l).periodParams t).K₀ (x_tr.ι l t) :=
      fun t ↦ hK₀_AC x_tr t (hAC_tr t) l
    exact (transientTempFeasible_iff (net.lineParams l) net.Δ (net.T₀ l) net.Tmax
      (x_tr.ι l) (x_tr.T l)).mpr
      ⟨(prop3_multiStepTempEvol_iff_finiteTempReformulation (net.lineParams l) net.Δ (net.T₀ l)
        hΔ_pos.le (hT₀_bounds l).1 (x_tr.ι l) hK₀_tr (x_tr.T l)).mp hev, hmax⟩
  have hx_tr_feas : IsDLRACOPFTransientFeasible net x_tr :=
    (isDLRACOPFTransientFeasible_iff net x_tr).mpr ⟨hAC_tr, hTmp_tr, hRmp_tr⟩
  have htr_le : sInf (transientObjectives net) ≤ totalGenCost net x_tr :=
    csInf_le hbdd ⟨x_tr, hx_tr_feas, rfl⟩
  exact ⟨net, hΔ_pos, hT₀_bounds, hK₀_AC, hbdd, hne, htr_le.trans_lt hcost_lt⟩

end Proposition4

/-! ### 3. Steady-State Current Limits `(8)–(9)` -/

section SteadyStateCurrentLimit

/-- Sharp maximum steady-state squared current `\iota^{\max}_{ij,t}`, dividing by normalized
resistance `r' = r / (m * c_p)` rather than raw `r`. -/
def steadyStateMaxCurrentSharp (P : LineThermalParams) (Tmax : ℝ) : ℝ :=
  (P.K₄ * Tmax ^ 4 + P.K₁ * Tmax - P.K₀') / P.r'

theorem steadyStateMaxCurrentSharp_def (P : LineThermalParams) :
    steadyStateMaxCurrentSharp P = fun Tmax ↦ (P.K₄ * Tmax ^ 4 + P.K₁ * Tmax - P.K₀') / P.r' := by
  rfl

@[simp, grind =]
theorem steadyStateMaxCurrentSharp_apply (P : LineThermalParams) (Tmax : ℝ) :
    steadyStateMaxCurrentSharp P Tmax =
      (P.K₄ * Tmax ^ 4 + P.K₁ * Tmax - P.K₀') / P.r' := by rfl

/-- Literal paper `(8)` formula (`eq:Imax`), dividing by raw resistance `r` instead of `r'`. -/
def steadyStateMaxCurrentLiteral (P : LineThermalParams) (Tmax : ℝ) : ℝ :=
  (P.K₄ * Tmax ^ 4 + P.K₁ * Tmax - P.K₀') / P.r

theorem steadyStateMaxCurrentLiteral_def (P : LineThermalParams) :
    steadyStateMaxCurrentLiteral P = fun Tmax ↦ (P.K₄ * Tmax ^ 4 + P.K₁ * Tmax - P.K₀') / P.r := by
  rfl

@[simp, grind =]
theorem steadyStateMaxCurrentLiteral_apply (P : LineThermalParams) (Tmax : ℝ) :
    steadyStateMaxCurrentLiteral P Tmax =
      (P.K₄ * Tmax ^ 4 + P.K₁ * Tmax - P.K₀') / P.r := by rfl

/-- Sharp single-period steady-state temperature-to-current equivalence:
`steadyStateTemp P ι ≤ Tmax ↔ ι ≤ steadyStateMaxCurrentSharp P Tmax`. -/
theorem steadyStateTemp_iff_current_le_sharp (P : LineThermalParams) (Tmax ι : ℝ)
    (hTmax : 0 ≤ Tmax) (hK₀ : 0 < P.K₀ ι) :
    steadyStateTemp P ι ≤ Tmax ↔ ι ≤ steadyStateMaxCurrentSharp P Tmax := by
  rw [steadyStateTemp_def, ODE.quarticDissipativePosRoot_le_iff P.K₄_pos hK₀ hTmax P.K₁,
    LineThermalParams.K₀_def, steadyStateMaxCurrentSharp_apply, le_div_iff₀' P.r'_pos]
  constructor <;> intro h <;> linarith

/-- Sharp multi-period characterization of `SteadyStateTempFeasible` via
`steadyStateMaxCurrentSharp` (`eq:model:current_limit`). -/
theorem steadyStateTempFeasible_iff_current_le_sharp {M : ℕ}
    (L : MultiPeriodLineThermalParams M) (T₀ Tmax : ℝ) (hTmax : 0 ≤ Tmax)
    (ι : Fin M → ℝ) (hK₀ : ∀ t : Fin M, 0 < (L.periodParams t).K₀ (ι t))
    (T : Fin (M + 1) → ℝ) :
    SteadyStateTempFeasible L T₀ Tmax ι T ↔
      T 0 = T₀ ∧
        ∀ t : Fin M,
          T t.succ = steadyStateTemp (L.periodParams t) (ι t) ∧
            ι t ≤ steadyStateMaxCurrentSharp (L.periodParams t) Tmax := by
  rw [steadyStateTempFeasible_iff_steadyStateTemp L T₀ Tmax ι hK₀ T]
  refine and_congr_right fun _ ↦ forall_congr' fun t ↦ ?_
  constructor
  · rintro ⟨hT_eq, hT_le⟩
    refine ⟨hT_eq, (steadyStateTemp_iff_current_le_sharp (L.periodParams t) Tmax (ι t)
      hTmax (hK₀ t)).mp ?_⟩
    rwa [← hT_eq]
  · rintro ⟨hT_eq, hι_le⟩
    refine ⟨hT_eq, ?_⟩
    rw [hT_eq]
    exact (steadyStateTemp_iff_current_le_sharp (L.periodParams t) Tmax (ι t)
      hTmax (hK₀ t)).mpr hι_le

/-- Counterexample (`m * c_p = 2`): literal `(8)–(9)` rejects valid steady-state
feasible current profiles when `m * c_p ≠ 1`. -/
theorem literal_steadyStateMaxCurrent_counterexample :
    ∃ (P : LineThermalParams) (L : MultiPeriodLineThermalParams 1) (T₀ Tmax : ℝ)
      (ι : Fin 1 → ℝ) (T : Fin 2 → ℝ),
      P.m * P.c_p = 2 ∧ L.m * L.c_p = 2 ∧ 0 ≤ T₀ ∧ T₀ ≤ Tmax ∧
      0 < P.K₀ (ι 0) ∧ (∀ t : Fin 1, 0 < (L.periodParams t).K₀ (ι t)) ∧
      steadyStateTemp P (ι 0) ≤ Tmax ∧
      ¬ (ι 0 ≤ steadyStateMaxCurrentLiteral P Tmax) ∧
      SteadyStateTempFeasible L T₀ Tmax ι T ∧
      ¬ (∀ t : Fin 1, ι t ≤ steadyStateMaxCurrentLiteral (L.periodParams t) Tmax) := by
  let P : LineThermalParams :=
    { m := 2, c_p := 1, r := 2, D₀ := 1, eps := 1, sigma := 2 / Real.pi,
      T_a := 0, q_s := 2, k_c := 0, k_c0 := 0,
      hm := by norm_num, hc_p := zero_lt_one, hr := by norm_num,
      hD₀ := zero_lt_one, heps := zero_lt_one, hsigma := div_pos (by norm_num) Real.pi_pos }
  let L : MultiPeriodLineThermalParams 1 :=
    { m := 2, c_p := 1, r := 2, D₀ := 1, eps := 1, sigma := 2 / Real.pi,
      T_a := fun _ ↦ 0, q_s := fun _ ↦ 2, k_c := fun _ ↦ 0, k_c0 := fun _ ↦ 0,
      hm := by norm_num, hc_p := zero_lt_one, hr := by norm_num,
      hD₀ := zero_lt_one, heps := zero_lt_one, hsigma := div_pos (by norm_num) Real.pi_pos }
  let ι : Fin 1 → ℝ := fun _ ↦ 10
  let T : Fin 2 → ℝ := ![1, steadyStateTemp (L.periodParams 0) 10]
  have hpi : Real.pi * 1 * 1 * (2 / Real.pi) = 2 := by field_simp [Real.pi_ne_zero]
  have hPK₄ : P.K₄ = 1 := by rw [LineThermalParams.K₄_def]; dsimp [P]; rw [hpi]; norm_num
  have hPK₁ : P.K₁ = 0 := by rw [LineThermalParams.K₁_def]; norm_num [P]
  have hPK₀' : P.K₀' = 1 := by
    rw [LineThermalParams.K₀'_def]; dsimp [P]; norm_num
  have hPr' : P.r' = 1 := by rw [LineThermalParams.r'_def]; norm_num [P]
  have hPK₀_pos : 0 < P.K₀ (ι 0) := by rw [LineThermalParams.K₀_def, hPK₀', hPr']; norm_num [ι]
  have hK₄ : (L.periodParams 0).K₄ = 1 := by
    rw [MultiPeriodLineThermalParams.periodParams_K₄]; dsimp [L]; rw [hpi]; norm_num
  have hK₁ : (L.periodParams 0).K₁ = 0 := by
    rw [MultiPeriodLineThermalParams.periodParams_K₁]; norm_num [L]
  have hK₀' : (L.periodParams 0).K₀' = 1 := by
    have h0 := L.periodParams_K₀ 0 0
    rw [LineThermalParams.K₀_def, mul_zero, add_zero] at h0
    rw [h0]; dsimp [L]; norm_num
  have hr' : (L.periodParams 0).r' = 1 := by
    rw [MultiPeriodLineThermalParams.periodParams_r']; norm_num [L]
  have hK₀_pos : ∀ t : Fin 1, 0 < (L.periodParams t).K₀ (ι t) := fun t ↦ by
    obtain rfl : t = 0 := Fin.ext (by omega)
    rw [LineThermalParams.K₀_def, hK₀', hr']
    norm_num [ι]
  have hP_le : steadyStateTemp P (ι 0) ≤ 2 := by
    refine (steadyStateTemp_iff_current_le_sharp P 2 (ι 0) (by norm_num) hPK₀_pos).mpr ?_
    rw [steadyStateMaxCurrentSharp_apply, hPK₄, hPK₁, hPK₀', hPr']
    norm_num [ι]
  have hP_not : ¬ (ι 0 ≤ steadyStateMaxCurrentLiteral P 2) := by
    rw [steadyStateMaxCurrentLiteral_apply, hPK₄, hPK₁, hPK₀']
    norm_num [P, ι]
  have hss : SteadyStateTempFeasible L 1 2 ι T := by
    refine (steadyStateTempFeasible_iff_current_le_sharp L 1 2 (by norm_num) ι hK₀_pos T).mpr
      ⟨rfl, fun t ↦ ?_⟩
    obtain rfl : t = 0 := Fin.ext (by omega)
    refine ⟨rfl, ?_⟩
    rw [steadyStateMaxCurrentSharp_apply, hK₄, hK₁, hK₀', hr']
    norm_num [ι]
  refine ⟨P, L, 1, 2, ι, T, by norm_num [P], by norm_num [L], by norm_num, by norm_num,
    hPK₀_pos, hK₀_pos, hP_le, hP_not, hss, fun hlit ↦ ?_⟩
  have h0 := hlit 0
  rw [steadyStateMaxCurrentLiteral_apply, MultiPeriodLineThermalParams.periodParams_r,
    hK₄, hK₁, hK₀'] at h0
  norm_num [L, ι] at h0

end SteadyStateCurrentLimit

/-! ### 4. Non-Vacuity Witness -/

section NonVacuity

private noncomputable def nonvacuousThermalParams : MultiPeriodLineThermalParams 2 where
  m := 1
  c_p := 1
  r := 1
  D₀ := 1
  eps := 1
  sigma := 1 / Real.pi
  T_a := fun _ ↦ 1
  q_s := fun _ ↦ 3
  k_c := fun _ ↦ 5
  k_c0 := fun _ ↦ 0
  hm := zero_lt_one
  hc_p := zero_lt_one
  hr := zero_lt_one
  hD₀ := zero_lt_one
  heps := zero_lt_one
  hsigma := one_div_pos.mpr Real.pi_pos

private noncomputable def nonvacuousNet : ACOPFNetworkData (Fin 2) (Fin 1) (Fin 1) (Fin 1) 2 where
  lineBranch := id
  lineBranch_injective := Function.injective_id
  src := fun _ ↦ 0
  dst := fun _ ↦ 1
  genBus := fun _ ↦ 0
  G := fun _ ↦ -1
  B := fun _ ↦ -1
  G_bus := fun _ ↦ 1
  B_bus := fun _ ↦ 1
  Gs := fun _ ↦ 0
  Bs := fun _ ↦ 0
  P_D := ![fun _ ↦ 0, fun _ ↦ 2]
  Q_D := ![fun _ ↦ 0, fun _ ↦ 0]
  Vmin := fun _ ↦ 1
  Vmax := fun _ ↦ 3
  thetaMin := fun _ ↦ -(2 * Real.pi)
  thetaMax := fun _ ↦ 2 * Real.pi
  Pmin := fun _ ↦ 0
  Pmax := fun _ ↦ 10
  Qmin := fun _ ↦ -10
  Qmax := fun _ ↦ 10
  P_rmp_neg := fun _ ↦ -1
  P_rmp_pos := fun _ ↦ 1
  C_g := fun _ p ↦ p
  lineParams := fun _ ↦ nonvacuousThermalParams
  Δ := 1
  T₀ := fun _ ↦ 2
  Tmax := 2

/-- Non-vacuity witness: concrete 2-bus, 1-line, 1-generator, 2-period DLR-ACOPF instance with
nontrivial `(pG, qG, e, f, ι, Ire, Iim, T)` feasible under both steady-state and transient
thermal models. -/
theorem exists_nonvacuous_dlrACOPF_witness :
    ∃ (net : ACOPFNetworkData (Fin 2) (Fin 1) (Fin 1) (Fin 1) 2)
      (x_ss x_trans : ACOPFVariables (Fin 2) (Fin 1) (Fin 1) 2),
      0 < net.Δ ∧
      (∀ l : Fin 1, 0 < net.T₀ l ∧ net.T₀ l ≤ net.Tmax) ∧
      IsDLRACOPFSteadyStateFeasible net x_ss ∧
      IsDLRACOPFTransientFeasible net x_trans ∧
      (∀ g t, x_ss.pG g t ≠ 0 ∧ x_ss.qG g t ≠ 0) ∧
      (∀ i t, x_ss.e i t ≠ 0 ∧ x_ss.f i t ≠ 0) ∧
      (∀ l t, 0 < x_ss.ι l t ∧ x_ss.Ire l t ≠ 0 ∧ x_ss.Iim l t ≠ 0) ∧
      (∀ l k, 0 < x_ss.T l k ∧ 0 < x_trans.T l k) ∧
      x_trans.pG = x_ss.pG ∧ x_trans.qG = x_ss.qG ∧
      x_trans.e = x_ss.e ∧ x_trans.f = x_ss.f ∧
      x_trans.ι = x_ss.ι ∧ x_trans.Ire = x_ss.Ire ∧ x_trans.Iim = x_ss.Iim := by
  let x_ss : ACOPFVariables (Fin 2) (Fin 1) (Fin 1) 2 :=
    { pG := fun _ _ ↦ 3
      qG := fun _ _ ↦ -1
      e := ![fun _ ↦ 2, fun _ ↦ 1]
      f := ![fun _ ↦ 1, fun _ ↦ 1]
      T := fun _ ↦ ![2, 1, 1]
      ι := fun _ _ ↦ 2
      Ire := fun _ _ ↦ -1
      Iim := fun _ _ ↦ -1 }
  have hK₄ : ∀ t : Fin 2, (nonvacuousThermalParams.periodParams t).K₄ = 1 := fun t ↦ by
    rw [MultiPeriodLineThermalParams.periodParams_K₄]
    dsimp [nonvacuousThermalParams]
    field_simp [Real.pi_ne_zero]
  have hK₁ : ∀ t : Fin 2, (nonvacuousThermalParams.periodParams t).K₁ = 5 := fun t ↦ by
    rw [MultiPeriodLineThermalParams.periodParams_K₁]
    norm_num [nonvacuousThermalParams]
  have hK₀ : ∀ t : Fin 2, (nonvacuousThermalParams.periodParams t).K₀ (x_ss.ι 0 t) = 6 :=
    fun t ↦ by
      rw [MultiPeriodLineThermalParams.periodParams_K₀]
      have hpi : Real.pi * 1 * 1 * (1 / Real.pi) = 1 := by field_simp [Real.pi_ne_zero]
      dsimp [nonvacuousThermalParams, x_ss]
      rw [one_pow, mul_one, hpi]
      norm_num
  have hK₀_pos : ∀ (l : Fin 1) (t : Fin 2),
      0 < ((nonvacuousNet.lineParams l).periodParams t).K₀ (x_ss.ι l t) := fun l t ↦ by
    obtain rfl : l = 0 := Fin.ext (by omega)
    dsimp [nonvacuousNet]
    rw [hK₀ t]
    norm_num
  have hAC : ∀ t : Fin 2, IsACFeasibleAt nonvacuousNet x_ss t := fun t ↦ by
    refine (isACFeasibleAt_iff nonvacuousNet x_ss t).mpr
      ⟨fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_, fun b ↦ ?_, fun g ↦ ?_, fun g ↦ ?_,
        fun l ↦ ?_, fun l ↦ ?_, fun l ↦ ?_⟩
    · fin_cases i <;>
        simp [busRealNetGen_apply, ACOPFNetworkData.G_bar_apply, busNu_apply,
          busRealBranchFlow_apply, branchCosPair_apply, branchSinPair_apply,
          x_ss, nonvacuousNet] <;> norm_num
    · fin_cases i <;>
        simp [busImagNetGen_apply, ACOPFNetworkData.B_bar_apply, busNu_apply,
          busImagBranchFlow_apply, branchCosPair_apply, branchSinPair_apply,
          x_ss, nonvacuousNet] <;> norm_num
    · fin_cases i <;> simp [busNu_apply, x_ss, nonvacuousNet] <;> norm_num
    · obtain rfl : b = 0 := Fin.ext (by omega)
      dsimp [nonvacuousNet, busAngle]
      have h0_lo := Complex.neg_pi_lt_arg ⟨x_ss.e 0 t, x_ss.f 0 t⟩
      have h0_hi := Complex.arg_le_pi ⟨x_ss.e 0 t, x_ss.f 0 t⟩
      have h1_lo := Complex.neg_pi_lt_arg ⟨x_ss.e 1 t, x_ss.f 1 t⟩
      have h1_hi := Complex.arg_le_pi ⟨x_ss.e 1 t, x_ss.f 1 t⟩
      exact ⟨by linarith, by linarith⟩
    · obtain rfl : g = 0 := Fin.ext (by omega)
      norm_num [x_ss, nonvacuousNet]
    · obtain rfl : g = 0 := Fin.ext (by omega)
      norm_num [x_ss, nonvacuousNet]
    · obtain rfl : l = 0 := Fin.ext (by omega)
      norm_num [x_ss, nonvacuousNet]
    · obtain rfl : l = 0 := Fin.ext (by omega)
      norm_num [x_ss, nonvacuousNet]
    · obtain rfl : l = 0 := Fin.ext (by omega)
      norm_num [x_ss, nonvacuousNet]
  have hTmp_ss : ∀ l : Fin 1, SteadyStateTempFeasible (nonvacuousNet.lineParams l)
      (nonvacuousNet.T₀ l) nonvacuousNet.Tmax (x_ss.ι l) (x_ss.T l) := fun l ↦ by
    obtain rfl : l = 0 := Fin.ext (by omega)
    refine (steadyStateTempFeasible_iff_steadyStateTemp nonvacuousThermalParams 2 2
      (x_ss.ι 0) (hK₀_pos 0) (x_ss.T 0)).mpr ⟨rfl, fun t ↦ ⟨?_, ?_⟩⟩
    · rw [steadyStateTemp_def, hK₄ t, hK₁ t, hK₀ t, ODE.quarticDissipative_asymm_pos_witness.1]
      fin_cases t <;> rfl
    · fin_cases t <;> norm_num [x_ss]
  have hRmp : ∀ g : Fin 1, RmpFeasible nonvacuousNet x_ss g := fun g t ht ↦ by
    obtain rfl : g = 0 := Fin.ext (by omega)
    fin_cases t
    · exact absurd ht (by decide)
    · norm_num [x_ss, nonvacuousNet]
  have hss : IsDLRACOPFSteadyStateFeasible nonvacuousNet x_ss :=
    (isDLRACOPFSteadyStateFeasible_iff nonvacuousNet x_ss).mpr ⟨hAC, hTmp_ss, hRmp⟩
  obtain ⟨x_trans, htrans, hpG, hqG, he, hf, hι, hIre, hIim, -⟩ :=
    prop4_steadyStateFeasible_to_transientFeasible nonvacuousNet (by norm_num [nonvacuousNet])
      (fun _ ↦ by norm_num [nonvacuousNet]) (fun _ ↦ by norm_num [nonvacuousNet])
      x_ss hK₀_pos hss
  have hT_trans_pos : ∀ (l : Fin 1) (k : Fin 3), 0 < x_trans.T l k := fun l k ↦ by
    obtain rfl : l = 0 := Fin.ext (by omega)
    have hfin := ((transientTempFeasible_iff nonvacuousThermalParams 1 2 2
      (x_trans.ι 0) (x_trans.T 0)).mp
      (((isDLRACOPFTransientFeasible_iff nonvacuousNet x_trans).mp htrans).2.1 0)).1
    have hK₀_tr : ∀ t : Fin 2, 0 < (nonvacuousThermalParams.periodParams t).K₀ (x_trans.ι 0 t) :=
      fun t ↦ by rw [hι]; exact hK₀_pos 0 t
    have hev := (multiStepTempEvol_iff nonvacuousThermalParams 1 2 (x_trans.ι 0)
      (x_trans.T 0)).mp ((prop3_multiStepTempEvol_iff_finiteTempReformulation
      nonvacuousThermalParams 1 2 zero_le_one (by norm_num) (x_trans.ι 0) hK₀_tr
      (x_trans.T 0)).mpr hfin)
    induction k using Fin.induction with
    | zero => rw [hev.1]; norm_num
    | succ t ih =>
      rw [hev.2 t, ODE.quarticDissipativeFlow_def, ← LineThermalParams.K₀_def,
        hK₄ t, hK₁ t, hι, hK₀ t]
      have hneg := ODE.quarticDissipativeNegRoot_lt_of_nonneg zero_lt_one
        (by norm_num : (0 : ℝ) < 6) ih.le 5
      have hbtw := (ODE.quarticDissipativeSol_between zero_lt_one
        (by norm_num : (0 : ℝ) < 6) 5 hneg zero_le_one).1
      rw [ODE.quarticDissipative_asymm_pos_witness.1] at hbtw
      exact (lt_min ih zero_lt_one).trans_le hbtw
  exact ⟨nonvacuousNet, x_ss, x_trans, by norm_num [nonvacuousNet],
    fun _ ↦ ⟨by norm_num [nonvacuousNet], by norm_num [nonvacuousNet]⟩,
    hss, htrans, fun _ _ ↦ by norm_num [x_ss], fun i _ ↦ by fin_cases i <;> norm_num [x_ss],
    fun _ _ ↦ by norm_num [x_ss], fun l k ↦ ⟨by
      obtain rfl : l = 0 := Fin.ext (by omega)
      fin_cases k <;> norm_num [x_ss], hT_trans_pos l k⟩,
    hpG, hqG, he, hf, hι, hIre, hIim⟩

end NonVacuity

end Papers.arxiv_2510_10832

end
