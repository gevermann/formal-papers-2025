module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Bienstock, Matias Villagra,
   "Advanced Cutting-Plane Algorithms for ACOPF", arXiv:2510.21698 (v1),
   https://arxiv.org/abs/2510.21698v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Conic.HermitianSemidefinite
public import Mathlib.Basic.ENNReal.Real

/-!
# ACOPF Network Data, Flow Variables, Linear Base Model $M_0$, and Clique Cuts

Core data structures and base linear operational constraints for Alternating Current Optimal Power
Flow (ACOPF) from Sections II-A and IV-B of Bienstock and Villagra (`arXiv:2510.21698v1`).
-/

@[expose] public section

namespace Papers.arxiv_2510_21698

/-- Alternating-current power transmission network $(\mathcal{B}, \mathcal{E}, \mathcal{G})$ over
buses `B`, branches `E`, and generators `G`, carrying branch endpoints, admittance parameters,
`ENNReal` thermal limits, bus loads, voltage bounds, generator bounds, and generation costs. -/
structure AcopfNetwork (B E G : Type*) where
  /-- Designated "from" bus $k \in \mathcal{B}$ of branch $e = \{k, m\}$. -/ src : E → B
  /-- Designated "to" bus $m \in \mathcal{B}$ of branch $e = \{k, m\}$. -/ dst : E → B
  /-- Every branch connects two distinct buses (`src e ≠ dst e`). -/ src_ne_dst : ∀ e, src e ≠ dst e
  /-- Bus location of each generator $g \in \mathcal{G}$. -/ genBus : G → B
  /-- Fixed active power demand $P_k^d \in \mathbb{R}$ at bus $k$. -/ pLoad : B → ℝ
  /-- Fixed reactive power demand $Q_k^d \in \mathbb{R}$ at bus $k$. -/ qLoad : B → ℝ
  /-- Lower voltage magnitude bound $\underline{V}_k \in \mathbb{R}$ at bus $k$. -/ vMin : B → ℝ
  /-- Upper voltage magnitude bound $\overline{V}_k \in \mathbb{R}$ at bus $k$. -/ vMax : B → ℝ
  /-- From-side self conductance $G_{kk} \in \mathbb{R}$ of branch $e$. -/ gkk : E → ℝ
  /-- From-side self susceptance $B_{kk} \in \mathbb{R}$ of branch $e$. -/ bkk : E → ℝ
  /-- From-to mutual conductance $G_{km} \in \mathbb{R}$ of branch $e$. -/ gkm : E → ℝ
  /-- From-to mutual susceptance $B_{km} \in \mathbb{R}$ of branch $e$. -/ bkm : E → ℝ
  /-- To-from mutual conductance $G_{mk} \in \mathbb{R}$ of branch $e$. -/ gmk : E → ℝ
  /-- To-from mutual susceptance $B_{mk} \in \mathbb{R}$ of branch $e$. -/ bmk : E → ℝ
  /-- To-side self conductance $G_{mm} \in \mathbb{R}$ of branch $e$. -/ gmm : E → ℝ
  /-- To-side self susceptance $B_{mm} \in \mathbb{R}$ of branch $e$. -/ bmm : E → ℝ
  /-- Branch apparent-power thermal limit $U_{km}$ in `ENNReal`. -/ uCap : E → ENNReal
  /-- Minimum active output $\underline{P}_g^g \in \mathbb{R}$ of generator $g$. -/ pGenMin : G → ℝ
  /-- Maximum active output $\overline{P}_g^g \in \mathbb{R}$ of generator $g$. -/ pGenMax : G → ℝ
  /-- Minimum reactive output $\underline{Q}_g^g$ of generator $g$. -/ qGenMin : G → ℝ
  /-- Maximum reactive output $\overline{Q}_g^g$ of generator $g$. -/ qGenMax : G → ℝ
  /-- Active generation cost function $F_g : \mathbb{R} \to \mathbb{R}$. -/ cost : G → ℝ → ℝ

/-- Shared operational, power-flow, and lifted second-order variable vector
$y = (P^g, Q^g, P_{km}, P_{mk}, Q_{km}, Q_{mk}, c_{km}, s_{km}, v^{(2)})$. -/
@[ext]
structure AcopfFlowVars (B E G : Type*) where
  /-- Active power generation $P_g^g$ for each generator $g \in \mathcal{G}$. -/ pGen : G → ℝ
  /-- Reactive power generation $Q_g^g$ for each generator $g \in \mathcal{G}$. -/ qGen : G → ℝ
  /-- Active power flow $P_{km}$ injected at `src e` into branch $e$. -/ pFrom : E → ℝ
  /-- Active power flow $P_{mk}$ injected at `dst e` into branch $e$. -/ pTo : E → ℝ
  /-- Reactive power flow $Q_{km}$ injected at `src e` into branch $e$. -/ qFrom : E → ℝ
  /-- Reactive power flow $Q_{mk}$ injected at `dst e` into branch $e$. -/ qTo : E → ℝ
  /-- Lifted real part $c_{km}$ of complex voltage product $V_k V_m^*$. -/ c : E → ℝ
  /-- Lifted imaginary part $s_{km}$ of complex voltage product $V_k V_m^*$. -/ s : E → ℝ
  /-- Lifted squared voltage magnitude $v_k^{(2)}$ at bus $k \in \mathcal{B}$. -/ vSq : B → ℝ

namespace AcopfNetwork

section BaseModel
variable {B E G : Type*}

/-- Total generation cost $\sum_{g \in \mathcal{G}} F_g(P_g^g)$. -/
def objective [Fintype G] (net : AcopfNetwork B E G) (y : AcopfFlowVars B E G) : ℝ :=
  ∑ g : G, net.cost g (y.pGen g)

lemma objective_def [Fintype G] (net : AcopfNetwork B E G) (y : AcopfFlowVars B E G) :
    net.objective y = ∑ g : G, net.cost g (y.pGen g) := rfl

/-- Total branch power flow leaving bus `k` across all incident branches $\delta(k)$. -/
noncomputable def busBranchFlow [Fintype E] (net : AcopfNetwork B E G)
    (fFrom fTo : E → ℝ) (k : B) : ℝ :=
  let _ := Classical.decEq B
  ∑ e : E, if k = net.src e then fFrom e else if k = net.dst e then fTo e else 0

lemma busBranchFlow_def [Fintype E] (net : AcopfNetwork B E G) (fFrom fTo : E → ℝ) (k : B) :
    net.busBranchFlow fFrom fTo k =
      (let _ := Classical.decEq B
       ∑ e : E, if k = net.src e then fFrom e else if k = net.dst e then fTo e else 0) := rfl

@[simp]
lemma busBranchFlow_eq_sum [Fintype E] [DecidableEq B] (net : AcopfNetwork B E G)
    (fFrom fTo : E → ℝ) (k : B) :
    net.busBranchFlow fFrom fTo k =
      ∑ e : E, if k = net.src e then fFrom e else if k = net.dst e then fTo e else 0 := by
  rw [busBranchFlow_def]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  by_cases h1 : k = net.src e <;> by_cases h2 : k = net.dst e <;> simp [h1, h2]

/-- Total generation injected at bus `k` by generators $\{g : \mathrm{genBus}\,g = k\}$. -/
noncomputable def busGenSum [Fintype G] (net : AcopfNetwork B E G)
    (genOut : G → ℝ) (k : B) : ℝ :=
  let _ := Classical.decEq B
  ∑ g : G, if net.genBus g = k then genOut g else 0

lemma busGenSum_def [Fintype G] (net : AcopfNetwork B E G) (genOut : G → ℝ) (k : B) :
    net.busGenSum genOut k =
      (let _ := Classical.decEq B; ∑ g : G, if net.genBus g = k then genOut g else 0) := rfl

@[simp]
lemma busGenSum_eq_sum [Fintype G] [DecidableEq B] (net : AcopfNetwork B E G)
    (genOut : G → ℝ) (k : B) :
    net.busGenSum genOut k = ∑ g : G, if net.genBus g = k then genOut g else 0 := by
  rw [busGenSum_def]
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  by_cases h : net.genBus g = k <;> simp [h]

/-- Filter-sum representation $\sum_{\ell \in \mathcal{G}_k} \mathrm{genOut}\,\ell$ of
`busGenSum`. -/
theorem busGenSum_eq_sum_filter [Fintype G] [DecidableEq B] (net : AcopfNetwork B E G)
    (genOut : G → ℝ) (k : B) :
    net.busGenSum genOut k =
      ∑ g ∈ Finset.univ.filter (fun g : G ↦ net.genBus g = k), genOut g := by
  rw [busGenSum_eq_sum, Finset.sum_filter]

/-- Purely linear operational and power-flow equations in `(P^g, Q^g, P, Q, c, s, v^{(2)})`:
voltage-squared bounds, active/reactive nodal power balance, Ohm's-law branch power definitions,
and generator box bounds. -/
def IsLinearFlowFeasible [Fintype E] [Fintype G] (net : AcopfNetwork B E G)
    (y : AcopfFlowVars B E G) : Prop :=
  (∀ k : B, (net.vMin k) ^ 2 ≤ y.vSq k ∧ y.vSq k ≤ (net.vMax k) ^ 2) ∧
  (∀ k : B, net.busBranchFlow y.pFrom y.pTo k = net.busGenSum y.pGen k - net.pLoad k) ∧
  (∀ k : B, net.busBranchFlow y.qFrom y.qTo k = net.busGenSum y.qGen k - net.qLoad k) ∧
  (∀ e : E, y.pFrom e = net.gkk e * y.vSq (net.src e) + net.gkm e * y.c e + net.bkm e * y.s e) ∧
  (∀ e : E, y.pTo e = net.gmm e * y.vSq (net.dst e) + net.gmk e * y.c e - net.bmk e * y.s e) ∧
  (∀ e : E, y.qFrom e = -net.bkk e * y.vSq (net.src e) - net.bkm e * y.c e + net.gkm e * y.s e) ∧
  (∀ e : E, y.qTo e = -net.bmm e * y.vSq (net.dst e) - net.bmk e * y.c e - net.gmk e * y.s e) ∧
  (∀ g : G, net.pGenMin g ≤ y.pGen g ∧ y.pGen g ≤ net.pGenMax g ∧
    net.qGenMin g ≤ y.qGen g ∧ y.qGen g ≤ net.qGenMax g)

lemma isLinearFlowFeasible_def [Fintype E] [Fintype G] (net : AcopfNetwork B E G)
    (y : AcopfFlowVars B E G) :
    net.IsLinearFlowFeasible y =
      ((∀ k : B, (net.vMin k) ^ 2 ≤ y.vSq k ∧ y.vSq k ≤ (net.vMax k) ^ 2) ∧
       (∀ k : B, net.busBranchFlow y.pFrom y.pTo k = net.busGenSum y.pGen k - net.pLoad k) ∧
       (∀ k : B, net.busBranchFlow y.qFrom y.qTo k = net.busGenSum y.qGen k - net.qLoad k) ∧
       (∀ e : E, y.pFrom e =
         net.gkk e * y.vSq (net.src e) + net.gkm e * y.c e + net.bkm e * y.s e) ∧
       (∀ e : E, y.pTo e =
         net.gmm e * y.vSq (net.dst e) + net.gmk e * y.c e - net.bmk e * y.s e) ∧
       (∀ e : E, y.qFrom e =
         -net.bkk e * y.vSq (net.src e) - net.bkm e * y.c e + net.gkm e * y.s e) ∧
       (∀ e : E, y.qTo e =
         -net.bmm e * y.vSq (net.dst e) - net.bmk e * y.c e - net.gmk e * y.s e) ∧
       (∀ g : G, net.pGenMin g ≤ y.pGen g ∧ y.pGen g ≤ net.pGenMax g ∧
         net.qGenMin g ≤ y.qGen g ∧ y.qGen g ≤ net.qGenMax g)) := rfl

@[simp, grind =]
lemma isLinearFlowFeasible_iff [Fintype E] [Fintype G] {net : AcopfNetwork B E G}
    {y : AcopfFlowVars B E G} :
    net.IsLinearFlowFeasible y ↔
      (∀ k : B, (net.vMin k) ^ 2 ≤ y.vSq k ∧ y.vSq k ≤ (net.vMax k) ^ 2) ∧
      (∀ k : B, net.busBranchFlow y.pFrom y.pTo k = net.busGenSum y.pGen k - net.pLoad k) ∧
      (∀ k : B, net.busBranchFlow y.qFrom y.qTo k = net.busGenSum y.qGen k - net.qLoad k) ∧
      (∀ e : E, y.pFrom e =
        net.gkk e * y.vSq (net.src e) + net.gkm e * y.c e + net.bkm e * y.s e) ∧
      (∀ e : E, y.pTo e =
        net.gmm e * y.vSq (net.dst e) + net.gmk e * y.c e - net.bmk e * y.s e) ∧
      (∀ e : E, y.qFrom e =
        -net.bkk e * y.vSq (net.src e) - net.bkm e * y.c e + net.gkm e * y.s e) ∧
      (∀ e : E, y.qTo e =
        -net.bmm e * y.vSq (net.dst e) - net.bmk e * y.c e - net.gmk e * y.s e) ∧
      (∀ g : G, net.pGenMin g ≤ y.pGen g ∧ y.pGen g ≤ net.pGenMax g ∧
        net.qGenMin g ≤ y.qGen g ∧ y.qGen g ≤ net.qGenMax g) := Iff.rfl

/-- Every `IsLinearFlowFeasible` variable vector has nonnegative squared voltages `0 ≤ y.vSq k`. -/
theorem vSq_nonneg_of_isLinearFlowFeasible [Fintype E] [Fintype G] {net : AcopfNetwork B E G}
    {y : AcopfFlowVars B E G} (hy : net.IsLinearFlowFeasible y) (k : B) : 0 ≤ y.vSq k :=
  (sq_nonneg (net.vMin k)).trans (hy.1 k).1

/-- Base operational relaxation $M_0$ obtained by projecting out the matrix variable $X$ and its
bilinear/semidefinite linking constraints while retaining the linear flow equations and `ENNReal`
branch thermal capacity limits $\max\{P_{km}^2 + Q_{km}^2, P_{mk}^2 + Q_{mk}^2\} \le U_{km}^2$. -/
def IsM0Feasible [Fintype E] [Fintype G] (net : AcopfNetwork B E G)
    (y : AcopfFlowVars B E G) : Prop :=
  net.IsLinearFlowFeasible y ∧
  ∀ e : E, ENNReal.ofReal (max (y.pFrom e ^ 2 + y.qFrom e ^ 2) (y.pTo e ^ 2 + y.qTo e ^ 2)) ≤
    (net.uCap e) ^ 2

lemma isM0Feasible_def [Fintype E] [Fintype G] (net : AcopfNetwork B E G)
    (y : AcopfFlowVars B E G) :
    net.IsM0Feasible y =
      (net.IsLinearFlowFeasible y ∧
       ∀ e : E, ENNReal.ofReal (max (y.pFrom e ^ 2 + y.qFrom e ^ 2) (y.pTo e ^ 2 + y.qTo e ^ 2)) ≤
         (net.uCap e) ^ 2) := rfl

@[simp, grind =]
lemma isM0Feasible_iff [Fintype E] [Fintype G] {net : AcopfNetwork B E G}
    {y : AcopfFlowVars B E G} :
    net.IsM0Feasible y ↔ net.IsLinearFlowFeasible y ∧
      ∀ e : E, ENNReal.ofReal (max (y.pFrom e ^ 2 + y.qFrom e ^ 2) (y.pTo e ^ 2 + y.qTo e ^ 2)) ≤
        (net.uCap e) ^ 2 := Iff.rfl

/-- Every $M_0$-feasible variable vector has nonnegative squared voltage variables `0 ≤ y.vSq k`. -/
theorem vSq_nonneg_of_isM0Feasible [Fintype E] [Fintype G] {net : AcopfNetwork B E G}
    {y : AcopfFlowVars B E G} (hy : net.IsM0Feasible y) (k : B) : 0 ≤ y.vSq k :=
  net.vSq_nonneg_of_isLinearFlowFeasible hy.1 k

end BaseModel
end AcopfNetwork

/-- A clique of buses indexed by `C` in an `AcopfNetwork B E G`: an injective bus embedding
`bus : C ↪ B` together with a symmetric choice of connecting branch `edge i j h : E` between every
pair of distinct clique vertices `i ≠ j`. -/
structure NetworkClique {B E G : Type*} (net : AcopfNetwork B E G) (C : Type*) where
  /-- Injective bus assignment embedding clique indices into `B`. -/ bus : C ↪ B
  /-- Connecting branch in `E` between distinct clique vertices `i ≠ j`. -/
  edge : ∀ i j : C, i ≠ j → E
  /-- Symmetry of the connecting branch assignment. -/
  edge_symm : ∀ i j : C, ∀ h : i ≠ j, edge i j h = edge j i h.symm
  /-- Endpoints of `edge i j h` are `{bus i, bus j}` in forward or reverse orientation. -/
  edge_endpoints : ∀ i j : C, ∀ h : i ≠ j,
    (net.src (edge i j h) = bus i ∧ net.dst (edge i j h) = bus j) ∨
    (net.src (edge i j h) = bus j ∧ net.dst (edge i j h) = bus i)

/-- A valid sparse linear PSD cutting plane for `AcopfNetwork B E G`: a clique of size `size`
(`NetworkClique net (Fin size)`) equipped with a dual PSD cut normal
`normal ∈ ProperCone.hermPsdCone (Fin size)`. -/
structure CliquePsdCut {B E G : Type*} (net : AcopfNetwork B E G) where
  /-- Cardinality of the clique on which the cut is supported. -/ size : ℕ
  /-- Clique of `size` buses in `net`. -/ clique : NetworkClique net (Fin size)
  /-- Dual Hermitian PSD cut matrix $A \in \mathbb{H}_+^{\mathrm{size}}$. -/
  normal : Matrix.HermFrobenius (Fin size)
  /-- Membership of `normal` in `ProperCone.hermPsdCone (Fin size)`. -/
  normal_mem : normal ∈ ProperCone.hermPsdCone (Fin size)

end Papers.arxiv_2510_21698
