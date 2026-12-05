module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dong Liu, "Fiber Bundle Networks: A
   Geometric Machine Learning Paradigm", arXiv:2512.01151 (v1),
   https://arxiv.org/abs/2512.01151v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Topology.Order.MonotoneConvergence
public import PaperLib.Probability.StochasticGeometry.VoronoiTessellation
public import Papers.arxiv_2512_01151.EnergyFunctional

/-!
# Alternating Optimization Convergence and Voronoi Classification Inference

Formalizes Section 4 and Appendix A of Dong Liu, *Fiber Bundle Networks: A Geometric Machine
Learning Paradigm* (`arXiv:2512.01151v1`):
1. Alternating optimization updates on $(s^{(t)}, \theta^{(t)})$ (Section 4.1, Algorithm 1).
2. Lemma A.1 (`energy_monotone_decrease`): monotone non-increasing energy sequence
   $E^{(t+1)} \le E^{(t)}$ for all $t \ge 0$.
3. Lemma A.2 (`energy_lower_bound`): global non-negativity $E[s, G] \ge 0$.
4. Theorem A.1 (`energy_sequence_convergence`): existence of $E^* \ge 0$ with
   $\lim_{t \to \infty} E^{(t)} = E^*$, and finite-step verification of the stopping criterion
   $|E^{(t+1)} - E^{(t)}| < \epsilon$.
5. Nearest-prototype inference $\hat{c} = \arg\min_{c \in C} d_{G^*}(v_{\mathrm{test}}, s^*(c))$
   and its characterization via Voronoi cells `Metric.voronoiCell` under the learned Riemannian
   metric $G^*$ (Section 4.3).

## Main declarations
- `Papers.arxiv_2512_01151.init_metricTensor_eq_one`: initialization $G^{(0)} = I$ under
  `IsAlternatingInit` (Algorithm 1 line 3).
- `Papers.arxiv_2512_01151.IsAlternatingDescent`: alternating descent step condition for
  updates $(s^{(t)}, \theta^{(t)}) \mapsto (s^{(t+1)}, \theta^{(t)}) \mapsto
  (s^{(t+1)}, \theta^{(t+1)})$.
- `Papers.arxiv_2512_01151.energy_monotone_decrease`: Lemma A.1 ($E^{(t+1)} \le E^{(t)}$).
- `Papers.arxiv_2512_01151.energy_lower_bound`: Lemma A.2 ($E[s, G] \ge 0$).
- `Papers.arxiv_2512_01151.energy_sequence_convergence`: Theorem A.1
  ($\lim_{t \to \infty} E^{(t)} = E^* \ge 0$).
- `Papers.arxiv_2512_01151.exists_step_energy_diff_lt`: finite-iteration triggering of the
  energy-difference stopping threshold $|E^{(t+1)} - E^{(t)}| < \epsilon$.
- `Papers.arxiv_2512_01151.stoppingStep`, `Papers.arxiv_2512_01151.stoppingStep_spec_of_lt`,
  `Papers.arxiv_2512_01151.stoppingStep_lt_of_pos`: Algorithm 1 stopping step $T \le T_{\max}$
  and energy-difference termination for sufficiently large $T_{\max}$.
- `Papers.arxiv_2512_01151.energy_stoppingStep_le_init`: Algorithm 1 energy decrease guarantee
  $E^{(T)} \le E^{(0)}$ at termination.
- `Papers.arxiv_2512_01151.predictClass`: nearest-prototype classification inference.
- `Papers.arxiv_2512_01151.mem_voronoiCell_iff_min_riemannianDist`: characterization of
  classification regions as Voronoi cells in `FiberRiemannianSpace` under $d_{G^*}$.
- `Papers.arxiv_2512_01151.isClosed_prototype_voronoiCell`: closedness of each prototype's
  Voronoi decision region in `FiberRiemannianSpace`.
- `Papers.arxiv_2512_01151.disjoint_prototype_openVoronoiCell`: pairwise disjointness of
  strict open Voronoi cells for distinct prototypes in `FiberRiemannianSpace`.
- `Papers.arxiv_2512_01151.joint_model_nonvacuity`: joint non-vacuity witness for
  `IsAlternatingInit`, alternating descent convergence, Voronoi cell membership, open cell
  disjointness, and metric positive definiteness.

## Source correspondence
- Section 4.1–4.2 (`main.tex:287-295`): `IsAlternatingInit`, `init_metricTensor_eq_one`,
  `IsAlternatingDescent`, `isAlternatingDescent_const`, `energySeq`, `exists_step_energy_diff_lt`,
  `stoppingStep`, `stoppingStep_le`, `stoppingStep_spec_of_lt`, `stoppingStep_lt_of_pos`,
  `energy_stoppingStep_le_init`.
- Section 4.3–4.4 (`main.tex:299-331`): `predictClass`, `predictClass_le`,
  `mem_voronoiCell_iff_min_riemannianDist`, `predictClass_mem_voronoiCell`,
  `isClosed_prototype_voronoiCell`, `disjoint_prototype_openVoronoiCell`,
  `iUnion_prototype_voronoiCell`, `classifyTestSignal`, `joint_model_nonvacuity`.
- Lemma A.1 (`main.tex:345-371`): `energy_monotone_decrease`, `antitone_energySeq`.
- Lemma A.2 (`main.tex:373-402`): `attachmentEnergy_nonneg`, `tensionEnergy_nonneg`,
  `repulsionEnergy_nonneg`, `energy_lower_bound`, `expVariationalEnergy_nonneg`.
- Theorem A.1 (`main.tex:404-417`): `energy_sequence_convergence`.

## Formalization Notes
None.
-/

public section

open Filter Set Finset
open scoped BigOperators Topology

namespace Papers.arxiv_2512_01151

/-! ### 1. Alternating Optimization Trajectory and Appendix A Convergence Proof -/

section AlternatingOptimization

/-- Standard initialization $s^{(0)}(c) = \frac{1}{|D_c|} \sum_{v_i \in D_c} v_i$ and
$\theta^{(0)} = 0$ (Section 4.1, Algorithm 1 line 3). -/
def IsAlternatingInit {M : ℕ} {C : Type*} [DecidableEq C] {d : ℕ}
    (D : Fin M → C × EuclideanSpace ℝ (Fin d))
    (s : ℕ → C → EuclideanSpace ℝ (Fin d)) (θ : ℕ → EuclideanSpace ℝ (Fin d)) : Prop :=
  s 0 = initPrototype D ∧ θ 0 = 0

/-- Under standard initialization $\theta^{(0)} = 0$, the initial diagonal metric tensor equals
the identity matrix $G^{(0)} = I_d$ (Section 4.1, Algorithm 1 line 3). -/
theorem init_metricTensor_eq_one {M : ℕ} {C : Type*} [DecidableEq C] {d : ℕ}
    {D : Fin M → C × EuclideanSpace ℝ (Fin d)}
    {s : ℕ → C → EuclideanSpace ℝ (Fin d)} {θ : ℕ → EuclideanSpace ℝ (Fin d)}
    (hinit : IsAlternatingInit D s θ) :
    metricTensor (metricWeights (θ 0)) = 1 := by
  rw [hinit.2, metricTensor_metricWeights_zero]

/-- Alternating optimization descent property (Section 4.1, Algorithm 1 lines 5–7, Lemma A.1):
at each iteration $t$, updating $s^{(t+1)}$ with $\theta^{(t)}$ fixed does not increase
$E[s, G(\theta^{(t)})]$, and subsequently updating $\theta^{(t+1)}$ with $s^{(t+1)}$ fixed
does not increase $E[s^{(t+1)}, G(\theta)]$. -/
def IsAlternatingDescent {M : ℕ} {C : Type*} [Fintype C] {d : ℕ}
    (D : Fin M → C × EuclideanSpace ℝ (Fin d))
    (edges : Finset (C × C)) (w : C × C → ℝ)
    (margin lam₁ lam₂ : ℝ)
    (s : ℕ → C → EuclideanSpace ℝ (Fin d)) (θ : ℕ → EuclideanSpace ℝ (Fin d)) : Prop :=
  ∀ t : ℕ,
    expVariationalEnergy D edges w margin lam₁ lam₂ (s (t + 1)) (θ t) ≤
      expVariationalEnergy D edges w margin lam₁ lam₂ (s t) (θ t) ∧
    expVariationalEnergy D edges w margin lam₁ lam₂ (s (t + 1)) (θ (t + 1)) ≤
      expVariationalEnergy D edges w margin lam₁ lam₂ (s (t + 1)) (θ t)

/-- Stationary trajectories satisfy `IsAlternatingDescent`. -/
theorem isAlternatingDescent_const {M : ℕ} {C : Type*} [Fintype C] {d : ℕ}
    (D : Fin M → C × EuclideanSpace ℝ (Fin d))
    (edges : Finset (C × C)) (w : C × C → ℝ)
    (margin lam₁ lam₂ : ℝ)
    (s₀ : C → EuclideanSpace ℝ (Fin d)) (θ₀ : EuclideanSpace ℝ (Fin d)) :
    IsAlternatingDescent D edges w margin lam₁ lam₂ (fun _ ↦ s₀) (fun _ ↦ θ₀) :=
  fun _ ↦ ⟨le_rfl, le_rfl⟩

/-- Energy sequence $E^{(t)} = E[s^{(t)}, G(\theta^{(t)})]$ generated by alternating
optimization. -/
noncomputable def energySeq {M : ℕ} {C : Type*} [Fintype C] {d : ℕ}
    (D : Fin M → C × EuclideanSpace ℝ (Fin d))
    (edges : Finset (C × C)) (w : C × C → ℝ)
    (margin lam₁ lam₂ : ℝ)
    (s : ℕ → C → EuclideanSpace ℝ (Fin d)) (θ : ℕ → EuclideanSpace ℝ (Fin d))
    (t : ℕ) : ℝ :=
  expVariationalEnergy D edges w margin lam₁ lam₂ (s t) (θ t)

/-- **Lemma A.1 (Energy Monotone Decrease, `main.tex:345-371`)**:
The energy sequence $\{E^{(t)}\}_{t=0}^\infty$ generated by alternating optimization satisfies
$E^{(t+1)} \le E^{(t)}$ for all $t \ge 0$. -/
theorem energy_monotone_decrease {M : ℕ} {C : Type*} [Fintype C] {d : ℕ}
    (D : Fin M → C × EuclideanSpace ℝ (Fin d))
    (edges : Finset (C × C)) (w : C × C → ℝ)
    (margin lam₁ lam₂ : ℝ)
    {s : ℕ → C → EuclideanSpace ℝ (Fin d)} {θ : ℕ → EuclideanSpace ℝ (Fin d)}
    (hdesc : IsAlternatingDescent D edges w margin lam₁ lam₂ s θ) (t : ℕ) :
    energySeq D edges w margin lam₁ lam₂ s θ (t + 1) ≤
      energySeq D edges w margin lam₁ lam₂ s θ t := by
  obtain ⟨hs_step, hθ_step⟩ := hdesc t
  exact le_trans hθ_step hs_step

/-- The energy sequence $t \mapsto E^{(t)}$ is antitone (monotonically non-increasing). -/
theorem antitone_energySeq {M : ℕ} {C : Type*} [Fintype C] {d : ℕ}
    (D : Fin M → C × EuclideanSpace ℝ (Fin d))
    (edges : Finset (C × C)) (w : C × C → ℝ)
    (margin lam₁ lam₂ : ℝ)
    {s : ℕ → C → EuclideanSpace ℝ (Fin d)} {θ : ℕ → EuclideanSpace ℝ (Fin d)}
    (hdesc : IsAlternatingDescent D edges w margin lam₁ lam₂ s θ) :
    Antitone (energySeq D edges w margin lam₁ lam₂ s θ) :=
  antitone_nat_of_succ_le (energy_monotone_decrease D edges w margin lam₁ lam₂ hdesc)

/-- Component (1) of Lemma A.2: attachment energy is non-negative for $a_j \ge 0$. -/
theorem attachmentEnergy_nonneg {M : ℕ} {C : Type*} {d : ℕ}
    (D : Fin M → C × EuclideanSpace ℝ (Fin d)) {a : Fin d → ℝ} (ha : ∀ j, 0 ≤ a j)
    (s : C → EuclideanSpace ℝ (Fin d)) :
    0 ≤ attachmentEnergy D a s := by
  rw [attachmentEnergy_def]
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg M))
    (Finset.sum_nonneg fun i _ ↦ riemannianDistSq_nonneg ha _ _)

/-- Component (2) of Lemma A.2: tension energy is non-negative for $a_j \ge 0$ and
$w_{ij} \ge 0$. -/
theorem tensionEnergy_nonneg {C : Type*} {d : ℕ}
    (edges : Finset (C × C)) {w : C × C → ℝ} (hw : ∀ e ∈ edges, 0 ≤ w e)
    {a : Fin d → ℝ} (ha : ∀ j, 0 ≤ a j)
    (s : C → EuclideanSpace ℝ (Fin d)) :
    0 ≤ tensionEnergy edges w a s := by
  rw [tensionEnergy_def]
  exact Finset.sum_nonneg fun e he ↦ mul_nonneg (hw e he) (riemannianDistSq_nonneg ha _ _)

/-- Component (3) of Lemma A.2: repulsion energy is unconditionally non-negative. -/
theorem repulsionEnergy_nonneg {C : Type*} [Fintype C] {d : ℕ}
    (margin : ℝ) (a : Fin d → ℝ) (s : C → EuclideanSpace ℝ (Fin d)) :
    0 ≤ repulsionEnergy margin a s := by
  rw [repulsionEnergy_def]
  exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- **Lemma A.2 (Energy Lower Bound, `main.tex:373-402`)**:
For nonnegative metric weights $a_j \ge 0$, nonnegative semantic edge weights $w_{ij} \ge 0$,
and hyperparameters $\lambda_1, \lambda_2 \ge 0$, the variational energy satisfies
$E[s, G] \ge 0$ for all $(s, G)$. -/
theorem energy_lower_bound {M : ℕ} {C : Type*} [Fintype C] {d : ℕ}
    (D : Fin M → C × EuclideanSpace ℝ (Fin d))
    (edges : Finset (C × C)) {w : C × C → ℝ} (hw : ∀ e ∈ edges, 0 ≤ w e)
    (margin : ℝ) {lam₁ lam₂ : ℝ} (hlam₁ : 0 ≤ lam₁) (hlam₂ : 0 ≤ lam₂)
    {a : Fin d → ℝ} (ha : ∀ j, 0 ≤ a j)
    (s : C → EuclideanSpace ℝ (Fin d)) :
    0 ≤ variationalEnergy D edges w margin lam₁ lam₂ a s := by
  rw [variationalEnergy_def]
  have hatt := attachmentEnergy_nonneg D ha s
  have hten := tensionEnergy_nonneg edges hw ha s
  have hrep := repulsionEnergy_nonneg margin a s
  positivity

/-- Under exponential metric parameterization $a_j = \exp(\theta_j) > 0$, the energy
$E[s, G(\theta)]$ is non-negative for all $(s, \theta)$. -/
theorem expVariationalEnergy_nonneg {M : ℕ} {C : Type*} [Fintype C] {d : ℕ}
    (D : Fin M → C × EuclideanSpace ℝ (Fin d))
    (edges : Finset (C × C)) {w : C × C → ℝ} (hw : ∀ e ∈ edges, 0 ≤ w e)
    (margin : ℝ) {lam₁ lam₂ : ℝ} (hlam₁ : 0 ≤ lam₁) (hlam₂ : 0 ≤ lam₂)
    (s : C → EuclideanSpace ℝ (Fin d)) (θ : EuclideanSpace ℝ (Fin d)) :
    0 ≤ expVariationalEnergy D edges w margin lam₁ lam₂ s θ := by
  rw [expVariationalEnergy_def]
  exact energy_lower_bound D edges hw margin hlam₁ hlam₂
    (fun j ↦ (metricWeights_pos θ j).le) s

/-- **Theorem A.1 (Energy Sequence Convergence, `main.tex:404-417`)**:
The energy sequence $\{E^{(t)}\}_{t=0}^\infty$ generated by the alternating optimization
algorithm converges to a limit $E^* \ge 0$, i.e., $\lim_{t \to \infty} E^{(t)} = E^*$. -/
theorem energy_sequence_convergence {M : ℕ} {C : Type*} [Fintype C] {d : ℕ}
    (D : Fin M → C × EuclideanSpace ℝ (Fin d))
    (edges : Finset (C × C)) {w : C × C → ℝ} (hw : ∀ e ∈ edges, 0 ≤ w e)
    (margin : ℝ) {lam₁ lam₂ : ℝ} (hlam₁ : 0 ≤ lam₁) (hlam₂ : 0 ≤ lam₂)
    {s : ℕ → C → EuclideanSpace ℝ (Fin d)} {θ : ℕ → EuclideanSpace ℝ (Fin d)}
    (hdesc : IsAlternatingDescent D edges w margin lam₁ lam₂ s θ) :
    ∃ E_star : ℝ, 0 ≤ E_star ∧
      Tendsto (energySeq D edges w margin lam₁ lam₂ s θ) atTop (nhds E_star) := by
  set E : ℕ → ℝ := energySeq D edges w margin lam₁ lam₂ s θ
  have hant : Antitone E := antitone_energySeq D edges w margin lam₁ lam₂ hdesc
  have hbdd : BddBelow (Set.range E) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨t, rfl⟩
    exact expVariationalEnergy_nonneg D edges hw margin hlam₁ hlam₂ (s t) (θ t)
  refine ⟨⨅ t, E t, le_ciInf fun t ↦ ?_, tendsto_atTop_ciInf hant hbdd⟩
  exact expVariationalEnergy_nonneg D edges hw margin hlam₁ hlam₂ (s t) (θ t)

/-- Finite-step convergence criterion (Section 4.2, Algorithm 1 line 9): for every threshold
$\epsilon > 0$, there exists $T \in \mathbb{N}$ such that $|E^{(t+1)} - E^{(t)}| < \epsilon$
for all $t \ge T$. -/
theorem exists_step_energy_diff_lt {M : ℕ} {C : Type*} [Fintype C] {d : ℕ}
    (D : Fin M → C × EuclideanSpace ℝ (Fin d))
    (edges : Finset (C × C)) {w : C × C → ℝ} (hw : ∀ e ∈ edges, 0 ≤ w e)
    (margin : ℝ) {lam₁ lam₂ : ℝ} (hlam₁ : 0 ≤ lam₁) (hlam₂ : 0 ≤ lam₂)
    {s : ℕ → C → EuclideanSpace ℝ (Fin d)} {θ : ℕ → EuclideanSpace ℝ (Fin d)}
    (hdesc : IsAlternatingDescent D edges w margin lam₁ lam₂ s θ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ T : ℕ, ∀ t ≥ T,
      |energySeq D edges w margin lam₁ lam₂ s θ (t + 1) -
        energySeq D edges w margin lam₁ lam₂ s θ t| < ε := by
  obtain ⟨E_star, _, hconv⟩ :=
    energy_sequence_convergence D edges hw margin hlam₁ hlam₂ hdesc
  rw [Metric.tendsto_atTop] at hconv
  obtain ⟨T, hT⟩ := hconv (ε / 2) (half_pos hε)
  refine ⟨T, fun t ht ↦ ?_⟩
  have h1 : |energySeq D edges w margin lam₁ lam₂ s θ (t + 1) - E_star| < ε / 2 := by
    simpa [Real.dist_eq] using hT (t + 1) (Nat.le_succ_of_le ht)
  have h2 : |energySeq D edges w margin lam₁ lam₂ s θ t - E_star| < ε / 2 := by
    simpa [Real.dist_eq] using hT t ht
  calc |energySeq D edges w margin lam₁ lam₂ s θ (t + 1) -
          energySeq D edges w margin lam₁ lam₂ s θ t|
      = |(energySeq D edges w margin lam₁ lam₂ s θ (t + 1) - E_star) -
          (energySeq D edges w margin lam₁ lam₂ s θ t - E_star)| := by ring_nf
    _ ≤ |energySeq D edges w margin lam₁ lam₂ s θ (t + 1) - E_star| +
          |energySeq D edges w margin lam₁ lam₂ s θ t - E_star| := abs_sub _ _
    _ < ε / 2 + ε / 2 := add_lt_add h1 h2
    _ = ε := add_halves ε

/-- Stopping step $T \in \mathbb{N}$ of Algorithm 1 (Section 4.2, `main.tex:293-295`, Algorithm 1
lines 4–12): the earliest iteration $t$ at which either $|E^{(t+1)} - E^{(t)}| < \epsilon$ or
the iteration budget $T_{\max} \le t$ is reached. -/
noncomputable def stoppingStep {M : ℕ} {C : Type*} [Fintype C] {d : ℕ}
    (D : Fin M → C × EuclideanSpace ℝ (Fin d))
    (edges : Finset (C × C)) (w : C × C → ℝ)
    (margin lam₁ lam₂ : ℝ)
    (s : ℕ → C → EuclideanSpace ℝ (Fin d)) (θ : ℕ → EuclideanSpace ℝ (Fin d))
    (T_max : ℕ) (eps : ℝ) : ℕ :=
  Nat.find (⟨T_max, Or.inr le_rfl⟩ :
    ∃ t : ℕ, |energySeq D edges w margin lam₁ lam₂ s θ (t + 1) -
      energySeq D edges w margin lam₁ lam₂ s θ t| < eps ∨ T_max ≤ t)

/-- The stopping step `stoppingStep` is bounded by the maximum iteration budget $T_{\max}$
(Section 4.2, Algorithm 1 lines 4–12). -/
theorem stoppingStep_le {M : ℕ} {C : Type*} [Fintype C] {d : ℕ}
    (D : Fin M → C × EuclideanSpace ℝ (Fin d))
    (edges : Finset (C × C)) (w : C × C → ℝ)
    (margin lam₁ lam₂ : ℝ)
    (s : ℕ → C → EuclideanSpace ℝ (Fin d)) (θ : ℕ → EuclideanSpace ℝ (Fin d))
    (T_max : ℕ) (eps : ℝ) :
    stoppingStep D edges w margin lam₁ lam₂ s θ T_max eps ≤ T_max :=
  Nat.find_min' _ (Or.inr le_rfl)

/-- When `stoppingStep` terminates strictly before the iteration budget $T_{\max}$, it
satisfies the Algorithm 1 energy-difference break criterion $|E^{(T+1)} - E^{(T)}| < \epsilon$
(Section 4.2, Algorithm 1 lines 9–11). -/
theorem stoppingStep_spec_of_lt {M : ℕ} {C : Type*} [Fintype C] {d : ℕ}
    (D : Fin M → C × EuclideanSpace ℝ (Fin d))
    (edges : Finset (C × C)) (w : C × C → ℝ)
    (margin lam₁ lam₂ : ℝ)
    (s : ℕ → C → EuclideanSpace ℝ (Fin d)) (θ : ℕ → EuclideanSpace ℝ (Fin d))
    (T_max : ℕ) (eps : ℝ)
    (hlt : stoppingStep D edges w margin lam₁ lam₂ s θ T_max eps < T_max) :
    |energySeq D edges w margin lam₁ lam₂ s θ
        (stoppingStep D edges w margin lam₁ lam₂ s θ T_max eps + 1) -
      energySeq D edges w margin lam₁ lam₂ s θ
        (stoppingStep D edges w margin lam₁ lam₂ s θ T_max eps)| < eps := by
  have hspec :
      |energySeq D edges w margin lam₁ lam₂ s θ
          (stoppingStep D edges w margin lam₁ lam₂ s θ T_max eps + 1) -
        energySeq D edges w margin lam₁ lam₂ s θ
          (stoppingStep D edges w margin lam₁ lam₂ s θ T_max eps)| < eps ∨
        T_max ≤ stoppingStep D edges w margin lam₁ lam₂ s θ T_max eps :=
    Nat.find_spec (⟨T_max, Or.inr le_rfl⟩ :
      ∃ t : ℕ, |energySeq D edges w margin lam₁ lam₂ s θ (t + 1) -
        energySeq D edges w margin lam₁ lam₂ s θ t| < eps ∨ T_max ≤ t)
  exact hspec.resolve_right (not_le.mpr hlt)

/-- For any positive threshold $\epsilon > 0$, alternating descent guarantees an iteration bound
$T_0$ beyond which every budget $T_{\max} > T_0$ triggers early termination
`stoppingStep < T_max` via the energy-difference criterion (Section 4.2, Algorithm 1 lines 9–11). -/
theorem stoppingStep_lt_of_pos {M : ℕ} {C : Type*} [Fintype C] {d : ℕ}
    (D : Fin M → C × EuclideanSpace ℝ (Fin d))
    (edges : Finset (C × C)) {w : C × C → ℝ} (hw : ∀ e ∈ edges, 0 ≤ w e)
    (margin : ℝ) {lam₁ lam₂ : ℝ} (hlam₁ : 0 ≤ lam₁) (hlam₂ : 0 ≤ lam₂)
    {s : ℕ → C → EuclideanSpace ℝ (Fin d)} {θ : ℕ → EuclideanSpace ℝ (Fin d)}
    (hdesc : IsAlternatingDescent D edges w margin lam₁ lam₂ s θ)
    {eps : ℝ} (heps : 0 < eps) :
    ∃ T₀ : ℕ, ∀ T_max : ℕ, T₀ < T_max →
      stoppingStep D edges w margin lam₁ lam₂ s θ T_max eps < T_max := by
  obtain ⟨T₀, hT₀⟩ := exists_step_energy_diff_lt D edges hw margin hlam₁ hlam₂ hdesc heps
  refine ⟨T₀, fun T_max hTmax ↦ ?_⟩
  have hle : stoppingStep D edges w margin lam₁ lam₂ s θ T_max eps ≤ T₀ :=
    Nat.find_min' _ (Or.inl (hT₀ T₀ le_rfl))
  exact lt_of_le_of_lt hle hTmax

/-- Algorithm 1 termination guarantee (Section 4.2, `main.tex:293-295`, Algorithm 1 lines 4–12):
the returned state $(s^{(T)}, G^{(T)})$ at stopping step $T \le T_{\max}$ satisfies
$E^{(T)} \le E^{(0)}$. -/
theorem energy_stoppingStep_le_init {M : ℕ} {C : Type*} [Fintype C] {d : ℕ}
    (D : Fin M → C × EuclideanSpace ℝ (Fin d))
    (edges : Finset (C × C)) (w : C × C → ℝ)
    (margin lam₁ lam₂ : ℝ)
    {s : ℕ → C → EuclideanSpace ℝ (Fin d)} {θ : ℕ → EuclideanSpace ℝ (Fin d)}
    (hdesc : IsAlternatingDescent D edges w margin lam₁ lam₂ s θ)
    (T_max : ℕ) (eps : ℝ) :
    energySeq D edges w margin lam₁ lam₂ s θ
        (stoppingStep D edges w margin lam₁ lam₂ s θ T_max eps) ≤
      energySeq D edges w margin lam₁ lam₂ s θ 0 :=
  antitone_energySeq D edges w margin lam₁ lam₂ hdesc (Nat.zero_le _)

end AlternatingOptimization

/-! ### 2. Voronoi Classification Inference and End-to-End Pipeline (Section 4.3–4.4) -/

section VoronoiInference

/-- Nearest-prototype classification rule
$\hat{c} = \arg\min_{c \in C} d_{G^*}(v_{\mathrm{test}}, s^*(c))$
over a finite nonempty category set $C$ (Section 4.3, Equation (22)). -/
noncomputable def predictClass {C : Type*} [Fintype C] [Nonempty C] {d : ℕ}
    (a : Fin d → ℝ) (s : C → EuclideanSpace ℝ (Fin d))
    (v : EuclideanSpace ℝ (Fin d)) : C :=
  Classical.choose
    (Finset.exists_min_image Finset.univ (fun c ↦ riemannianDist a v (s c)) Finset.univ_nonempty)

/-- The predicted category $\hat{c}$ achieves minimum Riemannian distance among all
prototypes $s^*(c)$. -/
theorem predictClass_le {C : Type*} [Fintype C] [Nonempty C] {d : ℕ}
    (a : Fin d → ℝ) (s : C → EuclideanSpace ℝ (Fin d))
    (v : EuclideanSpace ℝ (Fin d)) (c : C) :
    riemannianDist a v (s (predictClass a s v)) ≤ riemannianDist a v (s c) :=
  (Classical.choose_spec
    (Finset.exists_min_image Finset.univ (fun c ↦ riemannianDist a v (s c))
      Finset.univ_nonempty)).2 c (Finset.mem_univ c)

/-- Voronoi cell equivalence (Section 4.3): a feature vector $v$ belongs to the Voronoi cell
`Metric.voronoiCell` of prototype $s^*(c_0)$ in the weighted Riemannian metric space
`FiberRiemannianSpace a ha` if and only if $c_0$ minimizes $d_G(v, s^*(c))$ over all $c \in C$. -/
theorem mem_voronoiCell_iff_min_riemannianDist {C : Type*} {d : ℕ}
    {a : Fin d → ℝ} (ha : ∀ i, 0 < a i)
    (s : C → EuclideanSpace ℝ (Fin d)) (c₀ : C) (v : EuclideanSpace ℝ (Fin d)) :
    (TauCeti.WithMetric.toWithMetric (diagonalRiemannianMetric a ha) v :
        FiberRiemannianSpace a ha) ∈
      Metric.voronoiCell
        (Set.range fun c : C ↦
          (TauCeti.WithMetric.toWithMetric (diagonalRiemannianMetric a ha) (s c) :
            FiberRiemannianSpace a ha))
        (TauCeti.WithMetric.toWithMetric (diagonalRiemannianMetric a ha) (s c₀)) ↔
      ∀ c : C, riemannianDist a v (s c₀) ≤ riemannianDist a v (s c) := by
  rw [Metric.mem_voronoiCell_iff]
  simp only [Set.mem_range, forall_exists_index, forall_apply_eq_imp_iff,
    dist_fiberRiemannianSpace_eq]

/-- Every test feature vector $v$ lies in the Voronoi cell of its predicted prototype
$s^*(\hat{c})$. -/
theorem predictClass_mem_voronoiCell {C : Type*} [Fintype C] [Nonempty C] {d : ℕ}
    {a : Fin d → ℝ} (ha : ∀ i, 0 < a i)
    (s : C → EuclideanSpace ℝ (Fin d)) (v : EuclideanSpace ℝ (Fin d)) :
    (TauCeti.WithMetric.toWithMetric (diagonalRiemannianMetric a ha) v :
        FiberRiemannianSpace a ha) ∈
      Metric.voronoiCell
        (Set.range fun c : C ↦
          (TauCeti.WithMetric.toWithMetric (diagonalRiemannianMetric a ha) (s c) :
            FiberRiemannianSpace a ha))
        (TauCeti.WithMetric.toWithMetric (diagonalRiemannianMetric a ha)
          (s (predictClass a s v))) :=
  (mem_voronoiCell_iff_min_riemannianDist ha s (predictClass a s v) v).mpr
    (predictClass_le a s v)

/-- Each prototype's Voronoi decision region in the weighted Riemannian feature space is closed
(Section 4.3, `main.tex:304`). -/
theorem isClosed_prototype_voronoiCell {C : Type*} {d : ℕ}
    {a : Fin d → ℝ} (ha : ∀ i, 0 < a i)
    (s : C → EuclideanSpace ℝ (Fin d)) (c : C) :
    IsClosed
      (Metric.voronoiCell
        (Set.range fun c' : C ↦
          (TauCeti.WithMetric.toWithMetric (diagonalRiemannianMetric a ha) (s c') :
            FiberRiemannianSpace a ha))
        (TauCeti.WithMetric.toWithMetric (diagonalRiemannianMetric a ha) (s c))) :=
  Metric.isClosed_voronoiCell _ _

/-- Open Voronoi cells (strict nearest-prototype decision regions) of distinct prototypes
$s^*(c_1) \neq s^*(c_2)$ are pairwise disjoint (Section 4.3, `main.tex:304`). -/
theorem disjoint_prototype_openVoronoiCell {C : Type*} {d : ℕ}
    {a : Fin d → ℝ} (ha : ∀ i, 0 < a i)
    (s : C → EuclideanSpace ℝ (Fin d)) {c₁ c₂ : C} (hne : s c₁ ≠ s c₂) :
    Disjoint
      (Metric.openVoronoiCell
        (Set.range fun c' : C ↦
          (TauCeti.WithMetric.toWithMetric (diagonalRiemannianMetric a ha) (s c') :
            FiberRiemannianSpace a ha))
        (TauCeti.WithMetric.toWithMetric (diagonalRiemannianMetric a ha) (s c₁)))
      (Metric.openVoronoiCell
        (Set.range fun c' : C ↦
          (TauCeti.WithMetric.toWithMetric (diagonalRiemannianMetric a ha) (s c') :
            FiberRiemannianSpace a ha))
        (TauCeti.WithMetric.toWithMetric (diagonalRiemannianMetric a ha) (s c₂))) := by
  refine Metric.disjoint_openVoronoiCell ⟨c₁, rfl⟩ ⟨c₂, rfl⟩ ?_
  intro h
  have h' := congrArg TauCeti.WithMetric.ofWithMetric h
  rw [TauCeti.WithMetric.ofWithMetric_toWithMetric,
    TauCeti.WithMetric.ofWithMetric_toWithMetric] at h'
  exact hne h'

/-- The Voronoi cells of the learned prototypes $\{s^*(c) : c \in C\}$ partition/cover the
entire Riemannian feature space $\mathbb{R}^d$ (Section 4.3). -/
theorem iUnion_prototype_voronoiCell {C : Type*} [Finite C] [Nonempty C] {d : ℕ}
    {a : Fin d → ℝ} (ha : ∀ i, 0 < a i) (s : C → EuclideanSpace ℝ (Fin d)) :
    (⋃ c : C,
        Metric.voronoiCell
          (Set.range fun c' : C ↦
            (TauCeti.WithMetric.toWithMetric (diagonalRiemannianMetric a ha) (s c') :
              FiberRiemannianSpace a ha))
          (TauCeti.WithMetric.toWithMetric (diagonalRiemannianMetric a ha) (s c))) =
      Set.univ := by
  have hunion := Metric.iUnion_voronoiCell_of_finite
    (Set.finite_range fun c' : C ↦
      (TauCeti.WithMetric.toWithMetric (diagonalRiemannianMetric a ha) (s c') :
        FiberRiemannianSpace a ha))
    (Set.range_nonempty _)
  simpa [Set.biUnion_range] using hunion

/-- End-to-end FiberNet test inference (Algorithm 1, line 13): extract wavelet features
$v_{\mathrm{test}} = \Phi(s_{\mathrm{test}})$ and assign the nearest category prototype under
$G^* = \mathrm{diag}(\exp(\theta^*))$. -/
noncomputable def classifyTestSignal {Sig C : Type*} [Fintype C] [Nonempty C] {d : ℕ}
    (Φ : Sig → EuclideanSpace ℝ (Fin d))
    (s_star : C → EuclideanSpace ℝ (Fin d)) (θ_star : EuclideanSpace ℝ (Fin d))
    (sig_test : Sig) : C :=
  predictClass (metricWeights θ_star) s_star (Φ sig_test)

/-- Joint non-vacuity theorem: instantiates a concrete 2-class, 2-dimensional FiberNet model
with distinct samples, positive semantic edge weight, and positive margin, witnessing
`IsAlternatingInit`, `energy_sequence_convergence`, `predictClass_mem_voronoiCell`,
`disjoint_prototype_openVoronoiCell`, and positive definiteness of $G(\theta^{(0)})$ jointly
on non-degenerate domain objects. -/
theorem joint_model_nonvacuity :
    let v₀ : EuclideanSpace ℝ (Fin 2) := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![1, 0]
    let v₁ : EuclideanSpace ℝ (Fin 2) := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![0, 2]
    let D : Fin 2 → Fin 2 × EuclideanSpace ℝ (Fin 2) := ![(0, v₀), (1, v₁)]
    let edges : Finset (Fin 2 × Fin 2) := {(0, 1)}
    let w : Fin 2 × Fin 2 → ℝ := fun _ ↦ 1
    let s : ℕ → Fin 2 → EuclideanSpace ℝ (Fin 2) := fun _ ↦ ![v₀, v₁]
    let θ : ℕ → EuclideanSpace ℝ (Fin 2) := fun _ ↦ 0
    IsAlternatingInit D s θ ∧
    (∃ E_star : ℝ, 0 ≤ E_star ∧
      Tendsto (energySeq D edges w 1 0.5 0.25 s θ) atTop (nhds E_star)) ∧
    (TauCeti.WithMetric.toWithMetric
      (diagonalRiemannianMetric (metricWeights (θ 0)) (metricWeights_pos (θ 0))) v₀ :
        FiberRiemannianSpace (metricWeights (θ 0)) (metricWeights_pos (θ 0))) ∈
      Metric.voronoiCell
        (Set.range fun c : Fin 2 ↦
          (TauCeti.WithMetric.toWithMetric
            (diagonalRiemannianMetric (metricWeights (θ 0)) (metricWeights_pos (θ 0))) (s 0 c) :
              FiberRiemannianSpace (metricWeights (θ 0)) (metricWeights_pos (θ 0))))
        (TauCeti.WithMetric.toWithMetric
          (diagonalRiemannianMetric (metricWeights (θ 0)) (metricWeights_pos (θ 0)))
          (s 0 (predictClass (metricWeights (θ 0)) (s 0) v₀))) ∧
    Disjoint
      (Metric.openVoronoiCell
        (Set.range fun c : Fin 2 ↦
          (TauCeti.WithMetric.toWithMetric
            (diagonalRiemannianMetric (metricWeights (θ 0)) (metricWeights_pos (θ 0))) (s 0 c) :
              FiberRiemannianSpace (metricWeights (θ 0)) (metricWeights_pos (θ 0))))
        (TauCeti.WithMetric.toWithMetric
          (diagonalRiemannianMetric (metricWeights (θ 0)) (metricWeights_pos (θ 0))) (s 0 0)))
      (Metric.openVoronoiCell
        (Set.range fun c : Fin 2 ↦
          (TauCeti.WithMetric.toWithMetric
            (diagonalRiemannianMetric (metricWeights (θ 0)) (metricWeights_pos (θ 0))) (s 0 c) :
              FiberRiemannianSpace (metricWeights (θ 0)) (metricWeights_pos (θ 0))))
        (TauCeti.WithMetric.toWithMetric
          (diagonalRiemannianMetric (metricWeights (θ 0)) (metricWeights_pos (θ 0))) (s 0 1))) ∧
    (metricTensor (metricWeights (θ 0))).PosDef := by
  intro v₀ v₁ D edges w s θ
  have hinit : IsAlternatingInit D s θ := by
    refine ⟨?_, rfl⟩
    ext c
    fin_cases c
    · have hcls : classIndices D 0 = {0} := by ext i; fin_cases i <;> simp [D]
      simp [initPrototype_def, hcls, s, D]
    · have hcls : classIndices D 1 = {1} := by ext i; fin_cases i <;> simp [D]
      simp [initPrototype_def, hcls, s, D]
  have hne : s 0 0 ≠ s 0 1 := by
    intro heq
    have h0 : (s 0 0).ofLp 0 = (s 0 1).ofLp 0 := congrArg (fun u ↦ u.ofLp 0) heq
    change (1 : ℝ) = 0 at h0
    exact one_ne_zero h0
  refine ⟨hinit, ?_, predictClass_mem_voronoiCell (metricWeights_pos (θ 0)) (s 0) v₀,
    disjoint_prototype_openVoronoiCell (metricWeights_pos (θ 0)) (s 0) hne,
    metricTensor_metricWeights_posDef (θ 0)⟩
  exact energy_sequence_convergence D edges
    (fun _ _ ↦ zero_le_one) 1 (by norm_num) (by norm_num)
    (isAlternatingDescent_const D edges w 1 0.5 0.25 ![v₀, v₁] 0)

end VoronoiInference

end Papers.arxiv_2512_01151
