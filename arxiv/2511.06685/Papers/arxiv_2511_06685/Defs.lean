module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Su Jia, Peter Frazier, Nathan Kallus,
   Christina Lee Yu, "Experimentation Under Non-stationary Interference", arXiv:2511.06685 (v1),
   https://arxiv.org/abs/2511.06685. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: mathematical
   statements and proofs formalized in Lean 4; no endorsement by the original authors is implied.
   See README.md.
-/

public import PaperLib.Probability.Coupling.DoeblinMinorization
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Probability.Distributions.Bernoulli

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-!
# Experimentation Under Non-stationary Interference: Markovian Interference Model

Foundational mathematical carriers, spatio-temporal interference neighborhoods, non-stationary
individual Markov reward dynamics, canonical trajectory and joint probability spaces, rapid-mixing
contraction, and the global average treatment effect for Su Jia, Peter Frazier, Nathan Kallus, and
Christina Lee Yu, *"Experimentation Under Non-stationary Interference"* (`arXiv:2511.06685v1`).

## Main declarations

* `Papers.arxiv_2511_06685.TreatmentMatrix`, `Papers.arxiv_2511_06685.allTreatmentMatrix`,
  `Papers.arxiv_2511_06685.neighborhood`, `Papers.arxiv_2511_06685.timeWindow`,
  `Papers.arxiv_2511_06685.stNeighborhood`, `Papers.arxiv_2511_06685.localTreatment`:
  treatment matrices and closed spatial / truncated spatio-temporal neighborhoods
  $\mathcal{N}_t(i), \mathcal{N}^r(i, t)$.
* `Papers.arxiv_2511_06685.InterferenceModel`, `Papers.arxiv_2511_06685.SampleSpace`,
  `Papers.arxiv_2511_06685.InterferenceModel.unitPrefixMeasure`,
  `Papers.arxiv_2511_06685.InterferenceModel.unitTrajMeasure`,
  `Papers.arxiv_2511_06685.InterferenceModel.unitTransitionFromTo`,
  `Papers.arxiv_2511_06685.InterferenceModel.condTrajMeasure`,
  `Papers.arxiv_2511_06685.InterferenceModel.condNoiseMeasure`,
  `Papers.arxiv_2511_06685.InterferenceModel.condSampleKernel`,
  `Papers.arxiv_2511_06685.InterferenceModel.jointMeasure`,
  `Papers.arxiv_2511_06685.InterferenceModel.outcome`: non-stationary interference Markov reward
  model and canonical joint probability space via iterated kernel composition-products.
* `Papers.arxiv_2511_06685.InterferenceModel.IsRapidMixing`,
  `Papers.arxiv_2511_06685.InterferenceModel.ate`: homogeneous total-variation contraction
  condition and global average treatment effect $\mathrm{ATE}(f)$.

## Source correspondence

* `_main.tex` (`arXiv:2511.06685v1`):
  - Section 2
    & Definition 2.2: `TreatmentMatrix`, `allTreatmentMatrix`, `neighborhood`, `localTreatment`,
    `InterferenceModel`, `SampleSpace`, `InterferenceModel.unitPrefixMeasure`,
    `InterferenceModel.unitTrajMeasure`, `InterferenceModel.unitTransitionFromTo`,
    `InterferenceModel.jointMeasure`, `InterferenceModel.outcome`,
    `InterferenceModel.integral_outcome_dirac`, `InterferenceModel.IsRapidMixing`,
    `InterferenceModel.ate`.
  - Section 3.1 (Definition *"Spatio-temporal Neighborhood"*): `timeWindow`, `stNeighborhood`.

## Formalization Notes

In `_main.tex` (`\label{assu:rapid_mixing}`, lines 180--188), the
single-step rapid-mixing display writes an unhalved $L^1$ factor
$d_{\mathrm{TV}}(f P, f' P) = \frac{1}{2}\|f P - f' P\|_1 \le
e^{-1 / t_{\mathrm{mix}}} \|f - f'\|_1$ on the right-hand side, whereas every multi-step
application in the source (`\label{prop:TVdecay}`, line 867; `\label{lem:cov_states}`, line 1051)
iterates homogeneous contraction $d_{\mathrm{TV}}(f P, f' P) \le e^{-1 / t_{\mathrm{mix}}}
d_{\mathrm{TV}}(f, f')$.
`InterferenceModel.IsRapidMixing` formalizes homogeneous total-variation contraction via `tvDist`;
see `README.md#formalization-notes` and `exists_rapidMixing_unhalved_l1_counterexample` in
`Papers/arxiv_2511_06685/Counterexamples.lean`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Finset

namespace Papers.arxiv_2511_06685

/-! ### Section 1: Interference Graphs and Spatio-Temporal Neighborhoods -/

/-- Binary treatment assignment matrix $W \in \{0, 1\}^{N \times T}$ over $N$ individuals and $T$
rounds. -/
abbrev TreatmentMatrix (N T : ℕ) : Type := Fin N → Fin T → Bool

/-- Constant treatment assignment matrix assigning arm `a` to all individuals at all rounds. -/
def allTreatmentMatrix (N T : ℕ) (a : Bool) : TreatmentMatrix N T := fun _ _ ↦ a

theorem allTreatmentMatrix_def (N T : ℕ) (a : Bool) : allTreatmentMatrix N T a = fun _ _ ↦ a := rfl

@[simp, grind =] theorem allTreatmentMatrix_apply (N T : ℕ) (a : Bool) (i : Fin N) (t : Fin T) :
    allTreatmentMatrix N T a i t = a := rfl

/-- Closed spatial neighborhood $\mathcal{N}_t(i) = \{i\} \cup \{j : (i, j) \in E_t\}$. -/
def neighborhood {N T : ℕ} (G : Fin T → SimpleGraph (Fin N)) (t : Fin T) (i : Fin N) :
    Finset (Fin N) := by classical exact insert i ((G t).neighborFinset i)

/-- Underlying set characterization of `neighborhood G t i`. -/
theorem coe_neighborhood {N T : ℕ} (G : Fin T → SimpleGraph (Fin N)) (t : Fin T) (i : Fin N) :
    (neighborhood G t i : Set (Fin N)) = {j | j = i ∨ (G t).Adj i j} := by
  classical ext j; simp [neighborhood]

@[simp, grind =] theorem mem_neighborhood_iff {N T : ℕ} {G : Fin T → SimpleGraph (Fin N)}
    {t : Fin T} {i j : Fin N} : j ∈ neighborhood G t i ↔ j = i ∨ (G t).Adj i j := by
  rw [← Finset.mem_coe, coe_neighborhood]; rfl

/-- Every individual belongs to its own closed spatial neighborhood $\mathcal{N}_t(i)$. -/
theorem mem_neighborhood_self {N T : ℕ} (G : Fin T → SimpleGraph (Fin N)) (t : Fin T)
    (i : Fin N) : i ∈ neighborhood G t i := mem_neighborhood_iff.mpr (Or.inl rfl)

/-- Closed spatial neighborhood membership is symmetric because each `G t` is undirected. -/
theorem mem_neighborhood_comm {N T : ℕ} {G : Fin T → SimpleGraph (Fin N)} {t : Fin T}
    {i j : Fin N} : j ∈ neighborhood G t i ↔ i ∈ neighborhood G t j := by
  rw [mem_neighborhood_iff, mem_neighborhood_iff, eq_comm, SimpleGraph.adj_comm]

/-- Discrete backward time window $[t - r, t] \cap \{0, \dots, T - 1\}$ (clamping at `0`). -/
def timeWindow {T : ℕ} (r : ℕ) (t : Fin T) : Finset (Fin T) :=
  univ.filter fun τ ↦ t.val - r ≤ τ.val ∧ τ.val ≤ t.val

theorem timeWindow_def {T : ℕ} (r : ℕ) (t : Fin T) :
    timeWindow r t = univ.filter fun τ ↦ t.val - r ≤ τ.val ∧ τ.val ≤ t.val := rfl

@[simp, grind =] theorem mem_timeWindow_iff {T : ℕ} {r : ℕ} {t τ : Fin T} :
    τ ∈ timeWindow r t ↔ t.val - r ≤ τ.val ∧ τ.val ≤ t.val := by simp [timeWindow]

/-- Every round `t` belongs to its own backward time window `timeWindow r t`. -/
theorem self_mem_timeWindow {T : ℕ} (r : ℕ) (t : Fin T) : t ∈ timeWindow r t :=
  mem_timeWindow_iff.mpr ⟨Nat.sub_le _ _, le_rfl⟩

/-- `timeWindow r t` is monotone in the truncation radius `r`. -/
theorem timeWindow_mono {T : ℕ} {r₁ r₂ : ℕ} (hr : r₁ ≤ r₂) (t : Fin T) :
    timeWindow r₁ t ⊆ timeWindow r₂ t := fun _ hτ ↦ by
  rw [mem_timeWindow_iff] at hτ ⊢; exact ⟨(Nat.sub_le_sub_left hr t.val).trans hτ.1, hτ.2⟩

/-- Truncated spatio-temporal neighborhood
$\mathcal{N}^r(i, t) = \bigcup_{\tau = t - r}^t (\mathcal{N}_\tau(i) \times \{\tau\})$. -/
def stNeighborhood {N T : ℕ} (G : Fin T → SimpleGraph (Fin N)) (r : ℕ) (i : Fin N) (t : Fin T) :
    Finset (Fin N × Fin T) := (timeWindow r t).biUnion fun τ ↦
      (neighborhood G τ i).map ⟨fun j ↦ (j, τ), fun _ _ h ↦ (Prod.ext_iff.mp h).1⟩

theorem stNeighborhood_def {N T : ℕ} (G : Fin T → SimpleGraph (Fin N)) (r : ℕ) (i : Fin N)
    (t : Fin T) : stNeighborhood G r i t = (timeWindow r t).biUnion fun τ ↦
      (neighborhood G τ i).map ⟨fun j ↦ (j, τ), fun _ _ h ↦ (Prod.ext_iff.mp h).1⟩ := rfl

@[simp, grind =] theorem mem_stNeighborhood_iff {N T : ℕ} {G : Fin T → SimpleGraph (Fin N)}
    {r : ℕ} {i : Fin N} {t : Fin T} {p : Fin N × Fin T} :
    p ∈ stNeighborhood G r i t ↔
      t.val - r ≤ p.2.val ∧ p.2.val ≤ t.val ∧ p.1 ∈ neighborhood G p.2 i := by
  rcases p with ⟨j, τ⟩; simp only [stNeighborhood, mem_biUnion, mem_timeWindow_iff, mem_map]
  exact ⟨fun ⟨_, hτ', _, hj', hEq⟩ ↦ by cases hEq; exact ⟨hτ'.1, hτ'.2, hj'⟩,
    fun ⟨h1, h2, hj⟩ ↦ ⟨τ, ⟨h1, h2⟩, j, hj, rfl⟩⟩

/-- Every space-time point `(i, t)` belongs to its own truncated spatio-temporal neighborhood. -/
theorem self_mem_stNeighborhood {N T : ℕ} (G : Fin T → SimpleGraph (Fin N)) (r : ℕ)
    (i : Fin N) (t : Fin T) : (i, t) ∈ stNeighborhood G r i t :=
  mem_stNeighborhood_iff.mpr ⟨Nat.sub_le _ _, le_rfl, mem_neighborhood_self G t i⟩

/-- Spatio-temporal neighborhoods grow monotonically with the truncation radius `r`. -/
theorem stNeighborhood_mono {N T : ℕ} (G : Fin T → SimpleGraph (Fin N)) {r₁ r₂ : ℕ}
    (hr : r₁ ≤ r₂) (i : Fin N) (t : Fin T) :
    stNeighborhood G r₁ i t ⊆ stNeighborhood G r₂ i t := fun _ hp ↦ by
  rw [mem_stNeighborhood_iff] at hp ⊢
  exact ⟨(Nat.sub_le_sub_left hr t.val).trans hp.1, hp.2.1, hp.2.2⟩

/-- Restriction $w_{\mathcal{N}_t(i), t}$ of `w` to `neighborhood G t i` at round `t`. -/
def localTreatment {N T : ℕ} (G : Fin T → SimpleGraph (Fin N)) (w : TreatmentMatrix N T)
    (t : Fin T) (i : Fin N) : neighborhood G t i → Bool := fun j ↦ w j.1 t

theorem localTreatment_def {N T : ℕ} (G : Fin T → SimpleGraph (Fin N)) (w : TreatmentMatrix N T)
    (t : Fin T) (i : Fin N) : localTreatment G w t i = fun j ↦ w j.1 t := rfl

@[simp, grind =] theorem localTreatment_apply {N T : ℕ} (G : Fin T → SimpleGraph (Fin N))
    (w : TreatmentMatrix N T) (t : Fin T) (i : Fin N) (j : neighborhood G t i) :
    localTreatment G w t i j = w j.1 t := rfl

/-- Congruence of `localTreatment` when two treatment matrices agree on `neighborhood G t i`. -/
theorem localTreatment_congr {N T : ℕ} {G : Fin T → SimpleGraph (Fin N)}
    {w₁ w₂ : TreatmentMatrix N T} {t : Fin T} {i : Fin N}
    (h : ∀ j ∈ neighborhood G t i, w₁ j t = w₂ j t) :
    localTreatment G w₁ t i = localTreatment G w₂ t i := by ext ⟨j, hj⟩; exact h j hj

/-! ### Section 2: Non-Stationary Interference MDP & Canonical Joint Probability Space -/

/-- A non-stationary spatio-temporal interference Markov reward model over `N` individuals, `T`
rounds, and state space `S`. -/
structure InterferenceModel (N T : ℕ) (S : Type*) [MeasurableSpace S] where
  /-- Sequence of undirected interference graphs $G_t = ([N], E_t)$ across rounds $t \in [T]$. -/
  graph : Fin T → SimpleGraph (Fin N)
  /-- Individual Markov transition kernel $P_{it}^u(s, \cdot)$ given local treatment `u`. -/
  transition : (i : Fin N) → (t : Fin T) → (neighborhood graph t i → Bool) → Kernel S S
  /-- Every state transition kernel $P_{it}^u$ is a Markov kernel. -/
  isMarkov_transition : ∀ i t u, IsMarkovKernel (transition i t u)
  /-- Mean outcome function $\mu_{it} : S \times \{0, 1\}^{\mathcal{N}_t(i)} \to [0, 1]$. -/
  outcomeMean : (i : Fin N) → (t : Fin T) → S → (neighborhood graph t i → Bool) → ℝ
  /-- Measurability of $\mu_{it}(\cdot, u)$ in the state argument for each fixed `u`. -/
  measurable_outcomeMean : ∀ i t u, Measurable fun s ↦ outcomeMean i t s u
  /-- Boundedness of the mean outcome function $\mu_{it}(s, u) \in [0, 1]$. -/
  outcomeMean_mem_Icc : ∀ i t s u, outcomeMean i t s u ∈ Set.Icc (0 : ℝ) 1
  /-- Marginal law of the exogenous noise $\varepsilon_{it}$ for individual `i` at round `t`. -/
  noiseLaw : (i : Fin N) → (t : Fin T) → Measure ℝ
  /-- Every exogenous noise law is a probability measure on `ℝ`. -/
  isProb_noiseLaw : ∀ i t, IsProbabilityMeasure (noiseLaw i t)
  /-- Uniform upper bound $\sigma^2 \ge 0$ on the variance of the exogenous noise variables. -/
  noiseVarBound : ℝ
  /-- Nonnegativity of the exogenous noise variance bound $\sigma^2 \ge 0$. -/
  noiseVarBound_nonneg : 0 ≤ noiseVarBound
  /-- Square-integrability of the exogenous noise law for each `(i, t)`. -/
  memLp_noiseLaw : ∀ i t, MemLp id 2 (noiseLaw i t)
  /-- Zero-mean condition $\mathbb{E}[\varepsilon_{it}] = 0$ for each exogenous noise variable. -/
  integral_noiseLaw_eq_zero : ∀ i t, ∫ x, x ∂(noiseLaw i t) = 0
  /-- Uniform variance bound $\mathrm{Var}(\varepsilon_{it}) \le \sigma^2$. -/
  variance_noiseLaw_le : ∀ i t, variance id (noiseLaw i t) ≤ noiseVarBound

attribute [instance] InterferenceModel.isMarkov_transition InterferenceModel.isProb_noiseLaw

/-- Canonical joint sample space carrying $(W, S, \varepsilon)$. -/
abbrev SampleSpace (N T : ℕ) (S : Type*) : Type _ :=
  TreatmentMatrix N T × (Fin N → Fin (T + 1) → S) × (Fin N → Fin T → ℝ)

section TrajectoryConstruction

variable {N T : ℕ}

/-- Measurable equivalence $((Fin (k + 1) \to S) \times S) \simeq^m (Fin (k + 2) \to S)$ via
`Fin.snoc`. -/
def snocMeasurableEquiv (k : ℕ) (S : Type*) [MeasurableSpace S] :
    ((Fin (k + 1) → S) × S) ≃ᵐ (Fin (k + 2) → S) where
  toEquiv :=
    { toFun := fun p ↦ Fin.snoc p.1 p.2
      invFun := fun x ↦ (Fin.init x, x (Fin.last (k + 1)))
      left_inv := fun p ↦ by simp
      right_inv := fun x ↦ by simp }
  measurable_toFun := by
    refine measurable_pi_iff.mpr fun j ↦ Fin.lastCases ?_ (fun j₀ ↦ ?_) j
    · change Measurable (fun p : (Fin (k + 1) → S) × S ↦
        @Fin.snoc (k + 1) (fun _ ↦ S) p.1 p.2 (Fin.last (k + 1)))
      simpa only [Fin.snoc_last] using measurable_snd
    · change Measurable (fun p : (Fin (k + 1) → S) × S ↦
        @Fin.snoc (k + 1) (fun _ ↦ S) p.1 p.2 j₀.castSucc)
      simpa only [Fin.snoc_castSucc, Function.comp_def] using
        (measurable_pi_apply j₀).comp measurable_fst
  measurable_invFun :=
    (measurable_pi_iff.mpr fun j ↦ measurable_pi_apply j.castSucc).prodMk
      (measurable_pi_apply (Fin.last (k + 1)))

variable {S : Type*} [MeasurableSpace S]

@[simp, grind =] theorem snocMeasurableEquiv_apply (k : ℕ) (p : (Fin (k + 1) → S) × S) :
    snocMeasurableEquiv k S p = Fin.snoc p.1 p.2 := rfl

@[simp, grind =] theorem snocMeasurableEquiv_symm_apply (k : ℕ) (x : Fin (k + 2) → S) :
    (snocMeasurableEquiv k S).symm x = (Fin.init x, x (Fin.last (k + 1))) := rfl

/-- Single-step transition kernel from prefix `(s_0, ..., s_k)` to `s_{k + 1}` under `w`. -/
def InterferenceModel.stepKernel (M : InterferenceModel N T S) (w : TreatmentMatrix N T)
    (i : Fin N) (k : ℕ) : Kernel (Fin (k + 1) → S) S :=
  if hk : k < T then
    (M.transition i ⟨k, hk⟩ (localTreatment M.graph w ⟨k, hk⟩ i)).comap
      (fun x : Fin (k + 1) → S ↦ x (Fin.last k)) (measurable_pi_apply (Fin.last k))
  else Kernel.id.comap (fun x : Fin (k + 1) → S ↦ x (Fin.last k)) (measurable_pi_apply (Fin.last k))
theorem InterferenceModel.stepKernel_def (M : InterferenceModel N T S) (w : TreatmentMatrix N T)
    (i : Fin N) (k : ℕ) : M.stepKernel w i k = if hk : k < T then
      (M.transition i ⟨k, hk⟩ (localTreatment M.graph w ⟨k, hk⟩ i)).comap
        (fun x : Fin (k + 1) → S ↦ x (Fin.last k)) (measurable_pi_apply (Fin.last k))
    else Kernel.id.comap (fun x : Fin (k + 1) → S ↦ x (Fin.last k))
      (measurable_pi_apply (Fin.last k)) := rfl
@[simp] theorem InterferenceModel.stepKernel_apply_of_lt (M : InterferenceModel N T S)
    (w : TreatmentMatrix N T) (i : Fin N) {k : ℕ} (hk : k < T) (x : Fin (k + 1) → S) :
    M.stepKernel w i k x =
      M.transition i ⟨k, hk⟩ (localTreatment M.graph w ⟨k, hk⟩ i) (x (Fin.last k)) := by
  simp [InterferenceModel.stepKernel, hk]

/-- `M.stepKernel w i k` is a Markov kernel for all `w`, `i`, and `k`. -/
instance InterferenceModel.instIsMarkovKernelStepKernel (M : InterferenceModel N T S)
    (w : TreatmentMatrix N T) (i : Fin N) (k : ℕ) : IsMarkovKernel (M.stepKernel w i k) := by
  unfold InterferenceModel.stepKernel; split_ifs <;> infer_instance

/-- Prefix trajectory distribution of `(S_{i, 0}, ..., S_{i, k})` on `Fin (k + 1) → S`. -/
def InterferenceModel.unitPrefixMeasure (M : InterferenceModel N T S) (f : Measure S)
    (w : TreatmentMatrix N T) (i : Fin N) : (k : ℕ) → Measure (Fin (k + 1) → S)
  | 0 => f.map (fun s (_ : Fin 1) ↦ s)
  | k + 1 => ((M.unitPrefixMeasure f w i k) ⊗ₘ (M.stepKernel w i k)).map (snocMeasurableEquiv k S)
@[simp] theorem InterferenceModel.unitPrefixMeasure_zero (M : InterferenceModel N T S)
    (f : Measure S) (w : TreatmentMatrix N T) (i : Fin N) :
    M.unitPrefixMeasure f w i 0 = f.map (fun s (_ : Fin 1) ↦ s) := rfl
@[simp] theorem InterferenceModel.unitPrefixMeasure_succ (M : InterferenceModel N T S)
    (f : Measure S) (w : TreatmentMatrix N T) (i : Fin N) (k : ℕ) :
    M.unitPrefixMeasure f w i (k + 1) =
      ((M.unitPrefixMeasure f w i k) ⊗ₘ (M.stepKernel w i k)).map (snocMeasurableEquiv k S) := rfl

/-- When `f` is a probability measure, every `M.unitPrefixMeasure f w i k` is a probability
measure. -/
instance InterferenceModel.instIsProbabilityMeasureUnitPrefixMeasure
    (M : InterferenceModel N T S) (f : Measure S) [IsProbabilityMeasure f]
    (w : TreatmentMatrix N T) (i : Fin N) (k : ℕ) :
    IsProbabilityMeasure (M.unitPrefixMeasure f w i k) := by
  induction k with
  | zero => rw [InterferenceModel.unitPrefixMeasure_zero]; infer_instance
  | succ _ _ => rw [InterferenceModel.unitPrefixMeasure_succ]; infer_instance

/-- Projecting a length-`(k + 2)` trajectory prefix via `Fin.init` recovers the length-`(k + 1)`
prefix law. -/
theorem InterferenceModel.map_init_unitPrefixMeasure_succ (M : InterferenceModel N T S)
    (f : Measure S) [IsProbabilityMeasure f] (w : TreatmentMatrix N T) (i : Fin N) (k : ℕ) :
    (M.unitPrefixMeasure f w i (k + 1)).map Fin.init = M.unitPrefixMeasure f w i k := by
  have hmeas_init : Measurable (Fin.init : (Fin (k + 2) → S) → (Fin (k + 1) → S)) :=
    measurable_pi_iff.mpr fun j ↦ measurable_pi_apply j.castSucc
  rw [InterferenceModel.unitPrefixMeasure_succ,
    Measure.map_map hmeas_init (snocMeasurableEquiv k S).measurable]
  have hcomp : (Fin.init : (Fin (k + 2) → S) → (Fin (k + 1) → S)) ∘ snocMeasurableEquiv k S =
      Prod.fst := by ext ⟨_, _⟩ _; simp
  rw [hcomp, ← Measure.fst, Measure.fst_compProd]

/-- Full horizon trajectory law of `(S_{i, 0}, ..., S_{i, T})` for individual `i`. -/
def InterferenceModel.unitTrajMeasure (M : InterferenceModel N T S) (f : Measure S)
    (w : TreatmentMatrix N T) (i : Fin N) : Measure (Fin (T + 1) → S) :=
  M.unitPrefixMeasure f w i T

theorem InterferenceModel.unitTrajMeasure_def (M : InterferenceModel N T S) (f : Measure S)
    (w : TreatmentMatrix N T) (i : Fin N) :
    M.unitTrajMeasure f w i = M.unitPrefixMeasure f w i T := rfl

/-- `M.unitTrajMeasure f w i` is a probability measure whenever `f` is a probability measure. -/
instance InterferenceModel.instIsProbabilityMeasureUnitTrajMeasure
    (M : InterferenceModel N T S) (f : Measure S) [IsProbabilityMeasure f]
    (w : TreatmentMatrix N T) (i : Fin N) : IsProbabilityMeasure (M.unitTrajMeasure f w i) := by
  rw [InterferenceModel.unitTrajMeasure_def]; infer_instance

/-- Multi-step transition kernel $P_{i, t_1 \to t_2}^w : \mathrm{Kernel}\; S\; S$ from `t₁` to
`t₂`. -/
def InterferenceModel.unitTransitionFromTo (M : InterferenceModel N T S) (w : TreatmentMatrix N T)
    (i : Fin N) (t₁ : ℕ) : (t₂ : ℕ) → Kernel S S
  | 0 => Kernel.id
  | t₂ + 1 =>
    if t₂ < t₁ then Kernel.id
    else (if ht : t₂ < T then M.transition i ⟨t₂, ht⟩ (localTreatment M.graph w ⟨t₂, ht⟩ i)
      else Kernel.id) ∘ₖ M.unitTransitionFromTo w i t₁ t₂

@[simp] theorem InterferenceModel.unitTransitionFromTo_self (M : InterferenceModel N T S)
    (w : TreatmentMatrix N T) (i : Fin N) (t : ℕ) : M.unitTransitionFromTo w i t t = Kernel.id := by
  cases t <;> simp [InterferenceModel.unitTransitionFromTo]

/-- When `t₂ ≤ t₁`, `M.unitTransitionFromTo w i t₁ t₂` reduces to `Kernel.id`. -/
theorem InterferenceModel.unitTransitionFromTo_of_le (M : InterferenceModel N T S)
    (w : TreatmentMatrix N T) (i : Fin N) {t₁ t₂ : ℕ} (h : t₂ ≤ t₁) :
    M.unitTransitionFromTo w i t₁ t₂ = Kernel.id := by
  cases t₂ with
  | zero => rfl
  | succ _ => simp [InterferenceModel.unitTransitionFromTo, Nat.lt_of_succ_le h]

/-- One-step forward recursion of `M.unitTransitionFromTo` for `t₁ ≤ t₂` and `t₂ < T`. -/
theorem InterferenceModel.unitTransitionFromTo_succ_of_le (M : InterferenceModel N T S)
    (w : TreatmentMatrix N T) (i : Fin N) {t₁ t₂ : ℕ} (h : t₁ ≤ t₂) (ht : t₂ < T) :
    M.unitTransitionFromTo w i t₁ (t₂ + 1) =
      M.transition i ⟨t₂, ht⟩ (localTreatment M.graph w ⟨t₂, ht⟩ i) ∘ₖ
        M.unitTransitionFromTo w i t₁ t₂ := by
  simp [InterferenceModel.unitTransitionFromTo, not_lt.mpr h, ht]

/-- `M.unitTransitionFromTo w i t₁ t₂` is always a Markov kernel. -/
instance InterferenceModel.instIsMarkovKernelUnitTransitionFromTo
    (M : InterferenceModel N T S) (w : TreatmentMatrix N T) (i : Fin N) (t₁ t₂ : ℕ) :
    IsMarkovKernel (M.unitTransitionFromTo w i t₁ t₂) := by
  induction t₂ with
  | zero => change IsMarkovKernel Kernel.id; infer_instance
  | succ _ _ => unfold InterferenceModel.unitTransitionFromTo; split_ifs <;> infer_instance

/-- Marginal law of `x (Fin.last k)` under `M.unitPrefixMeasure f w i k`. -/
theorem InterferenceModel.map_last_unitPrefixMeasure (M : InterferenceModel N T S)
    (f : Measure S) [IsProbabilityMeasure f] (w : TreatmentMatrix N T) (i : Fin N) (k : ℕ) :
    (M.unitPrefixMeasure f w i k).map (fun x : Fin (k + 1) → S ↦ x (Fin.last k)) =
      (M.unitTransitionFromTo w i 0 k) ∘ₘ f := by
  induction k with
  | zero =>
    have hconst : Measurable (fun s (_ : Fin 1) ↦ s : S → Fin 1 → S) :=
      measurable_pi_iff.mpr fun _ ↦ measurable_id
    rw [InterferenceModel.unitPrefixMeasure_zero, Measure.map_map (measurable_pi_apply _) hconst]
    simp [Function.comp_def, InterferenceModel.unitTransitionFromTo]
  | succ k ih =>
    rw [InterferenceModel.unitPrefixMeasure_succ,
      Measure.map_map (measurable_pi_apply _) (snocMeasurableEquiv k S).measurable]
    have hcomp : (fun x : Fin (k + 2) → S ↦ x (Fin.last (k + 1))) ∘ snocMeasurableEquiv k S =
        Prod.snd := by ext ⟨_, _⟩; simp
    rw [hcomp, ← Measure.snd, Measure.snd_compProd]
    have hstep : M.stepKernel w i k ∘ₘ M.unitPrefixMeasure f w i k =
        (if hk : k < T then M.transition i ⟨k, hk⟩ (localTreatment M.graph w ⟨k, hk⟩ i)
          else Kernel.id) ∘ₘ
          (M.unitPrefixMeasure f w i k).map (fun x : Fin (k + 1) → S ↦ x (Fin.last k)) := by
      unfold InterferenceModel.stepKernel
      split_ifs with hk <;> rw [← Kernel.comp_deterministic_eq_comap, ← Measure.comp_assoc,
        Measure.deterministic_comp_eq_map]
    rw [hstep, ih]
    split_ifs with hk <;> simp [Measure.comp_assoc, InterferenceModel.unitTransitionFromTo, hk]

/-- Projecting `M.unitPrefixMeasure f w i k` onto `t : Fin (k + 1)` yields
`(M.unitTransitionFromTo w i 0 t.val) ∘ₘ f`. -/
theorem InterferenceModel.map_eval_unitPrefixMeasure (M : InterferenceModel N T S)
    (f : Measure S) [IsProbabilityMeasure f] (w : TreatmentMatrix N T) (i : Fin N)
    {k : ℕ} (t : Fin (k + 1)) :
    (M.unitPrefixMeasure f w i k).map (fun x : Fin (k + 1) → S ↦ x t) =
      (M.unitTransitionFromTo w i 0 t.val) ∘ₘ f := by
  induction k with
  | zero => obtain rfl := Fin.eq_zero t; exact M.map_last_unitPrefixMeasure f w i 0
  | succ k ih =>
    refine Fin.lastCases (M.map_last_unitPrefixMeasure f w i (k + 1)) (fun t₀ ↦ ?_) t
    have heval : (fun x : Fin (k + 2) → S ↦ x t₀.castSucc) =
        (fun y : Fin (k + 1) → S ↦ y t₀) ∘ Fin.init := by ext; simp [Fin.init]
    have hmeas_init : Measurable (Fin.init : (Fin (k + 2) → S) → (Fin (k + 1) → S)) :=
      measurable_pi_iff.mpr fun j ↦ measurable_pi_apply j.castSucc
    rw [heval, ← Measure.map_map (measurable_pi_apply t₀) hmeas_init,
      M.map_init_unitPrefixMeasure_succ f w i k, Fin.val_castSucc, ih t₀]

/-- Chapman--Kolmogorov marginal law at time `t : Fin (T + 1)` under `M.unitTrajMeasure f w i`. -/
theorem InterferenceModel.map_eval_unitTrajMeasure (M : InterferenceModel N T S)
    (f : Measure S) [IsProbabilityMeasure f] (w : TreatmentMatrix N T) (i : Fin N)
    (t : Fin (T + 1)) :
    (M.unitTrajMeasure f w i).map (fun x : Fin (T + 1) → S ↦ x t) =
      (M.unitTransitionFromTo w i 0 t.val) ∘ₘ f := M.map_eval_unitPrefixMeasure f w i t

/-- Conditional joint state trajectory measure across all `N` individuals given `W = w`. -/
def InterferenceModel.condTrajMeasure (M : InterferenceModel N T S) (f : Measure S)
    (w : TreatmentMatrix N T) : Measure (Fin N → Fin (T + 1) → S) :=
  Measure.pi fun i ↦ M.unitTrajMeasure f w i
theorem InterferenceModel.condTrajMeasure_def (M : InterferenceModel N T S) (f : Measure S)
    (w : TreatmentMatrix N T) :
    M.condTrajMeasure f w = Measure.pi fun i ↦ M.unitTrajMeasure f w i := rfl
/-- `M.condTrajMeasure f w` is a probability measure whenever `f` is a probability measure. -/
instance InterferenceModel.instIsProbabilityMeasureCondTrajMeasure
    (M : InterferenceModel N T S) (f : Measure S) [IsProbabilityMeasure f]
    (w : TreatmentMatrix N T) : IsProbabilityMeasure (M.condTrajMeasure f w) := by
  rw [InterferenceModel.condTrajMeasure_def]; infer_instance

/-- Joint law of the exogenous noise matrix $(\varepsilon_{it})_{i \in [N], t \in [T]}$. -/
def InterferenceModel.condNoiseMeasure (M : InterferenceModel N T S) :
    Measure (Fin N → Fin T → ℝ) := Measure.pi fun i ↦ Measure.pi fun t ↦ M.noiseLaw i t
theorem InterferenceModel.condNoiseMeasure_def (M : InterferenceModel N T S) :
    M.condNoiseMeasure = Measure.pi fun i ↦ Measure.pi fun t ↦ M.noiseLaw i t := rfl
/-- `M.condNoiseMeasure` is a probability measure on `Fin N → Fin T → ℝ`. -/
instance InterferenceModel.instIsProbabilityMeasureCondNoiseMeasure
    (M : InterferenceModel N T S) : IsProbabilityMeasure M.condNoiseMeasure := by
  rw [InterferenceModel.condNoiseMeasure_def]; infer_instance

/-- Markov kernel from `TreatmentMatrix N T` to joint trajectories and noise `(S, ε)` given `W`. -/
def InterferenceModel.condSampleKernel (M : InterferenceModel N T S) (f : Measure S) :
    Kernel (TreatmentMatrix N T) ((Fin N → Fin (T + 1) → S) × (Fin N → Fin T → ℝ)) where
  toFun w := (M.condTrajMeasure f w).prod M.condNoiseMeasure
  measurable' := measurable_of_countable _
theorem InterferenceModel.condSampleKernel_def (M : InterferenceModel N T S) (f : Measure S) :
    (M.condSampleKernel f :
        TreatmentMatrix N T → Measure ((Fin N → Fin (T + 1) → S) × (Fin N → Fin T → ℝ))) =
      fun w ↦ (M.condTrajMeasure f w).prod M.condNoiseMeasure := rfl
@[simp, grind =] theorem InterferenceModel.condSampleKernel_apply (M : InterferenceModel N T S)
    (f : Measure S) (w : TreatmentMatrix N T) :
    M.condSampleKernel f w = (M.condTrajMeasure f w).prod M.condNoiseMeasure := rfl
/-- `M.condSampleKernel f` is a Markov kernel whenever `f` is a probability measure. -/
instance InterferenceModel.instIsMarkovKernelCondSampleKernel
    (M : InterferenceModel N T S) (f : Measure S) [IsProbabilityMeasure f] :
    IsMarkovKernel (M.condSampleKernel f) :=
  ⟨fun w ↦ by rw [InterferenceModel.condSampleKernel_apply]; infer_instance⟩

/-- Canonical joint probability measure `D ⊗ₘ M.condSampleKernel f` on `SampleSpace N T S`. -/
def InterferenceModel.jointMeasure (M : InterferenceModel N T S) (f : Measure S)
    (D : Measure (TreatmentMatrix N T)) : Measure (SampleSpace N T S) := D ⊗ₘ M.condSampleKernel f
theorem InterferenceModel.jointMeasure_def (M : InterferenceModel N T S) (f : Measure S)
    (D : Measure (TreatmentMatrix N T)) : M.jointMeasure f D = D ⊗ₘ M.condSampleKernel f := rfl
/-- `M.jointMeasure f D` is a probability measure whenever `f` and `D` are probability measures. -/
instance InterferenceModel.instIsProbabilityMeasureJointMeasure
    (M : InterferenceModel N T S) (f : Measure S) [IsProbabilityMeasure f]
    (D : Measure (TreatmentMatrix N T)) [IsProbabilityMeasure D] :
    IsProbabilityMeasure (M.jointMeasure f D) := by
  rw [InterferenceModel.jointMeasure_def]; infer_instance

/-- Observed outcome random variable $Y_{it}(\omega) = \mu_{it}(S_{it}, W_{\mathcal{N}_t(i), t}) +
\varepsilon_{it}$ on `SampleSpace N T S`. -/
def InterferenceModel.outcome (M : InterferenceModel N T S) (i : Fin N) (t : Fin T)
    (ω : SampleSpace N T S) : ℝ :=
  M.outcomeMean i t (ω.2.1 i t.castSucc) (localTreatment M.graph ω.1 t i) + ω.2.2 i t
theorem InterferenceModel.outcome_def (M : InterferenceModel N T S) (i : Fin N) (t : Fin T) :
    M.outcome i t = fun ω ↦
      M.outcomeMean i t (ω.2.1 i t.castSucc) (localTreatment M.graph ω.1 t i) + ω.2.2 i t := rfl
@[simp, grind =] theorem InterferenceModel.outcome_apply (M : InterferenceModel N T S) (i : Fin N)
    (t : Fin T) (ω : SampleSpace N T S) : M.outcome i t ω =
      M.outcomeMean i t (ω.2.1 i t.castSucc) (localTreatment M.graph ω.1 t i) + ω.2.2 i t := rfl

private lemma measurable_outcomeMean_sample (M : InterferenceModel N T S) (i : Fin N) (t : Fin T) :
    Measurable fun ω : SampleSpace N T S ↦
      M.outcomeMean i t (ω.2.1 i t.castSucc) (localTreatment M.graph ω.1 t i) := by
  have hstate : Measurable fun ω : SampleSpace N T S ↦ ω.2.1 i t.castSucc :=
    (measurable_pi_apply t.castSucc).comp
      ((measurable_pi_apply i).comp (measurable_fst.comp measurable_snd))
  have hloc : Measurable fun ω : SampleSpace N T S ↦ localTreatment M.graph ω.1 t i :=
    (measurable_of_countable (localTreatment M.graph · t i)).comp measurable_fst
  have hpair : Measurable (fun p : (neighborhood M.graph t i → Bool) × S ↦
      M.outcomeMean i t p.2 p.1) :=
    measurable_from_prod_countable_right fun u ↦ M.measurable_outcomeMean i t u
  exact hpair.comp (hloc.prodMk hstate)

/-- Measurability of the observed outcome `M.outcome i t` on `SampleSpace N T S`. -/
@[fun_prop] theorem InterferenceModel.measurable_outcome (M : InterferenceModel N T S) (i : Fin N)
    (t : Fin T) : Measurable (M.outcome i t) :=
  (measurable_outcomeMean_sample M i t).add
    ((measurable_pi_apply t).comp ((measurable_pi_apply i).comp
      (measurable_snd.comp measurable_snd)))

end TrajectoryConstruction

/-! ### Section 3: Outcome Moments, Rapid Mixing, and Average Treatment Effect -/

section OutcomeMomentsAndATE

variable {N T : ℕ} {S : Type*} [MeasurableSpace S]

/-- Under `D = Measure.dirac w`, `M.jointMeasure f (dirac w)` has second marginal
`(M.condTrajMeasure f w).prod M.condNoiseMeasure`. -/
theorem InterferenceModel.snd_jointMeasure_dirac (M : InterferenceModel N T S)
    (f : Measure S) [IsProbabilityMeasure f] (w : TreatmentMatrix N T) :
    (M.jointMeasure f (Measure.dirac w)).snd =
      (M.condTrajMeasure f w).prod M.condNoiseMeasure := by
  rw [InterferenceModel.jointMeasure_def, Measure.snd_compProd,
    Measure.dirac_bind (M.condSampleKernel f).measurable,
    InterferenceModel.condSampleKernel_apply]

/-- Marginal law of the exogenous noise coordinate `ω ↦ ω.2.2 i t` under `M.jointMeasure f D`. -/
theorem InterferenceModel.map_noise_jointMeasure (M : InterferenceModel N T S)
    (f : Measure S) [IsProbabilityMeasure f] (D : Measure (TreatmentMatrix N T))
    [IsProbabilityMeasure D] (i : Fin N) (t : Fin T) :
    (M.jointMeasure f D).map (fun ω : SampleSpace N T S ↦ ω.2.2 i t) = M.noiseLaw i t := by
  have h1 : (M.jointMeasure f D).map Prod.snd = M.condSampleKernel f ∘ₘ D := by
    rw [← Measure.snd, InterferenceModel.jointMeasure_def, Measure.snd_compProd]
  have h2 : (M.condSampleKernel f ∘ₘ D).map Prod.snd = M.condNoiseMeasure := by
    rw [Measure.map_comp _ _ measurable_snd]
    have hk : (M.condSampleKernel f).map Prod.snd = Kernel.const _ M.condNoiseMeasure := by
      ext w; rw [Kernel.map_apply _ measurable_snd, InterferenceModel.condSampleKernel_apply,
        ← Measure.snd, Measure.snd_prod, Kernel.const_apply]
    rw [hk]; ext B hB; rw [Measure.bind_apply hB (Kernel.aemeasurable _)]; simp
  have hmeas_eps : Measurable (fun ε : Fin N → Fin T → ℝ ↦ ε i t) :=
    (measurable_pi_apply (a := t)).comp (measurable_pi_apply (a := i))
  have h3 : M.condNoiseMeasure.map (fun ε : Fin N → Fin T → ℝ ↦ ε i t) = M.noiseLaw i t := by
    have hp1 := (measurePreserving_eval (fun i' ↦ Measure.pi fun t' ↦ M.noiseLaw i' t') i).map_eq
    have hp2 := (measurePreserving_eval (fun t' ↦ M.noiseLaw i t') t).map_eq
    have heval : (fun ε : Fin N → Fin T → ℝ ↦ ε i t) =
        (Function.eval t : (Fin T → ℝ) → ℝ) ∘
          (Function.eval i : (Fin N → Fin T → ℝ) → Fin T → ℝ) := rfl
    rw [InterferenceModel.condNoiseMeasure_def, heval,
      ← Measure.map_map (measurable_pi_apply t) (measurable_pi_apply i), hp1, hp2]
  have hcomp : (fun ω : SampleSpace N T S ↦ ω.2.2 i t) =
      (fun ε : Fin N → Fin T → ℝ ↦ ε i t) ∘ Prod.snd ∘ Prod.snd := rfl
  rw [hcomp, ← Measure.map_map hmeas_eps (measurable_snd.comp measurable_snd),
    ← Measure.map_map measurable_snd measurable_snd, h1, h2, h3]

/-- Square-integrability of `ω ↦ ω.2.2 i t` under `M.jointMeasure f D`. -/
theorem InterferenceModel.memLp_two_noise (M : InterferenceModel N T S)
    (f : Measure S) [IsProbabilityMeasure f] (D : Measure (TreatmentMatrix N T))
    [IsProbabilityMeasure D] (i : Fin N) (t : Fin T) :
    MemLp (fun ω : SampleSpace N T S ↦ ω.2.2 i t) 2 (M.jointMeasure f D) := by
  have hm : Measurable (fun ω : SampleSpace N T S ↦ ω.2.2 i t) :=
    (measurable_pi_apply t).comp ((measurable_pi_apply i).comp (measurable_snd.comp measurable_snd))
  have hlp : MemLp id 2 ((M.jointMeasure f D).map (fun ω : SampleSpace N T S ↦ ω.2.2 i t)) := by
    rw [M.map_noise_jointMeasure f D i t]; exact M.memLp_noiseLaw i t
  exact (memLp_map_measure_iff aestronglyMeasurable_id hm.aemeasurable).mp hlp

/-- Square-integrability of the bounded mean outcome component under `M.jointMeasure f D`. -/
theorem InterferenceModel.memLp_two_outcomeMean (M : InterferenceModel N T S)
    (f : Measure S) [IsProbabilityMeasure f] (D : Measure (TreatmentMatrix N T))
    [IsProbabilityMeasure D] (i : Fin N) (t : Fin T) :
    MemLp (fun ω : SampleSpace N T S ↦
      M.outcomeMean i t (ω.2.1 i t.castSucc) (localTreatment M.graph ω.1 t i)) 2
      (M.jointMeasure f D) := by
  refine MemLp.of_bound (measurable_outcomeMean_sample M i t).aestronglyMeasurable 1
    (ae_of_all _ fun ω ↦ ?_)
  have hIcc := M.outcomeMean_mem_Icc i t (ω.2.1 i t.castSucc) (localTreatment M.graph ω.1 t i)
  rw [Real.norm_eq_abs, abs_of_nonneg hIcc.1]; exact hIcc.2

/-- Square-integrability (`MemLp _ 2`) of `M.outcome i t` under `M.jointMeasure f D`. -/
theorem InterferenceModel.memLp_two_outcome (M : InterferenceModel N T S)
    (f : Measure S) [IsProbabilityMeasure f] (D : Measure (TreatmentMatrix N T))
    [IsProbabilityMeasure D] (i : Fin N) (t : Fin T) :
    MemLp (M.outcome i t) 2 (M.jointMeasure f D) :=
  (M.memLp_two_outcomeMean f D i t).add (M.memLp_two_noise f D i t)

/-- Bochner integrability of `M.outcome i t` under `M.jointMeasure f D`. -/
theorem InterferenceModel.integrable_outcome (M : InterferenceModel N T S)
    (f : Measure S) [IsProbabilityMeasure f] (D : Measure (TreatmentMatrix N T))
    [IsProbabilityMeasure D] (i : Fin N) (t : Fin T) :
    Integrable (M.outcome i t) (M.jointMeasure f D) :=
  (M.memLp_two_outcome f D i t).integrable one_le_two

/-- Expected outcome under a deterministic treatment matrix `w`. -/
theorem InterferenceModel.integral_outcome_dirac (M : InterferenceModel N T S)
    (f : Measure S) [IsProbabilityMeasure f] (w : TreatmentMatrix N T) (i : Fin N) (t : Fin T) :
    ∫ ω, M.outcome i t ω ∂(M.jointMeasure f (Measure.dirac w)) =
      ∫ s, M.outcomeMean i t s (localTreatment M.graph w t i)
        ∂((M.unitTransitionFromTo w i 0 t.val) ∘ₘ f) := by
  have hmean_int := (M.memLp_two_outcomeMean f (Measure.dirac w) i t).integrable one_le_two
  have hnoise_int := (M.memLp_two_noise f (Measure.dirac w) i t).integrable one_le_two
  rw [InterferenceModel.outcome_def, integral_add hmean_int hnoise_int]
  have hnoise_zero : ∫ ω, ω.2.2 i t ∂(M.jointMeasure f (Measure.dirac w)) = 0 := by
    have hm : Measurable (fun ω : SampleSpace N T S ↦ ω.2.2 i t) :=
      (measurable_pi_apply t).comp
        ((measurable_pi_apply i).comp (measurable_snd.comp measurable_snd))
    have hid := integral_map hm.aemeasurable (f := id)
      (μ := M.jointMeasure f (Measure.dirac w)) aestronglyMeasurable_id
    rw [M.map_noise_jointMeasure f (Measure.dirac w) i t] at hid
    exact hid.symm.trans (M.integral_noiseLaw_eq_zero i t)
  rw [hnoise_zero, add_zero, InterferenceModel.jointMeasure_def,
    Measure.integral_compProd hmean_int, integral_dirac, InterferenceModel.condSampleKernel_apply]
  have hstate_map :
      ((M.condTrajMeasure f w).prod M.condNoiseMeasure).map
        (fun p : (Fin N → Fin (T + 1) → S) × (Fin N → Fin T → ℝ) ↦ p.1 i t.castSucc) =
      (M.unitTransitionFromTo w i 0 t.val) ∘ₘ f := by
    have hp1 : ((M.condTrajMeasure f w).prod M.condNoiseMeasure).map Prod.fst =
        M.condTrajMeasure f w := by rw [← Measure.fst, Measure.fst_prod]
    have hp2 : (M.condTrajMeasure f w).map (Function.eval i) = M.unitTrajMeasure f w i :=
      (measurePreserving_eval (fun i' ↦ M.unitTrajMeasure f w i') i).map_eq
    have hp3 := M.map_eval_unitTrajMeasure f w i t.castSucc
    rw [Fin.val_castSucc] at hp3
    have hcomp :
        (fun p : (Fin N → Fin (T + 1) → S) × (Fin N → Fin T → ℝ) ↦ p.1 i t.castSucc) =
          (fun x : Fin (T + 1) → S ↦ x t.castSucc) ∘
            ((Function.eval i : (Fin N → Fin (T + 1) → S) → Fin (T + 1) → S) ∘ Prod.fst) := rfl
    rw [hcomp, ← Measure.map_map (measurable_pi_apply t.castSucc)
      ((measurable_pi_apply i).comp measurable_fst),
      ← Measure.map_map (measurable_pi_apply i) measurable_fst, hp1]
    exact congrArg (Measure.map fun x : Fin (T + 1) → S ↦ x t.castSucc) hp2 |>.trans hp3
  have hm_proj : Measurable
      (fun p : (Fin N → Fin (T + 1) → S) × (Fin N → Fin T → ℝ) ↦ p.1 i t.castSucc) :=
    (measurable_pi_apply t.castSucc).comp ((measurable_pi_apply i).comp measurable_fst)
  have hmu_meas :
      AEStronglyMeasurable (fun s ↦ M.outcomeMean i t s (localTreatment M.graph w t i))
        (((M.condTrajMeasure f w).prod M.condNoiseMeasure).map
          (fun p : (Fin N → Fin (T + 1) → S) × (Fin N → Fin T → ℝ) ↦ p.1 i t.castSucc)) :=
    (M.measurable_outcomeMean i t (localTreatment M.graph w t i)).aestronglyMeasurable
  rw [← hstate_map, integral_map hm_proj.aemeasurable hmu_meas]

/-- **Rapid-mixing condition**: homogeneous total-variation
contraction by `Real.exp (-1 / tMix)` across all single-step kernels `M.transition i t u`. -/
def InterferenceModel.IsRapidMixing (M : InterferenceModel N T S) (tMix : ℝ) : Prop :=
  0 < tMix ∧ ∀ (i : Fin N) (t : Fin T) (u : neighborhood M.graph t i → Bool)
    (μ₁ μ₂ : Measure S) [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂],
    tvDist ((M.transition i t u) ∘ₘ μ₁) ((M.transition i t u) ∘ₘ μ₂) ≤
      Real.exp (-1 / tMix) * tvDist μ₁ μ₂

theorem InterferenceModel.isRapidMixing_def (M : InterferenceModel N T S) (tMix : ℝ) :
    M.IsRapidMixing tMix = (0 < tMix ∧ ∀ (i : Fin N) (t : Fin T)
      (u : neighborhood M.graph t i → Bool) (μ₁ μ₂ : Measure S) [IsProbabilityMeasure μ₁]
      [IsProbabilityMeasure μ₂],
      tvDist ((M.transition i t u) ∘ₘ μ₁) ((M.transition i t u) ∘ₘ μ₂) ≤
        Real.exp (-1 / tMix) * tvDist μ₁ μ₂) := rfl

@[simp, grind =] theorem InterferenceModel.isRapidMixing_iff {M : InterferenceModel N T S}
    {tMix : ℝ} : M.IsRapidMixing tMix ↔ 0 < tMix ∧ ∀ (i : Fin N) (t : Fin T)
      (u : neighborhood M.graph t i → Bool) (μ₁ μ₂ : Measure S) [IsProbabilityMeasure μ₁]
      [IsProbabilityMeasure μ₂],
      tvDist ((M.transition i t u) ∘ₘ μ₁) ((M.transition i t u) ∘ₘ μ₂) ≤
        Real.exp (-1 / tMix) * tvDist μ₁ μ₂ := Iff.rfl

/-- Sufficient Dobrushin-coefficient criterion for `InterferenceModel.IsRapidMixing`. -/
theorem InterferenceModel.isRapidMixing_of_dobrushinCoeff_le (M : InterferenceModel N T S)
    {tMix : ℝ} (htMix : 0 < tMix)
    (hcoeff : ∀ i t u, dobrushinCoeff (M.transition i t u) ≤ Real.exp (-1 / tMix)) :
    M.IsRapidMixing tMix :=
  ⟨htMix, fun i t u _ _ _ _ ↦
    (tvDist_comp_le_mul_dobrushinCoeff (M.transition i t u) (by simp)).trans
      (mul_le_mul_of_nonneg_right (hcoeff i t u) tvDist_nonneg)⟩

/-- **Average Treatment Effect** $\mathrm{ATE}(f)$ given initial state distribution `f`. -/
def InterferenceModel.ate (M : InterferenceModel N T S) (f : Measure S) : ℝ :=
  (1 / ((N : ℝ) * (T : ℝ))) * ∑ i : Fin N, ∑ t : Fin T,
    ((∫ ω, M.outcome i t ω ∂(M.jointMeasure f (Measure.dirac (allTreatmentMatrix N T true)))) -
      (∫ ω, M.outcome i t ω ∂(M.jointMeasure f (Measure.dirac (allTreatmentMatrix N T false)))))

theorem InterferenceModel.ate_def (M : InterferenceModel N T S) (f : Measure S) :
    M.ate f = (1 / ((N : ℝ) * (T : ℝ))) * ∑ i : Fin N, ∑ t : Fin T,
      ((∫ ω, M.outcome i t ω ∂(M.jointMeasure f (Measure.dirac (allTreatmentMatrix N T true)))) -
        (∫ ω, M.outcome i t ω
          ∂(M.jointMeasure f (Measure.dirac (allTreatmentMatrix N T false))))) := rfl

end OutcomeMomentsAndATE

end Papers.arxiv_2511_06685

end
end
