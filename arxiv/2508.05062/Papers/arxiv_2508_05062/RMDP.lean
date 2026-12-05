module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thom Badings, Alessandro Abate,
   "Probabilistic Alternating Simulations for Policy Synthesis in Uncertain Stochastic Dynamical
   Systems", arXiv:2508.05062 (v1), https://arxiv.org/abs/2508.05062v1. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_05062.Basic

/-!
# Continuous Robust MDPs and Probabilistic Alternating Simulation Relations

This module formalizes Sections III and IV.A–IV.C of Thom Badings and Alessandro Abate,
*Probabilistic Alternating Simulations for Policy Synthesis in Uncertain Stochastic Dynamical
Systems* (`arXiv:2508.05062v1`):

- Continuous robust Markov decision processes (`RMDP`), Markov and history-dependent adversaries
  (`MarkovAdversary`, `HistoryAdversary`), closed-loop RMDP step kernels, trajectory probability
  measures, and sample paths (`RMDP.stepKernel`, `RMDP.trajMeasure`, `RMDP.histTrajMeasure`,
  `RMDP.IsSamplePath`), and the embedding of MDPs as singleton-disturbance RMDPs (`MDP.toRMDP`).
- Probabilistic alternating simulation relations (`IsPASR`, $\mathcal{M}_2 \preceq_{\mathrm{alt}}
  \mathcal{M}_1$), the interface set-valued map (`interfaceSet`), corrected interface nonemptiness
  on related pairs `(x₁, x₂) ∈ R` (`interfaceSet_nonempty`, `interfaceSet_relFun_nonempty`),
  one-step observation equality (`pasr_oneStep_observation`), and the discrete alternating-game
  example and joint-hypothesis witness (`example_pasr`, `example_pasr_oneStep_observation`).

## Main declarations

- `Papers.arxiv_2508_05062.RMDP`, `Papers.arxiv_2508_05062.MarkovAdversary`,
  `Papers.arxiv_2508_05062.HistoryAdversary`, `Papers.arxiv_2508_05062.RMDP.stepKernel`,
  `Papers.arxiv_2508_05062.RMDP.trajMeasure`, `Papers.arxiv_2508_05062.RMDP.histTrajMeasure`,
  `Papers.arxiv_2508_05062.RMDP.IsSamplePath`, `Papers.arxiv_2508_05062.MDP.toRMDP`:
  continuous RMDPs, adversaries, trajectory measures, sample paths, and the MDP-to-RMDP embedding.
- `Papers.arxiv_2508_05062.IsPASR`, `Papers.arxiv_2508_05062.interfaceSet`,
  `Papers.arxiv_2508_05062.interfaceSet_nonempty`,
  `Papers.arxiv_2508_05062.interfaceSet_relFun_nonempty`,
  `Papers.arxiv_2508_05062.pasr_oneStep_observation`,
  `Papers.arxiv_2508_05062.example_pasr`,
  `Papers.arxiv_2508_05062.example_pasr_oneStep_observation`: probabilistic alternating
  simulation relations, interface function, one-step label distribution equality, and discrete PASR
  witnesses.

## Source correspondence

- `main_CDC.tex` (`arXiv:2508.05062v1`):
  - Definition `\label{def:RMDP}`: `RMDP`.
  - Definition `\label{def:adversary}`, MDP embedding (`line 287`), and Execution (`lines 295–299`):
    `MarkovAdversary`, `HistoryAdversary`, `MDP.toRMDP`, `MDP.toRMDP_trajMeasure_eq`,
    `RMDP.stepKernel`, `RMDP.trajMeasure`, `RMDP.histTrajMeasure`, `RMDP.IsSamplePath`.
  - Definition `\label{def:PASR}`: `IsPASR`.
  - Example `\label{example:PASR}` and Figure `\label{fig:PASR}`: `example_pasr`,
    `example_pasr_oneStep_observation`.
  - Definition `\label{def:interface}`: `interfaceSet`.
  - Lemma `\label{lemma:nonempty_interface}`: `interfaceSet_nonempty`,
    `interfaceSet_relFun_nonempty` (repaired to require `(x₁, x₂) ∈ R`).
  - Lemma `\label{lemma:observations}`: `pasr_oneStep_observation`.

## Formalization notes

- `lemma:nonempty_interface` (`line 395`) omits `(x₁, x₂) ∈ R` (and writes $\mathbb{U}_u$ for
  $\mathbb{U}_2$); `interfaceSet_nonempty` supplies the required `(x₁, x₂) ∈ R` hypothesis.
- The proof of `lemma:observations` (`line 432`) asserts equality rather than inequality for
  arbitrary Borel subsets $X_1 \subseteq \mathbb{X}_1$, though the lemma statement itself is true
  and proved directly in `pasr_oneStep_observation`. See `Papers/arxiv_2508_05062/README.md`
  (`## Formalization Notes`).
-/

@[expose] public section

open MeasureTheory MeasurableSpace ProbabilityTheory Set
open scoped ENNReal ProbabilityTheory

namespace Papers.arxiv_2508_05062

/-! ### Continuous Robust MDPs, Adversaries, and Trajectory Measures -/

section ContinuousRMDP

/-- A continuous robust Markov decision process $\mathcal{M} = (\mathbb{X}, \bar{x}, \mathbb{U},
\mathbb{V}, \mathbb{T}^R, \mathbb{L}, h)$ (`def:RMDP`). -/
@[ext]
structure RMDP (X U V L : Type*) [MeasurableSpace X] [MeasurableSpace U] [MeasurableSpace V] where
  /-- Initial state distribution $\bar{x} \in \mathcal{P}(\mathbb{X})$. -/
  initState : ProbabilityMeasure X
  /-- Stochastic transition kernel $\mathbb{T}^R(\cdot \mid x, u, v)$. -/
  kernel : Kernel ((X × U) × V) X
  /-- State labelling function $h : \mathbb{X} \to 2^{\mathbb{L}}$. -/
  label : X → Set L

/-- A Markov adversary $\tau = (\tau_0, \tau_1, \dots)$ (`def:adversary`), where each
$\tau_k : \mathbb{X} \to \mathcal{P}(\mathbb{V})$ is a universally measurable Markov kernel. -/
abbrev MarkovAdversary (X V : Type*) [MeasurableSpace X] [MeasurableSpace V] :=
  ℕ → Kernel[universallyMeasurable X] X V

/-- A history-dependent universally measurable adversary $\tau = (\tau_0, \tau_1, \dots)$, where
each $\tau_k : \prod_{i \le k} \mathbb{X} \to \mathcal{P}(\mathbb{V})$ is a universally
measurable Markov kernel on finite-horizon state prefixes. -/
abbrev HistoryAdversary (X V : Type*) [MeasurableSpace X] [MeasurableSpace V] :=
  (k : ℕ) → Kernel[universallyMeasurable (Π _ : Finset.Iic k, X)] (Π _ : Finset.Iic k, X) V

/-- Construct a Markov adversary from universally measurable maps
`f k : X → ProbabilityMeasure V`. -/
noncomputable def MarkovAdversary.ofProba {X V : Type*} [MeasurableSpace X] [MeasurableSpace V]
    (f : ℕ → X → ProbabilityMeasure V)
    (hf : ∀ k, @Measurable X (ProbabilityMeasure V) (universallyMeasurable X) inferInstance (f k)) :
    MarkovAdversary X V :=
  fun k ↦ Kernel.ofUnivProba (f k) (hf k)

instance instIsMarkovKernelMarkovAdversaryOfProba {X V : Type*} [MeasurableSpace X]
    [MeasurableSpace V] (f : ℕ → X → ProbabilityMeasure V)
    (hf : ∀ k, @Measurable X (ProbabilityMeasure V) (universallyMeasurable X) inferInstance (f k))
    (k : ℕ) :
    IsMarkovKernel (MarkovAdversary.ofProba f hf k) :=
  Kernel.instIsMarkovKernelOfUnivProba (f k) (hf k)

@[simp]
theorem MarkovAdversary.ofProba_apply {X V : Type*} [MeasurableSpace X] [MeasurableSpace V]
    (f : ℕ → X → ProbabilityMeasure V)
    (hf : ∀ k, @Measurable X (ProbabilityMeasure V) (universallyMeasurable X) inferInstance (f k))
    (k : ℕ) (x : X) :
    MarkovAdversary.ofProba f hf k x = (f k x : Measure V) :=
  rfl

/-- Construct a deterministic Markov adversary from universally measurable state-feedback maps
`v k : X → V`. -/
noncomputable def MarkovAdversary.deterministic {X V : Type*} [MeasurableSpace X]
    [MeasurableSpace V] (v : ℕ → X → V)
    (hv : ∀ k, @Measurable X V (universallyMeasurable X) inferInstance (v k)) :
    MarkovAdversary X V :=
  fun k ↦ @Kernel.deterministic X V (universallyMeasurable X) inferInstance (v k) (hv k)

instance instIsMarkovKernelMarkovAdversaryDeterministic {X V : Type*} [MeasurableSpace X]
    [MeasurableSpace V] (v : ℕ → X → V)
    (hv : ∀ k, @Measurable X V (universallyMeasurable X) inferInstance (v k)) (k : ℕ) :
    IsMarkovKernel (MarkovAdversary.deterministic v hv k) := by
  dsimp only [MarkovAdversary.deterministic]
  infer_instance

@[simp]
theorem MarkovAdversary.deterministic_apply {X V : Type*} [MeasurableSpace X]
    [MeasurableSpace V] (v : ℕ → X → V)
    (hv : ∀ k, @Measurable X V (universallyMeasurable X) inferInstance (v k)) (k : ℕ) (x : X) :
    MarkovAdversary.deterministic v hv k x = Measure.dirac (v k x) :=
  rfl

/-- Embed a Markov adversary as a history-dependent adversary depending only on the current state
$x_k$. -/
noncomputable def MarkovAdversary.toHistory {X V : Type*} [MeasurableSpace X] [MeasurableSpace V]
    (τ : MarkovAdversary X V) (k : ℕ) :
    Kernel[universallyMeasurable (Π _ : Finset.Iic k, X)] (Π _ : Finset.Iic k, X) V :=
  @Kernel.comap X V (universallyMeasurable X) inferInstance
    (Π _ : Finset.Iic k, X) (universallyMeasurable _) (τ k)
    (fun h ↦ h ⟨k, Finset.mem_Iic.mpr le_rfl⟩)
    ((measurable_pi_apply _).universallyMeasurable)

instance instIsMarkovKernelMarkovAdversaryToHistory {X V : Type*} [MeasurableSpace X]
    [MeasurableSpace V] (τ : MarkovAdversary X V) [∀ k, IsMarkovKernel (τ k)] (k : ℕ) :
    IsMarkovKernel (MarkovAdversary.toHistory τ k) :=
  ⟨fun h ↦ by
    dsimp only [MarkovAdversary.toHistory]
    rw [Kernel.comap_apply]
    exact (‹∀ k, IsMarkovKernel (τ k)› k).isProbabilityMeasure _⟩

@[simp]
theorem MarkovAdversary.toHistory_apply {X V : Type*} [MeasurableSpace X] [MeasurableSpace V]
    (τ : MarkovAdversary X V) (k : ℕ) (h : Π _ : Finset.Iic k, X) :
    MarkovAdversary.toHistory τ k h = τ k (h ⟨k, Finset.mem_Iic.mpr le_rfl⟩) := by
  dsimp only [MarkovAdversary.toHistory]
  rw [Kernel.comap_apply]

namespace RMDP

variable {X U V L : Type*} [MeasurableSpace X] [MeasurableSpace U] [MeasurableSpace V]

/-- History-indexed step kernel of RMDP `M` under Markov policy `μ` and history-dependent
adversary `τ`. -/
noncomputable def histStepKernel (M : RMDP X U V L) (μ : MarkovPolicy X U)
    [∀ k, IsMarkovKernel (μ k)] (τ : HistoryAdversary X V) [∀ k, IsMarkovKernel (τ k)]
    (k : ℕ) :
    Kernel[universallyMeasurable (Π _ : Finset.Iic k, X)] (Π _ : Finset.Iic k, X) X :=
  let μ_hist : Kernel[universallyMeasurable (Π _ : Finset.Iic k, X)]
      (Π _ : Finset.Iic k, X) U :=
    @Kernel.comap X U (universallyMeasurable X) inferInstance
      (Π _ : Finset.Iic k, X) (universallyMeasurable _) (μ k)
      (fun h ↦ h ⟨k, Finset.mem_Iic.mpr le_rfl⟩)
      ((measurable_pi_apply _).universallyMeasurable)
  have : IsMarkovKernel μ_hist :=
    ⟨fun h ↦ by
      dsimp only [μ_hist]
      rw [Kernel.comap_apply]
      exact (‹∀ k, IsMarkovKernel (μ k)› k).isProbabilityMeasure _⟩
  let ker_hist : Kernel ((Π _ : Finset.Iic k, X) × (U × V)) X :=
    M.kernel.comap
      (fun p : (Π _ : Finset.Iic k, X) × (U × V) ↦
        ((p.1 ⟨k, Finset.mem_Iic.mpr le_rfl⟩, p.2.1), p.2.2))
      (((measurable_pi_apply _).comp measurable_fst).prodMk measurable_snd.fst |>.prodMk
        measurable_snd.snd)
  Kernel.univCompKernel (Kernel.univProd μ_hist (τ k)) ker_hist

instance instIsMarkovKernelHistStepKernel (M : RMDP X U V L) [IsMarkovKernel M.kernel]
    (μ : MarkovPolicy X U) [∀ k, IsMarkovKernel (μ k)] (τ : HistoryAdversary X V)
    [∀ k, IsMarkovKernel (τ k)] (k : ℕ) :
    IsMarkovKernel (M.histStepKernel μ τ k) := by
  dsimp only [histStepKernel]
  have : IsMarkovKernel (@Kernel.comap X U (universallyMeasurable X) inferInstance
      (Π _ : Finset.Iic k, X) (universallyMeasurable _) (μ k)
      (fun h ↦ h ⟨k, Finset.mem_Iic.mpr le_rfl⟩)
      ((measurable_pi_apply _).universallyMeasurable)) :=
    ⟨fun h ↦ by
      rw [Kernel.comap_apply]
      exact (‹∀ k, IsMarkovKernel (μ k)› k).isProbabilityMeasure _⟩
  exact Kernel.instIsMarkovKernelUnivCompKernel _ _

theorem histStepKernel_apply_set (M : RMDP X U V L) (μ : MarkovPolicy X U)
    [∀ k, IsMarkovKernel (μ k)] (τ : HistoryAdversary X V) [∀ k, IsMarkovKernel (τ k)]
    (k : ℕ) (h : Π _ : Finset.Iic k, X) {A : Set X} (hA : MeasurableSet A) :
    M.histStepKernel μ τ k h A =
      ∫⁻ p : U × V, M.kernel ((h ⟨k, Finset.mem_Iic.mpr le_rfl⟩, p.1), p.2) A
        ∂((μ k (h ⟨k, Finset.mem_Iic.mpr le_rfl⟩)).prod (τ k h)) := by
  dsimp only [histStepKernel]
  rw [Kernel.univCompKernel_apply]
  let f_comap : (Π _ : Finset.Iic k, X) × (U × V) → (X × U) × V :=
    fun p ↦ ((p.1 ⟨k, Finset.mem_Iic.mpr le_rfl⟩, p.2.1), p.2.2)
  have hf_comap : Measurable f_comap :=
    ((measurable_pi_apply _).comp measurable_fst).prodMk measurable_snd.fst |>.prodMk
      measurable_snd.snd
  let κ' := (M.kernel.comap f_comap hf_comap).comap (fun p : U × V ↦ (h, p))
    measurable_prodMk_left
  have hprod_eq : (Kernel.univProd
      (@Kernel.comap X U (universallyMeasurable X) inferInstance
        (Π _ : Finset.Iic k, X) (universallyMeasurable _) (μ k)
        (fun h ↦ h ⟨k, Finset.mem_Iic.mpr le_rfl⟩)
        ((measurable_pi_apply _).universallyMeasurable)) (τ k)) h =
      (μ k (h ⟨k, Finset.mem_Iic.mpr le_rfl⟩)).prod (τ k h) := by
    rw [Kernel.univProd_apply, Kernel.comap_apply]
  change ((Kernel.univProd _ (τ k)) h).bind κ' A = _
  rw [hprod_eq, Measure.bind_apply hA κ'.measurable.aemeasurable]
  exact lintegral_congr fun p ↦ by simp [κ', Kernel.comap_apply, f_comap]

/-- Closed-loop trajectory probability measure $\mathbb{P}_{\mathcal{M}}^{\mu, \tau}$ for RMDP
`M` under Markov policy `μ` and history-dependent adversary `τ`. -/
noncomputable def histTrajMeasure [CountablyGenerated X] (M : RMDP X U V L)
    [IsMarkovKernel M.kernel] (μ : MarkovPolicy X U) [∀ k, IsMarkovKernel (μ k)]
    (τ : HistoryAdversary X V) [∀ k, IsMarkovKernel (τ k)] :
    Measure (ℕ → X) :=
  @Kernel.univTrajMeasure (fun _ : ℕ ↦ X) _ _ M.initState.1 M.initState.2
    (M.histStepKernel μ τ) (fun k ↦ instIsMarkovKernelHistStepKernel M μ τ k)

instance instIsProbabilityMeasureHistTrajMeasure [CountablyGenerated X] (M : RMDP X U V L)
    [IsMarkovKernel M.kernel] (μ : MarkovPolicy X U) [∀ k, IsMarkovKernel (μ k)]
    (τ : HistoryAdversary X V) [∀ k, IsMarkovKernel (τ k)] :
    IsProbabilityMeasure (M.histTrajMeasure μ τ) :=
  @Kernel.isProbabilityMeasure_univTrajMeasure (fun _ : ℕ ↦ X) _ _ M.initState.1 M.initState.2
    (M.histStepKernel μ τ) (fun k ↦ instIsMarkovKernelHistStepKernel M μ τ k)

/-- Closed-loop trajectory probability measure $\mathbb{P}_{\mathcal{M}}^{\mu, \tau}$ for RMDP
`M` under Markov policy `μ` and Markov adversary `τ` (`lines 295–299`). -/
noncomputable def trajMeasure [CountablyGenerated X] (M : RMDP X U V L)
    [IsMarkovKernel M.kernel] (μ : MarkovPolicy X U) [∀ k, IsMarkovKernel (μ k)]
    (τ : MarkovAdversary X V) [∀ k, IsMarkovKernel (τ k)] :
    Measure (ℕ → X) :=
  M.histTrajMeasure μ (MarkovAdversary.toHistory τ)

theorem trajMeasure_def [CountablyGenerated X] (M : RMDP X U V L)
    [IsMarkovKernel M.kernel] (μ : MarkovPolicy X U) [∀ k, IsMarkovKernel (μ k)]
    (τ : MarkovAdversary X V) [∀ k, IsMarkovKernel (τ k)] :
    M.trajMeasure μ τ = M.histTrajMeasure μ (MarkovAdversary.toHistory τ) :=
  rfl

theorem histTrajMeasure_def [CountablyGenerated X] (M : RMDP X U V L)
    [IsMarkovKernel M.kernel] (μ : MarkovPolicy X U) [∀ k, IsMarkovKernel (μ k)]
    (τ : HistoryAdversary X V) [∀ k, IsMarkovKernel (τ k)] :
    M.histTrajMeasure μ τ =
      @Kernel.univTrajMeasure (fun _ : ℕ ↦ X) _ _ M.initState.1 M.initState.2
        (M.histStepKernel μ τ) (fun k ↦ instIsMarkovKernelHistStepKernel M μ τ k) :=
  rfl

instance instIsProbabilityMeasureTrajMeasure [CountablyGenerated X] (M : RMDP X U V L)
    [IsMarkovKernel M.kernel] (μ : MarkovPolicy X U) [∀ k, IsMarkovKernel (μ k)]
    (τ : MarkovAdversary X V) [∀ k, IsMarkovKernel (τ k)] :
    IsProbabilityMeasure (M.trajMeasure μ τ) :=
  instIsProbabilityMeasureHistTrajMeasure M μ (MarkovAdversary.toHistory τ)

/-- Labelling trajectory map $(x_0, x_1, \dots) \mapsto (h(x_0), h(x_1), \dots)$ for RMDP `M`. -/
def labelTraj (M : RMDP X U V L) (x : ℕ → X) : ℕ → Set L :=
  fun k ↦ M.label (x k)

theorem measurable_labelTraj (M : RMDP X U V L) (hM : Measurable M.label) :
    Measurable M.labelTraj :=
  measurable_pi_iff.mpr fun k ↦ hM.comp (measurable_pi_apply k)

/-- Distribution of state-label trajectories under $\mathbb{P}_{\mathcal{M}}^{\mu, \tau}$ for
a history-dependent adversary `τ`. -/
noncomputable def histLabelTrajMeasure [CountablyGenerated X] (M : RMDP X U V L)
    [IsMarkovKernel M.kernel] (μ : MarkovPolicy X U) [∀ k, IsMarkovKernel (μ k)]
    (τ : HistoryAdversary X V) [∀ k, IsMarkovKernel (τ k)] :
    Measure (ℕ → Set L) :=
  (M.histTrajMeasure μ τ).map M.labelTraj

theorem histLabelTrajMeasure_def [CountablyGenerated X] (M : RMDP X U V L)
    [IsMarkovKernel M.kernel] (μ : MarkovPolicy X U) [∀ k, IsMarkovKernel (μ k)]
    (τ : HistoryAdversary X V) [∀ k, IsMarkovKernel (τ k)] :
    M.histLabelTrajMeasure μ τ = (M.histTrajMeasure μ τ).map M.labelTraj :=
  rfl

theorem histLabelTrajMeasure_apply [CountablyGenerated X] (M : RMDP X U V L)
    [IsMarkovKernel M.kernel] (μ : MarkovPolicy X U) [∀ k, IsMarkovKernel (μ k)]
    (τ : HistoryAdversary X V) [∀ k, IsMarkovKernel (τ k)]
    (hM : Measurable M.label) {φ : Set (ℕ → Set L)} (hφ : MeasurableSet φ) :
    M.histLabelTrajMeasure μ τ φ = M.histTrajMeasure μ τ {x | M.labelTraj x ∈ φ} :=
  Measure.map_apply (M.measurable_labelTraj hM) hφ

/-- Distribution of state-label trajectories under $\mathbb{P}_{\mathcal{M}}^{\mu, \tau}$ for
a Markov adversary `τ`. -/
noncomputable def labelTrajMeasure [CountablyGenerated X] (M : RMDP X U V L)
    [IsMarkovKernel M.kernel] (μ : MarkovPolicy X U) [∀ k, IsMarkovKernel (μ k)]
    (τ : MarkovAdversary X V) [∀ k, IsMarkovKernel (τ k)] :
    Measure (ℕ → Set L) :=
  (M.trajMeasure μ τ).map M.labelTraj

theorem labelTrajMeasure_def [CountablyGenerated X] (M : RMDP X U V L)
    [IsMarkovKernel M.kernel] (μ : MarkovPolicy X U) [∀ k, IsMarkovKernel (μ k)]
    (τ : MarkovAdversary X V) [∀ k, IsMarkovKernel (τ k)] :
    M.labelTrajMeasure μ τ = (M.trajMeasure μ τ).map M.labelTraj :=
  rfl

theorem labelTrajMeasure_apply [CountablyGenerated X] (M : RMDP X U V L)
    [IsMarkovKernel M.kernel] (μ : MarkovPolicy X U) [∀ k, IsMarkovKernel (μ k)]
    (τ : MarkovAdversary X V) [∀ k, IsMarkovKernel (τ k)]
    (hM : Measurable M.label) {φ : Set (ℕ → Set L)} (hφ : MeasurableSet φ) :
    M.labelTrajMeasure μ τ φ = M.trajMeasure μ τ {x | M.labelTraj x ∈ φ} :=
  Measure.map_apply (M.measurable_labelTraj hM) hφ

/-- One-step closed-loop transition kernel of RMDP `M` at time `k` under Markov policy `μ` and
Markov adversary `τ`. -/
noncomputable def stepKernel (M : RMDP X U V L) (μ : MarkovPolicy X U)
    [∀ k, IsMarkovKernel (μ k)] (τ : MarkovAdversary X V) [∀ k, IsMarkovKernel (τ k)]
    (k : ℕ) :
    Kernel[universallyMeasurable X] X X :=
  Kernel.univCompKernel (Kernel.univProd (μ k) (τ k))
    (M.kernel.comap (fun p : X × (U × V) ↦ ((p.1, p.2.1), p.2.2))
      ((measurable_fst.prodMk measurable_snd.fst).prodMk measurable_snd.snd))

instance instIsMarkovKernelStepKernel (M : RMDP X U V L) [IsMarkovKernel M.kernel]
    (μ : MarkovPolicy X U) [∀ k, IsMarkovKernel (μ k)]
    (τ : MarkovAdversary X V) [∀ k, IsMarkovKernel (τ k)] (k : ℕ) :
    IsMarkovKernel (M.stepKernel μ τ k) := by
  dsimp only [stepKernel]
  exact Kernel.instIsMarkovKernelUnivCompKernel _ _

theorem stepKernel_apply_set (M : RMDP X U V L) (μ : MarkovPolicy X U)
    [∀ k, IsMarkovKernel (μ k)] (τ : MarkovAdversary X V) [∀ k, IsMarkovKernel (τ k)]
    (k : ℕ) (x : X) {A : Set X} (hA : MeasurableSet A) :
    M.stepKernel μ τ k x A =
      ∫⁻ p : U × V, M.kernel ((x, p.1), p.2) A ∂((μ k x).prod (τ k x)) := by
  dsimp only [stepKernel]
  rw [Kernel.univCompKernel_apply]
  let f_comap : X × (U × V) → (X × U) × V := fun p ↦ ((p.1, p.2.1), p.2.2)
  have hf_comap : Measurable f_comap :=
    (measurable_fst.prodMk measurable_snd.fst).prodMk measurable_snd.snd
  let κ' := (M.kernel.comap f_comap hf_comap).comap (fun p : U × V ↦ (x, p))
    measurable_prodMk_left
  change ((Kernel.univProd (μ k) (τ k)) x).bind κ' A = _
  rw [Kernel.univProd_apply, Measure.bind_apply hA κ'.measurable.aemeasurable]
  exact lintegral_congr fun p ↦ by simp [κ', Kernel.comap_apply, f_comap]

/-- A *sample path* (`main_CDC.tex` line 298) of RMDP `M` under Markov policy `μ` and Markov
adversary `τ` is a state sequence `x : ℕ → X` satisfying $x_{k+1} \in
\mathrm{support}(\mathbb{T}^R(\cdot \mid x_k, \mu_k(x_k), \tau_k(x_k)))$ at every step `k`. -/
def IsSamplePath [TopologicalSpace X] (M : RMDP X U V L) (μ : MarkovPolicy X U)
    [∀ k, IsMarkovKernel (μ k)] (τ : MarkovAdversary X V) [∀ k, IsMarkovKernel (τ k)]
    (x : ℕ → X) : Prop :=
  ∀ k : ℕ, x (k + 1) ∈ (M.stepKernel μ τ k (x k)).support

theorem isSamplePath_def [TopologicalSpace X] (M : RMDP X U V L) (μ : MarkovPolicy X U)
    [∀ k, IsMarkovKernel (μ k)] (τ : MarkovAdversary X V) [∀ k, IsMarkovKernel (τ k)]
    (x : ℕ → X) :
    M.IsSamplePath μ τ x ↔ ∀ k : ℕ, x (k + 1) ∈ (M.stepKernel μ τ k (x k)).support :=
  Iff.rfl

end RMDP

/-- Embed any continuous MDP `D` as an RMDP `D.toRMDP` with singleton disturbance space `PUnit`
(`line 287`). -/
noncomputable def MDP.toRMDP {X U L : Type*} [MeasurableSpace X] [MeasurableSpace U]
    (D : MDP X U L) : RMDP X U PUnit L where
  initState := D.initState
  kernel := D.kernel.comap (fun p : (X × U) × PUnit ↦ p.1) measurable_fst
  label := D.label

@[simp]
theorem MDP.toRMDP_initState {X U L : Type*} [MeasurableSpace X] [MeasurableSpace U]
    (D : MDP X U L) : D.toRMDP.initState = D.initState :=
  rfl

@[simp]
theorem MDP.toRMDP_kernel {X U L : Type*} [MeasurableSpace X] [MeasurableSpace U]
    (D : MDP X U L) :
    D.toRMDP.kernel = D.kernel.comap (fun p : (X × U) × PUnit ↦ p.1) measurable_fst :=
  rfl

@[simp]
theorem MDP.toRMDP_label {X U L : Type*} [MeasurableSpace X] [MeasurableSpace U]
    (D : MDP X U L) : D.toRMDP.label = D.label :=
  rfl

instance instIsMarkovKernelMDPToRMDP {X U L : Type*} [MeasurableSpace X] [MeasurableSpace U]
    (D : MDP X U L) [IsMarkovKernel D.kernel] :
    IsMarkovKernel D.toRMDP.kernel := by
  dsimp only [MDP.toRMDP]
  infer_instance

/-- Trajectory measures of `D` and `D.toRMDP` coincide under any Markov adversary on `PUnit`. -/
theorem MDP.toRMDP_trajMeasure_eq {X U L : Type*} [MeasurableSpace X] [CountablyGenerated X]
    [MeasurableSpace U] (D : MDP X U L) [IsMarkovKernel D.kernel]
    (μ : MarkovPolicy X U) [∀ k, IsMarkovKernel (μ k)]
    (τ : MarkovAdversary X PUnit) [∀ k, IsMarkovKernel (τ k)] :
    D.toRMDP.trajMeasure μ τ = D.trajMeasure μ := by
  refine @Kernel.univTrajMeasure_eq_of_forall_map_univCompProd (fun _ : ℕ ↦ X) _ _
    D.initState.1 D.initState.2 (D.histStepKernel μ)
    (fun k ↦ MDP.instIsMarkovKernelHistStepKernel D μ k)
    (D.toRMDP.trajMeasure μ τ) (RMDP.instIsProbabilityMeasureTrajMeasure D.toRMDP μ τ) ?_ ?_
  · exact @Kernel.map_zero_univTrajMeasure (fun _ : ℕ ↦ X) _ _ D.initState.1 D.initState.2
      (D.toRMDP.histStepKernel μ (MarkovAdversary.toHistory τ))
      (fun k ↦ RMDP.instIsMarkovKernelHistStepKernel D.toRMDP μ _ k)
  · intro k
    have hstep_eq : D.toRMDP.histStepKernel μ (MarkovAdversary.toHistory τ) k =
        D.histStepKernel μ k := by
      refine @Kernel.ext (Π _ : Finset.Iic k, X) X (universallyMeasurable _) _ _ _ fun h ↦ ?_
      refine Measure.ext fun A hA ↦ ?_
      rw [RMDP.histStepKernel_apply_set D.toRMDP μ (MarkovAdversary.toHistory τ) k h hA,
        MDP.histStepKernel_apply, MDP.stepKernel_apply_set D μ k _ hA]
      let x : X := h ⟨k, Finset.mem_Iic.mpr le_rfl⟩
      have hker_eq : (fun p : U × PUnit ↦
          D.toRMDP.kernel ((h ⟨k, Finset.mem_Iic.mpr le_rfl⟩, p.1), p.2) A) =
          fun p ↦ D.kernel (h ⟨k, Finset.mem_Iic.mpr le_rfl⟩, p.1) A :=
        funext fun p ↦ by
          change (D.kernel.comap (fun q : (X × U) × PUnit ↦ q.1) measurable_fst)
            ((h ⟨k, Finset.mem_Iic.mpr le_rfl⟩, p.1), p.2) A = _
          rw [Kernel.comap_apply]
      rw [hker_eq]
      have hmeas : Measurable (fun u : U ↦ D.kernel (x, u) A) :=
        (D.kernel.measurable_coe hA).comp measurable_prodMk_left
      have : SFinite (μ k x) := inferInstance
      have : IsProbabilityMeasure (MarkovAdversary.toHistory τ k h) :=
        (instIsMarkovKernelMarkovAdversaryToHistory τ k).isProbabilityMeasure h
      rw [MeasureTheory.lintegral_prod (fun p : U × PUnit ↦ D.kernel (x, p.1) A)
        (hmeas.comp measurable_fst).aemeasurable]
      simp only [lintegral_const, measure_univ, mul_one]
      rfl
    rw [← hstep_eq]
    exact (@Kernel.map_frestrictLe_univTrajMeasure_univCompProd (fun _ : ℕ ↦ X) _ _
      D.initState.1 D.initState.2 (D.toRMDP.histStepKernel μ (MarkovAdversary.toHistory τ))
      (fun k ↦ RMDP.instIsMarkovKernelHistStepKernel D.toRMDP μ _ k) k).symm

end ContinuousRMDP

/-! ### Probabilistic Alternating Simulation Relations, Interface, and Lemma 2 -/

section PASR

/-- Probabilistic alternating simulation relation (PASR) from $\mathcal{M}_2$ to $\mathcal{M}_1$
($\mathcal{M}_2 \preceq_{\mathrm{alt}} \mathcal{M}_1$, `def:PASR`). -/
def IsPASR {X₁ U₁ V₁ X₂ U₂ V₂ L : Type*} [MeasurableSpace X₁] [MeasurableSpace U₁]
    [MeasurableSpace V₁] [MeasurableSpace X₂] [MeasurableSpace U₂] [MeasurableSpace V₂]
    (M₁ : RMDP X₁ U₁ V₁ L) (M₂ : RMDP X₂ U₂ V₂ L) (R : Set (X₁ × X₂)) : Prop :=
  IsSingleValuedRel R ∧
    LiftedRel R M₁.initState.1 M₂.initState.1 ∧
    (∀ x₁ x₂, (x₁, x₂) ∈ R → ∀ u₂ : U₂, ∃ u₁ : U₁, ∀ v₁ : V₁, ∃ v₂ : V₂,
      LiftedRel R (M₁.kernel ((x₁, u₁), v₁)) (M₂.kernel ((x₂, u₂), v₂))) ∧
    (∀ x₁ x₂, (x₁, x₂) ∈ R → M₁.label x₁ = M₂.label x₂)

theorem isPASR_def {X₁ U₁ V₁ X₂ U₂ V₂ L : Type*} [MeasurableSpace X₁] [MeasurableSpace U₁]
    [MeasurableSpace V₁] [MeasurableSpace X₂] [MeasurableSpace U₂] [MeasurableSpace V₂]
    (M₁ : RMDP X₁ U₁ V₁ L) (M₂ : RMDP X₂ U₂ V₂ L) (R : Set (X₁ × X₂)) :
    IsPASR M₁ M₂ R ↔
      IsSingleValuedRel R ∧
      LiftedRel R M₁.initState.1 M₂.initState.1 ∧
      (∀ x₁ x₂, (x₁, x₂) ∈ R → ∀ u₂ : U₂, ∃ u₁ : U₁, ∀ v₁ : V₁, ∃ v₂ : V₂,
        LiftedRel R (M₁.kernel ((x₁, u₁), v₁)) (M₂.kernel ((x₂, u₂), v₂))) ∧
      (∀ x₁ x₂, (x₁, x₂) ∈ R → M₁.label x₁ = M₂.label x₂) :=
  Iff.rfl

/-- For MDPs embedded as singleton-disturbance RMDPs, `IsPASR` reduces to `IsPSR`. -/
theorem isPASR_toRMDP_iff_isPSR {X₁ U₁ X₂ U₂ L : Type*} [MeasurableSpace X₁]
    [MeasurableSpace U₁] [MeasurableSpace X₂] [MeasurableSpace U₂]
    (D₁ : MDP X₁ U₁ L) (D₂ : MDP X₂ U₂ L) (R : Set (X₁ × X₂)) :
    IsPASR D₁.toRMDP D₂.toRMDP R ↔ IsPSR D₁ D₂ R := by
  simp only [isPASR_def, isPSR_def, MDP.toRMDP, Kernel.comap_apply, exists_const, forall_const]

/-- The interface set-valued map $I(x_1, x_2, u_2) \subseteq \mathbb{U}_1$ (`def:interface`). -/
def interfaceSet {X₁ U₁ V₁ X₂ U₂ V₂ L : Type*} [MeasurableSpace X₁] [MeasurableSpace U₁]
    [MeasurableSpace V₁] [MeasurableSpace X₂] [MeasurableSpace U₂] [MeasurableSpace V₂]
    (M₁ : RMDP X₁ U₁ V₁ L) (M₂ : RMDP X₂ U₂ V₂ L) (R : Set (X₁ × X₂))
    (x₁ : X₁) (x₂ : X₂) (u₂ : U₂) : Set U₁ :=
  {u₁ : U₁ | ∀ v₁ : V₁, ∃ v₂ : V₂,
    LiftedRel R (M₁.kernel ((x₁, u₁), v₁)) (M₂.kernel ((x₂, u₂), v₂))}

@[simp]
theorem mem_interfaceSet {X₁ U₁ V₁ X₂ U₂ V₂ L : Type*} [MeasurableSpace X₁] [MeasurableSpace U₁]
    [MeasurableSpace V₁] [MeasurableSpace X₂] [MeasurableSpace U₂] [MeasurableSpace V₂]
    (M₁ : RMDP X₁ U₁ V₁ L) (M₂ : RMDP X₂ U₂ V₂ L) (R : Set (X₁ × X₂))
    (x₁ : X₁) (x₂ : X₂) (u₂ : U₂) (u₁ : U₁) :
    u₁ ∈ interfaceSet M₁ M₂ R x₁ x₂ u₂ ↔
      ∀ v₁ : V₁, ∃ v₂ : V₂,
        LiftedRel R (M₁.kernel ((x₁, u₁), v₁)) (M₂.kernel ((x₂, u₂), v₂)) :=
  Iff.rfl

/-- **Interface nonemptiness (`lemma:nonempty_interface`, repaired)**: if `IsPASR M₁ M₂ R` and
`(x₁, x₂) ∈ R`, then `interfaceSet M₁ M₂ R x₁ x₂ u₂` is nonempty for every `u₂ : U₂`. -/
theorem interfaceSet_nonempty {X₁ U₁ V₁ X₂ U₂ V₂ L : Type*} [MeasurableSpace X₁]
    [MeasurableSpace U₁] [MeasurableSpace V₁] [MeasurableSpace X₂] [MeasurableSpace U₂]
    [MeasurableSpace V₂] (M₁ : RMDP X₁ U₁ V₁ L) (M₂ : RMDP X₂ U₂ V₂ L)
    {R : Set (X₁ × X₂)} (hPASR : IsPASR M₁ M₂ R) {x₁ : X₁} {x₂ : X₂}
    (hx : (x₁, x₂) ∈ R) (u₂ : U₂) :
    (interfaceSet M₁ M₂ R x₁ x₂ u₂).Nonempty :=
  hPASR.2.2.1 x₁ x₂ hx u₂

/-- Along the unique related state `relFun R hPASR.1 x₁`, `interfaceSet` is nonempty for every
`x₁ : X₁` and `u₂ : U₂` (`lemma:nonempty_interface`). -/
theorem interfaceSet_relFun_nonempty {X₁ U₁ V₁ X₂ U₂ V₂ L : Type*} [MeasurableSpace X₁]
    [MeasurableSpace U₁] [MeasurableSpace V₁] [MeasurableSpace X₂] [MeasurableSpace U₂]
    [MeasurableSpace V₂] (M₁ : RMDP X₁ U₁ V₁ L) (M₂ : RMDP X₂ U₂ V₂ L)
    {R : Set (X₁ × X₂)} (hPASR : IsPASR M₁ M₂ R) (x₁ : X₁) (u₂ : U₂) :
    (interfaceSet M₁ M₂ R x₁ (relFun R hPASR.1 x₁) u₂).Nonempty :=
  interfaceSet_nonempty M₁ M₂ hPASR (relFun_mem R hPASR.1 x₁) u₂

/-- **One-step observation equality (`lemma:observations`)**: if `IsPASR M₁ M₂ R`,
`u₂ : U₂`, and `u₁ ∈ interfaceSet M₁ M₂ R x₁ x₂ u₂` (in particular for `(x₁, x₂) ∈ R`), then for
every `v₁ : V₁` there exists `v₂ : V₂` such that for every label subset `S : Set L`, the one-step
probabilities of observing `S` coincide:
`M₁.kernel ((x₁, u₁), v₁) (M₁.label ⁻¹' {S}) = M₂.kernel ((x₂, u₂), v₂) (M₂.label ⁻¹' {S})`. -/
theorem pasr_oneStep_observation {X₁ U₁ V₁ X₂ U₂ V₂ L : Type*} [MeasurableSpace X₁]
    [MeasurableSpace U₁] [MeasurableSpace V₁] [MeasurableSpace X₂] [MeasurableSpace U₂]
    [MeasurableSpace V₂] [Finite L]
    (M₁ : RMDP X₁ U₁ V₁ L) (hM₁_label : Measurable M₁.label)
    (M₂ : RMDP X₂ U₂ V₂ L) (hM₂_label : Measurable M₂.label)
    {R : Set (X₁ × X₂)} (hPASR : IsPASR M₁ M₂ R)
    {x₁ : X₁} {x₂ : X₂} {u₂ : U₂} {u₁ : U₁}
    (hu₁ : u₁ ∈ interfaceSet M₁ M₂ R x₁ x₂ u₂) (v₁ : V₁) :
    ∃ v₂ : V₂, ∀ S : Set L,
      M₁.kernel ((x₁, u₁), v₁) (M₁.label ⁻¹' {S}) =
        M₂.kernel ((x₂, u₂), v₂) (M₂.label ⁻¹' {S}) := by
  obtain ⟨v₂, W, hW, hfst, hsnd, hWR⟩ := hu₁ v₁
  refine ⟨v₂, fun S ↦ ?_⟩
  let H : Set (X₁ × X₂) := {p : X₁ × X₂ | M₁.label p.1 = M₂.label p.2}
  have hH_meas : MeasurableSet H :=
    measurableSet_diagonal.preimage
      ((hM₁_label.comp measurable_fst).prodMk (hM₂_label.comp measurable_snd))
  have hRH : R ⊆ H := fun ⟨a, b⟩ hab ↦ hPASR.2.2.2 a b hab
  have hWH : W H = 1 := le_antisymm prob_le_one (hWR ▸ measure_mono hRH)
  have hWHc : W Hᶜ = 0 := by
    rw [measure_compl hH_meas (measure_ne_top W H), hWH, measure_univ, tsub_self]
  let A₁ : Set X₁ := M₁.label ⁻¹' {S}
  let A₂ : Set X₂ := M₂.label ⁻¹' {S}
  have hA₁ : MeasurableSet A₁ := hM₁_label (measurableSet_singleton S)
  have hA₂ : MeasurableSet A₂ := hM₂_label (measurableSet_singleton S)
  rw [← hfst, Measure.fst_apply hA₁, ← hsnd, Measure.snd_apply hA₂,
    ← Set.prod_univ, ← Set.univ_prod]
  have h1 : W (A₁ ×ˢ Set.univ) = W ((A₁ ×ˢ Set.univ) ∩ H) := by
    have hzero : W ((A₁ ×ˢ Set.univ) \ H) = 0 := measure_mono_null (fun _ hp ↦ hp.2) hWHc
    rw [← measure_inter_add_sdiff (A₁ ×ˢ Set.univ) hH_meas, hzero, add_zero]
  have h2 : W (Set.univ ×ˢ A₂) = W ((Set.univ ×ˢ A₂) ∩ H) := by
    have hzero : W ((Set.univ ×ˢ A₂) \ H) = 0 := measure_mono_null (fun _ hp ↦ hp.2) hWHc
    rw [← measure_inter_add_sdiff (Set.univ ×ˢ A₂) hH_meas, hzero, add_zero]
  have heq : (A₁ ×ˢ Set.univ) ∩ H = (Set.univ ×ˢ A₂) ∩ H := by
    ext ⟨a, b⟩
    simp only [mem_inter_iff, mem_prod, mem_univ, and_true, true_and, H, A₁, A₂,
      mem_preimage, mem_singleton_iff, Set.mem_ofPred_eq]
    exact ⟨fun ⟨ha, hab⟩ ↦ ⟨hab ▸ ha, hab⟩, fun ⟨hb, hab⟩ ↦ ⟨hab.trans hb, hab⟩⟩
  rw [h1, heq, ← h2]

end PASR

/-! ### Example 5: Discrete Alternating-Game PASR -/

section ExamplePASR

/-- Four-state concrete state space for `example:PASR` (`s₀` orange, `sA` blue, and `sA'`, `sB`
pink in `fig:PASR`). -/
inductive Ex4State₁ where
  | s0 | sA | sA' | sB
  deriving DecidableEq

/-- Three-state abstract state space for `example:PASR` (`t₀` orange, `tA` blue, `tB` pink in
`fig:PASR`). -/
inductive Ex4State₂ where
  | t0 | tA | tB
  deriving DecidableEq

instance : Fintype Ex4State₁ :=
  Fintype.ofEquiv (Fin 4)
    { toFun := fun i ↦ match i with
        | ⟨0, _⟩ => .s0 | ⟨1, _⟩ => .sA | ⟨2, _⟩ => .sA' | ⟨3, _⟩ => .sB
      invFun := fun s ↦ match s with
        | .s0 => 0 | .sA => 1 | .sA' => 2 | .sB => 3
      left_inv := fun i ↦ by fin_cases i <;> rfl
      right_inv := fun s ↦ by cases s <;> rfl }

instance : Fintype Ex4State₂ :=
  Fintype.ofEquiv (Fin 3)
    { toFun := fun i ↦ match i with
        | ⟨0, _⟩ => .t0 | ⟨1, _⟩ => .tA | ⟨2, _⟩ => .tB
      invFun := fun t ↦ match t with
        | .t0 => 0 | .tA => 1 | .tB => 2
      left_inv := fun i ↦ by fin_cases i <;> rfl
      right_inv := fun t ↦ by cases t <;> rfl }

instance : MeasurableSpace Ex4State₁ := ⊤
instance : MeasurableSingletonClass Ex4State₁ := ⟨fun _ ↦ trivial⟩
instance : MeasurableSpace Ex4State₂ := ⊤
instance : MeasurableSingletonClass Ex4State₂ := ⟨fun _ ↦ trivial⟩

/-- Labelling function for `example4RMDP₁`. -/
def ex4Label₁ : Ex4State₁ → Set Bool
  | .s0 => ∅
  | .sA => {true}
  | .sA' => {false}
  | .sB => {false}

@[simp] theorem ex4Label₁_s0 : ex4Label₁ .s0 = ∅ := rfl
@[simp] theorem ex4Label₁_sA : ex4Label₁ .sA = {true} := rfl
@[simp] theorem ex4Label₁_sA' : ex4Label₁ .sA' = {false} := rfl
@[simp] theorem ex4Label₁_sB : ex4Label₁ .sB = {false} := rfl

/-- Labelling function for `example4RMDP₂`. -/
def ex4Label₂ : Ex4State₂ → Set Bool
  | .t0 => ∅
  | .tA => {true}
  | .tB => {false}

@[simp] theorem ex4Label₂_t0 : ex4Label₂ .t0 = ∅ := rfl
@[simp] theorem ex4Label₂_tA : ex4Label₂ .tA = {true} := rfl
@[simp] theorem ex4Label₂_tB : ex4Label₂ .tB = {false} := rfl

/-- Deterministic transition map for `example4RMDP₁` matching `fig:PASR`: action `true` ($u_1$)
maps `true` ($v_1$) to `.sA` (blue) and `false` ($v'_1$) to `.sB` (pink); action `false`
($u'_1$) maps both disturbances to `.sA'` (pink). -/
def ex4Next₁ : (Ex4State₁ × Bool) × Bool → Ex4State₁
  | ((.s0, true), true) => .sA
  | ((.s0, true), false) => .sB
  | ((.s0, false), _) => .sA'
  | ((s, _), _) => s

@[simp] theorem ex4Next₁_s0_true_true : ex4Next₁ ((.s0, true), true) = .sA := rfl
@[simp] theorem ex4Next₁_s0_true_false : ex4Next₁ ((.s0, true), false) = .sB := rfl
@[simp] theorem ex4Next₁_s0_false (v : Bool) : ex4Next₁ ((.s0, false), v) = .sA' := rfl
@[simp] theorem ex4Next₁_sA (u v : Bool) : ex4Next₁ ((.sA, u), v) = .sA := rfl
@[simp] theorem ex4Next₁_sA' (u v : Bool) : ex4Next₁ ((.sA', u), v) = .sA' := rfl
@[simp] theorem ex4Next₁_sB (u v : Bool) : ex4Next₁ ((.sB, u), v) = .sB := rfl

/-- Deterministic transition map for `example4RMDP₂` matching `fig:PASR`: action `true` ($u_2$)
maps `true` ($v_2$) to `.tB` (pink) and `false` ($v'_2$) to `.tA` (blue); action `false`
($u'_2$) maps `true` ($v_2$) to `.tA` (blue) and `false` ($v'_2$) to `.tB` (pink). -/
def ex4Next₂ : (Ex4State₂ × Bool) × Bool → Ex4State₂
  | ((.t0, true), false) => .tA
  | ((.t0, true), true) => .tB
  | ((.t0, false), true) => .tA
  | ((.t0, false), false) => .tB
  | ((t, _), _) => t

@[simp] theorem ex4Next₂_t0_true_false : ex4Next₂ ((.t0, true), false) = .tA := rfl
@[simp] theorem ex4Next₂_t0_true_true : ex4Next₂ ((.t0, true), true) = .tB := rfl
@[simp] theorem ex4Next₂_t0_false_true : ex4Next₂ ((.t0, false), true) = .tA := rfl
@[simp] theorem ex4Next₂_t0_false_false : ex4Next₂ ((.t0, false), false) = .tB := rfl
@[simp] theorem ex4Next₂_tA (u v : Bool) : ex4Next₂ ((.tA, u), v) = .tA := rfl
@[simp] theorem ex4Next₂_tB (u v : Bool) : ex4Next₂ ((.tB, u), v) = .tB := rfl

/-- Concrete 1-step RMDP $\mathcal{M}_1$ from `example:PASR` and `fig:PASR`. -/
noncomputable def example4RMDP₁ : RMDP Ex4State₁ Bool Bool Bool where
  initState := ⟨Measure.dirac .s0, inferInstance⟩
  kernel := Kernel.deterministic ex4Next₁ (measurable_of_countable ex4Next₁)
  label := ex4Label₁

@[simp]
theorem example4RMDP₁_initState :
    example4RMDP₁.initState = ⟨Measure.dirac .s0, inferInstance⟩ := rfl

@[simp]
theorem example4RMDP₁_kernel :
    example4RMDP₁.kernel =
      Kernel.deterministic ex4Next₁ (measurable_of_countable ex4Next₁) := rfl

@[simp]
theorem example4RMDP₁_label : example4RMDP₁.label = ex4Label₁ := rfl

/-- Abstract 1-step RMDP $\mathcal{M}_2$ from `example:PASR` and `fig:PASR`. -/
noncomputable def example4RMDP₂ : RMDP Ex4State₂ Bool Bool Bool where
  initState := ⟨Measure.dirac .t0, inferInstance⟩
  kernel := Kernel.deterministic ex4Next₂ (measurable_of_countable ex4Next₂)
  label := ex4Label₂

@[simp]
theorem example4RMDP₂_initState :
    example4RMDP₂.initState = ⟨Measure.dirac .t0, inferInstance⟩ := rfl

@[simp]
theorem example4RMDP₂_kernel :
    example4RMDP₂.kernel =
      Kernel.deterministic ex4Next₂ (measurable_of_countable ex4Next₂) := rfl

@[simp]
theorem example4RMDP₂_label : example4RMDP₂.label = ex4Label₂ := rfl

instance instIsMarkovKernelExample4RMDP₁ : IsMarkovKernel example4RMDP₁.kernel := by
  rw [example4RMDP₁_kernel]
  infer_instance

instance instIsMarkovKernelExample4RMDP₂ : IsMarkovKernel example4RMDP₂.kernel := by
  rw [example4RMDP₂_kernel]
  infer_instance

/-- State-colouring relation $\mathcal{R}$ for `example:PASR` matching `fig:PASR`: `s₀ ~ t₀`
(orange), `sA ~ tA` (blue), and `sA', sB ~ tB` (pink). -/
def example4Rel : Set (Ex4State₁ × Ex4State₂) :=
  {p | match p with
    | (.s0, .t0) => true
    | (.sA, .tA) => true
    | (.sA', .tB) => true
    | (.sA', .tA) => false
    | (.sB, .tB) => true
    | _ => false}

theorem example4Rel_s0_t0 : (Ex4State₁.s0, Ex4State₂.t0) ∈ example4Rel := rfl
theorem example4Rel_sA_tA : (Ex4State₁.sA, Ex4State₂.tA) ∈ example4Rel := rfl
theorem example4Rel_sA'_tB : (Ex4State₁.sA', Ex4State₂.tB) ∈ example4Rel := rfl
theorem example4Rel_sB_tB : (Ex4State₁.sB, Ex4State₂.tB) ∈ example4Rel := rfl

@[simp]
theorem not_example4Rel_sA'_tA : (Ex4State₁.sA', Ex4State₂.tA) ∉ example4Rel := by
  simp [example4Rel]

private def ex4Map : Ex4State₁ → Ex4State₂
  | .s0 => .t0
  | .sA => .tA
  | .sA' => .tB
  | .sB => .tB

private lemma example4Rel_iff (s : Ex4State₁) (t : Ex4State₂) :
    (s, t) ∈ example4Rel ↔ ex4Map s = t := by
  cases s <;> cases t <;> simp [example4Rel, ex4Map]

/-- Formalization of `example:PASR` (`main_CDC.tex` lines 348–363 and `fig:PASR`):
$\mathcal{M}_2 \preceq_{\mathrm{alt}} \mathcal{M}_1$ by choosing $u_1$ (`true`) for both $u_2$
and $u'_2$, with disturbance responses $(u_2, v_1) \mapsto v'_2$, $(u_2, v'_1) \mapsto v_2$,
$(u'_2, v_1) \mapsto v_2$, and $(u'_2, v'_1) \mapsto v'_2$. -/
theorem example_pasr : IsPASR example4RMDP₁ example4RMDP₂ example4Rel := by
  have hsingle : IsSingleValuedRel example4Rel := fun s ↦
    ⟨ex4Map s, (example4Rel_iff s (ex4Map s)).mpr rfl,
      fun t ht ↦ ((example4Rel_iff s t).mp ht).symm⟩
  have hmap_meas : Measurable ex4Map := measurable_of_countable ex4Map
  have hdirac_lift : ∀ s : Ex4State₁,
      LiftedRel example4Rel (Measure.dirac s) (Measure.dirac (ex4Map s)) := fun s ↦
    liftedRel_of_map_eq hmap_meas (Measure.map_dirac' hmap_meas s)
      (fun x ↦ (example4Rel_iff x (ex4Map x)).mpr rfl)
  refine ⟨hsingle, ?_, ?_, ?_⟩
  · simpa [ex4Map] using hdirac_lift .s0
  · intro s t hst u₂
    have ht : ex4Map s = t := (example4Rel_iff s t).mp hst
    subst ht
    refine ⟨true, fun v₁ ↦ ?_⟩
    cases s with
    | s0 =>
      cases u₂ with
      | true =>
        cases v₁ with
        | true =>
          refine ⟨false, ?_⟩
          simpa [Kernel.deterministic_apply, ex4Map] using hdirac_lift .sA
        | false =>
          refine ⟨true, ?_⟩
          simpa [Kernel.deterministic_apply, ex4Map] using hdirac_lift .sB
      | false =>
        cases v₁ with
        | true =>
          refine ⟨true, ?_⟩
          simpa [Kernel.deterministic_apply, ex4Map] using hdirac_lift .sA
        | false =>
          refine ⟨false, ?_⟩
          simpa [Kernel.deterministic_apply, ex4Map] using hdirac_lift .sB
    | sA =>
      refine ⟨true, ?_⟩
      simpa [Kernel.deterministic_apply, ex4Map] using hdirac_lift .sA
    | sA' =>
      refine ⟨true, ?_⟩
      simpa [Kernel.deterministic_apply, ex4Map] using hdirac_lift .sA'
    | sB =>
      refine ⟨true, ?_⟩
      simpa [Kernel.deterministic_apply, ex4Map] using hdirac_lift .sB
  · intro s t hst
    have ht : ex4Map s = t := (example4Rel_iff s t).mp hst
    subst ht
    cases s <;> simp [ex4Map]

/-- Non-degenerate joint-hypothesis witness for `interfaceSet_nonempty`
(`lemma:nonempty_interface`) and `pasr_oneStep_observation` (`lemma:observations`) on
`example:PASR` (`example4RMDP₁`, `example4RMDP₂`, `example4Rel`): certifies non-subsingleton state
spaces, non-identity state merging, distinct state labels, all standing RMDP/PASR Markov kernel
and measurability hypotheses, nonemptiness of `interfaceSet` on related pairs, and one-step
observation distribution equality. -/
theorem example_pasr_oneStep_observation :
    ¬ Subsingleton Ex4State₁ ∧ ¬ Subsingleton Ex4State₂ ∧
    (.s0, .t0) ∈ example4Rel ∧ (.sA, .tA) ∈ example4Rel ∧
    (.sA', .tB) ∈ example4Rel ∧ (.sA', .tA) ∉ example4Rel ∧
    (.sB, .tB) ∈ example4Rel ∧
    example4RMDP₁.label .s0 = ∅ ∧ example4RMDP₁.label .sA = {true} ∧
    example4RMDP₁.label .sA' = {false} ∧ example4RMDP₁.label .sB = {false} ∧
    example4RMDP₁.label .sA ≠ example4RMDP₁.label .sB ∧
    IsMarkovKernel example4RMDP₁.kernel ∧ IsMarkovKernel example4RMDP₂.kernel ∧
    Measurable example4RMDP₁.label ∧ Measurable example4RMDP₂.label ∧
    MeasurableSet example4Rel ∧ IsPASR example4RMDP₁ example4RMDP₂ example4Rel ∧
    (∀ (x₁ : Ex4State₁) (x₂ : Ex4State₂), (x₁, x₂) ∈ example4Rel → ∀ u₂ : Bool,
      (interfaceSet example4RMDP₁ example4RMDP₂ example4Rel x₁ x₂ u₂).Nonempty) ∧
    (∀ (x₁ : Ex4State₁) (x₂ : Ex4State₂) (u₂ u₁ : Bool),
      u₁ ∈ interfaceSet example4RMDP₁ example4RMDP₂ example4Rel x₁ x₂ u₂ →
      ∀ v₁ : Bool, ∃ v₂ : Bool, ∀ S : Set Bool,
        example4RMDP₁.kernel ((x₁, u₁), v₁) (example4RMDP₁.label ⁻¹' {S}) =
          example4RMDP₂.kernel ((x₂, u₂), v₂) (example4RMDP₂.label ⁻¹' {S})) := by
  have hM₁_ker : IsMarkovKernel example4RMDP₁.kernel := inferInstance
  have hM₂_ker : IsMarkovKernel example4RMDP₂.kernel := inferInstance
  have hM₁_label : Measurable example4RMDP₁.label := measurable_of_countable _
  have hM₂_label : Measurable example4RMDP₂.label := measurable_of_countable _
  have hR_meas : MeasurableSet example4Rel := (Set.toFinite example4Rel).measurableSet
  have hPASR : IsPASR example4RMDP₁ example4RMDP₂ example4Rel := example_pasr
  refine ⟨fun h ↦ absurd (@Subsingleton.elim Ex4State₁ h .s0 .sA) (by decide),
    fun h ↦ absurd (@Subsingleton.elim Ex4State₂ h .t0 .tA) (by decide),
    example4Rel_s0_t0, example4Rel_sA_tA, example4Rel_sA'_tB, not_example4Rel_sA'_tA,
    example4Rel_sB_tB, by simp, by simp, by simp, by simp, ?_,
    hM₁_ker, hM₂_ker, hM₁_label, hM₂_label, hR_meas, hPASR,
    fun x₁ x₂ hx u₂ ↦ interfaceSet_nonempty example4RMDP₁ example4RMDP₂ hPASR hx u₂,
    fun x₁ x₂ u₂ u₁ hu₁ v₁ ↦
      pasr_oneStep_observation example4RMDP₁ hM₁_label example4RMDP₂ hM₂_label hPASR hu₁ v₁⟩
  intro h
  simp only [example4RMDP₁_label, ex4Label₁_sA, ex4Label₁_sB] at h
  have hmem : true ∈ ({false} : Set Bool) := h ▸ mem_singleton true
  exact Bool.false_ne_true hmem.symm

end ExamplePASR

end Papers.arxiv_2508_05062

end
