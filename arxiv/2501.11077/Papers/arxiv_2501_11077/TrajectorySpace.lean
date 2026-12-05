module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tiffany Y. Y. Lo, Gesine Reinert, Ruihua
   Zhang, "Isolated vertices in two duplication-divergence models with edge deletion",
   arXiv:2501.11077 (v1), https://arxiv.org/abs/2501.11077. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Probability.Kernel.IonescuTulcea.Traj
public import Mathlib.Probability.Process.Adapted
public import Mathlib.MeasureTheory.Function.LpSpace.Basic

/-!
# Trajectory Sample Space, Shifted Filtration, and Ionescu-Tulcea Step Bridge

Canonical infinite-horizon trajectory sample space, shifted coordinate filtration, finite-prefix
measurability and integrability lemmas, discrete probability weight measures, unit-interval
clamping, and the general Ionescu-Tulcea one-step conditional expectation bridge underlying
Models A and B (`arXiv:2501.11077v1`, under standard Lean axioms).

## Main declarations

* Trajectory space and filtration: `Papers.«arxiv-2501.11077».ddStepOutcome`,
  `Papers.«arxiv-2501.11077».ddTrajSpace`, `Papers.«arxiv-2501.11077».extendPrefix`,
  `Papers.«arxiv-2501.11077».ddFiltration`, `Papers.«arxiv-2501.11077».ddFiltration_of_le`,
  `Papers.«arxiv-2501.11077».ddFiltration_self`,
  `Papers.«arxiv-2501.11077».stronglyMeasurable_ddFiltration_of_factor`,
  `Papers.«arxiv-2501.11077».stronglyMeasurable_ddFiltration_of_congr`,
  `Papers.«arxiv-2501.11077».stronglyMeasurable_ddFiltration_apply_extendPrefix`,
  `Papers.«arxiv-2501.11077».exists_norm_le_of_congr`,
  `Papers.«arxiv-2501.11077».memLp_of_congr`, `Papers.«arxiv-2501.11077».integrable_of_congr`.
* Discrete kernel helpers: `Papers.«arxiv-2501.11077».finiteWeightMeasure`,
  `Papers.«arxiv-2501.11077».isProbabilityMeasure_finiteWeightMeasure`,
  `Papers.«arxiv-2501.11077».integral_finiteWeightMeasure`,
  `Papers.«arxiv-2501.11077».clampUnit`, `Papers.«arxiv-2501.11077».condExp_traj_step`.

## Source correspondence

Corresponds to `arXiv:2501.11077v1` (`arxiv_main.tex`):
* Section 2 (`\label{sec:newmodel}`, lines 214–234): canonical discrete-time sample space and
  one-step Markov transition kernel infrastructure for Models A and B.
* Section 5 (`\label{sec:backhausz}`, line 570): `ddFiltration`, `ddFiltration_of_le`, and
  `ddFiltration_self` (trivial initial `σ`-algebra `ℱ_{m₀} = ⊥`).

-/

public section
noncomputable section

namespace Papers.arxiv_2501_11077

open Finset Filter MeasureTheory Preorder ProbabilityTheory
open scoped ENNReal NNReal Topology

/-! ### 1. Trajectory sample space, canonical filtration, and finite-prefix measurability -/

/-- Step outcome type at step index `n` for initial vertex parameter `m₀`: `Unit` at `n = 0`, and
`Bool × Fin (max m₀ 1 + t) × Bool × (Fin (max m₀ 1 + t) → Bool)` at `n = t + 1`. -/
@[expose] def ddStepOutcome (m₀ : ℕ) : ℕ → Type
  | 0 => Unit
  | t + 1 => Bool × Fin (max m₀ 1 + t) × Bool × (Fin (max m₀ 1 + t) → Bool)

/-- Finite cardinality instance on `ddStepOutcome m₀ n`. -/
instance instFintypeDdStepOutcome (m₀ n : ℕ) : Fintype (ddStepOutcome m₀ n) := by
  cases n with
  | zero => exact inferInstanceAs (Fintype Unit)
  | succ t =>
    exact inferInstanceAs
      (Fintype (Bool × Fin (max m₀ 1 + t) × Bool × (Fin (max m₀ 1 + t) → Bool)))

/-- Decidable equality on `ddStepOutcome m₀ n`. -/
instance instDecidableEqDdStepOutcome (m₀ n : ℕ) : DecidableEq (ddStepOutcome m₀ n) := by
  cases n with
  | zero => exact inferInstanceAs (DecidableEq Unit)
  | succ t =>
    exact inferInstanceAs
      (DecidableEq (Bool × Fin (max m₀ 1 + t) × Bool × (Fin (max m₀ 1 + t) → Bool)))

/-- Default inhabitant of `ddStepOutcome m₀ n`. -/
instance instInhabitedDdStepOutcome (m₀ n : ℕ) : Inhabited (ddStepOutcome m₀ n) := by
  cases n with
  | zero => exact ⟨()⟩
  | succ t => exact ⟨(false, ⟨0, by omega⟩, false, fun _ ↦ false)⟩

/-- Discrete measurable space structure on `ddStepOutcome m₀ n`. -/
instance instMeasurableSpaceDdStepOutcome (m₀ n : ℕ) : MeasurableSpace (ddStepOutcome m₀ n) := by
  cases n with
  | zero => exact inferInstanceAs (MeasurableSpace Unit)
  | succ t =>
    exact inferInstanceAs
      (MeasurableSpace (Bool × Fin (max m₀ 1 + t) × Bool × (Fin (max m₀ 1 + t) → Bool)))

/-- Discrete measurable-set property on `ddStepOutcome m₀ n`. -/
instance instDiscreteMeasurableSpaceDdStepOutcome (m₀ n : ℕ) :
    DiscreteMeasurableSpace (ddStepOutcome m₀ n) := by
  cases n with
  | zero => exact inferInstanceAs (DiscreteMeasurableSpace Unit)
  | succ t =>
    exact inferInstanceAs (DiscreteMeasurableSpace
      (Bool × Fin (max m₀ 1 + t) × Bool × (Fin (max m₀ 1 + t) → Bool)))

/-- Measurable singletons on `ddStepOutcome m₀ n`. -/
instance instMeasurableSingletonClassDdStepOutcome (m₀ n : ℕ) :
    MeasurableSingletonClass (ddStepOutcome m₀ n) :=
  inferInstance

/-- Infinite trajectory sample space `∀ n : ℕ, ddStepOutcome m₀ n` for Models A and B. -/
abbrev ddTrajSpace (m₀ : ℕ) : Type := ∀ n : ℕ, ddStepOutcome m₀ n

/-- Canonical extension of a finite prefix `u : ∀ i : Finset.Iic t, ddStepOutcome m₀ i` to a full
trajectory in `ddTrajSpace m₀` by padding coordinates `> t` with `default`. -/
def extendPrefix {m₀ t : ℕ} (u : ∀ i : Finset.Iic t, ddStepOutcome m₀ i) : ddTrajSpace m₀ :=
  fun n ↦ if h : n ≤ t then u ⟨n, Finset.mem_Iic.mpr h⟩ else default

theorem extendPrefix_def {m₀ t : ℕ} (u : ∀ i : Finset.Iic t, ddStepOutcome m₀ i) :
    extendPrefix u = fun n ↦ if h : n ≤ t then u ⟨n, Finset.mem_Iic.mpr h⟩ else default := by rfl

@[simp] theorem extendPrefix_apply_of_le {m₀ t n : ℕ}
    (u : ∀ i : Finset.Iic t, ddStepOutcome m₀ i) (hn : n ≤ t) :
    extendPrefix u n = u ⟨n, Finset.mem_Iic.mpr hn⟩ := by
  simp [extendPrefix_def, hn]

@[simp] theorem frestrictLe_extendPrefix {m₀ t : ℕ}
    (u : ∀ i : Finset.Iic t, ddStepOutcome m₀ i) :
    frestrictLe t (extendPrefix u) = u := by
  ext ⟨n, hn⟩
  exact extendPrefix_apply_of_le u (Finset.mem_Iic.mp hn)

/-- Canonical shifted coordinate filtration `ℱ_m = piLE (m - m₀)` on `ddTrajSpace m₀`. -/
def ddFiltration (m₀ : ℕ) : Filtration ℕ (inferInstance : MeasurableSpace (ddTrajSpace m₀)) where
  seq m := Filtration.piLE (X := ddStepOutcome m₀) (m - m₀)
  mono' _ _ hm := Filtration.piLE.mono (Nat.sub_le_sub_right hm m₀)
  le' m := Filtration.piLE.le (m - m₀)

theorem ddFiltration_apply (m₀ m : ℕ) :
    ddFiltration m₀ m = Filtration.piLE (X := ddStepOutcome m₀) (m - m₀) := by rfl

private lemma subsingleton_pi_Iic_zero (m₀ : ℕ) :
    Subsingleton (∀ i : Finset.Iic 0, ddStepOutcome m₀ i) :=
  ⟨fun x y ↦ funext fun ⟨i, hi⟩ ↦ by
    have hi0 : i = 0 := Nat.eq_zero_of_le_zero (Finset.mem_Iic.mp hi)
    subst hi0
    change (_ : Unit) = (_ : Unit)
    exact Subsingleton.elim _ _⟩

/-- Up to the initial time `m₀`, `ddFiltration m₀ m` is the trivial `σ`-algebra `⊥`. -/
@[simp] theorem ddFiltration_of_le {m₀ m : ℕ} (hm : m ≤ m₀) :
    ddFiltration m₀ m = ⊥ := by
  rw [ddFiltration_apply, Nat.sub_eq_zero_of_le hm, Filtration.piLE_eq_comap_frestrictLe,
    eq_bot_iff]
  rintro _ ⟨s, _, rfl⟩
  have _ : Subsingleton (∀ i : Finset.Iic 0, ddStepOutcome m₀ i) := subsingleton_pi_Iic_zero m₀
  rcases Subsingleton.set_cases (p := fun t ↦ t = ∅ ∨ t = Set.univ)
    (Or.inl rfl) (Or.inr rfl) s with rfl | rfl
  · exact @MeasurableSet.empty _ ⊥
  · exact @MeasurableSet.univ _ ⊥

/-- At the initial time `m₀`, `ddFiltration m₀ m₀ = ⊥`. -/
theorem ddFiltration_self (m₀ : ℕ) : ddFiltration m₀ m₀ = ⊥ :=
  ddFiltration_of_le le_rfl

private lemma discreteMeasurableSpace_pi_Iic (m₀ t : ℕ) :
    DiscreteMeasurableSpace (∀ i : Finset.Iic t, ddStepOutcome m₀ i) := by
  refine ⟨fun s ↦ ?_⟩
  have hsing : ∀ x : ∀ i : Finset.Iic t, ddStepOutcome m₀ i, MeasurableSet {x} := fun x ↦ by
    have hx : ({x} : Set (∀ i : Finset.Iic t, ddStepOutcome m₀ i)) =
        Set.univ.pi fun i ↦ {x i} := by
      ext y; simp [funext_iff]
    rw [hx]
    exact MeasurableSet.univ_pi fun i ↦ measurableSet_singleton (x i)
  have hs : s = ⋃ x ∈ s, {x} := by ext y; simp
  rw [hs]
  exact MeasurableSet.biUnion s.toFinite.countable fun x _ ↦ hsing x

private def simpleFuncOfFactor {m₀ m : ℕ} {β : Type*}
    (H : (∀ i : Finset.Iic (m - m₀), ddStepOutcome m₀ i) → β) :
    @MeasureTheory.SimpleFunc (ddTrajSpace m₀) (ddFiltration m₀ m) β :=
  @MeasureTheory.SimpleFunc.mk (ddTrajSpace m₀) (ddFiltration m₀ m) β
    (fun ω ↦ H (frestrictLe (m - m₀) ω))
    (fun b ↦ by
      rw [ddFiltration_apply, Filtration.piLE_eq_comap_frestrictLe]
      exact ⟨H ⁻¹' {b},
        @MeasurableSet.of_discrete _ _ (discreteMeasurableSpace_pi_Iic m₀ (m - m₀)) _, rfl⟩)
    ((Set.finite_range H).subset (by rintro _ ⟨ω, rfl⟩; exact ⟨frestrictLe (m - m₀) ω, rfl⟩))

/-- Any function on `ddTrajSpace m₀` that factors through `frestrictLe (m - m₀)` is
`StronglyMeasurable` with respect to `ddFiltration m₀ m`. -/
theorem stronglyMeasurable_ddFiltration_of_factor {m₀ m : ℕ} {β : Type*} [TopologicalSpace β]
    {g : ddTrajSpace m₀ → β}
    {H : (∀ i : Finset.Iic (m - m₀), ddStepOutcome m₀ i) → β}
    (hg : ∀ ω, g ω = H (frestrictLe (m - m₀) ω)) :
    StronglyMeasurable[ddFiltration m₀ m] g := by
  have hg' : g = ⇑(simpleFuncOfFactor (m₀ := m₀) (m := m) H) := funext fun ω ↦ hg ω
  rw [hg']
  exact (simpleFuncOfFactor (m₀ := m₀) (m := m) H).stronglyMeasurable

/-- Any function on `ddTrajSpace m₀` depending only on coordinates `≤ m - m₀` is
`StronglyMeasurable` with respect to `ddFiltration m₀ m`. -/
theorem stronglyMeasurable_ddFiltration_of_congr {m₀ m : ℕ} {β : Type*} [TopologicalSpace β]
    {g : ddTrajSpace m₀ → β}
    (hg : ∀ ω₁ ω₂ : ddTrajSpace m₀, (∀ s ≤ m - m₀, ω₁ s = ω₂ s) → g ω₁ = g ω₂) :
    StronglyMeasurable[ddFiltration m₀ m] g :=
  stronglyMeasurable_ddFiltration_of_factor (H := fun u ↦ g (extendPrefix u)) fun ω ↦
    hg ω (extendPrefix (frestrictLe (m - m₀) ω)) fun s hs ↦ by
      rw [extendPrefix_apply_of_le _ hs]; rfl

/-- Any real-valued `ddFiltration m₀ k`-strongly measurable function agrees on `ω` and
`extendPrefix (frestrictLe (k - m₀) ω)`. -/
theorem stronglyMeasurable_ddFiltration_apply_extendPrefix {m₀ k : ℕ}
    {f : ddTrajSpace m₀ → ℝ} (hf : StronglyMeasurable[ddFiltration m₀ k] f)
    (ω : ddTrajSpace m₀) :
    f (extendPrefix (frestrictLe (k - m₀) ω)) = f ω := by
  have hm : @Measurable _ _ (ddFiltration m₀ k) _ f := hf.measurable
  have hset : @MeasurableSet _ (ddFiltration m₀ k) (f ⁻¹' {f ω}) :=
    hm (measurableSet_singleton (f ω))
  rw [ddFiltration_apply, Filtration.piLE_eq_comap_frestrictLe] at hset
  rcases hset with ⟨S, _, hS⟩
  have hmem : ω ∈ frestrictLe (k - m₀) ⁻¹' S := by rw [hS]; rfl
  have hext : extendPrefix (frestrictLe (k - m₀) ω) ∈ frestrictLe (k - m₀) ⁻¹' S := by
    simpa only [Set.mem_preimage, frestrictLe_extendPrefix] using hmem
  rw [hS] at hext
  exact hext

/-- Any seminormed-group-valued function on `ddTrajSpace m₀` depending only on coordinates
`≤ m - m₀` is uniformly bounded. -/
theorem exists_norm_le_of_congr {m₀ m : ℕ} {β : Type*} [SeminormedAddCommGroup β]
    {g : ddTrajSpace m₀ → β}
    (hg : ∀ ω₁ ω₂ : ddTrajSpace m₀, (∀ s ≤ m - m₀, ω₁ s = ω₂ s) → g ω₁ = g ω₂) :
    ∃ C : ℝ, ∀ ω, ‖g ω‖ ≤ C := by
  let H : (∀ i : Finset.Iic (m - m₀), ddStepOutcome m₀ i) → ℝ := fun u ↦ ‖g (extendPrefix u)‖
  obtain ⟨C, hC⟩ := (Set.finite_range H).bddAbove
  refine ⟨C, fun ω ↦ ?_⟩
  have hω : g ω = g (extendPrefix (frestrictLe (m - m₀) ω)) :=
    hg ω _ fun s hs ↦ by rw [extendPrefix_apply_of_le _ hs]; rfl
  rw [hω]
  exact hC ⟨frestrictLe (m - m₀) ω, rfl⟩

/-- Any Banach-valued function on `ddTrajSpace m₀` depending only on coordinates `≤ m - m₀` lies
in `MemLp g p μ` for every `p : ℝ≥0∞` and finite measure `μ`. -/
theorem memLp_of_congr {m₀ m : ℕ} {β : Type*} [NormedAddCommGroup β]
    {g : ddTrajSpace m₀ → β}
    (hg : ∀ ω₁ ω₂ : ddTrajSpace m₀, (∀ s ≤ m - m₀, ω₁ s = ω₂ s) → g ω₁ = g ω₂)
    (p : ℝ≥0∞) (μ : Measure (ddTrajSpace m₀)) [IsFiniteMeasure μ] :
    MemLp g p μ := by
  obtain ⟨C, hC⟩ := exists_norm_le_of_congr hg
  have hsm := (stronglyMeasurable_ddFiltration_of_congr hg).mono ((ddFiltration m₀).le m)
  exact MemLp.of_bound hsm.aestronglyMeasurable C (Filter.Eventually.of_forall hC)

/-- Any Banach-valued function on `ddTrajSpace m₀` depending only on coordinates `≤ m - m₀` is
`Integrable` under every finite measure `μ`. -/
theorem integrable_of_congr {m₀ m : ℕ} {β : Type*} [NormedAddCommGroup β]
    {g : ddTrajSpace m₀ → β}
    (hg : ∀ ω₁ ω₂ : ddTrajSpace m₀, (∀ s ≤ m - m₀, ω₁ s = ω₂ s) → g ω₁ = g ω₂)
    (μ : Measure (ddTrajSpace m₀)) [IsFiniteMeasure μ] :
    Integrable g μ :=
  memLp_one_iff_integrable.mp (memLp_of_congr hg 1 μ)

/-! ### 2. Discrete weight measures, clamping, and Ionescu-Tulcea step expectation -/

private lemma finset_sum_measure_apply {α ι : Type*} [MeasurableSpace α] (s : Finset ι)
    (μ : ι → Measure α) (A : Set α) :
    (∑ i ∈ s, μ i) A = ∑ i ∈ s, μ i A := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

/-- Finite discrete measure `∑ x : α, ENNReal.ofReal (w x) • Measure.dirac x` on a finite type. -/
def finiteWeightMeasure {α : Type*} [Fintype α] [MeasurableSpace α] (w : α → ℝ) : Measure α :=
  ∑ x : α, ENNReal.ofReal (w x) • Measure.dirac x

theorem finiteWeightMeasure_def {α : Type*} [Fintype α] [MeasurableSpace α] (w : α → ℝ) :
    finiteWeightMeasure w = ∑ x : α, ENNReal.ofReal (w x) • Measure.dirac x := by rfl

/-- `finiteWeightMeasure w` is a probability measure whenever `0 ≤ w x` and `∑ x, w x = 1`. -/
theorem isProbabilityMeasure_finiteWeightMeasure {α : Type*} [Fintype α]
    [MeasurableSpace α] {w : α → ℝ} (hw₀ : ∀ x, 0 ≤ w x) (hw₁ : ∑ x : α, w x = 1) :
    IsProbabilityMeasure (finiteWeightMeasure w) := by
  refine ⟨?_⟩
  rw [finiteWeightMeasure_def, finset_sum_measure_apply]
  simp only [smul_apply, Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ,
    Pi.one_apply, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun x _ ↦ hw₀ x), hw₁, ENNReal.ofReal_one]

/-- Integral against `finiteWeightMeasure w` reduces to the finite weighted sum `∑ x, w x * g x`. -/
theorem integral_finiteWeightMeasure {α : Type*} [Fintype α] [MeasurableSpace α]
    [DiscreteMeasurableSpace α] {w : α → ℝ} (hw₀ : ∀ x, 0 ≤ w x) (g : α → ℝ) :
    ∫ x, g x ∂finiteWeightMeasure w = ∑ x : α, w x * g x := by
  rw [finiteWeightMeasure_def, integral_finsetSum_measure]
  · refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [integral_smul_measure, integral_dirac, smul_eq_mul, ENNReal.toReal_ofReal (hw₀ x)]
  · exact fun x _ ↦ (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top

/-- Projection `max 0 (min 1 x)` clamping a real parameter into `[0, 1]`. -/
def clampUnit (x : ℝ) : ℝ := max 0 (min 1 x)

theorem clampUnit_def (x : ℝ) : clampUnit x = max 0 (min 1 x) := by rfl

/-- `clampUnit x` is nonnegative for every `x : ℝ`. -/
theorem clampUnit_nonneg (x : ℝ) : 0 ≤ clampUnit x := le_max_left 0 _

/-- `clampUnit x` is at most `1` for every `x : ℝ`. -/
theorem clampUnit_le_one (x : ℝ) : clampUnit x ≤ 1 :=
  max_le zero_le_one (min_le_left 1 x)

/-- `clampUnit x = x` whenever `0 ≤ x ≤ 1`. -/
theorem clampUnit_eq_self {x : ℝ} (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1) : clampUnit x = x := by
  rw [clampUnit_def, min_eq_right hx₁, max_eq_right hx₀]

@[simp] theorem clampUnit_idem (x : ℝ) : clampUnit (clampUnit x) = clampUnit x :=
  clampUnit_eq_self (clampUnit_nonneg x) (clampUnit_le_one x)

/-- One-step conditional expectation of `Φ (frestrictLe t ω) (ω (t + 1))` given
`ddFiltration m₀ (m₀ + t)` under `Kernel.traj κ 0 default`. -/
theorem condExp_traj_step {m₀ : ℕ}
    (κ : (t : ℕ) → Kernel (∀ i : Finset.Iic t, ddStepOutcome m₀ i) (ddStepOutcome m₀ (t + 1)))
    [∀ t, IsMarkovKernel (κ t)] (t : ℕ)
    (Φ : (∀ i : Finset.Iic t, ddStepOutcome m₀ i) → ddStepOutcome m₀ (t + 1) → ℝ) :
    (Kernel.traj κ 0 default)[fun ω ↦ Φ (frestrictLe t ω) (ω (t + 1)) |
        ddFiltration m₀ (m₀ + t)] =ᵐ[Kernel.traj κ 0 default]
      fun ω ↦ ∫ y, Φ (frestrictLe t ω) y ∂κ t (frestrictLe t ω) := by
  have hcongr : ∀ ω₁ ω₂ : ddTrajSpace m₀, (∀ s ≤ (m₀ + t + 1) - m₀, ω₁ s = ω₂ s) →
      Φ (frestrictLe t ω₁) (ω₁ (t + 1)) = Φ (frestrictLe t ω₂) (ω₂ (t + 1)) := by
    intro ω₁ ω₂ h
    have hu : frestrictLe t ω₁ = frestrictLe t ω₂ := by
      ext ⟨s, hs⟩
      exact h s (by have := Finset.mem_Iic.mp hs; omega)
    rw [hu, h (t + 1) (by omega)]
  have hint : Integrable (fun ω ↦ Φ (frestrictLe t ω) (ω (t + 1))) (Kernel.traj κ 0 default) :=
    integrable_of_congr hcongr _
  rw [ddFiltration_apply, Nat.add_sub_cancel_left]
  refine (Kernel.condExp_traj (Nat.zero_le t) hint).trans (Filter.Eventually.of_forall fun ω ↦ ?_)
  dsimp only
  set u := frestrictLe t ω
  have hint_u : Integrable (fun y ↦ Φ (frestrictLe t y) (y (t + 1))) (Kernel.traj κ t u) :=
    integrable_of_congr hcongr _
  rw [Kernel.integral_traj u hint_u.aestronglyMeasurable]
  have hupd : ∀ y : ddTrajSpace m₀,
      Φ (frestrictLe t (Function.updateFinset y (Finset.Iic t) u))
        (Function.updateFinset y (Finset.Iic t) u (t + 1)) = Φ u (y (t + 1)) := by
    intro y
    have h1 : frestrictLe t (Function.updateFinset y (Finset.Iic t) u) = u := by
      ext ⟨s, hs⟩
      simp [Function.updateFinset_def, Finset.mem_Iic.mp hs]
    have h2 : Function.updateFinset y (Finset.Iic t) u (t + 1) = y (t + 1) := by
      simp [Function.updateFinset_def]
    rw [h1, h2]
  simp_rw [hupd]
  rw [← integral_map (measurable_pi_apply (t + 1)).aemeasurable
    (Measurable.of_discrete.aestronglyMeasurable)]
  rw [← Kernel.map_apply _ (measurable_pi_apply (t + 1)), Kernel.map_traj_succ_self]

end Papers.arxiv_2501_11077
