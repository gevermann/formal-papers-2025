module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Ferko, James Halverson, "Quantum
   Mechanics and Neural Networks", arXiv:2504.05462 (v1), https://arxiv.org/abs/2504.05462.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_05462.OsterwalderSchrader
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.Probability.ProductMeasure

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Function.FactorsThrough
import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Integration

/-!
# Markov Processes and Reflection Positivity

Formalization of Section 3.3 of Christian Ferko and James Halverson,
*"Quantum Mechanics and Neural Networks"* (`arXiv:2504.05462v1`), proved under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Markov Property (eq. 3.24)**: finite-tuple $\sigma$-algebras `tupleSigma`, single-time
  $\sigma$-algebras `timeSigma`, full past $\sigma$-algebras `pastSigma`, the Markov property
  `IsMarkovProcess`, the past-filtration bridge `IsMarkovProcess.of_pastSigma`, invariance under
  `HasSameFiniteDimLaws` (`HasSameFiniteDimLaws.isMarkovProcess_congr`), and stability under
  time translations and time reflection.
- **Symmetric Markov Implies Reflection Positivity**: conditional
  expectation factorization for positive-time observables
  (`IsMarkovProcess.condExp_future_eq_timeSigma_zero`,
  `IsMarkovProcess.integral_future_mul_past_eq_condExp`) and the general theorem
  `IsMarkovProcess.isReflectionPositive_of_isTimeSymmetric` showing every time-symmetric Markov
  process satisfies Osterwalder–Schrader reflection positivity `(E4)`.
- **Arbitrary-Time Reflection Positivity & Concrete Witness**: reflection positivity about any
  time $t = a$ (`IsMarkovProcess.isReflectionPositive_shifted`,
  `IsMarkovProcess.reflectionPositive_about`) for stationary symmetric Markov processes, together
  with an explicit non-trivial symmetric stationary Markov process `rademacherProcess` on
  `ℝ → Bool` via `Measure.infinitePi`.

## Source correspondence

- `main.tex` (`arXiv:2504.05462v1`):
  - Section 3.3 (`\label{sec:markov}`, lines 698–788):
    - Eq. (3.24) `\label{markov}` (`tupleSigma`, `timeSigma`, `pastSigma`, `IsMarkovProcess`,
      `IsMarkovProcess.of_pastSigma`).
    - Theorem `\label{markov_thm}` (`IsMarkovProcess.isReflectionPositive_of_isTimeSymmetric`),
      including eqs. (756), (771), and (778)
      (`IsMarkovProcess.condExp_future_eq_timeSigma_zero`,
      `IsMarkovProcess.integral_future_mul_past_eq_condExp`,
      `IsMarkovProcess.real_reflectionPositive_strictMono`).
    - Line 787 (`IsMarkovProcess.isReflectionPositive_shifted`,
      `IsMarkovProcess.reflectionPositive_about`,
      `IsMarkovProcess.isEuclideanInvariant_and_isReflectionPositive`).
    - Concrete symmetric stationary Markov witness (`rademacherBoolMeasure`,
      `rademacherPathMeasure`, `rademacherProcess`).

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2504_05462

/-! ### Private measure-theoretic and conditional-expectation helpers -/

section Helpers

private lemma sigmaFinite_trim_of_le {Ω : Type*} {m₀ : MeasurableSpace Ω} {P : Measure Ω}
    [IsFiniteMeasure P] {m : MeasurableSpace Ω} (hm : m ≤ m₀) :
    SigmaFinite (P.trim hm) :=
  (isFiniteMeasure_trim (μ := P) (hm := hm)).toSigmaFinite

private lemma integrable_of_bdd_markov {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {f : Ω → ℝ} (hf : Measurable f) {C : ℝ} (hC : ∀ ω, |f ω| ≤ C) :
    Integrable f P :=
  Integrable.mono' (integrable_const (max C 0)) hf.aestronglyMeasurable
    (Filter.Eventually.of_forall fun ω ↦ by
      rw [Real.norm_eq_abs]; exact (hC ω).trans (le_max_left C 0))

private lemma integrable_mul_of_bdd_markov {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {f g : Ω → ℝ} (hf : Measurable f) {C : ℝ} (hC : ∀ ω, |f ω| ≤ C)
    (hg : Measurable g) {D : ℝ} (hD : ∀ ω, |g ω| ≤ D) :
    Integrable (fun ω ↦ f ω * g ω) P :=
  integrable_of_bdd_markov (P := P) (hf.mul hg) (C := max C 0 * max D 0) fun ω ↦ by
    rw [abs_mul]
    exact mul_le_mul ((hC ω).trans (le_max_left C 0)) ((hD ω).trans (le_max_left D 0))
      (abs_nonneg _) (le_max_right C 0)

private lemma exists_bdd_measurable_comp_of_measurable_comap {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Y Z : Ω → ℝ}
    (hZ_meas : Measurable[MeasurableSpace.comap Y inferInstance] Z)
    {C : ℝ} (hC : 0 ≤ C) (hZ_bdd : ∀ᵐ ω ∂P, |Z ω| ≤ C) :
    ∃ φ : ℝ → ℝ, Measurable φ ∧ (∀ y : ℝ, |φ y| ≤ C) ∧ Z =ᵐ[P] fun ω ↦ φ (Y ω) := by
  obtain ⟨φ₁, hφ₁, h_eq⟩ := Measurable.exists_eq_measurable_comp hZ_meas
  let φ : ℝ → ℝ := fun y ↦ if |φ₁ y| ≤ C then φ₁ y else 0
  have hφ_meas : Measurable φ :=
    hφ₁.ite (measurableSet_le hφ₁.norm measurable_const) measurable_const
  have hφ_bdd : ∀ y : ℝ, |φ y| ≤ C := fun y ↦ by
    dsimp [φ]; split_ifs with h
    · exact h
    · simpa using hC
  refine ⟨φ, hφ_meas, hφ_bdd, ?_⟩
  filter_upwards [hZ_bdd] with ω hω
  have hω' : |φ₁ (Y ω)| ≤ C := by simpa [h_eq] using hω
  dsimp [φ]
  rw [ite_eq_left hω', h_eq, Function.comp_apply]

private lemma condExp_ae_eq_of_tendsto_bdd {Ω : Type*} {m₁ m₂ : MeasurableSpace Ω}
    [m₀ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (hm₁ : m₁ ≤ m₀) (hm₂ : m₂ ≤ m₀)
    {fs : ℕ → Ω → ℝ} {f : Ω → ℝ} {C : ℝ}
    (hfs_meas : ∀ n, Measurable (fs n))
    (hfs_bdd : ∀ n ω, |fs n ω| ≤ C)
    (h_tendsto : ∀ ω, Tendsto (fun n ↦ fs n ω) atTop (𝓝 (f ω)))
    (h_eq : ∀ n, P[fs n | m₁] =ᵐ[P] P[fs n | m₂]) :
    P[f | m₁] =ᵐ[P] P[f | m₂] := by
  have : SigmaFinite (P.trim hm₁) := sigmaFinite_trim_of_le hm₁
  have : SigmaFinite (P.trim hm₂) := sigmaFinite_trim_of_le hm₂
  let C₀ : ℝ := max C 0
  have hbound : ∀ n, ∀ᵐ ω ∂P, ‖fs n ω‖ ≤ C₀ := fun n ↦
    Filter.Eventually.of_forall fun ω ↦ by
      rw [Real.norm_eq_abs]; exact (hfs_bdd n ω).trans (le_max_left C 0)
  have ht1 : Tendsto (fun n ↦ condExpL1 hm₁ P (fs n)) atTop (𝓝 (condExpL1 hm₁ P f)) :=
    tendsto_condExpL1_of_dominated_convergence hm₁ (fun _ ↦ C₀)
      (fun n ↦ (hfs_meas n).aestronglyMeasurable) (integrable_const C₀) hbound
      (Filter.Eventually.of_forall h_tendsto)
  have ht2 : Tendsto (fun n ↦ condExpL1 hm₂ P (fs n)) atTop (𝓝 (condExpL1 hm₂ P f)) :=
    tendsto_condExpL1_of_dominated_convergence hm₂ (fun _ ↦ C₀)
      (fun n ↦ (hfs_meas n).aestronglyMeasurable) (integrable_const C₀) hbound
      (Filter.Eventually.of_forall h_tendsto)
  have hL1_eq : (fun n ↦ condExpL1 hm₁ P (fs n)) = fun n ↦ condExpL1 hm₂ P (fs n) :=
    funext fun n ↦ Lp.ext_iff.mpr
      ((condExp_ae_eq_condExpL1 hm₁ (fs n)).symm.trans
        ((h_eq n).trans (condExp_ae_eq_condExpL1 hm₂ (fs n))))
  rw [hL1_eq] at ht1
  have hlim : condExpL1 hm₂ P f = condExpL1 hm₁ P f := tendsto_nhds_unique ht2 ht1
  refine (condExp_ae_eq_condExpL1 hm₁ f).trans ?_
  rw [← hlim]
  exact (condExp_ae_eq_condExpL1 hm₂ f).symm

end Helpers

/-! ### 1. Finite-Tuple $\sigma$-Algebras and the Markov Property (Section 3.3, eq. 3.24) -/

section MarkovProperty

/-- The $\sigma$-algebra on $\Omega$ generated by the finite tuple of process values
$(X(t_0), \ldots, X(t_{n-1}))$. -/
@[instance_reducible]
def tupleSigma {Ω : Type*} {n : ℕ} (X : ℝ → Ω → ℝ) (t : Fin n → ℝ) : MeasurableSpace Ω :=
  MeasurableSpace.comap (fun ω (i : Fin n) ↦ X (t i) ω) inferInstance

/-- Definitional unfolding of `tupleSigma`. -/
theorem tupleSigma_def {Ω : Type*} {n : ℕ} (X : ℝ → Ω → ℝ) (t : Fin n → ℝ) :
    tupleSigma X t = MeasurableSpace.comap (fun ω (i : Fin n) ↦ X (t i) ω) inferInstance := rfl

/-- The $\sigma$-algebra on $\Omega$ generated by the single-time random variable $X(s)$. -/
@[instance_reducible]
def timeSigma {Ω : Type*} (X : ℝ → Ω → ℝ) (s : ℝ) : MeasurableSpace Ω :=
  MeasurableSpace.comap (X s) inferInstance

/-- Definitional unfolding of `timeSigma`. -/
theorem timeSigma_def {Ω : Type*} (X : ℝ → Ω → ℝ) (s : ℝ) :
    timeSigma X s = MeasurableSpace.comap (X s) inferInstance := rfl

/-- The full past $\sigma$-algebra $\mathcal{F}_{\le s} = \sigma(X(u) : u \le s)$ up to time $s$. -/
@[instance_reducible]
def pastSigma {Ω : Type*} (X : ℝ → Ω → ℝ) (s : ℝ) : MeasurableSpace Ω :=
  ⨆ (u : ℝ) (_ : u ≤ s), timeSigma X u

/-- Definitional unfolding of `pastSigma`. -/
theorem pastSigma_def {Ω : Type*} (X : ℝ → Ω → ℝ) (s : ℝ) :
    pastSigma X s = ⨆ (u : ℝ) (_ : u ≤ s), timeSigma X u := rfl

/-- The single-time $\sigma$-algebra at $t_i$ is contained in `tupleSigma X t`. -/
theorem timeSigma_le_tupleSigma {Ω : Type*} (X : ℝ → Ω → ℝ) {n : ℕ} (t : Fin n → ℝ) (i : Fin n) :
    timeSigma X (t i) ≤ tupleSigma X t := by
  have hcomp : X (t i) = (fun x : Fin n → ℝ ↦ x i) ∘ (fun ω (j : Fin n) ↦ X (t j) ω) := rfl
  rw [timeSigma_def, tupleSigma_def, hcomp, ← MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_mono (measurable_pi_apply i).comap_le

/-- Reindexing a tuple of times yields a sub-$\sigma$-algebra of the original `tupleSigma`. -/
theorem tupleSigma_le_tupleSigma_of_comp {Ω : Type*} (X : ℝ → Ω → ℝ) {m n : ℕ}
    (t : Fin n → ℝ) (ι : Fin m → Fin n) :
    tupleSigma X (t ∘ ι) ≤ tupleSigma X t := by
  have hcomp : (fun ω (j : Fin m) ↦ X ((t ∘ ι) j) ω) =
      (fun x : Fin n → ℝ ↦ fun j : Fin m ↦ x (ι j)) ∘ (fun ω (i : Fin n) ↦ X (t i) ω) := rfl
  rw [tupleSigma_def, tupleSigma_def, hcomp, ← MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_mono
    (Measurable.of_eval fun j ↦ measurable_pi_apply (ι j)).comap_le

/-- Any finite-tuple $\sigma$-algebra with times bounded by $s$ is contained in `pastSigma X s`. -/
theorem tupleSigma_le_pastSigma {Ω : Type*} (X : ℝ → Ω → ℝ) {n : ℕ} (t : Fin n → ℝ) {s : ℝ}
    (ht : ∀ i : Fin n, t i ≤ s) : tupleSigma X t ≤ pastSigma X s := by
  rw [tupleSigma_def]
  refine (@measurable_iff_comap_le Ω (Fin n → ℝ) (pastSigma X s) inferInstance _).mp ?_
  refine (@measurable_pi_iff Ω (Fin n) (fun _ ↦ ℝ) (pastSigma X s) _ _).mpr fun i ↦ ?_
  exact (@measurable_iff_comap_le Ω ℝ (pastSigma X s) inferInstance _).mpr
    (le_iSup₂_of_le (t i) (ht i) le_rfl)

/-- `timeSigma X u` is contained in `pastSigma X s` whenever $u \le s$. -/
theorem timeSigma_le_pastSigma {Ω : Type*} (X : ℝ → Ω → ℝ) {u s : ℝ} (hus : u ≤ s) :
    timeSigma X u ≤ pastSigma X s :=
  le_iSup₂_of_le u hus le_rfl

/-- `tupleSigma X t` is a sub-$\sigma$-algebra of the ambient $\sigma$-algebra when `X` is
measurable. -/
theorem tupleSigma_le_ambient {Ω : Type*} [MeasurableSpace Ω] {X : ℝ → Ω → ℝ}
    (hX : ∀ t : ℝ, Measurable (X t)) {n : ℕ} (t : Fin n → ℝ) :
    tupleSigma X t ≤ ‹MeasurableSpace Ω› :=
  (Measurable.of_eval fun i ↦ hX (t i)).comap_le

/-- `timeSigma X s` is a sub-$\sigma$-algebra of the ambient $\sigma$-algebra when `X` is
measurable. -/
theorem timeSigma_le_ambient {Ω : Type*} [MeasurableSpace Ω] {X : ℝ → Ω → ℝ}
    (hX : ∀ t : ℝ, Measurable (X t)) (s : ℝ) :
    timeSigma X s ≤ ‹MeasurableSpace Ω› :=
  (hX s).comap_le

/-- `pastSigma X s` is a sub-$\sigma$-algebra of the ambient $\sigma$-algebra when `X` is
measurable. -/
theorem pastSigma_le_ambient {Ω : Type*} [MeasurableSpace Ω] {X : ℝ → Ω → ℝ}
    (hX : ∀ t : ℝ, Measurable (X t)) (s : ℝ) :
    pastSigma X s ≤ ‹MeasurableSpace Ω› :=
  iSup₂_le fun u _ ↦ (hX u).comap_le

/-- Time-shifting a process shifts the evaluation times in `tupleSigma`. -/
theorem tupleSigma_shift {Ω : Type*} (X : ℝ → Ω → ℝ) (a : ℝ) {n : ℕ} (t : Fin n → ℝ) :
    tupleSigma (fun u ω ↦ X (u + a) ω) t = tupleSigma X (fun i ↦ t i + a) := rfl

/-- Time-shifting a process shifts the evaluation time in `timeSigma`. -/
theorem timeSigma_shift {Ω : Type*} (X : ℝ → Ω → ℝ) (a s : ℝ) :
    timeSigma (fun u ω ↦ X (u + a) ω) s = timeSigma X (s + a) := rfl

/-- A real-valued stochastic process `X` on `(Ω, P)` is a *Markov process* if for
every strictly increasing tuple $t_0 < t_1 < \cdots < t_n$, every future time $u > t_n$, and
every bounded measurable observable $g : \mathbb{R} \to \mathbb{R}$,
$\mathbb{E}[g(X(u)) \mid X(t_0), \ldots, X(t_n)] = \mathbb{E}[g(X(u)) \mid X(t_n)]$
almost surely. -/
def IsMarkovProcess {Ω : Type*} [MeasurableSpace Ω] (X : ℝ → Ω → ℝ) (P : Measure Ω) : Prop :=
  ∀ (n : ℕ) (t : Fin (n + 1) → ℝ), StrictMono t →
    ∀ u : ℝ, t (Fin.last n) < u →
      ∀ g : ℝ → ℝ, Measurable g → (∃ C : ℝ, ∀ x, |g x| ≤ C) →
        P[fun ω ↦ g (X u ω) | tupleSigma X t] =ᵐ[P]
          P[fun ω ↦ g (X u ω) | timeSigma X (t (Fin.last n))]

/-- Definitional unfolding of `IsMarkovProcess`. -/
theorem isMarkovProcess_def {Ω : Type*} [MeasurableSpace Ω] (X : ℝ → Ω → ℝ) (P : Measure Ω) :
    IsMarkovProcess X P =
      (∀ (n : ℕ) (t : Fin (n + 1) → ℝ), StrictMono t →
        ∀ u : ℝ, t (Fin.last n) < u →
          ∀ g : ℝ → ℝ, Measurable g → (∃ C : ℝ, ∀ x, |g x| ≤ C) →
            P[fun ω ↦ g (X u ω) | tupleSigma X t] =ᵐ[P]
              P[fun ω ↦ g (X u ω) | timeSigma X (t (Fin.last n))]) := rfl

/-- Characterization of `IsMarkovProcess`. -/
@[simp, grind =] theorem isMarkovProcess_iff {Ω : Type*} [MeasurableSpace Ω] {X : ℝ → Ω → ℝ}
    {P : Measure Ω} :
    IsMarkovProcess X P ↔
      ∀ (n : ℕ) (t : Fin (n + 1) → ℝ), StrictMono t →
        ∀ u : ℝ, t (Fin.last n) < u →
          ∀ g : ℝ → ℝ, Measurable g → (∃ C : ℝ, ∀ x, |g x| ≤ C) →
            P[fun ω ↦ g (X u ω) | tupleSigma X t] =ᵐ[P]
              P[fun ω ↦ g (X u ω) | timeSigma X (t (Fin.last n))] := Iff.rfl

/-- Bridge from the full past $\sigma$-algebra Markov property to `IsMarkovProcess`: if
conditioning future observables $g(X(u))$ ($u > s$) on $\mathcal{F}_{\le s}$ agrees almost
surely with conditioning on $\sigma(X(s))$, then `X` satisfies `IsMarkovProcess X P` by the
tower property of conditional expectation. -/
theorem IsMarkovProcess.of_pastSigma {Ω : Type*} [MeasurableSpace Ω] {X : ℝ → Ω → ℝ}
    {P : Measure Ω} [IsProbabilityMeasure P] (hX : ∀ t : ℝ, Measurable (X t))
    (hpast : ∀ s u : ℝ, s < u → ∀ g : ℝ → ℝ, Measurable g → (∃ C : ℝ, ∀ x, |g x| ≤ C) →
      P[fun ω ↦ g (X u ω) | pastSigma X s] =ᵐ[P] P[fun ω ↦ g (X u ω) | timeSigma X s]) :
    IsMarkovProcess X P := by
  intro n t ht u hu g hg hgb
  set s : ℝ := t (Fin.last n)
  have hm₁ : tupleSigma X t ≤ ‹MeasurableSpace Ω› := tupleSigma_le_ambient hX t
  have hm₂ : pastSigma X s ≤ ‹MeasurableSpace Ω› := pastSigma_le_ambient hX s
  have hm₀₁ : timeSigma X s ≤ tupleSigma X t := timeSigma_le_tupleSigma X t (Fin.last n)
  have hm₁₂ : tupleSigma X t ≤ pastSigma X s :=
    tupleSigma_le_pastSigma X t fun i ↦ ht.monotone (Fin.le_last i)
  have : SigmaFinite (P.trim hm₁) := sigmaFinite_trim_of_le hm₁
  have : SigmaFinite (P.trim hm₂) := sigmaFinite_trim_of_le hm₂
  have h1 : P[P[fun ω ↦ g (X u ω) | pastSigma X s] | tupleSigma X t] =ᵐ[P]
      P[fun ω ↦ g (X u ω) | tupleSigma X t] :=
    condExp_condExp_of_le hm₁₂ hm₂
  have h2 : P[P[fun ω ↦ g (X u ω) | pastSigma X s] | tupleSigma X t] =ᵐ[P]
      P[P[fun ω ↦ g (X u ω) | timeSigma X s] | tupleSigma X t] :=
    condExp_congr_ae (hpast s u hu g hg hgb)
  have h3 : P[P[fun ω ↦ g (X u ω) | timeSigma X s] | tupleSigma X t] =
      P[fun ω ↦ g (X u ω) | timeSigma X s] :=
    condExp_of_stronglyMeasurable hm₁ (stronglyMeasurable_condExp.mono hm₀₁) integrable_condExp
  exact h1.symm.trans (h2.trans (EventuallyEq.of_eq h3))

private lemma HasSameFiniteDimLaws.isMarkovProcess_mp {Ω Ω' : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] {X : ℝ → Ω → ℝ} {P : Measure Ω} {Y : ℝ → Ω' → ℝ} {P' : Measure Ω'}
    [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    (h : HasSameFiniteDimLaws X P Y P') (hX : ∀ t : ℝ, Measurable (X t))
    (hY : ∀ t : ℝ, Measurable (Y t)) (hM : IsMarkovProcess X P) :
    IsMarkovProcess Y P' := by
  intro n t ht u hu g hg ⟨C, hC⟩
  let C₀ : ℝ := max C 0
  have hC₀ : 0 ≤ C₀ := le_max_right C 0
  have hg_bddX : ∀ ω, |g (X u ω)| ≤ C₀ := fun ω ↦ (hC (X u ω)).trans (le_max_left C 0)
  have hg_bddY : ∀ ω', |g (Y u ω')| ≤ C₀ := fun ω' ↦ (hC (Y u ω')).trans (le_max_left C 0)
  have hce_bdd : ∀ᵐ ω ∂P, |P[fun ω ↦ g (X u ω) | timeSigma X (t (Fin.last n))] ω| ≤ C₀ :=
    ae_bdd_abs_condExp_of_ae_bdd_abs (Filter.Eventually.of_forall hg_bddX)
  have hce_meas : Measurable[timeSigma X (t (Fin.last n))]
      (P[fun ω ↦ g (X u ω) | timeSigma X (t (Fin.last n))]) :=
    stronglyMeasurable_condExp.measurable
  obtain ⟨φ, hφ_meas, hφ_bdd, hφ_ae⟩ :=
    exists_bdd_measurable_comp_of_measurable_comap hce_meas hC₀ hce_bdd
  have hφ_tuple : P[fun ω ↦ g (X u ω) | tupleSigma X t] =ᵐ[P]
      fun ω ↦ φ (X (t (Fin.last n)) ω) :=
    (hM n t ht u hu g hg ⟨C, hC⟩).trans hφ_ae
  have hm_tupX : tupleSigma X t ≤ ‹MeasurableSpace Ω› := tupleSigma_le_ambient hX t
  have hm_tupY : tupleSigma Y t ≤ ‹MeasurableSpace Ω'› := tupleSigma_le_ambient hY t
  have hm_timY : timeSigma Y (t (Fin.last n)) ≤ ‹MeasurableSpace Ω'› :=
    timeSigma_le_ambient hY (t (Fin.last n))
  have : SigmaFinite (P.trim hm_tupX) := sigmaFinite_trim_of_le hm_tupX
  have : SigmaFinite (P'.trim hm_tupY) := sigmaFinite_trim_of_le hm_tupY
  have : SigmaFinite (P'.trim hm_timY) := sigmaFinite_trim_of_le hm_timY
  have hφ_sm_timY : StronglyMeasurable[timeSigma Y (t (Fin.last n))]
      (fun ω' ↦ φ (Y (t (Fin.last n)) ω')) := by
    have hm : @Measurable Ω' ℝ (timeSigma Y (t (Fin.last n))) inferInstance
        (φ ∘ Y (t (Fin.last n))) :=
      hφ_meas.comp (measurable_iff_comap_le.mpr le_rfl)
    exact hm.stronglyMeasurable
  have hφ_sm_tupY : StronglyMeasurable[tupleSigma Y t] (fun ω' ↦ φ (Y (t (Fin.last n)) ω')) :=
    hφ_sm_timY.mono (timeSigma_le_tupleSigma Y t (Fin.last n))
  have hint_gY : Integrable (fun ω' ↦ g (Y u ω')) P' :=
    integrable_of_bdd_markov (hg.comp (hY u)) hg_bddY
  have hint_φY : Integrable (fun ω' ↦ φ (Y (t (Fin.last n)) ω')) P' :=
    integrable_of_bdd_markov (hφ_meas.comp (hY (t (Fin.last n)))) fun ω' ↦ hφ_bdd _
  have hY_tup : (fun ω' ↦ φ (Y (t (Fin.last n)) ω')) =ᵐ[P']
      P'[fun ω' ↦ g (Y u ω') | tupleSigma Y t] := by
    refine ae_eq_condExp_of_forall_setIntegral_eq hm_tupY hint_gY
      (fun _ _ _ ↦ hint_φY.integrableOn) (fun s hs _ ↦ ?_) hφ_sm_tupY.aestronglyMeasurable
    obtain ⟨B, hB, rfl⟩ := hs
    let times : Fin (n + 2) → ℝ := Fin.snoc t u
    let Ψ₁ : (Fin (n + 2) → ℝ) → ℝ := fun z ↦
      B.indicator (1 : (Fin (n + 1) → ℝ) → ℝ) (fun i ↦ z (Fin.castSucc i)) *
        φ (z (Fin.last n).castSucc)
    let Ψ₂ : (Fin (n + 2) → ℝ) → ℝ := fun z ↦
      B.indicator (1 : (Fin (n + 1) → ℝ) → ℝ) (fun i ↦ z (Fin.castSucc i)) *
        g (z (Fin.last (n + 1)))
    have hB_ind : Measurable (B.indicator (1 : (Fin (n + 1) → ℝ) → ℝ)) :=
      (measurable_const : Measurable fun _ : Fin (n + 1) → ℝ ↦ (1 : ℝ)).indicator hB
    have hΨ₁ : Measurable Ψ₁ :=
      (hB_ind.comp (Measurable.of_eval fun i ↦ measurable_pi_apply _)).mul
        (hφ_meas.comp (measurable_pi_apply _))
    have hΨ₂ : Measurable Ψ₂ :=
      (hB_ind.comp (Measurable.of_eval fun i ↦ measurable_pi_apply _)).mul
        (hg.comp (measurable_pi_apply _))
    let sX : Set Ω := (fun ω (i : Fin (n + 1)) ↦ X (t i) ω) ⁻¹' B
    have hsX : MeasurableSet[tupleSigma X t] sX := ⟨B, hB, rfl⟩
    have hind_eq_Y (fY : Ω' → ℝ) (ω' : Ω') :
        ((fun ω' (i : Fin (n + 1)) ↦ Y (t i) ω') ⁻¹' B).indicator fY ω' =
          B.indicator (1 : (Fin (n + 1) → ℝ) → ℝ) (fun i ↦ Y (t i) ω') * fY ω' := by
      by_cases hmem : (fun i ↦ Y (t i) ω') ∈ B <;> simp [hmem]
    have hind_eq_X (fX : Ω → ℝ) (ω : Ω) :
        (sX.indicator fX) ω =
          B.indicator (1 : (Fin (n + 1) → ℝ) → ℝ) (fun i ↦ X (t i) ω) * fX ω := by
      by_cases hmem : (fun i ↦ X (t i) ω) ∈ B <;> simp [sX, hmem]
    have h_lhs : (∫ ω' in (fun ω' i ↦ Y (t i) ω') ⁻¹' B, φ (Y (t (Fin.last n)) ω') ∂P') =
        ∫ ω in sX, φ (X (t (Fin.last n)) ω) ∂P := by
      rw [← integral_indicator ((hm_tupY _ ⟨B, hB, rfl⟩)),
        ← integral_indicator (hm_tupX sX hsX)]
      simp_rw [hind_eq_Y, hind_eq_X]
      have hcomp := h.integral_comp hX hY times (φ := Ψ₁) hΨ₁
      dsimp only [Function.comp_apply, Ψ₁] at hcomp
      simp only [times, Fin.snoc_castSucc] at hcomp
      exact hcomp.symm
    have h_rhs : (∫ ω' in (fun ω' i ↦ Y (t i) ω') ⁻¹' B, g (Y u ω') ∂P') =
        ∫ ω in sX, g (X u ω) ∂P := by
      rw [← integral_indicator ((hm_tupY _ ⟨B, hB, rfl⟩)),
        ← integral_indicator (hm_tupX sX hsX)]
      simp_rw [hind_eq_Y, hind_eq_X]
      have hcomp := h.integral_comp hX hY times (φ := Ψ₂) hΨ₂
      dsimp only [Function.comp_apply, Ψ₂] at hcomp
      simp only [times, Fin.snoc_castSucc, Fin.snoc_last] at hcomp
      exact hcomp.symm
    have hint_gX : Integrable (fun ω ↦ g (X u ω)) P :=
      integrable_of_bdd_markov (P := P) (f := fun ω ↦ g (X u ω)) (hg.comp (hX u)) hg_bddX
    rw [h_lhs, h_rhs, ← setIntegral_condExp hm_tupX hint_gX hsX]
    exact setIntegral_congr_ae (hm_tupX sX hsX) (hφ_tuple.mono fun ω hω _ ↦ hω.symm)
  have hY_tim : (fun ω' ↦ φ (Y (t (Fin.last n)) ω')) =ᵐ[P']
      P'[fun ω' ↦ g (Y u ω') | timeSigma Y (t (Fin.last n))] := by
    have h1 : P'[P'[fun ω' ↦ g (Y u ω') | tupleSigma Y t] | timeSigma Y (t (Fin.last n))] =ᵐ[P']
        P'[fun ω' ↦ g (Y u ω') | timeSigma Y (t (Fin.last n))] :=
      condExp_condExp_of_le (timeSigma_le_tupleSigma Y t (Fin.last n)) hm_tupY
    have h2 : P'[fun ω' ↦ φ (Y (t (Fin.last n)) ω') | timeSigma Y (t (Fin.last n))] =ᵐ[P']
        P'[P'[fun ω' ↦ g (Y u ω') | tupleSigma Y t] | timeSigma Y (t (Fin.last n))] :=
      condExp_congr_ae hY_tup
    have h3 : P'[fun ω' ↦ φ (Y (t (Fin.last n)) ω') | timeSigma Y (t (Fin.last n))] =
        fun ω' ↦ φ (Y (t (Fin.last n)) ω') :=
      condExp_of_stronglyMeasurable hm_timY hφ_sm_timY hint_φY
    rw [h3] at h2
    exact h2.trans h1
  exact hY_tup.symm.trans hY_tim

/-- The Markov property `IsMarkovProcess` is invariant under `HasSameFiniteDimLaws` for
measurable processes on probability spaces. -/
theorem HasSameFiniteDimLaws.isMarkovProcess_congr {Ω Ω' : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] {X : ℝ → Ω → ℝ} {P : Measure Ω} {Y : ℝ → Ω' → ℝ} {P' : Measure Ω'}
    [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    (h : HasSameFiniteDimLaws X P Y P') (hX : ∀ t : ℝ, Measurable (X t))
    (hY : ∀ t : ℝ, Measurable (Y t)) :
    IsMarkovProcess X P ↔ IsMarkovProcess Y P' :=
  ⟨h.isMarkovProcess_mp hX hY, h.symm.isMarkovProcess_mp hY hX⟩

/-- Time-shifting a Markov process by any $a \in \mathbb{R}$ preserves `IsMarkovProcess`. -/
theorem IsMarkovProcess.shift {Ω : Type*} [MeasurableSpace Ω] {X : ℝ → Ω → ℝ} {P : Measure Ω}
    (h : IsMarkovProcess X P) (a : ℝ) :
    IsMarkovProcess (fun t ω ↦ X (t + a) ω) P := by
  intro n t ht u hu g hg hgb
  rw [tupleSigma_shift, timeSigma_shift]
  exact h n (fun i ↦ t i + a) (fun _ _ hij ↦ by linarith [ht hij])
    (u + a) (by linarith [hu]) g hg hgb

/-- Time-shifting a stationary process by any $a \in \mathbb{R}$ preserves `IsStationary`. -/
theorem IsStationary.shift {Ω : Type*} [MeasurableSpace Ω] {X : ℝ → Ω → ℝ} {P : Measure Ω}
    (h : IsStationary X P) (a : ℝ) :
    IsStationary (fun t ω ↦ X (t + a) ω) P := by
  intro τ n t
  refine (h a n t).symm.trans ?_
  have heq : (fun ω (i : Fin n) ↦ X ((t i + τ) + a) ω) =
      fun ω (i : Fin n) ↦ X (t i + (τ + a)) ω := by
    ext ω i; rw [add_assoc]
  rw [heq]
  exact h (τ + a) n t

/-- Time-shifting a stationary time-symmetric process by any $a \in \mathbb{R}$ preserves
`IsTimeSymmetric`. -/
theorem IsTimeSymmetric.shift_of_isStationary {Ω : Type*} [MeasurableSpace Ω] {X : ℝ → Ω → ℝ}
    {P : Measure Ω} (hsym : IsTimeSymmetric X P) (hstat : IsStationary X P) (a : ℝ) :
    IsTimeSymmetric (fun t ω ↦ X (t + a) ω) P := by
  intro n t
  exact (hstat a n t).symm.trans ((hsym n t).trans (hstat a n fun i ↦ -t i))

/-- Time-shifting a Euclidean-invariant process by any $a \in \mathbb{R}$ preserves
`IsEuclideanInvariant`. -/
theorem IsEuclideanInvariant.shift {Ω : Type*} [MeasurableSpace Ω] {X : ℝ → Ω → ℝ} {P : Measure Ω}
    (h : IsEuclideanInvariant X P) (a : ℝ) :
    IsEuclideanInvariant (fun t ω ↦ X (t + a) ω) P :=
  isEuclideanInvariant_iff_stationary_and_timeSymmetric.mpr
    ⟨h.isStationary.shift a, h.isTimeSymmetric.shift_of_isStationary h.isStationary a⟩

/-- Time-reflection preserves `IsStationary`. -/
theorem IsStationary.reflect {Ω : Type*} [MeasurableSpace Ω] {X : ℝ → Ω → ℝ} {P : Measure Ω}
    (h : IsStationary X P) :
    IsStationary (fun t ω ↦ X (-t) ω) P := by
  intro τ n t
  have heq : (fun ω (i : Fin n) ↦ X (-(t i + τ)) ω) =
      fun ω (i : Fin n) ↦ X (-t i + (-τ)) ω := by
    ext ω i; congr 1; ring
  rw [heq]
  exact h (-τ) n (fun i ↦ -t i)

/-- Time-reflection preserves `IsTimeSymmetric`. -/
theorem IsTimeSymmetric.reflect {Ω : Type*} [MeasurableSpace Ω] {X : ℝ → Ω → ℝ} {P : Measure Ω}
    (h : IsTimeSymmetric X P) :
    IsTimeSymmetric (fun t ω ↦ X (-t) ω) P := by
  intro n t
  have heq : (fun ω (i : Fin n) ↦ X (- -t i) ω) = fun ω (i : Fin n) ↦ X (t i) ω := by
    ext ω i; simp
  rw [heq]
  exact (h n t).symm

/-- Time-reflection preserves `IsMarkovProcess` for measurable time-symmetric processes on
probability spaces. -/
theorem IsMarkovProcess.reflect_of_isTimeSymmetric {Ω : Type*} [MeasurableSpace Ω]
    {X : ℝ → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : ∀ t : ℝ, Measurable (X t)) (hmarkov : IsMarkovProcess X P)
    (hsym : IsTimeSymmetric X P) :
    IsMarkovProcess (fun t ω ↦ X (-t) ω) P :=
  (hsym.isMarkovProcess_congr hX fun t ↦ hX (-t)).mp hmarkov

end MarkovProperty

/-! ### 2. Symmetric Markov Processes Are Reflection Positive (Theorem `\label{markov_thm}`) -/

section ReflectionPositivity

/-- The ordered past-and-present tuple $(-s_{m-1}, \ldots, -s_0, 0)$ associated with a positive
tuple $s : \mathrm{Fin}\,m \to \mathbb{R}$. -/
def pastTimes {m : ℕ} (s : Fin m → ℝ) : Fin (m + 1) → ℝ :=
  Fin.lastCases 0 (fun j ↦ -s (Fin.rev j))

@[simp] theorem pastTimes_castSucc {m : ℕ} (s : Fin m → ℝ) (j : Fin m) :
    pastTimes s (Fin.castSucc j) = -s (Fin.rev j) := by
  simp [pastTimes]

@[simp] theorem pastTimes_last {m : ℕ} (s : Fin m → ℝ) :
    pastTimes s (Fin.last m) = 0 := by
  simp [pastTimes]

/-- When $0 < s_0 < \cdots < s_{m-1}$, the tuple `pastTimes s` is strictly increasing. -/
theorem strictMono_pastTimes {m : ℕ} {s : Fin m → ℝ} (hs_mono : StrictMono s)
    (hs_pos : ∀ j : Fin m, 0 < s j) :
    StrictMono (pastTimes s) := by
  intro a b hab
  revert hab
  refine Fin.lastCases ?_ (fun j₂ ↦ ?_) b
  · intro hab
    obtain ⟨j₁, rfl⟩ := Fin.exists_castSucc_eq.mpr hab.ne
    simp [hs_pos (Fin.rev j₁)]
  · refine Fin.lastCases ?_ (fun j₁ hab ↦ ?_) a
    · intro hab
      exact absurd hab (not_lt.mpr (Fin.le_last _))
    · simp only [pastTimes_castSucc, neg_lt_neg_iff]
      exact hs_mono (Fin.rev_lt_rev.mpr (Fin.castSucc_lt_castSucc_iff.mp hab))

/-- The negative-time tuple $(-s_0, \ldots, -s_{m-1})$ is measurable with respect to
`tupleSigma X (pastTimes s)`. -/
theorem tupleSigma_neg_le_tupleSigma_pastTimes {Ω : Type*} (X : ℝ → Ω → ℝ) {m : ℕ}
    (s : Fin m → ℝ) :
    tupleSigma X (fun j ↦ -s j) ≤ tupleSigma X (pastTimes s) := by
  have hcomp :
      (fun j : Fin m ↦ -s j) = pastTimes s ∘ (fun j : Fin m ↦ Fin.castSucc (Fin.rev j)) := by
    ext j; simp
  rw [hcomp]
  exact tupleSigma_le_tupleSigma_of_comp X (pastTimes s) _

private lemma strictMono_snoc_of_lt_last {r : ℕ} {p : Fin (r + 1) → ℝ} (hp : StrictMono p)
    {u : ℝ} (hu : p (Fin.last r) < u) :
    StrictMono (Fin.snoc p u) := by
  intro a b hab
  revert hab
  refine Fin.lastCases ?_ (fun j₂ ↦ ?_) b
  · intro hab
    obtain ⟨j₁, rfl⟩ := Fin.exists_castSucc_eq.mpr hab.ne
    rw [Fin.snoc_castSucc, Fin.snoc_last]
    exact (hp.monotone (Fin.le_last j₁)).trans_lt hu
  · refine Fin.lastCases ?_ (fun j₁ hab ↦ ?_) a
    · intro hab
      exact absurd hab (not_lt.mpr (Fin.le_last _))
    · rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
      exact hp (Fin.castSucc_lt_castSucc_iff.mp hab)

private lemma prod_abs_le_prod_max {k : ℕ} (g : Fin k → ℝ → ℝ) (C : Fin k → ℝ)
    (hC : ∀ j x, |g j x| ≤ C j) (x : Fin k → ℝ) :
    |∏ j : Fin k, g j (x j)| ≤ ∏ j : Fin k, max (C j) 0 := by
  rw [Finset.abs_prod]
  have h : ∀ s : Finset (Fin k), ∏ j ∈ s, |g j (x j)| ≤ ∏ j ∈ s, max (C j) 0 := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha]
      exact mul_le_mul ((hC a (x a)).trans (le_max_left (C a) 0)) ih
        (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _) (le_max_right (C a) 0)
  exact h Finset.univ

/-- Factorization of conditional expectations of future product observables given any past tuple
ending at time $0$: for $0 < s_0 < \cdots < s_{k-1}$ and $p_0 < \cdots < p_r = 0$,
$\mathbb{E}[\prod_{j} g_j(X(s_j)) \mid X(p_0), \ldots, X(p_r)] =
\mathbb{E}[\prod_{j} g_j(X(s_j)) \mid X(0)]$ almost surely. -/
theorem IsMarkovProcess.condExp_prod_future_eq_timeSigma_zero {Ω : Type*} [MeasurableSpace Ω]
    {X : ℝ → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : ∀ t : ℝ, Measurable (X t)) (hmarkov : IsMarkovProcess X P) :
    ∀ (k : ℕ) (s : Fin k → ℝ), StrictMono s → (∀ j : Fin k, 0 < s j) →
      ∀ (r : ℕ) (p : Fin (r + 1) → ℝ), StrictMono p → p (Fin.last r) = 0 →
        ∀ (g : Fin k → ℝ → ℝ), (∀ j, Measurable (g j)) → (∀ j, ∃ C, ∀ x, |g j x| ≤ C) →
          P[fun ω ↦ ∏ j : Fin k, g j (X (s j) ω) | tupleSigma X p] =ᵐ[P]
            P[fun ω ↦ ∏ j : Fin k, g j (X (s j) ω) | timeSigma X 0] := by
  intro k
  induction k generalizing X with
  | zero =>
    intro s _ _ r p _ _ g _ _
    have hm_tup : tupleSigma X p ≤ ‹MeasurableSpace Ω› := tupleSigma_le_ambient hX p
    have hm_tim : timeSigma X 0 ≤ ‹MeasurableSpace Ω› := timeSigma_le_ambient hX 0
    simp only [Finset.univ_eq_empty, Finset.prod_empty]
    rw [condExp_const hm_tup (1 : ℝ), condExp_const hm_tim (1 : ℝ)]
  | succ k ih =>
    intro s hs_mono hs_pos r p hp_mono hp_last g hg_meas hg_bdd
    choose C hC using hg_bdd
    let F_past : Ω → ℝ := fun ω ↦ g 0 (X (s 0) ω)
    let F_fut : Ω → ℝ := fun ω ↦ ∏ j : Fin k, g j.succ (X (s j.succ) ω)
    have hprod_eq : (fun ω ↦ ∏ j : Fin (k + 1), g j (X (s j) ω)) = fun ω ↦ F_past ω * F_fut ω := by
      ext ω; exact Fin.prod_univ_succ fun j ↦ g j (X (s j) ω)
    rw [hprod_eq]
    let p' : Fin ((r + 1) + 1) → ℝ := Fin.snoc p (s 0)
    have hp'_mono : StrictMono p' := strictMono_snoc_of_lt_last hp_mono (hp_last.symm ▸ hs_pos 0)
    have hm_p_p' : tupleSigma X p ≤ tupleSigma X p' := by
      have hp_comp : p = p' ∘ Fin.castSucc := by ext i; simp [p']
      rw [hp_comp]
      exact tupleSigma_le_tupleSigma_of_comp X p' Fin.castSucc
    have hm_s0_p' : timeSigma X (s 0) ≤ tupleSigma X p' := by
      have hs0 : s 0 = p' (Fin.last (r + 1)) := by simp [p']
      rw [hs0]
      exact timeSigma_le_tupleSigma X p' (Fin.last (r + 1))
    have hm_p : tupleSigma X p ≤ ‹MeasurableSpace Ω› := tupleSigma_le_ambient hX p
    have hm_p' : tupleSigma X p' ≤ ‹MeasurableSpace Ω› := tupleSigma_le_ambient hX p'
    have hm_s0 : timeSigma X (s 0) ≤ ‹MeasurableSpace Ω› := timeSigma_le_ambient hX (s 0)
    have hm_0 : timeSigma X 0 ≤ ‹MeasurableSpace Ω› := timeSigma_le_ambient hX 0
    have : SigmaFinite (P.trim hm_p) := sigmaFinite_trim_of_le hm_p
    have : SigmaFinite (P.trim hm_p') := sigmaFinite_trim_of_le hm_p'
    have : SigmaFinite (P.trim hm_s0) := sigmaFinite_trim_of_le hm_s0
    have : SigmaFinite (P.trim hm_0) := sigmaFinite_trim_of_le hm_0
    have hF_past_meas : Measurable F_past := (hg_meas 0).comp (hX (s 0))
    have hF_fut_meas : Measurable F_fut :=
      Finset.measurable_prod _ fun j _ ↦ (hg_meas j.succ).comp (hX (s j.succ))
    have hF_past_sm_s0 : StronglyMeasurable[timeSigma X (s 0)] F_past := by
      have hm : @Measurable Ω ℝ (timeSigma X (s 0)) inferInstance (g 0 ∘ X (s 0)) :=
        (hg_meas 0).comp (measurable_iff_comap_le.mpr le_rfl)
      exact hm.stronglyMeasurable
    have hF_past_sm_p' : StronglyMeasurable[tupleSigma X p'] F_past :=
      hF_past_sm_s0.mono hm_s0_p'
    have hF_fut_int : Integrable F_fut P :=
      integrable_of_bdd_markov hF_fut_meas
        (C := ∏ j : Fin k, max (C j.succ) 0)
        fun ω ↦ prod_abs_le_prod_max (fun j ↦ g j.succ) (fun j ↦ C j.succ)
          (fun j ↦ hC j.succ) (fun j ↦ X (s j.succ) ω)
    have hF_prod_bdd : ∀ ω, |F_past ω * F_fut ω| ≤ ∏ j : Fin (k + 1), max (C j) 0 := fun ω ↦ by
      rw [← Fin.prod_univ_succ fun j ↦ g j (X (s j) ω)]
      exact prod_abs_le_prod_max g C hC (fun j ↦ X (s j) ω)
    have hF_prod_int : Integrable (fun ω ↦ F_past ω * F_fut ω) P :=
      integrable_of_bdd_markov (hF_past_meas.mul hF_fut_meas) hF_prod_bdd
    -- Step 1: Tower property on `tupleSigma X p ≤ tupleSigma X p'` and pull-out of `F_past`
    have hstep1 : P[fun ω ↦ F_past ω * F_fut ω | tupleSigma X p] =ᵐ[P]
        P[fun ω ↦ F_past ω * P[F_fut | tupleSigma X p'] ω | tupleSigma X p] := by
      refine (condExp_condExp_of_le hm_p_p' hm_p').symm.trans (condExp_congr_ae ?_)
      exact condExp_mul_of_stronglyMeasurable_left hF_past_sm_p' hF_prod_int hF_fut_int
    -- Step 2: Apply IH to the shifted Markov process `t ↦ X (t + s 0)`
    have hstep2 : P[F_fut | tupleSigma X p'] =ᵐ[P] P[F_fut | timeSigma X (s 0)] := by
      let X_sh : ℝ → Ω → ℝ := fun t ω ↦ X (t + s 0) ω
      have hX_sh_meas : ∀ t : ℝ, Measurable (X_sh t) := fun t ↦ hX (t + s 0)
      have hmarkov_sh : IsMarkovProcess X_sh P := hmarkov.shift (s 0)
      let s_sh : Fin k → ℝ := fun j ↦ s j.succ - s 0
      have hs_sh_mono : StrictMono s_sh := fun i j hij ↦
        sub_lt_sub_right (hs_mono (Fin.succ_lt_succ_iff.mpr hij)) (s 0)
      have hs_sh_pos : ∀ j : Fin k, 0 < s_sh j := fun j ↦
        sub_pos.mpr (hs_mono (Fin.succ_pos j))
      let p_sh : Fin ((r + 1) + 1) → ℝ := fun i ↦ p' i - s 0
      have hp_sh_mono : StrictMono p_sh := fun i j hij ↦ sub_lt_sub_right (hp'_mono hij) (s 0)
      have hp_sh_last : p_sh (Fin.last (r + 1)) = 0 := by simp [p_sh, p']
      have hF_fut_eq : F_fut = fun ω ↦ ∏ j : Fin k, g j.succ (X_sh (s_sh j) ω) := by
        ext ω; refine Finset.prod_congr rfl fun j _ ↦ ?_
        simp [X_sh, s_sh, sub_add_cancel]
      have htup_eq : tupleSigma X p' = tupleSigma X_sh p_sh := by
        rw [tupleSigma_def, tupleSigma_def]
        congr 1; ext ω i; simp [X_sh, p_sh, sub_add_cancel]
      have htim_eq : timeSigma X (s 0) = timeSigma X_sh 0 := by
        rw [timeSigma_def, timeSigma_def]
        congr 1; ext ω; simp [X_sh]
      rw [hF_fut_eq, htup_eq, htim_eq]
      exact ih hX_sh_meas hmarkov_sh s_sh hs_sh_mono hs_sh_pos (r + 1) p_sh hp_sh_mono hp_sh_last
        (fun j ↦ g j.succ) (fun j ↦ hg_meas j.succ) (fun j ↦ ⟨C j.succ, hC j.succ⟩)
    -- Step 3: Absorb `F_past` back into `P[· | timeSigma X (s 0)]` and factor through `X (s 0)`
    have hstep3 : P[fun ω ↦ F_past ω * P[F_fut | tupleSigma X p'] ω | tupleSigma X p] =ᵐ[P]
        P[P[fun ω ↦ F_past ω * F_fut ω | timeSigma X (s 0)] | tupleSigma X p] := by
      refine condExp_congr_ae ?_
      filter_upwards [hstep2,
        condExp_mul_of_stronglyMeasurable_left hF_past_sm_s0 hF_prod_int hF_fut_int] with ω hω1 hω2
      rw [hω1]
      exact hω2.symm
    let C_prod : ℝ := ∏ j : Fin (k + 1), max (C j) 0
    have hC_prod_nonneg : 0 ≤ C_prod := Finset.prod_nonneg fun j _ ↦ le_max_right (C j) 0
    have hce_s0_bdd : ∀ᵐ ω ∂P,
        |P[fun ω ↦ F_past ω * F_fut ω | timeSigma X (s 0)] ω| ≤ C_prod :=
      ae_bdd_abs_condExp_of_ae_bdd_abs (Filter.Eventually.of_forall hF_prod_bdd)
    obtain ⟨ψ, hψ_meas, hψ_bdd, hψ_ae⟩ :=
      exists_bdd_measurable_comp_of_measurable_comap
        (stronglyMeasurable_condExp (m := timeSigma X (s 0))).measurable
        hC_prod_nonneg hce_s0_bdd
    have hstep4 : P[P[fun ω ↦ F_past ω * F_fut ω | timeSigma X (s 0)] | tupleSigma X p] =ᵐ[P]
        P[fun ω ↦ ψ (X (s 0) ω) | tupleSigma X p] :=
      condExp_congr_ae hψ_ae
    -- Step 4: Apply the 1-step Markov property at `s 0 > p (Fin.last r) = 0`
    have hstep5 : P[fun ω ↦ ψ (X (s 0) ω) | tupleSigma X p] =ᵐ[P]
        P[fun ω ↦ ψ (X (s 0) ω) | timeSigma X 0] := by
      have hm := hmarkov r p hp_mono (s 0) (hp_last.symm ▸ hs_pos 0) ψ hψ_meas ⟨C_prod, hψ_bdd⟩
      rwa [hp_last] at hm
    have h_tup_eq : P[fun ω ↦ F_past ω * F_fut ω | tupleSigma X p] =ᵐ[P]
        P[fun ω ↦ ψ (X (s 0) ω) | timeSigma X 0] :=
      hstep1.trans (hstep3.trans (hstep4.trans hstep5))
    -- Step 5: Condition both sides on `timeSigma X 0 ≤ tupleSigma X p`
    have hm_0_p : timeSigma X 0 ≤ tupleSigma X p := by
      rw [← hp_last]; exact timeSigma_le_tupleSigma X p (Fin.last r)
    have h_cond0 : P[fun ω ↦ F_past ω * F_fut ω | timeSigma X 0] =ᵐ[P]
        P[fun ω ↦ ψ (X (s 0) ω) | timeSigma X 0] := by
      have ha : P[P[fun ω ↦ F_past ω * F_fut ω | tupleSigma X p] | timeSigma X 0] =ᵐ[P]
          P[fun ω ↦ F_past ω * F_fut ω | timeSigma X 0] :=
        condExp_condExp_of_le hm_0_p hm_p
      have hb : P[P[fun ω ↦ F_past ω * F_fut ω | tupleSigma X p] | timeSigma X 0] =ᵐ[P]
          P[P[fun ω ↦ ψ (X (s 0) ω) | timeSigma X 0] | timeSigma X 0] :=
        condExp_congr_ae h_tup_eq
      have hc : P[P[fun ω ↦ ψ (X (s 0) ω) | timeSigma X 0] | timeSigma X 0] =
          P[fun ω ↦ ψ (X (s 0) ω) | timeSigma X 0] :=
        condExp_of_stronglyMeasurable hm_0 stronglyMeasurable_condExp integrable_condExp
      rw [hc] at hb
      exact ha.symm.trans hb
    exact h_tup_eq.trans h_cond0.symm

private lemma sigmaFinite_trim_pastTimes_and_zero {Ω : Type*} [MeasurableSpace Ω]
    {X : ℝ → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : ∀ t : ℝ, Measurable (X t)) {m : ℕ} (s : Fin m → ℝ) :
    SigmaFinite (P.trim (tupleSigma_le_ambient hX (pastTimes s))) ∧
      SigmaFinite (P.trim (timeSigma_le_ambient hX 0)) :=
  ⟨sigmaFinite_trim_of_le (tupleSigma_le_ambient hX (pastTimes s)),
    sigmaFinite_trim_of_le (timeSigma_le_ambient hX 0)⟩

/-- Extension of conditional expectation factorization to indicator functions of arbitrary Borel
sets in $\mathbb{R}^m$ via Dynkin's $\pi$-$\lambda$ theorem. -/
theorem IsMarkovProcess.condExp_indicator_future_eq_timeSigma_zero {Ω : Type*} [MeasurableSpace Ω]
    {X : ℝ → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : ∀ t : ℝ, Measurable (X t)) (hmarkov : IsMarkovProcess X P)
    {m : ℕ} {s : Fin m → ℝ} (hs_mono : StrictMono s) (hs_pos : ∀ j : Fin m, 0 < s j)
    {S : Set (Fin m → ℝ)} (hS : MeasurableSet S) :
    P[fun ω ↦ S.indicator (1 : (Fin m → ℝ) → ℝ) (fun j ↦ X (s j) ω) |
        tupleSigma X (pastTimes s)] =ᵐ[P]
      P[fun ω ↦ S.indicator (1 : (Fin m → ℝ) → ℝ) (fun j ↦ X (s j) ω) | timeSigma X 0] := by
  have hm₁ : tupleSigma X (pastTimes s) ≤ ‹MeasurableSpace Ω› :=
    tupleSigma_le_ambient hX (pastTimes s)
  have hm₀ : timeSigma X 0 ≤ ‹MeasurableSpace Ω› := timeSigma_le_ambient hX 0
  obtain ⟨_, _⟩ := sigmaFinite_trim_pastTimes_and_zero (P := P) hX s
  refine MeasurableSpace.induction_on_inter
    (C := fun S _ ↦ P[fun ω ↦ S.indicator (1 : (Fin m → ℝ) → ℝ) (fun j ↦ X (s j) ω) |
        tupleSigma X (pastTimes s)] =ᵐ[P]
      P[fun ω ↦ S.indicator (1 : (Fin m → ℝ) → ℝ) (fun j ↦ X (s j) ω) | timeSigma X 0])
    generateFrom_pi.symm isPiSystem_pi ?_ ?_ ?_ ?_ S hS
  · simp
  · rintro _ ⟨A, hA, rfl⟩
    simp only [Set.mem_univ_pi, Set.mem_ofPred_eq] at hA
    have hprod : (fun ω ↦ (Set.univ.pi A).indicator (1 : (Fin m → ℝ) → ℝ) (fun j ↦ X (s j) ω)) =
        fun ω ↦ ∏ j : Fin m, (A j).indicator (1 : ℝ → ℝ) (X (s j) ω) := by
      ext ω
      by_cases hmem : ∀ j : Fin m, X (s j) ω ∈ A j
      · have hmem' : (fun j ↦ X (s j) ω) ∈ Set.univ.pi A := fun j _ ↦ hmem j
        rw [Set.indicator_of_mem hmem', Pi.one_apply, Finset.prod_eq_one]
        intro j _; rw [Set.indicator_of_mem (hmem j), Pi.one_apply]
      · push Not at hmem
        obtain ⟨j₀, hj₀⟩ := hmem
        have hmem' : (fun j ↦ X (s j) ω) ∉ Set.univ.pi A := fun h ↦ hj₀ (h j₀ (Set.mem_univ j₀))
        rw [Set.indicator_of_notMem hmem',
          Finset.prod_eq_zero (Finset.mem_univ j₀) (Set.indicator_of_notMem hj₀ (1 : ℝ → ℝ))]
    rw [hprod]
    exact hmarkov.condExp_prod_future_eq_timeSigma_zero hX m s hs_mono hs_pos m
      (pastTimes s) (strictMono_pastTimes hs_mono hs_pos) (pastTimes_last s)
      (fun j ↦ (A j).indicator (1 : ℝ → ℝ))
      (fun j ↦ (measurable_const : Measurable fun _ : ℝ ↦ (1 : ℝ)).indicator (hA j))
      (fun j ↦ ⟨1, fun x ↦ by by_cases hx : x ∈ A j <;> simp [hx]⟩)
  · intro T hTm hT
    have hcompl : (fun ω ↦ Tᶜ.indicator (1 : (Fin m → ℝ) → ℝ) (fun j ↦ X (s j) ω)) =
        (fun _ : Ω ↦ (1 : ℝ)) -
          (fun ω ↦ T.indicator (1 : (Fin m → ℝ) → ℝ) (fun j ↦ X (s j) ω)) := by
      ext ω; simp [Set.indicator_compl]
    have hT_int : Integrable (fun ω ↦ T.indicator (1 : (Fin m → ℝ) → ℝ) (fun j ↦ X (s j) ω)) P :=
      integrable_of_bdd_markov
        (((measurable_const : Measurable fun _ : Fin m → ℝ ↦ (1 : ℝ)).indicator hTm).comp
          (Measurable.of_eval fun j ↦ hX (s j)))
        (C := 1) fun ω ↦ by by_cases hx : (fun j ↦ X (s j) ω) ∈ T <;> simp [hx]
    rw [hcompl]
    refine (condExp_sub (integrable_const (1 : ℝ)) hT_int (tupleSigma X (pastTimes s))).trans ?_
    refine EventuallyEq.trans ?_
      (condExp_sub (integrable_const (1 : ℝ)) hT_int (timeSigma X 0)).symm
    rw [condExp_const hm₁ (1 : ℝ), condExp_const hm₀ (1 : ℝ)]
    exact EventuallyEq.rfl.sub hT
  · intro f_seq hdisj hfm ih_seq
    let fs : ℕ → Ω → ℝ := fun n ω ↦
      ∑ k ∈ Finset.range n, (f_seq k).indicator (1 : (Fin m → ℝ) → ℝ) (fun j ↦ X (s j) ω)
    let f_lim : Ω → ℝ := fun ω ↦
      (⋃ k, f_seq k).indicator (1 : (Fin m → ℝ) → ℝ) (fun j ↦ X (s j) ω)
    have h_ind_int (k : ℕ) :
        Integrable (fun ω ↦ (f_seq k).indicator (1 : (Fin m → ℝ) → ℝ) (fun j ↦ X (s j) ω)) P :=
      integrable_of_bdd_markov
        (((measurable_const : Measurable fun _ : Fin m → ℝ ↦ (1 : ℝ)).indicator (hfm k)).comp
          (Measurable.of_eval fun j ↦ hX (s j)))
        (C := 1) fun ω ↦ by by_cases hx : (fun j ↦ X (s j) ω) ∈ f_seq k <;> simp [hx]
    have hfs_meas : ∀ n, Measurable (fs n) := fun n ↦
      Finset.measurable_sum _ fun k _ ↦
        ((measurable_const : Measurable fun _ : Fin m → ℝ ↦ (1 : ℝ)).indicator (hfm k)).comp
          (Measurable.of_eval fun j ↦ hX (s j))
    have hfs_bdd : ∀ n ω, |fs n ω| ≤ 1 := fun n ω ↦ by
      let x : Fin m → ℝ := fun j ↦ X (s j) ω
      have h0 : 0 ≤ fs n ω := Finset.sum_nonneg fun k _ ↦ by
        by_cases hx : x ∈ f_seq k <;> simp [x, hx]
      rw [abs_of_nonneg h0]
      by_cases hex : ∃ k ∈ Finset.range n, x ∈ f_seq k
      · obtain ⟨k₀, hk₀_mem, hk₀_in⟩ := hex
        have hsum : fs n ω = 1 := by
          dsimp [fs]
          rw [Finset.sum_eq_single k₀]
          · simp [x, hk₀_in]
          · intro k _ hkne
            have hnot : x ∉ f_seq k := Set.disjoint_right.mp (hdisj hkne) hk₀_in
            simp [x, hnot]
          · intro hnot; exact absurd hk₀_mem hnot
        exact hsum.le
      · push Not at hex
        have hsum : fs n ω = 0 := Finset.sum_eq_zero fun k hk ↦ by simp [x, hex k hk]
        linarith
    have h_tendsto : ∀ ω, Tendsto (fun n ↦ fs n ω) atTop (𝓝 (f_lim ω)) := fun ω ↦ by
      let x : Fin m → ℝ := fun j ↦ X (s j) ω
      by_cases hx : x ∈ ⋃ k, f_seq k
      · obtain ⟨k₀, hk₀⟩ := Set.mem_iUnion.mp hx
        refine tendsto_atTop_of_eventually_const (i₀ := k₀ + 1) fun n hn ↦ ?_
        have hk₀_mem : k₀ ∈ Finset.range n :=
          Finset.mem_range.mpr (Nat.lt_of_lt_of_le (Nat.lt_succ_self k₀) hn)
        have hsum : fs n ω = 1 := by
          dsimp [fs]
          rw [Finset.sum_eq_single k₀]
          · simp [x, hk₀]
          · intro k _ hkne
            have hnot : x ∉ f_seq k := Set.disjoint_right.mp (hdisj hkne) hk₀
            simp [x, hnot]
          · intro hnot; exact absurd hk₀_mem hnot
        have hlim_eq : f_lim ω = 1 := by
          dsimp [f_lim]; rw [Set.indicator_of_mem hx, Pi.one_apply]
        rw [hsum, hlim_eq]
      · have hnot : ∀ k, x ∉ f_seq k := fun k hk ↦ hx (Set.mem_iUnion.mpr ⟨k, hk⟩)
        refine tendsto_atTop_of_eventually_const (i₀ := 0) fun n _ ↦ ?_
        have hsum : fs n ω = 0 := Finset.sum_eq_zero fun k _ ↦ by simp [x, hnot k]
        have hlim_eq : f_lim ω = 0 := by
          dsimp [f_lim]; rw [Set.indicator_of_notMem hx]
        rw [hsum, hlim_eq]
    have h_eq : ∀ n,
        P[fs n | tupleSigma X (pastTimes s)] =ᵐ[P] P[fs n | timeSigma X 0] := fun n ↦ by
      have hfs_fn : fs n =
          ∑ k ∈ Finset.range n,
            fun ω ↦ (f_seq k).indicator (1 : (Fin m → ℝ) → ℝ) (fun j ↦ X (s j) ω) := by
        ext ω; simp [fs]
      rw [hfs_fn]
      have h1 := condExp_finsetSum (s := Finset.range n)
        (f := fun k ω ↦ (f_seq k).indicator (1 : (Fin m → ℝ) → ℝ) (fun j ↦ X (s j) ω))
        (fun k _ ↦ h_ind_int k) (tupleSigma X (pastTimes s))
      have h2 := condExp_finsetSum (s := Finset.range n)
        (f := fun k ω ↦ (f_seq k).indicator (1 : (Fin m → ℝ) → ℝ) (fun j ↦ X (s j) ω))
        (fun k _ ↦ h_ind_int k) (timeSigma X 0)
      refine h1.trans (EventuallyEq.trans ?_ h2.symm)
      filter_upwards [(ae_all_iff.mpr ih_seq)] with ω hω
      simp only [Finset.sum_apply]
      exact Finset.sum_congr rfl fun k _ ↦ hω k
    exact condExp_ae_eq_of_tendsto_bdd hm₁ hm₀ hfs_meas hfs_bdd h_tendsto h_eq

/-- Conditional expectation factorization for arbitrary bounded measurable functions of future
values: for $0 < s_0 < \cdots < s_{m-1}$ and bounded measurable
$f : \mathbb{R}^m \to \mathbb{R}$,
$\mathbb{E}[f(X(s_0), \ldots, X(s_{m-1})) \mid X(-s_{m-1}), \ldots, X(-s_0), X(0)] =
\mathbb{E}[f(X(s_0), \ldots, X(s_{m-1})) \mid X(0)]$ almost surely. -/
theorem IsMarkovProcess.condExp_future_eq_timeSigma_zero {Ω : Type*} [MeasurableSpace Ω]
    {X : ℝ → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : ∀ t : ℝ, Measurable (X t)) (hmarkov : IsMarkovProcess X P)
    {m : ℕ} {s : Fin m → ℝ} (hs_mono : StrictMono s) (hs_pos : ∀ j : Fin m, 0 < s j)
    {f : (Fin m → ℝ) → ℝ} (hf : Measurable f) (hfb : ∃ C : ℝ, ∀ x, |f x| ≤ C) :
    P[fun ω ↦ f (fun j ↦ X (s j) ω) | tupleSigma X (pastTimes s)] =ᵐ[P]
      P[fun ω ↦ f (fun j ↦ X (s j) ω) | timeSigma X 0] := by
  have hm₁ : tupleSigma X (pastTimes s) ≤ ‹MeasurableSpace Ω› :=
    tupleSigma_le_ambient hX (pastTimes s)
  have hm₀ : timeSigma X 0 ≤ ‹MeasurableSpace Ω› := timeSigma_le_ambient hX 0
  obtain ⟨_, _⟩ := sigmaFinite_trim_pastTimes_and_zero (P := P) hX s
  have hsimple : ∀ φ : SimpleFunc (Fin m → ℝ) ℝ,
      P[fun ω ↦ φ (fun j ↦ X (s j) ω) | tupleSigma X (pastTimes s)] =ᵐ[P]
        P[fun ω ↦ φ (fun j ↦ X (s j) ω) | timeSigma X 0] := by
    intro φ
    have hdecomp : (fun ω ↦ φ (fun j ↦ X (s j) ω)) =
        ∑ r ∈ φ.range, fun ω ↦
          r • ((φ ⁻¹' {r}).indicator (1 : (Fin m → ℝ) → ℝ) (fun j ↦ X (s j) ω)) := by
      ext ω
      simp only [Finset.sum_apply]
      let x : Fin m → ℝ := fun j ↦ X (s j) ω
      have hx : φ x ∈ φ.range := SimpleFunc.mem_range_self φ x
      rw [Finset.sum_eq_single (φ x)]
      · simp [x]
      · intro r _ hne
        have hnot : x ∉ φ ⁻¹' {r} := fun h ↦ hne h.symm
        simp [x, hnot]
      · intro hnot; exact absurd hx hnot
    have hint_term (r : ℝ) :
        Integrable
          (fun ω ↦ r • ((φ ⁻¹' {r}).indicator (1 : (Fin m → ℝ) → ℝ) (fun j ↦ X (s j) ω))) P :=
      (integrable_of_bdd_markov
        (((measurable_const : Measurable fun _ : Fin m → ℝ ↦ (1 : ℝ)).indicator
          (φ.measurableSet_fiber r)).comp (Measurable.of_eval fun j ↦ hX (s j)))
        (C := 1) fun ω ↦ by
          by_cases hx : (fun j ↦ X (s j) ω) ∈ φ ⁻¹' {r} <;> simp [hx]).smul r
    rw [hdecomp]
    have h1 := condExp_finsetSum (s := φ.range)
      (f := fun r ω ↦ r • ((φ ⁻¹' {r}).indicator (1 : (Fin m → ℝ) → ℝ) (fun j ↦ X (s j) ω)))
      (fun r _ ↦ hint_term r) (tupleSigma X (pastTimes s))
    have h2 := condExp_finsetSum (s := φ.range)
      (f := fun r ω ↦ r • ((φ ⁻¹' {r}).indicator (1 : (Fin m → ℝ) → ℝ) (fun j ↦ X (s j) ω)))
      (fun r _ ↦ hint_term r) (timeSigma X 0)
    refine h1.trans (EventuallyEq.trans ?_ h2.symm)
    have hterm_ae : ∀ r ∈ φ.range,
        P[fun ω ↦ r • ((φ ⁻¹' {r}).indicator (1 : (Fin m → ℝ) → ℝ) (fun j ↦ X (s j) ω)) |
            tupleSigma X (pastTimes s)] =ᵐ[P]
          P[fun ω ↦ r • ((φ ⁻¹' {r}).indicator (1 : (Fin m → ℝ) → ℝ) (fun j ↦ X (s j) ω)) |
            timeSigma X 0] := by
      intro r _
      refine (condExp_smul r _ (tupleSigma X (pastTimes s))).trans
        (EventuallyEq.trans ?_ (condExp_smul r _ (timeSigma X 0)).symm)
      exact EventuallyEq.const_smul
        (hmarkov.condExp_indicator_future_eq_timeSigma_zero hX hs_mono hs_pos
          (φ.measurableSet_fiber r)) r
    have h_all : ∀ᵐ ω ∂P, ∀ r ∈ φ.range,
        P[fun ω ↦ r • ((φ ⁻¹' {r}).indicator (1 : (Fin m → ℝ) → ℝ) (fun j ↦ X (s j) ω)) |
            tupleSigma X (pastTimes s)] ω =
          P[fun ω ↦ r • ((φ ⁻¹' {r}).indicator (1 : (Fin m → ℝ) → ℝ) (fun j ↦ X (s j) ω)) |
            timeSigma X 0] ω :=
      (ae_ball_iff φ.range.countable_toSet).mpr hterm_ae
    filter_upwards [h_all] with ω hω
    simp only [Finset.sum_apply]
    exact Finset.sum_congr rfl fun r hr ↦ hω r hr
  obtain ⟨C, hC⟩ := hfb
  let C₀ : ℝ := max C 0
  have hC₀ : 0 ≤ C₀ := le_max_right C 0
  let approx : ℕ → SimpleFunc (Fin m → ℝ) ℝ :=
    fun n ↦ SimpleFunc.approxOn f hf Set.univ (0 : ℝ) (Set.mem_univ 0) n
  refine condExp_ae_eq_of_tendsto_bdd hm₁ hm₀
    (fun n ↦ (approx n).measurable.comp (Measurable.of_eval fun j ↦ hX (s j)))
    (C := 2 * C₀) (fun n ω ↦ ?_) (fun ω ↦ ?_) (fun n ↦ hsimple (approx n))
  · let x : Fin m → ℝ := fun j ↦ X (s j) ω
    have hedist := SimpleFunc.edist_approxOn_y0_le hf (Set.mem_univ (0 : ℝ)) x n
    rw [edist_dist, edist_dist, Real.dist_eq, Real.dist_eq, zero_sub, zero_sub, abs_neg, abs_neg,
      ← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)] at hedist
    have habs : |approx n x| ≤ |f x| + |f x| :=
      (ENNReal.ofReal_le_ofReal_iff (add_nonneg (abs_nonneg _) (abs_nonneg _))).mp hedist
    have hfx : |f x| ≤ C₀ := (hC x).trans (le_max_left C 0)
    exact habs.trans (by linarith)
  · exact SimpleFunc.tendsto_approxOn hf (Set.mem_univ (0 : ℝ)) (by simp)

/-- Conditional expectation factorization identity for reflection pairings: for a
time-symmetric Markov process `X`, strictly increasing positive times $0 < s_0 < \cdots < s_{m-1}$,
and bounded measurable $f, g : \mathbb{R}^m \to \mathbb{R}$,
$\langle f(X(s_0), \ldots, X(s_{m-1})) \, g(X(-s_0), \ldots, X(-s_{m-1})) \rangle =
\langle \mathbb{E}[f(X(s_0), \ldots, X(s_{m-1})) \mid X(0)] \,
\mathbb{E}[g(X(s_0), \ldots, X(s_{m-1})) \mid X(0)] \rangle$. -/
theorem IsMarkovProcess.integral_future_mul_past_eq_condExp {Ω : Type*} [MeasurableSpace Ω]
    {X : ℝ → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : ∀ t : ℝ, Measurable (X t)) (hmarkov : IsMarkovProcess X P)
    (hsym : IsTimeSymmetric X P)
    {m : ℕ} {s : Fin m → ℝ} (hs_mono : StrictMono s) (hs_pos : ∀ j : Fin m, 0 < s j)
    {f g : (Fin m → ℝ) → ℝ} (hf : Measurable f) (hfb : ∃ C : ℝ, ∀ x, |f x| ≤ C)
    (hg : Measurable g) (hgb : ∃ D : ℝ, ∀ x, |g x| ≤ D) :
    (∫ ω, f (fun j ↦ X (s j) ω) * g (fun j ↦ X (-s j) ω) ∂P) =
      ∫ ω, P[fun ω' ↦ f (fun j ↦ X (s j) ω') | timeSigma X 0] ω *
        P[fun ω' ↦ g (fun j ↦ X (s j) ω') | timeSigma X 0] ω ∂P := by
  obtain ⟨C, hC⟩ := hfb
  obtain ⟨D, hD⟩ := hgb
  let C₀ : ℝ := max C 0
  let D₀ : ℝ := max D 0
  have hC₀ : 0 ≤ C₀ := le_max_right C 0
  have hD₀ : 0 ≤ D₀ := le_max_right D 0
  let F_pos : Ω → ℝ := fun ω ↦ f (fun j ↦ X (s j) ω)
  let G_pos : Ω → ℝ := fun ω ↦ g (fun j ↦ X (s j) ω)
  let G_neg : Ω → ℝ := fun ω ↦ g (fun j ↦ X (-s j) ω)
  have hF_pos_meas : Measurable F_pos := hf.comp (Measurable.of_eval fun j ↦ hX (s j))
  have hG_pos_meas : Measurable G_pos := hg.comp (Measurable.of_eval fun j ↦ hX (s j))
  have hG_neg_meas : Measurable G_neg := hg.comp (Measurable.of_eval fun j ↦ hX (-s j))
  have hF_pos_bdd : ∀ ω, |F_pos ω| ≤ C₀ := fun ω ↦ (hC _).trans (le_max_left C 0)
  have hG_pos_bdd : ∀ ω, |G_pos ω| ≤ D₀ := fun ω ↦ (hD _).trans (le_max_left D 0)
  have hG_neg_bdd : ∀ ω, |G_neg ω| ≤ D₀ := fun ω ↦ (hD _).trans (le_max_left D 0)
  have hm₁ : tupleSigma X (pastTimes s) ≤ ‹MeasurableSpace Ω› :=
    tupleSigma_le_ambient hX (pastTimes s)
  have hm₀ : timeSigma X 0 ≤ ‹MeasurableSpace Ω› := timeSigma_le_ambient hX 0
  obtain ⟨_, _⟩ := sigmaFinite_trim_pastTimes_and_zero (P := P) hX s
  have hceF_bdd : ∀ᵐ ω ∂P, |P[F_pos | timeSigma X 0] ω| ≤ C₀ :=
    ae_bdd_abs_condExp_of_ae_bdd_abs (Filter.Eventually.of_forall hF_pos_bdd)
  have hceG_bdd : ∀ᵐ ω ∂P, |P[G_pos | timeSigma X 0] ω| ≤ D₀ :=
    ae_bdd_abs_condExp_of_ae_bdd_abs (Filter.Eventually.of_forall hG_pos_bdd)
  obtain ⟨φ, hφ_meas, hφ_bdd, hφ_ae⟩ :=
    exists_bdd_measurable_comp_of_measurable_comap
      (stronglyMeasurable_condExp (m := timeSigma X 0)).measurable hC₀ hceF_bdd
  obtain ⟨ψ, hψ_meas, hψ_bdd, hψ_ae⟩ :=
    exists_bdd_measurable_comp_of_measurable_comap
      (stronglyMeasurable_condExp (m := timeSigma X 0)).measurable hD₀ hceG_bdd
  have hF_m1 : P[F_pos | tupleSigma X (pastTimes s)] =ᵐ[P] fun ω ↦ φ (X 0 ω) :=
    (hmarkov.condExp_future_eq_timeSigma_zero hX hs_mono hs_pos hf ⟨C, hC⟩).trans hφ_ae
  have hG_neg_sm_m1 : StronglyMeasurable[tupleSigma X (pastTimes s)] G_neg := by
    have hm_neg : @Measurable Ω ℝ (tupleSigma X (fun j ↦ -s j)) inferInstance G_neg :=
      hg.comp (measurable_iff_comap_le.mpr le_rfl)
    exact hm_neg.stronglyMeasurable.mono (tupleSigma_neg_le_tupleSigma_pastTimes X s)
  have hφ_sm_m0 : StronglyMeasurable[timeSigma X 0] (fun ω ↦ φ (X 0 ω)) := by
    have hm : @Measurable Ω ℝ (timeSigma X 0) inferInstance (φ ∘ X 0) :=
      hφ_meas.comp (measurable_iff_comap_le.mpr le_rfl)
    exact hm.stronglyMeasurable
  have h1 : (∫ ω, F_pos ω * G_neg ω ∂P) = ∫ ω, φ (X 0 ω) * G_neg ω ∂P := by
    rw [← integral_condExp hm₁ (f := fun ω ↦ F_pos ω * G_neg ω)]
    refine integral_congr_ae ?_
    have hpull := condExp_mul_of_stronglyMeasurable_right (μ := P) hG_neg_sm_m1
      (integrable_mul_of_bdd_markov (P := P) hF_pos_meas hF_pos_bdd hG_neg_meas hG_neg_bdd)
      (integrable_of_bdd_markov (P := P) hF_pos_meas hF_pos_bdd)
    filter_upwards [hpull, hF_m1] with ω hω1 hω2
    change P[F_pos * G_neg | tupleSigma X (pastTimes s)] ω = _
    rw [hω1]
    dsimp only [Pi.mul_apply]
    rw [hω2]
  have h2 : (∫ ω, φ (X 0 ω) * G_neg ω ∂P) = ∫ ω, φ (X 0 ω) * G_pos ω ∂P := by
    let u : Fin (m + 1) → ℝ := Fin.cons 0 s
    let Φ : (Fin (m + 1) → ℝ) → ℝ := fun z ↦ φ (z 0) * g (fun j : Fin m ↦ z j.succ)
    have hΦ_meas : Measurable Φ :=
      (hφ_meas.comp (measurable_pi_apply 0)).mul
        (hg.comp (Measurable.of_eval fun j ↦ measurable_pi_apply j.succ))
    have hcomp := hsym.integral_comp hX (fun t ↦ hX (-t)) u (φ := Φ) hΦ_meas
    have hlhs : (∫ ω, Φ (fun k ↦ X (u k) ω) ∂P) = ∫ ω, φ (X 0 ω) * G_pos ω ∂P := by
      congr 1 with ω
    have hrhs : (∫ ω, Φ (fun k ↦ X (-u k) ω) ∂P) = ∫ ω, φ (X 0 ω) * G_neg ω ∂P := by
      congr 1 with ω; simp [Φ, u, G_neg]
    rw [← hrhs, ← hlhs, hcomp]
  have h3 : (∫ ω, φ (X 0 ω) * G_pos ω ∂P) =
      ∫ ω, P[F_pos | timeSigma X 0] ω * P[G_pos | timeSigma X 0] ω ∂P := by
    rw [← integral_condExp hm₀ (f := fun ω ↦ φ (X 0 ω) * G_pos ω)]
    refine integral_congr_ae ?_
    have hpull := condExp_mul_of_stronglyMeasurable_left (μ := P) hφ_sm_m0
      (integrable_mul_of_bdd_markov (P := P) (hφ_meas.comp (hX 0)) (fun _ ↦ hφ_bdd _)
        hG_pos_meas hG_pos_bdd)
      (integrable_of_bdd_markov (P := P) hG_pos_meas hG_pos_bdd)
    filter_upwards [hpull, hφ_ae, hψ_ae] with ω hω1 hω2 hω3
    change P[(fun ω ↦ φ (X 0 ω)) * G_pos | timeSigma X 0] ω = _
    rw [hω1]
    dsimp only [Pi.mul_apply]
    rw [hω2, hω3]
  exact h1.trans (h2.trans h3)

/-- Real-valued reflection positivity for strictly increasing positive times:
$\langle f(X(s_0), \ldots, X(s_{m-1})) \, f(X(-s_0), \ldots, X(-s_{m-1})) \rangle =
\langle (\mathbb{E}[f(X(s_0), \ldots, X(s_{m-1})) \mid X(0)])^2 \rangle \ge 0$. -/
theorem IsMarkovProcess.real_reflectionPositive_strictMono {Ω : Type*} [MeasurableSpace Ω]
    {X : ℝ → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : ∀ t : ℝ, Measurable (X t)) (hmarkov : IsMarkovProcess X P)
    (hsym : IsTimeSymmetric X P)
    {m : ℕ} {s : Fin m → ℝ} (hs_mono : StrictMono s) (hs_pos : ∀ j : Fin m, 0 < s j)
    {f : (Fin m → ℝ) → ℝ} (hf : Measurable f) (hfb : ∃ C : ℝ, ∀ x, |f x| ≤ C) :
    0 ≤ ∫ ω, f (fun j ↦ X (s j) ω) * f (fun j ↦ X (-s j) ω) ∂P := by
  rw [hmarkov.integral_future_mul_past_eq_condExp hX hsym hs_mono hs_pos hf hfb hf hfb]
  exact integral_nonneg fun ω ↦ mul_self_nonneg _

/-- Real-valued reflection positivity for arbitrary positive tuples $t_1, \ldots, t_n > 0$
(not necessarily distinct or ordered). -/
theorem IsMarkovProcess.real_reflectionPositive {Ω : Type*} [MeasurableSpace Ω]
    {X : ℝ → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : ∀ t : ℝ, Measurable (X t)) (hmarkov : IsMarkovProcess X P)
    (hsym : IsTimeSymmetric X P)
    {n : ℕ} {t : Fin n → ℝ} (ht : ∀ i : Fin n, 0 < t i)
    {f : (Fin n → ℝ) → ℝ} (hf : Measurable f) (hfb : ∃ C : ℝ, ∀ x, |f x| ≤ C) :
    0 ≤ ∫ ω, f (fun i ↦ X (t i) ω) * f (fun i ↦ X (-t i) ω) ∂P := by
  classical
  let S : Finset ℝ := Finset.univ.image t
  let m : ℕ := S.card
  let e : Fin m ↪o ℝ := S.orderEmbOfFin rfl
  let s : Fin m → ℝ := e
  have hs_mono : StrictMono s := e.strictMono
  have hs_pos : ∀ j : Fin m, 0 < s j := fun j ↦ by
    have hj_mem : s j ∈ S := Finset.orderEmbOfFin_mem S rfl j
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hj_mem
    exact hi ▸ ht i
  have h_exists_idx : ∀ i : Fin n, ∃ j : Fin m, s j = t i := fun i ↦ by
    have hi_mem : t i ∈ (S : Set ℝ) :=
      Finset.mem_coe.mpr (Finset.mem_image_of_mem t (Finset.mem_univ i))
    rw [← Finset.range_orderEmbOfFin S rfl] at hi_mem
    exact Set.mem_range.mp hi_mem
  let idx : Fin n → Fin m := fun i ↦ (h_exists_idx i).choose
  have hidx : ∀ i : Fin n, s (idx i) = t i := fun i ↦ (h_exists_idx i).choose_spec
  let f' : (Fin m → ℝ) → ℝ := fun y ↦ f (fun i ↦ y (idx i))
  have hf' : Measurable f' := hf.comp (Measurable.of_eval fun i ↦ measurable_pi_apply (idx i))
  have hf'b : ∃ C : ℝ, ∀ y, |f' y| ≤ C := by
    obtain ⟨C, hC⟩ := hfb; exact ⟨C, fun y ↦ hC _⟩
  have hrew : (∫ ω, f (fun i ↦ X (t i) ω) * f (fun i ↦ X (-t i) ω) ∂P) =
      ∫ ω, f' (fun j ↦ X (s j) ω) * f' (fun j ↦ X (-s j) ω) ∂P := by
    congr 1 with ω
    dsimp [f']
    congr 2
    · ext i; rw [hidx i]
    · ext i; rw [hidx i]
  rw [hrew]
  exact hmarkov.real_reflectionPositive_strictMono hX hsym hs_mono hs_pos hf' hf'b

/-- For any time-symmetric measurable process, the joint law of
$((X(t_1), \ldots, X(t_n)), (X(-t_1), \ldots, X(-t_n)))$ is invariant under `Prod.swap`. -/
theorem IsTimeSymmetric.map_prod_swap_eq {Ω : Type*} [MeasurableSpace Ω]
    {X : ℝ → Ω → ℝ} {P : Measure Ω} (hX : ∀ t : ℝ, Measurable (X t))
    (hsym : IsTimeSymmetric X P) {n : ℕ} (t : Fin n → ℝ) :
    (P.map (fun ω ↦ ((fun i ↦ X (t i) ω), (fun i ↦ X (-t i) ω)))).map Prod.swap =
      P.map (fun ω ↦ ((fun i ↦ X (t i) ω), (fun i ↦ X (-t i) ω))) := by
  let Xp : Ω → (Fin n → ℝ) := fun ω i ↦ X (t i) ω
  let Xm : Ω → (Fin n → ℝ) := fun ω i ↦ X (-t i) ω
  have hXp : Measurable Xp := Measurable.of_eval fun i ↦ hX (t i)
  have hXm : Measurable Xm := Measurable.of_eval fun i ↦ hX (-t i)
  let Φ : (Fin (n + n) → ℝ) → (Fin n → ℝ) × (Fin n → ℝ) := fun z ↦
    ((fun i ↦ z (Fin.castAdd n i)), (fun i ↦ z (Fin.natAdd n i)))
  have hΦ : Measurable Φ :=
    (Measurable.of_eval fun i ↦ measurable_pi_apply _).prodMk
      (Measurable.of_eval fun i ↦ measurable_pi_apply _)
  let u : Fin (n + n) → ℝ := Fin.append t (fun i ↦ -t i)
  have hu_pos : Φ ∘ (fun ω (k : Fin (n + n)) ↦ X (u k) ω) = fun ω ↦ (Xp ω, Xm ω) := by
    ext ω i
    · dsimp [Φ, u, Xp]; rw [Fin.append_left]
    · dsimp [Φ, u, Xm]; rw [Fin.append_right]
  have hu_neg : Φ ∘ (fun ω (k : Fin (n + n)) ↦ X (-u k) ω) = fun ω ↦ (Xm ω, Xp ω) := by
    ext ω i
    · dsimp [Φ, u, Xm]; rw [Fin.append_left]
    · dsimp [Φ, u, Xp]; rw [Fin.append_right]; simp
  rw [Measure.map_map measurable_swap (hXp.prodMk hXm)]
  change P.map (fun ω ↦ (Xm ω, Xp ω)) = P.map (fun ω ↦ (Xp ω, Xm ω))
  rw [← hu_neg, ← hu_pos, ← Measure.map_map hΦ (Measurable.of_eval fun k ↦ hX (-u k)),
    ← Measure.map_map hΦ (Measurable.of_eval fun k ↦ hX (u k)), (hsym (n + n) u).symm]

/-- Every time-symmetric Markov process is reflection positive (`IsReflectionPositive`). -/
theorem IsMarkovProcess.isReflectionPositive_of_isTimeSymmetric {Ω : Type*} [MeasurableSpace Ω]
    {X : ℝ → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : ∀ t : ℝ, Measurable (X t)) (hmarkov : IsMarkovProcess X P)
    (hsym : IsTimeSymmetric X P) :
    IsReflectionPositive X P :=
  (isReflectionPositive_iff_swap_and_real hX).mpr fun _ t ht ↦
    ⟨hsym.map_prod_swap_eq hX t, fun _ hf hfb ↦
      hmarkov.real_reflectionPositive hX hsym ht hf hfb⟩

end ReflectionPositivity

/-! ### 3. Reflection Positivity at Arbitrary Time $t = a$ and Concrete Witness -/

section ArbitraryTimeAndWitness

/-- Reflection positivity at arbitrary time $t = a$: for any stationary,
time-symmetric Markov process `X`, the time-shifted process $t \mapsto X(t + a)$ is reflection
positive for every $a \in \mathbb{R}$. -/
theorem IsMarkovProcess.isReflectionPositive_shifted {Ω : Type*} [MeasurableSpace Ω]
    {X : ℝ → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : ∀ t : ℝ, Measurable (X t)) (hstat : IsStationary X P)
    (hsym : IsTimeSymmetric X P) (hmarkov : IsMarkovProcess X P) (a : ℝ) :
    IsReflectionPositive (fun t ω ↦ X (t + a) ω) P :=
  (hmarkov.shift a).isReflectionPositive_of_isTimeSymmetric (fun t ↦ hX (t + a))
    (hsym.shift_of_isStationary hstat a)

/-- Explicit reflection positivity about an arbitrary time $t = a$: for any times
$s_1, \ldots, s_n > a$ and bounded measurable $F : \mathbb{R}^n \to \mathbb{C}$, the expectation
$\langle F(X(s_1), \ldots, X(s_n)) \, F(X(2a - s_1), \ldots, X(2a - s_n))^* \rangle$ equals a
nonnegative real number. -/
theorem IsMarkovProcess.reflectionPositive_about {Ω : Type*} [MeasurableSpace Ω]
    {X : ℝ → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : ∀ t : ℝ, Measurable (X t)) (hstat : IsStationary X P)
    (hsym : IsTimeSymmetric X P) (hmarkov : IsMarkovProcess X P)
    (a : ℝ) {n : ℕ} {s : Fin n → ℝ} (hs : ∀ i : Fin n, a < s i)
    {F : (Fin n → ℝ) → ℂ} (hF : Measurable F) (hFb : ∃ C : ℝ, ∀ x, ‖F x‖ ≤ C) :
    ∃ r : ℝ, 0 ≤ r ∧
      (∫ ω, F (fun i ↦ X (s i) ω) *
        starRingEnd ℂ (F (fun i ↦ X (2 * a - s i) ω)) ∂P) = (r : ℂ) := by
  let t : Fin n → ℝ := fun i ↦ s i - a
  have ht : ∀ i : Fin n, 0 < t i := fun i ↦ sub_pos.mpr (hs i)
  obtain ⟨r, hr, heq⟩ :=
    (hmarkov.isReflectionPositive_shifted hX hstat hsym a) n t ht F hF hFb
  dsimp only at heq
  have h1 (ω : Ω) : (fun i : Fin n ↦ X (t i + a) ω) = fun i : Fin n ↦ X (s i) ω := by
    ext i; simp [t, sub_add_cancel]
  have h2 (ω : Ω) : (fun i : Fin n ↦ X (-t i + a) ω) = fun i : Fin n ↦ X (2 * a - s i) ω := by
    ext i; congr 1; dsimp [t]; ring
  simp_rw [h1, h2] at heq
  exact ⟨r, hr, heq⟩

/-- Every stationary, time-symmetric Markov process satisfies both Osterwalder–Schrader axioms
`(E1)` (`IsEuclideanInvariant`) and `(E4)` (`IsReflectionPositive`). -/
theorem IsMarkovProcess.isEuclideanInvariant_and_isReflectionPositive {Ω : Type*}
    [MeasurableSpace Ω] {X : ℝ → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : ∀ t : ℝ, Measurable (X t)) (hstat : IsStationary X P)
    (hsym : IsTimeSymmetric X P) (hmarkov : IsMarkovProcess X P) :
    IsEuclideanInvariant X P ∧ IsReflectionPositive X P :=
  ⟨isEuclideanInvariant_iff_stationary_and_timeSymmetric.mpr ⟨hstat, hsym⟩,
    hmarkov.isReflectionPositive_of_isTimeSymmetric hX hsym⟩

/-- Fair Bernoulli probability measure on `Bool` assigning mass $\frac{1}{2}$ to `true` and
`false`. -/
noncomputable def rademacherBoolMeasure : Measure Bool :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false

/-- Definitional unfolding of `rademacherBoolMeasure`. -/
theorem rademacherBoolMeasure_def :
    rademacherBoolMeasure =
      (1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false := rfl

instance : IsProbabilityMeasure rademacherBoolMeasure where
  measure_univ := by
    rw [rademacherBoolMeasure_def]
    simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply,
      Pi.smul_apply, measure_univ, smul_eq_mul, mul_one]
    exact ENNReal.add_halves 1

/-- Infinite product probability measure on continuous-time Boolean paths
$\mathbb{R} \to \mathrm{Bool}$ with independent fair Bernoulli marginals. -/
noncomputable def rademacherPathMeasure : Measure (ℝ → Bool) :=
  Measure.infinitePi (fun _ : ℝ ↦ rademacherBoolMeasure)

/-- Definitional unfolding of `rademacherPathMeasure`. -/
theorem rademacherPathMeasure_def :
    rademacherPathMeasure = Measure.infinitePi (fun _ : ℝ ↦ rademacherBoolMeasure) := rfl

instance : IsProbabilityMeasure rademacherPathMeasure := by
  rw [rademacherPathMeasure_def]; infer_instance

/-- Continuous-time symmetric Rademacher process $X_t(\omega) \in \{+1, -1\}$ on
$(\mathbb{R} \to \mathrm{Bool}, \mathrm{rademacherPathMeasure})$. -/
def rademacherProcess (t : ℝ) (ω : ℝ → Bool) : ℝ :=
  if ω t then 1 else -1

/-- Definitional unfolding of `rademacherProcess`. -/
theorem rademacherProcess_def :
    rademacherProcess = fun (t : ℝ) (ω : ℝ → Bool) ↦ if ω t then (1 : ℝ) else -1 := rfl

/-- Pointwise evaluation of `rademacherProcess`. -/
theorem rademacherProcess_apply (t : ℝ) (ω : ℝ → Bool) :
    rademacherProcess t ω = if ω t then 1 else -1 := rfl

/-- Every marginal `rademacherProcess t` is measurable. -/
theorem measurable_rademacherProcess (t : ℝ) : Measurable (rademacherProcess t) :=
  (measurable_of_countable (fun b : Bool ↦ if b then (1 : ℝ) else -1)).comp (measurable_pi_apply t)

/-- Every sample value of `rademacherProcess` is either $1$ or $-1$. -/
theorem rademacherProcess_eq_one_or_neg_one (t : ℝ) (ω : ℝ → Bool) :
    rademacherProcess t ω = 1 ∨ rademacherProcess t ω = -1 := by
  dsimp [rademacherProcess]; split_ifs <;> simp

/-- `rademacherProcess` is stationary (`IsStationary`). -/
theorem isStationary_rademacherProcess :
    IsStationary rademacherProcess rademacherPathMeasure := by
  intro τ n t
  let e : ℝ ≃ ℝ := (Equiv.addRight τ).symm
  let Φ : (ℝ → Bool) → (Fin n → ℝ) := fun ω i ↦ rademacherProcess (t i) ω
  have hΦ : Measurable Φ := Measurable.of_eval fun i ↦ measurable_rademacherProcess (t i)
  have hinv : rademacherPathMeasure.map (MeasurableEquiv.piCongrLeft (fun _ : ℝ ↦ Bool) e) =
      rademacherPathMeasure := by
    rw [rademacherPathMeasure_def]
    exact Measure.infinitePi_map_piCongrLeft (fun _ : ℝ ↦ rademacherBoolMeasure) e
  have hcomp : Φ ∘ MeasurableEquiv.piCongrLeft (fun _ : ℝ ↦ Bool) e =
      fun ω (i : Fin n) ↦ rademacherProcess (t i + τ) ω := by
    ext ω i
    simp [Φ, rademacherProcess, e, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft]
  calc rademacherPathMeasure.map (fun ω (i : Fin n) ↦ rademacherProcess (t i) ω)
      = (rademacherPathMeasure.map (MeasurableEquiv.piCongrLeft (fun _ : ℝ ↦ Bool) e)).map Φ := by
        rw [hinv]
    _ = rademacherPathMeasure.map (Φ ∘ MeasurableEquiv.piCongrLeft (fun _ : ℝ ↦ Bool) e) :=
        Measure.map_map hΦ (MeasurableEquiv.piCongrLeft (fun _ : ℝ ↦ Bool) e).measurable
    _ = rademacherPathMeasure.map (fun ω (i : Fin n) ↦ rademacherProcess (t i + τ) ω) := by
        rw [hcomp]

/-- `rademacherProcess` is time-reflection symmetric (`IsTimeSymmetric`). -/
theorem isTimeSymmetric_rademacherProcess :
    IsTimeSymmetric rademacherProcess rademacherPathMeasure := by
  intro n t
  let e : ℝ ≃ ℝ := Equiv.neg ℝ
  let Φ : (ℝ → Bool) → (Fin n → ℝ) := fun ω i ↦ rademacherProcess (t i) ω
  have hΦ : Measurable Φ := Measurable.of_eval fun i ↦ measurable_rademacherProcess (t i)
  have hinv : rademacherPathMeasure.map (MeasurableEquiv.piCongrLeft (fun _ : ℝ ↦ Bool) e) =
      rademacherPathMeasure := by
    rw [rademacherPathMeasure_def]
    exact Measure.infinitePi_map_piCongrLeft (fun _ : ℝ ↦ rademacherBoolMeasure) e
  have hcomp : Φ ∘ MeasurableEquiv.piCongrLeft (fun _ : ℝ ↦ Bool) e =
      fun ω (i : Fin n) ↦ rademacherProcess (-t i) ω := by
    ext ω i
    simp [Φ, rademacherProcess, e, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft]
  calc rademacherPathMeasure.map (fun ω (i : Fin n) ↦ rademacherProcess (t i) ω)
      = (rademacherPathMeasure.map (MeasurableEquiv.piCongrLeft (fun _ : ℝ ↦ Bool) e)).map Φ := by
        rw [hinv]
    _ = rademacherPathMeasure.map (Φ ∘ MeasurableEquiv.piCongrLeft (fun _ : ℝ ↦ Bool) e) :=
        Measure.map_map hΦ (MeasurableEquiv.piCongrLeft (fun _ : ℝ ↦ Bool) e).measurable
    _ = rademacherPathMeasure.map (fun ω (i : Fin n) ↦ rademacherProcess (-t i) ω) := by
        rw [hcomp]

/-- `rademacherProcess` is a Markov process (`IsMarkovProcess`). -/
theorem isMarkovProcess_rademacherProcess :
    IsMarkovProcess rademacherProcess rademacherPathMeasure := by
  classical
  intro n t ht u hu g hg _
  have hindep : iIndepFun (fun (s : ℝ) (ω : ℝ → Bool) ↦ ω s) rademacherPathMeasure := by
    rw [rademacherPathMeasure_def]
    exact iIndepFun_infinitePi (P := fun _ : ℝ ↦ rademacherBoolMeasure)
      (X := fun (_ : ℝ) (b : Bool) ↦ b) (fun _ ↦ measurable_id)
  let S : Finset ℝ := Finset.univ.image t
  have hu_notMem : u ∉ S := by
    intro hmem
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hmem
    exact not_lt.mpr (ht.monotone (Fin.le_last i)) (hi ▸ hu)
  have hfin_indep :
      IndepFun (fun (ω : ℝ → Bool) (s : S) ↦ ω s)
        (fun (ω : ℝ → Bool) (s : ({u} : Finset ℝ)) ↦ ω s) rademacherPathMeasure :=
    hindep.indepFun_finset S {u} (Finset.disjoint_singleton_right.mpr hu_notMem)
      (fun s ↦ measurable_pi_apply s)
  have hmU_le_sing :
      MeasurableSpace.comap (fun ω ↦ g (rademacherProcess u ω)) inferInstance ≤
        MeasurableSpace.comap (fun (ω : ℝ → Bool) (s : ({u} : Finset ℝ)) ↦ ω s) inferInstance := by
    let u₀ : ({u} : Finset ℝ) := ⟨u, Finset.mem_singleton_self u⟩
    have hcomp : (fun ω ↦ g (rademacherProcess u ω)) =
        (fun y : ({u} : Finset ℝ) → Bool ↦ g (if y u₀ then 1 else -1)) ∘
          (fun (ω : ℝ → Bool) (s : ({u} : Finset ℝ)) ↦ ω s) := rfl
    rw [hcomp, ← MeasurableSpace.comap_comp]
    have hmeas_y : Measurable (fun y : ({u} : Finset ℝ) → Bool ↦ g (if y u₀ then 1 else -1)) :=
      hg.comp ((measurable_of_countable (fun b : Bool ↦ if b then (1 : ℝ) else -1)).comp
        (measurable_pi_apply u₀))
    exact MeasurableSpace.comap_mono hmeas_y.comap_le
  have htup_le_S : tupleSigma rademacherProcess t ≤
      MeasurableSpace.comap (fun (ω : ℝ → Bool) (s : S) ↦ ω s) inferInstance := by
    let idxS : Fin (n + 1) → S := fun i ↦ ⟨t i, Finset.mem_image_of_mem t (Finset.mem_univ i)⟩
    have hcomp : (fun ω (i : Fin (n + 1)) ↦ rademacherProcess (t i) ω) =
        (fun y : S → Bool ↦ fun i : Fin (n + 1) ↦ if y (idxS i) then (1 : ℝ) else -1) ∘
          (fun (ω : ℝ → Bool) (s : S) ↦ ω s) := rfl
    rw [tupleSigma_def, hcomp, ← MeasurableSpace.comap_comp]
    have hmeas_y :
        Measurable (fun y : S → Bool ↦ fun i : Fin (n + 1) ↦ if y (idxS i) then (1 : ℝ) else -1) :=
      Measurable.of_eval fun i ↦
        (measurable_of_countable (fun b : Bool ↦ if b then (1 : ℝ) else -1)).comp
          (measurable_pi_apply (idxS i))
    exact MeasurableSpace.comap_mono hmeas_y.comap_le
  have hind_tup :
      Indep (MeasurableSpace.comap (fun ω ↦ g (rademacherProcess u ω)) inferInstance)
        (tupleSigma rademacherProcess t) rademacherPathMeasure :=
    indep_of_indep_of_le ((IndepFun_iff_Indep _ _ _).mp hfin_indep.symm) hmU_le_sing htup_le_S
  have hind_tim :
      Indep (MeasurableSpace.comap (fun ω ↦ g (rademacherProcess u ω)) inferInstance)
        (timeSigma rademacherProcess (t (Fin.last n))) rademacherPathMeasure :=
    indep_of_indep_of_le_right hind_tup (timeSigma_le_tupleSigma rademacherProcess t (Fin.last n))
  have hmU_amb :
      MeasurableSpace.comap (fun ω ↦ g (rademacherProcess u ω)) inferInstance ≤
        (inferInstance : MeasurableSpace (ℝ → Bool)) :=
    (hg.comp (measurable_rademacherProcess u)).comap_le
  have htup_amb : tupleSigma rademacherProcess t ≤ (inferInstance : MeasurableSpace (ℝ → Bool)) :=
    tupleSigma_le_ambient measurable_rademacherProcess t
  have htim_amb :
      timeSigma rademacherProcess (t (Fin.last n)) ≤ (inferInstance : MeasurableSpace (ℝ → Bool)) :=
    timeSigma_le_ambient measurable_rademacherProcess (t (Fin.last n))
  have : SigmaFinite (rademacherPathMeasure.trim htup_amb) := sigmaFinite_trim_of_le htup_amb
  have : SigmaFinite (rademacherPathMeasure.trim htim_amb) := sigmaFinite_trim_of_le htim_amb
  have hg_sm :
      StronglyMeasurable[MeasurableSpace.comap (fun ω ↦ g (rademacherProcess u ω)) inferInstance]
        (fun ω ↦ g (rademacherProcess u ω)) :=
    (@measurable_iff_comap_le (ℝ → Bool) ℝ
      (MeasurableSpace.comap (fun ω ↦ g (rademacherProcess u ω)) inferInstance)
      inferInstance _ |>.mpr le_rfl).stronglyMeasurable
  exact (condExp_indep_eq hmU_amb htup_amb hg_sm hind_tup).trans
    (condExp_indep_eq hmU_amb htim_amb hg_sm hind_tim).symm

/-- `rademacherProcess` is reflection positive (`IsReflectionPositive`). -/
theorem isReflectionPositive_rademacherProcess :
    IsReflectionPositive rademacherProcess rademacherPathMeasure :=
  isMarkovProcess_rademacherProcess.isReflectionPositive_of_isTimeSymmetric
    measurable_rademacherProcess isTimeSymmetric_rademacherProcess

/-- Non-triviality witness: the equal-time two-point Schwinger function of `rademacherProcess`
is $G^{(2)}(0, 0) = 1$, whereas $G^{(2)}(0, 1) = 0$. -/
theorem schwinger_two_rademacherProcess_diag_and_offDiag :
    schwinger rademacherProcess rademacherPathMeasure ![0, 0] = 1 ∧
      schwinger rademacherProcess rademacherPathMeasure ![0, 1] = 0 := by
  constructor
  · rw [schwinger_two_eq]
    have hpt : (fun ω : ℝ → Bool ↦ rademacherProcess 0 ω * rademacherProcess 0 ω) =
        fun _ ↦ (1 : ℝ) := by
      ext ω; rcases rademacherProcess_eq_one_or_neg_one 0 ω with h | h <;> rw [h] <;> norm_num
    rw [hpt, integral_const, probReal_univ, one_smul]
  · rw [schwinger_two_eq]
    have hindep : iIndepFun (fun (s : ℝ) (ω : ℝ → Bool) ↦ ω s) rademacherPathMeasure := by
      rw [rademacherPathMeasure_def]
      exact iIndepFun_infinitePi (P := fun _ : ℝ ↦ rademacherBoolMeasure)
        (X := fun (_ : ℝ) (b : Bool) ↦ b) (fun _ ↦ measurable_id)
    have h01 : IndepFun (rademacherProcess 0) (rademacherProcess 1) rademacherPathMeasure :=
      (hindep.indepFun zero_ne_one).comp
        (measurable_of_countable (fun b : Bool ↦ if b then (1 : ℝ) else -1))
        (measurable_of_countable (fun b : Bool ↦ if b then (1 : ℝ) else -1))
    have hint0 : Integrable (rademacherProcess 0) rademacherPathMeasure :=
      integrable_of_bdd_markov (measurable_rademacherProcess 0) (C := 1) fun ω ↦ by
        rcases rademacherProcess_eq_one_or_neg_one 0 ω with h | h <;> rw [h] <;> norm_num
    have hint1 : Integrable (rademacherProcess 1) rademacherPathMeasure :=
      integrable_of_bdd_markov (measurable_rademacherProcess 1) (C := 1) fun ω ↦ by
        rcases rademacherProcess_eq_one_or_neg_one 1 ω with h | h <;> rw [h] <;> norm_num
    rw [h01.integral_fun_mul_eq_mul_integral
      hint0.aestronglyMeasurable hint1.aestronglyMeasurable]
    have hmean0 : (∫ ω, rademacherProcess 0 ω ∂rademacherPathMeasure) = 0 := by
      have hmap : rademacherPathMeasure.map (fun ω : ℝ → Bool ↦ ω 0) = rademacherBoolMeasure := by
        rw [rademacherPathMeasure_def]
        exact Measure.infinitePi_map_eval (fun _ : ℝ ↦ rademacherBoolMeasure) 0
      let f : Bool → ℝ := fun b ↦ if b then 1 else -1
      have hf : Measurable f := measurable_of_countable f
      have : IsFiniteMeasure ((1 / 2 : ℝ≥0∞) • Measure.dirac true) := ⟨by simp⟩
      have : IsFiniteMeasure ((1 / 2 : ℝ≥0∞) • Measure.dirac false) := ⟨by simp⟩
      have hint_t : Integrable f ((1 / 2 : ℝ≥0∞) • Measure.dirac true) :=
        integrable_of_bdd_markov (P := (1 / 2 : ℝ≥0∞) • Measure.dirac true) hf (C := 1) fun b ↦ by
          cases b <;> simp [f]
      have hint_f : Integrable f ((1 / 2 : ℝ≥0∞) • Measure.dirac false) :=
        integrable_of_bdd_markov (P := (1 / 2 : ℝ≥0∞) • Measure.dirac false) hf (C := 1) fun b ↦ by
          cases b <;> simp [f]
      change (∫ ω, f (ω 0) ∂rademacherPathMeasure) = 0
      rw [← integral_map (measurable_pi_apply 0).aemeasurable hf.aestronglyMeasurable, hmap,
        rademacherBoolMeasure_def, integral_add_measure hint_t hint_f, integral_smul_measure,
        integral_smul_measure, integral_dirac, integral_dirac]
      simp [f]
    rw [hmean0, zero_mul]

end ArbitraryTimeAndWitness

end Papers.arxiv_2504_05462
