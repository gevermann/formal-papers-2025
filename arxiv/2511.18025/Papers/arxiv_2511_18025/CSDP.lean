module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yifan Luo, Meng Zhang, Jin Xu, Junting
   Chen, Jianwei Huang, "Correlated-Sequence Differential Privacy", arXiv:2511.18025 (v1),
   https://arxiv.org/abs/2511.18025, DOI: https://doi.org/10.1109/ICCCN65249.2025.11133721.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.DifferentialPrivacy.TotalVariationAmplification
public import Papers.arxiv_2511_18025.Preliminaries

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-!
# Correlated-Sequence Differential Privacy (CSDP) and FRAN

This module formalizes the spatio-temporal database model, Correlated-Sequence Differential
Privacy (CSDP), and the Freshness-Regulated Adaptive Noise (FRAN) mechanism (including the
fresh-data guarantee and coupled two-slot sharpness witness) from Section IV of Luo,
Zhang, Xu, Chen, and Huang, *Correlated-Sequence Differential Privacy* (`arXiv:2511.18025v1`),
under standard Lean axioms:

1. **Spatio-temporal databases and $t$-neighbouring relations (Definition 5)**:
   `TimeSliceNeighboring` (differing in one source at slot $t$) and `ExactTimeNeighboring`
   (differing at a single $(i_0, t)$ entry across all time slots), with symmetry and constructors.
2. **Conditional database laws and CSDP (Definition 6)**:
   `sliceMarginal`, `condDatabasePMF`, `condMechanismOutput`, slot-indexed `IsCSDPAt`, and global
   `IsCSDP`, with probability-ratio equivalence `isCSDP_iff_measureReal`, equivalence over
   `ExactTimeNeighboring`, monotonicity, and measurable post-processing invariance.
3. **FRAN mechanism (Algorithm 1) and fresh-data regime**:
   `franAgedIndex`, `franAgedSnapshot`, `franMechanism`, conditional representation
   `franMechanism_condOutput_eq_bind`, fresh-data guarantees (`franMechanism_fresh_isCSDPAt`,
   `franMechanism_fresh_isCSDP_of_subsingleton`), and a coupled two-slot sharpness witness for
   fixed-$t$ FRAN.

Generalizations of DP and ADP (Lemma 1) appear in `Papers.arxiv_2511_18025.CSDPGeneralization`.
-/

public section

namespace Papers.arxiv_2511_18025

open MeasureTheory ProbabilityTheory InformationTheory
open scoped BigOperators ENNReal

/-! ### Spatio-temporal databases and $t$-neighbouring relations (Definition 5) -/

section Neighboring

variable {𝒳 : Type*} {s T : ℕ}

/-- Two spatio-temporal databases $X, X' : \mathrm{Fin}\,T \to \mathrm{Fin}\,s \to \mathcal{X}$
are time-$t$ slice neighbours when their snapshots at slot $t$ have Hamming distance $1$. -/
def TimeSliceNeighboring (t : Fin T) (X X' : Fin T → Fin s → 𝒳) : Prop :=
  HammingDistOne (X t) (X' t)

/-- Unfolding formula for `TimeSliceNeighboring`. -/
lemma timeSliceNeighboring_def (t : Fin T) (X X' : Fin T → Fin s → 𝒳) :
    TimeSliceNeighboring t X X' = HammingDistOne (X t) (X' t) := by rfl

/-- Characterization of `TimeSliceNeighboring` in terms of `HammingDistOne` at slot $t$. -/
lemma timeSliceNeighboring_iff (t : Fin T) (X X' : Fin T → Fin s → 𝒳) :
    TimeSliceNeighboring t X X' ↔ HammingDistOne (X t) (X' t) := Iff.rfl

/-- Explicit single-coordinate characterization of `TimeSliceNeighboring`. -/
@[simp, grind =]
lemma timeSliceNeighboring_iff_exists (t : Fin T) (X X' : Fin T → Fin s → 𝒳) :
    TimeSliceNeighboring t X X' ↔
      ∃ i₀ : Fin s, X t i₀ ≠ X' t i₀ ∧ ∀ i : Fin s, i ≠ i₀ → X t i = X' t i := by
  rw [timeSliceNeighboring_iff, hammingDistOne_iff]

/-- Symmetry of `TimeSliceNeighboring`. -/
lemma timeSliceNeighboring_symm {t : Fin T} {X X' : Fin T → Fin s → 𝒳}
    (h : TimeSliceNeighboring t X X') : TimeSliceNeighboring t X' X :=
  HammingDistOne.symm h

/-- No database is a time-$t$ slice neighbour of itself. -/
lemma not_timeSliceNeighboring_self (t : Fin T) (X : Fin T → Fin s → 𝒳) :
    ¬ TimeSliceNeighboring t X X := fun h ↦ HammingDistOne.ne h rfl

/-- Two spatio-temporal databases are exact time-$t$ neighbours if they agree outside slot $t$
and differ at exactly one source index $i_0$ at slot $t$. -/
def ExactTimeNeighboring (t : Fin T) (X X' : Fin T → Fin s → 𝒳) : Prop :=
  HammingDistOne (X t) (X' t) ∧ ∀ u : Fin T, u ≠ t → X u = X' u

/-- Unfolding formula for `ExactTimeNeighboring`. -/
lemma exactTimeNeighboring_def (t : Fin T) (X X' : Fin T → Fin s → 𝒳) :
    ExactTimeNeighboring t X X' =
      (HammingDistOne (X t) (X' t) ∧ ∀ u : Fin T, u ≠ t → X u = X' u) := by rfl

/-- Characterization of `ExactTimeNeighboring`. -/
lemma exactTimeNeighboring_iff (t : Fin T) (X X' : Fin T → Fin s → 𝒳) :
    ExactTimeNeighboring t X X' ↔
      HammingDistOne (X t) (X' t) ∧ ∀ u : Fin T, u ≠ t → X u = X' u := Iff.rfl

/-- Entrywise characterization of `ExactTimeNeighboring`: $X$ and $X'$ differ at a single
$(i_0, t)$ coordinate and agree at all $(u, i) \neq (t, i_0)$. -/
@[simp, grind =]
lemma exactTimeNeighboring_iff_coord (t : Fin T) (X X' : Fin T → Fin s → 𝒳) :
    ExactTimeNeighboring t X X' ↔
      ∃ i₀ : Fin s, X t i₀ ≠ X' t i₀ ∧
        ∀ (u : Fin T) (i : Fin s), (u ≠ t ∨ i ≠ i₀) → X u i = X' u i := by
  rw [exactTimeNeighboring_iff, hammingDistOne_iff]
  constructor
  · rintro ⟨⟨i₀, hNe, hi⟩, hu⟩
    refine ⟨i₀, hNe, fun u i hui ↦ ?_⟩
    rcases hui with hut | hii
    · exact congrFun (hu u hut) i
    · by_cases hut : u = t
      · subst hut; exact hi i hii
      · exact congrFun (hu u hut) i
  · rintro ⟨i₀, hNe, hcoord⟩
    exact ⟨⟨i₀, hNe, fun i hi ↦ hcoord t i (Or.inr hi)⟩,
      fun u hu ↦ funext fun i ↦ hcoord u i (Or.inl hu)⟩

/-- Exact time-$t$ neighbours are in particular time-$t$ slice neighbours. -/
lemma exactTimeNeighboring_imp_timeSliceNeighboring {t : Fin T} {X X' : Fin T → Fin s → 𝒳}
    (h : ExactTimeNeighboring t X X') : TimeSliceNeighboring t X X' := h.1

/-- Symmetry of `ExactTimeNeighboring`. -/
lemma exactTimeNeighboring_symm {t : Fin T} {X X' : Fin T → Fin s → 𝒳}
    (h : ExactTimeNeighboring t X X') : ExactTimeNeighboring t X' X :=
  ⟨HammingDistOne.symm h.1, fun u hu ↦ (h.2 u hu).symm⟩

/-- Updating slice $t$ of $X$ to a Hamming-distance-$1$ snapshot $x'_t$ yields an exact
time-$t$ neighbour. -/
lemma exactTimeNeighboring_update_slice (X : Fin T → Fin s → 𝒳) (t : Fin T)
    {x'_t : Fin s → 𝒳} (hx : HammingDistOne (X t) x'_t) :
    ExactTimeNeighboring t X (Function.update X t x'_t) :=
  ⟨by simpa using hx, fun u hu ↦ (Function.update_of_ne hu x'_t X).symm⟩

/-- Any Hamming-distance-$1$ pair $(x_t, x'_t)$ lifts to exact time-$t$ neighbouring databases
agreeing with $x_t$ and $x'_t$ at slot $t$. -/
lemma exists_exactTimeNeighboring_of_hammingDistOne (t : Fin T) {x_t x'_t : Fin s → 𝒳}
    (hx : HammingDistOne x_t x'_t) :
    ∃ X X' : Fin T → Fin s → 𝒳,
      ExactTimeNeighboring t X X' ∧ X t = x_t ∧ X' t = x'_t :=
  ⟨fun _ ↦ x_t, Function.update (fun _ ↦ x_t) t x'_t,
    exactTimeNeighboring_update_slice _ t hx, rfl, by simp⟩

/-- Non-vacuity witness: when $T > 0$, $s > 0$, and $\mathcal{X}$ is nontrivial, there exist
exact time-$t$ neighbouring databases. -/
lemma exists_exactTimeNeighboring [Nontrivial 𝒳] [NeZero s] (t : Fin T) :
    ∃ X X' : Fin T → Fin s → 𝒳, ExactTimeNeighboring t X X' := by
  obtain ⟨x_t, x'_t, hx⟩ := exists_hammingDistOne (Z := 𝒳) (n := s)
  obtain ⟨X, X', hExact, _, _⟩ := exists_exactTimeNeighboring_of_hammingDistOne t hx
  exact ⟨X, X', hExact⟩

end Neighboring

/-! ### Conditional database laws and CSDP (Definition 6) -/

section CSDP

variable {𝒳 : Type*} {s T : ℕ}

/-- Marginal PMF of the time-$t$ slice $X_t$ under a joint database distribution $\pi$. -/
noncomputable def sliceMarginal (π : PMF (Fin T → Fin s → 𝒳)) (t : Fin T) : PMF (Fin s → 𝒳) :=
  π.map (fun X ↦ X t)

/-- Unfolding formula for `sliceMarginal`. -/
lemma sliceMarginal_def (π : PMF (Fin T → Fin s → 𝒳)) (t : Fin T) :
    sliceMarginal π t = π.map (fun X ↦ X t) := by rfl

/-- Pointwise evaluation formula for `sliceMarginal`. -/
@[simp, grind =]
lemma sliceMarginal_apply (π : PMF (Fin T → Fin s → 𝒳)) (t : Fin T) (x_t : Fin s → 𝒳) :
    sliceMarginal π t x_t = ∑' X : Fin T → Fin s → 𝒳, {Y | Y t = x_t}.indicator π X := by
  classical
  rw [sliceMarginal_def, PMF.map_apply]
  refine tsum_congr fun X ↦ ?_
  by_cases hX : X t = x_t
  · simp [hX]
  · simp [hX, Ne.symm hX]

/-- Finite-sum evaluation formula for `sliceMarginal` when $\mathcal{X}$ is finite. -/
lemma sliceMarginal_apply_sum [Fintype 𝒳] (π : PMF (Fin T → Fin s → 𝒳)) (t : Fin T)
    (x_t : Fin s → 𝒳) :
    sliceMarginal π t x_t = ∑ X : Fin T → Fin s → 𝒳, {Y | Y t = x_t}.indicator π X := by
  rw [sliceMarginal_apply, tsum_fintype]

/-- A realization $X$ with $X_t = x_t$ has prior mass at most `sliceMarginal π t x_t`. -/
lemma le_sliceMarginal_of_eq (π : PMF (Fin T → Fin s → 𝒳)) {t : Fin T}
    {X : Fin T → Fin s → 𝒳} {x_t : Fin s → 𝒳} (hX : X t = x_t) :
    π X ≤ sliceMarginal π t x_t := by
  rw [sliceMarginal_apply]
  have hterm : π X = {Y : Fin T → Fin s → 𝒳 | Y t = x_t}.indicator π X :=
    (Set.indicator_of_mem hX π).symm
  rw [hterm]
  exact le_tsum (fun Y : Fin T → Fin s → 𝒳 ↦ {Z | Z t = x_t}.indicator π Y) X

/-- If $\pi(X) \neq 0$, then the marginal probability at $X_t$ is nonzero. -/
lemma sliceMarginal_ne_zero_of_ne_zero (π : PMF (Fin T → Fin s → 𝒳)) (t : Fin T)
    {X : Fin T → Fin s → 𝒳} (hX : π X ≠ 0) : sliceMarginal π t (X t) ≠ 0 :=
  fun h0 ↦ hX (le_zero_iff.mp ((le_sliceMarginal_of_eq π rfl).trans_eq h0))

/-- Conditional database distribution $\Pr[X_{1:T} = \cdot \mid X_t = x_t]$ given a positive
time-$t$ marginal $\Pr[X_t = x_t] \neq 0$. -/
noncomputable def condDatabasePMF (π : PMF (Fin T → Fin s → 𝒳)) (t : Fin T)
    (x_t : Fin s → 𝒳) (hx : sliceMarginal π t x_t ≠ 0) : PMF (Fin T → Fin s → 𝒳) := by
  refine ⟨{Y : Fin T → Fin s → 𝒳 | Y t = x_t}.indicator
    (fun X ↦ π X / sliceMarginal π t x_t), ?_⟩
  refine CompleteLattice.summable.hasSum_iff.mpr ?_
  have hsum : (∑' X : Fin T → Fin s → 𝒳, {Y | Y t = x_t}.indicator π X) =
      sliceMarginal π t x_t := (sliceMarginal_apply π t x_t).symm
  have hm_ne_top : sliceMarginal π t x_t ≠ ⊤ := (sliceMarginal π t).apply_ne_top x_t
  calc
    (∑' X : Fin T → Fin s → 𝒳,
        {Y | Y t = x_t}.indicator (fun Z ↦ π Z / sliceMarginal π t x_t) X)
        = ∑' X : Fin T → Fin s → 𝒳,
            {Y | Y t = x_t}.indicator π X * (sliceMarginal π t x_t)⁻¹ := by
          classical
          refine tsum_congr fun X ↦ ?_
          by_cases hX : X t = x_t
          · simp [hX, div_eq_mul_inv]
          · simp [hX]
    _ = (∑' X : Fin T → Fin s → 𝒳, {Y | Y t = x_t}.indicator π X) *
          (sliceMarginal π t x_t)⁻¹ := ENNReal.tsum_mul_right
    _ = sliceMarginal π t x_t * (sliceMarginal π t x_t)⁻¹ := by rw [hsum]
    _ = 1 := ENNReal.mul_inv_cancel hx hm_ne_top

/-- Unfolding formula for `condDatabasePMF`. -/
lemma condDatabasePMF_def (π : PMF (Fin T → Fin s → 𝒳)) (t : Fin T) (x_t : Fin s → 𝒳)
    (hx : sliceMarginal π t x_t ≠ 0) (X : Fin T → Fin s → 𝒳) :
    condDatabasePMF π t x_t hx X =
      {Y | Y t = x_t}.indicator (fun Z ↦ π Z / sliceMarginal π t x_t) X := by rfl

/-- Evaluation formula for `condDatabasePMF`. -/
@[grind =]
lemma condDatabasePMF_apply (π : PMF (Fin T → Fin s → 𝒳)) (t : Fin T) (x_t : Fin s → 𝒳)
    (hx : sliceMarginal π t x_t ≠ 0) (X : Fin T → Fin s → 𝒳) :
    condDatabasePMF π t x_t hx X =
      {Y | Y t = x_t}.indicator (fun Z ↦ π Z / sliceMarginal π t x_t) X := by rfl

/-- Evaluation of `condDatabasePMF` on a realization matching $x_t$ at slot $t$. -/
@[simp, grind =]
lemma condDatabasePMF_apply_of_eq (π : PMF (Fin T → Fin s → 𝒳)) (t : Fin T) (x_t : Fin s → 𝒳)
    (hx : sliceMarginal π t x_t ≠ 0) {X : Fin T → Fin s → 𝒳} (hX : X t = x_t) :
    condDatabasePMF π t x_t hx X = π X / sliceMarginal π t x_t := by
  rw [condDatabasePMF_apply, Set.indicator_of_mem hX]

/-- Evaluation of `condDatabasePMF` on a realization differing from $x_t$ at slot $t$. -/
@[simp, grind =]
lemma condDatabasePMF_apply_of_ne (π : PMF (Fin T → Fin s → 𝒳)) (t : Fin T) (x_t : Fin s → 𝒳)
    (hx : sliceMarginal π t x_t ≠ 0) {X : Fin T → Fin s → 𝒳} (hX : X t ≠ x_t) :
    condDatabasePMF π t x_t hx X = 0 := by
  rw [condDatabasePMF_apply, Set.indicator_of_notMem hX]

/-- Pushing `condDatabasePMF π t x_t hx` forward to slot $t$ recovers `PMF.pure x_t`. -/
@[simp, grind =]
theorem condDatabasePMF_map_eval_self (π : PMF (Fin T → Fin s → 𝒳)) (t : Fin T)
    (x_t : Fin s → 𝒳) (hx : sliceMarginal π t x_t ≠ 0) :
    (condDatabasePMF π t x_t hx).map (fun X ↦ X t) = PMF.pure x_t := by
  classical
  ext y
  rw [PMF.map_apply]
  by_cases hy : y = x_t
  · subst hy
    trans ∑' X : Fin T → Fin s → 𝒳, condDatabasePMF π t y hx X
    · refine tsum_congr fun X ↦ ?_
      split_ifs with hX
      · rfl
      · exact (condDatabasePMF_apply_of_ne _ _ _ _ (Ne.symm hX)).symm
    · rw [(condDatabasePMF π t y hx).tsum_coe]
      simp
  · trans ∑' _ : Fin T → Fin s → 𝒳, (0 : ℝ≥0∞)
    · refine tsum_congr fun X ↦ ?_
      split_ifs with hX
      · exact condDatabasePMF_apply_of_ne _ _ _ _ (by rw [← hX]; exact hy)
      · rfl
    · simp [tsum_zero, hy]

/-- Conditional output law $\Pr[M(X_{1:T}) \in \cdot \mid X_t = x_t]$ of mechanism $M$ under
prior $\pi$. -/
noncomputable def condMechanismOutput {Y : Type*} [MeasurableSpace 𝒳] [MeasurableSpace Y]
    (π : PMF (Fin T → Fin s → 𝒳)) (M : (Fin T → Fin s → 𝒳) → Measure Y)
    (t : Fin T) (x_t : Fin s → 𝒳) (hx : sliceMarginal π t x_t ≠ 0) : Measure Y :=
  (condDatabasePMF π t x_t hx).toMeasure.bind M

/-- Unfolding formula for `condMechanismOutput`. -/
lemma condMechanismOutput_def {Y : Type*} [MeasurableSpace 𝒳] [MeasurableSpace Y]
    (π : PMF (Fin T → Fin s → 𝒳)) (M : (Fin T → Fin s → 𝒳) → Measure Y) :
    condMechanismOutput π M =
      fun t x_t hx ↦ (condDatabasePMF π t x_t hx).toMeasure.bind M := by rfl

/-- Evaluation formula for `condMechanismOutput`. -/
@[simp, grind =]
lemma condMechanismOutput_apply {Y : Type*} [MeasurableSpace 𝒳] [MeasurableSpace Y]
    (π : PMF (Fin T → Fin s → 𝒳)) (M : (Fin T → Fin s → 𝒳) → Measure Y)
    (t : Fin T) (x_t : Fin s → 𝒳) (hx : sliceMarginal π t x_t ≠ 0) :
    condMechanismOutput π M t x_t hx = (condDatabasePMF π t x_t hx).toMeasure.bind M := by rfl

/-- `condMechanismOutput` is a probability measure whenever `M` is a measurable probability
kernel. -/
lemma isProbabilityMeasure_condMechanismOutput {Y : Type*} [MeasurableSpace 𝒳] [MeasurableSpace Y]
    (π : PMF (Fin T → Fin s → 𝒳)) (M : (Fin T → Fin s → 𝒳) → Measure Y)
    (hMm : Measurable M) (hMprob : ∀ X, IsProbabilityMeasure (M X))
    (t : Fin T) (x_t : Fin s → 𝒳) (hx : sliceMarginal π t x_t ≠ 0) :
    IsProbabilityMeasure (condMechanismOutput π M t x_t hx) := by
  rw [condMechanismOutput_apply]
  exact isProbabilityMeasure_bind hMm.aemeasurable (ae_of_all _ hMprob)

/-- Factoring `condMechanismOutput` of a composition `M₀ ∘ g` through `(condDatabasePMF π t
x_t hx).map g`. -/
theorem condMechanismOutput_map_bind {Z Y : Type*}
    [MeasurableSpace 𝒳] [MeasurableSpace Z] [MeasurableSpace Y]
    (π : PMF (Fin T → Fin s → 𝒳)) (t : Fin T) (x_t : Fin s → 𝒳)
    (hx : sliceMarginal π t x_t ≠ 0) (g : (Fin T → Fin s → 𝒳) → Z) (hg : Measurable g)
    (M₀ : Z → Measure Y) (hM₀ : Measurable M₀) :
    condMechanismOutput π (fun X ↦ M₀ (g X)) t x_t hx =
      ((condDatabasePMF π t x_t hx).map g).toMeasure.bind M₀ := by
  rw [condMechanismOutput_apply, ← Measure.bind_map hg.aemeasurable hM₀.aemeasurable,
    PMF.toMeasure_map g (condDatabasePMF π t x_t hx) hg]

/-- Time-$t$ Correlated-Sequence Differential Privacy: at release slot $t$, conditioning on
time-$t$ slice neighbours produces $(\varepsilon_S, 0)$-indistinguishable output distributions for
every $\pi \in \Lambda$. -/
def IsCSDPAt {Y : Type*} [MeasurableSpace 𝒳] [MeasurableSpace Y]
    (t : Fin T) (M : (Fin T → Fin s → 𝒳) → Measure Y) (ε_S : ℝ)
    (Λ : Set (PMF (Fin T → Fin s → 𝒳))) : Prop :=
  ∀ π ∈ Λ, ∀ (x_t x'_t : Fin s → 𝒳), HammingDistOne x_t x'_t →
    ∀ (hx : sliceMarginal π t x_t ≠ 0) (hx' : sliceMarginal π t x'_t ≠ 0),
      IsApproxIndistinguishable ε_S 0
        (condMechanismOutput π M t x_t hx)
        (condMechanismOutput π M t x'_t hx')

/-- Unfolding formula for `IsCSDPAt`. -/
lemma isCSDPAt_def {Y : Type*} [MeasurableSpace 𝒳] [MeasurableSpace Y]
    (t : Fin T) (M : (Fin T → Fin s → 𝒳) → Measure Y) (ε_S : ℝ)
    (Λ : Set (PMF (Fin T → Fin s → 𝒳))) :
    IsCSDPAt t M ε_S Λ =
      (∀ π ∈ Λ, ∀ (x_t x'_t : Fin s → 𝒳), HammingDistOne x_t x'_t →
        ∀ (hx : sliceMarginal π t x_t ≠ 0) (hx' : sliceMarginal π t x'_t ≠ 0),
          IsApproxIndistinguishable ε_S 0
            (condMechanismOutput π M t x_t hx)
            (condMechanismOutput π M t x'_t hx')) := by rfl

/-- Characterization of `IsCSDPAt`. -/
@[grind =]
lemma isCSDPAt_iff {Y : Type*} [MeasurableSpace 𝒳] [MeasurableSpace Y]
    (t : Fin T) (M : (Fin T → Fin s → 𝒳) → Measure Y) (ε_S : ℝ)
    (Λ : Set (PMF (Fin T → Fin s → 𝒳))) :
    IsCSDPAt t M ε_S Λ ↔
      ∀ π ∈ Λ, ∀ (x_t x'_t : Fin s → 𝒳), HammingDistOne x_t x'_t →
        ∀ (hx : sliceMarginal π t x_t ≠ 0) (hx' : sliceMarginal π t x'_t ≠ 0),
          IsApproxIndistinguishable ε_S 0
            (condMechanismOutput π M t x_t hx)
            (condMechanismOutput π M t x'_t hx') := Iff.rfl

/-- Correlated-Sequence Differential Privacy (Definition 6): $M$ satisfies
$(\varepsilon_S, \Lambda)$-CSDP if it satisfies `IsCSDPAt t M ε_S Λ` at every time index
$t : \mathrm{Fin}\,T$. -/
def IsCSDP {Y : Type*} [MeasurableSpace 𝒳] [MeasurableSpace Y]
    (M : (Fin T → Fin s → 𝒳) → Measure Y) (ε_S : ℝ)
    (Λ : Set (PMF (Fin T → Fin s → 𝒳))) : Prop :=
  ∀ π ∈ Λ, ∀ (t : Fin T) (x_t x'_t : Fin s → 𝒳), HammingDistOne x_t x'_t →
    ∀ (hx : sliceMarginal π t x_t ≠ 0) (hx' : sliceMarginal π t x'_t ≠ 0),
      IsApproxIndistinguishable ε_S 0
        (condMechanismOutput π M t x_t hx)
        (condMechanismOutput π M t x'_t hx')

/-- Unfolding formula for `IsCSDP`. -/
lemma isCSDP_def {Y : Type*} [MeasurableSpace 𝒳] [MeasurableSpace Y]
    (M : (Fin T → Fin s → 𝒳) → Measure Y) (ε_S : ℝ)
    (Λ : Set (PMF (Fin T → Fin s → 𝒳))) :
    IsCSDP M ε_S Λ =
      (∀ π ∈ Λ, ∀ (t : Fin T) (x_t x'_t : Fin s → 𝒳), HammingDistOne x_t x'_t →
        ∀ (hx : sliceMarginal π t x_t ≠ 0) (hx' : sliceMarginal π t x'_t ≠ 0),
          IsApproxIndistinguishable ε_S 0
            (condMechanismOutput π M t x_t hx)
            (condMechanismOutput π M t x'_t hx')) := by rfl

/-- Characterization of `IsCSDP`. -/
@[grind =]
lemma isCSDP_iff {Y : Type*} [MeasurableSpace 𝒳] [MeasurableSpace Y]
    (M : (Fin T → Fin s → 𝒳) → Measure Y) (ε_S : ℝ)
    (Λ : Set (PMF (Fin T → Fin s → 𝒳))) :
    IsCSDP M ε_S Λ ↔
      ∀ π ∈ Λ, ∀ (t : Fin T) (x_t x'_t : Fin s → 𝒳), HammingDistOne x_t x'_t →
        ∀ (hx : sliceMarginal π t x_t ≠ 0) (hx' : sliceMarginal π t x'_t ≠ 0),
          IsApproxIndistinguishable ε_S 0
            (condMechanismOutput π M t x_t hx)
            (condMechanismOutput π M t x'_t hx') := Iff.rfl

/-- `IsCSDP` holds if and only if `IsCSDPAt t` holds for every time index $t$. -/
theorem isCSDP_iff_forall_isCSDPAt {Y : Type*} [MeasurableSpace 𝒳] [MeasurableSpace Y]
    (M : (Fin T → Fin s → 𝒳) → Measure Y) (ε_S : ℝ)
    (Λ : Set (PMF (Fin T → Fin s → 𝒳))) :
    IsCSDP M ε_S Λ ↔ ∀ t : Fin T, IsCSDPAt t M ε_S Λ :=
  ⟨fun h t π hπ x_t x'_t hHam hx hx' ↦ h π hπ t x_t x'_t hHam hx hx',
    fun h π hπ t x_t x'_t hHam hx hx' ↦ h t π hπ x_t x'_t hHam hx hx'⟩

/-- Projection from `IsCSDP` to a fixed time slot $t$. -/
lemma IsCSDP.isCSDPAt {Y : Type*} [MeasurableSpace 𝒳] [MeasurableSpace Y]
    {M : (Fin T → Fin s → 𝒳) → Measure Y} {ε_S : ℝ}
    {Λ : Set (PMF (Fin T → Fin s → 𝒳))} (h : IsCSDP M ε_S Λ) (t : Fin T) :
    IsCSDPAt t M ε_S Λ := (isCSDP_iff_forall_isCSDPAt M ε_S Λ).mp h t

/-- Probability-ratio characterization of `IsCSDP` matching inequality (10) in Definition 6:
$\Pr[M(X_{1:T}) \in S \mid x_t] \le e^{\varepsilon_S} \Pr[M(X'_{1:T}) \in S \mid x'_t]$. -/
theorem isCSDP_iff_measureReal {Y : Type*} [MeasurableSpace 𝒳] [MeasurableSpace Y]
    (M : (Fin T → Fin s → 𝒳) → Measure Y) (hMm : Measurable M)
    (hMprob : ∀ X, IsProbabilityMeasure (M X)) (ε_S : ℝ)
    (Λ : Set (PMF (Fin T → Fin s → 𝒳))) :
    IsCSDP M ε_S Λ ↔
      ∀ π ∈ Λ, ∀ (t : Fin T) (x_t x'_t : Fin s → 𝒳), HammingDistOne x_t x'_t →
        ∀ (hx : sliceMarginal π t x_t ≠ 0) (hx' : sliceMarginal π t x'_t ≠ 0),
          ∀ S : Set Y, MeasurableSet S →
            (condMechanismOutput π M t x_t hx).real S ≤
              Real.exp ε_S * (condMechanismOutput π M t x'_t hx').real S := by
  rw [isCSDP_iff]
  refine ⟨fun h π hπ t x_t x'_t hHam hx hx' S hS ↦ ?_,
    fun h π hπ t x_t x'_t hHam hx hx' ↦ ?_⟩
  · simpa using ((h π hπ t x_t x'_t hHam hx hx').approxIndistinguishableReal hS).1
  · have _ := isProbabilityMeasure_condMechanismOutput π M hMm hMprob t x_t hx
    have _ := isProbabilityMeasure_condMechanismOutput π M hMm hMprob t x'_t hx'
    rw [isApproxIndistinguishable_iff_forall]
    intro S hS
    rw [approxIndistinguishableReal_iff, add_zero, add_zero]
    exact ⟨h π hπ t x_t x'_t hHam hx hx' S hS,
      h π hπ t x'_t x_t hHam.symm hx' hx S hS⟩

/-- `IsCSDP` is equivalent to quantifying over `ExactTimeNeighboring t X X'`. -/
theorem isCSDP_iff_forall_exactTimeNeighboring {Y : Type*} [MeasurableSpace 𝒳] [MeasurableSpace Y]
    (M : (Fin T → Fin s → 𝒳) → Measure Y) (ε_S : ℝ)
    (Λ : Set (PMF (Fin T → Fin s → 𝒳))) :
    IsCSDP M ε_S Λ ↔
      ∀ π ∈ Λ, ∀ (t : Fin T) (X X' : Fin T → Fin s → 𝒳), ExactTimeNeighboring t X X' →
        ∀ (hx : sliceMarginal π t (X t) ≠ 0) (hx' : sliceMarginal π t (X' t) ≠ 0),
          IsApproxIndistinguishable ε_S 0
            (condMechanismOutput π M t (X t) hx)
            (condMechanismOutput π M t (X' t) hx') := by
  rw [isCSDP_iff]
  refine ⟨fun h π hπ t X X' hExact hx hx' ↦ h π hπ t (X t) (X' t) hExact.1 hx hx',
    fun h π hπ t x_t x'_t hHam hx hx' ↦ ?_⟩
  obtain ⟨X, X', hExact, rfl, rfl⟩ := exists_exactTimeNeighboring_of_hammingDistOne t hHam
  exact h π hπ t X X' hExact hx hx'

/-- Monotonicity of `IsCSDPAt` in the privacy budget $\varepsilon_S$. -/
lemma IsCSDPAt.mono {Y : Type*} [MeasurableSpace 𝒳] [MeasurableSpace Y]
    {t : Fin T} {M : (Fin T → Fin s → 𝒳) → Measure Y} {ε₁ ε₂ : ℝ}
    {Λ : Set (PMF (Fin T → Fin s → 𝒳))} (h : IsCSDPAt t M ε₁ Λ) (hε : ε₁ ≤ ε₂) :
    IsCSDPAt t M ε₂ Λ :=
  fun π hπ x_t x'_t hHam hx hx' ↦ (h π hπ x_t x'_t hHam hx hx').mono hε le_rfl

/-- Measurable post-processing invariance for `IsCSDPAt`. -/
theorem IsCSDPAt.map {Y Y' : Type*} [MeasurableSpace 𝒳] [MeasurableSpace Y] [MeasurableSpace Y']
    {t : Fin T} {M : (Fin T → Fin s → 𝒳) → Measure Y} {ε_S : ℝ}
    {Λ : Set (PMF (Fin T → Fin s → 𝒳))} (h : IsCSDPAt t M ε_S Λ)
    (hMm : Measurable M) {g : Y → Y'} (hg : Measurable g) :
    IsCSDPAt t (fun X ↦ (M X).map g) ε_S Λ := by
  intro π hπ x_t x'_t hHam hx hx'
  have hmap (u : Fin s → 𝒳) (hu : sliceMarginal π t u ≠ 0) :
      condMechanismOutput π (fun X ↦ (M X).map g) t u hu =
        (condMechanismOutput π M t u hu).map g := by
    rw [condMechanismOutput_apply, condMechanismOutput_apply,
      (Measure.map_bind hMm.aemeasurable hg.aemeasurable).symm]
  rw [hmap x_t hx, hmap x'_t hx']
  exact (h π hπ x_t x'_t hHam hx hx').map hg

/-- Monotonicity of `IsCSDP` in the privacy budget $\varepsilon_S$. -/
lemma IsCSDP.mono {Y : Type*} [MeasurableSpace 𝒳] [MeasurableSpace Y]
    {M : (Fin T → Fin s → 𝒳) → Measure Y} {ε₁ ε₂ : ℝ}
    {Λ : Set (PMF (Fin T → Fin s → 𝒳))} (h : IsCSDP M ε₁ Λ) (hε : ε₁ ≤ ε₂) :
    IsCSDP M ε₂ Λ :=
  (isCSDP_iff_forall_isCSDPAt _ _ _).mpr fun t ↦ (h.isCSDPAt t).mono hε

/-- Measurable post-processing invariance for `IsCSDP`. -/
theorem IsCSDP.map {Y Y' : Type*} [MeasurableSpace 𝒳] [MeasurableSpace Y] [MeasurableSpace Y']
    {M : (Fin T → Fin s → 𝒳) → Measure Y} {ε_S : ℝ} {Λ : Set (PMF (Fin T → Fin s → 𝒳))}
    (h : IsCSDP M ε_S Λ) (hMm : Measurable M) {g : Y → Y'} (hg : Measurable g) :
    IsCSDP (fun X ↦ (M X).map g) ε_S Λ :=
  (isCSDP_iff_forall_isCSDPAt _ _ _).mpr fun t ↦ (h.isCSDPAt t).map hMm hg

end CSDP

/-! ### FRAN mechanism (Algorithm 1) and fresh-data regime -/

section FRAN

/-- Aged time index $t - A^{(i)}_t \in \mathrm{Fin}\,T$ for source $i$ under bounded AoI
$A^{(i)}_t \le t$. -/
def franAgedIndex {s T : ℕ} (t : Fin T) (A : Fin s → ℕ) (hA : ∀ i, A i ≤ t.1)
    (i : Fin s) : Fin T :=
  ⟨t.1 - A i,
    Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_right _ (A i)) (Nat.sub_add_cancel (hA i)).le)
      t.isLt⟩

/-- Unfolding formula for `franAgedIndex`. -/
lemma franAgedIndex_def {s T : ℕ} (t : Fin T) (A : Fin s → ℕ) (hA : ∀ i, A i ≤ t.1)
    (i : Fin s) :
    franAgedIndex t A hA i =
      ⟨t.1 - A i,
        Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_right _ (A i)) (Nat.sub_add_cancel (hA i)).le)
          t.isLt⟩ := by
  rfl

/-- Natural-number value of `franAgedIndex`. -/
@[simp, grind =]
lemma franAgedIndex_val {s T : ℕ} (t : Fin T) (A : Fin s → ℕ) (hA : ∀ i, A i ≤ t.1)
    (i : Fin s) : (franAgedIndex t A hA i).1 = t.1 - A i := by
  rfl

/-- Adding the AoI back to `franAgedIndex` recovers `t.1`. -/
lemma franAgedIndex_add_aoi {s T : ℕ} (t : Fin T) (A : Fin s → ℕ) (hA : ∀ i, A i ≤ t.1)
    (i : Fin s) : (franAgedIndex t A hA i).1 + A i = t.1 :=
  Nat.sub_add_cancel (hA i)

/-- At zero AoI ($A = 0$), `franAgedIndex` reduces to $t$. -/
@[simp, grind =]
lemma franAgedIndex_zero {s T : ℕ} (t : Fin T) (h0 : ∀ _ : Fin s, 0 ≤ t.1) (i : Fin s) :
    franAgedIndex t (fun _ ↦ 0) h0 i = t := by
  ext
  simp

/-- Aged snapshot $\tilde{\boldsymbol{x}}_t = (x^{(1)}_{t - A^{(1)}_t}, \dots,
x^{(s)}_{t - A^{(s)}_t})$ produced by Phase 1 (Data-Aging) of FRAN. -/
def franAgedSnapshot {𝒳 : Type*} {s T : ℕ} (t : Fin T) (A : Fin s → ℕ)
    (hA : ∀ i, A i ≤ t.1) (X : Fin T → Fin s → 𝒳) (i : Fin s) : 𝒳 :=
  X (franAgedIndex t A hA i) i

/-- Unfolding formula for `franAgedSnapshot`. -/
lemma franAgedSnapshot_def {𝒳 : Type*} {s T : ℕ} (t : Fin T) (A : Fin s → ℕ)
    (hA : ∀ i, A i ≤ t.1) :
    (franAgedSnapshot (𝒳 := 𝒳) t A hA) =
      fun X i ↦ X (franAgedIndex t A hA i) i := by rfl

/-- Entrywise evaluation formula for `franAgedSnapshot`. -/
@[simp, grind =]
lemma franAgedSnapshot_apply {𝒳 : Type*} {s T : ℕ} (t : Fin T) (A : Fin s → ℕ)
    (hA : ∀ i, A i ≤ t.1) (X : Fin T → Fin s → 𝒳) (i : Fin s) :
    franAgedSnapshot t A hA X i = X (franAgedIndex t A hA i) i := by rfl

/-- `franAgedSnapshot t A hA` is measurable for any measurable space $\mathcal{X}$. -/
lemma measurable_franAgedSnapshot {𝒳 : Type*} [MeasurableSpace 𝒳] {s T : ℕ}
    (t : Fin T) (A : Fin s → ℕ) (hA : ∀ i, A i ≤ t.1) :
    Measurable (franAgedSnapshot (𝒳 := 𝒳) t A hA) :=
  measurable_pi_iff.mpr fun i ↦ (measurable_pi_apply i).comp (measurable_pi_apply _)

/-- In the fresh-data regime ($A = 0$), `franAgedSnapshot` returns the current slice $X_t$. -/
lemma franAgedSnapshot_zero {𝒳 : Type*} {s T : ℕ} (t : Fin T)
    (h0 : ∀ _ : Fin s, 0 ≤ t.1) (X : Fin T → Fin s → 𝒳) :
    franAgedSnapshot t (fun _ ↦ 0) h0 X = X t := by
  ext i
  simp

/-- FRAN mechanism (Algorithm 1): apply the Laplace mechanism with query $f$, sensitivity $\Delta$,
and noise budget $\varepsilon_C$ to the aged snapshot `franAgedSnapshot t A hA X`. -/
noncomputable def franMechanism {𝒳 : Type*} {s T d : ℕ}
    (f : (Fin s → 𝒳) → (Fin d → ℝ)) (Δ ε_C : ℝ) (t : Fin T)
    (A : Fin s → ℕ) (hA : ∀ i, A i ≤ t.1) (X : Fin T → Fin s → 𝒳) : Measure (Fin d → ℝ) :=
  laplaceMechanism f Δ ε_C (franAgedSnapshot t A hA X)

/-- Unfolding formula for `franMechanism`. -/
lemma franMechanism_def {𝒳 : Type*} {s T d : ℕ}
    (f : (Fin s → 𝒳) → (Fin d → ℝ)) (Δ ε_C : ℝ) (t : Fin T)
    (A : Fin s → ℕ) (hA : ∀ i, A i ≤ t.1) :
    franMechanism f Δ ε_C t A hA =
      fun X ↦ laplaceMechanism f Δ ε_C (franAgedSnapshot t A hA X) := by rfl

/-- Evaluation formula for `franMechanism`. -/
@[simp, grind =]
lemma franMechanism_apply {𝒳 : Type*} {s T d : ℕ}
    (f : (Fin s → 𝒳) → (Fin d → ℝ)) (Δ ε_C : ℝ) (t : Fin T)
    (A : Fin s → ℕ) (hA : ∀ i, A i ≤ t.1) (X : Fin T → Fin s → 𝒳) :
    franMechanism f Δ ε_C t A hA X =
      laplacePiMeasure (f (franAgedSnapshot t A hA X)) (Δ / ε_C) := by
  rw [franMechanism_def]
  dsimp only
  rw [laplaceMechanism_apply]

/-- Every output measure of `franMechanism` is finite. -/
scoped instance isFiniteMeasure_franMechanism {𝒳 : Type*} {s T d : ℕ}
    (f : (Fin s → 𝒳) → (Fin d → ℝ)) (Δ ε_C : ℝ) (t : Fin T)
    (A : Fin s → ℕ) (hA : ∀ i, A i ≤ t.1) (X : Fin T → Fin s → 𝒳) :
    IsFiniteMeasure (franMechanism f Δ ε_C t A hA X) := by
  rw [franMechanism_apply]
  infer_instance

/-- For $\Delta > 0$ and $\varepsilon_C > 0$, `franMechanism` outputs probability measures. -/
theorem isProbabilityMeasure_franMechanism {𝒳 : Type*} {s T d : ℕ}
    (f : (Fin s → 𝒳) → (Fin d → ℝ)) {Δ ε_C : ℝ} (hΔ : 0 < Δ) (hε : 0 < ε_C)
    (t : Fin T) (A : Fin s → ℕ) (hA : ∀ i, A i ≤ t.1) (X : Fin T → Fin s → 𝒳) :
    IsProbabilityMeasure (franMechanism f Δ ε_C t A hA X) := by
  rw [franMechanism_def]
  exact isProbabilityMeasure_laplaceMechanism f hΔ hε (franAgedSnapshot t A hA X)

/-- Conditional output distribution of FRAN equals the Laplace mechanism mixed over the induced
conditional distribution on aged snapshots. -/
theorem franMechanism_condOutput_eq_bind {𝒳 : Type*} [Countable 𝒳] [MeasurableSpace 𝒳]
    [MeasurableSingletonClass 𝒳] {s T d : ℕ} (π : PMF (Fin T → Fin s → 𝒳))
    (f : (Fin s → 𝒳) → (Fin d → ℝ)) (Δ ε_C : ℝ) (t : Fin T) (A : Fin s → ℕ)
    (hA : ∀ i, A i ≤ t.1) (x_t : Fin s → 𝒳) (hx : sliceMarginal π t x_t ≠ 0) :
    condMechanismOutput π (franMechanism f Δ ε_C t A hA) t x_t hx =
      ((condDatabasePMF π t x_t hx).map (franAgedSnapshot t A hA)).toMeasure.bind
        (laplaceMechanism f Δ ε_C) := by
  rw [franMechanism_def]
  exact condMechanismOutput_map_bind π t x_t hx (franAgedSnapshot t A hA)
    (measurable_franAgedSnapshot t A hA) (laplaceMechanism f Δ ε_C)
    (measurable_of_countable _)

/-- In the fresh-data regime ($A = 0$), conditioning on $X_t = x_t$ yields `laplaceMechanism f Δ
ε_C x_t` for every prior $\pi$. -/
theorem franMechanism_fresh_condOutput_eq {𝒳 : Type*} [Countable 𝒳] [MeasurableSpace 𝒳]
    [MeasurableSingletonClass 𝒳] {s T d : ℕ} (π : PMF (Fin T → Fin s → 𝒳))
    (f : (Fin s → 𝒳) → (Fin d → ℝ)) (Δ ε_C : ℝ) (t : Fin T)
    (h0 : ∀ _ : Fin s, 0 ≤ t.1) (x_t : Fin s → 𝒳) (hx : sliceMarginal π t x_t ≠ 0) :
    condMechanismOutput π (franMechanism f Δ ε_C t (fun _ ↦ 0) h0) t x_t hx =
      laplaceMechanism f Δ ε_C x_t := by
  have hfun : franAgedSnapshot (𝒳 := 𝒳) t (fun _ ↦ 0) h0 = fun X ↦ X t :=
    funext (franAgedSnapshot_zero t h0)
  rw [franMechanism_condOutput_eq_bind, hfun, condDatabasePMF_map_eval_self,
    PMF.toMeasure_pure, Measure.dirac_bind (measurable_of_countable _)]

/-- **Fresh-data regime at slot $t$**: with zero AoI ($A = 0$), FRAN satisfies
$(\varepsilon_C, \Lambda)$-`IsCSDPAt t` for **every** correlation family $\Lambda$. -/
theorem franMechanism_fresh_isCSDPAt {𝒳 : Type*} [Countable 𝒳] [MeasurableSpace 𝒳]
    [MeasurableSingletonClass 𝒳] {s T d : ℕ} (f : (Fin s → 𝒳) → (Fin d → ℝ))
    {Δ ε_C : ℝ} (hΔ : 0 < Δ) (hε : 0 < ε_C) (hf : HasL1Sensitivity HammingDistOne f Δ)
    (t : Fin T) (h0 : ∀ _ : Fin s, 0 ≤ t.1) (Λ : Set (PMF (Fin T → Fin s → 𝒳))) :
    IsCSDPAt t (franMechanism f Δ ε_C t (fun _ ↦ 0) h0) ε_C Λ := by
  intro π _ x_t x'_t hHam hx hx'
  rw [franMechanism_fresh_condOutput_eq, franMechanism_fresh_condOutput_eq]
  exact (isPureDPAdj_iff _ _ _).mp (isPureDPAdj_laplaceMechanism f hΔ hε hf) hHam

/-- On a single-slot horizon (`[Subsingleton (Fin T)]`), fresh-data FRAN satisfies global
$(\varepsilon_C, \Lambda)$-CSDP for every $\Lambda$. -/
theorem franMechanism_fresh_isCSDP_of_subsingleton {𝒳 : Type*} [Countable 𝒳]
    [MeasurableSpace 𝒳] [MeasurableSingletonClass 𝒳] {s T d : ℕ} [Subsingleton (Fin T)]
    (f : (Fin s → 𝒳) → (Fin d → ℝ)) {Δ ε_C : ℝ} (hΔ : 0 < Δ) (hε : 0 < ε_C)
    (hf : HasL1Sensitivity HammingDistOne f Δ) (t : Fin T)
    (h0 : ∀ _ : Fin s, 0 ≤ t.1) (Λ : Set (PMF (Fin T → Fin s → 𝒳))) :
    IsCSDP (franMechanism f Δ ε_C t (fun _ ↦ 0) h0) ε_C Λ := by
  rw [isCSDP_iff_forall_isCSDPAt]
  intro t'
  obtain rfl : t' = t := Subsingleton.elim t' t
  exact franMechanism_fresh_isCSDPAt f hΔ hε hf t' h0 Λ

/-- Sharpness witness for fixed-$t$ FRAN when $T = 2$: if $M$ is fixed at time $0$ with zero
AoI, strong spatial-temporal coupling between $X_0$ and $X_1$ can cause `IsCSDP` to fail at
slot $t' = 1$, showing why the general guarantee for fixed-$t$ FRAN is `IsCSDPAt t`. -/
lemma not_franMechanism_fresh_isCSDP_of_coupled :
    ∃ (f : (Fin 2 → Bool) → (Fin 1 → ℝ)) (π : PMF (Fin 2 → Fin 2 → Bool)),
      HasL1Sensitivity HammingDistOne f 1 ∧
      ¬ IsCSDP (franMechanism f 1 1 (0 : Fin 2) (fun _ ↦ 0) (fun _ ↦ Nat.zero_le _)) 1 {π} := by
  let f : (Fin 2 → Bool) → (Fin 1 → ℝ) :=
    fun x _ ↦ (if x 0 then (1 : ℝ) else 0) + (if x 1 then (1 : ℝ) else 0)
  have hf : HasL1Sensitivity HammingDistOne f 1 := by
    rw [hasL1Sensitivity_iff]
    refine ⟨zero_le_one, fun x x' hx ↦ ?_⟩
    rw [hammingDistOne_iff] at hx
    rcases hx with ⟨i₀, _, hi⟩
    fin_cases i₀
    · have h1 := hi 1 (by decide); cases h0 : x 0 <;> cases h0' : x' 0 <;> simp [f, h1, h0, h0']
    · have h0 := hi 0 (by decide); cases h1 : x 1 <;> cases h1' : x' 1 <;> simp [f, h0, h1, h1']
  let X₀ : Fin 2 → Fin 2 → Bool := fun _ _ ↦ false
  let X₁ : Fin 2 → Fin 2 → Bool :=
    fun u i ↦ if u = 0 then true else if i = 0 then true else false
  have hne : X₀ ≠ X₁ := fun h ↦ Bool.false_ne_true (congrFun (congrFun h 0) 0)
  let p : (Fin 2 → Fin 2 → Bool) → ℝ≥0∞ :=
    fun X ↦ if X = X₀ then 2⁻¹ else if X = X₁ then 2⁻¹ else 0
  have hp_sum : ∑ X : Fin 2 → Fin 2 → Bool, p X = 1 := by
    have hsplit : ∀ X : Fin 2 → Fin 2 → Bool,
        p X = (if X = X₀ then (2⁻¹ : ℝ≥0∞) else 0) + (if X = X₁ then 2⁻¹ else 0) := fun X ↦ by
      by_cases h0 : X = X₀
      · subst h0; simp [p, hne]
      · by_cases h1 : X = X₁
        · subst h1; simp [p, hne.symm]
        · simp [p, h0, h1]
    simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq']
    simp [ENNReal.inv_two_add_inv_two]
  let π : PMF (Fin 2 → Fin 2 → Bool) := PMF.ofFintype p hp_sum
  refine ⟨f, π, hf, fun hCSDP ↦ ?_⟩
  have hm0 : sliceMarginal π 1 (X₀ 1) ≠ 0 :=
    sliceMarginal_ne_zero_of_ne_zero π 1 (by simp [π, p])
  have hm1 : sliceMarginal π 1 (X₁ 1) ≠ 0 :=
    sliceMarginal_ne_zero_of_ne_zero π 1 (by simp [π, p, hne.symm])
  have hHam : HammingDistOne (X₀ 1) (X₁ 1) :=
    (hammingDistOne_iff _ _).mpr ⟨0, by simp [X₀, X₁], fun i hi ↦ by
      fin_cases i
      · exact absurd rfl hi
      · simp [X₀, X₁]⟩
  have hInd := hCSDP π rfl 1 (X₀ 1) (X₁ 1) hHam hm0 hm1
  have hX₁_1_ne : X₁ 1 ≠ X₀ 1 := fun h ↦ Bool.false_ne_true (congrFun h 0).symm
  have hcond0 : condDatabasePMF π 1 (X₀ 1) hm0 = PMF.pure X₀ := by
    ext X
    rw [PMF.pure_apply]
    by_cases h0 : X = X₀
    · subst h0
      have hm_eq : sliceMarginal π 1 (X₀ 1) = 2⁻¹ := by
        rw [sliceMarginal_apply_sum]
        refine (Finset.sum_eq_single X₀ (fun Y _ hY ↦ ?_) (by simp)).trans ?_
        · by_cases h1 : Y = X₁
          · subst h1; exact Set.indicator_of_notMem hX₁_1_ne _
          · by_cases hYt : Y 1 = X₀ 1
            · rw [Set.indicator_of_mem hYt]; simp [π, p, hY, h1]
            · exact Set.indicator_of_notMem hYt _
        · rw [Set.indicator_of_mem rfl]; simp [π, p]
      rw [condDatabasePMF_apply_of_eq _ _ _ _ rfl, hm_eq]
      simp [π, p, ENNReal.div_self]
    · by_cases hX : X 1 = X₀ 1
      · rw [condDatabasePMF_apply_of_eq _ _ _ _ hX]
        by_cases h1 : X = X₁
        · subst h1; exact absurd hX hX₁_1_ne
        · simp [π, p, h0, h1]
      · simp [condDatabasePMF_apply_of_ne _ _ _ _ hX, h0]
  have hcond1 : condDatabasePMF π 1 (X₁ 1) hm1 = PMF.pure X₁ := by
    ext X
    rw [PMF.pure_apply]
    by_cases h1 : X = X₁
    · subst h1
      have hm_eq : sliceMarginal π 1 (X₁ 1) = 2⁻¹ := by
        rw [sliceMarginal_apply_sum]
        refine (Finset.sum_eq_single X₁ (fun Y _ hY ↦ ?_) (by simp)).trans ?_
        · by_cases h0 : Y = X₀
          · subst h0; exact Set.indicator_of_notMem hX₁_1_ne.symm _
          · by_cases hYt : Y 1 = X₁ 1
            · rw [Set.indicator_of_mem hYt]; simp [π, p, h0, hY]
            · exact Set.indicator_of_notMem hYt _
        · rw [Set.indicator_of_mem rfl]; simp [π, p, hne.symm]
      rw [condDatabasePMF_apply_of_eq _ _ _ _ rfl, hm_eq]
      simp [π, p, hne.symm, ENNReal.div_self]
    · by_cases hX : X 1 = X₁ 1
      · rw [condDatabasePMF_apply_of_eq _ _ _ _ hX]
        by_cases h0 : X = X₀
        · subst h0; exact absurd hX hX₁_1_ne.symm
        · simp [π, p, h0, h1]
      · simp [condDatabasePMF_apply_of_ne _ _ _ _ hX, h1]
  have hM0 : condMechanismOutput π
        (franMechanism f 1 1 (0 : Fin 2) (fun _ ↦ 0) (fun _ ↦ Nat.zero_le _)) 1 (X₀ 1) hm0 =
      laplacePiMeasure (fun _ : Fin 1 ↦ (0 : ℝ)) 1 := by
    rw [condMechanismOutput_apply, hcond0, PMF.toMeasure_pure,
      Measure.dirac_bind (measurable_of_countable _), franMechanism_apply]
    simp [f, X₀]
  have hM1 : condMechanismOutput π
        (franMechanism f 1 1 (0 : Fin 2) (fun _ ↦ 0) (fun _ ↦ Nat.zero_le _)) 1 (X₁ 1) hm1 =
      laplacePiMeasure (fun _ : Fin 1 ↦ (2 : ℝ)) 1 := by
    rw [condMechanismOutput_apply, hcond1, PMF.toMeasure_pure,
      Measure.dirac_bind (measurable_of_countable _), franMechanism_apply]
    have hfX : f (franAgedSnapshot 0 (fun _ ↦ 0) (fun _ ↦ Nat.zero_le _) X₁) =
        fun _ : Fin 1 ↦ (2 : ℝ) := by ext; simp [f, X₁]; norm_num
    rw [hfX, div_one]
  rw [hM0, hM1] at hInd
  let E : Set (Fin 1 → ℝ) := Set.univ.pi fun _ ↦ Set.Ioi 2
  have hEm : MeasurableSet E :=
    MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioi (a := (2 : ℝ))
  have hRatio := (hInd.approxIndistinguishableReal hEm).2
  have hE0 : (laplacePiMeasure (fun _ : Fin 1 ↦ (0 : ℝ)) 1).real E = Real.exp (-2) / 2 := by
    rw [measureReal_def, laplacePiMeasure_pi, Fin.prod_univ_one]
    have hmr := TauCeti.Probability.measureReal_Ioi_laplaceMeasure (μ := (0 : ℝ)) (b := 1)
      zero_lt_one (by norm_num : (0 : ℝ) ≤ 2)
    rw [measureReal_def] at hmr
    simpa [E] using hmr
  have hE1 : (laplacePiMeasure (fun _ : Fin 1 ↦ (2 : ℝ)) 1).real E = 1 / 2 := by
    rw [measureReal_def, laplacePiMeasure_pi, Fin.prod_univ_one]
    have hmr := TauCeti.Probability.measureReal_Ioi_laplaceMeasure (μ := (2 : ℝ)) (b := 1)
      zero_lt_one (le_rfl : (2 : ℝ) ≤ 2)
    rw [measureReal_def] at hmr
    simpa [E] using hmr
  rw [hE0, hE1, add_zero] at hRatio
  have hexp : Real.exp 1 * Real.exp (-2) = Real.exp (-1) := by rw [← Real.exp_add]; ring_nf
  have hlt1 : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  linarith [show Real.exp 1 * (Real.exp (-2) / 2) = Real.exp (-1) / 2 by rw [← hexp]; ring]

end FRAN

end Papers.arxiv_2511_18025
