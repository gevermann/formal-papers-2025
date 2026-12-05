/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Conrad J. Burden, Robert C. Griffiths, "The
   Feller diffusion conditioned on a single ancestral founder", arXiv:2504.19428,
   https://arxiv.org/abs/2504.19428, DOI: https://doi.org/10.1016/j.tpb.2025.09.001. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.PointProcess.ArrivalTimeChange
public import TauCeti.MeasureTheory.Measure.WithDensity
public import TauCeti.Probability.Distributions.Gamma.PDF

import TauCeti.MeasureTheory.Measure.PiWithDensity
import TauCeti.Probability.Distributions.Exponential.PDF
import TauCeti.Probability.PointProcess.Poisson.OccurrenceTime

/-!
# Ordered Simplices, Unit-Rate Poisson Arrival Densities, and Smooth Inverse Pushforwards

Open increasing and decreasing simplices in `Fin r → ℝ`, the joint Lebesgue arrival-time density
of a unit-rate homogeneous Poisson random measure on `ℝ≥0`, and coordinatewise smooth inverse
change-of-variables pushforward lemmas used across `Papers.«arxiv-2504.19428»` (`arXiv:2504.19428`).
All results are proved under standard Lean axioms.

## Main declarations
- Open simplices (in `Papers.«arxiv-2504.19428»`): `orderedPosSimplex`, `orderedInterval`,
  `orderedAntiInterval`, `orderedAntiPos`, `orderedAntiReal`, together with `_def`, `mem_*_iff`,
  `isOpen_*`, and `measurableSet_*` lemmas.
- Unit-rate joint arrival density: `hasLaw_unitPoisson_occurrenceTimes`,
  `unitPoisson_weight_measurable`, `unitPoisson_weight_zero_of_notMem`.
- Smooth inverse pushforward helpers: `gammaMeasure_nat_one_eq_withDensity`,
  `map_restrict_withDensity_of_inverse`, `map_withDensity_of_inverse_1d`,
  `map_withDensity_of_inverse_pi`, `continuousOn_inv_compact`.

## Source correspondence
- `paper_SingleFounder_v56_arxiv.tex` (`arXiv:2504.19428`):
  - Ordered coalescent domains `0 < s_k < ⋯ < s_2 < t` (`\label{jointTkGivenx}`,
    lines 391–394), `0 < s_k < ⋯ < s_2 < ∞` (`\label{joint_fTkInfT1}`, lines 639–642), and
    `-∞ < s̃_k < ⋯ < s̃_2 < ∞` (`\label{theorem:LargeXDistribs}`, lines 1178–1189):
    `orderedInterval`, `orderedAntiInterval`, `orderedAntiPos`, `orderedAntiReal`.
  - Proof of Theorem 1 (`\label{theorem:jointCoalescentDistrib}`, lines 398–425): unit-rate
    Poisson arrival-time density `hasLaw_unitPoisson_occurrenceTimes` and smooth inverse
    change-of-variables pushforward lemmas.

## Formalization notes
None.
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Real Set TauCeti TauCeti.Probability
open scoped ENNReal Nat NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2504_19428

/-! ### Ordered Simplices -/

/-- The open positive ordered simplex `{u : Fin r → ℝ | (∀ i, 0 < u i) ∧ StrictMono u}`. -/
def orderedPosSimplex (r : ℕ) : Set (Fin r → ℝ) := {u | (∀ i, 0 < u i) ∧ StrictMono u}

/-- Defining equation for `orderedPosSimplex`. -/
theorem orderedPosSimplex_def (r : ℕ) :
    orderedPosSimplex r = {u | (∀ i, 0 < u i) ∧ StrictMono u} := (rfl)

/-- Membership characterization for `orderedPosSimplex`. -/
@[simp, grind =] theorem mem_orderedPosSimplex_iff {r : ℕ} {u : Fin r → ℝ} :
    u ∈ orderedPosSimplex r ↔ (∀ i, 0 < u i) ∧ StrictMono u := (Iff.rfl)

/-- The open strictly increasing simplex in `(0, t)^r`. -/
def orderedInterval (t : ℝ) (r : ℕ) : Set (Fin r → ℝ) :=
  {τ | (∀ i, 0 < τ i ∧ τ i < t) ∧ StrictMono τ}

/-- Defining equation for `orderedInterval`. -/
theorem orderedInterval_def (t : ℝ) (r : ℕ) :
    orderedInterval t r = {τ | (∀ i, 0 < τ i ∧ τ i < t) ∧ StrictMono τ} := (rfl)

/-- Membership characterization for `orderedInterval`. -/
@[simp, grind =] theorem mem_orderedInterval_iff {t : ℝ} {r : ℕ} {τ : Fin r → ℝ} :
    τ ∈ orderedInterval t r ↔ (∀ i, 0 < τ i ∧ τ i < t) ∧ StrictMono τ := (Iff.rfl)

/-- The open strictly decreasing simplex in `(0, t)^r`. -/
def orderedAntiInterval (t : ℝ) (r : ℕ) : Set (Fin r → ℝ) :=
  {s | (∀ i, 0 < s i ∧ s i < t) ∧ StrictAnti s}

/-- Defining equation for `orderedAntiInterval`. -/
theorem orderedAntiInterval_def (t : ℝ) (r : ℕ) :
    orderedAntiInterval t r = {s | (∀ i, 0 < s i ∧ s i < t) ∧ StrictAnti s} := (rfl)

/-- Membership characterization for `orderedAntiInterval`. -/
@[simp, grind =] theorem mem_orderedAntiInterval_iff {t : ℝ} {r : ℕ} {s : Fin r → ℝ} :
    s ∈ orderedAntiInterval t r ↔ (∀ i, 0 < s i ∧ s i < t) ∧ StrictAnti s := (Iff.rfl)

/-- The open strictly decreasing simplex in `(0, ∞)^r`. -/
def orderedAntiPos (r : ℕ) : Set (Fin r → ℝ) := {s | (∀ i, 0 < s i) ∧ StrictAnti s}

/-- Defining equation for `orderedAntiPos`. -/
theorem orderedAntiPos_def (r : ℕ) :
    orderedAntiPos r = {s | (∀ i, 0 < s i) ∧ StrictAnti s} := (rfl)

/-- Membership characterization for `orderedAntiPos`. -/
@[simp, grind =] theorem mem_orderedAntiPos_iff {r : ℕ} {s : Fin r → ℝ} :
    s ∈ orderedAntiPos r ↔ (∀ i, 0 < s i) ∧ StrictAnti s := (Iff.rfl)

/-- The open strictly decreasing cone `{s : Fin r → ℝ | StrictAnti s}` in `ℝ^r`. -/
def orderedAntiReal (r : ℕ) : Set (Fin r → ℝ) := {s | StrictAnti s}

/-- Defining equation for `orderedAntiReal`. -/
theorem orderedAntiReal_def (r : ℕ) : orderedAntiReal r = {s | StrictAnti s} := (rfl)

/-- Membership characterization for `orderedAntiReal`. -/
@[simp, grind =] theorem mem_orderedAntiReal_iff {r : ℕ} {s : Fin r → ℝ} :
    s ∈ orderedAntiReal r ↔ StrictAnti s := (Iff.rfl)

private lemma isOpen_strictMono (r : ℕ) : IsOpen {u : Fin r → ℝ | StrictMono u} := by
  rw [show {u : Fin r → ℝ | StrictMono u} =
      ⋂ p : {p : Fin r × Fin r // p.1 < p.2}, {u : Fin r → ℝ | u p.1.1 < u p.1.2} by
    ext u; simp [StrictMono]]
  exact isOpen_iInter_of_finite fun p ↦ isOpen_lt (continuous_apply p.1.1) (continuous_apply p.1.2)

private lemma isOpen_strictAnti (r : ℕ) : IsOpen {u : Fin r → ℝ | StrictAnti u} := by
  rw [show {u : Fin r → ℝ | StrictAnti u} =
      ⋂ p : {p : Fin r × Fin r // p.1 < p.2}, {u : Fin r → ℝ | u p.1.2 < u p.1.1} by
    ext u; simp [StrictAnti]]
  exact isOpen_iInter_of_finite fun p ↦ isOpen_lt (continuous_apply p.1.2) (continuous_apply p.1.1)

private lemma isOpen_forall_pos (r : ℕ) : IsOpen {u : Fin r → ℝ | ∀ i, 0 < u i} := by
  rw [show {u : Fin r → ℝ | ∀ i, 0 < u i} = ⋂ i : Fin r, {u | 0 < u i} by ext u; simp]
  exact isOpen_iInter_of_finite fun i ↦ isOpen_lt continuous_const (continuous_apply i)

private lemma isOpen_forall_Ioo (t : ℝ) (r : ℕ) :
    IsOpen {u : Fin r → ℝ | ∀ i, 0 < u i ∧ u i < t} := by
  rw [show {u : Fin r → ℝ | ∀ i, 0 < u i ∧ u i < t} =
      ⋂ i : Fin r, {u | 0 < u i} ∩ {u | u i < t} by ext u; simp]
  exact isOpen_iInter_of_finite fun i ↦ (isOpen_lt continuous_const (continuous_apply i)).inter
    (isOpen_lt (continuous_apply i) continuous_const)

/-- `orderedPosSimplex r` is open in `Fin r → ℝ`. -/
theorem isOpen_orderedPosSimplex (r : ℕ) : IsOpen (orderedPosSimplex r) :=
  (isOpen_forall_pos r).inter (isOpen_strictMono r)

/-- `orderedPosSimplex r` is Borel measurable. -/
theorem measurableSet_orderedPosSimplex (r : ℕ) : MeasurableSet (orderedPosSimplex r) :=
  (isOpen_orderedPosSimplex r).measurableSet

/-- `orderedInterval t r` is open in `Fin r → ℝ`. -/
theorem isOpen_orderedInterval (t : ℝ) (r : ℕ) : IsOpen (orderedInterval t r) :=
  (isOpen_forall_Ioo t r).inter (isOpen_strictMono r)

/-- `orderedInterval t r` is Borel measurable. -/
theorem measurableSet_orderedInterval (t : ℝ) (r : ℕ) : MeasurableSet (orderedInterval t r) :=
  (isOpen_orderedInterval t r).measurableSet

/-- `orderedAntiInterval t r` is open in `Fin r → ℝ`. -/
theorem isOpen_orderedAntiInterval (t : ℝ) (r : ℕ) : IsOpen (orderedAntiInterval t r) :=
  (isOpen_forall_Ioo t r).inter (isOpen_strictAnti r)

/-- `orderedAntiInterval t r` is Borel measurable. -/
theorem measurableSet_orderedAntiInterval (t : ℝ) (r : ℕ) :
    MeasurableSet (orderedAntiInterval t r) := (isOpen_orderedAntiInterval t r).measurableSet

/-- `orderedAntiPos r` is open in `Fin r → ℝ`. -/
theorem isOpen_orderedAntiPos (r : ℕ) : IsOpen (orderedAntiPos r) :=
  (isOpen_forall_pos r).inter (isOpen_strictAnti r)

/-- `orderedAntiPos r` is Borel measurable. -/
theorem measurableSet_orderedAntiPos (r : ℕ) : MeasurableSet (orderedAntiPos r) :=
  (isOpen_orderedAntiPos r).measurableSet

/-- `orderedAntiReal r` is open in `Fin r → ℝ`. -/
theorem isOpen_orderedAntiReal (r : ℕ) : IsOpen (orderedAntiReal r) := isOpen_strictAnti r

/-- `orderedAntiReal r` is Borel measurable. -/
theorem measurableSet_orderedAntiReal (r : ℕ) : MeasurableSet (orderedAntiReal r) :=
  (isOpen_orderedAntiReal r).measurableSet

/-! ### Unit-Rate Homogeneous Poisson Joint Arrival-Time Density -/

private def partialSumMatrix (r : ℕ) : Matrix (Fin r) (Fin r) ℝ :=
  fun i j ↦ if j ≤ i then 1 else 0

private lemma det_partialSumMatrix (r : ℕ) : (partialSumMatrix r).det = 1 := by
  have hlt : (partialSumMatrix r).IsLowerTriangular := fun i j hij ↦ by
    have hlt' : i < j := hij; simp [partialSumMatrix, not_le.mpr hlt']
  rw [Matrix.det_of_isLowerTriangular _ hlt]; simp [partialSumMatrix]

private def partialSumLinearMap (r : ℕ) : (Fin r → ℝ) →ₗ[ℝ] (Fin r → ℝ) :=
  Matrix.toLin' (partialSumMatrix r)

private lemma partialSumLinearMap_apply (r : ℕ) (x : Fin r → ℝ) (i : Fin r) :
    partialSumLinearMap r x i = ∑ j ∈ Finset.Iic i, x j := by
  simp only [partialSumLinearMap, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, partialSumMatrix,
    ite_mul, one_mul, zero_mul, Finset.sum_ite, Finset.sum_const_zero, add_zero]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl; ext j; simp

private def partialSumCLE (r : ℕ) : (Fin r → ℝ) ≃L[ℝ] (Fin r → ℝ) :=
  ((partialSumLinearMap r).equivOfDetNeZero (by
    rw [partialSumLinearMap, LinearMap.det_toLin', det_partialSumMatrix]; exact one_ne_zero)
    ).toContinuousLinearEquiv

private lemma partialSumCLE_apply (r : ℕ) (x : Fin r → ℝ) (i : Fin r) :
    partialSumCLE r x i = ∑ j ∈ Finset.Iic i, x j := partialSumLinearMap_apply r x i

private lemma partialSumCLE_det (r : ℕ) :
    LinearMap.det (partialSumCLE r : (Fin r → ℝ) →ₗ[ℝ] (Fin r → ℝ)) = 1 := by
  have hlin : (partialSumCLE r : (Fin r → ℝ) →ₗ[ℝ] (Fin r → ℝ)) = partialSumLinearMap r :=
    LinearMap.ext fun x ↦ funext fun i ↦ by
      change (partialSumCLE r x) i = partialSumLinearMap r x i
      rw [partialSumCLE_apply, partialSumLinearMap_apply]
  rw [hlin, partialSumLinearMap, LinearMap.det_toLin', det_partialSumMatrix]

private lemma partialSumCLE_symm_mem_pos_iff {r : ℕ} {u : Fin r → ℝ} :
    (∀ i, 0 < (partialSumCLE r).symm u i) ↔ u ∈ orderedPosSimplex r := by
  set x := (partialSumCLE r).symm u with hx
  have hu : ∀ i, u i = ∑ j ∈ Finset.Iic i, x j := fun i ↦ by
    have := congrFun ((partialSumCLE r).apply_symm_apply u) i
    simpa only [hx, partialSumCLE_apply] using this.symm
  refine ⟨fun hpos ↦ ⟨fun i ↦ ?_, fun a b hab ↦ ?_⟩, fun ⟨hpos, hmono⟩ i ↦ ?_⟩
  · rw [hu i]; exact Finset.sum_pos (fun j _ ↦ hpos j) ⟨i, Finset.mem_Iic.mpr le_rfl⟩
  · rw [hu a, hu b]
    exact Finset.sum_lt_sum_of_subset (Finset.Iic_subset_Iic.mpr hab.le)
      (Finset.mem_Iic.mpr le_rfl) (by simp [not_le.mpr hab]) (hpos b) (fun j _ _ ↦ (hpos j).le)
  · by_cases hi : i.1 = 0
    · have hsum : u i = x i := by
        rw [hu i, Finset.sum_eq_single i]
        · intro j hj hji
          have hji_le : j.1 ≤ i.1 := Fin.le_iff_val_le_val.mp (Finset.mem_Iic.mp hj)
          exact False.elim (hji (Fin.ext (by omega)))
        · simp
      linarith [hpos i]
    · let prev : Fin r := ⟨i.1 - 1, by omega⟩
      have hprev_lt : prev < i := by change i.1 - 1 < i.1; omega
      have hIic : Finset.Iic i = insert i (Finset.Iic prev) := by
        ext j
        simp only [Finset.mem_Iic, Finset.mem_insert, Fin.le_iff_val_le_val, Fin.ext_iff, prev]
        omega
      have hdiff : u i - u prev = x i := by
        rw [hu i, hu prev, hIic, Finset.sum_insert (by simp [not_le.mpr hprev_lt])]; ring
      linarith [hmono hprev_lt]

private lemma partialSumCLE_symm_sum {r : ℕ} (hr : 1 ≤ r) (u : Fin r → ℝ) :
    ∑ i : Fin r, (partialSumCLE r).symm u i = u ⟨r - 1, by omega⟩ := by
  have htop : Finset.Iic (⟨r - 1, by omega⟩ : Fin r) = Finset.univ := by
    ext i; simp only [Finset.mem_Iic, Finset.mem_univ, iff_true, Fin.le_iff_val_le_val]; omega
  simpa only [partialSumCLE_apply, htop] using
    congrFun ((partialSumCLE r).apply_symm_apply u) ⟨r - 1, by omega⟩

private lemma map_expMeasure_one_partialSumCLE {r : ℕ} (hr : 1 ≤ r) :
    (Measure.pi fun _ : Fin r ↦ expMeasure 1).map (partialSumCLE r) =
      volume.withDensity (fun u : Fin r → ℝ ↦
        ENNReal.ofReal ((orderedPosSimplex r).indicator
          (fun v ↦ Real.exp (-v ⟨r - 1, by omega⟩)) u)) := by
  have hexp : expMeasure 1 = (volume : Measure ℝ).withDensity
      (fun x : ℝ ↦ ENNReal.ofReal (if 0 < x then Real.exp (-x) else 0)) := by
    rw [expMeasure, gammaMeasure]; refine withDensity_congr_ae ?_
    filter_upwards [show ({(0 : ℝ)} : Set ℝ)ᶜ ∈ ae (volume : Measure ℝ) by
      rw [mem_ae_iff, compl_compl]; exact Real.volume_singleton] with x hx
    have hx' : x ≠ 0 := hx; rw [gammaPDF, gammaPDFReal]
    simp only [Real.rpow_one, Real.Gamma_one, div_one, sub_self, Real.rpow_zero, mul_one, one_mul]
    by_cases hpos : 0 < x
    · simp [hpos, hpos.le]
    · simp [hpos, show ¬ 0 ≤ x from fun h ↦ hpos (lt_of_le_of_ne h hx'.symm)]
  have hmeas : Measurable (fun x : ℝ ↦ ENNReal.ofReal (if 0 < x then Real.exp (-x) else 0)) :=
    (Measurable.ite measurableSet_Ioi (by fun_prop) measurable_const).ennreal_ofReal
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  have : ∀ _ : Fin r, SigmaFinite ((volume : Measure ℝ).withDensity
      (fun x : ℝ ↦ ENNReal.ofReal (if 0 < x then Real.exp (-x) else 0))) := fun _ ↦ by
    rw [← hexp]; infer_instance
  have hpi : (Measure.pi fun _ : Fin r ↦ expMeasure 1) =
      (volume : Measure (Fin r → ℝ)).withDensity (fun x ↦
        ∏ i : Fin r, ENNReal.ofReal (if 0 < x i then Real.exp (-x i) else 0)) := by
    rw [show (fun _ : Fin r ↦ expMeasure 1) = fun _ : Fin r ↦ (volume : Measure ℝ).withDensity
        (fun x : ℝ ↦ ENNReal.ofReal (if 0 < x then Real.exp (-x) else 0)) from funext fun _ ↦ hexp]
    exact TauCeti.pi_withDensity (fun _ : Fin r ↦ (volume : Measure ℝ)) (fun _ ↦ hmeas)
  rw [hpi]
  have haff := Measure.map_affine_withDensity (volume : Measure (Fin r → ℝ)) (partialSumCLE r) 0
    (fun x ↦ ∏ i : Fin r, ENNReal.ofReal (if 0 < x i then Real.exp (-x i) else 0))
  simp only [zero_add, sub_zero, partialSumCLE_det, inv_one, abs_one, ENNReal.ofReal_one,
    one_mul] at haff
  rw [haff]; congr 1; funext u
  by_cases hu : u ∈ orderedPosSimplex r
  · have hpos : ∀ i, 0 < (partialSumCLE r).symm u i := partialSumCLE_symm_mem_pos_iff.mpr hu
    rw [indicator_of_mem hu]; simp only [hpos, ↓reduceIte]
    rw [← ENNReal.ofReal_prod_of_nonneg (fun _ _ ↦ (Real.exp_pos _).le), ← Real.exp_sum,
      Finset.sum_neg_distrib, partialSumCLE_symm_sum hr u]
  · have hnot : ¬ ∀ i, 0 < (partialSumCLE r).symm u i :=
      fun h ↦ hu (partialSumCLE_symm_mem_pos_iff.mp h)
    push Not at hnot; obtain ⟨i₀, hi₀⟩ := hnot
    rw [indicator_of_notMem hu, ENNReal.ofReal_zero]
    exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [not_lt.mpr hi₀])

/-- For a unit-rate homogeneous Poisson random measure `N` on `ℝ≥0` and `r ≥ 1`, the first `r`
arrival times `(U₁, ..., Uᵣ)` (indexed from `0` as `occurrenceTime 0, ..., occurrenceTime (r - 1)`)
have Lebesgue joint density `u ↦ exp (-u_{r-1})` on `orderedPosSimplex r` and `0` elsewhere. -/
theorem hasLaw_unitPoisson_occurrenceTimes {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : Ω → Measure ℝ≥0} (hN : IsPoissonRandomMeasure P N nnvolume)
    {r : ℕ} (hr : 1 ≤ r) :
    HasLaw (fun ω (i : Fin r) ↦ ((N ω).occurrenceTime i.1).toReal)
      (volume.withDensity fun u : Fin r → ℝ ↦
        ENNReal.ofReal ((orderedPosSimplex r).indicator
          (fun v ↦ Real.exp (-v ⟨r - 1, by omega⟩)) u)) P := by
  have hN1 : IsPoissonRandomMeasure P N (ENNReal.ofReal 1 • nnvolume) := by
    simpa only [ENNReal.ofReal_one, one_smul] using hN
  have hN1_nn : IsPoissonRandomMeasure P N (((1 : ℝ≥0) : ℝ≥0∞) • nnvolume) := by
    simpa only [ENNReal.coe_one, one_smul] using hN
  have : IsProbabilityMeasure P := hN.isProbabilityMeasure
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  have hindep_gap : iIndepFun (fun (i : Fin r) ω ↦ ((N ω).interarrivalTime i.1 : ℝ)) P :=
    ((hN1.iIndepFun_interarrivalTime zero_lt_one).precomp (g := (Fin.val : Fin r → ℕ))
      Fin.val_injective).comp (fun _ (x : ℝ≥0) ↦ (x : ℝ)) (fun _ ↦ NNReal.continuous_coe.measurable)
  have hlaw_gap : HasLaw (fun ω (i : Fin r) ↦ ((N ω).interarrivalTime i.1 : ℝ))
      (Measure.pi fun _ : Fin r ↦ expMeasure 1) P :=
    hindep_gap.hasLaw_pi fun i ↦ hN1.hasLaw_coe_interarrivalTime zero_lt_one i.1
  have hlaw_sum : HasLaw
      (fun ω ↦ partialSumCLE r (fun i : Fin r ↦ ((N ω).interarrivalTime i.1 : ℝ)))
      (volume.withDensity fun u : Fin r → ℝ ↦
        ENNReal.ofReal ((orderedPosSimplex r).indicator
          (fun v ↦ Real.exp (-v ⟨r - 1, by omega⟩)) u)) P := by
    have hcomp := (hasLaw_map (P := Measure.pi fun _ : Fin r ↦ expMeasure 1)
      (partialSumCLE r).continuous.measurable.aemeasurable).comp hlaw_gap
    rwa [map_expMeasure_one_partialSumCLE hr] at hcomp
  refine hlaw_sum.congr ?_
  filter_upwards [hN1_nn.ae_forall_occurrenceTime_pos_lt_top zero_lt_one] with ω hω
  funext i; rw [partialSumCLE_apply]
  have hsum := Measure.sum_range_interarrivalTime (μ := N ω) (n := i.1) (hω i.1).2.ne
  have hIic : ∑ j ∈ Finset.Iic i, ((N ω).interarrivalTime j.1 : ℝ) =
      ∑ k ∈ Finset.range (i.1 + 1), ((N ω).interarrivalTime k : ℝ) :=
    Finset.sum_bij (fun j _ ↦ j.1)
      (fun j hj ↦ Finset.mem_range.mpr
        (Nat.lt_succ_of_le (Fin.le_iff_val_le_val.mp (Finset.mem_Iic.mp hj))))
      (fun _ _ _ _ h ↦ Fin.ext h)
      (fun k hk ↦ ⟨⟨k, lt_of_le_of_lt (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)) i.2⟩,
        Finset.mem_Iic.mpr (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)), rfl⟩)
      (fun _ _ ↦ rfl)
  rw [hIic, ← NNReal.coe_sum, hsum, ENNReal.coe_toNNReal_eq_toReal]

/-- Measurability of the `ℝ≥0∞`-valued unit-rate Poisson joint arrival density on `Fin r → ℝ`
for `r ≥ 1`. -/
theorem unitPoisson_weight_measurable {r : ℕ} (hr : 1 ≤ r) :
    Measurable (fun u : Fin r → ℝ ↦
      ENNReal.ofReal ((orderedPosSimplex r).indicator
        (fun v ↦ Real.exp (-v ⟨r - 1, by omega⟩)) u)) :=
  ((Real.continuous_exp.comp
    ((continuous_apply (⟨r - 1, by omega⟩ : Fin r)).neg)).measurable.indicator
    (measurableSet_orderedPosSimplex r)).ennreal_ofReal

/-- The unit-rate Poisson joint arrival density on `Fin r → ℝ` (`r ≥ 1`) vanishes whenever at
least one coordinate is nonpositive. -/
theorem unitPoisson_weight_zero_of_notMem {r : ℕ} (hr : 1 ≤ r) {u : Fin r → ℝ}
    (hu : ∃ i, u i ∉ Ioi (0 : ℝ)) :
    ENNReal.ofReal ((orderedPosSimplex r).indicator
      (fun v ↦ Real.exp (-v ⟨r - 1, by omega⟩)) u) = 0 := by
  obtain ⟨i, hi⟩ := hu
  rw [indicator_of_notMem (show u ∉ orderedPosSimplex r from fun h ↦ hi (mem_Ioi.mpr (h.1 i))),
    ENNReal.ofReal_zero]

/-! ### Coordinatewise Smooth Inverse Pushforward Helpers -/

/-- For an integer shape parameter `r ≥ 1`, `gammaMeasure (r : ℝ) 1` has Lebesgue density
`u ↦ u ^ (r - 1) / (r - 1)! * exp (-u)` on `(0, ∞)` and `0` elsewhere. -/
theorem gammaMeasure_nat_one_eq_withDensity {r : ℕ} (hr : 1 ≤ r) :
    gammaMeasure (r : ℝ) 1 = volume.withDensity (fun u : ℝ ↦
      ENNReal.ofReal (if 0 < u then u ^ (r - 1) / ((r - 1)! : ℝ) * Real.exp (-u) else 0)) := by
  rw [gammaMeasure]; refine withDensity_congr_ae ?_
  have hzero : ({(0 : ℝ)} : Set ℝ)ᶜ ∈ ae (volume : Measure ℝ) := by
    rw [mem_ae_iff, compl_compl]; exact Real.volume_singleton
  filter_upwards [hzero] with u hu
  have hu' : u ≠ 0 := hu; rw [gammaPDF]
  by_cases hpos : 0 < u
  · rw [gammaPDFReal_nat_eq hr hpos.le]; simp only [hpos, ↓reduceIte, one_pow, one_mul]
    congr 1; ring
  · simp [gammaPDFReal, hpos, show ¬ 0 ≤ u from fun h ↦ hpos (lt_of_le_of_ne h hu'.symm)]

/-- Change-of-variables pushforward along a measurable left inverse `G` of a differentiable
bijection `F : T → S`: pushing `(volume.restrict S).withDensity w` forward by `G` yields
`(volume.restrict T).withDensity (fun x ↦ ENNReal.ofReal |F' x| * w (F x))`. -/
theorem map_restrict_withDensity_of_inverse {S T : Set ℝ} {F F' G : ℝ → ℝ}
    (hT : MeasurableSet T) (hG_meas : Measurable G)
    (hF_deriv : ∀ x ∈ T, HasDerivWithinAt F (F' x) T x)
    (hF_inj : InjOn F T) (hF_img : F '' T = S)
    (hGF : ∀ x ∈ T, G (F x) = x) (w : ℝ → ℝ≥0∞) :
    ((volume.restrict S).withDensity w).map G =
      (volume.restrict T).withDensity (fun x ↦ ENNReal.ofReal |F' x| * w (F x)) := by
  classical
  set Fp : ℝ → ℝ := T.piecewise F 0
  have hFp_meas : Measurable Fp := ContinuousOn.measurable_piecewise
    (fun x hx ↦ (hF_deriv x hx).continuousWithinAt) continuous_zero.continuousOn hT
  have hFp_eq : EqOn Fp F T := piecewise_eqOn T F 0
  have hFp_deriv : ∀ x ∈ T, HasDerivWithinAt Fp (F' x) T x := fun x hx ↦
    (hF_deriv x hx).congr (fun y hy ↦ hFp_eq hy) (hFp_eq hx)
  have hcov : ((volume.restrict T).withDensity
      fun x ↦ ENNReal.ofReal |F' x| * w (Fp x)).map Fp =
      (volume.restrict (Fp '' T)).withDensity w :=
    TauCeti.MeasureTheory.map_withDensity_abs_deriv_mul hT hFp_deriv (hF_inj.congr hFp_eq.symm)
  rw [hFp_eq.image_eq, hF_img] at hcov
  have hcomp_eq : ((volume.restrict T).withDensity fun x ↦ ENNReal.ofReal |F' x| * w (Fp x)) =
      (volume.restrict T).withDensity fun x ↦ ENNReal.ofReal |F' x| * w (F x) :=
    withDensity_congr_ae <| (ae_restrict_mem hT).mono fun x hx ↦ by
      dsimp only; rw [hFp_eq hx]
  rw [hcomp_eq] at hcov
  rw [← hcov, Measure.map_map hG_meas hFp_meas]
  have hae_id : (G ∘ Fp) =ᵐ[(volume.restrict T).withDensity
      fun x ↦ ENNReal.ofReal |F' x| * w (F x)] id :=
    (withDensity_absolutelyContinuous _ _).ae_eq <|
      (ae_restrict_mem hT).mono fun x hx ↦ by
        simp only [Function.comp_apply, id_eq, hFp_eq hx, hGF x hx]
  rw [Measure.map_congr hae_id, Measure.map_id]

/-- Univariate Lebesgue density pushforward along a measurable left inverse `G` of a
differentiable bijection `F : T → S` when the source density `w` vanishes outside `S`. -/
theorem map_withDensity_of_inverse_1d {S T : Set ℝ} {F F' G : ℝ → ℝ}
    (hS : MeasurableSet S) (hT : MeasurableSet T) (hG_meas : Measurable G)
    (hF_deriv : ∀ x ∈ T, HasDerivWithinAt F (F' x) T x)
    (hF_inj : InjOn F T) (hF_img : F '' T = S)
    (hGF : ∀ x ∈ T, G (F x) = x) (w : ℝ → ℝ≥0∞) (hw_zero : ∀ u ∉ S, w u = 0) :
    (volume.withDensity w).map G =
      volume.withDensity (T.indicator fun x ↦ ENNReal.ofReal |F' x| * w (F x)) := by
  have h1 : (volume : Measure ℝ).withDensity w = (volume.restrict S).withDensity w := by
    rw [← withDensity_indicator hS]; congr 1; funext u
    by_cases hu : u ∈ S
    · rw [indicator_of_mem hu]
    · rw [indicator_of_notMem hu, hw_zero u hu]
  rw [h1, map_restrict_withDensity_of_inverse hT hG_meas hF_deriv hF_inj hF_img hGF w,
    ← withDensity_indicator hT]

/-- Coordinatewise Lebesgue density pushforward on `Fin r → ℝ` along a measurable two-sided
inverse `G` of a differentiable bijection `F : T → S` when `w` vanishes outside `S^r`. -/
theorem map_withDensity_of_inverse_pi {r : ℕ} {S T : Set ℝ} {F F' G : ℝ → ℝ}
    (hS : MeasurableSet S) (hT : MeasurableSet T) (hG_meas : Measurable G)
    (hF_deriv : ∀ x ∈ T, HasDerivWithinAt F (F' x) T x)
    (hF_inj : InjOn F T) (hF_img : F '' T = S)
    (hGF : ∀ x ∈ T, G (F x) = x) (hFG : ∀ u ∈ S, F (G u) = u)
    (w : (Fin r → ℝ) → ℝ≥0∞) (hw_meas : Measurable w)
    (hw_zero : ∀ u, (∃ i, u i ∉ S) → w u = 0) :
    (volume.withDensity w).map (fun (u : Fin r → ℝ) i ↦ G (u i)) =
      volume.withDensity ((Set.univ.pi fun _ : Fin r ↦ T).indicator fun x ↦
        (∏ i : Fin r, ENNReal.ofReal |F' (x i)|) * w (fun i ↦ F (x i))) := by
  classical
  let Sr : Set (Fin r → ℝ) := Set.univ.pi fun _ : Fin r ↦ S
  let Tr : Set (Fin r → ℝ) := Set.univ.pi fun _ : Fin r ↦ T
  let Gpi : (Fin r → ℝ) → (Fin r → ℝ) := fun u i ↦ G (u i)
  let Fp : ℝ → ℝ := T.piecewise F 0
  let Fpi : (Fin r → ℝ) → (Fin r → ℝ) := fun x i ↦ Fp (x i)
  have hSr : MeasurableSet Sr := MeasurableSet.univ_pi fun _ ↦ hS
  have hTr : MeasurableSet Tr := MeasurableSet.univ_pi fun _ ↦ hT
  have hGpi_meas : Measurable Gpi :=
    measurable_pi_iff.mpr fun i ↦ hG_meas.comp (measurable_pi_apply i)
  have hFp_meas : Measurable Fp := ContinuousOn.measurable_piecewise
    (fun x hx ↦ (hF_deriv x hx).continuousWithinAt) continuous_zero.continuousOn hT
  have hFpi_meas : Measurable Fpi :=
    measurable_pi_iff.mpr fun i ↦ hFp_meas.comp (measurable_pi_apply i)
  have h1d : (volume.restrict S).map G =
      (volume.restrict T).withDensity (fun x ↦ ENNReal.ofReal |F' x|) := by
    simpa only [withDensity_one, Pi.one_apply, mul_one] using
      map_restrict_withDensity_of_inverse hT hG_meas hF_deriv hF_inj hF_img hGF 1
  have hF'_aemeas : AEMeasurable (fun x ↦ ENNReal.ofReal |F' x|) (volume.restrict T) := by
    simpa only [ContinuousLinearMap.det_toSpanSingleton] using
      aemeasurable_ofReal_abs_det_fderivWithin (volume : Measure ℝ) hT
        (fun x hx ↦ (hF_deriv x hx).hasFDerivWithinAt)
  have hpiS : (volume : Measure (Fin r → ℝ)).restrict Sr =
      Measure.pi fun _ : Fin r ↦ (volume : Measure ℝ).restrict S := by
    rw [volume_pi]; exact Measure.restrict_pi_pi (fun _ : Fin r ↦ (volume : Measure ℝ)) _
  have hpiT : (volume : Measure (Fin r → ℝ)).restrict Tr =
      Measure.pi fun _ : Fin r ↦ (volume : Measure ℝ).restrict T := by
    rw [volume_pi]; exact Measure.restrict_pi_pi (fun _ : Fin r ↦ (volume : Measure ℝ)) _
  have hpi_map : (volume.restrict Sr).map Gpi =
      (volume.restrict Tr).withDensity (fun x ↦ ∏ i : Fin r, ENNReal.ofReal |F' (x i)|) := by
    have : SigmaFinite (((volume : Measure ℝ).restrict S).map G) := by rw [h1d]; infer_instance
    rw [hpiS, Measure.pi_map_pi (μ := fun _ : Fin r ↦ (volume : Measure ℝ).restrict S)
      (f := fun _ : Fin r ↦ G) (fun _ ↦ hG_meas.aemeasurable)]
    simp_rw [h1d]
    rw [TauCeti.pi_withDensity₀ (fun _ : Fin r ↦ (volume : Measure ℝ).restrict T)
      (fun _ ↦ hF'_aemeas), ← hpiT]
  have hbase : (volume : Measure (Fin r → ℝ)).withDensity w =
      (volume.restrict Sr).withDensity (fun u ↦ w (Fpi (Gpi u))) := by
    rw [← withDensity_indicator hSr]; congr 1; funext u
    by_cases hu : u ∈ Sr
    · rw [indicator_of_mem hu]
      have hFG_pi : Fpi (Gpi u) = u := funext fun i ↦ by
        have hui : u i ∈ S := hu i (mem_univ i)
        obtain ⟨x, hxT, hFx⟩ := hF_img.symm ▸ hui
        have hGu_mem : G (u i) ∈ T := by rw [← hFx, hGF x hxT]; exact hxT
        simp only [Fpi, Gpi, Fp, piecewise_eq_of_mem _ _ _ hGu_mem, hFG (u i) hui]
      rw [hFG_pi]
    · rw [indicator_of_notMem hu]
      exact hw_zero u (by by_contra hall; push Not at hall; exact hu fun i _ ↦ hall i)
  have hprod_aemeas : AEMeasurable (fun x : Fin r → ℝ ↦ ∏ i : Fin r, ENNReal.ofReal |F' (x i)|)
      (volume.restrict Tr) := by
    have h := Finset.aemeasurable_prod (μ := (volume : Measure (Fin r → ℝ)).restrict Tr)
      (Finset.univ : Finset (Fin r))
      (f := fun i (x : Fin r → ℝ) ↦ ENNReal.ofReal |F' (x i)|) fun i _ ↦ by
        rw [hpiT]
        exact hF'_aemeas.comp_quasiMeasurePreserving
          (Measure.quasiMeasurePreserving_eval
            (fun _ : Fin r ↦ (volume : Measure ℝ).restrict T) i)
    exact h.congr (ae_of_all _ fun x ↦ Finset.prod_apply x _ _)
  rw [hbase, show (fun u ↦ w (Fpi (Gpi u))) = (w ∘ Fpi) ∘ Gpi from rfl,
    Measure.map_withDensity_comp hGpi_meas (hw_meas.comp hFpi_meas), hpi_map,
    ← withDensity_mul₀ hprod_aemeas (hw_meas.comp hFpi_meas).aemeasurable,
    ← withDensity_indicator hTr]
  refine withDensity_congr_ae (ae_of_all _ fun x ↦ ?_)
  by_cases hx : x ∈ Tr
  · rw [indicator_of_mem hx, indicator_of_mem hx]
    simp only [Pi.mul_apply, Function.comp_apply, Fpi]
    congr 2; funext i; exact piecewise_eq_of_mem _ _ _ (hx i (mem_univ i))
  · rw [indicator_of_notMem hx, indicator_of_notMem hx]

/-- A left inverse `G` of a continuous bijection `F : [c, d] → [a, b]` between compact real
intervals is continuous on `[a, b]`. -/
theorem continuousOn_inv_compact {a b c d : ℝ} {F G : ℝ → ℝ}
    (hF_cont : ContinuousOn F (Icc c d)) (hbij : BijOn F (Icc c d) (Icc a b))
    (hGF : ∀ x ∈ Icc c d, G (F x) = x) : ContinuousOn G (Icc a b) := by
  let e : Icc c d ≃ₜ Icc a b :=
    Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective (hbij.mapsTo.restrict F _ _)
      hbij.bijective)
      (Continuous.subtype_mk (continuousOn_iff_continuous_domRestrict.mp hF_cont) _)
  rw [continuousOn_iff_continuous_domRestrict]
  have hfun : (Icc a b).domRestrict G = fun y : Icc a b ↦ (e.symm y : ℝ) := by
    funext y
    have h1 : F (e.symm y : ℝ) = (y : ℝ) := congrArg Subtype.val (e.apply_symm_apply y)
    change G (y : ℝ) = (e.symm y : ℝ); rw [← h1, hGF _ (e.symm y).2]
  rw [hfun]; exact continuous_subtype_val.comp e.symm.continuous

end Papers.arxiv_2504_19428
