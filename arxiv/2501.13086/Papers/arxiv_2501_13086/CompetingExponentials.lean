module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Jacob Maranzatto, Arunabh
   Srivastava, and Sennur Ulukus, "Information Degradation and Misinformation in Gossip Networks",
   arXiv:2501.13086 (v1), https://arxiv.org/abs/2501.13086. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Dirac.Basic
public import Mathlib.Order.ConditionallyCompleteLattice.Finset
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic

import Mathlib.Data.Fintype.EquivFin
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Measure.Prod
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Distributions.Relations

/-!
# Competing Exponential Clocks and Joint Minimum-Residual Laws

This module provides self-contained competing-exponential clock lemmas inside
`namespace Papers.arxiv_2501_13086` for the first-passage percolation and Dijkstra-peeling
arguments of `arXiv:2501.13086v1`:

1. `expMin`, `expMin_apply`, and `expMin_le`.
2. `expArgmin` and almost-sure strict minimization (`expMin_eq_apply_expArgmin`,
   `measurable_expArgmin`, `expArgmin_eq_of_lt`, `ae_expArgmin_eq_iff`).
3. `competingExpResidualLaw`, `competingExpResidualLaw_def`, and
   `isProbabilityMeasure_competingExpResidualLaw`.
4. `lintegral_competingExp_prod`, `measureReal_expArgmin_eq`, and `hasLaw_expMin`.
-/

public section

namespace Papers.arxiv_2501_13086

open Finset MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal

/-! ### 1. Minimum of Finite Families -/

section ExpMin

/-- The minimum value of a finite family of real-valued random variables `W i ω`. -/
@[expose] noncomputable def expMin {Ω ι : Type*} [Fintype ι] [Nonempty ι]
    (W : ι → Ω → ℝ) (ω : Ω) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (fun i ↦ W i ω)

private theorem expMin_def {Ω ι : Type*} [Fintype ι] [Nonempty ι] (W : ι → Ω → ℝ) :
    expMin W = fun ω ↦ Finset.univ.inf' Finset.univ_nonempty (fun i ↦ W i ω) := (rfl)

theorem expMin_apply {Ω ι : Type*} [Fintype ι] [Nonempty ι] (W : ι → Ω → ℝ) (ω : Ω) :
    expMin W ω = Finset.univ.inf' Finset.univ_nonempty (fun i ↦ W i ω) := (rfl)

theorem expMin_le {Ω ι : Type*} [Fintype ι] [Nonempty ι] (W : ι → Ω → ℝ) (ω : Ω) (i : ι) :
    expMin W ω ≤ W i ω :=
  Finset.inf'_le (fun j ↦ W j ω) (Finset.mem_univ i)

private theorem le_expMin_iff {Ω ι : Type*} [Fintype ι] [Nonempty ι]
    (W : ι → Ω → ℝ) (ω : Ω) (x : ℝ) : x ≤ expMin W ω ↔ ∀ i, x ≤ W i ω := by
  simp [expMin_apply, Finset.le_inf'_iff]

private theorem lt_expMin_iff {Ω ι : Type*} [Fintype ι] [Nonempty ι]
    (W : ι → Ω → ℝ) (ω : Ω) (x : ℝ) : x < expMin W ω ↔ ∀ i, x < W i ω := by
  simp [expMin_apply, Finset.lt_inf'_iff]

private theorem measurable_expMin {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [Nonempty ι]
    {W : ι → Ω → ℝ} (hW : ∀ i, Measurable (W i)) : Measurable (expMin W) := by
  refine measurable_of_Ioi fun c ↦ ?_
  rw [show expMin W ⁻¹' Set.Ioi c = ⋂ i : ι, {ω | c < W i ω} by ext ω; simp [lt_expMin_iff]]
  exact MeasurableSet.iInter fun i ↦ measurableSet_lt measurable_const (hW i)

end ExpMin

/-! ### 2. Deterministic Argmin Tie-Breaker and Almost-Sure Strict Minimum -/

section ExpArgmin

/-- Canonical tie-breaking argmin of `W · ω` picking the smallest `Fin`-index under
`(Fintype.truncEquivFin ι).out` that attains `expMin W ω`. -/
noncomputable def expArgmin {Ω ι : Type*} [Fintype ι] [Nonempty ι]
    (W : ι → Ω → ℝ) (ω : Ω) : ι :=
  let _ := Classical.decEq ι; let e := (Fintype.truncEquivFin ι).out
  e.symm (@Fin.find (Fintype.card ι) (fun k ↦ W (e.symm k) ω = expMin W ω) (Classical.decPred _)
    (by obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun i ↦ W i ω)
        exact ⟨e i, by simp [expMin_apply, hi]⟩))

private theorem expArgmin_def {Ω ι : Type*} [Fintype ι] [Nonempty ι] (W : ι → Ω → ℝ) :
    expArgmin W = fun ω ↦
      let _ := Classical.decEq ι; let e := (Fintype.truncEquivFin ι).out
      e.symm (@Fin.find (Fintype.card ι) (fun k ↦ W (e.symm k) ω = expMin W ω) (Classical.decPred _)
        (by obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun i ↦ W i ω)
            exact ⟨e i, by simp [expMin_apply, hi]⟩)) := (rfl)

theorem expMin_eq_apply_expArgmin {Ω ι : Type*} [Fintype ι] [Nonempty ι]
    (W : ι → Ω → ℝ) (ω : Ω) : expMin W ω = W (expArgmin W ω) ω := by
  let _ := Classical.decEq ι; let e := (Fintype.truncEquivFin ι).out
  exact (@Fin.find_spec (Fintype.card ι) (fun k ↦ W (e.symm k) ω = expMin W ω) (Classical.decPred _)
    (by obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun i ↦ W i ω)
        exact ⟨e i, by simp [expMin_apply, hi]⟩)).symm

@[fun_prop]
theorem measurable_expArgmin {Ω ι : Type*} [MeasurableSpace Ω] [MeasurableSpace ι]
    [Fintype ι] [Nonempty ι] {W : ι → Ω → ℝ} (hW : ∀ i, Measurable (W i)) :
    Measurable (expArgmin W) := by
  let _ := Classical.decEq ι; let e := (Fintype.truncEquivFin ι).out
  have hmin : Measurable (expMin W) := measurable_expMin hW
  have hmeas_eq : ∀ i : ι, MeasurableSet {ω | expArgmin W ω = i} := fun i ↦ by
    have hset : {ω | expArgmin W ω = i} = {ω | W i ω = expMin W ω} ∩
        ⋂ j : {j : Fin (Fintype.card ι) // j < e i}, {ω | W (e.symm j.1) ω ≠ expMin W ω} := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
      have hex : ∃ k : Fin (Fintype.card ι), W (e.symm k) ω = expMin W ω := by
        obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun j ↦ W j ω)
        exact ⟨e j, by simp [expMin_apply, hj]⟩
      have heqv : expArgmin W ω = i ↔ @Fin.find (Fintype.card ι)
          (fun k ↦ W (e.symm k) ω = expMin W ω) (Classical.decPred _) hex = e i := by
        simpa [expArgmin] using e.symm_apply_eq
      rw [heqv, Fin.find_eq_iff]; simp only [Equiv.symm_apply_apply]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, fun j ↦ h2 j.1 j.2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, fun j hj ↦ h2 ⟨j, hj⟩⟩⟩
    rw [hset]
    exact (measurableSet_eq_fun (hW i) hmin).inter
      (MeasurableSet.iInter fun j ↦ (measurableSet_eq_fun (hW (e.symm j.1)) hmin).compl)
  intro s _
  rw [show expArgmin W ⁻¹' s = ⋃ i ∈ s, {ω | expArgmin W ω = i} by ext ω; simp]
  exact (Set.toFinite s).measurableSet_biUnion fun i _ ↦ hmeas_eq i

theorem expArgmin_eq_of_lt {Ω ι : Type*} [Fintype ι] [Nonempty ι]
    {W : ι → Ω → ℝ} {ω : Ω} {i : ι} (h : ∀ j ≠ i, W i ω < W j ω) : expArgmin W ω = i := by
  by_contra hne
  have hle : W (expArgmin W ω) ω ≤ W i ω := by
    rw [← expMin_eq_apply_expArgmin W ω]; exact expMin_le W ω i
  exact not_lt_of_ge hle (h (expArgmin W ω) hne)

private lemma measure_eq_zero_of_indep_exp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) {X Y : Ω → ℝ} (hXY : IndepFun X Y P)
    (hX : HasLaw X (expMeasure r₁) P) (hY : HasLaw Y (expMeasure r₂) P) :
    P {ω | X ω = Y ω} = 0 := by
  have := isProbabilityMeasure_expMeasure hr₁; have := isProbabilityMeasure_expMeasure hr₂
  have := hX.isProbabilityMeasure; have := TauCeti.Probability.nullSingletonClass_expMeasure r₂
  have hmeq : MeasurableSet {p : ℝ × ℝ | p.1 = p.2} :=
    measurableSet_eq_fun measurable_fst measurable_snd
  rw [((indepFun_iff_hasLaw_prodMk_prod hX hY).mp hXY).measure_eq hmeq, Measure.prod_apply hmeq]
  have hnull : ∀ x : ℝ, (expMeasure r₂) (Prod.mk x ⁻¹' {p : ℝ × ℝ | p.1 = p.2}) = 0 := fun x ↦ by
    rw [show Prod.mk x ⁻¹' {p : ℝ × ℝ | p.1 = p.2} = {x} by ext y; simp [eq_comm],
      measure_singleton]
  simp_rw [hnull]; simp

theorem ae_expArgmin_eq_iff {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [Nonempty ι]
    {P : Measure Ω} {r : ι → ℝ} (hr : ∀ i, 0 < r i) {W : ι → Ω → ℝ}
    (hindep : iIndepFun W P) (hlaw : ∀ i, HasLaw (W i) (expMeasure (r i)) P) (i : ι) :
    {ω | expArgmin W ω = i} =ᵐ[P] {ω | ∀ j ≠ i, W i ω < W j ω} := by
  have hne : ∀ᵐ ω ∂P, ∀ j : ι, j ≠ i → W i ω ≠ W j ω := ae_all_iff.mpr fun j ↦ by
    by_cases hji : j = i
    · exact ae_of_all P fun _ h ↦ False.elim (h hji)
    · filter_upwards [compl_mem_ae_iff.mpr (measure_eq_zero_of_indep_exp (hr i) (hr j)
        (hindep.indepFun (Ne.symm hji)) (hlaw i) (hlaw j))] with ω hω _; exact hω
  filter_upwards [hne] with ω hω
  refine ⟨fun harg j hj ↦ ?_, fun hlt ↦ expArgmin_eq_of_lt (W := W) (ω := ω) (i := i) hlt⟩
  exact lt_of_le_of_ne (by rw [← harg, ← expMin_eq_apply_expArgmin W ω]; exact expMin_le W ω j)
    (hω j hj)

end ExpArgmin

/-! ### 3. Residual Exponential Product Law -/

section ResidualLaw

private lemma isProbabilityMeasure_residualCoord {ι : Type*} [DecidableEq ι]
    {r : ι → ℝ} (hr : ∀ i, 0 < r i) (i₀ j : ι) :
    IsProbabilityMeasure (if j = i₀ then Measure.dirac (0 : ℝ) else expMeasure (r j)) := by
  split_ifs <;> [infer_instance; exact isProbabilityMeasure_expMeasure (hr j)]

/-- Product law on `ι → ℝ` with a Dirac mass at `0` on coordinate `i₀` and `expMeasure (r j)`
on all coordinates `j ≠ i₀`. -/
noncomputable def competingExpResidualLaw {ι : Type*} [Fintype ι]
    (r : ι → ℝ) (i₀ : ι) : Measure (ι → ℝ) :=
  let _ := Classical.decEq ι
  Measure.pi (fun j ↦ if j = i₀ then Measure.dirac 0 else expMeasure (r j))

theorem competingExpResidualLaw_def {ι : Type*} [Fintype ι] (r : ι → ℝ) (i₀ : ι) :
    competingExpResidualLaw r i₀ =
      let _ := Classical.decEq ι
      Measure.pi (fun j ↦ if j = i₀ then Measure.dirac 0 else expMeasure (r j)) := (rfl)

theorem isProbabilityMeasure_competingExpResidualLaw {ι : Type*} [Fintype ι]
    {r : ι → ℝ} (hr : ∀ i, 0 < r i) (i₀ : ι) :
    IsProbabilityMeasure (competingExpResidualLaw r i₀) := by
  let _ := Classical.decEq ι
  have := fun j ↦ isProbabilityMeasure_residualCoord hr i₀ j
  rw [competingExpResidualLaw_def]; infer_instance

private theorem ae_apply_self_competingExpResidualLaw {ι : Type*} [Fintype ι]
    (r : ι → ℝ) (i₀ : ι) : ∀ᵐ z ∂competingExpResidualLaw r i₀, z i₀ = 0 := by
  let _ := Classical.decEq ι
  let μ : ι → Measure ℝ := fun j ↦ if j = i₀ then Measure.dirac 0 else expMeasure (r j)
  have : ∀ j : ι, IsFiniteMeasure (μ j) := fun j ↦ by
    dsimp only [μ]; split_ifs
    · infer_instance
    · rcases le_or_gt (r j) 0 with hj | hj
      · rw [expMeasure_of_nonpos hj]; infer_instance
      · have := isProbabilityMeasure_expMeasure hj; infer_instance
  rw [competingExpResidualLaw_def]
  change ∀ᵐ z ∂(Measure.pi μ), z i₀ = 0
  rw [ae_iff, show {z : ι → ℝ | ¬z i₀ = 0} = Function.eval i₀ ⁻¹' (({(0 : ℝ)} : Set ℝ)ᶜ) by
    ext z; simp]
  exact Measure.pi_eval_preimage_null μ (by simp [μ])

private theorem hasLaw_coord_competingExpResidualLaw {ι : Type*} [Fintype ι]
    {r : ι → ℝ} (hr : ∀ i, 0 < r i) (i₀ : ι) {j : ι} (hj : j ≠ i₀) :
    HasLaw (fun z : ι → ℝ ↦ z j) (expMeasure (r j)) (competingExpResidualLaw r i₀) := by
  let _ := Classical.decEq ι; have := fun k ↦ isProbabilityMeasure_residualCoord hr i₀ k
  rw [competingExpResidualLaw_def]
  have hmp := measurePreserving_eval (fun k ↦ if k =
    i₀ then Measure.dirac 0 else expMeasure (r k)) j
  simpa [hj] using hmp.hasLaw

private theorem iIndepFun_competingExpResidualLaw {ι : Type*} [Fintype ι]
    {r : ι → ℝ} (hr : ∀ i, 0 < r i) (i₀ : ι) :
    iIndepFun (fun (j : ι) (z : ι → ℝ) ↦ z j) (competingExpResidualLaw r i₀) := by
  let _ := Classical.decEq ι; have := fun k ↦ isProbabilityMeasure_residualCoord hr i₀ k
  rw [competingExpResidualLaw_def]; exact iIndepFun_pi (fun _ ↦ aemeasurable_id)

end ResidualLaw

/-! ### 4. Joint Minimum and Residual Exponential Integration -/

section LIntegralCompeting

private noncomputable def splitCombine {ι : Type*} [DecidableEq ι] (i₀ : ι) (x : ℝ)
    (y : {j : ι // j ≠ i₀} → ℝ) (j : ι) : ℝ :=
  if hj : j = i₀ then x else y ⟨j, hj⟩

private lemma measurable_splitCombine {ι : Type*} [DecidableEq ι] (i₀ : ι) :
    Measurable (Function.uncurry (splitCombine i₀)) := by
  refine measurable_pi_iff.mpr fun j ↦ ?_
  by_cases hj : j = i₀
  · rw [Function.uncurry_def, show (fun p : ℝ × ({k : ι // k ≠ i₀} → ℝ) ↦
        splitCombine i₀ p.1 p.2 j) = fun p ↦ p.1 from funext fun p ↦ dite_eq_left hj]
    exact measurable_fst
  · rw [Function.uncurry_def, show (fun p : ℝ × ({k : ι // k ≠ i₀} → ℝ) ↦
        splitCombine i₀ p.1 p.2 j) = fun p ↦ p.2 ⟨j, hj⟩ from funext fun p ↦ dite_eq_right hj]
    exact (measurable_pi_apply _).comp measurable_snd

private lemma measurePreserving_splitCombine {ι : Type*} [Fintype ι] [DecidableEq ι]
    {r : ι → ℝ} (hr : ∀ i, 0 < r i) (i₀ : ι) :
    MeasurePreserving (Function.uncurry (splitCombine i₀))
      ((expMeasure (r i₀)).prod (Measure.pi fun j : {j : ι // j ≠ i₀} ↦ expMeasure (r j.1)))
      (Measure.pi fun j ↦ expMeasure (r j)) := by
  have := fun j : ι ↦ isProbabilityMeasure_expMeasure (hr j)
  have := fun j : {j : ι // j ≠ i₀} ↦ isProbabilityMeasure_expMeasure (hr j.1)
  refine ⟨measurable_splitCombine i₀, (Measure.pi_eq fun A hA ↦ ?_).symm⟩
  have hpre : Function.uncurry (splitCombine i₀) ⁻¹' (Set.univ.pi A) =
      A i₀ ×ˢ (Set.univ.pi fun j : {j : ι // j ≠ i₀} ↦ A j.1) := by
    ext ⟨x, y⟩; simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_prod,
      Function.uncurry_apply_pair, splitCombine]
    refine ⟨fun h ↦ ⟨by simpa using h i₀, fun j ↦ by simpa [j.2] using h j.1⟩, fun ⟨hx, hy⟩ j ↦ ?_⟩
    by_cases hj : j = i₀ <;> [(subst hj; simpa using hx); simpa [hj] using hy ⟨j, hj⟩]
  rw [Measure.map_apply (measurable_splitCombine i₀) (MeasurableSet.univ_pi hA), hpre,
    Measure.prod_prod, Measure.pi_pi, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]
  congr 1; exact (Finset.prod_subtype (Finset.univ.erase i₀) (p := fun j ↦ j ≠ i₀)
    (fun _ ↦ by simp) (fun j ↦ expMeasure (r j) (A j))).symm

private lemma map_splitCombine_zero {ι : Type*} [Fintype ι] {r : ι → ℝ}
    (hr : ∀ i, 0 < r i) (i₀ : ι) : let _ := Classical.decEq ι
    (Measure.pi fun j : {j : ι // j ≠ i₀} ↦ expMeasure (r j.1)).map (splitCombine i₀ 0) =
      competingExpResidualLaw r i₀ := by
  let _ := Classical.decEq ι
  let μ_res : ι → Measure ℝ := fun j ↦ if j = i₀ then Measure.dirac 0 else expMeasure (r j)
  have := fun j : {j : ι // j ≠ i₀} ↦ isProbabilityMeasure_expMeasure (hr j.1)
  have := fun j ↦ isProbabilityMeasure_residualCoord hr i₀ j
  have hm : Measurable (splitCombine i₀ 0) :=
    (measurable_splitCombine i₀).comp (measurable_const.prodMk measurable_id)
  rw [competingExpResidualLaw_def]
  change (Measure.pi fun j : {j : ι // j ≠ i₀} ↦ expMeasure (r j.1)).map (splitCombine i₀ 0) =
    Measure.pi μ_res
  symm; refine Measure.pi_eq fun A hA ↦ ?_
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hA)]
  by_cases h0 : (0 : ℝ) ∈ A i₀
  · rw [show splitCombine i₀ 0 ⁻¹' (Set.univ.pi A) = Set.univ.pi fun j : {j : ι // j ≠ i₀} ↦ A j.1
      from by
      ext y; simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies, splitCombine]
      refine ⟨fun h j ↦ by simpa [j.2] using h j.1, fun h j ↦ ?_⟩
      by_cases hj : j = i₀ <;> [(subst hj; simpa using h0); simpa [hj] using h ⟨j, hj⟩],
      Measure.pi_pi, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀),
      show μ_res i₀ (A i₀) = 1 by simp [μ_res, Measure.dirac_apply_of_mem h0], one_mul,
      ← Finset.prod_subtype (Finset.univ.erase i₀) (p := fun j ↦ j ≠ i₀)
        (fun _ ↦ by simp) (fun j ↦ expMeasure (r j) (A j))]
    exact Finset.prod_congr rfl fun j hj ↦ by simp [μ_res, (Finset.mem_erase.mp hj).1]
  · rw [show splitCombine i₀ 0 ⁻¹' (Set.univ.pi A) = ∅ by
      ext y; simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies,
        Set.mem_empty_iff_false, iff_false]; exact fun h ↦ h0 (by simpa [splitCombine] using h i₀),
      measure_empty]
    symm; exact Finset.prod_eq_zero (Finset.mem_univ i₀)
      (by simp [μ_res, Measure.dirac_apply' _ (hA i₀), h0])

private lemma measure_pi_smul_eq {ι : Type*} [Fintype ι] {α : ι → Type*}
    [∀ i, MeasurableSpace (α i)] (c : ι → ℝ≥0∞) (μ : ∀ i, Measure (α i))
    [∀ i, IsFiniteMeasure (μ i)] (hc : ∀ i, c i ≠ ⊤) :
    Measure.pi (fun i ↦ c i • μ i) = (∏ i, c i) • Measure.pi μ := by
  have : ∀ i, IsFiniteMeasure (c i • μ i) := fun i ↦
    ⟨by simp [ENNReal.mul_lt_top (lt_top_iff_ne_top.mpr (hc i)) (measure_lt_top (μ i) _)]⟩
  refine Measure.pi_eq fun s _ ↦ ?_
  simp only [smul_apply, smul_eq_mul, Measure.pi_pi, Finset.prod_mul_distrib]

private lemma lintegral_competingExp_pi {ι : Type*} [Fintype ι] [Nonempty ι]
    {r : ι → ℝ} (hr : ∀ i, 0 < r i) (i₀ : ι) {F : ℝ → (ι → ℝ) → ℝ≥0∞}
    (hF : Measurable (Function.uncurry F)) :
    ∫⁻ ω in {ω : ι → ℝ | expArgmin (fun j (x : ι → ℝ) ↦ x j) ω = i₀},
        F (expMin (fun j (x : ι → ℝ) ↦ x j) ω)
          (fun j ↦ ω j - expMin (fun j (x : ι → ℝ) ↦ x j) ω)
          ∂(Measure.pi fun j ↦ expMeasure (r j)) =
      (ENNReal.ofReal (r i₀) / ENNReal.ofReal (∑ i, r i)) *
        ∫⁻ x, ∫⁻ z, F x z ∂(competingExpResidualLaw r i₀) ∂(expMeasure (∑ i, r i)) := by
  let _ := Classical.decEq ι
  let ι' := {j : ι // j ≠ i₀}
  let μ₀ : Measure (ι → ℝ) := Measure.pi fun j ↦ expMeasure (r j)
  let μ_rem : Measure (ι' → ℝ) := Measure.pi fun j : ι' ↦ expMeasure (r j.1)
  have := fun j : ι ↦ isProbabilityMeasure_expMeasure (hr j)
  have := fun j : ι' ↦ isProbabilityMeasure_expMeasure (hr j.1)
  let coord : ι → (ι → ℝ) → ℝ := fun j ω ↦ ω j
  have hcoord_meas : ∀ j, Measurable (coord j) := fun j ↦ measurable_pi_apply j
  rw [Measure.restrict_congr_set (ae_expArgmin_eq_iff hr (W := coord)
    (iIndepFun_pi (fun _ ↦ aemeasurable_id))
    (fun j ↦ (measurePreserving_eval (fun k ↦ expMeasure (r k)) j).hasLaw) i₀)]
  have hmeas_lt : MeasurableSet {ω : ι → ℝ | ∀ j ≠ i₀, ω i₀ < ω j} := by
    rw [show {ω : ι → ℝ | ∀ j ≠ i₀, ω i₀ < ω j} = ⋂ j : ι', {ω : ι → ℝ | ω i₀ < ω j.1} by
      refine Set.ext fun ω ↦ ?_; simp only [Set.mem_ofPred_eq, Set.mem_iInter]
      exact ⟨fun h j ↦ h j.1 j.2, fun h j hj ↦ h ⟨j, hj⟩⟩]
    exact MeasurableSet.iInter fun j ↦ measurableSet_lt (hcoord_meas i₀) (hcoord_meas j.1)
  have hlhs_ind : (∫⁻ ω in {ω : ι → ℝ | ∀ j ≠ i₀, ω i₀ < ω j},
      F (expMin coord ω) (fun j ↦ ω j - expMin coord ω) ∂μ₀) = ∫⁻ ω : ι → ℝ,
        (if ∀ j ≠ i₀, ω i₀ < ω j then F (ω i₀) (fun j ↦ ω j - ω i₀) else 0) ∂μ₀ := by
    rw [← lintegral_indicator hmeas_lt]; refine lintegral_congr_ae (ae_of_all μ₀ fun ω ↦ ?_)
    simp only [Set.indicator_apply, Set.mem_ofPred_eq]; split_ifs with h
    · rw [le_antisymm (expMin_le coord ω i₀) ((le_expMin_iff coord ω (ω i₀)).mpr fun j ↦ by
        by_cases hj : j = i₀ <;> [(subst hj; exact le_rfl); exact (h j hj).le])]
    · rfl
  have hm_int : Measurable (fun ω : ι → ℝ ↦
      if ∀ j ≠ i₀, ω i₀ < ω j then F (ω i₀) (fun j ↦ ω j - ω i₀) else 0) :=
    Measurable.ite hmeas_lt (hF.comp ((hcoord_meas i₀).prodMk
      (measurable_pi_iff.mpr fun j ↦ (hcoord_meas j).sub (hcoord_meas i₀)))) measurable_const
  dsimp only [μ₀] at hlhs_ind ⊢
  rw [hlhs_ind, ← (measurePreserving_splitCombine hr i₀).map_eq,
    lintegral_map hm_int (measurable_splitCombine i₀)]
  have hm_pair : Measurable (fun p : ℝ × (ι' → ℝ) ↦
      if ∀ j : ι', p.1 < p.2 j then F p.1 (splitCombine i₀ 0 (fun j : ι' ↦ p.2 j - p.1)) else 0) :=
    Measurable.ite (by
      rw [show {p : ℝ × (ι' → ℝ) | ∀ j : ι', p.1 < p.2 j} =
          ⋂ j : ι', {p : ℝ × (ι' → ℝ) | p.1 < p.2 j} by ext p; simp]
      exact MeasurableSet.iInter fun j ↦
        measurableSet_lt measurable_fst ((measurable_pi_apply j).comp measurable_snd))
      (hF.comp (measurable_fst.prodMk ((measurable_splitCombine i₀).comp (measurable_const.prodMk
        (measurable_pi_iff.mpr fun j ↦ ((measurable_pi_apply j).comp measurable_snd).sub
          measurable_fst))))) measurable_const
  have hpair_eq : (fun p : ℝ × (ι' → ℝ) ↦ if ∀ j ≠ i₀, Function.uncurry (splitCombine i₀) p i₀ <
        Function.uncurry (splitCombine i₀) p j then F (Function.uncurry (splitCombine i₀) p i₀)
          (fun j ↦ Function.uncurry (splitCombine i₀) p j -
            Function.uncurry (splitCombine i₀) p i₀) else 0) =
      fun p : ℝ × (ι' → ℝ) ↦ if ∀ j : ι', p.1 < p.2 j then
        F p.1 (splitCombine i₀ 0 (fun j : ι' ↦ p.2 j - p.1)) else 0 := by
    funext ⟨x, y⟩
    refine if_congr ⟨fun h j ↦ by simpa [splitCombine, j.2] using h j.1 j.2,
      fun h j hj ↦ by simpa [splitCombine, hj] using h ⟨j, hj⟩⟩ ?_ rfl
    simp only [Function.uncurry_apply_pair, splitCombine]
    congr 1; funext j; by_cases hj : j = i₀ <;> simp [splitCombine, hj]
  change ∫⁻ p : ℝ × (ι' → ℝ), (if ∀ j ≠ i₀, Function.uncurry (splitCombine i₀) p i₀ <
      Function.uncurry (splitCombine i₀) p j then F (Function.uncurry (splitCombine i₀) p i₀)
      (fun j ↦ Function.uncurry (splitCombine i₀) p j -
        Function.uncurry (splitCombine i₀) p i₀) else 0) ∂_ = _
  rw [hpair_eq, lintegral_prod _ hm_pair.aemeasurable]
  have : IsProbabilityMeasure (competingExpResidualLaw r i₀) :=
    isProbabilityMeasure_competingExpResidualLaw hr i₀
  let G : ℝ → ℝ≥0∞ := fun x ↦ ∫⁻ z, F x z ∂(competingExpResidualLaw r i₀)
  have hG_meas : Measurable G := hF.lintegral_prod_right'
  have hinner : ∀ᵐ x ∂(expMeasure (r i₀)), (∫⁻ y : ι' → ℝ, (if ∀ j : ι', x < y j then
      F x (splitCombine i₀ 0 (fun j : ι' ↦ y j - x)) else 0) ∂μ_rem) =
        (∏ j : ι', ENNReal.ofReal (Real.exp (-(r j.1 * x)))) * G x := by
    filter_upwards [TauCeti.Probability.ae_pos_expMeasure (r i₀)] with x hxpos
    have hx : 0 ≤ x := hxpos.le
    have hset_pi : {y : ι' → ℝ | ∀ j : ι', x < y j} = Set.univ.pi fun _ : ι' ↦ Set.Ioi x := by
      ext y; simp
    rw [show (∫⁻ y : ι' → ℝ, (if ∀ j : ι', x < y j then
        F x (splitCombine i₀ 0 (fun j : ι' ↦ y j - x)) else 0) ∂μ_rem) =
        ∫⁻ y in Set.univ.pi (fun _ : ι' ↦ Set.Ioi x),
          F x (splitCombine i₀ 0 (fun j : ι' ↦ y j - x)) ∂μ_rem by
      rw [← lintegral_indicator (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioi)]
      exact lintegral_congr_ae (ae_of_all μ_rem fun y ↦ by
        simp only [Set.indicator_apply, ← hset_pi, Set.mem_ofPred_eq]), Measure.restrict_pi_pi]
    let c : ι' → ℝ≥0∞ := fun j ↦ expMeasure (r j.1) (Set.Ioi x)
    let ν : ι' → Measure ℝ := fun j ↦ ProbabilityTheory.cond (expMeasure (r j.1)) (Set.Ioi x)
    have hc_eq : ∀ j : ι', c j = ENNReal.ofReal (Real.exp (-(r j.1 * x))) := fun j ↦ by
      dsimp only [c]; rw [TauCeti.Probability.measure_Ioi_expMeasure (hr j.1) x, ite_eq_left hx]
    have hc_ne0 : ∀ j : ι', c j ≠ 0 := fun j ↦ by
      rw [hc_eq j]; exact (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
    have hc_ne_top : ∀ j : ι', c j ≠ ⊤ := fun j ↦ by rw [hc_eq j]; exact ENNReal.ofReal_ne_top
    have : ∀ j : ι', IsProbabilityMeasure (ν j) := fun j ↦ cond_isProbabilityMeasure (hc_ne0 j)
    rw [show (fun j : ι' ↦ (expMeasure (r j.1)).restrict (Set.Ioi x)) = fun j ↦ c j • ν j from
      funext fun j ↦ by dsimp only [ν, c, ProbabilityTheory.cond]; rw [smul_smul,
        ENNReal.mul_inv_cancel (hc_ne0 j) (hc_ne_top j), one_smul],
      measure_pi_smul_eq c ν hc_ne_top, lintegral_smul_measure, smul_eq_mul]
    have hmap_sub : (Measure.pi ν).map (fun y j ↦ y j - x) = μ_rem := by
      have : ∀ j : ι', SigmaFinite ((ν j).map (fun t : ℝ ↦ t - x)) := fun j ↦ by
        rw [TauCeti.Probability.map_sub_cond_expMeasure (hr j.1) hx]; infer_instance
      rw [Measure.pi_map_pi (f := fun _ (t : ℝ) ↦ t - x)
        (fun _ ↦ (measurable_id.sub measurable_const).aemeasurable)]
      congr 1; funext j; exact TauCeti.Probability.map_sub_cond_expMeasure (hr j.1) hx
    have hm_Fx : Measurable (fun z : ι → ℝ ↦ F x z) :=
      hF.comp (measurable_const.prodMk measurable_id)
    have hm_comb : Measurable (splitCombine i₀ 0) :=
      (measurable_splitCombine i₀).comp (measurable_const.prodMk measurable_id)
    have hm_sub : Measurable (fun y : ι' → ℝ ↦ fun j : ι' ↦ y j - x) :=
      measurable_pi_iff.mpr fun j ↦ (measurable_pi_apply j).sub measurable_const
    have hlmap :
        (∫⁻ a : ι' → ℝ, F x (splitCombine i₀ 0 fun j ↦ a j - x) ∂(Measure.pi ν)) =
          ∫⁻ z : ι' → ℝ, F x (splitCombine i₀ 0 z) ∂((Measure.pi ν).map fun y j ↦ y j - x) :=
      (lintegral_map (hm_Fx.comp hm_comb) hm_sub).symm
    rw [hlmap, hmap_sub, ← lintegral_map hm_Fx hm_comb, map_splitCombine_zero hr i₀]
    congr 1; exact Finset.prod_congr rfl fun j _ ↦ hc_eq j
  rw [lintegral_congr_ae hinner]
  have hsum_pos : 0 < ∑ i : ι, r i := Finset.sum_pos (fun i _ ↦ hr i) Finset.univ_nonempty
  have hpdf_eq : ∀ x : ℝ,
      exponentialPDF (r i₀) x * ((∏ j : ι', ENNReal.ofReal (Real.exp (-(r j.1 * x)))) * G x) =
        (ENNReal.ofReal (r i₀) / ENNReal.ofReal (∑ i, r i)) *
          (exponentialPDF (∑ i, r i) x * G x) := fun x ↦ by
    by_cases hx : 0 ≤ x
    · rw [exponentialPDF_of_nonneg hx, exponentialPDF_of_nonneg hx,
        ← ENNReal.ofReal_prod_of_nonneg (fun _ _ ↦ (Real.exp_pos _).le), ← mul_assoc,
        ← ENNReal.ofReal_mul (mul_nonneg (hr i₀).le (Real.exp_pos _).le),
        ← mul_assoc (ENNReal.ofReal (r i₀) / ENNReal.ofReal (∑ i, r i)),
        ← ENNReal.ofReal_div_of_pos hsum_pos,
        ← ENNReal.ofReal_mul (div_nonneg (hr i₀).le hsum_pos.le)]
      congr 1
      have hsum_split : r i₀ + ∑ j : ι', r j.1 = ∑ i : ι, r i := by
        rw [← Finset.add_sum_erase Finset.univ r (Finset.mem_univ i₀)]
        congr 1; exact (Finset.sum_subtype (Finset.univ.erase i₀)
          (p := fun j ↦ j ≠ i₀) (fun _ ↦ by simp) r).symm
      rw [← Real.exp_sum, Finset.sum_neg_distrib, ← Finset.sum_mul, mul_assoc, ← Real.exp_add,
        show -(r i₀ * x) + -((∑ j : ι', r j.1) * x) = -((∑ i, r i) * x) by rw [← hsum_split]; ring,
        ← mul_assoc, div_mul_cancel₀ _ hsum_pos.ne']
    · simp [exponentialPDF_of_neg (not_le.mp hx)]
  have hm_prod_exp : Measurable (fun x : ℝ ↦
      (∏ j : ι', ENNReal.ofReal (Real.exp (-(r j.1 * x)))) * G x) :=
    (Finset.measurable_prod Finset.univ fun j _ ↦ ENNReal.measurable_ofReal.comp
      ((continuous_neg.comp (continuous_const.mul continuous_id)).rexp.measurable)).mul hG_meas
  have hm_pdf : ∀ a : ℝ, Measurable (exponentialPDF a) :=
    fun a ↦ ENNReal.measurable_ofReal.comp (measurable_exponentialPDFReal a)
  rw [TauCeti.Probability.expMeasure_eq_withDensity,
    lintegral_withDensity_eq_lintegral_mul volume (hm_pdf (r i₀)) hm_prod_exp]
  simp only [Pi.mul_apply]; simp_rw [hpdf_eq, ← Pi.mul_apply (exponentialPDF (∑ i, r i)) G]
  rw [lintegral_const_mul _ ((hm_pdf (∑ i, r i)).mul hG_meas),
    ← lintegral_withDensity_eq_lintegral_mul volume (hm_pdf (∑ i, r i)) hG_meas,
    ← TauCeti.Probability.expMeasure_eq_withDensity]

theorem lintegral_competingExp_prod {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [Nonempty ι]
    {P : Measure Ω} [IsProbabilityMeasure P] {r : ι → ℝ} (hr : ∀ i, 0 < r i)
    {W : ι → Ω → ℝ} (hindep : iIndepFun W P) (hlaw : ∀ i, HasLaw (W i) (expMeasure (r i)) P)
    (i₀ : ι) {α : Type*} [MeasurableSpace α] {Z : Ω → α} (hZ : Measurable Z)
    (hindepZ : IndepFun (fun ω i ↦ W i ω) Z P)
    {f : ℝ → (ι → ℝ) → α → ℝ≥0∞}
    (hf : Measurable (fun p : (ℝ × (ι → ℝ)) × α ↦ f p.1.1 p.1.2 p.2)) :
    ∫⁻ ω in {ω | expArgmin W ω = i₀},
        f (expMin W ω) (fun j ↦ W j ω - expMin W ω) (Z ω) ∂P =
      (ENNReal.ofReal (r i₀) / ENNReal.ofReal (∑ i, r i)) *
        ∫⁻ x, ∫⁻ z, ∫⁻ a, f x z a ∂(P.map Z) ∂(competingExpResidualLaw r i₀)
          ∂(expMeasure (∑ i, r i)) := by
  let _ := Classical.decEq ι
  let W' : ι → Ω → ℝ := fun i ↦ (hlaw i).aemeasurable.mk (W i)
  have hW'_meas : ∀ i, Measurable (W' i) := fun i ↦ (hlaw i).aemeasurable.measurable_mk
  have hW_ae : ∀ i, W i =ᵐ[P] W' i := fun i ↦ (hlaw i).aemeasurable.ae_eq_mk
  have hae_all : ∀ᵐ ω ∂P, ∀ i, W i ω = W' i ω := ae_all_iff.mpr hW_ae
  have hae_min : ∀ᵐ ω ∂P, expMin W ω = expMin W' ω := hae_all.mono fun ω hω ↦ by
    simp only [expMin_apply]; congr 1; funext i; exact hω i
  have hae_arg : {ω | expArgmin W ω = i₀} =ᵐ[P] {ω | expArgmin W' ω = i₀} := by
    filter_upwards [hae_all, hae_min] with ω hω hmin
    have harg : expArgmin W ω = expArgmin W' ω := by
      simp only [expArgmin]; congr 1; exact Fin.find_congr' (fun {k} ↦ by rw [hω, hmin])
    rw [harg]
  rw [Measure.restrict_congr_set hae_arg]
  rw [lintegral_congr_ae (ae_restrict_of_ae (hae_all.and hae_min |>.mono fun ω ⟨hω, hmin⟩ ↦ by
    rw [hmin, show (fun j ↦ W j ω - expMin W' ω) = fun j ↦ W' j ω - expMin W' ω from
      funext fun j ↦ by rw [hω j]]))]
  have hpi_law := ((iIndepFun_congr hW_ae).mp hindep).hasLaw_pi
    (fun i ↦ (hlaw i).congr (hW_ae i).symm)
  have hindZ' : IndepFun (fun ω i ↦ W' i ω) Z P :=
    hindepZ.congr (hae_all.mono fun _ hω ↦ funext hω) Filter.EventuallyEq.rfl
  let Φ : Ω → (ι → ℝ) × α := fun ω ↦ (fun i ↦ W' i ω, Z ω)
  have hm_W' : Measurable (fun ω i ↦ W' i ω) := measurable_pi_iff.mpr hW'_meas
  have hmap_Φ : P.map Φ = (Measure.pi fun i ↦ expMeasure (r i)).prod (P.map Z) := by
    rw [(indepFun_iff_map_prod_eq_prod_map_map hm_W'.aemeasurable hZ.aemeasurable).mp hindZ',
      hpi_law.map_eq]
  let coord : ι → (ι → ℝ) → ℝ := fun j x ↦ x j
  have hm_arg' : MeasurableSet {ω | expArgmin W' ω = i₀} :=
    @measurable_expArgmin _ ι _ ⊤ _ _ W' hW'_meas {i₀} trivial
  have hm_arg_c : MeasurableSet {x : ι → ℝ | expArgmin coord x = i₀} :=
    @measurable_expArgmin _ ι _ ⊤ _ _ coord (fun j ↦ measurable_pi_apply j) {i₀} trivial
  let g : (ι → ℝ) × α → ℝ≥0∞ := {p : (ι → ℝ) × α | expArgmin coord p.1 = i₀}.indicator
    (fun p ↦ f (expMin coord p.1) (fun j ↦ p.1 j - expMin coord p.1) p.2)
  have hm_g : Measurable g := Measurable.indicator (hf.comp (((measurable_expMin
    (fun j ↦ measurable_pi_apply j)).comp measurable_fst).prodMk ((measurable_pi_iff.mpr fun j ↦
      (measurable_pi_apply j).sub (measurable_expMin (fun j ↦ measurable_pi_apply j))).comp
        measurable_fst) |>.prodMk measurable_snd)) (hm_arg_c.preimage measurable_fst)
  rw [show (∫⁻ ω in {ω | expArgmin W' ω = i₀},
      f (expMin W' ω) (fun j ↦ W' j ω - expMin W' ω) (Z ω) ∂P) = ∫⁻ ω : Ω, g (Φ ω) ∂P by
    rw [← lintegral_indicator hm_arg']; exact lintegral_congr_ae (ae_of_all P fun _ ↦ rfl),
    ← lintegral_map hm_g (hm_W'.prodMk hZ), hmap_Φ]
  have : IsProbabilityMeasure (P.map Z) :=
    (Measure.isProbabilityMeasure_map_iff hZ.aemeasurable).mpr inferInstance
  have := fun i : ι ↦ isProbabilityMeasure_expMeasure (hr i)
  rw [lintegral_prod _ hm_g.aemeasurable]
  let F : ℝ → (ι → ℝ) → ℝ≥0∞ := fun x z ↦ ∫⁻ a, f x z a ∂(P.map Z)
  rw [show (∫⁻ x : ι → ℝ, ∫⁻ a : α, g (x, a) ∂(P.map Z) ∂(Measure.pi fun i ↦ expMeasure (r i))) =
      ∫⁻ x in {x : ι → ℝ | expArgmin coord x = i₀},
        F (expMin coord x) (fun j ↦ x j - expMin coord x) ∂(Measure.pi fun i ↦ expMeasure (r i)) by
    rw [← lintegral_indicator hm_arg_c]
    refine lintegral_congr_ae (ae_of_all _ fun x ↦ ?_)
    simp only [g, F, Set.indicator_apply, Set.mem_ofPred_eq]; split_ifs <;> simp]
  exact lintegral_competingExp_pi hr i₀ hf.lintegral_prod_right'

private theorem lintegral_competingExp {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [Nonempty ι]
    {P : Measure Ω} [IsProbabilityMeasure P] {r : ι → ℝ} (hr : ∀ i, 0 < r i)
    {W : ι → Ω → ℝ} (hindep : iIndepFun W P) (hlaw : ∀ i, HasLaw (W i) (expMeasure (r i)) P)
    (i₀ : ι) {f : ℝ → (ι → ℝ) → ℝ≥0∞} (hf : Measurable (Function.uncurry f)) :
    ∫⁻ ω in {ω | expArgmin W ω = i₀}, f (expMin W ω) (fun j ↦ W j ω - expMin W ω) ∂P =
      (ENNReal.ofReal (r i₀) / ENNReal.ofReal (∑ i, r i)) *
        ∫⁻ x, ∫⁻ z, f x z ∂(competingExpResidualLaw r i₀) ∂(expMeasure (∑ i, r i)) := by
  let _ : MeasurableSpace Unit := ⊤
  let Z : Ω → Unit := fun _ ↦ ()
  have hZ : Measurable Z := measurable_const
  have : IsProbabilityMeasure (P.map Z) :=
    (Measure.isProbabilityMeasure_map_iff hZ.aemeasurable).mpr inferInstance
  have hres := lintegral_competingExp_prod hr hindep hlaw i₀ hZ (indepFun_const_right _ ())
    (f := fun x z (_ : Unit) ↦ f x z) (hf.comp measurable_fst)
  simpa only [lintegral_const, measure_univ, mul_one] using hres

end LIntegralCompeting

/-! ### 5. Choice Probabilities and Exponential Minimum Law -/

section Marginals

private theorem measure_expArgmin_eq {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [Nonempty ι]
    {P : Measure Ω} [IsProbabilityMeasure P] {r : ι → ℝ} (hr : ∀ i, 0 < r i)
    {W : ι → Ω → ℝ} (hindep : iIndepFun W P) (hlaw : ∀ i, HasLaw (W i) (expMeasure (r i)) P)
    (i₀ : ι) : P {ω | expArgmin W ω = i₀} = ENNReal.ofReal (r i₀) / ENNReal.ofReal (∑ i, r i) := by
  have : IsProbabilityMeasure (expMeasure (∑ i, r i)) :=
    isProbabilityMeasure_expMeasure (Finset.sum_pos (fun i _ ↦ hr i) Finset.univ_nonempty)
  have : IsProbabilityMeasure (competingExpResidualLaw r i₀) :=
    isProbabilityMeasure_competingExpResidualLaw hr i₀
  have hlin := lintegral_competingExp hr hindep hlaw i₀ (f := fun _ _ ↦ (1 : ℝ≥0∞)) measurable_const
  rw [setLIntegral_one] at hlin; simpa only [lintegral_const, measure_univ, mul_one] using hlin

theorem measureReal_expArgmin_eq {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [Nonempty ι]
    {P : Measure Ω} [IsProbabilityMeasure P] {r : ι → ℝ} (hr : ∀ i, 0 < r i)
    {W : ι → Ω → ℝ} (hindep : iIndepFun W P) (hlaw : ∀ i, HasLaw (W i) (expMeasure (r i)) P)
    (i₀ : ι) : P.real {ω | expArgmin W ω = i₀} = r i₀ / ∑ i, r i := by
  have hsum_pos : 0 < ∑ i : ι, r i := Finset.sum_pos (fun i _ ↦ hr i) Finset.univ_nonempty
  rw [measureReal_def, measure_expArgmin_eq hr hindep hlaw i₀, ENNReal.toReal_div,
    ENNReal.toReal_ofReal (hr i₀).le, ENNReal.toReal_ofReal hsum_pos.le]

theorem hasLaw_expMin {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [Nonempty ι]
    {P : Measure Ω} [IsProbabilityMeasure P] {r : ι → ℝ} (hr : ∀ i, 0 < r i)
    {W : ι → Ω → ℝ} (hindep : iIndepFun W P) (hlaw : ∀ i, HasLaw (W i) (expMeasure (r i)) P) :
    HasLaw (expMin W) (expMeasure (∑ i, r i)) P := by
  have hmin_meas : Measurable (expMin fun i ↦ (hlaw i).aemeasurable.mk (W i)) :=
    measurable_expMin fun i ↦ (hlaw i).aemeasurable.measurable_mk
  have hae_min : expMin W =ᵐ[P] expMin fun i ↦ (hlaw i).aemeasurable.mk (W i) := by
    filter_upwards [ae_all_iff.mpr fun i ↦ (hlaw i).aemeasurable.ae_eq_mk] with ω hω
    simp only [expMin_apply]; congr 1; funext i; exact hω i
  have hae : AEMeasurable (expMin W) P := hmin_meas.aemeasurable.congr hae_min.symm
  have hsum_pos : 0 < ∑ i : ι, r i := Finset.sum_pos (fun i _ ↦ hr i) Finset.univ_nonempty
  have : IsProbabilityMeasure (expMeasure (∑ i, r i)) := isProbabilityMeasure_expMeasure hsum_pos
  have : IsProbabilityMeasure (P.map (expMin W)) :=
    (Measure.isProbabilityMeasure_map_iff hae).mpr inferInstance
  have := fun i : ι ↦ isProbabilityMeasure_expMeasure (hr i)
  refine ⟨hae, Measure.eq_of_cdf (P.map (expMin W)) (expMeasure (∑ i, r i)) ?_⟩
  ext x; rw [expMin_def, TauCeti.Probability.cdf_min_indep hindep hlaw x,
    cdf_expMeasure_eq hsum_pos x]
  by_cases hx : 0 ≤ x
  · have hcdf : ∀ i, 1 - cdf (expMeasure (r i)) x = Real.exp (-(r i * x)) := fun i ↦ by
      rw [cdf_expMeasure_eq (hr i) x]; split_ifs; ring
    rw [ite_eq_left hx]; simp_rw [hcdf]; rw [← Real.exp_sum, Finset.sum_neg_distrib,
      ← Finset.sum_mul]
  · have hcdf : ∀ i, 1 - cdf (expMeasure (r i)) x = 1 := fun i ↦ by
      rw [cdf_expMeasure_eq (hr i) x]; split_ifs; ring
    rw [ite_eq_right hx]; simp_rw [hcdf, Finset.prod_const_one, sub_self]

end Marginals

end Papers.arxiv_2501_13086
