module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Edelman, "Worst-case Nonparametric
   Bounds for the Student T-statistic", arXiv:2508.13226, https://arxiv.org/abs/2508.13226.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_13226.StudentT
public import Papers.arxiv_2508_13226.TailBounds
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Probability.Independence.Basic

/-!
# Continuous Counterexample to Edelman's Section 3 Claim

Explicit probability space `(Ω, P)` and independent, symmetric, continuous (atomless) random
variables `X : Fin 10 → Ω → ℝ` refuting Edelman's Section 3 continuous-variable claim
(`arXiv:2508.13226v4`, `lines 170–176`), proved under standard Lean axioms:

- `contCounterexampleBaseMeasure`: uniform probability measure on `(-1, 1) ⊆ ℝ`
  (`IsProbabilityMeasure` and `NullSingletonClass`).
- `contCounterexampleCoordMeasure`: product of uniform `Bool` measure and
  `contCounterexampleBaseMeasure` on `Bool × ℝ`.
- `contCounterexampleMeasure`: `10`-fold product measure on `Fin 10 → Bool × ℝ`.
- `contCounterexampleRV`: `X_i(ω) = rademacherSign (ω i).1 * (c_i + (1 / 1000) * (ω i).2)` with
  `c_0 = 5` and `c_1 = ... = c_9 = 4`.
- Proofs that `X_0, …, X_9` are independent (`iIndepFun_contCounterexampleRV`), measurable
  (`aemeasurable_contCounterexampleRV`), symmetric (`isNegInvariant_map_contCounterexampleRV`),
  atomless (`noAtoms_map_contCounterexampleRV`), almost surely not all zero
  (`ae_nonzero_contCounterexampleRV`), have zero atom mass at `507 / 200`
  (`contCounterexample_selfStandardisedSum_atom_zero`), and satisfy
  `ℙ(S > 507/200) = ℙ(S ≥ 507/200) = 5/512 > 1/128`
  (`section3_continuous_indep_symm_counterexample`, `section3_continuous_studentT_counterexample`).

## Source correspondence

- `arXiv-2508.13226v4_WITH_FIGS.tex` (`arXiv:2508.13226v4`):
  - Section 3 (`lines 170–176`): `contCounterexampleBaseMeasure`,
    `contCounterexampleCoordMeasure`, `contCounterexampleMeasure`, `contCounterexampleRV`,
    `section3_continuous_indep_symm_counterexample`, `section3_continuous_studentT_counterexample`.
-/

public section

open MeasureTheory ProbabilityTheory Finset
open scoped BigOperators ENNReal NNReal Pointwise

namespace Papers.arxiv_2508_13226

/-! ### Continuous Counterexample Construction and Marginal Properties -/

section ContinuousConstruction

/-- Uniform probability measure `(1 / 2) • volume.restrict (Ioo (-1) 1)` on `ℝ`. -/
@[expose] noncomputable def contCounterexampleBaseMeasure : Measure ℝ :=
  (1 / 2 : ℝ≥0∞) • volume.restrict (Set.Ioo (-1 : ℝ) 1)

/-- Unfolding formula for `contCounterexampleBaseMeasure`. -/
theorem contCounterexampleBaseMeasure_def :
    contCounterexampleBaseMeasure = (1 / 2 : ℝ≥0∞) • volume.restrict (Set.Ioo (-1 : ℝ) 1) :=
  rfl

/-- `contCounterexampleBaseMeasure` is a probability measure. -/
theorem isProbabilityMeasure_contCounterexampleBaseMeasure :
    IsProbabilityMeasure contCounterexampleBaseMeasure := by
  refine ⟨?_⟩
  rw [contCounterexampleBaseMeasure_def, smul_apply, Measure.restrict_apply_univ,
    Real.volume_Ioo]
  norm_num
  exact ENNReal.inv_mul_cancel two_ne_zero (by simp)

/-- `contCounterexampleBaseMeasure` is atomless (`NullSingletonClass`). -/
theorem noAtoms_contCounterexampleBaseMeasure :
    NullSingletonClass contCounterexampleBaseMeasure := by
  refine ⟨fun x ↦ ?_⟩
  rw [contCounterexampleBaseMeasure_def, smul_apply,
    Measure.restrict_apply (MeasurableSet.singleton x)]
  have hzero : volume ({x} ∩ Set.Ioo (-1 : ℝ) 1) = 0 :=
    measure_mono_null Set.inter_subset_left (measure_singleton x)
  simp [hzero]

private lemma isProbabilityMeasure_uniformBool :
    IsProbabilityMeasure (Measure.uniformOfFinset (Finset.univ : Finset Bool)) := by
  refine ⟨?_⟩
  rw [Measure.uniformOfFinset_apply]
  simp [ENNReal.div_self]

attribute [local instance]
  isProbabilityMeasure_contCounterexampleBaseMeasure
  noAtoms_contCounterexampleBaseMeasure
  isProbabilityMeasure_uniformBool

/-- Single-coordinate measure `(Measure.uniformOfFinset (Finset.univ : Finset Bool)).prod
contCounterexampleBaseMeasure` on `Bool × ℝ`. -/
@[expose] noncomputable def contCounterexampleCoordMeasure : Measure (Bool × ℝ) :=
  (Measure.uniformOfFinset (Finset.univ : Finset Bool)).prod contCounterexampleBaseMeasure

/-- Unfolding formula for `contCounterexampleCoordMeasure`. -/
theorem contCounterexampleCoordMeasure_def :
    contCounterexampleCoordMeasure =
      (Measure.uniformOfFinset (Finset.univ : Finset Bool)).prod
        contCounterexampleBaseMeasure :=
  rfl

/-- `contCounterexampleCoordMeasure` is a probability measure. -/
theorem isProbabilityMeasure_contCounterexampleCoordMeasure :
    IsProbabilityMeasure contCounterexampleCoordMeasure := by
  rw [contCounterexampleCoordMeasure_def]
  infer_instance

attribute [local instance] isProbabilityMeasure_contCounterexampleCoordMeasure

/-- `10`-dimensional product probability measure on `Fin 10 → Bool × ℝ`. -/
@[expose] noncomputable def contCounterexampleMeasure : Measure (Fin 10 → Bool × ℝ) :=
  Measure.pi (fun _ : Fin 10 ↦ contCounterexampleCoordMeasure)

/-- Unfolding formula for `contCounterexampleMeasure`. -/
theorem contCounterexampleMeasure_def :
    contCounterexampleMeasure = Measure.pi (fun _ : Fin 10 ↦ contCounterexampleCoordMeasure) :=
  rfl

/-- `contCounterexampleMeasure` is a probability measure. -/
theorem isProbabilityMeasure_contCounterexampleMeasure :
    IsProbabilityMeasure contCounterexampleMeasure := by
  rw [contCounterexampleMeasure_def]
  infer_instance

attribute [local instance] isProbabilityMeasure_contCounterexampleMeasure

/-- Continuous, symmetric, independent coordinate random variables
`X_i(ω) = rademacherSign (ω i).1 * (c_i + (1 / 1000) * (ω i).2)` on `Fin 10 → Bool × ℝ`. -/
@[expose] noncomputable def contCounterexampleRV (i : Fin 10) (ω : Fin 10 → Bool × ℝ) : ℝ :=
  rademacherSign (ω i).1 * ((if i = 0 then (5 : ℝ) else 4) + (1 / 1000 : ℝ) * (ω i).2)

/-- Unfolding formula for `contCounterexampleRV`. -/
theorem contCounterexampleRV_def (i : Fin 10) (ω : Fin 10 → Bool × ℝ) :
    contCounterexampleRV i ω =
      rademacherSign (ω i).1 * ((if i = 0 then (5 : ℝ) else 4) + (1 / 1000 : ℝ) * (ω i).2) :=
  rfl

/-- Coordinate evaluation for `contCounterexampleRV`. -/
@[simp, grind =]
theorem contCounterexampleRV_apply (i : Fin 10) (ω : Fin 10 → Bool × ℝ) :
    contCounterexampleRV i ω =
      rademacherSign (ω i).1 * ((if i = 0 then (5 : ℝ) else 4) + (1 / 1000 : ℝ) * (ω i).2) :=
  rfl

private noncomputable def affineMag (i : Fin 10) (u : ℝ) : ℝ :=
  (if i = 0 then (5 : ℝ) else 4) + (1 / 1000 : ℝ) * u

private noncomputable def coordVal (i : Fin 10) (p : Bool × ℝ) : ℝ :=
  rademacherSign p.1 * affineMag i p.2

private lemma measurable_coordVal (i : Fin 10) : Measurable (coordVal i) := by
  have hm : Measurable (affineMag i) := by unfold affineMag; fun_prop
  exact (Measurable.of_discrete.comp measurable_fst).mul (hm.comp measurable_snd)

/-- The random variables `contCounterexampleRV 0, …, contCounterexampleRV 9` are mutually
independent under `contCounterexampleMeasure`. -/
theorem iIndepFun_contCounterexampleRV :
    iIndepFun contCounterexampleRV contCounterexampleMeasure := by
  rw [contCounterexampleMeasure_def]
  exact iIndepFun_pi (fun i ↦ (measurable_coordVal i).aemeasurable)

/-- Each coordinate `contCounterexampleRV i` is `AEMeasurable` under
`contCounterexampleMeasure`. -/
theorem aemeasurable_contCounterexampleRV (i : Fin 10) :
    AEMeasurable (contCounterexampleRV i) contCounterexampleMeasure :=
  ((measurable_coordVal i).comp (measurable_pi_apply i)).aemeasurable

private lemma map_contCounterexampleRV_apply (i : Fin 10) {s : Set ℝ} (hs : MeasurableSet s) :
    (contCounterexampleMeasure.map (contCounterexampleRV i)) s =
      contCounterexampleBaseMeasure {u : ℝ | affineMag i u ∈ s} * (2 : ℝ≥0∞)⁻¹ +
        contCounterexampleBaseMeasure {u : ℝ | -(affineMag i u) ∈ s} * (2 : ℝ≥0∞)⁻¹ := by
  have hcomp : contCounterexampleRV i = coordVal i ∘ Function.eval i := rfl
  have heval : contCounterexampleMeasure.map (Function.eval i) =
      contCounterexampleCoordMeasure := by
    rw [contCounterexampleMeasure_def]
    exact (measurePreserving_eval (μ := fun _ : Fin 10 ↦ contCounterexampleCoordMeasure) i).map_eq
  rw [hcomp, ← Measure.map_map (measurable_coordVal i) (measurable_pi_apply i), heval,
    contCounterexampleCoordMeasure_def, Measure.map_apply (measurable_coordVal i) hs,
    Measure.prod_apply ((measurable_coordVal i) hs), lintegral_fintype, Fintype.sum_bool]
  have hpmf : ∀ b : Bool,
      Measure.uniformOfFinset (Finset.univ : Finset Bool) {b} = (2 : ℝ≥0∞)⁻¹ := fun b ↦ by
    rw [Measure.uniformOfFinset_apply_singleton_of_mem (Finset.mem_univ b)]
    simp
  have htrue : Prod.mk true ⁻¹' (coordVal i ⁻¹' s) = {u : ℝ | affineMag i u ∈ s} := by
    ext u; simp [coordVal]
  have hfalse : Prod.mk false ⁻¹' (coordVal i ⁻¹' s) = {u : ℝ | -(affineMag i u) ∈ s} := by
    ext u; simp [coordVal]
  rw [hpmf true, hpmf false, htrue, hfalse]

/-- Each marginal distribution `contCounterexampleMeasure.map (contCounterexampleRV i)` is
symmetric (`IsNegInvariant`). -/
theorem isNegInvariant_map_contCounterexampleRV (i : Fin 10) :
    (contCounterexampleMeasure.map (contCounterexampleRV i)).IsNegInvariant := by
  refine ⟨Measure.ext fun s hs ↦ ?_⟩
  rw [Measure.neg_apply, map_contCounterexampleRV_apply i hs.neg,
    map_contCounterexampleRV_apply i hs]
  have h1 : {u : ℝ | affineMag i u ∈ -s} = {u : ℝ | -(affineMag i u) ∈ s} := by ext u; simp
  have h2 : {u : ℝ | -(affineMag i u) ∈ -s} = {u : ℝ | affineMag i u ∈ s} := by ext u; simp
  rw [h1, h2, add_comm]

/-- Each marginal distribution `contCounterexampleMeasure.map (contCounterexampleRV i)` is
continuous / atomless (`NullSingletonClass`). -/
theorem noAtoms_map_contCounterexampleRV (i : Fin 10) :
    NullSingletonClass (contCounterexampleMeasure.map (contCounterexampleRV i)) := by
  refine ⟨fun x ↦ ?_⟩
  rw [map_contCounterexampleRV_apply i (MeasurableSet.singleton x)]
  have hsub1 : Set.Subsingleton {u : ℝ | affineMag i u = x} := fun u₁ hu₁ u₂ hu₂ ↦ by
    simp only [Set.mem_ofPred_eq, affineMag] at hu₁ hu₂; linarith
  have hsub2 : Set.Subsingleton {u : ℝ | -(affineMag i u) = x} := fun u₁ hu₁ u₂ hu₂ ↦ by
    simp only [Set.mem_ofPred_eq, affineMag] at hu₁ hu₂; linarith
  have hz1 : contCounterexampleBaseMeasure {u : ℝ | affineMag i u ∈ ({x} : Set ℝ)} = 0 := by
    simpa using hsub1.measure_zero contCounterexampleBaseMeasure
  have hz2 : contCounterexampleBaseMeasure {u : ℝ | -(affineMag i u) ∈ ({x} : Set ℝ)} = 0 := by
    simpa using hsub2.measure_zero contCounterexampleBaseMeasure
  rw [hz1, hz2]; simp

private lemma ae_snd_mem_Ioo :
    ∀ᵐ ω ∂contCounterexampleMeasure, ∀ i : Fin 10, (ω i).2 ∈ Set.Ioo (-1 : ℝ) 1 := by
  rw [ae_all_iff]
  intro i
  rw [ae_iff]
  have hpre : {ω : Fin 10 → Bool × ℝ | ¬ (ω i).2 ∈ Set.Ioo (-1 : ℝ) 1} =
      Function.eval i ⁻¹' (Set.univ ×ˢ (Set.Ioo (-1 : ℝ) 1)ᶜ) := by
    ext ω; simp
  rw [hpre, contCounterexampleMeasure_def]
  refine Measure.pi_eval_preimage_null
    (μ := fun _ : Fin 10 ↦ contCounterexampleCoordMeasure) (i := i) ?_
  rw [contCounterexampleCoordMeasure_def, Measure.prod_prod]
  have hbase : contCounterexampleBaseMeasure (Set.Ioo (-1 : ℝ) 1)ᶜ = 0 := by
    rw [contCounterexampleBaseMeasure_def, smul_apply,
      Measure.restrict_apply measurableSet_Ioo.compl]
    simp
  simp [hbase]

/-- Almost surely under `contCounterexampleMeasure`, not all coordinates `contCounterexampleRV i ω`
are zero. -/
theorem ae_nonzero_contCounterexampleRV :
    ∀ᵐ ω ∂contCounterexampleMeasure, ∃ i : Fin 10, contCounterexampleRV i ω ≠ 0 := by
  filter_upwards [ae_snd_mem_Ioo] with ω hω
  refine ⟨0, ?_⟩
  obtain ⟨hlo, _⟩ := hω 0
  rw [contCounterexampleRV_apply]
  cases (ω 0).1 <;> simp <;> linarith

end ContinuousConstruction

/-! ### Perturbed Self-Standardised Sum Dichotomy and Exact Tail Evaluation -/

section PerturbedSumAndTails

private def tailSet10 : Finset (Fin 10) := Finset.univ.erase 0

private lemma card_tailSet10 : tailSet10.card = 9 := by decide

private def tailTrue10 (b : Fin 10 → Bool) : Finset (Fin 10) :=
  tailSet10.filter (fun i ↦ b i = true)

private lemma tailTrue10_le_nine (b : Fin 10 → Bool) : (tailTrue10 b).card ≤ 9 :=
  (Finset.card_filter_le _ _).trans_eq card_tailSet10

private lemma affineMag_pos {i : Fin 10} {u : ℝ} (hu : u ∈ Set.Ioo (-1 : ℝ) 1) :
    0 < affineMag i u := by
  obtain ⟨hlo, _⟩ := hu; unfold affineMag; split_ifs <;> linarith

private lemma affineMag_zero_bounds {u : ℝ} (hu : u ∈ Set.Ioo (-1 : ℝ) 1) :
    4999 / 1000 < affineMag 0 u ∧ affineMag 0 u < 5001 / 1000 := by
  obtain ⟨hlo, hhi⟩ := hu; unfold affineMag; simp only [↓reduceIte]; constructor <;> linarith

private lemma affineMag_succ_bounds {i : Fin 10} (hi : i ≠ 0) {u : ℝ}
    (hu : u ∈ Set.Ioo (-1 : ℝ) 1) :
    3999 / 1000 < affineMag i u ∧ affineMag i u < 4001 / 1000 := by
  obtain ⟨hlo, hhi⟩ := hu; unfold affineMag; simp only [hi, ↓reduceIte]; constructor <;> linarith

private lemma perturbed_sum_bounds (b : Fin 10 → Bool) {u : Fin 10 → ℝ}
    (hu : ∀ i : Fin 10, u i ∈ Set.Ioo (-1 : ℝ) 1) :
    let x : Fin 10 → ℝ := fun i ↦ rademacherSign (b i) * affineMag i (u i)
    let m : ℕ := (tailTrue10 b).card
    (16891801 / 100000 : ℝ) < ∑ i, x i ^ 2 ∧
      ∑ i, x i ^ 2 < (16908201 / 100000 : ℝ) ∧
      rademacherSign (b 0) * affineMag 0 (u 0) + (8 * (m : ℝ) - 36009 / 1000) ≤ ∑ i, x i ∧
      ∑ i, x i ≤ rademacherSign (b 0) * affineMag 0 (u 0) + (8 * (m : ℝ) - 35991 / 1000) := by
  intro x m
  have hx_sq : ∀ i : Fin 10, x i ^ 2 = affineMag i (u i) ^ 2 := fun i ↦ by
    dsimp [x]; cases b i <;> simp
  have hB_split : ∑ i : Fin 10, x i ^ 2 =
      affineMag 0 (u 0) ^ 2 + ∑ i ∈ tailSet10, affineMag i (u i) ^ 2 := by
    simp_rw [hx_sq]
    exact (Finset.add_sum_erase Finset.univ (fun i ↦ affineMag i (u i) ^ 2)
      (Finset.mem_univ 0)).symm
  have h0_sq_lo : (4999 / 1000 : ℝ) ^ 2 < affineMag 0 (u 0) ^ 2 := by
    have h0 := (affineMag_zero_bounds (hu 0)).1; nlinarith
  have h0_sq_hi : affineMag 0 (u 0) ^ 2 < (5001 / 1000 : ℝ) ^ 2 := by
    have h0 := (affineMag_zero_bounds (hu 0)).2
    have hpos : 0 < affineMag 0 (u 0) := affineMag_pos (hu 0)
    nlinarith
  have htail_sq_lo : (9 : ℝ) * (3999 / 1000 : ℝ) ^ 2 ≤
      ∑ i ∈ tailSet10, affineMag i (u i) ^ 2 := by
    calc (9 : ℝ) * (3999 / 1000 : ℝ) ^ 2
        = ∑ _i ∈ tailSet10, (3999 / 1000 : ℝ) ^ 2 := by
            rw [Finset.sum_const, card_tailSet10, nsmul_eq_mul]; norm_num
      _ ≤ ∑ i ∈ tailSet10, affineMag i (u i) ^ 2 := Finset.sum_le_sum fun i hi ↦ by
            have := (affineMag_succ_bounds (Finset.mem_erase.mp hi).1 (hu i)).1; nlinarith
  have htail_sq_hi : ∑ i ∈ tailSet10, affineMag i (u i) ^ 2 ≤
      (9 : ℝ) * (4001 / 1000 : ℝ) ^ 2 := by
    calc ∑ i ∈ tailSet10, affineMag i (u i) ^ 2
        ≤ ∑ _i ∈ tailSet10, (4001 / 1000 : ℝ) ^ 2 := Finset.sum_le_sum fun i hi ↦ by
            have hi_hi := (affineMag_succ_bounds (Finset.mem_erase.mp hi).1 (hu i)).2
            have hpos := affineMag_pos (i := i) (hu i); nlinarith
      _ = (9 : ℝ) * (4001 / 1000 : ℝ) ^ 2 := by
            rw [Finset.sum_const, card_tailSet10, nsmul_eq_mul]; norm_num
  have hA_split : ∑ i : Fin 10, x i =
      rademacherSign (b 0) * affineMag 0 (u 0) + ∑ i ∈ tailSet10, x i :=
    (Finset.add_sum_erase Finset.univ x (Finset.mem_univ 0)).symm
  let tailFalse := tailSet10.filter (fun i ↦ ¬ b i = true)
  have hdisj : Disjoint (tailTrue10 b) tailFalse :=
    Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2 h1
  have hunion : tailTrue10 b ∪ tailFalse = tailSet10 := by
    ext i; simp only [tailTrue10, tailFalse, Finset.mem_union, Finset.mem_filter]; tauto
  have hcard_sum : m + tailFalse.card = 9 := by
    have h := Finset.card_union_of_disjoint hdisj
    rw [hunion, card_tailSet10] at h; exact h.symm
  have hcard_false : (tailFalse.card : ℝ) = 9 - (m : ℝ) := by
    have hm_le : m ≤ 9 := tailTrue10_le_nine b
    rw [show tailFalse.card = 9 - m by omega, Nat.cast_sub hm_le]; norm_num
  have hsum_tail : ∑ i ∈ tailSet10, x i =
      ∑ i ∈ tailTrue10 b, affineMag i (u i) - ∑ i ∈ tailFalse, affineMag i (u i) := by
    rw [← hunion, Finset.sum_union hdisj, sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1
    · refine Finset.sum_congr rfl fun i hi ↦ ?_
      simp [x, (Finset.mem_filter.mp hi).2]
    · refine Finset.sum_congr rfl fun i hi ↦ ?_
      simp [x, Bool.eq_false_iff.mpr (Finset.mem_filter.mp hi).2]
  have htrue_lo : (m : ℝ) * (3999 / 1000 : ℝ) ≤ ∑ i ∈ tailTrue10 b, affineMag i (u i) := by
    calc (m : ℝ) * (3999 / 1000 : ℝ)
        = ∑ _i ∈ tailTrue10 b, (3999 / 1000 : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ i ∈ tailTrue10 b, affineMag i (u i) := Finset.sum_le_sum fun i hi ↦
          (affineMag_succ_bounds (Finset.mem_erase.mp (Finset.mem_filter.mp hi).1).1 (hu i)).1.le
  have htrue_hi : ∑ i ∈ tailTrue10 b, affineMag i (u i) ≤ (m : ℝ) * (4001 / 1000 : ℝ) := by
    calc ∑ i ∈ tailTrue10 b, affineMag i (u i)
        ≤ ∑ _i ∈ tailTrue10 b, (4001 / 1000 : ℝ) := Finset.sum_le_sum fun i hi ↦
          (affineMag_succ_bounds (Finset.mem_erase.mp (Finset.mem_filter.mp hi).1).1 (hu i)).2.le
      _ = (m : ℝ) * (4001 / 1000 : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
  have hfalse_lo : (9 - (m : ℝ)) * (3999 / 1000 : ℝ) ≤ ∑ i ∈ tailFalse, affineMag i (u i) := by
    calc (9 - (m : ℝ)) * (3999 / 1000 : ℝ)
        = ∑ _i ∈ tailFalse, (3999 / 1000 : ℝ) := by
            rw [Finset.sum_const, nsmul_eq_mul, hcard_false]
      _ ≤ ∑ i ∈ tailFalse, affineMag i (u i) := Finset.sum_le_sum fun i hi ↦
          (affineMag_succ_bounds (Finset.mem_erase.mp (Finset.mem_filter.mp hi).1).1 (hu i)).1.le
  have hfalse_hi : ∑ i ∈ tailFalse, affineMag i (u i) ≤ (9 - (m : ℝ)) * (4001 / 1000 : ℝ) := by
    calc ∑ i ∈ tailFalse, affineMag i (u i)
        ≤ ∑ _i ∈ tailFalse, (4001 / 1000 : ℝ) := Finset.sum_le_sum fun i hi ↦
          (affineMag_succ_bounds (Finset.mem_erase.mp (Finset.mem_filter.mp hi).1).1 (hu i)).2.le
      _ = (9 - (m : ℝ)) * (4001 / 1000 : ℝ) := by
            rw [Finset.sum_const, nsmul_eq_mul, hcard_false]
  refine ⟨by rw [hB_split]; linarith, by rw [hB_split]; linarith,
    by rw [hA_split, hsum_tail]; linarith, by rw [hA_split, hsum_tail]; linarith⟩

private lemma perturbed_sum_dichotomy (b : Fin 10 → Bool) {u : Fin 10 → ℝ}
    (hu : ∀ i : Fin 10, u i ∈ Set.Ioo (-1 : ℝ) 1) :
    let x : Fin 10 → ℝ := fun i ↦ rademacherSign (b i) * affineMag i (u i)
    (∑ i, x i) ^ 2 < 10 * ∑ i, x i ^ 2 ∧
      ((b 0 = true ∧ 8 ≤ (tailTrue10 b).card) →
        (507 / 200 : ℝ) < selfStandardisedSum x) ∧
      (¬ (b 0 = true ∧ 8 ≤ (tailTrue10 b).card) →
        selfStandardisedSum x < (507 / 200 : ℝ)) := by
  intro x
  obtain ⟨hB_lo, hB_hi, hA_lo, hA_hi⟩ := perturbed_sum_bounds b hu
  have hB_pos : 0 < ∑ i, x i ^ 2 := lt_trans (by norm_num) hB_lo
  have hsqB_pos : 0 < Real.sqrt (∑ i, x i ^ 2) := Real.sqrt_pos.mpr hB_pos
  have h0_bounds := affineMag_zero_bounds (hu 0)
  have hm_le : ((tailTrue10 b).card : ℝ) ≤ 9 := by exact_mod_cast tailTrue10_le_nine b
  have hm_nn : (0 : ℝ) ≤ ((tailTrue10 b).card : ℝ) := Nat.cast_nonneg _
  have hA_abs_hi : ∑ i, x i < 4101 / 100 := by
    have hhead : rademacherSign (b 0) * affineMag 0 (u 0) < 5001 / 1000 := by
      cases b 0 <;> simp <;> linarith
    linarith
  have hA_abs_lo : -4101 / 100 < ∑ i, x i := by
    have hhead : -5001 / 1000 < rademacherSign (b 0) * affineMag 0 (u 0) := by
      cases b 0 <;> simp <;> linarith
    linarith
  have hvar : (∑ i, x i) ^ 2 < 10 * ∑ i, x i ^ 2 := by
    have hAsq : (∑ i, x i) ^ 2 < (4101 / 100 : ℝ) ^ 2 := by nlinarith
    linarith
  refine ⟨hvar, ?_, ?_⟩
  · rintro ⟨hb0, hm8⟩
    have hm8R : (8 : ℝ) ≤ ((tailTrue10 b).card : ℝ) := by exact_mod_cast hm8
    have hhead : 4999 / 1000 < rademacherSign (b 0) * affineMag 0 (u 0) := by
      simp [hb0, h0_bounds.1]
    have hA_pos : 3299 / 100 < ∑ i, x i := by linarith
    rw [selfStandardisedSum_def, lt_div_iff₀ hsqB_pos]
    have hsq_lt : ((507 / 200 : ℝ) * Real.sqrt (∑ i, x i ^ 2)) ^ 2 < (∑ i, x i) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hB_pos.le]
      have h1 : (507 / 200 : ℝ) ^ 2 * ∑ i, x i ^ 2 <
          (507 / 200 : ℝ) ^ 2 * (16908201 / 100000) := by nlinarith
      have h2 : (3299 / 100 : ℝ) ^ 2 < (∑ i, x i) ^ 2 := by nlinarith
      linarith
    nlinarith
  · intro hnot
    have hA_lt : ∑ i, x i < 3101 / 100 := by
      cases hb0 : b 0
      · have hhead : rademacherSign (b 0) * affineMag 0 (u 0) < -4999 / 1000 := by
          simp [hb0]; linarith [h0_bounds.1]
        linarith
      · have hm7 : (tailTrue10 b).card ≤ 7 := by by_contra h; exact hnot ⟨hb0, by omega⟩
        have hm7R : ((tailTrue10 b).card : ℝ) ≤ 7 := by exact_mod_cast hm7
        have hhead : rademacherSign (b 0) * affineMag 0 (u 0) < 5001 / 1000 := by
          simp [hb0, h0_bounds.2]
        linarith
    rw [selfStandardisedSum_def, div_lt_iff₀ hsqB_pos]
    rcases le_or_gt (∑ i, x i) 0 with hle0 | hgt0
    · exact lt_of_le_of_lt hle0 (mul_pos (by norm_num) hsqB_pos)
    · have hsq_lt : (∑ i, x i) ^ 2 < ((507 / 200 : ℝ) * Real.sqrt (∑ i, x i ^ 2)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hB_pos.le]
        have h1 : (∑ i, x i) ^ 2 < (3101 / 100 : ℝ) ^ 2 := by nlinarith
        have h2 : (507 / 200 : ℝ) ^ 2 * (16891801 / 100000) <
            (507 / 200 : ℝ) ^ 2 * ∑ i, x i ^ 2 := by nlinarith
        linarith
      nlinarith

private lemma card_tailTrue10_exceedance :
    ((Finset.univ : Finset (Fin 10 → Bool)).filter
      (fun b ↦ b 0 = true ∧ 8 ≤ (tailTrue10 b).card)).card = 10 := by
  let S := (Finset.univ : Finset (Fin 10 → Bool)).filter
    (fun b ↦ b 0 = true ∧ 8 ≤ (tailTrue10 b).card)
  let allTrue : Fin 10 → Bool := fun _ ↦ true
  let flipAt : Fin 10 → (Fin 10 → Bool) := fun j i ↦ decide (i ≠ j)
  have hS_eq : S = insert allTrue (tailSet10.image flipAt) := by
    ext b
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_image]
    constructor
    · rintro ⟨hb0, hm8⟩
      let tailFalse := tailSet10.filter (fun i ↦ ¬ b i = true)
      have hdisj : Disjoint (tailTrue10 b) tailFalse :=
        Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2 h1
      have hunion : tailTrue10 b ∪ tailFalse = tailSet10 := by
        ext i; simp only [tailTrue10, tailFalse, Finset.mem_union, Finset.mem_filter]; tauto
      have hcard_sum : (tailTrue10 b).card + tailFalse.card = 9 := by
        have h := Finset.card_union_of_disjoint hdisj
        rw [hunion, card_tailSet10] at h; exact h.symm
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (by omega : tailFalse.card ≤ 1) with hc0 | hc1
      · left; rw [Finset.card_eq_zero] at hc0; ext i
        by_cases hi0 : i = 0
        · subst hi0; exact hb0
        · have hi_mem : i ∈ tailSet10 := Finset.mem_erase.mpr ⟨hi0, Finset.mem_univ i⟩
          have hi_nmem : i ∉ tailFalse := by rw [hc0]; simp
          simp only [tailFalse, Finset.mem_filter, hi_mem, true_and, not_not] at hi_nmem
          exact hi_nmem
      · right; obtain ⟨j, hj_eq⟩ := Finset.card_eq_one.mp hc1
        obtain ⟨hj_tail, hj_not⟩ := Finset.mem_filter.mp (hj_eq ▸ Finset.mem_singleton_self j)
        refine ⟨j, hj_tail, ?_⟩; ext i
        by_cases hi0 : i = 0
        · subst hi0; simp [flipAt, (Finset.mem_erase.mp hj_tail).1.symm, hb0]
        · by_cases hij : i = j
          · subst hij; simp [flipAt, Bool.eq_false_iff.mpr hj_not]
          · have hi_mem : i ∈ tailSet10 := Finset.mem_erase.mpr ⟨hi0, Finset.mem_univ i⟩
            have hi_nmem : i ∉ tailFalse := by rw [hj_eq, Finset.mem_singleton]; exact hij
            simp only [tailFalse, Finset.mem_filter, hi_mem, true_and, not_not] at hi_nmem
            simp [flipAt, hij, hi_nmem]
    · rintro (rfl | ⟨j, hj_tail, rfl⟩)
      · refine ⟨rfl, ?_⟩
        have hfilt : tailTrue10 allTrue = tailSet10 := by ext i; simp [tailTrue10, allTrue]
        rw [hfilt, card_tailSet10]; norm_num
      · refine ⟨by simp [flipAt, (Finset.mem_erase.mp hj_tail).1.symm], ?_⟩
        have hfilt : tailTrue10 (flipAt j) = tailSet10.erase j := by
          ext i; simp [tailTrue10, flipAt, Finset.mem_erase, and_comm]
        rw [hfilt, Finset.card_erase_of_mem hj_tail, card_tailSet10]
  have hnot_mem : allTrue ∉ tailSet10.image flipAt := by
    rw [Finset.mem_image]; rintro ⟨j, _, hj⟩; have h := congrFun hj j; simp [allTrue, flipAt] at h
  have hinj : Set.InjOn flipAt tailSet10 := fun j₁ _ j₂ _ h ↦ by
    have h1 := congrFun h j₁; by_contra hne; simp [flipAt, hne] at h1
  change S.card = 10
  rw [hS_eq, Finset.card_insert_of_notMem hnot_mem, Finset.card_image_of_injOn hinj,
    card_tailSet10]

/-- The self-standardised sum of `contCounterexampleRV` assigns zero probability to
`{507 / 200}`. -/
theorem contCounterexample_selfStandardisedSum_atom_zero :
    contCounterexampleMeasure
      {ω | selfStandardisedSum (fun i ↦ contCounterexampleRV i ω) = 507 / 200} = 0 := by
  have hsub : {ω | selfStandardisedSum (fun i ↦ contCounterexampleRV i ω) = 507 / 200} ⊆
      {ω | ¬ ∀ i : Fin 10, (ω i).2 ∈ Set.Ioo (-1 : ℝ) 1} := by
    intro ω hω hIoo
    have hdich := (perturbed_sum_dichotomy (fun i ↦ (ω i).1) hIoo).2
    have hrv : (fun i ↦ contCounterexampleRV i ω) =
        fun i ↦ rademacherSign (ω i).1 * affineMag i (ω i).2 := rfl
    change selfStandardisedSum (fun i ↦ contCounterexampleRV i ω) = 507 / 200 at hω
    rw [hrv] at hω
    by_cases hc : (ω 0).1 = true ∧ 8 ≤ (tailTrue10 (fun i ↦ (ω i).1)).card
    · linarith [hdich.1 hc]
    · linarith [hdich.2 hc]
  exact measure_mono_null hsub (ae_iff.mp ae_snd_mem_Ioo)

/-- Exact strict upper-tail probability of `selfStandardisedSum` for `contCounterexampleRV` at
`t = 507 / 200`: `ℙ(S > 507/200) = 5 / 512`. -/
theorem contCounterexample_selfStandardisedSum_strictTail :
    contCounterexampleMeasure.real
      {ω | (507 / 200 : ℝ) < selfStandardisedSum (fun i ↦ contCounterexampleRV i ω)} = 5 / 512 := by
  have hatom_real : contCounterexampleMeasure.real
      {ω | selfStandardisedSum (fun i ↦ contCounterexampleRV i ω) = 507 / 200} = 0 := by
    rw [Measure.real, contCounterexample_selfStandardisedSum_atom_zero, ENNReal.toReal_zero]
  have hint := selfStandardisedSum_indep_symm_eq_integral_midTail
    iIndepFun_contCounterexampleRV aemeasurable_contCounterexampleRV
    isNegInvariant_map_contCounterexampleRV (507 / 200)
  rw [hatom_real, mul_zero, add_zero] at hint
  rw [hint]
  have hae_mid :
      (fun ω ↦ midTail (normMagWeights (fun i ↦ contCounterexampleRV i ω)) (507 / 200)) =ᵐ[
        contCounterexampleMeasure] fun _ ↦ (5 / 512 : ℝ) := by
    filter_upwards [ae_snd_mem_Ioo] with ω hω
    have habs : ∀ i : Fin 10, |contCounterexampleRV i ω| = affineMag i (ω i).2 := fun i ↦ by
      change |rademacherSign (ω i).1 * affineMag i (ω i).2| = affineMag i (ω i).2
      rw [abs_mul, abs_of_pos (affineMag_pos (hω i))]
      cases (ω i).1 <;> simp
    have hcube : ∀ b : Fin 10 → Bool,
        cubeSum (normMagWeights (fun i ↦ contCounterexampleRV i ω)) b =
          selfStandardisedSum (fun i ↦ rademacherSign (b i) * affineMag i (ω i).2) := fun b ↦ by
      rw [← selfStandardisedSum_rademacherSign_abs]; simp_rw [habs]
    rw [midTail_eq_sum_cube]
    have hfilt1 : Finset.univ.filter (fun b : Fin 10 → Bool ↦
        (507 / 200 : ℝ) < cubeSum (normMagWeights (fun i ↦ contCounterexampleRV i ω)) b) =
        Finset.univ.filter (fun b : Fin 10 → Bool ↦ b 0 = true ∧ 8 ≤ (tailTrue10 b).card) := by
      ext b; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hcube b]
      have hdich := (perturbed_sum_dichotomy b hω).2
      exact ⟨fun hgt ↦ by by_contra hc; linarith [hdich.2 hc], hdich.1⟩
    have hfilt2 : Finset.univ.filter (fun b : Fin 10 → Bool ↦
        cubeSum (normMagWeights (fun i ↦ contCounterexampleRV i ω)) b = 507 / 200) = ∅ := by
      ext b
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
        hcube b]
      have hdich := (perturbed_sum_dichotomy b hω).2
      by_cases hc : b 0 = true ∧ 8 ≤ (tailTrue10 b).card
      · exact (hdich.1 hc).ne'
      · exact (hdich.2 hc).ne
    rw [hfilt1, hfilt2, card_tailTrue10_exceedance]; norm_num
  have : IsProbabilityMeasure contCounterexampleMeasure :=
    isProbabilityMeasure_contCounterexampleMeasure
  rw [integral_congr_ae hae_mid, integral_const, smul_eq_mul, Measure.real, measure_univ,
    ENNReal.toReal_one, one_mul]

/-- Exact non-strict upper-tail probability of `selfStandardisedSum` for `contCounterexampleRV` at
`t = 507 / 200`: `ℙ(S ≥ 507/200) = 5 / 512`. -/
theorem contCounterexample_selfStandardisedSum_geTail :
    contCounterexampleMeasure.real
      {ω | (507 / 200 : ℝ) ≤ selfStandardisedSum (fun i ↦ contCounterexampleRV i ω)} = 5 / 512 := by
  have hae_set :
      ({ω | (507 / 200 : ℝ) ≤ selfStandardisedSum (fun i ↦ contCounterexampleRV i ω)} :
        Set (Fin 10 → Bool × ℝ)) =ᵐ[contCounterexampleMeasure]
      {ω | (507 / 200 : ℝ) < selfStandardisedSum (fun i ↦ contCounterexampleRV i ω)} := by
    filter_upwards [ae_snd_mem_Ioo] with ω hω
    have hdich := (perturbed_sum_dichotomy (fun i ↦ (ω i).1) hω).2
    have hrv : (fun i ↦ contCounterexampleRV i ω) =
        fun i ↦ rademacherSign (ω i).1 * affineMag i (ω i).2 := rfl
    change ((507 / 200 : ℝ) ≤ selfStandardisedSum (fun i ↦ contCounterexampleRV i ω)) ↔
      ((507 / 200 : ℝ) < selfStandardisedSum (fun i ↦ contCounterexampleRV i ω))
    rw [hrv]
    exact ⟨fun hle ↦ by
      by_cases hc : (ω 0).1 = true ∧ 8 ≤ (tailTrue10 (fun i ↦ (ω i).1)).card
      · exact hdich.1 hc
      · linarith [hdich.2 hc], le_of_lt⟩
  rw [measureReal_congr hae_set, contCounterexample_selfStandardisedSum_strictTail]

end PerturbedSumAndTails

/-! ### Refutation of Edelman's Section 3 Continuous-Variable Claim -/

section SectionThreeRefutation

private lemma equalWeight_geTail_507_div_200_le {k : ℕ} (hk : k ∈ Finset.Icc 1 10) :
    geTail (equalWeightVec 10 k) (507 / 200) ≤ 1 / 128 := by
  obtain ⟨hk1, hk10⟩ := Finset.mem_Icc.mp hk
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk1
  by_cases hk6 : k ≤ 6
  · have hlt : ∀ b : Fin 10 → Bool, cubeSum (equalWeightVec 10 k) b < 507 / 200 := fun b ↦ by
      have hwt := isUnitNonnegWeight_equalWeightVec (n := 10) hk1 hk10
      have hcs := cubeSum_le_sqrt_supportCount_mul_norm (equalWeightVec 10 k) hwt.1 b
      rw [supportCount_equalWeightVec hk1 hk10, hwt.2, mul_one] at hcs
      have hk6R : (k : ℝ) ≤ 6 := by exact_mod_cast hk6
      have hsqrt : Real.sqrt k < 507 / 200 := Real.sqrt_lt' (by norm_num) |>.mpr (by linarith)
      exact hcs.trans_lt hsqrt
    have hemp : {b : Fin 10 → Bool | (507 / 200 : ℝ) ≤ cubeSum (equalWeightVec 10 k) b} = ∅ := by
      ext b; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]; exact hlt b
    rw [geTail_def, hemp, measureReal_empty]; norm_num
  · have hk7 : 7 ≤ k := by omega
    have hk7R : (7 : ℝ) ≤ k := by exact_mod_cast hk7
    have hk10R : (k : ℝ) ≤ 10 := by exact_mod_cast hk10
    have hsub : {b : Fin 10 → Bool | (507 / 200 : ℝ) ≤ cubeSum (equalWeightVec 10 k) b} ⊆
        {b : Fin 10 → Bool | ∀ i : Fin 10, (i : ℕ) < k → b i = true} := by
      intro b hb i hi_lt
      by_contra hb_not
      have hbi : b i = false := Bool.eq_false_iff.mpr hb_not
      have hsum_le : cubeSum (equalWeightVec 10 k) b ≤ ((k : ℝ) - 2) / Real.sqrt k := by
        let s := Finset.univ.filter (fun j : Fin 10 ↦ (j : ℕ) < k)
        have hs_card : s.card = k := by
          have himg : s = Finset.image (fun m : Fin k ↦ Fin.castLE hk10 m) Finset.univ := by
            ext j; simp only [s, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
            exact ⟨fun hj ↦ ⟨⟨j.1, hj⟩, Fin.ext rfl⟩, fun ⟨m, hm⟩ ↦ hm ▸ m.isLt⟩
          rw [himg, Finset.card_image_of_injective _ (fun a b h ↦ by
            ext; simpa using congrArg Fin.val h), Finset.card_univ, Fintype.card_fin]
        have hi_s : i ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi_lt⟩
        rw [cubeSum_def, ← Finset.sum_filter_add_sum_filter_not Finset.univ
          (fun j : Fin 10 ↦ (j : ℕ) < k)]
        have hz : ∑ j ∈ Finset.univ.filter (fun j : Fin 10 ↦ ¬ (j : ℕ) < k),
            equalWeightVec 10 k j * rademacherSign (b j) = 0 :=
          Finset.sum_eq_zero fun j hj ↦ by simp [equalWeightVec_apply, (Finset.mem_filter.mp hj).2]
        rw [hz, add_zero, ← Finset.add_sum_erase s _ hi_s]
        have hi_term : equalWeightVec 10 k i * rademacherSign (b i) = -(1 / Real.sqrt k) := by
          simp [equalWeightVec_apply, hi_lt, hbi]
        have hrest : ∑ j ∈ s.erase i, equalWeightVec 10 k j * rademacherSign (b j) ≤
            ((k : ℝ) - 1) / Real.sqrt k := by
          have hterm : ∀ j ∈ s.erase i,
              equalWeightVec 10 k j * rademacherSign (b j) ≤ 1 / Real.sqrt k := fun j hj ↦ by
            have hj_lt : (j : ℕ) < k := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hj)).2
            rw [equalWeightVec_apply, ite_eq_left_iff.mpr fun h ↦ absurd hj_lt h]
            cases b j <;> simp
          calc ∑ j ∈ s.erase i, equalWeightVec 10 k j * rademacherSign (b j)
              ≤ ∑ _j ∈ s.erase i, (1 / Real.sqrt k) := Finset.sum_le_sum hterm
            _ = (((s.erase i).card : ℝ)) * (1 / Real.sqrt k) := by
                rw [Finset.sum_const, nsmul_eq_mul]
            _ = ((k : ℝ) - 1) / Real.sqrt k := by
                rw [Finset.card_erase_of_mem hi_s, hs_card, Nat.cast_sub hk1, Nat.cast_one]
                ring
        rw [hi_term]; linarith [show -(1 / Real.sqrt k) + ((k : ℝ) - 1) / Real.sqrt k =
          ((k : ℝ) - 2) / Real.sqrt k from by ring]
      have hsq : ((k : ℝ) - 2) ^ 2 < ((507 / 200 : ℝ) * Real.sqrt k) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hk_pos.le]
        nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ k - 7) (by linarith : (0 : ℝ) ≤ 10 - k)]
      have hlt_thresh : ((k : ℝ) - 2) / Real.sqrt k < 507 / 200 := by
        rw [div_lt_iff₀ (Real.sqrt_pos.mpr hk_pos)]
        nlinarith [Real.sqrt_nonneg k]
      change (507 / 200 : ℝ) ≤ cubeSum (equalWeightVec 10 k) b at hb
      linarith
    let restr : (Fin 10 → Bool) → (Fin (10 - k) → Bool) := fun b m ↦ b ⟨k + m.1, by omega⟩
    have hinj : Set.InjOn restr {b : Fin 10 → Bool | ∀ i : Fin 10, (i : ℕ) < k → b i = true} := by
      intro b₁ hb₁ b₂ hb₂ heq
      ext i
      by_cases hi : (i : ℕ) < k
      · exact (hb₁ i hi).trans (hb₂ i hi).symm
      · have h1 := congrFun heq ⟨i.1 - k, by omega⟩
        dsimp [restr] at h1
        have heq_idx : (⟨k + (i.1 - k), by omega⟩ : Fin 10) = i := Fin.ext (by dsimp; omega)
        rwa [heq_idx] at h1
    have hcard_le : {b : Fin 10 → Bool | ∀ i : Fin 10, (i : ℕ) < k → b i = true}.ncard ≤
        2 ^ (10 - k) := by
      calc {b : Fin 10 → Bool | ∀ i : Fin 10, (i : ℕ) < k → b i = true}.ncard
          = (restr '' {b : Fin 10 → Bool | ∀ i : Fin 10, (i : ℕ) < k → b i = true}).ncard :=
              (Set.InjOn.ncard_image hinj).symm
        _ ≤ Set.ncard (Set.univ : Set (Fin (10 - k) → Bool)) :=
              Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite _)
        _ = 2 ^ (10 - k) := by simp [Set.ncard_univ]
    rw [geTail_def]
    calc (uniformBoolCubeMeasure (Fin 10)).real
            {b | (507 / 200 : ℝ) ≤ cubeSum (equalWeightVec 10 k) b}
        ≤ (uniformBoolCubeMeasure (Fin 10)).real
            {b : Fin 10 → Bool | ∀ i : Fin 10, (i : ℕ) < k → b i = true} := measureReal_mono hsub
      _ = ({b : Fin 10 → Bool | ∀ i : Fin 10, (i : ℕ) < k → b i = true}.ncard : ℝ) / 2 ^ 10 := by
          rw [uniformBoolCubeMeasure_real_apply, Fintype.card_fin]
      _ ≤ (2 : ℝ) ^ (10 - k) / 2 ^ 10 := by
          gcongr; exact_mod_cast hcard_le
      _ = (2 : ℝ)⁻¹ ^ k := by
          have hpow : (2 : ℝ) ^ 10 = (2 : ℝ) ^ (10 - k) * (2 : ℝ) ^ k := by
            rw [← pow_add]; congr 1; omega
          rw [hpow, inv_pow]; field_simp
      _ ≤ 1 / 128 := by
          have h7 : (2 : ℝ) ^ 7 ≤ (2 : ℝ) ^ k := pow_le_pow_right₀ (by norm_num) hk7
          rw [inv_pow]; linarith [inv_anti₀ (by norm_num : (0 : ℝ) < (2 : ℝ) ^ 7) h7]

/-- **Refutation of Edelman's Section 3 continuous-variable claim (`arXiv:2508.13226v4`,
`lines 170–176`) for the self-standardised sum `S`**:
the `10` random variables `contCounterexampleRV 0, …, contCounterexampleRV 9` on
`contCounterexampleMeasure` are independent, measurable, symmetric (`IsNegInvariant`), continuous /
atomless (`NullSingletonClass`), and almost surely not all zero, yet at `t = 507 / 200`:
`ℙ(S > 507/200) = ℙ*(S ≥ 507/200) = ℙ(S ≥ 507/200) = 5 / 512`, strictly exceeding
`geTail v (507 / 200) ≤ 1 / 128` for every equal-weight unit vector `v ∈ ℝ^{10}`. -/
theorem section3_continuous_indep_symm_counterexample :
    IsProbabilityMeasure contCounterexampleMeasure ∧
      iIndepFun contCounterexampleRV contCounterexampleMeasure ∧
      (∀ i : Fin 10, AEMeasurable (contCounterexampleRV i) contCounterexampleMeasure) ∧
      (∀ i : Fin 10,
        (contCounterexampleMeasure.map (contCounterexampleRV i)).IsNegInvariant) ∧
      (∀ i : Fin 10,
        NullSingletonClass (contCounterexampleMeasure.map (contCounterexampleRV i))) ∧
      (∀ᵐ ω ∂contCounterexampleMeasure, ∃ i : Fin 10, contCounterexampleRV i ω ≠ 0) ∧
      contCounterexampleMeasure.real
        {ω | (507 / 200 : ℝ) < selfStandardisedSum (fun i ↦ contCounterexampleRV i ω)} =
        5 / 512 ∧
      contCounterexampleMeasure.real
          {ω | (507 / 200 : ℝ) < selfStandardisedSum (fun i ↦ contCounterexampleRV i ω)} +
        (1 / 2 : ℝ) * contCounterexampleMeasure.real
          {ω | selfStandardisedSum (fun i ↦ contCounterexampleRV i ω) = 507 / 200} =
        5 / 512 ∧
      contCounterexampleMeasure.real
        {ω | (507 / 200 : ℝ) ≤ selfStandardisedSum (fun i ↦ contCounterexampleRV i ω)} =
        5 / 512 ∧
      (∀ v : EuclideanSpace ℝ (Fin 10), IsEqualWeightVec v →
        geTail v (507 / 200) ≤ 1 / 128) ∧
      (1 / 128 : ℝ) < 5 / 512 := by
  have hatom_real : contCounterexampleMeasure.real
      {ω | selfStandardisedSum (fun i ↦ contCounterexampleRV i ω) = 507 / 200} = 0 := by
    rw [Measure.real, contCounterexample_selfStandardisedSum_atom_zero, ENNReal.toReal_zero]
  refine ⟨isProbabilityMeasure_contCounterexampleMeasure, iIndepFun_contCounterexampleRV,
    aemeasurable_contCounterexampleRV, isNegInvariant_map_contCounterexampleRV,
    noAtoms_map_contCounterexampleRV, ae_nonzero_contCounterexampleRV,
    contCounterexample_selfStandardisedSum_strictTail, ?_,
    contCounterexample_selfStandardisedSum_geTail, ?_, by norm_num⟩
  · rw [contCounterexample_selfStandardisedSum_strictTail, hatom_real]; ring
  · intro v hv
    rw [geTail_eq_equalWeight_of_isEqualWeight hv (507 / 200)]
    have hk_pos : 0 < supportCount v := supportCount_pos_of_unit hv.1
    have hk_le : supportCount v ≤ 10 := by
      rw [supportCount_def]
      exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin 10)
    exact equalWeight_geTail_507_div_200_le (Finset.mem_Icc.mpr ⟨hk_pos, hk_le⟩)

/-- **Refutation of Edelman's Section 3 continuous-variable claim (`arXiv:2508.13226v4`,
`lines 170–176`) for the Student `T`-statistic**:
at `τ = studentTFromS 10 (507 / 200) > 0`, the continuous independent symmetric sample
`contCounterexampleRV` satisfies `ℙ(T > τ) = ℙ(T ≥ τ) = 5 / 512`, whereas every `k`-sparse
Binomial / equal-weight Rademacher configuration (`1 ≤ k ≤ 10`) has
`ℙ(T_k > τ) ≤ 1 / 128 < 5 / 512`. -/
theorem section3_continuous_studentT_counterexample :
    let τ : ℝ := studentTFromS 10 (507 / 200)
    0 < τ ∧
      contCounterexampleMeasure.real
        {ω | τ < studentTStat (fun i ↦ contCounterexampleRV i ω)} = 5 / 512 ∧
      contCounterexampleMeasure.real
        {ω | τ ≤ studentTStat (fun i ↦ contCounterexampleRV i ω)} = 5 / 512 ∧
      (∀ k ∈ Finset.Icc 1 10,
        (uniformBoolCubeMeasure (Fin 10)).real
          {b | τ < studentTStat (fun i ↦ rademacherSign (b i) * equalWeightVec 10 k i)} ≤
          1 / 128) ∧
      (∀ v : EuclideanSpace ℝ (Fin 10), IsEqualWeightVec v →
        (uniformBoolCubeMeasure (Fin 10)).real
          {b | τ < studentTStat (fun i ↦ rademacherSign (b i) * v i)} ≤
          1 / 128) ∧
      (1 / 128 : ℝ) < 5 / 512 := by
  intro τ
  have h507_lt : (507 / 200 : ℝ) < Real.sqrt 10 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have hτ_pos : 0 < τ := by
    dsimp [τ]; rw [studentTFromS_def]
    have hden : (0 : ℝ) < 10 - (507 / 200 : ℝ) ^ 2 := by norm_num
    positivity
  have hae_lt :
      ({ω | τ < studentTStat (fun i ↦ contCounterexampleRV i ω)} :
        Set (Fin 10 → Bool × ℝ)) =ᵐ[contCounterexampleMeasure]
      {ω | (507 / 200 : ℝ) < selfStandardisedSum (fun i ↦ contCounterexampleRV i ω)} := by
    filter_upwards [ae_snd_mem_Ioo] with ω hω
    have hvar := (perturbed_sum_dichotomy (fun i ↦ (ω i).1) hω).1
    exact studentTStat_gt_iff_selfStandardisedSum_gt (fun i ↦ contCounterexampleRV i ω)
      (by decide) hvar (by norm_num) h507_lt
  have hae_le :
      ({ω | τ ≤ studentTStat (fun i ↦ contCounterexampleRV i ω)} :
        Set (Fin 10 → Bool × ℝ)) =ᵐ[contCounterexampleMeasure]
      {ω | (507 / 200 : ℝ) ≤ selfStandardisedSum (fun i ↦ contCounterexampleRV i ω)} := by
    filter_upwards [ae_snd_mem_Ioo] with ω hω
    have hvar := (perturbed_sum_dichotomy (fun i ↦ (ω i).1) hω).1
    exact studentTStat_ge_iff_selfStandardisedSum_ge (fun i ↦ contCounterexampleRV i ω)
      (by decide) hvar (by norm_num) h507_lt
  have hk_bound : ∀ k ∈ Finset.Icc 1 10,
      (uniformBoolCubeMeasure (Fin 10)).real
        {b | τ < studentTStat (fun i ↦ rademacherSign (b i) * equalWeightVec 10 k i)} ≤
        1 / 128 := by
    intro k hk
    have hsub :
        {b : Fin 10 → Bool |
          τ < studentTStat (fun i ↦ rademacherSign (b i) * equalWeightVec 10 k i)} ⊆
        {b : Fin 10 → Bool | (507 / 200 : ℝ) ≤ cubeSum (equalWeightVec 10 k) b} := by
      intro b hb
      simp only [Set.mem_ofPred_eq] at hb ⊢
      let y : Fin 10 → ℝ := fun i ↦ rademacherSign (b i) * equalWeightVec 10 k i
      have hss_nn : 0 ≤ ProbabilityTheory.sampleSumSqDev y :=
        ProbabilityTheory.sampleSumSqDev_nonneg y
      have hdecomp := ProbabilityTheory.sum_sq_eq_sumSqDev_add_mul_sampleMean_sq y
      rw [ProbabilityTheory.sampleMean_apply, Fintype.card_fin] at hdecomp
      rcases eq_or_lt_of_le hss_nn with hss0 | hss_pos
      · have hT0 : studentTStat y = 0 := by rw [studentTStat_def, ← hss0]; simp
        change τ < studentTStat y at hb; linarith
      · have hvar : (∑ i, y i) ^ 2 < (10 : ℝ) * ∑ i, y i ^ 2 := by
          have hdecomp' : ∑ i, y i ^ 2 =
              ProbabilityTheory.sampleSumSqDev y + 10 * ((∑ i, y i) / 10) ^ 2 := hdecomp
          nlinarith
        have hlt_s : (507 / 200 : ℝ) < selfStandardisedSum y :=
          (studentTStat_gt_iff_selfStandardisedSum_gt y (by decide)
            hvar (by norm_num) h507_lt).mp hb
        have hs_eq : selfStandardisedSum y = cubeSum (equalWeightVec 10 k) b := by
          rw [selfStandardisedSum_def, cubeSum_def]
          have hden : ∑ i : Fin 10, y i ^ 2 = ∑ i : Fin 10, equalWeightVec 10 k i ^ 2 :=
            Finset.sum_congr rfl fun i _ ↦ by dsimp [y]; cases b i <;> simp
          have hunit := (isUnitNonnegWeight_iff (equalWeightVec 10 k)).mp
            (isUnitNonnegWeight_equalWeightVec (Finset.mem_Icc.mp hk).1
              (Finset.mem_Icc.mp hk).2)
          rw [hden, hunit.2, Real.sqrt_one, div_one]
          exact Finset.sum_congr rfl fun i _ ↦ by dsimp [y]; ring
        rw [← hs_eq]; exact hlt_s.le
    calc (uniformBoolCubeMeasure (Fin 10)).real
            {b | τ < studentTStat (fun i ↦ rademacherSign (b i) * equalWeightVec 10 k i)}
        ≤ (uniformBoolCubeMeasure (Fin 10)).real
            {b | (507 / 200 : ℝ) ≤ cubeSum (equalWeightVec 10 k) b} :=
            measureReal_mono hsub
      _ = geTail (equalWeightVec 10 k) (507 / 200) := (geTail_def _ _).symm
      _ ≤ 1 / 128 := equalWeight_geTail_507_div_200_le hk
  refine ⟨hτ_pos, ?_, ?_, hk_bound, ?_, by norm_num⟩
  · rw [measureReal_congr hae_lt, contCounterexample_selfStandardisedSum_strictTail]
  · rw [measureReal_congr hae_le, contCounterexample_selfStandardisedSum_geTail]
  · intro v hv
    obtain ⟨σ, hσ⟩ := exists_perm_eq_equalWeightVec_of_isEqualWeight hv
    let k : ℕ := supportCount v
    have hk1 : 1 ≤ k := supportCount_pos_of_unit hv.1
    have hk10 : k ≤ 10 := by
      dsimp [k]
      rw [supportCount_def]
      exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin 10)
    have hv_apply : ∀ i : Fin 10, v i = equalWeightVec 10 k (σ i) := fun i ↦ by
      rw [hσ]
      rfl
    let ePerm : (Fin 10 → Bool) ≃ (Fin 10 → Bool) :=
      { toFun := fun b j ↦ b (σ.symm j)
        invFun := fun b j ↦ b (σ j)
        left_inv := fun b ↦ by ext j; simp
        right_inv := fun b ↦ by ext j; simp }
    have hT_perm : ∀ b : Fin 10 → Bool,
        studentTStat (fun i ↦ rademacherSign (b i) * v i) =
          studentTStat (fun j ↦ rademacherSign (ePerm b j) * equalWeightVec 10 k j) := by
      intro b
      rw [studentTStat_def, studentTStat_def,
        ProbabilityTheory.sampleSumSqDev_apply, ProbabilityTheory.sampleSumSqDev_apply]
      have hterm : ∀ i : Fin 10,
          rademacherSign (b i) * v i =
            rademacherSign (ePerm b (σ i)) * equalWeightVec 10 k (σ i) := fun i ↦ by
        simp [ePerm, hv_apply i]
      have hsum_eq : (∑ i : Fin 10, rademacherSign (b i) * v i) =
          ∑ j : Fin 10, rademacherSign (ePerm b j) * equalWeightVec 10 k j := by
        simp_rw [hterm]
        exact Fintype.sum_equiv σ
          (fun i ↦ rademacherSign (ePerm b (σ i)) * equalWeightVec 10 k (σ i))
          (fun j ↦ rademacherSign (ePerm b j) * equalWeightVec 10 k j) fun _ ↦ rfl
      have hmean_eq : ProbabilityTheory.sampleMean (fun i ↦ rademacherSign (b i) * v i) =
          ProbabilityTheory.sampleMean
            (fun j ↦ rademacherSign (ePerm b j) * equalWeightVec 10 k j) := by
        rw [ProbabilityTheory.sampleMean_apply, ProbabilityTheory.sampleMean_apply, hsum_eq]
      have hss_eq :
          (∑ i : Fin 10, (rademacherSign (b i) * v i -
            ProbabilityTheory.sampleMean
              (fun j' ↦ rademacherSign (ePerm b j') * equalWeightVec 10 k j')) ^ 2) =
          ∑ j : Fin 10, (rademacherSign (ePerm b j) * equalWeightVec 10 k j -
            ProbabilityTheory.sampleMean
              (fun j' ↦ rademacherSign (ePerm b j') * equalWeightVec 10 k j')) ^ 2 := by
        refine Fintype.sum_equiv σ _ _ fun i ↦ ?_
        rw [hterm i]
      rw [hmean_eq, hss_eq]
    have hpre :
        {b : Fin 10 → Bool | τ < studentTStat (fun i ↦ rademacherSign (b i) * v i)} =
          ePerm.symm '' {b : Fin 10 → Bool |
            τ < studentTStat (fun j ↦ rademacherSign (b j) * equalWeightVec 10 k j)} := by
      ext b
      simp only [Set.mem_ofPred_eq, Set.mem_image, hT_perm b]
      constructor
      · intro hb
        exact ⟨ePerm b, hb, ePerm.left_inv b⟩
      · rintro ⟨b', hb', rfl⟩
        simpa [ePerm.right_inv b'] using hb'
    have hmeas_eq :
        (uniformBoolCubeMeasure (Fin 10)).real
            {b : Fin 10 → Bool | τ < studentTStat (fun i ↦ rademacherSign (b i) * v i)} =
          (uniformBoolCubeMeasure (Fin 10)).real
            {b : Fin 10 → Bool |
              τ < studentTStat (fun j ↦ rademacherSign (b j) * equalWeightVec 10 k j)} := by
      rw [uniformBoolCubeMeasure_real_apply, uniformBoolCubeMeasure_real_apply, hpre,
        Set.ncard_image_of_injective _ ePerm.symm.injective]
    rw [hmeas_eq]
    exact hk_bound k (Finset.mem_Icc.mpr ⟨hk1, hk10⟩)

end SectionThreeRefutation

end Papers.arxiv_2508_13226
