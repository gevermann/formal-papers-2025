module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sander C. Hille, Rainey Lyons, Adrian
   Muntean, "Invariance properties of the solution operator for measure-valued semilinear
   transport equations", arXiv:2501.18026, https://arxiv.org/abs/2501.18026. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.MeasureTheory.Measure.FortetMourierSemigroup
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Topology.MetricSpace.Polish

import PaperLib.Probability.ParabolicSPDE.MeasureApproximation
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.RegularityCompacts
import Mathlib.Topology.ContinuousMap.Bounded.Normed

/-!
# Separability, Dual Representation, and Jordan Measurability for `arXiv:2501.18026v1`

Formalizes the separability of `FortetMourierMeasure S` and `FortetMourierCompletion S`, the
representation of dual functionals on `FortetMourierCompletion S` by bounded Lipschitz functions,
and the Borel measurability and Bochner strong measurability of Jordan-decomposition parts
(Lemmas A.1 and A.2) from Section 2.1 and Appendix A of Hille, Lyons, and Muntean
(`arXiv:2501.18026v1`), under standard Lean axioms.
-/

public section

noncomputable section

namespace Papers.arxiv_2501_18026

open Filter Function MeasureTheory Metric Set Topology
open scoped BoundedContinuousFunction ENNReal NNReal

section SeparabilityAndDual

/-- Distance between two Dirac masses in the Fortet–Mourier norm is bounded by metric distance. -/
theorem norm_dirac_sub_dirac_le {S : Type*} [MetricSpace S] [MeasurableSpace S] [BorelSpace S]
    (x y : S) :
    ‖FortetMourierMeasure.dirac x - FortetMourierMeasure.dirac y‖ ≤ dist x y := by
  refine (FortetMourierMeasure.norm_le_iff dist_nonneg).mpr fun f hf ↦ ?_
  rw [FortetMourierMeasure.integral_sub_boundedLipschitz,
    FortetMourierMeasure.integral_dirac f.continuous.measurable,
    FortetMourierMeasure.integral_dirac f.continuous.measurable, ← Real.dist_eq]
  exact (f.dist_apply_le_lipConst_mul_dist x y).trans
    (mul_le_of_le_one_left dist_nonneg (BoundedLipschitzMap.norm_le_iff.mp hf).2)

private lemma integrable_of_abs_le {α : Type*} [MeasurableSpace α] (ρ : Measure α)
    [IsFiniteMeasure ρ] {f : α → ℝ} (hfm : AEStronglyMeasurable f ρ) {C : ℝ}
    (hC : ∀ x, |f x| ≤ C) : Integrable f ρ :=
  Integrable.of_bound hfm C (Eventually.of_forall fun x ↦ by simpa [Real.norm_eq_abs] using hC x)

private def diracRatCombo {S : Type*} [MeasurableSpace S] (d : ℕ → S)
    (l : List (ℚ × ℕ)) : FortetMourierMeasure S :=
  (l.map fun p ↦ (p.1 : ℝ) • FortetMourierMeasure.dirac (d p.2)).sum

private lemma diracRatCombo_append {S : Type*} [MeasurableSpace S] (d : ℕ → S)
    (l₁ l₂ : List (ℚ × ℕ)) :
    diracRatCombo d (l₁ ++ l₂) = diracRatCombo d l₁ + diracRatCombo d l₂ := by
  simp [diracRatCombo, List.map_append, List.sum_append]

private lemma diracRatCombo_neg {S : Type*} [MeasurableSpace S] (d : ℕ → S)
    (l : List (ℚ × ℕ)) :
    diracRatCombo d (l.map fun p ↦ (-p.1, p.2)) = -diracRatCombo d l := by
  induction l with
  | nil => simp [diracRatCombo]
  | cons a t ih =>
    simp only [diracRatCombo, List.map_cons, List.sum_cons, Rat.cast_neg, neg_smul] at ih ⊢
    rw [ih, neg_add]

private lemma approx_ofMeasure_diracRatCombo {S : Type*} [MetricSpace S] [PolishSpace S]
    [MeasurableSpace S] [BorelSpace S] {d : ℕ → S} (hd : DenseRange d)
    (ν : Measure S) [IsFiniteMeasure ν] {η : ℝ} (hη : 0 < η) :
    ∃ l : List (ℚ × ℕ), ‖diracRatCombo d l - FortetMourierMeasure.ofMeasure ν‖ < η := by
  let δ : ℝ := η / (8 * (ν.real Set.univ + 1))
  have hδ : 0 < δ := div_pos hη (by positivity)
  have hη8 : ENNReal.ofReal (η / 8) ≠ 0 := (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  obtain ⟨K, _, hKc, hK_lt⟩ :=
    MeasurableSet.exists_isCompact_sdiff_lt (μ := ν) MeasurableSet.univ (measure_ne_top ν _) hη8
  obtain ⟨t, ht⟩ := hKc.elim_finite_subcover (fun i : ℕ ↦ Metric.ball (d i) δ)
    (fun _ ↦ Metric.isOpen_ball) fun x _ ↦ by
      obtain ⟨i, hi⟩ := Metric.denseRange_iff.mp hd x δ hδ
      exact mem_iUnion.mpr ⟨i, by simpa [Metric.mem_ball, dist_comm] using hi⟩
  let M : ℕ := t.sup id + 1
  let B : ℕ → Set S := disjointed fun i ↦ K ∩ Metric.ball (d i) δ
  have hB_meas (i : ℕ) : MeasurableSet (B i) :=
    MeasurableSet.disjointed (fun _ ↦ hKc.measurableSet.inter Metric.isOpen_ball.measurableSet) i
  have hB_disj : Pairwise (Disjoint on fun i : Fin M ↦ B i) := fun _ _ h ↦
    disjoint_disjointed _ (Fin.val_ne_of_ne h)
  have hB_sub (i : ℕ) : B i ⊆ K ∩ Metric.ball (d i) δ := disjointed_subset _ i
  have hB_union : (⋃ i : Fin M, B i) = K := by
    refine subset_antisymm (iUnion_subset fun i ↦ (hB_sub i).trans inter_subset_left) fun x hx ↦ ?_
    classical
    have hex : ∃ i, i < M ∧ x ∈ K ∩ Metric.ball (d i) δ := by
      obtain ⟨i, hit, hxi⟩ := mem_iUnion₂.mp (ht hx)
      exact ⟨i, Nat.lt_succ_of_le (Finset.le_sup (f := id) hit), hx, hxi⟩
    have hi := Nat.find_spec hex
    refine mem_iUnion.mpr ⟨⟨Nat.find hex, hi.1⟩, ?_⟩
    dsimp only [B]; rw [disjointed_eq_inter_compl]
    exact ⟨hi.2, mem_iInter₂.mpr fun j hj hxj ↦
      Nat.find_min hex hj ⟨lt_trans hj hi.1, hxj⟩⟩
  choose q hq_lo hq_hi using fun i : Fin M ↦
    exists_rat_btwn (lt_add_of_pos_right (ν.real (B i)) (div_pos hη (by positivity :
      (0 : ℝ) < 8 * ((M : ℝ) + 1))))
  let l : List (ℚ × ℕ) := (List.finRange M).map fun i ↦ (q i, (i : ℕ))
  have hl_eq : diracRatCombo d l = ∑ i : Fin M, (q i : ℝ) • FortetMourierMeasure.dirac (d i) := by
    simp only [diracRatCombo, l, List.map_map, Function.comp_def]; rw [← Fin.sum_univ_def]
  have hν_compl : ν.real Kᶜ ≤ η / 8 := by
    rw [Set.compl_eq_univ_sdiff K, measureReal_def]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hK_lt.le).trans_eq
      (ENNReal.toReal_ofReal (by positivity))
  refine ⟨l, lt_of_le_of_lt ((FortetMourierMeasure.norm_le_iff (by positivity)).mpr ?_)
    (by linarith : (3 * η / 8 : ℝ) < η)⟩
  intro f hf
  have hf_int := integrable_of_abs_le ν f.continuous.aestronglyMeasurable
    fun x ↦ by simpa [Real.norm_eq_abs] using f.norm_apply_le x
  have hlin := _root_.map_sum (FortetMourierMeasure.evalBLCLM f)
    (fun i : Fin M ↦ (q i : ℝ) • FortetMourierMeasure.dirac (d i)) Finset.univ
  simp only [FortetMourierMeasure.evalBLCLM_apply,
    FortetMourierMeasure.integral_smul_boundedLipschitz,
    FortetMourierMeasure.integral_dirac f.continuous.measurable] at hlin
  have h_sum_int : (diracRatCombo d l - FortetMourierMeasure.ofMeasure ν).integral f =
      (∑ i : Fin M, ((q i : ℝ) * f (d i) - ∫ x in B i, f x ∂ν)) - ∫ x in Kᶜ, f x ∂ν := by
    rw [FortetMourierMeasure.integral_sub_boundedLipschitz, hl_eq,
      FortetMourierMeasure.integral_ofMeasure, hlin,
      ← integral_add_compl hKc.measurableSet hf_int, ← hB_union,
      integral_iUnion_fintype (s := fun i : Fin M ↦ B i) (fun i ↦ hB_meas i) hB_disj
        fun _ ↦ hf_int.integrableOn, Finset.sum_sub_distrib]
    ring
  have h_cell (i : Fin M) : |(q i : ℝ) * f (d i) - ∫ x in B i, f x ∂ν| ≤
      η / (8 * ((M : ℝ) + 1)) + δ * ν.real (B i) := by
    have hconst : ν.real (B i) * f (d i) = ∫ _ in B i, f (d i) ∂ν := by
      rw [setIntegral_const, smul_eq_mul]
    rw [show (q i : ℝ) * f (d i) - ∫ x in B i, f x ∂ν =
        ((q i : ℝ) - ν.real (B i)) * f (d i) + ∫ x in B i, (f (d i) - f x) ∂ν by
      rw [sub_mul, hconst, integral_sub integrableOn_const hf_int.integrableOn]; ring]
    have h1 : |((q i : ℝ) - ν.real (B i)) * f (d i)| ≤ η / (8 * ((M : ℝ) + 1)) := by
      rw [abs_mul, abs_of_pos (sub_pos.mpr (hq_lo i))]
      have hf1 : |f (d i)| ≤ 1 := by
        simpa [Real.norm_eq_abs] using (f.norm_apply_le (d i)).trans hf
      exact (mul_le_mul (by linarith [hq_hi i]) hf1 (abs_nonneg _) (by positivity)).trans_eq
        (mul_one _)
    have h2 : |∫ x in B i, (f (d i) - f x) ∂ν| ≤ δ * ν.real (B i) := by
      calc |∫ x in B i, (f (d i) - f x) ∂ν|
          ≤ ∫ x in B i, |f (d i) - f x| ∂ν := by
            simpa [Real.norm_eq_abs] using
              norm_integral_le_integral_norm (fun x ↦ f (d i) - f x)
        _ ≤ ∫ _ in B i, δ ∂ν := by
            refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ abs_nonneg _)
              integrableOn_const ?_
            filter_upwards [ae_restrict_mem (hB_meas i)] with x hx
            rw [← Real.dist_eq]
            calc dist (f (d i)) (f x) ≤ f.lipConst * dist (d i) x :=
                  f.dist_apply_le_lipConst_mul_dist _ _
              _ ≤ 1 * dist x (d i) := by
                  rw [dist_comm]
                  exact mul_le_mul_of_nonneg_right (BoundedLipschitzMap.norm_le_iff.mp hf).2
                    dist_nonneg
              _ ≤ δ := by rw [one_mul]; exact (Metric.mem_ball.mp (hB_sub i hx).2).le
        _ = δ * ν.real (B i) := by rw [setIntegral_const, smul_eq_mul, mul_comm]
    exact (abs_add_le _ _).trans (add_le_add h1 h2)
  have hmeas_sum : ∑ i : Fin M, ν.real (B i) = ν.real K := by
    rw [← hB_union, measureReal_def,
      measure_iUnion (f := fun i : Fin M ↦ B i) hB_disj (fun i ↦ hB_meas i), tsum_fintype,
      ENNReal.toReal_sum fun _ _ ↦ measure_ne_top ν _]; rfl
  have hsum_cells : |∑ i : Fin M, ((q i : ℝ) * f (d i) - ∫ x in B i, f x ∂ν)| ≤
      (M : ℝ) * (η / (8 * ((M : ℝ) + 1))) + δ * ν.real K := by
    calc |∑ i : Fin M, ((q i : ℝ) * f (d i) - ∫ x in B i, f x ∂ν)|
        ≤ ∑ i : Fin M, |(q i : ℝ) * f (d i) - ∫ x in B i, f x ∂ν| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : Fin M, (η / (8 * ((M : ℝ) + 1)) + δ * ν.real (B i)) :=
          Finset.sum_le_sum fun i _ ↦ h_cell i
      _ = (M : ℝ) * (η / (8 * ((M : ℝ) + 1))) + δ * ν.real K := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
            ← Finset.mul_sum, hmeas_sum]
  have h_compl : |∫ x in Kᶜ, f x ∂ν| ≤ η / 8 := by
    calc |∫ x in Kᶜ, f x ∂ν|
        ≤ ∫ x in Kᶜ, |f x| ∂ν := by
          simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm f
      _ ≤ ∫ _ in Kᶜ, (1 : ℝ) ∂ν :=
          integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ abs_nonneg _) integrableOn_const
            (Eventually.of_forall fun x ↦ by
              simpa [Real.norm_eq_abs] using (f.norm_apply_le x).trans hf)
      _ = ν.real Kᶜ := by rw [setIntegral_const, smul_eq_mul, mul_one]
      _ ≤ η / 8 := hν_compl
  have hM_bound : (M : ℝ) * (η / (8 * ((M : ℝ) + 1))) ≤ η / 8 := by
    rw [show (M : ℝ) * (η / (8 * ((M : ℝ) + 1))) = ((M : ℝ) / ((M : ℝ) + 1)) * (η / 8) by
      field_simp]
    exact (mul_le_mul_of_nonneg_right ((div_le_one (by positivity)).mpr (by linarith))
      (by positivity)).trans_eq (one_mul _)
  have hK_bound : δ * ν.real K ≤ η / 8 := by
    have hK_le : ν.real K ≤ ν.real Set.univ + 1 :=
      (measureReal_mono (subset_univ K)).trans (by linarith)
    exact (mul_le_mul_of_nonneg_left hK_le hδ.le).trans_eq (by simp only [δ]; field_simp)
  rw [h_sum_int]; exact (abs_sub _ _).trans (by linarith)

private lemma denseRange_diracRatCombo {S : Type*} [MetricSpace S] [PolishSpace S]
    [MeasurableSpace S] [BorelSpace S] {d : ℕ → S} (hd : DenseRange d) :
    DenseRange (diracRatCombo d) := by
  rw [Metric.denseRange_iff]; intro μ ε hε
  obtain ⟨l₁, hl₁⟩ := approx_ofMeasure_diracRatCombo hd
    μ.toSignedMeasure.toJordanDecomposition.posPart (by positivity : 0 < ε / 3)
  obtain ⟨l₂, hl₂⟩ := approx_ofMeasure_diracRatCombo hd
    μ.toSignedMeasure.toJordanDecomposition.negPart (by positivity : 0 < ε / 3)
  refine ⟨l₁ ++ l₂.map fun p ↦ (-p.1, p.2), ?_⟩
  rw [diracRatCombo_append, diracRatCombo_neg, dist_comm, dist_eq_norm]
  have hμ := μ.posPart_sub_negPart.symm
  rw [FortetMourierMeasure.posPart_def, FortetMourierMeasure.negPart_def] at hμ
  rw [show diracRatCombo d l₁ + -diracRatCombo d l₂ - μ =
      (diracRatCombo d l₁ -
          FortetMourierMeasure.ofMeasure μ.toSignedMeasure.toJordanDecomposition.posPart) -
        (diracRatCombo d l₂ -
          FortetMourierMeasure.ofMeasure μ.toSignedMeasure.toJordanDecomposition.negPart) by
    nth_rw 1 [hμ]; abel]
  exact (norm_sub_le _ _).trans_lt (by linarith)

/-- The Fortet–Mourier space `FortetMourierMeasure S` is separable whenever `S` is a Polish
metric space. -/
theorem separableSpace_fortetMourierMeasure (S : Type*) [MetricSpace S] [PolishSpace S]
    [MeasurableSpace S] [BorelSpace S] :
    TopologicalSpace.SeparableSpace (FortetMourierMeasure S) := by
  rcases isEmpty_or_nonempty S with hE | hNE
  · have : Subsingleton (FortetMourierMeasure S) := ⟨fun μ ν ↦
      FortetMourierMeasure.ext_of_forall_measurableSet fun s _ ↦ by
        rw [Set.eq_empty_of_isEmpty s]
        change μ.toSignedMeasure ∅ = ν.toSignedMeasure ∅; simp⟩
    infer_instance
  · obtain ⟨d, hd⟩ := TopologicalSpace.exists_dense_seq S
    exact ⟨⟨Set.range (diracRatCombo d), Set.countable_range _, denseRange_diracRatCombo hd⟩⟩

private lemma secondCountable_fortetMourierMeasure (S : Type*) [MetricSpace S] [PolishSpace S]
    [MeasurableSpace S] [BorelSpace S] :
    SecondCountableTopology (FortetMourierMeasure S) := by
  have := separableSpace_fortetMourierMeasure S
  exact UniformSpace.secondCountable_of_separable (FortetMourierMeasure S)

/-- The completion `FortetMourierCompletion S` is separable whenever `S` is a Polish metric
space. -/
theorem separableSpace_fortetMourierCompletion (S : Type*) [MetricSpace S] [PolishSpace S]
    [MeasurableSpace S] [BorelSpace S] :
    TopologicalSpace.SeparableSpace (FortetMourierCompletion S) := by
  have := separableSpace_fortetMourierMeasure S
  exact UniformSpace.Completion.denseRange_coe.separableSpace
    (UniformSpace.Completion.continuous_coe _)

/-- Bounded Lipschitz map induced by a continuous linear functional on
`FortetMourierCompletion S` via evaluation on Dirac measures. -/
@[expose] def dualToBoundedLipschitz {S : Type*} [MetricSpace S] [MeasurableSpace S]
    [BorelSpace S] (Φ : StrongDual ℝ (FortetMourierCompletion S)) : BoundedLipschitzMap S ℝ :=
  BoundedLipschitzMap.ofLipschitzBound
    (fun x ↦ Φ (FortetMourierMeasure.toCompletionₗᵢ (FortetMourierMeasure.dirac x)))
    (LipschitzWith.of_dist_le_mul (K := ‖Φ‖₊) fun x y ↦ by
      rw [Real.dist_eq, ← map_sub, ← map_sub, coe_nnNorm]
      calc |Φ (FortetMourierMeasure.toCompletionₗᵢ
              (FortetMourierMeasure.dirac x - FortetMourierMeasure.dirac y))|
          ≤ ‖Φ‖ * ‖FortetMourierMeasure.toCompletionₗᵢ
              (FortetMourierMeasure.dirac x - FortetMourierMeasure.dirac y)‖ := Φ.le_opNorm _
        _ = ‖Φ‖ * ‖FortetMourierMeasure.dirac x - FortetMourierMeasure.dirac y‖ := by
            rw [FortetMourierMeasure.toCompletionₗᵢ.norm_map]
        _ ≤ ‖Φ‖ * dist x y :=
            mul_le_mul_of_nonneg_left (norm_dirac_sub_dirac_le x y) (norm_nonneg Φ))
    ‖Φ‖ (fun x ↦
      (Φ.le_opNorm _).trans_eq (by
        rw [FortetMourierMeasure.toCompletionₗᵢ.norm_map,
          FortetMourierMeasure.norm_dirac, mul_one]))

theorem dualToBoundedLipschitz_def {S : Type*} [MetricSpace S] [MeasurableSpace S] [BorelSpace S]
    (Φ : StrongDual ℝ (FortetMourierCompletion S)) :
    (dualToBoundedLipschitz Φ : S → ℝ) =
      fun x ↦ Φ (FortetMourierMeasure.toCompletionₗᵢ (FortetMourierMeasure.dirac x)) := rfl

@[simp, grind =]
theorem dualToBoundedLipschitz_apply {S : Type*} [MetricSpace S] [MeasurableSpace S]
    [BorelSpace S] (Φ : StrongDual ℝ (FortetMourierCompletion S)) (x : S) :
    dualToBoundedLipschitz Φ x =
      Φ (FortetMourierMeasure.toCompletionₗᵢ (FortetMourierMeasure.dirac x)) := rfl

/-- Every continuous linear functional `Φ` on `FortetMourierCompletion S` acts on measures in
`FortetMourierMeasure S` by integrating `dualToBoundedLipschitz Φ`. -/
theorem dual_toCompletionₗᵢ_eq_integral {S : Type*} [MetricSpace S] [PolishSpace S]
    [MeasurableSpace S] [BorelSpace S] (Φ : StrongDual ℝ (FortetMourierCompletion S))
    (μ : FortetMourierMeasure S) :
    Φ (FortetMourierMeasure.toCompletionₗᵢ μ) = μ.integral (dualToBoundedLipschitz Φ) := by
  rcases isEmpty_or_nonempty S with hE | hNE
  · have hμ : μ = 0 := FortetMourierMeasure.ext_of_forall_measurableSet fun s _ ↦ by
      rw [Set.eq_empty_of_isEmpty s]
      change μ.toSignedMeasure ∅ = (0 : FortetMourierMeasure S).toSignedMeasure ∅; simp
    subst hμ; simp
  · obtain ⟨d, hd⟩ := TopologicalSpace.exists_dense_seq S
    refine congrFun ((denseRange_diracRatCombo hd).equalizer
      (Φ.continuous.comp FortetMourierMeasure.toCompletionₗᵢ.continuous)
      (FortetMourierMeasure.continuous_integral_boundedLipschitz _) (funext fun l ↦ ?_)) μ
    induction l with
    | nil =>
      change Φ (FortetMourierMeasure.toCompletionₗᵢ 0) =
        (0 : FortetMourierMeasure S).integral (dualToBoundedLipschitz Φ)
      simp
    | cons p t ih =>
      simp only [Function.comp_apply, diracRatCombo, List.map_cons, List.sum_cons] at ih ⊢
      rw [map_add, map_add, ih, map_smul, map_smul, smul_eq_mul,
        FortetMourierMeasure.integral_add_boundedLipschitz,
        FortetMourierMeasure.integral_smul_boundedLipschitz,
        FortetMourierMeasure.integral_dirac (dualToBoundedLipschitz Φ).continuous.measurable,
        dualToBoundedLipschitz_apply]

end SeparabilityAndDual

section JordanMeasurability

private lemma posPart_neg_eq_negPart {S : Type*} [MeasurableSpace S]
    (μ : FortetMourierMeasure S) : (-μ).posPart = μ.negPart := by
  refine FortetMourierMeasure.ext_of_forall_measurableSet fun s hs ↦ ?_
  rw [FortetMourierMeasure.posPart_def, FortetMourierMeasure.negPart_def,
    FortetMourierMeasure.ofMeasure_apply hs, FortetMourierMeasure.ofMeasure_apply hs]
  simp only [FortetMourierMeasure.toSignedMeasure_neg, SignedMeasure.toJordanDecomposition_neg,
    JordanDecomposition.neg_posPart]

private lemma posPart_integral_eq_sSup_boundedLipschitz {S : Type*} [MetricSpace S] [PolishSpace S]
    [MeasurableSpace S] [BorelSpace S] (μ : FortetMourierMeasure S)
    (f : BoundedLipschitzMap S ℝ) (hf0 : ∀ x, 0 ≤ f x) :
    μ.posPart.integral f = sSup {r : ℝ | ∃ g : BoundedLipschitzMap S ℝ,
      (∀ x, 0 ≤ g x) ∧ (∀ x, g x ≤ f x) ∧ μ.integral g = r} := by
  let μp := μ.toSignedMeasure.toJordanDecomposition.posPart
  let μn := μ.toSignedMeasure.toJordanDecomposition.negPart
  let T : Set ℝ := {r : ℝ | ∃ g : BoundedLipschitzMap S ℝ,
    (∀ x, 0 ≤ g x) ∧ (∀ x, g x ≤ f x) ∧ μ.integral g = r}
  have hT_ne : T.Nonempty := ⟨0, 0, fun _ ↦ le_rfl, hf0, by
    rw [show (⇑(0 : BoundedLipschitzMap S ℝ) : S → ℝ) = 0 from funext fun _ ↦ rfl]
    simp [FortetMourierMeasure.integral_def]⟩
  have hpos_int (h : S → ℝ) : μ.posPart.integral h = ∫ x, h x ∂μp := by
    rw [FortetMourierMeasure.posPart_def, FortetMourierMeasure.integral_ofMeasure]
  have hf_int_p := integrable_of_abs_le μp f.continuous.aestronglyMeasurable
    fun x ↦ by simpa [Real.norm_eq_abs] using f.norm_apply_le x
  have hf_int_n := integrable_of_abs_le μn f.continuous.aestronglyMeasurable
    fun x ↦ by simpa [Real.norm_eq_abs] using f.norm_apply_le x
  have hT_ub : ∀ r ∈ T, r ≤ μ.posPart.integral f := by
    rintro _ ⟨g, hg0, hgf, rfl⟩
    have hg_int_p := integrable_of_abs_le μp g.continuous.aestronglyMeasurable
      fun x ↦ by simpa [Real.norm_eq_abs] using g.norm_apply_le x
    rw [hpos_int, FortetMourierMeasure.integral_def]
    linarith [integral_nonneg (f := fun x ↦ g x) hg0 (μ := μn), integral_mono hg_int_p hf_int_p hgf]
  refine le_antisymm ?_ (csSup_le hT_ne hT_ub)
  have hT_bdd : BddAbove T := ⟨μ.posPart.integral f, hT_ub⟩
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  let hms := μ.toSignedMeasure.toJordanDecomposition.mutuallySingular
  let M : ℝ := ‖f‖ + 1
  have hM : 0 < M := by positivity
  have hf_le_M (x : S) : f x ≤ M :=
    (le_abs_self (f x)).trans
      ((by simpa [Real.norm_eq_abs] using f.norm_apply_le x : |f x| ≤ ‖f‖).trans (by linarith))
  let δ : ℝ := ε / (4 * M)
  have hδ : 0 < δ := by positivity
  have hδ_ne : ENNReal.ofReal δ ≠ 0 := (ENNReal.ofReal_pos.mpr hδ).ne'
  obtain ⟨K, hKAc, hKc, hK_lt⟩ := MeasurableSet.exists_isCompact_sdiff_lt (μ := μp)
    hms.measurableSet_nullSet.compl (measure_ne_top _ _) hδ_ne
  obtain ⟨U, hKU, hUo, hU_lt⟩ := Set.exists_isOpen_lt_add K (measure_ne_top μn K) hδ_ne
  rw [measure_mono_null hKAc hms.measure_compl_nullSet, zero_add] at hU_lt
  have hμp_compl : μp.real Kᶜ ≤ δ := by
    classical
    have hsub : Kᶜ ⊆ hms.nullSet ∪ (hms.nullSetᶜ \ K) := fun x hx ↦
      if hxA : x ∈ hms.nullSet then Or.inl hxA else Or.inr ⟨hxA, hx⟩
    have hle : μp Kᶜ ≤ ENNReal.ofReal δ :=
      (measure_mono hsub).trans ((measure_union_le hms.nullSet (hms.nullSetᶜ \ K)).trans
        (by rw [hms.measure_nullSet, zero_add]; exact hK_lt.le))
    rw [measureReal_def]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle).trans_eq (ENNReal.toReal_ofReal hδ.le)
  have hμn_U : μn.real U ≤ δ := by
    rw [measureReal_def]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hU_lt.le).trans_eq
      (ENNReal.toReal_ofReal hδ.le)
  have hMδ : M * δ = ε / 4 := by simp only [δ]; field_simp
  by_cases hU_univ : U = Set.univ
  · subst hU_univ
    have hfn : ∫ x, f x ∂μn ≤ M * δ :=
      (integral_mono hf_int_n (integrable_const M) hf_le_M).trans
        (by rw [integral_const, smul_eq_mul, mul_comm]; exact mul_le_mul_of_nonneg_left hμn_U hM.le)
    have hsup : μ.integral f ≤ sSup T := le_csSup hT_bdd ⟨f, hf0, fun _ ↦ le_rfl, rfl⟩
    rw [hpos_int]; rw [FortetMourierMeasure.integral_def] at hsup; linarith
  · have hUc_ne : Uᶜ.Nonempty := Set.nonempty_iff_ne_empty.mpr fun h ↦
      hU_univ (Set.compl_empty_iff.mp h)
    obtain ⟨r, hr_pos, hr_dist⟩ := Metric.exists_pos_forall_lt_edist hKc hUo.isClosed_compl
      (disjoint_compl_right.mono_left hKU)
    have hr_real : (0 : ℝ) < (r : ℝ) := hr_pos
    let χ : BoundedLipschitzMap S ℝ := BoundedLipschitzMap.thickenedIndicator hr_real K
    let g : BoundedLipschitzMap S ℝ := f * χ
    have hg0 : ∀ x, 0 ≤ g x := fun x ↦ mul_nonneg (hf0 x) (NNReal.coe_nonneg _)
    have hgf : ∀ x, g x ≤ f x := fun x ↦ by
      rw [BoundedLipschitzMap.mul_apply]
      exact mul_le_of_le_one_right (hf0 x) (mod_cast thickenedIndicator_le_one hr_real K x)
    have h_thick_sub : Metric.thickening (r : ℝ) K ⊆ U := fun y hy ↦ by
      obtain ⟨x, hxK, hyx⟩ := Metric.mem_thickening_iff.mp hy
      by_contra hyU
      have hed : edist x y < ((r : ℝ≥0) : ℝ≥0∞) := by
        rw [edist_comm, edist_dist, ← ENNReal.ofReal_coe_nnreal]
        exact (ENNReal.ofReal_lt_ofReal_iff hr_real).mpr hyx
      exact (hr_dist x hxK y hyU).not_gt hed
    have hg_eq_on_K : ∀ x ∈ K, f x - g x = 0 := fun x hx ↦ by
      dsimp only [g, χ]
      rw [BoundedLipschitzMap.mul_apply, BoundedLipschitzMap.thickenedIndicator_apply,
        thickenedIndicator_one hr_real K hx, NNReal.coe_one, mul_one, sub_self]
    have hg_zero_out : ∀ x ∈ Uᶜ, g x = 0 := fun x hx ↦ by
      dsimp only [g, χ]
      rw [BoundedLipschitzMap.mul_apply, BoundedLipschitzMap.thickenedIndicator_apply,
        thickenedIndicator_zero hr_real K (fun h ↦ hx (h_thick_sub h)), NNReal.coe_zero, mul_zero]
    have hg_int_p := integrable_of_abs_le μp g.continuous.aestronglyMeasurable
      fun x ↦ by simpa [Real.norm_eq_abs] using g.norm_apply_le x
    have hg_int_n := integrable_of_abs_le μn g.continuous.aestronglyMeasurable
      fun x ↦ by simpa [Real.norm_eq_abs] using g.norm_apply_le x
    have h_err_p : ∫ x, (f x - g x) ∂μp ≤ M * δ := by
      have hsplit := integral_add_compl hKc.measurableSet (hf_int_p.sub hg_int_p)
      simp only [Pi.sub_apply] at hsplit
      rw [← hsplit, setIntegral_eq_zero_of_forall_eq_zero hg_eq_on_K, zero_add]
      exact (integral_mono (hf_int_p.sub hg_int_p).integrableOn
        (integrableOn_const (C := M) (hs := (measure_ne_top μp _)))
        fun x ↦ by change f x - g x ≤ M; linarith [hg0 x, hf_le_M x]).trans
        (by
          rw [setIntegral_const, smul_eq_mul, mul_comm]
          exact mul_le_mul_of_nonneg_left hμp_compl hM.le)
    have h_err_n : ∫ x, g x ∂μn ≤ M * δ := by
      have hsplit := integral_add_compl hUo.measurableSet hg_int_n
      rw [← hsplit, setIntegral_eq_zero_of_forall_eq_zero hg_zero_out, add_zero]
      exact (integral_mono hg_int_n.integrableOn integrableOn_const
        fun x ↦ (hgf x).trans (hf_le_M x)).trans
        (by
          rw [setIntegral_const, smul_eq_mul, mul_comm]
          exact mul_le_mul_of_nonneg_left hμn_U hM.le)
    have h_diff : μ.posPart.integral f - μ.integral g ≤ ε / 2 := by
      rw [hpos_int, FortetMourierMeasure.integral_def]
      have := integral_sub hf_int_p hg_int_p; linarith
    have hsup : μ.integral g ≤ sSup T := le_csSup hT_bdd ⟨g, hg0, hgf, rfl⟩
    linarith

private lemma measurable_integral_posPart_boundedLipschitz {S : Type*} [MetricSpace S]
    [PolishSpace S] [MeasurableSpace S] [BorelSpace S] (f : BoundedLipschitzMap S ℝ)
    (hf0 : ∀ x, 0 ≤ f x) :
    Measurable (fun μ : FortetMourierMeasure S ↦ μ.posPart.integral f) := by
  refine LowerSemicontinuous.measurable (lowerSemicontinuous_iff_isOpen_preimage.mpr fun y ↦ ?_)
  have heq : (fun μ : FortetMourierMeasure S ↦ μ.posPart.integral f) ⁻¹' Ioi y =
      ⋃ (g : BoundedLipschitzMap S ℝ) (_ : (∀ x, 0 ≤ g x) ∧ (∀ x, g x ≤ f x)),
        (fun μ : FortetMourierMeasure S ↦ μ.integral g) ⁻¹' Ioi y := by
    ext μ; simp only [mem_preimage, mem_Ioi, mem_iUnion]
    let T : Set ℝ := {r : ℝ | ∃ g : BoundedLipschitzMap S ℝ,
      (∀ x, 0 ≤ g x) ∧ (∀ x, g x ≤ f x) ∧ μ.integral g = r}
    have hT_ne : T.Nonempty := ⟨0, 0, fun _ ↦ le_rfl, hf0, by
      rw [show (⇑(0 : BoundedLipschitzMap S ℝ) : S → ℝ) = 0 from funext fun _ ↦ rfl]
      simp [FortetMourierMeasure.integral_def]⟩
    have hT_bdd : BddAbove T := ⟨μ.posPart.integral f, by
      rintro _ ⟨g, hg0, hgf, rfl⟩
      rw [FortetMourierMeasure.posPart_def, FortetMourierMeasure.integral_ofMeasure,
        FortetMourierMeasure.integral_def]
      have hgp := integral_mono
        (integrable_of_abs_le μ.toSignedMeasure.toJordanDecomposition.posPart
          g.continuous.aestronglyMeasurable
          fun x ↦ by simpa [Real.norm_eq_abs] using g.norm_apply_le x)
        (integrable_of_abs_le μ.toSignedMeasure.toJordanDecomposition.posPart
          f.continuous.aestronglyMeasurable
          fun x ↦ by simpa [Real.norm_eq_abs] using f.norm_apply_le x) hgf
      linarith [integral_nonneg (f := fun x ↦ g x) hg0
        (μ := μ.toSignedMeasure.toJordanDecomposition.negPart)]⟩
    rw [posPart_integral_eq_sSup_boundedLipschitz μ f hf0, lt_csSup_iff hT_bdd hT_ne]
    exact ⟨fun ⟨_, ⟨g, hg0, hgf, rfl⟩, hy⟩ ↦ ⟨g, ⟨hg0, hgf⟩, hy⟩,
      fun ⟨g, ⟨hg0, hgf⟩, hy⟩ ↦ ⟨μ.integral g, ⟨g, hg0, hgf, rfl⟩, hy⟩⟩
  rw [heq]
  exact isOpen_iUnion fun g ↦ isOpen_iUnion fun _ ↦
    isOpen_Ioi.preimage (FortetMourierMeasure.continuous_integral_boundedLipschitz g)

private lemma measurable_integral_posPart_of_continuous_nonneg {S : Type*} [MetricSpace S]
    [PolishSpace S] [MeasurableSpace S] [BorelSpace S] {f : S → ℝ}
    (hf_cont : Continuous f) (hf_bdd : ∃ C, ∀ x, |f x| ≤ C) (hf0 : ∀ x, 0 ≤ f x) :
    Measurable (fun μ : FortetMourierMeasure S ↦ μ.posPart.integral f) := by
  rcases isEmpty_or_nonempty S with hE | hNE
  · have hconst : (fun μ : FortetMourierMeasure S ↦ μ.posPart.integral f) = fun _ ↦ 0 := by
      ext μ; rw [FortetMourierMeasure.posPart_def, FortetMourierMeasure.integral_ofMeasure]
      have hμ0 : μ.toSignedMeasure.toJordanDecomposition.posPart = 0 :=
        Measure.ext fun s _ ↦ by rw [Set.eq_empty_of_isEmpty s]; simp
      simp [hμ0]
    rw [hconst]; exact measurable_const
  · obtain ⟨C, hC⟩ := hf_bdd
    have hC0 : 0 ≤ C := (abs_nonneg (f (Classical.arbitrary S))).trans (hC _)
    let fnFun : ℕ → S → ℝ := fun n x ↦ ⨅ y : S, f y + ((n : ℝ) + 1) * dist x y
    have hbdd_below (n : ℕ) (x : S) :
        BddBelow (range fun y : S ↦ f y + ((n : ℝ) + 1) * dist x y) :=
      ⟨0, fun _ ⟨y, hy⟩ ↦ hy ▸ add_nonneg (hf0 y) (mul_nonneg (by positivity) dist_nonneg)⟩
    have hfn_nonneg (n : ℕ) (x : S) : 0 ≤ fnFun n x :=
      le_ciInf fun y ↦ add_nonneg (hf0 y) (mul_nonneg (by positivity) dist_nonneg)
    have hfn_le (n : ℕ) (x : S) : fnFun n x ≤ f x :=
      (ciInf_le (hbdd_below n x) x).trans_eq (by simp)
    have hfn_bdd (n : ℕ) (x : S) : ‖fnFun n x‖ ≤ C := by
      rw [Real.norm_eq_abs, abs_of_nonneg (hfn_nonneg n x)]
      exact (hfn_le n x).trans ((le_abs_self _).trans (hC x))
    have hfn_lip (n : ℕ) : LipschitzWith (n + 1 : ℝ≥0) (fnFun n) :=
      LipschitzWith.of_dist_le_mul fun x₁ x₂ ↦ by
        have h_le (a b : S) : fnFun n a - fnFun n b ≤ ((n : ℝ) + 1) * dist a b := by
          rw [sub_le_iff_le_add, ← sub_le_iff_le_add']
          refine le_ciInf fun y ↦ sub_le_iff_le_add.mpr ?_
          calc fnFun n a ≤ f y + ((n : ℝ) + 1) * dist a y := ciInf_le (hbdd_below n a) y
            _ ≤ f y + ((n : ℝ) + 1) * (dist b y + dist a b) := by
                gcongr; simpa [add_comm] using dist_triangle a b y
            _ = (f y + ((n : ℝ) + 1) * dist b y) + ((n : ℝ) + 1) * dist a b := by ring
        rw [Real.dist_eq, abs_le]
        have h21 := h_le x₂ x₁; rw [dist_comm x₂ x₁] at h21
        exact ⟨by exact_mod_cast (by linarith :
            -(((n : ℝ) + 1) * dist x₁ x₂) ≤ fnFun n x₁ - fnFun n x₂),
          by exact_mod_cast h_le x₁ x₂⟩
    let fn (n : ℕ) : BoundedLipschitzMap S ℝ :=
      BoundedLipschitzMap.ofLipschitzBound (fnFun n) (hfn_lip n) C (hfn_bdd n)
    have hfn_tendsto (x : S) : Tendsto (fun n : ℕ ↦ fn n x) atTop (𝓝 (f x)) := by
      rw [Metric.tendsto_atTop]; intro ε hε
      obtain ⟨δ, hδ, hδ_cont⟩ :=
        Metric.continuousAt_iff.mp hf_cont.continuousAt (ε / 2) (half_pos hε)
      obtain ⟨N, hN⟩ := exists_nat_gt ((C + 1) / δ)
      refine ⟨N, fun n hn ↦ ?_⟩
      have hn1 : (C + 1) / δ < (n : ℝ) + 1 :=
        lt_of_lt_of_le hN (by exact_mod_cast Nat.le_succ_of_le hn)
      have h_pt : f x - ε / 2 ≤ fnFun n x := le_ciInf fun y ↦ by
        by_cases hxy : dist y x < δ
        · have hdiff := hδ_cont hxy; rw [Real.dist_eq, abs_sub_lt_iff] at hdiff
          linarith [mul_nonneg (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1)
            (dist_nonneg (x := x) (y := y))]
        · have hge_δ : δ ≤ dist x y := by simpa [dist_comm] using not_lt.mp hxy
          have hmul : C + 1 ≤ ((n : ℝ) + 1) * dist x y :=
            (mul_le_mul hn1.le hge_δ hδ.le (by positivity)).trans_eq' (by field_simp)
          linarith [hf0 y, (le_abs_self (f x)).trans (hC x)]
      rw [BoundedLipschitzMap.ofLipschitzBound_apply, Real.dist_eq, abs_lt]
      exact ⟨by linarith, sub_lt_iff_lt_add.mpr ((hfn_le n x).trans_lt (lt_add_of_pos_left _ hε))⟩
    refine measurable_of_tendsto_metrizable
      (fun n ↦ measurable_integral_posPart_boundedLipschitz (fn n) (hfn_nonneg n))
      (tendsto_pi_nhds.mpr fun μ ↦ ?_)
    simp_rw [FortetMourierMeasure.posPart_def, FortetMourierMeasure.integral_ofMeasure]
    exact tendsto_integral_of_dominated_convergence (fun _ ↦ C)
      (fun n ↦ (fn n).continuous.aestronglyMeasurable) (integrable_const C)
      (fun n ↦ Eventually.of_forall fun x ↦ by
        rw [BoundedLipschitzMap.ofLipschitzBound_apply]; exact hfn_bdd n x)
      (Eventually.of_forall hfn_tendsto)

private lemma measurable_integral_posPart_of_continuous {S : Type*} [MetricSpace S] [PolishSpace S]
    [MeasurableSpace S] [BorelSpace S] {f : S → ℝ}
    (hf_cont : Continuous f) (hf_bdd : ∃ C, ∀ x, |f x| ≤ C) :
    Measurable (fun μ : FortetMourierMeasure S ↦ μ.posPart.integral f) := by
  obtain ⟨C, hC⟩ := hf_bdd
  let fpos : S → ℝ := fun x ↦ max (f x) 0
  let fneg : S → ℝ := fun x ↦ max (-f x) 0
  have hfpos_le (x : S) : |fpos x| ≤ max C 0 := by
    rw [abs_of_nonneg (le_max_right _ _)]
    exact max_le_max ((le_abs_self _).trans (hC x)) le_rfl
  have hfneg_le (x : S) : |fneg x| ≤ max C 0 := by
    rw [abs_of_nonneg (le_max_right _ _)]
    exact max_le_max ((neg_le_abs _).trans (hC x)) le_rfl
  have heq : (fun μ : FortetMourierMeasure S ↦ μ.posPart.integral f) =
      fun μ : FortetMourierMeasure S ↦ μ.posPart.integral fpos - μ.posPart.integral fneg := by
    ext μ
    rw [FortetMourierMeasure.posPart_def, FortetMourierMeasure.integral_ofMeasure,
      FortetMourierMeasure.integral_ofMeasure, FortetMourierMeasure.integral_ofMeasure]
    have hsub := integral_sub
      (integrable_of_abs_le (μ.toSignedMeasure.toJordanDecomposition.posPart)
        (hf_cont.max continuous_const).aestronglyMeasurable hfpos_le)
      (integrable_of_abs_le (μ.toSignedMeasure.toJordanDecomposition.posPart)
        (hf_cont.neg.max continuous_const).aestronglyMeasurable hfneg_le)
    simp only [Pi.neg_apply] at hsub
    dsimp only [fpos, fneg]; rw [← hsub]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rcases le_total 0 (f x) with hx | hx
    · rw [max_eq_left hx, max_eq_right (neg_nonpos.mpr hx), sub_zero]
    · rw [max_eq_right hx, max_eq_left (neg_nonneg.mpr hx), zero_sub, neg_neg]
  rw [heq]
  exact (measurable_integral_posPart_of_continuous_nonneg (hf_cont.max continuous_const)
      ⟨max C 0, hfpos_le⟩ fun _ ↦ le_max_right _ _).sub
    (measurable_integral_posPart_of_continuous_nonneg (hf_cont.neg.max continuous_const)
      ⟨max C 0, hfneg_le⟩ fun _ ↦ le_max_right _ _)

/-- **Lemma A.1 (`lem:Jordan is measurable`)**: for every bounded Borel measurable function
`f : S → ℝ` on a Polish metric space `S`, the map `μ ↦ μ.posPart.integral f` is Borel
measurable on `FortetMourierMeasure S`. -/
theorem measurable_integral_posPart_of_bounded_measurable {S : Type*} [MetricSpace S]
    [PolishSpace S] [MeasurableSpace S] [BorelSpace S] {f : S → ℝ}
    (hf_meas : Measurable f) (hf_bdd : ∃ C, ∀ x, |f x| ≤ C) :
    Measurable (fun μ : FortetMourierMeasure S ↦ μ.posPart.integral f) := by
  refine ProbabilityTheory.monotoneClass_bounded_measurable
    (P := fun g : S → ℝ ↦ Measurable (fun μ : FortetMourierMeasure S ↦ μ.posPart.integral g))
    (fun _ hg_cont hg_bdd ↦ measurable_integral_posPart_of_continuous hg_cont hg_bdd)
    (fun g₁ g₂ hg₁m ⟨_, hC₁⟩ hg₂m ⟨_, hC₂⟩ hP₁ hP₂ ↦ ?_)
    (fun c g _ _ hP ↦ ?_)
    (fun g_seq g hg_m ⟨C, hC⟩ hP hlim ↦ measurable_of_tendsto_metrizable hP
      (tendsto_pi_nhds.mpr fun μ ↦ by
        simp_rw [FortetMourierMeasure.posPart_def, FortetMourierMeasure.integral_ofMeasure]
        exact tendsto_integral_of_dominated_convergence (fun _ ↦ C)
          (fun n ↦ (hg_m n).aestronglyMeasurable) (integrable_const C)
          (fun n ↦ Eventually.of_forall fun x ↦ by simpa [Real.norm_eq_abs] using hC n x)
          (Eventually.of_forall hlim)))
    f hf_meas hf_bdd
  · have heq : (fun μ : FortetMourierMeasure S ↦ μ.posPart.integral (fun x ↦ g₁ x + g₂ x)) =
        fun μ : FortetMourierMeasure S ↦ μ.posPart.integral g₁ + μ.posPart.integral g₂ := by
      ext μ
      rw [FortetMourierMeasure.posPart_def, FortetMourierMeasure.integral_ofMeasure,
        FortetMourierMeasure.integral_ofMeasure, FortetMourierMeasure.integral_ofMeasure]
      exact integral_add (integrable_of_abs_le _ hg₁m.aestronglyMeasurable hC₁)
        (integrable_of_abs_le _ hg₂m.aestronglyMeasurable hC₂)
    rw [heq]; exact hP₁.add hP₂
  · have heq : (fun μ : FortetMourierMeasure S ↦ μ.posPart.integral (fun x ↦ c * g x)) =
        fun μ : FortetMourierMeasure S ↦ c * μ.posPart.integral g := by
      ext μ; exact μ.posPart.integral_smul_right c g
    rw [heq]; exact measurable_const.mul hP

/-- For every bounded Borel measurable function `f : S → ℝ` on a Polish metric space `S`,
`μ ↦ μ.negPart.integral f` is Borel measurable on `FortetMourierMeasure S`. -/
theorem measurable_integral_negPart_of_bounded_measurable {S : Type*} [MetricSpace S]
    [PolishSpace S] [MeasurableSpace S] [BorelSpace S] {f : S → ℝ}
    (hf_meas : Measurable f) (hf_bdd : ∃ C, ∀ x, |f x| ≤ C) :
    Measurable (fun μ : FortetMourierMeasure S ↦ μ.negPart.integral f) := by
  rw [show (fun μ : FortetMourierMeasure S ↦ μ.negPart.integral f) =
      fun μ ↦ (-μ).posPart.integral f from funext fun μ ↦ by rw [posPart_neg_eq_negPart]]
  exact (measurable_integral_posPart_of_bounded_measurable hf_meas hf_bdd).comp
    continuous_neg.measurable

/-- For every bounded Borel measurable function `f : S → ℝ` on a Polish metric space `S`,
`μ ↦ μ.integral f` is Borel measurable on `FortetMourierMeasure S`. -/
theorem measurable_integral_of_bounded_measurable {S : Type*} [MetricSpace S]
    [PolishSpace S] [MeasurableSpace S] [BorelSpace S] {f : S → ℝ}
    (hf_meas : Measurable f) (hf_bdd : ∃ C, ∀ x, |f x| ≤ C) :
    Measurable (fun μ : FortetMourierMeasure S ↦ μ.integral f) := by
  rw [show (fun μ : FortetMourierMeasure S ↦ μ.integral f) =
      fun μ ↦ μ.posPart.integral f - μ.negPart.integral f from funext fun μ ↦ by
    rw [FortetMourierMeasure.integral_def, FortetMourierMeasure.posPart_def,
      FortetMourierMeasure.negPart_def, FortetMourierMeasure.integral_ofMeasure,
      FortetMourierMeasure.integral_ofMeasure]]
  exact (measurable_integral_posPart_of_bounded_measurable hf_meas hf_bdd).sub
    (measurable_integral_negPart_of_bounded_measurable hf_meas hf_bdd)

/-- For every Borel set `E : Set S`, `μ ↦ μ.posPart E` is Borel measurable on
`FortetMourierMeasure S`. -/
theorem measurable_posPart_apply {S : Type*} [MetricSpace S] [PolishSpace S]
    [MeasurableSpace S] [BorelSpace S] {E : Set S} (hE : MeasurableSet E) :
    Measurable (fun μ : FortetMourierMeasure S ↦ μ.posPart E) := by
  rw [show (fun μ : FortetMourierMeasure S ↦ μ.posPart E) =
      fun μ ↦ μ.posPart.integral (E.indicator 1) from funext fun μ ↦ by
    rw [FortetMourierMeasure.posPart_def, FortetMourierMeasure.ofMeasure_apply hE,
      FortetMourierMeasure.integral_ofMeasure, integral_indicator_one hE]]
  exact measurable_integral_posPart_of_bounded_measurable (measurable_const.indicator hE)
    ⟨1, fun x ↦ by by_cases hx : x ∈ E <;> simp [hx]⟩

/-- For every Borel set `E : Set S`, `μ ↦ μ.negPart E` is Borel measurable on
`FortetMourierMeasure S`. -/
theorem measurable_negPart_apply {S : Type*} [MetricSpace S] [PolishSpace S]
    [MeasurableSpace S] [BorelSpace S] {E : Set S} (hE : MeasurableSet E) :
    Measurable (fun μ : FortetMourierMeasure S ↦ μ.negPart E) := by
  rw [show (fun μ : FortetMourierMeasure S ↦ μ.negPart E) = fun μ ↦ (-μ).posPart E from
    funext fun μ ↦ by rw [posPart_neg_eq_negPart]]
  exact (measurable_posPart_apply hE).comp continuous_neg.measurable

/-- For every Borel set `E : Set S`, `μ ↦ μ E` is Borel measurable on `FortetMourierMeasure S`. -/
theorem measurable_apply {S : Type*} [MetricSpace S] [PolishSpace S]
    [MeasurableSpace S] [BorelSpace S] {E : Set S} (hE : MeasurableSet E) :
    Measurable (fun μ : FortetMourierMeasure S ↦ μ E) := by
  rw [show (fun μ : FortetMourierMeasure S ↦ μ E) = fun μ ↦ μ.posPart E - μ.negPart E from
    funext fun μ ↦ by rw [← FortetMourierMeasure.sub_apply, μ.posPart_sub_negPart]]
  exact (measurable_posPart_apply hE).sub (measurable_negPart_apply hE)

private lemma stronglyMeasurable_of_forall_dual_local {α E : Type*} {mα : MeasurableSpace α}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace.SeparableSpace E]
    {f : α → E} (hf : ∀ φ : StrongDual ℝ E, Measurable (fun x ↦ φ (f x))) :
    StronglyMeasurable f := by
  let _ : MeasurableSpace E := borel E; have _ : BorelSpace E := ⟨rfl⟩
  let d : ℕ → E := TopologicalSpace.denseSeq E
  have hd : DenseRange d := TopologicalSpace.denseRange_denseSeq E
  choose φ hφ_norm hφ_val using fun j : ℕ ↦
    (exists_dual_vector'' ℝ (d j) : ∃ φ : StrongDual ℝ E, ‖φ‖ ≤ 1 ∧ φ (d j) = ‖d j‖)
  have hnorm_eq (z : E) : ENNReal.ofReal ‖z‖ = ⨆ j : ℕ, ENNReal.ofReal (φ j z) := by
    have hle_j (j : ℕ) : φ j z ≤ ‖z‖ :=
      ((le_abs_self _).trans ((φ j).le_opNorm z)).trans
        (mul_le_of_le_one_left (norm_nonneg z) (hφ_norm j))
    have htop : (⨆ i : ℕ, ENNReal.ofReal (φ i z)) ≠ ∞ :=
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top (iSup_le fun i ↦ ENNReal.ofReal_le_ofReal (hle_j i))
    refine le_antisymm ?_ (iSup_le fun j ↦ ENNReal.ofReal_le_ofReal (hle_j j))
    rw [ENNReal.ofReal_le_iff_le_toReal htop]
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨j, hj⟩ := Metric.denseRange_iff.mp hd z (ε / 2) (half_pos hε)
    rw [dist_eq_norm] at hj
    have htri : ‖z‖ - ‖d j‖ ≤ ‖z - d j‖ := by
      simpa only [norm_sub_rev] using norm_sub_norm_le z (d j)
    have hdif : |φ j (z - d j)| ≤ ‖z - d j‖ :=
      ((φ j).le_opNorm (z - d j)).trans (mul_le_of_le_one_left (norm_nonneg _) (hφ_norm j))
    have hlin : φ j z = ‖d j‖ + φ j (z - d j) := by rw [map_sub, hφ_val j]; simp
    have h2 : φ j z ≤ (⨆ i : ℕ, ENNReal.ofReal (φ i z)).toReal := by
      by_cases hpos : 0 ≤ φ j z
      · rw [← ENNReal.toReal_ofReal hpos]
        exact ENNReal.toReal_mono htop (le_iSup (fun i : ℕ ↦ ENNReal.ofReal (φ i z)) j)
      · linarith [ENNReal.toReal_nonneg (a := ⨆ i : ℕ, ENNReal.ofReal (φ i z))]
    linarith [(neg_le_abs _).trans hdif]
  have hmeas_ball (c : E) (r : ℝ) : MeasurableSet (f ⁻¹' Metric.ball c r) := by
    have h1 : Measurable (fun x ↦ ENNReal.ofReal ‖f x - c‖) := by
      simp_rw [hnorm_eq, map_sub]
      exact Measurable.iSup fun j ↦ ENNReal.measurable_ofReal.comp ((hf (φ j)).sub measurable_const)
    have h2 : Measurable (fun x ↦ ‖f x - c‖) := by
      rw [show (fun x ↦ ‖f x - c‖) = fun x ↦ (ENNReal.ofReal ‖f x - c‖).toReal from
        funext fun x ↦ (ENNReal.toReal_ofReal (norm_nonneg _)).symm]
      exact ENNReal.measurable_toReal.comp h1
    rw [show f ⁻¹' Metric.ball c r = (fun x ↦ ‖f x - c‖) ⁻¹' Iio r by
      ext x; simp [Metric.mem_ball, dist_eq_norm]]
    exact h2 measurableSet_Iio
  refine (measurable_of_isOpen fun U hU ↦ ?_).stronglyMeasurable
  let pairs : Set (ℕ × ℚ) := {p | 0 < (p.2 : ℝ) ∧ Metric.ball (d p.1) (p.2 : ℝ) ⊆ U}
  have hU_eq : U = ⋃ p ∈ pairs, Metric.ball (d p.1) (p.2 : ℝ) := by
    ext z; simp only [mem_iUnion, exists_prop]
    refine ⟨fun hz ↦ ?_, fun ⟨p, hp, hzp⟩ ↦ hp.2 hzp⟩
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU z hz
    obtain ⟨q, hq1, _⟩ := exists_rat_btwn (show (0 : ℝ) < r / 2 by linarith)
    obtain ⟨j, hj⟩ := Metric.denseRange_iff.mp hd z (q : ℝ) hq1
    refine ⟨(j, q), ⟨hq1, fun y hy ↦ hball ?_⟩, by rwa [Metric.mem_ball]⟩
    rw [Metric.mem_ball] at hy ⊢
    calc dist y z ≤ dist y (d j) + dist (d j) z := dist_triangle _ _ _
      _ < (q : ℝ) + (q : ℝ) := add_lt_add hy (by rwa [dist_comm])
      _ < r := by linarith
  rw [hU_eq, preimage_iUnion₂]
  exact MeasurableSet.biUnion (Set.to_countable pairs) fun p _ ↦ hmeas_ball (d p.1) p.2

/-- The positive-part map `μ ↦ μ.posPart` on `FortetMourierMeasure S` is Borel measurable
for any Polish metric space `S`. -/
theorem measurable_posPart {S : Type*} [MetricSpace S] [PolishSpace S]
    [MeasurableSpace S] [BorelSpace S] :
    Measurable (FortetMourierMeasure.posPart (X := S)) := by
  have := separableSpace_fortetMourierCompletion S
  have hF_sm : StronglyMeasurable
      (fun μ : FortetMourierMeasure S ↦ FortetMourierMeasure.toCompletionₗᵢ μ.posPart) :=
    stronglyMeasurable_of_forall_dual_local fun Φ ↦ by
      rw [show (fun μ : FortetMourierMeasure S ↦
            Φ (FortetMourierMeasure.toCompletionₗᵢ μ.posPart)) =
          fun μ : FortetMourierMeasure S ↦ μ.posPart.integral (dualToBoundedLipschitz Φ) from
        funext fun μ ↦ dual_toCompletionₗᵢ_eq_integral Φ μ.posPart]
      exact measurable_integral_posPart_of_bounded_measurable
        (dualToBoundedLipschitz Φ).continuous.measurable
        ⟨‖dualToBoundedLipschitz Φ‖, fun x ↦ (dualToBoundedLipschitz Φ).norm_apply_le x⟩
  let _ : MeasurableSpace (FortetMourierCompletion S) := borel (FortetMourierCompletion S)
  have _ : BorelSpace (FortetMourierCompletion S) := ⟨rfl⟩
  refine measurable_of_isOpen fun U hU ↦ ?_
  obtain ⟨V, hVo, hVU⟩ :=
    FortetMourierMeasure.toCompletionₗᵢ.isometry.isEmbedding.isInducing.isOpen_iff.mp hU
  rw [← hVU, preimage_preimage]
  exact hF_sm.measurable hVo.measurableSet

/-- The negative-part map `μ ↦ μ.negPart` on `FortetMourierMeasure S` is Borel measurable
for any Polish metric space `S`. -/
theorem measurable_negPart {S : Type*} [MetricSpace S] [PolishSpace S]
    [MeasurableSpace S] [BorelSpace S] :
    Measurable (FortetMourierMeasure.negPart (X := S)) := by
  rw [show (FortetMourierMeasure.negPart (X := S)) = fun μ ↦ (-μ).posPart from
    funext fun μ ↦ (posPart_neg_eq_negPart μ).symm]
  exact measurable_posPart.comp continuous_neg.measurable

/-- **Lemma A.2 (`lem:measurability postive part`)**: if `f : S' → FortetMourierMeasure S` is
strongly measurable, then `s' ↦ (f s').posPart` is strongly measurable. -/
theorem stronglyMeasurable_posPart_of_stronglyMeasurable {S S' : Type*} [MetricSpace S]
    [PolishSpace S] [MeasurableSpace S] [BorelSpace S] [MeasurableSpace S']
    {f : S' → FortetMourierMeasure S} (hf : StronglyMeasurable f) :
    StronglyMeasurable (fun s' ↦ (f s').posPart) := by
  have := secondCountable_fortetMourierMeasure S
  exact (measurable_posPart.comp hf.measurable).stronglyMeasurable

/-- If `f : S' → FortetMourierMeasure S` is strongly measurable, then `s' ↦ (f s').negPart` is
strongly measurable. -/
theorem stronglyMeasurable_negPart_of_stronglyMeasurable {S S' : Type*} [MetricSpace S]
    [PolishSpace S] [MeasurableSpace S] [BorelSpace S] [MeasurableSpace S']
    {f : S' → FortetMourierMeasure S} (hf : StronglyMeasurable f) :
    StronglyMeasurable (fun s' ↦ (f s').negPart) := by
  have := secondCountable_fortetMourierMeasure S
  exact (measurable_negPart.comp hf.measurable).stronglyMeasurable

/-- If `f : S' → FortetMourierMeasure S` is `ν`-a.e. strongly measurable, then
`s' ↦ (f s').posPart` is `ν`-a.e. strongly measurable. -/
theorem aestronglyMeasurable_posPart_of_aestronglyMeasurable {S S' : Type*} [MetricSpace S]
    [PolishSpace S] [MeasurableSpace S] [BorelSpace S] [MeasurableSpace S'] {ν : Measure S'}
    {f : S' → FortetMourierMeasure S} (hf : AEStronglyMeasurable f ν) :
    AEStronglyMeasurable (fun s' ↦ (f s').posPart) ν := by
  have := secondCountable_fortetMourierMeasure S
  exact (measurable_posPart.comp_aemeasurable hf.aemeasurable).aestronglyMeasurable

/-- If `f : S' → FortetMourierMeasure S` is `ν`-a.e. strongly measurable, then
`s' ↦ (f s').negPart` is `ν`-a.e. strongly measurable. -/
theorem aestronglyMeasurable_negPart_of_aestronglyMeasurable {S S' : Type*} [MetricSpace S]
    [PolishSpace S] [MeasurableSpace S] [BorelSpace S] [MeasurableSpace S'] {ν : Measure S'}
    {f : S' → FortetMourierMeasure S} (hf : AEStronglyMeasurable f ν) :
    AEStronglyMeasurable (fun s' ↦ (f s').negPart) ν := by
  have := secondCountable_fortetMourierMeasure S
  exact (measurable_negPart.comp_aemeasurable hf.aemeasurable).aestronglyMeasurable

end JordanMeasurability

end Papers.arxiv_2501_18026
