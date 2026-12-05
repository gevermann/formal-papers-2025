module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Artavazd Maranjyan, Peter Richtárik,
   "Ringleader ASGD: The First Asynchronous SGD with Optimal Time Complexity under Data
   Heterogeneity", arXiv:2509.22860, https://arxiv.org/abs/2509.22860. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_22860.IterateUpdates
public import Papers.arxiv_2509_22860.SmoothnessHierarchy
public import Mathlib.MeasureTheory.Function.L2Space

import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.Probability.Independence.InfinitePi
import TauCeti.Probability.Moments.SampleMean
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Harmonic-Mean Minibatch Variance Bound and `L²` Propagation

Establishes the harmonic-mean minibatch variance bound (Lemma C.1), the zero conditional
cross-inner-product identity against round-start random vectors, and `L²` / integrability
propagation across all Ringleader ASGD iterates under joint smoothness and standard Lean axioms.

## Main declarations

- **Minibatch variance bound & zero cross-inner-product**:
  `Papers.arxiv_2509_22860.measurable_grad_localObj`,
  `Papers.arxiv_2509_22860.integrable_ringleaderGradEst_sub_sq`,
  `Papers.arxiv_2509_22860.memLp_centered_gradEst`,
  `Papers.arxiv_2509_22860.ringleaderGradEst_variance_le`,
  `Papers.arxiv_2509_22860.ringleaderGradEst_variance_le_inf`,
  `Papers.arxiv_2509_22860.integral_inner_gradEst_sub_eq_zero_of_roundStart`.
- **`L²` and integrability propagation under joint smoothness**:
  `Papers.arxiv_2509_22860.memLp_ringleaderIter`,
  `Papers.arxiv_2509_22860.memLp_grad_localObj_ringleaderIter`,
  `Papers.arxiv_2509_22860.memLp_grad_globalObj_ringleaderIter`,
  `Papers.arxiv_2509_22860.memLp_ringleaderGradEst`,
  `Papers.arxiv_2509_22860.integrable_norm_grad_globalObj_sq`,
  `Papers.arxiv_2509_22860.integrable_globalObj_ringleaderIter`,
  `Papers.arxiv_2509_22860.integral_inner_grad_roundStart_gradEst_sub_eq_zero`.

## Source correspondence

- `paper.tex` (`arXiv:2509.22860`), Appendix C.1, Lemma `lemma:variance`, and Appendix C.2
  (`proof:descent`) conditional expectation identity with respect to the round-start sigma-field.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2509_22860

open Filter InnerProductSpace MeasureTheory ProbabilityTheory Set
open scoped ENNReal RealInnerProductSpace

/-! ### Conditional Minibatch Variance Bound and Zero Cross-Inner-Product -/

section VarianceAndOrthogonality

private theorem memLp_sum {Ω ι E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    {P : Measure Ω} {p : ℝ≥0∞} (s : Finset ι) {f : ι → Ω → E}
    (hf : ∀ a ∈ s, MemLp (f a) p P) :
    MemLp (fun ω ↦ ∑ a ∈ s, f a ω) p P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [show (fun ω ↦ ∑ b ∈ insert a s, f b ω) = fun ω ↦ f a ω + ∑ b ∈ s, f b ω from
      funext fun _ ↦ Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

/-- Under `BoundedStochasticVariance`, every local gradient `gradient (localObj loss μ i)` is
Borel-measurable on `ℝ^d`. -/
theorem measurable_grad_localObj {n d : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    {loss : Fin n → EuclideanSpace ℝ (Fin d) → Ξ → ℝ}
    {μ : Fin n → Measure Ξ} [∀ i, IsProbabilityMeasure (μ i)] {σ : ℝ}
    (hvar : BoundedStochasticVariance loss μ σ) (i : Fin n) :
    Measurable (gradient (localObj loss μ i)) := by
  rcases boundedStochasticVariance_iff.1 hvar with ⟨_, _, hmeas, _, hunb, _, _⟩
  rw [show gradient (localObj loss μ i) = fun x ↦ ∫ ξ, sampleGrad loss i x ξ ∂(μ i) from
    funext fun x ↦ (hunb i x).symm]
  exact ((hmeas i).stronglyMeasurable.integral_prod_right' (ν := μ i)).measurable

private def centeredSampleGrad {n d : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    (loss : Fin n → EuclideanSpace ℝ (Fin d) → Ξ → ℝ)
    (μ : Fin n → Measure Ξ) (arrival : ℕ → Fin n) (sMin : ℝ) (k : ℕ)
    (y : Fin n → EuclideanSpace ℝ (Fin d)) (i : Fin n) (ξ : Ξ) :
    EuclideanSpace ℝ (Fin d) :=
  ((batchSize arrival sMin k i : ℝ))⁻¹ •
    (sampleGrad loss i (y i) ξ - gradient (localObj loss μ i) (y i))

private theorem measurable_centeredSampleGrad {n d : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    {loss : Fin n → EuclideanSpace ℝ (Fin d) → Ξ → ℝ}
    {μ : Fin n → Measure Ξ} {σ : ℝ} (hvar : BoundedStochasticVariance loss μ σ)
    (arrival : ℕ → Fin n) (sMin : ℝ) (k : ℕ)
    (y : Fin n → EuclideanSpace ℝ (Fin d)) (i : Fin n) :
    Measurable (centeredSampleGrad loss μ arrival sMin k y i) := by
  have hsg : Measurable (fun ξ : Ξ ↦ sampleGrad loss i (y i) ξ) :=
    ((boundedStochasticVariance_iff.1 hvar).2.2.1 i).comp (measurable_const.prodMk measurable_id)
  exact (hsg.sub measurable_const).const_smul ((batchSize arrival sMin k i : ℝ))⁻¹

private def centeredTableTerm {n d : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    (loss : Fin n → EuclideanSpace ℝ (Fin d) → Ξ → ℝ)
    (μ : Fin n → Measure Ξ) (arrival : ℕ → Fin n) (sMin : ℝ) (k : ℕ)
    (y : Fin n → EuclideanSpace ℝ (Fin d))
    (a : {e : ℕ // e ∈ tableEventSet arrival sMin k})
    (ωT : (↑(tableEventSet arrival sMin k) : Set ℕ) → Ξ) : EuclideanSpace ℝ (Fin d) :=
  centeredSampleGrad loss μ arrival sMin k y (arrival a.1) (ωT ⟨a.1, Finset.mem_coe.2 a.2⟩)

private theorem gradEstFromTable_sub_eq_sum {n d : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    (hn : 0 < n) (loss : Fin n → EuclideanSpace ℝ (Fin d) → Ξ → ℝ)
    (μ : Fin n → Measure Ξ) {arrival : ℕ → Fin n} (hfair : IsFairArrival arrival)
    (sMin : ℝ) (k : ℕ) (y : Fin n → EuclideanSpace ℝ (Fin d))
    (ωT : (↑(tableEventSet arrival sMin k) : Set ℕ) → Ξ) :
    gradEstFromTable loss arrival sMin k y ωT -
        (n : ℝ)⁻¹ • ∑ i : Fin n, gradient (localObj loss μ i) (y i) =
      (n : ℝ)⁻¹ • ∑ a ∈ (tableEventSet arrival sMin k).attach,
        centeredTableTerm loss μ arrival sMin k y a ωT := by
  rw [gradEstFromTable_def, ← smul_sub, ← Finset.sum_sub_distrib]; congr 1
  have hmem_tab : ∀ (i : Fin n) {e : ℕ},
      e ∈ stepTableEvents arrival sMin k i → e ∈ tableEventSet arrival sMin k := fun i _ he ↦ by
    rw [tableEventSet_def]; exact Finset.mem_biUnion.2 ⟨i, Finset.mem_univ i, he⟩
  have hworker : ∀ i : Fin n,
      ((batchSize arrival sMin k i : ℝ))⁻¹ •
          ∑ e ∈ (stepTableEvents arrival sMin k i).attach,
            sampleGrad loss i (y i) (ωT ⟨e.1, Finset.mem_coe.2 (hmem_tab i e.2)⟩) -
        gradient (localObj loss μ i) (y i) =
      ∑ e ∈ (stepTableEvents arrival sMin k i).attach,
        centeredTableTerm loss μ arrival sMin k y ⟨e.1, hmem_tab i e.2⟩ ωT := by
    intro i
    have hb_pos : (0 : ℝ) < batchSize arrival sMin k i :=
      Nat.cast_pos.2 (batchSize_pos hn hfair sMin k i)
    have hcard : ((stepTableEvents arrival sMin k i).attach.card : ℝ) =
        batchSize arrival sMin k i := by
      rw [Finset.card_attach, card_stepTableEvents hn arrival sMin k i]
    have hconst : gradient (localObj loss μ i) (y i) =
        ((batchSize arrival sMin k i : ℝ))⁻¹ •
          ∑ _e ∈ (stepTableEvents arrival sMin k i).attach, gradient (localObj loss μ i) (y i) := by
      rw [Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ, hcard, smul_smul,
        inv_mul_cancel₀ hb_pos.ne', one_smul]
    conv_lhs => rw [hconst]
    rw [← smul_sub, ← Finset.sum_sub_distrib, Finset.smul_sum]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    dsimp only [centeredTableTerm, centeredSampleGrad]; rw [(mem_stepTableEvents hn e.2).2]
  simp only [hworker]
  let f : ℕ → EuclideanSpace ℝ (Fin d) := fun e ↦
    if he : e ∈ tableEventSet arrival sMin k then
      centeredTableTerm loss μ arrival sMin k y ⟨e, he⟩ ωT
    else 0
  have hsum_i : ∀ i : Fin n,
      ∑ e ∈ (stepTableEvents arrival sMin k i).attach,
        centeredTableTerm loss μ arrival sMin k y ⟨e.1, hmem_tab i e.2⟩ ωT =
      ∑ e ∈ stepTableEvents arrival sMin k i, f e := fun i ↦ by
    rw [← Finset.sum_attach (stepTableEvents arrival sMin k i)]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    simp [f, hmem_tab i e.2]
  have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin n)))
      (stepTableEvents arrival sMin k) :=
    fun i _ j _ hij ↦ disjoint_stepTableEvents_of_ne hn arrival sMin k hij
  simp only [hsum_i, ← Finset.sum_biUnion hdisj, ← tableEventSet_def]
  rw [← Finset.sum_attach (tableEventSet arrival sMin k)]
  exact Finset.sum_congr rfl fun a _ ↦ by simp [f, a.2]

private theorem centeredTableTerm_props {n d : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    (hn : 0 < n) {loss : Fin n → EuclideanSpace ℝ (Fin d) → Ξ → ℝ}
    {μ : Fin n → Measure Ξ} [∀ i, IsProbabilityMeasure (μ i)] {σ : ℝ}
    (hvar : BoundedStochasticVariance loss μ σ)
    {arrival : ℕ → Fin n} (hfair : IsFairArrival arrival)
    (sMin : ℝ) (k : ℕ) (y : Fin n → EuclideanSpace ℝ (Fin d)) :
    let T := (↑(tableEventSet arrival sMin k) : Set ℕ)
    let PT : Measure (T → Ξ) := Measure.infinitePi (fun a : T ↦ μ (arrival a.1))
    let ΔT : (T → Ξ) → EuclideanSpace ℝ (Fin d) := fun ωT ↦
      gradEstFromTable loss arrival sMin k y ωT -
        (n : ℝ)⁻¹ • ∑ i : Fin n, gradient (localObj loss μ i) (y i)
    MemLp ΔT 2 PT ∧ (∫ ωT, ΔT ωT ∂PT) = 0 ∧
      (∫ ωT, ‖ΔT ωT‖ ^ 2 ∂PT) ≤ σ ^ 2 / (harmonicBatch arrival sMin k * (n : ℝ)) := by
  intro T PT ΔT
  rcases boundedStochasticVariance_iff.1 hvar with ⟨_, _, _, hint_sg, hunb, hint_sq, hvar_le⟩
  let sAttach := (tableEventSet arrival sMin k).attach
  have hterm : ∀ a ∈ sAttach,
      MemLp (centeredTableTerm loss μ arrival sMin k y a) 2 PT ∧
        (∫ ωT, centeredTableTerm loss μ arrival sMin k y a ωT ∂PT) = 0 ∧
        (∫ ωT, ‖centeredTableTerm loss μ arrival sMin k y a ωT‖ ^ 2 ∂PT) ≤
          (((batchSize arrival sMin k (arrival a.1) : ℝ))⁻¹) ^ 2 * σ ^ 2 := by
    intro a _
    set i := arrival a.1 with hi_def
    set c := ((batchSize arrival sMin k i : ℝ))⁻¹
    set aT : T := ⟨a.1, Finset.mem_coe.2 a.2⟩
    let φ : Ξ → EuclideanSpace ℝ (Fin d) := centeredSampleGrad loss μ arrival sMin k y i
    have hφ_m : Measurable φ := measurable_centeredSampleGrad hvar arrival sMin k y i
    have hmap : PT.map (fun ωT : T → Ξ ↦ ωT aT) = μ i := by
      simpa only [PT, aT, hi_def] using
        Measure.infinitePi_map_eval (μ := fun b : T ↦ μ (arrival b.1)) aT
    have hφ_sq_eq : ∀ ξ : Ξ,
        ‖φ ξ‖ ^ 2 = c ^ 2 * ‖sampleGrad loss i (y i) ξ - gradient (localObj loss μ i) (y i)‖ ^ 2 :=
      fun ξ ↦ by
        dsimp only [φ, centeredSampleGrad]
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (Nat.cast_nonneg _)), mul_pow]
    have hφ_sq_int : Integrable (fun ξ ↦ ‖φ ξ‖ ^ 2) (μ i) := by
      simp_rw [hφ_sq_eq]; exact (hint_sq i (y i)).const_mul (c ^ 2)
    have hae_eval : AEMeasurable (fun ωT : T → Ξ ↦ ωT aT) PT :=
      (measurable_pi_apply (X := fun _ : T ↦ Ξ) aT).aemeasurable
    have hsq_PT : Integrable
        (fun ωT ↦ ‖centeredTableTerm loss μ arrival sMin k y a ωT‖ ^ 2) PT := by
      have hiff := integrable_map_measure (g := fun ξ ↦ ‖φ ξ‖ ^ 2)
        (by rw [hmap]; exact (hφ_m.norm.pow_const 2).aestronglyMeasurable) hae_eval
      rw [hmap] at hiff; exact hiff.1 hφ_sq_int
    have hmemLp : MemLp (centeredTableTerm loss μ arrival sMin k y a) 2 PT :=
      (memLp_two_iff_integrable_sq_norm
        (hφ_m.comp (measurable_pi_apply (X := fun _ : T ↦ Ξ) aT)).aestronglyMeasurable).2 hsq_PT
    have hmean0 : (∫ ωT, centeredTableTerm loss μ arrival sMin k y a ωT ∂PT) = 0 := by
      change (∫ ωT, φ (ωT aT) ∂PT) = 0
      rw [← integral_map (f := φ) hae_eval (by rw [hmap]; exact hφ_m.aestronglyMeasurable), hmap]
      dsimp only [φ, centeredSampleGrad]
      rw [integral_smul, integral_sub (hint_sg i (y i)) (integrable_const _), hunb i (y i)]
      simp
    have hvar_a : (∫ ωT, ‖centeredTableTerm loss μ arrival sMin k y a ωT‖ ^ 2 ∂PT) ≤
        c ^ 2 * σ ^ 2 := by
      change (∫ ωT, (fun ξ ↦ ‖φ ξ‖ ^ 2) (ωT aT) ∂PT) ≤ c ^ 2 * σ ^ 2
      rw [← integral_map (f := fun ξ ↦ ‖φ ξ‖ ^ 2) hae_eval
        (by rw [hmap]; exact (hφ_m.norm.pow_const 2).aestronglyMeasurable), hmap]
      simp_rw [hφ_sq_eq]; rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left (hvar_le i (y i)) (sq_nonneg c)
    exact ⟨hmemLp, hmean0, hvar_a⟩
  have hΔ_eq : ΔT = fun ωT ↦
      (n : ℝ)⁻¹ • ∑ a ∈ sAttach, centeredTableTerm loss μ arrival sMin k y a ωT :=
    funext fun ωT ↦ gradEstFromTable_sub_eq_sum hn loss μ hfair sMin k y ωT
  have hΔ_lp : MemLp ΔT 2 PT := by
    rw [hΔ_eq]; exact (memLp_sum sAttach fun a ha ↦ (hterm a ha).1).const_smul (n : ℝ)⁻¹
  have hΔ_mean : (∫ ωT, ΔT ωT ∂PT) = 0 := by
    rw [hΔ_eq, integral_smul,
      integral_finsetSum sAttach fun a ha ↦ ((hterm a ha).1).integrable one_le_two,
      Finset.sum_eq_zero fun a ha ↦ (hterm a ha).2.1, smul_zero]
  have hindep_eval := TauCeti.Probability.iIndepFun_eval_infinitePi (fun a : T ↦ μ (arrival a.1))
  have hindep : Set.Pairwise (↑sAttach) fun a₁ a₂ ↦
      centeredTableTerm loss μ arrival sMin k y a₁ ⟂ᵢ[PT]
        centeredTableTerm loss μ arrival sMin k y a₂ := by
    intro a₁ _ a₂ _ hne
    have hneT : (⟨a₁.1, Finset.mem_coe.2 a₁.2⟩ : T) ≠ ⟨a₂.1, Finset.mem_coe.2 a₂.2⟩ :=
      fun heq ↦ hne (Subtype.ext (congrArg Subtype.val heq))
    exact (hindep_eval.indepFun hneT).comp
      (measurable_centeredSampleGrad hvar arrival sMin k y (arrival a₁.1))
      (measurable_centeredSampleGrad hvar arrival sMin k y (arrival a₂.1))
  have h_bienayme := TauCeti.integral_norm_sum_sq_of_pairwise_indepFun
    (s := sAttach) (fun a ha ↦ (hterm a ha).1) (fun a ha ↦ (hterm a ha).2.1) hindep
  have hsum_var_le :
      ∑ a ∈ sAttach, (∫ ωT, ‖centeredTableTerm loss μ arrival sMin k y a ωT‖ ^ 2 ∂PT) ≤
        σ ^ 2 * ∑ i : Fin n, ((batchSize arrival sMin k i : ℝ))⁻¹ := by
    refine (Finset.sum_le_sum fun a ha ↦ (hterm a ha).2.2).trans_eq ?_
    have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin n)))
        (stepTableEvents arrival sMin k) :=
      fun i _ j _ hij ↦ disjoint_stepTableEvents_of_ne hn arrival sMin k hij
    rw [Finset.sum_attach (tableEventSet arrival sMin k)
      (fun e ↦ (((batchSize arrival sMin k (arrival e) : ℝ))⁻¹) ^ 2 * σ ^ 2),
      tableEventSet_def, Finset.sum_biUnion hdisj, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hinner : ∑ e ∈ stepTableEvents arrival sMin k i,
          (((batchSize arrival sMin k (arrival e) : ℝ))⁻¹) ^ 2 * σ ^ 2 =
        ∑ _e ∈ stepTableEvents arrival sMin k i,
          (((batchSize arrival sMin k i : ℝ))⁻¹) ^ 2 * σ ^ 2 :=
      Finset.sum_congr rfl fun e he ↦ by rw [(mem_stepTableEvents hn he).2]
    rw [hinner, Finset.sum_const, nsmul_eq_mul, card_stepTableEvents hn arrival sMin k i]
    have hb_ne : (batchSize arrival sMin k i : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.2 (batchSize_pos hn hfair sMin k i).ne'
    field_simp [hb_ne]
  have hΔ_var : (∫ ωT, ‖ΔT ωT‖ ^ 2 ∂PT) ≤ σ ^ 2 / (harmonicBatch arrival sMin k * (n : ℝ)) := by
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
    have hb_pos := batchSize_pos hn hfair sMin k
    have hB_pos : 0 < harmonicBatch arrival sMin k := by
      rw [harmonicBatch_apply]; exact harmonicMean_pos hn hb_pos
    have hinv_B : (harmonicBatch arrival sMin k)⁻¹ =
        (n : ℝ)⁻¹ * ∑ i : Fin n, ((batchSize arrival sMin k i : ℝ))⁻¹ := by
      rw [harmonicBatch_apply]; exact inv_harmonicMean_eq hn hb_pos
    have hnorm_eq : ∀ ωT : T → Ξ, ‖ΔT ωT‖ ^ 2 = ((n : ℝ)⁻¹) ^ 2 *
        ‖∑ a ∈ sAttach, centeredTableTerm loss μ arrival sMin k y a ωT‖ ^ 2 := fun ωT ↦ by
      rw [hΔ_eq, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hn_pos.le), mul_pow]
    simp_rw [hnorm_eq]; rw [integral_const_mul, h_bienayme]
    calc
      ((n : ℝ)⁻¹) ^ 2 *
          ∑ a ∈ sAttach, (∫ ωT, ‖centeredTableTerm loss μ arrival sMin k y a ωT‖ ^ 2 ∂PT)
        ≤ ((n : ℝ)⁻¹) ^ 2 * (σ ^ 2 * ∑ i : Fin n, ((batchSize arrival sMin k i : ℝ))⁻¹) :=
          mul_le_mul_of_nonneg_left hsum_var_le (sq_nonneg _)
      _ = (σ ^ 2 / (n : ℝ)) *
            ((n : ℝ)⁻¹ * ∑ i : Fin n, ((batchSize arrival sMin k i : ℝ))⁻¹) := by ring
      _ = (σ ^ 2 / (n : ℝ)) * (harmonicBatch arrival sMin k)⁻¹ := by rw [← hinv_B]
      _ = σ ^ 2 / (harmonicBatch arrival sMin k * (n : ℝ)) := by
          field_simp [hn_pos.ne', hB_pos.ne']
  exact ⟨hΔ_lp, hΔ_mean, hΔ_var⟩

private theorem prod_centeredGradEst_props {n d : ℕ} {Ξ : Type*}
    [MeasurableSpace Ξ] (hn : 0 < n)
    {loss : Fin n → EuclideanSpace ℝ (Fin d) → Ξ → ℝ}
    {μ : Fin n → Measure Ξ} [∀ i, IsProbabilityMeasure (μ i)] {σ : ℝ}
    (hvar : BoundedStochasticVariance loss μ σ)
    {arrival : ℕ → Fin n} (hfair : IsFairArrival arrival)
    (γ sMin : ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    let S := (↑(usedEvents arrival sMin (k - k % n)) : Set ℕ)
    let T := (↑(tableEventSet arrival sMin k) : Set ℕ)
    let PS : Measure (S → Ξ) := Measure.infinitePi (fun a : S ↦ μ (arrival a.1))
    let PT : Measure (T → Ξ) := Measure.infinitePi (fun a : T ↦ μ (arrival a.1))
    (sampleMeasure arrival μ).map (fun ω ↦ (S.domRestrict ω, T.domRestrict ω)) = PS.prod PT ∧
    ∃ Δpair : (S → Ξ) × (T → Ξ) → EuclideanSpace ℝ (Fin d),
      Measurable Δpair ∧
      (∀ ω : ℕ → Ξ, Δpair (S.domRestrict ω, T.domRestrict ω) =
        ringleaderGradEst loss arrival γ sMin x₀ k ω -
          (n : ℝ)⁻¹ • ∑ i : Fin n, gradient (localObj loss μ i)
            (ringleaderIter loss arrival γ sMin x₀ (evalIterAt arrival sMin k i) ω)) ∧
      (∀ ωS : S → Ξ, Integrable (fun ωT ↦ Δpair (ωS, ωT)) PT ∧
        (∫ ωT, Δpair (ωS, ωT) ∂PT) = 0) ∧
      Integrable (fun p ↦ ‖Δpair p‖ ^ 2) (PS.prod PT) ∧
      (∫ p, ‖Δpair p‖ ^ 2 ∂(PS.prod PT)) ≤ σ ^ 2 / (harmonicBatch arrival sMin k * (n : ℝ)) := by
  intro S T PS PT
  have hST : Disjoint S T :=
    Finset.disjoint_coe.2 (disjoint_usedEvents_round_start_stepTableEvents hn hfair sMin k)
  have hmap : (sampleMeasure arrival μ).map (fun ω ↦ (S.domRestrict ω, T.domRestrict ω)) =
      PS.prod PT := by
    rw [sampleMeasure_def]
    exact TauCeti.Probability.infinitePi_map_pair_domRestrict (fun e : ℕ ↦ μ (arrival e)) hST
  obtain ⟨Ψ, hΨ_m, hΨ_eq⟩ :=
    exists_measurable_evalIter_domRestrict_roundStart hn hvar hfair γ sMin x₀ k
  let meanMap : (Fin n → EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d) :=
    fun y ↦ (n : ℝ)⁻¹ • ∑ i : Fin n, gradient (localObj loss μ i) (y i)
  have hmean_m : Measurable meanMap :=
    (Finset.measurable_sum (Finset.univ : Finset (Fin n)) fun i _ ↦
      (measurable_grad_localObj hvar i).comp
        (measurable_pi_apply
          (X := fun _ : Fin n ↦ EuclideanSpace ℝ (Fin d)) i)).const_smul (n : ℝ)⁻¹
  let Δpair : (S → Ξ) × (T → Ξ) → EuclideanSpace ℝ (Fin d) :=
    fun p ↦ gradEstFromTable loss arrival sMin k (Ψ p.1) p.2 - meanMap (Ψ p.1)
  have hΔ_m : Measurable Δpair :=
    ((measurable_gradEstFromTable hvar arrival sMin k).comp
      ((hΨ_m.comp measurable_fst).prodMk measurable_snd)).sub
      (hmean_m.comp (hΨ_m.comp measurable_fst))
  have hΔ_eq : ∀ ω : ℕ → Ξ, Δpair (S.domRestrict ω, T.domRestrict ω) =
      ringleaderGradEst loss arrival γ sMin x₀ k ω -
        (n : ℝ)⁻¹ • ∑ i : Fin n, gradient (localObj loss μ i)
          (ringleaderIter loss arrival γ sMin x₀ (evalIterAt arrival sMin k i) ω) := fun ω ↦ by
    have hy : Ψ (S.domRestrict ω) =
        fun i ↦ ringleaderIter loss arrival γ sMin x₀ (evalIterAt arrival sMin k i) ω :=
      funext fun i ↦ (hΨ_eq ω i).symm
    dsimp only [Δpair, meanMap]; rw [hy, gradEstFromTable_eq]
  set C := σ ^ 2 / (harmonicBatch arrival sMin k * (n : ℝ))
  have hslice := fun ωS : S → Ξ ↦ centeredTableTerm_props hn hvar hfair sMin k (Ψ ωS)
  have hsq_m : Measurable (fun p ↦ ‖Δpair p‖ ^ 2) := hΔ_m.norm.pow_const 2
  have hlint_le : (∫⁻ p, ENNReal.ofReal (‖Δpair p‖ ^ 2) ∂(PS.prod PT)) ≤ ENNReal.ofReal C := by
    rw [lintegral_prod _ (hsq_m.ennreal_ofReal).aemeasurable]
    calc
      (∫⁻ ωS, (∫⁻ ωT, ENNReal.ofReal (‖Δpair (ωS, ωT)‖ ^ 2) ∂PT) ∂PS)
        ≤ ∫⁻ _ωS, ENNReal.ofReal C ∂PS := lintegral_mono fun ωS ↦ by
          obtain ⟨hlp, _, hle⟩ := hslice ωS
          rw [← ofReal_integral_eq_lintegral_ofReal
            ((memLp_two_iff_integrable_sq_norm hlp.aestronglyMeasurable).1 hlp)
            (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)]
          exact ENNReal.ofReal_le_ofReal hle
      _ = ENNReal.ofReal C := by simp
  have hprod_int : Integrable (fun p ↦ ‖Δpair p‖ ^ 2) (PS.prod PT) :=
    ⟨hsq_m.aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)).2
        (lt_of_le_of_lt hlint_le ENNReal.ofReal_lt_top)⟩
  have hprod_le : (∫ p, ‖Δpair p‖ ^ 2 ∂(PS.prod PT)) ≤ C := by
    rw [integral_prod _ hprod_int]
    exact (integral_mono_of_nonneg
      (Filter.Eventually.of_forall fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
      (integrable_const C)
      (Filter.Eventually.of_forall fun ωS ↦ (hslice ωS).2.2)).trans_eq (by simp)
  exact ⟨hmap, Δpair, hΔ_m, hΔ_eq,
    fun ωS ↦ ⟨((hslice ωS).1).integrable one_le_two, (hslice ωS).2.1⟩, hprod_int, hprod_le⟩

/-- Square-integrability of the centered Ringleader gradient estimator error at iteration `k`
under `sampleMeasure arrival μ`, requiring only `BoundedStochasticVariance` and fair arrivals. -/
theorem integrable_ringleaderGradEst_sub_sq {n d : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    (hn : 0 < n) {loss : Fin n → EuclideanSpace ℝ (Fin d) → Ξ → ℝ}
    {μ : Fin n → Measure Ξ} [∀ i, IsProbabilityMeasure (μ i)] {σ : ℝ}
    (hvar : BoundedStochasticVariance loss μ σ)
    {arrival : ℕ → Fin n} (hfair : IsFairArrival arrival)
    (γ sMin : ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    Integrable (fun ω ↦
      ‖ringleaderGradEst loss arrival γ sMin x₀ k ω -
        (n : ℝ)⁻¹ • ∑ i : Fin n,
          gradient (localObj loss μ i)
            (ringleaderIter loss arrival γ sMin x₀ (evalIterAt arrival sMin k i) ω)‖ ^ 2)
      (sampleMeasure arrival μ) := by
  obtain ⟨hmap, Δpair, hΔ_m, hΔ_eq, _, hprod_int, _⟩ :=
    prod_centeredGradEst_props hn hvar hfair γ sMin x₀ k
  have hpair_m := (Set.measurable_restrict (X := fun _ ↦ Ξ)
    (↑(usedEvents arrival sMin (k - k % n)) : Set ℕ)).prodMk
    (Set.measurable_restrict (X := fun _ ↦ Ξ) (↑(tableEventSet arrival sMin k) : Set ℕ))
  have hiff := integrable_map_measure (g := fun p ↦ ‖Δpair p‖ ^ 2)
    (by rw [hmap]; exact (hΔ_m.norm.pow_const 2).aestronglyMeasurable) hpair_m.aemeasurable
  rw [hmap] at hiff
  exact (hiff.1 hprod_int).congr (Filter.Eventually.of_forall fun ω ↦
    congrArg (fun v ↦ ‖v‖ ^ 2) (hΔ_eq ω))

/-- Under `BoundedStochasticVariance` alone, the centered Ringleader gradient estimator error
belongs to `L²(sampleMeasure arrival μ)` at every iteration `k`. -/
theorem memLp_centered_gradEst {n d : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    (hn : 0 < n) {loss : Fin n → EuclideanSpace ℝ (Fin d) → Ξ → ℝ}
    {μ : Fin n → Measure Ξ} [∀ i, IsProbabilityMeasure (μ i)] {σ : ℝ}
    (hvar : BoundedStochasticVariance loss μ σ)
    {arrival : ℕ → Fin n} (hfair : IsFairArrival arrival)
    (γ sMin : ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    MemLp (fun ω ↦
      ringleaderGradEst loss arrival γ sMin x₀ k ω -
        (n : ℝ)⁻¹ • ∑ i : Fin n,
          gradient (localObj loss μ i)
            (ringleaderIter loss arrival γ sMin x₀ (evalIterAt arrival sMin k i) ω))
      2 (sampleMeasure arrival μ) := by
  have hm : Measurable (fun ω ↦
      ringleaderGradEst loss arrival γ sMin x₀ k ω -
        (n : ℝ)⁻¹ • ∑ i : Fin n, gradient (localObj loss μ i)
          (ringleaderIter loss arrival γ sMin x₀ (evalIterAt arrival sMin k i) ω)) :=
    (measurable_ringleaderGradEst hn hvar hfair γ sMin x₀ k).sub
      ((Finset.measurable_sum (Finset.univ : Finset (Fin n)) fun i _ ↦
        (measurable_grad_localObj hvar i).comp
          (measurable_ringleaderIter hn hvar hfair γ sMin x₀
            (evalIterAt arrival sMin k i))).const_smul (n : ℝ)⁻¹)
  exact (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).2
    (integrable_ringleaderGradEst_sub_sq hn hvar hfair γ sMin x₀ k)

/-- Harmonic-mean minibatch variance bound for Ringleader ASGD:
`E[‖ḡ^k - n⁻¹ • ∑_i ∇f_i(x^{k - δ_i^k})‖^2] ≤ σ^2 / (B^k * n)`. -/
theorem ringleaderGradEst_variance_le {n d : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    (hn : 0 < n) {loss : Fin n → EuclideanSpace ℝ (Fin d) → Ξ → ℝ}
    {μ : Fin n → Measure Ξ} [∀ i, IsProbabilityMeasure (μ i)] {σ : ℝ}
    (hvar : BoundedStochasticVariance loss μ σ)
    {arrival : ℕ → Fin n} (hfair : IsFairArrival arrival)
    (γ sMin : ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    (∫ ω, ‖ringleaderGradEst loss arrival γ sMin x₀ k ω -
        (n : ℝ)⁻¹ • ∑ i : Fin n,
          gradient (localObj loss μ i)
            (ringleaderIter loss arrival γ sMin x₀ (evalIterAt arrival sMin k i) ω)‖ ^ 2
      ∂(sampleMeasure arrival μ)) ≤
      σ ^ 2 / (harmonicBatch arrival sMin k * (n : ℝ)) := by
  obtain ⟨hmap, Δpair, hΔ_m, hΔ_eq, _, _, hprod_le⟩ :=
    prod_centeredGradEst_props hn hvar hfair γ sMin x₀ k
  have hpair_m := (Set.measurable_restrict (X := fun _ ↦ Ξ)
    (↑(usedEvents arrival sMin (k - k % n)) : Set ℕ)).prodMk
    (Set.measurable_restrict (X := fun _ ↦ Ξ) (↑(tableEventSet arrival sMin k) : Set ℕ))
  have hint_eq : (∫ ω, ‖ringleaderGradEst loss arrival γ sMin x₀ k ω -
        (n : ℝ)⁻¹ • ∑ i : Fin n, gradient (localObj loss μ i)
          (ringleaderIter loss arrival γ sMin x₀ (evalIterAt arrival sMin k i) ω)‖ ^ 2
      ∂(sampleMeasure arrival μ)) =
      ∫ ω, (fun p ↦ ‖Δpair p‖ ^ 2)
        ((↑(usedEvents arrival sMin (k - k % n)) : Set ℕ).domRestrict ω,
          (↑(tableEventSet arrival sMin k) : Set ℕ).domRestrict ω)
        ∂(sampleMeasure arrival μ) :=
    integral_congr_ae (Filter.Eventually.of_forall fun ω ↦
      congrArg (fun v ↦ ‖v‖ ^ 2) (hΔ_eq ω).symm)
  rw [hint_eq, ← integral_map (f := fun p ↦ ‖Δpair p‖ ^ 2) hpair_m.aemeasurable
    (by rw [hmap]; exact (hΔ_m.norm.pow_const 2).aestronglyMeasurable), hmap]
  exact hprod_le

/-- Uniform minibatch variance bound in terms of `infHarmonicBatch arrival sMin`:
`E[‖ḡ^k - n⁻¹ • ∑_i ∇f_i(x^{k - δ_i^k})‖^2] ≤ σ^2 / (B * n)`. -/
theorem ringleaderGradEst_variance_le_inf {n d : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    (hn : 0 < n) {loss : Fin n → EuclideanSpace ℝ (Fin d) → Ξ → ℝ}
    {μ : Fin n → Measure Ξ} [∀ i, IsProbabilityMeasure (μ i)] {σ : ℝ}
    (hvar : BoundedStochasticVariance loss μ σ)
    {arrival : ℕ → Fin n} (hfair : IsFairArrival arrival)
    (γ sMin : ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    (∫ ω, ‖ringleaderGradEst loss arrival γ sMin x₀ k ω -
        (n : ℝ)⁻¹ • ∑ i : Fin n,
          gradient (localObj loss μ i)
            (ringleaderIter loss arrival γ sMin x₀ (evalIterAt arrival sMin k i) ω)‖ ^ 2
      ∂(sampleMeasure arrival μ)) ≤
      σ ^ 2 / (infHarmonicBatch arrival sMin * (n : ℝ)) := by
  refine (ringleaderGradEst_variance_le hn hvar hfair γ sMin x₀ k).trans ?_
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hB_pos : 0 < infHarmonicBatch arrival sMin :=
    lt_of_lt_of_le zero_lt_one (one_le_infHarmonicBatch hn hfair sMin)
  exact div_le_div_of_nonneg_left (sq_nonneg σ) (mul_pos hB_pos hn_pos)
    (mul_le_mul_of_nonneg_right (infHarmonicBatch_le arrival sMin k) hn_pos.le)

/-- Any square-integrable random vector `Z` factoring measurably through the round-start events
`usedEvents arrival sMin (k - k % n)` has zero expected inner product against the centered
gradient estimator error at iteration `k`. -/
theorem integral_inner_gradEst_sub_eq_zero_of_roundStart {n d : ℕ} {Ξ : Type*}
    [MeasurableSpace Ξ] (hn : 0 < n)
    {loss : Fin n → EuclideanSpace ℝ (Fin d) → Ξ → ℝ}
    {μ : Fin n → Measure Ξ} [∀ i, IsProbabilityMeasure (μ i)] {σ : ℝ}
    (hvar : BoundedStochasticVariance loss μ σ)
    {arrival : ℕ → Fin n} (hfair : IsFairArrival arrival)
    (γ sMin : ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) (k : ℕ)
    {Z : (ℕ → Ξ) → EuclideanSpace ℝ (Fin d)}
    (hZ_factor : ∃ ψ : ((↑(usedEvents arrival sMin (k - k % n)) : Set ℕ) → Ξ) →
        EuclideanSpace ℝ (Fin d),
      Measurable ψ ∧ ∀ ω, Z ω = ψ ((↑(usedEvents arrival sMin (k - k % n)) : Set ℕ).domRestrict ω))
    (hZ_lp : MemLp Z 2 (sampleMeasure arrival μ)) :
    (∫ ω, ⟪Z ω, ringleaderGradEst loss arrival γ sMin x₀ k ω -
        (n : ℝ)⁻¹ • ∑ i : Fin n,
          gradient (localObj loss μ i)
            (ringleaderIter loss arrival γ sMin x₀ (evalIterAt arrival sMin k i) ω)⟫
      ∂(sampleMeasure arrival μ)) = 0 := by
  let S := (↑(usedEvents arrival sMin (k - k % n)) : Set ℕ)
  let T := (↑(tableEventSet arrival sMin k) : Set ℕ)
  let PS : Measure (S → Ξ) := Measure.infinitePi (fun a : S ↦ μ (arrival a.1))
  let PT : Measure (T → Ξ) := Measure.infinitePi (fun a : T ↦ μ (arrival a.1))
  rcases hZ_factor with ⟨ψ, hψ_m, hψ_eq⟩
  obtain ⟨hmap, Δpair, hΔ_m, hΔ_eq, hslice, hprod_int, _⟩ :=
    prod_centeredGradEst_props hn hvar hfair γ sMin x₀ k
  have hpair_m := (Set.measurable_restrict (X := fun _ ↦ Ξ) S).prodMk
    (Set.measurable_restrict (X := fun _ ↦ Ξ) T)
  let Zpair : (S → Ξ) × (T → Ξ) → EuclideanSpace ℝ (Fin d) := fun p ↦ ψ p.1
  have hZp_m : Measurable Zpair := hψ_m.comp measurable_fst
  have hZ_sq_int : Integrable (fun ω ↦ ‖Z ω‖ ^ 2) (sampleMeasure arrival μ) :=
    (memLp_two_iff_integrable_sq_norm hZ_lp.aestronglyMeasurable).1 hZ_lp
  have hZp_sq_int : Integrable (fun p ↦ ‖Zpair p‖ ^ 2) (PS.prod PT) := by
    have hiff := integrable_map_measure (g := fun p ↦ ‖Zpair p‖ ^ 2)
      (by rw [hmap]; exact (hZp_m.norm.pow_const 2).aestronglyMeasurable) hpair_m.aemeasurable
    rw [hmap] at hiff
    exact hiff.2 (hZ_sq_int.congr (Filter.Eventually.of_forall fun ω ↦
      congrArg (fun v ↦ ‖v‖ ^ 2) (hψ_eq ω)))
  have hZp_lp : MemLp Zpair 2 (PS.prod PT) :=
    (memLp_two_iff_integrable_sq_norm hZp_m.aestronglyMeasurable).2 hZp_sq_int
  have hΔ_lp : MemLp Δpair 2 (PS.prod PT) :=
    (memLp_two_iff_integrable_sq_norm hΔ_m.aestronglyMeasurable).2 hprod_int
  have hinner_int : Integrable (fun p ↦ ⟪Zpair p, Δpair p⟫) (PS.prod PT) :=
    hZp_lp.integrable_inner hΔ_lp
  have hinner_m : Measurable (fun p ↦ ⟪Zpair p, Δpair p⟫) :=
    continuous_inner.measurable.comp (hZp_m.prodMk hΔ_m)
  have hint_eq : (∫ ω, ⟪Z ω, ringleaderGradEst loss arrival γ sMin x₀ k ω -
        (n : ℝ)⁻¹ • ∑ i : Fin n, gradient (localObj loss μ i)
          (ringleaderIter loss arrival γ sMin x₀ (evalIterAt arrival sMin k i) ω)⟫
      ∂(sampleMeasure arrival μ)) =
      ∫ ω, (fun p ↦ ⟪Zpair p, Δpair p⟫) (S.domRestrict ω, T.domRestrict ω)
        ∂(sampleMeasure arrival μ) :=
    integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ by
      dsimp only [Zpair]; rw [hψ_eq ω, ← hΔ_eq ω])
  rw [hint_eq, ← integral_map (f := fun p ↦ ⟪Zpair p, Δpair p⟫) hpair_m.aemeasurable
    (by rw [hmap]; exact hinner_m.aestronglyMeasurable), hmap, integral_prod _ hinner_int]
  have hzero_slice : ∀ ωS : S → Ξ, (∫ ωT, ⟪ψ ωS, Δpair (ωS, ωT)⟫ ∂PT) = 0 := fun ωS ↦ by
    obtain ⟨hint_T, hmean_T⟩ := hslice ωS
    change (∫ ωT, (innerSL ℝ (ψ ωS)) (Δpair (ωS, ωT)) ∂PT) = 0
    rw [(innerSL ℝ (ψ ωS)).integral_comp_comm hint_T, innerSL_apply_apply, hmean_T,
      inner_zero_right]
  simp [Zpair, hzero_slice]

end VarianceAndOrthogonality

/-! ### `L²` and Integrability Propagation under Joint Smoothness -/

section SmoothPropagation

private theorem memLp_comp_lipschitzGrad {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {M : ℝ}
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hLip : TauCeti.HasLipschitzGrad M φ g) {X : Ω → EuclideanSpace ℝ (Fin d)}
    (hX : MemLp X 2 P) :
    MemLp (fun ω ↦ g (X ω)) 2 P := by
  have hg_m : AEStronglyMeasurable (fun ω ↦ g (X ω)) P :=
    hLip.continuous_grad.comp_aestronglyMeasurable hX.aestronglyMeasurable
  have hdom : MemLp (fun ω ↦ M * ‖X ω‖ + ‖g 0‖) 2 P :=
    (hX.norm.const_mul M).add (memLp_const (μ := P) ‖g 0‖)
  refine hdom.mono' hg_m (Filter.Eventually.of_forall fun ω ↦ ?_)
  calc
    ‖g (X ω)‖ = ‖(g (X ω) - g 0) + g 0‖ := by rw [sub_add_cancel]
    _ ≤ ‖g (X ω) - g 0‖ + ‖g 0‖ := norm_add_le _ _
    _ ≤ M * ‖X ω - 0‖ + ‖g 0‖ := by gcongr; exact hLip.lipschitz (X ω) 0
    _ = M * ‖X ω‖ + ‖g 0‖ := by rw [sub_zero]

/-- Under `BoundedStochasticVariance` and `IsJointSmooth`, every Ringleader iterate `x^k` belongs
to `L²(sampleMeasure arrival μ)`. -/
theorem memLp_ringleaderIter {n d : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    (hn : 0 < n) {loss : Fin n → EuclideanSpace ℝ (Fin d) → Ξ → ℝ}
    {μ : Fin n → Measure Ξ} [∀ i, IsProbabilityMeasure (μ i)] {σ L : ℝ}
    (hvar : BoundedStochasticVariance loss μ σ)
    (hsmooth : IsJointSmooth L (localObj loss μ))
    {arrival : ℕ → Fin n} (hfair : IsFairArrival arrival)
    (γ sMin : ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    MemLp (ringleaderIter loss arrival γ sMin x₀ k) 2 (sampleMeasure arrival μ) := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rcases k with _ | k
    · rw [show ringleaderIter loss arrival γ sMin x₀ 0 = fun _ ↦ x₀ from
          funext (ringleaderIter_zero _ _ _ _ _)]
      exact memLp_const (μ := sampleMeasure arrival μ) x₀
    · have hk := ih k (Nat.lt_succ_self k)
      have hev : ∀ i : Fin n, MemLp (fun ω ↦ gradient (localObj loss μ i)
          (ringleaderIter loss arrival γ sMin x₀ (evalIterAt arrival sMin k i) ω))
          2 (sampleMeasure arrival μ) := fun i ↦
        memLp_comp_lipschitzGrad (hasLipschitzGrad_local_of_isJointSmooth hn hsmooth i)
          (ih _ (Nat.lt_succ_of_le
            ((evalIterAt_le_round_start hn hfair sMin k i).trans (Nat.sub_le k (k % n)))))
      have hmean := (memLp_sum Finset.univ fun i _ ↦ hev i).const_smul (n : ℝ)⁻¹
      have hest : MemLp (ringleaderGradEst loss arrival γ sMin x₀ k) 2
          (sampleMeasure arrival μ) := by
        rw [show ringleaderGradEst loss arrival γ sMin x₀ k = fun ω ↦
            (ringleaderGradEst loss arrival γ sMin x₀ k ω -
              (n : ℝ)⁻¹ • ∑ i : Fin n, gradient (localObj loss μ i)
                (ringleaderIter loss arrival γ sMin x₀ (evalIterAt arrival sMin k i) ω)) +
              (n : ℝ)⁻¹ • ∑ i : Fin n, gradient (localObj loss μ i)
                (ringleaderIter loss arrival γ sMin x₀ (evalIterAt arrival sMin k i) ω) from
          funext fun _ ↦ (sub_add_cancel _ _).symm]
        exact (memLp_centered_gradEst hn hvar hfair γ sMin x₀ k).add hmean
      rw [show ringleaderIter loss arrival γ sMin x₀ (k + 1) = fun ω ↦
          ringleaderIter loss arrival γ sMin x₀ k ω -
            γ • ringleaderGradEst loss arrival γ sMin x₀ k ω from
        funext (ringleaderIter_succ hn loss hfair γ sMin x₀ k)]
      exact hk.sub (hest.const_smul γ)

/-- Under `BoundedStochasticVariance` and `IsJointSmooth`, every local gradient `∇f_i(x^k)`
belongs to `L²(sampleMeasure arrival μ)`. -/
theorem memLp_grad_localObj_ringleaderIter {n d : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    (hn : 0 < n) {loss : Fin n → EuclideanSpace ℝ (Fin d) → Ξ → ℝ}
    {μ : Fin n → Measure Ξ} [∀ i, IsProbabilityMeasure (μ i)] {σ L : ℝ}
    (hvar : BoundedStochasticVariance loss μ σ)
    (hsmooth : IsJointSmooth L (localObj loss μ))
    {arrival : ℕ → Fin n} (hfair : IsFairArrival arrival)
    (γ sMin : ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) (k : ℕ) (i : Fin n) :
    MemLp (fun ω ↦ gradient (localObj loss μ i) (ringleaderIter loss arrival γ sMin x₀ k ω))
      2 (sampleMeasure arrival μ) :=
  memLp_comp_lipschitzGrad (hasLipschitzGrad_local_of_isJointSmooth hn hsmooth i)
    (memLp_ringleaderIter hn hvar hsmooth hfair γ sMin x₀ k)

/-- Under `BoundedStochasticVariance` and `IsJointSmooth`, every global gradient `∇f(x^k)`
belongs to `L²(sampleMeasure arrival μ)`. -/
theorem memLp_grad_globalObj_ringleaderIter {n d : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    (hn : 0 < n) {loss : Fin n → EuclideanSpace ℝ (Fin d) → Ξ → ℝ}
    {μ : Fin n → Measure Ξ} [∀ i, IsProbabilityMeasure (μ i)] {σ L : ℝ}
    (hvar : BoundedStochasticVariance loss μ σ)
    (hsmooth : IsJointSmooth L (localObj loss μ))
    {arrival : ℕ → Fin n} (hfair : IsFairArrival arrival)
    (γ sMin : ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    MemLp (fun ω ↦ gradient (globalObj loss μ) (ringleaderIter loss arrival γ sMin x₀ k ω))
      2 (sampleMeasure arrival μ) := by
  have hLip : TauCeti.HasLipschitzGrad L (globalObj loss μ) (gradient (globalObj loss μ)) := by
    rw [globalObj_def]; exact hasLipschitzGrad_of_isJointSmooth hn hsmooth
  exact memLp_comp_lipschitzGrad hLip (memLp_ringleaderIter hn hvar hsmooth hfair γ sMin x₀ k)

/-- Under `BoundedStochasticVariance` and `IsJointSmooth`, every gradient estimator `ḡ^k` belongs
to `L²(sampleMeasure arrival μ)`. -/
theorem memLp_ringleaderGradEst {n d : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    (hn : 0 < n) {loss : Fin n → EuclideanSpace ℝ (Fin d) → Ξ → ℝ}
    {μ : Fin n → Measure Ξ} [∀ i, IsProbabilityMeasure (μ i)] {σ L : ℝ}
    (hvar : BoundedStochasticVariance loss μ σ)
    (hsmooth : IsJointSmooth L (localObj loss μ))
    {arrival : ℕ → Fin n} (hfair : IsFairArrival arrival)
    (γ sMin : ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    MemLp (ringleaderGradEst loss arrival γ sMin x₀ k) 2 (sampleMeasure arrival μ) := by
  have hmean := (memLp_sum Finset.univ fun i _ ↦
    memLp_grad_localObj_ringleaderIter hn hvar hsmooth hfair γ sMin x₀
      (evalIterAt arrival sMin k i) i).const_smul (n : ℝ)⁻¹
  rw [show ringleaderGradEst loss arrival γ sMin x₀ k = fun ω ↦
      (ringleaderGradEst loss arrival γ sMin x₀ k ω -
        (n : ℝ)⁻¹ • ∑ i : Fin n, gradient (localObj loss μ i)
          (ringleaderIter loss arrival γ sMin x₀ (evalIterAt arrival sMin k i) ω)) +
        (n : ℝ)⁻¹ • ∑ i : Fin n, gradient (localObj loss μ i)
          (ringleaderIter loss arrival γ sMin x₀ (evalIterAt arrival sMin k i) ω) from
    funext fun _ ↦ (sub_add_cancel _ _).symm]
  exact (memLp_centered_gradEst hn hvar hfair γ sMin x₀ k).add hmean

/-- Square-integrability of the global gradient norm `‖∇f(x^k)‖^2` at every iteration `k`. -/
theorem integrable_norm_grad_globalObj_sq {n d : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    (hn : 0 < n) {loss : Fin n → EuclideanSpace ℝ (Fin d) → Ξ → ℝ}
    {μ : Fin n → Measure Ξ} [∀ i, IsProbabilityMeasure (μ i)] {σ L : ℝ}
    (hvar : BoundedStochasticVariance loss μ σ)
    (hsmooth : IsJointSmooth L (localObj loss μ))
    {arrival : ℕ → Fin n} (hfair : IsFairArrival arrival)
    (γ sMin : ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    Integrable
      (fun ω ↦ ‖gradient (globalObj loss μ) (ringleaderIter loss arrival γ sMin x₀ k ω)‖ ^ 2)
      (sampleMeasure arrival μ) := by
  have hlp := memLp_grad_globalObj_ringleaderIter hn hvar hsmooth hfair γ sMin x₀ k
  exact (memLp_two_iff_integrable_sq_norm hlp.aestronglyMeasurable).1 hlp

/-- Integrability of the global objective value `f(x^k)` at every iteration `k` under joint
smoothness and bounded stochastic variance. -/
theorem integrable_globalObj_ringleaderIter {n d : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    (hn : 0 < n) {loss : Fin n → EuclideanSpace ℝ (Fin d) → Ξ → ℝ}
    {μ : Fin n → Measure Ξ} [∀ i, IsProbabilityMeasure (μ i)] {σ L : ℝ}
    (hvar : BoundedStochasticVariance loss μ σ)
    (hsmooth : IsJointSmooth L (localObj loss μ))
    {arrival : ℕ → Fin n} (hfair : IsFairArrival arrival)
    (γ sMin : ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    Integrable (fun ω ↦ globalObj loss μ (ringleaderIter loss arrival γ sMin x₀ k ω))
      (sampleMeasure arrival μ) := by
  have hLip : TauCeti.HasLipschitzGrad L (globalObj loss μ) (gradient (globalObj loss μ)) := by
    rw [globalObj_def]; exact hasLipschitzGrad_of_isJointSmooth hn hsmooth
  set X := ringleaderIter loss arrival γ sMin x₀ k
  have hX_lp := memLp_ringleaderIter hn hvar hsmooth hfair γ sMin x₀ k
  have hX_sq := (memLp_two_iff_integrable_sq_norm hX_lp.aestronglyMeasurable).1 hX_lp
  have hdom_int : Integrable
      (fun ω ↦ |globalObj loss μ 0| + ‖gradient (globalObj loss μ) 0‖ * ‖X ω‖ +
        (L / 2) * ‖X ω‖ ^ 2) (sampleMeasure arrival μ) :=
    ((integrable_const _).add (((hX_lp.integrable one_le_two).norm).const_mul _)).add
      (hX_sq.const_mul _)
  refine hdom_int.mono' (hLip.continuous.comp_aestronglyMeasurable hX_lp.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun ω ↦ ?_)
  have hquad := hLip.abs_sub_sub_inner_le 0 (X ω)
  rw [sub_zero] at hquad
  have hin := abs_real_inner_le_norm (gradient (globalObj loss μ) 0) (X ω)
  rw [Real.norm_eq_abs]
  have htri : |globalObj loss μ (X ω)| ≤
      |globalObj loss μ 0| + |⟪gradient (globalObj loss μ) 0, X ω⟫| +
        |globalObj loss μ (X ω) - globalObj loss μ 0 - ⟪gradient (globalObj loss μ) 0, X ω⟫| := by
    calc
      |globalObj loss μ (X ω)|
        = |(globalObj loss μ 0 + ⟪gradient (globalObj loss μ) 0, X ω⟫) +
            (globalObj loss μ (X ω) - globalObj loss μ 0 -
              ⟪gradient (globalObj loss μ) 0, X ω⟫)| := by ring_nf
      _ ≤ |globalObj loss μ 0 + ⟪gradient (globalObj loss μ) 0, X ω⟫| +
            |globalObj loss μ (X ω) - globalObj loss μ 0 -
              ⟪gradient (globalObj loss μ) 0, X ω⟫| := abs_add_le _ _
      _ ≤ |globalObj loss μ 0| + |⟪gradient (globalObj loss μ) 0, X ω⟫| +
            |globalObj loss μ (X ω) - globalObj loss μ 0 -
              ⟪gradient (globalObj loss μ) 0, X ω⟫| := by gcongr; exact abs_add_le _ _
  linarith

/-- The round-start global gradient `∇f(x^{k - k % n})` has zero expected inner product against
the centered gradient estimator error at iteration `k`. -/
theorem integral_inner_grad_roundStart_gradEst_sub_eq_zero {n d : ℕ} {Ξ : Type*}
    [MeasurableSpace Ξ] (hn : 0 < n)
    {loss : Fin n → EuclideanSpace ℝ (Fin d) → Ξ → ℝ}
    {μ : Fin n → Measure Ξ} [∀ i, IsProbabilityMeasure (μ i)] {σ L : ℝ}
    (hvar : BoundedStochasticVariance loss μ σ)
    (hsmooth : IsJointSmooth L (localObj loss μ))
    {arrival : ℕ → Fin n} (hfair : IsFairArrival arrival)
    (γ sMin : ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    (∫ ω, ⟪gradient (globalObj loss μ)
          (ringleaderIter loss arrival γ sMin x₀ (k - k % n) ω),
        ringleaderGradEst loss arrival γ sMin x₀ k ω -
          (n : ℝ)⁻¹ • ∑ i : Fin n,
            gradient (localObj loss μ i)
              (ringleaderIter loss arrival γ sMin x₀ (evalIterAt arrival sMin k i) ω)⟫
      ∂(sampleMeasure arrival μ)) = 0 := by
  have hLip : TauCeti.HasLipschitzGrad L (globalObj loss μ) (gradient (globalObj loss μ)) := by
    rw [globalObj_def]; exact hasLipschitzGrad_of_isJointSmooth hn hsmooth
  obtain ⟨Φ, hΦ_m, hΦ_eq⟩ :=
    exists_measurable_ringleaderIter_domRestrict hn hvar hfair γ sMin x₀ (k - k % n)
  exact integral_inner_gradEst_sub_eq_zero_of_roundStart hn hvar hfair γ sMin x₀ k
    ⟨fun u ↦ gradient (globalObj loss μ) (Φ u),
      hLip.continuous_grad.measurable.comp hΦ_m, fun ω ↦ by rw [hΦ_eq ω]⟩
    (memLp_grad_globalObj_ringleaderIter hn hvar hsmooth hfair γ sMin x₀ (k - k % n))

end SmoothPropagation

end Papers.arxiv_2509_22860

end
