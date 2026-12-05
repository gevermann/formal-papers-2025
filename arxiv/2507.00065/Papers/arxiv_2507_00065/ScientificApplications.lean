module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James C. Hateley, "Segmentation-Based
   Regression for Quantum Neural Networks", arXiv:2507.00065 (v1),
   https://arxiv.org/abs/2507.00065. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Papers.arxiv_2507_00065.DigitLattice

/-!
# Scientific Applications, Probabilistic Beam Retention, Clipping, and 1D Wave Inversion

Formalizes Section 4 (*Applications to Scientific Computation*) of *Segmentation-Based Regression
for Quantum Neural Networks* (James C. Hateley, `arXiv:2507.00065v1`) under standard Lean axioms.

## Main declarations & source correspondence

* `4.tex:5-37`: `parametricPDEForward`, `qnnDigitPostProcess`, `exists_mem_qnnDigitPostProcess`,
  `forwardError_qnnDigitPostProcess_le`, `IsValidVecDigits.qnnDigitPostProcess`.
* `4.tex:58-104`: `checkpointDropBound`, `multiCheckpointDropBound`, `beam_inclusion_prob_eq`,
  `checkpoint_dropEvent_prob_le`, `singleLayer_retention_prob_ge`, `singleLayer_dropEvent_prob_le`,
  `multiCheckpoint_independent_failure_prob_le`, `sequential_beam_drop_not_le_pow_counterexample`,
  `beam_ranking_pruning_counterexample`.
* `4.tex:110-156, 203-207`: `clipping_error_bound`, `clipping_error_of_gt_thetaMax`,
  `clipping_error_of_lt_thetaMin`, `signed_clipping_error_bound`, `wave_beam2_thetaMax_gt_one`.
* `4.tex:161-265`: `waveInitialDisp`, `waveModalSolution`, `waveModalSolution_zero_left`,
  `waveModalSolution_one_left`, `waveModalSolution_zero_right`, `deriv_waveModalSolution_time_zero`,
  `waveModalSolution_pde`, `waveForwardModel`, `norm_waveForwardModel_sub_le`.

## Mathematical notes

* `4.tex:65, 92` (Lemma 3): `(1 - ∏_{k,i} p_{k,i}^w)^{⌊d/s⌋}` bounds independent retries
  (`⋂ t, fail t`), not sequential beam search without restarts (`⋃ t, fail t`), where
  `1 - (1 - q)^{⌊d/s⌋} > q^{⌊d/s⌋}` (`sequential_beam_drop_not_le_pow_counterexample`), and greedy
  top-`w` prefix ranking can prune `y*` even at `p = 1` (`beam_ranking_pruning_counterexample`).
* `4.tex:203-207`: `thetaMax b 7 7 ≥ 2^8 - 2^{-7} > 1 > 0.75` (`wave_beam2_thetaMax_gt_one`), so
  `1.0` clipping reflects normalized `[0, 1]` coordinates.
-/

public section

namespace Papers.arxiv_2507_00065

open MeasureTheory ProbabilityTheory

/-! ### 1. Parametric PDE Forward Model and Digitwise Post-Processing of QNN Output -/

/-- Forward model `F(θ) = O(u(θ)) ∈ ℝ^L` from PDE map `u` and observation operator `obs`. -/
def parametricPDEForward {Param Sol : Type*} {L : ℕ}
    (u : Param → Sol) (obs : Sol → EuclideanSpace ℝ (Fin L)) (θ : Param) :
    EuclideanSpace ℝ (Fin L) := obs (u θ)

theorem parametricPDEForward_def {Param Sol : Type*} {L : ℕ}
    (u : Param → Sol) (obs : Sol → EuclideanSpace ℝ (Fin L)) (θ : Param) :
    parametricPDEForward u obs θ = obs (u θ) := by rfl

@[simp, grind =]
theorem forwardError_parametricPDEForward {M L : ℕ} {Sol : Type*}
    (u : EuclideanSpace ℝ (Fin M) → Sol) (obs : Sol → EuclideanSpace ℝ (Fin L))
    (x : EuclideanSpace ℝ (Fin L)) (θ : EuclideanSpace ℝ (Fin M)) :
    forwardError (parametricPDEForward u obs) x θ = ‖obs (u θ) - x‖ ^ 2 := by
  rw [forwardError_def, parametricPDEForward_def]

/-- Single-digit QNN post-processing refinement at `(k, i)` over candidate set `C`. -/
noncomputable def qnnDigitPostProcess {M L : ℕ} (b n m : ℕ)
    (F : EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin L))
    (x : EuclideanSpace ℝ (Fin L)) (k : Fin M) (i : ℤ) (C : Finset ℕ)
    (y : Fin M → ℤ → ℕ) : Fin M → ℤ → ℕ :=
  if hC : C.Nonempty then
    perturbDigitTable k i (Finset.exists_min_image C
      (fun j ↦ forwardError F x (vecDigitEval M b n m (perturbDigitTable k i j y))) hC).choose y
  else y

@[simp, grind =]
theorem qnnDigitPostProcess_empty {M L : ℕ} (b n m : ℕ)
    (F : EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin L))
    (x : EuclideanSpace ℝ (Fin L)) (k : Fin M) (i : ℤ) (y : Fin M → ℤ → ℕ) :
    qnnDigitPostProcess b n m F x k i ∅ y = y := by simp [qnnDigitPostProcess]

/-- When `C` is nonempty, `qnnDigitPostProcess` selects `j_star ∈ C` minimizing `forwardError`. -/
theorem exists_mem_qnnDigitPostProcess {M L : ℕ} (b n m : ℕ)
    (F : EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin L)) (x : EuclideanSpace ℝ (Fin L))
    (k : Fin M) (i : ℤ) {C : Finset ℕ} (hC : C.Nonempty) (y : Fin M → ℤ → ℕ) :
    ∃ j_star ∈ C, qnnDigitPostProcess b n m F x k i C y = perturbDigitTable k i j_star y ∧
      ∀ j ∈ C, forwardError F x (vecDigitEval M b n m (qnnDigitPostProcess b n m F x k i C y)) ≤
        forwardError F x (vecDigitEval M b n m (perturbDigitTable k i j y)) := by
  let hmin := Finset.exists_min_image C
    (fun j ↦ forwardError F x (vecDigitEval M b n m (perturbDigitTable k i j y))) hC
  exact ⟨hmin.choose, hmin.choose_spec.1, by simp [qnnDigitPostProcess, hC],
    fun j hj ↦ by simpa [qnnDigitPostProcess, hC] using hmin.choose_spec.2 j hj⟩

theorem forwardError_qnnDigitPostProcess_le_of_mem {M L : ℕ} (b n m : ℕ)
    (F : EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin L)) (x : EuclideanSpace ℝ (Fin L))
    (k : Fin M) (i : ℤ) {C : Finset ℕ} (y : Fin M → ℤ → ℕ) {j : ℕ} (hj : j ∈ C) :
    forwardError F x (vecDigitEval M b n m (qnnDigitPostProcess b n m F x k i C y)) ≤
      forwardError F x (vecDigitEval M b n m (perturbDigitTable k i j y)) :=
  (exists_mem_qnnDigitPostProcess b n m F x k i ⟨j, hj⟩ y).choose_spec.2.2 j hj

theorem forwardError_qnnDigitPostProcess_le {M L : ℕ} (b n m : ℕ)
    (F : EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin L)) (x : EuclideanSpace ℝ (Fin L))
    (k : Fin M) (i : ℤ) {C : Finset ℕ} (y : Fin M → ℤ → ℕ) (hyC : y k i ∈ C) :
    forwardError F x (vecDigitEval M b n m (qnnDigitPostProcess b n m F x k i C y)) ≤
      forwardError F x (vecDigitEval M b n m y) := by
  simpa using forwardError_qnnDigitPostProcess_le_of_mem b n m F x k i y hyC

theorem IsValidVecDigits.qnnDigitPostProcess {M L b n m : ℕ}
    (F : EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin L)) (x : EuclideanSpace ℝ (Fin L))
    (k : Fin M) {i : ℤ} (hi : i ∈ digitIndices n m) {C : Finset ℕ}
    (hC_sub : C ⊆ Finset.range b) {y : Fin M → ℤ → ℕ} (hy : IsValidVecDigits M b n m y) :
    IsValidVecDigits M b n m
      (Papers.arxiv_2507_00065.qnnDigitPostProcess b n m F x k i C y) := by
  by_cases hC : C.Nonempty
  · rcases exists_mem_qnnDigitPostProcess b n m F x k i hC y with ⟨j_star, hj, h_eq, _⟩
    rw [h_eq]; exact hy.perturbDigitTable k hi (Finset.mem_range.mp (hC_sub hj))
  · rw [Finset.not_nonempty_iff_eq_empty.mp hC, qnnDigitPostProcess_empty]; exact hy

/-! ### 2. Beam Retention under Non-Uniform Digitwise Sampling -/

/-- Single-checkpoint beam drop upper bound `1 - ∏_{k=1}^M ∏_{i ∈ I_j} p_{k,i}^w`. -/
def checkpointDropBound (M w : ℕ) (I_j : Finset ℤ) (p : Fin M → ℤ → ℝ) : ℝ :=
  1 - ∏ k : Fin M, ∏ i ∈ I_j, (p k i) ^ w

theorem checkpointDropBound_def (M w : ℕ) (I_j : Finset ℤ) (p : Fin M → ℤ → ℝ) :
    checkpointDropBound M w I_j p = 1 - ∏ k : Fin M, ∏ i ∈ I_j, (p k i) ^ w := by rfl

/-- Multi-checkpoint drop bound `(1 - ∏_{k=1}^M ∏_{i=-m}^n p_{k,i}^w)^{⌊d/s⌋}`. -/
def multiCheckpointDropBound (M n m w s : ℕ) (p : Fin M → ℤ → ℝ) : ℝ :=
  (1 - ∏ k : Fin M, ∏ i ∈ digitIndices n m, (p k i) ^ w) ^ (digitDepth n m / s)

theorem multiCheckpointDropBound_def (M n m w s : ℕ) (p : Fin M → ℤ → ℝ) :
    multiCheckpointDropBound M n m w s p =
      (1 - ∏ k : Fin M, ∏ i ∈ digitIndices n m, (p k i) ^ w) ^ (digitDepth n m / s) := by rfl

theorem multiCheckpointDropBound_eq_pow (M n m w s : ℕ) (p : Fin M → ℤ → ℝ) :
    multiCheckpointDropBound M n m w s p =
      (checkpointDropBound M w (digitIndices n m) p) ^ (digitDepth n m / s) := by rfl

theorem prod_checkpoint_pow_eq (M w : ℕ) (I_j : Finset ℤ) (p : Fin M → ℤ → ℝ) :
    (∏ k : Fin M, ∏ i ∈ I_j, (p k i) ^ w) = (∏ k : Fin M, ∏ i ∈ I_j, p k i) ^ w := by
  simp_rw [Finset.prod_pow]

theorem checkpointDropBound_eq_one_sub_pow (M w : ℕ) (I_j : Finset ℤ) (p : Fin M → ℤ → ℝ) :
    checkpointDropBound M w I_j p = 1 - (∏ k : Fin M, ∏ i ∈ I_j, p k i) ^ w := by
  rw [checkpointDropBound_def, prod_checkpoint_pow_eq]

theorem checkpointDropBound_bounds {M w : ℕ} (I_j : Finset ℤ) {p : Fin M → ℤ → ℝ}
    (hp : ∀ k : Fin M, ∀ i : ℤ, 0 ≤ p k i ∧ p k i ≤ 1) :
    0 ≤ checkpointDropBound M w I_j p ∧ checkpointDropBound M w I_j p ≤ 1 := by
  have h0 : 0 ≤ ∏ k : Fin M, ∏ i ∈ I_j, (p k i) ^ w :=
    Finset.prod_nonneg (fun k _ ↦ Finset.prod_nonneg (fun i _ ↦ pow_nonneg (hp k i).1 w))
  have h1 : ∏ k : Fin M, ∏ i ∈ I_j, (p k i) ^ w ≤ 1 := Finset.prod_le_one₀ (fun k _ ↦
      Finset.prod_nonneg (fun i _ ↦ pow_nonneg (hp k i).1 w)) (fun k _ ↦ Finset.prod_le_one₀
      (fun i _ ↦ pow_nonneg (hp k i).1 w) (fun i _ ↦ pow_le_one₀ (hp k i).1 (hp k i).2))
  rw [checkpointDropBound_def]; constructor <;> linarith

theorem multiCheckpointDropBound_bounds {M n m w s : ℕ} {p : Fin M → ℤ → ℝ}
    (hp : ∀ k : Fin M, ∀ i : ℤ, 0 ≤ p k i ∧ p k i ≤ 1) :
    0 ≤ multiCheckpointDropBound M n m w s p ∧ multiCheckpointDropBound M n m w s p ≤ 1 := by
  rw [multiCheckpointDropBound_eq_pow]
  exact (checkpointDropBound_bounds (digitIndices n m) hp).elim
    (fun h0 h1 ↦ ⟨pow_nonneg h0 _, pow_le_one₀ h0 h1⟩)

theorem checkpointDropBound_mono_subset {M n m w : ℕ} {I_j : Finset ℤ}
    (hI : I_j ⊆ digitIndices n m) {p : Fin M → ℤ → ℝ}
    (hp : ∀ k : Fin M, ∀ i : ℤ, 0 ≤ p k i ∧ p k i ≤ 1) :
    checkpointDropBound M w I_j p ≤ checkpointDropBound M w (digitIndices n m) p := by
  rw [checkpointDropBound_def, checkpointDropBound_def]
  have h_prod : (∏ k : Fin M, ∏ i ∈ digitIndices n m, (p k i) ^ w) ≤
      ∏ k : Fin M, ∏ i ∈ I_j, (p k i) ^ w :=
    Finset.prod_le_prod₀ (fun k _ ↦ Finset.prod_nonneg (fun i _ ↦ pow_nonneg (hp k i).1 w))
      (fun k _ ↦ Finset.prod_le_prod_of_subset_of_le_one₀ hI
        (fun i _ ↦ pow_nonneg (hp k i).1 w) (fun i _ _ ↦ pow_le_one₀ (hp k i).1 (hp k i).2))
  linarith

theorem singleLayer_retention_lower_bound {M w : ℕ} (i : ℤ) {p_min : ℝ} (hp_min : 0 ≤ p_min)
    {p : Fin M → ℤ → ℝ} (hp : ∀ k : Fin M, p_min ≤ p k i) :
    p_min ^ (M * w) ≤ ∏ k : Fin M, (p k i) ^ w := by
  rw [show p_min ^ (M * w) = ∏ _k : Fin M, p_min ^ w by simp [← pow_mul, mul_comm]]
  exact Finset.prod_le_prod₀ (fun _ _ ↦ pow_nonneg hp_min w)
    (fun k _ ↦ pow_le_pow_left₀ hp_min (hp k) w)

theorem checkpointDropBound_singleton_le {M w : ℕ} (i : ℤ) {p_min : ℝ} (hp_min : 0 ≤ p_min)
    {p : Fin M → ℤ → ℝ} (hp : ∀ k : Fin M, p_min ≤ p k i) :
    checkpointDropBound M w {i} p ≤ 1 - p_min ^ (M * w) := by
  rw [checkpointDropBound_def]; simp only [Finset.prod_singleton]
  linarith [singleLayer_retention_lower_bound (w := w) i hp_min hp]

/-- Exact joint candidate-inclusion probability on `(Ω, μ)` for independent events `inCand`
indexed by `(b, k, i) ∈ Fin w × Fin M × I_j` (`4.tex:80-85`). -/
theorem beam_inclusion_prob_eq {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {M w : ℕ} (I_j : Finset ℤ) (p : Fin M → ℤ → ℝ)
    (inCand : Fin w × Fin M × ℤ → Set Ω) (h_indep : iIndepSet inCand μ)
    (hp_nonneg : ∀ k : Fin M, ∀ i ∈ I_j, 0 ≤ p k i)
    (h_prob : ∀ b : Fin w, ∀ k : Fin M, ∀ i ∈ I_j,
      μ (inCand (b, k, i)) = ENNReal.ofReal (p k i)) :
    μ.real (⋂ b : Fin w, ⋂ k : Fin M, ⋂ i ∈ I_j, inCand (b, k, i)) =
      ∏ k : Fin M, ∏ i ∈ I_j, (p k i) ^ w := by
  let S : Finset (Fin w × Fin M × ℤ) := Finset.univ ×ˢ Finset.univ ×ˢ I_j
  have h_inter : (⋂ b : Fin w, ⋂ k : Fin M, ⋂ i ∈ I_j, inCand (b, k, i)) =
      ⋂ x ∈ S, inCand x := by ext ω; simp [S]
  have h_prod : (∏ x ∈ S, (μ (inCand x)).toReal) =
      ∏ _b : Fin w, ∏ k : Fin M, ∏ i ∈ I_j, p k i := by
    simp only [S, Finset.prod_product]; refine Finset.prod_congr rfl (fun b _ ↦
      Finset.prod_congr rfl (fun k _ ↦ Finset.prod_congr rfl (fun i hi ↦ by
        rw [h_prob b k i hi, ENNReal.toReal_ofReal (hp_nonneg k i hi)])))
  rw [h_inter, measureReal_def, h_indep.meas_biInter S, ENNReal.toReal_prod, h_prod,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin, prod_checkpoint_pow_eq]

/-- On `(Ω, μ)`, if `dropEvent ⊆ (⋂ b, ⋂ k, ⋂ i ∈ I_j, inCand (b, k, i))ᶜ`, then
`μ.real dropEvent ≤ checkpointDropBound M w I_j p` (`4.tex:61, 89`). -/
theorem checkpoint_dropEvent_prob_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {M w : ℕ} (I_j : Finset ℤ) (p : Fin M → ℤ → ℝ)
    (inCand : Fin w × Fin M × ℤ → Set Ω)
    (h_meas : ∀ b : Fin w, ∀ k : Fin M, ∀ i ∈ I_j, MeasurableSet (inCand (b, k, i)))
    (h_indep : iIndepSet inCand μ) (hp_nonneg : ∀ k : Fin M, ∀ i ∈ I_j, 0 ≤ p k i)
    (h_prob : ∀ b : Fin w, ∀ k : Fin M, ∀ i ∈ I_j,
      μ (inCand (b, k, i)) = ENNReal.ofReal (p k i))
    (dropEvent : Set Ω)
    (h_drop : dropEvent ⊆ (⋂ b : Fin w, ⋂ k : Fin M, ⋂ i ∈ I_j, inCand (b, k, i))ᶜ) :
    μ.real dropEvent ≤ checkpointDropBound M w I_j p := by
  have hm : MeasurableSet (⋂ b : Fin w, ⋂ k : Fin M, ⋂ i ∈ I_j, inCand (b, k, i)) :=
    MeasurableSet.iInter (fun b ↦ MeasurableSet.iInter (fun k ↦
      MeasurableSet.biInter (Finset.countable_toSet I_j) (fun i hi ↦ h_meas b k i hi)))
  exact (measureReal_mono h_drop).trans_eq (by rw [probReal_compl_eq_one_sub hm,
    beam_inclusion_prob_eq μ I_j p inCand h_indep hp_nonneg h_prob, checkpointDropBound_def])

/-- Lower bound `p_min ^ (M * w)` on single-layer prefix retention (`4.tex:99-104`). -/
theorem singleLayer_retention_prob_ge {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {M w : ℕ} (i : ℤ) {p_min : ℝ} (hp_min : 0 ≤ p_min)
    (inCand : Fin w × Fin M × ℤ → Set Ω) (h_indep : iIndepSet inCand μ)
    (h_prob_ge : ∀ b : Fin w, ∀ k : Fin M, ENNReal.ofReal p_min ≤ μ (inCand (b, k, i))) :
    p_min ^ (M * w) ≤ μ.real (⋂ b : Fin w, ⋂ k : Fin M, inCand (b, k, i)) := by
  let S : Finset (Fin w × Fin M × ℤ) := Finset.univ ×ˢ Finset.univ ×ˢ {i}
  have h_inter : (⋂ b : Fin w, ⋂ k : Fin M, inCand (b, k, i)) =
      ⋂ x ∈ S, inCand x := by ext ω; simp [S]
  have h_meas := h_indep.meas_biInter S
  have h_prod_ge : ENNReal.ofReal (p_min ^ (M * w)) ≤ ∏ x ∈ S, μ (inCand x) := by
    rw [show ENNReal.ofReal (p_min ^ (M * w)) = ∏ _x ∈ S, ENNReal.ofReal p_min by
      rw [Finset.prod_const, show S.card = M * w by simp [S, mul_comm],
        ← ENNReal.ofReal_pow hp_min]]
    exact Finset.prod_le_prod (fun x hx ↦ by
      rcases x with ⟨b, k, i'⟩; have hi' : i = i' := by simpa [S] using hx
      subst hi'; exact h_prob_ge b k)
  rw [h_inter, measureReal_def, h_meas, ← ENNReal.toReal_ofReal (pow_nonneg hp_min _)]
  exact ENNReal.toReal_mono (h_meas ▸ measure_ne_top μ _) h_prod_ge

/-- Upper bound `1 - p_min ^ (M * w)` on single-layer drop probability (`4.tex:99-104`). -/
theorem singleLayer_dropEvent_prob_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {M w : ℕ} (i : ℤ) {p_min : ℝ} (hp_min : 0 ≤ p_min)
    (inCand : Fin w × Fin M × ℤ → Set Ω)
    (h_meas : ∀ b : Fin w, ∀ k : Fin M, MeasurableSet (inCand (b, k, i)))
    (h_indep : iIndepSet inCand μ)
    (h_prob_ge : ∀ b : Fin w, ∀ k : Fin M, ENNReal.ofReal p_min ≤ μ (inCand (b, k, i)))
    (dropEvent : Set Ω)
    (h_drop : dropEvent ⊆ (⋂ b : Fin w, ⋂ k : Fin M, inCand (b, k, i))ᶜ) :
    μ.real dropEvent ≤ 1 - p_min ^ (M * w) := by
  have hm := MeasurableSet.iInter (fun b ↦ MeasurableSet.iInter (fun k ↦ h_meas b k))
  exact (measureReal_mono h_drop).trans ((probReal_compl_eq_one_sub hm).trans_le
    (sub_le_sub_left (singleLayer_retention_prob_ge μ i hp_min inCand h_indep h_prob_ge) 1))

/-- Across `K = digitDepth n m / s` independent retry trials `fail : Fin K → Set Ω`,
`μ.real (⋂ t, fail t) ≤ multiCheckpointDropBound M n m w s p` (`4.tex:65`). -/
theorem multiCheckpoint_independent_failure_prob_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (M n m w s : ℕ) (p : Fin M → ℤ → ℝ)
    (fail : Fin (digitDepth n m / s) → Set Ω) (h_indep : iIndepSet fail μ)
    (h_fail : ∀ t : Fin (digitDepth n m / s),
      μ.real (fail t) ≤ checkpointDropBound M w (digitIndices n m) p) :
    μ.real (⋂ t : Fin (digitDepth n m / s), fail t) ≤
      multiCheckpointDropBound M n m w s p := by
  have h_meas : μ (⋂ t, fail t) = ∏ t, μ (fail t) := by
    simpa using h_indep.meas_biInter (Finset.univ : Finset (Fin (digitDepth n m / s)))
  rw [measureReal_def, h_meas, ENNReal.toReal_prod, multiCheckpointDropBound_eq_pow,
    show (checkpointDropBound M w (digitIndices n m) p) ^ (digitDepth n m / s) =
      ∏ _t : Fin (digitDepth n m / s), checkpointDropBound M w (digitIndices n m) p by simp]
  exact Finset.prod_le_prod₀ (fun _ _ ↦ measureReal_nonneg) (fun t _ ↦ h_fail t)

/-- Counterexample (`4.tex:65, 92`): in sequential beam search without restarts across
`K = digitDepth 3 0 / 2 = 2` independent checkpoints (`M = 1, w = 1, p = 1/2`), permanent drop
`⋃ t, fail t` has probability `255/256 > 225/256 = multiCheckpointDropBound 1 3 0 1 2 p`, whereas
`⋂ t, fail t` (independent retries) equals `225/256`. -/
theorem sequential_beam_drop_not_le_pow_counterexample :
    let p : Fin 1 → ℤ → ℝ := fun _ _ ↦ (1 / 2 : ℝ)
    ∃ (μ : Measure (Bool × Bool)) (_ : IsProbabilityMeasure μ) (fail : Fin 2 → Set (Bool × Bool)),
      iIndepSet fail μ ∧
      (∀ t : Fin 2, μ.real (fail t) = 15 / 16 ∧
        μ.real (fail t) = checkpointDropBound 1 1 (digitIndices 3 0) p) ∧
      μ.real (⋂ t : Fin 2, fail t) = 225 / 256 ∧
      μ.real (⋂ t : Fin 2, fail t) = multiCheckpointDropBound 1 3 0 1 2 p ∧
      μ.real (⋃ t : Fin 2, fail t) = 255 / 256 ∧
      multiCheckpointDropBound 1 3 0 1 2 p < μ.real (⋃ t : Fin 2, fail t) := by
  classical
  intro p
  let wt : Bool × Bool → NNReal := fun ab ↦
    ⟨(if ab.1 then 15 / 16 else 1 / 16) * (if ab.2 then 15 / 16 else 1 / 16), by
      split_ifs <;> norm_num⟩
  have hwt (ab : Bool × Bool) : (wt ab : ℝ) =
      (if ab.1 then 15 / 16 else 1 / 16) * (if ab.2 then 15 / 16 else 1 / 16) := rfl
  have h_sum : ∑ ab : Bool × Bool, (wt ab : ENNReal) = 1 := by
    rw [← ENNReal.ofNNReal_finsetSum, ← ENNReal.coe_one, ENNReal.coe_inj, ← NNReal.coe_inj,
      NNReal.coe_sum]; simp [Fintype.sum_prod_type, hwt]; norm_num
  let pmf : PMF (Bool × Bool) := PMF.ofFintype (fun ab ↦ (wt ab : ENNReal)) h_sum
  let μ : Measure (Bool × Bool) := pmf.toMeasure
  let fail : Fin 2 → Set (Bool × Bool) :=
    fun t ↦ if t = 0 then {ab | ab.1 = true} else {ab | ab.2 = true}
  have h_meas_eq (s : Set (Bool × Bool)) :
      μ s = ((∑ ab : Bool × Bool, if ab ∈ s then wt ab else 0 : NNReal) : ENNReal) := by
    rw [PMF.toMeasure_apply_fintype pmf s, ENNReal.ofNNReal_finsetSum]
    exact Fintype.sum_congr _ _ (fun ab ↦ by
      by_cases h : ab ∈ s <;> simp [Set.indicator, h, pmf, PMF.ofFintype_apply])
  have h_real_eq (s : Set (Bool × Bool)) :
      μ.real s = ∑ ab : Bool × Bool, if ab ∈ s then (wt ab : ℝ) else 0 := by
    rw [measureReal_def, h_meas_eq, ENNReal.coe_toReal, NNReal.coe_sum]
    exact Finset.sum_congr rfl (fun ab _ ↦ by split_ifs <;> simp)
  have hf01 : μ (fail 0 ∩ fail 1) = μ (fail 0) * μ (fail 1) := by
    simp only [h_meas_eq, ← ENNReal.coe_mul, ENNReal.coe_inj, ← NNReal.coe_inj, NNReal.coe_mul,
      NNReal.coe_sum]; simp [Fintype.sum_prod_type, fail, hwt]; norm_num
  have h_indep : iIndepSet fail μ := by
    rw [iIndepSet_iff_meas_biInter (fun _ ↦ MeasurableSet.of_discrete)]
    intro s; by_cases h0 : (0 : Fin 2) ∈ s <;> by_cases h1 : (1 : Fin 2) ∈ s
    · rw [show s = {0, 1} by ext t; fin_cases t <;> simp [h0, h1]]
      simp [Finset.prod_pair (by decide : (0 : Fin 2) ≠ 1), hf01]
    · rw [show s = {0} by ext t; fin_cases t <;> simp [h0, h1]]; simp
    · rw [show s = {1} by ext t; fin_cases t <;> simp [h0, h1]]; simp
    · rw [show s = ∅ by ext t; fin_cases t <;> simp [h0, h1]]; simp
  have h_bound : checkpointDropBound 1 1 (digitIndices 3 0) p = 15 / 16 := by
    have h_idx : digitIndices 3 0 = ({0, 1, 2, 3} : Finset ℤ) := by
      ext i; simp only [mem_digitIndices, Finset.mem_insert, Finset.mem_singleton]; omega
    rw [checkpointDropBound_def, Finset.univ_unique, Fin.default_eq_zero,
      Finset.prod_singleton, h_idx]; norm_num [p]
  have h_multi : multiCheckpointDropBound 1 3 0 1 2 p = 225 / 256 := by
    rw [multiCheckpointDropBound_eq_pow, h_bound,
      show digitDepth 3 0 / 2 = 2 by rw [digitDepth_def]]; norm_num
  have ht (t : Fin 2) : μ.real (fail t) = 15 / 16 := by
    fin_cases t <;> (rw [h_real_eq]; simp [Fintype.sum_prod_type, fail, hwt]; norm_num)
  have hi : μ.real (⋂ t : Fin 2, fail t) = 225 / 256 := by
    rw [show (⋂ t : Fin 2, fail t) = fail 0 ∩ fail 1 by ext x; simp [Fin.forall_fin_two],
      h_real_eq]; simp [Fintype.sum_prod_type, fail, hwt]; norm_num
  have hu : μ.real (⋃ t : Fin 2, fail t) = 255 / 256 := by
    rw [show (⋃ t : Fin 2, fail t) = fail 0 ∪ fail 1 by ext x; simp [Fin.exists_fin_two],
      h_real_eq]; simp [Fintype.sum_prod_type, fail, hwt]; norm_num
  exact ⟨μ, PMF.toMeasure.isProbabilityMeasure pmf, fail, h_indep,
    fun t ↦ ⟨ht t, (ht t).trans h_bound.symm⟩, hi, hi.trans h_multi.symm, hu, by linarith⟩

/-- Counterexample (`4.tex:74-86, 99-104`): even with `p_{k,i} = 1` (`checkpointDropBound = 0`),
deterministic top-`1` prefix ranking at the coarse layer prunes `y_star` with
probability `1 > 0`. -/
theorem beam_ranking_pruning_counterexample :
    let F : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := id
    let x : EuclideanSpace ℝ (Fin 1) := (WithLp.equiv 2 (Fin 1 → ℝ)).symm (fun _ ↦ (6 / 5 : ℝ))
    let p : Fin 1 → ℤ → ℝ := fun _ _ ↦ 1
    let y₀ : Fin 1 → ℤ → ℕ := fun _ _ ↦ 0
    let y_star : Fin 1 → ℤ → ℕ := fun _ i ↦ if i = 0 then 1 else 0
    let y_greedy : Fin 1 → ℤ → ℕ := fun _ i ↦ if i = 1 then 1 else 0
    let C : Unit → Fin 1 → ℤ → Finset ℕ := fun _ _ _ ↦ {0, 1}
    let inCand : Fin 1 × Fin 1 × ℤ → Set Unit :=
      fun q ↦ {ω : Unit | y_star q.2.1 q.2.2 ∈ C ω q.2.1 q.2.2}
    let dropEvent : Set Unit :=
      {ω : Unit | qnnDigitPostProcess 2 1 0 F x 0 1 (C ω 0 1) y₀ ≠ y_star}
    IsValidVecDigits 1 2 1 0 y_star ∧ IsValidVecDigits 1 2 1 0 y_greedy ∧
    (∀ y, IsValidVecDigits 1 2 1 0 y → y ≠ y_star →
      forwardError F x (vecDigitEval 1 2 1 0 y_star) <
        forwardError F x (vecDigitEval 1 2 1 0 y)) ∧
    checkpointDropBound 1 1 (digitIndices 1 0) p = 0 ∧
    qnnDigitPostProcess 2 1 0 F x 0 1 {0, 1} y₀ = y_greedy ∧ y_greedy ≠ y_star ∧
    ∃ (μ : Measure Unit) (_ : IsProbabilityMeasure μ),
      iIndepSet inCand μ ∧
      (∀ b k, ∀ i ∈ digitIndices 1 0, μ (inCand (b, k, i)) = ENNReal.ofReal (p k i)) ∧
      μ.real dropEvent = 1 ∧
      checkpointDropBound 1 1 (digitIndices 1 0) p < μ.real dropEvent := by
  intro F x p y₀ y_star y_greedy C inCand dropEvent
  have hI : digitIndices 1 0 = ({0, 1} : Finset ℤ) := by
    ext i; simp only [mem_digitIndices, Finset.mem_insert, Finset.mem_singleton]; omega
  have h_err (y : Fin 1 → ℤ → ℕ) :
      forwardError F x (vecDigitEval 1 2 1 0 y) = ((y 0 0 : ℝ) + 2 * (y 0 1 : ℝ) - 6 / 5) ^ 2 := by
    rw [forwardError_def, EuclideanSpace.norm_sq_eq]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, F, id_eq,
      PiLp.sub_apply, Real.norm_eq_abs, sq_abs, vecDigitEval_apply, scalarDigitEval_def, hI,
      Finset.sum_pair (by decide : (0 : ℤ) ≠ 1)]; norm_num [x]; ring
  have h_valid (j : ℤ) (hj : j ∈ ({0, 1} : Finset ℤ)) :
      IsValidVecDigits 1 2 1 0 (fun _ i ↦ if i = j then 1 else 0) := by
    rw [isValidVecDigits_iff, Fin.forall_fin_one, isValidScalarDigits_iff]
    refine ⟨fun i _ ↦ by split_ifs <;> omega, fun i hi ↦ ?_⟩
    rw [hI] at hi; split_ifs with h <;> [exact absurd (h ▸ hj) hi; rfl]
  have h_min : ∀ y, IsValidVecDigits 1 2 1 0 y → y ≠ y_star →
      forwardError F x (vecDigitEval 1 2 1 0 y_star) <
        forwardError F x (vecDigitEval 1 2 1 0 y) := by
    intro y hy hne
    rw [isValidVecDigits_iff, Fin.forall_fin_one, isValidScalarDigits_iff] at hy
    have hy0 : y 0 0 < 2 := hy.1 0 (by rw [hI]; simp)
    have hy1 : y 0 1 < 2 := hy.1 1 (by rw [hI]; simp)
    have h_not : ¬ (y 0 0 = 1 ∧ y 0 1 = 0) := by
      rintro ⟨h0, h1⟩; apply hne; funext k i; rw [Fin.eq_zero k]
      by_cases hi : i ∈ digitIndices 1 0
      · rcases (by simpa [hI] using hi : i = 0 ∨ i = 1) with rfl | rfl <;> simp [y_star, h0, h1]
      · rw [hy.2 i hi]; simp [y_star, show i ≠ 0 from fun h ↦ hi (hI ▸ by simp [h])]
    rw [h_err y_star, h_err y]; simp only [y_star, ↓reduceIte, one_ne_zero]
    interval_cases h0 : y 0 0 <;> interval_cases h1 : y 0 1 <;> simp_all <;> norm_num
  have h_drop0 : checkpointDropBound 1 1 (digitIndices 1 0) p = 0 := by
    simp [checkpointDropBound_def, p]
  have h_post : qnnDigitPostProcess 2 1 0 F x 0 1 {0, 1} y₀ = y_greedy := by
    rcases exists_mem_qnnDigitPostProcess 2 1 0 F x 0 1 (C := {0, 1}) ⟨0, by simp⟩ y₀ with
      ⟨j, hj, h_eq, h_le⟩
    rcases Finset.mem_insert.mp hj with rfl | hj'
    · have h_cmp := h_le 1 (by simp); rw [h_eq, h_err, h_err] at h_cmp
      simp [perturbDigitTable_same, y₀] at h_cmp; norm_num at h_cmp
    · rw [h_eq, Finset.mem_singleton.mp hj']; funext k i; rw [Fin.eq_zero k]
      by_cases hi : i = 1
      · subst hi; simp [y_greedy]
      · simp [perturbDigitTable_of_ne_idx, y₀, y_greedy, hi]
  have h_ne : y_greedy ≠ y_star :=
    fun h_eq ↦ by have := congr_fun (congr_fun h_eq 0) 0; simp [y_greedy, y_star] at this
  have h_inCand : ∀ q, inCand q = Set.univ := fun q ↦
    Set.eq_univ_iff_forall.mpr fun _ ↦ by dsimp [inCand, C, y_star]; split_ifs <;> simp
  have h_drop : dropEvent = Set.univ := Set.eq_univ_iff_forall.mpr fun _ ↦ by
    dsimp [dropEvent, C]; rw [h_post]; exact h_ne
  refine ⟨h_valid 0 (by simp), h_valid 1 (by simp), h_min, h_drop0, h_post, h_ne,
    Measure.dirac (), inferInstance, ?_, (fun _ _ _ _ ↦ by rw [h_inCand]; simp [p]),
    by rw [h_drop]; simp, by rw [h_drop, h_drop0]; simp⟩
  rw [iIndepSet_iff_meas_biInter (fun q ↦ by rw [h_inCand]; exact MeasurableSet.univ)]
  intro s; simp [h_inCand]

/-! ### 3. Clipping Error Due to Digit Range Constraints -/

private theorem abs_sub_le_max_endpoints {a b x t : ℝ} (hax : a ≤ x) (hxb : x ≤ b) :
    |x - t| ≤ max 0 (max |t - b| |t - a|) :=
  (abs_le.mpr ⟨by linarith [le_abs_self (t - a), le_max_right |t - b| |t - a|],
    (show x - t ≤ -(t - b) by linarith).trans
      ((neg_le_abs _).trans (le_max_left _ _))⟩).trans (le_max_right 0 _)

theorem clipping_error_bound {b n m : ℕ} (hb : 1 ≤ b) (theta_star : ℝ) {theta_tilde : ℝ}
    (h_mem : theta_tilde ∈ scalarDigitLattice b n m) :
    |theta_tilde - theta_star| ≤
      max 0 (max |theta_star - thetaMax b n m| |theta_star - thetaMin|) :=
  (bounds_of_mem_scalarDigitLattice hb h_mem).elim abs_sub_le_max_endpoints

theorem clipping_error_of_gt_thetaMax {b n m : ℕ} (hb : 1 ≤ b) {theta_star : ℝ}
    (h_gt : thetaMax b n m < theta_star) :
    |thetaMax b n m - theta_star| = |theta_star - thetaMax b n m| ∧
      (∀ y ∈ scalarDigitLattice b n m, |thetaMax b n m - theta_star| ≤ |y - theta_star|) ∧
      (∀ y ∈ scalarDigitLattice b n m, y ≠ thetaMax b n m →
        |thetaMax b n m - theta_star| < |y - theta_star|) := by
  refine ⟨abs_sub_comm _ _, fun y hy ↦ ?_, fun y hy hne ↦ ?_⟩ <;>
    [have := (bounds_of_mem_scalarDigitLattice hb hy).2;
     have := lt_of_le_of_ne (bounds_of_mem_scalarDigitLattice hb hy).2 hne] <;>
    (rw [abs_of_neg (by linarith), abs_of_neg (by linarith)]; linarith)

theorem clipping_error_of_lt_thetaMin {b n m : ℕ} (hb : 1 ≤ b) {theta_star : ℝ}
    (h_lt : theta_star < thetaMin) :
    |thetaMin - theta_star| = |theta_star - thetaMin| ∧
      (∀ y ∈ scalarDigitLattice b n m, |thetaMin - theta_star| ≤ |y - theta_star|) ∧
      (∀ y ∈ scalarDigitLattice b n m, y ≠ thetaMin →
        |thetaMin - theta_star| < |y - theta_star|) := by
  refine ⟨abs_sub_comm _ _, fun y hy ↦ ?_, fun y hy hne ↦ ?_⟩ <;>
    [have := (bounds_of_mem_scalarDigitLattice hb hy).1;
     have := lt_of_le_of_ne (bounds_of_mem_scalarDigitLattice hb hy).1 (Ne.symm hne)] <;>
    (rw [abs_of_pos (by linarith), abs_of_pos (by linarith)]; linarith)

theorem signed_clipping_error_bound {b n m : ℕ} {y : ℤ → ℤ}
    (hy : IsValidSignedDigits b n m y) (theta_star : ℝ) :
    |signedScalarEval b n m y - theta_star| ≤
      max 0 (max |theta_star - thetaMaxSigned b n m| |theta_star - thetaMinSigned b n m|) :=
  (bounds_of_isValidSignedDigits hy).elim abs_sub_le_max_endpoints

/-- Clarification for `4.tex:203-207`: for every `b ≥ 2`, `thetaMax b 7 7 ≥ 2^8 - 2^{-7} > 1`. -/
theorem wave_beam2_thetaMax_gt_one {b : ℕ} (hb : 2 ≤ b) :
    (2 : ℝ) ^ (8 : ℤ) - (2 : ℝ) ^ (-7 : ℤ) ≤ thetaMax b 7 7 ∧
      (1 : ℝ) < thetaMax b 7 7 ∧ (3 / 4 : ℝ) < thetaMax b 7 7 := by
  rw [thetaMax_eq_zpow_sub hb 7 7]
  have hb_real : (2 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
  have h8 := pow_le_pow_left₀ (by positivity) hb_real 8
  have h7 : ((b : ℝ) ^ 7)⁻¹ ≤ ((2 : ℝ) ^ 7)⁻¹ :=
    inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) hb_real 7)
  have h_sub : (2 : ℝ) ^ (8 : ℤ) - (2 : ℝ) ^ (-7 : ℤ) ≤
      (b : ℝ) ^ ((7 : ℤ) + 1) - (b : ℝ) ^ (-(7 : ℤ)) := by norm_num at h8 h7 ⊢; linarith
  exact ⟨h_sub, by norm_num at h_sub ⊢; linarith, by norm_num at h_sub ⊢; linarith⟩

/-! ### 4. Analytical 1D Wave Equation Inverse Problem -/

/-- Initial displacement `u_0(x) = ∑_{k=1}^M θ_k sin(k π x)` in the Dirichlet sine basis. -/
noncomputable def waveInitialDisp (M : ℕ) (θ : EuclideanSpace ℝ (Fin M)) (x : ℝ) : ℝ :=
  ∑ k : Fin M, θ k * Real.sin (((k.1 + 1 : ℕ) : ℝ) * Real.pi * x)

theorem waveInitialDisp_def (M : ℕ) (θ : EuclideanSpace ℝ (Fin M)) (x : ℝ) :
    waveInitialDisp M θ x =
      ∑ k : Fin M, θ k * Real.sin (((k.1 + 1 : ℕ) : ℝ) * Real.pi * x) := by rfl

/-- Separation-of-variables solution `u(x, t) = ∑_{k=1}^M θ_k cos(k π c t) sin(k π x)`. -/
noncomputable def waveModalSolution (M : ℕ) (c : ℝ) (θ : EuclideanSpace ℝ (Fin M))
    (x t : ℝ) : ℝ :=
  ∑ k : Fin M, θ k * Real.cos (((k.1 + 1 : ℕ) : ℝ) * Real.pi * c * t) *
    Real.sin (((k.1 + 1 : ℕ) : ℝ) * Real.pi * x)

theorem waveModalSolution_def (M : ℕ) (c : ℝ) (θ : EuclideanSpace ℝ (Fin M)) (x t : ℝ) :
    waveModalSolution M c θ x t =
      ∑ k : Fin M, θ k * Real.cos (((k.1 + 1 : ℕ) : ℝ) * Real.pi * c * t) *
        Real.sin (((k.1 + 1 : ℕ) : ℝ) * Real.pi * x) := by rfl

@[simp, grind =]
theorem waveModalSolution_zero_left (M : ℕ) (c : ℝ) (θ : EuclideanSpace ℝ (Fin M)) (t : ℝ) :
    waveModalSolution M c θ 0 t = 0 := by simp [waveModalSolution_def]

@[simp, grind =]
theorem waveModalSolution_one_left (M : ℕ) (c : ℝ) (θ : EuclideanSpace ℝ (Fin M)) (t : ℝ) :
    waveModalSolution M c θ 1 t = 0 := by
  rw [waveModalSolution_def]; refine Finset.sum_eq_zero (fun k _ ↦ ?_)
  rw [show Real.sin (((k.1 + 1 : ℕ) : ℝ) * Real.pi * 1) = 0 by
    simpa [mul_one] using Real.sin_nat_mul_pi (k.1 + 1), mul_zero]

@[simp, grind =]
theorem waveModalSolution_zero_right (M : ℕ) (c : ℝ) (θ : EuclideanSpace ℝ (Fin M)) (x : ℝ) :
    waveModalSolution M c θ x 0 = waveInitialDisp M θ x := by
  simp [waveModalSolution_def, waveInitialDisp_def]

private theorem deriv_waveModalSolution_time (M : ℕ) (c : ℝ)
    (θ : EuclideanSpace ℝ (Fin M)) (x t : ℝ) :
    deriv (fun t' ↦ waveModalSolution M c θ x t') t =
      ∑ k : Fin M, - θ k * (((k.1 + 1 : ℕ) : ℝ) * Real.pi * c) *
        Real.sin (((k.1 + 1 : ℕ) : ℝ) * Real.pi * c * t) *
        Real.sin (((k.1 + 1 : ℕ) : ℝ) * Real.pi * x) := by
  simp_rw [waveModalSolution_def]; refine (HasDerivAt.fun_sum (fun k _ ↦ ?_)).deriv
  set ω : ℝ := ((k.1 + 1 : ℕ) : ℝ) * Real.pi; have h := (hasDerivAt_id' t).const_mul (ω * c)
  convert (h.cos.const_mul (θ k)).mul_const (Real.sin (ω * x)) using 1; ring

@[simp, grind =]
theorem deriv_waveModalSolution_time_zero (M : ℕ) (c : ℝ)
    (θ : EuclideanSpace ℝ (Fin M)) (x : ℝ) :
    deriv (fun t' ↦ waveModalSolution M c θ x t') 0 = 0 := by
  rw [deriv_waveModalSolution_time]; simp

private theorem deriv_deriv_waveModalSolution_time (M : ℕ) (c : ℝ)
    (θ : EuclideanSpace ℝ (Fin M)) (x t : ℝ) :
    deriv (deriv (fun t' ↦ waveModalSolution M c θ x t')) t =
      ∑ k : Fin M, - θ k * (((k.1 + 1 : ℕ) : ℝ) * Real.pi * c) ^ 2 *
        Real.cos (((k.1 + 1 : ℕ) : ℝ) * Real.pi * c * t) *
        Real.sin (((k.1 + 1 : ℕ) : ℝ) * Real.pi * x) := by
  rw [show deriv (fun t' ↦ waveModalSolution M c θ x t') = _ from
    funext (deriv_waveModalSolution_time M c θ x)]
  refine (HasDerivAt.fun_sum (fun k _ ↦ ?_)).deriv
  set ω : ℝ := ((k.1 + 1 : ℕ) : ℝ) * Real.pi; have h := (hasDerivAt_id' t).const_mul (ω * c)
  convert (h.sin.const_mul (- θ k * (ω * c))).mul_const (Real.sin (ω * x)) using 1; ring

private theorem deriv_waveModalSolution_space (M : ℕ) (c : ℝ)
    (θ : EuclideanSpace ℝ (Fin M)) (x t : ℝ) :
    deriv (fun x' ↦ waveModalSolution M c θ x' t) x =
      ∑ k : Fin M, θ k * (((k.1 + 1 : ℕ) : ℝ) * Real.pi) *
        Real.cos (((k.1 + 1 : ℕ) : ℝ) * Real.pi * c * t) *
        Real.cos (((k.1 + 1 : ℕ) : ℝ) * Real.pi * x) := by
  simp_rw [waveModalSolution_def]; refine (HasDerivAt.fun_sum (fun k _ ↦ ?_)).deriv
  set ω : ℝ := ((k.1 + 1 : ℕ) : ℝ) * Real.pi; have h := (hasDerivAt_id' x).const_mul ω
  convert h.sin.const_mul (θ k * Real.cos (ω * c * t)) using 1; ring

private theorem deriv_deriv_waveModalSolution_space (M : ℕ) (c : ℝ)
    (θ : EuclideanSpace ℝ (Fin M)) (x t : ℝ) :
    deriv (deriv (fun x' ↦ waveModalSolution M c θ x' t)) x =
      ∑ k : Fin M, - θ k * (((k.1 + 1 : ℕ) : ℝ) * Real.pi) ^ 2 *
        Real.cos (((k.1 + 1 : ℕ) : ℝ) * Real.pi * c * t) *
        Real.sin (((k.1 + 1 : ℕ) : ℝ) * Real.pi * x) := by
  rw [show deriv (fun x' ↦ waveModalSolution M c θ x' t) = _ from
    funext (fun x' ↦ deriv_waveModalSolution_space M c θ x' t)]
  refine (HasDerivAt.fun_sum (fun k _ ↦ ?_)).deriv
  set ω : ℝ := ((k.1 + 1 : ℕ) : ℝ) * Real.pi; have h := (hasDerivAt_id' x).const_mul ω
  convert h.cos.const_mul (θ k * ω * Real.cos (ω * c * t)) using 1; ring

/-- `waveModalSolution M c θ` satisfies `∂_t² u(x, t) = c² ∂_x² u(x, t)` for all `x, t ∈ ℝ`. -/
theorem waveModalSolution_pde (M : ℕ) (c : ℝ) (θ : EuclideanSpace ℝ (Fin M)) (x t : ℝ) :
    deriv (deriv (fun t' ↦ waveModalSolution M c θ x t')) t =
      c ^ 2 * deriv (deriv (fun x' ↦ waveModalSolution M c θ x' t)) x := by
  rw [deriv_deriv_waveModalSolution_time, deriv_deriv_waveModalSolution_space, Finset.mul_sum]
  exact Finset.sum_congr rfl (fun k _ ↦ by ring)

/-- Forward sensor-grid observation map `F(θ) = (u(sensors_1, T), ..., u(sensors_L, T)) ∈ ℝ^L`. -/
noncomputable def waveForwardModel (M L : ℕ) (c T : ℝ) (sensors : Fin L → ℝ)
    (θ : EuclideanSpace ℝ (Fin M)) : EuclideanSpace ℝ (Fin L) :=
  (WithLp.equiv 2 (Fin L → ℝ)).symm (fun l ↦ waveModalSolution M c θ (sensors l) T)

theorem waveForwardModel_def (M L : ℕ) (c T : ℝ) (sensors : Fin L → ℝ)
    (θ : EuclideanSpace ℝ (Fin M)) :
    waveForwardModel M L c T sensors θ =
      (WithLp.equiv 2 (Fin L → ℝ)).symm (fun l ↦ waveModalSolution M c θ (sensors l) T) := by rfl

@[simp, grind =]
theorem waveForwardModel_apply (M L : ℕ) (c T : ℝ) (sensors : Fin L → ℝ)
    (θ : EuclideanSpace ℝ (Fin M)) (l : Fin L) :
    (waveForwardModel M L c T sensors θ) l = waveModalSolution M c θ (sensors l) T := by rfl

theorem waveForwardModel_add (M L : ℕ) (c T : ℝ) (sensors : Fin L → ℝ)
    (θ₁ θ₂ : EuclideanSpace ℝ (Fin M)) :
    waveForwardModel M L c T sensors (θ₁ + θ₂) =
      waveForwardModel M L c T sensors θ₁ + waveForwardModel M L c T sensors θ₂ := by
  ext l; simp only [waveForwardModel_apply, PiLp.add_apply, waveModalSolution_def,
    ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl (fun k _ ↦ by ring)

theorem waveForwardModel_sub (M L : ℕ) (c T : ℝ) (sensors : Fin L → ℝ)
    (θ₁ θ₂ : EuclideanSpace ℝ (Fin M)) :
    waveForwardModel M L c T sensors (θ₁ - θ₂) =
      waveForwardModel M L c T sensors θ₁ - waveForwardModel M L c T sensors θ₂ := by
  ext l; simp only [waveForwardModel_apply, PiLp.sub_apply, waveModalSolution_def,
    ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl (fun k _ ↦ by ring)

theorem waveForwardModel_smul (M L : ℕ) (c T : ℝ) (sensors : Fin L → ℝ)
    (a : ℝ) (θ : EuclideanSpace ℝ (Fin M)) :
    waveForwardModel M L c T sensors (a • θ) = a • waveForwardModel M L c T sensors θ := by
  ext l; simp only [waveForwardModel_apply, PiLp.smul_apply, smul_eq_mul, waveModalSolution_def,
    Finset.mul_sum]; exact Finset.sum_congr rfl (fun k _ ↦ by ring)

private theorem abs_waveModalSolution_le (M : ℕ) (c : ℝ) (θ : EuclideanSpace ℝ (Fin M))
    (x t : ℝ) : |waveModalSolution M c θ x t| ≤ Real.sqrt (M : ℝ) * ‖θ‖ := by
  have hcs (u v : ℝ) : |Real.cos u| * |Real.sin v| ≤ 1 := by
    nlinarith [Real.abs_cos_le_one u, Real.abs_sin_le_one v,
      abs_nonneg (Real.cos u), abs_nonneg (Real.sin v)]
  have h_sum_abs : |waveModalSolution M c θ x t| ≤ ∑ k : Fin M, |θ k| := by
    rw [waveModalSolution_def]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun k _ ↦ ?_))
    rw [abs_mul, abs_mul, mul_assoc]
    exact (mul_le_mul_of_nonneg_left (hcs _ _) (abs_nonneg _)).trans_eq (mul_one _)
  have h_cs : (∑ k : Fin M, |θ k|) ^ 2 ≤ (M : ℝ) * ‖θ‖ ^ 2 := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin M))
      (fun _ ↦ (1 : ℝ)) (fun k ↦ |θ k|)
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one, sq_abs] at h
    rwa [show ‖θ‖ ^ 2 = ∑ k : Fin M, (θ k) ^ 2 by
      rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs, sq_abs]]
  have h_rhs_sq : (Real.sqrt (M : ℝ) * ‖θ‖) ^ 2 = (M : ℝ) * ‖θ‖ ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg M)]
  have h_nn : 0 ≤ Real.sqrt (M : ℝ) * ‖θ‖ := by positivity
  have h_sn : 0 ≤ ∑ k : Fin M, |θ k| := Finset.sum_nonneg (fun k _ ↦ abs_nonneg _)
  exact h_sum_abs.trans (by nlinarith)

/-- The 1D wave sensor-grid forward model is globally Lipschitz with constant `√L √M`. -/
theorem norm_waveForwardModel_sub_le (M L : ℕ) (c T : ℝ) (sensors : Fin L → ℝ)
    (θ₁ θ₂ : EuclideanSpace ℝ (Fin M)) :
    ‖waveForwardModel M L c T sensors θ₁ - waveForwardModel M L c T sensors θ₂‖ ≤
      Real.sqrt (L : ℝ) * Real.sqrt (M : ℝ) * ‖θ₁ - θ₂‖ := by
  rw [← waveForwardModel_sub]; set δ := θ₁ - θ₂
  have h_sq : ‖waveForwardModel M L c T sensors δ‖ ^ 2 ≤
      (Real.sqrt (L : ℝ) * Real.sqrt (M : ℝ) * ‖δ‖) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    calc ∑ l : Fin L, ‖(waveForwardModel M L c T sensors δ) l‖ ^ 2
        ≤ ∑ _l : Fin L, (Real.sqrt (M : ℝ) * ‖δ‖) ^ 2 := Finset.sum_le_sum (fun l _ ↦ by
          rw [Real.norm_eq_abs, waveForwardModel_apply]
          nlinarith [abs_waveModalSolution_le M c δ (sensors l) T,
            abs_nonneg (waveModalSolution M c δ (sensors l) T)])
      _ = (Real.sqrt (L : ℝ) * Real.sqrt (M : ℝ) * ‖δ‖) ^ 2 := by
          simp [mul_pow, Real.sq_sqrt (Nat.cast_nonneg L)]; ring
  have h_nn : 0 ≤ Real.sqrt (L : ℝ) * Real.sqrt (M : ℝ) * ‖δ‖ := by positivity
  nlinarith [norm_nonneg (waveForwardModel M L c T sensors δ)]

end Papers.arxiv_2507_00065
