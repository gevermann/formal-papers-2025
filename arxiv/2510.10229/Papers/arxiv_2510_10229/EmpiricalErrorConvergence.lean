module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nina M. Gottschling, David Iagaru, Jakob
   Gawlikowski, Ioannis Sgouralis, "Average Kernel Sizes -- Computable Sharp Accuracy Bounds for
   Inverse Problems", arXiv:2510.10229, https://arxiv.org/abs/2510.10229. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_10229.KernelConvergence
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-!
# Empirical Error Convergence and Finite-Sample Consistency

Formalization of Lemma `lem:avererrconv`, Corollary `thm:finitesampleconsistency`, and a joint
non-vacuity witness on `M₁ = [-1, 1]²`, `E = [-1, 1]` from Section 5 (`sec:additionalassconv`)
and Section 8.3 of Gottschling et al. (`arXiv:2510.10229`), proved under standard Lean axioms.
Union-bound double-limit consistency requires `N(K) / log K → ∞`, whereas block independence
yields the double limit for arbitrary `N(K) ≥ 2`.

1. Pointwise reconstruction error bound `maxReconErrPow` and integrability
   (`integrable_reconErrPow`).
2. Lemma `lem:avererrconv` (`empiricalError_pow_prob_le_guarded`,
   `empiricalError_pow_tendstoInMeasure`, `empiricalError_tendsto_zero`,
   `empiricalError_tendstoInMeasure`).
3. Corollary `thm:finitesampleconsistency` (`prob_empiricalError_lt_half_averageKernelSize_sub_le`,
   `tendsto_prob_empiricalError_lt_half_averageKernelSize_sub_blockIndep`,
   `tendsto_prob_empiricalError_lt_half_averageKernelSize_sub_unionBound`).
4. Joint non-vacuity witness (`convergence_setup_nonempty_witness`).
-/

public section

namespace Papers.arxiv_2510_10229

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal


section EmpiricalErrorConvergence

/-- Maximum pointwise $p$-th power reconstruction error
$u_{\max} := \sup_{(x, e) \in \mathcal{M}_1 \times \mathcal{E}}
d_{\mathcal{X}}(x, \phi(F(x, e)))^p$. -/
noncomputable def maxReconErrPow {X Z Y : Type*} [PseudoMetricSpace X]
    (F : X → Z → Y) (M₁ : Set X) (E : Set Z) (φ : Y → X) (p : ℝ) : ℝ :=
  sSup {r : ℝ | ∃ x ∈ M₁, ∃ e ∈ E, r = (dist x (φ (F x e))) ^ p}

theorem maxReconErrPow_def {X Z Y : Type*} [PseudoMetricSpace X]
    (F : X → Z → Y) (M₁ : Set X) (E : Set Z) (φ : Y → X) (p : ℝ) :
    maxReconErrPow F M₁ E φ p =
      sSup {r : ℝ | ∃ x ∈ M₁, ∃ e ∈ E, r = (dist x (φ (F x e))) ^ p} := by rfl

theorem maxReconErrPow_nonneg {X Z Y : Type*} [PseudoMetricSpace X]
    (F : X → Z → Y) (M₁ : Set X) (E : Set Z) (φ : Y → X) (p : ℝ) :
    0 ≤ maxReconErrPow F M₁ E φ p :=
  Real.sSup_nonneg fun _ ⟨_, _, _, _, hr⟩ ↦ hr ▸ Real.rpow_nonneg dist_nonneg p

theorem dist_rpow_le_maxReconErrPow {X Z Y : Type*} [PseudoMetricSpace X]
    {F : X → Z → Y} {M₁ : Set X} {E : Set Z} {φ : Y → X} {p : ℝ}
    (hbdd : BddAbove {r : ℝ | ∃ x ∈ M₁, ∃ e ∈ E, r = (dist x (φ (F x e))) ^ p})
    {x : X} (hx : x ∈ M₁) {e : Z} (he : e ∈ E) :
    (dist x (φ (F x e))) ^ p ≤ maxReconErrPow F M₁ E φ p :=
  le_csSup hbdd ⟨x, hx, e, he, rfl⟩

private noncomputable def truncReconErrPow {X Z Y : Type*} [PseudoMetricSpace X]
    (M₁ : Set X) (E : Set Z) (s' : X × Z → Y) (φ : Y → X) (p u_max : ℝ) (q : X × Z) : ℝ := by
  classical exact if q ∈ M₁ ×ˢ E then min ((dist q.1 (φ (s' q))) ^ p) u_max else 0

private lemma measurable_truncReconErrPow {X Z Y : Type*}
    [MetricSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    [MeasurableSpace Z] [MeasurableSpace Y] {M₁ : Set X} {E : Set Z} (hM₁ : MeasurableSet M₁)
    (hE : MeasurableSet E) {s' : X × Z → Y} (hs' : Measurable s') {φ : Y → X}
    (hφ : Measurable φ) (p u_max : ℝ) :
    Measurable (truncReconErrPow M₁ E s' φ p u_max) := by
  classical
  change Measurable (fun q ↦ if q ∈ M₁ ×ˢ E then min ((dist q.1 (φ (s' q))) ^ p) u_max else 0)
  exact Measurable.ite (hM₁.prod hE)
    ((((measurable_fst.dist (hφ.comp hs')).pow_const p)).min measurable_const) measurable_const

private lemma abs_rpow_sub_rpow_le {a b p : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hp : 1 ≤ p) :
    |a ^ (1 / p) - b ^ (1 / p)| ≤ |a - b| ^ (1 / p) := by
  have hp_pos : 0 < p := lt_of_lt_of_le zero_lt_one hp
  wlog hab : b ≤ a generalizing a b
  · rw [abs_sub_comm (a ^ (1 / p)), abs_sub_comm a b]; exact this hb ha (le_of_not_ge hab)
  rw [abs_of_nonneg (sub_nonneg.mpr (Real.rpow_le_rpow hb hab (one_div_pos.mpr hp_pos).le)),
    abs_of_nonneg (sub_nonneg.mpr hab)]
  have hle := Real.rpow_add_le_add_rpow hb (sub_nonneg.mpr hab) (one_div_pos.mpr hp_pos).le
    (div_le_one_of_le₀ hp hp_pos.le)
  rw [add_sub_cancel] at hle; linarith

private lemma singleRecon_abs_diff_le_pow {X Z Y : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] [MeasurableSpace Z] {M : ℕ} (D : Fin M → X × Y) (φ : Y → X)
    {μ : Measure (X × Z)} (F : X → Z → Y) {p : ℝ} (hp : 1 ≤ p) :
    |singleEmpiricalReconError D φ p - generalizationError F μ φ p| ≤
      |(singleEmpiricalReconError D φ p) ^ p - generalizationErrorPow F μ φ p| ^ (1 / p) := by
  have hp_pos : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have h1 := abs_rpow_sub_rpow_le (Real.rpow_nonneg (singleEmpiricalReconError_nonneg D φ p) p)
    (generalizationErrorPow_nonneg F μ φ p) hp
  have hlhs : ((singleEmpiricalReconError D φ p) ^ p) ^ (1 / p) =
      singleEmpiricalReconError D φ p := by
    rw [← Real.rpow_mul (singleEmpiricalReconError_nonneg D φ p), mul_one_div_cancel hp_pos.ne',
      Real.rpow_one]
  rwa [hlhs, ← generalizationError_def] at h1

section EmpiricalErrorTheorems
variable {X Z Y : Type*}
  [MetricSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [MeasurableSpace Z] [MeasurableSpace Y]
  {F : X → Z → Y} {M₁ : Set X} (hM₁ : IsCompact M₁) {E : Set Z} (hE : MeasurableSet E)
  (hF : Measurable ((M₁ ×ˢ E).domRestrict (Function.uncurry F)))
  (μ : Measure (X × Z)) [IsFiniteMeasure μ] (hsupp : μ (M₁ ×ˢ E)ᶜ = 0) (hpos : 0 < μ (M₁ ×ˢ E))
  (φ : Y → X) (hφ : Measurable φ)
include hM₁ hE hF hsupp hpos hφ

/-- Integrability of `q ↦ dist q.1 (φ (F q.1 q.2)) ^ p` under boundedness on `M₁ ×ˢ E`. -/
theorem integrable_reconErrPow {p : ℝ}
    (hbdd : BddAbove {r : ℝ | ∃ x ∈ M₁, ∃ e ∈ E, r = (dist x (φ (F x e))) ^ p}) :
    Integrable (fun q : X × Z ↦ (dist q.1 (φ (F q.1 q.2))) ^ p) μ := by
  obtain ⟨s', hs'_meas, hs'_mem⟩ :=
    exists_restrictedForward_of_pos hM₁.isClosed.measurableSet hE hF hpos
  let u_max := maxReconErrPow F M₁ E φ p
  let f_tr := truncReconErrPow M₁ E s' φ p u_max
  have hf_meas : Measurable f_tr :=
    measurable_truncReconErrPow hM₁.isClosed.measurableSet hE hs'_meas hφ p u_max
  have hf_int : Integrable f_tr μ := Integrable.of_bound hf_meas.aestronglyMeasurable u_max
    (ae_of_all _ fun q ↦ by
      classical dsimp only [f_tr, truncReconErrPow]; split_ifs
      · rw [Real.norm_of_nonneg (le_min (Real.rpow_nonneg dist_nonneg p)
          (maxReconErrPow_nonneg F M₁ E φ p))]; exact min_le_right _ _
      · rw [norm_zero]; exact maxReconErrPow_nonneg F M₁ E φ p)
  exact hf_int.congr (by
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp hsupp] with q hq
    have hqM := not_not.mp hq
    classical simp only [f_tr, truncReconErrPow, hqM, ↓reduceIte, hs'_mem q hqM]
    exact min_eq_left (dist_rpow_le_maxReconErrPow hbdd hqM.1 hqM.2))

/-- **Lemma `lem:avererrconv` (Guarded at `u_max = 0`)** (`arxivedited.tex:1634-1642, 1998-2014`).
-/
theorem empiricalError_pow_prob_le_guarded {p : ℝ} (hp : 0 < p)
    (hbdd : BddAbove {r : ℝ | ∃ x ∈ M₁, ∃ e ∈ E, r = (dist x (φ (F x e))) ^ p})
    {M : ℕ} (hM : 0 < M) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (S : Fin M → Ω → X × Z) (hS_meas : ∀ m, Measurable (S m))
    (hS_indep : iIndepFun S P) (hS_law : ∀ m, P.map (S m) = normSignalMeasure μ)
    {δ : ℝ} (hδ : 0 ≤ δ) :
    P.real {ω | δ ≤ |(singleEmpiricalReconError
        (fun m ↦ ((S m ω).1, F (S m ω).1 (S m ω).2)) φ p) ^ p -
        generalizationErrorPow F μ φ p|} ≤
      if maxReconErrPow F M₁ E φ p = 0 then (if δ = 0 then 1 else 0)
      else 2 * Real.exp (-2 * (M : ℝ) * δ ^ 2 / (maxReconErrPow F M₁ E φ p) ^ 2) := by
  have := isProbabilityMeasure_normSignalMeasure μ
    (lt_of_lt_of_le hpos (measure_mono (Set.subset_univ _)))
  obtain ⟨s', hs'_meas, hs'_mem⟩ :=
    exists_restrictedForward_of_pos hM₁.isClosed.measurableSet hE hF hpos
  let u_max := maxReconErrPow F M₁ E φ p
  let f_tr := truncReconErrPow M₁ E s' φ p u_max
  have hf_meas : Measurable f_tr :=
    measurable_truncReconErrPow hM₁.isClosed.measurableSet hE hs'_meas hφ p u_max
  have hf_bd : ∀ q, f_tr q ∈ Set.Icc 0 u_max := fun q ↦ by
    classical dsimp only [f_tr, truncReconErrPow]; split_ifs
    · exact ⟨le_min (Real.rpow_nonneg dist_nonneg p) (maxReconErrPow_nonneg F M₁ E φ p),
        min_le_right _ _⟩
    · exact ⟨le_rfl, maxReconErrPow_nonneg F M₁ E φ p⟩
  have hf_ae : f_tr =ᵐ[normSignalMeasure μ] fun q ↦ (dist q.1 (φ (F q.1 q.2))) ^ p := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp (normSignalMeasure_compl_null μ hsupp)]
      with q hq
    have hqM := not_not.mp hq
    classical simp only [f_tr, truncReconErrPow, hqM, ↓reduceIte, hs'_mem q hqM]
    exact min_eq_left (dist_rpow_le_maxReconErrPow hbdd hqM.1 hqM.2)
  let Z_rv : Fin M → Ω → ℝ := fun m ω ↦ f_tr (S m ω)
  have hZ_mean : ∀ m, P[Z_rv m] = generalizationErrorPow F μ φ p := fun m ↦ by
    rw [← integral_map (hS_meas m).aemeasurable hf_meas.aestronglyMeasurable, hS_law m,
      generalizationErrorPow_def]
    exact integral_congr_ae hf_ae
  have hae_avg : (fun ω ↦ (singleEmpiricalReconError
      (fun m ↦ ((S m ω).1, F (S m ω).1 (S m ω).2)) φ p) ^ p) =ᵐ[P]
      fun ω ↦ (M : ℝ)⁻¹ * ∑ m : Fin M, Z_rv m ω := by
    have hae_all : ∀ᵐ ω ∂P, ∀ m, f_tr (S m ω) =
        (dist (S m ω).1 (φ (F (S m ω).1 (S m ω).2))) ^ p :=
      ae_all_iff.mpr fun m ↦ ae_of_ae_map (hS_meas m).aemeasurable (by rw [hS_law m]; exact hf_ae)
    refine hae_all.mono fun ω hω ↦ ?_
    change (singleEmpiricalReconError (fun m ↦ ((S m ω).1, F (S m ω).1 (S m ω).2)) φ p) ^ p =
      (M : ℝ)⁻¹ * ∑ m : Fin M, f_tr (S m ω)
    rw [singleEmpiricalReconError_rpow_eq _ φ hp]
    congr 1; exact Finset.sum_congr rfl fun m _ ↦ (hω m).symm
  have hae_set :
      ({ω | δ ≤ |(singleEmpiricalReconError
          (fun m ↦ ((S m ω).1, F (S m ω).1 (S m ω).2)) φ p) ^ p -
          generalizationErrorPow F μ φ p|} : Set Ω) =ᵐ[P]
        {ω | δ ≤ |(M : ℝ)⁻¹ * ∑ m : Fin M, Z_rv m ω -
          generalizationErrorPow F μ φ p|} :=
    hae_avg.mono fun ω hω ↦ by
      dsimp only at hω
      simp only [Set.mem_ofPred_eq, hω]
  rw [measureReal_congr hae_set]
  refine (measureReal_abs_avg_sub_le_guarded_of_iIndepFun hM (fun m ↦ hf_meas.comp (hS_meas m))
    (hS_indep.comp (fun _ ↦ f_tr) fun _ ↦ hf_meas) (fun m ω ↦ hf_bd (S m ω)) hZ_mean hδ).trans_eq ?_
  by_cases hu : u_max = 0
  · simp [u_max, hu]
  · simp [u_max, hu, Ne.symm hu, sub_zero]

/-- Lemma `lem:avererrconv` when `0 < maxReconErrPow F M₁ E φ p`. -/
theorem empiricalError_pow_prob_le {p : ℝ} (hp : 0 < p)
    (hbdd : BddAbove {r : ℝ | ∃ x ∈ M₁, ∃ e ∈ E, r = (dist x (φ (F x e))) ^ p})
    (hu : 0 < maxReconErrPow F M₁ E φ p) {M : ℕ} (hM : 0 < M) {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (S : Fin M → Ω → X × Z)
    (hS_meas : ∀ m, Measurable (S m)) (hS_indep : iIndepFun S P)
    (hS_law : ∀ m, P.map (S m) = normSignalMeasure μ) {δ : ℝ} (hδ : 0 ≤ δ) :
    P.real {ω | δ ≤ |(singleEmpiricalReconError
        (fun m ↦ ((S m ω).1, F (S m ω).1 (S m ω).2)) φ p) ^ p -
        generalizationErrorPow F μ φ p|} ≤
      2 * Real.exp (-2 * (M : ℝ) * δ ^ 2 / (maxReconErrPow F M₁ E φ p) ^ 2) := by
  simpa [hu.ne'] using empiricalError_pow_prob_le_guarded hM₁ hE hF μ hsupp hpos φ hφ hp hbdd hM
    S hS_meas hS_indep hS_law hδ

/-- Lemma `lem:avererrconv` (`arxivedited.tex:1637-1640`) when
`0 < maxReconErrPow F M₁ E φ p`: lower bound on the probability that the empirical $p$-th power
reconstruction error lies within `δ` of the generalization error. -/
theorem empiricalError_pow_prob_ge {p : ℝ} (hp : 0 < p)
    (hbdd : BddAbove {r : ℝ | ∃ x ∈ M₁, ∃ e ∈ E, r = (dist x (φ (F x e))) ^ p})
    (hu : 0 < maxReconErrPow F M₁ E φ p) {M : ℕ} (hM : 0 < M) {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (S : Fin M → Ω → X × Z)
    (hS_meas : ∀ m, Measurable (S m)) (hS_indep : iIndepFun S P)
    (hS_law : ∀ m, P.map (S m) = normSignalMeasure μ) {δ : ℝ} (hδ : 0 ≤ δ) :
    1 - 2 * Real.exp (-2 * (M : ℝ) * δ ^ 2 / (maxReconErrPow F M₁ E φ p) ^ 2) ≤
      P.real {ω | |(singleEmpiricalReconError
          (fun m ↦ ((S m ω).1, F (S m ω).1 (S m ω).2)) φ p) ^ p -
          generalizationErrorPow F μ φ p| ≤ δ} := by
  have htail := empiricalError_pow_prob_le hM₁ hE hF μ hsupp hpos φ hφ hp hbdd hu hM
    S hS_meas hS_indep hS_law hδ
  have huniv : (Set.univ : Set Ω) ⊆
      {ω | |(singleEmpiricalReconError
          (fun m ↦ ((S m ω).1, F (S m ω).1 (S m ω).2)) φ p) ^ p -
          generalizationErrorPow F μ φ p| ≤ δ} ∪
        {ω | δ ≤ |(singleEmpiricalReconError
          (fun m ↦ ((S m ω).1, F (S m ω).1 (S m ω).2)) φ p) ^ p -
          generalizationErrorPow F μ φ p|} := fun ω _ ↦ by
    simp only [Set.mem_union, Set.mem_ofPred_eq]; exact le_total _ _
  have hprob : (1 : ℝ) ≤ P.real {ω | |(singleEmpiricalReconError
          (fun m ↦ ((S m ω).1, F (S m ω).1 (S m ω).2)) φ p) ^ p -
          generalizationErrorPow F μ φ p| ≤ δ} +
        P.real {ω | δ ≤ |(singleEmpiricalReconError
          (fun m ↦ ((S m ω).1, F (S m ω).1 (S m ω).2)) φ p) ^ p -
          generalizationErrorPow F μ φ p|} :=
    probReal_univ.symm.trans_le
      ((measureReal_mono huniv (measure_ne_top _ _)).trans (measureReal_union_le _ _))
  linarith

/-- Tail-probability convergence to `0` of `(singleEmpiricalReconError ...)^p` to
`generalizationErrorPow F μ φ p` over arbitrary varying probability spaces `Ω_M M`. -/
theorem empiricalError_pow_tendsto_zero {p : ℝ} (hp : 0 < p)
    (hbdd : BddAbove {r : ℝ | ∃ x ∈ M₁, ∃ e ∈ E, r = (dist x (φ (F x e))) ^ p})
    {Ω_M : ℕ → Type*} [∀ M, MeasurableSpace (Ω_M M)] {P : ∀ M, Measure (Ω_M M)}
    [∀ M, IsProbabilityMeasure (P M)] (S : ∀ M : ℕ, Fin M → Ω_M M → X × Z)
    (hS_meas : ∀ M m, Measurable (S M m)) (hS_indep : ∀ M, 0 < M → iIndepFun (S M) (P M))
    (hS_law : ∀ M, 0 < M → ∀ m, (P M).map (S M m) = normSignalMeasure μ) {δ : ℝ} (hδ : 0 < δ) :
    Filter.Tendsto (fun M ↦ (P M).real
        {ω | δ ≤ |(singleEmpiricalReconError
          (fun m ↦ ((S M m ω).1, F (S M m ω).1 (S M m ω).2)) φ p) ^ p -
          generalizationErrorPow F μ φ p|}) Filter.atTop (nhds 0) := by
  set u_max := maxReconErrPow F M₁ E φ p
  have hM_ge : ∀ᶠ M : ℕ in Filter.atTop, 1 ≤ M := Filter.eventually_ge_atTop 1
  by_cases hu : u_max = 0
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [hM_ge] with M hM
    symm; refine le_antisymm ?_ measureReal_nonneg
    simpa [u_max, hu, hδ.ne'] using empiricalError_pow_prob_le_guarded hM₁ hE hF μ hsupp hpos φ
      hφ hp hbdd hM (S M) (hS_meas M) (hS_indep M hM) (hS_law M hM) hδ.le
  · have hu_pos : 0 < u_max := lt_of_le_of_ne (maxReconErrPow_nonneg F M₁ E φ p) (Ne.symm hu)
    let c := 2 * δ ^ 2 / u_max ^ 2
    have hexp : Filter.Tendsto (fun M : ℕ ↦ 2 * Real.exp (-2 * (M : ℝ) * δ ^ 2 / u_max ^ 2))
        Filter.atTop (nhds 0) :=
      (tendsto_two_mul_exp_neg_const_mul (by positivity : 0 < c)).congr fun _ ↦ by
        congr 2; simp only [c]; ring
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hexp
      (Filter.Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
    filter_upwards [hM_ge] with M hM
    exact empiricalError_pow_prob_le hM₁ hE hF μ hsupp hpos φ hφ hp hbdd hu_pos hM
      (S M) (hS_meas M) (hS_indep M hM) (hS_law M hM) hδ.le

/-- Convergence in probability (`TendstoInMeasure`) of `(singleEmpiricalReconError ...)^p` to
`generalizationErrorPow F μ φ p`. -/
theorem empiricalError_pow_tendstoInMeasure {p : ℝ} (hp : 0 < p)
    (hbdd : BddAbove {r : ℝ | ∃ x ∈ M₁, ∃ e ∈ E, r = (dist x (φ (F x e))) ^ p})
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (S : ∀ M : ℕ, Fin M → Ω → X × Z) (hS_meas : ∀ M m, Measurable (S M m))
    (hS_indep : ∀ M, 0 < M → iIndepFun (S M) P)
    (hS_law : ∀ M, 0 < M → ∀ m, P.map (S M m) = normSignalMeasure μ) :
    TendstoInMeasure P (fun M ω ↦ (singleEmpiricalReconError
        (fun m ↦ ((S M m ω).1, F (S M m ω).1 (S M m ω).2)) φ p) ^ p)
      Filter.atTop (fun _ ↦ generalizationErrorPow F μ φ p) := by
  rw [tendstoInMeasure_iff_measureReal_dist]; intro δ hδ; simp only [Real.dist_eq]
  exact empiricalError_pow_tendsto_zero hM₁ hE hF μ hsupp hpos φ hφ hp hbdd S hS_meas
    hS_indep hS_law hδ

/-- Tail-probability convergence to `0` of `singleEmpiricalReconError` to
`generalizationError F μ φ p` for `1 ≤ p`. -/
theorem empiricalError_tendsto_zero {p : ℝ} (hp : 1 ≤ p)
    (hbdd : BddAbove {r : ℝ | ∃ x ∈ M₁, ∃ e ∈ E, r = (dist x (φ (F x e))) ^ p})
    {Ω_M : ℕ → Type*} [∀ M, MeasurableSpace (Ω_M M)] {P : ∀ M, Measure (Ω_M M)}
    [∀ M, IsProbabilityMeasure (P M)] (S : ∀ M : ℕ, Fin M → Ω_M M → X × Z)
    (hS_meas : ∀ M m, Measurable (S M m)) (hS_indep : ∀ M, 0 < M → iIndepFun (S M) (P M))
    (hS_law : ∀ M, 0 < M → ∀ m, (P M).map (S M m) = normSignalMeasure μ) {ε : ℝ} (hε : 0 < ε) :
    Filter.Tendsto (fun M ↦ (P M).real
        {ω | ε ≤ |singleEmpiricalReconError
          (fun m ↦ ((S M m ω).1, F (S M m ω).1 (S M m ω).2)) φ p -
          generalizationError F μ φ p|}) Filter.atTop (nhds 0) := by
  have hp_pos : 0 < p := lt_of_lt_of_le zero_lt_one hp
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (empiricalError_pow_tendsto_zero hM₁ hE hF μ hsupp hpos φ hφ hp_pos hbdd S hS_meas hS_indep
      hS_law (by positivity : 0 < ε ^ p))
    (Filter.Eventually.of_forall fun _ ↦ measureReal_nonneg)
    (Filter.Eventually.of_forall fun M ↦ ?_)
  refine measureReal_mono (fun ω hω ↦ ?_) (measure_ne_top _ _)
  simp only [Set.mem_ofPred_eq] at hω ⊢
  let D_ω : Fin M → X × Y := fun m ↦ ((S M m ω).1, F (S M m ω).1 (S M m ω).2)
  calc ε ^ p
      ≤ (|(singleEmpiricalReconError D_ω φ p) ^ p -
          generalizationErrorPow F μ φ p| ^ (1 / p)) ^ p :=
        Real.rpow_le_rpow hε.le (hω.trans (singleRecon_abs_diff_le_pow D_ω φ F hp)) hp_pos.le
    _ = |(singleEmpiricalReconError D_ω φ p) ^ p - generalizationErrorPow F μ φ p| := by
        rw [← Real.rpow_mul (abs_nonneg _), one_div_mul_cancel hp_pos.ne', Real.rpow_one]

/-- Convergence in probability (`TendstoInMeasure`) of `singleEmpiricalReconError` to
`generalizationError F μ φ p` for `1 ≤ p`. -/
theorem empiricalError_tendstoInMeasure {p : ℝ} (hp : 1 ≤ p)
    (hbdd : BddAbove {r : ℝ | ∃ x ∈ M₁, ∃ e ∈ E, r = (dist x (φ (F x e))) ^ p})
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (S : ∀ M : ℕ, Fin M → Ω → X × Z) (hS_meas : ∀ M m, Measurable (S M m))
    (hS_indep : ∀ M, 0 < M → iIndepFun (S M) P)
    (hS_law : ∀ M, 0 < M → ∀ m, P.map (S M m) = normSignalMeasure μ) :
    TendstoInMeasure P (fun M ω ↦ singleEmpiricalReconError
        (fun m ↦ ((S M m ω).1, F (S M m ω).1 (S M m ω).2)) φ p)
      Filter.atTop (fun _ ↦ generalizationError F μ φ p) := by
  rw [tendstoInMeasure_iff_measureReal_dist]; intro ε hε; simp only [Real.dist_eq]
  exact empiricalError_tendsto_zero hM₁ hE hF μ hsupp hpos φ hφ hp hbdd S hS_meas
    hS_indep hS_law hε

private lemma empiricalError_prod_tendsto_zero {p : ℝ} (hp : 1 ≤ p)
    (hbdd : BddAbove {r : ℝ | ∃ x ∈ M₁, ∃ e ∈ E, r = (dist x (φ (F x e))) ^ p})
    {Ω : ℕ → ℕ → Type*} [∀ M K, MeasurableSpace (Ω M K)] {P : ∀ M K, Measure (Ω M K)}
    [∀ M K, IsProbabilityMeasure (P M K)] (M_len : ℕ → ℕ)
    (hM_tend : Filter.Tendsto M_len Filter.atTop Filter.atTop)
    (S : ∀ M K, Fin (M_len M) → Ω M K → X × Z)
    (hS_meas : ∀ M K m, Measurable (S M K m))
    (hS_indep : ∀ M K, 0 < M_len M → iIndepFun (S M K) (P M K))
    (hS_law : ∀ M K, 0 < M_len M → ∀ m, (P M K).map (S M K m) = normSignalMeasure μ)
    {η : ℝ} (hη : 0 < η) :
    Filter.Tendsto (fun p' : ℕ × ℕ ↦ (P p'.1 p'.2).real
        {ω | η < |singleEmpiricalReconError
          (fun m ↦ ((S p'.1 p'.2 m ω).1, F (S p'.1 p'.2 m ω).1 (S p'.1 p'.2 m ω).2)) φ p -
          generalizationError F μ φ p|}) (Filter.atTop ×ˢ Filter.atTop) (nhds 0) := by
  have hp_pos : 0 < p := lt_of_lt_of_le zero_lt_one hp
  let δ := η ^ p
  have hδ_pos : 0 < δ := by positivity
  set u_max := maxReconErrPow F M₁ E φ p
  let b : ℕ → ℝ := fun M ↦ if u_max = 0 then 0
    else 2 * Real.exp (-2 * (M : ℝ) * δ ^ 2 / u_max ^ 2)
  have hb : Filter.Tendsto b Filter.atTop (nhds 0) := by
    by_cases hu : u_max = 0
    · simp only [b, hu, ↓reduceIte]; exact tendsto_const_nhds
    · have hu_pos : 0 < u_max := lt_of_le_of_ne (maxReconErrPow_nonneg F M₁ E φ p) (Ne.symm hu)
      let c := 2 * δ ^ 2 / u_max ^ 2
      refine (tendsto_two_mul_exp_neg_const_mul (by positivity : 0 < c)).congr fun M ↦ ?_
      simp only [b, hu, ↓reduceIte]; congr 2; simp only [c]; ring
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    ((hb.comp hM_tend).comp Filter.tendsto_fst)
    (Filter.Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
  filter_upwards [Filter.tendsto_fst.eventually (hM_tend.eventually_ge_atTop 1)] with p' hpM
  have hsub : {ω | η < |singleEmpiricalReconError
      (fun m ↦ ((S p'.1 p'.2 m ω).1, F (S p'.1 p'.2 m ω).1 (S p'.1 p'.2 m ω).2)) φ p -
      generalizationError F μ φ p|} ⊆
      {ω | δ ≤ |(singleEmpiricalReconError
        (fun m ↦ ((S p'.1 p'.2 m ω).1, F (S p'.1 p'.2 m ω).1 (S p'.1 p'.2 m ω).2)) φ p) ^ p -
        generalizationErrorPow F μ φ p|} := fun ω hω ↦ by
    simp only [Set.mem_ofPred_eq] at hω ⊢
    let D_ω : Fin (M_len p'.1) → X × Y :=
      fun m ↦ ((S p'.1 p'.2 m ω).1, F (S p'.1 p'.2 m ω).1 (S p'.1 p'.2 m ω).2)
    calc δ = η ^ p := rfl
      _ ≤ (|(singleEmpiricalReconError D_ω φ p) ^ p -
            generalizationErrorPow F μ φ p| ^ (1 / p)) ^ p :=
          Real.rpow_le_rpow hη.le (hω.le.trans (singleRecon_abs_diff_le_pow D_ω φ F hp)) hp_pos.le
      _ = |(singleEmpiricalReconError D_ω φ p) ^ p - generalizationErrorPow F μ φ p| := by
          rw [← Real.rpow_mul (abs_nonneg _), one_div_mul_cancel hp_pos.ne', Real.rpow_one]
  have hprob := empiricalError_pow_prob_le_guarded hM₁ hE hF μ hsupp hpos φ hφ hp_pos hbdd hpM
    (S p'.1 p'.2) (hS_meas p'.1 p'.2) (hS_indep p'.1 p'.2 hpM) (hS_law p'.1 p'.2 hpM) hδ_pos.le
  simp only [hδ_pos.ne', ↓reduceIte] at hprob
  exact (measureReal_mono hsub (measure_ne_top _ _)).trans hprob

end EmpiricalErrorTheorems

end EmpiricalErrorConvergence

/-! ### 5. Asymptotically Necessary Condition (`thm:finitesampleconsistency`) -/

section FiniteSampleConsistency

/-- Structural finite-sample bound for **Corollary `thm:finitesampleconsistency`**
(`arxivedited.tex:280-282, 1694-1707, 2016-2068`). -/
theorem prob_empiricalError_lt_half_averageKernelSize_sub_le {X Z Y : Type*}
    [MetricSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace Z] [SecondCountableTopology Z] [MeasurableSpace Z] [BorelSpace Z]
    [MeasurableSpace Y] {F : X → Z → Y} {M₁ : Set X} (hM₁ : IsCompact M₁) {E : Set Z}
    (hE : MeasurableSet E) (μ : Measure (X × Z)) [IsFiniteMeasure μ] (hsupp : μ (M₁ ×ˢ E)ᶜ = 0)
    (hpos : 0 < μ (M₁ ×ˢ E)) {N : Set Y} {κ : Kernel Y (X × Z)}
    (hdis : IsFiberwiseDisintegration (Function.uncurry F) μ N κ) (φ : Y → X) {p : ℝ} (hp : 1 ≤ p)
    (hg_int : Integrable (fun q : X × Z ↦ (dist q.1 (φ (F q.1 q.2))) ^ p) μ)
    {K N₀ M : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (D : Ω → Fin M → X × Y) (A : Ω → FeasibleAllocation F M₁ E K (fun _ ↦ N₀))
    {ε δ' : ℝ} (hδ' : 0 < δ') :
    P.real {ω | singleEmpiricalReconError (D ω) φ p <
        (1 / 2 : ℝ) * averageKernelSize (A ω) p - ε} ≤
      P.real {ω | ε - δ' < |singleEmpiricalReconError (D ω) φ p -
          generalizationError F μ φ p|} +
        P.real {ω | (2 * δ') ^ p ≤ |(averageKernelSize (A ω) p) ^ p -
          normAsymptoticAverageKernelSizePow F μ κ p|} := by
  have hp_pos : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have hΓ := half_asymptoticAverageKernelSize_le_generalizationError hM₁ hE μ hsupp hpos hdis φ
    hp hg_int
  let E_err := {ω | ε - δ' < |singleEmpiricalReconError (D ω) φ p - generalizationError F μ φ p|}
  let C_bad := {ω | (2 * δ') ^ p ≤ |(averageKernelSize (A ω) p) ^ p -
    normAsymptoticAverageKernelSizePow F μ κ p|}
  have hsub : {ω | singleEmpiricalReconError (D ω) φ p <
      (1 / 2 : ℝ) * averageKernelSize (A ω) p - ε} ⊆ E_err ∪ C_bad := by
    intro ω hω; by_cases hbad : ω ∈ C_bad
    · exact Or.inr hbad
    · left; simp only [C_bad, Set.mem_ofPred_eq, not_le] at hbad
      have h1 : ((averageKernelSize (A ω) p) ^ p) ^ (1 / p) ≤
          (normAsymptoticAverageKernelSizePow F μ κ p + (2 * δ') ^ p) ^ (1 / p) :=
        Real.rpow_le_rpow (Real.rpow_nonneg (averageKernelSize_nonneg (A ω) p) p)
          (by linarith [(abs_lt.mp hbad).2]) (one_div_pos.mpr hp_pos).le
      have h2 := Real.rpow_add_le_add_rpow (normAsymptoticAverageKernelSizePow_nonneg F μ κ p)
        (Real.rpow_nonneg (by positivity : 0 ≤ 2 * δ') p) (one_div_pos.mpr hp_pos).le
        (div_le_one_of_le₀ hp hp_pos.le)
      rw [← Real.rpow_mul (averageKernelSize_nonneg (A ω) p), mul_one_div_cancel hp_pos.ne',
        Real.rpow_one] at h1
      rw [← normAsymptoticAverageKernelSize_def, ← Real.rpow_mul (by positivity),
        mul_one_div_cancel hp_pos.ne', Real.rpow_one] at h2
      have hroot := h1.trans h2
      simp only [Set.mem_ofPred_eq] at hω; simp only [E_err, Set.mem_ofPred_eq]
      exact lt_of_lt_of_le (by linarith) (neg_le_abs _)
  exact (measureReal_mono hsub (measure_ne_top _ _)).trans (measureReal_union_le _ _)

private lemma sampleAverageKernelSizePow_congr_fst {X Z Y Ω : Type*} [PseudoMetricSpace X]
    {F : X → Z → Y} {M₁ : Set X} {E : Set Z} {K N₀ : ℕ} [MeasurableSpace Ω] {P : Measure Ω}
    (A : Ω → FeasibleAllocation F M₁ E K (fun _ ↦ N₀))
    (X_samp : Fin K → Ω → Fin N₀ → X × Z)
    (hA_x : ∀ᵐ ω ∂P, ∀ k n, (A ω).x k n = (X_samp k ω n).1) {p : ℝ} (hp : 0 < p) :
    (fun ω ↦ (averageKernelSize (A ω) p) ^ p) =ᵐ[P]
      fun ω ↦ sampleAverageKernelSizePow (fun k ↦ X_samp k ω) p := by
  filter_upwards [hA_x] with ω hω
  rw [averageKernelSize_pow_eq_sampleAverageKernelSizePow (A ω) hp,
    sampleAverageKernelSizePow_def, sampleAverageKernelSizePow_def]
  congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [orderedUStatistic_def, pairDistPowKernel_apply]; congr 1
  exact Finset.sum_congr rfl fun e _ ↦ by simp [hω k (e 0), hω k (e 1)]

section ConsistencyCorollaries
variable {X Z Y : Type*}
  [MetricSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [TopologicalSpace Z] [SecondCountableTopology Z] [MeasurableSpace Z] [BorelSpace Z]
  [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y]
  {F : X → Z → Y} {M₁ : Set X} (hM₁ : IsCompact M₁) {E : Set Z} (hE : MeasurableSet E)
  (hF : Measurable ((M₁ ×ˢ E).domRestrict (Function.uncurry F)))
  (μ : Measure (X × Z)) [IsFiniteMeasure μ] (hsupp : μ (M₁ ×ˢ E)ᶜ = 0) (hpos : 0 < μ (M₁ ×ˢ E))
  {N : Set Y} {κ : Kernel Y (X × Z)} (hdis : IsFiberwiseDisintegration (Function.uncurry F) μ N κ)
  (κ' : Kernel Y (X × Z)) [IsMarkovKernel κ'] (hκ' : ∀ᵐ y ∂(normMeasMeasure F μ), κ' y = κ y)
  (φ : Y → X) {p : ℝ} (hp : 1 ≤ p)
  (hg_int : Integrable (fun q : X × Z ↦ (dist q.1 (φ (F q.1 q.2))) ^ p) μ)
include hM₁ hE hF hsupp hpos hdis hκ' hp hg_int

/-- Explicit finite-sample bound for **Corollary `thm:finitesampleconsistency`** using the
unconditional block-independent form of `thm:convavgalgnon`. -/
theorem prob_empiricalError_lt_half_averageKernelSize_sub_le_blockIndep
    {K N₀ M : ℕ} (hK : 0 < K) (hN₀ : 2 ≤ N₀) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (D : Ω → Fin M → X × Y)
    (A : Ω → FeasibleAllocation F M₁ E K (fun _ ↦ N₀)) (Y_samp : Fin K → Ω → Y)
    (X_samp : Fin K → Ω → Fin N₀ → X × Z) (hY_meas : ∀ k, Measurable (Y_samp k))
    (hX_meas : ∀ k, Measurable (X_samp k))
    (h_block_indep : iIndepFun (fun k ω ↦ (Y_samp k ω, X_samp k ω)) P)
    (h_block_law : ∀ k, P.map (fun ω ↦ (Y_samp k ω, X_samp k ω)) =
      normMeasMeasure F μ ⊗ₘ piMarkovKernel κ' N₀)
    (hA_x : ∀ᵐ ω ∂P, ∀ k n, (A ω).x k n = (X_samp k ω n).1) {ε δ' : ℝ} (hδ' : 0 < δ') :
    P.real {ω | singleEmpiricalReconError (D ω) φ p <
        (1 / 2 : ℝ) * averageKernelSize (A ω) p - ε} ≤
      P.real {ω | ε - δ' < |singleEmpiricalReconError (D ω) φ p -
          generalizationError F μ φ p|} +
        if maxFiberPairDistPow F M₁ E p = 0 then 0
        else 2 * Real.exp (-2 * (K : ℝ) * ((2 * δ') ^ p) ^ 2 /
          (maxFiberPairDistPow F M₁ E p) ^ 2) := by
  have hp_pos : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have hbase := prob_empiricalError_lt_half_averageKernelSize_sub_le (P := P) hM₁ hE μ hsupp
    hpos hdis φ hp hg_int D A (ε := ε) hδ'
  have hae_C :
      ({ω | (2 * δ') ^ p ≤ |(averageKernelSize (A ω) p) ^ p -
          normAsymptoticAverageKernelSizePow F μ κ p|} : Set Ω) =ᵐ[P]
        {ω | (2 * δ') ^ p ≤ |sampleAverageKernelSizePow (fun k ↦ X_samp k ω) p -
          normAsymptoticAverageKernelSizePow F μ κ p|} :=
    (sampleAverageKernelSizePow_congr_fst A X_samp hA_x hp_pos).mono fun ω hω ↦ by
      dsimp only at hω; simp [hω]
  rw [measureReal_congr hae_C] at hbase
  have hδp : 0 < (2 * δ') ^ p := by positivity
  have htail := convAvgAlg_blockIndep_prob_le_guarded hM₁ hE hF μ hsupp hpos hdis κ' hκ' hp_pos
    hK hN₀ Y_samp X_samp hY_meas hX_meas h_block_indep h_block_law hδp.le
  simp only [hδp.ne', ↓reduceIte] at htail; linarith

/-- Explicit finite-sample bound for **Corollary `thm:finitesampleconsistency`** using the
union-bound form of `thm:convavgalgnon`. -/
theorem prob_empiricalError_lt_half_averageKernelSize_sub_le_unionBound
    {K N₀ M : ℕ} (hK : 0 < K) (hN₀ : 2 ≤ N₀) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (D : Ω → Fin M → X × Y)
    (A : Ω → FeasibleAllocation F M₁ E K (fun _ ↦ N₀)) (Y_samp : Fin K → Ω → Y)
    (X_samp : Fin K → Ω → Fin N₀ → X × Z) (hY_meas : ∀ k, Measurable (Y_samp k))
    (hY_indep : iIndepFun Y_samp P) (hX_meas : ∀ k, Measurable (X_samp k))
    (h_block_law : ∀ k, P.map (fun ω ↦ (Y_samp k ω, X_samp k ω)) =
      normMeasMeasure F μ ⊗ₘ piMarkovKernel κ' N₀)
    (hA_x : ∀ᵐ ω ∂P, ∀ k n, (A ω).x k n = (X_samp k ω n).1) {ε δ' : ℝ} (hδ' : 0 < δ') :
    P.real {ω | singleEmpiricalReconError (D ω) φ p <
        (1 / 2 : ℝ) * averageKernelSize (A ω) p - ε} ≤
      P.real {ω | ε - δ' < |singleEmpiricalReconError (D ω) φ p -
          generalizationError F μ φ p|} +
        if maxFiberPairDistPow F M₁ E p = 0 then 0
        else 2 * (K : ℝ) * Real.exp (-((N₀ / 2 : ℕ) : ℝ) * ((2 * δ') ^ p) ^ 2 /
            (2 * (maxFiberPairDistPow F M₁ E p) ^ 2)) +
          2 * Real.exp (-(K : ℝ) * ((2 * δ') ^ p) ^ 2 /
            (2 * (maxFiberPairDistPow F M₁ E p) ^ 2)) := by
  have hp_pos : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have hbase := prob_empiricalError_lt_half_averageKernelSize_sub_le (P := P) hM₁ hE μ hsupp
    hpos hdis φ hp hg_int D A (ε := ε) hδ'
  have hae_C :
      ({ω | (2 * δ') ^ p ≤ |(averageKernelSize (A ω) p) ^ p -
          normAsymptoticAverageKernelSizePow F μ κ p|} : Set Ω) =ᵐ[P]
        {ω | (2 * δ') ^ p ≤ |sampleAverageKernelSizePow (fun k ↦ X_samp k ω) p -
          normAsymptoticAverageKernelSizePow F μ κ p|} :=
    (sampleAverageKernelSizePow_congr_fst A X_samp hA_x hp_pos).mono fun ω hω ↦ by
      dsimp only at hω; simp [hω]
  rw [measureReal_congr hae_C] at hbase
  have hδp : 0 < (2 * δ') ^ p := by positivity
  have htail := convAvgAlg_union_bound_prob_le_guarded hM₁ hE hF μ hsupp hpos hdis κ' hκ' hp_pos
    hK hN₀ Y_samp X_samp hY_meas hY_indep hX_meas h_block_law hδp.le
  simp only [hδp.ne', ↓reduceIte] at htail; linarith

/-- **Corollary `thm:finitesampleconsistency` (Block-independent double limit along
`atTop ×ˢ atTop`)**: if `|L(D_{M,K}, φ, p) - E(φ)| → 0` in probability, then
`P(L(D_{M,K}, φ, p) < (1/2) Kersize(A_{M,K}, p)_K - ε) → 0` along `atTop ×ˢ atTop`. -/
theorem tendsto_prob_empiricalError_lt_half_averageKernelSize_sub_blockIndep
    {Ω : ℕ → ℕ → Type*} [∀ M K, MeasurableSpace (Ω M K)] {P : ∀ M K, Measure (Ω M K)}
    [∀ M K, IsProbabilityMeasure (P M K)] (M_len N_samp : ℕ → ℕ)
    (D : ∀ M K, Ω M K → Fin (M_len M) → X × Y)
    (A : ∀ M K, Ω M K → FeasibleAllocation F M₁ E K (fun _ ↦ N_samp K))
    (Y_samp : ∀ M K, Fin K → Ω M K → Y) (X_samp : ∀ M K, Fin K → Ω M K → Fin (N_samp K) → X × Z)
    (hN_ge : ∀ᶠ K in Filter.atTop, 2 ≤ N_samp K) (hY_meas : ∀ M K k, Measurable (Y_samp M K k))
    (hX_meas : ∀ M K k, Measurable (X_samp M K k))
    (h_block_indep : ∀ M K, 0 < K → 2 ≤ N_samp K →
      iIndepFun (fun k ω ↦ (Y_samp M K k ω, X_samp M K k ω)) (P M K))
    (h_block_law : ∀ M K, 0 < K → 2 ≤ N_samp K → ∀ k,
      (P M K).map (fun ω ↦ (Y_samp M K k ω, X_samp M K k ω)) =
        normMeasMeasure F μ ⊗ₘ piMarkovKernel κ' (N_samp K))
    (hA_x : ∀ M K, 0 < K → 2 ≤ N_samp K →
      ∀ᵐ ω ∂(P M K), ∀ k n, (A M K ω).x k n = (X_samp M K k ω n).1)
    (hD_tendsto : ∀ η : ℝ, 0 < η → Filter.Tendsto (fun p' : ℕ × ℕ ↦ (P p'.1 p'.2).real
        {ω | η < |singleEmpiricalReconError (D p'.1 p'.2 ω) φ p -
          generalizationError F μ φ p|}) (Filter.atTop ×ˢ Filter.atTop) (nhds 0))
    {ε : ℝ} (hε : 0 < ε) :
    Filter.Tendsto (fun p' : ℕ × ℕ ↦ (P p'.1 p'.2).real
        {ω | singleEmpiricalReconError (D p'.1 p'.2 ω) φ p <
          (1 / 2 : ℝ) * averageKernelSize (A p'.1 p'.2 ω) p - ε})
      (Filter.atTop ×ˢ Filter.atTop) (nhds 0) := by
  let δ' := ε / 2; have hδ' : 0 < δ' := by positivity
  set v_max := maxFiberPairDistPow F M₁ E p
  let cK : ℕ → ℝ := fun K ↦ if v_max = 0 then 0
    else 2 * Real.exp (-2 * (K : ℝ) * ((2 * δ') ^ p) ^ 2 / v_max ^ 2)
  have hcK : Filter.Tendsto cK Filter.atTop (nhds 0) := by
    by_cases hv : v_max = 0
    · simp only [cK, hv, ↓reduceIte]; exact tendsto_const_nhds
    · have hv_pos : 0 < v_max := lt_of_le_of_ne (maxFiberPairDistPow_nonneg F M₁ E p) (Ne.symm hv)
      let c := 2 * ((2 * δ') ^ p) ^ 2 / v_max ^ 2
      refine (tendsto_two_mul_exp_neg_const_mul (by positivity : 0 < c)).congr fun K ↦ ?_
      simp only [cK, hv, ↓reduceIte]; congr 2; simp only [c]; ring
  have hsum : Filter.Tendsto (fun p' : ℕ × ℕ ↦ (P p'.1 p'.2).real
        {ω | ε - δ' < |singleEmpiricalReconError (D p'.1 p'.2 ω) φ p -
          generalizationError F μ φ p|} + cK p'.2)
      (Filter.atTop ×ˢ Filter.atTop) (nhds 0) := by
    simpa using (hD_tendsto (ε - δ') (by dsimp [δ']; linarith)).add (hcK.comp Filter.tendsto_snd)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
    (Filter.Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
  filter_upwards [Filter.tendsto_snd.eventually ((Filter.eventually_ge_atTop 1).and hN_ge)]
    with p' ⟨hpK, hpN⟩
  exact prob_empiricalError_lt_half_averageKernelSize_sub_le_blockIndep hM₁ hE hF μ hsupp hpos
    hdis κ' hκ' φ hp hg_int hpK hpN (D p'.1 p'.2) (A p'.1 p'.2) (Y_samp p'.1 p'.2)
    (X_samp p'.1 p'.2) (hY_meas p'.1 p'.2) (hX_meas p'.1 p'.2) (h_block_indep p'.1 p'.2 hpK hpN)
    (h_block_law p'.1 p'.2 hpK hpN) (hA_x p'.1 p'.2 hpK hpN) hδ'

/-- **Corollary `thm:finitesampleconsistency` (Union-bound double limit along `atTop ×ˢ atTop`)**
under `N_samp K / log K → ∞`. -/
theorem tendsto_prob_empiricalError_lt_half_averageKernelSize_sub_unionBound
    {Ω : ℕ → ℕ → Type*} [∀ M K, MeasurableSpace (Ω M K)] {P : ∀ M K, Measure (Ω M K)}
    [∀ M K, IsProbabilityMeasure (P M K)] (M_len N_samp : ℕ → ℕ)
    (D : ∀ M K, Ω M K → Fin (M_len M) → X × Y)
    (A : ∀ M K, Ω M K → FeasibleAllocation F M₁ E K (fun _ ↦ N_samp K))
    (Y_samp : ∀ M K, Fin K → Ω M K → Y) (X_samp : ∀ M K, Fin K → Ω M K → Fin (N_samp K) → X × Z)
    (hN_log : Filter.Tendsto (fun K : ℕ ↦ (N_samp K : ℝ) / Real.log K) Filter.atTop Filter.atTop)
    (hY_meas : ∀ M K k, Measurable (Y_samp M K k))
    (hY_indep : ∀ M K, 0 < K → 2 ≤ N_samp K → iIndepFun (Y_samp M K) (P M K))
    (hX_meas : ∀ M K k, Measurable (X_samp M K k))
    (h_block_law : ∀ M K, 0 < K → 2 ≤ N_samp K → ∀ k,
      (P M K).map (fun ω ↦ (Y_samp M K k ω, X_samp M K k ω)) =
        normMeasMeasure F μ ⊗ₘ piMarkovKernel κ' (N_samp K))
    (hA_x : ∀ M K, 0 < K → 2 ≤ N_samp K →
      ∀ᵐ ω ∂(P M K), ∀ k n, (A M K ω).x k n = (X_samp M K k ω n).1)
    (hD_tendsto : ∀ η : ℝ, 0 < η → Filter.Tendsto (fun p' : ℕ × ℕ ↦ (P p'.1 p'.2).real
        {ω | η < |singleEmpiricalReconError (D p'.1 p'.2 ω) φ p -
          generalizationError F μ φ p|}) (Filter.atTop ×ˢ Filter.atTop) (nhds 0))
    {ε : ℝ} (hε : 0 < ε) :
    Filter.Tendsto (fun p' : ℕ × ℕ ↦ (P p'.1 p'.2).real
        {ω | singleEmpiricalReconError (D p'.1 p'.2 ω) φ p <
          (1 / 2 : ℝ) * averageKernelSize (A p'.1 p'.2 ω) p - ε})
      (Filter.atTop ×ˢ Filter.atTop) (nhds 0) := by
  let δ' := ε / 2; have hδ' : 0 < δ' := by positivity
  have hN_ge := eventually_two_le_of_div_log_tendsto hN_log
  set v_max := maxFiberPairDistPow F M₁ E p
  let cK : ℕ → ℝ := fun K ↦ if v_max = 0 then 0
    else 2 * (K : ℝ) * Real.exp
        (-((N_samp K / 2 : ℕ) : ℝ) * ((2 * δ') ^ p) ^ 2 / (2 * v_max ^ 2)) +
      2 * Real.exp (-(K : ℝ) * ((2 * δ') ^ p) ^ 2 / (2 * v_max ^ 2))
  have hcK : Filter.Tendsto cK Filter.atTop (nhds 0) := by
    by_cases hv : v_max = 0
    · simp only [cK, hv, ↓reduceIte]; exact tendsto_const_nhds
    · have hv_pos : 0 < v_max := lt_of_le_of_ne (maxFiberPairDistPow_nonneg F M₁ E p) (Ne.symm hv)
      simpa [cK, hv] using
        tendsto_unionBound_tail_zero hN_log (by positivity : 0 < (2 * δ') ^ p) hv_pos
  have hsum : Filter.Tendsto (fun p' : ℕ × ℕ ↦ (P p'.1 p'.2).real
        {ω | ε - δ' < |singleEmpiricalReconError (D p'.1 p'.2 ω) φ p -
          generalizationError F μ φ p|} + cK p'.2)
      (Filter.atTop ×ˢ Filter.atTop) (nhds 0) := by
    simpa using (hD_tendsto (ε - δ') (by dsimp [δ']; linarith)).add (hcK.comp Filter.tendsto_snd)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
    (Filter.Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
  filter_upwards [Filter.tendsto_snd.eventually ((Filter.eventually_ge_atTop 1).and hN_ge)]
    with p' ⟨hpK, hpN⟩
  exact prob_empiricalError_lt_half_averageKernelSize_sub_le_unionBound hM₁ hE hF μ hsupp hpos
    hdis κ' hκ' φ hp hg_int hpK hpN (D p'.1 p'.2) (A p'.1 p'.2) (Y_samp p'.1 p'.2)
    (X_samp p'.1 p'.2) (hY_meas p'.1 p'.2) (hY_indep p'.1 p'.2 hpK hpN) (hX_meas p'.1 p'.2)
    (h_block_law p'.1 p'.2 hpK hpN) (hA_x p'.1 p'.2 hpK hpN) hδ'

/-- **Corollary `thm:finitesampleconsistency` (Block-independent double limit under i.i.d.
sampling)** (`arxivedited.tex:1694-1707`): under the combined i.i.d. sampling hypotheses of
Theorem `thm:convavgalgnon` and Lemma `lem:avererrconv`,
`P(L(φ, D_{M,K}, p) < (1/2) Kersize(A_{M,K}, p)_K - ε) → 0` along `atTop ×ˢ atTop` for any
`M_len M → ∞` and `N_samp K ≥ 2`. -/
theorem tendsto_prob_empiricalError_lt_half_averageKernelSize_sub_iid_blockIndep
    (hφ : Measurable φ)
    (hbdd : BddAbove {r : ℝ | ∃ x ∈ M₁, ∃ e ∈ E, r = (dist x (φ (F x e))) ^ p})
    {Ω : ℕ → ℕ → Type*} [∀ M K, MeasurableSpace (Ω M K)] {P : ∀ M K, Measure (Ω M K)}
    [∀ M K, IsProbabilityMeasure (P M K)] (M_len N_samp : ℕ → ℕ)
    (hM_tend : Filter.Tendsto M_len Filter.atTop Filter.atTop)
    (S : ∀ M K, Fin (M_len M) → Ω M K → X × Z)
    (A : ∀ M K, Ω M K → FeasibleAllocation F M₁ E K (fun _ ↦ N_samp K))
    (Y_samp : ∀ M K, Fin K → Ω M K → Y) (X_samp : ∀ M K, Fin K → Ω M K → Fin (N_samp K) → X × Z)
    (hS_meas : ∀ M K m, Measurable (S M K m))
    (hS_indep : ∀ M K, 0 < M_len M → iIndepFun (S M K) (P M K))
    (hS_law : ∀ M K, 0 < M_len M → ∀ m, (P M K).map (S M K m) = normSignalMeasure μ)
    (hN_ge : ∀ᶠ K in Filter.atTop, 2 ≤ N_samp K) (hY_meas : ∀ M K k, Measurable (Y_samp M K k))
    (hX_meas : ∀ M K k, Measurable (X_samp M K k))
    (h_block_indep : ∀ M K, 0 < K → 2 ≤ N_samp K →
      iIndepFun (fun k ω ↦ (Y_samp M K k ω, X_samp M K k ω)) (P M K))
    (h_block_law : ∀ M K, 0 < K → 2 ≤ N_samp K → ∀ k,
      (P M K).map (fun ω ↦ (Y_samp M K k ω, X_samp M K k ω)) =
        normMeasMeasure F μ ⊗ₘ piMarkovKernel κ' (N_samp K))
    (hA_x : ∀ M K, 0 < K → 2 ≤ N_samp K →
      ∀ᵐ ω ∂(P M K), ∀ k n, (A M K ω).x k n = (X_samp M K k ω n).1)
    {ε : ℝ} (hε : 0 < ε) :
    Filter.Tendsto (fun p' : ℕ × ℕ ↦ (P p'.1 p'.2).real
        {ω | singleEmpiricalReconError
          (fun m ↦ ((S p'.1 p'.2 m ω).1, F (S p'.1 p'.2 m ω).1 (S p'.1 p'.2 m ω).2)) φ p <
          (1 / 2 : ℝ) * averageKernelSize (A p'.1 p'.2 ω) p - ε})
      (Filter.atTop ×ˢ Filter.atTop) (nhds 0) :=
  tendsto_prob_empiricalError_lt_half_averageKernelSize_sub_blockIndep hM₁ hE hF μ hsupp hpos hdis
    κ' hκ' φ hp hg_int M_len N_samp
    (fun M K ω m ↦ ((S M K m ω).1, F (S M K m ω).1 (S M K m ω).2)) A Y_samp X_samp hN_ge
    hY_meas hX_meas h_block_indep h_block_law hA_x
    (fun _ hη ↦ empiricalError_prod_tendsto_zero hM₁ hE hF μ hsupp hpos φ hφ hp hbdd M_len
      hM_tend S hS_meas hS_indep hS_law hη)
    hε

/-- **Corollary `thm:finitesampleconsistency` (Union-bound double limit under i.i.d. sampling)**
(`arxivedited.tex:1694-1707`): under the combined i.i.d. sampling hypotheses of Theorem
`thm:convavgalgnon` and Lemma `lem:avererrconv` with `N_samp K / log K → ∞`,
`P(L(φ, D_{M,K}, p) < (1/2) Kersize(A_{M,K}, p)_K - ε) → 0` along `atTop ×ˢ atTop` for any
`M_len M → ∞`. -/
theorem tendsto_prob_empiricalError_lt_half_averageKernelSize_sub_iid_unionBound
    (hφ : Measurable φ)
    (hbdd : BddAbove {r : ℝ | ∃ x ∈ M₁, ∃ e ∈ E, r = (dist x (φ (F x e))) ^ p})
    {Ω : ℕ → ℕ → Type*} [∀ M K, MeasurableSpace (Ω M K)] {P : ∀ M K, Measure (Ω M K)}
    [∀ M K, IsProbabilityMeasure (P M K)] (M_len N_samp : ℕ → ℕ)
    (hM_tend : Filter.Tendsto M_len Filter.atTop Filter.atTop)
    (S : ∀ M K, Fin (M_len M) → Ω M K → X × Z)
    (A : ∀ M K, Ω M K → FeasibleAllocation F M₁ E K (fun _ ↦ N_samp K))
    (Y_samp : ∀ M K, Fin K → Ω M K → Y) (X_samp : ∀ M K, Fin K → Ω M K → Fin (N_samp K) → X × Z)
    (hS_meas : ∀ M K m, Measurable (S M K m))
    (hS_indep : ∀ M K, 0 < M_len M → iIndepFun (S M K) (P M K))
    (hS_law : ∀ M K, 0 < M_len M → ∀ m, (P M K).map (S M K m) = normSignalMeasure μ)
    (hN_log : Filter.Tendsto (fun K : ℕ ↦ (N_samp K : ℝ) / Real.log K) Filter.atTop Filter.atTop)
    (hY_meas : ∀ M K k, Measurable (Y_samp M K k))
    (hY_indep : ∀ M K, 0 < K → 2 ≤ N_samp K → iIndepFun (Y_samp M K) (P M K))
    (hX_meas : ∀ M K k, Measurable (X_samp M K k))
    (h_block_law : ∀ M K, 0 < K → 2 ≤ N_samp K → ∀ k,
      (P M K).map (fun ω ↦ (Y_samp M K k ω, X_samp M K k ω)) =
        normMeasMeasure F μ ⊗ₘ piMarkovKernel κ' (N_samp K))
    (hA_x : ∀ M K, 0 < K → 2 ≤ N_samp K →
      ∀ᵐ ω ∂(P M K), ∀ k n, (A M K ω).x k n = (X_samp M K k ω n).1)
    {ε : ℝ} (hε : 0 < ε) :
    Filter.Tendsto (fun p' : ℕ × ℕ ↦ (P p'.1 p'.2).real
        {ω | singleEmpiricalReconError
          (fun m ↦ ((S p'.1 p'.2 m ω).1, F (S p'.1 p'.2 m ω).1 (S p'.1 p'.2 m ω).2)) φ p <
          (1 / 2 : ℝ) * averageKernelSize (A p'.1 p'.2 ω) p - ε})
      (Filter.atTop ×ˢ Filter.atTop) (nhds 0) :=
  tendsto_prob_empiricalError_lt_half_averageKernelSize_sub_unionBound hM₁ hE hF μ hsupp hpos hdis
    κ' hκ' φ hp hg_int M_len N_samp
    (fun M K ω m ↦ ((S M K m ω).1, F (S M K m ω).1 (S M K m ω).2)) A Y_samp X_samp hN_log
    hY_meas hY_indep hX_meas h_block_law hA_x
    (fun _ hη ↦ empiricalError_prod_tendsto_zero hM₁ hE hF μ hsupp hpos φ hφ hp hbdd M_len
      hM_tend S hS_meas hS_indep hS_law hη)
    hε

end ConsistencyCorollaries

end FiniteSampleConsistency

/-! ### 6. Joint Non-Vacuity Witness on `M₁ = [-1, 1]²`, `E = [-1, 1]` -/

section NonVacuity

private lemma iIndepFun_comp_measurePreserving {Ω Ω' ι : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] {P : Measure Ω} {P' : Measure Ω'} {π : Ω → Ω'}
    (hπ : MeasurePreserving π P P') {β : ι → Type*} [∀ i, MeasurableSpace (β i)]
    {f : ∀ i, Ω' → β i} (hf_meas : ∀ i, Measurable (f i)) (hf : iIndepFun f P') :
    iIndepFun (fun i ω ↦ f i (π ω)) P := by
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul] at hf ⊢; intro S sets hS
  have heq : (⋂ i ∈ S, (fun ω ↦ f i (π ω)) ⁻¹' sets i) = π ⁻¹' (⋂ i ∈ S, f i ⁻¹' sets i) := by
    ext ω; simp
  calc P (⋂ i ∈ S, (fun ω ↦ f i (π ω)) ⁻¹' sets i)
      = P (π ⁻¹' (⋂ i ∈ S, f i ⁻¹' sets i)) := by rw [heq]
    _ = P' (⋂ i ∈ S, f i ⁻¹' sets i) := hπ.measure_preimage
        (MeasurableSet.biInter S.countable_toSet fun i hi ↦ (hf_meas i) (hS i hi)).nullMeasurableSet
    _ = ∏ i ∈ S, P' (f i ⁻¹' sets i) := hf S hS
    _ = ∏ i ∈ S, P ((fun ω ↦ f i (π ω)) ⁻¹' sets i) := Finset.prod_congr rfl fun i hi ↦
        (hπ.measure_preimage ((hf_meas i) (hS i hi)).nullMeasurableSet).symm

/-- Joint non-vacuity instantiation of the Section 5 and Corollary `thm:finitesampleconsistency`
pipeline on `M₁ = [-1, 1]²`, `E = [-1, 1]`, `F (x₁, x₂) e = x₁ + e`, `μ = volume|_{M₁×E}`,
`φ y = (y, 0)`, and `p = 2`. -/
theorem convergence_setup_nonempty_witness (M K N₀ : ℕ) (hM : 0 < M) (hK : 0 < K) (hN₀ : 2 ≤ N₀) :
    let M₁ : Set (ℝ × ℝ) := Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1
    let E : Set ℝ := Set.Icc (-1 : ℝ) 1
    let F : (ℝ × ℝ) → ℝ → ℝ := fun x e ↦ x.1 + e
    let μ : Measure ((ℝ × ℝ) × ℝ) := volume.restrict (M₁ ×ˢ E)
    let φ : ℝ → ℝ × ℝ := fun y ↦ (y, 0)
    ∃ (_inst_fin : IsFiniteMeasure μ) (N : Set ℝ) (κ κ' : Kernel ℝ ((ℝ × ℝ) × ℝ))
      (_inst_mk : IsMarkovKernel κ') (Ω : Type) (_inst_ms : MeasurableSpace Ω) (P : Measure Ω)
      (_inst_prob : IsProbabilityMeasure P) (S : Fin M → Ω → (ℝ × ℝ) × ℝ)
      (Y_samp : Fin K → Ω → ℝ) (X_samp : Fin K → Ω → Fin N₀ → (ℝ × ℝ) × ℝ)
      (A : Ω → FeasibleAllocation F M₁ E K (fun _ ↦ N₀)),
      IsCompact M₁ ∧ MeasurableSet E ∧
        Measurable ((M₁ ×ˢ E).domRestrict (Function.uncurry F)) ∧
        μ (M₁ ×ˢ E)ᶜ = 0 ∧ μ (M₁ ×ˢ E) = 8 ∧ 0 < μ (M₁ ×ˢ E) ∧
        IsFiberwiseDisintegration (Function.uncurry F) μ N κ ∧
        (∀ᵐ y ∂(normMeasMeasure F μ), κ' y = κ y) ∧ Measurable φ ∧
        4 ≤ maxFiberPairDistPow F M₁ E 2 ∧ 1 ≤ maxReconErrPow F M₁ E φ 2 ∧
        (1 / 2 : ℝ) * normAsymptoticAverageKernelSize F μ κ 2 ≤ generalizationError F μ φ 2 ∧
        (∀ m, Measurable (S m)) ∧ iIndepFun S P ∧ (∀ m, P.map (S m) = normSignalMeasure μ) ∧
        (∀ k, Measurable (Y_samp k)) ∧ (∀ k, Measurable (X_samp k)) ∧
        iIndepFun (fun k ω ↦ (Y_samp k ω, X_samp k ω)) P ∧
        (∀ k, P.map (fun ω ↦ (Y_samp k ω, X_samp k ω)) =
          normMeasMeasure F μ ⊗ₘ piMarkovKernel κ' N₀) ∧
        (∀ᵐ ω ∂P, ∀ k n, (A ω).x k n = (X_samp k ω n).1) ∧
        (∀ {ε δ' : ℝ}, 0 < δ' → δ' < ε →
          P.real {ω | singleEmpiricalReconError
              (fun m ↦ ((S m ω).1, F (S m ω).1 (S m ω).2)) φ 2 <
              (1 / 2 : ℝ) * averageKernelSize (A ω) 2 - ε} ≤
            2 * Real.exp (-2 * (M : ℝ) * ((ε - δ') ^ (2 : ℝ)) ^ 2 /
                (maxReconErrPow F M₁ E φ 2) ^ 2) +
              2 * Real.exp (-2 * (K : ℝ) * ((2 * δ') ^ (2 : ℝ)) ^ 2 /
                (maxFiberPairDistPow F M₁ E 2) ^ 2)) := by
  intro M₁ E F μ φ
  have hM₁ : IsCompact M₁ := isCompact_Icc.prod isCompact_Icc
  have hE : MeasurableSet E := measurableSet_Icc
  have hME_meas := hM₁.isClosed.measurableSet.prod hE
  have hF_cont : Continuous (Function.uncurry F) :=
    (continuous_fst.comp continuous_fst).add continuous_snd
  have hF : Measurable ((M₁ ×ˢ E).domRestrict (Function.uncurry F)) :=
    hF_cont.measurable.comp measurable_subtype_coe
  have hvol_Icc : volume (Set.Icc (-1 : ℝ) 1) = 2 := by
    rw [Real.volume_Icc, show (1 : ℝ) - (-1) = 2 by norm_num, ENNReal.ofReal_ofNat]
  have hvol_ME : volume (M₁ ×ˢ E) = 8 := by
    rw [Measure.volume_eq_prod, Measure.prod_prod, Measure.volume_eq_prod, Measure.prod_prod,
      hvol_Icc]; norm_num
  have hμ_fin : IsFiniteMeasure μ :=
    ⟨by rw [Measure.restrict_apply_univ, hvol_ME]; exact ENNReal.ofNat_lt_top⟩
  have hsupp : μ (M₁ ×ˢ E)ᶜ = 0 := by
    rw [Measure.restrict_apply' hME_meas, Set.compl_inter_self, measure_empty]
  have hμ_eq : μ (M₁ ×ˢ E) = 8 := by rw [Measure.restrict_apply hME_meas, Set.inter_self, hvol_ME]
  have hpos : 0 < μ (M₁ ×ˢ E) := by rw [hμ_eq]; norm_num
  have := isProbabilityMeasure_normSignalMeasure μ
    (lt_of_lt_of_le hpos (measure_mono (Set.subset_univ _)))
  have := isProbabilityMeasure_normMeasMeasure hM₁.isClosed.measurableSet hE hF μ hsupp hpos
  obtain ⟨N, κ, hdis, _⟩ := exists_forwardDisintegration hM₁ hE hF μ hsupp
  let q₀ : (ℝ × ℝ) × ℝ := ((0, 0), 0)
  let κ' := markovizeKernel N hdis.measurableSet κ q₀
  have hκ'_mk := isMarkovKernel_markovizeKernel hdis q₀
  have hκ' : ∀ᵐ y ∂(normMeasMeasure F μ), κ' y = κ y :=
    ae_normMeasMeasure_iff.mpr (markovizeKernel_ae_eq hdis q₀)
  have hφ : Measurable φ := (continuous_id.prodMk continuous_const).measurable
  have h0m : (0 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hm1m : (-1 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hp1m : (1 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hx₀ : ((0 : ℝ), (0 : ℝ)) ∈ M₁ := ⟨h0m, h0m⟩
  have hxm : ((0 : ℝ), (-1 : ℝ)) ∈ M₁ := ⟨h0m, hm1m⟩
  have hxp : ((0 : ℝ), (1 : ℝ)) ∈ M₁ := ⟨h0m, hp1m⟩
  have hv4 : 4 ≤ maxFiberPairDistPow F M₁ E 2 := by
    have hle := dist_rpow_le_maxFiberPairDistPow (F := F) hM₁ (by norm_num : (0 : ℝ) ≤ 2)
      (y := (0 : ℝ))
      (mem_measurementImage_iff.mpr ⟨((0 : ℝ), (-1 : ℝ)), hxm, 0, h0m, by dsimp [F]; norm_num⟩)
      (mem_feasibleSet_iff.mpr ⟨hxm, 0, h0m, by dsimp [F]; norm_num⟩)
      (mem_feasibleSet_iff.mpr ⟨hxp, 0, h0m, by dsimp [F]; norm_num⟩)
    have hd : (dist ((0 : ℝ), (-1 : ℝ)) (0, 1)) ^ (2 : ℝ) = 4 := by
      simp only [Prod.dist_eq, Real.dist_eq]; norm_num
    linarith
  have hbdd : BddAbove {r : ℝ | ∃ x ∈ M₁, ∃ e ∈ E, r = (dist x (φ (F x e))) ^ (2 : ℝ)} := by
    refine ⟨1, ?_⟩; rintro r ⟨x, hx, e, he, rfl⟩
    have hde : dist x (φ (F x e)) ≤ 1 := by
      rw [Prod.dist_eq]; simp only [φ, F, Real.dist_eq]
      exact max_le (by rw [show x.1 - (x.1 + e) = -e by ring, abs_neg]; exact abs_le.mpr he)
        (by rw [sub_zero]; exact abs_le.mpr hx.2)
    calc (dist x (φ (F x e))) ^ (2 : ℝ) ≤ 1 ^ (2 : ℝ) :=
          Real.rpow_le_rpow dist_nonneg hde (by norm_num)
      _ = 1 := by norm_num
  have hu1 : 1 ≤ maxReconErrPow F M₁ E φ 2 := by
    have hle := dist_rpow_le_maxReconErrPow hbdd hxp h0m
    have hd : (dist ((0 : ℝ), (1 : ℝ)) (φ (F (0, 1) 0))) ^ (2 : ℝ) = 1 := by
      simp [φ, F, Prod.dist_eq]
    linarith
  have hg_int := integrable_reconErrPow hM₁ hE hF μ hsupp hpos φ hφ hbdd
  have hΓ := half_asymptoticAverageKernelSize_le_generalizationError hM₁ hE μ hsupp hpos hdis φ
    (by norm_num : (1 : ℝ) ≤ 2) hg_int
  let P₁ : Measure (Fin M → (ℝ × ℝ) × ℝ) := Measure.pi fun _ ↦ normSignalMeasure μ
  let P₂ : Measure (Fin K → (ℝ × (Fin N₀ → (ℝ × ℝ) × ℝ))) :=
    Measure.pi fun _ ↦ (normMeasMeasure F μ ⊗ₘ piMarkovKernel κ' N₀)
  let Ω := (Fin M → (ℝ × ℝ) × ℝ) × (Fin K → (ℝ × (Fin N₀ → (ℝ × ℝ) × ℝ)))
  let P : Measure Ω := P₁.prod P₂
  let S : Fin M → Ω → (ℝ × ℝ) × ℝ := fun m ω ↦ ω.1 m
  let Y_samp : Fin K → Ω → ℝ := fun k ω ↦ (ω.2 k).1
  let X_samp : Fin K → Ω → Fin N₀ → (ℝ × ℝ) × ℝ := fun k ω ↦ (ω.2 k).2
  have hS_meas : ∀ m, Measurable (S m) := fun m ↦ (measurable_pi_apply m).comp measurable_fst
  have hS_indep : iIndepFun S P := by
    refine iIndepFun_comp_measurePreserving (measurePreserving_fst (μ := P₁) (ν := P₂))
      (f := fun (m : Fin M) (x : Fin M → (ℝ × ℝ) × ℝ) ↦ x m)
      (fun m ↦ measurable_pi_apply m) ?_
    exact iIndepFun_pi (X := fun _ (x : (ℝ × ℝ) × ℝ) ↦ x) fun _ ↦ aemeasurable_id
  have hS_law : ∀ m, P.map (S m) = normSignalMeasure μ := fun m ↦
    ((measurePreserving_eval (fun _ : Fin M ↦ normSignalMeasure μ) m).comp
      (measurePreserving_fst (μ := P₁) (ν := P₂))).map_eq
  have hY_meas : ∀ k, Measurable (Y_samp k) := fun k ↦
    measurable_fst.comp ((measurable_pi_apply k).comp measurable_snd)
  have hX_meas : ∀ k, Measurable (X_samp k) := fun k ↦
    measurable_snd.comp ((measurable_pi_apply k).comp measurable_snd)
  have h_bi : iIndepFun (fun k ω ↦ (Y_samp k ω, X_samp k ω)) P := by
    refine iIndepFun_comp_measurePreserving (measurePreserving_snd (μ := P₁) (ν := P₂))
      (f := fun (k : Fin K) (x : Fin K → ℝ × (Fin N₀ → (ℝ × ℝ) × ℝ)) ↦ x k)
      (fun k ↦ measurable_pi_apply k) ?_
    exact iIndepFun_pi (X := fun _ (x : ℝ × (Fin N₀ → (ℝ × ℝ) × ℝ)) ↦ x) fun _ ↦ aemeasurable_id
  have h_bl : ∀ k, P.map (fun ω ↦ (Y_samp k ω, X_samp k ω)) =
      normMeasMeasure F μ ⊗ₘ piMarkovKernel κ' N₀ := fun k ↦
    ((measurePreserving_eval (fun _ : Fin K ↦ normMeasMeasure F μ ⊗ₘ piMarkovKernel κ' N₀) k).comp
      (measurePreserving_snd (μ := P₁) (ν := P₂))).map_eq
  let ok : Ω → Fin K → Prop := fun ω k ↦
    ∀ n : Fin N₀, X_samp k ω n ∈ M₁ ×ˢ E ∧ F (X_samp k ω n).1 (X_samp k ω n).2 = Y_samp k ω
  classical
  let A : Ω → FeasibleAllocation F M₁ E K (fun _ ↦ N₀) := fun ω ↦
    { y := fun k ↦ if ok ω k then Y_samp k ω else 0
      x := fun k n ↦ if ok ω k then (X_samp k ω n).1 else (0, 0)
      e := fun k n ↦ if ok ω k then (X_samp k ω n).2 else 0
      hx_mem := fun k n ↦ by split_ifs with h <;> [exact (h n).1.1; exact hx₀]
      he_mem := fun k n ↦ by split_ifs with h <;> [exact (h n).1.2; exact h0m]
      hF_eq := fun k n ↦ by split_ifs with h <;> [exact (h n).2; simp [F]] }
  have h_ae_mem : ∀ k, ∀ᵐ yx ∂(P.map (fun ω ↦ (Y_samp k ω, X_samp k ω))),
      ∀ n : Fin N₀, yx.2 n ∈ M₁ ×ˢ E ∧ Function.uncurry F (yx.2 n) = yx.1 := fun k ↦ by
    rw [h_bl k]
    exact ae_block_mem_fiber hM₁ hE hF hsupp hpos hdis κ' hκ' hF_cont.measurable
      (fun _ _ ↦ rfl) N₀
  have hA_x : ∀ᵐ ω ∂P, ∀ k n, (A ω).x k n = (X_samp k ω n).1 :=
    (ae_all_iff.mpr fun k ↦ ae_of_ae_map ((hY_meas k).prodMk (hX_meas k)).aemeasurable
      (h_ae_mem k)).mono fun ω hω k n ↦ by
        have hok : ok ω k := hω k
        change (if ok ω k then (X_samp k ω n).1 else (0, 0)) = (X_samp k ω n).1
        exact ite_eq_left_iff.mpr fun h ↦ absurd hok h
  refine ⟨hμ_fin, N, κ, κ', hκ'_mk, Ω, inferInstance, P, inferInstance, S, Y_samp, X_samp, A,
    hM₁, hE, hF, hsupp, hμ_eq, hpos, hdis, hκ', hφ, hv4, hu1, hΓ, hS_meas, hS_indep, hS_law,
    hY_meas, hX_meas, h_bi, h_bl, hA_x, fun {ε δ'} hδ' hδε ↦ ?_⟩
  have hmain := prob_empiricalError_lt_half_averageKernelSize_sub_le_blockIndep hM₁ hE hF μ hsupp
    hpos hdis κ' hκ' φ (by norm_num : (1 : ℝ) ≤ 2) hg_int hK hN₀
    (fun ω m ↦ ((S m ω).1, F (S m ω).1 (S m ω).2)) A Y_samp X_samp hY_meas hX_meas h_bi h_bl
    hA_x (ε := ε) hδ'
  simp only [show maxFiberPairDistPow F M₁ E 2 ≠ 0 by linarith, ↓reduceIte] at hmain
  have herr_sub : {ω | ε - δ' < |singleEmpiricalReconError
      (fun m ↦ ((S m ω).1, F (S m ω).1 (S m ω).2)) φ 2 - generalizationError F μ φ 2|} ⊆
      {ω | (ε - δ') ^ (2 : ℝ) ≤ |(singleEmpiricalReconError
        (fun m ↦ ((S m ω).1, F (S m ω).1 (S m ω).2)) φ 2) ^ (2 : ℝ) -
        generalizationErrorPow F μ φ 2|} := fun ω hω ↦ by
    simp only [Set.mem_ofPred_eq] at hω ⊢
    let D_ω : Fin M → (ℝ × ℝ) × ℝ := fun m ↦ ((S m ω).1, F (S m ω).1 (S m ω).2)
    calc (ε - δ') ^ (2 : ℝ) ≤ (|(singleEmpiricalReconError D_ω φ 2) ^ (2 : ℝ) -
          generalizationErrorPow F μ φ 2| ^ (1 / (2 : ℝ))) ^ (2 : ℝ) :=
        Real.rpow_le_rpow (by linarith) (hω.le.trans (singleRecon_abs_diff_le_pow D_ω φ F
          (by norm_num : (1 : ℝ) ≤ 2))) (by norm_num)
      _ = |(singleEmpiricalReconError D_ω φ 2) ^ (2 : ℝ) - generalizationErrorPow F μ φ 2| := by
        rw [← Real.rpow_mul (abs_nonneg _), one_div_mul_cancel (by norm_num), Real.rpow_one]
  have herr_prob := (measureReal_mono herr_sub (measure_ne_top _ _)).trans
    (empiricalError_pow_prob_le hM₁ hE hF μ hsupp hpos φ hφ (by norm_num : (0 : ℝ) < 2) hbdd
      (by linarith) hM S hS_meas hS_indep hS_law (by positivity : 0 ≤ (ε - δ') ^ (2 : ℝ)))
  linarith

end NonVacuity

end Papers.arxiv_2510_10229
