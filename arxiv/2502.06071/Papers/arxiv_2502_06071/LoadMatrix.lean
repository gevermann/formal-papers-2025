module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ryokichi Tanaka, "Cutoff for congestion
   dynamics and related generalized exclusion processes", arXiv:2502.06071,
   https://arxiv.org/abs/2502.06071v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_06071.LoadDrift

/-!
# Section 3 (Part 1): Load-Matrix Reduction, Burning-In, and Drift Equations

Formalization of the first half of Section 3 of Tanaka
(`arXiv:2502.06071`) under standard Lean axioms:

* `tvDistVec_glauber_eq_loadMatrix`: permutation invariance and
  total-variation reduction to the load-matrix chain.
* `configGoodSet_burningIn_bound`, `configGoodSet_stay_bound`, `configGoodSet_stay_bound_n`:
  burning-in and typical-set stability on configuration space.
* `loadMatrixCount_one_step_mean`, `loadMatrixCount_step_abs_le_one`,
  `loadMatrixDelta_step_decomposition`: one-step load-matrix drift equations and noise bounds.

## Source correspondence

`20250207congestion.tex` (`arXiv:2502.06071`):
lines 1083–1248.

## Formalization Notes

None.
-/

public section

open scoped BigOperators Matrix NNReal ENNReal
open MeasureTheory ProbabilityTheory Filter Finset TauCeti.Probability

namespace Papers.arxiv_2502_06071

/-! ### 0. Internal Bridge Helpers -/

private lemma measurableSet_eval_mem {α : Type*} [MeasurableSpace α] [DiscreteMeasurableSpace α]
    (t : ℕ) (S : Set α) : MeasurableSet {ω : ℕ → α | ω t ∈ S} :=
  measurable_pi_apply t (.of_discrete : MeasurableSet S)

private lemma isFiniteMeasure_glauberChainLaw {Q n κ : ℕ} (ν : Measure (ConfigSpace Q n κ))
    [IsFiniteMeasure ν] : IsFiniteMeasure (glauberChainLaw Q n κ ν) := by
  rw [glauberChainLaw_def]; infer_instance

/-- Integrability of a time-$t$ observable under `glauberChainLaw`. -/
lemma integrable_eval_glauberChainLaw {Q n κ : ℕ} (ν : Measure (ConfigSpace Q n κ))
    [IsFiniteMeasure ν] (t : ℕ) (f : ConfigSpace Q n κ → ℝ) :
    Integrable (fun ω : ℕ → ConfigSpace Q n κ ↦ f (ω t)) (glauberChainLaw Q n κ ν) := by
  rw [glauberChainLaw_def]; exact integrable_eval_markovChainLaw (glauberKernel Q n κ) ν t f

/-- One-step conditional expectation formula under `glauberChainLaw`. -/
lemma condExp_eval_succ_glauberChainLaw {Q n κ : ℕ} (ν : Measure (ConfigSpace Q n κ))
    [IsFiniteMeasure ν] (t : ℕ) (f : ConfigSpace Q n κ → ℝ) :
    (glauberChainLaw Q n κ ν)[fun ω ↦ f (ω (t + 1)) | Filtration.piLE t]
      =ᵐ[glauberChainLaw Q n κ ν]
        fun ω ↦ ∑ σ' : ConfigSpace Q n κ, glauberMatrix Q n κ (ω t) σ' * f σ' := by
  rw [glauberChainLaw_def]
  exact condExp_eval_succ_markovChainLaw (isStochasticMatrix_glauberMatrix Q n κ)
    (glauberKernel_apply_singleton Q n κ) ν t f

/-- Almost-sure initial state under `glauberChainLaw Q n κ (Measure.dirac σ₀)`. -/
lemma glauberChainLaw_dirac_eval_zero_ae {Q n κ : ℕ} (σ₀ : ConfigSpace Q n κ) :
    ∀ᵐ ω ∂(glauberChainLaw Q n κ (Measure.dirac σ₀)), ω 0 = σ₀ := by
  have hmeas : (glauberChainLaw Q n κ (Measure.dirac σ₀)).real {ω | ω 0 = σ₀} = 1 := by
    rw [glauberChainLaw_def, markovChainLaw_dirac_eval_singleton
      (isStochasticMatrix_glauberMatrix Q n κ) (glauberKernel_apply_singleton Q n κ) σ₀ 0 σ₀]
    simp
  have hset : MeasurableSet {ω : ℕ → ConfigSpace Q n κ | ω 0 = σ₀} := by
    change MeasurableSet ((fun ω : ℕ → ConfigSpace Q n κ ↦ ω 0) ⁻¹' {σ₀})
    exact measurable_pi_apply 0 (measurableSet_singleton σ₀)
  rw [ae_iff]; change glauberChainLaw Q n κ (Measure.dirac σ₀) {ω | ω 0 = σ₀}ᶜ = 0
  rw [measure_compl hset (measure_ne_top _ _), measure_univ,
    (ENNReal.toReal_eq_one_iff _).mp hmeas, tsub_self]

private lemma condExp_sum_finset {Ω ι : Type*} {m m₀ : MeasurableSpace Ω} {μ : Measure Ω}
    (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    μ[∑ i ∈ s, f i | m] =ᵐ[μ] ∑ i ∈ s, μ[f i | m] := by
  classical
  have hint : ∀ t : Finset ι, (∀ i ∈ t, Integrable (f i) μ) → Integrable (∑ i ∈ t, f i) μ := by
    intro t ht; induction t using Finset.induction_on with
    | empty => simp [integrable_zero]
    | insert a t ha ih =>
      rw [Finset.sum_insert ha]
      exact (ht a (mem_insert_self a t)).add (ih fun i hi ↦ ht i (mem_insert_of_mem hi))
  induction s using Finset.induction_on with
  | empty => simp [condExp_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    filter_upwards [condExp_add (μ := μ) (hf a (mem_insert_self a s))
      (hint s fun i hi ↦ hf i (mem_insert_of_mem hi)) m,
      ih fun i hi ↦ hf i (mem_insert_of_mem hi)] with ω h1 h2
    simp only [Pi.add_apply] at h1 ⊢; rw [h1, h2]

/-- One-step conditional expectation of a pair observable `(ω t, ω (t + 1))` under
`glauberChainLaw`. -/
lemma condExp_pair_glauberChainLaw {Q n κ : ℕ} (ν : Measure (ConfigSpace Q n κ))
    [IsFiniteMeasure ν] (t : ℕ) (f : ConfigSpace Q n κ → ConfigSpace Q n κ → ℝ) :
    (glauberChainLaw Q n κ ν)[fun ω ↦ f (ω t) (ω (t + 1)) | Filtration.piLE t]
      =ᵐ[glauberChainLaw Q n κ ν]
        fun ω ↦ ∑ σ' : ConfigSpace Q n κ, glauberMatrix Q n κ (ω t) σ' * f (ω t) σ' := by
  classical
  let μ := glauberChainLaw Q n κ ν; have : IsFiniteMeasure μ := isFiniteMeasure_glauberChainLaw ν
  let ind : ConfigSpace Q n κ → (ℕ → ConfigSpace Q n κ) → ℝ := fun σ ω ↦ if ω t = σ then 1 else 0
  have hdec : (fun ω : ℕ → ConfigSpace Q n κ ↦ f (ω t) (ω (t + 1))) =
      ∑ σ : ConfigSpace Q n κ, fun ω ↦ ind σ ω * f σ (ω (t + 1)) := by
    ext ω; rw [Finset.sum_apply, Finset.sum_eq_single (ω t)]
    · simp [ind]
    · intro σ _ hne; simp [ind, hne.symm]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hsm : ∀ σ, StronglyMeasurable[Filtration.piLE t] (ind σ) := fun σ ↦
    (Measurable.of_discrete (f := fun x : ConfigSpace Q n κ ↦ if x = σ then (1 : ℝ) else 0)
      ).stronglyMeasurable.comp_measurable (Filtration.adapted_piLE t)
  have hint : ∀ σ, Integrable (fun ω ↦ ind σ ω * f σ (ω (t + 1))) μ := fun σ ↦
    (integrable_eval_glauberChainLaw ν (t + 1) (f σ)).bdd_mul (c := 1)
      ((hsm σ).mono (Filtration.piLE.le t)).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ by dsimp only [ind]; split_ifs <;> simp)
  have hce : ∀ σ, μ[fun ω ↦ ind σ ω * f σ (ω (t + 1)) | Filtration.piLE t] =ᵐ[μ]
      fun ω ↦ ind σ ω * ∑ σ' : ConfigSpace Q n κ, glauberMatrix Q n κ (ω t) σ' * f σ σ' :=
    fun σ ↦ by
      filter_upwards [condExp_mul_of_stronglyMeasurable_left (hsm σ) (hint σ)
        (integrable_eval_glauberChainLaw ν (t + 1) (f σ)),
        condExp_eval_succ_glauberChainLaw ν t (f σ)] with ω h1 h2
      change μ[ind σ * fun ω' ↦ f σ (ω' (t + 1)) | Filtration.piLE t] ω = _
      rw [h1, Pi.mul_apply, h2]
  rw [hdec]
  filter_upwards [condExp_sum_finset (μ := μ) Finset.univ (fun σ _ ↦ hint σ),
    ae_all_iff.mpr hce] with ω hsum hall
  rw [hsum, Finset.sum_apply, Finset.sum_congr rfl fun σ _ ↦ hall σ, Finset.sum_eq_single (ω t)]
  · simp [ind]
  · intro σ _ hne; simp [ind, hne.symm]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Integrability of a pair observable `(ω t, ω (t + 1))` under `glauberChainLaw`. -/
lemma integrable_pair_glauberChainLaw {Q n κ : ℕ} (ν : Measure (ConfigSpace Q n κ))
    [IsFiniteMeasure ν] (t : ℕ) (f : ConfigSpace Q n κ → ConfigSpace Q n κ → ℝ) :
    Integrable (fun ω : ℕ → ConfigSpace Q n κ ↦ f (ω t) (ω (t + 1))) (glauberChainLaw Q n κ ν) := by
  have : IsFiniteMeasure (glauberChainLaw Q n κ ν) := isFiniteMeasure_glauberChainLaw ν
  let g : ConfigSpace Q n κ × ConfigSpace Q n κ → ℝ := fun p ↦ f p.1 p.2
  have hm : Measurable (fun ω : ℕ → ConfigSpace Q n κ ↦ f (ω t) (ω (t + 1))) :=
    (Measurable.of_discrete (f := g)).comp
      ((measurable_pi_apply t).prodMk (measurable_pi_apply (t + 1)) :
        Measurable fun ω : ℕ → ConfigSpace Q n κ ↦ (ω t, ω (t + 1)))
  exact Integrable.of_bound hm.aestronglyMeasurable
    (∑ σ : ConfigSpace Q n κ, ∑ σ' : ConfigSpace Q n κ, ‖f σ σ'‖) (Eventually.of_forall fun ω ↦
      (Finset.single_le_sum (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ (ω (t + 1)))).trans
        (Finset.single_le_sum (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
          (Finset.mem_univ (ω t))))

private lemma finset_sum_smul_euc_apply {ι : Type*} {Q : ℕ} (s : Finset ι)
    (c : ι → ℝ) (g : ι → EuclideanSpace ℝ (Fin Q)) (v : Fin Q) :
    (∑ i ∈ s, c i • g i) v = ∑ i ∈ s, c i * g i v := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    rw [Finset.sum_cons, Finset.sum_cons, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, ih]

private lemma sum_ite_one_zero {ι : Type*} [Fintype ι] (p : ι → Prop) [DecidablePred p] :
    (∑ i : ι, if p i then (1 : ℝ) else 0) = ((Finset.univ.filter p).card : ℝ) := by
  rw [Finset.card_filter, Nat.cast_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> simp

private lemma norm_le_of_sq_le_sq_nonneg {E : Type*} [SeminormedAddCommGroup E] {x : E} {b : ℝ}
    (hb : 0 ≤ b) (h : ‖x‖ ^ 2 ≤ b ^ 2) : ‖x‖ ≤ b := by
  rw [← Real.sqrt_sq (norm_nonneg x), ← Real.sqrt_sq hb]; exact Real.sqrt_le_sqrt h

private lemma sqrt_le_self_of_one_le {x : ℝ} (hx : 1 ≤ x) : Real.sqrt x ≤ x :=
  (Real.sqrt_le_sqrt (by nlinarith)).trans_eq (Real.sqrt_sq (by linarith))

private lemma sqrt_add_le_add_sqrt {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.sqrt (a + b) ≤ Real.sqrt a + Real.sqrt b := by
  rw [← Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg a) (Real.sqrt_nonneg b))]
  refine Real.sqrt_le_sqrt ?_
  rw [add_sq, Real.sq_sqrt ha, Real.sq_sqrt hb]; nlinarith [Real.sqrt_nonneg a, Real.sqrt_nonneg b]

private lemma floor_pos_params {Q κ : ℕ} {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hn : 0 < ⌊ρ * ((κ * Q : ℕ) : ℝ)⌋₊) :
    let N : ℕ := κ * Q; let n : ℕ := ⌊ρ * (N : ℝ)⌋₊
    0 < N ∧ 0 < κ ∧ n ≤ N ∧ (n : ℝ) ≤ ρ * (N : ℝ) ∧ ρ * (N : ℝ) - 1 < (n : ℝ) := by
  intro N n
  have hN_pos : 0 < N := by
    by_contra h0; push Not at h0
    exact hn.ne' (by change ⌊ρ * (N : ℝ)⌋₊ = 0; rw [Nat.le_zero.mp h0]; simp)
  exact ⟨hN_pos, Nat.pos_of_mul_pos_right hN_pos,
    Nat.floor_le_of_le ((mul_le_mul_of_nonneg_right hρ1.le (Nat.cast_nonneg N)).trans_eq
      (one_mul _)), Nat.floor_le (by positivity), by linarith [Nat.lt_floor_add_one (ρ * (N : ℝ))]⟩

/-! ### 1. Permutation Invariance and Load-Matrix TV Reduction (`Lem:TV_stationary`) -/

private lemma loadCount_comp_perm {Q n : ℕ} (π : Equiv.Perm (Fin n)) (σ : Fin n → Fin Q)
    (v : Fin Q) : loadCount (fun i ↦ σ (π i)) v = loadCount σ v := by
  simp only [loadCount_apply]
  exact Finset.card_bij (fun a _ ↦ π a)
    (fun a ha ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp ha).2⟩)
    (fun _ _ _ _ h ↦ π.injective h)
    (fun b hb ↦ ⟨π.symm b, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      by simpa using (Finset.mem_filter.mp hb).2⟩, π.apply_symm_apply b⟩)

/-- Configuration obtained from `σ` by permuting player labels along `π : Equiv.Perm (Fin n)`. -/
def permConfig {Q n κ : ℕ} (π : Equiv.Perm (Fin n)) (σ : ConfigSpace Q n κ) : ConfigSpace Q n κ :=
  ⟨fun i ↦ σ.1 (π i), fun v ↦ (loadCount_comp_perm π σ.1 v).symm ▸ σ.2 v⟩

/-- Coordinatewise evaluation of `permConfig`. -/
@[simp] lemma permConfig_apply {Q n κ : ℕ} (π : Equiv.Perm (Fin n)) (σ : ConfigSpace Q n κ)
    (i : Fin n) : (permConfig π σ).1 i = σ.1 (π i) := by rfl

/-- Applying `permConfig π.symm` cancels `permConfig π`. -/
@[simp] lemma permConfig_symm_apply {Q n κ : ℕ} (π : Equiv.Perm (Fin n)) (σ : ConfigSpace Q n κ) :
    permConfig π.symm (permConfig π σ) = σ := ConfigSpace.ext (funext fun i ↦ by simp)

/-- Applying `permConfig π` cancels `permConfig π.symm`. -/
@[simp] lemma permConfig_apply_symm {Q n κ : ℕ} (π : Equiv.Perm (Fin n)) (σ : ConfigSpace Q n κ) :
    permConfig π (permConfig π.symm σ) = σ := ConfigSpace.ext (funext fun i ↦ by simp)

private def permConfigEquiv {Q n κ : ℕ} (π : Equiv.Perm (Fin n)) :
    ConfigSpace Q n κ ≃ ConfigSpace Q n κ :=
  ⟨permConfig π, permConfig π.symm, permConfig_symm_apply π, permConfig_apply_symm π⟩

private lemma gibbsPotential_permConfig {Q n κ : ℕ} (π : Equiv.Perm (Fin n))
    (σ : ConfigSpace Q n κ) : gibbsPotential (permConfig π σ) = gibbsPotential σ := by
  simp only [gibbsPotential_def]
  exact Finset.sum_congr rfl fun v _ ↦ by
    rw [show (permConfig π σ).1 = fun i ↦ σ.1 (π i) from funext (permConfig_apply π σ),
      loadCount_comp_perm]

/-- The Gibbs distribution `gibbsDist` is invariant under player permutations. -/
theorem gibbsDist_permConfig {Q n κ : ℕ} (π : Equiv.Perm (Fin n)) (σ : ConfigSpace Q n κ) :
    gibbsDist (permConfig π σ) = gibbsDist σ := by
  rw [gibbsDist_apply, gibbsDist_apply, gibbsPotential_permConfig]

/-- The one-step Glauber transition matrix is equivariant under player permutations. -/
theorem glauberMatrix_permConfig {Q n κ : ℕ} (π : Equiv.Perm (Fin n))
    (σ τ : ConfigSpace Q n κ) :
    glauberMatrix Q n κ (permConfig π σ) (permConfig π τ) = glauberMatrix Q n κ σ τ := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [glauberMatrix_zero, Matrix.one_apply]
    have hiff : permConfig π σ = permConfig π τ ↔ σ = τ := (permConfigEquiv π).injective.eq_iff
    simp [hiff]
  · rw [glauberMatrix_def, ite_eq_right hn.ne', Matrix.of_apply, Matrix.of_apply]; congr 1
    have hadj : ∀ (ρ : ConfigSpace Q n κ) (i : Fin n),
        (∀ j : Fin n, j ≠ i → (permConfig π σ).1 j = (permConfig π ρ).1 j) ↔
        (∀ j : Fin n, j ≠ π i → σ.1 j = ρ.1 j) := fun ρ i ↦
      ⟨fun h j hj ↦ by
          simpa [permConfig_apply] using h (π.symm j) fun heq ↦ hj (by simpa using congrArg π heq),
       fun h j hj ↦ h (π j) fun heq ↦ hj (π.injective heq)⟩
    refine Fintype.sum_equiv π _ _ fun i ↦ ?_
    by_cases h : ∀ j : Fin n, j ≠ i → (permConfig π σ).1 j = (permConfig π τ).1 j
    · rw [ite_eq_left h, ite_eq_left ((hadj τ i).mp h), gibbsPotential_permConfig]; congr 1
      refine Fintype.sum_equiv (permConfigEquiv π).symm _ _ fun ρ ↦ ?_
      have hρ := hadj (permConfig π.symm ρ) i; rw [permConfig_apply_symm] at hρ
      change (if ∀ j : Fin n, j ≠ i → (permConfig π σ).1 j = ρ.1 j then
          Real.exp (-gibbsPotential ρ) else 0) =
        if ∀ j : Fin n, j ≠ π i → σ.1 j = (permConfig π.symm ρ).1 j then
          Real.exp (-gibbsPotential (permConfig π.symm ρ)) else 0
      simp only [hρ, gibbsPotential_permConfig]
    · rw [ite_eq_right h, ite_eq_right (mt (hadj τ i).mpr h)]

/-- All powers of `glauberMatrix` are equivariant under player permutations. -/
theorem glauberMatrix_pow_permConfig {Q n κ : ℕ} (π : Equiv.Perm (Fin n)) (t : ℕ)
    (σ τ : ConfigSpace Q n κ) :
    ((glauberMatrix Q n κ) ^ t) (permConfig π σ) (permConfig π τ) =
      ((glauberMatrix Q n κ) ^ t) σ τ := by
  induction t generalizing σ τ with
  | zero =>
    simp only [pow_zero, Matrix.one_apply]
    have hiff : permConfig π σ = permConfig π τ ↔ σ = τ := (permConfigEquiv π).injective.eq_iff
    simp [hiff]
  | succ t ih =>
    rw [pow_succ, Matrix.mul_apply, Matrix.mul_apply]
    refine Fintype.sum_equiv (permConfigEquiv π).symm _ _ fun ρ ↦ ?_
    change ((glauberMatrix Q n κ) ^ t) (permConfig π σ) ρ *
        glauberMatrix Q n κ ρ (permConfig π τ) =
      ((glauberMatrix Q n κ) ^ t) σ (permConfig π.symm ρ) *
        glauberMatrix Q n κ (permConfig π.symm ρ) τ
    rw [← ih σ (permConfig π.symm ρ), ← glauberMatrix_permConfig π (permConfig π.symm ρ) τ,
      permConfig_apply_symm]

/-- Two configurations with the same load matrix relative to `σ₀` differ by a player permutation
fixing `σ₀`. -/
theorem exists_permConfig_eq_of_toLoadMatrix_eq {Q n κ : ℕ} {σ₀ σ τ : ConfigSpace Q n κ}
    (h : toLoadMatrix σ₀ σ = toLoadMatrix σ₀ τ) :
    ∃ π : Equiv.Perm (Fin n), permConfig π σ₀ = σ₀ ∧ permConfig π σ = τ := by
  classical
  let fib : ConfigSpace Q n κ → Fin Q × Fin Q → Finset (Fin n) :=
    fun η p ↦ Finset.univ.filter fun i : Fin n ↦ σ₀.1 i = p.1 ∧ η.1 i = p.2
  let fibEquiv : ∀ η, Fin n ≃ Σ p : Fin Q × Fin Q, {i : Fin n // i ∈ fib η p} := fun η ↦
    { toFun := fun i ↦ ⟨(σ₀.1 i, η.1 i), ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl, rfl⟩⟩⟩
      invFun := fun x ↦ x.2.1, left_inv := fun _ ↦ rfl
      right_inv := fun ⟨⟨_, _⟩, ⟨_, hi⟩⟩ ↦ by
        obtain ⟨h1, h2⟩ := (Finset.mem_filter.mp hi).2; subst h1; subst h2; rfl }
  have hcard : ∀ p : Fin Q × Fin Q, (fib τ p).card = (fib σ p).card := fun p ↦ by
    simpa only [toLoadMatrix_apply, loadMatrixCount_def, fib] using
      congrArg (fun M : LoadMatrixSpace σ₀ ↦ M.1 p.1 p.2) h.symm
  let π : Equiv.Perm (Fin n) :=
    ((fibEquiv τ).trans (Equiv.sigmaCongrRight fun p ↦ Finset.equivOfCardEq (hcard p))).trans
      (fibEquiv σ).symm
  have hmem : ∀ i : Fin n, π i ∈ fib σ (σ₀.1 i, τ.1 i) := fun i ↦
    (Finset.equivOfCardEq (hcard (σ₀.1 i, τ.1 i))
      ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl, rfl⟩⟩).2
  exact ⟨π, ConfigSpace.ext (funext fun i ↦ (Finset.mem_filter.mp (hmem i)).2.1),
    ConfigSpace.ext (funext fun i ↦ (Finset.mem_filter.mp (hmem i)).2.2)⟩

/-- Total-variation reduction to the load-matrix chain. -/
theorem tvDistVec_glauber_eq_loadMatrix {Q n κ : ℕ} (σ₀ : ConfigSpace Q n κ) (t : ℕ) :
    tvDistVec (((glauberMatrix Q n κ) ^ t) σ₀) gibbsDist =
      tvDistVec
        (fun M : LoadMatrixSpace σ₀ ↦
          ∑ σ ∈ Finset.univ.filter (fun σ ↦ toLoadMatrix σ₀ σ = M),
            ((glauberMatrix Q n κ) ^ t) σ₀ σ)
        (loadMatrixStationaryDist σ₀) := by
  classical
  let d : ConfigSpace Q n κ → ℝ := fun σ ↦ ((glauberMatrix Q n κ) ^ t) σ₀ σ - gibbsDist σ
  have hconst : ∀ {σ τ : ConfigSpace Q n κ}, toLoadMatrix σ₀ σ = toLoadMatrix σ₀ τ → d σ = d τ := by
    intro σ τ h; obtain ⟨π, hπ0, hπσ⟩ := exists_permConfig_eq_of_toLoadMatrix_eq h
    have h1 := glauberMatrix_pow_permConfig (Q := Q) (n := n) (κ := κ) π t σ₀ σ
    have h2 := gibbsDist_permConfig (Q := Q) (n := n) (κ := κ) π σ
    rw [hπ0, hπσ] at h1; rw [hπσ] at h2; dsimp only [d]; rw [h1, h2]
  have hfib : ∀ M : LoadMatrixSpace σ₀,
      ∑ σ ∈ Finset.univ.filter (fun σ : ConfigSpace Q n κ ↦ toLoadMatrix σ₀ σ = M), |d σ| =
        |(∑ σ ∈ Finset.univ.filter (fun σ : ConfigSpace Q n κ ↦ toLoadMatrix σ₀ σ = M),
            ((glauberMatrix Q n κ) ^ t) σ₀ σ) - loadMatrixStationaryDist σ₀ M| := fun M ↦ by
    let F := Finset.univ.filter (fun σ : ConfigSpace Q n κ ↦ toLoadMatrix σ₀ σ = M)
    rw [loadMatrixStationaryDist_def, ← Finset.sum_sub_distrib]
    change ∑ σ ∈ F, |d σ| = |∑ σ ∈ F, d σ|
    rcases F.eq_empty_or_nonempty with hemp | ⟨σ₁, hσ₁⟩
    · simp [hemp]
    · have hEq : ∀ σ ∈ F, d σ = d σ₁ := fun σ hσ ↦
        hconst ((Finset.mem_filter.mp hσ).2.trans (Finset.mem_filter.mp hσ₁).2.symm)
      rw [Finset.sum_congr rfl fun σ hσ ↦ congrArg abs (hEq σ hσ), Finset.sum_congr rfl hEq,
        Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul, abs_mul]
      congr 1; exact (abs_of_nonneg (Nat.cast_nonneg F.card)).symm
  rw [tvDistVec_apply, tvDistVec_apply]; congr 1
  exact (Finset.sum_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _) _).symm.trans
    (Finset.sum_congr rfl fun M _ ↦ hfib M)

/-! ### 2. Burning-In and Typical-Set Stability on Configuration Space (`Lem:burning-in`) -/

private lemma measurable_path_toLoad (Q n κ : ℕ) :
    Measurable (fun (ω : ℕ → ConfigSpace Q n κ) (t : ℕ) ↦ toLoad (ω t)) :=
  measurable_pi_iff.mpr fun t ↦ (Measurable.of_discrete (f := toLoad)).comp (measurable_pi_apply t)

/-- Preimage of a measurable load-path event under `toLoad` has the same `Measure.real` under
`glauberChainLaw` as under `loadChainLaw`. -/
lemma glauberChainLaw_real_preimage_toLoad {Q n κ : ℕ}
    (ν : Measure (ConfigSpace Q n κ)) [IsFiniteMeasure ν]
    {A : Set (ℕ → LoadSpace Q n κ)} (hA : MeasurableSet A) :
    (glauberChainLaw Q n κ ν).real ((fun ω t ↦ toLoad (ω t)) ⁻¹' A) =
      (loadChainLaw Q n κ (ν.map toLoad)).real A := by
  rw [Measure.real, Measure.real, ← Measure.map_apply (measurable_path_toLoad Q n κ) hA,
    glauberChainLaw_map_toLoad]

/-- Expectation of a load observable at time `t` under `glauberChainLaw` equals its expectation
under the pushed-forward `loadChainLaw`. -/
lemma integral_comp_toLoad_glauberChainLaw {Q n κ : ℕ}
    (ν : Measure (ConfigSpace Q n κ)) [IsFiniteMeasure ν]
    (t : ℕ) (f : LoadSpace Q n κ → ℝ) :
    ∫ ω, f (toLoad (ω t)) ∂(glauberChainLaw Q n κ ν) =
      ∫ η, f (η t) ∂(loadChainLaw Q n κ (ν.map toLoad)) := by
  have hf : Measurable (fun η : ℕ → LoadSpace Q n κ ↦ f (η t)) :=
    (Measurable.of_discrete (f := f)).comp (measurable_pi_apply t)
  rw [← glauberChainLaw_map_toLoad,
    integral_map (measurable_path_toLoad Q n κ).aemeasurable hf.aestronglyMeasurable]

/-- Burning-in bound (`\label{Lem:burning-in}`, part 1): from an arbitrary initial configuration
$\sigma_\ast \in \mathcal{S}_n$, after $\lceil \alpha N \rceil$ steps with
$\alpha \ge \alpha_\delta$, the chain lies in $\mathcal{S}(\delta)$ except with probability
at most $e^{-c_\delta N}$. -/
theorem configGoodSet_burningIn_bound {Q : ℕ} {ρ δ : ℝ} (hQ : 2 ≤ Q)
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hδ : 0 < δ) :
    ∃ c_δ > 0, ∃ α_δ > 0, ∃ N_δ : ℕ, ∀ α : ℝ, α_δ ≤ α → ∀ κ : ℕ, N_δ ≤ κ * Q →
      let N : ℕ := κ * Q; let n : ℕ := ⌊ρ * (N : ℝ)⌋₊
      ∀ (σ_star : ConfigSpace Q n κ),
        (glauberChainLaw Q n κ (Measure.dirac σ_star)).real
          {ω | ω ⌈α * (N : ℝ)⌉₊ ∉ configGoodSet Q n κ ρ δ} ≤ Real.exp (-c_δ * (N : ℝ)) := by
  obtain ⟨c_δ, hc_δ, α_δ, hα_δ, N_δ, hburn⟩ := loadGoodSet_burningIn_bound hQ hρ0 hρ1 hδ
  refine ⟨c_δ, hc_δ, α_δ, hα_δ, N_δ, fun α hα κ hN ↦ ?_⟩
  intro N n σ_star; let t : ℕ := ⌈α * (N : ℝ)⌉₊
  have hA : MeasurableSet {η : ℕ → LoadSpace Q n κ | η t ∉ loadGoodSet Q n κ ρ δ} :=
    measurableSet_eval_mem t (loadGoodSet Q n κ ρ δ)ᶜ
  have hset : {ω : ℕ → ConfigSpace Q n κ | ω t ∉ configGoodSet Q n κ ρ δ} =
      (fun ω s ↦ toLoad (ω s)) ⁻¹' {η | η t ∉ loadGoodSet Q n κ ρ δ} := by
    ext ω; simp [mem_configGoodSet_iff, mem_loadGoodSet_iff]
  rw [hset, glauberChainLaw_real_preimage_toLoad (Measure.dirac σ_star) hA,
    Measure.map_dirac' Measurable.of_discrete σ_star]
  exact hburn α hα κ hN (toLoad σ_star)

/-- Typical-set stability on configuration space (`\label{Lem:burning-in}`, part 2, $N$-form). -/
theorem configGoodSet_stay_bound {Q : ℕ} {ρ δ : ℝ} (hQ : 2 ≤ Q)
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hδ : 0 < δ) :
    ∃ c_δ > 0, ∃ N_δ : ℕ, ∀ κ : ℕ, N_δ ≤ κ * Q →
      let N : ℕ := κ * Q; let n : ℕ := ⌊ρ * (N : ℝ)⌋₊
      ∀ σ_star ∈ configGoodSet Q n κ ρ δ,
        (glauberChainLaw Q n κ (Measure.dirac σ_star)).real
          (⋃ t ≤ N ^ 2, {ω | ω t ∉ configGoodSet Q n κ ρ (2 * δ)}) ≤
            Real.exp (-c_δ * (N : ℝ)) := by
  obtain ⟨c_δ, hc_δ, N_δ, hstay⟩ := loadGoodSet_stay_bound hQ hρ0 hρ1 hδ
  refine ⟨c_δ, hc_δ, N_δ, fun κ hN ↦ ?_⟩; intro N n σ_star hσ
  let A : Set (ℕ → LoadSpace Q n κ) := ⋃ t ≤ N ^ 2, {η | η t ∉ loadGoodSet Q n κ ρ (2 * δ)}
  have hA : MeasurableSet A := by
    rw [show A = ⋃ t ∈ Finset.Iic (N ^ 2), {η | η t ∉ loadGoodSet Q n κ ρ (2 * δ)} by
      ext η; simp [A]]
    exact Finset.measurableSet_biUnion _ fun t _ ↦
      measurableSet_eval_mem t (loadGoodSet Q n κ ρ (2 * δ))ᶜ
  have hset : (⋃ t ≤ N ^ 2, {ω : ℕ → ConfigSpace Q n κ | ω t ∉ configGoodSet Q n κ ρ (2 * δ)}) =
      (fun ω s ↦ toLoad (ω s)) ⁻¹' A := by
    ext ω; simp [A, mem_configGoodSet_iff, mem_loadGoodSet_iff]
  rw [hset, glauberChainLaw_real_preimage_toLoad (Measure.dirac σ_star) hA,
    Measure.map_dirac' Measurable.of_discrete σ_star]
  exact hstay κ hN (toLoad σ_star) (mem_loadGoodSet_iff.mpr (mem_configGoodSet_iff.mp hσ))

/-- Typical-set stability on configuration space (`\label{Lem:burning-in}`, part 2, $n$-form). -/
theorem configGoodSet_stay_bound_n {Q : ℕ} {ρ δ : ℝ} (hQ : 2 ≤ Q)
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hδ : 0 < δ) :
    ∃ c_δ > 0, ∃ n_δ : ℕ, ∀ κ : ℕ,
      let n : ℕ := ⌊ρ * ((κ * Q : ℕ) : ℝ)⌋₊
      n_δ ≤ n →
        ∀ σ_star ∈ configGoodSet Q n κ ρ δ,
          (glauberChainLaw Q n κ (Measure.dirac σ_star)).real
            (⋃ t ≤ n ^ 2, {ω | ω t ∉ configGoodSet Q n κ ρ (2 * δ)}) ≤
              Real.exp (-c_δ * (n : ℝ)) := by
  obtain ⟨c_δ, hc_δ, N_δ, hstay⟩ := configGoodSet_stay_bound hQ hρ0 hρ1 hδ
  refine ⟨c_δ, hc_δ, N_δ, fun κ ↦ ?_⟩; intro n hn σ_star hσ; let N : ℕ := κ * Q
  have hn_le : n ≤ N := Nat.floor_le_of_le
    ((mul_le_mul_of_nonneg_right hρ1.le (Nat.cast_nonneg N)).trans_eq (one_mul _))
  have hsub : (⋃ t ≤ n ^ 2, {ω : ℕ → ConfigSpace Q n κ | ω t ∉ configGoodSet Q n κ ρ (2 * δ)}) ⊆
      ⋃ t ≤ N ^ 2, {ω : ℕ → ConfigSpace Q n κ | ω t ∉ configGoodSet Q n κ ρ (2 * δ)} := by
    intro ω hω; simp only [Set.mem_iUnion, Set.mem_ofPred_eq] at hω ⊢
    obtain ⟨t, ht, hbad⟩ := hω; exact ⟨t, ht.trans (Nat.pow_le_pow_left hn_le 2), hbad⟩
  refine (measureReal_mono hsub).trans ((hstay κ (hn.trans hn_le) σ_star hσ).trans ?_)
  exact Real.exp_le_exp.mpr (by nlinarith [show (n : ℝ) ≤ (N : ℝ) from Nat.cast_le.mpr hn_le])

/-! ### 3. Load-Matrix Drift Equations (`Eq:load_matrix`, `Eq:load_matrix_eq`, `Eq:Delta_matrix`) -/

private lemma update_eq_of_adj_config {Q n : ℕ} (σ τ : Fin n → Fin Q) (i : Fin n)
    (hadj : ∀ j : Fin n, j ≠ i → σ j = τ j) : Function.update σ i (τ i) = τ := by
  ext j; by_cases hji : j = i <;> simp [hji, hadj]

private lemma exists_updateConfig_of_glauberMatrix_pos {Q n κ : ℕ} {σ σ' : ConfigSpace Q n κ}
    (hpos : 0 < glauberMatrix Q n κ σ σ') :
    σ = σ' ∨ ∃ (i : Fin n) (w : Fin Q) (hcap : loadCount σ.1 w < κ),
      w ≠ σ.1 i ∧ σ' = updateConfig σ i w (Or.inr hcap) := by
  by_cases hEq : σ = σ'
  · exact Or.inl hEq
  · right
    obtain ⟨i, hadj⟩ : ∃ i : Fin n, ∀ j : Fin n, j ≠ i → σ.1 j = σ'.1 j := by
      by_contra hnot; linarith [glauberMatrix_apply_of_not_adj hEq hnot]
    have hwi : σ'.1 i ≠ σ.1 i := fun heq ↦ hEq (ConfigSpace.ext (funext fun j ↦
      if hji : j = i then hji ▸ heq.symm else hadj j hji))
    have hupd := update_eq_of_adj_config σ.1 σ'.1 i hadj
    have hcap : loadCount σ.1 (σ'.1 i) < κ := by
      have h1 := loadCount_update_target σ.1 i hwi; rw [hupd] at h1; have := σ'.2 (σ'.1 i); omega
    exact ⟨i, σ'.1 i, hcap, hwi, ConfigSpace.ext hupd.symm⟩

private lemma sum_sub_loadCount_eq {Q n κ : ℕ} (σ : ConfigSpace Q n κ) :
    ∑ w : Fin Q, (κ - loadCount σ.1 w) = κ * Q - n := by
  have hadd : (∑ w : Fin Q, (κ - loadCount σ.1 w)) + ∑ w : Fin Q, loadCount σ.1 w = κ * Q := by
    rw [← Finset.sum_add_distrib, Finset.sum_congr rfl fun w _ ↦ Nat.sub_add_cancel (σ.2 w)]
    simp [Nat.mul_comm]
  rw [sum_loadCount σ.1] at hadd; omega

private lemma sum_glauberMatrix_adj_eq {Q n κ : ℕ} (hn : 0 < n) (σ : ConfigSpace Q n κ)
    (f : ConfigSpace Q n κ → ℝ) (hfσ : f σ = 0) (g : Fin n → Fin Q → ℝ)
    (hg : ∀ (i : Fin n) (w : Fin Q) (hcap : loadCount σ.1 w < κ),
      w ≠ σ.1 i → f (updateConfig σ i w (Or.inr hcap)) = g i w)
    (hg_diag : ∀ i : Fin n, g i (σ.1 i) = 0) :
    ∑ σ' : ConfigSpace Q n κ, glauberMatrix Q n κ σ σ' * f σ' =
      ∑ i : Fin n, ∑ w : Fin Q,
        (((κ - loadCount σ.1 w : ℕ) : ℝ) / ((n : ℝ) * (1 + ((κ * Q - n : ℕ) : ℝ)))) * g i w := by
  classical
  let D : ℝ := 1 + ((κ * Q - n : ℕ) : ℝ)
  have hden : 1 + (κ * Q : ℝ) - (n : ℝ) = D := by
    dsimp only [D]; rw [Nat.cast_sub (le_mul_of_configSpace σ)]; push_cast; ring
  let S_adj := (Finset.univ : Finset (ConfigSpace Q n κ)).filter fun σ' ↦
    σ' ≠ σ ∧ ∃ i : Fin n, ∀ j : Fin n, j ≠ i → σ.1 j = σ'.1 j
  let P_pairs := (Finset.univ : Finset (Fin n × Fin Q)).filter fun p ↦
    p.2 ≠ σ.1 p.1 ∧ loadCount σ.1 p.2 < κ
  have hsub : ∑ σ' : ConfigSpace Q n κ, glauberMatrix Q n κ σ σ' * f σ' =
      ∑ σ' ∈ S_adj, glauberMatrix Q n κ σ σ' * f σ' := by
    symm; refine Finset.sum_subset (Finset.subset_univ _) fun σ' _ hnot ↦ ?_
    by_cases hEq : σ' = σ
    · subst hEq; simp [hfσ]
    · rw [glauberMatrix_apply_of_not_adj (Ne.symm hEq)
        (fun hex ↦ hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hEq, hex⟩)), zero_mul]
  have hbij : ∑ σ' ∈ S_adj, glauberMatrix Q n κ σ σ' * f σ' =
      ∑ p ∈ P_pairs, (((κ - loadCount σ.1 p.2 : ℕ) : ℝ) / ((n : ℝ) * D)) * g p.1 p.2 := by
    symm
    refine Finset.sum_bij (fun p hp ↦ updateConfig σ p.1 p.2 (Or.inr (Finset.mem_filter.mp hp).2.2))
      (fun p hp ↦ ?_) (fun p₁ hp₁ p₂ _ heq ↦ ?_) (fun σ' hσ' ↦ ?_) (fun p hp ↦ ?_)
    · have hne : updateConfig σ p.1 p.2 (Or.inr (Finset.mem_filter.mp hp).2.2) ≠ σ := fun heq ↦ by
        have hv := congrFun (congrArg Subtype.val heq) p.1
        simp only [updateConfig_val, Function.update_self] at hv
        exact (Finset.mem_filter.mp hp).2.1 hv
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne, p.1, fun j hji ↦ by
        simp [updateConfig_val, Function.update_of_ne hji]⟩
    · have hi : p₁.1 = p₂.1 := by
        by_contra hne_i; have hv := congrFun (congrArg Subtype.val heq) p₁.1
        simp only [updateConfig_val, Function.update_self, Function.update_of_ne hne_i] at hv
        exact (Finset.mem_filter.mp hp₁).2.1 hv
      have hw : p₁.2 = p₂.2 := by
        have hv := congrFun (congrArg Subtype.val heq) p₁.1
        simp only [updateConfig_val, Function.update_self, hi] at hv; exact hv
      exact Prod.ext hi hw
    · obtain ⟨hne, i, hadj⟩ := (Finset.mem_filter.mp hσ').2
      have hwi : σ'.1 i ≠ σ.1 i := fun heq ↦ hne (ConfigSpace.ext (funext fun j ↦
        if hji : j = i then hji ▸ heq else (hadj j hji).symm))
      have hupd := update_eq_of_adj_config σ.1 σ'.1 i hadj
      have hcap : loadCount σ.1 (σ'.1 i) < κ := by
        have h1 := loadCount_update_target σ.1 i hwi; rw [hupd] at h1; have := σ'.2 (σ'.1 i); omega
      exact ⟨(i, σ'.1 i), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwi, hcap⟩,
        ConfigSpace.ext hupd⟩
    · obtain ⟨hp_ne, hcap⟩ := (Finset.mem_filter.mp hp).2
      have hne : σ ≠ updateConfig σ p.1 p.2 (Or.inr hcap) := fun heq ↦ by
        have hv := congrFun (congrArg Subtype.val heq) p.1
        simp only [updateConfig_val, Function.update_self] at hv; exact hp_ne hv.symm
      rw [glauberMatrix_apply_of_ne hn hne p.1 (fun j hji ↦ by
        simp [updateConfig_val, Function.update_of_ne hji]),
        updateConfig_val, Function.update_self, hden, hg p.1 p.2 hcap hp_ne]
  have hfull : ∑ p ∈ P_pairs, (((κ - loadCount σ.1 p.2 : ℕ) : ℝ) / ((n : ℝ) * D)) * g p.1 p.2 =
      ∑ p : Fin n × Fin Q, (((κ - loadCount σ.1 p.2 : ℕ) : ℝ) / ((n : ℝ) * D)) * g p.1 p.2 :=
    Finset.sum_subset (Finset.subset_univ _) fun p _ hnot ↦ by
      have hcond : ¬ (p.2 ≠ σ.1 p.1 ∧ loadCount σ.1 p.2 < κ) :=
        fun h ↦ hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      by_cases hw : p.2 = σ.1 p.1
      · rw [hw, hg_diag p.1, mul_zero]
      · push Not at hcond; rw [Nat.sub_eq_zero_of_le (hcond hw), Nat.cast_zero, zero_div, zero_mul]
  rw [hsub, hbij, hfull, Fintype.sum_prod_type]

/-- Exact one-step conditional drift identity for the load matrix entries
$\xi_{u,v}^{\sigma_0}(\sigma)$. -/
theorem loadMatrixCount_one_step_mean {Q n κ : ℕ} (hn : 0 < n)
    (σ₀ σ : ConfigSpace Q n κ) (u v : Fin Q) :
    ∑ σ' : ConfigSpace Q n κ,
        glauberMatrix Q n κ σ σ' *
          ((loadMatrixCount σ₀ σ' u v : ℝ) - (loadMatrixCount σ₀ σ u v : ℝ)) =
      ((loadCount σ₀.1 u : ℝ) / (n : ℝ)) *
        (((κ - loadCount σ.1 v : ℕ) : ℝ) / (1 + ((κ * Q - n : ℕ) : ℝ))) -
      ((loadMatrixCount σ₀ σ u v : ℝ) / (n : ℝ)) *
        (((κ * Q - n : ℕ) : ℝ) / (1 + ((κ * Q - n : ℕ) : ℝ))) := by
  classical
  let D : ℝ := 1 + ((κ * Q - n : ℕ) : ℝ)
  let g : Fin n → Fin Q → ℝ := fun i w ↦
    (if σ₀.1 i = u ∧ w = v then (1 : ℝ) else 0) - (if σ₀.1 i = u ∧ σ.1 i = v then (1 : ℝ) else 0)
  rw [sum_glauberMatrix_adj_eq hn σ _ (sub_self _) g
    (fun i w hcap _ ↦ loadMatrixCount_updateConfig σ₀ σ i w (Or.inr hcap) u v) (fun _ ↦ sub_self _)]
  simp_rw [g, mul_sub, Finset.sum_sub_distrib]; congr 1
  · have hinner : ∀ i : Fin n,
        ∑ w : Fin Q, (((κ - loadCount σ.1 w : ℕ) : ℝ) / ((n : ℝ) * D)) *
            (if σ₀.1 i = u ∧ w = v then (1 : ℝ) else 0) =
          (if σ₀.1 i = u then (1 : ℝ) else 0) *
            (((κ - loadCount σ.1 v : ℕ) : ℝ) / ((n : ℝ) * D)) := fun i ↦ by
      rw [Finset.sum_eq_single v]
      · split_ifs <;> simp_all
      · intro w _ hwv; rw [ite_eq_right (fun h ↦ hwv h.2), mul_zero]
      · intro hv; exact absurd (Finset.mem_univ v) hv
    rw [Finset.sum_congr rfl fun i _ ↦ hinner i, ← Finset.sum_mul, sum_ite_one_zero]
    change ((Finset.univ.filter (fun i : Fin n ↦ σ₀.1 i = u)).card : ℝ) *
      (((κ - loadCount σ.1 v : ℕ) : ℝ) / ((n : ℝ) * D)) = _
    rw [← loadCount_apply]; dsimp only [D]; rw [div_mul_eq_div_div]; ring
  · have hsum_w : (∑ w : Fin Q, ((κ - loadCount σ.1 w : ℕ) : ℝ) / ((n : ℝ) * D)) =
        ((κ * Q - n : ℕ) : ℝ) / ((n : ℝ) * D) := by
      rw [← Finset.sum_div]; congr 1; exact_mod_cast sum_sub_loadCount_eq σ
    rw [Finset.sum_congr rfl fun i _ ↦ by rw [← Finset.sum_mul, hsum_w],
      ← Finset.mul_sum, sum_ite_one_zero]
    change (((κ * Q - n : ℕ) : ℝ) / ((n : ℝ) * D)) *
      ((Finset.univ.filter (fun i : Fin n ↦ σ₀.1 i = u ∧ σ.1 i = v)).card : ℝ) = _
    rw [← loadMatrixCount_def]; dsimp only [D]; rw [div_mul_eq_div_div]; ring

/-- Every positive-probability one-step transition of `glauberMatrix` changes each load-matrix
entry by at most $1$. -/
theorem loadMatrixCount_step_abs_le_one {Q n κ : ℕ} {σ₀ σ σ' : ConfigSpace Q n κ}
    (hpos : 0 < glauberMatrix Q n κ σ σ') (u v : Fin Q) :
    |(loadMatrixCount σ₀ σ' u v : ℝ) - (loadMatrixCount σ₀ σ u v : ℝ)| ≤ 1 := by
  rcases exists_updateConfig_of_glauberMatrix_pos hpos with rfl | ⟨i, w, hcap, _, rfl⟩
  · simp
  · rw [loadMatrixCount_updateConfig]; split_ifs <;> norm_num

/-- Under `glauberChainLaw`, every transition $\omega(t) \to \omega(t + 1)$ almost surely has
strictly positive probability under `glauberMatrix`. -/
theorem glauber_step_ae_pos {Q n κ : ℕ} (ν : Measure (ConfigSpace Q n κ)) [IsFiniteMeasure ν]
    (t : ℕ) :
    ∀ᵐ ω ∂(glauberChainLaw Q n κ ν), 0 < glauberMatrix Q n κ (ω t) (ω (t + 1)) := by
  classical
  let μ := glauberChainLaw Q n κ ν; have : IsFiniteMeasure μ := isFiniteMeasure_glauberChainLaw ν
  let zf : ConfigSpace Q n κ → ConfigSpace Q n κ → ℝ :=
    fun σ σ' ↦ if glauberMatrix Q n κ σ σ' = 0 then 1 else 0
  have hae0 : μ[fun ω ↦ zf (ω t) (ω (t + 1)) | Filtration.piLE t] =ᵐ[μ] fun _ ↦ (0 : ℝ) := by
    filter_upwards [condExp_pair_glauberChainLaw ν t zf] with ω hω
    rw [hω]; exact Finset.sum_eq_zero fun σ' _ ↦ by dsimp only [zf]; split_ifs with h0 <;> simp [h0]
  have hzero : ∀ᵐ ω ∂μ, zf (ω t) (ω (t + 1)) = 0 :=
    (integral_eq_zero_iff_of_nonneg (fun ω ↦ by dsimp only [zf]; split_ifs <;> norm_num)
      (integrable_pair_glauberChainLaw ν t zf)).mp
      (by rw [← integral_condExp (Filtration.piLE.le t), integral_congr_ae hae0, integral_zero])
  filter_upwards [hzero] with ω hω
  exact lt_of_le_of_ne ((isStochasticMatrix_glauberMatrix Q n κ).nonneg _ _) fun h0 ↦ by
    simp [zf, h0.symm] at hω

/-- Row-sum lower bound: if $0 < \delta < \rho / (2 Q)$ and
$\sigma_0 \in \mathcal{S}(\delta)$ at $n = \lfloor \rho N \rfloor$, then every resource $u$ has
strictly more than $\frac{\rho}{2 Q} N \ge \frac{n}{2 Q}$ players in $\sigma_0$. -/
theorem loadCount_gt_of_mem_configGoodSet {Q κ : ℕ} {ρ δ : ℝ} (hQ : 0 < Q)
    (hρ0 : 0 < ρ) (hδlt : δ < ρ / (2 * (Q : ℝ)))
    {σ₀ : ConfigSpace Q ⌊ρ * ((κ * Q : ℕ) : ℝ)⌋₊ κ}
    (hσ₀ : σ₀ ∈ configGoodSet Q ⌊ρ * ((κ * Q : ℕ) : ℝ)⌋₊ κ ρ δ) (hκ : 0 < κ) (u : Fin Q) :
    (ρ / (2 * (Q : ℝ))) * ((κ * Q : ℕ) : ℝ) < (loadCount σ₀.1 u : ℝ) ∧
      ((⌊ρ * ((κ * Q : ℕ) : ℝ)⌋₊ : ℕ) : ℝ) / (2 * (Q : ℝ)) < (loadCount σ₀.1 u : ℝ) ∧
      0 < loadCount σ₀.1 u := by
  let N : ℕ := κ * Q; let n : ℕ := ⌊ρ * (N : ℝ)⌋₊
  have hNpos : (0 : ℝ) < (N : ℝ) := by dsimp only [N]; positivity
  have hcomp : |loadDelta Q n κ ρ (toLoad σ₀) u| ≤ δ := by
    have h := PiLp.norm_apply_le (loadDelta Q n κ ρ (toLoad σ₀)) u
    rw [Real.norm_eq_abs] at h; exact h.trans (mem_configGoodSet_iff.mp hσ₀)
  rw [loadDelta_apply, toLoad_apply, abs_le] at hcomp
  have h1 : (ρ / (2 * (Q : ℝ))) * (N : ℝ) < (loadCount σ₀.1 u : ℝ) :=
    (lt_div_iff₀ hNpos).mp (by linarith [hcomp.1, hδlt,
      show ρ / (Q : ℝ) - ρ / (2 * (Q : ℝ)) = ρ / (2 * (Q : ℝ)) by ring])
  have h2 : (n : ℝ) / (2 * (Q : ℝ)) < (loadCount σ₀.1 u : ℝ) :=
    (div_le_div_of_nonneg_right (Nat.floor_le (by positivity)) (by positivity)).trans_lt
      (by rwa [show (ρ * (N : ℝ)) / (2 * (Q : ℝ)) = (ρ / (2 * (Q : ℝ))) * (N : ℝ) by ring])
  exact ⟨h1, h2, Nat.cast_pos.mp (lt_trans (by positivity) h1)⟩

private lemma inv_loadCount_le {Q κ : ℕ} {ρ δ : ℝ} (hQ : 0 < Q) (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hδlt : δ < ρ / (2 * (Q : ℝ))) (hn : 0 < ⌊ρ * ((κ * Q : ℕ) : ℝ)⌋₊)
    {σ₀ : ConfigSpace Q ⌊ρ * ((κ * Q : ℕ) : ℝ)⌋₊ κ}
    (hσ₀ : σ₀ ∈ configGoodSet Q ⌊ρ * ((κ * Q : ℕ) : ℝ)⌋₊ κ ρ δ) (u : Fin Q) :
    0 < loadCount σ₀.1 u ∧
      1 / (loadCount σ₀.1 u : ℝ) ≤ 2 * (Q : ℝ) / (⌊ρ * ((κ * Q : ℕ) : ℝ)⌋₊ : ℝ) := by
  obtain ⟨_, hκ, _, _, _⟩ := floor_pos_params hρ0 hρ1 hn
  obtain ⟨_, hu_gt, hu_pos⟩ := loadCount_gt_of_mem_configGoodSet hQ hρ0 hδlt hσ₀ hκ u
  refine ⟨hu_pos, ?_⟩
  rw [div_le_div_iff₀ (Nat.cast_pos.mpr hu_pos) (Nat.cast_pos.mpr hn), one_mul]
  linarith [(div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * (Q : ℝ))).mp hu_gt]

private lemma sum_normLoadMatrix_eq_one {Q n κ : ℕ} {σ₀ : ConfigSpace Q n κ}
    (σ : ConfigSpace Q n κ) (u : Fin Q) (hu : 0 < loadCount σ₀.1 u) :
    ∑ v : Fin Q, normLoadMatrix σ₀ σ u v = 1 := by
  simp_rw [normLoadMatrix_def, ← Finset.sum_div]
  rw [show (∑ v : Fin Q, (loadMatrixCount σ₀ σ u v : ℝ)) = (loadCount σ₀.1 u : ℝ) by
    exact_mod_cast sum_loadMatrixCount_col σ₀ σ u, div_self (Nat.cast_pos.mpr hu).ne']

private lemma sum_sq_normLoadMatrix_le_one {Q n κ : ℕ} {σ₀ : ConfigSpace Q n κ}
    (σ : ConfigSpace Q n κ) (u : Fin Q) (hu : 0 < loadCount σ₀.1 u) :
    ∑ v : Fin Q, (normLoadMatrix σ₀ σ u v) ^ 2 ≤ 1 :=
  (Finset.sum_le_sum fun v _ ↦ by
    have hnn : 0 ≤ normLoadMatrix σ₀ σ u v := by rw [normLoadMatrix_def]; positivity
    have hle1 : normLoadMatrix σ₀ σ u v ≤ 1 := by
      rw [normLoadMatrix_def, div_le_one (Nat.cast_pos.mpr hu)]
      exact_mod_cast loadMatrixCount_le_loadCount_left σ₀ σ u v
    nlinarith).trans_eq (sum_normLoadMatrix_eq_one σ u hu)

/-- Sharp norm bound for `loadMatrixDelta`: whenever row $u$ of $\sigma_0$ is nonempty,
$\|\mathbf{\Delta}_u^{\sigma_0}(\sigma)\|^2 \le 1 - 1 / Q$. -/
theorem norm_loadMatrixDelta_sq_le_one_sub_inv {Q n κ : ℕ} (hQ : 0 < Q)
    {σ₀ : ConfigSpace Q n κ} (σ : ConfigSpace Q n κ) (u : Fin Q) (hu : 0 < loadCount σ₀.1 u) :
    ‖loadMatrixDelta σ₀ σ u‖ ^ 2 ≤ 1 - 1 / (Q : ℝ) := by
  have hQr : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr hQ
  rw [norm_loadMatrixDelta_sq_eq]
  have hexp : ∑ v : Fin Q, (normLoadMatrix σ₀ σ u v - 1 / (Q : ℝ)) ^ 2 =
      (∑ v : Fin Q, (normLoadMatrix σ₀ σ u v) ^ 2) - 1 / (Q : ℝ) := by
    simp_rw [show ∀ x : ℝ, (x - 1 / (Q : ℝ)) ^ 2 = x ^ 2 - (2 / (Q : ℝ)) * x + 1 / (Q : ℝ) ^ 2
      from fun _ ↦ by ring, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      sum_normLoadMatrix_eq_one σ u hu, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    field_simp [hQr.ne']; ring
  linarith [sum_sq_normLoadMatrix_le_one σ u hu]

/-- Uniform Euclidean bound $\|\mathbf{\Delta}_u^{\sigma_0}(\sigma)\| \le \sqrt{Q}/2$. -/
lemma norm_loadMatrixDelta_le_half_sqrt {Q n κ : ℕ} (hQ : 0 < Q)
    {σ₀ : ConfigSpace Q n κ} (σ : ConfigSpace Q n κ) (u : Fin Q) (hu : 0 < loadCount σ₀.1 u) :
    ‖loadMatrixDelta σ₀ σ u‖ ≤ Real.sqrt (Q : ℝ) / 2 := by
  have hQr : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr hQ
  refine norm_le_of_sq_le_sq_nonneg (by positivity)
    ((norm_loadMatrixDelta_sq_le_one_sub_inv hQ σ u hu).trans ?_)
  rw [div_pow, Real.sq_sqrt hQr.le]
  linarith [show (Q : ℝ) / 2 ^ 2 - (1 - 1 / (Q : ℝ)) = ((Q : ℝ) - 2) ^ 2 / (4 * (Q : ℝ)) by
    field_simp [hQr.ne']; ring, show 0 ≤ ((Q : ℝ) - 2) ^ 2 / (4 * (Q : ℝ)) by positivity]

/-- Deterministic one-step noise vector $\mathbf{M}_u(\sigma, \sigma')$ in the load-matrix
drift equation. -/
noncomputable def loadMatrixDeltaNoise {Q n κ : ℕ} (ρ : ℝ)
    (σ₀ σ σ' : ConfigSpace Q n κ) (u : Fin Q) : EuclideanSpace ℝ (Fin Q) :=
  loadMatrixDelta σ₀ σ' u -
    ((1 - 1 / (n : ℝ)) • loadMatrixDelta σ₀ σ u -
      (1 / ((n : ℝ) * (1 - ρ))) • loadDelta Q n κ ρ (toLoad σ))

/-- Definitional equality for `loadMatrixDeltaNoise`. -/
lemma loadMatrixDeltaNoise_def {Q n κ : ℕ} (ρ : ℝ)
    (σ₀ σ σ' : ConfigSpace Q n κ) (u : Fin Q) :
    loadMatrixDeltaNoise ρ σ₀ σ σ' u =
      loadMatrixDelta σ₀ σ' u -
        ((1 - 1 / (n : ℝ)) • loadMatrixDelta σ₀ σ u -
          (1 / ((n : ℝ) * (1 - ρ))) • loadDelta Q n κ ρ (toLoad σ)) := by rfl

private lemma loadMatrixDeltaNoise_apply {Q n κ : ℕ} {ρ : ℝ} (hQ : 0 < Q) (hκ : 0 < κ)
    (hn : 0 < n) (hρ1 : ρ < 1) {σ₀ : ConfigSpace Q n κ} (σ σ' : ConfigSpace Q n κ) (u : Fin Q)
    (hu : 0 < loadCount σ₀.1 u) (v : Fin Q) :
    loadMatrixDeltaNoise ρ σ₀ σ σ' u v =
      ((loadMatrixCount σ₀ σ' u v : ℝ) - (loadMatrixCount σ₀ σ u v : ℝ)) / (loadCount σ₀.1 u : ℝ) +
        (normLoadMatrix σ₀ σ u v / (n : ℝ) -
          ((κ - loadCount σ.1 v : ℕ) : ℝ) / ((n : ℝ) * (1 - ρ) * ((κ * Q : ℕ) : ℝ))) := by
  have hQr : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr hQ; have h1mρ : 0 < 1 - ρ := sub_pos.mpr hρ1
  have hn_r : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hN_r : (0 : ℝ) < ((κ * Q : ℕ) : ℝ) := by positivity
  have hu_r : (0 : ℝ) < (loadCount σ₀.1 u : ℝ) := Nat.cast_pos.mpr hu
  rw [loadMatrixDeltaNoise_def, PiLp.sub_apply, PiLp.sub_apply, PiLp.smul_apply, PiLp.smul_apply,
    smul_eq_mul, smul_eq_mul, loadMatrixDelta_apply, loadMatrixDelta_apply, loadDelta_apply,
    toLoad_apply, normLoadMatrix_def, normLoadMatrix_def, Nat.cast_sub (σ.2 v),
    show (κ : ℝ) = ((κ * Q : ℕ) : ℝ) / (Q : ℝ) by push_cast; rw [mul_div_cancel_right₀ _ hQr.ne']]
  field_simp [hu_r.ne', hQr.ne', hn_r.ne', h1mρ.ne', hN_r.ne']; ring

private lemma sum_sq_updateConfig_indicator_le {Q n κ : ℕ} (σ₀ σ : ConfigSpace Q n κ)
    (u : Fin Q) (i : Fin n) (w : Fin Q) :
    ∑ v : Fin Q, ((if σ₀.1 i = u ∧ w = v then (1 : ℝ) else 0) -
        (if σ₀.1 i = u ∧ σ.1 i = v then (1 : ℝ) else 0)) ^ 2 ≤
      2 * (if σ₀.1 i = u then (1 : ℝ) else 0) := by
  have hsingle : ∀ a : Fin Q, (∑ v : Fin Q, if σ₀.1 i = u ∧ a = v then (1 : ℝ) else 0) =
      if σ₀.1 i = u then (1 : ℝ) else 0 := fun a ↦ by
    rw [Finset.sum_eq_single a]
    · split_ifs <;> simp_all
    · intro v _ hva; exact ite_eq_right fun h ↦ hva h.2.symm
    · intro ha; exact absurd (Finset.mem_univ a) ha
  calc _ ≤ (∑ v : Fin Q, if σ₀.1 i = u ∧ w = v then (1 : ℝ) else 0) +
          (∑ v : Fin Q, if σ₀.1 i = u ∧ σ.1 i = v then (1 : ℝ) else 0) :=
        (Finset.sum_le_sum fun v _ ↦ by split_ifs <;> norm_num).trans_eq Finset.sum_add_distrib
    _ = 2 * (if σ₀.1 i = u then (1 : ℝ) else 0) := by rw [hsingle w, hsingle (σ.1 i)]; ring

private lemma loadMatrixDeltaNoise_drift_vec_norm_le {Q n κ : ℕ} {ρ : ℝ} (hQ : 0 < Q) (hκ : 0 < κ)
    (hn : 0 < n) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) {σ₀ : ConfigSpace Q n κ} (σ : ConfigSpace Q n κ)
    (u : Fin Q) (hu : 0 < loadCount σ₀.1 u) :
    ‖((EuclideanSpace.equiv (Fin Q) ℝ).symm fun v ↦
        normLoadMatrix σ₀ σ u v / (n : ℝ) -
          ((κ - loadCount σ.1 v : ℕ) : ℝ) / ((n : ℝ) * (1 - ρ) * ((κ * Q : ℕ) : ℝ)))‖ ≤
      2 / ((1 - ρ) * (n : ℝ)) := by
  have hQr : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr hQ; have hQ1 : (1 : ℝ) ≤ (Q : ℝ) := by
    exact_mod_cast hQ
  have h1mρ : 0 < 1 - ρ := sub_pos.mpr hρ1; have hn_r : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  let va : EuclideanSpace ℝ (Fin Q) :=
    (EuclideanSpace.equiv (Fin Q) ℝ).symm fun v ↦ normLoadMatrix σ₀ σ u v / (n : ℝ)
  let vb : EuclideanSpace ℝ (Fin Q) := (EuclideanSpace.equiv (Fin Q) ℝ).symm fun v ↦
    ((κ - loadCount σ.1 v : ℕ) : ℝ) / ((n : ℝ) * (1 - ρ) * ((κ * Q : ℕ) : ℝ))
  have hva : ‖va‖ ≤ 1 / ((1 - ρ) * (n : ℝ)) := by
    refine norm_le_of_sq_le_sq_nonneg (by positivity) ?_; rw [EuclideanSpace.norm_sq_eq]
    have h1 : ∑ v : Fin Q, ‖va v‖ ^ 2 =
        (∑ v : Fin Q, (normLoadMatrix σ₀ σ u v) ^ 2) / (n : ℝ) ^ 2 := by
      rw [Finset.sum_div]; exact Finset.sum_congr rfl fun v _ ↦ by
        rw [Real.norm_eq_abs, sq_abs]; exact div_pow _ _ 2
    rw [h1, div_pow, one_pow]
    exact (div_le_div_of_nonneg_right (sum_sq_normLoadMatrix_le_one σ u hu) (sq_nonneg _)).trans
      (div_le_div_of_nonneg_left zero_le_one (by positivity)
        (by rw [mul_pow]; exact mul_le_of_le_one_left (sq_nonneg _) (by nlinarith)))
  have hvb : ‖vb‖ ≤ 1 / ((1 - ρ) * (n : ℝ)) := by
    refine norm_le_of_sq_le_sq_nonneg (by positivity) ?_; rw [EuclideanSpace.norm_sq_eq]
    have hcard := Finset.sum_le_card_nsmul (Finset.univ : Finset (Fin Q))
      (fun v ↦ ‖vb v‖ ^ 2) ((1 / ((Q : ℝ) * (1 - ρ) * (n : ℝ))) ^ 2) fun v _ ↦ by
        rw [Real.norm_eq_abs, sq_abs]
        exact pow_le_pow_left₀ (by positivity) ((div_le_div_of_nonneg_right
          (Nat.cast_le.mpr (Nat.sub_le κ _)) (by positivity)).trans_eq (by
            push_cast; field_simp [hQr.ne', hn_r.ne', h1mρ.ne', (Nat.cast_pos.mpr hκ).ne'])) 2
    simp only [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hcard
    refine hcard.trans ?_
    calc (Q : ℝ) * (1 / ((Q : ℝ) * (1 - ρ) * (n : ℝ))) ^ 2
        = 1 / ((Q : ℝ) * ((1 - ρ) * (n : ℝ)) ^ 2) := by field_simp [hQr.ne', h1mρ.ne', hn_r.ne']
      _ ≤ 1 / ((1 - ρ) * (n : ℝ)) ^ 2 :=
          div_le_div_of_nonneg_left zero_le_one (by positivity)
            (le_mul_of_one_le_left (sq_nonneg _) hQ1)
      _ = (1 / ((1 - ρ) * (n : ℝ))) ^ 2 := by rw [div_pow, one_pow]
  exact (norm_sub_le va vb).trans (by linarith [show 1 / ((1 - ρ) * (n : ℝ)) +
    1 / ((1 - ρ) * (n : ℝ)) = 2 / ((1 - ρ) * (n : ℝ)) by ring])

/-- Pointwise step-size bound on `loadMatrixDeltaNoise` along positive Glauber transitions. -/
lemma loadMatrixDeltaNoise_step_norm_le {Q κ : ℕ} {ρ δ : ℝ} (hQ : 2 ≤ Q)
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hδlt : δ < ρ / (2 * (Q : ℝ)))
    (hn : 0 < ⌊ρ * ((κ * Q : ℕ) : ℝ)⌋₊)
    {σ₀ : ConfigSpace Q ⌊ρ * ((κ * Q : ℕ) : ℝ)⌋₊ κ}
    (hσ₀ : σ₀ ∈ configGoodSet Q ⌊ρ * ((κ * Q : ℕ) : ℝ)⌋₊ κ ρ δ) (u : Fin Q)
    {σ σ' : ConfigSpace Q ⌊ρ * ((κ * Q : ℕ) : ℝ)⌋₊ κ} (hpos : 0 < glauberMatrix Q _ κ σ σ') :
    ‖loadMatrixDeltaNoise ρ σ₀ σ σ' u‖ ≤
      5 * (Q : ℝ) / ((1 - ρ) * (⌊ρ * ((κ * Q : ℕ) : ℝ)⌋₊ : ℝ)) := by
  let N : ℕ := κ * Q; let n : ℕ := ⌊ρ * (N : ℝ)⌋₊
  have hQpos : 0 < Q := lt_of_lt_of_le Nat.zero_lt_two hQ
  have hQ1 : (1 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQpos
  have h1mρ : 0 < 1 - ρ := sub_pos.mpr hρ1; have hn_r : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  obtain ⟨_, hκ, _, _, _⟩ := floor_pos_params hρ0 hρ1 hn
  obtain ⟨hu_pos, hinv_u⟩ := inv_loadCount_le hQpos hρ0 hρ1 hδlt hn hσ₀ u
  let M1 : EuclideanSpace ℝ (Fin Q) := (EuclideanSpace.equiv (Fin Q) ℝ).symm fun v ↦
    ((loadMatrixCount σ₀ σ' u v : ℝ) - (loadMatrixCount σ₀ σ u v : ℝ)) / (loadCount σ₀.1 u : ℝ)
  let M2 : EuclideanSpace ℝ (Fin Q) := (EuclideanSpace.equiv (Fin Q) ℝ).symm fun v ↦
    normLoadMatrix σ₀ σ u v / (n : ℝ) -
      ((κ - loadCount σ.1 v : ℕ) : ℝ) / ((n : ℝ) * (1 - ρ) * (N : ℝ))
  have hdec : loadMatrixDeltaNoise ρ σ₀ σ σ' u = M1 + M2 := by
    ext v; rw [PiLp.add_apply]; exact loadMatrixDeltaNoise_apply hQpos hκ hn hρ1 σ σ' u hu_pos v
  have hM1 : ‖M1‖ ≤ 3 * (Q : ℝ) / ((1 - ρ) * (n : ℝ)) := by
    have hnum : ∑ v : Fin Q,
        ((loadMatrixCount σ₀ σ' u v : ℝ) - (loadMatrixCount σ₀ σ u v : ℝ)) ^ 2 ≤ 2 := by
      rcases exists_updateConfig_of_glauberMatrix_pos hpos with rfl | ⟨i, w, hcap, _, rfl⟩
      · simp
      · calc _ = ∑ v : Fin Q, ((if σ₀.1 i = u ∧ w = v then (1 : ℝ) else 0) -
                (if σ₀.1 i = u ∧ σ.1 i = v then (1 : ℝ) else 0)) ^ 2 :=
              Finset.sum_congr rfl fun v _ ↦ by rw [loadMatrixCount_updateConfig]
          _ ≤ 2 * (if σ₀.1 i = u then (1 : ℝ) else 0) := sum_sq_updateConfig_indicator_le σ₀ σ u i w
          _ ≤ 2 := by split_ifs <;> norm_num
    refine norm_le_of_sq_le_sq_nonneg (by positivity) ?_; rw [EuclideanSpace.norm_sq_eq]
    have hsum_eq : ∑ v : Fin Q, ‖M1 v‖ ^ 2 =
        (∑ v : Fin Q, ((loadMatrixCount σ₀ σ' u v : ℝ) - (loadMatrixCount σ₀ σ u v : ℝ)) ^ 2) /
          (loadCount σ₀.1 u : ℝ) ^ 2 := by
      rw [Finset.sum_div]; exact Finset.sum_congr rfl fun v _ ↦ by
        rw [Real.norm_eq_abs, sq_abs]; exact div_pow _ _ 2
    rw [hsum_eq]
    calc _ ≤ 2 * (1 / (loadCount σ₀.1 u : ℝ)) ^ 2 := by
          rw [div_pow, one_pow, mul_one_div]; exact div_le_div_of_nonneg_right hnum (sq_nonneg _)
      _ ≤ 2 * (2 * (Q : ℝ) / (n : ℝ)) ^ 2 := by gcongr
      _ ≤ (3 * (Q : ℝ) / (n : ℝ)) ^ 2 := by
          rw [div_pow, div_pow, mul_div_assoc']; gcongr; nlinarith [sq_nonneg (Q : ℝ)]
      _ ≤ (3 * (Q : ℝ) / ((1 - ρ) * (n : ℝ))) ^ 2 := pow_le_pow_left₀ (by positivity)
          (div_le_div_of_nonneg_left (by positivity) (by positivity)
            (mul_le_of_le_one_left hn_r.le (by linarith))) 2
  have hM2 : ‖M2‖ ≤ 2 * (Q : ℝ) / ((1 - ρ) * (n : ℝ)) :=
    (loadMatrixDeltaNoise_drift_vec_norm_le hQpos hκ hn hρ0 hρ1 σ u hu_pos).trans
      (div_le_div_of_nonneg_right (by linarith) (by positivity))
  rw [hdec]
  exact (norm_add_le M1 M2).trans (by linarith [show 3 * (Q : ℝ) / ((1 - ρ) * (n : ℝ)) +
    2 * (Q : ℝ) / ((1 - ρ) * (n : ℝ)) = 5 * (Q : ℝ) / ((1 - ρ) * (n : ℝ)) by ring])

/-- One-step conditional expectation norm bound on `loadMatrixDeltaNoise`. -/
lemma loadMatrixDeltaNoise_mean_norm_le {Q κ : ℕ} {ρ δ : ℝ} (hQ : 2 ≤ Q)
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hδlt : δ < ρ / (2 * (Q : ℝ)))
    (hn : 0 < ⌊ρ * ((κ * Q : ℕ) : ℝ)⌋₊)
    {σ₀ : ConfigSpace Q ⌊ρ * ((κ * Q : ℕ) : ℝ)⌋₊ κ}
    (hσ₀ : σ₀ ∈ configGoodSet Q ⌊ρ * ((κ * Q : ℕ) : ℝ)⌋₊ κ ρ δ) (u : Fin Q)
    (σ : ConfigSpace Q ⌊ρ * ((κ * Q : ℕ) : ℝ)⌋₊ κ) :
    ‖∑ σ' : ConfigSpace Q ⌊ρ * ((κ * Q : ℕ) : ℝ)⌋₊ κ,
        glauberMatrix Q ⌊ρ * ((κ * Q : ℕ) : ℝ)⌋₊ κ σ σ' •
          loadMatrixDeltaNoise ρ σ₀ σ σ' u‖ ≤
      3 / ((1 - ρ) ^ 2 * (⌊ρ * ((κ * Q : ℕ) : ℝ)⌋₊ : ℝ) ^ 2) := by
  let N : ℕ := κ * Q; let n : ℕ := ⌊ρ * (N : ℝ)⌋₊
  have hQpos : 0 < Q := lt_of_lt_of_le Nat.zero_lt_two hQ
  have hQr : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr hQpos
  have hQ1 : (1 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQpos
  have h1mρ : 0 < 1 - ρ := sub_pos.mpr hρ1; have hn_r : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  obtain ⟨hN_pos, hκ, hn_le_N, hn_le_ρN, hn_gt_ρN⟩ := floor_pos_params hρ0 hρ1 hn
  have hN_r : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
  have hn_le_Nr : (n : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hn_le_N
  let D : ℝ := 1 + ((N - n : ℕ) : ℝ)
  have hD_eq : D = 1 + (N : ℝ) - (n : ℝ) := by dsimp only [D]; rw [Nat.cast_sub hn_le_N]; ring
  have hD_gt : (1 - ρ) * (N : ℝ) < D := by rw [hD_eq]; linarith
  have hD_pos : 0 < D := lt_trans (by positivity) hD_gt
  obtain ⟨hu_pos, _⟩ := inv_loadCount_le hQpos hρ0 hρ1 hδlt hn hσ₀ u
  have hu_r : (0 : ℝ) < (loadCount σ₀.1 u : ℝ) := Nat.cast_pos.mpr hu_pos
  have hst := isStochasticMatrix_glauberMatrix Q n κ
  let va : EuclideanSpace ℝ (Fin Q) := (EuclideanSpace.equiv (Fin Q) ℝ).symm fun v ↦
    ((κ - loadCount σ.1 v : ℕ) : ℝ) / (n : ℝ) * (1 / D - 1 / ((1 - ρ) * (N : ℝ)))
  let vb : EuclideanSpace ℝ (Fin Q) := (EuclideanSpace.equiv (Fin Q) ℝ).symm fun v ↦
    normLoadMatrix σ₀ σ u v / ((n : ℝ) * D)
  have hvec : (∑ σ' : ConfigSpace Q n κ,
      glauberMatrix Q n κ σ σ' • loadMatrixDeltaNoise ρ σ₀ σ σ' u) = va + vb := by
    ext v; rw [finset_sum_smul_euc_apply, PiLp.add_apply]
    have hsplit : ∑ σ' : ConfigSpace Q n κ,
        glauberMatrix Q n κ σ σ' * loadMatrixDeltaNoise ρ σ₀ σ σ' u v =
        (∑ σ' : ConfigSpace Q n κ, glauberMatrix Q n κ σ σ' *
          ((loadMatrixCount σ₀ σ' u v : ℝ) - (loadMatrixCount σ₀ σ u v : ℝ))) /
            (loadCount σ₀.1 u : ℝ) +
          (normLoadMatrix σ₀ σ u v / (n : ℝ) -
            ((κ - loadCount σ.1 v : ℕ) : ℝ) / ((n : ℝ) * (1 - ρ) * (N : ℝ))) := by
      simp_rw [loadMatrixDeltaNoise_apply hQpos hκ hn hρ1 σ _ u hu_pos v, mul_add,
        Finset.sum_add_distrib, ← Finset.sum_mul, hst.row_sum σ, one_mul, Finset.sum_div]
      congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hsplit, loadMatrixCount_one_step_mean hn σ₀ σ u v]
    change (((loadCount σ₀.1 u : ℝ) / (n : ℝ)) * (((κ - loadCount σ.1 v : ℕ) : ℝ) / D) -
        ((loadMatrixCount σ₀ σ u v : ℝ) / (n : ℝ)) * (((N - n : ℕ) : ℝ) / D)) /
          (loadCount σ₀.1 u : ℝ) +
        (normLoadMatrix σ₀ σ u v / (n : ℝ) -
          ((κ - loadCount σ.1 v : ℕ) : ℝ) / ((n : ℝ) * (1 - ρ) * (N : ℝ))) =
      ((κ - loadCount σ.1 v : ℕ) : ℝ) / (n : ℝ) * (1 / D - 1 / ((1 - ρ) * (N : ℝ))) +
        normLoadMatrix σ₀ σ u v / ((n : ℝ) * D)
    rw [normLoadMatrix_def]; have hDsub : 1 + ((N - n : ℕ) : ℝ) = D := rfl
    field_simp [hu_r.ne', hn_r.ne', hD_pos.ne', h1mρ.ne', hN_r.ne']; linarith [hDsub]
  have hva : ‖va‖ ≤ 2 / ((1 - ρ) ^ 2 * (n : ℝ) ^ 2) := by
    have hdiff : |1 / D - 1 / ((1 - ρ) * (N : ℝ))| ≤ 2 / ((1 - ρ) ^ 2 * (N : ℝ) ^ 2) := by
      rw [show 1 / D - 1 / ((1 - ρ) * (N : ℝ)) =
          -((D - (1 - ρ) * (N : ℝ)) / (D * ((1 - ρ) * (N : ℝ)))) by
        field_simp [hD_pos.ne', h1mρ.ne', hN_r.ne']; ring,
        abs_neg, abs_of_nonneg (div_nonneg (by linarith) (by positivity))]
      exact div_le_div₀ (by norm_num) (by rw [hD_eq]; linarith) (by positivity)
        (by nlinarith [hD_gt, show 0 < (1 - ρ) * (N : ℝ) by positivity])
    refine norm_le_of_sq_le_sq_nonneg (by positivity) ?_; rw [EuclideanSpace.norm_sq_eq]
    have hcard := Finset.sum_le_card_nsmul (Finset.univ : Finset (Fin Q)) (fun v ↦ ‖va v‖ ^ 2)
      ((2 / ((Q : ℝ) * (1 - ρ) ^ 2 * (n : ℝ) * (N : ℝ))) ^ 2) fun v _ ↦ by
        rw [Real.norm_eq_abs]; refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
        change |((κ - loadCount σ.1 v : ℕ) : ℝ) / (n : ℝ) * (1 / D - 1 / ((1 - ρ) * (N : ℝ)))| ≤ _
        rw [abs_mul, abs_of_nonneg (by positivity)]
        have hκle : ((κ - loadCount σ.1 v : ℕ) : ℝ) / (n : ℝ) ≤ (N : ℝ) / ((Q : ℝ) * (n : ℝ)) :=
          (div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le κ _)) hn_r.le).trans_eq
            (by dsimp only [N]; push_cast; field_simp [hQr.ne', hn_r.ne'])
        exact (mul_le_mul hκle hdiff (abs_nonneg _) (by positivity)).trans_eq
          (by field_simp [hQr.ne', hn_r.ne', h1mρ.ne', hN_r.ne'])
    simp only [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hcard
    refine hcard.trans ?_
    calc (Q : ℝ) * (2 / ((Q : ℝ) * (1 - ρ) ^ 2 * (n : ℝ) * (N : ℝ))) ^ 2
        = 4 / ((Q : ℝ) * ((1 - ρ) ^ 2 * (n : ℝ) * (N : ℝ)) ^ 2) := by
          field_simp [hQr.ne', h1mρ.ne', hn_r.ne', hN_r.ne']; ring
      _ ≤ 4 / ((1 - ρ) ^ 2 * (n : ℝ) ^ 2) ^ 2 := by
          refine div_le_div_of_nonneg_left (by norm_num) (by positivity) ?_
          have h1 : (1 - ρ) ^ 2 * (n : ℝ) ^ 2 ≤ (1 - ρ) ^ 2 * (n : ℝ) * (N : ℝ) := by
            have := mul_le_mul_of_nonneg_left hn_le_Nr hn_r.le; nlinarith [sq_pos_of_pos h1mρ]
          exact (pow_le_pow_left₀ (by positivity) h1 2).trans
            (le_mul_of_one_le_left (sq_nonneg _) hQ1)
      _ = (2 / ((1 - ρ) ^ 2 * (n : ℝ) ^ 2)) ^ 2 := by rw [div_pow]; norm_num
  have hvb : ‖vb‖ ≤ 1 / ((1 - ρ) ^ 2 * (n : ℝ) ^ 2) := by
    refine norm_le_of_sq_le_sq_nonneg (by positivity) ?_; rw [EuclideanSpace.norm_sq_eq]
    have hden_ge : (1 - ρ) ^ 2 * (n : ℝ) ^ 2 ≤ (n : ℝ) * D := by
      have h1 : (1 - ρ) * (n : ℝ) ≤ D := by nlinarith [hD_gt, hn_le_Nr]
      have h2 : (1 - ρ) ^ 2 * (n : ℝ) ≤ (1 - ρ) * (n : ℝ) := by nlinarith [mul_pos h1mρ hn_r, hρ0]
      nlinarith
    have hsum_eq : ∑ v : Fin Q, ‖vb v‖ ^ 2 =
        (∑ v : Fin Q, (normLoadMatrix σ₀ σ u v) ^ 2) / ((n : ℝ) * D) ^ 2 := by
      rw [Finset.sum_div]; exact Finset.sum_congr rfl fun v _ ↦ by
        rw [Real.norm_eq_abs, sq_abs]; exact div_pow _ _ 2
    rw [hsum_eq, div_pow, one_pow]
    exact (div_le_div_of_nonneg_right (sum_sq_normLoadMatrix_le_one σ u hu_pos) (sq_nonneg _)).trans
      (div_le_div_of_nonneg_left zero_le_one (by positivity)
        (pow_le_pow_left₀ (by positivity) hden_ge 2))
  rw [hvec]; exact (norm_add_le va vb).trans (by linarith [show 2 / ((1 - ρ) ^ 2 * (n : ℝ) ^ 2) +
    1 / ((1 - ρ) ^ 2 * (n : ℝ) ^ 2) = 3 / ((1 - ρ) ^ 2 * (n : ℝ) ^ 2) by ring])

/-- One-step conditional second-moment bound on `loadMatrixDeltaNoise`. -/
lemma loadMatrixDeltaNoise_sq_mean_le {Q κ : ℕ} {ρ δ : ℝ} (hQ : 2 ≤ Q)
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hδlt : δ < ρ / (2 * (Q : ℝ)))
    (hn : 0 < ⌊ρ * ((κ * Q : ℕ) : ℝ)⌋₊)
    {σ₀ : ConfigSpace Q ⌊ρ * ((κ * Q : ℕ) : ℝ)⌋₊ κ}
    (hσ₀ : σ₀ ∈ configGoodSet Q ⌊ρ * ((κ * Q : ℕ) : ℝ)⌋₊ κ ρ δ) (u : Fin Q)
    (σ : ConfigSpace Q ⌊ρ * ((κ * Q : ℕ) : ℝ)⌋₊ κ) :
    ∑ σ' : ConfigSpace Q ⌊ρ * ((κ * Q : ℕ) : ℝ)⌋₊ κ,
        glauberMatrix Q ⌊ρ * ((κ * Q : ℕ) : ℝ)⌋₊ κ σ σ' *
          ‖loadMatrixDeltaNoise ρ σ₀ σ σ' u‖ ^ 2 ≤
      16 * (Q : ℝ) / ((1 - ρ) ^ 2 * (⌊ρ * ((κ * Q : ℕ) : ℝ)⌋₊ : ℝ) ^ 2) := by
  classical
  let N : ℕ := κ * Q; let n : ℕ := ⌊ρ * (N : ℝ)⌋₊
  have hQpos : 0 < Q := lt_of_lt_of_le Nat.zero_lt_two hQ
  have hQ1 : (1 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQpos
  have h1mρ : 0 < 1 - ρ := sub_pos.mpr hρ1; have hn_r : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  obtain ⟨_, hκ, _, _, _⟩ := floor_pos_params hρ0 hρ1 hn
  obtain ⟨hu_pos, hinv_u⟩ := inv_loadCount_le hQpos hρ0 hρ1 hδlt hn hσ₀ u
  have hu_r : (0 : ℝ) < (loadCount σ₀.1 u : ℝ) := Nat.cast_pos.mpr hu_pos
  let D : ℝ := 1 + ((N - n : ℕ) : ℝ); have hD_pos : 0 < D := by dsimp only [D]; positivity
  have hst := isStochasticMatrix_glauberMatrix Q n κ
  let M1 : ConfigSpace Q n κ → EuclideanSpace ℝ (Fin Q) := fun σ' ↦
    (EuclideanSpace.equiv (Fin Q) ℝ).symm fun v ↦
      ((loadMatrixCount σ₀ σ' u v : ℝ) - (loadMatrixCount σ₀ σ u v : ℝ)) / (loadCount σ₀.1 u : ℝ)
  let M2 : EuclideanSpace ℝ (Fin Q) := (EuclideanSpace.equiv (Fin Q) ℝ).symm fun v ↦
    normLoadMatrix σ₀ σ u v / (n : ℝ) -
      ((κ - loadCount σ.1 v : ℕ) : ℝ) / ((n : ℝ) * (1 - ρ) * (N : ℝ))
  have hM1_exp : ∑ σ' : ConfigSpace Q n κ, glauberMatrix Q n κ σ σ' * ‖M1 σ'‖ ^ 2 ≤
      4 * (Q : ℝ) / (n : ℝ) ^ 2 := by
    let f : ConfigSpace Q n κ → ℝ := fun σ' ↦
      ∑ v : Fin Q, ((loadMatrixCount σ₀ σ' u v : ℝ) - (loadMatrixCount σ₀ σ u v : ℝ)) ^ 2
    let g : Fin n → Fin Q → ℝ := fun i w ↦
      ∑ v : Fin Q, ((if σ₀.1 i = u ∧ w = v then (1 : ℝ) else 0) -
        (if σ₀.1 i = u ∧ σ.1 i = v then (1 : ℝ) else 0)) ^ 2
    have hf_sum : ∑ σ' : ConfigSpace Q n κ, glauberMatrix Q n κ σ σ' * f σ' ≤
        2 * (loadCount σ₀.1 u : ℝ) / (n : ℝ) := by
      rw [sum_glauberMatrix_adj_eq hn σ f (by simp [f]) g
        (fun i w hcap _ ↦ Finset.sum_congr rfl fun v _ ↦ by rw [loadMatrixCount_updateConfig])
        (fun i ↦ by simp [g])]
      have hsum_w : (∑ w : Fin Q, ((κ - loadCount σ.1 w : ℕ) : ℝ) / ((n : ℝ) * D)) =
          ((N - n : ℕ) : ℝ) / ((n : ℝ) * D) := by
        rw [← Finset.sum_div]; congr 1; exact_mod_cast sum_sub_loadCount_eq σ
      calc ∑ i : Fin n, ∑ w : Fin Q,
            (((κ - loadCount σ.1 w : ℕ) : ℝ) / ((n : ℝ) * D)) * g i w
          ≤ ∑ i : Fin n, ∑ w : Fin Q,
              (((κ - loadCount σ.1 w : ℕ) : ℝ) / ((n : ℝ) * D)) *
                (2 * (if σ₀.1 i = u then (1 : ℝ) else 0)) :=
            Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun w _ ↦
              mul_le_mul_of_nonneg_left
                (sum_sq_updateConfig_indicator_le σ₀ σ u i w) (by positivity)
        _ = (((N - n : ℕ) : ℝ) / D) * (2 * (loadCount σ₀.1 u : ℝ) / (n : ℝ)) := by
            rw [Finset.sum_congr rfl fun i _ ↦ by rw [← Finset.sum_mul, hsum_w],
              ← Finset.mul_sum, ← Finset.mul_sum, sum_ite_one_zero, ← loadCount_apply]
            field_simp [hn_r.ne', hD_pos.ne']
        _ ≤ 2 * (loadCount σ₀.1 u : ℝ) / (n : ℝ) :=
            (mul_le_mul_of_nonneg_right ((div_le_one hD_pos).mpr (by dsimp only [D]; linarith))
              (by positivity)).trans_eq (one_mul _)
    calc ∑ σ' : ConfigSpace Q n κ, glauberMatrix Q n κ σ σ' * ‖M1 σ'‖ ^ 2
        = (∑ σ' : ConfigSpace Q n κ, glauberMatrix Q n κ σ σ' * f σ') /
            (loadCount σ₀.1 u : ℝ) ^ 2 := by
          rw [Finset.sum_div]; refine Finset.sum_congr rfl fun σ' _ ↦ ?_
          have hM1_eq : ‖M1 σ'‖ ^ 2 = f σ' / (loadCount σ₀.1 u : ℝ) ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq, Finset.sum_div]
            exact Finset.sum_congr rfl fun v _ ↦ by
              rw [Real.norm_eq_abs, sq_abs]; exact div_pow _ _ 2
          rw [hM1_eq]; ring
      _ ≤ (2 * (loadCount σ₀.1 u : ℝ) / (n : ℝ)) / (loadCount σ₀.1 u : ℝ) ^ 2 :=
          div_le_div_of_nonneg_right hf_sum (sq_nonneg _)
      _ = 2 / (n : ℝ) * (1 / (loadCount σ₀.1 u : ℝ)) := by field_simp [hu_r.ne', hn_r.ne']
      _ ≤ 2 / (n : ℝ) * (2 * (Q : ℝ) / (n : ℝ)) := by gcongr
      _ = 4 * (Q : ℝ) / (n : ℝ) ^ 2 := by ring
  have hM2_sq : ‖M2‖ ^ 2 ≤ 4 / ((1 - ρ) ^ 2 * (n : ℝ) ^ 2) :=
    (pow_le_pow_left₀ (norm_nonneg M2)
      (loadMatrixDeltaNoise_drift_vec_norm_le hQpos hκ hn hρ0 hρ1 σ u hu_pos) 2).trans_eq
      (by rw [div_pow, mul_pow]; ring)
  have htri : ∀ σ' : ConfigSpace Q n κ,
      ‖loadMatrixDeltaNoise ρ σ₀ σ σ' u‖ ^ 2 ≤ 2 * ‖M1 σ'‖ ^ 2 + 2 * ‖M2‖ ^ 2 := fun σ' ↦ by
    have hdec : loadMatrixDeltaNoise ρ σ₀ σ σ' u = M1 σ' + M2 := by
      ext v; rw [PiLp.add_apply]; exact loadMatrixDeltaNoise_apply hQpos hκ hn hρ1 σ σ' u hu_pos v
    rw [hdec]; have := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (M1 σ') M2) 2
    nlinarith [sq_nonneg (‖M1 σ'‖ - ‖M2‖)]
  have hsum_split : ∑ σ' : ConfigSpace Q n κ,
      glauberMatrix Q n κ σ σ' * (2 * ‖M1 σ'‖ ^ 2 + 2 * ‖M2‖ ^ 2) =
      2 * (∑ σ' : ConfigSpace Q n κ, glauberMatrix Q n κ σ σ' * ‖M1 σ'‖ ^ 2) + 2 * ‖M2‖ ^ 2 := by
    simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hst.row_sum σ, one_mul,
      Finset.mul_sum]
    congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have h1 : 8 * (Q : ℝ) / (n : ℝ) ^ 2 ≤ 8 * (Q : ℝ) / ((1 - ρ) ^ 2 * (n : ℝ) ^ 2) :=
    div_le_div_of_nonneg_left (by positivity) (by positivity)
      (mul_le_of_le_one_left (sq_nonneg _) (by nlinarith))
  have h2 : 8 / ((1 - ρ) ^ 2 * (n : ℝ) ^ 2) ≤ 8 * (Q : ℝ) / ((1 - ρ) ^ 2 * (n : ℝ) ^ 2) :=
    div_le_div_of_nonneg_right (by linarith) (by positivity)
  calc _ ≤ 2 * (∑ σ' : ConfigSpace Q n κ, glauberMatrix Q n κ σ σ' * ‖M1 σ'‖ ^ 2) + 2 * ‖M2‖ ^ 2 :=
        (Finset.sum_le_sum fun σ' _ ↦
          mul_le_mul_of_nonneg_left (htri σ') (hst.nonneg σ σ')).trans_eq hsum_split
    _ ≤ 2 * (4 * (Q : ℝ) / (n : ℝ) ^ 2) + 2 * (4 / ((1 - ρ) ^ 2 * (n : ℝ) ^ 2)) := by linarith
    _ ≤ 16 * (Q : ℝ) / ((1 - ρ) ^ 2 * (n : ℝ) ^ 2) := by
        linarith [show 2 * (4 * (Q : ℝ) / (n : ℝ) ^ 2) = 8 * (Q : ℝ) / (n : ℝ) ^ 2 by ring,
          show 2 * (4 / ((1 - ρ) ^ 2 * (n : ℝ) ^ 2)) = 8 / ((1 - ρ) ^ 2 * (n : ℝ) ^ 2) by ring,
          show 8 * (Q : ℝ) / ((1 - ρ) ^ 2 * (n : ℝ) ^ 2) +
            8 * (Q : ℝ) / ((1 - ρ) ^ 2 * (n : ℝ) ^ 2) =
              16 * (Q : ℝ) / ((1 - ρ) ^ 2 * (n : ℝ) ^ 2) by ring]

/-- Path-space drift decomposition: for $\sigma_0 \in
\mathcal{S}(\delta)$ with $0 < \delta < \rho / (2 Q)$ and $n = \lfloor \rho N \rfloor > 0$,
$\mathbf{\Delta}_u^{\sigma_0}(t+1) = (1 - \frac{1}{n})\mathbf{\Delta}_u^{\sigma_0}(t) -
\frac{1}{n(1-\rho)}\Delta(t) + \mathbf{M}_{u,t+1}$ with coordinate, Euclidean norm, and
conditional-expectation bounds on $\mathbf{M}_{u,t+1}$. -/
theorem loadMatrixDelta_step_decomposition {Q κ : ℕ} {ρ δ : ℝ} (hQ : 2 ≤ Q)
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hδlt : δ < ρ / (2 * (Q : ℝ)))
    (hn : 0 < ⌊ρ * ((κ * Q : ℕ) : ℝ)⌋₊)
    {σ₀ : ConfigSpace Q ⌊ρ * ((κ * Q : ℕ) : ℝ)⌋₊ κ}
    (hσ₀ : σ₀ ∈ configGoodSet Q ⌊ρ * ((κ * Q : ℕ) : ℝ)⌋₊ κ ρ δ)
    (ν : Measure (ConfigSpace Q ⌊ρ * ((κ * Q : ℕ) : ℝ)⌋₊ κ)) [IsProbabilityMeasure ν]
    (t : ℕ) (u : Fin Q) :
    let n : ℕ := ⌊ρ * ((κ * Q : ℕ) : ℝ)⌋₊; let μ := glauberChainLaw Q n κ ν
    let M : (ℕ → ConfigSpace Q n κ) → EuclideanSpace ℝ (Fin Q) :=
      fun ω ↦ loadMatrixDeltaNoise ρ σ₀ (ω t) (ω (t + 1)) u
    (∀ ω, loadMatrixDelta σ₀ (ω (t + 1)) u =
      (1 - 1 / (n : ℝ)) • loadMatrixDelta σ₀ (ω t) u -
        (1 / ((n : ℝ) * (1 - ρ))) • loadDelta Q n κ ρ (toLoad (ω t)) + M ω) ∧
    (∀ᵐ ω ∂μ, ∀ v : Fin Q, |M ω v| ≤ 5 * (Q : ℝ) / ((1 - ρ) * (n : ℝ))) ∧
    (∀ᵐ ω ∂μ, ‖M ω‖ ≤ 5 * (Q : ℝ) / ((1 - ρ) * (n : ℝ))) ∧
    (∀ v : Fin Q, ∀ᵐ ω ∂μ,
      |μ[fun ω' ↦ M ω' v | Filtration.piLE t] ω| ≤ 3 / ((1 - ρ) ^ 2 * (n : ℝ) ^ 2)) ∧
    (∀ᵐ ω ∂μ,
      ‖(EuclideanSpace.equiv (Fin Q) ℝ).symm
          (fun v ↦ μ[fun ω' ↦ M ω' v | Filtration.piLE t] ω)‖ ≤
        3 / ((1 - ρ) ^ 2 * (n : ℝ) ^ 2)) := by
  intro n μ M
  have hce_v : ∀ v : Fin Q, μ[fun ω' ↦ M ω' v | Filtration.piLE t] =ᵐ[μ]
      fun ω ↦ ∑ σ' : ConfigSpace Q n κ,
        glauberMatrix Q n κ (ω t) σ' * loadMatrixDeltaNoise ρ σ₀ (ω t) σ' u v :=
    fun v ↦ condExp_pair_glauberChainLaw ν t (fun σ σ' ↦ loadMatrixDeltaNoise ρ σ₀ σ σ' u v)
  have hce_norm : ∀ᵐ ω ∂μ,
      ‖(EuclideanSpace.equiv (Fin Q) ℝ).symm
          (fun v ↦ μ[fun ω' ↦ M ω' v | Filtration.piLE t] ω)‖ ≤
        3 / ((1 - ρ) ^ 2 * (n : ℝ) ^ 2) := by
    filter_upwards [ae_all_iff.mpr hce_v] with ω hall
    have hvec : (EuclideanSpace.equiv (Fin Q) ℝ).symm
        (fun v ↦ μ[fun ω' ↦ M ω' v | Filtration.piLE t] ω) =
        ∑ σ' : ConfigSpace Q n κ,
          glauberMatrix Q n κ (ω t) σ' • loadMatrixDeltaNoise ρ σ₀ (ω t) σ' u := by
      ext v; rw [finset_sum_smul_euc_apply]; exact hall v
    rw [hvec]; exact loadMatrixDeltaNoise_mean_norm_le hQ hρ0 hρ1 hδlt hn hσ₀ u (ω t)
  refine ⟨fun ω ↦ by dsimp only [M]; rw [loadMatrixDeltaNoise_def, add_sub_cancel],
    (glauber_step_ae_pos ν t).mono fun ω hpos v ↦ by
      have h := PiLp.norm_apply_le (M ω) v; rw [Real.norm_eq_abs] at h
      exact h.trans (loadMatrixDeltaNoise_step_norm_le hQ hρ0 hρ1 hδlt hn hσ₀ u hpos),
    (glauber_step_ae_pos ν t).mono fun ω hpos ↦
      loadMatrixDeltaNoise_step_norm_le hQ hρ0 hρ1 hδlt hn hσ₀ u hpos,
    fun v ↦ hce_norm.mono fun ω hω ↦ by
      have h := PiLp.norm_apply_le ((EuclideanSpace.equiv (Fin Q) ℝ).symm
        (fun v' ↦ μ[fun ω' ↦ M ω' v' | Filtration.piLE t] ω)) v
      rw [Real.norm_eq_abs] at h; exact h.trans hω,
    hce_norm⟩


end Papers.arxiv_2502_06071
