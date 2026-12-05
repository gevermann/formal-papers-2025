module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Nolbert Morales and Edward A. Turner, "Generalized Quasispecies Model with Time Delays and Periodic
Fluctuations in Replication", arXiv:2508.12424 (arXiv:2508.12424v1),
https://arxiv.org/abs/2508.12424. Original paper copyright (c) 2025 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2508_12424/README.md. -/

public import Papers.arxiv_2508_12424.Operators

/-!
# Split-Delay Logistic Nemytskii Operators and Homotopy

Formalization of the split-delay logistic two-species Nemytskii operator and its convex homotopy to
exponential growth in `\eqref{App2}` of Nolbert Morales and Edward A. Turner,
*Generalized Quasispecies Model with Time Delays and Periodic Fluctuations in Replication*
(`arXiv:2508.12424v1`), proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`): `splitDelayLogisticNemytskii` and `splitDelayHomotopyNemytskii`, together with their
evaluation formulas, continuity, and boundedness on closures of bounded sets.
-/

public section

namespace Papers.arxiv_2508_12424

open Set

private lemma exists_nonneg_norm_bound_op {E : Type*} [SeminormedAddCommGroup E] {S : Set E}
    (hS : Bornology.IsBounded S) : ∃ M : ℝ, 0 ≤ M ∧ ∀ x ∈ S, ‖x‖ ≤ M := by
  obtain ⟨C, hC⟩ := hS.subset_closedBall 0
  exact ⟨max C 0, le_max_right _ _, fun x hx ↦
    (mem_closedBall_zero_iff.mp (hC hx)).trans (le_max_left _ _)⟩

section SplitDelay

variable (T : ℝ) [Fact (0 < T)] (f₀ f₁ q p : ℝ → ℝ) (hf₀c : Continuous f₀)
  (hf₀p : Function.Periodic f₀ T) (hf₁c : Continuous f₁) (hf₁p : Function.Periodic f₁ T)
  (hqc : Continuous q) (hqp : Function.Periodic q T) (hpc : Continuous p)
  (hpp : Function.Periodic p T)
variable (τ₁₀ τ₂₀ τ₁₁ τ₂₁ : ℝ → ℝ) (hτ₁₀c : Continuous τ₁₀) (hτ₁₀p : Function.Periodic τ₁₀ T)
  (hτ₂₀c : Continuous τ₂₀) (hτ₂₀p : Function.Periodic τ₂₀ T) (hτ₁₁c : Continuous τ₁₁)
  (hτ₁₁p : Function.Periodic τ₁₁ T) (hτ₂₁c : Continuous τ₂₁) (hτ₂₁p : Function.Periodic τ₂₁ T)

/-- Split-delay logistic Nemytskii operator `\eqref{App2}`. -/
noncomputable def splitDelayLogisticNemytskii :
    (C(AddCircle T, ℝ) × C(AddCircle T, ℝ)) → (C(AddCircle T, ℝ) × C(AddCircle T, ℝ)) :=
  twoSpeciesNemytskii T f₀ f₁ q p hf₀c hf₀p hf₁c hf₁p hqc hqp hpc hpp
    (fun x t ↦ periodicEval x.1 (t - τ₁₀ t) * (1 - periodicEval x.1 (t - τ₂₀ t)))
    (fun x t ↦ periodicEval x.2 (t - τ₁₁ t) * (1 - periodicEval x.2 (t - τ₂₁ t)))
    (fun x ↦ continuous_splitDelayEval hτ₁₀c hτ₂₀c x.1)
    (fun x ↦ periodic_splitDelayEval hτ₁₀p hτ₂₀p x.1)
    (fun x ↦ continuous_splitDelayEval hτ₁₁c hτ₂₁c x.2)
    (fun x ↦ periodic_splitDelayEval hτ₁₁p hτ₂₁p x.2)

theorem splitDelayLogisticNemytskii_def :
    splitDelayLogisticNemytskii T f₀ f₁ q p hf₀c hf₀p hf₁c hf₁p hqc hqp hpc hpp τ₁₀ τ₂₀ τ₁₁ τ₂₁
        hτ₁₀c hτ₁₀p hτ₂₀c hτ₂₀p hτ₁₁c hτ₁₁p hτ₂₁c hτ₂₁p =
      twoSpeciesNemytskii T f₀ f₁ q p hf₀c hf₀p hf₁c hf₁p hqc hqp hpc hpp
        (fun x t ↦ periodicEval x.1 (t - τ₁₀ t) * (1 - periodicEval x.1 (t - τ₂₀ t)))
        (fun x t ↦ periodicEval x.2 (t - τ₁₁ t) * (1 - periodicEval x.2 (t - τ₂₁ t)))
        (fun x ↦ continuous_splitDelayEval hτ₁₀c hτ₂₀c x.1)
        (fun x ↦ periodic_splitDelayEval hτ₁₀p hτ₂₀p x.1)
        (fun x ↦ continuous_splitDelayEval hτ₁₁c hτ₂₁c x.2)
        (fun x ↦ periodic_splitDelayEval hτ₁₁p hτ₂₁p x.2) := by rfl

@[simp] theorem splitDelayLogisticNemytskii_apply (x : C(AddCircle T, ℝ) × C(AddCircle T, ℝ)) :
    splitDelayLogisticNemytskii T f₀ f₁ q p hf₀c hf₀p hf₁c hf₁p hqc hqp hpc hpp τ₁₀ τ₂₀ τ₁₁ τ₂₁
        hτ₁₀c hτ₁₀p hτ₂₀c hτ₂₀p hτ₁₁c hτ₁₁p hτ₂₁c hτ₂₁p x =
      twoSpeciesNemytskii T f₀ f₁ q p hf₀c hf₀p hf₁c hf₁p hqc hqp hpc hpp
        (fun y t ↦ periodicEval y.1 (t - τ₁₀ t) * (1 - periodicEval y.1 (t - τ₂₀ t)))
        (fun y t ↦ periodicEval y.2 (t - τ₁₁ t) * (1 - periodicEval y.2 (t - τ₂₁ t)))
        (fun y ↦ continuous_splitDelayEval hτ₁₀c hτ₂₀c y.1)
        (fun y ↦ periodic_splitDelayEval hτ₁₀p hτ₂₀p y.1)
        (fun y ↦ continuous_splitDelayEval hτ₁₁c hτ₂₁c y.2)
        (fun y ↦ periodic_splitDelayEval hτ₁₁p hτ₂₁p y.2) x := by rfl

theorem periodicEval_splitDelayLogisticNemytskii_fst
    (x : C(AddCircle T, ℝ) × C(AddCircle T, ℝ)) (t : ℝ) :
    periodicEval (splitDelayLogisticNemytskii T f₀ f₁ q p hf₀c hf₀p hf₁c hf₁p hqc hqp hpc hpp
        τ₁₀ τ₂₀ τ₁₁ τ₂₁ hτ₁₀c hτ₁₀p hτ₂₀c hτ₂₀p hτ₁₁c hτ₁₁p hτ₂₁c hτ₂₁p x).1 t =
      (twoSpeciesRhsPair f₀ f₁ q p
        (fun s ↦ periodicEval x.1 (s - τ₁₀ s) * (1 - periodicEval x.1 (s - τ₂₀ s)))
        (fun s ↦ periodicEval x.2 (s - τ₁₁ s) * (1 - periodicEval x.2 (s - τ₂₁ s)))
        (periodicEval x.1) (periodicEval x.2)).1 t := by
  simp only [splitDelayLogisticNemytskii_apply, twoSpeciesNemytskii_apply,
    periodicEval_periodicNemytskii_fst]

theorem periodicEval_splitDelayLogisticNemytskii_snd
    (x : C(AddCircle T, ℝ) × C(AddCircle T, ℝ)) (t : ℝ) :
    periodicEval (splitDelayLogisticNemytskii T f₀ f₁ q p hf₀c hf₀p hf₁c hf₁p hqc hqp hpc hpp
        τ₁₀ τ₂₀ τ₁₁ τ₂₁ hτ₁₀c hτ₁₀p hτ₂₀c hτ₂₀p hτ₁₁c hτ₁₁p hτ₂₁c hτ₂₁p x).2 t =
      (twoSpeciesRhsPair f₀ f₁ q p
        (fun s ↦ periodicEval x.1 (s - τ₁₀ s) * (1 - periodicEval x.1 (s - τ₂₀ s)))
        (fun s ↦ periodicEval x.2 (s - τ₁₁ s) * (1 - periodicEval x.2 (s - τ₂₁ s)))
        (periodicEval x.1) (periodicEval x.2)).2 t := by
  simp only [splitDelayLogisticNemytskii_apply, twoSpeciesNemytskii_apply,
    periodicEval_periodicNemytskii_snd]

private lemma splitDelay_abs_sub_le {a b a₀ b₀ M : ℝ} (ha : |a| ≤ M) (hb₀ : |b₀| ≤ M) :
    |a * (1 - b) - a₀ * (1 - b₀)| ≤ (1 + M) * |a - a₀| + M * |b - b₀| := by
  have h1b₀ : |1 - b₀| ≤ 1 + M := (abs_sub (1 : ℝ) b₀).trans
    (by have : |(1 : ℝ)| = 1 := abs_one; linarith [hb₀])
  rw [show a * (1 - b) - a₀ * (1 - b₀) = (a - a₀) * (1 - b₀) - a * (b - b₀) by ring]
  have htri : |(a - a₀) * (1 - b₀) - a * (b - b₀)| ≤
      |a - a₀| * |1 - b₀| + |a| * |b - b₀| := by
    simpa only [abs_mul] using abs_sub ((a - a₀) * (1 - b₀)) (a * (b - b₀))
  linarith [mul_le_mul_of_nonneg_left h1b₀ (abs_nonneg (a - a₀)),
    mul_le_mul_of_nonneg_right ha (abs_nonneg (b - b₀))]

/-- Continuity of `Papers.arxiv_2508_12424.splitDelayLogisticNemytskii`. -/
theorem continuous_splitDelayLogisticNemytskii :
    Continuous (splitDelayLogisticNemytskii T f₀ f₁ q p hf₀c hf₀p hf₁c hf₁p hqc hqp hpc hpp
      τ₁₀ τ₂₀ τ₁₁ τ₂₁ hτ₁₀c hτ₁₀p hτ₂₀c hτ₂₀p hτ₁₁c hτ₁₁p hτ₂₁c hτ₂₁p) := by
  refine continuous_twoSpeciesNemytskii hf₀c hf₀p hf₁c hf₁p hqc hqp hpc hpp _ _ _ _
    fun x₀ ε hε ↦ ?_
  let M : ℝ := ‖x₀‖ + 1; let K : ℝ := 1 + 2 * M
  have hM : 0 ≤ M := by positivity
  have hK : 0 < K := by positivity
  refine ⟨min 1 (ε / K), lt_min zero_lt_one (div_pos hε hK), fun x hx t ↦ ?_⟩
  have hx1 : ‖x‖ ≤ M := (norm_add_le (x - x₀) x₀).trans_eq' (congrArg norm (sub_add_cancel x x₀))
    |>.trans (by rw [← dist_eq_norm]; linarith [hx.trans_le (min_le_left _ _)])
  have hx0_bd : ‖x₀‖ ≤ M := le_add_of_nonneg_right zero_le_one
  have hdx1 : ∀ s, |periodicEval x.1 s - periodicEval x₀.1 s| ≤ dist x x₀ := fun s ↦ by
    rw [← Real.dist_eq]
    exact (ContinuousMap.dist_apply_le_dist _).trans (by rw [Prod.dist_eq]; exact le_max_left _ _)
  have hdx2 : ∀ s, |periodicEval x.2 s - periodicEval x₀.2 s| ≤ dist x x₀ := fun s ↦ by
    rw [← Real.dist_eq]
    exact (ContinuousMap.dist_apply_le_dist _).trans (by rw [Prod.dist_eq]; exact le_max_right _ _)
  have h1 := splitDelay_abs_sub_le (a₀ := periodicEval x₀.1 (t - τ₁₀ t))
    (b := periodicEval x.1 (t - τ₂₀ t))
    ((abs_periodicEval_le_norm x.1 (t - τ₁₀ t)).trans ((le_max_left _ _).trans hx1))
    ((abs_periodicEval_le_norm x₀.1 (t - τ₂₀ t)).trans ((le_max_left _ _).trans hx0_bd))
  have h2 := splitDelay_abs_sub_le (a₀ := periodicEval x₀.2 (t - τ₁₁ t))
    (b := periodicEval x.2 (t - τ₂₁ t))
    ((abs_periodicEval_le_norm x.2 (t - τ₁₁ t)).trans ((le_max_right _ _).trans hx1))
    ((abs_periodicEval_le_norm x₀.2 (t - τ₂₁ t)).trans ((le_max_right _ _).trans hx0_bd))
  have hKdist : K * dist x x₀ < ε :=
    (mul_lt_mul_of_pos_left (hx.trans_le (min_le_right _ _)) hK).trans_eq
      (mul_div_cancel₀ ε hK.ne')
  have hKeq : (1 + M) * dist x x₀ + M * dist x x₀ = K * dist x x₀ := by dsimp only [K]; ring
  exact ⟨lt_of_le_of_lt (by linarith [h1,
      mul_le_mul_of_nonneg_left (hdx1 (t - τ₁₀ t)) (by positivity : 0 ≤ 1 + M),
      mul_le_mul_of_nonneg_left (hdx1 (t - τ₂₀ t)) hM, hKeq]) hKdist,
    lt_of_le_of_lt (by linarith [h2,
      mul_le_mul_of_nonneg_left (hdx2 (t - τ₁₁ t)) (by positivity : 0 ≤ 1 + M),
      mul_le_mul_of_nonneg_left (hdx2 (t - τ₂₁ t)) hM, hKeq]) hKdist⟩

/-- Boundedness of `splitDelayLogisticNemytskii '' closure Ω` for any bounded `Ω`. -/
theorem bounded_splitDelayLogisticNemytskii_image_closure
    {Ω : Set (C(AddCircle T, ℝ) × C(AddCircle T, ℝ))} (hΩ : Bornology.IsBounded Ω) :
    Bornology.IsBounded (splitDelayLogisticNemytskii T f₀ f₁ q p hf₀c hf₀p hf₁c hf₁p hqc hqp hpc
      hpp τ₁₀ τ₂₀ τ₁₁ τ₂₁ hτ₁₀c hτ₁₀p hτ₂₀c hτ₂₀p hτ₁₁c hτ₁₁p hτ₂₁c hτ₂₁p '' closure Ω) := by
  obtain ⟨M, hM0, hM⟩ := exists_nonneg_norm_bound_op hΩ.closure
  refine isBounded_twoSpeciesNemytskii_image hf₀c hf₀p hf₁c hf₁p hqc hqp hpc hpp _ _ _ _
    hΩ.closure (Mg := M * (1 + M)) (by positivity) fun x hx t ↦ ?_
  have hprod : ∀ a b : ℝ, |a| ≤ M → |b| ≤ M → |a * (1 - b)| ≤ M * (1 + M) := fun a b ha hb ↦ by
    rw [abs_mul]; exact mul_le_mul ha ((abs_sub (1 : ℝ) b).trans
      (by have : |(1 : ℝ)| = 1 := abs_one; linarith)) (abs_nonneg _) hM0
  exact ⟨hprod _ _ ((abs_periodicEval_le_norm x.1 _).trans ((le_max_left _ _).trans (hM x hx)))
      ((abs_periodicEval_le_norm x.1 _).trans ((le_max_left _ _).trans (hM x hx))),
    hprod _ _ ((abs_periodicEval_le_norm x.2 _).trans ((le_max_right _ _).trans (hM x hx)))
      ((abs_periodicEval_le_norm x.2 _).trans ((le_max_right _ _).trans (hM x hx)))⟩

/-- Convex homotopy interpolating between exponential (`μ = 0`) and split-delay logistic
(`μ = 1`) growth via `((1 - μ) • 1 + μ • (1 - x_j(t - τ_{2j})))`. -/
noncomputable def splitDelayHomotopyNemytskii :
    ℝ → (C(AddCircle T, ℝ) × C(AddCircle T, ℝ)) → (C(AddCircle T, ℝ) × C(AddCircle T, ℝ)) :=
  convexOpHomotopy
    (twoSpeciesNemytskii T f₀ f₁ q p hf₀c hf₀p hf₁c hf₁p hqc hqp hpc hpp
      (fun x t ↦ periodicEval x.1 (t - τ₁₀ t)) (fun x t ↦ periodicEval x.2 (t - τ₁₁ t))
      (fun x ↦ continuous_delayedEval hτ₁₀c continuous_id x.1)
      (fun x ↦ periodic_delayedEval (ψ := id) hτ₁₀p x.1)
      (fun x ↦ continuous_delayedEval hτ₁₁c continuous_id x.2)
      (fun x ↦ periodic_delayedEval (ψ := id) hτ₁₁p x.2))
    (splitDelayLogisticNemytskii T f₀ f₁ q p hf₀c hf₀p hf₁c hf₁p hqc hqp hpc hpp τ₁₀ τ₂₀ τ₁₁ τ₂₁
      hτ₁₀c hτ₁₀p hτ₂₀c hτ₂₀p hτ₁₁c hτ₁₁p hτ₂₁c hτ₂₁p)

theorem splitDelayHomotopyNemytskii_def :
    splitDelayHomotopyNemytskii T f₀ f₁ q p hf₀c hf₀p hf₁c hf₁p hqc hqp hpc hpp τ₁₀ τ₂₀ τ₁₁ τ₂₁
        hτ₁₀c hτ₁₀p hτ₂₀c hτ₂₀p hτ₁₁c hτ₁₁p hτ₂₁c hτ₂₁p =
      convexOpHomotopy
        (twoSpeciesNemytskii T f₀ f₁ q p hf₀c hf₀p hf₁c hf₁p hqc hqp hpc hpp
          (fun x t ↦ periodicEval x.1 (t - τ₁₀ t)) (fun x t ↦ periodicEval x.2 (t - τ₁₁ t))
          (fun x ↦ continuous_delayedEval hτ₁₀c continuous_id x.1)
          (fun x ↦ periodic_delayedEval (ψ := id) hτ₁₀p x.1)
          (fun x ↦ continuous_delayedEval hτ₁₁c continuous_id x.2)
          (fun x ↦ periodic_delayedEval (ψ := id) hτ₁₁p x.2))
        (splitDelayLogisticNemytskii T f₀ f₁ q p hf₀c hf₀p hf₁c hf₁p hqc hqp hpc hpp
          τ₁₀ τ₂₀ τ₁₁ τ₂₁ hτ₁₀c hτ₁₀p hτ₂₀c hτ₂₀p hτ₁₁c hτ₁₁p hτ₂₁c hτ₂₁p) := by rfl

@[simp] theorem splitDelayHomotopyNemytskii_apply (μ : ℝ)
    (x : C(AddCircle T, ℝ) × C(AddCircle T, ℝ)) :
    splitDelayHomotopyNemytskii T f₀ f₁ q p hf₀c hf₀p hf₁c hf₁p hqc hqp hpc hpp τ₁₀ τ₂₀ τ₁₁ τ₂₁
        hτ₁₀c hτ₁₀p hτ₂₀c hτ₂₀p hτ₁₁c hτ₁₁p hτ₂₁c hτ₂₁p μ x =
      convexOpHomotopy
        (twoSpeciesNemytskii T f₀ f₁ q p hf₀c hf₀p hf₁c hf₁p hqc hqp hpc hpp
          (fun y t ↦ periodicEval y.1 (t - τ₁₀ t)) (fun y t ↦ periodicEval y.2 (t - τ₁₁ t))
          (fun y ↦ continuous_delayedEval hτ₁₀c continuous_id y.1)
          (fun y ↦ periodic_delayedEval (ψ := id) hτ₁₀p y.1)
          (fun y ↦ continuous_delayedEval hτ₁₁c continuous_id y.2)
          (fun y ↦ periodic_delayedEval (ψ := id) hτ₁₁p y.2))
        (splitDelayLogisticNemytskii T f₀ f₁ q p hf₀c hf₀p hf₁c hf₁p hqc hqp hpc hpp
          τ₁₀ τ₂₀ τ₁₁ τ₂₁ hτ₁₀c hτ₁₀p hτ₂₀c hτ₂₀p hτ₁₁c hτ₁₁p hτ₂₁c hτ₂₁p) μ x := by rfl

/-- Pointwise evaluation of `splitDelayHomotopyNemytskii` exhibiting `((1 - μ) • 1 + μ • g)`. -/
theorem periodicEval_splitDelayHomotopyNemytskii_fst (μ : ℝ)
    (x : C(AddCircle T, ℝ) × C(AddCircle T, ℝ)) (t : ℝ) :
    periodicEval (splitDelayHomotopyNemytskii T f₀ f₁ q p hf₀c hf₀p hf₁c hf₁p hqc hqp hpc hpp
        τ₁₀ τ₂₀ τ₁₁ τ₂₁ hτ₁₀c hτ₁₀p hτ₂₀c hτ₂₀p hτ₁₁c hτ₁₁p hτ₂₁c hτ₂₁p μ x).1 t =
      (twoSpeciesRhsPair f₀ f₁ q p
        (fun s ↦ periodicEval x.1 (s - τ₁₀ s) *
          ((1 - μ) • (1 : ℝ) + μ • (1 - periodicEval x.1 (s - τ₂₀ s))))
        (fun s ↦ periodicEval x.2 (s - τ₁₁ s) *
          ((1 - μ) • (1 : ℝ) + μ • (1 - periodicEval x.2 (s - τ₂₁ s))))
        (periodicEval x.1) (periodicEval x.2)).1 t := by
  rw [splitDelayHomotopyNemytskii_apply, convexOpHomotopy_apply]
  simp only [periodicEval_apply, Prod.fst_add, Prod.smul_fst, ContinuousMap.add_apply,
    ContinuousMap.smul_apply, smul_eq_mul]
  rw [← periodicEval_apply, ← periodicEval_apply, periodicEval_twoSpeciesNemytskii_fst,
    periodicEval_splitDelayLogisticNemytskii_fst T f₀ f₁ q p hf₀c hf₀p hf₁c hf₁p hqc hqp hpc hpp]
  simp only [twoSpeciesRhsPair_fst, periodicEval_apply]; ring

/-- Joint continuity of `Papers.arxiv_2508_12424.splitDelayHomotopyNemytskii`. -/
theorem continuous_splitDelayHomotopyNemytskii :
    Continuous (fun tx : ℝ × (C(AddCircle T, ℝ) × C(AddCircle T, ℝ)) ↦
      splitDelayHomotopyNemytskii T f₀ f₁ q p hf₀c hf₀p hf₁c hf₁p hqc hqp hpc hpp
        τ₁₀ τ₂₀ τ₁₁ τ₂₁ hτ₁₀c hτ₁₀p hτ₂₀c hτ₂₀p hτ₁₁c hτ₁₁p hτ₂₁c hτ₂₁p tx.1 tx.2) := by
  refine continuous_convexOpHomotopy ?_
    (continuous_splitDelayLogisticNemytskii T f₀ f₁ q p _ _ _ _ _ _ _ _ τ₁₀ τ₂₀ τ₁₁ τ₂₁
      _ _ _ _ _ _ _ _)
  refine continuous_twoSpeciesNemytskii hf₀c hf₀p hf₁c hf₁p hqc hqp hpc hpp _ _ _ _
    fun x₀ ε hε ↦ ⟨ε, hε, fun x hx t ↦ ⟨?_, ?_⟩⟩
  · rw [← Real.dist_eq]
    exact (ContinuousMap.dist_apply_le_dist _).trans_lt
      ((by rw [Prod.dist_eq]; exact le_max_left _ _ : dist x.1 x₀.1 ≤ dist x x₀).trans_lt hx)
  · rw [← Real.dist_eq]
    exact (ContinuousMap.dist_apply_le_dist _).trans_lt
      ((by rw [Prod.dist_eq]; exact le_max_right _ _ : dist x.2 x₀.2 ≤ dist x x₀).trans_lt hx)

/-- Boundedness of `splitDelayHomotopyNemytskii` on `Icc 0 1 ×ˢ closure Ω`. -/
theorem bounded_splitDelayHomotopyNemytskii_image_closure
    {Ω : Set (C(AddCircle T, ℝ) × C(AddCircle T, ℝ))} (hΩ : Bornology.IsBounded Ω) :
    Bornology.IsBounded
      ((fun tx : ℝ × (C(AddCircle T, ℝ) × C(AddCircle T, ℝ)) ↦
        splitDelayHomotopyNemytskii T f₀ f₁ q p hf₀c hf₀p hf₁c hf₁p hqc hqp hpc hpp
          τ₁₀ τ₂₀ τ₁₁ τ₂₁ hτ₁₀c hτ₁₀p hτ₂₀c hτ₂₀p hτ₁₁c hτ₁₁p hτ₂₁c hτ₂₁p tx.1 tx.2) ''
        (Icc 0 1 ×ˢ closure Ω)) := by
  obtain ⟨M, hM0, hM⟩ := exists_nonneg_norm_bound_op hΩ.closure
  refine bounded_convexOpHomotopy_image_closure ?_
    (bounded_splitDelayLogisticNemytskii_image_closure T f₀ f₁ q p _ _ _ _ _ _ _ _
      τ₁₀ τ₂₀ τ₁₁ τ₂₁ _ _ _ _ _ _ _ _ hΩ)
  exact isBounded_twoSpeciesNemytskii_image hf₀c hf₀p hf₁c hf₁p hqc hqp hpc hpp _ _ _ _
    hΩ.closure (Mg := M) hM0 fun x hx t ↦
      ⟨(abs_periodicEval_le_norm x.1 _).trans ((le_max_left _ _).trans (hM x hx)),
       (abs_periodicEval_le_norm x.2 _).trans ((le_max_right _ _).trans (hM x hx))⟩

end SplitDelay

end Papers.arxiv_2508_12424
