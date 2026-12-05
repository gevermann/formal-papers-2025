module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shuangyi Chen, Ashish Khisti, "Black-Box
   Detection of LLM-Generated Text Using Generalized Jensen-Shannon Divergence",
   arXiv:2510.07500 (v1), https://arxiv.org/abs/2510.07500. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_07500.StatisticalError

/-!
# Lifted Edge Markov Chain and Missing Transition Mass Concentration

Formalization of the lifted edge Markov chain, submultiplicative mixing bounds, shifted-path
Markov laws, and missing transition mass concentration (Lemma D.7) for `arXiv:2510.07500v1`,
proved under standard Lean axioms.

## Main declarations

* **Lifted edge chain and mixing**: `edgeTransitionMatrix`, `edgeInitDist`, `edgeStationaryDist`,
  `edgeTraj`, `isStochasticMatrix_edgeTransitionMatrix`, `isProbDist_edgeInitDist`,
  `isProbDist_edgeStationaryDist`, `isStationaryMeasure_edgeStationaryDist`,
  `hasLaw_edgeTraj_markovPathLaw`, `map_edgeTraj_markovPathLaw`,
  `edgeTransitionMatrix_pow_succ_apply`, `maxTvDist_edgeTransitionMatrix_le`,
  `maxTvDist_add_le_two_mul`, `maxTvDist_mul_le`, `hasLaw_shift_markovPathLaw`, and
  `map_shift_markovPathLaw`.
* **Shared utilities**: `rankOneChain'`, `rankOneChain'_props`, and `measurable_prefix`.
* **Missing transition mass (`thm:missing-mass`)**:
  `errata_missing_mass_nonstationary_counterexample`, `missing_mass_joint_tail_le`,
  `missing_mass_mgf_le`, and `missing_mass_burnin_single_le`.

## Source correspondence

* `example_paper.tex`:
  - Appendix D.2.1, Lemma D.7 (`\label{thm:missing-mass}`, L1414–1436).
* Lemma D.7 (`\label{thm:missing-mass}`, `example_paper.tex:L1414–1434`) omits stationarity /
  burn-in; refuted for arbitrary initial distributions by
  `errata_missing_mass_nonstationary_counterexample` and proved under stationary start
  (`missing_mass_joint_tail_le`, `missing_mass_mgf_le`) and after burn-in
  (`missing_mass_burnin_single_le`).
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal Matrix

namespace Papers.arxiv_2510_07500

/-! ### 1. Lifted Edge Markov Chain and Burn-In Mixing -/

section LiftedEdgeChain

/-- Transition matrix of the lifted edge Markov chain on `S × S` induced by `M`. -/
def edgeTransitionMatrix {S : Type*} [DecidableEq S] (M : Matrix S S ℝ) :
    Matrix (S × S) (S × S) ℝ :=
  Matrix.of fun p q ↦ if p.2 = q.1 then M q.1 q.2 else 0

theorem edgeTransitionMatrix_def {S : Type*} [DecidableEq S] (M : Matrix S S ℝ) :
    edgeTransitionMatrix M = Matrix.of fun p q ↦ if p.2 = q.1 then M q.1 q.2 else 0 := by rfl

@[simp]
theorem edgeTransitionMatrix_apply {S : Type*} [DecidableEq S] (M : Matrix S S ℝ)
    (p q : S × S) :
    edgeTransitionMatrix M p q = if p.2 = q.1 then M q.1 q.2 else 0 := by rfl

/-- Initial edge distribution `φ(s) * M(s, a)` on `S × S`. -/
def edgeInitDist {S : Type*} (φ : S → ℝ) (M : Matrix S S ℝ) (p : S × S) : ℝ :=
  φ p.1 * M p.1 p.2

theorem edgeInitDist_def {S : Type*} (φ : S → ℝ) (M : Matrix S S ℝ) :
    edgeInitDist φ M = fun p ↦ φ p.1 * M p.1 p.2 := by rfl

@[simp]
theorem edgeInitDist_apply {S : Type*} (φ : S → ℝ) (M : Matrix S S ℝ) (p : S × S) :
    edgeInitDist φ M p = φ p.1 * M p.1 p.2 := by rfl

/-- Stationary edge distribution `π(s) * M(s, a)` on `S × S`. -/
def edgeStationaryDist {S : Type*} (π : S → ℝ) (M : Matrix S S ℝ) (p : S × S) : ℝ :=
  π p.1 * M p.1 p.2

theorem edgeStationaryDist_def {S : Type*} (π : S → ℝ) (M : Matrix S S ℝ) :
    edgeStationaryDist π M = fun p ↦ π p.1 * M p.1 p.2 := by rfl

@[simp]
theorem edgeStationaryDist_apply {S : Type*} (π : S → ℝ) (M : Matrix S S ℝ) (p : S × S) :
    edgeStationaryDist π M p = π p.1 * M p.1 p.2 := by rfl

theorem edgeStationaryDist_eq_edgeInitDist {S : Type*} (π : S → ℝ) (M : Matrix S S ℝ) :
    edgeStationaryDist π M = edgeInitDist π M := by
  ext p
  rw [edgeStationaryDist_apply, edgeInitDist_apply]

/-- Lifted edge trajectory `t ↦ (ω t, ω (t + 1))`. -/
def edgeTraj {S : Type*} (ω : ℕ → S) (t : ℕ) : S × S := (ω t, ω (t + 1))

theorem edgeTraj_def {S : Type*} (ω : ℕ → S) (t : ℕ) :
    edgeTraj ω t = (ω t, ω (t + 1)) := by rfl

@[simp]
theorem edgeTraj_apply {S : Type*} (ω : ℕ → S) (t : ℕ) :
    edgeTraj ω t = (ω t, ω (t + 1)) := by rfl

theorem isStochasticMatrix_edgeTransitionMatrix {S : Type*} [Fintype S] [DecidableEq S]
    {M : Matrix S S ℝ} (hM : IsStochasticMatrix M) :
    IsStochasticMatrix (edgeTransitionMatrix M) := by
  rw [isStochasticMatrix_iff]
  refine ⟨fun p q ↦ by rw [edgeTransitionMatrix_apply]; split_ifs <;> [exact hM.nonneg _ _; rfl],
    fun p ↦ ?_⟩
  rw [Fintype.sum_prod_type]
  simp only [edgeTransitionMatrix_apply]
  rw [Finset.sum_eq_single p.2 (fun x _ hx ↦ by simp [hx.symm])
    (fun hm ↦ absurd (Finset.mem_univ _) hm)]
  simp [hM.row_sum p.2]

theorem isProbDist_edgeInitDist {S : Type*} [Fintype S] {φ : S → ℝ} {M : Matrix S S ℝ}
    (hφ : IsProbDist φ) (hM : IsStochasticMatrix M) : IsProbDist (edgeInitDist φ M) := by
  rw [isProbDist_iff]
  refine ⟨fun p ↦ mul_nonneg (hφ.nonneg _) (hM.nonneg _ _), ?_⟩
  rw [Fintype.sum_prod_type]
  simp_rw [edgeInitDist_apply, ← Finset.mul_sum, hM.row_sum, mul_one]
  exact hφ.sum_eq_one

theorem isProbDist_edgeStationaryDist {S : Type*} [Fintype S] {π : S → ℝ} {M : Matrix S S ℝ}
    (hπ : IsProbDist π) (hM : IsStochasticMatrix M) : IsProbDist (edgeStationaryDist π M) :=
  isProbDist_edgeInitDist hπ hM

theorem isStationaryMeasure_edgeStationaryDist {S : Type*} [Fintype S] [DecidableEq S]
    {M : Matrix S S ℝ} {π : S → ℝ} (hstat : IsStationaryMeasure M π) :
    IsStationaryMeasure (edgeTransitionMatrix M) (edgeStationaryDist π M) := by
  rw [isStationaryMeasure_iff]; ext q
  simp only [Matrix.vecMul, dotProduct, edgeStationaryDist_apply, edgeTransitionMatrix_apply]
  rw [Fintype.sum_prod_type]
  have hrow (a : S) :
      (∑ b : S, (π a * M a b) * (if b = q.1 then M q.1 q.2 else 0)) =
        (π a * M a q.1) * M q.1 q.2 := by
    rw [Finset.sum_eq_single q.1] <;> simp_all
  simp_rw [hrow, ← Finset.sum_mul]
  have hcol : ∑ a : S, π a * M a q.1 = π q.1 := by
    simpa [Matrix.vecMul, dotProduct] using congrFun ((isStationaryMeasure_iff M π).mp hstat) q.1
  rw [hcol]

theorem hasLaw_edgeTraj_markovPathLaw {S : Type*} [Fintype S] [DecidableEq S]
    [MeasurableSpace S] [MeasurableSingletonClass S]
    {φ : S → ℝ} {M : Matrix S S ℝ} (hφ : IsProbDist φ) (hM : IsStochasticMatrix M) :
    HasLaw (fun ω t ↦ edgeTraj ω t)
      (markovPathLaw (isProbDist_edgeInitDist hφ hM) (isStochasticMatrix_edgeTransitionMatrix hM))
      (markovPathLaw hφ hM) := by
  have hX (t : ℕ) : AEMeasurable (fun ω : ℕ → S ↦ edgeTraj ω t) (markovPathLaw hφ hM) :=
    ((measurable_pi_apply t).prodMk (measurable_pi_apply (t + 1))).aemeasurable
  rw [markovPathLaw_def (isProbDist_edgeInitDist hφ hM)
    (isStochasticMatrix_edgeTransitionMatrix hM),
    TauCeti.Probability.hasLaw_markovChainLaw_iff_prefixLaw_singleton _ _ hX]
  intro n w
  rw [TauCeti.Probability.prefixLaw_singleton_eq_measure hX w]
  by_cases hcons : ∀ i : Fin n, (w i.castSucc).2 = (w i.succ).1
  · let w' : Fin (n + 2) → S := Fin.snoc (fun i ↦ (w i).1) (w (Fin.last n)).2
    have hw'_c (i : Fin (n + 1)) : w' i.castSucc = (w i).1 := by simp [w']
    have hw'_s (i : Fin (n + 1)) : w' i.succ = (w i).2 := by
      rcases Fin.eq_castSucc_or_eq_last i with ⟨j, rfl⟩ | rfl
      · rw [Fin.succ_castSucc, hw'_c, hcons j]
      · simp [w']
    have hset : {ω : ℕ → S | ∀ i : Fin (n + 1), edgeTraj ω i.1 = w i} =
        {ω : ℕ → S | ∀ j : Fin (n + 2), ω j.1 = w' j} := by
      ext ω; simp only [Set.mem_ofPred_eq, edgeTraj_apply, Prod.ext_iff]
      refine ⟨fun h j ↦ ?_, fun h i ↦ ⟨by simpa [hw'_c i] using h i.castSucc,
        by simpa [hw'_s i] using h i.succ⟩⟩
      rcases Fin.eq_castSucc_or_eq_last j with ⟨i, rfl⟩ | rfl
      · simpa [hw'_c i] using (h i).1
      · simpa [w'] using (h (Fin.last n)).2
    rw [hset, ← TauCeti.Probability.prefixLaw_singleton_eq_measure
      (fun t ↦ (measurable_pi_apply t).aemeasurable) w',
      markovPathLaw_def hφ hM, Measure.markovChainLaw_prefixLaw_singleton,
      PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton (w' 0)),
      PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton (w 0)),
      IsProbDist.toPMF_apply, IsProbDist.toPMF_apply]
    simp only [stochasticKernel_apply_singleton, edgeInitDist_apply, edgeTransitionMatrix_apply]
    have hw'0 : w' 0 = (w 0).1 := by
      simpa using hw'_c 0
    have hw'c0 : w' (Fin.castSucc 0) = (w 0).1 := hw'_c 0
    have hw's0 : w' (Fin.succ 0) = (w 0).2 := hw'_s 0
    rw [Fin.prod_univ_succ, ← mul_assoc, ← ENNReal.ofReal_mul (hφ.nonneg _), hw'0, hw'c0, hw's0]
    congr 1
    exact Finset.prod_congr rfl fun i _ ↦ by
      rw [ite_eq_left_iff.mpr fun hne ↦ absurd (hcons i) hne, hw'_c i.succ, hw'_s i.succ]
  · push Not at hcons; obtain ⟨i₀, hi₀⟩ := hcons
    have hemp : {ω : ℕ → S | ∀ i : Fin (n + 1), edgeTraj ω i.1 = w i} = ∅ := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]; intro h
      have h1 := congrArg Prod.snd (h i₀.castSucc)
      have h2 := congrArg Prod.fst (h i₀.succ)
      simp only [edgeTraj_apply, Fin.val_castSucc, Fin.val_succ] at h1 h2
      exact hi₀ (h1.symm.trans h2)
    rw [hemp, measure_empty]
    exact (mul_eq_zero.mpr (Or.inr (Finset.prod_eq_zero (Finset.mem_univ i₀) (by
      simp [stochasticKernel_apply_singleton, edgeTransitionMatrix_apply, hi₀])))).symm

theorem map_edgeTraj_markovPathLaw {S : Type*} [Fintype S] [DecidableEq S]
    [MeasurableSpace S] [MeasurableSingletonClass S]
    {φ : S → ℝ} {M : Matrix S S ℝ} (hφ : IsProbDist φ) (hM : IsStochasticMatrix M) :
    (markovPathLaw hφ hM).map edgeTraj =
      markovPathLaw (isProbDist_edgeInitDist hφ hM) (isStochasticMatrix_edgeTransitionMatrix hM) :=
  (hasLaw_edgeTraj_markovPathLaw hφ hM).map_eq

theorem edgeTransitionMatrix_pow_succ_apply {S : Type*} [Fintype S] [DecidableEq S]
    (M : Matrix S S ℝ) :
    ∀ (t : ℕ) (s a s' a' : S),
      (edgeTransitionMatrix M ^ (t + 1)) (s, a) (s', a') = (M ^ t) a s' * M s' a'
  | 0, s, a, s', a' => by
    rw [pow_one, pow_zero, edgeTransitionMatrix_apply, Matrix.one_apply]; split_ifs <;> simp
  | t + 1, s, a, s', a' => by
    rw [pow_succ (edgeTransitionMatrix M) (t + 1), Matrix.mul_apply, Fintype.sum_prod_type]
    have hterm (q1 q2 : S) :
        (edgeTransitionMatrix M ^ (t + 1)) (s, a) (q1, q2) *
            edgeTransitionMatrix M (q1, q2) (s', a') =
          if q2 = s' then (M ^ t) a q1 * M q1 s' * M s' a' else 0 := by
      rw [edgeTransitionMatrix_pow_succ_apply M t s a q1 q2, edgeTransitionMatrix_apply]
      split_ifs with h
      · subst h; ring
      · simp
    simp_rw [hterm]; simp [pow_succ, Matrix.mul_apply, ← Finset.sum_mul]

theorem maxTvDist_edgeTransitionMatrix_le {S : Type*} [Fintype S] [DecidableEq S]
    {M : Matrix S S ℝ} {π : S → ℝ} (hM : IsStochasticMatrix M) (T : ℕ) :
    (edgeTransitionMatrix M).maxTvDist (edgeStationaryDist π M) (T + 1) ≤ M.maxTvDist π T := by
  refine Matrix.maxTvDist_le_of_forall (Matrix.maxTvDist_nonneg M π T) fun ν hν ↦ ?_
  let ν₂ : S → ℝ := fun b ↦ ∑ a : S, ν (a, b)
  have hν₂ : IsProbDist ν₂ := isProbDist_iff.mpr
    ⟨fun b ↦ Finset.sum_nonneg fun a _ ↦ hν.nonneg (a, b),
     by rw [Finset.sum_comm, ← Fintype.sum_prod_type]; exact hν.sum_eq_one⟩
  have hvec (s' a' : S) :
      (ν ᵥ* edgeTransitionMatrix M ^ (T + 1)) (s', a') = (ν₂ ᵥ* M ^ T) s' * M s' a' := by
    simp only [Matrix.vecMul, dotProduct, Fintype.sum_prod_type,
      edgeTransitionMatrix_pow_succ_apply M T]
    rw [Finset.sum_comm, Finset.sum_mul]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    simp_rw [← mul_assoc, ← Finset.sum_mul, mul_assoc]; rfl
  have htv : tvDistVec (ν ᵥ* edgeTransitionMatrix M ^ (T + 1)) (edgeStationaryDist π M) =
      tvDistVec (ν₂ ᵥ* M ^ T) π := by
    rw [tvDistVec_apply, tvDistVec_apply, Fintype.sum_prod_type]
    refine congrArg _ (Finset.sum_congr rfl fun s' _ ↦ ?_)
    have hterm (a' : S) :
        |(ν ᵥ* edgeTransitionMatrix M ^ (T + 1)) (s', a') - edgeStationaryDist π M (s', a')| =
          |(ν₂ ᵥ* M ^ T) s' - π s'| * M s' a' := by
      rw [hvec s' a', edgeStationaryDist_apply, ← sub_mul, abs_mul,
        abs_of_nonneg (hM.nonneg s' a')]
    simp_rw [hterm, ← Finset.mul_sum, hM.row_sum s', mul_one]
  exact htv ▸ Matrix.tvDistVec_vecMul_pow_le_maxTvDist M π T hν₂

theorem maxTvDist_add_le_two_mul {S : Type*} [Fintype S] [DecidableEq S]
    {M : Matrix S S ℝ} {π : S → ℝ} (hM : IsStochasticMatrix M) (hπ : IsProbDist π)
    (hstat : IsStationaryMeasure M π) (t₁ t₂ : ℕ) :
    M.maxTvDist π (t₁ + t₂) ≤ 2 * M.maxTvDist π t₁ * M.maxTvDist π t₂ := by
  refine Matrix.maxTvDist_le_of_forall (mul_nonneg (mul_nonneg zero_le_two
    (Matrix.maxTvDist_nonneg M π t₁)) (Matrix.maxTvDist_nonneg M π t₂)) fun ν₀ hν₀ ↦ ?_
  let μ : S → ℝ := ν₀ ᵥ* M ^ t₁
  have hμ : IsProbDist μ := (hM.pow t₁).vecMul_isProbDist hν₀
  have hstat₂ : π ᵥ* M ^ t₂ = π := (isStationaryMeasure_iff (M ^ t₂) π).mp (hstat.pow t₂)
  rw [pow_add, ← Matrix.vecMul_vecMul]
  let δp : S → ℝ := fun x ↦ max (μ x - π x) 0
  let δm : S → ℝ := fun x ↦ max (π x - μ x) 0
  let c : ℝ := ∑ x : S, δp x
  have hc_nn : 0 ≤ c := Finset.sum_nonneg fun x _ ↦ le_max_right _ _
  have hdiff (x : S) : μ x - π x = δp x - δm x := by
    dsimp [δp, δm]; rcases le_total (π x) (μ x) with h | h <;> simp [h]
  have habs (x : S) : |μ x - π x| = δp x + δm x := by
    dsimp [δp, δm]; rcases le_total (π x) (μ x) with h | h <;>
      [rw [abs_of_nonneg (by linarith), max_eq_left (by linarith), max_eq_right (by linarith),
        add_zero];
       rw [abs_of_nonpos (by linarith), max_eq_right (by linarith), max_eq_left (by linarith),
        zero_add, neg_sub]]
  have hsum_m : ∑ x : S, δm x = c := by
    have h0 : ∑ x : S, (δp x - δm x) = 0 := by
      simp_rw [← hdiff, Finset.sum_sub_distrib, hμ.sum_eq_one, hπ.sum_eq_one, sub_self]
    rw [Finset.sum_sub_distrib] at h0; linarith
  have hc_tv : c = tvDistVec μ π := by
    rw [tvDistVec_apply]; simp_rw [habs, Finset.sum_add_distrib]; linarith
  have hvec_diff : tvDistVec (μ ᵥ* M ^ t₂) π ≤ 2 * tvDistVec μ π * M.maxTvDist π t₂ := by
    rcases eq_or_lt_of_le hc_nn with hc0 | hc_pos
    · have hμ_eq : μ = π := tvDistVec_eq_zero_iff.mp (hc_tv.symm.trans hc0.symm)
      rw [hμ_eq, hstat₂, tvDistVec_self]
      exact mul_nonneg (mul_nonneg zero_le_two le_rfl) (Matrix.maxTvDist_nonneg M π t₂)
    · let p₁ : S → ℝ := fun x ↦ δp x / c; let p₂ : S → ℝ := fun x ↦ δm x / c
      have hp₁ : IsProbDist p₁ := isProbDist_iff.mpr ⟨fun x ↦ div_nonneg (le_max_right _ _)
        hc_pos.le, by rw [← Finset.sum_div, div_self hc_pos.ne']⟩
      have hp₂ : IsProbDist p₂ := isProbDist_iff.mpr ⟨fun x ↦ div_nonneg (le_max_right _ _)
        hc_pos.le, by rw [← Finset.sum_div, hsum_m, div_self hc_pos.ne']⟩
      have hentry (y : S) : (μ ᵥ* M ^ t₂) y - π y =
          c * ((p₁ ᵥ* M ^ t₂) y - (p₂ ᵥ* M ^ t₂) y) := by
        rw [← hstat₂]; simp only [Matrix.vecMul, dotProduct, p₁, p₂]
        rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [← sub_mul, hdiff x, ← sub_mul]; field_simp [hc_pos.ne']
      have htv_eq : tvDistVec (μ ᵥ* M ^ t₂) π = c * tvDistVec (p₁ ᵥ* M ^ t₂) (p₂ ᵥ* M ^ t₂) := by
        rw [tvDistVec_apply, tvDistVec_apply]
        simp_rw [hentry, abs_mul, abs_of_pos hc_pos, ← Finset.mul_sum]; ring
      have htri : tvDistVec (p₁ ᵥ* M ^ t₂) (p₂ ᵥ* M ^ t₂) ≤ 2 * M.maxTvDist π t₂ := by
        linarith [tvDistVec_triangle (p₁ ᵥ* M ^ t₂) π (p₂ ᵥ* M ^ t₂),
          tvDistVec_comm π (p₂ ᵥ* M ^ t₂), Matrix.tvDistVec_vecMul_pow_le_maxTvDist M π t₂ hp₁,
          Matrix.tvDistVec_vecMul_pow_le_maxTvDist M π t₂ hp₂]
      rw [htv_eq, ← hc_tv]
      exact (mul_le_mul_of_nonneg_left htri hc_pos.le).trans_eq (by ring)
  exact hvec_diff.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Matrix.tvDistVec_vecMul_pow_le_maxTvDist M π t₁ hν₀) zero_le_two)
    (Matrix.maxTvDist_nonneg M π t₂))

theorem maxTvDist_mul_le {S : Type*} [Fintype S] [DecidableEq S]
    {M : Matrix S S ℝ} {π : S → ℝ} (hM : IsStochasticMatrix M) (hπ : IsProbDist π)
    (hstat : IsStationaryMeasure M π) {T : ℕ} (hmix : M.maxTvDist π T ≤ 1 / 8) :
    ∀ r : ℕ, M.maxTvDist π (r * T) ≤ (1 / 4 : ℝ) ^ r
  | 0 => by
    rw [zero_mul, pow_zero]
    exact Matrix.maxTvDist_le_of_forall zero_le_one fun ν hν ↦ by
      rw [pow_zero, Matrix.vecMul_one]; exact tvDistVec_le_one hν hπ
  | r + 1 => by
    rw [Nat.add_mul, one_mul, pow_succ]
    refine (maxTvDist_add_le_two_mul hM hπ hstat (r * T) T).trans ?_
    exact (mul_le_mul (mul_le_mul_of_nonneg_left (maxTvDist_mul_le hM hπ hstat hmix r) zero_le_two)
      hmix (Matrix.maxTvDist_nonneg M π T) (by positivity)).trans_eq (by ring)

private theorem sum_finitePathWeight_cast {S : Type*} [Fintype S] (φ : S → ℝ)
    (M : Matrix S S ℝ) {a b : ℕ} (hab : a = b) (F : (Fin (a + 1) → S) → ℝ)
    (G : (Fin (b + 1) → S) → ℝ)
    (hFG : ∀ p : Fin (b + 1) → S, F (fun i ↦ p (Fin.cast (congrArg (· + 1) hab) i)) = G p) :
    (∑ p : Fin (a + 1) → S, finitePathWeight φ M p * F p) =
      ∑ p : Fin (b + 1) → S, finitePathWeight φ M p * G p := by
  subst hab; exact Finset.sum_congr rfl fun p _ ↦ by rw [← hFG p]; rfl

private theorem sum_finitePathWeight_cons {S : Type*} [Fintype S] (φ : S → ℝ)
    (M : Matrix S S ℝ) (m : ℕ) (G : (Fin (m + 1) → S) → ℝ) :
    (∑ p : Fin (m + 2) → S, finitePathWeight φ M p * G (fun i : Fin (m + 1) ↦ p i.succ)) =
      ∑ q : Fin (m + 1) → S, finitePathWeight (φ ᵥ* M) M q * G q := by
  rw [← (Fin.consEquiv (fun _ : Fin (m + 2) ↦ S)).sum_comp, Fintype.sum_prod_type,
    Finset.sum_comm]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  let r (x : S) : Fin (m + 2) → S := Fin.consEquiv (fun _ : Fin (m + 2) ↦ S) (x, q)
  have hterm (x : S) : finitePathWeight φ M (r x) * G (fun i : Fin (m + 1) ↦ r x i.succ) =
      (φ x * M x (q 0)) * ((∏ i : Fin m, M (q i.castSucc) (q i.succ)) * G q) := by
    have hr0 : r x 0 = x := by simp [r]
    have hrs (i : Fin (m + 1)) : r x i.succ = q i := by simp [r]
    have hr_eq : (fun i : Fin (m + 1) ↦ r x i.succ) = q := funext hrs
    rw [finitePathWeight_def, Fin.prod_univ_succ, hr_eq, hr0, Fin.castSucc_zero, hr0, hrs 0]
    have hprod : (∏ i : Fin m, M (r x i.succ.castSucc) (r x i.succ.succ)) =
        ∏ i : Fin m, M (q i.castSucc) (q i.succ) :=
      Finset.prod_congr rfl fun i _ ↦ by rw [← Fin.succ_castSucc, hrs, hrs]
    rw [hprod]; ring
  change (∑ x : S, finitePathWeight φ M (r x) * G (fun i : Fin (m + 1) ↦ r x i.succ)) = _
  simp_rw [hterm, ← Finset.sum_mul, finitePathWeight_def, Matrix.vecMul, dotProduct, mul_assoc]

private theorem sum_finitePathWeight_shift {S : Type*} [Fintype S] [DecidableEq S] (φ : S → ℝ)
    (M : Matrix S S ℝ) (m : ℕ) :
    ∀ (t₀ : ℕ) (G : (Fin (m + 1) → S) → ℝ),
      (∑ p : Fin (t₀ + m + 1) → S,
          finitePathWeight φ M p * G (fun i : Fin (m + 1) ↦ p ⟨t₀ + i.1, by omega⟩)) =
        ∑ q : Fin (m + 1) → S, finitePathWeight (φ ᵥ* M ^ t₀) M q * G q
  | 0, G => by
    rw [pow_zero, Matrix.vecMul_one]
    exact sum_finitePathWeight_cast φ M (Nat.zero_add m) _ G fun p ↦
      congrArg G (funext fun i ↦ congrArg p (Fin.ext (Nat.zero_add i.1)))
  | t₀ + 1, G => by
    let G' : (Fin (t₀ + m + 1) → S) → ℝ :=
      fun q ↦ G (fun i : Fin (m + 1) ↦ q ⟨t₀ + i.1, by omega⟩)
    have hcast := sum_finitePathWeight_cast φ M (by omega : t₀ + 1 + m = t₀ + m + 1)
      (fun p ↦ G (fun i : Fin (m + 1) ↦ p ⟨t₀ + 1 + i.1, by omega⟩))
      (fun p ↦ G' (fun i : Fin (t₀ + m + 1) ↦ p i.succ)) fun p ↦
        congrArg G (funext fun i ↦ congrArg p (Fin.ext (by dsimp [G']; omega)))
    rw [hcast, sum_finitePathWeight_cons φ M (t₀ + m) G',
      sum_finitePathWeight_shift (φ ᵥ* M) M m t₀ G, pow_succ', Matrix.vecMul_vecMul]

theorem hasLaw_shift_markovPathLaw {S : Type*} [Fintype S] [DecidableEq S]
    [MeasurableSpace S] [MeasurableSingletonClass S]
    {φ : S → ℝ} {M : Matrix S S ℝ} (hφ : IsProbDist φ) (hM : IsStochasticMatrix M) (t₀ : ℕ) :
    HasLaw (fun ω k ↦ ω (t₀ + k)) (markovPathLaw ((hM.pow t₀).vecMul_isProbDist hφ) hM)
      (markovPathLaw hφ hM) := by
  have hX (k : ℕ) : AEMeasurable (fun ω : ℕ → S ↦ ω (t₀ + k)) (markovPathLaw hφ hM) :=
    (measurable_pi_apply (t₀ + k)).aemeasurable
  rw [markovPathLaw_def ((hM.pow t₀).vecMul_isProbDist hφ) hM,
    TauCeti.Probability.hasLaw_markovChainLaw_iff_prefixLaw_singleton _ _ hX]
  intro n w
  have hpre : TauCeti.Probability.prefixLaw (markovPathLaw hφ hM) (fun k ω ↦ ω (t₀ + k))
      (n + 1) {w} =
      ENNReal.ofReal ((markovPathLaw hφ hM).real
        {ω | ∀ i : Fin (n + 1), ω (t₀ + i.1) = w i}) := by
    rw [TauCeti.Probability.prefixLaw_singleton_eq_measure hX w, measureReal_def,
      ENNReal.ofReal_toReal (measure_ne_top _ _)]
  have hset : {ω : ℕ → S | ∀ i : Fin (n + 1), ω (t₀ + i.1) = w i} =
      {ω : ℕ → S | (fun i : Fin (t₀ + n + 1) ↦ ω i.1) ∈
        {p : Fin (t₀ + n + 1) → S | (fun i : Fin (n + 1) ↦ p ⟨t₀ + i.1, by omega⟩) ∈ ({w} :
          Set (Fin (n + 1) → S))}} := by
    ext ω; simp [Set.mem_ofPred_eq, funext_iff]
  have hreal : (markovPathLaw hφ hM).real {ω | ∀ i : Fin (n + 1), ω (t₀ + i.1) = w i} =
      finitePathWeight (φ ᵥ* M ^ t₀) M w := by
    rw [hset, measureReal_markovPathLaw_prefix hφ hM (t₀ + n)]
    let G : (Fin (n + 1) → S) → ℝ := Set.indicator {w} fun _ ↦ 1
    have hind (p : Fin (t₀ + n + 1) → S) :
        Set.indicator {p | (fun i : Fin (n + 1) ↦ p ⟨t₀ + i.1, by omega⟩) ∈ ({w} : Set _)}
          (finitePathWeight φ M) p =
          finitePathWeight φ M p * G (fun i : Fin (n + 1) ↦ p ⟨t₀ + i.1, by omega⟩) := by
      by_cases h : (fun i : Fin (n + 1) ↦ p ⟨t₀ + i.1, by omega⟩) = w <;> simp [G, h]
    simp_rw [hind, sum_finitePathWeight_shift φ M n t₀ G, G, Set.indicator_apply]; simp
  rw [hpre, hreal, finitePathWeight_def,
    ENNReal.ofReal_mul (((hM.pow t₀).vecMul_isProbDist hφ).nonneg _),
    ENNReal.ofReal_prod_of_nonneg fun i _ ↦ hM.nonneg _ _,
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton (w 0)), IsProbDist.toPMF_apply]
  simp

theorem map_shift_markovPathLaw {S : Type*} [Fintype S] [DecidableEq S]
    [MeasurableSpace S] [MeasurableSingletonClass S]
    {φ : S → ℝ} {M : Matrix S S ℝ} (hφ : IsProbDist φ) (hM : IsStochasticMatrix M) (t₀ : ℕ) :
    (markovPathLaw hφ hM).map (fun ω k ↦ ω (t₀ + k)) =
      markovPathLaw ((hM.pow t₀).vecMul_isProbDist hφ) hM :=
  (hasLaw_shift_markovPathLaw hφ hM t₀).map_eq

private theorem sum_finitePathWeight_init_single {S : Type*} [Fintype S] [DecidableEq S]
    {M : Matrix S S ℝ} (hM : IsStochasticMatrix M) (x : S) :
    ∀ m : ℕ, (∑ p : Fin (m + 1) → S, (if p 0 = x then 1 else 0) *
      ∏ i : Fin m, M (p i.castSucc) (p i.succ)) = 1
  | 0 => by rw [← (Equiv.funUnique (Fin 1) S).symm.sum_comp]; simp
  | m + 1 => by
    have h1 := sum_finitePathWeight_succ (fun s ↦ if s = x then (1 : ℝ) else 0) M m (fun _ _ ↦ 1)
    simp only [mul_one, finitePathWeight_def, hM.row_sum] at h1
    exact (h1.trans (Finset.sum_congr rfl fun _ _ ↦ by ring)).trans
      (sum_finitePathWeight_init_single hM x m)

private theorem abs_measureReal_prefix_sub_le_two_mul_tvDistVec {S : Type*} [Fintype S]
    [DecidableEq S] [MeasurableSpace S] [MeasurableSingletonClass S]
    {M : Matrix S S ℝ} {ψ π : S → ℝ} (hM : IsStochasticMatrix M) (hψ : IsProbDist ψ)
    (hπ : IsProbDist π) (m : ℕ) (E : Set (Fin (m + 1) → S)) :
    |(markovPathLaw hψ hM).real {ω | (fun i : Fin (m + 1) ↦ ω i.1) ∈ E} -
        (markovPathLaw hπ hM).real {ω | (fun i : Fin (m + 1) ↦ ω i.1) ∈ E}| ≤
      2 * tvDistVec ψ π := by
  classical
  rw [measureReal_markovPathLaw_prefix hψ hM m E, measureReal_markovPathLaw_prefix hπ hM m E,
    ← Finset.sum_sub_distrib]
  have hterm (p : Fin (m + 1) → S) :
      |E.indicator (finitePathWeight ψ M) p - E.indicator (finitePathWeight π M) p| ≤
        ∑ x : S, |ψ x - π x| * ((if p 0 = x then (1 : ℝ) else 0) *
          ∏ i : Fin m, M (p i.castSucc) (p i.succ)) := by
    have hsp : |ψ (p 0) - π (p 0)| * ∏ i : Fin m, M (p i.castSucc) (p i.succ) =
        ∑ x : S, |ψ x - π x| * ((if p 0 = x then (1 : ℝ) else 0) *
          ∏ i : Fin m, M (p i.castSucc) (p i.succ)) := by
      rw [Finset.sum_eq_single (p 0)] <;> simp_all [eq_comm]
    rw [← hsp]
    by_cases hp : p ∈ E
    · simp only [Set.indicator_of_mem hp, finitePathWeight_def, ← sub_mul, abs_mul,
        abs_of_nonneg (Finset.prod_nonneg fun i _ ↦ hM.nonneg _ _)]; rfl
    · simp only [Set.indicator_of_notMem hp, sub_self, abs_zero]
      exact mul_nonneg (abs_nonneg _) (Finset.prod_nonneg fun i _ ↦ hM.nonneg _ _)
  calc |∑ p : Fin (m + 1) → S,
        (E.indicator (finitePathWeight ψ M) p - E.indicator (finitePathWeight π M) p)|
      ≤ ∑ p : Fin (m + 1) → S,
          |E.indicator (finitePathWeight ψ M) p - E.indicator (finitePathWeight π M) p| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ p : Fin (m + 1) → S, ∑ x : S, |ψ x - π x| * ((if p 0 = x then (1 : ℝ) else 0) *
          ∏ i : Fin m, M (p i.castSucc) (p i.succ)) := Finset.sum_le_sum fun p _ ↦ hterm p
    _ = 2 * tvDistVec ψ π := by
        rw [Finset.sum_comm, tvDistVec_apply]
        simp_rw [← Finset.mul_sum, sum_finitePathWeight_init_single hM _ m, mul_one]; ring

end LiftedEdgeChain

/-- Rank-one transition matrix with every row equal to `π`. -/
def rankOneChain' {k : ℕ} (π : Fin k → ℝ) : Matrix (Fin k) (Fin k) ℝ :=
  Matrix.of fun _ s' ↦ π s'

theorem rankOneChain'_def {k : ℕ} (π : Fin k → ℝ) :
    rankOneChain' π = Matrix.of fun _ s' ↦ π s' := by rfl

@[simp]
theorem rankOneChain'_apply {k : ℕ} (π : Fin k → ℝ) (s s' : Fin k) :
    rankOneChain' π s s' = π s' := by rfl

theorem rankOneChain'_props {k : ℕ} {π : Fin k → ℝ} (hπ : IsProbDist π)
    (hpos : ∀ s : Fin k, 0 < π s) :
    IsStochasticMatrix (rankOneChain' π) ∧ IsReversibleMeasure (rankOneChain' π) π ∧
      IsStationaryMeasure (rankOneChain' π) π ∧ (rankOneChain' π).IsIrreducible ∧
      (rankOneChain' π).IsAperiodic ∧ (rankOneChain' π).maxTvDist π 1 = 0 := by
  have hM : IsStochasticMatrix (rankOneChain' π) :=
    (isStochasticMatrix_iff _).mpr ⟨fun _ s' ↦ hπ.nonneg s', fun _ ↦ hπ.sum_eq_one⟩
  have hrev : IsReversibleMeasure (rankOneChain' π) π := fun _ _ ↦ by
    rw [rankOneChain'_apply, rankOneChain'_apply]; ring
  have hpow : ∀ m : ℕ, 1 ≤ m → rankOneChain' π ^ m = rankOneChain' π := fun m hm ↦ by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
    induction d with
    | zero => simp
    | succ d ih =>
      rw [Nat.add_succ, pow_succ, ih (Nat.le_add_right 1 d)]
      ext i j; simp [Matrix.mul_apply, rankOneChain'_apply, ← Finset.sum_mul, hπ.sum_eq_one]
  refine ⟨hM, hrev, hrev.isStationaryMeasure hM,
    (Matrix.isIrreducible_iff_forall_hasAccess fun _ j ↦ (hpos j).le).mpr
      fun _ j ↦ Matrix.hasAccess_of_pos (hpos j),
    (Matrix.isAperiodic_iff _).mpr fun x ↦ ⟨1, fun m hm ↦ by rw [hpow m hm]; exact hpos x⟩,
    le_antisymm (Matrix.maxTvDist_le_of_forall le_rfl fun ν hν ↦ by
      rw [show ν ᵥ* rankOneChain' π ^ 1 = π from by
        ext y; simp [pow_one, Matrix.vecMul, dotProduct, rankOneChain'_apply, ← Finset.sum_mul,
          hν.sum_eq_one], tvDistVec_self]) (Matrix.maxTvDist_nonneg _ _ _)⟩

/-- Measurability of the finite prefix projection `ω ↦ (ω 0, …, ω N)`. -/
theorem measurable_prefix {S : Type*} [MeasurableSpace S] (N : ℕ) :
    Measurable (fun (ω : ℕ → S) (i : Fin (N + 1)) ↦ ω i.1) :=
  measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.1

/-! ### 2. Missing Transition Mass Concentration (Lemma D.7) -/

section MissingMass

private theorem empTransitionMatrix_eq_zero_iff {k N : ℕ} (a : Fin (N + 1) → Fin k)
    (s s' : Fin k) : empTransitionMatrix a s s' = 0 ↔ transitionPairCount a s s' = 0 := by
  rw [empTransitionMatrix_apply, div_eq_zero_iff]
  refine ⟨?_, fun h ↦ Or.inl (by simp [h])⟩
  rintro (h | h)
  · exact Nat.cast_eq_zero.mp h
  · exact Nat.eq_zero_of_le_zero
      ((Nat.cast_eq_zero.mp h) ▸ transitionPairCount_le_transitionVisitCount a s s')

/-- Counterexample showing that without assuming either stationary start `X₀ ~ π` or a burn-in
prefix, an irreducible, aperiodic, reversible 1-step-mixing chain on `Fin 2` started
deterministically at state `0` satisfies `P[M̂(0 | 1) = 0] = 1 > exp(-c N π(1) M(0 | 1) / T)`
for `N = 1` and all `c > 0`, `T ≥ 1`. -/
theorem errata_missing_mass_nonstationary_counterexample :
    ∃ (M : Matrix (Fin 2) (Fin 2) ℝ) (π φ : Fin 2 → ℝ)
      (hM : IsStochasticMatrix M) (hφ : IsProbDist φ),
      IsProbDist π ∧ M.IsIrreducible ∧ M.IsAperiodic ∧ IsReversibleMeasure M π ∧
      IsStationaryMeasure M π ∧ (∀ s, 0 < π s) ∧ M.maxTvDist π 1 = 0 ∧
      ∀ {c : ℝ} {T : ℕ}, 0 < c → 0 < T →
        Real.exp (-c * (1 : ℝ) * π 1 * M 1 0 / (T : ℝ)) <
          (markovPathLaw hφ hM).real
            {ω | empTransitionMatrix (fun i : Fin 2 ↦ ω i.1) 1 0 = 0} := by
  let π : Fin 2 → ℝ := fun _ ↦ 1 / 2
  have hpos : ∀ s : Fin 2, 0 < π s := fun _ ↦ by norm_num [π]
  have hπ : IsProbDist π := isProbDist_iff.mpr ⟨fun s ↦ (hpos s).le, by norm_num [π]⟩
  let φ : Fin 2 → ℝ := fun s ↦ if s = 0 then 1 else 0
  have hφ : IsProbDist φ :=
    isProbDist_iff.mpr ⟨fun s ↦ by dsimp [φ]; split_ifs <;> norm_num, by simp [φ]⟩
  obtain ⟨hM, hrev, hstat, hirr, hap, htv0⟩ := rankOneChain'_props hπ hpos
  refine ⟨rankOneChain' π, π, φ, hM, hφ, hπ, hirr, hap, hrev, hstat, hpos, htv0,
    @fun c T hc hT ↦ ?_⟩
  have hsub :
      {ω : ℕ → Fin 2 | (fun i : Fin 1 ↦ ω i.1) ∈ ({fun _ ↦ 0} : Set (Fin 1 → Fin 2))} ⊆
      {ω : ℕ → Fin 2 | empTransitionMatrix (fun i : Fin 2 ↦ ω i.1) 1 0 = 0} := fun ω hω ↦ by
    have h0 : ω 0 = 0 := congrFun hω 0
    have hv : transitionVisitCount (fun i : Fin 2 ↦ ω i.1) 1 = 0 := by
      rw [transitionVisitCount_def]
      simp [h0]
    simp [empTransitionMatrix_apply, hv]
  have hp0 : (markovPathLaw hφ hM).real
      {ω : ℕ → Fin 2 | (fun i : Fin 1 ↦ ω i.1) ∈ ({fun _ ↦ 0} : Set (Fin 1 → Fin 2))} = 1 := by
    rw [measureReal_markovPathLaw_prefix hφ hM 0 ({fun _ ↦ 0} : Set _),
      Finset.sum_eq_single (fun _ : Fin 1 ↦ (0 : Fin 2))
        (fun _ _ hq ↦ Set.indicator_of_notMem hq _) (fun hm ↦ absurd (Finset.mem_univ _) hm)]
    simp [finitePathWeight_def, φ]
  rw [le_antisymm measureReal_le_one (hp0 ▸ measureReal_mono hsub)]
  refine Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos ?_ (Nat.cast_pos.mpr hT))
  have hpos_val : 0 < c * (1 : ℝ) * π 1 * rankOneChain' π 1 0 := by
    rw [rankOneChain'_apply]; dsimp [π]; positivity
  linarith

/-- Joint missing-mass tail under stationary start: for a stationary Markov chain `(π, M)` mixing
at horizon `T` (`M.maxTvDist π T ≤ 1 / 8`), the probability that every edge `e ∈ ℰ` goes
unobserved in `N` transitions is at most
`∏ e ∈ ℰ, exp (-N * π(e.1) * M(e.1, e.2) / (544 * (T + 1)))`. -/
theorem missing_mass_joint_tail_le {k N T : ℕ} (_hN : 1 ≤ N) (_hT : 0 < T)
    {M : Matrix (Fin k) (Fin k) ℝ} {π : Fin k → ℝ}
    (hM : IsStochasticMatrix M) (hπ : IsProbDist π) (hstat : IsStationaryMeasure M π)
    (hmix : M.maxTvDist π T ≤ 1 / 8) (ℰ : Finset (Fin k × Fin k)) :
    (markovPathLaw hπ hM).real
        {ω | ∀ e ∈ ℰ, empTransitionMatrix (fun i : Fin (N + 1) ↦ ω i.1) e.1 e.2 = 0} ≤
      ∏ e ∈ ℰ, Real.exp (-(N : ℝ) * π e.1 * M e.1 e.2 / (544 * ((T + 1 : ℕ) : ℝ))) := by
  let f_ℰ : Fin k × Fin k → ℝ := fun e ↦ if e ∈ ℰ then 1 else 0
  have hμ : ∑ e : Fin k × Fin k, edgeStationaryDist π M e * f_ℰ e =
      ∑ e ∈ ℰ, π e.1 * M e.1 e.2 := by
    simp only [f_ℰ, mul_ite, mul_one, mul_zero, Finset.sum_ite_mem, Finset.univ_inter,
      edgeStationaryDist_apply]
  have hchern0 := markov_stationary_chernoff_lower (N := N) (T := T + 1) (f := f_ℰ)
    (isStochasticMatrix_edgeTransitionMatrix hM) (isProbDist_edgeStationaryDist hπ hM)
    (isStationaryMeasure_edgeStationaryDist hstat) (Nat.succ_pos T)
    ((maxTvDist_edgeTransitionMatrix_le hM T).trans hmix)
    (fun e ↦ by dsimp [f_ℰ]; split_ifs <;> norm_num) (by norm_num : (0 : ℝ) ≤ 1) le_rfl
  change (markovPathLaw (isProbDist_edgeStationaryDist hπ hM)
      (isStochasticMatrix_edgeTransitionMatrix hM)).real
      {η | ∑ i : Fin N, f_ℰ (η i.1) ≤
        (1 - 1) * (∑ e : Fin k × Fin k, edgeStationaryDist π M e * f_ℰ e) * (N : ℝ)} ≤
    Real.exp (-(1 : ℝ) ^ 2 * (∑ e : Fin k × Fin k, edgeStationaryDist π M e * f_ℰ e) * (N : ℝ) /
      (72 * ((T + 1 : ℕ) : ℝ))) at hchern0
  rw [sub_self, zero_mul, zero_mul, one_pow, neg_one_mul, hμ] at hchern0
  have hchern : (markovPathLaw (isProbDist_edgeStationaryDist hπ hM)
      (isStochasticMatrix_edgeTransitionMatrix hM)).real
      {η | ∑ i : Fin N, f_ℰ (η i.1) ≤ 0} ≤
    Real.exp (-(∑ e ∈ ℰ, π e.1 * M e.1 e.2) * (N : ℝ) / (544 * ((T + 1 : ℕ) : ℝ))) := by
    refine hchern0.trans (Real.exp_le_exp.mpr ?_)
    have hnn : 0 ≤ (∑ e ∈ ℰ, π e.1 * M e.1 e.2) * (N : ℝ) :=
      mul_nonneg (Finset.sum_nonneg fun e _ ↦ mul_nonneg (hπ.nonneg e.1) (hM.nonneg e.1 e.2))
        (Nat.cast_nonneg N)
    have hT1 : (0 : ℝ) < ((T + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos T)
    rw [neg_mul, neg_div, neg_div, neg_le_neg_iff]
    exact div_le_div_of_nonneg_left hnn (by positivity) (by linarith)
  have hsub : {ω : ℕ → Fin k | ∀ e ∈ ℰ,
        empTransitionMatrix (fun i : Fin (N + 1) ↦ ω i.1) e.1 e.2 = 0} ⊆
      edgeTraj ⁻¹' {η : ℕ → Fin k × Fin k | ∑ i : Fin N, f_ℰ (η i.1) ≤ 0} := fun ω hω ↦ by
    change ∑ i : Fin N, f_ℰ (edgeTraj ω i.1) ≤ 0
    have hzero (i : Fin N) : f_ℰ (edgeTraj ω i.1) = 0 := by
      dsimp [f_ℰ]; rw [ite_eq_right_iff]; intro hi
      have h0 := (empTransitionMatrix_eq_zero_iff
        (fun j : Fin (N + 1) ↦ ω j.1) (ω i.1) (ω (i.1 + 1))).mp (hω (edgeTraj ω i.1) hi)
      rw [transitionPairCount_def, Finset.sum_eq_zero_iff] at h0
      simpa using h0 i (Finset.mem_univ i)
    simp_rw [hzero, Finset.sum_const_zero, le_rfl]
  have hmap : (markovPathLaw hπ hM).real
        (edgeTraj ⁻¹' {η : ℕ → Fin k × Fin k | ∑ i : Fin N, f_ℰ (η i.1) ≤ 0}) =
      (markovPathLaw (isProbDist_edgeStationaryDist hπ hM)
        (isStochasticMatrix_edgeTransitionMatrix hM)).real
        {η : ℕ → Fin k × Fin k | ∑ i : Fin N, f_ℰ (η i.1) ≤ 0} := by
    have hm_edge : Measurable (edgeTraj (S := Fin k)) :=
      measurable_pi_iff.mpr fun t ↦ (measurable_pi_apply t).prodMk (measurable_pi_apply (t + 1))
    have hm_set : MeasurableSet {η : ℕ → Fin k × Fin k | ∑ i : Fin N, f_ℰ (η i.1) ≤ 0} :=
      measurableSet_le (Finset.measurable_sum Finset.univ fun (i : Fin N) _ ↦
        (Measurable.of_discrete (f := f_ℰ)).comp (measurable_pi_apply i.1)) measurable_const
    rw [Measure.real, ← Measure.map_apply hm_edge hm_set, map_edgeTraj_markovPathLaw hπ hM]
    rfl
  have hexp_arg : -(∑ e ∈ ℰ, π e.1 * M e.1 e.2) * (N : ℝ) / (544 * ((T + 1 : ℕ) : ℝ)) =
      ∑ e ∈ ℰ, -(N : ℝ) * π e.1 * M e.1 e.2 / (544 * ((T + 1 : ℕ) : ℝ)) := by
    rw [neg_mul, Finset.sum_mul, neg_div, Finset.sum_div, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  exact (measureReal_mono hsub).trans (hmap.trans_le
    (hchern.trans_eq (by rw [hexp_arg, Real.exp_sum])))

/-- MGF domination under stationary start: for `t > 0`, the MGF of the stationary-weighted
missing mass is bounded by the product MGF of independent `Bernoulli(q_e)` variables with
`q_e = exp(-N * π(e.1) * M(e.1, e.2) / (544 * (T + 1)))`. -/
theorem missing_mass_mgf_le {k N T : ℕ} (hN : 1 ≤ N) (hT : 0 < T)
    {M : Matrix (Fin k) (Fin k) ℝ} {π : Fin k → ℝ}
    (hM : IsStochasticMatrix M) (hπ : IsProbDist π) (hstat : IsStationaryMeasure M π)
    (hmix : M.maxTvDist π T ≤ 1 / 8) {t : ℝ} (ht : 0 < t) :
    let q : Fin k × Fin k → ℝ :=
      fun e ↦ Real.exp (-(N : ℝ) * π e.1 * M e.1 e.2 / (544 * ((T + 1 : ℕ) : ℝ)))
    ∫ ω, Real.exp (t * ∑ s : Fin k, ∑ a : Fin k, π s * M s a *
          (if empTransitionMatrix (fun i : Fin (N + 1) ↦ ω i.1) s a = 0 then 1 else 0))
        ∂(markovPathLaw hπ hM) ≤
      ∏ e : Fin k × Fin k, (1 - q e + q e * Real.exp (t * (π e.1 * M e.1 e.2))) := by
  intro q
  let P := markovPathLaw hπ hM
  let w : Fin k × Fin k → ℝ := fun e ↦ π e.1 * M e.1 e.2
  let X : Fin k × Fin k → (ℕ → Fin k) → ℝ := fun e ω ↦
    if empTransitionMatrix (fun i : Fin (N + 1) ↦ ω i.1) e.1 e.2 = 0 then 1 else 0
  let c : Fin k × Fin k → ℝ := fun e ↦ Real.exp (t * w e) - 1
  have hc_nn (e : Fin k × Fin k) : 0 ≤ c e := by
    dsimp [c]; linarith [Real.one_le_exp
      (mul_nonneg ht.le (mul_nonneg (hπ.nonneg e.1) (hM.nonneg e.1 e.2)))]
  have hpt (ω : ℕ → Fin k) :
      Real.exp (t * ∑ s : Fin k, ∑ a : Fin k, π s * M s a *
          (if empTransitionMatrix (fun i : Fin (N + 1) ↦ ω i.1) s a = 0 then 1 else 0)) =
        ∑ ℰ ∈ (Finset.univ : Finset (Fin k × Fin k)).powerset,
          (∏ e ∈ ℰ, c e) * ∏ e ∈ ℰ, X e ω := by
    rw [(Fintype.sum_prod_type fun e : Fin k × Fin k ↦ w e * X e ω).symm, Finset.mul_sum,
      Real.exp_sum]
    have hfac (e : Fin k × Fin k) : Real.exp (t * (w e * X e ω)) = 1 + c e * X e ω := by
      dsimp only [X, c]; split_ifs <;> simp [mul_zero, mul_one]
    simp_rw [hfac, Finset.prod_one_add, Finset.prod_mul_distrib]
  let E_fin (ℰ : Finset (Fin k × Fin k)) : Set (Fin (N + 1) → Fin k) :=
    {q | ∀ e ∈ ℰ, empTransitionMatrix q e.1 e.2 = 0}
  let A (ℰ : Finset (Fin k × Fin k)) : Set (ℕ → Fin k) :=
    {ω | (fun i : Fin (N + 1) ↦ ω i.1) ∈ E_fin ℰ}
  have hA_ms (ℰ : Finset (Fin k × Fin k)) : MeasurableSet (A ℰ) :=
    (measurable_prefix N) (MeasurableSet.of_discrete (s := E_fin ℰ))
  have hprod_ind (ℰ : Finset (Fin k × Fin k)) (ω : ℕ → Fin k) :
      (∏ e ∈ ℰ, X e ω) = (A ℰ).indicator (fun _ ↦ (1 : ℝ)) ω := by
    by_cases hω : ω ∈ A ℰ
    · rw [Set.indicator_of_mem hω]
      exact Finset.prod_eq_one fun e he ↦ by
        dsimp [X]; rw [ite_eq_left_iff.mpr fun h ↦ absurd (hω e he) h]
    · rw [Set.indicator_of_notMem hω]
      change ¬ ∀ e ∈ ℰ, empTransitionMatrix (fun i : Fin (N + 1) ↦ ω i.1) e.1 e.2 = 0 at hω
      push Not at hω; obtain ⟨e, he, hne⟩ := hω
      exact Finset.prod_eq_zero he
        (by dsimp [X]; rw [ite_eq_right_iff.mpr fun h0 ↦ absurd h0 hne])
  have hint (ℰ : Finset (Fin k × Fin k)) :
      Integrable (fun ω ↦ (∏ e ∈ ℰ, c e) * ∏ e ∈ ℰ, X e ω) P := by
    simp_rw [hprod_ind]; exact ((integrable_const (1 : ℝ)).indicator (hA_ms ℰ)).const_mul _
  simp_rw [hpt]
  change ∫ ω, (∑ ℰ ∈ (Finset.univ : Finset (Fin k × Fin k)).powerset,
    (∏ e ∈ ℰ, c e) * ∏ e ∈ ℰ, X e ω) ∂P ≤ _
  rw [integral_finsetSum _ fun ℰ _ ↦ hint ℰ]
  calc ∑ ℰ ∈ (Finset.univ : Finset (Fin k × Fin k)).powerset,
        ∫ ω, (∏ e ∈ ℰ, c e) * ∏ e ∈ ℰ, X e ω ∂P
      = ∑ ℰ ∈ (Finset.univ : Finset (Fin k × Fin k)).powerset, (∏ e ∈ ℰ, c e) * P.real (A ℰ) :=
        Finset.sum_congr rfl fun ℰ _ ↦ by
          simp_rw [hprod_ind]
          rw [integral_const_mul, integral_indicator_const _ (hA_ms ℰ), smul_eq_mul, mul_one]
    _ ≤ ∑ ℰ ∈ (Finset.univ : Finset (Fin k × Fin k)).powerset, (∏ e ∈ ℰ, c e) * ∏ e ∈ ℰ, q e :=
        Finset.sum_le_sum fun ℰ _ ↦ mul_le_mul_of_nonneg_left
          (missing_mass_joint_tail_le hN hT hM hπ hstat hmix ℰ)
          (Finset.prod_nonneg fun e _ ↦ hc_nn e)
    _ = ∏ e : Fin k × Fin k, (1 - q e + q e * Real.exp (t * (π e.1 * M e.1 e.2))) := by
        simp_rw [← Finset.prod_mul_distrib, ← Finset.prod_one_add]
        exact Finset.prod_congr rfl fun e _ ↦ by dsimp [c, w]; ring

/-- Burn-in missing-mass tail for arbitrary initial distribution `φ`: discarding the first
`r * T` transitions yields an exponential missing-edge bound for the remaining `N - r * T`
transitions plus total-variation mixing error `2 * (1 / 4) ^ r`. -/
theorem missing_mass_burnin_single_le {k N T : ℕ} (hT : 0 < T)
    {M : Matrix (Fin k) (Fin k) ℝ} {π φ : Fin k → ℝ}
    (hM : IsStochasticMatrix M) (hπ : IsProbDist π) (hstat : IsStationaryMeasure M π)
    (hmix : M.maxTvDist π T ≤ 1 / 8) (hφ : IsProbDist φ) (r : ℕ) (s a : Fin k) :
    (markovPathLaw hφ hM).real
        {ω | empTransitionMatrix (fun i : Fin (N + 1) ↦ ω i.1) s a = 0} ≤
      Real.exp (-((N - r * T : ℕ) : ℝ) * π s * M s a / (544 * ((T + 1 : ℕ) : ℝ))) +
        2 * (1 / 4 : ℝ) ^ r := by
  by_cases hN : N ≤ r * T
  · rw [Nat.sub_eq_zero_of_le hN, Nat.cast_zero, neg_zero, zero_mul, zero_mul, zero_div,
      Real.exp_zero]
    linarith [measureReal_le_one (μ := markovPathLaw hφ hM)
      (s := {ω | empTransitionMatrix (fun i : Fin (N + 1) ↦ ω i.1) s a = 0}),
      show 0 ≤ 2 * (1 / 4 : ℝ) ^ r by positivity]
  · push Not at hN
    let t₀ : ℕ := r * T; let N' : ℕ := N - t₀
    let E' : Set (Fin (N' + 1) → Fin k) := {q | empTransitionMatrix q s a = 0}
    let A' : Set (ℕ → Fin k) := {η | (fun i : Fin (N' + 1) ↦ η i.1) ∈ E'}
    have hsub : {ω : ℕ → Fin k | empTransitionMatrix (fun i : Fin (N + 1) ↦ ω i.1) s a = 0} ⊆
        (fun ω k ↦ ω (t₀ + k)) ⁻¹' A' := fun ω hω ↦ by
      have h0 := (empTransitionMatrix_eq_zero_iff (fun i : Fin (N + 1) ↦ ω i.1) s a).mp hω
      change empTransitionMatrix (fun i : Fin (N' + 1) ↦ ω (t₀ + i.1)) s a = 0
      rw [empTransitionMatrix_eq_zero_iff, transitionPairCount_def, Finset.sum_eq_zero_iff]
      intro j _; rw [transitionPairCount_def, Finset.sum_eq_zero_iff] at h0
      have hterm := h0 ⟨t₀ + j.1, by omega⟩ (Finset.mem_univ _)
      simp only [Fin.val_castSucc, Fin.val_succ] at hterm ⊢
      simpa only [show t₀ + (j.1 + 1) = (t₀ + j.1) + 1 by omega] using hterm
    have hshift_eq : (markovPathLaw hφ hM).real ((fun ω k ↦ ω (t₀ + k)) ⁻¹' A') =
        (markovPathLaw ((hM.pow t₀).vecMul_isProbDist hφ) hM).real A' := by
      rw [Measure.real, ← Measure.map_apply (measurable_pi_iff.mpr fun k ↦ measurable_pi_apply
          (t₀ + k)) ((measurable_prefix N') (MeasurableSet.of_discrete (s := E'))),
        map_shift_markovPathLaw hφ hM t₀]; rfl
    have htv := abs_measureReal_prefix_sub_le_two_mul_tvDistVec hM
      ((hM.pow t₀).vecMul_isProbDist hφ) hπ N' E'
    change |(markovPathLaw ((hM.pow t₀).vecMul_isProbDist hφ) hM).real A' -
      (markovPathLaw hπ hM).real A'| ≤ 2 * tvDistVec (φ ᵥ* M ^ t₀) π at htv
    have hstat_mm := missing_mass_joint_tail_le (Nat.sub_pos_of_lt hN) hT hM hπ hstat hmix {(s, a)}
    simp only [Finset.prod_singleton] at hstat_mm
    have hmix_tv : tvDistVec (φ ᵥ* M ^ t₀) π ≤ (1 / 4 : ℝ) ^ r :=
      (Matrix.tvDistVec_vecMul_pow_le_maxTvDist M π t₀ hφ).trans
        (maxTvDist_mul_le hM hπ hstat hmix r)
    have h1 : (markovPathLaw hφ hM).real
        {ω | empTransitionMatrix (fun i : Fin (N + 1) ↦ ω i.1) s a = 0} ≤
        (markovPathLaw hπ hM).real A' + 2 * (1 / 4 : ℝ) ^ r := by
      have hm := measureReal_mono (μ := markovPathLaw hφ hM) hsub
      rw [hshift_eq] at hm
      linarith [(le_abs_self _).trans htv]
    have h2 : (markovPathLaw hπ hM).real A' ≤
        Real.exp (-(N' : ℝ) * π s * M s a / (544 * ((T + 1 : ℕ) : ℝ))) := by
      simpa [A', E'] using hstat_mm
    linarith

end MissingMass

end Papers.arxiv_2510_07500
