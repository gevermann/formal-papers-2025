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

public import Papers.arxiv_2502_06071.ChainDefs

/-!
# Load-Matrix Alignment Coupling for Congestion Dynamics

This module formalizes Lemma `Lem:coupling_matrix` and Figure 2 (`Fig:coupling_matrix`) of
`20250207congestion.tex` (lines 1458–1792, `arXiv:2502.06071`)
under standard Lean axioms:

* Good-set ceiling estimates: `matrixCoupling_pos_of_good`, `matrixCoupling_min_count_ge_ceil`,
  `matrixCoupling_vacancy_ge_ceil`.
* Coupled matrix and Markov kernel: `matrixCouplingMatrix`,
  `isStochasticMatrix_matrixCouplingMatrix`, `matrixCouplingKernel`,
  `instIsMarkovKernelMatrixCouplingKernel`, `matrixCouplingKernel_apply_singleton`,
  `matrixCouplingMatrix_fst_marginal`, `matrixCouplingMatrix_snd_marginal`,
  `matrixCouplingKernel_isCoupling`.
* Absorption, step bound, one-step jump/drift/variance bounds, and path-space consequences:
  `matrixCouplingMatrix_zero_absorbing`, `matrixCouplingMatrix_step_discrepancy_le_two`,
  `matrixCoupling_jump_ge_and_drift_nonpos`, `matrixCoupling_ae_step_discrepancy_le_two`,
  `matrixCoupling_ae_zero_of_hit`, `matrixCoupling_condProb_jump_ge`,
  `matrixCoupling_condExp_nonpos`, `matrixCoupling_condVar_ge`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators Matrix NNReal ENNReal
open MeasureTheory ProbabilityTheory Filter TauCeti.Probability

namespace Papers.arxiv_2502_06071

/-! ### 1. Partition Bijections and Player Relabeling -/

private noncomputable def sigmaEquivOfPartition {α ι : Type*} [Fintype α] [DecidableEq α]
    [Fintype ι] [DecidableEq ι] (A : ι → Finset α) (hAd : Pairwise fun i j ↦ Disjoint (A i) (A j))
    (hAu : Finset.univ.biUnion A = Finset.univ) : (Σ i : ι, {x // x ∈ A i}) ≃ α :=
  Equiv.ofBijective (fun p ↦ p.2.1) ⟨fun ⟨i, ⟨_, hx⟩⟩ ⟨j, ⟨_, hy⟩⟩ hxy ↦ by
    dsimp only at hxy; subst hxy
    obtain rfl : i = j := by by_contra hne; exact Finset.disjoint_left.mp (hAd hne) hx hy
    rfl, fun x ↦ let ⟨i, _, hxi⟩ := Finset.mem_biUnion.mp (hAu ▸ Finset.mem_univ x)
      ⟨⟨i, ⟨x, hxi⟩⟩, rfl⟩⟩

private noncomputable def equivOfPartition {α ι : Type*} [Fintype α] [DecidableEq α]
    [Fintype ι] [DecidableEq ι] (A B : ι → Finset α)
    (hAd : Pairwise fun i j ↦ Disjoint (A i) (A j)) (hBd : Pairwise fun i j ↦ Disjoint (B i) (B j))
    (hAu : Finset.univ.biUnion A = Finset.univ) (hBu : Finset.univ.biUnion B = Finset.univ)
    (hcard : ∀ i, (A i).card = (B i).card) : {e : α ≃ α // ∀ i x, x ∈ A i → e x ∈ B i} := by
  let f := sigmaEquivOfPartition A hAd hAu; let g := sigmaEquivOfPartition B hBd hBu
  let e_i : ∀ i : ι, {x // x ∈ A i} ≃ {x // x ∈ B i} := fun i ↦
    Fintype.equivOfCardEq (by simp [hcard i])
  refine ⟨f.symm.trans ((Equiv.sigmaCongrRight e_i).trans g), fun i x hx ↦ ?_⟩
  change g (Equiv.sigmaCongrRight e_i (f.symm x)) ∈ B i
  rw [show f.symm x = ⟨i, ⟨x, hx⟩⟩ from f.injective (f.apply_symm_apply x)]; exact (e_i i ⟨x, hx⟩).2

private lemma loadCount_comp_equiv {Q n : ℕ} (σ : Fin n → Fin Q) (φ : Fin n ≃ Fin n) (v : Fin Q) :
    loadCount (σ ∘ φ) v = loadCount σ v := by
  simp only [loadCount_apply, Function.comp_apply]
  exact Finset.card_bij (fun p _ ↦ φ p)
    (fun _ hp ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩)
    (fun _ _ _ _ h ↦ φ.injective h) (fun q hq ↦ ⟨φ.symm q, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, by simpa using (Finset.mem_filter.mp hq).2⟩, φ.apply_symm_apply q⟩)

private def relabelConfig {Q n κ : ℕ} (φ : Fin n ≃ Fin n) :
    ConfigSpace Q n κ ≃ ConfigSpace Q n κ where
  toFun σ := ⟨σ.1 ∘ φ.symm, fun v ↦ by rw [loadCount_comp_equiv]; exact σ.2 v⟩
  invFun τ := ⟨τ.1 ∘ φ, fun v ↦ by rw [loadCount_comp_equiv]; exact τ.2 v⟩
  left_inv _ := ConfigSpace.ext (funext fun _ ↦ by simp)
  right_inv _ := ConfigSpace.ext (funext fun _ ↦ by simp)

private lemma toLoadMatrix_relabelConfig {Q n κ : ℕ} (φ : Fin n ≃ Fin n)
    (σ₀ σ : ConfigSpace Q n κ) (hφ : ∀ p : Fin n, σ₀.1 (φ p) = σ₀.1 p) :
    toLoadMatrix σ₀ (relabelConfig φ σ) = toLoadMatrix σ₀ σ := by
  refine Subtype.ext (funext fun u ↦ funext fun v ↦ ?_)
  simp only [toLoadMatrix_apply, loadMatrixCount_def]
  have hsym : ∀ q : Fin n, σ₀.1 (φ.symm q) = σ₀.1 q := fun q ↦ by simpa using (hφ (φ.symm q)).symm
  exact Finset.card_bij (fun q _ ↦ φ.symm q)
    (fun q hq ↦ let ⟨h1, h2⟩ := (Finset.mem_filter.mp hq).2
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsym q ▸ h1, h2⟩)
    (fun _ _ _ _ h ↦ φ.symm.injective h) (fun p hp ↦ let ⟨h1, h2⟩ := (Finset.mem_filter.mp hp).2
      ⟨φ p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hφ p).trans h1,
        by change σ.1 (φ.symm (φ p)) = v; rw [φ.symm_apply_apply]; exact h2⟩, φ.symm_apply_apply p⟩)

private lemma glauberMatrix_relabelConfig {Q n κ : ℕ} (φ : Fin n ≃ Fin n)
    (σ σ' : ConfigSpace Q n κ) :
    glauberMatrix Q n κ (relabelConfig φ σ) (relabelConfig φ σ') = glauberMatrix Q n κ σ σ' := by
  have hlc (v) : loadCount (relabelConfig φ σ).1 v = loadCount σ.1 v :=
    loadCount_comp_equiv σ.1 φ.symm v
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [glauberMatrix_zero, Matrix.one_apply]
  · rcases eq_or_ne σ σ' with rfl | hne
    · rw [glauberMatrix_apply_diag hn, glauberMatrix_apply_diag hn]; simp_rw [hlc]
      exact Equiv.sum_comp φ.symm fun p ↦
        (1 + (κ : ℝ) - (loadCount σ.1 (σ.1 p) : ℝ)) / ((n : ℝ) * (1 + (κ * Q : ℝ) - (n : ℝ)))
    · have hne' : relabelConfig φ σ ≠ relabelConfig φ σ' := fun h ↦
        hne ((relabelConfig φ).injective h)
      by_cases hadj : ∃ i : Fin n, ∀ j : Fin n, j ≠ i → σ.1 j = σ'.1 j
      · obtain ⟨i, hi⟩ := hadj
        rw [glauberMatrix_apply_of_ne hn hne' (φ i) (fun q hq ↦ hi (φ.symm q) fun h ↦
            hq (by rw [← h, φ.apply_symm_apply])), glauberMatrix_apply_of_ne hn hne i hi, hlc]
        change ((κ - loadCount σ.1 (σ'.1 (φ.symm (φ i))) : ℕ) : ℝ) / _ = _; rw [φ.symm_apply_apply]
      · refine (glauberMatrix_apply_of_not_adj hne' ?_).trans
          (glauberMatrix_apply_of_not_adj hne hadj).symm
        rintro ⟨q, hq⟩; refine hadj ⟨φ.symm q, fun j hj ↦ ?_⟩
        have hqj := hq (φ j) fun h ↦ hj (by rw [← h, φ.symm_apply_apply])
        change σ.1 (φ.symm (φ j)) = σ'.1 (φ.symm (φ j)) at hqj; simpa using hqj

private lemma exists_equiv_of_toLoadMatrix_eq {Q n κ : ℕ} {σ₀ σ τ : ConfigSpace Q n κ}
    (hM : toLoadMatrix σ₀ σ = toLoadMatrix σ₀ τ) :
    ∃ φ : Fin n ≃ Fin n, ∀ p : Fin n, σ₀.1 (φ p) = σ₀.1 p ∧ τ.1 (φ p) = σ.1 p := by
  classical
  let cell (η : ConfigSpace Q n κ) (uv : Fin Q × Fin Q) : Finset (Fin n) :=
    Finset.univ.filter fun p : Fin n ↦ σ₀.1 p = uv.1 ∧ η.1 p = uv.2
  have hdisj (η) : Pairwise fun x y ↦ Disjoint (cell η x) (cell η y) := fun _ _ hxy ↦
    Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦
      hxy (Prod.ext (h1.1.symm.trans h2.1) (h1.2.symm.trans h2.2))
  have huniv (η) : Finset.univ.biUnion (cell η) = Finset.univ := Finset.ext fun p ↦ by
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
    exact ⟨(σ₀.1 p, η.1 p), Finset.mem_filter.mpr ⟨Finset.mem_univ p, rfl, rfl⟩⟩
  have hcard (uv) : (cell σ uv).card = (cell τ uv).card := by
    simpa only [toLoadMatrix_apply, loadMatrixCount_def] using
      congrArg (fun M : LoadMatrixSpace σ₀ ↦ M.1 uv.1 uv.2) hM
  obtain ⟨φ, hφ⟩ := equivOfPartition (cell σ) (cell τ) (hdisj σ) (hdisj τ) (huniv σ) (huniv τ) hcard
  exact ⟨φ, fun p ↦ (Finset.mem_filter.mp (hφ (σ₀.1 p, σ.1 p) p
    (Finset.mem_filter.mpr ⟨Finset.mem_univ p, rfl, rfl⟩))).2⟩

private noncomputable def matchEquiv {Q n κ : ℕ} {σ₀ σ τ : ConfigSpace Q n κ}
    (hM : toLoadMatrix σ₀ σ = toLoadMatrix σ₀ τ) : Fin n ≃ Fin n :=
  Classical.choose (exists_equiv_of_toLoadMatrix_eq hM)

private lemma matchEquiv_spec {Q n κ : ℕ} {σ₀ σ τ : ConfigSpace Q n κ}
    (hM : toLoadMatrix σ₀ σ = toLoadMatrix σ₀ τ) (p : Fin n) :
    σ₀.1 (matchEquiv hM p) = σ₀.1 p ∧ τ.1 (matchEquiv hM p) = σ.1 p :=
  Classical.choose_spec (exists_equiv_of_toLoadMatrix_eq hM) p

/-! ### 2. Vacancy-Sequence Representation of Glauber Transitions -/

private def IsVacancySeq {Q n κ : ℕ} (σ : ConfigSpace Q n κ) (vac : Fin (κ * Q - n) → Fin Q) :
    Prop :=
  ∀ w : Fin Q, (Finset.univ.filter fun j : Fin (κ * Q - n) ↦ vac j = w).card = κ - loadCount σ.1 w

private lemma loadCount_lt_of_isVacancySeq {Q n κ : ℕ} {σ : ConfigSpace Q n κ}
    {vac : Fin (κ * Q - n) → Fin Q} (hvac : IsVacancySeq σ vac) (j : Fin (κ * Q - n)) :
    loadCount σ.1 (vac j) < κ := by
  have hpos : 0 < (Finset.univ.filter fun j' : Fin (κ * Q - n) ↦ vac j' = vac j).card :=
    Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, rfl⟩⟩
  rw [hvac (vac j)] at hpos; omega

private def vacStep {Q n κ : ℕ} (σ : ConfigSpace Q n κ) (vac : Fin (κ * Q - n) → Fin Q)
    (hvac : IsVacancySeq σ vac) (p : Fin n) (j : Fin (κ * Q - n)) : ConfigSpace Q n κ :=
  updateConfig σ p (vac j) (Or.inr (loadCount_lt_of_isVacancySeq hvac j))

private lemma glauberMatrix_eq_vacStep_sum {Q n κ : ℕ} (hn : 0 < n) (σ σ' : ConfigSpace Q n κ)
    (vac : Fin (κ * Q - n) → Fin Q) (hvac : IsVacancySeq σ vac) :
    glauberMatrix Q n κ σ σ' = (if σ' = σ then 1 / (1 + (κ * Q : ℝ) - (n : ℝ)) else 0) +
      (1 / ((n : ℝ) * (1 + (κ * Q : ℝ) - (n : ℝ)))) *
        ∑ p : Fin n, ∑ j : Fin (κ * Q - n), if vacStep σ vac hvac p j = σ' then (1 : ℝ) else 0 := by
  classical
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hden_pos : (0 : ℝ) < 1 + (κ * Q : ℝ) - (n : ℝ) := by
    linarith [show (n : ℝ) ≤ (κ * Q : ℝ) by exact_mod_cast le_mul_of_configSpace σ]
  rcases eq_or_ne σ σ' with rfl | hne
  · rw [glauberMatrix_apply_diag hn σ, ite_eq_left rfl]
    simp_rw [show ∀ p : Fin n, (∑ j, if vacStep σ vac hvac p j = σ then (1 : ℝ) else 0) =
        (κ : ℝ) - (loadCount σ.1 (σ.1 p) : ℝ) from fun p ↦ by
      simp_rw [show ∀ j, vacStep σ vac hvac p j = σ ↔ vac j = σ.1 p from fun j ↦
        ⟨fun h ↦ by simpa [vacStep, updateConfig_val] using congrFun (congrArg Subtype.val h) p,
         fun h ↦ ConfigSpace.ext (by simp [vacStep, updateConfig_val, h])⟩]
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one, hvac (σ.1 p),
        Nat.cast_sub (σ.2 (σ.1 p))]]
    rw [show 1 / (1 + (κ * Q : ℝ) - (n : ℝ)) =
        (1 / ((n : ℝ) * (1 + (κ * Q : ℝ) - (n : ℝ)))) * ∑ _p : Fin n, (1 : ℝ) by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      field_simp [hn_pos.ne', hden_pos.ne'], ← mul_add, ← Finset.sum_add_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  · rw [ite_eq_right (Ne.symm hne), zero_add]
    by_cases hadj : ∃ i : Fin n, ∀ q : Fin n, q ≠ i → σ.1 q = σ'.1 q
    · obtain ⟨i, hi⟩ := hadj
      rw [glauberMatrix_apply_of_ne hn hne i hi, Finset.sum_eq_single i
        (fun p _ hp ↦ Finset.sum_eq_zero fun j _ ↦ ite_eq_right fun hstep ↦ hne <|
          ConfigSpace.ext (funext fun q ↦ by
            by_cases hqi : q = i <;> [subst hqi; exact hi q hqi]
            simpa [vacStep, updateConfig_val, hp.symm] using
              congrFun (congrArg Subtype.val hstep) q)) (fun h ↦ absurd (Finset.mem_univ i) h)]
      simp_rw [show ∀ j, vacStep σ vac hvac i j = σ' ↔ vac j = σ'.1 i from fun j ↦
        ⟨fun h ↦ by simpa [vacStep, updateConfig_val] using congrFun (congrArg Subtype.val h) i,
         fun h ↦ ConfigSpace.ext (funext fun q ↦ by
           rw [vacStep, updateConfig_val, Function.update_apply]
           split_ifs with hqi <;> [exact hqi ▸ h; exact hi q hqi])⟩]
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one, hvac (σ'.1 i)]; ring
    · rw [glauberMatrix_apply_of_not_adj hne hadj]; symm
      exact mul_eq_zero_of_right _ (Finset.sum_eq_zero fun p _ ↦ Finset.sum_eq_zero fun j _ ↦
        ite_eq_right fun hstep ↦ hadj ⟨p, fun q hqp ↦ by
          simpa [vacStep, updateConfig_val, hqp] using congrFun (congrArg Subtype.val hstep) q⟩)

/-! ### 3. Unconditional Good-Set Size and Ceiling Estimates -/

private lemma abs_loadDelta_apply_le {Q n κ : ℕ} {ρ δ : ℝ} {σ : ConfigSpace Q n κ}
    (hσ : σ ∈ configGoodSet Q n κ ρ δ) (u : Fin Q) :
    |(loadCount σ.1 u : ℝ) / ((κ * Q : ℕ) : ℝ) - ρ / (Q : ℝ)| ≤ δ := by
  have h := (PiLp.norm_apply_le _ u).trans (mem_configGoodSet_iff.mp hσ)
  rwa [loadDelta_apply, toLoad_apply, Real.norm_eq_abs] at h

/-- Under the hypotheses of Lemma `Lem:coupling_matrix`, every initial row has positive count,
`0 < n`, `2 * n ≤ κ * Q`, and `n < κ * Q`. -/
theorem matrixCoupling_pos_of_good {Q n κ : ℕ} {ρ δ cStar : ℝ}
    (hQ : 0 < Q) (hκ : 0 < κ) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1 / 2)
    (hmax : max δ (cStar * Real.sqrt δ) ≤ ρ / (8 * (Q : ℝ))) (hn_eq : n = ⌊ρ * ((κ * Q : ℕ) : ℝ)⌋₊)
    {σ₀ : ConfigSpace Q n κ} (hσ₀ : σ₀ ∈ configGoodSet Q n κ ρ δ) :
    (∀ u : Fin Q, 0 < loadCount σ₀.1 u) ∧ 0 < n ∧ 2 * n ≤ κ * Q ∧ n < κ * Q := by
  have hQr : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast hQ
  have hN : (0 : ℝ) < ((κ * Q : ℕ) : ℝ) := by positivity
  have hδ_le : δ ≤ ρ / (8 * (Q : ℝ)) := (le_max_left _ _).trans hmax
  have hrow (u : Fin Q) : 0 < loadCount σ₀.1 u := by
    have habs := abs_le.mp (abs_loadDelta_apply_le hσ₀ u)
    exact Nat.cast_pos.mp <| (div_pos_iff_of_pos_right hN).mp <| lt_of_lt_of_le (by positivity)
      (show (7 / 8 : ℝ) * (ρ / (Q : ℝ)) ≤ _ by
        have : ρ / (8 * (Q : ℝ)) = (1 / 8 : ℝ) * (ρ / (Q : ℝ)) := by ring
        linarith [habs.1])
  have hle_sum : loadCount σ₀.1 ⟨0, hQ⟩ ≤ ∑ v : Fin Q, loadCount σ₀.1 v :=
    Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ _)
  rw [sum_loadCount σ₀.1] at hle_sum
  have hn_pos : 0 < n := lt_of_lt_of_le (hrow ⟨0, hQ⟩) hle_sum
  have hfl : (n : ℝ) ≤ ρ * ((κ * Q : ℕ) : ℝ) := by rw [hn_eq]; exact Nat.floor_le (by positivity)
  have h2n : 2 * n ≤ κ * Q := by exact_mod_cast (show (2 * n : ℝ) ≤ ((κ * Q : ℕ) : ℝ) by nlinarith)
  exact ⟨hrow, hn_pos, h2n, by omega⟩

/-- Lower bound $m_{u,v} \ge \lceil n / (2 Q^2) \rceil$ on matched load-matrix entries. -/
theorem matrixCoupling_min_count_ge_ceil {Q n κ : ℕ} {ρ δ cStar : ℝ}
    (hQ : 0 < Q) (hκ : 0 < κ) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1 / 2)
    (hmax : max δ (cStar * Real.sqrt δ) ≤ ρ / (8 * (Q : ℝ))) (hn_eq : n = ⌊ρ * ((κ * Q : ℕ) : ℝ)⌋₊)
    {σ₀ σ τ : ConfigSpace Q n κ} (hσ₀ : σ₀ ∈ configGoodSet Q n κ ρ δ)
    (hσ : σ ∈ configMatrixGoodSet σ₀ (cStar * Real.sqrt δ))
    (hτ : τ ∈ configMatrixGoodSet σ₀ (cStar * Real.sqrt δ)) (u v : Fin Q) :
    ⌈(n : ℝ) / (2 * (Q : ℝ) ^ 2)⌉₊ ≤ min (loadMatrixCount σ₀ σ u v) (loadMatrixCount σ₀ τ u v) := by
  have hQr : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast hQ
  have hN : (0 : ℝ) < ((κ * Q : ℕ) : ℝ) := by positivity
  have hc_le : cStar * Real.sqrt δ ≤ ρ / (8 * (Q : ℝ)) := (le_max_right _ _).trans hmax
  have hu_r : (0 : ℝ) < (loadCount σ₀.1 u : ℝ) :=
    Nat.cast_pos.mpr ((matrixCoupling_pos_of_good hQ hκ hρ0 hρ1 hmax hn_eq hσ₀).1 u)
  have hrow_lb : (7 / 8 : ℝ) * (ρ / (Q : ℝ)) * ((κ * Q : ℕ) : ℝ) ≤ (loadCount σ₀.1 u : ℝ) := by
    have habs := abs_le.mp (abs_loadDelta_apply_le hσ₀ u)
    have : ρ / (8 * (Q : ℝ)) = (1 / 8 : ℝ) * (ρ / (Q : ℝ)) := by ring
    exact (le_div_iff₀ hN).mp (by linarith [habs.1, (le_max_left _ _).trans hmax])
  have hone (η : ConfigSpace Q n κ) (hη : η ∈ configMatrixGoodSet σ₀ (cStar * Real.sqrt δ)) :
      ⌈(n : ℝ) / (2 * (Q : ℝ) ^ 2)⌉₊ ≤ loadMatrixCount σ₀ η u v := by
    refine Nat.ceil_le.mpr ?_
    have habs := abs_le.mp <| (loadMatrixDelta_apply ..) ▸ (Real.norm_eq_abs _).symm.trans_le
      ((PiLp.norm_apply_le _ v).trans ((mem_configMatrixGoodSet_iff.mp hη) u))
    have h16 : ρ / (8 * (Q : ℝ)) ≤ (1 / 16 : ℝ) * (1 / (Q : ℝ)) :=
      (show (1 / 16 : ℝ) * (1 / (Q : ℝ)) = (1 / 2 : ℝ) / (8 * (Q : ℝ)) by ring) ▸
        div_le_div_of_nonneg_right hρ1 (by positivity)
    have hnorm_lb : (15 / 16 : ℝ) * (1 / (Q : ℝ)) ≤
        (loadMatrixCount σ₀ η u v : ℝ) / (loadCount σ₀.1 u : ℝ) := by
      rw [← normLoadMatrix_def]; linarith [habs.1]
    have hfl : (n : ℝ) ≤ ρ * ((κ * Q : ℕ) : ℝ) := by rw [hn_eq]; exact Nat.floor_le (by positivity)
    calc (n : ℝ) / (2 * (Q : ℝ) ^ 2)
        ≤ (105 / 128 : ℝ) * (ρ * ((κ * Q : ℕ) : ℝ) / (Q : ℝ) ^ 2) := by
          have := div_le_div_of_nonneg_right hfl (show (0 : ℝ) ≤ (Q : ℝ) ^ 2 by positivity)
          rw [show (n : ℝ) / (2 * (Q : ℝ) ^ 2) = (1 / 2 : ℝ) * ((n : ℝ) / (Q : ℝ) ^ 2) by ring]
          nlinarith [show 0 ≤ ρ * ((κ * Q : ℕ) : ℝ) / (Q : ℝ) ^ 2 by positivity]
      _ = (15 / 16 : ℝ) * (1 / (Q : ℝ)) * ((7 / 8 : ℝ) * (ρ / (Q : ℝ)) * ((κ * Q : ℕ) : ℝ)) := by
          field_simp [hQr.ne']; ring
      _ ≤ (15 / 16 : ℝ) * (1 / (Q : ℝ)) * (loadCount σ₀.1 u : ℝ) :=
          mul_le_mul_of_nonneg_left hrow_lb (by positivity)
      _ ≤ (loadMatrixCount σ₀ η u v : ℝ) := (le_div_iff₀ hu_r).mp hnorm_lb
  exact le_min (hone σ hσ) (hone τ hτ)

/-- Lower bound $\kappa - M_v \ge \lceil (N - n) / (2 Q) \rceil$ on matched vacancies. -/
theorem matrixCoupling_vacancy_ge_ceil {Q n κ : ℕ} {ρ δ cStar : ℝ}
    (hQ : 0 < Q) (hκ : 0 < κ) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1 / 2)
    (hmax : max δ (cStar * Real.sqrt δ) ≤ ρ / (8 * (Q : ℝ))) (hn_eq : n = ⌊ρ * ((κ * Q : ℕ) : ℝ)⌋₊)
    {σ τ : ConfigSpace Q n κ} (hσ : σ ∈ configGoodSet Q n κ ρ (2 * δ))
    (hτ : τ ∈ configGoodSet Q n κ ρ (2 * δ)) (v : Fin Q) :
    ⌈((κ * Q - n : ℕ) : ℝ) / (2 * (Q : ℝ))⌉₊ ≤ κ - max (loadCount σ.1 v) (loadCount τ.1 v) := by
  have hQr : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast hQ
  have hN : (0 : ℝ) < ((κ * Q : ℕ) : ℝ) := by positivity
  have hδ_le : δ ≤ ρ / (8 * (Q : ℝ)) := (le_max_left _ _).trans hmax
  have hceil_N : κ * Q - n ≤ ⌈(1 - ρ) * ((κ * Q : ℕ) : ℝ)⌉₊ := by
    have hle : n ≤ κ * Q := le_mul_of_configSpace σ; by_contra hlt
    have hcast : (n : ℝ) + (⌈(1 - ρ) * ((κ * Q : ℕ) : ℝ)⌉₊ : ℝ) + 1 ≤ ((κ * Q : ℕ) : ℝ) := by
      exact_mod_cast (show n + ⌈(1 - ρ) * ((κ * Q : ℕ) : ℝ)⌉₊ + 1 ≤ κ * Q by omega)
    have hfl : ρ * ((κ * Q : ℕ) : ℝ) < (n : ℝ) + 1 := hn_eq ▸ Nat.lt_floor_add_one _
    linarith [Nat.le_ceil ((1 - ρ) * ((κ * Q : ℕ) : ℝ))]
  have hone (η : ConfigSpace Q n κ) (hη : η ∈ configGoodSet Q n κ ρ (2 * δ)) :
      ⌈((κ * Q - n : ℕ) : ℝ) / (2 * (Q : ℝ))⌉₊ ≤ κ - loadCount η.1 v := by
    refine Nat.ceil_le.mpr <| (div_le_iff₀ (show (0 : ℝ) < 2 * (Q : ℝ) by positivity)).mpr ?_
    have habs := abs_le.mp (abs_loadDelta_apply_le hη v)
    have hload_ub : (loadCount η.1 v : ℝ) ≤ (ρ / (Q : ℝ) + 2 * δ) * ((κ * Q : ℕ) : ℝ) :=
      (div_le_iff₀ hN).mp (by linarith [habs.2])
    have hvac_lb : ((1 - ρ) / (Q : ℝ) - 2 * δ) * ((κ * Q : ℕ) : ℝ) ≤
        ((κ - loadCount η.1 v : ℕ) : ℝ) := by
      rw [Nat.cast_sub (η.2 v), show (κ : ℝ) = ((κ * Q : ℕ) : ℝ) / (Q : ℝ) by
        push_cast; field_simp [hQr.ne']]
      linarith [show ((κ * Q : ℕ) : ℝ) / (Q : ℝ) - (ρ / (Q : ℝ) + 2 * δ) * ((κ * Q : ℕ) : ℝ) =
        ((1 - ρ) / (Q : ℝ) - 2 * δ) * ((κ * Q : ℕ) : ℝ) by ring]
    have h2δ : 2 * δ ≤ (1 - ρ) / (4 * (Q : ℝ)) := by
      linarith [show 2 * (ρ / (8 * (Q : ℝ))) = ρ / (4 * (Q : ℝ)) by ring,
        div_le_div_of_nonneg_right (show ρ ≤ 1 - ρ by linarith) (by positivity : (0 : ℝ) ≤ 4 * Q)]
    have h34 : (3 / 4 : ℝ) * ((1 - ρ) / (Q : ℝ)) ≤ (1 - ρ) / (Q : ℝ) - 2 * δ := by
      linarith [show (1 - ρ) / (Q : ℝ) - (1 - ρ) / (4 * (Q : ℝ)) =
        (3 / 4 : ℝ) * ((1 - ρ) / (Q : ℝ)) by ring]
    have h32 : (3 / 2 : ℝ) * ((1 - ρ) * ((κ * Q : ℕ) : ℝ)) ≤
        2 * (Q : ℝ) * ((κ - loadCount η.1 v : ℕ) : ℝ) := by
      rw [show (3 / 2 : ℝ) * ((1 - ρ) * ((κ * Q : ℕ) : ℝ)) =
        2 * (Q : ℝ) * (((3 / 4 : ℝ) * ((1 - ρ) / (Q : ℝ))) * ((κ * Q : ℕ) : ℝ)) by
        field_simp [hQr.ne']; ring]
      exact mul_le_mul_of_nonneg_left
        ((mul_le_mul_of_nonneg_right h34 hN.le).trans hvac_lb) (by positivity)
    have hmul_lb : (1 - ρ) * ((κ * Q : ℕ) : ℝ) ≤ ((2 * Q * (κ - loadCount η.1 v) : ℕ) : ℝ) := by
      rw [show ((2 * Q * (κ - loadCount η.1 v) : ℕ) : ℝ) =
        2 * (Q : ℝ) * ((κ - loadCount η.1 v : ℕ) : ℝ) by push_cast; ring]
      linarith [mul_nonneg (show 0 ≤ 1 - ρ by linarith) hN.le]
    have := (Nat.cast_le (α := ℝ)).mpr (hceil_N.trans (Nat.ceil_le.mpr hmul_lb))
    push_cast at this; linarith
  rw [show κ - max (loadCount σ.1 v) (loadCount τ.1 v) =
      min (κ - loadCount σ.1 v) (κ - loadCount τ.1 v) by omega]
  exact le_min (hone σ hσ) (hone τ hτ)

/-! ### 4. Figure 2 Sequence-Alignment Data -/

private def MatrixCouplingActive (Q n κ : ℕ) (ρ δ cStar : ℝ) (σ₀ σ τ : ConfigSpace Q n κ) : Prop :=
  σ₀ ∈ configGoodSet Q n κ ρ δ ∧
  σ ∈ configGoodSet Q n κ ρ (2 * δ) ∩ configMatrixGoodSet σ₀ (cStar * Real.sqrt δ) ∧
  τ ∈ configGoodSet Q n κ ρ (2 * δ) ∩ configMatrixGoodSet σ₀ (cStar * Real.sqrt δ) ∧
  0 < matrixDiscrepancy σ₀ σ τ ∧ 0 < n ∧ n < κ * Q ∧
  (∀ u v : Fin Q,
    ⌈(n : ℝ) / (2 * (Q : ℝ) ^ 2)⌉₊ ≤ min (loadMatrixCount σ₀ σ u v) (loadMatrixCount σ₀ τ u v)) ∧
  (∀ v : Fin Q,
    ⌈((κ * Q - n : ℕ) : ℝ) / (2 * (Q : ℝ))⌉₊ ≤ κ - max (loadCount σ.1 v) (loadCount τ.1 v))

private structure Fig2Alignment {Q n κ : ℕ} (σ₀ σ τ : ConfigSpace Q n κ) where
  (u₀ v₀ v₁ : Fin Q)
  (hv₀_lt : loadMatrixCount σ₀ σ u₀ v₀ < loadMatrixCount σ₀ τ u₀ v₀)
  (hv₁_gt : loadMatrixCount σ₀ τ u₀ v₁ < loadMatrixCount σ₀ σ u₀ v₁)
  (π : Fin n ≃ Fin n) (hπ_row : ∀ p : Fin n, σ₀.1 (π p) = σ₀.1 p)
  (O_plus O_core : Finset (Fin n))
  (hO_plus_card : (O_plus.card : ℝ) = matrixDiscrepancy σ₀ σ τ)
  (hO_match : ∀ p : Fin n, p ∉ O_plus → τ.1 (π p) = σ.1 p)
  (hO_plus_spec : ∀ p ∈ O_plus,
    loadMatrixCount σ₀ τ (σ₀.1 p) (σ.1 p) < loadMatrixCount σ₀ σ (σ₀.1 p) (σ.1 p) ∧
    loadMatrixCount σ₀ σ (σ₀.1 p) (τ.1 (π p)) < loadMatrixCount σ₀ τ (σ₀.1 p) (τ.1 (π p)))
  (hO_core_spec : ∀ p ∈ O_core, p ∉ O_plus ∧ σ₀.1 p = u₀)
  (hO_core_card : O_core.card = 2 * ⌈(n : ℝ) / (2 * (Q : ℝ) ^ 2)⌉₊)
  (vacσ vacτ : Fin (κ * Q - n) → Fin Q) (hvacσ : IsVacancySeq σ vacσ) (hvacτ : IsVacancySeq τ vacτ)
  (V_plus V_core0 V_core1 : Finset (Fin (κ * Q - n)))
  (swap_o : Fin (κ * Q - n) ≃ Fin (κ * Q - n))
  (hV_plus_card : (V_plus.card : ℝ) = loadDiscrepancy (toLoad σ) (toLoad τ))
  (hV_match : ∀ j : Fin (κ * Q - n), j ∉ V_plus → vacτ j = vacσ j)
  (hV_core0_spec : ∀ j ∈ V_core0, j ∉ V_plus ∧ vacσ j = v₀ ∧ vacτ (swap_o j) = v₁)
  (hV_core1_spec : ∀ j ∈ V_core1, j ∉ V_plus ∧ vacσ j = v₁ ∧ vacτ (swap_o j) = v₀)
  (hV_core0_card : V_core0.card = ⌈((κ * Q - n : ℕ) : ℝ) / (2 * (Q : ℝ))⌉₊)
  (hV_core1_card : V_core1.card = ⌈((κ * Q - n : ℕ) : ℝ) / (2 * (Q : ℝ))⌉₊)
  (hswap_outside : ∀ j : Fin (κ * Q - n), j ∉ V_core0 → j ∉ V_core1 → swap_o j = j)

private lemma exists_row_pair_of_pos_discrepancy {Q n κ : ℕ} {σ₀ σ τ : ConfigSpace Q n κ}
    (hD : 0 < matrixDiscrepancy σ₀ σ τ) :
    ∃ u₀ v₀ v₁ : Fin Q, loadMatrixCount σ₀ σ u₀ v₀ < loadMatrixCount σ₀ τ u₀ v₀ ∧
      loadMatrixCount σ₀ τ u₀ v₁ < loadMatrixCount σ₀ σ u₀ v₁ := by
  have ⟨u₀, hu₀⟩ : ∃ u₀ : Fin Q, 0 < matrixRowDiscrepancy σ₀ σ τ u₀ := by
    by_contra! hall; linarith [show matrixDiscrepancy σ₀ σ τ ≤ 0 from
      (matrixDiscrepancy_def ..).symm ▸ Finset.sum_nonpos fun u _ ↦ hall u]
  have ⟨v₁, hv₁⟩ : ∃ v₁ : Fin Q, loadMatrixCount σ₀ τ u₀ v₁ < loadMatrixCount σ₀ σ u₀ v₁ := by
    by_contra! hall; rw [matrixRowDiscrepancy_eq_sum_pos, Finset.sum_eq_zero fun v _ ↦ by
      rw [Nat.sub_eq_zero_of_le (hall v), Nat.cast_zero]] at hu₀; exact lt_irrefl 0 hu₀
  have ⟨v₀, hv₀⟩ : ∃ v₀ : Fin Q, loadMatrixCount σ₀ σ u₀ v₀ < loadMatrixCount σ₀ τ u₀ v₀ := by
    by_contra! hall; have hlt := Finset.sum_lt_sum (fun v _ ↦ hall v) ⟨v₁, Finset.mem_univ v₁, hv₁⟩
    rw [sum_loadMatrixCount_col, sum_loadMatrixCount_col] at hlt; omega
  exact ⟨u₀, v₀, v₁, hv₀, hv₁⟩

private lemma matched_plus_partition_props {Q n κ : ℕ} (σ₀ η : ConfigSpace Q n κ)
    (m : Fin Q → Fin Q → ℕ) (O : Fin Q → Fin Q → Finset (Fin n))
    (hO_sub : ∀ u v, O u v ⊆ Finset.univ.filter fun p : Fin n ↦ σ₀.1 p = u ∧ η.1 p = v)
    (hO_card : ∀ u v, (O u v).card = m u v) :
    let P := Sum.elim (fun uv : Fin Q × Fin Q ↦ O uv.1 uv.2)
      (fun u : Fin Q ↦ (Finset.univ.filter fun p : Fin n ↦ σ₀.1 p = u) \ Finset.univ.biUnion (O u))
    (Pairwise fun i j ↦ Disjoint (P i) (P j)) ∧ (Finset.univ.biUnion P = Finset.univ) ∧
    (∀ u : Fin Q, ((Finset.univ.filter fun p : Fin n ↦ σ₀.1 p = u) \
      Finset.univ.biUnion (O u)).card = loadCount σ₀.1 u - ∑ v : Fin Q, m u v) := by
  classical
  dsimp only
  have hcross : ∀ u₁ v₁ u₂, Disjoint (O u₁ v₁)
      ((Finset.univ.filter fun p : Fin n ↦ σ₀.1 p = u₂) \ Finset.univ.biUnion (O u₂)) :=
    fun u₁ v₁ u₂ ↦ Finset.disjoint_left.mpr fun p h1 h2 ↦ by
      obtain rfl : u₁ = u₂ := ((Finset.mem_filter.mp (hO_sub _ _ h1)).2.1).symm.trans
        (Finset.mem_filter.mp (Finset.mem_sdiff.mp h2).1).2
      exact (Finset.mem_sdiff.mp h2).2 (Finset.mem_biUnion.mpr ⟨v₁, Finset.mem_univ _, h1⟩)
  refine ⟨fun i j hij ↦ ?_, ?_, fun u ↦ ?_⟩
  · rcases i with ⟨u₁, v₁⟩ | u₁ <;> rcases j with ⟨u₂, v₂⟩ | u₂
    · exact Finset.disjoint_left.mpr fun p h1 h2 ↦ hij <| congrArg Sum.inl <| Prod.ext
        (((Finset.mem_filter.mp (hO_sub _ _ h1)).2.1).symm.trans
          (Finset.mem_filter.mp (hO_sub _ _ h2)).2.1)
        (((Finset.mem_filter.mp (hO_sub _ _ h1)).2.2).symm.trans
          (Finset.mem_filter.mp (hO_sub _ _ h2)).2.2)
    · exact hcross u₁ v₁ u₂
    · exact (hcross u₂ v₂ u₁).symm
    · exact Finset.disjoint_left.mpr fun p h1 h2 ↦ hij <| congrArg Sum.inr <|
        ((Finset.mem_filter.mp (Finset.mem_sdiff.mp h1).1).2).symm.trans
          (Finset.mem_filter.mp (Finset.mem_sdiff.mp h2).1).2
  · ext p; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
    by_cases hp : p ∈ Finset.univ.biUnion (O (σ₀.1 p))
    · rcases Finset.mem_biUnion.mp hp with ⟨v, _, hpv⟩; exact ⟨Sum.inl (σ₀.1 p, v), hpv⟩
    · exact ⟨Sum.inr (σ₀.1 p),
        Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ p, rfl⟩, hp⟩⟩
  · rw [Finset.card_sdiff_of_subset (fun p hp ↦ let ⟨v, _, hpv⟩ := Finset.mem_biUnion.mp hp
      Finset.mem_filter.mpr ⟨Finset.mem_univ p, (Finset.mem_filter.mp (hO_sub u v hpv)).2.1⟩),
      Finset.card_biUnion (fun v _ w _ hvw ↦ Finset.disjoint_left.mpr fun p h1 h2 ↦ hvw
        (((Finset.mem_filter.mp (hO_sub u v h1)).2.2).symm.trans
          (Finset.mem_filter.mp (hO_sub u w h2)).2.2)), ← loadCount_apply]; simp_rw [hO_card]

private def splitVacSeq {Q n κ D : ℕ} {cM cE : Fin Q → ℕ}
    (e_split : Fin (κ * Q - n) ≃ (Σ v : Fin Q, Fin (cM v)) ⊕ Fin D)
    (eE : Fin D ≃ Σ v : Fin Q, Fin (cE v)) (j : Fin (κ * Q - n)) : Fin Q :=
  Sum.elim Sigma.fst (fun k ↦ (eE k).1) (e_split j)

private lemma isVacancySeq_splitVacSeq {Q n κ D : ℕ} (η : ConfigSpace Q n κ) (cM cE : Fin Q → ℕ)
    (hsplit : ∀ v : Fin Q, cM v + cE v = κ - loadCount η.1 v)
    (e_split : Fin (κ * Q - n) ≃ (Σ v : Fin Q, Fin (cM v)) ⊕ Fin D)
    (eE : Fin D ≃ Σ v : Fin Q, Fin (cE v)) : IsVacancySeq η (splitVacSeq e_split eE) := by
  classical
  intro w
  let g (x : (Σ v : Fin Q, Fin (cM v)) ⊕ Fin D) : ℕ :=
    if Sum.elim Sigma.fst (fun k ↦ (eE k).1) x = w then 1 else 0
  have hsig : ∀ c : Fin Q → ℕ, (∑ x : Σ v : Fin Q, Fin (c v), if x.1 = w then 1 else 0) = c w :=
    fun c ↦ by rw [Fintype.sum_sigma]; simp_rw [show ∀ v : Fin Q,
      (∑ _ : Fin (c v), if v = w then 1 else 0) = if v = w then c v else 0 from
      fun v ↦ by by_cases hv : v = w <;> simp [hv]]; simp
  have h1 : (Finset.univ.filter fun j : Fin (κ * Q - n) ↦ splitVacSeq e_split eE j = w).card =
      ∑ j : Fin (κ * Q - n), g (e_split j) := by rw [Finset.card_filter]; rfl
  rw [h1, Equiv.sum_comp e_split g, Fintype.sum_sum_type]
  change (∑ x : Σ v : Fin Q, Fin (cM v), if x.1 = w then 1 else 0) +
      (∑ k : Fin D, if (eE k).1 = w then 1 else 0) = κ - loadCount η.1 w
  rw [hsig cM, Equiv.sum_comp eE fun x : Σ v : Fin Q, Fin (cE v) ↦ if x.1 = w then 1 else 0,
    hsig cE, hsplit w]

private lemma exists_fig2Alignment {Q n κ : ℕ} {σ₀ σ τ : ConfigSpace Q n κ}
    (hD : 0 < matrixDiscrepancy σ₀ σ τ)
    (ha : ∀ u v : Fin Q,
      ⌈(n : ℝ) / (2 * (Q : ℝ) ^ 2)⌉₊ ≤ min (loadMatrixCount σ₀ σ u v) (loadMatrixCount σ₀ τ u v))
    (hb : ∀ v : Fin Q,
      ⌈((κ * Q - n : ℕ) : ℝ) / (2 * (Q : ℝ))⌉₊ ≤ κ - max (loadCount σ.1 v) (loadCount τ.1 v)) :
    Nonempty (Fig2Alignment σ₀ σ τ) := by
  classical
  obtain ⟨u₀, v₀, v₁, hv₀_lt, hv₁_gt⟩ := exists_row_pair_of_pos_discrepancy hD
  have hv01 : v₀ ≠ v₁ := fun h ↦ by subst h; omega
  let a_o := ⌈(n : ℝ) / (2 * (Q : ℝ) ^ 2)⌉₊; let b_o := ⌈((κ * Q - n : ℕ) : ℝ) / (2 * (Q : ℝ))⌉₊
  let m (u v : Fin Q) := min (loadMatrixCount σ₀ σ u v) (loadMatrixCount σ₀ τ u v)
  choose O hO_sub hO_card using fun u v ↦ Finset.exists_subset_card_eq
    (show m u v ≤ (Finset.univ.filter fun p : Fin n ↦ σ₀.1 p = u ∧ σ.1 p = v).card by
      rw [← loadMatrixCount_def]; exact min_le_left _ _)
  choose O' hO'_sub hO'_card using fun u v ↦ Finset.exists_subset_card_eq
    (show m u v ≤ (Finset.univ.filter fun q : Fin n ↦ σ₀.1 q = u ∧ τ.1 q = v).card by
      rw [← loadMatrixCount_def]; exact min_le_right _ _)
  obtain ⟨O_core0, hOc0_sub, hOc0_card⟩ := Finset.exists_subset_card_eq
    (show a_o ≤ (O u₀ v₀).card by rw [hO_card]; exact ha u₀ v₀)
  obtain ⟨O_core1, hOc1_sub, hOc1_card⟩ := Finset.exists_subset_card_eq
    (show a_o ≤ (O u₀ v₁).card by rw [hO_card]; exact ha u₀ v₁)
  let O_plus_u (u : Fin Q) : Finset (Fin n) :=
    (Finset.univ.filter fun p : Fin n ↦ σ₀.1 p = u) \ Finset.univ.biUnion (O u)
  let O'_plus_u (u : Fin Q) : Finset (Fin n) :=
    (Finset.univ.filter fun p : Fin n ↦ σ₀.1 p = u) \ Finset.univ.biUnion (O' u)
  have ⟨hAd, hAu, hO_plus_u_card⟩ := matched_plus_partition_props σ₀ σ m O hO_sub hO_card
  have ⟨hBd, hBu, hO'_plus_u_card⟩ := matched_plus_partition_props σ₀ τ m O' hO'_sub hO'_card
  obtain ⟨π, hπ⟩ := equivOfPartition
    (Sum.elim (fun uv : Fin Q × Fin Q ↦ O uv.1 uv.2) O_plus_u)
    (Sum.elim (fun uv : Fin Q × Fin Q ↦ O' uv.1 uv.2) O'_plus_u) hAd hBd hAu hBu
    (fun | Sum.inl ⟨u, v⟩ => (hO_card u v).trans (hO'_card u v).symm
         | Sum.inr u => (hO_plus_u_card u).trans (hO'_plus_u_card u).symm)
  let O_plus : Finset (Fin n) := Finset.univ.biUnion O_plus_u
  have hO_plus_card : (O_plus.card : ℝ) = matrixDiscrepancy σ₀ σ τ := by
    rw [Finset.card_biUnion (show ∀ u₁ ∈ (Finset.univ : Finset (Fin Q)), ∀ u₂ ∈ Finset.univ,
      u₁ ≠ u₂ → Disjoint (O_plus_u u₁) (O_plus_u u₂) from fun _ _ _ _ hne ↦
        hAd (fun h ↦ hne (Sum.inr.inj h))), Nat.cast_sum, matrixDiscrepancy_def]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [hO_plus_u_card u, matrixRowDiscrepancy_eq_sum_pos,
      Nat.cast_sub (show ∑ v : Fin Q, m u v ≤ loadCount σ₀.1 u by
        rw [← sum_loadMatrixCount_col σ₀ σ u]; exact Finset.sum_le_sum fun _ _ ↦ min_le_left _ _),
      ← sum_loadMatrixCount_col σ₀ σ u, Nat.cast_sum, Nat.cast_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun v _ ↦ by
      rcases le_total (loadMatrixCount σ₀ σ u v) (loadMatrixCount σ₀ τ u v) with hle | hle <;>
        [simp [m, min_eq_left hle, Nat.sub_eq_zero_of_le hle]; simp [m, hle]]
  have hπ_row : ∀ p : Fin n, σ₀.1 (π p) = σ₀.1 p := fun p ↦ by
    by_cases hp : p ∈ Finset.univ.biUnion (O (σ₀.1 p))
    · rcases Finset.mem_biUnion.mp hp with ⟨v, _, hpv⟩
      exact (Finset.mem_filter.mp (hO'_sub (σ₀.1 p) v (hπ (Sum.inl (σ₀.1 p, v)) p hpv))).2.1
    · exact (Finset.mem_filter.mp (Finset.mem_sdiff.mp (hπ (Sum.inr (σ₀.1 p)) p
        (Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ p, rfl⟩, hp⟩))).1).2
  have hO_match : ∀ p : Fin n, p ∉ O_plus → τ.1 (π p) = σ.1 p := fun p hp ↦ by
    have hp_biU : p ∈ Finset.univ.biUnion (O (σ₀.1 p)) := by
      by_contra hnot; exact hp (Finset.mem_biUnion.mpr ⟨σ₀.1 p, Finset.mem_univ _,
        Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ p, rfl⟩, hnot⟩⟩)
    rcases Finset.mem_biUnion.mp hp_biU with ⟨v, _, hpv⟩
    exact ((Finset.mem_filter.mp (hO'_sub _ v (hπ (Sum.inl (σ₀.1 p, v)) p hpv))).2.2).trans
      ((Finset.mem_filter.mp (hO_sub _ v hpv)).2.2).symm
  have hO_plus_spec : ∀ p ∈ O_plus,
      loadMatrixCount σ₀ τ (σ₀.1 p) (σ.1 p) < loadMatrixCount σ₀ σ (σ₀.1 p) (σ.1 p) ∧
      loadMatrixCount σ₀ σ (σ₀.1 p) (τ.1 (π p)) < loadMatrixCount σ₀ τ (σ₀.1 p) (τ.1 (π p)) := by
    have hlt_of : ∀ (η : ConfigSpace Q n κ) (S : Fin Q → Fin Q → Finset (Fin n)),
        (∀ u v, S u v ⊆ Finset.univ.filter fun q : Fin n ↦ σ₀.1 q = u ∧ η.1 q = v) →
        (∀ u v, (S u v).card = m u v) → ∀ q : Fin n, q ∉ Finset.univ.biUnion (S (σ₀.1 q)) →
          m (σ₀.1 q) (η.1 q) < loadMatrixCount σ₀ η (σ₀.1 q) (η.1 q) :=
      fun η S hSs hSc q hq ↦ (hSc _ _) ▸ (loadMatrixCount_def ..).symm ▸ Finset.card_lt_card
        (Finset.ssubset_iff_subset_ne.mpr ⟨hSs _ _, fun h ↦ hq (Finset.mem_biUnion.mpr
          ⟨η.1 q, Finset.mem_univ _, h ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ q, rfl, rfl⟩⟩)⟩)
    intro p hp; rcases Finset.mem_biUnion.mp hp with ⟨u, _, hpu⟩
    obtain rfl : σ₀.1 p = u := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hpu).1).2
    have hltL := hlt_of σ O hO_sub hO_card p (Finset.mem_sdiff.mp hpu).2
    have hltR := hlt_of τ O' hO'_sub hO'_card (π p)
      ((hπ_row p).symm ▸ (Finset.mem_sdiff.mp (hπ (Sum.inr (σ₀.1 p)) p hpu)).2)
    rw [hπ_row p] at hltR; dsimp only [m] at hltL hltR; exact ⟨by omega, by omega⟩
  have hO_in_row : ∀ v : Fin Q, ∀ p ∈ O u₀ v, p ∉ O_plus ∧ σ₀.1 p = u₀ := fun v p hpO ↦
    let hcell := (Finset.mem_filter.mp (hO_sub u₀ v hpO)).2
    ⟨fun hmem ↦ by
      rcases Finset.mem_biUnion.mp hmem with ⟨u, _, hpu⟩
      obtain rfl : u = u₀ :=
        ((Finset.mem_filter.mp (Finset.mem_sdiff.mp hpu).1).2).symm.trans hcell.1
      exact (Finset.mem_sdiff.mp hpu).2 (Finset.mem_biUnion.mpr ⟨v, Finset.mem_univ _, hpO⟩),
     hcell.1⟩
  have hOc_card : (O_core0 ∪ O_core1).card = 2 * a_o := by
    rw [Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun p h0 h1 ↦
      hv01 (((Finset.mem_filter.mp (hO_sub u₀ v₀ (hOc0_sub h0))).2.2).symm.trans
        (Finset.mem_filter.mp (hO_sub u₀ v₁ (hOc1_sub h1))).2.2)), hOc0_card, hOc1_card, two_mul]
  let cM (v : Fin Q) := κ - max (loadCount σ.1 v) (loadCount τ.1 v)
  let cL (v : Fin Q) := max (loadCount σ.1 v) (loadCount τ.1 v) - loadCount σ.1 v
  let cR (v : Fin Q) := max (loadCount σ.1 v) (loadCount τ.1 v) - loadCount τ.1 v
  let Dvac := ∑ v : Fin Q, cL v
  have hsum_vac : ∀ η : ConfigSpace Q n κ, ∑ v : Fin Q, (κ - loadCount η.1 v) = κ * Q - n :=
    fun η ↦ by
      have hadd := Finset.sum_congr (s₁ := Finset.univ) rfl fun v _ ↦ Nat.sub_add_cancel (η.2 v)
      rw [Finset.sum_add_distrib, sum_loadCount, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, smul_eq_mul, Nat.mul_comm] at hadd; omega
  have hsplitL : ∀ v, cM v + cL v = κ - loadCount σ.1 v := fun v ↦ by
    dsimp only [cM, cL]; have := σ.2 v; have := τ.2 v; omega
  have hsplitR : ∀ v, cM v + cR v = κ - loadCount τ.1 v := fun v ↦ by
    dsimp only [cM, cR]; have := σ.2 v; have := τ.2 v; omega
  have htotL : (∑ v : Fin Q, cM v) + Dvac = κ * Q - n := by
    dsimp only [Dvac]; rw [← Finset.sum_add_distrib]; simpa only [hsplitL] using hsum_vac σ
  have htotR : ∑ v : Fin Q, cR v = Dvac := by
    have : (∑ v : Fin Q, cM v) + ∑ v : Fin Q, cR v = κ * Q - n := by
      rw [← Finset.sum_add_distrib]; simpa only [hsplitR] using hsum_vac τ
    omega
  let e_split : Fin (κ * Q - n) ≃ (Σ v : Fin Q, Fin (cM v)) ⊕ Fin Dvac :=
    Fintype.equivOfCardEq (by simp [htotL])
  let eL : Fin Dvac ≃ Σ v : Fin Q, Fin (cL v) := Fintype.equivOfCardEq (by simp [Dvac])
  let eR : Fin Dvac ≃ Σ v : Fin Q, Fin (cR v) := Fintype.equivOfCardEq (by simp [htotR])
  let vacσ := splitVacSeq e_split eL; let vacτ := splitVacSeq e_split eR
  let swapFn : (Σ v : Fin Q, Fin (cM v)) ⊕ Fin Dvac → (Σ v : Fin Q, Fin (cM v)) ⊕ Fin Dvac
    | Sum.inl ⟨v, r⟩ =>
      if h0 : v = v₀ ∧ r.1 < b_o then Sum.inl ⟨v₁, ⟨r.1, lt_of_lt_of_le h0.2 (hb v₁)⟩⟩
      else if h1 : v = v₁ ∧ r.1 < b_o then Sum.inl ⟨v₀, ⟨r.1, lt_of_lt_of_le h1.2 (hb v₀)⟩⟩
      else Sum.inl ⟨v, r⟩
    | Sum.inr k => Sum.inr k
  have hswap_inv : Function.Involutive swapFn := fun
    | Sum.inr _ => rfl
    | Sum.inl ⟨v, r⟩ => by
      dsimp only [swapFn]; split_ifs with h0 h1
      · rcases h0 with ⟨rfl, hr⟩; simp [hv01.symm, hr]
      · rcases h1 with ⟨rfl, hr⟩; simp [hr]
      · simp [h0, h1]
  let swap_o := e_split.trans (hswap_inv.toPerm.trans e_split.symm)
  let V_plus := Finset.univ.image fun k : Fin Dvac ↦ e_split.symm (Sum.inr k)
  let V_core (v : Fin Q) := Finset.univ.image fun r : Fin b_o ↦
    e_split.symm (Sum.inl ⟨v, ⟨r.1, lt_of_lt_of_le r.2 (hb v)⟩⟩)
  have hVc_card : ∀ v : Fin Q, (V_core v).card = b_o := fun v ↦ by
    have hinj : Function.Injective (fun r : Fin b_o ↦
        e_split.symm (Sum.inl ⟨v, ⟨r.1, lt_of_lt_of_le r.2 (hb v)⟩⟩)) := fun _ _ h ↦
      Fin.ext (congrArg (Fin.val : Fin (cM v) → ℕ)
        (eq_of_heq (Sigma.mk.inj_iff.mp (Sum.inl.inj (e_split.symm.injective h))).2))
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  have hV_plus_card : (V_plus.card : ℝ) = loadDiscrepancy (toLoad σ) (toLoad τ) := by
    rw [Finset.card_image_of_injective _ (fun _ _ h ↦ Sum.inr.inj (e_split.symm.injective h)),
      Finset.card_univ, Fintype.card_fin, loadDiscrepancy_symm, loadDiscrepancy_eq_sum_pos]
    dsimp only [Dvac, cL]; rw [Nat.cast_sum]; refine Finset.sum_congr rfl fun v _ ↦ ?_
    simp only [toLoad_apply]; rcases le_total (loadCount σ.1 v) (loadCount τ.1 v) with hle | hle <;>
      [rw [max_eq_right hle]; rw [max_eq_left hle, Nat.sub_self, Nat.sub_eq_zero_of_le hle]]
  have hV_match : ∀ j, j ∉ V_plus → vacτ j = vacσ j := fun j hj ↦ by
    dsimp only [vacσ, vacτ, splitVacSeq]; cases hx : e_split j with
    | inl _ => rfl
    | inr k => exact absurd (Finset.mem_image.mpr ⟨k, Finset.mem_univ k,
        by rw [← hx, e_split.symm_apply_apply]⟩) hj
  have hVc_not : ∀ (v : Fin Q) (r : Fin b_o),
      e_split.symm (Sum.inl ⟨v, ⟨r.1, lt_of_lt_of_le r.2 (hb v)⟩⟩) ∉ V_plus := fun v r hmem ↦
    let ⟨_, _, hk⟩ := Finset.mem_image.mp hmem; Sum.inr_ne_inl (e_split.symm.injective hk)
  have hswap_out : ∀ j, j ∉ V_core v₀ → j ∉ V_core v₁ → swap_o j = j := fun j hj0 hj1 ↦ by
    change e_split.symm (swapFn (e_split j)) = j; cases hx : e_split j with
    | inr k => change e_split.symm (Sum.inr k) = j; rw [← hx, e_split.symm_apply_apply]
    | inl vr =>
      rcases vr with ⟨v, r⟩
      have hnot : ∀ w, j ∉ V_core w → ¬ (v = w ∧ r.1 < b_o) := fun w hw ⟨hvw, hr⟩ ↦ by
        subst hvw; exact hw (Finset.mem_image.mpr ⟨⟨r.1, hr⟩, Finset.mem_univ _,
          by rw [← hx, e_split.symm_apply_apply]⟩)
      rw [show swapFn (Sum.inl ⟨v, r⟩) = Sum.inl ⟨v, r⟩ by
        dsimp only [swapFn]; rw [dite_eq_right (hnot v₀ hj0), dite_eq_right (hnot v₁ hj1)],
        ← hx, e_split.symm_apply_apply]
  exact ⟨⟨u₀, v₀, v₁, hv₀_lt, hv₁_gt, π, hπ_row, O_plus, O_core0 ∪ O_core1,
    hO_plus_card, hO_match, hO_plus_spec,
    fun p hp ↦ (Finset.mem_union.mp hp).elim (fun h ↦ hO_in_row v₀ p (hOc0_sub h))
      (fun h ↦ hO_in_row v₁ p (hOc1_sub h)), hOc_card, vacσ, vacτ,
    isVacancySeq_splitVacSeq σ cM cL hsplitL e_split eL,
    isVacancySeq_splitVacSeq τ cM cR hsplitR e_split eR, V_plus, V_core v₀, V_core v₁, swap_o,
    hV_plus_card, hV_match,
    fun j hj ↦ by rcases Finset.mem_image.mp hj with ⟨r, _, rfl⟩
                  exact ⟨hVc_not v₀ r, by simp [vacσ, splitVacSeq],
                    by simp [vacτ, splitVacSeq, swap_o, swapFn, r.2]⟩,
    fun j hj ↦ by rcases Finset.mem_image.mp hj with ⟨r, _, rfl⟩
                  exact ⟨hVc_not v₁ r, by simp [vacσ, splitVacSeq],
                    by simp [vacτ, splitVacSeq, swap_o, swapFn, hv01.symm, r.2]⟩,
    hVc_card v₀, hVc_card v₁, hswap_out⟩⟩

private noncomputable def chooseFig2Alignment {Q n κ : ℕ} {ρ δ cStar : ℝ}
    {σ₀ σ τ : ConfigSpace Q n κ} (hA : MatrixCouplingActive Q n κ ρ δ cStar σ₀ σ τ) :
    Fig2Alignment σ₀ σ τ :=
  Classical.choice (exists_fig2Alignment hA.2.2.2.1 hA.2.2.2.2.2.2.1 hA.2.2.2.2.2.2.2)

private def fig2VacEquiv {Q n κ : ℕ} {σ₀ σ τ : ConfigSpace Q n κ}
    (A : Fig2Alignment σ₀ σ τ) (p : Fin n) : Fin (κ * Q - n) ≃ Fin (κ * Q - n) :=
  if p ∈ A.O_core then A.swap_o else Equiv.refl _

private def fig2StepL {Q n κ : ℕ} {σ₀ σ τ : ConfigSpace Q n κ}
    (A : Fig2Alignment σ₀ σ τ) (p : Fin n) (j : Fin (κ * Q - n)) : ConfigSpace Q n κ :=
  vacStep σ A.vacσ A.hvacσ p j

private def fig2StepR {Q n κ : ℕ} {σ₀ σ τ : ConfigSpace Q n κ}
    (A : Fig2Alignment σ₀ σ τ) (p : Fin n) (j : Fin (κ * Q - n)) : ConfigSpace Q n κ :=
  vacStep τ A.vacτ A.hvacτ (A.π p) (fig2VacEquiv A p j)

/-! ### 5. Coupled Transition Matrix, Markov Kernel, Marginals, and Absorption -/

private noncomputable def matrixCouplingEntry (Q n κ : ℕ) (ρ δ cStar : ℝ)
    (σ₀ σ τ σ' τ' : ConfigSpace Q n κ) : ℝ := by
  classical
  exact if hM : toLoadMatrix σ₀ σ = toLoadMatrix σ₀ τ then
    if τ' = relabelConfig (matchEquiv hM) σ' then glauberMatrix Q n κ σ σ' else 0
  else if hA : MatrixCouplingActive Q n κ ρ δ cStar σ₀ σ τ then
    (if σ' = σ ∧ τ' = τ then 1 / (1 + (κ * Q : ℝ) - (n : ℝ)) else 0) +
    (1 / ((n : ℝ) * (1 + (κ * Q : ℝ) - (n : ℝ)))) * ∑ i : Fin n, ∑ j : Fin (κ * Q - n),
      if fig2StepL (chooseFig2Alignment hA) i j = σ' ∧
        fig2StepR (chooseFig2Alignment hA) i j = τ' then (1 : ℝ) else 0
  else glauberMatrix Q n κ σ σ' * glauberMatrix Q n κ τ τ'

/-- One-step Figure 2 alignment coupling transition matrix on
`ConfigSpace Q n κ × ConfigSpace Q n κ` (Lemma `Lem:coupling_matrix`). -/
noncomputable def matrixCouplingMatrix (Q n κ : ℕ) (ρ δ cStar : ℝ) (σ₀ : ConfigSpace Q n κ) :
    Matrix (ConfigSpace Q n κ × ConfigSpace Q n κ) (ConfigSpace Q n κ × ConfigSpace Q n κ) ℝ :=
  Matrix.of fun p q ↦ matrixCouplingEntry Q n κ ρ δ cStar σ₀ p.1 p.2 q.1 q.2

/-- Nonnegativity of every entry of `matrixCouplingMatrix`. -/
lemma matrixCouplingMatrix_nonneg (Q n κ : ℕ) (ρ δ cStar : ℝ) (σ₀ : ConfigSpace Q n κ)
    (p q : ConfigSpace Q n κ × ConfigSpace Q n κ) :
    0 ≤ matrixCouplingMatrix Q n κ ρ δ cStar σ₀ p q := by
  classical
  change 0 ≤ matrixCouplingEntry Q n κ ρ δ cStar σ₀ p.1 p.2 q.1 q.2
  dsimp only [matrixCouplingEntry]; by_cases hM : toLoadMatrix σ₀ p.1 = toLoadMatrix σ₀ p.2
  · rw [dite_eq_left hM]; split_ifs <;>
      [exact (isStochasticMatrix_glauberMatrix Q n κ).nonneg p.1 q.1; exact le_rfl]
  · rw [dite_eq_right hM]; by_cases hA : MatrixCouplingActive Q n κ ρ δ cStar σ₀ p.1 p.2
    · rw [dite_eq_left hA]
      have hden : (0 : ℝ) < 1 + (κ * Q : ℝ) - (n : ℝ) := by
        linarith [show (n : ℝ) ≤ (κ * Q : ℝ) by exact_mod_cast le_mul_of_configSpace p.1]
      exact add_nonneg (by split_ifs <;> positivity) (mul_nonneg (by positivity)
        (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num))
    · rw [dite_eq_right hA]; exact mul_nonneg
        ((isStochasticMatrix_glauberMatrix Q n κ).nonneg p.1 q.1)
        ((isStochasticMatrix_glauberMatrix Q n κ).nonneg p.2 q.2)

/-- First marginal of `matrixCouplingMatrix` is `glauberMatrix Q n κ`. -/
theorem matrixCouplingMatrix_fst_marginal (Q n κ : ℕ) (ρ δ cStar : ℝ)
    (σ₀ σ τ σ' : ConfigSpace Q n κ) :
    ∑ τ' : ConfigSpace Q n κ,
      matrixCouplingMatrix Q n κ ρ δ cStar σ₀ (σ, τ) (σ', τ') = glauberMatrix Q n κ σ σ' := by
  classical
  change (∑ τ' : ConfigSpace Q n κ, matrixCouplingEntry Q n κ ρ δ cStar σ₀ σ τ σ' τ') = _
  dsimp only [matrixCouplingEntry]; by_cases hM : toLoadMatrix σ₀ σ = toLoadMatrix σ₀ τ
  · simp_rw [dite_eq_left hM]; rw [Finset.sum_eq_single (relabelConfig (matchEquiv hM) σ')
      (fun _ _ hne ↦ ite_eq_right hne) (fun h ↦ absurd (Finset.mem_univ _) h), ite_eq_left rfl]
  · simp_rw [dite_eq_right hM]; by_cases hA : MatrixCouplingActive Q n κ ρ δ cStar σ₀ σ τ
    · simp_rw [dite_eq_left hA]; let A := chooseFig2Alignment hA
      rw [Finset.sum_add_distrib, ← Finset.mul_sum,
        Finset.sum_eq_single τ (fun _ _ hne ↦ by simp [hne]) (fun h ↦ absurd (Finset.mem_univ _) h),
        show (∑ τ' : ConfigSpace Q n κ, ∑ i : Fin n, ∑ j : Fin (κ * Q - n),
          if fig2StepL A i j = σ' ∧ fig2StepR A i j = τ' then (1 : ℝ) else 0) =
          ∑ i : Fin n, ∑ j : Fin (κ * Q - n), if vacStep σ A.vacσ A.hvacσ i j = σ' then (1 : ℝ)
            else 0 by
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.sum_eq_single (fig2StepR A i j) (fun _ _ hne ↦ by simp [hne.symm])
            (fun h ↦ absurd (Finset.mem_univ _) h)]; simp [fig2StepL],
        show (if σ' = σ ∧ τ = τ then 1 / (1 + (κ * Q : ℝ) - (n : ℝ)) else 0) =
          if σ' = σ then 1 / (1 + (κ * Q : ℝ) - (n : ℝ)) else 0 by simp]
      exact (glauberMatrix_eq_vacStep_sum hA.2.2.2.2.1 σ σ' A.vacσ A.hvacσ).symm
    · simp_rw [dite_eq_right hA]
      rw [← Finset.mul_sum, (isStochasticMatrix_glauberMatrix Q n κ).row_sum τ, mul_one]

/-- Second marginal of `matrixCouplingMatrix` is `glauberMatrix Q n κ`. -/
theorem matrixCouplingMatrix_snd_marginal (Q n κ : ℕ) (ρ δ cStar : ℝ)
    (σ₀ σ τ τ' : ConfigSpace Q n κ) :
    ∑ σ' : ConfigSpace Q n κ,
      matrixCouplingMatrix Q n κ ρ δ cStar σ₀ (σ, τ) (σ', τ') = glauberMatrix Q n κ τ τ' := by
  classical
  change (∑ σ' : ConfigSpace Q n κ, matrixCouplingEntry Q n κ ρ δ cStar σ₀ σ τ σ' τ') = _
  dsimp only [matrixCouplingEntry]; by_cases hM : toLoadMatrix σ₀ σ = toLoadMatrix σ₀ τ
  · simp_rw [dite_eq_left hM]
    have hrelσ : relabelConfig (matchEquiv hM) σ = τ := ConfigSpace.ext (funext fun q ↦ by
      change σ.1 ((matchEquiv hM).symm q) = τ.1 q
      rw [← (matchEquiv_spec hM ((matchEquiv hM).symm q)).2, (matchEquiv hM).apply_symm_apply])
    rw [Finset.sum_eq_single ((relabelConfig (matchEquiv hM)).symm τ')
      (fun _ _ hne ↦ ite_eq_right fun heq ↦ hne (by rw [heq, Equiv.symm_apply_apply]))
      (fun h ↦ absurd (Finset.mem_univ _) h), ite_eq_left (Equiv.apply_symm_apply _ _).symm,
      ← glauberMatrix_relabelConfig (matchEquiv hM), hrelσ, Equiv.apply_symm_apply]
  · simp_rw [dite_eq_right hM]; by_cases hA : MatrixCouplingActive Q n κ ρ δ cStar σ₀ σ τ
    · simp_rw [dite_eq_left hA]; let A := chooseFig2Alignment hA
      rw [Finset.sum_add_distrib, ← Finset.mul_sum,
        Finset.sum_eq_single σ (fun _ _ hne ↦ by simp [hne]) (fun h ↦ absurd (Finset.mem_univ _) h),
        show (∑ σ' : ConfigSpace Q n κ, ∑ i : Fin n, ∑ j : Fin (κ * Q - n),
          if fig2StepL A i j = σ' ∧ fig2StepR A i j = τ' then (1 : ℝ) else 0) =
          ∑ q : Fin n, ∑ j' : Fin (κ * Q - n),
            if vacStep τ A.vacτ A.hvacτ q j' = τ' then (1 : ℝ) else 0 by
          rw [Finset.sum_comm]; simp_rw [show ∀ i : Fin n, (∑ σ', ∑ j,
              if fig2StepL A i j = σ' ∧ fig2StepR A i j = τ' then (1 : ℝ) else 0) =
            ∑ j', if vacStep τ A.vacτ A.hvacτ (A.π i) j' = τ' then (1 : ℝ) else 0 from fun i ↦ by
            rw [Finset.sum_comm]; simp_rw [show ∀ j, (∑ σ', if fig2StepL A i j = σ' ∧
                fig2StepR A i j = τ' then (1 : ℝ) else 0) =
              if fig2StepR A i j = τ' then (1 : ℝ) else 0 from fun j ↦ by
                rw [Finset.sum_eq_single (fig2StepL A i j) (fun _ _ hne ↦ by simp [hne.symm])
                  (fun h ↦ absurd (Finset.mem_univ _) h)]; simp]
            exact Equiv.sum_comp (fig2VacEquiv A i) fun j' ↦
              if vacStep τ A.vacτ A.hvacτ (A.π i) j' = τ' then (1 : ℝ) else 0]
          exact Equiv.sum_comp A.π fun q ↦ ∑ j' : Fin (κ * Q - n),
            if vacStep τ A.vacτ A.hvacτ q j' = τ' then (1 : ℝ) else 0,
        show (if σ = σ ∧ τ' = τ then 1 / (1 + (κ * Q : ℝ) - (n : ℝ)) else 0) =
          if τ' = τ then 1 / (1 + (κ * Q : ℝ) - (n : ℝ)) else 0 by simp]
      exact (glauberMatrix_eq_vacStep_sum hA.2.2.2.2.1 τ τ' A.vacτ A.hvacτ).symm
    · simp_rw [dite_eq_right hA]
      rw [← Finset.sum_mul, (isStochasticMatrix_glauberMatrix Q n κ).row_sum σ, one_mul]

/-- `matrixCouplingMatrix` is row-stochastic. -/
theorem isStochasticMatrix_matrixCouplingMatrix (Q n κ : ℕ) (ρ δ cStar : ℝ)
    (σ₀ : ConfigSpace Q n κ) : IsStochasticMatrix (matrixCouplingMatrix Q n κ ρ δ cStar σ₀) := by
  refine ⟨matrixCouplingMatrix_nonneg Q n κ ρ δ cStar σ₀, fun ⟨σ, τ⟩ ↦ ?_⟩
  rw [Fintype.sum_prod_type]; simp_rw [matrixCouplingMatrix_fst_marginal]
  exact (isStochasticMatrix_glauberMatrix Q n κ).row_sum σ

/-- Markov kernel associated to `matrixCouplingMatrix`. -/
noncomputable def matrixCouplingKernel (Q n κ : ℕ) (ρ δ cStar : ℝ) (σ₀ : ConfigSpace Q n κ) :
    Kernel (ConfigSpace Q n κ × ConfigSpace Q n κ) (ConfigSpace Q n κ × ConfigSpace Q n κ) :=
  stochasticToKernel (isStochasticMatrix_matrixCouplingMatrix Q n κ ρ δ cStar σ₀)

/-- `matrixCouplingKernel` is a Markov kernel. -/
instance instIsMarkovKernelMatrixCouplingKernel (Q n κ : ℕ) (ρ δ cStar : ℝ)
    (σ₀ : ConfigSpace Q n κ) : IsMarkovKernel (matrixCouplingKernel Q n κ ρ δ cStar σ₀) := by
  unfold matrixCouplingKernel; infer_instance

/-- Singleton transition probability of `matrixCouplingKernel`. -/
lemma matrixCouplingKernel_apply_singleton (Q n κ : ℕ) (ρ δ cStar : ℝ)
    (σ₀ : ConfigSpace Q n κ) (p q : ConfigSpace Q n κ × ConfigSpace Q n κ) :
    matrixCouplingKernel Q n κ ρ δ cStar σ₀ p {q} =
      ENNReal.ofReal (matrixCouplingMatrix Q n κ ρ δ cStar σ₀ p q) :=
  stochasticToKernel_apply_singleton _ p q

/-- Every transition `matrixCouplingKernel ... (σ, τ)` is a Markovian coupling of
`glauberKernel Q n κ σ` and `glauberKernel Q n κ τ`. -/
theorem matrixCouplingKernel_isCoupling (Q n κ : ℕ) (ρ δ cStar : ℝ) (σ₀ : ConfigSpace Q n κ)
    (p : ConfigSpace Q n κ × ConfigSpace Q n κ) :
    TauCeti.IsCoupling (matrixCouplingKernel Q n κ ρ δ cStar σ₀ p)
      (glauberKernel Q n κ p.1) (glauberKernel Q n κ p.2) := by
  classical
  refine ⟨Measure.ext_of_singleton fun σ' ↦ ?_, Measure.ext_of_singleton fun τ' ↦ ?_⟩
  · rw [Measure.fst_apply (measurableSet_singleton σ'), glauberKernel_apply_singleton,
      show Prod.fst ⁻¹' ({σ'} : Set _) = ⋃ τ' ∈ (Finset.univ : Finset (ConfigSpace Q n κ)),
        {(σ', τ')} by ext ⟨_, _⟩; simp [eq_comm], measure_biUnion_finset (fun _ _ _ _ h ↦
        Set.disjoint_singleton.mpr fun e ↦ h (Prod.mk.inj e).2) fun _ _ ↦ measurableSet_singleton _]
    simp_rw [matrixCouplingKernel_apply_singleton]; rw [← ENNReal.ofReal_sum_of_nonneg
      (fun _ _ ↦ matrixCouplingMatrix_nonneg ..), matrixCouplingMatrix_fst_marginal]
  · rw [Measure.snd_apply (measurableSet_singleton τ'), glauberKernel_apply_singleton,
      show Prod.snd ⁻¹' ({τ'} : Set _) = ⋃ σ' ∈ (Finset.univ : Finset (ConfigSpace Q n κ)),
        {(σ', τ')} by ext ⟨_, _⟩; simp [eq_comm], measure_biUnion_finset (fun _ _ _ _ h ↦
        Set.disjoint_singleton.mpr fun e ↦ h (Prod.mk.inj e).1) fun _ _ ↦ measurableSet_singleton _]
    simp_rw [matrixCouplingKernel_apply_singleton]; rw [← ENNReal.ofReal_sum_of_nonneg
      (fun _ _ ↦ matrixCouplingMatrix_nonneg ..), matrixCouplingMatrix_snd_marginal]

/-- Zero load-matrix discrepancy is absorbing under `matrixCouplingMatrix`. -/
theorem matrixCouplingMatrix_zero_absorbing (Q n κ : ℕ) (ρ δ cStar : ℝ)
    {σ₀ σ τ σ' τ' : ConfigSpace Q n κ} (h0 : matrixDiscrepancy σ₀ σ τ = 0)
    (hne : matrixDiscrepancy σ₀ σ' τ' ≠ 0) :
    matrixCouplingMatrix Q n κ ρ δ cStar σ₀ (σ, τ) (σ', τ') = 0 := by
  classical
  have hM : toLoadMatrix σ₀ σ = toLoadMatrix σ₀ τ := matrixDiscrepancy_eq_zero_iff.mp h0
  change matrixCouplingEntry Q n κ ρ δ cStar σ₀ σ τ σ' τ' = 0
  dsimp only [matrixCouplingEntry]; rw [dite_eq_left hM]
  refine ite_eq_right fun heq ↦ hne (matrixDiscrepancy_eq_zero_iff.mpr ?_)
  rw [heq]
  exact (toLoadMatrix_relabelConfig (matchEquiv hM) σ₀ σ' fun p ↦ (matchEquiv_spec hM p).1).symm

/-! ### 6. Discrepancy Increment Analysis, Drift, and Variance Bounds -/

private lemma abs_sum_int_add_indicator_le {Q : ℕ} (f : Fin Q → ℤ) (a : Fin Q) (s : ℤ)
    (hs : |s| ≤ 1) :
    |(∑ x : Fin Q, |f x + if a = x then s else 0|) - (∑ x : Fin Q, |f x|)| ≤ 1 := by
  rw [← Finset.sum_sub_distrib, Finset.sum_eq_single a
    (fun _ _ hxa ↦ by simp [hxa.symm]) (fun h ↦ absurd (Finset.mem_univ a) h), ite_eq_left rfl]
  have h1 := abs_add_le (f a) s; have h2 := abs_add_le (f a + s) (-s)
  simp only [add_neg_cancel_right, abs_neg] at h2; rw [abs_le]; constructor <;> linarith

private lemma abs_sum_int_add_sub_abs_le_two {Q : ℕ} (f : Fin Q → ℤ) (a b : Fin Q) :
    |(∑ x : Fin Q, |f x + (if a = x then 1 else 0) - (if b = x then 1 else 0)|) -
      (∑ x : Fin Q, |f x|)| ≤ 2 := by
  let f1 (x : Fin Q) := f x + if a = x then 1 else 0
  have h1 := abs_sum_int_add_indicator_le f a 1 (by norm_num)
  have h2 : |(∑ x : Fin Q, |f1 x - if b = x then 1 else 0|) - (∑ x : Fin Q, |f1 x|)| ≤ 1 := by
    simpa only [sub_eq_add_neg, neg_ite, neg_zero] using
      abs_sum_int_add_indicator_le f1 b (-1) (by norm_num)
  have htri := abs_add_le ((∑ x : Fin Q, |f1 x - if b = x then 1 else 0|) - ∑ x : Fin Q, |f1 x|)
    ((∑ x : Fin Q, |f1 x|) - ∑ x : Fin Q, |f x|)
  rw [show ((∑ x : Fin Q, |f1 x - if b = x then 1 else 0|) - ∑ x : Fin Q, |f1 x|) +
      ((∑ x : Fin Q, |f1 x|) - ∑ x : Fin Q, |f x|) =
      (∑ x : Fin Q, |f x + (if a = x then 1 else 0) - (if b = x then 1 else 0)|) -
        ∑ x : Fin Q, |f x| by simp only [f1]; ring] at htri; linarith

private lemma abs_sum_int_two_coords {Q : ℕ} (d : Fin Q → ℤ) {a b : Fin Q} (hab : a ≠ b) :
    (∑ x : Fin Q, |d x + (if a = x then 1 else 0) - (if b = x then 1 else 0)|) -
      (∑ x : Fin Q, |d x|) = (|d a + 1| - |d a|) + (|d b - 1| - |d b|) := by
  rw [← Finset.sum_sub_distrib, ← Finset.add_sum_erase _ _ (Finset.mem_univ a),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩),
    Finset.sum_eq_zero fun _ hx ↦ by simp [(Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1.symm,
      (Finset.mem_erase.mp hx).1.symm],
    add_zero, ite_eq_left rfl, ite_eq_right hab.symm, ite_eq_right hab, ite_eq_left rfl,
    add_zero, sub_zero]

private lemma paired_update_discrepancy_eq_int_sum {Q n κ : ℕ} (σ₀ σ τ : ConfigSpace Q n κ)
    (p q : Fin n) (v' w' : Fin Q) (hp : v' = σ.1 p ∨ loadCount σ.1 v' < κ)
    (hq : w' = τ.1 q ∨ loadCount τ.1 w' < κ) (hrow : σ₀.1 q = σ₀.1 p) :
    let u := σ₀.1 p
    let d (x : Fin Q) := (loadMatrixCount σ₀ σ u x : ℤ) - (loadMatrixCount σ₀ τ u x : ℤ)
    let d' (x : Fin Q) := d x + (if v' = x then 1 else 0) - (if σ.1 p = x then 1 else 0)
      - (if w' = x then 1 else 0) + (if τ.1 q = x then 1 else 0)
    matrixDiscrepancy σ₀ (updateConfig σ p v' hp) (updateConfig τ q w' hq) -
      matrixDiscrepancy σ₀ σ τ =
      (1 / 2 : ℝ) * (((∑ x : Fin Q, |d' x|) - ∑ x : Fin Q, |d x| : ℤ) : ℝ) := by
  dsimp only
  have hother : ∀ u' : Fin Q, u' ≠ σ₀.1 p →
      matrixRowDiscrepancy σ₀ (updateConfig σ p v' hp) (updateConfig τ q w' hq) u' =
        matrixRowDiscrepancy σ₀ σ τ u' := fun u' hu' ↦ by
    simp only [matrixRowDiscrepancy_def]; congr 1; refine Finset.sum_congr rfl fun x _ ↦ ?_
    have h1 := loadMatrixCount_updateConfig σ₀ σ p v' hp u' x
    have h2 := loadMatrixCount_updateConfig σ₀ τ q w' hq u' x
    rw [ite_eq_right (fun h ↦ hu' h.1.symm), ite_eq_right (fun h ↦ hu' h.1.symm), sub_self] at h1
    rw [hrow, ite_eq_right (fun h ↦ hu' h.1.symm), ite_eq_right (fun h ↦ hu' h.1.symm),
      sub_self] at h2; congr 1; linarith
  rw [matrixDiscrepancy_def, matrixDiscrepancy_def, ← Finset.sum_sub_distrib,
    Finset.sum_eq_single (σ₀.1 p) (fun u' _ hu' ↦ by rw [hother u' hu', sub_self])
      (fun h ↦ absurd (Finset.mem_univ _) h), matrixRowDiscrepancy_def, matrixRowDiscrepancy_def,
    ← mul_sub]
  congr 1; simp only [Int.cast_sub, Int.cast_sum, Int.cast_abs, Int.cast_natCast]; congr 1
  refine Finset.sum_congr rfl fun x _ ↦ congrArg abs ?_
  have h1 := loadMatrixCount_updateConfig σ₀ σ p v' hp (σ₀.1 p) x
  have h2 := loadMatrixCount_updateConfig σ₀ τ q w' hq (σ₀.1 p) x
  rw [hrow] at h2; simp only [true_and] at h1 h2
  simp only [Int.cast_add, Int.cast_sub, Int.cast_natCast, apply_ite Int.cast, Int.cast_one,
    Int.cast_zero]; linarith

private lemma single_adj_matrixDiscrepancy_le_one {Q n κ : ℕ} (σ₀ σ σ' τ : ConfigSpace Q n κ)
    (hadj : σ' = σ ∨ ∃ i : Fin n, ∀ j : Fin n, j ≠ i → σ.1 j = σ'.1 j) :
    |matrixDiscrepancy σ₀ σ' τ - matrixDiscrepancy σ₀ σ τ| ≤ 1 := by
  classical
  rcases hadj with rfl | ⟨i, hi⟩
  · simp
  · have heq : Function.update σ.1 i (σ'.1 i) = σ'.1 := funext fun j ↦ by
      rw [Function.update_apply]; split_ifs with hji <;> [exact hji ▸ rfl; exact hi j hji]
    have hw : σ'.1 i = σ.1 i ∨ loadCount σ.1 (σ'.1 i) < κ :=
      (eq_or_ne (σ'.1 i) (σ.1 i)).imp_right fun h ↦ by
        have h1 := loadCount_update_target σ.1 i h; rw [heq] at h1; have := σ'.2 (σ'.1 i); omega
    have hbase := paired_update_discrepancy_eq_int_sum σ₀ σ τ i i (σ'.1 i) (τ.1 i)
      hw (Or.inl rfl) rfl
    dsimp only at hbase
    rw [show updateConfig σ i (σ'.1 i) hw = σ' from ConfigSpace.ext (by rw [updateConfig_val, heq]),
      show updateConfig τ i (τ.1 i) (Or.inl rfl) = τ from
        ConfigSpace.ext (by simp [updateConfig_val])] at hbase
    let d (x : Fin Q) := (loadMatrixCount σ₀ σ (σ₀.1 i) x : ℤ) - loadMatrixCount σ₀ τ (σ₀.1 i) x
    rw [hbase, show (∑ x : Fin Q, |d x + (if σ'.1 i = x then 1 else 0) -
        (if σ.1 i = x then 1 else 0) - (if τ.1 i = x then 1 else 0) +
        (if τ.1 i = x then 1 else 0)|) =
        ∑ x : Fin Q, |d x + (if σ'.1 i = x then 1 else 0) - (if σ.1 i = x then 1 else 0)| from
      Finset.sum_congr rfl fun _ _ ↦ congrArg abs (by ring),
      abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2), ← Int.cast_abs]
    have hleR : ((|(∑ x : Fin Q, |d x + (if σ'.1 i = x then 1 else 0) -
        (if σ.1 i = x then 1 else 0)|) - (∑ x : Fin Q, |d x|)| : ℤ) : ℝ) ≤ 2 :=
      (Int.cast_le (R := ℝ)).mpr (abs_sum_int_add_sub_abs_le_two d (σ'.1 i) (σ.1 i))
    linarith

/-- Every positive-probability transition under `matrixCouplingMatrix` changes
`matrixDiscrepancy` by at most `2`. -/
theorem matrixCouplingMatrix_step_discrepancy_le_two (Q n κ : ℕ) (ρ δ cStar : ℝ)
    {σ₀ σ τ σ' τ' : ConfigSpace Q n κ}
    (hpos : 0 < matrixCouplingMatrix Q n κ ρ δ cStar σ₀ (σ, τ) (σ', τ')) :
    |matrixDiscrepancy σ₀ σ' τ' - matrixDiscrepancy σ₀ σ τ| ≤ 2 := by
  have hadj : ∀ {η η' : ConfigSpace Q n κ}, 0 < glauberMatrix Q n κ η η' →
      η' = η ∨ ∃ i : Fin n, ∀ j : Fin n, j ≠ i → η.1 j = η'.1 j := fun h ↦
    (eq_or_ne _ _).imp_right fun hne ↦ by
      by_contra hnot; linarith [glauberMatrix_apply_of_not_adj (Ne.symm hne) hnot]
  have hb1 := single_adj_matrixDiscrepancy_le_one σ₀ σ σ' τ <| hadj <|
    (matrixCouplingMatrix_fst_marginal Q n κ ρ δ cStar σ₀ σ τ σ') ▸ lt_of_lt_of_le hpos
      (Finset.single_le_sum (fun τ'' _ ↦ matrixCouplingMatrix_nonneg Q n κ ρ δ cStar σ₀
        (σ, τ) (σ', τ'')) (Finset.mem_univ τ'))
  have hb2 : |matrixDiscrepancy σ₀ σ' τ' - matrixDiscrepancy σ₀ σ' τ| ≤ 1 := by
    rw [matrixDiscrepancy_symm σ₀ σ' τ', matrixDiscrepancy_symm σ₀ σ' τ]
    exact single_adj_matrixDiscrepancy_le_one σ₀ τ τ' σ' <| hadj <|
      (matrixCouplingMatrix_snd_marginal Q n κ ρ δ cStar σ₀ σ τ τ') ▸ lt_of_lt_of_le hpos
        (Finset.single_le_sum (fun σ'' _ ↦ matrixCouplingMatrix_nonneg Q n κ ρ δ cStar σ₀
          (σ, τ) (σ'', τ')) (Finset.mem_univ σ'))
  have htri := abs_add_le (matrixDiscrepancy σ₀ σ' τ' - matrixDiscrepancy σ₀ σ' τ)
    (matrixDiscrepancy σ₀ σ' τ - matrixDiscrepancy σ₀ σ τ)
  rw [show (matrixDiscrepancy σ₀ σ' τ' - matrixDiscrepancy σ₀ σ' τ) +
      (matrixDiscrepancy σ₀ σ' τ - matrixDiscrepancy σ₀ σ τ) =
      matrixDiscrepancy σ₀ σ' τ' - matrixDiscrepancy σ₀ σ τ by ring] at htri; linarith

private lemma fig2_step_delta_bounds {Q n κ : ℕ} {σ₀ σ τ : ConfigSpace Q n κ}
    (A : Fig2Alignment σ₀ σ τ) (p : Fin n) (j : Fin (κ * Q - n)) :
    let Δ := matrixDiscrepancy σ₀ (fig2StepL A p j) (fig2StepR A p j) - matrixDiscrepancy σ₀ σ τ
    (p ∈ A.O_core → j ∈ A.V_core0 → Δ = -1) ∧ (p ∈ A.O_core → j ∈ A.V_core1 → Δ = 1) ∧
    (p ∉ A.O_plus → j ∉ A.V_plus → ¬ (p ∈ A.O_core ∧ (j ∈ A.V_core0 ∨ j ∈ A.V_core1)) → Δ = 0) ∧
    (p ∈ A.O_plus → j ∉ A.V_plus → Δ = -1) ∧ (p ∉ A.O_plus → j ∈ A.V_plus → Δ ≤ 1) ∧
    (p ∈ A.O_plus → j ∈ A.V_plus → Δ ≤ 0) := by
  classical
  dsimp only
  let d (x : Fin Q) := (loadMatrixCount σ₀ σ (σ₀.1 p) x : ℤ) - loadMatrixCount σ₀ τ (σ₀.1 p) x
  have hbase : matrixDiscrepancy σ₀ (fig2StepL A p j) (fig2StepR A p j) -
      matrixDiscrepancy σ₀ σ τ = (1 / 2 : ℝ) * (((∑ x : Fin Q,
        |d x + (if A.vacσ j = x then 1 else 0) - (if σ.1 p = x then 1 else 0) -
          (if A.vacτ (fig2VacEquiv A p j) = x then 1 else 0) +
          (if τ.1 (A.π p) = x then 1 else 0)|) - ∑ x : Fin Q, |d x| : ℤ) : ℝ) :=
    paired_update_discrepancy_eq_int_sum σ₀ σ τ p (A.π p) (A.vacσ j) (A.vacτ (fig2VacEquiv A p j))
      (Or.inr (loadCount_lt_of_isVacancySeq A.hvacσ j))
      (Or.inr (loadCount_lt_of_isVacancySeq A.hvacτ (fig2VacEquiv A p j))) (A.hπ_row p)
  have hv01 : A.v₀ ≠ A.v₁ := fun h ↦ by
    have h1 := A.hv₀_lt; have h2 := A.hv₁_gt; rw [h] at h1; omega
  have hcancel : ∀ a b c : Fin Q,
      (∑ x : Fin Q, |d x + (if a = x then 1 else 0) - (if c = x then 1 else 0) -
          (if b = x then 1 else 0) + (if c = x then 1 else 0)|) =
        ∑ x : Fin Q, |d x + (if a = x then 1 else 0) - (if b = x then 1 else 0)| :=
    fun _ _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ congrArg abs (by ring)
  have hneg2 : ∀ a b : Fin Q, a ≠ b → d a < 0 → 0 < d b →
      (∑ x : Fin Q, |d x + (if a = x then 1 else 0) - (if b = x then 1 else 0)|) -
        ∑ x : Fin Q, |d x| = -2 := fun a b hab ha hb ↦ by
    rw [abs_sum_int_two_coords d hab, abs_of_nonpos (by omega : d a + 1 ≤ 0), abs_of_neg ha,
      abs_of_nonneg (by omega : 0 ≤ d b - 1), abs_of_pos hb]; omega
  have hcore_d : p ∈ A.O_core → p ∉ A.O_plus ∧ d A.v₀ < 0 ∧ 0 < d A.v₁ := fun hp ↦ by
    obtain ⟨hp_not, hu⟩ := A.hO_core_spec p hp
    exact ⟨hp_not, by dsimp only [d]; rw [hu]; have := A.hv₀_lt; omega,
      by dsimp only [d]; rw [hu]; have := A.hv₁_gt; omega⟩
  have hplus_d : p ∈ A.O_plus → 0 < d (σ.1 p) ∧ d (τ.1 (A.π p)) < 0 ∧ τ.1 (A.π p) ≠ σ.1 p :=
    fun hp ↦ let hs := A.hO_plus_spec p hp; ⟨by dsimp only [d]; have := hs.1; omega,
      by dsimp only [d]; have := hs.2; omega,
      fun h ↦ by have := hs.1; have := hs.2; rw [h] at *; omega⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro hp hj; obtain ⟨hp_not, hd0, hd1⟩ := hcore_d hp; have hj_s := A.hV_core0_spec j hj
    rw [hbase, show fig2VacEquiv A p j = A.swap_o j by simp [fig2VacEquiv, hp],
      A.hO_match p hp_not, hj_s.2.1, hj_s.2.2, hcancel, hneg2 A.v₀ A.v₁ hv01 hd0 hd1]; norm_num
  · intro hp hj; obtain ⟨hp_not, hd0, hd1⟩ := hcore_d hp; have hj_s := A.hV_core1_spec j hj
    rw [hbase, show fig2VacEquiv A p j = A.swap_o j by simp [fig2VacEquiv, hp],
      A.hO_match p hp_not, hj_s.2.1, hj_s.2.2, hcancel, abs_sum_int_two_coords d hv01.symm,
      abs_of_pos (by omega : 0 < d A.v₁ + 1), abs_of_pos hd1,
      abs_of_neg (by omega : d A.v₀ - 1 < 0), abs_of_neg hd0]; push_cast; linarith
  · intro hp hj hnot
    have hpsi : fig2VacEquiv A p j = j := by
      dsimp only [fig2VacEquiv]; by_cases hpc : p ∈ A.O_core <;> [rw [ite_eq_left hpc]; simp [hpc]]
      exact A.hswap_outside j (fun h ↦ hnot ⟨hpc, Or.inl h⟩) (fun h ↦ hnot ⟨hpc, Or.inr h⟩)
    rw [hbase, A.hO_match p hp, hpsi, A.hV_match j hj, hcancel]; simp
  · intro hp hj; obtain ⟨hd_pos, hd_neg, hne⟩ := hplus_d hp
    rw [hbase, show fig2VacEquiv A p j = j by
        dsimp only [fig2VacEquiv]; rw [ite_eq_right (fun h ↦ (A.hO_core_spec p h).1 hp)]; rfl,
      A.hV_match j hj, show (∑ x, |d x + (if A.vacσ j = x then 1 else 0) -
          (if σ.1 p = x then 1 else 0) - (if A.vacσ j = x then 1 else 0) +
          (if τ.1 (A.π p) = x then 1 else 0)|) =
        ∑ x, |d x + (if τ.1 (A.π p) = x then 1 else 0) - (if σ.1 p = x then 1 else 0)| from
        Finset.sum_congr rfl fun _ _ ↦ congrArg abs (by ring),
      hneg2 (τ.1 (A.π p)) (σ.1 p) hne hd_neg hd_pos]; norm_num
  · intro hp _hj; rw [hbase, A.hO_match p hp, hcancel]
    linarith [show (((∑ x, |d x + (if A.vacσ j = x then 1 else 0) -
        (if A.vacτ (fig2VacEquiv A p j) = x then 1 else 0)|) - ∑ x, |d x| : ℤ) : ℝ) ≤ 2 from
      (Int.cast_le (R := ℝ)).mpr
        (abs_le.mp (abs_sum_int_add_sub_abs_le_two d (A.vacσ j) (A.vacτ (fig2VacEquiv A p j)))).2]
  · intro hp _hj; obtain ⟨hd_pos, hd_neg, hne⟩ := hplus_d hp
    let d1 (x : Fin Q) := d x + (if τ.1 (A.π p) = x then 1 else 0) - (if σ.1 p = x then 1 else 0)
    have hstep1 := hneg2 (τ.1 (A.π p)) (σ.1 p) hne hd_neg hd_pos
    have hstep2 := (abs_le.mp (abs_sum_int_add_sub_abs_le_two d1
      (A.vacσ j) (A.vacτ (fig2VacEquiv A p j)))).2
    rw [hbase, show (∑ x, |d x + (if A.vacσ j = x then 1 else 0) - (if σ.1 p = x then 1 else 0) -
          (if A.vacτ (fig2VacEquiv A p j) = x then 1 else 0) +
          (if τ.1 (A.π p) = x then 1 else 0)|) =
        ∑ x, |d1 x + (if A.vacσ j = x then 1 else 0) -
          (if A.vacτ (fig2VacEquiv A p j) = x then 1 else 0)| from
        Finset.sum_congr rfl fun _ _ ↦ congrArg abs (by dsimp only [d1]; ring)]
    linarith [show (((∑ x, |d1 x + (if A.vacσ j = x then 1 else 0) -
        (if A.vacτ (fig2VacEquiv A p j) = x then 1 else 0)|) - ∑ x, |d x| : ℤ) : ℝ) ≤ 0 from
      Int.cast_nonpos.mpr (by linarith)]

private lemma sum_active_mul {Q n κ : ℕ} {ρ δ cStar : ℝ} {σ₀ σ τ : ConfigSpace Q n κ}
    (hA : MatrixCouplingActive Q n κ ρ δ cStar σ₀ σ τ)
    (g : ConfigSpace Q n κ × ConfigSpace Q n κ → ℝ) :
    ∑ q : ConfigSpace Q n κ × ConfigSpace Q n κ,
      matrixCouplingMatrix Q n κ ρ δ cStar σ₀ (σ, τ) q * g q =
    (1 / (1 + (κ * Q : ℝ) - (n : ℝ))) * g (σ, τ) +
    (1 / ((n : ℝ) * (1 + (κ * Q : ℝ) - (n : ℝ)))) * ∑ p : Fin n, ∑ j : Fin (κ * Q - n),
      g (fig2StepL (chooseFig2Alignment hA) p j, fig2StepR (chooseFig2Alignment hA) p j) := by
  classical
  have hM : toLoadMatrix σ₀ σ ≠ toLoadMatrix σ₀ τ := fun h ↦ by
    linarith [matrixDiscrepancy_eq_zero_iff.mpr h, hA.2.2.2.1]
  simp_rw [show ∀ q, matrixCouplingMatrix Q n κ ρ δ cStar σ₀ (σ, τ) q =
      (if q = (σ, τ) then 1 / (1 + (κ * Q : ℝ) - (n : ℝ)) else 0) +
      (1 / ((n : ℝ) * (1 + (κ * Q : ℝ) - (n : ℝ)))) * ∑ p, ∑ j,
        if (fig2StepL (chooseFig2Alignment hA) p j,
          fig2StepR (chooseFig2Alignment hA) p j) = q then (1 : ℝ) else 0 from fun q ↦ by
      change matrixCouplingEntry Q n κ ρ δ cStar σ₀ σ τ q.1 q.2 = _
      dsimp only [matrixCouplingEntry]; rw [dite_eq_right hM, dite_eq_left hA]
      simp only [Prod.ext_iff], add_mul, Finset.sum_add_distrib]
  congr 1
  · rw [Finset.sum_eq_single (σ, τ) (fun _ _ hne ↦ by simp [hne])
      (fun h ↦ absurd (Finset.mem_univ _) h)]; simp
  · simp_rw [mul_assoc, ← Finset.mul_sum]; congr 1
    simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_eq_single (fig2StepL (chooseFig2Alignment hA) p j,
          fig2StepR (chooseFig2Alignment hA) p j)
      (fun _ _ hne ↦ by simp [hne.symm]) (fun h ↦ absurd (Finset.mem_univ _) h)]; simp

/-- Main one-step estimates of Lemma `Lem:coupling_matrix`: $\mathbb{P}(\Delta \mathbf{D}^{\sigma_0}
= \pm 1) \ge 1/(4 Q^3)$, $\mathbb{E}[\Delta \mathbf{D}^{\sigma_0}] \le 0$, and
$\mathrm{Var}(\Delta \mathbf{D}^{\sigma_0}) \ge 1/(2 Q^3)$ on the good set. -/
theorem matrixCoupling_jump_ge_and_drift_nonpos {Q n κ : ℕ} {ρ δ cStar : ℝ}
    (hQ : 0 < Q) (hκ : 0 < κ) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1 / 2)
    (hmax : max δ (cStar * Real.sqrt δ) ≤ ρ / (8 * (Q : ℝ))) (hn_eq : n = ⌊ρ * ((κ * Q : ℕ) : ℝ)⌋₊)
    {σ₀ σ τ : ConfigSpace Q n κ} (hσ₀ : σ₀ ∈ configGoodSet Q n κ ρ δ)
    (hσ : σ ∈ configGoodSet Q n κ ρ (2 * δ) ∩ configMatrixGoodSet σ₀ (cStar * Real.sqrt δ))
    (hτ : τ ∈ configGoodSet Q n κ ρ (2 * δ) ∩ configMatrixGoodSet σ₀ (cStar * Real.sqrt δ))
    (hD : 0 < matrixDiscrepancy σ₀ σ τ) :
    let P := matrixCouplingMatrix Q n κ ρ δ cStar σ₀ (σ, τ)
    let Δ := fun q : ConfigSpace Q n κ × ConfigSpace Q n κ ↦
      matrixDiscrepancy σ₀ q.1 q.2 - matrixDiscrepancy σ₀ σ τ
    (1 / (4 * (Q : ℝ) ^ 3) ≤ ∑ q, if Δ q = 1 then P q else 0) ∧
    (1 / (4 * (Q : ℝ) ^ 3) ≤ ∑ q, if Δ q = -1 then P q else 0) ∧
    (∑ q, P q * Δ q ≤ 0) ∧
    (1 / (2 * (Q : ℝ) ^ 3) ≤ (∑ q, P q * (Δ q) ^ 2) - (∑ q, P q * Δ q) ^ 2) := by
  classical
  dsimp only
  obtain ⟨_, hn_pos, h2n, hn_lt⟩ := matrixCoupling_pos_of_good hQ hκ hρ0 hρ1 hmax hn_eq hσ₀
  have hA : MatrixCouplingActive Q n κ ρ δ cStar σ₀ σ τ := ⟨hσ₀, hσ, hτ, hD, hn_pos, hn_lt,
    fun u v ↦ matrixCoupling_min_count_ge_ceil hQ hκ hρ0 hρ1 hmax hn_eq hσ₀ hσ.2 hτ.2 u v,
    fun v ↦ matrixCoupling_vacancy_ge_ceil hQ hκ hρ0 hρ1 hmax hn_eq hσ.1 hτ.1 v⟩
  let A := chooseFig2Alignment hA; let P := matrixCouplingMatrix Q n κ ρ δ cStar σ₀ (σ, τ)
  let Δ (q : ConfigSpace Q n κ × ConfigSpace Q n κ) :=
    matrixDiscrepancy σ₀ q.1 q.2 - matrixDiscrepancy σ₀ σ τ
  have hQr : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast hQ
  have hn_r : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
  have hM_cast : ((κ * Q - n : ℕ) : ℝ) = (κ * Q : ℝ) - (n : ℝ) := by
    rw [Nat.cast_sub hn_lt.le, Nat.cast_mul]
  have hM_ge1 : (1 : ℝ) ≤ ((κ * Q - n : ℕ) : ℝ) := by exact_mod_cast (show 0 < κ * Q - n by omega)
  have hden_pos : (0 : ℝ) < 1 + (κ * Q : ℝ) - (n : ℝ) := by linarith
  have hv01 : A.v₀ ≠ A.v₁ := fun h ↦ by
    have h1 := A.hv₀_lt; have h2 := A.hv₁_gt; rw [h] at h1; omega
  have hV_disj : Disjoint A.V_core0 A.V_core1 := Finset.disjoint_left.mpr fun j h0 h1 ↦
    hv01 ((A.hV_core0_spec j h0).2.1.symm.trans (A.hV_core1_spec j h1).2.1)
  have hratio_lb : 1 / (4 * (Q : ℝ) ^ 3) ≤ (1 / ((n : ℝ) * (1 + (κ * Q : ℝ) - (n : ℝ)))) *
      (((2 * ⌈(n : ℝ) / (2 * (Q : ℝ) ^ 2)⌉₊ : ℕ) : ℝ) *
        (⌈((κ * Q - n : ℕ) : ℝ) / (2 * (Q : ℝ))⌉₊ : ℝ)) := by
    have ha_lb := Nat.le_ceil ((n : ℝ) / (2 * (Q : ℝ) ^ 2))
    have hb_lb := Nat.le_ceil (((κ * Q - n : ℕ) : ℝ) / (2 * (Q : ℝ)))
    calc 1 / (4 * (Q : ℝ) ^ 3) = (1 / (2 * (Q : ℝ) ^ 3)) * (1 / 2 : ℝ) := by ring
      _ ≤ (1 / (2 * (Q : ℝ) ^ 3)) * (((κ * Q - n : ℕ) : ℝ) / (1 + (κ * Q : ℝ) - (n : ℝ))) :=
          mul_le_mul_of_nonneg_left ((le_div_iff₀ hden_pos).mpr (by linarith)) (by positivity)
      _ = (1 / ((n : ℝ) * (1 + (κ * Q : ℝ) - (n : ℝ)))) *
            ((2 * ((n : ℝ) / (2 * (Q : ℝ) ^ 2))) * (((κ * Q - n : ℕ) : ℝ) / (2 * (Q : ℝ)))) := by
          field_simp [hn_r.ne', hQr.ne', hden_pos.ne']
      _ ≤ _ := by push_cast; gcongr
  have hcard_prod (S₁ : Finset (Fin n)) (S₂ : Finset (Fin (κ * Q - n))) :
      (∑ p : Fin n, ∑ j : Fin (κ * Q - n), if p ∈ S₁ ∧ j ∈ S₂ then (1 : ℝ) else 0) =
        (S₁.card : ℝ) * (S₂.card : ℝ) := by
    simp_rw [show ∀ p : Fin n, (∑ j, if p ∈ S₁ ∧ j ∈ S₂ then (1 : ℝ) else 0) =
      if p ∈ S₁ then (S₂.card : ℝ) else 0 from fun p ↦ by by_cases hp : p ∈ S₁ <;> simp [hp],
      ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
      Finset.sum_const, nsmul_eq_mul]
  have hjump (r : ℝ) (V : Finset (Fin (κ * Q - n))) (hr : r ≠ 0)
      (hVc : V.card = ⌈((κ * Q - n : ℕ) : ℝ) / (2 * (Q : ℝ))⌉₊)
      (hEq : ∀ p ∈ A.O_core, ∀ j ∈ V, Δ (fig2StepL A p j, fig2StepR A p j) = r) :
      1 / (4 * (Q : ℝ) ^ 3) ≤ ∑ q, if Δ q = r then P q else 0 := by
    rw [show (∑ q, if Δ q = r then P q else 0) = ∑ q, P q * (if Δ q = r then (1 : ℝ) else 0) from
      Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> simp, sum_active_mul hA,
      ite_eq_right (by simp [Δ, hr.symm] : Δ (σ, τ) ≠ r), mul_zero, zero_add]
    have hle : (∑ p, ∑ j, if p ∈ A.O_core ∧ j ∈ V then (1 : ℝ) else 0) ≤
        ∑ p, ∑ j, if Δ (fig2StepL A p j, fig2StepR A p j) = r then (1 : ℝ) else 0 :=
      Finset.sum_le_sum fun p _ ↦ Finset.sum_le_sum fun j _ ↦ by
        split_ifs with h1 h2 <;> [exact le_rfl; exact absurd (hEq p h1.1 j h1.2) h2; norm_num; rfl]
    rw [hcard_prod, A.hO_core_card, hVc] at hle
    exact hratio_lb.trans (mul_le_mul_of_nonneg_left hle (by positivity))
  have hp_pos := hjump 1 A.V_core1 one_ne_zero A.hV_core1_card
    fun p hp j hj ↦ (fig2_step_delta_bounds A p j).2.1 hp hj
  have hp_neg := hjump (-1) A.V_core0 (by norm_num) A.hV_core0_card
    fun p hp j hj ↦ (fig2_step_delta_bounds A p j).1 hp hj
  have hdrift : ∑ q, P q * Δ q ≤ 0 := by
    rw [sum_active_mul hA, show Δ (σ, τ) = 0 from sub_self _, mul_zero, zero_add]
    refine mul_nonpos_of_nonneg_of_nonpos (by positivity) ?_
    let B (p : Fin n) (j : Fin (κ * Q - n)) : ℝ :=
      -(if p ∈ A.O_core ∧ j ∈ A.V_core0 then 1 else 0) +
      (if p ∈ A.O_core ∧ j ∈ A.V_core1 then 1 else 0) -
      (if p ∈ A.O_plus ∧ j ∈ Finset.univ \ A.V_plus then 1 else 0) +
      (if p ∈ Finset.univ \ A.O_plus ∧ j ∈ A.V_plus then 1 else 0)
    have hpt (p) (j) : Δ (fig2StepL A p j, fig2StepR A p j) ≤ B p j := by
      have hb := fig2_step_delta_bounds A p j; dsimp only [Δ, B]
      by_cases hpc : p ∈ A.O_core
      · have hp_not := (A.hO_core_spec p hpc).1
        by_cases hj0 : j ∈ A.V_core0
        · rw [hb.1 hpc hj0]
          simp [hpc, hj0, Finset.disjoint_left.mp hV_disj hj0, hp_not, (A.hV_core0_spec j hj0).1]
        · by_cases hj1 : j ∈ A.V_core1
          · rw [hb.2.1 hpc hj1]; simp [hpc, hj0, hj1, hp_not, (A.hV_core1_spec j hj1).1]
          · by_cases hjp : j ∈ A.V_plus
            · have := hb.2.2.2.2.1 hp_not hjp; simp [hpc, hj0, hj1, hp_not, hjp]; linarith
            · rw [hb.2.2.1 hp_not hjp (by tauto)]; simp [hpc, hj0, hj1, hp_not, hjp]
      · by_cases hpp : p ∈ A.O_plus <;> by_cases hjp : j ∈ A.V_plus
        · have := hb.2.2.2.2.2 hpp hjp; simp [hpc, hpp, hjp]; linarith
        · rw [hb.2.2.2.1 hpp hjp]; simp [hpc, hpp, hjp]
        · have := hb.2.2.2.2.1 hpp hjp; simp [hpc, hpp, hjp]; linarith
        · rw [hb.2.2.1 hpp hjp (by tauto)]; simp [hpc, hpp, hjp]
    have hcard_compl {m : ℕ} (S : Finset (Fin m)) :
        ((Finset.univ \ S).card : ℝ) = (m : ℝ) - (S.card : ℝ) := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
        Nat.cast_sub (by simpa using Finset.card_le_univ S)]
    have hle_sum : ∑ p : Fin n, ∑ j : Fin (κ * Q - n), Δ (fig2StepL A p j, fig2StepR A p j) ≤
        -(A.O_plus.card : ℝ) * ((κ * Q - n : ℕ) : ℝ) + (n : ℝ) * (A.V_plus.card : ℝ) :=
      (Finset.sum_le_sum fun p _ ↦ Finset.sum_le_sum fun j _ ↦ hpt p j).trans_eq <| by
        dsimp only [B]; simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib,
          Finset.sum_neg_distrib, hcard_prod]
        rw [A.hV_core0_card, A.hV_core1_card, hcard_compl A.V_plus, hcard_compl A.O_plus]; ring
    have hVO : (A.V_plus.card : ℝ) ≤ (A.O_plus.card : ℝ) := by
      rw [A.hV_plus_card, A.hO_plus_card]; exact loadDiscrepancy_le_matrixDiscrepancy σ₀ σ τ
    nlinarith [Nat.cast_nonneg (α := ℝ) A.O_plus.card,
      show (n : ℝ) ≤ ((κ * Q - n : ℕ) : ℝ) by exact_mod_cast (show n ≤ κ * Q - n by omega)]
  have hvar : 1 / (2 * (Q : ℝ) ^ 3) ≤ (∑ q, P q * (Δ q) ^ 2) - (∑ q, P q * Δ q) ^ 2 := by
    set μ : ℝ := ∑ q, P q * Δ q
    have hrow_sum : ∑ q, P q = 1 :=
      (isStochasticMatrix_matrixCouplingMatrix Q n κ ρ δ cStar σ₀).row_sum (σ, τ)
    rw [show (∑ q, P q * (Δ q) ^ 2) - μ ^ 2 = ∑ q, P q * (Δ q - μ) ^ 2 by
      simp_rw [show ∀ q, P q * (Δ q - μ) ^ 2 = P q * (Δ q) ^ 2 - 2 * μ * (P q * Δ q) + μ ^ 2 * P q
        from fun _ ↦ by ring, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        hrow_sum]
      change (∑ q, P q * (Δ q) ^ 2) - μ ^ 2 = (∑ q, P q * (Δ q) ^ 2) - 2 * μ * μ + μ ^ 2 * 1; ring]
    have hsum_le := Finset.sum_le_sum fun q (_ : q ∈ Finset.univ) ↦
      show (if Δ q = 1 then P q else 0) * (1 - μ) ^ 2 +
          (if Δ q = -1 then P q else 0) * (-1 - μ) ^ 2 ≤ P q * (Δ q - μ) ^ 2 by
        by_cases h1 : Δ q = 1
        · rw [h1, ite_eq_left rfl, ite_eq_right (by norm_num : (1 : ℝ) ≠ -1), zero_mul, add_zero]
        · by_cases hm1 : Δ q = -1
          · rw [hm1, ite_eq_right (by norm_num : (-1 : ℝ) ≠ 1), ite_eq_left rfl, zero_mul, zero_add]
          · rw [ite_eq_right h1, ite_eq_right hm1, zero_mul, zero_mul, add_zero]
            exact mul_nonneg (matrixCouplingMatrix_nonneg Q n κ ρ δ cStar σ₀ (σ, τ) q) (sq_nonneg _)
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul] at hsum_le
    calc 1 / (2 * (Q : ℝ) ^ 3) = (1 / (4 * (Q : ℝ) ^ 3)) * 2 := by ring
      _ ≤ (1 / (4 * (Q : ℝ) ^ 3)) * ((1 - μ) ^ 2 + (-1 - μ) ^ 2) :=
          mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg μ]) (by positivity)
      _ = (1 / (4 * (Q : ℝ) ^ 3)) * (1 - μ) ^ 2 + (1 / (4 * (Q : ℝ) ^ 3)) * (-1 - μ) ^ 2 := by ring
      _ ≤ _ := (add_le_add (mul_le_mul_of_nonneg_right hp_pos (sq_nonneg _))
          (mul_le_mul_of_nonneg_right hp_neg (sq_nonneg _))).trans hsum_le
  exact ⟨hp_pos, hp_neg, hdrift, hvar⟩

/-! ### 7. Path-Space Conditional Expectation, Conditional Variance, and Absorption -/

private lemma ae_pos_step_markovChainLaw {S : Type*} [Fintype S] [MeasurableSpace S]
    [MeasurableSingletonClass S] {P : Matrix S S ℝ} (hP : IsStochasticMatrix P)
    {κ : Kernel S S} [IsMarkovKernel κ] (hκ : ∀ x y, κ x {y} = ENNReal.ofReal (P x y))
    (ν : Measure S) (s : ℕ) :
    ∀ᵐ ω ∂(markovChainLaw ν κ), 0 < P (ω s) (ω (s + 1)) := by
  classical
  rw [ae_iff]; let bad : Finset (S × S) := Finset.univ.filter fun xy : S × S ↦ P xy.1 xy.2 = 0
  refine measure_mono_null (show {ω : ℕ → S | ¬ 0 < P (ω s) (ω (s + 1))} ⊆
      ⋃ xy ∈ bad, ({ω : ℕ → S | ω s = xy.1} ∩ (fun ω : ℕ → S ↦ ω (s + 1)) ⁻¹' {xy.2}) from
    fun ω hω ↦ Set.mem_biUnion (x := (ω s, ω (s + 1))) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      le_antisymm (not_lt.mp hω) (hP.nonneg (ω s) (ω (s + 1)))⟩) ⟨rfl, rfl⟩)
    ((measure_biUnion_null_iff bad.countable_toSet).mpr fun xy hxy ↦ ?_)
  have hB : MeasurableSet[Filtration.piLE s] {ω : ℕ → S | ω s = xy.1} := by
    change MeasurableSet[Filtration.piLE s] ((fun ω : ℕ → S ↦ ω s) ⁻¹' {xy.1})
    exact (Filtration.adapted_piLE s) (measurableSet_singleton xy.1)
  rw [Measure.markovChainLaw_inter_preimage_eval_succ ν κ s hB (measurableSet_singleton xy.2),
    setLIntegral_congr_fun (Filtration.le _ s _ hB) (fun ω (hω : ω s = xy.1) ↦ by
      rw [hω, hκ, (Finset.mem_filter.mp hxy).2, ENNReal.ofReal_zero]), lintegral_zero]

/-- Almost surely under `matrixCouplingKernel`, one-step load-matrix discrepancy changes by
at most `2`. -/
theorem matrixCoupling_ae_step_discrepancy_le_two (Q n κ : ℕ) (ρ δ cStar : ℝ)
    (σ₀ : ConfigSpace Q n κ) (ν : Measure (ConfigSpace Q n κ × ConfigSpace Q n κ)) (t : ℕ) :
    ∀ᵐ ω ∂(markovChainLaw ν (matrixCouplingKernel Q n κ ρ δ cStar σ₀)),
      |matrixDiscrepancy σ₀ (ω (t + 1)).1 (ω (t + 1)).2 -
        matrixDiscrepancy σ₀ (ω t).1 (ω t).2| ≤ 2 :=
  (ae_pos_step_markovChainLaw (isStochasticMatrix_matrixCouplingMatrix Q n κ ρ δ cStar σ₀)
    (matrixCouplingKernel_apply_singleton Q n κ ρ δ cStar σ₀) ν t).mono fun _ hpos ↦
      matrixCouplingMatrix_step_discrepancy_le_two Q n κ ρ δ cStar hpos

/-- Almost surely under `matrixCouplingKernel`, hitting zero discrepancy at `s ≤ t` persists
to `t`. -/
theorem matrixCoupling_ae_zero_of_hit (Q n κ : ℕ) (ρ δ cStar : ℝ) (σ₀ : ConfigSpace Q n κ)
    (ν : Measure (ConfigSpace Q n κ × ConfigSpace Q n κ)) (t : ℕ) :
    ∀ᵐ ω ∂(markovChainLaw ν (matrixCouplingKernel Q n κ ρ δ cStar σ₀)),
      (∃ s ≤ t, matrixDiscrepancy σ₀ (ω s).1 (ω s).2 = 0) →
        matrixDiscrepancy σ₀ (ω t).1 (ω t).2 = 0 := by
  filter_upwards [(ae_ball_iff (Finset.countable_toSet (Finset.range t))).mpr fun s _ ↦
      ae_pos_step_markovChainLaw (isStochasticMatrix_matrixCouplingMatrix Q n κ ρ δ cStar σ₀)
        (matrixCouplingKernel_apply_singleton Q n κ ρ δ cStar σ₀) ν s] with ω hω ⟨s, hst, hs0⟩
  have hstep (k : ℕ) : s + k ≤ t → matrixDiscrepancy σ₀ (ω (s + k)).1 (ω (s + k)).2 = 0 := by
    induction k with
    | zero => intro _; simpa using hs0
    | succ k ih =>
      intro hle; by_contra hne
      have h0 := matrixCouplingMatrix_zero_absorbing Q n κ ρ δ cStar (ih (by omega)) hne
      rw [Prod.mk.eta, Prod.mk.eta, ← Nat.add_assoc] at h0
      linarith [hω (s + k) (Finset.mem_range.mpr (by omega))]
  have := hstep (t - s) (by omega); rwa [Nat.add_sub_of_le hst] at this

private lemma condExp_indicator_diff_eq_markovChainLaw {S : Type*} [Fintype S] [MeasurableSpace S]
    [MeasurableSingletonClass S] {P : Matrix S S ℝ} (hP : IsStochasticMatrix P)
    {κ : Kernel S S} [IsMarkovKernel κ] (hκ : ∀ x y, κ x {y} = ENNReal.ofReal (P x y))
    (ν : Measure S) [IsFiniteMeasure ν] (t : ℕ) (f : S → ℝ) (r : ℝ) :
    (markovChainLaw ν κ)[fun ω ↦ if f (ω (t + 1)) - f (ω t) = r then (1 : ℝ) else 0 |
        Filtration.piLE t] =ᵐ[markovChainLaw ν κ]
      fun ω ↦ ∑ y : S, if f y - f (ω t) = r then P (ω t) y else 0 := by
  classical
  let indX (x : S) (ω : ℕ → S) : ℝ := if ω t = x then 1 else 0
  let indY (x : S) (ω : ℕ → S) : ℝ := if f (ω (t + 1)) - f x = r then 1 else 0
  have hsmX (x : S) : StronglyMeasurable[Filtration.piLE t] (indX x) := by
    have hmeas : MeasurableSet[Filtration.piLE t] {ω : ℕ → S | ω t = x} := by
      change MeasurableSet[Filtration.piLE t] ((fun ω : ℕ → S ↦ ω t) ⁻¹' {x})
      exact (Filtration.adapted_piLE t) (measurableSet_singleton x)
    exact (show indX x = {ω : ℕ → S | ω t = x}.indicator (fun _ ↦ (1 : ℝ)) by
      ext ω; simp [indX, Set.indicator_apply]) ▸ stronglyMeasurable_const.indicator hmeas
  have hintY (x : S) : Integrable (indY x) (markovChainLaw ν κ) :=
    integrable_eval_markovChainLaw κ ν (t + 1) (fun y ↦ if f y - f x = r then 1 else 0)
  have hintXY (x : S) : Integrable (indX x * indY x) (markovChainLaw ν κ) :=
    (hintY x).bdd_mul (c := 1) ((hsmX x).mono (Filtration.le _ t)).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ by dsimp only [indX]; split_ifs <;> norm_num)
  have hsum (s : Finset S) :
      (markovChainLaw ν κ)[∑ x ∈ s, indX x * indY x | Filtration.piLE t] =ᵐ[markovChainLaw ν κ]
        ∑ x ∈ s, (markovChainLaw ν κ)[indX x * indY x | Filtration.piLE t] := by
    induction s using Finset.induction with
    | empty => simp [condExp_zero]
    | insert a s ha ih =>
      have hints : Integrable (∑ x ∈ s, indX x * indY x) (markovChainLaw ν κ) := by
        clear ha ih; induction s using Finset.induction <;>
          [simp; (rename_i b s hb ihs; rw [Finset.sum_insert hb]; exact (hintXY b).add ihs)]
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      filter_upwards [condExp_add (hintXY a) hints (Filtration.piLE t), ih] with ω h1 h2
      simp only [Pi.add_apply] at h1 ⊢; rw [h1, h2]
  have hall : ∀ᵐ ω ∂(markovChainLaw ν κ), ∀ x ∈ (Finset.univ : Finset S),
      (markovChainLaw ν κ)[indX x * indY x | Filtration.piLE t] ω =
        indX x ω * ∑ y : S, P (ω t) y * (if f y - f x = r then 1 else 0) :=
    (ae_ball_iff (Finset.countable_toSet Finset.univ)).mpr fun x _ ↦ by
      filter_upwards [condExp_mul_of_stronglyMeasurable_left (hsmX x) (hintXY x) (hintY x),
        condExp_eval_succ_markovChainLaw hP hκ ν t (fun y ↦ if f y - f x = r then 1 else 0)]
        with ω h1 h2
      rw [h1, Pi.mul_apply]; exact congrArg (indX x ω * ·) h2
  rw [show (fun ω : ℕ → S ↦ if f (ω (t + 1)) - f (ω t) = r then (1 : ℝ) else 0) =
      ∑ x : S, (indX x * indY x) by
    ext ω; rw [Finset.sum_apply, Finset.sum_eq_single (ω t) (fun _ _ hx ↦ by simp [indX, hx.symm])
      (fun h ↦ absurd (Finset.mem_univ _) h)]; simp [indX, indY]]
  filter_upwards [hsum Finset.univ, hall] with ω h1 h2
  rw [h1, Finset.sum_apply, Finset.sum_congr rfl fun x hx ↦ h2 x hx, Finset.sum_eq_single (ω t)
    (fun _ _ hx ↦ by simp [indX, hx.symm]) (fun h ↦ absurd (Finset.mem_univ _) h)]
  simp only [indX, ↓reduceIte, one_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> simp

/-- Path-space conditional jump probability lower bound of Lemma `Lem:coupling_matrix`. -/
theorem matrixCoupling_condProb_jump_ge {Q n κ : ℕ} {ρ δ cStar : ℝ}
    (hQ : 0 < Q) (hκ : 0 < κ) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1 / 2)
    (hmax : max δ (cStar * Real.sqrt δ) ≤ ρ / (8 * (Q : ℝ))) (hn_eq : n = ⌊ρ * ((κ * Q : ℕ) : ℝ)⌋₊)
    {σ₀ : ConfigSpace Q n κ} (hσ₀ : σ₀ ∈ configGoodSet Q n κ ρ δ)
    (ν : Measure (ConfigSpace Q n κ × ConfigSpace Q n κ)) [IsFiniteMeasure ν] (t : ℕ)
    {r : ℝ} (hr : r = 1 ∨ r = -1) :
    ∀ᵐ ω ∂(markovChainLaw ν (matrixCouplingKernel Q n κ ρ δ cStar σ₀)),
      (ω t).1 ∈ configGoodSet Q n κ ρ (2 * δ) ∩ configMatrixGoodSet σ₀ (cStar * Real.sqrt δ) →
      (ω t).2 ∈ configGoodSet Q n κ ρ (2 * δ) ∩ configMatrixGoodSet σ₀ (cStar * Real.sqrt δ) →
      0 < matrixDiscrepancy σ₀ (ω t).1 (ω t).2 → 1 / (4 * (Q : ℝ) ^ 3) ≤
        (markovChainLaw ν (matrixCouplingKernel Q n κ ρ δ cStar σ₀))[fun ω' ↦
          if matrixDiscrepancy σ₀ (ω' (t + 1)).1 (ω' (t + 1)).2 -
            matrixDiscrepancy σ₀ (ω' t).1 (ω' t).2 = r then (1 : ℝ) else 0 |
          Filtration.piLE t] ω := by
  filter_upwards [condExp_indicator_diff_eq_markovChainLaw
    (isStochasticMatrix_matrixCouplingMatrix Q n κ ρ δ cStar σ₀)
    (matrixCouplingKernel_apply_singleton Q n κ ρ δ cStar σ₀) ν t
    (fun q ↦ matrixDiscrepancy σ₀ q.1 q.2) r] with ω hω h1 h2 hD
  rw [hω]; have hm := matrixCoupling_jump_ge_and_drift_nonpos hQ hκ hρ0 hρ1 hmax hn_eq hσ₀ h1 h2 hD
  rcases hr with rfl | rfl <;> [exact hm.1; exact hm.2.1]

/-- Path-space conditional drift bound of Lemma `Lem:coupling_matrix`. -/
theorem matrixCoupling_condExp_nonpos {Q n κ : ℕ} {ρ δ cStar : ℝ}
    (hQ : 0 < Q) (hκ : 0 < κ) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1 / 2)
    (hmax : max δ (cStar * Real.sqrt δ) ≤ ρ / (8 * (Q : ℝ))) (hn_eq : n = ⌊ρ * ((κ * Q : ℕ) : ℝ)⌋₊)
    {σ₀ : ConfigSpace Q n κ} (hσ₀ : σ₀ ∈ configGoodSet Q n κ ρ δ)
    (ν : Measure (ConfigSpace Q n κ × ConfigSpace Q n κ)) [IsFiniteMeasure ν] (t : ℕ) :
    ∀ᵐ ω ∂(markovChainLaw ν (matrixCouplingKernel Q n κ ρ δ cStar σ₀)),
      (ω t).1 ∈ configGoodSet Q n κ ρ (2 * δ) ∩ configMatrixGoodSet σ₀ (cStar * Real.sqrt δ) →
      (ω t).2 ∈ configGoodSet Q n κ ρ (2 * δ) ∩ configMatrixGoodSet σ₀ (cStar * Real.sqrt δ) →
      0 < matrixDiscrepancy σ₀ (ω t).1 (ω t).2 →
      (markovChainLaw ν (matrixCouplingKernel Q n κ ρ δ cStar σ₀))[fun ω' ↦
        matrixDiscrepancy σ₀ (ω' (t + 1)).1 (ω' (t + 1)).2 -
          matrixDiscrepancy σ₀ (ω' t).1 (ω' t).2 | Filtration.piLE t] ω ≤ 0 := by
  filter_upwards [condExp_diff_eval_markovChainLaw
    (isStochasticMatrix_matrixCouplingMatrix Q n κ ρ δ cStar σ₀)
    (matrixCouplingKernel_apply_singleton Q n κ ρ δ cStar σ₀) ν t
    (fun q ↦ matrixDiscrepancy σ₀ q.1 q.2)] with ω hω h1 h2 hD
  exact hω ▸ (matrixCoupling_jump_ge_and_drift_nonpos hQ hκ hρ0 hρ1 hmax hn_eq hσ₀ h1 h2 hD).2.2.1

/-- Path-space conditional variance lower bound of Lemma `Lem:coupling_matrix`. -/
theorem matrixCoupling_condVar_ge {Q n κ : ℕ} {ρ δ cStar : ℝ}
    (hQ : 0 < Q) (hκ : 0 < κ) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1 / 2)
    (hmax : max δ (cStar * Real.sqrt δ) ≤ ρ / (8 * (Q : ℝ))) (hn_eq : n = ⌊ρ * ((κ * Q : ℕ) : ℝ)⌋₊)
    {σ₀ : ConfigSpace Q n κ} (hσ₀ : σ₀ ∈ configGoodSet Q n κ ρ δ)
    (ν : Measure (ConfigSpace Q n κ × ConfigSpace Q n κ)) [IsFiniteMeasure ν] (t : ℕ) :
    ∀ᵐ ω ∂(markovChainLaw ν (matrixCouplingKernel Q n κ ρ δ cStar σ₀)),
      (ω t).1 ∈ configGoodSet Q n κ ρ (2 * δ) ∩ configMatrixGoodSet σ₀ (cStar * Real.sqrt δ) →
      (ω t).2 ∈ configGoodSet Q n κ ρ (2 * δ) ∩ configMatrixGoodSet σ₀ (cStar * Real.sqrt δ) →
      0 < matrixDiscrepancy σ₀ (ω t).1 (ω t).2 → 1 / (2 * (Q : ℝ) ^ 3) ≤
        (markovChainLaw ν (matrixCouplingKernel Q n κ ρ δ cStar σ₀))[fun ω' ↦
          (matrixDiscrepancy σ₀ (ω' (t + 1)).1 (ω' (t + 1)).2 -
            matrixDiscrepancy σ₀ (ω' t).1 (ω' t).2) ^ 2 | Filtration.piLE t] ω -
        ((markovChainLaw ν (matrixCouplingKernel Q n κ ρ δ cStar σ₀))[fun ω' ↦
          matrixDiscrepancy σ₀ (ω' (t + 1)).1 (ω' (t + 1)).2 -
            matrixDiscrepancy σ₀ (ω' t).1 (ω' t).2 | Filtration.piLE t] ω) ^ 2 := by
  have hS := isStochasticMatrix_matrixCouplingMatrix Q n κ ρ δ cStar σ₀
  have hK := matrixCouplingKernel_apply_singleton Q n κ ρ δ cStar σ₀
  filter_upwards [condExp_diff_eval_markovChainLaw hS hK ν t (fun q ↦ matrixDiscrepancy σ₀ q.1 q.2),
    condExp_sq_diff_eval_markovChainLaw hS hK ν t (fun q ↦ matrixDiscrepancy σ₀ q.1 q.2)]
    with ω h1ω h2ω h1 h2 hD
  exact h1ω ▸ h2ω ▸
    (matrixCoupling_jump_ge_and_drift_nonpos hQ hκ hρ0 hρ1 hmax hn_eq hσ₀ h1 h2 hD).2.2.2

end Papers.arxiv_2502_06071
