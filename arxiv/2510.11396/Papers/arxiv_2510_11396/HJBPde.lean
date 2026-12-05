module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Achraf Bouhmady, Othman Cherkaoui Dekkaki,
   "Hamilton-Jacobi Reachability for Viability Analysis of Constrained Waste-to-Energy Systems
   under Adversarial Uncertainty", arXiv:2510.11396, https://arxiv.org/abs/2510.11396, DOI:
   https://doi.org/10.1016/j.ejcon.2026.101501. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_11396.ObstacleHJ
public import Papers.arxiv_2510_11396.Reachability

/-!
# Waste-to-Energy Dynamic Programming and Obstacle Hamilton–Jacobi–Isaacs PDE

Dynamic programming principle, time and joint space-time Lipschitz regularity, viscosity
supersolution and subsolution verification via the Isaacs minimax identity, global comparison
uniqueness, feasible-domain coincidence, and interior unclamped viscosity PDE characterization
for the three-dimensional Waste-to-Energy (WtE) robust reachability value function of Bouhmady
and Cherkaoui Dekkaki (`arXiv:2510.11396`, Sections 3.4 and 4).

## Main declarations (all inside `namespace Papers.arxiv_2510_11396`)

- **Dynamic programming principle**:
  `bddAbove_dppPayoff_disturb`, `bddBelow_sup_dppPayoff_strategy`,
  `nonAnticipativeClampedValue_dpp`.
- **Time Lipschitz regularity and joint uniform continuity**:
  `nonAnticipativeClampedValue_lipschitz_time`, `abs_nonAnticipativeClampedValue_time_sub_le`,
  `uniformContinuousOn_nonAnticipativeClampedValue`.
- **Viscosity PDE characterization and global uniqueness**:
  `isObstacleHJSupersolution_nonAnticipativeClampedValue`,
  `isObstacleHJSubsolution_nonAnticipativeClampedValue`,
  `isObstacleHJSolution_nonAnticipativeClampedValue`, `wte_hjb_characterization`.
- **Feasible-domain coincidence, unclamped interior PDE, and baseline witness**:
  `wte_hjb_domain_coincidence`, `nonempty_interior_feasibleDomain`,
  `isObstacleHJSolution_nonAnticipativeValue_interior`, `table2Params_hjb_witness`.

## Source correspondence

Formalizes `elsarticle-template-num.tex`:
- Section 3.4: dynamic programming principle
  `nonAnticipativeClampedValue_dpp`, regularity `nonAnticipativeClampedValue_lipschitz_time` and
  `uniformContinuousOn_nonAnticipativeClampedValue`, viscosity solution characterization
  `wte_hjb_characterization`, domain coincidence `wte_hjb_domain_coincidence`, and interior
  unclamped viscosity solution `isObstacleHJSolution_nonAnticipativeValue_interior`.
- Section 4: concrete baseline witness `table2Params_hjb_witness`.

## Formalization Notes

- In Section 3.4, the printed obstacle PDE writes
  `-\partial_t V + H(y, \nabla V)` alongside
  `H(y, p) = \min_{\mathbf{u}} \max_{\eta} \langle p, f(y, \eta, \mathbf{u}) \rangle`, whereas
  backward dynamic programming on `[0, T)` with terminal datum at `t = T` yields the repaired sign
  `-\partial_t V - H(y, \nabla V)` captured by `IsObstacleHJSolution`.
- In Section 3.4, global uniqueness is stated directly on
  `[0, T) \times \mathcal{D}` without state-constraint boundary conditions on
  `\partial \mathcal{D}`; global existence and comparison uniqueness hold on
  `[0, T] \times \mathbb{R}^3` for the clamped system (`wte_hjb_characterization`), which
  coincides with the unclamped value function, Hamiltonian, and signed distances on `\mathcal{D}`
  (`wte_hjb_domain_coincidence`) and yields the unclamped viscosity solution on
  `\mathrm{int}(\mathcal{D})` (`isObstacleHJSolution_nonAnticipativeValue_interior`).
-/

@[expose] public section

namespace Papers.arxiv_2510_11396

noncomputable section

open Filter Function InnerProductSpace MeasureTheory Metric Set
open scoped Gradient NNReal Topology

/-! ### 1. Dynamic Programming Principle for `nonAnticipativeClampedValue` -/

section DynamicProgramming

private lemma nonempty_admissibleDisturb' (p : WteParams) :
    {η : ℝ → ℝ | IsAdmissibleDisturb p η}.Nonempty :=
  ⟨fun _ ↦ p.etaMin, isAdmissibleDisturb_const p (etaMin_mem_disturbBox p)⟩

private lemma univ_nonempty_strategy' (p : WteParams) (t₀ t₁ : ℝ) :
    (Set.univ : Set (NonAnticipativeStrategy p t₀ t₁)).Nonempty :=
  ⟨(nonempty_nonAnticipativeStrategy p t₀ t₁).some, Set.mem_univ _⟩

private noncomputable def glueAt {α : Type*} (t₁ : ℝ) (f₁ f₂ : ℝ → α) (s : ℝ) : α :=
  if s < t₁ then f₁ s else f₂ s

private lemma glueAt_ae_eq_left {α : Type*} (t₀ t₁ : ℝ) (f₁ f₂ : ℝ → α) :
    glueAt t₁ f₁ f₂ =ᵐ[volume.restrict (Icc t₀ t₁)] f₁ := by
  have hne : ∀ᵐ s : ℝ, s ≠ t₁ := by simp [ae_iff, measure_singleton]
  rw [EventuallyEq, ae_restrict_iff' measurableSet_Icc]
  filter_upwards [hne] with s hs_ne hs_mem
  simp [glueAt, hs_mem.2.lt_of_ne hs_ne]

private lemma glueAt_ae_eq_right {α : Type*} (t₁ T : ℝ) (f₁ f₂ : ℝ → α) :
    glueAt t₁ f₁ f₂ =ᵐ[volume.restrict (Icc t₁ T)] f₂ := by
  rw [EventuallyEq, ae_restrict_iff' measurableSet_Icc]
  filter_upwards with s hs_mem
  simp [glueAt, not_lt.mpr hs_mem.1]

private lemma glueAt_congr_ae_right {α : Type*} {t₀ t₁ τ : ℝ} (f₁ : ℝ → α) {f₂ f₂' : ℝ → α}
    (hae : f₂ =ᵐ[volume.restrict (Icc t₁ τ)] f₂') :
    glueAt t₁ f₁ f₂ =ᵐ[volume.restrict (Icc t₀ τ)] glueAt t₁ f₁ f₂' := by
  rw [EventuallyEq, ae_restrict_iff' measurableSet_Icc] at hae ⊢
  filter_upwards [hae] with s hs hmem
  dsimp only [glueAt]
  split_ifs with hlt
  · rfl
  · exact hs ⟨not_lt.mp hlt, hmem.2⟩

private lemma isAdmissibleDisturb_glueAt (p : WteParams) (t₁ : ℝ) {η₁ η₂ : ℝ → ℝ}
    (hη₁ : IsAdmissibleDisturb p η₁) (hη₂ : IsAdmissibleDisturb p η₂) :
    IsAdmissibleDisturb p (glueAt t₁ η₁ η₂) := by
  rw [isAdmissibleDisturb_iff] at hη₁ hη₂ ⊢
  refine ⟨Measurable.ite measurableSet_Iio hη₁.1 hη₂.1, fun s hs ↦ ?_⟩
  dsimp only [glueAt]; split_ifs <;> [exact hη₁.2 s hs; exact hη₂.2 s hs]

private lemma isAdmissibleControl_glueAt (p : WteParams) (t₁ : ℝ) {u₁ u₂ : ℝ → ℝ × ℝ}
    (hu₁ : IsAdmissibleControl p u₁) (hu₂ : IsAdmissibleControl p u₂) :
    IsAdmissibleControl p (glueAt t₁ u₁ u₂) := by
  rw [isAdmissibleControl_iff] at hu₁ hu₂ ⊢
  refine ⟨Measurable.ite measurableSet_Iio hu₁.1 hu₂.1, fun s hs ↦ ?_⟩
  dsimp only [glueAt]; split_ifs <;> [exact hu₁.2 s hs; exact hu₂.2 s hs]

private lemma abs_dppPayoff_le (p : WteParams) {R M : ℝ} (hR : 0 ≤ R) (hM : 0 ≤ M)
    (T t₀ t₁ : ℝ) (y : State3) (β : NonAnticipativeStrategy p t₀ t₁) (η : ℝ → ℝ) :
    |max (nonAnticipativeClampedValue p hR hM T t₁ (wteClampedTraj p hR t₀ t₁ y (β η) η t₁))
        (trajClampedMaxConstraintCost p hM t₀ t₁ (wteClampedTraj p hR t₀ t₁ y (β η) η))| ≤ M := by
  have hV := abs_le.mp (abs_nonAnticipativeClampedValue_le p hR hM T t₁
    (wteClampedTraj p hR t₀ t₁ y (β η) η t₁))
  have hD := abs_le.mp (abs_trajClampedMaxConstraintCost_le p hM t₀ t₁
    (wteClampedTraj p hR t₀ t₁ y (β η) η))
  exact abs_le.mpr ⟨hV.1.trans (le_max_left _ _), max_le hV.2 hD.2⟩

/-- For `0 ≤ R` and `0 ≤ M`, the disturbance payoff image inside the dynamic programming functional
for `nonAnticipativeClampedValue` is bounded above. -/
theorem bddAbove_dppPayoff_disturb (p : WteParams) {R M : ℝ} (hR : 0 ≤ R) (hM : 0 ≤ M)
    (T t₀ t₁ : ℝ) (y : State3) (β : NonAnticipativeStrategy p t₀ t₁) :
    BddAbove ((fun η ↦ max (nonAnticipativeClampedValue p hR hM T t₁
        (wteClampedTraj p hR t₀ t₁ y (β η) η t₁))
      (trajClampedMaxConstraintCost p hM t₀ t₁
        (wteClampedTraj p hR t₀ t₁ y (β η) η))) ''
      {η | IsAdmissibleDisturb p η}) :=
  ⟨M, fun _ ⟨η, _, heq⟩ ↦ heq ▸ (abs_le.mp (abs_dppPayoff_le p hR hM T t₀ t₁ y β η)).2⟩

/-- For `0 ≤ R` and `0 ≤ M`, the strategy supremum image inside the dynamic programming functional
for `nonAnticipativeClampedValue` is bounded below. -/
theorem bddBelow_sup_dppPayoff_strategy (p : WteParams) {R M : ℝ} (hR : 0 ≤ R) (hM : 0 ≤ M)
    (T t₀ t₁ : ℝ) (y : State3) :
    BddBelow ((fun β : NonAnticipativeStrategy p t₀ t₁ ↦
      sSup ((fun η ↦ max (nonAnticipativeClampedValue p hR hM T t₁
          (wteClampedTraj p hR t₀ t₁ y (β η) η t₁))
        (trajClampedMaxConstraintCost p hM t₀ t₁
          (wteClampedTraj p hR t₀ t₁ y (β η) η))) ''
        {η | IsAdmissibleDisturb p η})) '' Set.univ) := by
  refine ⟨-M, ?_⟩
  rintro _ ⟨β, _, rfl⟩
  obtain ⟨η₀, hη₀⟩ := nonempty_admissibleDisturb' p
  exact (abs_le.mp (abs_dppPayoff_le p hR hM T t₀ t₁ y β η₀)).1.trans
    (le_csSup (bddAbove_dppPayoff_disturb p hR hM T t₀ t₁ y β) ⟨η₀, hη₀, rfl⟩)

private lemma dpp_rhs_le_lhs (p : WteParams) {R M : ℝ} (hR : 0 ≤ R) (hM : 0 ≤ M)
    {t₀ t₁ T : ℝ} (ht₀ : 0 ≤ t₀) (ht₀₁ : t₀ ≤ t₁) (ht₁ : t₁ ≤ T) (y : State3) :
    sInf ((fun α : NonAnticipativeStrategy p t₀ t₁ ↦
        sSup ((fun η ↦ max (nonAnticipativeClampedValue p hR hM T t₁
            (wteClampedTraj p hR t₀ t₁ y (α η) η t₁))
          (trajClampedMaxConstraintCost p hM t₀ t₁
            (wteClampedTraj p hR t₀ t₁ y (α η) η))) ''
          {η | IsAdmissibleDisturb p η})) '' Set.univ) ≤
      nonAnticipativeClampedValue p hR hM T t₀ y := by
  rw [nonAnticipativeClampedValue_def]
  refine le_csInf ((univ_nonempty_strategy' p t₀ T).image _) ?_
  rintro _ ⟨α, _, rfl⟩
  let β : NonAnticipativeStrategy p t₀ t₁ :=
    ⟨α, α.admissible, fun τ hτ ↦ α.nonanticipative τ ⟨hτ.1, hτ.2.trans ht₁⟩⟩
  refine (csInf_le (bddBelow_sup_dppPayoff_strategy p hR hM T t₀ t₁ y) ⟨β, mem_univ _, rfl⟩).trans
    (csSup_le ((nonempty_admissibleDisturb' p).image _) ?_)
  rintro _ ⟨η₁, hη₁, rfl⟩
  simp only [β]
  set z_β := wteClampedTraj p hR t₀ t₁ y (α η₁) η₁
  set z₁ := z_β t₁
  have hcost_eq_η₁ : trajClampedMaxConstraintCost p hM t₀ t₁ z_β =
      trajClampedMaxConstraintCost p hM t₀ t₁ (wteClampedTraj p hR t₀ T y (α η₁) η₁) :=
    (trajClampedMaxConstraintCost_congr p hM
      (wteClampedTraj_eqOn_of_le p hR ht₀ ht₀₁ ht₁ y (α.admissible η₁ hη₁) hη₁)).symm
  have hmax_le : trajClampedMaxConstraintCost p hM t₀ t₁ z_β ≤
      sSup ((fun η ↦ trajClampedReachCost p hM t₀ T (wteClampedTraj p hR t₀ T y (α η) η)) ''
        {η | IsAdmissibleDisturb p η}) := by
    rw [hcost_eq_η₁]
    refine (le_max_right (trajClampedReachCost p hM t₁ T (wteClampedTraj p hR t₀ T y (α η₁) η₁))
      _).trans ?_
    rw [← trajClampedReachCost_concat p hM ht₀₁ ht₁]
    exact le_csSup (bddAbove_trajClampedReachCost_strategy p hR hM t₀ T y α) ⟨η₁, hη₁, rfl⟩
  let γ : NonAnticipativeStrategy p t₁ T :=
    ⟨fun η₂ ↦ α (glueAt t₁ η₁ η₂),
      fun η₂ hη₂ ↦ α.admissible _ (isAdmissibleDisturb_glueAt p t₁ hη₁ hη₂),
      fun τ hτ η₂ η₂' hη₂ hη₂' hae ↦ ae_restrict_of_ae_restrict_of_subset
        (Icc_subset_Icc_left ht₀₁) (α.nonanticipative τ ⟨ht₀₁.trans hτ.1, hτ.2⟩ _ _
          (isAdmissibleDisturb_glueAt p t₁ hη₁ hη₂)
          (isAdmissibleDisturb_glueAt p t₁ hη₁ hη₂')
          (glueAt_congr_ae_right η₁ hae))⟩
  have hV_le : nonAnticipativeClampedValue p hR hM T t₁ z₁ ≤
      sSup ((fun η ↦ trajClampedReachCost p hM t₀ T (wteClampedTraj p hR t₀ T y (α η) η)) ''
        {η | IsAdmissibleDisturb p η}) := by
    rw [nonAnticipativeClampedValue_def]
    refine (csInf_le (bddBelow_sup_trajClampedReachCost_strategy p hR hM t₁ T z₁)
      ⟨γ, mem_univ _, rfl⟩).trans (csSup_le ((nonempty_admissibleDisturb' p).image _) ?_)
    rintro _ ⟨η₂, hη₂, rfl⟩
    simp only [γ]
    set η := glueAt t₁ η₁ η₂
    have hη : IsAdmissibleDisturb p η := isAdmissibleDisturb_glueAt p t₁ hη₁ hη₂
    have hη_left : η =ᵐ[volume.restrict (Icc t₀ t₁)] η₁ := glueAt_ae_eq_left t₀ t₁ η₁ η₂
    have hu_left : α η =ᵐ[volume.restrict (Icc t₀ t₁)] α η₁ :=
      α.nonanticipative t₁ ⟨ht₀₁, ht₁⟩ η η₁ hη hη₁ hη_left
    have hz₁_eq : wteClampedTraj p hR t₀ T y (α η) η t₁ = z₁ :=
      (wteClampedTraj_eqOn_of_le p hR ht₀ ht₀₁ ht₁ y (α.admissible η hη) hη
        (right_mem_Icc.mpr ht₀₁)).trans
        (wteClampedTraj_congr_ae p hR ht₀ ht₀₁ y (α.admissible η hη) (α.admissible η₁ hη₁)
          hη hη₁ hu_left hη_left (right_mem_Icc.mpr ht₀₁))
    have htraj_right : EqOn (wteClampedTraj p hR t₁ T z₁ (α η) η₂)
        (wteClampedTraj p hR t₀ T y (α η) η) (Icc t₁ T) := by
      have h1 := wteClampedTraj_congr_ae p hR (ht₀.trans ht₀₁) ht₁ z₁
        (α.admissible η hη) (α.admissible η hη) hη₂ hη EventuallyEq.rfl
        (glueAt_ae_eq_right t₁ T η₁ η₂).symm
      have h2 := wteClampedTraj_trans p hR ht₀ ht₀₁ ht₁ y (α.admissible η hη) hη
      rw [hz₁_eq] at h2
      exact h1.trans h2
    rw [trajClampedReachCost_congr p hM ht₁ htraj_right]
    refine (le_max_left _ (trajClampedMaxConstraintCost p hM t₀ t₁
      (wteClampedTraj p hR t₀ T y (α η) η))).trans ?_
    rw [← trajClampedReachCost_concat p hM ht₀₁ ht₁]
    exact le_csSup (bddAbove_trajClampedReachCost_strategy p hR hM t₀ T y α) ⟨η, hη, rfl⟩
  exact max_le hV_le hmax_le

private lemma dpp_lhs_le_rhs (p : WteParams) {R M : ℝ} (hR : 0 ≤ R) (hM : 0 ≤ M)
    {t₀ t₁ T : ℝ} (ht₀ : 0 ≤ t₀) (ht₀₁ : t₀ ≤ t₁) (ht₁ : t₁ ≤ T) (y : State3) :
    nonAnticipativeClampedValue p hR hM T t₀ y ≤
      sInf ((fun α : NonAnticipativeStrategy p t₀ t₁ ↦
        sSup ((fun η ↦ max (nonAnticipativeClampedValue p hR hM T t₁
            (wteClampedTraj p hR t₀ t₁ y (α η) η t₁))
          (trajClampedMaxConstraintCost p hM t₀ t₁
            (wteClampedTraj p hR t₀ t₁ y (α η) η))) ''
          {η | IsAdmissibleDisturb p η})) '' Set.univ) := by
  classical
  refine le_csInf ((univ_nonempty_strategy' p t₀ t₁).image _) ?_
  rintro _ ⟨β, _, rfl⟩
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hchoice : ∀ x : State3, ∃ γ : NonAnticipativeStrategy p t₁ T,
      sSup ((fun η ↦ trajClampedReachCost p hM t₁ T (wteClampedTraj p hR t₁ T x (γ η) η)) ''
        {η | IsAdmissibleDisturb p η}) < nonAnticipativeClampedValue p hR hM T t₁ x + ε := by
    intro x
    have hlt : nonAnticipativeClampedValue p hR hM T t₁ x <
        nonAnticipativeClampedValue p hR hM T t₁ x + ε := lt_add_of_pos_right _ hε
    rw [nonAnticipativeClampedValue_def] at hlt
    obtain ⟨_, ⟨γ, _, rfl⟩, hγ⟩ :=
      exists_lt_of_csInf_lt ((univ_nonempty_strategy' p t₁ T).image _) hlt
    exact ⟨γ, hγ⟩
  choose α_pt hα_pt using hchoice
  let z₁ : (ℝ → ℝ) → State3 := fun η ↦ wteClampedTraj p hR t₀ t₁ y (β η) η t₁
  let f : (ℝ → ℝ) → (ℝ → ℝ × ℝ) := fun η ↦ glueAt t₁ (β η) (α_pt (z₁ η) η)
  have hf_adm : ∀ η, IsAdmissibleDisturb p η → IsAdmissibleControl p (f η) := fun η hη ↦
    isAdmissibleControl_glueAt p t₁ (β.admissible η hη) ((α_pt (z₁ η)).admissible η hη)
  have hf_non : ∀ τ ∈ Icc t₀ T, ∀ η₁ η₂, IsAdmissibleDisturb p η₁ → IsAdmissibleDisturb p η₂ →
      η₁ =ᵐ[volume.restrict (Icc t₀ τ)] η₂ →
      f η₁ =ᵐ[volume.restrict (Icc t₀ τ)] f η₂ := by
    intro τ hτ η₁ η₂ hη₁ hη₂ hae
    by_cases hτ1 : τ ≤ t₁
    · have hβ := β.nonanticipative τ ⟨hτ.1, hτ1⟩ η₁ η₂ hη₁ hη₂ hae
      have hne : ∀ᵐ s : ℝ, s ≠ t₁ := by simp [ae_iff, measure_singleton]
      rw [EventuallyEq, ae_restrict_iff' measurableSet_Icc] at hβ ⊢
      filter_upwards [hβ, hne] with s hs hs_ne hmem
      simp [f, glueAt, (hmem.2.trans hτ1).lt_of_ne hs_ne, hs hmem]
    · push Not at hτ1
      have hae₀₁ : η₁ =ᵐ[volume.restrict (Icc t₀ t₁)] η₂ :=
        ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc_right hτ1.le) hae
      have hβ := β.nonanticipative t₁ (right_mem_Icc.mpr ht₀₁) η₁ η₂ hη₁ hη₂ hae₀₁
      have hz_eq : z₁ η₁ = z₁ η₂ :=
        wteClampedTraj_congr_ae p hR ht₀ ht₀₁ y (β.admissible η₁ hη₁) (β.admissible η₂ hη₂)
          hη₁ hη₂ hβ hae₀₁ (right_mem_Icc.mpr ht₀₁)
      have hae₁τ : η₁ =ᵐ[volume.restrict (Icc t₁ τ)] η₂ :=
        ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc_left ht₀₁) hae
      have hα : α_pt (z₁ η₁) η₁ =ᵐ[volume.restrict (Icc t₁ τ)] α_pt (z₁ η₂) η₂ :=
        hz_eq ▸ (α_pt (z₁ η₁)).nonanticipative τ ⟨hτ1.le, hτ.2⟩ η₁ η₂ hη₁ hη₂ hae₁τ
      rw [EventuallyEq, ae_restrict_iff' measurableSet_Icc] at hβ hα ⊢
      filter_upwards [hβ, hα] with s hsβ hsα hmem
      dsimp only [f, glueAt]
      split_ifs with hlt
      · exact hsβ ⟨hmem.1, hlt.le⟩
      · exact hsα ⟨not_lt.mp hlt, hmem.2⟩
  let α : NonAnticipativeStrategy p t₀ T := ⟨f, hf_adm, hf_non⟩
  rw [nonAnticipativeClampedValue_def]
  refine (csInf_le (bddBelow_sup_trajClampedReachCost_strategy p hR hM t₀ T y)
    ⟨α, mem_univ _, rfl⟩).trans (csSup_le ((nonempty_admissibleDisturb' p).image _) ?_)
  rintro _ ⟨η, hη, rfl⟩
  simp only [α]
  have htraj_left : EqOn (wteClampedTraj p hR t₀ T y (f η) η)
      (wteClampedTraj p hR t₀ t₁ y (β η) η) (Icc t₀ t₁) :=
    (wteClampedTraj_eqOn_of_le p hR ht₀ ht₀₁ ht₁ y (hf_adm η hη) hη).trans
      (wteClampedTraj_congr_ae p hR ht₀ ht₀₁ y (hf_adm η hη) (β.admissible η hη) hη hη
        (glueAt_ae_eq_left t₀ t₁ (β η) (α_pt (z₁ η) η)) EventuallyEq.rfl)
  have hZ_t₁ : wteClampedTraj p hR t₀ T y (f η) η t₁ = z₁ η :=
    htraj_left (right_mem_Icc.mpr ht₀₁)
  have htraj_right : EqOn (wteClampedTraj p hR t₀ T y (f η) η)
      (wteClampedTraj p hR t₁ T (z₁ η) (α_pt (z₁ η) η) η) (Icc t₁ T) := by
    have htr := (wteClampedTraj_trans p hR ht₀ ht₀₁ ht₁ y (hf_adm η hη) hη).symm
    rw [hZ_t₁] at htr
    exact htr.trans (wteClampedTraj_congr_ae p hR (ht₀.trans ht₀₁) ht₁ (z₁ η)
      (hf_adm η hη) ((α_pt (z₁ η)).admissible η hη) hη hη
      (glueAt_ae_eq_right t₁ T (β η) (α_pt (z₁ η) η)) EventuallyEq.rfl)
  have hreach_le : trajClampedReachCost p hM t₁ T (wteClampedTraj p hR t₀ T y (f η) η) ≤
      nonAnticipativeClampedValue p hR hM T t₁ (z₁ η) + ε := by
    rw [trajClampedReachCost_congr p hM ht₁ htraj_right]
    exact (le_csSup (bddAbove_trajClampedReachCost_strategy p hR hM t₁ T (z₁ η) (α_pt (z₁ η)))
      ⟨η, hη, rfl⟩).trans (hα_pt (z₁ η)).le
  have hmax_eq : trajClampedMaxConstraintCost p hM t₀ t₁ (wteClampedTraj p hR t₀ T y (f η) η) =
      trajClampedMaxConstraintCost p hM t₀ t₁ (wteClampedTraj p hR t₀ t₁ y (β η) η) :=
    trajClampedMaxConstraintCost_congr p hM htraj_left
  have hpay_le : max (nonAnticipativeClampedValue p hR hM T t₁ (z₁ η))
      (trajClampedMaxConstraintCost p hM t₀ t₁ (wteClampedTraj p hR t₀ t₁ y (β η) η)) ≤
      sSup ((fun η' ↦ max (nonAnticipativeClampedValue p hR hM T t₁
          (wteClampedTraj p hR t₀ t₁ y (β η') η' t₁))
        (trajClampedMaxConstraintCost p hM t₀ t₁
          (wteClampedTraj p hR t₀ t₁ y (β η') η'))) ''
        {η' | IsAdmissibleDisturb p η'}) :=
    le_csSup (bddAbove_dppPayoff_disturb p hR hM T t₀ t₁ y β) ⟨η, hη, rfl⟩
  rw [trajClampedReachCost_concat p hM ht₀₁ ht₁, hmax_eq]
  refine max_le (hreach_le.trans (add_le_add (le_max_left _ _) le_rfl |>.trans
      (add_le_add hpay_le le_rfl))) ?_
  linarith [le_max_right (nonAnticipativeClampedValue p hR hM T t₁ (z₁ η))
    (trajClampedMaxConstraintCost p hM t₀ t₁ (wteClampedTraj p hR t₀ t₁ y (β η) η)), hpay_le]

/-- **Dynamic programming principle for `nonAnticipativeClampedValue`**: for `0 ≤ R`, `0 ≤ M`,
and `0 ≤ t₀ ≤ t₁ ≤ T`, the clamped non-anticipative reach-avoid value at `(t₀, y)` equals the
infimum over non-anticipative strategies on `[t₀, t₁]` of the worst-case maximum between the
continuation value at `(t₁, z(t₁))` and the running constraint cost on `[t₀, t₁]`. -/
theorem nonAnticipativeClampedValue_dpp (p : WteParams) {R M : ℝ}
    (hR : 0 ≤ R) (hM : 0 ≤ M) {t₀ t₁ T : ℝ}
    (ht₀ : 0 ≤ t₀) (ht₀₁ : t₀ ≤ t₁) (ht₁ : t₁ ≤ T) (y : State3) :
    nonAnticipativeClampedValue p hR hM T t₀ y =
      sInf ((fun α : NonAnticipativeStrategy p t₀ t₁ ↦
        sSup ((fun η ↦ max (nonAnticipativeClampedValue p hR hM T t₁
            (wteClampedTraj p hR t₀ t₁ y (α η) η t₁))
          (trajClampedMaxConstraintCost p hM t₀ t₁
            (wteClampedTraj p hR t₀ t₁ y (α η) η))) ''
          {η | IsAdmissibleDisturb p η})) '' Set.univ) :=
  le_antisymm (dpp_lhs_le_rhs p hR hM ht₀ ht₀₁ ht₁ y) (dpp_rhs_le_lhs p hR hM ht₀ ht₀₁ ht₁ y)

end DynamicProgramming

/-! ### 2. Time Lipschitz Regularity and Joint Uniform Continuity -/

section Regularity

private lemma abs_gDClamped_sub_le (p : WteParams) {M : ℝ} (hM : 0 ≤ M) (x y : State3) :
    |gDClamped p hM x - gDClamped p hM y| ≤ ‖x - y‖ := by
  rw [← Real.dist_eq, ← dist_eq_norm x y]
  simpa only [NNReal.coe_one, one_mul] using (lipschitzWith_one_gDClamped p hM).dist_le_mul x y

/-- **Time Lipschitz estimate for `nonAnticipativeClampedValue`**: for `0 ≤ R`, `0 ≤ M`, and
`0 ≤ t₀ ≤ t₁ ≤ T`, `|V(t₀, y) - V(t₁, y)|` is bounded by `exp(L_R T) * B_R * (t₁ - t₀)`. -/
theorem nonAnticipativeClampedValue_lipschitz_time (p : WteParams) {R M : ℝ}
    (hR : 0 ≤ R) (hM : 0 ≤ M) {t₀ t₁ T : ℝ}
    (ht₀ : 0 ≤ t₀) (ht₀₁ : t₀ ≤ t₁) (ht₁ : t₁ ≤ T) (y : State3) :
    |nonAnticipativeClampedValue p hR hM T t₀ y -
        nonAnticipativeClampedValue p hR hM T t₁ y| ≤
      Real.exp ((wteClampedLipConst p R : ℝ) * T) * wteClampedBound p R * (t₁ - t₀) := by
  set L := (wteClampedLipConst p R : ℝ)
  set B := wteClampedBound p R
  set E_T := Real.exp (L * T)
  have ht₁_nn : 0 ≤ t₁ := ht₀.trans ht₀₁
  have hT_nn : 0 ≤ T := ht₁_nn.trans ht₁
  have hL_nn : 0 ≤ L := (wteClampedLipConst p R).2
  have hB_nn : 0 ≤ B := wteClampedBound_nonneg p R
  have hdt_nn : 0 ≤ t₁ - t₀ := sub_nonneg.mpr ht₀₁
  have h1_le_ET : 1 ≤ E_T := Real.one_le_exp (mul_nonneg hL_nn hT_nn)
  have hE1_le_ET : Real.exp (L * (T - t₁)) ≤ E_T :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith) hL_nn)
  have hpt : ∀ (β : NonAnticipativeStrategy p t₀ t₁) (η : ℝ → ℝ), IsAdmissibleDisturb p η →
      |nonAnticipativeClampedValue p hR hM T t₁ (wteClampedTraj p hR t₀ t₁ y (β η) η t₁) -
          nonAnticipativeClampedValue p hR hM T t₁ y| ≤ E_T * B * (t₁ - t₀) ∧
        trajClampedMaxConstraintCost p hM t₀ t₁ (wteClampedTraj p hR t₀ t₁ y (β η) η) ≤
          nonAnticipativeClampedValue p hR hM T t₁ y + E_T * B * (t₁ - t₀) := by
    intro β η hη
    have hu := β.admissible η hη
    have htime := fun s (hs : s ∈ Icc t₀ t₁) ↦
      norm_wteClampedTraj_time_sub_le p hR ht₀ ht₀₁ y hu hη s hs t₀ (left_mem_Icc.mpr ht₀₁)
    have hdist_end : ‖wteClampedTraj p hR t₀ t₁ y (β η) η t₁ - y‖ ≤ B * (t₁ - t₀) := by
      simpa only [wteClampedTraj_self, abs_of_nonneg hdt_nn] using
        htime t₁ (right_mem_Icc.mpr ht₀₁)
    have hV_diff : |nonAnticipativeClampedValue p hR hM T t₁
          (wteClampedTraj p hR t₀ t₁ y (β η) η t₁) -
          nonAnticipativeClampedValue p hR hM T t₁ y| ≤ E_T * B * (t₁ - t₀) :=
      (nonAnticipativeClampedValue_lipschitz_state p hR hM ht₁_nn ht₁ _ y).trans
        ((mul_le_mul hE1_le_ET hdist_end (norm_nonneg _) (Real.exp_nonneg _)).trans_eq
          (mul_assoc _ _ _).symm)
    refine ⟨hV_diff, trajClampedMaxConstraintCost_le p hM ht₀₁ fun s hs ↦ ?_⟩
    have hzs : ‖wteClampedTraj p hR t₀ t₁ y (β η) η s - y‖ ≤ B * (t₁ - t₀) := by
      have h1 := htime s hs
      rw [wteClampedTraj_self, abs_of_nonneg (sub_nonneg.mpr hs.1)] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left (sub_le_sub_right hs.2 t₀) hB_nn)
    have hg_diff := (abs_le.mp (abs_gDClamped_sub_le p hM
      (wteClampedTraj p hR t₀ t₁ y (β η) η s) y)).2
    have hg_le_V := gDClamped_le_nonAnticipativeClampedValue p hR hM ht₁ y
    have hB_le_ETB : B * (t₁ - t₀) ≤ E_T * B * (t₁ - t₀) := by
      nlinarith [mul_nonneg hB_nn hdt_nn]
    linarith
  rw [nonAnticipativeClampedValue_dpp p hR hM ht₀ ht₀₁ ht₁ y]
  refine abs_sub_le_iff.mpr ⟨?_, ?_⟩
  · obtain ⟨β₀, hβ₀⟩ := univ_nonempty_strategy' p t₀ t₁
    have hle : sInf ((fun α : NonAnticipativeStrategy p t₀ t₁ ↦
          sSup ((fun η ↦ max (nonAnticipativeClampedValue p hR hM T t₁
              (wteClampedTraj p hR t₀ t₁ y (α η) η t₁))
            (trajClampedMaxConstraintCost p hM t₀ t₁
              (wteClampedTraj p hR t₀ t₁ y (α η) η))) ''
            {η | IsAdmissibleDisturb p η})) '' Set.univ) ≤
        nonAnticipativeClampedValue p hR hM T t₁ y + E_T * B * (t₁ - t₀) := by
      refine (csInf_le (bddBelow_sup_dppPayoff_strategy p hR hM T t₀ t₁ y) ⟨β₀, hβ₀, rfl⟩).trans
        (csSup_le ((nonempty_admissibleDisturb' p).image _) ?_)
      rintro _ ⟨η, hη, rfl⟩
      obtain ⟨h1, h2⟩ := hpt β₀ η hη
      exact max_le (by linarith [(abs_le.mp h1).2]) h2
    linarith
  · obtain ⟨η₀, hη₀⟩ := nonempty_admissibleDisturb' p
    have hge : nonAnticipativeClampedValue p hR hM T t₁ y - E_T * B * (t₁ - t₀) ≤
        sInf ((fun α : NonAnticipativeStrategy p t₀ t₁ ↦
          sSup ((fun η ↦ max (nonAnticipativeClampedValue p hR hM T t₁
              (wteClampedTraj p hR t₀ t₁ y (α η) η t₁))
            (trajClampedMaxConstraintCost p hM t₀ t₁
              (wteClampedTraj p hR t₀ t₁ y (α η) η))) ''
            {η | IsAdmissibleDisturb p η})) '' Set.univ) := by
      refine le_csInf ((univ_nonempty_strategy' p t₀ t₁).image _) ?_
      rintro _ ⟨β, _, rfl⟩
      obtain ⟨h1, _⟩ := hpt β η₀ hη₀
      refine le_trans ?_ (le_csSup (bddAbove_dppPayoff_disturb p hR hM T t₀ t₁ y β) ⟨η₀, hη₀, rfl⟩)
      exact (by linarith [(abs_le.mp h1).1] : _ ≤ nonAnticipativeClampedValue p hR hM T t₁
        (wteClampedTraj p hR t₀ t₁ y (β η₀) η₀ t₁)).trans (le_max_left _ _)
    linarith

/-- Symmetric time Lipschitz estimate for `nonAnticipativeClampedValue` for `0 ≤ R`, `0 ≤ M`, and
`s₁, s₂ ∈ Set.Icc 0 T`. -/
theorem abs_nonAnticipativeClampedValue_time_sub_le (p : WteParams) {R M : ℝ}
    (hR : 0 ≤ R) (hM : 0 ≤ M) {s₁ s₂ T : ℝ}
    (hs₁ : s₁ ∈ Icc 0 T) (hs₂ : s₂ ∈ Icc 0 T) (y : State3) :
    |nonAnticipativeClampedValue p hR hM T s₁ y -
        nonAnticipativeClampedValue p hR hM T s₂ y| ≤
      Real.exp ((wteClampedLipConst p R : ℝ) * T) * wteClampedBound p R * |s₁ - s₂| := by
  rcases le_total s₁ s₂ with hle | hle
  · rw [abs_sub_comm s₁ s₂, abs_of_nonneg (sub_nonneg.mpr hle)]
    exact nonAnticipativeClampedValue_lipschitz_time p hR hM hs₁.1 hle hs₂.2 y
  · rw [abs_sub_comm (nonAnticipativeClampedValue p hR hM T s₁ y),
      abs_of_nonneg (sub_nonneg.mpr hle)]
    exact nonAnticipativeClampedValue_lipschitz_time p hR hM hs₂.1 hle hs₁.2 y

/-- **Joint uniform continuity of `nonAnticipativeClampedValue`**: for `0 ≤ R`, `0 ≤ M`, and
`0 ≤ T`, the uncurried value function is uniformly continuous on `Set.Icc 0 T ×ˢ Set.univ`. -/
theorem uniformContinuousOn_nonAnticipativeClampedValue (p : WteParams) {R M : ℝ}
    (hR : 0 ≤ R) (hM : 0 ≤ M) {T : ℝ} (hT : 0 ≤ T) :
    UniformContinuousOn (Function.uncurry (nonAnticipativeClampedValue p hR hM T))
      (Set.Icc 0 T ×ˢ Set.univ) := by
  rw [Metric.uniformContinuousOn_iff]
  intro ε hε
  set E_T := Real.exp ((wteClampedLipConst p R : ℝ) * T)
  set C := E_T * wteClampedBound p R + E_T
  have hET_pos : 0 < E_T :=
    zero_lt_one.trans_le (Real.one_le_exp (mul_nonneg (wteClampedLipConst p R).2 hT))
  have hB_pos : 0 < wteClampedBound p R := wteClampedBound_pos p R
  have hC_pos : 0 < C := by positivity
  refine ⟨ε / C, div_pos hε hC_pos, fun q₁ hq₁ q₂ hq₂ hdist ↦ ?_⟩
  have hdt : |q₁.1 - q₂.1| ≤ dist q₁ q₂ := by
    rw [Prod.dist_eq, ← Real.dist_eq]; exact le_max_left _ _
  have hdx : ‖q₁.2 - q₂.2‖ ≤ dist q₁ q₂ := by
    rw [Prod.dist_eq, ← dist_eq_norm]; exact le_max_right _ _
  have ht_lip := abs_nonAnticipativeClampedValue_time_sub_le p hR hM hq₁.1 hq₂.1 q₁.2
  have hx_lip : |nonAnticipativeClampedValue p hR hM T q₂.1 q₁.2 -
      nonAnticipativeClampedValue p hR hM T q₂.1 q₂.2| ≤ E_T * ‖q₁.2 - q₂.2‖ := by
    refine (nonAnticipativeClampedValue_lipschitz_state p hR hM hq₂.1.1 hq₂.1.2 q₁.2 q₂.2).trans ?_
    refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (norm_nonneg _)
    exact mul_le_mul_of_nonneg_left (by linarith [hq₂.1.1]) (wteClampedLipConst p R).2
  rw [Real.dist_eq]
  dsimp only [Function.uncurry]
  calc |nonAnticipativeClampedValue p hR hM T q₁.1 q₁.2 -
          nonAnticipativeClampedValue p hR hM T q₂.1 q₂.2|
      ≤ |nonAnticipativeClampedValue p hR hM T q₁.1 q₁.2 -
          nonAnticipativeClampedValue p hR hM T q₂.1 q₁.2| +
        |nonAnticipativeClampedValue p hR hM T q₂.1 q₁.2 -
          nonAnticipativeClampedValue p hR hM T q₂.1 q₂.2| :=
        abs_sub_le _ _ _
    _ ≤ E_T * wteClampedBound p R * |q₁.1 - q₂.1| + E_T * ‖q₁.2 - q₂.2‖ :=
        add_le_add ht_lip hx_lip
    _ ≤ E_T * wteClampedBound p R * dist q₁ q₂ + E_T * dist q₁ q₂ := by gcongr
    _ = C * dist q₁ q₂ := by dsimp only [C]; ring
    _ < C * (ε / C) := mul_lt_mul_of_pos_left hdist hC_pos
    _ = ε := mul_div_cancel₀ ε hC_pos.ne'

end Regularity

/-! ### 3. Viscosity PDE Characterization and Global Uniqueness -/

section ViscosityPDE

private lemma taylor_test_bound {φ : ℝ → State3 → ℝ} {t₀ B ε₀ : ℝ} {x₀ : State3}
    (hφ : ContDiffAt ℝ 1 (Function.uncurry φ) (t₀, x₀)) (hB : 0 ≤ B) (hε₀ : 0 < ε₀) :
    ∃ δ > 0, ∀ {h : ℝ} {x : State3}, 0 < h → h < δ → ‖x - x₀‖ ≤ B * h →
      |φ (t₀ + h) x - φ t₀ x₀ -
        (h * deriv (fun t ↦ φ t x₀) t₀ + ⟪gradient (φ t₀) x₀, x - x₀⟫_ℝ)| ≤ ε₀ * h := by
  let Φ : ℝ × State3 → ℝ := Function.uncurry φ
  have hfd : HasFDerivAt Φ (fderiv ℝ Φ (t₀, x₀)) (t₀, x₀) :=
    (hφ.differentiableAt one_ne_zero).hasFDerivAt
  have hdt : deriv (fun t ↦ φ t x₀) t₀ = fderiv ℝ Φ (t₀, x₀) (1, 0) := by
    have hinl : HasFDerivAt (fun t : ℝ ↦ (t, x₀)) (ContinuousLinearMap.inl ℝ ℝ State3) t₀ :=
      (hasFDerivAt_id t₀).prodMk (hasFDerivAt_const x₀ t₀)
    simpa [Function.comp_def, Φ] using (hfd.comp t₀ hinl).hasDerivAt.deriv
  have hdx : ∀ v : State3, ⟪gradient (φ t₀) x₀, v⟫_ℝ = fderiv ℝ Φ (t₀, x₀) (0, v) := by
    have hinr : HasFDerivAt (fun x : State3 ↦ (t₀, x)) (ContinuousLinearMap.inr ℝ ℝ State3) x₀ :=
      (hasFDerivAt_const t₀ x₀).prodMk (hasFDerivAt_id x₀)
    have hslice : fderiv ℝ (φ t₀) x₀ =
        (fderiv ℝ Φ (t₀, x₀)).comp (ContinuousLinearMap.inr ℝ ℝ State3) := (hfd.comp x₀ hinr).fderiv
    intro v
    rw [inner_gradient_left, hslice]
    rfl
  have hL : ∀ (dt : ℝ) (dx : State3),
      fderiv ℝ Φ (t₀, x₀) (dt, dx) =
        dt * deriv (fun t ↦ φ t x₀) t₀ + ⟪gradient (φ t₀) x₀, dx⟫_ℝ := by
    intro dt dx
    have hsplit : (dt, dx) = dt • ((1 : ℝ), (0 : State3)) + ((0 : ℝ), dx) := by ext <;> simp
    rw [hsplit, map_add, map_smul, smul_eq_mul, hdt, hdx]
  have hB1 : 0 < B + 1 := by linarith
  have hc : 0 < ε₀ / (B + 1) := div_pos hε₀ hB1
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp (hfd.isLittleO.bound hc)
  refine ⟨r / (B + 1), div_pos hr hB1, fun {h x} hh hh_lt hx ↦ ?_⟩
  have hnorm_pair : ‖((t₀ + h, x) - (t₀, x₀) : ℝ × State3)‖ ≤ (B + 1) * h := by
    change max ‖(t₀ + h) - t₀‖ ‖x - x₀‖ ≤ (B + 1) * h
    rw [add_sub_cancel_left, Real.norm_eq_abs, abs_of_pos hh]
    exact max_le (by nlinarith) (hx.trans (by nlinarith))
  have hdist_lt : dist (t₀ + h, x) (t₀, x₀) < r := by
    rw [dist_eq_norm]
    exact hnorm_pair.trans_lt
      ((mul_lt_mul_of_pos_left hh_lt hB1).trans_eq (mul_div_cancel₀ r hB1.ne'))
  have hb := (hball hdist_lt).trans ((mul_le_mul_of_nonneg_left hnorm_pair hc.le).trans_eq
    (show ε₀ / (B + 1) * ((B + 1) * h) = ε₀ * h by field_simp))
  have hsub : ((t₀ + h, x) - (t₀, x₀) : ℝ × State3) = (h, x - x₀) := by ext <;> simp
  rw [hsub, hL] at hb
  simpa only [Φ, Function.uncurry, Real.norm_eq_abs] using hb

private lemma exists_step_nhdsWithin_Ico {T t₀ B : ℝ} {x₀ : State3} {P : ℝ × State3 → Prop}
    (ht₀ : t₀ ∈ Ico 0 T) (hB : 0 ≤ B)
    (hev : ∀ᶠ q : ℝ × State3 in 𝓝[Ico 0 T ×ˢ Set.univ] (t₀, x₀), P q) :
    ∃ δ > 0, ∀ {h : ℝ}, 0 < h → h < δ → t₀ + h < T ∧
      ∀ {x : State3}, ‖x - x₀‖ ≤ B * h → P (t₀ + h, x) := by
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp hev)
  have hB1 : 0 < B + 1 := by linarith
  have hT_sub : 0 < T - t₀ := sub_pos.mpr ht₀.2
  refine ⟨min (T - t₀) (r / (B + 1)), lt_min hT_sub (div_pos hr hB1), fun {h} hh hh_lt ↦ ?_⟩
  have hh_T : h < T - t₀ := hh_lt.trans_le (min_le_left _ _)
  have hh_r : h < r / (B + 1) := hh_lt.trans_le (min_le_right _ _)
  refine ⟨by linarith, fun {x} hx ↦ ?_⟩
  have hmem : (t₀ + h, x) ∈ Ico 0 T ×ˢ (Set.univ : Set State3) :=
    ⟨⟨by linarith [ht₀.1], by linarith⟩, trivial⟩
  have hdist : dist (t₀ + h, x) (t₀, x₀) < r := by
    rw [Prod.dist_eq, Real.dist_eq, add_sub_cancel_left, abs_of_pos hh, dist_eq_norm]
    have hle : max h ‖x - x₀‖ ≤ (B + 1) * h := max_le (by nlinarith) (hx.trans (by nlinarith))
    exact hle.trans_lt ((mul_lt_mul_of_pos_left hh_r hB1).trans_eq (mul_div_cancel₀ r hB1.ne'))
  exact hball hdist hmem

private lemma integrable_frozen_inner (p : WteParams) {R t₀ h : ℝ} (hR : 0 ≤ R)
    (ht₀ : 0 ≤ t₀) (hh : 0 ≤ h) (x₀ p₀ : State3) {u : ℝ → ℝ × ℝ} {η : ℝ → ℝ}
    (hu : IsAdmissibleControl p u) (hη : IsAdmissibleDisturb p η) :
    IntervalIntegrable (fun τ ↦ ⟪p₀, wteClampedField p hR x₀ (η τ) (u τ)⟫_ℝ)
      volume t₀ (t₀ + h) := by
  have ht₁ : t₀ ≤ t₀ + h := by linarith
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le ht₁]
  have hF_m : AEStronglyMeasurable (fun τ ↦ wteClampedField p hR x₀ (η τ) (u τ))
      (volume.restrict (Icc t₀ (t₀ + h))) :=
    (continuous_wteClampedField p hR).comp_aestronglyMeasurable
      (aestronglyMeasurable_const.prodMk
        (((isAdmissibleDisturb_iff p η).mp hη).1.aestronglyMeasurable.restrict.prodMk
          ((isAdmissibleControl_iff p u).mp hu).1.aestronglyMeasurable.restrict))
  refine (integrableOn_const (hs := measure_Icc_lt_top.ne)
    (C := ‖p₀‖ * wteClampedBound p R)).mono'
      ((innerSL ℝ p₀).continuous.comp_aestronglyMeasurable hF_m) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with τ hτ
  rw [Real.norm_eq_abs]
  exact (abs_real_inner_le_norm p₀ _).trans (mul_le_mul_of_nonneg_left
    (norm_wteClampedField_le p hR x₀
      (((isAdmissibleDisturb_iff p η).mp hη).2 τ (ht₀.trans hτ.1))
      (((isAdmissibleControl_iff p u).mp hu).2 τ (ht₀.trans hτ.1))) (norm_nonneg p₀))

private lemma inner_traj_sub_frozen_le (p : WteParams) {R t₀ h : ℝ} (hR : 0 ≤ R)
    (ht₀ : 0 ≤ t₀) (hh : 0 ≤ h) (x₀ p₀ : State3) {u : ℝ → ℝ × ℝ} {η : ℝ → ℝ}
    (hu : IsAdmissibleControl p u) (hη : IsAdmissibleDisturb p η) :
    |⟪p₀, wteClampedTraj p hR t₀ (t₀ + h) x₀ u η (t₀ + h) - x₀⟫_ℝ -
        ∫ τ in t₀..(t₀ + h), ⟪p₀, wteClampedField p hR x₀ (η τ) (u τ)⟫_ℝ| ≤
      ‖p₀‖ * (wteClampedLipConst p R : ℝ) * wteClampedBound p R * h ^ 2 := by
  let z := wteClampedTraj p hR t₀ (t₀ + h) x₀ u η
  have ht₁ : t₀ ≤ t₀ + h := by linarith
  have hz_cont := continuousOn_wteClampedTraj p hR ht₀ ht₁ x₀ hu hη
  have hmeas_u := ((isAdmissibleControl_iff p u).mp hu).1
  have hmeas_η := ((isAdmissibleDisturb_iff p η).mp hη).1
  have hu_mem : ∀ τ ∈ Icc t₀ (t₀ + h), u τ ∈ controlBox p := fun τ hτ ↦
    ((isAdmissibleControl_iff p u).mp hu).2 τ (ht₀.trans hτ.1)
  have hη_mem : ∀ τ ∈ Icc t₀ (t₀ + h), η τ ∈ disturbBox p := fun τ hτ ↦
    ((isAdmissibleDisturb_iff p η).mp hη).2 τ (ht₀.trans hτ.1)
  have hint_z_Icc : IntegrableOn (fun τ ↦ wteClampedField p hR (z τ) (η τ) (u τ))
      (Icc t₀ (t₀ + h)) := by
    refine (integrableOn_const (hs := measure_Icc_lt_top.ne) (C := wteClampedBound p R)).mono'
      ((continuous_wteClampedField p hR).comp_aestronglyMeasurable
        ((hz_cont.aestronglyMeasurable measurableSet_Icc).prodMk
          (hmeas_η.aestronglyMeasurable.restrict.prodMk
            hmeas_u.aestronglyMeasurable.restrict))) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with τ hτ
    exact norm_wteClampedField_le p hR (z τ) (hη_mem τ hτ) (hu_mem τ hτ)
  have hint_z : IntervalIntegrable (fun τ ↦ wteClampedField p hR (z τ) (η τ) (u τ))
      volume t₀ (t₀ + h) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le ht₁).mpr hint_z_Icc
  have hint_x := integrable_frozen_inner p hR ht₀ hh x₀ p₀ hu hη
  have hpic : z (t₀ + h) - x₀ =
      ∫ τ in t₀..(t₀ + h), wteClampedField p hR (z τ) (η τ) (u τ) := by
    have hp := wteClampedTraj_eq_picard p hR ht₀ ht₁ x₀ hu hη (t₀ + h) (right_mem_Icc.mpr ht₁)
    rw [ODE.picard_apply] at hp
    change z (t₀ + h) = x₀ + ∫ τ in t₀..(t₀ + h), wteClampedField p hR (z τ) (η τ) (u τ) at hp
    rw [hp, add_sub_cancel_left]
  have hcomm : ⟪p₀, z (t₀ + h) - x₀⟫_ℝ =
      ∫ τ in t₀..(t₀ + h), ⟪p₀, wteClampedField p hR (z τ) (η τ) (u τ)⟫_ℝ := by
    rw [hpic]
    exact ((innerSL ℝ p₀).intervalIntegral_comp_comm hint_z).symm
  have hint_pz : IntervalIntegrable (fun τ ↦ ⟪p₀, wteClampedField p hR (z τ) (η τ) (u τ)⟫_ℝ)
      volume t₀ (t₀ + h) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le ht₁).mpr
      ((innerSL ℝ p₀).integrable_comp hint_z_Icc)
  rw [hcomm, ← intervalIntegral.integral_sub hint_pz hint_x, ← Real.norm_eq_abs]
  set C := ‖p₀‖ * (wteClampedLipConst p R : ℝ) * wteClampedBound p R * h
  refine (intervalIntegral.norm_integral_le_of_norm_le ht₁ (g := fun _ ↦ C) ?_
    intervalIntegrable_const).trans_eq ?_
  · filter_upwards with τ hτ
    have hτ_mem : τ ∈ Icc t₀ (t₀ + h) := ⟨hτ.1.le, hτ.2⟩
    have hz_diff : ‖z τ - x₀‖ ≤ wteClampedBound p R * h := by
      have ht_lip := norm_wteClampedTraj_time_sub_le p hR ht₀ ht₁ x₀ hu hη τ hτ_mem
        t₀ (left_mem_Icc.mpr ht₁)
      rw [wteClampedTraj_self, abs_of_nonneg (sub_nonneg.mpr hτ_mem.1)] at ht_lip
      exact ht_lip.trans
        (mul_le_mul_of_nonneg_left (by linarith [hτ_mem.2]) (wteClampedBound_nonneg p R))
    have hf_lip : ‖wteClampedField p hR (z τ) (η τ) (u τ) -
        wteClampedField p hR x₀ (η τ) (u τ)‖ ≤
        (wteClampedLipConst p R : ℝ) * (wteClampedBound p R * h) := by
      have hd := (lipschitzWith_wteClampedField p hR (η τ) (hu_mem τ hτ_mem)).dist_le_mul (z τ) x₀
      rw [dist_eq_norm, dist_eq_norm] at hd
      exact hd.trans (mul_le_mul_of_nonneg_left hz_diff (wteClampedLipConst p R).2)
    rw [Real.norm_eq_abs, ← inner_sub_right]
    exact (abs_real_inner_le_norm p₀ _).trans
      ((mul_le_mul_of_nonneg_left hf_lip (norm_nonneg p₀)).trans_eq (by dsimp only [C]; ring))
  · rw [intervalIntegral.integral_const, add_sub_cancel_left, smul_eq_mul]
    dsimp only [C]; ring

private lemma bddBelow_inner_controlBox (p : WteParams) {R : ℝ} (hR : 0 ≤ R)
    (x₀ p₀ : State3) {η₀ : ℝ} (hη₀ : η₀ ∈ disturbBox p) :
    BddBelow ((fun u₀ ↦ ⟪p₀, wteClampedField p hR x₀ η₀ u₀⟫_ℝ) '' controlBox p) := by
  refine ⟨-(‖p₀‖ * wteClampedBound p R), ?_⟩
  rintro _ ⟨u₀, hu₀, rfl⟩
  exact (abs_le.mp ((abs_real_inner_le_norm p₀ _).trans
    (mul_le_mul_of_nonneg_left (norm_wteClampedField_le p hR x₀ hη₀ hu₀) (norm_nonneg p₀)))).1

private lemma bddAbove_inner_disturbBox (p : WteParams) {R : ℝ} (hR : 0 ≤ R)
    (x₀ p₀ : State3) {u₀ : ℝ × ℝ} (hu₀ : u₀ ∈ controlBox p) :
    BddAbove ((fun η₀ ↦ ⟪p₀, wteClampedField p hR x₀ η₀ u₀⟫_ℝ) '' disturbBox p) := by
  refine ⟨‖p₀‖ * wteClampedBound p R, ?_⟩
  rintro _ ⟨η₀, hη₀, rfl⟩
  exact (abs_le.mp ((abs_real_inner_le_norm p₀ _).trans
    (mul_le_mul_of_nonneg_left (norm_wteClampedField_le p hR x₀ hη₀ hu₀) (norm_nonneg p₀)))).2

private lemma lip_sq_step_le {K ε₀ h : ℝ} (hK : 0 ≤ K) (hh : 0 ≤ h)
    (hle : h ≤ ε₀ / (K + 1)) : K * h ^ 2 ≤ ε₀ * h := by
  have hKh : K * h ≤ ε₀ := by
    calc K * h ≤ (K + 1) * h := by nlinarith
      _ ≤ (K + 1) * (ε₀ / (K + 1)) := mul_le_mul_of_nonneg_left hle (by positivity)
      _ = ε₀ := mul_div_cancel₀ ε₀ (by positivity)
  calc K * h ^ 2 = (K * h) * h := by ring
    _ ≤ ε₀ * h := mul_le_mul_of_nonneg_right hKh hh

private lemma norm_wteClampedTraj_step_sub_le (p : WteParams) {R t₀ h : ℝ} (hR : 0 ≤ R)
    (ht₀ : 0 ≤ t₀) (hh : 0 < h) (x₀ : State3) {u : ℝ → ℝ × ℝ} {η : ℝ → ℝ}
    (hu : IsAdmissibleControl p u) (hη : IsAdmissibleDisturb p η) :
    ‖wteClampedTraj p hR t₀ (t₀ + h) x₀ u η (t₀ + h) - x₀‖ ≤ wteClampedBound p R * h := by
  have hlip := norm_wteClampedTraj_time_sub_le p hR ht₀ (by linarith) x₀ hu hη
    (t₀ + h) (right_mem_Icc.mpr (by linarith)) t₀ (left_mem_Icc.mpr (by linarith))
  simpa only [wteClampedTraj_self, add_sub_cancel_left, abs_of_pos hh] using hlip

/-- For `0 ≤ R`, `0 ≤ M`, and `0 ≤ T`, `nonAnticipativeClampedValue p hR hM T` is a viscosity
supersolution of the backward obstacle Hamilton–Jacobi–Isaacs equation on `[0, T) ×ˢ Set.univ`. -/
theorem isObstacleHJSupersolution_nonAnticipativeClampedValue (p : WteParams) {R M : ℝ}
    (hR : 0 ≤ R) (hM : 0 ≤ M) {T : ℝ} (hT : 0 ≤ T) :
    IsObstacleHJSupersolution (wteClampedHamiltonian p hR) (gDClamped p hM) T Set.univ
      (nonAnticipativeClampedValue p hR hM T) := by
  rw [isObstacleHJSupersolution_iff]
  intro t₀ x₀ φ hφ ht
  rcases hT.eq_or_lt with rfl | _
  · rw [TauCeti.PDE.touchesEvoFromBelowOn_iff, Ico_self] at ht; exact False.elim ht.1
  obtain ⟨ht₀, _, hVφ, hbelow⟩ := TauCeti.PDE.touchesEvoFromBelowOn_iff.mp ht
  refine le_min ?_ (sub_nonneg.mpr (gDClamped_le_nonAnticipativeClampedValue p hR hM ht₀.2.le x₀))
  suffices hgoal : deriv (fun t ↦ φ t x₀) t₀ +
      wteClampedHamiltonian p hR x₀ (gradient (φ t₀) x₀) ≤ 0 by linarith
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  rw [zero_add]
  set p₀ := gradient (φ t₀) x₀
  set B := wteClampedBound p R
  have hB_nn : 0 ≤ B := wteClampedBound_nonneg p R
  have hH_lt : wteClampedHamiltonian p hR x₀ p₀ - ε / 4 <
      sSup ((fun η₀ ↦ sInf ((fun u₀ ↦ ⟪p₀, wteClampedField p hR x₀ η₀ u₀⟫_ℝ) '' controlBox p)) ''
        disturbBox p) := by rw [← wteClampedHamiltonian_eq_upper p hR x₀ p₀]; linarith
  obtain ⟨_, ⟨η₀, hη₀, rfl⟩, hη₀_inf⟩ :=
    exists_lt_of_lt_csSup ((nonempty_disturbBox p).image _) hH_lt
  have hη₀_pt : ∀ u₀ ∈ controlBox p,
      wteClampedHamiltonian p hR x₀ p₀ - ε / 4 ≤ ⟪p₀, wteClampedField p hR x₀ η₀ u₀⟫_ℝ :=
    fun u₀ hu₀ ↦ hη₀_inf.le.trans (csInf_le (bddBelow_inner_controlBox p hR x₀ p₀ hη₀)
      ⟨u₀, hu₀, rfl⟩)
  let ηc : ℝ → ℝ := fun _ ↦ η₀
  have hηc : IsAdmissibleDisturb p ηc := isAdmissibleDisturb_const p hη₀
  obtain ⟨δ₁, hδ₁, htouch⟩ := exists_step_nhdsWithin_Ico ht₀ hB_nn hbelow
  obtain ⟨δ₂, hδ₂, htaylor⟩ := taylor_test_bound hφ hB_nn (div_pos hε four_pos)
  set K_lip := ‖p₀‖ * (wteClampedLipConst p R : ℝ) * B
  have hK_nn : 0 ≤ K_lip := by have := (wteClampedLipConst p R).2; positivity
  set δ₃ := (ε / 4) / (K_lip + 1)
  have hδ₃ : 0 < δ₃ := div_pos (div_pos hε four_pos) (by positivity)
  set h := min (min δ₁ δ₂) δ₃ / 2
  have hh_pos : 0 < h := half_pos (lt_min (lt_min hδ₁ hδ₂) hδ₃)
  have hh_lt_comb : h < min (min δ₁ δ₂) δ₃ := half_lt_self (lt_min (lt_min hδ₁ hδ₂) hδ₃)
  have hh₁ : h < δ₁ := hh_lt_comb.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hh₂ : h < δ₂ := hh_lt_comb.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hh₃ : h < δ₃ := hh_lt_comb.trans_le (min_le_right _ _)
  have hh_T : t₀ + h ≤ T := (htouch hh_pos hh₁).1.le
  have hdpp_lt : nonAnticipativeClampedValue p hR hM T t₀ x₀ < φ t₀ x₀ + (ε / 4) * h := by
    rw [hVφ]; linarith [mul_pos (div_pos hε four_pos) hh_pos]
  rw [nonAnticipativeClampedValue_dpp p hR hM ht₀.1 (by linarith) hh_T x₀] at hdpp_lt
  obtain ⟨_, ⟨β, _, rfl⟩, hβ_lt⟩ :=
    exists_lt_of_csInf_lt ((univ_nonempty_strategy' p t₀ (t₀ + h)).image _) hdpp_lt
  have hpay_lt : max (nonAnticipativeClampedValue p hR hM T (t₀ + h)
      (wteClampedTraj p hR t₀ (t₀ + h) x₀ (β ηc) ηc (t₀ + h)))
      (trajClampedMaxConstraintCost p hM t₀ (t₀ + h)
        (wteClampedTraj p hR t₀ (t₀ + h) x₀ (β ηc) ηc)) < φ t₀ x₀ + (ε / 4) * h :=
    (le_csSup (bddAbove_dppPayoff_disturb p hR hM T t₀ (t₀ + h) x₀ β) ⟨ηc, hηc, rfl⟩).trans_lt
      hβ_lt
  let u := β ηc
  have hu : IsAdmissibleControl p u := β.admissible ηc hηc
  set z₁ := wteClampedTraj p hR t₀ (t₀ + h) x₀ u ηc (t₀ + h)
  have hz₁_norm : ‖z₁ - x₀‖ ≤ B * h :=
    norm_wteClampedTraj_step_sub_le p hR ht₀.1 hh_pos x₀ hu hηc
  have hφ_le_V : φ (t₀ + h) z₁ ≤ nonAnticipativeClampedValue p hR hM T (t₀ + h) z₁ :=
    (htouch hh_pos hh₁).2 hz₁_norm
  have hV_lt : nonAnticipativeClampedValue p hR hM T (t₀ + h) z₁ < φ t₀ x₀ + (ε / 4) * h :=
    (le_max_left _ _).trans_lt hpay_lt
  have htay := (abs_le.mp (htaylor hh_pos hh₂ hz₁_norm)).1
  have hdrift := (abs_le.mp (inner_traj_sub_frozen_le p hR ht₀.1 hh_pos.le x₀ p₀ hu hηc)).1
  have hK_err := lip_sq_step_le hK_nn hh_pos.le hh₃.le
  have hint_ge : h * (wteClampedHamiltonian p hR x₀ p₀ - ε / 4) ≤
      ∫ τ in t₀..(t₀ + h), ⟪p₀, wteClampedField p hR x₀ (ηc τ) (u τ)⟫_ℝ := by
    have hconst : h * (wteClampedHamiltonian p hR x₀ p₀ - ε / 4) =
        ∫ _ in t₀..(t₀ + h), (wteClampedHamiltonian p hR x₀ p₀ - ε / 4) := by
      rw [intervalIntegral.integral_const, add_sub_cancel_left, smul_eq_mul]
    rw [hconst]
    exact intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const
      (integrable_frozen_inner p hR ht₀.1 hh_pos.le x₀ p₀ hu hηc) fun τ hτ ↦
        hη₀_pt (u τ) (((isAdmissibleControl_iff p u).mp hu).2 τ (ht₀.1.trans hτ.1))
  have hcomb : h * (deriv (fun t ↦ φ t x₀) t₀ + wteClampedHamiltonian p hR x₀ p₀ - ε) < 0 := by
    linarith
  by_contra hgt
  push Not at hgt
  exact absurd (mul_pos hh_pos (sub_pos.mpr hgt)) hcomb.not_gt

/-- For `0 ≤ R`, `0 ≤ M`, and `0 ≤ T`, `nonAnticipativeClampedValue p hR hM T` is a viscosity
subsolution of the backward obstacle Hamilton–Jacobi–Isaacs equation on `[0, T) ×ˢ Set.univ`. -/
theorem isObstacleHJSubsolution_nonAnticipativeClampedValue (p : WteParams) {R M : ℝ}
    (hR : 0 ≤ R) (hM : 0 ≤ M) {T : ℝ} (hT : 0 ≤ T) :
    IsObstacleHJSubsolution (wteClampedHamiltonian p hR) (gDClamped p hM) T Set.univ
      (nonAnticipativeClampedValue p hR hM T) := by
  rw [isObstacleHJSubsolution_iff]
  intro t₀ x₀ φ hφ ht
  rcases hT.eq_or_lt with rfl | _
  · rw [TauCeti.PDE.touchesEvoFromAboveOn_iff, Ico_self] at ht; exact False.elim ht.1
  obtain ⟨ht₀, _, hVφ, habove⟩ := TauCeti.PDE.touchesEvoFromAboveOn_iff.mp ht
  rcases le_or_gt (nonAnticipativeClampedValue p hR hM T t₀ x₀) (gDClamped p hM x₀) with hle | hgt
  · exact (min_le_right _ _).trans (sub_nonpos.mpr hle)
  refine (min_le_left _ _).trans ?_
  suffices hgoal : 0 ≤ deriv (fun t ↦ φ t x₀) t₀ +
      wteClampedHamiltonian p hR x₀ (gradient (φ t₀) x₀) by linarith
  have hneg_le : -(deriv (fun t ↦ φ t x₀) t₀ +
      wteClampedHamiltonian p hR x₀ (gradient (φ t₀) x₀)) ≤ 0 := by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    rw [zero_add]
    set p₀ := gradient (φ t₀) x₀
    set B := wteClampedBound p R
    have hB_pos : 0 < B := wteClampedBound_pos p R
    have hB_nn : 0 ≤ B := hB_pos.le
    set gap := nonAnticipativeClampedValue p hR hM T t₀ x₀ - gDClamped p hM x₀
    have hgap : 0 < gap := sub_pos.mpr hgt
    have hH_lt : wteClampedHamiltonian p hR x₀ p₀ <
        wteClampedHamiltonian p hR x₀ p₀ + ε / 4 := by linarith
    rw [wteClampedHamiltonian_def] at hH_lt
    obtain ⟨_, ⟨u₀, hu₀, rfl⟩, hu₀_sup⟩ :=
      exists_lt_of_csInf_lt ((nonempty_controlBox p).image _) hH_lt
    rw [← wteClampedHamiltonian_def] at hu₀_sup
    have hu₀_pt : ∀ η₀ ∈ disturbBox p,
        ⟪p₀, wteClampedField p hR x₀ η₀ u₀⟫_ℝ ≤ wteClampedHamiltonian p hR x₀ p₀ + ε / 4 :=
      fun η₀ hη₀ ↦ (le_csSup (bddAbove_inner_disturbBox p hR x₀ p₀ hu₀) ⟨η₀, hη₀, rfl⟩).trans
        hu₀_sup.le
    let uc : ℝ → ℝ × ℝ := fun _ ↦ u₀
    have huc : IsAdmissibleControl p uc := isAdmissibleControl_const p hu₀
    obtain ⟨δ₁, hδ₁, htouch⟩ := exists_step_nhdsWithin_Ico ht₀ hB_nn habove
    obtain ⟨δ₂, hδ₂, htaylor⟩ := taylor_test_bound hφ hB_nn (div_pos hε four_pos)
    set K_lip := ‖p₀‖ * (wteClampedLipConst p R : ℝ) * B
    have hK_nn : 0 ≤ K_lip := by have := (wteClampedLipConst p R).2; positivity
    set δ₃ := (ε / 4) / (K_lip + 1)
    have hδ₃ : 0 < δ₃ := div_pos (div_pos hε four_pos) (by positivity)
    set δ₄ := (gap / 2) / B
    have hδ₄ : 0 < δ₄ := div_pos (half_pos hgap) hB_pos
    set h := min (min δ₁ δ₂) (min δ₃ δ₄) / 2
    have hh_pos : 0 < h := half_pos (lt_min (lt_min hδ₁ hδ₂) (lt_min hδ₃ hδ₄))
    have hh_lt_comb : h < min (min δ₁ δ₂) (min δ₃ δ₄) :=
      half_lt_self (lt_min (lt_min hδ₁ hδ₂) (lt_min hδ₃ hδ₄))
    have hh₁ : h < δ₁ := hh_lt_comb.trans_le ((min_le_left _ _).trans (min_le_left _ _))
    have hh₂ : h < δ₂ := hh_lt_comb.trans_le ((min_le_left _ _).trans (min_le_right _ _))
    have hh₃ : h < δ₃ := hh_lt_comb.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    have hh₄ : h < δ₄ := hh_lt_comb.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    have hh_T : t₀ + h ≤ T := (htouch hh_pos hh₁).1.le
    have hBh_gap : B * h < gap / 2 :=
      (mul_lt_mul_of_pos_left hh₄ hB_pos).trans_eq (mul_div_cancel₀ (gap / 2) hB_pos.ne')
    let β₀ := NonAnticipativeStrategy.const p t₀ (t₀ + h) huc
    have hdpp_le : nonAnticipativeClampedValue p hR hM T t₀ x₀ ≤
        sSup ((fun η ↦ max (nonAnticipativeClampedValue p hR hM T (t₀ + h)
            (wteClampedTraj p hR t₀ (t₀ + h) x₀ (β₀ η) η (t₀ + h)))
          (trajClampedMaxConstraintCost p hM t₀ (t₀ + h)
            (wteClampedTraj p hR t₀ (t₀ + h) x₀ (β₀ η) η))) ''
          {η | IsAdmissibleDisturb p η}) := by
      rw [nonAnticipativeClampedValue_dpp p hR hM ht₀.1 (by linarith) hh_T x₀]
      exact csInf_le (bddBelow_sup_dppPayoff_strategy p hR hM T t₀ (t₀ + h) x₀)
        ⟨β₀, mem_univ _, rfl⟩
    set θ := min (gap / 4) ((ε / 4) * h)
    have hθ_pos : 0 < θ := lt_min (by linarith) (mul_pos (div_pos hε four_pos) hh_pos)
    obtain ⟨_, ⟨η, hη, rfl⟩, hη_gt⟩ :=
      exists_lt_of_lt_csSup ((nonempty_admissibleDisturb' p).image _)
        ((sub_lt_self _ hθ_pos).trans_le hdpp_le)
    simp only [β₀, NonAnticipativeStrategy.const_apply] at hη_gt
    set z := wteClampedTraj p hR t₀ (t₀ + h) x₀ uc η
    have hobs_le : trajClampedMaxConstraintCost p hM t₀ (t₀ + h) z ≤
        nonAnticipativeClampedValue p hR hM T t₀ x₀ - gap / 2 := by
      refine trajClampedMaxConstraintCost_le p hM (by linarith) fun s hs ↦ ?_
      have hzs : ‖z s - x₀‖ ≤ B * h := by
        have ht_lip := norm_wteClampedTraj_time_sub_le p hR ht₀.1 (by linarith) x₀ huc hη s hs
          t₀ (left_mem_Icc.mpr (by linarith))
        rw [wteClampedTraj_self, abs_of_nonneg (sub_nonneg.mpr hs.1)] at ht_lip
        exact ht_lip.trans (mul_le_mul_of_nonneg_left (by linarith [hs.2]) hB_nn)
      have hg_lip := (abs_le.mp (abs_gDClamped_sub_le p hM (z s) x₀)).2
      dsimp only [gap] at hBh_gap ⊢; linarith
    have hV_gt : nonAnticipativeClampedValue p hR hM T t₀ x₀ - (ε / 4) * h <
        nonAnticipativeClampedValue p hR hM T (t₀ + h) (z (t₀ + h)) := by
      rcases lt_max_iff.mp hη_gt with h1 | h2
      · exact (sub_le_sub_left (min_le_right _ _) _).trans_lt h1
      · exfalso; linarith [min_le_left (gap / 4) ((ε / 4) * h)]
    have hz₁_norm : ‖z (t₀ + h) - x₀‖ ≤ B * h :=
      norm_wteClampedTraj_step_sub_le p hR ht₀.1 hh_pos x₀ huc hη
    have hV_le_φ : nonAnticipativeClampedValue p hR hM T (t₀ + h) (z (t₀ + h)) ≤
        φ (t₀ + h) (z (t₀ + h)) := (htouch hh_pos hh₁).2 hz₁_norm
    have htay := (abs_le.mp (htaylor hh_pos hh₂ hz₁_norm)).2
    have hdrift := (abs_le.mp (inner_traj_sub_frozen_le p hR ht₀.1 hh_pos.le x₀ p₀ huc hη)).2
    have hK_err := lip_sq_step_le hK_nn hh_pos.le hh₃.le
    have hint_le : ∫ τ in t₀..(t₀ + h), ⟪p₀, wteClampedField p hR x₀ (η τ) (uc τ)⟫_ℝ ≤
        h * (wteClampedHamiltonian p hR x₀ p₀ + ε / 4) := by
      have hconst : h * (wteClampedHamiltonian p hR x₀ p₀ + ε / 4) =
          ∫ _ in t₀..(t₀ + h), (wteClampedHamiltonian p hR x₀ p₀ + ε / 4) := by
        rw [intervalIntegral.integral_const, add_sub_cancel_left, smul_eq_mul]
      rw [hconst]
      exact intervalIntegral.integral_mono_on (by linarith)
        (integrable_frozen_inner p hR ht₀.1 hh_pos.le x₀ p₀ huc hη) intervalIntegrable_const
        fun τ hτ ↦ hu₀_pt (η τ) (((isAdmissibleDisturb_iff p η).mp hη).2 τ (ht₀.1.trans hτ.1))
    have hcomb : 0 < h * (deriv (fun t ↦ φ t x₀) t₀ + wteClampedHamiltonian p hR x₀ p₀ + ε) := by
      linarith
    by_contra hlt_ε
    push Not at hlt_ε
    exact absurd (mul_neg_of_pos_of_neg hh_pos (by linarith)) hcomb.not_gt
  linarith

/-- For `0 ≤ R`, `0 ≤ M`, and `0 ≤ T`, `nonAnticipativeClampedValue p hR hM T` is a viscosity
solution of the backward obstacle Hamilton–Jacobi–Isaacs equation on `[0, T) ×ˢ Set.univ`. -/
theorem isObstacleHJSolution_nonAnticipativeClampedValue (p : WteParams) {R M : ℝ}
    (hR : 0 ≤ R) (hM : 0 ≤ M) {T : ℝ} (hT : 0 ≤ T) :
    IsObstacleHJSolution (wteClampedHamiltonian p hR) (gDClamped p hM) T Set.univ
      (nonAnticipativeClampedValue p hR hM T) :=
  isObstacleHJSolution_iff.mpr
    ⟨isObstacleHJSubsolution_nonAnticipativeClampedValue p hR hM hT,
     isObstacleHJSupersolution_nonAnticipativeClampedValue p hR hM hT⟩

/-- **Global obstacle Hamilton–Jacobi–Isaacs existence and uniqueness characterization** for
`nonAnticipativeClampedValue`: for `0 ≤ R`, `0 ≤ M`, and `0 < T`,
`nonAnticipativeClampedValue p hR hM T` is the unique bounded, uniformly continuous viscosity
solution of the backward obstacle Hamilton–Jacobi–Isaacs PDE on `[0, T) ×ˢ Set.univ` with terminal
datum `max (gQClamped p hM y) (gDClamped p hM y)`. -/
theorem wte_hjb_characterization (p : WteParams) {R M T : ℝ}
    (hR : 0 ≤ R) (hM : 0 ≤ M) (hT : 0 < T) :
    ((∃ B_V, ∀ t ∈ Icc 0 T, ∀ y, |nonAnticipativeClampedValue p hR hM T t y| ≤ B_V) ∧
      UniformContinuousOn (Function.uncurry (nonAnticipativeClampedValue p hR hM T))
        (Icc 0 T ×ˢ Set.univ) ∧
      IsObstacleHJSolution (wteClampedHamiltonian p hR) (gDClamped p hM) T Set.univ
        (nonAnticipativeClampedValue p hR hM T) ∧
      ∀ y, nonAnticipativeClampedValue p hR hM T T y =
        max (gQClamped p hM y) (gDClamped p hM y)) ∧
    ∀ v : ℝ → State3 → ℝ,
      (∃ B_v, ∀ t ∈ Icc 0 T, ∀ y, |v t y| ≤ B_v) →
      UniformContinuousOn (Function.uncurry v) (Icc 0 T ×ˢ Set.univ) →
      IsObstacleHJSolution (wteClampedHamiltonian p hR) (gDClamped p hM) T Set.univ v →
      (∀ y, v T y = max (gQClamped p hM y) (gDClamped p hM y)) →
      ∀ t ∈ Icc 0 T, ∀ y, v t y = nonAnticipativeClampedValue p hR hM T t y := by
  have hbdd : ∃ B_V, ∀ t ∈ Icc 0 T, ∀ y, |nonAnticipativeClampedValue p hR hM T t y| ≤ B_V :=
    ⟨M, fun t _ y ↦ abs_nonAnticipativeClampedValue_le p hR hM T t y⟩
  have huc := uniformContinuousOn_nonAnticipativeClampedValue p hR hM hT.le
  have hsol := isObstacleHJSolution_nonAnticipativeClampedValue p hR hM hT.le
  have hterm : ∀ y, nonAnticipativeClampedValue p hR hM T T y =
      max (gQClamped p hM y) (gDClamped p hM y) := fun y ↦ by
    rw [nonAnticipativeClampedValue_self, max_eq_left (gDClamped_le_gQClamped p hM y)]
  refine ⟨⟨hbdd, huc, hsol, hterm⟩, fun v hv_bdd hv_uc hv_sol hv_term ↦ ?_⟩
  refine eqOn_of_isObstacleHJSolution hT (lipschitzWith_one_gDClamped p hM).uniformContinuous
    ⟨wteClampedBound p R, wteClampedBound_nonneg p R,
      fun x q₁ q₂ ↦ wteClampedHamiltonian_lipschitz_cov p hR x q₁ q₂⟩
    ⟨(wteClampedLipConst p R : ℝ), (wteClampedLipConst p R).2, fun x y q ↦
      (wteClampedHamiltonian_lipschitz_state p hR x y q).trans
        (mul_le_mul_of_nonneg_left (by linarith)
          (mul_nonneg (wteClampedLipConst p R).2 (norm_nonneg _)))⟩
    hv_bdd hv_uc hv_sol hbdd huc hsol (fun y ↦ (hv_term y).trans (hterm y).symm)

end ViscosityPDE

/-! ### 4. Feasible-Domain Coincidence, Interior Unclamped Solution, and Baseline Witness -/

section DomainCoincidenceAndWitness

private lemma norm_le_wteDomainTrajBound_of_mem_feasibleDomain (p : WteParams) {T : ℝ}
    (hT : 0 ≤ T) {z : State3} (hz : z ∈ feasibleDomain p) :
    ‖z‖ ≤ wteDomainTrajBound p T := by
  have hu₀ := isAdmissibleControl_const p (zero_mem_controlBox p)
  have hη₀ := isAdmissibleDisturb_const p (etaMin_mem_disturbBox p)
  simpa only [wteTraj_self] using
    norm_wteTraj_le_domain p le_rfl hT hz hu₀ hη₀ 0 (left_mem_Icc.mpr hT)

/-- **Exact coincidence on `feasibleDomain p`**: for `0 ≤ R`, `0 ≤ M`, `0 ≤ T`,
`wteDomainTrajBound p T ≤ R`, and `wteDomainDistBound p T ≤ M`, `nonAnticipativeValue` agrees with
`nonAnticipativeClampedValue` on `Set.Icc 0 T ×ˢ feasibleDomain p` and satisfies terminal condition
`max (gQ p y) (gD p y)`, while `wteClampedHamiltonian` and `gDClamped` agree with `wteHamiltonian`
and `gD` on `feasibleDomain p`. -/
theorem wte_hjb_domain_coincidence (p : WteParams) {R M T : ℝ}
    (hR : 0 ≤ R) (hM : 0 ≤ M) (hT : 0 ≤ T)
    (hR_bd : wteDomainTrajBound p T ≤ R) (hM_bd : wteDomainDistBound p T ≤ M) :
    (∀ t ∈ Icc 0 T, ∀ y ∈ feasibleDomain p,
        nonAnticipativeValue p T t y = nonAnticipativeClampedValue p hR hM T t y) ∧
      (∀ y ∈ feasibleDomain p, nonAnticipativeValue p T T y = max (gQ p y) (gD p y)) ∧
      (∀ z ∈ feasibleDomain p, ∀ q : State3,
        wteClampedHamiltonian p hR z q = wteHamiltonian p z q) ∧
      (∀ z ∈ feasibleDomain p, gDClamped p hM z = gD p z) := by
  refine ⟨fun t ht y hy ↦ (nonAnticipativeClampedValue_eq_nonAnticipativeValue p hR hM
      ht.1 ht.2 hy hR_bd hM_bd).symm,
    fun y _ ↦ by rw [nonAnticipativeValue_self, max_eq_left (gD_le_gQ p y)],
    fun z hz q ↦ ?_, fun z hz ↦ ?_⟩
  · have hnorm : ‖z‖ ≤ R :=
      (norm_le_wteDomainTrajBound_of_mem_feasibleDomain p hT hz).trans hR_bd
    rw [wteClampedHamiltonian_eq_wteHamiltonian_clampBox3, clampBox3_eq_self_of_norm_le hR hnorm]
  · have hnorm := norm_le_wteDomainTrajBound_of_mem_feasibleDomain p hT hz
    have hg_abs : |gD p z| ≤ M :=
      ((abs_gD_le_of_norm_le p hnorm).trans
        (by rw [wteDomainDistBound_def]; exact add_le_add (le_max_left _ _) le_rfl)).trans hM_bd
    exact gDClamped_eq_gD_of_abs_le p hM hg_abs

private lemma openBox_subset_interior_feasibleDomain (p : WteParams) :
    {z : State3 | (0 < z 0 ∧ z 0 < p.xMax) ∧ (0 < z 1 ∧ z 1 < p.KMax) ∧
      (0 < z 2 ∧ z 2 < p.EMax)} ⊆ interior (feasibleDomain p) := by
  refine interior_maximal (fun z hz ↦ (mem_feasibleDomain_iff p z).mpr
    ⟨⟨hz.1.1.le, hz.1.2.le⟩, ⟨hz.2.1.1.le, hz.2.1.2.le⟩, ⟨hz.2.2.1.le, hz.2.2.2.le⟩⟩) ?_
  have h0 : IsOpen {z : State3 | 0 < z 0 ∧ z 0 < p.xMax} :=
    isOpen_Ioo.preimage (PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 0)
  have h1 : IsOpen {z : State3 | 0 < z 1 ∧ z 1 < p.KMax} :=
    isOpen_Ioo.preimage (PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 1)
  have h2 : IsOpen {z : State3 | 0 < z 2 ∧ z 2 < p.EMax} :=
    isOpen_Ioo.preimage (PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 2)
  exact h0.inter (h1.inter h2)

/-- Nonemptiness of `interior (feasibleDomain p)` for every `p : WteParams`. -/
theorem nonempty_interior_feasibleDomain (p : WteParams) :
    (interior (feasibleDomain p)).Nonempty := by
  refine ⟨mkState3 (p.xMax / 2) (p.KMax / 2) (p.EMax / 2),
    openBox_subset_interior_feasibleDomain p ?_⟩
  have hx := p.xMax_pos; have hK := p.KMax_pos; have hE := p.EMax_pos
  simp only [Set.mem_ofPred_eq, mkState3_zero, mkState3_one, mkState3_two]
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

/-- **Unclamped interior viscosity PDE theorem**: for `0 ≤ T`, `nonAnticipativeValue p T` is a
viscosity solution of the unclamped backward obstacle Hamilton–Jacobi–Isaacs equation with
Hamiltonian `wteHamiltonian p` and obstacle `gD p` on `[0, T) ×ˢ interior (feasibleDomain p)`. -/
theorem isObstacleHJSolution_nonAnticipativeValue_interior (p : WteParams) {T : ℝ}
    (hT : 0 ≤ T) :
    IsObstacleHJSolution (wteHamiltonian p) (gD p) T (interior (feasibleDomain p))
      (nonAnticipativeValue p T) := by
  have hR := wteDomainTrajBound_nonneg p T
  have hM := wteDomainDistBound_nonneg p T
  obtain ⟨hV, _, hH, hg⟩ := wte_hjb_domain_coincidence p hR hM hT le_rfl le_rfl
  exact ((isObstacleHJSolution_nonAnticipativeClampedValue p hR hM hT).mono
    isOpen_interior (subset_univ _)).congr
    (fun z hz q ↦ hH z (interior_subset hz) q)
    (fun z hz ↦ hg z (interior_subset hz))
    (fun t ht z hz ↦ (hV t (Ico_subset_Icc_self ht) z (interior_subset hz)).symm)

/-- Concrete baseline non-vacuity witness on `table2Params` with horizon `T = 1`, simultaneously
instantiating `wte_hjb_characterization`, `wte_hjb_domain_coincidence`,
`isObstacleHJSolution_nonAnticipativeValue_interior` on a certified interior state `(10, 5, 1)`,
and feasible reachability `nonAnticipativeValue table2Params 1 0 (mkState3 10 5 0) ≤ 0`. -/
theorem table2Params_hjb_witness :
    let hR := wteDomainTrajBound_nonneg table2Params 1
    let hM := wteDomainDistBound_nonneg table2Params 1
    let y₀ := mkState3 10 5 0
    let y_int := mkState3 10 5 1
    IsObstacleHJSolution (wteClampedHamiltonian table2Params hR) (gDClamped table2Params hM) 1
        Set.univ (nonAnticipativeClampedValue table2Params hR hM 1) ∧
      (∀ v : ℝ → State3 → ℝ,
        (∃ B_v, ∀ t ∈ Icc 0 1, ∀ y, |v t y| ≤ B_v) →
        UniformContinuousOn (Function.uncurry v) (Icc 0 1 ×ˢ Set.univ) →
        IsObstacleHJSolution (wteClampedHamiltonian table2Params hR) (gDClamped table2Params hM) 1
          Set.univ v →
        (∀ y, v 1 y = max (gQClamped table2Params hM y) (gDClamped table2Params hM y)) →
        ∀ t ∈ Icc 0 1, ∀ y, v t y = nonAnticipativeClampedValue table2Params hR hM 1 t y) ∧
      (∀ t ∈ Icc 0 1, ∀ y ∈ feasibleDomain table2Params,
        nonAnticipativeValue table2Params 1 t y =
          nonAnticipativeClampedValue table2Params hR hM 1 t y) ∧
      IsObstacleHJSolution (wteHamiltonian table2Params) (gD table2Params) 1
        (interior (feasibleDomain table2Params)) (nonAnticipativeValue table2Params 1) ∧
      y_int ∈ interior (feasibleDomain table2Params) ∧
      y₀ ∈ feasibleDomain table2Params ∧
      nonAnticipativeValue table2Params 1 0 y₀ ≤ 0 := by
  intro hR hM y₀ y_int
  obtain ⟨⟨_, _, hsol, _⟩, huniq⟩ := wte_hjb_characterization table2Params hR hM zero_lt_one
  obtain ⟨hcoinc, _, _, _⟩ :=
    wte_hjb_domain_coincidence table2Params hR hM zero_le_one le_rfl le_rfl
  obtain ⟨hy₀_dom, _, _, _, hy₀_val, _⟩ := table2Params_openLoopBRS_witness
  have hy_int : y_int ∈ interior (feasibleDomain table2Params) := by
    apply openBox_subset_interior_feasibleDomain table2Params
    have hxM : table2Params.xMax = 50 := rfl
    have hKM : table2Params.KMax = 50 := rfl
    have hEM : table2Params.EMax = 50 := rfl
    simp only [Set.mem_ofPred_eq, y_int, mkState3_zero, mkState3_one, mkState3_two, hxM, hKM, hEM]
    norm_num
  exact ⟨hsol, huniq, hcoinc,
    isObstacleHJSolution_nonAnticipativeValue_interior table2Params zero_le_one,
    hy_int, hy₀_dom, hy₀_val⟩

end DomainCoincidenceAndWitness

end

end Papers.arxiv_2510_11396
