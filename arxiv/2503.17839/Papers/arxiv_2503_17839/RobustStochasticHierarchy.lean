module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fernando García-Muñoz, Cristian
   Duran-Mateluna, "Adaptive Robust Optimization Models for DER Planning in Distribution
   Networks under Long- and Short-Term Uncertainties", arXiv:2503.17839 (v1),
   https://arxiv.org/abs/2503.17839. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_17839.RobustStochasticModels

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Conservatism Ordering, Convexity of LP Recourse, and Five-Model Hierarchy

Formalization of the comparative dominance relations, zero-budget deterministic and TSSO
reductions, budget monotonicity, LP recourse convexity, Jensen's inequality, and the complete
adaptive and static conservatism hierarchy (`ARO_LP(0, 0) ≤ ARSO_LP(0) ≤ ARSO_LP(βpl) ≤
ARO_LP(βpl, βpv)` and `ARO_LP(βpl, βpv) ≤ SRO_LP(βpl, βpv)`) for OSP-DER planning in
García-Muñoz and Duran-Mateluna (arXiv:2503.17839v1), together with a non-degenerate benchmark
witness on a two-bus distribution network at positive load and PV budgets (`βpl = 1`, `βpv = 1`).

## Main declarations

- **Dominance, reductions, and monotonicity**: `decomposedLoadSet_mono`,
  `decomposedLoadSet_zero_eq_singleton`, `nomPL_mem_decomposedLoadSet`,
  `nom_mem_decomposedBudgetedSet`, `aroVal_le_sroVal`, `aroLpVal_le_sroLpVal`,
  `aroVal_zero_eq_detOptimalValue`, `aroLpVal_zero_eq_detLpOptimalValue`, `aroVal_mono_budget`,
  `aroLpVal_mono_budget`, `arsoVal_mono_budget`, `arsoLpVal_mono_budget`,
  `arsoVal_le_aroVal_of_scenarios_mem`, `arsoLpVal_le_aroLpVal_of_scenarios_mem`,
  `arsoVal_zero_eq_tssoVal`, `arsoLpVal_zero_eq_tssoVal`, `tssoVal_le_arsoVal_of_nomPL`.
- **LP recourse convexity and conservatism hierarchy**: `feasibleUncertaintyDomain`,
  `feasibleUncertaintyDomain_def`, `mem_feasibleUncertaintyDomain_iff`,
  `convex_feasibleUncertaintyDomain`, `convexOn_lpRecourse`,
  `aroLpRecourse_zero_le_arsoLpRecourse_zero`, `aroLpVal_zero_le_arsoLpVal_zero`,
  `adaptive_lp_hierarchy`, `five_model_lp_hierarchy`, `twoBus_robustStochastic_witness`.

## Source correspondence

Corresponds to Sections 4.3--4.4, Section 5.1, and Sections 6.1--6.3 of
`Article.tex` (`arXiv:2503.17839v1`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2503_17839

/-! ### 1. Dominance, Zero-Budget Reductions, and Budget Monotonicity -/

section ComparativeOrdering
variable {B L : Type*} {T : ℕ} {R S : Type*}

private lemma sInf_image_le_of_subset_le {α : Type*} {S₁ S₂ : Set α} {f₁ f₂ : α → ℝ}
    (hSub : S₂ ⊆ S₁) (hNe₂ : S₂.Nonempty) (hBdd₁ : BddBelow { z : ℝ | ∃ x ∈ S₁, f₁ x = z })
    (hLe : ∀ x ∈ S₂, f₁ x ≤ f₂ x) :
    sInf { z : ℝ | ∃ x ∈ S₁, f₁ x = z } ≤ sInf { z : ℝ | ∃ x ∈ S₂, f₂ x = z } := by
  refine le_csInf (by obtain ⟨x, hx⟩ := hNe₂; exact ⟨f₂ x, x, hx, rfl⟩) ?_
  rintro z ⟨x, hx, rfl⟩; exact (csInf_le hBdd₁ ⟨x, hSub hx, rfl⟩).trans (hLe x hx)

private lemma aro_pv_abs_le {U : ForecastDeviation B T} {βpl βpv : ℝ}
    {u : UncertaintyPoint B T} (hu : u ∈ decomposedBudgetedSet U βpl βpv) (t : Fin T) :
    |u.pv t| ≤ max |U.nomPV t| (U.nomPV t + U.devPV t) := by
  rw [mem_decomposedBudgetedSet_iff, mem_decomposedPvSet_iff] at hu; rw [abs_of_nonneg (hu.2.1 t)]
  exact (by linarith [(abs_le.mp (hu.2.2.1 t)).2] : u.pv t ≤ U.nomPV t + U.devPV t).trans
    (le_max_right _ _)

private lemma aro_recourse_mem_Icc [Fintype B] [Fintype L] [DecidableEq B]
    {G : DistributionGrid B L T R} (U : ForecastDeviation B T) (βpl βpv : ℝ)
    {x : InvestmentPlan B} (hx : IsInvestmentFeasible G x) (w : B → Fin T → ℝ) :
    let pvAbs : Fin T → ℝ := fun t ↦ max |U.nomPV t| (U.nomPV t + U.devPV t)
    let lo := min 0 (∑ i : B, ∑ t : Fin T, pvCapBound G pvAbs (max |G.capMin| |G.capMax|) i t)
    let hi := max 0 (∑ i : B, ∑ t : Fin T, pvCapUpper G pvAbs (max |G.capMin| |G.capMax|) i t)
    (lo ≤ aroRecourse G U βpl βpv x ∧
      ∀ u ∈ decomposedBudgetedSet U βpl βpv, milpRecourse (G.withLoadsAndPv u.pl u.pv) x ≤ hi) ∧
    (lo ≤ aroLpRecourse G U βpl βpv x w ∧
      ∀ u ∈ decomposedBudgetedSet U βpl βpv, lpRecourse (G.withLoadsAndPv u.pl u.pv) x w ≤ hi) := by
  intro pvAbs lo hi
  have hPt : ∀ u ∈ decomposedBudgetedSet U βpl βpv,
      (lo ≤ milpRecourse (G.withLoadsAndPv u.pl u.pv) x ∧
        milpRecourse (G.withLoadsAndPv u.pl u.pv) x ≤ hi) ∧
      (lo ≤ lpRecourse (G.withLoadsAndPv u.pl u.pv) x w ∧
        lpRecourse (G.withLoadsAndPv u.pl u.pv) x w ≤ hi) := fun u hu ↦
    recourse_mem_Icc_of_inv (G' := G.withLoadsAndPv u.pl u.pv) hx w rfl rfl rfl rfl rfl
      (fun t ↦ by rw [DistributionGrid.withLoadsAndPv_pvAvail]; exact aro_pv_abs_le hu t)
  refine ⟨⟨?_, fun u hu ↦ (hPt u hu).1.2⟩, ⟨?_, fun u hu ↦ (hPt u hu).2.2⟩⟩
  · by_cases hNe : (decomposedBudgetedSet U βpl βpv).Nonempty
    · obtain ⟨u₀, hu₀⟩ := hNe; rw [aroRecourse_apply]
      exact (hPt u₀ hu₀).1.1.trans
        (le_csSup ⟨hi, fun _ ⟨u, hu, hEq⟩ ↦ hEq.symm.trans_le (hPt u hu).1.2⟩ ⟨u₀, hu₀, rfl⟩)
    · simp [aroRecourse_apply, Set.not_nonempty_iff_eq_empty.mp hNe, lo]
  · by_cases hNe : (decomposedBudgetedSet U βpl βpv).Nonempty
    · obtain ⟨u₀, hu₀⟩ := hNe; rw [aroLpRecourse_apply]
      exact (hPt u₀ hu₀).2.1.trans
        (le_csSup ⟨hi, fun _ ⟨u, hu, hEq⟩ ↦ hEq.symm.trans_le (hPt u hu).2.2⟩ ⟨u₀, hu₀, rfl⟩)
    · simp [aroLpRecourse_apply, Set.not_nonempty_iff_eq_empty.mp hNe, lo]

private lemma arso_recourse_mem_Icc [Fintype B] [Fintype L] [DecidableEq B] [Fintype S]
    {G : DistributionGrid B L T R} {sc : ScenarioEnsemble B S T} (U : ForecastDeviation B T)
    (βpl : ℝ) {x : InvestmentPlan B} (hx : IsInvestmentFeasible G x)
    (w : S → B → Fin T → ℝ) (hProb : ∀ s : S, 0 ≤ sc.prob s) :
    let lo := min 0 (∑ s : S, sc.prob s * min 0 (∑ i : B, ∑ t : Fin T,
      pvCapBound (G.withScenario sc s) (fun t ↦ |(G.withScenario sc s).pvAvail t|)
        (max |(G.withScenario sc s).capMin| |(G.withScenario sc s).capMax|) i t))
    let hi := ∑ s : S, sc.prob s * max 0 (∑ i : B, ∑ t : Fin T,
      pvCapUpper (G.withScenario sc s) (fun t ↦ |(G.withScenario sc s).pvAvail t|)
        (max |(G.withScenario sc s).capMin| |(G.withScenario sc s).capMax|) i t)
    (lo ≤ arsoRecourse G sc U βpl x ∧ ∀ pl : B → Fin T → ℝ,
      (∑ s : S, sc.prob s * milpRecourse (G.withLoadAndScenarioPv pl sc s) x) ≤ hi) ∧
    (lo ≤ arsoLpRecourse G sc U βpl x w ∧ ∀ pl : B → Fin T → ℝ,
      (∑ s : S, sc.prob s * lpRecourse (G.withLoadAndScenarioPv pl sc s) x (w s)) ≤ hi) := by
  intro lo hi
  have hS : ∀ (pl : B → Fin T → ℝ) (s : S), let Gs := G.withScenario sc s
      let loS := min 0 (∑ i : B, ∑ t : Fin T,
        pvCapBound Gs (fun t ↦ |Gs.pvAvail t|) (max |Gs.capMin| |Gs.capMax|) i t)
      let hiS := max 0 (∑ i : B, ∑ t : Fin T,
        pvCapUpper Gs (fun t ↦ |Gs.pvAvail t|) (max |Gs.capMin| |Gs.capMax|) i t)
      (loS ≤ milpRecourse (G.withLoadAndScenarioPv pl sc s) x ∧
        milpRecourse (G.withLoadAndScenarioPv pl sc s) x ≤ hiS) ∧
      (loS ≤ lpRecourse (G.withLoadAndScenarioPv pl sc s) x (w s) ∧
        lpRecourse (G.withLoadAndScenarioPv pl sc s) x (w s) ≤ hiS) := fun pl s ↦
    recourse_mem_Icc_of_inv (G := G.withScenario sc s) (G' := G.withLoadAndScenarioPv pl sc s)
      ((isInvestmentFeasible_withScenario_iff G sc s x).mpr hx) (w s) rfl rfl rfl rfl rfl
      (fun _ ↦ le_refl _)
  have hHiM : ∀ pl, (∑ s : S, sc.prob s * milpRecourse (G.withLoadAndScenarioPv pl sc s) x) ≤ hi :=
    fun pl ↦ Finset.sum_le_sum fun s _ ↦ mul_le_mul_of_nonneg_left (hS pl s).1.2 (hProb s)
  have hHiL : ∀ pl,
      (∑ s : S, sc.prob s * lpRecourse (G.withLoadAndScenarioPv pl sc s) x (w s)) ≤ hi :=
    fun pl ↦ Finset.sum_le_sum fun s _ ↦ mul_le_mul_of_nonneg_left (hS pl s).2.2 (hProb s)
  refine ⟨⟨?_, hHiM⟩, ⟨?_, hHiL⟩⟩
  · by_cases hNe : (decomposedLoadSet U βpl).Nonempty
    · obtain ⟨pl₀, hpl₀⟩ := hNe; rw [arsoRecourse_apply]
      exact (min_le_right 0 _).trans ((Finset.sum_le_sum fun s _ ↦
        mul_le_mul_of_nonneg_left (hS pl₀ s).1.1 (hProb s)).trans
        (le_csSup ⟨hi, fun _ ⟨pl, _, hEq⟩ ↦ hEq.symm.trans_le (hHiM pl)⟩ ⟨pl₀, hpl₀, rfl⟩))
    · simp [arsoRecourse_apply, Set.not_nonempty_iff_eq_empty.mp hNe, lo]
  · by_cases hNe : (decomposedLoadSet U βpl).Nonempty
    · obtain ⟨pl₀, hpl₀⟩ := hNe; rw [arsoLpRecourse_apply]
      exact (min_le_right 0 _).trans ((Finset.sum_le_sum fun s _ ↦
        mul_le_mul_of_nonneg_left (hS pl₀ s).2.1 (hProb s)).trans
        (le_csSup ⟨hi, fun _ ⟨pl, _, hEq⟩ ↦ hEq.symm.trans_le (hHiL pl)⟩ ⟨pl₀, hpl₀, rfl⟩))
    · simp [arsoLpRecourse_apply, Set.not_nonempty_iff_eq_empty.mp hNe, lo]

private lemma bddAbove_aroRecourse_set [Fintype B] [Fintype L] [DecidableEq B]
    (G : DistributionGrid B L T R) (U : ForecastDeviation B T) (βpl βpv : ℝ)
    {x : InvestmentPlan B} (hx : IsInvestmentFeasible G x) :
    BddAbove ((fun u : UncertaintyPoint B T ↦ milpRecourse (G.withLoadsAndPv u.pl u.pv) x) ''
      decomposedBudgetedSet U βpl βpv) :=
  ⟨_, fun _ ⟨u, hu, hEq⟩ ↦ hEq.symm.trans_le ((aro_recourse_mem_Icc U βpl βpv hx 0).1.2 u hu)⟩

private lemma bddAbove_aroLpRecourse_set [Fintype B] [Fintype L] [DecidableEq B]
    (G : DistributionGrid B L T R) (U : ForecastDeviation B T) (βpl βpv : ℝ)
    {x : InvestmentPlan B} (hx : IsInvestmentFeasible G x) (w : B → Fin T → ℝ) :
    BddAbove ((fun u : UncertaintyPoint B T ↦ lpRecourse (G.withLoadsAndPv u.pl u.pv) x w) ''
      decomposedBudgetedSet U βpl βpv) :=
  ⟨_, fun _ ⟨u, hu, hEq⟩ ↦ hEq.symm.trans_le ((aro_recourse_mem_Icc U βpl βpv hx w).2.2 u hu)⟩

private lemma bddBelow_aroVal_set [Fintype B] [Fintype L] [DecidableEq B]
    (G : DistributionGrid B L T R) (U : ForecastDeviation B T) (βpl βpv : ℝ) :
    BddBelow { z : ℝ | ∃ x, IsAroFeasible G U βpl βpv x ∧ aroObj G U βpl βpv x = z } :=
  ⟨_, fun _ ⟨x, hx, hEq⟩ ↦ hEq ▸ aroObj_apply G U βpl βpv x ▸
    add_le_add (sum_busInvLower_le hx.1) (aro_recourse_mem_Icc U βpl βpv hx.1 0).1.1⟩

private lemma bddBelow_aroLpVal_set [Fintype B] [Fintype L] [DecidableEq B]
    (G : DistributionGrid B L T R) (U : ForecastDeviation B T) (βpl βpv : ℝ) :
    BddBelow { z : ℝ | ∃ p ∈ AroMasterDomain G U βpl βpv, aroLpObj G U βpl βpv p.1 p.2 = z } :=
  ⟨_, fun _ ⟨⟨x, w⟩, hp, hEq⟩ ↦ hEq ▸ aroLpObj_apply G U βpl βpv x w ▸
    add_le_add (sum_busInvLower_le hp.1) (aro_recourse_mem_Icc U βpl βpv hp.1 w).2.1⟩

private lemma bddAbove_arsoRecourse_set [Fintype B] [Fintype L] [DecidableEq B] [Fintype S]
    (G : DistributionGrid B L T R) (sc : ScenarioEnsemble B S T) (U : ForecastDeviation B T)
    (βpl : ℝ) {x : InvestmentPlan B} (hx : IsInvestmentFeasible G x)
    (hProb : ∀ s : S, 0 ≤ sc.prob s) :
    BddAbove ((fun pl : B → Fin T → ℝ ↦ ∑ s : S,
      sc.prob s * milpRecourse (G.withLoadAndScenarioPv pl sc s) x) '' decomposedLoadSet U βpl) :=
  ⟨_, fun _ ⟨pl, _, hEq⟩ ↦ hEq.symm.trans_le ((arso_recourse_mem_Icc U βpl hx 0 hProb).1.2 pl)⟩

private lemma bddAbove_arsoLpRecourse_set [Fintype B] [Fintype L] [DecidableEq B] [Fintype S]
    (G : DistributionGrid B L T R) (sc : ScenarioEnsemble B S T) (U : ForecastDeviation B T)
    (βpl : ℝ) {x : InvestmentPlan B} (hx : IsInvestmentFeasible G x) (w : S → B → Fin T → ℝ)
    (hProb : ∀ s : S, 0 ≤ sc.prob s) : BddAbove ((fun pl : B → Fin T → ℝ ↦ ∑ s : S,
      sc.prob s * lpRecourse (G.withLoadAndScenarioPv pl sc s) x (w s)) ''
      decomposedLoadSet U βpl) :=
  ⟨_, fun _ ⟨pl, _, hEq⟩ ↦ hEq.symm.trans_le ((arso_recourse_mem_Icc U βpl hx w hProb).2.2 pl)⟩

private lemma bddBelow_arsoVal_set [Fintype B] [Fintype L] [DecidableEq B] [Fintype S]
    (G : DistributionGrid B L T R) (sc : ScenarioEnsemble B S T) (U : ForecastDeviation B T)
    (βpl : ℝ) (hProb : ∀ s : S, 0 ≤ sc.prob s) :
    BddBelow { z : ℝ | ∃ x, IsArsoFeasible G sc U βpl x ∧ arsoObj G sc U βpl x = z } :=
  ⟨_, fun _ ⟨x, hx, hEq⟩ ↦ hEq ▸ arsoObj_apply G sc U βpl x ▸
    add_le_add (sum_busInvLower_le hx.1) (arso_recourse_mem_Icc U βpl hx.1 0 hProb).1.1⟩

private lemma bddBelow_arsoLpVal_set [Fintype B] [Fintype L] [DecidableEq B] [Fintype S]
    (G : DistributionGrid B L T R) (sc : ScenarioEnsemble B S T) (U : ForecastDeviation B T)
    (βpl : ℝ) (hProb : ∀ s : S, 0 ≤ sc.prob s) :
    BddBelow { z : ℝ | ∃ p ∈ ArsoMasterDomain G sc U βpl, arsoLpObj G sc U βpl p.1 p.2 = z } :=
  ⟨_, fun _ ⟨⟨x, w⟩, hp, hEq⟩ ↦ hEq ▸ arsoLpObj_apply G sc U βpl x w ▸
    add_le_add (sum_busInvLower_le hp.1) (arso_recourse_mem_Icc U βpl hp.1 w hProb).2.1⟩

/-- Monotonicity of `decomposedLoadSet` in the active-load uncertainty budget `βpl`. -/
theorem decomposedLoadSet_mono {B : Type*} {T : ℕ} {U : ForecastDeviation B T} {βpl₁ βpl₂ : ℝ}
    (hpl : βpl₁ ≤ βpl₂) : decomposedLoadSet U βpl₁ ⊆ decomposedLoadSet U βpl₂ :=
  fun _ h ↦ let ⟨h0, hb, hs⟩ := (mem_decomposedLoadSet_iff).mp h
    (mem_decomposedLoadSet_iff).mpr ⟨h0, hb, fun i ↦ (hs i).trans hpl⟩

/-- At zero active-load budget `βpl = 0`, `decomposedLoadSet U 0` collapses to `{U.nomPL}`. -/
theorem decomposedLoadSet_zero_eq_singleton {B : Type*} {T : ℕ}
    {U : ForecastDeviation B T} (hPL : ∀ i t, 0 < U.devPL i t ∧ U.devPL i t ≤ U.nomPL i t) :
    decomposedLoadSet U 0 = {U.nomPL} := by
  ext pl; rw [mem_decomposedLoadSet_iff, Set.mem_singleton_iff]; constructor
  · rintro ⟨_, _, hsum⟩; ext i t
    have hnonneg : ∀ s ∈ (Finset.univ : Finset (Fin T)),
        0 ≤ |(pl i s - U.nomPL i s) / U.devPL i s| := fun _ _ ↦ abs_nonneg _
    have hall := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp
      (le_antisymm (hsum i) (Finset.sum_nonneg hnonneg))
    rcases div_eq_zero_iff.mp (abs_eq_zero.mp (hall t (Finset.mem_univ t))) with hsub | h0
    · exact sub_eq_zero.mp hsub
    · exact absurd h0 (hPL i t).1.ne'
  · rintro rfl
    exact ⟨fun i t ↦ by linarith [(hPL i t).1, (hPL i t).2],
      fun i t ↦ by simp [(hPL i t).1.le], fun i ↦ by simp⟩

/-- When `0 < U.devPL ≤ U.nomPL` and `0 ≤ βpl`, `U.nomPL ∈ decomposedLoadSet U βpl`. -/
theorem nomPL_mem_decomposedLoadSet {B : Type*} {T : ℕ} {U : ForecastDeviation B T}
    (hPL : ∀ i t, 0 < U.devPL i t ∧ U.devPL i t ≤ U.nomPL i t) {βpl : ℝ} (hβ : 0 ≤ βpl) :
    U.nomPL ∈ decomposedLoadSet U βpl :=
  (decomposedLoadSet_mono hβ) (decomposedLoadSet_zero_eq_singleton hPL ▸ Set.mem_singleton _)

/-- When `0 < dev ≤ nom` and `0 ≤ βpl, βpv`, `⟨U.nomPL, U.nomPV⟩ ∈ decomposedBudgetedSet`. -/
theorem nom_mem_decomposedBudgetedSet {B : Type*} {T : ℕ} {U : ForecastDeviation B T}
    (hPL : ∀ i t, 0 < U.devPL i t ∧ U.devPL i t ≤ U.nomPL i t)
    (hPV : ∀ t, 0 < U.devPV t ∧ U.devPV t ≤ U.nomPV t) {βpl βpv : ℝ} (hβpl : 0 ≤ βpl)
    (hβpv : 0 ≤ βpv) :
    (⟨U.nomPL, U.nomPV⟩ : UncertaintyPoint B T) ∈ decomposedBudgetedSet U βpl βpv :=
  (decomposedBudgetedSet_mono hβpl hβpv)
    (decomposedBudgetedSet_zero_eq_singleton hPL hPV ▸ Set.mem_singleton _)

/-- Wait-and-see vs. here-and-now dominance (`ARO ≤ SRO`): `aroVal ≤ sroVal`. -/
theorem aroVal_le_sroVal [Fintype B] [Fintype L] [DecidableEq B]
    (G : DistributionGrid B L T R) (U : ForecastDeviation B T) (βpl βpv : ℝ)
    (hU : (decomposedBudgetedSet U βpl βpv).Nonempty)
    (hNeSro : ∃ x y, IsSroFeasible G U βpl βpv x y) :
    aroVal G U βpl βpv ≤ sroVal G U βpl βpv := by
  rw [aroVal_eq, sroVal_eq]
  refine le_csInf (by obtain ⟨x, y, hxy⟩ := hNeSro; exact ⟨_, x, y, hxy, rfl⟩) ?_
  rintro z ⟨x, y, hxy, rfl⟩; rw [isSroFeasible_iff] at hxy
  have hxAro : IsAroFeasible G U βpl βpv x := ⟨hxy.1, fun u hu ↦ ⟨y, hxy.2 u hu⟩⟩
  have h1 := csInf_le (bddBelow_aroVal_set G U βpl βpv) ⟨x, hxAro, rfl⟩
  have h2 : aroObj G U βpl βpv x ≤ sroObj G U βpl βpv x y := by
    rw [aroObj_apply]
    refine add_le_of_le_sub_left (csSup_le (hU.image _) fun r ⟨u, hu, hEq⟩ ↦ hEq ▸ ?_)
    have hrec := milpRecourse_le (bddBelow_milpRecourse_set _ x) (hxy.2 u hu)
    have hsro : detObj (G.withLoadsAndPv u.pl u.pv) x y ≤ sroObj G U βpl βpv x y := by
      rw [sroObj_apply]; refine le_csSup ⟨detObj G x y, fun _ ⟨u', _, hEq'⟩ ↦ ?_⟩ ⟨u, hu, rfl⟩
      dsimp only at hEq'; rw [← hEq', detObj_withLoadsAndPv_eq]
    rw [detObj_eq, totalInvCost_withLoadsAndPv_eq] at hsro; linarith
  exact h1.trans h2

/-- Wait-and-see vs. here-and-now dominance (`ARO_LP ≤ SRO_LP`): `aroLpVal ≤ sroLpVal`. -/
theorem aroLpVal_le_sroLpVal [Fintype B] [Fintype L] [DecidableEq B]
    (G : DistributionGrid B L T R) (U : ForecastDeviation B T) (βpl βpv : ℝ)
    (hU : (decomposedBudgetedSet U βpl βpv).Nonempty)
    (hNeSro : ∃ x w z, IsSroLpFeasible G U βpl βpv x w z) :
    aroLpVal G U βpl βpv ≤ sroLpVal G U βpl βpv := by
  rw [aroLpVal_eq, sroLpVal_eq]
  refine le_csInf (by obtain ⟨x, w, z, h⟩ := hNeSro; exact ⟨_, x, w, z, h, rfl⟩) ?_
  rintro r ⟨x, w, z, h, rfl⟩; rw [isSroLpFeasible_iff] at h
  have hpAro : (x, w) ∈ AroMasterDomain G U βpl βpv :=
    ⟨h.1, h.2.1, fun u hu ↦ ⟨DispatchSchedule.ofContinuous w z, h.2.2 u hu,
      DispatchSchedule.ofContinuous_w w z⟩⟩
  have h1 := csInf_le (bddBelow_aroLpVal_set G U βpl βpv) ⟨(x, w), hpAro, rfl⟩
  have h2 : aroLpObj G U βpl βpv x w ≤ sroLpObj G U βpl βpv x w z := by
    rw [aroLpObj_apply]
    refine add_le_of_le_sub_left (csSup_le (hU.image _) fun r' ⟨u, hu, hEq⟩ ↦ hEq ▸ ?_)
    have hrec := lpRecourse_le (bddBelow_lpRecourse_set _ x w) (h.2.2 u hu)
      (DispatchSchedule.ofContinuous_w w z)
    have hsro : detObj (G.withLoadsAndPv u.pl u.pv) x (DispatchSchedule.ofContinuous w z) ≤
        sroLpObj G U βpl βpv x w z := by
      rw [sroLpObj_apply]; refine le_csSup ⟨detObj G x (DispatchSchedule.ofContinuous w z),
        fun _ ⟨u', _, hEq'⟩ ↦ ?_⟩ ⟨u, hu, rfl⟩
      dsimp only at hEq'; rw [← hEq', detObj_withLoadsAndPv_eq]
    rw [detObj_eq, totalInvCost_withLoadsAndPv_eq] at hsro; linarith
  exact h1.trans h2

/-- Zero-budget MILP ARO reduction to deterministic optimal value at `⟨U.nomPL, U.nomPV⟩`. -/
theorem aroVal_zero_eq_detOptimalValue [Fintype B] [Fintype L] [DecidableEq B]
    (G : DistributionGrid B L T R) (U : ForecastDeviation B T)
    (hPL : ∀ i t, 0 < U.devPL i t ∧ U.devPL i t ≤ U.nomPL i t)
    (hPV : ∀ t, 0 < U.devPV t ∧ U.devPV t ≤ U.nomPV t) :
    aroVal G U 0 0 = detOptimalValue (G.withLoadsAndPv U.nomPL U.nomPV) := by
  let Gnom := G.withLoadsAndPv U.nomPL U.nomPV
  rw [detOptimalValue_eq_sInf_milpRecourse Gnom, aroVal_eq]
  congr 1; ext z; dsimp only [Gnom]
  simp only [Set.mem_ofPred_eq, isAroFeasible_iff, aroObj_apply, aroRecourse_apply,
    decomposedBudgetedSet_zero_eq_singleton hPL hPV, Set.mem_singleton_iff, forall_eq,
    Set.image_singleton, csSup_singleton, isInvestmentFeasible_withLoadsAndPv_iff,
    totalInvCost_withLoadsAndPv_eq, and_assoc]

/-- Zero-budget fixed-`w` LP ARO reduction to deterministic LP optimal value (and deterministic
MILP optimal value) at `⟨U.nomPL, U.nomPV⟩`. -/
theorem aroLpVal_zero_eq_detLpOptimalValue [Fintype B] [Fintype L] [DecidableEq B]
    (G : DistributionGrid B L T R) (U : ForecastDeviation B T)
    (hPL : ∀ i t, 0 < U.devPL i t ∧ U.devPL i t ≤ U.nomPL i t)
    (hPV : ∀ t, 0 < U.devPV t ∧ U.devPV t ≤ U.nomPV t) :
    aroLpVal G U 0 0 = detLpOptimalValue (G.withLoadsAndPv U.nomPL U.nomPV) := by
  rw [aroLpVal_eq, detLpOptimalValue_eq]; congr 1; ext z
  simp only [Set.mem_ofPred_eq, Prod.exists, mem_aroMasterDomain_iff, aroLpObj_apply,
    aroLpRecourse_apply, decomposedBudgetedSet_zero_eq_singleton hPL hPV, Set.mem_singleton_iff,
    forall_eq, Set.image_singleton, csSup_singleton, isInvestmentFeasible_withLoadsAndPv_iff,
    totalInvCost_withLoadsAndPv_eq, and_assoc]

/-- Monotonicity of the MILP ARO optimal value in the uncertainty budgets `(βpl, βpv)`. -/
theorem aroVal_mono_budget [Fintype B] [Fintype L] [DecidableEq B]
    (G : DistributionGrid B L T R) (U : ForecastDeviation B T) {βpl₁ βpl₂ βpv₁ βpv₂ : ℝ}
    (hU : (decomposedBudgetedSet U βpl₁ βpv₁).Nonempty) (hpl : βpl₁ ≤ βpl₂) (hpv : βpv₁ ≤ βpv₂)
    (hNe₂ : ∃ x : InvestmentPlan B, IsAroFeasible G U βpl₂ βpv₂ x) :
    aroVal G U βpl₁ βpv₁ ≤ aroVal G U βpl₂ βpv₂ := by
  rw [aroVal_eq, aroVal_eq]
  have hSub : { x | IsAroFeasible G U βpl₂ βpv₂ x } ⊆ { x | IsAroFeasible G U βpl₁ βpv₁ x } :=
    fun x hx ↦ ⟨hx.1, fun u hu ↦ hx.2 u (decomposedBudgetedSet_mono hpl hpv hu)⟩
  refine sInf_image_le_of_subset_le hSub hNe₂ (bddBelow_aroVal_set G U βpl₁ βpv₁) fun x hx ↦ ?_
  rw [aroObj_apply, aroObj_apply, aroRecourse_apply, aroRecourse_apply]
  exact add_le_add_right (csSup_le_csSup (bddAbove_aroRecourse_set G U βpl₂ βpv₂ hx.1)
    (hU.image _) (Set.image_mono (decomposedBudgetedSet_mono hpl hpv))) _

/-- Monotonicity of the fixed-`w` LP ARO optimal value in the uncertainty budgets `(βpl, βpv)`. -/
theorem aroLpVal_mono_budget [Fintype B] [Fintype L] [DecidableEq B]
    (G : DistributionGrid B L T R) (U : ForecastDeviation B T) {βpl₁ βpl₂ βpv₁ βpv₂ : ℝ}
    (hU : (decomposedBudgetedSet U βpl₁ βpv₁).Nonempty) (hpl : βpl₁ ≤ βpl₂) (hpv : βpv₁ ≤ βpv₂)
    (hNe₂ : (AroMasterDomain G U βpl₂ βpv₂).Nonempty) :
    aroLpVal G U βpl₁ βpv₁ ≤ aroLpVal G U βpl₂ βpv₂ := by
  rw [aroLpVal_eq, aroLpVal_eq]
  have hSub : AroMasterDomain G U βpl₂ βpv₂ ⊆ AroMasterDomain G U βpl₁ βpv₁ :=
    fun p hp ↦ ⟨hp.1, hp.2.1, fun u hu ↦ hp.2.2 u (decomposedBudgetedSet_mono hpl hpv hu)⟩
  refine sInf_image_le_of_subset_le hSub hNe₂ (bddBelow_aroLpVal_set G U βpl₁ βpv₁)
    fun ⟨x, w⟩ hp ↦ ?_
  rw [aroLpObj_apply, aroLpObj_apply, aroLpRecourse_apply, aroLpRecourse_apply]
  exact add_le_add_right (csSup_le_csSup (bddAbove_aroLpRecourse_set G U βpl₂ βpv₂ hp.1 w)
    (hU.image _) (Set.image_mono (decomposedBudgetedSet_mono hpl hpv))) _

/-- Monotonicity of the MILP ARSO optimal value in the active-load budget `βpl`. -/
theorem arsoVal_mono_budget [Fintype B] [Fintype L] [DecidableEq B] [Fintype S]
    (G : DistributionGrid B L T R) (sc : ScenarioEnsemble B S T) (U : ForecastDeviation B T)
    {βpl₁ βpl₂ : ℝ} (hLoad : (decomposedLoadSet U βpl₁).Nonempty)
    (hProb : ∀ s : S, 0 ≤ sc.prob s) (hpl : βpl₁ ≤ βpl₂)
    (hNe₂ : ∃ x : InvestmentPlan B, IsArsoFeasible G sc U βpl₂ x) :
    arsoVal G sc U βpl₁ ≤ arsoVal G sc U βpl₂ := by
  rw [arsoVal_eq, arsoVal_eq]
  have hSub : { x | IsArsoFeasible G sc U βpl₂ x } ⊆ { x | IsArsoFeasible G sc U βpl₁ x } :=
    fun x hx ↦ ⟨hx.1, fun pl hpl' s ↦ hx.2 pl (decomposedLoadSet_mono hpl hpl') s⟩
  refine sInf_image_le_of_subset_le hSub hNe₂ (bddBelow_arsoVal_set G sc U βpl₁ hProb)
    fun x hx ↦ ?_
  rw [arsoObj_apply, arsoObj_apply, arsoRecourse_apply, arsoRecourse_apply]
  exact add_le_add_right (csSup_le_csSup (bddAbove_arsoRecourse_set G sc U βpl₂ hx.1 hProb)
    (hLoad.image _) (Set.image_mono (decomposedLoadSet_mono hpl))) _

/-- Monotonicity of the fixed-`w` LP ARSO optimal value in the active-load budget `βpl`. -/
theorem arsoLpVal_mono_budget [Fintype B] [Fintype L] [DecidableEq B] [Fintype S]
    (G : DistributionGrid B L T R) (sc : ScenarioEnsemble B S T) (U : ForecastDeviation B T)
    {βpl₁ βpl₂ : ℝ} (hLoad : (decomposedLoadSet U βpl₁).Nonempty)
    (hProb : ∀ s : S, 0 ≤ sc.prob s) (hpl : βpl₁ ≤ βpl₂)
    (hNe₂ : (ArsoMasterDomain G sc U βpl₂).Nonempty) :
    arsoLpVal G sc U βpl₁ ≤ arsoLpVal G sc U βpl₂ := by
  rw [arsoLpVal_eq, arsoLpVal_eq]
  have hSub : ArsoMasterDomain G sc U βpl₂ ⊆ ArsoMasterDomain G sc U βpl₁ :=
    fun p hp ↦ ⟨hp.1, hp.2.1, fun pl hpl' s ↦ hp.2.2 pl (decomposedLoadSet_mono hpl hpl') s⟩
  refine sInf_image_le_of_subset_le hSub hNe₂ (bddBelow_arsoLpVal_set G sc U βpl₁ hProb)
    fun ⟨x, w⟩ hp ↦ ?_
  rw [arsoLpObj_apply, arsoLpObj_apply, arsoLpRecourse_apply, arsoLpRecourse_apply]
  exact add_le_add_right (csSup_le_csSup (bddAbove_arsoLpRecourse_set G sc U βpl₂ hp.1 w hProb)
    (hLoad.image _) (Set.image_mono (decomposedLoadSet_mono hpl))) _

private lemma arso_recourse_le_aro_of_pointwise [Fintype S]
    (sc : ScenarioEnsemble B S T) (U : ForecastDeviation B T) (βpl βpv : ℝ)
    (hw : Optimization.IsProbWeights sc.prob)
    (hpv : ∀ s : S, sc.pvAvail s ∈ decomposedPvSet U βpv)
    (fArso : (B → Fin T → ℝ) → S → ℝ) (fAro : UncertaintyPoint B T → ℝ)
    (hBdd : BddAbove (fAro '' decomposedBudgetedSet U βpl βpv))
    (hPt : ∀ pl ∈ decomposedLoadSet U βpl, ∀ s : S, fArso pl s ≤ fAro ⟨pl, sc.pvAvail s⟩) :
    sSup ((fun pl ↦ ∑ s : S, sc.prob s * fArso pl s) '' decomposedLoadSet U βpl) ≤
      sSup (fAro '' decomposedBudgetedSet U βpl βpv) := by
  by_cases hLoadNe : (decomposedLoadSet U βpl).Nonempty
  · refine csSup_le (hLoadNe.image _) fun _ ⟨pl, hpl, hEq⟩ ↦ hEq ▸ ?_
    have hTerm : ∀ s : S, fArso pl s ≤ sSup (fAro '' decomposedBudgetedSet U βpl βpv) := fun s ↦
      (hPt pl hpl s).trans (le_csSup hBdd ⟨⟨pl, sc.pvAvail s⟩,
        (mem_decomposedBudgetedSet_iff).mpr ⟨hpl, hpv s⟩, rfl⟩)
    calc ∑ s : S, sc.prob s * fArso pl s
        ≤ ∑ s : S, sc.prob s * sSup (fAro '' decomposedBudgetedSet U βpl βpv) :=
          Finset.sum_le_sum fun s _ ↦ mul_le_mul_of_nonneg_left (hTerm s) (hw.nonneg s)
      _ = (∑ s : S, sc.prob s) * sSup (fAro '' decomposedBudgetedSet U βpl βpv) :=
          (Finset.sum_mul _ _ _).symm
      _ = sSup (fAro '' decomposedBudgetedSet U βpl βpv) := by rw [hw.sum_eq_one, one_mul]
  · have hEmpty : decomposedLoadSet U βpl = ∅ := Set.not_nonempty_iff_eq_empty.mp hLoadNe
    have hBudEmpty : decomposedBudgetedSet U βpl βpv = ∅ := by
      ext u; simp [mem_decomposedBudgetedSet_iff, hEmpty]
    simp [hEmpty, hBudEmpty]

/-- Scenario-to-robust dominance (`ARSO ≤ ARO`): `arsoVal G sc U βpl ≤ aroVal G U βpl βpv`. -/
theorem arsoVal_le_aroVal_of_scenarios_mem [Fintype B] [Fintype L] [DecidableEq B] [Fintype S]
    (G : DistributionGrid B L T R) (sc : ScenarioEnsemble B S T) (U : ForecastDeviation B T)
    (βpl βpv : ℝ) (hw : Optimization.IsProbWeights sc.prob)
    (hq : ∀ s : S, sc.loadQ s = G.loadQ) (hp : ∀ s : S, sc.gridPrice s = G.gridPrice)
    (hpv : ∀ s : S, sc.pvAvail s ∈ decomposedPvSet U βpv)
    (hNeAro : ∃ x : InvestmentPlan B, IsAroFeasible G U βpl βpv x) :
    arsoVal G sc U βpl ≤ aroVal G U βpl βpv := by
  rw [arsoVal_eq, aroVal_eq]
  have hSub : { x | IsAroFeasible G U βpl βpv x } ⊆ { x | IsArsoFeasible G sc U βpl x } := by
    intro x hx; refine ⟨hx.1, fun pl hpl s ↦ ?_⟩
    rw [DistributionGrid.withLoadAndScenarioPv_eq_withLoadsAndPv G pl sc s (hq s) (hp s)]
    exact hx.2 ⟨pl, sc.pvAvail s⟩ ((mem_decomposedBudgetedSet_iff).mpr ⟨hpl, hpv s⟩)
  refine sInf_image_le_of_subset_le hSub hNeAro (bddBelow_arsoVal_set G sc U βpl hw.nonneg)
    fun x hx ↦ ?_
  rw [arsoObj_apply, aroObj_apply, arsoRecourse_apply, aroRecourse_apply]
  refine add_le_add_right (arso_recourse_le_aro_of_pointwise sc U βpl βpv hw hpv _ _
    (bddAbove_aroRecourse_set G U βpl βpv hx.1) fun pl _ s ↦ by
      rw [DistributionGrid.withLoadAndScenarioPv_eq_withLoadsAndPv G pl sc s (hq s) (hp s)]) _

/-- Scenario-to-robust dominance (`ARSO_LP ≤ ARO_LP`): `arsoLpVal ≤ aroLpVal`. -/
theorem arsoLpVal_le_aroLpVal_of_scenarios_mem [Fintype B] [Fintype L] [DecidableEq B] [Fintype S]
    (G : DistributionGrid B L T R) (sc : ScenarioEnsemble B S T) (U : ForecastDeviation B T)
    (βpl βpv : ℝ) (hw : Optimization.IsProbWeights sc.prob)
    (hq : ∀ s : S, sc.loadQ s = G.loadQ) (hp : ∀ s : S, sc.gridPrice s = G.gridPrice)
    (hpv : ∀ s : S, sc.pvAvail s ∈ decomposedPvSet U βpv)
    (hNeAro : (AroMasterDomain G U βpl βpv).Nonempty) :
    arsoLpVal G sc U βpl ≤ aroLpVal G U βpl βpv := by
  rw [arsoLpVal_eq, aroLpVal_eq]
  obtain ⟨⟨x₀, w₀⟩, hp₀⟩ := hNeAro
  refine le_csInf ⟨aroLpObj G U βpl βpv x₀ w₀, (x₀, w₀), hp₀, rfl⟩ ?_
  rintro z ⟨⟨x, w⟩, hpAro, rfl⟩
  have hpArso : (x, fun _ : S ↦ w) ∈ ArsoMasterDomain G sc U βpl := by
    refine ⟨hpAro.1, fun _ ↦ hpAro.2.1, fun pl hpl s ↦ ?_⟩
    rw [DistributionGrid.withLoadAndScenarioPv_eq_withLoadsAndPv G pl sc s (hq s) (hp s)]
    exact hpAro.2.2 ⟨pl, sc.pvAvail s⟩ ((mem_decomposedBudgetedSet_iff).mpr ⟨hpl, hpv s⟩)
  have h1 := csInf_le (bddBelow_arsoLpVal_set G sc U βpl hw.nonneg) ⟨(x, fun _ ↦ w), hpArso, rfl⟩
  have h2 : arsoLpObj G sc U βpl x (fun _ ↦ w) ≤ aroLpObj G U βpl βpv x w := by
    rw [arsoLpObj_apply, aroLpObj_apply, arsoLpRecourse_apply, aroLpRecourse_apply]
    refine add_le_add_right (arso_recourse_le_aro_of_pointwise sc U βpl βpv hw hpv _ _
      (bddAbove_aroLpRecourse_set G U βpl βpv hpAro.1 w) fun pl _ s ↦ by
        rw [DistributionGrid.withLoadAndScenarioPv_eq_withLoadsAndPv G pl sc s (hq s) (hp s)]) _
  exact h1.trans h2

/-- Zero-budget MILP ARSO reduction to `tssoVal G sc` when `sc.loadP s = U.nomPL`. -/
theorem arsoVal_zero_eq_tssoVal [Fintype B] [Fintype L] [DecidableEq B] [Fintype S]
    (G : DistributionGrid B L T R) (sc : ScenarioEnsemble B S T) (U : ForecastDeviation B T)
    (hPL : ∀ i t, 0 < U.devPL i t ∧ U.devPL i t ≤ U.nomPL i t)
    (hLoad : ∀ s : S, sc.loadP s = U.nomPL) : arsoVal G sc U 0 = tssoVal G sc := by
  rw [arsoVal_eq, tssoVal_eq]; congr 1; ext z
  have hFeasEq : ∀ x, IsArsoFeasible G sc U 0 x ↔ IsTssoFeasible G sc x := fun x ↦ by
    simp only [isArsoFeasible_iff, isTssoFeasible_iff, decomposedLoadSet_zero_eq_singleton hPL,
      Set.mem_singleton_iff, forall_eq]
    constructor <;> rintro ⟨hx, hRec⟩ <;> refine ⟨hx, fun s ↦ ?_⟩ <;>
      simpa only [← hLoad s, DistributionGrid.withLoadAndScenarioPv_loadP_eq_withScenario] using
        hRec s
  have hRecEq : ∀ x, arsoRecourse G sc U 0 x =
      ∑ s : S, sc.prob s * milpRecourse (G.withScenario sc s) x := fun x ↦ by
    rw [arsoRecourse_apply, decomposedLoadSet_zero_eq_singleton hPL, Set.image_singleton,
      csSup_singleton]
    exact Finset.sum_congr rfl fun s _ ↦ by
      rw [← hLoad s, DistributionGrid.withLoadAndScenarioPv_loadP_eq_withScenario]
  simp only [Set.mem_ofPred_eq, hFeasEq, arsoObj_apply, tssoObj_apply, hRecEq]

/-- Zero-budget fixed-`w` LP ARSO equivalence with `tssoVal G sc` (`ARSO_LP(0) = TSSO`): because
ARSO battery mode indicators `w : S → B → Fin T → ℝ` are scenario-indexed, minimizing over
`(x, w) ∈ ArsoMasterDomain G sc U 0` recovers the exact MILP TSSO optimal value. -/
theorem arsoLpVal_zero_eq_tssoVal [Fintype B] [Fintype L] [DecidableEq B] [Fintype S]
    (G : DistributionGrid B L T R) (sc : ScenarioEnsemble B S T) (U : ForecastDeviation B T)
    (hPL : ∀ i t, 0 < U.devPL i t ∧ U.devPL i t ≤ U.nomPL i t)
    (hLoad : ∀ s : S, sc.loadP s = U.nomPL) (hProb : ∀ s : S, 0 ≤ sc.prob s) :
    arsoLpVal G sc U 0 = tssoVal G sc := by
  have hArsoRecEq : ∀ (x : InvestmentPlan B) (w : S → B → Fin T → ℝ),
      arsoLpRecourse G sc U 0 x w =
        ∑ s : S, sc.prob s * lpRecourse (G.withScenario sc s) x (w s) := fun x w ↦ by
    rw [arsoLpRecourse_apply, decomposedLoadSet_zero_eq_singleton hPL, Set.image_singleton,
      csSup_singleton]
    exact Finset.sum_congr rfl fun s _ ↦ by
      rw [← hLoad s, DistributionGrid.withLoadAndScenarioPv_loadP_eq_withScenario]
  have hDomEq : ∀ x w, (x, w) ∈ ArsoMasterDomain G sc U 0 ↔
      IsInvestmentFeasible G x ∧ (∀ s i t, Optimization.IsBinary (w s i t)) ∧
      ∀ s : S, ∃ y, IsContinuousDispatchFeasible (G.withScenario sc s) x y ∧ y.w = w s := by
    intro x w
    simp only [mem_arsoMasterDomain_iff, decomposedLoadSet_zero_eq_singleton hPL,
      Set.mem_singleton_iff, forall_eq]
    constructor <;> rintro ⟨hx, hbin, hRec⟩ <;> refine ⟨hx, hbin, fun s ↦ ?_⟩ <;>
      simpa only [← hLoad s, DistributionGrid.withLoadAndScenarioPv_loadP_eq_withScenario] using
        hRec s
  by_cases hNeTsso : ∃ x, IsTssoFeasible G sc x
  · obtain ⟨x₀, hx₀⟩ := hNeTsso
    choose y₀ hy₀ using hx₀.2
    have hw₀ : (x₀, fun s ↦ (y₀ s).w) ∈ ArsoMasterDomain G sc U 0 :=
      (hDomEq x₀ _).mpr ⟨hx₀.1, fun s i t ↦ (hy₀ s).2 i t, fun s ↦ ⟨y₀ s, (hy₀ s).1, rfl⟩⟩
    have hBddLp := bddBelow_arsoLpVal_set G sc U 0 hProb
    have hBddTsso : BddBelow { z : ℝ | ∃ x, IsTssoFeasible G sc x ∧ tssoObj G sc x = z } := by
      obtain ⟨m, hm⟩ := bddBelow_arsoVal_set G sc U 0 hProb
      refine ⟨m, fun z ⟨x, hx, hEq⟩ ↦ hEq ▸ hm ⟨x, ⟨hx.1, fun pl hpl s ↦ ?_⟩, ?_⟩⟩
      · have hplEq : pl = U.nomPL := by
          rwa [decomposedLoadSet_zero_eq_singleton hPL, Set.mem_singleton_iff] at hpl
        rw [hplEq, ← hLoad s, DistributionGrid.withLoadAndScenarioPv_loadP_eq_withScenario]
        exact hx.2 s
      · rw [arsoObj_apply, arsoRecourse_apply, decomposedLoadSet_zero_eq_singleton hPL,
          Set.image_singleton, csSup_singleton, tssoObj_apply]
        congr 1; exact Finset.sum_congr rfl fun s _ ↦ by
          rw [← hLoad s, DistributionGrid.withLoadAndScenarioPv_loadP_eq_withScenario]
    rw [arsoLpVal_eq, tssoVal_eq]; refine le_antisymm ?_ ?_
    · refine le_csInf ⟨tssoObj G sc x₀, x₀, hx₀, rfl⟩ fun z ⟨x, hx, hEq⟩ ↦ hEq ▸ ?_
      rw [tssoObj_apply]; refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      have hSCard : (0 : ℝ) ≤ ∑ s : S, sc.prob s := Finset.sum_nonneg fun s _ ↦ hProb s
      let δ : ℝ := ε / ((∑ s : S, sc.prob s) + 1)
      have hδ : 0 < δ := div_pos hε (by linarith)
      have hScen : ∀ s : S, ∃ y, IsDispatchFeasible (G.withScenario sc s) x y ∧
          totalOpCost (G.withScenario sc s) y < milpRecourse (G.withScenario sc s) x + δ :=
        fun s ↦ by
          have hNeS : { r : ℝ | ∃ y, IsDispatchFeasible (G.withScenario sc s) x y ∧
              totalOpCost (G.withScenario sc s) y = r }.Nonempty :=
            let ⟨y, hy⟩ := hx.2 s; ⟨_, y, hy, rfl⟩
          obtain ⟨r, ⟨y, hy, rfl⟩, hrLt⟩ := Real.lt_sInf_add_pos hNeS hδ
          exact ⟨y, hy, hrLt⟩
      choose y hyFeas hyLt using hScen
      have hpMem : (x, fun s ↦ (y s).w) ∈ ArsoMasterDomain G sc U 0 :=
        (hDomEq x _).mpr ⟨hx.1, fun s i t ↦ (hyFeas s).2 i t, fun s ↦ ⟨y s, (hyFeas s).1, rfl⟩⟩
      have hLe := csInf_le hBddLp ⟨(x, fun s ↦ (y s).w), hpMem, rfl⟩
      rw [arsoLpObj_apply, hArsoRecEq] at hLe
      have hSumLe : (∑ s : S, sc.prob s * lpRecourse (G.withScenario sc s) x (y s).w) ≤
          ∑ s : S, sc.prob s * (milpRecourse (G.withScenario sc s) x + δ) :=
        Finset.sum_le_sum fun s _ ↦ mul_le_mul_of_nonneg_left
          ((lpRecourse_le (bddBelow_lpRecourse_set _ x (y s).w) (hyFeas s).1 rfl).trans (hyLt s).le)
          (hProb s)
      have hExpand : (∑ s : S, sc.prob s * (milpRecourse (G.withScenario sc s) x + δ)) =
          (∑ s : S, sc.prob s * milpRecourse (G.withScenario sc s) x) +
            (∑ s : S, sc.prob s) * δ := by
        simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
      have hDeltaLe : (∑ s : S, sc.prob s) * δ ≤ ε := by
        dsimp only [δ]; rw [mul_div_assoc', div_le_iff₀ (by linarith)]; nlinarith
      linarith
    · refine le_csInf ⟨arsoLpObj G sc U 0 x₀ (fun s ↦ (y₀ s).w), (x₀, fun s ↦ (y₀ s).w), hw₀, rfl⟩
        fun z ⟨⟨x, w⟩, hp, hEq⟩ ↦ hEq ▸ ?_
      rw [hDomEq] at hp
      have hxTsso : IsTssoFeasible G sc x :=
        ⟨hp.1, fun s ↦ let ⟨y, hy, hyw⟩ := hp.2.2 s; ⟨y, hy, fun i t ↦ hyw ▸ hp.2.1 s i t⟩⟩
      have h1 := csInf_le hBddTsso ⟨x, hxTsso, rfl⟩
      rw [tssoObj_apply] at h1; rw [arsoLpObj_apply, hArsoRecEq]
      have hSum : (∑ s : S, sc.prob s * milpRecourse (G.withScenario sc s) x) ≤
          ∑ s : S, sc.prob s * lpRecourse (G.withScenario sc s) x (w s) :=
        Finset.sum_le_sum fun s _ ↦ mul_le_mul_of_nonneg_left (le_lpRecourse (hp.2.2 s)
          fun y hy hyw ↦ milpRecourse_le (bddBelow_milpRecourse_set _ x)
            ⟨hy, fun i t ↦ hyw ▸ hp.2.1 s i t⟩) (hProb s)
      linarith
  · have hEmptyTsso : { z : ℝ | ∃ x, IsTssoFeasible G sc x ∧ tssoObj G sc x = z } = ∅ := by
      ext z; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
      intro x hx _; exact hNeTsso ⟨x, hx⟩
    have hEmptyLp : { z : ℝ | ∃ p ∈ ArsoMasterDomain G sc U 0,
        arsoLpObj G sc U 0 p.1 p.2 = z } = ∅ := by
      ext z; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
      rintro ⟨x, w⟩ hp _; rw [hDomEq] at hp
      exact hNeTsso ⟨x, hp.1, fun s ↦ let ⟨y, hy, hyw⟩ := hp.2.2 s
        ⟨y, hy, fun i t ↦ hyw ▸ hp.2.1 s i t⟩⟩
    rw [arsoLpVal_eq, tssoVal_eq, hEmptyLp, hEmptyTsso]

/-- TSSO lower bound (`TSSO ≤ ARSO`) when `sc.loadP s = U.nomPL` and `0 ≤ βpl`. -/
theorem tssoVal_le_arsoVal_of_nomPL [Fintype B] [Fintype L] [DecidableEq B] [Fintype S]
    (G : DistributionGrid B L T R) (sc : ScenarioEnsemble B S T) (U : ForecastDeviation B T)
    (hPL : ∀ i t, 0 < U.devPL i t ∧ U.devPL i t ≤ U.nomPL i t)
    (hLoad : ∀ s : S, sc.loadP s = U.nomPL) (hProb : ∀ s : S, 0 ≤ sc.prob s) {βpl : ℝ}
    (hβ : 0 ≤ βpl) (hNe : ∃ x : InvestmentPlan B, IsArsoFeasible G sc U βpl x) :
    tssoVal G sc ≤ arsoVal G sc U βpl := by
  rw [← arsoVal_zero_eq_tssoVal G sc U hPL hLoad]
  exact arsoVal_mono_budget G sc U ⟨U.nomPL, nomPL_mem_decomposedLoadSet hPL (le_refl 0)⟩
    hProb hβ hNe

end ComparativeOrdering

/-! ### 2. Convexity of LP Recourse, Jensen's Inequality, and Conservatism Hierarchy -/

section ConvexityAndHierarchy
variable {B L : Type*} {T : ℕ} {R S : Type*}

/-- Set of uncertainty realizations `u = (pl, pv)` admitting at least one continuous-feasible
dispatch schedule with fixed charging-mode indicators `w` for investment plan `x`. -/
def feasibleUncertaintyDomain [Fintype L] [DecidableEq B]
    (G : DistributionGrid B L T R) (x : InvestmentPlan B) (w : B → Fin T → ℝ) :
    Set (UncertaintyPoint B T) :=
  { u : UncertaintyPoint B T | ∃ z : ContinuousDispatch B L T,
    IsContinuousDispatchFeasible (G.withLoadsAndPv u.pl u.pv) x
      (DispatchSchedule.ofContinuous w z) }
theorem feasibleUncertaintyDomain_def [Fintype L] [DecidableEq B]
    (G : DistributionGrid B L T R) (x : InvestmentPlan B) (w : B → Fin T → ℝ) :
    feasibleUncertaintyDomain G x w = { u : UncertaintyPoint B T | ∃ z,
      IsContinuousDispatchFeasible (G.withLoadsAndPv u.pl u.pv) x
        (DispatchSchedule.ofContinuous w z) } := rfl
@[simp, grind =] theorem mem_feasibleUncertaintyDomain_iff [Fintype L] [DecidableEq B]
    {G : DistributionGrid B L T R} {x : InvestmentPlan B} {w : B → Fin T → ℝ}
    {u : UncertaintyPoint B T} :
    u ∈ feasibleUncertaintyDomain G x w ↔ ∃ z : ContinuousDispatch B L T,
      IsContinuousDispatchFeasible (G.withLoadsAndPv u.pl u.pv) x
        (DispatchSchedule.ofContinuous w z) := Iff.rfl

private def DispatchSchedule.toContinuous {B L : Type*} {T : ℕ}
    (y : DispatchSchedule B L T) : ContinuousDispatch B L T :=
  (y.pg, y.pv, y.ch, y.ds, y.soc, y.v, y.angle, y.qg, y.lineP, y.lineQ)
private lemma DispatchSchedule.ofContinuous_toContinuous {B L : Type*} {T : ℕ}
    {w : B → Fin T → ℝ} {y : DispatchSchedule B L T} (hw : y.w = w) :
    DispatchSchedule.ofContinuous w (DispatchSchedule.toContinuous y) = y := by
  ext <;> simp [DispatchSchedule.toContinuous, hw]
private def jointUncertaintyDispatchSet [Fintype L] [DecidableEq B]
    (G : DistributionGrid B L T R) (x : InvestmentPlan B) (w : B → Fin T → ℝ) :
    Set (UncertaintyPoint B T × ContinuousDispatch B L T) :=
  { p | IsContinuousDispatchFeasible (G.withLoadsAndPv p.1.pl p.1.pv) x
    (DispatchSchedule.ofContinuous w p.2) }
private lemma fst_image_jointUncertaintyDispatchSet [Fintype L] [DecidableEq B]
    (G : DistributionGrid B L T R) (x : InvestmentPlan B) (w : B → Fin T → ℝ) :
    Prod.fst '' jointUncertaintyDispatchSet G x w = feasibleUncertaintyDomain G x w := by
  ext u; simp only [Set.mem_image, jointUncertaintyDispatchSet, Set.mem_ofPred_eq,
    mem_feasibleUncertaintyDomain_iff]
  exact ⟨fun ⟨⟨_, z⟩, hz, rfl⟩ ↦ ⟨z, hz⟩, fun ⟨z, hz⟩ ↦ ⟨⟨u, z⟩, hz, rfl⟩⟩
private lemma combo_const' {a b c : ℝ} (hab : a + b = 1) : a * c + b * c = c := by
  rw [← add_mul, hab, one_mul]
private lemma combo_le' {a b x₁ x₂ c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (h₁ : x₁ ≤ c) (h₂ : x₂ ≤ c) : a * x₁ + b * x₂ ≤ c :=
  (add_le_add (mul_le_mul_of_nonneg_left h₁ ha) (mul_le_mul_of_nonneg_left h₂ hb)).trans_eq
    (combo_const' hab)
private lemma le_combo' {a b c x₁ x₂ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (h₁ : c ≤ x₁) (h₂ : c ≤ x₂) : c ≤ a * x₁ + b * x₂ :=
  (combo_const' hab).symm.trans_le
    (add_le_add (mul_le_mul_of_nonneg_left h₁ ha) (mul_le_mul_of_nonneg_left h₂ hb))

private lemma filter_fromBus_withLoadsAndPv [Fintype L] [DecidableEq B]
    {G : DistributionGrid B L T R} {pl : B → Fin T → ℝ} {pv : Fin T → ℝ} {i : B} :
    (Finset.univ.filter fun l ↦ (G.withLoadsAndPv pl pv).fromBus l = i) =
      Finset.univ.filter fun l ↦ G.fromBus l = i :=
  @Finset.filter_congr_decidable L Finset.univ (fun l ↦ G.fromBus l = i) _ _

private lemma filter_toBus_withLoadsAndPv [Fintype L] [DecidableEq B]
    {G : DistributionGrid B L T R} {pl : B → Fin T → ℝ} {pv : Fin T → ℝ} {i : B} :
    (Finset.univ.filter fun l ↦ (G.withLoadsAndPv pl pv).toBus l = i) =
      Finset.univ.filter fun l ↦ G.toBus l = i :=
  @Finset.filter_congr_decidable L Finset.univ (fun l ↦ G.toBus l = i) _ _

private lemma convex_jointUncertaintyDispatchSet [Fintype L] [DecidableEq B]
    (G : DistributionGrid B L T R) (x : InvestmentPlan B) (w : B → Fin T → ℝ) :
    Convex ℝ (jointUncertaintyDispatchSet G x w) := by
  rintro ⟨u₁, z₁⟩ h₁ ⟨u₂, z₂⟩ h₂ a b ha hb hab
  rw [jointUncertaintyDispatchSet, Set.mem_ofPred_eq] at h₁ h₂ ⊢
  let y₁ := DispatchSchedule.ofContinuous w z₁
  let y₂ := DispatchSchedule.ofContinuous w z₂
  let y := DispatchSchedule.ofContinuous w (a • z₁ + b • z₂)
  change IsContinuousDispatchFeasible (G.withLoadsAndPv u₁.pl u₁.pv) x y₁ at h₁
  change IsContinuousDispatchFeasible (G.withLoadsAndPv u₂.pl u₂.pv) x y₂ at h₂
  change IsContinuousDispatchFeasible
    (G.withLoadsAndPv (a • u₁.pl + b • u₂.pl) (a • u₁.pv + b • u₂.pv)) x y
  have hyw : y.w = y₁.w := rfl; have hpg_eq : y.pg = a • y₁.pg + b • y₂.pg := rfl
  have hpv_eq : y.pv = a • y₁.pv + b • y₂.pv := rfl
  have hch_eq : y.ch = a • y₁.ch + b • y₂.ch := rfl
  have hds_eq : y.ds = a • y₁.ds + b • y₂.ds := rfl
  have hsoc_eq : y.soc = a • y₁.soc + b • y₂.soc := rfl
  have hv_eq : y.v = a • y₁.v + b • y₂.v := rfl
  have hang_eq : y.angle = a • y₁.angle + b • y₂.angle := rfl
  have hqg_eq : y.qg = a • y₁.qg + b • y₂.qg := rfl
  have hlp_eq : y.lineP = a • y₁.lineP + b • y₂.lineP := rfl
  have hlq_eq : y.lineQ = a • y₁.lineQ + b • y₂.lineQ := rfl
  rw [isContinuousDispatchFeasible_iff] at h₁ h₂ ⊢
  rcases h₁ with ⟨hp₁, hq₁, hpg₁, hqg₁, hv₁, hohm₁, hth₁, hang₁, hangB₁, hpv₁, hsoc0₁, hsocS₁,
      hsocB₁, hch₁, hds₁, hw₁, hpg0₁, hpv0₁, hch0₁, hds0₁, hsoc00₁, hw01₁⟩
  rcases h₂ with ⟨hp₂, hq₂, hpg₂, hqg₂, hv₂, hohm₂, hth₂, hang₂, hangB₂, hpv₂, hsoc0₂, hsocS₂,
      hsocB₂, hch₂, hds₂, _, hpg0₂, hpv0₂, hch0₂, hds0₂, hsoc00₂, _⟩
  simp only [DistributionGrid.withLoadsAndPv_genPmax, DistributionGrid.withLoadsAndPv_genQmin,
    DistributionGrid.withLoadsAndPv_genQmax, DistributionGrid.withLoadsAndPv_voltMin,
    DistributionGrid.withLoadsAndPv_voltMax, DistributionGrid.withLoadsAndPv_angleMin,
    DistributionGrid.withLoadsAndPv_angleMax, DistributionGrid.withLoadsAndPv_lineRes,
    DistributionGrid.withLoadsAndPv_lineReact, DistributionGrid.withLoadsAndPv_thermA,
    DistributionGrid.withLoadsAndPv_thermB, DistributionGrid.withLoadsAndPv_thermC,
    DistributionGrid.withLoadsAndPv_lineSmax, DistributionGrid.withLoadsAndPv_pvAvail,
    DistributionGrid.withLoadsAndPv_socInit, DistributionGrid.withLoadsAndPv_effCh,
    DistributionGrid.withLoadsAndPv_effDs, DistributionGrid.withLoadsAndPv_deltaT,
    DistributionGrid.withLoadsAndPv_socMin, DistributionGrid.withLoadsAndPv_socMax,
    DistributionGrid.withLoadsAndPv_maxBatPower] at *
  rw [hyw, hpg_eq, hpv_eq, hch_eq, hds_eq, hsoc_eq, hv_eq, hang_eq, hqg_eq, hlp_eq, hlq_eq]
  refine ⟨fun i t ↦ ?_, fun i t ↦ ?_, fun i t ↦ combo_le' ha hb hab (hpg₁ i t) (hpg₂ i t),
    fun i t ↦ ⟨le_combo' ha hb hab (hqg₁ i t).1 (hqg₂ i t).1,
      combo_le' ha hb hab (hqg₁ i t).2 (hqg₂ i t).2⟩,
    fun i t ↦ ⟨le_combo' ha hb hab (hv₁ i t).1 (hv₂ i t).1,
      combo_le' ha hb hab (hv₁ i t).2 (hv₂ i t).2⟩,
    fun l t ↦ ?_, fun l t r ↦ ?_, fun l t ↦ ?_,
    fun i t ↦ ⟨le_combo' ha hb hab (hangB₁ i t).1 (hangB₂ i t).1,
      combo_le' ha hb hab (hangB₁ i t).2 (hangB₂ i t).2⟩,
    fun i t ↦ ?_, fun i ht ↦ ?_, fun i t ht ↦ ?_,
    fun i t ↦ ⟨le_combo' ha hb hab (hsocB₁ i t).1 (hsocB₂ i t).1,
      combo_le' ha hb hab (hsocB₁ i t).2 (hsocB₂ i t).2⟩,
    fun i t ↦ combo_le' ha hb hab (hch₁ i t) (hch₂ i t),
    fun i t ↦ combo_le' ha hb hab (hds₁ i t) (hds₂ i t), hw₁,
    fun i t ↦ add_nonneg (mul_nonneg ha (hpg0₁ i t)) (mul_nonneg hb (hpg0₂ i t)),
    fun i t ↦ add_nonneg (mul_nonneg ha (hpv0₁ i t)) (mul_nonneg hb (hpv0₂ i t)),
    fun i t ↦ add_nonneg (mul_nonneg ha (hch0₁ i t)) (mul_nonneg hb (hch0₂ i t)),
    fun i t ↦ add_nonneg (mul_nonneg ha (hds0₁ i t)) (mul_nonneg hb (hds0₂ i t)),
    fun i t ↦ add_nonneg (mul_nonneg ha (hsoc00₁ i t)) (mul_nonneg hb (hsoc00₂ i t)), hw01₁⟩
  · have h1 := hp₁ i t; have h2 := hp₂ i t
    rw [filter_fromBus_withLoadsAndPv, filter_toBus_withLoadsAndPv] at h1 h2 ⊢
    simp only [netActiveInj_apply, DistributionGrid.withLoadsAndPv_loadP, hpg_eq, hpv_eq, hch_eq,
      hds_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h1 h2 ⊢
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      ← Finset.mul_sum, ← Finset.mul_sum, add_sub_add_comm, ← mul_sub, ← mul_sub, h1, h2]; ring
  · have h1 := hq₁ i t; have h2 := hq₂ i t
    rw [filter_fromBus_withLoadsAndPv, filter_toBus_withLoadsAndPv] at h1 h2 ⊢
    simp only [netReactiveInj_apply, DistributionGrid.withLoadsAndPv_loadQ, hqg_eq,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h1 h2 ⊢
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      ← Finset.mul_sum, ← Finset.mul_sum, add_sub_add_comm, ← mul_sub, ← mul_sub, h1, h2]
    linarith [combo_const' hab (c := G.loadQ i t)]
  · have ho1 := hohm₁ l t; have ho2 := hohm₂ l t
    rw [DistributionGrid.withLoadsAndPv_toBus, DistributionGrid.withLoadsAndPv_fromBus] at ho1 ho2 ⊢
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; rw [ho1, ho2]; ring
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hcomb := add_le_add (mul_le_mul_of_nonneg_left (hth₁ l t r) ha)
      (mul_le_mul_of_nonneg_left (hth₂ l t r) hb)
    linarith [combo_const' hab (c := G.lineSmax l * G.thermC r)]
  · have ha1 := hang₁ l t; have ha2 := hang₂ l t
    rw [DistributionGrid.withLoadsAndPv_fromBus, DistributionGrid.withLoadsAndPv_toBus] at ha1 ha2 ⊢
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [add_sub_add_comm, ← mul_sub, ← mul_sub, ha1, ha2]; ring
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linarith [add_le_add (mul_le_mul_of_nonneg_left (hpv₁ i t) ha)
      (mul_le_mul_of_nonneg_left (hpv₂ i t) hb)]
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; rw [hsoc0₁ i ht, hsoc0₂ i ht]
    have hc := combo_const' hab (c := G.socInit * x.gammaBat i); ring_nf at hc ⊢; linarith
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; rw [hsocS₁ i t ht, hsocS₂ i t ht]; ring

/-- Convexity of `feasibleUncertaintyDomain G x w` for fixed `x` and `w`. -/
theorem convex_feasibleUncertaintyDomain [Fintype L] [DecidableEq B]
    (G : DistributionGrid B L T R) (x : InvestmentPlan B) (w : B → Fin T → ℝ) :
    Convex ℝ (feasibleUncertaintyDomain G x w) := by
  rw [← fst_image_jointUncertaintyDispatchSet]
  exact Optimization.convex_fst_image_of_convex (convex_jointUncertaintyDispatchSet G x w)

/-- Convexity of `u ↦ lpRecourse (G.withLoadsAndPv u.pl u.pv) x w` on
`feasibleUncertaintyDomain G x w`, derived via `Optimization.convexOn_infimalValue`. -/
theorem convexOn_lpRecourse [Fintype B] [Fintype L] [DecidableEq B]
    (G : DistributionGrid B L T R) (x : InvestmentPlan B) (w : B → Fin T → ℝ) :
    ConvexOn ℝ (feasibleUncertaintyDomain G x w)
      (fun u ↦ lpRecourse (G.withLoadsAndPv u.pl u.pv) x w) := by
  let C := jointUncertaintyDispatchSet G x w
  let f : (UncertaintyPoint B T × ContinuousDispatch B L T) → ℝ := fun p ↦ ∑ i : B,
    ∑ t : Fin T, (G.gridPrice i t * p.2.1 i t + G.pvOpCost * p.2.2.1 i t +
      G.batOpCost * p.2.2.2.2.1 i t)
  have hfEq : ∀ u z, f (u, z) = totalOpCost (G.withLoadsAndPv u.pl u.pv)
      (DispatchSchedule.ofContinuous w z) := fun u z ↦ by
    simp only [f, totalOpCost_eq, slotOpCost_apply, DistributionGrid.withLoadsAndPv_gridPrice,
      DistributionGrid.withLoadsAndPv_pvOpCost, DistributionGrid.withLoadsAndPv_batOpCost,
      DispatchSchedule.ofContinuous_pg, DispatchSchedule.ofContinuous_pv,
      DispatchSchedule.ofContinuous_ds]
  have hConvF : ConvexOn ℝ C f := by
    refine ⟨convex_jointUncertaintyDispatchSet G x w, fun p₁ _ p₂ _ a b _ _ _ ↦ le_of_eq ?_⟩
    simp only [f, Prod.smul_snd, Prod.snd_add, Prod.smul_fst, Prod.fst_add, Pi.smul_apply,
      Pi.add_apply, smul_eq_mul, Finset.mul_sum]
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun t _ ↦ by ring
  have hBdd : ∀ u ∈ Prod.fst '' C, BddBelow ((fun z ↦ f (u, z)) '' { z | (u, z) ∈ C }) := by
    intro u _; obtain ⟨m, hm⟩ := bddBelow_lpRecourse_set (G.withLoadsAndPv u.pl u.pv) x w
    refine ⟨m, fun _ ⟨z, hz, hEq⟩ ↦ ?_⟩; rw [← hEq]; change m ≤ f (u, z); rw [hfEq u z]
    exact hm ⟨DispatchSchedule.ofContinuous w z, hz, DispatchSchedule.ofContinuous_w w z, rfl⟩
  have hInf := Optimization.convexOn_infimalValue (convex_jointUncertaintyDispatchSet G x w)
    hConvF hBdd
  rw [fst_image_jointUncertaintyDispatchSet] at hInf
  refine hInf.congr fun u _ ↦ ?_; rw [Optimization.infimalValue_apply, lpRecourse_eq]
  congr 1; ext r; simp only [Set.mem_image, Set.mem_ofPred_eq, jointUncertaintyDispatchSet]
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact ⟨DispatchSchedule.ofContinuous w z, hz, DispatchSchedule.ofContinuous_w w z, hfEq u z⟩
  · rintro ⟨y, hy, hw, rfl⟩; refine ⟨DispatchSchedule.toContinuous y, ?_, ?_⟩
    · rwa [DispatchSchedule.ofContinuous_toContinuous hw]
    · rw [hfEq u (DispatchSchedule.toContinuous y), DispatchSchedule.ofContinuous_toContinuous hw]

@[simp] private lemma sum_pl {ι : Type*} (s : Finset ι) (f : ι → UncertaintyPoint B T) :
    (∑ k ∈ s, f k).pl = ∑ k ∈ s, (f k).pl := by induction s using Finset.cons_induction <;> simp [*]
@[simp] private lemma sum_pv {ι : Type*} (s : Finset ι) (f : ι → UncertaintyPoint B T) :
    (∑ k ∈ s, f k).pv = ∑ k ∈ s, (f k).pv := by induction s using Finset.cons_induction <;> simp [*]

/-- Pointwise Jensen inequality at zero budgets for scenario-independent battery mode `fun _ ↦ w`:
`aroLpRecourse G U 0 0 x w ≤ arsoLpRecourse G sc U 0 x (fun _ ↦ w)`. -/
theorem aroLpRecourse_zero_le_arsoLpRecourse_zero [Fintype B] [Fintype L] [DecidableEq B]
    [Fintype S] (G : DistributionGrid B L T R) (sc : ScenarioEnsemble B S T)
    (U : ForecastDeviation B T) (x : InvestmentPlan B) (w : B → Fin T → ℝ)
    (hw : Optimization.IsProbWeights sc.prob) (hq : ∀ s : S, sc.loadQ s = G.loadQ)
    (hp : ∀ s : S, sc.gridPrice s = G.gridPrice)
    (hPL : ∀ i t, 0 < U.devPL i t ∧ U.devPL i t ≤ U.nomPL i t)
    (hPV : ∀ t, 0 < U.devPV t ∧ U.devPV t ≤ U.nomPV t)
    (hNomPV : U.nomPV = ∑ s : S, sc.prob s • sc.pvAvail s)
    (hDom : ∀ s : S, (⟨U.nomPL, sc.pvAvail s⟩ : UncertaintyPoint B T) ∈
      feasibleUncertaintyDomain G x w) :
    aroLpRecourse G U 0 0 x w ≤ arsoLpRecourse G sc U 0 x (fun _ ↦ w) := by
  let ξ : S → UncertaintyPoint B T := fun s ↦ ⟨U.nomPL, sc.pvAvail s⟩
  have hExp : Optimization.scenarioExpectation sc.prob ξ = ⟨U.nomPL, U.nomPV⟩ := by
    rw [Optimization.scenarioExpectation_apply]; ext i t
    · simp [ξ, ← Finset.sum_mul, hw.sum_eq_one]
    · simp [ξ, hNomPV]
  have hJensen := Optimization.finite_jensen_scenarioExpectation
    (convexOn_lpRecourse G x w) hw hDom
  rw [hExp] at hJensen
  have hAro : aroLpRecourse G U 0 0 x w = lpRecourse (G.withLoadsAndPv U.nomPL U.nomPV) x w := by
    rw [aroLpRecourse_apply, decomposedBudgetedSet_zero_eq_singleton hPL hPV,
      Set.image_singleton, csSup_singleton]
  have hArso : arsoLpRecourse G sc U 0 x (fun _ ↦ w) =
      ∑ s : S, sc.prob s * lpRecourse (G.withLoadsAndPv U.nomPL (sc.pvAvail s)) x w := by
    rw [arsoLpRecourse_apply, decomposedLoadSet_zero_eq_singleton hPL, Set.image_singleton,
      csSup_singleton]
    exact Finset.sum_congr rfl fun s _ ↦ by
      rw [DistributionGrid.withLoadAndScenarioPv_eq_withLoadsAndPv G U.nomPL sc s (hq s) (hp s)]
  rw [hAro, hArso]; exact hJensen

private noncomputable def avgDispatch {B L : Type*} {T : ℕ} {S : Type*} [Fintype S]
    (prob : S → ℝ) (y : S → DispatchSchedule B L T) : DispatchSchedule B L T where
  pg i t := ∑ s : S, prob s * (y s).pg i t; pv i t := ∑ s : S, prob s * (y s).pv i t
  ch i t := ∑ s : S, prob s * (y s).ch i t; ds i t := ∑ s : S, prob s * (y s).ds i t
  soc i t := ∑ s : S, prob s * (y s).soc i t; w i t := ∑ s : S, prob s * (y s).w i t
  v i t := ∑ s : S, prob s * (y s).v i t; angle i t := ∑ s : S, prob s * (y s).angle i t
  qg i t := ∑ s : S, prob s * (y s).qg i t; lineP l t := ∑ s : S, prob s * (y s).lineP l t
  lineQ l t := ∑ s : S, prob s * (y s).lineQ l t

private lemma avg_continuousDispatch_feasible [Fintype L] [DecidableEq B] [Fintype S]
    (G : DistributionGrid B L T R) (sc : ScenarioEnsemble B S T) (pl : B → Fin T → ℝ)
    (x : InvestmentPlan B) (y : S → DispatchSchedule B L T)
    (hw : Optimization.IsProbWeights sc.prob) (hq : ∀ s : S, sc.loadQ s = G.loadQ)
    (hp : ∀ s : S, sc.gridPrice s = G.gridPrice)
    (hy : ∀ s : S, IsContinuousDispatchFeasible (G.withLoadAndScenarioPv pl sc s) x (y s)) :
    IsContinuousDispatchFeasible (G.withLoadsAndPv pl (∑ s : S, sc.prob s • sc.pvAvail s)) x
      (avgDispatch sc.prob y) := by
  let pvAvg : Fin T → ℝ := ∑ s : S, sc.prob s • sc.pvAvail s
  let yAvg := avgDispatch sc.prob y
  have hConst : ∀ c : ℝ, (∑ s : S, sc.prob s * c) = c := fun c ↦ by
    rw [← Finset.sum_mul, hw.sum_eq_one, one_mul]
  have hLeConst : ∀ (f : S → ℝ) (c : ℝ), (∀ s, f s ≤ c) → (∑ s : S, sc.prob s * f s) ≤ c :=
    fun f c h ↦ (Finset.sum_le_sum fun s _ ↦ mul_le_mul_of_nonneg_left (h s) (hw.nonneg s)).trans_eq
      (hConst c)
  have hConstLe : ∀ (f : S → ℝ) (c : ℝ), (∀ s, c ≤ f s) → c ≤ ∑ s : S, sc.prob s * f s :=
    fun f c h ↦ (hConst c).symm.trans_le
      (Finset.sum_le_sum fun s _ ↦ mul_le_mul_of_nonneg_left (h s) (hw.nonneg s))
  have hy' : ∀ s : S, IsContinuousDispatchFeasible (G.withLoadsAndPv pl (sc.pvAvail s)) x (y s) :=
    fun s ↦ (DistributionGrid.withLoadAndScenarioPv_eq_withLoadsAndPv G pl sc s (hq s) (hp s)) ▸
      hy s
  have hF := fun s ↦ (isContinuousDispatchFeasible_iff _ _ _).mp (hy' s)
  rw [isContinuousDispatchFeasible_iff]
  refine ⟨fun i t ↦ ?_, fun i t ↦ ?_, fun i t ↦ hLeConst _ _ fun s ↦ (hF s).2.2.1 i t,
    fun i t ↦ ⟨hConstLe _ _ fun s ↦ ((hF s).2.2.2.1 i t).1,
      hLeConst _ _ fun s ↦ ((hF s).2.2.2.1 i t).2⟩,
    fun i t ↦ ⟨hConstLe _ _ fun s ↦ ((hF s).2.2.2.2.1 i t).1,
      hLeConst _ _ fun s ↦ ((hF s).2.2.2.2.1 i t).2⟩,
    fun l t ↦ ?_, fun l t r ↦ ?_, fun l t ↦ ?_,
    fun i t ↦ ⟨hConstLe _ _ fun s ↦ ((hF s).2.2.2.2.2.2.2.2.1 i t).1,
      hLeConst _ _ fun s ↦ ((hF s).2.2.2.2.2.2.2.2.1 i t).2⟩,
    fun i t ↦ ?_, fun i ht ↦ ?_, fun i t ht ↦ ?_,
    fun i t ↦ ⟨hConstLe _ _ fun s ↦ ((hF s).2.2.2.2.2.2.2.2.2.2.2.2.1 i t).1,
      hLeConst _ _ fun s ↦ ((hF s).2.2.2.2.2.2.2.2.2.2.2.2.1 i t).2⟩,
    fun i t ↦ ?_, fun i t ↦ ?_,
    fun i t ↦ hLeConst _ _ fun s ↦ (hF s).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 i t,
    fun i t ↦ Finset.sum_nonneg fun s _ ↦
      mul_nonneg (hw.nonneg s) ((hF s).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 i t),
    fun i t ↦ Finset.sum_nonneg fun s _ ↦
      mul_nonneg (hw.nonneg s) ((hF s).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 i t),
    fun i t ↦ Finset.sum_nonneg fun s _ ↦
      mul_nonneg (hw.nonneg s) ((hF s).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 i t),
    fun i t ↦ Finset.sum_nonneg fun s _ ↦
      mul_nonneg (hw.nonneg s) ((hF s).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 i t),
    fun i t ↦ Finset.sum_nonneg fun s _ ↦
      mul_nonneg (hw.nonneg s) ((hF s).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 i t),
    fun i t ↦ ⟨Finset.sum_nonneg fun s _ ↦
        mul_nonneg (hw.nonneg s) ((hF s).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 i t).1,
      hLeConst _ _ fun s ↦ ((hF s).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 i t).2⟩⟩
  · have hEq : ∀ s : S, (∑ l : L with G.fromBus l = i, (y s).lineP l t) -
        (∑ l : L with G.toBus l = i, (y s).lineP l t) =
        (y s).pg i t + (y s).pv i t - pl i t + (y s).ds i t - (y s).ch i t := fun s ↦ by
      have h := (hF s).1 i t
      rw [filter_fromBus_withLoadsAndPv, filter_toBus_withLoadsAndPv, netActiveInj_apply,
        DistributionGrid.withLoadsAndPv_loadP] at h
      exact h
    dsimp only [yAvg, avgDispatch, netActiveInj_apply, DistributionGrid.withLoadsAndPv_loadP]
    rw [filter_fromBus_withLoadsAndPv, filter_toBus_withLoadsAndPv,
      Finset.sum_comm (f := fun l s ↦ sc.prob s * (y s).lineP l t),
      Finset.sum_comm (f := fun l s ↦ sc.prob s * (y s).lineP l t), ← Finset.sum_sub_distrib]
    have hLhs : (∑ s : S, ((∑ l : L with G.fromBus l = i, sc.prob s * (y s).lineP l t) -
        ∑ l : L with G.toBus l = i, sc.prob s * (y s).lineP l t)) =
        ∑ s : S, sc.prob s * ((y s).pg i t + (y s).pv i t - pl i t + (y s).ds i t - (y s).ch i t) :=
      Finset.sum_congr rfl fun s _ ↦ by rw [← Finset.mul_sum, ← Finset.mul_sum, ← mul_sub, hEq s]
    rw [hLhs]; simp only [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    rw [hConst (pl i t)]
  · have hEq : ∀ s : S, (∑ l : L with G.fromBus l = i, (y s).lineQ l t) -
        (∑ l : L with G.toBus l = i, (y s).lineQ l t) = (y s).qg i t - G.loadQ i t := fun s ↦ by
      have h := (hF s).2.1 i t
      rw [filter_fromBus_withLoadsAndPv, filter_toBus_withLoadsAndPv, netReactiveInj_apply,
        DistributionGrid.withLoadsAndPv_loadQ] at h
      exact h
    dsimp only [yAvg, avgDispatch, netReactiveInj_apply, DistributionGrid.withLoadsAndPv_loadQ]
    rw [filter_fromBus_withLoadsAndPv, filter_toBus_withLoadsAndPv,
      Finset.sum_comm (f := fun l s ↦ sc.prob s * (y s).lineQ l t),
      Finset.sum_comm (f := fun l s ↦ sc.prob s * (y s).lineQ l t), ← Finset.sum_sub_distrib]
    have hLhs : (∑ s : S, ((∑ l : L with G.fromBus l = i, sc.prob s * (y s).lineQ l t) -
        ∑ l : L with G.toBus l = i, sc.prob s * (y s).lineQ l t)) =
        ∑ s : S, sc.prob s * ((y s).qg i t - G.loadQ i t) :=
      Finset.sum_congr rfl fun s _ ↦ by rw [← Finset.mul_sum, ← Finset.mul_sum, ← mul_sub, hEq s]
    rw [hLhs]; simp_rw [mul_sub, Finset.sum_sub_distrib, hConst (G.loadQ i t)]
  · dsimp only [yAvg, avgDispatch, DistributionGrid.withLoadsAndPv_toBus,
      DistributionGrid.withLoadsAndPv_fromBus, DistributionGrid.withLoadsAndPv_lineRes,
      DistributionGrid.withLoadsAndPv_lineReact]
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun s _ ↦ ?_; have hOhm := (hF s).2.2.2.2.2.1 l t
    simp only [DistributionGrid.withLoadsAndPv_toBus, DistributionGrid.withLoadsAndPv_fromBus,
      DistributionGrid.withLoadsAndPv_lineRes, DistributionGrid.withLoadsAndPv_lineReact] at hOhm
    rw [hOhm]; ring
  · dsimp only [yAvg, avgDispatch, DistributionGrid.withLoadsAndPv_thermA,
      DistributionGrid.withLoadsAndPv_thermB, DistributionGrid.withLoadsAndPv_thermC,
      DistributionGrid.withLoadsAndPv_lineSmax]
    rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib,
      ← hConst (G.lineSmax l * G.thermC r), ← Finset.sum_add_distrib]
    refine Finset.sum_nonpos fun s _ ↦ ?_; have hTh := (hF s).2.2.2.2.2.2.1 l t r
    simp only [DistributionGrid.withLoadsAndPv_thermA, DistributionGrid.withLoadsAndPv_thermB,
      DistributionGrid.withLoadsAndPv_thermC, DistributionGrid.withLoadsAndPv_lineSmax] at hTh
    linarith [mul_le_mul_of_nonneg_left hTh (hw.nonneg s)]
  · dsimp only [yAvg, avgDispatch, DistributionGrid.withLoadsAndPv_fromBus,
      DistributionGrid.withLoadsAndPv_toBus, DistributionGrid.withLoadsAndPv_lineReact,
      DistributionGrid.withLoadsAndPv_lineRes]
    rw [← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun s _ ↦ ?_; have hAng := (hF s).2.2.2.2.2.2.2.1 l t
    simp only [DistributionGrid.withLoadsAndPv_fromBus, DistributionGrid.withLoadsAndPv_toBus,
      DistributionGrid.withLoadsAndPv_lineReact, DistributionGrid.withLoadsAndPv_lineRes] at hAng
    rw [← mul_sub, hAng]; ring
  · dsimp only [yAvg, avgDispatch, pvAvg, DistributionGrid.withLoadsAndPv_pvAvail]
    rw [Finset.sum_apply, Finset.sum_mul]; refine Finset.sum_le_sum fun s _ ↦ ?_
    have hPv := (hF s).2.2.2.2.2.2.2.2.2.1 i t
    simp only [DistributionGrid.withLoadsAndPv_pvAvail] at hPv
    simpa only [Pi.smul_apply, smul_eq_mul, mul_assoc] using
      mul_le_mul_of_nonneg_left hPv (hw.nonneg s)
  · dsimp only [yAvg, avgDispatch, DistributionGrid.withLoadsAndPv_socInit,
      DistributionGrid.withLoadsAndPv_effCh, DistributionGrid.withLoadsAndPv_effDs,
      DistributionGrid.withLoadsAndPv_deltaT]
    rw [← hConst (G.socInit * x.gammaBat i), Finset.mul_sum, Finset.sum_div,
      ← Finset.sum_sub_distrib, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ ↦ ?_; have hS0 := (hF s).2.2.2.2.2.2.2.2.2.2.1 i ht
    simp only [DistributionGrid.withLoadsAndPv_socInit, DistributionGrid.withLoadsAndPv_effCh,
      DistributionGrid.withLoadsAndPv_effDs, DistributionGrid.withLoadsAndPv_deltaT] at hS0
    rw [hS0]; ring
  · dsimp only [yAvg, avgDispatch, DistributionGrid.withLoadsAndPv_effCh,
      DistributionGrid.withLoadsAndPv_effDs, DistributionGrid.withLoadsAndPv_deltaT]
    rw [Finset.mul_sum, Finset.sum_div, ← Finset.sum_sub_distrib, Finset.sum_mul,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ ↦ ?_; have hSS := (hF s).2.2.2.2.2.2.2.2.2.2.2.1 i t ht
    simp only [DistributionGrid.withLoadsAndPv_effCh, DistributionGrid.withLoadsAndPv_effDs,
      DistributionGrid.withLoadsAndPv_deltaT] at hSS
    rw [hSS]; ring
  · dsimp only [yAvg, avgDispatch, DistributionGrid.withLoadsAndPv_maxBatPower]; rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun s _ ↦ ?_
    have hCh := (hF s).2.2.2.2.2.2.2.2.2.2.2.2.2.1 i t
    simp only [DistributionGrid.withLoadsAndPv_maxBatPower] at hCh
    linarith [mul_le_mul_of_nonneg_left hCh (hw.nonneg s)]
  · dsimp only [yAvg, avgDispatch, DistributionGrid.withLoadsAndPv_maxBatPower]
    have hRhs : G.maxBatPower * (1 - ∑ s : S, sc.prob s * (y s).w i t) -
        G.maxBatPower * (1 - x.nuBat i) = ∑ s : S, sc.prob s *
          (G.maxBatPower * (1 - (y s).w i t) - G.maxBatPower * (1 - x.nuBat i)) := by
      have h1 : (∑ s : S, sc.prob s * (G.maxBatPower * (1 - (y s).w i t) -
          G.maxBatPower * (1 - x.nuBat i))) = (∑ s : S, sc.prob s * (G.maxBatPower * x.nuBat i))
          - G.maxBatPower * (∑ s : S, sc.prob s * (y s).w i t) := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun s _ ↦ by ring
      rw [h1, hConst]; ring
    rw [hRhs]; exact Finset.sum_le_sum fun s _ ↦ mul_le_mul_of_nonneg_left (by
      simpa only [DistributionGrid.withLoadsAndPv_maxBatPower] using
        (hF s).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 i t) (hw.nonneg s)

private lemma purify_lossless_bess_dispatch [Fintype B] [Fintype L] [DecidableEq B]
    {G : DistributionGrid B L T R} {x : InvestmentPlan B} {y : DispatchSchedule B L T}
    (hx : IsInvestmentFeasible G x) (hy : IsContinuousDispatchFeasible G x y)
    (heffCh : G.effCh = 1) (heffDs : G.effDs = 1) (hbatOp : 0 ≤ G.batOpCost) :
    ∃ y' : DispatchSchedule B L T,
      IsDispatchFeasible G x y' ∧ totalOpCost G y' ≤ totalOpCost G y := by
  classical
  let ch' : B → Fin T → ℝ := fun i t ↦ max (y.ch i t - y.ds i t) 0
  let ds' : B → Fin T → ℝ := fun i t ↦ max (y.ds i t - y.ch i t) 0
  let w' : B → Fin T → ℝ := fun i t ↦ if 0 < y.ch i t - y.ds i t then 1 else 0
  let y' : DispatchSchedule B L T := { y with ch := ch', ds := ds', w := w' }
  have hDiff : ∀ i t, ch' i t - ds' i t = y.ch i t - y.ds i t := fun i t ↦ by
    dsimp only [ch', ds']
    rcases le_total (y.ds i t) (y.ch i t) with h | h
    · rw [max_eq_left (sub_nonneg.mpr h), max_eq_right (sub_nonpos.mpr h), sub_zero]
    · rw [max_eq_right (sub_nonpos.mpr h), max_eq_left (sub_nonneg.mpr h), zero_sub, neg_sub]
  rw [isInvestmentFeasible_iff] at hx; rw [isContinuousDispatchFeasible_iff] at hy
  rcases hy with ⟨hp, hq, hpg, hqg, hv, hohm, hth, hang, hangB, hpv, hsoc0, hsocS, hsocB, hch, hds,
    hwLe, hpg0, hpv0, hch0, hds0, hsoc00, hw01⟩
  have hDsLe : ∀ i t, ds' i t ≤ y.ds i t := fun i t ↦ max_le (by linarith [hch0 i t]) (hds0 i t)
  have hPB0 : ∀ i t, 0 < y.ch i t - y.ds i t → x.nuBat i = 1 ∧ 0 ≤ G.maxBatPower :=
    fun i t hpos ↦ by
    have hchPos : 0 < y.ch i t := by linarith [hds0 i t]
    have hchB := hch i t; have hw0 := (hw01 i t).1
    have hnuOne : x.nuBat i = 1 := (hx.2.1 i).resolve_left fun h0 ↦ by
      have hweq : y.w i t = 0 := le_antisymm (h0 ▸ hwLe i t) hw0
      rw [hweq, mul_zero] at hchB; linarith
    have hwPos : 0 < y.w i t := lt_of_le_of_ne hw0 fun h0 ↦ by
      rw [← h0, mul_zero] at hchB; linarith
    exact ⟨hnuOne, by nlinarith⟩
  refine ⟨y', ⟨?_, fun i t ↦ ?_⟩, ?_⟩
  · rw [isContinuousDispatchFeasible_iff]
    refine ⟨fun i t ↦ ?_, hq, hpg, hqg, hv, hohm, hth, hang, hangB, hpv,
      fun i ht ↦ ?_, fun i t ht ↦ ?_, hsocB, fun i t ↦ ?_, fun i t ↦ ?_, fun i t ↦ ?_,
      hpg0, hpv0, fun i t ↦ le_max_right _ _, fun i t ↦ le_max_right _ _, hsoc00, fun i t ↦ ?_⟩
    · have h1 := hp i t; simp only [y', netActiveInj_apply] at h1 ⊢; linarith [hDiff i t]
    · have h1 := hsoc0 i ht; dsimp only [y'] at h1 ⊢
      rw [heffCh, heffDs, one_mul, div_one] at h1 ⊢; rw [hDiff]; exact h1
    · have h1 := hsocS i t ht; dsimp only [y'] at h1 ⊢
      rw [heffCh, heffDs, one_mul, div_one] at h1 ⊢; rw [hDiff]; exact h1
    · dsimp only [y', ch', w']; split_ifs with hpos
      · obtain ⟨_, hPB⟩ := hPB0 i t hpos; rw [mul_one, max_eq_left hpos.le]
        have := (mul_le_mul_of_nonneg_left (hw01 i t).2 hPB).trans_eq (mul_one _)
        linarith [hch i t, hds0 i t]
      · rw [mul_zero, max_eq_right (not_lt.mp hpos)]
    · dsimp only [y', ds', w']; split_ifs with hpos
      · rw [(hPB0 i t hpos).1, sub_self, max_eq_right (by linarith)]
      · rw [sub_zero, mul_one]; have hdsB := hds i t
        rcases (hx.2.1 i) with hnu0 | hnu1
        · have hweq : y.w i t = 0 := le_antisymm (hnu0 ▸ hwLe i t) (hw01 i t).1
          rw [hnu0, hweq, sub_zero, mul_one, sub_self] at hdsB
          have hdseq : y.ds i t = 0 := le_antisymm hdsB (hds0 i t)
          rw [hnu0, sub_zero, mul_one, sub_self, hdseq, max_le_iff]
          exact ⟨by linarith [hch0 i t], le_refl 0⟩
        · rw [hnu1, sub_self, mul_zero, sub_zero] at hdsB ⊢
          rcases le_total 0 G.maxBatPower with hPB | hPB
          · have hUB : G.maxBatPower * (1 - y.w i t) ≤ G.maxBatPower :=
              (mul_le_mul_of_nonneg_left (by linarith [(hw01 i t).1]) hPB).trans_eq (mul_one _)
            exact (hDsLe i t).trans (hdsB.trans hUB)
          · have hPB0' : G.maxBatPower = 0 := le_antisymm hPB (by
              by_contra hlt; push Not at hlt
              have h1 := hch i t; have h2 := hdsB; nlinarith [hch0 i t, hds0 i t, hw01 i t])
            rw [hPB0', zero_mul] at hdsB; rw [hPB0']
            have hds0' : y.ds i t = 0 := le_antisymm hdsB (hds0 i t)
            rw [hds0', max_le_iff]; exact ⟨by linarith [hch0 i t], le_refl 0⟩
    · dsimp only [y', w']; split_ifs with hpos
      · rw [(hPB0 i t hpos).1]
      · exact (hx.2.1 i).nonneg
    · dsimp only [y', w']; split_ifs <;> norm_num
  · dsimp only [y', w']; split_ifs
    · exact Optimization.isBinary_one
    · exact Optimization.isBinary_zero
  · rw [totalOpCost_eq, totalOpCost_eq]
    refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun t _ ↦ ?_
    simp only [slotOpCost_apply, y']
    linarith [mul_le_mul_of_nonneg_left (hDsLe i t) hbatOp]

/-- Optimal-value Jensen inequality at zero budgets (`ARO_LP(0, 0) ≤ ARSO_LP(0)`) under lossless
battery efficiency (`G.effCh = 1`, `G.effDs = 1`, `0 ≤ G.batOpCost`): averaging feasible scenario
dispatches over `sc.prob` and purifying fractional battery modes yields a feasible nominal
schedule with cost at most the scenario-expected ARSO objective. -/
theorem aroLpVal_zero_le_arsoLpVal_zero [Fintype B] [Fintype L] [DecidableEq B] [Fintype S]
    (G : DistributionGrid B L T R) (sc : ScenarioEnsemble B S T) (U : ForecastDeviation B T)
    (hw : Optimization.IsProbWeights sc.prob) (hq : ∀ s : S, sc.loadQ s = G.loadQ)
    (hp : ∀ s : S, sc.gridPrice s = G.gridPrice)
    (hPL : ∀ i t, 0 < U.devPL i t ∧ U.devPL i t ≤ U.nomPL i t)
    (hPV : ∀ t, 0 < U.devPV t ∧ U.devPV t ≤ U.nomPV t)
    (hNomPV : U.nomPV = ∑ s : S, sc.prob s • sc.pvAvail s)
    (heffCh : G.effCh = 1) (heffDs : G.effDs = 1) (hbatOp : 0 ≤ G.batOpCost)
    (hNeArso : (ArsoMasterDomain G sc U 0).Nonempty) :
    aroLpVal G U 0 0 ≤ arsoLpVal G sc U 0 := by
  rw [aroLpVal_zero_eq_detLpOptimalValue G U hPL hPV, detLpOptimalValue_eq_detOptimalValue,
    arsoLpVal_eq]
  obtain ⟨⟨x₀, w₀⟩, hp₀⟩ := hNeArso
  refine le_csInf ⟨arsoLpObj G sc U 0 x₀ w₀, (x₀, w₀), hp₀, rfl⟩ ?_
  rintro z ⟨⟨x, w⟩, hpArso, rfl⟩
  rw [mem_arsoMasterDomain_iff, decomposedLoadSet_zero_eq_singleton hPL] at hpArso
  have hArsoEq : arsoLpObj G sc U 0 x w =
      totalInvCost G x + ∑ s : S, sc.prob s * lpRecourse (G.withLoadAndScenarioPv U.nomPL sc s) x
        (w s) := by
    rw [arsoLpObj_apply, arsoLpRecourse_apply, decomposedLoadSet_zero_eq_singleton hPL,
      Set.image_singleton, csSup_singleton]
  rw [hArsoEq]; refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  let δ : ℝ := ε / ((∑ s : S, sc.prob s) + 1)
  have hδ : 0 < δ := div_pos hε (by linarith [hw.sum_eq_one])
  have hScen : ∀ s : S, ∃ y, IsContinuousDispatchFeasible (G.withLoadAndScenarioPv U.nomPL sc s) x y
      ∧ y.w = w s ∧ totalOpCost (G.withLoadAndScenarioPv U.nomPL sc s) y <
        lpRecourse (G.withLoadAndScenarioPv U.nomPL sc s) x (w s) + δ := fun s ↦ by
    obtain ⟨y₀, hy₀, hyw₀⟩ := hpArso.2.2 U.nomPL (Set.mem_singleton _) s
    have hNeS : { r : ℝ | ∃ y, IsContinuousDispatchFeasible (G.withLoadAndScenarioPv U.nomPL sc s) x
        y ∧ y.w = w s ∧ totalOpCost (G.withLoadAndScenarioPv U.nomPL sc s) y = r }.Nonempty :=
      ⟨_, y₀, hy₀, hyw₀, rfl⟩
    obtain ⟨r, ⟨y, hy, hyw, rfl⟩, hrLt⟩ := Real.lt_sInf_add_pos hNeS hδ
    exact ⟨y, hy, hyw, hrLt⟩
  choose y hyFeas _ hyLt using hScen
  have hAvg := avg_continuousDispatch_feasible G sc U.nomPL x y hw hq hp hyFeas
  rw [← hNomPV] at hAvg
  obtain ⟨y', hy'Feas, hy'Cost⟩ := purify_lossless_bess_dispatch
    ((isInvestmentFeasible_withLoadsAndPv_iff G U.nomPL U.nomPV x).mpr hpArso.1) hAvg
    heffCh heffDs hbatOp
  have hDetLe : detOptimalValue (G.withLoadsAndPv U.nomPL U.nomPV) ≤
      detObj (G.withLoadsAndPv U.nomPL U.nomPV) x y' := by
    rw [detOptimalValue_def]
    refine csInf_le ?_ ⟨x, y', ⟨(isInvestmentFeasible_withLoadsAndPv_iff _ _ _ _).mpr hpArso.1,
      hy'Feas⟩, rfl⟩
    let Gnom := G.withLoadsAndPv U.nomPL U.nomPV
    refine ⟨(∑ i : B, busInvLower Gnom i) + ∑ i : B, ∑ t : Fin T,
      pvCapBound Gnom (fun t ↦ |Gnom.pvAvail t|) (max |Gnom.capMin| |Gnom.capMax|) i t, ?_⟩
    rintro _ ⟨x', y'', hxy, rfl⟩; rw [isDetFeasible_iff, isDispatchFeasible_iff] at hxy
    rw [detObj_eq]
    have hop := (totalOpCost_mem_Icc_of_abs_le hxy.2.1 rfl rfl rfl rfl rfl (fun _ ↦ le_refl _)
      (fun i ↦ abs_gamma_le_of_binary (hxy.1.1 i).nonneg (hxy.1.1 i).le_one
        (hxy.1.2.2.1 i).1 (hxy.1.2.2.1 i).2)
      (fun i ↦ ⟨(hxy.1.2.1 i).nonneg, (hxy.1.2.1 i).le_one⟩)).1
    linarith [sum_busInvLower_le hxy.1]
  have hAvgCost : totalOpCost (G.withLoadsAndPv U.nomPL U.nomPV) (avgDispatch sc.prob y) =
      ∑ s : S, sc.prob s * totalOpCost (G.withLoadAndScenarioPv U.nomPL sc s) (y s) := by
    simp only [totalOpCost_eq, slotOpCost_apply, avgDispatch,
      DistributionGrid.withLoadsAndPv_gridPrice, DistributionGrid.withLoadsAndPv_pvOpCost,
      DistributionGrid.withLoadsAndPv_batOpCost, DistributionGrid.withLoadAndScenarioPv_gridPrice,
      DistributionGrid.withLoadAndScenarioPv_pvOpCost,
      DistributionGrid.withLoadAndScenarioPv_batOpCost, hp]
    have hLhs : (∑ i : B, ∑ t : Fin T, (G.gridPrice i t * (∑ s : S, sc.prob s * (y s).pg i t) +
        G.pvOpCost * (∑ s : S, sc.prob s * (y s).pv i t) +
        G.batOpCost * (∑ s : S, sc.prob s * (y s).ds i t))) = ∑ i : B, ∑ t : Fin T, ∑ s : S,
        sc.prob s * (G.gridPrice i t * (y s).pg i t + G.pvOpCost * (y s).pv i t +
          G.batOpCost * (y s).ds i t) :=
      Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun t _ ↦ by
        simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun s _ ↦ by ring
    rw [hLhs, Finset.sum_comm]
    have hStep : (∑ t : Fin T, ∑ i : B, ∑ s : S, sc.prob s * (G.gridPrice i t * (y s).pg i t +
        G.pvOpCost * (y s).pv i t + G.batOpCost * (y s).ds i t)) = ∑ s : S, ∑ i : B, ∑ t : Fin T,
        sc.prob s * (G.gridPrice i t * (y s).pg i t + G.pvOpCost * (y s).pv i t +
          G.batOpCost * (y s).ds i t) := by
      conv_lhs => arg 2; ext t; rw [Finset.sum_comm]
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun s _ ↦ Finset.sum_comm
    rw [hStep]; exact Finset.sum_congr rfl fun s _ ↦ by simp_rw [Finset.mul_sum]
  have hSumLe : (∑ s : S, sc.prob s * totalOpCost (G.withLoadAndScenarioPv U.nomPL sc s) (y s)) ≤
      (∑ s : S, sc.prob s * lpRecourse (G.withLoadAndScenarioPv U.nomPL sc s) x (w s)) + ε := by
    have h1 := Finset.sum_le_sum fun s (_ : s ∈ Finset.univ) ↦
      mul_le_mul_of_nonneg_left (hyLt s).le (hw.nonneg s)
    simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul] at h1
    have hδLe : (∑ s : S, sc.prob s) * δ ≤ ε := by
      dsimp only [δ]; rw [mul_div_assoc', div_le_iff₀ (by linarith [hw.sum_eq_one])]
      nlinarith [hw.sum_eq_one]
    linarith
  rw [detObj_eq, totalInvCost_withLoadsAndPv_eq] at hDetLe; linarith

/-- Adaptive four-model LP-recourse conservatism and Jensen hierarchy at arbitrary budgets
`0 ≤ βpl`, `0 ≤ βpv`: `ARO_LP(0, 0) ≤ ARSO_LP(0) ≤ ARSO_LP(βpl) ≤ ARO_LP(βpl, βpv)`. -/
theorem adaptive_lp_hierarchy [Fintype B] [Fintype L] [DecidableEq B] [Fintype S]
    (G : DistributionGrid B L T R) (sc : ScenarioEnsemble B S T) (U : ForecastDeviation B T)
    (βpl βpv : ℝ) (hw : Optimization.IsProbWeights sc.prob)
    (hq : ∀ s : S, sc.loadQ s = G.loadQ) (hp : ∀ s : S, sc.gridPrice s = G.gridPrice)
    (hPL : ∀ i t, 0 < U.devPL i t ∧ U.devPL i t ≤ U.nomPL i t)
    (hPV : ∀ t, 0 < U.devPV t ∧ U.devPV t ≤ U.nomPV t)
    (hNomPV : U.nomPV = ∑ s : S, sc.prob s • sc.pvAvail s)
    (hpv : ∀ s : S, sc.pvAvail s ∈ decomposedPvSet U βpv) (hβpl : 0 ≤ βpl)
    (heffCh : G.effCh = 1) (heffDs : G.effDs = 1) (hbatOp : 0 ≤ G.batOpCost)
    (hNeAro : (AroMasterDomain G U βpl βpv).Nonempty) :
    aroLpVal G U 0 0 ≤ arsoLpVal G sc U 0 ∧ arsoLpVal G sc U 0 ≤ arsoLpVal G sc U βpl ∧
      arsoLpVal G sc U βpl ≤ aroLpVal G U βpl βpv := by
  have hNeArsoβ : (ArsoMasterDomain G sc U βpl).Nonempty := by
    obtain ⟨⟨x, w⟩, hpAro⟩ := hNeAro
    refine ⟨(x, fun _ ↦ w), hpAro.1, fun _ ↦ hpAro.2.1, fun pl hpl s ↦ ?_⟩
    rw [DistributionGrid.withLoadAndScenarioPv_eq_withLoadsAndPv G pl sc s (hq s) (hp s)]
    exact hpAro.2.2 ⟨pl, sc.pvAvail s⟩ ((mem_decomposedBudgetedSet_iff).mpr ⟨hpl, hpv s⟩)
  have hNeArso0 : (ArsoMasterDomain G sc U 0).Nonempty := by
    obtain ⟨p, hp'⟩ := hNeArsoβ
    exact ⟨p, hp'.1, hp'.2.1, fun pl hpl s ↦ hp'.2.2 pl (decomposedLoadSet_mono hβpl hpl) s⟩
  refine ⟨aroLpVal_zero_le_arsoLpVal_zero G sc U hw hq hp hPL hPV hNomPV heffCh heffDs hbatOp
      hNeArso0,
    arsoLpVal_mono_budget G sc U ⟨U.nomPL, nomPL_mem_decomposedLoadSet hPL (le_refl 0)⟩
      hw.nonneg hβpl hNeArsoβ,
    arsoLpVal_le_aroLpVal_of_scenarios_mem G sc U βpl βpv hw hq hp hpv hNeAro⟩

/-- Five-model LP-recourse conservatism and Jensen hierarchy when static SRO is also feasible:
`ARO_LP(0, 0) ≤ ARSO_LP(0) ≤ ARSO_LP(βpl) ≤ ARO_LP(βpl, βpv) ≤ SRO_LP(βpl, βpv)`. -/
theorem five_model_lp_hierarchy [Fintype B] [Fintype L] [DecidableEq B] [Fintype S]
    (G : DistributionGrid B L T R) (sc : ScenarioEnsemble B S T) (U : ForecastDeviation B T)
    (βpl βpv : ℝ) (hw : Optimization.IsProbWeights sc.prob)
    (hq : ∀ s : S, sc.loadQ s = G.loadQ) (hp : ∀ s : S, sc.gridPrice s = G.gridPrice)
    (hPL : ∀ i t, 0 < U.devPL i t ∧ U.devPL i t ≤ U.nomPL i t)
    (hPV : ∀ t, 0 < U.devPV t ∧ U.devPV t ≤ U.nomPV t)
    (hNomPV : U.nomPV = ∑ s : S, sc.prob s • sc.pvAvail s)
    (hpv : ∀ s : S, sc.pvAvail s ∈ decomposedPvSet U βpv) (hβpl : 0 ≤ βpl) (hβpv : 0 ≤ βpv)
    (heffCh : G.effCh = 1) (heffDs : G.effDs = 1) (hbatOp : 0 ≤ G.batOpCost)
    (hNeSro : ∃ x w z, IsSroLpFeasible G U βpl βpv x w z) :
    aroLpVal G U 0 0 ≤ arsoLpVal G sc U 0 ∧ arsoLpVal G sc U 0 ≤ arsoLpVal G sc U βpl ∧
      arsoLpVal G sc U βpl ≤ aroLpVal G U βpl βpv ∧
      aroLpVal G U βpl βpv ≤ sroLpVal G U βpl βpv := by
  have hNeAro : (AroMasterDomain G U βpl βpv).Nonempty := by
    obtain ⟨x, w, z, h⟩ := hNeSro
    exact ⟨(x, w), h.1, h.2.1, fun u hu ↦ ⟨DispatchSchedule.ofContinuous w z, h.2.2 u hu,
      DispatchSchedule.ofContinuous_w w z⟩⟩
  have hAdapt := adaptive_lp_hierarchy G sc U βpl βpv hw hq hp hPL hPV hNomPV hpv hβpl
    heffCh heffDs hbatOp hNeAro
  exact ⟨hAdapt.1, hAdapt.2.1, hAdapt.2.2,
    aroLpVal_le_sroLpVal G U βpl βpv
      ⟨⟨U.nomPL, U.nomPV⟩, nom_mem_decomposedBudgetedSet hPL hPV hβpl hβpv⟩ hNeSro⟩

end ConvexityAndHierarchy

/-! ### 3. Non-Vacuity Witness on a Two-Bus Distribution Network -/

section Witness

private noncomputable def wGrid : DistributionGrid (Fin 2) (Fin 1) 2 (Fin 4) where
  fromBus := Optimization.radialFrom 1; toBus := Optimization.radialTo 1
  lineRes := ![1 / 100]; lineReact := ![1 / 100]
  thermA := ![1, -1, 0, 0]; thermB := ![0, 0, 1, -1]; thermC := ![-1, -1, -1, -1]
  lineSmax := ![10]; loadP := ![ ![1, 1], ![2, 2] ]; loadQ := ![ ![0, 0], ![0, 0] ]
  genPmax := ![10, 0]; genQmin := ![-10, 0]; genQmax := ![10, 0]
  voltMin := ![3 / 4, 3 / 4]; voltMax := ![5 / 4, 5 / 4]
  angleMin := ![-1, -1]; angleMax := ![1, 1]; pvAvail := ![2, 1]
  socMin := 1 / 5; socMax := 1; socInit := 1 / 2; effCh := 1; effDs := 1
  maxBatPower := 2; deltaT := 1; capMin := 1 / 2; capMax := 5; maxPvCount := 1; maxBatCount := 1
  pvMargCost := ![100, 100]; pvInstCost := ![50, 50]; batMargCost := ![80, 80]
  batInstCost := ![40, 40]; gridPrice := ![ ![10, 20], ![10, 20] ]; pvOpCost := 1; batOpCost := 2

private noncomputable def wForecast : ForecastDeviation (Fin 2) 2 where
  nomPL := ![ ![1, 1], ![2, 2] ]; devPL := ![ ![1 / 2, 1 / 2], ![1, 1] ]
  nomPV := ![2, 1]; devPV := ![1, 1 / 2]

private def wPlan : InvestmentPlan (Fin 2) where
  nuPv := ![0, 1]; nuBat := ![0, 1]; gammaPv := ![0, 1]; gammaBat := ![0, 2]

private def wMode : Fin 2 → Fin 2 → ℝ := ![ ![0, 0], ![1, 0] ]

private lemma wPlan_feasible : IsInvestmentFeasible wGrid wPlan := by
  refine ⟨fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_, ?_, fun i ↦ ?_, ?_⟩
  · fin_cases i <;> [exact Optimization.isBinary_zero; exact Optimization.isBinary_one]
  · fin_cases i <;> [exact Optimization.isBinary_zero; exact Optimization.isBinary_one]
  · fin_cases i <;> simp [wGrid, wPlan]; norm_num
  · simp [wGrid, wPlan, Fin.sum_univ_two]
  · fin_cases i <;> simp [wGrid, wPlan]; norm_num
  · simp [wGrid, wPlan, Fin.sum_univ_two]

private lemma wMode_binary : ∀ i t, Optimization.IsBinary (wMode i t) := fun i t ↦ by
  fin_cases i <;> fin_cases t <;>
    first | exact Optimization.isBinary_zero | exact Optimization.isBinary_one

private lemma wAroMaster_mem : (wPlan, wMode) ∈ AroMasterDomain wGrid wForecast 1 1 := by
  refine ⟨wPlan_feasible, wMode_binary, fun u hu ↦ ?_⟩
  rw [mem_decomposedBudgetedSet_iff, mem_decomposedLoadSet_iff, mem_decomposedPvSet_iff] at hu
  rcases hu with ⟨⟨_, hplBox, _⟩, hpv0, hpvBox, _⟩
  have hBnd : (1 / 2 ≤ u.pl 0 0 ∧ u.pl 0 0 ≤ 3 / 2) ∧ (1 / 2 ≤ u.pl 0 1 ∧ u.pl 0 1 ≤ 3 / 2) ∧
      (1 ≤ u.pl 1 0 ∧ u.pl 1 0 ≤ 3) ∧ (1 ≤ u.pl 1 1 ∧ u.pl 1 1 ≤ 3) ∧ 1 ≤ u.pv 0 := by
    have a00 := abs_le.mp (hplBox 0 0); have a01 := abs_le.mp (hplBox 0 1)
    have a10 := abs_le.mp (hplBox 1 0); have a11 := abs_le.mp (hplBox 1 1)
    have p0 := (abs_le.mp (hpvBox 0)).1
    simp only [wForecast, Matrix.cons_val_zero, Matrix.cons_val_one] at a00 a01 a10 a11 p0
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩,
      ⟨by linarith, by linarith⟩, by linarith⟩
  let y : DispatchSchedule (Fin 2) (Fin 1) 2 := {
    pg := ![ ![u.pl 0 0 + u.pl 1 0, u.pl 0 1 + u.pl 1 1 - 1], ![0, 0] ],
    pv := ![ ![0, 0], ![1, 0] ], ch := ![ ![0, 0], ![1, 0] ], ds := ![ ![0, 0], ![0, 1] ],
    soc := ![ ![0, 0], ![2, 1] ], w := wMode,
    v := ![ ![1, 1], ![1 - (2 / 100) * u.pl 1 0, 1 - (2 / 100) * (u.pl 1 1 - 1)] ],
    angle := ![ ![(1 / 100) * u.pl 1 0, (1 / 100) * (u.pl 1 1 - 1)], ![0, 0] ],
    qg := ![ ![0, 0], ![0, 0] ], lineP := ![ ![u.pl 1 0, u.pl 1 1 - 1] ], lineQ := ![ ![0, 0] ] }
  refine ⟨y, ?_, rfl⟩; rw [isContinuousDispatchFeasible_iff]
  refine ⟨fun i t ↦ ?_, fun i t ↦ ?_, fun i t ↦ ?_, fun i t ↦ ?_, fun i t ↦ ?_, fun l t ↦ ?_,
    fun l t r ↦ ?_, fun l t ↦ ?_, fun i t ↦ ?_, fun i t ↦ ?_, fun i ht ↦ ?_, fun i t ht ↦ ?_,
    fun i t ↦ ?_, fun i t ↦ ?_, fun i t ↦ ?_, fun i t ↦ ?_, fun i t ↦ ?_, fun i t ↦ ?_,
    fun i t ↦ ?_, fun i t ↦ ?_, fun i t ↦ ?_, fun i t ↦ ?_⟩
  · fin_cases i <;> fin_cases t <;> simp [wGrid, y, netActiveInj_apply, Fin.ext_iff] <;> ring
  · fin_cases i <;> fin_cases t <;> simp [wGrid, y, netReactiveInj_apply]
  · fin_cases i <;> fin_cases t <;> simp [wGrid, y] <;> linarith
  · fin_cases i <;> fin_cases t <;> simp [wGrid, y]
  · fin_cases i <;> fin_cases t <;> simp [wGrid, y] <;> constructor <;> linarith
  · fin_cases l; fin_cases t <;> simp [wGrid, y] <;> ring
  · fin_cases l; fin_cases t <;> fin_cases r <;> simp [wGrid, y] <;> linarith
  · fin_cases l; fin_cases t <;> simp [wGrid, y]
  · fin_cases i <;> fin_cases t <;> simp [wGrid, y] <;> constructor <;> linarith
  · simp only [DistributionGrid.withLoadsAndPv_pvAvail, wPlan, y]
    fin_cases i <;> fin_cases t <;>
      [norm_num; norm_num; simpa using hBnd.2.2.2.2; simpa using hpv0 1]
  · fin_cases i <;> simp [wGrid, wPlan, y]; norm_num
  · obtain rfl : t = 0 := by omega
    fin_cases i <;> simp [wGrid, y]; norm_num
  · fin_cases i <;> fin_cases t <;> simp [wGrid, wPlan, y] <;> norm_num
  · fin_cases i <;> fin_cases t <;> simp [wGrid, wMode, y]
  · fin_cases i <;> fin_cases t <;> simp [wGrid, wPlan, wMode, y]
  · fin_cases i <;> fin_cases t <;> simp [wPlan, wMode, y]
  · fin_cases i <;> fin_cases t <;> simp [y] <;> linarith
  all_goals (fin_cases i <;> fin_cases t <;> simp [wMode, y])

private lemma wPos_aroLpVal_zero : 50 ≤ aroLpVal wGrid wForecast 0 0 := by
  have hPL : ∀ i t, 0 < wForecast.devPL i t ∧ wForecast.devPL i t ≤ wForecast.nomPL i t :=
    fun i t ↦ by fin_cases i <;> fin_cases t <;> norm_num [wForecast]
  have hPV : ∀ t, 0 < wForecast.devPV t ∧ wForecast.devPV t ≤ wForecast.nomPV t :=
    fun t ↦ by fin_cases t <;> norm_num [wForecast]
  rw [aroLpVal_zero_eq_detLpOptimalValue wGrid wForecast hPL hPV,
    detLpOptimalValue_eq_detOptimalValue, detOptimalValue_def]
  have hNeDet : { z : ℝ | ∃ x y,
      IsDetFeasible (wGrid.withLoadsAndPv wForecast.nomPL wForecast.nomPV) x y ∧
      detObj (wGrid.withLoadsAndPv wForecast.nomPL wForecast.nomPV) x y = z }.Nonempty := by
    obtain ⟨y, hy, hyw⟩ := wAroMaster_mem.2.2 ⟨wForecast.nomPL, wForecast.nomPV⟩
      (nom_mem_decomposedBudgetedSet hPL hPV zero_le_one zero_le_one)
    exact ⟨_, wPlan, y, ⟨(isInvestmentFeasible_withLoadsAndPv_iff _ _ _ _).mpr wPlan_feasible, hy,
      fun i t ↦ hyw.symm ▸ wMode_binary i t⟩, rfl⟩
  refine le_csInf hNeDet fun z ⟨x, y, ⟨hx, hy, _⟩, hEq⟩ ↦ hEq ▸ ?_
  rw [detObj_eq, totalInvCost_withLoadsAndPv_eq, totalOpCost_withLoadsAndPv_eq,
    isInvestmentFeasible_withLoadsAndPv_iff, isInvestmentFeasible_iff] at *
  have hCap0 : (0 : ℝ) ≤ wGrid.capMin := by norm_num [wGrid]
  have hPvB : ∀ i : Fin 2, 0 ≤ wGrid.pvMargCost i * x.gammaPv i + wGrid.pvInstCost i * x.nuPv i :=
    fun i ↦ by
      have h1 := (mul_nonneg hCap0 (hx.1 i).nonneg).trans (hx.2.2.1 i).1
      have h2 : wGrid.pvMargCost i = 100 ∧ wGrid.pvInstCost i = 50 := by
        fin_cases i <;> simp [wGrid]
      nlinarith [(hx.1 i).nonneg]
  have hBtB : ∀ i : Fin 2,
      0 ≤ wGrid.batMargCost i * x.gammaBat i + wGrid.batInstCost i * x.nuBat i := fun i ↦ by
    have h1 := (mul_nonneg hCap0 (hx.2.1 i).nonneg).trans (hx.2.2.2.2.1 i).1
    have h2 : wGrid.batMargCost i = 80 ∧ wGrid.batInstCost i = 40 := by fin_cases i <;> simp [wGrid]
    nlinarith [(hx.2.1 i).nonneg]
  have hInv0 : ∀ i : Fin 2, 0 ≤ busInvCost wGrid x i :=
    fun i ↦ by rw [busInvCost_apply]; linarith [hPvB i, hBtB i]
  have hyOrig := hy
  rw [isContinuousDispatchFeasible_iff] at hy
  rcases hy with ⟨-, -, -, -, -, -, -, -, -, hpvL, -, -, -, hchL, hdsL, hwL, hpg0, hpv0, hch0,
    hds0, -, hw01⟩
  have hOp0 : 0 ≤ totalOpCost wGrid y := by
    rw [totalOpCost_eq]; refine Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun t _ ↦ ?_
    have hg : 0 ≤ wGrid.gridPrice i t := by fin_cases i <;> fin_cases t <;> norm_num [wGrid]
    have hpvC : wGrid.pvOpCost = 1 ∧ wGrid.batOpCost = 2 := ⟨rfl, rfl⟩
    rw [slotOpCost_apply, hpvC.1, hpvC.2]; nlinarith [hpg0 i t, hpv0 i t, hds0 i t]
  by_cases hAny : x.nuPv 0 = 1 ∨ x.nuPv 1 = 1 ∨ x.nuBat 0 = 1 ∨ x.nuBat 1 = 1
  · have hbi : ∀ i : Fin 2, (x.nuPv i = 1 ∨ x.nuBat i = 1) → 50 ≤ busInvCost wGrid x i :=
      fun i h ↦ by
      rw [busInvCost_apply]; rcases h with hpv1 | hbt1
      · have hgp := (hx.2.2.1 i).1; rw [hpv1] at hgp
        have hc : wGrid.pvMargCost i = 100 ∧ wGrid.pvInstCost i = 50 := by
          fin_cases i <;> simp [wGrid]
        have hm := hBtB i; nlinarith
      · have hgb := (hx.2.2.2.2.1 i).1; rw [hbt1] at hgb
        have hc : wGrid.batMargCost i = 80 ∧ wGrid.batInstCost i = 40 := by
          fin_cases i <;> simp [wGrid]
        have hm := hPvB i; have hcm : (1 / 2 : ℝ) ≤ wGrid.capMin := by norm_num [wGrid]
        nlinarith
    have hInv50 : 50 ≤ totalInvCost wGrid x := by
      rw [totalInvCost_eq, Fin.sum_univ_two]
      rcases hAny with h | h | h | h <;>
        [linarith [hbi 0 (.inl h), hInv0 1]; linarith [hbi 1 (.inl h), hInv0 0];
         linarith [hbi 0 (.inr h), hInv0 1]; linarith [hbi 1 (.inr h), hInv0 0]]
    linarith
  · push Not at hAny
    have hnp : ∀ i : Fin 2, x.nuPv i = 0 := fun i ↦ by
      fin_cases i <;>
        [exact (hx.1 0).resolve_right hAny.1; exact (hx.1 1).resolve_right hAny.2.1]
    have hnb : ∀ i : Fin 2, x.nuBat i = 0 := fun i ↦ by
      fin_cases i <;>
        [exact (hx.2.1 0).resolve_right hAny.2.2.1; exact (hx.2.1 1).resolve_right hAny.2.2.2]
    have hpvZ : ∀ i t, y.pv i t = 0 := fun i t ↦ by
      have hg := hx.2.2.1 i; rw [hnp i, mul_zero, mul_zero] at hg
      have h1 := hpvL i t; rw [le_antisymm hg.2 hg.1, mul_zero] at h1; linarith [hpv0 i t]
    have hchZ : ∀ i t, y.ch i t = 0 := fun i t ↦ by
      have hw0 : y.w i t = 0 := le_antisymm (hnb i ▸ hwL i t) (hw01 i t).1
      have h1 := hchL i t; rw [hw0, mul_zero] at h1; linarith [hch0 i t]
    have hdsZ : ∀ i t, y.ds i t = 0 := fun i t ↦ by
      have hw0 : y.w i t = 0 := le_antisymm (hnb i ▸ hwL i t) (hw01 i t).1
      have h1 := hdsL i t; rw [hnb i, hw0, sub_zero, mul_one, sub_self] at h1; linarith [hds0 i t]
    have hPg : ∀ t : Fin 2, y.pg 0 t + y.pg 1 t = 3 := fun t ↦ by
      have hSum := sum_activeGen_eq_sum_load hyOrig t
      have hPl0 : ∀ s : Fin 2, wForecast.nomPL 0 s = 1 := fun s ↦ by fin_cases s <;> rfl
      have hPl1 : ∀ s : Fin 2, wForecast.nomPL 1 s = 2 := fun s ↦ by fin_cases s <;> rfl
      simp only [Fin.sum_univ_two, hpvZ, hchZ, hdsZ, DistributionGrid.withLoadsAndPv_loadP,
        hPl0 t, hPl1 t] at hSum
      linarith
    have hOp90 : 90 ≤ totalOpCost wGrid y := by
      rw [totalOpCost_eq, Fin.sum_univ_two]; simp only [Fin.sum_univ_two, slotOpCost_apply, wGrid,
        hpvZ, hdsZ, Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, add_zero]
      linarith [hPg 0, hPg 1]
    linarith [hInv0 0, hInv0 1, show totalInvCost wGrid x = busInvCost wGrid x 0 +
      busInvCost wGrid x 1 by rw [totalInvCost_eq, Fin.sum_univ_two]]

/-- Non-degenerate two-bus (`Fin 2`), one-line (`Fin 1`), two-period (`Fin 2`), two-scenario
(`Fin 2`) distribution network benchmark witness verifying joint satisfiability of all hypotheses
at strictly positive load and PV uncertainty budgets (`βpl = 1`, `βpv = 1`), positive optimal cost
`50 ≤ aroLpVal G U 0 0`, the adaptive hierarchy
`aroLpVal G U 0 0 ≤ arsoLpVal G sc U 0 ≤ arsoLpVal G sc U 1 ≤ aroLpVal G U 1 1`, and the static
SRO upper bound `aroLpVal G U 0 1 ≤ sroLpVal G U 0 1`. -/
theorem twoBus_robustStochastic_witness :
    let G : DistributionGrid (Fin 2) (Fin 1) 2 (Fin 4) := {
      fromBus := Optimization.radialFrom 1, toBus := Optimization.radialTo 1
      lineRes := ![1 / 100], lineReact := ![1 / 100]
      thermA := ![1, -1, 0, 0], thermB := ![0, 0, 1, -1], thermC := ![-1, -1, -1, -1]
      lineSmax := ![10], loadP := ![ ![1, 1], ![2, 2] ], loadQ := ![ ![0, 0], ![0, 0] ]
      genPmax := ![10, 0], genQmin := ![-10, 0], genQmax := ![10, 0]
      voltMin := ![3 / 4, 3 / 4], voltMax := ![5 / 4, 5 / 4]
      angleMin := ![-1, -1], angleMax := ![1, 1], pvAvail := ![2, 1]
      socMin := 1 / 5, socMax := 1, socInit := 1 / 2, effCh := 1, effDs := 1
      maxBatPower := 2, deltaT := 1, capMin := 1 / 2, capMax := 5
      maxPvCount := 1, maxBatCount := 1, pvMargCost := ![100, 100], pvInstCost := ![50, 50]
      batMargCost := ![80, 80], batInstCost := ![40, 40]
      gridPrice := ![ ![10, 20], ![10, 20] ], pvOpCost := 1, batOpCost := 2 }
    let U : ForecastDeviation (Fin 2) 2 := {
      nomPL := ![ ![1, 1], ![2, 2] ], devPL := ![ ![1 / 2, 1 / 2], ![1, 1] ]
      nomPV := ![2, 1], devPV := ![1, 1 / 2] }
    let sc : ScenarioEnsemble (Fin 2) (Fin 2) 2 := {
      prob := ![1 / 2, 1 / 2], loadP := ![ ![ ![1, 1], ![2, 2] ], ![ ![1, 1], ![2, 2] ] ]
      loadQ := ![ ![ ![0, 0], ![0, 0] ], ![ ![0, 0], ![0, 0] ] ], pvAvail := ![ ![1, 1], ![3, 1] ]
      gridPrice := ![ ![ ![10, 20], ![10, 20] ], ![ ![10, 20], ![10, 20] ] ] }
    Optimization.IsProbWeights sc.prob ∧ (AroMasterDomain G U 1 1).Nonempty ∧
      (∃ x y, IsSroFeasible G U 0 1 x y) ∧ (∃ x w z, IsSroLpFeasible G U 0 1 x w z) ∧
      50 ≤ aroLpVal G U 0 0 ∧ (aroLpVal G U 0 0 ≤ arsoLpVal G sc U 0 ∧
        arsoLpVal G sc U 0 ≤ arsoLpVal G sc U 1 ∧ arsoLpVal G sc U 1 ≤ aroLpVal G U 1 1 ∧
        aroLpVal G U 0 1 ≤ sroLpVal G U 0 1) := by
  intro G U sc; have hGEq : G = wGrid := rfl; have hUEq : U = wForecast := rfl; rw [hGEq, hUEq]
  have hw : Optimization.IsProbWeights sc.prob := by
    rw [Optimization.isProbWeights_iff]
    exact ⟨fun s ↦ by fin_cases s <;> norm_num [sc], by norm_num [Fin.sum_univ_two, sc]⟩
  have hPL : ∀ i t, 0 < wForecast.devPL i t ∧ wForecast.devPL i t ≤ wForecast.nomPL i t :=
    fun i t ↦ by fin_cases i <;> fin_cases t <;> norm_num [wForecast]
  have hPV : ∀ t, 0 < wForecast.devPV t ∧ wForecast.devPV t ≤ wForecast.nomPV t :=
    fun t ↦ by fin_cases t <;> norm_num [wForecast]
  have hpv : ∀ s : Fin 2, sc.pvAvail s ∈ decomposedPvSet wForecast 1 := fun s ↦ by
    rw [mem_decomposedPvSet_iff]; fin_cases s <;> refine ⟨fun t ↦ by fin_cases t <;> norm_num [sc],
      fun t ↦ by fin_cases t <;> norm_num [sc, wForecast],
      by norm_num [Fin.sum_univ_two, sc, wForecast]⟩
  have hNomPV : wForecast.nomPV = ∑ s : Fin 2, sc.prob s • sc.pvAvail s := by
    ext t; fin_cases t <;> simp [Fin.sum_univ_two, sc, wForecast] <;> norm_num
  let z₁ : ContinuousDispatch (Fin 2) (Fin 1) 2 :=
    ( ![ ![3, 2], ![0, 0] ], ![ ![0, 0], ![1, 0] ], ![ ![0, 0], ![1, 0] ], ![ ![0, 0], ![0, 1] ],
      ![ ![0, 0], ![2, 1] ], ![ ![1, 1], ![24 / 25, 49 / 50] ],
      ![ ![1 / 50, 1 / 100], ![0, 0] ], ![ ![0, 0], ![0, 0] ], ![ ![2, 1] ], ![ ![0, 0] ] )
  have hz₁ : ∀ u ∈ decomposedBudgetedSet wForecast 0 1, IsContinuousDispatchFeasible
      (wGrid.withLoadsAndPv u.pl u.pv) wPlan (DispatchSchedule.ofContinuous wMode z₁) := by
    intro u hu; rw [mem_decomposedBudgetedSet_iff, decomposedLoadSet_zero_eq_singleton hPL,
      Set.mem_singleton_iff, mem_decomposedPvSet_iff] at hu
    rcases hu with ⟨hplEq, hpv0, hpvBox, _⟩
    have hpv0_ge : 1 ≤ u.pv 0 := by
      have h0 := (abs_le.mp (hpvBox 0)).1
      simp only [wForecast, Matrix.cons_val_zero] at h0; linarith
    rw [hplEq, isContinuousDispatchFeasible_iff]; refine ⟨fun i t ↦ ?_, fun i t ↦ ?_, fun i t ↦ ?_,
      fun i t ↦ ?_, fun i t ↦ ?_, fun l t ↦ ?_, fun l t r ↦ ?_, fun l t ↦ ?_, fun i t ↦ ?_,
      fun i t ↦ ?_, fun i ht ↦ ?_, fun i t ht ↦ ?_, fun i t ↦ ?_, fun i t ↦ ?_, fun i t ↦ ?_,
      fun i t ↦ ?_, fun i t ↦ ?_, fun i t ↦ ?_, fun i t ↦ ?_, fun i t ↦ ?_, fun i t ↦ ?_,
      fun i t ↦ ?_⟩
    · fin_cases i <;> fin_cases t <;>
        simp [wGrid, wForecast, z₁, netActiveInj_apply, Fin.ext_iff] <;> norm_num
    · fin_cases i <;> fin_cases t <;> simp [wGrid, z₁, netReactiveInj_apply]
    · fin_cases i <;> fin_cases t <;> simp [wGrid, z₁] <;> norm_num
    · fin_cases i <;> fin_cases t <;> simp [wGrid, z₁]
    · fin_cases i <;> fin_cases t <;> simp [wGrid, z₁] <;> norm_num
    · fin_cases l; fin_cases t <;> simp [wGrid, z₁] <;> norm_num
    · fin_cases l; fin_cases t <;> fin_cases r <;> simp [wGrid, z₁] <;> norm_num
    · fin_cases l; (fin_cases t <;> simp [wGrid, z₁]); norm_num
    · fin_cases i <;> fin_cases t <;> simp [wGrid, z₁] <;> norm_num
    · simp only [DispatchSchedule.ofContinuous_pv, DistributionGrid.withLoadsAndPv_pvAvail, wPlan,
        z₁]
      fin_cases i <;> fin_cases t <;> [norm_num; norm_num; simpa using hpv0_ge; simpa using hpv0 1]
    · fin_cases i
      · simp [wGrid, wPlan, z₁]
      · simp [wGrid, wPlan, z₁]; norm_num
    · obtain rfl : t = 0 := by omega
      fin_cases i
      · simp [wGrid, z₁]
      · simp [wGrid, z₁]; norm_num [wGrid, z₁]
    · fin_cases i <;> fin_cases t <;> simp [wGrid, wPlan, z₁] <;> norm_num
    · fin_cases i <;> fin_cases t <;> simp [wGrid, wMode, z₁]
    · fin_cases i <;> fin_cases t <;> simp [wGrid, wPlan, wMode, z₁]
    · fin_cases i <;> fin_cases t <;> simp [wPlan, wMode]
    all_goals (fin_cases i <;> fin_cases t <;> simp [wMode, z₁])
  have hsroLp : IsSroLpFeasible wGrid wForecast 0 1 wPlan wMode z₁ :=
    ⟨wPlan_feasible, wMode_binary, hz₁⟩
  have hsroMilp : IsSroFeasible wGrid wForecast 0 1 wPlan
      (DispatchSchedule.ofContinuous wMode z₁) :=
    ⟨wPlan_feasible, fun u hu ↦ ⟨hz₁ u hu, fun i t ↦ by
      rw [DispatchSchedule.ofContinuous_w]; exact wMode_binary i t⟩⟩
  have hAdapt := adaptive_lp_hierarchy wGrid sc wForecast 1 1 hw (fun s ↦ by fin_cases s <;> rfl)
    (fun s ↦ by fin_cases s <;> rfl) hPL hPV hNomPV hpv zero_le_one rfl rfl (by norm_num [wGrid])
    ⟨(wPlan, wMode), wAroMaster_mem⟩
  have hSroLe := aroLpVal_le_sroLpVal wGrid wForecast 0 1 ⟨⟨wForecast.nomPL, wForecast.nomPV⟩,
    nom_mem_decomposedBudgetedSet hPL hPV (le_refl 0) zero_le_one⟩ ⟨wPlan, wMode, z₁, hsroLp⟩
  exact ⟨hw, ⟨(wPlan, wMode), wAroMaster_mem⟩, ⟨_, _, hsroMilp⟩, ⟨_, _, _, hsroLp⟩,
    wPos_aroLpVal_zero, hAdapt.1, hAdapt.2.1, hAdapt.2.2, hSroLe⟩

end Witness
end Papers.arxiv_2503_17839
