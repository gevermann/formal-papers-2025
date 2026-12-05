module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yun Li, Neil Yorke-Smith, Tamas Keviczky,
   "On Data-Driven Robust Optimization With Multiple Uncertainty Subsets: Unified Uncertainty
   Set Representation and Mitigating Conservatism", arXiv:2502.11867,
   https://arxiv.org/abs/2502.11867. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_11867.Defs
public import PaperLib.Optimization.DistributionallyRobust.KullbackLeiblerAmbiguity

/-!
# Mitigating Conservatism via Multi-Subset KL-DRO and Universal Reformulation

Formalization of Section 4.1 (`sec:stochastic_dro`), Remarks 3 and 5, Assumption 2, the
exponential-perspective dual constraint `\eqref{eq:20}`, and the finite-vertex universal
reformulation `\eqref{eq:two_stage_universal}` (Appendix Proof of Theorem 2) of Yun Li,
Neil Yorke-Smith, and Tamas Keviczky, *"On Data-Driven Robust Optimization With Multiple
Uncertainty Subsets: Unified Uncertainty Set Representation and Mitigating Conservatism"*
(`arXiv:2502.11867`). All results are proved under standard Lean axioms.

## Mathematical note on KL divergence orientation

In `\eqref{eq:ambiguity}` the paper writes `KL(\bar{\mathbf{p}}, \mathbf{p}) \le \rho`, while
the Lagrangian dual `\eqref{eq:20}` / `\eqref{eq:mp_exp}` cited from Bertsimas–den Hertog
Lemma 19.1 (`Optimization.klDualObj_sInf_eq_sSup`) corresponds to the forward Kullback–Leibler
ambiguity ball `InformationTheory.discreteKLDiv p pBar ≤ ρ` (`Optimization.discreteKLBall`).
Accordingly, `MultiSubsetDRO.ambiguitySet` uses `Optimization.discreteKLBall D.pBar D.ρ`.

## Main declarations

- **Multi-subset KL-DRO formulation (`\eqref{eq:two_stage_dro_obj}`, `\eqref{eq:ambiguity}`,
  `\eqref{eq:two_stage_dro}`)**: `MultiSubsetDRO`, `MultiSubsetDRO.subsetWorstCaseRecourse`,
  `MultiSubsetDRO.ambiguitySet`, `MultiSubsetDRO.droWorstCaseExpectation`,
  `MultiSubsetDRO.droObjective`, `MultiSubsetDRO.droOptVal`,
  `MultiSubsetDRO.droObjective_le_iff_exists_epi`, and
  `MultiSubsetDRO.droOptVal_eq_epigraph_sInf`.
- **Conservatism hierarchy & extreme-case reductions (Remarks 3 & 5)**:
  `MultiSubsetDRO.nominal_expectation_le_droWorstCaseExpectation`,
  `MultiSubsetDRO.droWorstCaseExpectation_le_worstCaseRecourse`,
  `MultiSubsetDRO.droObjective_le_roObjective`, `MultiSubsetDRO.droOptVal_le_roOptVal`,
  `MultiSubsetDRO.droWorstCaseExpectation_lt_worstCaseRecourse_of_lt_maxRadius`,
  `MultiSubsetDRO.droWorstCaseExpectation_mono_rho`, `MultiSubsetDRO.droOptVal_mono_rho`,
  `MultiSubsetDRO.droWorstCaseExpectation_eq_worstCaseRecourse_of_large_rho`,
  `MultiSubsetDRO.droOptVal_eq_roOptVal_of_large_rho`,
  `MultiSubsetDRO.droWorstCaseExpectation_eq_worstCaseRecourse_of_unique`,
  `MultiSubsetDRO.droOptVal_eq_roOptVal_of_unique`,
  `MultiSubsetDRO.droWorstCaseExpectation_refine_le`, and `MultiSubsetDRO.droOptVal_refine_le`.
- **Assumption 2, dualized constraint (`\eqref{eq:20}`), and finite-vertex universal reformulation
  (`\eqref{eq:two_stage_universal}`)**: `PolyhedralMultiSubsetDRO`,
  `PolyhedralMultiSubsetDRO.IsValid`, `MultiSubsetDRO.droDualConstraint`,
  `MultiSubsetDRO.droDualConstraintClosed`, `MultiSubsetDRO.droOptVal_eq_dual_sInf`,
  `PolyhedralMultiSubsetDRO.vertexSet`,
  `PolyhedralMultiSubsetDRO.subsetWorstCaseRecourse_eq_sSup_extremePoints`,
  `PolyhedralMultiSubsetDRO.UniversalVertexFeasible`, and
  `PolyhedralMultiSubsetDRO.droOptVal_eq_universal_sInf`.

## Source correspondence

Corresponds to `main.tex`, Section 4 (`\label{sec:stochastic_dro}`),
equations `\eqref{eq:two_stage_dro_obj}`, `\eqref{eq:ambiguity}`, `\eqref{eq:two_stage_dro}`,
Remarks 3 and 5, Assumption 2, and Appendix Proof of Theorem 2 (`\eqref{eq:20}` and
`\eqref{eq:two_stage_universal}`).
-/

public section

namespace Papers.arxiv_2502_11867

open Matrix

/-! ### 1. Multi-subset KL-DRO formulation -/

section Formulation

/-- A two-stage linear robust optimization problem with a multi-subset uncertainty decomposition
`\mathcal{V} = \bigcup_{k \in \kappa} \mathcal{V}_k`, nominal subset probability vector
`\bar{\mathbf{p}}`, and forward Kullback–Leibler ambiguity radius `\rho`
(`\eqref{eq:two_stage_dro_obj}`, `\eqref{eq:ambiguity}`, `\eqref{eq:two_stage_dro}`). -/
structure MultiSubsetDRO (ιx ιy ιv ιA ιH : Type*)
    [Fintype ιx] [Fintype ιy] [Fintype ιv] [Fintype ιA] [Fintype ιH] where
  /-- Underlying two-stage linear robust optimization problem. -/
  P : TwoStageLinearRO ιx ιy ιv ιA ιH
  /-- Finite nonempty index type `{1, ..., K}` of uncertainty subsets. -/
  κ : Type*
  [instFintypeκ : Fintype κ]
  [instNonemptyκ : Nonempty κ]
  /-- Individual uncertainty subsets `\mathcal{V}_k \subseteq \mathbb{R}^{\iota_v}`. -/
  Vsub : κ → Set (ιv → ℝ)
  /-- Union decomposition `\mathcal{V} = \bigcup_{k} \mathcal{V}_k` (`\eqref{eq:union_set}`). -/
  hV : P.V = unionUncertaintySet Vsub
  /-- Nominal subset probability vector `\bar{\mathbf{p}}`. -/
  pBar : κ → ℝ
  /-- Nonnegativity of nominal subset probabilities (`\bar{\mathbf{p}} \ge 0`). -/
  hpBar_nonneg : ∀ k, 0 ≤ pBar k
  /-- Normalization of nominal subset probabilities (`\mathbf{e}^\top \bar{\mathbf{p}} = 1`). -/
  hpBar_sum : ∑ k, pBar k = 1
  /-- Kullback–Leibler ambiguity radius `\rho`. -/
  ρ : ℝ

namespace MultiSubsetDRO

variable {ιx ιy ιv ιA ιH : Type*}
  [Fintype ιx] [Fintype ιy] [Fintype ιv] [Fintype ιA] [Fintype ιH]

/-- `Fintype` instance for the uncertainty subset index type `D.κ`. -/
instance instFintype_κ (D : MultiSubsetDRO ιx ιy ιv ιA ιH) : Fintype D.κ :=
  D.instFintypeκ

/-- `Nonempty` instance for the uncertainty subset index type `D.κ`. -/
instance instNonempty_κ (D : MultiSubsetDRO ιx ιy ιv ιA ιH) : Nonempty D.κ :=
  D.instNonemptyκ

/-- The nominal subset distribution `D.pBar` lies in the probability simplex. -/
lemma hpBar_mem_simplex (D : MultiSubsetDRO ιx ιy ιv ιA ιH) :
    (∀ k, 0 ≤ D.pBar k) ∧ ∑ k, D.pBar k = 1 :=
  ⟨D.hpBar_nonneg, D.hpBar_sum⟩

/-- Worst-case second-stage recourse cost `\mathcal{C}(\mathbf{x}, \mathcal{V}_k) :=
\sup_{\mathbf{v} \in \mathcal{V}_k} \inf_{\mathbf{y}} \mathbf{b}^\top \mathbf{y}` on subset `k`. -/
noncomputable def subsetWorstCaseRecourse (D : MultiSubsetDRO ιx ιy ιv ιA ιH)
    (x : ιx → ℝ) (k : D.κ) : ℝ :=
  sSup ((fun v ↦ D.P.recourseVal x v) '' D.Vsub k)

/-- Definitional equality for `MultiSubsetDRO.subsetWorstCaseRecourse`. -/
lemma subsetWorstCaseRecourse_def (D : MultiSubsetDRO ιx ιy ιv ιA ιH) (x : ιx → ℝ) (k : D.κ) :
    D.subsetWorstCaseRecourse x k = sSup ((fun v ↦ D.P.recourseVal x v) '' D.Vsub k) := by
  simp only [subsetWorstCaseRecourse]

/-- Forward Kullback–Leibler ambiguity ball `\mathcal{P} := \{\mathbf{p} \ge 0 \mid
\mathbf{e}^\top \mathbf{p} = 1,\ D_{\mathrm{KL}}(\mathbf{p} \| \bar{\mathbf{p}}) \le \rho\}`
(`\eqref{eq:ambiguity}`). -/
def ambiguitySet (D : MultiSubsetDRO ιx ιy ιv ιA ιH) : Set (D.κ → ℝ) :=
  Optimization.discreteKLBall D.pBar D.ρ

/-- Definitional equality for `MultiSubsetDRO.ambiguitySet`. -/
lemma ambiguitySet_def (D : MultiSubsetDRO ιx ιy ιv ιA ιH) :
    D.ambiguitySet = Optimization.discreteKLBall D.pBar D.ρ := by
  simp only [ambiguitySet]

/-- Membership characterization for `MultiSubsetDRO.ambiguitySet`. -/
@[simp, grind =]
lemma mem_ambiguitySet_iff (D : MultiSubsetDRO ιx ιy ιv ιA ιH) {p : D.κ → ℝ} :
    p ∈ D.ambiguitySet ↔ p ∈ Optimization.discreteKLBall D.pBar D.ρ := by
  simp only [ambiguitySet]

/-- Worst-case expected subset recourse `\sup_{\mathbf{p} \in \mathcal{P}}
\mathbb{E}_{\mathbf{p}}[\mathcal{C}(\mathbf{x}, \mathcal{V}_k)]`. -/
noncomputable def droWorstCaseExpectation (D : MultiSubsetDRO ιx ιy ιv ιA ιH)
    (x : ιx → ℝ) : ℝ :=
  sSup ((fun p ↦ ∑ k, p k * D.subsetWorstCaseRecourse x k) '' D.ambiguitySet)

/-- Definitional equality for `MultiSubsetDRO.droWorstCaseExpectation`. -/
lemma droWorstCaseExpectation_def (D : MultiSubsetDRO ιx ιy ιv ιA ιH) (x : ιx → ℝ) :
    D.droWorstCaseExpectation x =
      sSup ((fun p ↦ ∑ k, p k * D.subsetWorstCaseRecourse x k) '' D.ambiguitySet) := by
  simp only [droWorstCaseExpectation]

/-- Two-stage multi-subset KL-DRO objective
`\mathbf{c}^\top \mathbf{x} + \sup_{\mathbf{p} \in \mathcal{P}}
\mathbb{E}_{\mathbf{p}}[\mathcal{C}(\mathbf{x}, \mathcal{V}_k)]`
(`\eqref{eq:two_stage_dro_obj}`). -/
noncomputable def droObjective (D : MultiSubsetDRO ιx ιy ιv ιA ιH) (x : ιx → ℝ) : ℝ :=
  D.P.c ⬝ᵥ x + D.droWorstCaseExpectation x

/-- Definitional equality for `MultiSubsetDRO.droObjective`. -/
lemma droObjective_def (D : MultiSubsetDRO ιx ιy ιv ιA ιH) (x : ιx → ℝ) :
    D.droObjective x = D.P.c ⬝ᵥ x + D.droWorstCaseExpectation x := by
  simp only [droObjective]

/-- Optimal value `\inf_{\mathbf{x}} \mathrm{droObjective}(\mathbf{x})` of the two-stage
multi-subset KL-DRO problem over first-stage feasible decisions `x`. -/
noncomputable def droOptVal (D : MultiSubsetDRO ιx ιy ιv ιA ιH) : ℝ :=
  sInf ((fun x ↦ D.droObjective x) '' {x | D.P.FirstStageFeasible x})

/-- Definitional equality for `MultiSubsetDRO.droOptVal`. -/
lemma droOptVal_def (D : MultiSubsetDRO ιx ιy ιv ιA ιH) :
    D.droOptVal = sInf ((fun x ↦ D.droObjective x) '' {x | D.P.FirstStageFeasible x}) := by
  simp only [droOptVal]

/-- Epigraphical characterization of the multi-subset KL-DRO objective (`\eqref{eq:two_stage_dro}`):
`D.droObjective x ≤ z` holds if and only if there exists `η : ℝ` satisfying
`D.droWorstCaseExpectation x ≤ η` and `D.P.c ⬝ᵥ x + η ≤ z`. -/
theorem droObjective_le_iff_exists_epi (D : MultiSubsetDRO ιx ιy ιv ιA ιH)
    (x : ιx → ℝ) (z : ℝ) :
    D.droObjective x ≤ z ↔
      ∃ η : ℝ, D.droWorstCaseExpectation x ≤ η ∧ D.P.c ⬝ᵥ x + η ≤ z := by
  rw [droObjective_def]
  refine ⟨fun h ↦ ⟨D.droWorstCaseExpectation x, le_rfl, h⟩, ?_⟩
  rintro ⟨η, hη, hz⟩
  linarith

/-- Epigraphical reformulation `\eqref{eq:two_stage_dro}` of the optimal value `D.droOptVal`:
`\inf_{\mathbf{x}} (\mathbf{c}^\top \mathbf{x} + \mathrm{droWorstCaseExpectation}(\mathbf{x})) =
\inf_{\mathbf{x}, \eta} \{\mathbf{c}^\top \mathbf{x} + \eta \mid
\mathrm{droWorstCaseExpectation}(\mathbf{x}) \le \eta,\ \mathbf{x} \text{ feasible}\}`. -/
theorem droOptVal_eq_epigraph_sInf (D : MultiSubsetDRO ιx ιy ιv ιA ιH) :
    D.droOptVal =
      sInf {val : ℝ | ∃ (x : ιx → ℝ) (η : ℝ),
        D.P.FirstStageFeasible x ∧ D.droWorstCaseExpectation x ≤ η ∧
        D.P.c ⬝ᵥ x + η = val} := by
  rw [droOptVal_def]
  let S₁ : Set ℝ := (fun x ↦ D.droObjective x) '' {x | D.P.FirstStageFeasible x}
  let S₂ : Set ℝ := {val : ℝ | ∃ (x : ιx → ℝ) (η : ℝ),
    D.P.FirstStageFeasible x ∧ D.droWorstCaseExpectation x ≤ η ∧ D.P.c ⬝ᵥ x + η = val}
  change sInf S₁ = sInf S₂
  have hsub : S₁ ⊆ S₂ := by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨x, D.droWorstCaseExpectation x, hx, le_rfl, rfl⟩
  have happrox : ∀ y ∈ S₂, ∃ z ∈ S₁, z ≤ y := by
    rintro _ ⟨x, η, hx, hη, rfl⟩
    refine ⟨D.droObjective x, ⟨x, hx, rfl⟩, ?_⟩
    rw [droObjective_def]
    linarith
  by_cases hne₁ : S₁.Nonempty
  · have hne₂ : S₂.Nonempty := hne₁.mono hsub
    by_cases hbdd₁ : BddBelow S₁
    · have hbdd₂ : BddBelow S₂ := by
        obtain ⟨M, hM⟩ := hbdd₁
        refine ⟨M, fun y hy ↦ ?_⟩
        obtain ⟨z, hz, hzy⟩ := happrox y hy
        exact (hM hz).trans hzy
      refine le_antisymm ?_ (csInf_le_csInf hbdd₂ hne₁ hsub)
      refine le_csInf hne₂ fun y hy ↦ ?_
      obtain ⟨z, hz, hzy⟩ := happrox y hy
      exact (csInf_le hbdd₁ hz).trans hzy
    · have hnbdd₂ : ¬ BddBelow S₂ := fun hb ↦ hbdd₁ (hb.mono hsub)
      rw [Real.sInf_of_not_bddBelow hbdd₁, Real.sInf_of_not_bddBelow hnbdd₂]
  · rw [Set.not_nonempty_iff_eq_empty] at hne₁
    have hemp₂ : S₂ = ∅ := by
      rw [Set.eq_empty_iff_forall_notMem]
      rintro y hy
      obtain ⟨z, hz, _⟩ := happrox y hy
      rw [hne₁] at hz
      exact hz
    rw [hne₁, hemp₂]

end MultiSubsetDRO

end Formulation

/-! ### 2. Conservatism hierarchy and extreme-case reductions (Remarks 3 and 5) -/

section ConservatismHierarchy

namespace MultiSubsetDRO

variable {ιx ιy ιv ιA ιH : Type*}
  [Fintype ιx] [Fintype ιy] [Fintype ιv] [Fintype ιA] [Fintype ιH]

private lemma bddAbove_droExpectation_image (D : MultiSubsetDRO ιx ιy ιv ιA ιH) (x : ιx → ℝ) :
    BddAbove ((fun p ↦ ∑ k, p k * D.subsetWorstCaseRecourse x k) '' D.ambiguitySet) := by
  refine ((Optimization.isCompact_discreteKLBall D.pBar D.ρ).image ?_).bddAbove
  continuity

/-- Each subset's worst-case recourse value `D.subsetWorstCaseRecourse x k` is bounded above by
the overall worst-case recourse `D.P.worstCaseRecourse x`. -/
theorem subsetWorstCaseRecourse_le_worstCaseRecourse (D : MultiSubsetDRO ιx ιy ιv ιA ιH)
    {x : ιx → ℝ} (hne_sub : ∀ k, (D.Vsub k).Nonempty)
    (hbdd_sub : ∀ k, BddAbove ((fun v ↦ D.P.recourseVal x v) '' D.Vsub k)) (k : D.κ) :
    D.subsetWorstCaseRecourse x k ≤ D.P.worstCaseRecourse x := by
  have hV_bdd : BddAbove ((fun v ↦ D.P.recourseVal x v) '' D.P.V) := by
    refine ⟨Finset.univ.sup' Finset.univ_nonempty (fun j ↦ D.subsetWorstCaseRecourse x j), ?_⟩
    rintro _ ⟨v, hv, rfl⟩
    rw [D.hV, mem_unionUncertaintySet_iff] at hv
    obtain ⟨j, hvj⟩ := hv
    exact (le_csSup (hbdd_sub j) ⟨v, hvj, rfl⟩).trans
      (Finset.le_sup' (fun j ↦ D.subsetWorstCaseRecourse x j) (Finset.mem_univ j))
  rw [subsetWorstCaseRecourse_def, TwoStageLinearRO.worstCaseRecourse_def]
  refine csSup_le ((hne_sub k).image _) ?_
  rintro _ ⟨v, hv, rfl⟩
  exact le_csSup hV_bdd ⟨v, D.hV ▸ subset_unionUncertaintySet D.Vsub k hv, rfl⟩

/-- Decomposition of `D.P.worstCaseRecourse x` as the finite maximum of
`D.subsetWorstCaseRecourse x k` across `k : D.κ`. -/
theorem worstCaseRecourse_eq_sup' (D : MultiSubsetDRO ιx ιy ιv ιA ιH)
    {x : ιx → ℝ} (hne_sub : ∀ k, (D.Vsub k).Nonempty)
    (hbdd_sub : ∀ k, BddAbove ((fun v ↦ D.P.recourseVal x v) '' D.Vsub k)) :
    D.P.worstCaseRecourse x =
      Finset.univ.sup' Finset.univ_nonempty (fun k ↦ D.subsetWorstCaseRecourse x k) := by
  refine le_antisymm ?_ ?_
  · obtain ⟨k₀⟩ := D.instNonemptyκ
    have hV_ne : D.P.V.Nonempty := D.hV ▸ unionUncertaintySet_nonempty_iff.mpr ⟨k₀, hne_sub k₀⟩
    rw [TwoStageLinearRO.worstCaseRecourse_def]
    refine csSup_le (hV_ne.image _) ?_
    rintro _ ⟨v, hv, rfl⟩
    rw [D.hV, mem_unionUncertaintySet_iff] at hv
    obtain ⟨k, hvk⟩ := hv
    exact (le_csSup (hbdd_sub k) ⟨v, hvk, rfl⟩).trans
      (Finset.le_sup' (fun k ↦ D.subsetWorstCaseRecourse x k) (Finset.mem_univ k))
  · rw [Finset.sup'_le_iff]
    intro k _
    exact D.subsetWorstCaseRecourse_le_worstCaseRecourse hne_sub hbdd_sub k

/-- **Nominal lower bound**: for `0 ≤ D.ρ`, the nominal subset expectation
`\sum_{k} \bar{p}_k \mathcal{C}(x, \mathcal{V}_k)` lower-bounds `D.droWorstCaseExpectation x`. -/
theorem nominal_expectation_le_droWorstCaseExpectation (D : MultiSubsetDRO ιx ιy ιv ιA ιH)
    (hρ : 0 ≤ D.ρ) (x : ιx → ℝ) :
    ∑ k, D.pBar k * D.subsetWorstCaseRecourse x k ≤ D.droWorstCaseExpectation x := by
  rw [droWorstCaseExpectation_def]
  exact le_csSup (bddAbove_droExpectation_image D x)
    ⟨D.pBar, Optimization.self_mem_discreteKLBall D.hpBar_mem_simplex hρ, rfl⟩

/-- **Conservatism reduction vs. conventional RO (Remark 3)**: for `0 ≤ D.ρ`, the multi-subset
KL-DRO worst-case expectation `D.droWorstCaseExpectation x` never exceeds the conventional
worst-case recourse cost `D.P.worstCaseRecourse x`. -/
theorem droWorstCaseExpectation_le_worstCaseRecourse (D : MultiSubsetDRO ιx ιy ιv ιA ιH)
    (hρ : 0 ≤ D.ρ) {x : ιx → ℝ} (hne_sub : ∀ k, (D.Vsub k).Nonempty)
    (hbdd_sub : ∀ k, BddAbove ((fun v ↦ D.P.recourseVal x v) '' D.Vsub k)) :
    D.droWorstCaseExpectation x ≤ D.P.worstCaseRecourse x := by
  rw [droWorstCaseExpectation_def]
  refine csSup_le ((Optimization.nonempty_discreteKLBall D.hpBar_mem_simplex hρ).image _) ?_
  rintro _ ⟨p, hp, rfl⟩
  calc ∑ k, p k * D.subsetWorstCaseRecourse x k
      ≤ ∑ k, p k * D.P.worstCaseRecourse x :=
        Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left
          (D.subsetWorstCaseRecourse_le_worstCaseRecourse hne_sub hbdd_sub k) (hp.1.1 k)
    _ = (∑ k, p k) * D.P.worstCaseRecourse x := (Finset.sum_mul _ _ _).symm
    _ = D.P.worstCaseRecourse x := by rw [hp.1.2, one_mul]

/-- Objective-level conservatism bound (Remark 3): `D.droObjective x ≤ D.P.roObjective x`. -/
theorem droObjective_le_roObjective (D : MultiSubsetDRO ιx ιy ιv ιA ιH)
    (hρ : 0 ≤ D.ρ) {x : ιx → ℝ} (hne_sub : ∀ k, (D.Vsub k).Nonempty)
    (hbdd_sub : ∀ k, BddAbove ((fun v ↦ D.P.recourseVal x v) '' D.Vsub k)) :
    D.droObjective x ≤ D.P.roObjective x := by
  rw [droObjective_def, TwoStageLinearRO.roObjective_def]
  linarith [D.droWorstCaseExpectation_le_worstCaseRecourse hρ hne_sub hbdd_sub]

/-- Optimal-value conservatism reduction (Remark 3): `D.droOptVal ≤ D.P.roOptVal` whenever the
first-stage feasible set is nonempty and `D.droObjective` is bounded below on it. -/
theorem droOptVal_le_roOptVal (D : MultiSubsetDRO ιx ιy ιv ιA ιH)
    (hρ : 0 ≤ D.ρ) (hne_sub : ∀ k, (D.Vsub k).Nonempty)
    (hbdd_sub : ∀ x, D.P.FirstStageFeasible x →
      ∀ k, BddAbove ((fun v ↦ D.P.recourseVal x v) '' D.Vsub k))
    (hfeas : ∃ x, D.P.FirstStageFeasible x)
    (hbdd_dro : BddBelow ((fun x ↦ D.droObjective x) '' {x | D.P.FirstStageFeasible x})) :
    D.droOptVal ≤ D.P.roOptVal := by
  rw [droOptVal_def, TwoStageLinearRO.roOptVal_def]
  obtain ⟨x₀, hx₀⟩ := hfeas
  refine le_csInf ⟨D.P.roObjective x₀, x₀, hx₀, rfl⟩ ?_
  rintro _ ⟨x, hx, rfl⟩
  exact (csInf_le hbdd_dro ⟨x, hx, rfl⟩).trans
    (D.droObjective_le_roObjective hρ hne_sub (hbdd_sub x hx))

/-- **Strict conservatism reduction criterion**: if `0 ≤ D.ρ` and `D.ρ` is strictly smaller than
`-\log \sum_{\mathcal{C}(x, \mathcal{V}_k) = M(x)} \bar{p}_k`, then `D.droWorstCaseExpectation x`
is strictly less than the conventional worst-case recourse `D.P.worstCaseRecourse x`. -/
theorem droWorstCaseExpectation_lt_worstCaseRecourse_of_lt_maxRadius
    (D : MultiSubsetDRO ιx ιy ιv ιA ιH) [DecidableEq ℝ] (hρ : 0 ≤ D.ρ) {x : ιx → ℝ}
    (hne_sub : ∀ k, (D.Vsub k).Nonempty)
    (hbdd_sub : ∀ k, BddAbove ((fun v ↦ D.P.recourseVal x v) '' D.Vsub k))
    (hρ_lt : D.ρ < -Real.log (∑ k with D.subsetWorstCaseRecourse x k = D.P.worstCaseRecourse x,
      D.pBar k)) :
    D.droWorstCaseExpectation x < D.P.worstCaseRecourse x := by
  classical
  let c : D.κ → ℝ := fun k ↦ D.subsetWorstCaseRecourse x k
  let M : ℝ := D.P.worstCaseRecourse x
  have hcomp : IsCompact D.ambiguitySet := Optimization.isCompact_discreteKLBall D.pBar D.ρ
  have hne : D.ambiguitySet.Nonempty := Optimization.nonempty_discreteKLBall D.hpBar_mem_simplex hρ
  have hcont : Continuous (fun p : D.κ → ℝ ↦ ∑ k, p k * c k) := by continuity
  obtain ⟨pStar, hpStar, hmax⟩ := hcomp.exists_isMaxOn hne hcont.continuousOn
  have heq_sup : D.droWorstCaseExpectation x = ∑ k, pStar k * c k := by
    rw [droWorstCaseExpectation_def]
    refine le_antisymm (csSup_le (hne.image _) ?_)
      (le_csSup (bddAbove_droExpectation_image D x) ⟨pStar, hpStar, rfl⟩)
    rintro _ ⟨p, hp, rfl⟩
    exact hmax hp
  rw [heq_sup]
  by_contra hnot_lt
  push Not at hnot_lt
  have hsum_diff : ∑ k, pStar k * (M - c k) = 0 := by
    have h1 : ∑ k, pStar k * (M - c k) = M - ∑ k, pStar k * c k := by
      simp_rw [mul_sub]
      rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hpStar.1.2, one_mul]
    have h2 : 0 ≤ ∑ k, pStar k * (M - c k) := Finset.sum_nonneg fun k _ ↦
      mul_nonneg (hpStar.1.1 k)
        (sub_nonneg.2 (D.subsetWorstCaseRecourse_le_worstCaseRecourse hne_sub hbdd_sub k))
    linarith
  have hzero_off : ∀ k, c k ≠ M → pStar k = 0 := by
    intro k hck
    have hterm : pStar k * (M - c k) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ mul_nonneg (hpStar.1.1 j)
        (sub_nonneg.2 (D.subsetWorstCaseRecourse_le_worstCaseRecourse hne_sub hbdd_sub j))).1
        hsum_diff k (Finset.mem_univ k)
    rcases mul_eq_zero.1 hterm with hp0 | hdiff0
    · exact hp0
    · exact absurd (sub_eq_zero.1 hdiff0).symm hck
  let E : Finset D.κ := Finset.univ.filter (fun k ↦ c k = M)
  have hpStar_E : ∑ k ∈ E, pStar k = 1 := by
    rw [← hpStar.1.2, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k ↦ c k = M)]
    have hrest : ∑ k ∈ Finset.univ.filter (fun k ↦ ¬ c k = M), pStar k = 0 :=
      Finset.sum_eq_zero fun k hk ↦ hzero_off k (Finset.mem_filter.1 hk).2
    linarith
  let pMax : ℝ := ∑ k ∈ E, D.pBar k
  have hpMax_nn : 0 ≤ pMax := Finset.sum_nonneg fun k _ ↦ D.hpBar_nonneg k
  rcases eq_or_lt_of_le hpMax_nn with hpMax0 | hpMax_pos
  · have hpBar_E0 : ∀ k ∈ E, D.pBar k = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ D.hpBar_nonneg k).1 hpMax0.symm
    have h10 : ∑ k ∈ E, pStar k = 0 :=
      Finset.sum_eq_zero fun k hk ↦ hpStar.2.1 k (hpBar_E0 k hk)
    linarith
  · have hkl_E : ∑ k ∈ E, pStar k * Real.log ((D.pBar k / pMax) / pStar k) ≤ 0 := by
      calc ∑ k ∈ E, pStar k * Real.log ((D.pBar k / pMax) / pStar k)
          ≤ ∑ k ∈ E, (D.pBar k / pMax - pStar k) := by
            refine Finset.sum_le_sum fun k _ ↦ ?_
            rcases eq_or_lt_of_le (hpStar.1.1 k) with hpk0 | hpk_pos
            · rw [← hpk0, zero_mul, sub_zero]
              exact div_nonneg (D.hpBar_nonneg k) hpMax_pos.le
            · have hpBar_pos : 0 < D.pBar k := lt_of_le_of_ne (D.hpBar_nonneg k)
                (Ne.symm (mt (hpStar.2.1 k) hpk_pos.ne'))
              have hlog := Real.log_le_sub_one_of_pos
                (div_pos (div_pos hpBar_pos hpMax_pos) hpk_pos)
              have hmul := mul_le_mul_of_nonneg_left hlog hpk_pos.le
              have hrhs : pStar k * ((D.pBar k / pMax) / pStar k - 1) =
                  D.pBar k / pMax - pStar k := by
                field_simp [hpk_pos.ne']
              linarith
        _ = (∑ k ∈ E, D.pBar k) / pMax - ∑ k ∈ E, pStar k := by
            rw [Finset.sum_sub_distrib, ← Finset.sum_div]
        _ = 0 := by rw [div_self hpMax_pos.ne', hpStar_E, sub_self]
    have hkl_split : ∑ k ∈ E, pStar k * Real.log ((D.pBar k / pMax) / pStar k) =
        -(∑ k ∈ E, pStar k * Real.log (pStar k / D.pBar k)) - Real.log pMax := by
      have hterm : ∀ k ∈ E, pStar k * Real.log ((D.pBar k / pMax) / pStar k) =
          -(pStar k * Real.log (pStar k / D.pBar k)) - pStar k * Real.log pMax := by
        intro k _
        rcases eq_or_lt_of_le (hpStar.1.1 k) with hpk0 | hpk_pos
        · simp [← hpk0]
        · have hpBar_pos : 0 < D.pBar k := lt_of_le_of_ne (D.hpBar_nonneg k)
            (Ne.symm (mt (hpStar.2.1 k) hpk_pos.ne'))
          have hdiv : (D.pBar k / pMax) / pStar k = (pStar k / D.pBar k)⁻¹ / pMax := by
            field_simp [hpk_pos.ne', hpBar_pos.ne', hpMax_pos.ne']
          rw [hdiv, Real.log_div (inv_ne_zero (div_pos hpk_pos hpBar_pos).ne') hpMax_pos.ne',
            Real.log_inv]
          ring
      calc ∑ k ∈ E, pStar k * Real.log ((D.pBar k / pMax) / pStar k)
          = ∑ k ∈ E, (-(pStar k * Real.log (pStar k / D.pBar k)) - pStar k * Real.log pMax) :=
            Finset.sum_congr rfl hterm
        _ = -(∑ k ∈ E, pStar k * Real.log (pStar k / D.pBar k)) -
              (∑ k ∈ E, pStar k) * Real.log pMax := by
            rw [Finset.sum_sub_distrib, Finset.sum_neg_distrib, ← Finset.sum_mul]
        _ = -(∑ k ∈ E, pStar k * Real.log (pStar k / D.pBar k)) - Real.log pMax := by
            rw [hpStar_E, one_mul]
    have hkl_total : InformationTheory.discreteKLDiv pStar D.pBar =
        ∑ k ∈ E, pStar k * Real.log (pStar k / D.pBar k) := by
      rw [InformationTheory.discreteKLDiv_eq_sum,
        ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k ↦ c k = M)]
      have hrest : ∑ k ∈ Finset.univ.filter (fun k ↦ ¬ c k = M),
          pStar k * Real.log (pStar k / D.pBar k) = 0 :=
        Finset.sum_eq_zero fun k hk ↦ by simp [hzero_off k (Finset.mem_filter.1 hk).2]
      linarith
    have hbound : -Real.log pMax ≤ D.ρ := by
      have hpStar_kl : InformationTheory.discreteKLDiv pStar D.pBar ≤ D.ρ := hpStar.2.2
      linarith
    exact not_lt.2 hbound hρ_lt

/-- Replace the Kullback–Leibler ambiguity radius of `D` by `ρ'`. -/
@[expose] def withRadius (D : MultiSubsetDRO ιx ιy ιv ιA ιH) (ρ' : ℝ) :
    MultiSubsetDRO ιx ιy ιv ιA ιH :=
  { D with ρ := ρ' }

@[simp] lemma withRadius_P (D : MultiSubsetDRO ιx ιy ιv ιA ιH) (ρ' : ℝ) :
    (D.withRadius ρ').P = D.P := rfl

@[simp] lemma withRadius_κ (D : MultiSubsetDRO ιx ιy ιv ιA ιH) (ρ' : ℝ) :
    (D.withRadius ρ').κ = D.κ := rfl

@[simp] lemma withRadius_Vsub (D : MultiSubsetDRO ιx ιy ιv ιA ιH) (ρ' : ℝ) :
    (D.withRadius ρ').Vsub = D.Vsub := rfl

@[simp] lemma withRadius_pBar (D : MultiSubsetDRO ιx ιy ιv ιA ιH) (ρ' : ℝ) :
    (D.withRadius ρ').pBar = D.pBar := rfl

@[simp] lemma withRadius_ρ (D : MultiSubsetDRO ιx ιy ιv ιA ιH) (ρ' : ℝ) :
    (D.withRadius ρ').ρ = ρ' := rfl

/-- **Radius monotonicity (Remark 5)**: increasing the KL ambiguity radius `ρ₁ ≤ ρ₂`
non-strictly increases `droWorstCaseExpectation`. -/
theorem droWorstCaseExpectation_mono_rho (D : MultiSubsetDRO ιx ιy ιv ιA ιH)
    {ρ₁ ρ₂ : ℝ} (hρ₁ : 0 ≤ ρ₁) (hρ₁₂ : ρ₁ ≤ ρ₂) (x : ιx → ℝ) :
    (D.withRadius ρ₁).droWorstCaseExpectation x ≤ (D.withRadius ρ₂).droWorstCaseExpectation x := by
  rw [droWorstCaseExpectation_def, droWorstCaseExpectation_def]
  have hne₁ : ((D.withRadius ρ₁).ambiguitySet).Nonempty :=
    Optimization.nonempty_discreteKLBall D.hpBar_mem_simplex hρ₁
  refine csSup_le_csSup (bddAbove_droExpectation_image (D.withRadius ρ₂) x) (hne₁.image _) ?_
  exact Set.image_mono (Optimization.discreteKLBall_mono D.pBar hρ₁₂)

/-- **Optimal-value radius monotonicity (Remark 5)**: increasing `ρ₁ ≤ ρ₂` non-strictly increases
the optimal KL-DRO value `droOptVal`. -/
theorem droOptVal_mono_rho (D : MultiSubsetDRO ιx ιy ιv ιA ιH)
    {ρ₁ ρ₂ : ℝ} (hρ₁ : 0 ≤ ρ₁) (hρ₁₂ : ρ₁ ≤ ρ₂)
    (hfeas : ∃ x, D.P.FirstStageFeasible x)
    (hbdd₁ : BddBelow
      ((fun x ↦ (D.withRadius ρ₁).droObjective x) '' {x | D.P.FirstStageFeasible x})) :
    (D.withRadius ρ₁).droOptVal ≤ (D.withRadius ρ₂).droOptVal := by
  rw [droOptVal_def, droOptVal_def]
  obtain ⟨x₀, hx₀⟩ := hfeas
  refine le_csInf ⟨(D.withRadius ρ₂).droObjective x₀, x₀, hx₀, rfl⟩ ?_
  rintro _ ⟨x, hx, rfl⟩
  refine (csInf_le hbdd₁ ⟨x, hx, rfl⟩).trans ?_
  dsimp only
  rw [droObjective_def, droObjective_def]
  simp only [withRadius_P]
  linarith [D.droWorstCaseExpectation_mono_rho hρ₁ hρ₁₂ x]

/-- **Large-radius collapse to conventional RO (Remark 5)**: if a worst-case subset `kStar`
satisfies `0 < D.pBar kStar` and `-Real.log (D.pBar kStar) ≤ D.ρ`, then the Dirac mass at `kStar`
lies in `D.ambiguitySet` and `D.droWorstCaseExpectation x = D.P.worstCaseRecourse x`. -/
theorem droWorstCaseExpectation_eq_worstCaseRecourse_of_large_rho
    (D : MultiSubsetDRO ιx ιy ιv ιA ιH) {x : ιx → ℝ}
    (hne_sub : ∀ k, (D.Vsub k).Nonempty)
    (hbdd_sub : ∀ k, BddAbove ((fun v ↦ D.P.recourseVal x v) '' D.Vsub k))
    (kStar : D.κ) (hkStar_eq : D.subsetWorstCaseRecourse x kStar = D.P.worstCaseRecourse x)
    (hpStar_pos : 0 < D.pBar kStar) (hρ_ge : -Real.log (D.pBar kStar) ≤ D.ρ) :
    D.droWorstCaseExpectation x = D.P.worstCaseRecourse x := by
  classical
  have hpBar_le_one : D.pBar kStar ≤ 1 := D.hpBar_sum ▸
    Finset.single_le_sum (fun k _ ↦ D.hpBar_nonneg k) (Finset.mem_univ kStar)
  have hρ_nn : 0 ≤ D.ρ := by
    have hlog_nonpos : Real.log (D.pBar kStar) ≤ 0 := Real.log_nonpos hpStar_pos.le hpBar_le_one
    linarith
  refine le_antisymm
    (D.droWorstCaseExpectation_le_worstCaseRecourse hρ_nn hne_sub hbdd_sub) ?_
  have hsingle : Pi.single kStar (1 : ℝ) ∈ D.ambiguitySet :=
    (Optimization.single_mem_discreteKLBall_iff D.hpBar_mem_simplex hρ_nn kStar).2
      ⟨hpStar_pos, hρ_ge⟩
  rw [droWorstCaseExpectation_def, ← hkStar_eq]
  refine le_csSup (bddAbove_droExpectation_image D x) ⟨Pi.single kStar (1 : ℝ), hsingle, ?_⟩
  simp [Pi.single_apply]

/-- **Optimal-value large-radius collapse to conventional RO (Remark 5)**: if every first-stage
feasible `x` admits a worst-case subset `kStar` with `0 < D.pBar kStar` and
`-Real.log (D.pBar kStar) ≤ D.ρ`, then `D.droOptVal = D.P.roOptVal`. -/
theorem droOptVal_eq_roOptVal_of_large_rho (D : MultiSubsetDRO ιx ιy ιv ιA ιH)
    (hne_sub : ∀ k, (D.Vsub k).Nonempty)
    (hbdd_sub : ∀ x, D.P.FirstStageFeasible x →
      ∀ k, BddAbove ((fun v ↦ D.P.recourseVal x v) '' D.Vsub k))
    (hAtt : ∀ x, D.P.FirstStageFeasible x → ∃ kStar : D.κ,
      D.subsetWorstCaseRecourse x kStar = D.P.worstCaseRecourse x ∧
        0 < D.pBar kStar ∧ -Real.log (D.pBar kStar) ≤ D.ρ) :
    D.droOptVal = D.P.roOptVal := by
  rw [droOptVal_def, TwoStageLinearRO.roOptVal_def]
  congr 1
  ext val
  refine ⟨?_, ?_⟩
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨kStar, hkStar_eq, hpStar_pos, hρ_ge⟩ := hAtt x hx
    refine ⟨x, hx, ?_⟩
    dsimp only
    rw [droObjective_def, TwoStageLinearRO.roObjective_def,
      D.droWorstCaseExpectation_eq_worstCaseRecourse_of_large_rho hne_sub (hbdd_sub x hx)
        kStar hkStar_eq hpStar_pos hρ_ge]
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨kStar, hkStar_eq, hpStar_pos, hρ_ge⟩ := hAtt x hx
    refine ⟨x, hx, ?_⟩
    dsimp only
    rw [droObjective_def, TwoStageLinearRO.roObjective_def,
      D.droWorstCaseExpectation_eq_worstCaseRecourse_of_large_rho hne_sub (hbdd_sub x hx)
        kStar hkStar_eq hpStar_pos hρ_ge]

/-- **Single-subset (`K = 1`) collapse to conventional RO (Remark 5)**: when `[Unique D.κ]` and
`0 ≤ D.ρ`, `D.droWorstCaseExpectation x = D.P.worstCaseRecourse x`. -/
theorem droWorstCaseExpectation_eq_worstCaseRecourse_of_unique
    (D : MultiSubsetDRO ιx ιy ιv ιA ιH) [Unique D.κ] (hρ : 0 ≤ D.ρ) (x : ιx → ℝ) :
    D.droWorstCaseExpectation x = D.P.worstCaseRecourse x := by
  have hball : D.ambiguitySet = {D.pBar} :=
    Optimization.discreteKLBall_unique D.hpBar_mem_simplex hρ
  have hpBar_def : D.pBar default = 1 := by
    have hsum := D.hpBar_sum
    rw [Fintype.sum_unique] at hsum
    exact hsum
  have hV_eq : D.P.V = D.Vsub default := by
    ext v
    simp [D.hV, Unique.exists_iff]
  rw [droWorstCaseExpectation_def, hball, Set.image_singleton, csSup_singleton,
    Fintype.sum_unique, hpBar_def, one_mul, subsetWorstCaseRecourse_def,
    TwoStageLinearRO.worstCaseRecourse_def, hV_eq]

/-- **Optimal-value single-subset (`K = 1`) collapse to conventional RO (Remark 5)**: when
`[Unique D.κ]` and `0 ≤ D.ρ`, `D.droOptVal = D.P.roOptVal`. -/
theorem droOptVal_eq_roOptVal_of_unique (D : MultiSubsetDRO ιx ιy ιv ιA ιH) [Unique D.κ]
    (hρ : 0 ≤ D.ρ) :
    D.droOptVal = D.P.roOptVal := by
  rw [droOptVal_def, TwoStageLinearRO.roOptVal_def]
  congr 1
  ext val
  refine ⟨?_, ?_⟩
  · rintro ⟨x, hx, rfl⟩
    refine ⟨x, hx, ?_⟩
    dsimp only
    rw [droObjective_def, TwoStageLinearRO.roObjective_def,
      D.droWorstCaseExpectation_eq_worstCaseRecourse_of_unique hρ x]
  · rintro ⟨x, hx, rfl⟩
    refine ⟨x, hx, ?_⟩
    dsimp only
    rw [droObjective_def, TwoStageLinearRO.roObjective_def,
      D.droWorstCaseExpectation_eq_worstCaseRecourse_of_unique hρ x]

/-- **Subset-refinement conservatism reduction (Remark 5)**: if `D'` refines `D` via a map
`f : D'.κ → D.κ` satisfying `D'.P = D.P`, `D'.ρ = D.ρ`,
`\bigcup_{f(a) = k} \mathcal{V}'_a = \mathcal{V}_k`, and
`\sum_{f(a) = k} \bar{q}_a = \bar{p}_k`, then `D'.droWorstCaseExpectation x ≤
D.droWorstCaseExpectation x`. -/
theorem droWorstCaseExpectation_refine_le
    (D D' : MultiSubsetDRO ιx ιy ιv ιA ιH) [DecidableEq D.κ] (f : D'.κ → D.κ)
    (hP : D'.P = D.P) (hρ_eq : D'.ρ = D.ρ) (hρ : 0 ≤ D'.ρ)
    (hV_ref : ∀ k : D.κ, (⋃ (a : D'.κ) (_ : f a = k), D'.Vsub a) = D.Vsub k)
    (hp_ref : ∀ k : D.κ, (∑ a with f a = k, D'.pBar a) = D.pBar k)
    {x : ιx → ℝ} (hne_fine : ∀ a : D'.κ, (D'.Vsub a).Nonempty)
    (hbdd_coarse : ∀ k : D.κ, BddAbove ((fun v ↦ D.P.recourseVal x v) '' D.Vsub k)) :
    D'.droWorstCaseExpectation x ≤ D.droWorstCaseExpectation x := by
  have hsub_incl : ∀ a : D'.κ, D'.Vsub a ⊆ D.Vsub (f a) := by
    intro a v hv
    rw [← hV_ref (f a)]
    exact Set.mem_iUnion₂.2 ⟨a, rfl, hv⟩
  have hsub_le : ∀ a : D'.κ,
      D'.subsetWorstCaseRecourse x a ≤ D.subsetWorstCaseRecourse x (f a) := by
    intro a
    rw [subsetWorstCaseRecourse_def, subsetWorstCaseRecourse_def, hP]
    exact csSup_le_csSup (hbdd_coarse (f a)) ((hne_fine a).image _) (Set.image_mono (hsub_incl a))
  rw [droWorstCaseExpectation_def]
  refine csSup_le ((Optimization.nonempty_discreteKLBall D'.hpBar_mem_simplex hρ).image _) ?_
  rintro _ ⟨q, hq, rfl⟩
  let p : D.κ → ℝ := fun k ↦ ∑ a with f a = k, q a
  have hp_mem : p ∈ D.ambiguitySet := by
    have hpush := Optimization.pushforward_mem_discreteKLBall f D'.hpBar_mem_simplex hq
    have hpBar_fn : (fun k ↦ ∑ a with f a = k, D'.pBar a) = D.pBar := funext hp_ref
    rw [mem_ambiguitySet_iff, ← hpBar_fn, ← hρ_eq]
    exact hpush
  calc ∑ a, q a * D'.subsetWorstCaseRecourse x a
      ≤ ∑ a, q a * D.subsetWorstCaseRecourse x (f a) :=
        Finset.sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left (hsub_le a) (hq.1.1 a)
    _ = ∑ k, ∑ a with f a = k, q a * D.subsetWorstCaseRecourse x (f a) :=
        (Finset.sum_fiberwise_of_maps_to (fun a _ ↦ Finset.mem_univ (f a)) _).symm
    _ = ∑ k, p k * D.subsetWorstCaseRecourse x k := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hcongr : ∑ a with f a = k, q a * D.subsetWorstCaseRecourse x (f a) =
            ∑ a with f a = k, q a * D.subsetWorstCaseRecourse x k := by
          refine Finset.sum_congr rfl fun a ha ↦ ?_
          rw [(Finset.mem_filter.1 ha).2]
        rw [hcongr, ← Finset.sum_mul]
    _ ≤ D.droWorstCaseExpectation x :=
        le_csSup (bddAbove_droExpectation_image D x) ⟨p, hp_mem, rfl⟩

/-- **Optimal-value subset-refinement conservatism reduction (Remark 5)**: under a partition
refinement `f : D'.κ → D.κ`, `D'.droOptVal ≤ D.droOptVal`. -/
theorem droOptVal_refine_le
    (D D' : MultiSubsetDRO ιx ιy ιv ιA ιH) [DecidableEq D.κ] (f : D'.κ → D.κ)
    (hP : D'.P = D.P) (hρ_eq : D'.ρ = D.ρ) (hρ : 0 ≤ D'.ρ)
    (hV_ref : ∀ k : D.κ, (⋃ (a : D'.κ) (_ : f a = k), D'.Vsub a) = D.Vsub k)
    (hp_ref : ∀ k : D.κ, (∑ a with f a = k, D'.pBar a) = D.pBar k)
    (hne_fine : ∀ a : D'.κ, (D'.Vsub a).Nonempty)
    (hbdd_coarse : ∀ x, D.P.FirstStageFeasible x →
      ∀ k : D.κ, BddAbove ((fun v ↦ D.P.recourseVal x v) '' D.Vsub k))
    (hfeas : ∃ x, D.P.FirstStageFeasible x)
    (hbdd_fine : BddBelow ((fun x ↦ D'.droObjective x) '' {x | D'.P.FirstStageFeasible x})) :
    D'.droOptVal ≤ D.droOptVal := by
  rw [droOptVal_def, droOptVal_def]
  obtain ⟨x₀, hx₀⟩ := hfeas
  refine le_csInf ⟨D.droObjective x₀, x₀, hx₀, rfl⟩ ?_
  rintro _ ⟨x, hx, rfl⟩
  have hx' : D'.P.FirstStageFeasible x := hP ▸ hx
  refine (csInf_le hbdd_fine ⟨x, hx', rfl⟩).trans ?_
  dsimp only
  rw [droObjective_def, droObjective_def, hP]
  linarith [D.droWorstCaseExpectation_refine_le D' f hP hρ_eq hρ hV_ref hp_ref hne_fine
    (hbdd_coarse x hx)]

end MultiSubsetDRO

end ConservatismHierarchy

/-! ### 3. Assumption 2, dualized constraint (`\eqref{eq:20}`), and universal reformulation -/

section DualAndUniversal

namespace MultiSubsetDRO

variable {ιx ιy ιv ιA ιH : Type*}
  [Fintype ιx] [Fintype ιy] [Fintype ιv] [Fintype ιA] [Fintype ιH]

/-- Dualized KL-DRO epigraph constraint `\eqref{eq:20}` with strictly positive dual multiplier
`0 < ν`:
`\mu + \rho \nu + \nu \sum_k \bar{p}_k \exp((\mathcal{C}(x, \mathcal{V}_k) - \mu) / \nu - 1)
\le \eta`. -/
def droDualConstraint (D : MultiSubsetDRO ιx ιy ιv ιA ιH)
    (x : ιx → ℝ) (η μ ν : ℝ) : Prop :=
  0 < ν ∧
    μ + D.ρ * ν +
      ν * ∑ k, D.pBar k * Real.exp ((D.subsetWorstCaseRecourse x k - μ) / ν - 1) ≤ η

/-- Definitional equality for `MultiSubsetDRO.droDualConstraint`. -/
lemma droDualConstraint_def (D : MultiSubsetDRO ιx ιy ιv ιA ιH)
    (x : ιx → ℝ) (η μ ν : ℝ) :
    D.droDualConstraint x η μ ν =
      (0 < ν ∧
        μ + D.ρ * ν +
          ν * ∑ k, D.pBar k * Real.exp ((D.subsetWorstCaseRecourse x k - μ) / ν - 1) ≤ η) := by
  simp only [droDualConstraint]

/-- Identification of `D.droDualConstraint x η μ ν` with `0 < ν` and
`Optimization.klDualObj D.pBar D.ρ (fun k ↦ D.subsetWorstCaseRecourse x k) μ ν ≤ η`. -/
lemma droDualConstraint_iff_klDualObj (D : MultiSubsetDRO ιx ιy ιv ιA ιH)
    (x : ιx → ℝ) (η μ ν : ℝ) :
    D.droDualConstraint x η μ ν ↔
      0 < ν ∧
        Optimization.klDualObj D.pBar D.ρ (fun k ↦ D.subsetWorstCaseRecourse x k) μ ν ≤ η := by
  rw [droDualConstraint_def]
  refine and_congr_right fun hν ↦ ?_
  rw [Optimization.klDualObj_of_pos D.pBar D.ρ (fun k ↦ D.subsetWorstCaseRecourse x k) μ hν]
  have hsum : ν * ∑ k, D.pBar k * Real.exp ((D.subsetWorstCaseRecourse x k - μ) / ν - 1) =
      ∑ k, D.pBar k * (ν * Real.exp ((D.subsetWorstCaseRecourse x k - μ) / ν - 1)) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hsum]

/-- Perspective-closure dualized KL-DRO epigraph constraint with `0 ≤ ν`, extending
`droDualConstraint` to the boundary `ν = 0` via `Optimization.klDualObj` and the support bound
`ν = 0 → ∀ k, 0 < D.pBar k → D.subsetWorstCaseRecourse x k ≤ μ`. -/
def droDualConstraintClosed (D : MultiSubsetDRO ιx ιy ιv ιA ιH)
    (x : ιx → ℝ) (η μ ν : ℝ) : Prop :=
  0 ≤ ν ∧
    (ν = 0 → ∀ k, 0 < D.pBar k → D.subsetWorstCaseRecourse x k ≤ μ) ∧
    Optimization.klDualObj D.pBar D.ρ (fun k ↦ D.subsetWorstCaseRecourse x k) μ ν ≤ η

/-- Definitional equality for `MultiSubsetDRO.droDualConstraintClosed`. -/
lemma droDualConstraintClosed_def (D : MultiSubsetDRO ιx ιy ιv ιA ιH)
    (x : ιx → ℝ) (η μ ν : ℝ) :
    D.droDualConstraintClosed x η μ ν =
      (0 ≤ ν ∧
        (ν = 0 → ∀ k, 0 < D.pBar k → D.subsetWorstCaseRecourse x k ≤ μ) ∧
        Optimization.klDualObj D.pBar D.ρ (fun k ↦ D.subsetWorstCaseRecourse x k) μ ν ≤ η) := by
  simp only [droDualConstraintClosed]

/-- Any strictly positive dual certificate `D.droDualConstraint x η μ ν` implies
`D.droWorstCaseExpectation x ≤ η`. -/
theorem droWorstCaseExpectation_le_of_droDualConstraint (D : MultiSubsetDRO ιx ιy ιv ιA ιH)
    (hρ : 0 ≤ D.ρ) {x : ιx → ℝ} {η μ ν : ℝ} (hdual : D.droDualConstraint x η μ ν) :
    D.droWorstCaseExpectation x ≤ η := by
  obtain ⟨hν, hle⟩ := (D.droDualConstraint_iff_klDualObj x η μ ν).1 hdual
  rw [droWorstCaseExpectation_def]
  refine csSup_le ((Optimization.nonempty_discreteKLBall D.hpBar_mem_simplex hρ).image _) ?_
  rintro _ ⟨p, hp, rfl⟩
  exact (Optimization.sum_mul_le_klDualObj D.hpBar_mem_simplex hp
    (fun k ↦ D.subsetWorstCaseRecourse x k) μ hν).trans hle

/-- Whenever `D.droWorstCaseExpectation x < η` and `0 ≤ D.ρ`, there exist `μ : ℝ` and `0 < ν`
satisfying the smooth exponential dual constraint `D.droDualConstraint x η μ ν`
(`\eqref{eq:20}`). -/
theorem exists_droDualConstraint_of_lt (D : MultiSubsetDRO ιx ιy ιv ιA ιH)
    (hρ : 0 ≤ D.ρ) {x : ιx → ℝ} {η : ℝ} (hlt : D.droWorstCaseExpectation x < η) :
    ∃ μ ν : ℝ, D.droDualConstraint x η μ ν := by
  let c : D.κ → ℝ := fun k ↦ D.subsetWorstCaseRecourse x k
  have hexp : D.droWorstCaseExpectation x =
      sInf {val : ℝ | ∃ (μ ν : ℝ), 0 < ν ∧ Optimization.klDualObj D.pBar D.ρ c μ ν = val} := by
    rw [droWorstCaseExpectation_def, ambiguitySet_def]
    exact Optimization.klDualObj_sInf_eq_sSup D.hpBar_mem_simplex hρ c
  rw [hexp] at hlt
  have hS_ne :
      {val : ℝ | ∃ (μ ν : ℝ), 0 < ν ∧ Optimization.klDualObj D.pBar D.ρ c μ ν = val}.Nonempty :=
    ⟨Optimization.klDualObj D.pBar D.ρ c 0 1, 0, 1, zero_lt_one, rfl⟩
  obtain ⟨val, ⟨μ, ν, hν, rfl⟩, hval_lt⟩ := exists_lt_of_csInf_lt hS_ne hlt
  exact ⟨μ, ν, (D.droDualConstraint_iff_klDualObj x η μ ν).2 ⟨hν, hval_lt.le⟩⟩

/-- For strictly positive ambiguity radius `0 < D.ρ`, `D.droWorstCaseExpectation x ≤ η` holds if
and only if there exist `μ : ℝ` and `0 ≤ ν` satisfying `D.droDualConstraintClosed x η μ ν`
(Bertsimas–den Hertog Lemma 19.1, `\eqref{eq:20}`). -/
theorem droWorstCaseExpectation_le_iff_exists_droDualConstraintClosed
    (D : MultiSubsetDRO ιx ιy ιv ιA ιH) (hρ : 0 < D.ρ) (x : ιx → ℝ) (η : ℝ) :
    D.droWorstCaseExpectation x ≤ η ↔
      ∃ μ ν : ℝ, D.droDualConstraintClosed x η μ ν := by
  let c : D.κ → ℝ := fun k ↦ D.subsetWorstCaseRecourse x k
  refine ⟨fun hle ↦ ?_, ?_⟩
  · obtain ⟨pStar, μStar, νStar, hpStar, hνStar_nn, hzero, heq⟩ :=
      Optimization.exists_klDualObj_closure_eq_of_pos D.hpBar_mem_simplex hρ c
    have hpStar_le : ∑ k, pStar k * c k ≤ D.droWorstCaseExpectation x :=
      le_csSup (bddAbove_droExpectation_image D x) ⟨pStar, hpStar, rfl⟩
    refine ⟨μStar, νStar, hνStar_nn, hzero, ?_⟩
    rw [← heq]
    exact hpStar_le.trans hle
  · rintro ⟨μ, ν, hν, hzero, hdual_le⟩
    rw [droWorstCaseExpectation_def]
    refine csSup_le ((Optimization.nonempty_discreteKLBall D.hpBar_mem_simplex hρ.le).image _) ?_
    rintro _ ⟨p, hp, rfl⟩
    exact (Optimization.sum_mul_le_klDualObj_of_nonneg D.hpBar_mem_simplex hp c μ hν hzero).trans
      hdual_le

/-- **Dualized epigraph reformulation (`\eqref{eq:20}`)**: for every `0 ≤ D.ρ`, the optimal
KL-DRO value `D.droOptVal` equals the infimum of `D.P.c ⬝ᵥ x + η` over first-stage feasible `x`
and dual multipliers `(η, μ, ν)` satisfying `D.droDualConstraint x η μ ν`. -/
theorem droOptVal_eq_dual_sInf (D : MultiSubsetDRO ιx ιy ιv ιA ιH) (hρ : 0 ≤ D.ρ) :
    D.droOptVal =
      sInf {val : ℝ | ∃ (x : ιx → ℝ) (η μ ν : ℝ),
        D.P.FirstStageFeasible x ∧ D.droDualConstraint x η μ ν ∧ D.P.c ⬝ᵥ x + η = val} := by
  rw [droOptVal_def]
  let S₁ : Set ℝ := (fun x ↦ D.droObjective x) '' {x | D.P.FirstStageFeasible x}
  let S₂ : Set ℝ := {val : ℝ | ∃ (x : ιx → ℝ) (η μ ν : ℝ),
    D.P.FirstStageFeasible x ∧ D.droDualConstraint x η μ ν ∧ D.P.c ⬝ᵥ x + η = val}
  change sInf S₁ = sInf S₂
  have hlower : ∀ y ∈ S₂, ∃ z ∈ S₁, z ≤ y := by
    rintro _ ⟨x, η, μ, ν, hx, hdual, rfl⟩
    refine ⟨D.droObjective x, ⟨x, hx, rfl⟩, ?_⟩
    rw [droObjective_def]
    linarith [D.droWorstCaseExpectation_le_of_droDualConstraint hρ hdual]
  have hupper : ∀ z ∈ S₁, ∀ ε : ℝ, 0 < ε → ∃ y ∈ S₂, y ≤ z + ε := by
    rintro _ ⟨x, hx, rfl⟩ ε hε
    have hlt : D.droWorstCaseExpectation x < D.droWorstCaseExpectation x + ε := by linarith
    obtain ⟨μ, ν, hdual⟩ := D.exists_droDualConstraint_of_lt hρ hlt
    refine ⟨D.P.c ⬝ᵥ x + (D.droWorstCaseExpectation x + ε),
      ⟨x, D.droWorstCaseExpectation x + ε, μ, ν, hx, hdual, rfl⟩, ?_⟩
    dsimp only
    rw [droObjective_def]
    linarith
  by_cases hne₁ : S₁.Nonempty
  · have hne₂ : S₂.Nonempty := by
      obtain ⟨z, hz⟩ := hne₁
      obtain ⟨y, hy, _⟩ := hupper z hz 1 zero_lt_one
      exact ⟨y, hy⟩
    by_cases hbdd₁ : BddBelow S₁
    · have hbdd₂ : BddBelow S₂ := by
        obtain ⟨M, hM⟩ := hbdd₁
        refine ⟨M, fun y hy ↦ ?_⟩
        obtain ⟨z, hz, hzy⟩ := hlower y hy
        exact (hM hz).trans hzy
      refine le_antisymm ?_ ?_
      · refine le_csInf hne₂ fun y hy ↦ ?_
        obtain ⟨z, hz, hzy⟩ := hlower y hy
        exact (csInf_le hbdd₁ hz).trans hzy
      · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
        have hsub_le : sInf S₂ - ε ≤ sInf S₁ := by
          refine le_csInf hne₁ fun z hz ↦ sub_le_iff_le_add.2 ?_
          obtain ⟨y, hy, hyz⟩ := hupper z hz ε hε
          exact (csInf_le hbdd₂ hy).trans hyz
        linarith
    · have hnbdd₂ : ¬ BddBelow S₂ := by
        rintro ⟨M, hM⟩
        refine hbdd₁ ⟨M - 1, fun z hz ↦ ?_⟩
        obtain ⟨y, hy, hyz⟩ := hupper z hz 1 zero_lt_one
        have hMy : M ≤ y := hM hy
        linarith
      rw [Real.sInf_of_not_bddBelow hbdd₁, Real.sInf_of_not_bddBelow hnbdd₂]
  · rw [Set.not_nonempty_iff_eq_empty] at hne₁
    have hemp₂ : S₂ = ∅ := by
      rw [Set.eq_empty_iff_forall_notMem]
      rintro y hy
      obtain ⟨z, hz, _⟩ := hlower y hy
      rw [hne₁] at hz
      exact hz
    rw [hne₁, hemp₂]

end MultiSubsetDRO

/-- Polyhedral multi-subset KL-DRO problem (Assumption 2), where each uncertainty subset
`\mathcal{V}_k = \{\mathbf{v} \mid \mathbf{D}_k \mathbf{v} \le \mathbf{d}_k\}` is given by a
finite system of linear inequalities. -/
structure PolyhedralMultiSubsetDRO.{u₁, u₂, u₃, u₄, u₅, u₆, u₇}
    (ιx : Type u₁) (ιy : Type u₂) (ιv : Type u₃) (ιA : Type u₄) (ιH : Type u₅)
    [Fintype ιx] [Fintype ιy] [Fintype ιv] [Fintype ιA] [Fintype ιH] where
  /-- Underlying multi-subset KL-DRO problem. -/
  D : MultiSubsetDRO.{u₁, u₂, u₃, u₄, u₅, u₆} ιx ιy ιv ιA ιH
  /-- Row index type of the half-space representation of subset `k`. -/
  ιD : D.κ → Type u₇
  [instFiniteιD : ∀ k, Finite (ιD k)]
  /-- Constraint matrix `\mathbf{D}_k` defining subset `\mathcal{V}_k`. -/
  Dmat : ∀ k, Matrix (ιD k) ιv ℝ
  /-- Right-hand side vector `\mathbf{d}_k` defining subset `\mathcal{V}_k`. -/
  dvec : ∀ k, ιD k → ℝ
  /-- Polyhedral half-space representation
  `\mathcal{V}_k = \{\mathbf{v} \mid \mathbf{D}_k \mathbf{v} \le \mathbf{d}_k\}`. -/
  hVsub : ∀ k, D.Vsub k = (Dmat k).halfspacePolyhedron (dvec k)

namespace PolyhedralMultiSubsetDRO

variable {ιx ιy ιv ιA ιH : Type*}
  [Fintype ιx] [Fintype ιy] [Fintype ιv] [Fintype ιA] [Fintype ιH]

/-- `Finite` instance for the half-space row index type `PD.ιD k`. -/
instance instFinite_ιD (PD : PolyhedralMultiSubsetDRO ιx ιy ιv ιA ιH) (k : PD.D.κ) :
    Finite (PD.ιD k) :=
  PD.instFiniteιD k

/-- Assumption 2: every polyhedral uncertainty subset `\mathcal{V}_k` is nonempty and bounded. -/
def IsValid (PD : PolyhedralMultiSubsetDRO ιx ιy ιv ιA ιH) : Prop :=
  ∀ k, (PD.D.Vsub k).Nonempty ∧ Bornology.IsBounded (PD.D.Vsub k)

/-- Definitional equality for `PolyhedralMultiSubsetDRO.IsValid`. -/
lemma isValid_def (PD : PolyhedralMultiSubsetDRO ιx ιy ιv ιA ιH) :
    PD.IsValid = ∀ k, (PD.D.Vsub k).Nonempty ∧ Bornology.IsBounded (PD.D.Vsub k) := by
  simp only [IsValid]

/-- Characterization of `PolyhedralMultiSubsetDRO.IsValid`. -/
@[simp, grind =]
lemma isValid_iff (PD : PolyhedralMultiSubsetDRO ιx ιy ιv ιA ιH) :
    PD.IsValid ↔ ∀ k, (PD.D.Vsub k).Nonempty ∧ Bornology.IsBounded (PD.D.Vsub k) := by
  simp only [IsValid]

/-- Under `PD.IsValid`, every subset `PD.D.Vsub k` is nonempty. -/
lemma hne_sub (PD : PolyhedralMultiSubsetDRO ιx ιy ιv ιA ιH) (hval : PD.IsValid) (k : PD.D.κ) :
    (PD.D.Vsub k).Nonempty :=
  (hval k).1

/-- Under `PD.IsValid`, every subset `PD.D.Vsub k` is bounded. -/
lemma hbdd_sub (PD : PolyhedralMultiSubsetDRO ιx ιy ιv ιA ιH) (hval : PD.IsValid) (k : PD.D.κ) :
    Bornology.IsBounded (PD.D.Vsub k) :=
  (hval k).2

/-- Every polyhedral subset `PD.D.Vsub k` is closed. -/
lemma isClosed_sub (PD : PolyhedralMultiSubsetDRO ιx ιy ιv ιA ιH) (k : PD.D.κ) :
    IsClosed (PD.D.Vsub k) :=
  PD.hVsub k ▸ (PD.Dmat k).isClosed_halfspacePolyhedron (PD.dvec k)

/-- Under `PD.IsValid`, every polyhedral subset `PD.D.Vsub k` is compact. -/
lemma isCompact_sub (PD : PolyhedralMultiSubsetDRO ιx ιy ιv ιA ιH) (hval : PD.IsValid)
    (k : PD.D.κ) :
    IsCompact (PD.D.Vsub k) :=
  Metric.isCompact_of_isClosed_isBounded (PD.isClosed_sub k) (PD.hbdd_sub hval k)

/-- Under `PD.IsValid`, feasibility on `PD.D.P.V`, and recourse dual feasibility, the recourse
values on `PD.D.Vsub k` are bounded above. -/
lemma bddAbove_subsetRecourse (PD : PolyhedralMultiSubsetDRO ιx ιy ιv ιA ιH) (hval : PD.IsValid)
    {x : ιx → ℝ} (hrc_x : ∀ v ∈ PD.D.P.V, (PD.D.P.recourseSet x v).Nonempty)
    (hdual : PD.D.P.RecourseDualFeasible) (k : PD.D.κ) :
    BddAbove ((fun v ↦ PD.D.P.recourseVal x v) '' PD.D.Vsub k) := by
  have hsub_feas : PD.D.Vsub k ⊆ {v : ιv → ℝ | (PD.D.P.recourseSet x v).Nonempty} := fun v hv ↦
    hrc_x v (PD.D.hV ▸ subset_unionUncertaintySet PD.D.Vsub k hv)
  exact ((PD.isCompact_sub hval k).image_of_continuousOn
    ((PD.D.P.continuousOn_recourseVal_right x hdual).mono hsub_feas)).bddAbove

/-- Finite extreme-point set `\mathcal{S}_k := \mathrm{ext}(\mathcal{V}_k)` of subset `k`. -/
def vertexSet (PD : PolyhedralMultiSubsetDRO ιx ιy ιv ιA ιH) (k : PD.D.κ) : Set (ιv → ℝ) :=
  Set.extremePoints ℝ (PD.D.Vsub k)

/-- Definitional equality for `PolyhedralMultiSubsetDRO.vertexSet`. -/
lemma vertexSet_def (PD : PolyhedralMultiSubsetDRO ιx ιy ιv ιA ιH) (k : PD.D.κ) :
    PD.vertexSet k = Set.extremePoints ℝ (PD.D.Vsub k) := by
  simp only [vertexSet]

/-- Every vertex set `PD.vertexSet k` is finite. -/
theorem finite_vertexSet (PD : PolyhedralMultiSubsetDRO ιx ιy ιv ιA ιH) (k : PD.D.κ) :
    (PD.vertexSet k).Finite := by
  rw [vertexSet_def, PD.hVsub k]
  exact (PD.Dmat k).finite_extremePoints_halfspacePolyhedron (PD.dvec k)

/-- Under `PD.IsValid`, `PD.D.Vsub k` equals the convex hull of `PD.vertexSet k`. -/
theorem convexHull_vertexSet_eq (PD : PolyhedralMultiSubsetDRO ιx ιy ιv ιA ιH)
    (hval : PD.IsValid) (k : PD.D.κ) :
    convexHull ℝ (PD.vertexSet k) = PD.D.Vsub k := by
  have hbdd : Bornology.IsBounded ((PD.Dmat k).halfspacePolyhedron (PD.dvec k)) := by
    rw [← PD.hVsub k]
    exact PD.hbdd_sub hval k
  rw [vertexSet_def, PD.hVsub k]
  exact (PD.Dmat k).convexHull_extremePoints_halfspacePolyhedron hbdd

/-- Under `PD.IsValid`, every vertex set `PD.vertexSet k` is nonempty. -/
theorem vertexSet_nonempty (PD : PolyhedralMultiSubsetDRO ιx ιy ιv ιA ιH)
    (hval : PD.IsValid) (k : PD.D.κ) :
    (PD.vertexSet k).Nonempty := by
  by_contra hemp
  rw [Set.not_nonempty_iff_eq_empty] at hemp
  have hv_emp : PD.D.Vsub k = ∅ := by
    rw [← PD.convexHull_vertexSet_eq hval k, hemp]
    simp
  exact (PD.hne_sub hval k).ne_empty hv_emp

/-- Every extreme point in `PD.vertexSet k` belongs to `PD.D.Vsub k`. -/
lemma vertexSet_subset (PD : PolyhedralMultiSubsetDRO ιx ιy ιv ιA ιH) (k : PD.D.κ) :
    PD.vertexSet k ⊆ PD.D.Vsub k :=
  extremePoints_subset

/-- **Extreme-point attainment of subset worst-case recourse**: under Assumption 2 (`PD.IsValid`),
`PD.D.subsetWorstCaseRecourse x k` is attained at some extreme point `v ∈ PD.vertexSet k`. -/
theorem exists_subsetWorstCaseRecourse_attained_vertexSet
    (PD : PolyhedralMultiSubsetDRO ιx ιy ιv ιA ιH) (hval : PD.IsValid)
    {x : ιx → ℝ} (hrc_x : ∀ v ∈ PD.D.P.V, (PD.D.P.recourseSet x v).Nonempty)
    (hdual : PD.D.P.RecourseDualFeasible) (k : PD.D.κ) :
    ∃ v ∈ PD.vertexSet k, PD.D.subsetWorstCaseRecourse x k = PD.D.P.recourseVal x v := by
  have hE_fin : (PD.vertexSet k).Finite := PD.finite_vertexSet k
  have hE_ne : (PD.vertexSet k).Nonempty := PD.vertexSet_nonempty hval k
  have hE_fin_ne : hE_fin.toFinset.Nonempty := hE_fin.toFinset_nonempty.mpr hE_ne
  obtain ⟨v₀, hv₀_fin, hv₀_max⟩ :=
    Finset.exists_max_image hE_fin.toFinset (fun v ↦ PD.D.P.recourseVal x v) hE_fin_ne
  have hv₀_ext : v₀ ∈ PD.vertexSet k := hE_fin.mem_toFinset.mp hv₀_fin
  have hE_feas : ∀ u ∈ PD.vertexSet k, (PD.D.P.recourseSet x u).Nonempty := fun u hu ↦
    hrc_x u (PD.D.hV ▸ subset_unionUncertaintySet PD.D.Vsub k (PD.vertexSet_subset k hu))
  have hsub_le : PD.D.subsetWorstCaseRecourse x k ≤ PD.D.P.recourseVal x v₀ := by
    rw [MultiSubsetDRO.subsetWorstCaseRecourse_def]
    refine csSup_le ((PD.hne_sub hval k).image _) ?_
    rintro _ ⟨v, hv, rfl⟩
    rw [← PD.convexHull_vertexSet_eq hval k] at hv
    obtain ⟨u, hu_ext, hvu⟩ :=
      PD.D.P.exists_recourseVal_ge_of_mem_convexHull_finite hE_fin hv hE_feas
    exact hvu.trans (hv₀_max u (hE_fin.mem_toFinset.mpr hu_ext))
  have hle_sup : PD.D.P.recourseVal x v₀ ≤ PD.D.subsetWorstCaseRecourse x k := by
    rw [MultiSubsetDRO.subsetWorstCaseRecourse_def]
    exact le_csSup (PD.bddAbove_subsetRecourse hval hrc_x hdual k)
      ⟨v₀, PD.vertexSet_subset k hv₀_ext, rfl⟩
  exact ⟨v₀, hv₀_ext, le_antisymm hsub_le hle_sup⟩

/-- **Extreme-point supremum identity for subset worst-case recourse**: under Assumption 2,
`\mathcal{C}(x, \mathcal{V}_k)` equals the supremum of `PD.D.P.recourseVal x v` over the finite
vertex set `PD.vertexSet k` (`\mathcal{S}_k`). -/
theorem subsetWorstCaseRecourse_eq_sSup_extremePoints
    (PD : PolyhedralMultiSubsetDRO ιx ιy ιv ιA ιH) (hval : PD.IsValid)
    {x : ιx → ℝ} (hrc_x : ∀ v ∈ PD.D.P.V, (PD.D.P.recourseSet x v).Nonempty)
    (hdual : PD.D.P.RecourseDualFeasible) (k : PD.D.κ) :
    PD.D.subsetWorstCaseRecourse x k =
      sSup ((fun v ↦ PD.D.P.recourseVal x v) '' PD.vertexSet k) := by
  obtain ⟨v₀, hv₀_ext, hv₀_eq⟩ :=
    PD.exists_subsetWorstCaseRecourse_attained_vertexSet hval hrc_x hdual k
  have hE_bdd : BddAbove ((fun v ↦ PD.D.P.recourseVal x v) '' PD.vertexSet k) :=
    ((PD.finite_vertexSet k).image _).bddAbove
  refine le_antisymm ?_ ?_
  · rw [hv₀_eq]
    exact le_csSup hE_bdd ⟨v₀, hv₀_ext, rfl⟩
  · refine csSup_le ((PD.vertexSet_nonempty hval k).image _) ?_
    rintro _ ⟨v, hv, rfl⟩
    rw [MultiSubsetDRO.subsetWorstCaseRecourse_def]
    exact le_csSup (PD.bddAbove_subsetRecourse hval hrc_x hdual k)
      ⟨v, PD.vertexSet_subset k hv, rfl⟩

/-- Feasibility predicate of the finite-vertex universal reformulation
`\eqref{eq:two_stage_universal}` (`main.tex`, Proof of Theorem 2): first-stage decision `x`,
vertex-indexed recourse policies `y k v` for `v ∈ PD.vertexSet k`, epigraph variable `η`, and
KL-dual variables `(μ, ν)` with `0 < ν` satisfying the exponential perspective inequality across
all vertex tuples `v : ∀ k, PD.vertexSet k`. -/
def UniversalVertexFeasible (PD : PolyhedralMultiSubsetDRO ιx ιy ιv ιA ιH)
    (x : ιx → ℝ) (y : ∀ k : PD.D.κ, PD.vertexSet k → (ιy → ℝ))
    (η μ ν : ℝ) : Prop :=
  PD.D.P.FirstStageFeasible x ∧
    (∀ (k : PD.D.κ) (v : PD.vertexSet k), y k v ∈ PD.D.P.recourseSet x v.1) ∧
    0 < ν ∧
    ∀ v : ∀ k : PD.D.κ, PD.vertexSet k,
      μ + PD.D.ρ * ν +
        ν * ∑ k, PD.D.pBar k *
          Real.exp ((PD.D.P.b ⬝ᵥ y k (v k) - μ) / ν - 1) ≤ η

/-- Definitional equality for `PolyhedralMultiSubsetDRO.UniversalVertexFeasible`. -/
lemma universalVertexFeasible_def (PD : PolyhedralMultiSubsetDRO ιx ιy ιv ιA ιH)
    (x : ιx → ℝ) (y : ∀ k : PD.D.κ, PD.vertexSet k → (ιy → ℝ))
    (η μ ν : ℝ) :
    PD.UniversalVertexFeasible x y η μ ν =
      (PD.D.P.FirstStageFeasible x ∧
        (∀ (k : PD.D.κ) (v : PD.vertexSet k), y k v ∈ PD.D.P.recourseSet x v.1) ∧
        0 < ν ∧
        ∀ v : ∀ k : PD.D.κ, PD.vertexSet k,
          μ + PD.D.ρ * ν +
            ν * ∑ k, PD.D.pBar k *
              Real.exp ((PD.D.P.b ⬝ᵥ y k (v k) - μ) / ν - 1) ≤ η) := by
  simp only [UniversalVertexFeasible]

/-- **Finite-vertex universal reformulation (`\eqref{eq:two_stage_universal}`, Appendix Proof of
Theorem 2)**: under Assumption 2 (`PD.IsValid`), `0 ≤ PD.D.ρ`, relatively complete recourse, and
recourse dual feasibility, the optimal value `PD.D.droOptVal` of the multi-subset KL-DRO problem
`\eqref{eq:two_stage_dro}` equals the optimal value of the finite-vertex universal problem
`\eqref{eq:two_stage_universal}`. -/
theorem droOptVal_eq_universal_sInf
    (PD : PolyhedralMultiSubsetDRO ιx ιy ιv ιA ιH) (hval : PD.IsValid)
    (hρ : 0 ≤ PD.D.ρ) (hrc : PD.D.P.RelativelyCompleteRecourse)
    (hdual : PD.D.P.RecourseDualFeasible) :
    PD.D.droOptVal =
      sInf {val : ℝ | ∃ (x : ιx → ℝ) (y : ∀ k : PD.D.κ, PD.vertexSet k → (ιy → ℝ))
        (η μ ν : ℝ), PD.UniversalVertexFeasible x y η μ ν ∧ PD.D.P.c ⬝ᵥ x + η = val} := by
  rw [MultiSubsetDRO.droOptVal_def]
  let S₁ : Set ℝ := (fun x ↦ PD.D.droObjective x) '' {x | PD.D.P.FirstStageFeasible x}
  let S₂ : Set ℝ := {val : ℝ | ∃ (x : ιx → ℝ)
    (y : ∀ k : PD.D.κ, PD.vertexSet k → (ιy → ℝ)) (η μ ν : ℝ),
    PD.UniversalVertexFeasible x y η μ ν ∧ PD.D.P.c ⬝ᵥ x + η = val}
  change sInf S₁ = sInf S₂
  have hlower : ∀ u ∈ S₂, ∃ z ∈ S₁, z ≤ u := by
    rintro _ ⟨x, y, η, μ, ν, ⟨hx, hy_feas, hν, huniv⟩, rfl⟩
    refine ⟨PD.D.droObjective x, ⟨x, hx, rfl⟩, ?_⟩
    have hrc_x : ∀ v ∈ PD.D.P.V, (PD.D.P.recourseSet x v).Nonempty :=
      (PD.D.P.relativelyCompleteRecourse_iff.1 hrc) x hx
    have hv_att : ∀ k : PD.D.κ, ∃ v ∈ PD.vertexSet k,
        PD.D.subsetWorstCaseRecourse x k = PD.D.P.recourseVal x v := fun k ↦
      PD.exists_subsetWorstCaseRecourse_attained_vertexSet hval hrc_x hdual k
    choose vStar hvStar_mem hvStar_eq using hv_att
    let vTup : ∀ k : PD.D.κ, PD.vertexSet k := fun k ↦ ⟨vStar k, hvStar_mem k⟩
    have hdual_c : PD.D.droDualConstraint x η μ ν := by
      refine ⟨hν, ?_⟩
      have hsum_le : ∑ k, PD.D.pBar k *
            Real.exp ((PD.D.subsetWorstCaseRecourse x k - μ) / ν - 1) ≤
          ∑ k, PD.D.pBar k * Real.exp ((PD.D.P.b ⬝ᵥ y k (vTup k) - μ) / ν - 1) := by
        refine Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left ?_ (PD.D.hpBar_nonneg k)
        refine Real.exp_le_exp.2 (sub_le_sub_right (div_le_div_of_nonneg_right ?_ hν.le) 1)
        rw [hvStar_eq k]
        exact sub_le_sub_right (PD.D.P.recourseVal_le_dotProduct hdual (hy_feas k (vTup k))) μ
      have hmul_le : ν * ∑ k, PD.D.pBar k *
            Real.exp ((PD.D.subsetWorstCaseRecourse x k - μ) / ν - 1) ≤
          ν * ∑ k, PD.D.pBar k * Real.exp ((PD.D.P.b ⬝ᵥ y k (vTup k) - μ) / ν - 1) :=
        mul_le_mul_of_nonneg_left hsum_le hν.le
      linarith [huniv vTup]
    rw [MultiSubsetDRO.droObjective_def]
    linarith [PD.D.droWorstCaseExpectation_le_of_droDualConstraint hρ hdual_c]
  have hupper : ∀ z ∈ S₁, ∀ ε : ℝ, 0 < ε → ∃ u ∈ S₂, u ≤ z + ε := by
    rintro _ ⟨x, hx, rfl⟩ ε hε
    have hrc_x : ∀ v ∈ PD.D.P.V, (PD.D.P.recourseSet x v).Nonempty :=
      (PD.D.P.relativelyCompleteRecourse_iff.1 hrc) x hx
    have hlt : PD.D.droWorstCaseExpectation x < PD.D.droWorstCaseExpectation x + ε := by linarith
    obtain ⟨μ, ν, hν, hdual_ineq⟩ := PD.D.exists_droDualConstraint_of_lt hρ hlt
    have hy_att : ∀ (k : PD.D.κ) (v : PD.vertexSet k),
        ∃ y_kv ∈ PD.D.P.recourseSet x v.1, PD.D.P.b ⬝ᵥ y_kv = PD.D.P.recourseVal x v.1 := by
      intro k v
      have hv_V : v.1 ∈ PD.D.P.V :=
        PD.D.hV ▸ subset_unionUncertaintySet PD.D.Vsub k (PD.vertexSet_subset k v.2)
      exact PD.D.P.exists_recourseVal_attained (hrc_x v.1 hv_V) hdual
    choose y hy_feas hy_val using hy_att
    refine ⟨PD.D.P.c ⬝ᵥ x + (PD.D.droWorstCaseExpectation x + ε),
      ⟨x, y, PD.D.droWorstCaseExpectation x + ε, μ, ν, ⟨hx, hy_feas, hν, fun vTup ↦ ?_⟩, rfl⟩, ?_⟩
    · have hsum_le : ∑ k, PD.D.pBar k * Real.exp ((PD.D.P.b ⬝ᵥ y k (vTup k) - μ) / ν - 1) ≤
          ∑ k, PD.D.pBar k * Real.exp ((PD.D.subsetWorstCaseRecourse x k - μ) / ν - 1) := by
        refine Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left ?_ (PD.D.hpBar_nonneg k)
        refine Real.exp_le_exp.2 (sub_le_sub_right (div_le_div_of_nonneg_right ?_ hν.le) 1)
        rw [hy_val k (vTup k), MultiSubsetDRO.subsetWorstCaseRecourse_def]
        exact sub_le_sub_right
          (le_csSup (PD.bddAbove_subsetRecourse hval hrc_x hdual k)
            ⟨(vTup k).1, PD.vertexSet_subset k (vTup k).2, rfl⟩) μ
      have hmul_le : ν * ∑ k, PD.D.pBar k * Real.exp ((PD.D.P.b ⬝ᵥ y k (vTup k) - μ) / ν - 1) ≤
          ν * ∑ k, PD.D.pBar k * Real.exp ((PD.D.subsetWorstCaseRecourse x k - μ) / ν - 1) :=
        mul_le_mul_of_nonneg_left hsum_le hν.le
      linarith
    · dsimp only
      rw [MultiSubsetDRO.droObjective_def]
      linarith
  by_cases hne₁ : S₁.Nonempty
  · have hne₂ : S₂.Nonempty := by
      obtain ⟨z, hz⟩ := hne₁
      obtain ⟨u, hu, _⟩ := hupper z hz 1 zero_lt_one
      exact ⟨u, hu⟩
    by_cases hbdd₁ : BddBelow S₁
    · have hbdd₂ : BddBelow S₂ := by
        obtain ⟨M, hM⟩ := hbdd₁
        refine ⟨M, fun u hu ↦ ?_⟩
        obtain ⟨z, hz, hzu⟩ := hlower u hu
        exact (hM hz).trans hzu
      refine le_antisymm ?_ ?_
      · refine le_csInf hne₂ fun u hu ↦ ?_
        obtain ⟨z, hz, hzu⟩ := hlower u hu
        exact (csInf_le hbdd₁ hz).trans hzu
      · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
        have hsub_le : sInf S₂ - ε ≤ sInf S₁ := by
          refine le_csInf hne₁ fun z hz ↦ sub_le_iff_le_add.2 ?_
          obtain ⟨u, hu, huz⟩ := hupper z hz ε hε
          exact (csInf_le hbdd₂ hu).trans huz
        linarith
    · have hnbdd₂ : ¬ BddBelow S₂ := by
        rintro ⟨M, hM⟩
        refine hbdd₁ ⟨M - 1, fun z hz ↦ ?_⟩
        obtain ⟨u, hu, huz⟩ := hupper z hz 1 zero_lt_one
        have hMu : M ≤ u := hM hu
        linarith
      rw [Real.sInf_of_not_bddBelow hbdd₁, Real.sInf_of_not_bddBelow hnbdd₂]
  · rw [Set.not_nonempty_iff_eq_empty] at hne₁
    have hemp₂ : S₂ = ∅ := by
      rw [Set.eq_empty_iff_forall_notMem]
      rintro u hu
      obtain ⟨z, hz, _⟩ := hlower u hu
      rw [hne₁] at hz
      exact hz
    rw [hne₁, hemp₂]

end PolyhedralMultiSubsetDRO

end DualAndUniversal

end Papers.arxiv_2502_11867
