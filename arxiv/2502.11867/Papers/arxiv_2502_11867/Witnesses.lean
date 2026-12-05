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

public import Papers.arxiv_2502_11867.PredictiveControl
public import Papers.arxiv_2502_11867.ConservatismDRO

/-!
# Non-Vacuity Witnesses and Errata Counterexamples

Concrete intended-domain mixed-binary multi-polytope non-vacuity witnesses for Theorem 1
(`Papers.«arxiv-2502.11867».PredictiveControl`) and Theorem 2
(`Papers.«arxiv-2502.11867».ConservatismDRO`), together with compiling counterexamples for the
two technical discrepancies documented in `README.md#formalization-notes`. All results are
proved under standard Lean axioms.

## Main declarations

- **Mixed-binary multi-polytope non-vacuity witness**:
  `sampleD`, `sampled`, `sampleVsub`, `sampleMixedBinaryRO`,
  `sampleMixedBinaryRO_firstStageFeasible`, `sampleMixedBinaryRO_relativelyCompleteRecourse`,
  `sampleMixedBinaryRO_recourseDualFeasible`, `sampleStageUncertainty`,
  `sampleStageUncertainty_isValid`, `sampleStackedRO`, `sampleStackedRO_theorem1_applicable`,
  `sampleMultiSubsetDRO`, `samplePolyhedralDRO`, `samplePolyhedralDRO_isValid`,
  `samplePolyhedralDRO_theorem2_applicable`, and `sampleMixedBinaryRO_conservatism_strict_lt`.
- **Erratum 1 (Forward vs. reverse KL divergence in `\eqref{eq:ambiguity}`)**:
  `reverseKLBall`, `forwardKL_attain_ten`, and `reverseKL_strictly_lt_ten`.
- **Erratum 2 (Strict positivity `ν > 0` and `ρ > 0` Slater condition in `\eqref{eq:20}`)**:
  `klDualObj_zero_unbounded_below` and `klDualObj_rho_zero_not_attained`.

## Source correspondence

Corresponds to `main.tex` (Section 3 Assumption 1 and Theorem 1,
Section 4 `\eqref{eq:ambiguity}` and `\eqref{eq:20}`, and Case Study 2 location-transportation
planning, lines 590–605) and `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2502_11867

open Matrix

/-! ### 1. Mixed-binary multi-polytope non-vacuity witness -/

section NonVacuityWitness

/-- Half-space constraint matrices `D_k` (`k : Fin 2`) defining bounded interval subsets in
`Fin 1 → ℝ` via `v 0 ≤ d_k 0` and `-v 0 ≤ d_k 1`. -/
@[expose] def sampleD (_k : Fin 2) : Matrix (Fin 2) (Fin 1) ℝ :=
  !![1; -1]

/-- Right-hand side vectors `d_k` (`k : Fin 2`) specifying `sampleVsub 0 = [0, 1]` and
`sampleVsub 1 = [2, 3]`. -/
@[expose] def sampled : Fin 2 → Fin 2 → ℝ
  | 0 => ![1, 0]
  | 1 => ![3, -2]

/-- Two nonempty bounded polyhedral uncertainty subsets `sampleVsub 0 = [0, 1]` and
`sampleVsub 1 = [2, 3]` in `Fin 1 → ℝ`. -/
@[expose] def sampleVsub (k : Fin 2) : Set (Fin 1 → ℝ) :=
  (sampleD k).halfspacePolyhedron (sampled k)

/-- Definitional equality for `sampleVsub`. -/
lemma sampleVsub_def (k : Fin 2) :
    sampleVsub k = (sampleD k).halfspacePolyhedron (sampled k) := rfl

/-- Membership in `sampleVsub 0` characterizes the interval `[0, 1]`. -/
@[simp, grind =]
lemma mem_sampleVsub_zero_iff {v : Fin 1 → ℝ} :
    v ∈ sampleVsub 0 ↔ 0 ≤ v 0 ∧ v 0 ≤ 1 := by
  simp only [sampleVsub, sampleD, sampled, Matrix.mem_halfspacePolyhedron_iff, Pi.le_def,
    Fin.forall_fin_two, mulVec, dotProduct, Finset.univ_unique, Fin.default_eq_zero,
    Finset.sum_singleton, of_apply, cons_val', cons_val_zero, cons_val_one, empty_val',
    cons_val_fin_one]
  constructor <;> intro h <;> constructor <;> linarith

/-- Membership in `sampleVsub 1` characterizes the interval `[2, 3]`. -/
@[simp, grind =]
lemma mem_sampleVsub_one_iff {v : Fin 1 → ℝ} :
    v ∈ sampleVsub 1 ↔ 2 ≤ v 0 ∧ v 0 ≤ 3 := by
  simp only [sampleVsub, sampleD, sampled, Matrix.mem_halfspacePolyhedron_iff, Pi.le_def,
    Fin.forall_fin_two, mulVec, dotProduct, Finset.univ_unique, Fin.default_eq_zero,
    Finset.sum_singleton, of_apply, cons_val', cons_val_zero, cons_val_one, empty_val',
    cons_val_fin_one]
  constructor <;> intro h <;> constructor <;> linarith

private lemma sampleVsub_nonempty_and_bounded (k : Fin 2) :
    (sampleVsub k).Nonempty ∧ Bornology.IsBounded (sampleVsub k) := by
  fin_cases k
  · refine ⟨⟨![0], mem_sampleVsub_zero_iff.2 ⟨by norm_num, by norm_num⟩⟩, ?_⟩
    rw [isBounded_iff_forall_norm_le]
    refine ⟨1, fun v hv ↦ ?_⟩
    obtain ⟨h0, h1⟩ := mem_sampleVsub_zero_iff.1 hv
    rw [pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    rw [Fin.eq_zero i, Real.norm_eq_abs, abs_le]
    constructor <;> linarith
  · refine ⟨⟨![2], mem_sampleVsub_one_iff.2 ⟨by norm_num, by norm_num⟩⟩, ?_⟩
    rw [isBounded_iff_forall_norm_le]
    refine ⟨3, fun v hv ↦ ?_⟩
    obtain ⟨h2, h3⟩ := mem_sampleVsub_one_iff.1 hv
    rw [pi_norm_le_iff_of_nonneg (by norm_num)]
    intro i
    rw [Fin.eq_zero i, Real.norm_eq_abs, abs_le]
    constructor <;> linarith

/-- Concrete two-stage mixed-binary linear RO problem with binary facility opening `x 0 ∈ {0, 1}`,
continuous capacity `x 1 ∈ [0, 10]` (`x 1 ≤ 10 * x 0`), nonnegative recourse `y 0 ≥ 1 + v 0 - x 1`
with penalty `b 0 = 5`, and two-polytope uncertainty set `V = [0, 1] ∪ [2, 3]`. -/
@[expose] def sampleMixedBinaryRO : TwoStageLinearRO (Fin 2) (Fin 1) (Fin 1) (Fin 3) (Fin 3) where
  c := ![4, 1]
  b := ![5]
  A := !![-10, 1; 0, -1; 0, 1]
  q := ![0, 0, 10]
  binIdx := {0}
  T := !![0, -1; 0, 0; 0, 0]
  W := !![-1; -1; 0]
  M := !![1; 0; 0]
  h := ![-1, 0, 0]
  V := unionUncertaintySet sampleVsub

/-- Characterization of first-stage feasibility for `sampleMixedBinaryRO`. -/
lemma sampleMixedBinaryRO_firstStageFeasible_iff (x : Fin 2 → ℝ) :
    sampleMixedBinaryRO.FirstStageFeasible x ↔
      x 1 ≤ 10 * x 0 ∧ 0 ≤ x 1 ∧ x 1 ≤ 10 ∧ (x 0 = 0 ∨ x 0 = 1) := by
  rw [TwoStageLinearRO.firstStageFeasible_iff]
  simp only [sampleMixedBinaryRO, Pi.le_def, mulVec, dotProduct, Fin.sum_univ_two, of_apply,
    cons_val', cons_val_zero, cons_val_one, empty_val', cons_val_fin_one, Set.mem_singleton_iff,
    forall_eq, Optimization.isBinary_iff]
  constructor
  · rintro ⟨hlin, hbin⟩
    have h0 := hlin 0
    have h1 := hlin 1
    have h2 := hlin 2
    simp at h0 h1 h2
    exact ⟨by linarith, by linarith, by linarith, hbin⟩
  · rintro ⟨h1, h2, h3, hbin⟩
    refine ⟨fun i ↦ ?_, hbin⟩
    fin_cases i <;> simp <;> linarith

/-- Both `![0, 0]` (closed facility) and `![1, 4]` (open facility with capacity `4`) are
first-stage feasible in `sampleMixedBinaryRO`. -/
theorem sampleMixedBinaryRO_firstStageFeasible :
    sampleMixedBinaryRO.FirstStageFeasible ![0, 0] ∧
      sampleMixedBinaryRO.FirstStageFeasible ![1, 4] := by
  rw [sampleMixedBinaryRO_firstStageFeasible_iff, sampleMixedBinaryRO_firstStageFeasible_iff]
  refine ⟨⟨by simp, by simp, by simp, Or.inl (by simp)⟩,
    ⟨by simp; norm_num, by simp, by simp; norm_num, Or.inr (by simp)⟩⟩

/-- Characterization of second-stage recourse feasibility in `sampleMixedBinaryRO`. -/
lemma sampleMixedBinaryRO_mem_recourseSet_iff (x : Fin 2 → ℝ) (v : Fin 1 → ℝ) (y : Fin 1 → ℝ) :
    y ∈ sampleMixedBinaryRO.recourseSet x v ↔ 1 + v 0 - x 1 ≤ y 0 ∧ 0 ≤ y 0 := by
  rw [TwoStageLinearRO.mem_recourseSet_iff_add_le]
  simp only [sampleMixedBinaryRO, Pi.le_def, Pi.add_apply, mulVec, dotProduct, Fin.sum_univ_two,
    Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, of_apply, cons_val',
    cons_val_zero, cons_val_one, empty_val', cons_val_fin_one]
  constructor
  · intro hlin
    have h0 := hlin 0
    have h1 := hlin 1
    simp at h0 h1
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨h1, h2⟩ i
    fin_cases i <;> simp <;> linarith

/-- `sampleMixedBinaryRO` satisfies relatively complete recourse across every first-stage feasible
`x` and every uncertainty realization `v ∈ sampleMixedBinaryRO.V`. -/
theorem sampleMixedBinaryRO_relativelyCompleteRecourse :
    sampleMixedBinaryRO.RelativelyCompleteRecourse := by
  rw [TwoStageLinearRO.relativelyCompleteRecourse_iff]
  intro x _ v _
  refine ⟨![max 0 (1 + v 0 - x 1)], (sampleMixedBinaryRO_mem_recourseSet_iff x v _).2 ?_⟩
  simp only [cons_val_fin_one]
  exact ⟨le_max_right _ _, le_max_left _ _⟩

/-- `sampleMixedBinaryRO` satisfies second-stage recourse dual feasibility (`Wᵀ *ᵥ lam = -b`). -/
theorem sampleMixedBinaryRO_recourseDualFeasible :
    sampleMixedBinaryRO.RecourseDualFeasible := by
  rw [TwoStageLinearRO.recourseDualFeasible_iff]
  refine ⟨![5, 0, 0], ?_, ?_⟩
  · intro i
    fin_cases i <;> simp
  · ext j
    fin_cases j
    simp [sampleMixedBinaryRO, mulVec, dotProduct, Fin.sum_univ_three]

/-- Exact closed-form evaluation of `sampleMixedBinaryRO.recourseVal x v`. -/
lemma sampleMixedBinaryRO_recourseVal_eq (x : Fin 2 → ℝ) (v : Fin 1 → ℝ) :
    sampleMixedBinaryRO.recourseVal x v = 5 * max 0 (1 + v 0 - x 1) := by
  refine le_antisymm ?_ ?_
  · have hy : ![max 0 (1 + v 0 - x 1)] ∈ sampleMixedBinaryRO.recourseSet x v := by
      rw [sampleMixedBinaryRO_mem_recourseSet_iff]
      simp only [cons_val_fin_one]
      exact ⟨le_max_right _ _, le_max_left _ _⟩
    have hle := sampleMixedBinaryRO.recourseVal_le_dotProduct
      sampleMixedBinaryRO_recourseDualFeasible hy
    simpa [sampleMixedBinaryRO, dotProduct, Finset.univ_unique, Fin.default_eq_zero] using hle
  · have hne : (sampleMixedBinaryRO.recourseSet x v).Nonempty :=
      ⟨![max 0 (1 + v 0 - x 1)], (sampleMixedBinaryRO_mem_recourseSet_iff x v _).2
        ⟨le_max_right _ _, le_max_left _ _⟩⟩
    rw [TwoStageLinearRO.recourseVal_def]
    refine le_csInf (hne.image _) ?_
    rintro _ ⟨y, hy, rfl⟩
    dsimp only
    obtain ⟨hy1, hy2⟩ := (sampleMixedBinaryRO_mem_recourseSet_iff x v y).1 hy
    have hmax : max 0 (1 + v 0 - x 1) ≤ y 0 := max_le hy2 hy1
    have hdot : sampleMixedBinaryRO.b ⬝ᵥ y = 5 * y 0 := by
      simp [sampleMixedBinaryRO, dotProduct, Finset.univ_unique, Fin.default_eq_zero]
    rw [hdot]
    linarith

/-- Two-stage (`N = 2`), two-subset (`K = 2`) polyhedral stage uncertainty data corresponding to
`sampleD` and `sampled`. -/
@[expose] def sampleStageUncertainty : PolyhedralStageUncertainty 2 2 (Fin 1) (Fin 2) where
  D := sampleD
  d := sampled

/-- Assumption 1 (`sampleStageUncertainty.IsValid`) holds jointly for `N = 2, K = 2`. -/
theorem sampleStageUncertainty_isValid : sampleStageUncertainty.IsValid := by
  rw [PolyhedralStageUncertainty.isValid_iff]
  intro k
  rw [PolyhedralStageUncertainty.subset_def]
  exact sampleVsub_nonempty_and_bounded k

/-- Horizon-stacked (`N = 2`) mixed-binary two-stage RO instance over the monolithic mixed-integer
uncertainty set `sampleStageUncertainty.miUncertaintySet`. -/
@[expose] def sampleStackedRO :
    TwoStageLinearRO (Fin 2) (Fin 1) (Fin 2 × Fin 1) (Fin 3) (Fin 3) where
  c := sampleMixedBinaryRO.c
  b := sampleMixedBinaryRO.b
  A := sampleMixedBinaryRO.A
  q := sampleMixedBinaryRO.q
  binIdx := sampleMixedBinaryRO.binIdx
  T := sampleMixedBinaryRO.T
  W := sampleMixedBinaryRO.W
  M := Matrix.of fun i p ↦ if i = 0 ∧ p.1 = 0 then 1 else 0
  h := sampleMixedBinaryRO.h
  V := sampleStageUncertainty.miUncertaintySet

private lemma sampleStackedRO_firstStageFeasible_iff (x : Fin 2 → ℝ) :
    sampleStackedRO.FirstStageFeasible x ↔ sampleMixedBinaryRO.FirstStageFeasible x := by
  rw [TwoStageLinearRO.firstStageFeasible_iff, TwoStageLinearRO.firstStageFeasible_iff]
  rfl

private lemma sampleStackedRO_recourseSet_eq (x : Fin 2 → ℝ) (v : Fin 2 × Fin 1 → ℝ) :
    sampleStackedRO.recourseSet x v = sampleMixedBinaryRO.recourseSet x (fun i ↦ v (0, i)) := by
  ext y
  rw [TwoStageLinearRO.mem_recourseSet_iff_add_le, sampleMixedBinaryRO_mem_recourseSet_iff]
  simp only [sampleStackedRO, sampleMixedBinaryRO, Pi.le_def, Pi.add_apply, mulVec, dotProduct,
    Fin.sum_univ_two, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
    Fintype.sum_prod_type, of_apply, cons_val', cons_val_zero, cons_val_one, empty_val',
    cons_val_fin_one, and_true]
  constructor
  · intro hlin
    have h0 := hlin 0
    have h1 := hlin 1
    simp at h0 h1
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨h1, h2⟩ i
    fin_cases i <;> simp <;> linarith

/-- All hypotheses of Theorem 1 (`TwoStageLinearRO.theorem1_ccg_worst_case_finite_convergence`)
hold jointly on the mixed-binary multi-polytope instance
`(sampleStackedRO, sampleStageUncertainty)`. -/
theorem sampleStackedRO_theorem1_applicable
    (seq : Fin ((sampleStageUncertainty.stackedVertexSet).ncard + 1) → (Fin 2 × Fin 1 → ℝ))
    (hseq_vert : ∀ m, seq m ∈ sampleStageUncertainty.stackedVertexSet) :
    ∃ (r : ℕ) (hr : r < (sampleStageUncertainty.stackedVertexSet).ncard + 1),
      let scenarios : Fin r → (Fin 2 × Fin 1 → ℝ) := fun j ↦ seq ⟨j.1, Nat.lt_trans j.2 hr⟩
      (seq ⟨r, hr⟩ ∈ Set.range scenarios) ∧
      ∀ {xStar : Fin 2 → ℝ} {ηStar : ℝ},
        sampleStackedRO.CCGWorstCaseMasterFeasible scenarios xStar ηStar →
        sampleStackedRO.ccgWorstCaseLB scenarios = sampleStackedRO.c ⬝ᵥ xStar + ηStar →
        sampleStackedRO.worstCaseRecourse xStar = sampleStackedRO.recourseVal xStar (seq ⟨r, hr⟩) →
        BddBelow ((fun p : (Fin 2 → ℝ) × ℝ ↦ sampleStackedRO.c ⬝ᵥ p.1 + p.2) ''
          {p | sampleStackedRO.CCGWorstCaseMasterFeasible scenarios p.1 p.2}) →
        sampleStackedRO.ccgWorstCaseLB (Fin.snoc scenarios (seq ⟨r, hr⟩)) =
          sampleStackedRO.ccgWorstCaseLB scenarios ∧
          sampleStackedRO.ccgWorstCaseLB scenarios = sampleStackedRO.roOptVal ∧
          sampleStackedRO.roOptVal = sampleStackedRO.roObjective xStar := by
  have hne_x : {x | sampleStackedRO.FirstStageFeasible x}.Nonempty :=
    ⟨![0, 0], (sampleStackedRO_firstStageFeasible_iff ![0, 0]).2
      sampleMixedBinaryRO_firstStageFeasible.1⟩
  have hrc : sampleStackedRO.RelativelyCompleteRecourse := by
    rw [TwoStageLinearRO.relativelyCompleteRecourse_iff]
    intro x hx v hv
    rw [sampleStackedRO_recourseSet_eq]
    have hx' := (sampleStackedRO_firstStageFeasible_iff x).1 hx
    have hv_st : v ∈ stackedUncertaintySet sampleStageUncertainty.subset :=
      sampleStageUncertainty.mem_miUncertaintySet_iff_mem_stacked.1 hv
    have hv0 : (fun i ↦ v (0, i)) ∈ sampleMixedBinaryRO.V := by
      change (fun i ↦ v (0, i)) ∈ unionUncertaintySet sampleVsub
      obtain ⟨k, hk⟩ := (mem_stackedUncertaintySet_iff.1 hv_st) 0
      rw [PolyhedralStageUncertainty.subset_def] at hk
      exact mem_unionUncertaintySet_iff.2 ⟨k, hk⟩
    exact (TwoStageLinearRO.relativelyCompleteRecourse_iff _).1
      sampleMixedBinaryRO_relativelyCompleteRecourse x hx' (fun i ↦ v (0, i)) hv0
  have hdual : sampleStackedRO.RecourseDualFeasible :=
    (TwoStageLinearRO.recourseDualFeasible_iff sampleStackedRO).2
      ((TwoStageLinearRO.recourseDualFeasible_iff sampleMixedBinaryRO).1
        sampleMixedBinaryRO_recourseDualFeasible)
  have hbdd_ro : BddBelow
      ((fun x ↦ sampleStackedRO.roObjective x) '' {x | sampleStackedRO.FirstStageFeasible x}) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    dsimp only
    rw [TwoStageLinearRO.roObjective_def]
    have hx' := (sampleMixedBinaryRO_firstStageFeasible_iff x).1
      ((sampleStackedRO_firstStageFeasible_iff x).1 hx)
    have hcx : 0 ≤ sampleStackedRO.c ⬝ᵥ x := by
      simp only [sampleStackedRO, sampleMixedBinaryRO, dotProduct, Fin.sum_univ_two,
        cons_val_zero, cons_val_one, cons_val_fin_one]
      rcases hx'.2.2.2 with h0 | h1 <;> linarith [hx'.2.1]
    have hv0 : (fun _ : Fin 2 × Fin 1 ↦ (0 : ℝ)) ∈ sampleStackedRO.V := by
      change (fun _ : Fin 2 × Fin 1 ↦ (0 : ℝ)) ∈ sampleStageUncertainty.miUncertaintySet
      rw [sampleStageUncertainty.mem_miUncertaintySet_iff_mem_stacked,
        mem_stackedUncertaintySet_iff]
      simp_rw [PolyhedralStageUncertainty.subset_def]
      intro t
      exact ⟨0, (mem_sampleVsub_zero_iff (v := fun _ : Fin 1 ↦ (0 : ℝ))).2 ⟨le_rfl, zero_le_one⟩⟩
    have hrec_nn : 0 ≤ sampleStackedRO.recourseVal x (fun _ ↦ 0) := by
      rw [TwoStageLinearRO.recourseVal_def, sampleStackedRO_recourseSet_eq]
      have hx_m := (sampleStackedRO_firstStageFeasible_iff x).1 hx
      have hne_r : (sampleMixedBinaryRO.recourseSet x (fun _ ↦ 0)).Nonempty :=
        (TwoStageLinearRO.relativelyCompleteRecourse_iff _).1
          sampleMixedBinaryRO_relativelyCompleteRecourse x hx_m (fun _ ↦ 0)
          (mem_unionUncertaintySet_iff.2
            ⟨0, (mem_sampleVsub_zero_iff (v := fun _ : Fin 1 ↦ (0 : ℝ))).2 ⟨le_rfl, zero_le_one⟩⟩)
      refine le_csInf (hne_r.image _) ?_
      rintro _ ⟨y, hy, rfl⟩
      dsimp only
      obtain ⟨_, hy0⟩ := (sampleMixedBinaryRO_mem_recourseSet_iff x _ y).1 hy
      simp only [sampleStackedRO, sampleMixedBinaryRO, dotProduct, Finset.univ_unique,
        Fin.default_eq_zero, Finset.sum_singleton, cons_val_fin_one]
      linarith
    have hw_nn : 0 ≤ sampleStackedRO.worstCaseRecourse x := by
      rw [TwoStageLinearRO.worstCaseRecourse_def]
      have hbdd_V := sampleStackedRO.bddAbove_recourseVal_miUncertaintySet
        sampleStageUncertainty sampleStageUncertainty_isValid rfl hx hrc hdual
      exact hrec_nn.trans (le_csSup hbdd_V ⟨fun _ ↦ 0, hv0, rfl⟩)
    linarith
  exact sampleStackedRO.theorem1_ccg_worst_case_finite_convergence sampleStageUncertainty
    sampleStageUncertainty_isValid rfl hne_x hrc hdual hbdd_ro seq hseq_vert

/-- Multi-subset KL-DRO instance on `sampleMixedBinaryRO` with nominal subset probabilities
`pBar = ![3 / 4, 1 / 4]` and KL radius `ρ = 1 / 2`. -/
@[expose] noncomputable def sampleMultiSubsetDRO :
    MultiSubsetDRO (Fin 2) (Fin 1) (Fin 1) (Fin 3) (Fin 3) where
  P := sampleMixedBinaryRO
  κ := Fin 2
  Vsub := sampleVsub
  hV := rfl
  pBar := ![3 / 4, 1 / 4]
  hpBar_nonneg := Fin.forall_fin_two.2 ⟨by norm_num, by norm_num⟩
  hpBar_sum := by simp [Fin.sum_univ_two]; norm_num
  ρ := 1 / 2

/-- Polyhedral multi-subset KL-DRO structure bundling `sampleMultiSubsetDRO` with the half-space
representations `(sampleD, sampled)` of its `K = 2` uncertainty subsets. -/
@[expose] noncomputable def samplePolyhedralDRO :
    PolyhedralMultiSubsetDRO (Fin 2) (Fin 1) (Fin 1) (Fin 3) (Fin 3) where
  D := sampleMultiSubsetDRO
  ιD := fun _ ↦ Fin 2
  Dmat := sampleD
  dvec := sampled
  hVsub := fun _ ↦ rfl

/-- Assumption 2 (`samplePolyhedralDRO.IsValid`) holds jointly for `pBar = ![3 / 4, 1 / 4]` and
`ρ = 1 / 2`. -/
theorem samplePolyhedralDRO_isValid : samplePolyhedralDRO.IsValid := by
  rw [PolyhedralMultiSubsetDRO.isValid_iff]
  intro k
  exact sampleVsub_nonempty_and_bounded k

/-- All standing hypotheses of Theorem 2 (`PolyhedralMultiSubsetDRO.droOptVal_eq_universal_sInf`)
hold jointly on `samplePolyhedralDRO`. -/
theorem samplePolyhedralDRO_theorem2_applicable :
    samplePolyhedralDRO.D.droOptVal =
      sInf {val : ℝ | ∃ (x : Fin 2 → ℝ)
        (y : ∀ k : samplePolyhedralDRO.D.κ, samplePolyhedralDRO.vertexSet k → (Fin 1 → ℝ))
        (η μ ν : ℝ), samplePolyhedralDRO.UniversalVertexFeasible x y η μ ν ∧
          samplePolyhedralDRO.D.P.c ⬝ᵥ x + η = val} :=
  samplePolyhedralDRO.droOptVal_eq_universal_sInf samplePolyhedralDRO_isValid
    (by dsimp [samplePolyhedralDRO, sampleMultiSubsetDRO]; norm_num)
    sampleMixedBinaryRO_relativelyCompleteRecourse sampleMixedBinaryRO_recourseDualFeasible

private lemma sampleMultiSubsetDRO_subsetWorstCaseRecourse_eq
    (hx : sampleMixedBinaryRO.FirstStageFeasible ![1, 2]) (k : sampleMultiSubsetDRO.κ) :
    sampleMultiSubsetDRO.subsetWorstCaseRecourse ![1, 2] k =
      if k.1 = 0 then 0 else 10 := by
  have hrc_x : ∀ v ∈ sampleMixedBinaryRO.V, (sampleMixedBinaryRO.recourseSet ![1, 2] v).Nonempty :=
    (TwoStageLinearRO.relativelyCompleteRecourse_iff _).1
      sampleMixedBinaryRO_relativelyCompleteRecourse ![1, 2] hx
  rw [MultiSubsetDRO.subsetWorstCaseRecourse_def]
  fin_cases k
  · simp only [↓reduceIte]
    change sSup ((fun v ↦ sampleMixedBinaryRO.recourseVal ![1, 2] v) '' sampleVsub 0) = 0
    have hne0 : (sampleVsub 0).Nonempty := (sampleVsub_nonempty_and_bounded 0).1
    refine le_antisymm (csSup_le (hne0.image _) ?_) ?_
    · rintro _ ⟨v, hv, rfl⟩
      dsimp only
      obtain ⟨_, hv1⟩ := mem_sampleVsub_zero_iff.1 hv
      rw [sampleMixedBinaryRO_recourseVal_eq]
      simp only [cons_val_one, cons_val_fin_one]
      have hmax : max (0 : ℝ) (1 + v 0 - 2) = 0 := max_eq_left (by linarith)
      linarith
    · have hbdd0 : BddAbove ((fun v ↦ sampleMixedBinaryRO.recourseVal ![1, 2] v) '' sampleVsub 0) :=
        samplePolyhedralDRO.bddAbove_subsetRecourse samplePolyhedralDRO_isValid
          hrc_x sampleMixedBinaryRO_recourseDualFeasible ⟨0, by norm_num⟩
      have hv0 : (![0] : Fin 1 → ℝ) ∈ sampleVsub 0 :=
        mem_sampleVsub_zero_iff.2 ⟨by simp, by simp⟩
      have hval0 : sampleMixedBinaryRO.recourseVal ![1, 2] ![0] = 0 := by
        rw [sampleMixedBinaryRO_recourseVal_eq]
        simp only [cons_val_one, cons_val_fin_one]
        have hmax : max (0 : ℝ) (1 + 0 - 2) = 0 := max_eq_left (by norm_num)
        linarith
      linarith [le_csSup hbdd0 ⟨![0], hv0, rfl⟩]
  · simp only [Nat.one_ne_zero, ↓reduceIte]
    change sSup ((fun v ↦ sampleMixedBinaryRO.recourseVal ![1, 2] v) '' sampleVsub 1) = 10
    have hne1 : (sampleVsub 1).Nonempty := (sampleVsub_nonempty_and_bounded 1).1
    refine le_antisymm (csSup_le (hne1.image _) ?_) ?_
    · rintro _ ⟨v, hv, rfl⟩
      dsimp only
      obtain ⟨_, hv3⟩ := mem_sampleVsub_one_iff.1 hv
      rw [sampleMixedBinaryRO_recourseVal_eq]
      simp only [cons_val_one, cons_val_fin_one]
      have hmax : max (0 : ℝ) (1 + v 0 - 2) ≤ 2 := max_le (by norm_num) (by linarith)
      linarith
    · have hbdd1 : BddAbove ((fun v ↦ sampleMixedBinaryRO.recourseVal ![1, 2] v) '' sampleVsub 1) :=
        samplePolyhedralDRO.bddAbove_subsetRecourse samplePolyhedralDRO_isValid
          hrc_x sampleMixedBinaryRO_recourseDualFeasible ⟨1, by norm_num⟩
      have hv3 : (![3] : Fin 1 → ℝ) ∈ sampleVsub 1 :=
        mem_sampleVsub_one_iff.2 ⟨by simp; norm_num, by simp⟩
      have hval3 : sampleMixedBinaryRO.recourseVal ![1, 2] ![3] = 10 := by
        rw [sampleMixedBinaryRO_recourseVal_eq]
        simp only [cons_val_one, cons_val_fin_one]
        have hmax : max (0 : ℝ) (1 + 3 - 2) = 1 + 3 - 2 := max_eq_right (by norm_num)
        linarith
      exact le_csSup hbdd1 ⟨![3], hv3, hval3⟩

/-- Explicit recourse evaluation and strict conservatism reduction for `x = ![1, 2]`:
`subsetWorstCaseRecourse ![1, 2] (0 : Fin 2) = 0`,
`subsetWorstCaseRecourse ![1, 2] (1 : Fin 2) = 10`,
`worstCaseRecourse ![1, 2] = 10`, and `droWorstCaseExpectation ![1, 2] < 10`. -/
theorem sampleMixedBinaryRO_conservatism_strict_lt :
    sampleMixedBinaryRO.FirstStageFeasible ![1, 2] ∧
      sampleMultiSubsetDRO.subsetWorstCaseRecourse ![1, 2] (0 : Fin 2) = 0 ∧
      sampleMultiSubsetDRO.subsetWorstCaseRecourse ![1, 2] (1 : Fin 2) = 10 ∧
      sampleMixedBinaryRO.worstCaseRecourse ![1, 2] = 10 ∧
      sampleMultiSubsetDRO.droWorstCaseExpectation ![1, 2] < 10 := by
  have hx : sampleMixedBinaryRO.FirstStageFeasible ![1, 2] := by
    rw [sampleMixedBinaryRO_firstStageFeasible_iff]
    exact ⟨by simp; norm_num, by simp, by simp; norm_num, Or.inr (by simp)⟩
  have hrc_x : ∀ v ∈ sampleMixedBinaryRO.V, (sampleMixedBinaryRO.recourseSet ![1, 2] v).Nonempty :=
    (TwoStageLinearRO.relativelyCompleteRecourse_iff _).1
      sampleMixedBinaryRO_relativelyCompleteRecourse ![1, 2] hx
  have hsub_all := sampleMultiSubsetDRO_subsetWorstCaseRecourse_eq hx
  have hsub0 : sampleMultiSubsetDRO.subsetWorstCaseRecourse ![1, 2] (0 : Fin 2) = 0 := by
    simpa using hsub_all ⟨0, by norm_num⟩
  have hsub1 : sampleMultiSubsetDRO.subsetWorstCaseRecourse ![1, 2] (1 : Fin 2) = 10 := by
    simpa using hsub_all ⟨1, by norm_num⟩
  have hwc : sampleMixedBinaryRO.worstCaseRecourse ![1, 2] = 10 := by
    have hsup := sampleMultiSubsetDRO.worstCaseRecourse_eq_sup' (x := ![1, 2])
      (fun k ↦ (sampleVsub_nonempty_and_bounded k).1)
      (fun k ↦ samplePolyhedralDRO.bddAbove_subsetRecourse samplePolyhedralDRO_isValid
        hrc_x sampleMixedBinaryRO_recourseDualFeasible k)
    change sampleMultiSubsetDRO.P.worstCaseRecourse ![1, 2] = 10
    rw [hsup]
    refine le_antisymm ?_ ?_
    · rw [Finset.sup'_le_iff]
      intro k _
      rw [hsub_all k]
      split_ifs <;> norm_num
    · calc (10 : ℝ) = sampleMultiSubsetDRO.subsetWorstCaseRecourse ![1, 2] ⟨1, by norm_num⟩ :=
            hsub1.symm
        _ ≤ Finset.univ.sup' Finset.univ_nonempty
              (fun k ↦ sampleMultiSubsetDRO.subsetWorstCaseRecourse ![1, 2] k) :=
            Finset.le_sup' (fun k ↦ sampleMultiSubsetDRO.subsetWorstCaseRecourse ![1, 2] k)
              (Finset.mem_univ ⟨1, by norm_num⟩)
  have hlt : sampleMultiSubsetDRO.droWorstCaseExpectation ![1, 2] < 10 := by
    rw [← hwc]
    refine sampleMultiSubsetDRO.droWorstCaseExpectation_lt_worstCaseRecourse_of_lt_maxRadius
      (by dsimp [sampleMultiSubsetDRO]; norm_num)
      (fun k ↦ (sampleVsub_nonempty_and_bounded k).1)
      (fun k ↦ samplePolyhedralDRO.bddAbove_subsetRecourse samplePolyhedralDRO_isValid
        hrc_x sampleMixedBinaryRO_recourseDualFeasible k) ?_
    change sampleMultiSubsetDRO.ρ <
      -Real.log (∑ k with sampleMultiSubsetDRO.subsetWorstCaseRecourse ![1, 2] k =
        sampleMixedBinaryRO.worstCaseRecourse ![1, 2], sampleMultiSubsetDRO.pBar k)
    have hsum_eq :
        (∑ k with sampleMultiSubsetDRO.subsetWorstCaseRecourse ![1, 2] k =
          sampleMixedBinaryRO.worstCaseRecourse ![1, 2], sampleMultiSubsetDRO.pBar k) = 1 / 4 := by
      rw [Finset.sum_filter]
      have hsum2 : (∑ a : Fin 2,
          if sampleMultiSubsetDRO.subsetWorstCaseRecourse ![1, 2] a =
              sampleMixedBinaryRO.worstCaseRecourse ![1, 2] then
            sampleMultiSubsetDRO.pBar a
          else 0) = 1 / 4 := by
        rw [Fin.sum_univ_two, hsub0, hsub1, hwc]
        simp [sampleMultiSubsetDRO]
      exact hsum2
    rw [hsum_eq]
    have hexp_le : Real.exp (1 / 2 : ℝ) ≤ 2 := by
      have h1 : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by
        linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]
      rw [Real.exp_neg] at h1
      have hpos : 0 < Real.exp (1 / 2 : ℝ) := Real.exp_pos _
      have hmul := mul_le_mul_of_nonneg_left h1 hpos.le
      rw [mul_inv_cancel₀ hpos.ne'] at hmul
      linarith
    have hexp_lt : Real.exp (1 / 2 : ℝ) < (1 / 4 : ℝ)⁻¹ := by linarith
    have hlog_lt : (1 / 2 : ℝ) < Real.log ((1 / 4 : ℝ)⁻¹) := by
      rw [← Real.log_exp (1 / 2 : ℝ)]
      exact Real.log_lt_log (Real.exp_pos _) hexp_lt
    rw [Real.log_inv] at hlog_lt
    simpa [sampleMultiSubsetDRO] using hlog_lt
  exact ⟨hx, hsub0, hsub1, hwc, hlt⟩

end NonVacuityWitness

/-! ### 2. Compiling errata counterexamples (`README.md#formalization-notes`) -/

section ErrataCounterexamples

/-- Discrete reverse Kullback–Leibler ambiguity ball of radius `ρ` around `pBar : κ → ℝ`,
corresponding to the literal expression `KL(\bar{\mathbf{p}}, \mathbf{p}) \le \rho` written in
`\eqref{eq:ambiguity}` (`main.tex`, lines 451–453). -/
@[expose] def reverseKLBall {κ : Type*} [Fintype κ] (pBar : κ → ℝ) (ρ : ℝ) : Set (κ → ℝ) :=
  {p | ((∀ k, 0 ≤ p k) ∧ ∑ k, p k = 1) ∧ (∀ k, p k = 0 → pBar k = 0) ∧
    InformationTheory.discreteKLDiv pBar p ≤ ρ}

/-- Definitional unfolding of `reverseKLBall`. -/
lemma reverseKLBall_def {κ : Type*} [Fintype κ] (pBar : κ → ℝ) (ρ : ℝ) :
    reverseKLBall pBar ρ =
      {p | ((∀ k, 0 ≤ p k) ∧ ∑ k, p k = 1) ∧ (∀ k, p k = 0 → pBar k = 0) ∧
        InformationTheory.discreteKLDiv pBar p ≤ ρ} := rfl

/-- Membership characterization for `reverseKLBall`. -/
@[simp, grind =]
lemma mem_reverseKLBall_iff {κ : Type*} [Fintype κ] {p pBar : κ → ℝ} {ρ : ℝ} :
    p ∈ reverseKLBall pBar ρ ↔
      ((∀ k, 0 ≤ p k) ∧ ∑ k, p k = 1) ∧ (∀ k, p k = 0 → pBar k = 0) ∧
        InformationTheory.discreteKLDiv pBar p ≤ ρ :=
  Iff.rfl

private lemma uniformFin2_mem_simplex :
    (∀ k : Fin 2, 0 ≤ (![1 / 2, 1 / 2] : Fin 2 → ℝ) k) ∧
      ∑ k : Fin 2, (![1 / 2, 1 / 2] : Fin 2 → ℝ) k = 1 :=
  ⟨Fin.forall_fin_two.2 ⟨by norm_num, by norm_num⟩, by simp [Fin.sum_univ_two]; norm_num⟩

/-- **Erratum 1 (Forward KL attainment)**: on `κ = Fin 2`, `pBar = ![1 / 2, 1 / 2]`,
`ρ = Real.log 2`, and `c = ![10, 0]`, the point mass `Pi.single 0 1` lies in the forward KL ball
`Optimization.discreteKLBall pBar (Real.log 2)` and attains both the primal worst-case expectation
`10` and the Lagrangian dual infimum `10`. -/
theorem forwardKL_attain_ten :
    (Pi.single 0 1 : Fin 2 → ℝ) ∈
        Optimization.discreteKLBall (![1 / 2, 1 / 2] : Fin 2 → ℝ) (Real.log 2) ∧
      ∑ k : Fin 2, (Pi.single 0 1 : Fin 2 → ℝ) k * (![10, 0] : Fin 2 → ℝ) k = 10 ∧
      sInf {val | ∃ (μ ν : ℝ), 0 < ν ∧
        Optimization.klDualObj (![1 / 2, 1 / 2] : Fin 2 → ℝ) (Real.log 2)
          (![10, 0] : Fin 2 → ℝ) μ ν = val} = 10 := by
  let pBar : Fin 2 → ℝ := ![1 / 2, 1 / 2]
  let c : Fin 2 → ℝ := ![10, 0]
  have hρ : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hsingle : (Pi.single 0 1 : Fin 2 → ℝ) ∈ Optimization.discreteKLBall pBar (Real.log 2) := by
    rw [Optimization.single_mem_discreteKLBall_iff uniformFin2_mem_simplex hρ 0]
    refine ⟨by norm_num, ?_⟩
    have hp0 : (![1 / 2, 1 / 2] : Fin 2 → ℝ) 0 = 1 / 2 := rfl
    have hinv : ((1 / 2 : ℝ))⁻¹ = 2 := by norm_num
    rw [hp0, ← Real.log_inv, hinv]
  have heval : ∑ k : Fin 2, (Pi.single 0 1 : Fin 2 → ℝ) k * c k = 10 := by
    simp [c, Fin.sum_univ_two]
  have hsInf : sInf {val | ∃ (μ ν : ℝ), 0 < ν ∧
      Optimization.klDualObj pBar (Real.log 2) c μ ν = val} = 10 := by
    rw [← Optimization.klDualObj_sInf_eq_sSup uniformFin2_mem_simplex hρ c]
    have hbdd : BddAbove ((fun p ↦ ∑ k : Fin 2, p k * c k) ''
        Optimization.discreteKLBall pBar (Real.log 2)) :=
      ((Optimization.isCompact_discreteKLBall pBar (Real.log 2)).image (by continuity)).bddAbove
    refine le_antisymm (csSup_le ((Optimization.nonempty_discreteKLBall
      uniformFin2_mem_simplex hρ).image _) ?_) ?_
    · rintro _ ⟨p, hp, rfl⟩
      dsimp only
      have hp0 := hp.1.1 0
      have hp1 := hp.1.1 1
      have hpsum : p 0 + p 1 = 1 := by simpa [Fin.sum_univ_two] using hp.1.2
      simp only [c, Fin.sum_univ_two, cons_val_zero, cons_val_one, cons_val_fin_one]
      linarith
    · rw [← heval]
      exact le_csSup hbdd ⟨Pi.single 0 1, hsingle, rfl⟩
  exact ⟨hsingle, heval, hsInf⟩

/-- **Erratum 1 (Reverse KL counterexample)**: under the reverse KL divergence
`KL(\bar{\mathbf{p}}, \mathbf{p}) \le \log 2` written literally in `\eqref{eq:ambiguity}`
(`main.tex:451–453`), every `p ∈ reverseKLBall ![1 / 2, 1 / 2] (Real.log 2)` satisfies
`p 0 ≤ (2 + Real.sqrt 3) / 4` and has expected cost strictly below `10`, falsifying dual equality
with `\eqref{eq:20}` (`10`). -/
theorem reverseKL_strictly_lt_ten (p : Fin 2 → ℝ)
    (hp : p ∈ reverseKLBall (![1 / 2, 1 / 2] : Fin 2 → ℝ) (Real.log 2)) :
    p 0 ≤ (2 + Real.sqrt 3) / 4 ∧
      ∑ k : Fin 2, p k * (![10, 0] : Fin 2 → ℝ) k ≤ 10 * ((2 + Real.sqrt 3) / 4) ∧
      10 * ((2 + Real.sqrt 3) / 4) < 10 := by
  obtain ⟨⟨hp_nn, hp_sum⟩, hp_supp, hkl⟩ := mem_reverseKLBall_iff.1 hp
  have hp0_ne : p 0 ≠ 0 := fun h0 ↦ by
    have h := hp_supp 0 h0
    norm_num at h
  have hp1_ne : p 1 ≠ 0 := fun h1 ↦ by
    have h := hp_supp 1 h1
    norm_num at h
  have hp0_pos : 0 < p 0 := lt_of_le_of_ne (hp_nn 0) (Ne.symm hp0_ne)
  have hp1_pos : 0 < p 1 := lt_of_le_of_ne (hp_nn 1) (Ne.symm hp1_ne)
  have hpsum : p 0 + p 1 = 1 := by simpa [Fin.sum_univ_two] using hp_sum
  rw [InformationTheory.discreteKLDiv_eq_sum, Fin.sum_univ_two] at hkl
  simp only [cons_val_zero, cons_val_one, cons_val_fin_one] at hkl
  have ha_pos : 0 < (1 / 2 : ℝ) / p 0 := div_pos (by norm_num) hp0_pos
  have hb_pos : 0 < (1 / 2 : ℝ) / p 1 := div_pos (by norm_num) hp1_pos
  have hprod_pos : 0 < 4 * p 0 * p 1 := by positivity
  have hlog_comb : Real.log ((1 / 2 : ℝ) / p 0) + Real.log ((1 / 2 : ℝ) / p 1) =
      -Real.log (4 * p 0 * p 1) := by
    rw [← Real.log_mul ha_pos.ne' hb_pos.ne']
    have hmul_eq : ((1 / 2 : ℝ) / p 0) * ((1 / 2 : ℝ) / p 1) = (4 * p 0 * p 1)⁻¹ := by
      field_simp [hp0_pos.ne', hp1_pos.ne']
      ring
    rw [hmul_eq, Real.log_inv]
  have hlog_ge : Real.log (1 / 4 : ℝ) ≤ Real.log (4 * p 0 * p 1) := by
    have hlog4 : Real.log (1 / 4 : ℝ) = -(2 * Real.log 2) := by
      have hinv : (1 / 4 : ℝ) = ((2 : ℝ) ^ (2 : ℕ))⁻¹ := by norm_num
      rw [hinv, Real.log_inv, Real.log_pow]
      norm_num
    linarith
  have hprod_ge : 1 / 4 ≤ 4 * p 0 * p 1 :=
    (Real.log_le_log_iff (by norm_num) hprod_pos).1 hlog_ge
  have hquad : (4 * p 0 - 2) ^ 2 ≤ 3 := by
    have hp1_eq : p 1 = 1 - p 0 := by linarith
    rw [hp1_eq] at hprod_ge
    nlinarith
  have hp0_le : p 0 ≤ (2 + Real.sqrt 3) / 4 := by
    have hsqrt_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hsqrt_nn : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
    have hlin : 4 * p 0 - 2 ≤ Real.sqrt 3 := by nlinarith
    linarith
  have heval_le : ∑ k : Fin 2, p k * (![10, 0] : Fin 2 → ℝ) k ≤ 10 * ((2 + Real.sqrt 3) / 4) := by
    simp only [Fin.sum_univ_two, cons_val_zero, cons_val_one, cons_val_fin_one]
    linarith
  have hstrict : 10 * ((2 + Real.sqrt 3) / 4) < 10 := by
    have hsqrt_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hsqrt_nn : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
    nlinarith
  exact ⟨hp0_le, heval_le, hstrict⟩

/-- **Erratum 2 (Unboundedness below at `ν = 0`)**: without the recession support condition
`∀ k, 0 < pBar k → c k ≤ μ`, evaluating `Optimization.klDualObj` at `ν = 0` collapses to `μ` and
is unbounded below as `μ → -∞`. -/
theorem klDualObj_zero_unbounded_below {κ : Type*} [Fintype κ]
    (pBar : κ → ℝ) (ρ : ℝ) (c : κ → ℝ) :
    (∀ μ : ℝ, Optimization.klDualObj pBar ρ c μ 0 = μ) ∧
      ∀ B : ℝ, ∃ μ : ℝ, Optimization.klDualObj pBar ρ c μ 0 < B := by
  have heq : ∀ μ : ℝ, Optimization.klDualObj pBar ρ c μ 0 = μ := fun μ ↦ by
    simp [Optimization.klDualObj_def]
  exact ⟨heq, fun B ↦ ⟨B - 1, by rw [heq]; linarith⟩⟩

private lemma add_one_lt_exp_of_ne_zero {z : ℝ} (hz : z ≠ 0) : z + 1 < Real.exp z := by
  by_cases hle : z ≤ -1
  · linarith [Real.exp_pos z]
  · have h1 : z / 2 + 1 ≤ Real.exp (z / 2) := Real.add_one_le_exp (z / 2)
    have hnonneg : 0 ≤ z / 2 + 1 := by linarith
    have hsq : (z / 2 + 1) ^ 2 ≤ Real.exp z := by
      calc (z / 2 + 1) ^ 2 ≤ (Real.exp (z / 2)) ^ 2 := pow_le_pow_left₀ hnonneg h1 2
        _ = Real.exp z := by rw [← Real.exp_nat_mul]; ring_nf
    have hz_sq : 0 < z ^ 2 := sq_pos_of_ne_zero hz
    linarith [show (z / 2 + 1) ^ 2 = z + 1 + z ^ 2 / 4 by ring]

/-- **Erratum 2 (Non-attainment at `ν > 0` when `ρ = 0`)**: for `κ = Fin 2`,
`pBar = ![1 / 2, 1 / 2]`, `ρ = 0`, and `c = ![10, 0]`, the primal worst-case expectation over
`Optimization.discreteKLBall pBar 0` equals `5`, while `5 < Optimization.klDualObj pBar 0 c μ ν`
strictly for every `μ : ℝ` and `0 < ν` (requiring `ρ > 0` for finite dual attainment at `ν > 0`). -/
theorem klDualObj_rho_zero_not_attained :
    sSup ((fun p ↦ ∑ k : Fin 2, p k * (![10, 0] : Fin 2 → ℝ) k) ''
        Optimization.discreteKLBall (![1 / 2, 1 / 2] : Fin 2 → ℝ) 0) = 5 ∧
      ∀ (μ ν : ℝ), 0 < ν →
        5 < Optimization.klDualObj (![1 / 2, 1 / 2] : Fin 2 → ℝ) 0
          (![10, 0] : Fin 2 → ℝ) μ ν := by
  let pBar : Fin 2 → ℝ := ![1 / 2, 1 / 2]
  let c : Fin 2 → ℝ := ![10, 0]
  have hball_eq : Optimization.discreteKLBall pBar 0 = {pBar} := by
    ext p
    simp only [Set.mem_singleton_iff]
    refine ⟨fun hp ↦ ?_, fun h ↦ ?_⟩
    · have hp0 := hp.1.1 0
      have hp1 := hp.1.1 1
      have hpsum : p 0 + p 1 = 1 := by simpa [Fin.sum_univ_two] using hp.1.2
      have hkl := hp.2.2
      rw [InformationTheory.discreteKLDiv_eq_sum, Fin.sum_univ_two] at hkl
      simp only [pBar, cons_val_zero, cons_val_one, cons_val_fin_one] at hkl
      have hterm_ge : ∀ u : ℝ, 0 ≤ u → u - 1 / 2 ≤ u * Real.log (u / (1 / 2 : ℝ)) := by
        intro u hu
        rcases eq_or_lt_of_le hu with rfl | hu_pos
        · norm_num
        · have hlog := Real.log_le_sub_one_of_pos (div_pos (by norm_num : (0 : ℝ) < 1 / 2) hu_pos)
          have hinv : (1 / 2 / u)⁻¹ = u / (1 / 2) := by field_simp [hu_pos.ne']
          rw [← inv_inv (1 / 2 / u), Real.log_inv, hinv] at hlog
          have hmul := mul_le_mul_of_nonneg_left (by linarith : -Real.log (u / (1 / 2)) ≤
            (u / (1 / 2))⁻¹ - 1) hu_pos.le
          have hrhs : u * ((u / (1 / 2))⁻¹ - 1) = 1 / 2 - u := by field_simp [hu_pos.ne']
          linarith
      have hp0_eq : p 0 = 1 / 2 := by
        by_contra hne0
        rcases lt_or_gt_of_ne hne0 with hlt0 | hgt0
        · have hgt1 : 1 / 2 < p 1 := by linarith
          have hp1_pos : 0 < p 1 := by linarith
          have hlog1 := Real.log_lt_sub_one_of_pos (div_pos (by norm_num : (0 : ℝ) < 1 / 2) hp1_pos)
            (by rw [ne_eq, div_eq_one_iff_eq hp1_pos.ne']; linarith)
          have hinv1 : (1 / 2 / p 1)⁻¹ = p 1 / (1 / 2) := by field_simp [hp1_pos.ne']
          rw [← inv_inv (1 / 2 / p 1), Real.log_inv, hinv1] at hlog1
          have hmul1 := mul_lt_mul_of_pos_left (by linarith : -Real.log (p 1 / (1 / 2)) <
            (p 1 / (1 / 2))⁻¹ - 1) hp1_pos
          have hrhs1 : p 1 * ((p 1 / (1 / 2))⁻¹ - 1) = 1 / 2 - p 1 := by field_simp [hp1_pos.ne']
          have ht0 := hterm_ge (p 0) hp0
          linarith
        · have hp0_pos : 0 < p 0 := by linarith
          have hlog0 := Real.log_lt_sub_one_of_pos (div_pos (by norm_num : (0 : ℝ) < 1 / 2) hp0_pos)
            (by rw [ne_eq, div_eq_one_iff_eq hp0_pos.ne']; linarith)
          have hinv0 : (1 / 2 / p 0)⁻¹ = p 0 / (1 / 2) := by field_simp [hp0_pos.ne']
          rw [← inv_inv (1 / 2 / p 0), Real.log_inv, hinv0] at hlog0
          have hmul0 := mul_lt_mul_of_pos_left (by linarith : -Real.log (p 0 / (1 / 2)) <
            (p 0 / (1 / 2))⁻¹ - 1) hp0_pos
          have hrhs0 : p 0 * ((p 0 / (1 / 2))⁻¹ - 1) = 1 / 2 - p 0 := by field_simp [hp0_pos.ne']
          have ht1 := hterm_ge (p 1) hp1
          linarith
      ext i
      fin_cases i
      · exact hp0_eq
      · change p 1 = 1 / 2
        linarith
    · rw [h]
      exact Optimization.self_mem_discreteKLBall uniformFin2_mem_simplex le_rfl
  have hsSup : sSup ((fun p ↦ ∑ k : Fin 2, p k * c k) ''
      Optimization.discreteKLBall pBar 0) = 5 := by
    rw [hball_eq, Set.image_singleton, csSup_singleton]
    simp [pBar, c, Fin.sum_univ_two]
    norm_num
  refine ⟨hsSup, fun μ ν hν ↦ ?_⟩
  rw [Optimization.klDualObj_of_pos pBar 0 c μ hν]
  simp only [pBar, c, Fin.sum_univ_two, zero_mul, add_zero, cons_val_zero, cons_val_one,
    cons_val_fin_one]
  set z₁ : ℝ := (10 - μ) / ν - 1
  set z₂ : ℝ := (0 - μ) / ν - 1
  have hne_or : z₁ ≠ 0 ∨ z₂ ≠ 0 := by
    by_contra hboth
    push Not at hboth
    have hdiff : z₁ - z₂ = 10 / ν := by
      simp only [z₁, z₂]
      field_simp [hν.ne']
      ring
    have hpos : 0 < 10 / ν := div_pos (by norm_num) hν
    linarith [hboth.1, hboth.2]
  have hstrict_sum : z₁ + 1 + (z₂ + 1) < Real.exp z₁ + Real.exp z₂ := by
    rcases hne_or with hz₁ | hz₂
    · linarith [add_one_lt_exp_of_ne_zero hz₁, Real.add_one_le_exp z₂]
    · linarith [Real.add_one_le_exp z₁, add_one_lt_exp_of_ne_zero hz₂]
  have hlin_sum : z₁ + 1 + (z₂ + 1) = (10 - 2 * μ) / ν := by
    simp only [z₁, z₂]
    field_simp [hν.ne']
    ring
  rw [hlin_sum] at hstrict_sum
  have hmul := mul_lt_mul_of_pos_left hstrict_sum (half_pos hν)
  have hlhs : ν / 2 * ((10 - 2 * μ) / ν) = 5 - μ := by
    field_simp [hν.ne']
    ring
  linarith

end ErrataCounterexamples

end Papers.arxiv_2502_11867
