module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kevin-Martin Aigner, Sebastian Denzler,
   Frauke Liers, Sebastian Pokutta, Kartikey Sharma, "Scenario Reduction for Distributionally
   Robust Optimization", arXiv:2503.11484, https://arxiv.org/abs/2503.11484. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Basic
public import Papers.arxiv_2503_11484.Defs
import Mathlib.Topology.Order.Compact

/-!
# Optimal Representative Scenarios, Scaling Invariance, and Cluster Geometry

This module formalizes Section 3.1 and Appendix A of Kevin-Martin Aigner, Sebastian Denzler,
Frauke Liers, Sebastian Pokutta, and Kartikey Sharma, *Scenario Reduction for Distributionally
Robust Optimization* (`arXiv:2503.11484`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2503_11484.scenLower`, `Papers.arxiv_2503_11484.scenUpper`,
  `Papers.arxiv_2503_11484.IsBoundedPosScenarioSet`, `Papers.arxiv_2503_11484.clusterAlpha`,
  `Papers.arxiv_2503_11484.clusterBeta`, `Papers.arxiv_2503_11484.clusterRatio`,
  `Papers.arxiv_2503_11484.optSingleRatio`.
- `Papers.arxiv_2503_11484.optSingleRatio_le_mul_of_bounds`,
  `Papers.arxiv_2503_11484.clusterRatio_scenLower_eq_optSingleRatio`,
  `Papers.arxiv_2503_11484.isLeast_single_scenario_ratio`,
  `Papers.arxiv_2503_11484.clusterRatio_convex_comb_eq_optSingleRatio`,
  `Papers.arxiv_2503_11484.exists_affine_line_gt_optSingleRatio`.
- `Papers.arxiv_2503_11484.scaleVec`, `Papers.arxiv_2503_11484.scaleScenarioSet`,
  `Papers.arxiv_2503_11484.argmaxSet`,
  `Papers.arxiv_2503_11484.clusterRatio_eq_optSingleRatio_iff_argmax_inter_nonempty`,
  `Papers.arxiv_2503_11484.exists_optimal_representative_argmaxSet_ne`,
  `Papers.arxiv_2503_11484.convex_optimalRepresentatives`,
  `Papers.arxiv_2503_11484.fin2_normalized_optimal_iff_between_lines`,
  `Papers.arxiv_2503_11484.fin2_equal_ratios_optimal_iff_diagonal`.

## Source correspondence

- `3_Partitioning.tex`: `\label{lem:single_scenario}`, lines 98–109 Eq. (3)–(4).
- `8_Appendix.tex`: `\label{lemma:scaling_intervals}` and Remark 2,
  `\label{App:representatives}`.

## Formalization Notes

1. `\label{coro:diagonale}` (`3_Partitioning.tex:76–78`, `8_Appendix.tex:70–118`): optimality holds
   on the segment $\lambda \in [0, 1]$ (`clusterRatio_convex_comb_eq_optSingleRatio`); strictly
   positive points on the affine line outside $[0, 1]$ can exceed `optSingleRatio`
   (`exists_affine_line_gt_optSingleRatio` on $[1, 3] \times [1, 2]$ at $\lambda = 6/5$ and $-1$).
2. `\label{App:representatives}` Part (1) (`8_Appendix.tex:248`): optimality under ties holds iff
   the two $\arg\max$ sets intersect (`clusterRatio_eq_optSingleRatio_iff_argmax_inter_nonempty`);
   set equality fails at $\tilde{s} = (1, 1) \in [1, 3] \times [1, 2]$
   (`exists_optimal_representative_argmaxSet_ne`).
-/

@[expose] public section

open Set
open scoped BigOperators Matrix

namespace Papers.arxiv_2503_11484

/-! ### 1. Cluster Coordinate Bounds -/

section CoordinateBounds

variable {m : Type*}

/-- Componentwise lower bound $\underline{s}_i = \inf_{s \in \mathcal{S}} s_i$ of `S`. -/
noncomputable def scenLower (S : Set (m → ℝ)) : m → ℝ := fun i ↦ sInf ((fun s ↦ s i) '' S)

lemma scenLower_def (S : Set (m → ℝ)) : scenLower S = fun i ↦ sInf ((fun s ↦ s i) '' S) := rfl

@[simp, grind =]
lemma scenLower_apply (S : Set (m → ℝ)) (i : m) : scenLower S i = sInf ((fun s ↦ s i) '' S) := rfl

/-- Componentwise upper bound $\overline{s}_i = \sup_{s \in \mathcal{S}} s_i$ of `S`. -/
noncomputable def scenUpper (S : Set (m → ℝ)) : m → ℝ := fun i ↦ sSup ((fun s ↦ s i) '' S)

lemma scenUpper_def (S : Set (m → ℝ)) : scenUpper S = fun i ↦ sSup ((fun s ↦ s i) '' S) := rfl

@[simp, grind =]
lemma scenUpper_apply (S : Set (m → ℝ)) (i : m) : scenUpper S i = sSup ((fun s ↦ s i) '' S) := rfl

/-- Regularity predicate stating that `S` is nonempty, bounded above, and has strictly positive
coordinatewise infima `0 < scenLower S i`. -/
def IsBoundedPosScenarioSet (S : Set (m → ℝ)) : Prop :=
  S.Nonempty ∧ BddAbove S ∧ ∀ i, 0 < scenLower S i

lemma isBoundedPosScenarioSet_def (S : Set (m → ℝ)) :
    IsBoundedPosScenarioSet S = (S.Nonempty ∧ BddAbove S ∧ ∀ i, 0 < scenLower S i) := rfl

@[simp, grind =]
lemma isBoundedPosScenarioSet_iff {S : Set (m → ℝ)} :
    IsBoundedPosScenarioSet S ↔ S.Nonempty ∧ BddAbove S ∧ ∀ i, 0 < scenLower S i := Iff.rfl

/-- Strict positivity of `scenLower S i` under `IsBoundedPosScenarioSet`. -/
theorem IsBoundedPosScenarioSet.scenLower_pos {S : Set (m → ℝ)}
    (hS : IsBoundedPosScenarioSet S) (i : m) : 0 < scenLower S i := hS.2.2 i

/-- The lower-bound vector `scenLower S` is coordinatewise strictly positive. -/
theorem IsBoundedPosScenarioSet.isStrictlyPosVec_scenLower {S : Set (m → ℝ)}
    (hS : IsBoundedPosScenarioSet S) : IsStrictlyPosVec (scenLower S) := hS.2.2

lemma IsBoundedPosScenarioSet.bddBelow_proj {S : Set (m → ℝ)}
    (hS : IsBoundedPosScenarioSet S) (i : m) : BddBelow ((fun s ↦ s i) '' S) := by
  by_contra hnb; have hzero : scenLower S i = 0 := Real.sInf_of_not_bddBelow hnb
  linarith [hS.scenLower_pos i]

lemma IsBoundedPosScenarioSet.bddAbove_proj {S : Set (m → ℝ)}
    (hS : IsBoundedPosScenarioSet S) (i : m) : BddAbove ((fun s ↦ s i) '' S) := by
  rcases hS.2.1 with ⟨M, hM⟩; exact ⟨M i, by rintro _ ⟨s, hs, rfl⟩; exact hM hs i⟩

/-- Every `s ∈ S` satisfies `scenLower S ≤ s`. -/
theorem IsBoundedPosScenarioSet.scenLower_le {S : Set (m → ℝ)}
    (hS : IsBoundedPosScenarioSet S) {s : m → ℝ} (hs : s ∈ S) : scenLower S ≤ s :=
  fun i ↦ csInf_le (hS.bddBelow_proj i) ⟨s, hs, rfl⟩

/-- Every `s ∈ S` satisfies `s ≤ scenUpper S`. -/
theorem IsBoundedPosScenarioSet.le_scenUpper {S : Set (m → ℝ)}
    (hS : IsBoundedPosScenarioSet S) {s : m → ℝ} (hs : s ∈ S) : s ≤ scenUpper S :=
  fun i ↦ le_csSup (hS.bddAbove_proj i) ⟨s, hs, rfl⟩

/-- Every `IsBoundedPosScenarioSet` consists of strictly positive scenarios. -/
theorem IsBoundedPosScenarioSet.isStrictlyPosScenarioSet {S : Set (m → ℝ)}
    (hS : IsBoundedPosScenarioSet S) : IsStrictlyPosScenarioSet S :=
  fun _ hs i ↦ (hS.scenLower_pos i).trans_le (hS.scenLower_le hs i)

/-- Under `IsBoundedPosScenarioSet`, `scenLower S ≤ scenUpper S` holds componentwise. -/
theorem IsBoundedPosScenarioSet.scenLower_le_scenUpper {S : Set (m → ℝ)}
    (hS : IsBoundedPosScenarioSet S) : scenLower S ≤ scenUpper S :=
  let ⟨_, hs₀⟩ := hS.1; (hS.scenLower_le hs₀).trans (hS.le_scenUpper hs₀)

/-- Strict positivity of `scenUpper S i` under `IsBoundedPosScenarioSet`. -/
theorem IsBoundedPosScenarioSet.scenUpper_pos {S : Set (m → ℝ)}
    (hS : IsBoundedPosScenarioSet S) (i : m) : 0 < scenUpper S i :=
  (hS.scenLower_pos i).trans_le (hS.scenLower_le_scenUpper i)

/-- Every nonempty compact strictly positive scenario set satisfies `IsBoundedPosScenarioSet`. -/
theorem isBoundedPosScenarioSet_of_isCompact {S : Set (m → ℝ)}
    (hS_ne : S.Nonempty) (hS_comp : IsCompact S) (hS_pos : IsStrictlyPosScenarioSet S) :
    IsBoundedPosScenarioSet S := by
  refine ⟨hS_ne, ?_, fun i ↦ ?_⟩
  · choose M hM using fun i : m ↦ (hS_comp.image (continuous_apply i)).bddAbove
    exact ⟨M, fun s hs i ↦ hM i ⟨s, hs, rfl⟩⟩
  · obtain ⟨_, ⟨s₀, hs₀, rfl⟩, hx_le⟩ :=
      (hS_comp.image (continuous_apply i)).exists_isLeast (hS_ne.image _)
    have hisLeast : IsLeast ((fun s : m → ℝ ↦ s i) '' S) (s₀ i) := ⟨⟨s₀, hs₀, rfl⟩, hx_le⟩
    rw [scenLower_apply, IsLeast.csInf_eq hisLeast]; exact hS_pos s₀ hs₀ i

@[simp]
lemma scenLower_Icc {l u : m → ℝ} (hlu : l ≤ u) : scenLower (Set.Icc l u) = l := by
  ext i; exact IsLeast.csInf_eq ⟨⟨l, ⟨le_rfl, hlu⟩, rfl⟩, by rintro _ ⟨s, hs, rfl⟩; exact hs.1 i⟩

@[simp]
lemma scenUpper_Icc {l u : m → ℝ} (hlu : l ≤ u) : scenUpper (Set.Icc l u) = u := by
  ext i
  exact IsGreatest.csSup_eq ⟨⟨u, ⟨hlu, le_rfl⟩, rfl⟩, by rintro _ ⟨s, hs, rfl⟩; exact hs.2 i⟩

/-- Any closed hyperrectangle `Set.Icc l u` with `0 < l ≤ u` satisfies `IsBoundedPosScenarioSet`. -/
theorem isBoundedPosScenarioSet_Icc {l u : m → ℝ} (hl : IsStrictlyPosVec l) (hlu : l ≤ u) :
    IsBoundedPosScenarioSet (Set.Icc l u) := by
  refine ⟨⟨l, le_rfl, hlu⟩, ⟨u, fun _ hs ↦ hs.2⟩, fun i ↦ ?_⟩
  rw [scenLower_Icc hlu]; exact hl i

/-- Valid nonnegative bounds `0 ≤ α` with `∀ s ∈ S, s ≤ α • sTilde` and `∀ s ∈ S, sTilde ≤ β • s`
on `IsBoundedPosScenarioSet S` force `0 < α`, `0 < β`, and `IsStrictlyPosVec sTilde`. -/
theorem pos_of_single_scenario_bounds [Nonempty m] {S : Set (m → ℝ)}
    (hS : IsBoundedPosScenarioSet S) {sTilde : m → ℝ} {α β : ℝ} (hα0 : 0 ≤ α)
    (hα : ∀ s ∈ S, s ≤ α • sTilde) (hβ : ∀ s ∈ S, sTilde ≤ β • s) :
    0 < α ∧ 0 < β ∧ IsStrictlyPosVec sTilde := by
  rcases hS.1 with ⟨s₀, hs₀⟩; obtain ⟨i₀⟩ := ‹Nonempty m›
  have hs₀_pos : IsStrictlyPosVec s₀ := hS.isStrictlyPosScenarioSet s₀ hs₀
  have hα_pos : 0 < α := by
    rcases hα0.eq_or_lt with rfl | hlt
    · have hle := hα s₀ hs₀ i₀; simp only [Pi.smul_apply, zero_smul] at hle; linarith [hs₀_pos i₀]
    · exact hlt
  have hsTilde : IsStrictlyPosVec sTilde := fun i ↦
    pos_of_mul_pos_right ((hs₀_pos i).trans_le (hα s₀ hs₀ i)) hα_pos.le
  have hβ_pos : 0 < β := by
    by_contra hle; push Not at hle
    have hmul : β * s₀ i₀ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hle (hs₀_pos i₀).le
    linarith [show sTilde i₀ ≤ β * s₀ i₀ from hβ s₀ hs₀ i₀, hsTilde i₀]
  exact ⟨hα_pos, hβ_pos, hsTilde⟩

end CoordinateBounds

/-! ### 2. Scaling Ratios and Optimal Single Representative Scenario -/

section SingleRepresentative

variable {m : Type*} [Fintype m] [Nonempty m]

/-- Upper scaling factor $\alpha(\tilde{s}, S) = \max_i (\overline{s}_i / \tilde{s}_i)$. -/
noncomputable def clusterAlpha (sTilde : m → ℝ) (S : Set (m → ℝ)) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun i ↦ scenUpper S i / sTilde i)

lemma clusterAlpha_def (sTilde : m → ℝ) (S : Set (m → ℝ)) :
    clusterAlpha sTilde S =
      Finset.univ.sup' Finset.univ_nonempty (fun i ↦ scenUpper S i / sTilde i) := rfl

/-- Lower scaling factor $\beta(\tilde{s}, S) = \max_i (\tilde{s}_i / \underline{s}_i)$. -/
noncomputable def clusterBeta (sTilde : m → ℝ) (S : Set (m → ℝ)) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun i ↦ sTilde i / scenLower S i)

lemma clusterBeta_def (sTilde : m → ℝ) (S : Set (m → ℝ)) :
    clusterBeta sTilde S =
      Finset.univ.sup' Finset.univ_nonempty (fun i ↦ sTilde i / scenLower S i) := rfl

/-- Product ratio $t(\tilde{s}, S) = \alpha(\tilde{s}, S) \beta(\tilde{s}, S)$. -/
noncomputable def clusterRatio (sTilde : m → ℝ) (S : Set (m → ℝ)) : ℝ :=
  clusterAlpha sTilde S * clusterBeta sTilde S

lemma clusterRatio_def (sTilde : m → ℝ) (S : Set (m → ℝ)) :
    clusterRatio sTilde S = clusterAlpha sTilde S * clusterBeta sTilde S := rfl

/-- Optimal single-cluster ratio $t_1(S) = \max_i (\overline{s}_i / \underline{s}_i)$. -/
noncomputable def optSingleRatio (S : Set (m → ℝ)) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun i ↦ scenUpper S i / scenLower S i)

lemma optSingleRatio_def (S : Set (m → ℝ)) :
    optSingleRatio S =
      Finset.univ.sup' Finset.univ_nonempty (fun i ↦ scenUpper S i / scenLower S i) := rfl

lemma div_le_clusterAlpha (sTilde : m → ℝ) (S : Set (m → ℝ)) (i : m) :
    scenUpper S i / sTilde i ≤ clusterAlpha sTilde S :=
  Finset.le_sup' (fun k ↦ scenUpper S k / sTilde k) (Finset.mem_univ i)

lemma div_le_clusterBeta (sTilde : m → ℝ) (S : Set (m → ℝ)) (i : m) :
    sTilde i / scenLower S i ≤ clusterBeta sTilde S :=
  Finset.le_sup' (fun k ↦ sTilde k / scenLower S k) (Finset.mem_univ i)

lemma div_le_optSingleRatio (S : Set (m → ℝ)) (i : m) :
    scenUpper S i / scenLower S i ≤ optSingleRatio S :=
  Finset.le_sup' (fun k ↦ scenUpper S k / scenLower S k) (Finset.mem_univ i)

/-- Strict positivity of `clusterAlpha sTilde S`. -/
theorem clusterAlpha_pos {S : Set (m → ℝ)} (hS : IsBoundedPosScenarioSet S)
    {sTilde : m → ℝ} (hsTilde : IsStrictlyPosVec sTilde) : 0 < clusterAlpha sTilde S := by
  obtain ⟨i₀⟩ := ‹Nonempty m›
  exact (div_pos (hS.scenUpper_pos i₀) (hsTilde i₀)).trans_le (div_le_clusterAlpha sTilde S i₀)

/-- Strict positivity of `clusterBeta sTilde S`. -/
theorem clusterBeta_pos {S : Set (m → ℝ)} (hS : IsBoundedPosScenarioSet S)
    {sTilde : m → ℝ} (hsTilde : IsStrictlyPosVec sTilde) : 0 < clusterBeta sTilde S := by
  obtain ⟨i₀⟩ := ‹Nonempty m›
  exact (div_pos (hsTilde i₀) (hS.scenLower_pos i₀)).trans_le (div_le_clusterBeta sTilde S i₀)

/-- Under `IsBoundedPosScenarioSet S`, `1 ≤ optSingleRatio S`. -/
theorem one_le_optSingleRatio {S : Set (m → ℝ)} (hS : IsBoundedPosScenarioSet S) :
    1 ≤ optSingleRatio S := by
  obtain ⟨i₀⟩ := ‹Nonempty m›
  exact ((one_le_div (hS.scenLower_pos i₀)).mpr (hS.scenLower_le_scenUpper i₀)).trans
    (div_le_optSingleRatio S i₀)

/-- Upper scaling bound equivalence: `(∀ s ∈ S, s ≤ α • sTilde) ↔ clusterAlpha sTilde S ≤ α`. -/
theorem clusterAlpha_le_iff {S : Set (m → ℝ)} (hS : IsBoundedPosScenarioSet S)
    {sTilde : m → ℝ} (hsTilde : IsStrictlyPosVec sTilde) {α : ℝ} :
    (∀ s ∈ S, s ≤ α • sTilde) ↔ clusterAlpha sTilde S ≤ α := by
  rw [clusterAlpha_def, Finset.sup'_le_iff]
  refine ⟨fun hα i _ ↦ (div_le_iff₀ (hsTilde i)).mpr
      (csSup_le (hS.1.image _) (by rintro _ ⟨s, hs, rfl⟩; exact hα s hs i)),
    fun hα s hs i ↦ (hS.le_scenUpper hs i).trans
      ((div_le_iff₀ (hsTilde i)).mp (hα i (Finset.mem_univ i)))⟩

/-- `clusterAlpha sTilde S` is the least `α > 0` satisfying `∀ s ∈ S, s ≤ α • sTilde`. -/
theorem isLeast_clusterAlpha {S : Set (m → ℝ)} (hS : IsBoundedPosScenarioSet S)
    {sTilde : m → ℝ} (hsTilde : IsStrictlyPosVec sTilde) :
    IsLeast {α : ℝ | 0 < α ∧ ∀ s ∈ S, s ≤ α • sTilde} (clusterAlpha sTilde S) :=
  ⟨⟨clusterAlpha_pos hS hsTilde, (clusterAlpha_le_iff hS hsTilde).mpr le_rfl⟩,
    fun _ hα ↦ (clusterAlpha_le_iff hS hsTilde).mp hα.2⟩

/-- Lower scaling bound equivalence: `(∀ s ∈ S, sTilde ≤ β • s) ↔ clusterBeta sTilde S ≤ β`. -/
theorem clusterBeta_le_iff {S : Set (m → ℝ)} (hS : IsBoundedPosScenarioSet S)
    {sTilde : m → ℝ} (hsTilde : IsStrictlyPosVec sTilde) {β : ℝ} :
    (∀ s ∈ S, sTilde ≤ β • s) ↔ clusterBeta sTilde S ≤ β := by
  rw [clusterBeta_def, Finset.sup'_le_iff]
  constructor
  · intro hβ i _; rcases hS.1 with ⟨s₀, hs₀⟩
    have hβ_pos : 0 < β := by
      by_contra hle; push Not at hle
      have hmul := mul_nonpos_of_nonpos_of_nonneg hle (hS.isStrictlyPosScenarioSet s₀ hs₀ i).le
      linarith [show sTilde i ≤ β * s₀ i from hβ s₀ hs₀ i, hsTilde i]
    have hlow : sTilde i / β ≤ scenLower S i := le_csInf (hS.1.image _) (by
      rintro _ ⟨s, hs, rfl⟩
      exact (div_le_iff₀ hβ_pos).mpr (by linarith [show sTilde i ≤ β * s i from hβ s hs i]))
    rw [div_le_iff₀ (hS.scenLower_pos i)]; linarith [(div_le_iff₀ hβ_pos).mp hlow]
  · intro hβ s hs i
    have hi := hβ i (Finset.mem_univ i)
    have hβ_pos : 0 < β := (div_pos (hsTilde i) (hS.scenLower_pos i)).trans_le hi
    have h1 : sTilde i ≤ β * scenLower S i := by linarith [(div_le_iff₀ (hS.scenLower_pos i)).mp hi]
    exact h1.trans (mul_le_mul_of_nonneg_left (hS.scenLower_le hs i) hβ_pos.le)

/-- `clusterBeta sTilde S` is the least `β > 0` satisfying `∀ s ∈ S, sTilde ≤ β • s`. -/
theorem isLeast_clusterBeta {S : Set (m → ℝ)} (hS : IsBoundedPosScenarioSet S)
    {sTilde : m → ℝ} (hsTilde : IsStrictlyPosVec sTilde) :
    IsLeast {β : ℝ | 0 < β ∧ ∀ s ∈ S, sTilde ≤ β • s} (clusterBeta sTilde S) :=
  ⟨⟨clusterBeta_pos hS hsTilde, (clusterBeta_le_iff hS hsTilde).mpr le_rfl⟩,
    fun _ hβ ↦ (clusterBeta_le_iff hS hsTilde).mp hβ.2⟩

/-- In one dimension (`[Subsingleton m]`), every strictly positive representative achieves
`optSingleRatio S`. -/
theorem clusterRatio_eq_optSingleRatio_of_subsingleton [Subsingleton m]
    {S : Set (m → ℝ)} {sTilde : m → ℝ} (hsTilde : IsStrictlyPosVec sTilde) :
    clusterRatio sTilde S = optSingleRatio S := by
  obtain ⟨i₀⟩ := ‹Nonempty m›
  have huniv : (Finset.univ : Finset m) = {i₀} := by ext j; simp [Subsingleton.elim j i₀]
  simp only [clusterRatio_def, clusterAlpha_def, clusterBeta_def, optSingleRatio_def, huniv,
    Finset.sup'_singleton]
  exact div_mul_div_cancel₀ (hsTilde i₀).ne'

/-- Lower bound `optSingleRatio S ≤ clusterRatio sTilde S` for any `IsStrictlyPosVec sTilde`. -/
theorem optSingleRatio_le_clusterRatio {S : Set (m → ℝ)} (hS : IsBoundedPosScenarioSet S)
    {sTilde : m → ℝ} (hsTilde : IsStrictlyPosVec sTilde) :
    optSingleRatio S ≤ clusterRatio sTilde S := by
  rw [optSingleRatio_def, clusterRatio_def]
  refine Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦ ?_
  rw [← div_mul_div_cancel₀ (hsTilde i).ne']
  exact mul_le_mul (div_le_clusterAlpha sTilde S i) (div_le_clusterBeta sTilde S i)
    (div_nonneg (hsTilde i).le (hS.scenLower_pos i).le) (clusterAlpha_pos hS hsTilde).le

lemma clusterBeta_scenLower {S : Set (m → ℝ)} (hS : IsBoundedPosScenarioSet S) :
    clusterBeta (scenLower S) S = 1 := by
  rw [clusterBeta_def]; simp_rw [div_self (hS.scenLower_pos _).ne']
  exact Finset.sup'_const Finset.univ_nonempty 1

@[simp]
lemma clusterAlpha_scenLower (S : Set (m → ℝ)) :
    clusterAlpha (scenLower S) S = optSingleRatio S := rfl

/-- The lower-bound representative `scenLower S` attains `optSingleRatio S`. -/
theorem clusterRatio_scenLower_eq_optSingleRatio {S : Set (m → ℝ)}
    (hS : IsBoundedPosScenarioSet S) : clusterRatio (scenLower S) S = optSingleRatio S := by
  rw [clusterRatio_def, clusterAlpha_scenLower, clusterBeta_scenLower hS, mul_one]

lemma clusterRatio_scenUpper_eq_optSingleRatio {S : Set (m → ℝ)}
    (hS : IsBoundedPosScenarioSet S) : clusterRatio (scenUpper S) S = optSingleRatio S := by
  rw [clusterRatio_def, clusterAlpha_def, clusterBeta_def, ← optSingleRatio_def]
  simp_rw [div_self (hS.scenUpper_pos _).ne']
  rw [Finset.sup'_const Finset.univ_nonempty 1, one_mul]

/-- Infimum formulation $t_1(\mathcal{S}) = \inf_{\tilde{s} > 0} t(\tilde{s}, \mathcal{S})$. -/
theorem optSingleRatio_eq_sInf_clusterRatio {S : Set (m → ℝ)} (hS : IsBoundedPosScenarioSet S) :
    optSingleRatio S =
      sInf ((fun sTilde ↦ clusterRatio sTilde S) '' {sTilde | IsStrictlyPosVec sTilde}) := by
  have hisLeast : IsLeast ((fun sTilde ↦ clusterRatio sTilde S) ''
      {sTilde | IsStrictlyPosVec sTilde}) (optSingleRatio S) :=
    ⟨⟨scenLower S, hS.isStrictlyPosVec_scenLower, clusterRatio_scenLower_eq_optSingleRatio hS⟩,
      by rintro _ ⟨sTilde, hsTilde, rfl⟩; exact optSingleRatio_le_clusterRatio hS hsTilde⟩
  exact (IsLeast.csInf_eq hisLeast).symm

/-- Any valid single-scenario scaling pair `(α, β)` with `0 ≤ α`, `s ≤ α • sTilde`, and
`sTilde ≤ β • s` on `S` satisfies `optSingleRatio S ≤ α * β`. -/
theorem optSingleRatio_le_mul_of_bounds {S : Set (m → ℝ)} (hS : IsBoundedPosScenarioSet S)
    {sTilde : m → ℝ} {α β : ℝ} (hα0 : 0 ≤ α)
    (hα : ∀ s ∈ S, s ≤ α • sTilde) (hβ : ∀ s ∈ S, sTilde ≤ β • s) :
    optSingleRatio S ≤ α * β := by
  obtain ⟨_, _, hsTilde⟩ := pos_of_single_scenario_bounds hS hα0 hα hβ
  have hα_le := (clusterAlpha_le_iff hS hsTilde).mp hα
  have hβ_le := (clusterBeta_le_iff hS hsTilde).mp hβ
  exact (optSingleRatio_le_clusterRatio hS hsTilde).trans
    (mul_le_mul hα_le hβ_le (clusterBeta_pos hS hsTilde).le
      ((clusterAlpha_pos hS hsTilde).le.trans hα_le))

/-- Exact minimization of `α * β` over all valid single-scenario triples `(α, β, sTilde)`,
attained at `(optSingleRatio S, 1, scenLower S)`. -/
theorem isLeast_single_scenario_ratio {S : Set (m → ℝ)} (hS : IsBoundedPosScenarioSet S) :
    IsLeast {v : ℝ | ∃ (α β : ℝ) (sTilde : m → ℝ),
      0 ≤ α ∧ 0 ≤ β ∧ (∀ s ∈ S, s ≤ α • sTilde) ∧ (∀ s ∈ S, sTilde ≤ β • s) ∧ v = α * β}
      (optSingleRatio S) :=
  ⟨⟨optSingleRatio S, 1, scenLower S, zero_le_one.trans (one_le_optSingleRatio hS),
      zero_le_one, (clusterAlpha_le_iff hS hS.isStrictlyPosVec_scenLower).mpr le_rfl,
      fun _ hs i ↦ by simpa using hS.scenLower_le hs i, (mul_one _).symm⟩,
    by rintro _ ⟨α, β, sTilde, hα0, _, hα, hβ, rfl⟩
       exact optSingleRatio_le_mul_of_bounds hS hα0 hα hβ⟩

/-- Exact minimization of `α` over rescaled `β = 1` single-scenario representatives satisfying
`scenUpper S ≤ α • sTilde` and `sTilde ≤ scenLower S`, attained at `optSingleRatio S`. -/
theorem isLeast_rescaled_single_scenario_alpha {S : Set (m → ℝ)}
    (hS : IsBoundedPosScenarioSet S) :
    IsLeast {α : ℝ | 0 ≤ α ∧ ∃ sTilde : m → ℝ, scenUpper S ≤ α • sTilde ∧ sTilde ≤ scenLower S}
      (optSingleRatio S) :=
  ⟨⟨zero_le_one.trans (one_le_optSingleRatio hS), scenLower S,
      fun i ↦ (div_le_iff₀ (hS.scenLower_pos i)).mp (div_le_optSingleRatio S i), le_rfl⟩,
    fun α ⟨hα0, _, hup, hlow⟩ ↦ by
      simpa using optSingleRatio_le_mul_of_bounds (β := 1) hS hα0
        (fun _ hs i ↦ (hS.le_scenUpper hs i).trans (hup i))
        (fun _ hs i ↦ by simpa using (hlow i).trans (hS.scenLower_le hs i))⟩

end SingleRepresentative

/-! ### 3. Diagonal Segment Optimality and Affine-Line Counterexample -/

section DiagonalSegment

/-- Every convex combination `lam • scenLower S + (1 - lam) • scenUpper S` with `lam ∈ [0, 1]` is
strictly positive under `IsBoundedPosScenarioSet S`. -/
theorem isStrictlyPosVec_convex_comb_bounds {m : Type*} {S : Set (m → ℝ)}
    (hS : IsBoundedPosScenarioSet S) {lam : ℝ} (hlam : lam ∈ Set.Icc (0 : ℝ) 1) :
    IsStrictlyPosVec (lam • scenLower S + (1 - lam) • scenUpper S) := fun i ↦
  (hS.scenLower_pos i).trans_le <| by
    calc scenLower S i = lam * scenLower S i + (1 - lam) * scenLower S i := by ring
      _ ≤ lam * scenLower S i + (1 - lam) * scenUpper S i :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left (hS.scenLower_le_scenUpper i)
          (sub_nonneg.mpr hlam.2))

/-- For `IsBoundedPosScenarioSet S` and `lam ∈ Set.Icc (0 : ℝ) 1`, the convex diagonal point
`lam • scenLower S + (1 - lam) • scenUpper S` achieves `optSingleRatio S`. -/
theorem clusterRatio_convex_comb_eq_optSingleRatio {m : Type*} [Fintype m] [Nonempty m]
    {S : Set (m → ℝ)} (hS : IsBoundedPosScenarioSet S)
    {lam : ℝ} (hlam : lam ∈ Set.Icc (0 : ℝ) 1) :
    clusterRatio (lam • scenLower S + (1 - lam) • scenUpper S) S = optSingleRatio S := by
  let s' : m → ℝ := lam • scenLower S + (1 - lam) • scenUpper S
  change clusterRatio s' S = optSingleRatio S
  rcases hlam.1.eq_or_lt with rfl | hlam_pos
  · have hs' : s' = scenUpper S := by ext i; simp [s']
    rw [hs', clusterRatio_scenUpper_eq_optSingleRatio hS]
  · have hs'_pos : IsStrictlyPosVec s' := isStrictlyPosVec_convex_comb_bounds hS hlam
    obtain ⟨j, _, hj⟩ :=
      Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun i ↦ scenUpper S i / s' i)
    have hα_eq : clusterAlpha s' S = scenUpper S j / s' j := hj
    have hone : ∀ i : m, lam * (scenLower S i / s' i) + (1 - lam) * (scenUpper S i / s' i) = 1 :=
      fun i ↦ by
        have hdef : s' i = lam * scenLower S i + (1 - lam) * scenUpper S i := rfl
        calc lam * (scenLower S i / s' i) + (1 - lam) * (scenUpper S i / s' i)
          _ = (lam * scenLower S i + (1 - lam) * scenUpper S i) / s' i := by ring
          _ = s' i / s' i := by rw [← hdef]
          _ = 1 := div_self (hs'_pos i).ne'
    have hβ_le : ∀ i : m, s' i / scenLower S i ≤ s' j / scenLower S j := fun i ↦ by
      have hi_le : scenUpper S i / s' i ≤ scenUpper S j / s' j :=
        hα_eq ▸ div_le_clusterAlpha s' S i
      have hrhs := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hlam.2) (sub_nonpos.mpr hi_le)
      have hlhs : scenLower S j / s' j - scenLower S i / s' i ≤ 0 := by
        by_contra hpos; push Not at hpos; linarith [hone j, hone i, mul_pos hlam_pos hpos]
      have hrecip := (div_le_div_iff₀ (hs'_pos j) (hs'_pos i)).mp (sub_nonpos.mp hlhs)
      rw [div_le_div_iff₀ (hS.scenLower_pos i) (hS.scenLower_pos j)]; linarith
    have hβ_eq : clusterBeta s' S = s' j / scenLower S j :=
      le_antisymm (Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦ hβ_le i)
        (div_le_clusterBeta s' S j)
    refine le_antisymm ?_ (optSingleRatio_le_clusterRatio hS hs'_pos)
    rw [clusterRatio_def, hα_eq, hβ_eq, div_mul_div_cancel₀ (hs'_pos j).ne']
    exact div_le_optSingleRatio S j

private lemma sup'_fin2 (g : Fin 2 → ℝ) :
    Finset.univ.sup' Finset.univ_nonempty g = max (g 0) (g 1) :=
  le_antisymm (Finset.sup'_le Finset.univ_nonempty g fun i _ ↦ by
      fin_cases i <;> [exact le_max_left _ _; exact le_max_right _ _])
    (max_le (Finset.le_sup' g (Finset.mem_univ 0)) (Finset.le_sup' g (Finset.mem_univ 1)))

private lemma fig1Box_props :
    let S := {s : Fin 2 → ℝ | (1 ≤ s 0 ∧ s 0 ≤ 3) ∧ (1 ≤ s 1 ∧ s 1 ≤ 2)}
    IsCompact S ∧ IsStrictlyPosScenarioSet S ∧ IsBoundedPosScenarioSet S ∧
      scenLower S = ![1, 1] ∧ scenUpper S = ![3, 2] ∧ optSingleRatio S = 3 := by
  intro S
  have hIcc : S = Set.Icc (![1, 1] : Fin 2 → ℝ) ![3, 2] := by
    ext s; simp only [S, Set.mem_ofPred_eq, Set.mem_Icc, Pi.le_def, Fin.forall_fin_two,
      Matrix.cons_val_zero, Matrix.cons_val_one]; tauto
  have hpi : S = Set.pi Set.univ fun i : Fin 2 ↦ Set.Icc ((![1, 1] : Fin 2 → ℝ) i) (![3, 2] i) := by
    ext s; simp only [S, Set.mem_ofPred_eq, Set.mem_univ_pi, Set.mem_Icc, Fin.forall_fin_two,
      Matrix.cons_val_zero, Matrix.cons_val_one]
  have hlu : (![1, 1] : Fin 2 → ℝ) ≤ ![3, 2] := fun i ↦ by fin_cases i <;> norm_num
  have hl_pos : IsStrictlyPosVec (![1, 1] : Fin 2 → ℝ) := fun i ↦ by fin_cases i <;> norm_num
  have hbps : IsBoundedPosScenarioSet S := hIcc ▸ isBoundedPosScenarioSet_Icc hl_pos hlu
  have hlow : scenLower S = ![1, 1] := hIcc ▸ scenLower_Icc hlu
  have hup : scenUpper S = ![3, 2] := hIcc ▸ scenUpper_Icc hlu
  refine ⟨hpi ▸ isCompact_univ_pi fun _ ↦ isCompact_Icc, hbps.isStrictlyPosScenarioSet, hbps,
    hlow, hup, ?_⟩
  rw [optSingleRatio_def, sup'_fin2, hlow, hup]; norm_num

/-- Counterexample showing that points on the affine line through `scenLower S` and `scenUpper S`
outside `[0, 1]` need not achieve `optSingleRatio S`: on $S = [1, 3] \times [1, 2]$
(`optSingleRatio S = 3`), $\lambda = 6/5 \ge 0$ gives strictly positive $s_1 = (3/5, 4/5)$ with
`clusterRatio s₁ S = 4 > 3`, and $\lambda = -1$ gives strictly positive $s_2 = (5, 3)$ with
`clusterRatio s₂ S = 10/3 > 3`. -/
theorem exists_affine_line_gt_optSingleRatio :
    let S : Set (Fin 2 → ℝ) := {s | (1 ≤ s 0 ∧ s 0 ≤ 3) ∧ (1 ≤ s 1 ∧ s 1 ≤ 2)}
    IsCompact S ∧ IsStrictlyPosScenarioSet S ∧ optSingleRatio S = 3 ∧
      (let lam₁ : ℝ := 6 / 5
       let s₁ := lam₁ • scenLower S + (1 - lam₁) • scenUpper S
       0 ≤ lam₁ ∧ s₁ = ![3 / 5, 4 / 5] ∧ IsStrictlyPosVec s₁ ∧
         clusterRatio s₁ S = 4 ∧ optSingleRatio S < clusterRatio s₁ S) ∧
      (let lam₂ : ℝ := -1
       let s₂ := lam₂ • scenLower S + (1 - lam₂) • scenUpper S
       s₂ = ![5, 3] ∧ IsStrictlyPosVec s₂ ∧
         clusterRatio s₂ S = 10 / 3 ∧ optSingleRatio S < clusterRatio s₂ S) := by
  intro S; obtain ⟨hcomp, hpos, _, hlow, hup, hopt⟩ := fig1Box_props
  refine ⟨hcomp, hpos, hopt, ?_, ?_⟩ <;> dsimp only
  · have hs₁ : (6 / 5 : ℝ) • scenLower S + (1 - 6 / 5 : ℝ) • scenUpper S = ![3 / 5, 4 / 5] := by
      ext i; rw [hlow, hup]; fin_cases i <;> norm_num
    have hs₁_pos : IsStrictlyPosVec (![3 / 5, 4 / 5] : Fin 2 → ℝ) := fun i ↦ by
      fin_cases i <;> norm_num
    have hrat₁ : clusterRatio (![3 / 5, 4 / 5] : Fin 2 → ℝ) S = 4 := by
      rw [clusterRatio_def, clusterAlpha_def, clusterBeta_def, sup'_fin2, sup'_fin2, hlow, hup]
      norm_num
    refine ⟨by norm_num, hs₁, hs₁ ▸ hs₁_pos, hs₁ ▸ hrat₁, ?_⟩; rw [hopt, hs₁, hrat₁]; norm_num
  · have hs₂ : (-1 : ℝ) • scenLower S + (1 - (-1 : ℝ)) • scenUpper S = ![5, 3] := by
      ext i; rw [hlow, hup]; fin_cases i <;> norm_num
    have hs₂_pos : IsStrictlyPosVec (![5, 3] : Fin 2 → ℝ) := fun i ↦ by fin_cases i <;> norm_num
    have hrat₂ : clusterRatio (![5, 3] : Fin 2 → ℝ) S = 10 / 3 := by
      rw [clusterRatio_def, clusterAlpha_def, clusterBeta_def, sup'_fin2, sup'_fin2, hlow, hup]
      norm_num
    refine ⟨hs₂, hs₂ ▸ hs₂_pos, hs₂ ▸ hrat₂, ?_⟩; rw [hopt, hs₂, hrat₂]; norm_num

end DiagonalSegment

/-! ### 4. Componentwise Axis-Scaling Invariance -/

section AxisScaling

/-- Componentwise axis rescaling $(s_i / c_i)_i$ of `s : m → ℝ` by `c : m → ℝ`. -/
noncomputable def scaleVec {m : Type*} (c s : m → ℝ) : m → ℝ := fun i ↦ s i / c i

lemma scaleVec_def {m : Type*} (c s : m → ℝ) : scaleVec c s = fun i ↦ s i / c i := rfl

@[simp, grind =]
lemma scaleVec_apply {m : Type*} (c s : m → ℝ) (i : m) : scaleVec c s i = s i / c i := rfl

/-- Coordinatewise rescaled scenario set $\{(s_i / c_i)_i : s \in \mathcal{S}\}$. -/
noncomputable def scaleScenarioSet {m : Type*} (c : m → ℝ) (S : Set (m → ℝ)) : Set (m → ℝ) :=
  scaleVec c '' S

lemma scaleScenarioSet_def {m : Type*} (c : m → ℝ) (S : Set (m → ℝ)) :
    scaleScenarioSet c S = scaleVec c '' S := rfl

@[simp, grind =]
lemma mem_scaleScenarioSet_iff {m : Type*} {c : m → ℝ} {S : Set (m → ℝ)} {s' : m → ℝ} :
    s' ∈ scaleScenarioSet c S ↔ ∃ s ∈ S, scaleVec c s = s' := Iff.rfl

/-- Componentwise lower bound of `scaleScenarioSet c S`. -/
theorem scenLower_scaleScenarioSet {m : Type*} {c : m → ℝ} (hc : IsStrictlyPosVec c)
    {S : Set (m → ℝ)} (hS : IsBoundedPosScenarioSet S) :
    scenLower (scaleScenarioSet c S) = scaleVec c (scenLower S) := by
  ext i; rw [scenLower_apply, scaleVec_apply]
  have hbd : BddBelow ((fun s' : m → ℝ ↦ s' i) '' scaleScenarioSet c S) :=
    ⟨0, by rintro _ ⟨_, ⟨s, hs, rfl⟩, rfl⟩
           exact div_nonneg (hS.isStrictlyPosScenarioSet s hs i).le (hc i).le⟩
  refine le_antisymm ((le_div_iff₀ (hc i)).mpr (le_csInf (hS.1.image _) ?_))
    (le_csInf ((hS.1.image _).image _) ?_)
  · rintro _ ⟨s, hs, rfl⟩
    exact (le_div_iff₀ (hc i)).mp (csInf_le hbd ⟨scaleVec c s, ⟨s, hs, rfl⟩, rfl⟩)
  · rintro _ ⟨_, ⟨_, hs, rfl⟩, rfl⟩
    exact div_le_div_of_nonneg_right (hS.scenLower_le hs i) (hc i).le

/-- Componentwise upper bound of `scaleScenarioSet c S`. -/
theorem scenUpper_scaleScenarioSet {m : Type*} {c : m → ℝ} (hc : IsStrictlyPosVec c)
    {S : Set (m → ℝ)} (hS : IsBoundedPosScenarioSet S) :
    scenUpper (scaleScenarioSet c S) = scaleVec c (scenUpper S) := by
  ext i; rw [scenUpper_apply, scaleVec_apply]; rcases hS.2.1 with ⟨M, hM⟩
  have hbd : BddAbove ((fun s' : m → ℝ ↦ s' i) '' scaleScenarioSet c S) :=
    ⟨M i / c i, by rintro _ ⟨_, ⟨_, hs, rfl⟩, rfl⟩
                   exact div_le_div_of_nonneg_right (hM hs i) (hc i).le⟩
  refine le_antisymm (csSup_le ((hS.1.image _).image _) ?_)
    ((div_le_iff₀ (hc i)).mpr (csSup_le (hS.1.image _) ?_))
  · rintro _ ⟨_, ⟨_, hs, rfl⟩, rfl⟩
    exact div_le_div_of_nonneg_right (hS.le_scenUpper hs i) (hc i).le
  · rintro _ ⟨s, hs, rfl⟩
    exact (div_le_iff₀ (hc i)).mp (le_csSup hbd ⟨scaleVec c s, ⟨s, hs, rfl⟩, rfl⟩)

/-- `IsBoundedPosScenarioSet` is preserved under rescaling by `IsStrictlyPosVec c`. -/
theorem isBoundedPosScenarioSet_scaleScenarioSet {m : Type*} {c : m → ℝ} (hc : IsStrictlyPosVec c)
    {S : Set (m → ℝ)} (hS : IsBoundedPosScenarioSet S) :
    IsBoundedPosScenarioSet (scaleScenarioSet c S) := by
  rcases hS.2.1 with ⟨M, hM⟩
  refine ⟨hS.1.image _, ⟨scaleVec c M, ?_⟩, fun i ↦ ?_⟩
  · rintro _ ⟨s, hs, rfl⟩ i; exact div_le_div_of_nonneg_right (hM hs i) (hc i).le
  · rw [scenLower_scaleScenarioSet hc hS, scaleVec_apply]; exact div_pos (hS.scenLower_pos i) (hc i)

/-- Rescaling `S` by `scenLower S` normalizes the lower bound to `fun _ ↦ 1`. -/
theorem scenLower_scaleScenarioSet_scenLower {m : Type*} {S : Set (m → ℝ)}
    (hS : IsBoundedPosScenarioSet S) :
    scenLower (scaleScenarioSet (scenLower S) S) = fun _ ↦ 1 := by
  rw [scenLower_scaleScenarioSet hS.isStrictlyPosVec_scenLower hS]
  ext i; exact div_self (hS.scenLower_pos i).ne'

/-- Invariance of `clusterAlpha` under componentwise axis rescaling. -/
theorem clusterAlpha_scaleScenarioSet {m : Type*} [Fintype m] [Nonempty m]
    {c : m → ℝ} (hc : IsStrictlyPosVec c) {S : Set (m → ℝ)} (hS : IsBoundedPosScenarioSet S)
    (sTilde : m → ℝ) :
    clusterAlpha (scaleVec c sTilde) (scaleScenarioSet c S) = clusterAlpha sTilde S := by
  simp only [clusterAlpha_def, scenUpper_scaleScenarioSet hc hS, scaleVec_apply]
  congr 1; ext i; exact div_div_div_cancel_right₀ (hc i).ne' (scenUpper S i) (sTilde i)

/-- Invariance of `clusterBeta` under componentwise axis rescaling. -/
theorem clusterBeta_scaleScenarioSet {m : Type*} [Fintype m] [Nonempty m]
    {c : m → ℝ} (hc : IsStrictlyPosVec c) {S : Set (m → ℝ)} (hS : IsBoundedPosScenarioSet S)
    (sTilde : m → ℝ) :
    clusterBeta (scaleVec c sTilde) (scaleScenarioSet c S) = clusterBeta sTilde S := by
  simp only [clusterBeta_def, scenLower_scaleScenarioSet hc hS, scaleVec_apply]
  congr 1; ext i; exact div_div_div_cancel_right₀ (hc i).ne' (sTilde i) (scenLower S i)

/-- Invariance of `clusterRatio` under componentwise axis rescaling. -/
theorem clusterRatio_scaleScenarioSet {m : Type*} [Fintype m] [Nonempty m]
    {c : m → ℝ} (hc : IsStrictlyPosVec c) {S : Set (m → ℝ)} (hS : IsBoundedPosScenarioSet S)
    (sTilde : m → ℝ) :
    clusterRatio (scaleVec c sTilde) (scaleScenarioSet c S) = clusterRatio sTilde S := by
  rw [clusterRatio_def, clusterAlpha_scaleScenarioSet hc hS, clusterBeta_scaleScenarioSet hc hS,
    ← clusterRatio_def]

/-- Invariance of `optSingleRatio` under componentwise axis rescaling. -/
theorem optSingleRatio_scaleScenarioSet {m : Type*} [Fintype m] [Nonempty m]
    {c : m → ℝ} (hc : IsStrictlyPosVec c) {S : Set (m → ℝ)} (hS : IsBoundedPosScenarioSet S) :
    optSingleRatio (scaleScenarioSet c S) = optSingleRatio S := by
  simp only [optSingleRatio_def, scenUpper_scaleScenarioSet hc hS,
    scenLower_scaleScenarioSet hc hS, scaleVec_apply]
  congr 1; ext i; exact div_div_div_cancel_right₀ (hc i).ne' (scenUpper S i) (scenLower S i)

end AxisScaling

/-! ### 5. Argmax Intersection, Linear-Cone Characterization, and Convexity -/

section OptimalRepresentativeSet

variable {m : Type*} [Fintype m] [Nonempty m]

/-- Set of coordinate indices attaining the maximum of `v : m → ℝ`. -/
noncomputable def argmaxSet (v : m → ℝ) : Set m :=
  {i | v i = Finset.univ.sup' Finset.univ_nonempty v}

lemma argmaxSet_def (v : m → ℝ) :
    argmaxSet v = {i | v i = Finset.univ.sup' Finset.univ_nonempty v} := rfl

@[simp, grind =]
lemma mem_argmaxSet_iff {v : m → ℝ} {i : m} :
    i ∈ argmaxSet v ↔ v i = Finset.univ.sup' Finset.univ_nonempty v := Iff.rfl

/-- Every coordinate vector on a finite nonempty index type has a nonempty `argmaxSet`. -/
theorem argmaxSet_nonempty (v : m → ℝ) : (argmaxSet v).Nonempty := by
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty v; exact ⟨i, hi.symm⟩

lemma mem_argmaxSet_iff_forall_le {v : m → ℝ} {i : m} :
    i ∈ argmaxSet v ↔ ∀ k : m, v k ≤ v i :=
  ⟨fun hi k ↦ hi ▸ Finset.le_sup' v (Finset.mem_univ k),
    fun hi ↦ le_antisymm (Finset.le_sup' v (Finset.mem_univ i))
      (Finset.sup'_le Finset.univ_nonempty v fun k _ ↦ hi k)⟩

private lemma clusterRatio_eq_optSingleRatio_iff_mem_argmax {S : Set (m → ℝ)}
    (hS : IsBoundedPosScenarioSet S) {iStar : m}
    (hiStar : iStar ∈ argmaxSet (fun i ↦ scenUpper S i / scenLower S i))
    {sTilde : m → ℝ} (hsTilde : IsStrictlyPosVec sTilde) :
    clusterRatio sTilde S = optSingleRatio S ↔
      iStar ∈ argmaxSet (fun i ↦ sTilde i / scenLower S i) ∧
      iStar ∈ argmaxSet (fun i ↦ scenUpper S i / sTilde i) := by
  have hprod : (scenUpper S iStar / sTilde iStar) * (sTilde iStar / scenLower S iStar) =
      optSingleRatio S := by
    rw [show optSingleRatio S = scenUpper S iStar / scenLower S iStar from hiStar.symm,
      div_mul_div_cancel₀ (hsTilde iStar).ne']
  constructor
  · intro heq
    have ha_le := div_le_clusterAlpha sTilde S iStar
    have hb_le := div_le_clusterBeta sTilde S iStar
    have ha_pos := div_pos (hS.scenUpper_pos iStar) (hsTilde iStar)
    have hb_pos := div_pos (hsTilde iStar) (hS.scenLower_pos iStar)
    have heq_mul : (scenUpper S iStar / sTilde iStar) * (sTilde iStar / scenLower S iStar) =
        clusterAlpha sTilde S * clusterBeta sTilde S := hprod.trans heq.symm
    refine ⟨?_, ?_⟩
    · rw [mem_argmaxSet_iff, ← clusterBeta_def]; by_contra hne
      linarith [mul_lt_mul_of_pos_left (lt_of_le_of_ne hb_le hne) ha_pos,
        mul_le_mul_of_nonneg_right ha_le (clusterBeta_pos hS hsTilde).le]
    · rw [mem_argmaxSet_iff, ← clusterAlpha_def]; by_contra hne
      linarith [mul_lt_mul_of_pos_right (lt_of_le_of_ne ha_le hne) hb_pos,
        mul_le_mul_of_nonneg_left hb_le (clusterAlpha_pos hS hsTilde).le]
  · rintro ⟨hβ_mem, hα_mem⟩
    rw [mem_argmaxSet_iff, ← clusterBeta_def] at hβ_mem
    rw [mem_argmaxSet_iff, ← clusterAlpha_def] at hα_mem
    rw [clusterRatio_def, ← hα_mem, ← hβ_mem, hprod]

/-- Homogeneous linear-cone characterization of optimal strictly positive representatives. -/
theorem clusterRatio_eq_optSingleRatio_iff_cone {S : Set (m → ℝ)}
    (hS : IsBoundedPosScenarioSet S) {iStar : m}
    (hiStar : iStar ∈ argmaxSet (fun i ↦ scenUpper S i / scenLower S i))
    {sTilde : m → ℝ} (hsTilde : IsStrictlyPosVec sTilde) :
    clusterRatio sTilde S = optSingleRatio S ↔
      ∀ k : m,
        (scenUpper S k / scenUpper S iStar) * sTilde iStar ≤ sTilde k ∧
        sTilde k ≤ (scenLower S k / scenLower S iStar) * sTilde iStar := by
  rw [clusterRatio_eq_optSingleRatio_iff_mem_argmax hS hiStar hsTilde,
    mem_argmaxSet_iff_forall_le, mem_argmaxSet_iff_forall_le]
  have hu_pos := hS.scenUpper_pos; have hl_pos := hS.scenLower_pos
  constructor
  · rintro ⟨hβ, hα⟩ k
    have hαk := (div_le_div_iff₀ (hsTilde k) (hsTilde iStar)).mp (hα k)
    have hβk := (div_le_div_iff₀ (hl_pos k) (hl_pos iStar)).mp (hβ k)
    exact ⟨by rw [div_mul_eq_mul_div, div_le_iff₀ (hu_pos iStar)]; linarith,
      by rw [div_mul_eq_mul_div, le_div_iff₀ (hl_pos iStar)]; linarith⟩
  · intro hcone; refine ⟨fun k ↦ ?_, fun k ↦ ?_⟩
    · have hk := (hcone k).2; rw [div_mul_eq_mul_div, le_div_iff₀ (hl_pos iStar)] at hk
      rw [div_le_div_iff₀ (hl_pos k) (hl_pos iStar)]; linarith
    · have hk := (hcone k).1; rw [div_mul_eq_mul_div, div_le_iff₀ (hu_pos iStar)] at hk
      rw [div_le_div_iff₀ (hsTilde k) (hsTilde iStar)]; linarith

/-- Under `IsBoundedPosScenarioSet S` and `IsStrictlyPosVec sTilde`, `sTilde` achieves
`optSingleRatio S` iff the coordinate maximizer sets `argmaxSet (fun i ↦ sTilde i / scenLower S i)`
and `argmaxSet (fun i ↦ scenUpper S i / sTilde i)` have nonempty intersection. -/
theorem clusterRatio_eq_optSingleRatio_iff_argmax_inter_nonempty {S : Set (m → ℝ)}
    (hS : IsBoundedPosScenarioSet S) {sTilde : m → ℝ} (hsTilde : IsStrictlyPosVec sTilde) :
    clusterRatio sTilde S = optSingleRatio S ↔
      (argmaxSet (fun i ↦ sTilde i / scenLower S i) ∩
        argmaxSet (fun i ↦ scenUpper S i / sTilde i)).Nonempty := by
  constructor
  · intro heq
    obtain ⟨iStar, hiStar⟩ := argmaxSet_nonempty (fun i ↦ scenUpper S i / scenLower S i)
    exact ⟨iStar, (clusterRatio_eq_optSingleRatio_iff_mem_argmax hS hiStar hsTilde).mp heq⟩
  · rintro ⟨j, hjβ, hjα⟩
    rw [mem_argmaxSet_iff, ← clusterBeta_def] at hjβ
    rw [mem_argmaxSet_iff, ← clusterAlpha_def] at hjα
    refine le_antisymm ?_ (optSingleRatio_le_clusterRatio hS hsTilde)
    rw [clusterRatio_def, ← hjα, ← hjβ, div_mul_div_cancel₀ (hsTilde j).ne']
    exact div_le_optSingleRatio S j

/-- Normalized `scenLower S = fun _ ↦ 1` specialization of
`clusterRatio_eq_optSingleRatio_iff_argmax_inter_nonempty`. -/
theorem clusterRatio_eq_optSingleRatio_iff_argmax_inter_nonempty_of_scenLower_one
    {S : Set (m → ℝ)} (hS : IsBoundedPosScenarioSet S) (hnorm : scenLower S = fun _ ↦ 1)
    {sTilde : m → ℝ} (hsTilde : IsStrictlyPosVec sTilde) :
    clusterRatio sTilde S = optSingleRatio S ↔
      (argmaxSet sTilde ∩ argmaxSet (fun i ↦ scenUpper S i / sTilde i)).Nonempty := by
  have hdiv : (fun i ↦ sTilde i / scenLower S i) = sTilde := by ext i; rw [hnorm, div_one]
  simpa only [hdiv] using clusterRatio_eq_optSingleRatio_iff_argmax_inter_nonempty hS hsTilde

/-- Counterexample showing that an optimal cluster representative can have distinct coordinate
ratio `argmaxSet`s: on $S = [1, 3] \times [1, 2]$ at $\tilde{s} = (1, 1) \in S$,
`clusterRatio sTilde S = optSingleRatio S`, whereas the two `argmaxSet`s are `Set.univ` and
`{0}`. -/
theorem exists_optimal_representative_argmaxSet_ne :
    let S : Set (Fin 2 → ℝ) := {s | (1 ≤ s 0 ∧ s 0 ≤ 3) ∧ (1 ≤ s 1 ∧ s 1 ≤ 2)}
    let sTilde : Fin 2 → ℝ := ![1, 1]
    IsCompact S ∧ IsBoundedPosScenarioSet S ∧ scenLower S = ![1, 1] ∧ scenUpper S = ![3, 2] ∧
      sTilde ∈ S ∧ IsStrictlyPosVec sTilde ∧ clusterRatio sTilde S = optSingleRatio S ∧
      argmaxSet (fun i ↦ sTilde i / scenLower S i) = Set.univ ∧
      argmaxSet (fun i ↦ scenUpper S i / sTilde i) = {0} ∧
      argmaxSet (fun i ↦ sTilde i / scenLower S i) ≠
        argmaxSet (fun i ↦ scenUpper S i / sTilde i) := by
  intro S sTilde; obtain ⟨hcomp, _, hbps, hlow, hup, _⟩ := fig1Box_props
  have hmem : sTilde ∈ S := by simp [S, sTilde]
  have hrat : clusterRatio sTilde S = optSingleRatio S := by
    change clusterRatio ![1, 1] S = optSingleRatio S
    rw [← hlow, clusterRatio_scenLower_eq_optSingleRatio hbps]
  have hargβ : argmaxSet (fun i ↦ sTilde i / scenLower S i) = Set.univ := by
    ext i; rw [mem_argmaxSet_iff, sup'_fin2, hlow]; fin_cases i <;> norm_num [sTilde]
  have hargα : argmaxSet (fun i ↦ scenUpper S i / sTilde i) = {0} := by
    ext i; rw [mem_argmaxSet_iff, sup'_fin2, hup, Set.mem_singleton_iff]
    fin_cases i <;> norm_num [sTilde]
  have hne : argmaxSet (fun i ↦ sTilde i / scenLower S i) ≠
      argmaxSet (fun i ↦ scenUpper S i / sTilde i) := by
    rw [hargβ, hargα]; intro h
    exact absurd (Set.mem_singleton_iff.mp (h ▸ Set.mem_univ (1 : Fin 2))) (by decide)
  exact ⟨hcomp, hbps, hlow, hup, hmem, hbps.isStrictlyPosScenarioSet sTilde hmem,
    hrat, hargβ, hargα, hne⟩

/-- On any convex `IsBoundedPosScenarioSet S`, the set of strictly positive optimal cluster
representatives in `S` is convex. -/
theorem convex_optimalRepresentatives {S : Set (m → ℝ)} (hS : IsBoundedPosScenarioSet S)
    (hconv : Convex ℝ S) :
    Convex ℝ {sTilde ∈ S | IsStrictlyPosVec sTilde ∧ clusterRatio sTilde S = optSingleRatio S} := by
  obtain ⟨iStar, hiStar⟩ := argmaxSet_nonempty (fun i ↦ scenUpper S i / scenLower S i)
  intro s₁ hs₁ s₂ hs₂ a b ha hb hab
  have hpos : IsStrictlyPosVec (a • s₁ + b • s₂) := fun i ↦ by
    rcases ha.eq_or_lt with rfl | ha_pos
    · rw [zero_add] at hab; subst hab; simpa using hs₂.2.1 i
    · exact add_pos_of_pos_of_nonneg (mul_pos ha_pos (hs₁.2.1 i)) (mul_nonneg hb (hs₂.2.1 i).le)
  refine ⟨hconv hs₁.1 hs₂.1 ha hb hab, hpos,
    (clusterRatio_eq_optSingleRatio_iff_cone hS hiStar hpos).mpr fun k ↦ ?_⟩
  obtain ⟨h₁_lo, h₁_hi⟩ := (clusterRatio_eq_optSingleRatio_iff_cone hS hiStar hs₁.2.1).mp hs₁.2.2 k
  obtain ⟨h₂_lo, h₂_hi⟩ := (clusterRatio_eq_optSingleRatio_iff_cone hS hiStar hs₂.2.1).mp hs₂.2.2 k
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  exact ⟨by linarith [mul_le_mul_of_nonneg_left h₁_lo ha, mul_le_mul_of_nonneg_left h₂_lo hb],
    by linarith [mul_le_mul_of_nonneg_left h₁_hi ha, mul_le_mul_of_nonneg_left h₂_hi hb]⟩

/-- Since every element of `IsBoundedPosScenarioSet S` is strictly positive,
`{sTilde ∈ S | clusterRatio sTilde S = optSingleRatio S}` is convex whenever `S` is convex. -/
theorem convex_mem_optimalRepresentatives {S : Set (m → ℝ)} (hS : IsBoundedPosScenarioSet S)
    (hconv : Convex ℝ S) :
    Convex ℝ {sTilde ∈ S | clusterRatio sTilde S = optSingleRatio S} := by
  have heq : {sTilde ∈ S | clusterRatio sTilde S = optSingleRatio S} =
      {sTilde ∈ S | IsStrictlyPosVec sTilde ∧ clusterRatio sTilde S = optSingleRatio S} := by
    ext s
    exact ⟨fun hs ↦ ⟨hs.1, hS.isStrictlyPosScenarioSet s hs.1, hs.2⟩, fun hs ↦ ⟨hs.1, hs.2.2⟩⟩
  exact heq ▸ convex_optimalRepresentatives hS hconv

end OptimalRepresentativeSet

/-! ### 6. Two-Dimensional Representative Geometry -/

section TwoDimensionalGeometry

/-- Two-dimensional wedge characterization of optimal strictly positive representatives when
`scenLower S = ![1, 1]`. -/
theorem fin2_normalized_optimal_iff_between_lines {S : Set (Fin 2 → ℝ)}
    (hS : IsBoundedPosScenarioSet S) (hnorm : scenLower S = ![1, 1])
    {sTilde : Fin 2 → ℝ} (hsTilde : IsStrictlyPosVec sTilde) :
    clusterRatio sTilde S = optSingleRatio S ↔
      min (sTilde 0) ((scenUpper S 1 / scenUpper S 0) * sTilde 0) ≤ sTilde 1 ∧
      sTilde 1 ≤ max (sTilde 0) ((scenUpper S 1 / scenUpper S 0) * sTilde 0) := by
  have hl0 : scenLower S 0 = 1 := by rw [hnorm]; rfl
  have hl1 : scenLower S 1 = 1 := by rw [hnorm]; rfl
  have hu0 := hS.scenUpper_pos 0; have hu1 := hS.scenUpper_pos 1
  rcases le_total (scenUpper S 0) (scenUpper S 1) with hle | hge
  · have hiStar : (1 : Fin 2) ∈ argmaxSet (fun i ↦ scenUpper S i / scenLower S i) := by
      rw [mem_argmaxSet_iff_forall_le, Fin.forall_fin_two, hl0, hl1, div_one, div_one]
      exact ⟨hle, le_rfl⟩
    have hmul_ge : sTilde 0 ≤ (scenUpper S 1 / scenUpper S 0) * sTilde 0 := by
      simpa using mul_le_mul_of_nonneg_right ((one_le_div hu0).mpr hle) (hsTilde 0).le
    rw [min_eq_left hmul_ge, max_eq_right hmul_ge,
      clusterRatio_eq_optSingleRatio_iff_cone hS hiStar hsTilde, Fin.forall_fin_two,
      hl0, hl1, div_self hu1.ne', div_self one_ne_zero, one_mul]
    refine ⟨fun ⟨⟨h_lo, h_hi⟩, _⟩ ↦ ⟨h_hi, ?_⟩, fun ⟨h_lo, h_hi⟩ ↦ ⟨⟨?_, h_lo⟩, le_rfl, le_rfl⟩⟩
    · rw [div_mul_eq_mul_div, div_le_iff₀ hu1] at h_lo
      rw [div_mul_eq_mul_div, le_div_iff₀ hu0]; linarith
    · rw [div_mul_eq_mul_div, le_div_iff₀ hu0] at h_hi
      rw [div_mul_eq_mul_div, div_le_iff₀ hu1]; linarith
  · have hiStar : (0 : Fin 2) ∈ argmaxSet (fun i ↦ scenUpper S i / scenLower S i) := by
      rw [mem_argmaxSet_iff_forall_le, Fin.forall_fin_two, hl0, hl1, div_one, div_one]
      exact ⟨le_rfl, hge⟩
    have hmul_le : (scenUpper S 1 / scenUpper S 0) * sTilde 0 ≤ sTilde 0 := by
      simpa using mul_le_mul_of_nonneg_right ((div_le_one hu0).mpr hge) (hsTilde 0).le
    rw [min_eq_right hmul_le, max_eq_left hmul_le,
      clusterRatio_eq_optSingleRatio_iff_cone hS hiStar hsTilde, Fin.forall_fin_two,
      hl0, hl1, div_self hu0.ne', div_self one_ne_zero, one_mul]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨⟨le_rfl, le_rfl⟩, h⟩⟩

/-- Ray characterization of optimal strictly positive representatives for two-dimensional clusters
with equal coordinate bound ratios. -/
theorem fin2_equal_ratios_optimal_iff_ray {S : Set (Fin 2 → ℝ)}
    (hS : IsBoundedPosScenarioSet S)
    (hratio : scenUpper S 0 / scenLower S 0 = scenUpper S 1 / scenLower S 1)
    {sTilde : Fin 2 → ℝ} (hsTilde : IsStrictlyPosVec sTilde) :
    clusterRatio sTilde S = optSingleRatio S ↔
      sTilde 1 / scenLower S 1 = sTilde 0 / scenLower S 0 := by
  have hiStar : (0 : Fin 2) ∈ argmaxSet (fun i ↦ scenUpper S i / scenLower S i) := by
    rw [mem_argmaxSet_iff_forall_le, Fin.forall_fin_two, hratio]; exact ⟨le_rfl, le_rfl⟩
  have hu0 := hS.scenUpper_pos 0; have hl0 := hS.scenLower_pos 0; have hl1 := hS.scenLower_pos 1
  have hu_div : scenUpper S 1 / scenUpper S 0 = scenLower S 1 / scenLower S 0 := by
    rw [div_eq_div_iff hl0.ne' hl1.ne'] at hratio; rw [div_eq_div_iff hu0.ne' hl0.ne']; linarith
  rw [clusterRatio_eq_optSingleRatio_iff_cone hS hiStar hsTilde, Fin.forall_fin_two,
    div_self hu0.ne', div_self hl0.ne', one_mul, hu_div]
  constructor
  · rintro ⟨_, h_lo, h_hi⟩
    calc sTilde 1 / scenLower S 1
      _ = ((scenLower S 1 / scenLower S 0) * sTilde 0) / scenLower S 1 := by
            rw [le_antisymm h_hi h_lo]
      _ = (scenLower S 1 / scenLower S 1) * (sTilde 0 / scenLower S 0) := by ring
      _ = sTilde 0 / scenLower S 0 := by rw [div_self hl1.ne', one_mul]
  · intro heq
    have hs1 : sTilde 1 = (scenLower S 1 / scenLower S 0) * sTilde 0 := by
      calc sTilde 1 = (sTilde 0 / scenLower S 0) * scenLower S 1 := (div_eq_iff hl1.ne').mp heq
        _ = (scenLower S 1 / scenLower S 0) * sTilde 0 := by ring
    exact ⟨⟨le_rfl, le_rfl⟩, hs1.ge, hs1.le⟩

/-- Diagonal-segment characterization of optimal in-box representatives for two-dimensional
clusters with equal coordinate bound ratios. -/
theorem fin2_equal_ratios_optimal_iff_diagonal {S : Set (Fin 2 → ℝ)}
    (hS : IsBoundedPosScenarioSet S)
    (hratio : scenUpper S 0 / scenLower S 0 = scenUpper S 1 / scenLower S 1)
    {sTilde : Fin 2 → ℝ} (hl : scenLower S ≤ sTilde) (hu : sTilde ≤ scenUpper S) :
    clusterRatio sTilde S = optSingleRatio S ↔
      ∃ t ∈ Set.Icc (0 : ℝ) 1, sTilde = (1 - t) • scenLower S + t • scenUpper S := by
  have hsTilde : IsStrictlyPosVec sTilde := fun i ↦ (hS.scenLower_pos i).trans_le (hl i)
  constructor
  · intro hopt
    have hray := (fin2_equal_ratios_optimal_iff_ray hS hratio hsTilde).mp hopt
    have hl0 := hS.scenLower_pos 0; have hl1 := hS.scenLower_pos 1
    let c : ℝ := scenLower S 1 / scenLower S 0
    have hc_low : scenLower S 1 = c * scenLower S 0 := (div_mul_cancel₀ _ hl0.ne').symm
    have hc_up : scenUpper S 1 = c * scenUpper S 0 := by
      calc scenUpper S 1 = (scenUpper S 0 / scenLower S 0) * scenLower S 1 :=
            (div_eq_iff hl1.ne').mp hratio.symm
        _ = c * scenUpper S 0 := by dsimp only [c]; ring
    have hc_s : sTilde 1 = c * sTilde 0 := by
      calc sTilde 1 = (sTilde 0 / scenLower S 0) * scenLower S 1 := (div_eq_iff hl1.ne').mp hray
        _ = c * sTilde 0 := by dsimp only [c]; ring
    rcases (hS.scenLower_le_scenUpper 0).eq_or_lt with heq0 | hlt0
    · refine ⟨0, ⟨le_rfl, zero_le_one⟩, ?_⟩
      have hs0 : sTilde 0 = scenLower S 0 := le_antisymm ((hu 0).trans_eq heq0.symm) (hl 0)
      ext i; fin_cases i
      · change sTilde 0 = (1 - 0) * scenLower S 0 + 0 * scenUpper S 0; rw [hs0]; ring
      · change sTilde 1 = (1 - 0) * scenLower S 1 + 0 * scenUpper S 1
        rw [hc_s, hs0, hc_low]; ring
    · let t : ℝ := (sTilde 0 - scenLower S 0) / (scenUpper S 0 - scenLower S 0)
      have hden : 0 < scenUpper S 0 - scenLower S 0 := sub_pos.mpr hlt0
      have hcoord0 : (1 - t) * scenLower S 0 + t * scenUpper S 0 = sTilde 0 := by
        linarith [div_mul_cancel₀ (sTilde 0 - scenLower S 0) hden.ne']
      refine ⟨t, ⟨div_nonneg (sub_nonneg.mpr (hl 0)) hden.le,
        (div_le_one hden).mpr (sub_le_sub_right (hu 0) _)⟩, ?_⟩
      ext i; fin_cases i
      · exact hcoord0.symm
      · change sTilde 1 = (1 - t) * scenLower S 1 + t * scenUpper S 1
        rw [hc_s, hc_low, hc_up, ← hcoord0]; ring
  · rintro ⟨t, ht, rfl⟩
    have hlam : 1 - t ∈ Set.Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr ht.2, sub_le_self _ ht.1⟩
    have hconv : (1 - t) • scenLower S + t • scenUpper S =
        (1 - t) • scenLower S + (1 - (1 - t)) • scenUpper S := by rw [sub_sub_cancel]
    rw [hconv]; exact clusterRatio_convex_comb_eq_optSingleRatio hS hlam

end TwoDimensionalGeometry

end Papers.arxiv_2503_11484
