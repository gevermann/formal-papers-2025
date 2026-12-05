module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Katarzyna Rybarczyk, Małgorzata Sulkowska,
   "Modularity of preferential attachment graphs", arXiv:2501.06771,
   https://arxiv.org/abs/2501.06771. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_06771.Martingales

import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut

/-!
# Doob-Compensated Internal-Edge and Cut-Edge Martingales

This module formalizes the Doob-compensated discrete-time martingales on `PATrajectory M`
controlling the number of internal edges `e_{T_t}(S_t)` and cut edges
`e_{T_t}(S_t, (\tilde{V} \setminus S)_t)` in preferential attachment trees, together with their
explicit predictable conditional drift formulas in terms of `treeVolProcess` and their bounded
martingale increments, proved in Lean with standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2501.06771».treeInnerEdgeProcess`, `Papers.«arxiv-2501.06771».innerEdgeDrift`,
  `Papers.«arxiv-2501.06771».innerEdgeMartingale`,
  `Papers.«arxiv-2501.06771».martingale_innerEdgeMartingale`,
  `Papers.«arxiv-2501.06771».innerEdgeDrift_eq`,
  `Papers.«arxiv-2501.06771».abs_innerEdgeMartingale_sub_le`: Doob-compensated internal-edge
  martingale `\hat{X}_t`, explicit drift formula, and `δ_t^S` increment bound.
* `Papers.«arxiv-2501.06771».treeCutEdgeProcess`, `Papers.«arxiv-2501.06771».cutEdgeDrift`,
  `Papers.«arxiv-2501.06771».cutEdgeMartingale`,
  `Papers.«arxiv-2501.06771».martingale_cutEdgeMartingale`,
  `Papers.«arxiv-2501.06771».cutEdgeDrift_eq`,
  `Papers.«arxiv-2501.06771».abs_cutEdgeMartingale_sub_le`: Doob-compensated cut-edge martingale,
  explicit drift formula, and unit increment bound.

## Source correspondence

* `modularity_PA.tex`, Section 5 (`\label{sec:concentrations}`):
  `\label{lemma:X^t_martingale}` and the cut-edge martingale underlying
  `\label{thm:edges_between_concentration}`.
-/

public section

open MeasureTheory ProbabilityTheory Finset Set
open scoped ENNReal Graph

namespace Papers.arxiv_2501_06771

/-! ### General Doob-compensated martingale construction on clamped trajectories -/

private theorem indicator_one_mem_Icc {α : Type*} (A : Set α) (x : α) :
    0 ≤ A.indicator (1 : α → ℝ) x ∧ A.indicator (1 : α → ℝ) x ≤ 1 := by
  by_cases hx : x ∈ A <;> simp [hx]

private theorem paTree_prefixProj_congr {M k₁ k₂ : ℕ} (h : k₁ = k₂) (h₁ : k₁ ≤ M) (h₂ : k₂ ≤ M)
    (ω : PATrajectory M) (f : ∀ _k, Graph ℕ ℕ → ℝ) :
    f k₁ (paTree k₁ (paPrefixProj k₁ h₁ ω)) = f k₂ (paTree k₂ (paPrefixProj k₂ h₂ ω)) := by
  subst h; rfl

private theorem stronglyMeasurable_finset_sum_apply {Ω : Type*} {m : MeasurableSpace Ω}
    (s : Finset ℕ) {D : ℕ → Ω → ℝ} (hD : ∀ j ∈ s, StronglyMeasurable[m] (D j)) :
    StronglyMeasurable[m] (fun ω ↦ ∑ j ∈ s, D j ω) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [stronglyMeasurable_const]
  | insert a s ha ih =>
    have hfn : (fun ω ↦ ∑ j ∈ insert a s, D j ω) =
        fun ω ↦ D a ω + ∑ j ∈ s, D j ω := funext fun ω ↦ Finset.sum_insert ha
    rw [hfn]
    exact (hD a (Finset.mem_insert_self a s)).add
      (ih fun j hj ↦ hD j (Finset.mem_insert_of_mem hj))

private theorem martingale_doobCompensated {M : ℕ} {X : ℕ → PATrajectory M → ℝ}
    (hX_adp : StronglyAdapted (paFiltration M) X)
    (hX_clamp : ∀ t, X t = X (min (max t 1) M)) :
    let D : ℕ → PATrajectory M → ℝ := fun j ↦
      (paTreeMeasure M)[fun ω' ↦ X j ω' - X (j - 1) ω' | paFiltration M (j - 1)]
    Martingale
      (fun t ω ↦ X (min (max t 1) M) ω - ∑ j ∈ Finset.Icc 2 (min (max t 1) M), D j ω)
      (paFiltration M) (paTreeMeasure M) := by
  intro D
  let hatX : ℕ → PATrajectory M → ℝ := fun t ω ↦
    X (min (max t 1) M) ω - ∑ j ∈ Finset.Icc 2 (min (max t 1) M), D j ω
  have hadp : StronglyAdapted (paFiltration M) hatX := fun t ↦ by
    have hX_t : StronglyMeasurable[paFiltration M t] (X (min (max t 1) M)) := by
      rw [← hX_clamp t]; exact hX_adp t
    rcases eq_or_ne t 0 with rfl | ht0
    · have hempty : Finset.Icc 2 (min (max 0 1) M) = ∅ := Finset.Icc_eq_empty (by omega)
      have hfn : hatX 0 = X (min (max 0 1) M) := by ext ω; dsimp only [hatX]; rw [hempty]; simp
      rw [hfn]; exact hX_t
    · exact hX_t.sub (stronglyMeasurable_finset_sum_apply _ fun j hj ↦ by
        rw [Finset.mem_Icc] at hj
        exact stronglyMeasurable_condExp.mono ((paFiltration M).mono (by omega)))
  refine martingale_of_condExp_sub_eq_zero_nat hadp (fun _ ↦ Integrable.of_finite) fun t ↦ ?_
  rcases eq_or_ne M 0 with rfl | hM0
  · rw [show hatX (t + 1) - hatX t = 0 by ext ω; simp [hatX], condExp_zero]
  · rcases eq_or_ne t 0 with rfl | ht0
    · rw [show hatX 1 - hatX 0 = 0 by ext ω; simp [hatX], condExp_zero]
    · by_cases htM : t + 1 ≤ M
      · have hdiff : hatX (t + 1) - hatX t = (fun ω ↦ X (t + 1) ω - X t ω) - D (t + 1) := by
          ext ω; dsimp only [hatX, Pi.sub_apply]
          rw [show min (max t 1) M = t by omega, show min (max (t + 1) 1) M = t + 1 by omega,
            Finset.sum_Icc_succ_top (by omega : 2 ≤ t + 1)]; ring
        rw [hdiff]
        have hsub := condExp_sub (μ := paTreeMeasure M)
          (Integrable.of_finite : Integrable (fun ω ↦ X (t + 1) ω - X t ω) (paTreeMeasure M))
          (Integrable.of_finite : Integrable (D (t + 1)) (paTreeMeasure M)) (paFiltration M t)
        have hD : (paTreeMeasure M)[D (t + 1) | paFiltration M t] = D (t + 1) := by
          dsimp only [D]; rw [Nat.add_sub_cancel]
          exact condExp_of_stronglyMeasurable ((paFiltration M).le t)
            stronglyMeasurable_condExp Integrable.of_finite
        rw [eventuallyEq_paTreeMeasure_iff] at hsub ⊢
        rw [hsub, hD]; ext ω; dsimp only [D, Pi.sub_apply, Pi.zero_apply]
        rw [Nat.add_sub_cancel, sub_self]
      · have hzero : hatX (t + 1) - hatX t = 0 := by
          ext ω; dsimp only [hatX, Pi.sub_apply, Pi.zero_apply]
          rw [show min (max t 1) M = M by omega, show min (max (t + 1) 1) M = M by omega, sub_self]
        rw [hzero, condExp_zero]

/-! ### Internal-edge Doob martingale (`\label{lemma:X^t_martingale}`) -/

/-- Internal-edge process `X_t = e_{T_{t'}}(S_{t'})` on `PATrajectory M`, clamped to
`t' = min (max t 1) M`. -/
noncomputable def treeInnerEdgeProcess (M : ℕ) (S : Set ℕ) (t : ℕ) (ω : PATrajectory M) : ℝ :=
  ((paTree (min (max t 1) M)
      (paPrefixProj (min (max t 1) M) (Nat.min_le_right _ _) ω)).innerEdges
    (prefixSet S (min (max t 1) M)) : ℝ)

/-- Definitional unfolding of `treeInnerEdgeProcess`. -/
theorem treeInnerEdgeProcess_def (M : ℕ) (S : Set ℕ) (t : ℕ) (ω : PATrajectory M) :
    treeInnerEdgeProcess M S t ω =
      ((paTree (min (max t 1) M)
          (paPrefixProj (min (max t 1) M) (Nat.min_le_right _ _) ω)).innerEdges
        (prefixSet S (min (max t 1) M)) : ℝ) := by rw [treeInnerEdgeProcess]

/-- At horizon `M = 0`, `treeInnerEdgeProcess 0 S t ω = 0`. -/
@[simp, grind =]
theorem treeInnerEdgeProcess_zero_left (S : Set ℕ) (t : ℕ) (ω : PATrajectory 0) :
    treeInnerEdgeProcess 0 S t ω = 0 := by simp [treeInnerEdgeProcess_def]

/-- Evaluation of `treeInnerEdgeProcess M S t ω` for `1 ≤ t` and `t ≤ M`. -/
@[simp]
theorem treeInnerEdgeProcess_of_le {M t : ℕ} (ht1 : 1 ≤ t) (htM : t ≤ M) (S : Set ℕ)
    (ω : PATrajectory M) :
    treeInnerEdgeProcess M S t ω =
      ((paTree t (paPrefixProj t htM ω)).innerEdges (prefixSet S t) : ℝ) := by
  rw [treeInnerEdgeProcess_def]
  exact paTree_prefixProj_congr (by omega) _ htM ω (fun k G ↦ (G.innerEdges (prefixSet S k) : ℝ))

/-- Evaluation of `treeInnerEdgeProcess M S t ω` for `t ∈ Set.Icc 1 M`. -/
theorem treeInnerEdgeProcess_eq {M t : ℕ} (ht : t ∈ Set.Icc 1 M) (S : Set ℕ)
    (ω : PATrajectory M) :
    treeInnerEdgeProcess M S t ω =
      ((paTree t (paPrefixProj t ht.2 ω)).innerEdges (prefixSet S t) : ℝ) :=
  treeInnerEdgeProcess_of_le ht.1 ht.2 S ω

/-- At terminal time `t = M` (`1 ≤ M`), `treeInnerEdgeProcess M S M ω` evaluates internal edges on
`paTree M ω`. -/
theorem treeInnerEdgeProcess_self {M : ℕ} (hM : 1 ≤ M) (S : Set ℕ) (ω : PATrajectory M) :
    treeInnerEdgeProcess M S M ω = ((paTree M ω).innerEdges (prefixSet S M) : ℝ) := by
  rw [treeInnerEdgeProcess_of_le hM le_rfl, paPrefixProj_refl]

/-- Nonnegativity and trivial `≤ t` edge-count bound for `treeInnerEdgeProcess`
(`t ∈ Set.Icc 1 M`). -/
theorem treeInnerEdgeProcess_bounds {M t : ℕ} (ht : t ∈ Set.Icc 1 M) (S : Set ℕ)
    (ω : PATrajectory M) :
    0 ≤ treeInnerEdgeProcess M S t ω ∧ treeInnerEdgeProcess M S t ω ≤ (t : ℝ) := by
  rw [treeInnerEdgeProcess_eq ht]
  have hle : (paTree t (paPrefixProj t ht.2 ω)).innerEdges (prefixSet S t) ≤ t :=
    ((paTree t (paPrefixProj t ht.2 ω)).innerEdges_le_edgeCount (prefixSet S t)).trans_eq
      (edgeCount_paTree t _)
  exact ⟨by positivity, by exact_mod_cast hle⟩

/-- Predictable one-step internal-edge drift `D_j = E[X_j - X_{j-1} | ℱ_{j-1}]`. -/
noncomputable def innerEdgeDrift (M : ℕ) (S : Set ℕ) (j : ℕ) (ω : PATrajectory M) : ℝ :=
  (paTreeMeasure M)[fun ω' ↦
    treeInnerEdgeProcess M S j ω' - treeInnerEdgeProcess M S (j - 1) ω' |
      paFiltration M (j - 1)] ω

/-- Definitional unfolding of `innerEdgeDrift`. -/
theorem innerEdgeDrift_def (M : ℕ) (S : Set ℕ) (j : ℕ) (ω : PATrajectory M) :
    innerEdgeDrift M S j ω =
      (paTreeMeasure M)[fun ω' ↦
        treeInnerEdgeProcess M S j ω' - treeInnerEdgeProcess M S (j - 1) ω' |
          paFiltration M (j - 1)] ω := by rw [innerEdgeDrift]

/-- Doob-compensated internal-edge martingale `\hat{X}_t = X_{t'} - ∑_{j=2}^{t'} D_j`, clamped to
`t' = min (max t 1) M`. -/
noncomputable def innerEdgeMartingale (M : ℕ) (S : Set ℕ) (t : ℕ) (ω : PATrajectory M) : ℝ :=
  let t' := min (max t 1) M
  treeInnerEdgeProcess M S t' ω - ∑ j ∈ Finset.Icc 2 t', innerEdgeDrift M S j ω

/-- Definitional unfolding of `innerEdgeMartingale`. -/
theorem innerEdgeMartingale_def (M : ℕ) (S : Set ℕ) (t : ℕ) (ω : PATrajectory M) :
    innerEdgeMartingale M S t ω =
      treeInnerEdgeProcess M S (min (max t 1) M) ω -
        ∑ j ∈ Finset.Icc 2 (min (max t 1) M), innerEdgeDrift M S j ω := by
  rw [innerEdgeMartingale]

/-- At horizon `M = 0`, `innerEdgeMartingale 0 S t ω = 0`. -/
@[simp, grind =]
theorem innerEdgeMartingale_zero_left (S : Set ℕ) (t : ℕ) (ω : PATrajectory 0) :
    innerEdgeMartingale 0 S t ω = 0 := by simp [innerEdgeMartingale_def]

/-- Clamping at `t = 0`: `innerEdgeMartingale M S 0 = innerEdgeMartingale M S 1`. -/
theorem innerEdgeMartingale_zero_right (M : ℕ) (S : Set ℕ) :
    innerEdgeMartingale M S 0 = innerEdgeMartingale M S 1 := by
  ext ω; simp [innerEdgeMartingale_def]

/-- Stopping at horizon `M`: for `M ≤ t`,
`innerEdgeMartingale M S t = innerEdgeMartingale M S M`. -/
theorem innerEdgeMartingale_of_ge {M t : ℕ} (ht : M ≤ t) (S : Set ℕ) :
    innerEdgeMartingale M S t = innerEdgeMartingale M S M := by
  ext ω; rcases eq_or_ne M 0 with rfl | hM0; · simp
  rw [innerEdgeMartingale_def, innerEdgeMartingale_def,
    show min (max t 1) M = M by omega, show min (max M 1) M = M by omega]

/-- Explicit formula for `innerEdgeMartingale M S t ω` when `t ∈ Set.Icc 1 M`. -/
theorem innerEdgeMartingale_eq {M t : ℕ} (ht : t ∈ Set.Icc 1 M) (S : Set ℕ)
    (ω : PATrajectory M) :
    innerEdgeMartingale M S t ω =
      treeInnerEdgeProcess M S t ω - ∑ j ∈ Finset.Icc 2 t, innerEdgeDrift M S j ω := by
  rw [innerEdgeMartingale_def, show min (max t 1) M = t by have := ht.1; have := ht.2; omega]

/-- **Internal-Edge Martingale (`\label{lemma:X^t_martingale}`, part 1)**: `\hat{X}_t`
(`innerEdgeMartingale`) is a martingale with respect to `(paFiltration M, paTreeMeasure M)`. -/
theorem martingale_innerEdgeMartingale (M : ℕ) (S : Set ℕ) :
    Martingale (innerEdgeMartingale M S) (paFiltration M) (paTreeMeasure M) := by
  have hadp : StronglyAdapted (paFiltration M) (treeInnerEdgeProcess M S) := fun t ↦ by
    let k := min (max t 1) M
    have hfn : treeInnerEdgeProcess M S t = fun ω ↦
        ((paTree k (paPrefixProj k (Nat.min_le_right _ _) ω)).innerEdges (prefixSet S k) : ℝ) :=
      funext (treeInnerEdgeProcess_def M S t)
    rw [hfn]
    exact stronglyMeasurable_paFiltration_clamp M t
      (fun ω₀ ↦ ((paTree k ω₀).innerEdges (prefixSet S k) : ℝ))
  have hclamp : ∀ t, treeInnerEdgeProcess M S t =
      treeInnerEdgeProcess M S (min (max t 1) M) := fun t ↦ by
    ext ω; rw [treeInnerEdgeProcess_def, treeInnerEdgeProcess_def]
    exact paTree_prefixProj_congr (by omega) _ _ ω (fun k G ↦ (G.innerEdges (prefixSet S k) : ℝ))
  exact martingale_doobCompensated hadp hclamp

/-- `innerEdgeMartingale M S t` belongs to `L^2(paTreeMeasure M)` at every time `t`. -/
theorem memLp_innerEdgeMartingale (M : ℕ) (S : Set ℕ) (t : ℕ) :
    MemLp (innerEdgeMartingale M S t) 2 (paTreeMeasure M) := memLp_two_paTreeMeasure _

private noncomputable abbrev innerStepInd (S : Set ℕ) (t : ℕ) (ω₁ : PATrajectory (t + 1)) : ℝ :=
  (prefixSet S (t + 1)).indicator 1 ((ω₁ ⟨t, Nat.lt_succ_self t⟩).1 + 1)

private theorem treeInnerEdgeProcess_sub_eq {M t : ℕ} (ht1 : 1 ≤ t) (htM : t + 1 ≤ M)
    (S : Set ℕ) (ω : PATrajectory M) :
    treeInnerEdgeProcess M S (t + 1) ω - treeInnerEdgeProcess M S t ω =
      indDelta S (t + 1) * innerStepInd S t (paPrefixProj (t + 1) htM ω) := by
  rw [treeInnerEdgeProcess_of_le (by omega) htM,
    treeInnerEdgeProcess_of_le ht1 (Nat.le_of_succ_le htM)]
  conv_lhs =>
    rw [paPrefixProj_succ_eq_extend htM ω, prefixSet_def, innerEdges_paTree_extend]
  dsimp only [innerStepInd]
  simp only [← prefixSet_def, paPrefixProj_apply]; push_cast
  have hle : (ω ⟨t, lt_of_lt_of_le (Nat.lt_succ_self t) htM⟩).1 ≤ t :=
    Nat.lt_succ_iff.mp (ω ⟨t, lt_of_lt_of_le (Nat.lt_succ_self t) htM⟩).2
  by_cases hS : t + 1 ∈ S
  · by_cases haS : (ω ⟨t, lt_of_lt_of_le (Nat.lt_succ_self t) htM⟩).1 + 1 ∈ S
    · have ha : (ω ⟨t, lt_of_lt_of_le (Nat.lt_succ_self t) htM⟩).1 + 1 ∈ prefixSet S (t + 1) :=
        mem_prefixSet_iff.mpr ⟨haS, by omega, by omega⟩
      simp [hS, haS, hle, ha]
    · have ha : (ω ⟨t, lt_of_lt_of_le (Nat.lt_succ_self t) htM⟩).1 + 1 ∉ prefixSet S (t + 1) :=
        fun h ↦ haS (mem_prefixSet_iff.mp h).1
      simp [hS, haS, ha]
  · simp [hS]

/-- Explicit predictable drift formula `D_j = δ_j^S (Z_{j-1} + 1) / (2j - 1)` for
`j ∈ Set.Icc 2 M`. -/
theorem innerEdgeDrift_eq {M j : ℕ} (hj : j ∈ Set.Icc 2 M) (S : Set ℕ) (ω : PATrajectory M) :
    innerEdgeDrift M S j ω =
      indDelta S j * (treeVolProcess M S (j - 1) ω + 1) / (2 * (j : ℝ) - 1) := by
  obtain ⟨hj2, hjM⟩ := hj
  rcases j with _ | _ | m; · omega
  · omega
  have ht1 : 1 ≤ m + 1 := by omega
  have htM : (m + 1) + 1 ≤ M := hjM
  have ht : m + 1 ≤ M := Nat.le_of_succ_le htM
  rw [innerEdgeDrift_def]
  have hfn : (fun ω' ↦ treeInnerEdgeProcess M S (m + 2) ω' -
      treeInnerEdgeProcess M S (m + 1) ω') =
      fun ω' ↦ indDelta S (m + 2) * innerStepInd S (m + 1) (paPrefixProj (m + 2) htM ω') :=
    funext (treeInnerEdgeProcess_sub_eq ht1 htM S)
  rw [show m + 2 - 1 = m + 1 from rfl, hfn,
    condExp_paFiltration_succ_apply htM (fun ω₁ ↦ indDelta S (m + 2) * innerStepInd S (m + 1) ω₁) ω]
  set ω₀ := paPrefixProj (m + 1) ht ω
  have hexpect :
      (∑ a : Fin (m + 2), ((paStepWeight (m + 1) ω₀ a : ℝ) / (2 * ((m + 1 : ℕ) : ℝ) + 1)) *
        innerStepInd S (m + 1) (paTrajectoryExtend ω₀ a)) =
        (((paTree (m + 1) ω₀).volume (prefixSet S (m + 1)) : ℝ) + indDelta S (m + 2)) /
          (2 * ((m + 1 : ℕ) : ℝ) + 1) := by
    have hterm : ∀ a : Fin (m + 2),
        ((paStepWeight (m + 1) ω₀ a : ℝ) / (2 * ((m + 1 : ℕ) : ℝ) + 1)) *
          innerStepInd S (m + 1) (paTrajectoryExtend ω₀ a) =
          (prefixSet S (m + 2)).indicator (fun _ ↦ (paStepWeight (m + 1) ω₀ a : ℝ)) (a.1 + 1) /
            (2 * ((m + 1 : ℕ) : ℝ) + 1) := fun a ↦ by
      dsimp only [innerStepInd]; rw [paTrajectoryExtend_last]
      by_cases ha : a.1 + 1 ∈ prefixSet S (m + 2) <;> simp [ha]
    simp_rw [hterm, ← Finset.sum_div, sum_paStepWeight_indicator_prefixSet_succ]
  have hpull : (∑ a : Fin (m + 2), ((paStepWeight (m + 1) ω₀ a : ℝ) / (2 * ((m + 1 : ℕ) : ℝ) + 1)) *
      (indDelta S (m + 2) * innerStepInd S (m + 1) (paTrajectoryExtend ω₀ a))) =
      indDelta S (m + 2) *
        (∑ a : Fin (m + 2), ((paStepWeight (m + 1) ω₀ a : ℝ) / (2 * ((m + 1 : ℕ) : ℝ) + 1)) *
          innerStepInd S (m + 1) (paTrajectoryExtend ω₀ a)) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ ↦ by ring
  rw [hpull, hexpect, ← treeVolProcess_of_le ht1 ht S ω]
  have hid : indDelta S (m + 2) * (treeVolProcess M S (m + 1) ω + indDelta S (m + 2)) =
      indDelta S (m + 2) * (treeVolProcess M S (m + 1) ω + 1) := by
    linear_combination indDelta_sq S (m + 2)
  rw [← mul_div_assoc, hid, show 2 * ((m + 1 : ℕ) : ℝ) + 1 = 2 * ((m + 2 : ℕ) : ℝ) - 1 by
    push_cast; ring]

/-- Almost-everywhere version of `innerEdgeDrift_eq`. -/
theorem innerEdgeDrift_ae_eq {M j : ℕ} (hj : j ∈ Set.Icc 2 M) (S : Set ℕ) :
    innerEdgeDrift M S j =ᵐ[paTreeMeasure M]
      fun ω ↦ indDelta S j * (treeVolProcess M S (j - 1) ω + 1) / (2 * (j : ℝ) - 1) :=
  ae_of_all _ (innerEdgeDrift_eq hj S)

/-- **Internal-Edge Martingale (`\label{lemma:X^t_martingale}`, part 2)**: pointwise increment
bound `|\hat{X}_t - \hat{X}_{t-1}| ≤ δ_t^S` for `t ∈ Set.Icc 2 M`. -/
theorem abs_innerEdgeMartingale_sub_le {M t : ℕ} (ht : t ∈ Set.Icc 2 M) (S : Set ℕ)
    (ω : PATrajectory M) :
    |innerEdgeMartingale M S t ω - innerEdgeMartingale M S (t - 1) ω| ≤ indDelta S t := by
  obtain ⟨ht2, htM⟩ := ht
  rcases t with _ | _ | m; · omega
  · omega
  have hk1 : 1 ≤ m + 1 := by omega
  rw [show m + 2 - 1 = m + 1 from rfl, innerEdgeMartingale_eq ⟨by omega, htM⟩,
    innerEdgeMartingale_eq ⟨hk1, by omega⟩, Finset.sum_Icc_succ_top (by omega : 2 ≤ m + 2)]
  have hdiff : treeInnerEdgeProcess M S (m + 2) ω -
      (∑ j ∈ Finset.Icc 2 (m + 1), innerEdgeDrift M S j ω + innerEdgeDrift M S (m + 2) ω) -
      (treeInnerEdgeProcess M S (m + 1) ω - ∑ j ∈ Finset.Icc 2 (m + 1), innerEdgeDrift M S j ω) =
      (treeInnerEdgeProcess M S (m + 2) ω - treeInnerEdgeProcess M S (m + 1) ω) -
        innerEdgeDrift M S (m + 2) ω := by ring
  rw [hdiff, treeInnerEdgeProcess_sub_eq hk1 htM S ω, innerEdgeDrift_eq ⟨ht2, htM⟩ S ω,
    show m + 2 - 1 = m + 1 from rfl, mul_div_assoc, ← mul_sub, abs_mul,
    abs_of_nonneg (indDelta_nonneg S (m + 2))]
  have hind01 := indicator_one_mem_Icc (prefixSet S (m + 2))
    ((paPrefixProj (m + 2) htM ω ⟨m + 1, Nat.lt_succ_self (m + 1)⟩).1 + 1)
  have hvol_le := treeVolProcess_le_two_mul ⟨hk1, by omega⟩ S ω
  have hvol_nonneg := treeVolProcess_nonneg M S (m + 1) ω
  have hden_pos : 0 < 2 * ((m + 2 : ℕ) : ℝ) - 1 := by push_cast; linarith
  have hq0 : 0 ≤ (treeVolProcess M S (m + 1) ω + 1) / (2 * ((m + 2 : ℕ) : ℝ) - 1) :=
    div_nonneg (by linarith) hden_pos.le
  have hq1 : (treeVolProcess M S (m + 1) ω + 1) / (2 * ((m + 2 : ℕ) : ℝ) - 1) ≤ 1 :=
    (div_le_one hden_pos).mpr (by push_cast at hvol_le ⊢; linarith)
  have habs : |innerStepInd S (m + 1) (paPrefixProj (m + 2) htM ω) -
      (treeVolProcess M S (m + 1) ω + 1) / (2 * ((m + 2 : ℕ) : ℝ) - 1)| ≤ 1 :=
    abs_le.mpr ⟨by linarith, by linarith⟩
  exact (mul_le_mul_of_nonneg_left habs (indDelta_nonneg S (m + 2))).trans_eq (mul_one _)

/-- Almost-everywhere version of `abs_innerEdgeMartingale_sub_le`. -/
theorem abs_innerEdgeMartingale_sub_le_ae {M t : ℕ} (ht : t ∈ Set.Icc 2 M) (S : Set ℕ) :
    ∀ᵐ ω ∂(paTreeMeasure M),
      |innerEdgeMartingale M S t ω - innerEdgeMartingale M S (t - 1) ω| ≤ indDelta S t :=
  ae_of_all _ (abs_innerEdgeMartingale_sub_le ht S)

/-! ### Cut-edge Doob martingale (for `\label{thm:edges_between_concentration}`) -/

/-- Cut-edge process `Y_t = e_{T_{t'}}(S_{t'}, (\tilde{V} \setminus S)_{t'})` on `PATrajectory M`,
clamped to `t' = min (max t 1) M`. -/
noncomputable def treeCutEdgeProcess (M : ℕ) (S : Set ℕ) (t : ℕ) (ω : PATrajectory M) : ℝ :=
  ((paTree (min (max t 1) M)
      (paPrefixProj (min (max t 1) M) (Nat.min_le_right _ _) ω)).edgesBetween
    (prefixSet S (min (max t 1) M))
    (prefixSet (Set.Icc 1 M \ S) (min (max t 1) M)) : ℝ)

/-- Definitional unfolding of `treeCutEdgeProcess`. -/
theorem treeCutEdgeProcess_def (M : ℕ) (S : Set ℕ) (t : ℕ) (ω : PATrajectory M) :
    treeCutEdgeProcess M S t ω =
      ((paTree (min (max t 1) M)
          (paPrefixProj (min (max t 1) M) (Nat.min_le_right _ _) ω)).edgesBetween
        (prefixSet S (min (max t 1) M))
        (prefixSet (Set.Icc 1 M \ S) (min (max t 1) M)) : ℝ) := by rw [treeCutEdgeProcess]

/-- At horizon `M = 0`, `treeCutEdgeProcess 0 S t ω = 0`. -/
@[simp, grind =]
theorem treeCutEdgeProcess_zero_left (S : Set ℕ) (t : ℕ) (ω : PATrajectory 0) :
    treeCutEdgeProcess 0 S t ω = 0 := by simp [treeCutEdgeProcess_def]

/-- Evaluation of `treeCutEdgeProcess M S t ω` for `1 ≤ t` and `t ≤ M`. -/
@[simp]
theorem treeCutEdgeProcess_of_le {M t : ℕ} (ht1 : 1 ≤ t) (htM : t ≤ M) (S : Set ℕ)
    (ω : PATrajectory M) :
    treeCutEdgeProcess M S t ω =
      ((paTree t (paPrefixProj t htM ω)).edgesBetween
        (prefixSet S t) (prefixSet (Set.Icc 1 M \ S) t) : ℝ) := by
  rw [treeCutEdgeProcess_def]
  exact paTree_prefixProj_congr (by omega) _ htM ω
    (fun k G ↦ (G.edgesBetween (prefixSet S k) (prefixSet (Set.Icc 1 M \ S) k) : ℝ))

/-- Evaluation of `treeCutEdgeProcess M S t ω` for `t ∈ Set.Icc 1 M`. -/
theorem treeCutEdgeProcess_eq {M t : ℕ} (ht : t ∈ Set.Icc 1 M) (S : Set ℕ) (ω : PATrajectory M) :
    treeCutEdgeProcess M S t ω =
      ((paTree t (paPrefixProj t ht.2 ω)).edgesBetween
        (prefixSet S t) (prefixSet (Set.Icc 1 M \ S) t) : ℝ) :=
  treeCutEdgeProcess_of_le ht.1 ht.2 S ω

/-- At terminal time `t = M` (`1 ≤ M`), `treeCutEdgeProcess M S M ω` equals the cut-edge count
`e_{T_M}(S ∩ [1, M], [1, M] \ S)`. -/
theorem treeCutEdgeProcess_self {M : ℕ} (hM : 1 ≤ M) (S : Set ℕ) (ω : PATrajectory M) :
    treeCutEdgeProcess M S M ω =
      ((paTree M ω).edgesBetween (S ∩ Set.Icc 1 M) (Set.Icc 1 M \ S) : ℝ) := by
  rw [treeCutEdgeProcess_of_le hM le_rfl, paPrefixProj_refl, prefixSet_def,
    prefixSet_eq_self_of_subset Set.sdiff_subset]

/-- Nonnegativity and trivial `≤ t` edge-count bound for `treeCutEdgeProcess`
(`t ∈ Set.Icc 1 M`). -/
theorem treeCutEdgeProcess_bounds {M t : ℕ} (ht : t ∈ Set.Icc 1 M) (S : Set ℕ)
    (ω : PATrajectory M) :
    0 ≤ treeCutEdgeProcess M S t ω ∧ treeCutEdgeProcess M S t ω ≤ (t : ℝ) := by
  rw [treeCutEdgeProcess_eq ht]
  let G := paTree t (paPrefixProj t ht.2 ω)
  have hsub : prefixSet (Set.Icc 1 M \ S) t = V(G) \ prefixSet S t := by
    ext x
    simp only [G, vertexSet_paTree, mem_prefixSet_iff, Set.mem_sdiff, Set.mem_Icc]
    have htm := ht.2
    refine ⟨fun ⟨⟨⟨h1, _⟩, hxS⟩, _, hxt⟩ ↦ ⟨⟨h1, hxt⟩, fun ⟨hS, _⟩ ↦ hxS hS⟩,
      fun ⟨⟨h1, hxt⟩, hnot⟩ ↦ ⟨⟨⟨h1, hxt.trans htm⟩, fun hxS ↦ hnot ⟨hxS, h1, hxt⟩⟩, h1, hxt⟩⟩
  have hle : G.edgesBetween (prefixSet S t) (prefixSet (Set.Icc 1 M \ S) t) ≤ t := by
    have hpart := G.innerEdges_add_edgesBetween_add_innerEdges_compl (prefixSet S t)
    rw [edgeCount_paTree] at hpart; rw [hsub]; omega
  exact ⟨by positivity, by exact_mod_cast hle⟩

/-- Predictable one-step cut-edge drift `D_j^{cut} = E[Y_j - Y_{j-1} | ℱ_{j-1}]`. -/
noncomputable def cutEdgeDrift (M : ℕ) (S : Set ℕ) (j : ℕ) (ω : PATrajectory M) : ℝ :=
  (paTreeMeasure M)[fun ω' ↦
    treeCutEdgeProcess M S j ω' - treeCutEdgeProcess M S (j - 1) ω' |
      paFiltration M (j - 1)] ω

/-- Definitional unfolding of `cutEdgeDrift`. -/
theorem cutEdgeDrift_def (M : ℕ) (S : Set ℕ) (j : ℕ) (ω : PATrajectory M) :
    cutEdgeDrift M S j ω =
      (paTreeMeasure M)[fun ω' ↦
        treeCutEdgeProcess M S j ω' - treeCutEdgeProcess M S (j - 1) ω' |
          paFiltration M (j - 1)] ω := by rw [cutEdgeDrift]

/-- Doob-compensated cut-edge martingale `\hat{Y}_t = Y_{t'} - ∑_{j=2}^{t'} D_j^{cut}`, clamped to
`t' = min (max t 1) M`. -/
noncomputable def cutEdgeMartingale (M : ℕ) (S : Set ℕ) (t : ℕ) (ω : PATrajectory M) : ℝ :=
  let t' := min (max t 1) M
  treeCutEdgeProcess M S t' ω - ∑ j ∈ Finset.Icc 2 t', cutEdgeDrift M S j ω

/-- Definitional unfolding of `cutEdgeMartingale`. -/
theorem cutEdgeMartingale_def (M : ℕ) (S : Set ℕ) (t : ℕ) (ω : PATrajectory M) :
    cutEdgeMartingale M S t ω =
      treeCutEdgeProcess M S (min (max t 1) M) ω -
        ∑ j ∈ Finset.Icc 2 (min (max t 1) M), cutEdgeDrift M S j ω := by rw [cutEdgeMartingale]

/-- At horizon `M = 0`, `cutEdgeMartingale 0 S t ω = 0`. -/
@[simp, grind =]
theorem cutEdgeMartingale_zero_left (S : Set ℕ) (t : ℕ) (ω : PATrajectory 0) :
    cutEdgeMartingale 0 S t ω = 0 := by simp [cutEdgeMartingale_def]

/-- Clamping at `t = 0`: `cutEdgeMartingale M S 0 = cutEdgeMartingale M S 1`. -/
theorem cutEdgeMartingale_zero_right (M : ℕ) (S : Set ℕ) :
    cutEdgeMartingale M S 0 = cutEdgeMartingale M S 1 := by ext ω; simp [cutEdgeMartingale_def]

/-- Stopping at horizon `M`: for `M ≤ t`, `cutEdgeMartingale M S t = cutEdgeMartingale M S M`. -/
theorem cutEdgeMartingale_of_ge {M t : ℕ} (ht : M ≤ t) (S : Set ℕ) :
    cutEdgeMartingale M S t = cutEdgeMartingale M S M := by
  ext ω; rcases eq_or_ne M 0 with rfl | hM0; · simp
  rw [cutEdgeMartingale_def, cutEdgeMartingale_def,
    show min (max t 1) M = M by omega, show min (max M 1) M = M by omega]

/-- Explicit formula for `cutEdgeMartingale M S t ω` when `t ∈ Set.Icc 1 M`. -/
theorem cutEdgeMartingale_eq {M t : ℕ} (ht : t ∈ Set.Icc 1 M) (S : Set ℕ) (ω : PATrajectory M) :
    cutEdgeMartingale M S t ω =
      treeCutEdgeProcess M S t ω - ∑ j ∈ Finset.Icc 2 t, cutEdgeDrift M S j ω := by
  rw [cutEdgeMartingale_def, show min (max t 1) M = t by have := ht.1; have := ht.2; omega]

/-- `\hat{Y}_t` (`cutEdgeMartingale`) is a martingale with respect to
`(paFiltration M, paTreeMeasure M)`. -/
theorem martingale_cutEdgeMartingale (M : ℕ) (S : Set ℕ) :
    Martingale (cutEdgeMartingale M S) (paFiltration M) (paTreeMeasure M) := by
  have hadp : StronglyAdapted (paFiltration M) (treeCutEdgeProcess M S) := fun t ↦ by
    let k := min (max t 1) M
    have hfn : treeCutEdgeProcess M S t = fun ω ↦
        ((paTree k (paPrefixProj k (Nat.min_le_right _ _) ω)).edgesBetween
          (prefixSet S k) (prefixSet (Set.Icc 1 M \ S) k) : ℝ) :=
      funext (treeCutEdgeProcess_def M S t)
    rw [hfn]
    exact stronglyMeasurable_paFiltration_clamp M t
      (fun ω₀ ↦ ((paTree k ω₀).edgesBetween
        (prefixSet S k) (prefixSet (Set.Icc 1 M \ S) k) : ℝ))
  have hclamp : ∀ t, treeCutEdgeProcess M S t =
      treeCutEdgeProcess M S (min (max t 1) M) := fun t ↦ by
    ext ω; rw [treeCutEdgeProcess_def, treeCutEdgeProcess_def]
    exact paTree_prefixProj_congr (by omega) _ _ ω
      (fun k G ↦ (G.edgesBetween (prefixSet S k) (prefixSet (Set.Icc 1 M \ S) k) : ℝ))
  exact martingale_doobCompensated hadp hclamp

/-- `cutEdgeMartingale M S t` belongs to `L^2(paTreeMeasure M)` at every time `t`. -/
theorem memLp_cutEdgeMartingale (M : ℕ) (S : Set ℕ) (t : ℕ) :
    MemLp (cutEdgeMartingale M S t) 2 (paTreeMeasure M) := memLp_two_paTreeMeasure _

private noncomputable abbrev cutPrevInd (U : Set ℕ) (t : ℕ) (ω₁ : PATrajectory (t + 1)) : ℝ :=
  (prefixSet U t).indicator 1 ((ω₁ ⟨t, Nat.lt_succ_self t⟩).1 + 1)

private theorem treeCutEdgeProcess_sub_eq {M t : ℕ} (ht1 : 1 ≤ t) (htM : t + 1 ≤ M)
    (S : Set ℕ) (ω : PATrajectory M) :
    treeCutEdgeProcess M S (t + 1) ω - treeCutEdgeProcess M S t ω =
      indDelta S (t + 1) * cutPrevInd (Set.Icc 1 M \ S) t (paPrefixProj (t + 1) htM ω) +
        indDelta (Set.Icc 1 M \ S) (t + 1) * cutPrevInd S t (paPrefixProj (t + 1) htM ω) := by
  have hdisj : Disjoint S (Set.Icc 1 M \ S) := Set.disjoint_left.mpr fun _ hxS hxU ↦ hxU.2 hxS
  rw [treeCutEdgeProcess_of_le (by omega) htM,
    treeCutEdgeProcess_of_le ht1 (Nat.le_of_succ_le htM)]
  conv_lhs =>
    rw [paPrefixProj_succ_eq_extend htM ω, prefixSet_def S (t + 1),
      prefixSet_def (Set.Icc 1 M \ S) (t + 1),
      edgesBetween_paTree_extend_of_disjoint _ _ hdisj]
  dsimp only [cutPrevInd]
  simp only [← prefixSet_def, paPrefixProj_apply]; push_cast
  let idx : Fin M := ⟨t, lt_of_lt_of_le (Nat.lt_succ_self t) htM⟩
  by_cases hS : t + 1 ∈ S
  · have hU : t + 1 ∉ Set.Icc 1 M \ S := fun h ↦ h.2 hS
    by_cases ha : (ω idx).1 + 1 ∈ prefixSet (Set.Icc 1 M \ S) t
    · obtain ⟨⟨⟨_, hM⟩, hnotS⟩, _, hat⟩ := mem_prefixSet_iff.mp ha
      have h1 : (ω idx).1 < M := by omega
      have h2 : (ω idx).1 < t := by omega
      simp [idx, hS, hU, ha, hnotS, h1, h2]
    · have hneg : (ω idx).1 < M → (ω idx).1 + 1 ∉ S → t ≤ (ω idx).1 := fun hM hnotS ↦ by
        by_contra hnt
        exact ha (mem_prefixSet_iff.mpr ⟨⟨⟨by omega, by omega⟩, hnotS⟩, by omega, by omega⟩)
      simpa [idx, hS, hU, ha] using hneg
  · have hU : t + 1 ∈ Set.Icc 1 M \ S := ⟨⟨by omega, htM⟩, hS⟩
    by_cases ha : (ω idx).1 + 1 ∈ prefixSet S t
    · obtain ⟨haS, _, hat⟩ := mem_prefixSet_iff.mp ha
      have h2 : (ω idx).1 < t := by omega
      simp [idx, hS, hU, ha, haS, h2]
    · have hneg : (ω idx).1 + 1 ∈ S → t ≤ (ω idx).1 := fun haS ↦ by
        by_contra hnt
        exact ha (mem_prefixSet_iff.mpr ⟨haS, by omega, by omega⟩)
      simpa [idx, hS, hU, ha] using hneg

/-- Explicit predictable cut-edge drift formula for `j ∈ Set.Icc 2 M`:
`D_j^{cut} = δ_j^S Z_{j-1}(V \ S) / (2j - 1) + δ_j^{V \ S} Z_{j-1}(S) / (2j - 1)`. -/
theorem cutEdgeDrift_eq {M j : ℕ} (hj : j ∈ Set.Icc 2 M) (S : Set ℕ) (ω : PATrajectory M) :
    cutEdgeDrift M S j ω =
      indDelta S j * treeVolProcess M (Set.Icc 1 M \ S) (j - 1) ω / (2 * (j : ℝ) - 1) +
        indDelta (Set.Icc 1 M \ S) j * treeVolProcess M S (j - 1) ω / (2 * (j : ℝ) - 1) := by
  obtain ⟨hj2, hjM⟩ := hj
  rcases j with _ | _ | m; · omega
  · omega
  let U := Set.Icc 1 M \ S
  have ht1 : 1 ≤ m + 1 := by omega
  have htM : (m + 1) + 1 ≤ M := hjM
  have ht : m + 1 ≤ M := Nat.le_of_succ_le htM
  rw [cutEdgeDrift_def, show m + 2 - 1 = m + 1 from rfl]
  have hfn : (fun ω' ↦ treeCutEdgeProcess M S (m + 2) ω' - treeCutEdgeProcess M S (m + 1) ω') =
      fun ω' ↦ indDelta S (m + 2) * cutPrevInd U (m + 1) (paPrefixProj (m + 2) htM ω') +
        indDelta U (m + 2) * cutPrevInd S (m + 1) (paPrefixProj (m + 2) htM ω') :=
    funext (treeCutEdgeProcess_sub_eq ht1 htM S)
  rw [hfn, condExp_paFiltration_succ_apply htM
    (fun ω₁ ↦ indDelta S (m + 2) * cutPrevInd U (m + 1) ω₁ +
      indDelta U (m + 2) * cutPrevInd S (m + 1) ω₁) ω]
  set ω₀ := paPrefixProj (m + 1) ht ω
  have hexpect : ∀ A : Set ℕ,
      (∑ a : Fin (m + 2), ((paStepWeight (m + 1) ω₀ a : ℝ) / (2 * ((m + 1 : ℕ) : ℝ) + 1)) *
        cutPrevInd A (m + 1) (paTrajectoryExtend ω₀ a)) =
        ((paTree (m + 1) ω₀).volume (prefixSet A (m + 1)) : ℝ) /
          (2 * ((m + 1 : ℕ) : ℝ) + 1) := fun A ↦ by
    have hterm : ∀ a : Fin (m + 2),
        ((paStepWeight (m + 1) ω₀ a : ℝ) / (2 * ((m + 1 : ℕ) : ℝ) + 1)) *
          cutPrevInd A (m + 1) (paTrajectoryExtend ω₀ a) =
          (prefixSet A (m + 1)).indicator (fun _ ↦ (paStepWeight (m + 1) ω₀ a : ℝ)) (a.1 + 1) /
            (2 * ((m + 1 : ℕ) : ℝ) + 1) := fun a ↦ by
      dsimp only [cutPrevInd]; rw [paTrajectoryExtend_last]
      by_cases ha : a.1 + 1 ∈ prefixSet A (m + 1) <;> simp [ha]
    simp_rw [hterm, ← Finset.sum_div, sum_paStepWeight_indicator_prefixSet]
  have hlin : (∑ a : Fin (m + 2), ((paStepWeight (m + 1) ω₀ a : ℝ) / (2 * ((m + 1 : ℕ) : ℝ) + 1)) *
      (indDelta S (m + 2) * cutPrevInd U (m + 1) (paTrajectoryExtend ω₀ a) +
        indDelta U (m + 2) * cutPrevInd S (m + 1) (paTrajectoryExtend ω₀ a))) =
      indDelta S (m + 2) *
        (∑ a : Fin (m + 2), ((paStepWeight (m + 1) ω₀ a : ℝ) / (2 * ((m + 1 : ℕ) : ℝ) + 1)) *
          cutPrevInd U (m + 1) (paTrajectoryExtend ω₀ a)) +
      indDelta U (m + 2) *
        (∑ a : Fin (m + 2), ((paStepWeight (m + 1) ω₀ a : ℝ) / (2 * ((m + 1 : ℕ) : ℝ) + 1)) *
          cutPrevInd S (m + 1) (paTrajectoryExtend ω₀ a)) := by
    simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1 <;> refine Finset.sum_congr rfl fun a _ ↦ by ring
  rw [hlin, hexpect U, hexpect S, ← treeVolProcess_of_le ht1 ht U ω,
    ← treeVolProcess_of_le ht1 ht S ω,
    show 2 * ((m + 1 : ℕ) : ℝ) + 1 = 2 * ((m + 2 : ℕ) : ℝ) - 1 by push_cast; ring,
    mul_div_assoc, mul_div_assoc]

/-- Almost-everywhere version of `cutEdgeDrift_eq`. -/
theorem cutEdgeDrift_ae_eq {M j : ℕ} (hj : j ∈ Set.Icc 2 M) (S : Set ℕ) :
    cutEdgeDrift M S j =ᵐ[paTreeMeasure M] fun ω ↦
      indDelta S j * treeVolProcess M (Set.Icc 1 M \ S) (j - 1) ω / (2 * (j : ℝ) - 1) +
        indDelta (Set.Icc 1 M \ S) j * treeVolProcess M S (j - 1) ω / (2 * (j : ℝ) - 1) :=
  ae_of_all _ (cutEdgeDrift_eq hj S)

/-- Pointwise unit increment bound `|\hat{Y}_t - \hat{Y}_{t-1}| ≤ 1` for `t ∈ Set.Icc 2 M`. -/
theorem abs_cutEdgeMartingale_sub_le {M t : ℕ} (ht : t ∈ Set.Icc 2 M) (S : Set ℕ)
    (ω : PATrajectory M) :
    |cutEdgeMartingale M S t ω - cutEdgeMartingale M S (t - 1) ω| ≤ 1 := by
  obtain ⟨ht2, htM⟩ := ht
  obtain ⟨k, rfl⟩ : ∃ k, t = k + 1 := ⟨t - 1, by omega⟩
  have hk1 : 1 ≤ k := by omega
  rw [Nat.add_sub_cancel, cutEdgeMartingale_eq ⟨by omega, htM⟩,
    cutEdgeMartingale_eq ⟨hk1, by omega⟩, Finset.sum_Icc_succ_top ht2]
  have hdiff : treeCutEdgeProcess M S (k + 1) ω -
      (∑ j ∈ Finset.Icc 2 k, cutEdgeDrift M S j ω + cutEdgeDrift M S (k + 1) ω) -
      (treeCutEdgeProcess M S k ω - ∑ j ∈ Finset.Icc 2 k, cutEdgeDrift M S j ω) =
      (treeCutEdgeProcess M S (k + 1) ω - treeCutEdgeProcess M S k ω) -
        cutEdgeDrift M S (k + 1) ω := by ring
  rw [hdiff, treeCutEdgeProcess_sub_eq hk1 htM S ω, cutEdgeDrift_eq ⟨ht2, htM⟩ S ω,
    Nat.add_sub_cancel]
  have hU_ind : ∀ A : Set ℕ, 0 ≤ cutPrevInd A k (paPrefixProj (k + 1) htM ω) ∧
      cutPrevInd A k (paPrefixProj (k + 1) htM ω) ≤ 1 := fun A ↦
    indicator_one_mem_Icc (prefixSet A k)
      ((paPrefixProj (k + 1) htM ω ⟨k, Nat.lt_succ_self k⟩).1 + 1)
  have hden_pos : 0 < 2 * ((k + 1 : ℕ) : ℝ) - 1 := by push_cast; linarith
  have hvol_01 : ∀ A : Set ℕ,
      0 ≤ treeVolProcess M A k ω / (2 * ((k + 1 : ℕ) : ℝ) - 1) ∧
        treeVolProcess M A k ω / (2 * ((k + 1 : ℕ) : ℝ) - 1) ≤ 1 := fun A ↦ by
    have h0 := treeVolProcess_nonneg M A k ω
    have hle := treeVolProcess_le_two_mul ⟨hk1, by omega⟩ A ω
    exact ⟨div_nonneg h0 hden_pos.le, (div_le_one hden_pos).mpr (by push_cast at hle ⊢; linarith)⟩
  by_cases hS : k + 1 ∈ S
  · have hU : k + 1 ∉ Set.Icc 1 M \ S := fun h ↦ h.2 hS
    rw [indDelta_of_mem hS, indDelta_of_notMem hU]
    simp only [one_mul, zero_mul, zero_div, add_zero]
    have h1 := hU_ind (Set.Icc 1 M \ S); have h2 := hvol_01 (Set.Icc 1 M \ S)
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · have hU : k + 1 ∈ Set.Icc 1 M \ S := ⟨⟨by omega, htM⟩, hS⟩
    rw [indDelta_of_notMem hS, indDelta_of_mem hU]
    simp only [one_mul, zero_mul, zero_div, zero_add]
    have h1 := hU_ind S; have h2 := hvol_01 S
    exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Almost-everywhere version of `abs_cutEdgeMartingale_sub_le`. -/
theorem abs_cutEdgeMartingale_sub_le_ae {M t : ℕ} (ht : t ∈ Set.Icc 2 M) (S : Set ℕ) :
    ∀ᵐ ω ∂(paTreeMeasure M),
      |cutEdgeMartingale M S t ω - cutEdgeMartingale M S (t - 1) ω| ≤ 1 :=
  ae_of_all _ (abs_cutEdgeMartingale_sub_le ht S)

end Papers.arxiv_2501_06771
