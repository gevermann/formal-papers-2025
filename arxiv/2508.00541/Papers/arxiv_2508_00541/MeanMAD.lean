module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Panayotis P. Papavassilopoulos, Grani A.
   Hanasusanto, Yijie Wang, "A Distributionally Robust Optimization Approach to Quick Response
   Models under Demand Uncertainty", arXiv:2508.00541, https://arxiv.org/abs/2508.00541.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_00541.Model

import Mathlib.Basic.Real.Basic

/-!
# Mean–MAD Distributionally Robust Quick-Response Reduction and Closed-Form Policy

This module formalizes the moment-based distributionally robust quick-response problem under the
Ben–Tal–Hochman mean–MAD ambiguity set for `arXiv:2508.00541`, establishing both the reduction to
a six-point discrete candidate program and the closed-form nine-branch threshold policy, together
with formal counterexamples documenting two statement refinements.

All declarations live in `namespace Papers.arxiv_2508_00541` under standard Lean axioms.

## Main declarations

- **Three-point extremal reduction and discrete candidate equivalence**:
  `isLeast_expectedProfit_meanMADAmbiguity`, `worstCaseProfit_meanMADAmbiguity_eq`,
  `expectedProfit_meanMADThreePointMeasure_eq_meanMADObj`, `worstCaseProfit_eq_meanMADObj`,
  `exists_mem_meanMADCandidateSet_ge`, `isGreatest_worstCaseProfit_demandPolicySet_of_candidateSet`,
  `exists_isGreatest_meanMAD_demandPolicySet`, `sSup_worstCaseProfit_demandPolicySet_eq_meanMAD`,
  `sSup_worstCaseProfit_intervalPolicySet_zero_eq_meanMAD`,
  `meanMAD_intervalPolicySet_counterexample`.
- **Six-candidate evaluations and stage-one comparisons**:
  `meanMADObj_dl_dl`, `meanMADObj_dm_dl`, `meanMADObj_dm_dm`, `meanMADObj_du_dl`,
  `meanMADObj_du_dm`, `meanMADObj_du_du`, `meanMADObj_dm_dm_sub_dm_dl`,
  `meanMADObj_du_du_sub_du_dm`, `meanMADObj_du_dm_sub_du_dl`.
- **Closed-form threshold policy, regime branches, and optimality**:
  `meanMADClosedFormPolicy`, `meanMADClosedFormPolicy_def`, `meanMADClosedFormPolicy_apply`,
  `meanMADClosedFormPolicy_mem_candidateSet`, `meanMADClosedFormPolicy_mem_demandPolicySet`,
  `meanMADClosedFormPolicy_case1a`, `meanMADClosedFormPolicy_case1b`,
  `meanMADClosedFormPolicy_case1c`, `meanMADClosedFormPolicy_case2a`,
  `meanMADClosedFormPolicy_case2b`, `meanMADClosedFormPolicy_case2c`,
  `meanMADClosedFormPolicy_case3a`, `meanMADClosedFormPolicy_case3b`,
  `meanMADClosedFormPolicy_case3c`, `le_meanMADObj_meanMADClosedFormPolicy`,
  `isGreatest_meanMADClosedFormPolicy_candidateSet`, `isGreatest_meanMADClosedFormPolicy`,
  `worstCaseProfit_le_meanMADClosedFormPolicy`,
  `isGreatest_meanMADClosedFormPolicy_intervalPolicySet_zero`,
  `meanMAD_closed_form_case1_printed_counterexample`.

## Source correspondence

In `main.tex` (`arXiv:2508.00541`):
- `\label{prop:DRO_mean_MAD_equiv}`, `\eqref{eq:three_probs}`, `\eqref{eq:mean-MAD}`,
  `\eqref{eq:finite_solutions}`: `isLeast_expectedProfit_meanMADAmbiguity`,
  `worstCaseProfit_meanMADAmbiguity_eq`, `expectedProfit_meanMADThreePointMeasure_eq_meanMADObj`,
  `worstCaseProfit_eq_meanMADObj`, `exists_mem_meanMADCandidateSet_ge`,
  `exists_isGreatest_meanMAD_demandPolicySet`, `sSup_worstCaseProfit_demandPolicySet_eq_meanMAD`,
  `sSup_worstCaseProfit_intervalPolicySet_zero_eq_meanMAD`.
- `\label{thm:closed_form}`: `meanMADObj_dl_dl`, `meanMADObj_dm_dl`, `meanMADObj_dm_dm`,
  `meanMADObj_du_dl`, `meanMADObj_du_dm`, `meanMADObj_du_du`, `meanMADClosedFormPolicy`,
  `meanMADClosedFormPolicy_case1a`–`meanMADClosedFormPolicy_case3c`,
  `isGreatest_meanMADClosedFormPolicy_candidateSet`, `isGreatest_meanMADClosedFormPolicy`.

## Formalization Notes

Two statement refinements relative to the literal display text in `arXiv:2508.00541` are
established and accompanied by concrete counterexamples (see `README.md#formalization-notes`):
1. **Demand-scaled policy domain when `0 < yl`**: `\eqref{eq:DRO}` writes the outer constraint as
   `x, q ∈ [yl, yu]` (`intervalPolicySet yl yu`), whereas the proof of
   `\label{prop:DRO_mean_MAD_equiv}` explicitly assumes `d_yl ≤ q ≤ x ≤ d_yu`
   (`demandPolicySet p yl yu`) and reduces to `x, q ∈ {d_yl, d_μ, d_yu}`. When `yl = 0`, clamping
   ensures both domains share the same optimal value
   (`sSup_worstCaseProfit_intervalPolicySet_zero_eq_meanMAD`); when `0 < yl`, the candidate set can
   be disjoint from `intervalPolicySet yl yu` with strictly different suprema (`11 / 50` vs
   `13 / 50`), witnessed by `meanMAD_intervalPolicySet_counterexample`.
2. **Case 1(a)–(b) threshold in `\label{thm:closed_form}`**: comparing `(d_yu, d_yu)` against
   `(d_μ, d_μ)` yields difference `(w_yu * p - (c_m + c)) * (d_yu - d_μ)` via the moment identity
   `w_yl * (d_μ - d_yl) = w_yu * (d_yu - d_μ)`, so the exact threshold between `(d_yu, d_yu)` and
   `(d_μ, d_μ)` is `w_yu * p` rather than the printed `w_yl * p` (which agrees only when
   `μ = (yl + yu) / 2`). `meanMADClosedFormPolicy` uses `w_yu * p`, and
   `meanMAD_closed_form_case1_printed_counterexample` exhibits a strictly valid asymmetric
   instance satisfying both `(w_yl + w_μ) * c ≤ w_yu * δ` and `c_m + c ≤ w_yl * p` where
   `(d_μ, d_μ)` strictly outperforms `(d_yu, d_yu)`.
-/

public section

open scoped ENNReal

namespace Papers.arxiv_2508_00541

/-! ### 1. Three-Point Extremal Reduction and Six-Point Candidate Equivalence -/

/-- For any feasible stage-1 policy `q ≤ x` under `0 ≤ c + δ ≤ p` and Ben–Tal–Hochman feasibility
on `[yl, yu]`, the three-point measure `Optimization.meanMADThreePointMeasure yl yu μ σ` attains
the least expected profit over `Optimization.meanMADAmbiguity yl yu μ σ`. -/
theorem isLeast_expectedProfit_meanMADAmbiguity {p c_m c δ yl μ yu σ x q : ℝ}
    (hylμ : yl < μ) (hμyu : μ < yu) (hσ0 : 0 ≤ σ)
    (hσub : σ / (2 * (μ - yl)) + σ / (2 * (yu - μ)) ≤ 1)
    (hcδ : 0 ≤ c + δ) (hp : c + δ ≤ p) (hqx : q ≤ x) :
    IsLeast ((fun Q : MeasureTheory.Measure ℝ ↦ expectedProfit p c_m c δ x q Q) ''
        Optimization.meanMADAmbiguity yl yu μ σ)
      (expectedProfit p c_m c δ x q (Optimization.meanMADThreePointMeasure yl yu μ σ)) := by
  rw [expectedProfit_def]
  exact Optimization.isLeast_integral_meanMADAmbiguity_of_concaveOn hylμ hμyu hσ0 hσub
    (concaveOn_profitFun_Icc hqx hcδ hp yl yu)

/-- Under `q ≤ x`, `0 ≤ c + δ ≤ p`, and Ben–Tal–Hochman feasibility, the worst-case expected
profit over `Optimization.meanMADAmbiguity yl yu μ σ` equals the expected profit under
`Optimization.meanMADThreePointMeasure yl yu μ σ`. -/
theorem worstCaseProfit_meanMADAmbiguity_eq {p c_m c δ yl μ yu σ x q : ℝ}
    (hylμ : yl < μ) (hμyu : μ < yu) (hσ0 : 0 ≤ σ)
    (hσub : σ / (2 * (μ - yl)) + σ / (2 * (yu - μ)) ≤ 1)
    (hcδ : 0 ≤ c + δ) (hp : c + δ ≤ p) (hqx : q ≤ x) :
    worstCaseProfit p c_m c δ (Optimization.meanMADAmbiguity yl yu μ σ) x q =
      expectedProfit p c_m c δ x q (Optimization.meanMADThreePointMeasure yl yu μ σ) := by
  rw [worstCaseProfit_apply]
  exact (isLeast_expectedProfit_meanMADAmbiguity hylμ hμyu hσ0 hσub hcδ hp hqx).csInf_eq

/-- On `demandPolicySet p yl yu`, expected profit under the extremal three-point measure
`Optimization.meanMADThreePointMeasure yl yu μ σ` coincides with the reduced objective
`meanMADObj p c_m c δ yl μ yu σ x q`. -/
theorem expectedProfit_meanMADThreePointMeasure_eq_meanMADObj {p c_m c δ yl μ yu σ x q : ℝ}
    (hylμ : yl < μ) (hμyu : μ < yu) (hσ0 : 0 ≤ σ)
    (hσub : σ / (2 * (μ - yl)) + σ / (2 * (yu - μ)) ≤ 1)
    (hxq : (x, q) ∈ demandPolicySet p yl yu) :
    expectedProfit p c_m c δ x q (Optimization.meanMADThreePointMeasure yl yu μ σ) =
      meanMADObj p c_m c δ yl μ yu σ x q := by
  rw [mem_demandPolicySet_iff] at hxq
  rcases hxq with ⟨⟨_, hxu⟩, ⟨hql, _⟩, hqx⟩
  rw [expectedProfit_apply,
    Optimization.integral_meanMADThreePointMeasure hylμ hμyu hσ0 hσub (profitFun p c_m c δ x q),
    profitFun_of_le hqx hql, profitFun_of_ge hqx hxu, meanMADObj_apply,
    Optimization.meanMADWeights_zero, Optimization.meanMADWeights_one,
    Optimization.meanMADWeights_two]

/-- On `demandPolicySet p yl yu`, worst-case expected profit over
`Optimization.meanMADAmbiguity yl yu μ σ` equals `meanMADObj p c_m c δ yl μ yu σ x q`. -/
theorem worstCaseProfit_eq_meanMADObj {p c_m c δ yl μ yu σ x q : ℝ}
    (hylμ : yl < μ) (hμyu : μ < yu) (hσ0 : 0 ≤ σ)
    (hσub : σ / (2 * (μ - yl)) + σ / (2 * (yu - μ)) ≤ 1)
    (hcδ : 0 ≤ c + δ) (hp : c + δ ≤ p) (hxq : (x, q) ∈ demandPolicySet p yl yu) :
    worstCaseProfit p c_m c δ (Optimization.meanMADAmbiguity yl yu μ σ) x q =
      meanMADObj p c_m c δ yl μ yu σ x q := by
  have hqx : q ≤ x := (mem_demandPolicySet_iff.mp hxq).2.2
  rw [worstCaseProfit_meanMADAmbiguity_eq hylμ hμyu hσ0 hσub hcδ hp hqx,
    expectedProfit_meanMADThreePointMeasure_eq_meanMADObj hylμ hμyu hσ0 hσub hxq]

private lemma affine_le_endpoint_Icc (a b L U t : ℝ) (ht : t ∈ Set.Icc L U) :
    a * t + b ≤ a * L + b ∨ a * t + b ≤ a * U + b := by
  rcases le_total 0 a with ha | ha
  · exact Or.inr (by nlinarith [ht.2])
  · exact Or.inl (by nlinarith [ht.1])

private lemma bilinear_le_triangle_vertex (α β γ L U x q : ℝ)
    (hLq : L ≤ q) (hqx : q ≤ x) (hxU : x ≤ U) :
    ∃ v ∈ ({(L, L), (U, L), (U, U)} : Set (ℝ × ℝ)),
      α * x + β * q + γ ≤ α * v.1 + β * v.2 + γ := by
  have hq : β * q + (α * x + γ) ≤ β * L + (α * x + γ) ∨
      β * q + (α * x + γ) ≤ β * x + (α * x + γ) :=
    affine_le_endpoint_Icc β (α * x + γ) L x q ⟨hLq, hqx⟩
  rcases hq with hqL | hqx'
  · rcases affine_le_endpoint_Icc α (β * L + γ) L U x ⟨hLq.trans hqx, hxU⟩ with hxL | hxU'
    · exact ⟨(L, L), by simp, by linarith⟩
    · exact ⟨(U, L), by simp, by linarith⟩
  · rcases affine_le_endpoint_Icc (α + β) γ L U x ⟨hLq.trans hqx, hxU⟩ with hxL | hxU'
    · exact ⟨(L, L), by simp, by linarith⟩
    · exact ⟨(U, U), by simp, by linarith⟩

private lemma bilinear_le_rect_vertex (α β γ L₁ U₁ L₂ U₂ x q : ℝ)
    (hx : x ∈ Set.Icc L₁ U₁) (hq : q ∈ Set.Icc L₂ U₂) :
    ∃ v ∈ ({(L₁, L₂), (U₁, L₂), (L₁, U₂), (U₁, U₂)} : Set (ℝ × ℝ)),
      α * x + β * q + γ ≤ α * v.1 + β * v.2 + γ := by
  rcases affine_le_endpoint_Icc β (α * x + γ) L₂ U₂ q hq with hqL | hqU
  · rcases affine_le_endpoint_Icc α (β * L₂ + γ) L₁ U₁ x hx with hxL | hxU
    · exact ⟨(L₁, L₂), by simp, by linarith⟩
    · exact ⟨(U₁, L₂), by simp, by linarith⟩
  · rcases affine_le_endpoint_Icc α (β * U₂ + γ) L₁ U₁ x hx with hxL | hxU
    · exact ⟨(L₁, U₂), by simp, by linarith⟩
    · exact ⟨(U₁, U₂), by simp, by linarith⟩

/-- Extreme-point reduction on `demandPolicySet p yl yu`: splitting `(x, q)` across the three
realization regions `d_μ < q`, `q ≤ d_μ ≤ x`, and `x < d_μ` where `meanMADObj` is affine shows
every policy in `demandPolicySet p yl yu` is dominated by one of the six demand pairs in
`meanMADCandidateSet p yl μ yu`. -/
theorem exists_mem_meanMADCandidateSet_ge {p c_m c δ yl μ yu σ : ℝ}
    (hp1 : p ≤ 1) (hylμ : yl ≤ μ) (hμyu : μ ≤ yu) :
    ∀ xq ∈ demandPolicySet p yl yu, ∃ xqStar ∈ meanMADCandidateSet p yl μ yu,
      meanMADObj p c_m c δ yl μ yu σ xq.1 xq.2 ≤
        meanMADObj p c_m c δ yl μ yu σ xqStar.1 xqStar.2 := by
  let dl := realizedDemand p yl
  let dm := realizedDemand p μ
  let du := realizedDemand p yu
  let w := Optimization.meanMADWeights yl yu μ σ
  have hdl_dm : dl ≤ dm := realizedDemand_mono hp1 hylμ
  have hdm_du : dm ≤ du := realizedDemand_mono hp1 hμyu
  rintro ⟨x, q⟩ hxq
  rw [mem_demandPolicySet_iff] at hxq
  rcases hxq with ⟨⟨_, hxu⟩, ⟨hql, _⟩, hqx⟩
  change x ≤ du at hxu
  change dl ≤ q at hql
  by_cases hreg1 : dm < q
  · have hform : ∀ x' q', dm ≤ q' → q' ≤ x' →
        meanMADObj p c_m c δ yl μ yu σ x' q' =
          (w 2 * (p - (c + δ) - c_m) - (w 0 + w 1) * c_m) * x' +
            (w 2 * δ - (w 0 + w 1) * c) * q' +
            (w 0 * p * dl + w 1 * p * dm) := by
      intro x' q' hdm_q' hq'x'
      rw [meanMADObj_apply, profitFun_of_le hq'x' hdm_q', profitPiece1_apply, profitPiece1_apply,
        profitPiece3_apply]
      dsimp only [w, dl, dm]
      ring
    obtain ⟨v, hv, hle⟩ := bilinear_le_triangle_vertex
      (w 2 * (p - (c + δ) - c_m) - (w 0 + w 1) * c_m) (w 2 * δ - (w 0 + w 1) * c)
      (w 0 * p * dl + w 1 * p * dm) dm du x q hreg1.le hqx hxu
    rw [← hform x q hreg1.le hqx] at hle
    rcases hv with rfl | rfl | rfl
    · exact ⟨(dm, dm), by simp [dm], hle.trans_eq (hform dm dm le_rfl le_rfl).symm⟩
    · exact ⟨(du, dm), by simp [dm, du, hdm_du], hle.trans_eq (hform du dm le_rfl hdm_du).symm⟩
    · exact ⟨(du, du), by simp [du], hle.trans_eq (hform du du hdm_du le_rfl).symm⟩
  · push Not at hreg1
    by_cases hreg2 : dm ≤ x
    · have hform : ∀ x' q', q' ≤ dm → dm ≤ x' →
          meanMADObj p c_m c δ yl μ yu σ x' q' =
            (w 2 * (p - (c + δ) - c_m) - (w 0 + w 1) * c_m) * x' +
              ((w 1 + w 2) * δ - w 0 * c) * q' +
              (w 0 * p * dl + w 1 * (p - (c + δ)) * dm) := by
        intro x' q' hq'dm hdmx'
        rw [meanMADObj_apply, profitFun_of_mem_Icc hq'dm hdmx', profitPiece1_apply,
          profitPiece2_apply, profitPiece3_apply]
        dsimp only [w, dl, dm]
        ring
      obtain ⟨v, hv, hle⟩ := bilinear_le_rect_vertex
        (w 2 * (p - (c + δ) - c_m) - (w 0 + w 1) * c_m) ((w 1 + w 2) * δ - w 0 * c)
        (w 0 * p * dl + w 1 * (p - (c + δ)) * dm) dm du dl dm x q ⟨hreg2, hxu⟩ ⟨hql, hreg1⟩
      rw [← hform x q hreg1 hreg2] at hle
      rcases hv with rfl | rfl | rfl | rfl
      · exact ⟨(dm, dl), by simp [dl, dm, hdl_dm], hle.trans_eq (hform dm dl hdl_dm le_rfl).symm⟩
      · exact ⟨(du, dl), by simp [dl, du, hdl_dm.trans hdm_du],
          hle.trans_eq (hform du dl hdl_dm hdm_du).symm⟩
      · exact ⟨(dm, dm), by simp [dm], hle.trans_eq (hform dm dm le_rfl le_rfl).symm⟩
      · exact ⟨(du, dm), by simp [dm, du, hdm_du], hle.trans_eq (hform du dm le_rfl hdm_du).symm⟩
    · push Not at hreg2
      have hform : ∀ x' q', q' ≤ x' → x' ≤ dm →
          meanMADObj p c_m c δ yl μ yu σ x' q' =
            ((w 1 + w 2) * (p - (c + δ) - c_m) - w 0 * c_m) * x' +
              ((w 1 + w 2) * δ - w 0 * c) * q' +
              w 0 * p * dl := by
        intro x' q' hq'x' hx'dm
        rw [meanMADObj_apply, profitFun_of_ge hq'x' hx'dm, profitPiece1_apply, profitPiece3_apply]
        dsimp only [w, dl]
        ring
      obtain ⟨v, hv, hle⟩ := bilinear_le_triangle_vertex
        ((w 1 + w 2) * (p - (c + δ) - c_m) - w 0 * c_m) ((w 1 + w 2) * δ - w 0 * c)
        (w 0 * p * dl) dl dm x q hql hqx hreg2.le
      rw [← hform x q hqx hreg2.le] at hle
      rcases hv with rfl | rfl | rfl
      · exact ⟨(dl, dl), by simp [dl], hle.trans_eq (hform dl dl le_rfl hdl_dm).symm⟩
      · exact ⟨(dm, dl), by simp [dl, dm, hdl_dm], hle.trans_eq (hform dm dl hdl_dm le_rfl).symm⟩
      · exact ⟨(dm, dm), by simp [dm], hle.trans_eq (hform dm dm le_rfl le_rfl).symm⟩

private lemma exists_max_of_insert {α : Type*} (f : α → ℝ) (a : α) {s : Set α}
    (hs : ∃ b ∈ s, ∀ x ∈ s, f x ≤ f b) :
    ∃ b ∈ insert a s, ∀ x ∈ insert a s, f x ≤ f b := by
  obtain ⟨b, hb, hmax⟩ := hs
  rcases le_total (f a) (f b) with hab | hba
  · refine ⟨b, Set.mem_insert_of_mem a hb, fun x hx ↦ ?_⟩
    rcases Set.mem_insert_iff.mp hx with rfl | hxs
    · exact hab
    · exact hmax x hxs
  · refine ⟨a, Set.mem_insert a s, fun x hx ↦ ?_⟩
    rcases Set.mem_insert_iff.mp hx with rfl | hxs
    · exact le_rfl
    · exact (hmax x hxs).trans hba

private lemma exists_isGreatest_meanMADCandidateSet {p c_m c δ yl μ yu σ : ℝ}
    (hp1 : p ≤ 1) (hylμ : yl ≤ μ) (hμyu : μ ≤ yu) :
    ∃ xqStar ∈ meanMADCandidateSet p yl μ yu,
      IsGreatest ((fun xq : ℝ × ℝ ↦ meanMADObj p c_m c δ yl μ yu σ xq.1 xq.2) ''
          meanMADCandidateSet p yl μ yu)
        (meanMADObj p c_m c δ yl μ yu σ xqStar.1 xqStar.2) := by
  let f : ℝ × ℝ → ℝ := fun xq ↦ meanMADObj p c_m c δ yl μ yu σ xq.1 xq.2
  have h1 : ∃ b ∈ ({(realizedDemand p yu, realizedDemand p yu)} : Set (ℝ × ℝ)),
      ∀ x ∈ ({(realizedDemand p yu, realizedDemand p yu)} : Set (ℝ × ℝ)), f x ≤ f b :=
    ⟨(realizedDemand p yu, realizedDemand p yu), Set.mem_singleton _,
      fun x hx ↦ by rw [Set.mem_singleton_iff.mp hx]⟩
  have h6 := exists_max_of_insert f (realizedDemand p yl, realizedDemand p yl)
    (exists_max_of_insert f (realizedDemand p μ, realizedDemand p yl)
      (exists_max_of_insert f (realizedDemand p μ, realizedDemand p μ)
        (exists_max_of_insert f (realizedDemand p yu, realizedDemand p yl)
          (exists_max_of_insert f (realizedDemand p yu, realizedDemand p μ) h1))))
  rw [← meanMADCandidateSet_eq_six hp1 hylμ hμyu] at h6
  obtain ⟨xqStar, hmem, hmax⟩ := h6
  exact ⟨xqStar, hmem, ⟨xqStar, hmem, rfl⟩, by rintro _ ⟨xq, hxq, rfl⟩; exact hmax xq hxq⟩

/-- Any maximizer of `meanMADObj` over the discrete candidate set `meanMADCandidateSet p yl μ yu`
is also an `IsGreatest` maximizer of `worstCaseProfit` over `demandPolicySet p yl yu`. -/
theorem isGreatest_worstCaseProfit_demandPolicySet_of_candidateSet
    {p c_m c δ yl μ yu σ : ℝ} {xqStar : ℝ × ℝ}
    (hylμ : yl < μ) (hμyu : μ < yu) (hσ0 : 0 ≤ σ)
    (hσub : σ / (2 * (μ - yl)) + σ / (2 * (yu - μ)) ≤ 1)
    (hcδ : 0 ≤ c + δ) (hp : c + δ ≤ p) (hp1 : p ≤ 1)
    (hmem : xqStar ∈ meanMADCandidateSet p yl μ yu)
    (hmax : IsGreatest ((fun xq : ℝ × ℝ ↦ meanMADObj p c_m c δ yl μ yu σ xq.1 xq.2) ''
        meanMADCandidateSet p yl μ yu)
      (meanMADObj p c_m c δ yl μ yu σ xqStar.1 xqStar.2)) :
    IsGreatest ((fun xq : ℝ × ℝ ↦
        worstCaseProfit p c_m c δ (Optimization.meanMADAmbiguity yl yu μ σ) xq.1 xq.2) ''
          demandPolicySet p yl yu)
      (worstCaseProfit p c_m c δ (Optimization.meanMADAmbiguity yl yu μ σ)
        xqStar.1 xqStar.2) := by
  have hmem_dem : xqStar ∈ demandPolicySet p yl yu :=
    meanMADCandidateSet_subset_demandPolicySet hp1 hylμ.le hμyu.le hmem
  refine ⟨⟨xqStar, hmem_dem, rfl⟩, ?_⟩
  rintro _ ⟨xq, hxq, rfl⟩
  dsimp only
  rw [worstCaseProfit_eq_meanMADObj hylμ hμyu hσ0 hσub hcδ hp hxq,
    worstCaseProfit_eq_meanMADObj hylμ hμyu hσ0 hσub hcδ hp hmem_dem]
  obtain ⟨xq', hxq', hle⟩ := exists_mem_meanMADCandidateSet_ge (p := p) (c_m := c_m) (c := c)
    (δ := δ) (σ := σ) hp1 hylμ.le hμyu.le xq hxq
  exact hle.trans (hmax.2 ⟨xq', hxq', rfl⟩)

/-- Existence of a discrete candidate policy in `meanMADCandidateSet p yl μ yu` that simultaneously
maximizes `meanMADObj` over `meanMADCandidateSet p yl μ yu` and `worstCaseProfit` over
`demandPolicySet p yl yu`. -/
theorem exists_isGreatest_meanMAD_demandPolicySet {p c_m c δ yl μ yu σ : ℝ}
    (hylμ : yl < μ) (hμyu : μ < yu) (hσ0 : 0 ≤ σ)
    (hσub : σ / (2 * (μ - yl)) + σ / (2 * (yu - μ)) ≤ 1)
    (hcδ : 0 ≤ c + δ) (hp : c + δ ≤ p) (hp1 : p ≤ 1) :
    ∃ xqStar ∈ meanMADCandidateSet p yl μ yu,
      IsGreatest ((fun xq : ℝ × ℝ ↦ meanMADObj p c_m c δ yl μ yu σ xq.1 xq.2) ''
          meanMADCandidateSet p yl μ yu)
        (meanMADObj p c_m c δ yl μ yu σ xqStar.1 xqStar.2) ∧
      IsGreatest ((fun xq : ℝ × ℝ ↦
          worstCaseProfit p c_m c δ (Optimization.meanMADAmbiguity yl yu μ σ) xq.1 xq.2) ''
            demandPolicySet p yl yu)
        (worstCaseProfit p c_m c δ (Optimization.meanMADAmbiguity yl yu μ σ)
          xqStar.1 xqStar.2) := by
  obtain ⟨xqStar, hmem, hmax⟩ := exists_isGreatest_meanMADCandidateSet (p := p) (c_m := c_m)
    (c := c) (δ := δ) (σ := σ) hp1 hylμ.le hμyu.le
  exact ⟨xqStar, hmem, hmax,
    isGreatest_worstCaseProfit_demandPolicySet_of_candidateSet hylμ hμyu hσ0 hσub hcδ hp hp1
      hmem hmax⟩

/-- Equivalence of optimal values between the continuous mean–MAD DRO problem over
`demandPolicySet p yl yu` and the six-point discrete problem over
`meanMADCandidateSet p yl μ yu`. -/
theorem sSup_worstCaseProfit_demandPolicySet_eq_meanMAD {p c_m c δ yl μ yu σ : ℝ}
    (hylμ : yl < μ) (hμyu : μ < yu) (hσ0 : 0 ≤ σ)
    (hσub : σ / (2 * (μ - yl)) + σ / (2 * (yu - μ)) ≤ 1)
    (hcδ : 0 ≤ c + δ) (hp : c + δ ≤ p) (hp1 : p ≤ 1) :
    sSup ((fun xq : ℝ × ℝ ↦
        worstCaseProfit p c_m c δ (Optimization.meanMADAmbiguity yl yu μ σ) xq.1 xq.2) ''
          demandPolicySet p yl yu) =
      sSup ((fun xq : ℝ × ℝ ↦ meanMADObj p c_m c δ yl μ yu σ xq.1 xq.2) ''
          meanMADCandidateSet p yl μ yu) := by
  obtain ⟨xqStar, hmem, hmax_cand, hmax_dem⟩ :=
    exists_isGreatest_meanMAD_demandPolicySet (p := p) (c_m := c_m) (c := c) (δ := δ)
      hylμ hμyu hσ0 hσub hcδ hp hp1
  have hmem_dem : xqStar ∈ demandPolicySet p yl yu :=
    meanMADCandidateSet_subset_demandPolicySet hp1 hylμ.le hμyu.le hmem
  rw [hmax_dem.csSup_eq, hmax_cand.csSup_eq,
    worstCaseProfit_eq_meanMADObj hylμ hμyu hσ0 hσub hcδ hp hmem_dem]

private lemma demandPolicySet_zero_subset_intervalPolicySet {p yu : ℝ}
    (hp0 : 0 ≤ p) (hyu : 0 ≤ yu) :
    demandPolicySet p 0 yu ⊆ intervalPolicySet 0 yu := by
  rintro ⟨x, q⟩ hxq
  rw [mem_demandPolicySet_iff, realizedDemand_zero, realizedDemand_apply] at hxq
  rw [mem_intervalPolicySet_iff]
  have hdu : (1 - p) * yu ≤ yu := by nlinarith
  exact ⟨⟨hxq.1.1, hxq.1.2.trans hdu⟩, ⟨hxq.2.1.1, hxq.2.1.2.trans hdu⟩, hxq.2.2⟩

private lemma exists_demandPolicySet_zero_ge_of_mem_intervalPolicySet
    {p c_m c δ μ yu σ x q : ℝ}
    (hμ0 : 0 < μ) (hμyu : μ < yu) (hσ0 : 0 ≤ σ)
    (hσub : σ / (2 * (μ - 0)) + σ / (2 * (yu - μ)) ≤ 1)
    (hp1 : p ≤ 1) (hc_m : 0 ≤ c_m) (hc : 0 ≤ c) (hδ : 0 ≤ δ) (hprof : c + δ + c_m ≤ p)
    (hxq : (x, q) ∈ intervalPolicySet 0 yu) :
    ∃ xq' ∈ demandPolicySet p 0 yu,
      worstCaseProfit p c_m c δ (Optimization.meanMADAmbiguity 0 yu μ σ) x q ≤
        worstCaseProfit p c_m c δ (Optimization.meanMADAmbiguity 0 yu μ σ) xq'.1 xq'.2 := by
  have hcδ : 0 ≤ c + δ := add_nonneg hc hδ
  have hp : c + δ ≤ p := by linarith
  have hyu0 : 0 ≤ yu := (hμ0.trans hμyu).le
  have hqx : q ≤ x := (mem_intervalPolicySet_iff.mp hxq).2.2
  have hw := (Optimization.isWeightVec_meanMADWeights hμ0 hμyu hσ0 hσub).nonneg
  let x' := min (max x (realizedDemand p 0)) (realizedDemand p yu)
  let q' := min (max q (realizedDemand p 0)) (realizedDemand p yu)
  have hclamp0 := profitFun_le_clamp_demand (x := x) (q := q) hp1 hyu0 hc_m hc hδ hprof hqx
    (⟨le_rfl, hyu0⟩ : (0 : ℝ) ∈ Set.Icc 0 yu)
  have hclampμ := profitFun_le_clamp_demand (x := x) (q := q) hp1 hyu0 hc_m hc hδ hprof hqx
    (⟨hμ0.le, hμyu.le⟩ : μ ∈ Set.Icc 0 yu)
  have hclampyu := profitFun_le_clamp_demand (x := x) (q := q) hp1 hyu0 hc_m hc hδ hprof hqx
    (⟨hyu0, le_rfl⟩ : yu ∈ Set.Icc 0 yu)
  have hqx' : q' ≤ x' := (mem_demandPolicySet_iff.mp hclamp0.1).2.2
  refine ⟨(x', q'), hclamp0.1, ?_⟩
  rw [worstCaseProfit_meanMADAmbiguity_eq hμ0 hμyu hσ0 hσub hcδ hp hqx,
    worstCaseProfit_meanMADAmbiguity_eq hμ0 hμyu hσ0 hσub hcδ hp hqx',
    expectedProfit_apply, expectedProfit_apply,
    Optimization.integral_meanMADThreePointMeasure hμ0 hμyu hσ0 hσub,
    Optimization.integral_meanMADThreePointMeasure hμ0 hμyu hσ0 hσub]
  have hw0 : 0 ≤ σ / (2 * (μ - 0)) := by
    have h0 := hw 0; rwa [Optimization.meanMADWeights_zero] at h0
  have hw1 : 0 ≤ 1 - σ / (2 * (μ - 0)) - σ / (2 * (yu - μ)) := by
    have h1 := hw 1; rwa [Optimization.meanMADWeights_one] at h1
  have hw2 : 0 ≤ σ / (2 * (yu - μ)) := by
    have h2 := hw 2; rwa [Optimization.meanMADWeights_two] at h2
  nlinarith [hclamp0.2, hclampμ.2, hclampyu.2]

/-- When `yl = 0` and all standing cost inequalities hold (`0 ≤ p ≤ 1`, `0 ≤ c_m`, `0 ≤ c`,
`0 ≤ δ`, `c + δ + c_m ≤ p`), clamping via `profitFun_le_clamp_demand` shows that optimizing
`worstCaseProfit` over `intervalPolicySet 0 yu` has the same supremum as optimizing `meanMADObj`
over `meanMADCandidateSet p 0 μ yu`. -/
theorem sSup_worstCaseProfit_intervalPolicySet_zero_eq_meanMAD {p c_m c δ μ yu σ : ℝ}
    (hμ0 : 0 < μ) (hμyu : μ < yu) (hσ0 : 0 ≤ σ)
    (hσub : σ / (2 * (μ - 0)) + σ / (2 * (yu - μ)) ≤ 1)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hc_m : 0 ≤ c_m) (hc : 0 ≤ c) (hδ : 0 ≤ δ)
    (hprof : c + δ + c_m ≤ p) :
    sSup ((fun xq : ℝ × ℝ ↦
        worstCaseProfit p c_m c δ (Optimization.meanMADAmbiguity 0 yu μ σ) xq.1 xq.2) ''
          intervalPolicySet 0 yu) =
      sSup ((fun xq : ℝ × ℝ ↦ meanMADObj p c_m c δ 0 μ yu σ xq.1 xq.2) ''
          meanMADCandidateSet p 0 μ yu) := by
  have hcδ : 0 ≤ c + δ := add_nonneg hc hδ
  have hp : c + δ ≤ p := by linarith
  have hyu0 : 0 ≤ yu := (hμ0.trans hμyu).le
  obtain ⟨xqStar, hmem_cand, hmax_cand, hmax_dem⟩ :=
    exists_isGreatest_meanMAD_demandPolicySet (p := p) (c_m := c_m) (c := c) (δ := δ)
      hμ0 hμyu hσ0 hσub hcδ hp hp1
  have hmem_dem : xqStar ∈ demandPolicySet p 0 yu :=
    meanMADCandidateSet_subset_demandPolicySet hp1 hμ0.le hμyu.le hmem_cand
  have hmem_int : xqStar ∈ intervalPolicySet 0 yu :=
    demandPolicySet_zero_subset_intervalPolicySet hp0 hyu0 hmem_dem
  have hmax_int : IsGreatest ((fun xq : ℝ × ℝ ↦
      worstCaseProfit p c_m c δ (Optimization.meanMADAmbiguity 0 yu μ σ) xq.1 xq.2) ''
        intervalPolicySet 0 yu)
      (worstCaseProfit p c_m c δ (Optimization.meanMADAmbiguity 0 yu μ σ)
        xqStar.1 xqStar.2) := by
    refine ⟨⟨xqStar, hmem_int, rfl⟩, ?_⟩
    rintro _ ⟨⟨x, q⟩, hxq, rfl⟩
    dsimp only
    obtain ⟨xq', hxq', hle⟩ := exists_demandPolicySet_zero_ge_of_mem_intervalPolicySet
      hμ0 hμyu hσ0 hσub hp1 hc_m hc hδ hprof hxq
    exact hle.trans (hmax_dem.2 ⟨xq', hxq', rfl⟩)
  rw [hmax_int.csSup_eq, hmax_cand.csSup_eq,
    worstCaseProfit_eq_meanMADObj hμ0 hμyu hσ0 hσub hcδ hp hmem_dem]

/-- Counterexample when `0 < yl` showing that on `yl = 1`, `μ = 2`, `yu = 3`, `σ = 1`, `p = 4 / 5`,
`c_m = 1 / 20`, `c = 1 / 20`, `δ = 1 / 20`, all standing model and Ben–Tal–Hochman assumptions hold,
yet `meanMADCandidateSet p yl μ yu` is disjoint from `intervalPolicySet yl yu` and the supremum of
`worstCaseProfit` over `intervalPolicySet yl yu` (`11 / 50`) differs strictly from the supremum of
`meanMADObj` over `meanMADCandidateSet p yl μ yu` (`13 / 50`). -/
theorem meanMAD_intervalPolicySet_counterexample :
    let yl : ℝ := 1
    let μ : ℝ := 2
    let yu : ℝ := 3
    let σ : ℝ := 1
    let p : ℝ := 4 / 5
    let c_m : ℝ := 1 / 20
    let c : ℝ := 1 / 20
    let δ : ℝ := 1 / 20
    0 < yl ∧ yl < μ ∧ μ < yu ∧ 0 ≤ σ ∧
      σ / (2 * (μ - yl)) + σ / (2 * (yu - μ)) ≤ 1 ∧
      p ∈ Set.Ioo 0 1 ∧ 0 ≤ c_m ∧ 0 ≤ c ∧ 0 ≤ δ ∧ c + δ + c_m < p ∧
      meanMADCandidateSet p yl μ yu ∩ intervalPolicySet yl yu = ∅ ∧
      sSup ((fun xq : ℝ × ℝ ↦
          worstCaseProfit p c_m c δ (Optimization.meanMADAmbiguity yl yu μ σ) xq.1 xq.2) ''
            intervalPolicySet yl yu) = 11 / 50 ∧
      sSup ((fun xq : ℝ × ℝ ↦ meanMADObj p c_m c δ yl μ yu σ xq.1 xq.2) ''
          meanMADCandidateSet p yl μ yu) = 13 / 50 ∧
      sSup ((fun xq : ℝ × ℝ ↦
          worstCaseProfit p c_m c δ (Optimization.meanMADAmbiguity yl yu μ σ) xq.1 xq.2) ''
            intervalPolicySet yl yu) ≠
        sSup ((fun xq : ℝ × ℝ ↦ meanMADObj p c_m c δ yl μ yu σ xq.1 xq.2) ''
            meanMADCandidateSet p yl μ yu) := by
  dsimp only
  have hdisj : meanMADCandidateSet (4 / 5) 1 2 3 ∩ intervalPolicySet 1 3 = ∅ := by
    ext ⟨x, q⟩
    simp only [Set.mem_inter_iff, mem_meanMADCandidateSet_iff, mem_intervalPolicySet_iff,
      Set.mem_Icc, realizedDemand_apply, Set.mem_empty_iff_false, iff_false, not_and]
    rintro ⟨rfl | rfl | rfl, _, _⟩ hx <;> norm_num at hx
  have hwcp_int : ∀ x q : ℝ, 1 ≤ q → q ≤ x →
      worstCaseProfit (4 / 5) (1 / 20) (1 / 20) (1 / 20)
          (Optimization.meanMADAmbiguity 1 3 2 1) x q =
        8 / 25 - (x + q) / 20 := by
    intro x q hq1 hqx
    rw [worstCaseProfit_meanMADAmbiguity_eq (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) hqx, expectedProfit_apply,
      Optimization.integral_meanMADThreePointMeasure (by norm_num) (by norm_num) (by norm_num)
        (by norm_num),
      profitFun_of_le hqx (by rw [realizedDemand_apply]; linarith),
      profitFun_of_le hqx (by rw [realizedDemand_apply]; linarith),
      profitFun_of_le hqx (by rw [realizedDemand_apply]; linarith),
      profitPiece1_apply, profitPiece1_apply, profitPiece1_apply,
      realizedDemand_apply, realizedDemand_apply, realizedDemand_apply]
    ring
  have hsup_int : sSup ((fun xq : ℝ × ℝ ↦
      worstCaseProfit (4 / 5) (1 / 20) (1 / 20) (1 / 20)
        (Optimization.meanMADAmbiguity 1 3 2 1) xq.1 xq.2) '' intervalPolicySet 1 3) =
      11 / 50 := by
    refine IsGreatest.csSup_eq ⟨⟨(1, 1), by simp [mem_intervalPolicySet_iff], ?_⟩, ?_⟩
    · dsimp only; rw [hwcp_int 1 1 le_rfl le_rfl]; norm_num
    · rintro _ ⟨⟨x, q⟩, hxq, rfl⟩
      dsimp only
      rw [mem_intervalPolicySet_iff] at hxq
      rw [hwcp_int x q hxq.2.1.1 hxq.2.2]
      linarith [hxq.1.1, hxq.2.1.1]
  have hsup_cand : sSup ((fun xq : ℝ × ℝ ↦
      meanMADObj (4 / 5) (1 / 20) (1 / 20) (1 / 20) 1 2 3 1 xq.1 xq.2) ''
        meanMADCandidateSet (4 / 5) 1 2 3) = 13 / 50 := by
    have h13 : realizedDemand (4 / 5) 1 ≤ realizedDemand (4 / 5) 3 := by
      rw [realizedDemand_apply, realizedDemand_apply]; norm_num
    have h12 : realizedDemand (4 / 5) 1 ≤ realizedDemand (4 / 5) 2 := by
      rw [realizedDemand_apply, realizedDemand_apply]; norm_num
    have h23 : realizedDemand (4 / 5) 2 ≤ realizedDemand (4 / 5) 3 := by
      rw [realizedDemand_apply, realizedDemand_apply]; norm_num
    refine IsGreatest.csSup_eq ⟨⟨(realizedDemand (4 / 5) 3, realizedDemand (4 / 5) 3),
        by simp, ?_⟩, ?_⟩
    · dsimp only
      rw [meanMADObj_apply, profitFun_of_le le_rfl h23, profitPiece1_apply, profitPiece1_apply,
        profitPiece3_apply, realizedDemand_apply, realizedDemand_apply, realizedDemand_apply,
        Optimization.meanMADWeights_zero, Optimization.meanMADWeights_one,
        Optimization.meanMADWeights_two]
      norm_num
    · rintro _ ⟨⟨x, q⟩, hxq, rfl⟩
      dsimp only
      rw [meanMADCandidateSet_eq_six (by norm_num) (by norm_num) (by norm_num)] at hxq
      rcases hxq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [meanMADObj_apply, profitFun_of_ge le_rfl h12, profitPiece1_apply, profitPiece3_apply,
          realizedDemand_apply, Optimization.meanMADWeights_zero, Optimization.meanMADWeights_one,
          Optimization.meanMADWeights_two]
        norm_num
      · rw [meanMADObj_apply, profitFun_of_mem_Icc h12 le_rfl,
          profitPiece1_apply, profitPiece2_apply, profitPiece3_apply,
          realizedDemand_apply, realizedDemand_apply, Optimization.meanMADWeights_zero,
          Optimization.meanMADWeights_one, Optimization.meanMADWeights_two]
        norm_num
      · rw [meanMADObj_apply, profitFun_of_mem_Icc le_rfl le_rfl, profitPiece1_apply,
          profitPiece2_apply, profitPiece3_apply, realizedDemand_apply, realizedDemand_apply,
          Optimization.meanMADWeights_zero, Optimization.meanMADWeights_one,
          Optimization.meanMADWeights_two]
        norm_num
      · rw [meanMADObj_apply, profitFun_of_mem_Icc h12 h23,
          profitPiece1_apply, profitPiece2_apply, profitPiece3_apply,
          realizedDemand_apply, realizedDemand_apply, realizedDemand_apply,
          Optimization.meanMADWeights_zero, Optimization.meanMADWeights_one,
          Optimization.meanMADWeights_two]
        norm_num
      · rw [meanMADObj_apply, profitFun_of_mem_Icc le_rfl h23,
          profitPiece1_apply, profitPiece2_apply, profitPiece3_apply,
          realizedDemand_apply, realizedDemand_apply, realizedDemand_apply,
          Optimization.meanMADWeights_zero, Optimization.meanMADWeights_one,
          Optimization.meanMADWeights_two]
        norm_num
      · rw [meanMADObj_apply, profitFun_of_le le_rfl h23,
          profitPiece1_apply, profitPiece1_apply, profitPiece3_apply,
          realizedDemand_apply, realizedDemand_apply, realizedDemand_apply,
          Optimization.meanMADWeights_zero, Optimization.meanMADWeights_one,
          Optimization.meanMADWeights_two]
        norm_num
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, hdisj, hsup_int, hsup_cand, ?_⟩
  rw [hsup_int, hsup_cand]
  norm_num

/-! ### 2. Candidate Evaluation Formulas and Closed-Form Threshold Policy -/

private lemma meanMADWeights_sum_three (yl yu μ σ : ℝ) :
    Optimization.meanMADWeights yl yu μ σ 0 + Optimization.meanMADWeights yl yu μ σ 1 +
      Optimization.meanMADWeights yl yu μ σ 2 = 1 := by
  rw [Optimization.meanMADWeights_zero, Optimization.meanMADWeights_one,
    Optimization.meanMADWeights_two]
  ring

private lemma meanMADWeights_demand_balance {p yl μ yu σ : ℝ} (hylμ : yl < μ) (hμyu : μ < yu) :
    Optimization.meanMADWeights yl yu μ σ 0 * realizedDemand p yl +
        Optimization.meanMADWeights yl yu μ σ 1 * realizedDemand p μ +
        Optimization.meanMADWeights yl yu μ σ 2 * realizedDemand p yu =
      realizedDemand p μ := by
  have h1 : μ - yl ≠ 0 := sub_ne_zero.mpr hylμ.ne'
  have h2 : yu - μ ≠ 0 := sub_ne_zero.mpr hμyu.ne'
  rw [Optimization.meanMADWeights_zero, Optimization.meanMADWeights_one,
    Optimization.meanMADWeights_two, realizedDemand_apply, realizedDemand_apply,
    realizedDemand_apply]
  field_simp
  ring

private lemma meanMADWeights_demand_gap {p yl μ yu σ : ℝ} (hylμ : yl < μ) (hμyu : μ < yu) :
    Optimization.meanMADWeights yl yu μ σ 2 * (realizedDemand p yu - realizedDemand p μ) =
      Optimization.meanMADWeights yl yu μ σ 0 * (realizedDemand p μ - realizedDemand p yl) := by
  linear_combination meanMADWeights_demand_balance (p := p) (σ := σ) hylμ hμyu -
    realizedDemand p μ * meanMADWeights_sum_three yl yu μ σ

/-- Reduced mean–MAD objective at the conservative candidate `(d_yl, d_yl)`. -/
theorem meanMADObj_dl_dl {p c_m c δ yl μ yu σ : ℝ} (hp1 : p ≤ 1) (hylμ : yl < μ) :
    meanMADObj p c_m c δ yl μ yu σ (realizedDemand p yl) (realizedDemand p yl) =
      (p - c_m - c) * realizedDemand p yl := by
  have hdl_dm : realizedDemand p yl ≤ realizedDemand p μ := realizedDemand_mono hp1 hylμ.le
  rw [meanMADObj_apply, profitFun_of_ge le_rfl hdl_dm, profitPiece1_apply, profitPiece3_apply]
  linear_combination (p - c_m - c) * realizedDemand p yl * meanMADWeights_sum_three yl yu μ σ

/-- Reduced mean–MAD objective at the candidate `(d_μ, d_yl)`. -/
theorem meanMADObj_dm_dl {p c_m c δ yl μ yu σ : ℝ} (hp1 : p ≤ 1) (hylμ : yl < μ) :
    let w := Optimization.meanMADWeights yl yu μ σ
    meanMADObj p c_m c δ yl μ yu σ (realizedDemand p μ) (realizedDemand p yl) =
      w 0 * p * realizedDemand p yl + (w 1 + w 2) * p * realizedDemand p μ -
        c_m * realizedDemand p μ - w 0 * c * realizedDemand p yl -
        (w 1 + w 2) *
          (c * realizedDemand p μ + δ * (realizedDemand p μ - realizedDemand p yl)) := by
  dsimp only
  have hdl_dm : realizedDemand p yl ≤ realizedDemand p μ := realizedDemand_mono hp1 hylμ.le
  rw [meanMADObj_apply, profitFun_of_mem_Icc hdl_dm le_rfl, profitPiece1_apply,
    profitPiece2_apply, profitPiece3_apply]
  linear_combination -c_m * realizedDemand p μ * meanMADWeights_sum_three yl yu μ σ

/-- Reduced mean–MAD objective at the moderate full-commitment candidate `(d_μ, d_μ)`. -/
theorem meanMADObj_dm_dm {p c_m c δ yl μ yu σ : ℝ} :
    let w := Optimization.meanMADWeights yl yu μ σ
    meanMADObj p c_m c δ yl μ yu σ (realizedDemand p μ) (realizedDemand p μ) =
      w 0 * p * realizedDemand p yl + (w 1 + w 2) * p * realizedDemand p μ -
        c_m * realizedDemand p μ - c * realizedDemand p μ := by
  dsimp only
  rw [meanMADObj_apply, profitFun_of_mem_Icc le_rfl le_rfl, profitPiece1_apply,
    profitPiece2_apply, profitPiece3_apply]
  linear_combination -(c_m + c) * realizedDemand p μ * meanMADWeights_sum_three yl yu μ σ

/-- Reduced mean–MAD objective at the aggressive quick-response candidate `(d_yu, d_yl)`. -/
theorem meanMADObj_du_dl {p c_m c δ yl μ yu σ : ℝ}
    (hp1 : p ≤ 1) (hylμ : yl < μ) (hμyu : μ < yu) :
    let w := Optimization.meanMADWeights yl yu μ σ
    meanMADObj p c_m c δ yl μ yu σ (realizedDemand p yu) (realizedDemand p yl) =
      p * realizedDemand p μ - c_m * realizedDemand p yu - c * realizedDemand p μ -
        w 1 * δ * (realizedDemand p μ - realizedDemand p yl) -
        w 2 * δ * (realizedDemand p yu - realizedDemand p yl) := by
  dsimp only
  have hdl_dm : realizedDemand p yl ≤ realizedDemand p μ := realizedDemand_mono hp1 hylμ.le
  have hdm_du : realizedDemand p μ ≤ realizedDemand p yu := realizedDemand_mono hp1 hμyu.le
  rw [meanMADObj_apply, profitFun_of_mem_Icc hdl_dm hdm_du, profitPiece1_apply,
    profitPiece2_apply, profitPiece3_apply]
  linear_combination (p - c) * meanMADWeights_demand_balance (p := p) (σ := σ) hylμ hμyu -
    c_m * realizedDemand p yu * meanMADWeights_sum_three yl yu μ σ

/-- Reduced mean–MAD objective at the selective quick-response candidate `(d_yu, d_μ)`. -/
theorem meanMADObj_du_dm {p c_m c δ yl μ yu σ : ℝ}
    (hp1 : p ≤ 1) (hylμ : yl < μ) (hμyu : μ < yu) :
    let w := Optimization.meanMADWeights yl yu μ σ
    meanMADObj p c_m c δ yl μ yu σ (realizedDemand p yu) (realizedDemand p μ) =
      p * realizedDemand p μ - c_m * realizedDemand p yu -
        (w 0 + w 1) * c * realizedDemand p μ - w 2 * c * realizedDemand p yu -
        w 2 * δ * (realizedDemand p yu - realizedDemand p μ) := by
  dsimp only
  have hdm_du : realizedDemand p μ ≤ realizedDemand p yu := realizedDemand_mono hp1 hμyu.le
  rw [meanMADObj_apply, profitFun_of_mem_Icc le_rfl hdm_du, profitPiece1_apply,
    profitPiece2_apply, profitPiece3_apply]
  linear_combination p * meanMADWeights_demand_balance (p := p) (σ := σ) hylμ hμyu -
    c_m * realizedDemand p yu * meanMADWeights_sum_three yl yu μ σ

/-- Reduced mean–MAD objective at the high full-commitment candidate `(d_yu, d_yu)`. -/
theorem meanMADObj_du_du {p c_m c δ yl μ yu σ : ℝ}
    (hp1 : p ≤ 1) (hylμ : yl < μ) (hμyu : μ < yu) :
    meanMADObj p c_m c δ yl μ yu σ (realizedDemand p yu) (realizedDemand p yu) =
      p * realizedDemand p μ - c_m * realizedDemand p yu - c * realizedDemand p yu := by
  have hdm_du : realizedDemand p μ ≤ realizedDemand p yu := realizedDemand_mono hp1 hμyu.le
  rw [meanMADObj_apply, profitFun_of_le le_rfl hdm_du, profitPiece1_apply, profitPiece1_apply,
    profitPiece3_apply]
  linear_combination p * meanMADWeights_demand_balance (p := p) (σ := σ) hylμ hμyu -
    (c_m + c) * realizedDemand p yu * meanMADWeights_sum_three yl yu μ σ

/-- Difference between `q = d_μ` and `q = d_yl` at fabric capacity `x = d_μ`. -/
theorem meanMADObj_dm_dm_sub_dm_dl {p c_m c δ yl μ yu σ : ℝ} (hp1 : p ≤ 1) (hylμ : yl < μ) :
    let w := Optimization.meanMADWeights yl yu μ σ
    meanMADObj p c_m c δ yl μ yu σ (realizedDemand p μ) (realizedDemand p μ) -
        meanMADObj p c_m c δ yl μ yu σ (realizedDemand p μ) (realizedDemand p yl) =
      ((w 1 + w 2) * δ - w 0 * c) * (realizedDemand p μ - realizedDemand p yl) := by
  dsimp only
  rw [meanMADObj_dm_dm, meanMADObj_dm_dl hp1 hylμ]
  linear_combination c * realizedDemand p μ * meanMADWeights_sum_three yl yu μ σ

/-- Difference between `q = d_yu` and `q = d_μ` at fabric capacity `x = d_yu`. -/
theorem meanMADObj_du_du_sub_du_dm {p c_m c δ yl μ yu σ : ℝ}
    (hp1 : p ≤ 1) (hylμ : yl < μ) (hμyu : μ < yu) :
    let w := Optimization.meanMADWeights yl yu μ σ
    meanMADObj p c_m c δ yl μ yu σ (realizedDemand p yu) (realizedDemand p yu) -
        meanMADObj p c_m c δ yl μ yu σ (realizedDemand p yu) (realizedDemand p μ) =
      (w 2 * δ - (w 0 + w 1) * c) * (realizedDemand p yu - realizedDemand p μ) := by
  dsimp only
  rw [meanMADObj_du_du hp1 hylμ hμyu, meanMADObj_du_dm hp1 hylμ hμyu]
  linear_combination c * realizedDemand p yu * meanMADWeights_sum_three yl yu μ σ

/-- Difference between `q = d_μ` and `q = d_yl` at fabric capacity `x = d_yu`. -/
theorem meanMADObj_du_dm_sub_du_dl {p c_m c δ yl μ yu σ : ℝ}
    (hp1 : p ≤ 1) (hylμ : yl < μ) (hμyu : μ < yu) :
    let w := Optimization.meanMADWeights yl yu μ σ
    meanMADObj p c_m c δ yl μ yu σ (realizedDemand p yu) (realizedDemand p μ) -
        meanMADObj p c_m c δ yl μ yu σ (realizedDemand p yu) (realizedDemand p yl) =
      ((w 1 + w 2) * δ - w 0 * c) * (realizedDemand p μ - realizedDemand p yl) := by
  dsimp only
  rw [meanMADObj_du_dm hp1 hylμ hμyu, meanMADObj_du_dl hp1 hylμ hμyu]
  linear_combination -c * realizedDemand p μ * meanMADWeights_sum_three yl yu μ σ -
    c * meanMADWeights_demand_gap (p := p) (σ := σ) hylμ hμyu

private lemma meanMADObj_du_du_sub_dm_dm {p c_m c δ yl μ yu σ : ℝ}
    (hp1 : p ≤ 1) (hylμ : yl < μ) (hμyu : μ < yu) :
    let w := Optimization.meanMADWeights yl yu μ σ
    meanMADObj p c_m c δ yl μ yu σ (realizedDemand p yu) (realizedDemand p yu) -
        meanMADObj p c_m c δ yl μ yu σ (realizedDemand p μ) (realizedDemand p μ) =
      (w 2 * p - (c_m + c)) * (realizedDemand p yu - realizedDemand p μ) := by
  dsimp only
  rw [meanMADObj_du_du hp1 hylμ hμyu, meanMADObj_dm_dm]
  linear_combination -p * realizedDemand p μ * meanMADWeights_sum_three yl yu μ σ -
    p * meanMADWeights_demand_gap (p := p) (σ := σ) hylμ hμyu

private lemma meanMADObj_dm_dm_sub_dl_dl {p c_m c δ yl μ yu σ : ℝ}
    (hp1 : p ≤ 1) (hylμ : yl < μ) :
    let w := Optimization.meanMADWeights yl yu μ σ
    meanMADObj p c_m c δ yl μ yu σ (realizedDemand p μ) (realizedDemand p μ) -
        meanMADObj p c_m c δ yl μ yu σ (realizedDemand p yl) (realizedDemand p yl) =
      ((w 1 + w 2) * p - (c_m + c)) * (realizedDemand p μ - realizedDemand p yl) := by
  dsimp only
  rw [meanMADObj_dm_dm, meanMADObj_dl_dl hp1 hylμ]
  linear_combination p * realizedDemand p yl * meanMADWeights_sum_three yl yu μ σ

private lemma meanMADObj_du_dm_sub_dm_dm {p c_m c δ yl μ yu σ : ℝ}
    (hp1 : p ≤ 1) (hylμ : yl < μ) (hμyu : μ < yu) :
    let w := Optimization.meanMADWeights yl yu μ σ
    meanMADObj p c_m c δ yl μ yu σ (realizedDemand p yu) (realizedDemand p μ) -
        meanMADObj p c_m c δ yl μ yu σ (realizedDemand p μ) (realizedDemand p μ) =
      (w 2 * (p - c - δ) - c_m) * (realizedDemand p yu - realizedDemand p μ) := by
  dsimp only
  rw [meanMADObj_du_dm hp1 hylμ hμyu, meanMADObj_dm_dm]
  linear_combination -(p + c) * realizedDemand p μ * meanMADWeights_sum_three yl yu μ σ -
    p * meanMADWeights_demand_gap (p := p) (σ := σ) hylμ hμyu

private lemma meanMADObj_du_dl_sub_dm_dl {p c_m c δ yl μ yu σ : ℝ}
    (hp1 : p ≤ 1) (hylμ : yl < μ) (hμyu : μ < yu) :
    let w := Optimization.meanMADWeights yl yu μ σ
    meanMADObj p c_m c δ yl μ yu σ (realizedDemand p yu) (realizedDemand p yl) -
        meanMADObj p c_m c δ yl μ yu σ (realizedDemand p μ) (realizedDemand p yl) =
      (w 2 * (p - c - δ) - c_m) * (realizedDemand p yu - realizedDemand p μ) := by
  dsimp only
  rw [meanMADObj_du_dl hp1 hylμ hμyu, meanMADObj_dm_dl hp1 hylμ]
  linear_combination -(p - c) * realizedDemand p μ * meanMADWeights_sum_three yl yu μ σ -
    (p - c) * meanMADWeights_demand_gap (p := p) (σ := σ) hylμ hμyu

private lemma meanMADObj_dm_dl_sub_dl_dl {p c_m c δ yl μ yu σ : ℝ}
    (hp1 : p ≤ 1) (hylμ : yl < μ) :
    let w := Optimization.meanMADWeights yl yu μ σ
    meanMADObj p c_m c δ yl μ yu σ (realizedDemand p μ) (realizedDemand p yl) -
        meanMADObj p c_m c δ yl μ yu σ (realizedDemand p yl) (realizedDemand p yl) =
      ((w 1 + w 2) * (p - c - δ) - c_m) * (realizedDemand p μ - realizedDemand p yl) := by
  dsimp only
  rw [meanMADObj_dm_dl hp1 hylμ, meanMADObj_dl_dl hp1 hylμ]
  linear_combination (p - c) * realizedDemand p yl * meanMADWeights_sum_three yl yu μ σ

/-- Closed-form nine-branch threshold-based optimal stage-1 policy `(xStar, qStar)` for the
distributionally robust quick-response problem under the mean–MAD ambiguity set, using the exact
Case 1(a) threshold `Optimization.meanMADWeights yl yu μ σ 2 * p`. -/
noncomputable def meanMADClosedFormPolicy (p c_m c δ yl μ yu σ : ℝ) : ℝ × ℝ :=
  let w := Optimization.meanMADWeights yl yu μ σ
  let dl := realizedDemand p yl
  let dm := realizedDemand p μ
  let du := realizedDemand p yu
  if (w 0 + w 1) * c ≤ w 2 * δ then
    if c_m + c ≤ w 2 * p then (du, du)
    else if c_m + c ≤ (w 1 + w 2) * p then (dm, dm)
    else (dl, dl)
  else if w 0 * c ≤ (w 1 + w 2) * δ then
    if c_m ≤ w 2 * (p - c - δ) then (du, dm)
    else if c_m + c ≤ (w 1 + w 2) * p then (dm, dm)
    else (dl, dl)
  else
    if c_m ≤ w 2 * (p - c - δ) then (du, dl)
    else if c_m ≤ (w 1 + w 2) * (p - c - δ) then (dm, dl)
    else (dl, dl)

/-- Unapplied definitional equation for `meanMADClosedFormPolicy`. -/
theorem meanMADClosedFormPolicy_def (p c_m c δ yl μ yu : ℝ) :
    meanMADClosedFormPolicy p c_m c δ yl μ yu =
      fun σ ↦
        let w := Optimization.meanMADWeights yl yu μ σ
        let dl := realizedDemand p yl
        let dm := realizedDemand p μ
        let du := realizedDemand p yu
        if (w 0 + w 1) * c ≤ w 2 * δ then
          if c_m + c ≤ w 2 * p then (du, du)
          else if c_m + c ≤ (w 1 + w 2) * p then (dm, dm)
          else (dl, dl)
        else if w 0 * c ≤ (w 1 + w 2) * δ then
          if c_m ≤ w 2 * (p - c - δ) then (du, dm)
          else if c_m + c ≤ (w 1 + w 2) * p then (dm, dm)
          else (dl, dl)
        else
          if c_m ≤ w 2 * (p - c - δ) then (du, dl)
          else if c_m ≤ (w 1 + w 2) * (p - c - δ) then (dm, dl)
          else (dl, dl) := by
  rfl

/-- Evaluation formula for `meanMADClosedFormPolicy`. -/
theorem meanMADClosedFormPolicy_apply (p c_m c δ yl μ yu σ : ℝ) :
    meanMADClosedFormPolicy p c_m c δ yl μ yu σ =
      let w := Optimization.meanMADWeights yl yu μ σ
      let dl := realizedDemand p yl
      let dm := realizedDemand p μ
      let du := realizedDemand p yu
      if (w 0 + w 1) * c ≤ w 2 * δ then
        if c_m + c ≤ w 2 * p then (du, du)
        else if c_m + c ≤ (w 1 + w 2) * p then (dm, dm)
        else (dl, dl)
      else if w 0 * c ≤ (w 1 + w 2) * δ then
        if c_m ≤ w 2 * (p - c - δ) then (du, dm)
        else if c_m + c ≤ (w 1 + w 2) * p then (dm, dm)
        else (dl, dl)
      else
        if c_m ≤ w 2 * (p - c - δ) then (du, dl)
        else if c_m ≤ (w 1 + w 2) * (p - c - δ) then (dm, dl)
        else (dl, dl) := by
  rfl

/-- Under `p ≤ 1`, `yl ≤ μ`, and `μ ≤ yu`, `meanMADClosedFormPolicy` always selects one of the six
ordered demand pairs in `meanMADCandidateSet p yl μ yu`. -/
theorem meanMADClosedFormPolicy_mem_candidateSet {p c_m c δ yl μ yu σ : ℝ}
    (hp1 : p ≤ 1) (hylμ : yl ≤ μ) (hμyu : μ ≤ yu) :
    meanMADClosedFormPolicy p c_m c δ yl μ yu σ ∈ meanMADCandidateSet p yl μ yu := by
  have hd1 : realizedDemand p yl ≤ realizedDemand p μ := realizedDemand_mono hp1 hylμ
  have hd2 : realizedDemand p μ ≤ realizedDemand p yu := realizedDemand_mono hp1 hμyu
  rw [meanMADClosedFormPolicy_apply]
  dsimp only
  split_ifs <;> simp [hd1, hd2, hd1.trans hd2]

/-- Under `p ≤ 1`, `yl ≤ μ`, and `μ ≤ yu`, `meanMADClosedFormPolicy` lies in
`demandPolicySet p yl yu`. -/
theorem meanMADClosedFormPolicy_mem_demandPolicySet {p c_m c δ yl μ yu σ : ℝ}
    (hp1 : p ≤ 1) (hylμ : yl ≤ μ) (hμyu : μ ≤ yu) :
    meanMADClosedFormPolicy p c_m c δ yl μ yu σ ∈ demandPolicySet p yl yu :=
  meanMADCandidateSet_subset_demandPolicySet hp1 hylμ hμyu
    (meanMADClosedFormPolicy_mem_candidateSet hp1 hylμ hμyu)

/-- Regime 1(a) branch: no quick response with high full-capacity commitment `(d_yu, d_yu)`. -/
theorem meanMADClosedFormPolicy_case1a {p c_m c δ yl μ yu σ : ℝ}
    (hreg1 : (Optimization.meanMADWeights yl yu μ σ 0 +
        Optimization.meanMADWeights yl yu μ σ 1) * c ≤
      Optimization.meanMADWeights yl yu μ σ 2 * δ)
    (hsub : c_m + c ≤ Optimization.meanMADWeights yl yu μ σ 2 * p) :
    meanMADClosedFormPolicy p c_m c δ yl μ yu σ =
      (realizedDemand p yu, realizedDemand p yu) := by
  simp only [meanMADClosedFormPolicy_apply, hreg1, hsub, ↓reduceIte]

/-- Regime 1(b) branch: no quick response with moderate commitment `(d_μ, d_μ)`. -/
theorem meanMADClosedFormPolicy_case1b {p c_m c δ yl μ yu σ : ℝ}
    (hreg1 : (Optimization.meanMADWeights yl yu μ σ 0 +
        Optimization.meanMADWeights yl yu μ σ 1) * c ≤
      Optimization.meanMADWeights yl yu μ σ 2 * δ)
    (hsub1 : Optimization.meanMADWeights yl yu μ σ 2 * p < c_m + c)
    (hsub2 : c_m + c ≤ (Optimization.meanMADWeights yl yu μ σ 1 +
      Optimization.meanMADWeights yl yu μ σ 2) * p) :
    meanMADClosedFormPolicy p c_m c δ yl μ yu σ =
      (realizedDemand p μ, realizedDemand p μ) := by
  simp only [meanMADClosedFormPolicy_apply, hreg1, not_le_of_gt hsub1, hsub2, ↓reduceIte]

/-- Regime 1(c) branch: no quick response with conservative commitment `(d_yl, d_yl)`. -/
theorem meanMADClosedFormPolicy_case1c {p c_m c δ yl μ yu σ : ℝ}
    (hylμ : yl < μ) (hμyu : μ < yu) (hσ0 : 0 ≤ σ)
    (hσub : σ / (2 * (μ - yl)) + σ / (2 * (yu - μ)) ≤ 1) (hp0 : 0 ≤ p)
    (hreg1 : (Optimization.meanMADWeights yl yu μ σ 0 +
        Optimization.meanMADWeights yl yu μ σ 1) * c ≤
      Optimization.meanMADWeights yl yu μ σ 2 * δ)
    (hsub : (Optimization.meanMADWeights yl yu μ σ 1 +
      Optimization.meanMADWeights yl yu μ σ 2) * p < c_m + c) :
    meanMADClosedFormPolicy p c_m c δ yl μ yu σ =
      (realizedDemand p yl, realizedDemand p yl) := by
  have hw1 : 0 ≤ Optimization.meanMADWeights yl yu μ σ 1 :=
    (Optimization.isWeightVec_meanMADWeights hylμ hμyu hσ0 hσub).nonneg 1
  have hsub0 : Optimization.meanMADWeights yl yu μ σ 2 * p < c_m + c := by
    linarith [mul_nonneg hw1 hp0]
  simp only [meanMADClosedFormPolicy_apply, hreg1, not_le_of_gt hsub0, not_le_of_gt hsub,
    ↓reduceIte]

/-- Regime 2(a) branch: selective quick response `(d_yu, d_μ)` under low fabric cost. -/
theorem meanMADClosedFormPolicy_case2a {p c_m c δ yl μ yu σ : ℝ}
    (hreg1 : Optimization.meanMADWeights yl yu μ σ 2 * δ <
      (Optimization.meanMADWeights yl yu μ σ 0 +
        Optimization.meanMADWeights yl yu μ σ 1) * c)
    (hreg2 : Optimization.meanMADWeights yl yu μ σ 0 * c ≤
      (Optimization.meanMADWeights yl yu μ σ 1 +
        Optimization.meanMADWeights yl yu μ σ 2) * δ)
    (hsub : c_m ≤ Optimization.meanMADWeights yl yu μ σ 2 * (p - c - δ)) :
    meanMADClosedFormPolicy p c_m c δ yl μ yu σ =
      (realizedDemand p yu, realizedDemand p μ) := by
  simp only [meanMADClosedFormPolicy_apply, not_le_of_gt hreg1, hreg2, hsub, ↓reduceIte]

/-- Regime 2(b) branch: selective regime shifting to moderate commitment `(d_μ, d_μ)`. -/
theorem meanMADClosedFormPolicy_case2b {p c_m c δ yl μ yu σ : ℝ}
    (hreg1 : Optimization.meanMADWeights yl yu μ σ 2 * δ <
      (Optimization.meanMADWeights yl yu μ σ 0 +
        Optimization.meanMADWeights yl yu μ σ 1) * c)
    (hreg2 : Optimization.meanMADWeights yl yu μ σ 0 * c ≤
      (Optimization.meanMADWeights yl yu μ σ 1 +
        Optimization.meanMADWeights yl yu μ σ 2) * δ)
    (hsub1 : Optimization.meanMADWeights yl yu μ σ 2 * (p - c - δ) < c_m)
    (hsub2 : c_m + c ≤ (Optimization.meanMADWeights yl yu μ σ 1 +
      Optimization.meanMADWeights yl yu μ σ 2) * p) :
    meanMADClosedFormPolicy p c_m c δ yl μ yu σ =
      (realizedDemand p μ, realizedDemand p μ) := by
  simp only [meanMADClosedFormPolicy_apply, not_le_of_gt hreg1, hreg2, not_le_of_gt hsub1, hsub2,
    ↓reduceIte]

/-- Regime 2(c) branch: selective regime shifting to conservative commitment `(d_yl, d_yl)`. -/
theorem meanMADClosedFormPolicy_case2c {p c_m c δ yl μ yu σ : ℝ}
    (hylμ : yl < μ) (hμyu : μ < yu) (hσ0 : 0 ≤ σ)
    (hσub : σ / (2 * (μ - yl)) + σ / (2 * (yu - μ)) ≤ 1) (hp : c + δ ≤ p)
    (hreg1 : Optimization.meanMADWeights yl yu μ σ 2 * δ <
      (Optimization.meanMADWeights yl yu μ σ 0 +
        Optimization.meanMADWeights yl yu μ σ 1) * c)
    (hreg2 : Optimization.meanMADWeights yl yu μ σ 0 * c ≤
      (Optimization.meanMADWeights yl yu μ σ 1 +
        Optimization.meanMADWeights yl yu μ σ 2) * δ)
    (hsub : (Optimization.meanMADWeights yl yu μ σ 1 +
      Optimization.meanMADWeights yl yu μ σ 2) * p < c_m + c) :
    meanMADClosedFormPolicy p c_m c δ yl μ yu σ =
      (realizedDemand p yl, realizedDemand p yl) := by
  have hw1 : 0 ≤ Optimization.meanMADWeights yl yu μ σ 1 :=
    (Optimization.isWeightVec_meanMADWeights hylμ hμyu hσ0 hσub).nonneg 1
  have hprod : 0 ≤ Optimization.meanMADWeights yl yu μ σ 1 * (p - c - δ) :=
    mul_nonneg hw1 (by linarith)
  have hid : (Optimization.meanMADWeights yl yu μ σ 1 +
        Optimization.meanMADWeights yl yu μ σ 2) * p -
      Optimization.meanMADWeights yl yu μ σ 2 * (p - c - δ) - c =
      Optimization.meanMADWeights yl yu μ σ 1 * (p - c - δ) +
        ((Optimization.meanMADWeights yl yu μ σ 1 +
          Optimization.meanMADWeights yl yu μ σ 2) * δ -
          Optimization.meanMADWeights yl yu μ σ 0 * c) := by
    linear_combination c * meanMADWeights_sum_three yl yu μ σ
  have hsub0 : Optimization.meanMADWeights yl yu μ σ 2 * (p - c - δ) < c_m := by
    linarith
  simp only [meanMADClosedFormPolicy_apply, not_le_of_gt hreg1, hreg2, not_le_of_gt hsub0,
    not_le_of_gt hsub, ↓reduceIte]

private lemma reg1_lt_of_reg3 {c δ yl μ yu σ : ℝ}
    (hylμ : yl < μ) (hμyu : μ < yu) (hσ0 : 0 ≤ σ)
    (hσub : σ / (2 * (μ - yl)) + σ / (2 * (yu - μ)) ≤ 1)
    (hc : 0 ≤ c) (hδ : 0 ≤ δ)
    (hreg3 : (Optimization.meanMADWeights yl yu μ σ 1 +
        Optimization.meanMADWeights yl yu μ σ 2) * δ <
      Optimization.meanMADWeights yl yu μ σ 0 * c) :
    Optimization.meanMADWeights yl yu μ σ 2 * δ <
      (Optimization.meanMADWeights yl yu μ σ 0 +
        Optimization.meanMADWeights yl yu μ σ 1) * c := by
  have hw1 : 0 ≤ Optimization.meanMADWeights yl yu μ σ 1 :=
    (Optimization.isWeightVec_meanMADWeights hylμ hμyu hσ0 hσub).nonneg 1
  linarith [mul_nonneg hw1 hc, mul_nonneg hw1 hδ]

/-- Regime 3(a) branch: aggressive quick response `(d_yu, d_yl)` under low fabric cost. -/
theorem meanMADClosedFormPolicy_case3a {p c_m c δ yl μ yu σ : ℝ}
    (hylμ : yl < μ) (hμyu : μ < yu) (hσ0 : 0 ≤ σ)
    (hσub : σ / (2 * (μ - yl)) + σ / (2 * (yu - μ)) ≤ 1)
    (hc : 0 ≤ c) (hδ : 0 ≤ δ)
    (hreg3 : (Optimization.meanMADWeights yl yu μ σ 1 +
        Optimization.meanMADWeights yl yu μ σ 2) * δ <
      Optimization.meanMADWeights yl yu μ σ 0 * c)
    (hsub : c_m ≤ Optimization.meanMADWeights yl yu μ σ 2 * (p - c - δ)) :
    meanMADClosedFormPolicy p c_m c δ yl μ yu σ =
      (realizedDemand p yu, realizedDemand p yl) := by
  have hreg1 := reg1_lt_of_reg3 hylμ hμyu hσ0 hσub hc hδ hreg3
  simp only [meanMADClosedFormPolicy_apply, not_le_of_gt hreg1, not_le_of_gt hreg3, hsub,
    ↓reduceIte]

/-- Regime 3(b) branch: aggressive quick response `(d_μ, d_yl)` under moderate fabric cost. -/
theorem meanMADClosedFormPolicy_case3b {p c_m c δ yl μ yu σ : ℝ}
    (hylμ : yl < μ) (hμyu : μ < yu) (hσ0 : 0 ≤ σ)
    (hσub : σ / (2 * (μ - yl)) + σ / (2 * (yu - μ)) ≤ 1)
    (hc : 0 ≤ c) (hδ : 0 ≤ δ)
    (hreg3 : (Optimization.meanMADWeights yl yu μ σ 1 +
        Optimization.meanMADWeights yl yu μ σ 2) * δ <
      Optimization.meanMADWeights yl yu μ σ 0 * c)
    (hsub1 : Optimization.meanMADWeights yl yu μ σ 2 * (p - c - δ) < c_m)
    (hsub2 : c_m ≤ (Optimization.meanMADWeights yl yu μ σ 1 +
      Optimization.meanMADWeights yl yu μ σ 2) * (p - c - δ)) :
    meanMADClosedFormPolicy p c_m c δ yl μ yu σ =
      (realizedDemand p μ, realizedDemand p yl) := by
  have hreg1 := reg1_lt_of_reg3 hylμ hμyu hσ0 hσub hc hδ hreg3
  simp only [meanMADClosedFormPolicy_apply, not_le_of_gt hreg1, not_le_of_gt hreg3,
    not_le_of_gt hsub1, hsub2, ↓reduceIte]

/-- Regime 3(c) branch: aggressive quick response shifting to `(d_yl, d_yl)` under high fabric
cost. -/
theorem meanMADClosedFormPolicy_case3c {p c_m c δ yl μ yu σ : ℝ}
    (hylμ : yl < μ) (hμyu : μ < yu) (hσ0 : 0 ≤ σ)
    (hσub : σ / (2 * (μ - yl)) + σ / (2 * (yu - μ)) ≤ 1)
    (hc : 0 ≤ c) (hδ : 0 ≤ δ) (hp : c + δ ≤ p)
    (hreg3 : (Optimization.meanMADWeights yl yu μ σ 1 +
        Optimization.meanMADWeights yl yu μ σ 2) * δ <
      Optimization.meanMADWeights yl yu μ σ 0 * c)
    (hsub : (Optimization.meanMADWeights yl yu μ σ 1 +
      Optimization.meanMADWeights yl yu μ σ 2) * (p - c - δ) < c_m) :
    meanMADClosedFormPolicy p c_m c δ yl μ yu σ =
      (realizedDemand p yl, realizedDemand p yl) := by
  have hw1 : 0 ≤ Optimization.meanMADWeights yl yu μ σ 1 :=
    (Optimization.isWeightVec_meanMADWeights hylμ hμyu hσ0 hσub).nonneg 1
  have hreg1 := reg1_lt_of_reg3 hylμ hμyu hσ0 hσub hc hδ hreg3
  have hsub0 : Optimization.meanMADWeights yl yu μ σ 2 * (p - c - δ) < c_m := by
    linarith [mul_nonneg hw1 (by linarith : 0 ≤ p - c - δ)]
  simp only [meanMADClosedFormPolicy_apply, not_le_of_gt hreg1, not_le_of_gt hreg3,
    not_le_of_gt hsub0, not_le_of_gt hsub, ↓reduceIte]

private lemma sub_nonneg_of_eq_mul {a b s g : ℝ} (h : a - b = s * g) (hs : 0 ≤ s) (hg : 0 ≤ g) :
    b ≤ a := by
  linarith [mul_nonneg hs hg]

private lemma sub_nonpos_of_eq_mul {a b s g : ℝ} (h : a - b = s * g) (hs : s ≤ 0) (hg : 0 ≤ g) :
    a ≤ b := by
  linarith [mul_nonpos_of_nonpos_of_nonneg hs hg]

private lemma six_cand_le {p c_m c δ yl μ yu σ M : ℝ} {xq : ℝ × ℝ}
    (hxq : xq ∈ ({(realizedDemand p yl, realizedDemand p yl),
      (realizedDemand p μ, realizedDemand p yl),
      (realizedDemand p μ, realizedDemand p μ),
      (realizedDemand p yu, realizedDemand p yl),
      (realizedDemand p yu, realizedDemand p μ),
      (realizedDemand p yu, realizedDemand p yu)} : Set (ℝ × ℝ)))
    (h1 : meanMADObj p c_m c δ yl μ yu σ (realizedDemand p yl) (realizedDemand p yl) ≤ M)
    (h2 : meanMADObj p c_m c δ yl μ yu σ (realizedDemand p μ) (realizedDemand p yl) ≤ M)
    (h3 : meanMADObj p c_m c δ yl μ yu σ (realizedDemand p μ) (realizedDemand p μ) ≤ M)
    (h4 : meanMADObj p c_m c δ yl μ yu σ (realizedDemand p yu) (realizedDemand p yl) ≤ M)
    (h5 : meanMADObj p c_m c δ yl μ yu σ (realizedDemand p yu) (realizedDemand p μ) ≤ M)
    (h6 : meanMADObj p c_m c δ yl μ yu σ (realizedDemand p yu) (realizedDemand p yu) ≤ M) :
    meanMADObj p c_m c δ yl μ yu σ xq.1 xq.2 ≤ M := by
  rcases hxq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5
  · exact h6

/-- Dominance of `meanMADClosedFormPolicy` over every discrete candidate in
`meanMADCandidateSet p yl μ yu`. -/
theorem le_meanMADObj_meanMADClosedFormPolicy {p c_m c δ yl μ yu σ : ℝ}
    (hylμ : yl < μ) (hμyu : μ < yu) (hσ0 : 0 ≤ σ)
    (hσub : σ / (2 * (μ - yl)) + σ / (2 * (yu - μ)) ≤ 1)
    (hc : 0 ≤ c) (hδ : 0 ≤ δ) (hp : c + δ ≤ p) (hp1 : p ≤ 1)
    {xq : ℝ × ℝ} (hxq : xq ∈ meanMADCandidateSet p yl μ yu) :
    let xqStar := meanMADClosedFormPolicy p c_m c δ yl μ yu σ
    meanMADObj p c_m c δ yl μ yu σ xq.1 xq.2 ≤
      meanMADObj p c_m c δ yl μ yu σ xqStar.1 xqStar.2 := by
  dsimp only
  have hdl_dm : 0 ≤ realizedDemand p μ - realizedDemand p yl :=
    sub_nonneg.mpr (realizedDemand_mono hp1 hylμ.le)
  have hdm_du : 0 ≤ realizedDemand p yu - realizedDemand p μ :=
    sub_nonneg.mpr (realizedDemand_mono hp1 hμyu.le)
  have hw1 : 0 ≤ Optimization.meanMADWeights yl yu μ σ 1 :=
    (Optimization.isWeightVec_meanMADWeights hylμ hμyu hσ0 hσub).nonneg 1
  have hp0 : 0 ≤ p := by linarith
  have hp_margin : 0 ≤ p - c - δ := by linarith
  have hw1_c : 0 ≤ Optimization.meanMADWeights yl yu μ σ 1 * c := mul_nonneg hw1 hc
  have hw1_δ : 0 ≤ Optimization.meanMADWeights yl yu μ σ 1 * δ := mul_nonneg hw1 hδ
  have hw1_p : 0 ≤ Optimization.meanMADWeights yl yu μ σ 1 * p := mul_nonneg hw1 hp0
  have hw1_m : 0 ≤ Optimization.meanMADWeights yl yu μ σ 1 * (p - c - δ) :=
    mul_nonneg hw1 hp_margin
  have hd1 := meanMADObj_dm_dm_sub_dm_dl (p := p) (c_m := c_m) (c := c) (δ := δ) (yu := yu)
    (σ := σ) hp1 hylμ
  have hd2 := meanMADObj_du_du_sub_du_dm (p := p) (c_m := c_m) (c := c) (δ := δ) (σ := σ)
    hp1 hylμ hμyu
  have hd3 := meanMADObj_du_dm_sub_du_dl (p := p) (c_m := c_m) (c := c) (δ := δ) (σ := σ)
    hp1 hylμ hμyu
  have hd4 := meanMADObj_du_du_sub_dm_dm (p := p) (c_m := c_m) (c := c) (δ := δ) (σ := σ)
    hp1 hylμ hμyu
  have hd5 := meanMADObj_dm_dm_sub_dl_dl (p := p) (c_m := c_m) (c := c) (δ := δ) (yu := yu)
    (σ := σ) hp1 hylμ
  have hd6 := meanMADObj_du_dm_sub_dm_dm (p := p) (c_m := c_m) (c := c) (δ := δ) (σ := σ)
    hp1 hylμ hμyu
  have hd7 := meanMADObj_du_dl_sub_dm_dl (p := p) (c_m := c_m) (c := c) (δ := δ) (σ := σ)
    hp1 hylμ hμyu
  have hd8 := meanMADObj_dm_dl_sub_dl_dl (p := p) (c_m := c_m) (c := c) (δ := δ) (yu := yu)
    (σ := σ) hp1 hylμ
  dsimp only at hd1 hd2 hd3 hd4 hd5 hd6 hd7 hd8
  rw [meanMADCandidateSet_eq_six hp1 hylμ.le hμyu.le] at hxq
  rw [meanMADClosedFormPolicy_apply]
  dsimp only
  by_cases h_r1 : (Optimization.meanMADWeights yl yu μ σ 0 +
      Optimization.meanMADWeights yl yu μ σ 1) * c ≤
    Optimization.meanMADWeights yl yu μ σ 2 * δ
  · simp only [h_r1, ↓reduceIte]
    have hq_m := sub_nonneg_of_eq_mul hd1 (by linarith) hdl_dm
    have hq_u1 := sub_nonneg_of_eq_mul hd3 (by linarith) hdl_dm
    have hq_u2 := sub_nonneg_of_eq_mul hd2 (by linarith) hdm_du
    split_ifs with h_1a h_1b
    · have hx1 := sub_nonneg_of_eq_mul hd4 (by linarith) hdm_du
      have hx2 := sub_nonneg_of_eq_mul hd5 (by linarith) hdl_dm
      exact six_cand_le hxq (hx2.trans hx1) (hq_m.trans hx1) hx1 (hq_u1.trans hq_u2) hq_u2 le_rfl
    · have hx1 := sub_nonpos_of_eq_mul hd4 (by linarith) hdm_du
      have hx2 := sub_nonneg_of_eq_mul hd5 (by linarith) hdl_dm
      exact six_cand_le hxq hx2 hq_m le_rfl ((hq_u1.trans hq_u2).trans hx1) (hq_u2.trans hx1) hx1
    · have hx1 := sub_nonpos_of_eq_mul hd4 (by linarith) hdm_du
      have hx2 := sub_nonpos_of_eq_mul hd5 (by linarith) hdl_dm
      exact six_cand_le hxq le_rfl (hq_m.trans hx2) hx2
        (((hq_u1.trans hq_u2).trans hx1).trans hx2) ((hq_u2.trans hx1).trans hx2) (hx1.trans hx2)
  · simp only [h_r1, ↓reduceIte]
    have hq_u2 := sub_nonpos_of_eq_mul hd2 (by linarith) hdm_du
    by_cases h_r2 : Optimization.meanMADWeights yl yu μ σ 0 * c ≤
        (Optimization.meanMADWeights yl yu μ σ 1 +
          Optimization.meanMADWeights yl yu μ σ 2) * δ
    · simp only [h_r2, ↓reduceIte]
      have hq_m := sub_nonneg_of_eq_mul hd1 (by linarith) hdl_dm
      have hq_u1 := sub_nonneg_of_eq_mul hd3 (by linarith) hdl_dm
      split_ifs with h_2a h_2b
      · have hid : (Optimization.meanMADWeights yl yu μ σ 1 +
              Optimization.meanMADWeights yl yu μ σ 2) * p -
            Optimization.meanMADWeights yl yu μ σ 2 * (p - c - δ) - c =
            Optimization.meanMADWeights yl yu μ σ 1 * (p - c - δ) +
              ((Optimization.meanMADWeights yl yu μ σ 1 +
                Optimization.meanMADWeights yl yu μ σ 2) * δ -
                Optimization.meanMADWeights yl yu μ σ 0 * c) := by
          linear_combination c * meanMADWeights_sum_three yl yu μ σ
        have hx1 := sub_nonneg_of_eq_mul hd6 (by linarith) hdm_du
        have hx2 := sub_nonneg_of_eq_mul hd5 (by linarith) hdl_dm
        exact six_cand_le hxq (hx2.trans hx1) (hq_m.trans hx1) hx1 hq_u1 le_rfl hq_u2
      · have hx1 := sub_nonpos_of_eq_mul hd6 (by linarith) hdm_du
        have hx2 := sub_nonneg_of_eq_mul hd5 (by linarith) hdl_dm
        exact six_cand_le hxq hx2 hq_m le_rfl (hq_u1.trans hx1) hx1 (hq_u2.trans hx1)
      · have hx1 := sub_nonpos_of_eq_mul hd6 (by linarith) hdm_du
        have hx2 := sub_nonpos_of_eq_mul hd5 (by linarith) hdl_dm
        exact six_cand_le hxq le_rfl (hq_m.trans hx2) hx2 ((hq_u1.trans hx1).trans hx2)
          (hx1.trans hx2) ((hq_u2.trans hx1).trans hx2)
    · simp only [h_r2, ↓reduceIte]
      have hq_m := sub_nonpos_of_eq_mul hd1 (by linarith) hdl_dm
      have hq_u1 := sub_nonpos_of_eq_mul hd3 (by linarith) hdl_dm
      split_ifs with h_3a h_3b
      · have hx1 := sub_nonneg_of_eq_mul hd7 (by linarith) hdm_du
        have hx2 := sub_nonneg_of_eq_mul hd8 (by linarith) hdl_dm
        exact six_cand_le hxq (hx2.trans hx1) hx1 (hq_m.trans hx1) le_rfl hq_u1
          (hq_u2.trans hq_u1)
      · have hx1 := sub_nonpos_of_eq_mul hd7 (by linarith) hdm_du
        have hx2 := sub_nonneg_of_eq_mul hd8 (by linarith) hdl_dm
        exact six_cand_le hxq hx2 le_rfl hq_m hx1 (hq_u1.trans hx1)
          ((hq_u2.trans hq_u1).trans hx1)
      · have hx1 := sub_nonpos_of_eq_mul hd7 (by linarith) hdm_du
        have hx2 := sub_nonpos_of_eq_mul hd8 (by linarith) hdl_dm
        exact six_cand_le hxq le_rfl hx2 (hq_m.trans hx2) (hx1.trans hx2)
          ((hq_u1.trans hx1).trans hx2) (((hq_u2.trans hq_u1).trans hx1).trans hx2)

/-- Optimality of `meanMADClosedFormPolicy` over `meanMADCandidateSet p yl μ yu` with respect to
`meanMADObj`. -/
theorem isGreatest_meanMADClosedFormPolicy_candidateSet {p c_m c δ yl μ yu σ : ℝ}
    (hylμ : yl < μ) (hμyu : μ < yu) (hσ0 : 0 ≤ σ)
    (hσub : σ / (2 * (μ - yl)) + σ / (2 * (yu - μ)) ≤ 1)
    (hc : 0 ≤ c) (hδ : 0 ≤ δ) (hp : c + δ ≤ p) (hp1 : p ≤ 1) :
    let xqStar := meanMADClosedFormPolicy p c_m c δ yl μ yu σ
    IsGreatest ((fun xq : ℝ × ℝ ↦ meanMADObj p c_m c δ yl μ yu σ xq.1 xq.2) ''
        meanMADCandidateSet p yl μ yu)
      (meanMADObj p c_m c δ yl μ yu σ xqStar.1 xqStar.2) := by
  refine ⟨⟨meanMADClosedFormPolicy p c_m c δ yl μ yu σ,
    meanMADClosedFormPolicy_mem_candidateSet hp1 hylμ.le hμyu.le, rfl⟩, ?_⟩
  rintro _ ⟨xq, hxq, rfl⟩
  exact le_meanMADObj_meanMADClosedFormPolicy hylμ hμyu hσ0 hσub hc hδ hp hp1 hxq

/-- Closed-form optimality theorem on `demandPolicySet p yl yu`: `meanMADClosedFormPolicy` belongs
to `demandPolicySet p yl yu` and maximizes worst-case expected profit over
`Optimization.meanMADAmbiguity yl yu μ σ` among all policies in `demandPolicySet p yl yu`. -/
theorem isGreatest_meanMADClosedFormPolicy {p c_m c δ yl μ yu σ : ℝ}
    (hylμ : yl < μ) (hμyu : μ < yu) (hσ0 : 0 ≤ σ)
    (hσub : σ / (2 * (μ - yl)) + σ / (2 * (yu - μ)) ≤ 1)
    (hc : 0 ≤ c) (hδ : 0 ≤ δ) (hp : c + δ ≤ p) (hp1 : p ≤ 1) :
    let xqStar := meanMADClosedFormPolicy p c_m c δ yl μ yu σ
    IsGreatest ((fun xq : ℝ × ℝ ↦
        worstCaseProfit p c_m c δ (Optimization.meanMADAmbiguity yl yu μ σ) xq.1 xq.2) ''
          demandPolicySet p yl yu)
      (worstCaseProfit p c_m c δ (Optimization.meanMADAmbiguity yl yu μ σ) xqStar.1 xqStar.2) :=
  isGreatest_worstCaseProfit_demandPolicySet_of_candidateSet hylμ hμyu hσ0 hσub
    (add_nonneg hc hδ) hp hp1
    (meanMADClosedFormPolicy_mem_candidateSet hp1 hylμ.le hμyu.le)
    (isGreatest_meanMADClosedFormPolicy_candidateSet hylμ hμyu hσ0 hσub hc hδ hp hp1)

/-- Pointwise optimality inequality of `meanMADClosedFormPolicy` over every `(x, q) ∈
demandPolicySet p yl yu`. -/
theorem worstCaseProfit_le_meanMADClosedFormPolicy {p c_m c δ yl μ yu σ x q : ℝ}
    (hylμ : yl < μ) (hμyu : μ < yu) (hσ0 : 0 ≤ σ)
    (hσub : σ / (2 * (μ - yl)) + σ / (2 * (yu - μ)) ≤ 1)
    (hc : 0 ≤ c) (hδ : 0 ≤ δ) (hp : c + δ ≤ p) (hp1 : p ≤ 1)
    (hxq : (x, q) ∈ demandPolicySet p yl yu) :
    let xqStar := meanMADClosedFormPolicy p c_m c δ yl μ yu σ
    worstCaseProfit p c_m c δ (Optimization.meanMADAmbiguity yl yu μ σ) x q ≤
      worstCaseProfit p c_m c δ (Optimization.meanMADAmbiguity yl yu μ σ) xqStar.1 xqStar.2 :=
  (isGreatest_meanMADClosedFormPolicy hylμ hμyu hσ0 hσub hc hδ hp hp1).2 ⟨(x, q), hxq, rfl⟩

/-- When `yl = 0` and all standing cost assumptions hold, `meanMADClosedFormPolicy` also maximizes
worst-case expected profit over `intervalPolicySet 0 yu`. -/
theorem isGreatest_meanMADClosedFormPolicy_intervalPolicySet_zero {p c_m c δ μ yu σ : ℝ}
    (hμ0 : 0 < μ) (hμyu : μ < yu) (hσ0 : 0 ≤ σ)
    (hσub : σ / (2 * (μ - 0)) + σ / (2 * (yu - μ)) ≤ 1)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hc_m : 0 ≤ c_m) (hc : 0 ≤ c) (hδ : 0 ≤ δ)
    (hprof : c + δ + c_m ≤ p) :
    let xqStar := meanMADClosedFormPolicy p c_m c δ 0 μ yu σ
    IsGreatest ((fun xq : ℝ × ℝ ↦
        worstCaseProfit p c_m c δ (Optimization.meanMADAmbiguity 0 yu μ σ) xq.1 xq.2) ''
          intervalPolicySet 0 yu)
      (worstCaseProfit p c_m c δ (Optimization.meanMADAmbiguity 0 yu μ σ) xqStar.1 xqStar.2) := by
  dsimp only
  have hp : c + δ ≤ p := by linarith
  have hyu0 : 0 ≤ yu := (hμ0.trans hμyu).le
  have hmem_dem : meanMADClosedFormPolicy p c_m c δ 0 μ yu σ ∈ demandPolicySet p 0 yu :=
    meanMADClosedFormPolicy_mem_demandPolicySet hp1 hμ0.le hμyu.le
  have hmem_int : meanMADClosedFormPolicy p c_m c δ 0 μ yu σ ∈ intervalPolicySet 0 yu :=
    demandPolicySet_zero_subset_intervalPolicySet hp0 hyu0 hmem_dem
  refine ⟨⟨meanMADClosedFormPolicy p c_m c δ 0 μ yu σ, hmem_int, rfl⟩, ?_⟩
  rintro _ ⟨⟨x, q⟩, hxq, rfl⟩
  dsimp only
  obtain ⟨xq', hxq', hle⟩ := exists_demandPolicySet_zero_ge_of_mem_intervalPolicySet
    hμ0 hμyu hσ0 hσub hp1 hc_m hc hδ hprof hxq
  exact hle.trans
    (worstCaseProfit_le_meanMADClosedFormPolicy hμ0 hμyu hσ0 hσub hc hδ hp hp1 hxq')

/-- Counterexample to the printed Case 1(a) threshold `w_yl * p`: at `yl = 0`, `μ = 1`, `yu = 4`,
`σ = 1` (`w = ![1 / 2, 1 / 3, 1 / 6]`), `p = 3 / 5`, `c_m = 3 / 20`, `c = 1 / 20`, `δ = 1 / 4`,
all standing economic and Ben–Tal–Hochman assumptions hold, `(w 0 + w 1) * c ≤ w 2 * δ` and the
printed inequality `c_m + c ≤ w 0 * p` both hold, yet `(d_yu, d_yu)` achieves worst-case expected
profit `-2 / 25` whereas `(d_μ, d_μ)` (selected by `meanMADClosedFormPolicy`) achieves `1 / 25`. -/
theorem meanMAD_closed_form_case1_printed_counterexample :
    let yl : ℝ := 0
    let μ : ℝ := 1
    let yu : ℝ := 4
    let σ : ℝ := 1
    let p : ℝ := 3 / 5
    let c_m : ℝ := 3 / 20
    let c : ℝ := 1 / 20
    let δ : ℝ := 1 / 4
    let w := Optimization.meanMADWeights yl yu μ σ
    0 ≤ yl ∧ yl < μ ∧ μ < yu ∧ 0 ≤ σ ∧
      σ / (2 * (μ - yl)) + σ / (2 * (yu - μ)) ≤ 1 ∧
      p ∈ Set.Ioo 0 1 ∧ 0 ≤ c_m ∧ 0 ≤ c ∧ 0 ≤ δ ∧ c + δ + c_m < p ∧
      (w 0 + w 1) * c ≤ w 2 * δ ∧ c_m + c ≤ w 0 * p ∧
      meanMADClosedFormPolicy p c_m c δ yl μ yu σ =
        (realizedDemand p μ, realizedDemand p μ) ∧
      worstCaseProfit p c_m c δ (Optimization.meanMADAmbiguity yl yu μ σ)
          (realizedDemand p yu) (realizedDemand p yu) = -2 / 25 ∧
      worstCaseProfit p c_m c δ (Optimization.meanMADAmbiguity yl yu μ σ)
          (realizedDemand p μ) (realizedDemand p μ) = 1 / 25 ∧
      worstCaseProfit p c_m c δ (Optimization.meanMADAmbiguity yl yu μ σ)
          (realizedDemand p yu) (realizedDemand p yu) <
        worstCaseProfit p c_m c δ (Optimization.meanMADAmbiguity yl yu μ σ)
          (realizedDemand p μ) (realizedDemand p μ) := by
  dsimp only
  have hpol : meanMADClosedFormPolicy (3 / 5) (3 / 20) (1 / 20) (1 / 4) 0 1 4 1 =
      (realizedDemand (3 / 5) 1, realizedDemand (3 / 5) 1) := by
    refine meanMADClosedFormPolicy_case1b ?_ ?_ ?_ <;>
      simp only [Optimization.meanMADWeights_zero, Optimization.meanMADWeights_one,
        Optimization.meanMADWeights_two] <;>
      norm_num
  have hdu_mem : (realizedDemand (3 / 5) 4, realizedDemand (3 / 5) 4) ∈
      demandPolicySet (3 / 5) 0 4 :=
    meanMADCandidateSet_subset_demandPolicySet (μ := 1) (by norm_num) (by norm_num) (by norm_num)
      (by simp)
  have hdm_mem : (realizedDemand (3 / 5) 1, realizedDemand (3 / 5) 1) ∈
      demandPolicySet (3 / 5) 0 4 :=
    meanMADCandidateSet_subset_demandPolicySet (μ := 1) (by norm_num) (by norm_num) (by norm_num)
      (by simp)
  have hwcp_du : worstCaseProfit (3 / 5) (3 / 20) (1 / 20) (1 / 4)
      (Optimization.meanMADAmbiguity 0 4 1 1)
      (realizedDemand (3 / 5) 4) (realizedDemand (3 / 5) 4) = -2 / 25 := by
    rw [worstCaseProfit_eq_meanMADObj (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) hdu_mem,
      meanMADObj_du_du (by norm_num) (by norm_num) (by norm_num),
      realizedDemand_apply, realizedDemand_apply]
    norm_num
  have hwcp_dm : worstCaseProfit (3 / 5) (3 / 20) (1 / 20) (1 / 4)
      (Optimization.meanMADAmbiguity 0 4 1 1)
      (realizedDemand (3 / 5) 1) (realizedDemand (3 / 5) 1) = 1 / 25 := by
    rw [worstCaseProfit_eq_meanMADObj (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) hdm_mem,
      meanMADObj_dm_dm, Optimization.meanMADWeights_zero, Optimization.meanMADWeights_one,
      Optimization.meanMADWeights_two, realizedDemand_zero, realizedDemand_apply]
    norm_num
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, ?_, ?_, hpol, hwcp_du, hwcp_dm, ?_⟩
  · simp only [Optimization.meanMADWeights_zero, Optimization.meanMADWeights_one,
      Optimization.meanMADWeights_two]
    norm_num
  · simp only [Optimization.meanMADWeights_zero]
    norm_num
  · rw [hwcp_du, hwcp_dm]
    norm_num

end Papers.arxiv_2508_00541
