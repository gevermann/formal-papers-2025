module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Shaoshuai Chu, Alexander Kurganov, Saeed Mohammadian, and Zuduo Zheng, "Central-Upwind Scheme for
the Phase-Transition Traffic Flow Model", arXiv:2504.12153, https://arxiv.org/abs/2504.12153.
Original paper copyright (c) 2025 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2504_12153/README.md. -/

public import Papers.arxiv_2504_12153.Model

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Phase-Transition Traffic Flow State Projection

Formalization of the phase-space projection onto the free-flow curve $L_f$ or the congested
domain $\Omega_c$ from Section 3.1 of Chu, Kurganov, Mohammadian, and Zheng (`arXiv:2504.12153`),
together with its boundary-closed repair at $\rho = \rho^c_{\mathrm{cr}}$ and counterexamples for
the unclosed strict-inequality formulation.

## Main declarations

- `projectStateRaw`, `projectStateRaw_def`, `projectStateRaw_fst`.
- `projectState`, `projectState_def`, `projectState_fst`.
- `projectState_of_le_rhoCrF`, `projectState_of_lt_rhoCrC`, `projectState_of_rhoCrC_le`,
  `projectState_of_lt_lowerBoundary`, `projectState_of_interior`.
- `projectState_eq_of_mem_freeFlowCurve`, `projectState_eq_of_mem_congestedDomain`,
  `projectState_eq_of_mem_union`.
- `projectState_mem_freeFlowCurve_of_le`, `projectState_mem_congestedDomain_of_gt`,
  `projectState_mem_union`, `projectState_idempotent`.
- `projectState_eq_projectStateRaw_of_ne`, `not_mem_union_projectStateRaw_at_rhoCrC`,
  `table1_projectStateRaw_counterexample`.

## Source correspondence

- `CKMZ_PTM_Revised.tex`:
  Section 3.1 (`\label{appc}`, Cases I–IV and vehicle-density preservation) (`projectStateRaw`,
  `projectState`, `projectStateRaw_fst`, `projectState_fst`, `projectState_of_le_rhoCrF`,
  `projectState_of_lt_rhoCrC`, `projectState_of_rhoCrC_le`, `projectState_of_lt_lowerBoundary`,
  `projectState_of_interior`, `projectState_eq_of_mem_freeFlowCurve`,
  `projectState_eq_of_mem_congestedDomain`, `projectState_mem_union`, `projectState_idempotent`).

## Formalization Notes

- **Section 3.1, strict inequality gap at $\rho = \rho^c_{\mathrm{cr}}$**:
  In the literal four-case procedure, Case II requires $\rho^f_{\mathrm{cr}} < \widetilde{\rho} <
  \rho^c_{\mathrm{cr}}$ and Case III requires $\rho^c_{\mathrm{cr}} < \widetilde{\rho}$. Any state
  $(\rho^c_{\mathrm{cr}}, \widetilde{q})$ with $\widetilde{q} > L_1(\rho^c_{\mathrm{cr}}) =
  L_3(\rho^c_{\mathrm{cr}}) \ge L_2(\rho^c_{\mathrm{cr}})$ misses all four branches of
  `projectStateRaw` and stays fixed outside $L_f \cup \Omega_c$
  (`not_mem_union_projectStateRaw_at_rhoCrC`, `table1_projectStateRaw_counterexample`). Because
  $L_1(\rho^c_{\mathrm{cr}}) = L_3(\rho^c_{\mathrm{cr}})$ under parameter admissibility, closing
  Case III to $\rho^c_{\mathrm{cr}} \le \widetilde{\rho}$ (`projectState`) agrees with
  `projectStateRaw` whenever $\widetilde{\rho} \ne \rho^c_{\mathrm{cr}}$ or
  $\widetilde{q} \le L_1(\rho^c_{\mathrm{cr}})$ (`projectState_eq_projectStateRaw_of_ne`), maps
  $[0, \rho_{\max}] \times \mathbb{R}$ into $L_f \cup \Omega_c$, fixes $L_f \cup \Omega_c$, and
  is idempotent.
-/

@[expose] public section

namespace PhaseTransitionTraffic

private lemma lowerBoundary_le_upperBoundary_of_nonneg (p : TrafficFlowParams) [p.IsAdmissible]
    {ρ : ℝ} (hρ : 0 ≤ ρ) : lowerBoundary p ρ ≤ upperBoundary p ρ := by
  have hrm := TrafficFlowParams.IsAdmissible.rhoMax_pos (p := p)
  have hqm := TrafficFlowParams.IsAdmissible.qMinus_lt_qStar (p := p)
  have hqp := TrafficFlowParams.IsAdmissible.qStar_le_qPlus (p := p)
  have hdiff : upperBoundary p ρ - lowerBoundary p ρ =
      ((p.qPlus - p.qMinus) / p.rhoMax) * ρ := by
    rw [upperBoundary_def, lowerBoundary_def]
    ring
  have hnn : 0 ≤ ((p.qPlus - p.qMinus) / p.rhoMax) * ρ :=
    mul_nonneg (div_nonneg (sub_nonneg.mpr (le_trans hqm.le hqp)) hrm.le) hρ
  linarith

/-! ### 1. Literal and Boundary-Closed Projections -/

/-- Literal four-case state projection onto $L_f$ or $\Omega_c$ with strict density inequalities
around $\rho^c_{\mathrm{cr}}$: for $\rho \le \rho^f_{\mathrm{cr}}$, $q$ is replaced with $q(\rho)$;
for $\rho^f_{\mathrm{cr}} < \rho < \rho^c_{\mathrm{cr}}$ and $L_3(\rho) < q$, $q$ is replaced
with $L_3(\rho)$; for $\rho^c_{\mathrm{cr}} < \rho$ and $L_1(\rho) < q$, $q$ is replaced with
$L_1(\rho)$; otherwise, when $q < L_2(\rho)$, $q$ is replaced with $L_2(\rho)$. -/
noncomputable def projectStateRaw (p : TrafficFlowParams) (u : Fin 2 → ℝ) : Fin 2 → ℝ :=
  if u 0 ≤ p.rhoCrF then ![u 0, freeFlowQ p (u 0)]
  else if u 0 < rhoCrC p ∧ congestedSpeedBound p (u 0) < u 1 then
    ![u 0, congestedSpeedBound p (u 0)]
  else if rhoCrC p < u 0 ∧ upperBoundary p (u 0) < u 1 then
    ![u 0, upperBoundary p (u 0)]
  else if u 1 < lowerBoundary p (u 0) then
    ![u 0, lowerBoundary p (u 0)]
  else u

theorem projectStateRaw_def (p : TrafficFlowParams) (u : Fin 2 → ℝ) :
    projectStateRaw p u =
      if u 0 ≤ p.rhoCrF then ![u 0, freeFlowQ p (u 0)]
      else if u 0 < rhoCrC p ∧ congestedSpeedBound p (u 0) < u 1 then
        ![u 0, congestedSpeedBound p (u 0)]
      else if rhoCrC p < u 0 ∧ upperBoundary p (u 0) < u 1 then
        ![u 0, upperBoundary p (u 0)]
      else if u 1 < lowerBoundary p (u 0) then
        ![u 0, lowerBoundary p (u 0)]
      else u := rfl

/-- The literal four-case projection preserves the vehicle density coordinate $\rho$. -/
@[simp, grind =]
theorem projectStateRaw_fst (p : TrafficFlowParams) (u : Fin 2 → ℝ) :
    projectStateRaw p u 0 = u 0 := by
  rw [projectStateRaw_def]
  split_ifs <;> rfl

/-- Boundary-closed state projection onto $L_f \cup \Omega_c$, closing the upper-boundary branch
at $\rho^c_{\mathrm{cr}} \le \rho$ where $L_1(\rho^c_{\mathrm{cr}}) = L_3(\rho^c_{\mathrm{cr}})$
under parameter admissibility. -/
noncomputable def projectState (p : TrafficFlowParams) (u : Fin 2 → ℝ) : Fin 2 → ℝ :=
  if u 0 ≤ p.rhoCrF then ![u 0, freeFlowQ p (u 0)]
  else if u 0 < rhoCrC p ∧ congestedSpeedBound p (u 0) < u 1 then
    ![u 0, congestedSpeedBound p (u 0)]
  else if rhoCrC p ≤ u 0 ∧ upperBoundary p (u 0) < u 1 then
    ![u 0, upperBoundary p (u 0)]
  else if u 1 < lowerBoundary p (u 0) then
    ![u 0, lowerBoundary p (u 0)]
  else u

theorem projectState_def (p : TrafficFlowParams) (u : Fin 2 → ℝ) :
    projectState p u =
      if u 0 ≤ p.rhoCrF then ![u 0, freeFlowQ p (u 0)]
      else if u 0 < rhoCrC p ∧ congestedSpeedBound p (u 0) < u 1 then
        ![u 0, congestedSpeedBound p (u 0)]
      else if rhoCrC p ≤ u 0 ∧ upperBoundary p (u 0) < u 1 then
        ![u 0, upperBoundary p (u 0)]
      else if u 1 < lowerBoundary p (u 0) then
        ![u 0, lowerBoundary p (u 0)]
      else u := rfl

/-- The boundary-closed projection preserves the vehicle density coordinate $\rho$. -/
@[simp, grind =]
theorem projectState_fst (p : TrafficFlowParams) (u : Fin 2 → ℝ) :
    projectState p u 0 = u 0 := by
  rw [projectState_def]
  split_ifs <;> rfl

/-! ### 2. Branch Evaluation Lemmas for `projectState` -/

/-- When $\rho \le \rho^f_{\mathrm{cr}}$, `projectState` projects vertically onto the free-flow
curve $q(\rho)$. -/
theorem projectState_of_le_rhoCrF (p : TrafficFlowParams) {u : Fin 2 → ℝ} (hρ : u 0 ≤ p.rhoCrF) :
    projectState p u = ![u 0, freeFlowQ p (u 0)] := by
  rw [projectState_def, ite_eq_left hρ]

/-- When $\rho^f_{\mathrm{cr}} < \rho < \rho^c_{\mathrm{cr}}$ and $L_3(\rho) < q$, `projectState`
projects vertically down onto $L_3(\rho)$. -/
theorem projectState_of_lt_rhoCrC (p : TrafficFlowParams) {u : Fin 2 → ℝ}
    (hρf : p.rhoCrF < u 0) (hρc : u 0 < rhoCrC p) (hq : congestedSpeedBound p (u 0) < u 1) :
    projectState p u = ![u 0, congestedSpeedBound p (u 0)] := by
  rw [projectState_def, ite_eq_right (not_le.mpr hρf), ite_eq_left ⟨hρc, hq⟩]

/-- When $\rho^f_{\mathrm{cr}} < \rho$, $\rho^c_{\mathrm{cr}} \le \rho$, and $L_1(\rho) < q$,
`projectState` projects vertically down onto $L_1(\rho)$. -/
theorem projectState_of_rhoCrC_le (p : TrafficFlowParams) {u : Fin 2 → ℝ}
    (hρf : p.rhoCrF < u 0) (hρc : rhoCrC p ≤ u 0) (hq : upperBoundary p (u 0) < u 1) :
    projectState p u = ![u 0, upperBoundary p (u 0)] := by
  rw [projectState_def, ite_eq_right (not_le.mpr hρf), ite_eq_right (fun h ↦ not_le.mpr h.1 hρc),
    ite_eq_left ⟨hρc, hq⟩]

/-- Under parameter admissibility, when $\rho^f_{\mathrm{cr}} < \rho$ and $q < L_2(\rho)$,
`projectState` projects vertically up onto $L_2(\rho)$. -/
theorem projectState_of_lt_lowerBoundary (p : TrafficFlowParams) [p.IsAdmissible] {u : Fin 2 → ℝ}
    (hρf : p.rhoCrF < u 0) (hq : u 1 < lowerBoundary p (u 0)) :
    projectState p u = ![u 0, lowerBoundary p (u 0)] := by
  have hnot1 : ¬ u 0 ≤ p.rhoCrF := not_le.mpr hρf
  have hnot2 : ¬ (u 0 < rhoCrC p ∧ congestedSpeedBound p (u 0) < u 1) := by
    rintro ⟨hρc, hq3⟩
    have hρm : u 0 < p.rhoMax := lt_trans hρc (rhoCrC_lt_rhoMax p)
    have hle := lowerBoundary_le_congestedSpeedBound_of_ge_rhoCrF p hρf.le hρm
    linarith
  have hnot3 : ¬ (rhoCrC p ≤ u 0 ∧ upperBoundary p (u 0) < u 1) := by
    rintro ⟨_, hq1⟩
    have h0 : 0 ≤ u 0 := le_trans (TrafficFlowParams.IsAdmissible.rhoCrF_pos (p := p)).le hρf.le
    have hle := lowerBoundary_le_upperBoundary_of_nonneg p h0
    linarith
  rw [projectState_def, ite_eq_right hnot1, ite_eq_right hnot2, ite_eq_right hnot3, ite_eq_left hq]

/-- For $\rho^f_{\mathrm{cr}} < \rho$ and $L_2(\rho) \le q$ bounded above by $L_3(\rho)$ when
$\rho < \rho^c_{\mathrm{cr}}$ and by $L_1(\rho)$ when $\rho^c_{\mathrm{cr}} \le \rho$,
`projectState` acts as the identity. -/
theorem projectState_of_interior (p : TrafficFlowParams) {u : Fin 2 → ℝ}
    (hρf : p.rhoCrF < u 0) (hlow : lowerBoundary p (u 0) ≤ u 1)
    (hcap : u 0 < rhoCrC p → u 1 ≤ congestedSpeedBound p (u 0))
    (hup : rhoCrC p ≤ u 0 → u 1 ≤ upperBoundary p (u 0)) :
    projectState p u = u := by
  rw [projectState_def, ite_eq_right (not_le.mpr hρf),
    ite_eq_right (fun h ↦ not_le.mpr h.2 (hcap h.1)),
    ite_eq_right (fun h ↦ not_le.mpr h.2 (hup h.1)),
    ite_eq_right (not_lt.mpr hlow)]

/-! ### 3. Range, Fixed-Point, and Idempotence Properties -/

/-- `projectState` fixes every point on the free-flow curve $L_f$. -/
theorem projectState_eq_of_mem_freeFlowCurve (p : TrafficFlowParams) {u : Fin 2 → ℝ}
    (hu : u ∈ freeFlowCurve p) : projectState p u = u := by
  rw [mem_freeFlowCurve_iff] at hu
  rw [projectState_of_le_rhoCrF p hu.2.1, ← hu.2.2]
  ext i
  fin_cases i <;> rfl

/-- Under parameter admissibility, `projectState` fixes every point in the congested domain
$\Omega_c$. -/
theorem projectState_eq_of_mem_congestedDomain (p : TrafficFlowParams) [p.IsAdmissible]
    {u : Fin 2 → ℝ} (hu : u ∈ congestedDomain p) : projectState p u = u := by
  rw [mem_congestedDomain_iff] at hu
  rcases hu with ⟨hρf, _, hlow, hup, hcap⟩
  exact projectState_of_interior p hρf hlow
    (fun hρc ↦ hcap (lt_trans hρc (rhoCrC_lt_rhoMax p))) (fun _ ↦ hup)

/-- Under parameter admissibility, `projectState` acts as the identity on $L_f \cup \Omega_c$. -/
theorem projectState_eq_of_mem_union (p : TrafficFlowParams) [p.IsAdmissible] {u : Fin 2 → ℝ}
    (hu : u ∈ freeFlowCurve p ∪ congestedDomain p) : projectState p u = u :=
  hu.elim (projectState_eq_of_mem_freeFlowCurve p) (projectState_eq_of_mem_congestedDomain p)

/-- For $0 \le \rho \le \rho^f_{\mathrm{cr}}$, `projectState` maps $(\rho, q)$ onto $L_f$. -/
theorem projectState_mem_freeFlowCurve_of_le (p : TrafficFlowParams) {u : Fin 2 → ℝ}
    (h0 : 0 ≤ u 0) (hρ : u 0 ≤ p.rhoCrF) :
    projectState p u ∈ freeFlowCurve p := by
  rw [projectState_of_le_rhoCrF p hρ, mem_freeFlowCurve_iff]
  exact ⟨h0, hρ, rfl⟩

/-- Under parameter admissibility, for $\rho^f_{\mathrm{cr}} < \rho \le \rho_{\max}$,
`projectState` maps $(\rho, q)$ into $\Omega_c$. -/
theorem projectState_mem_congestedDomain_of_gt (p : TrafficFlowParams) [p.IsAdmissible]
    {u : Fin 2 → ℝ} (hρf : p.rhoCrF < u 0) (hρm : u 0 ≤ p.rhoMax) :
    projectState p u ∈ congestedDomain p := by
  have h0 : 0 ≤ u 0 := le_trans (TrafficFlowParams.IsAdmissible.rhoCrF_pos (p := p)).le hρf.le
  by_cases hq2 : u 1 < lowerBoundary p (u 0)
  · rw [projectState_of_lt_lowerBoundary p hρf hq2, mem_congestedDomain_iff]
    exact ⟨hρf, hρm, le_rfl, lowerBoundary_le_upperBoundary p ⟨h0, hρm⟩,
      fun hlt ↦ lowerBoundary_le_congestedSpeedBound_of_ge_rhoCrF p hρf.le hlt⟩
  · have hge2 : lowerBoundary p (u 0) ≤ u 1 := not_lt.mp hq2
    by_cases hlt_c : u 0 < rhoCrC p
    · have hρm_lt : u 0 < p.rhoMax := lt_trans hlt_c (rhoCrC_lt_rhoMax p)
      by_cases hq3 : congestedSpeedBound p (u 0) < u 1
      · rw [projectState_of_lt_rhoCrC p hρf hlt_c hq3, mem_congestedDomain_iff]
        exact ⟨hρf, hρm, lowerBoundary_le_congestedSpeedBound_of_ge_rhoCrF p hρf.le hρm_lt,
          (congestedSpeedBound_le_upperBoundary_iff p h0 hρm_lt).mpr hlt_c.le, fun _ ↦ le_rfl⟩
      · have hle3 : u 1 ≤ congestedSpeedBound p (u 0) := not_lt.mp hq3
        rw [projectState_of_interior p hρf hge2 (fun _ ↦ hle3)
          (fun hge_c ↦ absurd hge_c (not_le.mpr hlt_c)), mem_congestedDomain_iff]
        exact ⟨hρf, hρm, hge2,
          le_trans hle3 ((congestedSpeedBound_le_upperBoundary_iff p h0 hρm_lt).mpr hlt_c.le),
          fun _ ↦ hle3⟩
    · have hge_c : rhoCrC p ≤ u 0 := not_lt.mp hlt_c
      by_cases hq1 : upperBoundary p (u 0) < u 1
      · rw [projectState_of_rhoCrC_le p hρf hge_c hq1, mem_congestedDomain_iff]
        exact ⟨hρf, hρm, lowerBoundary_le_upperBoundary p ⟨h0, hρm⟩, le_rfl,
          fun hlt ↦ (upperBoundary_le_congestedSpeedBound_iff p h0 hlt).mpr hge_c⟩
      · have hle1 : u 1 ≤ upperBoundary p (u 0) := not_lt.mp hq1
        rw [projectState_of_interior p hρf hge2 (fun hlt ↦ absurd hlt (not_lt.mpr hge_c))
          (fun _ ↦ hle1), mem_congestedDomain_iff]
        exact ⟨hρf, hρm, hge2, hle1,
          fun hlt ↦ le_trans hle1 ((upperBoundary_le_congestedSpeedBound_iff p h0 hlt).mpr hge_c)⟩

/-- Under parameter admissibility, `projectState` maps every physical density state
$(\rho, q)$ with $\rho \in [0, \rho_{\max}]$ into $L_f \cup \Omega_c$. -/
theorem projectState_mem_union (p : TrafficFlowParams) [p.IsAdmissible] {u : Fin 2 → ℝ}
    (hu : u 0 ∈ Set.Icc 0 p.rhoMax) :
    projectState p u ∈ freeFlowCurve p ∪ congestedDomain p := by
  rcases le_or_gt (u 0) p.rhoCrF with hle | hgt
  · exact Or.inl (projectState_mem_freeFlowCurve_of_le p hu.1 hle)
  · exact Or.inr (projectState_mem_congestedDomain_of_gt p hgt hu.2)

/-- Under parameter admissibility, `projectState` is idempotent on
$[0, \rho_{\max}] \times \mathbb{R}$. -/
theorem projectState_idempotent (p : TrafficFlowParams) [p.IsAdmissible] {u : Fin 2 → ℝ}
    (hu : u 0 ∈ Set.Icc 0 p.rhoMax) :
    projectState p (projectState p u) = projectState p u :=
  projectState_eq_of_mem_union p (projectState_mem_union p hu)

/-! ### 4. Comparison with `projectStateRaw` and Counterexamples at $\rho^c_{\mathrm{cr}}$ -/

/-- `projectState` agrees with `projectStateRaw` whenever $\rho \ne \rho^c_{\mathrm{cr}}$ or
$q \le L_1(\rho^c_{\mathrm{cr}})$. -/
theorem projectState_eq_projectStateRaw_of_ne (p : TrafficFlowParams) {u : Fin 2 → ℝ}
    (hu : u 0 ≠ rhoCrC p ∨ u 1 ≤ upperBoundary p (rhoCrC p)) :
    projectState p u = projectStateRaw p u := by
  rw [projectState_def, projectStateRaw_def]
  have hiff : (rhoCrC p ≤ u 0 ∧ upperBoundary p (u 0) < u 1) ↔
      (rhoCrC p < u 0 ∧ upperBoundary p (u 0) < u 1) := by
    constructor
    · rintro ⟨hle, hq⟩
      rcases lt_or_eq_of_le hle with hlt | heq
      · exact ⟨hlt, hq⟩
      · rcases hu with hne | hle1
        · exact absurd heq.symm hne
        · rw [← heq] at hq
          exact absurd hq (not_lt.mpr hle1)
    · exact fun ⟨hlt, hq⟩ ↦ ⟨hlt.le, hq⟩
  simp only [hiff]

/-- For any admissible parameters, the state $(\rho^c_{\mathrm{cr}}, L_1(\rho^c_{\mathrm{cr}}) + 1)$
lies in $[0, \rho_{\max}] \times \mathbb{R}$ and is left fixed by `projectStateRaw` outside
$L_f \cup \Omega_c$, whereas `projectState` maps it into $\Omega_c$. -/
theorem not_mem_union_projectStateRaw_at_rhoCrC (p : TrafficFlowParams) [p.IsAdmissible] :
    let u : Fin 2 → ℝ := ![rhoCrC p, upperBoundary p (rhoCrC p) + 1]
    u 0 ∈ Set.Icc 0 p.rhoMax ∧
      projectStateRaw p u = u ∧
      projectStateRaw p u ∉ freeFlowCurve p ∪ congestedDomain p ∧
      projectState p u ∈ congestedDomain p := by
  intro u
  have hpos : 0 < rhoCrC p := rhoCrC_pos p
  have hlt_max : rhoCrC p < p.rhoMax := rhoCrC_lt_rhoMax p
  have hgt_f : p.rhoCrF < rhoCrC p := rhoCrF_lt_rhoCrC p
  have hu0 : u 0 = rhoCrC p := rfl
  have hu1 : u 1 = upperBoundary p (rhoCrC p) + 1 := rfl
  have hmem_Icc : u 0 ∈ Set.Icc 0 p.rhoMax := ⟨hpos.le, hlt_max.le⟩
  have hlow : lowerBoundary p (u 0) ≤ upperBoundary p (u 0) :=
    lowerBoundary_le_upperBoundary p hmem_Icc
  have hraw : projectStateRaw p u = u := by
    rw [projectStateRaw_def, hu0, hu1, ite_eq_right (not_le.mpr hgt_f),
      ite_eq_right (fun h ↦ lt_irrefl (rhoCrC p) h.1),
      ite_eq_right (fun h ↦ lt_irrefl (rhoCrC p) h.1),
      ite_eq_right (not_lt.mpr (by rw [← hu0]; linarith))]
  have hnot : projectStateRaw p u ∉ freeFlowCurve p ∪ congestedDomain p := by
    rw [hraw]
    rintro (hfree | hcong)
    · rw [mem_freeFlowCurve_iff, hu0] at hfree
      linarith [hfree.2.1]
    · rw [mem_congestedDomain_iff, hu0, hu1] at hcong
      linarith [hcong.2.2.2.1]
  have hproj : projectState p u ∈ congestedDomain p :=
    projectState_mem_congestedDomain_of_gt p hgt_f hlt_max.le
  exact ⟨hmem_Icc, hraw, hnot, hproj⟩

/-- Concrete specialization of `not_mem_union_projectStateRaw_at_rhoCrC` to the empirical Table 1
parameters `table1Params`. -/
theorem table1_projectStateRaw_counterexample :
    let u : Fin 2 → ℝ :=
      ![rhoCrC table1Params, upperBoundary table1Params (rhoCrC table1Params) + 1]
    u 0 ∈ Set.Icc 0 table1Params.rhoMax ∧
      projectStateRaw table1Params u = u ∧
      projectStateRaw table1Params u ∉
        freeFlowCurve table1Params ∪ congestedDomain table1Params ∧
      projectState table1Params u ∈ congestedDomain table1Params :=
  not_mem_union_projectStateRaw_at_rhoCrC table1Params

end PhaseTransitionTraffic
