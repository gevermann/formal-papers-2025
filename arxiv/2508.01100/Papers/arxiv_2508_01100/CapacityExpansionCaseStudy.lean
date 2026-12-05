module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Parth Brahmbhatt, David L. Cole, Victor M.
   Zavala, Styliani Avraamidou, "Benders Decomposition using Graph Modeling and Multi-Parametric
   Programming", arXiv:2508.01100, https://arxiv.org/abs/2508.01100. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_01100.CapacityExpansion

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Stochastic Capacity-Expansion Base Case, Erratum 3, and Non-Vacuity (`arXiv:2508.01100`, Sec. 3.3)

Formalization of the base-case parameterization from Tables
`\ref{tab:mean_values_t4}`–`\ref{tab:stoichiometry}` and Figure `\ref{fig:superstructure}`
(`baseCapacityModel`), the compiling counterexample to the source recourse sign and purchase/sale
bound discrepancies (`erratum_caseStudy_signAndBoundsMismatch`), and a concrete joint non-vacuity
witness for the Cut Equivalence Theorem (`nonVacuity_cutEquivalence_caseStudy`).

## Source correspondence

- `main.tex` (`arXiv:2508.01100`), Section 3.1 (`\eqref{eq:V_def}`),
  Section 3.2 (`\eqref{eq:subproblem_kt}`), and Section 3.3 (Tables `\ref{tab:mean_values_t4}`,
  `\ref{tab:bounds}`, `\ref{tab:stoichiometry}`, Figure `\ref{fig:superstructure}`).

## Formalization Notes

3. `main.tex:589-604`, `662-682`, `764-825`: `eq:V_def_obj` includes an outer minus sign opposite
   to `eq:subproblem_kt` (reversing `γ`/`φ` signs relative to Table 1), and `eq:V_def_c2` /
   `eq:sub_bounds` swap `s_j` and `b_j` (and Nomenclature price roles `γ` vs `φ`) relative to the
   material balance and Tables 1 & 3, collapsing the literal Table 1–3 recourse feasible set to
   `(0, 0, 0)` (`erratum_caseStudy_signAndBoundsMismatch`).
-/

@[expose] public section

open Matrix Set
open scoped BigOperators

namespace Papers.arxiv_2508_01100

/-! ### Tables 1–3 Base Case, Erratum 3, and Non-Vacuity Witness -/

section BaseCaseAndNonVacuity

/-- Mean parameter values from Tables 1–3 (`main.tex:744-826`, `P = Fin 3, J = Fin 3, T = 4`)
for a deterministic mean scenario `K = Fin 1`. -/
def baseCapacityModel : CapacityExpansionModel (Fin 3) (Fin 3) (Fin 1) 4 where
  alpha p t := match p, t with
    | 0, 0 => 1.38 | 0, 1 => 1.67 | 0, 2 => 2.22 | 0, 3 => 3.58
    | 1, 0 => 2.72 | 1, 1 => 3.291 | 1, 2 => 4.381 | 1, 3 => 7.055
    | 2, 0 => 1.76 | 2, 1 => 2.13 | 2, 2 => 2.834 | 2, 3 => 4.565
  beta p t := match p, t with
    | 0, 0 => 85 | 0, 1 => 102.85 | 0, 2 => 136.89 | 0, 3 => 220.46
    | 1, 0 => 73 | 1, 1 => 88.33 | 1, 2 => 117.56 | 1, 3 => 189.34
    | 2, 0 => 110 | 2, 1 => 133.10 | 2, 2 => 177.15 | 2, 3 => 285.31
  E_L p _ := match p with | 0 => 1 | 1 => 10 | 2 => 10
  E_U p _ := match p with | 0 => 6 | 1 => 30 | 2 => 30
  Q_U _ _ := 100
  q0 _ := 0
  sigma p t := match p, t with
    | 0, 0 => 0.40 | 0, 1 => 0.48 | 0, 2 => 0.64 | 0, 3 => 1.03
    | 1, 0 => 0.60 | 1, 1 => 0.72 | 1, 2 => 0.96 | 1, 3 => 1.55
    | 2, 0 => 0.50 | 2, 1 => 0.60 | 2, 2 => 0.80 | 2, 3 => 1.29
  mu j p := match j, p with
    | 1, 0 => 1 | 2, 1 => 1 | 2, 2 => 1 | _, _ => 0
  eta j p := match j, p with
    | 0, 0 => 1.11 | 1, 1 => 1.22 | 1, 2 => 1.05 | _, _ => 0
  pi _ := 1
  A _ j t := match j, t with
    | 0, 0 => 6.00 | 0, 1 => 7.26 | 0, 2 => 9.66 | 0, 3 => 15.56
    | 1, 0 => 20.00 | 1, 1 => 24.20 | 1, 2 => 32.21 | 1, 3 => 51.87
    | 2, _ => 0
  D _ j t := match j, t with
    | 0, _ => 0 | 1, _ => 0
    | 2, 0 => 30.00 | 2, 1 => 36.30 | 2, 2 => 48.31 | 2, 3 => 77.81
  gamma _ j t := match j, t with
    | 0, _ => 0 | 1, _ => 0
    | 2, 0 => 26.20 | 2, 1 => 31.70 | 2, 2 => 42.19 | 2, 3 => 67.95
  phi _ j t := match j, t with
    | 0, 0 => 4.00 | 0, 1 => 4.84 | 0, 2 => 6.44 | 0, 3 => 10.37
    | 1, 0 => 9.60 | 1, 1 => 11.61 | 1, 2 => 15.46 | 1, 3 => 24.90
    | 2, _ => 0

/-- Literal printed period `(k, t)` bounds (`eq:sub_bounds`, `main.tex:672-674`): swaps `b` and `s`
(`s_j ≤ A_{jt}^k`, `b_j ≤ D_{jt}^k`). -/
def printedRecourseFeasible {P J K : Type*} {T : ℕ} [Fintype P]
    (M : CapacityExpansionModel P J K T) (qt : P → ℝ) (k : K) (t : Fin T)
    (pVar : P → ℝ) (b s : J → ℝ) : Prop :=
  (∀ p, 0 ≤ pVar p ∧ pVar p ≤ qt p) ∧
  (∀ j, 0 ≤ s j ∧ s j ≤ M.A k j t) ∧
  (∀ j, 0 ≤ b j ∧ b j ≤ M.D k j t) ∧
  (∀ j, ∑ p : P, (M.mu j p - M.eta j p) * pVar p + b j - s j = 0)

/-- Literal printed full-horizon period term `eq:V_def_obj` (`main.tex:589-594`, outer minus). -/
def printedVDefPeriodTerm {P J K : Type*} {T : ℕ} [Fintype P] [Fintype J]
    (M : CapacityExpansionModel P J K T) (k : K) (t : Fin T)
    (pVar : P → ℝ) (b s : J → ℝ) : ℝ :=
  -(-∑ p : P, M.sigma p t * pVar p + ∑ j : J, M.gamma k j t * b j -
      ∑ j : J, M.phi k j t * s j)

/-- Literal printed single-period recourse objective `eq:subproblem_kt` (`main.tex:664-666`). -/
def printedSubproblemKtObj {P J K : Type*} {T : ℕ} [Fintype P] [Fintype J]
    (M : CapacityExpansionModel P J K T) (k : K) (t : Fin T)
    (pVar : P → ℝ) (b s : J → ℝ) : ℝ :=
  -∑ p : P, M.sigma p t * pVar p + ∑ j : J, M.gamma k j t * b j -
    ∑ j : J, M.phi k j t * s j

/-- **Erratum 3 counterexample (`main.tex:589-604, 662-682, 764-825`)**:
1. Under the literal printed bounds `printedRecourseFeasible` and Tables 1 & 3, every feasible
   recourse flow at `t = 0` collapses to `(p, b, s) = (0, 0, 0)` for any capacity `qt`.
2. Literal `eq:V_def_obj` and literal `eq:subproblem_kt` are exact negatives of one another.
3. Under the consistent `baseCapacityModel` formulation (`b ≤ A`, `s ≤ D`, objective `∑ σ p +
   ∑ φ b - ∑ γ s`), there exists a master-feasible expansion plan `(x, y, q)` and recourse flow
   achieving strictly negative recourse cost (`-180 < -112`), outperforming zero capacity (`0`). -/
theorem erratum_caseStudy_signAndBoundsMismatch :
    (∀ qt pVar b s, printedRecourseFeasible baseCapacityModel qt 0 0 pVar b s →
      pVar = 0 ∧ b = 0 ∧ s = 0) ∧
    (∀ (k : Fin 1) (t : Fin 4) pVar b s,
      printedVDefPeriodTerm baseCapacityModel k t pVar b s =
        -(printedSubproblemKtObj baseCapacityModel k t pVar b s)) ∧
    (∃ (x y q : Fin 3 → Fin 4 → ℝ) (pVar : Fin 3 → ℝ) (b s : Fin 3 → ℝ),
      baseCapacityModel.IsMasterFeasible x y q ∧
      baseCapacityModel.IsPeriodRecourseFeasible (fun p ↦ q p 0) 0 0 pVar b s ∧
      baseCapacityModel.periodRecourseObj 0 0 pVar b s < -112 ∧
      baseCapacityModel.periodRecourseVal 0 0 0 = 0) := by
  refine ⟨?_, ?_, ?_⟩
  · intro qt pVar b s ⟨hp, hs, hb, hbal⟩
    have hb0_0 : b 0 = 0 := le_antisymm (by simpa [baseCapacityModel] using (hb 0).2) (hb 0).1
    have hb0_1 : b 1 = 0 := le_antisymm (by simpa [baseCapacityModel] using (hb 1).2) (hb 1).1
    have hs0_2 : s 2 = 0 := le_antisymm (by simpa [baseCapacityModel] using (hs 2).2) (hs 2).1
    have hbal0 := hbal 0
    have hbal1 := hbal 1
    have hbal2 := hbal 2
    simp only [Fin.sum_univ_three, baseCapacityModel] at hbal0 hbal1 hbal2
    have hp0_0 : pVar 0 = 0 := by linarith [(hp 0).1, (hs 0).1]
    have hs0_0 : s 0 = 0 := by linarith [(hp 0).1, (hs 0).1]
    have hp0_1 : pVar 1 = 0 := by linarith [(hp 1).1, (hp 2).1, (hs 1).1]
    have hp0_2 : pVar 2 = 0 := by linarith [(hp 1).1, (hp 2).1, (hs 1).1]
    have hs0_1 : s 1 = 0 := by linarith [(hp 1).1, (hp 2).1, (hs 1).1]
    have hb0_2 : b 2 = 0 := by linarith
    refine ⟨?_, ?_, ?_⟩
    · ext i; fin_cases i <;> assumption
    · ext i; fin_cases i <;> assumption
    · ext i; fin_cases i <;> assumption
  · intro k t pVar b s
    simp [printedVDefPeriodTerm, printedSubproblemKtObj]
  · let x : Fin 3 → Fin 4 → ℝ :=
      fun p t ↦ if t = 0 then match p with | 0 => 6 | 1 => 0 | 2 => 10 else 0
    let y : Fin 3 → Fin 4 → ℝ :=
      fun p t ↦ if t = 0 then match p with | 0 => 1 | 1 => 0 | 2 => 1 else 0
    let q : Fin 3 → Fin 4 → ℝ := fun p _ ↦ match p with | 0 => 6 | 1 => 0 | 2 => 10
    let pVar : Fin 3 → ℝ := fun p ↦ match p with | 0 => 5 | 1 => 0 | 2 => 10
    let b : Fin 3 → ℝ := fun j ↦ match j with | 0 => 5.55 | 1 => 5.5 | 2 => 0
    let s : Fin 3 → ℝ := fun j ↦ match j with | 0 => 0 | 1 => 0 | 2 => 10
    refine ⟨x, y, q, pVar, b, s, ?_, ?_, ?_, ?_⟩
    · intro p t
      fin_cases p <;> fin_cases t <;>
        simp [x, y, q, baseCapacityModel, prevCumCap_apply] <;> norm_num
    · refine ⟨fun p ↦ ?_, fun j ↦ ?_, fun j ↦ ?_, fun j ↦ ?_⟩
      · (fin_cases p <;> simp [pVar, q]); norm_num
      · fin_cases j <;> simp [b, baseCapacityModel] <;> norm_num
      · (fin_cases j <;> simp [s, baseCapacityModel]); norm_num
      · fin_cases j <;> simp [Fin.sum_univ_three, pVar, b, s, baseCapacityModel] <;> norm_num
    · simp only [CapacityExpansionModel.periodRecourseObj_apply, Fin.sum_univ_three, pVar, b, s,
        baseCapacityModel]
      norm_num
    · rw [CapacityExpansionModel.periodRecourseVal_def]
      refine le_antisymm ?_ ?_
      · exact csInf_le baseCapacityModel.bddBelow_periodRecourse
          ⟨(0, 0, 0), baseCapacityModel.zero_isPeriodRecourseFeasible
            (fun _ ↦ le_rfl) (fun j ↦ by fin_cases j <;> norm_num [baseCapacityModel])
            (fun j ↦ by fin_cases j <;> norm_num [baseCapacityModel]),
            by simp [CapacityExpansionModel.periodRecourseObj_apply]⟩
      · refine le_csInf ⟨0, (0, 0, 0), baseCapacityModel.zero_isPeriodRecourseFeasible
            (fun _ ↦ le_rfl) (fun j ↦ by fin_cases j <;> norm_num [baseCapacityModel])
            (fun j ↦ by fin_cases j <;> norm_num [baseCapacityModel]),
            by simp [CapacityExpansionModel.periodRecourseObj_apply]⟩ ?_
        rintro _ ⟨⟨p', b', s'⟩, ⟨hp, hb, hs, hbal⟩, rfl⟩
        simp only [CapacityExpansionModel.periodRecourseObj_apply, Fin.sum_univ_three,
          baseCapacityModel]
        have hp0 : p' 0 = 0 := le_antisymm (by simpa using (hp 0).2) (hp 0).1
        have hp1 : p' 1 = 0 := le_antisymm (by simpa using (hp 1).2) (hp 1).1
        have hp2 : p' 2 = 0 := le_antisymm (by simpa using (hp 2).2) (hp 2).1
        have hb2 : b' 2 = 0 := le_antisymm (by simpa [baseCapacityModel] using (hb 2).2) (hb 2).1
        have hbal2 := hbal 2
        simp only [Fin.sum_univ_three, baseCapacityModel, hp0, hp1, hp2, hb2] at hbal2
        have hs2 : s' 2 = 0 := by linarith
        have hb0 : 0 ≤ b' 0 := (hb 0).1
        have hb1 : 0 ≤ b' 1 := (hb 1).1
        linarith

private lemma sum_coe_K3_sub {α : Type*} [DecidableEq α] {k1 k2 k3 : α}
    (h12 : k1 ≠ k2) (h13 : k1 ≠ k3) (h23 : k2 ≠ k3)
    (g : {i : α // i ∈ ({k1, k2, k3} : Finset α)} → ℝ) :
    (∑ i : {i : α // i ∈ ({k1, k2, k3} : Finset α)}, g i) =
      g ⟨k1, by simp⟩ + g ⟨k2, by simp⟩ + g ⟨k3, by simp⟩ := by
  let K : Finset α := {k1, k2, k3}
  let f : α → ℝ := fun a ↦ if ha : a ∈ K then g ⟨a, ha⟩ else 0
  have hf : ∀ i : {a // a ∈ K}, g i = f i.1 := fun i ↦ by simp [f, i.2]
  simp_rw [hf]
  rw [Finset.sum_coe_sort K f]
  have hk1 : k1 ∈ K := by simp [K]
  have hk2 : k2 ∈ K := by simp [K]
  have hk3 : k3 ∈ K := by simp [K]
  rw [Finset.sum_insert (by simp [h12, h13]), Finset.sum_insert (by simp [h23]),
    Finset.sum_singleton]
  simp only [f, hk1, hk2, hk3, ↓reduceDIte]
  ring

private lemma sum_primal_1_1_1 (g : (Empty ⊕ (Fin 1 ⊕ Fin 1 ⊕ Fin 1)) ⊕ Fin 1 → ℝ) :
    (∑ row : (Empty ⊕ (Fin 1 ⊕ Fin 1 ⊕ Fin 1)) ⊕ Fin 1, g row) =
      g (.inl (.inr (.inl 0))) + g (.inl (.inr (.inr (.inl 0)))) +
        g (.inl (.inr (.inr (.inr 0)))) + g (.inr 0) := by
  simp [Fintype.sum_sum_type, add_assoc]

/-- **Joint non-vacuity witness for the Cut Equivalence Theorem**: on a non-degenerate 1-process,
1-chemical capacity-expansion subproblem (`μ = 1, η = 0, σ = 2, φ = 25, γ = 20, A = 10, D = 10`)
around `q_t = 4`, explicitly exhibits a two-sided inverse `A_AS_inv` of the 4×4 active-set basis
and proves all hypotheses of `cutEquivalence_classical_eq_mpSurrogate`, `isBendersCut_mpSurrogate`,
and `hasFDerivAt_activeSetSurrogateObj` hold jointly with strictly positive multipliers and nonzero
optimal value `-72`. -/
theorem nonVacuity_cutEquivalence_caseStudy :
    let M : CapacityExpansionModel (Fin 1) (Fin 1) (Fin 1) 1 :=
      { alpha := fun _ _ ↦ 1
        beta := fun _ _ ↦ 1
        E_L := fun _ _ ↦ 1
        E_U := fun _ _ ↦ 10
        Q_U := fun _ _ ↦ 10
        q0 := 0
        sigma := fun _ _ ↦ 2
        mu := fun _ _ ↦ 1
        eta := fun _ _ ↦ 0
        pi := fun _ ↦ 1
        A := fun _ _ _ ↦ 10
        D := fun _ _ _ ↦ 10
        gamma := fun _ _ _ ↦ 20
        phi := fun _ _ _ ↦ 25 }
    let S := M.toPeriodScenarioSubproblem
    let K : Finset
        (CapacityExpansionModel.PeriodAwRow (Fin 1) (Fin 1) ⊕
          (Empty ⊕ CapacityExpansionModel.PeriodLinkRow (Fin 1) (Fin 1))) :=
      {.inl (.buyNonneg 0), .inl (.balGe 0), .inr (.inr (.cap 0))}
    let k1 :
        CapacityExpansionModel.PeriodAwRow (Fin 1) (Fin 1) ⊕
          (Empty ⊕ CapacityExpansionModel.PeriodLinkRow (Fin 1) (Fin 1)) :=
      .inl (.buyNonneg 0)
    let k3 :
        CapacityExpansionModel.PeriodAwRow (Fin 1) (Fin 1) ⊕
          (Empty ⊕ CapacityExpansionModel.PeriodLinkRow (Fin 1) (Fin 1)) :=
      .inr (.inr (.cap 0))
    let A_AS_inv : Matrix ((Empty ⊕ (Fin 1 ⊕ Fin 1 ⊕ Fin 1)) ⊕ Fin 1)
        ({i // i ∈ K} ⊕ Fin 1) ℝ :=
      Matrix.of fun row col ↦
        match row with
        | .inl (.inl e) => Empty.elim e
        | .inl (.inr (.inl _)) =>
          match col with
          | .inl i => if i.1 = k3 then 1 else 0
          | .inr _ => 1
        | .inl (.inr (.inr (.inl _))) =>
          match col with
          | .inl i => if i.1 = k1 then -1 else 0
          | .inr _ => 0
        | .inl (.inr (.inr (.inr _))) =>
          match col with
          | .inl i => if i.1 = k1 then -1 else 1
          | .inr _ => 1
        | .inr _ =>
          match col with
          | .inl _ => 0
          | .inr _ => 1
    let qt : Fin 1 → ℝ := fun _ ↦ 4
    let cwk := M.periodCostParam 0 0
    let qwk := M.periodRhsParam 0 0
    let θBar := Sum.elim qt (Sum.elim cwk qwk)
    let phiBar := S.toMPLPProblem.obj θBar
      (activeSetAffineMatrix S.toMPLPProblem K A_AS_inv *ᵥ θBar +
        activeSetAffineConst S.toMPLPProblem K A_AS_inv)
    A_AS_inv * activeSetMatrix S.toMPLPProblem K = 1 ∧
      activeSetMatrix S.toMPLPProblem K * A_AS_inv = 1 ∧
      θBar ∈ S.toMPLPProblem.paramSet ∧
      (∀ i, i ∉ K →
        (S.toMPLPProblem.A *ᵥ
          (activeSetAffineMatrix S.toMPLPProblem K A_AS_inv *ᵥ θBar +
            activeSetAffineConst S.toMPLPProblem K A_AS_inv)) i ≤
          S.toMPLPProblem.b i + (S.toMPLPProblem.F *ᵥ θBar) i) ∧
      (∀ i : {i // i ∈ K}, 0 < activeSetMultiplier S.toMPLPProblem K A_AS_inv θBar (.inl i)) ∧
      phiBar = -72 ∧
      mpSurrogateSlope S K A_AS_inv θBar 0 = -18 ∧
      Optimization.IsBendersCut {q : Fin 1 → ℝ | ∀ p, 0 ≤ q p}
        (S.toPolyhedralSubproblem cwk qwk).valueFun
        (mpSurrogateCut S K A_AS_inv θBar phiBar qt) := by
  intro M S K k1 k3 A_AS_inv qt cwk qwk θBar phiBar
  let k2 :
      CapacityExpansionModel.PeriodAwRow (Fin 1) (Fin 1) ⊕
        (Empty ⊕ CapacityExpansionModel.PeriodLinkRow (Fin 1) (Fin 1)) :=
    .inl (.balGe 0)
  have hk12 : k1 ≠ k2 := by decide
  have hk13 : k1 ≠ k3 := by decide
  have hk23 : k2 ≠ k3 := by decide
  have hL : A_AS_inv * activeSetMatrix S.toMPLPProblem K = 1 := by
    ext row col
    · rcases row with (e | p | j | j) | p <;>
        [exact Empty.elim e; fin_cases p; fin_cases j; fin_cases j; fin_cases p]
      all_goals
        rcases col with (e' | p' | j' | j') | p' <;>
          [exact Empty.elim e'; fin_cases p'; fin_cases j'; fin_cases j'; fin_cases p']
      all_goals
        rw [Matrix.mul_apply, Fintype.sum_sum_type, sum_coe_K3_sub hk12 hk13 hk23,
          Fin.sum_univ_one]
        simp only [activeSetMatrix_inl, activeSetMatrix_inr, k1, k2, k3,
          ScenarioSubproblem.toMPLPProblem_A_inl_inl,
          ScenarioSubproblem.toMPLPProblem_A_inl_inr,
          ScenarioSubproblem.toMPLPProblem_A_inr_inl,
          ScenarioSubproblem.toMPLPProblem_A_inr_inr,
          ScenarioSubproblem.toMPLPProblem_Aeq_inl,
          ScenarioSubproblem.toMPLPProblem_Aeq_inr]
        simp [S, A_AS_inv, k1, k3, M, Matrix.one_apply]
  have hR : activeSetMatrix S.toMPLPProblem K * A_AS_inv = 1 := by
    ext row col
    rcases row with ⟨r, hr⟩ | p <;> rcases col with ⟨c, hc⟩ | q
    · simp only [K, Finset.mem_insert, Finset.mem_singleton] at hr hc
      rcases hr with rfl | rfl | rfl <;> rcases hc with rfl | rfl | rfl <;>
      · rw [Matrix.mul_apply, sum_primal_1_1_1]
        simp only [activeSetMatrix_inl,
          ScenarioSubproblem.toMPLPProblem_A_inl_inl,
          ScenarioSubproblem.toMPLPProblem_A_inl_inr,
          ScenarioSubproblem.toMPLPProblem_A_inr_inl,
          ScenarioSubproblem.toMPLPProblem_A_inr_inr]
        simp [S, M, A_AS_inv, k1, k2, k3, hk12, hk12.symm, hk13, hk13.symm, hk23, hk23.symm]
    · simp only [K, Finset.mem_insert, Finset.mem_singleton] at hr
      fin_cases q
      rcases hr with rfl | rfl | rfl <;>
      · rw [Matrix.mul_apply, sum_primal_1_1_1]
        simp only [activeSetMatrix_inl,
          ScenarioSubproblem.toMPLPProblem_A_inl_inl,
          ScenarioSubproblem.toMPLPProblem_A_inl_inr,
          ScenarioSubproblem.toMPLPProblem_A_inr_inl,
          ScenarioSubproblem.toMPLPProblem_A_inr_inr]
        simp [S, M, A_AS_inv, k1, k3]
    · simp only [K, Finset.mem_insert, Finset.mem_singleton] at hc
      fin_cases p
      rcases hc with rfl | rfl | rfl <;>
      · rw [Matrix.mul_apply, sum_primal_1_1_1]
        simp only [activeSetMatrix_inr, ScenarioSubproblem.toMPLPProblem_Aeq_inl,
          ScenarioSubproblem.toMPLPProblem_Aeq_inr]
        simp [A_AS_inv, k1, k3]
    · fin_cases p; fin_cases q
      rw [Matrix.mul_apply, sum_primal_1_1_1]
      simp only [activeSetMatrix_inr, ScenarioSubproblem.toMPLPProblem_Aeq_inl,
        ScenarioSubproblem.toMPLPProblem_Aeq_inr]
      simp [A_AS_inv, Matrix.one_apply]
  have hθ : θBar ∈ S.toMPLPProblem.paramSet := fun e ↦ Empty.elim e
  let xStar := activeSetAffineMatrix S.toMPLPProblem K A_AS_inv *ᵥ θBar +
    activeSetAffineConst S.toMPLPProblem K A_AS_inv
  have hxStar_b : activeSetAffineConst S.toMPLPProblem K A_AS_inv = 0 := by
    ext row
    rw [activeSetAffineConst_def]
    rcases row with (e | p | j | j) | p
    · exact Empty.elim e
    all_goals
      simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_one, Pi.zero_apply]
      rw [sum_coe_K3_sub hk12 hk13 hk23]
      simp only [activeSetRhsB_inl, activeSetRhsB_inr, k1, k2, k3,
        ScenarioSubproblem.toMPLPProblem_b_inl,
        ScenarioSubproblem.toMPLPProblem_b_inr_inr,
        ScenarioSubproblem.toMPLPProblem_beq_apply]
      simp [S]
  have hFθ : S.toMPLPProblem.F *ᵥ θBar =
      Sum.elim (0 : CapacityExpansionModel.PeriodAwRow (Fin 1) (Fin 1) → ℝ)
        (Sum.elim (0 : Empty → ℝ) qwk) :=
    S.toMPLPProblem_F_mulVec qt cwk qwk
  have hFeqθ : S.toMPLPProblem.Feq *ᵥ θBar = qt :=
    S.toMPLPProblem_Feq_mulVec qt cwk qwk
  have hRhsFθ : ∀ col, (activeSetRhsF S.toMPLPProblem K *ᵥ θBar) col =
      match col with
      | .inl _ => 0
      | .inr _ => 4 := by
    rintro (⟨i, hi⟩ | j)
    · rw [activeSetRhsF_mulVec_inl, hFθ]
      simp only [K, Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl | rfl <;>
        simp [qwk]
    · rw [activeSetRhsF_mulVec_inr, hFeqθ]
  have hFmul : ∀ row, (activeSetAffineMatrix S.toMPLPProblem K A_AS_inv *ᵥ θBar) row =
      match row with
      | .inl (.inl e) => Empty.elim e
      | .inl (.inr (.inl _)) => 4
      | .inl (.inr (.inr (.inl _))) => 0
      | .inl (.inr (.inr (.inr _))) => 4
      | .inr _ => 4 := by
    intro row
    rw [activeSetAffineMatrix_def, ← Matrix.mulVec_mulVec, funext hRhsFθ]
    rcases row with (e | p | j | j) | p
    · exact Empty.elim e
    all_goals
      simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_one]
      rw [sum_coe_K3_sub hk12 hk13 hk23]
      simp [A_AS_inv]
  have hxStar : ∀ row, xStar row = match row with
      | .inl (.inl e) => Empty.elim e
      | .inl (.inr (.inl _)) => 4
      | .inl (.inr (.inr (.inl _))) => 0
      | .inl (.inr (.inr (.inr _))) => 4
      | .inr _ => 4 := by
    intro row
    dsimp [xStar]
    rw [hxStar_b, Pi.zero_apply, add_zero, hFmul row]
  have hbF : S.toMPLPProblem.b + S.toMPLPProblem.F *ᵥ θBar =
      Sum.elim S.bw (Sum.elim S.qwf qwk) :=
    S.toMPLPProblem_b_add_F_mulVec qt cwk qwk
  have hInact : ∀ i, i ∉ K →
      (S.toMPLPProblem.A *ᵥ xStar) i ≤
        S.toMPLPProblem.b i + (S.toMPLPProblem.F *ᵥ θBar) i := by
    intro i hi
    rw [← Pi.add_apply, hbF]
    rcases i with (p | b | s | bal1 | bal2) | (e | p | b | s)
    · fin_cases p
      rw [Matrix.mulVec, dotProduct, sum_primal_1_1_1]
      simp only [ScenarioSubproblem.toMPLPProblem_A_inl_inl,
        ScenarioSubproblem.toMPLPProblem_A_inl_inr]
      simp [S, hxStar]
    · exfalso; apply hi; fin_cases b; simp [K]
    · fin_cases s
      rw [Matrix.mulVec, dotProduct, sum_primal_1_1_1]
      simp only [ScenarioSubproblem.toMPLPProblem_A_inl_inl,
        ScenarioSubproblem.toMPLPProblem_A_inl_inr]
      simp [S, hxStar]
    · fin_cases bal1
      rw [Matrix.mulVec, dotProduct, sum_primal_1_1_1]
      simp only [ScenarioSubproblem.toMPLPProblem_A_inl_inl,
        ScenarioSubproblem.toMPLPProblem_A_inl_inr]
      simp [S, hxStar, M]
    · exfalso; apply hi; fin_cases bal2; simp [K]
    · exact Empty.elim e
    · exfalso; apply hi; fin_cases p; simp [K]
    · fin_cases b
      rw [Matrix.mulVec, dotProduct, sum_primal_1_1_1]
      simp only [ScenarioSubproblem.toMPLPProblem_A_inr_inl,
        ScenarioSubproblem.toMPLPProblem_A_inr_inr]
      simp [S, hxStar, qwk, M]
    · fin_cases s
      rw [Matrix.mulVec, dotProduct, sum_primal_1_1_1]
      simp only [ScenarioSubproblem.toMPLPProblem_A_inr_inl,
        ScenarioSubproblem.toMPLPProblem_A_inr_inr]
      simp [S, hxStar, qwk, M]
      norm_num
  have hcH : S.toMPLPProblem.c + S.toMPLPProblem.H *ᵥ θBar =
      Sum.elim (Sum.elim S.cwf cwk) (0 : Fin 1 → ℝ) :=
    S.toMPLPProblem_c_add_H_mulVec qt cwk qwk
  have hlam : ∀ c, activeSetMultiplier S.toMPLPProblem K A_AS_inv θBar c =
      match c with
      | .inl i => if i.1 = k1 then 5 else if i.1 = k2 then 20 else 18
      | .inr _ => 18 := by
    intro c
    rw [activeSetMultiplier_apply, hcH]
    rcases c with ⟨x, hx⟩ | q
    · simp only [K, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · rw [Pi.neg_apply, Matrix.mulVec, dotProduct, sum_primal_1_1_1]
        simp [A_AS_inv, k1, k3, hk13, cwk, M]
        norm_num
      · rw [Pi.neg_apply, Matrix.mulVec, dotProduct, sum_primal_1_1_1]
        simp [A_AS_inv, k1, k2, k3, hk12.symm, hk23, cwk, M]
      · rw [Pi.neg_apply, Matrix.mulVec, dotProduct, sum_primal_1_1_1]
        simp [A_AS_inv, k1, k2, k3, hk13.symm, hk23.symm, cwk, M]
        norm_num
    · fin_cases q
      rw [Pi.neg_apply, Matrix.mulVec, dotProduct, sum_primal_1_1_1]
      simp [A_AS_inv, cwk, M]
      norm_num
  have hDualPos : ∀ i : {i // i ∈ K},
      0 < activeSetMultiplier S.toMPLPProblem K A_AS_inv θBar (.inl i) := by
    rintro ⟨x, hx⟩
    rw [hlam (.inl ⟨x, hx⟩)]
    dsimp only
    split_ifs <;> norm_num
  have hPhi : phiBar = -72 := by
    dsimp [phiBar]
    change S.toMPLPProblem.obj θBar xStar = -72
    rw [MPLPProblem.obj_eq_dotProduct, hcH, dotProduct, sum_primal_1_1_1]
    simp [hxStar, cwk, M]
    norm_num
  have hSlope : mpSurrogateSlope S K A_AS_inv θBar 0 = -18 := by
    rw [← activeSet_dual_eq_mpGradient S K A_AS_inv θBar, Pi.neg_apply, hlam (.inr 0)]
  have hCut : Optimization.IsBendersCut {q : Fin 1 → ℝ | ∀ p, 0 ≤ q p}
      (S.toPolyhedralSubproblem cwk qwk).valueFun
      (mpSurrogateCut S K A_AS_inv θBar phiBar qt) := by
    refine isBendersCut_mpSurrogate S K A_AS_inv hL hR qt cwk qwk hθ hInact
      (fun i ↦ (hDualPos i).le) ?_
    intro q hq
    refine ⟨Sum.elim (Empty.elim : Empty → ℝ) (Sum.elim 0 (Sum.elim 0 0)), q, ?_⟩
    exact (M.toPeriodScenarioSubproblem_isPrimalFeasible_iff q 0 0 0 0 0 q).mpr
      ⟨M.zero_isPeriodRecourseFeasible hq (fun _ ↦ by norm_num [M]) (fun _ ↦ by norm_num [M]),
        rfl⟩
  exact ⟨hL, hR, hθ, hInact, hDualPos, hPhi, hSlope, hCut⟩

end BaseCaseAndNonVacuity

end Papers.arxiv_2508_01100
