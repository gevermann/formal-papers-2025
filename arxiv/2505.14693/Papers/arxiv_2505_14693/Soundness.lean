module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francisco Aragão, "Propositional Measure
   Logic", arXiv:2505.14693, https://arxiv.org/abs/2505.14693. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Logics.Propositional.Frege
public import Papers.arxiv_2505_14693.Measure

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Propositional Measure Logic: Probabilistic Entailment, Soundness, and Classical Connection

This module formalizes Sections 3 and 4 of Francisco Aragão, *Propositional Measure Logic*
(`arXiv:2505.14693`, `main.tex:435-564`):

- **Section 3 — Probabilistic Entailment (`main.tex:438-453`)**:
  - Threshold modus ponens entailment (`ProbabilisticModusPonensAt`,
    `ProbabilisticModusPonensGeAt`), proved universally at `k = 1`
    (`probabilisticModusPonensGe_at_one`), together with the sharp lower bound
    `1 - (1 - k) / μ(P) ≤ μ(Q)` (`logicalMeasure_concl_lower_bound`), counterexamples for every
    `k ∈ (0, 1)` (`exists_not_probabilisticModusPonensAt`), and non-convexity of the PML
    implication superlevel set (`not_convex_imp_superlevel`, `main.tex:453`).
- **Section 4 — Probabilistic Soundness (`main.tex:460-462, 498-554`)**:
  - The main theorem `probabilistic_soundness`: every classical tautology `φ` satisfies
    `0 < logicalMeasure bpd φ` for every basic weight distribution `bpd`, together with the
    quantitative lower bound `bpd.weight v ^ φ.leafCount ≤ logicalMeasure bpd φ`, explicit
    inductive step lemmas mirroring Subsection 4.2, and a bridge to Hilbert/Frege proofs in
    `CslibFrontier.Logics.Propositional.Frege` (`probabilistic_soundness_of_frege_proof`).
- **Subsection 4.1 — Probabilistic Correctness and Classical Connection (`main.tex:464-496`)**:
  - `IsProbabilisticallyCorrect`, `IsProbabilisticallyComplete`, and the Classical Connection
    theorems at `k = 1` both under Nilsson's classical probability semantics (`nilssonProb`,
    `classicalConnection_nilsson_correct`, `classicalConnection_nilsson_complete`,
    `classicalConnection_nilsson_iff`) and under PML's `logicalMeasure`
    (`classicalConnection_pml_correct`, `classicalConnection_pml_dirac_iff`), together with the
    compiling sharpness theorem `exists_pml_correct_complete_not_deriving_tautology` showing why
    completeness over unrestricted PML distributions at `k = 1` does not derive classical
    tautologies such as `A ∨ ¬A`.
- **Subsection 4.3 — Non-Completeness Relative to Classical Validity (`main.tex:557-564`)**:
  - `exists_pos_logicalMeasure_not_tautology` and `exists_pos_logicalMeasure_contradiction`.
-/

public section

namespace Papers.arxiv_2505_14693

universe u

/-! ### Section 4: Probabilistic Soundness (`main.tex:460-462, 498-554`) -/

/-- Quantitative soundness lower bound: if a valuation `v ∈ C` classically satisfies `φ`, then
`p̄(v)^{leafCount(φ)} ≤ μ(φ)`. -/
theorem logicalMeasure_ge_of_evalCL {Atom : Type u} (bpd : BasicWeightDist Atom)
    {v : Valuation Atom} {φ : Formula Atom} (hv : v ∈ bpd.valuations)
    (hφ : φ.evalCL v = true) :
    bpd.weight v ^ φ.leafCount ≤ logicalMeasure bpd φ := by
  have hmem : constWFS v φ ∈ justifyingFinset bpd.valuations φ :=
    constWFS_mem_justifyingFinset hv hφ
  calc
    bpd.weight v ^ φ.leafCount
      = weightAllotment bpd.weight (constWFS v φ) := (weightAllotment_constWFS _ _ _).symm
    _ ≤ logicalMeasure bpd φ := weightAllotment_le_logicalMeasure bpd hmem

/-- Any formula classically satisfied by a valuation of strictly positive weight has strictly
positive logical measure (`main.tex:500-554`). -/
theorem logicalMeasure_pos_of_evalCL {Atom : Type u} (bpd : BasicWeightDist Atom)
    {φ : Formula Atom} (h : ∃ v ∈ bpd.valuations, 0 < bpd.weight v ∧ φ.evalCL v = true) :
    0 < logicalMeasure bpd φ := by
  obtain ⟨v, hv, hw, hφ⟩ := h
  exact lt_of_lt_of_le (pow_pos hw φ.leafCount) (logicalMeasure_ge_of_evalCL bpd hv hφ)

/-- **Theorem (Probabilistic Soundness)** (`main.tex:460-462`): if `φ` is a classical tautology
(`⊨_CL φ`), then `0 < μ(φ)` for every basic weight distribution `bpd`. -/
theorem probabilistic_soundness {Atom : Type u} (bpd : BasicWeightDist Atom)
    {φ : Formula Atom} (hφ : IsClassicalTautology φ) :
    0 < logicalMeasure bpd φ := by
  obtain ⟨v, hv, hw⟩ := bpd.exists_pos_weight
  exact logicalMeasure_pos_of_evalCL bpd ⟨v, hv, hw, isClassicalTautology_iff.mp hφ v⟩

/-- Base case of the soundness induction (`main.tex:509-517`): an atom satisfied by a valuation of
positive weight has positive logical measure. -/
theorem probabilistic_soundness_atom {Atom : Type u} (bpd : BasicWeightDist Atom) {a : Atom}
    (h : ∃ v ∈ bpd.valuations, 0 < bpd.weight v ∧ v a = true) :
    0 < logicalMeasure bpd (.atom a) :=
  logicalMeasure_pos_of_evalCL bpd (by simpa using h)

/-- Negation step of the soundness induction (`main.tex:524-534`): if a valuation of positive
weight falsifies `α`, then `0 < μ(¬α)`. -/
theorem probabilistic_soundness_neg {Atom : Type u} (bpd : BasicWeightDist Atom)
    {α : Formula Atom} (h : ∃ v ∈ bpd.valuations, 0 < bpd.weight v ∧ α.evalCL v = false) :
    0 < logicalMeasure bpd (.neg α) := by
  obtain ⟨v, hv, hw, hα⟩ := h
  refine logicalMeasure_pos_of_evalCL bpd ⟨v, hv, hw, ?_⟩
  simp [hα]

/-- Disjunction step: if `μ(α) > 0` or `μ(β) > 0`, then `μ(α ∨ β) > 0`. -/
theorem probabilistic_soundness_or {Atom : Type u} (bpd : BasicWeightDist Atom)
    {α β : Formula Atom} (h : 0 < logicalMeasure bpd α ∨ 0 < logicalMeasure bpd β) :
    0 < logicalMeasure bpd (.or α β) := by
  rw [logicalMeasure_or_eq_one_sub]
  have ha0 := logicalMeasure_nonneg bpd α
  have ha1 := logicalMeasure_le_one bpd α
  have hb0 := logicalMeasure_nonneg bpd β
  have hb1 := logicalMeasure_le_one bpd β
  rcases h with ha | hb
  · have hprod : (1 - logicalMeasure bpd α) * (1 - logicalMeasure bpd β) < 1 := by nlinarith
    linarith
  · have hprod : (1 - logicalMeasure bpd α) * (1 - logicalMeasure bpd β) < 1 := by nlinarith
    linarith

/-- Implication step: if `μ(α) < 1` or `μ(β) > 0`, then `μ(α → β) > 0`. -/
theorem probabilistic_soundness_imp {Atom : Type u} (bpd : BasicWeightDist Atom)
    {α β : Formula Atom} (h : logicalMeasure bpd α < 1 ∨ 0 < logicalMeasure bpd β) :
    0 < logicalMeasure bpd (.imp α β) := by
  rw [logicalMeasure_imp]
  have ha0 := logicalMeasure_nonneg bpd α
  have ha1 := logicalMeasure_le_one bpd α
  have hb0 := logicalMeasure_nonneg bpd β
  have hb1 := logicalMeasure_le_one bpd β
  rcases h with ha | hb
  · have hprod : logicalMeasure bpd α * (1 - logicalMeasure bpd β) < 1 := by nlinarith
    linarith
  · have hprod : logicalMeasure bpd α * (1 - logicalMeasure bpd β) < 1 := by nlinarith
    linarith

/-- Conjunction step (`main.tex:538-554`): if `μ(α) > 0` and `μ(β) > 0`, then `μ(α ∧ β) > 0`. -/
theorem probabilistic_soundness_and {Atom : Type u} (bpd : BasicWeightDist Atom)
    {α β : Formula Atom} (hα : 0 < logicalMeasure bpd α) (hβ : 0 < logicalMeasure bpd β) :
    0 < logicalMeasure bpd (α.and β) := by
  rw [logicalMeasure_and]
  exact mul_pos hα hβ

/-- Every formula whose translation to `Cslib.Logic.PL.Proposition` is derivable in the upstream
Hilbert/Frege proof system `Cslib.Logic.PL.Frege.IsProof` from no hypotheses is a classical
tautology. -/
theorem isClassicalTautology_of_frege_proof {Atom : Type u}
    {L : List (Cslib.Logic.PL.Proposition Atom)}
    (hL : Cslib.Logic.PL.Frege.IsProof [] L) {φ : Formula Atom} (hφ : φ.toProposition ∈ L) :
    IsClassicalTautology φ := by
  rw [isClassicalTautology_iff]
  intro v
  rw [Formula.evalCL_eq_toProposition_eval]
  exact hL.eval (fun _ hmem ↦ False.elim (List.not_mem_nil hmem)) φ.toProposition hφ

/-- Probabilistic soundness for Hilbert/Frege theorems (`main.tex:56, 460-462`): every formula
derivable from no premises in `Cslib.Logic.PL.Frege.IsProof` has strictly positive logical
measure. -/
theorem probabilistic_soundness_of_frege_proof {Atom : Type u} (bpd : BasicWeightDist Atom)
    {L : List (Cslib.Logic.PL.Proposition Atom)} (hL : Cslib.Logic.PL.Frege.IsProof [] L)
    {φ : Formula Atom} (hφ : φ.toProposition ∈ L) :
    0 < logicalMeasure bpd φ :=
  probabilistic_soundness bpd (isClassicalTautology_of_frege_proof hL hφ)

/-! ### Subsection 4.3: Non-Completeness Relative to Classical Validity (`main.tex:557-564`) -/

private def valFalse {Atom : Type u} : Valuation Atom := fun _ ↦ false

private def valTrue {Atom : Type u} : Valuation Atom := fun _ ↦ true

private theorem valFalse_ne_valTrue {Atom : Type u} (a : Atom) :
    (valFalse : Valuation Atom) ≠ valTrue := by
  intro h
  have ha := congrFun h a
  simp [valFalse, valTrue] at ha

private theorem logicalMeasure_twoPoint_valFalse_valTrue {Atom : Type u} (a : Atom)
    (hne : (valFalse : Valuation Atom) ≠ valTrue) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    logicalMeasure (BasicWeightDist.twoPoint valFalse valTrue hne p hp0 hp1) (.atom a) = p := by
  classical
  rw [logicalMeasure_atom]
  have hfilt :
      (BasicWeightDist.twoPoint valFalse valTrue hne p hp0 hp1).valuations.filter
          (fun v ↦ v a = true) = {valTrue} := by
    ext v
    rw [Finset.mem_filter, BasicWeightDist.mem_twoPoint_valuations_iff, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | rfl, hv⟩
      · simp [valFalse] at hv
      · rfl
    · rintro rfl
      exact ⟨Or.inr rfl, rfl⟩
  rw [hfilt, Finset.sum_singleton, BasicWeightDist.twoPoint_weight_right]

/-- Failure of completeness relative to classical tautologies (`main.tex:557-564`): a contingent
formula can have strictly positive logical measure without being classically valid. -/
theorem exists_pos_logicalMeasure_not_tautology :
    ∃ (bpd : BasicWeightDist (Fin 2)) (φ : Formula (Fin 2)),
      0 < logicalMeasure bpd φ ∧ ¬ IsClassicalTautology φ := by
  have hne : (valFalse : Valuation (Fin 2)) ≠ valTrue := valFalse_ne_valTrue 0
  let bpd := BasicWeightDist.twoPoint valFalse valTrue hne (1 / 2) (by norm_num) (by norm_num)
  refine ⟨bpd, .atom 0, ?_, ?_⟩
  · rw [logicalMeasure_twoPoint_valFalse_valTrue 0 hne (1 / 2)]
    norm_num
  · intro h
    have h0 := isClassicalTautology_iff.mp h valFalse
    simp [valFalse] at h0

/-- Even a classical contradiction `A ∧ ¬A` has strictly positive logical measure (`1 / 4`) under
the uniform two-valuation distribution (`main.tex:79, 557-564`). -/
theorem exists_pos_logicalMeasure_contradiction :
    ∃ (bpd : BasicWeightDist (Fin 2)) (φ : Formula (Fin 2)),
      0 < logicalMeasure bpd φ ∧ ∀ v : Valuation (Fin 2), φ.evalCL v = false := by
  have hne : (valFalse : Valuation (Fin 2)) ≠ valTrue := valFalse_ne_valTrue 0
  let bpd := BasicWeightDist.twoPoint valFalse valTrue hne (1 / 2) (by norm_num) (by norm_num)
  refine ⟨bpd, (Formula.atom 0).and (.neg (.atom 0)), ?_, ?_⟩
  · have hμ : logicalMeasure bpd (.atom 0) = 1 / 2 :=
      logicalMeasure_twoPoint_valFalse_valTrue 0 hne (1 / 2) (by norm_num) (by norm_num)
    rw [logicalMeasure_and, logicalMeasure_neg, hμ]
    norm_num
  · intro v
    simp [Formula.evalCL_and, Formula.evalCL_neg, Formula.evalCL_atom]

/-! ### Section 3: Probabilistic Entailment and Non-Convexity Surface (`main.tex:435-453`) -/

/-- Probabilistic modus ponens entailment at strict threshold `k` (`main.tex:438-442`):
whenever `μ(P) > k` and `μ(P → Q) > k`, we have `μ(Q) > k`. -/
def ProbabilisticModusPonensAt {Atom : Type u} (bpd : BasicWeightDist Atom) (k : ℝ)
    (P Q : Formula Atom) : Prop :=
  k < logicalMeasure bpd P → k < logicalMeasure bpd (.imp P Q) → k < logicalMeasure bpd Q

/-- Probabilistic modus ponens entailment at weak threshold `k` (`main.tex:438-442`):
whenever `μ(P) ≥ k` and `μ(P → Q) ≥ k`, we have `μ(Q) ≥ k`. -/
def ProbabilisticModusPonensGeAt {Atom : Type u} (bpd : BasicWeightDist Atom) (k : ℝ)
    (P Q : Formula Atom) : Prop :=
  k ≤ logicalMeasure bpd P → k ≤ logicalMeasure bpd (.imp P Q) → k ≤ logicalMeasure bpd Q

/-- At threshold `k = 1`, probabilistic modus ponens holds unconditionally in PML for every basic
weight distribution and every pair of formulas. -/
theorem probabilisticModusPonensGe_at_one {Atom : Type u} (bpd : BasicWeightDist Atom)
    (P Q : Formula Atom) : ProbabilisticModusPonensGeAt bpd 1 P Q := by
  intro hP hPQ
  have hP1 : logicalMeasure bpd P = 1 := le_antisymm (logicalMeasure_le_one bpd P) hP
  rw [logicalMeasure_imp, hP1] at hPQ
  linarith

/-- Exact algebraic lower bound for probabilistic modus ponens in PML: if `μ(P) > 0` and
`k ≤ μ(P → Q)`, then `1 - (1 - k) / μ(P) ≤ μ(Q)`. -/
theorem logicalMeasure_concl_lower_bound {Atom : Type u} (bpd : BasicWeightDist Atom)
    {k : ℝ} {P Q : Formula Atom} (hP : 0 < logicalMeasure bpd P)
    (hPQ : k ≤ logicalMeasure bpd (.imp P Q)) :
    1 - (1 - k) / logicalMeasure bpd P ≤ logicalMeasure bpd Q := by
  rw [logicalMeasure_imp] at hPQ
  have hmul : logicalMeasure bpd P * (1 - logicalMeasure bpd Q) ≤ 1 - k := by linarith
  have hdiv : 1 - logicalMeasure bpd Q ≤ (1 - k) / logicalMeasure bpd P :=
    (le_div_iff₀' hP).mpr hmul
  linarith

/-- Threshold-only lower bound: for `0 < k ≤ 1`, if `k ≤ μ(P)` and `k ≤ μ(P → Q)`, then
`2 - 1 / k ≤ μ(Q)`. -/
theorem logicalMeasure_concl_lower_bound_of_ge {Atom : Type u} (bpd : BasicWeightDist Atom)
    {k : ℝ} {P Q : Formula Atom} (hk0 : 0 < k) (hk1 : k ≤ 1)
    (hP : k ≤ logicalMeasure bpd P) (hPQ : k ≤ logicalMeasure bpd (.imp P Q)) :
    2 - 1 / k ≤ logicalMeasure bpd Q := by
  have hPpos : 0 < logicalMeasure bpd P := lt_of_lt_of_le hk0 hP
  have hbase := logicalMeasure_concl_lower_bound bpd hPpos hPQ
  have hdiv : (1 - k) / logicalMeasure bpd P ≤ (1 - k) / k :=
    div_le_div_of_nonneg_left (by linarith) hk0 hP
  have hsimp : 1 - (1 - k) / k = 2 - 1 / k := by
    field_simp
    ring
  linarith

/-- For every threshold `k ∈ (0, 1)`, probabilistic modus ponens fails to hold universally across
all basic weight distributions: there exists `bpd` with `μ(P) > k` and `μ(P → Q) > k` while
`μ(Q) = k ≤ k`. -/
theorem exists_not_probabilisticModusPonensAt {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) :
    ∃ bpd : BasicWeightDist (Fin 2),
      ¬ ProbabilisticModusPonensAt bpd k (.atom 0) (.atom 1) := by
  classical
  let v₀ : Valuation (Fin 2) := fun _ ↦ false
  let v₂ : Valuation (Fin 2) := fun i ↦ i == (0 : Fin 2)
  let v₃ : Valuation (Fin 2) := fun _ ↦ true
  have h02 : v₀ ≠ v₂ := by
    intro h; have := congrFun h 0; simp [v₀, v₂] at this
  have h03 : v₀ ≠ v₃ := by
    intro h; have := congrFun h 0; simp [v₀, v₃] at this
  have h23 : v₂ ≠ v₃ := by
    intro h; have := congrFun h 1; simp [v₂, v₃] at this
  let x : ℝ := (1 + k) / 2
  let bpd : BasicWeightDist (Fin 2) := {
    valuations := {v₀, v₂, v₃}
    weight := fun v ↦
      if v = v₀ then 1 - x
      else if v = v₂ then x - k
      else if v = v₃ then k
      else 0
    weight_nonneg := fun v ↦ by
      dsimp only [x]
      split_ifs <;> linarith
    weight_eq_zero_of_notMem := fun v hv ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hv
      simp [hv.1, hv.2.1, hv.2.2]
    sum_weight_eq_one := by
      have hnot0 : v₀ ∉ ({v₂, v₃} : Finset (Valuation (Fin 2))) := by simp [h02, h03]
      rw [Finset.sum_insert hnot0, Finset.sum_pair h23]
      simp [h02.symm, h03.symm, h23.symm]
  }
  refine ⟨bpd, ?_⟩
  intro hmp
  have hμA : logicalMeasure bpd (.atom 0) = x := by
    rw [logicalMeasure_atom]
    have hfilt : bpd.valuations.filter (fun v ↦ v 0 = true) = {v₂, v₃} := by
      ext v
      change v ∈ ({v₀, v₂, v₃} : Finset (Valuation (Fin 2))).filter (fun v ↦ v 0 = true) ↔ _
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl | rfl, hv⟩
        · simp [v₀] at hv
        · exact Or.inl rfl
        · exact Or.inr rfl
      · rintro (rfl | rfl)
        · exact ⟨Or.inr (Or.inl rfl), by simp [v₂]⟩
        · exact ⟨Or.inr (Or.inr rfl), by simp [v₃]⟩
    rw [hfilt, Finset.sum_pair h23]
    change (if v₂ = v₀ then 1 - x else if v₂ = v₂ then x - k else if v₂ = v₃ then k else 0) +
      (if v₃ = v₀ then 1 - x else if v₃ = v₂ then x - k else if v₃ = v₃ then k else 0) = x
    simp [h02.symm, h03.symm, h23.symm]
  have hμB : logicalMeasure bpd (.atom 1) = k := by
    rw [logicalMeasure_atom]
    have hfilt : bpd.valuations.filter (fun v ↦ v 1 = true) = {v₃} := by
      ext v
      change v ∈ ({v₀, v₂, v₃} : Finset (Valuation (Fin 2))).filter (fun v ↦ v 1 = true) ↔ _
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl | rfl, hv⟩
        · simp [v₀] at hv
        · simp [v₂] at hv
        · rfl
      · rintro rfl
        exact ⟨Or.inr (Or.inr rfl), by simp [v₃]⟩
    rw [hfilt, Finset.sum_singleton]
    change (if v₃ = v₀ then 1 - x else if v₃ = v₂ then x - k else if v₃ = v₃ then k else 0) = k
    simp [h03.symm, h23.symm]
  have hgtA : k < logicalMeasure bpd (.atom 0) := by
    rw [hμA]; dsimp only [x]; linarith
  have hgtImp : k < logicalMeasure bpd (.imp (.atom 0) (.atom 1)) := by
    rw [logicalMeasure_imp, hμA, hμB]
    dsimp only [x]
    have hsq : 0 < (1 - k) ^ 2 := sq_pos_of_pos (by linarith)
    nlinarith
  have hgtB : k < logicalMeasure bpd (.atom 1) := hmp hgtA hgtImp
  linarith

/-- Non-convexity of the PML implication superlevel set (`main.tex:453`, "Unlike Nilsson's logic,
the entailment in PML is not represented by a convex hull, but rather by a surface"): the
endpoints `dirac valFalse` and `dirac valTrue` both give `μ(A → B) = 1 ≥ 4/5`, yet their
equal-weight convex combination gives `μ(A → B) = 3/4 < 4/5`. -/
theorem not_convex_imp_superlevel :
    ∃ (bpd₀ bpd₁ bpdMid : BasicWeightDist (Fin 2)),
      (∀ v, bpdMid.weight v = (1 / 2 : ℝ) * bpd₀.weight v + (1 / 2 : ℝ) * bpd₁.weight v) ∧
      (4 / 5 : ℝ) ≤ logicalMeasure bpd₀ (.imp (.atom 0) (.atom 1)) ∧
      (4 / 5 : ℝ) ≤ logicalMeasure bpd₁ (.imp (.atom 0) (.atom 1)) ∧
      logicalMeasure bpdMid (.imp (.atom 0) (.atom 1)) < 4 / 5 := by
  have hne : (valFalse : Valuation (Fin 2)) ≠ valTrue := valFalse_ne_valTrue 0
  let bpd₀ := BasicWeightDist.dirac (valFalse : Valuation (Fin 2))
  let bpd₁ := BasicWeightDist.dirac (valTrue : Valuation (Fin 2))
  let bpdMid :=
    BasicWeightDist.twoPoint valFalse valTrue hne (1 / 2) (by norm_num) (by norm_num)
  refine ⟨bpd₀, bpd₁, bpdMid, ?_, ?_, ?_, ?_⟩
  · intro v
    classical
    by_cases h0 : v = valFalse
    · subst h0
      simp [bpd₀, bpd₁, bpdMid, BasicWeightDist.dirac_weight, hne]
      norm_num
    · by_cases h1 : v = valTrue
      · subst h1
        simp [bpd₀, bpd₁, bpdMid, BasicWeightDist.dirac_weight, hne.symm]
      · have hnot : v ∉ bpdMid.valuations := by
          rw [BasicWeightDist.mem_twoPoint_valuations_iff]
          push Not
          exact ⟨h0, h1⟩
        rw [bpdMid.weight_eq_zero_of_notMem v hnot]
        simp [bpd₀, bpd₁, BasicWeightDist.dirac_weight, h0, h1]
  · rw [logicalMeasure_dirac]
    simp [valFalse]
    norm_num
  · rw [logicalMeasure_dirac]
    simp [valTrue]
    norm_num
  · rw [logicalMeasure_imp,
      logicalMeasure_twoPoint_valFalse_valTrue 0 hne (1 / 2) (by norm_num) (by norm_num),
      logicalMeasure_twoPoint_valFalse_valTrue 1 hne (1 / 2) (by norm_num) (by norm_num)]
    norm_num

/-! ### Subsection 4.1: Probabilistic Correctness and Classical Connection (`main.tex:464-496`) -/

/-- Classical Nilsson probability of a formula `φ` under a basic weight distribution `bpd`
(`main.tex:466-484`, citing Nilsson 1986 and Fagin–Halpern–Megiddo 1990): the total weight of all
valuations in `C` classically satisfying `φ`. -/
def nilssonProb {Atom : Type u} (bpd : BasicWeightDist Atom) (φ : Formula Atom) : ℝ :=
  ∑ v ∈ bpd.valuations.filter (fun v ↦ φ.evalCL v = true), bpd.weight v

/-- Nonnegativity of classical Nilsson probability. -/
theorem nilssonProb_nonneg {Atom : Type u} (bpd : BasicWeightDist Atom) (φ : Formula Atom) :
    0 ≤ nilssonProb bpd φ :=
  Finset.sum_nonneg (fun v _ ↦ bpd.weight_nonneg v)

/-- Upper bound `nilssonProb bpd φ ≤ 1`. -/
theorem nilssonProb_le_one {Atom : Type u} (bpd : BasicWeightDist Atom) (φ : Formula Atom) :
    nilssonProb bpd φ ≤ 1 := by
  calc
    nilssonProb bpd φ
      ≤ ∑ v ∈ bpd.valuations, bpd.weight v :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun v _ _ ↦ bpd.weight_nonneg v)
    _ = 1 := bpd.sum_weight_eq_one

/-- On a Dirac distribution `dirac v`, `nilssonProb` coincides with classical evaluation. -/
theorem nilssonProb_dirac {Atom : Type u} (v : Valuation Atom) (φ : Formula Atom) :
    nilssonProb (BasicWeightDist.dirac v) φ = if φ.evalCL v = true then 1 else 0 := by
  rw [nilssonProb, BasicWeightDist.dirac_valuations]
  by_cases h : φ.evalCL v = true
  · simp [Finset.filter_singleton, h]
  · simp [Finset.filter_singleton, h]

/-- `nilssonProb bpd φ ≥ 1` holds iff every positively weighted valuation in `bpd` satisfies `φ`. -/
theorem one_le_nilssonProb_iff {Atom : Type u} (bpd : BasicWeightDist Atom) (φ : Formula Atom) :
    1 ≤ nilssonProb bpd φ ↔ ∀ v ∈ bpd.valuations, 0 < bpd.weight v → φ.evalCL v = true := by
  have hpart := Finset.sum_filter_add_sum_filter_not bpd.valuations
    (fun v ↦ φ.evalCL v = true) bpd.weight
  rw [bpd.sum_weight_eq_one] at hpart
  change nilssonProb bpd φ +
      ∑ v ∈ bpd.valuations.filter (fun v ↦ ¬ φ.evalCL v = true), bpd.weight v = 1 at hpart
  have hcompl_nonneg :
      0 ≤ ∑ v ∈ bpd.valuations.filter (fun v ↦ ¬ φ.evalCL v = true), bpd.weight v :=
    Finset.sum_nonneg (fun v _ ↦ bpd.weight_nonneg v)
  constructor
  · intro h1 v hv hw
    have hcompl_zero :
        ∑ u ∈ bpd.valuations.filter (fun u ↦ ¬ φ.evalCL u = true), bpd.weight u = 0 := by
      linarith
    by_contra hnot
    have hmem : v ∈ bpd.valuations.filter (fun u ↦ ¬ φ.evalCL u = true) :=
      Finset.mem_filter.mpr ⟨hv, hnot⟩
    have hle : bpd.weight v ≤ 0 := by
      calc
        bpd.weight v
          ≤ ∑ u ∈ bpd.valuations.filter (fun u ↦ ¬ φ.evalCL u = true), bpd.weight u :=
            Finset.single_le_sum (fun u _ ↦ bpd.weight_nonneg u) hmem
        _ = 0 := hcompl_zero
    linarith
  · intro hall
    have hcompl_zero :
        ∑ u ∈ bpd.valuations.filter (fun u ↦ ¬ φ.evalCL u = true), bpd.weight u = 0 := by
      refine Finset.sum_eq_zero (fun u hu ↦ ?_)
      simp only [Finset.mem_filter] at hu
      by_contra hne
      have hpos : 0 < bpd.weight u := lt_of_le_of_ne (bpd.weight_nonneg u) (Ne.symm hne)
      exact hu.2 (hall u hu.1 hpos)
    linarith

/-- Threshold semantic consequence for a probability/measure semantics `μ` at threshold `k`:
for every distribution `bpd` and every threshold level `m ∈ [k, 1]`, if every premise in `Γ` has
measure at least `m`, then `φ` has measure at least `m`. -/
def ProbabilisticSemEntails {Atom : Type u}
    (μ : BasicWeightDist Atom → Formula Atom → ℝ) (k : ℝ)
    (Γ : Set (Formula Atom)) (φ : Formula Atom) : Prop :=
  ∀ bpd : BasicWeightDist Atom, ∀ m ∈ Set.Icc k 1,
    (∀ γ ∈ Γ, m ≤ μ bpd γ) → m ≤ μ bpd φ

/-- Deterministic (Dirac-valuation) semantic consequence for `μ` at threshold `k`. -/
def ProbabilisticDiracEntails {Atom : Type u}
    (μ : BasicWeightDist Atom → Formula Atom → ℝ) (k : ℝ)
    (Γ : Set (Formula Atom)) (φ : Formula Atom) : Prop :=
  ∀ v : Valuation Atom, ∀ m ∈ Set.Icc k 1,
    (∀ γ ∈ Γ, m ≤ μ (BasicWeightDist.dirac v) γ) → m ≤ μ (BasicWeightDist.dirac v) φ

/-- **Definition (Probabilistic Correctness)** (`main.tex:474-476`, citing Nilsson 1986):
a probabilistic logic `(⊢_P, μ)` is correct at threshold `k` if every valid inference `Γ ⊢_P φ`
preserves probability lower bounds at or above `k`. -/
def IsProbabilisticallyCorrect {Atom : Type u}
    (μ : BasicWeightDist Atom → Formula Atom → ℝ) (k : ℝ)
    (derives : Set (Formula Atom) → Formula Atom → Prop) : Prop :=
  ∀ Γ φ, derives Γ φ → ProbabilisticSemEntails μ k Γ φ

/-- **Probabilistic Completeness** (`main.tex:478-484`, citing Fagin–Halpern–Megiddo 1990 and
Ognjanović–Rašković 2000): every semantically valid probabilistic consequence at threshold `k` is
derivable in `⊢_P`. -/
def IsProbabilisticallyComplete {Atom : Type u}
    (μ : BasicWeightDist Atom → Formula Atom → ℝ) (k : ℝ)
    (derives : Set (Formula Atom) → Formula Atom → Prop) : Prop :=
  ∀ Γ φ, ProbabilisticSemEntails μ k Γ φ → derives Γ φ

/-- Characterization of `IsProbabilisticallyCorrect`. -/
theorem isProbabilisticallyCorrect_iff {Atom : Type u}
    {μ : BasicWeightDist Atom → Formula Atom → ℝ} {k : ℝ}
    {derives : Set (Formula Atom) → Formula Atom → Prop} :
    IsProbabilisticallyCorrect μ k derives ↔
      ∀ Γ φ, derives Γ φ → ProbabilisticSemEntails μ k Γ φ := by rfl

/-- Characterization of `IsProbabilisticallyComplete`. -/
theorem isProbabilisticallyComplete_iff {Atom : Type u}
    {μ : BasicWeightDist Atom → Formula Atom → ℝ} {k : ℝ}
    {derives : Set (Formula Atom) → Formula Atom → Prop} :
    IsProbabilisticallyComplete μ k derives ↔
      ∀ Γ φ, ProbabilisticSemEntails μ k Γ φ → derives Γ φ := by rfl

/-- At `k = 1`, Nilsson probabilistic semantic consequence coincides with classical propositional
semantic entailment `Γ ⊨_CL φ`. -/
theorem nilssonEntails_one_iff_classicalEntails {Atom : Type u}
    (Γ : Set (Formula Atom)) (φ : Formula Atom) :
    ProbabilisticSemEntails nilssonProb 1 Γ φ ↔ ClassicalEntails Γ φ := by
  constructor
  · intro h
    rw [classicalEntails_iff]
    intro v hv
    have h1 : 1 ≤ nilssonProb (BasicWeightDist.dirac v) φ := by
      refine h (BasicWeightDist.dirac v) 1 ⟨le_rfl, le_rfl⟩ (fun γ hγ ↦ ?_)
      rw [nilssonProb_dirac, hv γ hγ]
      simp
    rw [nilssonProb_dirac] at h1
    by_contra hne
    have hf : φ.evalCL v = false := Bool.eq_false_iff.mpr hne
    simp [hf] at h1
    linarith
  · intro h bpd m hm hΓ
    have hm1 : m = 1 := le_antisymm hm.2 hm.1
    subst hm1
    rw [one_le_nilssonProb_iff]
    intro v hv hw
    refine classicalEntails_iff.mp h v (fun γ hγ ↦ ?_)
    exact (one_le_nilssonProb_iff bpd γ).mp (hΓ γ hγ) v hv hw

/-- **Theorem (Classical Connection — Correctness, Nilsson semantics)** (`main.tex:487-496`):
at `k = 1`, if `ℒ_P` is probabilistically correct under Nilsson semantics, then every `ℒ_P`-valid
inference is classically valid (`Γ ⊢_P φ → Γ ⊨_CL φ`). -/
theorem classicalConnection_nilsson_correct {Atom : Type u}
    {derives : Set (Formula Atom) → Formula Atom → Prop}
    (hcorr : IsProbabilisticallyCorrect nilssonProb 1 derives) :
    ∀ Γ φ, derives Γ φ → ClassicalEntails Γ φ := fun Γ φ hder ↦
  (nilssonEntails_one_iff_classicalEntails Γ φ).mp (hcorr Γ φ hder)

/-- **Theorem (Classical Connection — Completeness, Nilsson semantics)** (`main.tex:487-496`):
at `k = 1`, if `ℒ_P` is probabilistically complete under Nilsson semantics, then classical
propositional logic `ℒ_C` is a particular case of `ℒ_P` (`Γ ⊨_CL φ → Γ ⊢_P φ`). -/
theorem classicalConnection_nilsson_complete {Atom : Type u}
    {derives : Set (Formula Atom) → Formula Atom → Prop}
    (hcomp : IsProbabilisticallyComplete nilssonProb 1 derives) :
    ∀ Γ φ, ClassicalEntails Γ φ → derives Γ φ := fun Γ φ hcl ↦
  hcomp Γ φ ((nilssonEntails_one_iff_classicalEntails Γ φ).mpr hcl)

/-- **Theorem (Classical Connection — Full Equivalence at `k = 1`, Nilsson semantics)**
(`main.tex:487-496`): a probabilistic logic that is both correct and complete at `k = 1` under
Nilsson semantics recovers classical propositional entailment exactly. -/
theorem classicalConnection_nilsson_iff {Atom : Type u}
    {derives : Set (Formula Atom) → Formula Atom → Prop}
    (hcorr : IsProbabilisticallyCorrect nilssonProb 1 derives)
    (hcomp : IsProbabilisticallyComplete nilssonProb 1 derives) :
    ∀ Γ φ, derives Γ φ ↔ ClassicalEntails Γ φ := fun Γ φ ↦
  ⟨classicalConnection_nilsson_correct hcorr Γ φ,
    classicalConnection_nilsson_complete hcomp Γ φ⟩

/-- **Theorem (Classical Connection — Correctness, PML semantics)** (`main.tex:487-496`):
at `k = 1`, even under PML's `logicalMeasure`, probabilistic correctness implies classical
soundness (`Γ ⊢_P φ → Γ ⊨_CL φ`), via Dirac basic weight distributions. -/
theorem classicalConnection_pml_correct {Atom : Type u}
    {derives : Set (Formula Atom) → Formula Atom → Prop}
    (hcorr : IsProbabilisticallyCorrect logicalMeasure 1 derives) :
    ∀ Γ φ, derives Γ φ → ClassicalEntails Γ φ := by
  intro Γ φ hder
  rw [classicalEntails_iff]
  intro v hv
  have h1 : 1 ≤ logicalMeasure (BasicWeightDist.dirac v) φ := by
    refine hcorr Γ φ hder (BasicWeightDist.dirac v) 1 ⟨le_rfl, le_rfl⟩ (fun γ hγ ↦ ?_)
    exact (one_le_logicalMeasure_dirac_iff v γ).mpr (hv γ hγ)
  exact (one_le_logicalMeasure_dirac_iff v φ).mp h1

/-- At `k = 1`, deterministic (Dirac) PML semantic consequence coincides with classical semantic
entailment `Γ ⊨_CL φ`. -/
theorem pmlDiracEntails_one_iff_classicalEntails {Atom : Type u}
    (Γ : Set (Formula Atom)) (φ : Formula Atom) :
    ProbabilisticDiracEntails logicalMeasure 1 Γ φ ↔ ClassicalEntails Γ φ := by
  constructor
  · intro h
    rw [classicalEntails_iff]
    intro v hv
    have h1 : 1 ≤ logicalMeasure (BasicWeightDist.dirac v) φ := by
      refine h v 1 ⟨le_rfl, le_rfl⟩ (fun γ hγ ↦ ?_)
      exact (one_le_logicalMeasure_dirac_iff v γ).mpr (hv γ hγ)
    exact (one_le_logicalMeasure_dirac_iff v φ).mp h1
  · intro h v m hm hΓ
    have hm1 : m = 1 := le_antisymm hm.2 hm.1
    subst hm1
    exact (one_le_logicalMeasure_dirac_iff v φ).mpr
      (classicalEntails_iff.mp h v (fun γ hγ ↦ (one_le_logicalMeasure_dirac_iff v γ).mp (hΓ γ hγ)))

/-- Helper extracting an atomic letter occurring in any formula `φ`. -/
private def Formula.firstAtom {Atom : Type u} : Formula Atom → Atom
  | .atom a => a
  | .neg α => α.firstAtom
  | .or α _ => α.firstAtom
  | .imp α _ => α.firstAtom

/-- Over unrestricted PML basic weight distributions, no formula has logical measure `1` under all
distributions: in particular, `∅ ⊭_{PML, 1} φ` for every formula `φ`. -/
theorem not_pmlEntails_one_empty {Atom : Type u} (φ : Formula Atom) :
    ¬ ProbabilisticSemEntails logicalMeasure 1 ∅ φ := by
  intro h
  have hne : (valFalse : Valuation Atom) ≠ valTrue := valFalse_ne_valTrue φ.firstAtom
  let bpd := BasicWeightDist.twoPoint valFalse valTrue hne (1 / 2) (by norm_num) (by norm_num)
  have h1 : 1 ≤ logicalMeasure bpd φ :=
    h bpd 1 ⟨le_rfl, le_rfl⟩ (fun _ hmem ↦ False.elim hmem)
  have hlt : logicalMeasure bpd φ < 1 := by
    refine (logicalMeasure_mem_Ioo_of_atoms bpd (fun a ↦ ?_) φ).2
    rw [logicalMeasure_twoPoint_valFalse_valTrue a hne (1 / 2) (by norm_num) (by norm_num)]
    constructor <;> norm_num
  linarith

/-- Sharpness counterexample for Theorem [Classical Connection] (`main.tex:487-496`) under
unrestricted PML measures: the relation `derives := ProbabilisticSemEntails logicalMeasure 1` is
both probabilistically correct and probabilistically complete at `k = 1` with respect to
`logicalMeasure`, yet does not derive the classical tautology `A ∨ ¬A` (whose logical measure
under the uniform two-valuation distribution is `3 / 4 < 1`). -/
theorem exists_pml_correct_complete_not_deriving_tautology :
    ∃ (derives : Set (Formula (Fin 2)) → Formula (Fin 2) → Prop) (φ : Formula (Fin 2)),
      IsProbabilisticallyCorrect logicalMeasure 1 derives ∧
      IsProbabilisticallyComplete logicalMeasure 1 derives ∧
      ClassicalEntails ∅ φ ∧
      ¬ derives ∅ φ := by
  refine ⟨ProbabilisticSemEntails logicalMeasure 1, (Formula.atom 0).or (.neg (.atom 0)),
    fun _ _ h ↦ h, fun _ _ h ↦ h, ?_, not_pmlEntails_one_empty _⟩
  rw [classicalEntails_iff]
  intro v _
  simp [Formula.evalCL_or, Formula.evalCL_neg, Formula.evalCL_atom]

end Papers.arxiv_2505_14693
