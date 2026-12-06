module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dorothee Henke, Henri Lefebvre, Martin
   Schmidt, and Johannes Thürauf, "On Coupling Constraints in Pessimistic Linear Bilevel
   Optimization", arXiv:2503.01563v3 (2026-05-07 revision), https://arxiv.org/abs/2503.01563.
   Original paper copyright (c) 2025-2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2503_01563.PessimisticToOptimistic
public import Papers.arxiv_2503_01563.OptimisticToUncoupled
public import Papers.arxiv_2503_01563.OptimisticToPessimistic

import Papers.arxiv_2503_01563.Epigraph

/-!
# End-to-End Reformulations of Pessimistic Linear Bilevel Optimization and Witness Examples

This module composes Sections 3.1–3.3 (`removing-ccs.tex` and
Figure 1, `removing-ccs.tex:14-19`) to establish the two main end-to-end equivalence results
of Henke, Lefebvre, Schmidt, and Thürauf (`arXiv:2503.01563v3`), together with a non-vacuity
instantiation and concrete compiling counterexamples witnessing the two source hypotheses documented
in `Papers/arxiv_2503_01563/README.md` (`## Formalization Notes`).

## Main declarations

- `Papers.arxiv_2503_01563.coupledPessimistic_to_uncoupledOptimistic_poly`:
  polynomial-size reformulation of a rational `CoupledPessimisticBilevel` problem into an
  `UncoupledOptimisticBilevel` problem preserving optimal values and `x`-projected global optima.
- `Papers.arxiv_2503_01563.coupledPessimistic_to_uncoupledPessimistic_poly`:
  polynomial-size reformulation of a rational `CoupledPessimisticBilevel` problem into an
  `UncoupledPessimisticBilevel` problem preserving optimal values and `x`-projected global optima.
- `Papers.arxiv_2503_01563.coupledPessimistic_endToEnd_nonvacuous`:
  non-vacuity witness instantiating both end-to-end reformulations on
  `fin2WitnessCoupledPessimistic`.
- `Papers.arxiv_2503_01563.infeasibleCoupledWitness` and
  `Papers.arxiv_2503_01563.infeasibleCoupledWitness_counterexample`:
  compiling counterexample for Theorem 3.4 (`opt-w-cc-to-opt-wo-cc.tex:12-38`) when coupling
  constraints are bilevel-infeasible under standing assumptions (i)–(iii).
- `Papers.arxiv_2503_01563.infeasibleCoupledPessimisticWitness` and
  `Papers.arxiv_2503_01563.infeasibleCoupledPessimisticWitness_counterexample`:
  compiling counterexample for the end-to-end Section 3 reformulations
  (`removing-ccs.tex:25-30`) when coupling constraints are bilevel-infeasible under standing
  assumptions (i)–(iii).
- `Papers.arxiv_2503_01563.unboundedUncoupledCoupledWitness` and
  `Papers.arxiv_2503_01563.unboundedUncoupledCoupledWitness_counterexample`:
  compiling counterexample showing that standing assumptions (i)–(iii) (`BddBelow` on
  `{x | IsFeasible x}`) together with bilevel feasibility do not automatically imply uncoupled
  lower boundedness on `upperSet × lowerArgmin`, causing Theorem 3.4
  (`opt-w-cc-to-opt-wo-cc.tex:12-38`) to fail for every `κ > 0`.

## Source correspondence

Anchored to `removing-ccs.tex` and `introduction.tex`
(`arXiv:2503.01563v3`, 2026-05-07):
- `removing-ccs.tex:25-30`, Figure 1 (`removing-ccs.tex:14-19`), `introduction.tex:95-103`:
  `coupledPessimistic_to_uncoupledOptimistic_poly`,
  `coupledPessimistic_to_uncoupledPessimistic_poly`.

## Formalization notes

See `Papers/arxiv_2503_01563/README.md` (`## Formalization Notes`, §1–§2) for details of
`infeasibleCoupledWitness_counterexample` (§1),
`infeasibleCoupledPessimisticWitness_counterexample` (§1), and
`unboundedUncoupledCoupledWitness_counterexample` (§2).
-/

public section

namespace Papers.arxiv_2503_01563

open scoped Matrix

/-! ### 1. End-to-end polynomial-size reformulations (Section 3 / Figure 1) -/

section EndToEnd

/-- End-to-end polynomial-size reformulation from coupled pessimistic to uncoupled optimistic
linear bilevel optimization: every rational `CoupledPessimisticBilevel` problem `P` satisfying
standing assumptions (i)–(iii) and admitting at least one bilevel-feasible solution can be
reformulated as an explicit `UncoupledOptimisticBilevel` problem of polynomial bit-encoding size
(`≤ 32 * (16 * P.bitSize ^ 3) ^ 3 + 4 * (16 * P.bitSize ^ 3) ^ 2 + 24`) whose optimal objective
values coincide with those of `P.toReal` and whose global optima project onto
`P.toReal.globalOptima`. -/
theorem coupledPessimistic_to_uncoupledOptimistic_poly {ι_x ι_y μ_u μ_c μ_l : Type*}
    [Fintype ι_x] [Fintype ι_y] [Fintype μ_u] [Fintype μ_c] [Fintype μ_l]
    (P : CoupledPessimisticBilevel ι_x ι_y μ_u μ_c μ_l ℚ)
    (hP : P.SatisfiesStandingAssumptions) (hfeas : ∃ x, P.toReal.IsFeasible x) :
    ∃ κ : ℚ, 0 < κ ∧
      (penalizedCoupledOptimistic (zengCoupledOptimistic P) κ).bitSize ≤
        32 * (16 * P.bitSize ^ 3) ^ 3 + 4 * (16 * P.bitSize ^ 3) ^ 2 + 24 ∧
      P.toReal.globalOptima =
        (fun z i ↦ z (.inl i)) ''
          (penalizedCoupledOptimistic (zengCoupledOptimistic P) κ).toReal.globalOptima ∧
      P.toReal.optValue =
        (penalizedCoupledOptimistic (zengCoupledOptimistic P) κ).toReal.optValue ∧
      P.toReal.optValueEReal =
        (penalizedCoupledOptimistic (zengCoupledOptimistic P) κ).toReal.optValueEReal := by
  have hfeasZ : ∃ z, (zengCoupledOptimistic P).toReal.IsFeasible z := by
    obtain ⟨x₀, hx₀⟩ := hfeas
    rw [zengCoupledOptimistic_toReal]
    obtain ⟨yBar₀, hz₀⟩ :=
      (isFeasible_iff_exists_zengCoupledOptimistic
        (fun _ hx ↦ hP.lowerFeasible_nonempty_isCompact hx)).mp hx₀
    exact ⟨Sum.elim x₀ yBar₀, hz₀⟩
  obtain ⟨κ, hκ_pos, hbit_κ, hopt, hval, hvalE⟩ :=
    exists_poly_penalty_coupledOptimistic_eq (zengCoupledOptimistic P) hP.zengCoupledOptimistic
      hfeasZ hP.zengCoupledOptimistic_uncoupled_bddBelow
  have hbitZ := zengCoupledOptimistic_bitSize_le P
  have hbitU := penalizedCoupledOptimistic_bitSize_le (zengCoupledOptimistic P) κ
  have hZ2 : (zengCoupledOptimistic P).bitSize ^ 2 ≤ (16 * P.bitSize ^ 3) ^ 2 :=
    Nat.pow_le_pow_left hbitZ 2
  have hZ3 : (zengCoupledOptimistic P).bitSize ^ 3 ≤ (16 * P.bitSize ^ 3) ^ 3 :=
    Nat.pow_le_pow_left hbitZ 3
  refine ⟨κ, hκ_pos, by omega, ?_, ?_, ?_⟩
  · rw [hP.zengCoupledOptimistic_globalOptima_proj, hopt]
  · exact hP.zengCoupledOptimistic_optValue.trans hval
  · exact hP.zengCoupledOptimistic_optValueEReal.trans hvalE

/-- End-to-end polynomial-size reformulation from coupled pessimistic to uncoupled pessimistic
linear bilevel optimization: chaining `zengCoupledOptimistic`, `penalizedCoupledOptimistic`, and
`epsilonUncoupledPessimistic`, any rational `CoupledPessimisticBilevel` problem `P` satisfying
standing assumptions (i)–(iii) and admitting a bilevel-feasible solution can be reformulated as an
explicit polynomial-sized `UncoupledPessimisticBilevel` problem whose optimal values coincide with
those of `P.toReal` and whose global optima project onto `P.toReal.globalOptima`. -/
theorem coupledPessimistic_to_uncoupledPessimistic_poly {ι_x ι_y μ_u μ_c μ_l : Type*}
    [Fintype ι_x] [Fintype ι_y] [Fintype μ_u] [Fintype μ_c] [Fintype μ_l]
    (P : CoupledPessimisticBilevel ι_x ι_y μ_u μ_c μ_l ℚ)
    (hP : P.SatisfiesStandingAssumptions) (hfeas : ∃ x, P.toReal.IsFeasible x) :
    ∃ (κ₁ κ₂ : ℚ), 0 < κ₁ ∧ 0 < κ₂ ∧
      let U₁ := penalizedCoupledOptimistic (zengCoupledOptimistic P) κ₁
      let P₂ := epsilonUncoupledPessimistic U₁ κ₂
      U₁.bitSize ≤ 32 * (16 * P.bitSize ^ 3) ^ 3 + 4 * (16 * P.bitSize ^ 3) ^ 2 + 24 ∧
      P₂.bitSize ≤ 31 * U₁.bitSize ^ 2 + 41 ∧
      P.toReal.globalOptima =
        (fun w i ↦ w (.inl (.inl i))) '' P₂.toReal.globalOptima ∧
      P.toReal.optValue = P₂.toReal.optValue ∧
      P.toReal.optValueEReal = P₂.toReal.optValueEReal := by
  obtain ⟨κ₁, hκ₁_pos, hbit_U₁, hopt₁, hval₁, hvalE₁⟩ :=
    coupledPessimistic_to_uncoupledOptimistic_poly P hP hfeas
  let U₁ := penalizedCoupledOptimistic (zengCoupledOptimistic P) κ₁
  have hAttain₁ : ∀ z ∈ U₁.toReal.upperSet,
      ∃ w ∈ U₁.toReal.lowerArgmin z, ∀ w' ∈ U₁.toReal.lowerArgmin z,
        U₁.toReal.d ⬝ᵥ w ≤ U₁.toReal.d ⬝ᵥ w' := by
    intro z hz
    dsimp only [U₁] at hz ⊢
    rw [penalizedCoupledOptimistic_toReal] at hz ⊢
    rw [penalizedCoupledOptimistic_upperSet] at hz
    have hLF := hP.zengCoupledOptimistic.lowerFeasible_nonempty_isCompact hz
    exact penalizedCoupledOptimistic_exists_isMin_of_isCompact
      (Rat.cast_nonneg.mpr hκ₁_pos.le) hz hLF.1 hLF.2
  have hne₁ : U₁.toReal.upperSet.Nonempty := by
    dsimp only [U₁]
    rw [penalizedCoupledOptimistic_toReal, penalizedCoupledOptimistic_upperSet]
    exact hP.zengCoupledOptimistic.upperSet_nonempty
  have hbdd₁ : BddBelow (U₁.toReal.objective '' U₁.toReal.upperSet) :=
    penalizedCoupledOptimistic_bddBelow hP.zengCoupledOptimistic.1
      hP.zengCoupledOptimistic_uncoupled_bddBelow hκ₁_pos.le
  obtain ⟨κ₂, hκ₂_pos, _, hbit_P₂, hopt₂, hval₂, hvalE₂⟩ :=
    exists_poly_penalty_uncoupledOptimistic_to_pessimistic_of_attains U₁ hAttain₁ hne₁ hbdd₁
  refine ⟨κ₁, κ₂, hκ₁_pos, hκ₂_pos, hbit_U₁, hbit_P₂, ?_,
    hval₁.trans hval₂, hvalE₁.trans hvalE₂⟩
  rw [hopt₁, hopt₂, ← Set.image_comp]
  rfl

/-- Non-vacuity witness for the end-to-end reformulations: `fin2WitnessCoupledPessimistic`
satisfies standing assumptions (i)–(iii), admits a bilevel-feasible leader decision, and
instantiates both `coupledPessimistic_to_uncoupledOptimistic_poly` and
`coupledPessimistic_to_uncoupledPessimistic_poly`. -/
theorem coupledPessimistic_endToEnd_nonvacuous :
    ∃ P : CoupledPessimisticBilevel (Fin 2) (Fin 2) (Fin 4) (Fin 1) (Fin 4) ℚ,
      P.SatisfiesStandingAssumptions ∧
      (∃ x, P.toReal.IsFeasible x) ∧
      (∃ κ : ℚ, 0 < κ ∧
        (penalizedCoupledOptimistic (zengCoupledOptimistic P) κ).bitSize ≤
          32 * (16 * P.bitSize ^ 3) ^ 3 + 4 * (16 * P.bitSize ^ 3) ^ 2 + 24 ∧
        P.toReal.globalOptima =
          (fun z i ↦ z (.inl i)) ''
            (penalizedCoupledOptimistic (zengCoupledOptimistic P) κ).toReal.globalOptima ∧
        P.toReal.optValue =
          (penalizedCoupledOptimistic (zengCoupledOptimistic P) κ).toReal.optValue ∧
        P.toReal.optValueEReal =
          (penalizedCoupledOptimistic (zengCoupledOptimistic P) κ).toReal.optValueEReal) ∧
      (∃ (κ₁ κ₂ : ℚ), 0 < κ₁ ∧ 0 < κ₂ ∧
        let U₁ := penalizedCoupledOptimistic (zengCoupledOptimistic P) κ₁
        let P₂ := epsilonUncoupledPessimistic U₁ κ₂
        U₁.bitSize ≤ 32 * (16 * P.bitSize ^ 3) ^ 3 + 4 * (16 * P.bitSize ^ 3) ^ 2 + 24 ∧
        P₂.bitSize ≤ 31 * U₁.bitSize ^ 2 + 41 ∧
        P.toReal.globalOptima =
          (fun w i ↦ w (.inl (.inl i))) '' P₂.toReal.globalOptima ∧
        P.toReal.optValue = P₂.toReal.optValue ∧
        P.toReal.optValueEReal = P₂.toReal.optValueEReal) :=
  ⟨fin2WitnessCoupledPessimistic, fin2WitnessCoupledPessimistic_satisfiesStandingAssumptions,
    fin2WitnessCoupledPessimistic_exists_isFeasible,
    coupledPessimistic_to_uncoupledOptimistic_poly fin2WitnessCoupledPessimistic
      fin2WitnessCoupledPessimistic_satisfiesStandingAssumptions
      fin2WitnessCoupledPessimistic_exists_isFeasible,
    coupledPessimistic_to_uncoupledPessimistic_poly fin2WitnessCoupledPessimistic
      fin2WitnessCoupledPessimistic_satisfiesStandingAssumptions
      fin2WitnessCoupledPessimistic_exists_isFeasible⟩

end EndToEnd

/-! ### 2. Compiling genuine-carrier counterexamples (`Formalization Notes`) -/

section FormalizationNoteWitnesses

/-- Rational `CoupledOptimisticBilevel` instance satisfying standing assumptions (i)–(iii)
($X = \mathbb{R}^2$, $S(x) = \{0\}$ compact, objective $0$) with unsatisfiable coupling constraint
$0 \cdot x + 0 \cdot y \ge 1$. -/
@[expose] def infeasibleCoupledWitness :
    CoupledOptimisticBilevel (Fin 2) (Fin 2) (Fin 2) (Fin 2) (Fin 4) ℚ where
  G := 0
  g := 0
  c := 0
  d := 0
  f := 0
  A := 0
  B := 0
  a := fun _ ↦ 1
  C := 0
  D := Matrix.of fun i j ↦ match i.val, j.val with
    | 0, 0 => 1 | 1, 0 => -1 | 2, 1 => 1 | 3, 1 => -1 | _, _ => 0
  b := 0

private lemma infeasibleCoupledWitness_lowerFeasible (x : Fin 2 → ℝ) :
    infeasibleCoupledWitness.toReal.lowerFeasible x = {0} := by
  ext y
  rw [CoupledOptimisticBilevel.mem_lowerFeasible_iff]
  simp only [Pi.le_def, CoupledOptimisticBilevel.toReal_b,
    CoupledOptimisticBilevel.toReal_C, CoupledOptimisticBilevel.toReal_D, infeasibleCoupledWitness,
    Matrix.map_zero, Matrix.zero_mulVec, Pi.zero_apply, Rat.cast_zero, zero_add, Matrix.mulVec,
    dotProduct, Fin.sum_univ_two, Matrix.map_apply, Matrix.of_apply, Set.mem_singleton_iff]
  refine ⟨fun h ↦ funext fun j ↦ ?_, fun hy i ↦ by fin_cases i <;> simp [hy]⟩
  have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3
  norm_num at h0 h1 h2 h3
  fin_cases j <;> simp <;> linarith

/-- Infeasibility counterexample for exact coupling-constraint penalization:
`infeasibleCoupledWitness` satisfies all standing assumptions (i)–(iii), yet its coupled global
optima set is `∅` whereas its penalized uncoupled reformulation has `0` as a global optimum (hence
nonempty global optima) for every `κ > 0`. -/
theorem infeasibleCoupledWitness_counterexample :
    infeasibleCoupledWitness.SatisfiesStandingAssumptions ∧
    infeasibleCoupledWitness.toReal.globalOptima = ∅ ∧
    ∀ κ : ℝ, 0 < κ → (0 : Fin 2 → ℝ) ∈
      (penalizedCoupledOptimistic infeasibleCoupledWitness.toReal κ).globalOptima := by
  have hno_feas (x : Fin 2 → ℝ) : ¬ infeasibleCoupledWitness.toReal.IsFeasible x := by
    rintro ⟨_, ⟨y, hy⟩, _⟩
    have hc := (CoupledOptimisticBilevel.mem_coupledLowerArgmin_iff.mp hy).2 0
    simp [infeasibleCoupledWitness] at hc
    linarith
  refine ⟨⟨fun x _ ↦ ?_, ⟨0, fun _ ↦ by simp [infeasibleCoupledWitness]⟩,
      ⟨0, fun _ ⟨x, hx, _⟩ ↦ (hno_feas x hx).elim⟩⟩, ?_, ?_⟩
  · rw [infeasibleCoupledWitness_lowerFeasible]
    exact ⟨Set.singleton_nonempty 0, isCompact_singleton⟩
  · ext x
    simp only [CoupledOptimisticBilevel.mem_globalOptima_iff,
      CoupledOptimisticBilevel.isGloballyOptimal_iff, Set.mem_empty_iff_false, iff_false, not_and]
    exact fun h _ ↦ hno_feas x h
  · intro κ hκ
    have hfeas_any (x : Fin 2 → ℝ) :
        (penalizedCoupledOptimistic infeasibleCoupledWitness.toReal κ).IsFeasible x ∧
        (penalizedCoupledOptimistic infeasibleCoupledWitness.toReal κ).objective x = κ := by
      have hxU : x ∈ infeasibleCoupledWitness.toReal.upperSet := by
        intro _; simp [infeasibleCoupledWitness]
      have hLF : (infeasibleCoupledWitness.toReal.lowerFeasible x).Nonempty ∧
          IsCompact (infeasibleCoupledWitness.toReal.lowerFeasible x) := by
        rw [infeasibleCoupledWitness_lowerFeasible]
        exact ⟨Set.singleton_nonempty 0, isCompact_singleton⟩
      obtain ⟨hxf, y, hy, hobj⟩ :=
        penalizedCoupledOptimistic_isFeasible_of_isCompact hκ.le hxU hLF.1 hLF.2
      have hy0 : y = 0 := by
        have hmem : y ∈ infeasibleCoupledWitness.toReal.lowerFeasible x := hy.1
        rw [infeasibleCoupledWitness_lowerFeasible] at hmem; exact hmem
      subst hy0
      have hviol : couplingViolation infeasibleCoupledWitness.toReal x 0 = 1 := by
        rw [le_antisymm_iff]
        refine ⟨couplingViolation_le_iff.mpr ⟨zero_le_one, fun _ ↦ ?_⟩, ?_⟩
        · simp [infeasibleCoupledWitness, Matrix.mulVec]
        · have hle := le_couplingViolation infeasibleCoupledWitness.toReal x 0 0
          simpa [infeasibleCoupledWitness, Matrix.mulVec] using hle
      rw [hobj, hviol]
      refine ⟨hxf, ?_⟩
      simp [infeasibleCoupledWitness, mul_one]
    rw [UncoupledOptimisticBilevel.mem_globalOptima_iff,
      UncoupledOptimisticBilevel.isGloballyOptimal_iff]
    refine ⟨(hfeas_any 0).1, fun x' _ ↦ ?_⟩
    rw [(hfeas_any 0).2, (hfeas_any x').2]

/-- Rational `CoupledPessimisticBilevel` instance satisfying standing assumptions (i)–(iii)
($X = \mathbb{R}^2$, $S(x) = \{0\}$ compact, objective $0$) with unsatisfiable coupling constraint
$0 \cdot x + 0 \cdot y \ge 1$. -/
@[expose] def infeasibleCoupledPessimisticWitness :
    CoupledPessimisticBilevel (Fin 2) (Fin 2) (Fin 2) (Fin 2) (Fin 4) ℚ where
  G := 0
  g := 0
  c := 0
  f := 0
  A := 0
  B := 0
  a := fun _ ↦ 1
  C := 0
  D := Matrix.of fun i j ↦ match i.val, j.val with
    | 0, 0 => 1 | 1, 0 => -1 | 2, 1 => 1 | 3, 1 => -1 | _, _ => 0
  b := 0

private lemma infeasibleCoupledPessimisticWitness_lowerFeasible (x : Fin 2 → ℝ) :
    infeasibleCoupledPessimisticWitness.toReal.lowerFeasible x = {0} := by
  ext y
  rw [CoupledPessimisticBilevel.mem_lowerFeasible_iff]
  simp only [Pi.le_def, CoupledPessimisticBilevel.toReal_b,
    CoupledPessimisticBilevel.toReal_C, CoupledPessimisticBilevel.toReal_D,
    infeasibleCoupledPessimisticWitness, Matrix.map_zero, Matrix.zero_mulVec, Pi.zero_apply,
    Rat.cast_zero, zero_add, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.map_apply,
    Matrix.of_apply, Set.mem_singleton_iff]
  refine ⟨fun h ↦ funext fun j ↦ ?_, fun hy i ↦ by fin_cases i <;> simp [hy]⟩
  have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3
  norm_num at h0 h1 h2 h3
  fin_cases j <;> simp <;> linarith

/-- Infeasibility counterexample for the Section 3 end-to-end coupled pessimistic reformulations:
`infeasibleCoupledPessimisticWitness` satisfies standing assumptions (i)–(iii), yet its coupled
pessimistic global optima set is `∅` whereas both `penalizedCoupledOptimistic` (for every `κ₁ > 0`)
and `epsilonUncoupledPessimistic` (for every `κ₁ > 0, κ₂ > 0`) have nonempty projected global
optima containing `0`. -/
theorem infeasibleCoupledPessimisticWitness_counterexample :
    infeasibleCoupledPessimisticWitness.SatisfiesStandingAssumptions ∧
    infeasibleCoupledPessimisticWitness.toReal.globalOptima = ∅ ∧
    (∀ κ₁ : ℚ, 0 < κ₁ →
      (0 : Fin 2 → ℝ) ∈ (fun z i ↦ z (.inl i)) ''
        (penalizedCoupledOptimistic
          (zengCoupledOptimistic infeasibleCoupledPessimisticWitness) κ₁).toReal.globalOptima) ∧
    (∀ κ₁ κ₂ : ℚ, 0 < κ₁ → 0 < κ₂ →
      (0 : Fin 2 → ℝ) ∈ (fun w i ↦ w (.inl (.inl i))) ''
        (epsilonUncoupledPessimistic
          (penalizedCoupledOptimistic
            (zengCoupledOptimistic infeasibleCoupledPessimisticWitness) κ₁)
          κ₂).toReal.globalOptima) := by
  have hno_feas (x : Fin 2 → ℝ) : ¬ infeasibleCoupledPessimisticWitness.toReal.IsFeasible x := by
    rintro ⟨_, hcoupl⟩
    have h0_arg : (0 : Fin 2 → ℝ) ∈ infeasibleCoupledPessimisticWitness.toReal.lowerArgmin x := by
      rw [CoupledPessimisticBilevel.mem_lowerArgmin_iff,
        infeasibleCoupledPessimisticWitness_lowerFeasible]
      exact ⟨rfl, fun y' _ ↦ by simp [infeasibleCoupledPessimisticWitness]⟩
    have hc := hcoupl 0 h0_arg 0
    simp [infeasibleCoupledPessimisticWitness] at hc
    linarith
  have hstand : infeasibleCoupledPessimisticWitness.SatisfiesStandingAssumptions := by
    refine ⟨fun x _ ↦ ?_, ⟨0, fun _ ↦ by simp [infeasibleCoupledPessimisticWitness]⟩,
      ⟨0, by rintro _ ⟨x, _, rfl⟩; simp [infeasibleCoupledPessimisticWitness]⟩⟩
    rw [infeasibleCoupledPessimisticWitness_lowerFeasible]
    exact ⟨Set.singleton_nonempty 0, isCompact_singleton⟩
  have hZ := hstand.zengCoupledOptimistic
  refine ⟨hstand, ?_, ?_, ?_⟩
  · ext x
    simp only [CoupledPessimisticBilevel.mem_globalOptima_iff,
      CoupledPessimisticBilevel.isGloballyOptimal_iff, Set.mem_empty_iff_false, iff_false, not_and]
    exact fun h _ ↦ hno_feas x h
  · intro κ₁ hκ₁
    let U₁ := penalizedCoupledOptimistic
      (zengCoupledOptimistic infeasibleCoupledPessimisticWitness) κ₁
    have h0U : (0 : Fin 2 ⊕ Fin 2 → ℝ) ∈ U₁.toReal.upperSet := by
      dsimp only [U₁]
      rw [penalizedCoupledOptimistic_toReal, penalizedCoupledOptimistic_upperSet,
        zengCoupledOptimistic_toReal, mem_zengCoupledOptimistic_upperSet_iff]
      refine ⟨fun _ ↦ by simp [infeasibleCoupledPessimisticWitness], ?_⟩
      rw [infeasibleCoupledPessimisticWitness_lowerFeasible]
      rfl
    have hU₁_eval (z : Fin 2 ⊕ Fin 2 → ℝ) (hz : z ∈ U₁.toReal.upperSet) :
        U₁.toReal.IsFeasible z ∧ U₁.toReal.objective z = (κ₁ : ℝ) := by
      dsimp only [U₁] at hz ⊢
      rw [penalizedCoupledOptimistic_toReal, penalizedCoupledOptimistic_upperSet] at hz
      rw [penalizedCoupledOptimistic_toReal]
      have hLF := hZ.lowerFeasible_nonempty_isCompact hz
      obtain ⟨hzf, y, _, hobj⟩ := penalizedCoupledOptimistic_isFeasible_of_isCompact
        (Rat.cast_nonneg.mpr hκ₁.le) hz hLF.1 hLF.2
      rw [zengCoupledOptimistic_toReal] at hobj hzf
      have hviol : couplingViolation
          (zengCoupledOptimistic infeasibleCoupledPessimisticWitness.toReal) z y = 1 := by
        rw [le_antisymm_iff]
        refine ⟨couplingViolation_le_iff.mpr ⟨zero_le_one, fun _ ↦ ?_⟩, ?_⟩
        · simp [zengCoupledOptimistic, infeasibleCoupledPessimisticWitness, Matrix.mulVec,
            dotProduct]
        · have hle := le_couplingViolation
            (zengCoupledOptimistic infeasibleCoupledPessimisticWitness.toReal) z y 0
          simpa [zengCoupledOptimistic, infeasibleCoupledPessimisticWitness, Matrix.mulVec,
            dotProduct] using hle
      rw [zengCoupledOptimistic_toReal, hobj, hviol]
      refine ⟨hzf, ?_⟩
      simp [zengCoupledOptimistic, infeasibleCoupledPessimisticWitness, dotProduct,
        Fintype.sum_sum_type]
    refine ⟨0, ⟨(hU₁_eval 0 h0U).1, fun z' hz' ↦ ?_⟩, rfl⟩
    rw [(hU₁_eval 0 h0U).2, (hU₁_eval z' hz'.1).2]
  · intro κ₁ κ₂ hκ₁ _
    let U₁ := penalizedCoupledOptimistic
      (zengCoupledOptimistic infeasibleCoupledPessimisticWitness) κ₁
    let P₂ := epsilonUncoupledPessimistic U₁ κ₂
    have hU₁_f : U₁.toReal.f = 0 := by
      dsimp only [U₁]
      rw [penalizedCoupledOptimistic_toReal, penalizedCoupledOptimistic_f,
        zengCoupledOptimistic_toReal]
      ext j
      rcases j with ⟨i, j'⟩ | _ <;> simp [infeasibleCoupledPessimisticWitness]
    have hU₁_c : U₁.toReal.c = 0 := by
      dsimp only [U₁]
      rw [penalizedCoupledOptimistic_toReal, penalizedCoupledOptimistic_c,
        zengCoupledOptimistic_toReal, zengCoupledOptimistic_c]
      ext i
      rcases i with _ | _ <;> simp [infeasibleCoupledPessimisticWitness]
    have hU₁_d (v) : U₁.toReal.d ⬝ᵥ v = (κ₁ : ℝ) * v (.inr default) := by
      dsimp only [U₁]
      rw [penalizedCoupledOptimistic_toReal, penalizedCoupledOptimistic_d,
        zengCoupledOptimistic_toReal, zengCoupledOptimistic_d]
      simp [dotProduct, Fintype.sum_sum_type]
    have h_lowerOptVal_zero (z : Fin 2 ⊕ Fin 2 → ℝ) (hne : (U₁.toReal.lowerFeasible z).Nonempty) :
        lowerOptVal U₁.toReal.f U₁.toReal.C U₁.toReal.D U₁.toReal.b z = 0 := by
      rw [lowerOptVal_def]
      have himg : (U₁.toReal.f ⬝ᵥ ·) '' U₁.toReal.lowerFeasible z = {0} := by
        ext r
        simp only [hU₁_f, Set.mem_image, zero_dotProduct, Set.mem_singleton_iff]
        exact ⟨fun ⟨_, _, hr⟩ ↦ hr.symm, fun hr ↦ let ⟨y, hy⟩ := hne; ⟨y, hy, hr.symm⟩⟩
      rw [← U₁.toReal.lowerFeasible_def, himg, csInf_singleton]
    have hP₂_ge (w) (hw : P₂.toReal.IsFeasible w) :
        (κ₁ : ℝ) ≤ P₂.toReal.objective w := by
      obtain ⟨hfeas_iff, hobj_eq, _, _, _⟩ :=
        epsilonUncoupledOptimistic_eq_epsilonUncoupledPessimistic U₁.toReal (κ₂ : ℝ)
      dsimp only [P₂] at hw ⊢
      rw [epsilonUncoupledPessimistic_toReal] at hw ⊢
      have hwO := (hfeas_iff w).mpr hw
      rw [← hobj_eq w hwO]
      obtain ⟨hwU, _⟩ :=
        (epsilonUncoupledOptimistic_isFeasible_and_objective U₁.toReal (κ₂ : ℝ) w).1.mp hwO
      rw [(epsilonUncoupledOptimistic_isFeasible_and_objective U₁.toReal (κ₂ : ℝ) w).2 hwO]
      rw [mem_epsilonCoupledOptimistic_upperSet_iff] at hwU
      have hyBar_in : (fun j ↦ w (.inr j)) ∈ U₁.toReal.lowerFeasible (fun i ↦ w (.inl i)) :=
        hwU.2
      have hy1 : 1 ≤ w (.inr (.inr default)) := by
        have hmem := hyBar_in
        dsimp only [U₁] at hmem
        rw [penalizedCoupledOptimistic_toReal,
          mem_penalizedCoupledOptimistic_lowerFeasible_iff] at hmem
        have hc := hmem.2.2 0
        simpa [zengCoupledOptimistic, infeasibleCoupledPessimisticWitness, Matrix.mulVec,
          dotProduct] using hc
      rw [h_lowerOptVal_zero _ ⟨_, hyBar_in⟩, hU₁_c, zero_dotProduct, zero_add, hU₁_d, hU₁_f,
        zero_dotProduct, sub_zero, mul_zero, add_zero]
      exact le_mul_of_one_le_right (Rat.cast_nonneg.mpr hκ₁.le) hy1
    have hw₀_ex : ∀ w₀,
        w₀ = Sum.elim (0 : Fin 2 ⊕ Fin 2 → ℝ) (Sum.elim (0 : Fin 2 × Fin 2 → ℝ) fun _ ↦ 1) →
        P₂.toReal.IsFeasible w₀ ∧ P₂.toReal.objective w₀ = (κ₁ : ℝ) := by
      intro w₀ hw₀
      obtain ⟨hfeas_iff, hobj_eq, _, _, _⟩ :=
        epsilonUncoupledOptimistic_eq_epsilonUncoupledPessimistic U₁.toReal (κ₂ : ℝ)
      dsimp only [P₂]
      rw [epsilonUncoupledPessimistic_toReal]
      have hyBar₀_in :
          (fun j ↦ w₀ (.inr j)) ∈ U₁.toReal.lowerFeasible (fun i ↦ w₀ (.inl i)) := by
        dsimp only [U₁]
        rw [penalizedCoupledOptimistic_toReal, mem_penalizedCoupledOptimistic_lowerFeasible_iff]
        refine ⟨?_, ?_, fun _ ↦ ?_⟩
        · rw [zengCoupledOptimistic_toReal, mem_zengCoupledOptimistic_lowerFeasible_iff]
          intro _
          rw [mem_zengSubproblemFeasible_iff, infeasibleCoupledPessimisticWitness_lowerFeasible]
          refine ⟨?_, by simp [hw₀]⟩
          ext j; simp [hw₀]
        · simp [hw₀]
        · simp [hw₀, zengCoupledOptimistic, infeasibleCoupledPessimisticWitness, Matrix.mulVec]
      have hw₀U : w₀ ∈ (epsilonCoupledOptimistic U₁.toReal).upperSet := by
        rw [mem_epsilonCoupledOptimistic_upperSet_iff]
        refine ⟨?_, hyBar₀_in⟩
        dsimp only [U₁]
        rw [penalizedCoupledOptimistic_toReal, penalizedCoupledOptimistic_upperSet,
          zengCoupledOptimistic_toReal, mem_zengCoupledOptimistic_upperSet_iff]
        refine ⟨fun _ ↦ by simp [hw₀, infeasibleCoupledPessimisticWitness], ?_⟩
        rw [infeasibleCoupledPessimisticWitness_lowerFeasible]
        ext j; simp [hw₀]
      have harg_ne : (U₁.toReal.lowerArgmin (fun i ↦ w₀ (.inl i))).Nonempty := by
        refine ⟨fun j ↦ w₀ (.inr j), hyBar₀_in, fun y' _ ↦ ?_⟩
        rw [hU₁_f]
        simp
      have hw₀O : (epsilonUncoupledOptimistic U₁.toReal (κ₂ : ℝ)).IsFeasible w₀ :=
        (epsilonUncoupledOptimistic_isFeasible_and_objective U₁.toReal (κ₂ : ℝ) w₀).1.mpr
          ⟨hw₀U, harg_ne⟩
      refine ⟨(hfeas_iff w₀).mp hw₀O, ?_⟩
      rw [← hobj_eq w₀ hw₀O,
        (epsilonUncoupledOptimistic_isFeasible_and_objective U₁.toReal (κ₂ : ℝ) w₀).2 hw₀O,
        h_lowerOptVal_zero _ ⟨_, hyBar₀_in⟩, hU₁_c, zero_dotProduct, zero_add, hU₁_d, hU₁_f,
        zero_dotProduct, sub_zero, mul_zero, add_zero]
      simp [hw₀]
    refine ⟨Sum.elim (0 : Fin 2 ⊕ Fin 2 → ℝ) (Sum.elim (0 : Fin 2 × Fin 2 → ℝ) fun _ ↦ 1),
      ⟨(hw₀_ex _ rfl).1, fun w' hw' ↦ ?_⟩, rfl⟩
    rw [(hw₀_ex _ rfl).2]
    exact hP₂_ge w' hw'

/-- Rational `CoupledOptimisticBilevel` instance satisfying standing assumptions (i)–(iii)
($X = \{(x_1, x_2) \ge 0 \mid x_2 \le 1 + x_1\}$, $S(x) = \{(\max(0, 1 - x_1), 0)\}$, coupling
constraint $y_1 \ge 1$, upper-level objective $x_1 - 2 x_2$) and admitting bilevel-feasible points
(with unique global optimum $(0, 1)$), yet unbounded below along bilevel-infeasible rays of $X$
so that `penalizedCoupledOptimistic` has empty global optima for every `κ > 0`. -/
@[expose] def unboundedUncoupledCoupledWitness :
    CoupledOptimisticBilevel (Fin 2) (Fin 2) (Fin 3) (Fin 2) (Fin 5) ℚ where
  G := Matrix.of ![![1, 0], ![0, 1], ![1, -1]]
  g := ![0, 0, -1]
  c := ![1, -2]
  d := 0
  f := ![1, 0]
  A := 0
  B := Matrix.of ![![1, 0], ![1, 0]]
  a := ![1, 1]
  C := Matrix.of ![![0, 0], ![1, 0], ![0, 0], ![0, 0], ![0, 0]]
  D := Matrix.of ![![1, 0], ![1, 0], ![-1, 0], ![0, 1], ![0, -1]]
  b := ![0, 1, -2, 0, 0]

private lemma unboundedUncoupledCoupledWitness_upperSet_iff (x : Fin 2 → ℝ) :
    x ∈ unboundedUncoupledCoupledWitness.toReal.upperSet ↔
      0 ≤ x 0 ∧ 0 ≤ x 1 ∧ x 1 ≤ 1 + x 0 := by
  rw [CoupledOptimisticBilevel.mem_upperSet_iff]
  simp only [Pi.le_def, CoupledOptimisticBilevel.toReal_g, CoupledOptimisticBilevel.toReal_G,
    unboundedUncoupledCoupledWitness, Matrix.mulVec, dotProduct, Matrix.map_apply,
    Fin.sum_univ_two, Matrix.of_apply]
  refine ⟨fun h ↦ ?_, fun ⟨hx0, hx1, hdiff⟩ i ↦ ?_⟩
  · have h0 := h 0; have h1 := h 1; have h2 := h 2
    norm_num at h0 h1 h2
    exact ⟨by linarith, by linarith, by linarith⟩
  · fin_cases i <;> norm_num <;> linarith

private lemma unboundedUncoupledCoupledWitness_lowerFeasible_iff (x y : Fin 2 → ℝ) :
    y ∈ unboundedUncoupledCoupledWitness.toReal.lowerFeasible x ↔
      (max 0 (1 - x 0) ≤ y 0 ∧ y 0 ≤ 2) ∧ y 1 = 0 := by
  rw [CoupledOptimisticBilevel.mem_lowerFeasible_iff]
  simp only [Pi.le_def, Pi.add_apply, CoupledOptimisticBilevel.toReal_b,
    CoupledOptimisticBilevel.toReal_C, CoupledOptimisticBilevel.toReal_D,
    unboundedUncoupledCoupledWitness, Matrix.mulVec, dotProduct, Matrix.map_apply,
    Fin.sum_univ_two, Matrix.of_apply, max_le_iff]
  refine ⟨fun h ↦ ?_, fun ⟨⟨⟨h0, h1⟩, h2⟩, hy1⟩ i ↦ ?_⟩
  · have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3; have h4 := h 4
    norm_num at h0 h1 h2 h3 h4
    exact ⟨⟨⟨by linarith, by linarith⟩, by linarith⟩, by linarith⟩
  · fin_cases i <;> norm_num <;> linarith

private lemma unboundedUncoupledCoupledWitness_lowerFeasible_eq_image (x : Fin 2 → ℝ) :
    unboundedUncoupledCoupledWitness.toReal.lowerFeasible x =
      (fun t : ℝ ↦ (![t, 0] : Fin 2 → ℝ)) '' Set.Icc (max 0 (1 - x 0)) 2 := by
  ext y
  rw [unboundedUncoupledCoupledWitness_lowerFeasible_iff, Set.mem_image]
  refine ⟨fun ⟨hy0, hy1⟩ ↦ ⟨y 0, hy0, ?_⟩, fun ⟨t, ht, hy⟩ ↦ ?_⟩
  · ext i; fin_cases i <;> simp [hy1]
  · rw [← hy]; exact ⟨ht, rfl⟩

private lemma unboundedUncoupledCoupledWitness_lowerArgmin {x : Fin 2 → ℝ} (hx0 : 0 ≤ x 0) :
    unboundedUncoupledCoupledWitness.toReal.lowerArgmin x =
      {![max 0 (1 - x 0), 0]} := by
  ext y
  rw [CoupledOptimisticBilevel.mem_lowerArgmin_iff]
  have hmax2 : max 0 (1 - x 0) ≤ 2 := max_le (by norm_num) (by linarith)
  have hf (v : Fin 2 → ℝ) : unboundedUncoupledCoupledWitness.toReal.f ⬝ᵥ v = v 0 := by
    simp [unboundedUncoupledCoupledWitness, dotProduct, Fin.sum_univ_two]
  simp only [unboundedUncoupledCoupledWitness_lowerFeasible_iff, hf, Set.mem_singleton_iff]
  refine ⟨fun ⟨⟨⟨hy_lo, _⟩, hy1⟩, hmin⟩ ↦ ?_, fun hy ↦ ?_⟩
  · have hle := hmin ![max 0 (1 - x 0), 0] ⟨⟨le_rfl, hmax2⟩, rfl⟩
    simp only [Matrix.cons_val_zero] at hle
    have hy0 : y 0 = max 0 (1 - x 0) := le_antisymm hle hy_lo
    ext i; fin_cases i <;> simp [hy0, hy1]
  · subst hy
    exact ⟨⟨⟨le_rfl, hmax2⟩, rfl⟩, fun y' hy' ↦ hy'.1.1⟩

/-- Uncoupled-unboundedness counterexample for exact coupling-constraint penalization:
`unboundedUncoupledCoupledWitness` satisfies standing assumptions (i)–(iii), admits
bilevel-feasible points, and has nonempty global optima, yet because $c^\top x + d^\top y$ is
unbounded below along bilevel-infeasible rays of $X$,
`(penalizedCoupledOptimistic unboundedUncoupledCoupledWitness.toReal κ).globalOptima = ∅` for every
`κ > 0`. -/
theorem unboundedUncoupledCoupledWitness_counterexample :
    unboundedUncoupledCoupledWitness.SatisfiesStandingAssumptions ∧
    (∃ x, unboundedUncoupledCoupledWitness.toReal.IsFeasible x) ∧
    (unboundedUncoupledCoupledWitness.toReal.globalOptima).Nonempty ∧
    ∀ κ : ℝ, 0 < κ →
      (penalizedCoupledOptimistic unboundedUncoupledCoupledWitness.toReal κ).globalOptima = ∅ := by
  have h1 : ∀ x ∈ unboundedUncoupledCoupledWitness.toReal.upperSet,
      (unboundedUncoupledCoupledWitness.toReal.lowerFeasible x).Nonempty ∧
        IsCompact (unboundedUncoupledCoupledWitness.toReal.lowerFeasible x) := by
    intro x hx
    rw [unboundedUncoupledCoupledWitness_upperSet_iff] at hx
    rw [unboundedUncoupledCoupledWitness_lowerFeasible_eq_image]
    have hmax2 : max 0 (1 - x 0) ≤ 2 := max_le (by norm_num) (by linarith [hx.1])
    have hcont : Continuous (fun t : ℝ ↦ (![t, 0] : Fin 2 → ℝ)) :=
      continuous_pi fun i ↦ by fin_cases i <;> [exact continuous_id; exact continuous_const]
    exact ⟨⟨_, ⟨max 0 (1 - x 0), ⟨le_rfl, hmax2⟩, rfl⟩⟩, isCompact_Icc.image hcont⟩
  have hc_dot (x : Fin 2 → ℝ) :
      unboundedUncoupledCoupledWitness.toReal.c ⬝ᵥ x = x 0 - 2 * x 1 := by
    simp [unboundedUncoupledCoupledWitness, dotProduct, Fin.sum_univ_two]
    ring
  have hd_dot (v : Fin 2 → ℝ) : unboundedUncoupledCoupledWitness.toReal.d ⬝ᵥ v = 0 := by
    simp [unboundedUncoupledCoupledWitness, dotProduct]
  have hfeas_lb : ∀ x, unboundedUncoupledCoupledWitness.toReal.IsFeasible x →
      -2 ≤ unboundedUncoupledCoupledWitness.toReal.objective x := by
    intro x hx
    have hxU := (unboundedUncoupledCoupledWitness_upperSet_iff x).mp hx.1
    obtain ⟨y, hyC⟩ := hx.2.1
    have hyS : y = ![max 0 (1 - x 0), 0] := by
      have hy := hyC.1
      rwa [unboundedUncoupledCoupledWitness_lowerArgmin hxU.1] at hy
    have hcoupl := hyC.2 0
    rw [hyS] at hcoupl
    simp only [CoupledOptimisticBilevel.toReal_a, CoupledOptimisticBilevel.toReal_A,
      CoupledOptimisticBilevel.toReal_B, Pi.add_apply, unboundedUncoupledCoupledWitness,
      Matrix.mulVec, dotProduct, Matrix.map_apply, Fin.sum_univ_two, Matrix.of_apply] at hcoupl
    norm_num at hcoupl
    have hx0_le : x 0 ≤ 0 := hcoupl
    have hobj : unboundedUncoupledCoupledWitness.toReal.objective x = x 0 - 2 * x 1 := by
      rw [CoupledOptimisticBilevel.objective_eq_of_isMin hyC
          (fun y' _ ↦ by simp [unboundedUncoupledCoupledWitness]),
        hc_dot, hd_dot, add_zero]
    linarith [hxU.2.2]
  let xStar : Fin 2 → ℝ := ![0, 1]
  have hxStar_opt : xStar ∈ unboundedUncoupledCoupledWitness.toReal.globalOptima := by
    have hxStar_U : xStar ∈ unboundedUncoupledCoupledWitness.toReal.upperSet := by
      rw [unboundedUncoupledCoupledWitness_upperSet_iff]
      simp [xStar]
    let yStar : Fin 2 → ℝ := ![1, 0]
    have hyStar_S : yStar ∈ unboundedUncoupledCoupledWitness.toReal.lowerArgmin xStar := by
      rw [unboundedUncoupledCoupledWitness_lowerArgmin (by simp [xStar])]
      simp [xStar, yStar]
    have hyStar_C : yStar ∈ unboundedUncoupledCoupledWitness.toReal.coupledLowerArgmin xStar := by
      refine ⟨hyStar_S, fun i ↦ ?_⟩
      fin_cases i <;> simp [unboundedUncoupledCoupledWitness, yStar, Matrix.mulVec, dotProduct,
        Fin.sum_univ_two]
    have hxStar_feas : unboundedUncoupledCoupledWitness.toReal.IsFeasible xStar :=
      ⟨hxStar_U, ⟨yStar, hyStar_C⟩,
        ⟨0, by rintro _ ⟨y, _, rfl⟩; simp [unboundedUncoupledCoupledWitness]⟩⟩
    have hxStar_obj : unboundedUncoupledCoupledWitness.toReal.objective xStar = -2 := by
      rw [CoupledOptimisticBilevel.objective_eq_of_isMin hyStar_C
          (fun y' _ ↦ by simp [unboundedUncoupledCoupledWitness]),
        hc_dot, hd_dot, add_zero]
      simp [xStar]
    refine ⟨hxStar_feas, fun x' hx' ↦ ?_⟩
    linarith [hfeas_lb x' hx']
  refine ⟨⟨h1, ⟨xStar, hxStar_opt.1.1⟩, ⟨-2, by
      rintro _ ⟨x, hx, rfl⟩; exact hfeas_lb x hx⟩⟩,
    ⟨xStar, hxStar_opt.1⟩, ⟨xStar, hxStar_opt⟩, fun κ hκ ↦ ?_⟩
  ext x
  simp only [UncoupledOptimisticBilevel.mem_globalOptima_iff,
    UncoupledOptimisticBilevel.isGloballyOptimal_iff, Set.mem_empty_iff_false, iff_false]
  intro hx
  let t : ℝ := max 1 (κ -
    (penalizedCoupledOptimistic unboundedUncoupledCoupledWitness.toReal κ).objective x)
  have ht1 : 1 ≤ t := le_max_left _ _
  let xt : Fin 2 → ℝ := ![t, 1 + t]
  have hxt_U : xt ∈ unboundedUncoupledCoupledWitness.toReal.upperSet := by
    rw [unboundedUncoupledCoupledWitness_upperSet_iff]
    simp only [xt, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    exact ⟨by linarith, by linarith, le_rfl⟩
  have hLF_t := h1 xt hxt_U
  obtain ⟨hxt_feas, y, hyS, hxt_obj⟩ :=
    penalizedCoupledOptimistic_isFeasible_of_isCompact hκ.le hxt_U hLF_t.1 hLF_t.2
  have hy0 : y = 0 := by
    rw [unboundedUncoupledCoupledWitness_lowerArgmin (by simp [xt]; linarith)] at hyS
    rw [hyS]
    ext i
    fin_cases i <;> simp [xt, max_eq_left (show 1 - t ≤ 0 by linarith)]
  subst hy0
  have hviol : couplingViolation unboundedUncoupledCoupledWitness.toReal xt 0 = 1 := by
    rw [le_antisymm_iff]
    refine ⟨couplingViolation_le_iff.mpr ⟨zero_le_one, fun i ↦ ?_⟩, ?_⟩
    · fin_cases i <;> simp [unboundedUncoupledCoupledWitness, Matrix.mulVec]
    · have hle := le_couplingViolation unboundedUncoupledCoupledWitness.toReal xt 0 0
      simpa [unboundedUncoupledCoupledWitness, Matrix.mulVec] using hle
  rw [hviol, hc_dot, hd_dot, add_zero, mul_one] at hxt_obj
  simp only [xt, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hxt_obj
  have hlt : t - 2 * (1 + t) + κ <
      (penalizedCoupledOptimistic unboundedUncoupledCoupledWitness.toReal κ).objective x := by
    have hκ_le : κ -
        (penalizedCoupledOptimistic unboundedUncoupledCoupledWitness.toReal κ).objective x ≤ t :=
      le_max_right _ _
    linarith
  have hle := hx.2 xt hxt_feas
  linarith

end FormalizationNoteWitnesses

end Papers.arxiv_2503_01563

end
