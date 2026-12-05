module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: François Pacaud, Armin Nurkanović, Anton
   Pozharskiy, Alexis Montoison, and Sungho Shin, "An Augmented Lagrangian Method on GPU for
   Security-Constrained AC Optimal Power Flow", arXiv:2510.13333 (v1, 2025-10-15),
   https://arxiv.org/abs/2510.13333v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_13333.MPCCBasic

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.Linarith

/-!
# Strong Stationarity, MPCC-LICQ, Scholtes Regularization, and $\ell_1$-Exact Penalty

Building on `Papers.arxiv_2510_13333.MPCCBasic` (which is publicly re-exported), this module
develops the first-order stationarity theory, constraint qualification, and solution methods for
vertical Mathematical Programs with Complementarity Constraints (MPCC):

1. **Biactive index partition, strong stationarity, and MPCC-LICQ (`index_partition`,
   `IsStronglyStationary`, `relaxedNLP`, `HasMPCCLICQ`,
   `isStronglyStationary_iff_exists_isKKTPoint_relaxedNLP`,
   `isStronglyStationary_of_isLocalMinOn_hasMPCCLICQ`,
   `isStronglyStationary_of_isLocalMinOn_contDiffAt_hasMPCCLICQ`,
   `unique_multipliers_of_hasMPCCLICQ`)**: pairwise-disjoint index partition, parameter-clean
   equivalence between strong stationarity and KKT stationarity of `relaxedNLP`,
   `DifferentiableAt`-guarded equivalence with `fderiv (mpccLagrangian ...) = 0`, first-order
   necessity of strong stationarity for local minimizers under `HasMPCCLICQ` (Scheel–Scholtes),
   multiplier uniqueness under `HasMPCCLICQ`, and a non-degenerate `HasMPCCLICQ` counterexample with
   `Fin 1` equalities when `0 ≤ ξ ⊥ w₀ ≥ 0` is omitted.
2. **Scholtes relaxation and $\ell_1$-exact penalty (`scholtesFeasibleSet`, `scholtesNLP`,
   `iInter_scholtesFeasibleSet_eq`, `isFeasible_of_tendsto_scholtesFeasibleSet`, `l1PenaltyNLP`,
   `isStronglyStationary_of_isLocalMinOn_l1Penalty_hasMPCCLICQ`)**: exact intersection and
   sequential limit recovery of the MPCC feasible set as $\tau \downarrow 0$, exact $\ell_1$-penalty
   agreement on $\Omega$, and proof that any MPCC-feasible local minimizer (or KKT point) of the
   $\ell_1$-penalized NLP under `HasMPCCLICQ` is strongly stationary (Ralph–Wright).

## Main declarations

- `MPCC.VerticalMPCC.index_partition`, `MPCC.VerticalMPCC.IsStronglyStationary`,
  `MPCC.VerticalMPCC.isStronglyStationary_iff_fderiv_mpccLagrangian`,
  `MPCC.VerticalMPCC.relaxedNLP`, `MPCC.VerticalMPCC.HasMPCCLICQ`,
  `MPCC.VerticalMPCC.isStronglyStationary_iff_exists_isKKTPoint_relaxedNLP`,
  `MPCC.VerticalMPCC.isStronglyStationary_of_isLocalMinOn_hasMPCCLICQ`,
  `MPCC.VerticalMPCC.isStronglyStationary_of_isLocalMinOn_contDiffAt_hasMPCCLICQ`,
  `MPCC.VerticalMPCC.unique_multipliers_of_hasMPCCLICQ`,
  `MPCC.VerticalMPCC.IsPrintedStrongStationarity`,
  `MPCC.VerticalMPCC.exists_printedStrongStationarity_not_kkt_relaxedNLP`.
- `MPCC.VerticalMPCC.scholtesFeasibleSet`,
  `MPCC.VerticalMPCC.feasibleSet_subset_scholtesFeasibleSet`,
  `MPCC.VerticalMPCC.iInter_scholtesFeasibleSet_eq`,
  `MPCC.VerticalMPCC.scholtesNLP`,
  `MPCC.VerticalMPCC.isFeasible_of_tendsto_scholtesFeasibleSet`,
  `MPCC.VerticalMPCC.l1PenaltyObj`, `MPCC.VerticalMPCC.l1PenaltyNLP`,
  `MPCC.VerticalMPCC.l1PenaltyObj_eq_obj_of_isFeasible`,
  `MPCC.VerticalMPCC.l1PenaltyObj_ge_obj_and_eq_iff`,
  `MPCC.VerticalMPCC.isStronglyStationary_of_isKKTPoint_l1PenaltyNLP`,
  `MPCC.VerticalMPCC.isStronglyStationary_of_isLocalMinOn_l1Penalty_hasMPCCLICQ`.

## Source correspondence

- `arxiv.tex` (`arXiv:2510.13333v1`):
  - Section III-B (`\label{sec:mpcc:stationary}`, Eq. 10, `\label{eq:strongstationarity}` Eq. 11,
    relaxed NLP and MPCC-LICQ lines 595–599).
  - Section III-C (`\label{sec:mpcc:solution}`, Scholtes relaxation lines 608–611 and $\ell_1$-exact
    penalty under MPCC-LICQ lines 613–616).

## Formalization notes

See `Papers/arxiv_2510_13333/README.md` (`## Formalization Notes`, Item 1) for the compiled-TeX
discrepancy in Section III-B Eq. `(11)` (`\label{eq:strongstationarity}`, lines 583–596 of
`arXiv:2510.13333v1`), where the multiplier space omits `ℝ^{n-2p}` and Eq. `(11)` omits
`0 ≤ ξ ⊥ w₀ ≥ 0` (`exists_printedStrongStationarity_not_kkt_relaxedNLP`).
-/

@[expose] public section

namespace Papers.arxiv_2510_13333

open Set Filter
open scoped BigOperators Topology

namespace MPCC
namespace VerticalMPCC

/-! ### 4. Biactive Index Partition, Strong Stationarity, Relaxed NLP, and MPCC-LICQ -/

section StrongStationarity

variable {ι₀ ιₚ ιEq : Type*}

/-- At any MPCC-feasible point `w`, the index sets `indexPosZero w`, `indexZeroPos w`, and
`indexZeroZero w` partition `ιₚ` into pairwise disjoint subsets. -/
theorem index_partition (P : VerticalMPCC ι₀ ιₚ ιEq) {w : VarSpace ι₀ ιₚ}
    (hw : P.IsFeasible w) :
    (indexPosZero w ∪ indexZeroPos w ∪ indexZeroZero w = Set.univ) ∧
      Disjoint (indexPosZero w) (indexZeroPos w) ∧
      Disjoint (indexPosZero w) (indexZeroZero w) ∧
      Disjoint (indexZeroPos w) (indexZeroZero w) := by
  refine ⟨Set.eq_univ_of_forall fun i ↦ ?_, ?_, ?_, ?_⟩
  · have hc := hw.2.2 i
    rcases eq_or_lt_of_le hc.1 with h1 | h1
    · rcases eq_or_lt_of_le hc.2.1 with h2 | h2
      · exact Or.inr ⟨h1.symm, h2.symm⟩
      · exact Or.inl (Or.inr ⟨h1.symm, h2⟩)
    · exact Or.inl (Or.inl ⟨h1, hc.right_eq_zero_of_pos h1⟩)
  · rw [Set.disjoint_left]; intro i h1 h2; linarith [h1.1, h2.1]
  · rw [Set.disjoint_left]; intro i h1 h2; linarith [h1.1, h2.1]
  · rw [Set.disjoint_left]; intro i h1 h2; linarith [h1.2, h2.2]

/-- Strong stationarity at `w ∈ P.feasibleSet` (Scheel–Scholtes): there exist multipliers
`(lam, xi, mu1, mu2)` satisfying stationarity of the MPCC Lagrangian, orthant complementarity
`0 ≤ ξ ⊥ w₀ ≥ 0`, `μ₁ = 0` on `indexPosZero w`, `μ₂ = 0` on `indexZeroPos w`, and
`μ₁ ≥ 0, μ₂ ≥ 0` on `indexZeroZero w`. -/
def IsStronglyStationary [Fintype ι₀] [Fintype ιₚ] [Fintype ιEq]
    (P : VerticalMPCC ι₀ ιₚ ιEq) (w : VarSpace ι₀ ιₚ) : Prop :=
  P.IsFeasible w ∧
    ∃ (lam : ιEq → ℝ) (xi : ι₀ → ℝ) (mu1 mu2 : ιₚ → ℝ),
      fderiv ℝ P.obj w + (∑ i : ιEq, lam i • fderiv ℝ (P.eqCon i) w) -
          (∑ j : ι₀, xi j • coordCLM (.inl j)) -
          (∑ k : ιₚ, mu1 k • coordCLM (.inr (.inl k))) -
          (∑ k : ιₚ, mu2 k • coordCLM (.inr (.inr k))) = 0 ∧
        SCOPF.VecComplements xi (vecW0 w) ∧
        (∀ i ∈ indexPosZero w, mu1 i = 0) ∧
        (∀ i ∈ indexZeroPos w, mu2 i = 0) ∧
        (∀ i ∈ indexZeroZero w, 0 ≤ mu1 i ∧ 0 ≤ mu2 i)

/-- Definitional unfolding of `VerticalMPCC.IsStronglyStationary`. -/
theorem isStronglyStationary_def [Fintype ι₀] [Fintype ιₚ] [Fintype ιEq]
    (P : VerticalMPCC ι₀ ιₚ ιEq) (w : VarSpace ι₀ ιₚ) :
    P.IsStronglyStationary w =
      (P.IsFeasible w ∧
        ∃ (lam : ιEq → ℝ) (xi : ι₀ → ℝ) (mu1 mu2 : ιₚ → ℝ),
          fderiv ℝ P.obj w + (∑ i : ιEq, lam i • fderiv ℝ (P.eqCon i) w) -
              (∑ j : ι₀, xi j • coordCLM (.inl j)) -
              (∑ k : ιₚ, mu1 k • coordCLM (.inr (.inl k))) -
              (∑ k : ιₚ, mu2 k • coordCLM (.inr (.inr k))) = 0 ∧
            SCOPF.VecComplements xi (vecW0 w) ∧
            (∀ i ∈ indexPosZero w, mu1 i = 0) ∧
            (∀ i ∈ indexZeroPos w, mu2 i = 0) ∧
            (∀ i ∈ indexZeroZero w, 0 ≤ mu1 i ∧ 0 ≤ mu2 i)) := rfl

/-- `DifferentiableAt`-guarded characterization of `IsStronglyStationary` directly in terms of
`fderiv ℝ (fun v ↦ P.mpccLagrangian v lam xi mu1 mu2) w = 0`. -/
theorem isStronglyStationary_iff_fderiv_mpccLagrangian
    [Fintype ι₀] [Fintype ιₚ] [Fintype ιEq]
    (P : VerticalMPCC ι₀ ιₚ ιEq) {w : VarSpace ι₀ ιₚ}
    (hObj : DifferentiableAt ℝ P.obj w)
    (hEq : ∀ i, DifferentiableAt ℝ (P.eqCon i) w) :
    P.IsStronglyStationary w ↔
      P.IsFeasible w ∧
        ∃ (lam : ιEq → ℝ) (xi : ι₀ → ℝ) (mu1 mu2 : ιₚ → ℝ),
          fderiv ℝ (fun v ↦ P.mpccLagrangian v lam xi mu1 mu2) w = 0 ∧
            SCOPF.VecComplements xi (vecW0 w) ∧
            (∀ i ∈ indexPosZero w, mu1 i = 0) ∧
            (∀ i ∈ indexZeroPos w, mu2 i = 0) ∧
            (∀ i ∈ indexZeroZero w, 0 ≤ mu1 i ∧ 0 ≤ mu2 i) := by
  rw [isStronglyStationary_def]
  refine and_congr_right fun _ ↦ exists_congr fun lam ↦ exists_congr fun xi ↦
    exists_congr fun mu1 ↦ exists_congr fun mu2 ↦ ?_
  rw [P.fderiv_mpccLagrangian lam xi mu1 mu2 hObj hEq]

/-- Scheel–Scholtes relaxed nonlinear program `P.relaxedNLP wStar` at a feasible point `wStar`. -/
def relaxedNLP (P : VerticalMPCC ι₀ ιₚ ιEq) (wStar : VarSpace ι₀ ιₚ) :
    Optimization.NonlinearProgram (VarSpace ι₀ ιₚ) (RelaxedEqIdx ι₀ ιₚ ιEq wStar)
      (RelaxedIneqIdx ι₀ ιₚ wStar) where
  obj := P.obj
  eqCon
    | .orig i => P.eqCon i
    | .w1Zero k => fun w ↦ vecW1 w k.1
    | .w2Zero k => fun w ↦ vecW2 w k.1
  ineqCon
    | .w0Nonneg j => fun w ↦ vecW0 w j
    | .w1Nonneg k => fun w ↦ vecW1 w k.1
    | .w2Nonneg k => fun w ↦ vecW2 w k.1

@[simp, grind =] theorem relaxedNLP_obj (P : VerticalMPCC ι₀ ιₚ ιEq) (wStar : VarSpace ι₀ ιₚ) :
    (P.relaxedNLP wStar).obj = P.obj := rfl

@[simp, grind =] theorem relaxedNLP_eqCon_orig (P : VerticalMPCC ι₀ ιₚ ιEq)
    (wStar : VarSpace ι₀ ιₚ) (i : ιEq) :
    (P.relaxedNLP wStar).eqCon (.orig i) = P.eqCon i := rfl

@[simp, grind =] theorem relaxedNLP_eqCon_w1Zero (P : VerticalMPCC ι₀ ιₚ ιEq)
    (wStar : VarSpace ι₀ ιₚ) (k : {k : ιₚ // k ∈ indexZeroPos wStar}) :
    (P.relaxedNLP wStar).eqCon (.w1Zero k) = fun w ↦ vecW1 w k.1 := rfl

@[simp, grind =] theorem relaxedNLP_eqCon_w2Zero (P : VerticalMPCC ι₀ ιₚ ιEq)
    (wStar : VarSpace ι₀ ιₚ) (k : {k : ιₚ // k ∈ indexPosZero wStar}) :
    (P.relaxedNLP wStar).eqCon (.w2Zero k) = fun w ↦ vecW2 w k.1 := rfl

@[simp, grind =] theorem relaxedNLP_ineqCon_w0Nonneg (P : VerticalMPCC ι₀ ιₚ ιEq)
    (wStar : VarSpace ι₀ ιₚ) (j : ι₀) :
    (P.relaxedNLP wStar).ineqCon (.w0Nonneg j) = fun w ↦ vecW0 w j := rfl

@[simp, grind =] theorem relaxedNLP_ineqCon_w1Nonneg (P : VerticalMPCC ι₀ ιₚ ιEq)
    (wStar : VarSpace ι₀ ιₚ) (k : {k : ιₚ // k ∈ indexPosZero wStar ∪ indexZeroZero wStar}) :
    (P.relaxedNLP wStar).ineqCon (.w1Nonneg k) = fun w ↦ vecW1 w k.1 := rfl

@[simp, grind =] theorem relaxedNLP_ineqCon_w2Nonneg (P : VerticalMPCC ι₀ ιₚ ιEq)
    (wStar : VarSpace ι₀ ιₚ) (k : {k : ιₚ // k ∈ indexZeroPos wStar ∪ indexZeroZero wStar}) :
    (P.relaxedNLP wStar).ineqCon (.w2Nonneg k) = fun w ↦ vecW2 w k.1 := rfl

/-- MPCC-LICQ at `wStar`: LICQ holds for the Scheel–Scholtes relaxed nonlinear program
`P.relaxedNLP wStar` at `wStar`. -/
def HasMPCCLICQ [Fintype ι₀] [Fintype ιₚ] (P : VerticalMPCC ι₀ ιₚ ιEq)
    (wStar : VarSpace ι₀ ιₚ) : Prop :=
  (P.relaxedNLP wStar).HasLICQ wStar

/-- Definitional unfolding of `VerticalMPCC.HasMPCCLICQ`. -/
theorem hasMPCCLICQ_def [Fintype ι₀] [Fintype ιₚ] (P : VerticalMPCC ι₀ ιₚ ιEq)
    (wStar : VarSpace ι₀ ιₚ) :
    P.HasMPCCLICQ wStar = (P.relaxedNLP wStar).HasLICQ wStar := rfl

@[simp, grind =] theorem hasMPCCLICQ_iff [Fintype ι₀] [Fintype ιₚ]
    (P : VerticalMPCC ι₀ ιₚ ιEq) (wStar : VarSpace ι₀ ιₚ) :
    P.HasMPCCLICQ wStar ↔ (P.relaxedNLP wStar).HasLICQ wStar := Iff.rfl

/-- Any feasible point `wStar` of `P` is also feasible for `P.relaxedNLP wStar`. -/
theorem isFeasible_relaxedNLP (P : VerticalMPCC ι₀ ιₚ ιEq) {wStar : VarSpace ι₀ ιₚ}
    (hw : P.IsFeasible wStar) : (P.relaxedNLP wStar).IsFeasible wStar := by
  refine ⟨?_, ?_⟩
  · rintro (i | k | k)
    · exact hw.1 i
    · exact k.2.1
    · exact k.2.2
  · rintro (j | k | k)
    · exact hw.2.1 j
    · exact (hw.2.2 k.1).1
    · exact (hw.2.2 k.1).2.1

private lemma sum_relaxedEqIdx {M : Type*} [AddCommMonoid M] [Finite ιₚ] [Fintype ιEq]
    (wStar : VarSpace ι₀ ιₚ)
    [Fintype {k : ιₚ // k ∈ indexZeroPos wStar}]
    [Fintype {k : ιₚ // k ∈ indexPosZero wStar}]
    (f : RelaxedEqIdx ι₀ ιₚ ιEq wStar → M) :
    (∑ idx : RelaxedEqIdx ι₀ ιₚ ιEq wStar, f idx) =
      (∑ i : ιEq, f (.orig i)) +
      (∑ k : {k : ιₚ // k ∈ indexZeroPos wStar}, f (.w1Zero k)) +
      (∑ k : {k : ιₚ // k ∈ indexPosZero wStar}, f (.w2Zero k)) := by
  have he := Fintype.sum_equiv (relaxedEqIdxEquiv wStar) f
    (fun s ↦ f ((relaxedEqIdxEquiv wStar).symm s)) fun x ↦ by simp
  rw [he, Fintype.sum_sum_type, Fintype.sum_sum_type, add_assoc]
  rfl

private lemma sum_relaxedIneqIdx {M : Type*} [AddCommMonoid M] [Fintype ι₀] [Finite ιₚ]
    (wStar : VarSpace ι₀ ιₚ)
    [Fintype {k : ιₚ // k ∈ indexPosZero wStar ∪ indexZeroZero wStar}]
    [Fintype {k : ιₚ // k ∈ indexZeroPos wStar ∪ indexZeroZero wStar}]
    (f : RelaxedIneqIdx ι₀ ιₚ wStar → M) :
    (∑ idx : RelaxedIneqIdx ι₀ ιₚ wStar, f idx) =
      (∑ j : ι₀, f (.w0Nonneg j)) +
      (∑ k : {k : ιₚ // k ∈ indexPosZero wStar ∪ indexZeroZero wStar}, f (.w1Nonneg k)) +
      (∑ k : {k : ιₚ // k ∈ indexZeroPos wStar ∪ indexZeroZero wStar}, f (.w2Nonneg k)) := by
  have he := Fintype.sum_equiv (relaxedIneqIdxEquiv wStar) f
    (fun s ↦ f ((relaxedIneqIdxEquiv wStar).symm s)) fun x ↦ by simp
  rw [he, Fintype.sum_sum_type, Fintype.sum_sum_type, add_assoc]
  rfl

private lemma sum_subtype_eq_dite {M : Type*} [AddCommMonoid M] [Fintype ιₚ]
    (p : ιₚ → Prop) [DecidablePred p] [Fintype {k : ιₚ // p k}]
    (h : ∀ k, p k → M) :
    (∑ k : {k : ιₚ // p k}, h k.1 k.2) =
      ∑ k : ιₚ, if hk : p k then h k hk else 0 := by
  have hsub : (∑ k : {k : ιₚ // p k}, h k.1 k.2) =
      ∑ k ∈ Finset.univ.filter p, if hk : p k then h k hk else 0 :=
    Finset.sum_bij (fun k _ ↦ k.1)
      (fun k _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.2⟩)
      (fun _ _ _ _ h' ↦ Subtype.ext h')
      (fun b hb ↦ ⟨⟨b, (Finset.mem_filter.mp hb).2⟩, Finset.mem_univ _, rfl⟩)
      (fun k _ ↦ by simp [k.2])
  rw [hsub, Finset.sum_filter]
  refine Finset.sum_congr rfl fun k _ ↦ by split_ifs <;> rfl

private lemma split_w1_sum [Fintype ι₀] [Fintype ιₚ]
    (P : VerticalMPCC ι₀ ιₚ ιEq) {wStar : VarSpace ι₀ ιₚ}
    [Fintype {k : ιₚ // k ∈ indexZeroPos wStar}]
    [Fintype {k : ιₚ // k ∈ indexPosZero wStar ∪ indexZeroZero wStar}]
    (hw : P.IsFeasible wStar) (f : ιₚ → ℝ) :
    (∑ k : {k : ιₚ // k ∈ indexZeroPos wStar}, f k.1 • coordCLM (ι₀ := ι₀) (.inr (.inl k.1))) +
    (∑ k : {k : ιₚ // k ∈ indexPosZero wStar ∪ indexZeroZero wStar},
      f k.1 • coordCLM (ι₀ := ι₀) (.inr (.inl k.1))) =
    ∑ k : ιₚ, f k • coordCLM (ι₀ := ι₀) (.inr (.inl k)) := by
  classical
  have hpart := P.index_partition hw
  rw [sum_subtype_eq_dite (· ∈ indexZeroPos wStar)
        (fun k _ ↦ f k • coordCLM (ι₀ := ι₀) (.inr (.inl k))),
      sum_subtype_eq_dite (· ∈ indexPosZero wStar ∪ indexZeroZero wStar)
        (fun k _ ↦ f k • coordCLM (ι₀ := ι₀) (.inr (.inl k))),
      ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hk : k ∈ indexPosZero wStar ∪ indexZeroPos wStar ∪ indexZeroZero wStar := by
    rw [hpart.1]; trivial
  rcases hk with (h | h) | h
  · simp [h, Set.disjoint_left.mp hpart.2.1 h]
  · simp [h, Set.disjoint_right.mp hpart.2.1 h, Set.disjoint_left.mp hpart.2.2.2 h]
  · simp [h, Set.disjoint_right.mp hpart.2.2.2 h]

private lemma split_w2_sum [Fintype ι₀] [Fintype ιₚ]
    (P : VerticalMPCC ι₀ ιₚ ιEq) {wStar : VarSpace ι₀ ιₚ}
    [Fintype {k : ιₚ // k ∈ indexPosZero wStar}]
    [Fintype {k : ιₚ // k ∈ indexZeroPos wStar ∪ indexZeroZero wStar}]
    (hw : P.IsFeasible wStar) (f : ιₚ → ℝ) :
    (∑ k : {k : ιₚ // k ∈ indexPosZero wStar}, f k.1 • coordCLM (ι₀ := ι₀) (.inr (.inr k.1))) +
    (∑ k : {k : ιₚ // k ∈ indexZeroPos wStar ∪ indexZeroZero wStar},
      f k.1 • coordCLM (ι₀ := ι₀) (.inr (.inr k.1))) =
    ∑ k : ιₚ, f k • coordCLM (ι₀ := ι₀) (.inr (.inr k)) := by
  classical
  have hpart := P.index_partition hw
  rw [sum_subtype_eq_dite (· ∈ indexPosZero wStar)
        (fun k _ ↦ f k • coordCLM (ι₀ := ι₀) (.inr (.inr k))),
      sum_subtype_eq_dite (· ∈ indexZeroPos wStar ∪ indexZeroZero wStar)
        (fun k _ ↦ f k • coordCLM (ι₀ := ι₀) (.inr (.inr k))),
      ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hk : k ∈ indexPosZero wStar ∪ indexZeroPos wStar ∪ indexZeroZero wStar := by
    rw [hpart.1]; trivial
  rcases hk with (h | h) | h
  · simp [h, Set.disjoint_left.mp hpart.2.1 h, Set.disjoint_left.mp hpart.2.2.1 h]
  · simp [h, Set.disjoint_right.mp hpart.2.1 h]
  · simp [h, Set.disjoint_right.mp hpart.2.2.1 h]

private lemma fderiv_vecW0 [Fintype ι₀] [Fintype ιₚ] (wStar : VarSpace ι₀ ιₚ) (j : ι₀) :
    fderiv ℝ (fun w : VarSpace ι₀ ιₚ ↦ vecW0 w j) wStar = coordCLM (.inl j) :=
  (hasFDerivAt_coord (.inl j) wStar).fderiv

private lemma fderiv_vecW1 [Fintype ι₀] [Fintype ιₚ] (wStar : VarSpace ι₀ ιₚ) (k : ιₚ) :
    fderiv ℝ (fun w : VarSpace ι₀ ιₚ ↦ vecW1 w k) wStar = coordCLM (.inr (.inl k)) :=
  (hasFDerivAt_coord (.inr (.inl k)) wStar).fderiv

private lemma fderiv_vecW2 [Fintype ι₀] [Fintype ιₚ] (wStar : VarSpace ι₀ ιₚ) (k : ιₚ) :
    fderiv ℝ (fun w : VarSpace ι₀ ιₚ ↦ vecW2 w k) wStar = coordCLM (.inr (.inr k)) :=
  (hasFDerivAt_coord (.inr (.inr k)) wStar).fderiv

/-- Helper converting strong-stationarity multipliers into `relaxedNLP` KKT multipliers. -/
private theorem isKKTPoint_relaxedNLP_of_multipliers [Fintype ι₀] [Fintype ιₚ] [Fintype ιEq]
    (P : VerticalMPCC ι₀ ιₚ ιEq) {wStar : VarSpace ι₀ ιₚ} (hw : P.IsFeasible wStar)
    {lam : ιEq → ℝ} {xi : ι₀ → ℝ} {mu1 mu2 : ιₚ → ℝ}
    (hstat : fderiv ℝ P.obj wStar + (∑ i : ιEq, lam i • fderiv ℝ (P.eqCon i) wStar) -
          (∑ j : ι₀, xi j • coordCLM (.inl j)) -
          (∑ k : ιₚ, mu1 k • coordCLM (.inr (.inl k))) -
          (∑ k : ιₚ, mu2 k • coordCLM (.inr (.inr k))) = 0)
    (hxi : SCOPF.VecComplements xi (vecW0 wStar))
    (hmu1_p0 : ∀ i ∈ indexPosZero wStar, mu1 i = 0)
    (hmu2_0p : ∀ i ∈ indexZeroPos wStar, mu2 i = 0)
    (hmu_00 : ∀ i ∈ indexZeroZero wStar, 0 ≤ mu1 i ∧ 0 ≤ mu2 i) :
    (P.relaxedNLP wStar).IsKKTPoint wStar
      (fun idx ↦ match idx with | .orig i => -lam i | .w1Zero k => mu1 k.1 | .w2Zero k => mu2 k.1)
      (fun idx ↦ match idx with
        | .w0Nonneg j => xi j | .w1Nonneg k => mu1 k.1 | .w2Nonneg k => mu2 k.1) := by
  classical
  refine ⟨P.isFeasible_relaxedNLP hw, ?_, ?_, ?_⟩
  · rintro (j | ⟨k, hk⟩ | ⟨k, hk⟩)
    · exact (hxi j).1
    · rcases hk with hk | hk <;> [exact (hmu1_p0 k hk).ge; exact (hmu_00 k hk).1]
    · rcases hk with hk | hk <;> [exact (hmu2_0p k hk).ge; exact (hmu_00 k hk).2]
  · rintro (j | ⟨k, hk⟩ | ⟨k, hk⟩)
    · exact (hxi j).2.2
    · rcases hk with hk | hk
      · change mu1 k * vecW1 wStar k = 0; rw [hmu1_p0 k hk, zero_mul]
      · change mu1 k * vecW1 wStar k = 0; rw [hk.1, mul_zero]
    · rcases hk with hk | hk
      · change mu2 k * vecW2 wStar k = 0; rw [hmu2_0p k hk, zero_mul]
      · change mu2 k * vecW2 wStar k = 0; rw [hk.2, mul_zero]
  · rw [sum_relaxedEqIdx wStar, sum_relaxedIneqIdx wStar]
    simp only [relaxedNLP_obj, relaxedNLP_eqCon_orig, relaxedNLP_eqCon_w1Zero,
      relaxedNLP_eqCon_w2Zero, relaxedNLP_ineqCon_w0Nonneg, relaxedNLP_ineqCon_w1Nonneg,
      relaxedNLP_ineqCon_w2Nonneg, neg_smul, Finset.sum_neg_distrib,
      fderiv_vecW0 wStar, fderiv_vecW1 wStar, fderiv_vecW2 wStar]
    rw [← P.split_w1_sum hw mu1, ← P.split_w2_sum hw mu2] at hstat
    convert hstat using 1
    abel

/-- **Equivalence of strong stationarity and KKT stationarity of the relaxed NLP
(Scheel–Scholtes)**: for any feasible point `wStar` of `P`, `P.IsStronglyStationary wStar` holds
if and only if `wStar` is a KKT point of `P.relaxedNLP wStar`. -/
theorem isStronglyStationary_iff_exists_isKKTPoint_relaxedNLP
    [Fintype ι₀] [Fintype ιₚ] [Fintype ιEq]
    (P : VerticalMPCC ι₀ ιₚ ιEq) {wStar : VarSpace ι₀ ιₚ} (hw : P.IsFeasible wStar) :
    P.IsStronglyStationary wStar ↔
      ∃ (lam : RelaxedEqIdx ι₀ ιₚ ιEq wStar → ℝ)
        (mu : RelaxedIneqIdx ι₀ ιₚ wStar → ℝ),
        (P.relaxedNLP wStar).IsKKTPoint wStar lam mu := by
  classical
  have hpart := P.index_partition hw
  constructor
  · rintro ⟨_, lam, xi, mu1, mu2, hstat, hxi, hmu1_p0, hmu2_0p, hmu_00⟩
    exact ⟨_, _, P.isKKTPoint_relaxedNLP_of_multipliers hw hstat hxi hmu1_p0 hmu2_0p hmu_00⟩
  · rintro ⟨lamR, muR, _, hmu_nonneg, hmu_comp, hstat⟩
    let lam : ιEq → ℝ := fun i ↦ -lamR (.orig i)
    let xi : ι₀ → ℝ := fun j ↦ muR (.w0Nonneg j)
    let mu1 : ιₚ → ℝ := fun k ↦
      if h : k ∈ indexZeroPos wStar then lamR (.w1Zero ⟨k, h⟩)
      else if h' : k ∈ indexPosZero wStar ∪ indexZeroZero wStar then muR (.w1Nonneg ⟨k, h'⟩)
      else 0
    let mu2 : ιₚ → ℝ := fun k ↦
      if h : k ∈ indexPosZero wStar then lamR (.w2Zero ⟨k, h⟩)
      else if h' : k ∈ indexZeroPos wStar ∪ indexZeroZero wStar then muR (.w2Nonneg ⟨k, h'⟩)
      else 0
    refine ⟨hw, lam, xi, mu1, mu2, ?_, ?_, ?_, ?_, ?_⟩
    · have hmu1_0p : ∀ k : {k : ιₚ // k ∈ indexZeroPos wStar},
          mu1 k.1 = lamR (.w1Zero k) := fun ⟨k, hk⟩ ↦ by simp only [mu1, hk, ↓reduceDIte]
      have hmu1_rest : ∀ k : {k : ιₚ // k ∈ indexPosZero wStar ∪ indexZeroZero wStar},
          mu1 k.1 = muR (.w1Nonneg k) := fun ⟨k, hk⟩ ↦ by
        have hnot : k ∉ indexZeroPos wStar :=
          hk.elim (fun h ↦ Set.disjoint_left.mp hpart.2.1 h)
            (fun h ↦ Set.disjoint_right.mp hpart.2.2.2 h)
        simp only [mu1, hnot, ↓reduceDIte, hk]
      have hmu2_p0 : ∀ k : {k : ιₚ // k ∈ indexPosZero wStar},
          mu2 k.1 = lamR (.w2Zero k) := fun ⟨k, hk⟩ ↦ by simp only [mu2, hk, ↓reduceDIte]
      have hmu2_rest : ∀ k : {k : ιₚ // k ∈ indexZeroPos wStar ∪ indexZeroZero wStar},
          mu2 k.1 = muR (.w2Nonneg k) := fun ⟨k, hk⟩ ↦ by
        have hnot : k ∉ indexPosZero wStar :=
          hk.elim (fun h ↦ Set.disjoint_right.mp hpart.2.1 h)
            (fun h ↦ Set.disjoint_right.mp hpart.2.2.1 h)
        simp only [mu2, hnot, ↓reduceDIte, hk]
      rw [sum_relaxedEqIdx wStar, sum_relaxedIneqIdx wStar] at hstat
      simp only [relaxedNLP_obj, relaxedNLP_eqCon_orig, relaxedNLP_eqCon_w1Zero,
        relaxedNLP_eqCon_w2Zero, relaxedNLP_ineqCon_w0Nonneg, relaxedNLP_ineqCon_w1Nonneg,
        relaxedNLP_ineqCon_w2Nonneg,
        fderiv_vecW0 wStar, fderiv_vecW1 wStar, fderiv_vecW2 wStar] at hstat
      rw [← P.split_w1_sum hw mu1, ← P.split_w2_sum hw mu2]
      simp_rw [hmu1_0p, hmu1_rest, hmu2_p0, hmu2_rest, lam, xi, neg_smul, Finset.sum_neg_distrib]
      convert hstat using 1
      abel
    · intro j
      exact ⟨hmu_nonneg (.w0Nonneg j), hw.2.1 j, hmu_comp (.w0Nonneg j)⟩
    · intro k hk
      have hnot : k ∉ indexZeroPos wStar := Set.disjoint_left.mp hpart.2.1 hk
      have hun : k ∈ indexPosZero wStar ∪ indexZeroZero wStar := Or.inl hk
      simp only [mu1, hnot, ↓reduceDIte, hun]
      exact (mul_eq_zero.mp (hmu_comp (.w1Nonneg ⟨k, hun⟩))).resolve_right hk.1.ne'
    · intro k hk
      have hnot : k ∉ indexPosZero wStar := Set.disjoint_right.mp hpart.2.1 hk
      have hun : k ∈ indexZeroPos wStar ∪ indexZeroZero wStar := Or.inl hk
      simp only [mu2, hnot, ↓reduceDIte, hun]
      exact (mul_eq_zero.mp (hmu_comp (.w2Nonneg ⟨k, hun⟩))).resolve_right hk.2.ne'
    · intro k hk
      simp only [mu1, mu2, Set.disjoint_right.mp hpart.2.2.2 hk,
        Set.disjoint_right.mp hpart.2.2.1 hk, ↓reduceDIte,
        show k ∈ indexPosZero wStar ∪ indexZeroZero wStar from Or.inr hk,
        show k ∈ indexZeroPos wStar ∪ indexZeroZero wStar from Or.inr hk]
      exact ⟨hmu_nonneg (.w1Nonneg ⟨k, Or.inr hk⟩), hmu_nonneg (.w2Nonneg ⟨k, Or.inr hk⟩)⟩

/-- **Multiplier uniqueness under `HasMPCCLICQ` (Scheel–Scholtes)**: if `P.HasMPCCLICQ wStar`
holds at `wStar ∈ P.feasibleSet`, then any two tuples of strong-stationarity multipliers
`(lam, xi, mu1, mu2)` and `(lam', xi', mu1', mu2')` coincide. -/
theorem unique_multipliers_of_hasMPCCLICQ [Fintype ι₀] [Fintype ιₚ] [Fintype ιEq]
    (P : VerticalMPCC ι₀ ιₚ ιEq) {wStar : VarSpace ι₀ ιₚ}
    (hw : P.IsFeasible wStar) (hlicq : P.HasMPCCLICQ wStar)
    {lam lam' : ιEq → ℝ} {xi xi' : ι₀ → ℝ} {mu1 mu1' mu2 mu2' : ιₚ → ℝ}
    (h1 : fderiv ℝ P.obj wStar + (∑ i : ιEq, lam i • fderiv ℝ (P.eqCon i) wStar) -
          (∑ j : ι₀, xi j • coordCLM (.inl j)) -
          (∑ k : ιₚ, mu1 k • coordCLM (.inr (.inl k))) -
          (∑ k : ιₚ, mu2 k • coordCLM (.inr (.inr k))) = 0 ∧
        SCOPF.VecComplements xi (vecW0 wStar) ∧
        (∀ i ∈ indexPosZero wStar, mu1 i = 0) ∧
        (∀ i ∈ indexZeroPos wStar, mu2 i = 0) ∧
        (∀ i ∈ indexZeroZero wStar, 0 ≤ mu1 i ∧ 0 ≤ mu2 i))
    (h2 : fderiv ℝ P.obj wStar + (∑ i : ιEq, lam' i • fderiv ℝ (P.eqCon i) wStar) -
          (∑ j : ι₀, xi' j • coordCLM (.inl j)) -
          (∑ k : ιₚ, mu1' k • coordCLM (.inr (.inl k))) -
          (∑ k : ιₚ, mu2' k • coordCLM (.inr (.inr k))) = 0 ∧
        SCOPF.VecComplements xi' (vecW0 wStar) ∧
        (∀ i ∈ indexPosZero wStar, mu1' i = 0) ∧
        (∀ i ∈ indexZeroPos wStar, mu2' i = 0) ∧
        (∀ i ∈ indexZeroZero wStar, 0 ≤ mu1' i ∧ 0 ≤ mu2' i)) :
    lam = lam' ∧ xi = xi' ∧ mu1 = mu1' ∧ mu2 = mu2' := by
  have hk1 := P.isKKTPoint_relaxedNLP_of_multipliers hw h1.1 h1.2.1 h1.2.2.1 h1.2.2.2.1 h1.2.2.2.2
  have hk2 := P.isKKTPoint_relaxedNLP_of_multipliers hw h2.1 h2.2.1 h2.2.2.1 h2.2.2.2.1 h2.2.2.2.2
  have hlicq' : (P.relaxedNLP wStar).HasLICQ wStar := hlicq
  obtain ⟨heq_lam, heq_mu⟩ := hk1.unique_multipliers_of_hasLICQ hlicq' hk2
  have hpart := P.index_partition hw
  refine ⟨funext fun i ↦ ?_, funext fun j ↦ congr_fun heq_mu (.w0Nonneg j),
    funext fun k ↦ ?_, funext fun k ↦ ?_⟩
  · have hi := congr_fun heq_lam (.orig i); dsimp only at hi; linarith
  · have hk : k ∈ indexPosZero wStar ∪ indexZeroPos wStar ∪ indexZeroZero wStar := by
      rw [hpart.1]; trivial
    rcases hk with (h | h) | h <;>
      [exact congr_fun heq_mu (.w1Nonneg ⟨k, Or.inl h⟩);
       exact congr_fun heq_lam (.w1Zero ⟨k, h⟩);
       exact congr_fun heq_mu (.w1Nonneg ⟨k, Or.inr h⟩)]
  · have hk : k ∈ indexPosZero wStar ∪ indexZeroPos wStar ∪ indexZeroZero wStar := by
      rw [hpart.1]; trivial
    rcases hk with (h | h) | h <;>
      [exact congr_fun heq_lam (.w2Zero ⟨k, h⟩);
       exact congr_fun heq_mu (.w2Nonneg ⟨k, Or.inl h⟩);
       exact congr_fun heq_mu (.w2Nonneg ⟨k, Or.inr h⟩)]

/-- **First-order strong-stationarity necessity under `HasMPCCLICQ` (Scheel–Scholtes)**:
if `wStar ∈ P.feasibleSet` is a local minimizer of `P.obj` on `P.feasibleSet`, `P.obj` is
differentiable at `wStar`, each equality constraint `P.eqCon i` is strictly differentiable at
`wStar`, and `P.HasMPCCLICQ wStar` holds, then `P.IsStronglyStationary wStar`. -/
theorem isStronglyStationary_of_isLocalMinOn_hasMPCCLICQ
    [Fintype ι₀] [Fintype ιₚ] [Fintype ιEq]
    (P : VerticalMPCC ι₀ ιₚ ιEq) {wStar : VarSpace ι₀ ιₚ}
    (hw : P.IsFeasible wStar) (hmin : IsLocalMinOn P.obj P.feasibleSet wStar)
    (hObj : DifferentiableAt ℝ P.obj wStar)
    (hEq : ∀ i, HasStrictFDerivAt (P.eqCon i) (fderiv ℝ (P.eqCon i) wStar) wStar)
    (hlicq : P.HasMPCCLICQ wStar) : P.IsStronglyStationary wStar := by
  classical
  have hlicq' : (P.relaxedNLP wStar).HasLICQ wStar := hlicq
  have hpart := P.index_partition hw
  have hcov : ∀ k : ιₚ, k ∈ indexPosZero wStar ∨ k ∈ indexZeroPos wStar ∨
      k ∈ indexZeroZero wStar := fun k ↦ by
    have hk : k ∈ indexPosZero wStar ∪ indexZeroPos wStar ∪ indexZeroZero wStar := by
      rw [hpart.1]; trivial
    rcases hk with (h | h) | h <;>
      [exact Or.inl h; exact Or.inr (Or.inl h); exact Or.inr (Or.inr h)]
  let B1Eq := ιEq ⊕ {k : ιₚ // k ∈ indexZeroPos wStar ∪ indexZeroZero wStar} ⊕
    {k : ιₚ // k ∈ indexPosZero wStar}
  let B1Ineq := ι₀ ⊕ {k : ιₚ // k ∈ indexPosZero wStar} ⊕
    {k : ιₚ // k ∈ indexZeroPos wStar ∪ indexZeroZero wStar}
  let P1 : Optimization.NonlinearProgram (VarSpace ι₀ ιₚ) B1Eq B1Ineq :=
    { obj := P.obj
      eqCon := fun | .inl i => P.eqCon i | .inr (.inl k) => fun w ↦ vecW1 w k.1
                   | .inr (.inr k) => fun w ↦ vecW2 w k.1
      ineqCon := fun | .inl j => fun w ↦ vecW0 w j | .inr (.inl k) => fun w ↦ vecW1 w k.1
                     | .inr (.inr k) => fun w ↦ vecW2 w k.1 }
  have hP1_sub : P1.feasibleSet ⊆ P.feasibleSet := fun w hw1 ↦ by
    refine ⟨fun i ↦ hw1.1 (.inl i), fun j ↦ hw1.2 (.inl j), fun k ↦ ?_⟩
    rcases hcov k with hk | hk | hk
    · have hz : vecW2 w k = 0 := hw1.1 (.inr (.inr ⟨k, hk⟩))
      exact ⟨hw1.2 (.inr (.inl ⟨k, hk⟩)), hz.ge, by rw [hz, mul_zero]⟩
    · have hz : vecW1 w k = 0 := hw1.1 (.inr (.inl ⟨k, Or.inl hk⟩))
      exact ⟨hz.ge, hw1.2 (.inr (.inr ⟨k, Or.inl hk⟩)), by rw [hz, zero_mul]⟩
    · have hz : vecW1 w k = 0 := hw1.1 (.inr (.inl ⟨k, Or.inr hk⟩))
      exact ⟨hz.ge, hw1.2 (.inr (.inr ⟨k, Or.inr hk⟩)), by rw [hz, zero_mul]⟩
  have hwP1 : P1.IsFeasible wStar :=
    ⟨by rintro (i | ⟨k, hk | hk⟩ | k); exacts [hw.1 i, hk.1, hk.1, k.2.2],
     by rintro (j | k | k); exacts [hw.2.1 j, (hw.2.2 k.1).1, (hw.2.2 k.1).2.1]⟩
  have hsplit_B1 : ∀ (m : B1Eq → ℝ) (l : B1Ineq → ℝ),
      (∑ k : {k : ιₚ // k ∈ indexZeroPos wStar},
          m (.inr (.inl ⟨k.1, (Or.inl k.2 : k.1 ∈ indexZeroPos wStar ∪ indexZeroZero wStar)⟩)) •
            coordCLM (ι₀ := ι₀) (.inr (.inl k.1))) +
        (∑ k : {k : ιₚ // k ∈ indexPosZero wStar ∪ indexZeroZero wStar},
          (if hp0 : k.1 ∈ indexPosZero wStar then l (.inr (.inl ⟨k.1, hp0⟩))
           else m (.inr (.inl ⟨k.1, (Or.inr (k.2.resolve_left hp0) :
             k.1 ∈ indexZeroPos wStar ∪ indexZeroZero wStar)⟩))) •
            coordCLM (ι₀ := ι₀) (.inr (.inl k.1))) =
      (∑ k : {k : ιₚ // k ∈ indexZeroPos wStar ∪ indexZeroZero wStar},
          m (.inr (.inl k)) • coordCLM (ι₀ := ι₀) (.inr (.inl k.1))) +
        (∑ k : {k : ιₚ // k ∈ indexPosZero wStar},
          l (.inr (.inl k)) • coordCLM (ι₀ := ι₀) (.inr (.inl k.1))) := fun m l ↦ by
    rw [sum_subtype_eq_dite (· ∈ indexZeroPos wStar)
          (fun k hk ↦ m (.inr (.inl ⟨k, Or.inl hk⟩)) • coordCLM (ι₀ := ι₀) (.inr (.inl k))),
        sum_subtype_eq_dite (· ∈ indexPosZero wStar ∪ indexZeroZero wStar)
          (fun k hk ↦ (if hp0 : k ∈ indexPosZero wStar then l (.inr (.inl ⟨k, hp0⟩))
            else m (.inr (.inl ⟨k, Or.inr (hk.resolve_left hp0)⟩))) •
              coordCLM (ι₀ := ι₀) (.inr (.inl k))),
        sum_subtype_eq_dite (· ∈ indexZeroPos wStar ∪ indexZeroZero wStar)
          (fun k hk ↦ m (.inr (.inl ⟨k, hk⟩)) • coordCLM (ι₀ := ι₀) (.inr (.inl k))),
        sum_subtype_eq_dite (· ∈ indexPosZero wStar)
          (fun k hk ↦ l (.inr (.inl ⟨k, hk⟩)) • coordCLM (ι₀ := ι₀) (.inr (.inl k))),
        ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rcases hcov k with hk | hk | hk
    · simp [hk, Set.disjoint_left.mp hpart.2.1 hk, Set.disjoint_left.mp hpart.2.2.1 hk]
    · simp [hk, Set.disjoint_right.mp hpart.2.1 hk, Set.disjoint_left.mp hpart.2.2.2 hk]
    · simp [hk, Set.disjoint_right.mp hpart.2.2.1 hk, Set.disjoint_right.mp hpart.2.2.2 hk]
  have hlicq1 : P1.HasLICQ wStar := by
    rw [P1.hasLICQ_iff_forall_sum_eq_zero]
    intro muB lamB hinactB hsumB
    let eqR : RelaxedEqIdx ι₀ ιₚ ιEq wStar → ℝ
      | .orig i => muB (.inl i) | .w1Zero ⟨k, hk⟩ => muB (.inr (.inl ⟨k, Or.inl hk⟩))
      | .w2Zero k => muB (.inr (.inr k))
    let inR : RelaxedIneqIdx ι₀ ιₚ wStar → ℝ
      | .w0Nonneg j => lamB (.inl j)
      | .w1Nonneg ⟨k, hk⟩ =>
          if hp0 : k ∈ indexPosZero wStar then lamB (.inr (.inl ⟨k, hp0⟩))
          else muB (.inr (.inl ⟨k, Or.inr (hk.resolve_left hp0)⟩))
      | .w2Nonneg k => lamB (.inr (.inr k))
    have hinactR : ∀ j, j ∉ (P.relaxedNLP wStar).activeSet wStar → inR j = 0 := by
      rintro (j | ⟨k, hk | hk⟩ | k) hj
      · exact hinactB (.inl j) hj
      · simp only [inR, hk, ↓reduceDIte]; exact hinactB (.inr (.inl ⟨k, hk⟩)) hj
      · exact absurd hk.1 hj
      · exact hinactB (.inr (.inr k)) hj
    have hsumR :
        (∑ i, eqR i • fderiv ℝ ((P.relaxedNLP wStar).eqCon i) wStar) +
          (∑ j, inR j • fderiv ℝ ((P.relaxedNLP wStar).ineqCon j) wStar) = 0 := by
      rw [sum_relaxedEqIdx wStar, sum_relaxedIneqIdx wStar]
      rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type]
        at hsumB
      dsimp only [P1] at hsumB
      simp_rw [fderiv_vecW0 wStar, fderiv_vecW1 wStar, fderiv_vecW2 wStar] at hsumB
      simp only [eqR, inR, relaxedNLP_eqCon_orig, relaxedNLP_eqCon_w1Zero,
        relaxedNLP_eqCon_w2Zero, relaxedNLP_ineqCon_w0Nonneg, relaxedNLP_ineqCon_w1Nonneg,
        relaxedNLP_ineqCon_w2Nonneg, fderiv_vecW0 wStar, fderiv_vecW1 wStar, fderiv_vecW2 wStar]
      have hw1_eq := hsplit_B1 muB lamB
      ext d
      have hd1 := DFunLike.congr_fun hw1_eq d
      have hd2 := DFunLike.congr_fun hsumB d
      simp only [add_apply, zero_apply] at hd1 hd2 ⊢
      linarith
    obtain ⟨heq0, hin0⟩ := ((P.relaxedNLP wStar).hasLICQ_iff_forall_sum_eq_zero wStar).mp hlicq'
      eqR inR hinactR hsumR
    refine ⟨funext fun idx ↦ ?_, funext fun idx ↦ ?_⟩
    · rcases idx with i | ⟨k, hk | hk⟩ | k
      · exact congr_fun heq0 (.orig i)
      · exact congr_fun heq0 (.w1Zero ⟨k, hk⟩)
      · simpa [inR, Set.disjoint_right.mp hpart.2.2.1 hk] using
          congr_fun hin0 (.w1Nonneg ⟨k, Or.inr hk⟩)
      · exact congr_fun heq0 (.w2Zero k)
    · rcases idx with j | ⟨k, hk⟩ | k
      · exact congr_fun hin0 (.w0Nonneg j)
      · simpa [inR, hk] using congr_fun hin0 (.w1Nonneg ⟨k, Or.inl hk⟩)
      · exact congr_fun hin0 (.w2Nonneg k)
  let B2Eq := ιEq ⊕ {k : ιₚ // k ∈ indexZeroPos wStar} ⊕
    {k : ιₚ // k ∈ indexPosZero wStar ∪ indexZeroZero wStar}
  let B2Ineq := ι₀ ⊕ {k : ιₚ // k ∈ indexPosZero wStar ∪ indexZeroZero wStar} ⊕
    {k : ιₚ // k ∈ indexZeroPos wStar}
  let P2 : Optimization.NonlinearProgram (VarSpace ι₀ ιₚ) B2Eq B2Ineq :=
    { obj := P.obj
      eqCon := fun | .inl i => P.eqCon i | .inr (.inl k) => fun w ↦ vecW1 w k.1
                   | .inr (.inr k) => fun w ↦ vecW2 w k.1
      ineqCon := fun | .inl j => fun w ↦ vecW0 w j | .inr (.inl k) => fun w ↦ vecW1 w k.1
                     | .inr (.inr k) => fun w ↦ vecW2 w k.1 }
  have hP2_sub : P2.feasibleSet ⊆ P.feasibleSet := fun w hw2 ↦ by
    refine ⟨fun i ↦ hw2.1 (.inl i), fun j ↦ hw2.2 (.inl j), fun k ↦ ?_⟩
    rcases hcov k with hk | hk | hk
    · have hz : vecW2 w k = 0 := hw2.1 (.inr (.inr ⟨k, Or.inl hk⟩))
      exact ⟨hw2.2 (.inr (.inl ⟨k, Or.inl hk⟩)), hz.ge, by rw [hz, mul_zero]⟩
    · have hz : vecW1 w k = 0 := hw2.1 (.inr (.inl ⟨k, hk⟩))
      exact ⟨hz.ge, hw2.2 (.inr (.inr ⟨k, hk⟩)), by rw [hz, zero_mul]⟩
    · have hz : vecW2 w k = 0 := hw2.1 (.inr (.inr ⟨k, Or.inr hk⟩))
      exact ⟨hw2.2 (.inr (.inl ⟨k, Or.inr hk⟩)), hz.ge, by rw [hz, mul_zero]⟩
  have hwP2 : P2.IsFeasible wStar :=
    ⟨by rintro (i | k | ⟨k, hk | hk⟩); exacts [hw.1 i, k.2.1, hk.2, hk.2],
     by rintro (j | k | k); exacts [hw.2.1 j, (hw.2.2 k.1).1, (hw.2.2 k.1).2.1]⟩
  have hsplit_B2 : ∀ (m : B2Eq → ℝ) (l : B2Ineq → ℝ),
      (∑ k : {k : ιₚ // k ∈ indexPosZero wStar},
          m (.inr (.inr ⟨k.1, (Or.inl k.2 : k.1 ∈ indexPosZero wStar ∪ indexZeroZero wStar)⟩)) •
            coordCLM (ι₀ := ι₀) (.inr (.inr k.1))) +
        (∑ k : {k : ιₚ // k ∈ indexZeroPos wStar ∪ indexZeroZero wStar},
          (if h0p : k.1 ∈ indexZeroPos wStar then l (.inr (.inr ⟨k.1, h0p⟩))
           else m (.inr (.inr ⟨k.1, (Or.inr (k.2.resolve_left h0p) :
             k.1 ∈ indexPosZero wStar ∪ indexZeroZero wStar)⟩))) •
            coordCLM (ι₀ := ι₀) (.inr (.inr k.1))) =
      (∑ k : {k : ιₚ // k ∈ indexPosZero wStar ∪ indexZeroZero wStar},
          m (.inr (.inr k)) • coordCLM (ι₀ := ι₀) (.inr (.inr k.1))) +
        (∑ k : {k : ιₚ // k ∈ indexZeroPos wStar},
          l (.inr (.inr k)) • coordCLM (ι₀ := ι₀) (.inr (.inr k.1))) := fun m l ↦ by
    rw [sum_subtype_eq_dite (· ∈ indexPosZero wStar)
          (fun k hk ↦ m (.inr (.inr ⟨k, Or.inl hk⟩)) • coordCLM (ι₀ := ι₀) (.inr (.inr k))),
        sum_subtype_eq_dite (· ∈ indexZeroPos wStar ∪ indexZeroZero wStar)
          (fun k hk ↦ (if h0p : k ∈ indexZeroPos wStar then l (.inr (.inr ⟨k, h0p⟩))
            else m (.inr (.inr ⟨k, Or.inr (hk.resolve_left h0p)⟩))) •
              coordCLM (ι₀ := ι₀) (.inr (.inr k))),
        sum_subtype_eq_dite (· ∈ indexPosZero wStar ∪ indexZeroZero wStar)
          (fun k hk ↦ m (.inr (.inr ⟨k, hk⟩)) • coordCLM (ι₀ := ι₀) (.inr (.inr k))),
        sum_subtype_eq_dite (· ∈ indexZeroPos wStar)
          (fun k hk ↦ l (.inr (.inr ⟨k, hk⟩)) • coordCLM (ι₀ := ι₀) (.inr (.inr k))),
        ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rcases hcov k with hk | hk | hk
    · simp [hk, Set.disjoint_left.mp hpart.2.1 hk, Set.disjoint_left.mp hpart.2.2.1 hk]
    · simp [hk, Set.disjoint_right.mp hpart.2.1 hk, Set.disjoint_left.mp hpart.2.2.2 hk]
    · simp [hk, Set.disjoint_right.mp hpart.2.2.1 hk, Set.disjoint_right.mp hpart.2.2.2 hk]
  have hlicq2 : P2.HasLICQ wStar := by
    rw [P2.hasLICQ_iff_forall_sum_eq_zero]
    intro muB lamB hinactB hsumB
    let eqR : RelaxedEqIdx ι₀ ιₚ ιEq wStar → ℝ
      | .orig i => muB (.inl i) | .w1Zero k => muB (.inr (.inl k))
      | .w2Zero ⟨k, hk⟩ => muB (.inr (.inr ⟨k, Or.inl hk⟩))
    let inR : RelaxedIneqIdx ι₀ ιₚ wStar → ℝ
      | .w0Nonneg j => lamB (.inl j) | .w1Nonneg k => lamB (.inr (.inl k))
      | .w2Nonneg ⟨k, hk⟩ =>
          if h0p : k ∈ indexZeroPos wStar then lamB (.inr (.inr ⟨k, h0p⟩))
          else muB (.inr (.inr ⟨k, Or.inr (hk.resolve_left h0p)⟩))
    have hinactR : ∀ j, j ∉ (P.relaxedNLP wStar).activeSet wStar → inR j = 0 := by
      rintro (j | k | ⟨k, hk | hk⟩) hj
      · exact hinactB (.inl j) hj
      · exact hinactB (.inr (.inl k)) hj
      · simp only [inR, hk, ↓reduceDIte]; exact hinactB (.inr (.inr ⟨k, hk⟩)) hj
      · exact absurd hk.2 hj
    have hsumR :
        (∑ i, eqR i • fderiv ℝ ((P.relaxedNLP wStar).eqCon i) wStar) +
          (∑ j, inR j • fderiv ℝ ((P.relaxedNLP wStar).ineqCon j) wStar) = 0 := by
      rw [sum_relaxedEqIdx wStar, sum_relaxedIneqIdx wStar]
      rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type]
        at hsumB
      dsimp only [P2] at hsumB
      simp_rw [fderiv_vecW0 wStar, fderiv_vecW1 wStar, fderiv_vecW2 wStar] at hsumB
      simp only [eqR, inR, relaxedNLP_eqCon_orig, relaxedNLP_eqCon_w1Zero,
        relaxedNLP_eqCon_w2Zero, relaxedNLP_ineqCon_w0Nonneg, relaxedNLP_ineqCon_w1Nonneg,
        relaxedNLP_ineqCon_w2Nonneg, fderiv_vecW0 wStar, fderiv_vecW1 wStar, fderiv_vecW2 wStar]
      have hw2_eq := hsplit_B2 muB lamB
      ext d
      have hd1 := DFunLike.congr_fun hw2_eq d
      have hd2 := DFunLike.congr_fun hsumB d
      simp only [add_apply, zero_apply] at hd1 hd2 ⊢
      linarith
    obtain ⟨heq0, hin0⟩ := ((P.relaxedNLP wStar).hasLICQ_iff_forall_sum_eq_zero wStar).mp hlicq'
      eqR inR hinactR hsumR
    refine ⟨funext fun idx ↦ ?_, funext fun idx ↦ ?_⟩
    · rcases idx with i | k | ⟨k, hk | hk⟩
      · exact congr_fun heq0 (.orig i)
      · exact congr_fun heq0 (.w1Zero k)
      · exact congr_fun heq0 (.w2Zero ⟨k, hk⟩)
      · simpa [inR, Set.disjoint_right.mp hpart.2.2.2 hk] using
          congr_fun hin0 (.w2Nonneg ⟨k, Or.inr hk⟩)
    · rcases idx with j | k | ⟨k, hk⟩
      · exact congr_fun hin0 (.w0Nonneg j)
      · exact congr_fun hin0 (.w1Nonneg k)
      · simpa [inR, hk] using congr_fun hin0 (.w2Nonneg ⟨k, Or.inl hk⟩)
  have hcoord_strict : ∀ idx : VarIdx ι₀ ιₚ,
      HasStrictFDerivAt (fun w : VarSpace ι₀ ιₚ ↦ w idx)
        (fderiv ℝ (fun w : VarSpace ι₀ ιₚ ↦ w idx) wStar) wStar := fun idx ↦ by
    rw [(hasFDerivAt_coord idx wStar).fderiv]; exact hasStrictFDerivAt_coord idx wStar
  obtain ⟨muB1, lamB1, hkkt1⟩ := P1.exists_isKKTPoint_of_isLocalMinOn_hasLICQ hwP1
    (hmin.mono hP1_sub) hObj
    (by rintro (i | k | k); exacts [hEq i, hcoord_strict (.inr (.inl k.1)),
      hcoord_strict (.inr (.inr k.1))])
    (by rintro (j | k | k); exacts [hcoord_strict (.inl j), hcoord_strict (.inr (.inl k.1)),
      hcoord_strict (.inr (.inr k.1))])
    hlicq1
  obtain ⟨muB2, lamB2, hkkt2⟩ := P2.exists_isKKTPoint_of_isLocalMinOn_hasLICQ hwP2
    (hmin.mono hP2_sub) hObj
    (by rintro (i | k | k); exacts [hEq i, hcoord_strict (.inr (.inl k.1)),
      hcoord_strict (.inr (.inr k.1))])
    (by rintro (j | k | k); exacts [hcoord_strict (.inl j), hcoord_strict (.inr (.inl k.1)),
      hcoord_strict (.inr (.inr k.1))])
    hlicq2
  let eqR1 : RelaxedEqIdx ι₀ ιₚ ιEq wStar → ℝ
    | .orig i => muB1 (.inl i) | .w1Zero ⟨k, hk⟩ => muB1 (.inr (.inl ⟨k, Or.inl hk⟩))
    | .w2Zero k => muB1 (.inr (.inr k))
  let inR1 : RelaxedIneqIdx ι₀ ιₚ wStar → ℝ
    | .w0Nonneg j => lamB1 (.inl j)
    | .w1Nonneg ⟨k, hk⟩ =>
        if hp0 : k ∈ indexPosZero wStar then lamB1 (.inr (.inl ⟨k, hp0⟩))
        else muB1 (.inr (.inl ⟨k, Or.inr (hk.resolve_left hp0)⟩))
    | .w2Nonneg k => lamB1 (.inr (.inr k))
  let eqR2 : RelaxedEqIdx ι₀ ιₚ ιEq wStar → ℝ
    | .orig i => muB2 (.inl i) | .w1Zero k => muB2 (.inr (.inl k))
    | .w2Zero ⟨k, hk⟩ => muB2 (.inr (.inr ⟨k, Or.inl hk⟩))
  let inR2 : RelaxedIneqIdx ι₀ ιₚ wStar → ℝ
    | .w0Nonneg j => lamB2 (.inl j) | .w1Nonneg k => lamB2 (.inr (.inl k))
    | .w2Nonneg ⟨k, hk⟩ =>
        if h0p : k ∈ indexZeroPos wStar then lamB2 (.inr (.inr ⟨k, h0p⟩))
        else muB2 (.inr (.inr ⟨k, Or.inr (hk.resolve_left h0p)⟩))
  have hstatR1 :
      fderiv ℝ (P.relaxedNLP wStar).obj wStar -
          (∑ i, eqR1 i • fderiv ℝ ((P.relaxedNLP wStar).eqCon i) wStar) -
          (∑ j, inR1 j • fderiv ℝ ((P.relaxedNLP wStar).ineqCon j) wStar) = 0 := by
    have hs1 := hkkt1.stationarity
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type]
      at hs1
    dsimp only [P1] at hs1
    simp_rw [fderiv_vecW0 wStar, fderiv_vecW1 wStar, fderiv_vecW2 wStar] at hs1
    rw [sum_relaxedEqIdx wStar, sum_relaxedIneqIdx wStar]
    simp only [eqR1, inR1, relaxedNLP_obj, relaxedNLP_eqCon_orig, relaxedNLP_eqCon_w1Zero,
      relaxedNLP_eqCon_w2Zero, relaxedNLP_ineqCon_w0Nonneg, relaxedNLP_ineqCon_w1Nonneg,
      relaxedNLP_ineqCon_w2Nonneg, fderiv_vecW0 wStar, fderiv_vecW1 wStar, fderiv_vecW2 wStar]
    have hw1_eq := hsplit_B1 muB1 lamB1
    ext d
    have hd1 := DFunLike.congr_fun hw1_eq d
    have hd2 := DFunLike.congr_fun hs1 d
    simp only [add_apply, sub_apply, zero_apply] at hd1 hd2 ⊢
    linarith
  have hstatR2 :
      fderiv ℝ (P.relaxedNLP wStar).obj wStar -
          (∑ i, eqR2 i • fderiv ℝ ((P.relaxedNLP wStar).eqCon i) wStar) -
          (∑ j, inR2 j • fderiv ℝ ((P.relaxedNLP wStar).ineqCon j) wStar) = 0 := by
    have hs2 := hkkt2.stationarity
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type]
      at hs2
    dsimp only [P2] at hs2
    simp_rw [fderiv_vecW0 wStar, fderiv_vecW1 wStar, fderiv_vecW2 wStar] at hs2
    rw [sum_relaxedEqIdx wStar, sum_relaxedIneqIdx wStar]
    simp only [eqR2, inR2, relaxedNLP_obj, relaxedNLP_eqCon_orig, relaxedNLP_eqCon_w1Zero,
      relaxedNLP_eqCon_w2Zero, relaxedNLP_ineqCon_w0Nonneg, relaxedNLP_ineqCon_w1Nonneg,
      relaxedNLP_ineqCon_w2Nonneg, fderiv_vecW0 wStar, fderiv_vecW1 wStar, fderiv_vecW2 wStar]
    have hw2_eq := hsplit_B2 muB2 lamB2
    ext d
    have hd1 := DFunLike.congr_fun hw2_eq d
    have hd2 := DFunLike.congr_fun hs2 d
    simp only [add_apply, sub_apply, zero_apply] at hd1 hd2 ⊢
    linarith
  have hinact1 : ∀ j, j ∉ (P.relaxedNLP wStar).activeSet wStar → inR1 j = 0 := by
    rintro (j | ⟨k, hk | hk⟩ | ⟨k, hk | hk⟩) hj
    · exact hkkt1.lam_eq_zero_of_not_mem_activeSet (j := .inl j) hj
    · simp only [inR1, hk, ↓reduceDIte]
      exact hkkt1.lam_eq_zero_of_not_mem_activeSet (j := .inr (.inl ⟨k, hk⟩)) hj
    · exact absurd hk.1 hj
    · exact hkkt1.lam_eq_zero_of_not_mem_activeSet (j := .inr (.inr ⟨k, Or.inl hk⟩)) hj
    · exact absurd hk.2 hj
  have hinact2 : ∀ j, j ∉ (P.relaxedNLP wStar).activeSet wStar → inR2 j = 0 := by
    rintro (j | ⟨k, hk | hk⟩ | ⟨k, hk | hk⟩) hj
    · exact hkkt2.lam_eq_zero_of_not_mem_activeSet (j := .inl j) hj
    · exact hkkt2.lam_eq_zero_of_not_mem_activeSet (j := .inr (.inl ⟨k, Or.inl hk⟩)) hj
    · exact absurd hk.1 hj
    · simp only [inR2, hk, ↓reduceDIte]
      exact hkkt2.lam_eq_zero_of_not_mem_activeSet (j := .inr (.inr ⟨k, hk⟩)) hj
    · exact absurd hk.2 hj
  have hdiff_zero : ∀ j, j ∉ (P.relaxedNLP wStar).activeSet wStar → (inR1 - inR2) j = 0 :=
    fun j hj ↦ by simp [hinact1 j hj, hinact2 j hj]
  have hdiff_sum :
      (∑ i, (eqR1 - eqR2) i • fderiv ℝ ((P.relaxedNLP wStar).eqCon i) wStar) +
        (∑ j, (inR1 - inR2) j • fderiv ℝ ((P.relaxedNLP wStar).ineqCon j) wStar) = 0 := by
    have hsub := congr_arg₂ (· - ·) hstatR2 hstatR1
    simp only [Pi.sub_apply, sub_smul, Finset.sum_sub_distrib, sub_self] at hsub ⊢
    abel_nf at hsub ⊢
    exact hsub
  obtain ⟨_, hin_eq⟩ := ((P.relaxedNLP wStar).hasLICQ_iff_forall_sum_eq_zero wStar).mp hlicq'
    (eqR1 - eqR2) (inR1 - inR2) hdiff_zero hdiff_sum
  have hin_eq' : inR1 = inR2 := sub_eq_zero.mp hin_eq
  rw [P.isStronglyStationary_iff_exists_isKKTPoint_relaxedNLP hw]
  refine ⟨eqR1, inR1, P.isFeasible_relaxedNLP hw, ?_, ?_, hstatR1⟩
  · rintro (j | k | k)
    · exact hkkt1.2.1 (.inl j)
    · rw [congr_fun hin_eq' (.w1Nonneg k)]
      exact hkkt2.2.1 (.inr (.inl k))
    · exact hkkt1.2.1 (.inr (.inr k))
  · intro j
    by_cases hj : j ∈ (P.relaxedNLP wStar).activeSet wStar
    · rw [(P.relaxedNLP wStar).mem_activeSet_iff.mp hj, mul_zero]
    · rw [hinact1 j hj, zero_mul]

/-- Continuously differentiable (`ContDiffAt ℝ 1`) specialization of
`isStronglyStationary_of_isLocalMinOn_hasMPCCLICQ`. -/
theorem isStronglyStationary_of_isLocalMinOn_contDiffAt_hasMPCCLICQ
    [Fintype ι₀] [Fintype ιₚ] [Fintype ιEq]
    (P : VerticalMPCC ι₀ ιₚ ιEq) {wStar : VarSpace ι₀ ιₚ}
    (hw : P.IsFeasible wStar) (hmin : IsLocalMinOn P.obj P.feasibleSet wStar)
    (hObj : DifferentiableAt ℝ P.obj wStar)
    (hEq : ∀ i, ContDiffAt ℝ 1 (P.eqCon i) wStar)
    (hlicq : P.HasMPCCLICQ wStar) : P.IsStronglyStationary wStar :=
  P.isStronglyStationary_of_isLocalMinOn_hasMPCCLICQ hw hmin hObj
    (fun i ↦ (hEq i).hasStrictFDerivAt_fderiv one_ne_zero) hlicq

/-- Strong-stationarity predicate omitting the orthant complementarity `0 ≤ ξ ⊥ w₀ ≥ 0` on `w₀`. -/
def IsPrintedStrongStationarity [Fintype ι₀] [Fintype ιₚ] [Fintype ιEq]
    (P : VerticalMPCC ι₀ ιₚ ιEq) (w : VarSpace ι₀ ιₚ) : Prop :=
  P.IsFeasible w ∧
    ∃ (lam : ιEq → ℝ) (xi : ι₀ → ℝ) (mu1 mu2 : ιₚ → ℝ),
      fderiv ℝ P.obj w + (∑ i : ιEq, lam i • fderiv ℝ (P.eqCon i) w) -
          (∑ j : ι₀, xi j • coordCLM (.inl j)) -
          (∑ k : ιₚ, mu1 k • coordCLM (.inr (.inl k))) -
          (∑ k : ιₚ, mu2 k • coordCLM (.inr (.inr k))) = 0 ∧
        (∀ i ∈ indexPosZero w, mu1 i = 0) ∧
        (∀ i ∈ indexZeroPos w, mu2 i = 0) ∧
        (∀ i ∈ indexZeroZero w, 0 ≤ mu1 i ∧ 0 ≤ mu2 i)

/-- **Counterexample to omitting `0 ≤ ξ ⊥ w₀ ≥ 0` on non-degenerate dimensions
`(ι₀ = Fin 2, ιₚ = Fin 1, ιEq = Fin 1)`**:
Consider `min w₀ 0` subject to `w₀ 1 + w₁ 0 - 2 = 0`, `w₀ ≥ 0`, and `0 ≤ w₁ ⊥ w₂ ≥ 0`. At the
feasible point `w = ((1, 1), 1, 0)` (which satisfies `HasMPCCLICQ`), `IsPrintedStrongStationarity`
holds with `lam = 0, xi = (1, 0), mu1 = 0, mu2 = 0`, yet `w` is NOT a KKT point of
`P.relaxedNLP w` (since decreasing `w₀ 0` strictly decreases `P.obj`). -/
theorem exists_printedStrongStationarity_not_kkt_relaxedNLP :
    ∃ (P : VerticalMPCC (Fin 2) (Fin 1) (Fin 1)) (w : VarSpace (Fin 2) (Fin 1)),
      P.IsFeasible w ∧ P.HasMPCCLICQ w ∧ P.IsPrintedStrongStationarity w ∧
        ¬ ∃ lam mu, (P.relaxedNLP w).IsKKTPoint w lam mu := by
  let P : VerticalMPCC (Fin 2) (Fin 1) (Fin 1) :=
    { obj := fun w ↦ vecW0 w 0
      eqCon := fun _ w ↦ vecW0 w 1 + vecW1 w 0 - 2 }
  let w : VarSpace (Fin 2) (Fin 1) := mkVar ![1, 1] ![1] ![0]
  have hw : P.IsFeasible w := by
    refine ⟨fun i ↦ by fin_cases i; simp [P, w]; ring,
      fun j ↦ by fin_cases j <;> simp [w],
      fun k ↦ by fin_cases k; simp [SCOPF.complements_iff, w]⟩
  have hfeq : ∀ i : Fin 1, fderiv ℝ (P.eqCon i) w =
      coordCLM (.inl 1) + coordCLM (.inr (.inl 0)) := fun i ↦ by
    fin_cases i
    exact (((hasFDerivAt_coord (.inl 1) w).add
      (hasFDerivAt_coord (.inr (.inl 0)) w)).sub_const 2).fderiv
  have hlicq : P.HasMPCCLICQ w := by
    classical
    have h0_pos : (0 : Fin 1) ∈ indexPosZero w := ⟨by simp [w], by simp [w]⟩
    have hnot_0p : ∀ k : Fin 1, k ∉ indexZeroPos w := fun k hk ↦ by
      fin_cases k; rw [mem_indexZeroPos_iff] at hk; simp [w] at hk
    have hnot_00 : ∀ k : Fin 1, k ∉ indexZeroZero w := fun k hk ↦ by
      fin_cases k; rw [mem_indexZeroZero_iff] at hk; simp [w] at hk
    rw [hasMPCCLICQ_iff, (P.relaxedNLP w).hasLICQ_iff_forall_sum_eq_zero w]
    intro eqM inM hinact hsum
    have hin_zero : inM = 0 := by
      ext j
      apply hinact j
      rw [Optimization.NonlinearProgram.mem_activeSet_iff]
      rcases j with j | ⟨k, hk⟩ | ⟨k, hk⟩
      · fin_cases j <;> simp [relaxedNLP, w]
      · fin_cases k; simp [relaxedNLP, w]
      · fin_cases k; exact absurd hk (by simp [hnot_0p 0, hnot_00 0])
    simp only [hin_zero, Pi.zero_apply, zero_smul, Finset.sum_const_zero, add_zero] at hsum
    rw [sum_relaxedEqIdx w] at hsum
    have hsum_0p : (∑ k : {k : Fin 1 // k ∈ indexZeroPos w},
        eqM (.w1Zero k) • fderiv ℝ ((P.relaxedNLP w).eqCon (.w1Zero k)) w) = 0 :=
      Finset.sum_eq_zero fun ⟨k, hk⟩ _ ↦ absurd hk (hnot_0p k)
    have hsum_p0 : (∑ k : {k : Fin 1 // k ∈ indexPosZero w},
        eqM (.w2Zero k) • fderiv ℝ ((P.relaxedNLP w).eqCon (.w2Zero k)) w) =
        eqM (.w2Zero ⟨0, h0_pos⟩) • coordCLM (.inr (.inr 0)) := by
      rw [Finset.sum_eq_single ⟨0, h0_pos⟩]
      · simp only [relaxedNLP_eqCon_w2Zero]; rw [fderiv_vecW2]
      · intro ⟨k, hk⟩ _ hne
        have hk0 : k = 0 := Subsingleton.elim k 0
        subst hk0; exact absurd rfl hne
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hsum_0p, hsum_p0, add_zero] at hsum
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
      relaxedNLP_eqCon_orig, hfeq] at hsum
    have heq_orig : eqM (.orig 0) = 0 := by
      have h1 := DFunLike.congr_fun hsum (mkVar ![0, 1] ![0] ![0])
      simpa using h1
    have heq_w2 : eqM (.w2Zero ⟨0, h0_pos⟩) = 0 := by
      have h2 := DFunLike.congr_fun hsum (mkVar ![0, 0] ![0] ![1])
      simpa using h2
    refine ⟨funext fun idx ↦ ?_, hin_zero⟩
    rcases idx with i | ⟨k, hk⟩ | ⟨k, hk⟩
    · fin_cases i; exact heq_orig
    · exact absurd hk (hnot_0p k)
    · have hk0 : k = 0 := Subsingleton.elim k 0
      subst hk0; exact heq_w2
  refine ⟨P, w, hw, hlicq, ?_, ?_⟩
  · refine ⟨hw, fun _ ↦ 0, ![1, 0], fun _ ↦ 0, fun _ ↦ 0, ?_,
      fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦ ⟨le_rfl, le_rfl⟩⟩
    have hf : fderiv ℝ P.obj w = coordCLM (.inl 0) :=
      (hasFDerivAt_coord (.inl 0) w).fderiv
    rw [hf]
    ext d
    simp [Fin.sum_univ_two]
  · rw [← P.isStronglyStationary_iff_exists_isKKTPoint_relaxedNLP hw]
    rintro ⟨_, lam, xi, mu1, mu2, hstat, hxi, _, _, _⟩
    have hxi0 : xi 0 = 0 := (hxi 0).left_eq_zero_of_pos (by simp [w])
    have hf : fderiv ℝ P.obj w = coordCLM (.inl 0) :=
      (hasFDerivAt_coord (.inl 0) w).fderiv
    rw [hf] at hstat
    simp_rw [hfeq] at hstat
    have heval := DFunLike.congr_fun hstat (mkVar ![1, 0] ![0] ![0])
    simp [Fin.sum_univ_two, hxi0] at heval

end StrongStationarity

/-! ### 5. Scholtes Relaxation and $\ell_1$-Exact Penalty under `HasMPCCLICQ` -/

section SolutionMethods

variable {ι₀ ιₚ ιEq : Type*}

/-- Scholtes-relaxed feasible set at relaxation parameter `τ`:
`c(w) = 0`, `w₀ ≥ 0`, `w₁ ≥ 0`, `w₂ ≥ 0`, and `w₁ k * w₂ k ≤ τ` for all `k`. -/
def scholtesFeasibleSet (P : VerticalMPCC ι₀ ιₚ ιEq) (τ : ℝ) : Set (VarSpace ι₀ ιₚ) :=
  {w | (∀ i, P.eqCon i w = 0) ∧ (∀ j, 0 ≤ vecW0 w j) ∧
    (∀ k, 0 ≤ vecW1 w k) ∧ (∀ k, 0 ≤ vecW2 w k) ∧ (∀ k, vecW1 w k * vecW2 w k ≤ τ)}

/-- Definitional unfolding of `VerticalMPCC.scholtesFeasibleSet`. -/
theorem scholtesFeasibleSet_def (P : VerticalMPCC ι₀ ιₚ ιEq) (τ : ℝ) :
    P.scholtesFeasibleSet τ =
      {w | (∀ i, P.eqCon i w = 0) ∧ (∀ j, 0 ≤ vecW0 w j) ∧
        (∀ k, 0 ≤ vecW1 w k) ∧ (∀ k, 0 ≤ vecW2 w k) ∧ (∀ k, vecW1 w k * vecW2 w k ≤ τ)} := rfl

@[simp, grind =] theorem mem_scholtesFeasibleSet_iff (P : VerticalMPCC ι₀ ιₚ ιEq)
    (τ : ℝ) (w : VarSpace ι₀ ιₚ) :
    w ∈ P.scholtesFeasibleSet τ ↔
      (∀ i, P.eqCon i w = 0) ∧ (∀ j, 0 ≤ vecW0 w j) ∧
      (∀ k, 0 ≤ vecW1 w k) ∧ (∀ k, 0 ≤ vecW2 w k) ∧ (∀ k, vecW1 w k * vecW2 w k ≤ τ) := Iff.rfl

/-- For `τ ≥ 0`, `P.feasibleSet ⊆ P.scholtesFeasibleSet τ`. -/
theorem feasibleSet_subset_scholtesFeasibleSet (P : VerticalMPCC ι₀ ιₚ ιEq)
    {τ : ℝ} (hτ : 0 ≤ τ) : P.feasibleSet ⊆ P.scholtesFeasibleSet τ :=
  fun w hw ↦ ⟨hw.1, hw.2.1, fun k ↦ (hw.2.2 k).1, fun k ↦ (hw.2.2 k).2.1,
    fun k ↦ by rw [(hw.2.2 k).2.2]; exact hτ⟩

/-- Driving `τ ↓ 0` recovers the exact MPCC feasible set:
`⋂ τ : {t : ℝ // 0 < t}, P.scholtesFeasibleSet τ.1 = P.feasibleSet`. -/
theorem iInter_scholtesFeasibleSet_eq (P : VerticalMPCC ι₀ ιₚ ιEq) :
    (⋂ τ : {t : ℝ // 0 < t}, P.scholtesFeasibleSet τ.1) = P.feasibleSet := by
  ext w; simp only [mem_iInter, mem_scholtesFeasibleSet_iff, mem_feasibleSet_iff, isFeasible_iff,
    SCOPF.vecComplements_iff_mul_nonpos]
  refine ⟨fun h ↦ ⟨(h ⟨1, zero_lt_one⟩).1, (h ⟨1, zero_lt_one⟩).2.1,
    (h ⟨1, zero_lt_one⟩).2.2.1, (h ⟨1, zero_lt_one⟩).2.2.2.1, fun k ↦ ?_⟩,
    fun ⟨heq, hw0, hw1, hw2, hmul⟩ ⟨τ, hτ⟩ ↦ ⟨heq, hw0, hw1, hw2, fun k ↦ (hmul k).trans hτ.le⟩⟩
  by_contra hlt; push Not at hlt
  linarith [(h ⟨(vecW1 w k * vecW2 w k) / 2, half_pos hlt⟩).2.2.2.2 k]

/-- Scholtes-regularized nonlinear program `P.scholtesNLP τ` at relaxation parameter `τ`,
replacing `w₁ k * w₂ k = 0` by `τ - w₁ k * w₂ k ≥ 0`. -/
def scholtesNLP (P : VerticalMPCC ι₀ ιₚ ιEq) (τ : ℝ) :
    Optimization.NonlinearProgram (VarSpace ι₀ ιₚ) ιEq (NLPIneqIdx ι₀ ιₚ) where
  obj := P.obj
  eqCon := P.eqCon
  ineqCon
    | .inl j => fun w ↦ vecW0 w j
    | .inr (.inl k) => fun w ↦ vecW1 w k
    | .inr (.inr (.inl k)) => fun w ↦ vecW2 w k
    | .inr (.inr (.inr k)) => fun w ↦ τ - vecW1 w k * vecW2 w k

@[simp, grind =] theorem scholtesNLP_obj (P : VerticalMPCC ι₀ ιₚ ιEq) (τ : ℝ) :
    (P.scholtesNLP τ).obj = P.obj := rfl

@[simp, grind =] theorem scholtesNLP_eqCon (P : VerticalMPCC ι₀ ιₚ ιEq) (τ : ℝ) :
    (P.scholtesNLP τ).eqCon = P.eqCon := rfl

@[simp, grind =] theorem scholtesNLP_ineqCon_w0 (P : VerticalMPCC ι₀ ιₚ ιEq) (τ : ℝ)
    (j : ι₀) (w : VarSpace ι₀ ιₚ) :
    (P.scholtesNLP τ).ineqCon (.inl j) w = vecW0 w j := rfl

@[simp, grind =] theorem scholtesNLP_ineqCon_w1 (P : VerticalMPCC ι₀ ιₚ ιEq) (τ : ℝ)
    (k : ιₚ) (w : VarSpace ι₀ ιₚ) :
    (P.scholtesNLP τ).ineqCon (.inr (.inl k)) w = vecW1 w k := rfl

@[simp, grind =] theorem scholtesNLP_ineqCon_w2 (P : VerticalMPCC ι₀ ιₚ ιEq) (τ : ℝ)
    (k : ιₚ) (w : VarSpace ι₀ ιₚ) :
    (P.scholtesNLP τ).ineqCon (.inr (.inr (.inl k))) w = vecW2 w k := rfl

@[simp, grind =] theorem scholtesNLP_ineqCon_prod (P : VerticalMPCC ι₀ ιₚ ιEq) (τ : ℝ)
    (k : ιₚ) (w : VarSpace ι₀ ιₚ) :
    (P.scholtesNLP τ).ineqCon (.inr (.inr (.inr k))) w = τ - vecW1 w k * vecW2 w k := rfl

/-- Feasibility of `P.scholtesNLP τ` coincides with membership in `P.scholtesFeasibleSet τ`. -/
theorem scholtesNLP_isFeasible_iff (P : VerticalMPCC ι₀ ιₚ ιEq) (τ : ℝ) (w : VarSpace ι₀ ιₚ) :
    (P.scholtesNLP τ).IsFeasible w ↔ w ∈ P.scholtesFeasibleSet τ := by
  rw [Optimization.NonlinearProgram.isFeasible_iff, mem_scholtesFeasibleSet_iff]
  constructor
  · rintro ⟨heq, hineq⟩
    refine ⟨heq, fun j ↦ hineq (.inl j), fun k ↦ hineq (.inr (.inl k)),
      fun k ↦ hineq (.inr (.inr (.inl k))), fun k ↦ ?_⟩
    have hk := hineq (.inr (.inr (.inr k)))
    rw [scholtesNLP_ineqCon_prod] at hk
    linarith
  · rintro ⟨heq, hw0, hw1, hw2, hmul⟩
    refine ⟨heq, ?_⟩
    rintro (j | k | k | k)
    · exact hw0 j
    · exact hw1 k
    · exact hw2 k
    · rw [scholtesNLP_ineqCon_prod]; linarith [hmul k]

/-- Exact feasible-set equality `(P.scholtesNLP τ).feasibleSet = P.scholtesFeasibleSet τ`. -/
theorem scholtesNLP_feasibleSet_eq (P : VerticalMPCC ι₀ ιₚ ιEq) (τ : ℝ) :
    (P.scholtesNLP τ).feasibleSet = P.scholtesFeasibleSet τ :=
  Set.ext fun w ↦ P.scholtesNLP_isFeasible_iff τ w

/-- **Sequential limit recovery under Scholtes relaxation**: if `τ n → 0`, `w n → wStar` with
`w n ∈ P.scholtesFeasibleSet (τ n)` for every `n`, and each equality constraint `P.eqCon i` is
continuous at `wStar`, then `wStar` is MPCC-feasible. -/
theorem isFeasible_of_tendsto_scholtesFeasibleSet (P : VerticalMPCC ι₀ ιₚ ιEq)
    {τ : ℕ → ℝ} {w : ℕ → VarSpace ι₀ ιₚ} {wStar : VarSpace ι₀ ιₚ}
    (hτ : Tendsto τ atTop (𝓝 0)) (hw : Tendsto w atTop (𝓝 wStar))
    (hfeas : ∀ n, w n ∈ P.scholtesFeasibleSet (τ n))
    (hEq : ∀ i, ContinuousAt (P.eqCon i) wStar) :
    P.IsFeasible wStar := by
  have hcoord : ∀ idx : VarIdx ι₀ ιₚ, Tendsto (fun n ↦ w n idx) atTop (𝓝 (wStar idx)) :=
    fun idx ↦ (PiLp.continuous_apply 2 _ idx).continuousAt.tendsto.comp hw
  rw [isFeasible_iff, SCOPF.vecComplements_iff_mul_nonpos]
  refine ⟨fun i ↦ ?_, fun j ↦ ?_, fun k ↦ ?_, fun k ↦ ?_, fun k ↦ ?_⟩
  · have hlim : Tendsto (fun n ↦ P.eqCon i (w n)) atTop (𝓝 (P.eqCon i wStar)) :=
      (hEq i).tendsto.comp hw
    have h0 : Tendsto (fun n ↦ P.eqCon i (w n)) atTop (𝓝 0) := by
      simp only [fun n ↦ (hfeas n).1 i]; exact tendsto_const_nhds
    exact tendsto_nhds_unique hlim h0
  · exact ge_of_tendsto' (hcoord (.inl j)) fun n ↦ (hfeas n).2.1 j
  · exact ge_of_tendsto' (hcoord (.inr (.inl k))) fun n ↦ (hfeas n).2.2.1 k
  · exact ge_of_tendsto' (hcoord (.inr (.inr k))) fun n ↦ (hfeas n).2.2.2.1 k
  · exact le_of_tendsto_of_tendsto'
      ((hcoord (.inr (.inl k))).mul (hcoord (.inr (.inr k)))) hτ
      fun n ↦ (hfeas n).2.2.2.2 k

/-- `ℓ₁`-exact penalty objective `φ(w) + τ (w₁ ⬝ᵥ w₂)`. -/
def l1PenaltyObj [Fintype ιₚ] (P : VerticalMPCC ι₀ ιₚ ιEq) (τ : ℝ) (w : VarSpace ι₀ ιₚ) : ℝ :=
  P.obj w + τ * (vecW1 w ⬝ᵥ vecW2 w)

/-- Definitional unfolding of `VerticalMPCC.l1PenaltyObj`. -/
theorem l1PenaltyObj_def [Fintype ιₚ] (P : VerticalMPCC ι₀ ιₚ ιEq) (τ : ℝ) (w : VarSpace ι₀ ιₚ) :
    P.l1PenaltyObj τ w = P.obj w + τ * (vecW1 w ⬝ᵥ vecW2 w) := rfl

/-- On `P.feasibleSet`, `P.l1PenaltyObj τ w = P.obj w`. -/
theorem l1PenaltyObj_eq_obj_of_isFeasible [Fintype ιₚ] (P : VerticalMPCC ι₀ ιₚ ιEq)
    (τ : ℝ) {w : VarSpace ι₀ ιₚ} (hw : P.IsFeasible w) : P.l1PenaltyObj τ w = P.obj w := by
  simp [l1PenaltyObj, ((SCOPF.vecComplements_iff_dotProduct_eq_zero _ _).mp hw.2.2).2.2]

/-- On the nonnegative orthant `w₁ ≥ 0, w₂ ≥ 0` with `τ > 0`, `P.obj w ≤ P.l1PenaltyObj τ w`,
with equality iff `SCOPF.VecComplements (vecW1 w) (vecW2 w)`. -/
theorem l1PenaltyObj_ge_obj_and_eq_iff [Fintype ιₚ] (P : VerticalMPCC ι₀ ιₚ ιEq)
    {τ : ℝ} (hτ : 0 < τ) {w : VarSpace ι₀ ιₚ}
    (hw1 : ∀ k, 0 ≤ vecW1 w k) (hw2 : ∀ k, 0 ≤ vecW2 w k) :
    P.obj w ≤ P.l1PenaltyObj τ w ∧
      (P.l1PenaltyObj τ w = P.obj w ↔ SCOPF.VecComplements (vecW1 w) (vecW2 w)) := by
  have hdot : 0 ≤ vecW1 w ⬝ᵥ vecW2 w := Finset.sum_nonneg fun k _ ↦ mul_nonneg (hw1 k) (hw2 k)
  refine ⟨by simp only [l1PenaltyObj]; nlinarith, ?_⟩
  rw [SCOPF.vecComplements_iff_dotProduct_eq_zero]
  simp only [l1PenaltyObj, add_eq_left, mul_eq_zero, hτ.ne', false_or]
  exact ⟨fun h ↦ ⟨hw1, hw2, h⟩, fun h ↦ h.2.2⟩

/-- The `ℓ₁`-exact penalized nonlinear program on `{w | c(w) = 0 ∧ (w₀, w₁, w₂) ≥ 0}`. -/
def l1PenaltyNLP [Fintype ιₚ] (P : VerticalMPCC ι₀ ιₚ ιEq) (τ : ℝ) :
    Optimization.NonlinearProgram (VarSpace ι₀ ιₚ) ιEq (VarIdx ι₀ ιₚ) :=
  { obj := P.l1PenaltyObj τ, eqCon := P.eqCon, ineqCon := fun idx w ↦ w idx }

/-- **KKT points of the `ℓ₁`-exact penalized NLP at an MPCC-feasible point are strongly
stationary**: if `wStar ∈ P.feasibleSet` is a KKT point of `P.l1PenaltyNLP τ` and `P.obj` is
differentiable at `wStar`, then `P.IsStronglyStationary wStar`. -/
theorem isStronglyStationary_of_isKKTPoint_l1PenaltyNLP
    [Fintype ι₀] [Fintype ιₚ] [Fintype ιEq]
    (P : VerticalMPCC ι₀ ιₚ ιEq) {τ : ℝ} {wStar : VarSpace ι₀ ιₚ}
    (hw : P.IsFeasible wStar) (hObj : DifferentiableAt ℝ P.obj wStar)
    {μEq : ιEq → ℝ} {lam : VarIdx ι₀ ιₚ → ℝ}
    (hkkt : (P.l1PenaltyNLP τ).IsKKTPoint wStar μEq lam) :
    P.IsStronglyStationary wStar := by
  have hpen_deriv : HasFDerivAt (P.l1PenaltyObj τ)
      (fderiv ℝ P.obj wStar + ∑ k : ιₚ, (τ * vecW2 wStar k) • coordCLM (.inr (.inl k)) +
        ∑ k : ιₚ, (τ * vecW1 wStar k) • coordCLM (.inr (.inr k))) wStar := by
    have hdot : HasFDerivAt (fun v : VarSpace ι₀ ιₚ ↦ ∑ k : ιₚ, vecW1 v k * vecW2 v k)
        (∑ k : ιₚ, (vecW1 wStar k • coordCLM (.inr (.inr k)) +
          vecW2 wStar k • coordCLM (.inr (.inl k)))) wStar :=
      HasFDerivAt.fun_sum fun k _ ↦
        (hasFDerivAt_coord (.inr (.inl k)) wStar).mul (hasFDerivAt_coord (.inr (.inr k)) wStar)
    have hsum_eq : P.l1PenaltyObj τ = fun v ↦ P.obj v + τ * ∑ k : ιₚ, vecW1 v k * vecW2 v k := rfl
    rw [hsum_eq]; convert hObj.hasFDerivAt.add (hdot.const_mul τ) using 1
    simp only [Finset.smul_sum, smul_add, smul_smul]; rw [Finset.sum_add_distrib]; abel
  have hstat := hkkt.stationarity
  have hfd_coord : ∀ idx : VarIdx ι₀ ιₚ,
      fderiv ℝ (fun w : VarSpace ι₀ ιₚ ↦ w idx) wStar = coordCLM idx :=
    fun idx ↦ (hasFDerivAt_coord idx wStar).fderiv
  dsimp only [l1PenaltyNLP] at hstat
  rw [hpen_deriv.fderiv, Fintype.sum_sum_type, Fintype.sum_sum_type] at hstat
  simp_rw [hfd_coord] at hstat
  let xi : ι₀ → ℝ := fun j ↦ lam (.inl j)
  let mu1 : ιₚ → ℝ := fun k ↦ lam (.inr (.inl k)) - τ * vecW2 wStar k
  let mu2 : ιₚ → ℝ := fun k ↦ lam (.inr (.inr k)) - τ * vecW1 wStar k
  refine ⟨hw, -μEq, xi, mu1, mu2, ?_, fun j ↦ ⟨hkkt.2.1 (.inl j), hw.2.1 j, hkkt.2.2.1 (.inl j)⟩,
    ?_, ?_, ?_⟩
  · simp only [Pi.neg_apply, neg_smul, Finset.sum_neg_distrib, mu1, mu2, sub_smul,
      Finset.sum_sub_distrib, xi]
    convert hstat using 1; abel
  · intro k hk
    have hlam0 := (mul_eq_zero.mp (hkkt.2.2.1 (.inr (.inl k)))).resolve_right hk.1.ne'
    dsimp only [mu1]; rw [hlam0, show vecW2 wStar k = 0 from hk.2, mul_zero, sub_zero]
  · intro k hk
    have hlam0 := (mul_eq_zero.mp (hkkt.2.2.1 (.inr (.inr k)))).resolve_right hk.2.ne'
    dsimp only [mu2]; rw [hlam0, show vecW1 wStar k = 0 from hk.1, mul_zero, sub_zero]
  · intro k hk; dsimp only [mu1, mu2]
    rw [show vecW1 wStar k = 0 from hk.1, show vecW2 wStar k = 0 from hk.2,
      mul_zero, sub_zero, sub_zero]
    exact ⟨hkkt.2.1 (.inr (.inl k)), hkkt.2.1 (.inr (.inr k))⟩

/-- **Strong stationarity of MPCC-feasible local minimizers of the `ℓ₁`-exact penalty problem
under `HasMPCCLICQ` (Ralph–Wright)**: if `wStar ∈ P.feasibleSet` is a local minimizer of
`P.l1PenaltyObj τ` on `(P.l1PenaltyNLP τ).feasibleSet`, `P.obj` is differentiable at `wStar`,
`P.eqCon` is strictly differentiable at `wStar`, and `P.HasMPCCLICQ wStar` holds, then
`P.IsStronglyStationary wStar`. -/
theorem isStronglyStationary_of_isLocalMinOn_l1Penalty_hasMPCCLICQ
    [Fintype ι₀] [Fintype ιₚ] [Fintype ιEq]
    (P : VerticalMPCC ι₀ ιₚ ιEq) (τ : ℝ) {wStar : VarSpace ι₀ ιₚ} (hw : P.IsFeasible wStar)
    (hmin : IsLocalMinOn (P.l1PenaltyObj τ) (P.l1PenaltyNLP τ).feasibleSet wStar)
    (hObj : DifferentiableAt ℝ P.obj wStar)
    (hEq : ∀ i, HasStrictFDerivAt (P.eqCon i) (fderiv ℝ (P.eqCon i) wStar) wStar)
    (hlicq : P.HasMPCCLICQ wStar) : P.IsStronglyStationary wStar := by
  have hsub : P.feasibleSet ⊆ (P.l1PenaltyNLP τ).feasibleSet := fun w hwf ↦
    ⟨hwf.1, by rintro (j | k | k); exacts [hwf.2.1 j, (hwf.2.2 k).1, (hwf.2.2 k).2.1]⟩
  have hmin_omega : IsLocalMinOn P.obj P.feasibleSet wStar := by
    have h1 : IsLocalMinOn (P.l1PenaltyObj τ) P.feasibleSet wStar := hmin.mono hsub
    rw [IsLocalMinOn, IsMinFilter] at h1 ⊢; rw [← P.l1PenaltyObj_eq_obj_of_isFeasible τ hw]
    filter_upwards [h1, self_mem_nhdsWithin] with w hw_le hw_mem
    rwa [P.l1PenaltyObj_eq_obj_of_isFeasible τ hw_mem] at hw_le
  exact P.isStronglyStationary_of_isLocalMinOn_hasMPCCLICQ hw hmin_omega hObj hEq hlicq

end SolutionMethods
end VerticalMPCC
end MPCC

end Papers.arxiv_2510_13333
