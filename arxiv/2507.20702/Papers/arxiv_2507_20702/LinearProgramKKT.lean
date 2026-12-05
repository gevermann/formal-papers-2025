module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrea Gloppen Johnsen, Lesia Mitridati,
   Jalal Kazempour, Line Roald, "Electrolyzers Bidding in Electricity Markets under Green
   Hydrogen Regulations and Uncertainty", arXiv:2507.20702, https://arxiv.org/abs/2507.20702.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.NonlinearProgramming.KarushKuhnTucker
public import PaperLib.Optimization.NonlinearProgramming.QuadraticProgram
public import Papers.arxiv_2507_20702.HydrogenValue

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Linear Program Formulation, KKT Conditions, and Equivalence

Formalizes the scenario-based linear program for electrolyzer day-ahead bidding, its Lagrangian
and Karush–Kuhn–Tucker (KKT) optimality conditions, necessity and sufficiency of KKT points via
affine LP duality, equivalence with expected hydrogen profit maximization, and the partition of
scenarios induced by complementary slackness.

## Main declarations

- `Papers.arxiv_2507_20702.ElectrolyzerIneq`, `electrolyzerLP`, `IsLPOptimal`.
- `Papers.arxiv_2507_20702.lagrangian_eq_paper_lagrangian`,
  `Papers.arxiv_2507_20702.isKKTPoint_iff_paper_kkt`,
  `Papers.arxiv_2507_20702.isLPOptimal_iff_exists_isKKTPoint`.
- `Papers.arxiv_2507_20702.gamma_eq_hydrogenValue_of_isKKTPoint`,
  `Papers.arxiv_2507_20702.gamma_nonneg_of_isLPOptimal`,
  `Papers.arxiv_2507_20702.isLPOptimal_iff_isMaxOn_expectedProfit`.
- `Papers.arxiv_2507_20702.greenScenarios`, `resScenarios`, `grayScenarios`,
  `Papers.arxiv_2507_20702.kkt_multiplier_partition`.

## Source correspondence

Formalizes Appendix B.2 (`Formulating a profit-maximization problem for the electrolyzer under
time-matching requirements`) and Appendix B.3 (`Interpretation of KKT conditions`) of
`arXiv:2507.20702` (`02_Methodology.tex`, lines 186–376):
- `02_Methodology.tex` (Appendix B.2.1, eqs. (14a)–(14e), lines 192–203):
  `ElectrolyzerIneq`, `electrolyzerLP`, `IsLPOptimal`.
- `02_Methodology.tex` (Appendix B.2.2, eq. (15) Lagrangian and eqs. (16a)–(16j)
  `\label{stat_cond_1}`,
  lines 294–324): `lagrangian_eq_paper_lagrangian`, `isKKTPoint_iff_paper_kkt`,
  `isLPOptimal_iff_exists_isKKTPoint`.
- `02_Methodology.tex` (Appendix B.2.3, lines 326–332):
  `gamma_eq_hydrogenValue_of_isKKTPoint`, `isLPOptimal_iff_isMaxOn_expectedProfit`.
- `02_Methodology.tex` (Appendix B.3, eqs. (17a)–(20), lines 333–376):
  `greenScenarios`, `resScenarios`, `grayScenarios`, `kkt_multiplier_partition`.

## Formalization Notes

- `02_Methodology.tex` line 322 (eq. (16j)) writes `γ_s ≥ 0` in the primal
  feasibility list of KKT conditions even though the linear program `\eqref{opt_problem}` (eqs.
  (14a)–(14e)) imposes no explicit nonnegativity constraint on `γ_s`. We prove
  `gamma_nonneg_of_isLPOptimal` showing that `γ_s ≥ 0` holds automatically at every optimal (KKT)
  point when `0 ≤ P^RES_s`, while arbitrary feasible `(p, γ)` can have `γ_s < 0`.
- `02_Methodology.tex` lines 328 and 371 repeat `μ_s^{green}, μ_s^{green}` and
  `μ_s^{gray} ≥ 0 and μ_s^{gray} ≥ 0` where `μ_s^{green}` and `μ_s^{gray}` are intended.
-/

@[expose] public section

open Matrix Set
open scoped BigOperators

namespace Papers.arxiv_2507_20702

/-! ### 1. Constraint Index Type and NonlinearProgram Formulation -/

/-- Inequality constraint indices for the electrolyzer bidding linear program: green-piece epigraph
`green s`, gray-piece epigraph `gray s`, nonnegativity `lb` (`p^DA ≥ 0`), and capacity limit `ub`
(`p^DA ≤ P^h`). -/
inductive ElectrolyzerIneq (S : ℕ) : Type
  | green (s : Fin S)
  | gray (s : Fin S)
  | lb
  | ub
  deriving DecidableEq

namespace ElectrolyzerIneq

/-- Explicit equivalence between `ElectrolyzerIneq S` and `Fin S ⊕ Fin S ⊕ Bool`. -/
def equivSum (S : ℕ) : ElectrolyzerIneq S ≃ Fin S ⊕ Fin S ⊕ Bool where
  toFun
    | .green s => Sum.inl s
    | .gray s => Sum.inr (Sum.inl s)
    | .lb => Sum.inr (Sum.inr false)
    | .ub => Sum.inr (Sum.inr true)
  invFun
    | Sum.inl s => .green s
    | Sum.inr (Sum.inl s) => .gray s
    | Sum.inr (Sum.inr false) => .lb
    | Sum.inr (Sum.inr true) => .ub
  left_inv x := by cases x <;> rfl
  right_inv y := by rcases y with s | s | b <;> [rfl; rfl; cases b <;> rfl]

instance instFintype (S : ℕ) : Fintype (ElectrolyzerIneq S) :=
  Fintype.ofEquiv (Fin S ⊕ Fin S ⊕ Bool) (equivSum S).symm

/-- Decomposition of finite sums over `ElectrolyzerIneq S` into the four constraint blocks. -/
theorem sum_eq {S : ℕ} {M : Type*} [AddCommMonoid M] (f : ElectrolyzerIneq S → M) :
    (∑ j : ElectrolyzerIneq S, f j) =
      (∑ s : Fin S, f (.green s)) + (∑ s : Fin S, f (.gray s)) + f .lb + f .ub := by
  have h := Fintype.sum_equiv (equivSum S) f
    (fun y ↦ match y with
      | Sum.inl s => f (.green s)
      | Sum.inr (Sum.inl s) => f (.gray s)
      | Sum.inr (Sum.inr false) => f .lb
      | Sum.inr (Sum.inr true) => f .ub)
    fun x ↦ by cases x <;> rfl
  rw [h, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_bool]
  simp only [add_assoc]
  rw [add_comm (f .ub) (f .lb)]

end ElectrolyzerIneq

/-- Canonical `Optimization.NonlinearProgram` formulation of the scenario-based electrolyzer bidding
linear program, phrased as minimizing `-Z = λ^DA p^DA - ∑ s, ρ_s γ_s` subject to
`ineqCon j (p, γ) ≥ 0`. -/
def electrolyzerLP {S : ℕ} (E : Electrolyzer) (G : GreenScenarios S) (lamDA : ℝ) :
    Optimization.NonlinearProgram (ℝ × (Fin S → ℝ)) Empty (ElectrolyzerIneq S) where
  obj x := lamDA * x.1 - ∑ s, G.prob s * x.2 s
  eqCon := isEmptyElim
  ineqCon j x := match j with
    | .green s => E.greenValue * x.1 - x.2 s
    | .gray s => E.grayValue * x.1 + E.greenSlope * G.level s - x.2 s
    | .lb => x.1
    | .ub => E.capacity - x.1

/-- Definitional unfolding of `electrolyzerLP` primal feasibility. -/
theorem isFeasible_electrolyzerLP_iff {S : ℕ} (E : Electrolyzer) (G : GreenScenarios S)
    (lamDA : ℝ) (p : ℝ) (γ : Fin S → ℝ) :
    (electrolyzerLP E G lamDA).IsFeasible (p, γ) ↔
      (∀ s, γ s ≤ E.greenValue * p) ∧
      (∀ s, γ s ≤ E.grayValue * p + E.greenSlope * G.level s) ∧
      0 ≤ p ∧ p ≤ E.capacity := by
  rw [Optimization.NonlinearProgram.isFeasible_iff]
  constructor
  · rintro ⟨_, h⟩
    exact ⟨fun s ↦ sub_nonneg.mp (h (.green s)), fun s ↦ sub_nonneg.mp (h (.gray s)),
      h .lb, sub_nonneg.mp (h .ub)⟩
  · rintro ⟨h1, h2, hlb, hub⟩
    refine ⟨fun i ↦ isEmptyElim i, fun j ↦ ?_⟩
    cases j with
    | green s => exact sub_nonneg.mpr (h1 s)
    | gray s => exact sub_nonneg.mpr (h2 s)
    | lb => exact hlb
    | ub => exact sub_nonneg.mpr hub

/-- Global optimality predicate for the maximization linear program: `(p, γ)` is feasible and
maximizes `∑ s, ρ_s γ_s - λ^DA p^DA` over all feasible pairs. -/
def IsLPOptimal {S : ℕ} (E : Electrolyzer) (G : GreenScenarios S) (lamDA : ℝ)
    (x : ℝ × (Fin S → ℝ)) : Prop :=
  (electrolyzerLP E G lamDA).IsFeasible x ∧
    ∀ y, (electrolyzerLP E G lamDA).IsFeasible y →
      (electrolyzerLP E G lamDA).obj x ≤ (electrolyzerLP E G lamDA).obj y

/-- Definitional unfolding of `IsLPOptimal`. -/
theorem isLPOptimal_def {S : ℕ} (E : Electrolyzer) (G : GreenScenarios S) (lamDA : ℝ)
    (x : ℝ × (Fin S → ℝ)) :
    IsLPOptimal E G lamDA x = ((electrolyzerLP E G lamDA).IsFeasible x ∧
      ∀ y, (electrolyzerLP E G lamDA).IsFeasible y →
        (electrolyzerLP E G lamDA).obj x ≤ (electrolyzerLP E G lamDA).obj y) := rfl

@[simp, grind =]
theorem isLPOptimal_iff {S : ℕ} (E : Electrolyzer) (G : GreenScenarios S) (lamDA : ℝ)
    (x : ℝ × (Fin S → ℝ)) :
    IsLPOptimal E G lamDA x ↔ (electrolyzerLP E G lamDA).IsFeasible x ∧
      ∀ y, (electrolyzerLP E G lamDA).IsFeasible y →
        ∑ s, G.prob s * y.2 s - lamDA * y.1 ≤ ∑ s, G.prob s * x.2 s - lamDA * x.1 := by
  rw [isLPOptimal_def]
  refine and_congr_right fun _ ↦ forall_congr' fun y ↦ imp_congr_right fun _ ↦ ?_
  change lamDA * x.1 - ∑ s, G.prob s * x.2 s ≤ lamDA * y.1 - ∑ s, G.prob s * y.2 s ↔ _
  constructor <;> intro h <;> linarith

/-! ### 2. Lagrangian and Explicit KKT Equivalence -/

section KKTCalculus

private def fstCLM (S : ℕ) : (ℝ × (Fin S → ℝ)) →L[ℝ] ℝ :=
  ContinuousLinearMap.fst ℝ ℝ (Fin S → ℝ)

private def coordCLM {S : ℕ} (s : Fin S) : (ℝ × (Fin S → ℝ)) →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin S ↦ ℝ) s).comp
    (ContinuousLinearMap.snd ℝ ℝ (Fin S → ℝ))

private lemma fstCLM_apply {S : ℕ} (x : ℝ × (Fin S → ℝ)) : fstCLM S x = x.1 := rfl

private lemma coordCLM_apply {S : ℕ} (s : Fin S) (x : ℝ × (Fin S → ℝ)) :
    coordCLM s x = x.2 s := rfl

private lemma fderiv_electrolyzerLP_obj {S : ℕ} (E : Electrolyzer) (G : GreenScenarios S)
    (lamDA : ℝ) (x : ℝ × (Fin S → ℝ)) :
    fderiv ℝ (electrolyzerLP E G lamDA).obj x =
      lamDA • fstCLM S - ∑ s : Fin S, G.prob s • coordCLM s := by
  let L : (ℝ × (Fin S → ℝ)) →L[ℝ] ℝ := lamDA • fstCLM S - ∑ s : Fin S, G.prob s • coordCLM s
  have heq : (electrolyzerLP E G lamDA).obj = fun y ↦ L y := by
    ext y
    simp only [L, electrolyzerLP, sub_apply, smul_apply, FunLike.coe_sum, Finset.sum_apply,
      smul_eq_mul, fstCLM_apply, coordCLM_apply]
  rw [heq]
  exact L.hasFDerivAt.fderiv

private lemma fderiv_electrolyzerLP_ineqCon {S : ℕ} (E : Electrolyzer) (G : GreenScenarios S)
    (lamDA : ℝ) (j : ElectrolyzerIneq S) (x : ℝ × (Fin S → ℝ)) :
    fderiv ℝ ((electrolyzerLP E G lamDA).ineqCon j) x =
      match j with
      | .green s => E.greenValue • fstCLM S - coordCLM s
      | .gray s => E.grayValue • fstCLM S - coordCLM s
      | .lb => fstCLM S
      | .ub => -fstCLM S := by
  cases j with
  | green s =>
    let L : (ℝ × (Fin S → ℝ)) →L[ℝ] ℝ := E.greenValue • fstCLM S - coordCLM s
    have heq : (electrolyzerLP E G lamDA).ineqCon (.green s) = fun y ↦ L y := by
      ext y; simp [L, electrolyzerLP, fstCLM_apply, coordCLM_apply]
    rw [heq]; exact L.hasFDerivAt.fderiv
  | gray s =>
    let L : (ℝ × (Fin S → ℝ)) →L[ℝ] ℝ := E.grayValue • fstCLM S - coordCLM s
    have heq : (electrolyzerLP E G lamDA).ineqCon (.gray s) =
        fun y ↦ E.greenSlope * G.level s + L y := by
      ext y; simp [L, electrolyzerLP, fstCLM_apply, coordCLM_apply]; ring
    rw [heq]
    exact (L.hasFDerivAt.const_add (E.greenSlope * G.level s)).fderiv
  | lb =>
    have heq : (electrolyzerLP E G lamDA).ineqCon .lb = fun y ↦ fstCLM S y := rfl
    rw [heq]; exact (fstCLM S).hasFDerivAt.fderiv
  | ub =>
    let L : (ℝ × (Fin S → ℝ)) →L[ℝ] ℝ := -fstCLM S
    have heq : (electrolyzerLP E G lamDA).ineqCon .ub = fun y ↦ E.capacity + L y := by
      ext y; simp [L, electrolyzerLP, fstCLM_apply]; ring
    rw [heq]
    exact (L.hasFDerivAt.const_add E.capacity).fderiv

private lemma clm_eq_zero_iff_basis {S : ℕ} (D : (ℝ × (Fin S → ℝ)) →L[ℝ] ℝ) :
    D = 0 ↔ D (1, 0) = 0 ∧ ∀ s : Fin S, D (0, Pi.single s 1) = 0 := by
  constructor
  · intro h; simp [h]
  · rintro ⟨h1, h2⟩
    refine ContinuousLinearMap.ext fun ⟨p, γ⟩ ↦ ?_
    have hdec : (p, γ) = p • ((1 : ℝ), (0 : Fin S → ℝ)) +
        ∑ s : Fin S, γ s • ((0 : ℝ), Pi.single s (1 : ℝ)) := by
      rw [Prod.ext_iff]
      refine ⟨by simp [Prod.fst_sum], ?_⟩
      ext t
      simp [Prod.snd_sum, Finset.sum_apply, Pi.single_apply]
    rw [hdec, map_add, map_smul, map_sum, h1, smul_zero, zero_add]
    exact Finset.sum_eq_zero fun s _ ↦ by rw [map_smul, h2 s, smul_zero]

/-- Exact algebraic match between `Optimization.NonlinearProgram.lagrangian` for `electrolyzerLP`
and the Lagrangian `ℒ(p^DA, γ, μ)`. -/
theorem lagrangian_eq_paper_lagrangian {S : ℕ} (E : Electrolyzer) (G : GreenScenarios S)
    (lamDA : ℝ) (p : ℝ) (γ : Fin S → ℝ) (μ : ElectrolyzerIneq S → ℝ) :
    (electrolyzerLP E G lamDA).lagrangian (p, γ) isEmptyElim μ =
      lamDA * p - (∑ s, G.prob s * γ s) - μ .lb * p + μ .ub * (p - E.capacity) +
        ∑ s, (μ (.green s) * (γ s - E.greenValue * p) +
          μ (.gray s) * (γ s - E.grayValue * p - E.greenSlope * G.level s)) := by
  rw [Optimization.NonlinearProgram.lagrangian_apply, Fintype.sum_empty, sub_zero,
    ElectrolyzerIneq.sum_eq]
  change (lamDA * p - ∑ s, G.prob s * γ s) -
      ((∑ s, μ (.green s) * (E.greenValue * p - γ s)) +
        (∑ s, μ (.gray s) * (E.grayValue * p + E.greenSlope * G.level s - γ s)) +
        μ .lb * p + μ .ub * (E.capacity - p)) = _
  rw [Finset.sum_add_distrib]
  have h1 : ∑ s, μ (.green s) * (γ s - E.greenValue * p) =
      -∑ s, μ (.green s) * (E.greenValue * p - γ s) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun s _ ↦ by ring
  have h2 : ∑ s, μ (.gray s) * (γ s - E.grayValue * p - E.greenSlope * G.level s) =
      -∑ s, μ (.gray s) * (E.grayValue * p + E.greenSlope * G.level s - γ s) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun s _ ↦ by ring
  rw [h1, h2]
  ring

/-- Complete characterization of `IsKKTPoint` for `electrolyzerLP` in terms of stationarity,
complementary slackness, and primal and dual feasibility. -/
theorem isKKTPoint_iff_paper_kkt {S : ℕ} (E : Electrolyzer) (G : GreenScenarios S)
    (lamDA : ℝ) (p : ℝ) (γ : Fin S → ℝ) (μ : ElectrolyzerIneq S → ℝ) :
    (electrolyzerLP E G lamDA).IsKKTPoint (p, γ) isEmptyElim μ ↔
      (electrolyzerLP E G lamDA).IsFeasible (p, γ) ∧
      (∀ j, 0 ≤ μ j) ∧
      (∀ s, (γ s - E.greenValue * p) * μ (.green s) = 0) ∧
      (∀ s, (γ s - E.grayValue * p - E.greenSlope * G.level s) * μ (.gray s) = 0) ∧
      (-p * μ .lb = 0) ∧
      ((p - E.capacity) * μ .ub = 0) ∧
      (lamDA - μ .lb + μ .ub +
        ∑ s, (-μ (.green s) * E.greenValue - μ (.gray s) * E.grayValue) = 0) ∧
      (∀ s, -G.prob s + μ (.green s) + μ (.gray s) = 0) := by
  rw [Optimization.NonlinearProgram.isKKTPoint_iff, Fintype.sum_empty, sub_zero]
  have hstat_iff :
      fderiv ℝ (electrolyzerLP E G lamDA).obj (p, γ) -
          ∑ j : ElectrolyzerIneq S, μ j • fderiv ℝ ((electrolyzerLP E G lamDA).ineqCon j) (p, γ) =
        0 ↔
      (lamDA - μ .lb + μ .ub +
        ∑ s, (-μ (.green s) * E.greenValue - μ (.gray s) * E.grayValue) = 0) ∧
      (∀ s, -G.prob s + μ (.green s) + μ (.gray s) = 0) := by
    rw [clm_eq_zero_iff_basis]
    refine and_congr ?_ (forall_congr' fun s ↦ ?_)
    · simp only [sub_apply, add_apply, FunLike.coe_sum, Finset.sum_apply,
        fderiv_electrolyzerLP_obj, fderiv_electrolyzerLP_ineqCon, ElectrolyzerIneq.sum_eq,
        smul_apply, neg_apply, smul_eq_mul, fstCLM_apply, coordCLM_apply, Pi.zero_apply,
        mul_zero, Finset.sum_const_zero, sub_zero, mul_one]
      have hneg : -(∑ x : Fin S, μ (.green x) * E.greenValue +
          ∑ x : Fin S, μ (.gray x) * E.grayValue) =
          ∑ x : Fin S, (-μ (.green x) * E.greenValue - μ (.gray x) * E.grayValue) := by
        rw [← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun x _ ↦ by ring
      constructor <;> intro h <;> linarith
    · simp only [sub_apply, add_apply, FunLike.coe_sum, Finset.sum_apply,
        fderiv_electrolyzerLP_obj, fderiv_electrolyzerLP_ineqCon, ElectrolyzerIneq.sum_eq,
        smul_apply, neg_apply, smul_eq_mul, fstCLM_apply, coordCLM_apply, mul_zero,
        zero_sub, Pi.single_apply, mul_neg, Finset.sum_neg_distrib, mul_ite, mul_one,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, neg_zero, add_zero]
      constructor <;> intro h <;> linarith
  rw [hstat_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  have hcomp_iff :
      (∀ j : ElectrolyzerIneq S, μ j * (electrolyzerLP E G lamDA).ineqCon j (p, γ) = 0) ↔
      (∀ s, (γ s - E.greenValue * p) * μ (.green s) = 0) ∧
      (∀ s, (γ s - E.grayValue * p - E.greenSlope * G.level s) * μ (.gray s) = 0) ∧
      (-p * μ .lb = 0) ∧
      ((p - E.capacity) * μ .ub = 0) := by
    constructor
    · intro h
      refine ⟨fun s ↦ ?_, fun s ↦ ?_, ?_, ?_⟩
      · have hs := h (.green s); dsimp [electrolyzerLP] at hs; linarith
      · have hs := h (.gray s); dsimp [electrolyzerLP] at hs; linarith
      · have hs := h .lb; dsimp [electrolyzerLP] at hs; linarith
      · have hs := h .ub; dsimp [electrolyzerLP] at hs; linarith
    · rintro ⟨h1, h2, hlb, hub⟩ j
      cases j with
      | green s => have hs := h1 s; dsimp [electrolyzerLP]; linarith
      | gray s => have hs := h2 s; dsimp [electrolyzerLP]; linarith
      | lb => dsimp [electrolyzerLP]; linarith
      | ub => dsimp [electrolyzerLP]; linarith
  rw [hcomp_iff, and_assoc, and_assoc, and_assoc]

end KKTCalculus

/-! ### 3. KKT Necessity and Sufficiency via QuadraticProgram (`H = 0`) -/

section LPKKTEquivalence

private noncomputable def lpGrad {S : ℕ} (G : GreenScenarios S) (lamDA : ℝ) :
    (Unit ⊕ Fin S) → ℝ :=
  Sum.elim (fun _ ↦ lamDA) (fun s ↦ -G.prob s)

private def lpJac (E : Electrolyzer) (S : ℕ) :
    Matrix (ElectrolyzerIneq S) (Unit ⊕ Fin S) ℝ :=
  Matrix.of fun j i ↦ match j, i with
    | .green _, Sum.inl () => E.greenValue
    | .green s, Sum.inr t => if t = s then -1 else 0
    | .gray _, Sum.inl () => E.grayValue
    | .gray s, Sum.inr t => if t = s then -1 else 0
    | .lb, Sum.inl () => 1
    | .lb, Sum.inr _ => 0
    | .ub, Sum.inl () => -1
    | .ub, Sum.inr _ => 0

private def lpRhs {S : ℕ} (E : Electrolyzer) (G : GreenScenarios S) :
    ElectrolyzerIneq S → ℝ
  | .green _ => 0
  | .gray s => E.greenSlope * G.level s
  | .lb => 0
  | .ub => E.capacity

private def primalToVec {S : ℕ} (x : ℝ × (Fin S → ℝ)) : (Unit ⊕ Fin S) → ℝ :=
  Sum.elim (fun _ ↦ x.1) x.2

private def vecToPrimal {S : ℕ} (v : (Unit ⊕ Fin S) → ℝ) : ℝ × (Fin S → ℝ) :=
  (v (Sum.inl ()), fun s ↦ v (Sum.inr s))

private lemma primalToVec_vecToPrimal {S : ℕ} (v : (Unit ⊕ Fin S) → ℝ) :
    primalToVec (vecToPrimal v) = v := by
  ext i; rcases i with ⟨⟩ | s <;> rfl

private lemma lpGrad_dotProduct_primalToVec {S : ℕ} (E : Electrolyzer) (G : GreenScenarios S)
    (lamDA : ℝ) (x : ℝ × (Fin S → ℝ)) :
    lpGrad G lamDA ⬝ᵥ primalToVec x = (electrolyzerLP E G lamDA).obj x := by
  simp only [dotProduct, Fintype.sum_sum_type, Fintype.sum_unique, Sum.elim_inl, Sum.elim_inr,
    lpGrad, primalToVec, neg_mul, Finset.sum_neg_distrib, electrolyzerLP]
  ring

private lemma lpJac_mulVec_primalToVec {S : ℕ} (E : Electrolyzer) (G : GreenScenarios S)
    (lamDA : ℝ) (x : ℝ × (Fin S → ℝ)) (j : ElectrolyzerIneq S) :
    lpRhs E G j + (lpJac E S *ᵥ primalToVec x) j = (electrolyzerLP E G lamDA).ineqCon j x := by
  simp only [mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_unique, primalToVec,
    Sum.elim_inl, Sum.elim_inr]
  cases j with
  | green s =>
    simp [lpRhs, lpJac, electrolyzerLP, ite_mul, neg_mul, one_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ]
    ring
  | gray s =>
    simp [lpRhs, lpJac, electrolyzerLP, ite_mul, neg_mul, one_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ]
    ring
  | lb => simp [lpRhs, lpJac, electrolyzerLP]
  | ub => simp [lpRhs, lpJac, electrolyzerLP]; ring

private lemma isQPFeasible_lp_iff {S : ℕ} (E : Electrolyzer) (G : GreenScenarios S)
    (lamDA : ℝ) (x : ℝ × (Fin S → ℝ)) :
    Optimization.IsQPFeasible (-lpJac E S) (lpRhs E G) (primalToVec x) ↔
      (electrolyzerLP E G lamDA).IsFeasible x := by
  rw [Optimization.isQPFeasible_neg_iff, Optimization.NonlinearProgram.isFeasible_iff]
  simp_rw [lpJac_mulVec_primalToVec E G lamDA x]
  exact ⟨fun h ↦ ⟨fun i ↦ isEmptyElim i, h⟩, fun h ↦ h.2⟩

private lemma isQPPrimalOpt_lp_iff {S : ℕ} (E : Electrolyzer) (G : GreenScenarios S)
    (lamDA : ℝ) (x : ℝ × (Fin S → ℝ)) :
    Optimization.IsQPPrimalOpt (0 : Matrix (Unit ⊕ Fin S) (Unit ⊕ Fin S) ℝ)
        (lpGrad G lamDA) (-lpJac E S) (lpRhs E G) (primalToVec x) ↔
      IsLPOptimal E G lamDA x := by
  rw [Optimization.isQPPrimalOpt_iff, isLPOptimal_def, isQPFeasible_lp_iff E G lamDA x]
  refine and_congr_right fun _ ↦ ?_
  constructor
  · intro h y hy
    have h' := h (primalToVec y) ((isQPFeasible_lp_iff E G lamDA y).mpr hy)
    rw [Optimization.qpObj_zero_hessian, Optimization.qpObj_zero_hessian,
      lpGrad_dotProduct_primalToVec E, lpGrad_dotProduct_primalToVec E] at h'
    exact h'
  · intro h v hv
    have hv' : (electrolyzerLP E G lamDA).IsFeasible (vecToPrimal v) :=
      (isQPFeasible_lp_iff E G lamDA (vecToPrimal v)).mp
        (by simpa [primalToVec_vecToPrimal] using hv)
    have h' := h (vecToPrimal v) hv'
    rw [Optimization.qpObj_zero_hessian, Optimization.qpObj_zero_hessian,
      lpGrad_dotProduct_primalToVec E, ← primalToVec_vecToPrimal v,
      lpGrad_dotProduct_primalToVec E]
    exact h'

private lemma isQPKKT_lp_iff {S : ℕ} (E : Electrolyzer) (G : GreenScenarios S)
    (lamDA : ℝ) (x : ℝ × (Fin S → ℝ)) (μ : ElectrolyzerIneq S → ℝ) :
    Optimization.IsQPKKT (0 : Matrix (Unit ⊕ Fin S) (Unit ⊕ Fin S) ℝ)
        (lpGrad G lamDA) (-lpJac E S) (lpRhs E G) (primalToVec x) μ ↔
      (electrolyzerLP E G lamDA).IsKKTPoint x isEmptyElim μ := by
  rcases x with ⟨p, γ⟩
  rw [Optimization.isQPKKT_neg_iff, isKKTPoint_iff_paper_kkt]
  simp_rw [lpJac_mulVec_primalToVec E G lamDA (p, γ)]
  have hfeas_iff : (∀ j : ElectrolyzerIneq S, 0 ≤ (electrolyzerLP E G lamDA).ineqCon j (p, γ)) ↔
      (electrolyzerLP E G lamDA).IsFeasible (p, γ) := by
    rw [Optimization.NonlinearProgram.isFeasible_iff]
    exact ⟨fun h ↦ ⟨fun i ↦ isEmptyElim i, h⟩, fun h ↦ h.2⟩
  have hcomp_iff :
      (∀ j : ElectrolyzerIneq S, μ j * (electrolyzerLP E G lamDA).ineqCon j (p, γ) = 0) ↔
      (∀ s, (γ s - E.greenValue * p) * μ (.green s) = 0) ∧
      (∀ s, (γ s - E.grayValue * p - E.greenSlope * G.level s) * μ (.gray s) = 0) ∧
      (-p * μ .lb = 0) ∧ ((p - E.capacity) * μ .ub = 0) := by
    constructor
    · intro h
      refine ⟨fun s ↦ ?_, fun s ↦ ?_, ?_, ?_⟩
      · have hs := h (.green s); dsimp [electrolyzerLP] at hs; linarith
      · have hs := h (.gray s); dsimp [electrolyzerLP] at hs; linarith
      · have hs := h .lb; dsimp [electrolyzerLP] at hs; linarith
      · have hs := h .ub; dsimp [electrolyzerLP] at hs; linarith
    · rintro ⟨h1, h2, hlb, hub⟩ j
      cases j with
      | green s => have hs := h1 s; dsimp [electrolyzerLP]; linarith
      | gray s => have hs := h2 s; dsimp [electrolyzerLP]; linarith
      | lb => dsimp [electrolyzerLP]; linarith
      | ub => dsimp [electrolyzerLP]; linarith
  have hstat_iff :
      lpGrad G lamDA + (0 : Matrix (Unit ⊕ Fin S) (Unit ⊕ Fin S) ℝ) *ᵥ primalToVec (p, γ) -
          (lpJac E S)ᵀ *ᵥ μ = 0 ↔
      (lamDA - μ .lb + μ .ub +
        ∑ s, (-μ (.green s) * E.greenValue - μ (.gray s) * E.grayValue) = 0) ∧
      (∀ s, -G.prob s + μ (.green s) + μ (.gray s) = 0) := by
    rw [zero_mulVec, add_zero, funext_iff, Sum.forall, Unique.forall_iff]
    refine and_congr ?_ (forall_congr' fun s ↦ ?_)
    · simp only [Pi.sub_apply, Pi.zero_apply, lpGrad, Sum.elim_inl, mulVec, dotProduct,
        Matrix.transpose_apply, ElectrolyzerIneq.sum_eq, lpJac, Matrix.of_apply]
      have hneg : ∑ s, (-μ (.green s) * E.greenValue - μ (.gray s) * E.grayValue) =
          -(∑ s, E.greenValue * μ (.green s) + ∑ s, E.grayValue * μ (.gray s)) := by
        rw [← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun s _ ↦ by ring
      constructor <;> intro h <;> linarith
    · simp only [Pi.sub_apply, Pi.zero_apply, lpGrad, Sum.elim_inr, mulVec, dotProduct,
        Matrix.transpose_apply, ElectrolyzerIneq.sum_eq, lpJac, Matrix.of_apply,
        add_zero, ite_mul, neg_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
        ↓reduceIte]
      constructor <;> intro h <;> linarith
  rw [hfeas_iff, hcomp_iff, hstat_iff]
  tauto

/-- KKT necessity and sufficiency for `electrolyzerLP`: a primal point `(p, γ)` is globally optimal
if and only if there exists a KKT multiplier vector `μ : ElectrolyzerIneq S → ℝ`. -/
theorem isLPOptimal_iff_exists_isKKTPoint {S : ℕ} (E : Electrolyzer) (G : GreenScenarios S)
    (lamDA : ℝ) (x : ℝ × (Fin S → ℝ)) :
    IsLPOptimal E G lamDA x ↔
      ∃ μ : ElectrolyzerIneq S → ℝ, (electrolyzerLP E G lamDA).IsKKTPoint x isEmptyElim μ := by
  rw [← isQPPrimalOpt_lp_iff,
    Optimization.isQPPrimalOpt_iff_exists_isQPKKT Matrix.PosSemidef.zero]
  exact exists_congr fun μ ↦ isQPKKT_lp_iff E G lamDA x μ

end LPKKTEquivalence

/-! ### 4. Equivalence to Expected Profit Maximization -/

/-- At any KKT point of `electrolyzerLP` with strictly positive scenario probabilities, every
auxiliary variable `γ_s` binds to `min(g(p^DA), f_s(p^DA)) = hydrogenValue E (G.level s) p`. -/
theorem gamma_eq_hydrogenValue_of_isKKTPoint {S : ℕ} {E : Electrolyzer} (hE : E.IsPositive)
    {G : GreenScenarios S} (hG : G.IsOrderedDist E.capacity) {lamDA p : ℝ} {γ : Fin S → ℝ}
    {μ : ElectrolyzerIneq S → ℝ}
    (hkkt : (electrolyzerLP E G lamDA).IsKKTPoint (p, γ) isEmptyElim μ) (s : Fin S) :
    γ s = hydrogenValue E (G.level s) p := by
  obtain ⟨hfeas, hμ, hcs1, hcs2, _, _, _, hstat2⟩ :=
    (isKKTPoint_iff_paper_kkt E G lamDA p γ μ).mp hkkt
  obtain ⟨hle1, hle2, _, _⟩ := (isFeasible_electrolyzerLP_iff E G lamDA p γ).mp hfeas
  have hmin : γ s ≤ hydrogenValue E (G.level s) p := by
    rw [hydrogenValue_eq_min (Electrolyzer.greenSlope_pos hE).le, greenPiece_def, grayPiece_def]
    exact le_min (hle1 s) (hle2 s)
  have hsum_pos : 0 < μ (.green s) + μ (.gray s) := by
    have hst := hstat2 s
    have hp := hG.prob_pos s
    linarith
  have hor : 0 < μ (.green s) ∨ 0 < μ (.gray s) := by
    by_contra h
    push Not at h
    linarith [h.1, h.2]
  rw [hydrogenValue_eq_min (Electrolyzer.greenSlope_pos hE).le, greenPiece_def, grayPiece_def]
  rcases hor with hpos | hpos
  · have hbind : γ s - E.greenValue * p = 0 :=
      (mul_eq_zero.mp (hcs1 s)).resolve_right hpos.ne'
    have heq : γ s = E.greenValue * p := sub_eq_zero.mp hbind
    exact le_antisymm (le_min (hle1 s) (hle2 s)) (heq ▸ min_le_left _ _)
  · have hbind : γ s - E.grayValue * p - E.greenSlope * G.level s = 0 :=
      (mul_eq_zero.mp (hcs2 s)).resolve_right hpos.ne'
    have heq : γ s = E.grayValue * p + E.greenSlope * G.level s := by linarith
    exact le_antisymm (le_min (hle1 s) (hle2 s)) (heq ▸ min_le_right _ _)

/-- Automatic nonnegativity `0 ≤ γ_s` at any optimal solution of `electrolyzerLP` under
nonnegative scenario levels. -/
theorem gamma_nonneg_of_isLPOptimal {S : ℕ} {E : Electrolyzer} (hE : E.IsPositive)
    {G : GreenScenarios S} (hG : G.IsOrderedDist E.capacity) {lamDA p : ℝ} {γ : Fin S → ℝ}
    (hopt : IsLPOptimal E G lamDA (p, γ)) (s : Fin S) : 0 ≤ γ s := by
  obtain ⟨μ, hkkt⟩ := (isLPOptimal_iff_exists_isKKTPoint E G lamDA (p, γ)).mp hopt
  have hfeas := (isFeasible_electrolyzerLP_iff E G lamDA p γ).mp hkkt.1
  rw [gamma_eq_hydrogenValue_of_isKKTPoint hE hG hkkt s]
  exact hydrogenValue_nonneg hE (hG.level_nonneg s) hfeas.2.2.1

/-- LP equivalence theorem: `(p, γ)` solves `electrolyzerLP` if and only if `p ∈ [0, P^h]`
maximizes expected profit `𝔼[γ(q)] - λ^DA q` over `[0, P^h]` and `γ_s = γ_s(p)` for all `s`. -/
theorem isLPOptimal_iff_isMaxOn_expectedProfit {S : ℕ} {E : Electrolyzer} (hE : E.IsPositive)
    {G : GreenScenarios S} (hG : G.IsOrderedDist E.capacity) (lamDA p : ℝ) (γ : Fin S → ℝ) :
    IsLPOptimal E G lamDA (p, γ) ↔
      p ∈ Set.Icc 0 E.capacity ∧
      IsMaxOn (fun q ↦ expectedHydrogenValue E G q - lamDA * q) (Set.Icc 0 E.capacity) p ∧
      ∀ s, γ s = hydrogenValue E (G.level s) p := by
  have hSlope := (Electrolyzer.greenSlope_pos hE).le
  constructor
  · intro hopt
    obtain ⟨μ, hkkt⟩ := (isLPOptimal_iff_exists_isKKTPoint E G lamDA (p, γ)).mp hopt
    have hγ : ∀ s, γ s = hydrogenValue E (G.level s) p :=
      gamma_eq_hydrogenValue_of_isKKTPoint hE hG hkkt
    have hfeas := (isFeasible_electrolyzerLP_iff E G lamDA p γ).mp hkkt.1
    refine ⟨⟨hfeas.2.2.1, hfeas.2.2.2⟩, fun q hq ↦ ?_, hγ⟩
    let γq : Fin S → ℝ := fun s ↦ hydrogenValue E (G.level s) q
    have hfq : (electrolyzerLP E G lamDA).IsFeasible (q, γq) := by
      rw [isFeasible_electrolyzerLP_iff]
      refine ⟨fun s ↦ ?_, fun s ↦ ?_, hq.1, hq.2⟩
      · dsimp only [γq]; rw [hydrogenValue_eq_min hSlope, greenPiece_def]; exact min_le_left _ _
      · dsimp only [γq]; rw [hydrogenValue_eq_min hSlope, grayPiece_def]; exact min_le_right _ _
    have hle := ((isLPOptimal_iff E G lamDA (p, γ)).mp hopt).2 (q, γq) hfq
    change expectedHydrogenValue E G q - lamDA * q ≤ expectedHydrogenValue E G p - lamDA * p
    simpa only [expectedHydrogenValue_def, hγ, γq] using hle
  · rintro ⟨hp, hmax, hγ⟩
    rw [isLPOptimal_iff, isFeasible_electrolyzerLP_iff]
    refine ⟨⟨fun s ↦ ?_, fun s ↦ ?_, hp.1, hp.2⟩, ?_⟩
    · rw [hγ s, hydrogenValue_eq_min hSlope, greenPiece_def]; exact min_le_left _ _
    · rw [hγ s, hydrogenValue_eq_min hSlope, grayPiece_def]; exact min_le_right _ _
    · rintro ⟨q, γq⟩ hfq
      have hfq' := (isFeasible_electrolyzerLP_iff E G lamDA q γq).mp hfq
      have hγq : ∀ s, γq s ≤ hydrogenValue E (G.level s) q := fun s ↦ by
        rw [hydrogenValue_eq_min hSlope, greenPiece_def, grayPiece_def]
        exact le_min (hfq'.1 s) (hfq'.2.1 s)
      have hsum_le : ∑ s, G.prob s * γq s ≤ expectedHydrogenValue E G q := by
        rw [expectedHydrogenValue_def]
        exact Finset.sum_le_sum fun s _ ↦ mul_le_mul_of_nonneg_left (hγq s) (hG.prob_nonneg s)
      have hmax_le : expectedHydrogenValue E G q - lamDA * q ≤
          expectedHydrogenValue E G p - lamDA * p := hmax ⟨hfq'.2.2.1, hfq'.2.2.2⟩
      have hleft : ∑ s, G.prob s * γ s = expectedHydrogenValue E G p := by
        rw [expectedHydrogenValue_def]
        exact Finset.sum_congr rfl fun s _ ↦ by rw [hγ s]
      linarith

/-! ### 5. Interpretation of KKT Conditions and Scenario Partition -/

/-- Scenarios where purchase quantity is strictly below green signal (`p < P^RES_s`). -/
def greenScenarios {S : ℕ} (G : GreenScenarios S) (p : ℝ) : Set (Fin S) :=
  {s | p < G.level s}

/-- Scenarios where purchase quantity exactly matches green signal (`p = P^RES_s`). -/
def resScenarios {S : ℕ} (G : GreenScenarios S) (p : ℝ) : Set (Fin S) :=
  {s | p = G.level s}

/-- Scenarios where purchase quantity strictly exceeds green signal (`p > P^RES_s`). -/
def grayScenarios {S : ℕ} (G : GreenScenarios S) (p : ℝ) : Set (Fin S) :=
  {s | G.level s < p}

@[simp, grind =]
theorem mem_greenScenarios_iff {S : ℕ} (G : GreenScenarios S) (p : ℝ) (s : Fin S) :
    s ∈ greenScenarios G p ↔ p < G.level s := Iff.rfl

@[simp, grind =]
theorem mem_resScenarios_iff {S : ℕ} (G : GreenScenarios S) (p : ℝ) (s : Fin S) :
    s ∈ resScenarios G p ↔ p = G.level s := Iff.rfl

@[simp, grind =]
theorem mem_grayScenarios_iff {S : ℕ} (G : GreenScenarios S) (p : ℝ) (s : Fin S) :
    s ∈ grayScenarios G p ↔ G.level s < p := Iff.rfl

/-- Partition properties of `greenScenarios`, `resScenarios`, and `grayScenarios`. -/
theorem scenario_partition {S : ℕ} (G : GreenScenarios S) (p : ℝ) :
    greenScenarios G p ∪ resScenarios G p ∪ grayScenarios G p = Set.univ ∧
    Disjoint (greenScenarios G p) (resScenarios G p) ∧
    Disjoint (greenScenarios G p) (grayScenarios G p) ∧
    Disjoint (resScenarios G p) (grayScenarios G p) := by
  refine ⟨Set.eq_univ_iff_forall.mpr fun s ↦ ?_, ?_, ?_, ?_⟩
  · rcases lt_trichotomy p (G.level s) with h | h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
    · exact Or.inr h
  · rw [Set.disjoint_left]; intro s hs1 hs2
    simp only [mem_greenScenarios_iff, mem_resScenarios_iff] at hs1 hs2
    exact absurd hs2 (ne_of_lt hs1)
  · rw [Set.disjoint_left]; intro s hs1 hs2
    simp only [mem_greenScenarios_iff, mem_grayScenarios_iff] at hs1 hs2
    exact absurd hs2 (not_lt_of_gt hs1)
  · rw [Set.disjoint_left]; intro s hs1 hs2
    simp only [mem_resScenarios_iff, mem_grayScenarios_iff] at hs1 hs2
    exact absurd hs1 (ne_of_gt hs2)

/-- Complete interpretation of KKT multipliers across quantity regimes and the three scenario
subsets (`greenScenarios`, `resScenarios`, `grayScenarios`). -/
theorem kkt_multiplier_partition {S : ℕ} {E : Electrolyzer} (hE : E.IsPositive)
    {G : GreenScenarios S} (hG : G.IsOrderedDist E.capacity) {lamDA p : ℝ} {γ : Fin S → ℝ}
    {μ : ElectrolyzerIneq S → ℝ}
    (hkkt : (electrolyzerLP E G lamDA).IsKKTPoint (p, γ) isEmptyElim μ) :
    (p = 0 → μ .ub = 0) ∧
    (0 < p ∧ p < E.capacity → μ .lb = 0 ∧ μ .ub = 0) ∧
    (p = E.capacity → μ .lb = 0) ∧
    (∀ s ∈ greenScenarios G p, μ (.gray s) = 0 ∧ μ (.green s) = G.prob s) ∧
    (∀ s ∈ resScenarios G p,
      0 ≤ μ (.green s) ∧ 0 ≤ μ (.gray s) ∧ μ (.green s) + μ (.gray s) = G.prob s) ∧
    (∀ s ∈ grayScenarios G p, μ (.green s) = 0 ∧ μ (.gray s) = G.prob s) := by
  obtain ⟨_, hμ, hcs1, hcs2, hcslb, hcsup, _, hstat2⟩ :=
    (isKKTPoint_iff_paper_kkt E G lamDA p γ μ).mp hkkt
  have hγ : ∀ s, γ s = hydrogenValue E (G.level s) p :=
    gamma_eq_hydrogenValue_of_isKKTPoint hE hG hkkt
  have hSlope := Electrolyzer.greenSlope_pos hE
  refine ⟨fun hp ↦ ?_, fun ⟨hp0, hpcap⟩ ↦ ⟨?_, ?_⟩, fun hp ↦ ?_,
      fun s hs ↦ ?_, fun s hs ↦ ?_, fun s hs ↦ ?_⟩
  · have hne : p - E.capacity ≠ 0 := by linarith [hE.capacity_pos]
    exact (mul_eq_zero.mp hcsup).resolve_left hne
  · have hne : -p ≠ 0 := by linarith
    exact (mul_eq_zero.mp hcslb).resolve_left hne
  · have hne : p - E.capacity ≠ 0 := by linarith
    exact (mul_eq_zero.mp hcsup).resolve_left hne
  · have hne : -p ≠ 0 := by linarith [hE.capacity_pos]
    exact (mul_eq_zero.mp hcslb).resolve_left hne
  · have hlt : p < G.level s := hs
    have hval : γ s = E.greenValue * p := by
      rw [hγ s, hydrogenValue_of_le hlt.le, greenPiece_def]
    have hstrict : γ s - E.grayValue * p - E.greenSlope * G.level s ≠ 0 := by
      rw [hval, Electrolyzer.greenValue_eq_grayValue_add]
      have hmul : E.greenSlope * p < E.greenSlope * G.level s :=
        mul_lt_mul_of_pos_left hlt hSlope
      linarith
    have hgray : μ (.gray s) = 0 := (mul_eq_zero.mp (hcs2 s)).resolve_left hstrict
    have hgreen : μ (.green s) = G.prob s := by linarith [hstat2 s]
    exact ⟨hgray, hgreen⟩
  · exact ⟨hμ (.green s), hμ (.gray s), by linarith [hstat2 s]⟩
  · have hgt : G.level s < p := hs
    have hval : γ s = E.grayValue * p + E.greenSlope * G.level s := by
      rw [hγ s, hydrogenValue_of_lt hgt, grayPiece_def]
    have hstrict : γ s - E.greenValue * p ≠ 0 := by
      rw [hval, Electrolyzer.greenValue_eq_grayValue_add]
      have hmul : E.greenSlope * G.level s < E.greenSlope * p :=
        mul_lt_mul_of_pos_left hgt hSlope
      linarith
    have hgreen : μ (.green s) = 0 := (mul_eq_zero.mp (hcs1 s)).resolve_left hstrict
    have hgray : μ (.gray s) = G.prob s := by linarith [hstat2 s]
    exact ⟨hgreen, hgray⟩

end Papers.arxiv_2507_20702
