module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ashish Chandra, Mohit Tawarmalani,
   "Minimizing risk measures with applications in network traffic engineering", arXiv:2511.23175
   (v1), https://arxiv.org/abs/2511.23175. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2511_23175.RltExactness

import PaperLib.Optimization.LinearProgramming.StrongDuality

/-!
# Overestimation Bounds and Alternating Minimization

This module formalizes Section 3.3 of Chandra and Tawarmalani (`arXiv:2511.23175v1`,
`Manuscript.tex`, lines 2393–2674):

- **Proposition 6** (`discRangeExp_le_of_shift`, `nuStar_le_of_shift`): shifting the probability
  interval upward by `δ, δ' ≥ 0` produces valid overestimates for `nuStar`.
- **Corollary 3** (`varStar_le_nuStar_of_gt`): `varStar p γ XT ≤ nuStar p γ (γ + δ) XT` for
  `0 < γ < γ + δ ≤ 1`.
- **Remark 4** (`nuStar_le_rltStar_overestimate`, `varStar_le_rltStar_overestimate`,
  `nuStar_le_cvar_chain`): convex RLT overestimates when `1 - γ̃ < min_i p_i` and the CVaR chain
  `ν* ≤ min CVaR_{α*} ≤ min CVaR_{γ*}`.
- **Subroutines `(22)`–`(23)` and LP attainment**: `findXtFeasible`, `findXtObj`, `findXtVal`,
  `findWFeasible`, `findWObj`, `findWVal`, `findWVal_eq_discRangeExp`, `exists_findXt_optimal`,
  and `exists_cvar_optimal` via
  `LinearProgramming.exists_isIneqPrimalOptimal_and_isIneqDualOptimal_of_bddBelow`.
- **Repaired Algorithm 2 and Proposition 7** (`altMinRound`, `altMinVal`, `altMinVal_antitone`,
  `exists_altMin_stop_of_pos`, `altMinStop`, `altMinOutput`, `altMinOutput_bounds`,
  `altMinVaROutput`, `altMinVaROutput_bounds`): initializing `(x*_0, T*_0)` at `min CVaR_α` per
  Proposition 3 and alternating `Find-W` / `Find-Xt` produces a non-increasing sequence trapped in
  `[ν*, min CVaR_α]` terminating in finitely many iterations for every `ε > 0`.
- **Erratum 5 witnesses** (`erratum5_findXt_zero_neg_witness`, `erratum5_findXt_zero_pos_witness`):
  compiling `Fin 2` counterexamples showing literal Algorithm 2 initialization at `w' = 0` in `(22)`
  violates both `ν* ≤ ν̃` and `ν̃ ≤ min CVaR_α` as well as monotonicity.

## Main declarations

* `Papers.«arxiv-2511.23175».discRangeExp_le_of_shift`, `nuStar_le_of_shift`: Proposition 6.
* `Papers.«arxiv-2511.23175».varStar_le_nuStar_of_gt`: Corollary 3.
* `Papers.«arxiv-2511.23175».nuStar_le_rltStar_overestimate`,
  `varStar_le_rltStar_overestimate`, `nuStar_le_cvar_chain`: Remark 4 and CVaR overestimates.
* `Papers.«arxiv-2511.23175».findXtFeasible`, `findXtObj`, `findXtVal`, `findWFeasible`,
  `findWObj`, `findWVal`, `exists_findXt_optimal`, `exists_cvar_optimal`: `(22)`–`(23)`.
* `Papers.«arxiv-2511.23175».altMinRound`, `altMinVal`, `altMinVal_antitone`, `altMinStop`,
  `altMinOutput`, `altMinOutput_bounds`, `altMinVaROutput`, `altMinVaROutput_bounds`:
  repaired Algorithm 2 and Proposition 7.
* `Papers.«arxiv-2511.23175».erratum5_findXt_zero_neg_witness`,
  `Papers.«arxiv-2511.23175».erratum5_findXt_zero_pos_witness`: Erratum 5 counterexamples.

## Source correspondence

* Proposition 6 (`\label{prop_delta_overestimate}`, lines 2405–2453):
  `discRangeExp_le_of_shift`, `nuStar_le_of_shift`.
* Corollary 3 (`\label{corollary_VaR_overestimate}`, lines 2455–2458): `varStar_le_nuStar_of_gt`.
* Remark 4 (`\label{remark_convex_overestimate}`, lines 2592–2607):
  `nuStar_le_rltStar_overestimate`, `varStar_le_rltStar_overestimate`, `nuStar_le_cvar_chain`.
* Subroutines `(22)`–`(23)` (`\label{eq:Find-Xt}`, `\label{eq:Find-W}`, lines 2615–2625):
  `findXtFeasible`, `findXtObj`, `findXtVal`, `findWFeasible`, `findWObj`, `findWVal`.
* Algorithm 2 and Proposition 7 (`\label{Algo:alter_min}`, `\label{prop_algo_termination}`, lines
  2629–2671): `altMinRound`, `altMinVal`, `altMinStop`, `altMinOutput`, `altMinOutput_bounds`,
  `altMinVaROutput`, `altMinVaROutput_bounds`.

## Formalization notes

* Algorithm 2 (`\label{Algo:alter_min}`, lines 2637, 2642, 2664) initializes `w' = 0` and invokes
  `\Call{Find-Xt}{0}` from `(22)`, whose denominator is `γ - α` instead of `1 - α` and where
  `0 ∉ W'(γ)` whenever `γ < 1`. Thus literal `\Call{Find-Xt}{0}` evaluates to
  `((1 - α) / (γ - α)) * min CVaR_α(T)` rather than `min CVaR_α(T)`, violating `ν* ≤ ν̃`,
  `ν̃ ≤ min CVaR_α`, and non-increasingness (`erratum5_findXt_zero_neg_witness`,
  `erratum5_findXt_zero_pos_witness`). Initializing Step 0 directly at `min CVaR_α` repairs the
  algorithm and Proposition 7.
-/

@[expose] public section

open Filter Matrix MeasureTheory ProbabilityTheory Set
open scoped BigOperators

namespace Papers.arxiv_2511_23175

/-! ### Overestimation bounds and CVaR chain -/

section OverestimationBounds

variable {XSpace ιl ιk ιn : Type*}

/-- Pointwise shift monotonicity of `discRangeExp`: for `0 ≤ α < γ ≤ 1` and shifts `0 ≤ δ, δ'`
with `α + δ < γ + δ' ≤ 1`, `discRangeExp p α γ T ≤ discRangeExp p (α + δ) (γ + δ') T`. -/
theorem discRangeExp_le_of_shift [Fintype ιn] {p : ιn → ℝ} (hp : IsProbDist p) {α γ δ δ' : ℝ}
    (hα0 : 0 ≤ α) (hαγ : α < γ) (hγ1 : γ ≤ 1) (hδ : 0 ≤ δ) (hδ' : 0 ≤ δ')
    (hshift : α + δ < γ + δ') (hγ'1 : γ + δ' ≤ 1) (T : ιn → ℝ) :
    discRangeExp p α γ T ≤ discRangeExp p (α + δ) (γ + δ') T := by
  have hα_pos : 0 ≤ α + δ := add_nonneg hα0 hδ
  rcases le_or_gt γ (α + δ) with hγα | hαγ'
  · have hγ_lt1 : γ < 1 := hγα.trans_lt (hshift.trans_le hγ'1)
    have hα'_pos : 0 < α + δ := (hα0.trans_lt hαγ).trans_le hγα
    exact (discRangeExp_le_finVaR hp hα0 hαγ hγ_lt1 T).trans
      ((finVaR_mono hp (hα0.trans_lt hαγ) hγα (hshift.le.trans hγ'1) T).trans
        (finVaR_le_discRangeExp hp hα'_pos hshift hγ'1 T))
  · exact (discRangeExp_mono_left' hp hα0 (le_add_of_nonneg_right hδ) hαγ' hγ1 T).trans
      (discRangeExp_mono_right hp hα_pos hαγ' (le_add_of_nonneg_right hδ') hγ'1 T)

/-- Shifting `(α, γ)` upward by `δ, δ' ≥ 0` preserves `α + δ < γ + δ' ≤ 1` and yields
`nuStar p α γ XT ≤ nuStar p (α + δ) (γ + δ') XT`. -/
theorem nuStar_le_of_shift [Fintype ιn] {p : ιn → ℝ} (hp : IsProbDist p) {α γ δ δ' : ℝ}
    (hα0 : 0 ≤ α) (hαγ : α < γ) (hγ1 : γ ≤ 1) (hδ : 0 ≤ δ) (hδ' : 0 ≤ δ')
    (hshift : α + δ < γ + δ') (hγ'1 : γ + δ' ≤ 1) {XT : Set (XSpace × (ιn → ℝ))}
    (hXT_ne : XT.Nonempty)
    (hbdd : BddBelow ((fun z : XSpace × (ιn → ℝ) ↦ discRangeExp p α γ z.2) '' XT)) :
    nuStar p α γ XT ≤ nuStar p (α + δ) (γ + δ') XT := by
  refine le_csInf (hXT_ne.image _) ?_
  rintro _ ⟨z, hz, rfl⟩
  exact (csInf_le hbdd ⟨z, hz, rfl⟩).trans
    (discRangeExp_le_of_shift hp hα0 hαγ hγ1 hδ hδ' hshift hγ'1 z.2)

/-- For `0 < γ` and `0 < δ` with `γ + δ ≤ 1`, `varStar p γ XT ≤ nuStar p γ (γ + δ) XT`. -/
theorem varStar_le_nuStar_of_gt [Fintype ιn] {p : ιn → ℝ} (hp : IsProbDist p) {γ δ : ℝ}
    (hγ0 : 0 < γ) (hδ : 0 < δ) (hγδ1 : γ + δ ≤ 1) {XT : Set (XSpace × (ιn → ℝ))}
    (hXT_ne : XT.Nonempty)
    (hbdd : BddBelow ((fun z : XSpace × (ιn → ℝ) ↦ finVaR p γ z.2) '' XT)) :
    varStar p γ XT ≤ nuStar p γ (γ + δ) XT := by
  refine le_csInf (hXT_ne.image _) ?_
  rintro _ ⟨z, hz, rfl⟩
  exact (csInf_le hbdd ⟨z, hz, rfl⟩).trans
    (finVaR_le_discRangeExp hp hγ0 (lt_add_of_pos_right γ hδ) hγδ1 z.2)

/-- Solving the RLT relaxation at shifted parameters `α̃ = α* + δ, γ̃ = γ* + δ'` with
`1 - γ̃ < p i` for all `i` yields a convex overestimate
`nuStar p α* γ* (jointPolytope A B c) ≤ rltStar p (α* + δ) (γ* + δ') A B c`. -/
theorem nuStar_le_rltStar_overestimate [Fintype ιk] [Fintype ιn] {p : ιn → ℝ} (hp : IsProbDist p)
    {α γ δ δ' : ℝ} (hα0 : 0 ≤ α) (hαγ : α < γ) (hγ1 : γ ≤ 1) (hδ : 0 ≤ δ) (hδ' : 0 ≤ δ')
    (hshift : α + δ < γ + δ') (hγ'1 : γ + δ' ≤ 1) (hmin : ∀ i, 1 - (γ + δ') < p i)
    {A : Matrix ιl ιk ℝ} {B : Matrix ιl ιn ℝ} {c : ιl → ℝ}
    (hXT_ne : (jointPolytope A B c).Nonempty)
    (hbdd : BddBelow ((fun z : (ιk → ℝ) × (ιn → ℝ) ↦ discRangeExp p α γ z.2) ''
      jointPolytope A B c)) :
    nuStar p α γ (jointPolytope A B c) ≤ rltStar p (α + δ) (γ + δ') A B c := by
  have hbdd' : BddBelow ((fun z : (ιk → ℝ) × (ιn → ℝ) ↦ discRangeExp p (α + δ) (γ + δ') z.2) ''
      jointPolytope A B c) := by
    obtain ⟨b, hb⟩ := hbdd
    exact ⟨b, by
      rintro _ ⟨z, hz, rfl⟩
      exact (hb ⟨z, hz, rfl⟩).trans
        (discRangeExp_le_of_shift hp hα0 hαγ hγ1 hδ hδ' hshift hγ'1 z.2)⟩
  rw [rltStar_eq_nuStar_of_lt_min_prob hp (add_nonneg hα0 hδ) hshift hγ'1 hmin hXT_ne hbdd']
  exact nuStar_le_of_shift hp hα0 hαγ hγ1 hδ hδ' hshift hγ'1 hXT_ne hbdd

/-- Solving the RLT relaxation at `(γ*, γ* + δ')` with `0 < δ'`, `γ* + δ' ≤ 1`, and
`1 - (γ* + δ') < p i` for all `i` yields a convex overestimate
`varStar p γ* (jointPolytope A B c) ≤ rltStar p γ* (γ* + δ') A B c`. -/
theorem varStar_le_rltStar_overestimate [Fintype ιk] [Fintype ιn] {p : ιn → ℝ} (hp : IsProbDist p)
    {γ δ' : ℝ} (hγ0 : 0 < γ) (hδ' : 0 < δ') (hγ'1 : γ + δ' ≤ 1)
    (hmin : ∀ i, 1 - (γ + δ') < p i) {A : Matrix ιl ιk ℝ} {B : Matrix ιl ιn ℝ} {c : ιl → ℝ}
    (hXT_ne : (jointPolytope A B c).Nonempty)
    (hbdd : BddBelow ((fun z : (ιk → ℝ) × (ιn → ℝ) ↦ finVaR p γ z.2) '' jointPolytope A B c)) :
    varStar p γ (jointPolytope A B c) ≤ rltStar p γ (γ + δ') A B c := by
  have hbdd' : BddBelow ((fun z : (ιk → ℝ) × (ιn → ℝ) ↦ discRangeExp p γ (γ + δ') z.2) ''
      jointPolytope A B c) := by
    obtain ⟨b, hb⟩ := hbdd
    exact ⟨b, by
      rintro _ ⟨z, hz, rfl⟩
      exact (hb ⟨z, hz, rfl⟩).trans
        (finVaR_le_discRangeExp hp hγ0 (lt_add_of_pos_right γ hδ') hγ'1 z.2)⟩
  rw [rltStar_eq_nuStar_of_lt_min_prob hp hγ0.le (lt_add_of_pos_right γ hδ') hγ'1 hmin hXT_ne
    hbdd']
  exact varStar_le_nuStar_of_gt hp hγ0 hδ' hγ'1 hXT_ne hbdd

/-- CVaR overestimation chain: for `0 ≤ α < γ < 1`,
`nuStar p α γ XT ≤ min finCVaR_α ≤ min finCVaR_γ`. -/
theorem nuStar_le_cvar_chain [Fintype ιn] [Nonempty ιn] {p : ιn → ℝ} (hp : IsProbDist p)
    {α γ : ℝ} (hα0 : 0 ≤ α) (hαγ : α < γ) (hγ1 : γ < 1) {XT : Set (XSpace × (ιn → ℝ))}
    (hXT_ne : XT.Nonempty)
    (hbdd : BddBelow ((fun z : XSpace × (ιn → ℝ) ↦ discRangeExp p α γ z.2) '' XT)) :
    nuStar p α γ XT ≤ sInf ((fun z : XSpace × (ιn → ℝ) ↦ finCVaR p α z.2) '' XT) ∧
      sInf ((fun z : XSpace × (ιn → ℝ) ↦ finCVaR p α z.2) '' XT) ≤
        sInf ((fun z : XSpace × (ιn → ℝ) ↦ finCVaR p γ z.2) '' XT) := by
  have hα1 : α < 1 := hαγ.trans hγ1
  have hbdd_α : BddBelow ((fun z : XSpace × (ιn → ℝ) ↦ finCVaR p α z.2) '' XT) := by
    obtain ⟨b, hb⟩ := hbdd
    refine ⟨b, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    calc b ≤ discRangeExp p α γ z.2 := hb ⟨z, hz, rfl⟩
      _ ≤ discRangeExp p α 1 z.2 := discRangeExp_mono_right hp hα0 hαγ hγ1.le le_rfl z.2
      _ = finCVaR p α z.2 := by
          rw [discRangeExp_def, discTailIntegral_one hp z.2, sub_zero,
            discTailIntegral_eq_mul_finCVaR hp ⟨hα0, hα1⟩ z.2,
            inv_mul_cancel_left₀ (sub_pos.mpr hα1).ne']
  have h1 : nuStar p α γ XT ≤ sInf ((fun z : XSpace × (ιn → ℝ) ↦ finCVaR p α z.2) '' XT) := by
    rw [← (nuStar_one_eq_sInf_finCVaR hp hα0 hα1 hXT_ne hbdd_α).1]
    exact nuStar_mono_right hp hα0 hαγ hγ1.le le_rfl hXT_ne hbdd
  have h2 : sInf ((fun z : XSpace × (ιn → ℝ) ↦ finCVaR p α z.2) '' XT) ≤
      sInf ((fun z : XSpace × (ιn → ℝ) ↦ finCVaR p γ z.2) '' XT) := by
    refine le_csInf (hXT_ne.image _) ?_
    rintro _ ⟨z, hz, rfl⟩
    calc sInf ((fun z' : XSpace × (ιn → ℝ) ↦ finCVaR p α z'.2) '' XT)
        ≤ finCVaR p α z.2 := csInf_le hbdd_α ⟨z, hz, rfl⟩
      _ = discUpperExp p α z.2 := (discUpperExp_eq_finCVaR hp ⟨hα0, hα1⟩ z.2).symm
      _ ≤ discUpperExp p γ z.2 := discUpperExp_mono hp hα0 hαγ hγ1 z.2
      _ = finCVaR p γ z.2 := discUpperExp_eq_finCVaR hp ⟨hα0.trans hαγ.le, hγ1⟩ z.2
  exact ⟨h1, h2⟩

end OverestimationBounds

/-! ### Alternating-minimization subroutines and LP attainment over `jointPolytope` -/

section SubroutinesAndLPAttainment

variable {XSpace ιl ιk ιn : Type*}

/-- Feasible set for the `(x, T, s, θ)` subproblem `Find-Xt(w')`: pairs `((x, T), (s, θ))` with
`(x, T) ∈ XT` and `(s, θ) ∈ stPolytope p T`. -/
def findXtFeasible (p : ιn → ℝ) (XT : Set (XSpace × (ιn → ℝ))) :
    Set ((XSpace × (ιn → ℝ)) × (ℝ × (ιn → ℝ))) :=
  {q | q.1 ∈ XT ∧ q.2 ∈ stPolytope p q.1.2}

/-- Unfolding identity for `findXtFeasible`. -/
lemma findXtFeasible_def (p : ιn → ℝ) (XT : Set (XSpace × (ιn → ℝ))) :
    findXtFeasible p XT = {q | q.1 ∈ XT ∧ q.2 ∈ stPolytope p q.1.2} :=
  rfl

/-- Membership characterization for `findXtFeasible`. -/
@[simp, grind =]
lemma mem_findXtFeasible_iff {p : ιn → ℝ} {XT : Set (XSpace × (ιn → ℝ))}
    {q : (XSpace × (ιn → ℝ)) × (ℝ × (ιn → ℝ))} :
    q ∈ findXtFeasible p XT ↔ q.1 ∈ XT ∧ q.2 ∈ stPolytope p q.1.2 :=
  Iff.rfl

/-- Objective function of the `(x, T, s, θ)` subproblem `Find-Xt(w')`. -/
noncomputable def findXtObj [Fintype ιn] (p : ιn → ℝ) (α γ : ℝ) (w' : ιn → ℝ)
    (q : (XSpace × (ιn → ℝ)) × (ℝ × (ιn → ℝ))) : ℝ :=
  dualInnerObj p α γ q.1.2 w' q.2.1 q.2.2

/-- Unfolding identity for `findXtObj`. -/
lemma findXtObj_def [Fintype ιn] (p : ιn → ℝ) (α γ : ℝ) (w' : ιn → ℝ)
    (q : (XSpace × (ιn → ℝ)) × (ℝ × (ιn → ℝ))) :
    findXtObj p α γ w' q = dualInnerObj p α γ q.1.2 w' q.2.1 q.2.2 :=
  rfl

/-- Optimal value $\nu_1(w')$ of the `(x, T, s, θ)` subproblem `Find-Xt(w')`. -/
noncomputable def findXtVal [Fintype ιn] (p : ιn → ℝ) (α γ : ℝ) (XT : Set (XSpace × (ιn → ℝ)))
    (w' : ιn → ℝ) : ℝ :=
  sInf (findXtObj p α γ w' '' findXtFeasible p XT)

/-- Unfolding identity for `findXtVal`. -/
lemma findXtVal_def [Fintype ιn] (p : ιn → ℝ) (α γ : ℝ) (XT : Set (XSpace × (ιn → ℝ)))
    (w' : ιn → ℝ) :
    findXtVal p α γ XT w' = sInf (findXtObj p α γ w' '' findXtFeasible p XT) :=
  rfl

/-- Feasible set for the `(s, θ, w')` subproblem `Find-W(x, T)`: pairs `((s, θ), w')` with
`(s, θ) ∈ stPolytope p T` and `w' ∈ weightPolytope p γ`. -/
def findWFeasible [Fintype ιn] (p : ιn → ℝ) (γ : ℝ) (T : ιn → ℝ) :
    Set ((ℝ × (ιn → ℝ)) × (ιn → ℝ)) :=
  {q | q.1 ∈ stPolytope p T ∧ q.2 ∈ weightPolytope p γ}

/-- Unfolding identity for `findWFeasible`. -/
lemma findWFeasible_def [Fintype ιn] (p : ιn → ℝ) (γ : ℝ) (T : ιn → ℝ) :
    findWFeasible p γ T = {q | q.1 ∈ stPolytope p T ∧ q.2 ∈ weightPolytope p γ} :=
  rfl

/-- Membership characterization for `findWFeasible`. -/
@[simp, grind =]
lemma mem_findWFeasible_iff [Fintype ιn] {p : ιn → ℝ} {γ : ℝ} {T : ιn → ℝ}
    {q : (ℝ × (ιn → ℝ)) × (ιn → ℝ)} :
    q ∈ findWFeasible p γ T ↔ q.1 ∈ stPolytope p T ∧ q.2 ∈ weightPolytope p γ :=
  Iff.rfl

/-- Objective function of the `(s, θ, w')` subproblem `Find-W(x, T)`. -/
noncomputable def findWObj [Fintype ιn] (p : ιn → ℝ) (α γ : ℝ) (T : ιn → ℝ)
    (q : (ℝ × (ιn → ℝ)) × (ιn → ℝ)) : ℝ :=
  dualInnerObj p α γ T q.2 q.1.1 q.1.2

/-- Unfolding identity for `findWObj`. -/
lemma findWObj_def [Fintype ιn] (p : ιn → ℝ) (α γ : ℝ) (T : ιn → ℝ)
    (q : (ℝ × (ιn → ℝ)) × (ιn → ℝ)) :
    findWObj p α γ T q = dualInnerObj p α γ T q.2 q.1.1 q.1.2 :=
  rfl

/-- Optimal value $\nu_2(T)$ of the `(s, θ, w')` subproblem `Find-W(x, T)`. -/
noncomputable def findWVal [Fintype ιn] (p : ιn → ℝ) (α γ : ℝ) (T : ιn → ℝ) : ℝ :=
  sInf (findWObj p α γ T '' findWFeasible p γ T)

/-- Unfolding identity for `findWVal`. -/
lemma findWVal_def [Fintype ιn] (p : ιn → ℝ) (α γ : ℝ) (T : ιn → ℝ) :
    findWVal p α γ T = sInf (findWObj p α γ T '' findWFeasible p γ T) :=
  rfl

/-- Exact evaluation and attainment for `Find-W(x, T)`: `findWVal p α γ T = discRangeExp p α γ T`
and it is attained on `findWFeasible p γ T`. -/
theorem findWVal_eq_discRangeExp [Fintype ιn] {p : ιn → ℝ} (hp : IsProbDist p) {α γ : ℝ}
    (hα0 : 0 ≤ α) (hαγ : α < γ) (hγ1 : γ ≤ 1) (T : ιn → ℝ) :
    findWVal p α γ T = discRangeExp p α γ T ∧
      ∃ q ∈ findWFeasible p γ T, findWObj p α γ T q = discRangeExp p α γ T := by
  have : Nonempty ιn := hp.nonempty
  obtain ⟨q₀, hq₀, w₀, hw₀, hatt⟩ := exists_dualInnerObj_optimal hp hα0 hαγ hγ1 T
  have heq : findWVal p α γ T = discRangeExp p α γ T := by
    rw [findWVal_def, discRangeExp_eq_sInf_dualInnerObj hp hα0 hαγ hγ1 T]
    congr 1
    ext v
    simp only [Set.mem_image, findWFeasible_def, findWObj_def, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨⟨q, w'⟩, ⟨hq, hw'⟩, rfl⟩
      exact ⟨q, hq, w', hw', rfl⟩
    · rintro ⟨q, hq, w', hw', rfl⟩
      exact ⟨(q, w'), ⟨hq, hw'⟩, rfl⟩
  exact ⟨heq, (q₀, w₀), ⟨hq₀, hw₀⟩, hatt⟩

/-- Unconditional attainment for free-variable inequality-form linear programs
`min {c ⬝ᵥ u | b ≤ M₀ *ᵥ u}` over `ℝ` by splitting `u = u⁺ - u⁻` and applying
`LinearProgramming.exists_isIneqPrimalOptimal_and_isIneqDualOptimal_of_bddBelow`. -/
private lemma exists_argmin_halfspace {R V : Type*} [Finite R] [Fintype V]
    (M₀ : Matrix R V ℝ) (b : R → ℝ) (c : V → ℝ)
    (hfeas : ∃ u : V → ℝ, ∀ r, b r ≤ (M₀ *ᵥ u) r)
    (hbdd : BddBelow ((c ⬝ᵥ ·) '' {u : V → ℝ | ∀ r, b r ≤ (M₀ *ᵥ u) r})) :
    ∃ u : V → ℝ, (∀ r, b r ≤ (M₀ *ᵥ u) r) ∧
      ∀ u', (∀ r, b r ≤ (M₀ *ᵥ u') r) → c ⬝ᵥ u ≤ c ⬝ᵥ u' := by
  have : Fintype R := Fintype.ofFinite R
  let M : Matrix R (V ⊕ V) ℝ := Matrix.of fun r k ↦
    match k with | .inl j => M₀ r j | .inr j => -M₀ r j
  let c' : V ⊕ V → ℝ := Sum.elim c (-c)
  let decode : (V ⊕ V → ℝ) → (V → ℝ) := fun v j ↦ v (.inl j) - v (.inr j)
  let enc : (V → ℝ) → (V ⊕ V → ℝ) := fun u ↦
    Sum.elim (fun j ↦ max (u j) 0) (fun j ↦ max (-u j) 0)
  have hM_mul : ∀ v : V ⊕ V → ℝ, ∀ r, (M *ᵥ v) r = (M₀ *ᵥ decode v) r := fun v r ↦ by
    simp only [M, decode, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.of_apply,
      neg_mul, mul_sub, Finset.sum_sub_distrib]
    simp only [Finset.sum_neg_distrib]
    ring
  have hc_dot : ∀ v : V ⊕ V → ℝ, c' ⬝ᵥ v = c ⬝ᵥ decode v := fun v ↦ by
    simp only [c', decode, dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
      Pi.neg_apply, neg_mul, Finset.sum_neg_distrib]
    have hsub : ∑ j : V, c j * (v (.inl j) - v (.inr j)) =
        ∑ j : V, (c j * v (.inl j) - c j * v (.inr j)) :=
      Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hsub, Finset.sum_sub_distrib, sub_eq_add_neg]
  have henc_dec : ∀ u : V → ℝ, decode (enc u) = u := fun u ↦ by
    ext j
    dsimp only [decode, enc, Sum.elim_inl, Sum.elim_inr]
    rcases le_total 0 (u j) with hj | hj
    · rw [max_eq_left hj, max_eq_right (neg_nonpos.mpr hj), sub_zero]
    · rw [max_eq_right hj, max_eq_left (neg_nonneg.mpr hj), zero_sub, neg_neg]
  have henc_feas : ∀ u : V → ℝ, (∀ r, b r ≤ (M₀ *ᵥ u) r) →
      LinearProgramming.IsIneqPrimalFeasible M b (enc u) := fun u hu ↦ by
    refine ⟨fun r ↦ ?_, Sum.rec (fun j ↦ le_max_right _ _) (fun j ↦ le_max_right _ _)⟩
    rw [hM_mul, henc_dec]
    exact hu r
  have hdec_feas : ∀ v : V ⊕ V → ℝ, LinearProgramming.IsIneqPrimalFeasible M b v →
      ∀ r, b r ≤ (M₀ *ᵥ decode v) r := fun v hv r ↦ by
    rw [← hM_mul]
    exact hv.le_mulVec r
  obtain ⟨u₀, hu₀⟩ := hfeas
  obtain ⟨δ, hδ⟩ := hbdd
  have hbdd' : BddBelow ((c' ⬝ᵥ ·) '' {v : V ⊕ V → ℝ |
      LinearProgramming.IsIneqPrimalFeasible M b v}) := by
    refine ⟨δ, ?_⟩
    rintro _ ⟨v, hv, rfl⟩
    dsimp only
    rw [hc_dot]
    exact hδ ⟨decode v, hdec_feas v hv, rfl⟩
  obtain ⟨vOpt, _, hvOpt, _⟩ :=
    LinearProgramming.exists_isIneqPrimalOptimal_and_isIneqDualOptimal_of_bddBelow
      ⟨enc u₀, henc_feas u₀ hu₀⟩ hbdd'
  refine ⟨decode vOpt, hdec_feas vOpt hvOpt.isIneqPrimalFeasible, fun u' hu' ↦ ?_⟩
  have hle := hvOpt.le_dotProduct (henc_feas u' hu')
  rw [hc_dot, hc_dot, henc_dec] at hle
  exact hle

private abbrev FindXtRow (ιl ιn : Type*) := ιl ⊕ ιn ⊕ ιn
private abbrev FindXtVar (ιk ιn : Type*) := ιk ⊕ ιn ⊕ Unit ⊕ ιn

private noncomputable def findXtMatrix [DecidableEq ιn] (p : ιn → ℝ) (A : Matrix ιl ιk ℝ)
    (B : Matrix ιl ιn ℝ) : Matrix (FindXtRow ιl ιn) (FindXtVar ιk ιn) ℝ :=
  Matrix.of fun r v ↦
    match r, v with
    | .inl r₀, .inl l => -A r₀ l
    | .inl r₀, .inr (.inl i) => -B r₀ i
    | .inl _, .inr (.inr _) => 0
    | .inr (.inl i), .inr (.inl j) => if j = i then -p i else 0
    | .inr (.inl i), .inr (.inr (.inl ())) => p i
    | .inr (.inl i), .inr (.inr (.inr j)) => if j = i then 1 else 0
    | .inr (.inl _), .inl _ => 0
    | .inr (.inr i), .inr (.inr (.inr j)) => if j = i then 1 else 0
    | .inr (.inr _), _ => 0

private def findXtRhs (c : ιl → ℝ) : FindXtRow ιl ιn → ℝ
  | .inl r₀ => -c r₀
  | .inr _ => 0

private noncomputable def findXtCost (p : ιn → ℝ) (α γ : ℝ) (w' : ιn → ℝ) :
    FindXtVar ιk ιn → ℝ
  | .inl _ => 0
  | .inr (.inl i) => -(γ - α)⁻¹ * p i * w' i
  | .inr (.inr (.inl ())) => (γ - α)⁻¹ * (1 - α)
  | .inr (.inr (.inr _)) => (γ - α)⁻¹

private def packFindXtVar (q : ((ιk → ℝ) × (ιn → ℝ)) × (ℝ × (ιn → ℝ))) :
    FindXtVar ιk ιn → ℝ
  | .inl l => q.1.1 l
  | .inr (.inl i) => q.1.2 i
  | .inr (.inr (.inl ())) => q.2.1
  | .inr (.inr (.inr i)) => q.2.2 i

private def unpackFindXtVar (u : FindXtVar ιk ιn → ℝ) :
    ((ιk → ℝ) × (ιn → ℝ)) × (ℝ × (ιn → ℝ)) :=
  ((fun l ↦ u (.inl l), fun i ↦ u (.inr (.inl i))),
    (u (.inr (.inr (.inl ()))), fun i ↦ u (.inr (.inr (.inr i)))))

private lemma unpack_pack_findXtVar (q : ((ιk → ℝ) × (ιn → ℝ)) × (ℝ × (ιn → ℝ))) :
    unpackFindXtVar (packFindXtVar q) = q := by
  rcases q with ⟨⟨x, T⟩, ⟨s, θ⟩⟩
  rfl

private lemma findXtMatrix_feas_iff [Fintype ιk] [Fintype ιn] [DecidableEq ιn]
    {p : ιn → ℝ} {A : Matrix ιl ιk ℝ} {B : Matrix ιl ιn ℝ} {c : ιl → ℝ}
    (u : FindXtVar ιk ιn → ℝ) :
    (∀ r, findXtRhs c r ≤ (findXtMatrix p A B *ᵥ u) r) ↔
      unpackFindXtVar u ∈ findXtFeasible p (jointPolytope A B c) := by
  have hrow1 : ∀ r₀ : ιl,
      (findXtMatrix p A B *ᵥ u) (.inl r₀) =
        -(A *ᵥ (unpackFindXtVar u).1.1 + B *ᵥ (unpackFindXtVar u).1.2) r₀ := fun r₀ ↦ by
    simp only [findXtMatrix, unpackFindXtVar, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
      Matrix.of_apply, Pi.add_apply, zero_mul, Finset.sum_const_zero, add_zero, neg_mul,
      Finset.sum_neg_distrib]
    ring
  have hrow2 : ∀ i : ιn,
      (findXtMatrix p A B *ᵥ u) (.inr (.inl i)) =
        (unpackFindXtVar u).2.2 i + (unpackFindXtVar u).2.1 * p i -
          p i * (unpackFindXtVar u).1.2 i := fun i ↦ by
    simp only [findXtMatrix, unpackFindXtVar, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
      Fintype.sum_unique, Matrix.of_apply, zero_mul, Finset.sum_const_zero, zero_add, ite_mul,
      one_mul, neg_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    ring
  have hrow3 : ∀ i : ιn,
      (findXtMatrix p A B *ᵥ u) (.inr (.inr i)) = (unpackFindXtVar u).2.2 i := fun i ↦ by
    simp only [findXtMatrix, unpackFindXtVar, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
      Matrix.of_apply, zero_mul, Finset.sum_const_zero, zero_add, ite_mul, one_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [mem_findXtFeasible_iff, mem_jointPolytope_iff, mem_stPolytope_iff]
  constructor
  · intro h
    refine ⟨fun r₀ ↦ ?_, ⟨fun i ↦ ?_, fun i ↦ ?_⟩⟩
    · have hr := h (.inl r₀)
      rw [findXtRhs, hrow1] at hr
      linarith
    · have hi := h (.inr (.inl i))
      rw [findXtRhs, hrow2] at hi
      linarith
    · have hi := h (.inr (.inr i))
      rw [findXtRhs, hrow3] at hi
      exact hi
  · rintro ⟨hXT, hst1, hst2⟩ (r₀ | i | i)
    · rw [findXtRhs, hrow1]; exact neg_le_neg (hXT r₀)
    · rw [findXtRhs, hrow2]; linarith [hst1 i]
    · rw [findXtRhs, hrow3]; exact hst2 i

private lemma findXtCost_dotProduct [Fintype ιk] [Fintype ιn] (p : ιn → ℝ) (α γ : ℝ)
    (w' : ιn → ℝ) (u : FindXtVar ιk ιn → ℝ) :
    findXtCost p α γ w' ⬝ᵥ u = findXtObj p α γ w' (unpackFindXtVar u) := by
  simp only [findXtCost, findXtObj_def, dualInnerObj_def, unpackFindXtVar, dotProduct,
    Fintype.sum_sum_type, zero_mul, Finset.sum_const_zero, zero_add, Finset.univ_unique,
    PUnit.default_eq_unit, Finset.sum_singleton]
  have h1 : ∑ i : ιn, -(γ - α)⁻¹ * p i * w' i * u (.inr (.inl i)) =
      -(γ - α)⁻¹ * ∑ i : ιn, u (.inr (.inl i)) * p i * w' i := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  have h2 : ∑ i : ιn, (γ - α)⁻¹ * u (.inr (.inr (.inr i))) =
      (γ - α)⁻¹ * ∑ i : ιn, u (.inr (.inr (.inr i))) :=
    (Finset.mul_sum _ _ _).symm
  rw [h1, h2]
  ring

private lemma discRangeExp_le_findXtObj [Fintype ιn] {p : ιn → ℝ} (hp : IsProbDist p)
    {α γ : ℝ} (hα0 : 0 ≤ α) (hαγ : α < γ) (hγ1 : γ ≤ 1) {XT : Set (XSpace × (ιn → ℝ))}
    {w' : ιn → ℝ} (hw' : w' ∈ weightPolytope p γ)
    {q : (XSpace × (ιn → ℝ)) × (ℝ × (ιn → ℝ))} (hq : q ∈ findXtFeasible p XT) :
    discRangeExp p α γ q.1.2 ≤ findXtObj p α γ w' q := by
  have hle : discRangeExp p α γ q.1.2 ≤ bilinearObj p α γ (q.1, q.2, w') :=
    @discRangeExp_le_bilinearObj XSpace ιn _ p hp α γ hα0 hαγ hγ1 XT
      (q.1, q.2, w') ⟨hq.1, hq.2, hw'⟩
  rwa [findXtObj_def, ← bilinearObj_def (ψ := (q.1, q.2, w'))]

/-- LP attainment for `Find-Xt(w')` over `jointPolytope A B c`: whenever `w' ∈ weightPolytope p γ`,
`jointPolytope A B c` is nonempty, and `discRangeExp p α γ` is bounded below on it,
`findXtObj p α γ w'` attains its minimum on `findXtFeasible p (jointPolytope A B c)`. -/
theorem exists_findXt_optimal [Finite ιl] [Fintype ιk] [Fintype ιn] {p : ιn → ℝ}
    (hp : IsProbDist p) {α γ : ℝ} (hα0 : 0 ≤ α) (hαγ : α < γ) (hγ1 : γ ≤ 1)
    {A : Matrix ιl ιk ℝ} {B : Matrix ιl ιn ℝ} {c : ιl → ℝ}
    (hXT_ne : (jointPolytope A B c).Nonempty)
    (hbdd : BddBelow ((fun z : (ιk → ℝ) × (ιn → ℝ) ↦ discRangeExp p α γ z.2) ''
      jointPolytope A B c))
    {w' : ιn → ℝ} (hw' : w' ∈ weightPolytope p γ) :
    ∃ q ∈ findXtFeasible p (jointPolytope A B c),
      findXtObj p α γ w' q = findXtVal p α γ (jointPolytope A B c) w' ∧
      ∀ q' ∈ findXtFeasible p (jointPolytope A B c),
        findXtObj p α γ w' q ≤ findXtObj p α γ w' q' := by
  classical
  obtain ⟨z₀, hz₀⟩ := hXT_ne
  obtain ⟨q₀, hq₀⟩ := nonempty_stPolytope p z₀.2
  have hlow : ∀ q' ∈ findXtFeasible p (jointPolytope A B c),
      nuStar p α γ (jointPolytope A B c) ≤ findXtObj p α γ w' q' := fun q' hq' ↦
    (csInf_le hbdd ⟨q'.1, hq'.1, rfl⟩).trans
      (discRangeExp_le_findXtObj hp hα0 hαγ hγ1 hw' hq')
  let M := findXtMatrix p A B
  let b : FindXtRow ιl ιn → ℝ := findXtRhs c
  let cost : FindXtVar ιk ιn → ℝ := findXtCost p α γ w'
  have hfeas : ∃ u : FindXtVar ιk ιn → ℝ, ∀ r, b r ≤ (M *ᵥ u) r := by
    refine ⟨packFindXtVar (z₀, q₀), ?_⟩
    change ∀ r, findXtRhs c r ≤ (findXtMatrix p A B *ᵥ packFindXtVar (z₀, q₀)) r
    rw [findXtMatrix_feas_iff, unpack_pack_findXtVar]
    exact ⟨hz₀, hq₀⟩
  have hbdd_u : BddBelow ((cost ⬝ᵥ ·) ''
      {u : FindXtVar ιk ιn → ℝ | ∀ r, b r ≤ (M *ᵥ u) r}) := by
    refine ⟨nuStar p α γ (jointPolytope A B c), ?_⟩
    rintro _ ⟨u, hu, rfl⟩
    dsimp only
    change nuStar p α γ (jointPolytope A B c) ≤ findXtCost p α γ w' ⬝ᵥ u
    rw [findXtCost_dotProduct]
    exact hlow _ ((findXtMatrix_feas_iff u).mp hu)
  obtain ⟨uOpt, huOpt, hmin⟩ := exists_argmin_halfspace M b cost hfeas hbdd_u
  have hqOpt : unpackFindXtVar uOpt ∈ findXtFeasible p (jointPolytope A B c) :=
    (findXtMatrix_feas_iff uOpt).mp huOpt
  have hmin_q : ∀ q' ∈ findXtFeasible p (jointPolytope A B c),
      findXtObj p α γ w' (unpackFindXtVar uOpt) ≤ findXtObj p α γ w' q' := fun q' hq' ↦ by
    have hq'_u : ∀ r, b r ≤ (M *ᵥ packFindXtVar q') r :=
      (findXtMatrix_feas_iff (packFindXtVar q')).mpr (by rw [unpack_pack_findXtVar]; exact hq')
    calc findXtObj p α γ w' (unpackFindXtVar uOpt)
        = cost ⬝ᵥ uOpt := (findXtCost_dotProduct _ _ _ _ _).symm
      _ ≤ cost ⬝ᵥ packFindXtVar q' := hmin (packFindXtVar q') hq'_u
      _ = findXtObj p α γ w' q' := by
          change findXtCost p α γ w' ⬝ᵥ packFindXtVar q' = _
          rw [findXtCost_dotProduct, unpack_pack_findXtVar]
  have hval : findXtObj p α γ w' (unpackFindXtVar uOpt) =
      findXtVal p α γ (jointPolytope A B c) w' := by
    have hleast : IsLeast (findXtObj p α γ w' '' findXtFeasible p (jointPolytope A B c))
        (findXtObj p α γ w' (unpackFindXtVar uOpt)) :=
      ⟨⟨unpackFindXtVar uOpt, hqOpt, rfl⟩, by
        rintro _ ⟨q', hq', rfl⟩; exact hmin_q q' hq'⟩
    exact hleast.csInf_eq.symm
  exact ⟨unpackFindXtVar uOpt, hqOpt, hval, hmin_q⟩

/-- Unconditional CVaR attainment over `jointPolytope A B c`: whenever `jointPolytope A B c` is
nonempty and `finCVaR p α` is bounded below on it (`0 ≤ α < 1`), the infimum is attained by some
`(x₀, T₀) ∈ jointPolytope`. -/
theorem exists_cvar_optimal [Finite ιl] [Fintype ιk] [Fintype ιn] [Nonempty ιn] {p : ιn → ℝ}
    (hp : IsProbDist p) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    {A : Matrix ιl ιk ℝ} {B : Matrix ιl ιn ℝ} {c : ιl → ℝ}
    (hXT_ne : (jointPolytope A B c).Nonempty)
    (hbdd : BddBelow ((fun z : (ιk → ℝ) × (ιn → ℝ) ↦ finCVaR p α z.2) ''
      jointPolytope A B c)) :
    ∃ z ∈ jointPolytope A B c,
      finCVaR p α z.2 = sInf ((fun z' : (ιk → ℝ) × (ιn → ℝ) ↦ finCVaR p α z'.2) ''
        jointPolytope A B c) := by
  have hbdd_disc : BddBelow ((fun z : (ιk → ℝ) × (ιn → ℝ) ↦ discRangeExp p α 1 z.2) ''
      jointPolytope A B c) := by
    obtain ⟨b, hb⟩ := hbdd
    refine ⟨b, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    have hdisc : discRangeExp p α 1 z.2 = finCVaR p α z.2 := by
      rw [discRangeExp_def, discTailIntegral_one hp z.2, sub_zero,
        discTailIntegral_eq_mul_finCVaR hp ⟨hα0, hα1⟩ z.2,
        inv_mul_cancel_left₀ (sub_pos.mpr hα1).ne']
    dsimp only
    rw [hdisc]
    exact hb ⟨z, hz, rfl⟩
  have h0_mem : (0 : ιn → ℝ) ∈ weightPolytope p 1 :=
    ⟨fun _ ↦ ⟨le_rfl, zero_le_one⟩, by simp⟩
  obtain ⟨qOpt, hqOpt, _, hmin⟩ :=
    exists_findXt_optimal hp hα0 hα1 le_rfl hXT_ne hbdd_disc h0_mem
  have hopt_le : findXtObj p α 1 0 qOpt ≤
      sInf ((fun z' : (ιk → ℝ) × (ιn → ℝ) ↦ finCVaR p α z'.2) '' jointPolytope A B c) := by
    refine le_csInf (hXT_ne.image _) ?_
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨_, _, q, hq, _, hD⟩ := exists_optimal_discTailIntegral hp ⟨hα0, hα1.le⟩ z.2
    have hval : findXtObj p α 1 0 (z, q) = finCVaR p α z.2 := by
      rw [findXtObj_def, dualInnerObj_def]
      simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero, sub_zero]
      rw [hD, discTailIntegral_eq_mul_finCVaR hp ⟨hα0, hα1⟩ z.2,
        inv_mul_cancel_left₀ (sub_pos.mpr hα1).ne']
    exact (hmin (z, q) ⟨hz, hq⟩).trans_eq hval
  have hle_opt : finCVaR p α qOpt.1.2 ≤ findXtObj p α 1 0 qOpt := by
    have hdisc : finCVaR p α qOpt.1.2 = discRangeExp p α 1 qOpt.1.2 := by
      rw [discRangeExp_def, discTailIntegral_one hp qOpt.1.2, sub_zero,
        discTailIntegral_eq_mul_finCVaR hp ⟨hα0, hα1⟩ qOpt.1.2,
        inv_mul_cancel_left₀ (sub_pos.mpr hα1).ne']
    rw [hdisc]
    exact discRangeExp_le_findXtObj hp hα0 hα1 le_rfl h0_mem hqOpt
  have hsInf_le : sInf ((fun z' : (ιk → ℝ) × (ιn → ℝ) ↦ finCVaR p α z'.2) ''
      jointPolytope A B c) ≤ finCVaR p α qOpt.1.2 :=
    csInf_le hbdd ⟨qOpt.1, hqOpt.1, rfl⟩
  exact ⟨qOpt.1, hqOpt.1, le_antisymm (hle_opt.trans hopt_le) hsInf_le⟩

end SubroutinesAndLPAttainment

/-! ### Repaired alternating minimization and finite termination -/

section Algorithm2AndProp7

variable {ιl ιk ιn : Type*}

/-- Lower boundedness of `finCVaR p α` on `XT` inherited from `discRangeExp p α γ`. -/
lemma bddBelow_cvar_of_bddBelow_discRangeExp [Fintype ιn] [Nonempty ιn] {XSpace : Type*}
    {p : ιn → ℝ} (hp : IsProbDist p) {α γ : ℝ} (hα0 : 0 ≤ α) (hαγ : α < γ) (hγ1 : γ ≤ 1)
    {XT : Set (XSpace × (ιn → ℝ))}
    (hbdd : BddBelow ((fun z : XSpace × (ιn → ℝ) ↦ discRangeExp p α γ z.2) '' XT)) :
    BddBelow ((fun z : XSpace × (ιn → ℝ) ↦ finCVaR p α z.2) '' XT) := by
  have hα1 : α < 1 := hαγ.trans_le hγ1
  obtain ⟨b, hb⟩ := hbdd
  refine ⟨b, ?_⟩
  rintro _ ⟨z, hz, rfl⟩
  calc b ≤ discRangeExp p α γ z.2 := hb ⟨z, hz, rfl⟩
    _ ≤ discRangeExp p α 1 z.2 := discRangeExp_mono_right hp hα0 hαγ hγ1 le_rfl z.2
    _ = finCVaR p α z.2 := by
        rw [discRangeExp_def, discTailIntegral_one hp z.2, sub_zero,
          discTailIntegral_eq_mul_finCVaR hp ⟨hα0, hα1⟩ z.2,
          inv_mul_cancel_left₀ (sub_pos.mpr hα1).ne']

/-- Chosen initial CVaR-optimal pair `(x₀, T₀) ∈ jointPolytope A B c` for alternating
minimization. -/
noncomputable def chooseCvarOpt [Finite ιl] [Fintype ιk] [Fintype ιn] [Nonempty ιn]
    {p : ιn → ℝ} (hp : IsProbDist p) {α γ : ℝ} (hα0 : 0 ≤ α) (hαγ : α < γ) (hγ1 : γ ≤ 1)
    {A : Matrix ιl ιk ℝ} {B : Matrix ιl ιn ℝ} {c : ιl → ℝ}
    (hXT_ne : (jointPolytope A B c).Nonempty)
    (hbdd : BddBelow ((fun z : (ιk → ℝ) × (ιn → ℝ) ↦ discRangeExp p α γ z.2) ''
      jointPolytope A B c)) : (ιk → ℝ) × (ιn → ℝ) :=
  (exists_cvar_optimal hp hα0 (hαγ.trans_le hγ1) hXT_ne
    (bddBelow_cvar_of_bddBelow_discRangeExp hp hα0 hαγ hγ1 hbdd)).choose

/-- Feasibility and optimality specification for `chooseCvarOpt`. -/
lemma chooseCvarOpt_spec [Finite ιl] [Fintype ιk] [Fintype ιn] [Nonempty ιn]
    {p : ιn → ℝ} (hp : IsProbDist p) {α γ : ℝ} (hα0 : 0 ≤ α) (hαγ : α < γ) (hγ1 : γ ≤ 1)
    {A : Matrix ιl ιk ℝ} {B : Matrix ιl ιn ℝ} {c : ιl → ℝ}
    (hXT_ne : (jointPolytope A B c).Nonempty)
    (hbdd : BddBelow ((fun z : (ιk → ℝ) × (ιn → ℝ) ↦ discRangeExp p α γ z.2) ''
      jointPolytope A B c)) :
    let z := chooseCvarOpt hp hα0 hαγ hγ1 hXT_ne hbdd
    z ∈ jointPolytope A B c ∧
      finCVaR p α z.2 = sInf ((fun z' : (ιk → ℝ) × (ιn → ℝ) ↦ finCVaR p α z'.2) ''
        jointPolytope A B c) :=
  (exists_cvar_optimal hp hα0 (hαγ.trans_le hγ1) hXT_ne
    (bddBelow_cvar_of_bddBelow_discRangeExp hp hα0 hαγ hγ1 hbdd)).choose_spec

/-- Chosen optimal `(s, θ, w')` iterate returned by `Find-W(x, T)`. -/
noncomputable def chooseFindW [Fintype ιn] {p : ιn → ℝ} (hp : IsProbDist p)
    {α γ : ℝ} (hα0 : 0 ≤ α) (hαγ : α < γ) (hγ1 : γ ≤ 1) (T : ιn → ℝ) :
    (ℝ × (ιn → ℝ)) × (ιn → ℝ) :=
  (findWVal_eq_discRangeExp hp hα0 hαγ hγ1 T).2.choose

/-- Feasibility and optimality specification for `chooseFindW`. -/
lemma chooseFindW_spec [Fintype ιn] {p : ιn → ℝ} (hp : IsProbDist p)
    {α γ : ℝ} (hα0 : 0 ≤ α) (hαγ : α < γ) (hγ1 : γ ≤ 1) (T : ιn → ℝ) :
    let q := chooseFindW hp hα0 hαγ hγ1 T
    q ∈ findWFeasible p γ T ∧ findWObj p α γ T q = discRangeExp p α γ T :=
  (findWVal_eq_discRangeExp hp hα0 hαγ hγ1 T).2.choose_spec

/-- Chosen optimal `((x, T), (s, θ))` iterate returned by `Find-Xt(w')`. -/
noncomputable def chooseFindXt [Finite ιl] [Fintype ιk] [Fintype ιn] {p : ιn → ℝ}
    (hp : IsProbDist p) {α γ : ℝ} (hα0 : 0 ≤ α) (hαγ : α < γ) (hγ1 : γ ≤ 1)
    {A : Matrix ιl ιk ℝ} {B : Matrix ιl ιn ℝ} {c : ιl → ℝ}
    (hXT_ne : (jointPolytope A B c).Nonempty)
    (hbdd : BddBelow ((fun z : (ιk → ℝ) × (ιn → ℝ) ↦ discRangeExp p α γ z.2) ''
      jointPolytope A B c)) {w' : ιn → ℝ} (hw' : w' ∈ weightPolytope p γ) :
    ((ιk → ℝ) × (ιn → ℝ)) × (ℝ × (ιn → ℝ)) :=
  (exists_findXt_optimal hp hα0 hαγ hγ1 hXT_ne hbdd hw').choose

/-- Feasibility and optimality specification for `chooseFindXt`. -/
lemma chooseFindXt_spec [Finite ιl] [Fintype ιk] [Fintype ιn] {p : ιn → ℝ}
    (hp : IsProbDist p) {α γ : ℝ} (hα0 : 0 ≤ α) (hαγ : α < γ) (hγ1 : γ ≤ 1)
    {A : Matrix ιl ιk ℝ} {B : Matrix ιl ιn ℝ} {c : ιl → ℝ}
    (hXT_ne : (jointPolytope A B c).Nonempty)
    (hbdd : BddBelow ((fun z : (ιk → ℝ) × (ιn → ℝ) ↦ discRangeExp p α γ z.2) ''
      jointPolytope A B c)) {w' : ιn → ℝ} (hw' : w' ∈ weightPolytope p γ) :
    let q := chooseFindXt hp hα0 hαγ hγ1 hXT_ne hbdd hw'
    q ∈ findXtFeasible p (jointPolytope A B c) ∧
      findXtObj p α γ w' q = findXtVal p α γ (jointPolytope A B c) w' :=
  ⟨(exists_findXt_optimal hp hα0 hαγ hγ1 hXT_ne hbdd hw').choose_spec.1,
    (exists_findXt_optimal hp hα0 hαγ hγ1 hXT_ne hbdd hw').choose_spec.2.1⟩

/-- Round `k` iterate `(x*_k, T*_k, w'*_k)` of repaired alternating minimization, initializing
`(x*_0, T*_0)` at a `finCVaR p α` minimizer and alternating `Find-W` and `Find-Xt`. -/
noncomputable def altMinRound [Finite ιl] [Fintype ιk] [Fintype ιn] {p : ιn → ℝ}
    (hp : IsProbDist p) {α γ : ℝ} (hα0 : 0 ≤ α) (hαγ : α < γ) (hγ1 : γ ≤ 1)
    {A : Matrix ιl ιk ℝ} {B : Matrix ιl ιn ℝ} {c : ιl → ℝ}
    (hXT_ne : (jointPolytope A B c).Nonempty)
    (hbdd : BddBelow ((fun z : (ιk → ℝ) × (ιn → ℝ) ↦ discRangeExp p α γ z.2) ''
      jointPolytope A B c)) :
    ℕ → ((ιk → ℝ) × (ιn → ℝ)) × {w' : ιn → ℝ // w' ∈ weightPolytope p γ}
  | 0 =>
    let _ : Nonempty ιn := hp.nonempty
    let z₀ := chooseCvarOpt hp hα0 hαγ hγ1 hXT_ne hbdd
    let q₀ := chooseFindW hp hα0 hαγ hγ1 z₀.2
    (z₀, ⟨q₀.2, (chooseFindW_spec hp hα0 hαγ hγ1 z₀.2).1.2⟩)
  | k + 1 =>
    let prev := altMinRound hp hα0 hαγ hγ1 hXT_ne hbdd k
    let qxt := chooseFindXt hp hα0 hαγ hγ1 hXT_ne hbdd prev.2.2
    let z' := qxt.1
    let qw := chooseFindW hp hα0 hαγ hγ1 z'.2
    (z', ⟨qw.2, (chooseFindW_spec hp hα0 hαγ hγ1 z'.2).1.2⟩)

/-- Feasibility of every round iterate `altMinRound k` in `jointPolytope A B c`. -/
lemma altMinRound_mem_jointPolytope [Finite ιl] [Fintype ιk] [Fintype ιn] {p : ιn → ℝ}
    (hp : IsProbDist p) {α γ : ℝ} (hα0 : 0 ≤ α) (hαγ : α < γ) (hγ1 : γ ≤ 1)
    {A : Matrix ιl ιk ℝ} {B : Matrix ιl ιn ℝ} {c : ιl → ℝ}
    (hXT_ne : (jointPolytope A B c).Nonempty)
    (hbdd : BddBelow ((fun z : (ιk → ℝ) × (ιn → ℝ) ↦ discRangeExp p α γ z.2) ''
      jointPolytope A B c)) (k : ℕ) :
    (altMinRound hp hα0 hαγ hγ1 hXT_ne hbdd k).1 ∈ jointPolytope A B c := by
  have : Nonempty ιn := hp.nonempty
  cases k with
  | zero => exact (chooseCvarOpt_spec hp hα0 hαγ hγ1 hXT_ne hbdd).1
  | succ k =>
    exact (chooseFindXt_spec hp hα0 hαγ hγ1 hXT_ne hbdd
      (altMinRound hp hα0 hαγ hγ1 hXT_ne hbdd k).2.2).1.1

/-- Objective sequence `{ν_m}_{m ≥ 0}` of repaired alternating minimization: `ν₀ = min CVaR_α`,
`ν_{2k+1} = Find-W(x*_k, T*_k)`, and `ν_{2k+2} = Find-Xt(w'*_k)`. -/
noncomputable def altMinVal [Finite ιl] [Fintype ιk] [Fintype ιn] {p : ιn → ℝ}
    (hp : IsProbDist p) {α γ : ℝ} (hα0 : 0 ≤ α) (hαγ : α < γ) (hγ1 : γ ≤ 1)
    {A : Matrix ιl ιk ℝ} {B : Matrix ιl ιn ℝ} {c : ιl → ℝ}
    (hXT_ne : (jointPolytope A B c).Nonempty)
    (hbdd : BddBelow ((fun z : (ιk → ℝ) × (ιn → ℝ) ↦ discRangeExp p α γ z.2) ''
      jointPolytope A B c)) (m : ℕ) : ℝ :=
  if m % 2 = 0 then
    match m / 2 with
    | 0 =>
      let _ : Nonempty ιn := hp.nonempty
      finCVaR p α (altMinRound hp hα0 hαγ hγ1 hXT_ne hbdd 0).1.2
    | k + 1 =>
      findXtVal p α γ (jointPolytope A B c)
        (altMinRound hp hα0 hαγ hγ1 hXT_ne hbdd k).2.1
  else
    findWVal p α γ (altMinRound hp hα0 hαγ hγ1 hXT_ne hbdd (m / 2)).1.2

/-- Initial value `altMinVal 0 = min_{(x, T) ∈ XT} finCVaR p α T`. -/
lemma altMinVal_zero [Finite ιl] [Fintype ιk] [Fintype ιn] [Nonempty ιn] {p : ιn → ℝ}
    (hp : IsProbDist p) {α γ : ℝ} (hα0 : 0 ≤ α) (hαγ : α < γ) (hγ1 : γ ≤ 1)
    {A : Matrix ιl ιk ℝ} {B : Matrix ιl ιn ℝ} {c : ιl → ℝ}
    (hXT_ne : (jointPolytope A B c).Nonempty)
    (hbdd : BddBelow ((fun z : (ιk → ℝ) × (ιn → ℝ) ↦ discRangeExp p α γ z.2) ''
      jointPolytope A B c)) :
    altMinVal hp hα0 hαγ hγ1 hXT_ne hbdd 0 =
      sInf ((fun z : (ιk → ℝ) × (ιn → ℝ) ↦ finCVaR p α z.2) '' jointPolytope A B c) := by
  simpa [altMinVal, altMinRound] using (chooseCvarOpt_spec hp hα0 hαγ hγ1 hXT_ne hbdd).2

/-- Odd-index evaluation `altMinVal (2 * k + 1) = discRangeExp p α γ T*_k`. -/
lemma altMinVal_two_mul_add_one [Finite ιl] [Fintype ιk] [Fintype ιn] {p : ιn → ℝ}
    (hp : IsProbDist p) {α γ : ℝ} (hα0 : 0 ≤ α) (hαγ : α < γ) (hγ1 : γ ≤ 1)
    {A : Matrix ιl ιk ℝ} {B : Matrix ιl ιn ℝ} {c : ιl → ℝ}
    (hXT_ne : (jointPolytope A B c).Nonempty)
    (hbdd : BddBelow ((fun z : (ιk → ℝ) × (ιn → ℝ) ↦ discRangeExp p α γ z.2) ''
      jointPolytope A B c)) (k : ℕ) :
    altMinVal hp hα0 hαγ hγ1 hXT_ne hbdd (2 * k + 1) =
      discRangeExp p α γ (altMinRound hp hα0 hαγ hγ1 hXT_ne hbdd k).1.2 := by
  have hm : (2 * k + 1) % 2 = 1 := by omega
  have hd : (2 * k + 1) / 2 = k := by omega
  simp only [altMinVal, hm, Nat.one_ne_zero, ↓reduceIte, hd]
  exact (findWVal_eq_discRangeExp hp hα0 hαγ hγ1 _).1

/-- Even positive-index evaluation `altMinVal (2 * (k + 1)) = findXtVal ... (w'*_k)`. -/
lemma altMinVal_two_mul_succ [Finite ιl] [Fintype ιk] [Fintype ιn] {p : ιn → ℝ}
    (hp : IsProbDist p) {α γ : ℝ} (hα0 : 0 ≤ α) (hαγ : α < γ) (hγ1 : γ ≤ 1)
    {A : Matrix ιl ιk ℝ} {B : Matrix ιl ιn ℝ} {c : ιl → ℝ}
    (hXT_ne : (jointPolytope A B c).Nonempty)
    (hbdd : BddBelow ((fun z : (ιk → ℝ) × (ιn → ℝ) ↦ discRangeExp p α γ z.2) ''
      jointPolytope A B c)) (k : ℕ) :
    altMinVal hp hα0 hαγ hγ1 hXT_ne hbdd (2 * (k + 1)) =
      findXtVal p α γ (jointPolytope A B c)
        (altMinRound hp hα0 hαγ hγ1 hXT_ne hbdd k).2.1 := by
  have hm : (2 * (k + 1)) % 2 = 0 := by omega
  have hd : (2 * (k + 1)) / 2 = k + 1 := by omega
  simp [altMinVal, hm, hd]

/-- Non-increasingness of the alternating minimization sequence `altMinVal`. -/
theorem altMinVal_antitone [Finite ιl] [Fintype ιk] [Fintype ιn] {p : ιn → ℝ}
    (hp : IsProbDist p) {α γ : ℝ} (hα0 : 0 ≤ α) (hαγ : α < γ) (hγ1 : γ ≤ 1)
    {A : Matrix ιl ιk ℝ} {B : Matrix ιl ιn ℝ} {c : ιl → ℝ}
    (hXT_ne : (jointPolytope A B c).Nonempty)
    (hbdd : BddBelow ((fun z : (ιk → ℝ) × (ιn → ℝ) ↦ discRangeExp p α γ z.2) ''
      jointPolytope A B c)) :
    Antitone (altMinVal hp hα0 hαγ hγ1 hXT_ne hbdd) := by
  have : Nonempty ιn := hp.nonempty
  have hα1 : α < 1 := hαγ.trans_le hγ1
  refine antitone_nat_of_succ_le fun m ↦ ?_
  rcases Nat.even_or_odd m with ⟨k, hk⟩ | ⟨k, hk⟩
  · have hm : m = 2 * k := by omega
    subst hm
    rcases k with _ | k
    · rw [altMinVal_two_mul_add_one, altMinVal_zero,
        ← (chooseCvarOpt_spec hp hα0 hαγ hγ1 hXT_ne hbdd).2]
      change discRangeExp p α γ (chooseCvarOpt hp hα0 hαγ hγ1 hXT_ne hbdd).2 ≤
        finCVaR p α (chooseCvarOpt hp hα0 hαγ hγ1 hXT_ne hbdd).2
      calc discRangeExp p α γ _ ≤ discRangeExp p α 1 _ :=
            discRangeExp_mono_right hp hα0 hαγ hγ1 le_rfl _
        _ = finCVaR p α _ := by
            rw [discRangeExp_def, discTailIntegral_one hp _, sub_zero,
              discTailIntegral_eq_mul_finCVaR hp ⟨hα0, hα1⟩ _,
              inv_mul_cancel_left₀ (sub_pos.mpr hα1).ne']
    · rw [altMinVal_two_mul_add_one, altMinVal_two_mul_succ]
      set prev := altMinRound hp hα0 hαγ hγ1 hXT_ne hbdd k
      have hspec := chooseFindXt_spec hp hα0 hαγ hγ1 hXT_ne hbdd prev.2.2
      set qxt := chooseFindXt hp hα0 hαγ hγ1 hXT_ne hbdd prev.2.2
      have hT : (altMinRound hp hα0 hαγ hγ1 hXT_ne hbdd (k + 1)).1.2 = qxt.1.2 := rfl
      rw [hT, ← hspec.2]
      exact discRangeExp_le_findXtObj hp hα0 hαγ hγ1 prev.2.2 hspec.1
  · have hm : m = 2 * k + 1 := by omega
    subst hm
    rw [show 2 * k + 1 + 1 = 2 * (k + 1) by omega, altMinVal_two_mul_succ,
      altMinVal_two_mul_add_one]
    set cur := altMinRound hp hα0 hαγ hγ1 hXT_ne hbdd k
    have hspec := chooseFindW_spec hp hα0 hαγ hγ1 cur.1.2
    set qw := chooseFindW hp hα0 hαγ hγ1 cur.1.2
    have hw_eq : cur.2.1 = qw.2 := by dsimp only [cur, qw]; cases k <;> rfl
    rw [hw_eq, ← hspec.2, findWObj_def]
    have hmem_xt : (cur.1, qw.1) ∈ findXtFeasible p (jointPolytope A B c) :=
      ⟨altMinRound_mem_jointPolytope hp hα0 hαγ hγ1 hXT_ne hbdd k, hspec.1.1⟩
    exact (exists_findXt_optimal hp hα0 hαγ hγ1 hXT_ne hbdd
      hspec.1.2).choose_spec.2.1 ▸
      ((exists_findXt_optimal hp hα0 hαγ hγ1 hXT_ne hbdd
        hspec.1.2).choose_spec.2.2 (cur.1, qw.1) hmem_xt)

/-- Lower bound `nuStar ≤ altMinVal m` for every iterate `m` of repaired alternating
minimization. -/
theorem nuStar_le_altMinVal [Finite ιl] [Fintype ιk] [Fintype ιn] {p : ιn → ℝ}
    (hp : IsProbDist p) {α γ : ℝ} (hα0 : 0 ≤ α) (hαγ : α < γ) (hγ1 : γ ≤ 1)
    {A : Matrix ιl ιk ℝ} {B : Matrix ιl ιn ℝ} {c : ιl → ℝ}
    (hXT_ne : (jointPolytope A B c).Nonempty)
    (hbdd : BddBelow ((fun z : (ιk → ℝ) × (ιn → ℝ) ↦ discRangeExp p α γ z.2) ''
      jointPolytope A B c)) (m : ℕ) :
    nuStar p α γ (jointPolytope A B c) ≤ altMinVal hp hα0 hαγ hγ1 hXT_ne hbdd m := by
  have hodd : nuStar p α γ (jointPolytope A B c) ≤
      altMinVal hp hα0 hαγ hγ1 hXT_ne hbdd (2 * m + 1) := by
    rw [altMinVal_two_mul_add_one]
    exact csInf_le hbdd ⟨_, altMinRound_mem_jointPolytope hp hα0 hαγ hγ1 hXT_ne hbdd m, rfl⟩
  exact hodd.trans (altMinVal_antitone hp hα0 hαγ hγ1 hXT_ne hbdd (by omega))

/-- Upper bound `altMinVal m ≤ min finCVaR_α` for every iterate `m` of repaired alternating
minimization. -/
theorem altMinVal_le_cvar [Finite ιl] [Fintype ιk] [Fintype ιn] [Nonempty ιn] {p : ιn → ℝ}
    (hp : IsProbDist p) {α γ : ℝ} (hα0 : 0 ≤ α) (hαγ : α < γ) (hγ1 : γ ≤ 1)
    {A : Matrix ιl ιk ℝ} {B : Matrix ιl ιn ℝ} {c : ιl → ℝ}
    (hXT_ne : (jointPolytope A B c).Nonempty)
    (hbdd : BddBelow ((fun z : (ιk → ℝ) × (ιn → ℝ) ↦ discRangeExp p α γ z.2) ''
      jointPolytope A B c)) (m : ℕ) :
    altMinVal hp hα0 hαγ hγ1 hXT_ne hbdd m ≤
      sInf ((fun z : (ιk → ℝ) × (ιn → ℝ) ↦ finCVaR p α z.2) '' jointPolytope A B c) := by
  rw [← altMinVal_zero hp hα0 hαγ hγ1 hXT_ne hbdd]
  exact altMinVal_antitone hp hα0 hαγ hγ1 hXT_ne hbdd (Nat.zero_le m)

/-- Finite termination of repaired alternating minimization: for any tolerance `ε > 0`, there
exists `k` with `|ν_{2k+1} - ν_{2k}| ≤ ε`. -/
theorem exists_altMin_stop_of_pos [Finite ιl] [Fintype ιk] [Fintype ιn] {p : ιn → ℝ}
    (hp : IsProbDist p) {α γ : ℝ} (hα0 : 0 ≤ α) (hαγ : α < γ) (hγ1 : γ ≤ 1)
    {A : Matrix ιl ιk ℝ} {B : Matrix ιl ιn ℝ} {c : ιl → ℝ}
    (hXT_ne : (jointPolytope A B c).Nonempty)
    (hbdd : BddBelow ((fun z : (ιk → ℝ) × (ιn → ℝ) ↦ discRangeExp p α γ z.2) ''
      jointPolytope A B c)) {ε : ℝ} (hε : 0 < ε) :
    ∃ k : ℕ, |altMinVal hp hα0 hαγ hγ1 hXT_ne hbdd (2 * k + 1) -
      altMinVal hp hα0 hαγ hγ1 hXT_ne hbdd (2 * k)| ≤ ε := by
  by_contra! hgt
  set ν := altMinVal hp hα0 hαγ hγ1 hXT_ne hbdd
  have hanti := altMinVal_antitone hp hα0 hαγ hγ1 hXT_ne hbdd
  have hstep : ∀ k : ℕ, ε < ν (2 * k) - ν (2 * (k + 1)) := fun k ↦ by
    have hle1 : ν (2 * k + 1) ≤ ν (2 * k) := hanti (by omega)
    have hle2 : ν (2 * (k + 1)) ≤ ν (2 * k + 1) := hanti (by omega)
    have habs : |ν (2 * k + 1) - ν (2 * k)| = ν (2 * k) - ν (2 * k + 1) := by
      rw [abs_of_nonpos (sub_nonpos.mpr hle1), neg_sub]
    linarith [hgt k]
  have htele : ∀ K : ℕ, (K : ℝ) * ε ≤ ν 0 - ν (2 * K) := fun K ↦ by
    induction K with
    | zero => simp
    | succ K ih =>
      rw [Nat.cast_succ, add_mul, one_mul]
      linarith [ih, hstep K]
  let νstar := nuStar p α γ (jointPolytope A B c)
  have hbd_all : ∀ K : ℕ, (K : ℝ) * ε ≤ ν 0 - νstar := fun K ↦
    (htele K).trans (sub_le_sub_left (nuStar_le_altMinVal hp hα0 hαγ hγ1 hXT_ne hbdd (2 * K)) _)
  obtain ⟨K, hK⟩ := exists_nat_gt ((ν 0 - νstar) / ε)
  have hlt : ν 0 - νstar < (K : ℝ) * ε := (div_lt_iff₀ hε).mp hK
  linarith [hbd_all K]

/-- First stopping round `k*` where `|ν_{2k* + 1} - ν_{2k*}| ≤ ε` in repaired alternating
minimization. -/
noncomputable def altMinStop [Finite ιl] [Fintype ιk] [Fintype ιn] {p : ιn → ℝ}
    (hp : IsProbDist p) {α γ : ℝ} (hα0 : 0 ≤ α) (hαγ : α < γ) (hγ1 : γ ≤ 1)
    {A : Matrix ιl ιk ℝ} {B : Matrix ιl ιn ℝ} {c : ιl → ℝ}
    (hXT_ne : (jointPolytope A B c).Nonempty)
    (hbdd : BddBelow ((fun z : (ιk → ℝ) × (ιn → ℝ) ↦ discRangeExp p α γ z.2) ''
      jointPolytope A B c)) {ε : ℝ} (hε : 0 < ε) : ℕ :=
  Nat.find (exists_altMin_stop_of_pos hp hα0 hαγ hγ1 hXT_ne hbdd hε)

/-- Output $\widetilde{\nu} = \nu_{2 k^*}$ returned upon termination of repaired alternating
minimization. -/
noncomputable def altMinOutput [Finite ιl] [Fintype ιk] [Fintype ιn] {p : ιn → ℝ}
    (hp : IsProbDist p) {α γ : ℝ} (hα0 : 0 ≤ α) (hαγ : α < γ) (hγ1 : γ ≤ 1)
    {A : Matrix ιl ιk ℝ} {B : Matrix ιl ιn ℝ} {c : ιl → ℝ}
    (hXT_ne : (jointPolytope A B c).Nonempty)
    (hbdd : BddBelow ((fun z : (ιk → ℝ) × (ιn → ℝ) ↦ discRangeExp p α γ z.2) ''
      jointPolytope A B c)) {ε : ℝ} (hε : 0 < ε) : ℝ :=
  altMinVal hp hα0 hαγ hγ1 hXT_ne hbdd
    (2 * altMinStop hp hα0 hαγ hγ1 hXT_ne hbdd hε)

/-- Unfolding identity for `altMinOutput`. -/
lemma altMinOutput_def [Finite ιl] [Fintype ιk] [Fintype ιn] {p : ιn → ℝ}
    (hp : IsProbDist p) {α γ : ℝ} (hα0 : 0 ≤ α) (hαγ : α < γ) (hγ1 : γ ≤ 1)
    {A : Matrix ιl ιk ℝ} {B : Matrix ιl ιn ℝ} {c : ιl → ℝ}
    (hXT_ne : (jointPolytope A B c).Nonempty)
    (hbdd : BddBelow ((fun z : (ιk → ℝ) × (ιn → ℝ) ↦ discRangeExp p α γ z.2) ''
      jointPolytope A B c)) {ε : ℝ} (hε : 0 < ε) :
    altMinOutput hp hα0 hαγ hγ1 hXT_ne hbdd hε =
      altMinVal hp hα0 hαγ hγ1 hXT_ne hbdd
        (2 * altMinStop hp hα0 hαγ hγ1 hXT_ne hbdd hε) :=
  rfl

/-- Termination bounds for repaired alternating minimization: the returned value $\widetilde{\nu}$
satisfies $\nu^* \le \widetilde{\nu} \le \min_{(x, T) \in \mathcal{X}_T} \mathrm{CVaR}_\alpha[T]$
and $|\nu_{2 k^* + 1} - \widetilde{\nu}| \le \varepsilon$. -/
theorem altMinOutput_bounds [Finite ιl] [Fintype ιk] [Fintype ιn] [Nonempty ιn] {p : ιn → ℝ}
    (hp : IsProbDist p) {α γ : ℝ} (hα0 : 0 ≤ α) (hαγ : α < γ) (hγ1 : γ ≤ 1)
    {A : Matrix ιl ιk ℝ} {B : Matrix ιl ιn ℝ} {c : ιl → ℝ}
    (hXT_ne : (jointPolytope A B c).Nonempty)
    (hbdd : BddBelow ((fun z : (ιk → ℝ) × (ιn → ℝ) ↦ discRangeExp p α γ z.2) ''
      jointPolytope A B c)) {ε : ℝ} (hε : 0 < ε) :
    nuStar p α γ (jointPolytope A B c) ≤
        altMinOutput hp hα0 hαγ hγ1 hXT_ne hbdd hε ∧
      altMinOutput hp hα0 hαγ hγ1 hXT_ne hbdd hε ≤
        sInf ((fun z : (ιk → ℝ) × (ιn → ℝ) ↦ finCVaR p α z.2) '' jointPolytope A B c) ∧
      |altMinVal hp hα0 hαγ hγ1 hXT_ne hbdd
          (2 * altMinStop hp hα0 hαγ hγ1 hXT_ne hbdd hε + 1) -
        altMinOutput hp hα0 hαγ hγ1 hXT_ne hbdd hε| ≤ ε :=
  ⟨nuStar_le_altMinVal hp hα0 hαγ hγ1 hXT_ne hbdd _,
    altMinVal_le_cvar hp hα0 hαγ hγ1 hXT_ne hbdd _,
    Nat.find_spec (exists_altMin_stop_of_pos hp hα0 hαγ hγ1 hXT_ne hbdd hε)⟩

/-- Overestimate $\widetilde{\nu}_V$ for `varStar p γ* (jointPolytope A B c)` produced by running
repaired alternating minimization at `(γ*, γ* + δ')` (`0 < δ'`, `γ* + δ' ≤ 1`). -/
noncomputable def altMinVaROutput [Finite ιl] [Fintype ιk] [Fintype ιn] {p : ιn → ℝ}
    (hp : IsProbDist p) {γ δ' : ℝ} (hγ0 : 0 < γ) (hδ' : 0 < δ') (hγ'1 : γ + δ' ≤ 1)
    {A : Matrix ιl ιk ℝ} {B : Matrix ιl ιn ℝ} {c : ιl → ℝ}
    (hXT_ne : (jointPolytope A B c).Nonempty)
    (hbdd : BddBelow ((fun z : (ιk → ℝ) × (ιn → ℝ) ↦ finVaR p γ z.2) '' jointPolytope A B c))
    {ε : ℝ} (hε : 0 < ε) : ℝ :=
  have hbdd' : BddBelow ((fun z : (ιk → ℝ) × (ιn → ℝ) ↦ discRangeExp p γ (γ + δ') z.2) ''
      jointPolytope A B c) := by
    obtain ⟨b, hb⟩ := hbdd
    exact ⟨b, fun _ ⟨z, hz, hz_eq⟩ ↦ hz_eq ▸ (hb ⟨z, hz, rfl⟩).trans
      (finVaR_le_discRangeExp hp hγ0 (lt_add_of_pos_right γ hδ') hγ'1 z.2)⟩
  altMinOutput hp hγ0.le (lt_add_of_pos_right γ hδ') hγ'1 hXT_ne hbdd' hε

/-- Unfolding identity for `altMinVaROutput`. -/
lemma altMinVaROutput_def [Finite ιl] [Fintype ιk] [Fintype ιn] {p : ιn → ℝ}
    (hp : IsProbDist p) {γ δ' : ℝ} (hγ0 : 0 < γ) (hδ' : 0 < δ') (hγ'1 : γ + δ' ≤ 1)
    {A : Matrix ιl ιk ℝ} {B : Matrix ιl ιn ℝ} {c : ιl → ℝ}
    (hXT_ne : (jointPolytope A B c).Nonempty)
    (hbdd : BddBelow ((fun z : (ιk → ℝ) × (ιn → ℝ) ↦ finVaR p γ z.2) '' jointPolytope A B c))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ hbdd' : BddBelow ((fun z : (ιk → ℝ) × (ιn → ℝ) ↦ discRangeExp p γ (γ + δ') z.2) ''
        jointPolytope A B c),
      altMinVaROutput hp hγ0 hδ' hγ'1 hXT_ne hbdd hε =
        altMinOutput hp hγ0.le (lt_add_of_pos_right γ hδ') hγ'1 hXT_ne hbdd' hε :=
  ⟨_, rfl⟩

/-- VaR sandwich for repaired alternating minimization:
`varStar p γ XT ≤ nuStar p γ (γ + δ') XT ≤ altMinVaROutput ≤ min finCVaR_γ`. -/
theorem altMinVaROutput_bounds [Finite ιl] [Fintype ιk] [Fintype ιn] [Nonempty ιn] {p : ιn → ℝ}
    (hp : IsProbDist p) {γ δ' : ℝ} (hγ0 : 0 < γ) (hδ' : 0 < δ') (hγ'1 : γ + δ' ≤ 1)
    {A : Matrix ιl ιk ℝ} {B : Matrix ιl ιn ℝ} {c : ιl → ℝ}
    (hXT_ne : (jointPolytope A B c).Nonempty)
    (hbdd : BddBelow ((fun z : (ιk → ℝ) × (ιn → ℝ) ↦ finVaR p γ z.2) '' jointPolytope A B c))
    {ε : ℝ} (hε : 0 < ε) :
    varStar p γ (jointPolytope A B c) ≤
        nuStar p γ (γ + δ') (jointPolytope A B c) ∧
      nuStar p γ (γ + δ') (jointPolytope A B c) ≤
        altMinVaROutput hp hγ0 hδ' hγ'1 hXT_ne hbdd hε ∧
      altMinVaROutput hp hγ0 hδ' hγ'1 hXT_ne hbdd hε ≤
        sInf ((fun z : (ιk → ℝ) × (ιn → ℝ) ↦ finCVaR p γ z.2) '' jointPolytope A B c) := by
  have hbdd' : BddBelow ((fun z : (ιk → ℝ) × (ιn → ℝ) ↦ discRangeExp p γ (γ + δ') z.2) ''
      jointPolytope A B c) := by
    obtain ⟨b, hb⟩ := hbdd
    exact ⟨b, fun _ ⟨z, hz, hz_eq⟩ ↦ hz_eq ▸ (hb ⟨z, hz, rfl⟩).trans
      (finVaR_le_discRangeExp hp hγ0 (lt_add_of_pos_right γ hδ') hγ'1 z.2)⟩
  have hbounds :=
    altMinOutput_bounds hp hγ0.le (lt_add_of_pos_right γ hδ') hγ'1 hXT_ne hbdd' hε
  exact ⟨varStar_le_nuStar_of_gt hp hγ0 hδ' hγ'1 hXT_ne hbdd, hbounds.1, hbounds.2.1⟩

end Algorithm2AndProp7

/-! ### Erratum 5 counterexamples for literal `w' = 0` initialization in Algorithm 2 -/

section Erratum5Witnesses

private def singletonPolytopeMatrix : Matrix (Fin 2 ⊕ Fin 2) (Fin 2) ℝ :=
  Matrix.of fun r j ↦
    match r with
    | .inl i => if i = j then 1 else 0
    | .inr i => if i = j then -1 else 0

private def singletonPolytopeRhs (T₀ : Fin 2 → ℝ) : Fin 2 ⊕ Fin 2 → ℝ :=
  Sum.elim T₀ (-T₀)

private lemma mem_singletonPolytope_iff (T₀ : Fin 2 → ℝ) (z : (Fin 1 → ℝ) × (Fin 2 → ℝ)) :
    z ∈ jointPolytope (0 : Matrix (Fin 2 ⊕ Fin 2) (Fin 1) ℝ) singletonPolytopeMatrix
        (singletonPolytopeRhs T₀) ↔ z.2 = T₀ := by
  rw [mem_jointPolytope_iff]
  simp only [Matrix.zero_mulVec, zero_add]
  constructor
  · intro h
    ext i
    have h1 := h (.inl i)
    have h2 := h (.inr i)
    simp only [singletonPolytopeMatrix, singletonPolytopeRhs, Sum.elim_inl, Sum.elim_inr,
      Pi.neg_apply, Matrix.mulVec, dotProduct, Matrix.of_apply, ite_mul, one_mul, zero_mul,
      neg_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] at h1 h2
    linarith
  · rintro h (i | i) <;>
    · simp only [singletonPolytopeMatrix, singletonPolytopeRhs, Sum.elim_inl, Sum.elim_inr,
        Pi.neg_apply, Matrix.mulVec, dotProduct, Matrix.of_apply, ite_mul, one_mul, zero_mul,
        neg_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, h]
      linarith

private lemma fin2_tailIntegral_zero_half (T₀ : Fin 2 → ℝ) (hT : T₀ 0 ≤ T₀ 1) :
    discTailIntegral (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) 0 T₀ = (T₀ 0 + T₀ 1) / 2 ∧
      discTailIntegral (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) (1 / 2) T₀ = T₀ 1 / 2 := by
  let p : Fin 2 → ℝ := fun _ ↦ 1 / 2
  have hp : IsProbDist p := ⟨fun _ ↦ by norm_num, by simp [p]⟩
  have h0 : discTailIntegral p 0 T₀ = (T₀ 0 + T₀ 1) / 2 := by
    have hw : (fun _ : Fin 2 ↦ (1 : ℝ)) ∈ weightPolytope p 0 :=
      ⟨fun _ ↦ ⟨zero_le_one, le_rfl⟩, by simp [p]⟩
    refine le_antisymm (csSup_le ((nonempty_weightPolytope hp.sum_eq_one
        ⟨le_rfl, zero_le_one⟩).image _) ?_)
      (le_csSup (bddAbove_weightPolytope_obj hp.nonneg 0 T₀) ⟨fun _ ↦ 1, hw, ?_⟩)
    · rintro _ ⟨w, hw', rfl⟩
      simp only [p, Fin.sum_univ_two]
      have hsum : w 0 + w 1 = 2 := by
        have h := hw'.2
        simp only [p, Fin.sum_univ_two] at h
        linarith
      have hw0 : w 0 = 1 := by linarith [(hw'.1 0).2, (hw'.1 1).2]
      have hw1 : w 1 = 1 := by linarith [(hw'.1 0).2, (hw'.1 1).2]
      rw [hw0, hw1]
      linarith
    · simp [p, Fin.sum_univ_two]; ring
  have hhalf : discTailIntegral p (1 / 2) T₀ = T₀ 1 / 2 := by
    let w' : Fin 2 → ℝ := ![0, 1]
    have hw' : w' ∈ weightPolytope p (1 / 2) := by
      refine ⟨fun i ↦ ?_, ?_⟩
      · fin_cases i <;> norm_num [w']
      · simp [w', p, Fin.sum_univ_two]; norm_num
    refine le_antisymm (csSup_le ((nonempty_weightPolytope hp.sum_eq_one
        ⟨by norm_num, by norm_num⟩).image _) ?_)
      (le_csSup (bddAbove_weightPolytope_obj hp.nonneg (1 / 2) T₀) ⟨w', hw', ?_⟩)
    · rintro _ ⟨w, hw, rfl⟩
      simp only [p, Fin.sum_univ_two]
      have hsum : w 0 + w 1 = 1 := by
        have h := hw.2
        simp only [p, Fin.sum_univ_two] at h
        linarith
      have hle : T₀ 0 * w 0 + T₀ 1 * w 1 ≤ T₀ 1 := calc
        T₀ 0 * w 0 + T₀ 1 * w 1 ≤ T₀ 1 * w 0 + T₀ 1 * w 1 :=
          add_le_add (mul_le_mul_of_nonneg_right hT (hw.1 0).1) le_rfl
        _ = T₀ 1 * (w 0 + w 1) := by ring
        _ = T₀ 1 := by rw [hsum, mul_one]
      linarith
    · simp [w', p, Fin.sum_univ_two]; ring
  exact ⟨h0, hhalf⟩

private lemma fin2_singleton_vals (T₀ : Fin 2 → ℝ) (hT : T₀ 0 ≤ T₀ 1) :
    let p : Fin 2 → ℝ := fun _ ↦ 1 / 2
    let XT := jointPolytope (0 : Matrix (Fin 2 ⊕ Fin 2) (Fin 1) ℝ) singletonPolytopeMatrix
      (singletonPolytopeRhs T₀)
    findXtVal p 0 (1 / 2) XT 0 = T₀ 0 + T₀ 1 ∧
      discRangeExp p 0 (1 / 2) T₀ = T₀ 0 ∧
      nuStar p 0 (1 / 2) XT = T₀ 0 ∧
      findWVal p 0 (1 / 2) T₀ = T₀ 0 ∧
      sInf ((fun z : (Fin 1 → ℝ) × (Fin 2 → ℝ) ↦ finCVaR p 0 z.2) '' XT) =
        (T₀ 0 + T₀ 1) / 2 := by
  intro p XT
  have hp : IsProbDist p := ⟨fun _ ↦ by norm_num, by simp [p]⟩
  have hmem0 : ((fun _ : Fin 1 ↦ (0 : ℝ)), T₀) ∈ XT :=
    (mem_singletonPolytope_iff T₀ _).mpr rfl
  obtain ⟨h0, hhalf⟩ := fin2_tailIntegral_zero_half T₀ hT
  have hdisc : discRangeExp p 0 (1 / 2) T₀ = T₀ 0 := by
    rw [discRangeExp_def, h0, hhalf]
    ring
  have hfindXt : findXtVal p 0 (1 / 2) XT 0 = T₀ 0 + T₀ 1 := by
    have himg : findXtObj p 0 (1 / 2) 0 '' findXtFeasible p XT =
        (fun q : ℝ × (Fin 2 → ℝ) ↦ dualInnerObj p 0 (1 / 2) T₀ 0 q.1 q.2) ''
          stPolytope p T₀ := by
      ext v
      simp only [Set.mem_image, mem_findXtFeasible_iff, findXtObj_def]
      constructor
      · rintro ⟨⟨z, q⟩, ⟨hz, hq⟩, rfl⟩
        have hz2 := (mem_singletonPolytope_iff T₀ z).mp hz
        rw [hz2] at hq ⊢
        exact ⟨q, hq, rfl⟩
      · rintro ⟨q, hq, rfl⟩
        exact ⟨(((fun _ ↦ 0), T₀), q), ⟨hmem0, hq⟩, rfl⟩
    rw [findXtVal_def, himg,
      sInf_dualInnerObj_stPolytope hp le_rfl (by norm_num) (by norm_num) T₀ 0]
    simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero, sub_zero]
    rw [h0]
    ring
  have hnu : nuStar p 0 (1 / 2) XT = T₀ 0 := by
    have himg : (fun z : (Fin 1 → ℝ) × (Fin 2 → ℝ) ↦ discRangeExp p 0 (1 / 2) z.2) '' XT =
        {T₀ 0} := by
      ext v
      simp only [Set.mem_image, Set.mem_singleton_iff]
      constructor
      · rintro ⟨z, hz, hv⟩
        have hz2 := (mem_singletonPolytope_iff T₀ z).mp hz
        rw [← hv, hz2, hdisc]
      · intro hv
        exact ⟨((fun _ ↦ 0), T₀), hmem0, by rw [hv, hdisc]⟩
    rw [nuStar_def, himg, csInf_singleton]
  have hfindW : findWVal p 0 (1 / 2) T₀ = T₀ 0 :=
    (findWVal_eq_discRangeExp hp le_rfl (by norm_num) (by norm_num) T₀).1.trans hdisc
  have hcvar : sInf ((fun z : (Fin 1 → ℝ) × (Fin 2 → ℝ) ↦ finCVaR p 0 z.2) '' XT) =
      (T₀ 0 + T₀ 1) / 2 := by
    have hcvar_T0 : finCVaR p 0 T₀ = (T₀ 0 + T₀ 1) / 2 := by
      have h := discTailIntegral_eq_mul_finCVaR hp ⟨le_rfl, zero_lt_one⟩ T₀
      rw [h0, sub_zero, one_mul] at h
      exact h.symm
    have himg : (fun z : (Fin 1 → ℝ) × (Fin 2 → ℝ) ↦ finCVaR p 0 z.2) '' XT =
        {(T₀ 0 + T₀ 1) / 2} := by
      ext v
      simp only [Set.mem_image, Set.mem_singleton_iff]
      constructor
      · rintro ⟨z, hz, hv⟩
        have hz2 := (mem_singletonPolytope_iff T₀ z).mp hz
        rw [← hv, hz2, hcvar_T0]
      · intro hv
        exact ⟨((fun _ ↦ 0), T₀), hmem0, by rw [hv, hcvar_T0]⟩
    rw [himg, csInf_singleton]
  exact ⟨hfindXt, hdisc, hnu, hfindW, hcvar⟩

/-- Negative-loss counterexample to `w' = 0` initialization in alternating minimization: on
`Fin 2` with uniform positive `p = (1/2, 1/2)`, `α = 0 < γ = 1/2`, and singleton `XT` at
non-constant negative loss `T₀ = ![-1e-6, -0.5e-6]`, `0 ∉ weightPolytope p (1/2)` and
`findXtVal p 0 (1/2) XT 0 = -1.5e-6 < nuStar = findWVal = -1e-6`, violating both `ν* ≤ ν̃`,
non-increasingness, and stopping with `|ν₁ - ν₀| = 0.5e-6 ≤ 1e-6`. -/
theorem erratum5_findXt_zero_neg_witness :
    let p : Fin 2 → ℝ := fun _ ↦ 1 / 2
    let T₀ : Fin 2 → ℝ := ![-(1 / 1000000 : ℝ), -(1 / 2000000 : ℝ)]
    let B : Matrix (Fin 2 ⊕ Fin 2) (Fin 2) ℝ := Matrix.of fun r j ↦
      match r with | .inl i => if i = j then 1 else 0 | .inr i => if i = j then -1 else 0
    let XT := jointPolytope (0 : Matrix (Fin 2 ⊕ Fin 2) (Fin 1) ℝ) B (Sum.elim T₀ (-T₀))
    IsProbDist p ∧ (∀ i, 0 < p i) ∧ T₀ 0 ≠ T₀ 1 ∧ XT.Nonempty ∧
      (0 : Fin 2 → ℝ) ∉ weightPolytope p (1 / 2) ∧
      findXtVal p 0 (1 / 2) XT 0 < nuStar p 0 (1 / 2) XT ∧
      findXtVal p 0 (1 / 2) XT 0 < findWVal p 0 (1 / 2) T₀ ∧
      |findWVal p 0 (1 / 2) T₀ - findXtVal p 0 (1 / 2) XT 0| ≤ 1 / 1000000 := by
  intro p T₀ B XT
  have hp : IsProbDist p := ⟨fun _ ↦ by norm_num, by simp [p]⟩
  have hT : T₀ 0 ≤ T₀ 1 := by norm_num [T₀]
  obtain ⟨hxt, _, hnu, hw, _⟩ := fin2_singleton_vals T₀ hT
  have hmem : ((fun _ : Fin 1 ↦ (0 : ℝ)), T₀) ∈ XT :=
    (mem_singletonPolytope_iff T₀ _).mpr rfl
  have hw0_not : (0 : Fin 2 → ℝ) ∉ weightPolytope p (1 / 2) := by
    intro hw0
    have hsum := hw0.2
    simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero] at hsum
    norm_num at hsum
  have hxt' : findXtVal p 0 (1 / 2) XT 0 = T₀ 0 + T₀ 1 := hxt
  have hnu' : nuStar p 0 (1 / 2) XT = T₀ 0 := hnu
  have hw' : findWVal p 0 (1 / 2) T₀ = T₀ 0 := hw
  refine ⟨hp, fun _ ↦ by norm_num, by norm_num [T₀], ⟨_, hmem⟩, hw0_not, ?_, ?_, ?_⟩
  · rw [hxt', hnu']; norm_num [T₀]
  · rw [hxt', hw']; norm_num [T₀]
  · rw [hxt', hw']; norm_num [T₀]

/-- Positive-loss counterexample to `w' = 0` initialization in alternating minimization: on
`Fin 2` with uniform positive `p = (1/2, 1/2)`, `α = 0 < γ = 1/2`, and singleton `XT` at
non-constant positive loss `T₀ = ![0.25e-6, 0.5e-6]`, `findXtVal p 0 (1/2) XT 0 = 0.75e-6 >
0.375e-6 = min CVaR_0` while `|ν₁ - ν₀| = 0.5e-6 ≤ 1e-6`, violating `ν̃ ≤ min CVaR_α`. -/
theorem erratum5_findXt_zero_pos_witness :
    let p : Fin 2 → ℝ := fun _ ↦ 1 / 2
    let T₀ : Fin 2 → ℝ := ![1 / 4000000, 1 / 2000000]
    let B : Matrix (Fin 2 ⊕ Fin 2) (Fin 2) ℝ := Matrix.of fun r j ↦
      match r with | .inl i => if i = j then 1 else 0 | .inr i => if i = j then -1 else 0
    let XT := jointPolytope (0 : Matrix (Fin 2 ⊕ Fin 2) (Fin 1) ℝ) B (Sum.elim T₀ (-T₀))
    IsProbDist p ∧ (∀ i, 0 < p i) ∧ T₀ 0 ≠ T₀ 1 ∧ XT.Nonempty ∧
      (0 : Fin 2 → ℝ) ∉ weightPolytope p (1 / 2) ∧
      sInf ((fun z : (Fin 1 → ℝ) × (Fin 2 → ℝ) ↦ finCVaR p 0 z.2) '' XT) <
        findXtVal p 0 (1 / 2) XT 0 ∧
      |findWVal p 0 (1 / 2) T₀ - findXtVal p 0 (1 / 2) XT 0| ≤ 1 / 1000000 := by
  intro p T₀ B XT
  have hp : IsProbDist p := ⟨fun _ ↦ by norm_num, by simp [p]⟩
  have hT : T₀ 0 ≤ T₀ 1 := by norm_num [T₀]
  obtain ⟨hxt, _, _, hw, hcvar⟩ := fin2_singleton_vals T₀ hT
  have hmem : ((fun _ : Fin 1 ↦ (0 : ℝ)), T₀) ∈ XT :=
    (mem_singletonPolytope_iff T₀ _).mpr rfl
  have hw0_not : (0 : Fin 2 → ℝ) ∉ weightPolytope p (1 / 2) := by
    intro hw0
    have hsum := hw0.2
    simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero] at hsum
    norm_num at hsum
  have hxt' : findXtVal p 0 (1 / 2) XT 0 = T₀ 0 + T₀ 1 := hxt
  have hw' : findWVal p 0 (1 / 2) T₀ = T₀ 0 := hw
  have hcvar' : sInf ((fun z : (Fin 1 → ℝ) × (Fin 2 → ℝ) ↦ finCVaR p 0 z.2) '' XT) =
      (T₀ 0 + T₀ 1) / 2 := hcvar
  refine ⟨hp, fun _ ↦ by norm_num, by norm_num [T₀], ⟨_, hmem⟩, hw0_not, ?_, ?_⟩
  · rw [hcvar', hxt']; norm_num [T₀]
  · rw [hxt', hw']; norm_num [T₀]

end Erratum5Witnesses

end Papers.arxiv_2511_23175
