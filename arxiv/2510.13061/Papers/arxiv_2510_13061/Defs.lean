module

/- Source paper attribution (adapted work):
   Adapted from: Maria Girardi and Ralph Howard,
   "Continuous nowhere differentiable multivariate functions", arXiv:2510.13061,
   https://arxiv.org/abs/2510.13061.
   Copyright © 2025 Maria Girardi and Ralph Howard, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode),
   provided without warranties (Section 5).
   Modifications: AI-generated Lean 4 formalization adapted from the source preprint.
   No endorsement by the original authors is implied.
-/

public import PaperLib.Analysis.Holder.StronglyNowhereDiff

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Normed.Lp.PiLp

/-!
# Continuous Nowhere Differentiable Multivariate Functions: Core Definitions

Paper-scoped recalls and Section 1 observations for Maria Girardi and Ralph Howard,
*Continuous nowhere differentiable multivariate functions* (`arXiv:2510.13061`), instantiated
from the canonical definitions and theorems in `PaperLib.Analysis.Holder.StronglyNowhereDiff`
and `PaperLib.Analysis.Holder.PreciselyHolder`.

All declarations in this module live in `namespace Papers.arxiv_2510_13061` and are proved
using only standard Lean axioms.

## Main declarations

- **Curves and test curves**:
  `Papers.arxiv_2510_13061.IsUnitSpeedC1CurveOn`,
  `Papers.arxiv_2510_13061.IsTestCurveWithOn`,
  `Papers.arxiv_2510_13061.IsTestCurveOn`,
  `Papers.arxiv_2510_13061.unitLineCurve`,
  `Papers.arxiv_2510_13061.isUnitSpeedC1CurveOn_unitLineCurve`,
  `Papers.arxiv_2510_13061.isTestCurveWithOn_unitLineCurve`,
  `Papers.arxiv_2510_13061.isTestCurveOn_unitLineCurve`.
- **Strong nowhere differentiability and Section 1 observations**:
  `Papers.arxiv_2510_13061.IsStronglyNowhereDiffOn`,
  `Papers.arxiv_2510_13061.IsStronglyNowhereDiffOnFun`,
  `Papers.arxiv_2510_13061.IsStronglyNowhereDiffOnContinuousMap`,
  `Papers.arxiv_2510_13061.isStronglyNowhereDiffOn_restrict_iff`,
  `Papers.arxiv_2510_13061.isStronglyNowhereDiffOnContinuousMap_iff_extend`,
  `Papers.arxiv_2510_13061.not_differentiableAt_line_of_isStronglyNowhereDiffOn`,
  `Papers.arxiv_2510_13061.not_differentiableAt_of_isStronglyNowhereDiffOn`,
  `Papers.arxiv_2510_13061.not_differentiableAt_sum_of_nowhere_diff`,
  `Papers.arxiv_2510_13061.not_differentiableAt_sub_coord`,
  `Papers.arxiv_2510_13061.sub_coord_contDiff_on_diagonal`.
- **Precisely `C^{0,\alpha}` functions**:
  `Papers.arxiv_2510_13061.IsPreciselyHolderAt`,
  `Papers.arxiv_2510_13061.IsPreciselyHolder`,
  `Papers.arxiv_2510_13061.isPreciselyHolderAt_iff`,
  `Papers.arxiv_2510_13061.isPreciselyHolder_iff`,
  `Papers.arxiv_2510_13061.isPreciselyHolderAt_iff_exists_bound`.
- **Open conjectures**:
  `Papers.arxiv_2510_13061.GirardiHowardConjectureOne`,
  `Papers.arxiv_2510_13061.GirardiHowardConjectureTwo`,
  `Papers.arxiv_2510_13061.girardiHowardConjectureOne_def`,
  `Papers.arxiv_2510_13061.girardiHowardConjectureTwo_def`.

## Source correspondence

- Section 1 (`sec:intro`), Definition (`def:test_curve`): `IsUnitSpeedC1CurveOn`,
  `IsTestCurveWithOn`, `IsTestCurveOn`.
- Section 1, strongly nowhere differentiable definition, directional-derivative remark, and
  coordinate-sum / diagonal observations: `IsStronglyNowhereDiffOn`,
  `IsStronglyNowhereDiffOnFun`, `IsStronglyNowhereDiffOnContinuousMap`,
  `not_differentiableAt_line_of_isStronglyNowhereDiffOn`,
  `not_differentiableAt_of_isStronglyNowhereDiffOn`,
  `not_differentiableAt_sum_of_nowhere_diff`, `not_differentiableAt_sub_coord`,
  `sub_coord_contDiff_on_diagonal`.
- Section 2 (`section:main_example`), globally and locally precisely `C^{0,\alpha}` (`eq:b-infty`):
  `IsPreciselyHolder`, `IsPreciselyHolderAt`.
- Section 4, Conjectures (`conj:1` and `conj:2`): `GirardiHowardConjectureOne`,
  `GirardiHowardConjectureTwo`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2510_13061

open Filter Set Topology
open scoped ENNReal NNReal

section Definitions

/-- Unit-speed `C^1` curve on `[a, b]` (`Analysis.IsUnitSpeedC1CurveOn`). -/
abbrev IsUnitSpeedC1CurveOn := @Analysis.IsUnitSpeedC1CurveOn

/-- `C^{1,\gamma}` test curve on `[a, b]` (`Analysis.IsTestCurveWithOn`). -/
abbrev IsTestCurveWithOn := @Analysis.IsTestCurveWithOn

/-- `C^{1,\gamma}` test curve on `[a, b]` for some `γ ∈ (0, 1]` (`Analysis.IsTestCurveOn`). -/
abbrev IsTestCurveOn := @Analysis.IsTestCurveOn

/-- Line parameterization `s ↦ x + s • v` (`EuclideanSpace.unitLineCurve`). -/
abbrev unitLineCurve := @EuclideanSpace.unitLineCurve

/-- Strong nowhere differentiability on `U` for `f : U → ℝ`
(`EuclideanSpace.IsStronglyNowhereDiffOn`). -/
abbrev IsStronglyNowhereDiffOn := @EuclideanSpace.IsStronglyNowhereDiffOn

/-- Strong nowhere differentiability on `U` for `f : EuclideanSpace ℝ (Fin d) → ℝ`
(`EuclideanSpace.IsStronglyNowhereDiffOnFun`). -/
abbrev IsStronglyNowhereDiffOnFun := @EuclideanSpace.IsStronglyNowhereDiffOnFun

/-- Strong nowhere differentiability on `U` for `f : C(closure U, ℝ)`
(`ContinuousMap.IsStronglyNowhereDiffOn`). -/
abbrev IsStronglyNowhereDiffOnContinuousMap := @ContinuousMap.IsStronglyNowhereDiffOn

/-- Pointwise precise `C^{0,\alpha}` regularity at `x₀` relative to `I`
(`Real.IsPreciselyHolderAt`). -/
abbrev IsPreciselyHolderAt := Real.IsPreciselyHolderAt

/-- Global precise `C^{0,\alpha}` regularity on `ℝ` (`Real.IsPreciselyHolder`). -/
abbrev IsPreciselyHolder := Real.IsPreciselyHolder

/-- Girardi–Howard Conjecture 1 (`EuclideanSpace.GirardiHowardConjectureOne`). -/
abbrev GirardiHowardConjectureOne := EuclideanSpace.GirardiHowardConjectureOne

/-- Girardi–Howard Conjecture 2 (`EuclideanSpace.GirardiHowardConjectureTwo`). -/
abbrev GirardiHowardConjectureTwo := @EuclideanSpace.GirardiHowardConjectureTwo

end Definitions

section SectionOneAPI

/-- Characterization of `IsUnitSpeedC1CurveOn`. -/
theorem isUnitSpeedC1CurveOn_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b : ℝ} {c : ℝ → E} :
    IsUnitSpeedC1CurveOn a b c ↔
      a < b ∧ ContDiffOn ℝ 1 c (Icc a b) ∧
        ∀ s ∈ Icc a b, ‖derivWithin c (Icc a b) s‖ = 1 :=
  Analysis.isUnitSpeedC1CurveOn_iff

/-- Characterization of `IsTestCurveWithOn`. -/
theorem isTestCurveWithOn_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {γ a b : ℝ} {c : ℝ → E} :
    IsTestCurveWithOn γ a b c ↔
      γ ∈ Ioc 0 1 ∧ IsUnitSpeedC1CurveOn a b c ∧
        ∃ ρ : ℝ, 0 ≤ ρ ∧ ∀ s₁ ∈ Icc a b, ∀ s₂ ∈ Icc a b,
          ‖derivWithin c (Icc a b) s₂ - derivWithin c (Icc a b) s₁‖ ≤
            ρ * |s₂ - s₁| ^ γ :=
  Analysis.isTestCurveWithOn_iff

/-- Characterization of `IsTestCurveOn`. -/
theorem isTestCurveOn_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b : ℝ} {c : ℝ → E} :
    IsTestCurveOn a b c ↔ ∃ γ : ℝ, IsTestCurveWithOn γ a b c :=
  Analysis.isTestCurveOn_iff

/-- Evaluation of `unitLineCurve`. -/
theorem unitLineCurve_apply {d : ℕ} (x v : EuclideanSpace ℝ (Fin d)) (s : ℝ) :
    unitLineCurve x v s = x + s • v :=
  EuclideanSpace.unitLineCurve_apply x v s

/-- A unit-speed line segment is a unit-speed `C^1` curve on `[a, b]`. -/
theorem isUnitSpeedC1CurveOn_unitLineCurve {d : ℕ} {x v : EuclideanSpace ℝ (Fin d)}
    (hv : ‖v‖ = 1) {a b : ℝ} (hab : a < b) :
    IsUnitSpeedC1CurveOn a b (unitLineCurve x v) :=
  EuclideanSpace.isUnitSpeedC1CurveOn_unitLineCurve hv hab

/-- A unit-speed line segment is a `C^{1,\gamma}` test curve on `[a, b]`. -/
theorem isTestCurveWithOn_unitLineCurve {d : ℕ} {x v : EuclideanSpace ℝ (Fin d)}
    (hv : ‖v‖ = 1) {γ a b : ℝ} (hγ : γ ∈ Ioc 0 1) (hab : a < b) :
    IsTestCurveWithOn γ a b (unitLineCurve x v) :=
  EuclideanSpace.isTestCurveWithOn_unitLineCurve hv hγ hab

/-- A unit-speed line segment is a test curve on `[a, b]`. -/
theorem isTestCurveOn_unitLineCurve {d : ℕ} {x v : EuclideanSpace ℝ (Fin d)}
    (hv : ‖v‖ = 1) {a b : ℝ} (hab : a < b) :
    IsTestCurveOn a b (unitLineCurve x v) :=
  EuclideanSpace.isTestCurveOn_unitLineCurve hv hab

/-- Equivalence between `IsStronglyNowhereDiffOn` on `U.domRestrict g` and
`IsStronglyNowhereDiffOnFun` on `g`. -/
theorem isStronglyNowhereDiffOn_restrict_iff {d : ℕ} {U : Set (EuclideanSpace ℝ (Fin d))}
    {g : EuclideanSpace ℝ (Fin d) → ℝ} :
    IsStronglyNowhereDiffOn U (U.domRestrict g) ↔ IsStronglyNowhereDiffOnFun U g :=
  EuclideanSpace.isStronglyNowhereDiffOn_restrict_iff

/-- Characterization of `IsStronglyNowhereDiffOnContinuousMap` via zero extension from
`closure U`. -/
theorem isStronglyNowhereDiffOnContinuousMap_iff_extend {d : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin d))} {f : C(closure U, ℝ)} :
    IsStronglyNowhereDiffOnContinuousMap U f ↔
      IsStronglyNowhereDiffOnFun U (Function.extend Subtype.val f 0) :=
  ContinuousMap.isStronglyNowhereDiffOn_iff_extend

/-- Section 1 directional derivative observation: a strongly nowhere differentiable function on
an open set `U` has no directional derivative at `0` along any unit vector `v` from any `x ∈ U`. -/
theorem not_differentiableAt_line_of_isStronglyNowhereDiffOn {d : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin d))} {f : U → ℝ}
    (hf : IsStronglyNowhereDiffOn U f) (hU : IsOpen U) {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ U) {v : EuclideanSpace ℝ (Fin d)} (hv : ‖v‖ = 1) :
    ¬ DifferentiableAt ℝ (fun t : ℝ ↦ Function.extend Subtype.val f 0 (x + t • v)) 0 :=
  hf.not_differentiableAt_line hU hx hv

/-- If `1 ≤ d` and `f : U → ℝ` is strongly nowhere differentiable on an open set `U`, then its
zero extension `Function.extend Subtype.val f 0` is not differentiable at any `x ∈ U`. -/
theorem not_differentiableAt_of_isStronglyNowhereDiffOn {d : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin d))} {f : U → ℝ}
    (hf : IsStronglyNowhereDiffOn U f) (hd : 1 ≤ d) (hU : IsOpen U)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ U) :
    ¬ DifferentiableAt ℝ (Function.extend Subtype.val f 0) x :=
  hf.not_differentiableAt hd hU hx

/-- Section 1 observation: a separated coordinate sum `z ↦ ∑ i, g i (z i)` of nowhere
differentiable functions `g i : ℝ → ℝ` is nowhere differentiable on `EuclideanSpace ℝ (Fin d)`
(provided `Fin d` is nonempty, i.e. given `j : Fin d`). -/
theorem not_differentiableAt_sum_of_nowhere_diff {d : ℕ} {g : Fin d → ℝ → ℝ}
    (hg : ∀ j y, ¬ DifferentiableAt ℝ (g j) y) (x : EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    ¬ DifferentiableAt ℝ (fun z : EuclideanSpace ℝ (Fin d) ↦ ∑ i : Fin d, g i (z i)) x := by
  intro hdiff
  let c : ℝ → EuclideanSpace ℝ (Fin d) :=
    fun t ↦ x + (t - x j) • EuclideanSpace.basisFun (Fin d) ℝ j
  have hcx : c (x j) = x := by simp [c]
  have hc_diff : DifferentiableAt ℝ c (x j) :=
    (contDiff_const.add
      ((contDiff_id.sub contDiff_const).smul contDiff_const)).differentiable
      (n := 1) one_ne_zero (x j)
  have hdiff' :
      DifferentiableAt ℝ (fun z : EuclideanSpace ℝ (Fin d) ↦ ∑ i : Fin d, g i (z i)) (c (x j)) :=
    hcx.symm ▸ hdiff
  have hcomp : DifferentiableAt ℝ (fun t : ℝ ↦ ∑ i : Fin d, g i (c t i)) (x j) :=
    hdiff'.fun_comp' (x j) hc_diff
  have hsum_eq : (fun t : ℝ ↦ ∑ i : Fin d, g i (c t i)) =
      fun t : ℝ ↦ g j t + ∑ i ∈ Finset.univ.erase j, g i (x i) := by
    ext t
    rw [← Finset.add_sum_erase Finset.univ (fun i ↦ g i (c t i)) (Finset.mem_univ j)]
    congr 1
    · have hcoord_j : c t j = t := by
        simp [c]
      rw [hcoord_j]
    · refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hij : i ≠ j := (Finset.ne_of_mem_erase hi)
      have hcoord_i : c t i = x i := by
        simp [c, hij]
      rw [hcoord_i]
  rw [hsum_eq] at hcomp
  have hg_diff : DifferentiableAt ℝ (g j) (x j) := by
    simpa using hcomp.sub (differentiableAt_const (∑ i ∈ Finset.univ.erase j, g i (x i)))
  exact hg j (x j) hg_diff

/-- Section 1 observation: for any nowhere differentiable `g : ℝ → ℝ`, the difference
`z ↦ g (z 0) - g (z 1)` is nowhere differentiable on `EuclideanSpace ℝ (Fin 2)`. -/
theorem not_differentiableAt_sub_coord {g : ℝ → ℝ} (hg : ∀ y, ¬ DifferentiableAt ℝ g y)
    (x : EuclideanSpace ℝ (Fin 2)) :
    ¬ DifferentiableAt ℝ (fun z : EuclideanSpace ℝ (Fin 2) ↦ g (z 0) - g (z 1)) x := by
  let gs : Fin 2 → ℝ → ℝ := ![g, fun y ↦ -g y]
  have hgs : ∀ j y, ¬ DifferentiableAt ℝ (gs j) y := by
    intro j y
    fin_cases j
    · exact hg y
    · intro hneg
      have hpos : DifferentiableAt ℝ (fun t : ℝ ↦ - -g t) y := hneg.neg
      have heq : (fun t : ℝ ↦ - -g t) = g := by ext t; exact neg_neg (g t)
      exact hg y (heq ▸ hpos)
  have hsum_eq : (fun z : EuclideanSpace ℝ (Fin 2) ↦ ∑ i : Fin 2, gs i (z i)) =
      fun z : EuclideanSpace ℝ (Fin 2) ↦ g (z 0) - g (z 1) := by
    ext z
    simp [gs, Fin.sum_univ_two, sub_eq_add_neg]
  exact hsum_eq ▸ not_differentiableAt_sum_of_nowhere_diff hgs x 0

/-- Section 1 diagonal observation: for any `g : ℝ → ℝ`, the restriction `t ↦ g t - g t` along
the diagonal is smooth (`ContDiff ℝ ⊤`). -/
theorem sub_coord_contDiff_on_diagonal (g : ℝ → ℝ) :
    ContDiff ℝ ⊤ (fun t : ℝ ↦ g t - g t) := by
  simpa [sub_self] using (contDiff_const : ContDiff ℝ ⊤ (fun _ : ℝ ↦ (0 : ℝ)))

/-- Characterization of `IsPreciselyHolderAt`. -/
theorem isPreciselyHolderAt_iff (α : ℝ) (I : Set ℝ) (f : ℝ → ℝ) (x₀ : ℝ) :
    IsPreciselyHolderAt α I f x₀ ↔
      0 < α ∧ x₀ ∈ I ∧
        Filter.limsup (fun x ↦ ENNReal.ofReal (|f x - f x₀| / |x - x₀| ^ α))
          (𝓝[I \ {x₀}] x₀) < ⊤ ∧
        ∀ β : ℝ, α < β →
          Filter.limsup (fun x ↦ ENNReal.ofReal (|f x - f x₀| / |x - x₀| ^ β))
            (𝓝[I \ {x₀}] x₀) = ⊤ :=
  Real.isPreciselyHolderAt_iff α I f x₀

/-- Characterization of `IsPreciselyHolder`. -/
theorem isPreciselyHolder_iff (α : ℝ) (f : ℝ → ℝ) :
    IsPreciselyHolder α f ↔
      0 < α ∧ (∃ C : ℝ, 0 < C ∧ ∀ x y : ℝ, |f x - f y| ≤ C * |x - y| ^ α) ∧
        ∀ y β : ℝ, α < β →
          Filter.limsup (fun x ↦ ENNReal.ofReal (|f x - f y| / |x - y| ^ β))
            (𝓝[≠] y) = ⊤ :=
  Real.isPreciselyHolder_iff α f

/-- Equivalence between `IsPreciselyHolderAt` and a local `α`-Hölder bound on `𝓝[I] x₀`
together with `⊤` limsups for all `β > α`. -/
theorem isPreciselyHolderAt_iff_exists_bound {α : ℝ} {I : Set ℝ} {f : ℝ → ℝ} {x₀ : ℝ} :
    IsPreciselyHolderAt α I f x₀ ↔
      0 < α ∧ x₀ ∈ I ∧
        (∃ C : ℝ, 0 < C ∧ ∀ᶠ x in 𝓝[I] x₀, |f x - f x₀| ≤ C * |x - x₀| ^ α) ∧
        ∀ β : ℝ, α < β →
          Filter.limsup (fun x ↦ ENNReal.ofReal (|f x - f x₀| / |x - x₀| ^ β))
            (𝓝[I \ {x₀}] x₀) = ⊤ :=
  Real.isPreciselyHolderAt_iff_exists_bound

/-- Definitional unfolding of `GirardiHowardConjectureOne`. -/
theorem girardiHowardConjectureOne_def (d : ℕ) :
    GirardiHowardConjectureOne d =
      (∃ f : EuclideanSpace ℝ (Fin d) → ℝ, Continuous f ∧
        ∀ (a b : ℝ) (c : ℝ → EuclideanSpace ℝ (Fin d)),
          IsUnitSpeedC1CurveOn a b c → ∀ s ∈ Ioo a b, ¬ DifferentiableAt ℝ (f ∘ c) s) :=
  EuclideanSpace.girardiHowardConjectureOne_def d

/-- Definitional unfolding of `GirardiHowardConjectureTwo`. -/
theorem girardiHowardConjectureTwo_def {d : ℕ} (U : Set (EuclideanSpace ℝ (Fin d))) :
    GirardiHowardConjectureTwo U =
      (IsOpen U → Bornology.IsBounded U →
        ∃ G : Set C(closure U, ℝ), IsGδ G ∧ Dense G ∧
          ∀ f ∈ G, ∀ (a b : ℝ) (c : ℝ → EuclideanSpace ℝ (Fin d)),
            IsUnitSpeedC1CurveOn a b c → MapsTo c (Icc a b) U →
              ∀ s ∈ Ioo a b, ¬ DifferentiableAt ℝ (Function.extend Subtype.val f 0 ∘ c) s) :=
  EuclideanSpace.girardiHowardConjectureTwo_def U

end SectionOneAPI

end Papers.arxiv_2510_13061
