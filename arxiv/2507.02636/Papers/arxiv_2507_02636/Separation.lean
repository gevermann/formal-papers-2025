module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ning Qi, Yousuf Baker, Bolun Xu, "Online
   Convex Optimization for Coordinated Long-Term and Short-Term Isolated Microgrid Dispatch",
   arXiv:2507.02636 (v2), https://arxiv.org/abs/2507.02636, DOI:
   https://doi.org/10.1016/j.apenergy.2026.127725. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_02636.Defs
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Order.Filter.Extr

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Separation Equivalence and Long-Term Trajectory Tracking

This module formalizes Proposition 1 and Appendix A of Ning Qi, Yousuf Baker, and Bolun Xu,
*"Online Convex Optimization for
Coordinated Long-Term and Short-Term Isolated Microgrid Dispatch"* (`arXiv:2507.02636v2`), using
standard Lean axioms.

## Source Mapping (`OCO.tex`)

- `prop_separation_general`, `prop_separation_strictConvex`, `prop_separation_microgrid`,
  `sed_minimizer_unique_of_meritOrder`, `prop_separation_microgrid_unique_of_meritOrder`:
  Proposition 1 (`\label{prop:separation}`, `OCO.tex:229-234`), establishing multi-period
  decomposition into independent single-period subproblems, uniqueness under strict convexity,
  specialization to the convex hull reformulation `\eqref{eq:reformulation}` and SED
  `\eqref{eq:SED}`, and uniqueness of the linear SED minimizer under economic merit order
  $0 < c^{\mathrm{d}} < c^{\mathrm{l}}$.
- `prop_separation_linear_not_strictConvex_witness`, `prop_separation_strictConvex_witness`,
  `prop_separation_microgrid_witness`: Concrete non-degenerate witnesses demonstrating convexity
  without strict convexity of the linear SED stage cost on a non-singleton slice, joint
  satisfiability of the strictly convex separation theorem, and joint satisfiability of the
  microgrid merit-order separation theorem.
- `ldesSoc_telescope`, `ldesSoc_telescope_prevSoc`, `appendix1_terminal_tracking_eq`,
  `appendix1_index_shift_eq`, `appendix1_tracking_implies_contract_approx`,
  `appendix1_tracking_implies_contract_exact`, `appendix1_witness`: Appendix A
  (`\label{appendix1}`, `OCO.tex:570-578`), establishing exact telescoping of convex-hull LDES
  SoC dynamics `\eqref{E-power-H-1}`, equivalence between terminal contract penalty and
  per-period SoC reference tracking, the exact index-shifted identity matching the summation
  indices in `OCO.tex:575`, contract compliance bounds, and a concrete 3-period witness.
-/

public section

namespace Papers.arxiv_2507_02636

open scoped BigOperators

/-! ### Solution Equivalence and Separability -/

/-- General multi-period separation theorem: if `(xStar, yStar)` minimizes a time-separable
additive objective subject to single-period constraints `P` and inter-temporal constraints `Q`,
then `xStar t` minimizes the single-period objective at `yStar t` for every `t < T`. Conversely,
any feasible sequence `x` of single-period minimizers at `yStar` forms a globally optimal pair
`(x, yStar)` achieving the same optimal objective value. -/
theorem prop_separation_general {X Y : Type*} (T : ℕ) (f : ℕ → X → Y → ℝ)
    (P : ℕ → X → Y → Prop) (Q : (ℕ → Y) → Prop) (xStar : ℕ → X) (yStar : ℕ → Y)
    (hFeas : (∀ t < T, P t (xStar t) (yStar t)) ∧ Q yStar)
    (hMin : IsMinOn (fun p : (ℕ → X) × (ℕ → Y) ↦ ∑ t ∈ Finset.range T, f t (p.1 t) (p.2 t))
      {p | (∀ t < T, P t (p.1 t) (p.2 t)) ∧ Q p.2} (xStar, yStar)) :
    (∀ t < T, IsMinOn (fun u ↦ f t u (yStar t)) {u | P t u (yStar t)} (xStar t)) ∧
      (∀ x : ℕ → X,
        (∀ t < T, P t (x t) (yStar t) ∧
          IsMinOn (fun u ↦ f t u (yStar t)) {u | P t u (yStar t)} (x t)) →
        ((∀ t < T, P t (x t) (yStar t)) ∧ Q yStar) ∧
          IsMinOn (fun p : (ℕ → X) × (ℕ → Y) ↦ ∑ t ∈ Finset.range T, f t (p.1 t) (p.2 t))
            {p | (∀ t < T, P t (p.1 t) (p.2 t)) ∧ Q p.2} (x, yStar) ∧
          ∑ t ∈ Finset.range T, f t (x t) (yStar t) =
            ∑ t ∈ Finset.range T, f t (xStar t) (yStar t)) := by
  have hForward : ∀ t < T,
      IsMinOn (fun u ↦ f t u (yStar t)) {u | P t u (yStar t)} (xStar t) := by
    intro t ht u hu
    let x' : ℕ → X := Function.update xStar t u
    have hx'Feas : (x', yStar) ∈ {p : (ℕ → X) × (ℕ → Y) |
        (∀ τ < T, P τ (p.1 τ) (p.2 τ)) ∧ Q p.2} := by
      refine ⟨fun τ hτ ↦ ?_, hFeas.2⟩
      by_cases hEq : τ = t
      · subst hEq
        simpa [x'] using hu
      · simpa [x', Function.update_of_ne hEq] using hFeas.1 τ hτ
    have hLe : ∑ τ ∈ Finset.range T, f τ (xStar τ) (yStar τ) ≤
        ∑ τ ∈ Finset.range T, f τ (x' τ) (yStar τ) := hMin hx'Feas
    have htMem : t ∈ Finset.range T := Finset.mem_range.mpr ht
    rw [← Finset.add_sum_erase _ _ htMem, ← Finset.add_sum_erase _ _ htMem] at hLe
    have hEraseEq :
        ∑ τ ∈ (Finset.range T).erase t, f τ (x' τ) (yStar τ) =
          ∑ τ ∈ (Finset.range T).erase t, f τ (xStar τ) (yStar τ) := by
      refine Finset.sum_congr rfl fun τ hτ ↦ ?_
      have hNe : τ ≠ t := (Finset.mem_erase.mp hτ).1
      simp [x', Function.update_of_ne hNe]
    rw [hEraseEq] at hLe
    have hx't : x' t = u := Function.update_self t u xStar
    rw [hx't] at hLe
    exact le_of_add_le_add_right hLe
  refine ⟨hForward, fun x hx ↦ ?_⟩
  have hSumEq : ∑ t ∈ Finset.range T, f t (x t) (yStar t) =
      ∑ t ∈ Finset.range T, f t (xStar t) (yStar t) := by
    refine Finset.sum_congr rfl fun t ht ↦ ?_
    have ht' : t < T := Finset.mem_range.mp ht
    exact le_antisymm ((hx t ht').2 (hFeas.1 t ht')) (hForward t ht' (hx t ht').1)
  refine ⟨⟨fun t ht ↦ (hx t ht).1, hFeas.2⟩, ?_, hSumEq⟩
  intro p hp
  simpa [hSumEq] using hMin hp

/-- Strict-convexity uniqueness of separated single-period subproblems: when the single-period
feasible set at `yStar t` is convex and the stage cost is strictly convex on it for every
`t < T`, `xStar t` is the unique minimizer of each subproblem. -/
theorem prop_separation_strictConvex {E Y : Type*} [AddCommGroup E] [Module ℝ E]
    (T : ℕ) (f : ℕ → E → Y → ℝ) (P : ℕ → E → Y → Prop) (Q : (ℕ → Y) → Prop)
    (xStar : ℕ → E) (yStar : ℕ → Y)
    (hFeas : (∀ t < T, P t (xStar t) (yStar t)) ∧ Q yStar)
    (hMin : IsMinOn (fun p : (ℕ → E) × (ℕ → Y) ↦ ∑ t ∈ Finset.range T, f t (p.1 t) (p.2 t))
      {p | (∀ t < T, P t (p.1 t) (p.2 t)) ∧ Q p.2} (xStar, yStar))
    (hConv : ∀ t < T, Convex ℝ {u | P t u (yStar t)})
    (hStrict : ∀ t < T, StrictConvexOn ℝ {u | P t u (yStar t)} (fun u ↦ f t u (yStar t))) :
    ∀ t < T, IsMinOn (fun u ↦ f t u (yStar t)) {u | P t u (yStar t)} (xStar t) ∧
      ∀ x : E, P t x (yStar t) →
        IsMinOn (fun u ↦ f t u (yStar t)) {u | P t u (yStar t)} x → x = xStar t := by
  have hSep := (prop_separation_general T f P Q xStar yStar hFeas hMin).1
  intro t ht
  refine ⟨hSep t ht, fun x hxFeas hxMin ↦ ?_⟩
  by_contra hNe
  have hHalfPos : (0 : ℝ) < (1 / 2 : ℝ) := by norm_num
  have hHalfSum : (1 / 2 : ℝ) + (1 / 2 : ℝ) = 1 := by norm_num
  have hMidMem : (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • xStar t ∈ {u | P t u (yStar t)} :=
    hConv t ht hxFeas (hFeas.1 t ht) hHalfPos.le hHalfPos.le hHalfSum
  have hMidLt : f t ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • xStar t) (yStar t) <
      (1 / 2 : ℝ) * f t x (yStar t) + (1 / 2 : ℝ) * f t (xStar t) (yStar t) := by
    simpa [smul_eq_mul] using
      (hStrict t ht).2 hxFeas (hFeas.1 t ht) hNe hHalfPos hHalfPos hHalfSum
  have hEqVal : f t x (yStar t) = f t (xStar t) (yStar t) :=
    le_antisymm (hxMin (hFeas.1 t ht)) (hSep t ht hxFeas)
  have hGe : f t (xStar t) (yStar t) ≤
      f t ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • xStar t) (yStar t) := hSep t ht hMidMem
  linarith

/-- Specialization of multi-period separation to the microgrid convex hull reformulation and
single-period economic dispatch (SED). -/
theorem prop_separation_microgrid (p : MicrogridParams) {M : ℕ} (s : ConvexHullSamples M)
    (xStar : ℕ → SinglePeriodDecision) (yStar : ℕ → CoupledDecision M)
    (hFeas : ReformFeasible p s xStar yStar)
    (hMin : IsMinOn (fun z : (ℕ → SinglePeriodDecision) × (ℕ → CoupledDecision M) ↦
        reformObjective p s z.1 z.2)
      {z | ReformFeasible p s z.1 z.2} (xStar, yStar)) :
    (∀ t < p.T, IsMinOn (fun x ↦ sedStageCost p s x (yStar t))
        {x | SedFeasible p s t (yStar t) x} (xStar t)) ∧
      (∀ x : ℕ → SinglePeriodDecision,
        (∀ t < p.T, SedFeasible p s t (yStar t) (x t) ∧
          IsMinOn (fun u ↦ sedStageCost p s u (yStar t))
            {u | SedFeasible p s t (yStar t) u} (x t)) →
        ReformFeasible p s x yStar ∧
          IsMinOn (fun z : (ℕ → SinglePeriodDecision) × (ℕ → CoupledDecision M) ↦
              reformObjective p s z.1 z.2)
            {z | ReformFeasible p s z.1 z.2} (x, yStar) ∧
          reformObjective p s x yStar = reformObjective p s xStar yStar) := by
  have hFeas' : (∀ t < p.T, ReformSingleFeasible p s t (xStar t) (yStar t)) ∧
      ReformCoupledFeasible p s yStar := (reformFeasible_iff p s xStar yStar).mp hFeas
  have hMin' : IsMinOn (fun z : (ℕ → SinglePeriodDecision) × (ℕ → CoupledDecision M) ↦
      ∑ t ∈ Finset.range p.T, reformStageCost p s (z.1 t) (z.2 t))
      {z | (∀ t < p.T, ReformSingleFeasible p s t (z.1 t) (z.2 t)) ∧
        ReformCoupledFeasible p s z.2} (xStar, yStar) := by
    intro z hz
    have hMem : z ∈ {w : (ℕ → SinglePeriodDecision) × (ℕ → CoupledDecision M) |
        ReformFeasible p s w.1 w.2} := (reformFeasible_iff p s z.1 z.2).mpr hz
    simpa [reformObjective_apply] using hMin hMem
  have hGen := prop_separation_general p.T (fun _ x y ↦ reformStageCost p s x y)
    (ReformSingleFeasible p s) (ReformCoupledFeasible p s) xStar yStar hFeas' hMin'
  refine ⟨fun t ht ↦ ?_, fun x hx ↦ ?_⟩
  · intro u hu
    simpa [sedStageCost_apply] using hGen.1 t ht ((sedFeasible_iff p s t (yStar t) u).mp hu)
  · have hx' : ∀ t < p.T, ReformSingleFeasible p s t (x t) (yStar t) ∧
        IsMinOn (fun u ↦ reformStageCost p s u (yStar t))
          {u | ReformSingleFeasible p s t u (yStar t)} (x t) := by
      intro t ht
      refine ⟨(sedFeasible_iff p s t (yStar t) (x t)).mp (hx t ht).1, fun u hu ↦ ?_⟩
      simpa [sedStageCost_apply] using (hx t ht).2 ((sedFeasible_iff p s t (yStar t) u).mpr hu)
    obtain ⟨hF, hM, hEq⟩ := hGen.2 x hx'
    refine ⟨(reformFeasible_iff p s x yStar).mpr hF, ?_, ?_⟩
    · intro z hz
      have hMem : z ∈ {w : (ℕ → SinglePeriodDecision) × (ℕ → CoupledDecision M) |
          (∀ t < p.T, ReformSingleFeasible p s t (w.1 t) (w.2 t)) ∧
            ReformCoupledFeasible p s w.2} := (reformFeasible_iff p s z.1 z.2).mp hz
      simpa [reformObjective_apply] using hM hMem
    · simpa [reformObjective_apply] using hEq

/-- Under strict economic merit order `0 < cDG < cLoad`, any two minimizers of the linear SED
stage cost over the single-period feasible set at a fixed coupled decision `y` are equal. -/
theorem sed_minimizer_unique_of_meritOrder (p : MicrogridParams) {M : ℕ}
    (s : ConvexHullSamples M) (t : ℕ) (y : CoupledDecision M)
    (hcDG : 0 < p.cDG) (hMerit : p.cDG < p.cLoad)
    {x₁ x₂ : SinglePeriodDecision}
    (hFeas₁ : SedFeasible p s t y x₁) (hFeas₂ : SedFeasible p s t y x₂)
    (hMin₁ : IsMinOn (fun x ↦ sedStageCost p s x y) {x | SedFeasible p s t y x} x₁)
    (hMin₂ : IsMinOn (fun x ↦ sedStageCost p s x y) {x | SedFeasible p s t y x} x₂) :
    x₁ = x₂ := by
  have hf₁ := (reformSingleFeasible_iff p s t x₁ y).mp ((sedFeasible_iff p s t y x₁).mp hFeas₁)
  have hf₂ := (reformSingleFeasible_iff p s t x₂ y).mp ((sedFeasible_iff p s t y x₂).mp hFeas₂)
  rcases hf₁ with ⟨_, _, _, _, _, _, hBal₁⟩
  rcases hf₂ with ⟨_, _, _, _, _, _, hBal₂⟩
  have hCostEq : sedStageCost p s x₁ y = sedStageCost p s x₂ y :=
    le_antisymm (hMin₁ hFeas₂) (hMin₂ hFeas₁)
  simp only [sedStageCost_apply, reformStageCost_apply] at hCostEq
  have hTrade : (p.cLoad - p.cDG) * (x₂.loadShed - x₁.loadShed) =
      p.cDG * (x₂.resGen - x₁.resGen) := by
    have hDiff : p.cLoad * (x₂.loadShed - x₁.loadShed) + p.cDG * (x₂.dgPower - x₁.dgPower) = 0 :=
      by linarith
    have hDg : x₂.dgPower - x₁.dgPower =
        (x₁.resGen - x₂.resGen) + (x₁.loadShed - x₂.loadShed) := by linarith
    rw [hDg] at hDiff
    linarith
  have hNoLt : ∀ a b : SinglePeriodDecision,
      SedFeasible p s t y a → SedFeasible p s t y b →
      IsMinOn (fun x ↦ sedStageCost p s x y) {x | SedFeasible p s t y x} a →
      (p.cLoad - p.cDG) * (b.loadShed - a.loadShed) = p.cDG * (b.resGen - a.resGen) →
      ¬ a.resGen < b.resGen := by
    intro a b haF hbF haMin hTr hLt
    have hfa := (reformSingleFeasible_iff p s t a y).mp ((sedFeasible_iff p s t y a).mp haF)
    have hfb := (reformSingleFeasible_iff p s t b y).mp ((sedFeasible_iff p s t y b).mp hbF)
    rcases hfa with ⟨_, hadMax, halMin, halMax, _, _, haBal⟩
    rcases hfb with ⟨hbdMin, _, _, _, hbrMin, hbrMax, hbBal⟩
    have hlLt : a.loadShed < b.loadShed := by
      have hRhsPos : 0 < p.cDG * (b.resGen - a.resGen) := mul_pos hcDG (sub_pos.mpr hLt)
      have hLhsPos : 0 < (p.cLoad - p.cDG) * (b.loadShed - a.loadShed) := by linarith
      have hSubPos : 0 < b.loadShed - a.loadShed :=
        pos_of_mul_pos_right hLhsPos (sub_pos.mpr hMerit).le
      linarith
    let c : SinglePeriodDecision :=
      { resGen := b.resGen
        loadShed := a.loadShed
        dgPower := a.dgPower - (b.resGen - a.resGen) }
    have hcFeas : SedFeasible p s t y c := by
      rw [sedFeasible_iff, reformSingleFeasible_iff]
      refine ⟨?_, ?_, halMin, halMax, hbrMin, hbrMax, ?_⟩
      · change p.dMin ≤ a.dgPower - (b.resGen - a.resGen)
        linarith
      · change a.dgPower - (b.resGen - a.resGen) ≤ p.dMax
        linarith
      · change b.resGen + (a.dgPower - (b.resGen - a.resGen)) + y.besDis - y.besCh +
            y.ldesDisPower s - y.ldesChPower s + a.loadShed = p.load t
        linarith
    have hcGe : sedStageCost p s a y ≤ sedStageCost p s c y := haMin hcFeas
    simp only [sedStageCost_apply, reformStageCost_apply] at hcGe
    have hDrop : 0 < p.cDG * (b.resGen - a.resGen) := mul_pos hcDG (sub_pos.mpr hLt)
    have hcDg : c.dgPower = a.dgPower - (b.resGen - a.resGen) := rfl
    have hcLoad : c.loadShed = a.loadShed := rfl
    rw [hcDg, hcLoad] at hcGe
    linarith
  have hNotLt₁₂ : ¬ x₁.resGen < x₂.resGen := hNoLt x₁ x₂ hFeas₁ hFeas₂ hMin₁ hTrade
  have hTradeSym : (p.cLoad - p.cDG) * (x₁.loadShed - x₂.loadShed) =
      p.cDG * (x₁.resGen - x₂.resGen) := by linarith
  have hNotLt₂₁ : ¬ x₂.resGen < x₁.resGen := hNoLt x₂ x₁ hFeas₂ hFeas₁ hMin₂ hTradeSym
  have hrEq : x₁.resGen = x₂.resGen := le_antisymm (not_lt.mp hNotLt₂₁) (not_lt.mp hNotLt₁₂)
  have hlEq : x₁.loadShed = x₂.loadShed := by
    have hZero : (p.cLoad - p.cDG) * (x₂.loadShed - x₁.loadShed) = 0 := by
      rw [hrEq, sub_self, mul_zero] at hTrade
      exact hTrade
    have hSub : x₂.loadShed - x₁.loadShed = 0 :=
      (mul_eq_zero.mp hZero).resolve_left (sub_pos.mpr hMerit).ne'
    linarith
  have hdEq : x₁.dgPower = x₂.dgPower := by linarith
  exact SinglePeriodDecision.ext hrEq hlEq hdEq

/-- Exact unique recovery of the globally optimal single-period dispatch trajectory by sequential
SED under strict economic merit order `0 < cDG < cLoad`. -/
theorem prop_separation_microgrid_unique_of_meritOrder (p : MicrogridParams) {M : ℕ}
    (s : ConvexHullSamples M) (xStar : ℕ → SinglePeriodDecision) (yStar : ℕ → CoupledDecision M)
    (hcDG : 0 < p.cDG) (hMerit : p.cDG < p.cLoad)
    (hFeas : ReformFeasible p s xStar yStar)
    (hMin : IsMinOn (fun z : (ℕ → SinglePeriodDecision) × (ℕ → CoupledDecision M) ↦
        reformObjective p s z.1 z.2)
      {z | ReformFeasible p s z.1 z.2} (xStar, yStar)) :
    ∀ t < p.T,
      IsMinOn (fun x ↦ sedStageCost p s x (yStar t))
        {x | SedFeasible p s t (yStar t) x} (xStar t) ∧
      ∀ x : SinglePeriodDecision, SedFeasible p s t (yStar t) x →
        IsMinOn (fun u ↦ sedStageCost p s u (yStar t))
          {u | SedFeasible p s t (yStar t) u} x →
        x = xStar t := by
  have hSep := (prop_separation_microgrid p s xStar yStar hFeas hMin).1
  intro t ht
  have hxStarFeas : SedFeasible p s t (yStar t) (xStar t) :=
    (sedFeasible_iff p s t (yStar t) (xStar t)).mpr
      (((reformFeasible_iff p s xStar yStar).mp hFeas).1 t ht)
  refine ⟨hSep t ht, fun x hxFeas hxMin ↦
    sed_minimizer_unique_of_meritOrder p s t (yStar t) hcDG hMerit hxFeas hxStarFeas hxMin
      (hSep t ht)⟩

/-! ### Non-Vacuity and Sharpness Witnesses for Separation -/

private def witnessMicrogridParams : MicrogridParams :=
  { T := 2
    cLoad := 10
    cDG := 2
    cBES := 1
    cLDES := 1
    dMin := 0
    dMax := 5
    bMax := 1
    eMin := 0
    eMax := 2
    etaCh := 1
    etaDis := 1
    eInit := 0
    pMin := 0
    pMax := 1
    hMin := 0
    hMax := 3
    hInit := 1
    hTarget := 1
    zetaCh := fun _ ↦ 1
    zetaDis := fun _ ↦ 1
    load := fun _ ↦ 3
    res := fun _ ↦ 1 }

private def witnessSamples : ConvexHullSamples 2 :=
  { pCh := ![0, 1]
    hCh := ![0, 1]
    pDis := ![0, 1]
    hDis := ![0, 1] }

private def witnessCoupledZero : CoupledDecision 2 :=
  { besDis := 0
    besCh := 0
    besSoc := 0
    lamDis := ![1, 0]
    lamCh := ![1, 0]
    ldesSoc := 1 }

/-- Concrete non-degenerate microgrid witness showing that the linear SED stage cost is convex
on the single-period feasible set, while failing strict convexity on a non-singleton slice where
renewable generation and diesel output trade off linearly. -/
theorem prop_separation_linear_not_strictConvex_witness :
    ∃ (p : MicrogridParams) (s : ConvexHullSamples 2) (y : CoupledDecision 2),
      let S : Set (ℝ × ℝ × ℝ) :=
        {v | SedFeasible p s 0 y ⟨v.1, v.2.1, v.2.2⟩}
      let g : ℝ × ℝ × ℝ → ℝ :=
        fun v ↦ sedStageCost p s ⟨v.1, v.2.1, v.2.2⟩ y
      (∃ v₁ ∈ S, ∃ v₂ ∈ S, v₁ ≠ v₂) ∧ ConvexOn ℝ S g ∧ ¬ StrictConvexOn ℝ S g := by
  refine ⟨witnessMicrogridParams, witnessSamples, witnessCoupledZero, ?_, ?_, ?_⟩
  · refine ⟨(1, 0, 2), ?_, (0, 0, 3), ?_, by norm_num⟩
    · change SedFeasible witnessMicrogridParams witnessSamples 0 witnessCoupledZero ⟨1, 0, 2⟩
      rw [sedFeasible_iff, reformSingleFeasible_iff]
      simp only [witnessMicrogridParams, witnessSamples, witnessCoupledZero,
        CoupledDecision.ldesDisPower_apply, CoupledDecision.ldesChPower_apply, Fin.sum_univ_two,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      norm_num
    · change SedFeasible witnessMicrogridParams witnessSamples 0 witnessCoupledZero ⟨0, 0, 3⟩
      rw [sedFeasible_iff, reformSingleFeasible_iff]
      simp only [witnessMicrogridParams, witnessSamples, witnessCoupledZero,
        CoupledDecision.ldesDisPower_apply, CoupledDecision.ldesChPower_apply, Fin.sum_univ_two,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      norm_num
  · refine ⟨?_, ?_⟩
    · rintro ⟨u₁, u₂, u₃⟩ hu ⟨v₁, v₂, v₃⟩ hv a b ha hb hab
      change SedFeasible witnessMicrogridParams witnessSamples 0 witnessCoupledZero
        ⟨u₁, u₂, u₃⟩ at hu
      change SedFeasible witnessMicrogridParams witnessSamples 0 witnessCoupledZero
        ⟨v₁, v₂, v₃⟩ at hv
      change SedFeasible witnessMicrogridParams witnessSamples 0 witnessCoupledZero
        ⟨(a • (u₁, u₂, u₃) + b • (v₁, v₂, v₃)).1, (a • (u₁, u₂, u₃) + b • (v₁, v₂, v₃)).2.1,
          (a • (u₁, u₂, u₃) + b • (v₁, v₂, v₃)).2.2⟩
      rw [sedFeasible_iff, reformSingleFeasible_iff] at hu hv ⊢
      rcases hu with ⟨hu₁, hu₂, hu₃, hu₄, hu₅, hu₆, hu₇⟩
      rcases hv with ⟨hv₁, hv₂, hv₃, hv₄, hv₅, hv₆, hv₇⟩
      dsimp only at hu₁ hu₂ hu₃ hu₄ hu₅ hu₆ hu₇ hv₁ hv₂ hv₃ hv₄ hv₅ hv₆ hv₇
      simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul]
      have hMul₁ := mul_le_mul_of_nonneg_left hu₁ ha
      have hMul₁' := mul_le_mul_of_nonneg_left hv₁ hb
      have hMul₂ := mul_le_mul_of_nonneg_left hu₂ ha
      have hMul₂' := mul_le_mul_of_nonneg_left hv₂ hb
      have hMul₄ := mul_le_mul_of_nonneg_left hu₄ ha
      have hMul₄' := mul_le_mul_of_nonneg_left hv₄ hb
      have hMul₆ := mul_le_mul_of_nonneg_left hu₆ ha
      have hMul₆' := mul_le_mul_of_nonneg_left hv₆ hb
      have hBal : a * (u₁ + u₃ + witnessCoupledZero.besDis - witnessCoupledZero.besCh +
          witnessCoupledZero.ldesDisPower witnessSamples -
          witnessCoupledZero.ldesChPower witnessSamples + u₂) +
        b * (v₁ + v₃ + witnessCoupledZero.besDis - witnessCoupledZero.besCh +
          witnessCoupledZero.ldesDisPower witnessSamples -
          witnessCoupledZero.ldesChPower witnessSamples + v₂) =
        a * witnessMicrogridParams.load 0 + b * witnessMicrogridParams.load 0 := by
        rw [hu₇, hv₇]
      have hb' : b = 1 - a := by linarith
      rw [hb'] at hMul₁' hMul₂' hMul₄' hMul₆' hBal ⊢
      refine ⟨by linarith, by linarith, by nlinarith, by linarith, by nlinarith,
        by linarith, by linarith⟩
    · rintro ⟨u₁, u₂, u₃⟩ _ ⟨v₁, v₂, v₃⟩ _ a b _ _ hab
      simp only [sedStageCost_apply, reformStageCost_apply, Prod.smul_mk, Prod.mk_add_mk,
        smul_eq_mul]
      have hb : b = 1 - a := by linarith
      rw [hb]
      exact le_of_eq (by ring)
  · intro hStrict
    have hv₁ : ((1 : ℝ), (0 : ℝ), (2 : ℝ)) ∈
        {v : ℝ × ℝ × ℝ | SedFeasible witnessMicrogridParams witnessSamples 0
          witnessCoupledZero ⟨v.1, v.2.1, v.2.2⟩} := by
      change SedFeasible witnessMicrogridParams witnessSamples 0 witnessCoupledZero ⟨1, 0, 2⟩
      rw [sedFeasible_iff, reformSingleFeasible_iff]
      simp only [witnessMicrogridParams, witnessSamples, witnessCoupledZero,
        CoupledDecision.ldesDisPower_apply, CoupledDecision.ldesChPower_apply, Fin.sum_univ_two,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      norm_num
    have hv₂ : ((0 : ℝ), (0 : ℝ), (3 : ℝ)) ∈
        {v : ℝ × ℝ × ℝ | SedFeasible witnessMicrogridParams witnessSamples 0
          witnessCoupledZero ⟨v.1, v.2.1, v.2.2⟩} := by
      change SedFeasible witnessMicrogridParams witnessSamples 0 witnessCoupledZero ⟨0, 0, 3⟩
      rw [sedFeasible_iff, reformSingleFeasible_iff]
      simp only [witnessMicrogridParams, witnessSamples, witnessCoupledZero,
        CoupledDecision.ldesDisPower_apply, CoupledDecision.ldesChPower_apply, Fin.sum_univ_two,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      norm_num
    have hNe : ((1 : ℝ), (0 : ℝ), (2 : ℝ)) ≠ ((0 : ℝ), (0 : ℝ), (3 : ℝ)) := by norm_num
    have hLt := hStrict.2 hv₁ hv₂ hNe (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
    simp only [sedStageCost_apply, reformStageCost_apply, Prod.smul_mk, Prod.mk_add_mk,
      smul_eq_mul, witnessMicrogridParams, witnessSamples, witnessCoupledZero,
      CoupledDecision.ldesDisPower_apply, Fin.sum_univ_two] at hLt
    norm_num at hLt

/-- Concrete non-singleton strictly convex separable multi-period dispatch witness verifying all
hypotheses and the uniqueness conclusion of `prop_separation_strictConvex` jointly. -/
theorem prop_separation_strictConvex_witness :
    let T : ℕ := 2
    let f : ℕ → ℝ → ℝ → ℝ := fun _ x y ↦ (x - y) ^ 2 + y ^ 2
    let P : ℕ → ℝ → ℝ → Prop := fun _ x _ ↦ x ∈ Set.Icc (0 : ℝ) 2
    let Q : (ℕ → ℝ) → Prop := fun y ↦ y 0 + y 1 = 2 ∧ 0 ≤ y 0 ∧ 0 ≤ y 1
    let xStar : ℕ → ℝ := fun _ ↦ 1
    let yStar : ℕ → ℝ := fun _ ↦ 1
    ((∀ t < T, P t (xStar t) (yStar t)) ∧ Q yStar) ∧
      IsMinOn (fun p : (ℕ → ℝ) × (ℕ → ℝ) ↦ ∑ t ∈ Finset.range T, f t (p.1 t) (p.2 t))
        {p | (∀ t < T, P t (p.1 t) (p.2 t)) ∧ Q p.2} (xStar, yStar) ∧
      (∀ t < T, Convex ℝ {u | P t u (yStar t)}) ∧
      (∀ t < T, StrictConvexOn ℝ {u | P t u (yStar t)} (fun u ↦ f t u (yStar t))) ∧
      (∀ t < T, ∀ x : ℝ, P t x (yStar t) →
        IsMinOn (fun u ↦ f t u (yStar t)) {u | P t u (yStar t)} x → x = xStar t) := by
  intro T f P Q xStar yStar
  have hFeas : (∀ t < T, P t (xStar t) (yStar t)) ∧ Q yStar := by
    refine ⟨fun _ _ ↦ ?_, by norm_num [Q, yStar]⟩
    exact ⟨by norm_num [xStar], by norm_num [xStar]⟩
  have hMin : IsMinOn (fun p : (ℕ → ℝ) × (ℕ → ℝ) ↦ ∑ t ∈ Finset.range T, f t (p.1 t) (p.2 t))
      {p | (∀ t < T, P t (p.1 t) (p.2 t)) ∧ Q p.2} (xStar, yStar) := by
    intro p hp
    rcases hp.2 with ⟨hySum, _, _⟩
    change ∑ t ∈ Finset.range T, f t (xStar t) (yStar t) ≤
      ∑ t ∈ Finset.range T, f t (p.1 t) (p.2 t)
    simp only [T, f, xStar, yStar]
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]
    nlinarith [sq_nonneg (p.1 0 - p.2 0), sq_nonneg (p.1 1 - p.2 1), sq_nonneg (p.2 0 - 1)]
  have hConv : ∀ t < T, Convex ℝ {u | P t u (yStar t)} :=
    fun _ _ ↦ convex_Icc (0 : ℝ) 2
  have hStrict : ∀ t < T, StrictConvexOn ℝ {u | P t u (yStar t)} (fun u ↦ f t u (yStar t)) := by
    intro _ _
    refine ⟨convex_Icc (0 : ℝ) 2, fun u _ v _ hNe a b ha hb hab ↦ ?_⟩
    simp only [f, yStar, smul_eq_mul]
    have hSqPos : 0 < (u - v) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hNe)
    have hId : a * ((u - 1) ^ 2 + 1) + b * ((v - 1) ^ 2 + 1) -
        ((a * u + b * v - 1) ^ 2 + 1) = a * b * (u - v) ^ 2 := by
      have hb' : b = 1 - a := by linarith
      subst hb'
      ring
    nlinarith [mul_pos (mul_pos ha hb) hSqPos]
  have hUniq := prop_separation_strictConvex T f P Q xStar yStar hFeas hMin hConv hStrict
  exact ⟨hFeas, hMin, hConv, hStrict, fun t ht ↦ (hUniq t ht).2⟩

/-- Concrete two-period microgrid witness (`T = 2`, `M = 2`, `0 < cDG < cLoad`) verifying all
hypotheses and the unique recovery conclusion of
`prop_separation_microgrid_unique_of_meritOrder` jointly. -/
theorem prop_separation_microgrid_witness :
    ∃ (p : MicrogridParams) (s : ConvexHullSamples 2)
      (xStar : ℕ → SinglePeriodDecision) (yStar : ℕ → CoupledDecision 2),
      p.T = 2 ∧ 0 < p.cDG ∧ p.cDG < p.cLoad ∧ ReformFeasible p s xStar yStar ∧
        IsMinOn (fun z : (ℕ → SinglePeriodDecision) × (ℕ → CoupledDecision 2) ↦
            reformObjective p s z.1 z.2)
          {z | ReformFeasible p s z.1 z.2} (xStar, yStar) ∧
        (∀ t < p.T, ∀ x : SinglePeriodDecision, SedFeasible p s t (yStar t) x →
          IsMinOn (fun u ↦ sedStageCost p s u (yStar t))
            {u | SedFeasible p s t (yStar t) u} x → x = xStar t) := by
  let p := witnessMicrogridParams
  let s := witnessSamples
  let xStar : ℕ → SinglePeriodDecision := fun _ ↦ ⟨1, 0, 2⟩
  let yStar : ℕ → CoupledDecision 2 := fun _ ↦ witnessCoupledZero
  have hT : p.T = 2 := rfl
  have hcDG : 0 < p.cDG := by norm_num [p, witnessMicrogridParams]
  have hMerit : p.cDG < p.cLoad := by norm_num [p, witnessMicrogridParams]
  have hFeas : ReformFeasible p s xStar yStar := by
    rw [reformFeasible_iff]
    refine ⟨fun t _ ↦ ?_, ?_⟩
    · rw [reformSingleFeasible_iff]
      simp only [p, s, xStar, yStar, witnessMicrogridParams, witnessSamples, witnessCoupledZero,
        CoupledDecision.ldesDisPower_apply, CoupledDecision.ldesChPower_apply, Fin.sum_univ_two,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      norm_num
    · rw [reformCoupledFeasible_iff]
      refine ⟨fun t _ ↦ ?_, by norm_num [p, yStar, witnessMicrogridParams, witnessCoupledZero]⟩
      refine ⟨by norm_num [yStar, witnessCoupledZero],
        by norm_num [p, yStar, witnessMicrogridParams, witnessCoupledZero],
        by norm_num [yStar, witnessCoupledZero],
        by norm_num [p, yStar, witnessMicrogridParams, witnessCoupledZero], ?_,
        by norm_num [p, yStar, witnessMicrogridParams, witnessCoupledZero],
        by norm_num [p, yStar, witnessMicrogridParams, witnessCoupledZero],
        by norm_num [p, yStar, witnessMicrogridParams, witnessCoupledZero],
        by norm_num [p, yStar, witnessMicrogridParams, witnessCoupledZero], ?_,
        ?_, ?_, ?_, ?_⟩
      · simp only [p, yStar, witnessMicrogridParams, witnessCoupledZero, prevSoc_apply, ite_self]
        norm_num
      · simp only [p, s, yStar, witnessMicrogridParams, witnessSamples, witnessCoupledZero,
          prevSoc_apply, CoupledDecision.ldesChHydrogen_apply,
          CoupledDecision.ldesDisHydrogen_apply, Fin.sum_univ_two, Matrix.cons_val_zero,
          Matrix.cons_val_one, ite_self]
        norm_num
      · intro m; fin_cases m <;> norm_num [yStar, witnessCoupledZero]
      · intro m; fin_cases m <;> norm_num [yStar, witnessCoupledZero]
      · simp [yStar, witnessCoupledZero, Fin.sum_univ_two]
      · simp [yStar, witnessCoupledZero, Fin.sum_univ_two]
  have hMin : IsMinOn (fun z : (ℕ → SinglePeriodDecision) × (ℕ → CoupledDecision 2) ↦
      reformObjective p s z.1 z.2) {z | ReformFeasible p s z.1 z.2} (xStar, yStar) := by
    intro z hz
    have hz' := (reformFeasible_iff p s z.1 z.2).mp hz
    have hs0 := (reformSingleFeasible_iff p s 0 (z.1 0) (z.2 0)).mp (hz'.1 0 (by decide))
    have hs1 := (reformSingleFeasible_iff p s 1 (z.1 1) (z.2 1)).mp (hz'.1 1 (by decide))
    have hc := (reformCoupledFeasible_iff p s z.2).mp hz'.2
    have hc0 := hc.1 0 (by decide)
    have hc1 := hc.1 1 (by decide)
    have hTerm : (1 : ℝ) ≤ (z.2 1).ldesSoc := by
      simpa [p, witnessMicrogridParams] using hc.2 (by decide)
    rcases hs0 with ⟨_, _, hl0, _, _, hr0, hBal0⟩
    rcases hs1 with ⟨_, _, hl1, _, _, hr1, hBal1⟩
    rcases hc0 with ⟨_, _, _, _, he0, _, _, _, _, hh0, _, hlamDis0, _, _⟩
    rcases hc1 with ⟨_, _, _, _, he1, he1Min, _, _, _, hh1, _, hlamDis1, _, _⟩
    simp only [p, s, witnessMicrogridParams, witnessSamples, prevSoc_apply,
      CoupledDecision.ldesDisPower_apply, CoupledDecision.ldesChPower_apply,
      CoupledDecision.ldesDisHydrogen_apply, CoupledDecision.ldesChHydrogen_apply,
      Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, zero_add,
      mul_one, div_one, one_mul, ↓reduceIte, one_ne_zero, Nat.sub_self]
      at hr0 hr1 hBal0 hBal1 he0 he1 he1Min hh0 hh1
    have hDis0Nonneg : 0 ≤ (z.2 0).lamDis 1 := hlamDis0 1
    have hDis1Nonneg : 0 ≤ (z.2 1).lamDis 1 := hlamDis1 1
    change reformObjective p s xStar yStar ≤ reformObjective p s z.1 z.2
    simp only [reformObjective_apply, reformStageCost_apply, p, s, xStar, yStar,
      witnessMicrogridParams, witnessSamples, witnessCoupledZero,
      CoupledDecision.ldesDisPower_apply, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]
    linarith
  have hUniq :=
    prop_separation_microgrid_unique_of_meritOrder p s xStar yStar hcDG hMerit hFeas hMin
  exact ⟨p, s, xStar, yStar, hT, hcDG, hMerit, hFeas, hMin, fun t ht ↦ (hUniq t ht).2⟩

/-! ### Long-Term Trajectory Tracking and Time-Coupling Equivalence -/

/-- Telescoping identity for convex-hull LDES state-of-charge dynamics from period `t₀` to the
terminal period `T - 1`: summing one-step hydrogen production minus consumption over
`Finset.Ico (t₀ + 1) T` recovers the net SoC increment `h (T - 1) - h t₀`. -/
theorem ldesSoc_telescope {M : ℕ} (s : ConvexHullSamples M) (h : ℕ → ℝ)
    (y : ℕ → CoupledDecision M) {t₀ T : ℕ} (ht₀ : t₀ < T)
    (hDyn : ∀ k, t₀ ≤ k → k + 1 < T →
      h (k + 1) = h k + (y (k + 1)).ldesChHydrogen s - (y (k + 1)).ldesDisHydrogen s) :
    h (T - 1) = h t₀ +
      ∑ τ ∈ Finset.Ico (t₀ + 1) T, ((y τ).ldesChHydrogen s - (y τ).ldesDisHydrogen s) := by
  induction T with
  | zero => exact absurd ht₀ (Nat.not_lt_zero t₀)
  | succ n ih =>
    by_cases hEq : t₀ = n
    · subst hEq
      simp
    · have hLt : t₀ < n := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp ht₀) hEq
      have hPrev : h (n - 1) = h t₀ +
          ∑ τ ∈ Finset.Ico (t₀ + 1) n, ((y τ).ldesChHydrogen s - (y τ).ldesDisHydrogen s) :=
        ih hLt fun k hk₁ hk₂ ↦ hDyn k hk₁ (Nat.lt_succ_of_lt hk₂)
      have hnPos : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le t₀) hLt
      have hStep : h n = h (n - 1) + (y n).ldesChHydrogen s - (y n).ldesDisHydrogen s := by
        have hSub : n - 1 + 1 = n := Nat.sub_add_cancel hnPos
        have hK : t₀ ≤ n - 1 := Nat.le_sub_one_of_lt hLt
        have hD := hDyn (n - 1) hK (by omega)
        rwa [hSub] at hD
      have hIco : Finset.Ico (t₀ + 1) (n + 1) = insert n (Finset.Ico (t₀ + 1) n) := by
        ext τ
        simp only [Finset.mem_Ico, Finset.mem_insert]
        omega
      have hnNotMem : n ∉ Finset.Ico (t₀ + 1) n := by simp
      simp only [Nat.add_sub_cancel]
      rw [hIco, Finset.sum_insert hnNotMem]
      linarith

/-- Telescoping identity for convex-hull LDES state-of-charge dynamics starting from the
previous-period state `prevSoc hInit h t₀` and summing over `Finset.Ico t₀ T`. -/
theorem ldesSoc_telescope_prevSoc {M : ℕ} (s : ConvexHullSamples M) (hInit : ℝ) (h : ℕ → ℝ)
    (y : ℕ → CoupledDecision M) {t₀ T : ℕ} (ht₀ : t₀ < T)
    (hDyn : ∀ τ, t₀ ≤ τ → τ < T →
      h τ = prevSoc hInit h τ + (y τ).ldesChHydrogen s - (y τ).ldesDisHydrogen s) :
    h (T - 1) = prevSoc hInit h t₀ +
      ∑ τ ∈ Finset.Ico t₀ T, ((y τ).ldesChHydrogen s - (y τ).ldesDisHydrogen s) := by
  have hStep0 : h t₀ = prevSoc hInit h t₀ + (y t₀).ldesChHydrogen s - (y t₀).ldesDisHydrogen s :=
    hDyn t₀ le_rfl ht₀
  have hTail : h (T - 1) = h t₀ +
      ∑ τ ∈ Finset.Ico (t₀ + 1) T, ((y τ).ldesChHydrogen s - (y τ).ldesDisHydrogen s) := by
    refine ldesSoc_telescope s h y ht₀ fun k hk₁ hk₂ ↦ ?_
    have hD := hDyn (k + 1) (Nat.le_succ_of_le hk₁) hk₂
    rwa [prevSoc_succ] at hD
  have hIco : Finset.Ico t₀ T = insert t₀ (Finset.Ico (t₀ + 1) T) := by
    ext τ
    simp only [Finset.mem_Ico, Finset.mem_insert]
    omega
  have ht₀NotMem : t₀ ∉ Finset.Ico (t₀ + 1) T := by simp
  rw [hIco, Finset.sum_insert ht₀NotMem]
  linarith

/-- Exact equivalence between the quadratic terminal LDES SoC contract penalty and the current
single-period reference-tracking penalty: if future periods `τ ∈ Finset.Ico (t + 1) p.T` follow
the reference dispatch `yRef` whose SoC trajectory `hRef` hits `hRef (p.T - 1) = p.hTarget`,
then `φ * (h (p.T - 1) - p.hTarget) ^ 2 = φ * (h t - hRef t) ^ 2`. -/
theorem appendix1_terminal_tracking_eq (p : MicrogridParams) {M : ℕ} (s : ConvexHullSamples M)
    (h hRef : ℕ → ℝ) (yRef : ℕ → CoupledDecision M) (φ : ℝ) {t : ℕ} (ht : t < p.T)
    (hDyn : ∀ k, t ≤ k → k + 1 < p.T →
      h (k + 1) = h k + (yRef (k + 1)).ldesChHydrogen s - (yRef (k + 1)).ldesDisHydrogen s)
    (hRefDyn : ∀ k, t ≤ k → k + 1 < p.T →
      hRef (k + 1) = hRef k + (yRef (k + 1)).ldesChHydrogen s -
        (yRef (k + 1)).ldesDisHydrogen s)
    (hTerm : hRef (p.T - 1) = p.hTarget) :
    φ * (h (p.T - 1) - p.hTarget) ^ 2 = φ * (h t - hRef t) ^ 2 := by
  have hT := ldesSoc_telescope s h yRef ht hDyn
  have hRefT := ldesSoc_telescope s hRef yRef ht hRefDyn
  have hDiff : h (p.T - 1) - p.hTarget = h t - hRef t := by linarith
  rw [hDiff]

/-- Exact index-shifted tracking identity when substituting the reference dispatch starting from
period `t` (inclusive) relative to the previous-period SoC `prevSoc p.hInit · t`: the terminal
contract residual equals `prevSoc p.hInit h t - prevSoc p.hInit hRef t`. -/
theorem appendix1_index_shift_eq (p : MicrogridParams) {M : ℕ} (s : ConvexHullSamples M)
    (h hRef : ℕ → ℝ) (yRef : ℕ → CoupledDecision M) (φ : ℝ) {t : ℕ} (ht : t < p.T)
    (hDyn : ∀ τ, t ≤ τ → τ < p.T →
      h τ = prevSoc p.hInit h τ + (yRef τ).ldesChHydrogen s - (yRef τ).ldesDisHydrogen s)
    (hRefDyn : ∀ τ, t ≤ τ → τ < p.T →
      hRef τ = prevSoc p.hInit hRef τ + (yRef τ).ldesChHydrogen s - (yRef τ).ldesDisHydrogen s)
    (hTerm : hRef (p.T - 1) = p.hTarget) :
    φ * (h (p.T - 1) - p.hTarget) ^ 2 =
      φ * (prevSoc p.hInit h t - prevSoc p.hInit hRef t) ^ 2 := by
  have hT := ldesSoc_telescope_prevSoc s p.hInit h yRef ht hDyn
  have hRefT := ldesSoc_telescope_prevSoc s p.hInit hRef yRef ht hRefDyn
  have hDiff : h (p.T - 1) - p.hTarget = prevSoc p.hInit h t - prevSoc p.hInit hRef t := by
    linarith
  rw [hDiff]

/-- Approximate terminal contract compliance from bounded terminal tracking error: if the
reference trajectory satisfies `p.hTarget ≤ hRef (p.T - 1)` and
`|h (p.T - 1) - hRef (p.T - 1)| ≤ ε`, then `p.hTarget - ε ≤ h (p.T - 1)`. -/
theorem appendix1_tracking_implies_contract_approx (p : MicrogridParams) (h hRef : ℕ → ℝ)
    {ε : ℝ} (hRefTarget : p.hTarget ≤ hRef (p.T - 1))
    (hClose : |h (p.T - 1) - hRef (p.T - 1)| ≤ ε) :
    p.hTarget - ε ≤ h (p.T - 1) := by
  have hLo : -ε ≤ h (p.T - 1) - hRef (p.T - 1) := (abs_le.mp hClose).1
  linarith

/-- Exact terminal contract compliance when the realized terminal LDES SoC matches a contract-
feasible reference trajectory. -/
theorem appendix1_tracking_implies_contract_exact (p : MicrogridParams) (h hRef : ℕ → ℝ)
    (hRefTarget : p.hTarget ≤ hRef (p.T - 1)) (hEq : h (p.T - 1) = hRef (p.T - 1)) :
    p.hTarget ≤ h (p.T - 1) := by
  linarith

private def appendix1Params : MicrogridParams :=
  { witnessMicrogridParams with
    T := 3
    hMax := 5
    hInit := 1
    hTarget := 4 }

private def appendix1Samples : ConvexHullSamples 2 :=
  { pCh := ![0, 2]
    hCh := ![0, 2]
    pDis := ![0, 1]
    hDis := ![0, 1] }

private def appendix1RefCoupled : CoupledDecision 2 :=
  { besDis := 0
    besCh := 0
    besSoc := 0
    lamDis := ![0, 1]
    lamCh := ![0, 1]
    ldesSoc := 0 }

/-- Concrete three-period witness verifying `appendix1_terminal_tracking_eq` with multiplier
`φ = 5` and non-zero tracking deviation `h t ≠ hRef t`. -/
theorem appendix1_witness :
    ∃ (p : MicrogridParams) (s : ConvexHullSamples 2)
      (h hRef : ℕ → ℝ) (yRef : ℕ → CoupledDecision 2) (t : ℕ),
      let φ : ℝ := 5
      p.T = 3 ∧ t < p.T ∧ h t ≠ hRef t ∧ hRef (p.T - 1) = p.hTarget ∧
        (∀ k, t ≤ k → k + 1 < p.T →
          h (k + 1) = h k + (yRef (k + 1)).ldesChHydrogen s -
            (yRef (k + 1)).ldesDisHydrogen s) ∧
        (∀ k, t ≤ k → k + 1 < p.T →
          hRef (k + 1) = hRef k + (yRef (k + 1)).ldesChHydrogen s -
            (yRef (k + 1)).ldesDisHydrogen s) ∧
        φ * (h (p.T - 1) - p.hTarget) ^ 2 = φ * (h t - hRef t) ^ 2 ∧
        φ * (h (p.T - 1) - p.hTarget) ^ 2 = 20 := by
  let p := appendix1Params
  let s := appendix1Samples
  let yRef : ℕ → CoupledDecision 2 := fun _ ↦ appendix1RefCoupled
  let hRef : ℕ → ℝ := fun τ ↦ (τ : ℝ) + 2
  let h : ℕ → ℝ := fun τ ↦ if τ ≤ 1 then 1 else (τ : ℝ)
  let φ : ℝ := 5
  let t : ℕ := 1
  have ht : t < p.T := by decide
  have hStepVal :
      ∀ k, (yRef (k + 1)).ldesChHydrogen s - (yRef (k + 1)).ldesDisHydrogen s = 1 := by
    intro k
    simp only [yRef, s, appendix1RefCoupled, appendix1Samples,
      CoupledDecision.ldesChHydrogen_apply, CoupledDecision.ldesDisHydrogen_apply,
      Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  have hDyn : ∀ k, t ≤ k → k + 1 < p.T →
      h (k + 1) = h k + (yRef (k + 1)).ldesChHydrogen s - (yRef (k + 1)).ldesDisHydrogen s := by
    intro k hk₁ hk₂
    have hk : k = 1 := by
      simp only [t, p, appendix1Params] at hk₁ hk₂
      omega
    subst hk
    have hv := hStepVal 1
    have h1 : h 1 = 1 := by simp [h]
    have h2 : h 2 = 2 := by simp [h]
    linarith
  have hRefDyn : ∀ k, t ≤ k → k + 1 < p.T →
      hRef (k + 1) = hRef k + (yRef (k + 1)).ldesChHydrogen s -
        (yRef (k + 1)).ldesDisHydrogen s := by
    intro k _ _
    have hv := hStepVal k
    simp only [hRef, Nat.cast_add, Nat.cast_one]
    linarith
  have hTerm : hRef (p.T - 1) = p.hTarget := by
    simp only [hRef, p, appendix1Params]
    norm_num
  have hEq := appendix1_terminal_tracking_eq p s h hRef yRef φ ht hDyn hRefDyn hTerm
  refine ⟨p, s, h, hRef, yRef, t, rfl, ht, ?_, hTerm, hDyn, hRefDyn, hEq, ?_⟩
  · simp only [h, hRef, t]
    norm_num
  · simp only [h, p, appendix1Params]
    norm_num

end Papers.arxiv_2507_02636

end
