module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Janez Ignacij Jereb, Alex Simpson, "Safety,
   Relative Tightness and the Probabilistic Frame Rule", arXiv:2506.01626,
   https://arxiv.org/abs/2506.01626, DOI: https://doi.org/10.46298/entics.16743. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_01626.FrameRule
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Concrete Language, Section 6 Counterexamples, and Non-Vacuity Witnesses

Concrete instantiation of the open expression signature `ExprSignature`, formalization of the
Section 6 counterexamples showing that dropping safety breaks both relative tightness (Eq. 19 /
`violation`) and the probabilistic frame rule (Eq. 20 / `frame-violation`), and non-degenerate
probabilistic multi-variable witnesses for the main theorems of Jereb & Simpson,
*Safety, Relative Tightness and the Probabilistic Frame Rule* (`arXiv:2506.01626`).

## Main definitions

* `fairCoinPMF`, `uniformBoolSpace`: uniform fair-coin distribution on `{0, 1} ⊆ ℤ` and uniform
  two-point sample space on `ULift Bool`.
* `StdIntExpr`, `StdBoolExpr`, `StdDistExpr`, `stdLang`: concrete syntactic expression signature
  supporting integer arithmetic, `mod 2`, boolean connectives/comparisons, point distributions,
  and fair-coin sampling.
* `UnsafePartiallyCorrect`: partial correctness with the safety guarantee removed (Section 6).
* `modTwoCmd`, `isBit`, `sampleFairCoinCmd`, `fairCoinAssert`, `fairBitState`, `correlatedBitState`:
  commands, assertions, and random states used in Section 6 and in the positive witnesses.

## Main results

* `modTwoSpec_not_partiallyCorrect`: `{⊤} X := X mod 2 {[X = 0 ∨ X = 1]}` is not partially
  correct under Definition 1 because execution faults on the empty state.
* `modTwoSpec_unsafePartiallyCorrect`: dropping safety makes `{⊤} X := X mod 2 {[X = 0 ∨ X = 1]}`
  hold.
* `modTwoSpec_violates_relative_tightness`: Equation (19) (`violation`) — dropping safety violates
  relative tightness on `p_Σ = (1/2)[X ↦ 0] + (1/2)[X ↦ 1]`.
* `modTwoSpec_violates_frame_rule`: Equation (20) (`frame-violation`) — dropping safety violates
  the probabilistic frame rule on `p_Σ = (1/2)[X ↦ 0, Y ↦ 0] + (1/2)[X ↦ 1, Y ↦ 1]`.
* `sampleFairCoin_totallyCorrect`, `sampleFairCoin_frame_witness`, `sampleFairCoin_mask_witness`:
  non-degenerate multi-variable probabilistic witnesses for `TotallyCorrect`, `PartiallyCorrect`,
  `relative_tightness`, `frame_rule_partial`, `frame_rule_total`, `mv_deterministic`, `mv_random`,
  and `TerminalPath.mask`.
-/

public section

namespace Papers.arxiv_2506_01626

open scoped ENNReal

universe u v w

/-! ### Fair-coin distribution and uniform two-point sample space -/

/-- The fair-coin probability mass function assigning probability `1/2` to `0` and `1` in `ℤ`. -/
noncomputable def fairCoinPMF : PMF ℤ :=
  ⟨fun n ↦ if n = 0 ∨ n = 1 then (2 : ℝ≥0∞)⁻¹ else 0,
    CompleteLattice.summable.hasSum_iff.mpr <| by
      rw [tsum_eq_sum (s := ({0, 1} : Finset ℤ)) (by
        intro n hn
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
        simp [hn.1, hn.2])]
      rw [Finset.sum_pair (by decide)]
      simp [ENNReal.inv_two_add_inv_two]⟩

/-- Pointwise evaluation of `fairCoinPMF`. -/
theorem fairCoinPMF_apply (n : ℤ) :
    fairCoinPMF n = if n = 0 ∨ n = 1 then (2 : ℝ≥0∞)⁻¹ else 0 := by
  rfl

@[simp]
theorem fairCoinPMF_zero : fairCoinPMF 0 = (2 : ℝ≥0∞)⁻¹ := by
  simp [fairCoinPMF_apply]

@[simp]
theorem fairCoinPMF_one : fairCoinPMF 1 = (2 : ℝ≥0∞)⁻¹ := by
  simp [fairCoinPMF_apply]

/-- The support of `fairCoinPMF` is `{0, 1}`. -/
theorem mem_support_fairCoinPMF_iff (n : ℤ) :
    n ∈ fairCoinPMF.support ↔ n = 0 ∨ n = 1 := by
  rw [PMF.mem_support_iff, fairCoinPMF_apply]
  by_cases h : n = 0 ∨ n = 1
  · simp [h]
  · simp [h]

/-- Uniform probability mass function on `ULift.{u} Bool`. -/
noncomputable def uniformBoolPMF : PMF (ULift.{u} Bool) :=
  ⟨fun _ ↦ (2 : ℝ≥0∞)⁻¹, CompleteLattice.summable.hasSum_iff.mpr <| by
    rw [tsum_eq_sum (s := ({ULift.up false, ULift.up true} : Finset (ULift.{u} Bool))) (by
      rintro ⟨b⟩ hb
      cases b <;> simp at hb)]
    rw [Finset.sum_pair (by decide)]
    exact ENNReal.inv_two_add_inv_two⟩

@[simp]
theorem uniformBoolPMF_apply (b : ULift.{u} Bool) :
    uniformBoolPMF b = (2 : ℝ≥0∞)⁻¹ := by
  rfl

/-- Uniform two-point sample space on `ULift.{u} Bool` with probability `1/2` on each outcome. -/
noncomputable abbrev uniformBoolSpace : SampleSpace.{u} where
  Carrier := ULift.{u} Bool
  prob := uniformBoolPMF
  fullSupport _ := by simp

private theorem tsum_uniformBoolSpace (f : ULift.{u} Bool → ℝ≥0∞) :
    (∑' b : ULift.{u} Bool, f b) = f (ULift.up false) + f (ULift.up true) := by
  rw [tsum_eq_sum (s := ({ULift.up false, ULift.up true} : Finset (ULift.{u} Bool))) (by
    rintro ⟨b⟩ hb
    cases b <;> simp at hb)]
  rw [Finset.sum_pair (by decide)]

/-! ### Concrete syntactic expression signature `stdLang` -/

/-- Standard integer expressions supporting constants, variables, arithmetic, and `mod 2`. -/
inductive StdIntExpr (Var : Type u) : Type u where
  /-- Integer literal. -/
  | const (n : ℤ)
  /-- Program variable. -/
  | var (x : Var)
  /-- Addition `e₁ + e₂`. -/
  | add (e₁ e₂ : StdIntExpr Var)
  /-- Subtraction `e₁ - e₂`. -/
  | sub (e₁ e₂ : StdIntExpr Var)
  /-- Multiplication `e₁ * e₂`. -/
  | mul (e₁ e₂ : StdIntExpr Var)
  /-- Modulo-2 reduction `e mod 2`. -/
  | modTwo (e : StdIntExpr Var)

/-- Standard boolean expressions supporting literals, integer comparisons, and connectives. -/
inductive StdBoolExpr (Var : Type u) : Type u where
  /-- Boolean constant `true`. -/
  | tt
  /-- Boolean constant `false`. -/
  | ff
  /-- Integer equality test `e₁ = e₂`. -/
  | eq (e₁ e₂ : StdIntExpr Var)
  /-- Integer inequality test `e₁ ≤ e₂`. -/
  | le (e₁ e₂ : StdIntExpr Var)
  /-- Boolean negation. -/
  | not (b : StdBoolExpr Var)
  /-- Boolean conjunction. -/
  | and (b₁ b₂ : StdBoolExpr Var)
  /-- Boolean disjunction. -/
  | or (b₁ b₂ : StdBoolExpr Var)

/-- Standard distribution expressions supporting point masses and fair-coin draws. -/
inductive StdDistExpr (Var : Type u) : Type u where
  /-- Point-mass distribution at integer expression `e`. -/
  | point (e : StdIntExpr Var)
  /-- Uniform fair coin on `{0, 1}`. -/
  | fairCoin

namespace StdIntExpr

variable {Var : Type u}

/-- Variable set `Var(E)` of a standard integer expression. -/
def vars : StdIntExpr Var → Set Var
  | .const _ => ∅
  | .var x => {x}
  | .add e₁ e₂ => e₁.vars ∪ e₂.vars
  | .sub e₁ e₂ => e₁.vars ∪ e₂.vars
  | .mul e₁ e₂ => e₁.vars ∪ e₂.vars
  | .modTwo e => e.vars

/-- `Var(E)` is finite. -/
theorem vars_finite : ∀ e : StdIntExpr Var, e.vars.Finite
  | .const _ => Set.finite_empty
  | .var _ => Set.finite_singleton _
  | .add e₁ e₂ => (vars_finite e₁).union (vars_finite e₂)
  | .sub e₁ e₂ => (vars_finite e₁).union (vars_finite e₂)
  | .mul e₁ e₂ => (vars_finite e₁).union (vars_finite e₂)
  | .modTwo e => vars_finite e

/-- Total evaluation of a standard integer expression on an assignment to `Var(E)`. -/
def eval : (e : StdIntExpr Var) → (e.vars → ℤ) → ℤ
  | .const n, _ => n
  | .var x, ρ => ρ ⟨x, Set.mem_singleton x⟩
  | .add e₁ e₂, ρ =>
      e₁.eval (fun v ↦ ρ ⟨v.1, Or.inl v.2⟩) + e₂.eval (fun v ↦ ρ ⟨v.1, Or.inr v.2⟩)
  | .sub e₁ e₂, ρ =>
      e₁.eval (fun v ↦ ρ ⟨v.1, Or.inl v.2⟩) - e₂.eval (fun v ↦ ρ ⟨v.1, Or.inr v.2⟩)
  | .mul e₁ e₂, ρ =>
      e₁.eval (fun v ↦ ρ ⟨v.1, Or.inl v.2⟩) * e₂.eval (fun v ↦ ρ ⟨v.1, Or.inr v.2⟩)
  | .modTwo e, ρ => e.eval ρ % 2

end StdIntExpr

namespace StdBoolExpr

variable {Var : Type u}

/-- Variable set `Var(B)` of a standard boolean expression. -/
def vars : StdBoolExpr Var → Set Var
  | .tt => ∅
  | .ff => ∅
  | .eq e₁ e₂ => e₁.vars ∪ e₂.vars
  | .le e₁ e₂ => e₁.vars ∪ e₂.vars
  | .not b => b.vars
  | .and b₁ b₂ => b₁.vars ∪ b₂.vars
  | .or b₁ b₂ => b₁.vars ∪ b₂.vars

/-- `Var(B)` is finite. -/
theorem vars_finite : ∀ b : StdBoolExpr Var, b.vars.Finite
  | .tt => Set.finite_empty
  | .ff => Set.finite_empty
  | .eq e₁ e₂ => (StdIntExpr.vars_finite e₁).union (StdIntExpr.vars_finite e₂)
  | .le e₁ e₂ => (StdIntExpr.vars_finite e₁).union (StdIntExpr.vars_finite e₂)
  | .not b => vars_finite b
  | .and b₁ b₂ => (vars_finite b₁).union (vars_finite b₂)
  | .or b₁ b₂ => (vars_finite b₁).union (vars_finite b₂)

/-- Total evaluation of a standard boolean expression on an assignment to `Var(B)`. -/
def eval : (b : StdBoolExpr Var) → (b.vars → ℤ) → Bool
  | .tt, _ => true
  | .ff, _ => false
  | .eq e₁ e₂, ρ =>
      decide (e₁.eval (fun v ↦ ρ ⟨v.1, Or.inl v.2⟩) = e₂.eval (fun v ↦ ρ ⟨v.1, Or.inr v.2⟩))
  | .le e₁ e₂, ρ =>
      decide (e₁.eval (fun v ↦ ρ ⟨v.1, Or.inl v.2⟩) ≤ e₂.eval (fun v ↦ ρ ⟨v.1, Or.inr v.2⟩))
  | .not b, ρ => !b.eval ρ
  | .and b₁ b₂, ρ =>
      b₁.eval (fun v ↦ ρ ⟨v.1, Or.inl v.2⟩) && b₂.eval (fun v ↦ ρ ⟨v.1, Or.inr v.2⟩)
  | .or b₁ b₂, ρ =>
      b₁.eval (fun v ↦ ρ ⟨v.1, Or.inl v.2⟩) || b₂.eval (fun v ↦ ρ ⟨v.1, Or.inr v.2⟩)

end StdBoolExpr

namespace StdDistExpr

variable {Var : Type u}

/-- Variable set `Var(D)` of a standard distribution expression. -/
def vars : StdDistExpr Var → Set Var
  | .point e => e.vars
  | .fairCoin => ∅

/-- `Var(D)` is finite. -/
theorem vars_finite : ∀ d : StdDistExpr Var, d.vars.Finite
  | .point e => StdIntExpr.vars_finite e
  | .fairCoin => Set.finite_empty

/-- Total evaluation of a standard distribution expression on an assignment to `Var(D)`. -/
noncomputable def eval : (d : StdDistExpr Var) → (d.vars → ℤ) → PMF ℤ
  | .point e, ρ => PMF.pure (e.eval ρ)
  | .fairCoin, _ => fairCoinPMF

end StdDistExpr

/-- Concrete syntactic expression signature instantiating `ExprSignature Var`. -/
noncomputable abbrev stdLang (Var : Type u) : ExprSignature Var where
  IntExpr := StdIntExpr Var
  BoolExpr := StdBoolExpr Var
  DistExpr := StdDistExpr Var
  intVars := StdIntExpr.vars
  intVars_finite := StdIntExpr.vars_finite
  boolVars := StdBoolExpr.vars
  boolVars_finite := StdBoolExpr.vars_finite
  distVars := StdDistExpr.vars
  distVars_finite := StdDistExpr.vars_finite
  evalInt := StdIntExpr.eval
  evalBool := StdBoolExpr.eval
  evalDist := StdDistExpr.eval

/-- Evaluating a variable expression `X` in `stdLang` returns `σ X`. -/
theorem stdLang_evalIntState_var {Var : Type u} (x : Var) (σ : State Var) :
    (stdLang Var).evalIntState (.var x) σ = σ x := by
  cases h : σ x with
  | none =>
    rw [(stdLang Var).evalIntState_eq_none_iff]
    intro htot
    have hsome := htot.isSome (Set.mem_singleton x)
    simp [h] at hsome
  | some n =>
    have htot : σ.IsTotalOn ((stdLang Var).intVars (.var x)) := by
      rw [State.isTotalOn_iff_subset]
      intro y hy
      have hyx : y = x := Set.mem_singleton_iff.mp hy
      subst hyx
      rw [State.mem_dom_iff]
      simp [h]
    rw [(stdLang Var).evalIntState_of_isTotalOn (.var x) htot]
    change some ((σ x).get _) = some n
    simp [h]

/-- Evaluating `X mod 2` in `stdLang` when `σ X = some n` yields `some (n % 2)`. -/
theorem stdLang_evalIntState_modTwo_var {Var : Type u} {x : Var} {σ : State Var} {n : ℤ}
    (hx : σ x = some n) :
    (stdLang Var).evalIntState (.modTwo (.var x)) σ = some (n % 2) := by
  have htot : σ.IsTotalOn ((stdLang Var).intVars (.modTwo (.var x))) := by
    rw [State.isTotalOn_iff_subset]
    intro y hy
    have hyx : y = x := Set.mem_singleton_iff.mp hy
    subst hyx
    rw [State.mem_dom_iff]
    simp [hx]
  rw [(stdLang Var).evalIntState_of_isTotalOn (.modTwo (.var x)) htot]
  change some ((σ x).get _ % 2) = some (n % 2)
  simp [hx]

/-- Evaluating `.fairCoin` in `stdLang` always returns `some fairCoinPMF`. -/
@[simp]
theorem stdLang_evalDistState_fairCoin {Var : Type u} (σ : State Var) :
    (stdLang Var).evalDistState .fairCoin σ = some fairCoinPMF := by
  have htot : σ.IsTotalOn ((stdLang Var).distVars .fairCoin) := by
    rw [State.isTotalOn_iff_subset]
    exact Set.empty_subset _
  rw [(stdLang Var).evalDistState_of_isTotalOn .fairCoin htot]
  rfl

/-! ### Section 6 counterexamples: necessity of safety for relative tightness and framing -/

/-- Partial correctness without the safety guarantee (Section 6, lines 1296–1299). -/
def UnsafePartiallyCorrect {Var : Type u} {L : ExprSignature Var}
    (Φ : SemanticAssertion Var) (c : Cmd L) (Ψ : SemanticAssertion Var) : Prop :=
  ∀ (Ω : SampleSpace.{u}) (S : Ω → State Var),
    Φ.Satisfies Ω S →
      ∀ hTerm : RandomConfig.Terminating c Ω S,
        Ψ.Satisfies (termSampleSpace c Ω S hTerm) (termRandomState c Ω S hTerm)

/-- The command `X := X mod 2` from Section 6 (Eq. 19 / `violation`). -/
abbrev modTwoCmd {Var : Type u} (x : Var) : Cmd (stdLang Var) :=
  .assign x (.modTwo (.var x))

/-- The boolean expression `X = 0 ∨ X = 1`. -/
def isBitBool {Var : Type u} (x : Var) : StdBoolExpr Var :=
  .or (.eq (.var x) (.const 0)) (.eq (.var x) (.const 1))

/-- The semantic assertion `[X = 0 ∨ X = 1]` with footprint `{X}`. -/
noncomputable def isBit {Var : Type u} (x : Var) : SemanticAssertion Var :=
  SemanticAssertion.ofBool (stdLang Var) (isBitBool x)

@[simp]
theorem fv_isBit {Var : Type u} (x : Var) : (isBit x).fv = {x} := by
  rw [isBit, SemanticAssertion.fv_ofBool]
  change (({x} : Set Var) ∪ ∅) ∪ (({x} : Set Var) ∪ ∅) = {x}
  simp

/-- Evaluation of `isBitBool x` on a state `σ`. -/
theorem evalBoolState_isBitBool_eq_true_iff {Var : Type u} (x : Var) (σ : State Var) :
    (stdLang Var).evalBoolState (isBitBool x) σ = some true ↔
      σ x = some 0 ∨ σ x = some 1 := by
  have hvars : (stdLang Var).boolVars (isBitBool x) = {x} := by
    change (({x} : Set Var) ∪ ∅) ∪ (({x} : Set Var) ∪ ∅) = {x}
    simp
  cases hx : σ x with
  | none =>
    have hnone : (stdLang Var).evalBoolState (isBitBool x) σ = none := by
      rw [(stdLang Var).evalBoolState_eq_none_iff, hvars]
      intro htot
      have hsome := htot.isSome (Set.mem_singleton x)
      simp [hx] at hsome
    simp [hnone]
  | some n =>
    have htot : σ.IsTotalOn ((stdLang Var).boolVars (isBitBool x)) := by
      rw [hvars, State.isTotalOn_iff_subset]
      intro y hy
      have hyx : y = x := Set.mem_singleton_iff.mp hy
      subst hyx
      rw [State.mem_dom_iff]
      simp [hx]
    rw [(stdLang Var).evalBoolState_of_isTotalOn (isBitBool x) htot]
    change some (decide ((σ x).get _ = 0) || decide ((σ x).get _ = 1)) = some true ↔ _
    simp [hx]

/-- Every terminal path of `X := X mod 2` from `σ` updates `X` to `n % 2`. -/
private theorem modTwoCmd_terminalPath_final {Var : Type u} {x : Var} {σ : State Var}
    (π : TerminalPath (modTwoCmd x) σ) :
    ∃ n : ℤ, σ x = some n ∧ π.final = σ.update x (n % 2) := by
  cases π with
  | cons h _ =>
    cases h
  | single h =>
    cases h with
    | assign_ok he =>
      cases hx : σ x with
      | none =>
        exfalso
        have hnone : (stdLang Var).evalIntState (.modTwo (.var x)) σ = none := by
          rw [(stdLang Var).evalIntState_eq_none_iff]
          intro htot
          have hsome := htot.isSome (Set.mem_singleton x)
          simp [hx] at hsome
        rw [hnone] at he
        cases he
      | some n =>
        have hval := stdLang_evalIntState_modTwo_var hx
        rw [hval] at he
        injection he with hEq
        refine ⟨n, rfl, ?_⟩
        rw [TerminalPath.final_single, hEq]

/-- If `σ x = some n`, then `X := X mod 2` terminates in a unique path to `σ[X ↦ n % 2]`. -/
private theorem modTwoCmd_terminating_of_apply_eq_some {Var : Type u} {x : Var} {σ : State Var}
    {n : ℤ} (hx : σ x = some n) :
    Terminating (modTwoCmd x) σ := by
  have he : (stdLang Var).evalIntState (.modTwo (.var x)) σ = some (n % 2) :=
    stdLang_evalIntState_modTwo_var hx
  let π₀ : TerminalPath (modTwoCmd x) σ := TerminalPath.single (Step.assign_ok he)
  have huniq : ∀ π : TerminalPath (modTwoCmd x) σ, π = π₀ := by
    intro π
    cases π with
    | cons h _ => cases h
    | single h =>
      cases h with
      | assign_ok he' =>
        have hn : _ = n % 2 := Option.some.inj (he'.symm.trans he)
        subst hn
        rfl
  rw [terminating_iff_tsum_prob]
  rw [tsum_eq_single π₀ (fun π hne ↦ absurd (huniq π) hne)]
  simp [π₀]

/-- Section 6: Under Definition 1, `{⊤} X := X mod 2 {[X = 0 ∨ X = 1]}` is NOT partially correct
because the empty random state satisfies `⊤` yet faults on `X := X mod 2`. -/
theorem modTwoSpec_not_partiallyCorrect {Var : Type u} (x : Var) :
    ¬ PartiallyCorrect SemanticAssertion.top (modTwoCmd x) (isBit x) := by
  intro hPC
  have hFF := ((partiallyCorrect_iff _ _ _).mp hPC SampleSpace.punit (fun _ ↦ (∅ : State Var))
    (SemanticAssertion.satisfies_top _ _)).1
  have hpt : FaultFree (modTwoCmd x) (∅ : State Var) :=
    (RandomConfig.faultFree_iff_forall _ _ _).mp hFF PUnit.unit
  have hnotTot : ¬ (∅ : State Var).IsTotalOn ((stdLang Var).intVars (.modTwo (.var x))) := by
    intro htot
    have hsome := htot.isSome (Set.mem_singleton x)
    simp [State.empty_apply] at hsome
  have hstep : Step (.running (modTwoCmd x) (∅ : State Var)) .det .fault :=
    Step.assign_fault hnotTot
  exact faultFree_iff.mp hpt (Relation.ReflTransGen.single (stepAny_iff.mpr ⟨.det, hstep⟩))

/-- Section 6: Dropping the safety guarantee makes `{⊤} X := X mod 2 {[X = 0 ∨ X = 1]}` hold
(`UnsafePartiallyCorrect`). -/
theorem modTwoSpec_unsafePartiallyCorrect {Var : Type u} (x : Var) :
    UnsafePartiallyCorrect SemanticAssertion.top (modTwoCmd x) (isBit x) := by
  intro Ω S _ hTerm
  rw [isBit, SemanticAssertion.satisfies_ofBool_iff_forall]
  intro y
  rw [termRandomState_apply, evalBoolState_isBitBool_eq_true_iff]
  obtain ⟨n, _, hfin⟩ := modTwoCmd_terminalPath_final y.2
  rw [hfin, State.update_apply_self]
  rcases Int.emod_two_eq_zero_or_one n with h0 | h1
  · left
    simp [h0]
  · right
    simp [h1]

/-- The single-variable fair-bit random state `p_Σ = (1/2)[X ↦ 0] + (1/2)[X ↦ 1]` (Section 6). -/
noncomputable def fairBitState {Var : Type u} (x : Var) :
    uniformBoolSpace.{u} → State Var :=
  fun b ↦ (∅ : State Var).update x (if b.down then 1 else 0)

/-- The correlated two-variable random state `p_Σ = (1/2)[X ↦ 0, Y ↦ 0] + (1/2)[X ↦ 1, Y ↦ 1]`
(Section 6, Eq. 20). -/
noncomputable def correlatedBitState {Var : Type u} (x y : Var) :
    uniformBoolSpace.{u} → State Var :=
  fun b ↦ ((∅ : State Var).update x (if b.down then 1 else 0)).update y (if b.down then 1 else 0)

private theorem rvDist_condRV_const {A : Type v} {B : Type w}
    (Ω : SampleSpace.{u}) (a : A) (T : Ω → B)
    (ha : a ∈ rvSupp Ω (fun _ : Ω ↦ a)) :
    rvDist (condSampleSpace Ω (fun _ : Ω ↦ a) a ha) (condRV (ha := ha) T) = rvDist Ω T := by
  classical
  ext b
  rw [rvDist_condRV]
  have hden : rvDist Ω (fun _ : Ω ↦ a) a = 1 := by
    rw [rvDist_apply]
    simp
  have hnum : rvDist Ω (fun ω ↦ (a, T ω)) (a, b) = rvDist Ω T b := by
    rw [rvDist_apply, rvDist_apply]
    congr 1
    ext ω
    simp
  rw [hnum, hden, div_one]

/-- Section 6, Equation (19) (`violation`): the unsafe specification
`{⊤} X := X mod 2 {[X = 0 ∨ X = 1]}` violates relative tightness on `p_Σ = (1/2)[X↦0] + (1/2)[X↦1]`.
-/
theorem modTwoSpec_violates_relative_tightness {Var : Type u} (x : Var) :
    ∃ hTerm : RandomConfig.Terminating (modTwoCmd x) uniformBoolSpace (fairBitState x),
      SemanticAssertion.top.Satisfies uniformBoolSpace (fairBitState x) ∧
      ¬ CondIndep (termSampleSpace (modTwoCmd x) uniformBoolSpace (fairBitState x) hTerm)
          (RandomState.restrict
            (termRandomState (modTwoCmd x) uniformBoolSpace (fairBitState x) hTerm) (isBit x).fv)
          (fairBitState x ∘ termProj (modTwoCmd x) uniformBoolSpace (fairBitState x) hTerm)
          (RandomState.restrict (fairBitState x) SemanticAssertion.top.fv ∘
            termProj (modTwoCmd x) uniformBoolSpace (fairBitState x) hTerm) := by
  have hTerm : RandomConfig.Terminating (modTwoCmd x) uniformBoolSpace (fairBitState x) := by
    rw [RandomConfig.terminating_iff_forall]
    intro b
    exact modTwoCmd_terminating_of_apply_eq_some (State.update_apply_self (∅ : State Var) x _)
  refine ⟨hTerm, SemanticAssertion.satisfies_top _ _, ?_⟩
  intro hCI
  let Ω' := termSampleSpace (modTwoCmd x) uniformBoolSpace (fairBitState x) hTerm
  let q := termProj (modTwoCmd x) uniformBoolSpace (fairBitState x) hTerm
  let T : Ω' → State Var := RandomState.restrict
    (termRandomState (modTwoCmd x) uniformBoolSpace (fairBitState x) hTerm) (isBit x).fv
  let S' : Ω' → State Var := fairBitState x ∘ q
  let R : Ω' → State Var := RandomState.restrict (fairBitState x) SemanticAssertion.top.fv ∘ q
  have hR_const : R = fun _ : Ω' ↦ (∅ : State Var) := by
    funext z
    simp only [R, Function.comp_apply, RandomState.restrict_apply, SemanticAssertion.fv_top]
    refine State.ext fun v ↦ ?_
    simp [State.empty_apply]
  have hT_eq_S' : T = S' := by
    funext z
    rw [show T z = (termRandomState _ _ _ hTerm z).restrict {x} by
      simp [T, RandomState.restrict_apply]]
    rw [termRandomState_apply]
    obtain ⟨n, hnx, hfin⟩ := modTwoCmd_terminalPath_final z.2
    have hS'z : S' z = fairBitState x z.1 := by
      simp [S', q, termProj_apply]
    rw [hS'z, hfin]
    have hmod : n % 2 = if z.1.down then 1 else 0 := by
      have h1 : fairBitState x z.1 x = some (if z.1.down then 1 else 0) :=
        State.update_apply_self _ _ _
      have hn : n = if z.1.down then 1 else 0 := Option.some.inj (hnx.symm.trans h1)
      subst hn
      cases z.1.down <;> decide
    refine State.ext fun v ↦ ?_
    by_cases hv : v = x
    · subst hv
      simp [State.restrict_apply_of_mem, hmod, fairBitState]
    · simp [State.restrict_apply_of_notMem, hv, fairBitState, State.empty_apply]
  have h0_mem : (∅ : State Var) ∈ rvSupp Ω' R := by
    rw [mem_rvSupp_iff]
    obtain ⟨z0⟩ := Ω'.nonempty
    exact ⟨z0, by rw [hR_const]⟩
  have hind : Indep (condSampleSpace Ω' R ∅ h0_mem)
      (condRV (ha := h0_mem) T) (condRV (ha := h0_mem) S') :=
    (condIndep_iff Ω' T S' R).mp hCI ∅ h0_mem
  rw [hT_eq_S'] at hind
  obtain ⟨a, ha⟩ := (Indep.self_iff_exists_pure _ _).mp hind
  have hdist_eq : rvDist (condSampleSpace Ω' R ∅ h0_mem) (condRV (ha := h0_mem) S') =
      rvDist uniformBoolSpace (fairBitState x) := by
    have hconst : rvDist (condSampleSpace Ω' R ∅ h0_mem) (condRV (ha := h0_mem) S') =
        rvDist Ω' S' := by
      have h0' : (∅ : State Var) ∈ rvSupp Ω' (fun _ : Ω' ↦ (∅ : State Var)) := by
        rwa [hR_const] at h0_mem
      have h1 := rvDist_condRV_const Ω' (∅ : State Var) S' h0'
      rw [← h1]
      ext s
      rw [rvDist_condRV, rvDist_condRV, hR_const]
    rw [hconst]
    exact rvDist_comp_hom q (fairBitState x)
  rw [hdist_eq] at ha
  have hne_states : fairBitState x (ULift.up false) ≠ fairBitState x (ULift.up true) := by
    intro heq
    have h := congr_arg (fun s : State Var ↦ s x) heq
    simp [fairBitState] at h
  have hval_false : rvDist uniformBoolSpace (fairBitState x) (fairBitState x (ULift.up false)) =
      (2 : ℝ≥0∞)⁻¹ := by
    classical
    rw [rvDist_apply, tsum_uniformBoolSpace]
    simp [hne_states]
  have hval_true : rvDist uniformBoolSpace (fairBitState x) (fairBitState x (ULift.up true)) =
      (2 : ℝ≥0∞)⁻¹ := by
    classical
    rw [rvDist_apply, tsum_uniformBoolSpace]
    simp [hne_states.symm]
  have hf_eq : fairBitState x (ULift.up false) = a := by
    by_contra hne
    have h0 : rvDist uniformBoolSpace (fairBitState x) (fairBitState x (ULift.up false)) = 0 := by
      rw [ha, PMF.pure_apply_of_ne _ _ hne]
    rw [hval_false] at h0
    simp at h0
  have ht_eq : fairBitState x (ULift.up true) = a := by
    by_contra hne
    have h0 : rvDist uniformBoolSpace (fairBitState x) (fairBitState x (ULift.up true)) = 0 := by
      rw [ha, PMF.pure_apply_of_ne _ _ hne]
    rw [hval_true] at h0
    simp at h0
  exact hne_states (hf_eq.trans ht_eq.symm)

/-- Section 6, Equation (20) (`frame-violation`): dropping safety also violates the probabilistic
frame rule, even when `FV([Y = 0 ∨ Y = 1]) ∩ MV(X := X mod 2) = ∅`. -/
theorem modTwoSpec_violates_frame_rule {Var : Type u} {x y : Var} (hxy : x ≠ y) :
    Disjoint (isBit y).fv (modTwoCmd x).modVars ∧
    ¬ UnsafePartiallyCorrect (SemanticAssertion.top.sepConj (isBit y)) (modTwoCmd x)
        ((isBit x).sepConj (isBit y)) := by
  refine ⟨?_, ?_⟩
  · simp [modTwoCmd, hxy.symm]
  · intro hUPC
    have hPre : (SemanticAssertion.top.sepConj (isBit y)).Satisfies
        uniformBoolSpace (correlatedBitState x y) := by
      rw [SemanticAssertion.satisfies_sepConj_iff]
      refine ⟨SemanticAssertion.satisfies_top _ _, ?_, ?_⟩
      · rw [isBit, SemanticAssertion.satisfies_ofBool_iff_forall]
        intro b
        rw [evalBoolState_isBitBool_eq_true_iff]
        cases b.down <;> simp [correlatedBitState]
      · have hconst : RandomState.restrict (correlatedBitState x y) SemanticAssertion.top.fv =
            fun _ ↦ (∅ : State Var) := by
          funext b
          rw [RandomState.restrict_apply, SemanticAssertion.fv_top]
          exact State.ext fun v ↦ by simp [State.empty_apply]
        rw [hconst, indep_iff]
        intro s t
        classical
        rw [rvDist_apply, rvDist_apply, rvDist_apply]
        by_cases hs : s = ∅
        · subst hs
          simp only [Prod.mk.injEq, true_and, ite_true]
          rw [uniformBoolSpace.prob.tsum_coe, one_mul]
        · simp [hs]
    have hTerm : RandomConfig.Terminating (modTwoCmd x) uniformBoolSpace
        (correlatedBitState x y) := by
      rw [RandomConfig.terminating_iff_forall]
      intro b
      have hbx : correlatedBitState x y b x = some (if b.down then 1 else 0) := by
        simp [correlatedBitState, hxy]
      exact modTwoCmd_terminating_of_apply_eq_some hbx
    have hPost := hUPC uniformBoolSpace (correlatedBitState x y) hPre hTerm
    have hind := ((SemanticAssertion.satisfies_sepConj_iff _ _ _ _).mp hPost).2.2
    let Ω' := termSampleSpace (modTwoCmd x) uniformBoolSpace (correlatedBitState x y) hTerm
    let q := termProj (modTwoCmd x) uniformBoolSpace (correlatedBitState x y) hTerm
    have hT_eq : termRandomState (modTwoCmd x) uniformBoolSpace (correlatedBitState x y) hTerm =
        correlatedBitState x y ∘ q := by
      funext z
      rw [termRandomState_apply, Function.comp_apply, termProj_apply]
      obtain ⟨n, hnx, hfin⟩ := modTwoCmd_terminalPath_final z.2
      rw [hfin]
      have h1 : correlatedBitState x y z.1 x = some (if z.1.down then 1 else 0) := by
        simp [correlatedBitState, hxy]
      have hn : n = if z.1.down then 1 else 0 := Option.some.inj (hnx.symm.trans h1)
      have hmod : n % 2 = if z.1.down then 1 else 0 := by
        subst hn
        cases z.1.down <;> decide
      refine State.ext fun v ↦ ?_
      by_cases hv : v = x
      · subst hv
        simp [hmod, correlatedBitState, hxy]
      · simp [hv]
    rw [hT_eq, RandomState.restrict_comp_hom, RandomState.restrict_comp_hom] at hind
    have hind0 : Indep uniformBoolSpace
        (RandomState.restrict (correlatedBitState x y) {x})
        (RandomState.restrict (correlatedBitState x y) {y}) := by
      simpa using hind.of_comp_hom q
    let σx0 : State Var := (∅ : State Var).update x 0
    let σy1 : State Var := (∅ : State Var).update y 1
    have hspec := (indep_iff _ _ _).mp hind0 σx0 σy1
    have hrx_false : RandomState.restrict (correlatedBitState x y) {x} (ULift.up false) = σx0 := by
      refine State.ext fun v ↦ ?_
      by_cases hv : v = x
      · subst hv
        simp [RandomState.restrict_apply, σx0, correlatedBitState, hxy]
      · simp [RandomState.restrict_apply, hv, σx0, State.empty_apply]
    have hrx_true : RandomState.restrict (correlatedBitState x y) {x} (ULift.up true) ≠ σx0 := by
      intro heq
      have h := congr_arg (fun s : State Var ↦ s x) heq
      simp [RandomState.restrict_apply, σx0, correlatedBitState, hxy] at h
    have hry_true : RandomState.restrict (correlatedBitState x y) {y} (ULift.up true) = σy1 := by
      refine State.ext fun v ↦ ?_
      by_cases hv : v = y
      · subst hv
        simp [RandomState.restrict_apply, σy1, correlatedBitState]
      · simp [RandomState.restrict_apply, hv, σy1, State.empty_apply]
    have hry_false : RandomState.restrict (correlatedBitState x y) {y} (ULift.up false) ≠ σy1 := by
      intro heq
      have h := congr_arg (fun s : State Var ↦ s y) heq
      simp [RandomState.restrict_apply, σy1, correlatedBitState] at h
    have hjoint : rvDist uniformBoolSpace
        (fun b ↦ (RandomState.restrict (correlatedBitState x y) {x} b,
          RandomState.restrict (correlatedBitState x y) {y} b)) (σx0, σy1) = 0 := by
      classical
      rw [rvDist_apply, tsum_uniformBoolSpace]
      simp [hrx_false, hry_false.symm, hrx_true.symm, hry_true]
    have hmx : rvDist uniformBoolSpace
        (RandomState.restrict (correlatedBitState x y) {x}) σx0 = (2 : ℝ≥0∞)⁻¹ := by
      classical
      rw [rvDist_apply, tsum_uniformBoolSpace]
      simp [hrx_false, hrx_true.symm]
    have hmy : rvDist uniformBoolSpace
        (RandomState.restrict (correlatedBitState x y) {y}) σy1 = (2 : ℝ≥0∞)⁻¹ := by
      classical
      rw [rvDist_apply, tsum_uniformBoolSpace]
      simp [hry_true, hry_false.symm]
    rw [hjoint, hmx, hmy] at hspec
    have hne : (2 : ℝ≥0∞)⁻¹ * (2 : ℝ≥0∞)⁻¹ ≠ 0 := by simp
    exact hne hspec.symm

/-! ### Non-degenerate probabilistic multi-variable witnesses for the main theorems -/

/-- The fair-coin sampling command `X ←$ fairCoin`. -/
abbrev sampleFairCoinCmd {Var : Type u} (x : Var) : Cmd (stdLang Var) :=
  .sample x .fairCoin

/-- The distribution assertion `X ~ fairCoin` with footprint `{X}`. -/
noncomputable def fairCoinAssert {Var : Type u} (x : Var) : SemanticAssertion Var :=
  SemanticAssertion.distExpr (stdLang Var) (.var x) .fairCoin

@[simp]
theorem fv_fairCoinAssert {Var : Type u} (x : Var) : (fairCoinAssert x).fv = {x} := by
  rw [fairCoinAssert, SemanticAssertion.fv_distExpr]
  change ({x} : Set Var) ∪ ∅ = {x}
  simp

/-- The terminal path of `X ←$ fairCoin` that draws `0`. -/
noncomputable def fairCoinPath0 {Var : Type u} (x : Var) (σ : State Var) :
    TerminalPath (sampleFairCoinCmd x) σ :=
  TerminalPath.single (Step.sample_ok (stdLang_evalDistState_fairCoin σ)
    ((mem_support_fairCoinPMF_iff 0).mpr (Or.inl rfl)))

/-- The terminal path of `X ←$ fairCoin` that draws `1`. -/
noncomputable def fairCoinPath1 {Var : Type u} (x : Var) (σ : State Var) :
    TerminalPath (sampleFairCoinCmd x) σ :=
  TerminalPath.single (Step.sample_ok (stdLang_evalDistState_fairCoin σ)
    ((mem_support_fairCoinPMF_iff 1).mpr (Or.inr rfl)))

private theorem fairCoinPath0_ne_path1 {Var : Type u} (x : Var) (σ : State Var) :
    fairCoinPath0 x σ ≠ fairCoinPath1 x σ := by
  intro h
  have hf := congr_arg (fun π : TerminalPath (sampleFairCoinCmd x) σ ↦ π.final x) h
  simp [fairCoinPath0, fairCoinPath1] at hf

private theorem fairCoinPath_cases {Var : Type u} (x : Var) (σ : State Var)
    (π : TerminalPath (sampleFairCoinCmd x) σ) :
    π = fairCoinPath0 x σ ∨ π = fairCoinPath1 x σ := by
  cases π with
  | cons h _ => cases h
  | single h =>
    cases h with
    | sample_ok hd hn =>
      have hμ : _ = fairCoinPMF :=
        Option.some.inj (hd.symm.trans (stdLang_evalDistState_fairCoin σ))
      subst hμ
      rcases (mem_support_fairCoinPMF_iff _).mp hn with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl

private theorem tsum_fairCoinPath {Var : Type u} (x : Var) (σ : State Var)
    (f : TerminalPath (sampleFairCoinCmd x) σ → ℝ≥0∞) :
    (∑' π : TerminalPath (sampleFairCoinCmd x) σ, f π) =
      f (fairCoinPath0 x σ) + f (fairCoinPath1 x σ) := by
  classical
  rw [tsum_eq_sum (s := {fairCoinPath0 x σ, fairCoinPath1 x σ}) (by
    intro π hπ
    rcases fairCoinPath_cases x σ π with rfl | rfl <;> simp at hπ)]
  rw [Finset.sum_pair (fairCoinPath0_ne_path1 x σ)]

/-- `X ←$ fairCoin` terminates from every deterministic state `σ`. -/
theorem sampleFairCoinCmd_terminating {Var : Type u} (x : Var) (σ : State Var) :
    Terminating (sampleFairCoinCmd x) σ := by
  rw [terminating_iff_tsum_prob, tsum_fairCoinPath]
  simp [fairCoinPath0, fairCoinPath1, ENNReal.inv_two_add_inv_two]

/-- `{⊤} X ←$ fairCoin {X ~ fairCoin}` is totally correct (and hence partially correct). -/
theorem sampleFairCoin_totallyCorrect {Var : Type u} (x : Var) :
    TotallyCorrect SemanticAssertion.top (sampleFairCoinCmd x) (fairCoinAssert x) := by
  rw [totallyCorrect_iff]
  intro Ω S _
  have hTerm : RandomConfig.Terminating (sampleFairCoinCmd x) Ω S := by
    rw [RandomConfig.terminating_iff_forall]
    intro ω
    exact sampleFairCoinCmd_terminating x (S ω)
  refine ⟨hTerm, ?_⟩
  rw [fairCoinAssert, SemanticAssertion.satisfies_distExpr_iff]
  refine ⟨?_, ?_⟩
  · rw [RandomState.isTotalOn_iff_forall]
    intro z
    rw [termRandomState_apply, State.isTotalOn_iff_subset]
    intro v hv
    have hvx : v = x := by
      have : v ∈ ({x} : Set Var) ∪ ∅ := hv
      simpa using this
    rw [hvx]
    rcases fairCoinPath_cases x (S z.1) z.2 with h0 | h1
    · rw [h0, State.mem_dom_iff]
      simp [fairCoinPath0]
    · rw [h1, State.mem_dom_iff]
      simp [fairCoinPath1]
  · intro μ hμ
    let Ω' := termSampleSpace (sampleFairCoinCmd x) Ω S hTerm
    let T := termRandomState (sampleFairCoinCmd x) Ω S hTerm
    have hdist_const : (fun z : Ω' ↦ (stdLang Var).evalDistState .fairCoin (T z)) =
        fun _ ↦ some fairCoinPMF := by
      funext z
      exact stdLang_evalDistState_fairCoin (T z)
    have hμ_eq : μ = fairCoinPMF := by
      obtain ⟨z0, hz0⟩ := (mem_rvSupp_iff Ω' _ (some μ)).mp hμ
      rw [stdLang_evalDistState_fairCoin] at hz0
      exact Option.some.inj hz0.symm
    subst hμ_eq
    have hcond_eq : rvDist (condSampleSpace Ω'
          (fun z : Ω' ↦ (stdLang Var).evalDistState .fairCoin (T z)) (some fairCoinPMF) hμ)
          (condRV (ha := hμ) (fun z : Ω' ↦ (stdLang Var).evalIntState (.var x) (T z))) =
        rvDist Ω' (fun z : Ω' ↦ (stdLang Var).evalIntState (.var x) (T z)) := by
      have hμ' : some fairCoinPMF ∈ rvSupp Ω' (fun _ : Ω' ↦ some fairCoinPMF) := by
        rwa [hdist_const] at hμ
      have h1 := rvDist_condRV_const Ω' (some fairCoinPMF)
        (fun z : Ω' ↦ (stdLang Var).evalIntState (.var x) (T z)) hμ'
      rw [← h1]
      ext v
      rw [rvDist_condRV, rvDist_condRV]
      simp_rw [stdLang_evalDistState_fairCoin]
    rw [hcond_eq]
    classical
    refine PMF.ext fun v ↦ ?_
    rw [rvDist_apply, PMF.map_apply]
    trans (∑' z : Σ ω : Ω, TerminalPath (sampleFairCoinCmd x) (S ω),
        if v = z.2.final x then Ω.prob z.1 * z.2.prob else 0)
    · congr 1
      ext z
      have hev : (stdLang Var).evalIntState (.var x) (T z) = z.2.final x := by
        rw [stdLang_evalIntState_var]
        exact congr_arg (fun s : State Var ↦ s x)
          (termRandomState_apply (sampleFairCoinCmd x) Ω S hTerm z)
      rw [hev]
      split_ifs <;> rfl
    · rw [tsum_sigma']
      have hinner : ∀ ω : Ω,
          (∑' π : TerminalPath (sampleFairCoinCmd x) (S ω),
            if v = π.final x then Ω.prob ω * π.prob else 0) =
          Ω.prob ω * ((if v = some 0 then (2 : ℝ≥0∞)⁻¹ else 0) +
            (if v = some 1 then (2 : ℝ≥0∞)⁻¹ else 0)) := by
        intro ω
        rw [tsum_fairCoinPath]
        simp only [fairCoinPath0, fairCoinPath1, TerminalPath.final_single,
          TerminalPath.prob_single, State.update_apply_self, StepLabel.weight_prob,
          fairCoinPMF_zero, fairCoinPMF_one, mul_add]
        congr 1 <;> split_ifs <;> simp
      simp_rw [hinner]
      rw [ENNReal.tsum_mul_right, Ω.prob.tsum_coe, one_mul]
      rw [tsum_eq_sum (s := ({0, 1} : Finset ℤ)) (by
        intro n hn
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
        simp [fairCoinPMF_apply, hn.1, hn.2])]
      rw [Finset.sum_pair (by decide)]
      simp

/-- Joint non-degenerate intended-domain witness exercising `TotallyCorrect`, `PartiallyCorrect`,
`relative_tightness` (Theorem 1), `frame_rule_partial`, `frame_rule_total` (Corollary 1), and
`mv_random` (Lemma 2): starting from correlated bits `(X, Y)` with `Y ~ fairCoin`, executing
`X ←$ fairCoin` produces a 4-point uniform distribution satisfying `(X ~ fairCoin) * (Y ~ fairCoin)`
while preserving `Y` and satisfying relative tightness. -/
theorem sampleFairCoin_frame_witness {Var : Type u} {x y : Var} (hxy : x ≠ y) :
    ∃ hTerm : RandomConfig.Terminating (sampleFairCoinCmd x) uniformBoolSpace
        (correlatedBitState x y),
      TotallyCorrect (SemanticAssertion.top.sepConj (fairCoinAssert y))
        (sampleFairCoinCmd x) ((fairCoinAssert x).sepConj (fairCoinAssert y)) ∧
      PartiallyCorrect (SemanticAssertion.top.sepConj (fairCoinAssert y))
        (sampleFairCoinCmd x) ((fairCoinAssert x).sepConj (fairCoinAssert y)) ∧
      ((fairCoinAssert x).sepConj (fairCoinAssert y)).Satisfies
        (termSampleSpace (sampleFairCoinCmd x) uniformBoolSpace (correlatedBitState x y) hTerm)
        (termRandomState (sampleFairCoinCmd x) uniformBoolSpace (correlatedBitState x y) hTerm) ∧
      CondIndep
        (termSampleSpace (sampleFairCoinCmd x) uniformBoolSpace (correlatedBitState x y) hTerm)
        (RandomState.restrict
          (termRandomState (sampleFairCoinCmd x) uniformBoolSpace (correlatedBitState x y) hTerm)
          (fairCoinAssert x).fv)
        (correlatedBitState x y ∘
          termProj (sampleFairCoinCmd x) uniformBoolSpace (correlatedBitState x y) hTerm)
        (RandomState.restrict (correlatedBitState x y) SemanticAssertion.top.fv ∘
          termProj (sampleFairCoinCmd x) uniformBoolSpace (correlatedBitState x y) hTerm) ∧
      RandomState.restrict
        (termRandomState (sampleFairCoinCmd x) uniformBoolSpace (correlatedBitState x y) hTerm)
        (fairCoinAssert y).fv =
      RandomState.restrict (correlatedBitState x y) (fairCoinAssert y).fv ∘
        termProj (sampleFairCoinCmd x) uniformBoolSpace (correlatedBitState x y) hTerm ∧
      (∀ (i j : Bool),
        rvDist
          (termSampleSpace (sampleFairCoinCmd x) uniformBoolSpace (correlatedBitState x y) hTerm)
          (termRandomState (sampleFairCoinCmd x) uniformBoolSpace (correlatedBitState x y) hTerm)
          (((∅ : State Var).update x (if i then 1 else 0)).update y (if j then 1 else 0)) =
        (4 : ℝ≥0∞)⁻¹) := by
  have hTC_base := sampleFairCoin_totallyCorrect x
  have hDisj : Disjoint (fairCoinAssert y).fv (sampleFairCoinCmd x).modVars := by
    simp [sampleFairCoinCmd, hxy.symm]
  have hTC_frame := frame_rule_total hTC_base hDisj
  have hPC_frame := frame_rule_partial hTC_base.partiallyCorrect hDisj
  have hPreY : (fairCoinAssert y).Satisfies uniformBoolSpace (correlatedBitState x y) := by
    rw [fairCoinAssert, SemanticAssertion.satisfies_distExpr_iff]
    refine ⟨?_, ?_⟩
    · rw [RandomState.isTotalOn_iff_forall]
      intro b
      rw [State.isTotalOn_iff_subset]
      intro v hv
      have hvy : v = y := by
        have : v ∈ ({y} : Set Var) ∪ ∅ := hv
        simpa using this
      subst hvy
      rw [State.mem_dom_iff]
      simp [correlatedBitState]
    · intro μ hμ
      have hconst : (fun b : uniformBoolSpace.{u} ↦
          (stdLang Var).evalDistState .fairCoin (correlatedBitState x y b)) =
          fun _ ↦ some fairCoinPMF := by
        funext b
        exact stdLang_evalDistState_fairCoin _
      have hμ_eq : μ = fairCoinPMF := by
        obtain ⟨b0, hb0⟩ := (mem_rvSupp_iff uniformBoolSpace.{u} _ (some μ)).mp hμ
        rw [stdLang_evalDistState_fairCoin] at hb0
        exact Option.some.inj hb0.symm
      subst hμ_eq
      have hcond : rvDist (condSampleSpace uniformBoolSpace.{u}
            (fun b ↦ (stdLang Var).evalDistState .fairCoin (correlatedBitState x y b))
            (some fairCoinPMF) hμ)
            (condRV (ha := hμ)
              (fun b ↦ (stdLang Var).evalIntState (.var y) (correlatedBitState x y b))) =
          rvDist uniformBoolSpace.{u}
            (fun b ↦ (stdLang Var).evalIntState (.var y) (correlatedBitState x y b)) := by
        have hμ' : some fairCoinPMF ∈ rvSupp uniformBoolSpace.{u} (fun _ ↦ some fairCoinPMF) := by
          rwa [hconst] at hμ
        have h1 := rvDist_condRV_const uniformBoolSpace.{u} (some fairCoinPMF)
          (fun b ↦ (stdLang Var).evalIntState (.var y) (correlatedBitState x y b)) hμ'
        rw [← h1]
        ext v
        rw [rvDist_condRV, rvDist_condRV]
        simp_rw [stdLang_evalDistState_fairCoin]
      rw [hcond]
      classical
      refine PMF.ext fun v ↦ ?_
      rw [rvDist_apply, tsum_uniformBoolSpace, PMF.map_apply]
      rw [tsum_eq_sum (s := ({0, 1} : Finset ℤ)) (by
        intro n hn
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
        simp [fairCoinPMF_apply, hn.1, hn.2])]
      rw [Finset.sum_pair (by decide)]
      simp [stdLang_evalIntState_var, correlatedBitState]
  have hPre : (SemanticAssertion.top.sepConj (fairCoinAssert y)).Satisfies
      uniformBoolSpace (correlatedBitState x y) := by
    rw [SemanticAssertion.satisfies_sepConj_iff]
    refine ⟨SemanticAssertion.satisfies_top _ _, hPreY, ?_⟩
    have hconst : RandomState.restrict (correlatedBitState x y) SemanticAssertion.top.fv =
        fun _ ↦ (∅ : State Var) := by
      funext b
      rw [RandomState.restrict_apply, SemanticAssertion.fv_top]
      exact State.ext fun v ↦ by simp [State.empty_apply]
    rw [hconst, indep_iff]
    intro s t
    classical
    rw [rvDist_apply, rvDist_apply, rvDist_apply]
    by_cases hs : s = ∅
    · subst hs
      simp only [Prod.mk.injEq, true_and, ite_true]
      rw [uniformBoolSpace.prob.tsum_coe, one_mul]
    · simp [hs]
  obtain ⟨hTerm, hPost⟩ :=
    (totallyCorrect_iff _ _ _).mp hTC_frame uniformBoolSpace (correlatedBitState x y) hPre
  have hTight := relative_tightness hTC_base.partiallyCorrect
    (SemanticAssertion.satisfies_top uniformBoolSpace (correlatedBitState x y)) hTerm
  have hMV := mv_random (c := sampleFairCoinCmd x) (Ω := uniformBoolSpace)
    (S := correlatedBitState x y) (hTerm := hTerm) hDisj
  refine ⟨hTerm, hTC_frame, hPC_frame, hPost, hTight, hMV, ?_⟩
  intro i j
  classical
  let τ : State Var :=
    ((∅ : State Var).update x (if i then 1 else 0)).update y (if j then 1 else 0)
  rw [rvDist_apply]
  have hrew : (∑' z : termSampleSpace (sampleFairCoinCmd x) uniformBoolSpace
        (correlatedBitState x y) hTerm,
      if τ = termRandomState (sampleFairCoinCmd x) uniformBoolSpace (correlatedBitState x y) hTerm z
      then (termSampleSpace (sampleFairCoinCmd x) uniformBoolSpace
        (correlatedBitState x y) hTerm).prob z else 0) =
      ∑' b : uniformBoolSpace.{u}, ∑' π : TerminalPath (sampleFairCoinCmd x)
        (correlatedBitState x y b),
        if τ = π.final then (2 : ℝ≥0∞)⁻¹ * π.prob else 0 := by
    trans (∑' z : Σ b : uniformBoolSpace.{u},
        TerminalPath (sampleFairCoinCmd x) (correlatedBitState x y b),
        if τ = z.2.final then (2 : ℝ≥0∞)⁻¹ * z.2.prob else 0)
    · congr 1
      ext z
      rw [termRandomState_apply]
      split_ifs <;> rfl
    · rw [tsum_sigma']
  rw [hrew, tsum_uniformBoolSpace]
  have hpath_eq : ∀ (b : Bool) (n : Bool),
      (τ = ((correlatedBitState x y (ULift.up b)).update x (if n then 1 else 0))) ↔
        (i = n ∧ j = b) := by
    intro b n
    constructor
    · intro h
      have hx := congr_arg (fun s : State Var ↦ s x) h
      have hy := congr_arg (fun s : State Var ↦ s y) h
      simp [τ, correlatedBitState, hxy, hxy.symm] at hx hy
      constructor
      · cases i <;> cases n <;> simp at hx ⊢
      · cases j <;> cases b <;> simp at hy ⊢
    · rintro ⟨rfl, rfl⟩
      refine State.ext fun v ↦ ?_
      by_cases hvy : v = y
      · subst hvy
        simp [τ, correlatedBitState, hxy.symm]
      · by_cases hvx : v = x
        · subst hvx
          simp [τ, correlatedBitState, hxy]
        · simp [τ, correlatedBitState, hvy, hvx]
  have hbranch : ∀ b : Bool,
      (∑' π : TerminalPath (sampleFairCoinCmd x) (correlatedBitState x y (ULift.up b)),
        if τ = π.final then (2 : ℝ≥0∞)⁻¹ * π.prob else 0) =
      if j = b then (4 : ℝ≥0∞)⁻¹ else 0 := by
    intro b
    rw [tsum_fairCoinPath]
    simp only [fairCoinPath0, fairCoinPath1, TerminalPath.final_single, TerminalPath.prob_single,
      StepLabel.weight_prob, fairCoinPMF_zero, fairCoinPMF_one]
    have h0 : (τ = (correlatedBitState x y (ULift.up b)).update x 0) ↔ (i = false ∧ j = b) :=
      hpath_eq b false
    have h1 : (τ = (correlatedBitState x y (ULift.up b)).update x 1) ↔ (i = true ∧ j = b) :=
      hpath_eq b true
    have h4 : (2 : ℝ≥0∞)⁻¹ * (2 : ℝ≥0∞)⁻¹ = (4 : ℝ≥0∞)⁻¹ := by
      rw [← ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num))]
      norm_num
    cases i <;> by_cases hjb : j = b <;> simp [h0, h1, hjb, h4]
  rw [hbranch false, hbranch true]
  cases j <;> simp

/-- Concrete multi-variable witness for Lemma 1 (`mv_deterministic`) and Lemma 3
(`TerminalPath.mask` and `termDist_mask_eq_map`). -/
theorem sampleFairCoin_mask_witness {Var : Type u} {x y : Var} (hxy : x ≠ y) :
    let σ : State Var := ((∅ : State Var).update x 0).update y 1
    let σ' : State Var := (∅ : State Var).update x 0
    let π : TerminalPath (sampleFairCoinCmd x) σ' := fairCoinPath1 x σ'
    (π.mask σ).prob = (2 : ℝ≥0∞)⁻¹ ∧
    (π.mask σ).final y = some 1 ∧
    (π.mask σ).final x = some 1 ∧
    (π.mask σ).final.restrict {y} = σ.restrict {y} := by
  intro σ σ' π
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [π, fairCoinPath1]
  · rw [TerminalPath.final_mask, State.mask_apply_of_notMem_dom]
    · simp [σ]
    · simp [π, fairCoinPath1, σ', State.mem_dom_iff, hxy.symm, State.empty_apply]
  · simp [π, fairCoinPath1, State.mask_apply_of_mem_dom, State.mem_dom_iff]
  · have hle : σ' ≤ σ := by
      rw [State.le_iff_some]
      intro v n hv
      by_cases hvx : v = x
      · subst hvx
        simpa [σ, σ', hxy] using hv
      · simp [σ', hvx, State.empty_apply] at hv
    have hmask : σ.mask σ' = σ := State.mask_eq_of_le hle
    have hdisj : Disjoint ({y} : Set Var) (sampleFairCoinCmd x).modVars := by
      simp [sampleFairCoinCmd, hxy.symm]
    have hres := mv_deterministic hdisj (π.mask σ).toReflTransGen
    exact hres.trans (congr_arg (fun s : State Var ↦ s.restrict {y}) hmask)

end Papers.arxiv_2506_01626
