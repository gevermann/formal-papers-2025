module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jacob Westerhout, Xin Guo, Hien Duy Nguyen,
   "Continuity conditions weaker than lower semi-continuity", arXiv:2504.07451,
   https://arxiv.org/abs/2504.07451v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Topology.Instances.EReal.Lemmas
public import Mathlib.Topology.Semicontinuity.Basic
public import PaperLib.Topology.Semicontinuity.Pseudocontinuity

/-!
# Continuity Conditions Weaker Than Lower Semi-Continuity: Definitions and Basic API

This module formalizes the foundational definitions, jump examples, continuity conditions, and
extended-real limit-inferior API from Section 2 of Jacob Westerhout, Xin Guo, and Hien Duy
Nguyen, *"Continuity conditions weaker than lower semi-continuity"* (`arXiv:2504.07451v1`).

For a topological space $X$ and a function $f : X \to \overline{\mathbb{R}}$ (`EReal`), we define
minimizing sequences and nets, the minimizer set $\mathrm{argmin}(f)$, jump intervals and jump
points, the two illustrative Section 2 step examples (`noJumpEx` and `jumpEx`), all 27 continuity
conditions (both pointwise and global where applicable, plus the non-trivial directed-preorder
variant of decreasing semi-continuity), unfolding `_def` lemmas, and core `EReal` filter and
semicontinuity characterizations.

## Main declarations

- `IsNonTrivialPreorder`, `IsEventuallyConst`, `IsMinimizingSeq`, `IsMinimizingNet`, `argmin`,
  `mem_argmin_iff`: directed-preorder, minimizing sequence/net, and minimizer-set predicates.
- `IsJump`, `IsJumpPoint`, `HasJumpAt`, `HasJump`, `noJumpEx`, `not_hasJump_noJumpEx`, `jumpEx`,
  `isJump_jumpEx_zero_one`: jump intervals, jump points, and the Section 2 jump witnesses.
- `IsLSCAt`, `IsLSC`, `IsSLSCAt`, `IsSLSC`, `IsLPCAt`, `IsLPC`, `IsSLPCAt`, `IsSLPC`, `IsWLCAt`,
  `IsWLC`, `IsSWLCAt`, `IsSWLC`, `IsLQCAt`, `IsLQC`, `IsSLQCAt`, `IsSLQC`, `IsPLCAt`, `IsPLC`,
  `IsSPLCAt`, `IsSPLC`: relaxations of lower semi-continuity.
- `IsSMAt`, `IsSM`, `IsLMAt`, `IsLM`, `IsLSCAAt`, `IsLSCA`, `IsDSCAt`, `IsDSC`, `IsNonTrivDSCAt`,
  `IsNonTrivDSC`, `IsSDSCAt`, `IsSDSC`, `IsUBLSCA`, `IsUBSLSCA`, `IsBLSCAAt`, `IsBLSCA`,
  `IsBSLSCAAt`, `IsBSLSCA`: notions of lower semi-continuity from above and strictly from above.
- `IsRGIAt`, `IsRGI`, `IsISLSCAt`, `IsISLSC`, `IsQRGIAt`, `IsQRGI`, `IsSQRGIAt`, `IsSQRGI`,
  `IsTLCAt`, `IsTLC`, `IsSTLCAt`, `IsSTLC`, `IsTWLCAt`, `IsTWLC`, `IsSTWLCAt`, `IsSTWLC`:
  strong and weak (transfer) distillations of lower semi-continuity.
- `liminf_nhds_eq_iSup_iInf`, `liminf_atTop_eq_iSup_iInf`, `tendsto_atTop_iInf_of_antitone`,
  `eventually_lt_of_lt_liminf`, `lt_liminf_iff`, `lt_liminf_iff'`, `isLSCAAt_iff_liminf`,
  `isLSCAAt_iff_iInf`, `isSDSCAt_iff_iInf`, `isLSCAt_iff_lowerSemicontinuousAt`,
  `isLSC_iff_lowerSemicontinuous`, `isLPCAt_iff_eventually_lt`,
  `isLPCAt_coe_iff_isLowerPseudocontinuousAt`, `isLPC_coe_iff_isLowerPseudocontinuous`:
  `EReal` filter/liminf characterizations and bridges to Mathlib `LowerSemicontinuous` and
  `PaperLib` `IsLowerPseudocontinuous`.

## Source correspondence

- Source file: `main.tex`.
- Section 2 preliminaries: `IsNonTrivialPreorder`, `IsEventuallyConst`,
  `IsMinimizingSeq`, `IsMinimizingNet`, `argmin`, `IsJump`, `IsJumpPoint`, `HasJumpAt`, `HasJump`,
  `noJumpEx`, `not_hasJump_noJumpEx`, `jumpEx`, `isJump_jumpEx_zero_one`.
- Section 2.1 continuity conditions (items 1–27): `IsLSCAt`/`IsLSC` through `IsSTWLCAt`/`IsSTWLC`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2504_07451

open Filter Function Set Topology

universe u

/-! ### 1. Preliminaries: Nets, Minimizing Sequences, Minimizers, and Jumps -/

section Preliminaries

/-- A preorder `I` is non-trivial if it has no maximal element, i.e., every `α : I` admits a
strictly greater element `β : I`. -/
def IsNonTrivialPreorder (I : Type*) [Preorder I] : Prop :=
  ∀ α : I, ∃ β : I, α < β

/-- Definitional unfolding of `IsNonTrivialPreorder`. -/
theorem isNonTrivialPreorder_def (I : Type*) [Preorder I] :
    IsNonTrivialPreorder I = ∀ α : I, ∃ β : I, α < β := rfl

/-- A net `y : I → α` is eventually constant if there exists `β : I` such that `y γ = y β` for
all `γ ≥ β`. -/
def IsEventuallyConst {I α : Type*} [Preorder I] (y : I → α) : Prop :=
  ∃ β : I, ∀ γ : I, β ≤ γ → y γ = y β

/-- Definitional unfolding of `IsEventuallyConst`. -/
theorem isEventuallyConst_def {I α : Type*} [Preorder I] (y : I → α) :
    IsEventuallyConst y = ∃ β : I, ∀ γ : I, β ≤ γ → y γ = y β := rfl

/-- A sequence `u : ℕ → X` is minimizing for `f : X → EReal` if `f (u n) → ⨅ x, f x`. -/
def IsMinimizingSeq {X : Type*} (f : X → EReal) (u : ℕ → X) : Prop :=
  Tendsto (f ∘ u) atTop (𝓝 (⨅ x, f x))

/-- Definitional unfolding of `IsMinimizingSeq`. -/
theorem isMinimizingSeq_def {X : Type*} (f : X → EReal) (u : ℕ → X) :
    IsMinimizingSeq f u = Tendsto (f ∘ u) atTop (𝓝 (⨅ x, f x)) := rfl

/-- A net `u : I → X` is minimizing for `f : X → EReal` if `f (u α) → ⨅ x, f x` along
`atTop`. -/
def IsMinimizingNet {X I : Type*} [Preorder I] (f : X → EReal) (u : I → X) : Prop :=
  Tendsto (f ∘ u) atTop (𝓝 (⨅ x, f x))

/-- Definitional unfolding of `IsMinimizingNet`. -/
theorem isMinimizingNet_def {X I : Type*} [Preorder I] (f : X → EReal) (u : I → X) :
    IsMinimizingNet f u = Tendsto (f ∘ u) atTop (𝓝 (⨅ x, f x)) := rfl

/-- The set of global minimizers of `f : X → EReal`. -/
def argmin {X : Type*} (f : X → EReal) : Set X :=
  {x : X | f x = ⨅ y, f y}

/-- Definitional unfolding of `argmin`. -/
theorem argmin_def {X : Type*} (f : X → EReal) :
    argmin f = {x : X | f x = ⨅ y, f y} := rfl

/-- Membership characterization of `argmin f`. -/
@[simp]
theorem mem_argmin_iff {X : Type*} (f : X → EReal) (x : X) :
    x ∈ argmin f ↔ f x = ⨅ y, f y := Iff.rfl

/-- An open interval `(p, q)` in `EReal` is a jump of `f : X → EReal` if `p < q`, both `p` and
`q` belong to `Set.range f`, and no `z : X` satisfies `p < f z < q`. -/
def IsJump {X : Type*} (f : X → EReal) (p q : EReal) : Prop :=
  p < q ∧ p ∈ Set.range f ∧ q ∈ Set.range f ∧ ¬ ∃ z : X, p < f z ∧ f z < q

/-- Definitional unfolding of `IsJump`. -/
theorem isJump_def {X : Type*} (f : X → EReal) (p q : EReal) :
    IsJump f p q =
      (p < q ∧ p ∈ Set.range f ∧ q ∈ Set.range f ∧ ¬ ∃ z : X, p < f z ∧ f z < q) := rfl

/-- A pair `(x, y)` is a jump point of `f : X → EReal` if either `(f x, f y)` or `(f y, f x)` is
a jump of `f`. -/
def IsJumpPoint {X : Type*} (f : X → EReal) (x y : X) : Prop :=
  IsJump f (f x) (f y) ∨ IsJump f (f y) (f x)

/-- Definitional unfolding of `IsJumpPoint`. -/
theorem isJumpPoint_def {X : Type*} (f : X → EReal) (x y : X) :
    IsJumpPoint f x y = (IsJump f (f x) (f y) ∨ IsJump f (f y) (f x)) := rfl

/-- A function `f : X → EReal` has a jump at `x : X` if there exists `y : X` such that `(x, y)`
is a jump point of `f`. -/
def HasJumpAt {X : Type*} (f : X → EReal) (x : X) : Prop :=
  ∃ y : X, IsJumpPoint f x y

/-- Definitional unfolding of `HasJumpAt`. -/
theorem hasJumpAt_def {X : Type*} (f : X → EReal) (x : X) :
    HasJumpAt f x = ∃ y : X, IsJumpPoint f x y := rfl

/-- A function `f : X → EReal` has a jump if there exist `x, y : X` such that `(x, y)` is a jump
point of `f`. -/
def HasJump {X : Type*} (f : X → EReal) : Prop :=
  ∃ x y : X, IsJumpPoint f x y

/-- Definitional unfolding of `HasJump`. -/
theorem hasJump_def {X : Type*} (f : X → EReal) :
    HasJump f = ∃ x y : X, IsJumpPoint f x y := rfl

end Preliminaries

/-! ### 2. Section 2 Jump Examples -/

section JumpExamples

/-- Discontinuous piecewise-linear function `ℝ → EReal` sending `x ≤ 0` to `x` and `x > 0` to
`x + 1`; it omits `1` from its range and therefore has no jump. -/
noncomputable def noJumpEx (x : ℝ) : EReal :=
  if x ≤ 0 then (x : EReal) else ((x + 1 : ℝ) : EReal)

/-- Definitional unfolding of `noJumpEx`. -/
theorem noJumpEx_def (x : ℝ) :
    noJumpEx x = if x ≤ 0 then (x : EReal) else ((x + 1 : ℝ) : EReal) := rfl

private theorem not_isJump_noJumpEx_pair (x y : ℝ) :
    ¬ IsJump noJumpEx (noJumpEx x) (noJumpEx y) := by
  rintro ⟨hpq, -, -, hno⟩
  by_cases hx : x ≤ 0 <;> by_cases hy : y ≤ 0
  · simp only [noJumpEx, ite_eq_left hx, ite_eq_left hy, EReal.coe_lt_coe_iff] at hpq
    refine hno ⟨(x + y) / 2, ?_⟩
    have hz : (x + y) / 2 ≤ 0 := by linarith
    simp only [noJumpEx, ite_eq_left hx, ite_eq_left hy, ite_eq_left hz, EReal.coe_lt_coe_iff]
    constructor <;> linarith
  · have hy' : 0 < y := lt_of_not_ge hy
    rcases lt_or_eq_of_le hx with hxlt | rfl
    · refine hno ⟨x / 2, ?_⟩
      have hz : x / 2 ≤ 0 := by linarith
      simp only [noJumpEx, ite_eq_left hx, ite_eq_right hy, ite_eq_left hz, EReal.coe_lt_coe_iff]
      constructor <;> linarith
    · refine hno ⟨y / 2, ?_⟩
      have hz : ¬ (y / 2 ≤ 0) := not_le.mpr (half_pos hy')
      simp only [noJumpEx, ite_eq_left hx, ite_eq_right hy, ite_eq_right hz,
        EReal.coe_lt_coe_iff]
      constructor <;> linarith
  · have hx' : 0 < x := lt_of_not_ge hx
    simp only [noJumpEx, ite_eq_right hx, ite_eq_left hy, EReal.coe_lt_coe_iff] at hpq
    linarith
  · simp only [noJumpEx, ite_eq_right hx, ite_eq_right hy, EReal.coe_lt_coe_iff] at hpq
    refine hno ⟨(x + y) / 2, ?_⟩
    have hz : ¬ ((x + y) / 2 ≤ 0) := by linarith
    simp only [noJumpEx, ite_eq_right hx, ite_eq_right hy, ite_eq_right hz,
      EReal.coe_lt_coe_iff]
    constructor <;> linarith

/-- The function `noJumpEx` has no jump. -/
theorem not_hasJump_noJumpEx : ¬ HasJump noJumpEx := by
  rintro ⟨x, y, h | h⟩
  · exact not_isJump_noJumpEx_pair x y h
  · exact not_isJump_noJumpEx_pair y x h

/-- Unit step function `ℝ → EReal` equal to `0` on `(-∞, 0]` and `1` on `(0, ∞)`, which has
jump `(0, 1)`. -/
noncomputable def jumpEx (x : ℝ) : EReal :=
  if x ≤ 0 then 0 else 1

/-- Definitional unfolding of `jumpEx`. -/
theorem jumpEx_def (x : ℝ) :
    jumpEx x = if x ≤ 0 then 0 else 1 := rfl

/-- The interval `(0, 1)` is a jump of `jumpEx`. -/
theorem isJump_jumpEx_zero_one : IsJump jumpEx 0 1 := by
  refine ⟨zero_lt_one, ⟨0, ?_⟩, ⟨1, ?_⟩, ?_⟩
  · simp [jumpEx]
  · simp [jumpEx]
  · rintro ⟨z, hz0, hz1⟩
    by_cases hz : z ≤ 0
    · simp [jumpEx, hz] at hz0
    · simp [jumpEx, hz] at hz1

end JumpExamples

/-! ### 3. The 27 Continuity Conditions -/

section ContinuityConditions

variable {X : Type u} [TopologicalSpace X]

/-! #### 3.1 Relaxations of lower semi-continuity (items 1–10) -/

/-- **1. Lower semi-continuous (`LSC`) at `x`**: `f x ≤ liminf f (𝓝 x)`. -/
def IsLSCAt (f : X → EReal) (x : X) : Prop :=
  f x ≤ liminf f (𝓝 x)

/-- Definitional unfolding of `IsLSCAt`. -/
theorem isLSCAt_def (f : X → EReal) (x : X) :
    IsLSCAt f x = (f x ≤ liminf f (𝓝 x)) := rfl

/-- Global lower semi-continuity (`LSC`): `IsLSCAt f x` for all `x : X`. -/
def IsLSC (f : X → EReal) : Prop :=
  ∀ x : X, IsLSCAt f x

/-- Definitional unfolding of `IsLSC`. -/
theorem isLSC_def (f : X → EReal) :
    IsLSC f = ∀ x : X, IsLSCAt f x := rfl

/-- **2. Sequentially lower semi-continuous (`SLSC`) at `x`**: for every sequence `u → x`,
`f x ≤ liminf (f ∘ u) atTop`. -/
def IsSLSCAt (f : X → EReal) (x : X) : Prop :=
  ∀ u : ℕ → X, Tendsto u atTop (𝓝 x) → f x ≤ liminf (f ∘ u) atTop

/-- Definitional unfolding of `IsSLSCAt`. -/
theorem isSLSCAt_def (f : X → EReal) (x : X) :
    IsSLSCAt f x = ∀ u : ℕ → X, Tendsto u atTop (𝓝 x) → f x ≤ liminf (f ∘ u) atTop := rfl

/-- Global sequential lower semi-continuity (`SLSC`): `IsSLSCAt f x` for all `x : X`. -/
def IsSLSC (f : X → EReal) : Prop :=
  ∀ x : X, IsSLSCAt f x

/-- Definitional unfolding of `IsSLSC`. -/
theorem isSLSC_def (f : X → EReal) :
    IsSLSC f = ∀ x : X, IsSLSCAt f x := rfl

/-- **3. Lower pseudo-continuous (`LPC`) at `x`**: for all `y : X` with `f y < f x`,
`f y < liminf f (𝓝 x)`. -/
def IsLPCAt (f : X → EReal) (x : X) : Prop :=
  ∀ y : X, f y < f x → f y < liminf f (𝓝 x)

/-- Definitional unfolding of `IsLPCAt`. -/
theorem isLPCAt_def (f : X → EReal) (x : X) :
    IsLPCAt f x = ∀ y : X, f y < f x → f y < liminf f (𝓝 x) := rfl

/-- Global lower pseudo-continuity (`LPC`): `IsLPCAt f x` for all `x : X`. -/
def IsLPC (f : X → EReal) : Prop :=
  ∀ x : X, IsLPCAt f x

/-- Definitional unfolding of `IsLPC`. -/
theorem isLPC_def (f : X → EReal) :
    IsLPC f = ∀ x : X, IsLPCAt f x := rfl

/-- **4. Sequentially lower pseudo-continuous (`SLPC`) at `x`**: for all `y : X` with `f y < f x`
and every sequence `u → x`, `f y < liminf (f ∘ u) atTop`. -/
def IsSLPCAt (f : X → EReal) (x : X) : Prop :=
  ∀ y : X, f y < f x → ∀ u : ℕ → X, Tendsto u atTop (𝓝 x) → f y < liminf (f ∘ u) atTop

/-- Definitional unfolding of `IsSLPCAt`. -/
theorem isSLPCAt_def (f : X → EReal) (x : X) :
    IsSLPCAt f x =
      ∀ y : X, f y < f x → ∀ u : ℕ → X, Tendsto u atTop (𝓝 x) → f y < liminf (f ∘ u) atTop := rfl

/-- Global sequential lower pseudo-continuity (`SLPC`): `IsSLPCAt f x` for all `x : X`. -/
def IsSLPC (f : X → EReal) : Prop :=
  ∀ x : X, IsSLPCAt f x

/-- Definitional unfolding of `IsSLPC`. -/
theorem isSLPC_def (f : X → EReal) :
    IsSLPC f = ∀ x : X, IsSLPCAt f x := rfl

/-- **5. Weakly lower continuous (`WLC`) at `x`**: for all `y : X` with `f y < f x`, there exists
a neighborhood `U ∈ 𝓝 x` such that `f y ≤ ⨅ z ∈ U, f z`. -/
def IsWLCAt (f : X → EReal) (x : X) : Prop :=
  ∀ y : X, f y < f x → ∃ U ∈ 𝓝 x, f y ≤ ⨅ z ∈ U, f z

/-- Definitional unfolding of `IsWLCAt`. -/
theorem isWLCAt_def (f : X → EReal) (x : X) :
    IsWLCAt f x = ∀ y : X, f y < f x → ∃ U ∈ 𝓝 x, f y ≤ ⨅ z ∈ U, f z := rfl

/-- Global weak lower continuity (`WLC`): `IsWLCAt f x` for all `x : X`. -/
def IsWLC (f : X → EReal) : Prop :=
  ∀ x : X, IsWLCAt f x

/-- Definitional unfolding of `IsWLC`. -/
theorem isWLC_def (f : X → EReal) :
    IsWLC f = ∀ x : X, IsWLCAt f x := rfl

/-- **6. Sequentially weakly lower continuous (`SWLC`) at `x`**: for all `y : X` with `f y < f x`
and every sequence `u → x`, `f y ≤ f (u n)` holds eventually along `atTop`. -/
def IsSWLCAt (f : X → EReal) (x : X) : Prop :=
  ∀ y : X, f y < f x → ∀ u : ℕ → X, Tendsto u atTop (𝓝 x) → ∀ᶠ n in atTop, f y ≤ f (u n)

/-- Definitional unfolding of `IsSWLCAt`. -/
theorem isSWLCAt_def (f : X → EReal) (x : X) :
    IsSWLCAt f x =
      ∀ y : X, f y < f x → ∀ u : ℕ → X, Tendsto u atTop (𝓝 x) → ∀ᶠ n in atTop, f y ≤ f (u n) :=
  rfl

/-- Global sequential weak lower continuity (`SWLC`): `IsSWLCAt f x` for all `x : X`. -/
def IsSWLC (f : X → EReal) : Prop :=
  ∀ x : X, IsSWLCAt f x

/-- Definitional unfolding of `IsSWLC`. -/
theorem isSWLC_def (f : X → EReal) :
    IsSWLC f = ∀ x : X, IsSWLCAt f x := rfl

/-- **7. Lower quasi-continuous (`LQC`) at `x`**: for all `y : X` with `f y < f x`,
`f y ≤ liminf f (𝓝 x)`. -/
def IsLQCAt (f : X → EReal) (x : X) : Prop :=
  ∀ y : X, f y < f x → f y ≤ liminf f (𝓝 x)

/-- Definitional unfolding of `IsLQCAt`. -/
theorem isLQCAt_def (f : X → EReal) (x : X) :
    IsLQCAt f x = ∀ y : X, f y < f x → f y ≤ liminf f (𝓝 x) := rfl

/-- Global lower quasi-continuity (`LQC`): `IsLQCAt f x` for all `x : X`. -/
def IsLQC (f : X → EReal) : Prop :=
  ∀ x : X, IsLQCAt f x

/-- Definitional unfolding of `IsLQC`. -/
theorem isLQC_def (f : X → EReal) :
    IsLQC f = ∀ x : X, IsLQCAt f x := rfl

/-- **8. Sequentially lower quasi-continuous (`SLQC`) at `x`**: for all `y : X` with `f y < f x`
and every sequence `u → x`, `f y ≤ liminf (f ∘ u) atTop`. -/
def IsSLQCAt (f : X → EReal) (x : X) : Prop :=
  ∀ y : X, f y < f x → ∀ u : ℕ → X, Tendsto u atTop (𝓝 x) → f y ≤ liminf (f ∘ u) atTop

/-- Definitional unfolding of `IsSLQCAt`. -/
theorem isSLQCAt_def (f : X → EReal) (x : X) :
    IsSLQCAt f x =
      ∀ y : X, f y < f x → ∀ u : ℕ → X, Tendsto u atTop (𝓝 x) → f y ≤ liminf (f ∘ u) atTop := rfl

/-- Global sequential lower quasi-continuity (`SLQC`): `IsSLQCAt f x` for all `x : X`. -/
def IsSLQC (f : X → EReal) : Prop :=
  ∀ x : X, IsSLQCAt f x

/-- Definitional unfolding of `IsSLQC`. -/
theorem isSLQC_def (f : X → EReal) :
    IsSLQC f = ∀ x : X, IsSLQCAt f x := rfl

/-- **9. Partially lower continuous (`PLC`) at `x`**: for all `y : X` with `f y < f x` such that
`(x, y)` is not a jump point of `f`, there exists `U ∈ 𝓝 x` with `f y ≤ ⨅ z ∈ U, f z`. -/
def IsPLCAt (f : X → EReal) (x : X) : Prop :=
  ∀ y : X, f y < f x → ¬ IsJumpPoint f x y → ∃ U ∈ 𝓝 x, f y ≤ ⨅ z ∈ U, f z

/-- Definitional unfolding of `IsPLCAt`. -/
theorem isPLCAt_def (f : X → EReal) (x : X) :
    IsPLCAt f x =
      ∀ y : X, f y < f x → ¬ IsJumpPoint f x y → ∃ U ∈ 𝓝 x, f y ≤ ⨅ z ∈ U, f z := rfl

/-- Global partial lower continuity (`PLC`): `IsPLCAt f x` for all `x : X`. -/
def IsPLC (f : X → EReal) : Prop :=
  ∀ x : X, IsPLCAt f x

/-- Definitional unfolding of `IsPLC`. -/
theorem isPLC_def (f : X → EReal) :
    IsPLC f = ∀ x : X, IsPLCAt f x := rfl

/-- **10. Sequentially partially lower continuous (`SPLC`) at `x`**: for all `y : X` with
`f y < f x` such that `(x, y)` is not a jump point of `f`, and every sequence `u → x`,
`f y ≤ f (u n)` holds eventually along `atTop`. -/
def IsSPLCAt (f : X → EReal) (x : X) : Prop :=
  ∀ y : X, f y < f x → ¬ IsJumpPoint f x y →
    ∀ u : ℕ → X, Tendsto u atTop (𝓝 x) → ∀ᶠ n in atTop, f y ≤ f (u n)

/-- Definitional unfolding of `IsSPLCAt`. -/
theorem isSPLCAt_def (f : X → EReal) (x : X) :
    IsSPLCAt f x =
      ∀ y : X, f y < f x → ¬ IsJumpPoint f x y →
        ∀ u : ℕ → X, Tendsto u atTop (𝓝 x) → ∀ᶠ n in atTop, f y ≤ f (u n) := rfl

/-- Global sequential partial lower continuity (`SPLC`): `IsSPLCAt f x` for all `x : X`. -/
def IsSPLC (f : X → EReal) : Prop :=
  ∀ x : X, IsSPLCAt f x

/-- Definitional unfolding of `IsSPLC`. -/
theorem isSPLC_def (f : X → EReal) :
    IsSPLC f = ∀ x : X, IsSPLCAt f x := rfl

/-! #### 3.2 Lower semi-continuity from above and strictly from above (items 11–15, 20–23) -/

/-- **11. Submonotone (`SM`) at `x`**: for every net `u : I → X` converging to `x` with `f ∘ u`
antitone, `f x ≤ f (u α)` for all `α : I`. -/
def IsSMAt (f : X → EReal) (x : X) : Prop :=
  ∀ {I : Type u} [Preorder I] [IsDirectedOrder I] [Nonempty I] (u : I → X),
    Tendsto u atTop (𝓝 x) → Antitone (f ∘ u) → ∀ α : I, f x ≤ f (u α)

/-- Definitional unfolding of `IsSMAt`. -/
theorem isSMAt_def (f : X → EReal) (x : X) :
    IsSMAt f x =
      ∀ {I : Type u} [Preorder I] [IsDirectedOrder I] [Nonempty I] (u : I → X),
        Tendsto u atTop (𝓝 x) → Antitone (f ∘ u) → ∀ α : I, f x ≤ f (u α) := rfl

/-- Global submonotonicity (`SM`): `IsSMAt f x` for all `x : X`. -/
def IsSM (f : X → EReal) : Prop :=
  ∀ x : X, IsSMAt f x

/-- Definitional unfolding of `IsSM`. -/
theorem isSM_def (f : X → EReal) :
    IsSM f = ∀ x : X, IsSMAt f x := rfl

/-- **12. Lower monotone (`LM`) at `x`**: for every sequence `u : ℕ → X` converging to `x` with
`f ∘ u` antitone, `f x ≤ f (u n)` for all `n : ℕ`. -/
def IsLMAt (f : X → EReal) (x : X) : Prop :=
  ∀ u : ℕ → X, Tendsto u atTop (𝓝 x) → Antitone (f ∘ u) → ∀ n : ℕ, f x ≤ f (u n)

/-- Definitional unfolding of `IsLMAt`. -/
theorem isLMAt_def (f : X → EReal) (x : X) :
    IsLMAt f x =
      ∀ u : ℕ → X, Tendsto u atTop (𝓝 x) → Antitone (f ∘ u) → ∀ n : ℕ, f x ≤ f (u n) := rfl

/-- Global lower monotonicity (`LM`): `IsLMAt f x` for all `x : X`. -/
def IsLM (f : X → EReal) : Prop :=
  ∀ x : X, IsLMAt f x

/-- Definitional unfolding of `IsLM`. -/
theorem isLM_def (f : X → EReal) :
    IsLM f = ∀ x : X, IsLMAt f x := rfl

/-- **13. Lower semi-continuous from above (`LSCA`) at `x`**: for every sequence `u : ℕ → X`
converging to `x` with `f ∘ u` antitone and converging to `L : EReal`, `f x ≤ L`. -/
def IsLSCAAt (f : X → EReal) (x : X) : Prop :=
  ∀ u : ℕ → X, Tendsto u atTop (𝓝 x) → Antitone (f ∘ u) →
    ∀ L : EReal, Tendsto (f ∘ u) atTop (𝓝 L) → f x ≤ L

/-- Definitional unfolding of `IsLSCAAt`. -/
theorem isLSCAAt_def (f : X → EReal) (x : X) :
    IsLSCAAt f x =
      ∀ u : ℕ → X, Tendsto u atTop (𝓝 x) → Antitone (f ∘ u) →
        ∀ L : EReal, Tendsto (f ∘ u) atTop (𝓝 L) → f x ≤ L := rfl

/-- Global lower semi-continuity from above (`LSCA`): `IsLSCAAt f x` for all `x : X`. -/
def IsLSCA (f : X → EReal) : Prop :=
  ∀ x : X, IsLSCAAt f x

/-- Definitional unfolding of `IsLSCA`. -/
theorem isLSCA_def (f : X → EReal) :
    IsLSCA f = ∀ x : X, IsLSCAAt f x := rfl

/-- **14. Decreasing semi-continuous (`DSC`) at `x`**: for every net `u : I → X` converging to `x`
with `f ∘ u` strictly antitone and converging to `L : EReal`, `f x ≤ L`. -/
def IsDSCAt (f : X → EReal) (x : X) : Prop :=
  ∀ {I : Type u} [Preorder I] [IsDirectedOrder I] [Nonempty I] (u : I → X),
    Tendsto u atTop (𝓝 x) → StrictAnti (f ∘ u) →
    ∀ L : EReal, Tendsto (f ∘ u) atTop (𝓝 L) → f x ≤ L

/-- Definitional unfolding of `IsDSCAt`. -/
theorem isDSCAt_def (f : X → EReal) (x : X) :
    IsDSCAt f x =
      ∀ {I : Type u} [Preorder I] [IsDirectedOrder I] [Nonempty I] (u : I → X),
        Tendsto u atTop (𝓝 x) → StrictAnti (f ∘ u) →
        ∀ L : EReal, Tendsto (f ∘ u) atTop (𝓝 L) → f x ≤ L := rfl

/-- Global decreasing semi-continuity (`DSC`): `IsDSCAt f x` for all `x : X`. -/
def IsDSC (f : X → EReal) : Prop :=
  ∀ x : X, IsDSCAt f x

/-- Definitional unfolding of `IsDSC`. -/
theorem isDSC_def (f : X → EReal) :
    IsDSC f = ∀ x : X, IsDSCAt f x := rfl

/-- **14'. Non-trivial decreasing semi-continuous at `x`**: `IsDSCAt` restricted to nets indexed
by non-trivial directed preorders (`IsNonTrivialPreorder I`). -/
def IsNonTrivDSCAt (f : X → EReal) (x : X) : Prop :=
  ∀ {I : Type u} [Preorder I] [IsDirectedOrder I] [Nonempty I],
    IsNonTrivialPreorder I → ∀ (u : I → X), Tendsto u atTop (𝓝 x) → StrictAnti (f ∘ u) →
    ∀ L : EReal, Tendsto (f ∘ u) atTop (𝓝 L) → f x ≤ L

/-- Definitional unfolding of `IsNonTrivDSCAt`. -/
theorem isNonTrivDSCAt_def (f : X → EReal) (x : X) :
    IsNonTrivDSCAt f x =
      ∀ {I : Type u} [Preorder I] [IsDirectedOrder I] [Nonempty I],
        IsNonTrivialPreorder I → ∀ (u : I → X), Tendsto u atTop (𝓝 x) → StrictAnti (f ∘ u) →
        ∀ L : EReal, Tendsto (f ∘ u) atTop (𝓝 L) → f x ≤ L := rfl

/-- Global non-trivial decreasing semi-continuity: `IsNonTrivDSCAt f x` for all `x : X`. -/
def IsNonTrivDSC (f : X → EReal) : Prop :=
  ∀ x : X, IsNonTrivDSCAt f x

/-- Definitional unfolding of `IsNonTrivDSC`. -/
theorem isNonTrivDSC_def (f : X → EReal) :
    IsNonTrivDSC f = ∀ x : X, IsNonTrivDSCAt f x := rfl

/-- **15. Sequentially decreasing semi-continuous (`SDSC`) at `x`**: for every sequence
`u : ℕ → X` converging to `x` with `f ∘ u` strictly antitone and converging to `L : EReal`,
`f x ≤ L`. -/
def IsSDSCAt (f : X → EReal) (x : X) : Prop :=
  ∀ u : ℕ → X, Tendsto u atTop (𝓝 x) → StrictAnti (f ∘ u) →
    ∀ L : EReal, Tendsto (f ∘ u) atTop (𝓝 L) → f x ≤ L

/-- Definitional unfolding of `IsSDSCAt`. -/
theorem isSDSCAt_def (f : X → EReal) (x : X) :
    IsSDSCAt f x =
      ∀ u : ℕ → X, Tendsto u atTop (𝓝 x) → StrictAnti (f ∘ u) →
        ∀ L : EReal, Tendsto (f ∘ u) atTop (𝓝 L) → f x ≤ L := rfl

/-- Global sequential decreasing semi-continuity (`SDSC`): `IsSDSCAt f x` for all `x : X`. -/
def IsSDSC (f : X → EReal) : Prop :=
  ∀ x : X, IsSDSCAt f x

/-- Definitional unfolding of `IsSDSC`. -/
theorem isSDSC_def (f : X → EReal) :
    IsSDSC f = ∀ x : X, IsSDSCAt f x := rfl

/-! #### 3.3 Strong global-infimum distillations (items 16–19) -/

/-- **16. Regular global infimum (`RGI`) at `x`**: either `f x = ⨅ z, f z` or there exists a
neighborhood `U ∈ 𝓝 x` with `(⨅ z, f z) < ⨅ z ∈ U, f z`. -/
def IsRGIAt (f : X → EReal) (x : X) : Prop :=
  f x = (⨅ z, f z) ∨ ∃ U ∈ 𝓝 x, (⨅ z, f z) < ⨅ z ∈ U, f z

/-- Definitional unfolding of `IsRGIAt`. -/
theorem isRGIAt_def (f : X → EReal) (x : X) :
    IsRGIAt f x = (f x = (⨅ z, f z) ∨ ∃ U ∈ 𝓝 x, (⨅ z, f z) < ⨅ z ∈ U, f z) := rfl

/-- Global regular global infimum (`RGI`): `IsRGIAt f x` for all `x : X`. -/
def IsRGI (f : X → EReal) : Prop :=
  ∀ x : X, IsRGIAt f x

/-- Definitional unfolding of `IsRGI`. -/
theorem isRGI_def (f : X → EReal) :
    IsRGI f = ∀ x : X, IsRGIAt f x := rfl

/-- **17. Inf-sequentially lower semi-continuous (`ISLSC`) at `x`**: either `f x = ⨅ z, f z` or
no minimizing sequence for `f` converges to `x`. -/
def IsISLSCAt (f : X → EReal) (x : X) : Prop :=
  f x = (⨅ z, f z) ∨ ¬ ∃ u : ℕ → X, Tendsto u atTop (𝓝 x) ∧ IsMinimizingSeq f u

/-- Definitional unfolding of `IsISLSCAt`. -/
theorem isISLSCAt_def (f : X → EReal) (x : X) :
    IsISLSCAt f x =
      (f x = (⨅ z, f z) ∨ ¬ ∃ u : ℕ → X, Tendsto u atTop (𝓝 x) ∧ IsMinimizingSeq f u) := rfl

/-- Global inf-sequential lower semi-continuity (`ISLSC`): `IsISLSCAt f x` for all `x : X`. -/
def IsISLSC (f : X → EReal) : Prop :=
  ∀ x : X, IsISLSCAt f x

/-- Definitional unfolding of `IsISLSC`. -/
theorem isISLSC_def (f : X → EReal) :
    IsISLSC f = ∀ x : X, IsISLSCAt f x := rfl

/-- **18. Quasi-regular global infimum (`QRGI`) at `x`**: either `(⨅ z, f z) ∈ f '' V` for every
`V ∈ 𝓝 x`, or there exists `U ∈ 𝓝 x` with `(⨅ z, f z) < ⨅ z ∈ U, f z`. -/
def IsQRGIAt (f : X → EReal) (x : X) : Prop :=
  (∀ V ∈ 𝓝 x, (⨅ z, f z) ∈ f '' V) ∨ (∃ U ∈ 𝓝 x, (⨅ z, f z) < ⨅ z ∈ U, f z)

/-- Definitional unfolding of `IsQRGIAt`. -/
theorem isQRGIAt_def (f : X → EReal) (x : X) :
    IsQRGIAt f x =
      ((∀ V ∈ 𝓝 x, (⨅ z, f z) ∈ f '' V) ∨ (∃ U ∈ 𝓝 x, (⨅ z, f z) < ⨅ z ∈ U, f z)) := rfl

/-- Global quasi-regular global infimum (`QRGI`): `IsQRGIAt f x` for all `x : X`. -/
def IsQRGI (f : X → EReal) : Prop :=
  ∀ x : X, IsQRGIAt f x

/-- Definitional unfolding of `IsQRGI`. -/
theorem isQRGI_def (f : X → EReal) :
    IsQRGI f = ∀ x : X, IsQRGIAt f x := rfl

/-- **19. Sequentially quasi-regular global infimum (`SQRGI`) at `x`**: either no minimizing
sequence for `f` converges to `x`, or there exists a sequence in `argmin f` converging to `x`. -/
def IsSQRGIAt (f : X → EReal) (x : X) : Prop :=
  (¬ ∃ u : ℕ → X, Tendsto u atTop (𝓝 x) ∧ IsMinimizingSeq f u) ∨
    (∃ u : ℕ → X, (∀ n, u n ∈ argmin f) ∧ Tendsto u atTop (𝓝 x))

/-- Definitional unfolding of `IsSQRGIAt`. -/
theorem isSQRGIAt_def (f : X → EReal) (x : X) :
    IsSQRGIAt f x =
      ((¬ ∃ u : ℕ → X, Tendsto u atTop (𝓝 x) ∧ IsMinimizingSeq f u) ∨
        (∃ u : ℕ → X, (∀ n, u n ∈ argmin f) ∧ Tendsto u atTop (𝓝 x))) := rfl

/-- Global sequential quasi-regular global infimum (`SQRGI`): `IsSQRGIAt f x` for all `x : X`. -/
def IsSQRGI (f : X → EReal) : Prop :=
  ∀ x : X, IsSQRGIAt f x

/-- Definitional unfolding of `IsSQRGI`. -/
theorem isSQRGI_def (f : X → EReal) :
    IsSQRGI f = ∀ x : X, IsSQRGIAt f x := rfl

/-! #### 3.4 Below lower semi-continuity from above (items 20–23) -/

/-- **20. Uniformly below lower semi-continuous from above (`UBLSCA`)**: there exists
`a > ⨅ z, f z` such that for all `x : X` and every net `u : I → X` converging to `x` with `f ∘ u`
antitone, bounded above by `a`, and converging to `L : EReal`, `f x ≤ L`. -/
def IsUBLSCA (f : X → EReal) : Prop :=
  ∃ a : EReal, (⨅ z, f z) < a ∧
    ∀ x : X, ∀ {I : Type u} [Preorder I] [IsDirectedOrder I] [Nonempty I] (u : I → X),
      Tendsto u atTop (𝓝 x) → Antitone (f ∘ u) → (∀ α : I, f (u α) ≤ a) →
      ∀ L : EReal, Tendsto (f ∘ u) atTop (𝓝 L) → f x ≤ L

/-- Definitional unfolding of `IsUBLSCA`. -/
theorem isUBLSCA_def (f : X → EReal) :
    IsUBLSCA f =
      ∃ a : EReal, (⨅ z, f z) < a ∧
        ∀ x : X, ∀ {I : Type u} [Preorder I] [IsDirectedOrder I] [Nonempty I] (u : I → X),
          Tendsto u atTop (𝓝 x) → Antitone (f ∘ u) → (∀ α : I, f (u α) ≤ a) →
          ∀ L : EReal, Tendsto (f ∘ u) atTop (𝓝 L) → f x ≤ L := rfl

/-- **21. Uniformly below sequentially lower semi-continuous from above (`UBSLSCA`)**: there exists
`a > ⨅ z, f z` such that for all `x : X` and every sequence `u : ℕ → X` converging to `x` with
`f ∘ u` antitone, bounded above by `a`, and converging to `L : EReal`, `f x ≤ L`. -/
def IsUBSLSCA (f : X → EReal) : Prop :=
  ∃ a : EReal, (⨅ z, f z) < a ∧
    ∀ x : X, ∀ u : ℕ → X, Tendsto u atTop (𝓝 x) → Antitone (f ∘ u) →
      (∀ n : ℕ, f (u n) ≤ a) → ∀ L : EReal, Tendsto (f ∘ u) atTop (𝓝 L) → f x ≤ L

/-- Definitional unfolding of `IsUBSLSCA`. -/
theorem isUBSLSCA_def (f : X → EReal) :
    IsUBSLSCA f =
      ∃ a : EReal, (⨅ z, f z) < a ∧
        ∀ x : X, ∀ u : ℕ → X, Tendsto u atTop (𝓝 x) → Antitone (f ∘ u) →
          (∀ n : ℕ, f (u n) ≤ a) → ∀ L : EReal, Tendsto (f ∘ u) atTop (𝓝 L) → f x ≤ L := rfl

/-- **22. Below lower semi-continuous from above (`BLSCA`) at `x`**: there exists `a > ⨅ z, f z`
such that for every net `u : I → X` converging to `x` with `f ∘ u` antitone, bounded above by
`a`, and converging to `L : EReal`, `f x ≤ L`. -/
def IsBLSCAAt (f : X → EReal) (x : X) : Prop :=
  ∃ a : EReal, (⨅ z, f z) < a ∧
    ∀ {I : Type u} [Preorder I] [IsDirectedOrder I] [Nonempty I] (u : I → X),
      Tendsto u atTop (𝓝 x) → Antitone (f ∘ u) → (∀ α : I, f (u α) ≤ a) →
      ∀ L : EReal, Tendsto (f ∘ u) atTop (𝓝 L) → f x ≤ L

/-- Definitional unfolding of `IsBLSCAAt`. -/
theorem isBLSCAAt_def (f : X → EReal) (x : X) :
    IsBLSCAAt f x =
      ∃ a : EReal, (⨅ z, f z) < a ∧
        ∀ {I : Type u} [Preorder I] [IsDirectedOrder I] [Nonempty I] (u : I → X),
          Tendsto u atTop (𝓝 x) → Antitone (f ∘ u) → (∀ α : I, f (u α) ≤ a) →
          ∀ L : EReal, Tendsto (f ∘ u) atTop (𝓝 L) → f x ≤ L := rfl

/-- Global below lower semi-continuity from above (`BLSCA`): `IsBLSCAAt f x` for all `x : X`. -/
def IsBLSCA (f : X → EReal) : Prop :=
  ∀ x : X, IsBLSCAAt f x

/-- Definitional unfolding of `IsBLSCA`. -/
theorem isBLSCA_def (f : X → EReal) :
    IsBLSCA f = ∀ x : X, IsBLSCAAt f x := rfl

/-- **23. Below sequentially lower semi-continuous from above (`BSLSCA`) at `x`**: there exists
`a > ⨅ z, f z` such that for every sequence `u : ℕ → X` converging to `x` with `f ∘ u` antitone,
bounded above by `a`, and converging to `L : EReal`, `f x ≤ L`. -/
def IsBSLSCAAt (f : X → EReal) (x : X) : Prop :=
  ∃ a : EReal, (⨅ z, f z) < a ∧
    ∀ u : ℕ → X, Tendsto u atTop (𝓝 x) → Antitone (f ∘ u) →
      (∀ n : ℕ, f (u n) ≤ a) → ∀ L : EReal, Tendsto (f ∘ u) atTop (𝓝 L) → f x ≤ L

/-- Definitional unfolding of `IsBSLSCAAt`. -/
theorem isBSLSCAAt_def (f : X → EReal) (x : X) :
    IsBSLSCAAt f x =
      ∃ a : EReal, (⨅ z, f z) < a ∧
        ∀ u : ℕ → X, Tendsto u atTop (𝓝 x) → Antitone (f ∘ u) →
          (∀ n : ℕ, f (u n) ≤ a) → ∀ L : EReal, Tendsto (f ∘ u) atTop (𝓝 L) → f x ≤ L := rfl

/-- Global below sequential lower semi-continuity from above (`BSLSCA`): `IsBSLSCAAt f x` for all
`x : X`. -/
def IsBSLSCA (f : X → EReal) : Prop :=
  ∀ x : X, IsBSLSCAAt f x

/-- Definitional unfolding of `IsBSLSCA`. -/
theorem isBSLSCA_def (f : X → EReal) :
    IsBSLSCA f = ∀ x : X, IsBSLSCAAt f x := rfl

/-! #### 3.5 Weak (transfer) distillations (items 24–27) -/

/-- **24. Transfer lower continuous (`TLC`) at `x`**: either `f x = ⨅ z, f z` or there exist
`y : X` and `U ∈ 𝓝 x` such that `f y < f z` for all `z ∈ U`. -/
def IsTLCAt (f : X → EReal) (x : X) : Prop :=
  f x = (⨅ z, f z) ∨ ∃ y : X, ∃ U ∈ 𝓝 x, ∀ z ∈ U, f y < f z

/-- Definitional unfolding of `IsTLCAt`. -/
theorem isTLCAt_def (f : X → EReal) (x : X) :
    IsTLCAt f x = (f x = (⨅ z, f z) ∨ ∃ y : X, ∃ U ∈ 𝓝 x, ∀ z ∈ U, f y < f z) := rfl

/-- Global transfer lower continuity (`TLC`): `IsTLCAt f x` for all `x : X`. -/
def IsTLC (f : X → EReal) : Prop :=
  ∀ x : X, IsTLCAt f x

/-- Definitional unfolding of `IsTLC`. -/
theorem isTLC_def (f : X → EReal) :
    IsTLC f = ∀ x : X, IsTLCAt f x := rfl

/-- **25. Sequentially transfer lower continuous (`STLC`) at `x`**: either `f x = ⨅ z, f z` or
there exists `y : X` such that for every sequence `u → x`, `f y < f (u n)` holds eventually along
`atTop`. -/
def IsSTLCAt (f : X → EReal) (x : X) : Prop :=
  f x = (⨅ z, f z) ∨ ∃ y : X, ∀ u : ℕ → X, Tendsto u atTop (𝓝 x) → ∀ᶠ n in atTop, f y < f (u n)

/-- Definitional unfolding of `IsSTLCAt`. -/
theorem isSTLCAt_def (f : X → EReal) (x : X) :
    IsSTLCAt f x =
      (f x = (⨅ z, f z) ∨
        ∃ y : X, ∀ u : ℕ → X, Tendsto u atTop (𝓝 x) → ∀ᶠ n in atTop, f y < f (u n)) := rfl

/-- Global sequential transfer lower continuity (`STLC`): `IsSTLCAt f x` for all `x : X`. -/
def IsSTLC (f : X → EReal) : Prop :=
  ∀ x : X, IsSTLCAt f x

/-- Definitional unfolding of `IsSTLC`. -/
theorem isSTLC_def (f : X → EReal) :
    IsSTLC f = ∀ x : X, IsSTLCAt f x := rfl

/-- **26. Transfer weakly lower continuous (`TWLC`) at `x`**: there exist `y : X` and `U ∈ 𝓝 x`
such that `f y ≤ ⨅ z ∈ U, f z`. -/
def IsTWLCAt (f : X → EReal) (x : X) : Prop :=
  ∃ y : X, ∃ U ∈ 𝓝 x, f y ≤ ⨅ z ∈ U, f z

/-- Definitional unfolding of `IsTWLCAt`. -/
theorem isTWLCAt_def (f : X → EReal) (x : X) :
    IsTWLCAt f x = ∃ y : X, ∃ U ∈ 𝓝 x, f y ≤ ⨅ z ∈ U, f z := rfl

/-- Global transfer weak lower continuity (`TWLC`): `IsTWLCAt f x` for all `x : X`. -/
def IsTWLC (f : X → EReal) : Prop :=
  ∀ x : X, IsTWLCAt f x

/-- Definitional unfolding of `IsTWLC`. -/
theorem isTWLC_def (f : X → EReal) :
    IsTWLC f = ∀ x : X, IsTWLCAt f x := rfl

/-- **27. Sequentially transfer weakly lower continuous (`STWLC`) at `x`**: there exists `y : X`
such that for every sequence `u → x`, `f y ≤ liminf (f ∘ u) atTop`. -/
def IsSTWLCAt (f : X → EReal) (x : X) : Prop :=
  ∃ y : X, ∀ u : ℕ → X, Tendsto u atTop (𝓝 x) → f y ≤ liminf (f ∘ u) atTop

/-- Definitional unfolding of `IsSTWLCAt`. -/
theorem isSTWLCAt_def (f : X → EReal) (x : X) :
    IsSTWLCAt f x =
      ∃ y : X, ∀ u : ℕ → X, Tendsto u atTop (𝓝 x) → f y ≤ liminf (f ∘ u) atTop := rfl

/-- Global sequential transfer weak lower continuity (`STWLC`): `IsSTWLCAt f x` for all
`x : X`. -/
def IsSTWLC (f : X → EReal) : Prop :=
  ∀ x : X, IsSTWLCAt f x

/-- Definitional unfolding of `IsSTWLC`. -/
theorem isSTWLC_def (f : X → EReal) :
    IsSTWLC f = ∀ x : X, IsSTWLCAt f x := rfl

end ContinuityConditions

/-! ### 4. Essential `EReal`, Filter, and Semicontinuity API -/

section BasicAPI

/-- Neighborhood `liminf` of an `EReal`-valued function expressed as `⨆ U ∈ 𝓝 x, ⨅ y ∈ U, f y`. -/
theorem liminf_nhds_eq_iSup_iInf {X : Type*} [TopologicalSpace X] (f : X → EReal) (x : X) :
    liminf f (𝓝 x) = ⨆ U ∈ 𝓝 x, ⨅ y ∈ U, f y :=
  liminf_eq_iSup_iInf

/-- Filter `liminf` along `atTop` on a directed nonempty preorder expressed as
`⨆ α, ⨅ β ≥ α, u β`. -/
theorem liminf_atTop_eq_iSup_iInf {I : Type*} [Preorder I] [IsDirectedOrder I] [Nonempty I]
    (u : I → EReal) :
    liminf u atTop = ⨆ α : I, ⨅ β ≥ α, u β := by
  simpa only [iSup_true, mem_Ici] using atTop_basis.liminf_eq_iSup_iInf (u := u)

/-- Every antitone net into `EReal` converges along `atTop` to its global infimum. -/
theorem tendsto_atTop_iInf_of_antitone {I : Type*} [Preorder I] {u : I → EReal}
    (hu : Antitone u) :
    Tendsto u atTop (𝓝 (⨅ α : I, u α)) :=
  tendsto_atTop_iInf hu

/-- If `b < liminf u F` for `u : α → EReal`, then `b < u a` holds eventually along `F`. -/
theorem eventually_lt_of_lt_liminf {α : Type*} {F : Filter α} {u : α → EReal} {b : EReal}
    (h : b < liminf u F) :
    ∀ᶠ a in F, b < u a :=
  Filter.eventually_lt_of_lt_liminf h

/-- Strict-inequality characterization of `b < liminf u F` for `EReal`-valued functions. -/
theorem lt_liminf_iff {α : Type*} {F : Filter α} {u : α → EReal} {b : EReal} :
    b < liminf u F ↔ ∃ c : EReal, b < c ∧ ∀ᶠ a in F, c < u a := by
  refine ⟨fun h ↦ ?_, fun ⟨c, hbc, hc⟩ ↦ ?_⟩
  · obtain ⟨c, hbc, hc⟩ := exists_between h
    exact ⟨c, hbc, Filter.eventually_lt_of_lt_liminf hc⟩
  · exact hbc.trans_le (le_liminf_of_le (by isBoundedDefault) (hc.mono fun _ ha ↦ ha.le))

/-- Weak-inequality variant of `lt_liminf_iff` for `EReal`-valued functions. -/
theorem lt_liminf_iff' {α : Type*} {F : Filter α} {u : α → EReal} {b : EReal} :
    b < liminf u F ↔ ∃ c : EReal, b < c ∧ ∀ᶠ a in F, c ≤ u a := by
  rw [Filter.liminf_eq, lt_sSup_iff]
  exact ⟨fun ⟨c, hc, hbc⟩ ↦ ⟨c, hbc, hc⟩, fun ⟨c, hbc, hc⟩ ↦ ⟨c, hc, hbc⟩⟩

variable {X : Type u} [TopologicalSpace X]

/-- Pointwise `LSCA` characterized via sequential `liminf`. -/
theorem isLSCAAt_iff_liminf {f : X → EReal} {x : X} :
    IsLSCAAt f x ↔
      ∀ u : ℕ → X, Tendsto u atTop (𝓝 x) → Antitone (f ∘ u) → f x ≤ liminf (f ∘ u) atTop := by
  refine ⟨fun h u hu hanti ↦ ?_, fun h u hu hanti L hL ↦ ?_⟩
  · have hconv := tendsto_atTop_iInf_of_antitone hanti
    rw [hconv.liminf_eq]
    exact h u hu hanti _ hconv
  · rw [← hL.liminf_eq]
    exact h u hu hanti

/-- Pointwise `LSCA` characterized via the infimum along antitone sequences converging to `x`. -/
theorem isLSCAAt_iff_iInf {f : X → EReal} {x : X} :
    IsLSCAAt f x ↔
      ∀ u : ℕ → X, Tendsto u atTop (𝓝 x) → Antitone (f ∘ u) → f x ≤ ⨅ n : ℕ, f (u n) := by
  refine ⟨fun h u hu hanti ↦ ?_, fun h u hu hanti L hL ↦ ?_⟩
  · exact h u hu hanti _ (tendsto_atTop_iInf_of_antitone hanti)
  · rw [tendsto_nhds_unique hL (tendsto_atTop_iInf_of_antitone hanti)]
    exact h u hu hanti

/-- Pointwise `SDSC` characterized via the infimum along strictly antitone sequences converging to
`x`. -/
theorem isSDSCAt_iff_iInf {f : X → EReal} {x : X} :
    IsSDSCAt f x ↔
      ∀ u : ℕ → X, Tendsto u atTop (𝓝 x) → StrictAnti (f ∘ u) → f x ≤ ⨅ n : ℕ, f (u n) := by
  refine ⟨fun h u hu hstrict ↦ ?_, fun h u hu hstrict L hL ↦ ?_⟩
  · exact h u hu hstrict _ (tendsto_atTop_iInf_of_antitone hstrict.antitone)
  · rw [tendsto_nhds_unique hL (tendsto_atTop_iInf_of_antitone hstrict.antitone)]
    exact h u hu hstrict

/-- Pointwise `LSC` coincides with Mathlib's `LowerSemicontinuousAt`. -/
theorem isLSCAt_iff_lowerSemicontinuousAt {f : X → EReal} {x : X} :
    IsLSCAt f x ↔ LowerSemicontinuousAt f x :=
  lowerSemicontinuousAt_iff_le_liminf.symm

/-- Global `LSC` coincides with Mathlib's `LowerSemicontinuous`. -/
theorem isLSC_iff_lowerSemicontinuous {f : X → EReal} :
    IsLSC f ↔ LowerSemicontinuous f :=
  lowerSemicontinuous_iff_le_liminf.symm

/-- Neighborhood-filter strict-inequality characterization of pointwise `LPC`. -/
theorem isLPCAt_iff_eventually_lt {f : X → EReal} {x : X} :
    IsLPCAt f x ↔ ∀ y : X, f y < f x → ∀ᶠ z in 𝓝 x, f y < f z := by
  refine ⟨fun h y hy ↦ Filter.eventually_lt_of_lt_liminf (h y hy), fun h y hy ↦ ?_⟩
  have hy_ev : ∀ᶠ z in 𝓝 x, f y < f z := h y hy
  have hy_le : f y ≤ liminf f (𝓝 x) :=
    le_liminf_of_le (by isBoundedDefault) (hy_ev.mono fun _ hz ↦ hz.le)
  refine lt_of_le_of_ne hy_le fun heq ↦ ?_
  have hnot : ¬ ∀ᶠ z in 𝓝 x, f x ≤ f z := fun hfx ↦
    hy.not_ge ((le_liminf_of_le (by isBoundedDefault) hfx).trans_eq heq.symm)
  have hfreq : ∃ᶠ z in 𝓝 x, f z < f x := by
    simpa only [Filter.not_eventually, not_le] using hnot
  obtain ⟨z₀, hfz₀x, hyfz₀⟩ := (hfreq.and_eventually hy_ev).exists
  have hz₀_le : f z₀ ≤ liminf f (𝓝 x) :=
    le_liminf_of_le (by isBoundedDefault) ((h z₀ hfz₀x).mono fun _ hz ↦ hz.le)
  exact hyfz₀.not_ge (hz₀_le.trans_eq heq.symm)

/-- Pointwise `LPC` of a real-valued function coerced to `EReal` coincides with
`IsLowerPseudocontinuousAt`. -/
theorem isLPCAt_coe_iff_isLowerPseudocontinuousAt {f : X → ℝ} {x : X} :
    IsLPCAt (fun z ↦ (f z : EReal)) x ↔ IsLowerPseudocontinuousAt f x := by
  rw [isLPCAt_iff_eventually_lt, isLowerPseudocontinuousAt_iff]
  simp only [EReal.coe_lt_coe_iff]

/-- Global `LPC` of a real-valued function coerced to `EReal` coincides with
`IsLowerPseudocontinuous`. -/
theorem isLPC_coe_iff_isLowerPseudocontinuous {f : X → ℝ} :
    IsLPC (fun z ↦ (f z : EReal)) ↔ IsLowerPseudocontinuous f := by
  simp only [isLPC_def, isLowerPseudocontinuous_iff_forall,
    isLPCAt_coe_iff_isLowerPseudocontinuousAt]

end BasicAPI

end Papers.arxiv_2504_07451
